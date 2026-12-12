"""Compare the executable Lean quotes to the exact pinned Rust functions."""
import hashlib
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

def pinned(path, expected):
    data = (ROOT / path).read_bytes()
    digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest()
    if digest != expected:
        raise SystemExit(f"{path}: reference changed; review and repin before comparing")
    return data.decode()

def extract(source, marker):
    start = source.index(marker)
    pos = source.index("{", start)
    depth = 1
    while depth:
        pos += 1
        depth += (source[pos] == "{") - (source[pos] == "}")
    return source[start:pos+1]

curve = pinned("programs/cp-swap/src/curve/constant_product.rs",
               "7b98d67bcbc7525d825a651db467554e1dc18b71")
math = pinned("programs/cp-swap/src/utils/math.rs",
              "78d8b6b0f8368d2c8873c8084b1df47ca8b113f9")
rust = extract(math, "pub trait CheckedCeilDiv") + "\n" + extract(math, "impl CheckedCeilDiv for u128")
rust += "\nstruct ConstantProductCurve;\nimpl ConstantProductCurve {\n"
for name in ("swap_base_input_without_fees", "swap_base_output_without_fees"):
    rust += extract(curve, f"pub fn {name}(") + "\n"
rust += """
}
fn main() {
    let data = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    for row in data.lines() {
        let v: Vec<u128> = row.split(' ').map(|s| s.parse().unwrap()).collect();
        let got = ConstantProductCurve::swap_base_input_without_fees(v[2], v[0], v[1]);
        let paid = ConstantProductCurve::swap_base_output_without_fees(v[3], v[0], v[1]);
        println!("{got} {paid}");
    }
}
"""
max64 = 2**64 - 1
values = (1, 2, 3, 10, 999, 2**32, max64-1, max64)
cases = [(x, y, amount, want)
         for x in values for y in values
         for amount in (0, 1, x, max64)
         for want in sorted({0, y//2, y-1})]
rng = random.Random(360)
for _ in range(1024):
    x, y = (rng.randrange(1, max64+1) for _ in range(2))
    cases.append((x, y, rng.randrange(max64+1), rng.randrange(y)))
with tempfile.TemporaryDirectory() as folder:
    out = Path(folder)
    (out / "ref.rs").write_text(rust)
    fixture = out / "cases.txt"
    fixture.write_text("".join(" ".join(map(str, row)) + "\n" for row in cases))
    subprocess.run(["rustc", "--edition=2021", "-o", str(out / "ref"), str(out / "ref.rs")], check=True)
    subprocess.run(["lean", "-o", str(out / "ConstantProduct.olean"), "ConstantProduct.lean"], check=True, cwd=HERE)
    expected = subprocess.check_output([str(out / "ref"), str(fixture)], text=True).splitlines()
    actual = subprocess.check_output(["lean", "--run", "Parity.lean", str(fixture)],
                                     text=True, cwd=HERE, env={**os.environ, "LEAN_PATH": folder}).splitlines()
    if len(actual) != len(expected) or len(expected) != len(cases):
        raise SystemExit("quote output row count differs")
    for i, (a, b) in enumerate(zip(actual, expected)):
        if a != b:
            raise SystemExit(f"mismatch at {cases[i]}: Lean {a}; Raydium {b}")
    print(f"{len(cases)} cases / {2 * len(cases)} quotes matched pinned Rust")
