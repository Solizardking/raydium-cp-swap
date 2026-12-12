#!/bin/sh
set -eu
cd "$(dirname "$0")"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' ConstantProduct.lean Audit.lean; then
  echo "A proof hole, explicit axiom, or native proof evaluation was found." >&2
  exit 1
fi
out=$(mktemp -d)
trap 'rm -f "$out/ConstantProduct.olean"; rmdir "$out"' EXIT
lean --version
lean -o "$out/ConstantProduct.olean" ConstantProduct.lean
LEAN_PATH="$out" lean Audit.lean
