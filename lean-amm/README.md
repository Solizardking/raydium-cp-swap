# Lean AMM: verified constant-product swap core

An independent, executable Lean 4 reserve model. Raydium CP-Swap is a
reference for the fee-free integer quote formulas, not the implementation
being certified. The pinned reference is fork commit
`f4b9b26342afe9122d5ff67cd7a4f19ded4ac0a5`,
`programs/cp-swap/src/curve/constant_product.rs`.

## Run

From this directory, use Lean 4.36.0 (pinned in `lean-toolchain`):

    sh check.sh

The checker builds the model as a module, checks 16 executable examples, and
prints the dependency sets of all six public theorems. It rejects proof holes,
custom axioms and native-side proof evaluation in these sources.

## What is checked

- Exact-input quotes round output down and cannot empty a positive reserve.
- Successful exact-input swaps keep fees in the input reserve, maintain or
  increase the reserve product, meet minimum output and preserve u64 reserve
  bounds. Inputs below the caller's minimum output are rejected.
- Fee-free exact-output quotes round in the opposite direction: paying the
  quote is necessary and sufficient for the target under the exact-input
  formula. A successful exact-output swap meets its input cap, transfers
  precisely the requested output, preserves reserve bounds and cannot reduce
  the reserve product.
- Reserve orientation is explicit: reverse the reserve order to quote the
  other direction. Zero output, invalid reserves, out-of-range fees, and
  reserve overflow are rejected by the state transitions.

## What is not checked

This is a swap core, not a complete AMM or a proof of either deployed code or
Rust equivalence. Arithmetic uses unbounded naturals; post-state reserve bounds
do not prove that a fixed-width implementation's intermediates fit. Exact-input
uses an LP-only, ceiling-rounded fee; exact-output is intentionally fee-free.
There is no LP mint/burn accounting, token transfer or custody logic, Solana
account validation, Token-2022 extension support, oracle, or compiled SBF binary.

Next: differential fixtures against the pinned Raydium fee-free kernel (including
boundary and rounding cases); fixed-width refinement; LP deposit and withdrawal
specification; then a separate SBF vault adapter with authenticated accounts and
LiteSVM/devnet evidence. Do not enable real funds or claim runtime verification
from this model alone.
