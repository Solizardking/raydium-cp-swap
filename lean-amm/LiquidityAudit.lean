import Liquidity
open LeanAMM

def sample : LiquidityPool := ⟨⟨1000, 1001⟩, 100⟩
example : deposit sample 1 10 11 = some ⟨⟨1010, 1012⟩, 101⟩ := by decide
example : deposit sample 1 10 10 = none := by decide
example : deposit sample 0 10 10 = none := by decide
example : deposit ⟨⟨1000, 1001⟩, 0⟩ 1 10 11 = none := by decide
example : deposit ⟨⟨2^64 - 1, 1⟩, 1⟩ 1 (2^64-1) 1 = none := by decide
example : deposit ⟨⟨1, 1⟩, 2^64 - 1⟩ 1 1 1 = none := by decide
example : withdraw sample 3 2 20 20 = some ⟨⟨980, 981⟩, 98⟩ := by decide
example : withdraw sample 1 2 20 20 = none := by decide
example : withdraw sample 101 2 20 20 = none := by decide
example : withdraw sample 100 100 0 0 = none := by decide
example : withdraw sample 2 2 20 21 = none := by decide
example : withdraw ⟨⟨1, 1⟩, 10⟩ 1 1 0 0 = none := by decide

#print axioms ceil_covers
#print axioms deposit_safety
#print axioms withdraw_safety
