import ConstantProduct

open LeanAMM

-- Shared formula examples; quote in each direction by ordering reserves.
example : exactIn ⟨1000, 1000⟩ 100 = 90 := by decide
example : exactOut ⟨1000, 1000⟩ 90 = 99 := by decide
example : exactIn ⟨999, 2099⟩ 11 = 22 := by decide
example : exactOut ⟨999, 2099⟩ 22 = 11 := by decide
example : swapExactIn ⟨1000, 1000⟩ 100 30 90 = some ⟨1100, 910⟩ := by decide
example : swapExactIn ⟨1000, 1000⟩ 100 30 91 = none := by decide
example : swapExactIn ⟨1000, 1000⟩ 1 30 0 = none := by decide
example : swapExactIn ⟨0, 1000⟩ 100 0 0 = none := by decide
example : swapExactIn ⟨1000, 0⟩ 100 0 0 = none := by decide
example : swapExactIn ⟨1000, 1000⟩ 100 10000 0 = none := by decide
example : swapExactIn ⟨2^64 - 1, 1000⟩ 100 0 0 = none := by decide
example : swapExactIn ⟨1000, 1000⟩ 0 0 0 = none := by decide

example : swapExactOut ⟨1000, 1000⟩ 90 99 = some ⟨1099, 910⟩ := by decide
example : swapExactOut ⟨1000, 1000⟩ 90 98 = none := by decide
example : swapExactOut ⟨1000, 1000⟩ 1000 900000 = none := by decide
example : swapExactOut ⟨1000, 1000⟩ 0 100 = none := by decide

#print axioms swap_exactOut_safety
#print axioms quote_floor
#print axioms quote_lt_reserve
#print axioms exactOut_minimal
#print axioms swap_safety
#print axioms rejects_slippage
