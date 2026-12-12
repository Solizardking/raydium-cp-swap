import Std

/-! Lean AMM v0: natural-number reserve accounting, not an SBF program. -/
namespace LeanAMM

structure Pool where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

def product (p : Pool) : Nat := p.x * p.y

def exactIn (p : Pool) (effectiveIn : Nat) : Nat :=
  effectiveIn * p.y / (p.x + effectiveIn)

def exactOut (p : Pool) (out : Nat) : Nat :=
  (p.x * out + (p.y - out) - 1) / (p.y - out)

/-- Fee is rounded up. It remains in the input reserve (LP-only fees). -/
def fee (gross bps : Nat) : Nat := (gross * bps + 9999) / 10000

/-- Swap X for Y; callers reverse the reserves to quote the other direction. -/
def swapExactIn (p : Pool) (gross bps minOut : Nat) : Option Pool :=
  let out := exactIn p (gross - fee gross bps)
  if 0 < p.x ∧ 0 < p.y ∧ 0 < gross ∧ bps < 10000 ∧
      0 < out ∧ minOut ≤ out ∧ p.x + gross ≤ 2^64 - 1 ∧ p.y ≤ 2^64 - 1 then
    some ⟨p.x + gross, p.y - out⟩
  else none

theorem quote_floor (p : Pool) (effective : Nat) :
    exactIn p effective * (p.x + effective) ≤ effective * p.y :=
  Nat.div_mul_le_self _ _

theorem quote_lt_reserve (p : Pool) (effective : Nat) (hx : 0 < p.x) (hy : 0 < p.y) :
    exactIn p effective < p.y := by
  unfold exactIn
  apply (Nat.div_lt_iff_lt_mul (by omega)).2
  rw [Nat.mul_comm p.y]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hy

theorem exactOut_minimal (p : Pool) (want paid : Nat) (hx : 0 < p.x) (hw : want < p.y) :
    want ≤ exactIn p paid ↔ exactOut p want ≤ paid := by
  have ha := Nat.sub_add_cancel (Nat.le_of_lt hw)
  have hpaid : paid * p.y = paid * (p.y - want) + paid * want := by
    calc
      paid * p.y = paid * ((p.y - want) + want) := congrArg (paid * ·) ha.symm
      _ = _ := Nat.mul_add ..
  unfold exactIn exactOut
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_add, hpaid,
    Nat.mul_comm want p.x, Nat.mul_comm want paid]
  have hp : 0 < p.y - want := by omega
  have hb := Nat.div_lt_iff_lt_mul (x := p.x * want + (p.y - want) - 1)
    (y := paid + 1) hp
  rw [Nat.add_mul, Nat.one_mul] at hb
  omega

theorem swap_safety (p q : Pool) (gross bps minOut : Nat)
    (h : swapExactIn p gross bps minOut = some q) :
    product p ≤ product q ∧ 0 < q.y ∧ minOut ≤ p.y - q.y ∧
    q.x = p.x + gross ∧ q.x ≤ 2^64 - 1 ∧ q.y ≤ 2^64 - 1 := by
  simp only [swapExactIn] at h
  split at h
  next hc =>
    simp only [Option.some.injEq] at h
    subst q
    obtain ⟨hx, hy, _, _, _, hmin, hcap, hycap⟩ := hc
    let e := gross - fee gross bps
    let o := exactIn p e
    change product p ≤ (p.x + gross) * (p.y - o) ∧
      0 < p.y - o ∧ minOut ≤ p.y - (p.y - o) ∧
      p.x + gross = p.x + gross ∧ p.x + gross ≤ 2^64 - 1 ∧ p.y - o ≤ 2^64 - 1
    have ho : o < p.y := quote_lt_reserve p e hx hy
    have hf := quote_floor p e
    have hk : p.x * p.y ≤ (p.x + e) * (p.y - o) := by
      rw [Nat.mul_sub_left_distrib, Nat.add_mul, Nat.mul_comm (p.x + e) o]
      change o * (p.x + e) ≤ e * p.y at hf
      omega
    exact ⟨Nat.le_trans hk (Nat.mul_le_mul_right _ (by dsimp [e]; omega)), by omega,
      by change minOut ≤ o at hmin; omega, rfl, hcap, by omega⟩
  next => contradiction

theorem rejects_slippage (p : Pool) (gross bps minOut : Nat)
    (h : exactIn p (gross - fee gross bps) < minOut) :
    swapExactIn p gross bps minOut = none := by
  simp only [swapExactIn]
  split
  next hc => exact False.elim (Nat.not_le_of_gt h hc.2.2.2.2.2.1)
  next => rfl

/-- Fee-free exact-output execution; charges the smallest sufficient input. -/
def swapExactOut (p : Pool) (want maxIn : Nat) : Option Pool :=
  let paid := exactOut p want
  if 0 < p.x ∧ 0 < want ∧ want < p.y ∧ paid ≤ maxIn ∧
      p.x + paid ≤ 2^64 - 1 ∧ p.y ≤ 2^64 - 1 then
    some ⟨p.x + paid, p.y - want⟩
  else none

theorem swap_exactOut_safety (p q : Pool) (want maxIn : Nat)
    (h : swapExactOut p want maxIn = some q) :
    product p ≤ product q ∧ 0 < q.y ∧ p.y - q.y = want ∧
      q.x = p.x + exactOut p want ∧ exactOut p want ≤ maxIn ∧
      q.x ≤ 2^64 - 1 ∧ q.y ≤ 2^64 - 1 := by
  simp only [swapExactOut] at h
  split at h
  next hc =>
    simp only [Option.some.injEq] at h
    subst q
    obtain ⟨hx, _, hw, hmax, hcap, hycap⟩ := hc
    let paid := exactOut p want
    have hquote : want ≤ exactIn p paid :=
      (exactOut_minimal p want paid hx hw).2 (Nat.le_refl _)
    have hf := Nat.le_trans (Nat.mul_le_mul_right (p.x + paid) hquote)
      (quote_floor p paid)
    have hk : p.x * p.y ≤ (p.x + paid) * (p.y - want) := by
      rw [Nat.mul_sub_left_distrib, Nat.add_mul, Nat.mul_comm (p.x + paid) want]
      omega
    exact ⟨hk, by dsimp; omega, by dsimp; omega, rfl, hmax, hcap, by dsimp; omega⟩
  next => contradiction

end LeanAMM
