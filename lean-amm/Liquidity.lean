import ConstantProduct

namespace LeanAMM

structure LiquidityPool where
  reserves : Pool
  supply : Nat
  deriving DecidableEq, Repr

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

def deposit (p : LiquidityPool) (mint maxX maxY : Nat) : Option LiquidityPool :=
  let dx := ceilDiv (mint * p.reserves.x) p.supply
  let dy := ceilDiv (mint * p.reserves.y) p.supply
  if 0 < p.supply ∧ 0 < p.reserves.x ∧ 0 < p.reserves.y ∧ 0 < mint ∧
      dx ≤ maxX ∧ dy ≤ maxY ∧ p.reserves.x + dx ≤ 2^64 - 1 ∧
      p.reserves.y + dy ≤ 2^64 - 1 ∧ p.supply + mint ≤ 2^64 - 1 then
    some ⟨⟨p.reserves.x + dx, p.reserves.y + dy⟩, p.supply + mint⟩
  else none

def withdraw (p : LiquidityPool) (held burn minX minY : Nat) : Option LiquidityPool :=
  let dx := burn * p.reserves.x / p.supply
  let dy := burn * p.reserves.y / p.supply
  if 0 < burn ∧ burn ≤ held ∧ held ≤ p.supply ∧ burn < p.supply ∧
      0 < dx ∧ 0 < dy ∧ minX ≤ dx ∧ minY ≤ dy then
    some ⟨⟨p.reserves.x - dx, p.reserves.y - dy⟩, p.supply - burn⟩
  else none

theorem ceil_covers (n d : Nat) (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  unfold ceilDiv
  have hr := Nat.mod_lt (n + d - 1) hd
  have hs := Nat.mod_add_div (n + d - 1) d
  rw [Nat.mul_comm d] at hs
  omega

theorem deposit_safety (p q : LiquidityPool) (mint maxX maxY : Nat)
    (h : deposit p mint maxX maxY = some q) :
    q.supply = p.supply + mint ∧
    q.reserves.x - p.reserves.x ≤ maxX ∧ q.reserves.y - p.reserves.y ≤ maxY ∧
    p.reserves.x * q.supply ≤ q.reserves.x * p.supply ∧
    p.reserves.y * q.supply ≤ q.reserves.y * p.supply := by
  simp only [deposit] at h
  split at h
  next hc =>
    simp only [Option.some.injEq] at h
    subst q
    obtain ⟨hs, _, _, _, hmx, hmy, _, _, _⟩ := hc
    refine ⟨rfl, by simpa using hmx, by simpa using hmy, ?_, ?_⟩
    all_goals
      simp only [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm _ mint]
      exact Nat.add_le_add_left (ceil_covers _ _ hs) _
  next => contradiction

theorem withdraw_safety (p q : LiquidityPool) (held burn minX minY : Nat)
    (h : withdraw p held burn minX minY = some q) :
    burn ≤ held ∧ q.supply = p.supply - burn ∧ 0 < q.supply ∧
    minX ≤ p.reserves.x - q.reserves.x ∧ minY ≤ p.reserves.y - q.reserves.y ∧
    p.reserves.x * q.supply ≤ q.reserves.x * p.supply ∧
    p.reserves.y * q.supply ≤ q.reserves.y * p.supply := by
  simp only [withdraw] at h
  split at h
  next hc =>
    simp only [Option.some.injEq] at h
    subst q
    obtain ⟨_, hh, _, hb, _, _, hmx, hmy⟩ := hc
    have bound (r : Nat) : burn * r / p.supply ≤ r := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      change burn * r < (r + 1) * p.supply
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r p.supply]
      have := Nat.mul_le_mul_right r (Nat.le_of_lt hb)
      omega
    refine ⟨hh, rfl, by dsimp; omega, ?_, ?_, ?_, ?_⟩
    · dsimp; have := bound p.reserves.x; omega
    · dsimp; have := bound p.reserves.y; omega
    all_goals
      dsimp
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm (_ - _) _, Nat.mul_sub_left_distrib,
        Nat.mul_comm p.supply, Nat.mul_comm _ burn]
      have hx (r : Nat) := Nat.div_mul_le_self (burn * r) p.supply
      first
      | have hx := hx p.reserves.x; rw [Nat.mul_comm p.supply]; omega
      | have hx := hx p.reserves.y; rw [Nat.mul_comm p.supply]; omega
  next => contradiction

end LeanAMM
