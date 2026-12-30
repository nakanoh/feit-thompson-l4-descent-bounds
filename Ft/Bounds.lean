module
public import Ft.Core
@[expose] public section
namespace FT
open Real

lemma lamFacts {p : ℕ} (hp : 7 ≤ p) :
    3.7 < lam p ∧ (p:ℝ) - 4 < lam p ∧ lam p < (p:ℝ)-3 ∧
    lam p + 1 / lam p = (p:ℝ) - 3 := by
  have ph : (7:ℝ) ≤ p := by exact_mod_cast hp
  let h : ℝ := (p:ℝ) - 3
  have hh : 4 ≤ h := by unfold h; linarith
  have sq := Real.sq_sqrt (show 0 ≤ h^2-4 by nlinarith)
  have sn := Real.sqrt_nonneg (h^2-4)
  have sl : 3.4 < Real.sqrt (h^2-4) := by nlinarith
  have s2 : h-2 < Real.sqrt (h^2-4) := by nlinarith
  have su : Real.sqrt (h^2-4) < h := by nlinarith
  change 3.7 < (h + √(h^2-4))/2 ∧ (p:ℝ)-4 < (h + √(h^2-4))/2 ∧
    (h + √(h^2-4))/2 < h ∧ (h + √(h^2-4))/2 + 1 / ((h + √(h^2-4))/2) = h
  have hval : h = (p:ℝ)-3 := rfl
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have nn : h + √(h^2-4) ≠ 0 := by linarith
  field_simp
  nlinarith

lemma signedEq {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y) {i : ℕ} (hi : i+2 ≤ n) :
    (1+((y i).natAbs:ℤ)*(y (i+1)).natAbs)*(1+((y (i+1)).natAbs:ℤ)*(y (i+2)).natAbs)
      = P p (y (i+1)) := by
  rw [← h.eqn i hi, ← Nat.cast_mul, ← Nat.cast_mul, ← Int.natAbs_mul, ← Int.natAbs_mul,
    Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonpos (h.alt i (by omega)),
    abs_of_nonpos (h.alt (i+1) (by omega))]
  ring

lemma powerSix (p : ℕ) (hp : 7 ≤ p) :
    (9:ℝ) * (p-3:ℝ) ≤ (6:ℝ)^(p-5) ∧ 2*(p:ℝ)^2 < (6:ℝ)^(p-4) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [show n+1-5=n-5+1 by omega, show n+1-4=n-4+1 by omega, pow_succ (6:ℝ) (n-5), pow_succ (6:ℝ) (n-4)]
    push_cast
    have hn : (7:ℝ) ≤ n := by exact_mod_cast h
    constructor <;> nlinarith [ih.1,ih.2]

lemma polyBounds {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (z : ℤ)
    (hz : 2 ≤ z.natAbs) :
    (z.natAbs:ℝ)^p ≤ (P p z:ℝ) * ((z.natAbs:ℝ)+1) ∧
    (P p z:ℝ) * ((z.natAbs:ℝ)-1) ≤ (z.natAbs:ℝ)^p := by
  suffices (z.natAbs:ℤ) ^ p ≤ P p z * ((z.natAbs:ℤ)+1) ∧
      P p z * ((z.natAbs:ℤ)-1) ≤ (z.natAbs:ℤ)^p by
    have lo := Int.cast_le (R := ℝ) |>.mpr this.1
    have hi := Int.cast_le (R := ℝ) |>.mpr this.2
    simp only [Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast] at lo hi
    exact ⟨lo,hi⟩
  have e : P p z * (z-1) = z^p-1 := geom_sum_mul _ _
  have odd := hp.odd_of_ne_two (by omega)
  have hu : (2:ℤ) ≤ z.natAbs := by omega
  have up : (2:ℤ) ≤ (z.natAbs:ℤ)^p := hu.trans (le_self_pow₀ (by omega) (by omega))
  rcases Int.natAbs_eq z with he|he
  · have e' : P p z * ((z.natAbs:ℤ)-1) = (z.natAbs:ℤ)^p-1 := by
      conv at e => lhs; rhs; lhs; rw [he]
      conv at e => rhs; lhs; lhs; rw [he]
      exact e
    have hP : 1 ≤ P p z := by
      by_contra! lt
      have := mul_nonpos_of_nonpos_of_nonneg (show P p z ≤ 0 by omega) (show (0:ℤ) ≤ z.natAbs-1 by omega)
      linarith
    constructor <;> nlinarith
  · conv at e => lhs; rhs; lhs; rw [he]
    conv at e => rhs; lhs; lhs; rw [he]
    rw [odd.neg_pow] at e
    have hP : 1 ≤ P p z := by
      by_contra! lt
      have := mul_nonneg_of_nonpos_of_nonpos (show P p z ≤ 0 by omega) (show -(z.natAbs:ℤ)-1 ≤ 0 by omega)
      linarith
    constructor <;> nlinarith
end FT
