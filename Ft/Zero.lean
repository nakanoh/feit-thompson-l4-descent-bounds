module
public import Ft.ZeroBase
public import Ft.Step

@[expose] public section
namespace FT
open Real

/-- At a zero end the excess over the limiting exponent persists at each step. -/
private theorem zero_propagate {a b c L : ℝ} (pl : 0 < L) (pb : 0 < b)
    (hg : 6*L*b < a)
    (he : -(25/12)/b ≤ log a + log c - (L + 1/L)*log b)
    (hi : (5/2)*L/b < log b - L*log c) :
    (5/2)*L/a < log a - L*log b := by
  have pa : 0 < a := lt_trans (by positivity) hg
  have h1 : (5/2)/b < (1/L)*log b - log c := by
    rw [div_mul_eq_mul_div, one_mul, lt_sub_iff_add_lt, lt_div_iff₀ pl, add_mul,
      div_mul_eq_mul_div]
    linarith only [hi]
  have h2 : (5/2)*L/a < (5/12)/b := by
    rw [div_lt_div_iff₀ pa pb]
    linarith only [hg]
  rw [div_eq_mul_inv (5/2)] at h1
  rw [div_eq_mul_inv (5/12)] at h2
  rw [div_eq_mul_inv (-(25/12))] at he
  linarith only [h1, h2, he]

private theorem zero_invariant {p n : ℕ} {y : ℕ → ℤ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (h : Path p n y) (hz : y 0 = 0)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k+1 ≤ n) :
    6 ≤ (y (k+1)).natAbs ∧ (5/2)*lam p/(y (k+1)).natAbs <
      log (y (k+1)).natAbs - lam p * log (y k).natAbs := by
  induction k, hk using Nat.le_induction with
  | base =>
    have eqn := signedEq h (i := 0) h.len
    simp only [hz, Int.natAbs_zero, Nat.cast_zero, zero_mul, add_zero, one_mul] at eqn
    exact ZeroEnd.firstTwo hp hp7 (h.nz 1 (by omega) (by omega))
      (h.inc 1 (by omega) (by omega)) eqn
  | succ k hk ih =>
    obtain ⟨h6,hi⟩ := ih (by omega)
    obtain ⟨hg, he, _⟩ := localStep h hp hp7 hk hkn h6
    have h6' : (6:ℝ) ≤ (y (k+1)).natAbs := by exact_mod_cast h6
    refine ⟨h6.trans ((h.inc (k+1) (by omega) (by omega)).le), ?_⟩
    exact zero_propagate (by linarith only [(lamFacts hp7).1]) (by linarith only [h6']) hg he hi

/-- If the terminal neighbour is zero then the signed logarithmic gap is negative. -/
theorem zeroGap (p n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (y : ℕ → ℤ) (h : Path p n y) (hz : y 0 = 0) :
    gap p (y n).natAbs (y (n-1)).natAbs < 0 := by
  have hn := h.len
  have ha := zero_invariant hp hp7 h hz (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at ha
  obtain ⟨h6,hh⟩ := ha
  have h6' : (6:ℝ) ≤ (y n).natAbs := by exact_mod_cast h6
  have pl : 0 < lam p := by linarith only [(lamFacts hp7).1]
  have he : 0 < log (y n).natAbs - lam p * log (y (n-1)).natAbs :=
    lt_trans (by have : 0 < ((y n).natAbs:ℝ) := by linarith only [h6']
                 positivity) hh
  unfold gap
  apply mul_neg_of_neg_of_pos _ (log_pos (by linarith only [h6']))
  apply sub_neg.mpr
  rw [lt_div_iff₀ pl]
  linarith only [he]

end FT
