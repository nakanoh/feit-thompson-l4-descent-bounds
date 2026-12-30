module
public import Ft.Bounds
public import Ft.Descent
public import Ft.Size
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace FT
open Real

theorem minK (p q k : ℕ) (hp : p.Prime) (hq : p < q) (hq' : q.Prime) (hk : 1 ≤ k)
    (hd : (1+(k:ℤ)*q) ∣ P p q) : p ≤ k+1 := by
  by_contra! hs
  have nd : ¬(p:ℤ) ∣ -(k:ℤ)-1 := by
    intro h
    rw [show -(k:ℤ)-1 = -((k+1:ℕ):ℤ) by simp; ring, dvd_neg, Int.ofNat_dvd] at h
    exact (not_le.mpr hs) (Nat.le_of_dvd (by omega) h)
  have hx := reciprocalDiv p hp.pos q (-(k:ℤ)) (by
    rwa [show 1-(q:ℤ)*(-(k:ℤ))=1+(k:ℤ)*q by ring])
  rw [show 1-(q:ℤ)*(-(k:ℤ))=1+(k:ℤ)*q by ring] at hx
  have h := sizeDiv p hp _ nd (1+k*q) (by omega) (by simpa using hx)
  rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left] at h
  rcases hp.dvd_mul.mp h with u|u
  · have := Nat.le_of_dvd hk u
    omega
  · rcases (Nat.dvd_prime hq').mp u with h|h <;> have := hp.two_le <;> omega

lemma trivialGap {p q k : ℕ} (hp : 7 ≤ p) (hq : p < q) (hk : q ≤ k) :
    1/8 < gap p q k := by
  have hq8 : (2:ℝ)^3 ≤ q := by norm_num; exact_mod_cast (show 8 ≤ q by omega)
  have hlog := log_le_log (by norm_num) hq8
  rw [log_pow] at hlog
  norm_num at hlog
  have hl : 1 < log q := by linarith [log_two_gt_d9]
  have he := (lamFacts hp).1
  have hkq := log_le_log (show (0:ℝ) < q by linarith) (show (q:ℝ) ≤ k by exact_mod_cast hk)
  have hq2 : log q / lam p < log q / 2 := div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith)
  unfold gap
  nlinarith

theorem expGap {p q k : ℕ} (hq : 1 < q) (hk : 1 ≤ k) (hg : 1/8 < gap p q k) :
    1 + (q:ℝ) ^ (1+1/lam p) * exp (1/(8*log q)) < 1+(k:ℝ)*q := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have lp := log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  have e : 1/(8*log q) < log k - log q / lam p := by
    rw [div_lt_iff₀ (by positivity)]
    unfold gap at hg
    linarith
  rw [Real.rpow_def_of_pos qp, ← Real.exp_add, add_lt_add_iff_left]
  apply (Real.exp_lt_exp.mpr (show log q * (1 + 1/lam p) + 1/(8*log q) < log k + log q by
    simp only [div_eq_mul_inv] at e ⊢
    linarith)).trans_eq
  rw [Real.exp_add, Real.exp_log kp, Real.exp_log qp]

theorem smallRegion (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hq' : q.Prime) (hq : p < q) (hk : 1 ≤ k) (hd : (1+(k:ℤ)*q) ∣ P p q)
    (hr : q < 2*p^2) :
    q < k^(p-4) ∧ 1+(q:ℝ)^(1+1/((p:ℝ)-4)) < 1+(k:ℝ)*q := by
  have k6 := minK p q k hp hq hq' hk hd
  have t : 2*p^2 < 6^(p-4) := by exact_mod_cast (powerSix p hp7).2
  have ll := (hr.trans t).trans_le (Nat.pow_le_pow_left (show 6 ≤ k by omega) (p-4))
  refine ⟨ll, ?_⟩
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl := log_lt_log qp (show (q:ℝ) < (k:ℝ)^(p-4) by exact_mod_cast ll)
  rw [log_pow, Nat.cast_sub (by omega)] at hl
  push_cast at hl
  have pp : (7:ℝ) ≤ p := by exact_mod_cast hp7
  have el : log q/((p:ℝ)-4) < log k := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  rw [Real.rpow_def_of_pos qp, add_lt_add_iff_left]
  apply (Real.exp_lt_exp.mpr (show log q * (1+1/((p:ℝ)-4)) < log k + log q by
    simp only [div_eq_mul_inv] at el ⊢
    linarith)).trans_eq
  rw [Real.exp_add, Real.exp_log kp, Real.exp_log qp]
end FT
