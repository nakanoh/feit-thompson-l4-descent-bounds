module
public import Ft.Step
public import Ft.Size
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace FT
open Real

private theorem depthStart {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) : p-1 ≤ (y 2).natAbs := by
  have hw := h.stop.resolve_left hne
  have hn := h.len
  have hcb : (y 1).natAbs < (y 2).natAbs := h.inc 1 le_rfl hn
  have ht := signedEq h (i := 0) hn
  have hc := (posSize p hp hp7 (y 0) (y 1) (y 2) hw (h.nz 1 le_rfl (by omega)) hcb ht).1
  by_contra! hlt
  have hnd : ¬ (p:ℤ) ∣ y 1 - 1 := by
    intro hd
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hd'
    have := Nat.le_of_dvd (show 0 < (y 1 - 1).natAbs by omega) hd'
    omega
  have hd : 1+((y 1).natAbs:ℤ)*(y 2).natAbs ∣ P p (y 1) := by
    rw [← ht]
    exact dvd_mul_left _ _
  have hx := sizeDiv p hp (y 1) hnd (1+(y 1).natAbs*(y 2).natAbs) (by omega)
    (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hd)
  rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left] at hx
  rcases hp.dvd_mul.mp hx with hd' | hd' <;> have := Nat.le_of_dvd (by omega) hd' <;> omega

private theorem depthGrowthStep {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) {i : ℕ} (hi : 1 ≤ i) (hj : i+2 ≤ n)
    (hb : 6 ≤ (y (i+1)).natAbs) :
    ((p:ℝ)-9/2)*log (y (i+1)).natAbs ≤ log (y (i+2)).natAbs := by
  have e := (localStep h hp hp7 hi hj hb).2.1
  rw [(lamFacts hp7).2.2.2] at e
  have h6 : (6:ℝ) ≤ (y (i+1)).natAbs := by exact_mod_cast hb
  have pc : (0:ℝ) < (y i).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (h.nz i hi (by omega))
  have hcb : ((y i).natAbs:ℝ) < (y (i+1)).natAbs := by
    exact_mod_cast h.inc i hi (by omega)
  have hlog := log_lt_log pc hcb
  have hb' := log_le_log (show (0:ℝ) < 3 by norm_num)
    (show (3:ℝ) ≤ (y (i+1)).natAbs by linarith only [h6])
  have hsmall : -(1/2) ≤ -(25/12)/((y (i+1)).natAbs:ℝ) :=
    (le_div_iff₀ (by linarith only [h6])).mpr (by linarith only [h6])
  linarith only [hsmall,hlog,hb',e,log_three_gt_d9]

private theorem depthGrowthAux {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) (j : ℕ) (hj : j+2 ≤ n) :
    6 ≤ (y (j+2)).natAbs ∧
    ((p:ℝ)-9/2)^j*log ((p:ℝ)-1) ≤ log (y (j+2)).natAbs := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp7
  induction j with
  | zero =>
    have h0 := depthStart h hp hp7 hne
    have h1 : (p:ℝ)-1 ≤ (y 2).natAbs := by
      have hc : ((p-1:ℕ):ℝ) ≤ (y 2).natAbs := by exact_mod_cast h0
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hc
    rw [pow_zero,one_mul]
    exact ⟨by change 6 ≤ (y 2).natAbs; omega, log_le_log (by linarith only [hp']) h1⟩
  | succ j ih =>
    obtain ⟨h6,hprev⟩ := ih (by omega)
    have hstep := depthGrowthStep h hp hp7 (i := j+1) (by omega) (by omega) h6
    rw [pow_succ',mul_assoc]
    exact ⟨h6.trans (h.inc (j+2) (by omega) (by omega)).le,
      (mul_le_mul_of_nonneg_left hprev (by linarith only [hp'])).trans hstep⟩

theorem depthGrowth {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) :
    ((p:ℝ)-1)^(((p:ℝ)-9/2)^(n-2)) ≤ ((y n).natAbs:ℝ) := by
  have hn := h.len
  have hh := depthGrowthAux h hp hp7 hne (n-2) (by omega)
  rw [Nat.sub_add_cancel hn] at hh
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp7
  rw [rpow_def_of_pos (by linarith only [hp']), mul_comm]
  exact (exp_le_exp.mpr hh.2).trans_eq (exp_log (by exact_mod_cast (show 0 < (y n).natAbs by have := hh.1; omega)))

end FT
