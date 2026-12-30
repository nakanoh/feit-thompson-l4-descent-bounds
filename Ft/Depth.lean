module
public import Ft.Step
public import Ft.Size
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace FT.Depth
open Real

private theorem stop_separation {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (z : ℤ)
    (w : ℕ) (hc : 2 ≤ z.natAbs) (hw : z.natAbs ≤ w)
    (hd : 1+(w:ℤ)*z.natAbs ∣ P p z) : z.natAbs+2 ≤ w := by
  let d := 1+w*z.natAbs
  have hmod : (P p z : ZMod d) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa only [d, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hd
  have hz : (z : ZMod d)^p = 1 := by
    have h : P p z * (z-1) = z^p-1 := geom_sum_mul z p
    have h' := congrArg (fun x : ℤ => (x : ZMod d)) h
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow, hmod, zero_mul] at h'
    exact sub_eq_zero.mp h'.symm
  have hne : (z : ZMod d) ≠ 1 := by
    intro h
    have hdiv : (d:ℤ) ∣ z-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [h])
    have h' := Int.natAbs_dvd_natAbs.mpr hdiv
    rw [Int.natAbs_natCast] at h'
    have hs := Nat.le_of_dvd (show 0 < (z-1).natAbs by omega) h'
    have hwb : 2 * z.natAbs ≤ w*z.natAbs := Nat.mul_le_mul_right _ (by omega)
    unfold d at hs
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have ho := orderOf_eq_prime hz hne
  have hs : (z : ZMod d)^2 = (z.natAbs:ZMod d)^2 := by
    have h : z^2 = (z.natAbs:ℤ)^2 := by rw [Int.natCast_natAbs, sq_abs]
    have h' := congrArg (fun x : ℤ => (x : ZMod d)) h
    simpa only [Int.cast_pow, Int.cast_natCast] using h'
  have hrel : 1+(w:ZMod d)*z.natAbs = 0 := by
    have h := ZMod.natCast_self d
    simpa only [d,Nat.cast_add,Nat.cast_one,Nat.cast_mul] using h
  by_contra! hn
  rcases (show w = z.natAbs ∨ w = z.natAbs+1 by omega) with h | h
  · rw [h] at hrel
    have h4 : (z:ZMod d)^4 = 1 := by
      rw [show 4=2*2 by decide, pow_mul, hs]
      linear_combination ((z.natAbs:ZMod d)^2-1) * hrel
    have dh := orderOf_dvd_of_pow_eq_one h4
    rw [ho] at dh
    have := Nat.le_of_dvd (by decide) dh
    omega
  · rw [h,Nat.cast_add,Nat.cast_one] at hrel
    have h6 : (z:ZMod d)^6 = 1 := by
      rw [show 6=2*3 by decide, pow_mul, hs]
      linear_combination (((z.natAbs:ZMod d)^3+1)*((z.natAbs:ZMod d)-1)) * hrel
    have dh := orderOf_dvd_of_pow_eq_one h6
    rw [ho] at dh
    have := Nat.le_of_dvd (by decide) dh
    omega

theorem negative_bound {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) {i : ℕ} (hi : i+2 ≤ n)
    (hneg : y (i+1) < 0) :
    ((y i).natAbs:ℝ) * ((y (i+1)).natAbs:ℝ)^2 * (y (i+2)).natAbs *
      (((y (i+1)).natAbs:ℝ)+1) < ((y (i+1)).natAbs:ℝ)^p := by
  let z := y (i+1)
  have hn : z = -(z.natAbs:ℤ) := by omega
  have hgeom : P p z * (z.natAbs+1 : ℤ) = (z.natAbs:ℤ)^p+1 := by
    have h0 : P p z * (z-1) = z^p - 1 := geom_sum_mul z p
    conv at h0 => lhs; rhs; lhs; rw [hn]
    conv at h0 => rhs; lhs; lhs; rw [hn]
    rw [(hp.odd_of_ne_two (by omega)).neg_pow] at h0
    linear_combination -h0
  unfold z at hgeom
  rw [← signedEq h hi] at hgeom
  have h0 := congrArg (fun x : ℤ => (x : ℝ)) hgeom
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_natCast] at h0
  let b : ℝ := (y (i+1)).natAbs
  let c : ℝ := (y i).natAbs
  let a : ℝ := (y (i+2)).natAbs
  have pb : 0 < b := by unfold b; exact_mod_cast (show 0 < (y (i+1)).natAbs by omega)
  have hc : 0 ≤ c*b*(b+1) := by unfold c; positivity
  have ha : 0 ≤ b*a*(b+1) := by unfold a; positivity
  unfold a at ha
  unfold c at hc
  unfold b at pb hc ha
  linarith only [h0, hc, ha, pb]

theorem ratio_log {x y : ℝ} (px : 0 < x) (py : 0 < y) :
    (y-x)/y ≤ log y - log x := by
  have h := log_le_sub_one_of_pos (show 0 < x/y by positivity)
  rw [log_div px.ne' py.ne'] at h
  rw [sub_div, div_self py.ne']
  linarith only [h]

private theorem base_large {p : ℕ} {w b c : ℝ} (hc : 2 ≤ c) (hw : c+2 ≤ w)
    (hb : 0 < b) (hu : (1+w*c)*(1+c*b)*(c-1) ≤ c^p) :
    log b < ((p:ℝ)-4)*log c := by
  have pc : 0 < c := by linarith only [hc]
  have pw : 0 < w := by linarith only [hw, hc]
  have pm : 0 < c-1 := by linarith only [hc]
  have left : (c+1)^2 ≤ 1+w*c := by
    linarith only [mul_le_mul_of_nonneg_right hw pc.le]
  have hlt : c^3 < (c+1)^2*(c-1) := by nlinarith only [hc]
  have ht : c^4*b < c^p := by
    calc
      _ = c^3*(c*b) := by ring
      _ < (c+1)^2*(c-1)*(c*b) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (c+1)^2*(c*b)*(c-1) := by ring
      _ ≤ (1+w*c)*(1+c*b)*(c-1) := by gcongr; linarith
      _ ≤ _ := hu
  have hlog := log_lt_log (by positivity) ht
  rw [log_mul (by positivity) hb.ne', log_pow, log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

private theorem base_negative {p : ℕ} {w b c : ℝ} (hc : 2 ≤ c) (hw : c+2 ≤ w)
    (hb : 0 < b) (hu : w*c^2*b*(c+1) < c^p) :
    log b + 2/(c+2) < ((p:ℝ)-4)*log c := by
  have pc : 0 < c := by linarith only [hc]
  have pw : 0 < w := by linarith only [hw, hc]
  have ht : (c+2)*c^3*b < c^p := by
    calc
      _ = (c+2)*c^2*b*c := by ring
      _ ≤ w*c^2*b*(c+1) := by gcongr; linarith
      _ < _ := hu
  have hlog := log_lt_log (by positivity) ht
  rw [log_mul (by positivity) hb.ne', log_mul (by positivity) (by positivity), log_pow, log_pow] at hlog
  push_cast at hlog
  have hr := ratio_log pc (show 0 < c+2 by positivity)
  rw [show c+2-c=2 by ring] at hr
  linarith only [hlog,hr]

private theorem base_margin {t b c : ℝ} (ht : 3 ≤ t) (hc : 2 ≤ c)
    (hcb : c+1 ≤ b) (hu : log b + 2/(c+2) < t*log c)
    (hcases : 3 ≤ c ∨ (c = 2 ∧ 7 ≤ t ∧ 11 ≤ b)) :
    log b/t + 1/(b-1) < log c := by
  have pt : 0 < t := by linarith only [ht]
  have pc : 0 < c := by linarith only [hc]
  have pb : 0 < b := by linarith only [hc,hcb]
  have pm : 0 < b-1 := by linarith only [hc,hcb]
  by_cases hbig : t*(c+2) ≤ 2*(b-1)
  · have hdiv : 1/(b-1) ≤ 2/(c+2)/t := by
      rw [div_div, div_le_div_iff₀ pm (by positivity)]
      linarith only [hbig]
    apply lt_of_le_of_lt (add_le_add_right hdiv _)
    rw [← add_div, div_lt_iff₀ pt]
    linarith only [hu]
  have hsmall : b ≤ t*c+1 := by
    linarith only [hbig, mul_le_mul_of_nonneg_left hc pt.le]
  rcases hcases with h3 | ⟨rfl,ht7,hb11⟩
  · have hb' : b ≤ t*c := by linarith only [hbig,ht,mul_le_mul_of_nonneg_left h3 pt.le]
    have hlog := log_le_log pb hb'
    rw [log_mul pt.ne' pc.ne'] at hlog
    have hδ : 1/(b-1) ≤ 1/3 := by
      exact (div_le_iff₀ pm).mpr (by linarith only [hcb,h3])
    have htan := log_le_sub_one_of_pos (show 0 < t/3 by positivity)
    rw [log_div pt.ne' (by norm_num)] at htan
    have hr : log t/t ≤ log 3/3 := by
      rw [div_le_iff₀ pt]
      linarith only [htan, mul_le_mul_of_nonneg_right log_three_gt_d9.le
        (show 0 ≤ t-3 by linarith only [ht]),ht]
    have hlog3 := log_le_log (by norm_num : (0:ℝ)<3) h3
    have hl : log c/t ≤ log c/3 := div_le_div_of_nonneg_left
      (log_nonneg (by linarith only [hc])) (by norm_num) ht
    have hh := div_le_div_of_nonneg_right hlog pt.le
    rw [add_div] at hh
    linarith only [hr,hδ,hlog3,hl,hh,log_three_gt_d9]
  · have hlog := log_le_sub_one_of_pos (show 0 < b/((2:ℝ)^4) by positivity)
    rw [log_div pb.ne' (by positivity), log_pow] at hlog
    push_cast at hlog
    have hδ : 1/(b-1) ≤ 1/10 := by
      exact (div_le_iff₀ pm).mpr (by linarith only [hb11])
    have hr : log b/t < 0.55 := by
      rw [div_lt_iff₀ pt]
      linarith only [hlog,hsmall,log_two_lt_d9,ht7]
    linarith only [hr,hδ,log_two_gt_d9]

theorem firstEstimate {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) :
    6 ≤ (y 2).natAbs ∧
    log (y 2).natAbs/((p:ℝ)-4) < log (y 1).natAbs ∧
    (0 < y 2 → log (y 2).natAbs/((p:ℝ)-4) + 1/(((y 2).natAbs:ℝ)-1) < log (y 1).natAbs) := by
  have hw := h.stop.resolve_left hne
  have hcb := h.inc 1 le_rfl h.len
  have ht := signedEq h (i := 0) h.len
  obtain ⟨hc,hb,htwo⟩ := posSize p hp hp7 (y 0) (y 1) (y 2) hw
    (h.nz 1 le_rfl (by have := h.len; omega)) hcb ht
  have hd : 1+((y 0).natAbs:ℤ)*(y 1).natAbs ∣ P p (y 1) := ⟨_, ht.symm⟩
  have hsep := stop_separation hp hp7 (y 1) _ hc hw hd
  have hw' : ((y 1).natAbs:ℝ)+2 ≤ (y 0).natAbs := by exact_mod_cast hsep
  have hc' : (2:ℝ) ≤ (y 1).natAbs := by exact_mod_cast hc
  have hb' : (6:ℝ) ≤ (y 2).natAbs := by exact_mod_cast hb
  have pt : 3 ≤ (p:ℝ)-4 := by
    have : (7:ℝ) ≤ p := by exact_mod_cast hp7
    linarith
  have pb : (0:ℝ) < (y 2).natAbs := by linarith
  refine ⟨hb, ?_, ?_⟩
  · have hu := (polyBounds hp hp7 (y 1) hc).2
    rw [← ht] at hu
    simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at hu
    have hl := base_large hc' hw' pb hu
    rw [div_lt_iff₀ (by linarith only [pt])]
    linarith only [hl]
  · intro hpos
    have hneg : y 1 < 0 := by
      have hal : y 1 * y 2 ≤ 0 := h.alt 1 h.len
      rcases mul_nonpos_iff.mp hal with h1|h1 <;> omega
    have hsmall := negative_bound h hp hp7 (i := 0) h.len hneg
    have hu := base_negative hc' hw' pb hsmall
    apply base_margin pt hc' (by exact_mod_cast Nat.succ_le_of_lt hcb) hu
    rcases (show 3 ≤ (y 1).natAbs ∨ (y 1).natAbs = 2 by omega) with h3 | h2
    · exact Or.inl (by exact_mod_cast h3)
    · obtain ⟨hp11,_,hb11⟩ := htwo h2
      have hp' : (11:ℝ) ≤ p := by exact_mod_cast hp11
      exact Or.inr ⟨by exact_mod_cast h2, by linarith only [hp'], by exact_mod_cast hp11.trans hb11⟩

end FT.Depth
namespace FT
open Real

/-- The entry at depth 1 is p − 4. Entry zero is unused. -/
noncomputable def depthExponent (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => (p:ℝ)-4
  | i+2 => (p:ℝ)-3-1/depthExponent p (i+1)

theorem depthExponent_bounds {p : ℕ} (hp7 : 7 ≤ p) (s : ℕ) (hs : 1 ≤ s) :
    (p:ℝ)-4 ≤ depthExponent p s ∧ depthExponent p s < lam p := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp7
  obtain ⟨hl,hll,_,he⟩ := lamFacts hp7
  induction s, hs using Nat.le_induction with
  | base => exact ⟨le_rfl,hll⟩
  | succ s hs ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hr : 1 < depthExponent p (j+1) := by linarith only [ih.1,hp']
    have hrl := one_div_lt_one_div_of_lt (by linarith only [hr] : 0 < depthExponent p (j+1)) ih.2
    have hh := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hr
    rw [depthExponent]
    constructor <;> linarith only [he,hrl,hh]

namespace Depth

private theorem stronger_error {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) {i : ℕ} (hi : 1 ≤ i) (hj : i+2 ≤ n)
    (hneg : y (i+1) < 0) :
    log (y (i+2)).natAbs + log (y i).natAbs - ((p:ℝ)-3)*log (y (i+1)).natAbs <
      -(1/(((y (i+1)).natAbs:ℝ)+1)) := by
  have pc : (0:ℝ) < (y i).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (h.nz i hi (by omega))
  have pb : (0:ℝ) < (y (i+1)).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (h.nz (i+1) (by omega) (by omega))
  have pa : (0:ℝ) < (y (i+2)).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (h.nz (i+2) (by omega) hj)
  have hl := log_lt_log (by positivity) (negative_bound h hp hp7 hj hneg)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) pa.ne',
    log_mul pc.ne' (by positivity), log_pow, log_pow] at hl
  push_cast at hl
  have hr := ratio_log pb (show 0 < ((y (i+1)).natAbs:ℝ)+1 by positivity)
  rw [add_sub_cancel_left] at hr
  linarith only [hl,hr]

private theorem nextEstimate {a b c L t u d : ℝ} (hl : 3.7 < L) (hu : 0 < u)
    (huL : u < L) (hstep : u = d - 1/t) (hb : 6 ≤ b)
    (hg : 6*L*b < a) (prev : log b / t < log c)
    (hen : log a + log c - d*log b < -(1/(b+1))) :
    log a/u + 1/(a-1) < log b := by
  have pm : 0 < a-1 := by nlinarith only [hg,hb,hl]
  have hc : 0 < b+1 := by linarith only [hb]
  have hh : 1/(a-1)*u < 1/(b+1) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ pm hc]
    linarith only [hg, mul_lt_mul_of_pos_right huL hc,
      mul_le_mul_of_nonneg_left hb (by linarith only [hl] : 0 ≤ L),hl]
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hu, sub_mul]
  have hr : log b * u = d*log b - log b/t := by rw [hstep]; ring
  rw [hr]
  linarith only [prev,hen,hh]

private theorem invariant {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0)
    (i : ℕ) (hi : 1 ≤ i) (hin : i+1 ≤ n) :
    6 ≤ (y (i+1)).natAbs ∧
    log (y (i+1)).natAbs/depthExponent p i < log (y i).natAbs ∧
    (0 < y (i+1) → log (y (i+1)).natAbs/depthExponent p i +
      1/(((y (i+1)).natAbs:ℝ)-1) < log (y i).natAbs) := by
  induction i, hi using Nat.le_induction with
  | base => exact firstEstimate h hp hp7 hne
  | succ i hi ih =>
    obtain ⟨h6,hprev,hstrong⟩ := ih (by omega)
    obtain ⟨hg,_,he⟩ := localStep h hp hp7 hi hin h6
    rw [(lamFacts hp7).2.2.2] at he
    have hb : (6:ℝ) ≤ (y (i+1)).natAbs := by exact_mod_cast h6
    have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp7
    have hb' := h.inc (i+1) (by omega) (by omega)
    have hu := depthExponent_bounds hp7 (i+1) (by omega)
    have puh : 0 < depthExponent p (i+1) := by linarith only [hu.1,hp']
    have heq : depthExponent p (i+1) = (p:ℝ)-3-1/depthExponent p i := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rfl
    refine ⟨h6.trans hb'.le, ?_⟩
    rcases lt_or_ge (y (i+1)) 0 with hneg | hpos
    · have hstep := nextEstimate (lamFacts hp7).1 puh hu.2 heq hb hg hprev
        (stronger_error h hp hp7 hi hin hneg)
      have ha : (6:ℝ) ≤ (y (i+2)).natAbs := by exact_mod_cast h6.trans hb'.le
      have hδ : 0 < 1/(((y (i+2)).natAbs:ℝ)-1) :=
        one_div_pos.mpr (by linarith only [ha])
      exact ⟨lt_trans (lt_add_of_pos_right _ hδ) hstep,fun _ => hstep⟩
    · have hplus := lt_of_le_of_ne hpos (h.nz (i+1) (by omega) (by omega)).symm
      refine ⟨?_,fun hpos' => False.elim (not_lt.mpr (h.alt (i+1) (by omega))
        (mul_pos hplus hpos'))⟩
      change log (y (i+2)).natAbs / depthExponent p (i+1) < log (y (i+1)).natAbs
      rw [div_lt_iff₀ puh,heq]
      have hh := hstrong hplus
      simp only [div_eq_mul_inv] at hh he ⊢
      linarith only [hh,he]

end Depth

/-- A nonzero stop gives the depth-specific exponent at the original endpoint. -/
theorem depthBound {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hne : y 0 ≠ 0) :
    log (y n).natAbs < depthExponent p (n-1) * log (y (n-1)).natAbs := by
  have hn := h.len
  have hi := Depth.invariant h hp hp7 hne (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hi
  have hl := (depthExponent_bounds hp7 (n-1) (by omega)).1
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp7
  rw [mul_comm]
  exact (div_lt_iff₀ (by linarith only [hp',hl])).mp hi.2.1

end FT
