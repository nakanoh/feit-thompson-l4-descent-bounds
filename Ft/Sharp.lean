module
public import Ft.Descent
public import Ft.Step
public import Ft.Propagate
public import Ft.Initial

@[expose] public section
namespace FT.Sharp

/-- The integral forward step, on a pair satisfying reciprocal divisibility. -/
def forward (a b : ℤ) : ℤ :=
  -(P 6 b + a*(P 7 b / (1-a*b)))

def branch : ℕ → ℤ
  | 0 => 28
  | 1 => -4
  | n+2 => forward (branch n) (branch (n+1))

theorem advance (i : ℕ) : branch (i+2) = forward (branch i) (branch (i+1)) := by rw [branch]

theorem seed₀ : branch 0 = 28 := by rw [branch]
theorem seed₁ : branch 1 = -4 := by rw [branch]
theorem seed₂ : branch 2 = 7 := by
  rw [branch, seed₀, seed₁]
  norm_num [forward, P, Finset.sum_range_succ]

private theorem forward_eq (a b : ℤ) (hd : 1-a*b ∣ P 7 b) :
    (1-a*b)*(1-b*forward a b) = P 7 b := by
  have ht : (1-a*b)*(P 7 b/(1-a*b)) = P 7 b := Int.mul_ediv_cancel' hd
  have hs : P 7 b = b*P 6 b+1 := geom_sum_succ
  unfold forward
  linear_combination a*b*ht - (1-a*b)*hs

private theorem large_poly (b : ℤ) (hb : 7 ≤ b.natAbs) :
    (1+(b.natAbs:ℤ)^2)^2 < P 7 b := by
  let B : ℝ := b.natAbs
  have hb' : 7 ≤ B := by unfold B; exact_mod_cast hb
  have hp : 0 < B := by linarith only [hb']
  have t : B^7 ≤ (P 7 b:ℝ)*(B+1) :=
    (polyBounds (p := 7) (by decide) le_rfl b (by omega)).1
  have h₂ : 8 < B^2 := by nlinarith only [hb']
  have hlt : (1+B^2)^2*(B+1) < B^7 := by
    calc
      _ ≤ (2*B^2)^2*(2*B) := by gcongr <;> linarith only [hb',h₂]
      _ < B^7 := by linarith only [mul_lt_mul_of_pos_right h₂ (show 0 < B^5 by positivity)]
  have h : (1+B^2)^2 < (P 7 b:ℝ) :=
    (mul_lt_mul_iff_left₀ (show 0 < B+1 by positivity)).mp (hlt.trans_le t)
  have hr := Int.cast_lt (R := ℝ) (m := (1+(b.natAbs:ℤ)^2)^2) (n := P 7 b)
  apply hr.mp
  simp only [Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_natCast]
  exact h

private theorem forward_large {a b c : ℤ} (hb : 7 ≤ b.natAbs)
    (hab : a*b ≤ 0) (hlt : a.natAbs < b.natAbs)
    (he : (1-a*b)*(1-b*c) = P 7 b) :
    b*c < 0 ∧ b.natAbs < c.natAbs := by
  have h₁ : 1-a*b ≤ 1+(b.natAbs:ℤ)^2 := by
    have ht : -(a*b) = (a.natAbs:ℤ)*b.natAbs := by
      rw [← Nat.cast_mul, ← Int.natAbs_mul, Int.natCast_natAbs, abs_of_nonpos hab]
    rw [sub_eq_add_neg, ht, sq]
    have hle : (a.natAbs:ℤ) ≤ b.natAbs := by omega
    gcongr
  have h₂ : 1+(b.natAbs:ℤ)^2 < 1-b*c := by
    by_contra! hu
    have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-a*b by omega)
    have ht' := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+(b.natAbs:ℤ)^2 by positivity)
    rw [he] at ht
    exact (large_poly b hb).not_ge (by rw [sq (1+(b.natAbs:ℤ)^2)]; exact ht.trans ht')
  have hc : b*c < 0 := by linarith only [h₂, sq_nonneg (b.natAbs:ℤ)]
  refine ⟨hc, ?_⟩
  have ht : -(b*c) = (b.natAbs:ℤ)*c.natAbs := by
    rw [← Nat.cast_mul, ← Int.natAbs_mul, Int.natCast_natAbs, abs_of_nonpos hc.le]
  by_contra! hs
  have hu := mul_le_mul_of_nonneg_left (show (c.natAbs:ℤ) ≤ b.natAbs by omega)
    (show 0 ≤ (b.natAbs:ℤ) by omega)
  linarith only [h₂, ht, hu]

private theorem facts (i : ℕ) (hi : 1 ≤ i) :
    7 ≤ (branch (i+1)).natAbs ∧ branch i * branch (i+1) < 0 ∧
    (branch i).natAbs < (branch (i+1)).natAbs ∧
    1-branch i*branch (i+1) ∣ P 7 (branch (i+1)) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [seed₁, seed₂]
    norm_num [P, Finset.sum_range_succ]
  | succ i hi ih =>
    obtain ⟨hb,hneg,hlt,hd⟩ := ih
    have he := forward_eq _ _ hd
    rw [← advance i] at he
    obtain ⟨hs,ht⟩ := forward_large hb hneg.le hlt he
    refine ⟨hb.trans ht.le, hs, ht, reciprocalDiv 7 (by decide) _ _ ?_⟩
    exact ⟨1-branch i*branch (i+1), he.symm.trans (mul_comm _ _)⟩

theorem grows (i : ℕ) (hi : 1 ≤ i) : i < (branch i).natAbs := by
  induction i, hi using Nat.le_induction with
  | base => rw [seed₁]; decide
  | succ i hi ih =>
    have := (facts i hi).2.2.1
    omega

theorem divisible (i : ℕ) (hi : 1 ≤ i) :
    1-branch i*branch (i+1) ∣ P 7 (branch (i+1)) := (facts i hi).2.2.2

theorem path (n : ℕ) (hn : 2 ≤ n) : Path 7 n branch := by
  refine ⟨hn, Or.inr ?_, ?_, ?_, ?_, ?_⟩
  · rw [seed₀, seed₁]; decide
  · intro i hi _
    exact Int.natAbs_pos.mp (by have := grows i hi; omega)
  · intro i hi _
    exact (facts i hi).2.2.1
  · intro i _
    by_cases h : i = 0
    · subst i; rw [seed₀, seed₁]; decide
    · exact (facts i (by omega)).2.1.le
  · intro i _
    by_cases h : i = 0
    · subst i; rw [seed₀, seed₁, seed₂]; norm_num [P, Finset.sum_range_succ]
    · rw [advance i]
      exact forward_eq _ _ (divisible i (by omega))

theorem signs (m : ℕ) : 0 < branch (2*m) ∧ branch (2*m+1) < 0 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, seed₀, seed₁]
    decide
  | succ m ih =>
    have h₁ := (facts (2*m+1) (by omega)).2.1
    rw [show 2*m+1+1=2*(m+1) by omega] at h₁
    have hp : 0 < branch (2*(m+1)) := by
      by_contra! hn
      exact h₁.not_ge (mul_nonneg_of_nonpos_of_nonpos ih.2.le hn)
    refine ⟨hp, ?_⟩
    by_contra! hn
    exact (facts (2*(m+1)) (by omega)).2.1.not_ge (mul_nonneg hp.le hn)

end FT.Sharp

namespace FT.Sharp
open Real

private theorem gap_lower {L a b : ℝ} (hl : 3.7 < L) (hb : 1 ≤ b) (hab : b < a)
    (hh : 1/8 < (log b-log a/L-(5/3)/a)*(log a-log b/L)) :
    1/8 < (log b-log a/L)*log a := by
  have hpos : 0 < b := by linarith only [hb]
  have ha := hpos.trans hab
  have pl : 0 < L := by linarith only [hl]
  have hn := log_nonneg hb
  have h₁ : log b/L ≤ log b := (div_le_iff₀ pl).2 (by nlinarith only [hl, hn])
  have h₂ := sub_pos.mpr (h₁.trans_lt (log_lt_log hpos hab))
  have h₃ := pos_of_mul_pos_left (lt_trans (by norm_num : (0:ℝ)<1/8) hh) h₂.le
  apply hh.trans_le
  exact mul_le_mul (sub_le_self _ (by positivity)) (sub_le_self _ (div_nonneg hn pl.le)) h₂.le
    (h₃.le.trans (sub_le_self _ (by positivity)))

private theorem gap_upper {L a b c : ℝ} (hl : 3.7 < L) (hb : 6 ≤ b) (hba : b < a)
    (ha : 6*L*b < a) (he : -(25/12)/b ≤ log a + log c - (L+1/L)*log b)
    (hlo : 1/8 < (log b-log a/L)*log a)
    (hprev : (log c-log b/L+(5/2)/b)*log b < 6) :
    (log b-log a/L+(5/2)/a)*log a < 6 := by
  have pl : 0 < L := by linarith only [hl]
  have pb : 0 < b := by linarith only [hb]
  have pa := pb.trans hba
  have lb := log_pos (show 1 < b by linarith only [hb])
  have la := log_pos (show 1 < a by linarith only [hb,hba])
  have hq := pos_of_mul_pos_left (lt_trans (by norm_num : (0:ℝ)<1/8) hlo) la.le
  have hq' := (div_lt_iff₀ pl).mp (sub_pos.mp hq)
  have h₁ : L*((5/2)/a) < (5/12)/b := by
    rw [← mul_div_assoc, div_lt_div_iff₀ pa pb]
    linarith only [ha]
  have h₂ : L*(log b-log a/L+(5/2)/a) < log c-log b/L+(5/2)/b := by
    rw [mul_add, mul_sub, mul_div_cancel₀ _ pl.ne']
    rw [div_eq_mul_inv (5/12)] at h₁
    rw [div_eq_mul_inv (-(25/12))] at he
    rw [div_eq_mul_inv (5/2) b, div_eq_mul_inv (log b)]
    rw [div_eq_mul_inv (1:ℝ)] at he
    linarith only [he,h₁]
  have h₃ := mul_lt_mul_of_pos_left hq' (show 0 < log b-log a/L+(5/2)/a by positivity)
  linarith only [h₃, mul_lt_mul_of_pos_right h₂ lb, hprev]

private theorem first_upper :
    (log 4-log 7/lam 7+(5/2)/7)*log 7 < 6 := by
  have hl := (lamFacts (p:=7) le_rfl).1
  have pl : 0 < lam 7 := by linarith only [hl]
  have h₁ : log 4 < 1.4 := by
    rw [show (4:ℝ)=2^2 by norm_num, log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  have h₂ := log_le_log (show (0:ℝ)<7 by norm_num) (show (7:ℝ) ≤ 2^3 by norm_num)
  rw [log_pow] at h₂
  push_cast at h₂
  have h₃ := log_pos (show (1:ℝ)<7 by norm_num)
  have h₄ : log 4-log 7/lam 7+(5/2)/7 < 2 := by
    linarith only [h₁, div_pos h₃ pl]
  linarith only [mul_lt_mul_of_pos_right h₄ h₃, h₂, log_two_lt_d9]

private theorem invariant {n : ℕ} {y : ℕ → ℤ} (h : Path 7 n y)
    (h0 : y 0 = 28) (h1 : y 1 = -4) (h2 : y 2 = 7)
    (i : ℕ) (hi : 1 ≤ i) (hj : i+1 ≤ n) :
    6 ≤ (y (i+1)).natAbs ∧
    1/8 < (log (y i).natAbs-log (y (i+1)).natAbs/lam 7-(5/3)/((y (i+1)).natAbs:ℝ))*
      (log (y (i+1)).natAbs-log (y i).natAbs/lam 7) ∧
    (log (y i).natAbs-log (y (i+1)).natAbs/lam 7+(5/2)/((y (i+1)).natAbs:ℝ))*
      log (y (i+1)).natAbs < 6 := by
  have hl := (lamFacts (p := 7) le_rfl).1
  induction i, hi using Nat.le_induction with
  | base =>
    have init := initial h (by decide) le_rfl (by rw [h0]; decide)
    refine ⟨init.1, init.2, ?_⟩
    rw [show 1+1=2 by rfl, h1, h2]
    norm_num
    simpa only [show (5:ℝ)/2/7=5/14 by norm_num] using first_upper
  | succ i hi ih =>
    obtain ⟨hb,low,upp⟩ := ih (by omega)
    have hc : 1 ≤ (y i).natAbs := Int.natAbs_pos.mpr (h.nz i hi (by omega))
    have hcb := h.inc i hi (by omega)
    have hba := h.inc (i+1) (by omega) (by omega)
    obtain ⟨ha,elo,ehi⟩ := localStep h (by decide) le_rfl hi hj hb
    have hbr : (6:ℝ) ≤ (y (i+1)).natAbs := by exact_mod_cast hb
    have hbar : ((y (i+1)).natAbs:ℝ) < (y (i+2)).natAbs := by exact_mod_cast hba
    have low' := propagate _ _ _ _ hl hbr (by exact_mod_cast hc)
      (by exact_mod_cast hcb) ha elo ehi low
    exact ⟨hb.trans hba.le,low', gap_upper hl hbr hbar ha elo
      (gap_lower hl (by linarith only [hbr]) hbar low') upp⟩

theorem estimate {n : ℕ} {y : ℕ → ℤ} (h : Path 7 n y)
    (h0 : y 0 = 28) (h1 : y 1 = -4) (h2 : y 2 = 7) :
    1/8 < gap 7 (y n).natAbs (y (n-1)).natAbs ∧ gap 7 (y n).natAbs (y (n-1)).natAbs < 6 := by
  have hn := h.len
  have hh := invariant h h0 h1 h2 (n-1) (by omega) (by omega)
  have hcb := h.inc (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hh hcb
  obtain ⟨hb, low, upp⟩ := hh
  have hc : (1:ℝ) ≤ (y (n-1)).natAbs := by
    exact_mod_cast (show 1 ≤ (y (n-1)).natAbs from Int.natAbs_pos.mpr (h.nz _ (by omega) (by omega)))
  refine ⟨gap_lower (lamFacts (p := 7) le_rfl).1 hc (by exact_mod_cast hcb) low, ?_⟩
  have hbr : (6:ℝ) ≤ (y n).natAbs := by exact_mod_cast hb
  apply lt_of_le_of_lt _ upp
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (log_nonneg (by linarith only [hbr]))

end FT.Sharp

namespace FT

open Real Sharp

/-- Unbounded positive-end examples at p = 7 with a uniformly bounded gap. -/
theorem sharpWitness (N : ℕ) :
    ∃ q k n : ℕ, N < q ∧ 7 < q ∧ 1 ≤ k ∧ k < q ∧
      (1+(k:ℤ)*q) ∣ P 7 q ∧ Path 7 n branch ∧ branch 0 = 28 ∧
      branch n = q ∧ branch (n-1) = -(k:ℤ) ∧
      1/8 < gap 7 q k ∧ gap 7 q k < 6 := by
  let m := N+3
  let n := 2*(m+1)
  have hn : 8 ≤ n := by unfold n m; omega
  have hN : N < n := by unfold n m; omega
  let q := (branch n).natAbs
  let k := (branch (n-1)).natAbs
  have hq : n < q := grows n (by omega)
  have hk : n-1 < k := grows (n-1) (by omega)
  have hyq : branch n = q := (Int.natAbs_of_nonneg (signs (m+1)).1.le).symm
  have hneg : branch (n-1) < 0 := by
    rw [show n-1=2*m+1 by unfold n; omega]
    exact (signs m).2
  have hyk : branch (n-1) = -(k:ℤ) := by
    unfold k
    rw [Int.natCast_natAbs, abs_of_neg hneg, neg_neg]
  have H := path n (by omega)
  have hlt := H.inc (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hlt
  refine ⟨q,k,n,hN.trans hq,by omega,by omega,hlt,?_,H,seed₀,hyq,hyk,
    estimate H seed₀ seed₁ seed₂⟩
  have hd := divisible (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), hyq, hyk, neg_mul, sub_neg_eq_add] at hd
  exact hd

/-- Hence no fixed positive addition to the exponent is valid on this domain. -/
theorem sharpExponent (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ q k n : ℕ, N < q ∧ 7 < q ∧ 1 ≤ k ∧ k < q ∧ (1+(k:ℤ)*q) ∣ P 7 q ∧
      Path 7 n branch ∧ branch 0 = 28 ∧ branch n = q ∧ branch (n-1) = -(k:ℤ) ∧
      (k : ℝ) < (q:ℝ) ^ (1/lam 7 + ε) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (6/ε+1))
  obtain ⟨q,k,n,hq,h7,hk,hkq,hd,hy,hz,ha,hb,_,hu⟩ := sharpWitness (max N M)
  refine ⟨q,k,n,lt_of_le_of_lt (le_max_left _ _) hq,h7,hk,hkq,hd,hy,hz,ha,hb,?_⟩
  have pq : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have pk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog := log_lt_log (exp_pos _) (hM.trans (show (M:ℝ) < q by exact_mod_cast (by omega : M < q)))
  rw [log_exp] at hlog
  have h1 : 1 < log q := by linarith only [hlog, show 0 < (6:ℝ)/ε by positivity]
  have h6 : 6 < ε*log q := by
    have ht : 6/ε < log q := by linarith only [hlog]
    linarith only [(div_lt_iff₀ hε).mp ht]
  apply (log_lt_log_iff pk (rpow_pos_of_pos pq _)).mp
  rw [log_rpow pq]
  unfold gap at hu
  have hu' : log k - log q / lam 7 < 6 := by
    by_contra! hh
    linarith only [hu,mul_le_mul_of_nonneg_right hh (by linarith only [h1] : 0 ≤ log q),h1]
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  linarith only [hu', h6]

end FT
