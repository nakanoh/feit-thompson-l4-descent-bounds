module
public import Ft.Bounds
public import Ft.Reflect
public import Ft.Descent

@[expose] public section
namespace FT

private theorem centralGrow {p : ℕ} {c b a : ℝ} (hp : 7 ≤ p)
    (hb : 2 ≤ b) (ha : 0 ≤ a) (hcb : c+1 ≤ b)
    (he : b^p ≤ (1+c*b)*(1+b*a)*(b+1)) : 2*b < a := by
  by_contra! ha'
  have pb : 0 < b := by linarith
  have left : 1+c*b ≤ b^2 := by nlinarith
  have right : 1+b*a ≤ 9/4*b^2 := by nlinarith
  have last : b+1 ≤ 3/2*b := by linarith
  have h := mul_le_mul left right (by positivity) (by positivity)
  have h' := mul_le_mul h last (by positivity) (by positivity)
  have lower := pow_le_pow_right₀ (show 1 ≤ b by linarith) hp
  have hlt := mul_lt_mul_of_pos_right (show 27/8 < b^2 by nlinarith) (show 0 < b^5 by positivity)
  linarith only [lower, he, h', hlt]

private theorem centralStep {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) {i : ℕ} (hi : 2 ≤ i) (hin : i < n) :
    2*(y i).natAbs < (y (i+1)).natAbs := by
  have hcb := h.inc (i-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hcb
  have hnz := h.nz (i-1) (by omega) (by omega)
  have hb : 2 ≤ (y i).natAbs := by omega
  have hel := signedEq h (i := i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i), show i-1+2 = i+1 by omega] at hel
  have low := (polyBounds hp hp7 (y i) hb).1
  rw [← hel] at low
  simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at low
  have cb' : ((y (i-1)).natAbs:ℝ)+1 ≤ (y i).natAbs := by exact_mod_cast hcb
  have big := centralGrow hp7
    (show (2:ℝ) ≤ (y i).natAbs by exact_mod_cast hb)
    (by positivity : (0:ℝ) ≤ (y (i+1)).natAbs) cb' low
  exact_mod_cast big

private theorem centralMono {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    (y i).natAbs ≤ (y j).natAbs := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hle ih =>
    exact (ih (by omega)).trans (h.inc j (by omega) (by omega)).le

private theorem centralRange {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 3 ≤ n) :
    1 < (center y n).natAbs ∧ (center y n).natAbs < (y n).natAbs := by
  let i := (n-1)/2
  let j := n/2+1
  have hi : 1 ≤ i := by unfold i; omega
  have hj : 2 ≤ j := by unfold j; omega
  have hij : i < j := by unfold i j; omega
  have hjn : j < n := by unfold j; omega
  have hi' := h.inc i hi (by omega)
  have hcell := centralMono h (i := i+1) (j := j) (by omega) hij (by omega)
  have hnext := centralStep h hp hp7 hj hjn
  have hbound := centralMono h (i := j+1) (j := n) (by omega) hjn le_rfl
  change 1 < (y j - y i).natAbs ∧ (y j - y i).natAbs < (y n).natAbs
  refine ⟨?_, by omega⟩
  by_cases hstep : j = i+1
  · have hal := h.alt i (by omega)
    rw [← hstep] at hal
    have hnz := h.nz i hi (by omega)
    rcases mul_nonpos_iff.mp hal with h₁ | h₁ <;> omega
  · have htwo := h.inc (i+1) (by omega) (by omega)
    have hthree := centralMono h (i := i+1+1) (j := j) (by omega) (by omega) (by omega)
    omega

theorem properCenter (p q k n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq : p < q)
    (hk : 1 ≤ k) (y : ℕ → ℤ) (h : Path p n y) (hyq : y n = (q:ℤ))
    (hyk : y (n-1) = -(k:ℤ)) (hz : y 0 = 0) :
    ∃ N : ℕ, 1 < N ∧ N < q ∧ N ∣ q ∧ (3 ≤ n → N = (center y n).natAbs) := by
  have hn := h.len
  by_cases he : n = 2
  · subst n
    have eq := h.eqn 0 le_rfl
    change y 1 = -(k:ℤ) at hyk
    change (1-y 0*y 1)*(1-y 1*y 2) = P p (y 1) at eq
    rw [hz,hyk,hyq,zero_mul,sub_zero,one_mul,neg_mul,sub_neg_eq_add] at eq
    obtain ⟨N,hN,hqN,hd⟩ := pairComposite p q k hp hp7 hq hk eq
    exact ⟨N,hN,hqN,hd,by omega⟩
  · have hn3 : 3 ≤ n := by omega
    have hpos : ∀ i, i < n → 0 < 1-y i*y (i+1) := by
      intro i hi
      have := h.alt i hi
      omega
    have hd := reflect p n hp hp7 hn3 y hz h.nz hpos h.eqn
    obtain ⟨hlo,hhi⟩ := centralRange h hp hp7 hn3
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [hyq, Int.natAbs_natCast] at hd' hhi
    exact ⟨(center y n).natAbs,hlo,hhi,hd',fun _ => rfl⟩

end FT
