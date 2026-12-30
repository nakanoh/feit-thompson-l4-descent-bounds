module
public import Ft.Core

@[expose] public section
namespace FT
namespace Reflection

private theorem psucc (n : ℕ) (x : ℤ) : P (n+1) x = 1 + x * P n x := by
  unfold P
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]
  rw [add_comm]

private theorem pbase (n : ℕ) : P n 1 = n := by
  simp [P]

private theorem pmod (n : ℕ) {a b d : ℤ} (h : a ≡ b [ZMOD d]) :
    P n a ≡ P n b [ZMOD d] := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [psucc, psucc]
    exact (h.mul ih).add_left 1

/-- The polynomial divided difference of the two geometric sums. -/
private def slope (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => P k b + a * slope a b k

private theorem slope_id (n : ℕ) (a b : ℤ) :
    P n a - P n b = (a - b) * slope a b n := by
  induction n with
  | zero => simp [P, slope]
  | succ n ih =>
    rw [psucc, psucc, slope]
    linear_combination a * ih

private theorem slope_mod (n : ℕ) {a b d : ℤ}
    (ha : a ≡ 1 [ZMOD d]) (hb : b ≡ 1 [ZMOD d]) :
    slope a b n ≡ slope 1 1 n [ZMOD d] := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope, slope]
    exact (pmod n hb).add (ha.mul ih)

private theorem slope_one (n : ℕ) : 2 * slope 1 1 n = (n : ℤ) * (n - 1 : ℤ) := by
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope, pbase]
    push_cast
    linear_combination ih

private theorem slope_odd (p : ℕ) (ho : Odd p) :
    (p : ℤ) ∣ slope 1 1 p ∧ (p : ℤ) ∣ 1 - slope 1 1 (p-1) := by
  obtain ⟨k,rfl⟩ := ho.exists_bit1
  rw [Nat.add_sub_cancel]
  have h := slope_one (2*k+1)
  have j := slope_one (2*k)
  push_cast at h j ⊢
  constructor
  · refine ⟨(k : ℤ), ?_⟩
    linarith only [h]
  · refine ⟨1 - (k : ℤ), ?_⟩
    linarith only [j]

/-- The linear term at 1 already contains the prime. -/
private theorem no_square {p : ℕ} (hp : p.Prime) (ho : Odd p)
    {a : ℤ} (ha : a ≡ 1 [ZMOD (p : ℤ)]) : ¬ (p : ℤ) * p ∣ P p a := by
  have hs : (p : ℤ) ∣ slope a 1 p :=
    (slope_mod p ha .rfl).dvd_iff.mpr (slope_odd p ho).1
  have hdiv := mul_dvd_mul (Int.modEq_iff_dvd.mp ha.symm) hs
  rw [← slope_id, pbase] at hdiv
  intro he
  have h : (p : ℤ) * p ∣ (p : ℤ) := by
    simpa using dvd_sub he hdiv
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have this : (p : ℤ) ∣ (1 : ℤ) := (mul_dvd_mul_iff_left hn).mp (by simpa using h)
  exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast this))

/-- Remainder polynomial for the reciprocal identity, indexed by degree. -/
private def remP (y t : ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => P (k+1) t + y*t * remP y t k

private theorem rem_id (k : ℕ) (y t : ℤ) :
    P (k+1) t - t^k * P (k+1) y = (1-y*t) * remP y t k := by
  induction k with
  | zero => simp [P, remP]
  | succ k ih =>
    rw [remP, psucc (k+1) y, show P (k+1+1) t = t^(k+1) + P (k+1) t from geom_sum_succ',
      pow_succ]
    linear_combination y*t * ih

private theorem rem_mod (k : ℕ) {y t a b d : ℤ} (hy : y ≡ a [ZMOD d])
    (ht : t ≡ b [ZMOD d]) : remP y t k ≡ remP a b k [ZMOD d] := by
  induction k with
  | zero => simp [remP]
  | succ k ih =>
    rw [remP, remP]
    exact (pmod (k+1) ht).add ((hy.mul ht).mul ih)

private theorem reduced {p : ℕ} {x y z : ℤ} (hy : y ≠ 0)
    (h : (1-x*y)*(1-y*z) = P (p+1) y) :
    z*(1-x*y) = -x-P p y := by
  rw [psucc] at h
  apply mul_left_cancel₀ hy
  linear_combination -h

private theorem next_id {k : ℕ} {v y t z : ℤ} (ht : t ≠ 0) (hyt : 0 < 1-y*t)
    (hy : (1-v*y)*(1-y*t) = P (k+1) y)
    (hz : (1-y*t)*(1-t*z) = P (k+1) t) :
    z = -P k t - y * (t^k * (1-v*y) + remP y t k) := by
  have h := rem_id k y t
  rw [← hy] at h
  have hh : P (k+1) t = (1-y*t)*(t^k*(1-v*y)+remP y t k) := by
    linear_combination h
  apply mul_right_cancel₀ hyt.ne'
  rw [reduced ht hz]
  rw [psucc] at hh
  linear_combination -y * hh

private theorem unit_center {p : ℕ} (ho : Odd p) {A B d : ℤ}
    (hN : d ∣ B-A) (hH : d ∣ 1-A*B) (hP : d ∣ P p A) : A ≡ 1 [ZMOD d] := by
  have h2 : A^2 ≡ 1 [ZMOD d] := by
    rw [sq]
    exact ((Int.modEq_iff_dvd.mpr hN).mul_left A).trans (Int.modEq_iff_dvd.mpr hH)
  have h1 : A^p ≡ 1 [ZMOD d] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, ← geom_sum_mul]
    exact dvd_mul_of_dvd_left hP (A-1)
  obtain ⟨k,hk⟩ := ho.exists_bit1
  rw [hk, pow_succ, pow_mul] at h1
  have h3 := (h2.pow k).mul_right A
  rw [one_pow, one_mul] at h3
  exact h3.symm.trans h1

private theorem cancel_factor {p : ℕ} (hp : p.Prime)
    {N H U V : ℤ} (he : H*U = -N*V)
    (hg : Int.gcd N H = p) (hV : (p : ℤ) ∣ V) (hH : ¬ (p : ℤ) * p ∣ H) :
    N ∣ U := by
  have hd : (p : ℤ) ∣ H := by rw [← hg]; exact Int.gcd_dvd_right N H
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := hV
  have hgd : Int.gcd N u ∣ p := by
    rw [← hg, ← Int.natCast_dvd_natCast]
    refine Int.dvd_coe_gcd (Int.gcd_dvd_left N u) ?_
    rw [hu]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_right N u) _
  have hgu : Int.gcd N u = 1 := by
    rcases (Nat.dvd_prime hp).mp hgd with h|h
    · exact h
    · have hpu : (p : ℤ) ∣ u := by rw [← h]; exact Int.gcd_dvd_right N u
      exact (hH (hu.symm ▸ mul_dvd_mul (dvd_refl (p : ℤ)) hpu : (p : ℤ)*p ∣ H)).elim
  have hnp : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply Int.dvd_of_dvd_mul_right_of_gcd_one _ hgu
  refine ⟨-v, ?_⟩
  apply mul_left_cancel₀ hnp
  rw [hu, hv] at he
  linear_combination he

/-- The two central entries determine their outer neighbours modulo their difference,
including the case in which the central factor is a multiple of the prime. -/
private theorem odd_center {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    {L A B R : ℤ} (ha : A ≠ 0) (hb : B ≠ 0)
    (hl : (1-L*A)*(1-A*B) = P p A)
    (hr : (1-A*B)*(1-B*R) = P p B) :
    R ≡ L [ZMOD B-A] := by
  let H := 1-A*B
  let N := B-A
  let g := Int.gcd N H
  have ho := hp.odd_of_ne_two (by omega)
  have hP : H ∣ P p A := ⟨1-L*A, hl.symm.trans (mul_comm _ _)⟩
  have hN : (g : ℤ) ∣ N := Int.gcd_dvd_left N H
  have hH : (g : ℤ) ∣ H := Int.gcd_dvd_right N H
  have hA : A ≡ 1 [ZMOD (g : ℤ)] :=
    unit_center (B := B) ho hN hH (hH.trans hP)
  have hg : g ∣ p := by
    rw [← Int.natCast_dvd_natCast, ← pbase p]
    exact (pmod p hA).dvd_iff.mp (hH.trans hP)
  have hl' : (1-B*A)*(1-A*L) = P (p-1+1) A := by
    rw [Nat.sub_add_cancel (by omega), mul_comm B A, mul_comm A L, mul_comm, hl]
  have hr' : (1-A*B)*(1-B*R) = P (p-1+1) B := by
    rw [Nat.sub_add_cancel (by omega), hr]
  have he : H*(L-R) = -N*(1-slope A B (p-1)) := by
    dsimp [H, N]
    linear_combination (reduced ha hl') - (reduced hb hr') - (slope_id (p-1) A B)
  apply Int.modEq_iff_dvd.mpr
  rcases (Nat.dvd_prime hp).mp hg with h|h
  · apply Int.dvd_of_dvd_mul_right_of_gcd_one _ h
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl N)) _
  · have hB := (Int.modEq_iff_dvd.mpr (show (g : ℤ) ∣ B-A from hN)).symm.trans hA
    rw [h] at hA hB
    refine cancel_factor hp he h ?_ ?_
    · exact ((slope_mod (p-1) hA hB).sub_left 1).dvd_iff.mpr (slope_odd p ho).2
    · exact fun hsq => no_square hp ho hA (hsq.trans hP)

private theorem step {p : ℕ} (hp : 1 ≤ p) {N a b c d e f g h : ℤ}
    (h1 : (1-a*b)*(1-b*c) = P p b) (h2 : (1-b*c)*(1-c*d) = P p c)
    (h3 : (1-e*f)*(1-f*g) = P p f) (h4 : (1-f*g)*(1-g*h) = P p g)
    (hc : c ≠ 0) (hg : g ≠ 0) (hbc : 0 < 1-b*c) (hfg : 0 < 1-f*g)
    (hae : a ≡ e [ZMOD N]) (hbf : b ≡ f [ZMOD N]) (hcg : c ≡ g [ZMOD N]) :
    d ≡ h [ZMOD N] := by
  rw [← Nat.sub_add_cancel hp] at h1 h2 h3 h4
  rw [next_id hc hbc h1 h2, next_id hg hfg h3 h4]
  exact (pmod (p-1) hcg).neg.sub (hbf.mul
    (((hcg.pow (p-1)).mul ((hae.mul hbf).sub_left 1)).add (rem_mod (p-1) hbf hcg)))

private theorem extend {p n : ℕ} (hp : 1 ≤ p) (y : ℕ → ℤ)
    (hnz : ∀ i, 1 ≤ i → i ≤ n → y i ≠ 0)
    (hpos : ∀ i, i < n → 0 < 1-y i * y (i+1))
    (he : ∀ i, i+2 ≤ n → (1-y i*y (i+1))*(1-y (i+1)*y (i+2)) = P p (y (i+1)))
    {N : ℤ} (a b : ℕ) (hab : a+b+2 = n)
    (h0 : y a ≡ y (b+2) [ZMOD N]) (h1 : y (a+1) ≡ y (b+1) [ZMOD N])
    (h2 : y (a+2) ≡ y b [ZMOD N]) : y 0 ≡ y n [ZMOD N] := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add] at hab
    rw [hab] at h0
    exact h0
  | succ a ih =>
    apply ih (b+1) (by omega) _ h0 h1
    have hl := he (a+1) (by omega)
    have hr := he a (by omega)
    have ht := hpos (a+1) (by omega)
    rw [mul_comm (y (a+1)) (y (a+1+1)), mul_comm (y (a+1+1)) (y (a+1+2)), mul_comm] at hl
    rw [mul_comm (y a) (y (a+1)), mul_comm (y (a+1)) (y (a+2)), mul_comm] at hr
    rw [mul_comm] at ht
    exact step hp hl hr (he b (by omega)) (he (b+1) (by omega))
      (hnz (a+1) (by omega) (by omega)) (hnz (b+2) (by omega) (by omega))
      ht (hpos (b+1) (by omega)) h2 h1 h0

end Reflection

/-- The difference at the centre of a signed chain with a zero end divides
the other end, with no invertibility assumption at any of the interior steps. -/
theorem reflect (p n : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hn : 3 ≤ n)
    (y : ℕ → ℤ) (hz : y 0 = 0) (hnz : ∀ i, 1 ≤ i → i ≤ n → y i ≠ 0)
    (hpos : ∀ i, i < n → 0 < 1-y i * y (i+1))
    (he : ∀ i, i+2 ≤ n → (1-y i*y (i+1))*(1-y (i+1)*y (i+2)) = P p (y (i+1))) :
    center y n ∣ y n := by
  apply Int.modEq_zero_iff_dvd.mp
  apply Int.ModEq.symm
  rw [← hz]
  let a := n/2-1
  have hidx : n/2+1 = a+2 := by omega
  by_cases heven : n % 2 = 0
  · have hidx' : (n-1)/2 = a := by omega
    unfold center
    rw [hidx,hidx']
    exact Reflection.extend hp.pos y hnz hpos he a a (by omega)
      (Int.modEq_sub _ _).symm .rfl (Int.modEq_sub _ _)
  · have hidx' : (n-1)/2 = a+1 := by omega
    unfold center
    rw [hidx,hidx']
    have h := Reflection.odd_center hp hp7
      (hnz (a+1) (by omega) (by omega)) (hnz (a+2) (by omega) (by omega))
      (he a (by omega)) (he (a+1) (by omega))
    exact Reflection.extend hp.pos y hnz hpos he a (a+1) (by omega)
      h.symm (Int.modEq_sub _ _).symm (Int.modEq_sub _ _)

end FT
