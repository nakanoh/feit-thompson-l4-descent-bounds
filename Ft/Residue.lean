module
public import Ft.Translate

@[expose] public section
namespace FT

private theorem residueCongr (n : ℕ) {x y d : ℤ} (h : x ≡ y [ZMOD d]) :
    P n x ≡ P n y [ZMOD d] := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have e (z : ℤ) : P (n+1) z = z * P n z + 1 := geom_sum_succ
    rw [e, e]
    exact (h.mul ih).add_right 1

/-- Shifting the input by a divisor preserves the geometric sum modulo that divisor. -/
private theorem residueRegular {p d : ℕ} (hp : p.Prime) (z : ℤ)
    (hd : (d:ℤ) ∣ P p z) (hn : ¬p ∣ d) : 1 ≡ d [MOD p] := by
  have hpos : 0 < d := Nat.pos_of_ne_zero (fun h => hn (by rw [h]; exact dvd_zero p))
  by_cases hz : (p:ℤ) ∣ z-1
  · have ha : z+(d:ℤ) ≡ z [ZMOD (d:ℤ)] := by
      rw [Int.modEq_iff_dvd, show z-(z+(d:ℤ)) = -(d:ℤ) by ring]
      exact dvd_neg.mpr (dvd_refl _)
    have hm : ¬(p:ℤ) ∣ z+(d:ℤ)-1 := by
      intro ht
      have hu := dvd_sub ht hz
      rw [show z+(d:ℤ)-1-(z-1) = (d:ℤ) by ring] at hu
      exact hn (by exact_mod_cast hu)
    exact sizeDiv p hp _ hm d hpos ((residueCongr p ha).dvd_iff.mpr hd)
  · exact sizeDiv p hp _ hz d hpos hd

/-- Twice the geometric sum, expanded at one through the linear term. -/
private theorem residueTaylor (z : ℤ) (n : ℕ) :
    (z-1)^2 ∣ 2*P n z - 2*n - (z-1)*n*((n:ℤ)-1) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have e : P (n+1) z = z * P n z + 1 := geom_sum_succ
    rw [e]
    push_cast
    convert dvd_add (dvd_mul_of_dvd_right ih z)
      (dvd_mul_right ((z-1)^2) ((n:ℤ)*(n-1))) using 1
    ring

private theorem residueSimple {p : ℕ} (hp : 7 ≤ p) (z : ℤ)
    (hz : (p:ℤ) ∣ z-1) : ¬(p:ℤ)^2 ∣ P p z := by
  intro hs
  have ht := dvd_trans (pow_dvd_pow_of_dvd hz 2) (residueTaylor z p)
  have hl : (p:ℤ)^2 ∣ (z-1)*p*((p:ℤ)-1) := by
    rw [sq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hz (dvd_refl _)) _
  have hu : (p:ℤ)^2 ∣ 2*(p:ℤ) := by
    convert dvd_sub (dvd_mul_of_dvd_right hs (2:ℤ)) (dvd_add ht hl) using 1
    ring
  rw [sq, mul_comm (2:ℤ)] at hu
  have hn : (p:ℤ) ≠ 0 := by omega
  have hv : p ∣ 2 := by exact_mod_cast (mul_dvd_mul_iff_left hn).mp hu
  have := Nat.le_of_dvd (by decide : 0 < 2) hv
  omega

private theorem residueEven {p q k : ℕ} (hp : Odd p) (hq : Odd q)
    (hd : 1+(k:ℤ)*q ∣ P p q) : 2 ∣ k := by
  by_contra hk
  have hq' : (q:ℤ) ≡ 1 [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨w, hw⟩ := hq
    omega
  have he : (2:ℤ) ∣ 1+(k:ℤ)*q := by
    obtain ⟨u,hu⟩ := hq
    have hq2 : (q:ℤ) = 2*u+1 := by omega
    rw [hq2]
    convert dvd_add (show (2:ℤ) ∣ 1+(k:ℤ) by omega) (dvd_mul_right (2:ℤ) ((k:ℤ)*u)) using 1
    ring
  have hu := (residueCongr p hq').dvd_iff.mp (he.trans hd)
  simp only [show P p 1 = p by simp [P]] at hu
  obtain ⟨w, hw⟩ := hp
  omega

private theorem residueExceptional (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hd : 1+(k:ℤ)*q ∣ P p q) (hex : p ∣ 1+k*q) :
    (p:ℤ)^2 ∣ (q:ℤ)+p-k-2 := by
  obtain ⟨d, hdq⟩ := hex
  have hid : 1+(k:ℤ)*q = (p:ℤ)*d := by exact_mod_cast hdq
  have hpq : (p:ℤ)*d ∣ P p q := hid ▸ hd
  have hq : (p:ℤ) ∣ (q:ℤ)-1 := by
    by_contra hn
    have hmod := sizeDiv p hp q hn p hp.pos (dvd_of_mul_right_dvd hpq)
    rw [Nat.modEq_iff_dvd' hp.one_lt.le] at hmod
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hmod
    omega
  have hnd : ¬p ∣ d := by
    intro h
    apply residueSimple hp7 q hq
    rw [sq]
    exact (mul_dvd_mul (dvd_refl _) (show (p:ℤ) ∣ d by exact_mod_cast h)).trans hpq
  have hd1 : 1 ≤ d := by
    by_contra! h
    exact hnd (by rw [show d = 0 by omega]; exact dvd_zero _)
  have hmod := residueRegular hp q (dvd_of_mul_left_dvd hpq) hnd
  rw [Nat.modEq_iff_dvd' hd1] at hmod
  have he : (p:ℤ) ∣ (d:ℤ)-1 := by
    have hcast : (p:ℤ) ∣ ((d-1 : ℕ) : ℤ) := by exact_mod_cast hmod
    simpa only [Nat.cast_sub hd1, Nat.cast_one] using hcast
  have hk : (p:ℤ) ∣ (k:ℤ)+1 := by
    convert dvd_sub (dvd_mul_right (p:ℤ) (d:ℤ)) (dvd_mul_of_dvd_right hq (k:ℤ)) using 1
    linarith only [hid]
  obtain ⟨u,hu⟩ := hk
  obtain ⟨w,hw⟩ := hq
  obtain ⟨v,hv⟩ := he
  refine ⟨u*w-v, ?_⟩
  calc
    (q:ℤ)+p-k-2 = ((k:ℤ)+1)*(q-1)-((1+(k:ℤ)*q)-p) := by ring
    _ = (p:ℤ)^2*(u*w-v) := by
      rw [hu, hw, hid, show (d:ℤ)=1+p*v by linarith only [hv]]
      ring

private theorem residueImpossible (p q k : ℕ) (hp : Odd p) (hq : Odd q) (hp7 : 7 ≤ p)
    (hmin : p ≤ k+1) (hkq : k < q) (hr : q < 2*p^2) (he : 2 ∣ k)
    (hmod : (p:ℤ)^2 ∣ (q:ℤ)+p-k-2) : False := by
  obtain ⟨t,ht⟩ := hmod
  have hr' : (q:ℤ) < 2*(p:ℤ)^2 := by exact_mod_cast hr
  have pp : 0 < (p:ℤ)^2 := by
    have : 0 < p := by omega
    positivity
  have h₁ : 0 < t := by
    by_contra! hu
    have := mul_nonpos_of_nonneg_of_nonpos pp.le hu
    omega
  have h₂ : t < 2 := by
    by_contra! hu
    have := mul_le_mul_of_nonneg_left hu pp.le
    linarith only [this, ht, hr', show (p:ℤ) ≤ (k:ℤ)+1 by omega]
  rw [show t = 1 by omega, mul_one] at ht
  have hodd : Odd (p^2) := hp.pow
  have hx : (p:ℤ)^2 = ((p^2 : ℕ):ℤ) := by simp
  rw [hx] at ht
  obtain ⟨r,hr₁⟩ := hp
  obtain ⟨s,hs⟩ := hq
  obtain ⟨u,hu⟩ := hodd
  omega

/-- A divisor with k below the prime argument in the region q below twice p squared
    has its multiplier divisible by twice p. -/
theorem residue (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hk : 1 ≤ k) (hd : 1+(k:ℤ)*q ∣ P p q)
    (hr : q < 2*p^2) (hkq : k < q) : 2*p ∣ k ∧ 2*p < q := by
  have po := hp.odd_of_ne_two (by omega)
  have qo := hq'.odd_of_ne_two (by omega)
  have he := residueEven po qo hd
  have hn : ¬p ∣ 1+k*q := by
    intro hex
    exact residueImpossible p q k po qo hp7 (minK p q k hp hq hq' hk hd) hkq hr he
      (residueExceptional p q k hp hp7 hd hex)
  have hmod := residueRegular hp q (by simpa using hd) hn
  rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left] at hmod
  have hpk : p ∣ k := by
    rcases hp.dvd_mul.mp hmod with h | h
    · exact h
    · rcases (Nat.dvd_prime hq').mp h with h|h <;> omega
  have hfull := (Nat.coprime_two_left.mpr po).mul_dvd_of_dvd_of_dvd he hpk
  exact ⟨hfull, (Nat.le_of_dvd hk hfull).trans_lt hkq⟩

end FT
