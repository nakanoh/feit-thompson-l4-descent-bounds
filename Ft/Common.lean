module
public import Ft.Main

@[expose] public section
namespace FT

private theorem commonOrder {p q ℓ : ℕ} (hp : p.Prime) (hq : q.Prime) (hℓ : ℓ.Prime)
    (hd : (ℓ:ℤ) ∣ P p q) (hd' : (ℓ:ℤ) ∣ P q p) : p ∣ ℓ-1 := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : ((P p q : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hz' : ((P q p : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'
  have hn : (q : ZMod ℓ) ≠ 1 := by
    intro h
    have h₀ : (p : ZMod ℓ) = 0 := by simpa [P, h] using hz
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    have he : P q p = (p:ℤ)*P m p + 1 := by rw [hm]; exact geom_sum_succ
    simp [he, h₀] at hz'
  have he : (q : ZMod ℓ)^p = 1 := by
    have h : P p q * ((q:ℤ)-1) = (q:ℤ)^p - 1 := geom_sum_mul _ _
    have h' := congrArg (fun x : ℤ => (x : ZMod ℓ)) h
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow,
      Int.cast_natCast, hz, zero_mul] at h'
    exact sub_eq_zero.mp h'.symm
  have hnz : (q : ZMod ℓ) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact zero_ne_one he
  have horder := ZMod.orderOf_dvd_card_sub_one hnz
  rwa [orderOf_eq_prime he hn] at horder

/-- Common prime factors satisfy both the order constraint and the individual divisor bounds. -/
theorem commonPrime (p q ℓ : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq' : q.Prime)
    (hq : p < q) (hℓ : ℓ.Prime) (hd : (ℓ:ℤ) ∣ P p q) (hd' : (ℓ:ℤ) ∣ P q p) :
    2*p*q ∣ ℓ-1 ∧
    1+(q:ℝ)^(1+1/lam p) * Real.exp (1/(8*Real.log q)) < (ℓ:ℝ) ∧
    (q < 2*p^2 → q < ((ℓ-1)/q)^(p-4) ∧ 1+(q:ℝ)^(1+1/((p:ℝ)-4)) < (ℓ:ℝ)) := by
  have hpℓ := commonOrder hp hq' hℓ hd hd'
  have hqℓ := commonOrder hq' hp hℓ hd' hd
  have hlarge := Nat.le_of_dvd (show 0 < ℓ-1 from Nat.sub_pos_of_lt hℓ.one_lt) hqℓ
  have he : 2 ∣ ℓ-1 := by
    obtain ⟨t, ht⟩ := hℓ.odd_of_ne_two (by omega)
    omega
  have c₂p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  have c₂q := Nat.coprime_two_left.mpr (hq'.odd_of_ne_two (by omega))
  have cpq := (Nat.coprime_primes hp hq').mpr hq.ne
  have h₂p := c₂p.mul_dvd_of_dvd_of_dvd he hpℓ
  have hfull := (Nat.coprime_mul_iff_left.mpr ⟨c₂q,cpq⟩).mul_dvd_of_dvd_of_dvd h₂p hqℓ
  let k := (ℓ-1)/q
  have hid : 1+k*q = ℓ := by unfold k; rw [Nat.div_mul_cancel hqℓ]; omega
  have hk : 1 ≤ k := Nat.div_pos hlarge hq'.pos
  have hd₁ : 1+(k:ℤ)*q ∣ P p q := by
    rw [show 1+(k:ℤ)*q = (ℓ:ℤ) by exact_mod_cast hid]
    exact hd
  have hid' : 1+(k:ℝ)*q = (ℓ:ℝ) := by exact_mod_cast hid
  have hg := primeGap p q k hp hp7 hq' hq hk hd₁
  have ha := expGap (by omega : 1 < q) hk hg
  rw [hid'] at ha
  refine ⟨hfull, ha, ?_⟩
  intro hregion
  have hb := smallRegion p q k hp hp7 hq' hq hk hd₁ hregion
  rwa [hid'] at hb

private theorem commonFactor (p q ℓ : ℕ) (hl : ℓ.Prime) (hq : 1 < q) (hql : q < ℓ)
    (hpow : (ℓ:ℤ) ∣ (q:ℤ)^p-1) : (ℓ:ℤ) ∣ P p q := by
  have he : P p q * ((q:ℤ)-1) = (q:ℤ)^p-1 := geom_sum_mul _ _
  rw [← he] at hpow
  rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd hpow with h | h
  · exact h
  · have ht := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast] at ht
    have := Nat.le_of_dvd (show 0 < ((q:ℤ)-1).natAbs by omega) ht
    omega

/-- The known example attains the lower bound from the two multiplicative orders. -/
theorem commonExample :
    Nat.Prime 17 ∧ Nat.Prime 3313 ∧ Nat.Prime 112643 ∧
    112643 = 1 + 2*17*3313 ∧ (112643:ℤ) ∣ P 17 3313 ∧ (112643:ℤ) ∣ P 3313 17 := by
  have hl : Nat.Prime 112643 := by norm_num
  refine ⟨by norm_num, by norm_num, hl, by decide, ?_, ?_⟩
  · exact commonFactor 17 3313 112643 hl (by decide) (by decide) (by decide)
  · apply commonFactor 3313 17 112643 hl (by decide) (by decide)
    have h₁ : (17:ℤ)^100 ≡ 98333 [ZMOD 112643] := by
      rw [Int.modEq_iff_dvd]
      decide
    have h₂ : (98333:ℤ)^33 * 17^13 ≡ 1 [ZMOD 112643] := by
      rw [Int.modEq_iff_dvd]
      decide
    have h₃ : (17:ℤ)^3313 ≡ 1 [ZMOD 112643] := by
      rw [show (3313:ℕ) = 100*33+13 by decide, pow_add, pow_mul]
      exact ((h₁.pow 33).mul_right ((17:ℤ)^13)).trans h₂
    exact Int.modEq_iff_dvd.mp h₃.symm

end FT
