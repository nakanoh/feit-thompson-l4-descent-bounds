module
public import Ft.Core

@[expose] public section
namespace FT

private theorem sizePrime (p : ℕ) (hp : p.Prime) (z : ℤ)
    (hn : ¬ (p:ℤ) ∣ z-1) (r : ℕ) (hr : r.Prime)
    (hd : (r:ℤ) ∣ P p z) : 1 ≡ r [MOD p] := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hzero : ((P p z : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have he : (z : ZMod r)^p = 1 := by
    have h : P p z * (z-1) = z^p - 1 := geom_sum_mul z p
    have h' := congrArg (fun x : ℤ => (x : ZMod r)) h
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow, hzero, zero_mul] at h'
    exact sub_eq_zero.mp h'.symm
  have hne : (z : ZMod r) ≠ 1 := by
    intro hz
    have hrp : r ∣ p := by
      apply (ZMod.natCast_eq_zero_iff p r).mp
      simpa [P, hz] using hzero
    have hd' : (r:ℤ) ∣ z-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [hz]
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp] at hd'
    exact hn hd'
  have hnz : (z : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact zero_ne_one he
  rw [Nat.modEq_iff_dvd' hr.one_lt.le]
  have h := ZMod.orderOf_dvd_card_sub_one hnz
  rwa [orderOf_eq_prime he hne] at h

theorem sizeDiv (p : ℕ) (hp : p.Prime) (z : ℤ) (hn : ¬ (p:ℤ) ∣ z-1)
    (d : ℕ) (hpos : 0 < d) (hd : (d:ℤ) ∣ P p z) : 1 ≡ d [MOD p] := by
  induction d using Nat.recOnMul with
  | zero => omega
  | one => rfl
  | prime r hr => exact sizePrime p hp z hn r hr hd
  | mul a b ha hb =>
    rw [Nat.cast_mul] at hd
    have x := ha (Nat.pos_of_mul_pos_right hpos) (dvd_of_mul_right_dvd hd)
    have y := hb (Nat.pos_of_mul_pos_left hpos) (dvd_of_mul_left_dvd hd)
    simpa only [one_mul] using x.mul y

private theorem sizeFactor (p : ℕ) (hp : p.Prime) (z : ℤ)
    (hz : 2 ≤ z.natAbs) (hzp : z.natAbs + 1 < p)
    (t : ℕ) (ht : 0 < t) (hd : 1+(z.natAbs:ℤ)*t ∣ P p z) : p ≤ t := by
  have hn : ¬ (p:ℤ) ∣ z-1 := by
    intro hd'
    have h := Int.natAbs_dvd_natAbs.mpr hd'
    rw [Int.natAbs_natCast] at h
    have h' := Nat.le_of_dvd (show 0 < (z-1).natAbs by omega) h
    omega
  have hx : 1 ≡ 1 + z.natAbs*t [MOD p] :=
    sizeDiv p hp z hn _ (by omega) (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hd)
  have hy : p ∣ z.natAbs*t := by
    have hv := (Nat.modEq_iff_dvd' (show 1 ≤ 1 + z.natAbs*t by omega)).mp hx
    simpa using hv
  rcases hp.dvd_mul.mp hy with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · exact Nat.le_of_dvd ht h

private theorem sizeTwo (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (a z b : ℤ) (ha : z.natAbs ≤ a.natAbs) (hz : z ≠ 0)
    (hb : z.natAbs < b.natAbs)
    (he : (1+(a.natAbs:ℤ)*z.natAbs)*(1+(z.natAbs:ℤ)*b.natAbs) = P p z) :
    2 ≤ z.natAbs := by
  by_contra! h
  have hz1 : z.natAbs = 1 := by omega
  rw [hz1] at he
  simp only [Nat.cast_one, one_mul, mul_one] at he
  rcases (show z = -1 ∨ z = 1 by omega) with rfl | rfl
  · have hv : P p (-1) = 1 := by
      have h1 : P p (-1) * (-1-1) = (-1:ℤ)^p-1 := geom_sum_mul (-1) p
      rw [(hp.odd_of_ne_two (by omega)).neg_pow, one_pow] at h1
      omega
    rw [hv] at he
    have hm : (1:ℤ) ≤ a.natAbs := by omega
    have hn : (1:ℤ) ≤ b.natAbs := by omega
    nlinarith
  · have hv : P p 1 = p := by simp [P]
    rw [hv] at he
    have hmul : (1+a.natAbs)*(1+b.natAbs) = p := by
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using he
    have hd : 1+a.natAbs ∣ p := hmul ▸ dvd_mul_right _ _
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · omega
    · nlinarith

theorem posSize (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (a z b : ℤ) (ha : z.natAbs ≤ a.natAbs) (hz : z ≠ 0)
    (hb : z.natAbs < b.natAbs)
    (he : (1+(a.natAbs:ℤ)*z.natAbs)*(1+(z.natAbs:ℤ)*b.natAbs) = P p z) :
    2 ≤ z.natAbs ∧ 6 ≤ b.natAbs ∧ (z.natAbs = 2 → 11 ≤ p ∧ p ≤ a.natAbs ∧ p ≤ b.natAbs) := by
  have hz2 := sizeTwo p hp hp7 a z b ha hz hb he
  have ha' : 1+(z.natAbs:ℤ)*a.natAbs ∣ P p z := by
    rw [← he, mul_comm (z.natAbs:ℤ) (a.natAbs:ℤ)]
    exact dvd_mul_right _ _
  have hb' : 1+(z.natAbs:ℤ)*b.natAbs ∣ P p z := by
    rw [← he]
    exact dvd_mul_left _ _
  refine ⟨hz2, ?_, ?_⟩
  · by_contra! h
    have := sizeFactor p hp z hz2 (by omega) _ (by omega) hb'
    omega
  · intro h
    have hpa := sizeFactor p hp z hz2 (by omega) _ (by omega) ha'
    have hpb := sizeFactor p hp z hz2 (by omega) _ (by omega) hb'
    refine ⟨?_, hpa, hpb⟩
    by_contra! hl
    have h7 : p = 7 := by
      interval_cases p
      · rfl
      all_goals exfalso; revert hp; decide
    subst p
    rw [h] at he
    have hv : P 7 z ≤ 127 := by
      rcases (show z = -2 ∨ z = 2 by omega) with rfl | rfl <;> decide
    have hm : (7:ℤ) ≤ a.natAbs := by omega
    have hn : (7:ℤ) ≤ b.natAbs := by omega
    norm_num at he
    nlinarith

end FT
