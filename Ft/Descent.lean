module
public import Ft.Core

@[expose] public section
namespace FT

private theorem descGeom (p : ℕ) (z : ℤ) : P p z * (z - 1) = z ^ p - 1 :=
  geom_sum_mul z p

private theorem descSucc (p : ℕ) (z : ℤ) : P (p+1) z = z * P p z + 1 :=
  geom_sum_succ

private theorem descLast (p : ℕ) (z : ℤ) : P (p+1) z = z ^ p + P p z :=
  geom_sum_succ'

private theorem descPos (p : ℕ) (ho : Odd p) (z : ℤ) : 0 < P p z := by
  rcases lt_or_ge z 0 with hz | hz
  · have e := descGeom p z
    have h := ho.pow_neg hz
    by_contra! hnon
    have hmul := mul_nonneg_of_nonpos_of_nonpos hnon (show z - 1 ≤ 0 by omega)
    omega
  · cases p with
    | zero => simp at ho
    | succ m =>
      rw [descSucc]
      have hP : 0 ≤ P m z := Finset.sum_nonneg fun i _ => pow_nonneg hz i
      exact add_pos_of_nonneg_of_pos (mul_nonneg hz hP) zero_lt_one

private theorem descDiff (n : ℕ) (a b : ℤ) :
    1 - a*b ∣ P (n+1) b - b^n * P (n+1) a := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [descLast (n+1) b, descSucc (n+1) a, pow_succ]
    convert dvd_add ih (dvd_mul_right (1 - a*b) (b^n * P (n+1) a)) using 1
    ring

theorem reciprocalDiv (p : ℕ) (hp : 0 < p) (a b : ℤ)
    (hd : 1 - a*b ∣ P p a) : 1 - a*b ∣ P p b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h := dvd_add (descDiff n a b) (dvd_mul_of_dvd_right hd (b^n))
  rwa [sub_add_cancel] at h

private theorem descStep (p : ℕ) (hp : 0 < p) (ho : Odd p) (a b : ℤ)
    (hab : a*b ≤ 0) (hd : 1 - a*b ∣ P p b) :
    ∃ c : ℤ, b*c ≤ 0 ∧ (1-c*b)*(1-b*a) = P p b ∧ 1-b*c ∣ P p c := by
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := Int.pos_of_mul_pos_right (by rw [← ht]; exact descPos p ho b)
    (show 0 < 1-a*b by omega)
  have ht' : t = 1 - b * (-(P (p-1) b + a*t)) := by
    have h := descSucc (p-1) b
    rw [Nat.sub_add_cancel hp] at h
    linear_combination h - ht
  set c := -(P (p-1) b + a*t)
  have e : P p b = (1-b*c)*(1-b*a) := by
    calc
      _ = (1-a*b)*t := ht
      _ = (1-a*b)*(1-b*c) := congrArg ((1-a*b) * ·) ht'
      _ = _ := by ring
  refine ⟨c, by omega, ?_, reciprocalDiv p hp b c ⟨1-b*a, e⟩⟩
  rwa [mul_comm c b, eq_comm]

private theorem descStart (p : ℕ) (a b c : ℤ)
    (hb : b ≠ 0) (hlt : b.natAbs < a.natAbs) (hab : a*b ≤ 0)
    (hbc : b*c ≤ 0) (hs : c = 0 ∨ b.natAbs ≤ c.natAbs)
    (he : (1-c*b)*(1-b*a) = P p b) :
    ∃ (n : ℕ) (y : ℕ → ℤ), Path p n y ∧ y n = a ∧ y (n-1) = b := by
  have ha : a ≠ 0 := Int.natAbs_pos.mp (by omega)
  have hba : b*a ≤ 0 := mul_comm a b ▸ hab
  have hcb : c*b ≤ 0 := mul_comm b c ▸ hbc
  refine ⟨2, fun i => if i = 0 then c else if i = 1 then b else a, ?_, rfl, rfl⟩
  constructor
  · decide
  · exact hs
  · intro i hi hj
    interval_cases i
    · exact hb
    · exact ha
  · intro i hi hj
    have : i = 1 := by omega
    subst i
    exact hlt
  · intro i hi
    interval_cases i
    · exact hcb
    · exact hba
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact he

private theorem descAppend {p n : ℕ} {y : ℕ → ℤ} (h : Path p n y) (a : ℤ)
    (hlt : (y n).natAbs < a.natAbs) (ha : a * y n ≤ 0)
    (he : (1-y (n-1)*y n)*(1-y n*a) = P p (y n)) :
    ∃ (m : ℕ) (z : ℕ → ℤ), Path p m z ∧ z m = a ∧ z (m-1) = y n := by
  have hn := h.len
  let z : ℕ → ℤ := fun i => if i ≤ n then y i else a
  have old : ∀ i, i ≤ n → z i = y i := fun i hi => ite_eq_left hi
  have last : z (n+1) = a := ite_eq_right (by omega)
  refine ⟨n+1, z, ?_, last, old n le_rfl⟩
  constructor
  · omega
  · rw [old 0 (by omega), old 1 (by omega)]
    exact h.stop
  · intro i hi hj
    by_cases hb : i ≤ n
    · rw [old i hb]
      exact h.nz i hi hb
    · rw [show i = n+1 by omega, last]
      exact Int.natAbs_pos.mp (by omega)
  · intro i hi hj
    rw [old i (by omega)]
    by_cases hb : i < n
    · rw [old (i+1) (by omega)]
      exact h.inc i hi hb
    · rw [show i = n by omega, last]
      exact hlt
  · intro i hi
    rw [old i (by omega)]
    by_cases hb : i < n
    · rw [old (i+1) (by omega)]
      exact h.alt i hb
    · rw [show i = n by omega, last, mul_comm]
      exact ha
  · intro i hi
    rw [old i (by omega), old (i+1) (by omega)]
    by_cases hb : i+2 ≤ n
    · rw [old (i+2) hb]
      exact h.eqn i hb
    · rw [show i+2 = n+1 by omega, last, show i+1 = n by omega, show i = n-1 by omega]
      exact he

private theorem descAux (p : ℕ) (hp : 0 < p) (ho : Odd p) (a b : ℤ)
    (hb : b ≠ 0) (hlt : b.natAbs < a.natAbs) (hab : a*b ≤ 0)
    (hd : 1 - a*b ∣ P p b) :
    ∃ (n : ℕ) (y : ℕ → ℤ), Path p n y ∧ y n = a ∧ y (n-1) = b := by
  obtain ⟨c, hbc, he, hd'⟩ := descStep p hp ho a b hab hd
  by_cases hs : c = 0 ∨ b.natAbs ≤ c.natAbs
  · exact descStart p a b c hb hlt hab hbc hs he
  push Not at hs
  obtain ⟨n, y, h, hy, hz⟩ := descAux p hp ho b c hs.1 hs.2 hbc hd'
  subst b c
  exact descAppend h a hlt hab he
termination_by b.natAbs

theorem descend (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (_hq : p < q)
    (hk : 1 ≤ k) (hlt : k < q) (hd : (1+(k:ℤ)*q) ∣ P p q) :
    ∃ (n : ℕ) (y : ℕ → ℤ), Path p n y ∧ y n = q ∧ y (n-1) = -(k:ℤ) := by
  have hd' : 1 - (q:ℤ)*(-(k:ℤ)) ∣ P p q := by
    rw [show 1 - (q:ℤ)*(-(k:ℤ)) = 1 + (k:ℤ)*q by ring]
    exact hd
  refine descAux p hp.pos (hp.odd_of_ne_two (by omega)) q (-(k:ℤ)) ?_ ?_ ?_
    (reciprocalDiv p hp.pos q (-(k:ℤ)) hd')
  · omega
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast]
  · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)

private theorem descDouble (m : ℕ) (z : ℤ) (hz : z ≠ 1) :
    P (2*m) z = (z^m+1) * P m z := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
  rw [descGeom, mul_assoc, descGeom, Nat.mul_comm 2 m, pow_mul]
  ring

theorem pairComposite (p q k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (hq : p < q)
    (hk : 1 ≤ k) (he : 1+(k:ℤ)*q = P p (-(k:ℤ))) :
    ∃ N : ℕ, 1 < N ∧ N < q ∧ N ∣ q := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hm3 : 3 ≤ m := by omega
  have hq' : (q:ℤ) = -P (2*m) (-(k:ℤ)) := by
    rw [hm, descSucc] at he
    apply mul_left_cancel₀ (show (k:ℤ) ≠ 0 by omega)
    linear_combination he
  have hprod : (q:ℤ) * (k+1) = ((-(k:ℤ))^m)^2 - 1 := by
    have h := descGeom (2*m) (-(k:ℤ))
    rw [Nat.mul_comm 2 m, pow_mul] at h
    rw [hq', Nat.mul_comm 2 m]
    linear_combination h
  have hqnat : q * (k+1) = (k^m)^2 - 1 := by
    rw [show ((-(k:ℤ))^m)^2 = ((k:ℤ)^m)^2 by
      rw [← pow_mul, mul_comm m 2, pow_mul, neg_sq, ← pow_mul, mul_comm 2 m, pow_mul]] at hprod
    have hge : (1:ℕ) ≤ (k^m)^2 := one_le_pow₀ (one_le_pow₀ hk)
    exact_mod_cast hprod
  have hk2 : 2 ≤ k := by
    by_contra! hn
    have : k = 1 := by omega
    rw [this] at hqnat
    simp at hqnat
    omega
  have hlarge : k+2 < k^m := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ hk hm3)
    have h2 : 2 * k ≤ k^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right k h2]
  have hupper : k^m+1 < q := by
    by_contra! hn
    have h1 := Nat.mul_le_mul_right (k+1) hn
    have h2 := Nat.mul_lt_mul_of_pos_left (show k+1 < k^m-1 by omega) (show 0 < k^m+1 by omega)
    have h3 : (k^m+1)*(k^m-1) = (k^m)^2-1 := by
      rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq, Nat.add_comm (k^m) 1, Nat.add_sub_add_right]
    omega
  have habs : ((-(k:ℤ))^m).natAbs = k^m := by
    rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨((-(k:ℤ))^m+1).natAbs, by omega, by omega, ?_⟩
  rw [← Int.natAbs_natCast q, Int.natAbs_dvd_natAbs, hq', descDouble m _ (by omega), dvd_neg]
  exact dvd_mul_right _ _

end FT
