import Mathlib

/-!
# Adam Berger — PPP i specjalne prawe P2 pod BH
Wersja 2.0, 9 grudnia 2026. Część algebraiczna z zatwierdzonej wersji H v3.
Jawne parametry analityczne: WindowScale, MertensInputs i dodatniość S.
Nie są to dodatkowe nierozwiązane hipotezy matematyczne, ale nie są dowiedzione w tym pliku.
PL v1: kompilacja bez błędów; v2 usuwa zgłoszone ostrzeżenia, wymaga ponownej kompilacji.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace BergerPPP_BH

def poly {S : Type*} [CommRing S] (a b : S) (d : ℕ) : Polynomial S :=
  Polynomial.C a * Polynomial.X ^ d + Polynomial.C b

theorem poly_degree {S : Type*} [CommRing S] [Nontrivial S]
    (a b : S) (d : ℕ) (ha : a ≠ 0) : (poly a b d).natDegree = d := by
  unfold poly
  rw [Polynomial.natDegree_add_C,
    Polynomial.natDegree_mul_X_pow d (by simpa using ha)]; simp

theorem poly_leading {S : Type*} [CommRing S] [Nontrivial S]
    (a b : S) (d : ℕ) (ha : a ≠ 0) (hd : 0 < d) :
    (poly a b d).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, poly_degree a b d ha]
  simp [poly, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C, Nat.ne_of_gt hd]

def pL : Polynomial ℤ := poly 6 (-1) 1
def pC : Polynomial ℤ := poly 12 (-1) 2
def pR : Polynomial ℤ := poly 6 1 1

def forms : Fin 3 → Polynomial ℤ := ![pL, pC, pR]

theorem pL_degree : pL.natDegree = 1 := by
  exact poly_degree 6 (-1) 1 (by norm_num)

theorem pC_degree : pC.natDegree = 2 := by
  exact poly_degree 12 (-1) 2 (by norm_num)

theorem pR_degree : pR.natDegree = 1 := by
  exact poly_degree 6 1 1 (by norm_num)

theorem pL_leading : pL.leadingCoeff = 6 := by
  exact poly_leading 6 (-1) 1 (by norm_num) (by decide)

theorem pC_leading : pC.leadingCoeff = 12 := by
  exact poly_leading 12 (-1) 2 (by norm_num) (by decide)

theorem pR_leading : pR.leadingCoeff = 6 := by
  exact poly_leading 6 1 1 (by norm_num) (by decide)

theorem pL_map : Polynomial.map (algebraMap ℤ ℚ) pL = poly (6 : ℚ) (-1) 1 := by
  simp [pL, poly, Polynomial.C_ofNat]

theorem pC_map : Polynomial.map (algebraMap ℤ ℚ) pC = poly (12 : ℚ) (-1) 2 := by
  simp [pC, poly, Polynomial.C_ofNat]

theorem pR_map : Polynomial.map (algebraMap ℤ ℚ) pR = poly (6 : ℚ) 1 1 := by
  simp [pR, poly, Polynomial.C_ofNat]

theorem pL_irreducible : Irreducible (Polynomial.map (algebraMap ℤ ℚ) pL) := by
  rw [pL_map]
  apply Polynomial.irreducible_of_natDegree_eq_one
  exact poly_degree 6 (-1) 1 (by norm_num)

theorem pR_irreducible : Irreducible (Polynomial.map (algebraMap ℤ ℚ) pR) := by
  rw [pR_map]
  apply Polynomial.irreducible_of_natDegree_eq_one
  exact poly_degree 6 1 1 (by norm_num)

-- Pierwiastek wymierny 12 X² - 1 dawałby (6 X)² = 3.
theorem three_not_square_rat : ¬ IsSquare (3 : ℚ) := by
  rintro ⟨r, hr⟩
  have hmul : r * r = (3 : ℚ) := hr.symm
  have hs : Rat.sqrt (3 : ℚ) = 1 := by
    rw [Rat.sqrt_ofNat]
    have hn : Nat.sqrt 3 = 1 := by
      symm
      exact Nat.eq_sqrt.mpr (by norm_num)
    rw [hn]; norm_num
  have habs := Rat.sqrt_eq r
  rw [hmul, hs] at habs
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at habs
    rw [← habs] at hmul
    norm_num at hmul
  · rw [abs_of_nonpos h0] at habs
    have he : r = -1 := by linarith
    rw [he] at hmul
    norm_num at hmul

theorem pC_no_rat_root (x : ℚ) : ¬ (poly (12 : ℚ) (-1) 2).IsRoot x := by
  intro hx
  change (poly (12 : ℚ) (-1) 2).eval x = 0 at hx
  have h : 12 * x ^ 2 - 1 = 0 := by
    simpa [poly, sub_eq_add_neg] using hx
  apply three_not_square_rat
  exact ⟨6 * x, by nlinarith⟩

theorem pC_irreducible : Irreducible (Polynomial.map (algebraMap ℤ ℚ) pC) := by
  rw [pC_map]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [poly_degree (12 : ℚ) (-1) 2 (by norm_num)]
    decide
  · exact pC_no_rat_root

theorem forms_algebra (i : Fin 3) :
    0 < (forms i).natDegree ∧ 0 < (forms i).leadingCoeff ∧
      Irreducible (Polynomial.map (algebraMap ℤ ℚ) (forms i)) := by
  fin_cases i
  · change 0 < pL.natDegree ∧ 0 < pL.leadingCoeff ∧ _
    exact ⟨by norm_num [pL_degree], by norm_num [pL_leading], pL_irreducible⟩
  · change 0 < pC.natDegree ∧ 0 < pC.leadingCoeff ∧ _
    exact ⟨by norm_num [pC_degree], by norm_num [pC_leading], pC_irreducible⟩
  · change 0 < pR.natDegree ∧ 0 < pR.leadingCoeff ∧ _
    exact ⟨by norm_num [pR_degree], by norm_num [pR_leading], pR_irreducible⟩

-- 3. Dopuszczalność lokalna. Jeden świadek dla każdej pierwszej: t = 0.
theorem forms_at_zero (i : Fin 3) : ((forms i).eval 0).natAbs = 1 := by
  fin_cases i <;> norm_num [forms, pL, pC, pR, poly]

theorem local_admissibility (p : ℕ) (hp : Nat.Prime p) :
    ∃ t : ℤ, ∀ i, ¬ p ∣ ((forms i).eval t).natAbs := by
  refine ⟨0, ?_⟩
  intro i hdiv
  rw [forms_at_zero] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

-- 4. Ramiona naturalne i Reguła Krzyża. Tożsamości dla m ≥ 1.
def L (m : ℕ) : ℕ := 6 * m - 1
def C (m : ℕ) : ℕ := 12 * m ^ 2 - 1
def R (m : ℕ) : ℕ := 6 * m + 1
def N (m : ℕ) : ℕ := 3 * C m

def PPP (m : ℕ) : Prop := Nat.Prime (L m) ∧ Nat.Prime (C m) ∧ Nat.Prime (R m)

theorem arm_bounds (m : ℕ) (hm : 1 ≤ m) : 2 ≤ L m ∧ 2 ≤ C m ∧ 2 ≤ R m := by
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  unfold L C R
  omega

theorem cast_L (m : ℕ) (hm : 1 ≤ m) : (L m : ℤ) = 6 * (m : ℤ) - 1 := by
  unfold L
  rw [Nat.cast_sub (show 1 ≤ 6 * m by omega)]
  push_cast; rfl

theorem cast_C (m : ℕ) (hm : 1 ≤ m) : (C m : ℤ) = 12 * (m : ℤ) ^ 2 - 1 := by
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  unfold C
  rw [Nat.cast_sub (show 1 ≤ 12 * m ^ 2 by omega)]
  push_cast; rfl

theorem cast_R (m : ℕ) : (R m : ℤ) = 6 * (m : ℤ) + 1 := by
  unfold R
  push_cast; rfl

theorem eval_L (m : ℕ) (hm : 1 ≤ m) : (pL.eval (m : ℤ)).toNat = L m := by
  have he : pL.eval (m : ℤ) = (L m : ℤ) := by
    rw [cast_L m hm]
    simp [pL, poly, sub_eq_add_neg]
  rw [he]; simp

theorem eval_C (m : ℕ) (hm : 1 ≤ m) : (pC.eval (m : ℤ)).toNat = C m := by
  have he : pC.eval (m : ℤ) = (C m : ℤ) := by
    rw [cast_C m hm]
    simp [pC, poly, sub_eq_add_neg]
  rw [he]; simp

theorem eval_R (m : ℕ) : (pR.eval (m : ℤ)).toNat = R m := by
  have he : pR.eval (m : ℤ) = (R m : ℤ) := by
    rw [cast_R m]
    simp [pR, poly]
  rw [he]; simp

theorem cross_identity (m : ℕ) (hm : 1 ≤ m) : N m + 2 = L m * R m := by
  have he : (3 : ℤ) * (C m : ℤ) + 2 = (L m : ℤ) * (R m : ℤ) := by
    rw [cast_C m hm, cast_L m hm, cast_R m]
    ring
  unfold N
  exact_mod_cast he

theorem arms_gap (m : ℕ) (hm : 1 ≤ m) : L m + 2 = R m := by
  unfold L R
  omega

-- 5. Dokładne semipierwsze z krotnościami (kwadraty są dopuszczalne).
def P2 (n : ℕ) : Prop := ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p * q

def SpecialP2P2 (m : ℕ) : Prop := P2 (N m) ∧ P2 (N m + 2)
def SpecialRightP2 (m : ℕ) : Prop := P2 (L m * R m)

-- Iloczyn dwóch liczb ≥ 2 jest dokładną semipierwszą wtedy i tylko wtedy, gdy obie są pierwsze.
theorem p2_mul_iff (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    P2 (a * b) ↔ Nat.Prime a ∧ Nat.Prime b := by
  constructor
  · rintro ⟨p, q, hp, hq, he⟩
    have hdiv : p ∣ a * b := ⟨q, he⟩
    rcases hp.dvd_mul.mp hdiv with hpa | hpb
    · obtain ⟨k, hk⟩ := hpa
      have he' : p * (k * b) = p * q := by
        simpa [hk, mul_assoc] using he
      have hkb : k * b = q := mul_left_cancel₀ hp.ne_zero he'
      have hbq : b = q := (hq.eq_one_or_self_of_dvd b
        ⟨k, by simpa [mul_comm] using hkb.symm⟩).resolve_left (by omega)
      have hk1 : k = 1 := by
        apply mul_right_cancel₀ hq.ne_zero
        simpa [hbq] using hkb
      exact ⟨by simpa [hk, hk1] using hp, by simpa [hbq] using hq⟩
    · obtain ⟨k, hk⟩ := hpb
      have he' : p * (k * a) = p * q := by
        calc
          p * (k * a) = a * b := by rw [hk]; ring
          _ = p * q := he
      have hka : k * a = q := mul_left_cancel₀ hp.ne_zero he'
      have haq : a = q := (hq.eq_one_or_self_of_dvd a
        ⟨k, by simpa [mul_comm] using hka.symm⟩).resolve_left (by omega)
      have hk1 : k = 1 := by
        apply mul_right_cancel₀ hq.ne_zero
        simpa [haq] using hka
      exact ⟨by simpa [haq] using hq, by simpa [hk, hk1] using hp⟩
  · rintro ⟨hp, hq⟩
    exact ⟨a, b, hp, hq, rfl⟩

theorem left_p2_iff (m : ℕ) (hm : 1 ≤ m) : P2 (N m) ↔ Nat.Prime (C m) := by
  unfold N
  rw [p2_mul_iff 3 (C m) (by decide) (arm_bounds m hm).2.1]
  exact ⟨fun h => h.2, fun h => ⟨Nat.prime_three, h⟩⟩

theorem right_p2_iff (m : ℕ) (hm : 1 ≤ m) :
    SpecialRightP2 m ↔ Nat.Prime (L m) ∧ Nat.Prime (R m) := by
  unfold SpecialRightP2
  exact p2_mul_iff (L m) (R m) (arm_bounds m hm).1 (arm_bounds m hm).2.2

theorem ppp_iff_special_p2p2 (m : ℕ) (hm : 1 ≤ m) : PPP m ↔ SpecialP2P2 m := by
  unfold PPP SpecialP2P2
  rw [left_p2_iff m hm, cross_identity m hm]
  rw [p2_mul_iff (L m) (R m) (arm_bounds m hm).1 (arm_bounds m hm).2.2]
  constructor
  · rintro ⟨hl, hc, hr⟩
    exact ⟨hc, hl, hr⟩
  · rintro ⟨hc, hl, hr⟩
    exact ⟨hl, hc, hr⟩

-- Pierwsze przecięcie CRT: żaden dalszy punkt tego konkretnego toru nie jest P2.
def U (m t : ℕ) : ℕ := C m + 12 * (L m * R m) * t

theorem crt_identity (m t : ℕ) (hm : 1 ≤ m) :
    3 * U m t + 2 = (L m * R m) * (36 * t + 1) := by
  have hx : 3 * C m + 2 = L m * R m := cross_identity m hm
  calc
    3 * U m t + 2 = (3 * C m + 2) + 36 * (L m * R m) * t := by
      unfold U
      ring
    _ = (L m * R m) * (36 * t + 1) := by rw [hx]; ring

theorem first_crt_intersection (m t : ℕ) (hm : 1 ≤ m)
    (hl : Nat.Prime (L m)) (hr : Nat.Prime (R m)) :
    P2 (3 * U m t + 2) ↔ t = 0 := by
  rw [crt_identity m t hm]
  constructor
  · intro hs
    by_contra ht
    have ht2 : 2 ≤ 36 * t + 1 := by omega
    obtain ⟨hL, _, hR⟩ := arm_bounds m hm
    have hA : 2 ≤ L m * R m := by
      have h := Nat.mul_le_mul hL hR
      omega
    have hp := ((p2_mul_iff _ _ hA ht2).mp hs).1
    have he := hp.eq_one_or_self_of_dvd (L m) ⟨R m, rfl⟩
    rcases he with he | he
    · omega
    · have hcancel : L m * 1 = L m * R m := by simpa using he
      have hr1 : 1 = R m := mul_left_cancel₀ hl.ne_zero hcancel
      omega
  · intro ht
    subst t
    simp only [Nat.mul_zero, zero_add, mul_one]
    exact ⟨L m, R m, hl, hr, rfl⟩

theorem center_mod12 (m : ℕ) (hm : 1 ≤ m) : C m % 12 = 11 := by
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  unfold C
  omega

def Twin (p : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime (p + 2)

theorem right_implies_twin (m : ℕ) (hm : 1 ≤ m) (hs : SpecialRightP2 m) : Twin (L m) := by
  obtain ⟨hl, hr⟩ := (right_p2_iff m hm).mp hs
  unfold Twin
  rw [arms_gap m hm]
  exact ⟨hl, hr⟩

theorem unbounded_right_implies_unbounded_twins
    (h : ∀ A : ℕ, ∃ m : ℕ, A < m ∧ SpecialRightP2 m) :
    ∀ A : ℕ, ∃ p : ℕ, A < p ∧ Twin p := by
  intro A
  obtain ⟨m, hm, hs⟩ := h A
  refine ⟨L m, ?_, right_implies_twin m (by omega) hs⟩
  unfold L
  omega

open Filter
open scoped Topology BigOperators

-- Dokładne okno i prawe specjalne P2.
def W (a : ℕ) : ℕ := Nat.sqrt (3 * a ^ 2 + a)
def inWindow (a m : ℕ) : Prop := a < m ∧ m ≤ W a
def Q (m : ℕ) : ℕ := L m * R m
def zCut (a : ℕ) : ℕ := Nat.sqrt (6 * W a + 1) + 1
def ZCut (a : ℕ) : ℕ := 6 * a - 1

theorem W_ge (a : ℕ) : a ≤ W a := by
  unfold W
  apply Nat.le_sqrt'.2
  omega

theorem W_iff (a m : ℕ) : m ≤ W a ↔ m ^ 2 ≤ 3 * a ^ 2 + a := by
  exact Nat.le_sqrt'

theorem window_center_bound (a m : ℕ) (h : inWindow a m) : C m < (6 * a + 1) ^ 2 := by
  have hm := (W_iff a m).mp h.2
  have hma := h.1
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  unfold C
  rw [show (6 * a + 1) ^ 2 = 36 * a ^ 2 + 12 * a + 1 by ring]
  omega

theorem window_right_identity (m : ℕ) (hm : 1 ≤ m) : Q m = 36 * m ^ 2 - 1 := by
  have hsq : 1 ≤ m ^ 2 := by
    have hp : 0 < m ^ 2 := pow_pos (by omega) _
    omega
  have h := cross_identity m hm
  unfold N C at h
  unfold Q
  omega

theorem ppp_implies_right (m : ℕ) (hm : 1 ≤ m) (h : PPP m) : SpecialRightP2 m :=
  (right_p2_iff m hm).2 ⟨h.1, h.2.2⟩

-- Globalny licznik i różnica liczników.
def SievePPP (a m : ℕ) : Prop :=
  (∀ p : ℕ, Nat.Prime p → p ≤ zCut a → ¬ p ∣ L m ∧ ¬ p ∣ R m) ∧
  (∀ p : ℕ, Nat.Prime p → p ≤ ZCut a → ¬ p ∣ C m)

theorem prime_from_sqrt_sieve (n b : ℕ) (hn : 2 ≤ n) (hb : Nat.sqrt n ≤ b)
    (h : ∀ p : ℕ, Nat.Prime p → p ≤ b → ¬ p ∣ n) : Nat.Prime n := by
  by_contra hc
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hq := Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (show 0 < n by omega) hc)
  exact h n.minFac hp (le_trans hq hb) (Nat.minFac_dvd n)

theorem W_le_twice (a : ℕ) : W a ≤ 2 * a := by
  unfold W
  have h : 3 * a ^ 2 + a < (2 * a + 1) ^ 2 := by
    rw [show (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 by ring]
    omega
  have ht := Nat.sqrt_lt'.2 h
  omega

theorem cuts_order (a : ℕ) (ha : 1 ≤ a) : zCut a ≤ ZCut a := by
  have hw := W_le_twice a
  have ha2 : a ≤ a ^ 2 := by
    simpa [pow_two] using (Nat.mul_le_mul_left a ha)
  have hb : 6 * W a + 1 < (4 * a + 1) ^ 2 := by
    rw [show (4 * a + 1) ^ 2 = 16 * a ^ 2 + 8 * a + 1 by ring]
    omega
  have hh := Nat.sqrt_lt'.2 hb
  unfold zCut ZCut
  omega

def SieveRight (a m : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ zCut a → ¬ p ∣ L m ∧ ¬ p ∣ R m

theorem sieve_iff_right (a m : ℕ) (h : inWindow a m) :
    SieveRight a m ↔ SpecialRightP2 m := by
  have ham := h.1
  have hmW := h.2
  have hm : 1 ≤ m := by omega
  obtain ⟨hL, _, hR⟩ := arm_bounds m hm
  rw [right_p2_iff m hm]
  constructor
  · intro hs
    have hl : Nat.sqrt (L m) ≤ zCut a := by
      have hb : L m ≤ 6 * W a + 1 := by unfold L; omega
      have hh := Nat.sqrt_le_sqrt hb
      unfold zCut
      omega
    have hr : Nat.sqrt (R m) ≤ zCut a := by
      have hb : R m ≤ 6 * W a + 1 := by unfold R; omega
      have hh := Nat.sqrt_le_sqrt hb
      unfold zCut
      omega
    exact ⟨prime_from_sqrt_sieve _ _ hL hl (fun p hp hb => (hs p hp hb).1),
      prime_from_sqrt_sieve _ _ hR hr (fun p hp hb => (hs p hp hb).2)⟩
  · rintro ⟨hl, hr⟩
    intro p hp hb
    have hz : zCut a < L m := by
      have hw := W_le_twice a
      have ht : 6 * W a + 1 < (6 * a + 4) ^ 2 := by
        rw [show (6 * a + 4) ^ 2 = 36 * a ^ 2 + 48 * a + 16 by ring]
        omega
      have hh := Nat.sqrt_lt'.2 ht
      unfold zCut L
      omega
    have hzR : zCut a < R m := by unfold L at hz; unfold R; omega
    have hp2 := hp.two_le
    constructor
    · intro hd
      have he := hl.eq_one_or_self_of_dvd p hd
      omega
    · intro hd
      have he := hr.eq_one_or_self_of_dvd p hd
      omega

theorem sieve_iff_PPP (a m : ℕ) (h : inWindow a m) : SievePPP a m ↔ PPP m := by
  have ham := h.1
  have hmW := h.2
  have hm : 1 ≤ m := by omega
  obtain ⟨hL, hC, hR⟩ := arm_bounds m hm
  constructor
  · intro hs
    have hl : Nat.sqrt (L m) ≤ zCut a := by
      have hb : L m ≤ 6 * W a + 1 := by unfold L; omega
      have hh := Nat.sqrt_le_sqrt hb
      unfold zCut
      omega
    have hr : Nat.sqrt (R m) ≤ zCut a := by
      have hb : R m ≤ 6 * W a + 1 := by unfold R; omega
      have hh := Nat.sqrt_le_sqrt hb
      unfold zCut
      omega
    have hc : Nat.sqrt (C m) ≤ 6 * a := by
      have hh := Nat.sqrt_lt'.2 (window_center_bound a m h)
      omega
    refine ⟨prime_from_sqrt_sieve _ _ hL hl (fun p hp hb => (hs.1 p hp hb).1), ?_,
      prime_from_sqrt_sieve _ _ hR hr (fun p hp hb => (hs.1 p hp hb).2)⟩
    apply prime_from_sqrt_sieve _ _ hC hc
    intro p hp hb
    have hne : p ≠ 6 * a := by
      intro he
      have hd : 2 ∣ p := ⟨3 * a, by rw [he]; ring⟩
      have hp2 := hp.eq_one_or_self_of_dvd 2 hd
      omega
    have hcut : p ≤ ZCut a := by unfold ZCut; omega
    exact hs.2 p hp hcut
  · rintro ⟨hl, hc, hr⟩
    have hz' : zCut a < L m := by
      have hw := W_le_twice a
      have hb : 6 * W a + 1 < (6 * a + 4) ^ 2 := by
        rw [show (6 * a + 4) ^ 2 = 36 * a ^ 2 + 48 * a + 16 by ring]
        omega
      have hh := Nat.sqrt_lt'.2 hb
      unfold zCut L
      omega
    have hzR : zCut a < R m := by unfold L at hz'; unfold R; omega
    have hm2 : m ≤ m ^ 2 := by
      simpa [pow_two] using (Nat.mul_le_mul_left m hm)
    have hzc : ZCut a < C m := by unfold ZCut C; omega
    have noDiv (p n : ℕ) (hp : Nat.Prime p) (hn : Nat.Prime n) (hlt : p < n) : ¬ p ∣ n := by
      intro hd
      have he := hn.eq_one_or_self_of_dvd p hd
      have hp2 := hp.two_le
      omega
    exact ⟨fun p hp hb => ⟨noDiv p _ hp hl (lt_of_le_of_lt hb hz'),
      noDiv p _ hp hr (lt_of_le_of_lt hb hzR)⟩,
      fun p hp hb => noDiv p _ hp hc (lt_of_le_of_lt hb hzc)⟩


def hits (P : ℕ → Prop) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter P
def count (P : ℕ → Prop) (n : ℕ) : ℕ := (hits P n).card
def windowCount (P : ℕ → Prop) (a : ℕ) : ℝ :=
  (count P (W a) : ℝ) - (count P a : ℝ)

theorem hits_mem (P : ℕ → Prop) (n m : ℕ) :
    m ∈ hits P n ↔ (1 ≤ m ∧ m ≤ n) ∧ P m := by
  classical
  simp only [hits, Finset.mem_filter, Finset.mem_Icc]

theorem count_witness (P : ℕ → Prop) (a : ℕ) (h : 0 < windowCount P a) :
    ∃ m, inWindow a m ∧ P m := by
  by_contra hn
  have he : hits P (W a) = hits P a := by
    ext m
    rw [hits_mem, hits_mem]
    constructor
    · rintro ⟨⟨hm1, hmW⟩, hp⟩
      have hma : m ≤ a := by
        by_contra hh
        exact hn ⟨m, ⟨by omega, hmW⟩, hp⟩
      exact ⟨⟨hm1, hma⟩, hp⟩
    · rintro ⟨⟨hm1, hma⟩, hp⟩
      exact ⟨⟨hm1, le_trans hma (W_ge a)⟩, hp⟩
  unfold windowCount count at h
  rw [he, sub_self] at h
  exact (lt_irrefl 0 h)

-- Skala analityczna.
def scale (k n : ℕ) : ℝ := (n : ℝ) / Real.log (n : ℝ) ^ k
def kappa : ℝ := Real.sqrt 3 - 1
def deltaStar : ℝ := Real.exp (3 * Real.eulerMascheroniConstant) / 8

theorem kappa_pos : 0 < kappa := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  unfold kappa
  by_contra hnlt
  have hb : Real.sqrt (3 : ℝ) ≤ 1 := by linarith
  have hmul := mul_nonneg hn (sub_nonneg.mpr hb)
  nlinarith

theorem scale_pos (k n : ℕ) (hn : 2 ≤ n) : 0 < scale k n := by
  have hr : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (by linarith) (pow_pos (Real.log_pos hr) _)

theorem W_tendsto : Tendsto W atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact eventually_atTop.2 ⟨b, fun a ha => le_trans ha (W_ge a)⟩

-- Globalne BH i jawny elementarny limit skali; wyprowadzamy limit okna.
def GlobalBH (P : ℕ → Prop) (k : ℕ) (K : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count P n : ℝ) / scale k n) atTop (𝓝 K)
def WindowScale (k : ℕ) : Prop :=
  Tendsto (fun a : ℕ => scale k (W a) / scale k a) atTop (𝓝 (Real.sqrt 3))

theorem global_to_window (P : ℕ → Prop) (k : ℕ) (K : ℝ)
    (hBH : GlobalBH P k K) (hScale : WindowScale k) :
    Tendsto (fun a : ℕ => windowCount P a / scale k a) atTop (𝓝 (K * kappa)) := by
  unfold GlobalBH at hBH
  unfold WindowScale at hScale
  have hW := hBH.comp W_tendsto
  have hlim := (hW.mul hScale).sub hBH
  have he : (fun a : ℕ => (count P (W a) : ℝ) / scale k (W a) *
      (scale k (W a) / scale k a) - (count P a : ℝ) / scale k a)
      =ᶠ[atTop] (fun a : ℕ => windowCount P a / scale k a) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with a ha
    have h1 := (scale_pos k a ha).ne'
    have h2 := (scale_pos k (W a) (le_trans ha (W_ge a))).ne'
    unfold windowCount
    field_simp [h1, h2]
  have hc : K * Real.sqrt 3 - K = K * kappa := by unfold kappa; ring
  rw [← hc]
  exact hlim.congr' he

theorem eventually_window (P : ℕ → Prop) (k : ℕ) (K : ℝ)
    (hK : 0 < K) (hBH : GlobalBH P k K) (hScale : WindowScale k) :
    ∃ A : ℕ, ∀ a ≥ A, ∃ m, inWindow a m ∧ P m := by
  have hlim := global_to_window P k K hBH hScale
  have he := (tendsto_order.1 hlim).1 0 (mul_pos hK kappa_pos)
  obtain ⟨A, hA⟩ := eventually_atTop.1 he
  refine ⟨max A 2, ?_⟩
  intro a ha
  have h := hA a (le_trans (le_max_left A 2) ha)
  have hs := scale_pos k a (le_trans (le_max_right A 2) ha)
  have hp : 0 < windowCount P a := by
    by_contra hn
    have hn' : windowCount P a ≤ 0 := le_of_not_gt hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn' hs.le)) h
  exact count_witness P a hp

theorem unbounded_of_windows (P : ℕ → Prop)
    (h : ∃ A : ℕ, ∀ a ≥ A, ∃ m, inWindow a m ∧ P m) :
    ∀ A : ℕ, ∃ m, A < m ∧ P m := by
  obtain ⟨B, hB⟩ := h
  intro A
  obtain ⟨m, hm, hp⟩ := hB (max A B) (le_max_right A B)
  exact ⟨m, lt_of_le_of_lt (le_max_left A B) hm.1, hp⟩

-- Lokalne liczby korzeni, szeregi singularne i dwie osobne specjalizacje BH.
def nuF (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).filter (fun m => p ∣ (pL.eval (m : ℤ)).natAbs *
    (pC.eval (m : ℤ)).natAbs * (pR.eval (m : ℤ)).natAbs)).card
def nuR (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).filter (fun m => p ∣ (pL.eval (m : ℤ)).natAbs *
    (pR.eval (m : ℤ)).natAbs)).card
def rhoC (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).filter (fun m => p ∣ (pC.eval (m : ℤ)).natAbs)).card
def primesLE (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime
def singularPartial (nu : ℕ → ℕ) (k x : ℕ) : ℝ :=
  ∏ p ∈ primesLE x, (1 - (nu p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ k
def SingularLimit (nu : ℕ → ℕ) (k : ℕ) (S : ℝ) : Prop :=
  Tendsto (singularPartial nu k) atTop (𝓝 S)
def BatemanHornPPP (S : ℝ) : Prop := GlobalBH PPP 3 (S / 2)
def BatemanHornRight (S : ℝ) : Prop := GlobalBH SpecialRightP2 2 S

def BHTriple : Prop :=
  ∃ S : ℝ, 0 < S ∧ SingularLimit nuF 3 S ∧ BatemanHornPPP S

def BHPair : Prop :=
  ∃ S : ℝ, 0 < S ∧ SingularLimit nuR 2 S ∧ BatemanHornRight S

theorem BH_PPP_windows (S : ℝ) (hS : 0 < S)
    (BH : BatemanHornPPP S) (hs : WindowScale 3) :
    ∃ A : ℕ, ∀ a ≥ A, ∃ m, inWindow a m ∧ PPP m :=
  eventually_window PPP 3 (S / 2) (by linarith) BH hs

theorem BH_right_windows (S : ℝ) (hS : 0 < S)
    (BH : BatemanHornRight S) (hs : WindowScale 2) :
    ∃ A : ℕ, ∀ a ≥ A, ∃ m, inWindow a m ∧ SpecialRightP2 m :=
  eventually_window SpecialRightP2 2 S hS BH hs

theorem BHTriple_locates_PPP (BH : BHTriple) (hs : WindowScale 3) :
    ∃ A : ℕ, ∀ a ≥ A, ∃ m, inWindow a m ∧ PPP m := by
  obtain ⟨S, hS, _, hBH⟩ := BH
  exact BH_PPP_windows S hS hBH hs

theorem BHPair_locates_right (BH : BHPair) (hs : WindowScale 2) :
    ∃ A : ℕ, ∀ a ≥ A, ∃ m, inWindow a m ∧ SpecialRightP2 m := by
  obtain ⟨S, hS, _, hBH⟩ := BH
  exact BH_right_windows S hS hBH hs

theorem BH_implies_unbounded_PPP (S : ℝ) (hS : 0 < S)
    (BH : BatemanHornPPP S) (hs : WindowScale 3) :
    ∀ A : ℕ, ∃ m, A < m ∧ PPP m :=
  unbounded_of_windows PPP (BH_PPP_windows S hS BH hs)

theorem BH_implies_unbounded_special (S : ℝ) (hS : 0 < S)
    (BH : BatemanHornPPP S) (hs : WindowScale 3) :
    ∀ A : ℕ, ∃ m, A < m ∧ SpecialP2P2 m := by
  intro A
  obtain ⟨m, hm, hp⟩ := BH_implies_unbounded_PPP S hS BH hs A
  exact ⟨m, hm, (ppp_iff_special_p2p2 m (by omega)).mp hp⟩

theorem BH_implies_unbounded_right (S : ℝ) (hS : 0 < S)
    (BH : BatemanHornPPP S) (hs : WindowScale 3) :
    ∀ A : ℕ, ∃ m, A < m ∧ SpecialRightP2 m := by
  intro A
  obtain ⟨m, hm, hp⟩ := BH_implies_unbounded_PPP S hS BH hs A
  exact ⟨m, hm, ppp_implies_right m (by omega) hp⟩

theorem BH_implies_unbounded_twins (S : ℝ) (hS : 0 < S)
    (BH : BatemanHornPPP S) (hs : WindowScale 3) :
    ∀ A : ℕ, ∃ p, A < p ∧ Twin p :=
  unbounded_right_implies_unbounded_twins (BH_implies_unbounded_right S hS BH hs)

theorem BH_right_implies_twins (S : ℝ) (hS : 0 < S)
    (BH : BatemanHornRight S) (hs : WindowScale 2) :
    ∀ A : ℕ, ∃ p, A < p ∧ Twin p :=
  unbounded_right_implies_unbounded_twins (unbounded_of_windows SpecialRightP2
    (BH_right_windows S hS BH hs))

-- Dokładna definicja głównego składnika CRT.
def productA (a : ℕ) : ℝ :=
  ∏ p ∈ (primesLE (zCut a)).filter (fun p => 5 ≤ p), (1 - (nuF p : ℝ) / p)
def productB (a : ℕ) : ℝ :=
  ∏ p ∈ (primesLE (ZCut a)).filter (fun p => zCut a < p), (1 - (rhoC p : ℝ) / p)
def M0 (a : ℕ) : ℝ := ((W a - a : ℕ) : ℝ) * productA a * productB a
def residue (a : ℕ) : ℝ := windowCount PPP a - M0 a

-- Jawne wejścia analityczne Mertensa (udowodnione w PDF, nie w Lean).
def MertensInputs (S : ℝ) : Prop :=
  Tendsto (fun a : ℕ => ((W a - a : ℕ) : ℝ) / (a : ℝ)) atTop (𝓝 kappa) ∧
  Tendsto (fun a : ℕ => productA a * Real.log (a : ℝ) ^ 3) atTop
    (𝓝 (8 * S * Real.exp (-(3 * Real.eulerMascheroniConstant)))) ∧
  Tendsto productB atTop (𝓝 (1 / 2 : ℝ))

theorem M0_limit (S : ℝ) (h : MertensInputs S) :
    Tendsto (fun a : ℕ => M0 a / scale 3 a) atTop
      (𝓝 (kappa * (4 * S * Real.exp (-(3 * Real.eulerMascheroniConstant))))) := by
  obtain ⟨hH, hA, hB⟩ := h
  have hlim := (hH.mul hA).mul hB
  have he : (fun a : ℕ => ((W a - a : ℕ) : ℝ) / (a : ℝ) *
      (productA a * Real.log (a : ℝ) ^ 3) * productB a)
      =ᶠ[atTop] (fun a : ℕ => M0 a / scale 3 a) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with a ha
    have hra : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
    have hna : (a : ℝ) ≠ 0 := by linarith
    have hlog := (Real.log_pos hra).ne'
    unfold M0 scale
    field_simp [hna, hlog]
  have hc : kappa * (8 * S * Real.exp (-(3 * Real.eulerMascheroniConstant))) * (1 / 2 : ℝ) =
      kappa * (4 * S * Real.exp (-(3 * Real.eulerMascheroniConstant))) := by ring
  rw [← hc]
  exact hlim.congr' he

theorem ratio_limit (S : ℝ) (hS : 0 < S) (BH : BatemanHornPPP S)
    (hs : WindowScale 3) (hm : MertensInputs S) :
    Tendsto (fun a : ℕ => windowCount PPP a / M0 a) atTop (𝓝 deltaStar) := by
  have hN := global_to_window PPP 3 (S / 2) BH hs
  have hM := M0_limit S hm
  have hE := Real.exp_pos (-(3 * Real.eulerMascheroniConstant))
  have hpos : 0 < kappa * (4 * S * Real.exp (-(3 * Real.eulerMascheroniConstant))) :=
    mul_pos kappa_pos (mul_pos (by linarith) hE)
  have hlim := hN.div hM hpos.ne'
  have he : (fun a : ℕ => (windowCount PPP a / scale 3 a) / (M0 a / scale 3 a))
      =ᶠ[atTop] (fun a : ℕ => windowCount PPP a / M0 a) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with a ha
    have hs0 := (scale_pos 3 a ha).ne'
    by_cases h0 : M0 a = 0
    · simp [h0]
    · field_simp [hs0, h0]
  have hc : (S / 2 * kappa) / (kappa * (4 * S * Real.exp (-(3 * Real.eulerMascheroniConstant)))) = deltaStar := by
    unfold deltaStar
    rw [Real.exp_neg]
    field_simp [hS.ne', kappa_pos.ne', (Real.exp_pos (3 * Real.eulerMascheroniConstant)).ne']; ring
  rw [← hc]
  exact hlim.congr' he

theorem residue_ratio_limit (S : ℝ) (hS : 0 < S) (BH : BatemanHornPPP S)
    (hs : WindowScale 3) (hm : MertensInputs S) :
    Tendsto (fun a : ℕ => residue a / M0 a) atTop (𝓝 (deltaStar - 1)) := by
  have hlim := ratio_limit S hS BH hs hm
  have hM := M0_limit S hm
  have hpos : 0 < kappa * (4 * S * Real.exp (-(3 * Real.eulerMascheroniConstant))) :=
    mul_pos kappa_pos (mul_pos (by linarith) (Real.exp_pos _))
  have hMp := (tendsto_order.1 hM).1 0 hpos
  have he : (fun a : ℕ => windowCount PPP a / M0 a - (1 : ℝ))
      =ᶠ[atTop] (fun a : ℕ => residue a / M0 a) := by
    filter_upwards [hMp] with a ha
    have h0 : M0 a ≠ 0 := by
      intro hz
      simp [hz] at ha
    unfold residue
    field_simp [h0]
  exact (hlim.sub tendsto_const_nhds).congr' he

theorem CL (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) (hd : δ < deltaStar)
    (BH : BatemanHornPPP S) (hs : WindowScale 3) (hm : MertensInputs S) :
    ∃ A : ℕ, ∀ a ≥ A, residue a ≥ -(1 - δ) * M0 a ∧ 0 < windowCount PPP a := by
  have hlim := ratio_limit S hS BH hs hm
  have hM := M0_limit S hm
  have hpos : 0 < kappa * (4 * S * Real.exp (-(3 * Real.eulerMascheroniConstant))) :=
    mul_pos kappa_pos (mul_pos (by linarith) (Real.exp_pos _))
  obtain ⟨A, hA⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).1 δ hd)
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((tendsto_order.1 hM).1 0 hpos)
  refine ⟨max A (max B 2), ?_⟩
  intro a ha
  have haA : A ≤ a := le_trans (le_max_left _ _) ha
  have haB : B ≤ a := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ha)
  have ha2 : 2 ≤ a := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ha)
  have hMp : 0 < M0 a := by
    have h := hB a haB
    by_contra hn
    have hn' : M0 a ≤ 0 := le_of_not_gt hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn' (scale_pos 3 a ha2).le)) h
  have hN : δ * M0 a < windowCount PPP a := (lt_div_iff₀ hMp).mp (hA a haA)
  unfold residue
  constructor
  · nlinarith
  · exact lt_trans (mul_pos hδ hMp) hN

theorem CL_locates_PPP (S δ : ℝ) (hS : 0 < S) (hδ : 0 < δ) (hd : δ < deltaStar)
    (BH : BatemanHornPPP S) (hs : WindowScale 3) (hm : MertensInputs S) :
    ∃ A : ℕ, ∀ a ≥ A, ∃ m, inWindow a m ∧ PPP m := by
  obtain ⟨A, hA⟩ := CL S δ hS hδ hd BH hs hm
  exact ⟨A, fun a ha => count_witness PPP a (hA a ha).2⟩

-- Przykłady i audyt jądra.
example : PPP 1 := by norm_num [PPP, L, C, R]
example : PPP 2 := by norm_num [PPP, L, C, R]
example : PPP 3 := by norm_num [PPP, L, C, R]
example : SpecialRightP2 5 ∧ ¬ PPP 5 := by
  constructor
  · apply (right_p2_iff 5 (by decide)).2
    norm_num [L, R]
  · norm_num [PPP, L, C, R]

#print axioms forms_algebra
#print axioms local_admissibility
#print axioms cross_identity
#print axioms ppp_iff_special_p2p2
#print axioms right_p2_iff
#print axioms first_crt_intersection
#print axioms W_iff
#print axioms sieve_iff_PPP
#print axioms sieve_iff_right
#print axioms BHTriple_locates_PPP
#print axioms BHPair_locates_right
#print axioms window_center_bound
#print axioms window_right_identity
#print axioms count_witness
#print axioms global_to_window
#print axioms BH_PPP_windows
#print axioms BH_right_windows
#print axioms BH_implies_unbounded_PPP
#print axioms BH_implies_unbounded_special
#print axioms BH_implies_unbounded_right
#print axioms BH_implies_unbounded_twins
#print axioms BH_right_implies_twins
#print axioms M0_limit
#print axioms ratio_limit
#print axioms residue_ratio_limit
#print axioms CL
#print axioms CL_locates_PPP
#check BH_PPP_windows
#check BH_right_windows
#check CL_locates_PPP
#eval "AUDYT_PPP_BH_REACHED_END"
end BergerPPP_BH
end
