import OMAReductions.R_oeis_a303934_R1

-- Step oeis-a303934.R1.H1: hypothesis H1 of reduction oeis-a303934.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

namespace OMA.P_oeis_a303934_R1_H1

private def noDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, x =>
    if Nat.ble (Nat.mul d d) x then
      if Nat.beq (Nat.mod x d) 0 then false
      else noDivAux fuel (Nat.add d 1) x
    else true

private def isPrimeFast (p : ℕ) : Bool :=
  Nat.ble 2 p && noDivAux 30 2 p

private def noSqDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, x =>
    if Nat.ble (Nat.mul d d) x then
      if Nat.beq (Nat.mod x (Nat.mul d d)) 0 then false
      else noSqDivAux fuel (Nat.add d 1) x
    else true

private def isSqfreeFast (x : ℕ) : Bool :=
  Nat.ble 1 x && noSqDivAux 20 2 x

private lemma noDivAux_sound : ∀ (fuel d x : ℕ),
    x < (d + fuel) * (d + fuel) → noDivAux fuel d x = true →
    ∀ q, d ≤ q → q * q ≤ x → ¬ (q ∣ x)
  | 0, d, x, hlt, _, q, hq, hqsq => by
    have : (d + 0) * (d + 0) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  | fuel + 1, d, x, hlt, hok, q, hq, hqsq => by
    unfold noDivAux at hok
    by_cases hdsq : Nat.ble (Nat.mul d d) x = true
    · rw [if_pos hdsq] at hok
      by_cases hdvd : Nat.beq (Nat.mod x d) 0 = true
      · rw [if_pos hdvd] at hok; cases hok
      · rw [if_neg hdvd] at hok
        rcases eq_or_lt_of_le hq with rfl | hgt
        · intro hq'; exact hdvd (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hq'))
        · exact noDivAux_sound fuel (d + 1) x (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hlt) hok q (by omega) hqsq
    · have h1 : ¬ d * d ≤ x := fun h => hdsq (Nat.ble_eq.mpr h)
      have : d * d ≤ q * q := Nat.mul_le_mul hq hq
      omega

private lemma prime_of_isPrimeFast {p : ℕ} (hp : p < 900) (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, Nat.ble_eq] at h
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact noDivAux_sound 30 2 p (by omega) h.2 q hq.two_le hqsq (Nat.minFac_dvd p)

private lemma noSqDivAux_sound : ∀ (fuel d x : ℕ),
    x < (d + fuel) * (d + fuel) → noSqDivAux fuel d x = true →
    ∀ q, d ≤ q → q * q ≤ x → ¬ (q * q ∣ x)
  | 0, d, x, hlt, _, q, hq, hqsq => by
    have : (d + 0) * (d + 0) ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
    omega
  | fuel + 1, d, x, hlt, hok, q, hq, hqsq => by
    unfold noSqDivAux at hok
    by_cases hdsq : Nat.ble (Nat.mul d d) x = true
    · rw [if_pos hdsq] at hok
      by_cases hdvd : Nat.beq (Nat.mod x (Nat.mul d d)) 0 = true
      · rw [if_pos hdvd] at hok; cases hok
      · rw [if_neg hdvd] at hok
        rcases eq_or_lt_of_le hq with rfl | hgt
        · intro hq'; exact hdvd (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hq'))
        · exact noSqDivAux_sound fuel (d + 1) x (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hlt) hok q (by omega) hqsq
    · have h1 : ¬ d * d ≤ x := fun h => hdsq (Nat.ble_eq.mpr h)
      have : d * d ≤ q * q := Nat.mul_le_mul hq hq
      omega

private lemma sqfree_of_isSqfreeFast {x : ℕ} (hx : x < 400) (h : isSqfreeFast x = true) : Squarefree x := by
  simp only [isSqfreeFast, Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hqdvd
  have hqsq : q * q ≤ x := Nat.le_of_dvd (by omega) hqdvd
  exact noSqDivAux_sound 20 2 x (by omega) h.2 q hq.two_le hqsq hqdvd

private def table : List (ℕ × ℕ × ℕ) := [
  (2, 0, 0),
  (3, 1, 0),
  (5, 1, 0),
  (7, 1, 0),
  (7, 2, 0),
  (11, 1, 0),
  (13, 1, 0),
  (13, 2, 0),
  (17, 1, 0),
  (19, 1, 0),
  (19, 2, 0),
  (23, 1, 0),
  (23, 2, 0),
  (23, 1, 1),
  (29, 1, 0),
  (31, 1, 0),
  (31, 2, 0),
  (31, 1, 1),
  (37, 1, 0),
  (37, 2, 0),
  (41, 1, 0),
  (43, 1, 0),
  (43, 2, 0),
  (47, 1, 0),
  (47, 2, 0),
  (47, 1, 1),
  (53, 1, 0),
  (53, 2, 0),
  (53, 1, 1),
  (59, 1, 0),
  (61, 1, 0),
  (61, 2, 0),
  (61, 1, 1),
  (67, 1, 0),
  (67, 2, 0),
  (71, 1, 0),
  (73, 1, 0),
  (73, 2, 0),
  (73, 1, 1),
  (79, 1, 0),
  (79, 2, 0),
  (83, 1, 0),
  (83, 2, 0),
  (83, 1, 1),
  (89, 1, 0),
  (89, 2, 0),
  (89, 1, 1),
  (61, 5, 1),
  (97, 1, 0),
  (97, 2, 0),
  (101, 1, 0),
  (103, 1, 0),
  (103, 2, 0),
  (107, 1, 0),
  (109, 1, 0),
  (109, 2, 0),
  (113, 1, 0),
  (113, 2, 0),
  (113, 1, 1),
  (109, 3, 1),
  (107, 4, 0),
  (113, 3, 1),
  (107, 4, 1),
  (127, 1, 0),
  (127, 2, 0),
  (131, 1, 0),
  (131, 2, 0),
  (131, 1, 1),
  (137, 1, 0),
  (139, 1, 0),
  (139, 2, 0),
  (139, 1, 1),
  (131, 4, 0),
  (137, 3, 1),
  (149, 1, 0),
  (151, 1, 0),
  (151, 2, 0),
  (151, 1, 1),
  (157, 1, 0),
  (157, 2, 0),
  (157, 1, 1),
  (163, 1, 0),
  (163, 2, 0),
  (167, 1, 0),
  (167, 2, 0),
  (167, 1, 1),
  (173, 1, 0),
  (173, 2, 0),
  (173, 1, 1),
  (179, 1, 0),
  (181, 1, 0),
  (181, 2, 0),
  (181, 1, 1),
  (173, 4, 0),
  (179, 3, 1),
  (191, 1, 0),
  (193, 1, 0),
  (193, 2, 0),
  (197, 1, 0),
  (199, 1, 0),
  (199, 2, 0),
  (199, 1, 1),
  (191, 4, 0),
  (197, 3, 1),
  (199, 3, 1),
  (211, 1, 0),
  (211, 2, 0),
  (211, 1, 1),
  (199, 4, 1),
  (193, 2, 2),
  (211, 3, 1),
  (223, 1, 0),
  (223, 2, 0),
  (227, 1, 0),
  (229, 1, 0),
  (229, 2, 0),
  (233, 1, 0),
  (233, 2, 0),
  (233, 1, 1),
  (239, 1, 0),
  (241, 1, 0),
  (241, 2, 0),
  (241, 1, 1),
  (233, 4, 0),
  (239, 3, 1),
  (251, 1, 0),
  (251, 2, 0),
  (251, 1, 1),
  (257, 1, 0),
  (257, 2, 0),
  (257, 1, 1),
  (263, 1, 0),
  (263, 2, 0),
  (263, 1, 1),
  (269, 1, 0),
  (271, 1, 0),
  (271, 2, 0),
  (271, 1, 1),
  (277, 1, 0),
  (277, 2, 0),
  (281, 1, 0),
  (283, 1, 0),
  (283, 2, 0),
  (283, 1, 1),
  (271, 4, 1),
  (281, 3, 1),
  (293, 1, 0),
  (293, 2, 0),
  (293, 1, 1),
  (281, 4, 1),
  (283, 4, 1),
  (293, 3, 1),
  (271, 5, 1),
  (307, 1, 0),
  (307, 2, 0),
  (311, 1, 0),
  (313, 1, 0),
  (313, 2, 0),
  (317, 1, 0),
  (317, 2, 0),
  (317, 1, 1),
  (313, 3, 1),
  (311, 4, 0),
  (317, 3, 1),
  (311, 4, 1),
  (331, 1, 0),
  (331, 2, 0),
  (331, 1, 1),
  (337, 1, 0),
  (337, 2, 0),
  (337, 1, 1),
  (317, 2, 2),
  (331, 4, 0),
  (347, 1, 0),
  (349, 1, 0),
  (349, 2, 0),
  (353, 1, 0),
  (353, 2, 0),
  (353, 1, 1),
  (359, 1, 0),
  (359, 2, 0),
  (359, 1, 1),
  (347, 4, 1),
  (367, 1, 0),
  (367, 2, 0),
  (367, 1, 1),
  (373, 1, 0),
  (373, 2, 0),
  (373, 1, 1),
  (379, 1, 0),
  (379, 2, 0),
  (383, 1, 0),
  (383, 2, 0),
  (383, 1, 1),
  (389, 1, 0),
  (389, 2, 0),
  (389, 1, 1),
  (271, 1, 3),
  (397, 1, 0),
  (397, 2, 0),
  (401, 1, 0),
  (401, 2, 0),
  (401, 1, 1),
  (397, 3, 1),
  (409, 1, 0),
  (409, 2, 0),
  (409, 1, 1),
  (401, 4, 0),
  (383, 5, 1),
  (419, 1, 0),
  (421, 1, 0),
  (421, 2, 0),
  (421, 1, 1),
  (409, 4, 1),
  (419, 3, 1),
  (431, 1, 0),
  (433, 1, 0),
  (433, 2, 0),
  (433, 1, 1),
  (439, 1, 0),
  (439, 2, 0),
  (443, 1, 0),
  (443, 2, 0),
  (443, 1, 1),
  (449, 1, 0),
  (449, 2, 0),
  (449, 1, 1),
  (421, 5, 1),
  (457, 1, 0),
  (457, 2, 0),
  (461, 1, 0),
  (463, 1, 0),
  (463, 2, 0),
  (467, 1, 0),
  (467, 2, 0),
  (467, 1, 1),
  (463, 3, 1),
  (461, 4, 0),
  (467, 3, 1),
  (479, 1, 0),
  (479, 2, 0),
  (479, 1, 1),
  (467, 4, 1),
  (487, 1, 0),
  (487, 2, 0),
  (491, 1, 0),
  (491, 2, 0),
  (491, 1, 1),
  (487, 3, 1),
  (499, 1, 0),
  (499, 2, 0),
  (503, 1, 0),
  (503, 2, 0),
  (503, 1, 1),
  (509, 1, 0),
  (509, 2, 0),
  (509, 1, 1),
  (461, 5, 2),
  (503, 4, 0),
  (509, 3, 1),
  (521, 1, 0),
  (523, 1, 0),
  (523, 2, 0),
  (523, 1, 1),
  (503, 2, 2),
  (521, 3, 1),
  (523, 3, 1),
  (521, 4, 0),
  (523, 4, 0),
  (521, 4, 1),
  (541, 1, 0),
  (541, 2, 0),
  (541, 1, 1),
  (547, 1, 0),
  (547, 2, 0),
  (547, 1, 1),
  (523, 3, 2),
  (541, 4, 0),
  (557, 1, 0),
  (557, 2, 0),
  (557, 1, 1),
  (563, 1, 0),
  (563, 2, 0),
  (563, 1, 1),
  (569, 1, 0),
  (571, 1, 0),
  (571, 2, 0),
  (571, 1, 1),
  (577, 1, 0),
  (577, 2, 0),
  (577, 1, 1),
  (569, 4, 0),
  (571, 4, 0),
  (587, 1, 0),
  (587, 2, 0),
  (587, 1, 1),
  (593, 1, 0),
  (593, 2, 0),
  (593, 1, 1)
]

private def checkTable : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], nextN => Nat.beq nextN 301
  | (p, k, m) :: rest, nextN =>
    let v := Nat.add (Nat.pow 2 k) (Nat.pow 5 m)
    Nat.blt p 900 && Nat.blt v 400 && isPrimeFast p && isSqfreeFast v &&
    Nat.beq (Nat.mul 2 nextN) (Nat.add p v) &&
    checkTable rest (Nat.add nextN 1)

private theorem table_ok : checkTable table 2 = true := by decide +kernel

private lemma checkTable_sound : ∀ (L : List (ℕ × ℕ × ℕ)) (s : ℕ),
    checkTable L s = true →
    ∀ n, s ≤ n → n ≤ 300 →
      ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m
  | [], s, h, n, hsn, hn => by
    simp only [checkTable, Nat.beq_eq] at h; omega
  | (p, k, m) :: rest, s, h, n, hsn, hn => by
    simp only [checkTable, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨hplt, hvlt⟩, hp⟩, hv⟩, heq⟩, hrest⟩ := h
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · refine ⟨p, k, m, prime_of_isPrimeFast hplt hp, sqfree_of_isSqfreeFast hvlt hv, ?_⟩
      change 2 * s = p + (2 ^ k + 5 ^ m) at heq
      omega
    · exact checkTable_sound rest (s + 1) hrest n (by omega) hn

end OMA.P_oeis_a303934_R1_H1

theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := fun n hn300 hn1 =>
  OMA.P_oeis_a303934_R1_H1.checkTable_sound
    OMA.P_oeis_a303934_R1_H1.table 2
    OMA.P_oeis_a303934_R1_H1.table_ok n (by omega) hn300
