import OMAReductions.R_oeis_a230040_R1

-- Step oeis-a230040.R1.H1: hypothesis H1 of reduction oeis-a230040.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, n ≤ 150 → 2 < n → ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧ ...

namespace OMA.P_oeis_a230040_R1_H1

open OMA.S_oeis_a230040

private def noDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, x =>
    if Nat.ble (Nat.mul d d) x then
      if Nat.beq (Nat.mod x d) 0 then false
      else noDivAux fuel (Nat.add d 1) x
    else true

private def isPrimeFast (p : ℕ) : Bool :=
  Nat.ble 2 p && noDivAux 160 2 p

private def isSGFast (p : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul 2 p) 1) 25600 && isPrimeFast p && isPrimeFast (Nat.add (Nat.mul 2 p) 1)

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

private lemma prime_of_isPrimeFast {p : ℕ} (hp : p < 25600) (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, Nat.ble_eq] at h
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact noDivAux_sound 160 2 p (by omega) h.2 q hq.two_le hqsq (Nat.minFac_dvd p)

private lemma sg_of_isSGFast {p : ℕ} (h : isSGFast p = true) : IsSophieGermain p := by
  simp only [isSGFast, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hlt, hp1⟩, hp2⟩ := h
  change 2 * p + 1 < 25600 at hlt
  exact ⟨prime_of_isPrimeFast (by omega) hp1, prime_of_isPrimeFast hlt hp2⟩

private def table : List (ℕ × ℕ × ℕ) := [
  (1, 1, 1),
  (1, 1, 2),
  (1, 2, 2),
  (1, 1, 4),
  (1, 1, 5),
  (1, 2, 5),
  (1, 1, 7),
  (1, 2, 7),
  (1, 1, 9),
  (1, 2, 9),
  (1, 5, 7),
  (1, 4, 9),
  (1, 5, 9),
  (1, 1, 14),
  (1, 1, 15),
  (1, 2, 15),
  (1, 4, 14),
  (1, 4, 15),
  (1, 1, 19),
  (1, 2, 19),
  (1, 7, 15),
  (1, 1, 22),
  (1, 2, 22),
  (15, 2, 9),
  (1, 4, 22),
  (1, 5, 22),
  (1, 9, 19),
  (1, 7, 22),
  (1, 1, 29),
  (1, 1, 30),
  (1, 2, 30),
  (1, 1, 32),
  (1, 2, 32),
  (1, 5, 30),
  (1, 4, 32),
  (1, 5, 32),
  (1, 9, 29),
  (1, 7, 32),
  (1, 1, 39),
  (1, 1, 40),
  (1, 2, 40),
  (1, 1, 42),
  (1, 2, 42),
  (1, 5, 40),
  (1, 4, 42),
  (1, 5, 42),
  (1, 1, 47),
  (1, 2, 47),
  (1, 1, 49),
  (1, 2, 49),
  (1, 5, 47),
  (1, 4, 49),
  (1, 5, 49),
  (1, 15, 40),
  (1, 7, 49),
  (1, 15, 42),
  (1, 9, 49),
  (1, 19, 40),
  (1, 30, 30),
  (1, 1, 60),
  (1, 2, 60),
  (1, 14, 49),
  (1, 4, 60),
  (1, 5, 60),
  (1, 19, 47),
  (1, 7, 60),
  (1, 19, 49),
  (1, 9, 60),
  (1, 30, 40),
  (1, 1, 70),
  (1, 2, 70),
  (1, 1, 72),
  (1, 2, 72),
  (1, 1, 74),
  (1, 2, 74),
  (1, 5, 72),
  (1, 4, 74),
  (1, 5, 74),
  (1, 40, 40),
  (1, 7, 74),
  (1, 22, 60),
  (1, 1, 82),
  (1, 2, 82),
  (1, 15, 70),
  (1, 1, 85),
  (1, 2, 85),
  (1, 14, 74),
  (1, 4, 85),
  (1, 5, 85),
  (1, 9, 82),
  (1, 7, 85),
  (1, 19, 74),
  (1, 9, 85),
  (60, 4, 32),
  (1, 14, 82),
  (1, 15, 82),
  (1, 49, 49),
  (1, 14, 85),
  (1, 1, 99),
  (1, 2, 99),
  (1, 30, 72),
  (1, 4, 99),
  (1, 5, 99),
  (15, 42, 49),
  (1, 7, 99),
  (1, 22, 85),
  (1, 1, 107),
  (1, 2, 107),
  (1, 1, 109),
  (1, 1, 110),
  (1, 2, 110),
  (1, 4, 109),
  (1, 4, 110),
  (1, 1, 114),
  (1, 2, 114),
  (1, 7, 110),
  (1, 4, 114),
  (1, 5, 114),
  (1, 60, 60),
  (1, 1, 120),
  (1, 2, 120),
  (1, 9, 114),
  (1, 4, 120),
  (1, 1, 124),
  (1, 2, 124),
  (1, 7, 120),
  (1, 1, 127),
  (1, 2, 127),
  (1, 60, 70),
  (1, 4, 127),
  (1, 5, 127),
  (1, 9, 124),
  (1, 7, 127),
  (1, 15, 120),
  (1, 1, 135),
  (1, 2, 135),
  (1, 14, 124),
  (1, 4, 135),
  (1, 5, 135),
  (1, 14, 127),
  (1, 7, 135),
  (1, 19, 124),
  (1, 9, 135),
  (1, 60, 85),
  (1, 19, 127),
  (1, 40, 107),
  (1, 39, 109),
  (1, 14, 135)
]

private def checkTable : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], nextN => Nat.beq nextN 151
  | (x, y, z) :: rest, nextN =>
    Nat.beq (Nat.add (Nat.add x y) z) nextN && Nat.ble y z &&
    isSGFast (Nat.sub (Nat.mul 6 x) 1) &&
    isSGFast (Nat.sub (Nat.mul 6 y) 1) &&
    isSGFast (Nat.sub (Nat.mul 6 z) 1) &&
    isSGFast (Nat.sub (Nat.mul (Nat.mul 6 x) y) 1) &&
    isSGFast (Nat.sub (Nat.mul (Nat.mul 6 x) z) 1) &&
    checkTable rest (Nat.add nextN 1)

private theorem table_ok : checkTable table 3 = true := by decide +kernel

private lemma checkTable_sound : ∀ (L : List (ℕ × ℕ × ℕ)) (s : ℕ),
    checkTable L s = true →
    ∀ n, s ≤ n → n ≤ 150 →
      ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧
        IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧ IsSophieGermain (6 * z - 1) ∧
        IsSophieGermain (6 * x * y - 1) ∧ IsSophieGermain (6 * x * z - 1)
  | [], s, h, n, hsn, hn => by
    simp only [checkTable, Nat.beq_eq] at h; omega
  | (x, y, z) :: rest, s, h, n, hsn, hn => by
    simp only [checkTable, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hsum, hyz⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hrest⟩ := h
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · exact ⟨x, y, z, hsum, hyz, sg_of_isSGFast h1, sg_of_isSGFast h2, sg_of_isSGFast h3,
             sg_of_isSGFast h4, sg_of_isSGFast h5⟩
    · exact checkTable_sound rest (s + 1) hrest n (by omega) hn

end OMA.P_oeis_a230040_R1_H1

theorem OMA.solution : OMA.R_oeis_a230040_R1.H1 := fun n hn150 hn2 =>
  OMA.P_oeis_a230040_R1_H1.checkTable_sound
    OMA.P_oeis_a230040_R1_H1.table 3
    OMA.P_oeis_a230040_R1_H1.table_ok n (by omega) hn150
