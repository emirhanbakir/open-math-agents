import OMAReductions.R_oeis_a357039_R1

-- Step oeis-a357039.R1.H1: hypothesis H1 of reduction oeis-a357039.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, n ≤ 100 → 2 ≤ n → ∃ x : ℕ, ad x = 2 * n

namespace OMA.P_oeis_a357039_R1_H1

open OMA.S_oeis_a357039

private def noDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, x =>
    if Nat.ble (Nat.mul d d) x then
      if Nat.beq (Nat.mod x d) 0 then false
      else noDivAux fuel (Nat.add d 1) x
    else true

private def isPrimeFast (p : ℕ) : Bool :=
  Nat.ble 2 p && noDivAux 20 2 p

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
        · exact noDivAux_sound fuel (d + 1) x
            (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hlt) hok q (by omega) hqsq
    · have h1 : ¬ d * d ≤ x := fun h => hdsq (Nat.ble_eq.mpr h)
      have : d * d ≤ q * q := Nat.mul_le_mul hq hq
      omega

private lemma prime_of_isPrimeFast {p : ℕ} (hp : p < 400) (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, Nat.ble_eq] at h
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact noDivAux_sound 20 2 p (by omega) h.2 q hq.two_le hqsq (Nat.minFac_dvd p)

private lemma ad_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ad (p * q) = p + q := by
  unfold ad
  by_cases hpq : p = q
  · subst hpq
    have hpf : (p * p).primeFactors = {p} := by
      rw [← sq, Nat.primeFactors_pow p (by decide : 2 ≠ 0), hp.primeFactors]
    have hfac : (p * p).factorization p = 2 := by
      rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
    rw [hpf, Finset.sum_singleton, hfac, Nat.mul_div_cancel _ hp.pos]
    omega
  · have hpf : (p * q).primeFactors = {p, q} := by
      rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
      rfl
    have hfp : (p * q).factorization p = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hp.factorization_self,
          hq.factorization, Finsupp.single_eq_of_ne hpq, add_zero]
    have hfq : (p * q).factorization q = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hq.factorization_self,
          hp.factorization, Finsupp.single_eq_of_ne (Ne.symm hpq), zero_add]
    rw [hpf, Finset.sum_pair hpq, hfp, hfq, mul_one, mul_one,
        Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos]
    omega

private def gbTable : List (ℕ × ℕ) := [
  (2, 2),
  (3, 3),
  (3, 5),
  (3, 7),
  (5, 7),
  (3, 11),
  (3, 13),
  (5, 13),
  (3, 17),
  (3, 19),
  (5, 19),
  (3, 23),
  (5, 23),
  (7, 23),
  (3, 29),
  (3, 31),
  (5, 31),
  (7, 31),
  (3, 37),
  (5, 37),
  (3, 41),
  (3, 43),
  (5, 43),
  (3, 47),
  (5, 47),
  (7, 47),
  (3, 53),
  (5, 53),
  (7, 53),
  (3, 59),
  (3, 61),
  (5, 61),
  (7, 61),
  (3, 67),
  (5, 67),
  (3, 71),
  (3, 73),
  (5, 73),
  (7, 73),
  (3, 79),
  (5, 79),
  (3, 83),
  (5, 83),
  (7, 83),
  (3, 89),
  (5, 89),
  (7, 89),
  (19, 79),
  (3, 97),
  (5, 97),
  (3, 101),
  (3, 103),
  (5, 103),
  (3, 107),
  (3, 109),
  (5, 109),
  (3, 113),
  (5, 113),
  (7, 113),
  (13, 109),
  (11, 113),
  (13, 113),
  (19, 109),
  (3, 127),
  (5, 127),
  (3, 131),
  (5, 131),
  (7, 131),
  (3, 137),
  (3, 139),
  (5, 139),
  (7, 139),
  (11, 137),
  (11, 139),
  (3, 149),
  (3, 151),
  (5, 151),
  (7, 151),
  (3, 157),
  (5, 157),
  (7, 157),
  (3, 163),
  (5, 163),
  (3, 167),
  (5, 167),
  (7, 167),
  (3, 173),
  (5, 173),
  (7, 173),
  (3, 179),
  (3, 181),
  (5, 181),
  (7, 181),
  (11, 179),
  (11, 181),
  (3, 191),
  (3, 193),
  (5, 193),
  (3, 197)
]

private def checkGB : List (ℕ × ℕ) → ℕ → Bool
  | [], nextN => Nat.beq nextN 101
  | (p, q) :: rest, nextN =>
    Nat.blt p 400 && Nat.blt q 400 && isPrimeFast p && isPrimeFast q &&
    Nat.beq (Nat.add p q) (Nat.mul 2 nextN) &&
    checkGB rest (Nat.add nextN 1)

private theorem gb_ok : checkGB gbTable 2 = true := by decide +kernel

private lemma checkGB_sound : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    checkGB L s = true → ∀ n, s ≤ n → n ≤ 100 → ∃ x : ℕ, ad x = 2 * n
  | [], s, h, n, hsn, hn => by simp only [checkGB, Nat.beq_eq] at h; omega
  | (p, q) :: rest, s, h, n, hsn, hn => by
    simp only [checkGB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨hplt, hqlt⟩, hp⟩, hq⟩, hsum⟩, hrest⟩ := h
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · refine ⟨p * q, ?_⟩
      rw [ad_prime_mul (prime_of_isPrimeFast hplt hp) (prime_of_isPrimeFast hqlt hq)]
      exact hsum
    · exact checkGB_sound rest (s + 1) hrest n (by omega) hn

end OMA.P_oeis_a357039_R1_H1

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := fun n hn100 hn2 =>
  OMA.P_oeis_a357039_R1_H1.checkGB_sound
    OMA.P_oeis_a357039_R1_H1.gbTable 2
    OMA.P_oeis_a357039_R1_H1.gb_ok n hn2 hn100
