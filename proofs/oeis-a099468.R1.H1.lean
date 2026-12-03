import OMAReductions.R_oeis_a099468_R1

-- Step oeis-a099468.R1.H1: hypothesis H1 of reduction oeis-a099468.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, n ≤ 400 → Odd n → Good n → n ∈ terms

namespace OMA.P_oeis_a099468_R1_H1

open OMA.S_oeis_a099468

private def noDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, x =>
    if Nat.ble (Nat.mul d d) x then
      if Nat.beq (Nat.mod x d) 0 then false
      else noDivAux fuel (Nat.add d 1) x
    else true

private def isPrimeFast (p : ℕ) : Bool :=
  Nat.ble 2 p && noDivAux 30 2 p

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

private lemma prime_of_isPrimeFast {p : ℕ} (hp : p < 900) (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, Nat.ble_eq] at h
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact noDivAux_sound 30 2 p (by omega) h.2 q hq.two_le hqsq (Nat.minFac_dvd p)

private def isSmallTerm (n : ℕ) : Bool :=
  Nat.beq n 1 || Nat.beq n 21 || Nat.beq n 45 || Nat.beq n 51 ||
  Nat.beq n 81 || Nat.beq n 213 || Nat.beq n 249 || Nat.beq n 315

private lemma mem_terms_of_isSmallTerm {n : ℕ} (h : isSmallTerm n = true) : n ∈ terms := by
  simp only [isSmallTerm, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private def kTable : List ℕ := [
  999, 0, 0, 0, 2, 0, 0, 2, 0, 0, 999, 0, 2, 2, 0, 0, 2, 3, 0, 2,
  0, 0, 999, 0, 2, 999, 0, 2, 2, 0, 0, 2, 4, 0, 2, 0, 0, 2, 3, 0,
  999, 0, 2, 5, 0, 3, 2, 3, 0, 2, 0, 0, 2, 0, 0, 5, 0, 3, 5, 3,
  6, 2, 3, 0, 8, 0, 2, 2, 0, 0, 5, 4, 2, 2, 0, 0, 2, 3, 0, 2,
  3, 0, 8, 0, 2, 5, 0, 2, 2, 0, 0, 5, 3, 2, 2, 0, 0, 2, 0, 0,
  5, 4, 4, 2, 4, 0, 999, 3, 3, 2, 3, 0, 2, 0, 0, 5, 0, 2, 2, 0,
  0, 5, 3, 2, 999, 0, 2, 8, 0, 2, 8, 0, 2, 2, 0, 0, 2, 7, 0, 2,
  0, 0, 8, 4, 2, 5, 0, 3, 5, 3, 3, 2, 3, 0, 2, 0, 0, 999, 0, 3,
  8, 4, 3, 2, 4, 0, 2, 3, 0, 5, 3, 2, 2, 0, 0, 8, 0, 2, 5, 0,
  3, 2, 4, 0, 2, 3, 0, 2, 3, 0, 5, 0, 2, 8, 0, 5, 2, 4, 0, 5
]

private def checkOdd : List ℕ → ℕ → Bool
  | [], nextN => Nat.beq nextN 401
  | k :: rest, nextN =>
    let ok := if Nat.beq k 999 then isSmallTerm nextN
              else
                let v := Nat.add nextN (Nat.mul (Nat.mul 2 k) (Nat.sub k 1))
                Nat.blt v (Nat.mul 2 nextN) && Nat.blt v 900 && isPrimeFast v
    ok && checkOdd rest (Nat.add nextN 2)

private theorem table_ok : checkOdd kTable 1 = true := by decide +kernel

private lemma checkOdd_sound : ∀ (L : List ℕ) (s : ℕ),
    Odd s → checkOdd L s = true →
    ∀ n, s ≤ n → n ≤ 400 → Odd n → Good n → n ∈ terms
  | [], s, _, h, n, hsn, hn, _, _ => by simp only [checkOdd, Nat.beq_eq] at h; omega
  | k :: rest, s, hs, h, n, hsn, hn, hodd, hgood => by
    simp only [checkOdd, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · by_cases hk : Nat.beq k 999 = true
      · rw [if_pos hk] at h
        exact mem_terms_of_isSmallTerm h.1
      · rw [if_neg hk] at h
        simp only [Bool.and_eq_true, Nat.blt_eq] at h
        have hv_lt : m s k < 2 * s := h.1.1.1
        have hv_prime : (m s k).Prime := prime_of_isPrimeFast h.1.1.2 h.1.2
        exact absurd hv_prime (hgood k hv_lt)
    · have hs2 : Odd (s + 2) := by obtain ⟨t, rfl⟩ := hs; exact ⟨t + 1, by ring⟩
      have hge : s + 2 ≤ n := by
        obtain ⟨t1, rfl⟩ := hs
        obtain ⟨t2, rfl⟩ := hodd
        omega
      exact checkOdd_sound rest (s + 2) hs2 h.2 n hge hn hodd hgood

end OMA.P_oeis_a099468_R1_H1

theorem OMA.solution : OMA.R_oeis_a099468_R1.H1 := fun n hn400 hodd hgood =>
  OMA.P_oeis_a099468_R1_H1.checkOdd_sound
    OMA.P_oeis_a099468_R1_H1.kTable 1 ⟨0, rfl⟩
    OMA.P_oeis_a099468_R1_H1.table_ok n
    (by obtain ⟨t, rfl⟩ := hodd; omega) hn400 hodd hgood
