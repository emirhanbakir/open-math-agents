import OMAReductions.R_oeis_a091508_R1

-- Step oeis-a091508.R1.H1: hypothesis H1 of reduction oeis-a091508.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ j : ℕ, b n j = 1

namespace OMA.P_oeis_a091508_R1_H1

open OMA.S_oeis_a091508

private def gcdOpt : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, a, b => if Nat.beq b 0 then some a else gcdOpt f b (Nat.mod a b)

private lemma gcdOpt_sound : ∀ (f a b g : ℕ), gcdOpt f a b = some g → g = Nat.gcd a b
  | 0, _, _, _, h => by cases h
  | f + 1, a, b, g, h => by
    unfold gcdOpt at h
    by_cases hb : Nat.beq b 0 = true
    · rw [if_pos hb] at h
      have hbz : b = 0 := Nat.beq_eq.mp hb
      subst hbz
      injection h with hga
      simp [hga]
    · rw [if_neg hb] at h
      have ih := gcdOpt_sound f b (Nat.mod a b) g h
      have h1 : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [h1]; exact ih

private def bFast : ℕ → ℕ → Option ℕ
  | n, 0 => some n
  | n, j + 1 =>
    match bFast n j with
    | none => none
    | some v =>
      match gcdOpt 30 (Nat.add j 2) v with
      | none => none
      | some g =>
        if Nat.beq g 1 then some (Nat.add v (Nat.add j 2))
        else some (Nat.div v g)

private lemma bFast_sound : ∀ (n j v : ℕ), bFast n j = some v → v = b n j
  | n, 0, v, h => by simp [bFast] at h; exact h.symm
  | n, j + 1, v, h => by
    unfold bFast at h
    cases hprev : bFast n j with
    | none => rw [hprev] at h; cases h
    | some prev =>
      rw [hprev] at h
      dsimp only at h
      have hprev_eq : prev = b n j := bFast_sound n j prev hprev
      cases hgcd : gcdOpt 30 (Nat.add j 2) prev with
      | none => rw [hgcd] at h; cases h
      | some g =>
        rw [hgcd] at h
        dsimp only at h
        have hg_eq : g = Nat.gcd (j + 2) (b n j) := by
          rw [← hprev_eq]
          exact gcdOpt_sound 30 (j + 2) prev g hgcd
        unfold b
        by_cases hg1 : Nat.beq g 1 = true
        · rw [if_pos hg1] at h
          have hg1' : Nat.gcd (j + 2) (b n j) = 1 := by rw [← hg_eq]; exact Nat.beq_eq.mp hg1
          rw [if_pos hg1']
          injection h with hv
          rw [← hv, ← hprev_eq]
          rfl
        · rw [if_neg hg1] at h
          have hg1' : Nat.gcd (j + 2) (b n j) ≠ 1 := fun hc => hg1 (Nat.beq_eq.mpr (by rw [hg_eq]; exact hc))
          rw [if_neg hg1']
          injection h with hv
          rw [← hv, ← hg_eq, ← hprev_eq]
          rfl

private def jTable : List ℕ := [
  0, 1, 110, 6, 4, 2, 24, 21, 24, 110, 110, 3, 6, 4, 4, 5, 21, 24, 21, 8,
  110, 24, 24, 3, 110, 110, 10, 110, 8, 6, 5, 7, 18, 4, 5, 18, 8, 21, 21, 110,
  7, 21, 18, 8, 8, 110, 110, 110, 110, 24, 14, 10, 8, 110, 7, 110, 15, 10, 6, 4,
  8, 8, 8, 14, 110, 5, 110, 9, 6, 18, 18, 18, 8, 5, 24, 110, 9, 8, 15, 135,
  21, 21, 14, 24, 10, 7, 7, 7, 135, 18, 110, 8, 14, 8, 8, 110, 6, 110, 16, 18,
  8, 110, 14, 12, 8, 14, 8, 6, 9, 8, 8, 21, 12, 7, 21, 10, 8, 15, 15, 4,
  110, 6, 15, 16, 10, 8, 135, 15, 24, 8, 110, 21, 14, 110, 110, 8, 15, 110, 7, 9,
  110, 6, 6, 8, 8, 18, 9, 15, 9, 8, 8, 44, 7, 24, 18, 110, 18, 9, 9, 110,
  44, 15, 12, 24, 9, 21, 21, 24, 8, 14, 110, 9, 24, 10, 21, 14, 110, 7, 8, 5,
  10, 135, 135, 21, 14, 110, 24, 9, 8, 14, 14, 10, 16, 8, 8, 6, 9, 6, 15, 7,
  14, 16, 10, 8, 110, 8, 8, 12, 7, 14, 8, 14, 10, 8, 8, 6, 9, 8, 14, 24,
  14, 9, 7, 21, 8, 8, 16, 18, 15, 12, 12, 11, 21, 21, 44, 18, 16, 8, 8, 5,
  9, 15, 21, 14, 18, 110, 110, 23, 14, 15, 9, 110, 24, 10, 10, 14, 23, 135, 110, 14,
  9, 24, 24, 21, 9, 110, 135, 21, 14, 14, 14, 110, 14, 110, 6, 7, 8, 15, 15, 15,
  110, 7, 21, 18, 10, 110, 110, 9, 9, 6, 21, 135, 18, 8, 14, 16, 135, 9, 24, 8
]

private def checkTable : List ℕ → ℕ → Bool
  | [], nextN => Nat.beq nextN 301
  | j :: rest, nextN =>
    (match bFast nextN j with | some v => Nat.beq v 1 | none => false) &&
    checkTable rest (Nat.add nextN 1)

private theorem table_ok : checkTable jTable 1 = true := by decide +kernel

private lemma checkTable_sound : ∀ (L : List ℕ) (s : ℕ),
    checkTable L s = true → ∀ n, s ≤ n → n ≤ 300 → ∃ j : ℕ, b n j = 1
  | [], s, h, n, hsn, hn => by simp only [checkTable, Nat.beq_eq] at h; omega
  | j :: rest, s, h, n, hsn, hn => by
    simp only [checkTable, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · refine ⟨j, ?_⟩
      cases hbf : bFast s j with
      | none => rw [hbf] at h; simp at h
      | some v =>
        rw [hbf] at h
        have hv1 : v = 1 := Nat.beq_eq.mp h.1
        rw [← bFast_sound s j v hbf, hv1]
    · exact checkTable_sound rest (s + 1) h.2 n (by omega) hn

end OMA.P_oeis_a091508_R1_H1

theorem OMA.solution : OMA.R_oeis_a091508_R1.H1 := fun n hn300 hn0 =>
  OMA.P_oeis_a091508_R1_H1.checkTable_sound
    OMA.P_oeis_a091508_R1_H1.jTable 1
    OMA.P_oeis_a091508_R1_H1.table_ok n (by omega) hn300
