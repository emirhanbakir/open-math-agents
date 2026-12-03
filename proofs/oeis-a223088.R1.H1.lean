import OMAReductions.R_oeis_a223088_R1

-- Step oeis-a223088.R1.H1: hypothesis H1 of reduction oeis-a223088.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → a n ≠ a 1

namespace OMA.P_oeis_a223088_R1_H1

open OMA.S_oeis_a223088

private def fFast (n : ℕ) : ℕ :=
  if Nat.beq (Nat.mod n 2) 0 then Nat.div (Nat.mul 3 n) 2
  else if Nat.beq (Nat.mod n 4) 1 then Nat.div (Nat.add (Nat.mul 3 n) 1) 4
  else Nat.div (Nat.sub (Nat.mul 3 n) 1) 4

private lemma fFast_eq (n : ℕ) : fFast n = f n := by
  unfold fFast f
  by_cases h2 : n % 2 = 0
  · have hb2 : Nat.beq (Nat.mod n 2) 0 = true := Nat.beq_eq.mpr h2
    rw [if_pos hb2, if_pos h2]; rfl
  · have hb2 : ¬ Nat.beq (Nat.mod n 2) 0 = true := fun h => h2 (Nat.beq_eq.mp h)
    rw [if_neg hb2, if_neg h2]
    by_cases h4 : n % 4 = 1
    · have hb4 : Nat.beq (Nat.mod n 4) 1 = true := Nat.beq_eq.mpr h4
      rw [if_pos hb4, if_pos h4]; rfl
    · have hb4 : ¬ Nat.beq (Nat.mod n 4) 1 = true := fun h => h4 (Nat.beq_eq.mp h)
      rw [if_neg hb4, if_neg h4]; rfl

private def checkSteps : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, cur =>
    let nxt := fFast cur
    !(Nat.beq nxt 82) && checkSteps rem nxt

private theorem steps_ok : checkSteps 299 82 = true := by decide +kernel

private lemma checkSteps_sound : ∀ (rem cur : ℕ),
    checkSteps rem cur = true → ∀ k, 1 ≤ k → k ≤ rem → f^[k] cur ≠ 82
  | 0, _, _, k, hk1, hk0 => by omega
  | rem + 1, cur, hchk, k, hk1, hkrem => by
    simp only [checkSteps, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨hne, hrest⟩ := hchk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply, ← fFast_eq]
    cases k' with
    | zero =>
      intro hc
      exact Bool.false_ne_true (hne.symm.trans (Nat.beq_eq.mpr hc))
    | succ k'' => exact checkSteps_sound rem (fFast cur) hrest (k'' + 1) (by omega) (by omega)

end OMA.P_oeis_a223088_R1_H1

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n hn300 hn2
  unfold OMA.S_oeis_a223088.a
  change OMA.S_oeis_a223088.f^[n - 1] 82 ≠ 82
  exact OMA.P_oeis_a223088_R1_H1.checkSteps_sound 299 82
    OMA.P_oeis_a223088_R1_H1.steps_ok (n - 1) (by omega) (by omega)
