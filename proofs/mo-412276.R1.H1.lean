import OMAReductions.R_mo_412276_R1

-- Step mo-412276.R1.H1: hypothesis H1 of reduction mo-412276.R1
-- Credit: @emirhanbakir
-- H1 := ∀ x : ℕ, x ≤ 60 → ∃ j : ℕ, OMA.S_mo_412276.T^[j] (3 ^ x) = 1

namespace OMA.P_mo_412276_R1_H1

open OMA.S_mo_412276

private def stepFast (n : ℕ) : ℕ :=
  if Nat.beq (Nat.mod n 2) 0 then Nat.div n 2 else Nat.add (Nat.mul 3 n) 1

private lemma stepFast_eq (n : ℕ) : stepFast n = T n := by
  unfold stepFast T
  by_cases h : n % 2 = 0
  · have hb : Nat.beq (Nat.mod n 2) 0 = true := Nat.beq_eq.mpr h
    rw [if_pos hb, if_pos h]
    rfl
  · have hb : ¬ Nat.beq (Nat.mod n 2) 0 = true := fun hc => h (Nat.beq_eq.mp hc)
    rw [if_neg hb, if_neg h]
    rfl

private def iterFast : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => iterFast j (stepFast n)

private lemma iterFast_eq : ∀ j n, iterFast j n = T^[j] n
  | 0, _ => rfl
  | j + 1, n => by
    simp only [iterFast, Function.iterate_succ_apply, stepFast_eq]
    exact iterFast_eq j (T n)

private def checkAll : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | j :: rest, x, p3 =>
    Nat.beq (iterFast j p3) 1 && checkAll rest (Nat.add x 1) (Nat.mul p3 3)

private def stepsTable : List ℕ :=
  [0, 7, 19, 111, 22, 96, 33, 76, 75, 43,
   135, 134, 133, 132, 144, 205, 129, 190, 140, 95,
   94, 261, 428, 91, 258, 394, 331, 255, 254, 390,
   389, 388, 462, 461, 460, 459, 458, 457, 456, 455,
   454, 453, 501, 500, 450, 498, 497, 752, 495, 494,
   493, 748, 491, 746, 489, 488, 487, 742, 741, 740,
   739]

private theorem all_ok : checkAll stepsTable 0 1 = true := by decide +kernel

private theorem table_len : stepsTable.length = 61 := by decide

private lemma checkAll_sound : ∀ (L : List ℕ) (start p3 : ℕ),
    p3 = 3 ^ start → checkAll L start p3 = true →
    ∀ x, start ≤ x → x < start + L.length → ∃ j, T^[j] (3 ^ x) = 1 := by
  intro L
  induction L with
  | nil =>
    intro start _ _ _ x hx1 hx2
    simp only [List.length_nil, add_zero] at hx2
    omega
  | cons j rest ih =>
    intro start p3 hp3 hchk x hx1 hx2
    simp only [checkAll, Bool.and_eq_true, Nat.beq_eq] at hchk
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · refine ⟨j, ?_⟩
      rw [← iterFast_eq, ← hp3]
      exact hchk.1
    · have hp3' : Nat.mul p3 3 = 3 ^ (Nat.add start 1) := by
        change p3 * 3 = 3 ^ (start + 1)
        rw [hp3, pow_succ]
      have hx2' : x < Nat.add start 1 + rest.length := by
        simp only [List.length_cons] at hx2
        change x < start + 1 + rest.length
        omega
      exact ih (Nat.add start 1) (Nat.mul p3 3) hp3' hchk.2 x (by change start + 1 ≤ x; omega) hx2'

end OMA.P_mo_412276_R1_H1

theorem OMA.solution : OMA.R_mo_412276_R1.H1 := by
  intro x hx
  exact OMA.P_mo_412276_R1_H1.checkAll_sound
    OMA.P_mo_412276_R1_H1.stepsTable 0 1 rfl
    OMA.P_mo_412276_R1_H1.all_ok x (Nat.zero_le x)
    (by rw [OMA.P_mo_412276_R1_H1.table_len]; omega)
