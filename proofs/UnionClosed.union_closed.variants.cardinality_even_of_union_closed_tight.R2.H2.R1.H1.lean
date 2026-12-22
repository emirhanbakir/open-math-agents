import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H2_R1

/-!
Proof of hypothesis `H1` of reduction `R2.H2.R1` for
`UnionClosed.union_closed.variants.cardinality_even_of_union_closed_tight`.
Credit: @emirhanbakir
-/

private lemma union_member (A : Finset (Finset ℕ)) (hEmpty : ∅ ∈ A)
    (hClosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (B : Finset (Finset ℕ)) (hB : B ⊆ A) :
    B.biUnion id ∈ A := by
  induction B using Finset.induction_on with
  | empty => simpa using hEmpty
  | @insert X B _ ih =>
    rw [Finset.biUnion_insert]
    exact hClosed X (hB (Finset.mem_insert_self _ _)) _
      (ih (fun _ hY => hB (Finset.mem_insert_of_mem hY)))

theorem OMA.solution :
    OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H2_R1.H1 := by
  intro A hEmpty hClosed hHalf hMissing hEq
  by_contra! hCap
  obtain ⟨i, hi⟩ := hHalf
  let U : Finset ℕ := A.biUnion id
  let pattern : ℕ → Finset (Finset ℕ) := fun j => A.filter (fun X => j ∈ X)
  let patterns : Finset (Finset (Finset ℕ)) := U.image pattern
  let omitted : Finset (Finset ℕ) → Finset ℕ := fun P => (A \ P).biUnion id
  set m : ℕ := (pattern i).card with hm_def
  have hAcard : A.card = 2 * m := hi.symm
  have hPcard : patterns.card = m := by
    change A.card = 2 * patterns.card at hEq
    omega
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨∅, hEmpty⟩
  have hm_pos : 0 < m := by omega
  have hU_mem : U ∈ A := union_member A hEmpty hClosed A (fun _ h => h)
  have hSubU : ∀ X ∈ A, X ⊆ U := by
    intro X hX x hx
    exact Finset.mem_biUnion.mpr ⟨X, hX, hx⟩
  have hiU : i ∈ U := by
    obtain ⟨X, hX⟩ := Finset.card_pos.mp hm_pos
    exact Finset.mem_biUnion.mpr ⟨X, (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩
  have hPi : pattern i ∈ patterns := Finset.mem_image_of_mem _ hiU
  have hOmit : ∀ {P : Finset (Finset ℕ)} {j : ℕ},
      j ∈ omitted P ↔ ∃ X ∈ pattern j, X ∉ P := by
    intro P j
    constructor
    · intro hj
      obtain ⟨X, hX, hjX⟩ := Finset.mem_biUnion.mp hj
      have h := Finset.mem_sdiff.mp hX
      exact ⟨X, Finset.mem_filter.mpr ⟨h.1, hjX⟩, h.2⟩
    · rintro ⟨X, hX, hn⟩
      have h := Finset.mem_filter.mp hX
      exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_sdiff.mpr ⟨h.1, hn⟩, h.2⟩
  have hAvoid : ∀ j : ℕ, j ∉ omitted (pattern j) := by
    intro j hj
    obtain ⟨X, hX, hn⟩ := hOmit.mp hj
    exact hn hX
  have hSubset : ∀ {P Q : Finset (Finset ℕ)},
      P ∈ patterns → omitted P = omitted Q → P ⊆ Q := by
    intro P Q hP hEqO
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    intro X hX
    by_contra hXQ
    have hj : j ∈ omitted Q := hOmit.mpr ⟨X, hX, hXQ⟩
    exact hAvoid j (hEqO.symm ▸ hj)
  let otherPatterns := patterns.erase (pattern i)
  let setsWithI := otherPatterns.image omitted
  have hInj : Set.InjOn omitted (otherPatterns : Set (Finset (Finset ℕ))) := by
    intro P hP Q hQ he
    have hmP : P ∈ patterns := (Finset.mem_erase.mp (show P ∈ otherPatterns from hP)).2
    have hmQ : Q ∈ patterns := (Finset.mem_erase.mp (show Q ∈ otherPatterns from hQ)).2
    exact Finset.Subset.antisymm (hSubset hmP he) (hSubset hmQ he.symm)
  have hCount : setsWithI.card = m - 1 := by
    change (otherPatterns.image omitted).card = m - 1
    rw [Finset.card_image_of_injOn hInj, Finset.card_erase_of_mem hPi, hPcard]
  have hUFresh : U ∉ setsWithI := by
    intro h
    obtain ⟨P, hP, hEqO⟩ := Finset.mem_image.mp h
    obtain ⟨j, hj, hjP⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
    exact hAvoid j (by rw [hjP, hEqO]; exact hj)
  have hInsertSub : insert U setsWithI ⊆ pattern i := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact Finset.mem_filter.mpr ⟨hU_mem, hiU⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hX
      have hne : P ≠ pattern i := (Finset.mem_erase.mp hP).1
      have hCard : P.card ≤ (pattern i).card := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
        have := hCap j
        change 2 * (pattern j).card ≤ A.card at this
        omega
      have hNot : ¬ pattern i ⊆ P :=
        fun hs => hne (Finset.eq_of_subset_of_card_le hs hCard).symm
      have hExists : ∃ S ∈ pattern i, S ∉ P := by
        by_contra hNone
        apply hNot
        intro S hS
        by_contra hs
        exact hNone ⟨S, hS, hs⟩
      exact Finset.mem_filter.mpr
        ⟨union_member A hEmpty hClosed _ (fun S hS => (Finset.mem_sdiff.mp hS).1),
          hOmit.mpr hExists⟩
  have hInsertEq : insert U setsWithI = pattern i := by
    apply Finset.eq_of_subset_of_card_le hInsertSub
    rw [Finset.card_insert_of_notMem hUFresh, hCount]
    omega
  have hOmitRep : ∀ M ∈ pattern i, M ≠ U → ∃ j : ℕ, M = omitted (pattern j) := by
    intro M hM hMU
    rw [← hInsertEq] at hM
    rcases Finset.mem_insert.mp hM with rfl | hM
    · exact (hMU rfl).elim
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hM
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
      exact ⟨j, rfl⟩
  have hDownCard : ∀ j : ℕ, m ≤ (A.filter (fun Y => Y ⊆ omitted (pattern j))).card := by
    intro j
    have hSub : A \ pattern j ⊆ A.filter (fun Y => Y ⊆ omitted (pattern j)) := by
      intro Y hY
      have hYA : Y ∈ A := (Finset.mem_sdiff.mp hY).1
      refine Finset.mem_filter.mpr ⟨hYA, ?_⟩
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨Y, hY, hx⟩
    have hle := Finset.card_le_card hSub
    have hPjSub : pattern j ⊆ A := Finset.filter_subset _ _
    have hSdiff : (A \ pattern j).card = A.card - (pattern j).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPjSub]
    have hCapj : 2 * (pattern j).card ≤ A.card := hCap j
    omega
  let B : Finset (Finset ℕ) := A \ pattern i
  let Si : Finset ℕ := omitted (pattern i)
  have hPiSub : pattern i ⊆ A := Finset.filter_subset _ _
  have hBcard : B.card = m := by
    have hSdiff : (A \ pattern i).card = A.card - (pattern i).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPiSub]
    change (A \ pattern i).card = m
    omega
  have hEmptyB : ∅ ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨hEmpty, ?_⟩
    intro h
    exact Finset.notMem_empty i (Finset.mem_filter.mp h).2
  have hSiB : Si ∈ B := by
    refine Finset.mem_sdiff.mpr
      ⟨union_member A hEmpty hClosed _ (fun _ h => (Finset.mem_sdiff.mp h).1), ?_⟩
    intro h
    exact hAvoid i (Finset.mem_filter.mp h).2
  have hSubSi : ∀ T ∈ B, T ⊆ Si := by
    intro T hT x hx
    exact Finset.mem_biUnion.mpr ⟨T, hT, hx⟩
  have hUnionAB : B ∪ pattern i = A := Finset.sdiff_union_of_subset hPiSub
  have hU_in_Pi : U ∈ pattern i := Finset.mem_filter.mpr ⟨hU_mem, hiU⟩
  by_cases hm1 : m = 1
  · have hBeq : ({∅} : Finset (Finset ℕ)) = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro X hX; simp only [Finset.mem_singleton] at hX; rw [hX]; exact hEmptyB
      · simp [hBcard, hm1]
    have hPieq : ({U} : Finset (Finset ℕ)) = pattern i := by
      apply Finset.eq_of_subset_of_card_le
      · intro X hX; simp only [Finset.mem_singleton] at hX; rw [hX]; exact hU_in_Pi
      · simp [← hm_def, hm1]
    have hAchar : ∀ Z ∈ A, Z = ∅ ∨ Z = U := by
      intro Z hZ
      rw [← hUnionAB] at hZ
      rcases Finset.mem_union.mp hZ with hZB | hZPi
      · rw [← hBeq] at hZB; exact Or.inl (Finset.mem_singleton.mp hZB)
      · rw [← hPieq] at hZPi; exact Or.inr (Finset.mem_singleton.mp hZPi)
    obtain ⟨X, hXA, Y, hYA, hXY⟩ := hMissing
    rcases hAchar X hXA with rfl | rfl <;> rcases hAchar Y hYA with rfl | rfl
    · exact hXY (by simpa using hEmpty)
    · exact hXY (by simpa using hEmpty)
    · exact hXY (by simpa using hEmpty)
    · exact hXY (by simpa using hU_mem)
  · have hSi_ne : Si ≠ ∅ := by
      intro h0
      have hBsub : B ⊆ {∅} := by
        intro T hT
        rw [Finset.mem_singleton, ← Finset.subset_empty, ← h0]
        exact hSubSi T hT
      have hle := Finset.card_le_card hBsub
      simp [hBcard] at hle
      omega
    by_cases hm2 : m = 2
    · have hBeq : ({∅, Si} : Finset (Finset ℕ)) = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX
          · exact hEmptyB
          · rw [Finset.mem_singleton.mp hX]; exact hSiB
        · rw [Finset.card_pair hSi_ne.symm, hBcard, hm2]
      have hErasePos : 0 < ((pattern i).erase U).card := by
        rw [Finset.card_erase_of_mem hU_in_Pi, ← hm_def, hm2]
        omega
      obtain ⟨M, hMe⟩ := Finset.card_pos.mp hErasePos
      have hMU : M ≠ U := (Finset.mem_erase.mp hMe).1
      have hMPi : M ∈ pattern i := (Finset.mem_erase.mp hMe).2
      have hPieq : ({M, U} : Finset (Finset ℕ)) = pattern i := by
        apply Finset.eq_of_subset_of_card_le
        · intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX
          · exact hMPi
          · rw [Finset.mem_singleton.mp hX]; exact hU_in_Pi
        · rw [Finset.card_pair hMU, ← hm_def, hm2]
      by_cases hInter : (M ∩ Si).Nonempty
      · obtain ⟨a, ha⟩ := hInter
        have haM : a ∈ M := (Finset.mem_inter.mp ha).1
        have haSi : a ∈ Si := (Finset.mem_inter.mp ha).2
        have hMA : M ∈ A := hPiSub hMPi
        have haU : a ∈ U := hSubU M hMA haM
        have hSiA : Si ∈ A := (Finset.mem_sdiff.mp hSiB).1
        have hSi_not_Pi : Si ∉ pattern i := (Finset.mem_sdiff.mp hSiB).2
        have hSiM : Si ≠ M := fun h => hSi_not_Pi (h ▸ hMPi)
        have hSiU : Si ≠ U := fun h => hSi_not_Pi (h ▸ hU_in_Pi)
        have hTripSub : ({Si, M, U} : Finset (Finset ℕ)) ⊆ pattern a := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX
          · exact Finset.mem_filter.mpr ⟨hSiA, haSi⟩
          · rcases Finset.mem_insert.mp hX with rfl | hX
            · exact Finset.mem_filter.mpr ⟨hMA, haM⟩
            · rw [Finset.mem_singleton.mp hX]
              exact Finset.mem_filter.mpr ⟨hU_mem, haU⟩
        have hTripCard : ({Si, M, U} : Finset (Finset ℕ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hMU]
          simp [hSiM, hSiU]
        have hle := Finset.card_le_card hTripSub
        rw [hTripCard] at hle
        have hCapa : 2 * (pattern a).card ≤ A.card := hCap a
        omega
      · have hMSiEmpty : M ∩ Si = ∅ := Finset.not_nonempty_iff_eq_empty.mp hInter
        have hAchar : ∀ Z ∈ A, Z = ∅ ∨ Z = Si ∨ Z = M ∨ Z = U := by
          intro Z hZ
          rw [← hUnionAB] at hZ
          rcases Finset.mem_union.mp hZ with hZB | hZPi
          · rw [← hBeq] at hZB
            rcases Finset.mem_insert.mp hZB with rfl | hZB
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp hZB))
          · rw [← hPieq] at hZPi
            rcases Finset.mem_insert.mp hZPi with rfl | hZPi
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hZPi)))
        have hSiA : Si ∈ A := (Finset.mem_sdiff.mp hSiB).1
        have hMA : M ∈ A := hPiSub hMPi
        obtain ⟨X, hXA, Y, hYA, hXY⟩ := hMissing
        rcases hAchar X hXA with rfl | rfl | rfl | rfl <;>
          rcases hAchar Y hYA with rfl | rfl | rfl | rfl
        · exact hXY (by simpa using hEmpty)
        · exact hXY (by simpa using hEmpty)
        · exact hXY (by simpa using hEmpty)
        · exact hXY (by simpa using hEmpty)
        · exact hXY (by simpa using hEmpty)
        · exact hXY (by simpa using hSiA)
        · exact hXY (by rw [Finset.inter_comm, hMSiEmpty]; exact hEmpty)
        · exact hXY (by rw [Finset.inter_eq_left.mpr (hSubU Si hSiA)]; exact hSiA)
        · exact hXY (by simpa using hEmpty)
        · exact hXY (by rw [hMSiEmpty]; exact hEmpty)
        · exact hXY (by simpa using hMA)
        · exact hXY (by rw [Finset.inter_eq_left.mpr (hSubU _ hMA)]; exact hMA)
        · exact hXY (by simpa using hEmpty)
        · exact hXY (by rw [Finset.inter_eq_right.mpr (hSubU Si hSiA)]; exact hSiA)
        · exact hXY (by rw [Finset.inter_eq_right.mpr (hSubU _ hMA)]; exact hMA)
        · exact hXY (by simpa using hU_mem)
    · have hm3 : 3 ≤ m := by omega
      have hSiInE : Si ∈ B.erase ∅ := Finset.mem_erase.mpr ⟨hSi_ne, hSiB⟩
      have hB3pos : 0 < ((B.erase ∅).erase Si).card := by
        rw [Finset.card_erase_of_mem hSiInE, Finset.card_erase_of_mem hEmptyB, hBcard]
        omega
      obtain ⟨T, hT⟩ := Finset.card_pos.mp hB3pos
      have hTSi : T ≠ Si := (Finset.mem_erase.mp hT).1
      have hTe : T ∈ B.erase ∅ := (Finset.mem_erase.mp hT).2
      have hTne : T ≠ ∅ := (Finset.mem_erase.mp hTe).1
      have hTB : T ∈ B := (Finset.mem_erase.mp hTe).2
      obtain ⟨a, haT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
      have hTA : T ∈ A := (Finset.mem_sdiff.mp hTB).1
      have hT_not_Pi : T ∉ pattern i := (Finset.mem_sdiff.mp hTB).2
      have hSubPi : ∀ X ∈ pattern i, T ⊆ X := by
        intro X hX
        let C : Finset (Finset ℕ) := (pattern i).filter (fun Y => Y ⊆ X)
        have hCne : C.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨hX, Finset.Subset.refl X⟩⟩
        obtain ⟨M, hMC, hMmin⟩ := Finset.exists_min_image C Finset.card hCne
        have hMPi : M ∈ pattern i := (Finset.mem_filter.mp hMC).1
        have hMX : M ⊆ X := (Finset.mem_filter.mp hMC).2
        have hMin : ∀ Y ∈ pattern i, Y ⊆ M → Y = M := by
          intro Y hY hYM
          have hYC : Y ∈ C := Finset.mem_filter.mpr ⟨hY, hYM.trans hMX⟩
          exact Finset.eq_of_subset_of_card_le hYM (hMmin Y hYC)
        have hMU : M ≠ U := by
          intro hEqU
          have hEpos : 0 < ((pattern i).erase U).card := by
            rw [Finset.card_erase_of_mem hU_in_Pi, ← hm_def]
            omega
          obtain ⟨Y, hYe⟩ := Finset.card_pos.mp hEpos
          have hYU : Y ≠ U := (Finset.mem_erase.mp hYe).1
          have hYPi : Y ∈ pattern i := (Finset.mem_erase.mp hYe).2
          have hYSubM : Y ⊆ M := hEqU ▸ hSubU Y (hPiSub hYPi)
          exact hYU (hEqU ▸ hMin Y hYPi hYSubM)
        obtain ⟨j, hMj⟩ := hOmitRep M hMPi hMU
        have hDownM : m ≤ (A.filter (fun Y => Y ⊆ M)).card := hMj ▸ hDownCard j
        have hSplit : A.filter (fun Y => Y ⊆ M) =
            B.filter (fun Y => Y ⊆ M) ∪ (pattern i).filter (fun Y => Y ⊆ M) := by
          rw [← hUnionAB, Finset.filter_union]
        have hPiSubSing : (pattern i).filter (fun Y => Y ⊆ M) ⊆ {M} := by
          intro Y hY
          rw [Finset.mem_singleton]
          exact hMin Y (Finset.mem_filter.mp hY).1 (Finset.mem_filter.mp hY).2
        have hPiCardLe : ((pattern i).filter (fun Y => Y ⊆ M)).card ≤ 1 := by
          simpa using Finset.card_le_card hPiSubSing
        have hBDown : m - 1 ≤ (B.filter (fun Y => Y ⊆ M)).card := by
          have hle := Finset.card_union_le
            (B.filter (fun Y => Y ⊆ M)) ((pattern i).filter (fun Y => Y ⊆ M))
          rw [← hSplit] at hle
          omega
        have hTM : T ⊆ M := by
          by_contra hNotTM
          have hNotSiM : ¬ Si ⊆ M := fun h => hNotTM ((hSubSi T hTB).trans h)
          have hSubErase : B.filter (fun Y => Y ⊆ M) ⊆ (B.erase T).erase Si := by
            intro Y hY
            have hYB : Y ∈ B := (Finset.mem_filter.mp hY).1
            have hYM : Y ⊆ M := (Finset.mem_filter.mp hY).2
            refine Finset.mem_erase.mpr ⟨fun h => hNotSiM (h ▸ hYM), ?_⟩
            exact Finset.mem_erase.mpr ⟨fun h => hNotTM (h ▸ hYM), hYB⟩
          have hSiInET : Si ∈ B.erase T := Finset.mem_erase.mpr ⟨hTSi.symm, hSiB⟩
          have hle := Finset.card_le_card hSubErase
          rw [Finset.card_erase_of_mem hSiInET, Finset.card_erase_of_mem hTB, hBcard] at hle
          omega
        exact hTM.trans hMX
      have hInsSub : insert T (pattern i) ⊆ pattern a := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact Finset.mem_filter.mpr ⟨hTA, haT⟩
        · exact Finset.mem_filter.mpr ⟨hPiSub hX, hSubPi X hX haT⟩
      have hle := Finset.card_le_card hInsSub
      rw [Finset.card_insert_of_notMem hT_not_Pi, ← hm_def] at hle
      have hCapa : 2 * (pattern a).card ≤ A.card := hCap a
      omega
