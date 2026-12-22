import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H2_R1

/-!
Proof of hypothesis `H2` of reduction
`Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R2.H2.R1`
(Fano core on `Fin 13` with non-2-colorable extra blocks `extra = L3 \ image B`).

We normalize the given 7-coloring `c3` of `L3` so `c3 (B c) = c`, greedily edge-color
the uncovered pairs inside `Q` in `Fin 7`, apply Hall's marriage theorem (proved by
pair-counting on `Q`) to color the 5 edges `{u, q}` in `Fin 7`, greedily assign one
`P`-edge in `Fin 7` to each degree-7 vertex of `Q ∪ {u}`, and 6-edge-color the
remaining bipartite graph between `P` and `Q ∪ {u}` in `{7..12}` via
`E19NearBlock.bipartite_edge_coloring`.
Credit: @emirhanbakir
-/

namespace E19FanoH2Proof

open Finset
open scoped Classical

private lemma fano_pair_cover (i j : Fin 7) (hij : i ≠ j) :
    ∃ c : Fin 7, i ∈ ({c, c + 1, c + 3} : Finset (Fin 7)) ∧
      j ∈ ({c, c + 1, c + 3} : Finset (Fin 7)) := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

private lemma fano_lines_meet (c₁ c₂ : Fin 7) :
    (({c₁, c₁ + 1, c₁ + 3} : Finset (Fin 7)) ∩ {c₂, c₂ + 1, c₂ + 3}).Nonempty := by
  fin_cases c₁ <;> fin_cases c₂ <;> decide

private lemma fano_line_card (c : Fin 7) :
    ({c, c + 1, c + 3} : Finset (Fin 7)).card = 3 := by
  fin_cases c <;> decide

private lemma choose2_ge_sub_one (k : ℕ) : k - 1 ≤ k.choose 2 := by
  rcases k with _ | _ | r
  · simp
  · simp
  · have h : (r + 2).choose 2 = (r + 2) * (r + 1) / 2 := Nat.choose_two_right (r + 2)
    rw [h]
    have h2 : 2 * (r + 1) ≤ (r + 2) * (r + 1) := by nlinarith
    omega

private lemma greedy_color_subset
    {E : Finset (Finset (Fin 13))}
    (hE2 : ∀ e ∈ E, e.card = 2)
    (baseForb : Fin 13 → Finset (Fin 7))
    (S₀ : Finset (Finset (Fin 13))) (hS₀E : S₀ ⊆ E)
    (col₀ : Finset (Fin 13) → Fin 7)
    (hProp₀ : ∀ e₁ ∈ S₀, ∀ e₂ ∈ S₀, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col₀ e₁ ≠ col₀ e₂)
    (hBase₀ : ∀ e ∈ S₀, ∀ v ∈ e, col₀ e ∉ baseForb v)
    (hStepBound : ∀ S : Finset (Finset (Fin 13)), S₀ ⊆ S → S ⊆ E → ∀ e ∈ E \ S,
      ∀ x y : Fin 13, e = {x, y} →
      (baseForb x ∪ baseForb y ∪ (S.filter (fun f => x ∈ f)).image col₀ ∪
        (S.filter (fun f => y ∈ f)).image col₀).card < 7 →
      True)
    (hFree : ∀ (S : Finset (Finset (Fin 13))) (col : Finset (Fin 13) → Fin 7),
      S₀ ⊆ S → S ⊆ E →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) →
      (∀ e ∈ S, ∀ v ∈ e, col e ∉ baseForb v) →
      ∀ e ∈ E \ S, ∃ c : Fin 7, ∀ v ∈ e, c ∉ baseForb v ∧
        ∀ f ∈ S, v ∈ f → col f ≠ c) :
    ∃ col : Finset (Fin 13) → Fin 7,
      (∀ e ∈ S₀, col e = col₀ e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) ∧
      (∀ e ∈ E, ∀ v ∈ e, col e ∉ baseForb v) := by
  have _ := hE2
  have _ := hStepBound
  suffices h : ∀ k : ℕ, ∀ S : Finset (Finset (Fin 13)),
      S₀ ⊆ S → S ⊆ E → (E \ S).card = k →
      ∀ col : Finset (Fin 13) → Fin 7,
      (∀ e ∈ S₀, col e = col₀ e) →
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) →
      (∀ e ∈ S, ∀ v ∈ e, col e ∉ baseForb v) →
      ∃ col' : Finset (Fin 13) → Fin 7,
        (∀ e ∈ S₀, col' e = col₀ e) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col' e₁ ≠ col' e₂) ∧
        (∀ e ∈ E, ∀ v ∈ e, col' e ∉ baseForb v) by
    exact h (E \ S₀).card S₀ (Finset.Subset.refl _) hS₀E rfl col₀ (fun _ _ => rfl) hProp₀ hBase₀
  intro k
  induction k with
  | zero =>
    intro S _ hSE hcard col hagree hprop hbase
    have hEq : S = E := by
      apply Finset.eq_of_subset_of_card_le hSE
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSE] at hcard
      omega
    subst hEq
    exact ⟨col, hagree, hprop, hbase⟩
  | succ m ih =>
    intro S hS₀S hSE hcard col hagree hprop hbase
    have hne : (E \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
    have heS : e ∉ S := (Finset.mem_sdiff.mp he).2
    obtain ⟨c, hc⟩ := hFree S col hS₀S hSE hprop hbase e he
    let S' := insert e S
    let col' := Function.update col e c
    have hS₀S' : S₀ ⊆ S' := hS₀S.trans (Finset.subset_insert e S)
    have hS'E : S' ⊆ E := Finset.insert_subset_iff.mpr ⟨heE, hSE⟩
    have hcard' : (E \ S').card = m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS'E, Finset.card_insert_of_notMem heS]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSE] at hcard
      have := Finset.card_le_card hS'E
      rw [Finset.card_insert_of_notMem heS] at this
      omega
    apply ih S' hS₀S' hS'E hcard' col'
    · intro f hf
      have hfe : f ≠ e := fun h => heS (hS₀S (h ▸ hf))
      simp only [col', Function.update_of_ne hfe]
      exact hagree f hf
    · intro e₁ he₁ e₂ he₂ hne' hInt
      rcases Finset.mem_insert.mp he₁ with h1 | h1 <;>
        rcases Finset.mem_insert.mp he₂ with h2 | h2
      · exact (hne' (h1.trans h2.symm)).elim
      · subst e₁
        have h2e : e₂ ≠ e := fun h => heS (h ▸ h2)
        simp only [col', Function.update_self, Function.update_of_ne h2e]
        obtain ⟨v, hv⟩ := hInt
        exact ((hc v (Finset.mem_inter.mp hv).1).2 e₂ h2 (Finset.mem_inter.mp hv).2).symm
      · subst e₂
        have h1e : e₁ ≠ e := fun h => heS (h ▸ h1)
        simp only [col', Function.update_self, Function.update_of_ne h1e]
        obtain ⟨v, hv⟩ := hInt
        exact (hc v (Finset.mem_inter.mp hv).2).2 e₁ h1 (Finset.mem_inter.mp hv).1
      · have h1e : e₁ ≠ e := fun h => heS (h ▸ h1)
        have h2e : e₂ ≠ e := fun h => heS (h ▸ h2)
        simp only [col', Function.update_of_ne h1e, Function.update_of_ne h2e]
        exact hprop e₁ h1 e₂ h2 hne' hInt
    · intro f hf v hv
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [col', Function.update_self]
        exact (hc v hv).1
      · have hfe : f ≠ e := fun h => heS (h ▸ hf')
        simp only [col', Function.update_of_ne hfe]
        exact hbase f hf' v hv

set_option maxHeartbeats 1600000 in
private theorem solve_fano_h2
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12)
    (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hu : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q) (hP7 : P.card = 7) (hQ5 : Q.card = 5)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBinj : Function.Injective B)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    (hBQ : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q))
    (hcost : 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ b ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, (b.card * (b.card - 1) / 2 - 1) ≤ 9)
    (h7col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → c3 A ≠ c3 B')
    (hnot2 : ¬ ∃ cex : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) → Fin 2,
      ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B') :
    ∃ c : L → Fin 13, ∀ A B' : L, A ≠ B' → (A.val ∩ B'.val).Nonempty → c A ≠ c B' := by
  let L3 : Finset (Finset (Fin 13)) := L.filter (fun b => 3 ≤ b.card)
  let imgB : Finset (Finset (Fin 13)) := Finset.univ.image B
  let extra : Finset (Finset (Fin 13)) := L3 \ imgB
  let W : Finset (Fin 13) := L3.biUnion id
  let Q' : Finset (Fin 13) := insert u Q
  have hL3subL : L3 ⊆ L := Finset.filter_subset _ _
  have hImgBsubL3 : imgB ⊆ L3 := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    exact hBL3 c
  have hExtraSubL3 : extra ⊆ L3 := Finset.sdiff_subset
  have hExtraSubL : extra ⊆ L := hExtraSubL3.trans hL3subL
  have hL3split : L3 = imgB ∪ extra := (Finset.union_sdiff_of_subset hImgBsubL3).symm
  have huP : u ∉ P := fun h => hu (hW ▸ Finset.mem_union_left Q h)
  have huQ : u ∉ Q := fun h => hu (hW ▸ Finset.mem_union_right P h)
  have hPQ' : Disjoint P Q' := Finset.disjoint_insert_right.mpr ⟨huP, hPQ⟩
  have hQ'card : Q'.card = 6 := by rw [Finset.card_insert_of_notMem huQ, hQ5]
  have hUnivEq : insert u (P ∪ Q) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem (hW ▸ hu), ← hW, hW12, Finset.card_univ, Fintype.card_fin]
  have hPart : ∀ v : Fin 13, v = u ∨ v ∈ P ∨ v ∈ Q := by
    intro v
    have hv : v ∈ insert u (P ∪ Q) := hUnivEq.symm ▸ Finset.mem_univ v
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Or.inl rfl
    · rcases Finset.mem_union.mp hv' with hvP | hvQ
      · exact Or.inr (Or.inl hvP)
      · exact Or.inr (Or.inr hvQ)
  have hL3subPQ : ∀ a ∈ L3, a ⊆ P ∪ Q := by
    intro a ha v hv
    rw [← hW]
    exact Finset.mem_biUnion.mpr ⟨a, ha, hv⟩
  have hL3noU : ∀ a ∈ L3, u ∉ a := fun a ha h => hu (hW ▸ hL3subPQ a ha h)
  have hPpair : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ c : Fin 7, x ∈ B c ∧ y ∈ B c := by
    intro x hx y hy hxy
    let i : Fin 7 := eP.symm ⟨x, hx⟩
    let j : Fin 7 := eP.symm ⟨y, hy⟩
    have hij : i ≠ j := fun h => by
      have := congrArg eP h
      simp only [i, j, Equiv.apply_symm_apply, Subtype.mk.injEq] at this
      exact hxy this
    obtain ⟨c, hic, hjc⟩ := fano_pair_cover i j hij
    refine ⟨c, ?_, ?_⟩
    · have hmem : x ∈ B c ∩ P := by
        rw [hBP c]
        have hx' : (eP i : Fin 13) = x := by simp [i]
        rw [← hx']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hic ⊢
        rcases hic with h | h | h <;> simp [h]
      exact (Finset.mem_inter.mp hmem).1
    · have hmem : y ∈ B c ∩ P := by
        rw [hBP c]
        have hy' : (eP j : Fin 13) = y := by simp [j]
        rw [← hy']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjc ⊢
        rcases hjc with h | h | h <;> simp [h]
      exact (Finset.mem_inter.mp hmem).1
  have hUniqueBlock : ∀ a ∈ L, ∀ b ∈ L, ∀ x y : Fin 13, x ≠ y →
      x ∈ a → y ∈ a → x ∈ b → y ∈ b → a = b := by
    intro a ha b hb x y hxy hxa hya hxb hyb
    by_contra hne
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_inter.mpr ⟨hxa, hxb⟩
      · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hya, hyb⟩
    have hle := (Finset.card_le_card hsub).trans (hlin a ha b hb hne)
    rw [Finset.card_pair hxy] at hle
    omega
  have hNoP2 : ∀ e ∈ L, e.card = 2 → ¬ e ⊆ P := by
    intro e heL he2 heP
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    obtain ⟨c, hxc, hyc⟩ := hPpair x (heP (Finset.mem_insert_self _ _))
      y (heP (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hxy
    have heq := hUniqueBlock {x, y} heL (B c) (hL3subL (hBL3 c)) x y hxy
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxc hyc
    have h3 : 3 ≤ (B c).card := (Finset.mem_filter.mp (hBL3 c)).2
    rw [← heq, Finset.card_pair hxy] at h3
    omega
  have hExtraP1 : ∀ b ∈ extra, (b ∩ P).card ≤ 1 := by
    intro b hb
    by_contra hgt
    have h2 : 2 ≤ (b ∩ P).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (b ∩ P).card)
    obtain ⟨c, hxc, hyc⟩ := hPpair x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy
    have heq := hUniqueBlock b (hExtraSubL hb) (B c) (hL3subL (hBL3 c)) x y hxy
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxc hyc
    exact (Finset.mem_sdiff.mp hb).2 (heq ▸ Finset.mem_image_of_mem B (Finset.mem_univ c))
  have hBlockDecomp : ∀ a ∈ L3, a.card = (a ∩ P).card + (a ∩ Q).card := by
    intro a ha
    have hEq : a = (a ∩ P) ∪ (a ∩ Q) := by
      rw [← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.mpr (hL3subPQ a ha)).symm
    have hDisj : Disjoint (a ∩ P) (a ∩ Q) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 =>
        Finset.disjoint_left.mp hPQ (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
    rw [← Finset.card_union_of_disjoint hDisj, ← hEq]
  have hExtraQ2 : ∀ b ∈ extra, 2 ≤ (b ∩ Q).card := by
    intro b hb
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (hExtraSubL3 hb)).2
    have h1 := hExtraP1 b hb
    have hd := hBlockDecomp b (hExtraSubL3 hb)
    omega
  -- Section 2: Budget & normalized 7-coloring
  have hExtraGe3 : 3 ≤ extra.card := by
    by_contra hlt
    have hle2 : extra.card ≤ 2 := by omega
    let eqv := extra.equivFin
    apply hnot2
    refine ⟨fun x => ⟨(eqv x).1, by omega⟩, ?_⟩
    intro A B' hne _
    intro heq
    have h1 : (eqv A).1 = (eqv B').1 := by simpa using congrArg Fin.val heq
    exact hne (eqv.injective (Fin.ext h1))
  have hCostTermGe2 : ∀ b ∈ extra, 2 ≤ b.card * (b.card - 1) / 2 - 1 := by
    intro b hb
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (hExtraSubL3 hb)).2
    have hle : b.card ≤ 5 := hle5 b (hExtraSubL hb)
    interval_cases h : b.card <;> decide
  have hCostSumGe : 2 * extra.card ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := by
    calc 2 * extra.card = ∑ _b ∈ extra, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := Finset.sum_le_sum hCostTermGe2
  have hBQle1 : (∑ c : Fin 7, (B c ∩ Q).card) ≤ 1 := by
    change 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) ≤ 9 at hcost
    omega
  have hExtraLe4 : extra.card ≤ 4 := by
    change 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) ≤ 9 at hcost
    omega
  have hExtraCardLe4 : ∀ b ∈ extra, b.card ≤ 4 := by
    intro b hb
    have hle := hle5 b (hExtraSubL hb)
    by_contra hgt
    have hb5 : b.card = 5 := by omega
    have hrest : 2 * (extra.erase b).card ≤
        ∑ a ∈ extra.erase b, (a.card * (a.card - 1) / 2 - 1) := by
      calc 2 * (extra.erase b).card = ∑ _a ∈ extra.erase b, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun a ha => hCostTermGe2 a (Finset.mem_of_mem_erase ha)
    have hsum := Finset.add_sum_erase extra (fun a => a.card * (a.card - 1) / 2 - 1) hb
    rw [Finset.card_erase_of_mem hb] at hrest
    rw [hb5] at hsum
    change 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ a ∈ extra, (a.card * (a.card - 1) / 2 - 1) ≤ 9 at hcost
    omega
  have hBQ1_extra3 : (∑ c : Fin 7, (B c ∩ Q).card) = 1 → extra.card = 3 := by
    intro h1
    change 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ a ∈ extra, (a.card * (a.card - 1) / 2 - 1) ≤ 9 at hcost
    omega
  have hExtraPureQLe2 : (extra.filter (fun b => b ∩ P = ∅)).card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ (extra.filter (fun b => b ∩ P = ∅)).card := by omega
    obtain ⟨b₁, hb₁, b₂, hb₂, h12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (extra.filter (fun b => b ∩ P = ∅)).card)
    have hRemPos : 0 < (((extra.filter (fun b => b ∩ P = ∅)).erase b₁).erase b₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hb₂⟩),
        Finset.card_erase_of_mem hb₁]
      omega
    obtain ⟨b₃, hb₃'⟩ := Finset.card_pos.mp hRemPos
    have h32 : b₃ ≠ b₂ := (Finset.mem_erase.mp hb₃').1
    have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃').2).1
    have hb₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃').2).2
    have hSubQ : ∀ b ∈ extra.filter (fun b => b ∩ P = ∅), b ⊆ Q ∧ 3 ≤ b.card := by
      intro b hb
      have hbEx := (Finset.mem_filter.mp hb).1
      have hbP := (Finset.mem_filter.mp hb).2
      refine ⟨fun v hv => ?_, (Finset.mem_filter.mp (hExtraSubL3 hbEx)).2⟩
      rcases Finset.mem_union.mp (hL3subPQ b (hExtraSubL3 hbEx) hv) with hvP | hvQ
      · exfalso
        have : v ∈ b ∩ P := Finset.mem_inter.mpr ⟨hv, hvP⟩
        rw [hbP] at this
        exact Finset.notMem_empty _ this
      · exact hvQ
    obtain ⟨hb1Q, hb13⟩ := hSubQ b₁ hb₁
    obtain ⟨hb2Q, hb23⟩ := hSubQ b₂ hb₂
    obtain ⟨hb3Q, hb33⟩ := hSubQ b₃ hb₃
    have h12i := hlin b₁ (hExtraSubL (Finset.mem_filter.mp hb₁).1)
      b₂ (hExtraSubL (Finset.mem_filter.mp hb₂).1) h12
    have h12u : (b₁ ∪ b₂).card ≤ 5 := (Finset.card_le_card (Finset.union_subset hb1Q hb2Q)).trans hQ5.le
    have h12ui := Finset.card_union_add_card_inter b₁ b₂
    have hUeq : b₁ ∪ b₂ = Q := Finset.eq_of_subset_of_card_le (Finset.union_subset hb1Q hb2Q) (by omega)
    have h3sub : b₃ ⊆ (b₃ ∩ b₁) ∪ (b₃ ∩ b₂) := by
      rw [← Finset.inter_union_distrib_left, hUeq]
      exact fun v hv => Finset.mem_inter.mpr ⟨hv, hb3Q hv⟩
    have h3le := (Finset.card_le_card h3sub).trans (Finset.card_union_le _ _)
    have h31i := hlin b₃ (hExtraSubL (Finset.mem_filter.mp hb₃).1)
      b₁ (hExtraSubL (Finset.mem_filter.mp hb₁).1) h31
    have h32i := hlin b₃ (hExtraSubL (Finset.mem_filter.mp hb₃).1)
      b₂ (hExtraSubL (Finset.mem_filter.mp hb₂).1) h32
    omega
  -- Normalize the 7-coloring c3 so col3 (B c) = c
  obtain ⟨c3_raw, hc3_raw⟩ := h7col
  have hBmeet : ∀ c₁ c₂ : Fin 7, (B c₁ ∩ B c₂).Nonempty := by
    intro c₁ c₂
    obtain ⟨i, hi⟩ := fano_lines_meet c₁ c₂
    have h1 : (eP i : Fin 13) ∈ B c₁ ∩ P := by
      rw [hBP c₁]
      have h' := (Finset.mem_inter.mp hi).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
      rcases h' with rfl | rfl | rfl <;> simp
    have h2 : (eP i : Fin 13) ∈ B c₂ ∩ P := by
      rw [hBP c₂]
      have h' := (Finset.mem_inter.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢
      rcases h' with rfl | rfl | rfl <;> simp
    exact ⟨(eP i : Fin 13), Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩⟩
  let fB : Fin 7 → Fin 7 := fun c => c3_raw ⟨B c, hBL3 c⟩
  have hfB_inj : Function.Injective fB := by
    intro c₁ c₂ heq
    by_contra hne
    exact hc3_raw ⟨B c₁, hBL3 c₁⟩ ⟨B c₂, hBL3 c₂⟩
      (fun h => hne (hBinj (congrArg Subtype.val h))) (hBmeet c₁ c₂) heq
  let permB : Fin 7 ≃ Fin 7 := Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
  let col3 : Finset (Fin 13) → Fin 7 := fun a =>
    if h : a ∈ L3 then permB.symm (c3_raw ⟨a, h⟩) else 0
  have hcol3_B : ∀ c : Fin 7, col3 (B c) = c := by
    intro c
    dsimp only [col3]
    rw [dif_pos (hBL3 c)]
    exact permB.symm_apply_apply c
  have hcol3_prop : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty → col3 a ≠ col3 b := by
    intro a ha b hb hne hInt
    simp only [col3, dif_pos ha, dif_pos hb]
    exact permB.symm.injective.ne (hc3_raw ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hne (congrArg Subtype.val h)) hInt)
  have hExtraColLe2 : ∀ c : Fin 7, (extra.filter (fun b => col3 b = c)).card ≤ 2 := by
    intro c
    by_contra hgt
    have h3 : 3 ≤ (extra.filter (fun b => col3 b = c)).card := by omega
    have hRemLe1 : (extra \ extra.filter (fun b => col3 b = c)).card ≤ 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      omega
    apply hnot2
    refine ⟨fun a => if col3 a.1 = c then 0 else 1, ?_⟩
    intro A B' hne hInt
    by_cases hA : col3 A.1 = c <;> by_cases hB : col3 B'.1 = c
    · exfalso
      exact hcol3_prop A.1 (hExtraSubL3 A.2) B'.1 (hExtraSubL3 B'.2)
        (fun h => hne (Subtype.ext h)) hInt (hA.trans hB.symm)
    · simp [hA, hB]
    · simp [hA, hB]
    · exfalso
      have hAmem : A.1 ∈ extra \ extra.filter (fun b => col3 b = c) :=
        Finset.mem_sdiff.mpr ⟨A.2, fun h => hA (Finset.mem_filter.mp h).2⟩
      have hBmem : B'.1 ∈ extra \ extra.filter (fun b => col3 b = c) :=
        Finset.mem_sdiff.mpr ⟨B'.2, fun h => hB (Finset.mem_filter.mp h).2⟩
      have h2 : ({A.1, B'.1} : Finset _).card ≤ (extra \ extra.filter (fun b => col3 b = c)).card :=
        Finset.card_le_card (fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hAmem
          · rw [Finset.mem_singleton.mp hz]; exact hBmem)
      rw [Finset.card_pair (fun h => hne (Subtype.ext h))] at h2
      omega
  let usedL3 (v : Fin 13) : Finset (Fin 7) := (L3.filter (fun a => v ∈ a)).image col3
  have hUsedL3Card : ∀ v : Fin 13, (usedL3 v).card = (L3.filter (fun a => v ∈ a)).card := by
    intro v
    apply Finset.card_image_of_injOn
    intro a ha b hb heq
    by_contra hne
    have ha' := Finset.mem_filter.mp (show a ∈ L3.filter (fun a => v ∈ a) from ha)
    have hb' := Finset.mem_filter.mp (show b ∈ L3.filter (fun a => v ∈ a) from hb)
    exact hcol3_prop a ha'.1 b hb'.1 hne ⟨v, Finset.mem_inter.mpr ⟨ha'.2, hb'.2⟩⟩ heq
  -- Section 3: Step 1 - Greedy edge-coloring of E2Q in Fin 7
  let E2Q : Finset (Finset (Fin 13)) := L.filter (fun e => e.card = 2 ∧ e ⊆ Q)
  have hE2Q_subL : E2Q ⊆ L := Finset.filter_subset _ _
  have hE2Q_card2 : ∀ e ∈ E2Q, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2.1
  have hE2Q_subQ : ∀ e ∈ E2Q, e ⊆ Q := fun e he => (Finset.mem_filter.mp he).2.2
  have hB_Q_card_le1 : ∀ c : Fin 7, (B c ∩ Q).card ≤ 1 := fun c =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans hBQle1
  have hQdeg_id : ∀ q ∈ Q,
      (E2Q.filter (fun e => q ∈ e)).card +
        ∑ b ∈ extra.filter (fun b => q ∈ b), ((b ∩ Q).card - 1) = 4 := by
    intro q hqQ
    have hE2_eq : (E2Q.filter (fun e => q ∈ e)).card =
        ((E2Q.filter (fun e => q ∈ e)).biUnion (fun e => e.erase q)).card := by
      rw [Finset.card_biUnion]
      · calc (E2Q.filter (fun e => q ∈ e)).card = ∑ _e ∈ E2Q.filter (fun e => q ∈ e), 1 := by simp
          _ = ∑ e ∈ E2Q.filter (fun e => q ∈ e), (e.erase q).card := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
              hE2Q_card2 e (Finset.mem_filter.mp he).1]
      · intro e₁ he₁ e₂ he₂ hne
        apply Finset.disjoint_left.mpr
        intro v hv1 hv2
        have hq1 := (Finset.mem_filter.mp he₁).2
        have hq2 := (Finset.mem_filter.mp he₂).2
        exact hne (hUniqueBlock e₁ (hE2Q_subL (Finset.mem_filter.mp he₁).1)
          e₂ (hE2Q_subL (Finset.mem_filter.mp he₂).1) v q
          (Finset.mem_erase.mp hv1).1 (Finset.mem_erase.mp hv1).2 hq1
          (Finset.mem_erase.mp hv2).2 hq2)
    have hEx_eq : ∑ b ∈ extra.filter (fun b => q ∈ b), ((b ∩ Q).card - 1) =
        ((extra.filter (fun b => q ∈ b)).biUnion (fun b => (b ∩ Q).erase q)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb).2, hqQ⟩)]
      · intro b₁ hb₁ b₂ hb₂ hne
        apply Finset.disjoint_left.mpr
        intro v hv1 hv2
        exact hne (hUniqueBlock b₁ (hExtraSubL (Finset.mem_filter.mp hb₁).1)
          b₂ (hExtraSubL (Finset.mem_filter.mp hb₂).1) v q
          (Finset.mem_erase.mp hv1).1 (Finset.mem_inter.mp (Finset.mem_erase.mp hv1).2).1
          (Finset.mem_filter.mp hb₁).2
          (Finset.mem_inter.mp (Finset.mem_erase.mp hv2).2).1 (Finset.mem_filter.mp hb₂).2)
    have hDisjU : Disjoint
        ((E2Q.filter (fun e => q ∈ e)).biUnion (fun e => e.erase q))
        ((extra.filter (fun b => q ∈ b)).biUnion (fun b => (b ∩ Q).erase q)) := by
      apply Finset.disjoint_left.mpr
      intro v hv1 hv2
      obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv1
      obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
      have heq := hUniqueBlock e (hE2Q_subL (Finset.mem_filter.mp he).1)
        b (hExtraSubL (Finset.mem_filter.mp hb).1) v q
        (Finset.mem_erase.mp hve).1 (Finset.mem_erase.mp hve).2 (Finset.mem_filter.mp he).2
        (Finset.mem_inter.mp (Finset.mem_erase.mp hvb).2).1 (Finset.mem_filter.mp hb).2
      have h2 := hE2Q_card2 e (Finset.mem_filter.mp he).1
      have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (hExtraSubL3 (Finset.mem_filter.mp hb).1)).2
      rw [heq] at h2; omega
    have hUnionEq :
        ((E2Q.filter (fun e => q ∈ e)).biUnion (fun e => e.erase q)) ∪
        ((extra.filter (fun b => q ∈ b)).biUnion (fun b => (b ∩ Q).erase q)) = Q.erase q := by
      apply Finset.Subset.antisymm
      · intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv1
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hve).1,
            hE2Q_subQ e (Finset.mem_filter.mp he).1 (Finset.mem_erase.mp hve).2⟩
        · obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hvb).1,
            (Finset.mem_inter.mp (Finset.mem_erase.mp hvb).2).2⟩
      · intro v hv
        have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
        have hvQ : v ∈ Q := (Finset.mem_erase.mp hv).2
        obtain ⟨a, haL, hva, hqa⟩ := hcov v q hvq
        by_cases ha3 : 3 ≤ a.card
        · have haL3 : a ∈ L3 := Finset.mem_filter.mpr ⟨haL, ha3⟩
          have haNotB : a ∉ imgB := by
            intro hmem
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hmem
            have h2 : ({v, q} : Finset (Fin 13)).card ≤ (B c ∩ Q).card :=
              Finset.card_le_card (fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hz
                · exact Finset.mem_inter.mpr ⟨hva, hvQ⟩
                · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_inter.mpr ⟨hqa, hqQ⟩)
            rw [Finset.card_pair hvq] at h2
            have := hB_Q_card_le1 c
            omega
          have haEx : a ∈ extra := Finset.mem_sdiff.mpr ⟨haL3, haNotB⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_filter.mpr ⟨haEx, hqa⟩,
              Finset.mem_erase.mpr ⟨hvq, Finset.mem_inter.mpr ⟨hva, hvQ⟩⟩⟩)
        · have ha2 : a.card = 2 := by have := hsize a haL; omega
          have haEq : a = {v, q} := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              by_contra hz'
              have hsub : ({v, q} : Finset (Fin 13)) ⊆ a := fun w hw => by
                rcases Finset.mem_insert.mp hw with rfl | hw
                · exact hva
                · rw [Finset.mem_singleton.mp hw]; exact hqa
              have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz, hsub⟩)
              rw [Finset.card_insert_of_notMem hz', Finset.card_pair hvq, ha2] at hle
              omega
            · rw [Finset.card_pair hvq, ha2]
          have haQ : a ⊆ Q := by
            rw [haEq]
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hvQ
            · rw [Finset.mem_singleton.mp hz]; exact hqQ
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haL, ha2, haQ⟩, hqa⟩,
              Finset.mem_erase.mpr ⟨hvq, hva⟩⟩)
    rw [hE2_eq, hEx_eq, ← Finset.card_union_of_disjoint hDisjU, hUnionEq,
      Finset.card_erase_of_mem hqQ, hQ5]
  have hQdeg_le4 : ∀ q ∈ Q,
      (E2Q.filter (fun e => q ∈ e)).card + (extra.filter (fun b => q ∈ b)).card ≤ 4 := by
    intro q hqQ
    have hid := hQdeg_id q hqQ
    have hge : (extra.filter (fun b => q ∈ b)).card ≤
        ∑ b ∈ extra.filter (fun b => q ∈ b), ((b ∩ Q).card - 1) := by
      calc (extra.filter (fun b => q ∈ b)).card = ∑ _b ∈ extra.filter (fun b => q ∈ b), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun b hb => by
          have := hExtraQ2 b (Finset.mem_filter.mp hb).1; omega
    omega
  have hQ_L3_eq : ∀ q ∈ Q, (∀ c : Fin 7, q ∉ B c) →
      L3.filter (fun a => q ∈ a) = extra.filter (fun b => q ∈ b) := by
    intro q _ hnoB
    ext a
    simp only [Finset.mem_filter, extra, Finset.mem_sdiff, imgB, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨haL3, hqa⟩
      exact ⟨⟨haL3, by rintro ⟨c, rfl⟩; exact hnoB c hqa⟩, hqa⟩
    · rintro ⟨⟨haL3, _⟩, hqa⟩
      exact ⟨haL3, hqa⟩
  have hGreedyNonStar : ∀ (S : Finset (Finset (Fin 13))) (col : Finset (Fin 13) → Fin 7),
      S ⊆ E2Q →
      ∀ e ∈ E2Q \ S,
      (∀ v ∈ e, ∀ c : Fin 7, v ∉ B c) →
      ∃ c : Fin 7, ∀ v ∈ e, c ∉ usedL3 v ∧ ∀ f ∈ S, v ∈ f → col f ≠ c := by
    intro S col hSE e he hnoB
    have heE : e ∈ E2Q := (Finset.mem_sdiff.mp he).1
    have heS : e ∉ S := (Finset.mem_sdiff.mp he).2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hE2Q_card2 e heE)
    have hxQ : x ∈ Q := hE2Q_subQ _ heE (Finset.mem_insert_self _ _)
    have hyQ : y ∈ Q := hE2Q_subQ _ heE (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let fx := usedL3 x ∪ (S.filter (fun f => x ∈ f)).image col
    let fy := usedL3 y ∪ (S.filter (fun f => y ∈ f)).image col
    have hle_pt : ∀ z ∈ ({x, y} : Finset (Fin 13)),
        (usedL3 z ∪ (S.filter (fun f => z ∈ f)).image col).card ≤ 3 := by
      intro z hz
      have hzQ : z ∈ Q := hE2Q_subQ _ heE hz
      have hSub : S.filter (fun f => z ∈ f) ⊆ (E2Q.filter (fun f => z ∈ f)).erase {x, y} := by
        intro f hf
        have hf' := Finset.mem_filter.mp hf
        exact Finset.mem_erase.mpr ⟨fun h => heS (h ▸ hf'.1), Finset.mem_filter.mpr ⟨hSE hf'.1, hf'.2⟩⟩
      have h1 : ((S.filter (fun f => z ∈ f)).image col).card ≤ (E2Q.filter (fun f => z ∈ f)).card - 1 := by
        have ha := (Finset.card_image_le (s := S.filter (fun f => z ∈ f)) (f := col)).trans (Finset.card_le_card hSub)
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨heE, hz⟩)] at ha
        exact ha
      have h2 : (usedL3 z).card = (extra.filter (fun b => z ∈ b)).card := by
        rw [hUsedL3Card z, hQ_L3_eq z hzQ (hnoB z hz)]
      have h3 := hQdeg_le4 z hzQ
      have hpos : 1 ≤ (E2Q.filter (fun f => z ∈ f)).card :=
        Finset.card_pos.mpr ⟨{x, y}, Finset.mem_filter.mpr ⟨heE, hz⟩⟩
      have hu := Finset.card_union_le (usedL3 z) ((S.filter (fun f => z ∈ f)).image col)
      omega
    have hTot : (fx ∪ fy).card < 7 := by
      have hu := Finset.card_union_le fx fy
      have hfx : fx.card ≤ 3 := hle_pt x (Finset.mem_insert_self _ _)
      have hfy : fy.card ≤ 3 := hle_pt y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      omega
    have hAvail : (Finset.univ \ (fx ∪ fy)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, hc⟩ := hAvail
    have hcNot : c ∉ fx ∪ fy := (Finset.mem_sdiff.mp hc).2
    refine ⟨c, ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · refine ⟨fun h => hcNot (Finset.mem_union_left _ (Finset.mem_union_left _ h)), ?_⟩
      intro f hf hvf hfc
      exact hcNot (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hvf⟩, hfc⟩)))
    · rw [Finset.mem_singleton.mp hv']
      refine ⟨fun h => hcNot (Finset.mem_union_right _ (Finset.mem_union_left _ h)), ?_⟩
      intro f hf hvf hfc
      exact hcNot (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hvf⟩, hfc⟩)))
  have hStep1 : ∃ colQ : Finset (Fin 13) → Fin 7,
      (∀ e₁ ∈ E2Q, ∀ e₂ ∈ E2Q, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → colQ e₁ ≠ colQ e₂) ∧
      (∀ e ∈ E2Q, ∀ v ∈ e, colQ e ∉ usedL3 v) := by
    by_cases hBQ0 : (∑ c : Fin 7, (B c ∩ Q).card) = 0
    · have hAllNoB : ∀ q ∈ Q, ∀ c : Fin 7, q ∉ B c := by
        intro q hqQ c hqB
        have hpos : 0 < (B c ∩ Q).card := Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hqB, hqQ⟩⟩
        have hle := Finset.single_le_sum (f := fun c => (B c ∩ Q).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        omega
      obtain ⟨colQ, _, hp, hb⟩ := greedy_color_subset hE2Q_card2 usedL3 ∅ (Finset.empty_subset _)
        (fun _ => 0) (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ _ _ _ _ _ _ _ _ => trivial)
        (fun S col _ hSE _ _ e he => hGreedyNonStar S col hSE e he
          (fun v hv => hAllNoB v (hE2Q_subQ e (Finset.mem_sdiff.mp he).1 hv)))
      exact ⟨colQ, hp, hb⟩
    · have hBQ1 : (∑ c : Fin 7, (B c ∩ Q).card) = 1 := by omega
      have hEx3 : extra.card = 3 := hBQ1_extra3 hBQ1
      have hExC : ∃ c : Fin 7, (B c ∩ Q).card = 1 := by
        by_contra hNone
        have hAll0 : ∀ c : Fin 7, (B c ∩ Q).card = 0 := fun c => by
          have := hB_Q_card_le1 c
          have hne : (B c ∩ Q).card ≠ 1 := fun h => hNone ⟨c, h⟩
          omega
        have hsum0 : (∑ c : Fin 7, (B c ∩ Q).card) = 0 :=
          Finset.sum_eq_zero fun c _ => hAll0 c
        omega
      obtain ⟨c_star, hc_star⟩ := hExC
      obtain ⟨q_star, hq_star_eq⟩ := Finset.card_eq_one.mp hc_star
      have hq_star_mem : q_star ∈ B c_star ∩ Q := hq_star_eq ▸ Finset.mem_singleton_self q_star
      have hq_star_Q : q_star ∈ Q := (Finset.mem_inter.mp hq_star_mem).2
      have hOtherB0 : ∀ c : Fin 7, c ≠ c_star → B c ∩ Q = ∅ := by
        intro c hne
        have hsum := Finset.add_sum_erase Finset.univ (fun k => (B k ∩ Q).card) (Finset.mem_univ c_star)
        have hle := Finset.single_le_sum (f := fun k => (B k ∩ Q).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)
        exact Finset.card_eq_zero.mp (by omega)
      have hOtherNoB : ∀ q ∈ Q, q ≠ q_star → ∀ c : Fin 7, q ∉ B c := by
        intro q hqQ hne c hqB
        by_cases hcc : c = c_star
        · subst c
          have hmem : q ∈ B c_star ∩ Q := Finset.mem_inter.mpr ⟨hqB, hqQ⟩
          rw [hq_star_eq, Finset.mem_singleton] at hmem
          exact hne hmem
        · have hmem : q ∈ B c ∩ Q := Finset.mem_inter.mpr ⟨hqB, hqQ⟩
          rw [hOtherB0 c hcc] at hmem
          exact Finset.notMem_empty _ hmem
      have hStarL3Card : (L3.filter (fun a => q_star ∈ a)).card =
          1 + (extra.filter (fun b => q_star ∈ b)).card := by
        have heq : L3.filter (fun a => q_star ∈ a) =
            insert (B c_star) (extra.filter (fun b => q_star ∈ b)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert, extra, Finset.mem_sdiff,
            imgB, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨haL3, hqa⟩
            by_cases hB : ∃ c, B c = a
            · obtain ⟨c, rfl⟩ := hB
              by_cases hcc : c = c_star
              · exact Or.inl (hcc ▸ rfl)
              · exfalso
                have : q_star ∈ B c ∩ Q := Finset.mem_inter.mpr ⟨hqa, hq_star_Q⟩
                rw [hOtherB0 c hcc] at this
                exact Finset.notMem_empty _ this
            · exact Or.inr ⟨⟨haL3, hB⟩, hqa⟩
          · rintro (rfl | ⟨⟨haL3, _⟩, hqa⟩)
            · exact ⟨hBL3 c_star, (Finset.mem_inter.mp hq_star_mem).1⟩
            · exact ⟨haL3, hqa⟩
        have hnot : B c_star ∉ extra.filter (fun b => q_star ∈ b) := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
            (Finset.mem_image_of_mem B (Finset.mem_univ c_star))
        rw [heq, Finset.card_insert_of_notMem hnot]
        omega
      let Estar := E2Q.filter (fun e => q_star ∈ e)
      have hEstarSub : Estar ⊆ E2Q := Finset.filter_subset _ _
      have hEstarCard : Estar.card ≤ 4 := by
        have h := hQdeg_le4 q_star hq_star_Q
        change Estar.card + (extra.filter (fun b => q_star ∈ b)).card ≤ 4 at h
        omega
      have hColorStar : ∃ colS : Finset (Fin 13) → Fin 7,
          (∀ e₁ ∈ Estar, ∀ e₂ ∈ Estar, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → colS e₁ ≠ colS e₂) ∧
          (∀ e ∈ Estar, ∀ v ∈ e, colS e ∉ usedL3 v) := by
        have hOtherPt : ∀ e ∈ Estar, ∃ q ∈ Q.erase q_star, e = {q_star, q} := by
          intro e he
          have heE := (Finset.mem_filter.mp he).1
          have hqe := (Finset.mem_filter.mp he).2
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hE2Q_card2 e heE)
          rcases Finset.mem_insert.mp hqe with hxq | hye
          · subst x
            exact ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hE2Q_subQ _ heE
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, rfl⟩
          · have hyq := Finset.mem_singleton.mp hye
            subst y
            exact ⟨x, Finset.mem_erase.mpr ⟨hxy, hE2Q_subQ _ heE (Finset.mem_insert_self _ _)⟩,
              Finset.pair_comm _ _⟩
        have hExDisj : ∀ q ∈ Q.erase q_star, ({q_star, q} : Finset (Fin 13)) ∈ Estar →
            (extra.filter (fun b => q_star ∈ b)).card + (extra.filter (fun b => q ∈ b)).card ≤ 3 := by
          intro q hq hmem
          have hDisj : Disjoint (extra.filter (fun b => q_star ∈ b)) (extra.filter (fun b => q ∈ b)) := by
            apply Finset.disjoint_left.mpr
            intro b hb1 hb2
            have heq := hUniqueBlock {q_star, q} (hE2Q_subL (Finset.mem_filter.mp hmem).1)
              b (hExtraSubL (Finset.mem_filter.mp hb1).1) q_star q (Finset.mem_erase.mp hq).1.symm
              (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2
            have h2 := hE2Q_card2 _ (Finset.mem_filter.mp hmem).1
            have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (hExtraSubL3 (Finset.mem_filter.mp hb1).1)).2
            rw [heq] at h2; omega
          have hU := Finset.card_union_of_disjoint hDisj
          have hle : (extra.filter (fun b => q_star ∈ b) ∪ extra.filter (fun b => q ∈ b)).card ≤ extra.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          omega
        by_cases hE4 : Estar.card ≤ 3
        · obtain ⟨colS, _, hp, hb⟩ := greedy_color_subset (fun e he => hE2Q_card2 e (hEstarSub he))
            usedL3 ∅ (Finset.empty_subset _) (fun _ => 0)
            (fun _ h => (Finset.notMem_empty _ h).elim)
            (fun _ h => (Finset.notMem_empty _ h).elim)
            (fun _ _ _ _ _ _ _ _ _ => trivial)
            (fun S col _ hSE _ _ e he => by
              have heSt : e ∈ Estar := (Finset.mem_sdiff.mp he).1
              have heS : e ∉ S := (Finset.mem_sdiff.mp he).2
              obtain ⟨q, hq, rfl⟩ := hOtherPt e heSt
              have hqQ := (Finset.mem_erase.mp hq).2
              have hqne := (Finset.mem_erase.mp hq).1
              let forb := usedL3 q_star ∪ usedL3 q ∪ S.image col
              have hSlt : S.card ≤ 2 := by
                have hsub : S ⊆ Estar.erase {q_star, q} := fun f hf =>
                  Finset.mem_erase.mpr ⟨fun h => heS (h ▸ hf), hSE hf⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem heSt] at this
                omega
              have hTot : forb.card < 7 := by
                have h1 : forb.card ≤ (usedL3 q_star).card + (usedL3 q).card + S.card :=
                  (Finset.card_union_le (usedL3 q_star ∪ usedL3 q) (S.image col)).trans
                    (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
                rw [hUsedL3Card q_star, hStarL3Card, hUsedL3Card q,
                  hQ_L3_eq q hqQ (hOtherNoB q hqQ hqne)] at h1
                have h2 := hExDisj q hq heSt
                omega
              have hAvail : (Finset.univ \ forb).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin]
                omega
              obtain ⟨c, hc⟩ := hAvail
              have hcNot : c ∉ forb := (Finset.mem_sdiff.mp hc).2
              refine ⟨c, ?_⟩
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact ⟨fun h => hcNot (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
                  fun f hf _ hfc => hcNot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, hf, hfc⟩))⟩
              · rw [Finset.mem_singleton.mp hv']
                exact ⟨fun h => hcNot (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
                  fun f hf _ hfc => hcNot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, hf, hfc⟩))⟩)
          exact ⟨colS, hp, hb⟩
        · have hEeq4 : Estar.card = 4 := by omega
          have hExStar0 : (extra.filter (fun b => q_star ∈ b)).card = 0 := by
            have := hQdeg_le4 q_star hq_star_Q
            change Estar.card + (extra.filter (fun b => q_star ∈ b)).card ≤ 4 at this
            omega
          have hQerNe : (Q.erase q_star).Nonempty := by
            apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem hq_star_Q, hQ5]; omega
          obtain ⟨q_max, hq_max, hMaxDeg⟩ := Finset.exists_max_image (Q.erase q_star)
            (fun q => (extra.filter (fun b => q ∈ b)).card) hQerNe
          have hEveryStar : ∀ q ∈ Q.erase q_star, ({q_star, q} : Finset (Fin 13)) ∈ Estar := by
            intro q hq
            have hEsub : Estar.biUnion (fun e => e.erase q_star) ⊆ Q.erase q_star := by
              intro v hv
              obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hve).1,
                hE2Q_subQ e (hEstarSub he) (Finset.mem_erase.mp hve).2⟩
            have hEcard : (Estar.biUnion (fun e => e.erase q_star)).card = 4 := by
              rw [Finset.card_biUnion]
              · calc ∑ e ∈ Estar, (e.erase q_star).card = ∑ _e ∈ Estar, 1 := by
                      refine Finset.sum_congr rfl fun e he => ?_
                      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
                        hE2Q_card2 e (hEstarSub he)]
                  _ = 4 := by simp [hEeq4]
              · intro e₁ he₁ e₂ he₂ hne
                apply Finset.disjoint_left.mpr
                intro v hv1 hv2
                exact hne (hUniqueBlock e₁ (hE2Q_subL (hEstarSub he₁))
                  e₂ (hE2Q_subL (hEstarSub he₂)) v q_star
                  (Finset.mem_erase.mp hv1).1 (Finset.mem_erase.mp hv1).2 (Finset.mem_filter.mp he₁).2
                  (Finset.mem_erase.mp hv2).2 (Finset.mem_filter.mp he₂).2)
            have hEqQ : Estar.biUnion (fun e => e.erase q_star) = Q.erase q_star :=
              Finset.eq_of_subset_of_card_le hEsub (by rw [Finset.card_erase_of_mem hq_star_Q, hQ5, hEcard])
            rw [← hEqQ] at hq
            obtain ⟨e, he, hqe⟩ := Finset.mem_biUnion.mp hq
            obtain ⟨q', _, heq⟩ := hOtherPt e he
            have hqq' : q = q' := by
              rw [heq] at hqe
              have hne := (Finset.mem_erase.mp hqe).1
              rcases Finset.mem_insert.mp (Finset.mem_erase.mp hqe).2 with h1 | h1
              · exact (hne h1).elim
              · exact Finset.mem_singleton.mp h1
            rw [hqq', ← heq]
            exact he
          let e_max : Finset (Fin 13) := {q_star, q_max}
          have he_max : e_max ∈ Estar := hEveryStar q_max hq_max
          have hAvail0 : (Finset.univ \ (usedL3 q_star ∪ usedL3 q_max)).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
            have h1 := Finset.card_union_le (usedL3 q_star) (usedL3 q_max)
            rw [hUsedL3Card q_star, hStarL3Card, hExStar0, hUsedL3Card q_max,
              hQ_L3_eq q_max (Finset.mem_erase.mp hq_max).2
                (hOtherNoB q_max (Finset.mem_erase.mp hq_max).2 (Finset.mem_erase.mp hq_max).1)] at h1
            have h2 : (extra.filter (fun b => q_max ∈ b)).card ≤ 3 :=
              (Finset.card_filter_le _ _).trans hEx3.le
            omega
          obtain ⟨c0, hc0⟩ := hAvail0
          have hc0Not : c0 ∉ usedL3 q_star ∪ usedL3 q_max := (Finset.mem_sdiff.mp hc0).2
          have hOtherExLe2 : ∀ q ∈ Q.erase q_star, q ≠ q_max →
              (extra.filter (fun b => q ∈ b)).card ≤ 2 := by
            intro q hq hne
            by_contra hgt
            have h3 : (extra.filter (fun b => q ∈ b)).card = 3 := by
              have := (Finset.card_filter_le extra (fun b => q ∈ b)).trans hEx3.le
              omega
            have h3max : (extra.filter (fun b => q_max ∈ b)).card = 3 := by
              have h1 := hMaxDeg q hq
              have h2 := (Finset.card_filter_le extra (fun b => q_max ∈ b)).trans hEx3.le
              omega
            have hAllq : extra.filter (fun b => q ∈ b) = extra :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
            have hAllm : extra.filter (fun b => q_max ∈ b) = extra :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
            obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < extra.card)
            have hq1 := (Finset.mem_filter.mp (hAllq.symm ▸ hb₁)).2
            have hq2 := (Finset.mem_filter.mp (hAllq.symm ▸ hb₂)).2
            have hm1 := (Finset.mem_filter.mp (hAllm.symm ▸ hb₁)).2
            have hm2 := (Finset.mem_filter.mp (hAllm.symm ▸ hb₂)).2
            exact hb12 (hUniqueBlock b₁ (hExtraSubL hb₁) b₂ (hExtraSubL hb₂) q q_max hne hq1 hm1 hq2 hm2)
          obtain ⟨colS, _, hp, hb⟩ := greedy_color_subset (fun e he => hE2Q_card2 e (hEstarSub he))
            usedL3 {e_max} (Finset.singleton_subset_iff.mpr he_max) (fun _ => c0)
            (fun e₁ h1 e₂ h2 hne => (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim)
            (fun e he v hv => by
              rw [Finset.mem_singleton.mp he] at hv
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact fun h => hc0Not (Finset.mem_union_left _ h)
              · rw [Finset.mem_singleton.mp hv']; exact fun h => hc0Not (Finset.mem_union_right _ h))
            (fun _ _ _ _ _ _ _ _ _ => trivial)
            (fun S col hS₀ hSE _ _ e he => by
              have heSt : e ∈ Estar := (Finset.mem_sdiff.mp he).1
              have heS : e ∉ S := (Finset.mem_sdiff.mp he).2
              have heNeMax : e ≠ e_max := fun h => heS (hS₀ (h ▸ Finset.mem_singleton_self _))
              obtain ⟨q, hq, rfl⟩ := hOtherPt e heSt
              have hqQ := (Finset.mem_erase.mp hq).2
              have hqne := (Finset.mem_erase.mp hq).1
              have hqNeMax : q ≠ q_max := fun h => heNeMax (by simp [e_max, h])
              let forb := usedL3 q_star ∪ usedL3 q ∪ S.image col
              have hSle3 : S.card ≤ 3 := by
                have hsub : S ⊆ Estar.erase {q_star, q} := fun f hf =>
                  Finset.mem_erase.mpr ⟨fun h => heS (h ▸ hf), hSE hf⟩
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem heSt, hEeq4] at this
                exact this
              have hTot : forb.card < 7 := by
                have h1 : forb.card ≤ (usedL3 q_star).card + (usedL3 q).card + S.card :=
                  (Finset.card_union_le (usedL3 q_star ∪ usedL3 q) (S.image col)).trans
                    (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
                rw [hUsedL3Card q_star, hStarL3Card, hExStar0, hUsedL3Card q,
                  hQ_L3_eq q hqQ (hOtherNoB q hqQ hqne)] at h1
                have h2 := hOtherExLe2 q hq hqNeMax
                omega
              have hAvail : (Finset.univ \ forb).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin]
                omega
              obtain ⟨c, hc⟩ := hAvail
              have hcNot : c ∉ forb := (Finset.mem_sdiff.mp hc).2
              refine ⟨c, ?_⟩
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact ⟨fun h => hcNot (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
                  fun f hf _ hfc => hcNot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, hf, hfc⟩))⟩
              · rw [Finset.mem_singleton.mp hv']
                exact ⟨fun h => hcNot (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
                  fun f hf _ hfc => hcNot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, hf, hfc⟩))⟩)
          exact ⟨colS, hp, hb⟩
      obtain ⟨colS, hSp, hSb⟩ := hColorStar
      obtain ⟨colQ, _, hp, hb⟩ := greedy_color_subset hE2Q_card2 usedL3 Estar hEstarSub colS
        hSp hSb (fun _ _ _ _ _ _ _ _ _ => trivial)
        (fun S col hS₀ hSE _ _ e he => by
          have heNotStar : q_star ∉ e := fun h =>
            (Finset.mem_sdiff.mp he).2 (hS₀ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, h⟩))
          exact hGreedyNonStar S col hSE e he (fun v hv =>
            hOtherNoB v (hE2Q_subQ e (Finset.mem_sdiff.mp he).1 hv) (fun h => heNotStar (h ▸ hv))))
      exact ⟨colQ, hp, hb⟩
  obtain ⟨colQ, hcolQ_prop, hcolQ_base⟩ := hStep1
  -- Section 4: Step 2 - Hall's marriage theorem for {u, q} (q ∈ Q) in Fin 7
  let usedAfterQ (q : Fin 13) : Finset (Fin 7) :=
    usedL3 q ∪ (E2Q.filter (fun e => q ∈ e)).image colQ
  let freeAfterQ (q : Fin 13) : Finset (Fin 7) := Finset.univ \ usedAfterQ q
  let LQ : Finset (Finset (Fin 13)) := L3 ∪ E2Q
  have hL3E2Q_disj : Disjoint L3 E2Q := by
    apply Finset.disjoint_left.mpr
    intro a ha3 ha2
    have h3 : 3 ≤ a.card := (Finset.mem_filter.mp ha3).2
    have h2 : a.card = 2 := hE2Q_card2 a ha2
    omega
  let colLQ : Finset (Fin 13) → Fin 7 := fun a => if a ∈ L3 then col3 a else colQ a
  have hcolLQ_prop : ∀ a ∈ LQ, ∀ b ∈ LQ, a ≠ b → (a ∩ b).Nonempty → colLQ a ≠ colLQ b := by
    intro a ha b hb hne hInt
    rcases Finset.mem_union.mp ha with ha3 | ha2 <;> rcases Finset.mem_union.mp hb with hb3 | hb2
    · simp only [colLQ, ha3, hb3, ite_true]; exact hcol3_prop a ha3 b hb3 hne hInt
    · have hb3 : b ∉ L3 := fun h => Finset.disjoint_left.mp hL3E2Q_disj h hb2
      simp only [colLQ, ha3, hb3, ite_true, ite_false]
      obtain ⟨v, hv⟩ := hInt
      intro heq
      exact hcolQ_base b hb2 v (Finset.mem_inter.mp hv).2
        (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha3, (Finset.mem_inter.mp hv).1⟩, heq⟩)
    · have ha3 : a ∉ L3 := fun h => Finset.disjoint_left.mp hL3E2Q_disj h ha2
      simp only [colLQ, ha3, hb3, ite_true, ite_false]
      obtain ⟨v, hv⟩ := hInt
      intro heq
      exact hcolQ_base a ha2 v (Finset.mem_inter.mp hv).1
        (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb3, (Finset.mem_inter.mp hv).2⟩, heq.symm⟩)
    · have ha3 : a ∉ L3 := fun h => Finset.disjoint_left.mp hL3E2Q_disj h ha2
      have hb3 : b ∉ L3 := fun h => Finset.disjoint_left.mp hL3E2Q_disj h hb2
      simp only [colLQ, ha3, hb3, ite_false]
      exact hcolQ_prop a ha2 b hb2 hne hInt
  have hUsedLQ_iff : ∀ q : Fin 13, ∀ c : Fin 7,
      c ∈ usedAfterQ q ↔ ∃ a ∈ LQ, q ∈ a ∧ colLQ a = c := by
    intro q c
    constructor
    · intro hc
      rcases Finset.mem_union.mp hc with h3 | h2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h3
        have ha' := Finset.mem_filter.mp ha
        exact ⟨a, Finset.mem_union_left _ ha'.1, ha'.2, by simp [colLQ, ha'.1]⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
        have he' := Finset.mem_filter.mp he
        have he3 : e ∉ L3 := fun h => Finset.disjoint_left.mp hL3E2Q_disj h he'.1
        exact ⟨e, Finset.mem_union_right _ he'.1, he'.2, by simp [colLQ, he3]⟩
    · rintro ⟨a, haLQ, hqa, rfl⟩
      rcases Finset.mem_union.mp haLQ with ha3 | ha2
      · simp only [colLQ, ha3, ite_true]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha3, hqa⟩, rfl⟩)
      · have ha3 : a ∉ L3 := fun h => Finset.disjoint_left.mp hL3E2Q_disj h ha2
        simp only [colLQ, ha3, ite_false]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha2, hqa⟩, rfl⟩)
  have hFreeSize : ∀ q ∈ Q,
      (∀ c : Fin 7, q ∉ B c) → 3 ≤ (freeAfterQ q).card := by
    intro q hqQ hnoB
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    have h1 : (usedAfterQ q).card ≤ (usedL3 q).card + (E2Q.filter (fun e => q ∈ e)).card :=
      (Finset.card_union_le (usedL3 q) ((E2Q.filter (fun e => q ∈ e)).image colQ)).trans
        (Nat.add_le_add_left Finset.card_image_le _)
    rw [hUsedL3Card q, hQ_L3_eq q hqQ hnoB] at h1
    have h2 := hQdeg_le4 q hqQ
    omega
  have hFreeSizeAll : ∀ q ∈ Q, 2 ≤ (freeAfterQ q).card := by
    intro q hqQ
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    have h1 : (usedAfterQ q).card ≤ (usedL3 q).card + (E2Q.filter (fun e => q ∈ e)).card :=
      (Finset.card_union_le (usedL3 q) ((E2Q.filter (fun e => q ∈ e)).image colQ)).trans
        (Nat.add_le_add_left Finset.card_image_le _)
    have hBcnt : (imgB.filter (fun a => q ∈ a)).card ≤ 1 := by
      have hsub : imgB.filter (fun a => q ∈ a) ⊆ (Finset.univ.filter (fun c => q ∈ B c)).image B := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha'.1
        exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.2⟩, rfl⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hle2 : (Finset.univ.filter (fun c : Fin 7 => q ∈ B c)).card ≤ ∑ c : Fin 7, (B c ∩ Q).card := by
        calc (Finset.univ.filter (fun c : Fin 7 => q ∈ B c)).card
            = ∑ _c ∈ Finset.univ.filter (fun c : Fin 7 => q ∈ B c), 1 := by simp
          _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin 7 => q ∈ B c), (B c ∩ Q).card :=
              Finset.sum_le_sum fun c hc => Finset.card_pos.mpr
                ⟨q, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2, hqQ⟩⟩
          _ ≤ ∑ c : Fin 7, (B c ∩ Q).card :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      omega
    have hL3le : (L3.filter (fun a => q ∈ a)).card ≤ 1 + (extra.filter (fun b => q ∈ b)).card := by
      rw [hL3split, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right hBcnt _)
    rw [hUsedL3Card q] at h1
    have h2 := hQdeg_le4 q hqQ
    omega
  have hAtMostOneBadQ : (Q.filter (fun q => ∃ c : Fin 7, q ∈ B c)).card ≤ 1 := by
    have hsub : Q.filter (fun q => ∃ c : Fin 7, q ∈ B c) ⊆ Finset.univ.biUnion (fun c : Fin 7 => B c ∩ Q) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      obtain ⟨c, hc⟩ := hq'.2
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_inter.mpr ⟨hc, hq'.1⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans hBQle1)
  have hAtMostOneBQcol : (Finset.univ.filter (fun c : Fin 7 => (B c ∩ Q).Nonempty)).card ≤ 1 := by
    have hle : (Finset.univ.filter (fun c : Fin 7 => (B c ∩ Q).Nonempty)).card ≤
        ∑ c : Fin 7, (B c ∩ Q).card := by
      calc (Finset.univ.filter (fun c : Fin 7 => (B c ∩ Q).Nonempty)).card
          = ∑ _c ∈ Finset.univ.filter (fun c : Fin 7 => (B c ∩ Q).Nonempty), 1 := by simp
        _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin 7 => (B c ∩ Q).Nonempty), (B c ∩ Q).card :=
            Finset.sum_le_sum fun c hc => Finset.card_pos.mpr (Finset.mem_filter.mp hc).2
        _ ≤ ∑ c : Fin 7, (B c ∩ Q).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have hHall : ∀ s : Finset Q, s.card ≤ (s.biUnion (fun q => freeAfterQ q.1)).card := by
    intro s
    let S : Finset (Fin 13) := s.image Subtype.val
    have hSQ : S ⊆ Q := by
      intro v hv
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
      exact q.2
    have hScard : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hBiEq : s.biUnion (fun q => freeAfterQ q.1) = S.biUnion freeAfterQ := by
      ext c
      simp only [Finset.mem_biUnion, S, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, hc⟩; exact ⟨q.1, ⟨q, hq, rfl⟩, hc⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, hc⟩; exact ⟨q, hq, hc⟩
    rw [← hScard, hBiEq]
    have hSle5 : S.card ≤ 5 := (Finset.card_le_card hSQ).trans hQ5.le
    by_cases hS0 : S.card = 0
    · omega
    by_cases hS1 : S.card = 1
    · obtain ⟨q, hqS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have h1 : freeAfterQ q ⊆ S.biUnion freeAfterQ := Finset.subset_biUnion_of_mem freeAfterQ hqS
      have h2 := hFreeSizeAll q (hSQ hqS)
      have h3 := Finset.card_le_card h1
      omega
    by_cases hS23 : S.card ≤ 3
    · have h2 : 2 ≤ S.card := by omega
      have hGood : (S \ Q.filter (fun q => ∃ c : Fin 7, q ∈ B c)).Nonempty := by
        apply Finset.card_pos.mp
        have hBad : (Q.filter (fun q => ∃ c : Fin 7, q ∈ B c) ∩ S).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_left).trans hAtMostOneBadQ
        rw [Finset.card_sdiff]
        omega
      obtain ⟨q, hq⟩ := hGood
      have hqS := (Finset.mem_sdiff.mp hq).1
      have hnoB : ∀ c : Fin 7, q ∉ B c := fun c hc =>
        (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hSQ hqS, c, hc⟩)
      have h1 := Finset.card_le_card (Finset.subset_biUnion_of_mem freeAfterQ hqS)
      have h2 := hFreeSize q (hSQ hqS) hnoB
      omega
    -- Now S.card = 4 or S.card = 5
    let Cov : Finset (Fin 7) := Finset.univ \ S.biUnion freeAfterQ
    have hCovCard : Cov.card = 7 - (S.biUnion freeAfterQ).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hCovProp : ∀ c ∈ Cov, ∀ q ∈ S, ∃ a ∈ LQ, q ∈ a ∧ colLQ a = c := by
      intro c hc q hqS
      have hnot : c ∉ S.biUnion freeAfterQ := (Finset.mem_sdiff.mp hc).2
      have hnotq : c ∉ freeAfterQ q := fun h => hnot (Finset.mem_biUnion.mpr ⟨q, hqS, h⟩)
      have hused : c ∈ usedAfterQ q := by
        by_contra hu'
        exact hnotq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hu'⟩)
      exact (hUsedLQ_iff q c).mp hused
    by_cases hS4 : S.card = 4
    · by_contra hlt
      have hCov4 : 4 ≤ Cov.card := by omega
      have hQS1 : (Q \ S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSQ, hQ5, hS4]
      obtain ⟨q5, hq5_eq⟩ := Finset.card_eq_one.mp hQS1
      have hColorPairs : ∀ c ∈ Cov,
          (if (B c ∩ Q).Nonempty then 1 else 2) ≤
            ((S.powersetCard 2).filter (fun p => ∃ a ∈ LQ, colLQ a = c ∧ p ⊆ a)).card := by
        intro c hcCov
        let Ac : Finset (Finset (Fin 13)) := LQ.filter (fun a => colLQ a = c ∧ (a ∩ S).Nonempty)
        have hAcDisj : (Ac : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a ∩ S) := by
          intro a₁ ha₁ a₂ ha₂ hne
          apply Finset.disjoint_left.mpr
          intro v hv1 hv2
          have h1 := Finset.mem_filter.mp (show a₁ ∈ Ac from ha₁)
          have h2 := Finset.mem_filter.mp (show a₂ ∈ Ac from ha₂)
          exact hcolLQ_prop a₁ h1.1 a₂ h2.1 hne
            ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv2).1⟩⟩
            (h1.2.1.trans h2.2.1.symm)
        have hAcUnion : Ac.biUnion (fun a => a ∩ S) = S := by
          apply Finset.Subset.antisymm
          · intro v hv
            obtain ⟨a, _, hva⟩ := Finset.mem_biUnion.mp hv
            exact (Finset.mem_inter.mp hva).2
          · intro v hvS
            obtain ⟨a, haLQ, hva, hac⟩ := hCovProp c hcCov v hvS
            exact Finset.mem_biUnion.mpr ⟨a,
              Finset.mem_filter.mpr ⟨haLQ, hac, ⟨v, Finset.mem_inter.mpr ⟨hva, hvS⟩⟩⟩,
              Finset.mem_inter.mpr ⟨hva, hvS⟩⟩
        have hSum4 : ∑ a ∈ Ac, (a ∩ S).card = 4 := by
          rw [← Finset.card_biUnion hAcDisj, hAcUnion, hS4]
        have hPairsDisj : (Ac : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => (a ∩ S).powersetCard 2) := by
          intro a₁ ha₁ a₂ ha₂ hne
          apply Finset.disjoint_left.mpr
          intro p hp1 hp2
          have h1 := Finset.mem_powersetCard.mp hp1
          have h2 := Finset.mem_powersetCard.mp hp2
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h1.2
          have hx1 := h1.1 (Finset.mem_insert_self _ _)
          have hx2 := h2.1 (Finset.mem_insert_self _ _)
          exact Finset.disjoint_left.mp (hAcDisj ha₁ ha₂ hne) hx1 hx2
        have hPairsSub : Ac.biUnion (fun a => (a ∩ S).powersetCard 2) ⊆
            (S.powersetCard 2).filter (fun p => ∃ a ∈ LQ, colLQ a = c ∧ p ⊆ a) := by
          intro p hp
          obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
          have ha' := Finset.mem_filter.mp ha
          have hp' := Finset.mem_powersetCard.mp hpa
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨hp'.1.trans Finset.inter_subset_right, hp'.2⟩,
            a, ha'.1, ha'.2.1, hp'.1.trans Finset.inter_subset_left⟩
        have hPairsGe : ∑ a ∈ Ac, (a ∩ S).card.choose 2 ≤
            ((S.powersetCard 2).filter (fun p => ∃ a ∈ LQ, colLQ a = c ∧ p ⊆ a)).card := by
          calc ∑ a ∈ Ac, (a ∩ S).card.choose 2
              = ∑ a ∈ Ac, ((a ∩ S).powersetCard 2).card :=
                Finset.sum_congr rfl fun a _ => (Finset.card_powersetCard 2 (a ∩ S)).symm
            _ = (Ac.biUnion (fun a => (a ∩ S).powersetCard 2)).card := (Finset.card_biUnion hPairsDisj).symm
            _ ≤ _ := Finset.card_le_card hPairsSub
        have hSub1 : ∑ a ∈ Ac, ((a ∩ S).card - 1) ≤ ∑ a ∈ Ac, (a ∩ S).card.choose 2 :=
          Finset.sum_le_sum fun a _ => choose2_ge_sub_one _
        have hSumSub : ∑ a ∈ Ac, ((a ∩ S).card - 1) + Ac.card = 4 := by
          have hAc1 : Ac.card = ∑ _a ∈ Ac, 1 := by simp
          rw [← hSum4, hAc1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hpos : 1 ≤ (a ∩ S).card := Finset.card_pos.mpr (Finset.mem_filter.mp ha).2.2
          omega
        let Ones := Ac.filter (fun a => (a ∩ S).card = 1)
        have hOnesCard : 2 * Ac.card ≤ 4 + Ones.card := by
          have h2 : ∑ a ∈ Ac, (if (a ∩ S).card = 1 then 1 else 2) ≤ ∑ a ∈ Ac, (a ∩ S).card := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hpos : 1 ≤ (a ∩ S).card := Finset.card_pos.mpr (Finset.mem_filter.mp ha).2.2
            split_ifs with h1 <;> omega
          have h3 : ∑ a ∈ Ac, (if (a ∩ S).card = 1 then 1 else 2) + Ones.card = 2 * Ac.card := by
            have : ∀ a ∈ Ac, (if (a ∩ S).card = 1 then 1 else 2) + (if (a ∩ S).card = 1 then 1 else 0) = 2 := by
              intro a _; split_ifs <;> omega
            calc _ = ∑ a ∈ Ac, (if (a ∩ S).card = 1 then 1 else 2) +
                     ∑ a ∈ Ac, (if (a ∩ S).card = 1 then 1 else 0) := by
                    simp [Ones, Finset.sum_boole]
              _ = ∑ a ∈ Ac, ((if (a ∩ S).card = 1 then 1 else 2) + (if (a ∩ S).card = 1 then 1 else 0)) :=
                    (Finset.sum_add_distrib).symm
              _ = ∑ _a ∈ Ac, 2 := Finset.sum_congr rfl this
              _ = 2 * Ac.card := by simp [mul_comm]
          omega
        have hOnesSub : ∀ a ∈ Ones, q5 ∈ a ∨ a = B c := by
          intro a ha
          have haAc := (Finset.mem_filter.mp ha).1
          have ha1 := (Finset.mem_filter.mp ha).2
          have haLQ := (Finset.mem_filter.mp haAc).1
          have haCol := (Finset.mem_filter.mp haAc).2.1
          by_cases haB : a ∈ imgB
          · obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp haB
            have hc' : c' = c := by
              dsimp only [colLQ] at haCol
              rw [if_pos (hBL3 c'), hcol3_B] at haCol
              exact haCol
            exact Or.inr (hc' ▸ rfl)
          · left
            have haQ2 : 2 ≤ (a ∩ Q).card := by
              rcases Finset.mem_union.mp haLQ with ha3 | ha2
              · exact hExtraQ2 a (Finset.mem_sdiff.mpr ⟨ha3, haB⟩)
              · rw [Finset.inter_eq_left.mpr (hE2Q_subQ a ha2), hE2Q_card2 a ha2]
            have hDiffPos : 0 < ((a ∩ Q) \ (a ∩ S)).card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.inter_subset_inter_left hSQ)]
              omega
            obtain ⟨z, hz⟩ := Finset.card_pos.mp hDiffPos
            have hzQ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2
            have hza := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1
            have hzS : z ∉ S := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mpr ⟨hza, h⟩)
            have hzQS : z ∈ Q \ S := Finset.mem_sdiff.mpr ⟨hzQ, hzS⟩
            rw [hq5_eq, Finset.mem_singleton] at hzQS
            exact hzQS ▸ hza
        have hAtMostOneQ5 : (Ones.filter (fun a => q5 ∈ a)).card ≤ 1 := by
          by_contra hgt
          obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Ones.filter (fun a => q5 ∈ a)).card)
          have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1
          have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
          exact hcolLQ_prop a₁ h1.1 a₂ h2.1 hne
            ⟨q5, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2⟩⟩
            (h1.2.1.trans h2.2.1.symm)
        split_ifs with hBQne
        · have hOnesLe2 : Ones.card ≤ 2 := by
            have hsub : Ones ⊆ Ones.filter (fun a => q5 ∈ a) ∪ {B c} := by
              intro a ha
              rcases hOnesSub a ha with h5 | rfl
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h5⟩)
              · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            simp only [Finset.card_singleton] at hle
            omega
          omega
        · have hOnesLe1 : Ones.card ≤ 1 := by
            have hsub : Ones ⊆ Ones.filter (fun a => q5 ∈ a) := by
              intro a ha
              rcases hOnesSub a ha with h5 | rfl
              · exact Finset.mem_filter.mpr ⟨ha, h5⟩
              · exfalso
                obtain ⟨v, hv⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
                exact hBQne ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSQ (Finset.mem_inter.mp hv).2⟩⟩
            exact (Finset.card_le_card hsub).trans hAtMostOneQ5
          omega
      have hDisjCols : (Cov : Set (Fin 7)).PairwiseDisjoint
          (fun c => (S.powersetCard 2).filter (fun p => ∃ a ∈ LQ, colLQ a = c ∧ p ⊆ a)) := by
        intro c₁ _ c₂ _ hne
        apply Finset.disjoint_left.mpr
        intro p hp1 hp2
        obtain ⟨a₁, ha1, hc1, hp1a⟩ := (Finset.mem_filter.mp hp1).2
        obtain ⟨a₂, ha2, hc2, hp2a⟩ := (Finset.mem_filter.mp hp2).2
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp1).1).2
        have ha1L : a₁ ∈ L := by
          rcases Finset.mem_union.mp ha1 with h | h
          · exact hL3subL h
          · exact hE2Q_subL h
        have ha2L : a₂ ∈ L := by
          rcases Finset.mem_union.mp ha2 with h | h
          · exact hL3subL h
          · exact hE2Q_subL h
        have heq := hUniqueBlock a₁ ha1L a₂ ha2L x y hxy
          (hp1a (Finset.mem_insert_self _ _)) (hp1a (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (hp2a (Finset.mem_insert_self _ _)) (hp2a (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        exact hne (hc1.symm.trans (heq ▸ hc2))
      have hTotPairs : ∑ c ∈ Cov, (if (B c ∩ Q).Nonempty then 1 else 2) ≤ (S.powersetCard 2).card := by
        calc ∑ c ∈ Cov, (if (B c ∩ Q).Nonempty then 1 else 2)
            ≤ ∑ c ∈ Cov, ((S.powersetCard 2).filter (fun p => ∃ a ∈ LQ, colLQ a = c ∧ p ⊆ a)).card :=
              Finset.sum_le_sum hColorPairs
          _ = (Cov.biUnion (fun c => (S.powersetCard 2).filter (fun p => ∃ a ∈ LQ, colLQ a = c ∧ p ⊆ a))).card :=
              (Finset.card_biUnion hDisjCols).symm
          _ ≤ (S.powersetCard 2).card :=
              Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      have hSumLower : 2 * Cov.card - 1 ≤ ∑ c ∈ Cov, (if (B c ∩ Q).Nonempty then 1 else 2) := by
        have hBadLe : (Cov.filter (fun c => (B c ∩ Q).Nonempty)).card ≤ 1 :=
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hAtMostOneBQcol
        have hSplit : ∑ c ∈ Cov, (if (B c ∩ Q).Nonempty then 1 else 2) +
            (Cov.filter (fun c => (B c ∩ Q).Nonempty)).card = 2 * Cov.card := by
          have : ∀ c ∈ Cov, (if (B c ∩ Q).Nonempty then 1 else 2) +
              (if (B c ∩ Q).Nonempty then 1 else 0) = 2 := fun c _ => by split_ifs <;> omega
          calc _ = ∑ c ∈ Cov, (if (B c ∩ Q).Nonempty then 1 else 2) +
                   ∑ c ∈ Cov, (if (B c ∩ Q).Nonempty then 1 else 0) := by simp [Finset.sum_boole]
            _ = ∑ c ∈ Cov, ((if (B c ∩ Q).Nonempty then 1 else 2) +
                  (if (B c ∩ Q).Nonempty then 1 else 0)) := (Finset.sum_add_distrib).symm
            _ = ∑ _c ∈ Cov, 2 := Finset.sum_congr rfl this
            _ = 2 * Cov.card := by simp [mul_comm]
        omega
      rw [Finset.card_powersetCard, hS4] at hTotPairs
      have h4c2 : Nat.choose 4 2 = 6 := by decide
      omega
    · -- S.card = 5, so S = Q
      have hS5 : S.card = 5 := by omega
      have hSeqQ : S = Q := Finset.eq_of_subset_of_card_le hSQ (by omega)
      have hCovPropQ : ∀ c ∈ Cov, ∀ q ∈ Q, ∃ a ∈ LQ, q ∈ a ∧ colLQ a = c :=
        fun c hc q hq => hCovProp c hc q (hSeqQ.symm ▸ hq)
      by_contra hlt
      have hCov3 : 3 ≤ Cov.card := by omega
      let CleanCov := Cov.filter (fun c => ¬ (B c ∩ Q).Nonempty)
      have hCleanGe2 : 2 ≤ CleanCov.card := by
        have hBadLe : (Cov.filter (fun c => (B c ∩ Q).Nonempty)).card ≤ 1 :=
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hAtMostOneBQcol
        have hCleanEq : CleanCov = Cov \ Cov.filter (fun c => (B c ∩ Q).Nonempty) := by
          ext c; simp only [CleanCov, Finset.mem_sdiff, Finset.mem_filter]; tauto
        rw [hCleanEq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
        omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < CleanCov.card)
      have hHas3 : ∀ c ∈ CleanCov, ∃ a ∈ LQ, colLQ a = c ∧ (a ∩ Q).card = 3 := by
        intro c hc
        have hcCov := (Finset.mem_filter.mp hc).1
        have hnoBQ := (Finset.mem_filter.mp hc).2
        let Ac := LQ.filter (fun a => colLQ a = c ∧ (a ∩ Q).Nonempty)
        have hAcDisj : (Ac : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a ∩ Q) := by
          intro a₁ ha₁ a₂ ha₂ hne
          apply Finset.disjoint_left.mpr
          intro v hv1 hv2
          have h1 := Finset.mem_filter.mp (show a₁ ∈ Ac from ha₁)
          have h2 := Finset.mem_filter.mp (show a₂ ∈ Ac from ha₂)
          exact hcolLQ_prop a₁ h1.1 a₂ h2.1 hne
            ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv2).1⟩⟩
            (h1.2.1.trans h2.2.1.symm)
        have hAcUnion : Ac.biUnion (fun a => a ∩ Q) = Q := by
          apply Finset.Subset.antisymm
          · intro v hv; obtain ⟨a, _, hva⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp hva).2
          · intro v hvQ
            obtain ⟨a, haLQ, hva, hac⟩ := hCovPropQ c hcCov v hvQ
            exact Finset.mem_biUnion.mpr ⟨a,
              Finset.mem_filter.mpr ⟨haLQ, hac, ⟨v, Finset.mem_inter.mpr ⟨hva, hvQ⟩⟩⟩,
              Finset.mem_inter.mpr ⟨hva, hvQ⟩⟩
        have hSum5 : ∑ a ∈ Ac, (a ∩ Q).card = 5 := by
          rw [← Finset.card_biUnion hAcDisj, hAcUnion, hQ5]
        have hCardRange : ∀ a ∈ Ac, (a ∩ Q).card = 2 ∨ (a ∩ Q).card = 3 ∨ (a ∩ Q).card = 4 := by
          intro a ha
          have ha' := Finset.mem_filter.mp ha
          rcases Finset.mem_union.mp ha'.1 with ha3 | ha2
          · have haNotB : a ∉ imgB := by
              intro hb
              obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hb
              have hc' : c' = c := by
                have hcol := ha'.2.1
                have hBc'L3 : B c' ∈ L3 := hBL3 c'
                simp only [colLQ, hBc'L3, ite_true, hcol3_B] at hcol
                exact hcol
              exact hnoBQ (hc' ▸ ha'.2.2)
            have haEx : a ∈ extra := Finset.mem_sdiff.mpr ⟨ha3, haNotB⟩
            have hge := hExtraQ2 a haEx
            have hle : (a ∩ Q).card ≤ 4 :=
              (Finset.card_le_card Finset.inter_subset_left).trans (hExtraCardLe4 a haEx)
            omega
          · left
            rw [Finset.inter_eq_left.mpr (hE2Q_subQ a ha2), hE2Q_card2 a ha2]
        by_contra hNone3
        have hEven : ∀ a ∈ Ac, Even (a ∩ Q).card := by
          intro a ha
          rcases hCardRange a ha with h2 | h3 | h4
          · rw [h2]; exact ⟨1, rfl⟩
          · exact (hNone3 ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1, h3⟩).elim
          · rw [h4]; exact ⟨2, rfl⟩
        have hSumEven : Even (∑ a ∈ Ac, (a ∩ Q).card) := by
          have hInd : ∀ s : Finset (Finset (Fin 13)), (∀ a ∈ s, Even (a ∩ Q).card) →
              Even (∑ a ∈ s, (a ∩ Q).card) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ih =>
              intro hs
              rw [Finset.sum_insert ha]
              exact (hs a (Finset.mem_insert_self _ _)).add
                (ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)))
          exact hInd Ac hEven
        rw [hSum5] at hSumEven
        rcases hSumEven with ⟨k, hk⟩
        omega
      obtain ⟨a₁, ha₁LQ, ha₁col, ha₁3⟩ := hHas3 c₁ hc₁
      obtain ⟨a₂, ha₂LQ, ha₂col, ha₂3⟩ := hHas3 c₂ hc₂
      have ha12ne : a₁ ≠ a₂ := fun h => hc12 (ha₁col.symm.trans (h ▸ ha₂col))
      have ha1L : a₁ ∈ L := by
        rcases Finset.mem_union.mp ha₁LQ with h | h
        · exact hL3subL h
        · exact hE2Q_subL h
      have ha2L : a₂ ∈ L := by
        rcases Finset.mem_union.mp ha₂LQ with h | h
        · exact hL3subL h
        · exact hE2Q_subL h
      have h12i : ((a₁ ∩ Q) ∩ (a₂ ∩ Q)).card ≤ 1 :=
        (Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left)).trans
          (hlin a₁ ha1L a₂ ha2L ha12ne)
      have h12u : ((a₁ ∩ Q) ∪ (a₂ ∩ Q)).card ≤ 5 :=
        (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans hQ5.le
      have h12ui := Finset.card_union_add_card_inter (a₁ ∩ Q) (a₂ ∩ Q)
      have hUeq : (a₁ ∩ Q) ∪ (a₂ ∩ Q) = Q :=
        Finset.eq_of_subset_of_card_le
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) (by omega)
      have hComp2 : (Q \ (a₁ ∩ Q)).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hQ5, ha₁3]
      obtain ⟨x, y, hxy, hCompEq⟩ := Finset.card_eq_two.mp hComp2
      have hxComp : x ∈ Q \ (a₁ ∩ Q) := hCompEq ▸ Finset.mem_insert_self _ _
      have hyComp : y ∈ Q \ (a₁ ∩ Q) := hCompEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxComp).1
      have hxa2 : x ∈ a₂ := by
        rw [← hUeq] at hxQ
        rcases Finset.mem_union.mp hxQ with h1 | h2
        · exact ((Finset.mem_sdiff.mp hxComp).2 h1).elim
        · exact (Finset.mem_inter.mp h2).1
      have hya2 : y ∈ a₂ := by
        have hyQ := (Finset.mem_sdiff.mp hyComp).1
        rw [← hUeq] at hyQ
        rcases Finset.mem_union.mp hyQ with h1 | h2
        · exact ((Finset.mem_sdiff.mp hyComp).2 h1).elim
        · exact (Finset.mem_inter.mp h2).1
      obtain ⟨a', ha'LQ, hxa', ha'col⟩ := hCovPropQ c₁ (Finset.mem_filter.mp hc₁).1 x (Finset.mem_sdiff.mp hxComp).1
      have ha'ne1 : a' ≠ a₁ := fun h =>
        (Finset.mem_sdiff.mp hxComp).2 (Finset.mem_inter.mpr ⟨h ▸ hxa', (Finset.mem_sdiff.mp hxComp).1⟩)
      have ha'disj1 : Disjoint (a' ∩ Q) (a₁ ∩ Q) := by
        apply Finset.disjoint_left.mpr
        intro v hv1 hv2
        exact hcolLQ_prop a' ha'LQ a₁ ha₁LQ ha'ne1
          ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv2).1⟩⟩
          (ha'col.trans ha₁col.symm)
      have ha'sub : a' ∩ Q ⊆ {x, y} := by
        rw [← hCompEq]
        intro v hv
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2,
          fun h1 => Finset.disjoint_left.mp ha'disj1 hv h1⟩
      have ha'ge2 : 2 ≤ (a' ∩ Q).card := by
        rcases Finset.mem_union.mp ha'LQ with ha3 | ha2
        · have haNotB : a' ∉ imgB := by
            intro hb
            obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hb
            have hc' : c' = c₁ := by
              have hBc'L3 : B c' ∈ L3 := hBL3 c'
              simp only [colLQ, hBc'L3, ite_true, hcol3_B] at ha'col
              exact ha'col
            exact (Finset.mem_filter.mp hc₁).2
              ⟨x, Finset.mem_inter.mpr ⟨hc' ▸ hxa', (Finset.mem_sdiff.mp hxComp).1⟩⟩
          exact hExtraQ2 a' (Finset.mem_sdiff.mpr ⟨ha3, haNotB⟩)
        · rw [Finset.inter_eq_left.mpr (hE2Q_subQ a' ha2), hE2Q_card2 a' ha2]
      have ha'eq : a' ∩ Q = {x, y} :=
        Finset.eq_of_subset_of_card_le ha'sub (by rw [Finset.card_pair hxy]; exact ha'ge2)
      have hya' : y ∈ a' := (Finset.mem_inter.mp (ha'eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      have ha'L : a' ∈ L := by
        rcases Finset.mem_union.mp ha'LQ with h | h
        · exact hL3subL h
        · exact hE2Q_subL h
      have heq := hUniqueBlock a' ha'L a₂ ha2L x y hxy hxa' hya' hxa2 hya2
      exact hc12 (ha'col.symm.trans (heq ▸ ha₂col))
  obtain ⟨colU, hcolU_inj, hcolU_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun q : Q => freeAfterQ q.1)).mp hHall
  -- Section 5: Step 3 - Overflow edges {p_ov q, q} for degree-7 vertices of Q'
  let H_edges : Finset (Finset (Fin 13)) :=
    L.filter (fun e => e.card = 2 ∧ (e ∩ P).Nonempty ∧ (e ∩ Q').Nonempty)
  let ov : Finset (Fin 13) := Q'.filter (fun q => (H_edges.filter (fun e => q ∈ e)).card = 7)
  have hPairInH : ∀ p ∈ P, ∀ q ∈ Q', (∀ a ∈ L3, ¬ (p ∈ a ∧ q ∈ a)) → {p, q} ∈ H_edges := by
    intro p hpP q hqQ' hno3
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hPQ' hpP (h ▸ hqQ')
    obtain ⟨e, heL, hpe, hqe⟩ := hcov p q hpq
    have he2 : e.card = 2 := by
      by_contra hne
      have h3 : 3 ≤ e.card := by have := hsize e heL; omega
      exact hno3 e (Finset.mem_filter.mpr ⟨heL, h3⟩) ⟨hpe, hqe⟩
    have heEq : e = {p, q} := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        by_contra hz'
        have hsub : ({p, q} : Finset (Fin 13)) ⊆ e := fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hpe
          · rw [Finset.mem_singleton.mp hw]; exact hqe
        have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hz, hsub⟩)
        rw [Finset.card_insert_of_notMem hz', Finset.card_pair hpq, he2] at hle
        omega
      · rw [Finset.card_pair hpq, he2]
    subst heEq
    exact Finset.mem_filter.mpr ⟨heL, Finset.card_pair hpq,
      ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hpP⟩⟩,
      ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hqQ'⟩⟩⟩
  have hH_pair_char : ∀ e ∈ H_edges, ∃ p ∈ P, ∃ q ∈ Q', e = {p, q} := by
    intro e he
    have he' := Finset.mem_filter.mp he
    obtain ⟨p, hp⟩ := he'.2.2.1
    obtain ⟨q, hq⟩ := he'.2.2.2
    have hpP := (Finset.mem_inter.mp hp).2
    have hqQ' := (Finset.mem_inter.mp hq).2
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hPQ' hpP (h ▸ hqQ')
    have hsub : ({p, q} : Finset (Fin 13)) ⊆ e := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (Finset.mem_inter.mp hp).1
      · rw [Finset.mem_singleton.mp hz]; exact (Finset.mem_inter.mp hq).1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq, he'.2.1])
    exact ⟨p, hpP, q, hqQ', heq.symm⟩
  have hH_degQ_le7 : ∀ q ∈ Q', (H_edges.filter (fun e => q ∈ e)).card ≤ 7 := by
    intro q hqQ'
    have hsub : (H_edges.filter (fun e => q ∈ e)).biUnion (fun e => e.erase q) ⊆ P := by
      intro v hv
      obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨p, hpP, q', hq'Q', heq⟩ := hH_pair_char e (Finset.mem_filter.mp he).1
      have hqq' : q = q' := by
        have hqe := (Finset.mem_filter.mp he).2
        rw [heq] at hqe
        rcases Finset.mem_insert.mp hqe with rfl | h2
        · exfalso; exact Finset.disjoint_left.mp hPQ' hpP hqQ'
        · exact Finset.mem_singleton.mp h2
      subst hqq'
      rw [heq] at hve
      rcases Finset.mem_insert.mp (Finset.mem_erase.mp hve).2 with rfl | h2
      · exact hpP
      · exact ((Finset.mem_erase.mp hve).1 (Finset.mem_singleton.mp h2)).elim
    have hDisj : ((H_edges.filter (fun e => q ∈ e)) : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase q) := by
      intro e₁ he₁ e₂ he₂ hne
      apply Finset.disjoint_left.mpr
      intro v hv1 hv2
      exact hne (hUniqueBlock e₁ (Finset.filter_subset _ _ (Finset.mem_filter.mp he₁).1)
        e₂ (Finset.filter_subset _ _ (Finset.mem_filter.mp he₂).1) v q
        (Finset.mem_erase.mp hv1).1 (Finset.mem_erase.mp hv1).2 (Finset.mem_filter.mp he₁).2
        (Finset.mem_erase.mp hv2).2 (Finset.mem_filter.mp he₂).2)
    have hEqC : (H_edges.filter (fun e => q ∈ e)).card =
        ((H_edges.filter (fun e => q ∈ e)).biUnion (fun e => e.erase q)).card := by
      rw [Finset.card_biUnion hDisj]
      calc (H_edges.filter (fun e => q ∈ e)).card = ∑ _e ∈ H_edges.filter (fun e => q ∈ e), 1 := by simp
        _ = ∑ e ∈ H_edges.filter (fun e => q ∈ e), (e.erase q).card := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1]
    rw [hEqC]
    exact (Finset.card_le_card hsub).trans hP7.le
  have hOv_noP : ∀ q ∈ ov, ∀ a ∈ L3, q ∈ a → a ∩ P = ∅ := by
    intro q hqOv a haL3 hqa
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpP := (Finset.mem_inter.mp hp).2
    have hpa := (Finset.mem_inter.mp hp).1
    have hqQ' := (Finset.mem_filter.mp hqOv).1
    have h7 := (Finset.mem_filter.mp hqOv).2
    have hsub : (H_edges.filter (fun e => q ∈ e)).biUnion (fun e => e.erase q) ⊆ P.erase p := by
      intro v hv
      obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨p', hp'P, q', hq'Q', heq⟩ := hH_pair_char e (Finset.mem_filter.mp he).1
      have hqq' : q = q' := by
        have hqe := (Finset.mem_filter.mp he).2
        rw [heq] at hqe
        rcases Finset.mem_insert.mp hqe with rfl | h2
        · exfalso; exact Finset.disjoint_left.mp hPQ' hp'P hqQ'
        · exact Finset.mem_singleton.mp h2
      subst hqq'
      have hvp' : v = p' := by
        rw [heq] at hve
        rcases Finset.mem_insert.mp (Finset.mem_erase.mp hve).2 with rfl | h2
        · rfl
        · exact ((Finset.mem_erase.mp hve).1 (Finset.mem_singleton.mp h2)).elim
      subst hvp'
      refine Finset.mem_erase.mpr ⟨fun hpp' => ?_, hp'P⟩
      rw [hpp'] at heq
      have heL := Finset.filter_subset _ _ (Finset.mem_filter.mp he).1
      have hEqea := hUniqueBlock e heL a (hL3subL haL3) p q
        (fun h => Finset.disjoint_left.mp hPQ' hpP (h ▸ hqQ'))
        (heq ▸ Finset.mem_insert_self _ _) (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hpa hqa
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      have h3 := (Finset.mem_filter.mp haL3).2
      rw [hEqea] at h2; omega
    have hDisj : ((H_edges.filter (fun e => q ∈ e)) : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase q) := by
      intro e₁ he₁ e₂ he₂ hne'
      apply Finset.disjoint_left.mpr
      intro v hv1 hv2
      exact hne' (hUniqueBlock e₁ (Finset.filter_subset _ _ (Finset.mem_filter.mp he₁).1)
        e₂ (Finset.filter_subset _ _ (Finset.mem_filter.mp he₂).1) v q
        (Finset.mem_erase.mp hv1).1 (Finset.mem_erase.mp hv1).2 (Finset.mem_filter.mp he₁).2
        (Finset.mem_erase.mp hv2).2 (Finset.mem_filter.mp he₂).2)
    have hEqC : (H_edges.filter (fun e => q ∈ e)).card =
        ((H_edges.filter (fun e => q ∈ e)).biUnion (fun e => e.erase q)).card := by
      rw [Finset.card_biUnion hDisj]
      calc (H_edges.filter (fun e => q ∈ e)).card = ∑ _e ∈ H_edges.filter (fun e => q ∈ e), 1 := by simp
        _ = ∑ e ∈ H_edges.filter (fun e => q ∈ e), (e.erase q).card := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
            (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1]
    have hle := (Finset.card_le_card hsub)
    rw [← hEqC, h7, Finset.card_erase_of_mem hpP, hP7] at hle
    omega
  have hOvPair : ∀ q ∈ ov, ∀ p ∈ P, {p, q} ∈ H_edges := by
    intro q hqOv p hpP
    exact hPairInH p hpP q (Finset.mem_filter.mp hqOv).1 fun a haL3 ⟨hpa, hqa⟩ => by
      have h0 := hOv_noP q hqOv a haL3 hqa
      have : p ∈ a ∩ P := Finset.mem_inter.mpr ⟨hpa, hpP⟩
      rw [h0] at this; exact Finset.notMem_empty _ this
  have hOvCardLe4 : ov.card ≤ 4 := by
    have hExNonPure : (extra \ extra.filter (fun b => b ∩ P = ∅)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
      omega
    obtain ⟨b0, hb0⟩ := hExNonPure
    have hb0Ex := (Finset.mem_sdiff.mp hb0).1
    have hb0P : b0 ∩ P ≠ ∅ := fun h => (Finset.mem_sdiff.mp hb0).2 (Finset.mem_filter.mpr ⟨hb0Ex, h⟩)
    have hSub : ov ⊆ Q' \ (b0 ∩ Q) := by
      intro q hqOv
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hqOv).1, fun h => ?_⟩
      exact hb0P (hOv_noP q hqOv b0 (hExtraSubL3 hb0Ex) (Finset.mem_inter.mp h).1)
    have hle := Finset.card_le_card hSub
    have hb0Qsub : b0 ∩ Q ⊆ Q' := Finset.inter_subset_right.trans (Finset.subset_insert u Q)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hb0Qsub, hQ'card] at hle
    have := hExtraQ2 b0 hb0Ex
    omega
  let freeAfterU (q : Fin 13) : Finset (Fin 7) :=
    if h : q ∈ Q then (freeAfterQ q).erase (colU ⟨q, h⟩)
    else Finset.univ \ Finset.univ.image colU
  have hFreeAfterU_card : ∀ q ∈ ov, (if q = u then 2 else 3) ≤ (freeAfterU q).card := by
    intro q hqOv
    have hqQ' := (Finset.mem_filter.mp hqOv).1
    rcases Finset.mem_insert.mp hqQ' with rfl | hqQ
    · simp only [freeAfterU, huQ, dite_false, ite_true]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hcolU_inj,
        Finset.card_univ, Fintype.card_coe, hQ5]
    · have hqu : q ≠ u := fun h => huQ (h ▸ hqQ)
      simp only [freeAfterU, hqQ, dite_true, hqu, ite_false]
      rw [Finset.card_erase_of_mem (hcolU_mem ⟨q, hqQ⟩)]
      have hnoB : ∀ c : Fin 7, q ∉ B c := by
        intro c hqB
        have h0 := hOv_noP q hqOv (B c) (hBL3 c) hqB
        have h3 : (B c ∩ P).card = 3 := by
          rw [hBP c]
          have hbij : ({(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)} : Finset (Fin 13)) =
              ({c, c + 1, c + 3} : Finset (Fin 7)).image (fun i => (eP i : Fin 13)) := by
            ext v; simp
          rw [hbij, Finset.card_image_of_injective _ (fun i j h => eP.injective (Subtype.ext h)), fano_line_card]
        rw [h0] at h3; simp at h3
      have hQmemW : q ∈ W := by dsimp only [W, L3]; rw [hW]; exact Finset.mem_union_right P hqQ
      obtain ⟨a0, ha0L3, hqa0⟩ := Finset.mem_biUnion.mp hQmemW
      have hExPos : 1 ≤ (extra.filter (fun b => q ∈ b)).card := by
        rw [← hQ_L3_eq q hqQ hnoB]
        exact Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨ha0L3, hqa0⟩⟩
      have hPure2 : 2 * (extra.filter (fun b => q ∈ b)).card ≤
          ∑ b ∈ extra.filter (fun b => q ∈ b), ((b ∩ Q).card - 1) := by
        calc 2 * (extra.filter (fun b => q ∈ b)).card = ∑ _b ∈ extra.filter (fun b => q ∈ b), 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun b hb => by
            have hbEx := (Finset.mem_filter.mp hb).1
            have hqb := (Finset.mem_filter.mp hb).2
            have hbP0 := hOv_noP q hqOv b (hExtraSubL3 hbEx) hqb
            have hdec := hBlockDecomp b (hExtraSubL3 hbEx)
            have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (hExtraSubL3 hbEx)).2
            rw [hbP0] at hdec; simp at hdec; omega
      have hid := hQdeg_id q hqQ
      have hUsedLe3 : (usedAfterQ q).card ≤ 3 := by
        have h1 : (usedAfterQ q).card ≤ (usedL3 q).card + (E2Q.filter (fun e => q ∈ e)).card :=
          (Finset.card_union_le (usedL3 q) ((E2Q.filter (fun e => q ∈ e)).image colQ)).trans
            (Nat.add_le_add_left Finset.card_image_le _)
        rw [hUsedL3Card q, hQ_L3_eq q hqQ hnoB] at h1
        omega
      have hFree4 : 4 ≤ (freeAfterQ q).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      dsimp only
      omega
  let freeP (c : Fin 7) : Finset (Fin 13) := P.filter (fun p => c ∉ usedL3 p)
  have hFreePGe2 : ∀ c : Fin 7, 2 ≤ (freeP c).card := by
    intro c
    let BadP := P.filter (fun p => c ∈ usedL3 p)
    have hBadSub : BadP ⊆ (B c ∩ P) ∪ (extra.filter (fun b => col3 b = c)).biUnion (fun b => b ∩ P) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      obtain ⟨a, ha, hac⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).2
      have haL3 := (Finset.mem_filter.mp ha).1
      have hpa := (Finset.mem_filter.mp ha).2
      by_cases haB : a ∈ imgB
      · obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp haB
        rw [hcol3_B] at hac
        subst hac
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hpa, hpP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haL3, haB⟩, hac⟩,
            Finset.mem_inter.mpr ⟨hpa, hpP⟩⟩)
    have hBcP3 : (B c ∩ P).card = 3 := by
      rw [hBP c]
      have hbij : ({(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)} : Finset (Fin 13)) =
          ({c, c + 1, c + 3} : Finset (Fin 7)).image (fun i => (eP i : Fin 13)) := by
        ext v; simp
      rw [hbij, Finset.card_image_of_injective _ (fun i j h => eP.injective (Subtype.ext h)), fano_line_card]
    have hExP2 : ((extra.filter (fun b => col3 b = c)).biUnion (fun b => b ∩ P)).card ≤ 2 := by
      calc _ ≤ ∑ b ∈ extra.filter (fun b => col3 b = c), (b ∩ P).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ extra.filter (fun b => col3 b = c), 1 :=
            Finset.sum_le_sum fun b hb => hExtraP1 b (Finset.mem_filter.mp hb).1
        _ = (extra.filter (fun b => col3 b = c)).card := by simp
        _ ≤ 2 := hExtraColLe2 c
    have hBadLe5 : BadP.card ≤ 5 := by
      have h1 := (Finset.card_le_card hBadSub).trans (Finset.card_union_le _ _)
      omega
    have hFreeEq : freeP c = P \ BadP := by
      ext p; simp only [freeP, BadP, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨hp, hnc⟩ => ⟨hp, fun h => hnc h.2⟩, fun ⟨hp, hnb⟩ => ⟨hp, fun hc => hnb ⟨hp, hc⟩⟩⟩
    have hBadSubP : BadP ⊆ P := Finset.filter_subset _ _
    rw [hFreeEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hBadSubP, hP7]
    omega
  -- Greedily assign (col_ov q, p_ov q) for all q ∈ ov (u first, then ov.erase u)
  let validPairs (q : Fin 13) : Finset (Fin 7 × Fin 13) :=
    (freeAfterU q).biUnion (fun c => (freeP c).image (fun p => (c, p)))
  have hValidPairsCard : ∀ q ∈ ov, (if q = u then 4 else 6) ≤ (validPairs q).card := by
    intro q hqOv
    have hDisj : ((freeAfterU q) : Set (Fin 7)).PairwiseDisjoint (fun c => (freeP c).image (fun p => (c, p))) := by
      intro c₁ _ c₂ _ hne
      apply Finset.disjoint_left.mpr
      intro cp h1 h2
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (congrArg Prod.fst heq).symm
    have hEq : (validPairs q).card = ∑ c ∈ freeAfterU q, (freeP c).card := by
      rw [Finset.card_biUnion hDisj]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hGe : 2 * (freeAfterU q).card ≤ (validPairs q).card := by
      rw [hEq]
      calc 2 * (freeAfterU q).card = ∑ _c ∈ freeAfterU q, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ freeAfterU q, (freeP c).card := Finset.sum_le_sum fun c _ => hFreePGe2 c
    have hfu := hFreeAfterU_card q hqOv
    split_ifs at hfu ⊢ <;> omega
  have hStep3 : ∃ (f_ov : Fin 13 → Fin 7 × Fin 13),
      (∀ q ∈ ov, f_ov q ∈ validPairs q) ∧
      Set.InjOn f_ov (ov : Set (Fin 13)) := by
    suffices h : ∀ (T : Finset (Fin 13)), T ⊆ ov.erase u →
        ∃ (f : Fin 13 → Fin 7 × Fin 13),
          (∀ q ∈ (if u ∈ ov then insert u T else T), f q ∈ validPairs q) ∧
          (∀ a ∈ (if u ∈ ov then insert u T else T), ∀ b ∈ (if u ∈ ov then insert u T else T),
            f a = f b → a = b) by
      obtain ⟨f, hf1, hf2⟩ := h (ov.erase u) (Finset.Subset.refl _)
      have hEq : (if u ∈ ov then insert u (ov.erase u) else ov.erase u) = ov := by
        split_ifs with huo
        · exact Finset.insert_erase huo
        · exact Finset.erase_eq_of_notMem huo
      rw [hEq] at hf1 hf2
      exact ⟨f, hf1, fun a ha b hb heq => hf2 a ha b hb heq⟩
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      by_cases huo : u ∈ ov
      · have hne : (validPairs u).Nonempty := Finset.card_pos.mp (by have := hValidPairsCard u huo; simp at this; omega)
        obtain ⟨cp, hcp⟩ := hne
        refine ⟨fun _ => cp, ?_, ?_⟩
        · simp only [huo, ite_true, insert_empty_eq, Finset.mem_singleton]
          rintro q rfl; exact hcp
        · intro a ha b hb _
          simp only [huo, ite_true, insert_empty_eq, Finset.mem_singleton] at ha hb
          exact ha.trans hb.symm
      · refine ⟨fun _ => (0, 0), ?_, ?_⟩
        · simp [huo]
        · intro a ha; simp [huo] at ha
    | @insert q T hqT ih =>
      intro hSub
      have hqEr : q ∈ ov.erase u := hSub (Finset.mem_insert_self _ _)
      have hqu : q ≠ u := (Finset.mem_erase.mp hqEr).1
      have hqOv : q ∈ ov := (Finset.mem_erase.mp hqEr).2
      have hTsub : T ⊆ ov.erase u := (Finset.subset_insert q T).trans hSub
      obtain ⟨f, hf1, hf2⟩ := ih hTsub
      let S := if u ∈ ov then insert u T else T
      have hSsub : S ⊆ ov.erase q := by
        intro z hz
        simp only [S] at hz
        split_ifs at hz with huo
        · rcases Finset.mem_insert.mp hz with rfl | hzT
          · exact Finset.mem_erase.mpr ⟨hqu.symm, huo⟩
          · exact Finset.mem_erase.mpr ⟨fun h => hqT (h ▸ hzT), (Finset.mem_erase.mp (hTsub hzT)).2⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hqT (h ▸ hz), (Finset.mem_erase.mp (hTsub hz)).2⟩
      have hSlt : S.card ≤ 3 := by
        have := Finset.card_le_card hSsub
        rw [Finset.card_erase_of_mem hqOv] at this
        omega
      have hAvail : (validPairs q \ S.image f).Nonempty := by
        apply Finset.card_pos.mp
        have h6 := hValidPairsCard q hqOv
        simp only [hqu, ite_false] at h6
        have hle : (S.image f ∩ validPairs q).card ≤ S.card :=
          (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
        rw [Finset.card_sdiff]
        omega
      obtain ⟨cp, hcp⟩ := hAvail
      have hcpV := (Finset.mem_sdiff.mp hcp).1
      have hcpN := (Finset.mem_sdiff.mp hcp).2
      have hqS : q ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
      have hS'eq : (if u ∈ ov then insert u (insert q T) else insert q T) = insert q S := by
        simp only [S]
        split_ifs
        · exact Finset.insert_comm u q T
        · rfl
      rw [hS'eq]
      refine ⟨Function.update f q cp, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · simp [Function.update_self, hcpV]
        · have hzq : z ≠ q := fun h => hqS (h ▸ hzS)
          simp only [Function.update_of_ne hzq]
          exact hf1 z hzS
      · intro a ha b hb heq
        rcases Finset.mem_insert.mp ha with haq | haS <;>
          rcases Finset.mem_insert.mp hb with hbq | hbS
        · exact haq.trans hbq.symm
        · subst a
          have hbq' : b ≠ q := fun h => hqS (h ▸ hbS)
          simp only [Function.update_self, Function.update_of_ne hbq'] at heq
          exact (hcpN (Finset.mem_image.mpr ⟨b, hbS, heq.symm⟩)).elim
        · subst b
          have haq' : a ≠ q := fun h => hqS (h ▸ haS)
          simp only [Function.update_self, Function.update_of_ne haq'] at heq
          exact (hcpN (Finset.mem_image.mpr ⟨a, haS, heq⟩)).elim
        · have haq' : a ≠ q := fun h => hqS (h ▸ haS)
          have hbq' : b ≠ q := fun h => hqS (h ▸ hbS)
          simp only [Function.update_of_ne haq', Function.update_of_ne hbq'] at heq
          exact hf2 a haS b hbS heq
  obtain ⟨f_ov, hf_ov_valid, hf_ov_inj⟩ := hStep3
  have hf_ov_props : ∀ q ∈ ov, (f_ov q).1 ∈ freeAfterU q ∧ (f_ov q).2 ∈ freeP (f_ov q).1 := by
    intro q hqOv
    obtain ⟨c, hc, hcp⟩ := Finset.mem_biUnion.mp (hf_ov_valid q hqOv)
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hcp
    have h1 : (f_ov q).1 = c := (congrArg Prod.fst heq).symm
    have h2 : (f_ov q).2 = p := (congrArg Prod.snd heq).symm
    rw [h1, h2]
    exact ⟨hc, hp⟩
  -- Section 6: Step 4 - Konig 6-edge-coloring of remaining bipartite graph H' in {7..12}
  let E_bip : Finset (Fin 13 × Fin 13) :=
    (P ×ˢ Q').filter (fun pq => {pq.1, pq.2} ∈ H_edges ∧ ¬ (pq.2 ∈ ov ∧ pq.1 = (f_ov pq.2).2))
  have hBipL : ∀ p : Fin 13, (E_bip.filter (fun e => e.1 = p)).card ≤ 6 := by
    intro p
    have hsub : (E_bip.filter (fun e => e.1 = p)).image Prod.snd ⊆ Q' := by
      intro q hq
      obtain ⟨⟨p', q'⟩, he, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
    have hEq : (E_bip.filter (fun e => e.1 = p)).card =
        ((E_bip.filter (fun e => e.1 = p)).image Prod.snd).card := by
      symm
      apply Finset.card_image_of_injOn
      intro e₁ h1 e₂ h2 hsn
      exact Prod.ext ((Finset.mem_filter.mp (show e₁ ∈ E_bip.filter (fun e => e.1 = p) from h1)).2.trans
        (Finset.mem_filter.mp (show e₂ ∈ E_bip.filter (fun e => e.1 = p) from h2)).2.symm) hsn
    rw [hEq]
    exact (Finset.card_le_card hsub).trans hQ'card.le
  have hBipR : ∀ q : Fin 13, (E_bip.filter (fun e => e.2 = q)).card ≤ 6 := by
    intro q
    by_cases hqQ' : q ∈ Q'
    · have hInj : Set.InjOn (fun e : Fin 13 × Fin 13 => ({e.1, e.2} : Finset (Fin 13)))
          (E_bip.filter (fun e => e.2 = q) : Set (Fin 13 × Fin 13)) := by
        intro e₁ h1 e₂ h2 heq
        have h1' := Finset.mem_filter.mp (show e₁ ∈ E_bip.filter (fun e => e.2 = q) from h1)
        have h2' := Finset.mem_filter.mp (show e₂ ∈ E_bip.filter (fun e => e.2 = q) from h2)
        have h1P := (Finset.mem_product.mp (Finset.mem_filter.mp h1'.1).1).1
        have h2P := (Finset.mem_product.mp (Finset.mem_filter.mp h2'.1).1).1
        have h1q : e₁.2 = q := h1'.2
        have h2q : e₂.2 = q := h2'.2
        have h11 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset (Fin 13)) := by
          have : ({e₁.1, e₁.2} : Finset (Fin 13)) = {e₂.1, e₂.2} := heq
          rw [← this]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp h11 with h | h
        · exact Prod.ext h (h1q.trans h2q.symm)
        · exfalso
          have h12 : e₁.1 = q := (Finset.mem_singleton.mp h).trans h2q
          exact Finset.disjoint_left.mp hPQ' h1P (h12 ▸ hqQ')
      have hImgSub : (E_bip.filter (fun e => e.2 = q)).image (fun e => ({e.1, e.2} : Finset (Fin 13))) ⊆
          H_edges.filter (fun f => q ∈ f) := by
        intro f hf
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
        have he' := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he'.1).2.1,
          he'.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hCardEq := Finset.card_image_of_injOn hInj
      by_cases hqOv : q ∈ ov
      · let e0 : Finset (Fin 13) := {(f_ov q).2, q}
        have he0H : e0 ∈ H_edges.filter (fun f => q ∈ f) :=
          Finset.mem_filter.mpr ⟨hOvPair q hqOv (f_ov q).2 (Finset.mem_filter.mp (hf_ov_props q hqOv).2).1,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hSubEr : (E_bip.filter (fun e => e.2 = q)).image (fun e => ({e.1, e.2} : Finset (Fin 13))) ⊆
            (H_edges.filter (fun f => q ∈ f)).erase e0 := by
          intro f hf
          refine Finset.mem_erase.mpr ⟨?_, hImgSub hf⟩
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
          have he' := Finset.mem_filter.mp he
          have hnot := (Finset.mem_filter.mp he'.1).2.2
          have heP := (Finset.mem_product.mp (Finset.mem_filter.mp he'.1).1).1
          intro heq
          have he1in : e.1 ∈ ({(f_ov q).2, q} : Finset (Fin 13)) := by
            have : ({e.1, e.2} : Finset (Fin 13)) = {(f_ov q).2, q} := heq
            rw [← this]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp he1in with h | h
          · exact hnot ⟨he'.2.symm ▸ hqOv, he'.2.symm ▸ h⟩
          · exact Finset.disjoint_left.mp hPQ' heP (Finset.mem_singleton.mp h ▸ hqQ')
        have hle := Finset.card_le_card hSubEr
        rw [hCardEq, Finset.card_erase_of_mem he0H, (Finset.mem_filter.mp hqOv).2] at hle
        omega
      · have hle := Finset.card_le_card hImgSub
        rw [hCardEq] at hle
        have hle7 := hH_degQ_le7 q hqQ'
        have hne7 : (H_edges.filter (fun f => q ∈ f)).card ≠ 7 := fun h =>
          hqOv (Finset.mem_filter.mpr ⟨hqQ', h⟩)
        omega
    · have hEmpty : E_bip.filter (fun e => e.2 = q) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he hq
        exact hqQ' (hq ▸ (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2)
      rw [hEmpty]; simp
  obtain ⟨colBip, hBipL_prop, hBipR_prop⟩ := E19NearBlock.bipartite_edge_coloring E_bip 6 hBipL hBipR
  -- Section 7: Assemble the complete 13-coloring of L
  let col06 (a : Finset (Fin 13)) : Option (Fin 7) :=
    if a ∈ L3 then some (col3 a)
    else if a ∈ E2Q then some (colQ a)
    else if hU : ∃ q : Q, a = {u, q.1} then some (colU hU.choose)
    else if hOv : ∃ q ∈ ov, a = {(f_ov q).2, q} then some (f_ov hOv.choose).1
    else none
  have hcol06_L3 : ∀ a ∈ L3, col06 a = some (col3 a) := fun a ha => by simp [col06, ha]
  have hcol06_E2Q : ∀ a ∈ E2Q, col06 a = some (colQ a) := fun a ha => by
    have ha3 : a ∉ L3 := fun h => Finset.disjoint_left.mp hL3E2Q_disj h ha
    simp [col06, ha3, ha]
  have hcol06_U : ∀ q : Q, col06 {u, q.1} = some (colU q) := by
    intro q
    have hnot3 : ({u, q.1} : Finset (Fin 13)) ∉ L3 := fun h => hL3noU _ h (Finset.mem_insert_self _ _)
    have hnotQ : ({u, q.1} : Finset (Fin 13)) ∉ E2Q := fun h => huQ (hE2Q_subQ _ h (Finset.mem_insert_self _ _))
    have hex : ∃ q' : Q, ({u, q.1} : Finset (Fin 13)) = {u, q'.1} := ⟨q, rfl⟩
    simp only [col06, hnot3, hnotQ, ite_false, dif_pos hex]
    congr 1
    have hEq := hex.choose_spec
    have hq'in : hex.choose.1 ∈ ({u, q.1} : Finset (Fin 13)) :=
      (Finset.ext_iff.mp hEq hex.choose.1).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp hq'in with h | h
    · exact (huQ (h ▸ hex.choose.2)).elim
    · exact congrArg colU (Subtype.ext (Finset.mem_singleton.mp h))
  have hcol06_Ov : ∀ q ∈ ov, col06 {(f_ov q).2, q} = some (f_ov q).1 := by
    intro q hqOv
    have hpP : (f_ov q).2 ∈ P := (Finset.mem_filter.mp (hf_ov_props q hqOv).2).1
    have hqQ' : q ∈ Q' := (Finset.mem_filter.mp hqOv).1
    have hnot3 : ({(f_ov q).2, q} : Finset (Fin 13)) ∉ L3 := fun h => by
      have h3 := (Finset.mem_filter.mp h).2
      have hle := Finset.card_le_two (a := (f_ov q).2) (b := q)
      omega
    have hnotQ : ({(f_ov q).2, q} : Finset (Fin 13)) ∉ E2Q := fun h =>
      Finset.disjoint_left.mp hPQ hpP (hE2Q_subQ _ h (Finset.mem_insert_self _ _))
    have hnotU : ¬ ∃ q' : Q, ({(f_ov q).2, q} : Finset (Fin 13)) = {u, q'.1} := by
      rintro ⟨q', heq⟩
      have hpin : (f_ov q).2 ∈ ({u, q'.1} : Finset (Fin 13)) := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hpin with h | h
      · exact huP (h ▸ hpP)
      · exact Finset.disjoint_left.mp hPQ hpP (Finset.mem_singleton.mp h ▸ q'.2)
    have hex : ∃ q' ∈ ov, ({(f_ov q).2, q} : Finset (Fin 13)) = {(f_ov q').2, q'} := ⟨q, hqOv, rfl⟩
    simp only [col06, hnot3, hnotQ, ite_false, dif_neg hnotU, dif_pos hex]
    have hEq := hex.choose_spec.2
    have hq'Q' : hex.choose ∈ Q' := (Finset.mem_filter.mp hex.choose_spec.1).1
    have hq'in : hex.choose ∈ ({(f_ov q).2, q} : Finset (Fin 13)) :=
      (Finset.ext_iff.mp hEq hex.choose).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp hq'in with h | h
    · exact (Finset.disjoint_left.mp hPQ' hpP (h ▸ hq'Q')).elim
    · rw [Finset.mem_singleton.mp h]
  have hcol06_proper : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty →
      ∀ c : Fin 7, col06 a = some c → col06 b = some c → False := by
    have hMemCase : ∀ a ∈ L, ∀ c : Fin 7, col06 a = some c →
        (a ∈ L3 ∧ col3 a = c) ∨ (a ∈ E2Q ∧ colQ a = c) ∨
        (∃ q : Q, a = {u, q.1} ∧ colU q = c) ∨
        (∃ q ∈ ov, a = {(f_ov q).2, q} ∧ (f_ov q).1 = c) := by
      intro a _ c hc
      dsimp only [col06] at hc
      split_ifs at hc with h1 h2 h3 h4
      · exact Or.inl ⟨h1, Option.some.inj hc⟩
      · exact Or.inr (Or.inl ⟨h2, Option.some.inj hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3.choose, h3.choose_spec, Option.some.inj hc⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h4.choose, h4.choose_spec.1, h4.choose_spec.2, Option.some.inj hc⟩))
    have hCheck : ∀ a b : Finset (Fin 13), a ≠ b → (a ∩ b).Nonempty → ∀ c : Fin 7,
        ((a ∈ L3 ∧ col3 a = c) ∨ (a ∈ E2Q ∧ colQ a = c) ∨
          (∃ q : Q, a = {u, q.1} ∧ colU q = c) ∨
          (∃ q ∈ ov, a = {(f_ov q).2, q} ∧ (f_ov q).1 = c)) →
        ((b ∈ L3 ∧ col3 b = c) ∨ (b ∈ E2Q ∧ colQ b = c) ∨
          (∃ q : Q, b = {u, q.1} ∧ colU q = c) ∨
          (∃ q ∈ ov, b = {(f_ov q).2, q} ∧ (f_ov q).1 = c)) → False := by
      intro a b hne ⟨v, hv⟩ c ha hb
      have hva := (Finset.mem_inter.mp hv).1
      have hvb := (Finset.mem_inter.mp hv).2
      have hU_vs_LQ : ∀ (q : Q) (x : Finset (Fin 13)),
          colU q = c → v ∈ ({u, q.1} : Finset (Fin 13)) → v ∈ x →
          (x ∈ L3 ∧ col3 x = c) ∨ (x ∈ E2Q ∧ colQ x = c) → False := by
        intro q x hUq hvu hvx hx
        rcases Finset.mem_insert.mp hvu with rfl | hvq
        · rcases hx with ⟨hx3, _⟩ | ⟨hx2, _⟩
          · exact hL3noU x hx3 hvx
          · exact huQ (hE2Q_subQ x hx2 hvx)
        · rw [Finset.mem_singleton.mp hvq] at hvx
          have hfr := hcolU_mem q
          rw [hUq] at hfr
          have hnot := (Finset.mem_sdiff.mp hfr).2
          rcases hx with ⟨hx3, hxc⟩ | ⟨hx2, hxc⟩
          · exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx3, hvx⟩, hxc⟩))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx2, hvx⟩, hxc⟩))
      have hOv_vs_L3 : ∀ (q : Fin 13) (hqOv : q ∈ ov) (x : Finset (Fin 13)),
          (f_ov q).1 = c → v ∈ ({(f_ov q).2, q} : Finset (Fin 13)) → v ∈ x →
          x ∈ L3 → col3 x = c → False := by
        intro q hqOv x hOvc hvov hvx hx3 hxc
        obtain ⟨hfreeU, hfreeP⟩ := hf_ov_props q hqOv
        rw [hOvc] at hfreeU hfreeP
        rcases Finset.mem_insert.mp hvov with rfl | hvq
        · exact (Finset.mem_filter.mp hfreeP).2
            (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx3, hvx⟩, hxc⟩)
        · rw [Finset.mem_singleton.mp hvq] at hvx
          by_cases hqQ : q ∈ Q
          · simp only [freeAfterU, hqQ, dite_true] at hfreeU
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hfreeU).2).2
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx3, hvx⟩, hxc⟩))
          · have hqu : q = u := by
              rcases Finset.mem_insert.mp (Finset.mem_filter.mp hqOv).1 with h | h
              · exact h
              · exact (hqQ h).elim
            exact hL3noU x hx3 (hqu ▸ hvx)
      have hOv_vs_E2Q : ∀ (q : Fin 13) (hqOv : q ∈ ov) (x : Finset (Fin 13)),
          (f_ov q).1 = c → v ∈ ({(f_ov q).2, q} : Finset (Fin 13)) → v ∈ x →
          x ∈ E2Q → colQ x = c → False := by
        intro q hqOv x hOvc hvov hvx hx2 hxc
        obtain ⟨hfreeU, hfreeP⟩ := hf_ov_props q hqOv
        rw [hOvc] at hfreeU hfreeP
        rcases Finset.mem_insert.mp hvov with rfl | hvq
        · exact Finset.disjoint_left.mp hPQ (Finset.mem_filter.mp hfreeP).1 (hE2Q_subQ x hx2 hvx)
        · rw [Finset.mem_singleton.mp hvq] at hvx
          have hqQ : q ∈ Q := hE2Q_subQ x hx2 hvx
          simp only [freeAfterU, hqQ, dite_true] at hfreeU
          exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hfreeU).2).2
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx2, hvx⟩, hxc⟩))
      have hOv_vs_U : ∀ (q : Fin 13) (hqOv : q ∈ ov) (q' : Q),
          (f_ov q).1 = c → colU q' = c →
          v ∈ ({(f_ov q).2, q} : Finset (Fin 13)) → v ∈ ({u, q'.1} : Finset (Fin 13)) → False := by
        intro q hqOv q' hOvc hUc hvov hvu
        obtain ⟨hfreeU, hfreeP⟩ := hf_ov_props q hqOv
        rw [hOvc] at hfreeU hfreeP
        have hpP := (Finset.mem_filter.mp hfreeP).1
        rcases Finset.mem_insert.mp hvov with rfl | hvq
        · rcases Finset.mem_insert.mp hvu with h | h
          · exact huP (h ▸ hpP)
          · exact Finset.disjoint_left.mp hPQ hpP (Finset.mem_singleton.mp h ▸ q'.2)
        · rw [Finset.mem_singleton.mp hvq] at hvu
          rcases Finset.mem_insert.mp hvu with hqu | hqq'
          · simp only [freeAfterU, hqu, huQ, dite_false] at hfreeU
            exact (Finset.mem_sdiff.mp hfreeU).2 (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, hUc⟩)
          · have hqq' := Finset.mem_singleton.mp hqq'
            subst hqq'
            simp only [freeAfterU, q'.2, dite_true] at hfreeU
            exact (Finset.mem_erase.mp hfreeU).1 hUc.symm
      rcases ha with ⟨ha3, hac⟩ | ⟨ha2, hac⟩ | ⟨q₁, rfl, hq1c⟩ | ⟨q₁, hq1ov, rfl, hq1c⟩ <;>
        rcases hb with ⟨hb3, hbc⟩ | ⟨hb2, hbc⟩ | ⟨q₂, rfl, hq2c⟩ | ⟨q₂, hq2ov, rfl, hq2c⟩
      · exact hcol3_prop a ha3 b hb3 hne ⟨v, hv⟩ (hac.trans hbc.symm)
      · exact hcolQ_base b hb2 v hvb (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha3, hva⟩, hac.trans hbc.symm⟩)
      · exact hU_vs_LQ q₂ a hq2c hvb hva (Or.inl ⟨ha3, hac⟩)
      · exact hOv_vs_L3 q₂ hq2ov a hq2c hvb hva ha3 hac
      · exact hcolQ_base a ha2 v hva (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb3, hvb⟩, hbc.trans hac.symm⟩)
      · exact hcolQ_prop a ha2 b hb2 hne ⟨v, hv⟩ (hac.trans hbc.symm)
      · exact hU_vs_LQ q₂ a hq2c hvb hva (Or.inr ⟨ha2, hac⟩)
      · exact hOv_vs_E2Q q₂ hq2ov a hq2c hvb hva ha2 hac
      · exact hU_vs_LQ q₁ b hq1c hva hvb (Or.inl ⟨hb3, hbc⟩)
      · exact hU_vs_LQ q₁ b hq1c hva hvb (Or.inr ⟨hb2, hbc⟩)
      · have hq12 : q₁ = q₂ := hcolU_inj (hq1c.trans hq2c.symm)
        exact hne (by rw [hq12])
      · exact hOv_vs_U q₂ hq2ov q₁ hq2c hq1c hvb hva
      · exact hOv_vs_L3 q₁ hq1ov b hq1c hva hvb hb3 hbc
      · exact hOv_vs_E2Q q₁ hq1ov b hq1c hva hvb hb2 hbc
      · exact hOv_vs_U q₁ hq1ov q₂ hq1c hq2c hva hvb
      · have hq12 : q₁ ≠ q₂ := fun h => hne (by rw [h])
        have hp1P := (Finset.mem_filter.mp (hf_ov_props q₁ hq1ov).2).1
        have hp2P := (Finset.mem_filter.mp (hf_ov_props q₂ hq2ov).2).1
        have hq1Q' := (Finset.mem_filter.mp hq1ov).1
        have hq2Q' := (Finset.mem_filter.mp hq2ov).1
        rcases Finset.mem_insert.mp hva with rfl | hvq1 <;>
          rcases Finset.mem_insert.mp hvb with hp12 | hvq2
        · exact hq12 (hf_ov_inj hq1ov hq2ov (Prod.ext (hq1c.trans hq2c.symm) hp12))
        · exact Finset.disjoint_left.mp hPQ' hp1P (Finset.mem_singleton.mp hvq2 ▸ hq2Q')
        · exact Finset.disjoint_left.mp hPQ' hp2P (hp12 ▸ (Finset.mem_singleton.mp hvq1 ▸ hq1Q'))
        · exact hq12 ((Finset.mem_singleton.mp hvq1).symm.trans (Finset.mem_singleton.mp hvq2))
    intro a ha b hb hne hInt c hca hcb
    exact hCheck a b hne hInt c (hMemCase a ha c hca) (hMemCase b hb c hcb)
  -- Every block in L with col06 a = none corresponds to a unique (p, q) ∈ E_bip
  have hNoneBip : ∀ a ∈ L, col06 a = none → ∃ pq : E_bip, a = {pq.1.1, pq.1.2} := by
    intro a haL hnone
    have ha3 : a ∉ L3 := fun h => by rw [hcol06_L3 a h] at hnone; exact nomatch hnone
    have ha2 : a.card = 2 := by
      have := hsize a haL
      have hlt : ¬ 3 ≤ a.card := fun h => ha3 (Finset.mem_filter.mpr ⟨haL, h⟩)
      omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ha2
    have hxy_sub : ({x, y} : Finset (Fin 13)) ∈ L := haL
    have hPair : ∃ p ∈ P, ∃ q ∈ Q', ({x, y} : Finset (Fin 13)) = {p, q} := by
      rcases hPart x with hxu | hxP | hxQ <;> rcases hPart y with hyu | hyP | hyQ
      · exact (hxy (hxu.trans hyu.symm)).elim
      · exact ⟨y, hyP, u, Finset.mem_insert_self u Q, by rw [hxu, Finset.pair_comm]⟩
      · exfalso
        have := hcol06_U ⟨y, hyQ⟩
        rw [hxu, this] at hnone; exact nomatch hnone
      · exact ⟨x, hxP, u, Finset.mem_insert_self u Q, by rw [hyu]⟩
      · exfalso
        exact hNoP2 {x, y} haL (Finset.card_pair hxy) (fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hxP
          · rw [Finset.mem_singleton.mp hz]; exact hyP)
      · exact ⟨x, hxP, y, Finset.mem_insert_of_mem hyQ, rfl⟩
      · exfalso
        have := hcol06_U ⟨x, hxQ⟩
        rw [hyu, Finset.pair_comm x u, this] at hnone; exact nomatch hnone
      · exact ⟨y, hyP, x, Finset.mem_insert_of_mem hxQ, Finset.pair_comm _ _⟩
      · exfalso
        have hmemQ : ({x, y} : Finset (Fin 13)) ∈ E2Q := Finset.mem_filter.mpr ⟨haL, Finset.card_pair hxy,
          fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hxQ
            · rw [Finset.mem_singleton.mp hz]; exact hyQ⟩
        rw [hcol06_E2Q _ hmemQ] at hnone; exact nomatch hnone
    obtain ⟨p, hpP, q, hqQ', heq⟩ := hPair
    have hH : ({p, q} : Finset (Fin 13)) ∈ H_edges := by
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨haL, Finset.card_pair hxy,
        ⟨p, Finset.mem_inter.mpr ⟨heq ▸ Finset.mem_insert_self _ _, hpP⟩⟩,
        ⟨q, Finset.mem_inter.mpr ⟨heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hqQ'⟩⟩⟩
    have hNotOv : ¬ (q ∈ ov ∧ p = (f_ov q).2) := by
      rintro ⟨hqOv, rfl⟩
      rw [heq, hcol06_Ov q hqOv] at hnone
      exact nomatch hnone
    exact ⟨⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpP, hqQ'⟩, hH, hNotOv⟩⟩, heq⟩
  -- Define final coloring c : L → Fin 13
  let cFinal : L → Fin 13 := fun A =>
    match h : col06 A.1 with
    | some c => ⟨c.1, by omega⟩
    | none => ⟨(colBip (hNoneBip A.1 A.2 h).choose).1 + 7, by omega⟩
  refine ⟨cFinal, ?_⟩
  intro A B' hne hInt heq
  dsimp only [cFinal] at heq
  split at heq
  · rename_i cA hcA
    split at heq
    · rename_i cB hcB
      have hcc : cA = cB := Fin.ext (by simpa using congrArg Fin.val heq)
      exact hcol06_proper A.1 A.2 B'.1 B'.2 (fun h => hne (Subtype.ext h)) hInt cA hcA (hcc ▸ hcB)
    · rename_i hcB
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
  · rename_i hcA
    split at heq
    · rename_i cB hcB
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · rename_i hcB
      have hval := congrArg Fin.val heq
      dsimp only at hval
      let pqA := (hNoneBip A.1 A.2 hcA).choose
      let pqB := (hNoneBip B'.1 B'.2 hcB).choose
      have hEqA : A.1 = {pqA.1.1, pqA.1.2} := (hNoneBip A.1 A.2 hcA).choose_spec
      have hEqB : B'.1 = {pqB.1.1, pqB.1.2} := (hNoneBip B'.1 B'.2 hcB).choose_spec
      have hpqNe : pqA ≠ pqB := fun h => hne (Subtype.ext (hEqA.trans ((congrArg (fun x : E_bip => ({x.1.1, x.1.2} : Finset (Fin 13))) h).trans hEqB.symm)))
      have hcolEq : colBip pqA = colBip pqB := Fin.ext (by dsimp only [pqA, pqB]; omega)
      obtain ⟨v, hv⟩ := hInt
      have hvA := (Finset.mem_inter.mp hv).1
      have hvB := (Finset.mem_inter.mp hv).2
      rw [hEqA] at hvA
      rw [hEqB] at hvB
      have hpA := (Finset.mem_product.mp (Finset.mem_filter.mp pqA.2).1).1
      have hqA := (Finset.mem_product.mp (Finset.mem_filter.mp pqA.2).1).2
      have hpB := (Finset.mem_product.mp (Finset.mem_filter.mp pqB.2).1).1
      have hqB := (Finset.mem_product.mp (Finset.mem_filter.mp pqB.2).1).2
      rcases Finset.mem_insert.mp hvA with rfl | hvA' <;>
        rcases Finset.mem_insert.mp hvB with hvp | hvB'
      · exact hBipL_prop pqA pqB hpqNe hvp hcolEq
      · exact Finset.disjoint_left.mp hPQ' hpA (Finset.mem_singleton.mp hvB' ▸ hqB)
      · exact Finset.disjoint_left.mp hPQ' hpB (hvp ▸ (Finset.mem_singleton.mp hvA' ▸ hqA))
      · exact hBipR_prop pqA pqB hpqNe ((Finset.mem_singleton.mp hvA').symm.trans (Finset.mem_singleton.mp hvB')) hcolEq

end E19FanoH2Proof

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H2_R1.H2 := by
  intro L hsize hlin hcov _ hle5 hW12 u P Q eP B hu hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost h7col hnot2
  exact E19FanoH2Proof.solve_fano_h2 L hsize hlin hcov hle5 hW12 u P Q eP B hu hW hPQ hP7 hQ5
    hBL3 hBinj hBP hBQ hcost h7col hnot2
