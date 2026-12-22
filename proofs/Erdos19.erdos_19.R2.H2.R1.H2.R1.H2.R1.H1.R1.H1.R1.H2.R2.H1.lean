import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

/-!
Proof of hypothesis `H1` of reduction
`Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2` (Brooks' theorem
specialized to the intersection graph of a bounded-degree, clique-free family).
Credit: @emirhanbakir
-/

namespace E19BrooksProof

open Finset
open scoped Classical

private def Reach {α : Type*} (adj : α → α → Prop) (S : Finset α) (x y : α) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj u v) x y

private def Conn {α : Type*} (adj : α → α → Prop) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Reach adj S x y

private noncomputable def comp {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (S : Finset α) (x : α) : Finset α :=
  S.filter (fun y => Reach adj S x y)

private lemma reach_symm {α : Type*} {adj : α → α → Prop}
    (hsym : ∀ x y, adj x y → adj y x) {S : Finset α} {x y : α}
    (h : Reach adj S x y) : Reach adj S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hsym _ _ hstep.2.2⟩ ih

private lemma reach_mono {α : Type*} {adj : α → α → Prop} {S T : Finset α}
    (hST : S ⊆ T) {x y : α} (h : Reach adj S x y) : Reach adj T x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩

private lemma reach_step {α : Type*} {adj : α → α → Prop} {S : Finset α}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : adj x y) : Reach adj S x y :=
  Relation.ReflTransGen.single ⟨hx, hy, hxy⟩

private lemma conn_of_center {α : Type*} {adj : α → α → Prop}
    (hsym : ∀ x y, adj x y → adj y x) {S : Finset α} {c : α}
    (h : ∀ x ∈ S, Reach adj S x c) : Conn adj S := by
  intro x hx y hy
  exact (h x hx).trans (reach_symm hsym (h y hy))

private lemma exists_edge_out {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {S A : Finset α} (hConn : Conn adj S) (hAS : A ⊆ S)
    (hAne : A.Nonempty) (hBne : (S \ A).Nonempty) :
    ∃ a ∈ A, ∃ b ∈ S \ A, adj a b := by
  obtain ⟨x, hxA⟩ := hAne
  obtain ⟨y, hySA⟩ := hBne
  have hxy : Reach adj S x y := hConn x (hAS hxA) y (Finset.mem_sdiff.mp hySA).1
  by_contra hNo
  have hStay : ∀ z, Reach adj S x z → z ∈ A := by
    intro z hxz
    induction hxz with
    | refl => exact hxA
    | @tail u v _ hstep ih =>
      by_contra hvA
      exact hNo ⟨u, ih, v, Finset.mem_sdiff.mpr ⟨hstep.2.1, hvA⟩, hstep.2.2⟩
  exact (Finset.mem_sdiff.mp hySA).2 (hStay y hxy)

private lemma comp_closed {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {S : Finset α} {x u v : α} (hu : u ∈ comp adj S x) (hv : v ∈ S) (huv : adj u v) :
    v ∈ comp adj S x := by
  have hu' := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hv, hu'.2.tail ⟨hu'.1, hv, huv⟩⟩

private lemma reach_avoid_closed {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    (hsym : ∀ x y, adj x y → adj y x) {S B : Finset α} {c x y : α}
    (_hcS : c ∈ S) (hcB : c ∉ B)
    (hbd : ∀ u ∈ B, ∀ w ∈ S, adj u w → w ∈ B ∨ w = c)
    (_hxS : x ∈ S) (hxB : x ∉ B) (hyB : y ∉ B)
    (hxy : Reach adj S x y) :
    Reach adj (S \ B) x y := by
  have hInd : ∀ u, Reach adj S x u →
      (u ∉ B → Reach adj (S \ B) x u) ∧ (u ∈ B → Reach adj (S \ B) x c) := by
    intro u hxu
    induction hxu with
    | refl =>
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => (hxB h).elim⟩
    | @tail u w _ hstep ih =>
      by_cases huB : u ∈ B
      · have hxc : Reach adj (S \ B) x c := ih.2 huB
        rcases hbd u huB w hstep.2.1 hstep.2.2 with hwB | rfl
        · exact ⟨fun h => (h hwB).elim, fun _ => hxc⟩
        · exact ⟨fun _ => hxc, fun h => (hcB h).elim⟩
      · have hxu' : Reach adj (S \ B) x u := ih.1 huB
        by_cases hwB : w ∈ B
        · have huc : u = c := by
            rcases hbd w hwB u hstep.1 (hsym _ _ hstep.2.2) with hu' | huc
            · exact (huB hu').elim
            · exact huc
          subst huc
          exact ⟨fun h => (h hwB).elim, fun _ => hxu'⟩
        · refine ⟨fun _ => ?_, fun h => (hwB h).elim⟩
          exact hxu'.tail ⟨Finset.mem_sdiff.mpr ⟨hstep.1, huB⟩,
            Finset.mem_sdiff.mpr ⟨hstep.2.1, hwB⟩, hstep.2.2⟩
  exact (hInd y hxy).1 hyB

private lemma reach_inside_to_boundary {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {S B : Finset α} {c x : α}
    (hcB : c ∉ B)
    (hbd : ∀ u ∈ B, ∀ w ∈ S, adj u w → w ∈ B ∨ w = c)
    (hxB : x ∈ B) (hxc : Reach adj S x c) :
    Reach adj (insert c B) x c := by
  have hInd : ∀ u, Reach adj S x u →
      (u ∈ B ∧ Reach adj (insert c B) x u) ∨ Reach adj (insert c B) x c := by
    intro u hxu
    induction hxu with
    | refl => exact Or.inl ⟨hxB, Relation.ReflTransGen.refl⟩
    | @tail u w _ hstep ih =>
      rcases ih with ⟨huB, huR⟩ | hR
      · rcases hbd u huB w hstep.2.1 hstep.2.2 with hwB | hwc
        · exact Or.inl ⟨hwB, huR.tail
            ⟨Finset.mem_insert_of_mem huB, Finset.mem_insert_of_mem hwB, hstep.2.2⟩⟩
        · exact Or.inr (huR.tail
            ⟨Finset.mem_insert_of_mem huB, Finset.mem_insert_self c B, hwc ▸ hstep.2.2⟩)
      · exact Or.inr hR
  rcases hInd c hxc with ⟨hc', _⟩ | hR
  · exact (hcB hc').elim
  · exact hR

private lemma greedy_from_cherry {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (hsym : ∀ x y, adj x y → adj y x)
    (hirr : ∀ x, ¬ adj x x)
    (d : ℕ) (hd : 1 ≤ d)
    (V : Finset α) (hdeg : ∀ x ∈ V, (V.filter (adj x)).card ≤ d)
    (u center w : α) (huV : u ∈ V) (hcV : center ∈ V) (hwV : w ∈ V)
    (huw : u ≠ w) (hnuw : ¬ adj u w) (hcu : adj center u) (hcw : adj center w)
    (hConnW : Conn adj ((V.erase u).erase w)) :
    ∃ c : α → Fin d, ∀ x ∈ V, ∀ y ∈ V, adj x y → c x ≠ c y := by
  have hcu_ne : center ≠ u := fun h => hirr u (h ▸ hcu)
  have hcw_ne : center ≠ w := fun h => hirr w (h ▸ hcw)
  let W : Finset α := (V.erase u).erase w
  have hcW : center ∈ W :=
    Finset.mem_erase.mpr ⟨hcw_ne, Finset.mem_erase.mpr ⟨hcu_ne, hcV⟩⟩
  have hStep : ∀ k : ℕ, ∀ T : Finset α, T.card = k → T ⊆ W → center ∈ T → Conn adj T →
      ∀ c : α → Fin d, c u = ⟨0, hd⟩ → c w = ⟨0, hd⟩ →
      (∀ x ∈ V \ T, ∀ y ∈ V \ T, adj x y → c x ≠ c y) →
      ∃ c' : α → Fin d, ∀ x ∈ V, ∀ y ∈ V, adj x y → c' x ≠ c' y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro T hTk hTW hcT hConnT c hcu0 hcw0 hprop
      have hTV : T ⊆ V := hTW.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTW h)).2).1 rfl
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hTW h)).1 rfl
      by_cases hT1 : T.card = 1
      · have hTeq : T = {center} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rw [Finset.mem_singleton]
            by_contra hne
            have h2 : ({x, center} : Finset α).card ≤ T.card :=
              Finset.card_le_card (fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hx
                · rw [Finset.mem_singleton.mp hz]; exact hcT)
            rw [Finset.card_pair hne] at h2
            omega
          · simp [hT1]
        let N := V.filter (adj center)
        have huN : u ∈ N := Finset.mem_filter.mpr ⟨huV, hcu⟩
        have hwN : w ∈ N := Finset.mem_filter.mpr ⟨hwV, hcw⟩
        have hImgSub : N.image c ⊆ (N.erase u).image c := by
          intro col hcol
          obtain ⟨z, hzN, rfl⟩ := Finset.mem_image.mp hcol
          by_cases hzu : z = u
          · subst hzu
            refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨huw.symm, hwN⟩, ?_⟩
            rw [hcu0, hcw0]
          · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzu, hzN⟩, rfl⟩
        have hCardLt : (N.image c).card < d := by
          have h1 := (Finset.card_le_card hImgSub).trans Finset.card_image_le
          have h2 := Finset.card_erase_of_mem huN
          have h3 : N.card ≤ d := hdeg center hcV
          have hpos : 0 < N.card := Finset.card_pos.mpr ⟨u, huN⟩
          omega
        have hAvail : (Finset.univ \ N.image c).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨col, hcol⟩ := hAvail
        have hcolNot : col ∉ N.image c := (Finset.mem_sdiff.mp hcol).2
        refine ⟨Function.update c center col, ?_⟩
        intro x hx y hy hxy
        by_cases hxc : x = center
        · subst x
          have hyc : y ≠ center := fun h => hirr center (h ▸ hxy)
          rw [Function.update_self, Function.update_of_ne hyc]
          intro heq
          exact hcolNot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, heq.symm⟩)
        · by_cases hyc : y = center
          · subst y
            rw [Function.update_self, Function.update_of_ne hxc]
            intro heq
            exact hcolNot (Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨hx, hsym _ _ hxy⟩, heq⟩)
          · rw [Function.update_of_ne hxc, Function.update_of_ne hyc]
            have hxVT : x ∈ V \ T := Finset.mem_sdiff.mpr ⟨hx, by rw [hTeq]; simp [hxc]⟩
            have hyVT : y ∈ V \ T := Finset.mem_sdiff.mpr ⟨hy, by rw [hTeq]; simp [hyc]⟩
            exact hprop x hxVT y hyVT hxy
      · have hTge2 : 2 ≤ T.card := by
          have : 0 < T.card := Finset.card_pos.mpr ⟨center, hcT⟩
          omega
        let F := T.powerset.filter (fun A => center ∈ A ∧ A.card < T.card ∧ Conn adj A)
        have hFne : F.Nonempty := by
          refine ⟨{center}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
            Finset.mem_singleton_self _, by simp; omega, ?_⟩⟩
          · intro z hz; rw [Finset.mem_singleton.mp hz]; exact hcT
          · intro a ha b hb
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
            exact Relation.ReflTransGen.refl
        obtain ⟨A, hAF, hAmax⟩ := Finset.exists_max_image F Finset.card hFne
        have hAprop := Finset.mem_filter.mp hAF
        have hAT : A ⊆ T := Finset.mem_powerset.mp hAprop.1
        have hcA : center ∈ A := hAprop.2.1
        have hAlt : A.card < T.card := hAprop.2.2.1
        have hConnA : Conn adj A := hAprop.2.2.2
        have hAcard : A.card = T.card - 1 := by
          by_contra hne
          have hlt1 : A.card + 1 < T.card := by omega
          have hTAne : (T \ A).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAT]
            omega
          obtain ⟨a, haA, z, hzTA, haz⟩ := exists_edge_out hConnT hAT ⟨center, hcA⟩ hTAne
          have hzT : z ∈ T := (Finset.mem_sdiff.mp hzTA).1
          have hzA : z ∉ A := (Finset.mem_sdiff.mp hzTA).2
          have hInsConn : Conn adj (insert z A) := by
            apply conn_of_center hsym (c := a)
            intro q hq
            rcases Finset.mem_insert.mp hq with hqz | hqA
            · subst q
              exact reach_step (Finset.mem_insert_self z A)
                (Finset.mem_insert_of_mem haA) (hsym _ _ haz)
            · exact reach_mono (Finset.subset_insert z A) (hConnA q hqA a haA)
          have hInsF : insert z A ∈ F := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
              Finset.mem_insert_of_mem hcA, ?_, hInsConn⟩
            · intro q hq
              rcases Finset.mem_insert.mp hq with rfl | hqA
              · exact hzT
              · exact hAT hqA
            · rw [Finset.card_insert_of_notMem hzA]; omega
          have hle := hAmax (insert z A) hInsF
          rw [Finset.card_insert_of_notMem hzA] at hle
          omega
        have hTA1 : (T \ A).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAT]
          omega
        obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hTA1
        have hxTA : x ∈ T \ A := hxEq ▸ Finset.mem_singleton_self x
        have hxT : x ∈ T := (Finset.mem_sdiff.mp hxTA).1
        have hxA : x ∉ A := (Finset.mem_sdiff.mp hxTA).2
        have hxV : x ∈ V := hTV hxT
        have hAeq : A = T.erase x := by
          apply Finset.Subset.antisymm
          · intro q hq; exact Finset.mem_erase.mpr ⟨fun h => hxA (h ▸ hq), hAT hq⟩
          · intro q hq
            by_contra hqA
            have hqTA : q ∈ T \ A := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hq).2, hqA⟩
            rw [hxEq, Finset.mem_singleton] at hqTA
            exact (Finset.mem_erase.mp hq).1 hqTA
        obtain ⟨y, hyA, z, hzTA, hyz⟩ :=
          exists_edge_out hConnT hAT ⟨center, hcA⟩ ⟨x, hxTA⟩
        have hzx : z = x := by rw [hxEq, Finset.mem_singleton] at hzTA; exact hzTA
        subst z
        have hxy : adj x y := hsym _ _ hyz
        have hyT : y ∈ T := hAT hyA
        have hyV : y ∈ V := hTV hyT
        let used := ((V \ T).filter (adj x)).image c
        have hSubN : (V \ T).filter (adj x) ⊆ (V.filter (adj x)).erase y := by
          intro q hq
          have hq' := Finset.mem_filter.mp hq
          have hqV := (Finset.mem_sdiff.mp hq'.1).1
          have hqT := (Finset.mem_sdiff.mp hq'.1).2
          exact Finset.mem_erase.mpr ⟨fun h => hqT (h ▸ hyT), Finset.mem_filter.mpr ⟨hqV, hq'.2⟩⟩
        have hUsedLt : used.card < d := by
          have h1 : used.card ≤ ((V.filter (adj x)).erase y).card :=
            Finset.card_image_le.trans (Finset.card_le_card hSubN)
          have hyN : y ∈ V.filter (adj x) := Finset.mem_filter.mpr ⟨hyV, hxy⟩
          have h2 := Finset.card_erase_of_mem hyN
          have h3 := hdeg x hxV
          have hpos : 0 < (V.filter (adj x)).card := Finset.card_pos.mpr ⟨y, hyN⟩
          omega
        have hAvail : (Finset.univ \ used).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨col, hcol⟩ := hAvail
        have hcolNot : col ∉ used := (Finset.mem_sdiff.mp hcol).2
        let c1 := Function.update c x col
        have hux : u ≠ x := fun h => huT (h ▸ hxT)
        have hwx : w ≠ x := fun h => hwT (h ▸ hxT)
        have hSdiffEq : V \ A = insert x (V \ T) := by
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert, hAeq, Finset.mem_erase]
          constructor
          · rintro ⟨hqV, hqn⟩
            by_cases hqx : q = x
            · exact Or.inl hqx
            · exact Or.inr ⟨hqV, fun hqT => hqn ⟨hqx, hqT⟩⟩
          · rintro (rfl | ⟨hqV, hqT⟩)
            · exact ⟨hxV, fun h => h.1 rfl⟩
            · exact ⟨hqV, fun h => hqT h.2⟩
        apply ih A.card (by omega) A rfl (hAT.trans hTW) hcA hConnA c1
          (by simp [c1, hux, hcu0]) (by simp [c1, hwx, hcw0])
        intro a ha b hb hab
        rw [hSdiffEq] at ha hb
        rcases Finset.mem_insert.mp ha with hax | ha' <;>
          rcases Finset.mem_insert.mp hb with hbx | hb'
        · subst a; subst b; exact (hirr x hab).elim
        · subst a
          have hbx' : b ≠ x := fun h => (Finset.mem_sdiff.mp hb').2 (h ▸ hxT)
          simp only [c1, Function.update_self, Function.update_of_ne hbx']
          intro heq
          exact hcolNot (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb', hab⟩, heq.symm⟩)
        · subst b
          have hax' : a ≠ x := fun h => (Finset.mem_sdiff.mp ha').2 (h ▸ hxT)
          simp only [c1, Function.update_self, Function.update_of_ne hax']
          intro heq
          exact hcolNot (Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨ha', hsym _ _ hab⟩, heq⟩)
        · have hax' : a ≠ x := fun h => (Finset.mem_sdiff.mp ha').2 (h ▸ hxT)
          have hbx' : b ≠ x := fun h => (Finset.mem_sdiff.mp hb').2 (h ▸ hxT)
          simp only [c1, Function.update_of_ne hax', Function.update_of_ne hbx']
          exact hprop a ha' b hb' hab
  apply hStep W.card W rfl (Finset.Subset.refl W) hcW hConnW (fun _ => ⟨0, hd⟩) rfl rfl
  intro x hx y hy hxy
  have hSub : V \ W ⊆ {u, w} := by
    intro z hz
    have hzV := (Finset.mem_sdiff.mp hz).1
    have hzW := (Finset.mem_sdiff.mp hz).2
    by_cases hzw : z = w
    · simp [hzw]
    · by_cases hzu : z = u
      · simp [hzu]
      · exact (hzW (Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hzV⟩⟩)).elim
  have hx' := hSub hx
  have hy' := hSub hy
  rcases Finset.mem_insert.mp hx' with hxu | hx' <;>
    rcases Finset.mem_insert.mp hy' with hyu | hy'
  · rw [hxu, hyu] at hxy; exact (hirr u hxy).elim
  · rw [hxu, Finset.mem_singleton.mp hy'] at hxy; exact (hnuw hxy).elim
  · rw [Finset.mem_singleton.mp hx', hyu] at hxy; exact (hnuw (hsym _ _ hxy)).elim
  · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
    exact (hirr w hxy).elim

private theorem brooks_finset {α : Type*} [DecidableEq α]
    (adj : α → α → Prop)
    (hsym : ∀ x y, adj x y → adj y x)
    (hirr : ∀ x, ¬ adj x x)
    (d : ℕ) (hd : 3 ≤ d) :
    ∀ k : ℕ, ∀ V : Finset α, V.card = k →
      (∀ x ∈ V, (V.filter (adj x)).card ≤ d) →
      (∀ C ⊆ V, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y) → C.card ≤ d) →
      ∃ c : α → Fin d, ∀ x ∈ V, ∀ y ∈ V, adj x y → c x ≠ c y := by
  have hd1 : 1 ≤ d := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V hVk hdeg hcliq
    have hSubDeg : ∀ U ⊆ V, ∀ x ∈ U, (U.filter (adj x)).card ≤ d := fun U hUV x hx =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hUV)).trans (hdeg x (hUV hx))
    have hSubCliq : ∀ U ⊆ V, ∀ C ⊆ U, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y) → C.card ≤ d :=
      fun _ hUV C hCU => hcliq C (hCU.trans hUV)
    by_cases hEmpty : V = ∅
    · refine ⟨fun _ => ⟨0, hd1⟩, fun x hx => (hEmpty ▸ hx |> Finset.notMem_empty _).elim⟩
    have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    by_cases hLow : ∃ r ∈ V, (V.filter (adj r)).card < d
    · obtain ⟨r, hrV, hrLt⟩ := hLow
      let U := V.erase r
      have hUV : U ⊆ V := Finset.erase_subset r V
      have hUlt : U.card < k := by rw [Finset.card_erase_of_mem hrV, hVk]; have := Finset.card_pos.mpr hVne; omega
      obtain ⟨c, hc⟩ := ih U.card hUlt U rfl (hSubDeg U hUV) (hSubCliq U hUV)
      let used := (V.filter (adj r)).image c
      have hUsedLt : used.card < d := Finset.card_image_le.trans_lt hrLt
      have hAvail : (Finset.univ \ used).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, hcol⟩ := hAvail
      have hcolNot : col ∉ used := (Finset.mem_sdiff.mp hcol).2
      refine ⟨Function.update c r col, ?_⟩
      intro x hx y hy hxy
      by_cases hxr : x = r
      · subst x
        have hyr : y ≠ r := fun h => hirr r (h ▸ hxy)
        rw [Function.update_self, Function.update_of_ne hyr]
        intro heq
        exact hcolNot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, heq.symm⟩)
      · by_cases hyr : y = r
        · subst y
          rw [Function.update_self, Function.update_of_ne hxr]
          intro heq
          exact hcolNot (Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨hx, hsym _ _ hxy⟩, heq⟩)
        · rw [Function.update_of_ne hxr, Function.update_of_ne hyr]
          exact hc x (Finset.mem_erase.mpr ⟨hxr, hx⟩) y (Finset.mem_erase.mpr ⟨hyr, hy⟩) hxy
    have hReg : ∀ x ∈ V, (V.filter (adj x)).card = d := by
      intro x hx
      have hle := hdeg x hx
      have hge : ¬ (V.filter (adj x)).card < d := fun h => hLow ⟨x, hx, h⟩
      omega
    by_cases hConn : Conn adj V
    · by_cases hCut : ∃ v ∈ V, ¬ Conn adj (V.erase v)
      · obtain ⟨v, hvV, hnc⟩ := hCut
        have hEvNe : (V.erase v).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem hvV]
          have h1 := Finset.card_le_card (Finset.filter_subset (adj v) V)
          rw [hReg v hvV] at h1
          omega
        obtain ⟨x0, hx0⟩ := hEvNe
        let A := comp adj (V.erase v) x0
        have hx0A : x0 ∈ A := Finset.mem_filter.mpr ⟨hx0, Relation.ReflTransGen.refl⟩
        have hAEv : A ⊆ V.erase v := Finset.filter_subset _ _
        have hAV : A ⊆ V := hAEv.trans (Finset.erase_subset v V)
        have hvA : v ∉ A := fun h => (Finset.mem_erase.mp (hAEv h)).1 rfl
        have hOtherNe : (V.erase v \ A).Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty] at hEmp
          apply hnc
          apply conn_of_center hsym (c := x0)
          intro z hz
          have hzA : z ∈ A := by
            by_contra hz'
            have : z ∈ V.erase v \ A := Finset.mem_sdiff.mpr ⟨hz, hz'⟩
            rw [hEmp] at this
            exact Finset.notMem_empty _ this
          exact reach_symm hsym (Finset.mem_filter.mp hzA).2
        obtain ⟨y0, hy0⟩ := hOtherNe
        have hy0Ev := (Finset.mem_sdiff.mp hy0).1
        have hy0A := (Finset.mem_sdiff.mp hy0).2
        have hy0V := (Finset.mem_erase.mp hy0Ev).2
        have hy0v := (Finset.mem_erase.mp hy0Ev).1
        let V1 := insert v A
        let V2 := V \ A
        have hV1sub : V1 ⊆ V := Finset.insert_subset_iff.mpr ⟨hvV, hAV⟩
        have hV2sub : V2 ⊆ V := Finset.sdiff_subset
        have hV1lt : V1.card < k := by
          have hy0V1 : y0 ∉ V1 := by
            intro h; rcases Finset.mem_insert.mp h with rfl | h
            · exact hy0v rfl
            · exact hy0A h
          have hle := Finset.card_le_card (show V1 ⊆ V.erase y0 from
            fun z hz => Finset.mem_erase.mpr ⟨fun h => hy0V1 (h ▸ hz), hV1sub hz⟩)
          rw [Finset.card_erase_of_mem hy0V, hVk] at hle
          have := Finset.card_pos.mpr hVne
          omega
        have hV2lt : V2.card < k := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAV, hVk]
          have := Finset.card_pos.mpr ⟨x0, hx0A⟩
          omega
        obtain ⟨c1, hc1⟩ := ih V1.card hV1lt V1 rfl (hSubDeg V1 hV1sub) (hSubCliq V1 hV1sub)
        obtain ⟨c2, hc2⟩ := ih V2.card hV2lt V2 rfl (hSubDeg V2 hV2sub) (hSubCliq V2 hV2sub)
        let σ := Equiv.swap (c2 v) (c1 v)
        refine ⟨fun z => if z ∈ A then c1 z else σ (c2 z), ?_⟩
        intro a ha b hb hab
        by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
        · simp only [haA, hbA, ite_true]
          exact hc1 a (Finset.mem_insert_of_mem haA) b (Finset.mem_insert_of_mem hbA) hab
        · simp only [haA, hbA, ite_true, ite_false]
          have hbv : b = v := by
            by_contra hne
            exact hbA (comp_closed haA (Finset.mem_erase.mpr ⟨hne, hb⟩) hab)
          subst b
          simp only [σ, Equiv.swap_apply_left]
          exact hc1 a (Finset.mem_insert_of_mem haA) v (Finset.mem_insert_self v A) hab
        · simp only [haA, hbA, ite_true, ite_false]
          have hav : a = v := by
            by_contra hne
            exact haA (comp_closed hbA (Finset.mem_erase.mpr ⟨hne, ha⟩) (hsym _ _ hab))
          subst a
          simp only [σ, Equiv.swap_apply_left]
          exact hc1 v (Finset.mem_insert_self v A) b (Finset.mem_insert_of_mem hbA) hab
        · simp only [haA, hbA, ite_false]
          exact σ.injective.ne (hc2 a (Finset.mem_sdiff.mpr ⟨ha, haA⟩)
            b (Finset.mem_sdiff.mpr ⟨hb, hbA⟩) hab)
      · have h2Conn : ∀ v ∈ V, Conn adj (V.erase v) := by
          intro v hv; by_contra h; exact hCut ⟨v, hv, h⟩
        have hNotComplete : ∃ v ∈ V, ∃ y ∈ V, v ≠ y ∧ ¬ adj v y := by
          by_contra hAll
          have hCliqV : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj x y := by
            intro x hx y hy hxy
            by_contra hna
            exact hAll ⟨x, hx, y, hy, hxy, hna⟩
          have hVle : V.card ≤ d := hcliq V (Finset.Subset.refl V) hCliqV
          obtain ⟨x, hxV⟩ := hVne
          have hFsub : V.filter (adj x) ⊆ V.erase x := fun z hz =>
            Finset.mem_erase.mpr ⟨fun h => hirr x (h ▸ (Finset.mem_filter.mp hz).2),
              (Finset.mem_filter.mp hz).1⟩
          have hle := Finset.card_le_card hFsub
          rw [hReg x hxV, Finset.card_erase_of_mem hxV] at hle
          omega
        obtain ⟨v, hvV, y0, hy0V, hvy0, hnv0⟩ := hNotComplete
        let W := V.erase v
        have hConnW : Conn adj W := h2Conn v hvV
        by_cases hW2 : ∀ z ∈ W, Conn adj (W.erase z)
        · let N := V.filter (adj v)
          have hNW : N ⊆ W := fun z hz =>
            Finset.mem_erase.mpr ⟨fun h => hirr v (h ▸ (Finset.mem_filter.mp hz).2),
              (Finset.mem_filter.mp hz).1⟩
          have hNne : N.Nonempty := by
            apply Finset.card_pos.mp; rw [hReg v hvV]; omega
          have hWNne : (W \ N).Nonempty :=
            ⟨y0, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvy0.symm, hy0V⟩,
              fun h => hnv0 (Finset.mem_filter.mp h).2⟩⟩
          obtain ⟨u, huN, y, hyWN, huy⟩ := exists_edge_out hConnW hNW hNne hWNne
          have huV : u ∈ V := (Finset.mem_filter.mp huN).1
          have hvu : adj v u := (Finset.mem_filter.mp huN).2
          have hyW : y ∈ W := (Finset.mem_sdiff.mp hyWN).1
          have hyV : y ∈ V := (Finset.mem_erase.mp hyW).2
          have hvy : v ≠ y := (Finset.mem_erase.mp hyW).1.symm
          have hnvy : ¬ adj v y := fun h => (Finset.mem_sdiff.mp hyWN).2 (Finset.mem_filter.mpr ⟨hyV, h⟩)
          exact greedy_from_cherry adj hsym hirr d hd1 V hdeg v u y hvV huV hyV
            hvy hnvy (hsym _ _ hvu) huy (hW2 y hyW)
        · push Not at hW2
          obtain ⟨c0, hc0W, hnc0⟩ := hW2
          let IsLeafCut (c : α) (B : Finset α) : Prop :=
            c ∈ W ∧ B ⊆ W.erase c ∧ B.Nonempty ∧ (W.erase c \ B).Nonempty ∧
            ∀ a ∈ B, ∀ b ∈ W.erase c, adj a b → b ∈ B
          have hCompCut : ∀ c ∈ W, ∀ x ∈ W.erase c, ¬ Conn adj (W.erase c) →
              (W.erase c \ comp adj (W.erase c) x).Nonempty →
              IsLeafCut c (comp adj (W.erase c) x) := by
            intro c hcW x hx _ hRem
            refine ⟨hcW, Finset.filter_subset _ _,
              ⟨x, Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩⟩, hRem, ?_⟩
            intro a ha b hb hab
            exact comp_closed ha hb hab
          have hExists1 : ∃ p : α × Finset α, IsLeafCut p.1 p.2 := by
            have hWeNe : (W.erase c0).Nonempty := by
              by_contra hE
              rw [Finset.not_nonempty_iff_eq_empty] at hE
              apply hnc0; intro a ha; rw [hE] at ha; exact (Finset.notMem_empty _ ha).elim
            obtain ⟨x, hx⟩ := hWeNe
            have hRem : (W.erase c0 \ comp adj (W.erase c0) x).Nonempty := by
              by_contra hE
              rw [Finset.not_nonempty_iff_eq_empty] at hE
              apply hnc0
              apply conn_of_center hsym (c := x)
              intro z hz
              have hzC : z ∈ comp adj (W.erase c0) x := by
                by_contra hzn
                have : z ∈ W.erase c0 \ comp adj (W.erase c0) x := Finset.mem_sdiff.mpr ⟨hz, hzn⟩
                rw [hE] at this; exact Finset.notMem_empty _ this
              exact reach_symm hsym (Finset.mem_filter.mp hzC).2
            exact ⟨(c0, comp adj (W.erase c0) x), hCompCut c0 hc0W x hx hnc0 hRem⟩
          let AllPairs := (W ×ˢ W.powerset).filter (fun p => IsLeafCut p.1 p.2)
          have hAllNe : AllPairs.Nonempty := by
            obtain ⟨⟨c, B⟩, hLC⟩ := hExists1
            exact ⟨(c, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hLC.1, Finset.mem_powerset.mpr (hLC.2.1.trans (Finset.erase_subset _ _))⟩, hLC⟩⟩
          obtain ⟨⟨c1, B1⟩, h1Mem, h1Min⟩ := Finset.exists_min_image AllPairs (fun p => p.2.card) hAllNe
          have hLC1 : IsLeafCut c1 B1 := (Finset.mem_filter.mp h1Mem).2
          have hc1W : c1 ∈ W := hLC1.1
          have hB1sub : B1 ⊆ W.erase c1 := hLC1.2.1
          have hB1W : B1 ⊆ W := hB1sub.trans (Finset.erase_subset _ _)
          have hc1B1 : c1 ∉ B1 := fun h => (Finset.mem_erase.mp (hB1sub h)).1 rfl
          have hB1ne : B1.Nonempty := hLC1.2.2.1
          let R := W.erase c1 \ B1
          have hRne : R.Nonempty := hLC1.2.2.2.1
          have hB1cl : ∀ a ∈ B1, ∀ b ∈ W.erase c1, adj a b → b ∈ B1 := hLC1.2.2.2.2
          have hB1bd : ∀ a ∈ B1, ∀ b ∈ W, adj a b → b ∈ B1 ∨ b = c1 := by
            intro a ha b hb hab
            by_cases hbc : b = c1
            · exact Or.inr hbc
            · exact Or.inl (hB1cl a ha b (Finset.mem_erase.mpr ⟨hbc, hb⟩) hab)
          let RPairs := AllPairs.filter (fun p => p.2 ⊆ R)
          have hRNe : RPairs.Nonempty := by
            obtain ⟨xR, hxR⟩ := hRne
            have hxR_Wc : xR ∈ W.erase c1 := (Finset.mem_sdiff.mp hxR).1
            let C := comp adj (W.erase c1) xR
            have hCR : C ⊆ R := by
              intro z hz
              have hzWc := (Finset.mem_filter.mp hz).1
              refine Finset.mem_sdiff.mpr ⟨hzWc, ?_⟩
              intro hzB1
              have hBack : Reach adj (W.erase c1) z xR := reach_symm hsym (Finset.mem_filter.mp hz).2
              have hStay : ∀ q, Reach adj (W.erase c1) z q → q ∈ B1 := by
                intro q hzq
                induction hzq with
                | refl => exact hzB1
                | @tail a b _ hstep ih => exact hB1cl a ih b hstep.2.1 hstep.2.2
              exact (Finset.mem_sdiff.mp hxR).2 (hStay xR hBack)
            have hRemC : (W.erase c1 \ C).Nonempty := by
              obtain ⟨b1, hb1⟩ := hB1ne
              exact ⟨b1, Finset.mem_sdiff.mpr ⟨hB1sub hb1, fun h => (Finset.mem_sdiff.mp (hCR h)).2 hb1⟩⟩
            have hLCC : IsLeafCut c1 C :=
              ⟨hc1W, Finset.filter_subset _ _,
               ⟨xR, Finset.mem_filter.mpr ⟨hxR_Wc, Relation.ReflTransGen.refl⟩⟩,
               hRemC, fun a ha b hb hab => comp_closed ha hb hab⟩
            exact ⟨(c1, C), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hc1W, Finset.mem_powerset.mpr (hLCC.2.1.trans (Finset.erase_subset _ _))⟩, hLCC⟩, hCR⟩⟩
          obtain ⟨⟨c2, B2⟩, h2Mem, h2Min⟩ := Finset.exists_min_image RPairs (fun p => p.2.card) hRNe
          have hLC2 : IsLeafCut c2 B2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2Mem).1).2
          have hB2R : B2 ⊆ R := (Finset.mem_filter.mp h2Mem).2
          have hc2W : c2 ∈ W := hLC2.1
          have hB2sub : B2 ⊆ W.erase c2 := hLC2.2.1
          have hB2W : B2 ⊆ W := hB2sub.trans (Finset.erase_subset _ _)
          have hc2B2 : c2 ∉ B2 := fun h => (Finset.mem_erase.mp (hB2sub h)).1 rfl
          have hB2ne : B2.Nonempty := hLC2.2.2.1
          have hB2cl : ∀ a ∈ B2, ∀ b ∈ W.erase c2, adj a b → b ∈ B2 := hLC2.2.2.2.2
          have hB2bd : ∀ a ∈ B2, ∀ b ∈ W, adj a b → b ∈ B2 ∨ b = c2 := by
            intro a ha b hb hab
            by_cases hbc : b = c2
            · exact Or.inr hbc
            · exact Or.inl (hB2cl a ha b (Finset.mem_erase.mpr ⟨hbc, hb⟩) hab)
          have hB1B2disj : Disjoint B1 B2 := Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (Finset.mem_sdiff.mp (hB2R hz2)).2 hz1
          have hc1B2 : c1 ∉ B2 := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB2R h)).1).1 rfl
          have hc2B1 : c2 ∉ B1 := by
            intro hc2in
            have hRem2 : (W \ B2).Nonempty := ⟨c2, Finset.mem_sdiff.mpr ⟨hc2W, hc2B2⟩⟩
            obtain ⟨a, haB2, b, hbWB2, hab⟩ := exists_edge_out hConnW hB2W hB2ne hRem2
            have hbc2 : b = c2 := by
              rcases hB2bd a haB2 b (Finset.mem_sdiff.mp hbWB2).1 hab with hb2 | hbc
              · exact ((Finset.mem_sdiff.mp hbWB2).2 hb2).elim
              · exact hbc
            subst b
            have haWc1 : a ∈ W.erase c1 := (Finset.mem_sdiff.mp (hB2R haB2)).1
            have haB1 : a ∈ B1 := hB1cl c2 hc2in a haWc1 (hsym _ _ hab)
            exact (Finset.mem_sdiff.mp (hB2R haB2)).2 haB1
          have hClaim1 : ∀ u ∈ B1, ∀ x ∈ B1.erase u, Reach adj (insert c1 (B1.erase u)) x c1 := by
            intro u huB1 x hx
            have huW : u ∈ W := hB1W huB1
            have hc1Eu : c1 ∈ W.erase u := Finset.mem_erase.mpr ⟨fun h => hc1B1 (h ▸ huB1), hc1W⟩
            have hbd' : ∀ a ∈ B1.erase u, ∀ b ∈ W.erase u, adj a b → b ∈ B1.erase u ∨ b = c1 := by
              intro a ha b hb hab
              rcases hB1bd a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab with hb1 | hbc
              · exact Or.inl (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, hb1⟩)
              · exact Or.inr hbc
            have hReachW : Reach adj (W.erase u) x c1 := by
              by_contra hnr
              let C := comp adj (W.erase u) x
              have hCsub : C ⊆ B1.erase u := by
                intro z hz
                have hzR := (Finset.mem_filter.mp hz).2
                have hStay : ∀ q, Reach adj (W.erase u) x q → q ∈ B1.erase u := by
                  intro q hxq
                  induction hxq with
                  | refl => exact hx
                  | @tail a b hab_r hstep ih =>
                    rcases hbd' a ih b hstep.2.1 hstep.2.2 with hb' | rfl
                    · exact hb'
                    · exact (hnr (hab_r.tail hstep)).elim
                exact hStay z hzR
              have hRemC : (W.erase u \ C).Nonempty :=
                ⟨c1, Finset.mem_sdiff.mpr ⟨hc1Eu, fun h => hnr (Finset.mem_filter.mp h).2⟩⟩
              have hLCC : IsLeafCut u C :=
                ⟨huW, Finset.filter_subset _ _,
                 ⟨x, Finset.mem_filter.mpr ⟨(hB1W (Finset.mem_erase.mp hx).2) |> fun hxW =>
                   Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hxW⟩, Relation.ReflTransGen.refl⟩⟩,
                 hRemC, fun a ha b hb hab => comp_closed ha hb hab⟩
              have hCMem : (u, C) ∈ AllPairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨huW, Finset.mem_powerset.mpr (hLCC.2.1.trans (Finset.erase_subset _ _))⟩, hLCC⟩
              have hle := h1Min (u, C) hCMem
              dsimp only at hle
              have hlt : C.card < B1.card :=
                (Finset.card_le_card hCsub).trans_lt (by rw [Finset.card_erase_of_mem huB1]; have := Finset.card_pos.mpr hB1ne; omega)
              omega
            exact reach_inside_to_boundary (fun h => hc1B1 (Finset.mem_erase.mp h).2) hbd' hx hReachW
          have hClaim2 : ∀ w ∈ B2, ∀ x ∈ B2.erase w, Reach adj (insert c2 (B2.erase w)) x c2 := by
            intro w hwB2 x hx
            have hwW : w ∈ W := hB2W hwB2
            have hc2Ew : c2 ∈ W.erase w := Finset.mem_erase.mpr ⟨fun h => hc2B2 (h ▸ hwB2), hc2W⟩
            have hbd' : ∀ a ∈ B2.erase w, ∀ b ∈ W.erase w, adj a b → b ∈ B2.erase w ∨ b = c2 := by
              intro a ha b hb hab
              rcases hB2bd a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab with hb2 | hbc
              · exact Or.inl (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, hb2⟩)
              · exact Or.inr hbc
            have hReachW : Reach adj (W.erase w) x c2 := by
              by_contra hnr
              let C := comp adj (W.erase w) x
              have hCsub : C ⊆ B2.erase w := by
                intro z hz
                have hzR := (Finset.mem_filter.mp hz).2
                have hStay : ∀ q, Reach adj (W.erase w) x q → q ∈ B2.erase w := by
                  intro q hxq
                  induction hxq with
                  | refl => exact hx
                  | @tail a b hab_r hstep ih =>
                    rcases hbd' a ih b hstep.2.1 hstep.2.2 with hb' | rfl
                    · exact hb'
                    · exact (hnr (hab_r.tail hstep)).elim
                exact hStay z hzR
              have hRemC : (W.erase w \ C).Nonempty :=
                ⟨c2, Finset.mem_sdiff.mpr ⟨hc2Ew, fun h => hnr (Finset.mem_filter.mp h).2⟩⟩
              have hLCC : IsLeafCut w C :=
                ⟨hwW, Finset.filter_subset _ _,
                 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                   ⟨(Finset.mem_erase.mp hx).1, hB2W (Finset.mem_erase.mp hx).2⟩,
                   Relation.ReflTransGen.refl⟩⟩,
                 hRemC, fun a ha b hb hab => comp_closed ha hb hab⟩
              have hCMem : (w, C) ∈ RPairs := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr
                  ⟨hwW, Finset.mem_powerset.mpr (hLCC.2.1.trans (Finset.erase_subset _ _))⟩, hLCC⟩,
                hCsub.trans ((Finset.erase_subset _ _).trans hB2R)⟩
              have hle := h2Min (w, C) hCMem
              dsimp only at hle
              have hlt : C.card < B2.card :=
                (Finset.card_le_card hCsub).trans_lt (by rw [Finset.card_erase_of_mem hwB2]; have := Finset.card_pos.mpr hB2ne; omega)
              omega
            exact reach_inside_to_boundary (fun h => hc2B2 (Finset.mem_erase.mp h).2) hbd' hx hReachW
          have hEdgeV : ∀ (c : α) (B : Finset α), c ∈ W → B ⊆ W.erase c → B.Nonempty →
              (∀ a ∈ B, ∀ b ∈ W.erase c, adj a b → b ∈ B) → ∃ u ∈ B, adj v u := by
            intro c B hcW hBsub hBne hBcl
            have hcV : c ∈ V := (Finset.mem_erase.mp hcW).2
            have hcv : c ≠ v := (Finset.mem_erase.mp hcW).1
            have hBsubV : B ⊆ V.erase c := fun z hz =>
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hBsub hz)).1,
                (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub hz)).2).2⟩
            have hvB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub h)).2).1 rfl
            have hRemV : (V.erase c \ B).Nonempty :=
              ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hcv.symm, hvV⟩, hvB⟩⟩
            obtain ⟨u, huB, z, hzRem, huz⟩ := exists_edge_out (h2Conn c hcV) hBsubV hBne hRemV
            have hzVc := (Finset.mem_sdiff.mp hzRem).1
            have hzB := (Finset.mem_sdiff.mp hzRem).2
            have hzv : z = v := by
              by_contra hne
              have hzWc : z ∈ W.erase c := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hzVc).1, Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp hzVc).2⟩⟩
              exact hzB (hBcl u huB z hzWc huz)
            subst hzv
            exact ⟨u, huB, hsym _ _ huz⟩
          obtain ⟨u, huB1, hvu⟩ := hEdgeV c1 B1 hc1W hB1sub hB1ne hB1cl
          obtain ⟨w, hwB2, hvw⟩ := hEdgeV c2 B2 hc2W hB2sub hB2ne hB2cl
          have huW : u ∈ W := hB1W huB1
          have hwW : w ∈ W := hB2W hwB2
          have huV : u ∈ V := (Finset.mem_erase.mp huW).2
          have hwV : w ∈ V := (Finset.mem_erase.mp hwW).2
          have huw : u ≠ w := fun h => Finset.disjoint_left.mp hB1B2disj huB1 (h ▸ hwB2)
          have hnuw : ¬ adj u w := fun h =>
            (Finset.mem_sdiff.mp (hB2R hwB2)).2 (hB1cl u huB1 w (Finset.mem_sdiff.mp (hB2R hwB2)).1 h)
          let T := (V.erase u).erase w
          let S := (W.erase u).erase w
          have hST : S ⊆ T := fun z hz =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1,
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).2⟩⟩
          have hc1S : c1 ∈ S :=
            Finset.mem_erase.mpr ⟨fun h => hc1B2 (h ▸ hwB2),
              Finset.mem_erase.mpr ⟨fun h => hc1B1 (h ▸ huB1), hc1W⟩⟩
          have hMidReach : ∀ x ∈ W, x ∉ B1 → x ∉ B2 → Reach adj S x c1 := by
            intro x hxW hx1 hx2
            have hR1 : Reach adj (W \ B1) x c1 :=
              reach_avoid_closed hsym hc1W hc1B1 hB1bd hxW hx1 hc1B1 (hConnW x hxW c1 hc1W)
            have hB2in : B2 ⊆ W \ B1 := fun z hz =>
              Finset.mem_sdiff.mpr ⟨hB2W hz, fun h => Finset.disjoint_left.mp hB1B2disj h hz⟩
            have hR2 : Reach adj ((W \ B1) \ B2) x c1 :=
              reach_avoid_closed hsym (Finset.mem_sdiff.mpr ⟨hc2W, hc2B1⟩) hc2B2
                (fun a ha b hb hab => hB2bd a ha b (Finset.mem_sdiff.mp hb).1 hab)
                (Finset.mem_sdiff.mpr ⟨hxW, hx1⟩) hx2 hc1B2 hR1
            exact reach_mono (fun z hz =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hwB2),
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2 (h ▸ huB1),
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1⟩⟩) hR2
          have hSReach : ∀ x ∈ S, Reach adj S x c1 := by
            intro x hxS
            have hxw : x ≠ w := (Finset.mem_erase.mp hxS).1
            have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS).2).1
            have hxW : x ∈ W := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS).2).2
            by_cases hx1 : x ∈ B1
            · refine reach_mono ?_ (hClaim1 u huB1 x (Finset.mem_erase.mpr ⟨hxu, hx1⟩))
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hc1S
              · have hz1 := (Finset.mem_erase.mp hz').2
                exact Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hB1B2disj hz1 (h ▸ hwB2),
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1, hB1W hz1⟩⟩
            · by_cases hx2 : x ∈ B2
              · have hxc2 : Reach adj S x c2 := by
                  refine reach_mono ?_ (hClaim2 w hwB2 x (Finset.mem_erase.mpr ⟨hxw, hx2⟩))
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_erase.mpr ⟨fun h => hc2B2 (h ▸ hwB2),
                      Finset.mem_erase.mpr ⟨fun h => hc2B1 (h ▸ huB1), hc2W⟩⟩
                  · have hz2 := (Finset.mem_erase.mp hz').2
                    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').1,
                      Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hB1B2disj (h ▸ huB1) hz2,
                        hB2W hz2⟩⟩
                exact hxc2.trans (hMidReach c2 hc2W hc2B1 hc2B2)
              · exact hMidReach x hxW hx1 hx2
          have hConnT : Conn adj T := by
            apply conn_of_center hsym (c := c1)
            intro x hxT
            have hxw : x ≠ w := (Finset.mem_erase.mp hxT).1
            have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxT).2).1
            have hxV : x ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hxT).2).2
            by_cases hxv : x = v
            · subst x
              have hPos : 0 < (((V.filter (adj v)).erase u).erase w).card := by
                have huN : u ∈ V.filter (adj v) := Finset.mem_filter.mpr ⟨huV, hvu⟩
                have hwN : w ∈ (V.filter (adj v)).erase u :=
                  Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_filter.mpr ⟨hwV, hvw⟩⟩
                rw [Finset.card_erase_of_mem hwN, Finset.card_erase_of_mem huN, hReg v hvV]
                omega
              obtain ⟨z, hz⟩ := Finset.card_pos.mp hPos
              have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
              have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
              have hzN := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
              have hzv : z ≠ v := fun h => hirr v (h ▸ hzN.2)
              have hzS : z ∈ S :=
                Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzv, hzN.1⟩⟩⟩
              exact (reach_step hxT (hST hzS) hzN.2).trans (reach_mono hST (hSReach z hzS))
            · have hxS : x ∈ S :=
                Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxu, Finset.mem_erase.mpr ⟨hxv, hxV⟩⟩⟩
              exact reach_mono hST (hSReach x hxS)
          exact greedy_from_cherry adj hsym hirr d hd1 V hdeg u v w huV hvV hwV huw hnuw hvu hvw hConnT
    · obtain ⟨x0, hx0⟩ := hVne
      let C := comp adj V x0
      have hx0C : x0 ∈ C := Finset.mem_filter.mpr ⟨hx0, Relation.ReflTransGen.refl⟩
      have hCV : C ⊆ V := Finset.filter_subset _ _
      have hRemNe : (V \ C).Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        apply hConn
        apply conn_of_center hsym (c := x0)
        intro z hz
        have hzC : z ∈ C := by
          by_contra hzn
          have : z ∈ V \ C := Finset.mem_sdiff.mpr ⟨hz, hzn⟩
          rw [hE] at this; exact Finset.notMem_empty _ this
        exact reach_symm hsym (Finset.mem_filter.mp hzC).2
      have hClt : C.card < k := by
        obtain ⟨y, hy⟩ := hRemNe
        have hle := Finset.card_le_card (show C ⊆ V.erase y from
          fun z hz => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hz), hCV hz⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hy).1, hVk] at hle
        have := Finset.card_pos.mpr ⟨x0, hx0⟩
        omega
      have hRlt : (V \ C).card < k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCV, hVk]
        have := Finset.card_pos.mpr ⟨x0, hx0C⟩
        omega
      obtain ⟨c1, hc1⟩ := ih C.card hClt C rfl (hSubDeg C hCV) (hSubCliq C hCV)
      obtain ⟨c2, hc2⟩ := ih (V \ C).card hRlt (V \ C) rfl
        (hSubDeg (V \ C) Finset.sdiff_subset) (hSubCliq (V \ C) Finset.sdiff_subset)
      refine ⟨fun z => if z ∈ C then c1 z else c2 z, ?_⟩
      intro a ha b hb hab
      by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
      · simp only [haC, hbC, ite_true]; exact hc1 a haC b hbC hab
      · exact (hbC (comp_closed haC hb hab)).elim
      · exact (haC (comp_closed hbC ha (hsym _ _ hab))).elim
      · simp only [haC, hbC, ite_false]
        exact hc2 a (Finset.mem_sdiff.mpr ⟨ha, haC⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbC⟩) hab

end E19BrooksProof

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro n K hn _ hdeg hcliq
  let adj : Finset (Fin n) → Finset (Fin n) → Prop := fun A B => A ≠ B ∧ (A ∩ B).Nonempty
  have hsym : ∀ A B, adj A B → adj B A := fun A B h =>
    ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  have hirr : ∀ A, ¬ adj A A := fun A h => h.1 rfl
  have hdeg' : ∀ A ∈ K, (@Finset.filter _ (adj A) (Classical.decPred _) K).card ≤ n := by
    intro A hA
    have heq : (@Finset.filter _ (adj A) (Classical.decPred _) K) =
        (K.erase A).filter (fun B => (A ∩ B).Nonempty) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase, adj]
      exact ⟨fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1.symm, h.2⟩⟩
    rw [heq]
    exact hdeg A hA
  have hcliq' : ∀ C ⊆ K, (∀ A ∈ C, ∀ B ∈ C, A ≠ B → adj A B) → C.card ≤ n :=
    fun C hC hpw => hcliq C hC (fun A hA B hB hne => (hpw A hA B hB hne).2)
  obtain ⟨c, hc⟩ := E19BrooksProof.brooks_finset adj hsym hirr n hn K.card K rfl hdeg' hcliq'
  exact ⟨fun A => c A.1, fun A B hne hInt =>
    hc A.1 A.2 B.1 B.2 ⟨fun h => hne (Subtype.ext h), hInt⟩⟩
