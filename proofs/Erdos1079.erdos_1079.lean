import FormalConjectures.ErdosProblems.«1079»

-- Original formalization: @Genbox
-- Credit: @emirhanbakir

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos1079.erdos_1079 := by
  intro r hr
  refine ⟨1 / 3, by norm_num, fun n hn G hG => ?_⟩
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let d := G.degree v
  have hd (w : Fin n) : G.degree w ≤ d := (G.degree_le_maxDegree w).trans_eq hv
  have hjoin (a : ℕ) (ha : a ≤ n) :
      extremalNumber a (completeGraph (Fin (r - 1))) + a * (n - a) ≤
        extremalNumber n (completeGraph (Fin r)) := by
    let q := r - 2
    let T := turanGraph a q
    let J : SimpleGraph (Fin a ⊕ Fin (n - a)) :=
      { Adj := fun u v => match u, v with
          | .inl x, .inl y => T.Adj x y
          | .inl _, .inr _ | .inr _, .inl _ => True
          | .inr _, .inr _ => False
        symm := ⟨by rintro (x | x) (y | y) h <;> simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨by rintro (x | x) <;> simp⟩ }
    have hcol : J.Colorable (q + 1) := ⟨Coloring.mk
      (fun u => match u with
        | .inl x => ⟨x.val % q, (Nat.mod_lt _ (by omega)).trans (Nat.lt_succ_self q)⟩
        | .inr _ => ⟨q, Nat.lt_succ_self q⟩)
      fun {u v} huv hc => by
        rcases u with x | x <;> rcases v with y | y
        · exact (turanGraph_adj.1 huv) (congrArg Fin.val hc)
        · exact (Nat.mod_lt x.val (by omega)).ne (congrArg Fin.val hc)
        · exact (Nat.mod_lt y.val (by omega)).ne (congrArg Fin.val hc).symm
        · exact huv⟩
    have hJle : J.edgeFinset.card ≤ extremalNumber n (completeGraph (Fin r)) := by
      have hfree : (completeGraph (Fin r)).Free J := by
        change (⊤ : SimpleGraph (Fin r)).Free J
        rw [← cliqueFree_iff_top_free, Fintype.card_fin]
        exact hcol.cliqueFree (by omega)
      have h := card_edgeFinset_le_extremalNumber hfree
      rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le ha] at h
    have hdeg : ∑ u, J.degree u = ∑ x, (T.degree x + (n - a)) + ∑ _ : Fin (n - a), a := by
      rw [Fintype.sum_sum_type]; congr 1
      · refine sum_congr rfl fun x _ => ?_
        rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, ← T.card_neighborSet_eq_degree,
          ← Nat.card_eq_fintype_card]
        change Nat.card {v // J.Adj (.inl x) v} = _
        rw [Nat.card_congr (Equiv.subtypeSum (p := J.Adj (.inl x))), Nat.card_sum]
        simp [J, SimpleGraph.neighborSet, Fintype.card_subtype]
      · refine sum_congr rfl fun y _ => ?_
        rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
        change Nat.card {v // J.Adj (.inr y) v} = _
        rw [Nat.card_congr (Equiv.subtypeSum (p := J.Adj (.inr y))), Nat.card_sum]; simp [J]
    have h2J := J.sum_degrees_eq_twice_card_edges
    have h2T := T.sum_degrees_eq_twice_card_edges
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, h2T, h2J] at hdeg
    rw [Nat.mul_comm (n - a) a] at hdeg
    have : Nontrivial (Fin (r - 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    have hex : extremalNumber a (completeGraph (Fin (r - 1))) = T.edgeFinset.card := by
      change extremalNumber a (⊤ : SimpleGraph (Fin (r - 1))) = _
      rw [extremalNumber_top, Fintype.card_fin, show r - 1 - 1 = q by omega]
    omega
  have hsplit : G.edgeSet.ncard ≤ {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard + (n - d) * d := by
    have hcard := card_filter_add_card_filter_not (s := G.edgeFinset) (fun e => ∀ x ∈ e, G.Adj v x)
    have hsub : (G.edgeFinset.filter fun e => ¬ ∀ x ∈ e, G.Adj v x) ⊆
        (G.neighborFinset v)ᶜ.biUnion fun w => G.incidenceFinset w := fun e he => by
      obtain ⟨heG, heo⟩ := mem_filter.mp he; push Not at heo; obtain ⟨w, hw, hna⟩ := heo
      exact mem_biUnion.mpr ⟨w, by simpa using hna,
        by rw [G.incidenceFinset_eq_filter]; exact mem_filter.mpr ⟨heG, hw⟩⟩
    have hbnd : (G.edgeFinset.filter fun e => ¬ ∀ x ∈ e, G.Adj v x).card ≤ (n - d) * d :=
      (card_le_card hsub).trans <| card_biUnion_le.trans <|
        (sum_le_sum (g := fun _ => d) fun w _ => by rw [card_incidenceFinset_eq_degree]; exact hd w).trans_eq
          (by simp [d, card_compl])
    have hins : (G.edgeFinset.filter fun e => ∀ x ∈ e, G.Adj v x).card =
        {e ∈ G.edgeSet | ∀ x ∈ e, G.Adj v x}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [← hins, ← coe_edgeFinset G, Set.ncard_coe_finset]; omega
  refine ⟨v, ?_, ?_⟩
  · have hlow : n / 2 * (n - n / 2) ≤ G.edgeSet.ncard :=
      (Nat.le_add_left _ _).trans ((hjoin (n / 2) (by omega)).trans hG)
    have hsum : 2 * G.edgeSet.ncard ≤ n * d := by
      have h := G.sum_degrees_eq_twice_card_edges
      rw [← Set.ncard_coe_finset, coe_edgeFinset] at h
      rw [← h]; exact (sum_le_sum fun w _ => hd w).trans_eq (by simp)
    have hmul : n * n ≤ (3 * (n / 2)) * (2 * (n - n / 2)) := Nat.mul_le_mul (by omega) (by omega)
    have hnd : n ≤ 3 * d := Nat.le_of_mul_le_mul_left (by nlinarith : n * n ≤ n * (3 * d)) (by omega)
    have : (n : ℝ) ≤ 3 * d := by exact_mod_cast hnd
    linarith
  · have hh := (hjoin d (by simpa using (G.degree_lt_card_verts v).le)).trans (hG.trans hsplit)
    rw [Nat.mul_comm (n - d) d] at hh; exact Nat.le_of_add_le_add_right hh
