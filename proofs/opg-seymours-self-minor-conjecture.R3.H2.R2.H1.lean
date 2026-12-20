import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R2

-- Step opg-seymours-self-minor-conjecture.R3.H2.R2.H1: hypothesis H1 of reduction opg-seymours-self-minor-conjecture.R3.H2.R2
-- Credit: @emirhanbakir

namespace OMA.Proof_opg_seymours_self_minor_conjecture_R3_H2_R2_H1

open OMA.S_opg_seymours_self_minor_conjecture

lemma dist_adj_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {o u v : V}
    (huv : G.Adj u v) : G.dist o v ≤ G.dist o u + 1 := by
  obtain ⟨p, hp⟩ := (hconn o u).exists_walk_length_eq_dist
  have hle := SimpleGraph.dist_le (p.append (SimpleGraph.Walk.cons huv .nil))
  simpa [hp] using hle

lemma dist_eq_zero_iff {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) {o x : V} :
    G.dist o x = 0 ↔ x = o := by
  constructor
  · intro h0
    obtain ⟨p, hp⟩ := (hconn o x).exists_walk_length_eq_dist
    rw [h0] at hp
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact SimpleGraph.dist_self

lemma ball_finite {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) :
    ∀ k : ℕ, {x : V | G.dist o x ≤ k}.Finite := by
  intro k
  induction k with
  | zero =>
    have hsub : {x : V | G.dist o x ≤ 0} = {o} := by
      ext x
      simp [dist_eq_zero_iff hconn]
    rw [hsub]
    exact Set.finite_singleton o
  | succ k ih =>
    have hsub : {x : V | G.dist o x ≤ k + 1} ⊆
        {x : V | G.dist o x ≤ k} ∪ ⋃ y ∈ {x : V | G.dist o x ≤ k}, G.neighborSet y := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      by_cases hk : G.dist o x ≤ k
      · exact Or.inl hk
      · right
        have heq : G.dist o x = k + 1 := by omega
        obtain ⟨p, hp⟩ := (hconn o x).exists_walk_length_eq_dist
        have hrev : p.reverse.length = k + 1 := by simpa [heq] using hp
        cases hpr : p.reverse with
        | nil => simp [hpr] at hrev
        | cons hxy q =>
          simp only [hpr, SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hrev
          refine Set.mem_iUnion₂.mpr ⟨_, ?_, hxy.symm⟩
          have hdy : G.dist o _ ≤ q.reverse.length := SimpleGraph.dist_le q.reverse
          simpa [hrev] using hdy
    exact (ih.union (ih.biUnion fun y _ => hfin y)).subset hsub

lemma sphere_finite {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) (n : ℕ) :
    {x : V | G.dist o x = n}.Finite :=
  (ball_finite hconn hfin o n).subset fun _ hx => le_of_eq hx

lemma ray_unbounded {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) (f : ℕ → V) (hinj : Function.Injective f)
    (M : ℕ) : ∃ t : ℕ, M < G.dist o (f t) := by
  have hpre : (f ⁻¹' {x : V | G.dist o x ≤ M}).Finite :=
    (ball_finite hconn hfin o M).preimage hinj.injOn
  by_contra h
  push_neg at h
  have huniv : (Set.univ : Set ℕ).Finite := hpre.subset fun t _ => h t
  exact Set.infinite_univ huniv

lemma ray_ivt {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hfin : ∀ v, (G.neighborSet v).Finite) (o : V) (f : ℕ → V) (hinj : Function.Injective f)
    (hadj : ∀ n, G.Adj (f n) (f (n + 1))) (t₀ d : ℕ) (hd : G.dist o (f t₀) ≤ d) :
    ∃ t ≥ t₀, G.dist o (f t) = d := by
  classical
  have hex : ∃ k : ℕ, d ≤ G.dist o (f (t₀ + k)) := by
    obtain ⟨t, ht⟩ := ray_unbounded hconn hfin o (fun k => f (t₀ + k))
      (fun a b hab => Nat.add_left_cancel (hinj hab)) d
    exact ⟨t, le_of_lt ht⟩
  let k := Nat.find hex
  have hk : d ≤ G.dist o (f (t₀ + k)) := Nat.find_spec hex
  refine ⟨t₀ + k, Nat.le_add_right t₀ k, ?_⟩
  cases hk0 : k with
  | zero =>
    rw [hk0] at hk
    simp only [Nat.add_zero] at hk ⊢
    omega
  | succ m =>
    have hm : ¬ d ≤ G.dist o (f (t₀ + m)) :=
      Nat.find_min hex (by change m < k; rw [hk0]; exact Nat.lt_succ_self m)
    have hstep : G.dist o (f (t₀ + (m + 1))) ≤ G.dist o (f (t₀ + m)) + 1 := by
      simpa [Nat.add_assoc] using dist_adj_le hconn (hadj (t₀ + m))
    rw [hk0] at hk
    omega

lemma exists_eventually_recurrent {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ m : ℕ, ∃ k' ≥ m, f k' = f k := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let b : α → ℕ := fun a =>
    if h : (f ⁻¹' {a}).Finite then h.toFinset.sup id + 1 else 0
  refine ⟨Finset.univ.sup b, fun k hk m => ?_⟩
  have hinf : (f ⁻¹' {f k}).Infinite := by
    intro hfin
    have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr rfl
    have hle1 : k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    have hle2 : b (f k) ≤ Finset.univ.sup b := Finset.le_sup (f := b) (Finset.mem_univ (f k))
    have hbf : b (f k) = hfin.toFinset.sup id + 1 := dif_pos hfin
    omega
  obtain ⟨k', hk'mem, hk'gt⟩ := hinf.exists_gt m
  exact ⟨k', le_of_lt hk'gt, hk'mem⟩

lemma induce_singleton_connected {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  haveI : Nonempty ({x} : Set V) := ⟨⟨x, rfl⟩⟩
  refine ⟨fun a b => ?_⟩
  have hab : a = b := Subtype.ext (by
    have ha : a.1 = x := a.2
    have hb : b.1 = x := b.2
    rw [ha, hb])
  rw [hab]

lemma induce_segment_connected {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hadj : ∀ k, G.Adj (f k) (f (k + 1))) (a b : ℕ) (hab : a ≤ b) :
    (G.induce {v : V | ∃ m, a ≤ m ∧ m ≤ b ∧ v = f m}).Connected := by
  haveI : Nonempty {v : V | ∃ m, a ≤ m ∧ m ≤ b ∧ v = f m} :=
    ⟨⟨f a, ⟨a, le_rfl, hab, rfl⟩⟩⟩
  have hreach_le : ∀ m₁ m₂ (h₁ : a ≤ m₁ ∧ m₁ ≤ b) (h₂ : a ≤ m₂ ∧ m₂ ≤ b), m₁ ≤ m₂ →
      (G.induce {v : V | ∃ m, a ≤ m ∧ m ≤ b ∧ v = f m}).Reachable
        ⟨f m₁, ⟨m₁, h₁.1, h₁.2, rfl⟩⟩ ⟨f m₂, ⟨m₂, h₂.1, h₂.2, rfl⟩⟩ := by
    intro m₁ m₂ h₁ h₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      have hmid : a ≤ m₁ + d ∧ m₁ + d ≤ b := ⟨by omega, by omega⟩
      have h1 := ih hmid (by omega)
      have h2 : (G.induce {v : V | ∃ m, a ≤ m ∧ m ≤ b ∧ v = f m}).Adj
          ⟨f (m₁ + d), ⟨m₁ + d, hmid.1, hmid.2, rfl⟩⟩
          ⟨f (m₁ + (d + 1)), ⟨m₁ + (d + 1), h₂.1, h₂.2, rfl⟩⟩ := by
        simpa [Nat.add_assoc] using hadj (m₁ + d)
      exact h1.trans h2.reachable
  refine ⟨fun x y => ?_⟩
  rcases x with ⟨vx, m₁, ha₁, hb₁, rfl⟩
  rcases y with ⟨vy, m₂, ha₂, hb₂, rfl⟩
  rcases le_total m₁ m₂ with hle | hle
  · exact hreach_le m₁ m₂ ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩ hle
  · exact (hreach_le m₂ m₁ ⟨ha₂, hb₂⟩ ⟨ha₁, hb₁⟩ hle).symm

end OMA.Proof_opg_seymours_self_minor_conjecture_R3_H2_R2_H1

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R2.H1 := by
  classical
  intro V G hconn hfin o w hw r hinj hadj ⟨N, hN⟩
  open OMA.Proof_opg_seymours_self_minor_conjecture_R3_H2_R2_H1 in
  open OMA.S_opg_seymours_self_minor_conjecture in
  have hinj_ray : ∀ i : Fin w, Function.Injective (fun t => r i t) :=
    fun i a b hab => congrArg Prod.snd (hinj (a₁ := (i, a)) (a₂ := (i, b)) hab)
  let D₀ : ℕ := Finset.univ.sup (fun i : Fin w => G.dist o (r i 0))
  let M₀ : ℕ := max N D₀
  have hhit : ∀ n ≥ M₀, ∀ i : Fin w, ∃ t : ℕ, G.dist o (r i t) = n := by
    intro n hn i
    have hdi : G.dist o (r i 0) ≤ n :=
      le_trans (Finset.le_sup (f := fun j : Fin w => G.dist o (r j 0)) (Finset.mem_univ i))
        (le_trans (le_max_right N D₀) hn)
    obtain ⟨t, _, ht⟩ := ray_ivt hconn hfin o (r i) (hinj_ray i) (hadj i) 0 n hdi
    exact ⟨t, ht⟩
  let idx : Fin w → ℕ → ℕ := fun i n =>
    if h : M₀ ≤ n then Classical.choose (hhit n h i) else 0
  have hidx_dist : ∀ i n, M₀ ≤ n → G.dist o (r i (idx i n)) = n := by
    intro i n hn
    simp only [idx, dif_pos hn]
    exact Classical.choose_spec (hhit n hn i)
  have hsphere_eq : ∀ n ≥ M₀,
      Set.range (fun i : Fin w => r i (idx i n)) = {x : V | G.dist o x = n} := by
    intro n hn
    have hsub : Set.range (fun i : Fin w => r i (idx i n)) ⊆ {x : V | G.dist o x = n} := by
      rintro _ ⟨i, rfl⟩
      exact hidx_dist i n hn
    have hfinS : {x : V | G.dist o x = n}.Finite := sphere_finite hconn hfin o n
    have hinj_i : Function.Injective (fun i : Fin w => r i (idx i n)) := by
      intro i j hij
      exact congrArg Prod.fst (hinj (a₁ := (i, idx i n)) (a₂ := (j, idx j n)) hij)
    have hcard_range : (Set.range (fun i : Fin w => r i (idx i n))).ncard = w := by
      rw [Set.ncard_range_of_injective hinj_i, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_S : {x : V | G.dist o x = n}.ncard ≤ w :=
      hN n (le_trans (le_max_left N D₀) hn)
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) hfinS
  have hidx_unique : ∀ i n t, M₀ ≤ n → G.dist o (r i t) = n → t = idx i n := by
    intro i n t hn ht
    have hmem : r i t ∈ Set.range (fun j : Fin w => r j (idx j n)) := by
      rw [hsphere_eq n hn]
      exact ht
    obtain ⟨j, hj⟩ := hmem
    have hpair := hinj (a₁ := (j, idx j n)) (a₂ := (i, t)) hj
    have hij : j = i := congrArg Prod.fst hpair
    have hteq : idx j n = t := congrArg Prod.snd hpair
    rw [← hteq, hij]
  have hidx_succ : ∀ i n, M₀ ≤ n → idx i (n + 1) = idx i n + 1 := by
    intro i n hn
    have hgt : n < G.dist o (r i (idx i n + 1)) := by
      by_contra hle
      push_neg at hle
      obtain ⟨t, ht_ge, ht_eq⟩ :=
        ray_ivt hconn hfin o (r i) (hinj_ray i) (hadj i) (idx i n + 1) n hle
      have heq := hidx_unique i n t hn ht_eq
      omega
    have hle : G.dist o (r i (idx i n + 1)) ≤ n + 1 := by
      have h1 := dist_adj_le hconn (o := o) (hadj i (idx i n))
      rw [hidx_dist i n hn] at h1
      exact h1
    have hdist : G.dist o (r i (idx i n + 1)) = n + 1 := by omega
    exact (hidx_unique i (n + 1) (idx i n + 1) (by omega) hdist).symm
  let u : Fin w → ℕ → V := fun i k => r i (idx i M₀ + k)
  have hu_idx : ∀ i k, idx i (M₀ + k) = idx i M₀ + k := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hidx_succ i (M₀ + k) (by omega), ih, Nat.add_assoc]
  have hu_dist : ∀ i k, G.dist o (u i k) = M₀ + k := by
    intro i k
    change G.dist o (r i (idx i M₀ + k)) = M₀ + k
    rw [← hu_idx i k]
    exact hidx_dist i (M₀ + k) (by omega)
  have hu_adj : ∀ i k, G.Adj (u i k) (u i (k + 1)) := by
    intro i k
    simpa [u, Nat.add_assoc] using hadj i (idx i M₀ + k)
  have hu_inj : Function.Injective (fun p : Fin w × ℕ => u p.1 p.2) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    have hpair := hinj (a₁ := (i₁, idx i₁ M₀ + k₁)) (a₂ := (i₂, idx i₂ M₀ + k₂)) h
    have hi : i₁ = i₂ := congrArg Prod.fst hpair
    subst hi
    have hk : idx i₁ M₀ + k₁ = idx i₁ M₀ + k₂ := congrArg Prod.snd hpair
    exact Prod.ext rfl (Nat.add_left_cancel hk)
  have hu_cover : ∀ x : V, M₀ ≤ G.dist o x → ∃ i : Fin w, x = u i (G.dist o x - M₀) := by
    intro x hx
    have hmem : x ∈ Set.range (fun i : Fin w => r i (idx i (G.dist o x))) := by
      rw [hsphere_eq (G.dist o x) hx]
      rfl
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, ?_⟩
    have hadd : M₀ + (G.dist o x - M₀) = G.dist o x := Nat.add_sub_of_le hx
    calc
      x = r i (idx i (G.dist o x)) := hi.symm
      _ = r i (idx i (M₀ + (G.dist o x - M₀))) := by rw [hadd]
      _ = u i (G.dist o x - M₀) := by rw [hu_idx i (G.dist o x - M₀)]
  let pat : ℕ → (Fin w → Fin w → Bool) × (Fin w → Fin w → Bool) := fun k =>
    (fun i j => decide (G.Adj (u i k) (u j k)),
     fun i j => decide (G.Adj (u i k) (u j (k + 1))))
  obtain ⟨K, hK⟩ := exists_eventually_recurrent pat
  let stepRec : ℕ → ℕ × ℕ := Nat.rec
    (K, Classical.choose (hK K le_rfl (K + 1)))
    (fun t prev =>
      (prev.2 + 1, Classical.choose (hK (K + (t + 1)) (by omega) (prev.2 + 1))))
  let L : ℕ → ℕ := fun t => (stepRec t).1
  let R : ℕ → ℕ := fun t => (stepRec t).2
  have hL0 : L 0 = K := rfl
  have hR0_spec : K + 1 ≤ R 0 ∧ pat (R 0) = pat K :=
    Classical.choose_spec (hK K le_rfl (K + 1))
  have hL_succ : ∀ t, L (t + 1) = R t + 1 := fun _ => rfl
  have hR_succ_spec : ∀ t, L (t + 1) ≤ R (t + 1) ∧ pat (R (t + 1)) = pat (K + (t + 1)) :=
    fun t => Classical.choose_spec (hK (K + (t + 1)) (by omega) (R t + 1))
  have hLR : ∀ t, L t ≤ R t := by
    intro t
    cases t with
    | zero =>
      have := hR0_spec.1
      rw [hL0]
      omega
    | succ t => exact (hR_succ_spec t).1
  have hpat : ∀ t, pat (R t) = pat (K + t) := by
    intro t
    cases t with
    | zero => simpa using hR0_spec.2
    | succ t => exact (hR_succ_spec t).2
  have hL_mono : ∀ t₁ t₂, t₁ < t₂ → R t₁ < L t₂ := by
    intro t₁ t₂ hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    induction d with
    | zero =>
      rw [hL_succ t₁]
      omega
    | succ d ih =>
      have h1 : R t₁ < L (t₁ + d + 1) := ih (by omega)
      have h2 : L (t₁ + d + 1) ≤ R (t₁ + d + 1) := hLR (t₁ + d + 1)
      have h3 : L (t₁ + d + 1 + 1) = R (t₁ + d + 1) + 1 := hL_succ (t₁ + d + 1)
      have h4 : t₁ + (d + 1) + 1 = t₁ + d + 1 + 1 := by omega
      rw [h4]
      omega
  have hK_le_L : ∀ t, K ≤ L t := by
    intro t
    cases t with
    | zero => rw [hL0]
    | succ t =>
      have h1 := hL_mono 0 (t + 1) (Nat.succ_pos t)
      have h2 := hR0_spec.1
      omega
  let M₁ : ℕ := M₀ + K
  let rayOf : ∀ x : V, M₁ ≤ G.dist o x → Fin w :=
    fun x hx => Classical.choose (hu_cover x (by omega))
  have hrayOf_eq : ∀ x (hx : M₁ ≤ G.dist o x),
      x = u (rayOf x hx) (K + (G.dist o x - M₁)) := by
    intro x hx
    have h := Classical.choose_spec (hu_cover x (by omega))
    have hsub : G.dist o x - M₀ = K + (G.dist o x - M₁) := by omega
    simpa [rayOf, hsub] using h
  have hrayOf_u : ∀ i t (hx : M₁ ≤ G.dist o (u i (K + t))), rayOf (u i (K + t)) hx = i := by
    intro i t hx
    have h1 := hrayOf_eq (u i (K + t)) hx
    have hpair := hu_inj (a₁ := (i, K + t)) (a₂ := (rayOf (u i (K + t)) hx, K + (G.dist o (u i (K + t)) - M₁))) h1
    exact (congrArg Prod.fst hpair).symm
  let B : V → Set V := fun x =>
    if h : M₁ ≤ G.dist o x then
      {v : V | ∃ m, L (G.dist o x - M₁) ≤ m ∧ m ≤ R (G.dist o x - M₁) ∧ v = u (rayOf x h) m}
    else
      {x}
  have hB_eq_u : ∀ i t, B (u i (K + t)) =
      {v : V | ∃ m, L t ≤ m ∧ m ≤ R t ∧ v = u i m} := by
    intro i t
    have hdist : G.dist o (u i (K + t)) = M₁ + t := by
      rw [hu_dist i (K + t)]
      omega
    have hge : M₁ ≤ G.dist o (u i (K + t)) := by omega
    have hsub : G.dist o (u i (K + t)) - M₁ = t := by omega
    simp only [B, dif_pos hge, hsub, hrayOf_u i t hge]
  refine ⟨B, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Connectedness of every branch set
    intro x
    by_cases hx : M₁ ≤ G.dist o x
    · have hBx : B x = {v : V | ∃ m, L (G.dist o x - M₁) ≤ m ∧ m ≤ R (G.dist o x - M₁) ∧ v = u (rayOf x hx) m} :=
        dif_pos hx
      rw [hBx]
      exact induce_segment_connected (u (rayOf x hx)) (hu_adj (rayOf x hx))
        (L (G.dist o x - M₁)) (R (G.dist o x - M₁)) (hLR _)
    · have hBx : B x = {x} := dif_neg hx
      rw [hBx]
      exact induce_singleton_connected G x
  · -- Pairwise disjointness of branch sets
    intro x y hne
    rw [Set.disjoint_left]
    intro z hzx hzy
    by_cases hx : M₁ ≤ G.dist o x <;> by_cases hy : M₁ ≤ G.dist o y
    · simp only [B, dif_pos hx, Set.mem_setOf_eq] at hzx
      simp only [B, dif_pos hy, Set.mem_setOf_eq] at hzy
      rcases hzx with ⟨m₁, hL₁, hR₁, rfl⟩
      rcases hzy with ⟨m₂, hL₂, hR₂, hEq⟩
      have hpair := hu_inj (a₁ := (rayOf x hx, m₁)) (a₂ := (rayOf y hy, m₂)) hEq
      have hi : rayOf x hx = rayOf y hy := congrArg Prod.fst hpair
      have hm : m₁ = m₂ := congrArg Prod.snd hpair
      subst hm
      have ht : G.dist o x - M₁ = G.dist o y - M₁ := by
        rcases lt_trichotomy (G.dist o x - M₁) (G.dist o y - M₁) with hlt | heq | hgt
        · have := hL_mono _ _ hlt; omega
        · exact heq
        · have := hL_mono _ _ hgt; omega
      apply hne
      rw [hrayOf_eq x hx, hrayOf_eq y hy, hi, ht]
    · simp only [B, dif_pos hx, Set.mem_setOf_eq] at hzx
      simp only [B, dif_neg hy, Set.mem_singleton_iff] at hzy
      rcases hzx with ⟨m₁, hL₁, _, rfl⟩
      have hdz : M₁ ≤ G.dist o (u (rayOf x hx) m₁) := by
        rw [hu_dist]
        have := hK_le_L (G.dist o x - M₁)
        omega
      rw [hzy] at hdz
      exact hy hdz
    · simp only [B, dif_neg hx, Set.mem_singleton_iff] at hzx
      simp only [B, dif_pos hy, Set.mem_setOf_eq] at hzy
      rcases hzy with ⟨m₂, hL₂, _, rfl⟩
      have hdz : M₁ ≤ G.dist o (u (rayOf y hy) m₂) := by
        rw [hu_dist]
        have := hK_le_L (G.dist o y - M₁)
        omega
      rw [hzx] at hdz
      exact hx hdz
    · simp only [B, dif_neg hx, Set.mem_singleton_iff] at hzx
      simp only [B, dif_neg hy, Set.mem_singleton_iff] at hzy
      exact hne (hzx.symm.trans hzy)
  · -- Edge preservation
    have hedge_le : ∀ x y, G.Adj x y → G.dist o x ≤ G.dist o y →
        ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b := by
      intro x y hxy hle
      have hdy_le : G.dist o y ≤ G.dist o x + 1 := dist_adj_le hconn hxy
      by_cases hy : M₁ ≤ G.dist o y
      · by_cases hx : M₁ ≤ G.dist o x
        · -- Both x and y are in the tail (>= M₁)
          set tx := G.dist o x - M₁
          set ty := G.dist o y - M₁
          set ix := rayOf x hx
          set iy := rayOf y hy
          have hx_eq : x = u ix (K + tx) := hrayOf_eq x hx
          have hy_eq : y = u iy (K + ty) := hrayOf_eq y hy
          have htxy : ty = tx ∨ ty = tx + 1 := by omega
          rcases htxy with hteq | htsucc
          · -- Same sphere: ty = tx
            have hadj_u : G.Adj (u ix (K + tx)) (u iy (K + tx)) := by
              rw [← hx_eq, ← hteq, ← hy_eq]
              exact hxy
            have hp1 : (pat (R tx)).1 ix iy = true := by
              rw [hpat tx]
              exact decide_eq_true hadj_u
            have hadj_R : G.Adj (u ix (R tx)) (u iy (R tx)) := of_decide_eq_true hp1
            refine ⟨u ix (R tx), ?_, u iy (R tx), ?_, hadj_R⟩
            · rw [hx_eq, hB_eq_u]
              exact ⟨R tx, hLR tx, le_rfl, rfl⟩
            · rw [hy_eq, hteq, hB_eq_u]
              exact ⟨R tx, hLR tx, le_rfl, rfl⟩
          · -- Adjacent spheres: ty = tx + 1
            have hadj_u : G.Adj (u ix (K + tx)) (u iy (K + tx + 1)) := by
              have : K + ty = K + tx + 1 := by omega
              rw [← hx_eq, ← this, ← hy_eq]
              exact hxy
            have hp2 : (pat (R tx)).2 ix iy = true := by
              rw [hpat tx]
              exact decide_eq_true hadj_u
            have hadj_R : G.Adj (u ix (R tx)) (u iy (R tx + 1)) := of_decide_eq_true hp2
            refine ⟨u ix (R tx), ?_, u iy (R tx + 1), ?_, hadj_R⟩
            · rw [hx_eq, hB_eq_u]
              exact ⟨R tx, hLR tx, le_rfl, rfl⟩
            · rw [hy_eq, htsucc, hB_eq_u]
              refine ⟨R tx + 1, ?_, ?_, rfl⟩
              · rw [hL_succ tx]
              · rw [← hL_succ tx]; exact hLR (tx + 1)
        · -- Boundary: dist x < M₁ ≤ dist y, so dist y = M₁
          have hdy : G.dist o y = M₁ := by omega
          have hty0 : G.dist o y - M₁ = 0 := by omega
          have hy_eq : y = u (rayOf y hy) K := by
            simpa [hty0] using hrayOf_eq y hy
          refine ⟨x, ?_, y, ?_, hxy⟩
          · simp only [B, dif_neg hx, Set.mem_singleton_iff]
          · simp only [B, dif_pos hy, Set.mem_setOf_eq, hty0]
            exact ⟨K, by rw [hL0], by have := hR0_spec.1; omega, hy_eq⟩
      · -- Both < M₁
        have hx : ¬ M₁ ≤ G.dist o x := by omega
        refine ⟨x, ?_, y, ?_, hxy⟩
        · simp only [B, dif_neg hx, Set.mem_singleton_iff]
        · simp only [B, dif_neg hy, Set.mem_singleton_iff]
    intro x y hxy
    rcases le_total (G.dist o x) (G.dist o y) with hle | hle
    · exact hedge_le x y hxy hle
    · obtain ⟨b, hb, a, ha, hba⟩ := hedge_le y x hxy.symm hle
      exact ⟨a, ha, b, hb, hba.symm⟩
  · -- Properness: B (u ⟨0, hw⟩ K) has at least two distinct elements
    right
    left
    let i₀ : Fin w := ⟨0, hw⟩
    refine ⟨u i₀ K, ?_⟩
    have hBeq := hB_eq_u i₀ 0
    simp only [Nat.add_zero] at hBeq
    rw [hBeq]
    refine ⟨u i₀ (L 0), ⟨L 0, le_rfl, hLR 0, rfl⟩, u i₀ (R 0), ⟨R 0, hLR 0, le_rfl, rfl⟩, ?_⟩
    intro heq
    have hm : L 0 = R 0 := congrArg Prod.snd (hu_inj (a₁ := (i₀, L 0)) (a₂ := (i₀, R 0)) heq)
    have hlt : K + 1 ≤ R 0 := hR0_spec.1
    rw [hL0] at hm
    omega
