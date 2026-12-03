import OMAReductions.R_oeis_a089771_R1

-- Step oeis-a089771.R1.H1: hypothesis H1 of reduction oeis-a089771.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 234 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
--   ∀ i l : ℕ, 0 < l → i + l ≤ n → l < n → ¬ (p / 10 ^ i % 10 ^ l).Prime

namespace OMA.P_oeis_a089771_R1_H1

open OMA.R_oeis_a089771_R1

/-! ### Part 1: Fast native-GMP modular exponentiation and Pocklington primality test -/

private def powModAux (fuel b e m acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if Nat.beq e 0 then acc
    else
      let acc' := if Nat.beq (Nat.mod e 2) 1 then Nat.mod (Nat.mul acc b) m else acc
      powModAux f (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m acc'

private def powMod (b e m : ℕ) : ℕ := powModAux 940 (Nat.mod b m) e m 1

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, b => if Nat.beq b 0 then a else gcdAux f b (Nat.mod a b)

private lemma gcd_dvd_gcdAux : ∀ f a b, Nat.gcd a b ∣ gcdAux f a b
  | 0, a, _ => Nat.gcd_dvd_left a _
  | f + 1, a, b => by
    unfold gcdAux
    by_cases hb : Nat.beq b 0 = true
    · rw [if_pos hb]; exact Nat.gcd_dvd_left a b
    · rw [if_neg hb]
      have h1 : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [h1]
      exact gcd_dvd_gcdAux f b (a % b)

private lemma gcd_eq_one_of_gcdAux {f a b : ℕ} (h : gcdAux f a b = 1) : Nat.gcd a b = 1 :=
  Nat.dvd_one.mp (h ▸ gcd_dvd_gcdAux f a b)

/-! ### Part 2: Pocklington's theorem for `F = 10 ^ k = 2 ^ k * 5 ^ k` -/

private lemma prime_dvd_div_of_not_pow_dvd {r k d N : ℕ} (hr : r.Prime)
    (hdN : d ∣ N) (hrkN : r ^ k ∣ N) (hndvd : ¬ r ^ k ∣ d) :
    d ∣ N / r := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hd0 : d ≠ 0 := fun h => hN0 (by simpa [h] using hdN)
  have hrN : r ∣ N := dvd_trans (dvd_pow_self r (fun hk0 => by
    subst hk0
    exact hndvd (one_dvd d))) hrkN
  have hNr0 : N / r ≠ 0 := by
    obtain ⟨q, rfl⟩ := hrN
    have hq0 : q ≠ 0 := fun h => hN0 (by simp [h])
    rw [Nat.mul_div_cancel_left _ hr.pos]
    exact hq0
  rw [← Nat.factorization_le_iff_dvd hd0 hNr0]
  intro p
  by_cases hpr : p = r
  · subst hpr
    have hv_d_lt : d.factorization p < k := by
      by_contra hge
      push Not at hge
      exact hndvd ((hr.pow_dvd_iff_le_factorization hd0).mpr hge)
    have hv_N_ge : k ≤ N.factorization p := (hr.pow_dvd_iff_le_factorization hN0).mp hrkN
    have hv_div : (N / p).factorization p = N.factorization p - 1 := by
      rw [Nat.factorization_div hrN, Finsupp.tsub_apply, hr.factorization_self]
    rw [hv_div]
    omega
  · have hv_le := (Nat.factorization_le_iff_dvd hd0 hN0).mpr hdN p
    rw [Nat.factorization_div hrN, Finsupp.tsub_apply,
        hr.factorization, Finsupp.single_eq_of_ne hpr, Nat.sub_zero]
    exact hv_le

private lemma prime_of_pocklington_ten {p k g : ℕ} (hp2 : 2 ≤ p) (_hk : 1 ≤ k)
    (hdvd : 10 ^ k ∣ p - 1) (hsq : p < (10 ^ k) ^ 2)
    (hflt : g ^ (p - 1) % p = 1)
    (hg2 : Nat.gcd (g ^ ((p - 1) / 2) % p - 1) p = 1)
    (hg5 : Nat.gcd (g ^ ((p - 1) / 5) % p - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hqsq : q ^ 2 ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have : Fact q.Prime := ⟨hq⟩
  have hmod_q : ∀ x : ℕ, ((x % p : ℕ) : ZMod q) = (x : ZMod q) := by
    intro x
    have h1 : x % p ≡ x [MOD q] := (Nat.mod_modEq x p).of_dvd hqp
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr h1
  have hgpow : ((g : ZMod q) ^ (p - 1)) = 1 := by
    have h1 := congrArg (Nat.cast (R := ZMod q)) hflt
    rw [hmod_q] at h1
    simpa using h1
  have hord_dvd : orderOf (g : ZMod q) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hgpow
  have hpow_dvd : ∀ r : ℕ, r.Prime → r ^ k ∣ p - 1 →
      Nat.gcd (g ^ ((p - 1) / r) % p - 1) p = 1 → r ^ k ∣ orderOf (g : ZMod q) := by
    intro r hr hrk hgcd
    by_contra hndvd
    have hdvd_div : orderOf (g : ZMod q) ∣ (p - 1) / r :=
      prime_dvd_div_of_not_pow_dvd hr hord_dvd hrk hndvd
    have hgdiv : (g : ZMod q) ^ ((p - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
    have hrem_pos : 1 ≤ g ^ ((p - 1) / r) % p := by
      by_contra h0
      have hz : g ^ ((p - 1) / r) % p = 0 := by omega
      have hzq : ((g ^ ((p - 1) / r) % p : ℕ) : ZMod q) = 0 := by simp [hz]
      rw [hmod_q, Nat.cast_pow, hgdiv] at hzq
      exact one_ne_zero hzq
    have hq_dvd_sub : q ∣ g ^ ((p - 1) / r) % p - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hrem_pos, hmod_q, Nat.cast_pow, hgdiv]
      simp
    have hq_dvd_gcd : q ∣ Nat.gcd (g ^ ((p - 1) / r) % p - 1) p := Nat.dvd_gcd hq_dvd_sub hqp
    rw [hgcd] at hq_dvd_gcd
    exact hq.ne_one (Nat.dvd_one.mp hq_dvd_gcd)
  have h2k : 2 ^ k ∣ p - 1 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) k) hdvd
  have h5k : 5 ^ k ∣ p - 1 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) k) hdvd
  have hord2 : 2 ^ k ∣ orderOf (g : ZMod q) := hpow_dvd 2 Nat.prime_two h2k hg2
  have hord5 : 5 ^ k ∣ orderOf (g : ZMod q) := hpow_dvd 5 (by decide) h5k hg5
  have hcop25 : Nat.Coprime (2 ^ k) (5 ^ k) := (by decide : Nat.Coprime 2 5).pow k k
  have hord10 : 10 ^ k ∣ orderOf (g : ZMod q) := by
    rw [show (10 : ℕ) ^ k = 2 ^ k * 5 ^ k by rw [← mul_pow]; norm_num]
    exact hcop25.mul_dvd_of_dvd_of_dvd hord2 hord5
  have hgne0 : (g : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by
      have : 10 ^ k ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
      have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
      omega)] at hgpow
    exact zero_ne_one hgpow
  have hflt_q : (g : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hgne0
  have hord_q : orderOf (g : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hflt_q
  have h10q : 10 ^ k ∣ q - 1 := dvd_trans hord10 hord_q
  have hq_gt : 10 ^ k < q := by
    have h1 := Nat.le_of_dvd (by have := hq.two_le; omega) h10q
    have := hq.two_le
    omega
  have hsq_lt : (10 ^ k) ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hq_gt (by decide)
  omega

/-! ### Part 3: Digit-block construction `[4|8][0|6]*8[0]^{k-1}1` and no-prime-substring proof -/

private def bitsTo06 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, mask => (if Nat.beq (Nat.mod mask 2) 1 then 6 else 0) :: bitsTo06 m (Nat.div mask 2)

private lemma bitsTo06_length (m mask : ℕ) : (bitsTo06 m mask).length = m := by
  induction m generalizing mask with
  | zero => rfl
  | succ m ih => simp [bitsTo06, ih]

private lemma bitsTo06_digits (m mask : ℕ) : ∀ d ∈ bitsTo06 m mask, d = 0 ∨ d = 6 := by
  induction m generalizing mask with
  | zero => intro d hd; cases hd
  | succ m ih =>
    intro d hd
    simp only [bitsTo06, List.mem_cons] at hd
    rcases hd with rfl | hrest
    · split_ifs <;> simp
    · exact ih _ d hrest

private def digitsOf (n lead mask : ℕ) : List ℕ :=
  let k := n / 2 + 1
  let mLen := n - k - 2
  1 :: (List.replicate (k - 1) 0 ++ (8 :: (bitsTo06 mLen mask ++ [lead])))

private def numOf (n lead mask : ℕ) : ℕ :=
  Nat.ofDigits 10 (digitsOf n lead mask)

private lemma ofDigits_replicate_zero (t : ℕ) :
    Nat.ofDigits 10 (List.replicate t 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, Nat.ofDigits, ih]

private lemma ofDigits_one_replicate_zero (t : ℕ) :
    Nat.ofDigits 10 (1 :: List.replicate t 0) = 1 := by
  simp [Nat.ofDigits]

private lemma even_not_prime_0468 (L : List ℕ) (hL : ∀ d ∈ L, d = 0 ∨ d = 4 ∨ d = 6 ∨ d = 8) :
    ¬ (Nat.ofDigits 10 L).Prime := by
  cases L with
  | nil => simp [Nat.ofDigits, Nat.not_prime_zero]
  | cons d rest =>
    intro hp
    have hd := hL d (List.mem_cons_self ..)
    simp only [Nat.ofDigits] at hp
    have hev : Even (d + 10 * Nat.ofDigits 10 rest) := by
      rw [even_iff_two_dvd]
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    have h2 := hp.even_iff.mp hev
    rcases hd with rfl | rfl | rfl | rfl <;> omega

private lemma ten_pow_mod_three (k : ℕ) : 10 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma ofDigits_digits_06_dvd_three (L : List ℕ) (hL : ∀ d ∈ L, d = 0 ∨ d = 6) :
    3 ∣ Nat.ofDigits 10 L := by
  rw [← value]
  exact divisible_by_three L hL

private lemma digitsOf_length {n lead mask : ℕ} (hn : 5 ≤ n) :
    (digitsOf n lead mask).length = n := by
  simp only [digitsOf, List.length_cons, List.length_append, List.length_replicate,
             bitsTo06_length, List.length_nil]
  omega

private lemma digits_numOf {n lead mask : ℕ} (_hn : 5 ≤ n) (hlead : lead = 4 ∨ lead = 8) :
    Nat.digits 10 (numOf n lead mask) = digitsOf n lead mask := by
  unfold numOf
  apply Nat.digits_ofDigits 10 (by omega)
  · intro d hd
    simp only [digitsOf, List.mem_cons, List.mem_append, List.mem_replicate,
               List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | ⟨_, rfl⟩ | rfl | hmid | rfl
    · omega
    · omega
    · omega
    · rcases bitsTo06_digits _ _ d hmid with rfl | rfl <;> omega
    · rcases hlead with rfl | rfl <;> omega
  · intro hne
    have hlast : (digitsOf n lead mask).getLast hne = lead := by
      simp only [digitsOf]
      have h1 : (List.replicate (n / 2 + 1 - 1) 0 ++ (8 :: (bitsTo06 (n - (n / 2 + 1) - 2) mask ++ [lead]))) ≠ [] := by
        simp
      rw [List.getLast_cons h1, List.getLast_append_of_ne_nil _ (by simp),
          List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (by simp),
          List.getLast_singleton]
    rw [hlast]
    rcases hlead with rfl | rfl <;> omega

private lemma numOf_props {n lead mask : ℕ} (hn : 5 ≤ n) (hlead : lead = 4 ∨ lead = 8) :
    let k := n / 2 + 1
    let p := numOf n lead mask
    2 ≤ p ∧ p < 10 ^ n ∧ 10 ^ k ∣ p - 1 ∧ p < (10 ^ k) ^ 2 ∧
      (Nat.digits 10 p).length = n ∧
      ∀ i l : ℕ, 0 < l → i + l ≤ n → l < n → ¬ (p / 10 ^ i % 10 ^ l).Prime := by
  intro k p
  have hdig : Nat.digits 10 p = digitsOf n lead mask := digits_numOf hn hlead
  have hlen : (Nat.digits 10 p).length = n := by rw [hdig, digitsOf_length hn]
  have hlt10n : p < 10 ^ n := by
    have hlt := Nat.ofDigits_lt_base_pow_length (b := 10) (l := digitsOf n lead mask) (by omega) (by
      intro d hd
      simp only [digitsOf, List.mem_cons, List.mem_append, List.mem_replicate,
                 List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | ⟨_, rfl⟩ | rfl | hmid | rfl
      · omega
      · omega
      · omega
      · rcases bitsTo06_digits _ _ d hmid with rfl | rfl <;> omega
      · rcases hlead with rfl | rfl <;> omega)
    rw [digitsOf_length hn] at hlt
    exact hlt
  have hsplit : digitsOf n lead mask =
      (1 :: List.replicate (k - 1) 0) ++ (8 :: (bitsTo06 (n - k - 2) mask ++ [lead])) := rfl
  have hp_eq : p = 1 + 10 ^ k * Nat.ofDigits 10 (8 :: (bitsTo06 (n - k - 2) mask ++ [lead])) := by
    change Nat.ofDigits 10 (digitsOf n lead mask) = _
    rw [hsplit, Nat.ofDigits_append, ofDigits_one_replicate_zero]
    have hlen1 : (1 :: List.replicate (k - 1) 0).length = k := by
      simp only [List.length_cons, List.length_replicate, k]; omega
    rw [hlen1]
  have hq_ge : 8 ≤ Nat.ofDigits 10 (8 :: (bitsTo06 (n - k - 2) mask ++ [lead])) := by
    simp only [Nat.ofDigits]; omega
  have hp2 : 2 ≤ p := by
    have hk1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    nlinarith
  have hdvd : 10 ^ k ∣ p - 1 := by
    refine ⟨Nat.ofDigits 10 (8 :: (bitsTo06 (n - k - 2) mask ++ [lead])), ?_⟩
    omega
  have hsq : p < (10 ^ k) ^ 2 := by
    have h2k : n < 2 * k := by dsimp [k]; omega
    calc p < 10 ^ n := hlt10n
      _ < 10 ^ (2 * k) := Nat.pow_lt_pow_right (by omega) h2k
      _ = (10 ^ k) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  refine ⟨hp2, hlt10n, hdvd, hsq, hlen, ?_⟩
  intro i l hl hil hln
  rw [← block_value, value, hdig]
  cases i with
  | zero =>
    rw [List.drop_zero]
    by_cases hlk : l ≤ k
    · have htake : (digitsOf n lead mask).take l = 1 :: List.replicate (l - 1) 0 := by
        rw [hsplit, List.take_append_of_le_length (by simp [k]; omega)]
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        simp only [List.take_succ_cons, List.take_replicate]
        congr 2
        omega
      rw [htake, ofDigits_one_replicate_zero]
      exact Nat.not_prime_one
    · have hklt : k < l := by omega
      have hprefix : (digitsOf n lead mask).take l =
          (1 :: List.replicate (k - 1) 0) ++ (8 :: (bitsTo06 (n - k - 2) mask).take (l - k - 1)) := by
        have hlen1 : (1 :: List.replicate (k - 1) 0).length = k := by
          simp only [List.length_cons, List.length_replicate, k]; omega
        rw [hsplit, List.take_append, List.take_of_length_le (by omega), hlen1]
        congr 1
        obtain ⟨s, hs⟩ : ∃ s, l - k = s + 1 := ⟨l - k - 1, by omega⟩
        rw [hs, List.take_succ_cons]
        congr 1
        have hsle : s ≤ (bitsTo06 (n - k - 2) mask).length := by
          rw [bitsTo06_length]; dsimp [k] at *; omega
        rw [List.take_append_of_le_length hsle]
        congr 1
      rw [hprefix, Nat.ofDigits_append, ofDigits_one_replicate_zero]
      have hlen1 : (1 :: List.replicate (k - 1) 0).length = k := by
        simp only [List.length_cons, List.length_replicate, k]; omega
      rw [hlen1]
      set t := Nat.ofDigits 10 ((bitsTo06 (n - k - 2) mask).take (l - k - 1))
      have h3t : 3 ∣ t := ofDigits_digits_06_dvd_three _ fun d hd =>
        bitsTo06_digits _ _ d (List.mem_of_mem_take hd)
      have hval : 1 + 10 ^ k * Nat.ofDigits 10 (8 :: (bitsTo06 (n - k - 2) mask).take (l - k - 1)) =
          1 + 10 ^ k * (8 + 10 * t) := rfl
      rw [hval]
      have h3dvd : 3 ∣ 1 + 10 ^ k * (8 + 10 * t) := by
        have hmod : (1 + 10 ^ k * (8 + 10 * t)) % 3 = 0 := by
          obtain ⟨u, hu⟩ := h3t
          rw [hu, Nat.add_mod, Nat.mul_mod, ten_pow_mod_three]
          omega
        exact Nat.dvd_of_mod_eq_zero hmod
      have hgt3 : 3 < 1 + 10 ^ k * (8 + 10 * t) := by
        have hk10 : 10 ≤ 10 ^ k := by
          calc 10 = 10 ^ 1 := (pow_one 10).symm
            _ ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
        nlinarith
      intro hp
      rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  | succ i' =>
    apply even_not_prime_0468
    intro d hd
    have hmem : d ∈ (digitsOf n lead mask).drop 1 := by
      have h1 := List.mem_of_mem_take hd
      rw [show i' + 1 = 1 + i' by omega, ← List.drop_drop] at h1
      exact List.mem_of_mem_drop h1
    simp only [digitsOf, List.drop_succ_cons, List.drop_zero, List.mem_append,
               List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with ⟨_, rfl⟩ | rfl | hmid | rfl
    · left; rfl
    · right; right; right; rfl
    · rcases bitsTo06_digits _ _ d hmid with rfl | rfl
      · left; rfl
      · right; right; left; rfl
    · rcases hlead with rfl | rfl
      · right; left; rfl
      · right; right; right; rfl

/-! ### Part 4: Certificate table and kernel verification for `5 ≤ n ≤ 234` -/

private def checkEntry (n lead mask g : ℕ) : Bool :=
  let p := numOf n lead mask
  let pm1 := Nat.sub p 1
  (Nat.beq lead 4 || Nat.beq lead 8) &&
  Nat.beq (powMod g pm1 p) 1 &&
  Nat.beq (gcdAux 1200 (Nat.sub (powMod g (Nat.div pm1 2) p) 1) p) 1 &&
  Nat.beq (gcdAux 1200 (Nat.sub (powMod g (Nat.div pm1 5) p) 1) p) 1

private def checkAllCerts : List (ℕ × ℕ × ℕ × ℕ) → ℕ → Bool
  | [], nextN => Nat.beq nextN 235
  | (n, lead, mask, g) :: rest, nextN =>
    Nat.beq n nextN && checkEntry n lead mask g && checkAllCerts rest (Nat.add nextN 1)

private def certTable : List (ℕ × ℕ × ℕ × ℕ) := [
  (5, 8, 0, 3),
  (6, 8, 0, 3),
  (7, 4, 0, 11),
  (8, 8, 1, 3),
  (9, 4, 2, 11),
  (10, 4, 0, 7),
  (11, 4, 2, 11),
  (12, 8, 0, 6),
  (13, 4, 1, 14),
  (14, 4, 1, 11),
  (15, 4, 0, 11),
  (16, 4, 1, 35),
  (17, 4, 18, 11),
  (18, 4, 9, 13),
  (19, 4, 9, 17),
  (20, 4, 10, 11),
  (21, 4, 3, 11),
  (22, 4, 21, 13),
  (23, 4, 12, 11),
  (24, 4, 10, 7),
  (25, 4, 9, 11),
  (26, 4, 1, 17),
  (27, 4, 3, 11),
  (28, 4, 31, 13),
  (29, 4, 0, 11),
  (30, 4, 22, 11),
  (31, 4, 59, 7),
  (32, 4, 20, 13),
  (33, 4, 77, 19),
  (34, 4, 10, 11),
  (35, 4, 31365, 11),
  (36, 4, 14867, 7),
  (37, 4, 39252, 13),
  (38, 4, 471, 7),
  (39, 8, 28080, 3),
  (40, 8, 118284, 6),
  (41, 4, 14910, 13),
  (42, 8, 147038, 3),
  (43, 4, 453302, 31),
  (44, 8, 265878, 3),
  (45, 8, 640967, 3),
  (46, 8, 408396, 3),
  (47, 4, 1303035, 14),
  (48, 8, 381345, 3),
  (49, 8, 889695, 3),
  (50, 4, 2284060, 22),
  (51, 4, 5516855, 13),
  (52, 8, 3466571, 3),
  (53, 4, 16647312, 11),
  (54, 8, 16445775, 3),
  (55, 4, 30932762, 23),
  (56, 8, 29033327, 6),
  (57, 4, 29774763, 11),
  (58, 8, 30841254, 3),
  (59, 4, 62858374, 31),
  (60, 4, 18892086, 17),
  (61, 8, 156916655, 3),
  (62, 4, 127841302, 11),
  (63, 8, 92273711, 3),
  (64, 4, 78621642, 11),
  (65, 8, 496832859, 3),
  (66, 4, 898386592, 17),
  (67, 4, 1656786582, 13),
  (68, 8, 286494927, 3),
  (69, 8, 158844179, 6),
  (70, 8, 3633257620, 3),
  (71, 4, 2957572769, 7),
  (72, 4, 217069388, 31),
  (73, 4, 8503597301, 7),
  (74, 8, 11091584469, 3),
  (75, 8, 7270385735, 3),
  (76, 4, 5963214428, 23),
  (77, 8, 22348161097, 3),
  (78, 8, 65726692075, 3),
  (79, 4, 125324373293, 11),
  (80, 8, 17618949788, 6),
  (81, 4, 183213003999, 17),
  (82, 8, 225666357956, 6),
  (83, 8, 467178743178, 3),
  (84, 8, 90411800485, 3),
  (85, 8, 32195617724, 3),
  (86, 4, 326994695907, 13),
  (87, 8, 123785327142, 7),
  (88, 4, 489012568987, 11),
  (89, 8, 1802389843322, 3),
  (90, 4, 3192634592176, 11),
  (91, 4, 7823163614103, 7),
  (92, 8, 8350056994137, 3),
  (93, 4, 12729095780108, 7),
  (94, 4, 8778757910386, 7),
  (95, 8, 3043442026041, 3),
  (96, 8, 14324467700850, 3),
  (97, 4, 67257795479029, 7),
  (98, 4, 29661802668652, 11),
  (99, 4, 55876540688733, 11),
  (100, 4, 61704571917517, 22),
  (101, 8, 104539495237709, 3),
  (102, 4, 83225511385054, 11),
  (103, 8, 360796192830225, 3),
  (104, 4, 361557198443104, 11),
  (105, 4, 355171907676356, 7),
  (106, 4, 1038965360768862, 7),
  (107, 4, 2152458543132104, 7),
  (108, 4, 490017502604240, 17),
  (109, 8, 3109723661693432, 3),
  (110, 8, 442599825775359, 7),
  (111, 4, 2122446384012261, 13),
  (112, 4, 8886532653252100, 11),
  (113, 8, 6022116459318910, 7),
  (114, 4, 449012719259560, 7),
  (115, 8, 9292242783824658, 6),
  (116, 8, 27490825908352284, 3),
  (117, 8, 48796586859924007, 3),
  (118, 4, 11046752619904783, 7),
  (119, 8, 125441684175317194, 6),
  (120, 8, 29659625891096814, 6),
  (121, 8, 113214323290074132, 3),
  (122, 4, 13314857839856646, 13),
  (123, 8, 408768088345663664, 3),
  (124, 4, 115834512856185245, 13),
  (125, 4, 270683057851001900, 11),
  (126, 4, 959638949559871887, 13),
  (127, 4, 2142136161001614807, 7),
  (128, 8, 1595170317563467721, 3),
  (129, 4, 2135473403039535396, 7),
  (130, 4, 3934043903242626036, 19),
  (131, 4, 3031912738475084719, 7),
  (132, 4, 5991729302451946265, 29),
  (133, 4, 12679118890376492261, 11),
  (134, 4, 9123865731908606662, 11),
  (135, 8, 29900138207222502869, 6),
  (136, 8, 14017852070948460378, 6),
  (137, 8, 49503591317716054809, 3),
  (138, 4, 14789992468131490080, 17),
  (139, 8, 103020552360507352922, 3),
  (140, 4, 132446067506232036035, 7),
  (141, 8, 241410027714489330769, 3),
  (142, 4, 148481812939747727531, 13),
  (143, 4, 184388937197880579047, 22),
  (144, 8, 402834770589088467918, 3),
  (145, 8, 412535849225971658384, 6),
  (146, 8, 560578834492141927565, 3),
  (147, 8, 2064631733728266095270, 3),
  (148, 4, 1514831689575490435845, 7),
  (149, 4, 3882687887231287264809, 7),
  (150, 8, 3431617816238093828553, 3),
  (151, 8, 9365395445752003355921, 3),
  (152, 8, 6454001033639810482128, 3),
  (153, 8, 13981589824424572914634, 3),
  (154, 4, 18080587326017893010066, 7),
  (155, 8, 20873628420772460826833, 3),
  (156, 8, 6446710565950166294599, 3),
  (157, 4, 48307137938195490677156, 7),
  (158, 8, 23396427432018993391016, 6),
  (159, 8, 31704587103598175572375, 3),
  (160, 8, 42411887655436978019552, 6),
  (161, 4, 58049013139841585415430, 7),
  (162, 4, 284978479243431397098467, 7),
  (163, 4, 171390248976032629754201, 13),
  (164, 8, 585502750037167243429151, 3),
  (165, 4, 1007072719978756977678845, 13),
  (166, 4, 882232632907476250590933, 7),
  (167, 8, 1811009461875406806176123, 3),
  (168, 8, 2136038519677056566014082, 7),
  (169, 8, 3399874736510617500424671, 3),
  (170, 8, 3479164082309275275227649, 3),
  (171, 8, 5470084173140330222342766, 3),
  (172, 4, 9144450639661204685001397, 11),
  (173, 4, 16123478753737110974588011, 7),
  (174, 8, 5581828719087955404588640, 3),
  (175, 4, 9638013172848734118730889, 11),
  (176, 8, 13273631485840018557929707, 3),
  (177, 4, 40328994583681292210284441, 11),
  (178, 8, 20126401326622135938697884, 3),
  (179, 4, 151410804232386947958589527, 11),
  (180, 8, 149542069384219215374873312, 3),
  (181, 4, 11776356869248521959972312, 19),
  (182, 4, 36489634620581484642013290, 7),
  (183, 4, 111916878353611748899112128, 13),
  (184, 4, 374764448581832870424490744, 23),
  (185, 8, 480768247032969897270506599, 3),
  (186, 4, 496999167647006048207331834, 7),
  (187, 4, 577821933938277846247676137, 11),
  (188, 4, 215644299208095955279950409, 7),
  (189, 8, 402196759224095456364970754, 3),
  (190, 8, 4666585310905442716691754514, 3),
  (191, 8, 479515445752942592473298159, 3),
  (192, 8, 8547136353192332731607017827, 3),
  (193, 4, 2650481034134564956289373946, 11),
  (194, 4, 1523608497781147904380402531, 11),
  (195, 4, 28905701977376530156829805724, 17),
  (196, 4, 10779334360897429180536579744, 7),
  (197, 8, 25664021423060526207970504887, 31),
  (198, 4, 42610518208879887109957679850, 19),
  (199, 4, 39119034250403344923734542354, 39),
  (200, 8, 153428620210132751775227519006, 3),
  (201, 8, 160983043577152218921796489517, 6),
  (202, 8, 234748036802375672196187479241, 3),
  (203, 8, 289756620049214297775349149225, 3),
  (204, 4, 104111654171042517448977575722, 7),
  (205, 8, 720954333989332176368824941598, 3),
  (206, 4, 839642337555928506932022583, 17),
  (207, 8, 756661688142317714677492016271, 3),
  (208, 8, 1778910860311315657121383298860, 3),
  (209, 4, 4890499230657126695078426930286, 13),
  (210, 8, 4443830539692751441216284032120, 3),
  (211, 8, 9752565065581145480873215045630, 3),
  (212, 4, 4724785347066204153058214043623, 11),
  (213, 8, 7362333755269904193711689074156, 3),
  (214, 4, 16033546297989719629633617243965, 7),
  (215, 8, 5530473139756629485042611265041, 3),
  (216, 8, 37210780878116881147545442027019, 3),
  (217, 4, 56752643105770644305068909123039, 11),
  (218, 8, 5479826480161904483935709485975, 3),
  (219, 4, 47457886665742441911077786183727, 11),
  (220, 4, 156420879549141994163847441702418, 11),
  (221, 8, 119526291611433160743965710190841, 3),
  (222, 8, 293334258015774682555602676674638, 3),
  (223, 4, 637279247341326046091387059713021, 11),
  (224, 8, 384636337443849459466280052969626, 3),
  (225, 8, 1115776626275725472890187694889473, 6),
  (226, 4, 112843465777109327689195022759416, 7),
  (227, 4, 721989987442715419069252981511685, 7),
  (228, 8, 1033063967667790143469122753359311, 6),
  (229, 8, 1257773264366325913476698971527818, 3),
  (230, 8, 1817694269780499892544964999143828, 3),
  (231, 4, 5844325300700140193428986562512716, 7),
  (232, 4, 2881076062943690218372171896810793, 11),
  (233, 4, 19938967410748597326472022889037568, 13),
  (234, 4, 3940460309535324798738505196675298, 7)
]

private theorem all_certs_ok : checkAllCerts certTable 5 = true := by decide +kernel

private lemma checkAllCerts_sound : ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (s : ℕ),
    checkAllCerts L s = true →
    ∀ n, s ≤ n → n < 235 → ∃ lead mask g, checkEntry n lead mask g = true := by
  intro L
  induction L with
  | nil =>
    intro s h n hsn hn235
    simp only [checkAllCerts, Nat.beq_eq] at h
    omega
  | cons e rest ih =>
    intro s h n hsn hn235
    rcases e with ⟨n0, lead, mask, g⟩
    simp only [checkAllCerts, Bool.and_eq_true, Nat.beq_eq] at h
    rcases eq_or_lt_of_le hsn with rfl | hlt
    · rw [← h.1.1]
      exact ⟨lead, mask, g, h.1.2⟩
    · exact ih (s + 1) h.2 n (by omega) hn235

private lemma powModAux_eq_gen : ∀ (fuel b e m acc : ℕ),
    0 < m → acc < m → e < 2 ^ fuel →
    powModAux fuel b e m acc = (acc * b ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e m acc _ hacc he
    have he0 : e = 0 := by omega
    subst he0
    simp only [powModAux, pow_zero, mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | succ f ih =>
    intro b e m acc hm hacc he
    unfold powModAux
    by_cases he0 : Nat.beq e 0 = true
    · rw [if_pos he0]
      have hez : e = 0 := Nat.beq_eq.mp he0
      subst hez
      simp only [pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · rw [if_neg he0]
      dsimp only
      have hdiv_lt : e / 2 < 2 ^ f := by
        rw [pow_succ'] at he; omega
      have hacc'_lt : (if Nat.beq (Nat.mod e 2) 1 = true then Nat.mod (Nat.mul acc b) m else acc) < m := by
        split_ifs
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m _ hm hacc'_lt hdiv_lt]
      have hbm : (Nat.mod (Nat.mul b b) m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq (b * b) m).pow (e / 2)
      have he_split : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : Nat.beq (Nat.mod e 2) 1 = true
      · rw [if_pos hodd]
        have hmod1 : e % 2 = 1 := Nat.beq_eq.mp hodd
        have h1 : ((acc * b) % m * ((b * b) % m) ^ (e / 2)) ≡ (acc * b) * (b * b) ^ (e / 2) [MOD m] :=
          (Nat.mod_modEq (acc * b) m).mul hbm
        have h2 : (acc * b) * (b * b) ^ (e / 2) = acc * b ^ e := by
          conv_rhs => rw [he_split, hmod1, pow_add, pow_one, pow_mul, sq]
          ring
        rw [h2] at h1
        exact h1
      · rw [if_neg hodd]
        have hmod0 : e % 2 = 0 := by
          have hne1 : e % 2 ≠ 1 := fun h => hodd (Nat.beq_eq.mpr h)
          have := Nat.mod_lt e (by decide : 0 < 2)
          omega
        have h1 : (acc * ((b * b) % m) ^ (e / 2)) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
          Nat.ModEq.mul_left acc hbm
        have h2 : acc * (b * b) ^ (e / 2) = acc * b ^ e := by
          conv_rhs => rw [he_split, hmod0, add_zero, pow_mul, sq]
        rw [h2] at h1
        exact h1

private lemma powMod_eq {b e m : ℕ} (hm : 1 < m) (he : e < 2 ^ 940) :
    powMod b e m = b ^ e % m := by
  unfold powMod
  change powModAux 940 (b % m) e m 1 = b ^ e % m
  rw [powModAux_eq_gen 940 (b % m) e m 1 (by omega) hm he, one_mul]
  exact (Nat.mod_modEq b m).pow e

private lemma exists_of_ge_five {n : ℕ} (hn5 : 5 ≤ n) (hn234 : n ≤ 234) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
      ∀ i l : ℕ, 0 < l → i + l ≤ n → l < n → ¬ (p / 10 ^ i % 10 ^ l).Prime := by
  obtain ⟨lead, mask, g, hchk⟩ := checkAllCerts_sound certTable 5 all_certs_ok n hn5 (by omega)
  unfold checkEntry at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hchk
  obtain ⟨⟨⟨hlead, hflt⟩, hg2⟩, hg5⟩ := hchk
  obtain ⟨hp2, hlt10n, hdvd, hsq, hlen, hsub⟩ := numOf_props hn5 hlead
  set p := numOf n lead mask
  change powMod g (p - 1) p = 1 at hflt
  change gcdAux 1200 (powMod g ((p - 1) / 2) p - 1) p = 1 at hg2
  change gcdAux 1200 (powMod g ((p - 1) / 5) p - 1) p = 1 at hg5
  have h16 : (16 : ℕ) = 2 ^ 4 := by decide
  have hlt940 : 4 * 234 < 940 := by omega
  have hp_lt_2 : p < 2 ^ 940 := by
    calc p < 10 ^ n := hlt10n
      _ ≤ 10 ^ 234 := Nat.pow_le_pow_right (by omega) hn234
      _ ≤ 16 ^ 234 := Nat.pow_le_pow_left (by omega) 234
      _ = (2 ^ 4) ^ 234 := by rw [h16]
      _ = 2 ^ (4 * 234) := (pow_mul 2 4 234).symm
      _ < 2 ^ 940 := Nat.pow_lt_pow_right (by omega) hlt940
  have hpm1_lt : p - 1 < 2 ^ 940 := by omega
  have hdiv2_lt : (p - 1) / 2 < 2 ^ 940 := lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt
  have hdiv5_lt : (p - 1) / 5 < 2 ^ 940 := lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt
  rw [powMod_eq (by omega) hpm1_lt] at hflt
  rw [powMod_eq (by omega) hdiv2_lt] at hg2
  rw [powMod_eq (by omega) hdiv5_lt] at hg5
  have hg2' : Nat.gcd (g ^ ((p - 1) / 2) % p - 1) p = 1 := gcd_eq_one_of_gcdAux hg2
  have hg5' : Nat.gcd (g ^ ((p - 1) / 5) % p - 1) p = 1 := gcd_eq_one_of_gcdAux hg5
  have hprime : p.Prime := prime_of_pocklington_ten hp2 (by omega) hdvd hsq hflt hg2' hg5'
  exact ⟨p, hprime, hlen, hsub⟩

end OMA.P_oeis_a089771_R1_H1

theorem OMA.solution : OMA.R_oeis_a089771_R1.H1 := by
  intro n hn0 hn234
  by_cases h5 : 5 ≤ n
  · exact OMA.P_oeis_a089771_R1_H1.exists_of_ge_five h5 hn234
  · interval_cases n
    · refine ⟨2, by norm_num, by decide, fun i l hl _ hlt => by omega⟩
    · refine ⟨19, by norm_num, by decide, fun i l hl hil hlt => ?_⟩
      have hi : i ≤ 1 := by omega
      interval_cases l
      interval_cases i <;> norm_num
    · refine ⟨409, by norm_num, by decide, fun i l hl hil hlt => ?_⟩
      have hi : i ≤ 2 := by omega
      interval_cases l <;> interval_cases i <;> first | omega | norm_num
    · refine ⟨4649, by norm_num, by decide, fun i l hl hil hlt => ?_⟩
      have hi : i ≤ 3 := by omega
      interval_cases l <;> interval_cases i <;> first | omega | norm_num
