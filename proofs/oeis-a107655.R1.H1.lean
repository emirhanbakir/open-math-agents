import OMAReductions.R_oeis_a107655_R1

-- Step oeis-a107655.R1.H1: hypothesis H1 of reduction oeis-a107655.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n : ℕ, 1 ≤ n → n < 17 → ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n

namespace OMA.P_oeis_a107655_R1_H1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
    if Nat.beq e 0 then acc
    else
      let acc' := if Nat.beq (Nat.mod e 2) 1 then Nat.mod (Nat.mul acc b) m else acc
      powModAux f (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m acc'

private def powMod (b e m : ℕ) : ℕ := powModAux 60 (Nat.mod b m) e m 1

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

private lemma powModAux_eq_gen : ∀ (fuel b e m acc : ℕ),
    0 < m → acc < m → e < 2 ^ fuel →
    powModAux fuel b e m acc = (acc * b ^ e) % m
  | 0, b, e, m, acc, _, hacc, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp only [powModAux, pow_zero, mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | f + 1, b, e, m, acc, hm, hacc, he => by
    unfold powModAux
    by_cases he0 : Nat.beq e 0 = true
    · rw [if_pos he0]
      have hez : e = 0 := Nat.beq_eq.mp he0
      subst hez
      simp only [pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · rw [if_neg he0]
      dsimp only
      have hdiv_lt : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
      have hacc'_lt : (if Nat.beq (Nat.mod e 2) 1 = true then Nat.mod (Nat.mul acc b) m else acc) < m := by
        split_ifs
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [powModAux_eq_gen f (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m _ hm hacc'_lt hdiv_lt]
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

private lemma powMod_eq {b e m : ℕ} (hm : 1 < m) (he : e < 2 ^ 60) :
    powMod b e m = b ^ e % m := by
  unfold powMod
  change powModAux 60 (b % m) e m 1 = b ^ e % m
  rw [powModAux_eq_gen 60 (b % m) e m 1 (by omega) hm he, one_mul]
  exact (Nat.mod_modEq b m).pow e

private lemma prime_dvd_div_of_not_pow_dvd {r k d N : ℕ} (hr : r.Prime)
    (hdN : d ∣ N) (hrkN : r ^ k ∣ N) (hndvd : ¬ r ^ k ∣ d) :
    d ∣ N / r := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hd0 : d ≠ 0 := fun h => hN0 (by simpa [h] using hdN)
  have hrN : r ∣ N := dvd_trans (dvd_pow_self r (fun hk0 => by
    subst hk0; exact hndvd (one_dvd d))) hrkN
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
    rw [hv_div]; omega
  · have hv_le := (Nat.factorization_le_iff_dvd hd0 hN0).mpr hdN p
    rw [Nat.factorization_div hrN, Finsupp.tsub_apply,
        hr.factorization, Finsupp.single_eq_of_ne hpr, Nat.sub_zero]
    exact hv_le

private lemma prime_of_lucas23 {p a b g : ℕ} (hp2 : 2 ≤ p) (hplt : p < 2 ^ 60)
    (heq : p - 1 = 2 ^ a * 3 ^ b)
    (hflt : powMod g (p - 1) p = 1)
    (hg2 : gcdAux 200 (powMod g ((p - 1) / 2) p - 1) p = 1)
    (hg3 : gcdAux 200 (powMod g ((p - 1) / 3) p - 1) p = 1) :
    p.Prime := by
  have hflt' : g ^ (p - 1) % p = 1 := by
    rwa [powMod_eq (by omega) (by omega)] at hflt
  have hg2' : Nat.gcd (g ^ ((p - 1) / 2) % p - 1) p = 1 := by
    rw [powMod_eq (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hg2
    exact gcd_eq_one_of_gcdAux hg2
  have hg3' : Nat.gcd (g ^ ((p - 1) / 3) % p - 1) p = 1 := by
    rw [powMod_eq (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hg3
    exact gcd_eq_one_of_gcdAux hg3
  by_contra hnp
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hqlt : q < p := lt_of_lt_of_le
    (show q < q ^ 2 by have := hq.two_le; nlinarith)
    (by have := Nat.minFac_sq_le_self (by omega) hnp; simpa [sq] using this)
  have : Fact q.Prime := ⟨hq⟩
  have hmod_q : ∀ x : ℕ, ((x % p : ℕ) : ZMod q) = (x : ZMod q) := fun x =>
    (ZMod.natCast_eq_natCast_iff _ _ q).mpr ((Nat.mod_modEq x p).of_dvd hqp)
  have hgpow : ((g : ZMod q) ^ (p - 1)) = 1 := by
    have h1 := congrArg (Nat.cast (R := ZMod q)) hflt'
    rw [hmod_q] at h1; simpa using h1
  have hord_dvd : orderOf (g : ZMod q) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hgpow
  have hpow_dvd : ∀ r k : ℕ, r.Prime → r ^ k ∣ p - 1 →
      Nat.gcd (g ^ ((p - 1) / r) % p - 1) p = 1 → r ^ k ∣ orderOf (g : ZMod q) := by
    intro r k hr hrk hgcd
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
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hrem_pos, hmod_q, Nat.cast_pow, hgdiv]; simp
    have hq_dvd_gcd : q ∣ Nat.gcd (g ^ ((p - 1) / r) % p - 1) p := Nat.dvd_gcd hq_dvd_sub hqp
    rw [hgcd] at hq_dvd_gcd
    exact hq.ne_one (Nat.dvd_one.mp hq_dvd_gcd)
  have h2a : 2 ^ a ∣ p - 1 := by rw [heq]; exact dvd_mul_right _ _
  have h3b : 3 ^ b ∣ p - 1 := by rw [heq]; exact dvd_mul_left _ _
  have hord2 : 2 ^ a ∣ orderOf (g : ZMod q) := hpow_dvd 2 a Nat.prime_two h2a hg2'
  have hord3 : 3 ^ b ∣ orderOf (g : ZMod q) := hpow_dvd 3 b (by decide) h3b hg3'
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
  have hord_pm1 : p - 1 ∣ orderOf (g : ZMod q) := by
    rw [heq]; exact hcop23.mul_dvd_of_dvd_of_dvd hord2 hord3
  have hgne0 : (g : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hgpow
    exact zero_ne_one hgpow
  have hord_q : orderOf (g : ZMod q) ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hgne0)
  have hle : p - 1 ≤ q - 1 :=
    Nat.le_of_dvd (by have := hq.two_le; omega) (dvd_trans hord_pm1 hord_q)
  omega

private lemma card_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [h.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

private lemma card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_divisors_prime {p : ℕ} (hp : p.Prime) :
    p.divisors.card = 2 := by
  simpa using card_divisors_prime_pow (k := 1) hp

private lemma witness_prime {p n : ℕ} (hp : p.Prime) (hval : p - 1 = 2 ^ n) (hlt : p < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  refine ⟨p, hp.one_lt, ?_, hlt⟩
  rw [Nat.totient_prime hp, card_divisors_prime hp, hval]

private lemma witness_two_pow_prime {a p n : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hp2 : 2 < p)
    (hval : 2 ^ (a - 1) * (p - 1) = (2 * (a + 1)) ^ n) (hlt : 2 ^ a * p < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  have hcop : Nat.Coprime (2 ^ a) p :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left a
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  refine ⟨2 ^ a * p, by have := hp.two_le; nlinarith, ?_, hlt⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha, Nat.totient_prime hp,
      card_divisors_mul_coprime hcop, card_divisors_prime_pow Nat.prime_two,
      card_divisors_prime hp]
  simpa [Nat.mul_comm] using hval

private lemma witness_prime_mul_prime {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hval : (p - 1) * (q - 1) = 4 ^ n) (hlt : p * q < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  refine ⟨p * q, by have := hp.two_le; have := hq.two_le; nlinarith, ?_, hlt⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq,
      card_divisors_mul_coprime hcop, card_divisors_prime hp, card_divisors_prime hq]
  simpa using hval

private lemma witness_23_prime {a b p n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime) (hp3 : 3 < p)
    (hval : 2 ^ (a - 1) * (2 * 3 ^ (b - 1)) * (p - 1) = (2 * (a + 1) * (b + 1)) ^ n)
    (hlt : 2 ^ a * 3 ^ b * p < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
  have hcop2p : Nat.Coprime (2 ^ a) p :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left a
  have hcop3p : Nat.Coprime (3 ^ b) p :=
    ((Nat.coprime_primes (by decide) hp).mpr (by omega)).pow_left b
  have hcop23p : Nat.Coprime (2 ^ a * 3 ^ b) p := hcop2p.mul_left hcop3p
  refine ⟨2 ^ a * 3 ^ b * p, by
    have hpos : 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_pos (by positivity) (by positivity)
    nlinarith, ?_, hlt⟩
  rw [Nat.totient_mul hcop23p, Nat.totient_mul hcop23,
      Nat.totient_prime_pow Nat.prime_two ha,
      Nat.totient_prime_pow (by decide : Nat.Prime 3) hb,
      Nat.totient_prime hp,
      card_divisors_mul_coprime hcop23p, card_divisors_mul_coprime hcop23,
      card_divisors_prime_pow Nat.prime_two,
      card_divisors_prime_pow (by decide : Nat.Prime 3),
      card_divisors_prime hp]
  have hd : (a + 1) * (b + 1) * 2 = 2 * (a + 1) * (b + 1) := by ring
  rw [hd]
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hval

private lemma witness_2_pq {a p q n : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hne : p ≠ q)
    (hval : 2 ^ (a - 1) * (p - 1) * (q - 1) = (4 * (a + 1)) ^ n)
    (hlt : 2 ^ a * p * q < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  have hcop2p : Nat.Coprime (2 ^ a) p :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left a
  have hcop2q : Nat.Coprime (2 ^ a) q :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left a
  have hcoppq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hcop2pq : Nat.Coprime (2 ^ a * p) q := hcop2q.mul_left hcoppq
  refine ⟨2 ^ a * p * q, by
    have hpos : 1 ≤ 2 ^ a * p := Nat.mul_pos (by positivity) hp.pos
    nlinarith, ?_, hlt⟩
  rw [Nat.totient_mul hcop2pq, Nat.totient_mul hcop2p,
      Nat.totient_prime_pow Nat.prime_two ha,
      Nat.totient_prime hp, Nat.totient_prime hq,
      card_divisors_mul_coprime hcop2pq, card_divisors_mul_coprime hcop2p,
      card_divisors_prime_pow Nat.prime_two,
      card_divisors_prime hp, card_divisors_prime hq]
  have hd : (a + 1) * 2 * 2 = 4 * (a + 1) := by ring
  rw [hd]
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hval

private theorem prime_5038849 : Nat.Prime 5038849 :=
  prime_of_lucas23 (a := 8) (b := 9) (g := 29) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1088391169 : Nat.Prime 1088391169 :=
  prime_of_lucas23 (a := 11) (b := 12) (g := 11) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_123834728449 : Nat.Prime 123834728449 :=
  prime_of_lucas23 (a := 21) (b := 10) (g := 7) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_17832200896513 : Nat.Prime 17832200896513 :=
  prime_of_lucas23 (a := 25) (b := 12) (g := 19) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_3851755393646593 : Nat.Prime 3851755393646593 :=
  prime_of_lucas23 (a := 28) (b := 15) (g := 5) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.P_oeis_a107655_R1_H1

open OMA.P_oeis_a107655_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a107655_R1.H1 := by
  intro n hn1 hn17
  interval_cases n
  · exact witness_prime (p := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_prime (p := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_two_pow_prime (a := 2) (p := 109) (by omega) (by norm_num) (by omega) (by norm_num) (by norm_num)
  · exact witness_prime (p := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_two_pow_prime (a := 2) (p := 3889) (by omega) (by norm_num) (by omega) (by norm_num) (by norm_num)
  · exact witness_two_pow_prime (a := 3) (p := 65537) (by omega) (by norm_num) (by omega) (by norm_num) (by norm_num)
  · exact witness_two_pow_prime (a := 2) (p := 139969) (by omega) (by norm_num) (by omega) (by norm_num) (by norm_num)
  · exact witness_prime (p := 257) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_two_pow_prime (a := 2) (p := 5038849) (by omega) prime_5038849 (by omega) (by norm_num) (by norm_num)
  · exact witness_prime_mul_prime (p := 17) (q := 65537) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
  · exact witness_23_prime (a := 1) (b := 2) (p := 123834728449) (by omega) (by omega) prime_123834728449 (by omega) (by norm_num) (by norm_num)
  · exact witness_two_pow_prime (a := 2) (p := 1088391169) (by omega) prime_1088391169 (by omega) (by norm_num) (by norm_num)
  · exact witness_23_prime (a := 1) (b := 2) (p := 17832200896513) (by omega) (by omega) prime_17832200896513 (by omega) (by norm_num) (by norm_num)
  · exact witness_2_pq (a := 2) (p := 37) (q := 17832200896513) (by omega) (by norm_num) prime_17832200896513 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  · exact witness_23_prime (a := 2) (b := 1) (p := 3851755393646593) (by omega) (by omega) prime_3851755393646593 (by omega) (by norm_num) (by norm_num)
  · exact witness_prime (p := 65537) (by norm_num) (by norm_num) (by norm_num)
