import Target
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Part 1: Fast binary modular exponentiation and Lucas primality certificates

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, n, m =>
    if n = 0 then 1 % m
    else
      let half := modPowAux fuel a (n / 2) m
      let sq := (half * half) % m
      if n % 2 = 0 then sq else (sq * a) % m

private def modPow (a n m : ℕ) : ℕ := modPowAux 40 a n m

private lemma modPowAux_eq : ∀ (fuel a n m : ℕ), n < 2 ^ fuel → modPowAux fuel a n m = a ^ n % m
  | 0, a, n, m, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; simp [modPowAux]
  | fuel + 1, a, n, m, hn => by
    unfold modPowAux
    split_ifs with h0 heven
    · subst h0; simp
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hn
        omega
      rw [modPowAux_eq fuel a (n / 2) m hlt]
      have hn2 : n = n / 2 + n / 2 := by omega
      conv_rhs => rw [hn2, pow_add]
      rw [Nat.mul_mod]
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hn
        omega
      rw [modPowAux_eq fuel a (n / 2) m hlt]
      have hn2 : n = n / 2 + n / 2 + 1 := by omega
      conv_rhs => rw [hn2, pow_succ, pow_add]
      simp [Nat.mul_mod]

private lemma modPow_eq {a n m : ℕ} (hn : n < 2 ^ 40) : modPow a n m = a ^ n % m :=
  modPowAux_eq 40 a n m hn

private lemma zmod_pow_eq_one_of_modPow {p a n : ℕ} (hp : 1 < p) (hn : n < 2 ^ 40)
    (h : modPow a n p = 1) : ((a : ZMod p) ^ n) = 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [modPow_eq hn] at h
  have h1 : ((a ^ n % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]
  rw [ZMod.natCast_mod] at h1
  simpa using h1

private lemma zmod_pow_ne_one_of_modPow {p a n : ℕ} (hp : 1 < p) (hn : n < 2 ^ 40)
    (h : modPow a n p ≠ 1) : ((a : ZMod p) ^ n) ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  intro heq
  apply h
  rw [modPow_eq hn]
  have h1 : ((a ^ n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have h2 := congrArg ZMod.val h1
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hp] at h2
  exact h2

private lemma prime_dvd_pow_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List (ℕ × ℕ)}, (∀ x ∈ l, x.1.Prime) →
      q ∣ (l.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ l, q = x.1
  | [], _, hdvd => by
      simp at hdvd
      exact absurd hdvd hq.ne_one
  | x :: xs, hpr, hdvd => by
      simp only [List.map_cons, List.prod_cons] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
        have hx : x.1.Prime := hpr x (by simp)
        rcases hx.eq_one_or_self_of_dvd q hqx with hq1 | hqe
        · exact absurd hq1 hq.ne_one
        · exact ⟨x, by simp, hqe⟩
      · rcases prime_dvd_pow_prod hq (fun y hy => hpr y (by simp [hy])) h2 with ⟨y, hy, rfl⟩
        exact ⟨y, by simp [hy], rfl⟩

private theorem lucas_cert (p a : ℕ) (facs : List (ℕ × ℕ))
    (hp1 : 1 < p) (hp_lt : p < 2 ^ 40)
    (hprod : p - 1 = (facs.map (fun x => x.1 ^ x.2)).prod)
    (hprimes : ∀ x ∈ facs, x.1.Prime)
    (h1 : modPow a (p - 1) p = 1)
    (h2 : facs.all (fun x => modPow a ((p - 1) / x.1) p != 1) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) (zmod_pow_eq_one_of_modPow hp1 (by omega) h1)
  intro q hq hqdvd
  rw [hprod] at hqdvd
  rcases prime_dvd_pow_prod hq hprimes hqdvd with ⟨x, hx, rfl⟩
  have hne : modPow a ((p - 1) / x.1) p ≠ 1 := by
    have := List.all_eq_true.mp h2 x hx
    simpa using this
  have hdiv_lt : (p - 1) / x.1 < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  exact zmod_pow_ne_one_of_modPow hp1 hdiv_lt hne

private lemma prime_1231 : Nat.Prime 1231 :=
  lucas_cert 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_1451 : Nat.Prime 1451 :=
  lucas_cert 1451 2 [(2, 1), (5, 2), (29, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_1613 : Nat.Prime 1613 :=
  lucas_cert 1613 3 [(2, 2), (13, 1), (31, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_1913 : Nat.Prime 1913 :=
  lucas_cert 1913 3 [(2, 3), (239, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_2113 : Nat.Prime 2113 :=
  lucas_cert 2113 5 [(2, 6), (3, 1), (11, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_2143 : Nat.Prime 2143 :=
  lucas_cert 2143 3 [(2, 1), (3, 2), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_2731 : Nat.Prime 2731 :=
  lucas_cert 2731 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_2857 : Nat.Prime 2857 :=
  lucas_cert 2857 11 [(2, 3), (3, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_6529 : Nat.Prime 6529 :=
  lucas_cert 6529 7 [(2, 7), (3, 1), (17, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_8191 : Nat.Prime 8191 :=
  lucas_cert 8191 17 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_8707 : Nat.Prime 8707 :=
  lucas_cert 8707 5 [(2, 1), (3, 1), (1451, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl; norm_num; norm_num; exact prime_1451)
    (by decide) (by decide)

private lemma prime_11119 : Nat.Prime 11119 :=
  lucas_cert 11119 3 [(2, 1), (3, 1), (17, 1), (109, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_43691 : Nat.Prime 43691 :=
  lucas_cert 43691 6 [(2, 1), (5, 1), (17, 1), (257, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_86171 : Nat.Prime 86171 :=
  lucas_cert 86171 7 [(2, 1), (5, 1), (7, 1), (1231, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl; norm_num; norm_num; norm_num; exact prime_1231)
    (by decide) (by decide)

private lemma prime_122921 : Nat.Prime 122921 :=
  lucas_cert 122921 3 [(2, 3), (5, 1), (7, 1), (439, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_131071 : Nat.Prime 131071 :=
  lucas_cert 131071 3 [(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma prime_2931542417 : Nat.Prime 2931542417 :=
  lucas_cert 2931542417 3 [(2, 4), (11, 1), (1913, 1), (8707, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl; norm_num; norm_num; exact prime_1913; exact prime_8707)
    (by decide) (by decide)

-- Part 2: Squarefree-ness of products of distinct primes

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l
  | [], _, hdvd => by
      simp at hdvd
      exact absurd hdvd hq.ne_one
  | r :: rs, hpr, hdvd => by
      simp only [List.prod_cons] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · have hr : r.Prime := hpr r (by simp)
        rcases hr.eq_one_or_self_of_dvd q h1 with hq1 | rfl
        · exact absurd hq1 hq.ne_one
        · simp
      · exact List.mem_cons_of_mem r (prime_dvd_list_prod hq (fun x hx => hpr x (by simp [hx])) h2)

private lemma no_sq_dvd_prod_distinct_primes :
    ∀ (l : List ℕ), (∀ r ∈ l, r.Prime) → l.Nodup →
      ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ l.prod
  | [], _, _, q, hq, hdvd => by
      simp at hdvd
      exact hq.ne_one hdvd
  | r :: rs, hpr, hnd, q, hq, hdvd => by
      rw [List.nodup_cons] at hnd
      have hr : r.Prime := hpr r (by simp)
      have hprs : ∀ x ∈ rs, x.Prime := fun x hx => hpr x (by simp [hx])
      simp only [List.prod_cons] at hdvd
      by_cases hqr : q = r
      · subst hqr
        have : q * q ∣ q * rs.prod := by simpa [sq] using hdvd
        have hqrs : q ∣ rs.prod := (Nat.mul_dvd_mul_iff_left hq.pos).mp this
        exact hnd.1 (prime_dvd_list_prod hq hprs hqrs)
      · have hcop : Nat.Coprime (q ^ 2) r := ((hq.coprime_iff_not_dvd).mpr (by
          intro h
          rcases hr.eq_one_or_self_of_dvd q h with h1 | h2
          · exact hq.ne_one h1
          · exact hqr h2)).pow_left 2
        have hqrs : q ^ 2 ∣ rs.prod := hcop.dvd_of_dvd_mul_left hdvd
        exact no_sq_dvd_prod_distinct_primes rs hprs hnd.2 q hq hqrs

-- Part 3: Practicality via coverable divisor sets (Stewart sufficiency)

private def Coverable (A : Finset ℕ) : Prop :=
  ∀ t ≤ A.sum id, ∃ s ⊆ A, ∑ d ∈ s, d = t

private def geomSum (k e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (e + 1), k ^ i

private lemma geomSum_zero (k : ℕ) : geomSum k 0 = 1 := by
  simp [geomSum]

private lemma geomSum_succ (k e : ℕ) : geomSum k (e + 1) = geomSum k e + k ^ (e + 1) := by
  simp [geomSum, Finset.sum_range_succ]

private lemma pow_le_geomSum (k e : ℕ) : k ^ e ≤ geomSum k e := by
  cases e with
  | zero => simp [geomSum]
  | succ e =>
    rw [geomSum_succ]
    omega

private lemma mul_geomSum_eq (k e : ℕ) (hk : 1 ≤ k) :
    (k - 1) * geomSum k e + 1 = k ^ (e + 1) := by
  induction e with
  | zero =>
    simp [geomSum]
    omega
  | succ e ih =>
    rw [geomSum_succ, mul_add, add_assoc, add_comm ((k - 1) * k ^ (e + 1)) 1, ← add_assoc, ih]
    have h1 : k ^ (e + 1) + (k - 1) * k ^ (e + 1) = k * k ^ (e + 1) := by
      have : 1 + (k - 1) = k := by omega
      calc k ^ (e + 1) + (k - 1) * k ^ (e + 1)
          = (1 + (k - 1)) * k ^ (e + 1) := by ring
        _ = k * k ^ (e + 1) := by rw [this]
    rw [h1, ← pow_succ']

private lemma coverable_pow_step {A : Finset ℕ} {a k : ℕ}
    (hA : Coverable A) (hdiv : ∀ d ∈ A, d ∣ a)
    (hk1 : 1 < k) (hcop : Nat.Coprime a k) (hle : k ≤ A.sum id + 1) :
    ∀ e : ℕ, ∃ B : Finset ℕ,
      (∀ x ∈ B, ∃ j ≤ e, ∃ d ∈ A, x = k ^ j * d) ∧
      Coverable B ∧
      B.sum id = A.sum id * geomSum k e := by
  intro e
  induction e with
  | zero =>
    refine ⟨A, ?_, hA, ?_⟩
    · intro x hx
      exact ⟨0, le_refl 0, x, hx, by simp⟩
    · simp [geomSum_zero]
  | succ e ih =>
    rcases ih with ⟨B, hBmem, hBcov, hBsum⟩
    let step := k ^ (e + 1)
    have hstep_pos : 0 < step := pow_pos (by omega) _
    have hinj : Function.Injective (fun d => step * d) := fun x y h =>
      Nat.eq_of_mul_eq_mul_left hstep_pos h
    have hdisj : Disjoint B (A.image (fun d => step * d)) := by
      rw [Finset.disjoint_left]
      intro x hxB hxI
      rcases hBmem x hxB with ⟨j, hjle, d1, hd1A, rfl⟩
      rcases Finset.mem_image.mp hxI with ⟨d2, _, hxeq⟩
      have hkj_pos : 0 < k ^ j := pow_pos (by omega) _
      have heq : k ^ j * d1 = k ^ j * (k ^ (e + 1 - j) * d2) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
        exact hxeq.symm
      have hd1_eq : d1 = k ^ (e + 1 - j) * d2 := Nat.eq_of_mul_eq_mul_left hkj_pos heq
      have hkd1 : k ∣ d1 := by
        have hpos : 1 ≤ e + 1 - j := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hpos
        rw [hd1_eq, hr, pow_add, pow_one, mul_assoc]
        exact dvd_mul_right k _
      have hka : k ∣ a := dvd_trans hkd1 (hdiv d1 hd1A)
      have hk1' : k ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hka (dvd_refl k)
      have := Nat.le_of_dvd (by decide) hk1'
      omega
    let C := B ∪ A.image (fun d => step * d)
    have hI_sum : (A.image (fun d => step * d)).sum id = step * A.sum id := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      simp only [id_eq, Finset.mul_sum]
    have hCsum : C.sum id = A.sum id * geomSum k (e + 1) := by
      rw [Finset.sum_union hdisj, hBsum, hI_sum, geomSum_succ, mul_add]
      ring
    have hstep_le : step ≤ B.sum id + 1 := by
      rw [hBsum]
      have hk_sub : k - 1 ≤ A.sum id := by omega
      have hmul := Nat.mul_le_mul_right (geomSum k e) hk_sub
      have hgs := mul_geomSum_eq k e (by omega)
      omega
    refine ⟨C, ?_, ?_, hCsum⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxB | hxI
      · rcases hBmem x hxB with ⟨j, hjle, d, hdA, rfl⟩
        exact ⟨j, by omega, d, hdA, rfl⟩
      · rcases Finset.mem_image.mp hxI with ⟨d, hdA, rfl⟩
        exact ⟨e + 1, le_refl _, d, hdA, rfl⟩
    · intro t ht
      rw [hCsum, geomSum_succ, mul_add] at ht
      let u := min (t / step) (A.sum id)
      have hu_le_div : u ≤ t / step := min_le_left _ _
      have hu_le_A : u ≤ A.sum id := min_le_right _ _
      have hsu_le_t : step * u ≤ t := by
        calc step * u ≤ step * (t / step) := Nat.mul_le_mul_left step hu_le_div
          _ ≤ t := Nat.mul_div_le t step
      let r := t - step * u
      have hr_le_B : r ≤ B.sum id := by
        by_cases hcase : t / step ≤ A.sum id
        · have hu_eq : u = t / step := min_eq_left hcase
          have hr_eq : r = t % step := by
            dsimp [r]; rw [hu_eq]
            have := Nat.div_add_mod t step
            omega
          have hmod_lt : t % step < step := Nat.mod_lt t hstep_pos
          omega
        · have hu_eq : u = A.sum id := min_eq_right (le_of_not_ge hcase)
          dsimp [r]; rw [hu_eq, hBsum]
          have : step * A.sum id = A.sum id * k ^ (e + 1) := by dsimp [step]; ring
          omega
      rcases hA u hu_le_A with ⟨s1, hs1A, hs1sum⟩
      rcases hBcov r hr_le_B with ⟨s2, hs2B, hs2sum⟩
      refine ⟨s2 ∪ s1.image (fun d => step * d), ?_, ?_⟩
      · exact Finset.union_subset (hs2B.trans Finset.subset_union_left)
          ((Finset.image_subset_image hs1A).trans Finset.subset_union_right)
      · have hsdisj : Disjoint s2 (s1.image (fun d => step * d)) :=
          Disjoint.mono hs2B (Finset.image_subset_image hs1A) hdisj
        rw [Finset.sum_union hsdisj, hs2sum,
            Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.mul_sum, hs1sum]
        omega

private def checkPracticalList : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | a, sig, (k, e) :: rest =>
      decide (1 < k ∧ Nat.Coprime a k ∧ k ≤ sig + 1) &&
      checkPracticalList (a * k ^ e) (sig * geomSum k e) rest

private lemma coverable_of_checkList :
    ∀ (facs : List (ℕ × ℕ)) (a : ℕ) (A : Finset ℕ),
      Coverable A → (∀ d ∈ A, d ∣ a) → a ≤ A.sum id →
      checkPracticalList a (A.sum id) facs = true →
      ∃ B : Finset ℕ,
        (∀ d ∈ B, d ∣ a * (facs.map (fun x => x.1 ^ x.2)).prod) ∧
        Coverable B ∧
        a * (facs.map (fun x => x.1 ^ x.2)).prod ≤ B.sum id
  | [], a, A, hA, hdiv, hale, _ => by
      refine ⟨A, ?_, hA, ?_⟩
      · simpa using hdiv
      · simpa using hale
  | (k, e) :: rest, a, A, hA, hdiv, hale, hcheck => by
      simp only [checkPracticalList, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨hk1, hcop, hle⟩, hrest⟩
      rcases coverable_pow_step hA hdiv hk1 hcop hle e with ⟨B, hBmem, hBcov, hBsum⟩
      have hBdiv : ∀ x ∈ B, x ∣ a * k ^ e := by
        intro x hx
        rcases hBmem x hx with ⟨j, hjle, d, hdA, rfl⟩
        rw [mul_comm]
        exact mul_dvd_mul (hdiv d hdA) (pow_dvd_pow k hjle)
      have hB_le : a * k ^ e ≤ B.sum id := by
        rw [hBsum]
        exact Nat.mul_le_mul hale (pow_le_geomSum k e)
      rw [← hBsum] at hrest
      rcases coverable_of_checkList rest (a * k ^ e) B hBcov hBdiv hB_le hrest with
        ⟨C, hCdiv, hCcov, hCle⟩
      refine ⟨C, ?_, hCcov, ?_⟩
      · intro d hd
        have := hCdiv d hd
        simpa [mul_assoc] using this
      · simpa [mul_assoc] using hCle

private theorem jacksonPractical_of_factors (m : ℕ) (facs : List (ℕ × ℕ))
    (hm0 : 0 < m)
    (hprod : m = (facs.map (fun x => x.1 ^ x.2)).prod)
    (hcheck : checkPracticalList 1 1 facs = true) :
    jacksonPractical m := by
  have h1cov : Coverable ({1} : Finset ℕ) := by
    intro t ht
    simp at ht
    interval_cases t
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, Finset.Subset.refl _, by simp⟩
  have h1div : ∀ d ∈ ({1} : Finset ℕ), d ∣ 1 := by simp
  have h1sum : ({1} : Finset ℕ).sum id = 1 := by simp
  rw [← h1sum] at hcheck
  rcases coverable_of_checkList facs 1 {1} h1cov h1div (by simp) hcheck with
    ⟨B, hBdiv, hBcov, hBle⟩
  simp only [one_mul, ← hprod] at hBdiv hBle
  refine ⟨hm0, ?_⟩
  intro t _ htm
  rcases hBcov t (htm.trans hBle) with ⟨s, hsB, hssum⟩
  refine ⟨s, ?_, hssum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hBdiv d (hsB hd), Nat.ne_of_gt hm0⟩

-- Part 4: Non-practicality via the divisor-gap lemma

private lemma no_prime_dvd_le (b K : ℕ)
    (h : (List.range (K - 1)).all (fun i => b % (i + 2) != 0) = true) :
    ∀ p : ℕ, p.Prime → p ∣ b → K < p := by
  intro p hp hpb
  by_contra hle
  push Not at hle
  have hp2 : 2 ≤ p := hp.two_le
  have hmem : p - 2 ∈ List.range (K - 1) := by
    rw [List.mem_range]
    omega
  have hmod := List.all_eq_true.mp h (p - 2) hmem
  have hne : b % p ≠ 0 := by
    have : p - 2 + 2 = p := by omega
    rw [this] at hmod
    simpa using hmod
  exact hne (Nat.mod_eq_zero_of_dvd hpb)

private lemma not_jacksonPractical_of_gap (m a b S : ℕ)
    (hm : m = a * b) (ha0 : 0 < a) (_hb0 : 0 < b)
    (hS : ∑ d ∈ a.divisors, d = S)
    (hSm : S + 1 ≤ m)
    (hgap : ∀ p : ℕ, p.Prime → p ∣ b → S + 1 < p) :
    ¬ jacksonPractical m := by
  intro hprac
  rcases hprac.2 (S + 1) (by omega) hSm with ⟨s, hsm, hssum⟩
  have hsa : s ⊆ a.divisors := by
    intro d hd
    have hdm : d ∈ m.divisors := hsm hd
    rw [Nat.mem_divisors] at hdm
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm.1 (by omega)
    have hd_le : d ≤ S + 1 := by
      calc d ≤ ∑ x ∈ s, x := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
        _ = S + 1 := hssum
    have hcop : Nat.Coprime d b := by
      by_contra hnc
      have hg1 : Nat.gcd d b ≠ 1 := hnc
      let p := (Nat.gcd d b).minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hpg : p ∣ Nat.gcd d b := Nat.minFac_dvd _
      have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_left d b)
      have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_right d b)
      have hp_le : p ≤ d := Nat.le_of_dvd hd_pos hpd
      have hp_gt : S + 1 < p := hgap p hp hpb
      omega
    have hda : d ∣ a := by
      have : d ∣ a * b := hm ▸ hdm.1
      exact (hcop.dvd_of_dvd_mul_right this)
    exact Nat.mem_divisors.mpr ⟨hda, Nat.ne_of_gt ha0⟩
  have hle : ∑ d ∈ s, d ≤ ∑ d ∈ a.divisors, d :=
    Finset.sum_le_sum_of_subset hsa
  omega

-- Part 5: Helper lemmas for the 3 elimination routes for p < 103

private lemma not_repeated_of_practical_div (p q : ℕ) (facs : List (ℕ × ℕ))
    (hq : q.Prime) (hq2 : q ^ 2 ∣ 2 ^ p - 2)
    (hpos : 0 < (2 ^ p - 2) / q)
    (hprod : (2 ^ p - 2) / q = (facs.map (fun x => x.1 ^ x.2)).prod)
    (hcheck : checkPracticalList 1 1 facs = true) :
    ¬ jacksonRepeated p := by
  intro hrep
  have hnot := hrep.1.2.2 q hq hq2
  exact hnot (jacksonPractical_of_factors ((2 ^ p - 2) / q) facs hpos hprod hcheck)

private lemma not_repeated_of_gap6 (p : ℕ)
    (hmul : 2 ^ p - 2 = 6 * ((2 ^ p - 2) / 6))
    (hb0 : 0 < (2 ^ p - 2) / 6)
    (h13 : 13 ≤ 2 ^ p - 2)
    (hcheck : (List.range 12).all (fun i => ((2 ^ p - 2) / 6) % (i + 2) != 0) = true) :
    ¬ jacksonRepeated p := by
  intro hrep
  have hnot := not_jacksonPractical_of_gap (2 ^ p - 2) 6 ((2 ^ p - 2) / 6) 12
    hmul (by decide) hb0 (by decide) h13 (no_prime_dvd_le _ 13 hcheck)
  exact hnot hrep.1.2.1

private lemma not_repeated_of_squarefree (p : ℕ) (l : List ℕ)
    (hprod : 2 ^ p - 2 = l.prod)
    (hprimes : ∀ r ∈ l, r.Prime)
    (hnodup : l.Nodup) :
    ¬ jacksonRepeated p := by
  intro hrep
  rcases hrep.2 with ⟨q, hq, hq2⟩
  rw [hprod] at hq2
  exact no_sq_dvd_prod_distinct_primes l hprimes hnodup q hq hq2

-- Part 6: Proof for p = 103

private lemma jacksonRepeated_103 : jacksonRepeated 103 := by
  have hp103 : Nat.Prime 103 := by norm_num
  have hprac103 : jacksonPractical (2 ^ 103 - 2) :=
    jacksonPractical_of_factors (2 ^ 103 - 2)
      [(2, 1), (3, 2), (7, 1), (103, 1), (307, 1), (2143, 1),
       (2857, 1), (6529, 1), (11119, 1), (43691, 1), (131071, 1)]
      (by decide) (by decide) (by decide)
  have h3sq : 3 ^ 2 ∣ 2 ^ 103 - 2 := by decide
  have hnot3 : ¬ jacksonPractical ((2 ^ 103 - 2) / 3) := by
    apply not_jacksonPractical_of_gap ((2 ^ 103 - 2) / 3) 42 (((2 ^ 103 - 2) / 3) / 42) 96
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact no_prime_dvd_le _ 97 (by decide)
  let M : List ℕ := [2, 7, 103, 307, 2143, 2857, 6529, 11119, 43691, 131071]
  have hMprimes : ∀ r ∈ M, r.Prime := by
    intro r hr
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2143
    · exact prime_2857
    · exact prime_6529
    · exact prime_11119
    · exact prime_43691
    · exact prime_131071
  have hMnd : M.Nodup := by decide
  have h103_eq : 2 ^ 103 - 2 = 3 ^ 2 * M.prod := by decide
  refine ⟨⟨hp103, hprac103, ?_⟩, ⟨3, by norm_num, h3sq⟩⟩
  intro q hq hq2
  by_cases hq3 : q = 3
  · subst hq3; exact hnot3
  · exfalso
    rw [h103_eq] at hq2
    have hcop : Nat.Coprime (q ^ 2) (3 ^ 2) :=
      (((hq.coprime_iff_not_dvd).mpr (by
        intro h
        rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q h with h1 | h2
        · exact hq.ne_one h1
        · exact hq3 h2)).pow_left 2).pow_right 2
    have hqM : q ^ 2 ∣ M.prod := hcop.dvd_of_dvd_mul_left hq2
    exact no_sq_dvd_prod_distinct_primes M hMprimes hMnd q hq hqM

-- Part 7: Elimination of all p < 103

private def primesLt103 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private lemma lt_103_classify :
    (List.range 103).all (fun p =>
      decide (p < 2) || decide (p ∈ primesLt103) ||
      (decide (2 < p) && decide (p % 2 = 0)) ||
      (decide (3 < p) && decide (p % 3 = 0)) ||
      (decide (5 < p) && decide (p % 5 = 0)) ||
      (decide (7 < p) && decide (p % 7 = 0))) = true := by
  decide

private lemma not_prime_of_mod_zero {p d : ℕ} (hd1 : 1 < d) (hdp : d < p) (hmod : p % d = 0) :
    ¬ p.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private lemma prime_lt_103_mem (p : ℕ) (hlt : p < 103) (hp : p.Prime) : p ∈ primesLt103 := by
  have hmem : p ∈ List.range 103 := List.mem_range.mpr hlt
  have h := List.all_eq_true.mp lt_103_classify p hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((h0 | h1) | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩) | ⟨h5a, h5b⟩) | ⟨h7a, h7b⟩)
  · have := hp.two_le; omega
  · exact h1
  · exact absurd hp (not_prime_of_mod_zero (by decide) h2a h2b)
  · exact absurd hp (not_prime_of_mod_zero (by decide) h3a h3b)
  · exact absurd hp (not_prime_of_mod_zero (by decide) h5a h5b)
  · exact absurd hp (not_prime_of_mod_zero (by decide) h7a h7b)

private lemma not_jacksonRepeated_lt_103 (p : ℕ) (hp : p < 103) : ¬ jacksonRepeated p := by
  intro hrep
  have hmem : p ∈ primesLt103 := prime_lt_103_mem p hp hrep.1.1
  simp only [primesLt103, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · -- p = 2
    exact not_repeated_of_squarefree 2 [2] (by decide) (by simp; norm_num) (by decide) hrep
  · -- p = 3
    exact not_repeated_of_squarefree 3 [2, 3] (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> norm_num) (by decide) hrep
  · -- p = 5
    exact not_repeated_of_squarefree 5 [2, 3, 5] (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> norm_num) (by decide) hrep
  · -- p = 7
    exact not_repeated_of_practical_div 7 3 [(2, 1), (3, 1), (7, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 11
    exact not_repeated_of_squarefree 11 [2, 3, 11, 31] (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> norm_num) (by decide) hrep
  · -- p = 13
    exact not_repeated_of_practical_div 13 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 17
    exact not_repeated_of_squarefree 17 [2, 3, 5, 17, 257] (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide) hrep
  · -- p = 19
    exact not_repeated_of_practical_div 19 3 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 23
    exact not_repeated_of_gap6 23 (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 29
    exact not_repeated_of_squarefree 29 [2, 3, 5, 29, 43, 113, 127] (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide) hrep
  · -- p = 31
    exact not_repeated_of_practical_div 31 3 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 37
    exact not_repeated_of_practical_div 37 3
      [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 41
    exact not_repeated_of_practical_div 41 5
      [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (31, 1), (41, 1), (61681, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 43
    exact not_repeated_of_practical_div 43 3
      [(2, 1), (3, 1), (7, 2), (43, 1), (127, 1), (337, 1), (5419, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 47
    exact not_repeated_of_gap6 47 (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 53
    exact not_repeated_of_squarefree 53 [2, 3, 5, 53, 157, 1613, 2731, 8191] (by decide)
      (by intro r hr; simp at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · exact prime_1613
          · exact prime_2731
          · exact prime_8191)
      (by decide) hrep
  · -- p = 59
    exact not_repeated_of_gap6 59 (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 61
    exact not_repeated_of_practical_div 61 3
      [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 67
    exact not_repeated_of_practical_div 67 3
      [(2, 1), (3, 1), (7, 1), (23, 1), (67, 1), (89, 1), (683, 1), (20857, 1), (599479, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 71
    exact not_repeated_of_squarefree 71 [2, 3, 11, 31, 43, 71, 127, 281, 86171, 122921] (by decide)
      (by intro r hr; simp at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · exact prime_86171
          · exact prime_122921)
      (by decide) hrep
  · -- p = 73
    exact not_repeated_of_practical_div 73 3
      [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (37, 1), (73, 1), (109, 1), (241, 1), (433, 1), (38737, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 79
    exact not_repeated_of_practical_div 79 3
      [(2, 1), (3, 1), (7, 1), (79, 1), (2731, 1), (8191, 1), (121369, 1), (22366891, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 83
    exact not_repeated_of_gap6 83 (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 89
    exact not_repeated_of_squarefree 89 [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417] (by decide)
      (by intro r hr; simp at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · exact prime_2113
          · exact prime_2931542417)
      (by decide) hrep
  · -- p = 97
    exact not_repeated_of_practical_div 97 3
      [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (257, 1), (673, 1), (65537, 1), (22253377, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep
  · -- p = 101
    exact not_repeated_of_practical_div 101 5
      [(2, 1), (3, 1), (5, 2), (11, 1), (31, 1), (41, 1), (101, 1), (251, 1), (601, 1), (1801, 1), (4051, 1), (8101, 1), (268501, 1)]
      (by norm_num) (by decide) (by decide) (by decide) (by decide) hrep

theorem wishpool_solution : wishpool_target_prop :=
  ⟨jacksonRepeated_103, not_jacksonRepeated_lt_103⟩
