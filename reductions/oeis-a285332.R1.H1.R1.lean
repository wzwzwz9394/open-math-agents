import OMAReductions.R_oeis_a285332_R1

-- Reduction oeis-a285332.R1.H1.R1 of step oeis-a285332.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a285332_R1_H1_R1

-- Consecutive pairs on a cycle have the form
--   2^k * u  ↦  Q u  ↦  2^a * v,
-- where u and v are odd. We prove u ≥ 19 and Q u ≥ 69, and eliminate
-- two-bit words with gap below 7. The prime indices of Q u must be
-- exactly the bits of v translated by a. This gives a finite graph for
-- each bit ceiling b without tracking k or the period.

private lemma mask_parity (f : ℕ → ℕ)
    (hf : ∀ n, f n = Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime)))
    (n : ℕ) : f n % 2 = 1 ↔ 2 ∣ n ∧ n ≠ 0 := by
  have h : 0 ∈ Finset.equivBitIndices (f n) ↔ 2 ∣ n ∧ n ≠ 0 := by
    rw [hf, Equiv.apply_symm_apply, Finset.mem_image]
    constructor
    · rintro ⟨p,hp,he⟩
      obtain ⟨hprime,hd,hne⟩ := Nat.mem_primeFactors.mp hp
      have e := Nat.nth_count hprime
      rw [he, Nat.nth_prime_zero_eq_two] at e
      exact ⟨e.symm ▸ hd,hne⟩
    · rintro ⟨hd,hne⟩
      exact ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hne⟩,by decide⟩
  simpa only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
    Nat.testBit_zero, decide_eq_true_eq] using h

private lemma orbit_set (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (n : ℕ) (hn : 1 < n) (j : ℕ) (hj : 0 < j) (he : f^[j] n = n) :
    ∃ A : Finset ℕ, A.Nonempty ∧ (∀ x ∈ A, 1 < x) ∧ (∀ x ∈ A, f x ∈ A) := by
  let A := (Finset.range j).image fun i => f^[i] n
  refine ⟨A, ⟨n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hj,rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hlt := Finset.mem_range.mp hi
    have e : f^[j-i-1] (f (f^[i] n)) = n := by
      rw [← Function.iterate_succ_apply' f i n, ← Function.iterate_add_apply f,
        show j - i - 1 + i.succ = j by omega, he]
    by_contra hsmall
    have hz : f (f^[i] n) = 0 := by
      rcases (show f^[i] n = 0 ∨ f^[i] n = 1 by omega) with h|h
      · rw [h,h0]
      · rw [h,h1]
    rw [hz, Function.iterate_fixed h0] at e
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hlt := Finset.mem_range.mp hi
    rw [← Function.iterate_succ_apply' f i n]
    by_cases h : i.succ = j
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hj, by rw [h,he]; rfl⟩
    · exact Finset.mem_image.mpr ⟨i.succ,Finset.mem_range.mpr (by omega),rfl⟩

private lemma odd_shift (f : ℕ → ℕ)
    (hf : ∀ n, f n = Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime)))
    (a u : ℕ) (ha : a ≠ 0) (hu : u % 2 = 1) :
    f (2^a * u) = 1 + f u := by
  have hu' : u ≠ 0 := by omega
  have hzero : 0 ∉ u.primeFactors.image (Nat.count Nat.Prime) := by
    intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨hprime,hd,-⟩ := Nat.mem_primeFactors.mp hp
    have e := Nat.nth_count hprime
    rw [he, Nat.nth_prime_zero_eq_two] at e
    rw [← e] at hd
    omega
  simp only [hf, Nat.primeFactors_mul (by positivity : (2:ℕ)^a ≠ 0) hu',
    Nat.primeFactors_prime_pow ha Nat.prime_two, Finset.singleton_union, Finset.image_insert,
    show Nat.count Nat.Prime 2 = 0 by decide, Finset.equivBitIndices_symm_apply,
    Finset.sum_insert hzero, pow_zero]

private lemma no_prime_power (f : ℕ → ℕ)
    (hf : ∀ n, f n = Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime)))
    (A : Finset ℕ) (hA : ∀ x ∈ A, 1 < x) (hF : ∀ x ∈ A, f x ∈ A) :
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, k ≠ 0 → p^k ∉ A := by
  have no2 : ∀ a : ℕ, 2^a ∉ A := by
    intro a ha
    rcases eq_or_ne a 0 with rfl|ha'
    · simpa using hA _ ha
    · have e : f (2^a) = 1 := by
        simp [hf, Nat.primeFactors_prime_pow ha' Nat.prime_two,
          Finset.equivBitIndices_symm_apply, show Nat.count Nat.Prime 2 = 0 by decide]
      have := hA _ (hF _ ha)
      omega
  intro p hp k hk hx
  have e : f (p^k) = 2^(Nat.count Nat.Prime p) := by
    simp [hf, Nat.primeFactors_prime_pow hk hp, Finset.equivBitIndices_symm_apply]
  exact no2 _ (e ▸ hF _ hx)

-- Remove whole families 2^k * u at once by testing 1 + f u.
private lemma small_masks (f : ℕ → ℕ)
    (hf : ∀ n, f n = Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime)))
    (A : Finset ℕ) (hA : ∀ x ∈ A, 1 < x) (hF : ∀ x ∈ A, f x ∈ A) :
    ∀ u : ℕ, u % 2 = 1 → 1 + f u ∈ A → 19 ≤ u ∧ u ≠ 33 ∧ u ≠ 65 := by
  have np := no_prime_power f hf A hA hF
  have pn : ∀ p : ℕ, p.Prime → p ∉ A := fun p hp => by simpa using (np p hp 1 (by decide))
  have n3 := pn 3 (by decide)
  have n5 := pn 5 (by decide)
  have n7 := pn 7 (by decide)
  have n9 : 9 ∉ A := np 3 (by decide) 2 (by decide)
  have n17 := pn 17 (by decide)
  have n19 := pn 19 (by decide)
  have n37 := pn 37 (by decide)
  have n1 : 1 ∉ A := fun h => (lt_irrefl 1) (hA _ h)
  have h3 : Nat.count Nat.Prime 3 = 1 := by decide
  have h5 : Nat.count Nat.Prime 5 = 2 := by decide
  have h7 : Nat.count Nat.Prime 7 = 3 := by decide
  have h11 : Nat.count Nat.Prime 11 = 4 := by decide
  have h13 : Nat.count Nat.Prime 13 = 5 := by decide
  have h17 : Nat.count Nat.Prime 17 = 6 := by decide
  have p3 : Nat.primeFactors 3 = {3} := (show Nat.Prime 3 by decide).primeFactors
  have p5 : Nat.primeFactors 5 = {5} := (show Nat.Prime 5 by decide).primeFactors
  have p7 : Nat.primeFactors 7 = {7} := (show Nat.Prime 7 by decide).primeFactors
  have p11 : Nat.primeFactors 11 = {11} := (show Nat.Prime 11 by decide).primeFactors
  have p13 : Nat.primeFactors 13 = {13} := (show Nat.Prime 13 by decide).primeFactors
  have p17 : Nat.primeFactors 17 = {17} := (show Nat.Prime 17 by decide).primeFactors
  have p9 : Nat.primeFactors 9 = {3} := Nat.primeFactors_prime_pow (p := 3) (k := 2) (by decide) (by decide)
  have p15 : Nat.primeFactors 15 = {3,5} := by
    rw [show 15 = 3*5 from rfl,Nat.primeFactors_mul (by decide) (by decide),p3,p5]; simp
  have p33 : Nat.primeFactors 33 = {3,11} := by
    rw [show 33 = 3*11 from rfl,Nat.primeFactors_mul (by decide) (by decide),p3,p11]; simp
  have p65 : Nat.primeFactors 65 = {5,13} := by
    rw [show 65 = 5*13 from rfl,Nat.primeFactors_mul (by decide) (by decide),p5,p13]; simp
  have t33 : f 33 = 18 := by simp [hf,p33,Finset.equivBitIndices_symm_apply,h3,h11]
  have t65 : f 65 = 36 := by simp [hf,p65,Finset.equivBitIndices_symm_apply,h5,h13]
  have t9 : f 9 = 2 := by simp [hf,p9,Finset.equivBitIndices_symm_apply,h3]
  have n33 : 33 ∉ A := by
    intro h
    have hh := hF _ (hF _ h)
    rw [t33, show 18 = 2^1*9 from rfl, odd_shift f hf 1 9 (by decide) (by decide), t9] at hh
    exact n3 hh
  have n65 : 65 ∉ A := by
    intro h
    have hh := hF _ (hF _ h)
    rw [t65, show 36 = 2^2*9 from rfl, odd_shift f hf 2 9 (by decide) (by decide), t9] at hh
    exact n3 hh
  intro u hu h
  by_contra hn
  have hcases : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨
      u = 15 ∨ u = 17 ∨ u = 33 ∨ u = 65 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [hf, Finset.equivBitIndices_symm_apply,p3,p5,p7,p9,p11,p13,p15,p17,p33,p65,
      h3,h5,h7,h11,h13,h17,n1,n3,n5,n7,n9,n17,n19,n33,n37,n65] at h

-- Each odd composite below 69 that is not a prime power has two
-- prime divisors at distance at most six in the prime enumeration.
private lemma odd_floor (f : ℕ → ℕ)
    (hf : ∀ n, f n = Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime)))
    (A : Finset ℕ) (hA : ∀ x ∈ A, 1 < x) (hF : ∀ x ∈ A, f x ∈ A)
    (q : ℕ) (hq : q ∈ A) (ho : q % 2 = 1) : 69 ≤ q := by
  have hn := no_prime_power f hf A hA hF
  have bad : ∀ p r i : ℕ, p.Prime → r.Prime → i ≠ 0 → Nat.count Nat.Prime p ≠ 0 →
      Nat.count Nat.Prime p < Nat.count Nat.Prime r →
      Nat.count Nat.Prime r ≤ Nat.count Nat.Prime p + 6 → p^i * r ∉ A := by
    intro p r i hp hr hi ha hlt hgap hm
    let a := Nat.count Nat.Prime p
    let g := Nat.count Nat.Prime r - a
    have hbit : f (p^i * r) = 2^a * (1 + 2^g) := by
      have hne : a ≠ Nat.count Nat.Prime r := ne_of_lt hlt
      rw [hf, Nat.primeFactors_mul (pow_ne_zero i hp.ne_zero) hr.ne_zero,
        Nat.primeFactors_prime_pow hi hp, hr.primeFactors, Finset.singleton_union,
        Finset.image_insert, Finset.image_singleton, Finset.equivBitIndices_symm_apply,
        Finset.sum_insert (by simpa using hne), Finset.sum_singleton, mul_add, mul_one,
        ← pow_add, show a + g = Nat.count Nat.Prime r from Nat.add_sub_of_le hlt.le]
    have hg : 0 < g ∧ g ≤ 6 := by unfold g a; omega
    have hu : (1 + 2^g) % 2 = 1 := by
      have hd := dvd_pow_self 2 hg.1.ne'
      omega
    have hh := hF _ (hF _ hm)
    rw [hbit, odd_shift f hf a _ ha hu] at hh
    have hc := small_masks f hf A hA hF _ hu hh
    have hg' := hg.2
    interval_cases g <;> norm_num at hc
  by_contra! hq'
  have lt := hA _ hq
  have classify : ∀ n : Fin 69, 1 < n.val → n.val % 2 = 1 → n.val.Prime ∨
      n.val = 9 ∨ n.val = 25 ∨ n.val = 27 ∨ n.val = 49 ∨
      n.val = 15 ∨ n.val = 21 ∨ n.val = 33 ∨ n.val = 35 ∨ n.val = 39 ∨ n.val = 45 ∨
      n.val = 51 ∨ n.val = 55 ∨ n.val = 57 ∨ n.val = 63 ∨ n.val = 65 := by decide
  rcases classify ⟨q,hq'⟩ lt ho with hp | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · exact hn q hp 1 (by decide) (by simpa using hq)
  · change q = 9 at he; subst q; exact hn 3 (by decide) 2 (by decide) hq
  · change q = 25 at he; subst q; exact hn 5 (by decide) 2 (by decide) hq
  · change q = 27 at he; subst q; exact hn 3 (by decide) 3 (by decide) hq
  · change q = 49 at he; subst q; exact hn 7 (by decide) 2 (by decide) hq
  · change q = 15 at he; subst q; exact bad 3 5 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 21 at he; subst q; exact bad 3 7 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 33 at he; subst q; exact bad 3 11 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 35 at he; subst q; exact bad 5 7 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 39 at he; subst q; exact bad 3 13 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 45 at he; subst q; exact bad 3 5 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 51 at he; subst q; exact bad 3 17 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 55 at he; subst q; exact bad 5 11 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 57 at he; subst q; exact bad 3 19 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 63 at he; subst q; exact bad 3 7 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq
  · change q = 65 at he; subst q; exact bad 5 13 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hq

-- Compress the even terms of the orbit to a finite closed family
-- of odd parts. The exponent removed here is irrelevant to Q.
private lemma trim (f : ℕ → ℕ)
    (hf : ∀ n, f n = Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime)))
    (n : ℕ) (hn : 1 < n) (j : ℕ) (hj : 0 < j) (he : f^[j] n = n) :
    ∃ C : Finset ℕ, C.Nonempty ∧
      (∀ u ∈ C, u % 2 = 1 ∧ 19 ≤ u ∧ u ≠ 33 ∧ u ≠ 65 ∧ 69 ≤ 1 + f u) ∧
      (∀ u ∈ C, ∃ v ∈ C, ∃ a : ℕ, 0 < a ∧ f (1 + f u) = 2^a * v) := by
  obtain ⟨A,hne,hA,hF⟩ := orbit_set f (by simp [hf, Finset.equivBitIndices_symm_apply])
    (by simp [hf, Finset.equivBitIndices_symm_apply]) n hn j hj he
  have even_output : ∀ x ∈ A, x % 2 = 1 → f x % 2 = 0 := by
    intro x hx ho
    have hn' : f x % 2 ≠ 1 := fun h => by
      have := ((mask_parity f hf x).mp h).1
      omega
    omega
  let B := A.filter (fun x => x % 2 = 0)
  have hB : B.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    by_cases h : x % 2 = 0
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩
    · exact ⟨f x, Finset.mem_filter.mpr ⟨hF _ hx,even_output x hx (by omega)⟩⟩
  have factor : ∀ x ∈ B, ∃ u a : ℕ, 0 < a ∧ u % 2 = 1 ∧ x = 2^a * u ∧
      f x = 1 + f u := by
    intro x hx
    obtain ⟨hxA,hx0⟩ := Finset.mem_filter.mp hx
    have hgt := hA _ hxA
    obtain ⟨a,u,hu,e⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
    have ho := Nat.odd_iff.mp hu
    have ha : a ≠ 0 := by
      intro h
      simp [h] at e
      omega
    exact ⟨u,a,by omega,ho,e,by rw [e,odd_shift f hf a u ha ho]⟩
  choose! U a h using factor
  refine ⟨B.image U, hB.image U, ?_, ?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hxA,hx0⟩ := Finset.mem_filter.mp hx
    have hgt := hA _ hxA
    obtain ⟨-,ho,-,he'⟩ := h _ hx
    have hmem : 1 + f (U x) ∈ A := he' ▸ hF x (Finset.mem_filter.mp hx).1
    obtain ⟨hlt,h33,h65⟩ := small_masks f hf A hA hF _ ho hmem
    have hh := (mask_parity f hf x).mpr ⟨by omega,by omega⟩
    rw [he'] at hh
    exact ⟨ho,hlt,h33,h65,odd_floor f hf A hA hF _ hmem hh⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hxA,hx0⟩ := Finset.mem_filter.mp hx
    have hgt := hA _ hxA
    have ho : f x % 2 = 1 := (mask_parity f hf x).mpr ⟨by omega,by omega⟩
    have hmem : f (f x) ∈ B :=
      Finset.mem_filter.mpr ⟨hF _ (hF _ hxA),even_output _ (hF _ hxA) ho⟩
    obtain ⟨hpos,-,heq,-⟩ := h _ hmem
    exact ⟨U (f (f x)), Finset.mem_image_of_mem U hmem, a (f (f x)), hpos,
      by rw [← (h x hx).2.2.2]; exact heq⟩

private lemma split_word (u : ℕ) (ho : u % 2 = 1) (hl : 19 ≤ u)
    (h33 : u ≠ 33) (h65 : u ≠ 65) :
    3 ≤ (Finset.equivBitIndices u).card ∨ ∃ g : ℕ, 7 ≤ g ∧ u = 1 + 2^g := by
  let B := Finset.equivBitIndices u
  have h0 : 0 ∈ B := by
    simp [B, Finset.equivBitIndices_apply, Nat.mem_bitIndices, Nat.testBit_zero,ho]
  have hsum : (∑ i ∈ B, 2^i) = u := Finset.sum_toFinset_bitIndices_two_pow u
  by_cases h : 3 ≤ B.card
  · exact Or.inl h
  right
  have hes := Finset.card_erase_of_mem h0
  have he : B = insert 0 (B.erase 0) := (Finset.insert_erase h0).symm
  have hcard : (B.erase 0).card = 1 := by
    by_contra h'
    have hem : B.erase 0 = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he,hem] at hsum
    simp at hsum
    omega
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hcard
  have hn : 0 ∉ B.erase 0 := Finset.notMem_erase _ _
  rw [he,Finset.sum_insert hn,hg,Finset.sum_singleton,pow_zero] at hsum
  refine ⟨g,?_,hsum.symm⟩
  by_contra! hlt
  interval_cases g <;> norm_num at hsum <;> omega

private lemma translated (q a v : ℕ)
    (h : Finset.equivBitIndices.symm (q.primeFactors.image (Nat.count Nat.Prime)) = 2^a * v) :
    q.primeFactors.image (Nat.count Nat.Prime) =
      (Finset.equivBitIndices v).image (fun i => i + a) := by
  have hh := congrArg Finset.equivBitIndices h
  rw [Equiv.apply_symm_apply, Finset.equivBitIndices_apply, Nat.bitIndices_two_pow_mul] at hh
  rw [hh,Finset.equivBitIndices_apply]
  ext i
  simp [List.mem_map]

private lemma below_ceiling (f : ℕ → ℕ)
    (hf : ∀ n, f n = Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime)))
    (u K : ℕ) (hu : f u < 2^K) (p : ℕ) (hp : p ∈ u.primeFactors) :
    Nat.count Nat.Prime p < K := by
  have hmem : Nat.count Nat.Prime p ∈ Finset.equivBitIndices (f u) := by
    rw [hf,Equiv.apply_symm_apply]
    exact Finset.mem_image_of_mem _ hp
  rw [Finset.equivBitIndices_apply,List.mem_toFinset] at hmem
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices hmem) hu)

-- In a finite family closed under the edges, progress on the dense words
-- forces a first hit on a two-bit word. Include a possible one-edge hit.
private lemma first_hit (C : Finset ℕ) (b : ℕ) (E : ℕ → ℕ → Prop)
    (D : ℕ → Prop) (r : ℕ → ℕ)
    (hstep : ∀ u ∈ C, ∃ v ∈ C, E u v)
    (hcases : ∀ u ∈ C, D u ∨ ∃ g : ℕ, 7 ≤ g ∧ g < b ∧ u = 1 + 2^g)
    (hr : ∀ u v, E u v → D u → D v → r v < r u)
    (s : ℕ) (hs : s ∈ C) :
    ∃ h : ℕ, 7 ≤ h ∧ h < b ∧ 1 + 2^h ∈ C ∧
      ∃ t, Relation.ReflTransGen (fun x y => E x y ∧ D y) s t ∧ E t (1 + 2^h) := by
  classical
  obtain ⟨v,hv,he⟩ := hstep s hs
  rcases hcases v hv with hvd | ⟨h,h7,hb,rfl⟩
  · let R := C.filter (fun u => D u ∧ Relation.ReflTransGen (fun x y => E x y ∧ D y) s u)
    have hn : R.Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨hv,hvd,Relation.ReflTransGen.refl.tail ⟨he,hvd⟩⟩⟩
    obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image R r hn
    obtain ⟨htc,htd,hpath⟩ := Finset.mem_filter.mp ht
    obtain ⟨w,hw,htw⟩ := hstep _ htc
    rcases hcases w hw with hwd | ⟨h,h7,hb,rfl⟩
    · exact False.elim ((not_lt_of_ge (hmin w (Finset.mem_filter.mpr
        ⟨hw,hwd,hpath.tail ⟨htw,hwd⟩⟩))) (hr t w htw htd hwd))
    · exact ⟨h,h7,hb,hw,t,hpath,htw⟩
  · exact ⟨h,h7,hb,hv,s,.refl,he⟩

private lemma two_ranks (C : Finset ℕ) (b : ℕ) (E : ℕ → ℕ → Prop)
    (D : ℕ → Prop) (r z : ℕ → ℕ) (hne : C.Nonempty)
    (hstep : ∀ u ∈ C, ∃ v ∈ C, E u v)
    (hcases : ∀ u ∈ C, D u ∨ ∃ g : ℕ, 7 ≤ g ∧ g < b ∧ u = 1 + 2^g)
    (hr : ∀ u v, E u v → D u → D v → r v < r u)
    (hz : ∀ g h : ℕ, 7 ≤ g → g < b → 7 ≤ h → h < b → ∀ t,
      Relation.ReflTransGen (fun x y => E x y ∧ D y) (1 + 2^g) t →
      E t (1 + 2^h) → z h < z g) : False := by
  let G := (Finset.range b).filter (fun g => 7 ≤ g ∧ 1 + 2^g ∈ C)
  have hit := first_hit C b E D r hstep hcases hr
  obtain ⟨s,hs⟩ := hne
  obtain ⟨g,h7,hb,hg,-⟩ := hit _ hs
  have hg' : G.Nonempty :=
    ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb,h7,hg⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image G z hg'
  obtain ⟨hir,hi7,hic⟩ := Finset.mem_filter.mp hi
  obtain ⟨j,hj7,hjb,hjc,t,hrt,he⟩ := hit _ hic
  exact (not_lt_of_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjb,hj7,hjc⟩)))
    (hz i j hi7 (Finset.mem_range.mp hir) hj7 hjb t hrt he)

-- Rank edges between words with at least three bits.
def H1 : Prop :=
  ∀ b : ℕ,
  let I (n : ℕ) := n.primeFactors.image (Nat.count Nat.Prime)
  let Q (u : ℕ) := 1 + ∑ i ∈ I u, 2^i
  let V (u : ℕ) := u % 2 = 1 ∧ 19 ≤ u ∧ u < 2^b ∧ 69 ≤ Q u ∧ Q u < 2^b ∧
    ∀ i ∈ I u ∪ I (Q u), i < b
  let E (u v : ℕ) := V u ∧ V v ∧ ∃ a : ℕ, 0 < a ∧ a < b ∧
    I (Q u) = (Finset.equivBitIndices v).image (fun i => i + a)
  let D (u : ℕ) := 3 ≤ (Finset.equivBitIndices u).card
  ∃ r : ℕ → ℕ, ∀ u v, E u v → D u → D v → r v < r u

-- Rank the graph on gaps 7 through b-1. Edges stop at the first
-- two-bit word. The last E edge makes the path nonempty, even for
-- returns to the starting gap. Only internal words must be dense.
def H2 : Prop :=
  ∀ b : ℕ,
  let I (n : ℕ) := n.primeFactors.image (Nat.count Nat.Prime)
  let Q (u : ℕ) := 1 + ∑ i ∈ I u, 2^i
  let V (u : ℕ) := u % 2 = 1 ∧ 19 ≤ u ∧ u < 2^b ∧ 69 ≤ Q u ∧ Q u < 2^b ∧
    ∀ i ∈ I u ∪ I (Q u), i < b
  let E (u v : ℕ) := V u ∧ V v ∧ ∃ a : ℕ, 0 < a ∧ a < b ∧
    I (Q u) = (Finset.equivBitIndices v).image (fun i => i + a)
  let D (u : ℕ) := 3 ≤ (Finset.equivBitIndices u).card
  ∃ z : ℕ → ℕ, ∀ g h : ℕ, 7 ≤ g → g < b → 7 ≤ h → h < b → ∀ t,
    Relation.ReflTransGen (fun x y => E x y ∧ D y) (1 + 2^g) t →
    E t (1 + 2^h) → z h < z g

theorem main : H1 → H2 → OMA.R_oeis_a285332_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a285332_R1.H1
  let f (n : ℕ) := Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime))
  change ∀ n > 1, ∀ j > 0, f^[j] n ≠ n
  intro n hn j hj he
  obtain ⟨C,hne,hvalid,hstep⟩ := trim f (fun _ => rfl) n hn j hj he
  -- A single bit ceiling bounds both words and the unshifted
  -- outputs. A set bit bounds its own index, hence also the shift.
  let size (u : ℕ) := u + (1 + f u) + f (1 + f u)
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image C size hne
  let b := (size m).log2 + 1
  have hb : ∀ u ∈ C, size u < 2^b := by
    intro u hu
    have hnz : size m ≠ 0 := by unfold size; omega
    exact lt_of_le_of_lt (hmax _ hu) ((Nat.log2_lt hnz).mp (by simp [b]))
  let I (n : ℕ) := n.primeFactors.image (Nat.count Nat.Prime)
  let Q (u : ℕ) := 1 + ∑ i ∈ I u, 2^i
  let V (u : ℕ) := u % 2 = 1 ∧ 19 ≤ u ∧ u < 2^b ∧ 69 ≤ Q u ∧ Q u < 2^b ∧
    ∀ i ∈ I u ∪ I (Q u), i < b
  let E (u v : ℕ) := V u ∧ V v ∧ ∃ a : ℕ, 0 < a ∧ a < b ∧
    I (Q u) = (Finset.equivBitIndices v).image (fun i => i + a)
  let D (u : ℕ) := 3 ≤ (Finset.equivBitIndices u).card
  have hq : ∀ u, Q u = 1 + f u := by
    intro u
    simp only [Q,f,I,Finset.equivBitIndices_symm_apply]
  have good : ∀ u ∈ C, V u := by
    intro u hu
    obtain ⟨ho,h19,-,-,h69⟩ := hvalid u hu
    have hh := hb u hu
    unfold size at hh
    unfold V
    rw [hq]
    refine ⟨ho,h19,by omega,h69,by omega,?_⟩
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      exact below_ceiling f (fun _ => rfl) u b (by omega) p hp
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      exact below_ceiling f (fun _ => rfl) (1 + f u) b (by omega) p hp
  have edges : ∀ u ∈ C, ∃ v ∈ C, E u v := by
    intro u hu
    obtain ⟨v,hv,a,ha,heq⟩ := hstep _ hu
    have hbnd := hb _ hu
    unfold size at hbnd
    have hvb := (good v hv).2.1
    have hpow : 2^a ≤ 2^a*v := Nat.le_mul_of_pos_right _ (by omega)
    have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    refine ⟨v,hv,good _ hu,good _ hv,a,ha,hab,?_⟩
    rw [hq]
    exact translated _ _ _ heq
  have cases' : ∀ u ∈ C, D u ∨ ∃ g : ℕ, 7 ≤ g ∧ g < b ∧ u = 1 + 2^g := by
    intro u hu
    obtain ⟨ho,h19,h33,h65,-⟩ := hvalid _ hu
    rcases split_word u ho h19 h33 h65 with hd|⟨g,h7,heq⟩
    · exact Or.inl hd
    · have hub := (good _ hu).2.2.1
      have hgb : g < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      exact Or.inr ⟨g,h7,hgb,heq⟩
  obtain ⟨r,hr⟩ := h1 b
  obtain ⟨z,hz⟩ := h2 b
  exact two_ranks C b E D r z hne edges cases' hr hz

end OMA.R_oeis_a285332_R1_H1_R1
