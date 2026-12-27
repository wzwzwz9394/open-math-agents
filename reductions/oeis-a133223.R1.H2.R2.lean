import OMAReductions.R_oeis_a133223_R1

/-!
# A133223, tail for digits 2 and 3: a block sieve

Following the (2,3) conjecture of Chai Wah Wu (OEIS A133223, 2018) and the
last-digit reduction by @gblacher2. Append k freely chosen pairs 23 or 32
to a short prefix b (0 means empty), then append 3. This fixes the digit
sum while leaving 2^k choices. The two estimates below are open, and
concern only this subfamily. They are sufficient conditions.
-/

namespace OMA.R_oeis_a133223_R1_H2_R2

open Finset
open scoped Classical

/-- Lower bound on survivors of sieving through the cube root. -/
def H1 : Prop := ∀ b k : ℕ, b ∈ ({0, 2, 3, 22, 33} : Finset ℕ) →
    150 < (Nat.digits 10 b).sum + 5*k + 3 → ¬ 3 ∣ (Nat.digits 10 b).sum + 5*k + 3 →
    let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) k
    2^k ≤ k * (S.filter (fun q : ℕ => 10*q + 3 < (10*q + 3).minFac ^ 3)).card

/-- Upper bound on products of two primes with comparable log sizes. -/
def H2 : Prop := ∀ b k : ℕ, b ∈ ({0, 2, 3, 22, 33} : Finset ℕ) →
    150 < (Nat.digits 10 b).sum + 5*k + 3 → ¬ 3 ∣ (Nat.digits 10 b).sum + 5*k + 3 →
    let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) k
    k * (S.filter (fun q : ℕ => ∃ p t : ℕ,
      p.Prime ∧ t.Prime ∧ p < t ∧ t < p^2 ∧ p*t = 10*q + 3)).card < 2^k

lemma prefixes (s : ℕ) (hs : 150 < s) :
    ∃ b k : ℕ, b ∈ ({0, 2, 3, 22, 33} : Finset ℕ) ∧
      (∀ d ∈ Nat.digits 10 b, d = 2 ∨ d = 3) ∧ (Nat.digits 10 b).sum + 5*k + 3 = s := by
  have h : (s-3)%5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h₀ : (s-3)%5
  · exact ⟨0, (s-3)/5, by decide, by decide, by rw [show (Nat.digits 10 0).sum = 0 by decide]; omega⟩
  · exact ⟨33, (s-3)/5-1, by decide, by decide, by rw [show (Nat.digits 10 33).sum = 6 by decide]; omega⟩
  · exact ⟨2, (s-3)/5, by decide, by decide, by rw [show (Nat.digits 10 2).sum = 2 by decide]; omega⟩
  · exact ⟨3, (s-3)/5, by decide, by decide, by rw [show (Nat.digits 10 3).sum = 3 by decide]; omega⟩
  · exact ⟨22, (s-3)/5, by decide, by decide, by rw [show (Nat.digits 10 22).sum = 4 by decide]; omega⟩

lemma append_pair (q a c : ℕ) (ha : a = 2 ∨ a = 3) (hc : c = 2 ∨ c = 3) :
    Nat.digits 10 (100*q + (10*a+c)) = c :: a :: Nat.digits 10 q := by
  rw [Nat.digits_def' (by decide : 2 ≤ 10) (by omega),
    show (100*q + (10*a+c)) % 10 = c by omega,
    show (100*q + (10*a+c)) / 10 = 10*q+a by omega,
    Nat.digits_def' (by decide : 2 ≤ 10) (by omega),
    show (10*q+a) % 10 = a by omega, show (10*q+a) / 10 = q by omega]

lemma blocks (b k : ℕ) (hb : ∀ d ∈ Nat.digits 10 b, d = 2 ∨ d = 3) :
    let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) k
    S.card = 2^k ∧ ∀ q ∈ S, (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧
      (Nat.digits 10 q).sum = (Nat.digits 10 b).sum + 5*k := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) k
    have hd : Disjoint (S.image fun q => 100*q + 23) (S.image fun q => 100*q + 32) := by
      rw [disjoint_left]
      intro z hz hw
      obtain ⟨x, _, hx⟩ := mem_image.mp hz
      obtain ⟨y, _, hy⟩ := mem_image.mp hw
      omega
    constructor
    · rw [card_union_of_disjoint hd, card_image_of_injective _ (by intro x y h; dsimp at h; omega),
        card_image_of_injective _ (by intro x y h; dsimp at h; omega), show S.card = 2^k from ih.1, pow_succ]
      omega
    · intro q hq
      rcases mem_union.mp hq with hl | hr
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
        have he : Nat.digits 10 (100*x + 23) = 3 :: 2 :: Nat.digits 10 x :=
          append_pair x 2 3 (by decide) (by decide)
        rw [he]
        constructor
        · simpa using (ih.2 x hx).1
        · rw [List.sum_cons, List.sum_cons, (ih.2 x hx).2]
          omega
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
        have he : Nat.digits 10 (100*x + 32) = 2 :: 3 :: Nat.digits 10 x :=
          append_pair x 3 2 (by decide) (by decide)
        rw [he]
        constructor
        · simpa using (ih.2 x hx).1
        · rw [List.sum_cons, List.sum_cons, (ih.2 x hx).2]
          omega

/-- A composite survivor has precisely two prime factors. The units digit
excludes the diagonal, so we may count each product in increasing order. -/
lemma two_primes (q : ℕ) (hs : 10*q + 3 < (10*q + 3).minFac ^ 3)
    (hc : ¬ (10*q + 3).Prime) :
    ∃ p t : ℕ, p.Prime ∧ t.Prime ∧ p < t ∧ t < p^2 ∧ p*t = 10*q + 3 := by
  let n := 10*q+3
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by unfold n; omega)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd n
  change n = p*t at ht
  have hlo : p^2 ≤ n := Nat.minFac_sq_le_self (by unfold n; omega) hc
  have hle : p ≤ t := by
    rw [ht, sq] at hlo
    exact le_of_mul_le_mul_left hlo hp.pos
  have hlt : t < p^2 := by
    change n < p^3 at hs
    rw [ht, show p^3 = p*p^2 by ring] at hs
    exact lt_of_mul_lt_mul_left hs (Nat.zero_le _)
  have htp : t.Prime := by
    by_contra h
    have hm : p ≤ t.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show t ≠ 1 by have := hp.two_le; omega)).two_le
      (dvd_trans (Nat.minFac_dvd t) (show t ∣ n by rw [ht]; exact dvd_mul_left _ _))
    exact (not_le.mpr hlt) ((Nat.pow_le_pow_left hm 2).trans
      (Nat.minFac_sq_le_self (hp.pos.trans_le hle) h))
  refine ⟨p, t, hp, htp, lt_of_le_of_ne hle ?_, hlt, ht.symm⟩
  rintro rfl
  have he : (p%10 * (p%10)) % 10 = 3 := by
    rw [← Nat.mul_mod, ← ht]
    unfold n
    omega
  have : p%10 < 10 := Nat.mod_lt _ (by decide)
  interval_cases p%10 <;> norm_num at he

/-- Adding one block increases the support modulo m until it is full.
The two maps differ by the additive generator 9. -/
lemma growth (m : ℕ) [NeZero m] (hm : m.Coprime 30)
    (A : Finset ℕ) (hne : A.Nonempty) :
    let B := (A.image fun x => 100*x + 23) ∪ (A.image fun x => 100*x + 32)
    min m ((A.image fun x : ℕ => (x : ZMod m)).card + 1) ≤
      (B.image fun x : ℕ => (x : ZMod m)).card := by
  intro B
  let X := A.image fun x : ℕ => (x : ZMod m)
  let T := X.image fun y => 100*y + 23
  let U := B.image fun x : ℕ => (x : ZMod m)
  have h100 : IsUnit (100 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 100 m).2
      ((hm.pow_right 2).of_dvd_right (by decide : 100 ∣ 30^2)).symm
  have h9 : IsUnit (9 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 9 m).2
      ((hm.pow_right 2).of_dvd_right (by decide : 9 ∣ 30^2)).symm
  have hc : T.card = X.card := card_image_of_injective _ (by
    intro x y h
    exact h100.mul_right_inj.mp (add_right_cancel h))
  have both : ∀ x ∈ T, x ∈ U ∧ x + 9 ∈ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    constructor
    · exact mem_image.mpr ⟨100*z+23, mem_union_left _ (mem_image.mpr ⟨z, hz, rfl⟩), by simp⟩
    · exact mem_image.mpr ⟨100*z+32, mem_union_right _ (mem_image.mpr ⟨z, hz, rfl⟩), by push_cast; ring⟩
  have hsub : T ⊆ U := fun x hx => (both x hx).1
  change min m (X.card + 1) ≤ U.card
  rw [← hc]
  by_cases h : U ⊆ T
  · obtain ⟨x, hx⟩ := (hne.image (fun z => (z : ZMod m))).image (fun z => 100*z+23)
    have walk : ∀ j : ℕ, x + (j : ZMod m) * 9 ∈ T := by
      intro j
      induction j with
      | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hx
      | succ j ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact h (both _ ih).2
    have hall : U = univ := by
      apply eq_univ_of_forall
      intro y
      have hh := walk (((9 : ZMod m)⁻¹ * (y-x)).val)
      rw [ZMod.natCast_zmod_val, mul_comm _ (9 : ZMod m), ← mul_assoc,
        ZMod.mul_inv_of_unit _ h9, one_mul, add_sub_cancel] at hh
      exact hsub hh
    rw [hall, card_univ, ZMod.card]
    exact min_le_left _ _
  · exact (min_le_right _ _).trans (card_lt_card ⟨hsub, h⟩)

lemma support (m : ℕ) [NeZero m] (hm : m.Coprime 30) (b k : ℕ) :
    let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) k
    min m (k+1) ≤ (S.image fun x : ℕ => (x : ZMod m)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) k
    have hn : S.Nonempty := by
      by_contra h
      have he := not_nonempty_iff_eq_empty.mp h
      change min m (k+1) ≤ (S.image fun x : ℕ => (x : ZMod m)).card at ih
      rw [he, image_empty, card_empty] at ih
      have := NeZero.ne m
      omega
    refine le_trans ?_ (growth m hm S hn)
    change min m (k+1) ≤ (S.image fun x : ℕ => (x : ZMod m)).card at ih
    omega

/-- Quantitative local solubility. Once m-1 pairs suffice for coverage,
each further pair doubles the guaranteed multiplicity in *every* class. -/
lemma multiplicity (m : ℕ) [NeZero m] (hm : m.Coprime 30) (b j : ℕ) :
    let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) (m-1+j)
    ∀ r : ZMod m, 2^j ≤ (S.filter fun x : ℕ => (x : ZMod m) = r).card := by
  induction j with
  | zero =>
    intro S r
    have hs := support m hm b (m-1)
    let T := S.image fun x : ℕ => (x : ZMod m)
    change min m (m-1+1) ≤ T.card at hs
    have ht : T = univ := by
      apply eq_univ_of_card
      refine le_antisymm (card_le_univ _) ?_
      rw [ZMod.card]
      omega
    obtain ⟨x, hx, he⟩ := mem_image.mp (show r ∈ T by rw [ht]; exact mem_univ _)
    rw [pow_zero]
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
  | succ j ih =>
    intro B r
    let A := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) (m-1+j)
    have h100 : IsUnit (100 : ZMod m) := by
      simpa using (ZMod.isUnit_iff_coprime 100 m).2
        ((hm.pow_right 2).of_dvd_right (by decide : 100 ∣ 30^2)).symm
    let F := fun c : ℕ =>
      (A.filter fun x : ℕ => (x : ZMod m) = 100⁻¹*(r-c)).image fun x => 100*x+c
    have branch : ∀ c : ℕ, 2^j ≤ (F c).card ∧
        ∀ y ∈ F c, y ∈ (A.image fun x => 100*x+c) ∧ (y : ZMod m) = r := by
      intro c
      constructor
      · unfold F
        rw [card_image_of_injective _ (by intro x y h; dsimp at h; omega)]
        exact ih _
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨ha, he⟩ := mem_filter.mp hx
      refine ⟨mem_image.mpr ⟨x, ha, rfl⟩, ?_⟩
      push_cast
      rw [he, ← mul_assoc, ZMod.mul_inv_of_unit _ h100, one_mul, sub_add_cancel]
    have hd : Disjoint (F 23) (F 32) := by
      rw [disjoint_left]
      intro z hz hw
      obtain ⟨x, _, hx⟩ := mem_image.mp hz
      obtain ⟨y, _, hy⟩ := mem_image.mp hw
      omega
    have hsub : F 23 ∪ F 32 ⊆ B.filter fun x : ℕ => (x : ZMod m) = r := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · obtain ⟨ha, he⟩ := (branch 23).2 y h
        exact mem_filter.mpr ⟨mem_union_left _ ha, he⟩
      · obtain ⟨ha, he⟩ := (branch 32).2 y h
        exact mem_filter.mpr ⟨mem_union_right _ ha, he⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_union_of_disjoint hd, pow_succ, mul_two]
    exact Nat.add_le_add (branch 23).1 (branch 32).1

/-- An unconditional result in the variables of the original conjecture.
For large enough s, one can prescribe any residue for the entire number
modulo m coprime to 30 and still find exponentially many distinct prefixes.
In particular r = 1 avoids every prime factor of m simultaneously. -/
theorem local_candidates (s m j : ℕ) [NeZero m] (hm : m.Coprime 30)
    (hs : 150 < s) (hlen : 5*(m-1+j)+9 ≤ s) (r : ZMod m) :
    ∃ T : Finset ℕ, 2^j ≤ T.card ∧ ∀ q ∈ T,
      (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧
      (Nat.digits 10 q).sum = s-3 ∧ (10*(q : ZMod m)+3) = r := by
  obtain ⟨b, k, hb, hd, he⟩ := prefixes s hs
  have hsum : (Nat.digits 10 b).sum ≤ 6 := by
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show m-1 ≤ k by omega)
  subst k
  let a : ZMod m := 10⁻¹*(r-3)
  have h10 : IsUnit (10 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 10 m).2
      (hm.of_dvd_right (by decide : 10 ∣ 30)).symm
  let S := Nat.rec (motive := fun _ => Finset ℕ) {b}
      (fun _ A => (A.image fun q => 100*q + 23) ∪ (A.image fun q => 100*q + 32)) (m-1+l)
  refine ⟨S.filter (fun x : ℕ => (x : ZMod m) = a), ?_, ?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ l by omega)).trans
      (multiplicity m hm b l a)
  intro q hq
  obtain ⟨hq, hr⟩ := mem_filter.mp hq
  obtain ⟨hqd, hqs⟩ := (blocks b (m-1+l) hd).2 q hq
  refine ⟨hqd, by omega, ?_⟩
  rw [hr]
  unfold a
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ h10, one_mul, sub_add_cancel]

theorem main : H1 → H2 → OMA.R_oeis_a133223_R1.H2 := by
  intro lower upper s hs h3
  obtain ⟨b, k, hb, hd, he⟩ := prefixes s hs
  have h₁ := lower b k hb (he.symm ▸ hs) (by rw [he]; exact h3)
  have h₂ := upper b k hb (he.symm ▸ hs) (by rw [he]; exact h3)
  have hlt := Nat.lt_of_mul_lt_mul_left (h₂.trans_le h₁)
  obtain ⟨q, hq, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hq, hr⟩ := mem_filter.mp hq
  obtain ⟨hqd, hqs⟩ := (blocks b k hd).2 q hq
  refine ⟨q, ?_, hqd, by omega⟩
  by_contra hc
  exact hn (mem_filter.mpr ⟨hq, two_primes q hr hc⟩)

end OMA.R_oeis_a133223_R1_H2_R2
