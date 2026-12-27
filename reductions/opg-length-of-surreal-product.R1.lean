import OMAStatements.S_opg_length_of_surreal_product
import Mathlib

-- Reduction opg-length-of-surreal-product.R1 of Gonshor's problem on the length of a product of surreal numbers:
-- the sign expansion of x * y has length at most the natural product of the lengths of x and y.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source and credit. The cut follows the complete Lean 4 proof in
--   https://github.com/gaearon/gonshor-birthday
--   commit 9843b9b7d84e937e06644e51f38a9f813a5c7ba9, folder GonshorBirthday/ (theorem Surreal.birthday_mul_le),
--   with the written proof PROOF.md. Copyright (c) 2026 Dan Abramov, Violeta Hernández Palacios.
-- That proof is built on the library of games and surreal numbers in
--   https://github.com/vihdzp/combinatorial-games
--   commit ecb008ed1eef7928eed7150f1597b0f635d2253a (Violeta Hernández Palacios and others, named in its files).
-- Licence of both: Apache License 2.0, http://www.apache.org/licenses/LICENSE-2.0
-- The proof and its ideas are theirs. The statements H1 to H3 restate its main parts with the definitions of the
-- problem (sign expansions) and Mathlib only, so that each one needs only a part of the code.
--
-- Notation inside the steps. Positions of a sign expansion are ordinals, 1 is plus and -1 is minus.
--   S w o     the ordered sum of the ordinals w i over i < o.
--   p x i     the number (order type) of plus signs of x at positions below i; p x x.len counts all of them.
--   cut x i   the prefix of x of length i.
--   L R x k   the length of one block in Gonshor's sign formula for Conway normal forms. The block of the term
--             r * ω^x, for a real r > 0 whose own expansion has length k, is one plus, then ω^(p x i + 1) signs for each
--             position i of x, then ω^(p x) signs for each further sign of r. Behind larger exponents some minus signs
--             of x contribute nothing: R says for which prefixes cut x i the minus sign at i still counts.
--             For the exponent a with next larger bound A these are the prefixes w with w ≤ A.
--
-- Sketch: H2 cuts x, y and x * y into blocks, H1 bounds the block of x * y that belongs to a pair of blocks of x and y
-- by the natural product of their lengths, and H3 adds the blocks up along a linear extension of the product order.
--
-- Universes. The problem is stated for ordinals of any universe u, while H1 to H3 are statements about universe 0, so the
-- file also moves the bound from universe 0 to u (theorem transfer, new here and not from the sources). Suppose the bound
-- fails for x and y in universe u. Take a countable set Z of sign expansions that contains x and y and is closed under
-- add, mul, negate, under finitely many choices of witnesses, and under the ordinal operations used in the natural product.
-- The lengths that occur in Z have a countable order type, and the collapse of these lengths onto an initial segment of
-- the ordinals of universe 0 respects simplest, add, mul, Cantor normal forms and the natural product. So the bound would
-- fail for the images of x and y as well.

namespace OMA.R_opg_length_of_surreal_product_R1

open OMA.S_opg_length_of_surreal_product Ordinal
open scoped Classical

universe u v

/-- Block estimate. Let `a < A` and `b < B` be surreal numbers and let `k`, `m` be ordinals from `1` to `ω`. The block with
exponent `a + b` and `min ω (k ⨳ m)` coefficient signs, reduced by `A + b` and `a + B`, is at most as long as the natural
product of the block of `a` with `k` signs, reduced by `A`, and the block of `b` with `m` signs, reduced by `B`. Here a block
reduced by a set of bounds keeps the minus sign after a prefix `w` only if each of the bounds is at least `w`. -/
def H1 : Prop :=
  let S (w : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
    lt_wf.fix fun o s => ⨆ i : Set.Iio o, s i i.2 + w i
  let p (x : Surreal.{0}) := S fun i => if digit x i = 1 then 1 else 0
  let cut (x : Surreal.{0}) (i : Ordinal.{0}) : Surreal.{0} := ⟨i, fun j => decide (digit x j = 1)⟩
  let L (R : Surreal.{0} → Prop) (x : Surreal.{0}) (k : Ordinal.{0}) :=
    1 + S (fun i => if digit x i = 1 ∨ R (cut x i) then ω ^ (p x i + 1) else 0) x.len +
      ω ^ p x x.len * (k - 1)
  ∀ (a b A B : Surreal.{0}) (k m : Ordinal.{0}), Less a A → Less b B →
    1 ≤ k → k ≤ ω → 1 ≤ m → m ≤ ω →
    L (fun w => ¬Less (add A b) w ∧ ¬Less (add a B) w) (add a b) (min ω (naturalProduct k m)) ≤
      naturalProduct (L (fun w => ¬Less A w) a k) (L (fun w => ¬Less B w) b m)

/-- Block decomposition of a product. The lengths of `x` and `y` are ordered sums of block lengths, with strictly decreasing
exponents `a i` (`i < θ`) and `b i` (`i < η`), and the length of `x * y` is at most an ordered sum over `r < κ` of blocks
with exponents `a (f r) + b (g r)`. The pairs `(f r, g r)` are listed along a linear extension of the product order. -/
def H2 : Prop :=
  let S (w : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
    lt_wf.fix fun o s => ⨆ i : Set.Iio o, s i i.2 + w i
  let p (x : Surreal.{0}) := S fun i => if digit x i = 1 then 1 else 0
  let cut (x : Surreal.{0}) (i : Ordinal.{0}) : Surreal.{0} := ⟨i, fun j => decide (digit x j = 1)⟩
  let L (R : Surreal.{0} → Prop) (x : Surreal.{0}) (k : Ordinal.{0}) :=
    1 + S (fun i => if digit x i = 1 ∨ R (cut x i) then ω ^ (p x i + 1) else 0) x.len +
      ω ^ p x x.len * (k - 1)
  ∀ x y : Surreal.{0}, ∃ (θ η κ : Ordinal.{0}) (a A b B : Ordinal.{0} → Surreal.{0})
    (k m f g : Ordinal.{0} → Ordinal.{0}),
    (∀ i, Less (a i) (A i) ∧ 1 ≤ k i ∧ k i ≤ ω ∧ ∀ j < i, i < θ → Less (a i) (a j)) ∧
    (∀ i, Less (b i) (B i) ∧ 1 ≤ m i ∧ m i ≤ ω ∧ ∀ j < i, i < η → Less (b i) (b j)) ∧
    x.len = S (fun i => L (fun w => ¬Less (A i) w) (a i) (k i)) θ ∧
    y.len = S (fun i => L (fun w => ¬Less (B i) w) (b i) (m i)) η ∧
    (∀ r < κ, f r < θ ∧ g r < η ∧ ∀ s < κ, f r ≤ f s → g r ≤ g s → r ≤ s) ∧
    (mul x y).len ≤ S (fun r => L
      (fun w => ¬Less (add (A (f r)) (b (g r))) w ∧ ¬Less (add (a (f r)) (B (g r))) w)
      (add (a (f r)) (b (g r))) (min ω (naturalProduct (k (f r)) (m (g r))))) κ

/-- Grid theorem (after Carruth and de Jongh-Parikh, with weights). If the pairs `(f r, g r)`, `r < κ`, in `θ × η` are listed
along a linear extension of the product order, then the ordered sum of the natural products `a (f r) ⨳ b (g r)` is at most
the natural product of the ordered sums of `a` and of `b`. -/
def H3 : Prop :=
  let S (w : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
    lt_wf.fix fun o s => ⨆ i : Set.Iio o, s i i.2 + w i
  ∀ (θ η κ : Ordinal.{0}) (a b f g : Ordinal.{0} → Ordinal.{0}),
    (∀ r < κ, f r < θ ∧ g r < η ∧ ∀ s < κ, f r ≤ f s → g r ≤ g s → r ≤ s) →
    S (fun r => naturalProduct (a (f r)) (b (g r))) κ ≤ naturalProduct (S a θ) (S b η)

/-- Ordered sums are monotone in their terms. -/
theorem sum_mono {v w : Ordinal.{u} → Ordinal.{u}} (h : ∀ i, v i ≤ w i) (o : Ordinal.{u}) :
    lt_wf.fix (C := fun _ => Ordinal.{u}) (fun o s => ⨆ i : Set.Iio o, s i i.2 + v i) o ≤
      lt_wf.fix (C := fun _ => Ordinal.{u}) (fun o s => ⨆ i : Set.Iio o, s i i.2 + w i) o := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    rw [lt_wf.fix_eq, lt_wf.fix_eq]
    refine ciSup_mono Ordinal.bddAbove_of_small fun i => add_le_add (ih i i.2) (h i)

/-- The three steps combine for any monotone ordered sum `S` and any block length `L`. -/
theorem combine {S : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}}
    {L : (Surreal.{u} → Prop) → Surreal.{u} → Ordinal.{u} → Ordinal.{u}}
    (mono : ∀ v w : Ordinal.{u} → Ordinal.{u}, (∀ i, v i ≤ w i) → ∀ o, S v o ≤ S w o)
    (h1 : ∀ (a b A B : Surreal.{u}) (k m : Ordinal.{u}), Less a A → Less b B →
      1 ≤ k → k ≤ ω → 1 ≤ m → m ≤ ω →
      L (fun w => ¬Less (add A b) w ∧ ¬Less (add a B) w) (add a b) (min ω (naturalProduct k m)) ≤
        naturalProduct (L (fun w => ¬Less A w) a k) (L (fun w => ¬Less B w) b m))
    (h2 : ∀ x y : Surreal.{u}, ∃ (θ η κ : Ordinal.{u}) (a A b B : Ordinal.{u} → Surreal.{u})
      (k m f g : Ordinal.{u} → Ordinal.{u}),
      (∀ i, Less (a i) (A i) ∧ 1 ≤ k i ∧ k i ≤ ω ∧ ∀ j < i, i < θ → Less (a i) (a j)) ∧
      (∀ i, Less (b i) (B i) ∧ 1 ≤ m i ∧ m i ≤ ω ∧ ∀ j < i, i < η → Less (b i) (b j)) ∧
      x.len = S (fun i => L (fun w => ¬Less (A i) w) (a i) (k i)) θ ∧
      y.len = S (fun i => L (fun w => ¬Less (B i) w) (b i) (m i)) η ∧
      (∀ r < κ, f r < θ ∧ g r < η ∧ ∀ s < κ, f r ≤ f s → g r ≤ g s → r ≤ s) ∧
      (mul x y).len ≤ S (fun r => L
        (fun w => ¬Less (add (A (f r)) (b (g r))) w ∧ ¬Less (add (a (f r)) (B (g r))) w)
        (add (a (f r)) (b (g r))) (min ω (naturalProduct (k (f r)) (m (g r))))) κ)
    (h3 : ∀ (θ η κ : Ordinal.{u}) (a b f g : Ordinal.{u} → Ordinal.{u}),
      (∀ r < κ, f r < θ ∧ g r < η ∧ ∀ s < κ, f r ≤ f s → g r ≤ g s → r ≤ s) →
      S (fun r => naturalProduct (a (f r)) (b (g r))) κ ≤ naturalProduct (S a θ) (S b η))
    (x y : Surreal.{u}) : (mul x y).len ≤ naturalProduct x.len y.len := by
  obtain ⟨θ, η, κ, a, A, b, B, k, m, f, g, ha, hb, hx, hy, hf, h⟩ := h2 x y
  rw [hx, hy]
  exact h.trans ((mono _ _ (fun r => h1 _ _ _ _ _ _ (ha _).1 (hb _).1 (ha _).2.1 (ha _).2.2.1
    (hb _).2.1 (hb _).2.2.1) κ).trans (h3 θ η κ _ _ f g hf))

-- Sign expansions.

theorem digit_ne {s : Surreal.{u}} {i : Ordinal.{u}} (h : i < s.len) : digit s i ≠ 0 := by
  rw [digit, dif_pos h]
  split_ifs <;> decide

theorem digit_out {s : Surreal.{u}} {i : Ordinal.{u}} (h : s.len ≤ i) : digit s i = 0 := by
  rw [digit, dif_neg h.not_gt]

theorem digit_abs (s : Surreal.{u}) (i : Ordinal.{u}) : -1 ≤ digit s i ∧ digit s i ≤ 1 := by
  rw [digit]
  split_ifs <;> decide

theorem len_eq {s t : Surreal.{u}} (h : ∀ i, digit s i = digit t i) : s.len = t.len := by
  apply le_antisymm <;> by_contra! hc
  · exact digit_ne hc ((h _).trans (digit_out le_rfl))
  · exact digit_ne hc ((h _).symm.trans (digit_out le_rfl))

theorem ext_digit {s t : Surreal.{u}} (h : ∀ i, digit s i = digit t i) : s = t := by
  have hl := len_eq h
  obtain ⟨a, f⟩ := s
  obtain ⟨b, g⟩ := t
  obtain rfl : a = b := hl
  congr 1
  ext ⟨i, hi⟩
  have := h i
  simp only [digit, dif_pos hi] at this
  cases hf : f ⟨i, hi⟩ <;> cases hg : g ⟨i, hi⟩ <;> simp [hf, hg] at this ⊢

theorem ext_len {s t : Surreal.{u}} (hl : s.len = t.len) (h : ∀ i < s.len, digit s i = digit t i) :
    s = t := ext_digit fun i => by
  rcases lt_or_ge i s.len with hi | hi
  · exact h i hi
  · rw [digit_out hi, digit_out (hl ▸ hi)]

theorem exists_diff {s t : Surreal.{u}} (h : s ≠ t) :
    ∃ i, (∀ j < i, digit s j = digit t j) ∧ digit s i ≠ digit t i := by
  have : ∃ i, digit s i ≠ digit t i := by
    by_contra! hc
    exact h (ext_digit hc)
  obtain ⟨i, hi, hm⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u}))
    {i | digit s i ≠ digit t i} this
  exact ⟨i, fun j hj => by_contra fun hc => hm j hc hj, hi⟩

theorem less_irrefl (s : Surreal.{u}) : ¬ Less s s := fun ⟨_, _, h⟩ => lt_irrefl _ h

theorem less_trans {s t r : Surreal.{u}} (h : Less s t) (h' : Less t r) : Less s r := by
  obtain ⟨i, hi, hi'⟩ := h
  obtain ⟨j, hj, hj'⟩ := h'
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k (hk.trans hij)), hi'.trans_eq (hj i hij)⟩
  · exact ⟨i, fun k hk => (hi k hk).trans (hj k hk), hi'.trans hj'⟩
  · exact ⟨j, fun k hk => (hi k (hk.trans hij)).trans (hj k hk), (hi j hij).trans_lt hj'⟩

theorem less_total (s t : Surreal.{u}) : Less s t ∨ s = t ∨ Less t s := by
  by_cases h : s = t
  · exact Or.inr (Or.inl h)
  · obtain ⟨i, hi, hi'⟩ := exists_diff h
    rcases hi'.lt_or_gt with h' | h'
    · exact Or.inl ⟨i, hi, h'⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hi j hj).symm, h'⟩)

theorem exists_prefix {c : Surreal.{u}} {i : Ordinal.{u}} (h : i < c.len) :
    ∃ p, IsPrefix p c ∧ p.len = i := by
  refine ⟨⟨i, fun j => c.signs ⟨j.1, j.2.trans h⟩⟩, ⟨h, fun j hj => ?_⟩, rfl⟩
  have hj' : j < i := hj
  simp only [digit, dif_pos hj', dif_pos (hj'.trans h)]

/-- A prefix of `y` that is continued downwards lies above everything below `y`, up to equality. -/
theorem less_of_agree {l y q : Surreal.{u}} (hq : ∀ j < q.len, digit y j = digit q j)
    (h : digit y q.len ≤ 0) (hl : Less l y) : Less l q := by
  rcases h.lt_or_eq with h | h
  · exact less_trans hl ⟨q.len, hq, by rwa [digit_out le_rfl]⟩
  · have hy : y.len ≤ q.len := by
      by_contra! hc
      exact digit_ne hc h
    have : y = q := ext_digit fun i => by
      rcases lt_or_ge i q.len with hi | hi
      · exact hq i hi
      · rw [digit_out hi, digit_out (hy.trans hi)]
    exact this ▸ hl

theorem agree_less {r y q : Surreal.{u}} (hq : ∀ j < q.len, digit y j = digit q j)
    (h : 0 ≤ digit y q.len) (hr : Less y r) : Less q r := by
  rcases h.lt_or_eq with h | h
  · exact less_trans ⟨q.len, fun j hj => (hq j hj).symm, by rwa [digit_out le_rfl]⟩ hr
  · have hy : y.len ≤ q.len := by
      by_contra! hc
      exact digit_ne hc h.symm
    have : y = q := ext_digit fun i => by
      rcases lt_or_ge i q.len with hi | hi
      · exact hq i hi
      · rw [digit_out hi, digit_out (hy.trans hi)]
    exact this ▸ hr

theorem between_min {L R : Set Surreal.{u}} {c y : Surreal.{u}} (h : Between L R c)
    (h' : ∀ p, IsPrefix p c → ¬ Between L R p) (hy : Between L R y) : y = c ∨ c.len < y.len := by
  by_contra! hc
  obtain ⟨hne, hlen⟩ := hc
  obtain ⟨i, hi, hd⟩ := exists_diff hne
  have hic : i < c.len := by
    by_contra! hc
    exact hd (by rw [digit_out hc, digit_out (hlen.trans hc)])
  obtain ⟨q, hq, rfl⟩ := exists_prefix hic
  have hyq (j) (hj : j < q.len) : digit y j = digit q j := (hi j hj).trans (hq.2 j hj).symm
  have hcq (j) (hj : j < q.len) : digit c j = digit q j := (hq.2 j hj).symm
  refine h' q hq ⟨fun l hl => ?_, fun r hr => ?_⟩
  · rcases le_total (digit y q.len) 0 with h0 | h0
    · exact less_of_agree hyq h0 (hy.1 l hl)
    · refine less_of_agree hcq ?_ (h.1 l hl)
      have h1 := digit_abs y q.len
      have h2 := digit_abs c q.len
      have h3 := digit_ne hic
      by_contra! h4
      rcases h0.lt_or_eq with h5 | h5
      · omega
      · exact h' q hq ((ext_digit fun i => by
          rcases lt_or_ge i q.len with hi | hi
          · exact hyq i hi
          · have : y.len ≤ q.len := by
              by_contra! hc
              exact digit_ne hc h5.symm
            rw [digit_out hi, digit_out (this.trans hi)] : y = q) ▸ hy)
  · rcases le_total 0 (digit y q.len) with h0 | h0
    · exact agree_less hyq h0 (hy.2 r hr)
    · refine agree_less hcq ?_ (h.2 r hr)
      have h1 := digit_abs y q.len
      have h2 := digit_abs c q.len
      have h3 := digit_ne hic
      by_contra! h4
      rcases h0.lt_or_eq with h5 | h5
      · omega
      · exact h' q hq ((ext_digit fun i => by
          rcases lt_or_ge i q.len with hi | hi
          · exact hyq i hi
          · have : y.len ≤ q.len := by
              by_contra! hc
              exact digit_ne hc h5
            rw [digit_out hi, digit_out (this.trans hi)] : y = q) ▸ hy)

theorem simplest_eq {L R : Set Surreal.{u}} {c : Surreal.{u}} (h : Between L R c)
    (h' : ∀ p, IsPrefix p c → ¬ Between L R p) : simplest L R = c := by
  have hm : ∃ x, Between L R x ∧ ∀ y, Between L R y → x.len ≤ y.len :=
    ⟨c, h, fun y hy => (between_min h h' hy).elim (fun e => e ▸ le_rfl) le_of_lt⟩
  have hs : simplest L R = Classical.choose hm := by
    rw [simplest]
    exact dif_pos hm
  rw [hs]
  have := Classical.choose_spec hm
  exact (between_min h h' this.1).resolve_right (this.2 c h).not_gt

theorem simplest_between {L R : Set Surreal.{u}} (h : ∃ x, Between L R x) :
    Between L R (simplest L R) ∧ ∀ p, IsPrefix p (simplest L R) → ¬ Between L R p := by
  have hm : ∃ x, Between L R x ∧ ∀ y, Between L R y → x.len ≤ y.len := by
    obtain ⟨x, hx, hm⟩ := (InvImage.wf Surreal.len (wellFounded_lt (α := Ordinal.{u}))).has_min
      {x | Between L R x} h
    exact ⟨x, hx, fun y hy => not_lt.1 (hm y hy)⟩
  have hs : simplest L R = Classical.choose hm := by
    rw [simplest]
    exact dif_pos hm
  rw [hs]
  have := Classical.choose_spec hm
  exact ⟨this.1, fun p hp hb => (this.2 p hb).not_gt hp.1⟩

theorem simplest_none {L R : Set Surreal.{u}} (h : ¬ ∃ x, Between L R x) :
    (simplest L R).len = 0 := by
  rw [simplest, dif_neg fun ⟨x, hx, _⟩ => h ⟨x, hx⟩]

/-- A bounded cut has a separator: follow the signs that keep the prefix between the two sides. -/
theorem exists_between {L R : Set Surreal.{u}} {B : Ordinal.{u}} (hL : ∀ l ∈ L, l.len < B)
    (hR : ∀ r ∈ R, r.len < B) (h : ∀ l ∈ L, ∀ r ∈ R, Less l r) : ∃ x, Between L R x := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Ordinal.{u} → Bool, ∀ i, F i = true ↔
      ∃ l ∈ L, ¬ Less l ⟨i, fun j => F j.1⟩ := by
    refine ⟨(wellFounded_lt (α := Ordinal.{u})).fix fun i F =>
      decide (∃ l ∈ L, ¬ Less l ⟨i, fun j => F j.1 j.2⟩), fun i => ?_⟩
    rw [WellFounded.fix_eq, decide_eq_true_eq]
  obtain ⟨D, hD⟩ : ∃ D : Ordinal.{u} → ℤ, ∀ j, D j = if F j = true then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hd {i j : Ordinal.{u}} (hj : j < i) : digit ⟨i, fun j => F j.1⟩ j = D j := by
    rw [digit, dif_pos (show j < Surreal.len ⟨i, fun j => F j.1⟩ from hj), hD]
  have h0 (i : Ordinal.{u}) : digit ⟨i, fun j => F j.1⟩ i = 0 := digit_out le_rfl
  have hz {s : Surreal.{u}} {i k : Ordinal.{u}} (hs : digit s i = 0) (hk : i ≤ k) :
      digit s k = 0 := digit_out ((not_lt.1 fun hc => digit_ne hc hs).trans hk)
  have HL (l) (hl : l ∈ L) (j) (hj : ∀ k < j, digit l k = D k) (hn : digit l j ≠ D j) :
      digit l j < D j := by
    have h1 := digit_abs l j
    by_cases hf : F j = true
    · rw [hD, if_pos hf] at hn ⊢
      omega
    · have h2 : Less l ⟨j, fun j => F j.1⟩ := by
        by_contra hc
        exact hf ((hF j).2 ⟨l, hl, hc⟩)
      obtain ⟨k, hk, hk'⟩ := h2
      rw [hD, if_neg hf] at hn
      rcases lt_trichotomy k j with h3 | rfl | h3
      · rw [hd h3, hj k h3] at hk'
        exact (lt_irrefl _ hk').elim
      · rw [h0] at hk'
        omega
      · have h4 := hk j h3
        rw [h0] at h4
        rw [hz h4 h3.le, hz (h0 j) h3.le] at hk'
        exact (lt_irrefl _ hk').elim
  have HR (r) (hr : r ∈ R) (j) (hj : ∀ k < j, digit r k = D k) (hn : digit r j ≠ D j) :
      D j < digit r j := by
    have h1 := digit_abs r j
    by_cases hf : F j = true
    · obtain ⟨l, hl, hc⟩ := (hF j).1 hf
      have hl' (k) (hk : k < j) : digit l k = D k := by
        by_contra hne
        obtain ⟨i, hi, hm⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min
          {k | digit l k ≠ D k} ⟨k, hne⟩
        have hij : i < j := (not_lt.1 (hm k hne)).trans_lt hk
        have hi' (k) (hk : k < i) : digit l k = D k := by_contra fun h => hm k h hk
        exact hc ⟨i, fun k hk => (hi' k hk).trans (hd (hk.trans hij)).symm, by
          rw [hd hij]
          exact HL l hl i hi' hi⟩
      have h2 : 0 ≤ digit l j := by
        by_contra! h2
        exact hc ⟨j, fun k hk => (hl' k hk).trans (hd hk).symm, by rwa [h0]⟩
      obtain ⟨k, hk, hk'⟩ := h l hl r hr
      rw [hD, if_pos hf] at hn
      rcases lt_trichotomy k j with h3 | rfl | h3
      · rw [hl' k h3, hj k h3] at hk'
        exact (lt_irrefl _ hk').elim
      · omega
      · have h4 := hk j h3
        have h5 : digit l j = 0 := by omega
        rw [hz h5 h3.le, hz (h4 ▸ h5) h3.le] at hk'
        exact (lt_irrefl _ hk').elim
    · rw [hD, if_neg hf] at hn ⊢
      omega
  have hw (s : Surreal.{u}) (hs : s.len < B) :
      ∃ i < B, (∀ k < i, digit s k = D k) ∧ digit s i ≠ D i := by
    have h1 : digit s s.len ≠ D s.len := by
      rw [digit_out le_rfl, hD]
      split_ifs <;> decide
    obtain ⟨i, hi, hm⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min
      {k | digit s k ≠ D k} ⟨_, h1⟩
    exact ⟨i, (not_lt.1 (hm _ h1)).trans_lt hs, fun k hk => by_contra fun h => hm k h hk, hi⟩
  refine ⟨⟨B, fun j => F j.1⟩, fun l hl => ?_, fun r hr => ?_⟩
  · obtain ⟨i, hi, hi', hn⟩ := hw l (hL l hl)
    exact ⟨i, fun k hk => (hi' k hk).trans (hd (hk.trans hi)).symm, by
      rw [hd hi]
      exact HL l hl i hi' hn⟩
  · obtain ⟨i, hi, hi', hn⟩ := hw r (hR r hr)
    exact ⟨i, fun k hk => (hd (hk.trans hi)).trans (hi' k hk).symm, by
      rw [hd hi]
      exact HR r hr i hi' hn⟩

-- A countable set closed under witnesses, and its collapse.

theorem exists_closed {α : Type v} {n : ℕ} (R : Fin n → α → α → α → (Fin 4 → α) → Prop)
    {S : Set α} (hS : S.Countable) : ∃ Z : Set α, S ⊆ Z ∧ Z.Countable ∧
      ∀ i, ∀ x ∈ Z, ∀ y ∈ Z, ∀ p ∈ Z, (∃ a, R i x y p a) → ∃ a, (∀ k, a k ∈ Z) ∧ R i x y p a := by
  have hw : ∀ i x y p, ∃ s : Set α, s.Countable ∧
      ((∃ a, R i x y p a) → ∃ a, (∀ k, a k ∈ s) ∧ R i x y p a) := by
    intro i x y p
    by_cases h : ∃ a, R i x y p a
    · obtain ⟨a, ha⟩ := h
      exact ⟨Set.range a, Set.countable_range a, fun _ => ⟨a, fun k => ⟨k, rfl⟩, ha⟩⟩
    · exact ⟨∅, Set.countable_empty, fun h' => (h h').elim⟩
  choose f hf hf' using hw
  let T : ℕ → Set α := fun k =>
    Nat.rec S (fun _ A => A ∪ ⋃ i, ⋃ x ∈ A, ⋃ y ∈ A, ⋃ p ∈ A, f i x y p) k
  have hT (k) : (T k).Countable := by
    induction k with
    | zero => exact hS
    | succ k ih =>
      exact ih.union (Set.countable_iUnion fun i => ih.biUnion fun x _ => ih.biUnion fun y _ =>
        ih.biUnion fun p _ => hf i x y p)
  have hm : Monotone T := monotone_nat_of_le_succ fun k => Set.subset_union_left
  refine ⟨⋃ k, T k, Set.subset_iUnion T 0, Set.countable_iUnion hT, fun i x hx y hy p hp h => ?_⟩
  obtain ⟨k₁, h₁⟩ := Set.mem_iUnion.1 hx
  obtain ⟨k₂, h₂⟩ := Set.mem_iUnion.1 hy
  obtain ⟨k₃, h₃⟩ := Set.mem_iUnion.1 hp
  obtain ⟨a, ha, ha'⟩ := hf' i x y p h
  refine ⟨a, fun k => Set.mem_iUnion.2 ⟨k₁ + k₂ + k₃ + 1, Or.inr ?_⟩, ha'⟩
  simp only [Set.mem_iUnion]
  exact ⟨i, x, hm (by omega) h₁, y, hm (by omega) h₂, p, hm (by omega) h₃, ha k⟩

theorem exists_collapse {X : Set Ordinal.{u}} (hX : X.Countable) : ∃ π : Ordinal.{u} → Ordinal.{0},
    (∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b) ∧ ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b := by
  have hc := hX.to_subtype
  obtain ⟨π, hπ⟩ : ∃ π : Ordinal.{u} → Ordinal.{0},
      ∀ a, π a = ⨆ b : {b : X // b.1 < a}, (π b.1.1 + 1) :=
    ⟨(wellFounded_lt (α := Ordinal.{u})).fix fun a F => ⨆ b : {b : X // b.1 < a}, (F b.1.1 b.2 + 1),
      fun a => WellFounded.fix_eq _ _ _⟩
  refine ⟨π, fun a ha b hb h => ?_, fun a => ?_⟩
  · rw [hπ b]
    exact (lt_add_one _).trans_le
      (le_ciSup (f := fun b : {c : X // c.1 < b} => π b.1.1 + 1) bddAbove_of_small ⟨⟨a, ha⟩, h⟩)
  · induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro ha b hb
      rw [hπ a, Ordinal.lt_iSup_iff] at hb
      obtain ⟨⟨⟨c, hc⟩, hca⟩, hb⟩ := hb
      rcases (Order.lt_add_one_iff.1 hb).eq_or_lt with h | h
      · exact ⟨c, hc, h.symm⟩
      · exact ih c hca hc b h

theorem exists_map {X : Set Ordinal.{u}} {π : Ordinal.{u} → Ordinal.{0}}
    (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b) : ∃ Φ : Surreal.{u} → Surreal.{0},
      ∀ z, z.len ∈ X → (Φ z).len = π z.len ∧ ∀ i ∈ X, digit (Φ z) (π i) = digit z i := by
  classical
  refine ⟨fun z => ⟨π z.len, fun j => decide (∃ i ∈ X, π i = j.1 ∧ digit z i = 1)⟩,
    fun z hz => ⟨rfl, fun i hi => ?_⟩⟩
  have hinj (k) (hk : k ∈ X) (h : π k = π i) : k = i := by
    rcases lt_trichotomy k i with h' | h' | h'
    · exact ((h1 k hk i hi h').ne h).elim
    · exact h'
    · exact ((h1 i hi k hk h').ne' h).elim
  rcases lt_or_ge i z.len with h | h
  · have h' : π i < π z.len := h1 i hi _ hz h
    rw [digit, dif_pos h']
    simp only [decide_eq_true_eq]
    split_ifs with h2
    · obtain ⟨k, hk, hk', h3⟩ := h2
      rw [← h3, hinj k hk hk']
    · have h3 := digit_ne h
      have h4 := digit_abs z i
      have h5 : digit z i ≠ 1 := fun h => h2 ⟨i, hi, rfl, h⟩
      omega
  · rw [digit_out h, digit_out]
    rcases h.eq_or_lt with h | h
    · exact (congrArg π h).le
    · exact (h1 _ hz i hi h).le

section collapse
variable {Z : Set Surreal.{u}} {X : Set Ordinal.{u}} {π : Ordinal.{u} → Ordinal.{0}}
  {Φ : Surreal.{u} → Surreal.{0}}

theorem less_map (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b)
    (hd : ∀ z ∈ Z, ∀ i ∈ X, digit (Φ z) (π i) = digit z i)
    (hc : ∀ x ∈ Z, ∀ y ∈ Z, Less x y →
      ∃ i ∈ X, (∀ j < i, digit x j = digit y j) ∧ digit x i < digit y i) :
    ∀ x ∈ Z, ∀ y ∈ Z, (Less (Φ x) (Φ y) ↔ Less x y) := by
  have key (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (h : Less x y) : Less (Φ x) (Φ y) := by
    obtain ⟨i, hi, h3, h4⟩ := hc x hx y hy h
    refine ⟨π i, fun j hj => ?_, by rwa [hd x hx i hi, hd y hy i hi]⟩
    obtain ⟨k, hk, rfl⟩ := h2 i hi j hj
    rw [hd x hx k hk, hd y hy k hk]
    refine h3 k (not_le.1 fun hik => hj.not_ge ?_)
    rcases hik.eq_or_lt with h | h
    · rw [h]
    · exact (h1 i hi k hk h).le
  intro x hx y hy
  refine ⟨fun h => ?_, key x hx y hy⟩
  rcases less_total x y with h' | rfl | h'
  · exact h'
  · exact (less_irrefl _ h).elim
  · exact (less_irrefl _ (less_trans h (key y hy x hx h'))).elim

theorem prefix_map (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h3 : ∀ z ∈ Z, z.len ∈ X)
    (hl : ∀ z ∈ Z, (Φ z).len = π z.len)
    (hd : ∀ z ∈ Z, ∀ i ∈ X, digit (Φ z) (π i) = digit z i)
    (hc : ∀ x ∈ Z, ∀ i ∈ X, i < x.len → ∃ p ∈ Z, IsPrefix p x ∧ p.len = i) :
    ∀ c ∈ Z, ∀ q, (IsPrefix q (Φ c) ↔ ∃ p ∈ Z, IsPrefix p c ∧ Φ p = q) := by
  have hlt (a) (ha : a ∈ X) (b) (hb : b ∈ X) (h : π a < π b) : a < b := by
    refine not_le.1 fun hik => h.not_ge ?_
    rcases hik.eq_or_lt with h | h
    · rw [h]
    · exact (h1 b hb a ha h).le
  have key (c) (hcZ : c ∈ Z) (p) (hp : p ∈ Z) (h : IsPrefix p c) : IsPrefix (Φ p) (Φ c) := by
    refine ⟨by rw [hl p hp, hl c hcZ]; exact h1 _ (h3 p hp) _ (h3 c hcZ) h.1, fun i hi => ?_⟩
    rw [hl p hp] at hi
    obtain ⟨k, hk, rfl⟩ := h2 _ (h3 p hp) i hi
    rw [hd p hp k hk, hd c hcZ k hk]
    exact h.2 k (hlt k hk _ (h3 p hp) hi)
  refine fun c hcZ q => ⟨fun h => ?_, fun ⟨p, hp, h, e⟩ => e ▸ key c hcZ p hp h⟩
  obtain ⟨i, hi, he⟩ := h2 _ (h3 c hcZ) q.len (hl c hcZ ▸ h.1)
  obtain ⟨p, hp, hpc, rfl⟩ := hc c hcZ i hi
    (hlt i hi _ (h3 c hcZ) (he ▸ hl c hcZ ▸ h.1))
  have hpl : (Φ p).len = q.len := (hl p hp).trans he
  refine ⟨p, hp, hpc, ext_len hpl fun j hj => ?_⟩
  rw [(key c hcZ p hp hpc).2 j hj, h.2 j (hpl ▸ hj)]

theorem digit_negate (x : Surreal.{u}) (i : Ordinal.{u}) : digit (negate x) i = - digit x i := by
  by_cases h : i < x.len
  · rw [digit, digit, dif_pos h, dif_pos (show i < (negate x).len from h)]
    cases hs : x.signs ⟨i, h⟩ <;> simp [negate, hs]
  · rw [digit_out (not_lt.1 h), digit_out (show (negate x).len ≤ i from not_lt.1 h), neg_zero]

theorem negate_map (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h3 : ∀ z ∈ Z, z.len ∈ X)
    (hl : ∀ z ∈ Z, (Φ z).len = π z.len)
    (hd : ∀ z ∈ Z, ∀ i ∈ X, digit (Φ z) (π i) = digit z i)
    (hn : ∀ x ∈ Z, negate x ∈ Z) : ∀ x ∈ Z, negate (Φ x) = Φ (negate x) := by
  intro x hx
  have h : (negate (Φ x)).len = π x.len := hl x hx
  refine ext_len (h.trans (hl _ (hn x hx)).symm) fun i hi => ?_
  rw [h] at hi
  obtain ⟨k, hk, rfl⟩ := h2 _ (h3 x hx) i hi
  rw [digit_negate, hd x hx k hk, hd _ (hn x hx) k hk, digit_negate]

theorem step {h0 : ∀ c ∈ Z, c.len = 0 → (Φ c).len = 0}
    (hless : ∀ x ∈ Z, ∀ y ∈ Z, (Less (Φ x) (Φ y) ↔ Less x y))
    (hpre : ∀ c ∈ Z, ∀ q, (IsPrefix q (Φ c) ↔ ∃ p ∈ Z, IsPrefix p c ∧ Φ p = q))
    {QL QR : Surreal.{u} → Surreal.{u} → Prop} {QL' QR' : Surreal.{0} → Surreal.{0} → Prop}
    {G : Surreal.{u} → Surreal.{u} → Surreal.{u}} {G' : Surreal.{0} → Surreal.{0} → Surreal.{0}}
    {B : Ordinal.{u}} (hB : ∀ a b, QL a b ∨ QR a b → (G a b).len < B)
    (hQL : ∀ a' b', QL' a' b' ↔ ∃ a ∈ Z, ∃ b ∈ Z, QL a b ∧ Φ a = a' ∧ Φ b = b')
    (hQR : ∀ a' b', QR' a' b' ↔ ∃ a ∈ Z, ∃ b ∈ Z, QR a b ∧ Φ a = a' ∧ Φ b = b')
    (hG : ∀ a ∈ Z, ∀ b ∈ Z, QL a b ∨ QR a b → G a b ∈ Z ∧ G' (Φ a) (Φ b) = Φ (G a b))
    {c : Surreal.{u}} (hc : c ∈ Z)
    (hce : c = simplest {z | ∃ a b, QL a b ∧ z = G a b} {z | ∃ a b, QR a b ∧ z = G a b})
    (wL : ∀ p ∈ Z, (∃ a : Fin 4 → Surreal.{u}, QL (a 0) (a 1) ∧ ¬ Less (G (a 0) (a 1)) p) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧ QL (a 0) (a 1) ∧ ¬ Less (G (a 0) (a 1)) p)
    (wR : ∀ p ∈ Z, (∃ a : Fin 4 → Surreal.{u}, QR (a 0) (a 1) ∧ ¬ Less p (G (a 0) (a 1))) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧ QR (a 0) (a 1) ∧ ¬ Less p (G (a 0) (a 1)))
    (wLR : (∃ a : Fin 4 → Surreal.{u}, QL (a 0) (a 1) ∧ QR (a 2) (a 3) ∧
        ¬ Less (G (a 0) (a 1)) (G (a 2) (a 3))) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧ QL (a 0) (a 1) ∧ QR (a 2) (a 3) ∧
        ¬ Less (G (a 0) (a 1)) (G (a 2) (a 3))) :
    simplest {z | ∃ a b, QL' a b ∧ z = G' a b} {z | ∃ a b, QR' a b ∧ z = G' a b} = Φ c := by
  have mL {a b} (ha : a ∈ Z) (hb : b ∈ Z) (h : QL a b) :
      Φ (G a b) ∈ {z | ∃ a b, QL' a b ∧ z = G' a b} :=
    ⟨Φ a, Φ b, (hQL _ _).2 ⟨a, ha, b, hb, h, rfl, rfl⟩, (hG a ha b hb (Or.inl h)).2.symm⟩
  have mR {a b} (ha : a ∈ Z) (hb : b ∈ Z) (h : QR a b) :
      Φ (G a b) ∈ {z | ∃ a b, QR' a b ∧ z = G' a b} :=
    ⟨Φ a, Φ b, (hQR _ _).2 ⟨a, ha, b, hb, h, rfl, rfl⟩, (hG a ha b hb (Or.inr h)).2.symm⟩
  by_cases he : ∃ x, Between {z | ∃ a b, QL a b ∧ z = G a b} {z | ∃ a b, QR a b ∧ z = G a b} x
  · obtain ⟨h1, h2⟩ := simplest_between he
    rw [← hce] at h1 h2
    refine simplest_eq ⟨?_, ?_⟩ fun q hq hb => ?_
    · rintro l ⟨a', b', h', rfl⟩
      obtain ⟨a, ha, b, hb, h, rfl, rfl⟩ := (hQL _ _).1 h'
      obtain ⟨h3, h4⟩ := hG a ha b hb (Or.inl h)
      rw [h4, hless _ h3 _ hc]
      exact h1.1 _ ⟨a, b, h, rfl⟩
    · rintro l ⟨a', b', h', rfl⟩
      obtain ⟨a, ha, b, hb, h, rfl, rfl⟩ := (hQR _ _).1 h'
      obtain ⟨h3, h4⟩ := hG a ha b hb (Or.inr h)
      rw [h4, hless _ hc _ h3]
      exact h1.2 _ ⟨a, b, h, rfl⟩
    · obtain ⟨p, hp, hpc, rfl⟩ := (hpre c hc q).1 hq
      refine h2 p hpc ⟨?_, ?_⟩
      · rintro l ⟨a, b, h, rfl⟩
        by_contra hn
        obtain ⟨f, hf, h, hn⟩ := wL p hp ⟨![a, b, a, b], h, hn⟩
        exact hn ((hless _ (hG _ (hf 0) _ (hf 1) (Or.inl h)).1 _ hp).1
          (hb.1 _ (mL (hf 0) (hf 1) h)))
      · rintro l ⟨a, b, h, rfl⟩
        by_contra hn
        obtain ⟨f, hf, h, hn⟩ := wR p hp ⟨![a, b, a, b], h, hn⟩
        exact hn ((hless _ hp _ (hG _ (hf 0) _ (hf 1) (Or.inr h)).1).1
          (hb.2 _ (mR (hf 0) (hf 1) h)))
  · have h1 : (Φ c).len = 0 := h0 c hc (hce ▸ simplest_none he)
    have h2 : ¬ ∃ x, Between {z | ∃ a b, QL' a b ∧ z = G' a b} {z | ∃ a b, QR' a b ∧ z = G' a b} x := by
      rintro ⟨v, hv⟩
      refine he (exists_between (B := B) ?_ ?_ ?_)
      · rintro l ⟨a, b, h, rfl⟩
        exact hB a b (Or.inl h)
      · rintro l ⟨a, b, h, rfl⟩
        exact hB a b (Or.inr h)
      · rintro l ⟨a, b, h, rfl⟩ r ⟨a', b', h', rfl⟩
        by_contra hn
        obtain ⟨f, hf, h, h', hn⟩ := wLR ⟨![a, b, a', b'], h, h', hn⟩
        exact hn ((hless _ (hG _ (hf 0) _ (hf 1) (Or.inl h)).1 _
          (hG _ (hf 2) _ (hf 3) (Or.inr h')).1).1
          (less_trans (hv.1 _ (mL (hf 0) (hf 1) h)) (hv.2 _ (mR (hf 2) (hf 3) h'))))
    refine ext_len ((simplest_none h2).trans h1.symm) fun i hi => ?_
    rw [simplest_none h2] at hi
    exact (not_lt_zero hi).elim

theorem exists_bound (x y : Surreal.{u}) (G : Surreal.{u} → Surreal.{u} → Surreal.{u}) :
    ∃ B : Ordinal.{u}, ∀ a b, (a = x ∨ IsPrefix a x) → (b = y ∨ IsPrefix b y) → (G a b).len < B := by
  have hs (x : Surreal.{u}) : Small.{u} {a | a = x ∨ IsPrefix a x} := by
    have hle (a : {a | a = x ∨ IsPrefix a x}) : a.1.len ≤ x.len :=
      a.2.elim (fun h => (congrArg Surreal.len h).le) fun h => h.1.le
    have hdig (a : {a | a = x ∨ IsPrefix a x}) (i) (hi : i < a.1.len) : digit a.1 i = digit x i :=
      a.2.elim (fun h => congrArg (digit · i) h) fun h => h.2 i hi
    refine small_of_injective (β := Set.Iic x.len) (f := fun a => ⟨a.1.len, hle a⟩) fun a b h => ?_
    have h : a.1.len = b.1.len := congrArg Subtype.val h
    exact Subtype.ext (ext_len h fun i hi => (hdig a i hi).trans (hdig b i (h ▸ hi)).symm)
  have := hs x
  have := hs y
  obtain ⟨B, hB⟩ := bddAbove_of_small (s := Set.range
    fun p : {a | a = x ∨ IsPrefix a x} × {b | b = y ∨ IsPrefix b y} => (G p.1.1 p.2.1).len)
  exact ⟨B + 1, fun a b ha hb => Order.lt_add_one_iff.2 (hB ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)⟩

end collapse

section collapse
variable {Z : Set Surreal.{u}} {Φ : Surreal.{u} → Surreal.{0}}

theorem add_eq (x y : Surreal.{u}) : add x y = simplest
    {z | ∃ a b, ((IsPrefix a x ∧ Less a x) ∧ b = y ∨ a = x ∧ IsPrefix b y ∧ Less b y) ∧ z = add a b}
    {z | ∃ a b, ((IsPrefix a x ∧ Less x a) ∧ b = y ∨ a = x ∧ IsPrefix b y ∧ Less y b) ∧ z = add a b} := by
  conv_lhs => rw [S_opg_length_of_surreal_product.add]
  congr 1 <;>
  · ext z
    constructor
    · rintro (⟨⟨a, ha⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩)
      · exact ⟨a, y, Or.inl ⟨ha, rfl⟩, rfl⟩
      · exact ⟨x, b, Or.inr ⟨rfl, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, rfl⟩ | ⟨rfl, hb⟩, rfl⟩
      · exact Or.inl ⟨⟨a, ha⟩, rfl⟩
      · exact Or.inr ⟨⟨b, hb⟩, rfl⟩

theorem mul_eq (x y : Surreal.{u}) : mul x y = simplest
    {z | ∃ a b, ((IsPrefix a x ∧ Less a x) ∧ IsPrefix b y ∧ Less b y ∨
      (IsPrefix a x ∧ Less x a) ∧ IsPrefix b y ∧ Less y b) ∧
      z = add (add (mul a y) (mul x b)) (negate (mul a b))}
    {z | ∃ a b, ((IsPrefix a x ∧ Less a x) ∧ IsPrefix b y ∧ Less y b ∨
      (IsPrefix a x ∧ Less x a) ∧ IsPrefix b y ∧ Less b y) ∧
      z = add (add (mul a y) (mul x b)) (negate (mul a b))} := by
  conv_lhs => rw [S_opg_length_of_surreal_product.mul]
  congr 1 <;>
  · ext z
    constructor
    · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
      · exact ⟨a, b, Or.inl ⟨ha, hb⟩, rfl⟩
      · exact ⟨a, b, Or.inr ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩ | ⟨ha, hb⟩, rfl⟩
      · exact Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
      · exact Or.inr ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem side_map (hless : ∀ x ∈ Z, ∀ y ∈ Z, (Less (Φ x) (Φ y) ↔ Less x y))
    (hpre : ∀ c ∈ Z, ∀ q, (IsPrefix q (Φ c) ↔ ∃ p ∈ Z, IsPrefix p c ∧ Φ p = q))
    {c : Surreal.{u}} (hc : c ∈ Z) (q : Surreal.{0}) :
    ((IsPrefix q (Φ c) ∧ Less q (Φ c)) ↔ ∃ p ∈ Z, (IsPrefix p c ∧ Less p c) ∧ Φ p = q) ∧
    ((IsPrefix q (Φ c) ∧ Less (Φ c) q) ↔ ∃ p ∈ Z, (IsPrefix p c ∧ Less c p) ∧ Φ p = q) := by
  constructor <;> constructor
  · rintro ⟨h, h'⟩
    obtain ⟨p, hp, h2, rfl⟩ := (hpre c hc q).1 h
    exact ⟨p, hp, ⟨h2, (hless _ hp _ hc).1 h'⟩, rfl⟩
  · rintro ⟨p, hp, ⟨h, h'⟩, rfl⟩
    exact ⟨(hpre c hc _).2 ⟨p, hp, h, rfl⟩, (hless _ hp _ hc).2 h'⟩
  · rintro ⟨h, h'⟩
    obtain ⟨p, hp, h2, rfl⟩ := (hpre c hc q).1 h
    exact ⟨p, hp, ⟨h2, (hless _ hc _ hp).1 h'⟩, rfl⟩
  · rintro ⟨p, hp, ⟨h, h'⟩, rfl⟩
    exact ⟨(hpre c hc _).2 ⟨p, hp, h, rfl⟩, (hless _ hc _ hp).2 h'⟩

theorem add_map (h0 : ∀ c ∈ Z, c.len = 0 → (Φ c).len = 0)
    (hless : ∀ x ∈ Z, ∀ y ∈ Z, (Less (Φ x) (Φ y) ↔ Less x y))
    (hpre : ∀ c ∈ Z, ∀ q, (IsPrefix q (Φ c) ↔ ∃ p ∈ Z, IsPrefix p c ∧ Φ p = q))
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, add x y ∈ Z)
    (wL : ∀ x ∈ Z, ∀ y ∈ Z, ∀ p ∈ Z, (∃ a : Fin 4 → Surreal.{u},
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ¬ Less (add (a 0) (a 1)) p) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ¬ Less (add (a 0) (a 1)) p)
    (wR : ∀ x ∈ Z, ∀ y ∈ Z, ∀ p ∈ Z, (∃ a : Fin 4 → Surreal.{u},
        ((IsPrefix (a 0) x ∧ Less x (a 0)) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ¬ Less p (add (a 0) (a 1))) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧
        ((IsPrefix (a 0) x ∧ Less x (a 0)) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ¬ Less p (add (a 0) (a 1)))
    (wLR : ∀ x ∈ Z, ∀ y ∈ Z, (∃ a : Fin 4 → Surreal.{u},
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ((IsPrefix (a 2) x ∧ Less x (a 2)) ∧ a 3 = y ∨ a 2 = x ∧ IsPrefix (a 3) y ∧ Less y (a 3)) ∧
        ¬ Less (add (a 0) (a 1)) (add (a 2) (a 3))) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ((IsPrefix (a 2) x ∧ Less x (a 2)) ∧ a 3 = y ∨ a 2 = x ∧ IsPrefix (a 3) y ∧ Less y (a 3)) ∧
        ¬ Less (add (a 0) (a 1)) (add (a 2) (a 3)))
    (x : Surreal.{u}) (hx : x ∈ Z) (y : Surreal.{u}) (hy : y ∈ Z) :
    add (Φ x) (Φ y) = Φ (add x y) := by
  have ih1 (a) (ha : a ∈ Z) (h : IsPrefix a x) : add (Φ a) (Φ y) = Φ (add a y) :=
    add_map h0 hless hpre hZ wL wR wLR a ha y hy
  have ih2 (b) (hb : b ∈ Z) (h : IsPrefix b y) : add (Φ x) (Φ b) = Φ (add x b) :=
    add_map h0 hless hpre hZ wL wR wLR x hx b hb
  obtain ⟨B, hB⟩ := exists_bound x y add
  rw [add_eq (Φ x) (Φ y)]
  refine step (h0 := h0) hless hpre (B := B) ?_ ?_ ?_ ?_ (hZ x hx y hy) (add_eq x y)
    (wL x hx y hy) (wR x hx y hy) (wLR x hx y hy)
  · rintro a b ((⟨h, rfl⟩ | ⟨rfl, h⟩) | (⟨h, rfl⟩ | ⟨rfl, h⟩))
    · exact hB _ _ (Or.inr h.1) (Or.inl rfl)
    · exact hB _ _ (Or.inl rfl) (Or.inr h.1)
    · exact hB _ _ (Or.inr h.1) (Or.inl rfl)
    · exact hB _ _ (Or.inl rfl) (Or.inr h.1)
  · intro a' b'
    rw [(side_map hless hpre hx a').1, (side_map hless hpre hy b').1]
    constructor
    · rintro (⟨⟨a, ha, h, rfl⟩, rfl⟩ | ⟨rfl, b, hb, h, rfl⟩)
      · exact ⟨a, ha, y, hy, Or.inl ⟨h, rfl⟩, rfl, rfl⟩
      · exact ⟨x, hx, b, hb, Or.inr ⟨rfl, h⟩, rfl, rfl⟩
    · rintro ⟨a, ha, b, hb, ⟨h, rfl⟩ | ⟨rfl, h⟩, rfl, rfl⟩
      · exact Or.inl ⟨⟨a, ha, h, rfl⟩, rfl⟩
      · exact Or.inr ⟨rfl, b, hb, h, rfl⟩
  · intro a' b'
    rw [(side_map hless hpre hx a').2, (side_map hless hpre hy b').2]
    constructor
    · rintro (⟨⟨a, ha, h, rfl⟩, rfl⟩ | ⟨rfl, b, hb, h, rfl⟩)
      · exact ⟨a, ha, y, hy, Or.inl ⟨h, rfl⟩, rfl, rfl⟩
      · exact ⟨x, hx, b, hb, Or.inr ⟨rfl, h⟩, rfl, rfl⟩
    · rintro ⟨a, ha, b, hb, ⟨h, rfl⟩ | ⟨rfl, h⟩, rfl, rfl⟩
      · exact Or.inl ⟨⟨a, ha, h, rfl⟩, rfl⟩
      · exact Or.inr ⟨rfl, b, hb, h, rfl⟩
  · rintro a ha b hb ((⟨h, rfl⟩ | ⟨rfl, h⟩) | (⟨h, rfl⟩ | ⟨rfl, h⟩))
    · exact ⟨hZ _ ha _ hb, ih1 a ha h.1⟩
    · exact ⟨hZ _ ha _ hb, ih2 b hb h.1⟩
    · exact ⟨hZ _ ha _ hb, ih1 a ha h.1⟩
    · exact ⟨hZ _ ha _ hb, ih2 b hb h.1⟩
termination_by (x.len, y.len)
decreasing_by
  · exact Prod.Lex.left _ _ h.1
  · exact Prod.Lex.right _ h.1

theorem mul_map (h0 : ∀ c ∈ Z, c.len = 0 → (Φ c).len = 0)
    (hless : ∀ x ∈ Z, ∀ y ∈ Z, (Less (Φ x) (Φ y) ↔ Less x y))
    (hpre : ∀ c ∈ Z, ∀ q, (IsPrefix q (Φ c) ↔ ∃ p ∈ Z, IsPrefix p c ∧ Φ p = q))
    (hZa : ∀ x ∈ Z, ∀ y ∈ Z, add x y ∈ Z) (hZn : ∀ x ∈ Z, negate x ∈ Z)
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, mul x y ∈ Z)
    (hadd : ∀ x ∈ Z, ∀ y ∈ Z, add (Φ x) (Φ y) = Φ (add x y))
    (hneg : ∀ x ∈ Z, negate (Φ x) = Φ (negate x))
    (wL : ∀ x ∈ Z, ∀ y ∈ Z, ∀ p ∈ Z, (∃ a : Fin 4 → Surreal.{u},
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less (a 1) y ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ¬ Less (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1)))) p) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less (a 1) y ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ¬ Less (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1)))) p)
    (wR : ∀ x ∈ Z, ∀ y ∈ Z, ∀ p ∈ Z, (∃ a : Fin 4 → Surreal.{u},
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less y (a 1) ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ¬ Less p (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1))))) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less y (a 1) ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ¬ Less p (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1)))))
    (wLR : ∀ x ∈ Z, ∀ y ∈ Z, (∃ a : Fin 4 → Surreal.{u},
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less (a 1) y ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ((IsPrefix (a 2) x ∧ Less (a 2) x) ∧ IsPrefix (a 3) y ∧ Less y (a 3) ∨
          (IsPrefix (a 2) x ∧ Less x (a 2)) ∧ IsPrefix (a 3) y ∧ Less (a 3) y) ∧
        ¬ Less (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1))))
          (add (add (mul (a 2) y) (mul x (a 3))) (negate (mul (a 2) (a 3))))) →
      ∃ a : Fin 4 → Surreal.{u}, (∀ k, a k ∈ Z) ∧
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less (a 1) y ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ((IsPrefix (a 2) x ∧ Less (a 2) x) ∧ IsPrefix (a 3) y ∧ Less y (a 3) ∨
          (IsPrefix (a 2) x ∧ Less x (a 2)) ∧ IsPrefix (a 3) y ∧ Less (a 3) y) ∧
        ¬ Less (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1))))
          (add (add (mul (a 2) y) (mul x (a 3))) (negate (mul (a 2) (a 3)))))
    (x : Surreal.{u}) (hx : x ∈ Z) (y : Surreal.{u}) (hy : y ∈ Z) :
    mul (Φ x) (Φ y) = Φ (mul x y) := by
  have ih1 (a) (ha : a ∈ Z) (h : IsPrefix a x) (b) (hb : b ∈ Z) : mul (Φ a) (Φ b) = Φ (mul a b) :=
    mul_map h0 hless hpre hZa hZn hZ hadd hneg wL wR wLR a ha b hb
  have ih2 (b) (hb : b ∈ Z) (h : IsPrefix b y) : mul (Φ x) (Φ b) = Φ (mul x b) :=
    mul_map h0 hless hpre hZa hZn hZ hadd hneg wL wR wLR x hx b hb
  obtain ⟨B, hB⟩ := exists_bound x y fun a b => add (add (mul a y) (mul x b)) (negate (mul a b))
  rw [mul_eq (Φ x) (Φ y)]
  refine step (h0 := h0) hless hpre (B := B)
    (G := fun a b => add (add (mul a y) (mul x b)) (negate (mul a b)))
    (G' := fun a b => add (add (mul a (Φ y)) (mul (Φ x) b)) (negate (mul a b)))
    ?_ ?_ ?_ ?_ (hZ x hx y hy) (mul_eq x y) (wL x hx y hy) (wR x hx y hy) (wLR x hx y hy)
  · rintro a b ((⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩)) <;>
      exact hB _ _ (Or.inr h.1) (Or.inr h'.1)
  · intro a' b'
    rw [(side_map hless hpre hx a').1, (side_map hless hpre hy b').1,
      (side_map hless hpre hx a').2, (side_map hless hpre hy b').2]
    constructor
    · rintro (⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩ | ⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩)
      · exact ⟨a, ha, b, hb, Or.inl ⟨h, h'⟩, rfl, rfl⟩
      · exact ⟨a, ha, b, hb, Or.inr ⟨h, h'⟩, rfl, rfl⟩
    · rintro ⟨a, ha, b, hb, ⟨h, h'⟩ | ⟨h, h'⟩, rfl, rfl⟩
      · exact Or.inl ⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩
      · exact Or.inr ⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩
  · intro a' b'
    rw [(side_map hless hpre hx a').1, (side_map hless hpre hy b').1,
      (side_map hless hpre hx a').2, (side_map hless hpre hy b').2]
    constructor
    · rintro (⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩ | ⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩)
      · exact ⟨a, ha, b, hb, Or.inl ⟨h, h'⟩, rfl, rfl⟩
      · exact ⟨a, ha, b, hb, Or.inr ⟨h, h'⟩, rfl, rfl⟩
    · rintro ⟨a, ha, b, hb, ⟨h, h'⟩ | ⟨h, h'⟩, rfl, rfl⟩
      · exact Or.inl ⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩
      · exact Or.inr ⟨⟨a, ha, h, rfl⟩, b, hb, h', rfl⟩
  · intro a ha b hb h
    have h' : IsPrefix a x ∧ IsPrefix b y := by
      rcases h with (h | h) | (h | h) <;> exact ⟨h.1.1, h.2.1⟩
    have m1 := hZ _ ha _ hy
    have m2 := hZ _ hx _ hb
    have m3 := hZ _ ha _ hb
    refine ⟨hZa _ (hZa _ m1 _ m2) _ (hZn _ m3), ?_⟩
    rw [ih1 a ha h'.1 y hy, ih2 b hb h'.2, ih1 a ha h'.1 b hb, hneg _ m3, hadd _ m1 _ m2,
      hadd _ (hZa _ m1 _ m2) _ (hZn _ m3)]
termination_by (x.len, y.len)
decreasing_by
  · exact Prod.Lex.left _ _ h.1
  · exact Prod.Lex.right _ h.1

end collapse

-- The collapse respects ordinal arithmetic.

section ordinals
variable {X : Set Ordinal.{u}} {π : Ordinal.{u} → Ordinal.{0}}

theorem le_of_lts (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b)
    (hlt : ∀ a ∈ X, ∀ b ∈ X, π a < π b → a < b)
    {a} (ha : a ∈ X) {γ : Ordinal.{0}} (h : ∀ d ∈ X, d < a → π d < γ) : π a ≤ γ := by
  by_contra hn
  obtain ⟨c, hc, he⟩ := h2 a ha γ (not_le.1 hn)
  exact (h c hc (hlt c hc a ha (he ▸ not_le.1 hn))).ne he

theorem lts_of (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b) :
    ∀ a ∈ X, ∀ b ∈ X, π a < π b → a < b := by
  refine fun a ha b hb h => not_le.1 fun hik => h.not_ge ?_
  rcases hik.eq_or_lt with h | h
  · rw [h]
  · exact (h1 b hb a ha h).le

theorem pi_zero (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h0 : 0 ∈ X) : π 0 = 0 := by
  refine le_antisymm (le_of_lts h2 (lts_of h1) h0 fun d _ hd => ?_) bot_le
  exact (not_lt_zero hd).elim

theorem pi_add (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b)
    (ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X) (hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X)
    (a) (haX : a ∈ X) (b) : b ∈ X → π (a + b) = π a + π b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb
    have hab := ha a haX b hb
    apply le_antisymm
    · refine le_of_lts h2 (lts_of h1) hab fun d hd h => ?_
      rcases lt_or_ge d a with h' | h'
      · exact (h1 d hd a haX h').trans_le le_self_add
      · have h3 : d - a ∈ X := hs d hd a haX
        have h4 : a + (d - a) = d := Ordinal.add_sub_cancel_of_le h'
        have h5 : d - a < b := by rwa [← h4, add_lt_add_iff_left] at h
        rw [← h4, ih _ h5 h3, add_lt_add_iff_left]
        exact h1 _ h3 b hb h5
    · by_contra hn
      rw [not_le] at hn
      have h3 : π a ≤ π (a + b) := by
        rcases (le_self_add : a ≤ a + b).eq_or_lt with h | h
        · rw [← h]
        · exact (h1 a haX _ hab h).le
      have h4 : π a + (π (a + b) - π a) = π (a + b) := Ordinal.add_sub_cancel_of_le h3
      rw [← h4, add_lt_add_iff_left] at hn
      obtain ⟨d, hd, he⟩ := h2 b hb _ hn
      have h5 := lts_of h1 d hd b hb (he ▸ hn)
      rw [← he, ← ih d h5 hd] at h4
      exact (h1 _ (ha a haX d hd) _ hab ((add_lt_add_iff_left a).2 h5)).ne h4

theorem pi_mul (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h0 : 0 ∈ X)
    (ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X) (hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X)
    (a) (haX : a ∈ X) (n : ℕ) : a * n ∈ X ∧ π (a * n) = π a * n := by
  induction n with
  | zero => simpa using ⟨h0, pi_zero h1 h2 h0⟩
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, mul_add_one, mul_add_one]
    exact ⟨ha _ ih.1 _ haX, by rw [pi_add h1 h2 ha hs _ ih.1 _ haX, ih.2]⟩

theorem pi_nat (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h0 : 0 ∈ X) (h01 : 1 ∈ X)
    (ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X) (hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X)
    (n : ℕ) : (n : Ordinal.{u}) ∈ X ∧ π n = n := by
  have h : π 1 = 1 := by
    apply le_antisymm
    · refine le_of_lts h2 (lts_of h1) h01 fun d _ hd => ?_
      rw [Order.lt_one_iff.1 hd, pi_zero h1 h2 h0]
      exact zero_lt_one
    · rw [Order.one_le_iff_ne_zero, ← pi_zero h1 h2 h0]
      exact (h1 0 h0 1 h01 zero_lt_one).ne'
  simpa [h] using pi_mul h1 h2 h0 ha hs 1 h01 n

theorem lt_opow_nat {a d : Ordinal.{v}} (h : d ≠ 0) (hd : d < ω ^ a) :
    log ω d < a ∧ ∃ n : ℕ, d < ω ^ log ω d * n := by
  have h3 := lt_opow_succ_log_self one_lt_omega0 d
  refine ⟨(lt_opow_iff_log_lt one_lt_omega0 h).1 hd, ?_⟩
  rw [opow_succ, lt_mul_iff_of_isSuccLimit isSuccLimit_omega0] at h3
  obtain ⟨c, hc, h3⟩ := h3
  obtain ⟨n, rfl⟩ := lt_omega0.1 hc
  exact ⟨n, h3⟩

theorem opow_mul_lt {a e : Ordinal.{v}} (h : e < a) (n : ℕ) : ω ^ e * n < ω ^ a :=
  (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (opow_pos e omega0_pos)).trans_le
    ((opow_succ ω e).symm.le.trans (opow_le_opow_right omega0_pos (Order.succ_le_of_lt h)))

theorem pi_opow (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h0 : 0 ∈ X)
    (ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X) (hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X)
    (hp : ∀ a ∈ X, ω ^ a ∈ X) (hl : ∀ a ∈ X, log ω a ∈ X)
    (a) : a ∈ X → π (ω ^ a) = ω ^ π a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro haX
    apply le_antisymm
    · refine le_of_lts h2 (lts_of h1) (hp a haX) fun d hd h => ?_
      by_cases h3 : d = 0
      · rw [h3, pi_zero h1 h2 h0]
        exact opow_pos _ omega0_pos
      · obtain ⟨h4, n, h5⟩ := lt_opow_nat h3 h
        obtain ⟨h6, h7⟩ := pi_mul h1 h2 h0 ha hs _ (hp _ (hl d hd)) n
        refine (h1 _ hd _ h6 h5).trans ?_
        rw [h7, ih _ h4 (hl d hd)]
        exact opow_mul_lt (h1 _ (hl d hd) _ haX h4) n
    · by_contra hn
      rw [not_le] at hn
      have h3 : π (ω ^ a) ≠ 0 := by
        rw [← pi_zero h1 h2 h0]
        exact (h1 _ h0 _ (hp a haX) (opow_pos _ omega0_pos)).ne'
      obtain ⟨h4, n, h5⟩ := lt_opow_nat h3 hn
      obtain ⟨d, hd, he⟩ := h2 a haX _ h4
      have h6 := lts_of h1 d hd a haX (he ▸ h4)
      obtain ⟨h7, h8⟩ := pi_mul h1 h2 h0 ha hs _ (hp _ hd) n
      rw [← he, ← ih d h6 hd, ← h8] at h5
      exact h5.not_gt (h1 _ h7 _ (hp a haX) (opow_mul_lt h6 n))

theorem pi_CNF (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h0 : 0 ∈ X) (h01 : 1 ∈ X)
    (ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X) (hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X)
    (hp : ∀ a ∈ X, ω ^ a ∈ X) (hl : ∀ a ∈ X, log ω a ∈ X)
    (a) : a ∈ X → CNF ω (π a) = (CNF ω a).map (Prod.map π π) ∧
      ∀ t ∈ CNF ω a, t.1 ∈ X ∧ ∃ n : ℕ, t.2 = n := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro haX
    by_cases h : a = 0
    · subst h
      rw [pi_zero h1 h2 h0]
      simp
    have hne : (ω : Ordinal.{u}) ^ log ω a ≠ 0 := opow_ne_zero _ omega0_ne_zero
    obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt a one_lt_omega0)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact (div_opow_log_pos ω h).ne' (by simpa using hn)
    have hr := mod_lt a hne
    have he : ω ^ log ω a * n + a % ω ^ log ω a = a := by
      rw [← hn]
      exact div_add_mod _ _
    obtain ⟨h6, h7⟩ := pi_mul h1 h2 h0 ha hs _ (hp _ (hl a haX)) n
    have hrX : a % ω ^ log ω a ∈ X := by
      have := hs _ haX _ h6
      rwa [← hn, ← mod_def] at this
    have hra : a % ω ^ log ω a < a := mod_opow_log_lt_self ω h
    obtain ⟨h8, h9⟩ := ih _ hra hrX
    rw [pi_opow h1 h2 h0 ha hs hp hl _ (hl a haX)] at h7
    have h10 : π a = ω ^ π (log ω a) * n + π (a % ω ^ log ω a) := by
      rw [← h7, ← pi_add h1 h2 ha hs _ h6 _ hrX, he]
    have h11 : π (a % ω ^ log ω a) < ω ^ π (log ω a) := by
      rw [← pi_opow h1 h2 h0 ha hs hp hl _ (hl a haX)]
      exact h1 _ hrX _ (hp _ (hl a haX)) hr
    have h12 : CNF ω a = (log ω a, (n : Ordinal.{u})) :: CNF ω (a % ω ^ log ω a) := by
      rw [CNF.ne_zero h, hn]
    rw [h10, CNF.opow_mul_add one_lt_omega0 (Nat.cast_ne_zero.2 hn0) (natCast_lt_omega0 n) h11, h12]
    refine ⟨by simp [h8, (pi_nat h1 h2 h0 h01 ha hs n).2], fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨hl a haX, n, rfl⟩
    · exact h9 t ht

theorem pi_terms (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h0 : 0 ∈ X) (h01 : 1 ∈ X)
    (ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X) (hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X)
    (hp : ∀ a ∈ X, ω ^ a ∈ X) (hl : ∀ a ∈ X, log ω a ∈ X)
    (L : List (Ordinal.{u} × Ordinal.{u})) (hL : ∀ t ∈ L, t.1 ∈ X ∧ ∃ n : ℕ, t.2 = n) :
    fromCantorTerms L ∈ X ∧ fromCantorTerms (L.map (Prod.map π π)) = π (fromCantorTerms L) := by
  have key (M : List (Ordinal.{u} × Ordinal.{u})) (hM : ∀ t ∈ M, t.1 ∈ X ∧ ∃ n : ℕ, t.2 = n)
      (c) (hc : c ∈ X) : M.foldl (fun a t => a + ω ^ t.1 * t.2) c ∈ X ∧
        (M.map (Prod.map π π)).foldl (fun a t => a + ω ^ t.1 * t.2) (π c) =
          π (M.foldl (fun a t => a + ω ^ t.1 * t.2) c) := by
    induction M generalizing c with
    | nil => exact ⟨hc, rfl⟩
    | cons t M ih =>
      obtain ⟨h3, n, h4⟩ := hM t List.mem_cons_self
      obtain ⟨h6, h7⟩ := pi_mul h1 h2 h0 ha hs _ (hp _ h3) n
      have h8 := ih (fun t ht => hM t (List.mem_cons_of_mem _ ht)) (c + ω ^ t.1 * t.2)
        (ha _ hc _ (h4 ▸ h6))
      refine ⟨h8.1, ?_⟩
      rw [List.foldl_cons, ← h8.2, List.map_cons, List.foldl_cons]
      congr 1
      rw [Prod.map_fst, Prod.map_snd, h4, pi_add h1 h2 ha hs _ hc _ h6, h7,
        pi_opow h1 h2 h0 ha hs hp hl _ h3, (pi_nat h1 h2 h0 h01 ha hs n).2]
  have h3 := key (L.mergeSort (fun a b => decide (b.1 ≤ a.1)))
    (fun t ht => hL t (List.mem_mergeSort.1 ht)) 0 h0
  refine ⟨h3.1, ?_⟩
  rw [fromCantorTerms, fromCantorTerms, ← h3.2, pi_zero h1 h2 h0, List.map_mergeSort]
  intro a ha' b hb'
  refine decide_eq_decide.2 ?_
  rw [Prod.map_fst, Prod.map_fst, ← not_lt, ← not_lt]
  exact not_congr ⟨h1 _ (hL a ha').1 _ (hL b hb').1, lts_of h1 _ (hL a ha').1 _ (hL b hb').1⟩

theorem pi_product (h1 : ∀ a ∈ X, ∀ b ∈ X, a < b → π a < π b)
    (h2 : ∀ a ∈ X, ∀ b < π a, ∃ c ∈ X, π c = b) (h0 : 0 ∈ X) (h01 : 1 ∈ X)
    (ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X) (hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X)
    (hp : ∀ a ∈ X, ω ^ a ∈ X) (hl : ∀ a ∈ X, log ω a ∈ X)
    (a) (haX : a ∈ X) (b) (hbX : b ∈ X) :
    naturalProduct a b ∈ X ∧ naturalProduct (π a) (π b) = π (naturalProduct a b) := by
  have hS (a) (haX : a ∈ X) (b) (hbX : b ∈ X) :
      naturalSum a b ∈ X ∧ naturalSum (π a) (π b) = π (naturalSum a b) := by
    obtain ⟨h3, h4⟩ := pi_CNF h1 h2 h0 h01 ha hs hp hl a haX
    obtain ⟨h5, h6⟩ := pi_CNF h1 h2 h0 h01 ha hs hp hl b hbX
    obtain ⟨h7, h8⟩ := pi_terms h1 h2 h0 h01 ha hs hp hl (CNF ω a ++ CNF ω b) fun t ht =>
      (List.mem_append.1 ht).elim (h4 t) (h6 t)
    exact ⟨h7, by rw [naturalSum, h3, h5, ← List.map_append, h8, naturalSum]⟩
  obtain ⟨h3, h4⟩ := pi_CNF h1 h2 h0 h01 ha hs hp hl a haX
  obtain ⟨h5, h6⟩ := pi_CNF h1 h2 h0 h01 ha hs hp hl b hbX
  obtain ⟨h7, h8⟩ := pi_terms h1 h2 h0 h01 ha hs hp hl
    ((CNF ω a).flatMap fun s => (CNF ω b).map fun t => (naturalSum s.1 t.1, s.2 * t.2)) (by
      intro t ht
      obtain ⟨s, hs', ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
      obtain ⟨h7, n, h8⟩ := h4 s hs'
      obtain ⟨h9, m, h10⟩ := h6 r hr
      exact ⟨(hS _ h7 _ h9).1, n * m, by simp only [h8, h10, natCast_mul]⟩)
  refine ⟨h7, ?_⟩
  rw [naturalProduct, naturalProduct, ← h8, h3, h5, List.flatMap_map, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun s hs' => ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨h7, n, h8⟩ := h4 s hs'
  obtain ⟨h9, m, h10⟩ := h6 r hr
  have h11 (k : ℕ) := (pi_nat h1 h2 h0 h01 ha hs k).2
  simp only [Function.comp, Prod.map_apply']
  rw [(hS _ h7 _ h9).2, h8, h10, h11, h11, ← natCast_mul, ← natCast_mul, h11]

end ordinals

/-- The bound in universe `0` implies the bound in every universe. -/
theorem transfer (h : ∀ x y : Surreal.{0}, (mul x y).len ≤ naturalProduct x.len y.len)
    (x₀ y₀ : Surreal.{u}) : (mul x₀ y₀).len ≤ naturalProduct x₀.len y₀.len := by
  obtain ⟨Z, hSZ, hZc, hZ⟩ := exists_closed (α := Surreal.{u}) (n := 15) ![
      fun x y _ a => a 0 = add x y,
      fun x y _ a => a 0 = mul x y,
      fun x _ _ a => a 0 = negate x,
      fun x y _ a => (∀ j < (a 0).len, digit x j = digit y j) ∧
        digit x (a 0).len < digit y (a 0).len,
      fun x y _ a => IsPrefix (a 0) x ∧ (a 0).len = y.len,
      fun x y p a =>
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ¬ Less (add (a 0) (a 1)) p,
      fun x y p a =>
        ((IsPrefix (a 0) x ∧ Less x (a 0)) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ¬ Less p (add (a 0) (a 1)),
      fun x y _ a =>
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ a 1 = y ∨ a 0 = x ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ((IsPrefix (a 2) x ∧ Less x (a 2)) ∧ a 3 = y ∨ a 2 = x ∧ IsPrefix (a 3) y ∧ Less y (a 3)) ∧
        ¬ Less (add (a 0) (a 1)) (add (a 2) (a 3)),
      fun x y p a =>
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less (a 1) y ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ¬ Less (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1)))) p,
      fun x y p a =>
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less y (a 1) ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less (a 1) y) ∧
        ¬ Less p (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1)))),
      fun x y _ a =>
        ((IsPrefix (a 0) x ∧ Less (a 0) x) ∧ IsPrefix (a 1) y ∧ Less (a 1) y ∨
          (IsPrefix (a 0) x ∧ Less x (a 0)) ∧ IsPrefix (a 1) y ∧ Less y (a 1)) ∧
        ((IsPrefix (a 2) x ∧ Less (a 2) x) ∧ IsPrefix (a 3) y ∧ Less y (a 3) ∨
          (IsPrefix (a 2) x ∧ Less x (a 2)) ∧ IsPrefix (a 3) y ∧ Less (a 3) y) ∧
        ¬ Less (add (add (mul (a 0) y) (mul x (a 1))) (negate (mul (a 0) (a 1))))
          (add (add (mul (a 2) y) (mul x (a 3))) (negate (mul (a 2) (a 3)))),
      fun x y _ a => (a 0).len = x.len + y.len,
      fun x y _ a => (a 0).len = x.len - y.len,
      fun x _ _ a => (a 0).len = ω ^ x.len,
      fun x _ _ a => (a 0).len = log ω x.len]
    (S := {x₀, y₀, ⟨0, fun _ => true⟩, ⟨1, fun _ => true⟩}) (by simp)
  have hx₀ : x₀ ∈ Z := hSZ (by simp)
  have hy₀ : y₀ ∈ Z := hSZ (by simp)
  have hZa : ∀ x ∈ Z, ∀ y ∈ Z, add x y ∈ Z := fun x hx y hy => by
    obtain ⟨a, ha, h⟩ := hZ 0 x hx y hy x hx ⟨fun _ => add x y, rfl⟩
    exact (show a 0 = add x y from h) ▸ ha 0
  have hZm : ∀ x ∈ Z, ∀ y ∈ Z, mul x y ∈ Z := fun x hx y hy => by
    obtain ⟨a, ha, h⟩ := hZ 1 x hx y hy x hx ⟨fun _ => mul x y, rfl⟩
    exact (show a 0 = mul x y from h) ▸ ha 0
  have hZn : ∀ x ∈ Z, negate x ∈ Z := fun x hx => by
    obtain ⟨a, ha, h⟩ := hZ 2 x hx x hx x hx ⟨fun _ => negate x, rfl⟩
    exact (show a 0 = negate x from h) ▸ ha 0
  let X : Set Ordinal.{u} := (fun z : Surreal.{u} => z.len) '' Z
  have h3 : ∀ z ∈ Z, z.len ∈ X := fun z hz => ⟨z, hz, rfl⟩
  have h0 : (0 : Ordinal.{u}) ∈ X := ⟨⟨0, fun _ => true⟩, hSZ (by simp), rfl⟩
  have h01 : (1 : Ordinal.{u}) ∈ X := ⟨⟨1, fun _ => true⟩, hSZ (by simp), rfl⟩
  have ha : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, h⟩ := hZ 11 x hx y hy x hx ⟨fun _ => ⟨x.len + y.len, fun _ => true⟩, rfl⟩
    exact ⟨a 0, ha 0, h⟩
  have hs : ∀ a ∈ X, ∀ b ∈ X, a - b ∈ X := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, h⟩ := hZ 12 x hx y hy x hx ⟨fun _ => ⟨x.len - y.len, fun _ => true⟩, rfl⟩
    exact ⟨a 0, ha 0, h⟩
  have hp : ∀ a ∈ X, ω ^ a ∈ X := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, h⟩ := hZ 13 x hx x hx x hx ⟨fun _ => ⟨ω ^ x.len, fun _ => true⟩, rfl⟩
    exact ⟨a 0, ha 0, h⟩
  have hl : ∀ a ∈ X, log ω a ∈ X := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, h⟩ := hZ 14 x hx x hx x hx ⟨fun _ => ⟨log ω x.len, fun _ => true⟩, rfl⟩
    exact ⟨a 0, ha 0, h⟩
  obtain ⟨π, h1, h2⟩ := exists_collapse (hZc.image fun z : Surreal.{u} => z.len)
  obtain ⟨Φ, hΦ⟩ := exists_map h1
  have hd : ∀ z ∈ Z, ∀ i ∈ X, digit (Φ z) (π i) = digit z i := fun z hz => (hΦ z (h3 z hz)).2
  have hlen : ∀ z ∈ Z, (Φ z).len = π z.len := fun z hz => (hΦ z (h3 z hz)).1
  have hless := less_map h1 h2 hd fun x hx y hy hxy => by
    obtain ⟨i, hi, hi'⟩ := hxy
    obtain ⟨a, ha, h⟩ := hZ 3 x hx y hy x hx ⟨fun _ => ⟨i, fun _ => true⟩, hi, hi'⟩
    exact ⟨(a 0).len, h3 _ (ha 0), h⟩
  have hpre := prefix_map h1 h2 h3 hlen hd fun x hx i hi hix => by
    obtain ⟨y, hy, rfl⟩ := hi
    obtain ⟨p, hp⟩ := exists_prefix hix
    obtain ⟨a, ha, h⟩ := hZ 4 x hx y hy x hx ⟨fun _ => p, hp⟩
    exact ⟨a 0, ha 0, h⟩
  have hz : ∀ c ∈ Z, c.len = 0 → (Φ c).len = 0 := fun c hc h => by
    rw [hlen c hc, h, pi_zero h1 h2 h0]
  have hadd := add_map hz hless hpre hZa (fun x hx y hy p hp => hZ 5 x hx y hy p hp)
    (fun x hx y hy p hp => hZ 6 x hx y hy p hp) (fun x hx y hy => hZ 7 x hx y hy x hx)
  have hmul := mul_map hz hless hpre hZa hZn hZm hadd (negate_map h2 h3 hlen hd hZn)
    (fun x hx y hy p hp => hZ 8 x hx y hy p hp)
    (fun x hx y hy p hp => hZ 9 x hx y hy p hp) (fun x hx y hy => hZ 10 x hx y hy x hx)
    x₀ hx₀ y₀ hy₀
  obtain ⟨h4, h5⟩ := pi_product h1 h2 h0 h01 ha hs hp hl _ (h3 _ hx₀) _ (h3 _ hy₀)
  by_contra hn
  have h6 := h1 _ h4 _ (h3 _ (hZm _ hx₀ _ hy₀)) (not_le.1 hn)
  have h7 := h (Φ x₀) (Φ y₀)
  rw [hmul, hlen _ (hZm _ hx₀ _ hy₀), hlen _ hx₀, hlen _ hy₀, h5] at h7
  exact h7.not_gt h6

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_length_of_surreal_product.main := by
  intro h1 h2 h3
  unfold H1 at h1
  extract_lets S p cut L at h1
  exact transfer (combine (S := S) (L := L) (fun _ _ h o => sum_mono h o) h1 h2 h3)

end OMA.R_opg_length_of_surreal_product_R1
