import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R1_H2_R1

/-!
The common sieve lemmas below are reused from our own proof of
Erdos141.erdos_141.variants.infinite_general_case.R1.H2.R1.H3
(ThatServerGuy/open-math-agents, e225b3ab400ad0cb58fadb4b95a16e04f4c64f1a).
A finite, orthogonal-weight sieve for an arbitrary finite set of shifts.
The local test at prime p is -1 on the excluded residues and r / (p - r) elsewhere.
Its average is zero and its squared average is r / (p - r). Products over different
squarefree moduli are orthogonal by CRT. We truncate at moderate moduli to control
the incomplete-period error.
-/

namespace Pattern141

open Finset
noncomputable section

def den (s : Finset ℕ) := ∏ p ∈ s, p

lemma den_pos {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) : 0 < den s :=
  prod_pos (fun p h => (hp p h).pos)

lemma period_sum (p q : ℕ) (pc : Nat.Coprime p q) (hp : 0 < p) (hq : 0 < q)
    (f g : ℕ → ℝ) :
    (∑ x ∈ range (p*q), f (x%p) * g (x%q)) =
      (∑ x ∈ range p, f x) * ∑ x ∈ range q, g x := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply sum_bij (fun a _ => (a%p,a%q))
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
  · intro a ha b hb he
    have eq : a ≡ b [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul pc).mp (Prod.mk.inj he)
    exact eq.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    let x := Nat.chineseRemainder pc u v
    refine ⟨x,mem_range.mpr (Nat.chineseRemainder_lt_mul pc u v hp.ne' hq.ne'), ?_⟩
    exact Prod.ext (Eq.trans x.property.1 (Nat.mod_eq_of_lt (mem_range.mp hu)))
      (Eq.trans x.property.2 (Nat.mod_eq_of_lt (mem_range.mp hv)))
  · exact fun _ _ => rfl

def fn (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) := ∏ p ∈ s, F p (x % p)

lemma fn_mod (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) :
    fn F s (x % den s) = fn F s x := by
  exact prod_congr rfl fun p h =>
    congrArg (F p) (Nat.mod_mod_of_dvd x (dvd_prod_of_mem (fun a : ℕ => a) h))

lemma fn_add (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) :
    fn F s (den s + x) = fn F s x := by
  rw [← fn_mod, Nat.add_mod_left, fn_mod]

lemma fn_sum (F : ℕ → ℕ → ℝ) {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    ∑ x ∈ range (den s), fn F s x = ∏ p ∈ s, ∑ a ∈ range p, F p a := by
  induction s using Finset.induction_on with
  | empty => simp [den,fn]
  | @insert p s hn ih =>
    have h : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have pp := hp p (mem_insert_self p s)
    have co : Nat.Coprime p (den s) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes pp (h q hq)).mpr (fun e => hn (e ▸ hq))
    have de : den (insert p s) = p * den s := prod_insert hn
    rw [de, prod_insert hn, ← ih h, ← period_sum p (den s) co pp.pos (den_pos h)]
    apply sum_congr rfl
    intro x _
    rw [fn_mod]
    exact prod_insert hn

lemma trunc_bound (F : ℕ → ℕ → ℝ) {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p)
    (hb : ∀ p ∈ s, ∀ x, |F p x| ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∏ p ∈ s, ∑ a ∈ range p, F p a = (den s : ℝ) * c) (X : ℕ) :
    ∑ x ∈ range X, fn F s x ≤ X * c + den s := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hX : X < den s
    · calc
        _ ≤ ∑ _x ∈ range X, (1:ℝ) := by
          apply sum_le_sum
          intro x _
          refine (le_abs_self _).trans ?_
          rw [fn, Finset.abs_prod]
          exact prod_le_one (fun _ _ => abs_nonneg _) (fun p h => hb p h _)
        _ ≤ _ := by
          simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
          have hx : (X : ℝ) < den s := by exact_mod_cast hX
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X) hc]
    · let Y := X - den s
      have ey : X = den s + Y := (Nat.add_sub_of_le (le_of_not_gt hX)).symm
      have hy : Y < X := by have := den_pos hp; omega
      conv_lhs => rw [ey, sum_range_add]
      simp_rw [fn_add,fn_sum F hp,hs]
      have hh : (X:ℝ) = den s + (Y:ℝ) := by exact_mod_cast ey
      rw [hh]
      linarith [ih Y hy]

def pair (F : ℕ → ℕ → ℝ) (s t : Finset ℕ) (p x : ℕ) :=
  (if p ∈ s then F p x else 1) * (if p ∈ t then F p x else 1)

lemma fn_pair (F : ℕ → ℕ → ℝ) (s t : Finset ℕ) (x : ℕ) :
    fn (pair F s t) (s ∪ t) x = fn F s x * fn F t x := by
  have same (u v : Finset ℕ) (h : u ⊆ v) :
      (∏ p ∈ v, if p ∈ u then F p (x % p) else 1) = fn F u x := by
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
    rfl
  simp only [fn, pair,prod_mul_distrib]
  rw [same s _ subset_union_left, same t _ subset_union_right]
  rfl

lemma pair_sum {P s t : Finset ℕ} (hs : s ⊆ P) (ht : t ⊆ P)
    (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ P, (∑ a ∈ range p, F p a) = 0)
    (hf2 : ∀ p ∈ P, (∑ a ∈ range p, F p a * F p a) = p * w p) :
    (∏ p ∈ s ∪ t, ∑ a ∈ range p, pair F s t p a) =
      (den (s ∪ t) : ℝ) * (if s = t then ∏ p ∈ s, w p else 0) := by
  by_cases h : s = t
  · subst t
    simp only [union_idempotent, ↓reduceIte, den, Nat.cast_prod, ←prod_mul_distrib]
    exact prod_congr rfl fun p hp => by simpa [pair,hp] using hf2 p (hs hp)
  · rw [if_neg h, mul_zero]
    have ex : ∃ p, (p ∈ s ∧ p ∉ t) ∨ (p ∈ t ∧ p ∉ s) := by
      by_contra! hn
      exact h (Subset.antisymm (fun p hp => (hn p).1 hp) (fun p hp => (hn p).2 hp))
    obtain ⟨p,hp⟩ := ex
    apply prod_eq_zero (i := p)
    · rcases hp with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
    · rcases hp with ⟨a,b⟩|⟨a,b⟩
      · simpa [pair,a,b] using hf p (hs a)
      · simpa [pair,a,b] using hf p (ht a)

def family (P : Finset ℕ) (M : ℕ) := P.powerset.filter fun s => den s ≤ M

lemma family_sub {P s : Finset ℕ} {M : ℕ} (hs : s ∈ family P M) : s ⊆ P :=
  mem_powerset.mp (mem_filter.mp hs).1

lemma family_card {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (M : ℕ) :
    (family P M).card ≤ M := by
  have eq (s) (h : s ∈ family P M) : (den s).primeFactors = s :=
    Nat.primeFactors_prod fun p hh => hp p (family_sub h hh)
  apply le_trans (b := (Icc 1 M).card) _ (by simp)
  apply card_le_card_of_injOn den
  · exact fun s h => mem_Icc.mpr ⟨den_pos fun p hh => hp p (family_sub h hh), (mem_filter.mp h).2⟩
  · intro s hs t ht h
    rw [← eq s hs, ← eq t ht,h]

def mass (P : Finset ℕ) (M : ℕ) (w : ℕ → ℝ) := ∑ s ∈ family P M, ∏ p ∈ s, w p

lemma pair_bound {P s t : Finset ℕ} {M : ℕ} (hs : s ∈ family P M) (ht : t ∈ family P M)
    (hp : ∀ p ∈ P, Nat.Prime p) (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hb : ∀ p ∈ P, ∀ x, |F p x| ≤ 1)
    (hf : ∀ p ∈ P, (∑ a ∈ range p, F p a) = 0)
    (hf2 : ∀ p ∈ P, (∑ a ∈ range p, F p a * F p a) = p * w p) (X : ℕ) :
    ∑ x ∈ range X, fn F s x * fn F t x ≤
      X * (if s = t then ∏ p ∈ s, w p else 0) + (M:ℝ)^2 := by
  have sP := family_sub hs
  have tP := family_sub ht
  have uP := union_subset sP tP
  have pos : ∀ p ∈ s ∪ t, Nat.Prime p := fun p h => hp p (uP h)
  have lim : den (s ∪ t) ≤ M^2 := by
    have hi : 1 ≤ den (s ∩ t) := den_pos fun p h => hp p (sP (mem_inter.mp h).1)
    have he : den (s ∪ t) * den (s ∩ t) = den s * den t := prod_union_inter
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ hi).trans (he.le.trans
      (Nat.mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp ht).2))
  have bc : ∀ p ∈ s ∪ t, ∀ x, |pair F s t p x| ≤ 1 := by
    intro p h x
    rw [pair,abs_mul]
    have bound (u : Finset ℕ) : |if p ∈ u then F p x else 1| ≤ 1 := by
      split
      · exact hb p (uP h) x
      · simp
    simpa using mul_le_mul (bound s) (bound t) (abs_nonneg _) zero_le_one
  have hc : 0 ≤ if s = t then ∏ p ∈ s, w p else 0 := by
    split
    · exact prod_nonneg fun p h => hw p (sP h)
    · exact le_rfl
  simp_rw [← fn_pair]
  exact (trunc_bound _ pos bc hc (pair_sum sP tP F w hf hf2) X).trans
    (add_le_add_right (by exact_mod_cast lim) _)

lemma energy {P : Finset ℕ} (M : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hb : ∀ p ∈ P, ∀ x, |F p x| ≤ 1)
    (hf : ∀ p ∈ P, (∑ a ∈ range p, F p a) = 0)
    (hf2 : ∀ p ∈ P, (∑ a ∈ range p, F p a * F p a) = p * w p) (X : ℕ) :
    ∑ x ∈ range X, (∑ s ∈ family P M, fn F s x)^2 ≤
      X * mass P M w + (M:ℝ)^4 := by
  let S := family P M
  calc
    _ = ∑ s ∈ S, ∑ t ∈ S, ∑ x ∈ range X, fn F s x * fn F t x := by
      simp_rw [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, (X * (if s = t then ∏ p ∈ s, w p else 0) + (M:ℝ)^2) :=
      sum_le_sum fun s hs => sum_le_sum fun t ht => pair_bound hs ht hp F w hw hb hf hf2 X
    _ = X * mass P M w + (S.card:ℝ)^2 * (M:ℝ)^2 := by
      have row (s) (h : s ∈ S) :
          (∑ t ∈ S, (X * (if s = t then ∏ p ∈ s, w p else 0) + (M:ℝ)^2)) =
            X * (∏ p ∈ s, w p) + S.card * (M:ℝ)^2 := by
        rw [sum_add_distrib, ← mul_sum]
        simp [h]
      rw [sum_congr rfl row, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      unfold mass
      dsimp [S]
      ring
    _ ≤ _ := by
      have hc : (S.card : ℝ) ≤ M := by exact_mod_cast family_card hp M
      gcongr
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
        (sq_nonneg (M:ℝ))).trans_eq (by ring)

end
end Pattern141

/- Local exclusions and the sieve inequality with a finite cutoff. -/

namespace Pattern141
open Finset
noncomputable section

def weight (r p : ℕ) : ℝ := r / ((p:ℝ) - r)

lemma wt {r p : ℕ} (h : 2 * r < p) : 0 ≤ weight r p ∧ weight r p ≤ 1 := by
  have hr : 2 * (r:ℝ) < p := by exact_mod_cast h
  have hd : (0:ℝ) < p - (r:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).mpr (by linarith)⟩

def exceptions (A : Finset ℕ) (p : ℕ) := A.image fun u => p - 1 - u

def test (A : Finset ℕ) (r p x : ℕ) : ℝ :=
  if x ∈ exceptions A p then -1 else weight r p

lemma test_bound {r p : ℕ} (h : 2 * r < p) (A : Finset ℕ) (x : ℕ) :
    |test A r p x| ≤ 1 := by
  unfold test
  split
  · simp
  · rw [abs_of_nonneg (wt h).1]
    exact (wt h).2

lemma moments {r p : ℕ} (h : 2 * r < p) {A : Finset ℕ} (hr : A.card = r)
    (hA : ∀ u ∈ A, u < p) :
    (∑ a ∈ range p, test A r p a) = 0 ∧
    (∑ a ∈ range p, test A r p a * test A r p a) = p * weight r p := by
  have c : (exceptions A p).card = r := by
    unfold exceptions
    rw [card_image_of_injOn]
    · exact hr
    · intro u hu v hv huv
      have := hA u hu
      have := hA v hv
      dsimp at huv
      omega
  have sub : exceptions A p ⊆ range p := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by omega)
  have card : ((range p \ exceptions A p).card : ℝ) = p - (r:ℝ) := by
    rw [card_sdiff_of_subset sub,card_range,c,Nat.cast_sub (by omega)]
  have hpr : (r:ℝ) < p := by exact_mod_cast (show r < p by omega)
  have h0 := (sub_pos.mpr hpr).ne'
  have sum (f : ℝ → ℝ) :
      (∑ a ∈ range p, f (test A r p a)) =
        r * f (-1) + (p - (r:ℝ)) * f (weight r p) := by
    rw [← sum_sdiff sub, add_comm]
    congr 1
    · simpa only [sum_const,nsmul_eq_mul,c] using
        (sum_congr (s₁ := exceptions A p) (s₂ := exceptions A p) (f := fun a => f (test A r p a))
          (g := fun _ => f (-1)) rfl fun a ha => by rw [test, if_pos ha])
    · simpa only [sum_const,nsmul_eq_mul,card] using
        (sum_congr (s₁ := range p \ exceptions A p) (s₂ := range p \ exceptions A p)
          (f := fun a => f (test A r p a)) (g := fun _ => f (weight r p)) rfl
          fun a ha => by rw [test, if_neg (mem_sdiff.mp ha).2])
  constructor
  · rw [sum (fun x => x),weight]
    field_simp
    ring
  · rw [sum (fun x => x*x),weight]
    field_simp
    ring

lemma test_good {A : Finset ℕ} {p x : ℕ} (hp : Nat.Prime p)
    (hA : ∀ u ∈ A, u < p) (hx : p ≤ x)
    (hxA : ∀ u ∈ A, Nat.Prime (x+1+u)) (r : ℕ) :
    test A r p (x % p) = weight r p := by
  unfold test
  apply if_neg
  intro h
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  have hlt := hA u hu
  have he' : p - 1 - u = x % p := he
  have dv : p ∣ x+1+u := by
    refine ⟨x / p + 1,?_⟩
    rw [mul_add,mul_one]
    have := Nat.mod_add_div x p
    omega
  exact (Nat.dvd_prime (hxA u hu)).mp dv |>.elim hp.ne_one (by omega)

lemma mass_bounds {P : Finset ℕ} {r M : ℕ} (hM : 1 ≤ M)
    (hp : ∀ p ∈ P, Nat.Prime p) (hpr : ∀ p ∈ P, 2*r < p) :
    1 ≤ mass P M (weight r) ∧ mass P M (weight r) ≤ M := by
  constructor
  · have he : ∅ ∈ family P M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [den]⟩
    simpa only [prod_empty,mass] using
      (single_le_sum (f := fun s => ∏ p ∈ s, weight r p)
        (fun s h => prod_nonneg fun p hh => (wt (hpr p (family_sub h hh))).1) he)
  · calc
      _ ≤ ∑ _s ∈ family P M, (1:ℝ) :=
        sum_le_sum fun s h => prod_le_one
          (fun p hh => (wt (hpr p (family_sub h hh))).1)
          (fun p hh => (wt (hpr p (family_sub h hh))).2)
      _ ≤ _ := by simpa using (show ((family P M).card:ℝ) ≤ M by exact_mod_cast family_card hp M)

lemma sieve_bound {X Y M r : ℕ} {P A T : Finset ℕ} (hY : Y ≤ M)
    (hM : 1 ≤ M) (hX : M^4 ≤ X)
    (hp : ∀ p ∈ P, Nat.Prime p) (hpr : ∀ p ∈ P, 2*r < p)
    (hpY : ∀ p ∈ P, p ≤ Y) (hr : A.card = r) (hA : ∀ p ∈ P, ∀ u ∈ A, u < p)
    (hT : T ⊆ Icc 1 X) (hTA : ∀ t ∈ T, ∀ u ∈ A, Nat.Prime (t + u)) :
    T.card * mass P M (weight r) ≤ 3 * (X:ℝ) := by
  let W := mass P M (weight r)
  let Z := fun x => ∑ s ∈ family P M, fn (test A r) s x
  let U := (T.filter (Y < ·)).image (fun t => t-1)
  have su : U ⊆ range X := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (hT (mem_filter.mp ht).1)
    exact mem_range.mpr (by omega)
  have good : ∀ x ∈ U, Z x = W := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    have t1 := (mem_Icc.mp (hT ht1)).1
    apply sum_congr rfl
    intro s hs
    apply prod_congr rfl
    intro p hps
    have hP := family_sub hs hps
    exact test_good (hp p hP) (hA p hP) (by have := hpY p hP; omega)
      (by rw [Nat.sub_add_cancel t1]; exact hTA t ht1) r
  have c : T.card ≤ U.card + Y := by
    have card : U.card = (T.filter (Y < ·)).card := by
      apply card_image_of_injOn
      intro u hu v hv e
      have := (mem_filter.mp hu).2
      have := (mem_filter.mp hv).2
      dsimp at e
      omega
    rw [card]
    have low : T.filter (fun t => ¬ Y < t) ⊆ Icc 1 Y := by
      intro t ht
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hT (mem_filter.mp ht).1)).1,
        le_of_not_gt (mem_filter.mp ht).2⟩
    have cb := card_le_card low
    have eq := card_filter_add_card_filter_not (s := T) (Y < ·)
    simp at cb eq
    omega
  obtain ⟨h1,h2⟩ := mass_bounds hM hp hpr
  have hW : 1 ≤ W := h1
  have hW' : W ≤ M := h2
  have X4 : (M:ℝ)^4 ≤ X := by exact_mod_cast hX
  have e : (∑ x ∈ range X, (Z x)^2) ≤ X * W + (M:ℝ)^4 :=
    energy M hp (test A r) (weight r) (fun p h => (wt (hpr p h)).1)
      (fun p h => test_bound (hpr p h) A)
      (fun p h => (moments (hpr p h) hr (hA p h)).1)
      (fun p h => (moments (hpr p h) hr (hA p h)).2) X
  have e' : U.card * W^2 ≤ X * W + (M:ℝ)^4 := by
    rw [← nsmul_eq_mul,← sum_const]
    rw [← sum_congr (s₁ := U) (s₂ := U) (f := fun x => (Z x)^2)
      (g := fun _ => W^2) rfl fun x h => by rw [good x h]]
    exact (sum_le_sum_of_subset_of_nonneg su (fun _ _ _ => sq_nonneg _)).trans e
  have Y' : (Y:ℝ) ≤ M := by exact_mod_cast hY
  have hbig : (M:ℝ)^4 ≤ X * W :=
    X4.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hW)
  apply le_of_mul_le_mul_right _ (show 0 < W by linarith)
  change T.card * W * W ≤ _
  rw [mul_assoc]
  have hc : (T.card:ℝ) ≤ U.card + (Y:ℝ) := by exact_mod_cast c
  calc
    _ ≤ (U.card + (Y:ℝ)) * W^2 := by rw [sq]; gcongr
    _ = U.card * W^2 + Y * W^2 := by ring
    _ ≤ X * W + (M:ℝ)^4 + (M:ℝ)^4 := by
      apply add_le_add e'
      calc
        _ ≤ (M:ℝ) * M^2 := by
          have : 0 ≤ W := by linarith
          gcongr
        _ ≤ (M:ℝ)^4 := by
          have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
          nlinarith [mul_nonneg (sub_nonneg.mpr hm) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) M) 3)]
    _ ≤ _ := by linarith

end
end Pattern141

/- A product lower bound and the weighted size of the prime factors. -/

namespace Pattern141
open Finset Real
noncomputable section

def geom (p : ℕ) : ℝ := (1 - (p:ℝ)⁻¹)⁻¹

lemma geom_one {p : ℕ} (hp : Nat.Prime p) : 1 ≤ geom p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (0:ℝ) < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  rw [geom,← one_div]
  exact (le_div_iff₀ h1).mpr (by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)])

lemma geom_prod (Y : ℕ) : log (Y:ℝ) ≤ ∏ p ∈ Nat.primesLE Y, geom p := by
  classical
  let f : ℕ →* ℝ := ⟨⟨fun n => (n:ℝ)⁻¹,by simp⟩, fun m n => by simp [mul_comm]⟩
  have hf : ∀ {p : ℕ}, Nat.Prime p → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (Y+1)).2
  have hmem : ∀ x ∈ Icc 1 Y, x ∈ Nat.smoothNumbers (Y+1) := by
    intro x hx
    exact Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hx).1 (Nat.lt_succ_of_le (mem_Icc.mp hx).2)
  let S := (Icc 1 Y).subtype (fun x => x ∈ Nat.smoothNumbers (Y+1))
  have hfin := hsum.summable.sum_le_tsum S
    (fun i _ => show 0 ≤ ((i.val:ℝ)⁻¹) by positivity)
  change (∑ x ∈ S, f x) ≤ ∑' x : Nat.smoothNumbers (Y+1), f x at hfin
  rw [hsum.tsum_eq] at hfin
  have he : ∑ x ∈ S, f x = ∑ x ∈ Icc 1 Y, f x := sum_subtype_of_mem f hmem
  rw [he] at hfin
  apply le_trans _ hfin
  rw [← show ((harmonic Y) : ℝ) = ∑ x ∈ Icc 1 Y, f x from by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    rfl]
  obtain rfl|h := Nat.eq_zero_or_pos Y
  · simp [harmonic]
  exact (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _))).trans
    (log_add_one_le_harmonic Y)

lemma geom_weight {r p : ℕ} (h : r < p) :
    (geom p)^r ≤ 1 + weight r p := by
  have hpr : (r:ℝ) < p := by exact_mod_cast h
  have hp : 0 < (p:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h2 : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hd := sub_pos.mpr hpr
  have he : (1:ℝ) + (r:ℝ) * (-(p:ℝ)⁻¹) = ((p:ℝ)-r) / p := by field_simp; ring
  have hb := one_add_mul_le_pow (a := -(p:ℝ)⁻¹) (by linarith) r
  rw [he, ← sub_eq_add_neg] at hb
  have hin := (inv_le_inv₀ ((div_pos hd hp).trans_le hb) (div_pos hd hp)).mpr hb
  rw [geom, inv_pow]
  apply hin.trans_eq
  unfold weight
  field_simp
  ring

def mods (Y L : ℕ) := (Nat.primesLE Y).filter (L < ·)

lemma mod_prime {Y L p : ℕ} (h : p ∈ mods Y L) : Nat.Prime p :=
  (Nat.mem_primesLE.mp (mem_filter.mp h).1).2

lemma mod_lo {Y L p : ℕ} (h : p ∈ mods Y L) : L < p :=
  (mem_filter.mp h).2

lemma mod_hi {Y L p : ℕ} (h : p ∈ mods Y L) : p ≤ Y :=
  (Nat.mem_primesLE.mp (mem_filter.mp h).1).1

def factor (L r : ℕ) : ℝ := ∏ p ∈ Nat.primesLE L, geom p ^ r

lemma factor_nonneg (L r : ℕ) : 0 ≤ factor L r :=
  prod_nonneg fun _p h => pow_nonneg (zero_le_one.trans
    (geom_one (Nat.mem_primesLE.mp h).2)) _

lemma product_lower {Y L r : ℕ} (hL : r ≤ L) (hY : 1 ≤ Y) :
    (log Y)^r ≤ factor L r * ∏ p ∈ mods Y L, (1 + weight r p) := by
  have hY' : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hh := pow_le_pow_left₀ (log_nonneg hY') (geom_prod Y) r
  rw [← prod_pow,← prod_filter_mul_prod_filter_not _ (L < ·),mul_comm] at hh
  refine hh.trans (mul_le_mul ?_ ?_ ?_ (factor_nonneg _ _))
  · refine prod_le_prod_of_subset_of_one_le ?_ ?_ ?_
    · intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨le_of_not_gt h', (Nat.mem_primesLE.mp h).2⟩
    · exact fun p h => pow_nonneg (zero_le_one.trans
        (geom_one (Nat.mem_primesLE.mp (mem_filter.mp h).1).2)) _
    · exact fun p h _ => one_le_pow₀ (geom_one (Nat.mem_primesLE.mp h).2)
  · exact prod_le_prod (fun p h => pow_nonneg (zero_le_one.trans (geom_one (mod_prime h))) _)
      (fun p h => geom_weight (hL.trans_lt (mod_lo h)))
  · exact prod_nonneg fun p h => pow_nonneg (zero_le_one.trans (geom_one (mod_prime h))) _

lemma log_cost (m : ℕ) :
    (∑ p ∈ Nat.primesLE (2^m), log p / p) ≤ m * (4 * log 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let Y := (2:ℕ)^m
    have hY : 0 < Y := by unfold Y; positivity
    have hY' : (0:ℝ) < Y := by exact_mod_cast hY
    have h1 : Y ≤ Y*2 := by omega
    let P := Nat.primesLE Y
    let Q := Nat.primesLE (Y*2)
    have sub : P ⊆ Q := Nat.primesLE_mono h1
    have hlog (p : ℕ) (h : p ∈ Q) : 0 ≤ log p :=
      log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le)
    have h4 : log 4 = 2 * log 2 := by
      convert log_pow 2 2 using 1 <;> norm_num
    have bound : (∑ p ∈ Q, log p / Y) ≤ 4 * log 2 := by
      rw [← sum_div,← Chebyshev.theta_eq_sum_primesLE_log,div_le_iff₀ hY']
      apply (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
      rw [Nat.cast_mul,h4]
      norm_num
      linarith
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    change (∑ p ∈ Q, log p / p) ≤ _
    rw [← sum_sdiff sub, add_comm]
    refine add_le_add ih (le_trans ?_ bound)
    calc
      _ ≤ ∑ p ∈ Q \ P, log p / Y := by
        apply sum_le_sum
        intro p h
        obtain ⟨hQ,hP⟩ := mem_sdiff.mp h
        have hlt : Y < p := lt_of_not_ge fun h =>
          hP (Nat.mem_primesLE.mpr ⟨h, (Nat.mem_primesLE.mp hQ).2⟩)
        exact div_le_div_of_nonneg_left (hlog p hQ) hY' (by exact_mod_cast hlt.le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun p h _ => div_nonneg (hlog p h) hY'.le

end
end Pattern141

/- The expected log of a weighted squarefree modulus is small.
At least half the weight survives the cutoff. -/

namespace Pattern141
open Finset Real
noncomputable section

lemma mean_log (P : Finset ℕ) (r : ℕ) (hr : ∀ p ∈ P, r < p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, weight r p) * ∑ p ∈ s, log p) =
    (∏ p ∈ P, (1 + weight r p)) * ((r:ℝ) * ∑ p ∈ P, log p / p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hpr : (r:ℝ) < p := by exact_mod_cast hr p (mem_insert_self p S)
    have hp : 0 < (p:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hw : (1 + weight r p) * (r * (log p / p)) = weight r p * log p := by
      have h0 := (sub_pos.mpr hpr).ne'
      unfold weight
      field_simp
      ring
    have hd : ∀ s ∈ S.powerset, p ∉ s := fun _ h hp => hn (mem_powerset.mp h hp)
    have hins :
        (∑ s ∈ S.powerset, (∏ i ∈ insert p s, weight r i) * ∑ i ∈ insert p s, log i) =
          weight r p * log p * (∏ i ∈ S, (1 + weight r i)) +
          weight r p * (∑ s ∈ S.powerset, (∏ i ∈ s, weight r i) * ∑ i ∈ s, log i) := by
      rw [prod_one_add S, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro s h
      rw [prod_insert (hd s h), sum_insert (hd s h)]
      ring
    rw [sum_powerset_insert hn, hins, ih (fun p h => hr p (mem_insert_of_mem h)),
      prod_insert hn, sum_insert hn, ← hw]
    ring

lemma half_mass (r m L : ℕ) (hr : 0 < r) (hm : 0 < m) (hl : 2 * r ≤ L) :
    (∏ p ∈ mods (2^m) L, (1 + weight r p)) ≤
      2 * mass (mods (2^m) L) ((2^m)^(8*r)) (weight r) := by
  let P := mods (2^m) L
  let M := ((2:ℕ)^m)^(8*r)
  let B := (r:ℝ) * (m * (4 * log 2))
  let G := ∏ p ∈ P, (1 + weight r p)
  let W := mass P M (weight r)
  have hrp : ∀ p ∈ P, 2*r < p := fun p hp => hl.trans_lt (mod_lo hp)
  have hwt : ∀ p ∈ P, 0 ≤ weight r p := fun p hp => (wt (hrp p hp)).1
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => mod_prime h
  have hp' : ∀ p ∈ P, r < p := fun p h => by have := hrp p h; omega
  have hb : 0 < B := by
    have : 0 < log 2 := log_pos (by norm_num)
    unfold B
    positivity
  have hg : 0 ≤ G := prod_nonneg fun p h => add_nonneg zero_le_one (hwt p h)
  have hsmall : (r:ℝ) * (∑ p ∈ P, log p / p) ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ (log_cost m)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro p h _
    exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le))
      (Nat.cast_nonneg _)
  have hM : log M = 2 * B := by
    dsimp only [M,B]
    rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_mul]
    norm_num
    ring
  have cut :
      2*B*G ≤ 2*B*W + (∑ s ∈ P.powerset, (∏ p ∈ s, weight r p) * ∑ p ∈ s, log p) := by
    dsimp only [G,W,mass,family]
    rw [prod_one_add P, sum_filter, mul_sum, mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro s hs
    have hps := mem_powerset.mp hs
    have hw : 0 ≤ ∏ p ∈ s, weight r p := prod_nonneg fun p h => hwt p (hps h)
    by_cases h : den s ≤ M
    · rw [if_pos h]
      exact le_add_of_nonneg_right (mul_nonneg hw
        (sum_nonneg fun p hh => log_nonneg (by exact_mod_cast (hp p (hps hh)).one_le)))
    · rw [if_neg h, mul_zero, zero_add,mul_comm (2*B)]
      apply mul_le_mul_of_nonneg_left _ hw
      rw [← hM]
      have hM0 : 0 < (M:ℝ) := by unfold M; positivity
      have hd : (M:ℝ) ≤ den s := by exact_mod_cast (lt_of_not_ge h).le
      apply (log_le_log hM0 hd).trans_eq
      rw [den,Nat.cast_prod,log_prod]
      exact fun p hh => by exact_mod_cast (hp p (hps hh)).ne_zero
  rw [mean_log P r hp'] at cut
  have bound : G * ((r:ℝ) * ∑ p ∈ P, log p / p) ≤ G * B :=
    mul_le_mul_of_nonneg_left hsmall hg
  change G ≤ 2 * W
  apply le_of_mul_le_mul_left _ hb
  change 2 * B * G ≤ 2 * B * W + G * _ at cut
  linarith

lemma mass_lower (r m L : ℕ) (hr : 0 < r) (hm : 0 < m) (hl : 2 * r ≤ L) :
    (m * log 2)^r ≤ factor L r * (2 * mass (mods (2^m) L) ((2^m)^(8*r)) (weight r)) := by
  have hY : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  have h := product_lower (r := r) (L := L) (by omega) hY
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (half_mass r m L hr hm hl) (factor_nonneg L r))

end
end Pattern141

/- A uniform dyadic prime-pattern estimate. -/

namespace Pattern141
open Finset Real
noncomputable section

theorem prime_patterns (r L : ℕ) (hr : 0 < r) (hl : 2*r ≤ L) :
    ∃ C : ℕ, ∀ n : ℕ, 32*r ≤ n →
    ∀ A T : Finset ℕ, A.card = r → (∀ a ∈ A, a ≤ L) → T ⊆ Icc 1 (2^n) →
      (∀ t ∈ T, ∀ a ∈ A, Nat.Prime (t+a)) → T.card * n^r ≤ C * 2^n := by
  obtain ⟨C,hC⟩ := exists_nat_ge ((128*(r:ℝ))^r * factor L r * 6)
  refine ⟨C,?_⟩
  intro n hn A T hA hL hT hTA
  let m := n / (32*r)
  let Y := (2:ℕ)^m
  let M := Y^(8*r)
  let P := mods Y L
  let W := mass P M (weight r)
  have hR : 0 < 32*r := by positivity
  have hm : 0 < m := Nat.div_pos hn hR
  have hY : Y ≤ M := by
    exact Nat.le_self_pow (by omega) Y
  have hM : 1 ≤ M := (show 0 < Y by unfold Y; positivity).trans_le hY
  have hX : M^4 ≤ 2^n := by
    dsimp only [M,Y]
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      rw [show m * (8*r*4) = m * (32*r) by ring]
      exact Nat.div_mul_le_self _ _)
  have hP : ∀ p ∈ P, Nat.Prime p := fun _ h => mod_prime h
  have hpr : ∀ p ∈ P, 2 * r < p := fun _ h => hl.trans_lt (mod_lo h)
  have hu : ∀ p ∈ P, ∀ a ∈ A, a < p := fun _ h a ha => (hL a ha).trans_lt (mod_lo h)
  have hcount : T.card * W ≤ 3 * (↑((2:ℕ)^n):ℝ) :=
    sieve_bound hY hM hX hP hpr (fun _ h => mod_hi h) hA hu hT hTA
  have hg : (m * log 2)^r ≤ factor L r * (2 * W) := mass_lower r m L hr hm hl
  have hlog : 1 ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have hl' : (n:ℝ) ≤ (128*r) * (m * log 2) := by
    have h1 : n < 32*r*(m+1) := Nat.lt_mul_div_succ n hR
    have h2 : (n:ℝ) ≤ 64*r*m := by
      exact_mod_cast (show n ≤ 64*r*m by nlinarith)
    have h3 := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg (α:=ℝ) m))
    exact h2.trans (by linarith)
  have hnr := pow_le_pow_left₀ (Nat.cast_nonneg _) hl' r
  rw [mul_pow] at hnr
  have hf := factor_nonneg L r
  suffices T.card * (n:ℝ)^r ≤ C * (↑((2:ℕ)^n):ℝ) by exact_mod_cast this
  calc
    _ ≤ T.card * ((128*(r:ℝ))^r * (factor L r * (2 * W))) :=
      mul_le_mul_of_nonneg_left (hnr.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
        (Nat.cast_nonneg _)
    _ = (128*(r:ℝ))^r * factor L r * 2 * (T.card * W) := by ring
    _ ≤ (128*(r:ℝ))^r * factor L r * 2 * (3 * (↑((2:ℕ)^n):ℝ)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (128*(r:ℝ))^r * factor L r * 6 * (↑((2:ℕ)^n):ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)

end
end Pattern141

/- The bounded-shift lemma is from our own proof Erdos238.erdos_238.R1.H2.R2.H1
(ThatServerGuy/open-math-agents, d6bfd85164b5f0804eb707edfa6a589485db437a). -/

namespace FixedShifts
open Finset Filter Real Pattern141

def hits (N c : ℕ) := (range N).filter (fun p =>
      p.Prime ∧ ∃ q ∈ Ioc p (p + c), q.Prime)

lemma hits_bound (c : ℕ) : ∃ D : ℕ, ∀ n N : ℕ, 64 ≤ n → N < 2^n → 2^n ≤ 2*N →
    (hits N c).card * n^2 ≤ D * N := by
  obtain ⟨C,hC⟩ := prime_patterns 2 (4+c) (by decide) (by omega)
  refine ⟨c*C*2,?_⟩
  intro n N hn hN hN'
  let T := fun d : ℕ => (range N).filter fun p => p.Prime ∧ (p+d).Prime
  have sub : hits N c ⊆ (Icc 1 c).biUnion T := by
    intro p hp
    obtain ⟨hpN,hp',q,hq,hq'⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hq
    refine mem_biUnion.mpr ⟨q-p,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    refine mem_filter.mpr ⟨hpN,hp',?_⟩
    rwa [Nat.add_sub_of_le h1.le]
  have hb (d) (hd : d ∈ Icc 1 c) : (T d).card * n^2 ≤ C * 2^n := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    apply hC n hn {d,0}
    · simp [show d ≠ 0 by omega]
    · simp;omega
    · intro p hp
      obtain ⟨hp1,hp2,_⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hp2.one_le,(mem_range.mp hp1).le.trans hN.le⟩
    · intro p hp a ha
      obtain ⟨_,hp1,hp2⟩ := mem_filter.mp hp
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hp2
      · simpa
  calc
    _ ≤ (∑ d ∈ Icc 1 c, (T d).card) * n^2 :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _d ∈ Icc 1 c, C * 2^n := by
      rw [sum_mul]
      exact sum_le_sum hb
    _ = c * C * 2^n := by simp [mul_assoc]
    _ ≤ c * C * (2*N) := Nat.mul_le_mul_left _ hN'
    _ = _ := by ring

end FixedShifts

namespace FixedShifts
open Finset Filter Real

lemma short_pairs (x c : ℕ) {d : ℝ} (hd : 0 < d) (hc : 1/d ≤ c) :
    (∑ p ∈ x.primesBelow, (∑ q ∈ p.primesBelow,
       if d < ((1 : ℝ) / ((p : ℝ) - q)) then (1 : ℝ) else 0)) ≤
      c * ((hits x c).card : ℝ) := by
  calc
    _ ≤ ∑ p ∈ x.primesBelow, ∑ q ∈ hits x c,
      if p ∈ Ioc q (q+c) then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        rw [sum_boole,sum_boole]
        apply Nat.cast_le.mpr
        apply card_le_card
        intro q hq
        obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
        have hpq := Nat.lt_of_mem_primesBelow hq1
        have hpx := Nat.lt_of_mem_primesBelow hp
        have hqp : (q:ℝ) < p := by exact_mod_cast hpq
        have hm := (lt_div_iff₀ (sub_pos.mpr hqp)).mp hq2
        have h0 : (p:ℝ) - q < 1 / d :=
          (lt_div_iff₀ hd).mpr (by linarith)
        have hpc : p ≤ q+c := by
          exact_mod_cast (show (p:ℝ) ≤ q+c by linarith)
        have hi := mem_Ioc.mpr ⟨hpq,hpc⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hpq.trans hpx),
          Nat.prime_of_mem_primesBelow hq1, p, hi, Nat.prime_of_mem_primesBelow hp⟩,hi⟩
    _ ≤ ∑ _q ∈ hits x c, (c:ℝ) := by
        rw [sum_comm]
        apply sum_le_sum
        intro q _
        rw [sum_boole]
        apply Nat.cast_le.mpr
        calc
          _ ≤ (Ioc q (q+c)).card := card_le_card fun p hp => (mem_filter.mp hp).2
          _ = c := by simp
    _ = _ := by simp [mul_comm]

lemma large_pi {n x : ℕ} (hn : 64 ≤ n) (hx : x < 2^n) (hx' : 2^n ≤ 2*x) :
    (x:ℝ) ≤ 4 * (x.primeCounting:ℝ) * n := by
  have hp (k : ℕ) (hk : 6 ≤ k) : 8*k ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk h => rw [pow_succ];omega
  have h0 : 8*n ≤ 2*x := (hp n (by omega)).trans hx'
  have hn' : 4*(n:ℝ) ≤ x := by exact_mod_cast (show 4*n ≤ x by omega)
  have hx0 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlog : log ((x:ℝ)+1) ≤ n := by
    have h := log_le_log (show (0:ℝ) < ↑(x+1:ℕ) by positivity)
      (Nat.cast_le.mpr (show x+1 ≤ 2^n from hx))
    rw [Nat.cast_add_one,Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]))
  have hlog' := (log_le_log (zero_lt_one.trans hx0)
    (le_add_of_nonneg_right zero_le_one)).trans hlog
  have hpi := (div_le_iff₀ (log_pos hx0)).mp (Chebyshev.pi_ge x)
  have ht := mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
  have hw := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) x)
  linarith

end FixedShifts

open FixedShifts Filter in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R1_H2_R1.H3 := by
  intro d hd
  obtain ⟨c,hc⟩ := exists_nat_ge (1/d)
  obtain ⟨D,hD⟩ := hits_bound c
  obtain ⟨J,hJ⟩ := exists_nat_ge (4*c*(D:ℝ)/d)
  filter_upwards [eventually_ge_atTop (2^(max J 64) : ℕ)] with x hx
  let n := Nat.log 2 x + 1
  have h0 : max J 64 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hx
  have h1 : J ≤ n := (le_max_left _ _).trans (h0.trans (Nat.le_succ _))
  have hn : 64 ≤ n := (le_max_right _ _).trans (h0.trans (Nat.le_succ _))
  have hx0 : 0 < x := (by positivity : 0 < (2:ℕ)^(max J 64)).trans_le hx
  have hx1 : x < 2^n := Nat.lt_pow_succ_log_self (by decide) x
  have hx2 : 2^n ≤ 2*x := by
    rw [show n = Nat.log 2 x+1 by rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hx0.ne')
  have hb : ((hits x c).card:ℝ) * (n:ℝ)^2 ≤ (D:ℝ)*x := by
    exact_mod_cast hD n x hn hx1 hx2
  have hs := (div_le_iff₀ hd).mp (hJ.trans (Nat.cast_le.mpr h1))
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (short_pairs x c hd hc).trans ?_
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ = (c:ℝ) * (↑(hits x c).card * (n:ℝ)^2) := by ring
    _ ≤ (c:ℝ) * ((D:ℝ)*x) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (c:ℝ) * ((D:ℝ)*(4*x.primeCounting*n)) := by
      gcongr
      exact large_pi hn hx1 hx2
    _ = (4*c*(D:ℝ)) * (x.primeCounting*n) := by ring
    _ ≤ ((n:ℝ)*d)*(x.primeCounting*n) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

