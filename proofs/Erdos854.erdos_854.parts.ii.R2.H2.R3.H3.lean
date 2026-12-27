import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2_H2_R3

/-!
The pair sieve and the second moment of the correction are adapted from our own
Erdos234.erdos_234.R1.H2.R2.H2
(ThatServerGuy/open-math-agents, 5cbbbfee34a7497168b98f35c59ffcdd46ab146a).
For this application we allow any translation of the two forbidden residues and
sift to a small power of r, with the counting interval of arbitrary larger size.
The common sieve lemmas below are adapted from our own proof of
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

def exceptions (A : Finset ℕ) (p : ℕ) := A.image fun u => p - 1 - u % p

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
    (hA : Set.InjOn (fun u => u % p) (A : Set ℕ)) :
    (∑ a ∈ range p, test A r p a) = 0 ∧
    (∑ a ∈ range p, test A r p a * test A r p a) = p * weight r p := by
  have c : (exceptions A p).card = r := by
    unfold exceptions
    rw [card_image_of_injOn]
    · exact hr
    · intro u hu v hv huv
      apply hA hu hv
      have := Nat.mod_lt u (show 0 < p by omega)
      have := Nat.mod_lt v (show 0 < p by omega)
      dsimp at huv ⊢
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
    (hxA : ∀ u ∈ A, ¬ p ∣ x+1+u) (r : ℕ) :
    test A r p (x % p) = weight r p := by
  unfold test
  apply if_neg
  intro h
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  have hlt := Nat.mod_lt u hp.pos
  have he' : p - 1 - u % p = x % p := he
  have dv : p ∣ x+1+u := by
    refine ⟨x / p + u / p + 1,?_⟩
    rw [mul_add,mul_one,mul_add]
    have := Nat.mod_add_div x p
    have := Nat.mod_add_div u p
    omega
  exact hxA u hu dv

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

lemma sieve_bound {X M r : ℕ} {P A T : Finset ℕ}
    (hM : 1 ≤ M) (hX : M^4 ≤ X)
    (hp : ∀ p ∈ P, Nat.Prime p) (hpr : ∀ p ∈ P, 2*r < p)
    (hr : A.card = r) (hA : ∀ p ∈ P, Set.InjOn (fun u => u % p) (A : Set ℕ))
    (hT : T ⊆ range X) (hTA : ∀ t ∈ T, ∀ p ∈ P, ∀ u ∈ A, ¬ p ∣ t + 1 + u) :
    T.card * mass P M (weight r) ≤ 3 * (X:ℝ) := by
  let W := mass P M (weight r)
  let Z := fun x => ∑ s ∈ family P M, fn (test A r) s x
  have good : ∀ x ∈ T, Z x = W := by
    intro x hx
    apply sum_congr rfl
    intro s hs
    apply prod_congr rfl
    intro p hps
    have hP := family_sub hs hps
    exact test_good (hp p hP) (hTA x hx p hP) r
  have hW : 1 ≤ W := (mass_bounds hM hp hpr).1
  have X4 : (M:ℝ)^4 ≤ X := by exact_mod_cast hX
  have e : (∑ x ∈ range X, (Z x)^2) ≤ X * W + (M:ℝ)^4 :=
    energy M hp (test A r) (weight r) (fun p h => (wt (hpr p h)).1)
      (fun p h => test_bound (hpr p h) A)
      (fun p h => (moments (hpr p h) hr (hA p h)).1)
      (fun p h => (moments (hpr p h) hr (hA p h)).2) X
  have e' : T.card * W^2 ≤ X * W + (M:ℝ)^4 := by
    rw [← nsmul_eq_mul,← sum_const]
    rw [← sum_congr (s₁ := T) (s₂ := T) (f := fun x => (Z x)^2)
      (g := fun _ => W^2) rfl fun x h => by rw [good x h]]
    exact (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)).trans e
  have hbig : (M:ℝ)^4 ≤ X * W :=
    X4.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hW)
  apply le_of_mul_le_mul_right _ (show 0 < W by linarith)
  change T.card * W * W ≤ _
  rw [mul_assoc,← sq]
  linarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) M) 4]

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

lemma half_mass (r m L : ℕ) (P : Finset ℕ) (hsub : P ⊆ mods (2^m) L) (hr : 0 < r) (hm : 0 < m) (hl : 2 * r ≤ L) :
    (∏ p ∈ P, (1 + weight r p)) ≤
      2 * mass P ((2^m)^(8*r)) (weight r) := by
  let M := ((2:ℕ)^m)^(8*r)
  let B := (r:ℝ) * (m * (4 * log 2))
  let G := ∏ p ∈ P, (1 + weight r p)
  let W := mass P M (weight r)
  have hrp : ∀ p ∈ P, 2*r < p := fun p hp => hl.trans_lt (mod_lo (hsub hp))
  have hwt : ∀ p ∈ P, 0 ≤ weight r p := fun p hp => (wt (hrp p hp)).1
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => mod_prime (hsub h)
  have hp' : ∀ p ∈ P, r < p := fun p h => by have := hrp p h; omega
  have hb : 0 < B := by
    have : 0 < log 2 := log_pos (by norm_num)
    unfold B
    positivity
  have hg : 0 ≤ G := prod_nonneg fun p h => add_nonneg zero_le_one (hwt p h)
  have hsmall : (r:ℝ) * (∑ p ∈ P, log p / p) ≤ B := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine le_trans ?_ (log_cost m)
    refine sum_le_sum_of_subset_of_nonneg (Subset.trans hsub (filter_subset _ _)) ?_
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

end
end Pattern141

/- Uniform second moment of the correction factor for pairs of primes. -/

namespace Pattern234
open Pattern141 Finset Real
noncomputable section

def correction (P : Finset ℕ) (d : ℕ) : ℝ :=
  ∏ p ∈ P with p ∣ d, (1 + weight 2 p)

lemma corr_nonneg {P : Finset ℕ} (hp : ∀ p ∈ P, 4 < p) (d : ℕ) :
    0 ≤ correction P d :=
  prod_nonneg fun p h => add_nonneg zero_le_one (wt (r:=2) (hp p (mem_filter.mp h).1)).1

lemma local_weight (p : ℕ) (hp : 4 < p) :
    (1 + weight 2 p)^2 ≤ 1 + (16:ℝ) / p := by
  have h : (4:ℝ) < p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := by linarith
  have hw : weight 2 p ≤ 4 / (p:ℝ) := by
    unfold weight
    norm_num
    rw [div_le_div_iff₀ (by linarith) hp']
    linarith
  have hw0 := wt (r := 2) hp
  rw [sq]
  have he : (16:ℝ) / p = 4 * (4 / p) := by ring
  rw [he]
  nlinarith [mul_nonneg hw0.1 (sub_nonneg.mpr hw0.2)]

lemma corr_point {P : Finset ℕ} (hp : ∀ p ∈ P, 4 < p)
    (hprime : ∀ p ∈ P, Nat.Prime p) {d : ℕ} (hd : 0 < d) :
    (correction P d)^2 ≤
    ∑ s ∈ P.powerset, if den s ∣ d then ∏ p ∈ s, (16:ℝ) / p else 0 := by
  let R := P.filter (· ∣ d)
  have hsub : R.powerset ⊆ P.powerset :=
    fun s h => mem_powerset.mpr (Subset.trans (mem_powerset.mp h) (filter_subset _ _))
  have hdiv (s) (h : s ∈ R.powerset) : den s ∣ d := by
    have hs : s ⊆ d.primeFactors := by
      intro p hh
      obtain ⟨hP,dv⟩ := mem_filter.mp (mem_powerset.mp h hh)
      exact Nat.mem_primeFactors.mpr ⟨hprime p hP,dv,hd.ne'⟩
    exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs)
      (Nat.prod_primeFactors_dvd d)
  calc
    _ ≤ ∏ p ∈ R, (1 + (16:ℝ) / p) := by
      unfold correction
      rw [← prod_pow]
      exact prod_le_prod (fun _ _ => sq_nonneg _) fun p h =>
        local_weight p (hp p (mem_filter.mp h).1)
    _ = ∑ s ∈ R.powerset, (if den s ∣ d then ∏ p ∈ s, (16:ℝ) / p else 0) := by
      rw [prod_one_add]
      exact sum_congr rfl fun s h => (if_pos (hdiv s h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => by
      split
      · exact prod_nonneg fun _ _ => by positivity
      · exact le_rfl

def zetaBound := exp (16 * (∑' n : ℕ, ((n:ℝ)^2)⁻¹))

lemma zeta_pos : 0 < zetaBound := exp_pos _

lemma euler_bound (P : Finset ℕ) :
    (∏ p ∈ P, (1 + ((16:ℝ) / p) / p)) ≤ zetaBound := by
  have hs : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide)
  calc
    _ ≤ ∏ p ∈ P, exp (16 * ((p:ℝ)^2)⁻¹) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p _
      rw [div_div, ← sq, div_eq_mul_inv, add_comm]
      exact add_one_le_exp _
    _ ≤ _ := by
      rw [← exp_sum, ← mul_sum, zetaBound]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum P (fun _ _ => by positivity)) (by norm_num))

lemma count_multiple {D : Finset ℕ} {B : ℕ} (hD : D ⊆ Icc 1 B) (q : ℕ) :
    (D.filter (q ∣ ·)).card ≤ B / q := by
  rw [← Nat.card_multiples]
  apply card_le_card_of_injOn (fun d => d-1)
  · intro d h
    obtain ⟨hd,dv⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hD hd)
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by simpa [Nat.sub_add_cancel lo]⟩
  · intro a ha b hb e
    have := (mem_Icc.mp (hD (mem_filter.mp ha).1)).1
    have := (mem_Icc.mp (hD (mem_filter.mp hb).1)).1
    dsimp at e
    omega

lemma corr_sq {P D : Finset ℕ} (hp : ∀ p ∈ P, 4 < p)
    (hprime : ∀ p ∈ P, Nat.Prime p) {B : ℕ} (hD : D ⊆ Icc 1 B) :
    ∑ d ∈ D, (correction P d)^2 ≤ (B:ℝ) * zetaBound := by
  calc
    _ ≤ ∑ d ∈ D, ∑ s ∈ P.powerset,
        if den s ∣ d then ∏ p ∈ s, (16:ℝ) / p else 0 :=
      sum_le_sum fun d h => corr_point hp hprime (mem_Icc.mp (hD h)).1
    _ ≤ ∑ s ∈ P.powerset, (B:ℝ) * ∏ p ∈ s, ((16:ℝ)/p)/p := by
      rw [sum_comm]
      apply sum_le_sum
      intro s _
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      have hc : ((D.filter (den s ∣ ·)).card : ℝ) ≤ (B:ℝ) / den s :=
        (Nat.cast_le.mpr (count_multiple hD (den s))).trans Nat.cast_div_le
      refine (mul_le_mul_of_nonneg_right hc (prod_nonneg fun _ _ => by positivity)).trans_eq ?_
      rw [prod_div_distrib (fun p : ℕ => (16:ℝ)/p) (fun p => (p:ℝ)), den, Nat.cast_prod]
      ring
    _ ≤ _ := by
      rw [← mul_sum, ← prod_one_add]
      exact mul_le_mul_of_nonneg_left (euler_bound P) (Nat.cast_nonneg _)

end
end Pattern234

/- A uniform upper bound for any positive shift with a controlled correction factor. -/

namespace Pattern234
open Pattern141 Finset Real
noncomputable section

def sievePrimes (n : ℕ) := mods (2^(n/64)) 4

def sieveConst : ℝ := 6 * 256^2 * factor 4 2

lemma sieve_nonneg : 0 ≤ sieveConst := by
  unfold sieveConst
  exact mul_nonneg (by norm_num) (factor_nonneg _ _)

lemma lower_pair {d m : ℕ} (hm : 0 < m) :
    let P := mods (2^m) 4
    let Q := P.filter fun p => ¬ p ∣ d
    ((m:ℝ) * log 2)^2 ≤ factor 4 2 *
      (correction P d * (2 * mass Q ((2^m)^16) (weight 2))) := by
  intro P Q
  have h := product_lower (r:=2) (L:=4) (Y:=2^m) (by decide)
    (Nat.one_le_pow _ _ (by decide))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  have h1 := half_mass 2 m 4 Q (filter_subset _ _) (by decide) hm (by decide)
  have h2 : 0 ≤ correction P d := corr_nonneg (fun _ hp => mod_lo hp) d
  have h3 : (∏ p ∈ P, (1 + weight 2 p)) =
    correction P d * ∏ p ∈ Q, (1 + weight 2 p) :=
    (prod_filter_mul_prod_filter_not P (· ∣ d) (fun p => 1 + weight 2 p)).symm
  rw [h3] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2)
    (factor_nonneg _ _))

lemma pair_sieve {n d a L : ℕ} (hn : 64 ≤ n) (hd : 1 ≤ d) (hl : 2^n ≤ L)
    (T : Finset ℕ) (hT : T ⊆ range L)
    (hpr : ∀ t ∈ T, ∀ p ∈ sievePrimes n, ¬ p ∣ a + t ∧ ¬ p ∣ a + (t+d)) :
    (T.card:ℝ) * (n:ℝ)^2 ≤
      sieveConst * correction (sievePrimes n) d * (L:ℝ) := by
  let m := n / 64
  let Y := (2:ℕ)^m
  let M := Y^16
  let P := sievePrimes n
  let Q := P.filter fun p => ¬ p ∣ d
  let W := mass Q M (weight 2)
  have hm : 0 < m := by dsimp [m];omega
  have hY : Y ≤ M := Nat.le_self_pow (by decide) Y
  have hM : 1 ≤ M := (show 0 < Y by unfold Y;positivity).trans_le hY
  have hX : M^4 ≤ 2^n := by
    unfold M Y
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  have hq : Q ⊆ P := filter_subset _ _
  have hp : ∀ p ∈ Q, Nat.Prime p := fun _ h => mod_prime (hq h)
  have hps : ∀ p ∈ Q, 2 * 2 < p := fun _ h => mod_lo (hq h)
  let b := a + Nat.factorial Y - 1
  have hb : b + 1 = a + Nat.factorial Y :=
    Nat.sub_add_cancel (by have := Nat.factorial_pos Y; omega)
  have hu : ∀ p ∈ Q, Set.InjOn (fun u => u % p) (({b+d,b} : Finset ℕ) : Set ℕ) := by
    intro p h u hu v hv he
    have h0 : (b+d) % p ≠ b % p := by
      intro e
      have heq : b + d ≡ b + 0 [MOD p] := by rw [add_zero]; exact e
      exact (mem_filter.mp h).2 (Nat.modEq_zero_iff_dvd.mp (heq.add_left_cancel' b))
    simp only [mem_coe,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact (h0 he).elim
    · exact (h0 he.symm).elim
    · rfl
  have hc : (T.card:ℝ) * W ≤ 3 * (L:ℝ) := by
    apply sieve_bound hM (hX.trans hl) hp hps _ hu hT
    · intro t ht p h u hu dv
      have hf : p ∣ Nat.factorial Y := Nat.dvd_factorial (hp p h).pos (mod_hi (hq h))
      have hz := hpr t ht p (hq h)
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · rw [show t+1+(b+d) = a+(t+d)+Nat.factorial Y by omega] at dv
        exact hz.2 ((Nat.dvd_add_iff_left hf).mpr dv)
      · rw [show t+1+b = a+t+Nat.factorial Y by omega] at dv
        exact hz.1 ((Nat.dvd_add_iff_left hf).mpr dv)
    · rw [card_insert_of_notMem (by rw [mem_singleton]; omega),card_singleton]
  have hs : (n:ℝ) ≤ 256 * (m * log 2) := by
    have hlo : (n:ℝ) ≤ 128 * m := by exact_mod_cast (show n ≤ 128*m by dsimp [m];omega)
    have hlog : 1 ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) m)]
  have hlow : (m * log 2)^2 ≤ factor 4 2 * (correction P d * (2 * W)) :=
    lower_pair (d:=d) hm
  have hcorr : 0 ≤ correction P d := corr_nonneg (fun _ h => mod_lo h) _
  have hf := factor_nonneg 4 2
  have hs' := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
  rw [mul_pow] at hs'
  calc
    _ ≤ T.card * ((256:ℝ)^2 * (factor 4 2 * (correction P d * (2 * W)))) :=
      mul_le_mul_of_nonneg_left (hs'.trans (mul_le_mul_of_nonneg_left hlow (by positivity)))
        (Nat.cast_nonneg _)
    _ = 2 * (256:ℝ)^2 * factor 4 2 * correction P d * (T.card * W) := by ring
    _ ≤ 2 * (256:ℝ)^2 * factor 4 2 * correction P d * (3 * (L:ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold sieveConst; dsimp [P]; ring

end
end Pattern234

namespace Rough854
open Pattern141 Pattern234 Finset
noncomputable section

def lefts (S : Finset ℕ) (d : ℕ) := S.filter fun x => x+d ∈ S

def pairs (S : Finset ℕ) (d : ℕ) :=
  (S ×ˢ S).filter fun xy => Nat.dist xy.1 xy.2 = d

lemma count_le (S : Finset ℕ) (d : ℕ) :
    (pairs S d).card ≤ 2 * (lefts S d).card := by
  let A := lefts S d
  let F := fun x => (x,x+d)
  let G := fun x => (x+d,x)
  have sub : pairs S d ⊆ A.image F ∪ A.image G := by
    rintro ⟨x,y⟩ h
    obtain ⟨h,hd⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change Nat.dist x y = d at hd
    apply mem_union.mpr
    rcases le_total x y with hxy|hyx
    · rw [Nat.dist_eq_sub_of_le hxy] at hd
      have he : x + d = y := by omega
      left
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he.symm ▸ hy⟩,by simp [F,he]⟩
    · rw [Nat.dist_eq_sub_of_le_right hyx] at hd
      have he : y + d = x := by omega
      right
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,he.symm ▸ hx⟩,by simp [G,he]⟩
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le card_image_le))

lemma row_bound {n d a L : ℕ} (hn : 64 ≤ n) (hd : 1 ≤ d) (hl : 2^n ≤ L)
    (S : Finset ℕ) (hS : S ⊆ range L)
    (hs : ∀ t ∈ S, ∀ p ∈ sievePrimes n, ¬ p ∣ a+t) :
    (n:ℝ)^4 * ((pairs S d).card:ℝ)^2 ≤
      (2 * sieveConst * (L:ℝ))^2 * (correction (sievePrimes n) d)^2 := by
  have hT : lefts S d ⊆ range L := (filter_subset _ _).trans hS
  have hc := pair_sieve (a:=a) hn hd hl _ hT (by
    intro t h p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨hs t h1 p hp,hs (t+d) h2 p hp⟩)
  have h0 : ((pairs S d).card:ℝ) ≤ 2 * (lefts S d).card := by
    exact_mod_cast count_le S d
  have h1 : ((pairs S d).card:ℝ) * (n:ℝ)^2 ≤
      2 * sieveConst * (L:ℝ) * correction (sievePrimes n) d := by
    linarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg (n:ℝ))]
  calc
    _ = (((pairs S d).card:ℝ) * (n:ℝ)^2)^2 := by ring
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 _

lemma diagonal {n L : ℕ} (hn : n^4 ≤ L) (S : Finset ℕ) (hS : S ⊆ range L) :
    (n:ℝ)^4 * ((pairs S 0).card:ℝ)^2 ≤ 4 * (L:ℝ)^3 := by
  have h0 : (lefts S 0).card ≤ L :=
    (card_le_card ((show lefts S 0 ⊆ S from filter_subset _ _).trans hS)).trans_eq (card_range L)
  have hc : ((pairs S 0).card:ℝ) ≤ 2 * (L:ℝ) := by
    exact_mod_cast (count_le S 0).trans (Nat.mul_le_mul_left 2 h0)
  calc
    _ ≤ (L:ℝ) * (2 * (L:ℝ))^2 := by
      gcongr
      exact_mod_cast hn
    _ = _ := by ring

lemma total {n L a : ℕ} (hn : 64 ≤ n) (hl : 2^n ≤ L) (hn4 : n^4 ≤ L)
    (S : Finset ℕ) (hS : S ⊆ range L)
    (hs : ∀ t ∈ S, ∀ p ∈ sievePrimes n, ¬ p ∣ a+t) :
    (n:ℝ)^4 * (∑ d ∈ range L, ((pairs S d).card:ℝ)^2) ≤
      (4 + (2 * sieveConst)^2 * zetaBound) * (L:ℝ)^3 := by
  let D := (range L).erase 0
  have hD : D ⊆ Icc 1 L := by
    intro d hd
    obtain ⟨hne,hh⟩ := mem_erase.mp hd
    have := mem_range.mp hh
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hsum := corr_sq (P:=sievePrimes n) (fun _ h => mod_lo h)
    (fun _ h => mod_prime h) hD
  have h0 : 0 ∈ range L := mem_range.mpr ((by positivity : 0 < (2:ℕ)^n).trans_le hl)
  rw [← add_sum_erase _ _ h0,mul_add,mul_sum]
  calc
    _ ≤ 4 * (L:ℝ)^3 + ∑ d ∈ D,
        (2 * sieveConst * (L:ℝ))^2 * (correction (sievePrimes n) d)^2 :=
      add_le_add (diagonal hn4 S hS) (sum_le_sum fun d h =>
        row_bound hn (mem_Icc.mp (hD h)).1 hl S hS hs)
    _ ≤ 4 * (L:ℝ)^3 + (2 * sieveConst * (L:ℝ))^2 * ((L:ℝ) * zetaBound) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

end
end Rough854

open Rough854 Pattern141 Pattern234 Finset in
theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R3.H3 := by
  classical
  obtain ⟨C,hC⟩ := exists_nat_ge (4 + (2 * sieveConst)^2 * zetaBound)
  have hc : 0 < C := by
    have hz := zeta_pos
    exact_mod_cast (show (0:ℝ) < C from lt_of_lt_of_le (by positivity) hC)
  refine ⟨C,2^64,hc,?_⟩
  intro a L r hr hL S
  let n := Nat.log 2 r
  have hn : 64 ≤ n := Nat.le_log_of_pow_le (by decide) hr
  have hr' : 0 < r := (by positivity : 0 < (2:ℕ)^64).trans_le hr
  have hx : 2^n ≤ r := Nat.pow_log_le_self _ hr'.ne'
  have hn' : n ≤ r := (Nat.lt_two_pow_self).le.trans hx
  have hr4 := Nat.le_self_pow (by decide : 4 ≠ (0:ℕ)) r
  have h410 : r^4 ≤ r^10 := Nat.pow_le_pow_right hr' (by decide)
  have hl := hx.trans (hr4.trans (h410.trans hL))
  have hn4 : n^4 ≤ L := (Nat.pow_le_pow_left hn' _).trans (h410.trans hL)
  have hs : ∀ t ∈ S, ∀ p ∈ sievePrimes n, ¬ p ∣ a+t := by
    intro t ht p hp
    have hY : 2^(n/64) ≤ r := (Nat.pow_le_pow_right (by decide)
      (Nat.div_le_self _ _)).trans hx
    exact (mem_filter.mp ht).2 p (mod_prime hp) ((mod_hi hp).trans (hY.trans hr4))
  have h := (total hn hl hn4 S (filter_subset _ _) hs).trans
    (mul_le_mul_of_nonneg_right hC (by positivity))
  change n^4 * (∑ d ∈ range L, (pairs S d).card ^ 2) ≤ C * L^3
  exact_mod_cast h

