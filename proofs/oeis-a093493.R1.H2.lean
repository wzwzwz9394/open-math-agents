import OMAReductions.R_oeis_a093493_R1

-- Step oeis-a093493.R1.H2 of the first reduction
-- Credit: @Cameron-Lyons

/-!
# Total divisor symmetry tends to infinity

For every fixed k, every sufficiently large n has more than k distinct
radii 1 ≤ r < n with τ(n-r) = τ(n+r). In particular every level set is
finite, proving part (2) of Amarnath Murthy's A093493. This leaves the
separate all-centers positivity question open.

## How the construction works

Put N = 2n. For an m by m grid of pairs (i,j), form
  Uᵢ = αᵢ T N + s,    Vⱼ = (βⱼ T + 1) N - s.
Their sum on edge e is dₑ N, where dₑ = (αᵢ + βⱼ) T + 1.
We make the dₑ pairwise coprime and arrange by CRT that both end values
are multiples of dₑ. Thus Uᵢ/dₑ and Vⱼ/dₑ add to N.

At some primes the exponent in dₑ is 2 and that in the prescribed
numerator factor is 5. Dividing by dₑ here gains a factor of two in the
divisor count relative to ordinary cancellation, since 4 · 3 = 2 · 6.
A finite guessing array prescribes which primes to activate. Whenever
the residuals at both ends are squarefree and their numbers of prime
factors agree with the two guesses there, this gain compensates exactly
for their different divisor counts. We first equalize the divisor
counts of all numerator factors using disjoint copies of prime powers.

The alphabet grows like log log n. By spacing in each progression,
squares of large primes and excessively large residual divisor counts
can be discarded by an elementary first moment. Some edge works at
many distinct inputs. All parameter bounds are included below.

## Sources and credit

* A. Murthy, OEIS A093493, https://oeis.org/A093493 .
* Lean statement by @trnorga and the prior reduction at
  https://lefttosolve.com/p/oeis-a093493 .
* The shared-factor and guessing ideas are inspired by Q.-Y. Zheng,
  https://hexagonmath.org/pdf/2612.03710v1 . The denominator construction,
  estimates and complete Lean argument here concern the additive question.
-/

/-! ## 1. A finite guessing array -/

namespace Symmetry93
open Finset

private lemma twoTerms (b r : ℕ) :
    b^(r+1)+(r+1)*b^r ≤ (b+1)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ (b^(r+1)+(r+1)*b^r)*(b+1) := by
        simp only [pow_succ]
        nlinarith [Nat.zero_le ((r+1)*b^r)]
      _ ≤ (b+1)^(r+1+1) := by rw [pow_succ (b+1) (r+1)]; gcongr

private lemma dropOne (s : ℕ) (hs : 0 < s) : 2 * (s-1)^s ≤ s^s := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  change 2 * b^(b+1) ≤ (b+1)^(b+1)
  have h := twoTerms b b
  rw [pow_succ b b] at h ⊢
  nlinarith [Nat.zero_le (b^b)]

private lemma arrayBound {q m : ℕ} (hq : 1 ≤ q) (hm : m=2*q*(q*q)) :
    q^(m+m) * (q*q-1)^(m*m) < (q*q)^(m*m) := by
  have pm : 0 < m := by rw [hm]; positivity
  let b := q*q
  have pb : 0 < b := by unfold b; positivity
  have he : m*m=b*(q*(m+m)) := by unfold b; rw [hm];ring
  by_cases h1 : b=1
  · change q^(m+m) * (b-1)^(m*m) < b^(m*m)
    simp [h1, Nat.mul_ne_zero pm.ne' pm.ne']
  have hq2 : q^(m+m) < 2^(q*(m+m)) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  change q^(m+m) * (b-1)^(m*m) < b^(m*m)
  rw [he,pow_mul (b-1) b _,pow_mul b b _]
  calc
    _ < 2^(q*(m+m))*((b-1)^b)^(q*(m+m)) :=
      Nat.mul_lt_mul_of_pos_right hq2 (by have : 0 < b-1 := by omega
                                          positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (dropOne b pb) _

/-- A table of pairs that guesses both endpoint colours somewhere for every colouring. -/
theorem guessing_array {q m : ℕ} (hq : 1 ≤ q) (hm : m=2*q*(q*q)) :
    ∃ g : Fin m × Fin m → Fin q × Fin q, ∀ a b : Fin m → Fin q,
      ∃ e, g e = (a e.1, b e.2) := by
  classical
  let I := Fin m × Fin m
  let V := Fin q × Fin q
  let C := (Fin m → Fin q) × (Fin m → Fin q)
  let vals : C → I → V := fun c e => (c.1 e.1, c.2 e.2)
  let Away (c : C) (e : I) := {v : V // ¬ v = vals c e}
  let Bad := (c : C) × ((e : I) → Away c e)
  let proj : Bad → (I → V) := fun z e => (z.2 e).val
  by_contra! h
  have surj : Function.Surjective proj := by
    intro g
    obtain ⟨a,b,hg⟩ := h g
    exact ⟨⟨(a,b),fun e => ⟨g e,hg e⟩⟩,rfl⟩
  have bound := Fintype.card_le_of_surjective proj surj
  have card (c : C) (e : I) : Fintype.card (Away c e) = q*q-1 := by
    unfold Away
    rw [Fintype.card_subtype_compl (fun v => v=vals c e),Fintype.card_subtype_eq]
    simp [V]
  have ct : Fintype.card Bad = q^(m+m)*(q*q-1)^(m*m) := by
    unfold Bad
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_pi,card]
    simp [C,I,pow_add]
  change Fintype.card (I → V) ≤ Fintype.card Bad at bound
  rw [ct] at bound
  apply (arrayBound hq hm).not_ge
  simpa [I,V,Fintype.card_fun] using bound

end Symmetry93

/-! ## 2. Spacing estimates -/

namespace Symmetry93
open Finset

/-- Spacing data for the residual of a progression on a finite interval. -/
structure Sparse (W P B : ℕ) (f : ℕ → ℕ) : Prop where
  pos : ∀ i < W, 0 < f i
  small : ∀ i < W, ∀ p : ℕ, p.Prime → p ≤ P → ¬ p ∣ f i
  bound : ∀ i < W, f i ≤ B * B
  spacing : ∀ i < W, ∀ j < W, ∀ d, d ∣ f i → d ∣ f j → i ≡ j [MOD d]

variable {W P B : ℕ} {f : ℕ → ℕ}

theorem Sparse.hit (h : Sparse W P B f) {d : ℕ} :
    #{i ∈ range W | d ∣ f i} ≤ W/d+1 := by
  have : #{i ∈ range W | d ∣ f i} ≤ #(range (W/d+1)) := by
    refine card_le_card_of_injOn (fun i => i / d) ?_ ?_
    · intro i hi
      obtain ⟨hi, _⟩ := mem_filter.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hi).le))
    · intro i hi j hj heq
      obtain ⟨hi,di⟩ := mem_filter.mp hi
      obtain ⟨hj,dj⟩ := mem_filter.mp hj
      have mod : i%d=j%d := h.spacing i (mem_range.mp hi) j (mem_range.mp hj) d di dj
      change i / d = j / d at heq
      have e := Nat.div_add_mod i d
      rw [heq,mod,Nat.div_add_mod] at e
      exact e.symm
  rwa [card_range] at this

lemma sum_harmonic_dyadic (W k : ℕ) : ∑ d ∈ Ico 1 (2^k), W/d ≤ W*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    have he : (2:ℕ)^k ≤ 2^(k+1) := by rw [pow_succ];omega
    have h : ∑ d ∈ Ico (2^k) (2^(k+1)), W/d ≤ W := by
      calc
        _ ≤ ∑ _d ∈ Ico (2^k) (2^(k+1)), W/2^k :=
          sum_le_sum (fun _ hd => Nat.div_le_div_left (mem_Ico.mp hd).1 hp)
        _ = 2^k*(W/2^k) := by simp [Nat.card_Ico,pow_succ,show 2^k*2-2^k=2^k by omega]
        _ ≤ _ := Nat.mul_div_le _ _
    rw [← sum_Ico_consecutive (fun d => W/d) (show 1 ≤ 2^k from hp) he, Nat.mul_succ]
    exact Nat.add_le_add ih h

lemma div_square_step (W d : ℕ) (hd : 0 < d) :
    W/((d+1)*(d+1)) + W/(d+1) ≤ W/d := by
  apply (Nat.le_div_iff_mul_le hd).2
  let a := W/((d+1)*(d+1))
  let b := W/(d+1)
  have ha : a*((d+1)*(d+1)) ≤ W := Nat.div_mul_le_self _ _
  have hb : b*(d+1) ≤ W := Nat.div_mul_le_self _ _
  have hab : a*d ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos d)).2
    calc
      a*d*(d+1) ≤ a*((d+1)*(d+1)) := by rw [mul_assoc];gcongr;omega
      _ ≤ W := ha
  change (a+b)*d ≤ W
  nlinarith

lemma sum_square_tail (W P k : ℕ) (hp : 0 < P) :
    ∑ d ∈ Ico (P+1) (k+1), W/(d*d) ≤ W/P := by
  by_cases e : k < P
  · simp [Ico_eq_empty_of_le (by omega : k+1 ≤ P+1)]
  have hk : P ≤ k := by omega
  clear e
  have t : (∑ d ∈ Ico (P+1) (k+1), W/(d*d)) + W/k ≤ W/P := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top (by omega : P+1 ≤ k+1),add_assoc]
      exact (Nat.add_le_add_left (div_square_step W k (by omega)) _).trans ih
  exact (Nat.le_add_right _ _).trans t

end Symmetry93

/-! ## 3. A first moment for the number of divisors -/

namespace Symmetry93
open Finset

theorem small_divisor_bound {n B : ℕ} (hn : 0 < n) (hB : n ≤ B*B) :
    n.divisors.card ≤ 2 * #{d ∈ Ico 1 (B+1) | d ∣ n} := by
  let s := (Ico 1 (B+1)).filter fun d => d ∣ n
  have sub : n.divisors ⊆ s ∪ s.image (fun d => n / d) := by
    intro d hd
    have dvd := (Nat.mem_divisors.mp hd).1
    have pos := Nat.pos_of_dvd_of_pos dvd hn
    by_cases h : d ≤ B
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,by omega⟩,dvd⟩)
    refine mem_union_right _ (mem_image.mpr ⟨n/d, ?_, Nat.div_div_self dvd hn.ne'⟩)
    have eq := Nat.mul_div_cancel' dvd
    have dm : n/d ∣ n := ⟨d,by rw [mul_comm,eq]⟩
    have dp := Nat.pos_of_dvd_of_pos dm hn
    have db : n/d < B+1 := Nat.div_lt_of_lt_mul (by nlinarith)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨dp,db⟩,dm⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ s.card + (s.image (fun d => n / d)).card := card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left card_image_le _
    _ = _ := (two_mul _).symm

variable {W P B : ℕ} {f : ℕ → ℕ}

lemma Sparse.divisor_sum (h : Sparse W P B f) {k : ℕ} (hk : B < 2^k) :
    ∑ i ∈ range W, (f i).divisors.card ≤ 2 * (W*k+B) := by
  calc
    _ ≤ ∑ i ∈ range W, 2 * #{d ∈ Ico 1 (B+1) | d ∣ f i} := by
      exact sum_le_sum fun i hi =>
        small_divisor_bound (h.pos i (mem_range.mp hi)) (h.bound i (mem_range.mp hi))
    _ = 2 * ∑ d ∈ Ico 1 (B+1), #{i ∈ range W | d ∣ f i} := by
      rw [← mul_sum]
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ 2 * ∑ d ∈ Ico 1 (B+1), (W/d+1) := by
      exact Nat.mul_le_mul_left _ (sum_le_sum (fun d _ => h.hit (d:=d)))
    _ ≤ _ := by
      rw [sum_add_distrib]
      have part := sum_le_sum_of_subset_of_nonneg (f:=fun d => W/d)
        (Ico_subset_Ico (le_refl 1) (show B+1 ≤ 2^k from hk)) (fun i _ _ => Nat.zero_le _)
      apply Nat.mul_le_mul_left
      simpa [Nat.card_Ico] using Nat.add_le_add (part.trans (sum_harmonic_dyadic W k))
        (le_refl (∑ _d ∈ Ico 1 (B+1), (1:ℕ)))

theorem Sparse.bad_squares (h : Sparse W P B f) (hp : 0 < P) :
    #{i ∈ range W | ¬ Squarefree (f i)} ≤ W/P + B := by
  let bad (d : ℕ) := (range W).filter fun i => d*d ∣ f i
  have sub : {i ∈ range W | ¬ Squarefree (f i)} ⊆ (Ico (P+1) (B+1)).biUnion bad := by
    intro i hi
    obtain ⟨hi,ns⟩ := mem_filter.mp hi
    have iw := mem_range.mp hi
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p,pr,d⟩ := ns
    have pb : p*p ≤ B*B := (Nat.le_of_dvd (h.pos i iw) d).trans (h.bound i iw)
    have pl : P < p := lt_of_not_ge fun lp => h.small i iw p pr lp (dvd_trans (dvd_mul_right p p) d)
    exact mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨pl,by nlinarith⟩, mem_filter.mpr ⟨hi,d⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ d ∈ Ico (P+1) (B+1), (W/(d*d)+1) := sum_le_sum fun d _ => h.hit
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine Nat.add_le_add (sum_square_tail W P B hp) ?_
      simp [Nat.card_Ico]
    
end Symmetry93

/-! ## 4. Many simultaneous good arguments -/

namespace Symmetry93

open Finset

theorem count_squarefree {n : ℕ} (hs : Squarefree n) :
    n.divisors.card = 2^n.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero]
  calc
    _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by
      refine prod_congr rfl ?_
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hs
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by rw [prod_const]

variable {W P B k t : ℕ} {f : ℕ → ℕ}

def Clean (t n : ℕ) : Prop := Squarefree n ∧ n.primeFactors.card < t

lemma Sparse.few (h : Sparse W P B f) (hp : 0 < P) (hk : B < 2^k)
    (t : ℕ) [DecidablePred fun i => ¬ Clean t (f i)] :
    #{i ∈ range W | ¬ Clean t (f i)} ≤ W/P+B+(2*(W*k+B))/2^t := by
  classical
  let s := {i ∈ range W | 2^t ≤ (f i).divisors.card}
  have low : s.card * 2^t ≤ 2*(W*k+B) := by
    calc
      _ = ∑ _i ∈ s, 2^t := by simp
      _ ≤ ∑ i ∈ s, (f i).divisors.card := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ range W, (f i).divisors.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := h.divisor_sum hk
  have sub : {i ∈ range W | ¬ Clean t (f i)} ⊆ {i ∈ range W | ¬ Squarefree (f i)} ∪ s := by
    intro i hi
    obtain ⟨hi,nb⟩ := mem_filter.mp hi
    by_cases hs : Squarefree (f i)
    · refine mem_union_right _ (mem_filter.mpr ⟨hi,?_⟩)
      rw [count_squarefree hs]
      exact Nat.pow_le_pow_right (by decide) (le_of_not_gt fun hlt => nb ⟨hs,hlt⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hs⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (h.bad_squares hp) ((Nat.le_div_iff_mul_le (by positivity)).2 low))

theorem enough_inputs {V : Type} [Fintype V] (resid : V → ℕ → ℕ)
    (sp : ∀ v, Sparse W P B (resid v)) (hp : 0 < P) (hk : B < 2^k) (goal : ℕ)
    (margin : Fintype.card V * (W/P+B+(2*(W*k+B))/2^t) + goal ≤ W) :
    ∃ S : Finset ℕ, goal ≤ S.card ∧ ∀ i ∈ S, i < W ∧ ∀ v, Clean t (resid v i) := by
  classical
  let bad := fun v => {i ∈ range W | ¬ Clean t (resid v i)}
  let ignore := univ.biUnion bad
  have cost : ignore.card ≤ Fintype.card V * (W/P+B+(2*(W*k+B))/2^t) := by
    calc
      _ ≤ ∑ v, (bad v).card := card_biUnion_le
      _ ≤ ∑ _v : V, (W/P+B+(2*(W*k+B))/2^t) :=
        sum_le_sum fun v _ => (sp v).few hp hk t
      _ = _ := by simp
  refine ⟨range W \ ignore,?_,?_⟩
  · have bd : #(range W) - ignore.card ≤ #(range W \ ignore) := le_card_sdiff _ _
    rw [card_range] at bd
    omega
  · intro i hi
    obtain ⟨hi, left⟩ := mem_sdiff.mp hi
    exact ⟨mem_range.mp hi,fun v => by_contra fun h =>
      left (mem_biUnion.mpr ⟨v,mem_univ v,mem_filter.mpr ⟨hi,h⟩⟩)⟩

end Symmetry93

/-! ## 5. Transfer from a grid to distinct radii -/

namespace Symmetry93
open Finset OMA.S_oeis_a093493

abbrev Vertex (m : ℕ) := Bool × Fin m
abbrev Edge (m : ℕ) := Fin m × Fin m

def endpoint {m : ℕ} (e : Edge m) (b : Bool) : Vertex m :=
  if b then (true,e.2) else (false,e.1)

def atSide {α : Type} (z : α × α) (b : Bool) : α :=
  if b then z.2 else z.1

/-- Once squares have been removed, each matched count supplies one power of two
per residual prime. The fixed divisor identities remove exactly these powers. -/
structure Grid {m t : ℕ} (g : Edge m → Fin t × Fin t) (n W P B : ℕ) where
  num : Vertex m → ℕ
  f : Vertex m → ℕ → ℕ
  den : Edge m → ℕ
  base : ℕ
  pd : ∀ e, 0 < den e
  pn : ∀ v, 0 < num v
  dp : ∀ e b, den e ∣ num (endpoint e b)
  scale : ∀ e b,
    (num (endpoint e b) / den e).divisors.card * (den e).divisors.card =
      base * 2^(t-(atSide (g e) b).val)
  sp : ∀ v, Sparse W P B (f v)
  cop : ∀ v i, i < W → (num v).Coprime (f v i)
  inj : ∀ v i j, i < W → j < W → f v i = f v j → i=j
  pair : ∀ e : Edge m, ∀ i < W,
    let l := (false,e.1)
    let r := (true,e.2)
    num l * f l i + num r * f r i = den e * (2*n) ∧
    num l * f l i < num r * f r i

variable {m t n W P B : ℕ} {g : Edge m → Fin t × Fin t}

def Grid.x (G : Grid g n W P B) (e : Edge m) (b : Bool) (i : ℕ) :=
  G.num (endpoint e b) / G.den e * G.f (endpoint e b) i

lemma Grid.raw (G : Grid g n W P B) (e : Edge m) (b : Bool) (i : ℕ) :
    G.den e * G.x e b i = G.num (endpoint e b) * G.f (endpoint e b) i := by
  rw [Grid.x,← mul_assoc,Nat.mul_div_cancel' (G.dp e b)]

lemma Grid.total (G : Grid g n W P B) (e : Edge m) (b : Bool) (i : ℕ)
    (hi : i < W) (hc : Squarefree (G.f (endpoint e b) i))
    (he : (G.f (endpoint e b) i).primeFactors.card = (atSide (g e) b).val) :
    (G.x e b i).divisors.card * (G.den e).divisors.card = G.base * 2^t := by
  have cp := (G.cop _ i hi).of_dvd_left (Nat.div_dvd_of_dvd (G.dp e b))
  rw [Grid.x,cp.card_divisors_mul,count_squarefree hc,he, mul_right_comm,
      G.scale, mul_assoc,←pow_add,Nat.sub_add_cancel (atSide (g e) b).isLt.le]

lemma Grid.bounds (G : Grid g n W P B) (e : Edge m) (i : ℕ) (hi : i < W) :
    0 < G.x e false i ∧ G.x e false i < n ∧
    n + (n-G.x e false i) = G.x e true i := by
  obtain ⟨h,h'⟩ := G.pair e i hi
  have sum : G.x e false i + G.x e true i = 2*n := by
    apply Nat.eq_of_mul_eq_mul_left (G.pd e)
    rw [mul_add,G.raw,G.raw]
    exact h
  have lt : G.x e false i < G.x e true i := by
    apply Nat.lt_of_mul_lt_mul_left (a:=G.den e)
    rw [G.raw,G.raw]
    exact h'
  have pos := Nat.mul_pos (G.pn (endpoint e false)) ((G.sp (endpoint e false)).pos i hi)
  rw [← G.raw] at pos
  have hx := Nat.pos_of_mul_pos_left pos
  omega

theorem Grid.many (G : Grid g n W P B)
    (guess : ∀ a b : Fin m → Fin t, ∃ e, g e = (a e.1,b e.2))
    (hp : 0 < P) (k : ℕ) (hk : B < 2^k) (goal : ℕ)
    (margin : (2*m)*(W/P+B+2*(W*k+B)/2^t)+m*m*goal < W) : goal < a n := by
  classical
  have inc : Fintype.card (Vertex m) * (W/P+B+2*(W*k+B)/2^t)+(m*m*goal+1) ≤ W := by
    simpa [Vertex,← add_assoc] using margin
  obtain ⟨S,HS,ok⟩ := enough_inputs G.f G.sp hp hk (m*m*goal+1) inc
  have hits (i : ℕ) (hi : i ∈ S) : ∃ e : Edge m, ∀ b : Bool,
      (G.f (endpoint e b) i).primeFactors.card = (atSide (g e) b).val := by
    let c : Vertex m → Fin t := fun v => ⟨_, ((ok i hi).2 v).2⟩
    obtain ⟨e,he⟩ := guess (fun j => c (false,j)) (fun j => c (true,j))
    exact ⟨e,fun b => by rw [he]; cases b <;> rfl⟩
  obtain ⟨i₀,h₀⟩ := card_pos.mp (by omega : 0 < S.card)
  have : Nonempty (Edge m) := ⟨(hits i₀ h₀).choose⟩
  choose! sel good using hits
  have ct : #(univ : Finset (Edge m)) • goal < (S.card : ℕ) := by
    simp [Edge]; omega
  obtain ⟨e,_,r⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (f:=sel) (fun _ _ => mem_univ _) ct
  let T := S.filter (fun i => sel i=e)
  let rad := fun i => n - G.x e false i
  have specs (i : ℕ) (hi : i ∈ T) :
      1 ≤ rad i ∧ rad i < n ∧ (n-rad i).divisors.card=(n+rad i).divisors.card := by
    obtain ⟨si,ise⟩ := mem_filter.mp hi
    obtain ⟨wi,cl⟩ := ok i si
    obtain ⟨po,lt,add⟩ := G.bounds e i wi
    have match1 := good i si
    rw [ise] at match1
    unfold rad
    refine ⟨by omega,by omega,?_⟩
    rw [Nat.sub_sub_self lt.le,add]
    have pd : 0 < (G.den e).divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr
      ⟨one_dvd _,(G.pd e).ne'⟩⟩
    apply Nat.mul_right_cancel pd
    rw [G.total e false i wi (cl _).1 (match1 false),G.total e true i wi (cl _).1 (match1 true)]
  have inj : Set.InjOn rad T := by
    intro i hi j hj hij
    have iw := (ok i (mem_filter.mp hi).1).1
    have jw := (ok j (mem_filter.mp hj).1).1
    have a1 := (G.bounds e i iw).2.1
    have a2 := (G.bounds e j jw).2.1
    unfold rad at hij
    have eq : G.x e false i = G.x e false j := by omega
    have eq' := congrArg (G.den e * ·) eq
    rw [G.raw,G.raw] at eq'
    exact G.inj _ i j iw jw (Nat.eq_of_mul_eq_mul_left (G.pn _) eq')
  have im : (T.image rad).card ≤ a n := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (t:={r : ℕ | 1 ≤ r ∧ r < n ∧
      (n-r).divisors.card=(n+r).divisors.card}) ?_ ?_
    · intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact specs i hi
    · exact (Set.finite_lt_nat n).subset fun _ h => h.2.1
  rw [card_image_iff.mpr inj] at im
  exact lt_of_lt_of_le r im

end Symmetry93

/-! ## 6. The divisor-count identity at a marked prime -/

namespace Symmetry93
open Finset

lemma divisors_on {n : ℕ} {S : Finset ℕ} (h : n ≠ 0) (hs : n.primeFactors ⊆ S) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [Nat.card_divisors h]
  refine prod_subset hs ?_
  intro p _ hp
  have hz : n.factorization p = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    by_contra! q
    exact hp (Nat.mem_primeFactors.mpr ⟨q.1,q.2.1,h⟩)
  simp [hz]

/-- Exact contribution of a common denominator. Each marked prime saves
one factor of two in the divisor count at the chosen endpoint. -/
theorem divide_count {n d : ℕ} {S : Finset ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hs : S ⊆ d.primeFactors)
    (act : ∀ p ∈ S, n.factorization p=5 ∧ d.factorization p=2)
    (off : ∀ p ∈ d.primeFactors, p ∉ S → n.factorization p=d.factorization p) :
    (n/d).divisors.card * d.divisors.card = n.divisors.card * 2^S.card := by
  have pd := Nat.pos_of_dvd_of_pos hd hn
  have pc := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hn
  have sub := Nat.primeFactors_mono hd hn.ne'
  have marks : 2^S.card = ∏ p ∈ n.primeFactors, if p ∈ S then (2:ℕ) else 1 := by
    rw [← prod_filter,prod_const]
    have eq : {p ∈ n.primeFactors | p ∈ S} = S := by
      ext p
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub (hs h),h⟩⟩
    rw [eq]
  rw [divisors_on pc.ne' (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hn.ne'),
    divisors_on pd.ne' sub,Nat.card_divisors hn.ne',marks,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_div hd,Finsupp.tsub_apply]
  by_cases h : p ∈ S
  · obtain ⟨a,b⟩ := act p h
    norm_num [a,b,h]
  rw [if_neg h, mul_one]
  by_cases dd : p ∣ d
  · have eq := off p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,dd,pd.ne'⟩) h
    simp [eq]
  · simp [Nat.factorization_eq_zero_of_not_dvd dd]

lemma divide_coprime {n d e : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (cop : n.Coprime e) (hd : d ∣ n)
    (hs : S ⊆ d.primeFactors)
    (act : ∀ p ∈ S, n.factorization p=5 ∧ d.factorization p=2)
    (off : ∀ p ∈ d.primeFactors, p ∉ S → n.factorization p=d.factorization p) :
    (n*e/d).divisors.card * d.divisors.card = (n*e).divisors.card * 2^S.card := by
  have de : n*e/d = n/d*e := by rw [mul_comm n e,Nat.mul_div_assoc e hd,mul_comm]
  rw [de,
    (cop.of_dvd_left (Nat.div_dvd_of_dvd hd)).card_divisors_mul,cop.card_divisors_mul,
    mul_right_comm,divide_count hn hd hs act off,mul_right_comm]

end Symmetry93

/-! ## 7. Supplying distinct primes -/

namespace Symmetry93
open Finset

lemma support_bound {b a : ℕ} (hb : 0 < b) (h : b ≤ 2^a) :
    b.primeFactors.card ≤ a := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ _p ∈ b.primeFactors, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ b.primeFactors, p := by
      apply prod_le_prod'
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := (Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)).trans h

lemma level_bound {b a p : ℕ} (hb : 0 < b) (h : b ≤ 2^a) (hp : p.Prime) :
    b.factorization p ≤ a := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  exact (Nat.pow_le_pow_left hp.two_le _).trans
    ((Nat.le_of_dvd hb ((hp.pow_dvd_iff_le_factorization hb.ne').mpr (le_refl (b.factorization p)))).trans h)

lemma central_lower (x : ℕ) : 2^x ≤ x.centralBinom := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos x)
    rw [Nat.succ_mul_centralBinom_succ]
    nlinarith [Nat.mul_le_mul_left (2*(x+1)) ih,Nat.zero_le (x*x.centralBinom)]

lemma central_support {x r : ℕ} (hx : 0 < x) (hr : 2*x ≤ 2^r) :
    x ≤ r*x.centralBinom.primeFactors.card := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  refine (central_lower x).trans ?_
  rw [pow_mul]
  calc
    x.centralBinom = ∏ p : ↥x.centralBinom.primeFactors,
        p.val ^ x.centralBinom.factorization p.val :=
      Nat.prod_primeFactors_coe_pow_factorization (Nat.centralBinom_pos x).ne'
    _ ≤ ∏ _p : ↥x.centralBinom.primeFactors, (2:ℕ)^r := by
      refine prod_le_prod' ?_
      intro p _
      exact (Nat.pow_factorization_choose_le (p:=p.val) (k:=x) (by omega : 0 < 2*x)).trans hr
    _ = _ := by simp

/-- Find a batch of distinct primes while avoiding a prescribed nonzero integer.
The product of all excluded primes need never be enumerated. -/
theorem prime_supply {I : Type} [Fintype I] {a b r x : ℕ} (hb : 0 < b) (ha : b ≤ 2^a)
    (hx : 0 < x) (hr : 2*x ≤ 2^r)
    (size : r*(a+Fintype.card I) ≤ x) :
    ∃ q : I → ℕ, Function.Injective q ∧ ∀ i, (q i).Prime ∧ ¬ q i ∣ b ∧ q i ≤ 2^r := by
  let s := x.centralBinom.primeFactors \ b.primeFactors
  have count : Fintype.card I ≤ Fintype.card ↥s := by
    rw [Fintype.card_coe]
    have rp : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr; omega)
    have c := Nat.le_of_mul_le_mul_left (size.trans (central_support hx hr)) rp
    exact le_trans (by have := support_bound hb ha;omega :
      Fintype.card I ≤ x.centralBinom.primeFactors.card - b.primeFactors.card)
      (le_card_sdiff _ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  refine ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h),?_⟩
  intro i
  obtain ⟨hp,hbad⟩ := mem_sdiff.mp (e i).property
  have pp := Nat.prime_of_mem_primeFactors hp
  refine ⟨pp,fun h => hbad (Nat.mem_primeFactors.mpr ⟨pp,h,hb.ne'⟩),?_⟩
  have level : 1 ≤ x.centralBinom.factorization (e i).val := by
    rw [← pp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne',pow_one]
    exact Nat.dvd_of_mem_primeFactors hp
  have s1 := Nat.pow_le_pow_right pp.pos level
  rw [pow_one,Nat.centralBinom_eq_two_mul_choose] at s1
  exact s1.trans ((Nat.pow_factorization_choose_le (by omega : 0 < 2*x)).trans hr)

end Symmetry93

/-! ## 8. Equalizing the fixed divisor counts -/

namespace Symmetry93
open Finset

lemma counts_prod {I : Type} {s : Finset I} {f : I → ℕ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j)) :
    (∏ i ∈ s, f i).divisors.card = ∏ i ∈ s, (f i).divisors.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have cp : (f a).Coprime (∏ i ∈ s, f i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact h a (mem_insert_self ..) i (mem_insert_of_mem hi)
        (by rintro rfl; contradiction)
    rw [prod_insert ha, cp.card_divisors_mul, prod_insert ha]
    rw [ih (fun i hi j hj ne => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) ne)]

/-- We replace the primes in every other vertex weight with fresh primes. This
equalizes all divisor counts, even when N has factors among the denominators. -/
theorem copy_weights {V : Type} [Fintype V] [DecidableEq V]
    {D b U r : ℕ} (C : V → ℕ)
    (pd : 0 < D) (du : D ≤ 2^U) (pc : ∀ v, 0 < C v) (dd : ∀ v, C v ∣ D)
    (db : D ∣ b)
    (q : V × V × ↥D.primeFactors → ℕ)
    (inj : Function.Injective q)
    (prime : ∀ i, (q i).Prime ∧ ¬ q i ∣ b ∧ q i ≤ 2^r) :
    ∃ E : V → ℕ,
      (∀ v, 0 < E v ∧ E v ≤ (((2^r)^U)^U) ^ (Fintype.card V) ∧ (E v).Coprime b ∧
        (C v * E v).divisors.card = ∏ w, (C w).divisors.card) ∧
      ∀ v w, v ≠ w → (E v).Coprime (E w) := by
  classical
  let A (v w : V) (p : ↥D.primeFactors) :=
    q (v,w,p) ^ (C w).factorization p.val
  let B (v w : V) := ∏ p, A v w p
  have div (v w) : (B v w).divisors.card = (C w).divisors.card := by
    have rel : ∀ p ∈ (univ : Finset ↥D.primeFactors), ∀ s ∈ (univ : Finset ↥D.primeFactors),
        p ≠ s → (A v w p).Coprime (A v w s) := by
      intro p _ s _ neq
      have diff : q (v,w,p) ≠ q (v,w,s) := by
        intro he
        exact neq (congrArg (fun z => z.2.2) (inj he))
      exact (((Nat.coprime_primes (prime _).1 (prime _).1).2 diff).pow_left _).pow_right _
    unfold B
    rw [counts_prod rel, divisors_on (pc w).ne' (Nat.primeFactors_mono (dd w) pd.ne')]
    simp only [A,Nat.divisors_prime_pow (prime _).1,card_map,card_range]
    exact prod_attach D.primeFactors (fun p => (C w).factorization p + 1)
  have cp (v w u z : V) (h : (v,w) ≠ (u,z)) : (B v w).Coprime (B u z) := by
    refine Nat.Coprime.prod_left fun p _ => Nat.Coprime.prod_right fun s _ => ?_
    have diff : q (v,w,p) ≠ q (u,z,s) := fun he =>
      h (congrArg (fun a => (a.1,a.2.1)) (inj he))
    exact (((Nat.coprime_primes (prime _).1 (prime _).1).2 diff).pow_left _).pow_right _
  let E := fun v => ∏ w ∈ univ.erase v, B v w
  refine ⟨E,?_,?_⟩
  · intro v
    have pe : (E v).Coprime b :=
      Nat.Coprime.prod_left fun w _ => Nat.Coprime.prod_left fun p _ =>
        (((prime (v,w,p)).1.coprime_iff_not_dvd.mpr (prime (v,w,p)).2.1).pow_left _)
    refine ⟨?_,?_,pe,?_⟩
    · exact prod_pos fun w _ => prod_pos fun p _ => pow_pos (prime (v,w,p)).1.pos _
    · have hu : 0 < (2:ℕ)^r := by positivity
      have lb (w : V) : B v w ≤ ((2^r)^U)^U := by
        have per (p : ↥D.primeFactors) : A v w p ≤ (2^r)^U := by
          unfold A
          exact (Nat.pow_le_pow_left (prime (v,w,p)).2.2 _).trans
            (Nat.pow_le_pow_right hu (level_bound (pc w)
              ((Nat.le_of_dvd pd (dd w)).trans du) (Nat.prime_of_mem_primeFactors p.property)))
        exact (prod_le_pow_card univ _ _ (fun p _ => per p)).trans
          (Nat.pow_le_pow_right (by positivity) (by simpa using support_bound pd du))
      exact (prod_le_pow_card (univ.erase v) _ _ (fun w _ => lb w)).trans
        (Nat.pow_le_pow_right (by positivity) (card_le_univ _))
    · have rel : ∀ w ∈ univ.erase v, ∀ z ∈ univ.erase v,
          w ≠ z → (B v w).Coprime (B v z) :=
        fun w _ z _ ne => cp _ _ _ _ (by simpa using ne)
      rw [(pe.of_dvd_right (dvd_trans (dd v) db)).symm.card_divisors_mul]
      unfold E
      rw [counts_prod rel]
      simp_rw [div]
      exact mul_prod_erase univ (fun w => (C w).divisors.card) (mem_univ v)
  · intro v u vu
    exact Nat.Coprime.prod_left fun w _ => Nat.Coprime.prod_right fun z _ =>
      cp v w u z (fun h => vu (congrArg Prod.fst h))

end Symmetry93

/-! ## 9. Congruences of both signs -/

namespace Symmetry93
open Finset

theorem crt {I : Type} (s : Finset I) (modu a : I → ℕ)
    (pos : ∀ i ∈ s, 0 < modu i)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (modu i).Coprime (modu j)) :
    ∃ r < ∏ i ∈ s, modu i, ∀ i ∈ s, r ≡ a i [MOD modu i] := by
  have pp : Set.Pairwise (↑s : Set I) (fun i j => (modu i).Coprime (modu j)) :=
    fun i hi j hj => cop i hi j hj
  have p0 : ∀ i ∈ s, modu i ≠ 0 := fun i hi => (pos i hi).ne'
  exact ⟨(Nat.chineseRemainderOfFinset a modu s p0 pp).val,
    Nat.chineseRemainderOfFinset_lt_prod a modu p0 pp,
    (Nat.chineseRemainderOfFinset a modu s p0 pp).property⟩

theorem crt2 {d e : ℕ} (pd : 0 < d) (pe : 0 < e) (cop : d.Coprime e) (a b : ℕ) :
    ∃ r < d*e, r ≡ a [MOD d] ∧ r ≡ b [MOD e] :=
  ⟨(Nat.chineseRemainder cop a b).val,
    Nat.chineseRemainder_lt_mul cop a b pd.ne' pe.ne',
    (Nat.chineseRemainder cop a b).property⟩

lemma prod_dvd_of_all {I : Type} {s : Finset I} {f : I → ℕ} {b : ℕ}
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (all : ∀ i ∈ s, f i ∣ b) : (∏ i ∈ s, f i) ∣ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have rel : (f i).Coprime (∏ j ∈ s, f j) := Nat.Coprime.prod_right fun j hj =>
      cop i (mem_insert_self ..) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [prod_insert hi]
    exact rel.mul_dvd_of_dvd_of_dvd (all i (mem_insert_self ..))
      (ih (fun j hj k hk => cop j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
          (fun j hj => all j (mem_insert_of_mem hj)))

lemma mod_linear {a b c d n : ℕ} (h : a ≡ b [MOD d]) (hd : n ∣ c*d) :
    a*c ≡ b*c [MOD n] := by
  rw [mul_comm a c,mul_comm b c]
  exact (h.mul_left' c).of_dvd hd

/-- On the indicated interval, each function preserves and reflects every
congruence. Both signs of a unit-slope linear function meet this condition. -/
def UnitSlope {V : Type} (N : ℕ) (F : V → ℕ → ℕ) : Prop :=
  ∀ v i j, i ≤ N → j ≤ N → ∀ d, F v i ≡ F v j [MOD d] ↔ i ≡ j [MOD d]

theorem UnitSlope.residue {V : Type} {N : ℕ} {F : V → ℕ → ℕ}
    (s : UnitSlope N F) (v : V) {d : ℕ} (pd : 0 < d) (hd : d ≤ N) (a : ℕ) :
    ∃ i < d, F v i ≡ a [MOD d] := by
  let f : Fin d → Fin d := fun r => ⟨F v r.val % d,Nat.mod_lt _ pd⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : F v i.val ≡ F v j.val [MOD d] := congrArg Fin.val e
    have h := (s v _ _ (i.isLt.le.trans hd) (j.isLt.le.trans hd) d).1 eq
    exact Fin.ext (h.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective inj) ⟨a%d,Nat.mod_lt _ pd⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

theorem UnitSlope.inj {V : Type} {N : ℕ} {F : V → ℕ → ℕ}
    (s : UnitSlope N F) (v : V) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (e : F v i = F v j) : i=j :=
  ((s v i j hi hj (N+1)).1 (by rw [e])).eq_of_lt_of_lt (by omega) (by omega)

end Symmetry93

/-! ## 10. Removing remaining common factors -/

namespace Symmetry93
open Finset

variable {V : Type} [Fintype V] {N M a P : ℕ} {F : V → ℕ → ℕ} {C : V → ℕ}

lemma short_add {M a w : ℕ} (ha : a < M) (hw : w < M) : a+M*w < M*M := by
  calc
    _ < M + M*w := Nat.add_lt_add_right ha _
    _ = M*(w+1) := by ring
    _ ≤ M*M := Nat.mul_le_mul_left _ hw

lemma mod_add_multiple (a M w : ℕ) : a+M*w ≡ a [MOD M] := by
  simp [Nat.ModEq, Nat.add_mod]

lemma avoid_single (sl : UnitSlope N F) (ha : a < M) (hm : M*M ≤ N)
    (hc : ∀ v, (F v a).gcd M=C v)
    (sm : ∀ p : ℕ, p.Prime → p ≤ P → ∀ v, ¬ p ∣ C v)
    (crowd : Fintype.card V ≤ P) (p : ℕ) (hp : p ∈ M.primeFactors) :
    ∃ r < p, ∀ v, ¬ C v * p ∣ F v (a+M*r) := by
  classical
  obtain ⟨pr,pm,mm⟩ := Nat.mem_primeFactors.mp hp
  have mpos := Nat.pos_of_ne_zero mm
  have pl := Nat.le_of_dvd mpos pm
  have within (i : ℕ) (hi : i < p) : a+M*i ≤ N :=
    (short_add ha (hi.trans_le pl)).le.trans hm
  have base : a ≤ N := le_trans (Nat.le_add_right _ _) (within 0 pr.pos)
  have same (v : V) (i : ℕ) (hi : i < p) : (F v (a+M*i)).gcd M=C v := by
    rw [← hc v]
    exact ((sl v _ _ (within i hi) base M).2 (mod_add_multiple _ _ _)).gcd_eq
  by_cases little : p ≤ P
  · refine ⟨0,pr.pos,fun v dv => ?_⟩
    apply sm p pr little v
    rw [← same v 0 pr.pos]
    exact Nat.dvd_gcd (dvd_trans (dvd_mul_left p _) dv) pm
  let bad := fun v => (range p).filter (fun i => C v * p ∣ F v (a+M*i))
  have one (v : V) : (bad v).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,di⟩ := mem_filter.mp hi
    obtain ⟨hj,dj⟩ := mem_filter.mp hj
    have ip := mem_range.mp hi
    have jp := mem_range.mp hj
    have cM : C v ∣ M := by rw [←hc]; exact Nat.gcd_dvd_right _ _
    have pos := Nat.pos_of_dvd_of_pos cM mpos
    have free : p.Coprime (M / C v) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro dv
      have cp : C v*p ∣ M := by
        simpa only [Nat.mul_div_cancel' cM] using Nat.mul_dvd_mul_left (C v) dv
      have big : C v*p ∣ C v := by
        have g := Nat.dvd_gcd di cp
        rwa [same v i ip] at g
      exact (lt_mul_of_one_lt_right pos pr.one_lt).not_ge (Nat.le_of_dvd pos big)
    have eq : F v (a+M*i) ≡ F v (a+M*j) [MOD C v*p] :=
      (Nat.modEq_zero_iff_dvd.2 di).trans (Nat.modEq_zero_iff_dvd.2 dj).symm
    have lin := ((sl v _ _ (within i ip) (within j jp) _).1 eq).add_left_cancel' a
    have both : C v * (M/C v * i) ≡ C v * (M/C v * j) [MOD C v*p] := by
      simpa only [←mul_assoc,Nat.mul_div_cancel' cM] using lin
    have small := Nat.ModEq.mul_left_cancel' pos.ne' both
    exact (Nat.ModEq.cancel_left_of_coprime free.gcd_eq_one small).eq_of_lt_of_lt ip jp
  by_contra! all
  have sub : range p ⊆ univ.biUnion bad := by
    intro i hi
    obtain ⟨v,hv⟩ := all i (mem_range.mp hi)
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨hi,hv⟩⟩
  apply little
  calc
    _ = #(range p) := by simp
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v : V, (1:ℕ) := sum_le_sum fun v _ => one v
    _ ≤ _ := by simpa using crowd

/-- One extra digit at each prime leaves all the residuals coprime to the
common modulus. No local density estimates are used here. -/
theorem lift_all (sl : UnitSlope N F) (ha : a < M) (hm : M*M ≤ N)
    (hc : ∀ v, (F v a).gcd M=C v)
    (sm : ∀ p : ℕ, p.Prime → p ≤ P → ∀ v, ¬ p ∣ C v)
    (crowd : Fintype.card V ≤ P) :
    ∃ u < M*M, ∀ s ≤ N, s ≡ u [MOD M*M] → ∀ v,
      C v ∣ F v s ∧ (F v s / C v).Coprime M := by
  have hM : 0 < M := by omega
  have mm : M ≤ N := (Nat.le_mul_of_pos_right _ hM).trans hm
  have aux := avoid_single sl ha hm hc sm crowd
  choose! r rp clean using aux
  have cop : ∀ p ∈ M.primeFactors, ∀ q ∈ M.primeFactors, p ≠ q → p.Coprime q :=
    fun p hp q hq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr
  obtain ⟨b,hb,br⟩ := crt M.primeFactors id r (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) cop
  have bM : b < M := hb.trans_le (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M))
  refine ⟨a+M*b,short_add ha bM,?_⟩
  intro s sn sb v
  have sa := (sb.of_dvd (dvd_mul_right M M)).trans (mod_add_multiple a M b)
  have g : (F v s).gcd M = C v :=
    ((sl v s a sn (ha.le.trans mm) M).2 sa).gcd_eq.trans (hc v)
  have cd : C v ∣ M := by rw [←g]; exact Nat.gcd_dvd_right _ _
  have dv : C v ∣ F v s := by rw [←g];exact Nat.gcd_dvd_left _ _
  refine ⟨dv,Nat.coprime_of_dvd fun p pr hf pm => ?_⟩
  have mem := Nat.mem_primeFactors.mpr ⟨pr,pm,hM.ne'⟩
  have rr := (rp p mem).trans_le (Nat.le_of_dvd hM pm)
  have h : s ≡ a+M*r p [MOD C v*p] := by
    apply (sb.of_dvd (Nat.mul_dvd_mul cd pm)).trans
    exact (((br p mem).mul_left' M).of_dvd (Nat.mul_dvd_mul cd (dvd_refl p))).add_left a
  have num := (sl v _ _ sn ((short_add ha rr).le.trans hm) _).2 h
  apply clean p mem v
  apply (num.dvd_iff (dvd_refl _)).mp
  simpa only [Nat.mul_div_cancel' dv] using Nat.mul_dvd_mul_left (C v) hf

end Symmetry93

/-! ## 11. The progressions of residuals -/

namespace Symmetry93
open Finset

theorem progressions {V : Type} [Fintype V] {N M a W P B : ℕ} {F : V → ℕ → ℕ}
    (sl : UnitSlope N F) (ha : a < M) (pw : 0 < W) (room : M*M*W ≤ N)
    (hp : ∀ v s, s ≤ N → 0 < F v s ∧ F v s ≤ B*B)
    (C : V → ℕ) (hc : ∀ v, (F v a).gcd M=C v)
    (sm : ∀ p : ℕ, p.Prime → p ≤ P → ∀ v, ¬ p ∣ C v)
    (div : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ M)
    (crowd : Fintype.card V ≤ P) :
    ∃ (s : ℕ → ℕ) (R : V → ℕ → ℕ),
      (∀ i < W, s i ≤ N) ∧ (∀ v, Sparse W P B (R v)) ∧
      (∀ v i, i < W → C v * R v i = F v (s i)) ∧
      (∀ v i, i < W → (C v).Coprime (R v i)) ∧
      (∀ v i j, i < W → j < W → R v i=R v j → i=j) := by
  have hm : M*M ≤ N := (Nat.le_mul_of_pos_right _ pw).trans room
  have pos : 0 < M := by omega
  obtain ⟨u,hu,hg⟩ := lift_all sl ha hm hc sm crowd
  let s := fun i => u+M*M*i
  let R := fun v i => F v (s i)/C v
  have sn (i) (hi : i < W) : s i ≤ N := by
    calc
      _ ≤ M*M+M*M*i := Nat.add_le_add_right hu.le _
      _ = M*M*(i+1) := by ring
      _ ≤ M*M*W := Nat.mul_le_mul_left _ hi
      _ ≤ N := room
  have pr (v i) (hi : i < W) : C v ∣ F v (s i) ∧ (R v i).Coprime M :=
    hg _ (sn i hi) (mod_add_multiple u _ i) v
  have raw (v i) (hi : i < W) : C v * R v i = F v (s i) :=
    Nat.mul_div_cancel' (pr v i hi).1
  have cm (v) : C v ∣ M := by rw [←hc];exact Nat.gcd_dvd_right _ _
  refine ⟨s,R,sn,?_,raw,?_,?_⟩
  · intro v
    constructor
    · intro i hi
      exact Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (pr v i hi).1) (hp v _ (sn i hi)).1
    · intro i hi p pp pl d
      exact (pp.coprime_iff_not_dvd.mp ((pr v i hi).2.of_dvd_left d)) (div p pp pl)
    · intro i hi
      exact (Nat.div_le_self _ _).trans (hp v _ (sn i hi)).2
    · intro i hi j hj d di dj
      have left : d ∣ F v (s i) := by rw [←raw v i hi];exact dvd_mul_of_dvd_right di _
      have right : d ∣ F v (s j) := by rw [←raw v j hj];exact dvd_mul_of_dvd_right dj _
      have mod := (sl v _ _ (sn i hi) (sn j hj) d).1
        ((Nat.modEq_zero_iff_dvd.2 left).trans (Nat.modEq_zero_iff_dvd.2 right).symm)
      have dc := (pr v i hi).2.of_dvd_left di
      exact Nat.ModEq.cancel_left_of_coprime (dc.mul_right dc).gcd_eq_one
        (Nat.ModEq.add_left_cancel' u mod)
  · intro v i hi
    exact ((pr v i hi).2.of_dvd_right (cm v)).symm
  · intro v i j hi hj eq
    have h : F v (s i) = F v (s j) := by rw [←raw v i hi,←raw v j hj,eq]
    have a0 : M*M*i=M*M*j := Nat.add_left_cancel (sl.inj v (sn i hi) (sn j hj) h)
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < M*M) a0

theorem grid_of_progression {m t n M a W P B : ℕ} {g : Edge m → Fin t × Fin t}
    (F : Vertex m → ℕ → ℕ) (sl : UnitSlope n F) (ha : a < M)
    (pw : 0 < W) (room : M*M*W ≤ n)
    (hp : ∀ v s, s ≤ n → 0 < F v s ∧ F v s ≤ B*B)
    (C : Vertex m → ℕ) (hc : ∀ v, (F v a).gcd M=C v)
    (sm : ∀ p : ℕ, p.Prime → p ≤ P → ∀ v, ¬ p ∣ C v)
    (div : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ M)
    (crowd : 2*m ≤ P)
    (D : Edge m → ℕ) (pd : ∀ e, 0 < D e)
    (dp : ∀ e b, D e ∣ C (endpoint e b))
    (base : ℕ)
    (scale : ∀ e b, (C (endpoint e b) / D e).divisors.card * (D e).divisors.card =
      base * 2^(t-(atSide (g e) b).val))
    (pair : ∀ e : Edge m, ∀ i ≤ n,
      F (false,e.1) i + F (true,e.2) i = D e * (2*n) ∧
      F (false,e.1) i < F (true,e.2) i) : Nonempty (Grid g n W P B) := by
  obtain ⟨s,R,sn,sp,raw,cop,inj⟩ := progressions sl ha pw room hp C hc sm div
    (by simpa [Vertex] using crowd)
  have pos (v) : 0 < C v := by
    rw [←hc]
    exact Nat.gcd_pos_of_pos_right _ (by omega)
  refine ⟨⟨C,R,D,base,pd,pos,dp,scale,sp,cop,inj,?_⟩⟩
  intro e i hi
  dsimp
  rw [raw _ _ hi,raw _ _ hi]
  exact pair e _ (sn i hi)

end Symmetry93

/-! ## 12. Adding the private prime powers -/

namespace Symmetry93
open Finset

/-- All primes common to two different forms are excluded when choosing
the private factors. -/
def Separated {V : Type} (n b : ℕ) (F : V → ℕ → ℕ) : Prop :=
  ∀ v w, v ≠ w → ∀ s ≤ n, ∀ p : ℕ, p.Prime → p ∣ F v s → p ∣ F w s → p ∣ b

lemma private_gcd {f D e r : ℕ} (de : e ∣ f) (cd : e.Coprime D) (cr : r.Coprime f) :
    f.gcd (D*(e*r)) = f.gcd D*e := by
  rw [←mul_assoc,Nat.gcd_comm,cr.gcd_mul_right_cancel,Nat.gcd_comm]
  obtain ⟨k,rfl⟩ := de
  rw [mul_comm D e,Nat.gcd_mul_left,cd.gcd_mul_left_cancel,mul_comm]

theorem extend_factors {V : Type} [Fintype V] [DecidableEq V] {n D a b : ℕ}
    {F : V → ℕ → ℕ} (sl : UnitSlope n F) (sep : Separated n b F)
    (ha : a < D) (db : D ∣ b) {C : V → ℕ} (hc : ∀ v, (F v a).gcd D = C v)
    (E : V → ℕ) (ep : ∀ v, 0 < E v) (ec : ∀ v, (E v).Coprime b)
    (rel : ∀ v w, v ≠ w → (E v).Coprime (E w))
    (fit : D * (∏ v, E v) ≤ n) :
    ∃ u < D * (∏ v, E v), ∀ v, (F v u).gcd (D * (∏ v, E v)) = C v * E v := by
  have pd : 0 < D := by omega
  have pt : 0 < ∏ v, E v := prod_pos (fun v _ => ep v)
  have dn := (Nat.le_mul_of_pos_right _ pt).trans fit
  have ev (v) : E v ∣ ∏ w, E w := dvd_prod_of_mem _ (mem_univ v)
  have en (v) : E v ≤ n :=
    (Nat.le_of_dvd pt (ev v)).trans ((Nat.le_mul_of_pos_left _ pd).trans fit)
  choose z hz zr using fun v => sl.residue v (ep v) (en v) 0
  obtain ⟨w,_,hw⟩ := crt univ E z (fun v _ => ep v) (fun v _ j _ => rel v j)
  have dt : D.Coprime (∏ v, E v) :=
    Nat.Coprime.prod_right fun v _ => ((ec v).of_dvd_right db).symm
  obtain ⟨u,hu,ud,ut⟩ := crt2 pd pt dt a w
  have un := hu.le.trans fit
  have du (v) : E v ∣ F v u := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((sl v u (z v) un ((hz v).le.trans (en v)) (E v)).2
      ((ut.of_dvd (ev v)).trans (hw v (mem_univ v)))).trans (zr v)
  refine ⟨u,hu,fun v => ?_⟩
  have cr : (∏ j ∈ univ.erase v, E j).Coprime (F v u) := by
    apply Nat.Coprime.prod_left
    intro j hj
    apply Nat.coprime_of_dvd
    intro p pp pe pf
    exact (pp.coprime_iff_not_dvd.mp ((ec j).of_dvd_left pe))
      (sep j v (mem_erase.mp hj).1 u un p pp (dvd_trans pe (du j)) pf)
  have gd := ((sl v u a un (ha.le.trans dn) D).2 ud).gcd_eq
  rw [←mul_prod_erase univ E (mem_univ v),private_gcd (du v) ((ec v).of_dvd_right db) cr,
    gd,hc]

end Symmetry93

/-! ## 13. From local exponents to a grid -/

namespace Symmetry93
open Finset

/-- What must be arranged at each edge before adding the private factors. -/
def Corrected (c d count : ℕ) : Prop :=
  d ∣ c ∧ ∃ S : Finset ℕ, S.card = count ∧ S ⊆ d.primeFactors ∧
    (∀ p ∈ S, c.factorization p = 5 ∧ d.factorization p = 2) ∧
    (∀ p ∈ d.primeFactors, p ∉ S → c.factorization p = d.factorization p)

def modulusExp (r U m : ℕ) : ℕ := U + r*U*U*(2*m)*(2*m)

theorem grid_with_corrections {m t n D a b A U r x W P B : ℕ}
    {g : Edge m → Fin t × Fin t}
    (F : Vertex m → ℕ → ℕ) (sl : UnitSlope n F) (sep : Separated n b F)
    (ha : a < D) (db : D ∣ b) (du : D ≤ 2^U) (pb : 0 < b) (ba : b ≤ 2^A)
    (px : 0 < x) (xr : 2*x ≤ 2^r) (supply : r*(A+2*m*(2*m*U)) ≤ x)
    (pw : 0 < W) (room : 2^(2*modulusExp r U m)*W ≤ n)
    (hp : ∀ v s, s ≤ n → 0 < F v s ∧ F v s ≤ B*B)
    (C : Vertex m → ℕ) (hc : ∀ v, (F v a).gcd D=C v)
    (sm : ∀ p : ℕ, p.Prime → p ≤ P → ∀ v, ¬ p ∣ C v)
    (div : ∀ p : ℕ, p.Prime → p ≤ P → p ∣ D)
    (crowd : 2*m ≤ P)
    (d : Edge m → ℕ) (pd : ∀ e, 0 < d e)
    (corr : ∀ e z, Corrected (C (endpoint e z)) (d e) (t-(atSide (g e) z).val))
    (pair : ∀ e : Edge m, ∀ i ≤ n,
      F (false,e.1) i + F (true,e.2) i = d e * (2*n) ∧
      F (false,e.1) i < F (true,e.2) i) : Nonempty (Grid g n W P B) := by
  have pos : 0 < D := by omega
  have pc (v) : 0 < C v := by rw [←hc];exact Nat.gcd_pos_of_pos_right _ pos
  have dd (v) : C v ∣ D := by rw [←hc];exact Nat.gcd_dvd_right _ _
  have sz : Fintype.card (Vertex m × Vertex m × ↥D.primeFactors) ≤ 2*m*(2*m*U) := by
    simp only [Vertex,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (support_bound pos du))
  obtain ⟨q,inj,pr⟩ := prime_supply pb ba px xr
    ((Nat.mul_le_mul_left r (Nat.add_le_add_left sz A)).trans supply)
  obtain ⟨E,ec,rel⟩ := copy_weights C pos du pc dd db q inj pr
  let M := D * ∏ v, E v
  have mp : 0 < M := Nat.mul_pos pos (prod_pos fun v _ => (ec v).1)
  have mc : M ≤ 2^modulusExp r U m := by
    have ub := prod_le_pow_card (univ : Finset (Vertex m)) E _ (fun v _ => (ec v).2.1)
    rw [modulusExp,pow_add]
    simp only [card_univ,Vertex,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,←pow_mul] at ub
    exact Nat.mul_le_mul du ub
  have mf : M*M*W ≤ n := by
    rw [two_mul,pow_add] at room
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul mc mc)).trans room
  have mn : M ≤ n := (Nat.le_mul_of_pos_right _ mp).trans
    ((Nat.le_mul_of_pos_right _ pw).trans mf)
  obtain ⟨u,hu,hg⟩ := extend_factors sl sep ha db hc E
    (fun v => (ec v).1) (fun v => (ec v).2.2.1) rel mn
  refine grid_of_progression F sl hu pw mf hp (fun v => C v * E v) hg ?_ ?_
    crowd d pd ?_ (∏ v, (C v).divisors.card) ?_ pair
  · intro p pp pl v h
    exact (pp.dvd_mul.mp h).elim (sm p pp pl v) (fun he =>
      pp.coprime_iff_not_dvd.mp ((ec v).2.2.1.of_dvd_left he) (dvd_trans (div p pp pl) db))
  · exact fun p pp pl => dvd_mul_of_dvd_left (div p pp pl) _
  · exact fun e z => dvd_mul_of_dvd_left (corr e z).1 _
  · intro e z
    let v := endpoint e z
    obtain ⟨dv,S,cs,hs,ac,off⟩ := corr e z
    have cu := ((ec v).2.2.1.of_dvd_right (dvd_trans (dd v) db)).symm
    exact (divide_coprime (pc v) cu dv hs ac off).trans
      (congrArg₂ (· * ·) (ec v).2.2.2 (congrArg ((2:ℕ)^·) cs))

end Symmetry93

/-! ## 14. The additive linear forms -/

namespace Symmetry93
open Finset

variable {m n T P : ℕ}

def row (i : Fin m) := i.val*m+1
def col (j : Fin m) := 3*(m*m)+j.val+1
def coeff (e : Edge m) := row e.1+col e.2
def den (T : ℕ) (e : Edge m) := coeff e*T+1
def forms (m n T : ℕ) (v : Vertex m) (s : ℕ) :=
  if v.1 then (col v.2*T+1)*(2*n)-s else row v.2*T*(2*n)+s

lemma row_le (i : Fin m) : row i ≤ m*m := by
  have h := Nat.mul_le_mul_right m i.isLt
  rw [Nat.succ_mul] at h
  unfold row
  have := i.isLt
  omega

lemma row_lt_col (i j : Fin m) : row i < col j := by
  have h := row_le i
  unfold col
  omega

lemma row_inj : Function.Injective (@row m) := by
  intro i j h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt)
    (Nat.add_right_cancel h))

lemma col_inj : Function.Injective (@col m) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel h))

lemma coeff_inj : Function.Injective (@coeff m) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have eq : i.val*m+j.val = k.val*m+l.val := by
    simp only [coeff,row,col] at h
    omega
  have hl := congrArg (· % m) eq
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt l.isLt] at hl
  have hj : j=l := Fin.ext hl
  subst l
  exact Prod.ext (row_inj (Nat.add_right_cancel h)) rfl

lemma coeff_bound (size : 4*(m*m)+m+2 ≤ P) (e : Edge m) :
    0 < coeff e ∧ coeff e ≤ P := by
  have h := row_le e.1
  unfold coeff col
  omega

lemma den_pos (T : ℕ) (e : Edge m) : 0 < den T e := Nat.succ_pos _

lemma sub_valid (j : Fin m) {s : ℕ} (hs : s ≤ n) : s ≤ (col j*T+1)*(2*n) := by
  rw [Nat.succ_mul]
  omega

theorem forms_slope (m n T : ℕ) : UnitSlope n (forms m n T) := by
  rintro ⟨b,k⟩ i j hi hj d
  cases b
  · exact ⟨Nat.ModEq.add_left_cancel' _,Nat.ModEq.add_left _⟩
  · simp only [forms,if_true]
    have vi := sub_valid (T:=T) k hi
    have vj := sub_valid (T:=T) k hj
    refine ⟨fun h => ?_,Nat.ModEq.sub_left vi vj⟩
    have hh := Nat.ModEq.sub_left (Nat.sub_le _ _) (Nat.sub_le _ _) h
    rwa [Nat.sub_sub_self vi,Nat.sub_sub_self vj] at hh

theorem forms_pair (pn : 0 < n) (pt : 0 < T) (e : Edge m) (s : ℕ) (hs : s ≤ n) :
    forms m n T (false,e.1) s + forms m n T (true,e.2) s = den T e * (2*n) ∧
    forms m n T (false,e.1) s < forms m n T (true,e.2) s := by
  simp only [forms,Bool.false_eq_true,if_false,if_true,den,coeff]
  constructor
  · rw [add_assoc,Nat.add_sub_of_le (sub_valid e.2 hs)]
    ring
  · have h := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (row_lt_col e.1 e.2) pt) (by omega : 0 < 2*n)
    rw [Nat.succ_mul (col e.2*T)]
    omega

theorem forms_bounds (pn : 0 < n) (pt : 0 < T)
    (size : 4*(m*m)+m+2 ≤ P) (v : Vertex m) (s : ℕ) (hs : s ≤ n) :
    0 < forms m n T v s ∧ forms m n T v s ≤ (P*T+1)*(2*n) := by
  obtain ⟨b,i⟩ := v
  have cc := (coeff_bound size (i,i)).2
  simp only [coeff] at cc
  have h := Nat.mul_le_mul_right (2*n) (Nat.mul_le_mul_right T cc)
  rw [add_mul,add_mul] at h
  have pc : 0 < row i * T * (2*n) := by unfold row;positivity
  rw [Nat.succ_mul (P*T)]
  cases b <;> simp only [forms,Bool.false_eq_true,if_false,if_true]
  · omega
  · rw [Nat.succ_mul]
    omega

end Symmetry93

/-! ## 15. Separating vertices and denominators -/

namespace Symmetry93
open Finset

variable {m n D T P p : ℕ}

lemma den_rough (ft : P.factorial ∣ T) (e : Edge m) (pp : p.Prime)
    (dp : p ∣ den T e) : P < p := by
  by_contra! h
  have hT := dvd_trans (pp.dvd_factorial.mpr h) ft
  exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hT (coeff e))).mpr dp)

lemma den_coprime (size : 4*(m*m)+m+2 ≤ P) (ft : P.factorial ∣ T)
    (e f : Edge m) (ne : e ≠ f) : (den T e).Coprime (den T f) := by
  apply Nat.coprime_of_dvd
  intro p pp de df
  have pl := den_rough ft e pp de
  have cp : p.Coprime T := pp.coprime_iff_not_dvd.mpr fun h =>
    pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h (coeff e))).mpr de)
  have h := (Nat.modEq_zero_iff_dvd.mpr de).trans (Nat.modEq_zero_iff_dvd.mpr df).symm
  have hc := Nat.ModEq.cancel_right_of_coprime cp.gcd_eq_one (Nat.ModEq.add_right_cancel' 1 h)
  exact ne (coeff_inj (hc.eq_of_lt_of_lt ((coeff_bound size e).2.trans_lt pl)
    ((coeff_bound size f).2.trans_lt pl)))

lemma forms_separated (pn : 0 < n) (pt : 0 < T) (size : 4*(m*m)+m+2 ≤ P)
    (fd : P.factorial ∣ D) (dd : ∀ e : Edge m, den T e ∣ D) :
    Separated n (D*T*(2*n)) (forms m n T) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ ne s hs p pp pi pj
  by_contra bad
  have pd : ¬p ∣ D := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have pl : P < p := lt_of_not_ge fun h => pd (dvd_trans (pp.dvd_factorial.mpr h) fd)
  have pt' := pp.coprime_iff_not_dvd.mpr bad
  have ct : p.Coprime T := pt'.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have cn : p.Coprime (2*n) := pt'.of_dvd_right (dvd_mul_left _ _)
  have same := (Nat.modEq_zero_iff_dvd.mpr pi).trans (Nat.modEq_zero_iff_dvd.mpr pj).symm
  have lip (k : Fin m) : row k < p ∧ col k < p := by
    have hh := (coeff_bound size (k,k)).2.trans_lt pl
    simp only [coeff] at hh
    omega
  have cross (k l : Fin m) (hk : p ∣ forms m n T (false,k) s)
      (hl : p ∣ forms m n T (true,l) s) : False := by
    have h := dvd_add hk hl
    rw [(forms_pair pn pt (k,l) s hs).1] at h
    exact bad (dvd_trans h (mul_dvd_mul (dvd_mul_of_dvd_left (dd (k,l)) T) (dvd_refl _)))
  cases a <;> cases b
  · have h := Nat.ModEq.add_right_cancel' s same
    have c := Nat.ModEq.cancel_right_of_coprime ct.gcd_eq_one
      (Nat.ModEq.cancel_right_of_coprime cn.gcd_eq_one h)
    exact ne (Prod.ext rfl (row_inj (c.eq_of_lt_of_lt (lip i).1 (lip j).1)))
  · exact cross i j pi pj
  · exact cross j i pj pi
  · have h := same.add_right s
    simp only [forms,if_true,Nat.sub_add_cancel (sub_valid (T:=T) i hs),
      Nat.sub_add_cancel (sub_valid (T:=T) j hs)] at h
    have c := Nat.ModEq.cancel_right_of_coprime ct.gcd_eq_one
      (Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_right_of_coprime cn.gcd_eq_one h))
    exact ne (Prod.ext rfl (col_inj (c.eq_of_lt_of_lt (lip i).2 (lip j).2)))

end Symmetry93

/-! ## 16. Avoiding small primes -/

namespace Symmetry93
open Finset

/-- Even at 2 the two forbidden residues 0 and 2n do not exhaust the field. -/
theorem small_residue (n P : ℕ) :
    ∃ z : ℕ, ∀ p : ℕ, p.Prime → p ≤ P → ¬ z ≡ 0 [MOD p] ∧ ¬ z ≡ 2*n [MOD p] := by
  let r := fun p => if (1 : ℕ) ≡ 2*n [MOD p] then (2:ℕ) else 1
  let S := P.factorial.primeFactors
  have pr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨z,_,hz⟩ := crt S id r (fun p hp => (pr p hp).pos)
    (fun p hp q hq => (Nat.coprime_primes (pr p hp) (pr q hq)).mpr)
  refine ⟨z,fun p pp pl => ?_⟩
  have h : z ≡ r p [MOD p] := hz p
    (Nat.mem_primeFactors.mpr ⟨pp,pp.dvd_factorial.mpr pl,(Nat.factorial_pos P).ne'⟩)
  have a : ¬ (1:ℕ) ≡ 0 [MOD p] := fun h => pp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h)
  unfold r at h
  split at h
  next eq =>
    have two : ¬ p ∣ 2 := fun h =>
      a (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h _)))
    have lt : 2 < p := lt_of_le_of_ne pp.two_le (by rintro rfl;exact two (dvd_refl _))
    exact ⟨fun e => two (Nat.modEq_zero_iff_dvd.mp (h.symm.trans e)), fun e =>
      (by decide : (2:ℕ) ≠ 1) (((h.symm.trans e).trans eq.symm).eq_of_lt_of_lt lt pp.one_lt)⟩
  next ne => exact ⟨fun e => a (h.symm.trans e),fun e => ne (h.symm.trans e)⟩

lemma forms_small {m n T P z s : ℕ} (ft : P.factorial ∣ T) (hs : s ≤ n)
    (uz : s ≡ z [MOD P.factorial])
    (ok : ∀ p : ℕ, p.Prime → p ≤ P → ¬ z ≡ 0 [MOD p] ∧ ¬ z ≡ 2*n [MOD p])
    (p : ℕ) (pp : p.Prime) (pl : p ≤ P) (v : Vertex m) : ¬ p ∣ forms m n T v s := by
  have pf := pp.dvd_factorial.mpr pl
  have sz := uz.of_dvd pf
  have pt := dvd_trans pf ft
  obtain ⟨b,i⟩ := v
  intro hv
  cases b
  · have h := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pt (row i)) (2*n))).mpr hv
    exact (ok p pp pl).1 (sz.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  · have h := (Nat.modEq_zero_iff_dvd.mpr hv).add_right s
    simp only [forms,if_true,Nat.sub_add_cancel (sub_valid (T:=T) i hs),zero_add] at h
    have ht := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right pt (col i))).add_right 1
    have hc := ht.mul_right (2*n)
    rw [zero_add,one_mul] at hc
    exact (ok p pp pl).2 (sz.symm.trans (h.symm.trans hc))

end Symmetry93

/-! ## 17. Prescribing square factors -/

namespace Symmetry93
open Finset

abbrev Slot (t : ℕ) := Bool × Fin t
abbrev Index (m t : ℕ) := Edge m × Slot t

def tuneExp (r P m t : ℕ) := 1+(P*P+r*3*(m*m*(2*t)))

variable {p c d n m t T P r A x : ℕ}

/-- A distinct prime for each potential unit of correction at each end
of each edge. The modulus for an edge will have three additional digits
at these primes. -/
structure Bank (q : Index m t → ℕ) (n P r T : ℕ) : Prop where
  inj : Function.Injective q
  pr : ∀ i, (q i).Prime
  big : ∀ i, P < q i
  avoid : ∀ i, ¬ q i ∣ 2*n
  small : ∀ i, q i ≤ 2^r
  ft : P.factorial ∣ T
  pt : 0 < T
  sizeT : T ≤ 2^tuneExp r P m t
  pin : ∀ i, (den T i.1).factorization (q i) = 2

lemma exact_two (pd : 0 < d) (pp : p.Prime) (h : d ≡ p^2 [MOD p^3]) :
    d.factorization p = 2 := by
  have d2 : p^2 ∣ d := (h.dvd_iff (pow_dvd_pow p (by decide : 2 ≤ 3))).mpr (dvd_refl _)
  have nd3 : ¬ p^3 ∣ d := fun hd => (by decide : ¬ 3 ≤ (2:ℕ))
    ((Nat.pow_dvd_pow_iff_le_right pp.one_lt).mp ((h.dvd_iff (dvd_refl _)).mp hd))
  rw [pp.pow_dvd_iff_le_factorization pd.ne'] at d2 nd3
  omega

lemma digit_choice (pp : p.Prime) (hc : 0 < c) (cp : c < p) :
    ∃ a : ℕ, c*a+1 ≡ p^2 [MOD p^3] := by
  have lt := Nat.one_lt_pow (by decide : (3:ℕ) ≠ 0) pp.one_lt
  have cop := (Nat.coprime_of_lt_prime hc.ne' cp pp).symm.pow_right 3
  obtain ⟨w,_,hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop lt
  have e : c*w ≡ 1 [MOD p^3] := hw.trans (Nat.mod_eq_of_lt lt).symm
  refine ⟨w*(p^2-1),?_⟩
  have j := (e.mul_right (p^2-1)).add_right 1
  rw [mul_assoc,one_mul,Nat.sub_add_cancel (Nat.one_lt_pow (by decide) pp.one_lt).le] at j
  exact j

lemma fact_pow (P : ℕ) : P.factorial ≤ 2^(P*P) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow P).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem bank_exists (pn : 0 < n) (size : 4*(m*m)+m+2 ≤ P)
    (ba : 2*n*P.factorial ≤ 2^A)
    (px : 0 < x) (xr : 2*x ≤ 2^r) (supply : r*(A+m*m*(2*t)) ≤ x) :
    ∃ (T : ℕ) (q : Index m t → ℕ), Bank q n P r T := by
  have sz : Fintype.card (Index m t) = m*m*(2*t) := by simp [Index,Edge,Slot]
  have pf := Nat.factorial_pos P
  have pb : 0 < 2*n*P.factorial := by positivity
  obtain ⟨q,inj,pr⟩ := prime_supply (I:=Index m t) pb ba px xr (by rwa [sz])
  have big (i) : P < q i := lt_of_not_ge fun h =>
    (pr i).2.1 (dvd_mul_of_dvd_right ((pr i).1.dvd_factorial.mpr h) _)
  let pow3 := fun i => q i ^ 3
  have pos (i) : 0 < pow3 i := pow_pos (pr i).1.pos _
  have cp (i j) (ne : i ≠ j) : (pow3 i).Coprime (pow3 j) := by
    exact (((Nat.coprime_primes (pr i).1 (pr j).1).mpr (inj.ne ne)).pow_left 3).pow_right 3
  choose a ha using fun i => digit_choice (pr i).1 (coeff_bound size i.1).1
    ((coeff_bound size i.1).2.trans_lt (big i))
  obtain ⟨u,_,hu⟩ := crt univ pow3 a (fun i _ => pos i) (fun i _ j _ => cp i j)
  let H := ∏ i, pow3 i
  have ph : 0 < H := prod_pos (fun i _ => pos i)
  have fh : P.factorial.Coprime H := Nat.Coprime.prod_right fun i _ =>
    (((pr i).1.coprime_iff_not_dvd.mpr fun h =>
      (pr i).2.1 (dvd_mul_of_dvd_right h _)).symm.pow_right 3)
  obtain ⟨z,hz,zd,zh⟩ := crt2 pf ph fh 0 u
  let T := z+P.factorial*H
  have tz : T ≡ z [MOD P.factorial*H] := by
    change (z+P.factorial*H) % (P.factorial*H) = z % (P.factorial*H)
    exact Nat.add_mod_right _ _
  refine ⟨T,q,inj,fun i => (pr i).1,big,fun i h =>
    (pr i).2.1 (dvd_mul_of_dvd_left h _),fun i => (pr i).2.2,?_,?_,?_,?_⟩
  · exact Nat.modEq_zero_iff_dvd.mp ((tz.of_dvd (dvd_mul_right _ _)).trans zd)
  · unfold T
    positivity
  · have bu : H ≤ 2^(r*3*(m*m*(2*t))) := by
      have h := prod_le_pow_card univ pow3 ((2^r)^3)
        (fun i _ => Nat.pow_le_pow_left (pr i).2.2 _)
      rw [card_univ,sz,←pow_mul,←pow_mul,←mul_assoc r 3] at h
      exact h
    rw [tuneExp,pow_add,pow_one,pow_add]
    have h := Nat.mul_le_mul (fact_pow P) bu
    unfold T
    omega
  · intro i
    have tm := ((tz.of_dvd (dvd_mul_left _ _)).trans zh).of_dvd
      (dvd_prod_of_mem pow3 (mem_univ i))
    exact exact_two (den_pos _ _) (pr i).1
      ((((tm.trans (hu i (mem_univ i))).mul_left (coeff i.1)).add_right 1).trans (ha i))

end Symmetry93

/-! ## 18. Coprime blocks and their sizes -/

namespace Symmetry93
open Finset

variable {m t n P T r : ℕ} {q : Index m t → ℕ}

def extra (q : Index m t → ℕ) (e : Edge m) := ∏ i : Slot t, q (e,i) ^ 3
def block (q : Index m t → ℕ) (T : ℕ) (e : Edge m) := den T e * extra q e
def modulus (q : Index m t → ℕ) (P T : ℕ) := P.factorial * ∏ e, block q T e

def denomExp (r P m t : ℕ) := P + tuneExp r P m t + 1
def totalExp (r P m t : ℕ) := P*P + (denomExp r P m t + r*3*(2*t))*(m*m)

namespace Bank
variable (h : Bank q n P r T)
include h

lemma extra_pos (e : Edge m) : 0 < extra q e :=
  prod_pos fun i _ => pow_pos (h.pr (e,i)).pos _

lemma block_pos (e : Edge m) : 0 < block q T e :=
  Nat.mul_pos (den_pos _ _) (h.extra_pos e)

lemma modulus_pos : 0 < modulus q P T :=
  Nat.mul_pos (Nat.factorial_pos P) (prod_pos fun e _ => h.block_pos e)

lemma three_coprime (e : Edge m) (i j : Slot t) (ne : i ≠ j) :
    (q (e,i)^3).Coprime (q (e,j)^3) :=
  (((Nat.coprime_primes (h.pr _) (h.pr _)).mpr
    (h.inj.ne (by simpa using ne))).pow_left 3).pow_right 3

lemma extra_level (e : Edge m) (i : Slot t) : (extra q e).factorization (q (e,i)) = 3 := by
  have cp : (q (e,i)^3).Coprime (∏ j ∈ univ.erase i, q (e,j)^3) :=
    Nat.Coprime.prod_right fun j hj => h.three_coprime e i j (mem_erase.mp hj).1.symm
  have pp := h.pr (e,i)
  have mem := (Nat.mem_primeFactorsList (pow_pos pp.pos 3).ne').mpr
    ⟨pp,dvd_pow_self _ (by decide)⟩
  unfold extra
  rw [←mul_prod_erase univ _ (mem_univ i),Nat.factorization_eq_of_coprime_left cp mem,
    Nat.factorization_pow_self pp]

lemma slot_dvd (e : Edge m) (i : Slot t) : q (e,i) ∣ den T e := by
  rw [(h.pr _).dvd_iff_one_le_factorization (den_pos _ _).ne',h.pin (e,i)]
  decide

lemma extra_from (e : Edge m) {p : ℕ} (pp : p.Prime) (dp : p ∣ extra q e) :
    ∃ i : Slot t, p = q (e,i) := by
  obtain ⟨i,_,hi⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff
    (fun i : Slot t => q (e,i)^3)).mp dp
  exact ⟨i,((h.pr _).dvd_iff_eq pp.ne_one).mp (pp.dvd_of_dvd_pow hi) |>.symm⟩

lemma in_den (e : Edge m) {p : ℕ} (pp : p.Prime) (dp : p ∣ block q T e) : p ∣ den T e := by
  rcases pp.dvd_mul.mp dp with a|b
  · exact a
  obtain ⟨i,rfl⟩ := h.extra_from e pp b
  exact h.slot_dvd e i

lemma cop_fact (e : Edge m) : (block q T e).Coprime P.factorial :=
  Nat.coprime_of_dvd fun _ pp dp hpf =>
    (den_rough h.ft e pp (h.in_den e pp dp)).not_ge (pp.dvd_factorial.mp hpf)

lemma pairwise (size : 4*(m*m)+m+2 ≤ P) (e f : Edge m) (ne : e ≠ f) :
    (block q T e).Coprime (block q T f) :=
  Nat.coprime_of_dvd fun _ pp dp ep => pp.coprime_iff_not_dvd.mp
    ((den_coprime size h.ft e f ne).of_dvd_left (h.in_den e pp dp)) (h.in_den f pp ep)

lemma den_cap (size : 4*(m*m)+m+2 ≤ P) (e : Edge m) :
    den T e ≤ 2^denomExp r P m t := by
  have hb := Nat.mul_le_mul ((coeff_bound size e).2.trans Nat.lt_two_pow_self.le) h.sizeT
  rw [denomExp,pow_succ,pow_add,den]
  have : 0 < 2^P * 2^tuneExp r P m t := by positivity
  omega

lemma modulus_cap (size : 4*(m*m)+m+2 ≤ P) : modulus q P T ≤ 2^totalExp r P m t := by
  have per (e : Edge m) : block q T e ≤ 2^(denomExp r P m t + r*3*(2*t)) := by
    have bu := prod_le_pow_card (univ : Finset (Slot t)) (fun i => q (e,i)^3) ((2^r)^3)
      (fun i _ => Nat.pow_le_pow_left (h.small _) _)
    have sz : #(univ : Finset (Slot t)) = 2*t := by simp [Slot]
    rw [sz,←pow_mul,←pow_mul,←mul_assoc r 3] at bu
    rw [pow_add]
    exact Nat.mul_le_mul (h.den_cap size e) bu
  have tot := prod_le_pow_card univ (block q T) _ (fun e _ => per e)
  have sz : #(univ : Finset (Edge m)) = m*m := by simp [Edge]
  rw [sz,←pow_mul] at tot
  rw [totalExp,pow_add]
  exact Nat.mul_le_mul (fact_pow P) tot

end Bank

lemma block_dvd (q : Index m t → ℕ) (P T : ℕ) (e : Edge m) :
    block q T e ∣ modulus q P T := dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ e)) _

lemma den_dvd (q : Index m t → ℕ) (P T : ℕ) (e : Edge m) :
    den T e ∣ modulus q P T := dvd_trans (dvd_mul_right _ _) (block_dvd q P T e)

end Symmetry93

/-! ## 19. Choosing the three extra digits -/

namespace Symmetry93
open Finset

variable {m t n P T r : ℕ} {q : Index m t → ℕ}

def marked (cut : Fin t) (b : Bool) (i : Slot t) : Prop :=
  i.1 = b ∧ cut ≤ i.2

def Digits (q : Index m t → ℕ) (e : Edge m) (b : Bool) (cut : Fin t) (u : ℕ) : Prop :=
  ∀ i : Slot t, (marked cut b i → q (e,i)^3 ∣ u) ∧
    (q (e,i) ∣ u → marked cut b i)

def digit (n : ℕ) (g : Fin t × Fin t) (b : Bool) (i : Slot t) : ℕ :=
  if atSide g i.1 ≤ i.2 then (if b = i.1 then 0 else 2*n) else n

lemma digit_sum (n : ℕ) (g : Fin t × Fin t) (i : Slot t) :
    digit n g false i + digit n g true i = 2*n := by
  obtain ⟨b,k⟩ := i
  cases b <;> simp only [digit] <;> split <;> (try simp) <;> omega

lemma digit_ok (h : Bank q n P r T) (e : Edge m) (g : Fin t × Fin t) (b : Bool)
    {u : ℕ} (cong : ∀ i, u ≡ digit n g b i [MOD q (e,i)^3]) :
    Digits q e b (atSide g b) u := by
  intro i
  have eq := cong i
  have av := h.avoid (e,i)
  constructor
  · rintro ⟨ib,le⟩
    rw [digit,ib,if_pos le,if_pos rfl] at eq
    exact Nat.modEq_zero_iff_dvd.mp eq
  · intro dvd
    have j := (eq.dvd_iff (dvd_pow_self _ (by decide))).mp dvd
    unfold digit at j
    split at j
    next hi =>
      split at j
      next bi => exact ⟨bi.symm,by rwa [bi]⟩
      next => exact (av j).elim
    next => exact (av (dvd_mul_of_dvd_right j _)).elim

/-- Choose the two residues together so that the sum is exactly 2n.
Only one side can be active at any given prime. -/
theorem digit_pair (h : Bank q n P r T) (e : Edge m) (g : Fin t × Fin t)
    (fit : extra q e ≤ n) :
    ∃ u : Bool → ℕ, u false + u true = 2*n ∧
      ∀ b, Digits q e b (atSide g b) (u b) := by
  obtain ⟨z,hz,ez⟩ := crt univ (fun i => q (e,i)^3) (digit n g false)
    (fun i _ => pow_pos (h.pr _).pos _) (fun i _ j _ => h.three_coprime e i j)
  have zn : z ≤ n := hz.le.trans fit
  let u := fun b : Bool => if b then 2*n-z else z
  have su : u false + u true = 2*n := Nat.add_sub_of_le (by omega : z ≤ 2*n)
  refine ⟨u,su,?_⟩
  intro b
  apply digit_ok h
  intro i
  have cl : u false ≡ digit n g false i [MOD q (e,i)^3] := ez i (mem_univ i)
  cases b
  · exact cl
  · apply cl.add_left_cancel
    rw [su,digit_sum]

def marks (q : Index m t → ℕ) (e : Edge m) (b : Bool) (cut : Fin t) : Finset ℕ :=
  (Ici cut).image (fun k => q (e,b,k))

lemma marks_card (h : Bank q n P r T) (e : Edge m) (b : Bool) (cut : Fin t) :
    (marks q e b cut).card = t-cut.val := by
  have inj : Function.Injective (fun k => q (e,b,k)) := by
    intro i j eq
    simpa using h.inj eq
  rw [marks,card_image_of_injective _ inj,Fin.card_Ici]

end Symmetry93

/-! ## 20. The exact exponents after cancellation -/

namespace Symmetry93
open Finset

variable {m t n P T r : ℕ} {q : Index m t → ℕ}

lemma block_factorization (h : Bank q n P r T) (size : 4*(m*m)+m+2 ≤ P) (e : Edge m)
    {p : ℕ} (pp : p.Prime) (dp : p ∣ den T e) :
    (modulus q P T).factorization p = (block q T e).factorization p := by
  have cp : (block q T e).Coprime (P.factorial * ∏ f ∈ univ.erase e, block q T f) :=
    (h.cop_fact e).mul_right (Nat.Coprime.prod_right fun f hf =>
      h.pairwise size e f (mem_erase.mp hf).1.symm)
  have mem := (Nat.mem_primeFactorsList (h.block_pos e).ne').mpr
    ⟨pp,dvd_mul_of_dvd_left dp (extra q e)⟩
  rw [modulus,←mul_prod_erase univ (block q T) (mem_univ e),mul_left_comm,
    Nat.factorization_eq_of_coprime_left cp mem]

lemma level_at_den (h : Bank q n P r T) (size : 4*(m*m)+m+2 ≤ P) (e : Edge m)
    {f u p : ℕ} (pf : 0 < f) (eq : f ≡ den T e * u [MOD block q T e])
    (pp : p.Prime) (dp : p ∣ den T e) :
    (f.gcd (modulus q P T)).factorization p =
      (den T e).factorization p + (u.gcd (extra q e)).factorization p := by
  have he : (f.gcd (modulus q P T)).factorization p = (f.gcd (block q T e)).factorization p := by
    rw [Nat.factorization_gcd pf.ne' h.modulus_pos.ne',
      Nat.factorization_gcd pf.ne' (h.block_pos e).ne',Finsupp.inf_apply,
      Finsupp.inf_apply,block_factorization h size e pp dp]
  rw [he,eq.gcd_eq,block,Nat.gcd_mul_left,Nat.factorization_mul (den_pos _ _).ne'
    (Nat.gcd_pos_of_pos_right u (h.extra_pos e)).ne',Finsupp.add_apply]

lemma digit_level (h : Bank q n P r T) (e : Edge m) {u : ℕ} (i : Slot t)
    (du : q (e,i)^3 ∣ u) :
    (u.gcd (extra q e)).factorization (q (e,i)) = 3 := by
  have pg := (Nat.gcd_pos_of_pos_right u (h.extra_pos e)).ne'
  have dg := Nat.dvd_gcd du (dvd_prod_of_mem (fun j => q (e,j)^3) (mem_univ i))
  have lo := ((h.pr _).pow_dvd_iff_le_factorization pg).mp dg
  have hi := (Nat.factorization_le_iff_dvd pg (h.extra_pos e).ne').mpr (Nat.gcd_dvd_right _ _)
  exact le_antisymm ((Finsupp.le_def.mp hi _).trans (h.extra_level e i).le) lo

theorem corrections_at_edge (h : Bank q n P r T) (size : 4*(m*m)+m+2 ≤ P) (e : Edge m)
    {f u : ℕ} (pf : 0 < f) (eq : f ≡ den T e * u [MOD block q T e])
    {cut : Fin t} {b : Bool} (pay : Digits q e b cut u) :
    Corrected (f.gcd (modulus q P T)) (den T e) (t-cut.val) := by
  have df := (eq.dvd_iff (dvd_mul_right (den T e) (extra q e))).mpr (dvd_mul_right _ _)
  refine ⟨Nat.dvd_gcd df (den_dvd q P T e),marks q e b cut,marks_card h e b cut,?_,?_,?_⟩
  · intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h.pr _,h.slot_dvd e (b,k),(den_pos _ _).ne'⟩
  · intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    have du := (pay (b,k)).1 ⟨rfl,mem_Ici.mp hk⟩
    have pin : (den T e).factorization (q (e,b,k)) = 2 := h.pin (e,b,k)
    rw [level_at_den h size e pf eq (h.pr _) (h.slot_dvd _ _),pin,digit_level h e _ du]
    decide
  · intro p hp absent
    obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
    have ng : ¬ p ∣ u.gcd (extra q e) := by
      intro d
      obtain ⟨⟨z,k⟩,rfl⟩ := h.extra_from e pp (dvd_trans d (Nat.gcd_dvd_right _ _))
      have hi := (pay (z,k)).2 (dvd_trans d (Nat.gcd_dvd_left _ _))
      have zz : z=b := hi.1
      subst z
      exact absent (mem_image.mpr ⟨k,mem_Ici.mpr hi.2,rfl⟩)
    rw [level_at_den h size e pf eq pp dp,Nat.factorization_eq_zero_of_not_dvd ng,add_zero]

end Symmetry93

/-! ## 21. Simultaneous placement by CRT -/

namespace Symmetry93
open Finset

variable {m t n P T r : ℕ} {q : Index m t → ℕ}

/-- The residue for one end of an edge forces the residue for its partner. -/
lemma both_ends (pn : 0 < n) (pt : 0 < T) (e : Edge m) {a : ℕ} (ha : a ≤ n)
    {u : Bool → ℕ} (sum : u false + u true = 2*n)
    (eq : forms m n T (false,e.1) a ≡ den T e * u false [MOD block q T e])
    (b : Bool) :
    forms m n T (endpoint e b) a ≡ den T e * u b [MOD block q T e] := by
  cases b
  · exact eq
  · change forms m n T (true,e.2) a ≡ _ [MOD _]
    apply eq.add_left_cancel
    rw [(forms_pair pn pt e a ha).1,←mul_add,sum]

theorem place (pn : 0 < n) (h : Bank q n P r T) (size : 4*(m*m)+m+2 ≤ P)
    (fit : modulus q P T ≤ n) (g : Edge m → Fin t × Fin t) :
    ∃ a < modulus q P T,
      (∀ p : ℕ, p.Prime → p ≤ P → ∀ v, ¬p ∣ (forms m n T v a).gcd (modulus q P T)) ∧
      (∀ e b, Corrected ((forms m n T (endpoint e b) a).gcd (modulus q P T))
        (den T e) (t-(atSide (g e) b).val)) := by
  have sl := forms_slope m n T
  have cap (e) := (Nat.le_of_dvd h.modulus_pos (block_dvd q P T e)).trans fit
  have ext (e) : extra q e ≤ n :=
    (Nat.le_mul_of_pos_left _ (den_pos T e)).trans (cap e)
  choose u su digits using fun e => digit_pair h e (g e) (ext e)
  choose y hy ey using fun e => sl.residue (false,e.1) (h.block_pos e) (cap e)
    (den T e * u e false)
  obtain ⟨w,_,hw⟩ := crt univ (block q T) y (fun e _ => h.block_pos e)
    (fun e _ f _ => h.pairwise size e f)
  have rel : P.factorial.Coprime (∏ e, block q T e) :=
    Nat.Coprime.prod_right fun e _ => (h.cop_fact e).symm
  obtain ⟨z,hz⟩ := small_residue n P
  obtain ⟨a,ha,az,aw⟩ := crt2 (Nat.factorial_pos P) (prod_pos fun e _ => h.block_pos e) rel z w
  have an := ha.le.trans fit
  refine ⟨a,ha,?_,?_⟩
  · intro p pp pl v dp
    exact forms_small h.ft an az hz p pp pl v (dvd_trans dp (Nat.gcd_dvd_left _ _))
  · intro e b
    have ay := (aw.of_dvd (dvd_prod_of_mem (block q T) (mem_univ e))).trans (hw e (mem_univ e))
    have eq := ((sl (false,e.1) a (y e) an ((hy e).le.trans (cap e)) _).2 ay).trans (ey e)
    exact corrections_at_edge h size e (forms_bounds pn h.pt size (endpoint e b) a an).1
      (both_ends pn h.pt e an (su e) eq b) (digits e b)

end Symmetry93

/-! ## 22. A finite criterion for many pairs -/

namespace Symmetry93
open Finset OMA.S_oeis_a093493

/-- A finite sufficient condition for having more than a given number of
symmetric pairs. The parameters controlling prime supply, the CRT length,
and the count of discarded arguments are separated here. -/
theorem finite_criterion {n goal W B k P t m r x A : ℕ}
    (pn : 0 < n) (ht : 1 ≤ t) (hm : m=2*t*(t*t))
    (size : 4*(m*m)+m+2 ≤ P) (crowd : 2*m ≤ P)
    (px : 0 < x) (xr : 2*x ≤ 2^r)
    (first : r*(A+m*m*(2*t)) ≤ x)
    (second : r*(A+2*m*(2*m*totalExp r P m t)) ≤ x)
    (bh : 2*n*2^(P*P) ≤ 2^A)
    (bh' : 2^totalExp r P m t * 2^tuneExp r P m t * (2*n) ≤ 2^A)
    (pw : 0 < W) (room : 2^(2*modulusExp r (totalExp r P m t) m)*W ≤ n)
    (terms : 2^denomExp r P m t * (2*n) ≤ B*B)
    (hk : B < 2^k)
    (margin : (2*m)*(W/P+B+2*(W*k+B)/2^t)+m*m*goal < W) : goal < a n := by
  obtain ⟨g,guess⟩ := guessing_array ht hm
  obtain ⟨T,q,h⟩ := bank_exists pn size
    ((Nat.mul_le_mul_left _ (fact_pow P)).trans bh) px xr first
  let D := modulus q P T
  let b := D*T*(2*n)
  have pd := h.modulus_pos
  have du := h.modulus_cap size
  have bd : D ∣ b := dvd_mul_of_dvd_left (dvd_mul_right D T) _
  have pb : 0 < b := Nat.mul_pos (Nat.mul_pos pd h.pt) (by omega)
  have ba := (Nat.mul_le_mul_right (2*n) (Nat.mul_le_mul du h.sizeT)).trans bh'
  have fit : D ≤ n := by
    have e : totalExp r P m t ≤ 2*modulusExp r (totalExp r P m t) m := by
      unfold modulusExp
      omega
    exact du.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) e).trans
      ((Nat.le_mul_of_pos_right _ pw).trans room))
  obtain ⟨z,hz,sm,corr⟩ := place pn h size fit g
  let C := fun v => (forms m n T v z).gcd D
  have fd : P.factorial ∣ D := dvd_mul_right _ _
  have sep := forms_separated pn h.pt size fd (den_dvd q P T)
  have bound (v s) (hs : s ≤ n) : 0 < forms m n T v s ∧ forms m n T v s ≤ B*B := by
    have j := forms_bounds pn h.pt size v s hs
    have cap : P*T+1 ≤ 2^denomExp r P m t := by
      have ub := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=P)).le h.sizeT
      have : 0 < 2^P * 2^tuneExp r P m t := by positivity
      rw [denomExp,pow_succ,pow_add]
      omega
    exact ⟨j.1,j.2.trans ((Nat.mul_le_mul_right _ cap).trans terms)⟩
  obtain ⟨G⟩ := grid_with_corrections (g:=g) (forms m n T) (forms_slope m n T)
    sep hz bd du pb ba px xr second pw room bound C (fun _ => rfl) sm
    (fun p pp pl => dvd_trans (pp.dvd_factorial.mpr pl) fd)
    crowd (den T) (den_pos T) corr (forms_pair pn h.pt)
  exact G.many guess (by omega) k hk goal margin

end Symmetry93

/-! ## 23. The polynomial bound -/

namespace Symmetry93
open Filter

/-- This single polynomial majorizes all costs that must be negligible
compared with the logarithm of the center. -/
def cost (r P m t goal : ℕ) :=
  33*r + m*m*(2*t) + 2*m*(2*m*totalExp r P m t) +
  P*P + totalExp r P m t + tuneExp r P m t +
  2*modulusExp r (totalExp r P m t) m + denomExp r P m t +
  9 + 16*m + 8*(m*m*goal)

def letters (u : ℕ) := 4*(u+2)
def rows (t : ℕ) := 2*t*(t*t)
def cutoff (m : ℕ) := 4*(m*m)+16*m+2
def bits (u : ℕ) := 2*u+1

def expense (goal u : ℕ) :=
  cost (bits u) (cutoff (rows (letters u))) (rows (letters u)) (letters u) goal

def PowerBound (f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ u : ℕ, 2 ≤ u → f u ≤ u^d

namespace PowerBound
variable {f g : ℕ → ℕ}

lemma const (c : ℕ) : PowerBound (fun _ => c) :=
  ⟨c,fun _ hu => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hu _)⟩

lemma arg : PowerBound (fun u => u) := ⟨1,fun u _ => (pow_one u).ge⟩

lemma mul (a : PowerBound f) (b : PowerBound g) : PowerBound (fun u => f u * g u) := by
  obtain ⟨d,hd⟩ := a
  obtain ⟨e,he⟩ := b
  refine ⟨d+e,fun u h => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hd u h) (he u h)

lemma add (a : PowerBound f) (b : PowerBound g) : PowerBound (fun u => f u + g u) := by
  obtain ⟨d,hd⟩ := a
  obtain ⟨e,he⟩ := b
  refine ⟨d+e+1,fun u h => ?_⟩
  have pu : 0 < u := by omega
  have left := (hd u h).trans (Nat.pow_le_pow_right pu (by omega : d ≤ d+e))
  have right := (he u h).trans (Nat.pow_le_pow_right pu (by omega : e ≤ d+e))
  rw [pow_succ]
  exact le_trans (by omega : f u + g u ≤ u^(d+e)*2) (Nat.mul_le_mul_left _ h)

theorem threshold (h : PowerBound f) : ∃ v, ∀ u ≥ v, f u ≤ 2^u := by
  obtain ⟨d,hd⟩ := h
  have asymp := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) d
    (by norm_num : (1:ℝ) < 2)).eventuallyLE
  obtain ⟨v,hv⟩ := eventually_atTop.mp asymp
  refine ⟨v+2,fun u hu => (hd u (by omega)).trans ?_⟩
  have he := hv u (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (u:ℝ)^d by positivity),
    abs_of_nonneg (show 0 ≤ (2:ℝ)^u by positivity)] at he
  exact_mod_cast he

end PowerBound

open PowerBound in
theorem expense_bound (goal : ℕ) : PowerBound (expense goal) := by
  have t : PowerBound letters := (const 4).mul (arg.add (const 2))
  have m : PowerBound (fun u => rows (letters u)) := ((const 2).mul t).mul (t.mul t)
  have p : PowerBound (fun u => cutoff (rows (letters u))) :=
    (((const 4).mul (m.mul m)).add ((const 16).mul m)).add (const 2)
  have r : PowerBound bits := ((const 2).mul arg).add (const 1)
  have edge := (m.mul m).mul ((const 2).mul t)
  have tune := (const 1).add ((p.mul p).add ((r.mul (const 3)).mul edge))
  have den := (p.add tune).add (const 1)
  have total := (p.mul p).add
    ((den.add ((r.mul (const 3)).mul ((const 2).mul t))).mul (m.mul m))
  have v := (const 2).mul m
  have big := total.add ((((r.mul total).mul total).mul v).mul v)
  have c := (((const 33).mul r).add edge).add (v.mul (v.mul total))
  have d := (((c.add (p.mul p)).add total).add tune).add ((const 2).mul big)
  exact ((((d.add den).add (const 9)).add ((const 16).mul m)).add
    ((const 8).mul ((m.mul m).mul (const goal))))

end Symmetry93

/-! ## 24. Bounding discarded inputs -/

namespace Symmetry93

lemma quotient_cost {r a b W : ℕ} (pb : 0 < b) (h : r*a ≤ b*W) :
    r*(a/b) ≤ W := by
  apply Nat.le_of_mul_le_mul_left _ pb
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left r (Nat.mul_div_le a b)).trans h

lemma label_capacity {m u J : ℕ} (hj : J = 2^u) (vj : 16*m ≤ J) :
    16*m*(2*(16*J+1)) ≤ 2^letters u := by
  have pj : 0 < J := hj.symm ▸ (by positivity : 0 < 2^u)
  have he : (2:ℕ)^letters u = 256*J^4 := by
    rw [letters,mul_comm,pow_mul,pow_add,←hj]
    ring
  rw [he]
  calc
    _ ≤ J*(34*J) := Nat.mul_le_mul vj (by omega)
    _ = 34*J^2 := by ring
    _ ≤ 256*J^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pj (by decide))

lemma margin_bound {P m goal W B u J : ℕ} (hj : J = 2^u)
    (pw : 0 < W) (pp : 0 < P) (vp : 16*m ≤ P) (vj : 16*m ≤ J)
    (small : J*B ≤ W) (need : 8*(m*m*goal) ≤ W) :
    2*m*(W/P+B+2*(W*(16*J)+B)/2^letters u)+m*m*goal < W := by
  have pj : 0 < J := hj.symm ▸ (by positivity : 0 < 2^u)
  have bw := (Nat.le_mul_of_pos_left B pj).trans small
  have c₁ := quotient_cost pp (Nat.mul_le_mul_right W vp)
  have c₂ := (Nat.mul_le_mul_right B vj).trans small
  have c₃ : 16*m*(2*(W*(16*J)+B)/2^letters u) ≤ W := by
    apply quotient_cost (by positivity)
    calc
      _ ≤ 16*m*(2*(W*(16*J)+W)) := by gcongr
      _ = 16*m*(2*(16*J+1))*W := by ring
      _ ≤ _ := Nat.mul_le_mul_right W (label_capacity hj vj)
  have all :
      8*(2*m*(W/P+B+2*(W*(16*J)+B)/2^letters u)+m*m*goal) =
        16*m*(W/P)+16*m*B+16*m*(2*(W*(16*J)+B)/2^letters u)+8*(m*m*goal) := by ring
  omega

lemma supply_room {r J K : ℕ} (hr : 33*r ≤ J) (hk : K ≤ J) :
    r*(32*J+K) ≤ J*J := by
  calc
    _ ≤ r*(33*J) := Nat.mul_le_mul_left r (by omega)
    _ = 33*r*J := by ring
    _ ≤ _ := Nat.mul_le_mul_right J hr

end Symmetry93

/-! ## 25. The logarithmic scale -/

namespace Symmetry93
open OMA.S_oeis_a093493

/-- L measures one eighth of the logarithm of n. The retained interval
has length (2^L)^7 and the divisor sums only go up to (2^L)^5. -/
theorem scale_bound {n goal u L J m t P r : ℕ}
    (low : 2^(L*8) ≤ n) (high : 2*n ≤ 2^(L*8+9))
    (hj : J=2^u) (jl : J ≤ L) (lj : L < 2*J)
    (ht : t=letters u) (hm : m=rows t) (hp : P=cutoff m) (hr : r=bits u)
    (cheap : cost r P m t goal ≤ J) : goal < a n := by
  let Z := 2^L
  have pn : 0 < n := lt_of_lt_of_le (by positivity) low
  have pj : 0 < J := hj.symm ▸ (by positivity : 0 < 2^u)
  have pz : 0 < Z := by unfold Z;positivity
  have jz : J ≤ Z := jl.trans Nat.lt_two_pow_self.le
  have jw : J ≤ Z^7 := jz.trans ((pow_one Z).ge.trans (Nat.pow_le_pow_right pz (by decide)))
  have xcap : 2*(J*J) ≤ 2^r := by
    rw [hj,hr,bits,pow_succ,two_mul u,pow_add,mul_comm _ 2]
  have pp : 0 < P := by rw [hp,cutoff];omega
  have vp : 16*m ≤ P := by rw [hp,cutoff];omega
  have ps : 4*(m*m)+m+2 ≤ P := by rw [hp,cutoff];omega
  unfold cost at cheap
  have rr : 33*r ≤ J := by omega
  have small : J*Z^5 ≤ Z^7 := by
    calc
      _ ≤ Z*Z^5 := Nat.mul_le_mul_right _ jz
      _ = Z^6 := by ring
      _ ≤ _ := Nat.pow_le_pow_right pz (by decide)
  refine finite_criterion (W:=Z^7) (B:=Z^5) (k:=16*J) (A:=32*J)
    pn (by rw [ht,letters];omega) hm ps (by omega)
    (Nat.mul_pos pj pj) xcap (supply_room rr (by omega)) (supply_room rr (by omega))
    ?_ ?_ (by positivity) ?_ ?_ ?_ ?_
  · refine (Nat.mul_le_mul_right _ high).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.mul_le_mul_left _ high).trans ?_
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_trans _ low
    unfold Z
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.mul_le_mul_left _ high).trans ?_
    unfold Z
    rw [←pow_add,←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold Z
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · rw [ht]
    exact margin_bound hj (by positivity) pp vp (by omega) small (by omega)

end Symmetry93

/-! ## 26. Divergence and finiteness -/

namespace Symmetry93
open OMA.S_oeis_a093493

/-- The number of equal-divisor radii tends to infinity along all centers. -/
theorem all_large (goal : ℕ) : ∃ N : ℕ, ∀ n ≥ N, goal < a n := by
  obtain ⟨v,hv⟩ := (expense_bound goal).threshold
  refine ⟨2^((2^v)*8),fun n hn => ?_⟩
  let L := Nat.log 2 n / 8
  let u := Nat.log 2 L
  have pn : 0 < n := lt_of_lt_of_le (by positivity) hn
  have lo : 2^v ≤ L := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)
  have pl : 0 < L := lt_of_lt_of_le (by positivity) lo
  have vu : v ≤ u := Nat.le_log_of_pow_le (by decide) lo
  have low : 2^(L*8) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_mul_le_self (Nat.log 2 n) 8)).trans (Nat.pow_log_le_self 2 pn.ne')
  have high : 2*n ≤ 2^(L*8+9) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have he : (Nat.log 2 n).succ + 1 ≤ L*8+9 := by unfold L;omega
    rw [mul_comm]
    exact (Nat.mul_le_mul_right 2 h.le).trans (by
      rw [←pow_succ]
      exact Nat.pow_le_pow_right (by decide) he)
  have lj : L < 2*2^u := by
    rw [mul_comm,←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) L
  exact scale_bound low high rfl (Nat.pow_log_le_self 2 pl.ne') lj
    rfl rfl rfl rfl (hv u vu)

theorem few_small (k : ℕ) : {n : ℕ | a n ≤ k}.Finite := by
  obtain ⟨N,hN⟩ := all_large k
  exact (Set.finite_lt_nat N).subset fun n hn => lt_of_not_ge fun h => (hN n h).not_ge hn

/-- Part (2) of Murthy's question, in the form of the original statement. -/
theorem finite_fibers (k : ℕ) : {n : ℕ | a n = k}.Finite :=
  (few_small k).subset fun _ h => le_of_eq h

theorem crossing : OMA.R_oeis_a093493_R1.H2 := fun k =>
  (few_small k).subset fun _ h => h.1

end Symmetry93

theorem OMA.solution : OMA.R_oeis_a093493_R1.H2 := Symmetry93.crossing
