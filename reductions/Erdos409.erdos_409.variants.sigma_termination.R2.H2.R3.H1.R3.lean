import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1
-- Credit: @SeokhunEom

/-!
A finite height obstruction and repeated small-prime visits.

H1 is about finite trajectories with no prime divisor up to their
length. It is uniform in the initial value and applies to segments
that need no infinite extension. A sufficiently long increasing
chain ending below a polynomial has
a quiet interval of polynomial length in which every least prime
factor exceeds the interval length. Thus H1 already forces any
increasing infinite allowed trajectory to outgrow every polynomial.

H2 is an elementary summation estimate. The weight t(p) is of order
(log p)^(1/4). It sets how many visits are required on each side.

H3 counts only visits to a prime p with r*t(p) other visits on each
side close in time and height. The window has logarithmic height
width D*r*t(p)^2. This is o(log p) for fixed D,r as p increases.
Time contributes on the same scale via i*log(x N)/N. We may choose
a cutoff K as small as a fixed positive multiple of N/log N.

The growth factor from primes above K is absorbed by exp(B).
Partitioning the visits for each smaller prime by the window width
loses at most 2*r*t(p) endpoints in each bin. The second bound in
H2 makes the total loss at most O_r(log N) + O(1/D)*log(x N).
Choosing D after B lets us absorb the last term. A logarithmic
bound for the remaining visits along a subsequence gives polynomial
returns, contradicting the uniform conclusion from H1.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3

open Filter Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma Nat Classical
open Real
variable {x : ℕ → ℕ} {i j p K N M a b c m r L W : ℕ}
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3 (strict_step gain_of_dvd)

/-- Uniform exclusion of long rough segments at any polynomial height. -/
def H1 : Prop :=
  ∀ W : ℕ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x : ℕ → ℕ,
    (∀ i ≤ L, 1 < x i ∧
      (∀ a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) ∧
      L < (x i).minFac) →
    (∀ i < L, x i < x (i+1) ∧ x (i+1)+1=σ 1 (x i)) → L^W < x L

/-- Two elementary estimates for the number of visits used on each side. -/
def H2 : Prop :=
  let t (p : ℕ) := Nat.nthRoot 4 (Nat.log 2 p) + 1
  ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 2 ≤ N →
    (∑ p ∈ N.primesLE, (t p:ℝ) / ((p:ℝ)-1)) ≤ A * log N ∧
    (∑ p ∈ N.primesLE, 1 / ((t p:ℝ) * ((p:ℝ)-1))) ≤ A

/-- Bound only visits with many earlier and later occurrences close in both time and log height. -/
def H3 : Prop :=
  ∀ x : ℕ → ℕ, 1 < x 0 → StrictMono x → (∀ i, x (i+1)+1=σ 1 (x i)) →
    (∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, 0 < D → ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ,
    ∀ J : ℕ, ∃ N ≥ J, ∃ K : ℕ, 1 < K ∧ K ≤ N ∧ (N:ℝ)/(K*log K) ≤ B ∧
    let t (p : ℕ) := Nat.nthRoot 4 (Nat.log 2 p) + 1
    let Y (i : ℕ) := log (x i) + (i:ℝ)/N * log (x N)
    let S (p : ℕ) := (range N).filter (fun i => p ∣ x i)
    let near (p i j : ℕ) := i < j ∧ Y j < Y i + D*r*(t p:ℝ)^2
    let T (p : ℕ) := (S p).filter fun i =>
      r*t p ≤ ((S p).filter fun j => near p j i).card ∧
      r*t p ≤ ((S p).filter (near p i)).card
    (∑ p ∈ K.primesLE, ((T p).card:ℝ) * ((p:ℝ)-1)⁻¹) ≤ C * log N

/-- If every step gains at least a fraction 1/M, a run of M steps at least doubles the value. -/
lemma doubling (h : 0 < M) (inc : Monotone x)
    (g : ∀ i < M, x i ≤ M * (x (i+1) - x i)) : 2 * x 0 ≤ x M := by
  have t (j : ℕ) (e : j ≤ M) : j * x 0 ≤ M * (x j - x 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      apply (Nat.add_le_add (ih (by omega)) ((inc (Nat.zero_le j)).trans (g j e))).trans
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      have g₀ : x 0 ≤ x j := inc (Nat.zero_le j)
      have g₁ : x j ≤ x (j+1) := inc (Nat.le_succ j)
      omega
  have d := Nat.le_of_mul_le_mul_left (t M le_rfl) h
  omega

/-- Below the exponential threshold, some block is quiet. -/
theorem quiet (h : 0 < M) (inc : Monotone x) (z : 1 < x 0)
    (t : M * M * L ≤ N) (b : x N < 2^M) :
    ∃ c, c + L ≤ N ∧ M * (x (c+L) - x c) < x c := by
  by_contra! k
  have f (j : ℕ) (a : j ≤ M) : 2^j ≤ x (j*M*L) := by
    induction j with
    | zero => simpa using (show 1 ≤ x 0 by omega)
    | succ j ih =>
      rw [Nat.succ_mul j, Nat.add_mul (j*M), pow_succ']
      refine (Nat.mul_le_mul_left _ (ih (by omega))).trans ?_
      let y i := x (j*M*L + i*L)
      have v : Monotone y := fun _ _ e => inc (Nat.add_le_add_left (Nat.mul_le_mul_right L e) _)
      have w : 2*y 0 ≤ y M := by
        apply doubling h v
        intro i d
        unfold y
        rw [Nat.succ_mul, ← add_assoc]
        apply k
        rw [add_assoc, ← Nat.succ_mul, ← Nat.add_mul]
        apply le_trans _ t
        have s : j*M + (i+1) ≤ M*M := by
          apply le_trans _ (Nat.mul_le_mul_right M a)
          rw [Nat.succ_mul]
          omega
        exact Nat.mul_le_mul_right _ s
      simpa only [y, zero_mul, add_zero] using w
  exact b.not_ge ((f M le_rfl).trans (inc t))

lemma fast (W : ℕ) : ∀ᶠ k : ℕ in atTop, k^W < 2^k := by
  have u := tendsto_pow_const_div_const_pow_of_one_lt W (by norm_num : 1 < (2:ℝ))
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with k h
  have e : (k:ℝ)^W < 2^k := by
    simpa only [one_mul] using (div_lt_iff₀ (by positivity : (0:ℝ)<2^k)).mp h
  exact_mod_cast e

lemma room (m : 2 ≤ M) :
    M*M*(M+1) ≤ M^4 ∧ (M+1)^4 ≤ M^8 := by
  have g : M+1 ≤ M^2 := by nlinarith
  constructor
  · simpa only [sq,show (4:ℕ)=2*2 from rfl,pow_mul,mul_assoc] using Nat.mul_le_mul_left (M*M) g
  simpa only [←pow_mul] using Nat.pow_le_pow_left g 4

/-- A quiet interval with L+1 inputs has least prime factor above L throughout. -/
lemma clean (inc : Monotone x) (pos : ∀ i ≤ N, 1 < x i)
    (st : ∀ i < N, x i < x (i+1) ∧ x (i+1)+1=σ 1 (x i)) (e : c+(L+1) ≤ N)
    (g : L * (x (c+(L+1)) - x c) < x c) (a : i ≤ L) : L < (x (c+i)).minFac := by
  have b : c+i < N := by omega
  have t := pos _ b.le
  have f := gain_of_dvd t (st _ b).1 (st _ b).2
    (Nat.minFac_prime (by omega : x (c+i) ≠ 1)).one_lt (Nat.minFac_dvd _)
  have l := inc (Nat.le_add_right c i)
  have r := inc (show c+i+1 ≤ c+(L+1) by omega)
  by_contra! h
  exact g.not_ge ((l.trans f).trans (Nat.mul_le_mul h (tsub_le_tsub r l)))

/-- The rough-block hypothesis forces a lower bound uniform over finite trajectories. -/
theorem floor_all (h : H1) (W : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ x : ℕ → ℕ,
    Monotone x → (∀ i ≤ N, 1 < x i) →
    (∀ i ≤ N, ∀ a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    (∀ i < N, x i < x (i+1) ∧ x (i+1)+1=σ 1 (x i)) → N^W < x N := by
  obtain ⟨T,t⟩ := h (8*W)
  obtain ⟨U,u⟩ := eventually_atTop.mp (fast (8*W))
  filter_upwards [eventually_ge_atTop ((T+U+2)^4)] with N b x inc pos al st
  let L := Nat.nthRoot 4 N
  have s : T+U+2 ≤ L := (Nat.le_nthRoot_iff (by decide : 4≠0)).mpr b
  have q : L^4 ≤ N := Nat.pow_nthRoot_le (.inl (by decide : 4≠0))
  have r : N < (L+1)^4 := lt_of_not_ge fun a =>
    Nat.not_succ_le_self L ((Nat.le_nthRoot_iff (by decide : 4≠0)).mpr a)
  obtain ⟨low,high⟩ := room (by omega : 2 ≤ L)
  by_contra! f
  have z : x N ≤ L^(8*W) := by
    rw [pow_mul]
    exact f.trans (Nat.pow_le_pow_left (r.le.trans high) _)
  obtain ⟨c,e,g⟩ := quiet (by omega : 0 < L) inc (pos _ (by omega))
    (low.trans q) (z.trans_lt (u L (by omega)))
  have v := t L (by omega) (fun i => x (c+i)) (fun i a =>
    ⟨pos _ (by omega),al _ (by omega),clean inc pos st e g a⟩)
    (fun i a => st (c+i) (by omega))
  exact v.not_ge ((inc (by omega)).trans z)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H1.R1.lean (via LTS Wiki)
lemma prime_sigma {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma charges {p : ℕ} (hp : p.Prime) : 0 < ((p : ℝ) - 1)⁻¹ ∧ ((p : ℝ) - 1)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
  have lo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  constructor
  · exact inv_pos.mpr (by linarith)
  · rw [←one_div, ←div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma geometric {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range (k + 1), (p : ℝ)^j) ≤ (p : ℝ)^k * (1 + ((p : ℝ) - 1)⁻¹) := by
  have lo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have one : (p : ℝ) ≠ 1 := by linarith
  have eq : (p : ℝ) * ((p : ℝ) - 1)⁻¹ = 1 + ((p : ℝ) - 1)⁻¹ := by field_simp; ring
  induction k with
  | zero => simp [hp.one_lt.le]
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith only [ih, congrArg (fun v : ℝ => (p : ℝ)^k * v) eq]

lemma product_bound {S : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ S, 0 ≤ f i)
    (t : ∀ i ∈ S, f i ≤ g i) : ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (t _ (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)) (fun j hj => t j (mem_insert_of_mem hj)))
      (prod_nonneg fun j hj => h _ (mem_insert_of_mem hj))
      ((h i (mem_insert_self _ _)).trans (t i (mem_insert_self _ _)))

theorem step_bound (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) :
    log ((σ 1 n - 1 : ℕ)) ≤ log n + ∑ p ∈ n.primeFactors, ((p : ℝ) - 1)⁻¹ := by
  have nz : n ≠ 0 := by omega
  have baseN : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n := Nat.prod_factorization_pow_eq_self nz
  have base : (∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p)) = (n : ℝ) := by exact_mod_cast baseN
  have s := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) nz
  simp only [mul_one] at s
  have sr : ((σ 1 n : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), (p : ℝ)^i := by
    exact_mod_cast s
  have prod : ((σ 1 n - 1 : ℕ) : ℝ) ≤ n*∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
    have first : (σ 1 n - 1 : ℕ) ≤ σ 1 n := Nat.sub_le ..
    calc
      _ ≤ ((σ 1 n : ℕ) : ℝ) := by exact_mod_cast first
      _ = _ := sr
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p) * (1 + ((p : ℝ) - 1)⁻¹) :=
        product_bound (by intros; positivity) (fun p h => geometric (Nat.prime_of_mem_primeFactors h) _)
      _ = _ := by rw [prod_mul_distrib, base]
  have pp : 0 < ((σ 1 n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (σ 1 n - 1 : ℕ) from (by omega : 0 < n).trans_le (strict_step hn hc).le)
  have g := log_le_log pp prod
  have nzp (p) (hp : p ∈ n.primeFactors) : 1 + ((p : ℝ) - 1)⁻¹ ≠ 0 := by
    have := (charges (Nat.prime_of_mem_primeFactors hp)).1
    positivity
  rw [log_mul (by positivity) (prod_ne_zero_iff.mpr nzp), log_prod nzp] at g
  refine g.trans (add_le_add_right ?_ _)
  apply sum_le_sum
  intro p hp
  have h := (charges (Nat.prime_of_mem_primeFactors hp)).1
  simpa using log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((p : ℝ) - 1)⁻¹ by positivity)

lemma radical_log {x : ℕ} (xp : 0 < x) :
    ∑ p ∈ x.primeFactors, log p ≤ log x := by
  rw [←log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply log_le_log (prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd xp x.prod_primeFactors_dvd)

lemma tail {x N : ℕ} (xp : 0 < x) (ng : 1 < N) :
    ∑ p ∈ x.primeFactors with N < p, ((p : ℝ) - 1)⁻¹ ≤ log x / ((N : ℝ) * log N) := by
  have nl : (0 : ℝ) < log N := log_pos (by exact_mod_cast ng)
  have pos : (0 : ℝ) < N * log N := by positivity
  apply (le_div_iff₀ pos).mpr
  rw [sum_mul]
  apply le_trans (sum_le_sum (g := fun p : ℕ => log p) ?_)
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans (radical_log xp)
  · intro p h
    have g := (mem_filter.mp h).2
    have low : (N : ℝ) ≤ (p : ℝ) - 1 := by
      have a : (N : ℝ) + 1 ≤ p := by exact_mod_cast g
      linarith
    have np : (0 : ℝ) < N := by positivity
    have logle := log_le_log (show 0 < (N : ℝ) by positivity) (show (N : ℝ) ≤ p by exact_mod_cast g.le)
    rw [mul_comm, ←div_eq_mul_inv, div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)]
    calc (N : ℝ) * log N ≤ ((p : ℝ) - 1) * log p := mul_le_mul low logle nl.le (by linarith)
         _ = _ := mul_comm ..

lemma few_before (S : Finset ℕ) (r : ℕ) :
    (S.filter fun i => (S.filter fun j => j < i).card < r).card ≤ r := by
  let A := S.filter fun i => (S.filter fun j => j < i).card < r
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card ≤ r
    simp [e]
  let m := A.max' v
  have t : A.erase m ⊆ S.filter (fun j => j < m) := by
    intro j h
    obtain ⟨q, e⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp e).1, lt_of_le_of_ne (A.le_max' _ e) q⟩
  have s := card_le_card t
  have g : m ∈ A := A.max'_mem v
  rw [card_erase_of_mem g] at s
  change A.card ≤ r
  have b := (mem_filter.mp g).2
  omega

lemma few_after (S : Finset ℕ) (r : ℕ) :
    (S.filter fun i => (S.filter fun j => i < j).card < r).card ≤ r := by
  let A := S.filter fun i => (S.filter fun j => i < j).card < r
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card ≤ r
    simp [e]
  let m := A.min' v
  have t : A.erase m ⊆ S.filter (fun j => m < j) := by
    intro j h
    obtain ⟨q, e⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp e).1, lt_of_le_of_ne (A.min'_le _ e) q.symm⟩
  have s := card_le_card t
  have g : m ∈ A := A.min'_mem v
  rw [card_erase_of_mem g] at s
  change A.card ≤ r
  have b := (mem_filter.mp g).2
  omega

theorem ends (S : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) (A : ℕ → ℕ → Prop) [DecidableRel A]
    (hit : ∀ i ∈ S, ∀ j ∈ S, i < j → f i = f j → A i j) :
    let W := S.filter fun i => r ≤ (S.filter fun j => A j i).card ∧ r ≤ (S.filter (A i)).card
    S.card ≤ W.card + (S.image f).card * (r + r) := by
  intro W
  let T (a) := S.filter fun i => f i = a
  let U (a) := (T a).filter fun i => ((T a).filter fun j => j < i).card < r
  let V (a) := (T a).filter fun i => ((T a).filter fun j => i < j).card < r
  have b (a) : (U a ∪ V a).card ≤ r + r :=
    (card_union_le _ _).trans (Nat.add_le_add (few_before _ _) (few_after _ _))
  have s : S \ W ⊆ (S.image f).biUnion (fun a => U a ∪ V a) := by
    intro i hi
    obtain ⟨v, t⟩ := mem_sdiff.mp hi
    have m : i ∈ T (f i) := mem_filter.mpr ⟨v, rfl⟩
    refine mem_biUnion.mpr ⟨f i, mem_image_of_mem _ v, ?_⟩
    rw [mem_union]
    by_contra! h
    have l : r ≤ ((T (f i)).filter fun j => j < i).card :=
      le_of_not_gt fun w => h.1 (mem_filter.mpr ⟨m, w⟩)
    have q : r ≤ ((T (f i)).filter fun j => i < j).card :=
      le_of_not_gt fun w => h.2 (mem_filter.mpr ⟨m, w⟩)
    apply t
    refine mem_filter.mpr ⟨v, l.trans (card_le_card ?_), q.trans (card_le_card ?_)⟩
    · intro j hj
      obtain ⟨s, u⟩ := mem_filter.mp hj
      obtain ⟨d, e⟩ := mem_filter.mp s
      exact mem_filter.mpr ⟨d, hit j d i v u e⟩
    intro j hj
    obtain ⟨s, u⟩ := mem_filter.mp hj
    obtain ⟨d, e⟩ := mem_filter.mp s
    exact mem_filter.mpr ⟨d, hit i v j d u e.symm⟩
  have w : (S \ W).card ≤ (S.image f).card * (r + r) := by
    apply (card_le_card s).trans
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => b i).trans ?_)
    simp
  rw [card_sdiff_of_subset (show W ⊆ S from filter_subset _ _)] at w
  omega

lemma strict_of_floor {x : ℕ → ℕ} (h0 : 1 < x 0) (step : ∀ i, x (i + 1) + 1 = σ 1 (x i))
    {C : ℕ} (bound : ∀ i, i^5 ≤ C * x i) : StrictMono x := by
  have comp (i : ℕ) : ¬(x i).Prime := by
    intro p
    have hp := prime_sigma p
    have fix (j : ℕ) : x (i + j) = x i := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc]
        exact Nat.add_right_cancel ((step _).trans (by rw [ih, hp]))
    let k := C * x i + 1
    have h := bound (i + k)
    rw [fix] at h
    exact (show C * x i < i + k by unfold k; omega).not_ge
      ((Nat.le_self_pow (by decide : 5 ≠ 0) (i + k)).trans h)
  have grow (i : ℕ) (hi : 1 < x i) : x i < x (i + 1) := by
    have h := strict_step hi (comp i)
    rw [← step] at h
    omega
  have pos (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact h0
    | succ i ih => exact ih.trans (grow i ih)
  exact strictMono_nat_of_lt_succ fun i => grow i (pos i)

/-- At most two groups of r*t visits per bin fall outside a two-sided cluster. -/
lemma bins (S : Finset ℕ) (Y : ℕ → ℝ) {H D : ℝ} (hp : 0 < H) (dp : 0 < D)
    (b : ∀ i ∈ S, 0 ≤ Y i ∧ Y i ≤ 2*H) (t r : ℕ) (tp : 0 < t) (rp : 0 < r) :
    let A (i j : ℕ) := i < j ∧ Y j < Y i + D*r*(t:ℝ)^2
    let T := S.filter fun i =>
      r*t ≤ (S.filter fun j => A j i).card ∧ r*t ≤ (S.filter (A i)).card
    (S.card : ℝ) ≤ (T.card : ℝ) + (2*r*t + (4*H/D)/t) := by
  intro A T
  let L : ℝ := D*r*(t:ℝ)^2
  have l : 0 < L := by unfold L; positivity
  let f i := ⌊Y i / L⌋₊
  have hit : ∀ i ∈ S, ∀ j ∈ S, i < j → f i = f j → A i j := by
    intro i a j _ ij e
    refine ⟨ij,?_⟩
    have w : Y j / L < (f i : ℝ) + 1 := by rw [e]; exact Nat.lt_floor_add_one _
    have q : (f i : ℝ) ≤ Y i / L := Nat.floor_le (div_nonneg (b i a).1 l.le)
    change Y j < Y i + L
    exact (div_lt_div_iff_of_pos_right l).mp (by rw [add_div,div_self l.ne']; exact w.trans_le (by linarith))
  have sub : S.image f ⊆ range (⌊2*H / L⌋₊ + 1) := by
    intro j a
    obtain ⟨i,h,rfl⟩ := mem_image.mp a
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (b i h).2 l.le)))
  have m := card_le_card sub
  rw [card_range] at m
  have w : ((S.image f).card : ℝ) ≤ 2*H/L+1 := by
    apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr m)
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have z : (S.card : ℝ) ≤ (T.card:ℝ) + ((S.image f).card:ℝ) * ((r:ℝ)*t+r*t) := by
    exact_mod_cast (ends S f (r*t) A hit)
  refine z.trans (add_le_add (le_refl _) ?_)
  apply (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (r:ℝ)*t+r*t)).trans
  exact le_of_eq (by unfold L; field_simp; ring)

/-- Bound one update using only the primes at most K and a multiplicative error. -/
lemma charge (inc : StrictMono x) (pos : ∀ i, 1 < x i)
    (st : ∀ i, x (i+1)+1=σ 1 (x i)) (t : 1 < K) (i : ℕ) :
    log (x (i+1)) ≤ (1/((K:ℝ)*log K)+1)*log (x i) +
      ∑ p ∈ K.primesLE with p ∣ x i, ((p:ℝ)-1)⁻¹ := by
  have np : ¬(x i).Prime := by
    intro q
    exact (inc (Nat.lt_succ_self i)).ne (Nat.add_right_cancel ((st i).trans (prime_sigma q))).symm
  have a := step_bound _ (pos i) np
  rw [←st,Nat.add_sub_cancel] at a
  have d := sum_filter_add_sum_filter_not (x i).primeFactors (·≤K)
    (fun p : ℕ => ((p:ℝ)-1)⁻¹)
  have v : (x i).primeFactors.filter (·≤K) = K.primesLE.filter (fun p => p ∣ x i) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
    have nz : x i ≠ 0 := by have := pos i; omega
    tauto
  simp only [not_le,v] at d
  have g := tail (Nat.zero_lt_of_lt (pos i)) t
  rw [div_eq_mul_inv] at g
  rw [←d] at a
  refine a.trans (le_trans (add_le_add (le_refl _) (add_le_add (le_refl _) g)) ?_)
  exact le_of_eq (by rw [one_div]; ring)

theorem price (inc : StrictMono x) (pos : ∀ i, 1 < x i)
    (st : ∀ i, x (i+1)+1=σ 1 (x i)) (t : 1 < K) (N : ℕ) :
    log (x N) ≤ exp ((N:ℝ)/(K*log K)) * (log (x 0) +
      ∑ p ∈ K.primesLE, (((range N).filter fun i => p ∣ x i).card:ℝ)*((p:ℝ)-1)⁻¹) := by
  let f i := ∑ p ∈ K.primesLE with p ∣ x i, ((p:ℝ)-1)⁻¹
  have e : ∑ i ∈ range N, f i =
      ∑ p ∈ K.primesLE, (((range N).filter fun i => p ∣ x i).card:ℝ)*((p:ℝ)-1)⁻¹ := by
    simp only [f,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [←sum_filter, sum_const, nsmul_eq_mul]
  rw [←e]
  clear e
  have k : 0 < log K := Real.log_pos (by exact_mod_cast t)
  induction N with
  | zero => simp
  | succ n ih =>
    have p : 0 ≤ log (x n) := log_nonneg (by exact_mod_cast (pos n).le)
    have y : 0 ≤ f n := sum_nonneg fun q h => (charges (Nat.mem_primesLE.mp (mem_filter.mp h).1).2).1.le
    have v := mul_le_mul_of_nonneg_right (add_one_le_exp (1/((K:ℝ)*log K))) p
    have r : 1≤exp (((n:ℝ)+1)/(K*log K)) := one_le_exp (by positivity)
    have u := mul_le_mul_of_nonneg_right r y
    have g := mul_le_mul_of_nonneg_left ih (exp_pos (1/((K:ℝ)*log K))).le
    rw [←mul_assoc,←exp_add,←add_div,add_comm (1:ℝ)] at g
    rw [sum_range_succ,Nat.cast_succ]
    have a : log (x (n+1)) ≤ (1/((K:ℝ)*log K)+1)*log (x n)+f n := charge inc pos st t n
    linarith only [a,v,g,u]

lemma height_range (inc : StrictMono x) (pos : ∀ i, 1 < x i) (a : i < N) :
    0 ≤ log (x i) + (i:ℝ)/N * log (x N) ∧
    log (x i) + (i:ℝ)/N * log (x N) ≤ 2 * log (x N) := by
  have q (j : ℕ) : 0 ≤ log (x j) := log_nonneg (by exact_mod_cast (pos j).le)
  have g : log (x i) ≤ log (x N) := log_le_log
    (by exact_mod_cast Nat.zero_lt_of_lt (pos i)) (by exact_mod_cast inc.monotone a.le)
  have e : (i:ℝ)/N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast a.le) (by positivity)
  have h := mul_le_mul_of_nonneg_right e (q N)
  exact ⟨add_nonneg (q i) (mul_nonneg (by positivity) (q N)), by linarith⟩

lemma all_bins {D : ℝ} (d : 0 < D) (q : 0 < r) (inc : StrictMono x) (pos : ∀ i, 1 < x i)
    (N K : ℕ) :
    let t (p : ℕ) := Nat.nthRoot 4 (Nat.log 2 p) + 1
    let Y (i : ℕ) := log (x i) + (i:ℝ)/N * log (x N)
    let S (p : ℕ) := (range N).filter (fun i => p ∣ x i)
    let near (p i j : ℕ) := i < j ∧ Y j < Y i + D*r*(t p:ℝ)^2
    let T (p : ℕ) := (S p).filter fun i =>
      r*t p ≤ ((S p).filter fun j => near p j i).card ∧
      r*t p ≤ ((S p).filter (near p i)).card
    (∑ p ∈ K.primesLE, ((S p).card:ℝ) * ((p:ℝ)-1)⁻¹) ≤
      (∑ p ∈ K.primesLE, ((T p).card:ℝ) * ((p:ℝ)-1)⁻¹) +
      2*r * (∑ p ∈ K.primesLE, (t p:ℝ) / ((p:ℝ)-1)) +
      (4*log (x N)/D) * (∑ p ∈ K.primesLE, 1 / ((t p:ℝ) * ((p:ℝ)-1))) := by
  intro t Y S near T
  have z : 0 < log (x N) := Real.log_pos (by exact_mod_cast pos N)
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h : 0 < t p := Nat.succ_pos _
  have b : ∀ i ∈ S p, 0 ≤ Y i ∧ Y i ≤ 2*log (x N) :=
    fun _ e => height_range inc pos (mem_range.mp (mem_filter.mp e).1)
  have a : ((S p).card:ℝ) ≤ ((T p).card:ℝ) +
      (2*r*t p + (4*log (x N)/D)/(t p)) := bins (S p) Y z d b (t p) r h q
  apply (mul_le_mul_of_nonneg_right a (charges (Nat.mem_primesLE.mp hp).2).1.le).trans
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- An unbounded sequence of low cluster counts gives a return below a fixed polynomial. -/
theorem resolve (num : H2) (clusters : H3) {x : ℕ → ℕ} (h0 : 1 < x 0)
    (inc : StrictMono x) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (al : ∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    ∃ W : ℕ, ∀ J : ℕ, ∃ N ≥ J, x N ≤ N^W := by
  obtain ⟨A,hA,u⟩ := num
  obtain ⟨B,_,v⟩ := clusters x h0 inc st al
  let D := 8*exp B*A
  have d : 0 < D := by unfold D; positivity
  obtain ⟨r,q,C,y⟩ := v D d
  obtain ⟨W,g⟩ := exists_nat_gt (2*exp B*(1+C+2*r*A))
  refine ⟨W,?_⟩
  intro J
  obtain ⟨N,n,K,k,j,w,b⟩ := y (max J (x 0))
  have n₀ := (le_max_right J (x 0)).trans n
  have ng := h0.trans_le n₀
  have p : 0 < log N := Real.log_pos (by exact_mod_cast ng)
  have pos (i) : 1 < x i := h0.trans_le (inc.monotone (Nat.zero_le i))
  have x₀ : 0 < (x 0:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h0
  have c : log (x 0) ≤ log N := log_le_log x₀ (by exact_mod_cast n₀)
  have a : log K ≤ log N := log_le_log (by positivity) (by exact_mod_cast j)
  have hn : 0 < log (x N) := Real.log_pos (by exact_mod_cast pos N)
  obtain ⟨w₁,w₂⟩ := u K k
  have m := all_bins d q inc pos N K
  let P := ∑ p ∈ K.primesLE, (((range N).filter fun i => p ∣ x i).card:ℝ)*((p:ℝ)-1)⁻¹
  have z : 0 ≤ P := sum_nonneg fun p h =>
    mul_nonneg (by positivity) (charges (Nat.mem_primesLE.mp h).2).1.le
  have f : log (x N) ≤ exp B * (log (x 0)+P) :=
    (price inc pos st k N).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr w)
      (add_nonneg (Real.log_nonneg (by exact_mod_cast h0.le)) z))
  have t : P ≤ C * log N + 2*r*(A * log N) + (4*log (x N)/D)*A := by
    refine m.trans (add_le_add (add_le_add b ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (w₁.trans (mul_le_mul_of_nonneg_left a hA.le)) (by positivity)
    exact mul_le_mul_of_nonneg_left w₂ (by positivity)
  have e : exp B * ((4*log (x N)/D)*A) = log (x N)/2 := by
    unfold D
    field_simp
    ring
  have lower := mul_lt_mul_of_pos_right g p
  have upper := mul_le_mul_of_nonneg_left (add_le_add c t) (exp_pos B).le
  refine ⟨N,(le_max_left _ _).trans n,?_⟩
  have np : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ng
  have t₁ : log (x N) < log ((N:ℝ)^W) := by
    rw [log_pow]
    linarith only [lower,upper,f,e]
  have t₂ := (log_lt_log_iff (by exact_mod_cast Nat.zero_lt_of_lt (pos N)) (pow_pos np W)).mp t₁
  exact_mod_cast t₂.le

theorem conclude (h : H1) (num : H2) (clusters : H3) :
    ∀ x : ℕ → ℕ, 1 < x 0 → (∀ i, x (i+1)+1=σ 1 (x i)) →
      (∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      ∀ C : ℕ, ∃ j : ℕ, C*x j < j^5 := by
  intro x h0 st al C
  by_contra! b
  have inc := strict_of_floor h0 st b
  obtain ⟨W,r⟩ := resolve num clusters h0 inc st al
  obtain ⟨T,u⟩ := eventually_atTop.mp (floor_all h W)
  obtain ⟨N,j,c⟩ := r T
  exact c.not_gt (u N j x inc.monotone (fun i _ => h0.trans_le (inc.monotone (Nat.zero_le i)))
    (fun i _ => al i) (fun i _ => ⟨inc (Nat.lt_succ_self i),st i⟩))

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H1 := by
  intro runs num visits
  exact conclude runs num visits

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3
