import OMAReductions.R_Green61_green_61_R1_H1_R1

/-!
# Green 61 from inconsistent systems of at most 2k+2 equations

Give each index i from 1 to n a row f(i) and a column g(i).
Its equation is X(f(i)) + Y(g(i)) = i² over the natural numbers.
The local tests may use different solutions on different sets of indices.

Theorem four_equations proves H1, the Erdős–Newman lower exponent
2/3 - o(1), from consistency on just four equations at a time.
Two pairs of indices in common rows and with matching column labels
give the same difference of squares. A divisor bound controls repetitions.

H2 asks for a small inconsistent subsystem in the remaining range.
Theorem exact_reduction proves it equivalent to the assigned step.
For the reverse direction, grow neighborhoods by shared labels. A path
fixes a row difference. Consistency on two paths suffices to choose a
single nonnegative solution throughout a neighborhood. Delete the outer
neighborhood and charge its cost to inner labels, which never recur.
Theorem local_to_global bounds the cost by q times the total label count
if that count is below q^r and every 2r+2 equations are consistent.

Source: Ben Green, problem 61, https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf
-/

-- Credit: @winsid96

namespace OMA.R_Green61_green_61_R1_H1_R1_H2_R2

open Finset
open scoped Pointwise Classical

lemma labels {T : Finset ℕ} {f x : ℕ → ℕ}
    (h : ∀ i ∈ T, ∀ j ∈ T, f i = f j → x i = x j) :
    #(T.image x) ≤ #(T.image f) := by
  have aux : ∀ b, ∃ i, b ∈ T.image f → i ∈ T ∧ f i = b := by
    intro b
    by_cases hb : b ∈ T.image f
    · obtain ⟨i,hi,hb⟩ := mem_image.mp hb
      exact ⟨i,fun _ => ⟨hi,hb⟩⟩
    · exact ⟨0,fun a => (hb a).elim⟩
  choose u hu using aux
  apply card_le_card_of_surjOn (fun b => x (u b))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hit := mem_image_of_mem f hi
  exact ⟨f i,hit,h _ (hu _ hit).1 i hi (hu _ hit).2⟩

/-- Paths from a common starting row prescribe the offsets of all rows.
Consistency on the union of just two paths suffices to compare them. -/
lemma paste {S T : Finset ℕ} {f g : ℕ → ℕ} {a r : ℕ} (ne : T.Nonempty)
    (sol : ∀ U ⊆ S, #U ≤ 2*r → ∃ x y : ℕ → ℕ, ∀ i ∈ U, x (f i) + y (g i) = i^2)
    (reach : ∀ i ∈ T, ∃ U ⊆ S, i ∈ U ∧ #U ≤ r ∧ ∃ z : ℤ,
      ∀ x y : ℕ → ℕ, (∀ j ∈ U, x (f j) + y (g j) = j^2) →
        (x (f i):ℤ) - x (f a) = z) :
    ∃ A : Finset ℕ, #A ≤ #(T.image f) + #(T.image g) ∧ T.image (· ^ 2) ⊆ A + A := by
  have paths : ∀ i, ∃ (U : Finset ℕ) (z : ℤ), i ∈ T →
      U ⊆ S ∧ i ∈ U ∧ #U ≤ r ∧
      ∀ x y : ℕ → ℕ, (∀ j ∈ U, x (f j) + y (g j) = j^2) →
        (x (f i):ℤ) - x (f a) = z := by
    intro i
    by_cases h : i ∈ T
    · obtain ⟨U,us,hi,b,z,w⟩ := reach i h
      exact ⟨U,z,fun _ => ⟨us,hi,b,w⟩⟩
    · exact ⟨∅,0,fun h' => (h h').elim⟩
  choose U z hz using paths
  have compare (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) :
      z i - z j ≤ (i^2 : ℕ) ∧ (f i = f j → z i = z j) ∧
        (g i = g j → (i^2 : ℕ) - z i = (j^2 : ℕ) - z j) := by
    obtain ⟨si,ui,bi,wi⟩ := hz i hi
    obtain ⟨sj,uj,bj,wj⟩ := hz j hj
    have le := card_union_le (U i) (U j)
    obtain ⟨x,y,w⟩ := sol (U i ∪ U j) (union_subset si sj) (by omega)
    have oi := wi x y fun t ht => w t (mem_union_left _ ht)
    have oj := wj x y fun t ht => w t (mem_union_right _ ht)
    have ei := w i (mem_union_left _ ui)
    have ej := w j (mem_union_right _ uj)
    refine ⟨by omega,fun eq => ?_,fun eq => ?_⟩
    · rw [eq] at oi
      omega
    · rw [eq] at ei
      omega
  obtain ⟨b,hb,minimal⟩ := exists_min_image T z ne
  let x := fun i => (z i - z b).toNat
  let y := fun i => i^2 - x i
  have le (i) (hi : i ∈ T) : x i ≤ i^2 := by
    have := (compare i hi b hb).1
    unfold x
    omega
  refine ⟨T.image x ∪ T.image y, (card_union_le _ _).trans (Nat.add_le_add
    (labels (f := f) ?_) (labels (f := g) ?_)), ?_⟩
  · intro i hi j hj eq
    exact congrArg (fun u : ℤ => (u - z b).toNat) ((compare i hi j hj).2.1 eq)
  · intro i hi j hj eq
    have v := (compare i hi j hj).2.2 eq
    have w := minimal i hi
    have u := minimal j hj
    unfold y x
    omega
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_add.mpr ⟨x i, mem_union_left _ (mem_image_of_mem x hi),
      y i, mem_union_right _ (mem_image_of_mem y hi), Nat.add_sub_of_le (le i hi)⟩

/-- Expand one step at a time in the graph of equations. The cost of
a neighborhood counts its row and column names, with repetitions removed. -/
lemma neighborhood {S : Finset ℕ} {f g : ℕ → ℕ} {q r : ℕ}
    (ne : S.Nonempty) (size : #(S.image f) + #(S.image g) < q^r) :
    ∃ U V : Finset ℕ, U.Nonempty ∧ U ⊆ V ∧ V ⊆ S ∧
      (∀ i ∈ U, ∀ j ∈ S, f i = f j ∨ g i = g j → j ∈ V) ∧
      #(V.image f) + #(V.image g) ≤ q * (#(U.image f) + #(U.image g)) ∧
      ∃ a : ℕ, ∀ i ∈ V, ∃ W ⊆ S, i ∈ W ∧ #W ≤ r+1 ∧ ∃ z : ℤ,
        ∀ x y : ℕ → ℕ, (∀ j ∈ W, x (f j) + y (g j) = j^2) →
          (x (f i):ℤ) - x (f a) = z := by
  obtain ⟨a,ha⟩ := ne
  let w := fun T : Finset ℕ => #(T.image f) + #(T.image g)
  let next := fun T : Finset ℕ =>
    S.filter fun j => ∃ i ∈ T, f i = f j ∨ g i = g j
  let reach := fun (d : ℕ) (T : Finset ℕ) =>
    ∀ i ∈ T, ∃ W ⊆ S, i ∈ W ∧ #W ≤ d+1 ∧ ∃ z : ℤ,
      ∀ x y : ℕ → ℕ, (∀ j ∈ W, x (f j) + y (g j) = j^2) →
        (x (f i):ℤ) - x (f a) = z
  have step (d T) (h : reach d T) : reach (d+1) (next T) := by
    intro j hj
    obtain ⟨js,i,it,link⟩ := mem_filter.mp hj
    obtain ⟨W,ws,iw,b,z,hz⟩ := h i it
    have len := card_insert_le j W
    refine ⟨insert j W,insert_subset js ws,mem_insert_self _ _,by omega,?_⟩
    rcases link with eq|eq
    · refine ⟨z,fun x y e => ?_⟩
      have t := hz x y fun l hl => e l (mem_insert_of_mem hl)
      rwa [eq] at t
    · refine ⟨z + (j^2:ℕ) - (i^2:ℕ), fun x y e => ?_⟩
      have t := hz x y fun l hl => e l (mem_insert_of_mem hl)
      have ei := e i (mem_insert_of_mem iw)
      have ej := e j (mem_insert_self _ _)
      rw [eq] at ei
      omega
  have grow : ∃ d < r, ∃ T ⊆ S, T.Nonempty ∧ reach d T ∧ w (next T) ≤ q * w T := by
    by_contra bad
    have big (d : ℕ) (hd : d ≤ r) :
        ∃ T ⊆ S, T.Nonempty ∧ reach d T ∧ q^d ≤ w T := by
      induction d with
      | zero =>
        refine ⟨{a},singleton_subset_iff.mpr ha,singleton_nonempty _,?_,by simp [w]⟩
        intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨{i},singleton_subset_iff.mpr ha,mem_singleton_self _,by simp,
          0,by intros; omega⟩
      | succ d ih =>
        obtain ⟨T,ts,tn,h,growth⟩ := ih (by omega)
        have gt : q*w T < w (next T) := lt_of_not_ge fun le =>
          bad ⟨d,hd,T,ts,tn,h,le⟩
        obtain ⟨i,hi⟩ := tn
        refine ⟨next T, filter_subset _ _, ⟨i,mem_filter.mpr ⟨ts hi,i,hi,.inl rfl⟩⟩,
          step d T h, ?_⟩
        rw [pow_succ']
        exact (Nat.mul_le_mul_left q growth).trans gt.le
    obtain ⟨T,ts,_,_,bound⟩ := big r le_rfl
    exact size.not_ge (bound.trans (Nat.add_le_add
      (card_le_card (image_mono f ts)) (card_le_card (image_mono g ts))))
  obtain ⟨d,dr,T,ts,tn,h,b⟩ := grow
  refine ⟨T, next T, tn, ?_, filter_subset _ _, ?_, b, a, ?_⟩
  · exact fun i hi => mem_filter.mpr ⟨ts hi,i,hi,.inl rfl⟩
  · exact fun i hi j hj link => mem_filter.mpr ⟨hj,i,hi,link⟩
  · intro i hi
    obtain ⟨W,ws,iw,len,t⟩ := step d T h i hi
    exact ⟨W,ws,iw,by omega,t⟩

/-- A decomposition paying for the inner neighborhoods only once.
Deleting the outer neighborhood leaves no occurrence of any inner label. -/
theorem local_to_global (S : Finset ℕ) (f g : ℕ → ℕ) {q r : ℕ}
    (size : #(S.image f) + #(S.image g) < q^r)
    (sol : ∀ U ⊆ S, #U ≤ 2*(r+1) → ∃ x y : ℕ → ℕ, ∀ i ∈ U, x (f i) + y (g i) = i^2) :
    ∃ A : Finset ℕ, #A ≤ q * (#(S.image f) + #(S.image g)) ∧
      S.image (· ^ 2) ⊆ A + A := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · subst S
      exact ⟨∅,by simp,by simp⟩
    obtain ⟨U,V,un,uv,vs,sep,price,a,reach⟩ := neighborhood ne size
    have vn := un.mono uv
    obtain ⟨A,ca,ha⟩ := paste vn sol reach
    let R := S \ V
    have rs : R ⊆ S := sdiff_subset
    have lt : R ⊂ S := by
      refine ⟨rs,fun sub => ?_⟩
      obtain ⟨v,hv⟩ := vn
      exact (mem_sdiff.mp (sub (vs hv))).2 hv
    have pay (u : ℕ → ℕ) (hu : ∀ i j, u i = u j → f i = f j ∨ g i = g j) :
        #(U.image u) + #(R.image u) ≤ #(S.image u) := by
      have dis : Disjoint (U.image u) (R.image u) := by
        apply disjoint_left.mpr
        intro t h1 h2
        obtain ⟨i,hi,h₁⟩ := mem_image.mp h1
        obtain ⟨j,hj,h₂⟩ := mem_image.mp h2
        exact (mem_sdiff.mp hj).2 (sep i hi j (rs hj) (hu i j (h₁.trans h₂.symm)))
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset (image_mono u (uv.trans vs)) (image_mono u rs))
    have pf := pay f (fun _ _ he => .inl he)
    have pg := pay g (fun _ _ he => .inr he)
    obtain ⟨B,cb,hb⟩ := ih R lt (by omega) (fun W wr => sol W (wr.trans rs))
    refine ⟨A ∪ B,?_,?_⟩
    · refine (card_union_le _ _).trans ((Nat.add_le_add (ca.trans price) cb).trans ?_)
      rw [← Nat.left_distrib]
      exact Nat.mul_le_mul_left q (by omega)
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      by_cases h : i ∈ V
      · obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp (ha (mem_image_of_mem _ h))
        exact mem_add.mpr ⟨x,mem_union_left _ hx,y,mem_union_left _ hy,e⟩
      · have hr : i ∈ R := mem_sdiff.mpr ⟨hi,h⟩
        obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp (hb (mem_image_of_mem _ hr))
        exact mem_add.mpr ⟨x,mem_union_right _ hx,y,mem_union_right _ hy,e⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/128f917a0e3ff068ff6dac4a8bf09995334d28f6/reductions/Green61.green_61.R2.H2.R1.lean#L114-L138 (via LTS Wiki)
lemma loss (n d : ℕ) (hd : 0 < d) :
    #{x ∈ Icc 1 n | ∃ y : ℕ, x^2 - y^2 = d} ≤ d.divisors.card := by
  let T := (Icc 1 n).filter (fun x => ∃ y : ℕ, x^2 - y^2 = d)
  have h : ∀ x, ∃ y : ℕ, x ∉ T ∨ (x + y) * (x - y) = d := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨z,hz⟩ := (mem_filter.mp hx).2
      exact ⟨z,.inr ((Nat.sq_sub_sq x z).symm.trans hz)⟩
    · exact ⟨0,.inl hx⟩
  choose y hy₀ using h
  have hy (x : ℕ) (hx : x ∈ T) := (hy₀ x).resolve_left (not_not.mpr hx)
  apply card_le_card_of_injOn (s := T) (fun x => x - y x)
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_of_mul_left_eq _ (hy x hx),hd.ne'⟩
  intro x hx z hz he
  have hm := (hy x hx).trans (hy z hz).symm
  have hp : 0 < x - y x := Nat.pos_of_ne_zero fun h0 => by
    have := hy x hx
    rw [h0,mul_zero] at this
    omega
  change x - y x = z - y z at he
  rw [← he] at hm
  have := Nat.eq_of_mul_eq_mul_right hp hm
  omega

open Filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/128f917a0e3ff068ff6dac4a8bf09995334d28f6/reductions/Green61.green_61.R2.H2.R1.lean#L449-L535 (via LTS Wiki)
-- Divisor estimates from Ethan on the sibling triangular-sum branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7388d69a5009d84f0540096d420948ffee00dc23/reductions/Green61.green_61.R1.H1.R2.H1.R1.lean#L35-L119
-- These two divisor estimates are adapted from @mattdorman, open-math-agents
-- commit 31c7aaa8a168df5860b5e00b8ec84bb8a9d104d0, based on OpenAI math
-- commit adc7f1241b42e322a6451854ab7e4b4c146bf78a under Apache-2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L206-L212 (via LTS Wiki)
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L214-L268 (via LTS Wiki)
private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)

/-- Uniform subpower divisor estimate on the entire interval of possible differences. -/
lemma divisorWindow (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n^2 → (d.divisors.card : ℝ) ≤ (n:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := divisors_card_le_rpow (ε/4) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp ht) C, eventually_ge_atTop 1] with n hn hn1 d hd
  calc
    _ ≤ C * (d:ℝ)^(ε/4) := h d
    _ ≤ (n:ℝ)^(ε/2) * ((n:ℝ)^2)^(ε/4) :=
      mul_le_mul hn (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd)
        (by positivity)) (by positivity) (by positivity)
    _ = (n:ℝ)^ε := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      norm_num
      ring

lemma divisorPower (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, d ≤ n^2 → (4*d.divisors.card)^k ≤ n := by
  have hp : (0:ℝ) < (k:ℝ) := by positivity
  have he : (0:ℝ) < 1/(2*k:ℝ) := by positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/(2*k:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (divisorWindow _ he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp ht) 4)
  refine ⟨N+M,?_⟩
  intro n hn d hd
  have h := mul_le_mul (hM n (by omega)) (hN n (by omega) d hd)
    (by positivity) (by positivity)
  have h' := pow_le_pow_left₀ (by positivity) h k
  have e : (1/(2*k:ℝ)+1/(2*k:ℝ)) * k = 1 := by field_simp; ring
  have pos : 0 < n := by
    by_contra! z
    have t := hM n (by omega)
    rw [show n=0 by omega,Nat.cast_zero,Real.zero_rpow he.ne'] at t
    norm_num at t
  rw [← Real.rpow_add (by positivity), ← Real.rpow_mul_natCast (by positivity),
    e,Real.rpow_one] at h'
  exact_mod_cast h'

/-- The collision count of the row labels controls the number of indices. -/
lemma row_energy (S : Finset ℕ) (f : ℕ → ℕ) :
    #S ^ 2 ≤ #(S.image f) * #((S ×ˢ S).filter fun p => f p.1 = f p.2) := by
  let F := S.image f
  let U := fun a => S.filter fun i => f i = a
  let P := (S ×ˢ S).filter fun p => f p.1 = f p.2
  have hs : #S = ∑ a ∈ F, #(U a) :=
    card_eq_sum_card_fiberwise (f := f) (fun _ hi => mem_image_of_mem _ hi)
  have hp : #P = ∑ a ∈ F, #(U a) ^ 2 := by
    have ht : Set.MapsTo (fun p : ℕ × ℕ => f p.1) P F := by
      intro p hp
      exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise ht]
    apply sum_congr rfl
    intro a _
    have eq : (P.filter fun p => f p.1 = a) = U a ×ˢ U a := by
      ext p
      simp only [P,U,mem_filter,mem_product]
      exact ⟨fun ⟨⟨⟨i,j⟩,e⟩,v⟩ => ⟨⟨i,v⟩,j,e.symm.trans v⟩,
        fun ⟨⟨i,u⟩,j,v⟩ => ⟨⟨⟨i,j⟩,u.trans v.symm⟩,u⟩⟩
    rw [eq,card_product,pow_two]
  change #S ^ 2 ≤ #F * #P
  rw [hs,hp]
  simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℕ)) (fun a => #(U a))

lemma split_pairs (S : Finset ℕ) (f : ℕ → ℕ) :
    #((S ×ˢ S).filter fun p => f p.1 = f p.2) ≤
      #S + 2 * #((S ×ˢ S).filter fun p => f p.1 = f p.2 ∧ p.2 < p.1) := by
  let T := (S ×ˢ S).filter fun p => f p.1 = f p.2 ∧ p.2 < p.1
  let D := S.image fun i => (i,i)
  let B := T.image Prod.swap
  have sub : ((S ×ˢ S).filter fun p => f p.1 = f p.2) ⊆ D ∪ (T ∪ B) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨ij,h⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp ij
    change f i = f j at h
    rcases lt_trichotomy i j with lt|rfl|gt
    · have t : (j,i) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,h.symm,lt⟩
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem Prod.swap t))
    · exact mem_union_left _ (mem_image_of_mem (fun i => (i,i)) hi)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ij,h,gt⟩))
  have cd : #D ≤ #S := card_image_le
  have cb : #B ≤ #T := card_image_le
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add cd ((card_union_le _ _).trans (by change #T + #B ≤ 2*#T; omega))))

/-- Two increasing pairs in one fiber use just four equations. The column
differences must agree, even though no global solution is assumed. -/
lemma fiber_bound {n t : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 n) (f g : ℕ → ℕ)
    (sol : ∀ U ⊆ S, #U ≤ 4 → ∃ x y : ℕ → ℕ, ∀ i ∈ U, x (f i) + y (g i) = i^2)
    (ht : ∀ d ≤ n^2, (Nat.divisors d).card ≤ t) :
    #((S ×ˢ S).filter fun p => f p.1 = f p.2 ∧ p.2 < p.1) ≤ #(S.image g)^2 * t := by
  let P := (S ×ˢ S).filter fun p => f p.1 = f p.2 ∧ p.2 < p.1
  let G := S.image g
  let tag := fun p : ℕ × ℕ => (g p.1,g p.2)
  have map : Set.MapsTo tag P (G ×ˢ G : Finset (ℕ × ℕ)) := by
    intro p hp
    have ij := mem_product.mp (mem_filter.mp hp).1
    change tag p ∈ (G ×ˢ G : Finset (ℕ × ℕ))
    exact mem_product.mpr ⟨mem_image_of_mem g ij.1,mem_image_of_mem g ij.2⟩
  have count (b : ℕ × ℕ) : #(P.filter fun p => tag p = b) ≤ t := by
    let T := P.filter fun p => tag p = b
    rcases T.eq_empty_or_nonempty with e|⟨u,hu⟩
    · change #T ≤ t
      simp [e]
    have facts (p : ℕ × ℕ) (h : p ∈ T) :
        p.1 ∈ S ∧ p.2 ∈ S ∧ f p.1 = f p.2 ∧ p.2 < p.1 ∧ tag p = b := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨h₃,h₄,h₅⟩ := mem_filter.mp h₁
      exact ⟨(mem_product.mp h₃).1,(mem_product.mp h₃).2,h₄,h₅,h₂⟩
    obtain ⟨ui,uj,uf,ult,ut⟩ := facts u hu
    let d := u.1^2 - u.2^2
    have pos : 0 < d := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left ult (by decide))
    have bound : d ≤ n^2 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (mem_Icc.mp (hs ui)).2 _)
    have same (p : ℕ × ℕ) (hp : p ∈ T) : p.1^2 - p.2^2 = d := by
      obtain ⟨i,j,v,_,w⟩ := facts p hp
      have sub : ({p.1,p.2,u.1,u.2} : Finset ℕ) ⊆ S :=
        insert_subset i (insert_subset j (insert_subset ui (singleton_subset_iff.mpr uj)))
      have len : #({p.1,p.2,u.1,u.2} : Finset ℕ) ≤ 4 := by
        have l1 := card_insert_le p.1 {p.2,u.1,u.2}
        have l2 := card_insert_le p.2 {u.1,u.2}
        have l3 := card_insert_le u.1 {u.2}
        have l4 := card_singleton u.2
        omega
      obtain ⟨x,y,h⟩ := sol _ sub len
      have a1 := h p.1 (by simp)
      have a2 := h p.2 (by simp)
      have b1 := h u.1 (by simp)
      have b2 := h u.2 (by simp)
      have g1 : g p.1 = g u.1 := congrArg Prod.fst (w.trans ut.symm)
      have g2 : g p.2 = g u.2 := congrArg Prod.snd (w.trans ut.symm)
      rw [v,g1] at a1
      rw [g2] at a2
      rw [uf] at b1
      unfold d
      omega
    refine le_trans ?_ ((loss n d pos).trans (ht d bound))
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact mem_filter.mpr ⟨hs (facts p hp).1,p.2,same p hp⟩
    · intro p hp q hq e
      have x := same p hp
      have y := same q hq
      change p.1 = q.1 at e
      rw [e] at x
      apply Prod.ext e
      rcases lt_trichotomy p.2 q.2 with l|l|l
      · have := Nat.pow_lt_pow_left l (by decide : 2 ≠ 0); omega
      · exact l
      · have := Nat.pow_lt_pow_left l (by decide : 2 ≠ 0); omega
  change #P ≤ #G^2 * t
  calc
    _ = ∑ b ∈ G ×ˢ G, #(P.filter fun p => tag p = b) := card_eq_sum_card_fiberwise map
    _ ≤ ∑ _b ∈ G ×ˢ G, t := sum_le_sum fun b _ => count b
    _ = _ := by simp [card_product,pow_two]

/-- Four equations at a time already force the Erdős–Newman exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ f g : ℕ → ℕ,
    let S := Icc 1 n
    let m := max #(S.image f) #(S.image g)
    (∀ U ⊆ S, #U ≤ 4 → ∃ x y : ℕ → ℕ, ∀ i ∈ U, x (f i) + y (g i) = i^2) →
    n^(2*k-1) ≤ m^(3*k)

/-- The remaining interval. A square in row f(i) and column g(i)
prescribes the sum of two unknown nonnegative integers. Find a small
inconsistent subsystem, allowing new values for every proposed subsystem. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ n ≥ N, ∀ f g : ℕ → ℕ,
    let S := Icc 1 n
    let m := max #(S.image f) #(S.image g)
    n^(2*k-1) ≤ m^(3*k) → m^k < n^(k-1) →
    ∃ U ⊆ S, #U ≤ 2*k+2 ∧ ¬ ∃ x y : ℕ → ℕ, ∀ i ∈ U, x (f i) + y (g i) = i^2

lemma budget {m k : ℕ} (hk : 2 ≤ k) :
    ∃ q : ℕ, 2*m < q^k ∧ (q*(2*m))^k ≤ (2*4^k)*m^(k+1) := by
  by_cases z : m = 0
  · subst m
    exact ⟨1,by simp,by simp [show k ≠ 0 by omega]⟩
  let P := fun b : ℕ => b^k ≤ 2*m
  let b := Nat.findGreatest P (2*m)
  have h1 : P 1 := by unfold P; rw [one_pow]; omega
  have pos : 1 ≤ b := Nat.le_findGreatest (by omega) h1
  have le : b^k ≤ 2*m := Nat.findGreatest_spec (by omega : 1 ≤ 2*m) h1
  refine ⟨b+1,?_,?_⟩
  · by_contra! h
    have lim := (Nat.le_self_pow (by omega : k ≠ 0) (b+1)).trans h
    exact Nat.findGreatest_is_greatest (P := P) (n := 2*m)
      (show b < b+1 by omega) lim h
  · calc
      _ ≤ (2*b*(2*m))^k := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = 4^k * b^k * m^k := by rw [show 2*b*(2*m)=4*b*m by ring,mul_pow,mul_pow]
      _ ≤ 4^k * (2*m) * m^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)
      _ = _ := by rw [pow_succ]; ring

lemma power_transfer {n m k a : ℕ} (hk : 2 ≤ k) (hn : (2*4^k)^(2*k) < n)
    (small : m^k < n^(k-1)) (ha : a^k ≤ (2*4^k)*m^(k+1)) :
    a^(k*(2*k)) < n^(k*(2*k)-1) := by
  have he : k*(2*k)-1 = 1 + (k-1)*((k+1)*2) := by
    obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
    rw [Nat.add_sub_cancel]
    have : (l+1)*(2*(l+1)) = (1+l*((l+1+1)*2))+1 := by ring
    omega
  have np : 0 < n := by omega
  calc
    _ = (a^k)^(2*k) := pow_mul _ _ _
    _ ≤ ((2*4^k)*m^(k+1))^(2*k) := Nat.pow_le_pow_left ha _
    _ = (2*4^k)^(2*k) * (m^k)^((k+1)*2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul,show (k+1)*(2*k)=k*((k+1)*2) by ring]
    _ ≤ (2*4^k)^(2*k) * (n^(k-1))^((k+1)*2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small.le _)
    _ < n * (n^(k-1))^((k+1)*2) := Nat.mul_lt_mul_of_pos_right hn (by positivity)
    _ = _ := by rw [he,pow_add,pow_one,← pow_mul]

/-- The short obstruction is necessary as well as sufficient. Apply the
global lower bound at exponent parameter 2k² to absorb the cost of overlap. -/
theorem necessity (h : OMA.R_Green61_green_61_R1_H1_R1.H2) : H2 := by
  intro k hk
  have hk' : 2 ≤ k*(2*k) := by nlinarith
  obtain ⟨N,b⟩ := h (k*(2*k)) hk'
  refine ⟨N+(2*4^k)^(2*k)+1,?_⟩
  intro n hn f g S m _ small
  by_contra bad
  have sol : ∀ U ⊆ S, #U ≤ 2*(k+1) → ∃ x y : ℕ → ℕ, ∀ i ∈ U, x (f i) + y (g i) = i^2 := by
    intro U sub len
    by_contra no
    exact bad ⟨U,sub,by omega,no⟩
  have w : #(S.image f) + #(S.image g) ≤ 2*m := by unfold m; omega
  obtain ⟨q,size,cost⟩ := budget (m := m) (k := k) (by omega)
  obtain ⟨A,le,cov⟩ := local_to_global S f g (w.trans_lt size) sol
  have a := (Nat.pow_le_pow_left (le.trans (Nat.mul_le_mul_left q w)) k).trans cost
  exact (power_transfer (by omega : 2 ≤ k) (by omega) small a).not_ge (b n (by omega) A cov)

theorem main : H1 → H2 → OMA.R_Green61_green_61_R1_H1_R1.H2 := by
  intro four rest k hk
  obtain ⟨N,hN⟩ := four k hk
  obtain ⟨M,hM⟩ := rest (max 3 k) (le_max_left _ _)
  refine ⟨N+M,?_⟩
  intro n hn A cover
  let S := Icc 1 n
  have pick (i : ℕ) : ∃ a b : ℕ, i ∈ S → a ∈ A ∧ b ∈ A ∧ a+b=i^2 := by
    by_cases hi : i ∈ S
    · obtain ⟨a,ha,b,hb,h⟩ := mem_add.mp (cover (mem_image_of_mem _ hi))
      exact ⟨a,b,fun _ => ⟨ha,hb,h⟩⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose f g h using pick
  have sf : S.image f ⊆ A := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (h i hi).1
  have sg : S.image g ⊆ A := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (h i hi).2.1
  let m := max #(S.image f) #(S.image g)
  have le : m ≤ #A := max_le (card_le_card sf) (card_le_card sg)
  have all (U : Finset ℕ) (sub : U ⊆ S) : ∃ x y : ℕ → ℕ,
      ∀ i ∈ U, x (f i) + y (g i) = i^2 :=
    ⟨id,id,fun i hi => (h i (sub hi)).2.2⟩
  have low : n^(2*k-1) ≤ m^(3*k) := hN n (by omega) f g (fun U s _ => all U s)
  apply le_trans _ (Nat.pow_le_pow_left le k)
  by_contra! small
  by_cases eq : k=2
  · subst k
    have hlt := Nat.pow_lt_pow_left small (by decide : 3 ≠ 0)
    rw [← pow_mul, ← pow_mul] at hlt
    exact low.not_gt hlt
  · rw [max_eq_right (by omega : 3 ≤ k)] at hM
    obtain ⟨U,sub,_,no⟩ := hM n (by omega) f g low small
    exact no (all U sub)

lemma finite_estimate {n m t : ℕ} (ht : 0 < t)
    (ineq : n^2 ≤ m * (n + 2*(m^2*t))) : n^2 ≤ (4*t)*m^3 := by
  by_cases h : n ≤ 2*m
  · have z : 0 < m ∨ m = 0 := by omega
    rcases z with p|e
    · calc
        n^2 ≤ (2*m)^2 := Nat.pow_le_pow_left h _
        _ = 4*m^2 := by ring
        _ ≤ 4*m^2*(t*m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos ht p)
        _ = _ := by ring
    · rw [e] at h ⊢
      simp [show n=0 by omega]
  · have small : 2*m*n ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    have eq : 2*(m * (n + 2*(m^2*t))) = 2*m*n + (4*t)*m^3 := by ring
    rw [pow_two n] at ineq ⊢
    omega

/-- Erdős–Newman with no common solution assumed across different fours. -/
theorem four_equations : H1 := by
  intro k hk
  obtain ⟨N,hN⟩ := divisorPower k (by omega)
  refine ⟨N+1,?_⟩
  intro n hn f g S m sol
  have np : 0 < n := by omega
  have size : #S = n := by unfold S; rw [Nat.card_Icc]; omega
  obtain ⟨d,hd,big⟩ := exists_max_image (Icc 1 (n^2)) (fun a : ℕ => a.divisors.card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,by exact Nat.pow_pos np⟩⟩
  let t := d.divisors.card
  have pos : 0 < t := card_pos.mpr ⟨1,Nat.mem_divisors.mpr
    ⟨one_dvd _, (Nat.ne_of_gt (mem_Icc.mp hd).1)⟩⟩
  have ht : ∀ a ≤ n^2, (Nat.divisors a).card ≤ t := by
    intro a ha
    by_cases az : a=0
    · simp [az]
    · exact big a (mem_Icc.mpr ⟨by omega,ha⟩)
  have ff : #(S.image f) ≤ m := le_max_left _ _
  have gg : #(S.image g) ≤ m := le_max_right _ _
  have pairs := (fiber_bound (show S ⊆ Icc 1 n from Subset.rfl) f g sol ht).trans
    (Nat.mul_le_mul_right t (Nat.pow_le_pow_left gg 2))
  have h := (row_energy S f).trans (Nat.mul_le_mul ff
    ((split_pairs S f).trans (Nat.add_le_add (le_refl #S) (Nat.mul_le_mul_left 2 pairs))))
  rw [size] at h
  have fin := finite_estimate pos h
  have power : (4*t)^k ≤ n := hN n (by omega) d (mem_Icc.mp hd).2
  apply Nat.le_of_mul_le_mul_left _ np
  calc
    _ = (n^2)^k := by rw [← pow_mul, ← pow_succ',Nat.sub_add_cancel (by omega)]
    _ ≤ ((4*t)*m^3)^k := Nat.pow_le_pow_left fin _
    _ ≤ n*m^(3*k) := by rw [mul_pow,← pow_mul]; exact Nat.mul_le_mul_right _ power

theorem exact_reduction : OMA.R_Green61_green_61_R1_H1_R1.H2 ↔ H2 :=
  ⟨necessity,main four_equations⟩

end OMA.R_Green61_green_61_R1_H1_R1_H2_R2
