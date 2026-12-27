import OMAStatements.S_oeis_a365593
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a365593 Finset Filter Topology Relation
open scoped Classical
noncomputable section

abbrev Mat (n : ℕ) := Fin n → Fin n → Bool
abbrev allGood (n : ℕ) := univ.filter (IsFrobeniusBlockConst (n:=n))
abbrev dags (n : ℕ) := univ.filter (IsDAG (n:=n))
def b (n : ℕ) := dagCount n * 2^n
variable {n : ℕ}

-- Give a DAG arbitrary diagonal entries. Reachability does not change.
def put (G : Mat n) (d : Fin n → Bool) : Mat n := fun i j => if i=j then d i else G i j
def simple (n : ℕ) := (dags n ×ˢ (univ : Finset (Fin n → Bool))).image (Function.uncurry put)

theorem simple_card (n : ℕ) : (simple n).card=b n := by
  have loop {G : Mat n} (h : IsDAG G) (i) : G i i=false :=
    Bool.eq_false_iff.mpr fun e => h i (.single e)
  unfold simple
  rw [card_image_of_injOn]
  · simp [b,dagCount,dags]
  rintro ⟨G,d⟩ h ⟨H,e⟩ k eq
  have hG : IsDAG G := (mem_filter.mp (mem_product.mp h).1).2
  have hH : IsDAG H := (mem_filter.mp (mem_product.mp k).1).2
  change put G d=put H e at eq
  have q i j := congrFun (congrFun eq i) j
  refine Prod.ext ?_ (funext fun i => by simpa [put] using q i i)
  funext i j
  by_cases a : i=j
  · subst j; exact (loop hG i).trans (loop hH i).symm
  simpa [put,a] using q i j

theorem lower (n : ℕ) : b n ≤ a n := by
  rw [← simple_card]
  apply card_le_card
  intro R h
  obtain ⟨⟨G,d⟩,m,rfl⟩ := mem_image.mp h
  have dag := (mem_filter.mp (mem_product.mp m).1).2
  have path {i j} (t : Reachable (put G d) i j) : Reachable G i j := by
    induction t with
    | refl => exact .refl
    | @tail u v _ e ih =>
      by_cases z : u=v
      · subst v; exact ih
      exact .tail ih (by simpa [put,z] using e)
  have single {i j} (s : SameSCC (put G d) i j) : i=j := by
    by_contra l
    have x := (reflTransGen_iff_eq_or_transGen.mp (path s.1)).resolve_left (Ne.symm l)
    have y := (reflTransGen_iff_eq_or_transGen.mp (path s.2)).resolve_left l
    exact dag i (x.trans y)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro x y u v h k
  rw [single h,single k]

-- Restriction to any subset preserves the block property.
theorem restrict {m} {R : Mat n} (h : IsFrobeniusBlockConst R) (f : Fin m → Fin n) :
    IsFrobeniusBlockConst (fun i j => R (f i) (f j)) := by
  have lift {i j} (e : Reachable (fun x y => R (f x) (f y)) i j) : Reachable R (f i) (f j) :=
    ReflTransGen.lift (p:=fun x y => R x y=true) f (fun _ _ => id) i j e
  intro x y u v a b
  exact h _ _ _ _ ⟨lift a.1,lift a.2⟩ ⟨lift b.1,lift b.2⟩

-- Any remaining matrix has a repeated row and column. Delete one
-- vertex of a nontrivial component, remembering which vertex to copy.
def clone (t : (Fin (n+1) × Fin n) × Mat n) : Mat (n+1) :=
  let f : Fin (n+1) → Fin n := t.1.1.insertNth t.1.2 id
  fun i j => t.2 (f i) (f j)

theorem upper (n : ℕ) : a (n+1) ≤ b (n+1)+(n+1)^2*a n := by
  let P := (univ : Finset (Fin (n+1) × Fin n)) ×ˢ allGood n
  have sub : allGood (n+1) ⊆ simple (n+1) ∪ P.image clone := by
    intro R t
    have h := (mem_filter.mp t).2
    let G : Mat (n+1) := put R (fun _ => false)
    by_cases d : IsDAG G
    · apply mem_union_left
      refine mem_image.mpr ⟨(G,fun i => R i i),by simp [dags,d],?_⟩
      funext i j
      by_cases l : i=j <;> simp [Function.uncurry,put,G,l]
    apply mem_union_right
    simp only [IsDAG,not_forall,not_not] at d
    obtain ⟨i,c⟩ := d
    obtain ⟨j,e,p⟩ := TransGen.head'_iff.mp c
    have incl x y (g : G x y=true) : R x y=true := by
      by_cases l : x=y
      · simp [G,put,l] at g
      simpa [G,put,l] using g
    have s : SameSCC R j i := ⟨ReflTransGen.mono incl j i p,.single (incl _ _ e)⟩
    have l : j ≠ i := by rintro rfl; simp [G,put] at e
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq l
    refine mem_image.mpr ⟨((i,k),fun x y => R (i.succAbove x) (i.succAbove y)),?_,?_⟩
    · exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,restrict h _⟩⟩
    let f : Fin (n+1) → Fin n := i.insertNth k id
    have same (x) : SameSCC R (i.succAbove (f x)) x := by
      by_cases z : x=i
      · simpa [f,z] using s
      obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq z
      simp only [f,Fin.insertNth_apply_succAbove,id_eq]
      exact ⟨.refl,.refl⟩
    exact funext fun x => funext fun y => h _ _ _ _ (same x) (same y)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [simple_card]
  refine Nat.add_le_add_left (card_image_le.trans ?_) _
  simp only [P,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

-- One new source with arbitrary outgoing edges, and a free diagonal bit.
def source (t : Mat n × (Fin n → Bool)) : Mat (n+1) :=
  Fin.cons (Fin.cons false t.2) (fun i => Fin.cons false (t.1 i))

theorem grow (n : ℕ) : 2^(n+1)*b n ≤ b (n+1) := by
  let U := dags n ×ˢ (univ : Finset (Fin n → Bool))
  have s : U.image source ⊆ dags (n+1) := by
    intro H m
    obtain ⟨⟨G,d⟩,t,rfl⟩ := mem_image.mp m
    have p := (mem_filter.mp (mem_product.mp t).1).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have walk {x y} (w : TransGen (fun i j => source (G,d) i j=true) x y) :
        ∃ j : Fin n, y=j.succ ∧ ∀ i : Fin n, x=i.succ → TransGen (fun u v => G u v=true) i j := by
      induction w with
      | @single y h =>
        cases y using Fin.cases with
        | zero => cases x using Fin.cases <;> simp [source] at h
        | succ j =>
          refine ⟨j,rfl,?_⟩
          rintro i rfl
          exact .single (by simpa [source] using h)
      | @tail y z _ e ih =>
        obtain ⟨j,rfl,f⟩ := ih
        cases z using Fin.cases with
        | zero => simp [source] at e
        | succ k => exact ⟨k,rfl,fun i h => (f i h).tail (by simpa [source] using e)⟩
    intro x c
    obtain ⟨i,v,w⟩ := walk c
    exact p i (w i v)
  have inj : Function.Injective (source (n:=n)) := by
    rintro ⟨G,d⟩ ⟨H,e⟩ h
    have t i j := congrFun (congrFun h i) j
    exact Prod.ext (funext fun i => funext fun j => by simpa [source] using t i.succ j.succ)
      (funext fun i => by simpa [source] using t 0 i.succ)
  have u := card_le_card s
  rw [card_image_of_injective _ inj] at u
  have a : b n ≤ dagCount (n+1) := by simpa [U,b,dagCount,dags] using u
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ a

theorem OMA.solution : type_of% @OMA.S_oeis_a365593.main := by
  have pos n : 0 < (b n:ℝ) := by
    have q : 0 < dagCount n := by
      refine card_pos.mpr ⟨fun _ _ => false,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro i e
      obtain ⟨j,h,_⟩ := TransGen.head'_iff.mp e
      exact Bool.false_ne_true h
    unfold b
    positivity
  let x (n : ℕ) := (a n:ℝ)/b n
  let e (n : ℕ) := (n:ℝ)^2/2^n
  have low n : 1 ≤ x n := (one_le_div (pos n)).2 (by exact_mod_cast lower n)
  have step n : x (n+1) ≤ 1+e (n+1)*x n := by
    have h : (a (n+1):ℝ) ≤ b (n+1)+((↑(n+1:ℕ):ℝ)^2)*a n := by exact_mod_cast upper n
    have g : (2:ℝ)^(n+1)*b n ≤ b (n+1) := by exact_mod_cast grow n
    unfold x e
    refine (div_le_div_of_nonneg_right h (pos _).le).trans ?_
    rw [add_div,div_self (pos _).ne',div_mul_div_comm]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by positivity) (pos n)) g)
  have lim : Tendsto e atTop (𝓝 0) := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  obtain ⟨N,H⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  let C := x N+2
  have bound n (l : N≤n) : x n ≤ C := by
    induction n,l using Nat.le_induction with
    | base => unfold C; linarith
    | succ n l ih =>
      have := mul_le_mul_of_nonneg_right (H (n+1) (by omega)).le (show 0≤x n by linarith [low n])
      linarith [step n,show 2≤C by unfold C; linarith [low N]]
  suffices Tendsto x atTop (𝓝 1) by simpa [x,b] using this
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h:=fun n => 1+e (n+1)*C) ?_ (Eventually.of_forall fun n => low _) ?_
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((lim.comp (tendsto_add_atTop_nat 1)).mul_const C)
  filter_upwards [eventually_ge_atTop N] with n l
  exact (step n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound n l)
    (by unfold e; positivity)))
