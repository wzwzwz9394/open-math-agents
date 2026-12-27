import OMAReductions.R_Erdos128_erdos_128_R3_H1_R2

-- Reduction Erdos128.erdos_128.R3.H1.R2.H1.R1 of step Erdos128.erdos_128.R3.H1.R2.H1
-- Credit: @MonMothma1ABY

/-
# Sparse halves from two families of finite sets

Order the three independent color classes A, B, C by decreasing size.
A vertex v in A or B is described by its support M(v) in C. An A vertex
and a B vertex are adjacent exactly when their supports are disjoint.
Indeed any common neighbor must belong to C, and a missing edge must
have a common neighbor. Thus M determines the whole neighborhood map R.

For I in A and J in B, the price of adding z in C is D(I ∪ J,z).
To fill the set up to half the vertices we take the k smallest prices.
Their sum equals the largest, over thresholds d, of the sum of the
prices capped at d minus (|C|-k)d. It suffices to use the threshold
at the last chosen price. This removes the third subset from the search.

There are quantitative restrictions before searching. Put a = |A|,
δ = 3a-n and let V(X,Y) be the total absolute deviation of degrees
from Y into X about a suitable integer threshold. A counterexample has

  50 e > 6 n² + 3 n δ + 12 δ² + 50 V(A,B) + 50 V(A,C) + 25 V(B,C).

We get this by completing a whole color class from another and tracking
both tails of its price distribution. It excludes e ≤ 3 n²/25 even for
equal classes and constant prices. Further, any two neighborhoods
covering at least half have fewer than 7 n/32 common vertices.
If one class can supply a completion, its same-color pairs are free.
When all within-class unions are small, double counting gives a strict
bound on incidences outside each neighborhood. The two remaining
finite-set questions separate these configurations.

The edge identities come from the merged R3 reduction. We also use the
triangle exclusion from the parent reduction by @MrCasper00.
-/

open OMA.R_Erdos128_erdos_128_R3
open Finset SimpleGraph
namespace SparseHalfCompletion

variable {V : Type} [DecidableEq V]

/-- Choose the first k elements in price order, breaking ties arbitrarily. -/
lemma cheapest (B : Finset V) (f : V → ℕ) (k : ℕ) (hk : k ≤ #B) :
    ∃ (T : Finset V) (d : ℕ), T ⊆ B ∧ #T = k ∧
      (∀ x ∈ T, f x ≤ d) ∧ (∀ x ∈ B \ T, d ≤ f x) := by
  let L (n : ℕ) := B.filter (fun v => f v ≤ n)
  have ex : ∃ n : ℕ, k ≤ #(L n) := by
    refine ⟨B.sup f,?_⟩
    have e : L (B.sup f) = B := Finset.filter_true_of_mem (fun v hv => Finset.le_sup hv)
    rwa [e]
  let d := Nat.find ex
  let A := B.filter (fun v => f v < d)
  have lb : #A ≤ k := by
    by_cases z : d = 0
    · simp [A,z]
    have m := Nat.find_min ex (show d-1 < d by omega)
    have E : A = L (d-1) := by
      ext v
      have cmp : f v < d ↔ f v ≤ d - 1 := by omega
      simp only [A,L,Finset.mem_filter,cmp]
    rw [E]
    exact le_of_not_ge m
  have l : A ⊆ L d := by
    intro v hv
    obtain ⟨hb,gt⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hb,gt.le⟩
  have hd : k ≤ #(L d) := Nat.find_spec ex
  have ok : k - #A ≤ #(L d \ A) := by rw [Finset.card_sdiff_of_subset l]; omega
  obtain ⟨P,hP,eP⟩ := Finset.exists_subset_card_eq ok
  have dis : Disjoint A P := Finset.disjoint_left.mpr (fun _ ha hp => (mem_sdiff.mp (hP hp)).2 ha)
  have sub : A ∪ P ⊆ L d := Finset.union_subset l (fun _ hx => (mem_sdiff.mp (hP hx)).1)
  refine ⟨A ∪ P,d,sub.trans (Finset.filter_subset _ _),?_,fun _ hv => (mem_filter.mp (sub hv)).2,?_⟩
  · rw [Finset.card_union_of_disjoint dis]; omega
  · intro v hv
    obtain ⟨hb,hout⟩ := mem_sdiff.mp hv
    exact le_of_not_gt (fun lt => hout (mem_union_left P (mem_filter.mpr ⟨hb,lt⟩)))

/-- A threshold witnessing the price of the cheapest k elements. -/
lemma clipped (B : Finset V) (f : V → ℕ) (k n : ℕ) (hk : k ≤ #B)
    (hard : ∀ T : Finset V, T ⊆ B → #T = k → n < 50 * ∑ v ∈ T, f v) :
    ∃ d : ℕ, n + 50 * (#B-k) * d < 50 * ∑ v ∈ B, min (f v) d := by
  obtain ⟨T,d,s,ht,l,r⟩ := cheapest B f k hk
  refine ⟨d,?_⟩
  have e : ∑ v ∈ B \ T, min (f v) d = (#B-k)*d := by
    rw [Finset.sum_congr rfl (g := fun _ => d) (fun v hv => min_eq_right (r v hv)),
      Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset s,ht]
  have e' : ∑ v ∈ T, min (f v) d = ∑ v ∈ T, f v :=
    Finset.sum_congr rfl (fun v hv => min_eq_left (l v hv))
  rw [← Finset.sum_sdiff s, e, e']
  linarith [hard T s ht]


/-- Quantify the extra cost from deviations on both sides of the threshold. -/
lemma spread (B : Finset V) (f : V → ℕ) (k n : ℕ) (hk : k ≤ #B)
    (hard : ∀ T : Finset V, T ⊆ B → #T = k → n < 50 * ∑ v ∈ T, f v) :
    ∃ d : ℕ, n * #B + 50 * min k (#B - k) *
        (∑ v ∈ B, ((f v - d) + (d - f v))) < 50 * k * ∑ v ∈ B, f v := by
  obtain ⟨d,h⟩ := clipped B f k n hk hard
  refine ⟨d,?_⟩
  let z := ∑ v ∈ B, min (f v) d
  let e := ∑ v ∈ B, f v
  let v := ∑ x ∈ B, ((f x - d) + (d - f x))
  let b := #B
  let m := min k (b-k)
  have eq : v + 2*z = e + b*d := by
    dsimp [v,z,e,b]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib,
      ← show ∑ _x ∈ B, d = #B*d by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    omega
  have hi : z ≤ b*d := by
    simpa [b,z] using Finset.sum_le_sum (s := B) (fun x _ => min_le_right (f x) d)
  have he : z ≤ e := Finset.sum_le_sum (fun x _ => min_le_left _ _)
  change k ≤ b at hk
  change n + 50*(b-k)*d < 50*z at h
  change n*b + 50*m*v < 50*k*e
  have bp : 0 < b := by
    by_contra! h0
    have : b = 0 := by omega
    rw [this,zero_mul] at hi
    omega
  have u := Nat.mul_le_mul_left (k-m) he
  have w := Nat.mul_le_mul_left (b-k-m) hi
  have X : (k-m)*z + (b-k-m)*z + 2*m*z = b*z := by
    rw [← add_mul, ← add_mul]
    congr 1
    dsimp [m]
    omega
  have Y : (k-m)*e + m*e = k*e := by
    rw [← add_mul, Nat.sub_add_cancel (show m ≤ k from min_le_left _ _)]
  have Z : (b-k-m)*(b*d) + m*(b*d) = (b-k)*(b*d) := by
    rw [← add_mul, Nat.sub_add_cancel (show m ≤ b-k from min_le_right _ _)]
  linarith only [u,w,X,Y,Z,Nat.mul_lt_mul_of_pos_left h bp,congrArg (fun x => m*x) eq]

/-- Sum three price bounds with the largest classes filled first. -/
lemma cost (n a b c e f g D E₁ F : ℕ) (he : 2*(n/2) = n) (ha : 2*a < n)
    (ord : c ≤ b) (ord' : b ≤ a) (part : a+b+c=n)
    (eb : n^2*b + 50*(n/2-a)*D < 50*(n/2-a)*e) (ec : n^2*c + 50*(n/2-a)*E₁ < 50*(n/2-a)*f)
    (ebc : n^2*c + 25*(n/2-b)*F < 50*(n/2-b)*g) :
    6*n^2 + 3*n*(3*a-n) + 12*(3*a-n)^2 + 50*(D+E₁) + 25*F < 50*(e+f+g) := by
  let r := n/2-a
  let t := n/2-b
  let d := 3*a-n
  have hr : 2*r+2*a=n := by dsimp [r]; omega
  have ht : 2*t+2*b=n := by dsimp [t]; omega
  have hd : d+n=3*a := by dsimp [d]; omega
  have rpos : 0 < r := by dsimp [r]; omega
  have tpos : 0 < t := by dsimp [t]; omega
  change n^2*b + 50*r*D < 50*r*e at eb
  change n^2*c + 50*r*E₁ < 50*r*f at ec
  change n^2*c + 25*t*F < 50*t*g at ebc
  have E : n^2*(b+c) = r*(4*n^2 + 6*n*d) + 2*n*d^2 := by
    have r' : 6*r + 2*d = n := by omega
    have bc : 3*(b+c)+d = 2*n := by omega
    linarith [congrArg (fun i => i*n^2) bc,congrArg (fun i => i*(4*n^2 + 6*n*d)) r']
  have u : r*(4*n^2 + 6*n*d + 12*d^2 + 50*(D+E₁)) < r*(50*(e+f)) := by
    linarith [Nat.mul_le_mul_right (d^2) (show 6*r ≤ n by omega)]
  have v : 4*n^2 + 6*n*d + 12*d^2 + 50*(D+E₁) < 50*(e+f) :=
    lt_of_mul_lt_mul_left u (Nat.zero_le _)
  have q : n^2*a ≤ n^2*b + 3*n*d*t := by
    have aux : a*a ≤ a*b + d*t := by
      have eq : 2*b+a = n + (b-c) := by omega
      have m := Nat.mul_le_mul_right (b-c) ha.le
      linarith [congrArg (fun j => d*j) ht, congrArg (fun j => j*n) hd,
        congrArg (fun j => j*b) hd, congrArg (fun j => j*n) eq, congrArg (fun j => j*a) eq]
    have U : n*a ≤ n*b + 3*d*t := by
      linarith [Nat.mul_le_mul_right (a-b) (show n ≤ 3*a by omega),
        congrArg (fun j => n*j) (Nat.sub_add_cancel ord'),
        congrArg (fun j => a*j) (Nat.sub_add_cancel ord')]
    linarith [Nat.mul_le_mul_left n U]
  have L : (2*n^2 + 25*F)*t < (50*g+3*n*d)*t := by
    have e : 2*t+b=a+c := by omega
    linarith [congrArg (fun j => n^2*j) e]
  have z := lt_of_mul_lt_mul_right L (Nat.zero_le _)
  change 6*n^2 + 3*n*d + 12*d^2 + 50*(D+E₁) + 25*F < 50*(e+f+g)
  linarith

lemma partitions [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) :
    ∃ A B C : Finset V,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧ G.IsIndepSet (C : Set V) ∧
      A ∪ (B ∪ C) = Finset.univ ∧ #C ≤ #B ∧ #B ≤ #A ∧
      ∀ x y : V, c x = c y ↔
        (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C) := by
  let P (i : Fin 3) := Finset.univ.filter (fun v => c v = i)
  have mem (i : Fin 3) (v : V) : v ∈ P i ↔ c v = i := by simp [P]
  have dis (i j : Fin 3) (h : i ≠ j) : Disjoint (P i) (P j) := by
    refine Finset.disjoint_left.mpr ?_
    intro v a b
    exact h (((mem i v).mp a).symm.trans ((mem j v).mp b))
  have ind (i : Fin 3) : G.IsIndepSet ((P i : Finset V) : Set V) := by
    intro x hx y hy _ e
    exact c.valid e (((mem i x).mp hx).trans ((mem i y).mp hy).symm)
  have ord : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ #(P k) ≤ #(P j) ∧ #(P j) ≤ #(P i) := by
    rcases le_total #(P 0) #(P 1) with a | a
    · rcases le_total #(P 1) #(P 2) with b | b
      · exact ⟨2,1,0,by decide,by decide,by decide,a,b⟩
      rcases le_total #(P 0) #(P 2) with d | d
      · exact ⟨1,2,0,by decide,by decide,by decide,d,b⟩
      · exact ⟨1,0,2,by decide,by decide,by decide,d,a⟩
    · rcases le_total #(P 0) #(P 2) with b | b
      · exact ⟨2,0,1,by decide,by decide,by decide,a,b⟩
      rcases le_total #(P 1) #(P 2) with d | d
      · exact ⟨0,2,1,by decide,by decide,by decide,d,b⟩
      · exact ⟨0,1,2,by decide,by decide,by decide,d,a⟩
  obtain ⟨i,j,k,ij,ik,jk,sm,lg⟩ := ord
  have full (v : V) : c v = i ∨ c v = j ∨ c v = k := by omega
  refine ⟨P i,P j,P k,dis _ _ ij,dis _ _ ik,dis _ _ jk,ind i,ind j,ind k,?_,sm,lg,?_⟩
  · ext x
    simp only [Finset.mem_union,mem,Finset.mem_univ,iff_true]
    exact full x
  · intro x y
    simp only [mem]
    constructor
    · intro E
      rw [← E]
      simpa using full x
    · rintro (⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩) <;> exact a.trans b.symm

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma independent_completion (A B : Finset V)
    (no : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard)
    (da : Disjoint A B) (ia : G.IsIndepSet (A : Set V)) (ib : G.IsIndepSet (B : Set V))
    (T : Finset V) (sub : T ⊆ B) (eq : #T = Fintype.card V / 2 - #A) :
    Fintype.card V ^ 2 < 50 * ∑ v ∈ T, #(A.filter (G.Adj v)) := by
  have dis := da.mono_right sub
  have lo : 2*((A ∪ T : Finset V) : Set V).ncard + 1 ≥ Fintype.card V := by
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint dis]
    omega
  have h := no _ lo
  have e := two_mul_induce_edgeSet_ncard G (A ∪ T)
  have adj (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) : ¬ G.Adj x y :=
    fun xy => ia hx hy xy.ne xy
  rw [sum_adj_union_indep G dis adj] at e
  have z : ∑ v ∈ T, #(T.filter (G.Adj v)) = 0 := by
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw vw => ib (sub hv) (sub hw) vw.ne vw
  rw [z,add_zero] at e
  omega

lemma edge_partition (A B C : Finset V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ia : G.IsIndepSet (A : Set V)) (ib : G.IsIndepSet (B : Set V))
    (ic : G.IsIndepSet (C : Set V)) (part : A ∪ (B ∪ C) = Finset.univ) :
    G.edgeSet.ncard = (∑ v ∈ B, #(A.filter (G.Adj v))) +
      (∑ v ∈ C, #(A.filter (G.Adj v))) + (∑ v ∈ C, #(B.filter (G.Adj v))) := by
  classical
  have all : ∑ v ∈ (Finset.univ : Finset V), #(Finset.univ.filter (G.Adj v)) =
      2 * G.edgeSet.ncard := by
    have e : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [e, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply Finset.sum_congr rfl
    intro v _
    rw [SimpleGraph.degree]
    congr 1
    ext y
    simp
  have adj (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) : ¬ G.Adj x y :=
    fun xy => ia hx hy xy.ne xy
  have adj' (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) : ¬ G.Adj x y :=
    fun xy => ib hx hy xy.ne xy
  have z : ∑ v ∈ C, #(C.filter (G.Adj v)) = 0 := by
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw vw => ic hv hw vw.ne vw
  rw [←part, sum_adj_union_indep G (Finset.disjoint_union_right.mpr ⟨ab,ac⟩) adj,
    sum_adj_union_indep G bc adj', z, Finset.sum_union bc] at all
  omega

/-- A lower bound that retains the color imbalance and three deviations. -/
lemma density (A B C : Finset V)
    (no : ∀ S : Set V, 2*S.ncard+1 ≥ Fintype.card V →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard)
    (ev : 4 ∣ Fintype.card V)
    (alpha : ∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*Fintype.card V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ia : G.IsIndepSet (A : Set V)) (ib : G.IsIndepSet (B : Set V))
    (ic : G.IsIndepSet (C : Set V)) (part : A ∪ (B ∪ C) = Finset.univ)
    (ord : #C ≤ #B) (ord' : #B ≤ #A) :
    let dev (X Y : Finset V) (d : ℕ) :=
      ∑ v ∈ Y, ((#(X.filter (G.Adj v)) - d) + (d - #(X.filter (G.Adj v))))
    ∃ i j l : ℕ, 6*Fintype.card V ^ 2 + 3*Fintype.card V*(3*A.card-Fintype.card V) +
      12*(3*A.card-Fintype.card V)^2 +
      50*(dev A B i + dev A C j) + 25*dev B C l < 50*G.edgeSet.ncard := by
  intro dev
  let n := Fintype.card V
  have small := alpha _ ia
  rw [Set.ncard_coe_finset] at small
  have e := congrArg Finset.card part
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),
    Finset.card_union_of_disjoint bc,Finset.card_univ] at e
  obtain ⟨i,r1⟩ := spread B (fun v => #(A.filter (G.Adj v))) (n/2 - #A) (n^2)
    (by dsimp [n]; omega) (independent_completion G A B no ab ia ib)
  obtain ⟨j,r2⟩ := spread C (fun v => #(A.filter (G.Adj v))) (n/2 - #A) (n^2)
    (by dsimp [n]; omega) (independent_completion G A C no ac ia ic)
  obtain ⟨l,r3⟩ := spread C (fun v => #(B.filter (G.Adj v))) (n/2 - #B) (n^2)
    (by dsimp [n]; omega) (independent_completion G B C no bc ib ic)
  refine ⟨i,j,l,?_⟩
  rw [edge_partition G A B C ab ac bc ia ib ic part]
  rw [min_eq_left (by dsimp [n]; omega : n/2 - #A ≤ #B - (n/2 - #A))] at r1
  rw [min_eq_left (by dsimp [n]; omega : n/2 - #A ≤ #C - (n/2 - #A))] at r2
  refine cost n #A #B #C _ _ _ _ _ _ (by dsimp [n]; omega) (by dsimp [n]; omega)
    ord ord' (by dsimp [n]; omega) r1 r2 ?_
  apply lt_of_le_of_lt _ r3
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  dsimp [n]
  omega

/-- Choose an optimal third subset and count all edges of the resulting half. -/
lemma cheap_fill (A B C : Finset V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ia : G.IsIndepSet (A : Set V)) (ib : G.IsIndepSet (B : Set V))
    (ic : G.IsIndepSet (C : Set V))
    (I J : Finset V) (si : I ⊆ A) (sj : J ⊆ B)
    (fit : I.card + J.card ≤ Fintype.card V / 2)
    (enough : Fintype.card V / 2 ≤ I.card + J.card + C.card)
    (lim : ∀ d : ℕ,
      50 * ((∑ v ∈ J, #(I.filter (G.Adj v))) +
        ∑ v ∈ C, min (#((I ∪ J).filter (G.Adj v))) d) ≤
      Fintype.card V ^ 2 + 50 * (#C - (Fintype.card V / 2 - (#I + #J))) * d) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let k := Fintype.card V / 2 - (#I + #J)
  let f (v : V) := #((I ∪ J).filter (G.Adj v))
  have hk : k ≤ #C := by dsimp [k]; omega
  obtain ⟨T,d,s,ht,l,r⟩ := cheapest C f k hk
  have e : ∑ v ∈ C \ T, min (f v) d = (#C-k)*d := by
    rw [Finset.sum_congr rfl (g := fun _ => d) (fun v hv => min_eq_right (r v hv)),
      Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset s,ht]
  have e' : ∑ v ∈ T, min (f v) d = ∑ v ∈ T, f v :=
    Finset.sum_congr rfl (fun v hv => min_eq_left (l v hv))
  have bd := lim d
  change 50*((∑ v ∈ J, #(I.filter (G.Adj v))) + ∑ v ∈ C, min (f v) d) ≤
    Fintype.card V ^ 2 + 50*(#C-k)*d at bd
  rw [← Finset.sum_sdiff s,e,e'] at bd
  have ij := ab.mono si sj
  have jt := bc.mono sj s
  have ijt := Finset.disjoint_union_right.mpr ⟨ij,ac.mono si s⟩
  refine ⟨((I ∪ (J ∪ T) : Finset V) : Set V),?_,?_⟩
  · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint ijt,
      Finset.card_union_of_disjoint jt,ht]
    dsimp [k]; omega
  have adj (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) : ¬ G.Adj x y :=
    fun xy => ia (si hx) (si hy) xy.ne xy
  have adj' (x : V) (hx : x ∈ J) (y : V) (hy : y ∈ J) : ¬ G.Adj x y :=
    fun xy => ib (sj hx) (sj hy) xy.ne xy
  have z : ∑ v ∈ T, #(T.filter (G.Adj v)) = 0 := by
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w hw vw => ic (s hv) (s hw) vw.ne vw
  have eq := two_mul_induce_edgeSet_ncard G (I ∪ (J ∪ T))
  rw [sum_adj_union_indep G ijt adj, sum_adj_union_indep G jt adj', z,
    Finset.sum_union jt] at eq
  have ed : ∑ v ∈ T, f v =
      (∑ v ∈ T, #(I.filter (G.Adj v))) + ∑ v ∈ T, #(J.filter (G.Adj v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    dsimp [f]
    rw [Finset.filter_union, Finset.card_union_of_disjoint (ij.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [ed] at bd
  linarith

/-- The product bound on the two exclusive parts forces small intersection. -/
lemma common_cap (n d c : ℕ) (hd : 2*d ≤ n) (hc : c ≤ d)
    (h : n^2 < 50*(n/2-d)*(d-c)) : 32*c < 7*n := by
  set x := n/2-d
  set y := d-c
  by_contra! bad
  have sum : 32*(x+y) ≤ 9*n := by omega
  have E := Nat.pow_le_pow_left sum 2
  have am : 4*x*y ≤ (x+y)^2 := by
    have g : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast g
  linarith [Nat.zero_le (n^2)]

end SparseHalfCompletion

namespace SparseHalfCompletion

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma charge (h : G.CliqueFree 3) (c : G.Coloring (Fin 3)) (u w z : V)
    (hz : z ∈ G.neighborFinset w) :
    #((G.neighborFinset u).filter (G.Adj z)) +
      #((G.neighborFinset u \ G.neighborFinset w).filter (fun y => c y = c z)) ≤
      #(G.neighborFinset u \ G.neighborFinset w) := by
  let A := (G.neighborFinset u).filter (G.Adj z)
  let B := (G.neighborFinset u \ G.neighborFinset w).filter (fun y => c y = c z)
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hb
    exact c.valid (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hb).2.symm
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  apply Finset.union_subset _ (Finset.filter_subset _ _)
  intro y hy
  obtain ⟨yu,zy⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_sdiff.mpr ⟨yu, fun yw =>
    OMA.R_Erdos128_erdos_128_R3_H1_R2.IndependenceBound.not_adj_of_cliqueFree_three h ((G.mem_neighborFinset w z).mp hz) zy ((G.mem_neighborFinset w y).mp yw)⟩

lemma charges (h : G.CliqueFree 3) (c : G.Coloring (Fin 3)) (u w : V) (J : Finset V)
    (s : J ⊆ G.neighborFinset w \ G.neighborFinset u)
    (e : Fintype.card V ^ 2 < 50 * ∑ z ∈ J, #((G.neighborFinset u).filter (G.Adj z))) :
    Fintype.card V ^ 2 +
      50 * (∑ z ∈ J, #((G.neighborFinset u \ G.neighborFinset w).filter (fun y => c y = c z))) <
      50 * J.card * #(G.neighborFinset u \ G.neighborFinset w) := by
  have le := Finset.sum_le_sum (s := J)
    (fun z hz => charge h c u w z (Finset.mem_sdiff.mp (s hz)).1)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at le
  linarith

lemma select_cap (h : G.CliqueFree 3) (c : G.Coloring (Fin 3)) (u w : V)
    (hd : 2 * (G.neighborFinset u).card ≤ Fintype.card V)
    (hu : Fintype.card V ≤ 2 * (G.neighborFinset u ∪ G.neighborFinset w).card)
    (hard : ∀ J : Finset V, J ⊆ G.neighborFinset w \ G.neighborFinset u →
      Fintype.card V ≤ 2 * ((G.neighborFinset u).card + J.card) + 1 →
      Fintype.card V ^ 2 < 50 * ∑ z ∈ J, #((G.neighborFinset u).filter (G.Adj z))) :
    32 * (G.neighborFinset u ∩ G.neighborFinset w).card < 7 * Fintype.card V := by
  let A := G.neighborFinset u
  let B := G.neighborFinset w
  let r := Fintype.card V / 2 - A.card
  have enough : r ≤ (B \ A).card := by
    have eq := Finset.card_sdiff_add_card_inter B A
    have eq' := Finset.card_union_add_card_inter A B
    rw [Finset.inter_comm] at eq
    change Fintype.card V ≤ 2 * (A ∪ B).card at hu
    dsimp [r]; omega
  obtain ⟨J,s,ej⟩ := Finset.exists_subset_card_eq enough
  have full : Fintype.card V ≤ 2*(A.card+J.card)+1 := by dsimp [r] at ej; omega
  have f := charges h c u w J s (hard J s full)
  have cut : Fintype.card V ^ 2 < 50*r*(A \ B).card := by rw [← ej]; exact lt_of_le_of_lt (Nat.le_add_right _ _) f
  have sub : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have eq : (A \ B).card = A.card - (A ∩ B).card := by
    have := Finset.card_sdiff_add_card_inter A B
    omega
  rw [eq] at cut
  exact common_cap _ A.card _ hd sub cut

variable (G)
/-- The supports in C reconstruct each neighborhood by disjointness. -/
lemma encode (h : G.CliqueFree 3) (c : G.Coloring (Fin 3))
    (sat : ∀ u v, c u ≠ c v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (A B C : Finset V) (ab : Disjoint A B)
    (part : A ∪ (B ∪ C) = Finset.univ)
    (same : ∀ x y, c x = c y ↔ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C)) :
    let M (v : V) := G.neighborFinset v ∩ C
    ∀ v, G.neighborFinset v =
      if v ∈ C then Finset.univ.filter (fun u => v ∈ M u)
      else M v ∪ ((if v ∈ A then B else A).filter (fun u => Disjoint (M v) (M u))) := by
  intro M v
  have all (u : V) : u ∈ A ∨ u ∈ B ∨ u ∈ C := by
    rw [← Finset.mem_union, ← Finset.mem_union, part]
    exact Finset.mem_univ _
  by_cases hv : v ∈ C
  · rw [if_pos hv]
    ext u
    simp [M,hv,G.adj_comm]
  rw [if_neg hv]
  let X := if v ∈ A then B else A
  have cross (u : V) (hu : u ∈ X) : c v ≠ c u ∧
      ∀ z, G.Adj v z → G.Adj u z → z ∈ C := by
    have dis := Finset.disjoint_left.mp ab
    have groups : (v ∈ A ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ A) := by
      dsimp [X] at hu
      have := all v
      split at hu <;> tauto
    constructor
    · rw [Ne, same]
      rcases groups with ⟨va,ub⟩|⟨vb,ua⟩
      · have nv := dis va; have nu : u ∉ A := fun x => dis x ub; tauto
      · have nu := dis ua; have nv : v ∉ A := fun x => dis x vb; tauto
    · intro z vz uz
      have vne := c.valid vz
      have une := c.valid uz
      rw [Ne,same] at vne une
      have := all z
      tauto
  ext u
  change u ∈ G.neighborFinset v ↔ u ∈ M v ∪ X.filter (fun y => Disjoint (M v) (M y))
  rw [Finset.mem_union, Finset.mem_filter, G.mem_neighborFinset]
  constructor
  · intro vu
    by_cases uc : u ∈ C
    · exact Or.inl (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vu,uc⟩)
    have ne := c.valid vu
    rw [Ne, same] at ne
    have hx : u ∈ X := by
      have av := all v; have au := all u
      dsimp [X]
      split <;> tauto
    right
    refine ⟨hx,Finset.disjoint_left.mpr ?_⟩
    intro z vz uz
    exact OMA.R_Erdos128_erdos_128_R3_H1_R2.IndependenceBound.not_adj_of_cliqueFree_three h vu ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp uz).1)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp vz).1)
  · rintro (mem|⟨ux,dis⟩)
    · exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp mem).1
    by_contra bad
    obtain ⟨ne,cover⟩ := cross u ux
    obtain ⟨z,vz,uz⟩ := sat v u ne bad
    have zc := cover z vz uz
    exact Finset.disjoint_left.mp dis
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vz,zc⟩)
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uz,zc⟩)

/-- If one color suffices for a completion, subtract every pair of that color. -/
lemma color_budget (h : G.CliqueFree 3) (c : G.Coloring (Fin 3)) (P : Finset V)
    (mono : ∀ x ∈ P, ∀ y ∈ P, c x = c y) (u w : V)
    (hard : ∀ J : Finset V, J ⊆ G.neighborFinset w \ G.neighborFinset u →
      Fintype.card V ≤ 2 * ((G.neighborFinset u).card + J.card) + 1 →
      Fintype.card V ^ 2 < 50 * ∑ z ∈ J, #((G.neighborFinset u).filter (G.Adj z))) :
    let k := Fintype.card V / 2 - #(G.neighborFinset u)
    let X := G.neighborFinset u \ G.neighborFinset w
    k ≤ #((G.neighborFinset w \ G.neighborFinset u) ∩ P) →
    Fintype.card V ^ 2 + 50*k * #(X ∩ P) < 50*k * #X := by
  intro k X hk
  obtain ⟨J,s,eq⟩ := Finset.exists_subset_card_eq hk
  have hJ := s.trans Finset.inter_subset_left
  have full : Fintype.card V ≤ 2 * ((G.neighborFinset u).card + J.card) + 1 := by
    dsimp only [k] at eq; omega
  have bd := charges h c u w J hJ (hard J hJ full)
  have cost : J.card * #(X ∩ P) ≤ ∑ z ∈ J, #(X.filter (fun y => c y = c z)) := by
    rw [← show ∑ _z ∈ J, #(X ∩ P) = J.card * #(X ∩ P) by simp]
    refine Finset.sum_le_sum fun z hz => Finset.card_le_card ?_
    intro y hy
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨a,mono _ b _ (Finset.mem_inter.mp (s hz)).2⟩
  rw [← eq]
  dsimp [X] at *
  linarith

/-- Double count incidences outside one neighborhood within a color class. -/
lemma within_bound (P : Finset V) (u : V) (hu : u ∈ P)
    (sm : ∀ v ∈ P, 2 * #(G.neighborFinset u ∪ G.neighborFinset v) < Fintype.card V) :
    2 * (#P * #(G.neighborFinset u) +
      ∑ z ∈ (G.neighborFinset u)ᶜ, #(P.filter (G.Adj z))) < Fintype.card V * #P := by
  have eq : ∑ z ∈ (G.neighborFinset u)ᶜ, #(P.filter (G.Adj z)) =
      ∑ v ∈ P, #(G.neighborFinset v \ G.neighborFinset u) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [← Finset.card_filter]
    congr 1
    ext z
    simp [G.adj_comm, and_comm]
  have h := Finset.sum_lt_sum_of_nonempty (s := P) ⟨u,hu⟩ sm
  have E (v : V) : #(G.neighborFinset u ∪ G.neighborFinset v) =
      #(G.neighborFinset u) + #(G.neighborFinset v \ G.neighborFinset u) := by
    have e := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset u)
    rw [Finset.inter_comm] at e
    have := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    omega
  simp_rw [E] at h
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,smul_eq_mul,
    smul_eq_mul, mul_comm P.card (Fintype.card V)] at h
  rw [eq]
  exact h

end SparseHalfCompletion

namespace OMA.R_Erdos128_erdos_128_R3_H1_R2_H1_R1

open SparseHalfCompletion

/-- Large unions within a single part. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A B C : Finset V) (M R : V → Finset V),
  let n := Fintype.card V
  let same (x y : V) := (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C)
  let D (I : Finset V) (z : V) := #(I.filter (fun x => x ∈ R z))
  let E (I J : Finset V) := ∑ z ∈ J, D I z
  let dev (I J : Finset V) (d : ℕ) := ∑ z ∈ J, ((D I z - d) + (d - D I z))
  4 ∣ n → Disjoint A B → Disjoint A C → Disjoint B C → A ∪ (B ∪ C) = Finset.univ →
  #C ≤ #B → #B ≤ #A →
  (∀ v, M v ⊆ C) → (∀ v ∈ C, M v = ∅) →
  (∀ v, R v = if v ∈ C then Finset.univ.filter (fun u => v ∈ M u)
    else M v ∪ ((if v ∈ A then B else A).filter (fun u => Disjoint (M v) (M u)))) →
  (∀ x y, ¬ same x y → y ∉ R x → (R x ∩ R y).Nonempty) →
  (∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, y ∉ R x) →
    5*X.card < 2*n ∧ (X.Nonempty → 23*X.card + 2*n < 25*(X.biUnion R).card)) →
  (∃ τ : Equiv.Perm V, (∀ x, τ (τ x) = x) ∧ ∀ x, τ x ∈ R x) →
  (∀ U : Finset V, 24*U.card ≤ n → ∃ σ : Equiv.Perm {x : V // x ∉ U},
    ∀ x, (σ x).val ∈ R x.val) →
  (∃ i j l : ℕ, 6*n^2 + 3*n*(3*A.card-n) + 12*(3*A.card-n)^2 +
    50*(dev A B i + dev A C j) + 25*dev B C l < 50*(E A B + E A C + E B C)) →
  (∀ u w, n ≤ 2 * #(R u ∪ R w) →
    32 * #(R u ∩ R w) < 7*n ∧
    ∃ d : ℕ, n^2 + 50*(#(R w \ R u) - (n/2 - #(R u)))*d <
      50 * ∑ z ∈ R w \ R u, min (D (R u) z) d) →
  (∀ u w (P : Finset V), P = A ∨ P = B ∨ P = C →
    let k := n/2 - #(R u)
    k ≤ #((R w \ R u) ∩ P) →
      n^2 + 50*k * #((R u \ R w) ∩ P) < 50*k * #(R u \ R w)) →
  (∃ u w, same u w ∧ n ≤ 2 * #(R u ∪ R w)) →
  ∃ I J : Finset V, I ⊆ A ∧ J ⊆ B ∧ I.card + J.card ≤ n/2 ∧
    n/2 ≤ I.card + J.card + C.card ∧ ∀ d : ℕ,
    50 * (E I J + ∑ z ∈ C, min (D (I ∪ J) z) d) ≤
      n^2 + 50*(#C - (n/2 - (#I + #J)))*d

/-- All within-part unions are small. A large union across parts comes
from two intersecting supports. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (A B C : Finset V) (M R : V → Finset V),
  let n := Fintype.card V
  let same (x y : V) := (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C)
  let D (I : Finset V) (z : V) := #(I.filter (fun x => x ∈ R z))
  let E (I J : Finset V) := ∑ z ∈ J, D I z
  let dev (I J : Finset V) (d : ℕ) := ∑ z ∈ J, ((D I z - d) + (d - D I z))
  4 ∣ n → Disjoint A B → Disjoint A C → Disjoint B C → A ∪ (B ∪ C) = Finset.univ →
  #C ≤ #B → #B ≤ #A →
  (∀ v, M v ⊆ C) → (∀ v ∈ C, M v = ∅) →
  (∀ v, R v = if v ∈ C then Finset.univ.filter (fun u => v ∈ M u)
    else M v ∪ ((if v ∈ A then B else A).filter (fun u => Disjoint (M v) (M u)))) →
  (∀ x y, ¬ same x y → y ∉ R x → (R x ∩ R y).Nonempty) →
  (∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, y ∉ R x) →
    5*X.card < 2*n ∧ (X.Nonempty → 23*X.card + 2*n < 25*(X.biUnion R).card)) →
  (∃ τ : Equiv.Perm V, (∀ x, τ (τ x) = x) ∧ ∀ x, τ x ∈ R x) →
  (∀ U : Finset V, 24*U.card ≤ n → ∃ σ : Equiv.Perm {x : V // x ∉ U},
    ∀ x, (σ x).val ∈ R x.val) →
  (∃ i j l : ℕ, 6*n^2 + 3*n*(3*A.card-n) + 12*(3*A.card-n)^2 +
    50*(dev A B i + dev A C j) + 25*dev B C l < 50*(E A B + E A C + E B C)) →
  (∀ u w, n ≤ 2 * #(R u ∪ R w) →
    32 * #(R u ∩ R w) < 7*n ∧
    ∃ d : ℕ, n^2 + 50*(#(R w \ R u) - (n/2 - #(R u)))*d <
      50 * ∑ z ∈ R w \ R u, min (D (R u) z) d) →
  (∀ u w, same u w → 2 * #(R u ∪ R w) < n) →
  (∀ (P : Finset V), P = A ∨ P = B ∨ P = C → ∀ u ∈ P,
    2 * (#P * #(R u) + ∑ z ∈ (R u)ᶜ, D P z) < n * #P) →
  (∃ u w, ¬ same u w ∧ (R u ∩ R w).Nonempty ∧ n ≤ 2 * #(R u ∪ R w)) →
  ∃ I J : Finset V, I ⊆ A ∧ J ⊆ B ∧ I.card + J.card ≤ n/2 ∧
    n/2 ≤ I.card + J.card + C.card ∧ ∀ d : ℕ,
    50 * (E I J + ∑ z ∈ C, min (D (I ∪ J) z) d) ≤
      n^2 + 50*(#C - (n/2 - (#I + #J)))*d

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R2.H1 := by
  intro h₁ h₂
  unfold OMA.R_Erdos128_erdos_128_R3_H1_R2.H1
  intro V _ _ G _ c tf ev sat alpha expand matchG robust witness hard
  by_contra bad
  push Not at bad
  obtain ⟨A,B,C,ab,ac,bc,ia,ib,ic,part,ord,ord',same⟩ := partitions G c
  let n := Fintype.card V
  let R (v : V) := G.neighborFinset v
  let M (v : V) := R v ∩ C
  have row (v) : M v ⊆ C := Finset.inter_subset_right
  have empty (v) (hv : v ∈ C) : M v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨e,h⟩ := Finset.mem_inter.mp hu
    have vu := (G.mem_neighborFinset v u).mp e
    exact ic hv h vu.ne vu
  have enc := encode G tf c sat A B C ab part same
  have common (u v) (h : c u ≠ c v) (g : v ∉ R u) : (R u ∩ R v).Nonempty := by
    obtain ⟨w,x,y⟩ := sat u v h (fun uv => g ((G.mem_neighborFinset u v).mpr uv))
    exact ⟨w,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr x,(G.mem_neighborFinset _ _).mpr y⟩⟩
  have independent (X : Finset V) (h : ∀ x ∈ X, ∀ y ∈ X, y ∉ R x) :
      5*X.card < 2*n ∧ (X.Nonempty → 23*X.card+2*n < 25*(X.biUnion R).card) := by
    have ind : G.IsIndepSet (X : Set V) := fun x hx y hy _ xy =>
      h x hx y hy ((G.mem_neighborFinset x y).mpr xy)
    refine ⟨by simpa only [Set.ncard_coe_finset] using alpha _ ind, ?_⟩
    intro non
    have w : {v : V | ∃ u ∈ X, G.Adj u v} = (X.biUnion R : Set V) := by
      ext v
      simp [R]
    have lo := expand X non ind
    rwa [w,Set.ncard_coe_finset] at lo
  have perm : ∃ τ : Equiv.Perm V, (∀ x, τ (τ x) = x) ∧ ∀ x, τ x ∈ R x := by
    simpa only [R, SimpleGraph.mem_neighborFinset] using matchG
  have del (U : Finset V) (hU : 24*U.card ≤ n) :
      ∃ σ : Equiv.Perm {x : V // x ∉ U}, ∀ x, (σ x).val ∈ R x.val := by
    simpa only [R, SimpleGraph.mem_neighborFinset] using robust U hU
  have dens := density G A B C bad ev alpha ab ac bc ia ib ic part ord ord'
  rw [edge_partition G A B C ab ac bc ia ib ic part] at dens
  have cap (u w) (h : n ≤ 2 * #(R u ∪ R w)) :
      32 * #(R u ∩ R w) < 7*n ∧
      ∃ d : ℕ, n^2 + 50*(#(R w \ R u) - (n/2 - #(R u)))*d <
        50 * ∑ z ∈ R w \ R u, min (#((R u).filter (G.Adj z))) d := by
    have e := Finset.card_sdiff_add_card_inter (R w) (R u)
    have e' := Finset.card_union_add_card_inter (R u) (R w)
    rw [Finset.inter_comm] at e
    have bound : 2 * #(R u) ≤ n := by
      by_contra! high
      have a := hard u w ∅ (Finset.empty_subset _) (by change n ≤ 2*(#(R u)+_) + 1; omega)
      simp at a
    refine ⟨select_cap tf c u w bound h (hard u w),?_⟩
    refine clipped (R w \ R u) (fun z => #((R u).filter (G.Adj z))) (n/2 - #(R u))
      (n^2) (by omega) (fun T ht eq => hard u w T ht ?_)
    change n ≤ 2*(#(R u) + T.card) + 1
    omega
  have kernel (x : V) (X : Finset V) : X.filter (fun y => y ∈ R x) = X.filter (G.Adj x) := by
    ext y
    simp [R]
  have link (x y : V) (hne : ¬ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C))) :
      y ∉ R x → (R x ∩ R y).Nonempty := common x y (fun eq => hne ((same x y).mp eq))
  have mono (P : Finset V) (h : P = A ∨ P = B ∨ P = C) :
      ∀ x ∈ P, ∀ y ∈ P, c x = c y := by
    intro x hx y hy
    rw [same]
    rcases h with rfl|rfl|rfl <;> tauto
  have goal : ∃ I J : Finset V, I ⊆ A ∧ J ⊆ B ∧ I.card + J.card ≤ n/2 ∧
      n/2 ≤ I.card + J.card + C.card ∧ ∀ d : ℕ,
      50 * ((∑ v ∈ J, #(I.filter (G.Adj v))) +
        ∑ v ∈ C, min (#((I ∪ J).filter (G.Adj v))) d) ≤
        n^2 + 50*(#C - (n/2 - (#I + #J)))*d := by
    by_cases pair : ∃ u w, c u = c w ∧ n ≤ 2 * #(R u ∪ R w)
    · obtain ⟨u,w,eq,h⟩ := pair
      have go := h₁ V A B C M R ev ab ac bc part ord ord' row empty enc link independent perm del
      simp only [kernel] at go
      exact go dens cap (fun u w P e => color_budget G tf c P (mono P e) u w (hard u w)) ⟨u,w,(same u w).mp eq,h⟩
    push Not at pair
    obtain ⟨u,w,miss,large⟩ := witness
    have ne : c u ≠ c w := fun h => (pair u w h).not_ge large
    have go := h₂ V A B C M R ev ab ac bc part ord ord' row empty enc link independent perm del
    simp only [kernel] at go
    exact go dens cap (fun x y h => pair x y ((same x y).mpr h))
      (fun P e v hv => within_bound G P v hv (fun z hz => pair v z (mono P e v hv z hz)))
      ⟨u,w,fun h => ne ((same u w).mpr h),common u w ne
        (fun e => miss ((G.mem_neighborFinset u w).mp e)),large⟩
  obtain ⟨I,J,s,t,f,r,b⟩ := goal
  obtain ⟨S,size,le⟩ := cheap_fill G A B C ab ac bc ia ib ic I J s t f r b
  exact (bad S size).not_ge le

end OMA.R_Erdos128_erdos_128_R3_H1_R2_H1_R1
