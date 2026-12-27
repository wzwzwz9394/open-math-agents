import OMAStatements.S_truncated_octahedron_clusters_most_contacts

-- Credit: @drdedge
-- Source: https://arxiv.org/abs/2609.31331 (Strachan, Theorem 6 and Conjecture 2)
-- Source: https://arxiv.org/abs/1611.06394 (Szalkai, Conjecture 1)
-- Source: https://github.com/DelicateNorman/pc-90112/blob/main/proof.md
-- Xinglang Zhang and Zhiqing Cui, Contact numbers for arbitrary close-packed
-- layer sequences. We give a different row-count proof of their planar estimate
-- and an explicit error bound for their partition argument.
-- The two geometric steps separate the existence of layered maximizers
-- from a local comparison that permits new choices at each interface.

open Finset OMA.S_truncated_octahedron_clusters_most_contacts
namespace OMA.R_truncated_octahedron_clusters_most_contacts_R2

/-! The integer permutohedron lies in the slice of the four-dimensional
cube of side 3r with coordinate sum 6r. Cut off the six disjoint regions
where one pair has sum less than r. -/

private lemma perm_pair {i j : Fin 4} (h : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = i ∧ p 1 = j := by
  let t : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have h0 : t 0 = i := Equiv.swap_apply_left _ _
  have hn : 0 ≠ t.symm j := fun e => h (h0.symm.trans (by rw [e, t.apply_symm_apply]))
  refine ⟨(Equiv.swap 1 (t.symm j)).trans t, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hn, h0]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, t.apply_symm_apply]

private lemma perm_sum (p : Equiv.Perm (Fin 4)) (x : Fin 4 → ℕ) :
    x (p 0) + x (p 1) + x (p 2) + x (p 3) = x 0 + x 1 + x 2 + x 3 := by
  simpa only [Fin.sum_univ_four] using Equiv.sum_comp p x

private lemma sum_sq (n : ℕ) :
    6 * (∑ i ∈ range n, (i + 1)^2) = n * (n+1) * (2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

private lemma slice_count {r : ℕ} {T : Finset (Fin 4 → ℕ)}
    (hT : ∀ x, x ∈ T ↔ x 0 + x 1 + x 2 + x 3 = 6*r ∧ ∀ i, x i ≤ 3*r)
    (b : ℕ) (hb : b ≤ 3*r+1) :
    #{x ∈ T | x 0 + x 1 < b} = ∑ m ∈ range b, (m+1)^2 := by
  rw [← show {x ∈ T | x 0+x 1 ∈ range b} = {x ∈ T | x 0+x 1 < b} by simp]
  rw [← sum_card_fiberwise_eq_card_filter T (range b) (fun x => x 0 + x 1)]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have hcard : #(range (m+1) ×ˢ range (m+1)) = (m+1)^2 := by
    rw [card_product, card_range, sq]
  rw [← hcard]
  refine card_bij' (fun x _ => (x 0, 3*r - x 2))
    (fun uv _ => ![uv.1, m-uv.1, 3*r-uv.2, 3*r-(m-uv.2)]) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨hs, he⟩, heq⟩ := (mem_filter.mp hx).imp_left (hT x).mp
    have := he 3
    simp only [mem_product, mem_range]
    omega
  · rintro ⟨u,v⟩ huv
    simp only [mem_product, mem_range] at huv
    simp only [mem_filter, hT]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change u+(m-u)+(3*r-v)+(3*r-(m-v)) = 6*r
      omega
    · intro i
      fin_cases i <;> simp <;> omega
    · change u + (m-u) = m
      omega
  · intro x hx
    obtain ⟨⟨hs, he⟩, heq⟩ := (mem_filter.mp hx).imp_left (hT x).mp
    have := he 2
    have := he 3
    funext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨u,v⟩ huv
    simp only [mem_product, mem_range] at huv
    simp
    omega

private lemma cube_count {r : ℕ} {T : Finset (Fin 4 → ℕ)}
    (hT : ∀ x, x ∈ T ↔ x 0 + x 1 + x 2 + x 3 = 6*r ∧ ∀ i, x i ≤ 3*r) :
    T.card = 18*r^3+18*r^2+7*r+1 := by
  have flip : #{x ∈ T | ¬ x 0 + x 1 < 3*r+1} = #{x ∈ T | x 0 + x 1 < 3*r} := by
    let f : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun x => ![x 2,x 3,x 0,x 1]
    have hf (x : Fin 4 → ℕ) (hx : x ∈ T) : f x ∈ T := by
      obtain ⟨hs,hm⟩ := (hT x).mp hx
      apply (hT (f x)).mpr
      constructor
      · change x 2 + x 3 + x 0 + x 1 = 6*r
        omega
      · intro i
        fin_cases i <;> exact hm _
    have inv (x : Fin 4 → ℕ) : f (f x) = x := by funext i; fin_cases i <;> rfl
    refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_ (fun x _ => inv x) (fun x _ => inv x)
    · intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hf x h, ?_⟩
      change x 2 + x 3 < 3*r
      have := ((hT x).mp h).1
      omega
    · intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hf x h, ?_⟩
      change ¬ x 2 + x 3 < 3*r + 1
      have := ((hT x).mp h).1
      omega
  have hc := card_filter_add_card_filter_not (s := T) (fun x => x 0 + x 1 < 3*r+1)
  rw [flip, slice_count hT _ le_rfl, slice_count hT _ (by omega), sum_range_succ] at hc
  have eq : (3*r)*(3*r+1)*(2*(3*r)+1) + 3*(3*r+1)^2 =
      3*(18*r^3+18*r^2+7*r+1) := by ring
  have := sum_sq (3*r)
  omega

private lemma unique_cut {r : ℕ} {x : Fin 4 → ℕ}
    (hx : x 0 + x 1 + x 2 + x 3 = 6*r ∧ ∀ i, x i ≤ 3*r)
    {i j l : Fin 4} (hij : i≠j) (h : x i + x j < r) (hl : x l < r) : l=i ∨ l=j := by
  obtain ⟨p,hi,hj⟩ := perm_pair hij
  have hs := (perm_sum p x).trans hx.1
  rw [hi,hj] at hs
  have h2 := hx.2 (p 2)
  have h3 := hx.2 (p 3)
  obtain ⟨a,rfl⟩ := p.surjective l
  fin_cases a
  · exact Or.inl hi
  · exact Or.inr hj
  · change x (p 2) < r at hl
    omega
  · change x (p 3) < r at hl
    omega

private lemma cuts_count {r : ℕ} {T : Finset (Fin 4 → ℕ)}
    (hT : ∀ x, x ∈ T ↔ x 0+x 1+x 2+x 3 = 6*r ∧ ∀ i, x i ≤ 3*r) :
    #{x ∈ T | ∀ i j, i ≠ j → r ≤ x i + x j} = 16*r^3 + 15*r^2 + 6*r + 1 := by
  let D := (univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2
  let C := fun p : Fin 4 × Fin 4 => T.filter fun x => x p.1 + x p.2 < r
  have hD : D.card = 6 := by decide
  have hd : (↑D : Set _).PairwiseDisjoint C := by
    rw [Finset.pairwiseDisjoint_iff]
    rintro ⟨i,j⟩ hp ⟨k,l⟩ hq ⟨x,hx⟩
    have hi : i < j := (mem_filter.mp hp).2
    have hk : k < l := (mem_filter.mp hq).2
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    have hs := (hT x).mp (mem_filter.mp ha).1
    have h : x i + x j < r := (mem_filter.mp ha).2
    have h' : x k + x l < r := (mem_filter.mp hb).2
    have h1 := unique_cut (l := k) hs hi.ne h (by omega)
    have h2 := unique_cut (l := l) hs hi.ne h (by omega)
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hc (p : Fin 4 × Fin 4) (hp : p ∈ D) :
      (C p).card = ∑ m ∈ range r, (m+1)^2 := by
    have hp' : p.1 < p.2 := (mem_filter.mp hp).2
    obtain ⟨σ,h0,h1⟩ := perm_pair hp'.ne
    have perm (x : Fin 4 → ℕ) (hx : x ∈ T) (π : Equiv.Perm (Fin 4)) : x ∘ π ∈ T := by
      obtain ⟨hs,hm⟩ := (hT x).mp hx
      exact (hT _).mpr ⟨(perm_sum π x).trans hs,fun i => hm (π i)⟩
    rw [← slice_count hT r (by omega)]
    refine card_bij' (fun x _ => x ∘ σ) (fun x _ => x ∘ σ.symm) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨perm _ ha _,by simpa only [Function.comp_apply, h0, h1] using hb⟩
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨perm _ ha _,?_⟩
      simpa only [Function.comp_apply, ← h0, ← h1, Equiv.symm_apply_apply] using hb
    · intro x _
      funext i
      simp
    · intro x _
      funext i
      simp
  have hu : {x ∈ T | ¬ ∀ i j, i ≠ j → r ≤ x i + x j} = D.biUnion C := by
    ext x
    simp only [D,C,mem_filter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨hx,hn⟩
      push Not at hn
      obtain ⟨i,j,hij,h⟩ := hn
      rcases hij.lt_or_gt with lt|gt
      · exact ⟨(i,j),lt,hx,h⟩
      · exact ⟨(j,i),gt,hx,by simpa only [add_comm] using h⟩
    · rintro ⟨p,hp,hx,hb⟩
      exact ⟨hx, fun h => hb.not_ge (h _ _ hp.ne)⟩
  have hh := card_filter_add_card_filter_not (s := T) (fun x => ∀ i j, i ≠ j → r ≤ x i + x j)
  rw [hu, card_biUnion hd, sum_congr rfl hc, sum_const, hD, smul_eq_mul,
    sum_sq, cube_count hT] at hh
  apply Nat.add_right_cancel (m := r*(r+1)*(2*r+1))
  rw [hh]
  ring

/-- Forgetting two coordinates gives a square minus two disjoint triangles. -/
private lemma projection_count (r : ℕ) :
    #{p ∈ range (3*r+1) ×ˢ range (3*r+1) | r ≤ p.1+p.2 ∧ p.1+p.2 ≤ 5*r}
      = 8*r^2+5*r+1 := by
  let T := range (3*r+1) ×ˢ range (3*r+1)
  let A := T.filter fun p => p.1+p.2 < r
  let B := T.filter fun p => 5*r < p.1+p.2
  have eq : #A = #B := by
    let f := fun p : ℕ × ℕ => (3*r-p.1,3*r-p.2)
    refine card_bij' (fun p _ => f p) (fun p _ => f p) ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨x,y⟩ h
      simp only [A,B,T,f,mem_filter,mem_product,mem_range,Prod.mk.injEq] at *
      omega
  have hc : #A = ∑ i ∈ range r, (i+1) := by
    rw [show A = {p ∈ T | p.1+p.2 ∈ range r} by simp [A]]
    rw [← sum_card_fiberwise_eq_card_filter T (range r) (fun p => p.1+p.2)]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [← card_range (m+1)]
    refine card_bij' (fun p _ => p.1) (fun i _ => (i,m-i)) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ h
      simp only [T,mem_filter,mem_product,mem_range] at *
      omega
    · intro i hi
      simp only [T,mem_filter,mem_product,mem_range] at *
      omega
    · rintro ⟨a,b⟩ h
      change (a,m-a) = (a,b)
      have H : a+b=m := (mem_filter.mp h).2
      rw [← H, Nat.add_sub_cancel_left]
    · intro i _
      rfl
  have hs (n : ℕ) : 2 * (∑ i ∈ range n, (i+1)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro p hp hq
    have h := (mem_filter.mp hp).2
    have h' := (mem_filter.mp hq).2
    omega
  have hu : {p ∈ T | ¬ (r ≤ p.1+p.2 ∧ p.1+p.2 ≤ 5*r)} = A ∪ B := by
    ext p
    simp only [A,B,mem_filter,mem_union]
    by_cases h : p ∈ T <;> simp [h]
    omega
  have ht := card_filter_add_card_filter_not (s := T) (fun p => r ≤ p.1+p.2 ∧ p.1+p.2 ≤ 5*r)
  rw [hu, card_union_of_disjoint hd, ← eq, ← two_mul, hc, hs, show T.card = (3*r+1)^2 by
     simp [T,sq]] at ht
  exact Nat.add_right_cancel (ht.trans (show (3*r+1)^2 = (8*r^2+5*r+1)+r*(r+1) by ring))

/-- On each line parallel to the first root, only the last point has
no successor. Compare two points with common final coordinates. -/
private lemma next_point {r : ℕ} {S : Finset (Fin 4 → ℕ)}
    (hs : ∀ x, x ∈ S ↔
      (x 0+x 1+x 2+x 3 = 6*r ∧ ∀ i, x i ≤ 3*r) ∧ (∀ i j, i≠j → r ≤ x i+x j))
    {x y : Fin 4 → ℕ} (hx : x ∈ S) (hy : y ∈ S) (he : x 2 = y 2)
    (hf : x 3 = y 3) (hlt : x 0 < y 0) :
    0 < x 1 ∧ ![x 0+1,x 1-1,x 2,x 3] ∈ S := by
  obtain ⟨⟨sx, mx⟩, ax⟩ := (hs x).mp hx
  obtain ⟨⟨sy, my⟩, ay⟩ := (hs y).mp hy
  let z := ![x 0+1,x 1-1,x 2,x 3]
  have hz : z 0+z 1 = x 0+x 1 := by change (x 0+1)+(x 1-1)=_; omega
  have lower (i : Fin 4) (hi : i ≠ 1) : x i ≤ z i := by
    fin_cases i
    · exact Nat.le_succ _
    · exact absurd rfl hi
    · exact le_rfl
    · exact le_rfl
  have upper (i : Fin 4) (hi : i ≠ 0) : y i ≤ z i := by
    fin_cases i
    · exact absurd rfl hi
    · change y 1 ≤ x 1 - 1
      omega
    · exact le_of_eq he.symm
    · exact le_of_eq hf.symm
  refine ⟨by omega,(hs z).mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · rw [hz]
    exact sx
  · intro i
    fin_cases i
    · exact Nat.le_trans hlt (my 0)
    · exact (Nat.sub_le (x 1) 1).trans (mx 1)
    · exact mx 2
    · exact mx 3
  · intro i j h
    by_cases a : i ≠ 1 ∧ j ≠ 1
    · exact (ax i j h).trans (Nat.add_le_add (lower i a.1) (lower j a.2))
    by_cases b : i ≠ 0 ∧ j ≠ 0
    · exact (ay i j h).trans (Nat.add_le_add (upper i b.1) (upper j b.2))
    have h01 := ax 0 1 (by decide)
    rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- The chosen orientation in one of the six root directions.
All directions have the same count by permuting coordinates. -/
private lemma cluster (r : ℕ) : ∃ (S A : Finset (Fin 4 → ℕ)),
    S.card = 16*r^3+15*r^2+6*r+1 ∧ A ⊆ S ∧ S.card ≤ A.card + (8*r^2+5*r+1) ∧
    (∀ x ∈ S, ∑ i, x i = 6*r) ∧
    (∀ x ∈ S, ∀ p : Equiv.Perm (Fin 4), x ∘ p ∈ S) ∧
    ∀ x ∈ A, 0 < x 1 ∧ ![x 0+1,x 1-1,x 2,x 3] ∈ S := by
  let T := (Fintype.piFinset (fun _ : Fin 4 => range (3*r+1))).filter
    fun x => x 0+x 1+x 2+x 3 = 6*r
  let S := T.filter fun x => ∀ i j, i≠j → r ≤ x i + x j
  let P := fun x : Fin 4 → ℕ => 0 < x 1 ∧ ![x 0+1,x 1-1,x 2,x 3] ∈ S
  let A := S.filter P
  have hT (x) : x ∈ T ↔ x 0+x 1+x 2+x 3 = 6*r ∧ ∀ i, x i ≤ 3*r := by
    simp only [T,mem_filter,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff,and_comm]
  have hs (x) : x ∈ S ↔ (x 0+x 1+x 2+x 3 = 6*r ∧ ∀ i, x i ≤ 3*r) ∧
      (∀ i j, i≠j → r ≤ x i+x j) := by simp only [S,mem_filter,hT]
  refine ⟨S,A,cuts_count hT,filter_subset _ _,?_,?_,?_,fun x hx => (mem_filter.mp hx).2⟩
  · let F := S.filter fun x => ¬ P x
    let Q := (range (3*r+1) ×ˢ range (3*r+1)).filter fun p => r ≤ p.1+p.2 ∧ p.1+p.2 ≤ 5*r
    have hF : F.card ≤ Q.card := by
      apply card_le_card_of_injOn (fun x => (x 2,x 3))
      · intro x hx
        obtain ⟨⟨h,m⟩,a⟩ := (hs x).mp (mem_filter.mp hx).1
        simp only [Q,mem_coe,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
        have := a 0 1 (by decide)
        exact ⟨⟨m 2,m 3⟩,a 2 3 (by decide),by omega⟩
      · intro x hx y hy e
        obtain ⟨ax,fx⟩ := mem_filter.mp hx
        obtain ⟨ay,fy⟩ := mem_filter.mp hy
        obtain ⟨h2,h3⟩ := Prod.mk.inj e
        have l : ¬ x 0 < y 0 := fun h => fx (next_point hs ax ay h2 h3 h)
        have u : ¬ y 0 < x 0 := fun h => fy (next_point hs ay ax h2.symm h3.symm h)
        have sx := ((hs x).mp ax).1.1
        have sy := ((hs y).mp ay).1.1
        funext i
        fin_cases i <;> simp <;> omega
    have hq : Q.card = 8*r^2+5*r+1 := projection_count r
    have hsum : A.card + F.card = S.card := card_filter_add_card_filter_not P
    omega
  · intro x hx
    rw [Fin.sum_univ_four]
    exact ((hs x).mp hx).1.1
  · intro x hx p
    obtain ⟨⟨h,m⟩,a⟩ := (hs x).mp hx
    exact (hs _).mpr ⟨⟨(perm_sum p x).trans h,fun i => m _⟩,
      fun i j hij => a _ _ (p.injective.ne hij)⟩

/-- Pair sums give a scaled isometry on a constant-sum hyperplane in four space. -/
private lemma coords :
    ∃ φ : (Fin 4 → ℕ) → Fin 3 → ℝ, ∀ x y : Fin 4 → ℕ,
    (∑ i, x i) = ∑ i, y i →
    2 * sqDist (φ x) (φ y) = ∑ i, ((x i : ℝ) - y i)^2 := by
  refine ⟨fun x i => ((x 0 : ℝ) + x i.succ) / Real.sqrt 2, ?_⟩
  intro x y hs
  rw [Fin.sum_univ_four,Fin.sum_univ_four] at hs
  have H : (x 0 : ℝ) + x 1 + x 2 + x 3 = y 0 + (y 1 : ℝ) + y 2 + y 3 := by exact_mod_cast hs
  simp only [sqDist,Fin.sum_univ_three,Fin.sum_univ_four,← sub_div,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change 2 * (((x 0 : ℝ)+x 1 - (y 0 + (y 1 : ℝ)))^2 / 2 +
    ((x 0 : ℝ)+x 2 - (y 0 + (y 2 : ℝ)))^2 / 2 +
    ((x 0 : ℝ)+x 3 - (y 0 + (y 3 : ℝ)))^2 / 2) = _
  linear_combination 2 * ((x 0 : ℝ) - y 0) * H

private lemma exists_less {x y : Fin 4 → ℕ}
    (hs : (∑ i, x i) = ∑ i, y i) (ne : x ≠ y) : ∃ i, x i < y i := by
  by_contra! h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact hs.not_gt (sum_lt_sum (fun j _ => h j)
    ⟨i, mem_univ i, lt_of_le_of_ne (h i) hi.symm⟩)

private lemma lattice_separation {x y : Fin 4 → ℕ}
    (hs : (∑ i, x i) = ∑ i, y i) (ne : x ≠ y) :
    2 ≤ ∑ i, ((x i : ℝ)-y i)^2 := by
  obtain ⟨i,hi⟩ := exists_less hs ne
  obtain ⟨j,hj⟩ := exists_less hs.symm ne.symm
  have hij : i ≠ j := by rintro rfl; exact hi.not_ge hj.le
  have unit {a b : ℕ} (h : a < b) : 1 ≤ ((a : ℝ)-b)^2 := by
    have h' : (a : ℝ)+1 ≤ b := by exact_mod_cast h
    nlinarith only [h',sq_nonneg ((a : ℝ)-b+1)]
  calc
    2 ≤ ∑ l ∈ ({i,j} : Finset (Fin 4)), ((x l : ℝ)-y l)^2 := by
      rw [sum_pair hij, show (2:ℝ) = 1+1 by norm_num, sub_sq_comm (x j : ℝ) (y j : ℝ)]
      exact add_le_add (unit hi) (unit hj)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Orient the six root directions by increasing coordinate index.
After reordering a pair of endpoints, there is still only one possible
choice of its root direction. -/
private lemma edges_inj {V : Type} {n : ℕ} (a b : V → Fin n)
    (label : Fin n → Fin 4 → ℕ) (s t : V → Fin 4)
    (st : ∀ v, s v < t v)
    (inc : ∀ v i, label (a v) i < label (b v) i ↔ i = s v)
    (dec : ∀ v i, label (b v) i < label (a v) i ↔ i = t v)
    (joint : ∀ v w, s v = s w → t v = t w → a v = a w → v = w) :
    Function.Injective (fun v => (min (a v) (b v), max (a v) (b v))) := by
  intro v w h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have hp : a v = a w ∧ b v = b w ∨ a v = b w ∧ b v = a w := by
    rcases le_total (a v) (b v) with hv|hv <;> rcases le_total (a w) (b w) with hw|hw <;>
      simp [hv, hw] at h1 h2 <;> tauto
  have u := (inc v _).mpr rfl
  have d := (dec v _).mpr rfl
  rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb] at u d
    exact joint v w ((inc w _).mp u) ((dec w _).mp d) ha
  · rw [ha,hb] at u d
    have hl := st v
    rw [(dec w _).mp u, (inc w _).mp d] at hl
    exact absurd hl (st w).not_gt

private lemma sqDist_swap (x y : Fin 3 → ℝ) : sqDist x y = sqDist y x :=
  sum_congr rfl fun _ _ => sub_sq_comm _ _

private lemma order_formula (r : ℕ) :
    nk (r+1) = 16*r^3+15*r^2+6*r+1 := by
  have eq : (16 : ℤ) * ((r : ℤ)+1)^3 - 33 * ((r : ℤ)+1)^2 + 24*((r : ℤ)+1) - 6 =
      ((16*r^3+15*r^2+6*r+1 : ℕ) : ℤ) := by push_cast; ring
  unfold nk
  rw [Nat.cast_add,Nat.cast_one,eq,Int.toNat_natCast]

/-- Every successful shift contributes a contact in each of six
directions. Sending the endpoints to their sorted indices counts each
resulting unordered pair only once. -/
theorem realize (k : ℕ) (hk : 2 ≤ k) :
    ∃ x : Fin (nk k) → Fin 3 → ℝ, Packing x ∧
      6*(nk k : ℤ)-6*(8*(k : ℤ)^2-11*k+4) ≤ (contacts x : ℤ) := by
  classical
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = r+1 := ⟨k-1,by omega⟩
  obtain ⟨S,A,hN,hAS,hA,hsum,hperm,hstep⟩ := cluster r
  let n := nk (r+1)
  have hn : S.card = n := hN.trans (order_formula r).symm
  let e : ↥S ≃ Fin n := equivFinOfCardEq hn
  let row := fun i : Fin n => (e.symm i).val
  have total (i : Fin n) : ∑ j, row i j = 6*r := hsum _ (e.symm i).property
  obtain ⟨φ,iso⟩ := coords
  let X := fun i : Fin n => φ (row i)
  have dist (i j : Fin n) : 2 * sqDist (X i) (X j) = ∑ l, ((row i l : ℝ)-row j l)^2 :=
    iso _ _ ((total i).trans (total j).symm)
  refine ⟨X,?_,?_⟩
  · intro i j hij
    have hne : row i ≠ row j := fun eq => hij (e.symm.injective (Subtype.ext eq))
    have hd := lattice_separation ((total i).trans (total j).symm) hne
    rw [← dist] at hd
    linarith only [hd]
  let D := (univ : Finset (Fin 4 × Fin 4)).filter fun d => d.1 < d.2
  have hD : D.card = 6 := by decide
  have oriented (d : D) : d.val.1 < d.val.2 := (mem_filter.mp d.property).2
  choose σ h0 h1 using fun d : D => perm_pair (oriented d).ne
  let V := ↥D × ↥A
  let step := fun x : Fin 4 → ℕ => ![x 0+1,x 1-1,x 2,x 3]
  let a := fun v : V => e ⟨v.2.val ∘ (σ v.1).symm, hperm _ (hAS v.2.property) _⟩
  let b := fun v : V => e ⟨step v.2.val ∘ (σ v.1).symm, hperm _ (hstep _ v.2.property).2 _⟩
  let s := fun v : V => v.1.val.1
  let t := fun v : V => v.1.val.2
  have pa (v : V) (i : Fin 4) : row (a v) (σ v.1 i) = v.2.val i := by simp [row,a]
  have pb (v : V) (i : Fin 4) : row (b v) (σ v.1 i) = step v.2.val i := by simp [row,b]
  have inc (v : V) (i : Fin 4) : row (a v) i < row (b v) i ↔ i = s v := by
    obtain ⟨j,rfl⟩ := (σ v.1).surjective i
    rw [pa,pb,show s v = σ v.1 0 from (h0 v.1).symm, (σ v.1).injective.eq_iff]
    fin_cases j <;> simp [step]
  have dec (v : V) (i : Fin 4) : row (b v) i < row (a v) i ↔ i = t v := by
    obtain ⟨j,rfl⟩ := (σ v.1).surjective i
    rw [pa,pb,show t v = σ v.1 1 from (h1 v.1).symm, (σ v.1).injective.eq_iff]
    have := (hstep _ v.2.property).1
    fin_cases j <;> simp [step]
    omega
  have joint (v w : V) (hs : s v = s w) (ht : t v = t w) (ha : a v = a w) : v = w := by
    have hd : v.1 = w.1 := Subtype.ext (Prod.ext hs ht)
    refine Prod.ext hd (Subtype.ext ?_)
    funext i
    rw [← pa v i,← pa w i,ha,hd]
  have inj := edges_inj a b row s t (fun v => oriented v.1) inc dec joint
  have hit (v : V) : sqDist (X (a v)) (X (b v)) = 1 := by
    have hd := dist (a v) (b v)
    rw [← Equiv.sum_comp (σ v.1) (fun i => ((row (a v) i : ℝ)-row (b v) i)^2)] at hd
    have h : 1 ≤ v.2.val 1 := (hstep _ v.2.property).1
    simp [Fin.sum_univ_four, pa, pb, step,Nat.cast_sub h] at hd
    linarith only [hd]
  have hh : (Set.univ : Set V).ncard ≤ contacts X := by
    apply Set.ncard_le_ncard_of_injOn _ _ inj.injOn
    intro v _
    have ne : a v ≠ b v := by
      have h := (inc v (s v)).mpr rfl
      rintro he
      rw [he] at h
      exact (lt_irrefl _ h)
    rcases ne.lt_or_gt with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact ⟨h,hit v⟩
    · rw [min_eq_right h.le,max_eq_left h.le]
      refine ⟨h,?_⟩
      exact (sqDist_swap _ _).trans (hit v)
  have hc : 6*A.card ≤ contacts X := by
    simpa only [V,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,
      Fintype.card_coe,hD] using hh
  rw [hn] at hA
  have ha' : (n : ℤ) ≤ (A.card : ℤ)+(8*(r : ℤ)^2+5*r+1) := by exact_mod_cast hA
  have hc' : 6*(A.card : ℤ) ≤ (contacts X : ℤ) := by exact_mod_cast hc
  change 6*(n : ℤ)-6*(8*(↑(r+1 : ℕ) : ℤ)^2-11*↑(r+1 : ℕ)+4) ≤ _
  push_cast
  linarith only [ha',hc']

/-! An elementary alternative to the convex-geometric planar argument.

Write h for the number of nonempty rows. Charge each increase beyond
one site per occupied row to X, and each excess decrease to Y, including
both end transitions. In the order of the nonempty rows, the i-th length
(starting at zero) is at most both X+i and Y+h-i. The two arithmetic
progressions give the sharp area estimate, including a rounding term. -/
private lemma twice_ramp (x k : ℕ) :
    2 * ((∑ i ∈ range k, (x+i) : ℕ) : ℝ) =
      2*(k : ℝ)*x + k^2 - k := by
  have ht : (∑ i ∈ range k, i) * 2 + k = k^2 := by
    rw [sum_range_id_mul_two]
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have he : ((∑ i ∈ range k, i : ℕ) : ℝ) * 2 + k = (k : ℝ)^2 := by exact_mod_cast ht
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.cast_add,Nat.cast_mul]
  linarith only [he]

private lemma cap_area (h X Y m : ℕ) (hu : X ≤ Y+h) (hv : Y ≤ X+h)
    (hm : m ≤ ∑ i ∈ range h, min (X+i) (Y+h-i)) :
    3 * (4*(m : ℝ)-1) ≤ (2*(h : ℝ)+X+Y)^2 - 3*((X : ℝ)-Y-1)^2 := by
  let j := (h+Y+1-X)/2
  let k := h-j
  have hj : j ≤ h := by dsimp [j]; omega
  have hk : j+k = h := Nat.add_sub_of_le hj
  have he : m ≤ (∑ i ∈ range j, (X+i)) + ∑ i ∈ range k, (Y+1+i) := by
    refine hm.trans ?_
    rw [show range h = range (j+k) by rw [hk],sum_range_add,
      ← sum_range_reflect (fun i => Y+1+i) k]
    apply Nat.add_le_add
    · exact sum_le_sum fun i _ => min_le_left _ _
    · apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact (min_le_right _ _).trans (by omega)
  have hb : (m : ℝ) ≤ ((∑ i ∈ range j, (X+i) : ℕ) : ℝ) +
      ((∑ i ∈ range k, (Y+1+i) : ℕ) : ℝ) := by exact_mod_cast he
  have hjk : (h : ℝ) = j + (k : ℝ) := by exact_mod_cast hk.symm
  have h1 : 2*j + X ≤ h+Y+2 := by dsimp [j]; omega
  have h2 : h+Y ≤ 2*j+X := by dsimp [j]; omega
  have ha : 2*(j : ℝ) + X ≤ h+(Y : ℝ)+2 := by exact_mod_cast h1
  have hc : (h : ℝ)+Y ≤ 2*(j : ℝ)+X := by exact_mod_cast h2
  have hr : (2*(j : ℝ)+X-h-Y-1)^2 ≤ 1^2 := sq_le_sq' (by linarith only [hc])
    (by linarith only [ha])
  have hl := twice_ramp X j
  have ht := twice_ramp (Y+1) k
  rw [Nat.cast_add,Nat.cast_one] at ht
  rw [hjk] at hr ⊢
  linarith only [hb,hr,hl,ht,sq_nonneg ((j : ℝ)+k-X-Y)]

private lemma sum_ranks (z : ℕ → ℕ) (hz : ∀ i, z i = 0 ∨ z i = 1) (f : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ range t, z i * f (∑ j ∈ range i, z j)) =
    ∑ i ∈ range (∑ j ∈ range t, z j), f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,sum_range_succ z]
    rcases hz t with h|h
    · simp [h]
    · simp [h,sum_range_succ]

private lemma row_area (a : ℕ → ℕ) (t : ℕ) (a0 : a 0 = 0) (at' : a t = 0)
    (z p q : ℕ → ℕ) (hz : ∀ i, z i = if a i = 0 then 0 else 1)
    (hp : ∀ i, p i = a (i+1) - (a i + z i))
    (hq : ∀ i, q i = a i - (a (i+1) + z i)) :
    let H := ∑ i ∈ range t, z i
    let X := ∑ i ∈ range t, p i
    let Y := ∑ i ∈ range t, q i
    3 * (4*((∑ i ∈ range t, a i : ℕ) : ℝ)-1) ≤
      (2*(H : ℝ)+X+Y)^2 - 3*((X : ℝ)-Y-1)^2 := by
  let Z := fun i => ∑ j ∈ range i, z j
  let P := fun i => ∑ j ∈ range i, p j
  let Q := fun i => ∑ j ∈ range i, q j
  have zu : ∀ i, z i = 0 ∨ z i = 1 := by intro i; rw [hz]; split <;> simp
  have dp (i : ℕ) : a i ≤ P i + Z i ∧ P i ≤ a i + Q i + Z i ∧ Q i + a i ≤ P i + Z i := by
    induction i with
    | zero => simp [P,Q,Z,a0]
    | succ i ih =>
      simp only [P,Q,Z,sum_range_succ]
      change a (i+1) ≤ P i + p i + (Z i + z i) ∧
        P i + p i ≤ a (i+1) + (Q i + q i) + (Z i + z i) ∧
        Q i + q i + a (i+1) ≤ P i + p i + (Z i + z i)
      rw [hp,hq]
      omega
  have dq : Monotone (fun i => Q i + Z i + a i) := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [Q,Z,sum_range_succ,hq]
    omega
  have e := dp t
  rw [at'] at e
  let f := fun i => min (P t+i) (Q t+Z t-i)
  refine cap_area (Z t) (P t) (Q t) _ (by omega) (by omega) ?_
  rw [← sum_ranks z zu f]
  refine sum_le_sum fun i hi => ?_
  rcases zu i with h|h
  · rw [h,zero_mul]
    simp [hz] at h
    exact h.le
  rw [h,one_mul]
  have hi' := (mem_range.mp hi).le
  have hl : P i ≤ P t := sum_le_sum_of_subset (range_mono hi')
  have hu := dq hi'
  dsimp only at hu
  dsimp only [f]
  change a i ≤ min (P t + Z i) (Q t + Z t - Z i)
  have := (dp i).1
  omega

private lemma weighted_area {m H X Y A B : ℝ} (hm : 1 ≤ m) (hh : 1 ≤ H)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (ha : 0 ≤ 2*A-B) (hb : 0 ≤ 2*B-A)
    (hs : 3*(4*m-1) ≤ (2*H+X+Y)^2 - 3*(X-Y-1)^2) :
    2*Real.sqrt (6*A*B - 3/2*(A^2+B^2))*Real.sqrt (m-1/4) + 3/2*(A-B) ≤
      (A+B)*H + (2*A-B)*X + (2*B-A)*Y := by
  let K := 6*A*B - 3/2*(A^2+B^2)
  have hk : 0 ≤ K := by
    dsimp [K]
    linarith only [sq_nonneg (2*A-B),sq_nonneg (2*B-A),mul_nonneg ha hb]
  have hl : 0 ≤ (A+B)*H + (2*A-B)*X + (2*B-A)*Y - 3/2*(A-B) := by
    linarith only [mul_nonneg ha (show 0 ≤ H+X-1/2 by linarith only [hh,hx]),
      mul_nonneg hb (show 0 ≤ H+Y+1/2 by linarith only [hh,hy])]
  apply le_sub_iff_add_le.mp
  apply (sq_le_sq₀ (by positivity) hl).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hk,Real.sq_sqrt (by linarith only [hm] : 0 ≤ m-1/4)]
  have hm' := mul_le_mul_of_nonneg_left hs hk
  dsimp [K] at hm' ⊢
  linarith only [hm',sq_nonneg ((A-B)*(2*H+X+Y)+(A+B)*(X-Y-1))]

/-! A base pair with bits x and y in one row, a top site z in the
next row and an incident site b in the adjacent plane. Keeping each of
three affine bounds until after summation captures the row imbalance. -/
private lemma triangle {s A B x y z b : ℝ} (hs : |s| ≤ 3/2)
    (ha : 0 ≤ 2*A-B) (hb' : 0 ≤ 2*B-A)
    (hA : A = 1 + min (1/2) (1+s) - s/3) (hB : B = 1 + min (1/2) (1+ -s) - -s/3)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hb : b = 0 ∨ b = 1) :
    let d := (3/2-s)/3*(x+y+z)+(3/2+s)*b-(x+y+z)*b+(x+y+z)-(x*y+x*z+y*z)
    A*(x+y) - (2*A-B)*(x*y) - B*z ≤ d ∧
    A*(x+y) - (A+B)*(x*y) + (B-A)*z ≤ d ∧
    (B-A)*(x+y) - (2*B-A)*(x*y) + A*z ≤ d := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have h₁ : A ≤ 3/2-s/3 := by linarith only [hA,min_le_left (1/2 : ℝ) (1+s)]
  have h₂ : A ≤ 2+2*s/3 := by linarith only [hA,min_le_right (1/2 : ℝ) (1+s)]
  have h₃ : B ≤ 3/2+s/3 := by linarith only [hB,min_le_left (1/2 : ℝ) (1+ -s)]
  have h₄ : B ≤ 2-2*s/3 := by linarith only [hB,min_le_right (1/2 : ℝ) (1+ -s)]

  have h₀ : 0 ≤ (3/2+s)*b := mul_nonneg (by linarith only [hl]) (by rcases hb with rfl|rfl <;> norm_num)
  have h₅ : 0 ≤ 3/2-s/3+(1/2+s)*b-A := by
    rcases hb with rfl|rfl
    · linarith only [h₁]
    · linarith only [h₂]
  have h₆ : 0 ≤ 2-2*s/3+(-1/2+s)*b-B := by
    rcases hb with rfl|rfl
    · linarith only [h₄]
    · linarith only [h₃]
  have h₇ : 0 ≤ (3/2-s)*(1-b) :=
    mul_nonneg (by linarith only [hu]) (by rcases hb with rfl|rfl <;> norm_num)
  have bit (u : ℝ) (hu : u = 0 ∨ u = 1) : 0 ≤ u ∧ 0 ≤ 1-u := by
    rcases hu with rfl|rfl <;> norm_num
  obtain ⟨x₀,x₁⟩ := bit x hx
  obtain ⟨y₀,y₁⟩ := bit y hy
  obtain ⟨z₀,z₁⟩ := bit z hz
  intro d
  let g := A*((x+y+z)-2*(x*y+x*z+y*z)+3*x*y*z) + B*((x*y+x*z+y*z)-3*x*y*z)
  have hg : g ≤ d := by
    have l₀ := mul_nonneg h₀ (show 0 ≤ (1-x)*(1-y)*(1-z) by positivity)
    have l₁ := mul_nonneg h₅ (show 0 ≤ x*(1-y)*(1-z)+(1-x)*y*(1-z)+(1-x)*(1-y)*z by positivity)
    have l₂ := mul_nonneg h₆ (show 0 ≤ x*y*(1-z)+x*(1-y)*z+(1-x)*y*z by positivity)
    have l₃ := mul_nonneg h₇ (show 0 ≤ x*y*z by positivity)
    dsimp [d,g]
    linear_combination l₀ + l₁ + l₂ + l₃
  have hc := mul_nonneg ha (show 0 ≤ z*(1-x)*(1-y) by positivity)
  have hd := mul_nonneg hb' (show 0 ≤ (1-z)*x*y by positivity)
  refine ⟨le_trans ?_ hg, le_trans ?_ hg, le_trans ?_ hg⟩ <;> dsimp [g]
  · have he := mul_nonneg hb' (show 0 ≤ z*(1-x)+z*x*(1-y) by positivity)
    linear_combination hc + he
  · linear_combination hc + hd
  · have he := mul_nonneg ha (show 0 ≤ (1-z)*(x+(1-x)*y) by positivity)
    linear_combination hd + he

private lemma weighted_row {ι : Type} (D : Finset ι) (x y z d : ι → ℝ)
    {A B : ℝ} (ha : 0 ≤ 2*A-B) (hb : 0 ≤ 2*B-A) (a b f : ℕ)
    (hx : ∑ i ∈ D, x i = (a : ℝ)) (hy : ∑ i ∈ D, y i = (a : ℝ))
    (hz : ∑ i ∈ D, z i = (b : ℝ)) (he : (∑ i ∈ D, x i*y i) + f ≤ (a : ℝ))
    (h : ∀ i, A*(x i+y i) - (2*A-B)*(x i*y i) - B*z i ≤ d i ∧
      A*(x i+y i) - (A+B)*(x i*y i) + (B-A)*z i ≤ d i ∧
      (B-A)*(x i+y i) - (2*B-A)*(x i*y i) + A*z i ≤ d i) :
    (A+B)*f + (B-A)*((b : ℝ)-a) + (2*A-B)*(↑(b-(a+f)) : ℝ) +
      (2*B-A)*(↑(a-(b+f)) : ℝ) ≤ ∑ i ∈ D, d i := by
  by_cases hu : a+f ≤ b
  · have ht := sum_le_sum (s := D) fun i _ => (h i).2.2
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_add_distrib,hx,hy,hz] at ht
    rw [Nat.cast_sub hu,Nat.cast_add,show a-(b+f)=0 by omega,Nat.cast_zero]
    linarith only [ht,mul_le_mul_of_nonneg_left he hb]
  by_cases hl : b+f ≤ a
  · have ht := sum_le_sum (s := D) fun i _ => (h i).1
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_add_distrib,hx,hy,hz] at ht
    rw [Nat.cast_sub hl,Nat.cast_add,show b-(a+f)=0 by omega,Nat.cast_zero]
    linarith only [ht,mul_le_mul_of_nonneg_left he ha]
  have ht := sum_le_sum (s := D) fun i _ => (h i).2.1
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,hx,hy,hz] at ht
  rw [show a-(b+f)=0 by omega,show b-(a+f)=0 by omega,Nat.cast_zero]
  have hab : 0 ≤ A+B := by linarith only [ha,hb]
  linarith only [ht,mul_le_mul_of_nonneg_left he hab]

private lemma weighted_rows {A B : ℝ} (ha : 0 ≤ 2*A-B) (hb : 0 ≤ 2*B-A)
    (a : ℕ → ℕ) (t m : ℕ) (a0 : a 0 = 0) (at' : a t = 0) (hm : 0 < m)
    (hs : (∑ i ∈ range t, a i) = m)
    (d : ℕ → ℝ) (h : ∀ i < t,
      let f := if a i = 0 then 0 else 1
      (A+B)*(f : ℕ) + (B-A)*((a (i+1) : ℝ)-a i) +
        (2*A-B)*(↑(a (i+1)-(a i+f)) : ℝ) +
        (2*B-A)*(↑(a i-(a (i+1)+f)) : ℝ) ≤ d i) :
    2*Real.sqrt (6*A*B - 3/2*(A^2+B^2))*Real.sqrt ((m : ℝ)-1/4) + 3/2*(A-B) ≤
      ∑ i ∈ range t, d i := by
  let f := fun i => if a i = 0 then 0 else 1
  let p := fun i => a (i+1) - (a i + f i)
  let q := fun i => a i - (a (i+1) + f i)
  have he := row_area a t a0 at' f p q (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hf : 1 ≤ ∑ i ∈ range t, f i := by
    by_contra! hn
    have hz : ∑ i ∈ range t, f i = 0 := by omega
    have hh := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (f i))).mp hz
    have h' : ∑ i ∈ range t, a i = 0 := by
      apply sum_eq_zero
      intro i hi
      simpa [f] using hh i hi
    omega
  rw [hs] at he
  refine le_trans ?_ (sum_le_sum (s := range t) fun i hi => h i (mem_range.mp hi))
  change _ ≤ ∑ i ∈ range t, ((A+B)*f i + (B-A)*((a (i+1) : ℝ)-a i) +
      (2*A-B)*p i + (2*B-A)*q i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,sum_range_sub (fun i => (a i : ℝ)),
    a0,at',sub_self,mul_zero,add_zero,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum]
  exact weighted_area (by exact_mod_cast hm) (by exact_mod_cast hf)
    (by positivity) (by positivity) ha hb he

private lemma shift_sum (D U : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (hv : ∀ x ∈ U, x-v ∈ D)
    (f : ℤ × ℤ → ℝ) :
    (∑ x ∈ D, (if x+v ∈ U then (1 : ℝ) else 0)*f x) = ∑ x ∈ U, f (x-v) := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  apply sum_bij' (fun x _ => x+v) (fun x _ => x-v)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun x hx => mem_filter.mpr ⟨hv x hx,by simpa using hx⟩
  · exact fun _ _ => add_sub_cancel_right _ _
  · exact fun _ _ => sub_add_cancel _ _
  · intro x _
    rw [add_sub_cancel_right]

private lemma shifted_row (D U : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (hv : ∀ x ∈ U, x-v ∈ D)
    (k : ℤ) :
    (∑ x ∈ D with x.2 = k, if x+v ∈ U then (1 : ℝ) else 0) =
      ((U.filter fun x => x.2 = k+v.2).card : ℝ) := by
  have h := shift_sum D U v hv (fun x => if x.2 = k then 1 else 0)
  simpa [mul_ite,Prod.snd_sub,sub_eq_iff_eq_add,← sum_filter] using h

private lemma base_pairs (D U : Finset (ℤ × ℤ)) (hu : U ⊆ D) (k : ℤ) :
    let u := fun x => if x ∈ U then (1 : ℝ) else 0
    let a := (U.filter fun x => x.2 = k).card
    let f := if a = 0 then (0 : ℕ) else 1
    (∑ x ∈ D with x.2 = k, u x*u (x+(1,0))) + f ≤ (a : ℝ) := by
  intro u a f
  let T := U.filter fun x => x.2 = k
  let R := D.filter fun x => x.2 = k
  have hx : ∑ x ∈ R, u x = (a : ℝ) := by
    simpa [R,u,a] using shifted_row D U 0 (fun x h => by simpa using hu h) k
  have hp (x : ℤ × ℤ) (_ : x ∈ R) : 0 ≤ u x-u x*u (x+(1,0)) := by
    dsimp [u]
    split <;> split <;> norm_num
  suffices (f : ℝ) ≤ ∑ x ∈ R, (u x-u x*u (x+(1,0))) by
    rw [sum_sub_distrib,hx] at this
    exact le_sub_iff_add_le'.mp this
  by_cases h : a = 0
  · simpa [f,h] using sum_nonneg hp
  obtain ⟨p,hp',hr⟩ := T.exists_max_image Prod.fst (card_pos.mp (Nat.pos_of_ne_zero h))
  obtain ⟨hU,hk⟩ := mem_filter.mp hp'
  have ht : p+(1,0) ∉ U := by
    intro hh
    have := hr (p+(1,0)) (mem_filter.mpr ⟨hh,by simpa using hk⟩)
    simp at this
  have hR : p ∈ R := mem_filter.mpr ⟨hu hU,hk⟩
  simpa [f,h,u,hU,ht] using single_le_sum hp hR

private lemma finite_rows (D U : Finset (ℤ × ℤ)) (hu : U ⊆ D) (hm : 0 < U.card) :
    ∃ (l : ℤ) (t : ℕ),
      let a := fun i : ℕ => (U.filter fun x => x.2 = l+i).card
      a 0 = 0 ∧ a t = 0 ∧ (∑ i ∈ range t, a i) = U.card ∧
      ∀ f : ℤ × ℤ → ℝ,
      (∑ i ∈ range t, ∑ x ∈ D with x.2 = l+i, f x) = ∑ x ∈ D, f x := by
  have hD : D.Nonempty := (card_pos.mp hm).mono hu
  obtain ⟨p,_,hp⟩ := D.exists_min_image Prod.snd hD
  obtain ⟨q,_,hq⟩ := D.exists_max_image Prod.snd hD
  let l := p.2 - 1
  let t := (q.2-l+1).toNat
  let g := fun x : ℤ × ℤ => (x.2-l).toNat
  have hj (x : ℤ × ℤ) (hx : x ∈ D) : 0 < g x ∧ g x ∈ range t := by
    rw [mem_range]
    have := hp x hx
    have := hq x hx
    dsimp [g,l,t]
    omega
  have hf (S : Finset (ℤ × ℤ)) (h : S ⊆ D) (i : ℕ) :
      (S.filter fun x => x.2 = l+i) = S.filter fun x => g x = i := by
    apply filter_congr
    intro x hx
    have := hp x (h hx)
    dsimp [g,l]
    omega
  refine ⟨l,t,?_⟩
  dsimp only
  simp only [hf U hu,hf D (Subset.refl _)]
  refine ⟨?_,?_,?_,sum_fiberwise_of_maps_to (fun x hx => (hj x hx).2)⟩
  · apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun x hx => (hj x (hu hx)).1.ne'
  · apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun x hx => (mem_range.mp (hj x (hu hx)).2).ne
  · simpa using sum_fiberwise_of_maps_to (s := U) (fun x hx => (hj x (hu hx)).2)
      (fun _ => (1 : ℕ))

/-! Sum the elementary triangle costs over a finite set containing
their support. The three terms in the last parenthesis count all edges
in the layer U once. The bit from V accounts for the cross-layer edges. -/
private lemma sum_triangles (D U V : Finset (ℤ × ℤ)) (s : ℝ) (hU : U ⊆ D) (hV : V ⊆ D)
    (h₁ : ∀ x ∈ U, x-(1,0) ∈ D) (h₂ : ∀ x ∈ U, x-(0,1) ∈ D) :
    let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
      ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
    let u := fun x => if x ∈ U then (1 : ℝ) else 0
    let v := fun x => if x ∈ V then (1 : ℝ) else 0
    let j := fun x => u x + u (x+(1,0)) + u (x+(0,1))
    (∑ x ∈ D, ((3/2-s)/3*j x+(3/2+s)*v x-j x*v x+j x-
      (u x*u (x+(1,0)) + u x*u (x+(0,1)) + u (x+(1,0))*u (x+(0,1))))) =
      3*(U.card : ℝ) - (C U U (1,0) + C U U (0,1) + C U U (1,-1)) +
      (3/2-s)*U.card + (3/2+s)*V.card - (C V U (0,0) + C V U (1,0) + C V U (0,1)) := by
  intro C u v j
  have hu (x) (h : x ∈ U) : x-0 ∈ D := by simpa using hU h
  have hv (x) (h : x ∈ V) : x-0 ∈ D := by simpa using hV h
  have count (a : ℤ × ℤ) (ha : ∀ x ∈ U, x-a ∈ D) :
      ∑ x ∈ D, u (x+a) = (U.card : ℝ) := by simpa [u] using shift_sum D U a ha (fun _ => 1)
  have sj : ∑ x ∈ D, j x = 3 * U.card := by
    have e : ∑ x ∈ D, u x = (U.card : ℝ) := by simpa using count 0 hu
    dsimp [j]
    rw [sum_add_distrib,sum_add_distrib,e,count _ h₁,count _ h₂]
    ring
  have sv : ∑ x ∈ D, v x = (V.card : ℝ) := by
    simpa [v] using shift_sum D V 0 hv (fun _ => 1)
  have st : ∑ x ∈ D, j x*v x = C V U (0,0) + C V U (1,0) + C V U (0,1) := by
    have e : ∑ x ∈ D, j x*v x = ∑ x ∈ V, j x := by
      simpa [v,mul_comm] using shift_sum D V 0 hv j
    rw [e]
    simp only [j,u,C,add_zero,sum_add_distrib,show ((0,0) : ℤ × ℤ) = 0 from rfl]
  have sc (w : ℤ × ℤ) : ∑ x ∈ D, u x*u (x+w) = C U U w := by
    simpa [u,C] using shift_sum D U 0 hu (fun x => u (x+w))
  have se : ∑ x ∈ D, u (x+(1,0))*u (x+(0,1)) = C U U (1,-1) := by
    have e (x : ℤ × ℤ) : x-(0,1)+(1,0) = x+(1,-1) := by
      ext <;> simp
      ring
    calc
      _ = ∑ x ∈ U, u (x-(0,1)+(1,0)) := by
        simpa only [u,mul_comm] using shift_sum D U _ h₂ (fun x => u (x+(1,0)))
      _ = ∑ x ∈ U, u (x+(1,-1)) := sum_congr rfl fun x _ => congrArg u (e x)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sj,sv,st,sum_add_distrib,sum_add_distrib,sc,sc,se]
  ring

/-- An unconditional planar estimate on a pair of triangular layers.
U is the layer charged for its internal edges. Each site in V sees a
triangle of possible neighbors in U. -/
lemma one_side (U V : Finset (ℤ × ℤ)) (hm : 0 < U.card) (s : ℝ) (hs : |s| ≤ 3/2) :
    let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
      ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
    let A := 1 + min (1/2) (1+s) - s/3
    let B := 1 + min (1/2) (1+ -s) - -s/3
    2*Real.sqrt (6*A*B - 3/2*(A^2+B^2))*Real.sqrt ((U.card : ℝ)-1/4) + 3/2*(A-B) ≤
      3*(U.card : ℝ) - (C U U (1,0) + C U U (0,1) + C U U (1,-1)) +
      (3/2-s)*U.card + (3/2+s)*V.card - (C V U (0,0) + C V U (1,0) + C V U (0,1)) := by
  intro C A B
  let D := (U ∪ V) ∪ (U.image (· - (1,0)) ∪ U.image (· - (0,1)))
  have hU : U ⊆ D := fun x h => mem_union_left _ (mem_union_left _ h)
  have hV : V ⊆ D := fun x h => mem_union_left _ (mem_union_right _ h)
  have h₁ (x) (h : x ∈ U) : x-(1,0) ∈ D :=
    mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h))
  have h₂ (x) (h : x ∈ U) : x-(0,1) ∈ D :=
    mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))
  have bounds (t : ℝ) (ht : |t| ≤ 3/2) :
      1 ≤ 1 + min (1/2) (1+t) - t/3 ∧ 1 + min (1/2) (1+t) - t/3 ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    rw [min_def]
    split <;> constructor <;> linarith
  obtain ⟨a₁,a₂⟩ := bounds s hs
  obtain ⟨b₁,b₂⟩ := bounds (-s) (by rwa [abs_neg])
  have ha : 0 ≤ 2*A-B := by dsimp [A,B]; linarith only [a₁,b₂]
  have hb : 0 ≤ 2*B-A := by dsimp [A,B]; linarith only [a₂,b₁]
  let u := fun x => if x ∈ U then (1 : ℝ) else 0
  let v := fun x => if x ∈ V then (1 : ℝ) else 0
  let y := fun x => u (x+(1,0))
  let z := fun x => u (x+(0,1))
  let j := fun x => u x + y x + z x
  let d := fun x => (3/2-s)/3*j x+(3/2+s)*v x-j x*v x+j x-(u x*y x+u x*z x+y x*z x)
  let a := fun (l : ℤ) (i : ℕ) => (U.filter fun x => x.2 = l+i).card
  obtain ⟨l,t,h0,ht,hm',hf⟩ := finite_rows D U hU hm
  have he : ∑ i ∈ range t, ∑ x ∈ D with x.2 = l+i, d x =
      3*(U.card : ℝ) - (C U U (1,0) + C U U (0,1) + C U U (1,-1)) +
      (3/2-s)*U.card + (3/2+s)*V.card - (C V U (0,0) + C V U (1,0) + C V U (0,1)) :=
    (hf d).trans (sum_triangles D U V s hU hV h₁ h₂)
  rw [← he]
  refine weighted_rows ha hb (a l) t U.card h0 ht hm hm' _ ?_
  intro i _
  let R := D.filter fun x => x.2 = l+i
  have hu : ∑ x ∈ R, u x = (a l i : ℝ) := by
    simpa [R,u,a] using shifted_row D U 0 (fun x h => by simpa using hU h) (l+i)
  have hy : ∑ x ∈ R, y x = (a l i : ℝ) := by
    simpa [R,y,u,a] using shifted_row D U _ h₁ (l+i)
  have hz : ∑ x ∈ R, z x = (a l (i+1) : ℝ) := by
    simpa [R,z,u,a,add_assoc] using shifted_row D U _ h₂ (l+i)
  refine weighted_row R u y z d ha hb _ _ _ hu hy hz (base_pairs D U hU (l+i)) ?_
  intro x
  have bit (x) : u x = 0 ∨ u x = 1 := by dsimp [u]; split <;> simp
  have bit' : v x = 0 ∨ v x = 1 := by dsimp [v]; split <;> simp
  exact triangle hs ha hb rfl rfl (bit _) (bit _) (bit _) bit'

/-! Write c for the reciprocal length scale, l for the interval length,
q = l/c, a for the mean area and w for the mean of the endpoint square
roots. A positive loss forces m c² > 1 and q close to one. -/

private lemma loss_large {m w c q : ℝ} (hm : 1 ≤ m) (hw : 0 ≤ w) (hw' : 3 ≤ w^2)
    (hc : 0 < c) (hc' : c ≤ 1/1000000) (hq : 0 < q)
    (hl : 2*w*Real.sqrt (m-1/4) < (3-q)*c*m) :
    1 < m*c^2 ∧ 100 ≤ c*m := by
  have hmp : 0 < m := by linarith only [hm]
  have hmr : 0 ≤ m-1/4 := by linarith only [hm]
  have h' : 2*w*Real.sqrt (m-1/4) < 3*c*m :=
    hl.trans (by linarith only [mul_pos (mul_pos hq hc) hmp])
  have hs : (2*w*Real.sqrt (m-1/4))^2 < (3*c*m)^2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mpr h'
  rw [mul_pow,mul_pow,Real.sq_sqrt hmr] at hs
  have e : 1 < m*c^2 := by
    apply lt_of_mul_lt_mul_left _ hmp.le
    linarith only [hs,hm,mul_le_mul_of_nonneg_right hw' hmr]
  refine ⟨e,?_⟩
  by_contra! h
  linarith only [mul_lt_mul_of_pos_left h hc,hc',e]

private lemma loss_square {m w c q a B : ℝ} (hm : 1 ≤ m) (he : m*c^2 = a*q)
    (hb : a - w^2 ≤ B) (hb' : 0 ≤ B) :
    ((3-q)*c*m)^2 - (2*w*Real.sqrt (m-1/4))^2 ≤
      4*m*B + a - m*a*(4-q)*(q-1)^2 := by
  have hmr : 0 ≤ m-1/4 := by linarith only [hm]
  rw [mul_pow (2*w),Real.sq_sqrt hmr]
  have hx : 0 ≤ 4*m-1 := by linarith only [hm]
  linear_combination (3-q)^2*m*he + (4*m-1)*hb + hb'

private lemma loss_scale {m c q a B : ℝ} (hm : 1 < m*c^2) (hc : 0 < c)
    (hc' : c ≤ 1/1000000) (hq : q < 3) (ha : 3 ≤ a) (hb : B ≤ 3*c)
    (hd : 0 < 4*m*B + a - m*a*(4-q)*(q-1)^2) :
    99/100 ≤ q ∧ q ≤ 101/100 := by
  have hm' : 0 < m := pos_of_mul_pos_left (by linarith only [hm] : 0 < m*c^2) (sq_nonneg _)
  have ha' : 0 < a := by linarith only [ha]
  have he : 4*c+c^2 ≤ 1/10000 := by
    linarith only [hc',mul_le_mul_of_nonneg_right hc' hc.le]
  have hs : (q-1)^2 < 1/10000 := by
    by_contra! h
    have hf : 1/10000 ≤ (4-q)*(q-1)^2 :=
      h.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hq]))
    have hB : B ≤ a*c := hb.trans (mul_le_mul_of_nonneg_right ha hc.le)
    linarith only [hd,mul_lt_mul_of_pos_right hm ha',
      mul_le_mul_of_nonneg_left hB hm'.le,
      mul_le_mul_of_nonneg_left (he.trans hf) (mul_pos hm' ha').le]
  constructor
  · by_contra! h
    linarith only [hs,sq_le_sq' (a := (1/100 : ℝ)) (b := 1-q)
      (by linarith only [h]) (by linarith only [h])]
  · by_contra! h
    linarith only [hs,sq_le_sq' (a := (1/100 : ℝ)) (b := q-1)
      (by linarith only [h]) (by linarith only [h])]

private lemma loss_rate {c l J : ℝ} (hc : 0 < c) (hl : 0 < l) (hj : 0 ≤ J)
    (hl' : 99/100*c ≤ l) (hu : l ≤ 101/100*c) :
    4*(l^2/5+19/50*l*J) + 21/20*c^2 ≤ 39/10*c*(l/2+2/5*J) := by
  have hs := (sq_le_sq₀ hl.le (by positivity)).mpr hu
  linarith only [hs, mul_le_mul_of_nonneg_right hu hj,
    mul_le_mul_of_nonneg_left hl' hc.le, mul_nonneg hc.le hj,sq_nonneg c]

private lemma loss_bound {m c q a w l J : ℝ} (hm : 1 ≤ m)
    (hc : 0 < c) (hc' : c ≤ 1/1000000)
    (hq : 0 < q) (he : m*c^2 = a*q) (hel : l = c*q)
    (ha : 3 ≤ a) (hw : 0 ≤ w) (hw' : 3 ≤ w^2) (hj : 0 ≤ J) (hj' : J ≤ 2)
    (hb : l ≤ 1/1000 → a - w^2 ≤ l^2/5 + 19/50*l*J) :
    3*c*m ≤ l*m + 2*w*Real.sqrt (m-1/4) + (l/2+2/5*J) := by
  let T := (3-q)*c*m
  let U := 2*w*Real.sqrt (m-1/4)
  let L := l/2+2/5*J
  let B := l^2/5 + 19/50*l*J
  have hmp : 0 < m := by linarith only [hm]
  have hap : 0 < a := by linarith only [ha]
  have hl : 0 < l := hel.symm ▸ mul_pos hc hq
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  suffices T ≤ U+L by
    dsimp [T,U,L] at this
    rw [hel] at this ⊢
    linarith only [this]
  by_contra! h
  have hloss : U < T := by linarith only [h,hL]
  have hqt : q < 3 := by
    have hT : 0 < (3-q)*c*m := hU.trans_lt hloss
    exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left hT hmp.le) hc.le)
  have hll : l ≤ 3*c := by rw [hel,mul_comm]; exact mul_le_mul_of_nonneg_right hqt.le hc.le
  have hls : l ≤ 1/1000 := by linarith only [hll,hc']
  have hB : B ≤ 3*c := by
    dsimp [B]
    linarith only [hll,hl,mul_le_mul_of_nonneg_left hj' hl.le,mul_le_mul_of_nonneg_left hls hl.le]
  obtain ⟨hm',hm''⟩ := loss_large hm hw hw' hc hc' hq hloss
  have hd : T^2-U^2 ≤ 4*m*B+a - m*a*(4-q)*(q-1)^2 :=
    loss_square hm he (hb hls) (by dsimp [B]; positivity)
  have hd' : 0 < T^2-U^2 :=
    sub_pos.mpr ((sq_lt_sq₀ hU (hU.trans hloss.le)).mpr hloss)
  obtain ⟨qlo,qhi⟩ := loss_scale hm' hc hc' hqt ha hB (hd'.trans_le hd)
  have hlo : 99/100*c ≤ l := by rw [hel,mul_comm c]; exact mul_le_mul_of_nonneg_right qlo hc.le
  have hhi : l ≤ 101/100*c := by rw [hel,mul_comm c]; exact mul_le_mul_of_nonneg_right qhi hc.le
  have hrate : 4*m*B+a ≤ 39/10*c*m*L := by
    have hf : a ≤ 21/20*(m*c^2) := by
      rw [he]
      linarith only [hap,mul_le_mul_of_nonneg_left qlo hap.le]
    dsimp [B,L]
    linarith only [hf,mul_le_mul_of_nonneg_left (loss_rate hc hl hj hlo hhi) hmp.le]
  have ht : 39/10*c*m ≤ 2*T-L := by
    dsimp [T,L]
    linarith only [hls,hj',hm'',mul_le_mul_of_nonneg_right qhi (mul_pos hc hmp).le]
  have hq' : 0 < 4-q := by linarith only [hqt]
  have hfinal : T^2-U^2 ≤ (2*T-L)*L :=
    hd.trans ((sub_le_self _ (by positivity)).trans
      (hrate.trans (mul_le_mul_of_nonneg_right ht hL)))
  linarith only [hfinal,mul_pos (sub_pos.mpr h)
    (show 0 < T+U-L by linarith only [h,hU])]

/-! An explicit primitive of the area avoids measure theory in the
partition argument. The endpoint values are zero and sixteen. -/
section

/- Keep the area, its square root, its primitive and the corner count
abstract under their defining equations in the following estimates. -/
variable (area : { f : ℝ → ℝ // ∀ s,
    let A := fun t : ℝ => 1 + min (1/2) (1+t) - t/3
    f s = 6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2) })
variable (height : { f : ℝ → ℝ // ∀ s, f s = Real.sqrt (area.val s) })
variable (mass : { f : ℝ → ℝ // ∀ s,
    let tail := fun t : ℝ => (max t 0)^3/2 - 3*(max t 0)^2/2
    f s = 8 + 27/4*s - s^3/3 + tail (s-1/2) - tail (-s-1/2) })
variable (corners : { f : ℝ → ℝ // ∀ s,
    f s = if s < -1/2 then 0 else if s < 1/2 then 1 else 2 })

private lemma area_neg (s : ℝ) : area.val (-s) = area.val s := by
  rw [area.property,area.property,neg_neg]
  ring

private lemma height_neg (s : ℝ) : height.val (-s) = height.val s := by
  rw [height.property,height.property,area_neg]

private lemma mass_neg (s : ℝ) : mass.val (-s) = 16 - mass.val s := by
  rw [mass.property,mass.property,neg_neg]
  ring

private lemma area_center {s : ℝ} (hl : -1/2 ≤ s) (hu : s ≤ 1/2) :
    area.val s = 27/4-s^2 := by
  rw [area.property]
  dsimp only
  rw [min_eq_left (by linarith : (1/2 : ℝ) ≤ 1+s),
      min_eq_left (by linarith : (1/2 : ℝ) ≤ 1+ -s)]
  ring

private lemma mass_center {s : ℝ} (hl : -1/2 ≤ s) (hu : s ≤ 1/2) :
    mass.val s = 8+27/4*s-s^3/3 := by
  rw [mass.property]
  dsimp only
  rw [max_eq_right (by linarith : s-1/2 ≤ 0),max_eq_right (by linarith : -s-1/2 ≤ 0)]
  ring

private lemma area_outer {s : ℝ} (hl : 1/2 ≤ s) :
    let x := 3/2-s
    area.val s = 3+3*x+x^2/2 := by
  rw [area.property]
  dsimp only
  rw [min_eq_left (by linarith : (1/2 : ℝ) ≤ 1+s),
      min_eq_right (by linarith : 1+ -s ≤ 1/2)]
  ring

private lemma mass_outer {s : ℝ} (hl : 1/2 ≤ s) :
    let x := 3/2-s
    mass.val s = 16-3*x-3*x^2/2-x^3/6 := by
  rw [mass.property]
  dsimp only
  rw [max_eq_left (by linarith : 0 ≤ s-1/2),max_eq_right (by linarith : -s-1/2 ≤ 0)]
  ring

private lemma area_lower {s : ℝ} (h : |s| ≤ 3/2) : 3 ≤ area.val s := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  by_cases ha : 1/2 ≤ s
  · rw [area_outer area ha]
    linarith only [hu,sq_nonneg (3/2-s)]
  by_cases hb : -1/2 ≤ s
  · rw [area_center area hb (le_of_not_ge ha)]
    linarith only [sq_le_sq' (a := s) (b := 1/2) (by linarith) (by linarith)]
  rw [← area_neg area s,area_outer area (by linarith : 1/2 ≤ -s)]
  linarith only [hl,sq_nonneg (3/2- -s)]

private lemma height_bounds {s : ℝ} (h : |s| ≤ 3/2) :
    (height.val s)^2 = area.val s ∧ Real.sqrt 3 ≤ height.val s := by
  rw [height.property]
  have ha := area_lower area h
  exact ⟨Real.sq_sqrt (by linarith),Real.sqrt_le_sqrt ha⟩

private lemma sqrt_three : (3/2 : ℝ) ≤ Real.sqrt 3 := by
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

private lemma center_pair {u v : ℝ} (hu : -1/2 ≤ u) (h : u ≤ v) (hv : v ≤ 1/2) :
    3*(v-u) ≤ mass.val v - mass.val u ∧
    -(v-u)/3 ≤ height.val v - height.val u ∧ height.val v - height.val u ≤ (v-u)/3 ∧
    mass.val v - mass.val u = (v-u)*((area.val u+area.val v)/2+(v-u)^2/6) := by
  have au := area_center area hu (h.trans hv)
  have mu := mass_center mass hu (h.trans hv)
  have av := area_center area (hu.trans h) hv
  have mv := mass_center mass (hu.trans h) hv
  have hu' : |u| ≤ 3/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv' : |v| ≤ 3/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨eu,lu⟩ := height_bounds area height hu'
  obtain ⟨ev,lv⟩ := height_bounds area height hv'
  have hh : 3 ≤ height.val u + height.val v := by linarith only [lu,lv,sqrt_three]
  have hh' : 0 < height.val u + height.val v := by linarith only [hh]
  have hl : 0 ≤ v-u := sub_nonneg.mpr h
  have eq : mass.val v - mass.val u = (v-u)*((area.val u+area.val v)/2+(v-u)^2/6) := by
    rw [au,mu,av,mv]
    ring
  refine ⟨?_,?_,?_,eq⟩
  · rw [eq,mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [area_lower area hu',area_lower area hv',sq_nonneg (v-u)]) hl
  · apply (mul_le_mul_iff_left₀ hh').mp
    have ht : u+v ≤ 1 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh hl,mul_le_mul_of_nonneg_left ht hl,eu,ev,au,av]
  · apply (mul_le_mul_iff_left₀ hh').mp
    have ht : -1 ≤ u+v := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh hl,mul_le_mul_of_nonneg_left ht hl,eu,ev,au,av]

private lemma outer_height {u : ℝ} (hu : 1/2 ≤ u) (hv : u ≤ 3/2) :
    (3+(3/2-u))/2 ≤ height.val u := by
  have e := (height_bounds area height (abs_le.mpr ⟨by linarith,hv⟩)).1
  rw [area_outer area hu] at e
  have hh : 0 ≤ height.val u := by rw [height.property]; exact Real.sqrt_nonneg _
  apply (sq_le_sq₀ (by linarith only [hv]) hh).mp
  linarith only [hv,e,sq_nonneg (3/2-u)]

private lemma outer_pair {u v : ℝ} (hu : 1/2 ≤ u) (h : u ≤ v) (hv : v ≤ 3/2) :
    3*(v-u) ≤ mass.val v - mass.val u ∧
    -(v-u) ≤ height.val v - height.val u ∧ height.val v - height.val u ≤ v-u ∧
    mass.val v - mass.val u = (v-u)*((area.val u+area.val v)/2-(v-u)^2/12) := by
  have au := area_outer area hu
  have mu := mass_outer mass hu
  have av := area_outer area (hu.trans h)
  have mv := mass_outer mass (hu.trans h)
  have eu := (height_bounds area height (abs_le.mpr ⟨by linarith,h.trans hv⟩)).1
  have ev := (height_bounds area height (abs_le.mpr ⟨by linarith,hv⟩)).1
  have hh : 3 + ((3/2-u)+(3/2-v))/2 ≤ height.val u + height.val v :=
    by linarith only [outer_height area height hu (h.trans hv),outer_height area height (hu.trans h) hv]
  have hh' : 0 < height.val u + height.val v := by linarith only [h,hv,hh]
  have hl := sub_nonneg.mpr h
  have eq : mass.val v - mass.val u = (v-u)*((area.val u+area.val v)/2-(v-u)^2/12) := by
    rw [au,mu,av,mv]
    ring
  refine ⟨?_,?_,?_,eq⟩
  · rw [eq,mul_comm (3 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hl
    linarith only [au,av,h,hv,sq_nonneg (3/2-u),sq_nonneg (3/2-v),
      mul_nonneg (sub_nonneg.mpr (h.trans hv)) (sub_nonneg.mpr hv)]
  · apply (mul_le_mul_iff_left₀ hh').mp
    linarith only [mul_le_mul_of_nonneg_left hh hl,eu,ev,au,av]
  · apply (mul_le_mul_iff_left₀ hh').mp
    have ht : 0 ≤ 3 + ((3/2-u)+(3/2-v))/2 := by linarith only [h,hv]
    linarith only [mul_nonneg hl ht,mul_nonneg hl hh'.le,eu,ev,au,av]

private lemma mass_right
    (c : ∀ u v, -1/2 ≤ u → u ≤ v → v ≤ 1/2 → 3*(v-u) ≤ mass.val v - mass.val u)
    (o : ∀ u v, 1/2 ≤ u → u ≤ v → v ≤ 3/2 → 3*(v-u) ≤ mass.val v - mass.val u)
    {u v : ℝ} (hu : -1/2 ≤ u) (h : u ≤ v) (hv : v ≤ 3/2) :
    3*(v-u) ≤ mass.val v - mass.val u := by
  rcases le_total (1/2) u with e|e
  · exact o _ _ e h hv
  rcases le_total v (1/2) with f|f
  · exact c _ _ hu h f
  linarith only [c _ _ hu e le_rfl,o _ _ le_rfl f hv]

private lemma mass_lower
    (c : ∀ u v, -1/2 ≤ u → u ≤ v → v ≤ 1/2 → 3*(v-u) ≤ mass.val v - mass.val u)
    (o : ∀ u v, 1/2 ≤ u → u ≤ v → v ≤ 3/2 → 3*(v-u) ≤ mass.val v - mass.val u)
    {u v : ℝ} (hu : -3/2 ≤ u) (h : u ≤ v) (hv : v ≤ 3/2) :
    3*(v-u) ≤ mass.val v - mass.val u := by
  rcases le_total (-1/2) u with e|e
  · exact mass_right mass c o e h hv
  have left (x : ℝ) (hx : u ≤ x) (hx' : x ≤ -1/2) : 3*(x-u) ≤ mass.val x - mass.val u := by
    have he := (o _ _ (by linarith only [hx'] : 1/2 ≤ -x) (neg_le_neg hx)
      (by linarith only [hu]))
    rw [mass_neg mass,mass_neg mass] at he
    linarith only [he]
  rcases le_total v (-1/2) with f|f
  · exact left v h f
  linarith only [left _ e le_rfl,mass_right mass c o le_rfl f hv]

/-! On either smooth piece the endpoint error is at most l²/5.
An interval straddling a corner incurs an additional 19l/50. -/
private lemma center_error {u v : ℝ} (hu : -1/2 ≤ u) (h : u ≤ v) (hv : v ≤ 1/2) :
    mass.val v - mass.val u ≤ (v-u)*(((height.val u+height.val v)/2)^2+(v-u)^2/5) := by
  obtain ⟨_,hl,hr,he⟩ := center_pair area height mass hu h hv
  have eu := (height_bounds area height (s := u) (abs_le.mpr ⟨by linarith,by linarith⟩)).1
  have ev := (height_bounds area height (s := v) (abs_le.mpr ⟨by linarith,by linarith⟩)).1
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  linarith only [eu,ev,sq_le_sq' (by linarith only [hl]) hr,sq_nonneg (v-u)]

private lemma outer_error {u v : ℝ} (hu : 1/2 ≤ u) (h : u ≤ v) (hv : v ≤ 3/2) :
    mass.val v - mass.val u ≤ (v-u)*(((height.val u+height.val v)/2)^2+(v-u)^2/5) := by
  obtain ⟨_,hl,hr,he⟩ := outer_pair area height mass hu h hv
  have eu := (height_bounds area height (abs_le.mpr ⟨by linarith,h.trans hv⟩)).1
  have ev := (height_bounds area height (abs_le.mpr ⟨by linarith,hv⟩)).1
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  linarith only [eu,ev,sq_le_sq' hl hr,sq_nonneg (v-u)]

private lemma jump_error {u v : ℝ} (hu : -1/2 ≤ u) (h₁ : u ≤ 1/2) (h₂ : 1/2 ≤ v)
    (hv : v ≤ 3/2) (hs : v-u ≤ 1/1000) :
    mass.val v - mass.val u ≤ (v-u)*(((height.val u+height.val v)/2)^2+19/50*(v-u)) := by
  let x := 1/2-u
  let y := v-1/2
  have hx : 0 ≤ x := sub_nonneg.mpr h₁
  have hy : 0 ≤ y := sub_nonneg.mpr h₂
  have hl := sub_nonneg.mpr (h₁.trans h₂)
  obtain ⟨_,cl,cr,_⟩ := center_pair area height mass hu h₁ le_rfl
  obtain ⟨_,ol,orr,_⟩ := outer_pair area height mass le_rfl h₂ hv
  have hsq : (height.val v - height.val u)^2 ≤ (v-u)^2 :=
    sq_le_sq' (by linarith only [cl,ol,h₁]) (by linarith only [cr,orr,h₁])
  have eu := (height_bounds area height (s := u) (abs_le.mpr ⟨by linarith,by linarith⟩)).1
  have ev := (height_bounds area height (abs_le.mpr ⟨by linarith,hv⟩)).1
  have hg : (area.val u+area.val v)/2 ≤ ((height.val u+height.val v)/2)^2+(v-u)^2/4 := by
    linarith only [hsq,eu,ev]
  have he : mass.val v - mass.val u ≤ (v-u)*((area.val u+area.val v)/2)+3/8*(v-u)^2+(v-u)^3 := by
    have au := area_center area hu h₁
    have mu := mass_center mass hu h₁
    have av := area_outer area h₂
    have mv := mass_outer mass h₂
    have eq : mass.val v - mass.val u = (v-u)*((area.val u+area.val v)/2) +
        3*x*y/2 + x^2*y/2 - x*y^2/4 + x^3/6 - y^3/12 := by
      rw [mu,mv,au,av]
      dsimp [x,y]
      ring
    rw [eq,show v-u = x+y by dsimp [x,y]; ring]
    linarith only [sq_nonneg (x-y),pow_nonneg hx 3,pow_nonneg hy 3,
      mul_nonneg (sq_nonneg x) hy,mul_nonneg hx (sq_nonneg y)]
  linarith only [he,mul_le_mul_of_nonneg_left hg hl,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (v-u)),sq_nonneg (v-u)]

private lemma corners_range {u v : ℝ} (h : u ≤ v) :
    0 ≤ corners.val v - corners.val u ∧ corners.val v - corners.val u ≤ 2 := by
  simp only [corners.property]
  split_ifs <;> constructor <;> norm_num1 <;> linarith

private lemma right_error {u v J : ℝ} (hu : -1/2 ≤ u) (h : u ≤ v) (hv : v ≤ 3/2)
    (hs : v-u ≤ 1/1000) (hj : 0 ≤ J) (hh : u < 1/2 → 1/2 < v → 1 ≤ J) :
    mass.val v - mass.val u ≤ (v-u)*(((height.val u+height.val v)/2)^2+(v-u)^2/5+19/50*(v-u)*J) := by
  have hl := sub_nonneg.mpr h
  have he : ((height.val u+height.val v)/2)^2+(v-u)^2/5 ≤
      ((height.val u+height.val v)/2)^2+(v-u)^2/5+19/50*(v-u)*J :=
    le_add_of_nonneg_right (by positivity)
  rcases lt_or_ge u (1/2) with h₁|h₁
  · rcases le_or_gt v (1/2) with h₂|h₂
    · exact (center_error area height mass hu h h₂).trans (mul_le_mul_of_nonneg_left he hl)
    refine (jump_error area height mass hu h₁.le h₂.le hv hs).trans (mul_le_mul_of_nonneg_left ?_ hl)
    linarith only [mul_le_mul_of_nonneg_left (hh h₁ h₂) hl,sq_nonneg (v-u)]
  · exact (outer_error area height mass h₁ h hv).trans (mul_le_mul_of_nonneg_left he hl)

private lemma interval_error {u v : ℝ} (hu : -3/2 ≤ u) (h : u ≤ v) (hv : v ≤ 3/2)
    (hs : v-u ≤ 1/1000) :
    mass.val v - mass.val u ≤ (v-u)*(((height.val u+height.val v)/2)^2+(v-u)^2/5+
      19/50*(v-u)*(corners.val v - corners.val u)) := by
  have hj := (corners_range corners h).1
  rcases le_or_gt (-1/2) u with hu'|hu'
  · refine right_error area height mass hu' h hv hs hj ?_
    intro h₁ h₂
    simp only [corners.property]
    rw [if_neg (not_lt.mpr (hu'.trans h)), if_neg (not_lt.mpr h₂.le),
      if_neg (not_lt.mpr hu'), if_pos h₁]
    norm_num
  have hr := right_error area height mass (by linarith only [hs,hu'] : -1/2 ≤ -v)
    (neg_le_neg h) (by linarith only [hu]) (by linarith only [hs]) hj
  have hc : -v < 1/2 → 1/2 < -u → 1 ≤ corners.val v - corners.val u := by
    intro h₁ _
    simp only [corners.property]
    rw [if_neg (by linarith only [h₁] : ¬v < -1/2),if_pos hu']
    split <;> norm_num
  specialize hr hc
  rw [mass_neg mass,mass_neg mass,height_neg area height,height_neg area height,show -u- -v = v-u by ring,add_comm (height.val v)] at hr
  linarith only [hr]

private lemma scale (n : ℕ) (hn : 16*1000000^3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/1000000 ∧ c^3 * n = 16 := by
  have hn' : (16 : ℝ)*1000000^3 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  let c := (16/(n : ℝ))^((↑(3 : ℕ) : ℝ)⁻¹)
  have he : c^3 = 16/(n : ℝ) :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  refine ⟨c,by dsimp [c]; positivity,?_,by rw [he,div_mul_cancel₀ _ hn0.ne']⟩
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  rw [he]
  exact (div_le_iff₀ hn0).mpr (by linarith only [hn'])

private lemma partition
    (mono' : ∀ {u v}, -3/2 ≤ u → u ≤ v → v ≤ 3/2 → 3*(v-u) ≤ mass.val v - mass.val u)
    (n h : ℕ) (m : ℕ → ℕ) (hp : ∀ i < h, 0 < m i)
    (ht : ∑ i ∈ range h, m i = n) (c : ℝ) (hc : 0 < c) (hm : c^3*n = 16) :
    ∃ s : ℕ → ℝ, s 0 = -3/2 ∧ s h = 3/2 ∧ (∀ i ≤ h, |s i| ≤ 3/2) ∧
      ∀ i < h, s i < s (i+1) ∧ mass.val (s (i+1)) - mass.val (s i) = c^3*m i := by
  let p := fun i => ∑ j ∈ range i, c^3*(m j : ℝ)
  have p0 : p 0 = 0 := by simp [p]
  have ph : p h = 16 := by
    dsimp [p]
    rw [← mul_sum,← Nat.cast_sum,ht,hm]
  have ps (i : ℕ) : p (i+1) = p i + c^3*m i := sum_range_succ _ i
  have pm : Monotone p := monotone_nat_of_le_succ fun i => by
    rw [ps]
    exact le_add_of_nonneg_right (by positivity)
  have f0 : mass.val (-3/2) = 0 := by rw [mass.property]; norm_num
  have fh : mass.val (3/2) = 16 := by rw [mass.property]; norm_num
  have cont : Continuous mass.val := by
    rw [show mass.val = _ from funext mass.property]
    dsimp only
    fun_prop
  have mono : StrictMonoOn mass.val (Set.Icc (-3/2) (3/2)) := by
    intro u hu v hv h
    linarith only [h,mono' hu.1 h.le hv.2]
  have ex (i : ℕ) (hi : i ≤ h) :
      ∃ x ∈ Set.Icc (-3/2 : ℝ) (3/2), mass.val x = p i := by
    apply intermediate_value_Icc (by norm_num : (-3/2 : ℝ) ≤ 3/2) cont.continuousOn
    rw [f0,fh]
    exact ⟨p0 ▸ pm (Nat.zero_le i),ph ▸ pm hi⟩
  choose! s hs he using ex
  refine ⟨s,?_,?_,?_,?_⟩
  · exact mono.injOn (hs 0 (Nat.zero_le h)) (by norm_num) (by rw [he _ (Nat.zero_le h),p0,f0])
  · exact mono.injOn (hs h le_rfl) (by norm_num) (by rw [he h le_rfl,ph,fh])
  · intro i hi
    exact abs_le.mpr ⟨by linarith only [(hs i hi).1],(hs i hi).2⟩
  · intro i hi
    have hf : mass.val (s (i+1)) - mass.val (s i) = c^3*m i := by
      rw [he _ hi,he _ hi.le,ps,add_sub_cancel_left]
    have hp' : (0 : ℝ) < m i := by exact_mod_cast hp i hi
    exact ⟨(mono.lt_iff_lt (hs _ hi.le) (hs _ hi)).mp
      (sub_pos.mp (hf.symm ▸ (by positivity : 0 < c^3*m i))),hf⟩

private lemma layer {u v c m : ℝ} (hu : |u| ≤ 3/2) (hv : |v| ≤ 3/2)
    (h : u < v) (hc : 0 < c) (hc' : c ≤ 1/1000000) (hm : 1 ≤ m)
    (he : mass.val v - mass.val u = c^3*m) :
    3*c*m ≤ ((v-u)*m+(height.val u+height.val v)*Real.sqrt (m-1/4)) +
      ((v-u)/2+2/5*(corners.val v-corners.val u)) := by
  let q := (v-u)/c
  let a := (mass.val v - mass.val u)/(v-u)
  let w := (height.val u+height.val v)/2
  have hl : 0 < v-u := sub_pos.mpr h
  have hq : 0 < q := div_pos hl hc
  have hrel : m*c^2 = a*q := by
    dsimp [a,q]
    rw [he]
    field_simp
  have hlq : v-u = c*q := (mul_div_cancel₀ _ hc.ne').symm
  have hu' : -3/2 ≤ u := by linarith only [(abs_le.mp hu).1]
  have hv' := (abs_le.mp hv).2
  have ha : 3 ≤ a := (le_div_iff₀ hl).mpr (mass_lower mass
    (fun _ _ e f g => (center_pair area height mass e f g).1)
    (fun _ _ e f g => (outer_pair area height mass e f g).1) hu' h.le hv')
  have hw : Real.sqrt 3 ≤ w := by
    dsimp [w]
    linarith only [(height_bounds area height hu).2,(height_bounds area height hv).2]
  have hw0 : 0 ≤ w := (Real.sqrt_nonneg _).trans hw
  have hws : 3 ≤ w^2 := by
    have hx := (sq_le_sq₀ (Real.sqrt_nonneg _) hw0).mpr hw
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hx
  obtain ⟨hj,hj'⟩ := corners_range corners h.le
  have hb (hs : v-u ≤ 1/1000) :
      a-w^2 ≤ (v-u)^2/5 + 19/50*(v-u)*(corners.val v-corners.val u) := by
    rw [sub_le_iff_le_add]
    apply (div_le_iff₀ hl).mpr
    dsimp [w]
    linarith only [interval_error area height mass corners hu' h.le hv' hs]
  have hh := loss_bound hm hc hc' hq hrel hlq ha hw0 hws hj hj' hb
  rwa [show 2*w = height.val u+height.val v by dsimp [w]; ring] at hh

end

/-- A finite threshold suffices. Summing the local errors gives
3/2 + 4/5 = 23/10, below the integer-rounding threshold 37/16. -/
theorem scalar :
  let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
  let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
  ∃ N : ℕ, ∀ n ≥ N, ∀ (h : ℕ) (m : ℕ → ℕ),
    (∀ i < h, 0 < m i) → (∑ i ∈ range h, m i) = n →
    ∃ s : ℕ → ℝ, s 0 = -3/2 ∧ s h = 3/2 ∧ (∀ i ≤ h, |s i| ≤ 3/2) ∧
    432 * (n : ℝ)^2 ≤ ((∑ i ∈ range h, ((s (i+1) - s i) * m i +
      (w (s i) + w (s (i+1))) * Real.sqrt ((m i : ℝ) - 1/4))) + 37/16)^3 := by
  intro A w
  let a := fun s => 6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2)
  let tail := fun t : ℝ => (max t 0)^3/2 - 3*(max t 0)^2/2
  let F := fun s : ℝ => 8 + 27/4*s - s^3/3 + tail (s-1/2) - tail (-s-1/2)
  let b := fun s : ℝ => (if s < -1/2 then 0 else if s < 1/2 then 1 else 2 : ℝ)
  have slope {u v : ℝ} := mass_lower ⟨F,fun _ => rfl⟩
    (fun _ _ e f g => (center_pair ⟨a,fun _ => rfl⟩ ⟨w,fun _ => rfl⟩ ⟨F,fun _ => rfl⟩ e f g).1)
    (fun _ _ e f g => (outer_pair ⟨a,fun _ => rfl⟩ ⟨w,fun _ => rfl⟩ ⟨F,fun _ => rfl⟩ e f g).1)
    (u := u) (v := v)
  refine ⟨16*1000000^3,?_⟩
  intro n hn h m hp hm
  obtain ⟨c,hc,hc',he⟩ := scale n hn
  obtain ⟨s,s0,sh,hs,hi⟩ := partition ⟨F,fun _ => rfl⟩ slope n h m hp hm c hc he
  refine ⟨s,s0,sh,hs,?_⟩
  have hsum := sum_le_sum (s := range h) fun i hi' =>
    layer ⟨a,fun _ => rfl⟩ ⟨w,fun _ => rfl⟩ ⟨F,fun _ => rfl⟩ ⟨b,fun _ => rfl⟩
      (m := m i) (hs _ (mem_range.mp hi').le) (hs _ (mem_range.mp hi'))
      (hi i (mem_range.mp hi')).1 hc hc' (by exact_mod_cast hp i (mem_range.mp hi'))
      (hi i (mem_range.mp hi')).2
  rw [← mul_sum,← Nat.cast_sum,hm,sum_add_distrib] at hsum
  have err : (∑ i ∈ range h, ((s (i+1)-s i)/2 +
      2/5*(b (s (i+1))-b (s i)))) ≤ 37/16 := by
    rw [sum_add_distrib,← sum_div,← mul_sum,sum_range_sub s,
      sum_range_sub (fun i => b (s i)),s0,sh]
    norm_num [b]
  have eq : 432*(n : ℝ)^2 = (3*c*n)^3 := by linear_combination -27*(n : ℝ)^2*he
  rw [eq]
  exact (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.monotone
    (hsum.trans (add_le_add_right err _))

/-! Planar layers at separation √(2/3) have in-plane contact length one
and interplane contact length 1/√3 in projection. Keeping the projected
sets arbitrary isolates a geometric layering problem. -/
def H1 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  ∃ K : ℕ, ∀ k ≥ K, 2 ≤ k → ∀ x : Fin (nk k) → Fin 3 → ℝ, Packing x →
    ∃ (h : ℕ) (L : ℕ → Finset (ℝ × ℝ)), L 0 = ∅ ∧ L (h+1) = ∅ ∧
    (∀ i ≤ h+1, S (L i)) ∧
    (∀ i ≤ h, ∀ p ∈ L i, ∀ q ∈ L (i+1), 1/3 ≤ D p q) ∧
    (∀ i < h, 0 < (L (i+1)).card) ∧ (∑ i ∈ range h, (L (i+1)).card) = nk k ∧
    (contacts x : ℝ) ≤ ∑ i ∈ range h,
      ((E (L (i+1)) (L (i+1)) 1)/2 + E (L (i+1)) (L (i+2)) (1/3))

/-! Local two-layer comparison. Only the first layer's internal contacts
and the crossing contacts need be preserved in total. Each application
may choose new triangular layers independently, even for opposite sides
of one interface. Integer coordinates are relative to two unit vectors
meeting at 60 degrees. -/
def H2 : Prop :=
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (r : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = r then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  ∀ P Q : Finset (ℝ × ℝ), 0 < P.card → S P → S Q →
    (∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ D p q) →
    ∃ A B : Finset (ℤ × ℤ), A.card = P.card ∧ B.card = Q.card ∧
      (E P P 1)/2 + E P Q (1/3) ≤
      (C A A (1,0) + C A A (0,1) + C A A (1,-1)) +
      (C B A (0,0) + C B A (1,0) + C B A (0,1))

lemma interface (r : H2) :
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (t : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = t then (1 : ℝ) else 0
  let S := fun P : Finset (ℝ × ℝ) => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ D p q
  let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
  let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
  ∀ U V : Finset (ℝ × ℝ), 0 < U.card → S U → S V →
    (∀ p ∈ U, ∀ q ∈ V, 1/3 ≤ D p q) → ∀ s : ℝ, |s| ≤ 3/2 →
    2*w s*Real.sqrt ((U.card : ℝ) - 1/4) + 3/2 * (A s - A (-s)) ≤
      3*(U.card : ℝ) - (E U U 1)/2 + (3/2-s)*U.card + (3/2+s)*V.card -
        E U V (1/3) := by
  intro D E S A w U V hm hU hV hUV s hs
  let C := fun (A B : Finset (ℤ × ℤ)) (v : ℤ × ℤ) =>
    ∑ x ∈ A, if x + v ∈ B then (1 : ℝ) else 0
  obtain ⟨P,Q,hp,hq,hc⟩ := r U V hm hU hV hUV
  have he : 2*w s*Real.sqrt ((P.card : ℝ) - 1/4) + 3/2 * (A s - A (-s)) ≤
      3*(P.card : ℝ) - (C P P (1,0) + C P P (0,1) + C P P (1,-1)) +
        (3/2-s)*P.card + (3/2+s)*Q.card -
        (C Q P (0,0) + C Q P (1,0) + C Q P (0,1)) :=
    one_side P Q (by rwa [hp]) s hs
  rw [hp,hq] at he
  linarith only [he,hc]

/-- Pair the two interfaces incident to each layer. The signed term in
the planar bound cancels, even when the stacking orientation changes. -/
lemma combine (m J T w b : ℕ → ℝ) (s : ℕ → ℝ) (h : ℕ)
    (m0 : m 0 = 0) (mh : m (h+1) = 0) (T0 : T 0 = 0) (Th : T h = 0)
    (s0 : s 0 = -3/2) (sh : s h = 3/2) (b0 : b 0 = 0) (bh : b h = 0)
    (up : ∀ i < h, 2*w (i+1)*Real.sqrt (m (i+1) - 1/4) + b (i+1) ≤
      3*m (i+1) - J (i+1) + (3/2-s (i+1))*m (i+1) + (3/2+s (i+1))*m (i+2) - T (i+1))
    (down : ∀ i < h, 2*w i*Real.sqrt (m (i+1) - 1/4) - b i ≤
      3*m (i+1) - J (i+1) + (3/2+s i)*m (i+1) + (3/2-s i)*m i - T i) :
    (∑ i ∈ range h, ((s (i+1)-s i)*m (i+1)+(w i+w (i+1))*Real.sqrt (m (i+1)-1/4))) ≤
      6 * (∑ i ∈ range h, m (i+1)) - ∑ i ∈ range h, (J (i+1)+T (i+1)) := by
  let f := fun i => ((3/2-s i)*m i - (3/2+s i)*m (i+1) - T i + b i)/2
  have hd : f 0 - f h = 0 := by
    dsimp [f]
    rw [s0, sh, m0, mh, T0, Th, b0, bh]
    ring
  calc
    _ ≤ ∑ i ∈ range h, (6*m (i+1) - (J (i+1)+T (i+1)) + (f i - f (i+1))) := by
      apply sum_le_sum
      intro i hi
      dsimp [f]
      linarith only [up i (mem_range.mp hi),down i (mem_range.mp hi)]
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_range_sub', hd, add_zero, mul_sum]

/-- The local comparisons may depend on both layers. Each of the
two sides pays half the cost of the same interface in the original
stack, so these choices need no global compatibility. -/
private lemma upper (p : H1) (r : H2) :
    ∃ K : ℕ, ∀ k ≥ K, 2 ≤ k → ∀ x : Fin (nk k) → Fin 3 → ℝ, Packing x →
      432 * (nk k : ℝ)^2 ≤ (6*(nk k : ℝ) - contacts x + 37/16)^3 := by
  let D := fun p q : ℝ × ℝ => (p.1-q.1)^2 + (p.2-q.2)^2
  let E := fun (P Q : Finset (ℝ × ℝ)) (t : ℝ) =>
    ∑ p ∈ P, ∑ q ∈ Q, if D p q = t then (1 : ℝ) else 0
  let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
  let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
  have dsym (u v) : D u v = D v u := by dsimp [D]; ring
  have esym (P Q t) : E P Q t = E Q P t := by
    dsimp [E]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    rw [dsym]
  obtain ⟨K,p⟩ := p
  obtain ⟨N,q⟩ := scalar
  refine ⟨max K N, fun k hk h₂ x hx => ?_⟩
  obtain ⟨h,L,l0,lh,hP,hQ,hpos,hsum,hcost⟩ :=
    p k (le_trans (le_max_left _ _) hk) h₂ x hx
  have hn : N ≤ nk k := by
    refine le_trans (le_trans (le_max_right _ _) hk) ?_
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [order_formula]
    omega
  obtain ⟨s,s0,sh,hs,hE⟩ := q _ hn h (fun i => (L (i+1)).card) hpos hsum
  let M := fun i => ((L i).card : ℝ)
  let J := fun i => (E (L i) (L i) 1)/2
  let F := fun i => E (L i) (L (i+1)) (1/3)
  let b := fun i => 3/2 * (A (s i) - A (-(s i)))
  have sumM : ∑ i ∈ range h, M (i+1) = (nk k : ℝ) := by
    simpa [M] using congrArg (Nat.cast : ℕ → ℝ) hsum
  refine hE.trans ((show Odd 3 from ⟨1,rfl⟩).strictMono_pow.monotone
    (add_le_add_left ?_ _))
  have step := combine M J F (w ∘ s) b s h (by simp [M,l0]) (by simp [M,lh])
    (by simp [F,E,l0]) (by simp [F,E,lh]) s0 sh
    (by norm_num [b,A,s0]) (by norm_num [b,A,sh])
  have up (i : ℕ) (hi : i < h) := interface r (L (i+1)) (L (i+2)) (hpos i hi)
    (hP _ (by omega)) (hP _ (by omega)) (hQ _ hi) _ (hs _ hi)
  have down (i : ℕ) (hi : i < h) : 2*w (s i)*Real.sqrt (M (i+1)-1/4) - b i ≤
      3*M (i+1) - J (i+1) + (3/2+s i)*M (i+1) + (3/2-s i)*M i - F i := by
    have he : w (-s i) = w (s i) := by
      dsimp [w]
      rw [neg_neg]
      congr 1
      ring
    have hr : 2*w (-s i)*Real.sqrt (M (i+1)-1/4) + 3/2 * (A (-s i)-A (- -s i)) ≤
      3*M (i+1) - J (i+1) + (3/2- -s i)*M (i+1) + (3/2+ -s i)*M i -
        E (L (i+1)) (L i) (1/3) :=
      interface r _ _ (hpos i hi) (hP _ (by omega)) (hP i (by omega))
        (fun u hu v hv => by change _ ≤ D u v; rw [dsym]; exact hQ _ hi.le _ hv _ hu)
        _ (by rw [abs_neg]; exact hs i hi.le)
    rw [he,neg_neg,sub_neg_eq_add,← sub_eq_add_neg,esym (L (i+1)) (L i)] at hr
    dsimp [F,b]
    linarith only [hr]
  have hh := step up down
  rw [sumM] at hh
  exact hh.trans (sub_le_sub_left hcost _)

/-- Cubing leaves a strictly positive polynomial. Since the deficit is
an integer, the analytic error can be as large as 37/16. -/
private lemma gap (k : ℕ) (hk : 2 ≤ k) (z : ℤ)
    (hz : 432 * (nk k : ℝ)^2 ≤ ((z : ℝ) + 37/16)^3) :
    6 * (8 * (k : ℤ)^2 - 11 * k + 4) ≤ z := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [order_formula] at hz
  push_cast at hz
  let d := 48*(r : ℤ)^2 + 30*r + 6
  have h : ((d : ℝ)+21/16)^3 < ((z : ℝ)+37/16)^3 := by
    refine lt_of_lt_of_le ?_ hz
    rw [← sub_pos]
    dsimp [d]
    push_cast
    have eq : 432*(16*(r : ℝ)^3+15*r^2+6*r+1)^2 - (48*(r : ℝ)^2+30*r+6+21/16)^3 =
      27 * (212992*(r : ℝ)^3 + 162048*r^2 + 56352*r + 6217)/4096 := by ring
    rw [eq]
    positivity
  have hl : (d : ℝ) + 21/16 < (z : ℝ) + 37/16 :=
    (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.lt_iff_lt.mp h
  have h' : d < z + 1 := by
    have : (d : ℝ) < (z : ℝ) + 1 := by linarith only [hl]
    exact_mod_cast this
  rw [show 6 * (8 * (↑r.succ : ℤ)^2 - 11 * r.succ + 4) = d by dsimp [d]; ring]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_truncated_octahedron_clusters_most_contacts.main := by
  intro p q
  obtain ⟨K,hu⟩ := upper p q
  refine ⟨K,fun k hk h₂ => ?_⟩
  obtain ⟨x,hx,hl⟩ := realize k h₂
  let S := {m | ∃ y : Fin (nk k) → Fin 3 → ℝ, Packing y ∧ contacts y = m}
  have hx' : contacts x ∈ S := ⟨x,hx,rfl⟩
  have hb : BddAbove S := by
    refine ⟨(Set.univ : Set (Fin (nk k) × Fin (nk k))).ncard,?_⟩
    rintro m ⟨y,_,rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _)
  apply le_antisymm
  · obtain ⟨y,hy,he⟩ := Nat.sSup_mem ⟨contacts x,hx'⟩ hb
    change ((sSup S : ℕ) : ℤ) ≤ _
    rw [← he]
    exact le_sub_comm.mpr (gap k h₂ (6 * (nk k : ℤ) - contacts y) (by
      push_cast
      exact hu k hk h₂ y hy))
  · exact hl.trans (Int.ofNat_le.mpr (le_csSup hb hx'))

end OMA.R_truncated_octahedron_clusters_most_contacts_R2
