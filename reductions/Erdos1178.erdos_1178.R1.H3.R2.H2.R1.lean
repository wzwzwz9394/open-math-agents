import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R2

-- Reduction Erdos1178.erdos_1178.R1.H3.R2.H2.R1 of step Erdos1178.erdos_1178.R1.H3.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1

/-!
A local density bound and a reduction to partitioned triple systems.

The first part adapts the projection argument of L. Gishboliner and
J. Solymosi, A Simple Counting Argument for Dense Linear Hypergraphs,
https://arxiv.org/abs/2606.25931, Lemma 2.1 and Theorem 1.1. Here the
pairs are indexed by their original triples. The pair lemma is proved
by maximal subsets and deletion, without ordering the components.

If no e triples span at most e+3 vertices, project all triples meeting
a base triple A (other than A itself) off A. The local bound compares
the number of these pairs with the size of their union. Summing over
bases and applying Cauchy-Schwarz gives the finite inequality

  9(e-1)|T| ≤ n((e-2)n+3).

In particular, the desired result follows when k(e-2) < 9(e-1)
and n is sufficiently large. This includes every k ≤ 9.

The second part uses induction. To pass from e to e+1, suppose no
e+1 triples span at most e+4 vertices. In any dense remainder delete
triples touching a vertex of degree at most e, losing at most ne.
Apply the inductive result to find e triples on at most e+3 vertices.
They span exactly e+3 vertices since some other triple touches them.
Every outside triple meets their union in at most one vertex.

Choose a largest subfamily partitioned into such groups of e triples.
The remainder cannot be dense enough for another group. This leaves
a sparse four-edge base case and a sparse step on systems partitioned
into closed groups, both subject to the projected-star bounds. These
are the two open hypotheses. Distinct groups need only be disjoint as
sets of triples, and their vertex sets may overlap.
-/

open Finset Filter
variable {α β : Type} [DecidableEq α] [DecidableEq β]
/-- Remove a maximal subfamily of span at most size plus one. Its support is separated. -/
lemma spread (p : α → Finset β) (d : ℕ) (hd : 0 < d) (I : Finset α)
    (hp : ∀ i ∈ I, (p i).card ≤ 2)
    (h₁ : ∀ S ⊆ I, 0 < S.card → S.card ≤ d → S.card < (S.biUnion p).card)
    (h₂ : ∀ S ⊆ I, S.card = d → S.card + 1 < (S.biUnion p).card) :
    d * I.card ≤ (d-1) * (I.biUnion p).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases he : I = ∅
    · simp [he]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    let F := I.powerset.filter fun S => S.card ≤ d ∧ (S.biUnion p).card ≤ S.card + 1
    have hone : {i} ∈ F := by
      simp only [F,mem_filter,mem_powerset,singleton_subset_iff,card_singleton,
        singleton_biUnion]
      exact ⟨hi,hd,hp i hi⟩
    obtain ⟨J,hJ,hmax⟩ := exists_max_image F card ⟨_,hone⟩
    have hj : 0 < J.card := by simpa using hmax _ hone
    obtain ⟨hsub,hjd,hjt⟩ := mem_filter.mp hJ
    have sub : J ⊆ I := mem_powerset.mp hsub
    have hjlt : J.card < d := lt_of_le_of_ne hjd (fun eq => (h₂ J sub eq).not_ge hjt)
    have hcrit := h₁ J sub hj hjd
    let K := I \ J
    have ks : K ⊆ I := sdiff_subset
    have hcard : K.card + J.card = I.card := card_sdiff_add_card_eq_card sub
    have hsmall : K ⊂ I := ⟨ks,fun h => by have := card_le_card h; omega⟩
    have hsep : Disjoint (K.biUnion p) (J.biUnion p) := by
      by_contra hh
      obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hh
      obtain ⟨x,hx,hax⟩ := mem_biUnion.mp ha
      obtain ⟨hxi,hxj⟩ := mem_sdiff.mp hx
      have heq := card_union_add_card_inter (p x) (J.biUnion p)
      have hp1 : 0 < (p x ∩ J.biUnion p).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hax,hb⟩⟩
      have hf : insert x J ∈ F := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxi sub),?_⟩
        rw [card_insert_of_notMem hxj,biUnion_insert]
        have two := hp x hxi
        omega
      have hm := hmax _ hf
      rw [card_insert_of_notMem hxj] at hm
      omega
    have hk := ih K hsmall (fun x hx => hp x (ks hx))
      (fun S h => h₁ S (h.trans ks)) (fun S h => h₂ S (h.trans ks))
    have hjw : d * J.card ≤ (d-1) * (J.biUnion p).card := by
      have hdc : d = (d-1)+1 := by omega
      nlinarith [Nat.mul_le_mul_left (d-1) hcrit,congrArg (fun a => a * J.card) hdc]
    have hs : K ∪ J = I := sdiff_union_of_subset sub
    have hs' : (K.biUnion p).card + (J.biUnion p).card = (I.biUnion p).card := by
      rw [← card_union_of_disjoint hsep,← union_biUnion,hs]
    rw [← hcard,← hs',mul_add,mul_add]
    exact Nat.add_le_add hk hjw

/-- Find l indexed pairs spanning at most l+1 points under the finite density threshold. -/
lemma pair_family (p : α → Finset β) (l : ℕ) (I : Finset α)
    (hp : ∀ i ∈ I, (p i).card ≤ 2) (hl : l ≤ I.card)
    (hd : (l-1) * (I.biUnion p).card < l * I.card) :
    ∃ S ⊆ I, S.card = l ∧ (S.biUnion p).card ≤ l+1 := by
  by_contra hno
  let F := I.powerset.filter fun S => S.card ≤ l ∧ (S.biUnion p).card ≤ S.card
  obtain ⟨J,hJ,hmax⟩ := exists_max_image F card (by exact ⟨∅, by simp [F]⟩)
  obtain ⟨hj,hjl,hjs⟩ := mem_filter.mp hJ
  have sub : J ⊆ I := mem_powerset.mp hj
  have hlt : J.card < l := lt_of_le_of_ne hjl (fun eq => hno ⟨J,sub,eq,by omega⟩)
  let K := I \ J
  let d := l - J.card
  have hsum : d+J.card=l := Nat.sub_add_cancel hjl
  have hks : K ⊆ I := sdiff_subset
  have hk : K.card + J.card = I.card := card_sdiff_add_card_eq_card sub
  have pos : 0 < K.card := by omega
  let g := fun a => p a \ J.biUnion p
  have expand (S : Finset α) (hs : S ⊆ K) :
      J ∪ S ⊆ I ∧ (J ∪ S).card = J.card + S.card ∧
      ((J ∪ S).biUnion p).card = (J.biUnion p).card + (S.biUnion g).card := by
    have dis : Disjoint J S := disjoint_sdiff.mono_right hs
    refine ⟨union_subset sub (hs.trans hks),card_union_of_disjoint dis,?_⟩
    have eq : (J ∪ S).biUnion p = J.biUnion p ∪ S.biUnion g := by
      ext b
      simp only [union_biUnion,mem_union,mem_biUnion,g]
      grind
    rw [eq,card_union_of_disjoint]
    rw [disjoint_left]
    intro b hb hb'
    obtain ⟨a,_,hab⟩ := mem_biUnion.mp hb'
    exact (mem_sdiff.mp hab).2 hb
  have h₁ (S : Finset α) (hs : S ⊆ K) (hsp : 0 < S.card) (hsd : S.card ≤ d) :
      J.card + S.card < (J.biUnion p).card + (S.biUnion g).card := by
    obtain ⟨hsi,hsc,hsu⟩ := expand S hs
    by_contra! hle
    have h' : J ∪ S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hsi, by omega, by omega⟩
    have := hmax _ h'
    omega
  have h₂ (S : Finset α) (hs : S ⊆ K) (hsd : S.card = d) :
      S.card + 1 < (S.biUnion g).card := by
    obtain ⟨hsi,hsc,hsu⟩ := expand S hs
    by_contra! hle
    exact hno ⟨_,hsi,by omega,by omega⟩
  have hgp (a : α) (ha : a ∈ K) : (g a).card ≤ 2 :=
    (card_le_card sdiff_subset).trans (hp a (hks ha))
  have bound := spread g d (by omega) K hgp
    (fun S hs hsp hsd => by have := h₁ S hs hsp hsd; omega) h₂
  obtain ⟨a,ha⟩ := card_pos.mp pos
  have hh := h₁ {a} (singleton_subset_iff.mpr ha) (by simp) (by simpa using (show 1 ≤ d by omega))
  rw [card_singleton,singleton_biUnion] at hh
  have ht := hgp a ha
  have eq : (J.biUnion p).card = J.card := by omega
  have big : K.card < (K.biUnion g).card := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (d-1) hle
    have hmore := Nat.mul_lt_mul_of_pos_right (show d-1 < d by omega) pos
    omega
  have hu := (expand K (by exact Subset.rfl)).2.2
  rw [show J ∪ K = I from union_sdiff_of_subset sub,eq] at hu
  have dec : l-1 = (d-1)+J.card := by omega
  have less : (l-1) * (K.biUnion g).card ≥ l*K.card+J.card := by
    have hm := Nat.mul_le_mul_left J.card big
    rw [dec,add_mul]
    have hm' : l*K.card = d*K.card+J.card*K.card := by rw [← hsum,add_mul]
    nlinarith
  rw [hu,← hk,mul_add,mul_add] at hd
  nlinarith [congrArg (fun a => a*J.card) (show l-1+1=l by omega)]

/-- Restore the base triple after applying the pair lemma to the remaining vertices. -/
lemma lift_star {n e : ℕ} (he : 4 ≤ e)
    (T : Finset (Finset (Fin n))) (ht : ∀ A ∈ T, A.card = 3)
    (A : Finset (Fin n)) (ha : A ∈ T) :
    let I := T.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)
    let p := fun B => B \ A
    e-1 ≤ I.card → (e-2) * (I.biUnion p).card < (e-1) * I.card →
    ∃ U ⊆ T, U.card = e ∧ (U.biUnion id).card ≤ e+3 := by
  intro I p hsize hratio
  have hp (B) (hb : B ∈ I) : (p B).card ≤ 2 := by
    have hb' := (mem_filter.mp hb).1
    have hpos := card_pos.mpr (mem_filter.mp hb).2.2
    rw [inter_comm] at hpos
    have htot := card_inter_add_card_sdiff B A
    have h3 := ht B hb'
    unfold p
    omega
  obtain ⟨S,hs,hc,hsu⟩ := pair_family p (e-1) I hp hsize (by
    rw [show e-1-1 = e-2 by omega]
    exact hratio)
  have hnot : A ∉ S := fun h => (mem_filter.mp (hs h)).2.1 rfl
  refine ⟨insert A S,insert_subset ha (hs.trans (filter_subset _ _)),?_,?_⟩
  · rw [card_insert_of_notMem hnot]; omega
  have hsub : (insert A S).biUnion id ⊆ A ∪ S.biUnion p := by
    intro x hx
    obtain ⟨B,hb,hbx⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hb with rfl | hbs
    · exact mem_union_left _ hbx
    by_cases hx' : x ∈ A
    · exact mem_union_left _ hx'
    exact mem_union_right _ (mem_biUnion.mpr ⟨B,hbs,mem_sdiff.mpr ⟨hbx,hx'⟩⟩)
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  have := ht A ha
  omega

/-- Linearity counts every other incident triple exactly once. -/
lemma star_count {n : ℕ} (T : Finset (Finset (Fin n))) (ht : ∀ A ∈ T, A.card = 3)
    (hl : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1)
    (A : Finset (Fin n)) (ha : A ∈ T) :
    let d := fun v => (T.filter fun B => v ∈ B).card
    let I := T.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)
    ∑ v ∈ A, d v = I.card + 3 := by
  intro d I
  calc
    _ = ∑ B ∈ T, (A ∩ B).card := by
      simp only [d,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro B _
      rw [← card_filter]
      congr 1
    _ = ∑ B ∈ T, ((if B ≠ A ∧ (A ∩ B).Nonempty then 1 else 0) +
          (if A = B then 3 else 0)) := by
      apply sum_congr rfl
      intro B hb
      by_cases h : A = B
      · subst B; simp [ht A ha]
      have hle := hl A ha B hb h
      rw [if_neg h,add_zero]
      by_cases hne : (A ∩ B).Nonempty
      · rw [if_pos ⟨Ne.symm h,hne⟩]
        exact le_antisymm hle (card_pos.mpr hne)
      · rw [if_neg (fun hh => hne hh.2)]
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    _ = _ := by rw [sum_add_distrib,← card_filter,sum_ite_eq,if_pos ha]

/-- Cauchy-Schwarz on degrees, with the second moment written as a sum over triples. -/
lemma degree_moment {n : ℕ} (T : Finset (Finset (Fin n))) (ht : ∀ A ∈ T, A.card = 3) :
    let d := fun v => (T.filter fun B => v ∈ B).card
    (3*T.card)^2 ≤ n * ∑ A ∈ T, ∑ v ∈ A, d v := by
  intro d
  have interchange (f : Fin n → ℕ) : (∑ A ∈ T, ∑ v ∈ A, f v) = ∑ v, d v * f v := by
    calc
      _ = ∑ A ∈ T, ∑ v : Fin n, if v ∈ A then f v else 0 := by
        apply sum_congr rfl
        intro A _
        rw [← sum_filter, show univ.filter (fun v => v ∈ A) = A by ext; simp]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        rw [← sum_filter,sum_const,smul_eq_mul]
  have hc : ∑ v, d v = 3*T.card := by
    have h := interchange (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    rw [← h]
    calc
      _ = ∑ _A ∈ T, 3 := sum_congr rfl (fun A ha => ht A ha)
      _ = 3*T.card := by simp [mul_comm]
  rw [interchange d]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℕ)) d
  simpa only [one_mul,one_pow, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_id,hc,sq] using cs

/-- Without a witness every projected star satisfies a local sparsity condition. -/
lemma local_bound {n e : ℕ} (he : 4 ≤ e) (hn : e+3 ≤ n)
    (T : Finset (Finset (Fin n))) (ht : ∀ A ∈ T, A.card = 3)
    (hno : ¬∃ U ⊆ T, U.card = e ∧ (U.biUnion id).card ≤ e+3)
    (A : Finset (Fin n)) (ha : A ∈ T) :
    let I := T.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)
    let p := fun B => B \ A
    (e-1) * (I.card+3) ≤ (e-2)*n+3 ∧
    (e-1 ≤ I.card → (e-1)*I.card ≤ (e-2)*(I.biUnion p).card) := by
  intro I p
  have hstar (hs : e-1 ≤ I.card) : (e-1)*I.card ≤ (e-2)*(I.biUnion p).card :=
    le_of_not_gt fun hlt => hno (lift_star he T ht A ha hs hlt)
  refine ⟨?_,hstar⟩
  have sub : I.biUnion p ⊆ univ \ A := by
    intro v hv
    obtain ⟨B,_,hv⟩ := mem_biUnion.mp hv
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hv).2⟩
  have size : (I.biUnion p).card + 3 ≤ n := by
    have h := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ,Fintype.card_fin,ht A ha] at h
    have := card_le_card sub
    omega
  have eq : e-1 = (e-2)+1 := by omega
  by_cases hs : e-1 ≤ I.card
  · have h := hstar hs
    have := Nat.mul_le_mul_left (e-2) size
    rw [mul_add] at this ⊢
    omega
  · have hle : I.card ≤ e-2 := by omega
    have h := Nat.mul_le_mul_left (e-1) hle
    have hh := Nat.mul_le_mul_left (e-2) (show e-1+3 ≤ n by omega)
    rw [mul_add,mul_comm (e-2) (e-1)] at hh
    rw [mul_add]
    omega

/-- A finite global bound obtained from all the projected stars. -/
lemma density_bound {n e : ℕ} (he : 4 ≤ e) (hn : e+3 ≤ n)
    (T : Finset (Finset (Fin n))) (ht : ∀ A ∈ T, A.card = 3)
    (hl : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1)
    (hno : ¬∃ U ⊆ T, U.card = e ∧ (U.biUnion id).card ≤ e+3) :
    9*(e-1)*T.card ≤ n*((e-2)*n+3) := by
  by_cases hz : T.card = 0
  · simp [hz]
  let d := fun v => (T.filter fun B => v ∈ B).card
  have hb (A : Finset (Fin n)) (ha : A ∈ T) :
      (e-1) * (∑ v ∈ A, d v) ≤ (e-2)*n+3 := by
    have hh := star_count T ht hl A ha
    dsimp only [d]
    dsimp only at hh
    rw [hh]
    exact (local_bound he hn T ht hno A ha).1
  have hsum := sum_le_sum hb
  rw [← mul_sum, sum_const,smul_eq_mul] at hsum
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  calc
    _ = (e-1)*(3*T.card)^2 := by ring
    _ ≤ (e-1)*(n*∑ A ∈ T, ∑ v ∈ A, d v) :=
      Nat.mul_le_mul_left _ (degree_moment T ht)
    _ = n*((e-1)*∑ A ∈ T, ∑ v ∈ A, d v) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
    _ = _ := by ring

/-- The range of density parameters that can survive the global bound. -/
lemma cutoff {n e k m : ℕ} (hn : 3*k < n) (hd : n^2 < k*m)
    (hb : 9*(e-1)*m ≤ n*((e-2)*n+3)) :
    9*(e-1) ≤ k*(e-2) := by
  by_contra! hlt
  have hpos : 0 < n := by omega
  have ht : n*((k*(e-2)+1)*n) ≤ n*(k*((e-2)*n+3)) := by
    calc
      _ = (k*(e-2)+1)*n^2 := by ring
      _ ≤ 9*(e-1)*n^2 := Nat.mul_le_mul_right _ hlt
      _ ≤ 9*(e-1)*(k*m) := Nat.mul_le_mul_left _ hd.le
      _ = k*(9*(e-1)*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_left ht hpos
  rw [add_mul,one_mul,mul_assoc k,mul_add k] at hh
  omega

/-- Quantify the overlap forbidden to an outside edge in a putative counterexample. -/
lemma add_edge {n e : ℕ} {T F : Finset (Finset (Fin n))}
    (ht : ∀ A ∈ T, A.card = 3)
    (hno : ¬∃ U ⊆ T, U.card = e+1 ∧ (U.biUnion id).card ≤ e+1+3)
    (hf : F ⊆ T) (hc : F.card = e)
    (A : Finset (Fin n)) (ha : A ∈ T) (hout : A ∉ F) :
    e+1+3 + (A ∩ F.biUnion id).card < 3 + (F.biUnion id).card := by
  have hl : e+1+3 < ((insert A F).biUnion id).card := by
    by_contra! h
    exact hno ⟨_,insert_subset ha hf,by rw [card_insert_of_notMem hout,hc],h⟩
  rw [biUnion_insert,id_eq] at hl
  have h := card_union_add_card_inter A (F.biUnion id)
  rw [ht A ha] at h
  omega

/-- Low-degree pruning forces an inductively obtained group to have full span. -/
lemma extract_block {n e k : ℕ} (he : 4 ≤ e) (hn : 4*k*e ≤ n)
    (T : Finset (Finset (Fin n))) (ht : ∀ A ∈ T, A.card = 3)
    (hl : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1)
    (hno : ¬∃ U ⊆ T, U.card = e+1 ∧ (U.biUnion id).card ≤ e+1+3)
    (ih : ∀ L : Finset (Finset (Fin n)), (∀ A ∈ L, A.card = 3) →
      (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) →
      n^2 < 4*k*L.card → ∃ F ⊆ L, F.card = e ∧ (F.biUnion id).card ≤ e+3)
    (R : Finset (Finset (Fin n))) (hr : R ⊆ T) (hd : n^2 < 2*k*R.card) :
    ∃ F ⊆ R, F.card = e ∧ (F.biUnion id).card = e+3 := by
  let J := fun v : Fin n => R.filter fun A => v ∈ A
  let Z := univ.filter fun v : Fin n => (J v).card ≤ e
  let L := R \ Z.biUnion J
  have hsub : L ⊆ R := sdiff_subset
  have hb : (Z.biUnion J).card ≤ n*e := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _v ∈ Z, e := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ = Z.card*e := by rw [sum_const,smul_eq_mul]
      _ ≤ n*e := Nat.mul_le_mul_right _ (by simpa using (card_le_univ Z))
  have hd' : n^2 < 4*k*L.card := by
    have hbad : Z.biUnion J ⊆ R := by
      intro A ha
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hv).1
    have hcard : L.card + (Z.biUnion J).card = R.card := card_sdiff_add_card_eq_card hbad
    have h1 := Nat.mul_le_mul_left (4*k) hb
    have h2 := Nat.mul_le_mul_left n hn
    rw [← hcard] at hd
    nlinarith
  obtain ⟨F,hf,hc,hs⟩ := ih L (fun A ha => ht A (hr (hsub ha)))
    (fun A ha B hb => hl A (hr (hsub ha)) B (hr (hsub hb))) hd'
  refine ⟨F,hf.trans hsub,hc,le_antisymm hs ?_⟩
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by rw [ht A (hr (hsub (hf ha)))]; decide)
  have hdeg : e < (J v).card := by
    by_contra! h
    apply (mem_sdiff.mp (hf ha)).2
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,mem_filter.mpr ⟨hsub (hf ha),hv⟩⟩
  obtain ⟨B,hB⟩ := sdiff_nonempty.mpr (show ¬ J v ⊆ F from fun h => by
    have := card_le_card h; omega)
  obtain ⟨hbj,hbf⟩ := mem_sdiff.mp hB
  obtain ⟨hbr,hvb⟩ := mem_filter.mp hbj
  have hi : 0 < (B ∩ F.biUnion id).card :=
    card_pos.mpr ⟨v,mem_inter.mpr ⟨hvb,mem_biUnion.mpr ⟨A,ha,hv⟩⟩⟩
  have h := add_edge ht hno (hf.trans (hsub.trans hr)) hc B (hr hbr) hbf
  omega

/-- A largest union of disjoint groups retains more than half the required density. -/
lemma select_blocks (T : Finset α) (k n : ℕ) (good : Finset α → Prop)
    (hd : n^2 < k*T.card)
    (hblock : ∀ R ⊆ T, n^2 < 2*k*R.card → ∃ F ⊆ R, F.Nonempty ∧ good F) :
    ∃ S ⊆ T, n^2 < 2*k*S.card ∧ ∃ P : Finset (Finset α),
      P.biUnion id = S ∧ (∀ F ∈ P, good F) ∧
      ∀ F ∈ P, ∀ G ∈ P, F ≠ G → Disjoint F G := by
  classical
  let Z := T.powerset.filter fun S => ∃ P : Finset (Finset α),
      P.biUnion id = S ∧ (∀ F ∈ P, good F) ∧
      ∀ F ∈ P, ∀ G ∈ P, F ≠ G → Disjoint F G
  have h0 : ∅ ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),∅,by simp⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image Z card ⟨_,h0⟩
  have hs := mem_powerset.mp (mem_filter.mp hS).1
  refine ⟨S,hs,?_,(mem_filter.mp hS).2⟩
  by_contra! hlow
  have hc := card_sdiff_add_card_eq_card hs
  have hrem : n^2 < 2*k*(T \ S).card := by
    rw [← hc] at hd
    nlinarith
  obtain ⟨F,hf,hne,hgood⟩ := hblock _ sdiff_subset hrem
  obtain ⟨P,hP,hall,hpair⟩ := (mem_filter.mp hS).2
  have hdis : Disjoint F S := (disjoint_sdiff.mono_right hf).symm
  have separate (G) (hg : G ∈ P) : Disjoint F G := by
    apply hdis.mono_right
    rw [← hP]
    exact fun a ha => mem_biUnion.mpr ⟨G,hg,ha⟩
  have hnew : F ∪ S ∈ Z := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hf.trans sdiff_subset) hs),
      insert F P,by rw [biUnion_insert,id_eq,hP],?_,?_⟩
    · intro G hG
      rcases mem_insert.mp hG with rfl|hGP
      · exact hgood
      · exact hall G hGP
    · intro G hG H hH hne'
      rcases mem_insert.mp hG with rfl|hGP
      · exact separate _ ((mem_insert.mp hH).resolve_left (Ne.symm hne'))
      rcases mem_insert.mp hH with rfl|hHP
      · exact (separate _ hGP).symm
      · exact hpair _ hGP _ hHP hne'
  have h := hmax _ hnew
  rw [card_union_of_disjoint hdis] at h
  have := card_pos.mpr hne
  omega

/-- The sparse four-edge base case with a bound on every projected star. -/
def H1 : Prop :=
  ∀ k : ℕ, 27 ≤ 2*k → ∀ᶠ n : ℕ in atTop,
    ∀ T : Finset (Finset (Fin n)), (∀ A ∈ T, A.card = 3) →
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) →
      n^2 < k*T.card → 27*T.card ≤ n*(2*n+3) →
      (∀ A ∈ T, let I := T.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)
        3 ≤ I.card → 3*I.card ≤ 2*(I.biUnion (fun B => B \ A)).card) →
      ∃ U ⊆ T, U.card = 4 ∧ (U.biUnion id).card ≤ 7

/-- The sparse step only for a partition into closed groups of exactly e triples on e+3 vertices. -/
def H2 : Prop :=
  ∀ e : ℕ, 4 ≤ e → ∀ k : ℕ, 9*e ≤ k*(e-1) → ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (Finset (Fin n)), (∀ A ∈ S, A.card = 3) →
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) →
      n^2 < 2*k*S.card → 9*e*S.card ≤ n*((e-1)*n+3) →
      (∀ A ∈ S, let I := S.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)
        e ≤ I.card → e*I.card ≤ (e-1)*(I.biUnion (fun B => B \ A)).card) →
      (∃ P : Finset (Finset (Finset (Fin n))), P.biUnion id = S ∧
        (∀ F ∈ P, F.card = e ∧ (F.biUnion id).card = e+3 ∧
          ∀ A ∈ S, A ∉ F → (A ∩ F.biUnion id).card ≤ 1) ∧
        ∀ F ∈ P, ∀ G ∈ P, F ≠ G → Disjoint F G) →
      ∃ U ⊆ S, U.card = e+1 ∧ (U.biUnion id).card ≤ e+1+3

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1_H3_R2.H2 := by
  intro h₁ h₂ e he
  induction e, he using Nat.le_induction with
  | base =>
    intro k
    have ready : ∀ᶠ n : ℕ in atTop, 27 ≤ 2*k →
        ∀ T : Finset (Finset (Fin n)), (∀ A ∈ T, A.card = 3) →
          (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) →
          n^2 < k*T.card → 27*T.card ≤ n*(2*n+3) →
          (∀ A ∈ T, let I := T.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty)
            3 ≤ I.card → 3*I.card ≤ 2*(I.biUnion (fun B => B \ A)).card) →
          ∃ U ⊆ T, U.card = 4 ∧ (U.biUnion id).card ≤ 7 := by
      by_cases hk : 27 ≤ 2*k
      · filter_upwards [h₁ k hk] with n h using fun _ => h
      · exact Eventually.of_forall (fun _ h => (hk h).elim)
    filter_upwards [eventually_ge_atTop 7, eventually_gt_atTop (3*k), ready] with n hn hnk hbase
    intro T ht hl hd
    by_contra hno
    have hb := density_bound (le_refl 4) hn T ht hl hno
    have hk := cutoff hnk hd hb
    have hk' : 27 ≤ 2*k := by rw [mul_comm]; exact hk
    apply hno (hbase hk' T ht hl hd hb ?_)
    intro A ha
    exact (local_bound (le_refl 4) hn T ht hno A ha).2
  | succ e he ih =>
    intro k
    have hlarge : 4 ≤ e+1 := by omega
    by_cases hk : 9*e ≤ k*(e-1)
    · filter_upwards [eventually_ge_atTop (e+1+3), eventually_ge_atTop (4*k*e),
        ih (4*k), h₂ e he k hk] with n hn hne hind step
      intro T ht hl hd
      by_contra hno
      let good := fun F : Finset (Finset (Fin n)) => F.card = e ∧ (F.biUnion id).card = e+3
      have blocks (R) (hr : R ⊆ T) (hd' : n^2 < 2*k*R.card) :
          ∃ F ⊆ R, F.Nonempty ∧ good F := by
        obtain ⟨F,hf,hc,hs⟩ := extract_block he hne T ht hl hno hind R hr hd'
        exact ⟨F,hf,card_pos.mp (by omega),hc,hs⟩
      obtain ⟨S,hs,hsd,P,hp,hg,hdis⟩ := select_blocks T k n good hd blocks
      have hst := fun A (ha : A ∈ S) => ht A (hs ha)
      have hsl := fun A (ha : A ∈ S) B (hb : B ∈ S) => hl A (hs ha) B (hs hb)
      have hsno : ¬∃ U ⊆ S, U.card = e+1 ∧ (U.biUnion id).card ≤ e+1+3 := by
        rintro ⟨U,hu,hc,hv⟩
        exact hno ⟨U,hu.trans hs,hc,hv⟩
      have hbound := density_bound hlarge hn S hst hsl hsno
      rw [show e+1-1 = e by omega, show e+1-2 = e-1 by omega] at hbound
      apply hsno (step S hst hsl hsd hbound ?_ ?_)
      · intro A ha
        have hb := (local_bound hlarge hn S hst hsno A ha).2
        rw [show e+1-1 = e by omega, show e+1-2 = e-1 by omega] at hb
        exact hb
      · refine ⟨P,hp,?_,hdis⟩
        intro F hf
        obtain ⟨hc,hv⟩ := hg F hf
        refine ⟨hc,hv,?_⟩
        intro A ha hout
        have hfs : F ⊆ S := by
          rw [← hp]
          exact fun B hb => mem_biUnion.mpr ⟨F,hf,hb⟩
        have := add_edge hst hsno hfs hc A ha hout
        omega
    · filter_upwards [eventually_ge_atTop (e+1+3),eventually_gt_atTop (3*k)] with n hn hnk
      intro T ht hl hd
      by_contra hno
      have hbad := cutoff hnk hd (density_bound hlarge hn T ht hl hno)
      rw [show e+1-1 = e by omega, show e+1-2 = e-1 by omega] at hbad
      exact hk hbad

end OMA.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1
