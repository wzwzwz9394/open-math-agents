import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1

/-!
Write n for the group order and D for s G. Translation by a term commuting
with the whole sequence preserves products of length n. After such a
translation, remove a largest set U realizing all product-one lengths
from zero through its size u. A block of length at most u+1 outside U
would extend this interval. Thus either we have already reached n or
u < D-1 and the remaining positions contain no such block.

We use the unique-product inequality to turn this absence into a strict
multiplicity gap. In the case u > 0 only an interval of target lengths
is needed on the remaining positions.
-/

namespace OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1_H4_R2

open OMA.S_opg_gaos_theorem_for_nonabelian_groups
open Finset
open scoped Pointwise Classical

variable {G : Type} [Group G] {m : ℕ}

private lemma emptyWord (a : Fin m → G) (X : Finset (Fin m)) : (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = 0 ∧ (w.map a).prod = 1) :=
  ⟨[], by simp⟩

private lemma davenport [Fintype G] (a : Fin m → G) (X : Finset (Fin m))
    (h : s G ≤ X.card) : ∃ k, 0 < k ∧ k ≤ s G ∧ (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = k ∧ (w.map a).prod = 1) := by
  classical
  have hn : {r : ℕ | ∀ b : Fin r → G, ∃ k, 0 < k ∧ HasProdOneSubseq b k}.Nonempty := by
    let n := Fintype.card G
    refine ⟨n*n+1, fun b => ?_⟩
    obtain ⟨x,hx⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card b (n := n)
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hx.le
    refine ⟨n, Fintype.card_pos, T.orderEmbOfFin ht, (T.orderEmbOfFin ht).injective, ?_⟩
    have hv (i : Fin n) : b (T.orderEmbOfFin ht i) = x :=
      (mem_filter.mp (hT (T.orderEmbOfFin_mem ht i))).2
    simp only [hv, List.ofFn_const, List.prod_replicate]
    exact pow_card_eq_one
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq h
  let e := T.orderEmbOfFin ht
  have hd : ∀ b : Fin (s G) → G, ∃ k, 0 < k ∧ HasProdOneSubseq b k := Nat.sInf_mem hn
  obtain ⟨k,hk,j,hj,hp⟩ := hd (fun i => a (e i))
  refine ⟨k,hk,by simpa using Fintype.card_le_of_injective j hj,
    List.ofFn (e ∘ j), List.nodup_ofFn.mpr (e.injective.comp hj), ?_, List.length_ofFn, ?_⟩
  · intro i hi
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hi
    exact hT (T.orderEmbOfFin_mem ht _)
  · rw [List.map_ofFn]
    exact hp

/-- With a unique representation of one, a common nonidentity element
gives two opposite transfers. Their total sizes average to the original
size. In a tie we decrease the first factor. -/
private lemma unique_prod [Fintype G] (A B : Finset G) (ha : 1 ∈ A) (hb : 1 ∈ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x*y = 1 → x = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  by_cases hc : ∀ x ∈ A ∩ B, x = 1
  · have hsub : A ∪ B ⊆ A * B := by
      intro x hx
      rcases mem_union.mp hx with h'|h'
      · exact mem_mul.mpr ⟨x,h',1,hb,mul_one _⟩
      · exact mem_mul.mpr ⟨1,ha,x,h',one_mul _⟩
    have hsmall : A ∩ B ⊆ {1} := fun x hx => mem_singleton.mpr (hc x hx)
    have ht := card_le_card hsmall
    rw [card_singleton] at ht
    have := card_le_card hsub
    have := card_union_add_card_inter A B
    omega
  push Not at hc
  obtain ⟨e,he,hn⟩ := hc
  obtain ⟨ea,eb⟩ := mem_inter.mp he
  let C := A.filter fun x => x*e ∈ A
  let D := B.filter fun y => e*y ∈ B
  let P := A ∪ A.image (· * e)
  let Q := B ∪ B.image (e * ·)
  have hC : C.card < A.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _, fun hh => ?_⟩
    have hall (k : ℕ) : e^k ∈ A := by
      induction k with
      | zero => simpa using ha
      | succ k ih => rw [pow_succ]; exact (mem_filter.mp (hh ih)).2
    have hp : e^(orderOf e - 1) * e = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos e), pow_orderOf_eq_one]
    rw [h _ (hall _) e eb hp, one_mul] at hp
    exact hn hp
  have counts (S : Finset G) (f : G → G) (hf : Function.Injective f) :
      (S.filter (fun x => f x ∈ S)).card + (S ∪ S.image f).card = S.card + S.card := by
    have heq : (S.filter (fun x => f x ∈ S)).image f = S ∩ S.image f := by
      ext x
      simp only [mem_image, mem_filter, mem_inter]
      grind
    have ht := card_union_add_card_inter S (S.image f)
    rw [← heq, card_image_of_injective _ hf, card_image_of_injective _ hf] at ht
    omega
  have hP : C.card + P.card = A.card + A.card := counts A _ (mul_left_injective e)
  have hQ : D.card + Q.card = B.card + B.card := counts B _ (mul_right_injective e)
  have hAB := card_le_univ A
  have hBB := card_le_univ B
  by_cases hsize : A.card + B.card ≤ C.card + Q.card
  · have hsub : C * Q ⊆ A * B := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      obtain ⟨hx,he'⟩ := mem_filter.mp hx
      rcases mem_union.mp hy with hy|hy
      · exact mem_mul.mpr ⟨x,hx,y,hy,rfl⟩
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
      exact mem_mul.mpr ⟨x*e,he',b,hb',mul_assoc _ _ _⟩
    have hr := unique_prod C Q (mem_filter.mpr ⟨ha,by simpa using ea⟩)
      (mem_union_left _ hb) (by
        intro x hx y hy hxy
        obtain ⟨hx,he'⟩ := mem_filter.mp hx
        rcases mem_union.mp hy with hy|hy
        · exact h x hx y hy hxy
        obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
        rw [← mul_assoc] at hxy
        exact h x hx e eb (h _ he' b hb' hxy))
    have := card_le_card hsub
    omega
  · have hsub : P * D ⊆ A * B := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      obtain ⟨hy,he'⟩ := mem_filter.mp hy
      rcases mem_union.mp hx with hx|hx
      · exact mem_mul.mpr ⟨x,hx,y,hy,rfl⟩
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
      exact mem_mul.mpr ⟨b,hb',e*y,he',(mul_assoc _ _ _).symm⟩
    have hr := unique_prod P D (mem_union_left _ ha)
      (mem_filter.mpr ⟨hb,by simpa using eb⟩) (by
        intro x hx y hy hxy
        obtain ⟨hy,he'⟩ := mem_filter.mp hy
        rcases mem_union.mp hx with hx|hx
        · exact h x hx y hy hxy
        obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
        change b*e*y = 1 at hxy
        rw [mul_assoc] at hxy
        rw [h _ hb' _ he' hxy,one_mul] at hxy
        exact (hn (h e ea y hy hxy)).elim)
    have := card_le_card hsub
    omega
termination_by (2 * Fintype.card G - (A.card+B.card), A.card)
decreasing_by
  all_goals simp_wf
  all_goals have pbound := card_le_univ P
  all_goals have dbound := card_le_univ D
  all_goals simp [C,D,P,Q] at hsize hC hP hQ pbound dbound
  all_goals omega

/-- Peel off a row containing one occurrence of each value. Ordered
products on the smaller set can be multiplied on the right by one
entry of the row without reusing any position. -/
private lemma growth [Fintype G] (a : Fin m → G) (X : Finset (Fin m)) (r : ℕ)
    (hm : ∀ g, (X.filter (fun i => a i = g)).card ≤ r)
    (hf : ∀ k, 0 < k → k ≤ r → ¬ (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = k ∧ (w.map a).prod = 1)) :
    ∃ A : Finset G, 1 ∈ A ∧ X.card < A.card ∧ ∀ x ∈ A, ∃ k ≤ r, (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = k ∧ (w.map a).prod = x) := by
  induction r generalizing X with
  | zero =>
    have he : X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (Nat.not_lt_of_ge (hm (a i))) (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
    refine ⟨{1},by simp,by simp [he], fun x hx => ?_⟩
    rw [mem_singleton.mp hx]
    exact ⟨0,le_rfl,emptyWord _ _⟩
  | succ r ih =>
    obtain ⟨R,hr,hinj,hi⟩ := exists_subset_injOn_image_eq_of_surjOn (f := a)
      (X : Set (Fin m)) (X.image a) (by simp [Set.SurjOn])
    have hR : R ⊆ X := hr
    let Y := X \ R
    have hs : Y ⊆ X := sdiff_subset
    have hmul (g : G) : (Y.filter (fun i => a i = g)).card ≤ r := by
      by_cases hg : g ∈ X.image a
      · obtain ⟨i,hiR,rfl⟩ := mem_image.mp (hi.symm ▸ hg : g ∈ R.image a)
        have hsub : Y.filter (fun j => a j = a i) ⊆ (X.filter (fun j => a j = a i)).erase i := by
          intro j hj
          obtain ⟨hj,he⟩ := mem_filter.mp hj
          exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hj).2 (e.symm ▸ hiR),
            mem_filter.mpr ⟨hs hj,he⟩⟩
        have := card_le_card hsub
        have him : i ∈ X.filter (fun j => a j = a i) := mem_filter.mpr ⟨hR hiR,rfl⟩
        rw [card_erase_of_mem him] at this
        have := hm (a i)
        omega
      · have he : Y.filter (fun i => a i = g) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hiY
          obtain ⟨h,h'⟩ := mem_filter.mp hiY
          exact hg (mem_image.mpr ⟨i,hs h,h'⟩)
        simp [he]
    have liftW {k x} : (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ Y) ∧
        w.length = k ∧ (w.map a).prod = x) → (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = k ∧ (w.map a).prod = x) := by
      rintro ⟨l,hl,hy,hk,hp⟩
      exact ⟨l,hl,fun i h => hs (hy i h),hk,hp⟩
    obtain ⟨A,ha,hc,hrep⟩ := ih Y hmul (fun k hk hk' hw =>
      hf k hk (by omega) (liftW hw))
    have extend {x} (hx : x ∈ A) {i} (hiR : i ∈ R) :
        ∃ k, 0 < k ∧ k ≤ r+1 ∧ (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = k ∧ (w.map a).prod = (x*a i)) := by
      obtain ⟨k,hk,l,hl,hy,he,hp⟩ := hrep x hx
      refine ⟨k+1,by omega,by omega,l ++ [i],?_,?_,by simp [he],by simp [hp]⟩
      · refine List.nodup_append.mpr ⟨hl,by simp,?_⟩
        intro j hj t ht
        rw [List.mem_singleton.mp ht]
        exact fun e => (mem_sdiff.mp (hy j hj)).2 (e.symm ▸ hiR)
      · intro j hj
        rcases List.mem_append.mp hj with hj|hj
        · exact hs (hy j hj)
        · rw [List.mem_singleton.mp hj]; exact hR hiR
    have bad {x} (hx : x ∈ A) {i} (hiR : i ∈ R) (he : x*a i = 1) : False := by
      obtain ⟨k,hk,hle,hw⟩ := extend hx hiR
      exact hf k hk hle (he ▸ hw)
    let B := insert 1 (R.image a)
    have hb : B.card = R.card+1 := by
      have hne : 1 ∉ R.image a := by
        intro h
        obtain ⟨i,hiR,hi1⟩ := mem_image.mp h
        exact bad ha hiR (by simpa using hi1)
      unfold B
      rw [card_insert_of_notMem hne, card_image_of_injOn hinj]
    have hbound := unique_prod A B ha (mem_insert_self _ _) (by
      intro x hx y hy hxy
      rcases mem_insert.mp hy with rfl|hy
      · simpa using hxy
      obtain ⟨i,hiR,rfl⟩ := mem_image.mp hy
      exact (bad hx hiR hxy).elim)
    refine ⟨A*B,mem_mul.mpr ⟨1,ha,1,mem_insert_self _ _,one_mul _⟩,?_,?_⟩
    · have hcount : Y.card + R.card = X.card := card_sdiff_add_card_eq_card hR
      omega
    · intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      rcases mem_insert.mp hy with rfl|hy
      · obtain ⟨k,hk,hw⟩ := hrep x hx
        rw [mul_one]
        exact ⟨k,by omega,liftW hw⟩
      obtain ⟨i,hiR,rfl⟩ := mem_image.mp hy
      obtain ⟨k,_,hle,hw⟩ := extend hx hiR
      exact ⟨k,hle,hw⟩

private lemma joinWords {a : Fin m → G} {U V : Finset (Fin m)} {k t : ℕ}
    (hd : Disjoint U V) (hu : (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ U) ∧
        w.length = k ∧ (w.map a).prod = 1)) (hv : (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ V) ∧
        w.length = t ∧ (w.map a).prod = 1)) :
    (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ (U ∪ V)) ∧
        w.length = (k+t) ∧ (w.map a).prod = 1) := by
  obtain ⟨l,hl,hU,hk,hp⟩ := hu
  obtain ⟨r,hr,hV,ht,hq⟩ := hv
  refine ⟨l ++ r,List.nodup_append.mpr ⟨hl,hr,?_⟩,?_,by simp [hk,ht],by simp [hp,hq]⟩
  · intro i hi j hj e
    exact disjoint_left.mp hd (hU i hi) (e.symm ▸ hV j hj)
  · intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact mem_union_left _ (hU i h)
    · exact mem_union_right _ (hV i h)

private lemma outside {a : Fin m → G} {U : Finset (Fin m)}
    (hu : (∀ k ≤ U.card, (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ U) ∧
        w.length = k ∧ (w.map a).prod = 1))) (hmax : ∀ V : Finset (Fin m), (∀ k ≤ V.card, (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ V) ∧
        w.length = k ∧ (w.map a).prod = 1)) → V.card ≤ U.card) :
    ∀ k, 0 < k → k ≤ U.card+1 → ¬ (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ Uᶜ) ∧
        w.length = k ∧ (w.map a).prod = 1) := by
  rintro k hk hle ⟨l,hl,hm,he,hp⟩
  have hd : Disjoint U l.toFinset := by
    exact disjoint_left.mpr fun i hi hi' => mem_compl.mp (hm i (List.mem_toFinset.mp hi')) hi
  have hc : (U ∪ l.toFinset).card = U.card+k := by
    rw [card_union_of_disjoint hd, List.toFinset_card_of_nodup hl, he]
  have hfull : ∀ k ≤ (U ∪ l.toFinset).card, (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ (U ∪ l.toFinset)) ∧
        w.length = k ∧ (w.map a).prod = 1) := by
    intro t ht
    by_cases h : t ≤ U.card
    · simpa using joinWords hd (hu t h) (emptyWord _ _)
    have hw : (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ l.toFinset) ∧
        w.length = k ∧ (w.map a).prod = 1) := ⟨l,hl,fun _ hi => List.mem_toFinset.mpr hi,he,hp⟩
    have hj := joinWords hd (hu (t-k) (by omega)) hw
    rwa [Nat.sub_add_cancel (by omega : k ≤ t)] at hj
  have := hmax _ hfull
  omega

/-- The case with no term commuting with the whole sequence. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x*y ≠ y*x) →
    ∀ (a : Fin (s G + Fintype.card G - 1) → G),
    (∀ i, ∃ j, a i * a j ≠ a j * a i) →
    HasProdOneSubseq a (Fintype.card G)

/-- On the remaining positions the length may be short by up to u.
Every central value has multiplicity at most u, while some value
has multiplicity at least u+2. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x*y ≠ y*x) →
    ∀ (m u : ℕ) (a : Fin m → G) (X : Finset (Fin m)),
    0 < u → u + 1 < s G → u < Fintype.card G →
    X.card + u = s G + Fintype.card G - 1 →
    (∀ k, 0 < k → k ≤ u+1 → ¬ (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = k ∧ (w.map a).prod = 1)) →
    (∀ g : G, (∀ y : G, g*y = y*g) → (X.filter (fun i => a i = g)).card ≤ u) →
    (∃ g : G, u+2 ≤ (X.filter (fun i => a i = g)).card) →
    ∃ k, k ≤ Fintype.card G ∧ Fintype.card G ≤ k + u ∧ (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length = k ∧ (w.map a).prod = 1)

/-- Translate by a most frequent term among those commuting with all
entries. Commutation with the sequence suffices to undo the translation. -/
theorem main : H1 → H2 → OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H4 := by
  intro h1 h2 G _ _ hn
  have normalized {m : ℕ}
      (a : Fin m → G) (hm : m = s G + Fintype.card G - 1)
      (hone : ∃ i, a i = 1)
      (hmodal : ∀ g : G, (∀ i, g * a i = a i * g) →
        (univ.filter (fun i => a i = g)).card ≤ (univ.filter (fun i => a i = 1)).card) :
      ∃ V : Finset (Fin m), (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ V) ∧
        w.length = (Fintype.card G) ∧ (w.map a).prod = 1) := by
    let Full := fun (a : Fin m → G) (U : Finset (Fin m)) => ∀ k ≤ U.card, (∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ U) ∧
        w.length = k ∧ (w.map a).prod = 1)
    let Z := univ.filter (fun i => a i = 1)
    have hz : Full a Z := by
      intro k hk
      obtain ⟨T,ht,he⟩ := exists_subset_card_eq hk
      refine ⟨T.toList,T.nodup_toList,fun i hi => ht (mem_toList.mp hi),by simp [he],?_⟩
      apply List.prod_eq_one
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact (mem_filter.mp (ht (mem_toList.mp hi))).2
    obtain ⟨U,hU,hmax⟩ := exists_max_image (univ.filter (Full a)) Finset.card
      ⟨Z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
    have hu := (mem_filter.mp hU).2
    have htop : ∀ V, Full a V → V.card ≤ U.card :=
      fun V hv => hmax _ (mem_filter.mpr ⟨mem_univ _,hv⟩)
    have hzu := htop Z hz
    by_cases h : Fintype.card G ≤ U.card
    · exact ⟨U,hu _ h⟩
    have hf := outside hu htop
    have htotal : Uᶜ.card + U.card = m := by
      rw [card_compl,Fintype.card_fin,Nat.sub_add_cancel]
      simpa using card_le_univ U
    have hD : U.card+1 < s G := by
      by_contra! hle
      obtain ⟨k,hk,hk',hw⟩ := davenport a Uᶜ (by omega)
      exact hf k hk (hk'.trans hle) hw
    have hheavy : ∃ g, U.card+2 ≤ (Uᶜ.filter (fun i => a i = g)).card := by
      by_contra! hsmall
      obtain ⟨A,_,ha,_⟩ := growth a Uᶜ (U.card+1) (fun g => by have := hsmall g; omega) hf
      have := card_le_univ A
      omega
    have hcentral (g : G) (hc : ∀ y : G, g*y = y*g) :
        (Uᶜ.filter (fun i => a i = g)).card ≤ U.card :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans
        ((hmodal g (fun i => hc (a i))).trans hzu)
    obtain ⟨i,hi⟩ := hone
    have hpos : 0 < Z.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨k,hk,hle,hw⟩ := h2 G hn m U.card a Uᶜ (by omega) hD (by omega)
      (htotal.trans hm) hf hcentral hheavy
    have hj := joinWords disjoint_compl_right (hu (Fintype.card G-k) (by omega)) hw
    rw [Nat.sub_add_cancel hk] at hj
    exact ⟨_,hj⟩

  apply Nat.sInf_le
  intro a
  let I := univ.filter fun i => ∀ j, a i * a j = a j * a i
  by_cases hi : I.Nonempty
  · obtain ⟨i,hi,hbest⟩ := exists_max_image I
      (fun i => (univ.filter fun j => a j = a i).card) hi
    let c := a i
    have hc (j) : Commute c (a j) := (mem_filter.mp hi).2 j
    let b := fun j => a j * c⁻¹
    have hfreq (g : G) : (univ.filter fun j => b j = g) =
        (univ.filter fun j => a j = g*c) := by
      ext j
      simp only [mem_filter, b, mul_inv_eq_iff_eq_mul]
    have hmodal : ∀ g, (∀ j, g * b j = b j * g) →
        (univ.filter fun j => b j = g).card ≤ (univ.filter fun j => b j = 1).card := by
      intro g hg
      rw [hfreq,hfreq,one_mul]
      by_cases hex : ∃ t, a t = g*c
      · obtain ⟨t,ht⟩ := hex
        have bt : b t = g := by simp [b,ht]
        have hc' (j) : Commute c (b j) :=
          (hc j).mul_right (Commute.refl c).inv_right
        have hI : t ∈ I := by
          refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
          have hgj : Commute g (b j) := hg j
          have hgc : Commute g c := bt ▸ (hc' t).symm
          have hj : Commute (g*c) (b j*c) :=
            (hgj.mul_left (hc' j)).mul_right (hgc.mul_left (Commute.refl c))
          rw [ht]
          simpa [Commute, SemiconjBy,b] using hj
        rw [← ht]
        exact hbest _ hI
      · have hem : (univ.filter fun j => a j = g*c) = ∅ :=
          eq_empty_of_forall_notMem fun j hj => hex ⟨j,(mem_filter.mp hj).2⟩
        simp [hem]
    obtain ⟨_,l,hl,_,he,hp⟩ := normalized b rfl
      ⟨i,by simp [b,c]⟩ hmodal
    have undo (L : List (Fin (s G + Fintype.card G - 1))) :
        (L.map b).prod = (L.map a).prod * (c⁻¹)^L.length := by
      induction L with
      | nil => simp
      | cons j L ih =>
        have hcomm : Commute c⁻¹ (L.map a).prod := by
          apply Commute.list_prod_right
          intro x hx
          obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
          exact (hc t).inv_left
        simp only [List.map_cons,List.prod_cons,List.length_cons,ih,b,pow_succ']
        simp only [mul_assoc, ← hcomm.left_comm]
    rw [undo,he,pow_card_eq_one,mul_one] at hp
    refine (congrArg (HasProdOneSubseq a) he).mp ?_
    refine ⟨l.get,fun _ _ e => hl.get_inj_iff.mp e,?_⟩
    change (List.ofFn (a ∘ l.get)).prod = 1
    rw [← List.map_ofFn,List.ofFn_get,hp]
  · apply h1 G hn a
    intro i
    by_contra! h
    exact hi ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

end OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1_H4_R2
