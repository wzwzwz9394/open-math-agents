import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1
-- Credit: @qtyan0721, AI-assisted.
-- Split the advance-reserve problem into routing and a two-cover repair.
-- Neither of these two combinatorial inputs is proved here.

namespace OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1
open OMA.S_perfect_partition_derangements_reduced_latin_squares_every_n
open OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1
open Finset

/-- Choose one list before seeing the holes. Every request is balanced and
fits into two blocks in size. In the double case it splits into halves
that each become arc-disjoint after deleting one row. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ 64 ≤ n → ∀ R : Finset (Equiv.Perm (Fin n)), R ⊆ D n →
    R.card ≤ n ^ (n / 4) →
    ∃ (T : Finset (Equiv.Perm (Fin n))) (P : Finset (Finset (Equiv.Perm (Fin n)))),
      T ⊆ D n ∧ Disjoint T R ∧ T.card ≤ 200000 * n^4 * R.card ∧
      P.card ≤ 100000 * n^3 * R.card ∧
      (∀ Z ∈ P, Z ⊆ R ∪ T ∧
        (∀ i j k l : Fin n, i ≠ j → k ≠ l →
          (Z.filter (fun f => f i = j)).card = (Z.filter (fun f => f k = l)).card) ∧
        Z.card ≤ (n-1)*2 ∧ (Z.card = (n-1)*2 →
          (∃ U ⊆ Z, U.card = n - 1 ∧ ∃ a ∈ U, ∃ b ∈ Z \ U,
            ∀ i j : Fin n, i ≠ j →
              ((U.erase a).filter (fun f => f i = j)).card ≤ 1 ∧
              (((Z \ U).erase b).filter (fun f => f i = j)).card ≤ 1))) ∧
      ∀ X ⊆ R, (∀ i j k l : Fin n, i ≠ j → k ≠ l →
        (X.filter (fun f => f i = j)).card = (X.filter (fun f => f k = l)).card) →
        ∃ G ⊆ P, (∀ Z ∈ G, Z ⊆ T ∪ X) ∧ ∀ x ∈ T ∪ X, ∃! Z, Z ∈ G ∧ x ∈ Z

/-- Repair one double cover containing no block, with two almost
arc-disjoint halves. Its repair may depend on the whole input and
forbidden list. It need not work for any other input. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ^ 64 ≤ n → ∀ Z : Finset (Equiv.Perm (Fin n)), Z ⊆ D n →
    Z.card = (n-1)*2 →
    (∀ i j : Fin n, i ≠ j → (Z.filter (fun f => f i = j)).card = 2) →
    (∀ P ⊆ Z, ¬ IsPerfectSet n P) →
    (∃ U ⊆ Z, U.card = n - 1 ∧ ∃ a ∈ U, ∃ b ∈ Z \ U,
      ∀ i j : Fin n, i ≠ j →
        ((U.erase a).filter (fun f => f i = j)).card ≤ 1 ∧
        (((Z \ U).erase b).filter (fun f => f i = j)).card ≤ 1) →
    ∀ G : Finset (Equiv.Perm (Fin n)), G ⊆ D n → G.card ≤ n^12 * n^(n/4) →
      ∃ A : Finset (Equiv.Perm (Fin n)), A ⊆ D n ∧ Disjoint A (G ∪ Z) ∧
        A.card ≤ 220 * n^4 ∧ (∃ q : Finpartition A, ∀ p ∈ q.parts, IsPerfectSet n p) ∧
        ∃ q : Finpartition (A ∪ Z), ∀ p ∈ q.parts, IsPerfectSet n p

variable {n : ℕ}

theorem balanced_tiled {S : Finset (Equiv.Perm (Fin n))} (h : (∃ q : Finpartition S, ∀ p ∈ q.parts, IsPerfectSet n p)) : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      (S.filter (fun f => f i = j)).card = (S.filter (fun f => f k = l)).card) := by
  obtain ⟨q, hq⟩ := h
  intro i j k l hij hkl
  rw [tiled_count q hq i j hij, tiled_count q hq k l hkl]

theorem cancel_balance {S T : Finset (Equiv.Perm (Fin n))} (dis : Disjoint S T)
    (h : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      ((S ∪ T).filter (fun f => f i = j)).card = ((S ∪ T).filter (fun f => f k = l)).card)) (ht : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      (T.filter (fun f => f i = j)).card = (T.filter (fun f => f k = l)).card)) : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      (S.filter (fun f => f i = j)).card = (S.filter (fun f => f k = l)).card) := by
  intro i j k l hij hkl
  have eq := h i j k l hij hkl
  have add : ∀ (p : Equiv.Perm (Fin n) → Prop) [DecidablePred p],
      ((S ∪ T).filter p).card = (S.filter p).card + (T.filter p).card := by
    intro p dp
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset p S) (Finset.filter_subset p T) dis)]
  rw [add _, add _, ht i j k l hij hkl] at eq
  exact Nat.add_right_cancel eq

theorem join {S T : Finset (Equiv.Perm (Fin n))} (d : Disjoint S T)
    (h : (∃ q : Finpartition S, ∀ p ∈ q.parts, IsPerfectSet n p)) (k : (∃ q : Finpartition T, ∀ p ∈ q.parts, IsPerfectSet n p)) : (∃ q : Finpartition (S ∪ T), ∀ p ∈ q.parts, IsPerfectSet n p) := by
  classical
  apply lift_tiles _ _ {S,T}
  · intro V hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨Finset.subset_union_left, h⟩
    · exact ⟨Finset.subset_union_right, k⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hx with hs | ht
    · refine ⟨S, ⟨Or.inl rfl,hs⟩, ?_⟩
      rintro V ⟨hv,he⟩
      rcases hv with e | rfl
      · exact e
      · exact False.elim (Finset.disjoint_left.mp d hs he)
    · refine ⟨T, ⟨Or.inr rfl,ht⟩, ?_⟩
      rintro V ⟨hv,he⟩
      rcases hv with rfl | e
      · exact False.elim (Finset.disjoint_left.mp d he ht)
      · exact e

theorem empty_tiles : (∃ q : Finpartition (∅ : Finset (Equiv.Perm (Fin n))), ∀ p ∈ q.parts, IsPerfectSet n p) := by
  exact lift_tiles _ _ ∅ (by simp) (by simp)

theorem route_split {P : Finset (Finset (Equiv.Perm (Fin n)))} {Z U : Finset (Equiv.Perm (Fin n))}
    (h : (∃ G ⊆ (insert Z P), (∀ V ∈ G, V ⊆ U) ∧ ∀ x ∈ U, ∃! Z, Z ∈ G ∧ x ∈ Z)) :
    (∃ G ⊆ P, (∀ V ∈ G, V ⊆ U) ∧ ∀ x ∈ U, ∃! Z, Z ∈ G ∧ x ∈ Z) ∨ (Z ⊆ U ∧ (∃ G ⊆ P, (∀ V ∈ G, V ⊆ (U \ Z)) ∧ ∀ x ∈ (U \ Z), ∃! Z, Z ∈ G ∧ x ∈ Z)) := by
  obtain ⟨G, hg, hs, hu⟩ := h
  by_cases hz : Z ∈ G
  · right
    refine ⟨hs Z hz, G.erase Z, ?_, ?_, ?_⟩
    · intro V hv
      exact (mem_insert.mp (hg (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    · intro V hv x hx
      obtain ⟨hne, hvg⟩ := mem_erase.mp hv
      have xu := hs V hvg hx
      exact mem_sdiff.mpr ⟨xu, fun h' => hne ((hu x xu).unique ⟨hvg,hx⟩ ⟨hz,h'⟩)⟩
    · intro x hx
      obtain ⟨xu, xz⟩ := mem_sdiff.mp hx
      obtain ⟨V, ⟨hv, hvx⟩, uniq⟩ := hu x xu
      have hne : V ≠ Z := by rintro rfl; exact xz hvx
      refine ⟨V, ⟨mem_erase.mpr ⟨hne, hv⟩, hvx⟩, ?_⟩
      rintro Y ⟨hy, hyx⟩
      exact uniq Y ⟨(mem_erase.mp hy).2, hyx⟩
  · left
    refine ⟨G, ?_, hs, hu⟩
    intro V hv
    rcases mem_insert.mp (hg hv) with rfl | h'
    · exact (hz hv).elim
    · exact h'

/-- Allocate one fixed disjoint reserve for *every* possible routing.
The available budget accounts for all earlier allocations. -/
theorem allocate (F : Finset (Equiv.Perm (Fin n))) (P : Finset (Finset (Equiv.Perm (Fin n)))) (cost : ℕ)
    (fresh : ∀ Z ∈ P, ∀ G : Finset (Equiv.Perm (Fin n)), G.card ≤ F.card + cost * P.card →
      ∃ A : Finset (Equiv.Perm (Fin n)), A ⊆ D n ∧ Disjoint A G ∧ A.card ≤ cost ∧ (∃ q : Finpartition A, ∀ p ∈ q.parts, IsPerfectSet n p) ∧ (∃ q : Finpartition (A ∪ Z), ∀ p ∈ q.parts, IsPerfectSet n p)) :
    ∃ B : Finset (Equiv.Perm (Fin n)), B ⊆ D n ∧ Disjoint B F ∧ B.card ≤ cost * P.card ∧
      ∀ U : Finset (Equiv.Perm (Fin n)), U ⊆ F → (∃ G ⊆ P, (∀ V ∈ G, V ⊆ U) ∧ ∀ x ∈ U, ∃! Z, Z ∈ G ∧ x ∈ Z) → (∃ q : Finpartition (B ∪ U), ∀ p ∈ q.parts, IsPerfectSet n p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, by simp, by simp, ?_⟩
    rintro U _ ⟨G,hg,_,hu⟩
    have e : U = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨Z, ⟨hz,_⟩, _⟩ := hu x hx
      exact notMem_empty _ (hg hz))
    rw [e, union_empty]
    exact empty_tiles
  | @insert Z P h ih =>
    rw [card_insert_of_notMem h, Nat.mul_succ] at fresh ⊢
    obtain ⟨B, bd, bf, bc, bt⟩ := ih (by
      intro V hv G hg
      exact fresh V (mem_insert_of_mem hv) G (by omega))
    obtain ⟨A, ad, ag, ac, atile, az⟩ := fresh Z (mem_insert_self _ _) (F ∪ B)
      ((card_union_le F B).trans (by omega))
    obtain ⟨af,ab⟩ := disjoint_union_right.mp ag
    refine ⟨B ∪ A, union_subset bd ad, disjoint_union_left.mpr ⟨bf,af⟩,
      (card_union_le B A).trans (by omega), ?_⟩
    intro U uf ru
    have au := disjoint_of_subset_right uf af
    rcases route_split ru with hu | ⟨zu,ht⟩
    · rw [union_right_comm]
      exact join (disjoint_union_right.mpr ⟨ab, au⟩).symm (bt U uf hu) atile
    · have eq : B ∪ A ∪ U = (B ∪ (U \ Z)) ∪ (A ∪ Z) := by
        rw [union_assoc B _ (A ∪ Z), ← union_assoc (U \ Z) A Z,
          union_right_comm (U \ Z) A Z, union_comm (U \ Z) Z, union_sdiff_of_subset zu,
          union_comm U A, union_assoc]
      rw [eq]
      apply join _ (bt _ (Subset.trans sdiff_subset uf) ht) az
      exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ab.symm,
        disjoint_of_subset_right (Subset.trans zu uf) bf⟩, disjoint_union_right.mpr
          ⟨(disjoint_of_subset_right sdiff_subset au).symm, disjoint_sdiff.symm⟩⟩

variable {X : Finset (Equiv.Perm (Fin n))}

theorem cardinal_balance (xd : X ⊆ D n) (xb : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      (X.filter (fun f => f i = j)).card = (X.filter (fun f => f k = l)).card)) (i j : Fin n) (ne : i ≠ j) :
    X.card = (n-1) * (X.filter (fun f => f i = j)).card := by
  let U := (univ : Finset (Fin n)).erase i
  have c : U.card = n-1 := by simp [U]
  have all : X.filter (fun f => f i ∈ U) = X := by
    apply filter_true_of_mem
    intro f hf
    have h := xd hf
    rw [D, Set.mem_toFinset] at h
    exact mem_erase.mpr ⟨h i, mem_univ _⟩
  calc
    X.card = ∑ y ∈ U, (X.filter (fun f => f i = y)).card := by
      rw [sum_card_fiberwise_eq_card_filter X U (fun f => f i), all]
    _ = ∑ _y ∈ U, (X.filter (fun f => f i = j)).card :=
      sum_congr rfl fun y hy => xb i y i j (mem_erase.mp hy).1.symm ne
    _ = _ := by rw [sum_const, c, smul_eq_mul]

theorem tiled_one (hp : IsPerfectSet n X) (h : X.Nonempty) : (∃ q : Finpartition X, ∀ p ∈ q.parts, IsPerfectSet n p) := by
  refine ⟨Finpartition.ofExistsUnique {X} ?_ ?_ ?_, ?_⟩
  · simp
  · intro x hx
    exact ⟨X, ⟨mem_singleton_self _, hx⟩, fun _ hy => mem_singleton.mp hy.1⟩
  · simpa using h.ne_empty.symm
  · intro p h'
    change p ∈ ({X} : Finset (Finset (Equiv.Perm (Fin n)))) at h'
    exact (mem_singleton.mp h').symm ▸ hp

theorem balanced_small (xd : X ⊆ D n) (xb : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      (X.filter (fun f => f i = j)).card = (X.filter (fun f => f k = l)).card))
    (i j : Fin n) (ne : i ≠ j)
    (low : X.card < (n-1)*2 ∨ (X.filter (fun f => f i = j)).card ≤ 1) : (∃ q : Finpartition X, ∀ p ∈ q.parts, IsPerfectSet n p) := by
  by_cases h : X = ∅
  · rw [h]
    exact empty_tiles
  have hpos : 0 < X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have e := cardinal_balance xd xb i j ne
  have count : (X.filter (fun f => f i = j)).card = 1 := by
    have s : (X.filter (fun f => f i = j)).card < 2 := by
      rcases low with l|l
      · rw [e] at l
        exact Nat.lt_of_mul_lt_mul_left l
      · omega
    have nz := (Nat.pos_of_mul_pos_left (e ▸ hpos : 0 < (n-1) * (X.filter (fun f => f i = j)).card))
    omega
  rw [count,mul_one] at e
  refine tiled_one ⟨xd,e,?_⟩ (nonempty_iff_ne_empty.mpr h)
  intro k l kl
  rw [xb i j k l ne kl] at count
  obtain ⟨f, hf⟩ := card_eq_one.mp count
  refine ⟨f, mem_filter.mp (by rw [hf]; exact mem_singleton_self _), ?_⟩
  intro g hg
  have m : g ∈ X.filter (fun f => f k = l) := mem_filter.mpr hg
  rw [hf] at m
  exact mem_singleton.mp m

/-- A double cover containing a block is the disjoint union of two blocks.
Below double size a balanced request is empty or already one block. -/
theorem small_or_double (hn : 2 ≤ n) (xd : X ⊆ D n) (xb : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      (X.filter (fun f => f i = j)).card = (X.filter (fun f => f k = l)).card))
    (xc : X.card ≤ (n-1)*2) :
    (∃ q : Finpartition X, ∀ p ∈ q.parts, IsPerfectSet n p) ∨ (X.card = (n-1)*2 ∧
      (∀ i j : Fin n, i ≠ j → (X.filter (fun f => f i = j)).card = 2) ∧
      (∀ P ⊆ X, ¬ IsPerfectSet n P)) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  rcases lt_or_eq_of_le xc with lt|eq
  · exact Or.inl (balanced_small xd xb i j ne (Or.inl lt))
  by_cases h : ∃ P ⊆ X, IsPerfectSet n P
  · left
    obtain ⟨P,px,hp⟩ := h
    have pc := hp.2.1
    have pt := tiled_one hp (card_pos.mp (by omega))
    have rb : (∀ i j k l : Fin n, i ≠ j → k ≠ l →
      ((X \ P).filter (fun f => f i = j)).card = ((X \ P).filter (fun f => f k = l)).card) := by
      apply cancel_balance (T := P) disjoint_sdiff.symm _ (balanced_tiled pt)
      rw [union_comm, union_sdiff_of_subset px]
      exact xb
    have rc := card_sdiff_add_card_eq_card px
    have rt := balanced_small (Subset.trans sdiff_subset xd) rb i j ne (Or.inl (by omega))
    have both := join disjoint_sdiff pt rt
    rwa [union_sdiff_of_subset px] at both
  · refine Or.inr ⟨eq, ?_, fun P hp pk => h ⟨P,hp,pk⟩⟩
    intro k l kl
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n-1)
      ((cardinal_balance xd xb k l kl).symm.trans eq)

theorem budget {n m t p : ℕ} (hn : 2 ^ 64 ≤ n)
    (ht : t ≤ 200000 * n^4 * m) (hp : p ≤ 100000 * n^3 * m) :
    m + t + 220 * n^4 * p ≤ n^12 * m := by
  have npos : 0 < n := by omega
  have a : m ≤ n^7 * m := Nat.le_mul_of_pos_left m (Nat.pow_pos npos)
  have b : t ≤ 200000 * n^7 * m := ht.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right npos (by decide))))
  have c : 220 * n^4 * p ≤ 22000000 * n^7 * m := by
    apply (Nat.mul_le_mul_left (220 * n^4) hp).trans
    exact le_of_eq (by ring)
  have d : 22200001 ≤ n^5 := (show 22200001 ≤ n by omega).trans
    (by simpa using (Nat.pow_le_pow_right npos (show 1 ≤ 5 by decide)))
  calc
    _ ≤ n^7 * m + 200000 * n^7 * m + 22000000 * n^7 * m :=
      Nat.add_le_add (Nat.add_le_add a b) c
    _ = 22200001 * n^7 * m := by ring
    _ ≤ n^5 * n^7 * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ d)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1.H1 := by
  intro net repair n hn R rd rm
  obtain ⟨T,P,td,tr,tc,pc,valid,route⟩ := net n hn R rd rm
  have bound := budget hn tc pc
  have fd : R ∪ T ⊆ D n := union_subset rd td
  obtain ⟨B,bd,bf,bc,bt⟩ := allocate (R ∪ T) P (220 * n^4) (by
    intro Z hz G hg
    obtain ⟨zf,zb,zc,near⟩ := valid Z hz
    have zd := Subset.trans zf fd
    rcases small_or_double (by omega) zd zb zc with t|⟨eq,counts,none⟩
    · exact ⟨∅,by simp,by simp,by simp,empty_tiles,by rw [empty_union]; exact t⟩
    have gsmall : (G ∩ D n).card ≤ n^12 * n^(n/4) := by
      apply le_trans _ (Nat.mul_le_mul_left (n^12) rm)
      have c := card_union_le R T
      have e : (G ∩ D n).card ≤ G.card := card_le_card inter_subset_left
      omega
    obtain ⟨A,ad,af,ac,atile,az⟩ :=
      repair n hn Z zd eq counts none (near eq) (G ∩ D n) inter_subset_right gsmall
    refine ⟨A, ad, ?_, ac, atile, az⟩
    exact disjoint_left.mpr fun x hx xg =>
      disjoint_left.mp (disjoint_union_right.mp af).1 hx (mem_inter.mpr ⟨xg, ad hx⟩))
  refine ⟨B ∪ T, union_subset bd td, disjoint_union_left.mpr
    ⟨(disjoint_union_right.mp bf).1, tr⟩, (card_union_le B T).trans (by omega), ?_⟩
  intro X xr xb
  rw [union_assoc]
  exact bt _ (union_subset subset_union_right (Subset.trans xr subset_union_left)) (route X xr xb)

end OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1
