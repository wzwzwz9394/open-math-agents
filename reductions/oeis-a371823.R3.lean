import OMAStatements.S_oeis_a371823
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Union

-- Reduction oeis-a371823.R3. Two finite sufficient conditions.
-- Credit: @qtyan0721 with OpenAI Codex.
-- Pattern model, breadth argument and elementary comparisons from R1
-- by @bdharris26 and R2 by @qtyan0721. See Bevan, Homberger and Tenner
-- arXiv:1608.06931. Thanks to @blakestone-x for the connection.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/205871 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373851 (via LTS Wiki)
-- The other arguments adapt our local lemmas on the LTS Wiki.
-- Source: https://lefttoask.com/contribute/cfbf6d38840526c465e7 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/2cd2ff6f2addd5b3e104 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/3a97037a98c012a822e4 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/7830ef59c54d4623f4be (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/509107c3263216c3c14c (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/4146cbcfb89c15e9ab8d (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/0e57175ff526db57bbd7 (via LTS Wiki)

namespace OMA.R_oeis_a371823_R3
open OMA.S_oeis_a371823 Finset

/-- Test linear spacing only on the finite prefix. An earlier high
score may be used to skip all later prefix tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n < 250000 →
    (∀ (x y : ℕ) (a b c : List ℕ), row n = a ++ x :: (b ++ y :: c) →
        3 ≤ b.length + Nat.dist x y) ∨
    (∃ t N : ℕ, 19 ≤ t ∧ 16*t^3 ≤ N ∧ N ≤ n ∧
      7/8 + 32*(3*(t:ℝ)^2+9*t+13)/2^t < (patternDensity (row N):ℝ)/2^N)

/-- One high-scoring legal candidate in a finite interval. No identification
of the maximizer or tie rule at this row is needed. -/
def H2 : Prop :=
  ∃ t N : ℕ, 19 ≤ t ∧ 16*t^3 ≤ N ∧ N ≤ 250000 ∧
    ∃ p ∈ candidates N (row (N-1)),
      7/8 + 32*(3*(t:ℝ)^2+9*t+13)/2^t < (patternDensity p:ℝ)/2^N

theorem pattern_model : ∃ F : List ℕ → List ℕ,
    (∀ {x y}, SamePattern x y → F x = F y) ∧
    (∀ {x y}, F x = F y → SamePattern x y) ∧
    (∀ σ : List ℕ, σ.Nodup → ∀ k, numPatterns k σ = ((σ.sublistsLen k).toFinset.image F).card) ∧
    (∀ σ : List ℕ, σ.Nodup → patternDensity σ = (σ.sublists.toFinset.image F).card) := by
  classical
  let rankAt (xs : List ℕ) (i : Fin xs.length) : ℕ :=
    (univ.filter fun j : Fin xs.length => xs.get j < xs.get i).card + 1

  let standard (xs : List ℕ) : List ℕ := List.ofFn (rankAt xs)

  have rank_lt {xs : List ℕ} {i j : Fin xs.length} (h : xs.get i < xs.get j) :
      rankAt xs i < rankAt xs j := by
    apply Nat.add_lt_add_right
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans h⟩
    intro he
    have hi : i ∈ univ.filter (fun t : Fin xs.length => xs.get t < xs.get j) :=
      mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← he] at hi
    simp at hi

  have rank_lt_iff {xs : List ℕ} {i j : Fin xs.length} :
      rankAt xs i < rankAt xs j ↔ xs.get i < xs.get j := by
    refine ⟨fun h => ?_,rank_lt⟩
    rcases lt_trichotomy (xs.get i) (xs.get j) with hi | he | hi
    · exact hi
    · exact (h.ne (by unfold rankAt; rw [he])).elim
    · exact (asymm h (rank_lt hi)).elim

  have rank_le {xs : List ℕ} (i : Fin xs.length) : rankAt xs i ≤ xs.length := by
    have h : (univ.filter (fun j : Fin xs.length => xs.get j < xs.get i)) ⊂ univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
      intro he
      have hi : i ∈ (univ : Finset (Fin xs.length)) := mem_univ _
      rw [← he] at hi
      simp at hi
    simpa [rankAt,Nat.add_one_le_iff] using card_lt_card h

  have standard_perm {xs : List ℕ} (hn : xs.Nodup) :
      IsPermOf xs.length (standard xs) := by
    refine ⟨by simp [standard], ?_, ?_⟩
    · change (List.ofFn (rankAt xs)).Nodup
      rw [List.nodup_ofFn]
      intro i j he
      exact hn.injective_get (le_antisymm
        (le_of_not_gt (fun h => (rank_lt h).ne he.symm))
        (le_of_not_gt (fun h => (rank_lt h).ne he)))
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨by simp [rankAt],rank_le i⟩

  have same_standard (xs : List ℕ) : SamePattern xs (standard xs) := by
    refine ⟨by simp [standard], ?_⟩
    intro i j hi hj
    simpa [standard] using (rank_lt_iff (xs := xs) (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)).symm

  have rank_perm {k : ℕ} {π : List ℕ} (hp : IsPermOf k π) (i : Fin π.length) :
      rankAt π i = π.get i := by
    obtain ⟨hlen, hnodup, hrange⟩ := hp
    have range_eq : π.toFinset = Icc 1 k := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_Icc.mpr (hrange _ (List.mem_toFinset.mp hx))
      · simp [List.toFinset_card_of_nodup hnodup,hlen]
    let L := univ.filter (fun t : Fin π.length => π.get t < π.get i)
    have hi := hrange _ (List.get_mem π i)
    have himage : L.image π.get = Ico 1 (π.get i) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact mem_Ico.mpr ⟨(hrange _ (List.get_mem π j)).1,(mem_filter.mp hj).2⟩
      · intro hx
        obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
        have hr : x ∈ π.toFinset := range_eq ▸ mem_Icc.mpr ⟨hx1,hx2.le.trans hi.2⟩
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hr)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx2⟩,rfl⟩
    have hh := congrArg Finset.card himage
    rw [card_image_of_injective _ hnodup.injective_get,Nat.card_Ico] at hh
    change L.card + 1 = _
    omega

  have rank_map {xs ys : List ℕ} (h : SamePattern xs ys) (i : Fin xs.length) :
      rankAt xs i = rankAt ys (i.cast h.choose) := by
    obtain ⟨hl,ho⟩ := h
    let e := finCongr hl
    let A := univ.filter (fun j : Fin xs.length => xs.get j < xs.get i)
    let B := univ.filter (fun j : Fin ys.length => ys.get j < ys.get (e i))
    have heq : A.image e = B := by
      ext j
      constructor
      · intro hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_univ _,(ho a i a.isLt i.isLt).mp (mem_filter.mp ha).2⟩
      · intro hj
        let a := e.symm j
        have h' : e a = j := e.apply_symm_apply _
        have hb : ys.get (e a) < ys.get (e i) := h' ▸ (mem_filter.mp hj).2
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(ho a i a.isLt i.isLt).mpr hb⟩,h'⟩
    have hh := congrArg Finset.card heq
    rw [card_image_of_injective _ e.injective] at hh
    exact congrArg (· + 1) hh

  have standard_eq_of_same {xs ys : List ℕ} (h : SamePattern xs ys) :
      standard xs = standard ys := by
    apply List.ext_getElem (by simpa [standard] using h.choose)
    intro i hi hj
    have hxi : i < xs.length := by simpa [standard] using hi
    simpa [standard] using rank_map h ⟨i,hxi⟩

  have standard_fixed {k : ℕ} {π : List ℕ} (hp : IsPermOf k π) : standard π = π := by
    apply List.ext_getElem (by simp [standard])
    intro i hi hj
    simpa [standard] using rank_perm hp ⟨i,hj⟩

  have same_of_standard_eq {xs ys : List ℕ} (he : standard xs = standard ys) :
      SamePattern xs ys := by
    have hl : xs.length = ys.length := by simpa [standard] using congrArg List.length he
    refine ⟨hl, fun i j hi hj => ?_⟩
    have atIndex (a : Fin xs.length) : rankAt xs a = rankAt ys (a.cast hl) := by
      have ax : a.val < (standard xs).length := by simp [standard]
      have ay : a.val < (standard ys).length := by simp [standard,← hl]
      have helem : (standard xs)[a.val] = (standard ys)[a.val] := by simp only [he]
      have hc : a.cast hl = ⟨a.val,hl ▸ a.isLt⟩ := Fin.ext (by simp)
      rw [hc]
      simpa [standard] using helem
    let a : Fin xs.length := ⟨i,hi⟩
    let b : Fin xs.length := ⟨j,hj⟩
    change xs.get a < xs.get b ↔ ys.get (a.cast hl) < ys.get (b.cast hl)
    rw [← rank_lt_iff,← rank_lt_iff,atIndex a,atIndex b]

  have pattern_count {σ : List ℕ} (hσ : σ.Nodup) (k : ℕ) :
      numPatterns k σ = ((σ.sublistsLen k).toFinset.image standard).card := by
    classical
    let parts := (σ.sublistsLen k).toFinset
    have heq : {π : List ℕ | IsPermOf k π ∧ ∃ xs, xs.Sublist σ ∧ SamePattern xs π} =
        (↑(parts.image standard) : Set (List ℕ)) := by
      ext π
      constructor
      · rintro ⟨hp,xs,hsub,hpat⟩
        apply mem_image.mpr
        have hx : xs.length = k := hpat.choose.trans hp.1
        exact ⟨xs, List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨hsub,hx⟩),
          (standard_eq_of_same hpat).trans (standard_fixed hp)⟩
      · intro h
        obtain ⟨xs,hxs,rfl⟩ := mem_image.mp h
        obtain ⟨hsub,hlen⟩ := List.mem_sublistsLen.mp (List.mem_toFinset.mp hxs)
        exact ⟨hlen ▸ standard_perm (hσ.sublist hsub), xs, hsub, same_standard xs⟩
    unfold numPatterns
    rw [heq,Set.ncard_coe_finset]

  refine ⟨standard, fun {_ _} h => standard_eq_of_same h,
    fun {_ _} h => same_of_standard_eq h, fun _ ht => pattern_count ht, ?_⟩
  intro τ ht
  have h : Set.MapsTo (@List.length ℕ) (↑(τ.sublists.toFinset.image standard) : Set (List ℕ))
      (↑(range (τ.length+1)) : Set ℕ) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have hle := (List.mem_sublists.mp (List.mem_toFinset.mp hb)).length_le
    simpa [standard] using hle
  rw [card_eq_sum_card_fiberwise h,patternDensity]
  apply sum_congr rfl
  intro k _
  rw [pattern_count ht]
  congr 1
  ext a
  simp only [mem_image, List.mem_toFinset, List.mem_sublistsLen, mem_filter, List.mem_sublists]
  constructor
  · rintro ⟨b,⟨hb,hk⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩, by simp [standard,hk]⟩
  · rintro ⟨⟨b,hb,rfl⟩,hl⟩
    exact ⟨b,⟨hb,by simpa [standard] using hl⟩,rfl⟩

private theorem candidate_perm {n : ℕ} {prev σ : List ℕ} (h : σ ∈ candidates n prev) :
    σ.Perm (n :: prev) := by
  simp only [candidates,List.mem_flatMap,List.mem_map] at h
  obtain ⟨i, _, r, _, rfl⟩ := h
  let s := insertAt i n prev
  have hrot : (s.drop r ++ s.take r).Perm s := by
    simpa only [List.take_append_drop] using
      (List.perm_append_comm : (s.drop r ++ s.take r).Perm (s.take r ++ s.drop r))
  apply hrot.trans
  change (prev.take i ++ n :: prev.drop i).Perm (n :: prev)
  simpa using (List.perm_middle (a := n) (l₁ := prev.take i) (l₂ := prev.drop i))

theorem next_opt (n : ℕ) (prev : List ℕ) :
    nextRow n prev ∈ candidates n prev ∧
    ∀ τ ∈ candidates n prev, patternDensity τ < patternDensity (nextRow n prev) ∨
      (patternDensity τ = patternDensity (nextRow n prev) ∧ ¬ List.Lex (· < ·) τ (nextRow n prev)) := by
  classical
  let C := (candidates n prev).toFinset
  have hc : C.Nonempty := by
    refine ⟨n :: prev, List.mem_toFinset.mpr ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨0, by simp, List.mem_map.mpr ⟨0, ?_, ?_⟩⟩
    · simp [insertAt]
    · simp [insertAt]
  obtain ⟨u, hu, hmax⟩ := exists_max_image C patternDensity hc
  let B := C.filter fun s => patternDensity s = patternDensity u
  have hb : B.Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
  let best := B.min' hb
  have best_mem : best ∈ B := min'_mem _ _
  obtain ⟨hC, hval⟩ := mem_filter.mp best_mem
  have optimal : ∀ t ∈ candidates n prev,
      patternDensity t < patternDensity best ∨
      patternDensity t = patternDensity best ∧ ¬ List.Lex (· < ·) t best := by
    intro t ht
    have htC : t ∈ C := List.mem_toFinset.mpr ht
    have le := (hmax t htC).trans_eq hval.symm
    rcases lt_or_eq_of_le le with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have htB : t ∈ B := mem_filter.mpr ⟨htC,h.trans hval⟩
      have hmin : best ≤ t := min'_le _ t htB
      exact fun lex => (not_lt_of_ge hmin) ((List.lt_iff_lex_lt _ _).mpr lex)
  exact (Classical.epsilon_spec (p := fun σ : List ℕ =>
    σ ∈ candidates n prev ∧ ∀ τ ∈ candidates n prev,
      patternDensity τ < patternDensity σ ∨
      patternDensity τ = patternDensity σ ∧ ¬ List.Lex (· < ·) τ σ)
    ⟨best,List.mem_toFinset.mp hC,optimal⟩)

private theorem next_perm (n : ℕ) {prev : List ℕ} (hp : IsPermOf n prev) :
    IsPermOf (n+1) (nextRow (n+1) prev) := by
  have hh := candidate_perm (next_opt (n+1) prev |>.1)
  obtain ⟨hlen, hnodup, hrange⟩ := hp
  have fresh : n+1 ∉ prev := fun h => (by have := (hrange _ h).2; omega)
  refine ⟨by simpa [hlen] using hh.length_eq, hh.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,hnodup⟩), ?_⟩
  intro x hx
  rcases List.mem_cons.mp (hh.mem_iff.mp hx) with rfl | hx
  · omega
  · have := hrange x hx; omega

theorem row_perm : ∀ n : ℕ, IsPermOf n (row n)
  | 0 => by simp [row,IsPermOf]
  | 1 => by simp [row,IsPermOf]
  | n+2 => next_perm (n+1) (row_perm (n+1))

private theorem maximal_iff {σ : List ℕ} (hσ : σ.Nodup) (k : ℕ) :
    numPatterns k σ = σ.length.choose k ↔
      ∀ xs ∈ σ.sublistsLen k, ∀ ys ∈ σ.sublistsLen k, SamePattern xs ys → xs = ys := by
  classical
  obtain ⟨standard, hs, hr, hcount, _⟩ := pattern_model
  have pattern_count := hcount σ
  let S := (σ.sublistsLen k).toFinset
  have hcard : S.card = σ.length.choose k := by
    rw [List.toFinset_card_of_nodup (List.nodup_sublistsLen k hσ),List.length_sublistsLen]
  rw [pattern_count hσ,← hcard,card_image_iff]
  constructor
  · intro hin xs hx ys hy hxy
    exact hin (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) (hs hxy)
  · intro hyp xs hx ys hy hxy
    exact hyp xs (List.mem_toFinset.mp hx) ys (List.mem_toFinset.mp hy) (hr hxy)

-- Sort two order-isomorphic lists by their common ranks. The permutation r
-- sends lookup indices to rank indices in both increasing embeddings.
private theorem sorted_coordinates {k : ℕ} (u v : Fin k → Fin (k+2))
    (hu : Function.Injective u) (same : ∀ i j, u i < u j ↔ v i < v j) :
    ∃ (s t : Fin k ↪o Fin (k+2)) (r : Equiv.Perm (Fin k)),
      (∀ i, s (r i) = u i) ∧ (∀ i, t (r i) = v i) := by
  classical
  let A := univ.image u
  have ha : A.card = k := by simp [A,card_image_of_injective _ hu]
  let e := A.orderIsoOfFin ha
  let q (i : Fin k) : A := ⟨u i, mem_image_of_mem _ (mem_univ _)⟩
  have hq : Function.Bijective q := by
    constructor
    · exact fun i j h => hu (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩
  let r := (Equiv.ofBijective q hq).trans e.symm.toEquiv
  let s := A.orderEmbOfFin ha
  have hs (i : Fin k) : s (r i) = u i := by
    change (e (e.symm (q i))).val = (q i).val
    rw [e.apply_symm_apply]
  have hsv (i : Fin k) : u (r.symm i) = s i := by
    rw [← hs,r.apply_symm_apply]
  let t := OrderEmbedding.ofStrictMono (fun i => v (r.symm i)) (by
    intro i j hij
    apply (same _ _).mp
    rw [hsv,hsv]
    exact s.strictMono hij)
  refine ⟨s,t,r,hs,?_⟩
  intro i
  change v (r.symm (r i)) = v i
  rw [r.symm_apply_apply]

private theorem aligned_embeddings {k : ℕ} (p : Fin (k+2) → Fin (k+2))
    (hp : Function.Injective p) (hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist (p i).val (p j).val) (f g : Fin k ↪o Fin (k+2))
    (same : ∀ i j, p (f i)<p (f j) ↔ p (g i)<p (g j)) : f = g := by
  classical
  -- A survivor of rank i lies between the old positions i and i+2. Its offset
  -- from i is nondecreasing along the list of survivors.
  let extend {k : ℕ} (f : Fin k ↪o Fin (k+2)) (t : ℕ) : ℕ :=
    if ht : t < k then f ⟨t,ht⟩ else k + 2 + (t-k)

  have extend_strict {k : ℕ} (f : Fin k ↪o Fin (k+2)) : StrictMono (extend f) := by
    apply strictMono_nat_of_lt_succ
    intro t
    by_cases hs : t+1 < k
    · have ht : t < k := by omega
      simp [extend,hs,ht]
    · by_cases ht : t < k
      · have hf := (f ⟨t,ht⟩).isLt
        simp only [extend,dif_pos ht,dif_neg hs]
        omega
      · simp only [extend,dif_neg ht,dif_neg hs]
        omega

  let offset {k : ℕ} (f : Fin k ↪o Fin (k+2)) (i : Fin k) :=
    (f i).val - i.val

  have offset_facts {k : ℕ} (f : Fin k ↪o Fin (k+2)) :
      (∀ i : Fin k, (f i).val = i.val + offset f i ∧ offset f i ≤ 2) ∧ Monotone (offset f) := by
    have hsm := extend_strict f
    have eval (i : Fin k) : extend f i.val = (f i).val := by
      unfold extend
      rw [dif_pos i.isLt]
    have eval_top : extend f k = k+2 := by simp [extend]
    have hlo (i : Fin k) : i.val ≤ (f i).val := by
      rw [← eval]
      exact hsm.id_le i.val
    constructor
    · intro i
      have h := hsm.add_le_nat (k-i.val) i.val
      have he : k-i.val+i.val = k := Nat.sub_add_cancel i.isLt.le
      rw [he,eval_top,eval] at h
      have := hlo i
      have := i.isLt
      dsimp [offset]
      omega
    · intro i j hij
      have h := hsm.add_le_nat (j.val-i.val) i.val
      rw [Nat.sub_add_cancel (show i.val ≤ j.val from hij),eval,eval] at h
      have := hlo i
      have := hlo j
      dsimp [offset]
      omega

  have displacement_le {k : ℕ} (f g : Fin k ↪o Fin (k+2)) (i : Fin k) :
      Nat.dist (f i).val (g i).val ≤ 2 := by
    obtain ⟨hf,hf'⟩ := (offset_facts f).1 i
    obtain ⟨hg,hg'⟩ := (offset_facts g).1 i
    unfold Nat.dist
    omega

  -- If two embeddings differ without ever differing by one, neither can have
  -- offset one. Each must therefore skip two consecutive entries.
  have missing_pair {k : ℕ} (f g : Fin k ↪o Fin (k+2))
      (hne : f ≠ g) (hgap : ∀ i, Nat.dist (f i).val (g i).val ≠ 1) :
      ∃ c : ℕ, c ≤ k ∧ ∀ x : Fin (k+2), x ∉ Set.range f ↔ x.val = c ∨ x.val = c+1 := by
    classical
    obtain ⟨hf,mf⟩ := offset_facts f
    obtain ⟨hg,mg⟩ := offset_facts g
    have witness : ∃ j, (f j).val ≠ (g j).val := by
      by_contra! h
      exact hne (RelEmbedding.ext (fun j => Fin.ext (h j)))
    obtain ⟨j,hj⟩ := witness
    have no_one (i : Fin k) : offset f i ≠ 1 := by
      intro hi
      have yi := hf i
      have zi := hg i
      have yj := hf j
      have zj := hg j
      have di := hgap i
      have dj := hgap j
      unfold Nat.dist at di dj
      rcases le_total i j with ij | ji
      · have := mf ij
        have := mg ij
        omega
      · have := mf ji
        have := mg ji
        omega
    let P (t : ℕ) := t=k ∨ ∃ i : Fin k, i.val=t ∧ offset f i=2
    have ex : ∃ t, P t := ⟨k, Or.inl rfl⟩
    let c := Nat.find ex
    have hc : c ≤ k := Nat.find_min' ex (Or.inl rfl)
    have shape (i : Fin k) : (f i).val = if i.val<c then i.val else i.val+2 := by
      obtain ⟨v,hv⟩ := hf i
      have hno := no_one i
      split_ifs with h
      · have h2 : offset f i ≠ 2 := fun e =>
          (Nat.not_le.mpr h) (Nat.find_min' ex (Or.inr ⟨i,rfl,e⟩))
        omega
      · rcases (Nat.find_spec ex : P c) with hc' | ⟨s,hs,hs'⟩
        · have := i.isLt
          omega
        · have hsi : s ≤ i := by change s.val ≤ i.val; omega
          have := mf hsi
          omega
    refine ⟨c,hc,fun x => ?_⟩
    constructor
    · intro h
      by_contra! hbad
      apply h
      by_cases hxc : x.val < c
      · let i : Fin k := ⟨x.val,by omega⟩
        refine ⟨i, Fin.ext ?_⟩
        simpa only [i, if_pos hxc] using shape i
      · have hxt : x.val-2 < k := by have := x.isLt; omega
        let i : Fin k := ⟨x.val-2,hxt⟩
        have hcut : ¬ i.val < c := by dsimp [i]; omega
        refine ⟨i, Fin.ext ?_⟩
        calc
          (f i).val = i.val+2 := (shape i).trans (if_neg hcut)
          _ = x.val := by change x.val-2+2=x.val; omega
    · rintro hx ⟨i,rfl⟩
      have hi := shape i
      split_ifs at hi <;> omega

  by_contra hfg
  obtain ⟨s,t,r,hs,ht⟩ := sorted_coordinates (fun i => p (f i)) (fun i => p (g i))
    (hp.comp f.injective) same
  have hst : s ≠ t := by
    intro he
    apply hfg
    exact RelEmbedding.ext fun i => hp ((hs i).symm.trans (he ▸ ht i))
  have dist_pos (i : Fin k) := displacement_le f g i
  have dist_val (i : Fin k) := displacement_le s t (r i)
  have no_one (i : Fin k) :
      Nat.dist (f i).val (g i).val ≠ 1 ∧ Nat.dist (s (r i)).val (t (r i)).val ≠ 1 := by
    by_cases he : f i = g i
    · have hv : s (r i) = t (r i) := (hs i).trans ((congrArg p he).trans (ht i).symm)
      simp [he,hv]
    · have main := hd (f i) (g i) he
      have val := dist_val i
      have pos := dist_pos i
      rw [← hs i, ← ht i] at main
      omega
  obtain ⟨a,ha,hA⟩ := missing_pair f g hfg fun i => (no_one i).1
  obtain ⟨b,hb,hB⟩ := missing_pair s t hst fun j => by
    simpa using (no_one (r.symm j)).2
  let x : Fin (k+2) := ⟨a,by omega⟩
  let y : Fin (k+2) := ⟨a+1,by omega⟩
  have hx : x ∉ Set.range f := (hA x).mpr (Or.inl rfl)
  have hy : y ∉ Set.range f := (hA y).mpr (Or.inr rfl)
  have map_missing (z : Fin (k+2)) (hz : z ∉ Set.range f) : p z ∉ Set.range s := by
    rintro ⟨j,hj⟩
    have hi := hs (r.symm j)
    rw [r.apply_symm_apply] at hi
    exact hz ⟨r.symm j,hp (hi.symm.trans hj)⟩
  have hxv := (hB (p x)).mp (map_missing x hx)
  have hyv := (hB (p y)).mp (map_missing y hy)
  have hxy : x ≠ y := by intro e; have := congrArg Fin.val e; dsimp [x,y] at this; omega
  have trouble := hd x y hxy
  change 4 ≤ Nat.dist a (a+1) + Nat.dist (p x).val (p y).val at trouble
  unfold Nat.dist at trouble
  omega

private theorem entry_bounds {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) :
    1 ≤ σ.getD i 0 ∧ σ.getD i 0 ≤ N := by
  have hi : i.val < σ.length := hσ.1.symm ▸ i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact hσ.2.2 _ (List.getElem_mem ..)

/-- For two deletions the breadth-four criterion follows from the offset
argument above, with a shared reordering of the survivor values. -/
theorem two_deletion_count {k : ℕ} {σ : List ℕ} (hσ : IsPermOf (k+2) σ)
    (hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist (σ.getD i 0) (σ.getD j 0)) : numPatterns k σ = (k+2).choose k := by
  let entry {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) : Fin N :=
    ⟨σ.getD i 0 - 1, by have := entry_bounds hσ i; omega⟩

  have entry_succ {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i : Fin N) :
      (entry hσ i).val + 1 = σ.getD i 0 := Nat.sub_add_cancel (entry_bounds hσ i).1

  have entry_injective {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) :
      Function.Injective (entry hσ) := by
    intro i j h
    have hi := entry_succ hσ i
    have hj := entry_succ hσ j
    rw [h] at hi
    have lookup (a : Fin N) : σ.getD a 0 = σ.get (a.cast hσ.1.symm) := by
      simpa only [Fin.val_cast] using List.getD_eq_get σ 0 (a.cast hσ.1.symm)
    have hv : σ.get (i.cast hσ.1.symm) = σ.get (j.cast hσ.1.symm) := by
      exact (lookup i).symm.trans ((hi.symm.trans hj).trans (lookup j))
    exact Fin.ext (by simpa using congrArg Fin.val (hσ.2.1.injective_get hv))

  have entry_dist {N : ℕ} {σ : List ℕ} (hσ : IsPermOf N σ) (i j : Fin N) :
      Nat.dist (entry hσ i).val (entry hσ j).val = Nat.dist (σ.getD i 0) (σ.getD j 0) := by
    have := entry_succ hσ i
    have := entry_succ hσ j
    unfold Nat.dist
    omega

  have sublist_places {k : ℕ} {σ xs : List ℕ} (hσ : IsPermOf (k+2) σ)
      (hx : xs.Sublist σ) (hl : xs.length = k) :
      ∃ f : Fin k ↪o Fin (k+2), ∀ i : Fin k,
        (entry hσ (f i)).val+1 = xs.get (i.cast hl.symm) := by
    obtain ⟨a,ha⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hx
    let f := ((Fin.castOrderIso hl.symm).toOrderEmbedding.trans a).trans
      (Fin.castOrderIso hσ.1).toOrderEmbedding
    refine ⟨f,fun i => ?_⟩
    rw [entry_succ hσ,ha]
    let j := a (i.cast hl.symm)
    change σ.getD j.val 0 = σ.get j
    exact List.getD_eq_get σ 0 j

  rw [← hσ.1]
  apply (maximal_iff hσ.2.1 k).mpr
  intro xs hx ys hy same
  obtain ⟨xsub,xlen⟩ := List.mem_sublistsLen.mp hx
  obtain ⟨ysub,ylen⟩ := List.mem_sublistsLen.mp hy
  obtain ⟨f,hf⟩ := sublist_places hσ xsub xlen
  obtain ⟨g,hg⟩ := sublist_places hσ ysub ylen
  have same_val (i j : Fin k) : entry hσ (f i)<entry hσ (f j) ↔
      entry hσ (g i)<entry hσ (g j) := by
    have ord := same.choose_spec i j (xlen.symm ▸ i.isLt) (xlen.symm ▸ j.isLt)
    change xs.get (i.cast xlen.symm) < xs.get (j.cast xlen.symm) ↔
      ys.get (i.cast ylen.symm) < ys.get (j.cast ylen.symm) at ord
    rw [← hf,← hf,← hg,← hg] at ord
    change (entry hσ (f i)).val < (entry hσ (f j)).val ↔
      (entry hσ (g i)).val < (entry hσ (g j)).val
    simpa only [Nat.add_lt_add_iff_right] using ord
  have he := aligned_embeddings _ (entry_injective hσ) (fun i j hij => by
    rw [entry_dist hσ]
    exact hd i j hij) f g same_val
  apply List.ext_getElem (xlen.trans ylen.symm)
  intro i hi hj
  let a : Fin k := ⟨i,xlen ▸ hi⟩
  have h := (hf a).symm.trans (he ▸ hg a)
  exact h

private theorem change_peak {a b : List ℕ} {v M : ℕ} (hv : v < M)
    (hl : ∀ x ∈ a, x < v) (hr : ∀ x ∈ b, x < v) :
    SamePattern (a ++ M :: b) (a ++ v :: b) := by
  let f := fun z : ℕ => if z = M then v else z
  have hf (l : List ℕ) (h : ∀ x ∈ l, x < v) : l.map f = l := by
    have e : l.map f = l.map id := List.map_congr_left fun x hx => by
      have := h x hx
      simp [f,show x ≠ M by omega]
    simpa using e
  have h : (a ++ M :: b).map f = a ++ v :: b := by
    rw [List.map_append, List.map_cons,hf a hl,hf b hr]
    simp [f]
  rw [← h]
  let s := a ++ M :: b
  have rel (x : ℕ) (hx : x ∈ s) : x = M ∨ x < v := by
    rcases List.mem_append.mp hx with ha | hb
    · exact Or.inr (hl x ha)
    exact (List.mem_cons.mp hb).imp_right (hr x)
  refine ⟨by simp, ?_⟩
  intro i j hi hj
  have ei := rel _ (List.getElem_mem hi)
  have ej := rel _ (List.getElem_mem hj)
  simp only [List.get_eq_getElem,List.getElem_map,f]
  split_ifs <;> omega

theorem mask_score (t : List ℕ) (ht : t.Nodup) : patternDensity t ≤ 2^t.length := by
  obtain ⟨F,_,_,_,h⟩ := pattern_model
  rw [h t ht]
  exact card_image_le.trans (le_of_eq (by
    rw [List.toFinset_card_of_nodup ht.sublists,List.length_sublists]))
theorem next_optimal (m : ℕ) (hm : 2 ≤ m) :
    row m ∈ candidates m (row (m-1)) ∧
    ∀ σ ∈ candidates m (row (m-1)), patternDensity σ ≤ patternDensity (row m) := by
  obtain ⟨k,rfl⟩ := show ∃ k, m = k + 2 from ⟨m-2, by omega⟩
  have h := next_opt (k+2) (row (k+1))
  refine ⟨h.1,fun σ hs => ?_⟩
  rcases h.2 σ hs with hi | he
  · exact hi.le
  · exact he.1.le

theorem read_pair {s : List ℕ} {i j : ℕ} (hi : i < j) (hj : j < s.length) :
    ∃ a b c : List ℕ, s = a ++ s.getD i 0 :: (b ++ s.getD j 0 :: c) ∧
      b.length + 1 = j - i := by
  have hn : i < s.length := hi.trans hj
  let d := j - i - 1
  have he : i+1+d = j := by dsimp [d]; omega
  have hd : d < (s.drop (i+1)).length := by simp; omega
  refine ⟨s.take i,(s.drop (i+1)).take d, s.drop (j+1),?_,?_⟩
  · have h := List.take_append_drop d (s.drop (i+1))
    rw [List.drop_eq_getElem_cons hd,List.drop_drop,List.getElem_drop,
      show i+1+(d+1)=j+1 by omega] at h
    simp only [he] at h
    rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ hj,h,← List.drop_eq_getElem_cons hn,
      List.take_append_drop]
  · simp only [List.length_take,List.length_drop]
    dsimp [d] at *
    omega

theorem no_loss {n : ℕ} (hn : 6 < n)
    (clean : ∀ (x y : ℕ) (a b c : List ℕ), row n = a ++ x::(b ++ y::c) →
      3 ≤ b.length + Nat.dist x y) :
    T n (n-2) = n*(n-1)/2 := by
  let k := n-2
  have hN : k+2 = n := by dsimp [k]; omega
  have hσ : IsPermOf (k+2) (row n) := hN ▸ row_perm n
  have ordered (i j : Fin (k+2)) (hij : i<j) :
      4 ≤ Nat.dist i.val j.val + Nat.dist ((row n).getD i 0) ((row n).getD j 0) := by
    obtain ⟨a,b,c,h,e⟩ := read_pair (s:=row n) (i:=i.val) (j:=j.val) hij (by rw [hσ.1]; exact j.isLt)
    have h1 := clean _ _ _ _ _ h
    rw [Nat.dist_eq_sub_of_le (show i.val ≤ j.val from hij.le)]
    omega
  have hd : ∀ i j : Fin (k+2), i ≠ j →
      4 ≤ Nat.dist i.val j.val + Nat.dist ((row n).getD i 0) ((row n).getD j 0) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ordered i j hij
    · rw [Nat.dist_comm i.val j.val,Nat.dist_comm ((row n).getD i 0) ((row n).getD j 0)]
      exact ordered j i hji
  change numPatterns k (row n) = n*(n-1)/2
  calc
    _ = (k+2).choose k := two_deletion_count hσ hd
    _ = n.choose 2 := by
      simpa only [Nat.add_sub_cancel,hN] using (Nat.choose_symm (n := k+2) (k := 2) (by omega))
    _ = _ := Nat.choose_two_right n

private theorem change_pair {a b : List ℕ} {v M : ℕ} (hv : v < M)
    (hl : ∀ x ∈ a, x < v ∨ M < x) (hr : ∀ x ∈ b, x < v ∨ M < x) :
    SamePattern (a ++ M :: b) (a ++ v :: b) := by
  let f := fun z : ℕ => if z = M then v else z
  have hf (l : List ℕ) (h : ∀ x ∈ l, x < v ∨ M < x) : l.map f = l := by
    have e : l.map f = l.map id := List.map_congr_left fun x hx => by
      have := h x hx
      simp [f,show x ≠ M by omega]
    simpa using e
  have h : (a ++ M :: b).map f = a ++ v :: b := by
    rw [List.map_append, List.map_cons,hf a hl,hf b hr]
    simp [f]
  rw [← h]
  let s := a ++ M :: b
  have rel (x : ℕ) (hx : x ∈ s) : x = M ∨ x < v ∨ M < x := by
    rcases List.mem_append.mp hx with ha | hb
    · exact Or.inr (hl x ha)
    exact (List.mem_cons.mp hb).imp_right (hr x)
  refine ⟨by simp, ?_⟩
  intro i j hi hj
  have ei := rel _ (List.getElem_mem hi)
  have ej := rel _ (List.getElem_mem hj)
  simp only [List.get_eq_getElem,List.getElem_map,f]
  split_ifs <;> omega

/-- Cost of an arbitrary visible pair, relative to deleting its larger member.
The gap b need not be disjoint in value from the open value interval. -/
theorem pair_budget {m v M : ℕ} {t a b c : List ℕ}
    (ht : IsPermOf (m+1) t) (hv : v < M)
    (hp : t = a ++ M :: (b ++ v :: c) ∨ t = a ++ v :: (b ++ M :: c)) :
    patternDensity t + 2 ^ (m - (M-v) - b.length) ≤
      patternDensity (t.filter (· != M)) + 2^m := by
  classical
  have hm : M ∈ t := by rcases hp with h|h <;> simp [h]
  have ho : (t.filter (· != M)).length = m := by
    rw [← ht.2.1.erase_eq_filter,List.length_erase_of_mem hm,ht.1]; omega
  obtain ⟨F,hF,_,_,model⟩ := pattern_model
  let keep := fun z : ℕ => z != M
  let old := t.filter keep
  let small := fun z : ℕ => decide (z < v ∨ M < z)
  let outside := a.filter small ++ c.filter small
  have lt_of {x : ℕ} {u : List ℕ} (h : x ∈ u.filter small) : x < v ∨ M < x :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have bound : m - (M-v) - b.length ≤ outside.length := by
    have hs : t.toFinset ⊆ (outside.toFinset ∪ b.toFinset) ∪ Icc v M := by
      intro x hx
      by_cases hx' : x ∈ Icc v M
      · exact mem_union_right _ hx'
      have hr : x < v ∨ M < x := by simp only [mem_Icc] at hx'; omega
      have hn : x ≠ M := by omega
      have hn' : x ≠ v := by omega
      have hh := List.mem_toFinset.mp hx
      refine mem_union_left _ ?_
      rcases hp with he|he <;> rw [he] at hh <;>
        simp only [List.mem_append,List.mem_cons,hn,hn',false_or] at hh <;>
        simp only [mem_union,List.mem_toFinset,outside,List.mem_append,List.mem_filter,
          small,decide_eq_true_eq,hr,and_true] <;> tauto
    have num := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.card_Icc, List.toFinset_card_of_nodup ht.2.1,ht.1] at num
    have := card_union_le outside.toFinset b.toFinset
    have := List.toFinset_card_le outside
    have := List.toFinset_card_le b
    omega
  have shape (u w : List ℕ) (hu : u.Sublist a) (hw : w.Sublist c) :
      (u ++ M :: w).Sublist t ∧ (u ++ v :: w).Sublist t := by
    have h₂ (x : ℕ) := (hw.cons_cons x).trans (List.sublist_append_right b (x :: c))
    have h₃ (x : ℕ) := (hw.cons x).trans (List.sublist_append_right b (x :: c))
    rcases hp with rfl|rfl
    · exact ⟨hu.append ((h₃ v).cons_cons _), hu.append ((h₂ v).cons _)⟩
    · exact ⟨hu.append ((h₂ _).cons _), hu.append ((h₃ _).cons_cons _)⟩
  have hout : outside.Nodup := by
    have hh := (shape _ _ (List.filter_sublist (p := small)) (List.filter_sublist (p := small))).1
    exact ht.2.1.sublist ((List.Sublist.append (List.Sublist.refl _) ((List.Sublist.refl _).cons _)).trans hh)
  let U := t.sublists.toFinset
  let V := old.sublists.toFinset
  let W := U.filter fun x => F x ∈ V.image F
  have hVU : V ⊆ W := by
    intro l hl
    refine mem_filter.mpr ⟨?_,mem_image_of_mem F hl⟩
    exact List.mem_toFinset.mpr (List.mem_sublists.mpr
      ((List.mem_sublists.mp (List.mem_toFinset.mp hl)).trans List.filter_sublist))
  have hblocked : outside.sublists.toFinset ⊆ (W \ V).image (List.filter keep) := by
    intro l hl
    obtain ⟨u,w,rfl,hu,hw⟩ := List.sublist_append_iff.mp (List.mem_sublists.mp (List.mem_toFinset.mp hl))
    have xu : ∀ x ∈ u, x < v ∨ M < x := fun x hx => lt_of (hu.subset hx)
    have xw : ∀ x ∈ w, x < v ∨ M < x := fun x hx => lt_of (hw.subset hx)
    have ke (l : List ℕ) (h : ∀ x ∈ l, x < v ∨ M < x) : l.filter keep = l :=
      List.filter_eq_self.mpr fun x hx => by
        have := h x hx
        simp [keep,show x ≠ M by omega]
    obtain ⟨hm,hy⟩ := shape u w (hu.trans List.filter_sublist) (hw.trans List.filter_sublist)
    refine mem_image.mpr ⟨u ++ M::w,mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
    · refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hm),
        mem_image.mpr ⟨u ++ v::w,?_,(hF (change_pair hv xu xw)).symm⟩⟩
      apply List.mem_toFinset.mpr
      apply List.mem_sublists.mpr
      have hyy := hy.filter keep
      rw [List.filter_append,List.filter_cons,ke u xu,ke w xw,if_pos (show keep v = true by simp [keep,hv.ne])] at hyy
      exact hyy
    · intro hs
      have hbad : M ∈ old :=
        (List.mem_sublists.mp (List.mem_toFinset.mp hs)).subset (by simp)
      simp [old,keep] at hbad
    · rw [List.filter_append,List.filter_cons,ke u xu,ke w xw]
      simp [keep]
  have hWU : W ⊆ U := filter_subset _ _
  have hcard := (card_le_card hblocked).trans card_image_le
  rw [List.toFinset_card_of_nodup hout.sublists, List.length_sublists,card_sdiff_of_subset hVU] at hcard
  have hsub : U.image F ⊆ V.image F ∪ (U \ W).image F := by
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    by_cases hin : F l ∈ V.image F
    · exact mem_union_left _ hin
    · exact mem_union_right _ (mem_image_of_mem F (mem_sdiff.mpr ⟨hl,fun hw => hin (mem_filter.mp hw).2⟩))
  have hnc := (card_le_card hsub).trans (card_union_le _ _)
  have hwc : ((U \ W).image F).card ≤ U.card - W.card := by
    rw [← card_sdiff_of_subset hWU]
    exact card_image_le
  have hu : U.card = 2 * 2^m := by
    simp only [U,List.toFinset_card_of_nodup ht.2.1.sublists,List.length_sublists,ht.1,pow_succ,Nat.mul_comm]
  have hno : old.Nodup := ht.2.1.filter _
  have hvv : V.card = 2^m := by
    change old.length = m at ho
    rw [show V = old.sublists.toFinset from rfl,List.toFinset_card_of_nodup hno.sublists,List.length_sublists,ho]
  rw [model t ht.2.1, model old hno]
  change (U.image F).card + _ ≤ (V.image F).card + _
  have := Nat.pow_le_pow_right (n:=2) (by decide) bound
  have := card_le_card hWU
  have := card_le_card hVU
  omega

theorem score_cap (p : List ℕ) (hp : p.Nodup) : patternDensity p ≤ 2^p.length := by
  obtain ⟨F,_,_,_,hd⟩ := pattern_model
  rw [hd p hp]
  exact card_image_le.trans ((List.toFinset_card_le _).trans (List.length_sublists _).le)

theorem close_cap {m v M : ℕ} {t a b c : List ℕ}
    (ht : IsPermOf (m+1) t) (hm : 2 ≤ m) (hv : v < M)
    (hp : t = a ++ M :: (b ++ v :: c) ∨ t = a ++ v :: (b ++ M :: c))
    (hd : b.length + (M-v) ≤ 2) :
    8 * patternDensity t ≤ 7 * 2^(m+1) := by
  have hM : M ∈ t := by rcases hp with e|e <;> simp [e]
  have h := pair_budget ht hv hp
  have hc := score_cap (t.filter (· != M)) (ht.2.1.filter _)
  rw [← ht.2.1.erase_eq_filter,List.length_erase_of_mem hM,ht.1,Nat.add_sub_cancel] at hc
  rw [← ht.2.1.erase_eq_filter] at h
  have hs := Nat.pow_le_pow_right (n:=2) (by decide)
    (show m-2 ≤ m-(M-v)-b.length by omega)
  have e : 2^m = 4 * 2^(m-2) := by
    conv => lhs; rw [← Nat.sub_add_cancel hm,pow_add]
    omega
  rw [pow_succ]
  omega

theorem dense {n : ℕ} (hn : 6 < n) (h : 7*2^n < 8*(patternDensity (row n))) :
    T n (n-2) = n*(n-1)/2 := by
  apply no_loss hn
  intro x y a b c he
  have hp := row_perm n
  rw [he] at hp
  have ne : x ≠ y := fun e => (List.nodup_middle.mp hp.2.1).notMem (by simp [e])
  have hm : n-1+1 = n := by omega
  have perm : IsPermOf (n-1+1) (row n) := by rw [hm];exact row_perm _
  by_contra! hl
  rcases lt_or_gt_of_ne ne with e|e
  · rw [Nat.dist_eq_sub_of_le e.le] at hl
    have := close_cap perm (by omega) e (Or.inr he) (by omega)
    rw [hm] at this;omega
  · rw [Nat.dist_eq_sub_of_le_right e.le] at hl
    have := close_cap perm (by omega) e (Or.inl he) (by omega)
    rw [hm] at this;omega

/-- Every unrotated cut is a legitimate lower bound on the greedy winner. -/
theorem lower {n : ℕ} (hn : 1 ≤ n) {a b : List ℕ} (h : row n = a ++ b) :
    patternDensity (a ++ (n+1) :: b) ≤ patternDensity (row (n+1)) := by
  apply (next_optimal (n+1) (by omega)).2
  rw [Nat.add_sub_cancel,h]
  have cut : insertAt a.length (n+1) (a ++ b) = a ++ (n+1) :: b := by
    simp only [insertAt,List.take_left,List.drop_left]
  refine List.mem_flatMap.mpr ⟨a.length,List.mem_range.mpr (by simp),
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by rw [cut];simp),?_⟩⟩
  simp [cut]

private theorem get_iff {x y : List ℕ} : SamePattern x y ↔ x.length = y.length ∧
    ∀ i j : ℕ, i < x.length → j < x.length →
      (x.getD i 0 < x.getD j 0 ↔ y.getD i 0 < y.getD j 0) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun i j hi hj => ?_⟩
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show i < y.length by omega),
      List.getD_eq_getElem _ _ (show j < y.length by omega)]
    exact h i j hi hj
  · rintro ⟨e,h⟩
    refine ⟨e,fun i j hi hj => ?_⟩
    have v := h i j hi hj
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show i < y.length by omega),
      List.getD_eq_getElem _ _ (show j < y.length by omega)] at v
    exact v

private theorem cut_get (a b : List ℕ) (M i : ℕ) :
    (a ++ M :: b).getD i 0 =
    if i = a.length then M else (a ++ b).getD ((if i < a.length then i else i-1)) 0 := by
  split
  · subst i
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
    rfl
  · split
    · rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),
        show i-a.length = (i-1-a.length)+1 by omega,List.getD_cons_succ]

private theorem lt_off {a b : List ℕ} {M i : ℕ} (h : ∀ v ∈ a ++ b, v < M)
    (hi : i < (a ++ M :: b).length) (hne : i ≠ a.length) :
    (a ++ M :: b).getD i 0 < M := by
  rw [cut_get,if_neg hne]
  simp only [List.length_append,List.length_cons] at hi
  have h' : (if i < a.length then i else i-1) < (a ++ b).length := by
    rw [List.length_append]
    split <;> omega
  rw [List.getD_eq_getElem _ _ h']
  exact h _ (List.getElem_mem h')

theorem peak_iff {a b c d : List ℕ} {M : ℕ}
    (h : ∀ v ∈ a ++ b, v < M) (h' : ∀ v ∈ c ++ d, v < M) :
    SamePattern (a ++ M :: b) (c ++ M :: d) →
      SamePattern (a ++ b) (c ++ d) ∧ a.length = c.length := by
  rw [get_iff,get_iff]
  simp only [List.length_append,List.length_cons]
  · rintro ⟨e,H⟩
    have eq : a.length = c.length := by
      by_contra hn
      have t := H c.length a.length (by omega) (by omega)
      have l := lt_off (i := c.length) h (by simp; omega) (Ne.symm hn)
      have r := lt_off (i := a.length) h' (by simp; omega) hn
      have p (x y : List ℕ) : (x ++ M :: y).getD x.length 0 = M := by simp
      rw [p a b,p c d] at t
      exact (not_lt_of_ge r.le) (t.mp l)
    refine ⟨⟨by omega,?_⟩,eq⟩
    intro i j hi hj
    have un (r k : ℕ) : (if k < r then k else k+1) ≠ r ∧ (if (if k < r then k else k+1) < r then (if k < r then k else k+1) else (if k < r then k else k+1)-1) = k := by
      split_ifs <;> omega
    have z := H ((if i < a.length then i else i+1)) ((if j < a.length then j else j+1))
      (by split <;> omega) (by split <;> omega)
    simp only [cut_get,← eq,if_neg (un _ _).1,(un _ _).2] at z
    exact z
theorem locate {u v p : List ℕ} {z : ℕ} (h : (u ++ z :: v).Sublist p) :
    ∃ a b, p = a ++ z :: b ∧ u.Sublist a ∧ v.Sublist b := by
  induction p generalizing u with
  | nil => simp at h
  | cons y p ih =>
    rcases List.sublist_cons_iff.mp h with e|⟨l,he,hl⟩
    · obtain ⟨a,b,rfl,ha,hb⟩ := ih e
      exact ⟨y::a,b,rfl,ha.cons _,hb⟩
    cases u with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨[],p,rfl,List.Sublist.refl _,hl⟩
    | cons x u =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      obtain ⟨a,b,rfl,ha,hb⟩ := ih hl
      exact ⟨x::a,b,rfl,ha.cons_cons _,hb⟩

theorem peak_info {F : List ℕ → List ℕ} (hf : ∀ u v, F u = F v ↔ SamePattern u v) {M : ℕ} {p u v : List ℕ}
    (hn : p.Nodup) (hm : ∀ z ∈ p, z < M) (lt : ∀ z ∈ u ++ v, z < M)
    (he : F p = F (u ++ M :: v)) :
    ∃ (x : ℕ) (a b : List ℕ), p = a ++ x :: b ∧ (∀ z ∈ a ++ b, z < x) ∧
       a.length = u.length ∧ b.length = v.length := by
  have hs := (hf _ _).mp he
  have non : p.toFinset.Nonempty := by
    have := hs.1
    cases p with
    | nil => simp at this
    | cons z r => exact ⟨z,by simp⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image _ id non
  have xm := hm x (List.mem_toFinset.mp hx)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hx)
  have lt' : ∀ z ∈ a ++ b, z < x := by
    intro z hz
    have e : z ∈ a ++ x :: b := ((List.Sublist.refl (a ++ b)).middle x).subset hz
    have l : z ≤ x := hmax z (List.mem_toFinset.mpr e)
    have h := (List.nodup_cons.mp (List.nodup_middle.mp hn)).1
    exact lt_of_le_of_ne l (fun h' => h (h' ▸ hz))
  have he' := ((hf _ _).mpr (change_peak xm
    (fun z hz => lt' z (List.mem_append_left _ hz))
    (fun z hz => lt' z (List.mem_append_right _ hz)))).trans he
  have l := (peak_iff (fun z hz => lt_trans (lt' z hz) xm) lt ((hf _ _).mp he')).2
  refine ⟨x,a,b,rfl,lt',l,?_⟩
  have len := hs.1
  simp only [List.length_append,List.length_cons] at len
  omega

open Real

/- A finite Chernoff bound for all masks in a two-sided test. -/
set_option maxHeartbeats 1800000 in
theorem masks {N T : ℕ} (hT : 3 ≤ T) (hN : 16*T^3 ≤ N)
    (l r : List ℕ) (hSize : l.length+r.length ≤ N) (test : ℕ → ℕ → Bool)
    (rare : ∀ i j : ℕ, test i j = true →
      ((N:ℝ)/T-1)/2 ≤ |2*(i:ℝ) - 2*j - ((l.length:ℝ)-r.length)|) :
    4^T * ((l.sublists.toFinset ×ˢ r.sublists.toFinset).filter
      fun w => test w.1.length w.2.length).card ≤ 2*2^N := by
  let chooseBits : ℕ → (ℕ → Bool) → ℕ := fun n => Nat.rec
    (motive := fun _ => (ℕ → Bool) → ℕ)
    (fun W => if W 0 then 1 else 0)
    (fun _ f W => f W + f (fun i => W (i+1))) n
  have cb0 (W : ℕ → Bool) : chooseBits 0 W = if W 0 then 1 else 0 := rfl
  have cb (m : ℕ) (W : ℕ → Bool) : chooseBits (m+1) W =
      chooseBits m W + chooseBits m (fun i => W (i+1)) := rfl
  let weight2 : ℕ → ℕ → (ℕ → ℕ → Bool) → ℕ := fun m => Nat.rec
    (motive := fun _ => ℕ → (ℕ → ℕ → Bool) → ℕ)
    (fun n W => chooseBits n (W 0))
    (fun _ f n W => f n W + f n (fun i j => W (i+1) j)) m
  have wt0 (n : ℕ) (W : ℕ → ℕ → Bool) : weight2 0 n W = chooseBits n (W 0) := rfl
  have wt (m n : ℕ) (W : ℕ → ℕ → Bool) : weight2 (m+1) n W =
      weight2 m n W + weight2 m n (fun i j => W (i+1) j) := rfl
  let splits := fun (a b : List ℕ) => a.sublists.toFinset ×ˢ b.sublists.toFinset
  have parts {u : List ℕ × List ℕ} {l r : List ℕ} :
      u ∈ splits l r ↔ u.1.Sublist l ∧ u.2.Sublist r := by
    simp only [splits,mem_product,List.mem_toFinset,List.mem_sublists]
  let box := fun (a b : List ℕ) (W : ℕ → ℕ → Bool) =>
    (splits a b).filter fun w => W w.1.length w.2.length
  have bits_bound (a : List ℕ) (W : ℕ → Bool) :
      (a.sublists.toFinset.filter fun u => W u.length).card ≤ chooseBits a.length W := by
    induction a generalizing W with
    | nil =>
      by_cases e : W 0 = true <;> simp [cb0,e]
      exact (Finset.card_filter_le _ _).trans (by simp)
    | cons x a ih =>
      let A := a.sublists.toFinset.filter fun u => W u.length
      let B := a.sublists.toFinset.filter fun u => W (u.length+1)
      have sub : ((x::a).sublists.toFinset.filter fun u => W u.length) ⊆
          A ∪ B.image (List.cons x) := by
        intro u hu
        obtain ⟨h,v⟩ := mem_filter.mp hu
        rcases List.sublist_cons_iff.mp (List.mem_sublists.mp (List.mem_toFinset.mp h))
          with e|⟨l,rfl,e⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr e),v⟩)
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr e),v⟩))
      rw [List.length_cons,cb]
      exact ((card_le_card sub).trans (card_union_le _ _)).trans
        (Nat.add_le_add (ih W) (card_image_le.trans (ih (fun i => W (i+1)))))

  have box_bound (a b : List ℕ) (W : ℕ → ℕ → Bool) :
      (box a b W).card ≤ weight2 a.length b.length W := by
    induction a generalizing W with
    | nil =>
      let B := b.sublists.toFinset.filter fun u => W 0 u.length
      have sub : box [] b W ⊆ B.image (fun v => ([],v)) := by
        rintro ⟨u,v⟩ h
        obtain ⟨hp,hw⟩ := mem_filter.mp h
        obtain ⟨hu,hv⟩ := parts.mp hp
        change u.Sublist [] at hu
        simp only [List.sublist_nil] at hu
        subst u
        exact mem_image_of_mem _ (mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hv),hw⟩)
      exact (card_le_card sub).trans (card_image_le.trans (bits_bound _ _))
    | cons x a ih =>
      let B := box a b (fun i j => W (i+1) j)
      have sub : box (x::a) b W ⊆ box a b W ∪ B.image (fun w => (x::w.1,w.2)) := by
        rintro ⟨u,v⟩ h
        obtain ⟨hp,hw⟩ := mem_filter.mp h
        obtain ⟨hu,hv⟩ := parts.mp hp
        rcases List.sublist_cons_iff.mp hu with e|⟨l,rfl,e⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨parts.mpr ⟨e,hv⟩,hw⟩)
        · exact mem_union_right _ (mem_image.mpr
            ⟨(l,v),mem_filter.mpr ⟨parts.mpr ⟨e,hv⟩,hw⟩,rfl⟩)
      rw [List.length_cons,wt]
      exact ((card_le_card sub).trans (card_union_le _ _)).trans
        (Nat.add_le_add (ih W) (card_image_le.trans (ih (fun i j => W (i+1) j))))

  let bump := fun (s R u : ℝ) => exp (s*(u-R)) + exp (s*(-u-R))
  let factor := fun (s : ℝ) => 2 * exp (3*s^2/5)
  have small_cosh {s : ℝ} (hs : 0 ≤ s) (he : s ≤ 1/6) :
      exp s + exp (-s) ≤ factor s := by
    have h := exp_pos s
    have h₀ : 1 ≤ exp s := by linarith [add_one_le_exp s]
    have h₁ : exp s ≤ 6/5 := by
      refine (exp_bound_div_one_sub_of_interval hs (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < 1-s)]
      linarith
    have h₂ : exp s - 1 ≤ s * exp s := by
      have t := add_one_le_exp (-s)
      rw [exp_neg,← one_div,le_div_iff₀ h] at t
      linarith
    have h₃ : (exp s - 1)^2 ≤ (s * exp s)^2 := by
      exact pow_le_pow_left₀ (by linarith) h₂ _
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ s^2 * exp s by positivity)
    have h₅ := mul_le_mul_of_nonneg_right (add_one_le_exp (3*s^2/5)) h.le
    unfold factor
    rw [exp_neg,← one_div,← le_sub_iff_add_le',div_le_iff₀ h]
    linarith

  have walk {s : ℝ} (hs : 0 ≤ s) (he : s ≤ 1/6) (R u : ℝ) :
      bump s R (u-1) + bump s R (u+1) ≤ factor s * bump s R u := by
    have hh : 0 ≤ bump s R u := by unfold bump; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (small_cosh hs he) hh)
    apply le_of_eq
    unfold bump
    rw [mul_add,add_mul,add_mul]
    simp only [← exp_add]
    ring_nf

  have start {s : ℝ} (hs : 0 ≤ s) (R u : ℝ) (y : Bool)
      (hy : y = true → R ≤ |u|) : ((if y then 1 else 0 : ℕ):ℝ) ≤ bump s R u := by
    unfold bump
    by_cases e : y = true
    · simp only [e,if_true,Nat.cast_one]
      obtain h|h := le_abs.mp (hy e)
      · have t := add_one_le_exp (s*(u-R))
        linarith [mul_nonneg hs (sub_nonneg.mpr h),exp_pos (s*(-u-R))]
      · have t := add_one_le_exp (s*(-u-R))
        linarith [mul_nonneg hs (sub_nonneg.mpr h),exp_pos (s*(u-R))]
    · rw [if_neg e,Nat.cast_zero]
      positivity

  have right_bits {s : ℝ} (hs : 0 ≤ s) (he : s ≤ 1/6) (R : ℝ)
      (n : ℕ) (W : ℕ → Bool) (u : ℝ)
      (hw : ∀ j : ℕ, W j = true → R ≤ |u + n - 2*j|) :
      (chooseBits n W : ℝ) ≤ factor s ^ n * bump s R u := by
    induction n generalizing W u with
    | zero =>
      simp only [cb0,pow_zero,one_mul]
      exact start hs R u _ (by simpa using hw 0)
    | succ n ih =>
      have h₀ := ih W (u+1) (by
        intro j hj
        convert hw j hj using 2
        push_cast
        ring)
      have h₁ := ih (fun j => W (j+1)) (u-1) (by
        intro j hj
        convert hw (j+1) hj using 2
        push_cast
        ring)
      rw [cb,Nat.cast_add,pow_succ,mul_assoc]
      exact (add_le_add h₀ h₁).trans (by
        rw [add_comm,← mul_add]
        exact mul_le_mul_of_nonneg_left (walk hs he R u) (by unfold factor;positivity))

  have two_bits {s : ℝ} (hs : 0 ≤ s) (he : s ≤ 1/6) (R : ℝ)
      (a b : ℕ) (W : ℕ → ℕ → Bool) (u : ℝ)
      (hw : ∀ i j : ℕ, W i j = true → R ≤ |u + 2*i - 2*j - (a-b : ℝ)|) :
      (weight2 a b W : ℝ) ≤ factor s ^ (a+b) * bump s R u := by
    induction a generalizing W u with
    | zero =>
      rw [wt0,zero_add]
      refine right_bits hs he R b (W 0) u ?_
      intro j hj
      convert hw 0 j hj using 2
      push_cast
      ring
    | succ a ih =>
      have h₀ := ih W (u-1) (by
        intro i j hj
        convert hw i j hj using 2
        push_cast
        ring)
      have h₁ := ih (fun i j => W (i+1) j) (u+1) (by
        intro i j hj
        convert hw (i+1) j hj using 2
        push_cast
        ring)
      rw [wt,Nat.cast_add,Nat.succ_add,pow_succ,mul_assoc]
      exact (add_le_add h₀ h₁).trans (by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (walk hs he R u) (by unfold factor;positivity))

  have exp_four : (4:ℝ) ≤ exp (3/2) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10+1) (add_one_le_exp (1/10)) 15
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith

  have decay {n t : ℕ} (ht : 3 ≤ t) (hn : 16*t^3 ≤ n)
      (s R : ℝ) (es : s = 1/(2*t)) (er : R = ((n:ℝ)/t - 1)/2) :
      n*(3*s^2/5) - s*R ≤ -(t:ℝ)*(3/2) := by
    have h : (3:ℝ) ≤ t := by exact_mod_cast ht
    have h' : (16:ℝ)*t^3 ≤ n := by exact_mod_cast hn
    have tp : (0:ℝ) < t := by linarith
    rw [es,er]
    field_simp
    have ht2 : (5:ℝ) ≤ 2*t^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht2 tp.le]

  have scale {n t : ℕ} (ht : 3 ≤ t) (hn : 16*t^3 ≤ n)
      (s R : ℝ) (es : s = 1/(2*t)) (er : R = ((n:ℝ)/t - 1)/2) :
      (4:ℝ)^t * (factor s ^ n * bump s R 0) ≤ 2*2^n := by
    have h := decay ht hn s R es er
    have h' : (4:ℝ)^t ≤ exp ((t:ℝ)*(3/2)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) exp_four _
    have hd : exp ((t:ℝ)*(3/2)) * (exp (3*s^2/5)^n * exp (s*(0-R))) ≤ 1 := by
      rw [← exp_nat_mul,← exp_add,← exp_add,Real.exp_le_one_iff]
      linarith
    have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ (2:ℝ)*2^n by positivity)
    have hc : 0 ≤ factor s ^ n * bump s R 0 := by unfold factor bump; positivity
    apply le_trans (mul_le_mul_of_nonneg_right h' hc)
    unfold factor bump
    rw [mul_pow,neg_zero]
    linarith

  have two_bits_scaled {a b n t : ℕ} (ht : 3 ≤ t) (hn : 16*t^3 ≤ n)
      (hab : a+b ≤ n) (W : ℕ → ℕ → Bool)
      (hw : ∀ i j : ℕ, W i j = true →
        ((n:ℝ)/t-1)/2 ≤ |2*(i:ℝ) - 2*j - ((a:ℝ)-b)|) :
      4^t * weight2 a b W ≤ 2*2^n := by
    let s : ℝ := 1/(2*t)
    let R : ℝ := ((n:ℝ)/t-1)/2
    have h : (3:ℝ) ≤ t := by exact_mod_cast ht
    have hs : 0 ≤ s := by unfold s; positivity
    have he : s ≤ 1/6 := by
      unfold s
      rw [div_le_iff₀ (by linarith : (0:ℝ)<2*t)]
      linarith
    have hu := two_bits hs he R a b W 0 (by simpa only [zero_add] using hw)
    have hh : 1 ≤ factor s := by
      unfold factor
      nlinarith [add_one_le_exp (3*s^2/5)]
    have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh hab)
      (show 0 ≤ bump s R 0 by unfold bump; positivity)
    have hh' := (mul_le_mul_of_nonneg_left (hu.trans hpow) (show 0 ≤ (4:ℝ)^t by positivity)).trans
      (scale ht hn s R rfl rfl)
    exact_mod_cast hh'

  exact (Nat.mul_le_mul_left _ (box_bound l r test)).trans
    (two_bits_scaled hT hN hSize test rare)

theorem spread {n t i j : ℕ} (ht : 0 < t) (h : i < j) :
    (n:ℝ)/t - 1 ≤ (((j*(n/t) : ℕ) : ℝ) - (i*(n/t) : ℕ)) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h₀ : (n:ℝ)/t - 1 ≤ (↑(n/t) : ℝ) := by
    rw [sub_le_iff_le_add,div_le_iff₀ ht']
    exact_mod_cast ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self (n/t))).le
  apply h₀.trans
  rw [le_sub_iff_add_le]
  have hl := Nat.mul_le_mul_right (n/t) h
  rw [Nat.succ_mul,add_comm] at hl
  exact_mod_cast hl

theorem grid {n t : ℕ} (ht : 0 < t) (L : List ℝ) (hl : L.length ≤ t) :
    ∃ g : ℕ, g ≤ n ∧ ∀ z ∈ L, (n:ℝ)/t-1 ≤ |2*(g:ℝ)-n-z| := by
  classical
  by_contra! he
  have miss (i : ℕ) : ∃ z : ℝ, i ≤ t → z ∈ L ∧
      |2*((i*(n/t) : ℕ) : ℝ)-n-z| < (n:ℝ)/t-1 := by
    by_cases hi : i ≤ t
    · have ht' : i*(n/t) ≤ n := (Nat.mul_le_mul_right _ hi).trans
        (by rw [Nat.mul_comm];exact Nat.div_mul_le_self n t)
      obtain ⟨z,hz,h⟩ := he _ ht'
      exact ⟨z,fun _ => ⟨hz,h⟩⟩
    exact ⟨0,fun h => (hi h).elim⟩
  let f := fun i => (miss i).choose
  have hf (i : ℕ) (hi : i ∈ range (t+1)) :
      f i ∈ L ∧ |2*((i*(n/t) : ℕ) : ℝ)-n-f i| < (n:ℝ)/t-1 :=
    (miss i).choose_spec (Nat.le_of_lt_succ (mem_range.mp hi))
  have sep (i j : ℕ) (hi : i ∈ range (t+1)) (hj : j ∈ range (t+1)) (e : f i = f j)
      (h : i < j) : False := by
    have h₁ := (abs_lt.mp (hf i hi).2).1
    rw [e] at h₁
    linarith [(abs_lt.mp (hf j hj).2).2,spread (n:=n) ht h]
  have bound : (range (t+1)).card ≤ L.toFinset.card := by
    apply card_le_card_of_injOn f (fun i hi => List.mem_toFinset.mpr (hf i hi).1)
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j hi hj e h).elim
    · exact h
    exact (sep j i hj hi e.symm h).elim
  rw [card_range] at bound
  have := List.toFinset_card_le L
  omega

theorem twice {t : ℕ} (ht : 3 ≤ t) : (t+1)*2 ≤ 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ];omega

/- Pass from masks to distinct patterns. Deleting the highest letter of a
pattern using the inserted value recovers exactly one old pattern. -/
theorem gain {F : List ℕ → List ℕ}
    (hf : ∀ u v, F u = F v ↔ SamePattern u v)
    (model : ∀ u : List ℕ, u.Nodup → patternDensity u = (u.sublists.toFinset.image F).card)
    {n : ℕ} (hn : 1 ≤ n) {a b : List ℕ} (eq : row n = a ++ b) :
    2*patternDensity (row n) ≤ patternDensity (row (n+1)) +
      ((a++b).sublists.toFinset.image F ∩
        (a.sublists.toFinset ×ˢ b.sublists.toFinset).image
          (fun w => F (w.1 ++ (n+1) :: w.2))).card := by
  classical
  let S := a.sublists.toFinset ×ˢ b.sublists.toFinset
  let A := (a++b).sublists.toFinset.image F
  let B := S.image (fun w => F (w.1 ++ (n+1) :: w.2))
  have hp := row_perm n
  rw [eq] at hp
  have hm : ∀ z ∈ a ++ b, z < n+1 := fun z hz => Nat.lt_succ_of_le (hp.2.2 z hz).2
  have ht : (a ++ (n+1) :: b).Nodup := by
    apply (List.perm_middle (a:=n+1) (l₁:=a) (l₂:=b)).nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl _) (hm _ h),hp.2.1⟩
  have rep (x : List ℕ) (hx : x ∈ A) :
      ∃ u ∈ S, F (u.1++u.2) = x := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨l,r,rfl,hl,hr⟩ := List.sublist_append_iff.mp
      (List.mem_sublists.mp (List.mem_toFinset.mp hw))
    exact ⟨(l,r),mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hl),
      List.mem_toFinset.mpr (List.mem_sublists.mpr hr)⟩,rfl⟩
  choose u hu he using rep
  have lt (x : List ℕ) (h : x ∈ A) :
      ∀ z ∈ (u x h).1 ++ (u x h).2, z < n+1 := by
    obtain ⟨hl,hr⟩ := mem_product.mp (hu x h)
    have hl' := List.mem_sublists.mp (List.mem_toFinset.mp hl)
    have hr' := List.mem_sublists.mp (List.mem_toFinset.mp hr)
    exact fun z hz => hm _ ((hl'.append hr').subset hz)
  have hc : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun x => if h : x ∈ A then
      F ((u x h).1 ++ (n+1) :: (u x h).2) else [])
    · intro x hx
      change x ∈ A at hx
      simp only [dif_pos hx]
      exact mem_image_of_mem _ (hu x hx)
    intro x hx y hy e
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [dif_pos hx,dif_pos hy] at e
    have h := (peak_iff (lt _ hx) (lt _ hy) ((hf _ _).mp e)).1
    exact (he x hx).symm.trans (((hf _ _).mpr h).trans (he y hy))
  have sub : A ∪ B ⊆ (a ++ (n+1) :: b).sublists.toFinset.image F := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_sublists.mpr
        ((List.mem_sublists.mp (List.mem_toFinset.mp hw)).trans
        ((List.Sublist.refl _).middle _))))
    obtain ⟨⟨l,r⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hr⟩ := mem_product.mp hh
    have hl' := List.mem_sublists.mp (List.mem_toFinset.mp hl)
    have hr' := List.mem_sublists.mp (List.mem_toFinset.mp hr)
    exact mem_image_of_mem _ (List.mem_toFinset.mpr
      (List.mem_sublists.mpr (hl'.append (hr'.cons_cons (n+1)))))
  have hh := lower hn eq
  rw [model _ ht] at hh
  rw [eq,model _ hp.2.1]
  change 2*A.card ≤ _ + (A ∩ B).card
  have := (card_le_card sub).trans hh
  have := card_union_add_card_inter A B
  omega

/- For each high label choose its left and right intervals in the whole
old row. Keeping larger letters available here is a relaxation. -/
set_option maxHeartbeats 1200000 in
theorem pay {F : List ℕ → List ℕ}
    (hf : ∀ u v, F u = F v ↔ SamePattern u v)
    {n t : ℕ} (ht : 3 ≤ t) (hn : 16*t^3 ≤ n) {p : List ℕ} (hp : IsPermOf n p) :
    ∃ a b, p = a ++ b ∧
      2^t * ((a++b).sublists.toFinset.image F ∩
        (a.sublists.toFinset ×ˢ b.sublists.toFinset).image
          (fun w => F (w.1 ++ (n+1) :: w.2))).card ≤ 2*2^n := by
  classical
  let X := (p.filter (fun z => decide (n-t < z))).toFinset
  have xar : X ⊆ Icc (n-t+1) n := by
    intro x hx
    obtain ⟨h,e⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact mem_Icc.mpr ⟨of_decide_eq_true e,(hp.2.2 _ h).2⟩
  have hx : X.card ≤ t := (card_le_card xar).trans (by rw [Nat.card_Icc];omega)
  let L := fun x => p.take (p.idxOf x)
  let R := fun x => p.drop (p.idxOf x+1)
  let mu := fun x => ((L x).length - (R x).length : ℝ)
  let C := (X.image mu).toList
  have hlen : C.length ≤ t := by simpa only [C,length_toList] using
    (show (X.image mu).card ≤ t from card_image_le.trans hx)
  obtain ⟨g,hg,far⟩ := grid (n:=n) (by omega) C hlen
  let a := p.take g
  let b := p.drop g
  have eq : p = a++b := (List.take_append_drop _ _).symm
  have ha : a.length = g := by simp [a,hp.1,hg]
  have hb : b.length = n-g := by simp [b,hp.1]
  let W := fun (i j : ℕ) => decide (|2*(i:ℝ)-2*j-(2*(g:ℝ)-n)| < ((n:ℝ)/t-1)/2)
  let young := (a.sublists.toFinset ×ˢ b.sublists.toFinset).filter
    fun w => !(W w.1.length w.2.length)
  let groups := fun x => ((L x).sublists.toFinset ×ˢ (R x).sublists.toFinset).filter
    fun w => W w.1.length w.2.length
  let high := fun x => (groups x).image (fun w => F (w.1 ++ x :: w.2))
  let low := p.filter (fun z => decide (z ≤ n-t))
  let A := low.sublists.toFinset.image F
  let B := X.biUnion high
  let E := young.image (fun w => F (w.1 ++ (n+1) :: w.2))
  have hE : 4^t*E.card ≤ 2*2^n := by
    apply (Nat.mul_le_mul_left _ card_image_le).trans
    apply masks ht hn a b (by omega) (fun i j => !(W i j))
    intro i j h
    have hh : (a.length:ℝ)-b.length = 2*(g:ℝ)-n := by rw [ha,hb,Nat.cast_sub hg];ring
    rw [hh]
    simpa [W] using h
  have per (x : ℕ) (h : x ∈ X) : 4^t*(high x).card ≤ 2*2^n := by
    have h₀ : (L x).length+(R x).length ≤ n := by
      simp only [L,R,List.length_take,List.length_drop,hp.1]
      omega
    apply (Nat.mul_le_mul_left _ card_image_le).trans
    apply masks ht hn _ _ h₀ W
    intro i j hw
    have mid := abs_lt.mp (of_decide_eq_true hw :
      |2*(i:ℝ)-2*j-(2*(g:ℝ)-n)| < ((n:ℝ)/t-1)/2)
    have dist := far (mu x) (mem_toList.mpr (mem_image_of_mem _ h))
    unfold mu at dist
    by_contra! hbad
    have inside := abs_lt.mp hbad
    rcases le_abs.mp dist with d|d <;> linarith
  have hB : 4^t*B.card ≤ t*(2*2^n) := by
    apply (Nat.mul_le_mul_left _ (card_biUnion_le)).trans
    rw [mul_sum]
    apply (sum_le_sum per).trans
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hx
  have hA : 2^t*A.card ≤ 2^n := by
    have hlen' : low.length ≤ n-t := by
      rw [← List.toFinset_card_of_nodup (hp.2.1.filter _)]
      have sub : low.toFinset ⊆ Icc 1 (n-t) := by
        intro z hz
        obtain ⟨h,e⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
        exact mem_Icc.mpr ⟨(hp.2.2 _ h).1,of_decide_eq_true e⟩
      exact (card_le_card sub).trans (by rw [Nat.card_Icc];omega)
    have tn : t ≤ n := by have := Nat.le_self_pow (by decide : 3 ≠ 0) t;omega
    apply (Nat.mul_le_mul_left _ (card_image_le.trans (List.toFinset_card_le _))).trans
    rw [List.length_sublists,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨a,b,eq,?_⟩
  have sub : (a++b).sublists.toFinset.image F ∩
      (a.sublists.toFinset ×ˢ b.sublists.toFinset).image
        (fun w => F (w.1 ++ (n+1) :: w.2)) ⊆ A ∪ (B ∪ E) := by
    intro z hz
    obtain ⟨ho,hy⟩ := mem_inter.mp hz
    rw [← eq] at ho
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ho
    obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.mp hy
    by_cases hw : W u.length v.length = true
    · obtain ⟨hu,hv⟩ := mem_product.mp huv
      have h₁ := List.mem_sublists.mp (List.mem_toFinset.mp hu)
      have h₂ := List.mem_sublists.mp (List.mem_toFinset.mp hv)
      have hs := List.mem_sublists.mp (List.mem_toFinset.mp hq)
      have hm : ∀ y ∈ p, y < n+1 := fun y hy => Nat.lt_succ_of_le (hp.2.2 y hy).2
      have h₃ : ∀ y ∈ u ++ v, y < n+1 := by
        rw [eq] at hm
        exact fun y hy => hm _ ((h₁.append h₂).subset hy)
      obtain ⟨x,l,r,rfl,lt,hl,hr⟩ := peak_info hf (hp.2.1.sublist hs)
        (fun z h => hm z (hs.subset h)) h₃ he.symm
      by_cases hi : n-t < x
      · have xm : x ∈ X := List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨hs.subset (by simp),decide_eq_true hi⟩)
        obtain ⟨s,w,ep,ls,rw'⟩ := locate hs
        have nd := hp.2.1
        rw [ep] at nd
        have nx : x ∉ s := fun h => (List.nodup_middle.mp nd).notMem (by simp [h])
        have left : L x = s := by simp [L,ep,List.idxOf_append_of_notMem nx]
        have right : R x = w := by simp [R,ep,List.idxOf_append_of_notMem nx]
        apply mem_union_right
        apply mem_union_left
        apply mem_biUnion.mpr
        refine ⟨x,xm,mem_image.mpr ⟨(l,r),mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
        · rw [left,right]
          exact mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr ls),
            List.mem_toFinset.mpr (List.mem_sublists.mpr rw')⟩
        · change W l.length r.length = true
          rwa [hl,hr]
      · apply mem_union_left
        apply mem_image_of_mem
        apply List.mem_toFinset.mpr
        apply List.mem_sublists.mpr
        refine List.sublist_filter_iff.mpr ⟨_,hs,?_⟩
        symm
        apply List.filter_eq_self.mpr
        intro y hy
        have h : y = x ∨ y ∈ l++r := by simp at hy ⊢; tauto
        apply decide_eq_true
        rcases h with e|h
        · omega
        have := lt y h
        omega
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(u,v),mem_filter.mpr ⟨huv,by simp [hw]⟩,he⟩))
  have bc : 2^t*(B ∪ E).card ≤ 2^n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^t by positivity)
    rw [← mul_assoc,← mul_pow,show 2*2=4 by decide]
    have h₁ := Nat.mul_le_mul_left (4^t) (card_union_le B E)
    have h₂ := Nat.mul_le_mul_right (2^n) (twice ht)
    linarith only [hB,hE,h₁,h₂]
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [mul_add]
  omega

theorem drop_bound {n t : ℕ} (ht : 3 ≤ t) (hn : 16*t^3 ≤ n) :
    2^t * (2*patternDensity (row n)) ≤ 2^t * patternDensity (row (n+1)) + 2*2^n := by
  obtain ⟨F,hF,hr,_,model⟩ := pattern_model
  have hf : ∀ u v, F u = F v ↔ SamePattern u v := fun _ _ => ⟨hr,hF⟩
  obtain ⟨a,b,e,h⟩ := pay hf ht hn (row_perm n)
  have h₁ : t ≤ n := by have := Nat.le_self_pow (by decide : 3 ≠ 0) t;omega
  have h₂ := Nat.mul_le_mul_left (2^t) (gain hf model (by omega) e)
  rw [mul_add] at h₂
  exact h₂.trans (Nat.add_le_add_left h _)

/- A uniform estimate over every future time. The raw budget on an interval
of length 16*((t+1)^3-t^3) decreases by one unit at every step. -/
set_option maxHeartbeats 1000000 in
theorem diagonal {s M k : ℕ} (hs : 3 ≤ s) (hM : 16*s^3 ≤ M)
    (margin : 7/8 + 32*(3*(s:ℝ)^2+9*s+13)/2^s <
      (patternDensity (row M):ℝ)/2^M) (hk : M ≤ k) :
    T k (k-2) = k*(k-1)/2 := by
  let rho := fun n : ℕ => (patternDensity (row n):ℝ)/2^n
  let debt := fun t : ℕ => 32*(3*(t:ℝ)^2+9*t+13)/2^t
  let reserve := fun t u : ℕ =>
    (32*(3*(t:ℝ)^2+9*t+13) + 16*(t:ℝ)^3-u) / 2^t
  have step {n t : ℕ} (ht : 3 ≤ t) (hn : 16*t^3 ≤ n) :
      rho n ≤ rho (n+1) + 1/2^t := by
    have h : (2:ℝ)^t * (2*(patternDensity (row n))) ≤ 2^t * (patternDensity (row (n+1))) + 2*2^n := by
      exact_mod_cast drop_bound ht hn
    unfold rho
    rw [pow_succ]
    field_simp
    linarith only [h]

  have boundary (t : ℕ) (u : ℕ) (he : u+1 = 16*(t+1)^3) :
      1/(2:ℝ)^t + reserve (t+1) (u+1) = reserve t u := by
    have hh : (u:ℝ)+1 = 16*(t+1:ℝ)^3 := by exact_mod_cast he
    unfold reserve
    push_cast
    rw [pow_succ (2:ℝ) t]
    field_simp
    linarith only [hh]

  have within (t u : ℕ) : 1/(2:ℝ)^t + reserve t (u+1) = reserve t u := by
    unfold reserve
    push_cast
    ring

  have nonnegative {u t : ℕ} (hu : u < 16*(t+1)^3) : 0 ≤ reserve t u := by
    have h : (u:ℝ) < 16*(t+1:ℝ)^3 := by exact_mod_cast hu
    unfold reserve
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (t:ℝ)]

  have run {t : ℕ} (ht : 3 ≤ t) (c u : ℕ) (hu : 16*t^3 ≤ u) :
      ∃ j : ℕ, 3 ≤ j ∧ 16*j^3 ≤ u ∧ u < 16*(j+1)^3 ∧
        rho (16*t^3+c) + reserve j u ≤ rho (u+c) + debt t := by
    induction u,hu using Nat.le_induction with
    | base =>
      refine ⟨t,ht,le_rfl,by nlinarith [sq_nonneg t],?_⟩
      unfold reserve debt
      push_cast
      simp
    | succ u h ih =>
      obtain ⟨j,hj,hl,hr,bal⟩ := ih
      have h₀ := step (n:=u+c) hj (by omega)
      rw [Nat.succ_add,Nat.succ_eq_add_one (u+c)]
      by_cases he : u+1 = 16*(j+1)^3
      · have h₁ : 16*(j+1)^3 < 16*(j+1+1)^3 := by nlinarith [sq_nonneg j]
        refine ⟨j+1,by omega,he.ge,he ▸ h₁,?_⟩
        linarith only [bal,h₀,boundary j u he]
      refine ⟨j,hj,by omega,by omega,?_⟩
      linarith only [bal,h₀,within j u]

  /- No assumption about any score after N. -/
  have all_future {t N m : ℕ} (ht : 3 ≤ t) (hN : 16*t^3 ≤ N) (hm : N ≤ m) :
      rho N ≤ rho m + debt t := by
    obtain ⟨j,_,_,hr,h⟩ := run ht (N-16*t^3) (m-(N-16*t^3)) (by omega)
    rw [show 16*t^3+(N-16*t^3) = N by omega,
        show m-(N-16*t^3)+(N-16*t^3) = m by omega] at h
    exact (le_add_of_nonneg_right (nonnegative hr)).trans h

  have hs' : 3^3 ≤ s^3 := Nat.pow_le_pow_left hs _
  apply dense (by omega)
  change 7/8 + debt s < rho M at margin
  have h : 7/8 < rho k := by linarith only [all_future hs hM hk,margin]
  unfold rho at h
  rw [lt_div_iff₀ (by positivity)] at h
  have h' : (7:ℝ)*2^k < 8*patternDensity (row k) := by linarith
  exact_mod_cast h'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371823.main := by
  intro init checkpoint n hn
  by_cases h : n < 250000
  · rcases init n hn h with spaced | ⟨t,N,ht,hN,he,margin⟩
    · exact no_loss hn spaced
    exact diagonal (by omega : 3 ≤ t) hN margin he
  obtain ⟨t,N,ht,hN,he,p,hp,margin⟩ := checkpoint
  have h₀ : t ≤ N := by have := Nat.le_self_pow (by decide : 3 ≠ 0) t;omega
  have best := (next_optimal N (by omega)).2 _ hp
  have h₁ : (patternDensity p:ℝ)/2^N ≤ (patternDensity (row N):ℝ)/2^N :=
    div_le_div_of_nonneg_right (by exact_mod_cast best) (by positivity)
  exact diagonal (by omega : 3 ≤ t) hN (margin.trans_le h₁) (by omega)

end OMA.R_oeis_a371823_R3
