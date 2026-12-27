import FormalConjectures.ErdosProblems.«616»

/-!
# An exact tree recurrence for the local transversal bound

The formula uses only the complete r-ary tree. For each height from 1 to r,
compute the following integer. Initially all arcs are available. Give every
nonempty set of internal nodes a quota of 3r−2. For as many rounds as there are arcs,
remove an antichain of arcs with distinct tails (possibly empty). For each set of nodes, clear its quota if the tails
cover it, otherwise decrement its quota by one if a tail meets it. Sum the
results recursively. The terminal value is one if all quotas vanish and
zero otherwise. The answer is the number of heights giving positive results.

The reason for the tree is a game. At each node offer an edge avoiding all
previous choices. A transversal smaller than the depth would run out of
choices on some path. Conversely, in the absence of such a transversal
there is always a legal offer. Occurrences of each vertex form one of the
blocks removed by the recurrence. The quota test distinguishes a common
vertex from a union too large for the local constraint to apply.

This is a finite arithmetic formula, with rapidly growing state space.
It does not require a bound on the number of vertices as input.
-/

namespace OMA.Tree616
open Finset

abbrev Node (r h : ℕ) := Σ i : Fin h, Fin i.val → Fin r
abbrev Arc (r h : ℕ) := Node r h × Fin r

variable {r h : ℕ}

def earlier (u : Node r h) (i : Fin u.1.val) : Arc r h :=
  (⟨⟨i.val, i.isLt.trans u.1.isLt⟩, fun j => u.2 (Fin.castLE i.isLt.le j)⟩, u.2 i)

def freeBlock (B : Finset (Arc r h)) : Prop :=
  (∀ a ∈ B, ∀ b ∈ B, a.1 = b.1 → a.2 = b.2) ∧
  (∀ a ∈ B, ∀ i : Fin a.1.1.val, earlier a.1 i ∉ B)

set_option synthInstance.maxSize 1024 in
instance (B : Finset (Arc r h)) : Decidable (freeBlock B) := by
  unfold freeBlock
  infer_instance

def score (B : Finset (Arc r h)) (S : Finset (Node r h)) : ℕ :=
  if S = ∅ then 0 else if S ⊆ B.image Prod.fst then 3 * r - 2
  else if (S ∩ B.image Prod.fst).Nonempty then 1 else 0

abbrev Quotas (r h : ℕ) := Finset (Node r h) → ℕ

def start (r h : ℕ) : Quotas r h :=
  fun S => if S = ∅ then 0 else 3 * r - 2

def countPaths : ℕ → Finset (Arc r h) → Quotas r h → ℕ
  | 0, A, q => if A = ∅ ∧ ∀ S, q S = 0 then 1 else 0
  | k + 1, A, q =>
    ∑ B ∈ A.powerset.filter freeBlock, countPaths k (A \ B) (fun S => q S - score B S)

def weight (r h : ℕ) : ℕ :=
  countPaths (Fintype.card (Arc r h)) univ (start r h)

def value (r : ℕ) : ℕ :=
  ∑ k ∈ range r, if 0 < weight r (k + 1) then 1 else 0

def Fits {n : ℕ} (D : Fin n → Finset (Arc r h)) (A : Finset (Arc r h))
    (q : Quotas r h) : Prop :=
  (∀ i, freeBlock (D i)) ∧
  (∀ e, (∑ i, if e ∈ D i then 1 else 0 : ℕ) = if e ∈ A then 1 else 0) ∧
  (∀ S, q S ≤ ∑ i, score (D i) S)

lemma step {n : ℕ} (D : Fin (n + 1) → Finset (Arc r h)) (A : Finset (Arc r h))
    (q : Quotas r h) :
    Fits D A q ↔ D 0 ⊆ A ∧ freeBlock (D 0) ∧
      Fits (fun i : Fin n => D i.succ) (A \ D 0) (fun S => q S - score (D 0) S) := by
  unfold Fits
  simp only [Fin.sum_univ_succ, Fin.forall_fin_succ, mem_sdiff]
  constructor
  · rintro ⟨⟨hb, ht⟩, hc, hs⟩
    refine ⟨?_, hb, ht, ?_, fun S => ?_⟩
    · intro e he
      by_contra hn
      simpa [he, hn] using hc e
    · intro e
      specialize hc e
      by_cases hd : e ∈ D 0 <;> by_cases ha : e ∈ A <;>
        simp only [ha, hd, not_true_eq_false, not_false_eq_true, and_true, and_false,
          if_true, if_false] at * <;> omega
    · specialize hs S
      omega
  · rintro ⟨hsub, hb, ht, hc, hs⟩
    refine ⟨⟨hb, ht⟩, ?_, fun S => ?_⟩
    · intro e
      specialize hc e
      by_cases hd : e ∈ D 0
      · simp [hd, hsub hd] at hc ⊢
        exact hc
      · simpa [hd] using hc
    · specialize hs S
      omega

lemma positive_iff (k : ℕ) (A : Finset (Arc r h)) (q : Quotas r h) :
    0 < countPaths k A q ↔ ∃ D : Fin k → Finset (Arc r h), Fits D A q := by
  induction k generalizing A q with
  | zero =>
    simp only [countPaths, Fits, Finset.univ_eq_empty, sum_empty, Nat.le_zero]
    split_ifs with hq
    · obtain ⟨rfl, hq⟩ := hq
      simp [hq]
    · simp only [lt_self_iff_false, false_iff, not_exists]
      rintro D ⟨-, hc, hq'⟩
      exact hq ⟨eq_empty_iff_forall_notMem.mpr (fun e he => by simpa [he] using hc e), hq'⟩
  | succ k ih =>
    rw [countPaths, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨B, hB, hb⟩
      obtain ⟨hd, hf⟩ := mem_filter.mp hB
      obtain ⟨D, hD⟩ := (ih _ _).mp hb
      refine ⟨Fin.cons B D, (step ..).mpr ?_⟩
      simpa using And.intro (mem_powerset.mp hd) (And.intro hf hD)
    · rintro ⟨D, hD⟩
      obtain ⟨hs, hf, ht⟩ := (step ..).mp hD
      exact ⟨D 0, mem_filter.mpr ⟨mem_powerset.mpr hs, hf⟩, (ih _ _).mpr ⟨_, ht⟩⟩

lemma empty_score (S : Finset (Node r h)) : score ∅ S = 0 := by
  by_cases hs : S = ∅ <;> simp [score, hs]

lemma fits_pos {n : ℕ} (D : Fin n → Finset (Arc r h)) {A : Finset (Arc r h)}
    {q : Quotas r h} (hD : Fits D A q) (k : ℕ) (hk : A.card ≤ k) :
    0 < countPaths k A q := by
  induction n generalizing A q k with
  | zero =>
    have ha : A = ∅ := eq_empty_iff_forall_notMem.mpr (fun e he => by
      simpa [he] using hD.2.1 e)
    subst A
    refine (positive_iff ..).mpr ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · simp [freeBlock]
    · simp
    · intro S
      simpa [empty_score] using hD.2.2 S
  | succ n ih =>
    obtain ⟨hs, hf, ht⟩ := (step ..).mp hD
    by_cases hd : (D 0).Nonempty
    · have hlt := (card_lt_card (sdiff_ssubset hs hd)).trans_le hk
      cases k with
      | zero => omega
      | succ k =>
        rw [countPaths]
        exact sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨D 0, mem_filter.mpr ⟨mem_powerset.mpr hs, hf⟩, ih _ ht k (by omega)⟩
    · rw [not_nonempty_iff_eq_empty] at hd
      simp only [hd, sdiff_empty, empty_score, Nat.sub_zero] at ht
      exact ih _ ht k hk

def rowSet {n : ℕ} (D : Fin n → Finset (Arc r h)) (u : Node r h) : Finset (Fin n) :=
  univ.filter (fun i => u ∈ (D i).image Prod.fst)

lemma mem_row {n : ℕ} {D : Fin n → Finset (Arc r h)} {u : Node r h} {i : Fin n} :
    i ∈ rowSet D u ↔ ∃ j : Fin r, (u,j) ∈ D i := by
  simp [rowSet]

def Local {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 3 * r - 3 →
    (H.hypergraphInduce S : Set (Finset (Fin n))).HasFiniteTransversal 1

lemma score_sum {n : ℕ} (D : Fin n → Finset (Arc r h)) (S : Finset (Node r h))
    (hs : S ≠ ∅) (hn : ¬ ∃ i, ∀ u ∈ S, i ∈ rowSet D u) :
    ∑ i, score (D i) S = (S.biUnion (rowSet D)).card := by
  have eq : S.biUnion (rowSet D) = univ.filter (fun i => i ∈ S.biUnion (rowSet D)) := by ext; simp
  conv_rhs => rw [eq, card_filter]
  refine sum_congr rfl fun i _ => ?_
  have ht : ¬ S ⊆ (D i).image Prod.fst := fun hsub =>
    hn ⟨i, fun u hu => mem_filter.mpr ⟨mem_univ _, hsub hu⟩⟩
  have hiff : (S ∩ (D i).image Prod.fst).Nonempty ↔ i ∈ S.biUnion (rowSet D) := by
    simp [Finset.Nonempty, rowSet]
  simp only [score, if_neg hs, if_neg ht, hiff]


lemma local_iff {n : ℕ} (hr : 3 ≤ r) (D : Fin n → Finset (Arc r h)) :
    Local r (univ.image (rowSet D)) ↔ ∀ S, start r h S ≤ ∑ i, score (D i) S := by
  constructor
  · intro hl S
    by_cases hs : S = ∅
    · simp [start, hs]
    rw [start, if_neg hs]
    by_cases ha : ∃ i, ∀ u ∈ S, i ∈ rowSet D u
    · obtain ⟨i, hi⟩ := ha
      have ht : S ⊆ (D i).image Prod.fst := fun u hu => (mem_filter.mp (hi u hu)).2
      exact le_trans (by simp [score, hs, ht] : 3 * r - 2 ≤ score (D i) S)
        (single_le_sum (f := fun i => score (D i) S) (fun _ _ => Nat.zero_le _) (mem_univ i))
    rw [score_sum D S hs ha]
    by_contra! hlt
    obtain ⟨T, hT, ht⟩ := hl (S.biUnion (rowSet D)) (by omega)
    have hp (u) (hu : u ∈ S) : ∃ x ∈ T, x ∈ rowSet D u :=
      ht _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ u),
        fun _ hx => mem_biUnion.mpr ⟨u, hu, hx⟩⟩)
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hs
    obtain ⟨x, hx, -⟩ := hp u hu
    refine ha ⟨x, fun v hv => ?_⟩
    obtain ⟨y, hy, hyv⟩ := hp v hv
    exact card_le_one.mp hT y hy x hx ▸ hyv
  · intro hb T ht
    let S := univ.filter (fun u => rowSet D u ⊆ T)
    have he (e) (he : e ∈ (univ.image (rowSet D)).hypergraphInduce T) :
        ∃ u ∈ S, rowSet D u = e := by
      obtain ⟨hm, hsub⟩ := mem_filter.mp he
      obtain ⟨u, -, rfl⟩ := mem_image.mp hm
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, hsub⟩, rfl⟩
    by_cases hs : S = ∅
    · refine ⟨∅, by simp, fun e hmem => ?_⟩
      obtain ⟨u, hu, -⟩ := he e hmem
      simp [hs] at hu
    by_cases ha : ∃ i, ∀ u ∈ S, i ∈ rowSet D u
    · obtain ⟨i, hi⟩ := ha
      refine ⟨{i}, by simp, fun e hmem => ?_⟩
      obtain ⟨u, hu, rfl⟩ := he e hmem
      exact ⟨i, by simp, hi u hu⟩
    have hsum := hb S
    rw [start, if_neg hs, score_sum D S hs ha] at hsum
    have hsub : S.biUnion (rowSet D) ⊆ T :=
      biUnion_subset.mpr fun u hu => (mem_filter.mp hu).2
    have := card_le_card hsub
    omega

def Legal {n : ℕ} (c : Arc r h → Fin n) : Prop :=
  (∀ u, Function.Injective (fun j => c (u, j))) ∧
  (∀ u j i, c (earlier u i) ≠ c (u, j))

def offer {n : ℕ} (c : Arc r h → Fin n) (u : Node r h) : Finset (Fin n) :=
  univ.image (fun j => c (u,j))

lemma positive_of_label {n : ℕ} (hr : 3 ≤ r) (c : Arc r h → Fin n)
    (hc : Legal c) (hl : Local r (univ.image (offer c))) : 0 < weight r h := by
  let D := fun i => univ.filter (fun a => c a = i)
  have hd (a : Arc r h) (i : Fin n) : a ∈ D i ↔ c a = i := by simp [D]
  have he : rowSet D = offer c := by
    ext u i
    simp [mem_row, offer, hd]
  refine fits_pos D (A := univ) (q := start r h) ⟨?_, ?_, ?_⟩ _ (by simp)
  · intro i
    constructor
    · rintro ⟨u, j⟩ hj ⟨v, k⟩ hk huv
      change u = v at huv
      subst v
      exact hc.1 u ((hd _ i |>.mp hj).trans (hd _ i |>.mp hk).symm)
    · rintro ⟨u,j⟩ hj l hm
      exact hc.2 u j l ((hd _ i |>.mp hm).trans (hd _ i |>.mp hj).symm)
  · intro e
    simp [hd]
  · exact (local_iff hr D).mp (he.symm ▸ hl)

lemma label_of_positive (hr : 3 ≤ r) (hw : 0 < weight r h) :
    ∃ n, ∃ c : Arc r h → Fin n, Legal c ∧ Local r (univ.image (offer c)) := by
  obtain ⟨D, hf, hc, hs⟩ := (positive_iff ..).mp hw
  have hone (e : Arc r h) : ∃ i, (univ.filter fun j => e ∈ D j) = {i} := by
    apply card_eq_one.mp
    rw [card_filter, hc, if_pos (mem_univ e)]
  choose c he using hone
  have hd (e : Arc r h) (i) : e ∈ D i ↔ i = c e := by
    have := congrArg (fun s => i ∈ s) (he e)
    simpa using this
  have heq : rowSet D = offer c := by
    ext u i
    simp [mem_row, offer, hd, eq_comm]
  refine ⟨_, c, ⟨?_, ?_⟩, heq ▸ (local_iff hr D).mpr hs⟩
  · intro u j k hejk
    exact (hf (c (u,j))).1 (u,j) ((hd ..).mpr rfl) (u,k) ((hd ..).mpr hejk) rfl
  · intro u j i hei
    exact (hf (c (u,j))).2 (u,j) ((hd ..).mpr rfl) i ((hd ..).mpr hei.symm)

/-- Construct an offer at a node by responding to the choices on its path. -/
def play {n : ℕ} (reply : Finset (Fin n) → Fin r → Fin n)
    (u : Node r h) : Fin r → Fin n :=
  reply (univ.image fun i : Fin u.1.val => play reply (earlier u i).1 (earlier u i).2)
termination_by u.1.val
decreasing_by exact i.isLt

def picked {r h : ℕ} (select : Node r h → Fin r) (i : Fin h) : Fin r :=
  select ⟨i, fun j => picked select (Fin.castLE i.isLt.le j)⟩
termination_by i.val
decreasing_by exact j.isLt

def visit (select : Node r h → Fin r) (i : Fin h) : Node r h :=
  ⟨i, fun j => picked select (Fin.castLE i.isLt.le j)⟩

lemma earlier_visit (select : Node r h → Fin r) {i j : Fin h} (hij : i < j) :
    earlier (visit select j) (⟨i.val, hij⟩ : Fin j.val) =
      (visit select i, select (visit select i)) := by
  change (visit select i, picked select i) = _
  rw [picked]
  rfl

lemma path_bound {n : ℕ} (c : Arc r h → Fin n) (hc : Legal c) (k : ℕ)
    (ht : (univ.image (offer c) : Set (Finset (Fin n))).HasFiniteTransversal k) : h ≤ k := by
  obtain ⟨S, hs, hit⟩ := ht
  have chooseArc (u : Node r h) : ∃ j, c (u,j) ∈ S := by
    obtain ⟨x, hx, hmem⟩ := hit _ (mem_image_of_mem (offer c) (mem_univ u))
    obtain ⟨j, -, rfl⟩ := mem_image.mp hmem
    exact ⟨j, hx⟩
  choose select hselect using chooseArc
  let f (i : Fin h) := c (visit select i, select (visit select i))
  have hne {i j : Fin h} (hij : i < j) : f i ≠ f j := by
    have hn := hc.2 (visit select j) (select (visit select j)) (⟨i.val,hij⟩ : Fin j.val)
    rwa [earlier_visit select hij] at hn
  have hinj : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt (fun h => hne h he.symm)) (le_of_not_gt (fun h => hne h he))
  have hsub : univ.image f ⊆ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact hselect _
  have H := (card_le_card hsub).trans hs
  rwa [card_image_of_injective _ hinj, card_fin] at H

def Bound (r k : ℕ) : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))), H.IsUniform r → Local r H →
    (H : Set (Finset (Fin n))).HasFiniteTransversal k

lemma weight_iff (hr : 3 ≤ r) (k : ℕ) : 0 < weight r (k + 1) ↔ ¬ Bound r k := by
  constructor
  · intro hw hb
    obtain ⟨n, c, hc, hl⟩ := label_of_positive hr hw
    have hu : (univ.image (offer c)).IsUniform r := by
      intro e he
      obtain ⟨u, -, rfl⟩ := mem_image.mp he
      rw [offer, card_image_of_injective _ (hc.1 u), card_fin]
    exact Nat.not_succ_le_self k (path_bound c hc k (hb n _ hu hl))
  · intro hb
    unfold Bound at hb
    push Not at hb
    obtain ⟨n, H, hu, hl, bad⟩ := hb
    have existsReply (T : Finset (Fin n)) : ∃ f : Fin r → Fin n,
        Function.Injective f ∧ univ.image f ∈ H ∧
        ∀ j, f j ∉ (if T.card ≤ k then T else ∅) := by
      have hmiss : ∃ e ∈ H, ∀ x ∈ (if T.card ≤ k then T else ∅), x ∉ e := by
        by_contra! hall
        exact bad ⟨_, by split <;> simp_all, hall⟩
      obtain ⟨e, he, hm⟩ := hmiss
      let g := (e.equivFinOfCardEq (hu e he)).symm
      let f : Fin r → Fin n := fun j => g j
      refine ⟨f, fun i j h => g.injective (Subtype.ext h), ?_, ?_⟩
      · have hEq : univ.image f = e := by
          apply eq_of_subset_of_card_le
          · intro x hx
            obtain ⟨i, -, rfl⟩ := mem_image.mp hx
            exact (g i).2
          · rw [card_image_of_injective _ (show Function.Injective f from
              fun _ _ heq => g.injective (Subtype.ext heq)), card_fin, hu e he]
        exact hEq.symm ▸ he
      · exact fun j hj => hm _ hj (g j).2
    choose reply hrp using existsReply
    let c : Arc r (k+1) → Fin n := fun a => play reply a.1 a.2
    let prev (u : Node r (k+1)) := univ.image fun i => c (earlier u i)
    have spec (u : Node r (k+1)) : Function.Injective (fun j => c (u,j)) ∧
        offer c u ∈ H ∧ ∀ j, c (u,j) ∉ prev u := by
      have hcard : (prev u).card ≤ k :=
        card_image_le.trans (by rw [card_fin]; exact Nat.le_of_lt_succ u.1.isLt)
      have he : (fun j => c (u,j)) = reply (prev u) := by
        change play reply u = _
        rw [play]
      have ht := hrp (prev u)
      rw [← he, if_pos hcard] at ht
      exact ht
    apply positive_of_label hr c
    · refine ⟨fun u => (spec u).1, fun u j i he => (spec u).2.2 j ?_⟩
      exact mem_image.mpr ⟨i, mem_univ _, he⟩
    · intro S hs
      obtain ⟨T, ht, hit⟩ := hl S hs
      refine ⟨T, ht, fun e he => hit e ?_⟩
      obtain ⟨hmem, hsub⟩ := mem_filter.mp he
      obtain ⟨u, -, rfl⟩ := mem_image.mp hmem
      exact mem_filter.mpr ⟨(spec u).2.1, hsub⟩

lemma finite_bound (hr : 3 ≤ r) : Bound r r := by
  intro n H hu hl
  by_cases hn : H.Nonempty
  · obtain ⟨e, he⟩ := hn
    refine ⟨e, (hu _ he).le, fun f hf => ?_⟩
    have hc := card_union_le e f
    rw [hu e he, hu f hf] at hc
    obtain ⟨S, hs, hit⟩ := hl (e ∪ f) (by omega)
    obtain ⟨x, hx, hxe⟩ := hit e (mem_filter.mpr ⟨he, subset_union_left⟩)
    obtain ⟨y, hy, hyf⟩ := hit f (mem_filter.mpr ⟨hf, subset_union_right⟩)
    exact ⟨x, hxe, card_le_one.mp hs y hy x hx ▸ hyf⟩
  · rw [not_nonempty_iff_eq_empty] at hn
    exact ⟨∅, by simp, by simp [hn]⟩

lemma value_eq (hr : 3 ≤ r) :
    Hypergraph.localTransversalBound r (3 * r - 3) 1 = (value r : ℕ∞) := by
  classical
  have hf : ∃ k, Bound r k := ⟨r, finite_bound hr⟩
  let m := Nat.find hf
  have hm : Bound r m := Nat.find_spec hf
  have hmr : m ≤ r := Nat.find_min' hf (finite_bound hr)
  have iff (k : ℕ) : 0 < weight r (k+1) ↔ k < m := by
    rw [weight_iff hr]
    refine ⟨fun hn => lt_of_not_ge fun hle => hn ?_, fun hk => Nat.find_min hf hk⟩
    intro n H hu hl
    obtain ⟨S, hs, h⟩ := hm n H hu hl
    exact ⟨S, hs.trans hle, h⟩
  have hv : value r = m := by
    unfold value
    simp only [iff]
    rw [sum_boole]
    have he : (range r).filter (fun k => k < m) = range m := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    simp [he]
  rw [hv]
  unfold Hypergraph.localTransversalBound
  apply le_antisymm
  · exact iInf_le_of_le m (iInf_le_of_le hm le_rfl)
  · exact le_iInf fun k => le_iInf fun hk => Nat.cast_le.mpr (Nat.find_min' hf hk)

end OMA.Tree616

def OMA.answer (r : ℕ) : ℕ∞ := OMA.Tree616.value r

theorem OMA.solution : Erdos616.erdos_616.answer = OMA.answer → type_of% @Erdos616.erdos_616 := by
  intro ha
  rw [ha]
  exact fun _ hr => OMA.Tree616.value_eq hr
