import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H3.R1.H4` (`TailClosure555`)

Pure algebraic closed-form closure of Even `H4` (`1 <= d <= 7`) for all `m >= 555` to infinity,
given the 5 modular engines:
* `CycleBounds` (`H4.R1.H3.R1.H1`)
* `KneserBounds` (`H4.R1.H3.R1.H2`)
* `Top2CoreEngine` (`H4.R1.H3.R1.H3`)
* `BipGHLM` (`H4.R1.H1`)
* `JacksonVZ` (`H4.R1.H2`)
-/

section

open SimpleGraph Finset
open scoped Classical

namespace Erdos556EvenH4H3H4

/-! ### Part 1: Basic Bipartite Cycle Packing / Unpacking and Edge Partition Helpers -/

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x y : Fin n)
    (h : (y - x).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact eq_add_of_sub_eq' h1

/-- Build `cycleGraph (2 * k) ⊑ G` from a `2 * k`-sequence of distinct vertices with cyclic edges. -/
private lemma cycleGraph_of_seq {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1))) :
    cycleGraph (2 * k) ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) v u h
    rw [hu]; exact (hstep v).symm
  · have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) u v h
    rw [hv]; exact hstep u

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-- Unpack `cycleGraph (2 * L) ⊑ G` for bipartite `G` into alternating injective maps
`x : Fin L -> Fin a` and `y : Fin L -> Fin b`. -/
private lemma unpack_bipCycle {a b L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hcyc : cycleGraph (2 * L) ⊑ G) :
    ∃ (x : Fin L → Fin a) (y : Fin L → Fin b),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i : Fin L, G.Adj (Sum.inl (x i)) (Sum.inr (y i))) ∧
      (∀ i : Fin L, G.Adj (Sum.inr (y i)) (Sum.inl (x (i + 1)))) := by
  letI : NeZero (2 * L) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  obtain ⟨copy⟩ := hcyc
  have hstep0 : ∀ t : Fin (2 * L), G.Adj (copy t) (copy (t + 1)) := by
    intro t
    apply copy.toHom.map_rel
    rw [SimpleGraph.cycleGraph_adj']
    right
    have : t + 1 - t = 1 := by abel
    rw [this, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * L)]
  have hshift : ∃ f : Fin (2 * L) → Fin a ⊕ Fin b,
      Function.Injective f ∧ (∀ t : Fin (2 * L), G.Adj (f t) (f (t + 1))) ∧ (f 0).isLeft := by
    by_cases h0 : (copy 0).isLeft
    · exact ⟨copy, copy.injective, hstep0, h0⟩
    · refine ⟨fun t => copy (t + 1), ?_, ?_, ?_⟩
      · intro u v huv; exact add_right_cancel (copy.injective huv)
      · intro t; exact hstep0 (t + 1)
      · have hadj := hstep0 0
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact (h0 hl).elim
        · simpa using hr
  obtain ⟨f, hfinj, hfstep, hf0⟩ := hshift
  have hpar : ∀ k : ℕ, (hk : k < 2 * L) →
      (k % 2 = 0 → (f ⟨k, hk⟩).isLeft) ∧ (k % 2 = 1 → (f ⟨k, hk⟩).isRight) := by
    intro k
    induction k with
    | zero => intro hk; refine ⟨fun _ => hf0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hk' : k < 2 * L := by omega
      have hprev := ih hk'
      have hsucc : (⟨k, hk'⟩ : Fin (2 * L)) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]; simp [hk]
      have hadj := hfstep ⟨k, hk'⟩
      rw [hsucc] at hadj
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hr : (f ⟨k, hk'⟩).isRight := hprev.2 (by omega)
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
        · exact hl
      · have hl : (f ⟨k, hk'⟩).isLeft := hprev.1 (by omega)
        rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact hr
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
  have hx_ex : ∀ i : Fin L, ∃ a₀ : Fin a, f ⟨2 * i.val, by omega⟩ = Sum.inl a₀ := by
    intro i; have hl := (hpar (2 * i.val) (by omega)).1 (by omega)
    cases hfv : f ⟨2 * i.val, by omega⟩ with
    | inl a₀ => exact ⟨a₀, rfl⟩
    | inr b₀ => simp [hfv] at hl
  have hy_ex : ∀ i : Fin L, ∃ b₀ : Fin b, f ⟨2 * i.val + 1, by omega⟩ = Sum.inr b₀ := by
    intro i; have hr := (hpar (2 * i.val + 1) (by omega)).2 (by omega)
    cases hfv : f ⟨2 * i.val + 1, by omega⟩ with
    | inl a₀ => simp [hfv] at hr
    | inr b₀ => exact ⟨b₀, rfl⟩
  let x : Fin L → Fin a := fun i => Classical.choose (hx_ex i)
  let y : Fin L → Fin b := fun i => Classical.choose (hy_ex i)
  have hx_eq : ∀ i : Fin L, f ⟨2 * i.val, by omega⟩ = Sum.inl (x i) :=
    fun i => Classical.choose_spec (hx_ex i)
  have hy_eq : ∀ i : Fin L, f ⟨2 * i.val + 1, by omega⟩ = Sum.inr (y i) :=
    fun i => Classical.choose_spec (hy_ex i)
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : f ⟨2 * i.val, by omega⟩ = f ⟨2 * j.val, by omega⟩ := by rw [hx_eq i, hx_eq j, hij]
    have h2 : 2 * i.val = 2 * j.val := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i j hij
    have h1 : f ⟨2 * i.val + 1, by omega⟩ = f ⟨2 * j.val + 1, by omega⟩ := by
      rw [hy_eq i, hy_eq j, hij]
    have h2 : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i
    have hadj := hfstep ⟨2 * i.val, by omega⟩
    have hsucc : (⟨2 * i.val, by omega⟩ : Fin (2 * L)) + 1 = ⟨2 * i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]
      have hlt : 2 * i.val + 1 < 2 * L := by omega
      simp [hlt]
    rw [hsucc, hx_eq i, hy_eq i] at hadj; exact hadj
  · intro i
    have hi1 : (i + 1).val < L := (i + 1).isLt
    have hadj := hfstep ⟨2 * i.val + 1, by omega⟩
    have hsucc : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * L)) + 1 =
        ⟨2 * (i + 1).val, by omega⟩ := by
      apply Fin.ext; dsimp only
      rw [fin_val_add_one (by omega : 2 ≤ 2 * L), fin_val_add_one hL]
      dsimp only; split_ifs <;> omega
    rw [hsucc, hy_eq i, hx_eq (i + 1)] at hadj; exact hadj

/-- Pull a bipartite graph back along injective maps `fL : Fin a' -> Fin a` and `fR : Fin b' -> Fin b`. -/
private def pullbackBip {a b a' b' : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    SimpleGraph (Fin a' ⊕ Fin b') :=
  { Adj := fun u v => match u, v with
      | Sum.inl x, Sum.inl y => G.Adj (Sum.inl (fL x)) (Sum.inl (fL y))
      | Sum.inl x, Sum.inr y => G.Adj (Sum.inl (fL x)) (Sum.inr (fR y))
      | Sum.inr x, Sum.inl y => G.Adj (Sum.inr (fR x)) (Sum.inl (fL y))
      | Sum.inr x, Sum.inr y => G.Adj (Sum.inr (fR x)) (Sum.inr (fR y))
    symm := ⟨fun u v h => by cases u <;> cases v <;> exact h.symm⟩
    loopless := ⟨fun u h => by cases u <;> exact h.ne rfl⟩ }

private lemma pullbackBip_isBip {a b a' b' : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    ∀ u v, (pullbackBip G fL fR hfL hfR).Adj u v →
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  intro u v huv; cases u <;> cases v <;> exact hbip _ _ huv

private lemma pullbackBip_copy {a b a' b' : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    pullbackBip G fL fR hfL hfR ⊑ G := by
  refine ⟨⟨⟨Sum.map fL fR, fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
  intro u v huv; cases u <;> cases v <;> dsimp only [Sum.map] at huv
  · exact congrArg Sum.inl (hfL (Sum.inl.inj huv))
  · cases huv
  · cases huv
  · exact congrArg Sum.inr (hfR (Sum.inr.inj huv))

/-- A bipartite graph `B` with a vertex-disjoint extracted cycle `C` of length `2 * (m + d)`. -/
private structure CycleObj {a b : ℕ} (B : SimpleGraph (Fin a ⊕ Fin b)) (m d : ℕ) where
  x : Fin (m + d) → Fin a
  y : Fin (m + d) → Fin b
  hx : Function.Injective x
  hy : Function.Injective y
  hxy : ∀ i : Fin (m + d), B.Adj (Sum.inl (x i)) (Sum.inr (y i))
  hyx : ∀ i : Fin (m + d), B.Adj (Sum.inr (y i))
    (Sum.inl (x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩))

private def CycleObj.leftSet {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycleObj B m d) : Finset (Fin a) := Finset.univ.image C.x

private def CycleObj.rightSet {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycleObj B m d) : Finset (Fin b) := Finset.univ.image C.y

private lemma CycleObj.leftSet_card {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycleObj B m d) : C.leftSet.card = m + d := by
  rw [CycleObj.leftSet, Finset.card_image_of_injective _ C.hx, Finset.card_fin]

private lemma CycleObj.rightSet_card {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycleObj B m d) : C.rightSet.card = m + d := by
  rw [CycleObj.rightSet, Finset.card_image_of_injective _ C.hy, Finset.card_fin]

private def zFin {L : ℕ} [NeZero L] (z : ZMod L) : Fin L := ⟨z.val, ZMod.val_lt z⟩

private lemma zFin_injective {L : ℕ} [NeZero L] : Function.Injective (@zFin L _) :=
  fun _ _ h => ZMod.val_injective L (congrArg Fin.val h)

/-- Attachment index set in `ZMod (m + d)` of a vertex `v` onto cycle `C`.
If `v = inl u`, these are indices `j` where `B.Adj (inl u) (inr (C.y (zFin j)))`.
If `v = inr w`, these are indices `i` where `B.Adj (inl (C.x (zFin i))) (inr w)`. -/
private noncomputable def attachSet {a b m d : ℕ} [NeZero (m + d)]
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d) (v : Fin a ⊕ Fin b) :
    Finset (ZMod (m + d)) :=
  match v with
  | Sum.inl u => Finset.univ.filter fun j : ZMod (m + d) => B.Adj (Sum.inl u) (Sum.inr (C.y (zFin j)))
  | Sum.inr w => Finset.univ.filter fun i : ZMod (m + d) => B.Adj (Sum.inl (C.x (zFin i))) (Sum.inr w)

private def inCycle {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycleObj B m d) (v : Fin a ⊕ Fin b) : Prop :=
  match v with
  | Sum.inl u => u ∈ C.leftSet
  | Sum.inr w => w ∈ C.rightSet

/-! ### Part 2: Cycle-Attachment Exclusions, Walk+Arc `C_{2m}` Builder, and Two-Cycle Pigeonhole -/

/-- An external vertex `v` disjoint from `C` cannot have two neighbors on `C` at circular step
`t ∈ [2, d + 1]` if the ambient graph containing `C ∪ {v}` has no `C_{2k}` for `m <= k < m + d`. -/
private lemma attachSet_forb_step {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inCycle C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inCycle C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attachSet C v, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
      (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) ∉ attachSet C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x hx t ht2 htd hx2
  let k := L - t + 1
  have hk_ge : m ≤ k := by omega
  have hk_lt : k < L := by omega
  have hk2 : 2 ≤ k := by omega
  let S : Set (Fin a ⊕ Fin b) := {z | inCycle C z ∨ z = v}
  have hmemC_x : ∀ i : Fin L, Sum.inl (C.x i) ∈ S := fun i => Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hmemC_y : ∀ i : Fin L, Sum.inr (C.y i) ∈ S := fun i => Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hmem_v : v ∈ S := Or.inr rfl
  have hneq_x : ∀ i : Fin L, Sum.inl (C.x i) ≠ v := fun i h => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hneq_y : ∀ i : Fin L, Sum.inr (C.y i) ≠ v := fun i h => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  apply hnoMid k hk_ge hk_lt
  cases v with
  | inl u =>
    have hx_adj : B.Adj (Sum.inl u) (Sum.inr (C.y (zFin x))) := (Finset.mem_filter.mp hx).2
    have hx2_adj : B.Adj (Sum.inl u) (Sum.inr (C.y ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) := by
      have h2 := (Finset.mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    -- Build `C_{2k}`: `u - y(x+t) - x(x+t+1) - y(x+t+1) - ... - x(x) - y(x) - u`
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨Sum.inl u, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨Sum.inr (C.y ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
      else
        ⟨Sum.inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (Sum.inr.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hmod : (i.val / 2) % L = (j.val / 2) % L := by
            have : ((x.val + t) + i.val / 2) % L = ((x.val + t) + j.val / 2) % L := heq
            have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
              intro a b c ha hb hab
              have hmod1 : (c % L + a) % L = (c % L + b) % L := by
                rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
              have hcl := Nat.mod_lt c (by omega : 0 < L)
              have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
            exact hsub _ _ (x.val + t) h1 h2 this
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (Sum.inl.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
            intro a b c ha hb hab
            have hcl := Nat.mod_lt c (by omega : 0 < L)
            have hmod1 : (c % L + a) % L = (c % L + b) % L := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
            have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
          have := hsub _ _ (x.val + t) h1 h2 heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj.symm
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = i.val / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            have hdiv : (i + 1).val / 2 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
  | inr w =>
    have hx_adj : B.Adj (Sum.inl (C.x (zFin x))) (Sum.inr w) := (Finset.mem_filter.mp hx).2
    have hx2_adj : B.Adj (Sum.inl (C.x ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) (Sum.inr w) := by
      have h2 := (Finset.mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    -- Build `C_{2k}`: `w - x(x+t) - y(x+t) - x(x+t+1) - ... - y(x-1) - x(x) - w`
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨Sum.inr w, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨Sum.inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
      else
        ⟨Sum.inr (C.y ⟨(x.val + t + (idx.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
        intro a b c ha hb hab
        have hcl := Nat.mod_lt c (by omega : 0 < L)
        have hmod1 : (c % L + a) % L = (c % L + b) % L := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
        have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (Sum.inl.inj hval))
          have := hsub (i.val / 2) (j.val / 2) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (Sum.inr.inj hval))
          have := hsub (i.val / 2 - 1) (j.val / 2 - 1) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj.symm
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            have hdiv : (i + 1).val / 2 - 1 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + (i.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = (i.val / 2 - 1) + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1

/-- Corollary: `attachSet C v` is distance-2-free in `ZMod (m + d)`. -/
private lemma attachSet_forb2 {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inCycle C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inCycle C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attachSet C v, x + (2 : ZMod (m + d)) ∉ attachSet C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  intro x hx hx2
  have hstep := attachSet_forb_step hm hd C v hv hnoMid x hx 2 (by omega) (by omega)
  have heq : (((x.val + 2) % (m + d) : ℕ) : ZMod (m + d)) = x + (2 : ZMod (m + d)) := by
    apply ZMod.val_injective (m + d)
    have h2 : (2 : ZMod (m + d)).val = 2 % (m + d) := by
      simpa using (ZMod.val_natCast (n := m + d) 2)
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_add, h2, Nat.add_mod_mod]
  exact hstep (heq.symm ▸ hx2)

/-- Walk-plus-arc `C_{2m}` builder (same side): if `P : B.Walk v w` is a simple path of even
length `2 * q` (`1 <= q <= m - 2`) disjoint from `C`, and `a ∈ attachSet C v`, `b ∈ attachSet C w`
satisfy `(a - b).val = m - 1 - q`, then `cycleGraph (2 * m) ⊑ B`. -/
private lemma cycle2m_of_walk_same_side {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hq1 : 1 ≤ q) (hqm : q ≤ m - 2)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d)
    {v w : Fin a ⊕ Fin b} (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (P : B.Walk v w) (hP : P.IsPath) (hPlen : P.length = 2 * q)
    (hdisj : ∀ z ∈ P.support, ¬ inCycle C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attachSet C v, ∀ b₀ ∈ attachSet C w,
      (a₀ - b₀).val = m - 1 - q → cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 1 - q
  have ht_lt : t < L := by omega
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 1 := by rw [SimpleGraph.Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 1), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = v := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]; exact SimpleGraph.Walk.getVert_zero P
  have hPend : P.support[2 * q]'(by omega) = w := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]
    have := SimpleGraph.Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      SimpleGraph.Walk.getVert_eq_support_getElem P (by omega) |>.symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      SimpleGraph.Walk.getVert_eq_support_getElem P (by omega) |>.symm
    rw [hget1, hget2]
    exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  cases v with
  | inl u1 =>
    cases w with
    | inr w2 => simp at hsame
    | inl u2 =>
      have ha_adj : B.Adj (Sum.inl u1) (Sum.inr (C.y (zFin a₀))) := (Finset.mem_filter.mp ha₀).2
      have hb_adj : B.Adj (Sum.inl u2) (Sum.inr (C.y (zFin b₀))) := (Finset.mem_filter.mp hb₀).2
      -- Sequence of length `2 * m`: `0..2q` = `P.support`, `2q+1..2m-1` = arc `y(b0) - x(b0+1) - ... - y(a0)`
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then Sum.inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else Sum.inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (Sum.inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
            have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
              convert heq using 2 <;> omega
            have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = Sum.inl u2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = Sum.inl u1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj.symm
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + (si / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
  | inr w1 =>
    cases w with
    | inl u2 => simp at hsame
    | inr w2 =>
      have ha_adj : B.Adj (Sum.inl (C.x (zFin a₀))) (Sum.inr w1) := (Finset.mem_filter.mp ha₀).2
      have hb_adj : B.Adj (Sum.inl (C.x (zFin b₀))) (Sum.inr w2) := (Finset.mem_filter.mp hb₀).2
      -- Arc `x(b0) - y(b0) - x(b0+1) - ... - x(a0)`
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then Sum.inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else Sum.inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (Sum.inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = Sum.inr w2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = Sum.inr w1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]

/-- Walk-plus-arc `C_{2m}` builder (opposite sides): if `P : B.Walk (inl u1) (inr w2)` is a simple
path of odd length `2 * q + 1` (`0 <= q <= m - 2`) disjoint from `C`, and `a₀ ∈ attachSet C (inl u1)`,
`b₀ ∈ attachSet C (inr w2)` satisfy `(a₀ - b₀).val = m - 2 - q`, then `cycleGraph (2 * m) ⊑ B`. -/
private lemma cycle2m_of_walk_opp_side {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hqm : q ≤ m - 2)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d)
    {u1 : Fin a} {w2 : Fin b}
    (P : B.Walk (Sum.inl u1) (Sum.inr w2)) (hP : P.IsPath) (hPlen : P.length = 2 * q + 1)
    (hdisj : ∀ z ∈ P.support, ¬ inCycle C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attachSet C (Sum.inl u1), ∀ b₀ ∈ attachSet C (Sum.inr w2),
      (a₀ - b₀).val = m - 2 - q → cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 2 - q
  have ha_adj : B.Adj (Sum.inl u1) (Sum.inr (C.y (zFin a₀))) := (Finset.mem_filter.mp ha₀).2
  have hb_adj : B.Adj (Sum.inl (C.x (zFin b₀))) (Sum.inr w2) := (Finset.mem_filter.mp hb₀).2
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 2 := by rw [SimpleGraph.Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 2), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = Sum.inl u1 := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]; exact SimpleGraph.Walk.getVert_zero P
  have hPend : P.support[2 * q + 1]'(by omega) = Sum.inr w2 := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]
    have := SimpleGraph.Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q + 1),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      (SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)).symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      (SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)).symm
    rw [hget1, hget2]; exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  -- `0..2q+1` = `P.support`, `2q+2..2m-1` = arc `x(b0) - y(b0) - ... - x(a0) - y(a0)`
  let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
    if hi : i.val ≤ 2 * q + 1 then P.support[i.val]'(by omega)
    else
      let s := i.val - (2 * q + 2)
      if s % 2 = 0 then Sum.inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      else Sum.inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
  letI : NeZero (2 * m) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [f] at hij
    by_cases hi1 : i.val ≤ 2 * q + 1 <;> by_cases hj1 : j.val ≤ 2 * q + 1
    · rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
    · rw [dif_pos hi1, dif_neg hj1] at hij
      have hmemP := hPget i.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [hij]
      split_ifs
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [dif_neg hi1, dif_pos hj1] at hij
      have hmemP := hPget j.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [← hij]
      split_ifs
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [dif_neg hi1, dif_neg hj1] at hij
      set si := i.val - (2 * q + 2); set sj := j.val - (2 * q + 2)
      by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hy (Sum.inr.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
    dsimp only [f]
    by_cases hi1 : i.val < 2 * q + 1
    · have hi1' : i.val ≤ 2 * q + 1 := by omega
      have hi2 : (i + 1).val ≤ 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
      rw [dif_pos hi1', dif_pos hi2]
      have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      convert hPadj i.val hi1 using 2
    · by_cases hi_eq : i.val = 2 * q + 1
      · have hi1' : i.val ≤ 2 * q + 1 := by omega
        have hi2 : (i + 1).val = 2 * q + 2 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos hi1', dif_neg (by omega)]
        have hleft : P.support[i.val]'(by omega) = Sum.inr w2 := by convert hPend using 2
        rw [hleft]
        simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
          show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
          Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
        rw [hb_idx]; exact hb_adj.symm
      · by_cases hi_last : i.val = 2 * m - 1
        · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hright : P.support[(i + 1).val]'(by omega) = Sum.inl u1 := by convert hP0 using 2
          rw [hright]
          have hs_odd : (i.val - (2 * q + 2)) % 2 ≠ 0 := by omega
          have hs_div : (i.val - (2 * q + 2)) / 2 = t := by omega
          rw [if_neg hs_odd, hs_div, ha₀_eq]
          exact ha_adj.symm
        · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          rw [dif_neg (by omega), dif_neg (by omega)]
          set si := i.val - (2 * q + 2)
          have hsi1 : (i + 1).val - (2 * q + 2) = si + 1 := by omega
          rw [hsi1]
          by_cases hsev : si % 2 = 0
          · rw [if_pos hsev, if_neg (by omega)]
            have hdiv : (si + 1) / 2 = si / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
          · rw [if_neg hsev, if_pos (by omega)]
            let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]

/-- Two-cycle arc bridge: given two vertex-disjoint cycles `C1` and `C2` and two distinct same-side
vertices `v ≠ w` outside `C1 ∪ C2`, if `a1 ∈ attachSet C1 v`, `b1 ∈ attachSet C1 w`,
`a2 ∈ attachSet C2 v`, `b2 ∈ attachSet C2 w` satisfy `(a1 - b1).val + (a2 - b2).val = m - 2`,
then `cycleGraph (2 * m) ⊑ B`. -/
private lemma cycle2m_of_two_cycles {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    (hdisjC : ∀ z, ¬ (inCycle C1 z ∧ inCycle C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inCycle C1 v) (hv2 : ¬ inCycle C2 v)
    (hw1 : ¬ inCycle C1 w) (hw2 : ¬ inCycle C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    ∀ a1 ∈ attachSet C1 v, ∀ b1 ∈ attachSet C1 w,
    ∀ a2 ∈ attachSet C2 v, ∀ b2 ∈ attachSet C2 w,
      (a1 - b1).val + (a2 - b2).val = m - 2 → cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 hsum
  let t1 := (a1 - b1).val; let t2 := (a2 - b2).val
  -- Build a simple path `P : B.Walk v w` of length `2 * (t1 + 1)` inside `{v, w} ∪ C1`!
  -- Wait: `1 <= t1 + 1 <= m - 1`; if `t1 = m - 2`, then `t2 = 0` so swap `C1` and `C2`?
  -- Even simpler: use `cycle2m_of_walk_same_side` with `q = t1 + 1` when `t1 <= m - 3`,
  -- and when `t1 = m - 2` (`t2 = 0`), use `cycle2m_of_walk_same_side` on `C1` with the 2-step path
  -- `v - C2(a2) - w` of length `2` (`q = 1`, `m - 1 - 1 = m - 2 = t1`)!
  have build_path : ∀ (d : ℕ) (hd : 1 ≤ d) (C : CycleObj B m d)
      (hvC : ¬ inCycle C v) (hwC : ¬ inCycle C w),
      letI : NeZero (m + d) := ⟨by omega⟩
      ∀ a₀ ∈ attachSet C v, ∀ b₀ ∈ attachSet C w,
        (a₀ - b₀).val ≤ m - 2 →
        ∃ P : B.Walk v w, P.IsPath ∧ P.length = 2 * ((a₀ - b₀).val + 1) ∧
          ∀ z ∈ P.support, z = v ∨ z = w ∨ inCycle C z := by
    intro d hd C hvC hwC
    letI : NeZero (m + d) := ⟨by omega⟩
    let L := m + d
    intro a₀ ha₀ b₀ hb₀ htle
    let t := (a₀ - b₀).val
    have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
      apply Fin.ext; dsimp only [zFin]
      have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
      rw [ZMod.val_add] at h1
      exact h1
    -- Construct a path from `v` to `w` going backward from `a₀` to `b₀` (or build from `w` to `v` and reverse!).
    -- Building from `w` to `v` going forward `w - arc(b₀..a₀) - v` is identical to `cycle2m_of_walk_same_side`!
    have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
        (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
      intro r1 r2 hr1 hr2 heq
      have hb := ZMod.val_lt b₀
      have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2] at heq; split_ifs at heq <;> omega
    -- Build walk of length `n` from a vertex sequence `g : Fin (n + 1) -> V`
    have walk_of_seq : ∀ (n : ℕ) (g : Fin (n + 1) → Fin a ⊕ Fin b)
        (hg_inj : Function.Injective g)
        (hg_adj : ∀ k : Fin n, B.Adj (g k.castSucc) (g k.succ)),
        ∃ Q : B.Walk (g 0) (g ⟨n, by omega⟩), Q.IsPath ∧ Q.length = n ∧
          ∀ z ∈ Q.support, ∃ i : Fin (n + 1), z = g i := by
      intro n
      induction n with
      | zero =>
        intro g _ _
        refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_⟩
        intro z hz; simp at hz; exact ⟨0, hz⟩
      | succ n ih =>
        intro g hg_inj hg_adj
        let g' : Fin (n + 1) → Fin a ⊕ Fin b := fun k => g k.succ
        have hg'_inj : Function.Injective g' := fun i j h => Fin.succ_injective _ (hg_inj h)
        have hg'_adj : ∀ k : Fin n, B.Adj (g' k.castSucc) (g' k.succ) := fun k => hg_adj k.succ
        obtain ⟨Q', hQ'p, hQ'l, hQ's⟩ := ih g' hg'_inj hg'_adj
        have hstep : B.Adj (g 0) (g' 0) := hg_adj 0
        let Q : B.Walk (g 0) (g ⟨n + 1, by omega⟩) := SimpleGraph.Walk.cons hstep Q'
        have hnotmem : g 0 ∉ Q'.support := by
          intro hm; obtain ⟨i, hi⟩ := hQ's _ hm
          exact Fin.succ_ne_zero i (hg_inj hi).symm
        refine ⟨Q, SimpleGraph.Walk.IsPath.cons hQ'p hnotmem, by simp [Q, hQ'l], ?_⟩
        intro z hz
        simp only [Q, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨0, rfl⟩
        · obtain ⟨i, rfl⟩ := hQ's z hz'; exact ⟨i.succ, rfl⟩
    cases v with
    | inl u1 =>
      cases w with
      | inr w2 => simp at hsame
      | inl u2 =>
        have ha_adj : B.Adj (Sum.inl u1) (Sum.inr (C.y (zFin a₀))) := (Finset.mem_filter.mp ha₀).2
        have hb_adj : B.Adj (Sum.inl u2) (Sum.inr (C.y (zFin b₀))) := (Finset.mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then Sum.inl u2
          else if k.val = 2 * (t + 1) then Sum.inl u1
          else
            let s := k.val - 1
            if s % 2 = 0 then Sum.inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else Sum.inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inCycle, CycleObj.leftSet, CycleObj.rightSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.leftSet :=
                Finset.mem_image_of_mem C.x (Finset.mem_univ _)
              rw [← Sum.inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.leftSet :=
                Finset.mem_image_of_mem C.x (Finset.mem_univ _)
              rw [Sum.inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.leftSet :=
                Finset.mem_image_of_mem C.x (Finset.mem_univ _)
              rw [← Sum.inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.leftSet :=
                Finset.mem_image_of_mem C.x (Finset.mem_univ _)
              rw [Sum.inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (Sum.inr.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have heq := Fin.mk.inj (C.hx (Sum.inl.inj hij))
                have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
                  convert heq using 2 <;> omega
                have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj.symm
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + (s / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = Sum.inl u2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = Sum.inl u1 := by simp [g]
        let Q' : B.Walk (Sum.inl u2) (Sum.inl u1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact SimpleGraph.Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, SimpleGraph.Walk.length_reverse, t]
        · intro z hz
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    | inr w1 =>
      cases w with
      | inl u2 => simp at hsame
      | inr w2 =>
        have ha_adj : B.Adj (Sum.inl (C.x (zFin a₀))) (Sum.inr w1) := (Finset.mem_filter.mp ha₀).2
        have hb_adj : B.Adj (Sum.inl (C.x (zFin b₀))) (Sum.inr w2) := (Finset.mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then Sum.inr w2
          else if k.val = 2 * (t + 1) then Sum.inr w1
          else
            let s := k.val - 1
            if s % 2 = 0 then Sum.inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else Sum.inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inCycle, CycleObj.leftSet, CycleObj.rightSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rightSet :=
                Finset.mem_image_of_mem C.y (Finset.mem_univ _)
              rw [← Sum.inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rightSet :=
                Finset.mem_image_of_mem C.y (Finset.mem_univ _)
              rw [Sum.inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rightSet :=
                Finset.mem_image_of_mem C.y (Finset.mem_univ _)
              rw [← Sum.inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rightSet :=
                Finset.mem_image_of_mem C.y (Finset.mem_univ _)
              rw [Sum.inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hx (Sum.inl.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (Sum.inr.inj hij)))
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = Sum.inr w2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = Sum.inr w1 := by simp [g]
        let Q' : B.Walk (Sum.inr w2) (Sum.inr w1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact SimpleGraph.Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, SimpleGraph.Walk.length_reverse, t]
        · intro z hz
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  by_cases ht1 : t1 ≤ m - 3
  · obtain ⟨P, hPp, hPl, hPs⟩ := build_path d1 hd1 C1 hv1 hw1 a1 ha1 b1 hb1 (by omega)
    have hdisj2 : ∀ z ∈ P.support, ¬ inCycle C2 z := by
      intro z hz hC2
      rcases hPs z hz with rfl | rfl | hC1
      · exact hv2 hC2
      · exact hw2 hC2
      · exact hdisjC z ⟨hC1, hC2⟩
    exact cycle2m_of_walk_same_side hm hd2 (by omega) (by omega) C2 hsame P hPp hPl hdisj2
      a2 ha2 b2 hb2 (by omega)
  · have ht2 : t2 ≤ m - 3 := by omega
    obtain ⟨P, hPp, hPl, hPs⟩ := build_path d2 hd2 C2 hv2 hw2 a2 ha2 b2 hb2 (by omega)
    have hdisj1 : ∀ z ∈ P.support, ¬ inCycle C1 z := by
      intro z hz hC1
      rcases hPs z hz with rfl | rfl | hC2
      · exact hv1 hC1
      · exact hw1 hC1
      · exact hdisjC z ⟨hC1, hC2⟩
    exact cycle2m_of_walk_same_side hm hd1 (by omega) (by omega) C1 hsame P hPp hPl hdisj1
      a1 ha1 b1 hb1 (by omega)

/-- Pigeonhole on two disjoint cycles: if `v ≠ w` are on the same side outside `C1 ∪ C2` and
`|D1| + |D2| >= m + d1 + d2 + 2`, then `cycleGraph (2 * m) ⊑ B`. -/
private lemma two_cycle_pigeonhole {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    (hdisjC : ∀ z, ¬ (inCycle C1 z ∧ inCycle C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inCycle C1 v) (hv2 : ¬ inCycle C2 v)
    (hw1 : ¬ inCycle C1 w) (hw2 : ¬ inCycle C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    let D1 := (attachSet C1 v ×ˢ attachSet C1 w).image (fun p => p.1 - p.2)
    let D2 := (attachSet C2 v ×ˢ attachSet C2 w).image (fun p => p.1 - p.2)
    m + d1 + d2 + 2 ≤ D1.card + D2.card → cycleGraph (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  intro D1 D2 hsum
  let L1 := m + d1; let L2 := m + d2
  let I1 : Finset (Fin (m - 1)) := Finset.univ.filter fun t =>
    (t.val : ZMod L1) ∈ D1
  let I2 : Finset (Fin (m - 1)) := Finset.univ.filter fun t =>
    ((m - 2 - t.val : ℕ) : ZMod L2) ∈ D2
  have hD1_split : D1.card ≤ I1.card + (d1 + 1) := by
    let D1_lo := D1.filter fun z : ZMod L1 => z.val ≤ m - 2
    let D1_hi := D1.filter fun z : ZMod L1 => ¬ (z.val ≤ m - 2)
    have hpart : D1.card = D1_lo.card + D1_hi.card :=
      (card_filter_add_not D1 (fun z : ZMod L1 => z.val ≤ m - 2)).symm
    have hlo_eq : D1_lo.card ≤ I1.card := by
      refine Finset.card_le_card_of_injOn (fun z => ⟨z.val % (m - 1), Nat.mod_lt _ (by omega)⟩) ?_ ?_
      · intro z hz
        have hzm : z ∈ D1 ∧ z.val ≤ m - 2 := Finset.mem_filter.mp hz
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega : z.val < m - 1), ZMod.natCast_zmod_val]
        exact hzm.1
      · intro z1 hz1 z2 hz2 heq
        have h1 := (Finset.mem_filter.mp hz1).2; have h2 := (Finset.mem_filter.mp hz2).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rw [Nat.mod_eq_of_lt (by omega : z1.val < m - 1), Nat.mod_eq_of_lt (by omega : z2.val < m - 1)] at hval
        exact ZMod.val_injective L1 hval
    have hhi_le : D1_hi.card ≤ d1 + 1 := by
      have hsub : D1_hi ⊆ (Finset.univ : Finset (ZMod L1)).filter (fun z : ZMod L1 => m - 1 ≤ z.val) :=
        fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hz).2; omega⟩
      calc D1_hi.card ≤ ((Finset.univ : Finset (ZMod L1)).filter (fun z : ZMod L1 => m - 1 ≤ z.val)).card :=
            Finset.card_le_card hsub
        _ = d1 + 1 := by
            rw [← Finset.card_fin (d1 + 1)]
            refine Finset.card_bij (fun z _ => (⟨z.val - (m - 1), by have := ZMod.val_lt z; omega⟩ : Fin (d1 + 1))) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro z1 hz1 z2 hz2 heq
              have h1 := (Finset.mem_filter.mp hz1).2; have h2 := (Finset.mem_filter.mp hz2).2
              exact ZMod.val_injective L1 (by have := congrArg Fin.val heq; dsimp only at this; omega)
            · intro j _
              refine ⟨((m - 1 + j.val : ℕ) : ZMod L1), ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
              · apply Fin.ext; dsimp only
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
    omega
  have hD2_split : D2.card ≤ I2.card + (d2 + 1) := by
    let D2_lo := D2.filter fun z : ZMod L2 => z.val ≤ m - 2
    let D2_hi := D2.filter fun z : ZMod L2 => ¬ (z.val ≤ m - 2)
    have hpart : D2.card = D2_lo.card + D2_hi.card :=
      (card_filter_add_not D2 (fun z : ZMod L2 => z.val ≤ m - 2)).symm
    have hlo_eq : D2_lo.card ≤ I2.card := by
      refine Finset.card_le_card_of_injOn (fun z => ⟨(m - 2 - z.val) % (m - 1), Nat.mod_lt _ (by omega)⟩) ?_ ?_
      · intro z hz
        have hzm : z ∈ D2 ∧ z.val ≤ m - 2 := Finset.mem_filter.mp hz
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega : m - 2 - z.val < m - 1)]
        have : m - 2 - (m - 2 - z.val) = z.val := by omega
        rw [this, ZMod.natCast_zmod_val]
        exact hzm.1
      · intro z1 hz1 z2 hz2 heq
        have h1 := (Finset.mem_filter.mp hz1).2; have h2 := (Finset.mem_filter.mp hz2).2
        have hval := congrArg Fin.val heq
        dsimp only at hval
        rw [Nat.mod_eq_of_lt (by omega : m - 2 - z1.val < m - 1), Nat.mod_eq_of_lt (by omega : m - 2 - z2.val < m - 1)] at hval
        exact ZMod.val_injective L2 (by omega)
    have hhi_le : D2_hi.card ≤ d2 + 1 := by
      have hsub : D2_hi ⊆ (Finset.univ : Finset (ZMod L2)).filter (fun z : ZMod L2 => m - 1 ≤ z.val) :=
        fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hz).2; omega⟩
      calc D2_hi.card ≤ ((Finset.univ : Finset (ZMod L2)).filter (fun z : ZMod L2 => m - 1 ≤ z.val)).card :=
            Finset.card_le_card hsub
        _ = d2 + 1 := by
            rw [← Finset.card_fin (d2 + 1)]
            refine Finset.card_bij (fun z _ => (⟨z.val - (m - 1), by have := ZMod.val_lt z; omega⟩ : Fin (d2 + 1))) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro z1 hz1 z2 hz2 heq
              have h1 := (Finset.mem_filter.mp hz1).2; have h2 := (Finset.mem_filter.mp hz2).2
              exact ZMod.val_injective L2 (by have := congrArg Fin.val heq; dsimp only at this; omega)
            · intro j _
              refine ⟨((m - 1 + j.val : ℕ) : ZMod L2), ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
              · apply Fin.ext; dsimp only
                rw [ZMod.val_natCast_of_lt (by have := j.isLt; omega)]; omega
    omega
  have hinter_pos : 0 < (I1 ∩ I2).card := by
    have hun := Finset.card_union_add_card_inter I1 I2
    have hle : (I1 ∪ I2).card ≤ m - 1 := by
      calc (I1 ∪ I2).card ≤ (Finset.univ : Finset (Fin (m - 1))).card := Finset.card_le_univ _
        _ = m - 1 := Finset.card_fin _
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hinter_pos
  have ht1 : (t.val : ZMod L1) ∈ D1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).2
  have ht2 : ((m - 2 - t.val : ℕ) : ZMod L2) ∈ D2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht).2).2
  obtain ⟨⟨a1, b1⟩, hab1, h1eq⟩ := Finset.mem_image.mp ht1
  obtain ⟨⟨a2, b2⟩, hab2, h2eq⟩ := Finset.mem_image.mp ht2
  rw [Finset.mem_product] at hab1 hab2
  exact cycle2m_of_two_cycles hm hd1 hd2 C1 C2 hdisjC hvw hsame hv1 hv2 hw1 hw2
    a1 hab1.1 b1 hab1.2 a2 hab2.1 b2 hab2.2 (by
      have hv1' : (a1 - b1).val = t.val := by
        rw [h1eq, ZMod.val_natCast_of_lt (by have := t.isLt; omega)]
      have hv2' : (a2 - b2).val = m - 2 - t.val := by
        rw [h2eq, ZMod.val_natCast_of_lt (by have := t.isLt; omega)]
      have := t.isLt; omega)

/-- Any set of vertices `S ⊆ Fin a ⊕ Fin b` in which no two distinct same-side vertices can both
belong to `S` has cardinality at most `2`. -/
private lemma card_le_two_of_no_same_side_pair {a b : ℕ} (S : Finset (Fin a ⊕ Fin b))
    (hno : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ ((v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))) :
    S.card ≤ 2 := by
  let SL := S.filter (fun v => v.isLeft)
  let SR := S.filter (fun v => ¬ v.isLeft)
  have hpart : S.card = SL.card + SR.card := (card_filter_add_not S (fun v => v.isLeft)).symm
  have hL : SL.card ≤ 1 := by
    rw [Finset.card_le_one]; intro v hv w hw
    by_contra hne
    exact hno v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hne
      (Or.inl ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩)
  have hR : SR.card ≤ 1 := by
    rw [Finset.card_le_one]; intro v hv w hw
    by_contra hne
    have hvr : v.isRight := by cases v <;> simp_all [SR]
    have hwr : w.isRight := by cases w <;> simp_all [SR]
    exact hno v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hne (Or.inr ⟨hvr, hwr⟩)
  omega

/-- Trivial difference-set size bound: if `S, T` are nonempty in `ZMod L`, then
`S.card <= ((S ×ˢ T).image (fun p => p.1 - p.2)).card`. -/
private lemma diff_card_ge_left {L : ℕ} [NeZero L] {S T : Finset (ZMod L)} (hT : T.Nonempty) :
    S.card ≤ ((S ×ˢ T).image (fun p => p.1 - p.2)).card := by
  obtain ⟨t0, ht0⟩ := hT
  refine Finset.card_le_card_of_injOn (fun s => s - t0) ?_ ?_
  · intro s hs; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(s, t0), Finset.mem_product.mpr ⟨hs, ht0⟩, rfl⟩)
  · intro s1 _ s2 _ heq; exact sub_left_inj.mp heq

/-! ### Part 3: Bipartite Walk Parity, Subgraph Re-indexing, and `BipGHLM` + `Kneser` Core Engine -/

private lemma bip_walk_parity {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ∀ {u v : Fin a ⊕ Fin b} (P : G.Walk u v),
      (P.length % 2 = 0 ↔ u.isLeft = v.isLeft) := by
  intro u v P
  induction P with
  | nil => simp
  | cons hadj P' ih =>
    rename_i u' v' w'
    have hlr := hbip _ _ hadj
    have hneq : u'.isLeft ≠ v'.isLeft := by
      cases u' <;> cases v' <;> simp at hlr ⊢
    simp only [SimpleGraph.Walk.length_cons]
    cases hu : u'.isLeft <;> cases hv : v'.isLeft <;> cases hw : w'.isLeft <;>
      simp_all <;> omega

/-- Re-index any subset `S : Finset (Fin a ⊕ Fin b)` into `Fin a' ⊕ Fin b'` preserving sides. -/
private lemma reindex_bip_finset {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin a ⊕ Fin b)) :
    let SL : Finset (Fin a) := Finset.univ.filter (fun x => Sum.inl x ∈ S)
    let SR : Finset (Fin b) := Finset.univ.filter (fun y => Sum.inr y ∈ S)
    ∃ (e : (Fin SL.card ⊕ Fin SR.card) ≃ {v : Fin a ⊕ Fin b // v ∈ S}),
      (∀ x : Fin SL.card, (e (Sum.inl x)).val.isLeft) ∧
      (∀ y : Fin SR.card, (e (Sum.inr y)).val.isRight) ∧
      (∀ v : Fin a ⊕ Fin b, ∀ hv : v ∈ S,
        ((e.symm ⟨v, hv⟩).isLeft ↔ v.isLeft)) := by
  intro SL SR
  let eL : Fin SL.card ≃ {x : Fin a // x ∈ SL} := (SL.equivFin).symm
  let eR : Fin SR.card ≃ {y : Fin b // y ∈ SR} := (SR.equivFin).symm
  let toFun : Fin SL.card ⊕ Fin SR.card → {v : Fin a ⊕ Fin b // v ∈ S} := fun
    | Sum.inl i => ⟨Sum.inl (eL i).val, (Finset.mem_filter.mp (eL i).property).2⟩
    | Sum.inr j => ⟨Sum.inr (eR j).val, (Finset.mem_filter.mp (eR j).property).2⟩
  let invFun : {v : Fin a ⊕ Fin b // v ∈ S} → Fin SL.card ⊕ Fin SR.card := fun ⟨v, hv⟩ =>
    match v, hv with
    | Sum.inl x, hx => Sum.inl (eL.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
    | Sum.inr y, hy => Sum.inr (eR.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
  let e : (Fin SL.card ⊕ Fin SR.card) ≃ {v : Fin a ⊕ Fin b // v ∈ S} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => by
        cases z with
        | inl i => simp [toFun, invFun]
        | inr j => simp [toFun, invFun]
      right_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl x => simp [toFun, invFun]
        | inr y => simp [toFun, invFun] }
  refine ⟨e, fun x => by simp [e, toFun], fun y => by simp [e, toFun], fun v hv => ?_⟩
  cases v <;> simp [e, invFun]

/-- Helper: closing a simple path `P : R.Walk x y` (`P.length >= 2`) via edge `R.Adj x y` gives
`cycleGraph (P.length + 1) ⊑ R`. -/
private lemma cycle_of_path_and_edge {a b : ℕ} {R : SimpleGraph (Fin a ⊕ Fin b)}
    {x y : Fin a ⊕ Fin b} (hxy : R.Adj x y) (P : R.Walk x y) (hP : P.IsPath)
    {q : ℕ} (hq : 1 ≤ q) (hPlen : P.length = 2 * q + 1) :
    cycleGraph (2 * (q + 1)) ⊑ R := by
  have hPslen : P.support.length = 2 * (q + 1) := by rw [SimpleGraph.Walk.length_support, hPlen]; omega
  let f : Fin (2 * (q + 1)) → Fin a ⊕ Fin b := fun i => P.support[i.val]'(by omega)
  letI : NeZero (2 * (q + 1)) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hP.support_nodup).mp hij)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * (q + 1)) i
    dsimp only [f]
    by_cases hlast : i.val = 2 * q + 1
    · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
      have hl : P.support[i.val]'(by omega) = y := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega), hlast, ← hPlen]
        exact SimpleGraph.Walk.getVert_length P
      have hr : P.support[(i + 1).val]'(by omega) = x := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega), hi1]
        exact SimpleGraph.Walk.getVert_zero P
      rw [hl, hr]; exact hxy.symm
    · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      have h1 : P.support[i.val]'(by omega) = P.getVert i.val :=
        (SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)).symm
      have h2 : P.support[(i + 1).val]'(by omega) = P.getVert (i.val + 1) := by
        have := (SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : i.val + 1 ≤ P.length)).symm
        convert this using 2
      rw [h1, h2]; exact P.adj_getVert_succ (by omega)

/-- Helper: closing a simple path `P : R.Walk x y` (`z ∉ P.support`) via common neighbor `z`
(`R.Adj x z`, `R.Adj z y`) gives `cycleGraph (P.length + 2) ⊑ R`. -/
private lemma cycle_of_path_and_common_nbr {a b : ℕ} {R : SimpleGraph (Fin a ⊕ Fin b)}
    {x y z : Fin a ⊕ Fin b} (hxz : R.Adj x z) (hzy : R.Adj z y)
    (P : R.Walk x y) (hP : P.IsPath) (hz : z ∉ P.support)
    {q : ℕ} (hq : 1 ≤ q) (hPlen : P.length = 2 * q) :
    cycleGraph (2 * (q + 1)) ⊑ R := by
  have hPslen : P.support.length = 2 * q + 1 := by rw [SimpleGraph.Walk.length_support, hPlen]
  let f : Fin (2 * (q + 1)) → Fin a ⊕ Fin b := fun i =>
    if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega) else z
  letI : NeZero (2 * (q + 1)) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt; dsimp only [f] at hij
    by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
    · rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hP.support_nodup).mp hij)
    · rw [dif_pos hi1, dif_neg hj1] at hij
      exact absurd (hij ▸ List.getElem_mem (by omega)) hz
    · rw [dif_neg hi1, dif_pos hj1] at hij
      exact absurd (hij.symm ▸ List.getElem_mem (by omega)) hz
    · exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * (q + 1)) i
    dsimp only [f]
    by_cases h1 : i.val < 2 * q
    · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have hg1 : P.support[i.val]'(by omega) = P.getVert i.val :=
        (SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)).symm
      have hg2 : P.support[(i + 1).val]'(by omega) = P.getVert (i.val + 1) := by
        have := (SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : i.val + 1 ≤ P.length)).symm
        convert this using 2
      rw [hg1, hg2]; exact P.adj_getVert_succ (by omega)
    · by_cases h2 : i.val = 2 * q
      · have hi1 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have hl : P.support[i.val]'(by omega) = y := by
          rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega), h2, ← hPlen]
          exact SimpleGraph.Walk.getVert_length P
        rw [hl]; exact hzy.symm
      · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hr : P.support[(i + 1).val]'(by omega) = x := by
          rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega), hi1]
          exact SimpleGraph.Walk.getVert_zero P
        rw [hr]; exact hxz.symm

/-- Local type abbreviations matching `H4.R1.H3.R1.lean`. -/
private abbrev BipGHLM_T : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private abbrev KneserBounds_T : Prop :=
  ∀ (L : ℕ) [NeZero L], 10 ≤ L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, x + 2 ∉ S) → (∀ y ∈ T, y + 2 ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (L < 3 * S.card → L < 3 * T.card → 3 * L ≤ 5 * D.card) ∧
      (2 * L < 5 * S.card → 2 * L < 5 * T.card → 5 * L ≤ 7 * D.card) ∧
      (3 * L < 7 * S.card → 3 * L < 7 * T.card → 3 * L ≤ 4 * D.card) ∧
      (∀ k : ℕ, 3 ≤ k →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        2 * S.card + T.card ≤ L - k + 2 + L / (k - 1))

private def phi2Loc {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)

private noncomputable def bipEdgesInLoc {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

private abbrev Top2CoreEngine_T : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2Loc (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesInLoc G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        phi2Loc K u < D * bipEdgesInLoc G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        phi2Loc K u < D * bipEdgesInLoc G K →
        phi2Loc (K \ E) (fun v => u v - D) < D * bipEdgesInLoc G (K \ E))

private abbrev JacksonVZ_T : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)

/-- Pull back a `SimpleGraph.Connected` proof along a graph isomorphism `e : V1 ≃ V2`. -/
private lemma connected_of_equiv {V1 V2 : Type*} {G1 : SimpleGraph V1} {G2 : SimpleGraph V2}
    (e : V1 ≃ V2) (hadj : ∀ u v, G2.Adj (e u) (e v) → G1.Adj u v)
    (hconn : G2.Connected) : G1.Connected := by
  haveI : Nonempty V1 := ⟨e.symm hconn.nonempty.some⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨P⟩ := hconn.preconnected (e u) (e v)
  have lift : ∀ {a b : V2} (Q : G2.Walk a b), G1.Reachable (e.symm a) (e.symm b) := by
    intro a b Q
    induction Q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h Q' ih =>
      rename_i a' b' c'
      have h1 : G1.Adj (e.symm a') (e.symm b') := hadj _ _ (by simpa using h)
      exact h1.reachable.trans ih
  have hreach := lift P
  simpa using hreach

/-- Given `k >= 3` consecutive-parity simple paths in `R` between `x ≠ y` (all disjoint from cycle `C`),
every `C_{2m}`-free `B` forces `2 * |S_x| + |S_y| <= L - k + 2 + L / (k - 1)` when `S_x, S_y`
are nonempty. -/
private lemma kneser_of_path_family {a b aR bR m d k ℓ : ℕ} (hm : 10 ≤ m) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (hKneser : KneserBounds_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C : CycleObj B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisjC : ∀ v, ¬ inCycle C (fEmb v))
    (hnoMidC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C z ∨ z = fEmb v}))
    {x y : Fin aR ⊕ Fin bR}
    (hpaths : ∀ j : ℕ, j < k →
      ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
        2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let Sx := attachSet C (fEmb x)
    let Sy := attachSet C (fEmb y)
    Sx.Nonempty → Sy.Nonempty →
      2 * Sx.card + Sy.card ≤ (m + d) - k + 2 + (m + d) / (k - 1) := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro Sx Sy hSx hSy
  have hL10 : 10 ≤ L := by omega
  have hSx2 : ∀ s ∈ Sx, s + (2 : ZMod L) ∉ Sx :=
    attachSet_forb2 (by omega) hd C (fEmb x) (hfDisjC x) (hnoMidC x)
  have hSy2 : ∀ t ∈ Sy, t + (2 : ZMod L) ∉ Sy :=
    attachSet_forb2 (by omega) hd C (fEmb y) (hfDisjC y) (hnoMidC y)
  have hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v huv; have h1 := hB_bip _ _ (hfAdj u v huv)
    have hlu := hfSide u; have hlv := hfSide v
    cases hfu : fEmb u <;> cases hfv : fEmb v
    · rw [hfu, hfv] at h1; simp at h1
    · rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    · rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    · rw [hfu, hfv] at h1; simp at h1
  -- Map any `R.Walk` to `B.Walk` via `fEmb`
  let mapWalk : ∀ {u v : Fin aR ⊕ Fin bR} (P : R.Walk u v),
      ∃ Q : B.Walk (fEmb u) (fEmb v), (P.IsPath → Q.IsPath) ∧ Q.length = P.length ∧
        ∀ z ∈ Q.support, ¬ inCycle C z := by
    intro u v P
    let hom : R →g B := ⟨fEmb, fun h => hfAdj _ _ h⟩
    refine ⟨P.map hom, fun hP => ?_, SimpleGraph.Walk.length_map hom P, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact hP.support_nodup.map fEmb.injective
    · intro z hz
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz; exact hfDisjC w
  have hK := (hKneser L hL10 Sx Sy hSx hSy hSx2 hSy2).2.2.2 k hk
  apply hK
  -- Obtain parity of `ℓ` from `j = 0`
  obtain ⟨P0, _, hP0l, _, _⟩ := hpaths 0 (by omega)
  have hpar0 := (bip_walk_parity hR_bip P0).mp
  have hpar0' := bip_walk_parity hR_bip P0
  by_cases hsame : x.isLeft = y.isLeft
  · -- Same side: `P.length = ℓ + 2*j = 2*(q0 + j)` with `1 <= q0`, `q0 + k - 1 <= m - 2`.
    have hℓ_even : ℓ % 2 = 0 := by have := hpar0'.mpr hsame; omega
    let q0 := ℓ / 2
    have hq0_ge : 1 ≤ q0 := by
      obtain ⟨P0', _, h0l, h0ge, _⟩ := hpaths 0 (by omega); omega
    have hq_hi : q0 + (k - 1) ≤ m - 2 := by
      obtain ⟨Pk, _, hkl, _, hkle⟩ := hpaths (k - 1) (by omega)
      simp only [hsame, ↓reduceIte] at hkle; omega
    -- Forbidden differences in `D = Sx - Sy`: `t_j = m - 1 - (q0 + j)` for `j < k`!
    -- That is `[a_start, a_start + 1, ..., a_start + (k - 1)]` with `a_start = m - 1 - (q0 + k - 1)`!
    let a0 : ℕ := m - 1 - (q0 + (k - 1))
    refine ⟨(a0 : ZMod L), fun t ht hmem => ?_⟩
    obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_product] at hsr
    let j := (k - 1) - t
    have hj_lt : j < k := by omega
    obtain ⟨Pj, hPjp, hPjl, _, _⟩ := hpaths j hj_lt
    obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
    have hsame_f : ((fEmb x).isLeft ∧ (fEmb y).isLeft) ∨ ((fEmb x).isRight ∧ (fEmb y).isRight) := by
      have hlu := hfSide x; have hlv := hfSide y
      cases hfx : fEmb x <;> cases hfy : fEmb y
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      · exact Or.inr ⟨rfl, rfl⟩
    have hdiff_val : (s - r).val = m - 1 - (q0 + j) := by
      rw [hsreq]
      have hsum_lt : a0 + t < L := by omega
      have hcast : ((a0 : ZMod L) + (t : ZMod L)) = ((a0 + t : ℕ) : ZMod L) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]; omega
    exact hB_no2m (cycle2m_of_walk_same_side (by omega) hd (by omega) (by omega) C hsame_f Qj (hQjp hPjp)
      (by omega) hQjdisj s hsr.1 r hsr.2 hdiff_val)
  · -- Opposite sides: `P.length = ℓ + 2*j = 2*(q0 + j) + 1`, `q0 + k - 1 <= m - 2`.
    have hℓ_odd : ℓ % 2 = 1 := by
      have : ¬ (P0.length % 2 = 0) := fun h => hsame (hpar0'.mp h)
      omega
    let q0 := ℓ / 2
    have hq_hi : q0 + (k - 1) ≤ m - 2 := by
      obtain ⟨Pk, _, hkl, _, hkle⟩ := hpaths (k - 1) (by omega)
      simp only [hsame, ↓reduceIte] at hkle; omega
    -- Case split on whether `x` is Left (`y` Right) or `x` is Right (`y` Left)
    cases hx : x with
    | inl ux =>
      cases hy : y with
      | inl uy => simp [hx, hy] at hsame
      | inr wy =>
        -- `fEmb x = inl ux'`, `fEmb y = inr wy'`, forbidden `(s - r).val = m - 2 - (q0 + j)`
        have hfx : (fEmb x).isLeft := by rw [hfSide, hx]; rfl
        have hfy : (fEmb y).isRight := by
          have h1 := hfSide y
          cases h : fEmb y with
          | inl _ => exfalso; have h2 := h1.mp (by rw [h]; rfl); rw [hy] at h2; cases h2
          | inr _ => rfl
        cases hfx_eq : fEmb x with
        | inr _ => simp [hfx_eq] at hfx
        | inl ux' =>
          cases hfy_eq : fEmb y with
          | inl _ => simp [hfy_eq] at hfy
          | inr wy' =>
            let a0 : ℕ := m - 2 - (q0 + (k - 1))
            refine ⟨(a0 : ZMod L), fun t ht hmem => ?_⟩
            obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_product] at hsr
            let j := (k - 1) - t
            obtain ⟨Pj, hPjp, hPjl, _, _⟩ := hpaths j (by omega)
            obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
            let Qj' : B.Walk (Sum.inl ux') (Sum.inr wy') := Qj.copy hfx_eq hfy_eq
            have hdiff_val : (s - r).val = m - 2 - (q0 + j) := by
              rw [hsreq]
              have hcast : ((a0 : ZMod L) + (t : ZMod L)) = ((a0 + t : ℕ) : ZMod L) := by push_cast; rfl
              rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
            have hs_in : s ∈ attachSet C (Sum.inl ux') := by rw [← hfx_eq]; exact hsr.1
            have hr_in : r ∈ attachSet C (Sum.inr wy') := by rw [← hfy_eq]; exact hsr.2
            exact hB_no2m (cycle2m_of_walk_opp_side (by omega) hd (by omega) C Qj'
              (by simpa [Qj'] using hQjp hPjp) (by simp [Qj', hQjl, hPjl]; omega)
              (fun z hz => hQjdisj z (by simpa [Qj'] using hz)) s hs_in r hr_in hdiff_val)
    | inr wx =>
      cases hy : y with
      | inr wy => simp [hx, hy] at hsame
      | inl uy =>
        -- `fEmb y = inl uy'`, `fEmb x = inr wx'`, reverse walk! Forbidden `(r - s).val = m - 2 - (q0 + j)`,
        -- i.e. `s - r = -(m - 2 - (q0 + j)) = L - (m - 2 - (q0 + j))`!
        have hfy : (fEmb y).isLeft := by rw [hfSide, hy]; rfl
        have hfx : (fEmb x).isRight := by
          have h1 := hfSide x
          cases h : fEmb x with
          | inl _ => exfalso; have h2 := h1.mp (by rw [h]; rfl); rw [hx] at h2; cases h2
          | inr _ => rfl
        cases hfy_eq : fEmb y with
        | inr _ => simp [hfy_eq] at hfy
        | inl uy' =>
          cases hfx_eq : fEmb x with
          | inl _ => simp [hfx_eq] at hfx
          | inr wx' =>
            -- As `j` runs `0..k-1`, `m - 2 - (q0 + j)` runs `[b0, b0 + k - 1]` with `b0 = m - 2 - (q0 + k - 1)`,
            -- so `-(m - 2 - (q0 + j))` runs `[-(b0 + k - 1), ..., -b0]` = `[- (m - 2 - q0) + t | t < k]`!
            let b_hi : ℕ := m - 2 - q0
            refine ⟨-((b_hi : ℕ) : ZMod L), fun t ht hmem => ?_⟩
            obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_product] at hsr
            obtain ⟨Pt, hPtp, hPtl, _, _⟩ := hpaths t ht
            obtain ⟨Qt, hQtp, hQtl, hQtdisj⟩ := mapWalk Pt
            let Qt' : B.Walk (Sum.inl uy') (Sum.inr wx') := (Qt.reverse).copy hfy_eq hfx_eq
            have hdiff_val : (r - s).val = m - 2 - (q0 + t) := by
              have hrs : r - s = -((s - r)) := by abel
              rw [hrs, hsreq]
              have hneg : -(-((b_hi : ℕ) : ZMod L) + (t : ZMod L)) = (((b_hi - t : ℕ) : ZMod L)) := by
                have hle : t ≤ b_hi := by omega
                rw [Nat.cast_sub hle]; abel
              rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
            have hr_in : r ∈ attachSet C (Sum.inl uy') := by rw [← hfy_eq]; exact hsr.2
            have hs_in : s ∈ attachSet C (Sum.inr wx') := by rw [← hfx_eq]; exact hsr.1
            exact hB_no2m (cycle2m_of_walk_opp_side (by omega) hd (by omega) C Qt'
              (by simpa [Qt'] using SimpleGraph.Walk.IsPath.reverse (hQtp hPtp))
              (by simp [Qt', hQtl, hPtl]; omega)
              (fun z hz => hQtdisj z (by
                have : z ∈ Qt.reverse.support := by simpa [Qt'] using hz
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this))
              r hr_in s hs_in hdiff_val)

/-- Single-cycle Top-2 core refinement step: given a 3-connected core `K ⊆ R` with `u_min <= u v`
for all `v ∈ K`, `5 <= u_min / D + 1`, and `phi2 K u < D * e(K)`, deleting the exception set
`E = {v ∈ K | 3 * |attachSet C (f v)| > B_k}` (where `k = u_min / D - 1`,
`B_k = L - k + 2 + L / (k - 1)`) and re-extracting a 3-connected core yields a 3-connected
core `K' ⊆ K` with `∀ v ∈ K', 3 * |attachSet C (f v)| <= B_k` and `phi2 K' (u - D) < D * e(K')`. -/
private lemma single_cycle_core_step {a b aR bR m d D u_min : ℕ}
    (hm : 10 ≤ m) (hd : 1 ≤ d) (hD : 1 ≤ D) (hu_lo : 4 * D ≤ u_min)
    (hBipGHLM : BipGHLM_T) (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C : CycleObj B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisjC : ∀ v, ¬ inCycle C (fEmb v))
    (hnoMidC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR → ℕ)
    (hK4 : 4 ≤ K.card)
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK_3conn : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hK_umin : ∀ v ∈ K, u_min ≤ u v)
    (hK_phi : phi2Loc K u < D * bipEdgesInLoc R K)
    (hK_deg : ∀ v ∈ K, u_min < D * (K.filter (R.Adj v)).card) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let δ := u_min / D + 1
    let k := δ - 2
    let Bk := (m + d) - k + 2 + (m + d) / (k - 1)
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      K' ⊆ K ∧ 4 ≤ K'.card ∧
      (∀ v ∈ K', 3 * (attachSet C (fEmb v)).card ≤ Bk) ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2Loc K' (fun v => u v - D) < D * bipEdgesInLoc R K' ∧
      ∀ v ∈ K', u_min - D < D * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  let δ := u_min / D + 1
  let k := δ - 2
  let Bk := L - k + 2 + L / (k - 1)
  have hδ5 : 5 ≤ δ := by
    have : 4 ≤ u_min / D := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    omega
  have hk3 : 3 ≤ k := by omega
  have hdeg_δ : ∀ v ∈ K, δ ≤ (K.filter (R.Adj v)).card := by
    intro v hv
    have h1 := hK_deg v hv
    have h2 : u_min / D < (K.filter (R.Adj v)).card :=
      Nat.div_lt_of_lt_mul h1
    omega
  -- Define exception set `E`
  let E : Finset (Fin aR ⊕ Fin bR) := K.filter fun v => Bk < 3 * (attachSet C (fEmb v)).card
  have hEK : E ⊆ K := Finset.filter_subset _ _
  -- Show NO distance-1 pair in `E` and NO distance-2 pair in `E`!
  have hdist1 : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y := by
    intro x hx y hy hxy
    have hxK : x ∈ K := hEK hx; have hyK : y ∈ K := hEK hy
    have hwx : Bk < 3 * (attachSet C (fEmb x)).card := (Finset.mem_filter.mp hx).2
    have hwy : Bk < 3 * (attachSet C (fEmb y)).card := (Finset.mem_filter.mp hy).2
    have hSx : (attachSet C (fEmb x)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hwx; exact Nat.not_lt_zero _ hwx)
    have hSy : (attachSet C (fEmb y)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hwy; exact Nat.not_lt_zero _ hwy)
    -- Re-index `K` to apply `BipGHLM` on `G_K - xy`!
    obtain ⟨e, heL, heR, heSide⟩ := reindex_bip_finset R hR_bip K
    let aK := (Finset.univ.filter fun u : Fin aR => Sum.inl u ∈ K).card
    let bK := (Finset.univ.filter fun v : Fin bR => Sum.inr v ∈ K).card
    have habK : 3 ≤ aK + bK := by
      have hcard : aK + bK = K.card := by
        have := Fintype.card_congr e; simp [Fintype.card_sum, Fintype.card_coe] at this; exact this
      omega
    let x' := e.symm ⟨x, hxK⟩; let y' := e.symm ⟨y, hyK⟩
    have hxy' : x' ≠ y' := fun h => hxy.ne (congrArg Subtype.val (e.symm.injective h))
    let G1 : SimpleGraph (Fin aK ⊕ Fin bK) :=
      { Adj := fun u v => R.Adj (e u).val (e v).val ∧ s(u, v) ≠ s(x', y')
        symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun u ⟨h1, _⟩ => h1.ne rfl⟩ }
    have hG1_bip : ∀ u v, G1.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v ⟨h1, _⟩; have hb := hR_bip _ _ h1
      cases u with
      | inl i =>
        have hi := heL i
        cases v with
        | inl j => have hj := heL j; cases hu : (e (Sum.inl i)).val <;> cases hv : (e (Sum.inl j)).val <;> simp [hu, hv] at hi hj hb
        | inr j => exact Or.inl ⟨rfl, rfl⟩
      | inr i =>
        have hi := heR i
        cases v with
        | inl j => exact Or.inr ⟨rfl, rfl⟩
        | inr j => have hj := heR j; cases hu : (e (Sum.inr i)).val <;> cases hv : (e (Sum.inr j)).val <;> simp [hu, hv] at hi hj hb
    have hG1_notxy : ¬ G1.Adj x' y' := fun ⟨_, h⟩ => h rfl
    have hG1xy_adj : ∀ u v, (G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Adj u v ↔
        R.Adj (e u).val (e v).val := by
      intro u v; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, G1]
      constructor
      · rintro (⟨h1, _⟩ | ⟨heq, _⟩)
        · exact h1
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [x', y'] using hxy
          · simpa [x', y'] using hxy.symm
      · intro h1
        by_cases heq : s(u, v) = s(x', y')
        · exact Or.inr ⟨heq, fun h => h1.ne (congrArg (fun z => (e z).val) h)⟩
        · exact Or.inl ⟨h1, heq⟩
    have hG1xy_conn : (G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected :=
      connected_of_equiv e (fun u v h => (hG1xy_adj u v).mpr h) hK_conn
    have hG1xy_2conn : ∀ v : Fin aK ⊕ Fin bK,
        ((G1 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
      intro v
      let ev : {w : Fin aK ⊕ Fin bK // w ≠ v} ≃ {z : (K : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
        { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
          invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
      exact connected_of_equiv ev (fun u w h => (hG1xy_adj u.val w.val).mpr h) (hK_2conn (e v))
    have hG1_deg : ∀ v : Fin aK ⊕ Fin bK, v ≠ x' → v ≠ y' →
        k + 1 ≤ (Finset.univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card := by
      intro v hvx hvy
      have hdegv := hdeg_δ (e v).val (e v).property
      have heq : (Finset.univ.filter fun w : Fin aK ⊕ Fin bK => G1.Adj v w).card =
          (K.filter (R.Adj (e v).val)).card := by
        refine Finset.card_bij (fun w _ => (e w).val) ?_ ?_ ?_
        · intro w hw; exact Finset.mem_filter.mpr ⟨(e w).property, (Finset.mem_filter.mp hw).2.1⟩
        · intro w1 _ w2 _ h; exact e.injective (Subtype.ext h)
        · intro z hz
          have hzK := (Finset.mem_filter.mp hz).1; have hadj := (Finset.mem_filter.mp hz).2
          refine ⟨e.symm ⟨z, hzK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · simpa using hadj
          · intro hpair
            rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hvx h1
            · exact hvy h1
      omega
    obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBipGHLM aK bK habK G1 hG1_bip x' y' hxy' hG1_notxy
      ⟨hG1xy_conn, hG1xy_2conn⟩ k (by omega) (fun v hvx hvy => by convert hG1_deg v hvx hvy)
    have hpaths : ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
          2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
      intro j hj
      obtain ⟨P, hPp, hPl⟩ := hP_ex j hj
      let hom : G1 →g R := ⟨fun z => (e z).val, fun h => h.1⟩
      let Q : R.Walk x y := (P.map hom).copy (by simp [hom, x']) (by simp [hom, y'])
      have hQp : Q.IsPath := by
        have h1 : (P.map hom).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact hPp.support_nodup.map (fun u v h => e.injective (Subtype.ext h))
        simpa [Q] using h1
      have hQl : Q.length = ℓ + 2 * j := by simp [Q, hPl]
      have hnot_same : ¬ (x.isLeft = y.isLeft) := by
        have hb := hR_bip _ _ hxy; cases x <;> cases y <;> simp at hb ⊢
      have hodd : Q.length % 2 = 1 := by
        have hpar := bip_walk_parity hR_bip Q
        have : ¬ (Q.length % 2 = 0) := fun h => hnot_same (hpar.mp h)
        omega
      have hle : Q.length ≤ 2 * m - 3 := by
        by_contra hgt
        have hq_ge : m ≤ Q.length / 2 + 1 := by omega
        exact hR_free (Q.length / 2 + 1) hq_ge (cycle_of_path_and_edge hxy Q hQp (by omega) (by omega))
      refine ⟨Q, hQp, hQl, by omega, ?_⟩
      simp only [hnot_same, ↓reduceIte]; exact hle
    have hK1 := kneser_of_path_family hm hd hk3 hKneser hB_bip hB_no2m C fEmb hfSide hfAdj hfDisjC
      hnoMidC hpaths hSx hSy
    have hK2 : 2 * (attachSet C (fEmb y)).card + (attachSet C (fEmb x)).card ≤ Bk := by
      -- Symmetric path family `y -> x` via `P.reverse`
      have hpaths' : ∀ j : ℕ, j < k →
          ∃ P : R.Walk y x, P.IsPath ∧ P.length = ℓ + 2 * j ∧
            2 ≤ P.length ∧ P.length ≤ (if y.isLeft = x.isLeft then 2 * m - 4 else 2 * m - 3) := by
        intro j hj; obtain ⟨P, hPp, hPl, h2, hle⟩ := hpaths j hj
        refine ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [h2], ?_⟩
        simp only [SimpleGraph.Walk.length_reverse]
        by_cases h : x.isLeft = y.isLeft
        · rw [if_pos h] at hle; rw [if_pos h.symm]; exact hle
        · rw [if_neg h] at hle; rw [if_neg (Ne.symm h)]; exact hle
      exact kneser_of_path_family hm hd hk3 hKneser hB_bip hB_no2m C fEmb hfSide hfAdj hfDisjC
        hnoMidC hpaths' hSy hSx
    omega
  have hdist2 : ∀ z ∈ K, ∀ x ∈ E, ∀ y ∈ E, x ≠ y → R.Adj z x → R.Adj z y → False := by
    intro z hz x hx y hy hxy hzx hzy
    have hxK : x ∈ K := hEK hx; have hyK : y ∈ K := hEK hy
    have hxz : x ≠ z := hzx.ne.symm; have hyz : y ≠ z := hzy.ne.symm
    have hnot_adj : ¬ R.Adj x y := hdist1 x hx y hy
    have hwx : Bk < 3 * (attachSet C (fEmb x)).card := (Finset.mem_filter.mp hx).2
    have hwy : Bk < 3 * (attachSet C (fEmb y)).card := (Finset.mem_filter.mp hy).2
    have hSx : (attachSet C (fEmb x)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hwx; exact Nat.not_lt_zero _ hwx)
    have hSy : (attachSet C (fEmb y)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hwy; exact Nat.not_lt_zero _ hwy)
    -- Re-index `K' := K.erase z` and apply `BipGHLM`!
    let Kz := K.erase z
    have hxKz : x ∈ Kz := Finset.mem_erase.mpr ⟨hxz, hxK⟩
    have hyKz : y ∈ Kz := Finset.mem_erase.mpr ⟨hyz, hyK⟩
    obtain ⟨e, heL, heR, heSide⟩ := reindex_bip_finset R hR_bip Kz
    let aKz := (Finset.univ.filter fun u : Fin aR => Sum.inl u ∈ Kz).card
    let bKz := (Finset.univ.filter fun v : Fin bR => Sum.inr v ∈ Kz).card
    have habKz : 3 ≤ aKz + bKz := by
      have hcard : aKz + bKz = Kz.card := by
        have := Fintype.card_congr e; simp [Fintype.card_sum, Fintype.card_coe] at this; exact this
      have hKz_card : Kz.card = K.card - 1 := Finset.card_erase_of_mem hz
      omega
    let x' := e.symm ⟨x, hxKz⟩; let y' := e.symm ⟨y, hyKz⟩
    have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (e.symm.injective h))
    let G2 : SimpleGraph (Fin aKz ⊕ Fin bKz) :=
      { Adj := fun u v => R.Adj (e u).val (e v).val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h.ne rfl⟩ }
    have hG2_bip : ∀ u v, G2.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h1; have hb := hR_bip _ _ h1
      cases u with
      | inl i =>
        have hi := heL i
        cases v with
        | inl j => have hj := heL j; cases hu : (e (Sum.inl i)).val <;> cases hv : (e (Sum.inl j)).val <;> simp [hu, hv] at hi hj hb
        | inr j => exact Or.inl ⟨rfl, rfl⟩
      | inr i =>
        have hi := heR i
        cases v with
        | inl j => exact Or.inr ⟨rfl, rfl⟩
        | inr j => have hj := heR j; cases hu : (e (Sum.inr i)).val <;> cases hv : (e (Sum.inr j)).val <;> simp [hu, hv] at hi hj hb
    have hG2_notxy : ¬ G2.Adj x' y' := by simpa [G2, x', y'] using hnot_adj
    have hG2_conn : G2.Connected := by
      let ez : (Fin aKz ⊕ Fin bKz) ≃ {w : (K : Set (Fin aR ⊕ Fin bR)) // w ≠ ⟨z, hz⟩} :=
        { toFun := fun u => ⟨⟨(e u).val, Finset.mem_of_mem_erase (e u).property⟩,
            fun h => (Finset.mem_erase.mp (e u).property).1 (congrArg Subtype.val h)⟩
          invFun := fun ⟨⟨w, hwK⟩, hwz⟩ => e.symm ⟨w, Finset.mem_erase.mpr ⟨fun h => hwz (Subtype.ext h), hwK⟩⟩
          left_inv := fun u => by simp
          right_inv := fun ⟨⟨w, hwK⟩, hwz⟩ => by simp }
      exact connected_of_equiv ez (fun u v h => h) (hK_2conn ⟨z, hz⟩)
    have hG2xy_conn : (G2 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected :=
      hG2_conn.mono le_sup_left
    have hG2xy_2conn : ∀ v : Fin aKz ⊕ Fin bKz,
        ((G2 ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
      intro v
      have hG2v : (G2.induce {w | w ≠ v}).Connected := by
        let vz : (K : Set (Fin aR ⊕ Fin bR)) := ⟨(e v).val, Finset.mem_of_mem_erase (e v).property⟩
        have hvz_ne : ⟨z, hz⟩ ≠ vz := fun h =>
          (Finset.mem_erase.mp (e v).property).1 (congrArg Subtype.val h).symm
        let evz : {w : Fin aKz ⊕ Fin bKz // w ≠ v} ≃
            {w : (K : Set (Fin aR ⊕ Fin bR)) // w ≠ ⟨z, hz⟩ ∧ w ≠ vz} :=
          { toFun := fun ⟨w, hwv⟩ => ⟨⟨(e w).val, Finset.mem_of_mem_erase (e w).property⟩,
              ⟨fun h => (Finset.mem_erase.mp (e w).property).1 (show (e w).val = z from congrArg Subtype.val h),
               fun h => hwv (e.injective (Subtype.ext (show (e w).val = (e v).val from congrArg (fun q : (K : Set (Fin aR ⊕ Fin bR)) => q.val) h)))⟩⟩
            invFun := fun ⟨⟨w, hwK⟩, ⟨hwz, hwv⟩⟩ =>
              ⟨e.symm ⟨w, Finset.mem_erase.mpr ⟨fun h => hwz (Subtype.ext h), hwK⟩⟩,
               fun h => hwv (Subtype.ext (by
                 have h1 := congrArg (fun q => (e q).val) h
                 simpa [vz] using h1))⟩
            left_inv := fun ⟨w, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨⟨w, hwK⟩, ⟨hwz, _⟩⟩ => Subtype.ext (Subtype.ext (by
              dsimp only
              exact congrArg Subtype.val (e.apply_symm_apply ⟨w, Finset.mem_erase.mpr ⟨fun h => hwz (Subtype.ext h), hwK⟩⟩))) }
        exact connected_of_equiv evz (fun u w h => h) (hK_3conn ⟨z, hz⟩ vz hvz_ne)
      exact hG2v.mono (fun u w h => Or.inl h)
    have hG2_deg : ∀ v : Fin aKz ⊕ Fin bKz, v ≠ x' → v ≠ y' →
        k + 1 ≤ (Finset.univ.filter fun w : Fin aKz ⊕ Fin bKz => G2.Adj v w).card := by
      intro v _ _
      have hdegv := hdeg_δ (e v).val (Finset.mem_of_mem_erase (e v).property)
      have hsub : (K.filter (R.Adj (e v).val)).erase z ⊆ Kz.filter (R.Adj (e v).val) := by
        intro w hw; rw [Finset.mem_erase, Finset.mem_filter] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw.1, hw.2.1⟩, hw.2.2⟩
      have heq : (Finset.univ.filter fun w : Fin aKz ⊕ Fin bKz => G2.Adj v w).card =
          (Kz.filter (R.Adj (e v).val)).card := by
        refine Finset.card_bij (fun w _ => (e w).val) ?_ ?_ ?_
        · intro w hw; exact Finset.mem_filter.mpr ⟨(e w).property, (Finset.mem_filter.mp hw).2⟩
        · intro w1 _ w2 _ h; exact e.injective (Subtype.ext h)
        · intro w hw
          refine ⟨e.symm ⟨w, (Finset.mem_filter.mp hw).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G2] using (Finset.mem_filter.mp hw).2⟩, by simp⟩
      have her : (K.filter (R.Adj (e v).val)).card - 1 ≤ ((K.filter (R.Adj (e v).val)).erase z).card :=
        Finset.pred_card_le_card_erase
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBipGHLM aKz bKz habKz G2 hG2_bip x' y' hxy' hG2_notxy
      ⟨hG2xy_conn, hG2xy_2conn⟩ k (by omega) hG2_deg
    have hsame : x.isLeft = y.isLeft := by
      have h1 := hR_bip _ _ hzx; have h2 := hR_bip _ _ hzy
      cases z <;> cases x <;> cases y <;> simp at h1 h2 ⊢
    have hpaths : ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
          2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3) := by
      intro j hj
      obtain ⟨P, hPp, hPl⟩ := hP_ex j hj
      let hom : G2 →g R := ⟨fun w => (e w).val, fun h => h⟩
      let Q : R.Walk x y := (P.map hom).copy (by simp [hom, x']) (by simp [hom, y'])
      have hQp : Q.IsPath := by
        have h1 : (P.map hom).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact hPp.support_nodup.map (fun u v h => e.injective (Subtype.ext h))
        simpa [Q] using h1
      have hQl : Q.length = ℓ + 2 * j := by simp [Q, hPl]
      have hz_notQ : z ∉ Q.support := by
        intro hzm
        have : z ∈ (P.map hom).support := by simpa [Q] using hzm
        rw [SimpleGraph.Walk.support_map, List.mem_map] at this
        obtain ⟨w, _, hwz⟩ := this
        change (e w).val = z at hwz
        exact (Finset.mem_erase.mp (e w).property).1 hwz
      have heven : Q.length % 2 = 0 := (bip_walk_parity hR_bip Q).mpr hsame
      have hle : Q.length ≤ 2 * m - 4 := by
        by_contra hgt
        have hq_ge : m ≤ Q.length / 2 + 1 := by omega
        exact hR_free (Q.length / 2 + 1) hq_ge
          (cycle_of_path_and_common_nbr hzx.symm hzy Q hQp hz_notQ (by omega) (by omega))
      refine ⟨Q, hQp, hQl, by omega, ?_⟩
      simp only [hsame, ↓reduceIte]; exact hle
    have hK1 := kneser_of_path_family hm hd hk3 hKneser hB_bip hB_no2m C fEmb hfSide hfAdj hfDisjC
      hnoMidC hpaths hSx hSy
    have hK2 : 2 * (attachSet C (fEmb y)).card + (attachSet C (fEmb x)).card ≤ Bk := by
      have hpaths' : ∀ j : ℕ, j < k →
          ∃ P : R.Walk y x, P.IsPath ∧ P.length = ℓ + 2 * j ∧
            2 ≤ P.length ∧ P.length ≤ (if y.isLeft = x.isLeft then 2 * m - 4 else 2 * m - 3) := by
        intro j hj; obtain ⟨P, hPp, hPl, h2, hle⟩ := hpaths j hj
        refine ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [h2], ?_⟩
        simp only [SimpleGraph.Walk.length_reverse]
        by_cases h : x.isLeft = y.isLeft
        · rw [if_pos h] at hle; rw [if_pos h.symm]; exact hle
        · rw [if_neg h] at hle; rw [if_neg (Ne.symm h)]; exact hle
      exact kneser_of_path_family hm hd hk3 hKneser hB_bip hB_no2m C fEmb hfSide hfAdj hfDisjC
        hnoMidC hpaths' hSy hSx
    omega
  -- Hence every vertex `v ∈ K` has at most 1 neighbor in `E`!
  have hE_pack : ∀ v ∈ K, (E.filter (R.Adj v)).card ≤ 1 := by
    intro v hv; rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    exact hdist2 v hv x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  -- Show `3 <= (K \ E).card`!
  have hKE3 : 3 ≤ (K \ E).card := by
    by_cases hEne : E.Nonempty
    · obtain ⟨e0, he0⟩ := hEne
      have hsub : K.filter (R.Adj e0) ⊆ K \ E := by
        intro w hw
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1,
          fun hwE => hdist1 e0 he0 w hwE (Finset.mem_filter.mp hw).2⟩
      have hle := Finset.card_le_card hsub
      have hdeg := hdeg_δ e0 (hEK he0)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hEne
      rw [hEne, Finset.sdiff_empty]; omega
  -- Apply `Top2ExactCancel` to `K \ E`!
  have hphi_KE : phi2Loc (K \ E) (fun v => u v - D) < D * bipEdgesInLoc R (K \ E) :=
    hTop2.2 D aR bR u_min hD (by omega) R hR_bip u K E hEK hKE3 hK_umin hE_pack hK_phi
  -- Now re-index `K \ E` and apply `Top2CoreEngine(a)` to extract a 3-connected core `K' ⊆ K \ E`!
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hR_bip (K \ E)
  let a1 := (Finset.univ.filter fun u : Fin aR => Sum.inl u ∈ K \ E).card
  let b1 := (Finset.univ.filter fun v : Fin bR => Sum.inr v ∈ K \ E).card
  have hab1 : 3 ≤ a1 + b1 := by
    have hcard : a1 + b1 = (K \ E).card := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at this
      exact this
    omega
  let G1 : SimpleGraph (Fin a1 ⊕ Fin b1) :=
    { Adj := fun x y => R.Adj (e x).val (e y).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hG1_bip : ∀ x y, G1.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
    intro x y h1; have hb := hR_bip _ _ h1
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hL1 := heL i; have hL2 := heL j
        cases hu1 : (e (Sum.inl i)).val <;> cases hu2 : (e (Sum.inl j)).val
        · rw [hu1, hu2] at hb; simp at hb
        · rw [hu2] at hL2; simp at hL2
        · rw [hu1] at hL1; simp at hL1
        · rw [hu1] at hL1; simp at hL1
      | inr j => exact Or.inl ⟨rfl, rfl⟩
    | inr i =>
      cases y with
      | inl j => exact Or.inr ⟨rfl, rfl⟩
      | inr j =>
        have hR1 := heR i; have hR2 := heR j
        cases hv1 : (e (Sum.inr i)).val <;> cases hv2 : (e (Sum.inr j)).val
        · rw [hv1] at hR1; simp at hR1
        · rw [hv1] at hR1; simp at hR1
        · rw [hv2] at hR2; simp at hR2
        · rw [hv1, hv2] at hb; simp at hb
  let u1 : Fin a1 ⊕ Fin b1 → ℕ := fun z => u (e z).val - D
  have hu1_min : ∀ z, u_min - D ≤ u1 z := fun z =>
    Nat.sub_le_sub_right (hK_umin (e z).val (Finset.mem_sdiff.mp (e z).property).1) D
  have hphi_eq : phi2Loc (Finset.univ : Finset (Fin a1 ⊕ Fin b1)) u1 =
      phi2Loc (K \ E) (fun v => u v - D) := by
    unfold phi2Loc
    have hsum : ∑ z : Fin a1 ⊕ Fin b1, u1 z = ∑ v ∈ K \ E, (u v - D) := by
      refine Finset.sum_bij (fun z _ => (e z).val) (fun z _ => (e z).property)
        (fun z1 _ z2 _ h => e.injective (Subtype.ext h))
        (fun v hv => ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    have himg : ((Finset.univ : Finset (Fin a1 ⊕ Fin b1)).offDiag.image (fun p => u1 p.1 + u1 p.2)) =
        ((K \ E).offDiag.image (fun p => (u p.1 - D) + (u p.2 - D))) := by
      ext n; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((e z1).val, (e z2).val), ⟨(e z1).property, (e z2).property,
          fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        refine ⟨(e.symm ⟨v1, hv1⟩, e.symm ⟨v2, hv2⟩),
          fun h => hne (congrArg Subtype.val (e.symm.injective h)), ?_⟩
        simp [u1]
    rw [hsum, himg]
  have hedges_eq : bipEdgesInLoc G1 Finset.univ = bipEdgesInLoc R (K \ E) := by
    unfold bipEdgesInLoc
    let fL : Fin a1 → Fin aR := fun i =>
      match h : (e (Sum.inl i)).val with
      | Sum.inl x => x
      | Sum.inr _ => False.elim (by have := heL i; rw [h] at this; simp at this)
    let fR : Fin b1 → Fin bR := fun j =>
      match h : (e (Sum.inr j)).val with
      | Sum.inr y => y
      | Sum.inl _ => False.elim (by have := heR j; rw [h] at this; simp at this)
    have hfL_eq : ∀ i, (e (Sum.inl i)).val = Sum.inl (fL i) := fun i => by
      dsimp only [fL]; split
      · next h => exact h
      · next h => exfalso; have := heL i; rw [h] at this; simp at this
    have hfR_eq : ∀ j, (e (Sum.inr j)).val = Sum.inr (fR j) := fun j => by
      dsimp only [fR]; split
      · next h => exact h
      · next h => exfalso; have := heR j; rw [h] at this; simp at this
    refine Finset.card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hfL_eq p.1 ▸ (e (Sum.inl p.1)).property, hfR_eq p.2 ▸ (e (Sum.inr p.2)).property,
        by simpa [G1, hfL_eq p.1, hfR_eq p.2] using hp⟩
    · intro p1 _ p2 _ heq
      have hx : fL p1.1 = fL p2.1 := congrArg Prod.fst heq
      have hy : fR p1.2 = fR p2.2 := congrArg Prod.snd heq
      exact Prod.ext
        (Sum.inl.inj (e.injective (Subtype.ext (by rw [hfL_eq, hfL_eq, hx]))))
        (Sum.inr.inj (e.injective (Subtype.ext (by rw [hfR_eq, hfR_eq, hy]))))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let q1 := e.symm ⟨Sum.inl q.1, hq.1⟩
      let q2 := e.symm ⟨Sum.inr q.2, hq.2.1⟩
      have hq1L : q1.isLeft := by
        cases h : q1 with
        | inl _ => rfl
        | inr j => have := heR j; rw [← h] at this; simp [q1] at this
      have hq2R : q2.isRight := by
        cases h : q2 with
        | inr _ => rfl
        | inl i => have := heL i; rw [← h] at this; simp [q2] at this
      cases h1 : q1 with
      | inr _ => simp [h1] at hq1L
      | inl i =>
        cases h2 : q2 with
        | inl _ => simp [h2] at hq2R
        | inr j =>
          have hi_val : (e (Sum.inl i)).val = Sum.inl q.1 := by rw [← h1]; simp [q1]
          have hj_val : (e (Sum.inr j)).val = Sum.inr q.2 := by rw [← h2]; simp [q2]
          refine ⟨(i, j), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G1, hi_val, hj_val]; exact hq.2.2
          · exact Prod.ext (Sum.inl.inj ((hfL_eq i).symm.trans hi_val)) (Sum.inr.inj ((hfR_eq j).symm.trans hj_val))
  have hphi_G1 : phi2Loc (Finset.univ : Finset (Fin a1 ⊕ Fin b1)) u1 < D * bipEdgesInLoc G1 Finset.univ := by
    rw [hphi_eq, hedges_eq]; exact hphi_KE
  obtain ⟨K1, hK1_4, hK1_conn, hK1_2conn, hK1_3conn, hK1_phi, hK1_deg⟩ :=
    hTop2.1 D a1 b1 (u_min - D) hD (by omega) hab1 G1 hG1_bip u1 hu1_min hphi_G1
  -- Map `K1` back to `K' ⊆ K \ E ⊆ K`!
  let K' : Finset (Fin aR ⊕ Fin bR) := K1.image (fun z => (e z).val)
  have hK'sub_KE : K' ⊆ K \ E := by
    intro v hv; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (e z).property
  have hK'sub : K' ⊆ K := hK'sub_KE.trans Finset.sdiff_subset
  have hK'card : K'.card = K1.card := Finset.card_image_of_injective K1 (fun z1 z2 h => e.injective (Subtype.ext h))
  let eK' : (K' : Set (Fin aR ⊕ Fin bR)) ≃ (K1 : Set (Fin a1 ⊕ Fin b1)) :=
    { toFun := fun ⟨v, hv⟩ => ⟨e.symm ⟨v, hK'sub_KE hv⟩, by
        obtain ⟨z, hz1, hz2⟩ := Finset.mem_image.mp hv
        have : e.symm ⟨v, hK'sub_KE hv⟩ = z := e.injective (Subtype.ext (by simpa using hz2.symm))
        rwa [this]⟩
      invFun := fun ⟨z, hz⟩ => ⟨(e z).val, Finset.mem_image_of_mem _ hz⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨z, _⟩ => Subtype.ext (by simp) }
  refine ⟨K', hK'sub, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvNotE : v ∉ E := (Finset.mem_sdiff.mp (hK'sub_KE hv)).2
    have hvK : v ∈ K := hK'sub hv
    by_contra hgt; push Not at hgt
    exact hvNotE (Finset.mem_filter.mpr ⟨hvK, hgt⟩)
  · exact connected_of_equiv eK' (fun x y h => by
      change R.Adj (e (eK' x).val).val (e (eK' y).val).val at h
      simpa [eK'] using h) hK1_conn
  · intro x
    let ex : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x} ≃
        {z : (K1 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x} :=
      { toFun := fun ⟨z, hz⟩ => ⟨eK' z, fun h => hz (eK'.injective h)⟩
        invFun := fun ⟨z, hz⟩ => ⟨eK'.symm z, fun h => hz (by rw [← h, eK'.apply_symm_apply])⟩
        left_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.symm_apply_apply z)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.apply_symm_apply z) }
    exact connected_of_equiv ex (fun p q h => by
      change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
      simpa [eK'] using h) (hK1_2conn (eK' x))
  · intro x y hxy
    let exy : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x ∧ z ≠ y} ≃
        {z : (K1 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x ∧ z ≠ eK' y} :=
      { toFun := fun w => ⟨eK' w.val, ⟨fun h => w.property.1 (eK'.injective h), fun h => w.property.2 (eK'.injective h)⟩⟩
        invFun := fun w => ⟨eK'.symm w.val,
          ⟨fun h => w.property.1 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h'),
           fun h => w.property.2 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h')⟩⟩
        left_inv := fun w => Subtype.ext (eK'.symm_apply_apply w.val)
        right_inv := fun w => Subtype.ext (eK'.apply_symm_apply w.val) }
    exact connected_of_equiv exy (fun p q h => by
      change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
      simpa [eK'] using h) (hK1_3conn (eK' x) (eK' y) (fun h => hxy (eK'.injective h)))
  · -- `phi2Loc K' (u - D) < D * bipEdgesInLoc R K'`
    have hphi_eq' : phi2Loc K' (fun v => u v - D) = phi2Loc K1 u1 := by
      unfold phi2Loc
      have hsum : ∑ v ∈ K', (u v - D) = ∑ z ∈ K1, u1 z := by
        rw [Finset.sum_image (fun z1 _ z2 _ h => e.injective (Subtype.ext h))]
      have himg : (K'.offDiag.image (fun p => (u p.1 - D) + (u p.2 - D))) =
          (K1.offDiag.image (fun p => u1 p.1 + u1 p.2)) := by
        ext n; simp only [Finset.mem_image, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
          obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hv1
          obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hv2
          exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun q => (e q).val) h)⟩, rfl⟩
        · rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
          exact ⟨((e z1).val, (e z2).val), ⟨Finset.mem_image_of_mem _ hz1,
            Finset.mem_image_of_mem _ hz2, fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      rw [hsum, himg]
    have hedges_eq' : bipEdgesInLoc R K' = bipEdgesInLoc G1 K1 := by
      unfold bipEdgesInLoc
      symm
      let fL' : Fin a1 → Fin aR := fun i =>
        match h : (e (Sum.inl i)).val with
        | Sum.inl x => x
        | Sum.inr _ => False.elim (by have := heL i; rw [h] at this; simp at this)
      let fR' : Fin b1 → Fin bR := fun j =>
        match h : (e (Sum.inr j)).val with
        | Sum.inr y => y
        | Sum.inl _ => False.elim (by have := heR j; rw [h] at this; simp at this)
      have hfL'_eq : ∀ i, (e (Sum.inl i)).val = Sum.inl (fL' i) := fun i => by
        dsimp only [fL']; split
        · next h => exact h
        · next h => exfalso; have := heL i; rw [h] at this; simp at this
      have hfR'_eq : ∀ j, (e (Sum.inr j)).val = Sum.inr (fR' j) := fun j => by
        dsimp only [fR']; split
        · next h => exact h
        · next h => exfalso; have := heR j; rw [h] at this; simp at this
      refine Finset.card_bij (fun p _ => (fL' p.1, fR' p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hfL'_eq p.1 ▸ Finset.mem_image_of_mem _ hp.1, hfR'_eq p.2 ▸ Finset.mem_image_of_mem _ hp.2.1,
          by simpa [G1, hfL'_eq p.1, hfR'_eq p.2] using hp.2.2⟩
      · intro p1 _ p2 _ heq
        have hx : fL' p1.1 = fL' p2.1 := congrArg Prod.fst heq
        have hy : fR' p1.2 = fR' p2.2 := congrArg Prod.snd heq
        exact Prod.ext
          (Sum.inl.inj (e.injective (Subtype.ext (by rw [hfL'_eq, hfL'_eq, hx]))))
          (Sum.inr.inj (e.injective (Subtype.ext (by rw [hfR'_eq, hfR'_eq, hy]))))
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨z1, hz1, hz1_eq⟩ := Finset.mem_image.mp hq.1
        obtain ⟨z2, hz2, hz2_eq⟩ := Finset.mem_image.mp hq.2.1
        cases z1 with
        | inr j => have := heR j; rw [hz1_eq] at this; simp at this
        | inl i =>
          cases z2 with
          | inl i' => have := heL i'; rw [hz2_eq] at this; simp at this
          | inr j =>
            refine ⟨(i, j), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G1, hz1_eq, hz2_eq]
              exact ⟨hz1, hz2, hq.2.2⟩
            · exact Prod.ext (Sum.inl.inj ((hfL'_eq i).symm.trans hz1_eq)) (Sum.inr.inj ((hfR'_eq j).symm.trans hz2_eq))
    rw [hphi_eq', hedges_eq']; exact hK1_phi
  · intro v hv
    obtain ⟨z, hz1, rfl⟩ := Finset.mem_image.mp hv
    have hd := hK1_deg z hz1
    have hcard_eq : (K'.filter (R.Adj (e z).val)).card = (K1.filter (G1.Adj z)).card := by
      symm
      refine Finset.card_bij (fun w _ => (e w).val) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2⟩
      · intro w1 _ w2 _ h; exact e.injective (Subtype.ext h)
      · intro w hw
        obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
        exact ⟨w1, Finset.mem_filter.mpr ⟨hw1, (Finset.mem_filter.mp hw).2⟩, rfl⟩
    rw [hcard_eq]; exact hd

/-! ### Part 4: Core Termination via Voss-Zuluaga (`JacksonVZ(b)`) and Almost-Complete `K_good - z` -/

private lemma phi2Loc_ge_of_min {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ)
    (u_min : ℕ) (hS2 : 2 ≤ S.card) (hmin : ∀ v ∈ S, u_min ≤ u v) :
    (S.card - 2) * u_min ≤ phi2Loc S u := by
  unfold phi2Loc
  have hne : (S.offDiag.image (fun p => u p.1 + u p.2)).Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨u x + u y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
  obtain ⟨m_val, hm_eq⟩ := Finset.max_of_nonempty hne
  rw [hm_eq]; dsimp only [Option.getD]
  have hm_mem : m_val ∈ S.offDiag.image (fun p => u p.1 + u p.2) := Finset.mem_of_max hm_eq
  obtain ⟨⟨p, q⟩, hpq, hpq_eq⟩ := Finset.mem_image.mp hm_mem
  rw [Finset.mem_offDiag] at hpq
  have hpair_sub : ({p, q} : Finset (Fin a ⊕ Fin b)) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact hpq.1; exact hpq.2.1
  have hsplit : ∑ v ∈ S, u v = (∑ v ∈ S \ {p, q}, u v) + (u p + u q) := by
    rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair hpq.2.2]
  have hcard_sd : (S \ {p, q}).card = S.card - 2 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hpq.2.2]
  have hsum_ge : (S.card - 2) * u_min ≤ ∑ v ∈ S \ {p, q}, u v := by
    rw [← hcard_sd, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => hmin v (Finset.mem_sdiff.mp hv).1
  dsimp only at hpq_eq; omega

private lemma bipEdgesInLoc_le_sides {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (K : Finset (Fin a ⊕ Fin b)) :
    let KL := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ K
    let KR := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ K
    bipEdgesInLoc G K ≤ KL.card * KR.card := by
  intro KL KR
  unfold bipEdgesInLoc
  have hsub : (Finset.univ.filter fun p : Fin a × Fin b =>
      Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ KL ×ˢ KR := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩⟩
  calc _ ≤ (KL ×ˢ KR).card := Finset.card_le_card hsub
    _ = KL.card * KR.card := Finset.card_product KL KR

private lemma card_eq_sides_sum {a b : ℕ} (K : Finset (Fin a ⊕ Fin b)) :
    let KL := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ K
    let KR := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ K
    K.card = KL.card + KR.card := by
  intro KL KR
  let SL := K.filter fun v => v.isLeft
  let SR := K.filter fun v => ¬ v.isLeft
  have h1 : K.card = SL.card + SR.card := (card_filter_add_not K (fun v => v.isLeft)).symm
  have hL : SL.card = KL.card := by
    refine Finset.card_bij (fun v hv => match v with | Sum.inl x => x | Sum.inr _ => ⟨0, by
      have := (Finset.mem_filter.mp hv).2; simp at this⟩) ?_ ?_ ?_
    · intro v hv; cases v with
      | inl x => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩
      | inr _ => have := (Finset.mem_filter.mp hv).2; simp at this
    · intro v1 hv1 v2 hv2 heq
      cases v1 with
      | inr _ => have := (Finset.mem_filter.mp hv1).2; simp at this
      | inl x1 =>
        cases v2 with
        | inr _ => have := (Finset.mem_filter.mp hv2).2; simp at this
        | inl x2 => exact congrArg Sum.inl heq
    · intro x hx
      exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩, rfl⟩
  have hR : SR.card = KR.card := by
    refine Finset.card_bij (fun v hv => match v with | Sum.inr y => y | Sum.inl _ => ⟨0, by
      have := (Finset.mem_filter.mp hv).2; simp at this⟩) ?_ ?_ ?_
    · intro v hv; cases v with
      | inr y => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩
      | inl _ => have := (Finset.mem_filter.mp hv).2; simp at this
    · intro v1 hv1 v2 hv2 heq
      cases v1 with
      | inl _ => have := (Finset.mem_filter.mp hv1).2; simp at this
      | inr y1 =>
        cases v2 with
        | inl _ => have := (Finset.mem_filter.mp hv2).2; simp at this
        | inr y2 => exact congrArg Sum.inr heq
    · intro y hy
      exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, by simp⟩, rfl⟩
  omega

/-- Bilinear corner bound: if `aK <= A`, `bK <= B`, `u < D * aK`, `u < D * bK`, then
`D * aK * bK - u * (aK + bK) <= D * A * B - u * (A + B)` (in exact `ℕ` multiplication form). -/
private lemma bilinear_corner_le (D u aK bK A B : ℕ)
    (ha : aK ≤ A) (hb : bK ≤ B) (hua : u ≤ D * aK) (hub : u ≤ D * bK) :
    D * aK * bK + u * (A + B) ≤ D * A * B + u * (aK + bK) := by
  have h1 : (A - aK) * (D * bK - u) ≥ 0 := Nat.zero_le _
  have h2 : (B - bK) * (D * A - u) ≥ 0 := Nat.zero_le _
  have huA : u ≤ D * A := le_trans hua (Nat.mul_le_mul_left D ha)
  zify [ha, hb, hub, huA] at h1 h2 ⊢
  nlinarith

/-- Voss-Zuluaga side-cap lemma: any 2-connected `K ⊆ R` (`R` bipartite and `C_{>=2m}`-free)
with minimum degree `>= (m + 3) / 2` satisfies `min(aK, bK) <= m - 1`. -/
private lemma vz_min_side_le {aR bR m : ℕ} (hm : 5 ≤ m) (hJVZ : JacksonVZ_T)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdeg : ∀ v ∈ K, (m + 3) / 2 ≤ (K.filter (R.Adj v)).card) :
    (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card ≤ m - 1 ∨
    (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ m - 1 := by
  by_contra hboth
  push Not at hboth
  let KL := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
  let KR := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
  have hma : m ≤ KL.card := by dsimp only [KL]; omega
  have hmb : m ≤ KR.card := by dsimp only [KR]; omega
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hR_bip K
  let GK : SimpleGraph (Fin KL.card ⊕ Fin KR.card) :=
    { Adj := fun u v => R.Adj (e u).val (e v).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGK_bip : ∀ u v, GK.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h1; have hb := hR_bip _ _ h1
    cases u with
    | inl i =>
      have hi := heL i
      cases v with
      | inl j => have hj := heL j; cases hu : (e (Sum.inl i)).val <;> cases hv : (e (Sum.inl j)).val <;> simp [hu, hv] at hi hj hb
      | inr j => exact Or.inl ⟨rfl, rfl⟩
    | inr i =>
      have hi := heR i
      cases v with
      | inl j => exact Or.inr ⟨rfl, rfl⟩
      | inr j => have hj := heR j; cases hu : (e (Sum.inr i)).val <;> cases hv : (e (Sum.inr j)).val <;> simp [hu, hv] at hi hj hb
  have hGK_conn : GK.Connected := connected_of_equiv e (fun _ _ h => h) hK_conn
  have hGK_2conn : ∀ v : Fin KL.card ⊕ Fin KR.card, (GK.induce {w | w ≠ v}).Connected := by
    intro v
    let ev : {w : Fin KL.card ⊕ Fin KR.card // w ≠ v} ≃
        {z : (K : Set (Fin aR ⊕ Fin bR)) // z ≠ e v} :=
      { toFun := fun ⟨w, hw⟩ => ⟨e w, fun h => hw (e.injective h)⟩
        invFun := fun ⟨z, hz⟩ => ⟨e.symm z, fun h => hz (by rw [← h, e.apply_symm_apply])⟩
        left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
    exact connected_of_equiv ev (fun _ _ h => h) (hK_2conn (e v))
  have hGK_degL : ∀ x : Fin KL.card, (m + 3) / 2 ≤
      (Finset.univ.filter fun y : Fin KR.card => GK.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro x
    have hd := hdeg (e (Sum.inl x)).val (e (Sum.inl x)).property
    have heq : (Finset.univ.filter fun y : Fin KR.card => GK.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (e (Sum.inl x)).val)).card := by
      refine Finset.card_bij (fun y _ => (e (Sum.inr y)).val) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨(e (Sum.inr y)).property, (Finset.mem_filter.mp hy).2⟩
      · intro y1 _ y2 _ h; exact Sum.inr.inj (e.injective (Subtype.ext h))
      · intro w hw
        have hwK := (Finset.mem_filter.mp hw).1; have hadj := (Finset.mem_filter.mp hw).2
        have hwR : w.isRight := by
          have hb := hR_bip _ _ hadj; have hL := heL x
          cases hw_c : (e (Sum.inl x)).val <;> cases w <;> simp_all
        let hsym := e.symm ⟨w, hwK⟩
        cases h : hsym with
        | inl i => have := heL i; rw [← h] at this; simp [hsym] at this; cases w <;> simp_all
        | inr j =>
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change R.Adj (e (Sum.inl x)).val (e (Sum.inr j)).val
            rw [← h]; simpa [hsym] using hadj
          · rw [← h]; simp [hsym]
    omega
  have hGK_degR : ∀ y : Fin KR.card, (m + 3) / 2 ≤
      (Finset.univ.filter fun x : Fin KL.card => GK.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro y
    have hd := hdeg (e (Sum.inr y)).val (e (Sum.inr y)).property
    have heq : (Finset.univ.filter fun x : Fin KL.card => GK.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (e (Sum.inr y)).val)).card := by
      refine Finset.card_bij (fun x _ => (e (Sum.inl x)).val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨(e (Sum.inl x)).property, (Finset.mem_filter.mp hx).2.symm⟩
      · intro x1 _ x2 _ h; exact Sum.inl.inj (e.injective (Subtype.ext h))
      · intro w hw
        have hwK := (Finset.mem_filter.mp hw).1; have hadj := (Finset.mem_filter.mp hw).2
        have hwL : w.isLeft := by
          have hb := hR_bip _ _ hadj; have hR := heR y
          cases hw_c : (e (Sum.inr y)).val <;> cases w <;> simp_all
        let hsym := e.symm ⟨w, hwK⟩
        cases h : hsym with
        | inr j => have := heR j; rw [← h] at this; simp [hsym] at this; cases w <;> simp_all
        | inl i =>
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change R.Adj (e (Sum.inl i)).val (e (Sum.inr y)).val
            rw [← h]; simpa [hsym] using hadj.symm
          · rw [← h]; simp [hsym]
    omega
  obtain ⟨k, hkm, hcyc⟩ := hJVZ.2 m KL.card KR.card hm hma hmb GK hGK_bip ⟨hGK_conn, hGK_2conn⟩
    hGK_degL hGK_degR
  have hcopy : GK ⊑ R := ⟨⟨⟨fun z => (e z).val, fun h => h⟩, fun u v h => e.injective (Subtype.ext h)⟩⟩
  exact hR_free k hkm (hcyc.trans hcopy)

/-- Direct termination of a 2-connected core `K ⊆ R` via `JacksonVZ(b)` once `u_cur` exceeds the
asymmetric `K_{A, B}` density threshold. -/
private lemma core_close_by_vz {aR bR m D u_cur : ℕ} (hm : 5 ≤ m) (hD : 1 ≤ D)
    (hJVZ : JacksonVZ_T)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (K : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR → ℕ)
    (hK4 : 4 ≤ K.card)
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK_umin : ∀ v ∈ K, u_cur ≤ u v)
    (hK_phi : phi2Loc K u < D * bipEdgesInLoc R K)
    (hK_deg : ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (h_vz : D * ((m + 3) / 2 - 1) ≤ u_cur)
    (h_thresh : D * min (m - 1) (max aR bR) * max aR bR ≤
      u_cur * (min (m - 1) (max aR bR) + max aR bR - 2)) : False := by
  have hdeg_vz : ∀ v ∈ K, (m + 3) / 2 ≤ (K.filter (R.Adj v)).card := by
    intro v hv
    have h1 := hK_deg v hv
    have h2 : (m + 3) / 2 - 1 < (K.filter (R.Adj v)).card := by nlinarith
    omega
  have hside := vz_min_side_le hm hJVZ hR_bip hR_free K hK_conn hK_2conn hdeg_vz
  let KL := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
  let KR := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
  have hKcard : K.card = KL.card + KR.card := card_eq_sides_sum K
  have hedges : bipEdgesInLoc R K ≤ KL.card * KR.card := bipEdgesInLoc_le_sides R K
  have hphi_ge : (K.card - 2) * u_cur ≤ phi2Loc K u := phi2Loc_ge_of_min K u u_cur (by omega) hK_umin
  have hlt : u_cur * (KL.card + KR.card - 2) < D * KL.card * KR.card := by
    have : (KL.card + KR.card - 2) * u_cur < D * (KL.card * KR.card) := by
      calc (KL.card + KR.card - 2) * u_cur = (K.card - 2) * u_cur := by rw [hKcard]
        _ ≤ phi2Loc K u := hphi_ge
        _ < D * bipEdgesInLoc R K := hK_phi
        _ ≤ D * (KL.card * KR.card) := Nat.mul_le_mul_left D hedges
    nlinarith
  have hKL_le : KL.card ≤ aR := by
    calc KL.card ≤ (Finset.univ : Finset (Fin aR)).card := Finset.card_filter_le _ _
      _ = aR := Finset.card_fin aR
  have hKR_le : KR.card ≤ bR := by
    calc KR.card ≤ (Finset.univ : Finset (Fin bR)).card := Finset.card_filter_le _ _
      _ = bR := Finset.card_fin bR
  -- Every vertex in `K` has degree > `u_cur / D` into the OTHER side!
  have hu_lt_KL : u_cur < D * KL.card := by
    have hKR_ne : KR.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : KR.card = 0 := by rw [hemp]; rfl
      rw [this, mul_zero] at hlt; omega
    obtain ⟨y, hy⟩ := hKR_ne
    have hyK : Sum.inr y ∈ K := (Finset.mem_filter.mp hy).2
    have hdeg := hK_deg (Sum.inr y) hyK
    have hsub : (K.filter (R.Adj (Sum.inr y))).card ≤ KL.card := by
      have h1 : K.filter (R.Adj (Sum.inr y)) ⊆ KL.image Sum.inl := by
        intro v hv; have hv1 := (Finset.mem_filter.mp hv).1; have hb := hR_bip _ _ (Finset.mem_filter.mp hv).2
        cases v with
        | inl x => exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩
        | inr _ => simp at hb
      calc (K.filter (R.Adj (Sum.inr y))).card ≤ (KL.image Sum.inl).card := Finset.card_le_card h1
        _ = KL.card := Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)
    calc u_cur < D * (K.filter (R.Adj (Sum.inr y))).card := hdeg
      _ ≤ D * KL.card := Nat.mul_le_mul_left D hsub
  have hu_lt_KR : u_cur < D * KR.card := by
    have hKL_ne : KL.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have : KL.card = 0 := by rw [hemp]; rfl
      rw [this, mul_zero, zero_mul] at hlt; omega
    obtain ⟨x, hx⟩ := hKL_ne
    have hxK : Sum.inl x ∈ K := (Finset.mem_filter.mp hx).2
    have hdeg := hK_deg (Sum.inl x) hxK
    have hsub : (K.filter (R.Adj (Sum.inl x))).card ≤ KR.card := by
      have h1 : K.filter (R.Adj (Sum.inl x)) ⊆ KR.image Sum.inr := by
        intro v hv; have hv1 := (Finset.mem_filter.mp hv).1; have hb := hR_bip _ _ (Finset.mem_filter.mp hv).2
        cases v with
        | inr y => exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩
        | inl _ => simp at hb
      calc (K.filter (R.Adj (Sum.inl x))).card ≤ (KR.image Sum.inr).card := Finset.card_le_card h1
        _ = KR.card := Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj h)
    calc u_cur < D * (K.filter (R.Adj (Sum.inl x))).card := hdeg
      _ ≤ D * KR.card := Nat.mul_le_mul_left D hsub
  let A := min (m - 1) (max aR bR)
  let Bmax := max aR bR
  have h_thresh' : D * A * Bmax ≤ u_cur * (A + Bmax - 2) := h_thresh
  rcases hside with hL | hR
  · have hbil := bilinear_corner_le D u_cur KL.card KR.card A Bmax
      (le_min hL (le_trans hKL_le (le_max_left aR bR))) (le_trans hKR_le (le_max_right aR bR))
      (le_of_lt hu_lt_KL) (le_of_lt hu_lt_KR)
    have hge2 : 2 ≤ KL.card + KR.card := by omega
    have hge2' : 2 ≤ A + Bmax := by omega
    zify [hge2, hge2'] at hlt h_thresh' hbil
    linarith
  · have hbil := bilinear_corner_le D u_cur KR.card KL.card A Bmax
      (le_min hR (le_trans hKR_le (le_max_right aR bR))) (le_trans hKL_le (le_max_left aR bR))
      (le_of_lt hu_lt_KR) (le_of_lt hu_lt_KL)
    have hge2 : 2 ≤ KL.card + KR.card := by omega
    have hge2' : 2 ≤ A + Bmax := by omega
    zify [hge2, hge2'] at hlt h_thresh' hbil
    linarith

/-- Standalone 2-connectedness helper for dense bipartite graphs: if every pair on `B` has `>= 2`
common neighbors in `A` and every vertex in `A` has `>= 2` neighbors in `B` (with `|B| >= 2`),
then deleting `<= 1` vertex leaves a connected graph. -/
private lemma bip_common_nbr_2conn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hb2 : 2 ≤ b)
    (hcn : ∀ j1 j2 : Fin b, 2 ≤ ((Finset.univ.filter fun i : Fin a => G.Adj (Sum.inl i) (Sum.inr j1)) ∩
      (Finset.univ.filter fun i : Fin a => G.Adj (Sum.inl i) (Sum.inr j2))).card)
    (hdL : ∀ i : Fin a, 2 ≤ (Finset.univ.filter fun j : Fin b => G.Adj (Sum.inl i) (Sum.inr j)).card)
    (S_del : Finset (Fin a ⊕ Fin b)) (hSc : S_del.card ≤ 1) :
    (G.induce {w | w ∉ S_del}).Connected := by
  have hB_ex : ∃ j0 : Fin b, Sum.inr j0 ∉ S_del := by
    by_contra hall; push Not at hall
    have hle : b ≤ S_del.card := by
      calc b = (Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b)).card := by
            rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
        _ ≤ S_del.card := Finset.card_le_card fun z hz => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hall j
    omega
  obtain ⟨j0, hj0⟩ := hB_ex
  haveI : Nonempty {w : Fin a ⊕ Fin b // w ∉ S_del} := ⟨⟨Sum.inr j0, hj0⟩⟩
  let H := G.induce {w | w ∉ S_del}
  have hreach_B : ∀ j1 j2 : Fin b, (hj1 : Sum.inr j1 ∉ S_del) → (hj2 : Sum.inr j2 ∉ S_del) →
      H.Reachable ⟨Sum.inr j1, hj1⟩ ⟨Sum.inr j2, hj2⟩ := by
    intro j1 j2 hj1 hj2
    let M12 := (Finset.univ.filter fun i : Fin a => G.Adj (Sum.inl i) (Sum.inr j1)) ∩
      (Finset.univ.filter fun i : Fin a => G.Adj (Sum.inl i) (Sum.inr j2))
    have hM12 : 2 ≤ M12.card := hcn j1 j2
    have hex : ∃ i ∈ M12, Sum.inl i ∉ S_del := by
      by_contra hall; push Not at hall
      have hle : M12.card ≤ S_del.card := by
        calc M12.card = (M12.image (Sum.inl : Fin a → Fin a ⊕ Fin b)).card :=
              (Finset.card_image_of_injective _ Sum.inl_injective).symm
          _ ≤ S_del.card := Finset.card_le_card fun z hz => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; exact hall i hi
      omega
    obtain ⟨i, hi, hi_not⟩ := hex
    have h1 : H.Adj ⟨Sum.inr j1, hj1⟩ ⟨Sum.inl i, hi_not⟩ :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2.symm
    have h2 : H.Adj ⟨Sum.inl i, hi_not⟩ ⟨Sum.inr j2, hj2⟩ :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    exact h1.reachable.trans h2.reachable
  have hreach_j0 : ∀ u : {w : Fin a ⊕ Fin b // w ∉ S_del}, H.Reachable u ⟨Sum.inr j0, hj0⟩ := by
    rintro ⟨w, hw⟩
    cases w with
    | inr j => exact hreach_B j j0 hw hj0
    | inl i =>
      let Mi := Finset.univ.filter fun j : Fin b => G.Adj (Sum.inl i) (Sum.inr j)
      have hMi : 2 ≤ Mi.card := hdL i
      have hex : ∃ j ∈ Mi, Sum.inr j ∉ S_del := by
        by_contra hall; push Not at hall
        have hle : Mi.card ≤ S_del.card := by
          calc Mi.card = (Mi.image (Sum.inr : Fin b → Fin a ⊕ Fin b)).card :=
                (Finset.card_image_of_injective _ Sum.inr_injective).symm
            _ ≤ S_del.card := Finset.card_le_card fun z hz => by
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz; exact hall j hj
        omega
      obtain ⟨j, hj, hj_not⟩ := hex
      have hstep : H.Adj ⟨Sum.inl i, hw⟩ ⟨Sum.inr j, hj_not⟩ := (Finset.mem_filter.mp hj).2
      exact hstep.reachable.trans (hreach_B j j0 hj_not hj0)
  haveI : Nonempty ↑({w : Fin a ⊕ Fin b | w ∉ S_del}) := ⟨⟨Sum.inr j0, hj0⟩⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach_j0 u).trans (hreach_j0 v).symm

/-- At most one vertex in `B_good` can have `3 * w(y) > Bk_good` (via `BipGHLM` on `(A_good \ {z}) ⊕ B_good` + `KneserBounds`). -/
private lemma core_Bgood_atmost1 {a b aR bR m dA dB k_good : ℕ}
    (hm : 555 ≤ m) (hBipGHLM : BipGHLM_T) (hKneser : KneserBounds_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m 1)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisjC : ∀ v, ¬ inCycle C1 (fEmb v))
    (hnoMidC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = fEmb v}))
    (A_good : Finset (Fin aR)) (B_good : Finset (Fin bR))
    (hA_le : A_good.card ≤ m - 1)
    (hdeg_Bg : ∀ y ∈ B_good, dA ≤ (A_good.filter fun x => R.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdeg_Ag : ∀ x ∈ A_good, dB ≤ (B_good.filter fun y => R.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdA_cn : m + 2 ≤ 2 * dA) (hdB_ge2 : 2 ≤ dB) (hA_ge4 : 4 ≤ A_good.card) (hB_ge2 : 2 ≤ B_good.card)
    (hk3 : 3 ≤ k_good) (hk_leA : k_good + 1 ≤ dA - 1) (hk_leB : k_good + 1 ≤ dB) :
    letI : NeZero (m + 1) := ⟨by omega⟩
    let Bk_good := (m + 1) - k_good + 2 + (m + 1) / (k_good - 1)
    (B_good.filter fun y => Bk_good < 3 * (attachSet C1 (fEmb (Sum.inr y))).card).card ≤ 1 := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  let Bk_good := (m + 1) - k_good + 2 + (m + 1) / (k_good - 1)
  rw [Finset.card_le_one]
  intro y1 hy1 y2 hy2
  by_contra hne
  have hy1B : y1 ∈ B_good := (Finset.mem_filter.mp hy1).1
  have hy2B : y2 ∈ B_good := (Finset.mem_filter.mp hy2).1
  have hw1 : Bk_good < 3 * (attachSet C1 (fEmb (Sum.inr y1))).card := (Finset.mem_filter.mp hy1).2
  have hw2 : Bk_good < 3 * (attachSet C1 (fEmb (Sum.inr y2))).card := (Finset.mem_filter.mp hy2).2
  have hS1 : (attachSet C1 (fEmb (Sum.inr y1))).Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; rw [h0, Finset.card_empty] at hw1
    exact Nat.not_lt_zero Bk_good (by simpa using hw1)
  have hS2 : (attachSet C1 (fEmb (Sum.inr y2))).Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; rw [h0, Finset.card_empty] at hw2
    exact Nat.not_lt_zero Bk_good (by simpa using hw2)
  let N1 := A_good.filter fun x => R.Adj (Sum.inl x) (Sum.inr y1)
  let N2 := A_good.filter fun x => R.Adj (Sum.inl x) (Sum.inr y2)
  have hcn_pos : 0 < (N1 ∩ N2).card := by
    have hun := Finset.card_union_add_card_inter N1 N2
    have hle : (N1 ∪ N2).card ≤ A_good.card := Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have h1 : dA ≤ N1.card := hdeg_Bg y1 hy1B
    have h2 : dA ≤ N2.card := hdeg_Bg y2 hy2B
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcn_pos
  have hzA : z ∈ A_good := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1
  have hzy1 : R.Adj (Sum.inl z) (Sum.inr y1) := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
  have hzy2 : R.Adj (Sum.inl z) (Sum.inr y2) := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
  let Az := A_good.erase z
  let eA : Fin Az.card ≃ {x : Fin aR // x ∈ Az} := Az.equivFin.symm
  let eB : Fin B_good.card ≃ {y : Fin bR // y ∈ B_good} := B_good.equivFin.symm
  let toV : Fin Az.card ⊕ Fin B_good.card → Fin aR ⊕ Fin bR := fun
    | Sum.inl i => Sum.inl (eA i).val
    | Sum.inr j => Sum.inr (eB j).val
  have htoV_inj : Function.Injective toV := by
    intro u v huv; cases u <;> cases v <;> simp only [toV] at huv
    · exact congrArg Sum.inl (eA.injective (Subtype.ext (Sum.inl.inj huv)))
    · cases huv
    · cases huv
    · exact congrArg Sum.inr (eB.injective (Subtype.ext (Sum.inr.inj huv)))
  let Gg : SimpleGraph (Fin Az.card ⊕ Fin B_good.card) :=
    { Adj := fun u v => R.Adj (toV u) (toV v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGg_bip : ∀ u v, Gg.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h; cases u <;> cases v <;> exact hR_bip _ _ h
  have hAz_card : Az.card = A_good.card - 1 := Finset.card_erase_of_mem hzA
  have hab_g : 3 ≤ Az.card + B_good.card := by omega
  let y1' : Fin Az.card ⊕ Fin B_good.card := Sum.inr (eB.symm ⟨y1, hy1B⟩)
  let y2' : Fin Az.card ⊕ Fin B_good.card := Sum.inr (eB.symm ⟨y2, hy2B⟩)
  have hy12' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective (Sum.inr.inj h)))
  have hnot_adj' : ¬ Gg.Adj y1' y2' := fun h => by have := hGg_bip _ _ h; simp [y1', y2'] at this
  have hdeg_GgR : ∀ j : Fin B_good.card, dA - 1 ≤
      (Finset.univ.filter fun i : Fin Az.card => Gg.Adj (Sum.inl i) (Sum.inr j)).card := by
    intro j
    have h1 := hdeg_Bg (eB j).val (eB j).property
    have heq : (Finset.univ.filter fun i : Fin Az.card => Gg.Adj (Sum.inl i) (Sum.inr j)).card =
        (Az.filter fun x => R.Adj (Sum.inl x) (Sum.inr (eB j).val)).card := by
      refine Finset.card_bij (fun i _ => (eA i).val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨(eA i).property, (Finset.mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact eA.injective (Subtype.ext h)
      · intro x hx
        exact ⟨eA.symm ⟨x, (Finset.mem_filter.mp hx).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Gg, toV] using (Finset.mem_filter.mp hx).2⟩, by simp⟩
    have hsub : (A_good.filter fun x => R.Adj (Sum.inl x) (Sum.inr (eB j).val)).erase z ⊆
        Az.filter fun x => R.Adj (Sum.inl x) (Sum.inr (eB j).val) := by
      intro x hx; rw [Finset.mem_erase, Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩
    have her := Finset.pred_card_le_card_erase (s := A_good.filter fun x => R.Adj (Sum.inl x) (Sum.inr (eB j).val)) (a := z)
    have hle := Finset.card_le_card hsub
    omega
  have hdeg_GgL : ∀ i : Fin Az.card, dB ≤
      (Finset.univ.filter fun j : Fin B_good.card => Gg.Adj (Sum.inl i) (Sum.inr j)).card := by
    intro i
    have h1 := hdeg_Ag (eA i).val (Finset.mem_of_mem_erase (eA i).property)
    have heq : (Finset.univ.filter fun j : Fin B_good.card => Gg.Adj (Sum.inl i) (Sum.inr j)).card =
        (B_good.filter fun y => R.Adj (Sum.inl (eA i).val) (Sum.inr y)).card := by
      refine Finset.card_bij (fun j _ => (eB j).val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨(eB j).property, (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ h; exact eB.injective (Subtype.ext h)
      · intro y hy
        exact ⟨eB.symm ⟨y, (Finset.mem_filter.mp hy).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Gg, toV] using (Finset.mem_filter.mp hy).2⟩, by simp⟩
    omega
  have hGg_2conn_all : ∀ S_del : Finset (Fin Az.card ⊕ Fin B_good.card), S_del.card ≤ 1 →
      (Gg.induce {w | w ∉ S_del}).Connected := by
    intro S_del hSc
    refine bip_common_nbr_2conn Gg (by omega) (fun j1 j2 => ?_) (fun i => ?_) S_del hSc
    · let M1 := Finset.univ.filter fun i : Fin Az.card => Gg.Adj (Sum.inl i) (Sum.inr j1)
      let M2 := Finset.univ.filter fun i : Fin Az.card => Gg.Adj (Sum.inl i) (Sum.inr j2)
      have hun := Finset.card_union_add_card_inter M1 M2
      have hle : (M1 ∪ M2).card ≤ Az.card := by
        calc (M1 ∪ M2).card ≤ (Finset.univ : Finset (Fin Az.card)).card := Finset.card_le_univ _
          _ = Az.card := Finset.card_fin _
      have hd1 : dA - 1 ≤ M1.card := hdeg_GgR j1
      have hd2 : dA - 1 ≤ M2.card := hdeg_GgR j2
      change 2 ≤ (M1 ∩ M2).card; omega
    · have h1 := hdeg_GgL i; omega
  have hGg_conn : Gg.Connected := by
    have h0 := hGg_2conn_all ∅ (by simp)
    let e0 : (Fin Az.card ⊕ Fin B_good.card) ≃ {w : Fin Az.card ⊕ Fin B_good.card // w ∉ (∅ : Finset _)} :=
      { toFun := fun w => ⟨w, by simp⟩
        invFun := fun ⟨w, _⟩ => w
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact connected_of_equiv e0 (fun _ _ h => h) h0
  have hGg_2conn : ∀ v : Fin Az.card ⊕ Fin B_good.card, (Gg.induce {w | w ≠ v}).Connected := by
    intro v
    have h1 := hGg_2conn_all {v} (by simp)
    let e1 : {w : Fin Az.card ⊕ Fin B_good.card // w ≠ v} ≃
        {w : Fin Az.card ⊕ Fin B_good.card // w ∉ ({v} : Finset _)} :=
      { toFun := fun ⟨w, hw⟩ => ⟨w, by simpa using hw⟩
        invFun := fun ⟨w, hw⟩ => ⟨w, by simpa using hw⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact connected_of_equiv e1 (fun _ _ h => h) h1
  have hGg_deg : ∀ v : Fin Az.card ⊕ Fin B_good.card, v ≠ y1' → v ≠ y2' →
      k_good + 1 ≤ (Finset.univ.filter fun w : Fin Az.card ⊕ Fin B_good.card => Gg.Adj v w).card := by
    intro v _ _
    cases v with
    | inl i =>
      have h1 := hdeg_GgL i
      have hle : (Finset.univ.filter fun j : Fin B_good.card => Gg.Adj (Sum.inl i) (Sum.inr j)).card ≤
          (Finset.univ.filter fun w => Gg.Adj (Sum.inl i) w).card := by
        rw [← Finset.card_image_of_injective _ (Sum.inr_injective (α := Fin Az.card))]
        refine Finset.card_le_card fun w hw => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      exact le_trans hk_leB (le_trans h1 hle)
    | inr j =>
      have h1 := hdeg_GgR j
      have hle : (Finset.univ.filter fun i : Fin Az.card => Gg.Adj (Sum.inl i) (Sum.inr j)).card ≤
          (Finset.univ.filter fun w => Gg.Adj (Sum.inr j) w).card := by
        rw [← Finset.card_image_of_injective _ (Sum.inl_injective (β := Fin B_good.card))]
        refine Finset.card_le_card fun w hw => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.symm⟩
      exact le_trans hk_leA (le_trans h1 hle)
  obtain ⟨ℓ, hℓ2, hP_ex⟩ := hBipGHLM Az.card B_good.card hab_g Gg hGg_bip y1' y2' hy12' hnot_adj'
    ⟨hGg_conn.mono le_sup_left, fun v => (hGg_2conn v).mono (fun _ _ h => Or.inl h)⟩
    k_good (by omega) hGg_deg
  have hpaths : ∀ j : ℕ, j < k_good →
      ∃ P : R.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = ℓ + 2 * j ∧
        2 ≤ P.length ∧ P.length ≤ (if (Sum.inr y1 : Fin aR ⊕ Fin bR).isLeft = (Sum.inr y2 : Fin aR ⊕ Fin bR).isLeft then 2 * m - 4 else 2 * m - 3) := by
    intro j hj
    obtain ⟨P, hPp, hPl⟩ := hP_ex j hj
    let hom : Gg →g R := ⟨toV, fun h => h⟩
    let Q : R.Walk (Sum.inr y1) (Sum.inr y2) := (P.map hom).copy (by simp [hom, y1', toV]) (by simp [hom, y2', toV])
    have hQp : Q.IsPath := by
      have h1 : (P.map hom).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact hPp.support_nodup.map htoV_inj
      simpa [Q] using h1
    have hQl : Q.length = ℓ + 2 * j := by simp [Q, hPl]
    have hz_notQ : Sum.inl z ∉ Q.support := by
      intro hm'
      have : Sum.inl z ∈ (P.map hom).support := by simpa [Q] using hm'
      rw [SimpleGraph.Walk.support_map, List.mem_map] at this
      obtain ⟨w, _, hwz⟩ := this
      cases w with
      | inr _ => simp [hom, toV] at hwz
      | inl i => exact (Finset.mem_erase.mp (eA i).property).1 (Sum.inl.inj hwz)
    have heven : Q.length % 2 = 0 := (bip_walk_parity hR_bip Q).mpr rfl
    have hle : Q.length ≤ 2 * m - 4 := by
      by_contra hgt
      exact hR_free (Q.length / 2 + 1) (by omega)
        (cycle_of_path_and_common_nbr hzy1.symm hzy2 Q hQp hz_notQ (by omega) (by omega))
    refine ⟨Q, hQp, hQl, by omega, ?_⟩
    simp [hle]
  have hK1 := kneser_of_path_family (by omega) (by omega) hk3 hKneser hB_bip hB_no2m C1 fEmb hfSide hfAdj
    hfDisjC hnoMidC hpaths hS1 hS2
  have hK2 : 2 * (attachSet C1 (fEmb (Sum.inr y2))).card + (attachSet C1 (fEmb (Sum.inr y1))).card ≤ Bk_good := by
    have hpaths' : ∀ j : ℕ, j < k_good →
        ∃ P : R.Walk (Sum.inr y2) (Sum.inr y1), P.IsPath ∧ P.length = ℓ + 2 * j ∧
          2 ≤ P.length ∧ P.length ≤ (if (Sum.inr y2 : Fin aR ⊕ Fin bR).isLeft = (Sum.inr y1 : Fin aR ⊕ Fin bR).isLeft then 2 * m - 4 else 2 * m - 3) := by
      intro j hj; obtain ⟨P, hPp, hPl, h2, hle⟩ := hpaths j hj
      refine ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [h2], by simpa using hle⟩
    exact kneser_of_path_family (by omega) (by omega) hk3 hKneser hB_bip hB_no2m C1 fEmb hfSide hfAdj
      hfDisjC hnoMidC hpaths' hS2 hS1
  omega

/-- Almost-complete bipartite `BipGHLM` on `K_good - z` kill (closes `r = 1, d_1 = 1` for
`555 <= m <= 799` when `K` has one side `<= m - 1` and the other side `<= aR`). -/
private lemma core_close_by_Bgood_left {a b aR bR m D C lam steps w_cap tA tB M_max aK_min bK_min : ℕ}
    (hm : 555 ≤ m) (hD : 1 ≤ D)
    (hBipGHLM : BipGHLM_T) (hKneser : KneserBounds_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m 1)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisjC : ∀ v, ¬ inCycle C1 (fEmb v))
    (hnoMidC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hKL_le : (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card ≤ m - 1)
    (hKR_le : (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ 3 * m - 2)
    (hC_ge : lam * w_cap + steps * D ≤ C)
    (hw_cap : letI : NeZero (m + 1) := ⟨by omega⟩
      ∀ v ∈ K, (attachSet C1 (fEmb v)).card ≤ w_cap)
    (hK_phi : letI : NeZero (m + 1) := ⟨by omega⟩
      phi2Loc K (fun v => C - lam * (attachSet C1 (fEmb v)).card - steps * D) < D * bipEdgesInLoc R K)
    (hK_deg : let u_cur := C - lam * w_cap - steps * D
      ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (hM_spec : let u_cur := C - lam * w_cap - steps * D
      D * (m - 1) * (3 * m - 2) ≤ u_cur * (m - 1 + (3 * m - 2) - 2) + D * M_max)
    (haK_spec : let u_cur := C - lam * w_cap - steps * D
      ∀ aK bK : ℕ, aK ≤ m - 1 → bK ≤ 3 * m - 2 → u_cur < D * aK → u_cur < D * bK →
        u_cur * (aK + bK - 2) < D * aK * bK → aK_min ≤ aK ∧ bK_min ≤ bK)
    (hgood_arith :
      let A_bad_max := M_max / (tA + 1)
      let B_bad_max := M_max / (tB + 1)
      let B_good_min := bK_min - B_bad_max
      let d_kgood := min (aK_min - tB - A_bad_max) (bK_min - tA - B_bad_max)
      let k_good := d_kgood - 2
      let w_good := ((m + 1) - k_good + 2 + (m + 1) / (k_good - 1)) / 3
      A_bad_max + tB + 4 ≤ aK_min ∧
      B_bad_max + tA + 4 ≤ bK_min ∧
      m + 2 ≤ 2 * (aK_min - tB - A_bad_max) ∧
      3 ≤ k_good ∧
      2 ≤ B_good_min ∧
      w_good ≤ w_cap ∧
      2 * lam * w_cap + D * M_max < (B_good_min - 1) * lam * (w_cap - w_good)) :
    False := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  let u_cur := C - lam * w_cap - steps * D
  let u_step : Fin aR ⊕ Fin bR → ℕ := fun v => C - lam * (attachSet C1 (fEmb v)).card - steps * D
  let KL := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
  let KR := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
  have hKcard : K.card = KL.card + KR.card := card_eq_sides_sum K
  have hu_min : ∀ v ∈ K, u_cur ≤ u_step v := by
    intro v hv; have h1 := hw_cap v hv
    have h2 : lam * (attachSet C1 (fEmb v)).card ≤ lam * w_cap := Nat.mul_le_mul_left lam h1
    dsimp only [u_cur, u_step]; omega
  have hphi_ge : (K.card - 2) * u_cur ≤ phi2Loc K u_step := phi2Loc_ge_of_min K u_step u_cur (by omega) hu_min
  have hedges_le : bipEdgesInLoc R K ≤ KL.card * KR.card := bipEdgesInLoc_le_sides R K
  have hlt_ab : u_cur * (KL.card + KR.card - 2) < D * KL.card * KR.card := by
    have : (KL.card + KR.card - 2) * u_cur < D * (KL.card * KR.card) := by
      calc (KL.card + KR.card - 2) * u_cur = (K.card - 2) * u_cur := by rw [hKcard]
        _ ≤ phi2Loc K u_step := hphi_ge
        _ < D * bipEdgesInLoc R K := hK_phi
        _ ≤ D * (KL.card * KR.card) := Nat.mul_le_mul_left D hedges_le
    rwa [mul_comm, ← mul_assoc] at this
  -- `u_cur < D * KL.card` and `u_cur < D * KR.card`
  have hu_lt_KL : u_cur < D * KL.card := by
    have hne : KR.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have : KR.card = 0 := by rw [h]; rfl
      rw [this, mul_zero] at hlt_ab; omega
    obtain ⟨y, hy⟩ := hne
    have hdeg := hK_deg (Sum.inr y) (Finset.mem_filter.mp hy).2
    have hsub : (K.filter (R.Adj (Sum.inr y))).card ≤ KL.card := by
      have h1 : K.filter (R.Adj (Sum.inr y)) ⊆ KL.image Sum.inl := by
        intro v hv; have hv1 := (Finset.mem_filter.mp hv).1; have hb := hR_bip _ _ (Finset.mem_filter.mp hv).2
        cases v with
        | inl x => exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩
        | inr _ => simp at hb
      calc (K.filter (R.Adj (Sum.inr y))).card ≤ (KL.image Sum.inl).card := Finset.card_le_card h1
        _ = KL.card := Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)
    calc u_cur < D * (K.filter (R.Adj (Sum.inr y))).card := hdeg
      _ ≤ D * KL.card := Nat.mul_le_mul_left D hsub
  have hu_lt_KR : u_cur < D * KR.card := by
    have hne : KL.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have : KL.card = 0 := by rw [h]; rfl
      rw [this, mul_zero, zero_mul] at hlt_ab; omega
    obtain ⟨x, hx⟩ := hne
    have hdeg := hK_deg (Sum.inl x) (Finset.mem_filter.mp hx).2
    have hsub : (K.filter (R.Adj (Sum.inl x))).card ≤ KR.card := by
      have h1 : K.filter (R.Adj (Sum.inl x)) ⊆ KR.image Sum.inr := by
        intro v hv; have hv1 := (Finset.mem_filter.mp hv).1; have hb := hR_bip _ _ (Finset.mem_filter.mp hv).2
        cases v with
        | inr y => exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩
        | inl _ => simp at hb
      calc (K.filter (R.Adj (Sum.inl x))).card ≤ (KR.image Sum.inr).card := Finset.card_le_card h1
        _ = KR.card := Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj h)
    calc u_cur < D * (K.filter (R.Adj (Sum.inl x))).card := hdeg
      _ ≤ D * KR.card := Nat.mul_le_mul_left D hsub
  -- Bound missing edges `M := KL.card * KR.card - bipEdgesInLoc R K <= M_max`!
  let M := KL.card * KR.card - bipEdgesInLoc R K
  have hM_le : M ≤ M_max := by
    have hbil := bilinear_corner_le D u_cur KL.card KR.card (m - 1) (3 * m - 2)
      hKL_le hKR_le (le_of_lt hu_lt_KL) (le_of_lt hu_lt_KR)
    have hlt_e : (KL.card + KR.card - 2) * u_cur < D * bipEdgesInLoc R K := by
      calc (KL.card + KR.card - 2) * u_cur = (K.card - 2) * u_cur := by rw [hKcard]
        _ ≤ phi2Loc K u_step := hphi_ge
        _ < D * bipEdgesInLoc R K := hK_phi
    have hM_add : bipEdgesInLoc R K + M = KL.card * KR.card := Nat.add_sub_of_le hedges_le
    have hDM : D * bipEdgesInLoc R K + D * M = D * (KL.card * KR.card) := by
      rw [← Nat.mul_add, hM_add]
    have hge2 : 2 ≤ KL.card + KR.card := by omega
    have hge2' : 2 ≤ (m - 1) + (3 * m - 2) := by omega
    have h3 : D * M < D * M_max := by
      zify [hge2, hge2'] at hlt_e hDM hbil hM_spec ⊢
      linarith only [hlt_e, hDM, hbil, hM_spec]
    exact le_of_lt (lt_of_mul_lt_mul_left h3 (Nat.zero_le D))
  have hAB_mins : aK_min ≤ KL.card ∧ bK_min ≤ KR.card :=
    haK_spec KL.card KR.card hKL_le hKR_le hu_lt_KL hu_lt_KR hlt_ab
  let nonEdges := (KL ×ˢ KR).filter fun p => ¬ R.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hnonEdges_card : nonEdges.card = M := by
    let E_in := (KL ×ˢ KR).filter fun p => R.Adj (Sum.inl p.1) (Sum.inr p.2)
    have hE_eq : E_in.card = bipEdgesInLoc R K := by
      unfold bipEdgesInLoc
      congr 1; ext p
      simp only [E_in, KL, KR, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
    have hpart := card_filter_add_not (KL ×ˢ KR)
      (fun p => R.Adj (Sum.inl p.1) (Sum.inr p.2))
    rw [Finset.card_product] at hpart
    change E_in.card + nonEdges.card = KL.card * KR.card at hpart
    rw [hE_eq] at hpart; omega
  let nonDegA : Fin aR → ℕ := fun x => (KR.filter fun y => ¬ R.Adj (Sum.inl x) (Sum.inr y)).card
  let nonDegB : Fin bR → ℕ := fun y => (KL.filter fun x => ¬ R.Adj (Sum.inl x) (Sum.inr y)).card
  have hsum_nonA : ∑ x ∈ KL, nonDegA x = M := by
    rw [← hnonEdges_card]
    have : nonEdges = KL.biUnion (fun x => (KR.filter fun y => ¬ R.Adj (Sum.inl x) (Sum.inr y)).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [nonEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hna⟩; exact ⟨x, hx, y, ⟨hy, hna⟩, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', hna⟩, hpair⟩
        cases hpair; exact ⟨⟨hx', hy'⟩, hna⟩
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_image_of_injective _ (fun y1 y2 h => congrArg Prod.snd h)]
    · intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨y2, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.fst h2).symm
  have hsum_nonB : ∑ y ∈ KR, nonDegB y = M := by
    rw [← hnonEdges_card]
    have : nonEdges = KR.biUnion (fun y => (KL.filter fun x => ¬ R.Adj (Sum.inl x) (Sum.inr y)).image (fun x => (x, y))) := by
      ext ⟨x, y⟩
      simp only [nonEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hna⟩; exact ⟨y, hy, x, ⟨hx, hna⟩, rfl⟩
      · rintro ⟨y', hy', x', ⟨hx', hna⟩, hpair⟩
        cases hpair; exact ⟨⟨hx', hy'⟩, hna⟩
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_image_of_injective _ (fun x1 x2 h => congrArg Prod.fst h)]
    · intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨x2, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (congrArg Prod.snd h2).symm
  let A_bad := KL.filter fun x => tA < nonDegA x
  let A_good := KL.filter fun x => nonDegA x ≤ tA
  let B_bad := KR.filter fun y => tB < nonDegB y
  let B_good := KR.filter fun y => nonDegB y ≤ tB
  have hA_bad_le : A_bad.card ≤ M_max / (tA + 1) := by
    have h1 : A_bad.card * (tA + 1) ≤ M := by
      rw [← hsum_nonA]
      calc A_bad.card * (tA + 1) = ∑ _ ∈ A_bad, (tA + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ A_bad, nonDegA x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ KL, nonDegA x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans h1 hM_le)
  have hB_bad_le : B_bad.card ≤ M_max / (tB + 1) := by
    have h1 : B_bad.card * (tB + 1) ≤ M := by
      rw [← hsum_nonB]
      calc B_bad.card * (tB + 1) = ∑ _ ∈ B_bad, (tB + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ B_bad, nonDegB y := Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
        _ ≤ ∑ y ∈ KR, nonDegB y := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans h1 hM_le)
  have hA_split : KL.card = A_good.card + A_bad.card := by
    have h := card_filter_add_not KL (fun x => nonDegA x ≤ tA)
    have heq : KL.filter (fun x => ¬ nonDegA x ≤ tA) = A_bad := by
      ext x; simp only [A_bad, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [heq] at h; exact h.symm
  have hB_split : KR.card = B_good.card + B_bad.card := by
    have h := card_filter_add_not KR (fun y => nonDegB y ≤ tB)
    have heq : KR.filter (fun y => ¬ nonDegB y ≤ tB) = B_bad := by
      ext y; simp only [B_bad, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [heq] at h; exact h.symm
  obtain ⟨hAb_ok, hBb_ok, hcn_ok, hkg3, hBg2, hwg_le, hgain_gt⟩ := hgood_arith
  have hAg_le : A_good.card ≤ KL.card := Finset.card_le_card (Finset.filter_subset _ _)
  have haK_ge : aK_min ≤ KL.card := hAB_mins.1
  have hbK_ge : bK_min ≤ KR.card := hAB_mins.2
  let d_kgood := min (aK_min - tB - M_max / (tA + 1)) (bK_min - tA - M_max / (tB + 1))
  let k_good := d_kgood - 2
  let Bk_good := (m + 1) - k_good + 2 + (m + 1) / (k_good - 1)
  let w_good := Bk_good / 3
  -- Degree lower bounds inside `A_good × B_good`!
  have hdeg_Bg : ∀ y ∈ B_good, aK_min - tB - M_max / (tA + 1) ≤
      (A_good.filter fun x => R.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro y hy
    have hnon : nonDegB y ≤ tB := (Finset.mem_filter.mp hy).2
    have h1 : A_good.card ≤ (A_good.filter fun x => R.Adj (Sum.inl x) (Sum.inr y)).card + nonDegB y := by
      have hpart := card_filter_add_not A_good
        (fun x => R.Adj (Sum.inl x) (Sum.inr y))
      have hsub : A_good.filter (fun x => ¬ R.Adj (Sum.inl x) (Sum.inr y)) ⊆
          KL.filter (fun x => ¬ R.Adj (Sum.inl x) (Sum.inr y)) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub
      change (A_good.filter (fun x => ¬ R.Adj (Sum.inl x) (Sum.inr y))).card ≤ nonDegB y at hle
      omega
    omega
  have hdeg_Ag : ∀ x ∈ A_good, bK_min - tA - M_max / (tB + 1) ≤
      (B_good.filter fun y => R.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro x hx
    have hnon : nonDegA x ≤ tA := (Finset.mem_filter.mp hx).2
    have h1 : B_good.card ≤ (B_good.filter fun y => R.Adj (Sum.inl x) (Sum.inr y)).card + nonDegA x := by
      have hpart := card_filter_add_not B_good
        (fun y => R.Adj (Sum.inl x) (Sum.inr y))
      have hsub : B_good.filter (fun y => ¬ R.Adj (Sum.inl x) (Sum.inr y)) ⊆
          KR.filter (fun y => ¬ R.Adj (Sum.inl x) (Sum.inr y)) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub
      change (B_good.filter (fun y => ¬ R.Adj (Sum.inl x) (Sum.inr y))).card ≤ nonDegA x at hle
      omega
    omega
  -- Show AT MOST ONE `y ∈ B_good` has `3 * w(y) > Bk_good` via standalone `core_Bgood_atmost1`!
  have hatmost1 : (B_good.filter fun y => Bk_good < 3 * (attachSet C1 (fEmb (Sum.inr y))).card).card ≤ 1 :=
    core_Bgood_atmost1 hm hBipGHLM hKneser hB_bip hB_no2m C1 hR_bip hR_free fEmb hfSide hfAdj
      hfDisjC hnoMidC A_good B_good (le_trans hAg_le hKL_le) hdeg_Bg hdeg_Ag hcn_ok
      (by omega) (by omega) (by omega) hkg3
      (by dsimp only [k_good, d_kgood] at hkg3 ⊢; omega)
      (by dsimp only [k_good, d_kgood] at hkg3 ⊢; omega)
  -- Now lower-bound `phi2Loc K u_step` using the `>= B_good.card - 1` vertices with `w <= w_good`!
  let Bg_ok := B_good.filter fun y => 3 * (attachSet C1 (fEmb (Sum.inr y))).card ≤ Bk_good
  have hBg_ok_card : bK_min - M_max / (tB + 1) - 1 ≤ Bg_ok.card := by
    have hpart := card_filter_add_not B_good
      (fun y => 3 * (attachSet C1 (fEmb (Sum.inr y))).card ≤ Bk_good)
    have hneg : B_good.filter (fun y => ¬ 3 * (attachSet C1 (fEmb (Sum.inr y))).card ≤ Bk_good) =
        B_good.filter (fun y => Bk_good < 3 * (attachSet C1 (fEmb (Sum.inr y))).card) := by
      ext y; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at hpart
    change Bg_ok.card + (B_good.filter fun y => Bk_good < 3 * (attachSet C1 (fEmb (Sum.inr y))).card).card = B_good.card at hpart
    omega
  let S_ok : Finset (Fin aR ⊕ Fin bR) := Bg_ok.image Sum.inr
  have hS_ok_sub : S_ok ⊆ K := by
    intro v hv; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2
  have hS_ok_card : S_ok.card = Bg_ok.card := Finset.card_image_of_injective _ Sum.inr_injective
  have hu_ok : ∀ v ∈ S_ok, u_cur + lam * (w_cap - w_good) ≤ u_step v := by
    intro v hv; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have h3 := (Finset.mem_filter.mp hy).2
    have hwy : (attachSet C1 (fEmb (Sum.inr y))).card ≤ w_good := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    dsimp only [u_cur, u_step]
    have h1 : lam * (attachSet C1 (fEmb (Sum.inr y))).card ≤ lam * w_good := Nat.mul_le_mul_left lam hwy
    have h2 : lam * w_good + lam * (w_cap - w_good) = lam * w_cap := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hwg_le]
    omega
  have hsum_K_ge : K.card * u_cur + S_ok.card * (lam * (w_cap - w_good)) ≤ ∑ v ∈ K, u_step v := by
    rw [← Finset.sum_sdiff hS_ok_sub]
    have h1 : (K \ S_ok).card * u_cur ≤ ∑ v ∈ K \ S_ok, u_step v := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv => hu_min v (Finset.mem_sdiff.mp hv).1
    have h2 : S_ok.card * (u_cur + lam * (w_cap - w_good)) ≤ ∑ v ∈ S_ok, u_step v := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hu_ok
    have hsd : (K \ S_ok).card + S_ok.card = K.card := Finset.card_sdiff_add_card_eq_card hS_ok_sub
    have hEq : K.card * u_cur + S_ok.card * (lam * (w_cap - w_good)) =
        (K \ S_ok).card * u_cur + S_ok.card * (u_cur + lam * (w_cap - w_good)) := by
      rw [← hsd]; ring
    rw [hEq]
    exact Nat.add_le_add h1 h2
  have htop2_le : ((K.offDiag.image (fun p => u_step p.1 + u_step p.2)).max.getD 0) ≤
      2 * (u_cur + lam * w_cap) := by
    have hne : (K.offDiag.image (fun p => u_step p.1 + u_step p.2)).Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
      exact ⟨u_step x + u_step y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
    obtain ⟨mv, hmv⟩ := Finset.max_of_nonempty hne
    rw [hmv]; dsimp only [Option.getD]
    obtain ⟨⟨p, q⟩, _, hpq⟩ := Finset.mem_image.mp (Finset.mem_of_max hmv)
    dsimp only at hpq
    have hup : u_step p ≤ u_cur + lam * w_cap := by dsimp only [u_step, u_cur]; omega
    have huq : u_step q ≤ u_cur + lam * w_cap := by dsimp only [u_step, u_cur]; omega
    omega
  have hphi_lower : (K.card - 2) * u_cur + S_ok.card * (lam * (w_cap - w_good)) ≤
      phi2Loc K u_step + 2 * lam * w_cap := by
    unfold phi2Loc
    have hmul_sub : (K.card - 2) * u_cur + 2 * u_cur = K.card * u_cur := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hassoc : 2 * (u_cur + lam * w_cap) = 2 * u_cur + 2 * lam * w_cap := by ring
    omega
  -- Combine with `phi2Loc K u_step < D * bipEdgesInLoc R K <= D * KL.card * KR.card` and bilinear corner bound!
  have hbil := bilinear_corner_le D u_cur KL.card KR.card (m - 1) (3 * m - 2)
    hKL_le hKR_le (le_of_lt hu_lt_KL) (le_of_lt hu_lt_KR)
  have hge_gain : (bK_min - M_max / (tB + 1) - 1) * (lam * (w_cap - w_good)) ≤
      S_ok.card * (lam * (w_cap - w_good)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK2 : 2 ≤ KL.card + KR.card := by omega
  have hAB2 : 2 ≤ (m - 1) + (3 * m - 2) := by omega
  rw [hKcard] at hphi_lower
  have hfinal_lt : (KL.card + KR.card - 2) * u_cur +
      (bK_min - M_max / (tB + 1) - 1) * (lam * (w_cap - w_good)) <
      D * (KL.card * KR.card) + 2 * lam * w_cap := by
    calc _ ≤ (KL.card + KR.card - 2) * u_cur + S_ok.card * (lam * (w_cap - w_good)) :=
          Nat.add_le_add_left hge_gain _
      _ ≤ phi2Loc K u_step + 2 * lam * w_cap := hphi_lower
      _ < D * bipEdgesInLoc R K + 2 * lam * w_cap := Nat.add_lt_add_right hK_phi _
      _ ≤ D * (KL.card * KR.card) + 2 * lam * w_cap :=
          Nat.add_le_add_right (Nat.mul_le_mul_left D hedges_le) _
  have hgain_assoc : 2 * lam * w_cap + D * M_max <
      (bK_min - M_max / (tB + 1) - 1) * (lam * (w_cap - w_good)) := by
    rw [← mul_assoc]; exact hgain_gt
  zify [hK2, hAB2] at hfinal_lt hbil hM_spec hgain_assoc
  linarith only [hfinal_lt, hbil, hM_spec, hgain_assoc]

/-- Swap left and right sides of a bipartite graph. -/
private def swapGraph {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : SimpleGraph (Fin b ⊕ Fin a) :=
  { Adj := fun u v => G.Adj u.swap v.swap
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }

/-- Swap a `CycleObj` to the swapped bipartite graph (`x'(i) = y(i)`, `y'(i) = x(i + 1)`). -/
private def CycleObj.swap {a b m d : ℕ} {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d) :
    CycleObj (swapGraph B) m d where
  x := C.y
  y := fun i => C.x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩
  hx := C.hy
  hy := fun i j hij => by
    have h1 := Fin.mk.inj (C.hx hij)
    have hi := i.isLt; have hj := j.isLt
    have hL : 0 < m + d := by omega
    have hi' : (i.val + 1) % (m + d) = if i.val + 1 < m + d then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h1' : i.val + 1 = m + d := by omega
        rw [h1', Nat.mod_self]
    have hj' : (j.val + 1) % (m + d) = if j.val + 1 < m + d then j.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h2' : j.val + 1 = m + d := by omega
        rw [h2', Nat.mod_self]
    rw [hi', hj'] at h1; split_ifs at h1 <;> exact Fin.ext (by omega)
  hxy := fun i => C.hyx i
  hyx := fun i => C.hxy ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩

private lemma attachSet_swap_card {a b m d : ℕ} [NeZero (m + d)]
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d) (v : Fin a ⊕ Fin b) :
    (attachSet C.swap v.swap).card = (attachSet C v).card := by
  have hL : 0 < m + d := NeZero.pos (m + d)
  cases v with
  | inl u =>
    change (attachSet C.swap (Sum.inr u)).card = (attachSet C (Sum.inl u)).card
    unfold attachSet
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change B.Adj (Sum.inr (C.y (zFin j))) (Sum.inl u) ↔ B.Adj (Sum.inl u) (Sum.inr (C.y (zFin j)))
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | inr w =>
    change (attachSet C.swap (Sum.inl w)).card = (attachSet C (Sum.inr w)).card
    unfold attachSet
    refine Finset.card_bij (fun j _ => j + (1 : ZMod (m + d))) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hval : zFin (j + (1 : ZMod (m + d))) = ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩ := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        rw [ZMod.val_add, h1, Nat.add_mod_mod]
      rw [hval]
      change B.Adj (Sum.inr w) (Sum.inl (C.x ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩)) at hj
      exact hj.symm
    · intro j1 _ j2 _ heq; exact add_right_cancel heq
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨i - (1 : ZMod (m + d)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel i 1⟩
      have hval : (⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩ : Fin (m + d)) = zFin i := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        have h2 : ((i - (1 : ZMod (m + d))) + (1 : ZMod (m + d))).val = i.val := by rw [sub_add_cancel]
        rw [ZMod.val_add, h1, Nat.add_mod_mod] at h2; exact h2
      change B.Adj (Sum.inr w) (Sum.inl (C.x ⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩))
      rw [hval]; exact hi.symm

/-- Side-symmetric wrapper for `core_close_by_Bgood_left`: uses `JacksonVZ(b)` to show
`KL.card <= m - 1 ∨ KR.card <= m - 1`, and applies `core_close_by_Bgood_left` directly or on the
swapped graph! -/
private lemma core_close_by_Bgood {a b aR bR m D C lam steps w_cap tA tB M_max aK_min bK_min : ℕ}
    (hm : 555 ≤ m) (hD : 1 ≤ D)
    (hBipGHLM : BipGHLM_T) (hKneser : KneserBounds_T) (hJVZ : JacksonVZ_T)
    (haR_le : aR ≤ 3 * m - 2) (hbR_le : bR ≤ 3 * m - 2)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m 1)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisjC : ∀ v, ¬ inCycle C1 (fEmb v))
    (hnoMidC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hC_ge : lam * w_cap + steps * D ≤ C)
    (hw_cap : letI : NeZero (m + 1) := ⟨by omega⟩
      ∀ v ∈ K, (attachSet C1 (fEmb v)).card ≤ w_cap)
    (hK_phi : letI : NeZero (m + 1) := ⟨by omega⟩
      phi2Loc K (fun v => C - lam * (attachSet C1 (fEmb v)).card - steps * D) < D * bipEdgesInLoc R K)
    (hK_deg : let u_cur := C - lam * w_cap - steps * D
      ∀ v ∈ K, u_cur < D * (K.filter (R.Adj v)).card)
    (h_vz : let u_cur := C - lam * w_cap - steps * D
      D * ((m + 3) / 2 - 1) ≤ u_cur)
    (hM_spec : let u_cur := C - lam * w_cap - steps * D
      D * (m - 1) * (3 * m - 2) ≤ u_cur * (m - 1 + (3 * m - 2) - 2) + D * M_max)
    (haK_spec : let u_cur := C - lam * w_cap - steps * D
      ∀ aK bK : ℕ, aK ≤ m - 1 → bK ≤ 3 * m - 2 → u_cur < D * aK → u_cur < D * bK →
        u_cur * (aK + bK - 2) < D * aK * bK → aK_min ≤ aK ∧ bK_min ≤ bK)
    (hgood_arith :
      let A_bad_max := M_max / (tA + 1)
      let B_bad_max := M_max / (tB + 1)
      let B_good_min := bK_min - B_bad_max
      let d_kgood := min (aK_min - tB - A_bad_max) (bK_min - tA - B_bad_max)
      let k_good := d_kgood - 2
      let w_good := ((m + 1) - k_good + 2 + (m + 1) / (k_good - 1)) / 3
      A_bad_max + tB + 4 ≤ aK_min ∧
      B_bad_max + tA + 4 ≤ bK_min ∧
      m + 2 ≤ 2 * (aK_min - tB - A_bad_max) ∧
      3 ≤ k_good ∧
      2 ≤ B_good_min ∧
      w_good ≤ w_cap ∧
      2 * lam * w_cap + D * M_max < (B_good_min - 1) * lam * (w_cap - w_good)) :
    False := by
  letI : NeZero (m + 1) := ⟨by omega⟩
  have hdeg_vz : ∀ v ∈ K, (m + 3) / 2 ≤ (K.filter (R.Adj v)).card := by
    intro v hv; have h1 := hK_deg v hv
    have h2 : (m + 3) / 2 - 1 < (K.filter (R.Adj v)).card := by nlinarith
    omega
  rcases vz_min_side_le (by omega) hJVZ hR_bip hR_free K hK_conn hK_2conn hdeg_vz with hL | hR
  · have hKR_le : (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ 3 * m - 2 := by
      calc _ ≤ (Finset.univ : Finset (Fin bR)).card := Finset.card_filter_le _ _
        _ = bR := Finset.card_fin bR
        _ ≤ 3 * m - 2 := hbR_le
    exact core_close_by_Bgood_left hm hD hBipGHLM hKneser hB_bip hB_no2m C1 hR_bip hR_free
      fEmb hfSide hfAdj hfDisjC hnoMidC K hK4 hL hKR_le hC_ge hw_cap hK_phi hK_deg
      hM_spec haK_spec hgood_arith
  · -- Swap Left and Right via `swapGraph` and `CycleObj.swap`!
    let B' := swapGraph B
    let R' := swapGraph R
    let K' : Finset (Fin bR ⊕ Fin aR) := K.image Sum.swap
    let fEmb' : (Fin bR ⊕ Fin aR) ↪ (Fin b ⊕ Fin a) :=
      ⟨fun v => (fEmb v.swap).swap, fun u v h =>
        (Equiv.sumComm (Fin bR) (Fin aR)).injective (fEmb.injective ((Equiv.sumComm (Fin a) (Fin b)).injective h))⟩
    have hB'_bip : ∀ u v, B'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h; dsimp only [B', swapGraph] at h; have h1 := hB_bip u.swap v.swap h; cases u <;> cases v <;> simp at h1 ⊢
    have hR'_bip : ∀ u v, R'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h; dsimp only [R', swapGraph] at h; have h1 := hR_bip u.swap v.swap h; cases u <;> cases v <;> simp at h1 ⊢
    have hB'_no2m : ¬ (cycleGraph (2 * m) ⊑ B') := fun h =>
      hB_no2m (h.trans ⟨⟨⟨Sum.swap, fun h1 => h1⟩, (Equiv.sumComm (Fin b) (Fin a)).injective⟩⟩)
    have hR'_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R') := fun k' hk' h =>
      hR_free k' hk' (h.trans ⟨⟨⟨Sum.swap, fun h1 => h1⟩, (Equiv.sumComm (Fin bR) (Fin aR)).injective⟩⟩)
    have hfSide' : ∀ v, (fEmb' v).isLeft ↔ v.isLeft := by
      intro v; dsimp only [fEmb']
      cases v with
      | inl y =>
        have h1 := hfSide (Sum.inr y)
        change (fEmb (Sum.inr y)).swap.isLeft = true ↔ true = true
        cases h : fEmb (Sum.inr y) with
        | inl x0 => exfalso; have := h1.mp (by rw [h]; rfl); cases this
        | inr y0 => exact Iff.rfl
      | inr x =>
        have h1 := hfSide (Sum.inl x)
        change (fEmb (Sum.inl x)).swap.isLeft = true ↔ false = true
        cases h : fEmb (Sum.inl x) with
        | inl x0 => exact Iff.rfl
        | inr y0 => exfalso; have := h1.mpr rfl; rw [h] at this; cases this
    have hfDisj' : ∀ v, ¬ inCycle C1.swap (fEmb' v) := by
      intro v hm'
      apply hfDisjC v.swap
      change inCycle C1.swap (fEmb v.swap).swap at hm'
      cases h : fEmb v.swap with
      | inl u =>
        rw [h] at hm'; dsimp only [Sum.swap, inCycle, CycleObj.rightSet, CycleObj.swap] at hm'
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm'
        exact Finset.mem_image.mpr ⟨⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, hi⟩
      | inr w =>
        rw [h] at hm'; dsimp only [Sum.swap, inCycle, CycleObj.leftSet, CycleObj.swap] at hm'
        exact hm'
    have hswap_inj1 : Function.Injective (Sum.swap : Fin aR ⊕ Fin bR → Fin bR ⊕ Fin aR) :=
      fun u v h => by simpa using congrArg Sum.swap h
    have hswap_inj2 : Function.Injective (Sum.swap : Fin bR ⊕ Fin aR → Fin aR ⊕ Fin bR) :=
      fun u v h => by simpa using congrArg Sum.swap h
    have hswap_injB : Function.Injective (Sum.swap : Fin b ⊕ Fin a → Fin a ⊕ Fin b) :=
      fun u v h => by simpa using congrArg Sum.swap h
    have hnoMid' : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + 1 →
        ¬ (cycleGraph (2 * k') ⊑ B'.induce {z | inCycle C1.swap z ∨ z = fEmb' v}) := by
      intro v k' hk1 hk2 hcyc
      have hcopy : B'.induce {z | inCycle C1.swap z ∨ z = fEmb' v} ⊑
          B.induce {z | inCycle C1 z ∨ z = fEmb v.swap} := by
        refine ⟨⟨⟨fun z => ⟨z.val.swap, ?_⟩, fun h => h⟩, fun u w h => Subtype.ext (hswap_injB (congrArg Subtype.val h))⟩⟩
        rcases z.property with hzC | hzv
        · left; cases h : z.val with
          | inl y => rw [h] at hzC; exact hzC
          | inr x =>
            rw [h] at hzC; dsimp only [inCycle, CycleObj.rightSet, CycleObj.swap] at hzC
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzC
            exact Finset.mem_image.mpr ⟨⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, hi⟩
        · right; rw [hzv]; exact Sum.swap_swap (fEmb v.swap)
      exact hnoMidC v.swap k' hk1 hk2 (hcyc.trans hcopy)
    have hK'4 : 4 ≤ K'.card := by rw [Finset.card_image_of_injective _ hswap_inj1]; exact hK4
    have hK'L : (Finset.univ.filter fun y : Fin bR => Sum.inl y ∈ K').card ≤ m - 1 := by
      have heq : (Finset.univ.filter fun y : Fin bR => Sum.inl y ∈ K') =
          (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K) := by
        ext y; simp only [K', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨v, hv, he⟩ => by cases v <;> simp at he; subst he; exact hv,
               fun hy => ⟨Sum.inr y, hy, rfl⟩⟩
      rw [heq]; exact hR
    have hK'R : (Finset.univ.filter fun x : Fin aR => Sum.inr x ∈ K').card ≤ 3 * m - 2 := by
      calc _ ≤ (Finset.univ : Finset (Fin aR)).card := Finset.card_filter_le _ _
        _ = aR := Finset.card_fin aR
        _ ≤ 3 * m - 2 := haR_le
    have hw_eq : ∀ v : Fin bR ⊕ Fin aR,
        (attachSet C1.swap (fEmb' v)).card = (attachSet C1 (fEmb v.swap)).card := fun v =>
      attachSet_swap_card C1 (fEmb v.swap)
    have hw_cap' : ∀ v ∈ K', (attachSet C1.swap (fEmb' v)).card ≤ w_cap := by
      intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      rw [hw_eq]; simpa using hw_cap w hw
    have hphi' : phi2Loc K' (fun v => C - lam * (attachSet C1.swap (fEmb' v)).card - steps * D) <
        D * bipEdgesInLoc R' K' := by
      have hphi_eq : phi2Loc K' (fun v => C - lam * (attachSet C1.swap (fEmb' v)).card - steps * D) =
          phi2Loc K (fun v => C - lam * (attachSet C1 (fEmb v)).card - steps * D) := by
        unfold phi2Loc
        have hsum : ∑ v ∈ K', (C - lam * (attachSet C1.swap (fEmb' v)).card - steps * D) =
            ∑ w ∈ K, (C - lam * (attachSet C1 (fEmb w)).card - steps * D) := by
          rw [Finset.sum_image (fun _ _ _ _ h => hswap_inj1 h)]
          refine Finset.sum_congr rfl fun w _ => by rw [hw_eq]; simp
        have himg : (K'.offDiag.image (fun p =>
            (C - lam * (attachSet C1.swap (fEmb' p.1)).card - steps * D) +
            (C - lam * (attachSet C1.swap (fEmb' p.2)).card - steps * D))) =
            (K.offDiag.image (fun p =>
            (C - lam * (attachSet C1 (fEmb p.1)).card - steps * D) +
            (C - lam * (attachSet C1 (fEmb p.2)).card - steps * D))) := by
          ext n; simp only [Finset.mem_image, Finset.mem_offDiag]
          constructor
          · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
            obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hv1
            obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.mp hv2
            refine ⟨(w1, w2), ⟨hw1, hw2, fun h => hne (congrArg Sum.swap h)⟩, ?_⟩
            rw [hw_eq, hw_eq]; simp
          · rintro ⟨⟨w1, w2⟩, ⟨hw1, hw2, hne⟩, rfl⟩
            refine ⟨(w1.swap, w2.swap), ⟨Finset.mem_image_of_mem _ hw1, Finset.mem_image_of_mem _ hw2,
              fun h => hne (hswap_inj1 h)⟩, ?_⟩
            rw [hw_eq, hw_eq]; simp
        rw [hsum, himg]
      have hedges_eq : bipEdgesInLoc R' K' = bipEdgesInLoc R K := by
        unfold bipEdgesInLoc
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, K', Finset.mem_image] at hp ⊢
          obtain ⟨w1, hw1, h1⟩ := hp.1; obtain ⟨w2, hw2, h2⟩ := hp.2.1
          have h1' : w1 = Sum.inr p.1 := by cases w1 <;> simp at h1; subst h1; rfl
          have h2' : w2 = Sum.inl p.2 := by cases w2 <;> simp at h2; subst h2; rfl
          exact ⟨h2' ▸ hw2, h1' ▸ hw1, hp.2.2.symm⟩
        · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_image.mpr ⟨Sum.inr q.2, hq.2.1, rfl⟩,
            Finset.mem_image.mpr ⟨Sum.inl q.1, hq.1, rfl⟩, hq.2.2.symm⟩, rfl⟩
      rw [hphi_eq, hedges_eq]; exact hK_phi
    have hdeg' : ∀ v ∈ K', C - lam * w_cap - steps * D < D * (K'.filter (R'.Adj v)).card := by
      intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have hcard : (K'.filter (R'.Adj w.swap)).card = (K.filter (R.Adj w)).card := by
        refine Finset.card_bij (fun z _ => z.swap) ?_ (fun _ _ _ _ h => hswap_inj2 h) ?_
        · intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
          exact Finset.mem_filter.mpr ⟨by simpa using hu, by simpa [R', swapGraph] using (Finset.mem_filter.mp hz).2⟩
        · intro u hu
          exact ⟨u.swap, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hu).1,
            by simpa [R', swapGraph] using (Finset.mem_filter.mp hu).2⟩, by simp⟩
      rw [hcard]; exact hK_deg w hw
    exact core_close_by_Bgood_left hm hD hBipGHLM hKneser hB'_bip hB'_no2m C1.swap hR'_bip hR'_free
      fEmb' hfSide' (fun u v h => by
        change B.Adj (fEmb u.swap).swap.swap (fEmb v.swap).swap.swap
        rw [Sum.swap_swap, Sum.swap_swap]
        exact hfAdj u.swap v.swap h) hfDisj' hnoMid' K' hK'4 hK'L hK'R hC_ge
      hw_cap' hphi' hdeg' hM_spec haK_spec hgood_arith

/-! ### Part 5: Recursive Core-Iteration Drivers (`r = 1`, `r = 2`, `r = 3`) and Case Closures -/

private def r1StepState (L D C lam : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, w => (C - lam * w, w)
  | n + 1, w =>
    let (u_prev, _) := r1StepState L D C lam n w
    let k := u_prev / D - 1
    let Bk := L - k + 2 + L / (k - 1)
    let w_new := Bk / 3
    (C - lam * w_new - (n + 1) * D, w_new)

private lemma r1StepState_fst (L D C lam steps w : ℕ) :
    (r1StepState L D C lam steps w).1 = C - lam * (r1StepState L D C lam steps w).2 - steps * D := by
  cases steps with
  | zero => simp [r1StepState]
  | succ n => simp only [r1StepState]

/-- Generic 3-connected core re-extraction on any subset `S ⊆ Fin aR ⊕ Fin bR` with raised floor `u_new`. -/
private lemma reextract_core {aR bR D u_new : ℕ} (hD : 1 ≤ D) (hu2D : 2 * D ≤ u_new)
    (hTop2 : Top2CoreEngine_T)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin aR ⊕ Fin bR)) (u : Fin aR ⊕ Fin bR → ℕ)
    (hS3 : 3 ≤ S.card) (humin : ∀ v ∈ S, u_new ≤ u v)
    (hphi : phi2Loc S u < D * bipEdgesInLoc R S) :
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      K' ⊆ S ∧ 4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2Loc K' u < D * bipEdgesInLoc R K' ∧
      ∀ v ∈ K', u_new < D * (K'.filter (R.Adj v)).card := by
  obtain ⟨e, heL, heR, _⟩ := reindex_bip_finset R hR_bip S
  let a1 := (Finset.univ.filter fun u : Fin aR => Sum.inl u ∈ S).card
  let b1 := (Finset.univ.filter fun v : Fin bR => Sum.inr v ∈ S).card
  have hab1 : 3 ≤ a1 + b1 := by
    have := Fintype.card_congr e; simp [Fintype.card_sum, Fintype.card_coe] at this; omega
  let G1 : SimpleGraph (Fin a1 ⊕ Fin b1) :=
    { Adj := fun x y => R.Adj (e x).val (e y).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hG1_bip : ∀ x y, G1.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
    intro x y h; have hb := hR_bip _ _ h
    cases x with
    | inl i =>
      have hi := heL i
      cases y with
      | inl j => have hj := heL j; cases hu : (e (Sum.inl i)).val <;> cases hv : (e (Sum.inl j)).val <;> simp [hu, hv] at hi hj hb
      | inr j => exact Or.inl ⟨rfl, rfl⟩
    | inr i =>
      have hi := heR i
      cases y with
      | inl j => exact Or.inr ⟨rfl, rfl⟩
      | inr j => have hj := heR j; cases hu : (e (Sum.inr i)).val <;> cases hv : (e (Sum.inr j)).val <;> simp [hu, hv] at hi hj hb
  let fL : Fin a1 → Fin aR := fun i => match h : (e (Sum.inl i)).val with
    | Sum.inl x => x
    | Sum.inr _ => False.elim (by have := heL i; rw [h] at this; simp at this)
  let fR : Fin b1 → Fin bR := fun j => match h : (e (Sum.inr j)).val with
    | Sum.inr y => y
    | Sum.inl _ => False.elim (by have := heR j; rw [h] at this; simp at this)
  have hfL_eq : ∀ i : Fin a1, (e (Sum.inl i)).val = Sum.inl (fL i) := by
    intro i; dsimp only [fL]; split
    · rename_i x hx; exact hx
    · rename_i y hy; exact False.elim (by have := heL i; rw [hy] at this; simp at this)
  have hfR_eq : ∀ j : Fin b1, (e (Sum.inr j)).val = Sum.inr (fR j) := by
    intro j; dsimp only [fR]; split
    · rename_i y hy; exact hy
    · rename_i x hx; exact False.elim (by have := heR j; rw [hx] at this; simp at this)
  have hfL_inj : Function.Injective fL := fun i1 i2 h =>
    Sum.inl.inj (e.injective (Subtype.ext (by rw [hfL_eq i1, hfL_eq i2, h])))
  have hfR_inj : Function.Injective fR := fun j1 j2 h =>
    Sum.inr.inj (e.injective (Subtype.ext (by rw [hfR_eq j1, hfR_eq j2, h])))
  let u1 : Fin a1 ⊕ Fin b1 → ℕ := fun z => u (e z).val
  have hu1_min : ∀ z, u_new ≤ u1 z := fun z => humin (e z).val (e z).property
  have hphi_eq : phi2Loc (Finset.univ : Finset (Fin a1 ⊕ Fin b1)) u1 = phi2Loc S u := by
    unfold phi2Loc
    have hsum : ∑ z : Fin a1 ⊕ Fin b1, u1 z = ∑ v ∈ S, u v :=
      Finset.sum_bij (fun z _ => (e z).val) (fun z _ => (e z).property)
        (fun _ _ _ _ h => e.injective (Subtype.ext h))
        (fun v hv => ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    have himg : ((Finset.univ : Finset (Fin a1 ⊕ Fin b1)).offDiag.image (fun p => u1 p.1 + u1 p.2)) =
        (S.offDiag.image (fun p => u p.1 + u p.2)) := by
      ext m0; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((e z1).val, (e z2).val), ⟨(e z1).property, (e z2).property,
          fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        exact ⟨(e.symm ⟨v1, hv1⟩, e.symm ⟨v2, hv2⟩),
          fun h => hne (congrArg Subtype.val (e.symm.injective h)), by simp [u1]⟩
    rw [hsum, himg]
  have hedges_eq : bipEdgesInLoc G1 Finset.univ = bipEdgesInLoc R S := by
    unfold bipEdgesInLoc
    refine Finset.card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(hfL_eq p.1) ▸ (e (Sum.inl p.1)).property, (hfR_eq p.2) ▸ (e (Sum.inr p.2)).property,
        by simpa [G1, hfL_eq p.1, hfR_eq p.2] using hp⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (hfL_inj (congrArg Prod.fst heq)) (hfR_inj (congrArg Prod.snd heq))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let q1 := e.symm ⟨Sum.inl q.1, hq.1⟩; let q2 := e.symm ⟨Sum.inr q.2, hq.2.1⟩
      have hq1L : q1.isLeft := by
        cases h : q1 with | inl _ => rfl | inr j => have := heR j; rw [← h] at this; simp [q1] at this
      have hq2R : q2.isRight := by
        cases h : q2 with | inr _ => rfl | inl i => have := heL i; rw [← h] at this; simp [q2] at this
      cases h1 : q1 with
      | inr _ => simp [h1] at hq1L
      | inl i =>
        cases h2 : q2 with
        | inl _ => simp [h2] at hq2R
        | inr j =>
          have hi_val : (e (Sum.inl i)).val = Sum.inl q.1 := by rw [← h1]; simp [q1]
          have hj_val : (e (Sum.inr j)).val = Sum.inr q.2 := by rw [← h2]; simp [q2]
          have hfLi : fL i = q.1 := Sum.inl.inj ((hfL_eq i).symm.trans hi_val)
          have hfRj : fR j = q.2 := Sum.inr.inj ((hfR_eq j).symm.trans hj_val)
          refine ⟨(i, j), ?_, Prod.ext hfLi hfRj⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, G1, hi_val, hj_val]; exact hq.2.2
  obtain ⟨K2, hK2_4, hK2_c, hK2_2c, hK2_3c, hK2_phi, hK2_deg⟩ :=
    hTop2.1 D a1 b1 u_new hD hu2D hab1 G1 hG1_bip u1 hu1_min (by rw [hphi_eq, hedges_eq]; exact hphi)
  let K' : Finset (Fin aR ⊕ Fin bR) := K2.image (fun z => (e z).val)
  have hK'sub : K' ⊆ S := by intro v hv; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (e z).property
  have hK'card : K'.card = K2.card := Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h))
  let eK' : (K' : Set (Fin aR ⊕ Fin bR)) ≃ (K2 : Set (Fin a1 ⊕ Fin b1)) :=
    { toFun := fun ⟨v, hv⟩ => ⟨e.symm ⟨v, hK'sub hv⟩, by
        obtain ⟨z, hz1, hz2⟩ := Finset.mem_image.mp hv
        have : e.symm ⟨v, hK'sub hv⟩ = z := e.injective (Subtype.ext (by simpa using hz2.symm))
        rwa [this]⟩
      invFun := fun ⟨z, hz⟩ => ⟨(e z).val, Finset.mem_image_of_mem _ hz⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ => Subtype.ext (by simp) }
  have heK'_val : ∀ x : (K' : Set (Fin aR ⊕ Fin bR)), (e (eK' x).val).val = x.val := fun ⟨_, _⟩ => by simp [eK']
  refine ⟨K', hK'sub, by omega,
    connected_of_equiv eK' (fun x y h => by
      change R.Adj (e (eK' x).val).val (e (eK' y).val).val at h
      rwa [heK'_val x, heK'_val y] at h) hK2_c,
    fun x => by
      let ev2 : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x} ≃
          {z : (K2 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x} :=
        { toFun := fun ⟨z, hz⟩ => ⟨eK' z, fun h => hz (eK'.injective h)⟩
          invFun := fun ⟨z, hz⟩ => ⟨eK'.symm z, fun h => hz (by rw [← h, eK'.apply_symm_apply])⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.symm_apply_apply z)
          right_inv := fun ⟨z, _⟩ => Subtype.ext (eK'.apply_symm_apply z) }
      exact connected_of_equiv ev2 (fun p q h => by
        change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
        rwa [heK'_val p.val, heK'_val q.val] at h) (hK2_2c (eK' x)),
    fun x y hxy => by
      let ev3 : {z : (K' : Set (Fin aR ⊕ Fin bR)) // z ≠ x ∧ z ≠ y} ≃
          {z : (K2 : Set (Fin a1 ⊕ Fin b1)) // z ≠ eK' x ∧ z ≠ eK' y} :=
        { toFun := fun w => ⟨eK' w.val, ⟨fun h => w.property.1 (eK'.injective h), fun h => w.property.2 (eK'.injective h)⟩⟩
          invFun := fun w => ⟨eK'.symm w.val, ⟨fun h => w.property.1 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h'),
            fun h => w.property.2 (by have h' := congrArg eK' h; rwa [eK'.apply_symm_apply] at h')⟩⟩
          left_inv := fun w => Subtype.ext (eK'.symm_apply_apply w.val)
          right_inv := fun w => Subtype.ext (eK'.apply_symm_apply w.val) }
      exact connected_of_equiv ev3 (fun p q h => by
        change R.Adj (e (eK' p.val).val).val (e (eK' q.val).val).val at h
        rwa [heK'_val p.val, heK'_val q.val] at h) (hK2_3c (eK' x) (eK' y) (fun h => hxy (eK'.injective h))),
    ?_, ?_⟩
  · have hphi_eq' : phi2Loc K' u = phi2Loc K2 u1 := by
      unfold phi2Loc
      have hsum : ∑ v ∈ K', u v = ∑ z ∈ K2, u1 z :=
        Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))
      have himg : (K'.offDiag.image (fun p => u p.1 + u p.2)) =
          (K2.offDiag.image (fun p => u1 p.1 + u1 p.2)) := by
        ext m0; simp only [Finset.mem_image, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
          obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hv1
          obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hv2
          exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun q => (e q).val) h)⟩, rfl⟩
        · rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
          exact ⟨((e z1).val, (e z2).val), ⟨Finset.mem_image_of_mem _ hz1,
            Finset.mem_image_of_mem _ hz2, fun h => hne (e.injective (Subtype.ext h))⟩, rfl⟩
      rw [hsum, himg]
    have hedges_eq' : bipEdgesInLoc R K' = bipEdgesInLoc G1 K2 := by
      unfold bipEdgesInLoc; symm
      refine Finset.card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(hfL_eq p.1) ▸ Finset.mem_image_of_mem _ hp.1, (hfR_eq p.2) ▸ Finset.mem_image_of_mem _ hp.2.1,
          by simpa [G1, hfL_eq p.1, hfR_eq p.2] using hp.2.2⟩
      · intro p1 _ p2 _ heq; exact Prod.ext (hfL_inj (congrArg Prod.fst heq)) (hfR_inj (congrArg Prod.snd heq))
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨z1, hz1, hz1_eq⟩ := Finset.mem_image.mp hq.1
        obtain ⟨z2, hz2, hz2_eq⟩ := Finset.mem_image.mp hq.2.1
        cases z1 with
        | inr j => have := heR j; rw [hz1_eq] at this; simp at this
        | inl i =>
          cases z2 with
          | inl i' => have := heL i'; rw [hz2_eq] at this; simp at this
          | inr j =>
            have hfLi : fL i = q.1 := Sum.inl.inj ((hfL_eq i).symm.trans hz1_eq)
            have hfRj : fR j = q.2 := Sum.inr.inj ((hfR_eq j).symm.trans hz2_eq)
            refine ⟨(i, j), ?_, Prod.ext hfLi hfRj⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, G1, hz1_eq, hz2_eq]
            exact ⟨hz1, hz2, hq.2.2⟩
    rw [hphi_eq', hedges_eq']; exact hK2_phi
  · intro v hv; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    have hd2 := hK2_deg z hz
    have hcard_eq : (K'.filter (R.Adj (e z).val)).card = (K2.filter (G1.Adj z)).card := by
      symm; refine Finset.card_bij (fun w _ => (e w).val) ?_ (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2⟩
      · intro w hw; obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
        exact ⟨w1, Finset.mem_filter.mpr ⟨hw1, (Finset.mem_filter.mp hw).2⟩, rfl⟩
    rw [hcard_eq]; exact hd2

/-- Iterate `single_cycle_core_step` `steps` times on a single cycle `C1`. -/
private lemma iter_r1_core {a b aR bR m d D C lam w_max : ℕ}
    (hm : 10 ≤ m) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hBipGHLM : BipGHLM_T) (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisjC : ∀ v, ¬ inCycle C1 (fEmb v))
    (hnoMidC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = fEmb v}))
    (hw_init : letI : NeZero (m + d) := ⟨by omega⟩
      ∀ v : Fin aR ⊕ Fin bR, (attachSet C1 (fEmb v)).card ≤ w_max)
    (habR : 3 ≤ aR + bR)
    (hphi_init : letI : NeZero (m + d) := ⟨by omega⟩
      phi2Loc (Finset.univ : Finset (Fin aR ⊕ Fin bR))
        (fun v => C - lam * (attachSet C1 (fEmb v)).card) < D * bipEdgesInLoc R Finset.univ)
    (steps : ℕ)
    (hge4D : ∀ t : ℕ, t < steps → 4 * D ≤ (r1StepState (m + d) D C lam t w_max).1)
    (hge2D : 2 * D ≤ C - lam * w_max) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let st := r1StepState (m + d) D C lam steps w_max
    ∃ K : Finset (Fin aR ⊕ Fin bR),
      4 ≤ K.card ∧
      (∀ v ∈ K, (attachSet C1 (fEmb v)).card ≤ st.2) ∧
      (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2Loc K (fun v => C - lam * (attachSet C1 (fEmb v)).card - steps * D) < D * bipEdgesInLoc R K ∧
      ∀ v ∈ K, st.1 < D * (K.filter (R.Adj v)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  induction steps with
  | zero =>
    have hu_min0 : ∀ v : Fin aR ⊕ Fin bR, C - lam * w_max ≤ C - lam * (attachSet C1 (fEmb v)).card := by
      intro v; have := Nat.mul_le_mul_left lam (hw_init v); omega
    obtain ⟨K0, hK4, hc, h2c, h3c, hphi, hdeg⟩ :=
      hTop2.1 D aR bR (C - lam * w_max) hD hge2D habR R hR_bip
        (fun v => C - lam * (attachSet C1 (fEmb v)).card) hu_min0 hphi_init
    refine ⟨K0, hK4, fun v _ => hw_init v, hc, h2c, h3c, ?_, hdeg⟩
    simpa [Nat.zero_mul, Nat.sub_zero] using hphi
  | succ n ih =>
    obtain ⟨Kn, hK4, hwn, hc, h2c, h3c, hphi, hdeg⟩ := ih (fun t ht => hge4D t (by omega))
    let stn := r1StepState (m + d) D C lam n w_max
    have h4Dn : 4 * D ≤ stn.1 := hge4D n (by omega)
    have humin_n : ∀ v ∈ Kn, stn.1 ≤ C - lam * (attachSet C1 (fEmb v)).card - n * D := by
      intro v hv
      have h1 := Nat.mul_le_mul_left lam (hwn v hv)
      have hst_eq : stn.1 = C - lam * stn.2 - n * D := by
        cases n with
        | zero => simp [stn, r1StepState]
        | succ k => simp [stn, r1StepState]
      dsimp only [stn] at h1 hst_eq ⊢; omega
    obtain ⟨Kn1, _, hK4', h3w', hc', h2c', h3c', hphi', hdeg'⟩ :=
      single_cycle_core_step hm hd hD h4Dn hBipGHLM hKneser hTop2 hB_bip hB_no2m C1
        hR_bip hR_free fEmb hfSide hfAdj hfDisjC hnoMidC Kn
        (fun v => C - lam * (attachSet C1 (fEmb v)).card - n * D)
        hK4 hc h2c h3c humin_n hphi hdeg
    have hk_eq : stn.1 / D + 1 - 2 = stn.1 / D - 1 := by omega
    have hw_new : ∀ v ∈ Kn1, (attachSet C1 (fEmb v)).card ≤ (r1StepState (m + d) D C lam (n + 1) w_max).2 := by
      intro v hv
      have h3 := h3w' v hv
      dsimp only [r1StepState]
      rw [← hk_eq]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hfn_eq : (fun v => C - lam * (attachSet C1 (fEmb v)).card - n * D - D) =
        (fun v => C - lam * (attachSet C1 (fEmb v)).card - (n + 1) * D) := by
      funext v; rw [Nat.sub_sub, Nat.add_mul, one_mul]
    rw [hfn_eq] at hphi'
    let st1 := r1StepState (m + d) D C lam (n + 1) w_max
    by_cases hst_ge : 2 * D ≤ st1.1
    · have humin_1 : ∀ v ∈ Kn1, st1.1 ≤ C - lam * (attachSet C1 (fEmb v)).card - (n + 1) * D := by
        intro v hv
        have h1 := Nat.mul_le_mul_left lam (hw_new v hv)
        dsimp only [st1, r1StepState] at h1 ⊢; omega
      obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
        reextract_core hD hst_ge hTop2 hR_bip Kn1 _ (by omega) humin_1 hphi'
      exact ⟨K', hK'4, fun v hv => hw_new v (hK'sub hv), hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩
    · exact ⟨Kn1, hK4', hw_new, hc', h2c', h3c', hphi', fun v hv =>
        lt_of_le_of_lt (by dsimp only [st1, stn] at hst_ge h4Dn ⊢; omega) (hdeg' v hv)⟩

/-- One sequential 2-cycle refinement round (`D = 1`): refines on `C1` then `C2`, subtracting `2`
from `u(v)` and raising the floor to `u_next`! -/
private lemma r2_one_round {a b aR bR m d1 d2 c0 w_cap off u_cur u_next : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hu_lo : 6 ≤ u_cur) (hunext_lo : 2 ≤ u_next)
    (hBipGHLM : BipGHLM_T) (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisj1 : ∀ v, ¬ inCycle C1 (fEmb v)) (hfDisj2 : ∀ v, ¬ inCycle C2 (fEmb v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = fEmb v}))
    (hnoMid2 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C2 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK_3conn : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hK_umin : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      ∀ v ∈ K, u_cur ≤ c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap - off)
    (hK_phi : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      phi2Loc K (fun v => c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap - off) <
        1 * bipEdgesInLoc R K)
    (hK_deg : ∀ v ∈ K, u_cur < 1 * (K.filter (R.Adj v)).card)
    (hstep_arith :
      let B1 := (m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)
      let B2 := (m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)
      u_next ≤ c0 - (B1 / 3 + B2 / 3) - (off + 2)) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      (∀ v ∈ K', u_next ≤ c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap - (off + 2)) ∧
      phi2Loc K' (fun v => c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap - (off + 2)) <
        1 * bipEdgesInLoc R K' ∧
      ∀ v ∈ K', u_next < 1 * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  let u0 : Fin aR ⊕ Fin bR → ℕ := fun v =>
    c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap - off
  obtain ⟨K1, hK1_sub, hK1_4, hK1_w1, hK1_c, hK1_2c, hK1_3c, hK1_phi, hK1_deg⟩ :=
    single_cycle_core_step hm hd1 (le_refl 1) (by omega : 4 * 1 ≤ u_cur)
      hBipGHLM hKneser hTop2 hB_bip hB_no2m C1 hR_bip hR_free fEmb hfSide hfAdj hfDisj1 hnoMid1
      K u0 hK4 hK_conn hK_2conn hK_3conn hK_umin hK_phi hK_deg
  have hK1_umin : ∀ v ∈ K1, u_cur - 1 ≤ u0 v - 1 := fun v hv => Nat.sub_le_sub_right (hK_umin v (hK1_sub hv)) 1
  obtain ⟨K2, hK2_sub, hK2_4, hK2_w2, _, _, _, hK2_phi, _⟩ :=
    single_cycle_core_step hm hd2 (le_refl 1) (by omega : 4 * 1 ≤ u_cur - 1)
      hBipGHLM hKneser hTop2 hB_bip hB_no2m C2 hR_bip hR_free fEmb hfSide hfAdj hfDisj2 hnoMid2
      K1 (fun v => u0 v - 1) hK1_4 hK1_c hK1_2c hK1_3c hK1_umin hK1_phi hK1_deg
  have hfn2 : (fun v => u0 v - 1 - 1) = (fun v => c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap - (off + 2)) := by
    funext v; dsimp only [u0]; omega
  rw [hfn2] at hK2_phi
  have hK2_umin : ∀ v ∈ K2, u_next ≤ c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap - (off + 2) := by
    intro v hv
    have hw1 := hK1_w1 v (hK2_sub hv); have hw2 := hK2_w2 v hv
    have h1 : (attachSet C1 (fEmb v)).card ≤ ((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3 := by
      have ht1 : u_cur / 1 + 1 - 2 = u_cur - 1 := by omega
      have ht2 : (u_cur - 1) - 1 = u_cur - 2 := by omega
      have h1' : (attachSet C1 (fEmb v)).card * 3 ≤ (m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2) := by
        rw [ht1, ht2] at hw1; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1'
    have h2 : (attachSet C2 (fEmb v)).card ≤ ((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3 := by
      have ht1 : (u_cur - 1) / 1 + 1 - 2 = u_cur - 2 := by omega
      have ht2 : (u_cur - 2) - 1 = u_cur - 3 := by omega
      have h2' : (attachSet C2 (fEmb v)).card * 3 ≤ (m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3) := by
        rw [ht1, ht2] at hw2; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h2'
    have hmin_le : min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card) w_cap ≤
        ((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3 +
        ((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3 :=
      le_trans (min_le_left _ _) (Nat.add_le_add h1 h2)
    dsimp only at hstep_arith; omega
  obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
    reextract_core (le_refl 1) (by omega) hTop2 hR_bip K2 _ (by omega) hK2_umin hK2_phi
  exact ⟨K', hK'4, hK'c, hK'2c, hK'3c, fun v hv => hK2_umin v (hK'sub hv), hK'phi, hK'deg⟩

/-- One sequential 3-cycle refinement round (`D = 1`): refines on `C1`, `C2`, then `C3`, subtracting `3`
from `u(v)` and raising the floor to `u_next`! -/
private lemma r3_one_round {a b aR bR m d1 d2 d3 c0 w_cap off u_cur u_next : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3)
    (hu_lo : 7 ≤ u_cur) (hunext_lo : 2 ≤ u_next)
    (hBipGHLM : BipGHLM_T) (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2) (C3 : CycleObj B m d3)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k' : ℕ, m ≤ k' → ¬ (cycleGraph (2 * k') ⊑ R))
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDisj1 : ∀ v, ¬ inCycle C1 (fEmb v))
    (hfDisj2 : ∀ v, ¬ inCycle C2 (fEmb v))
    (hfDisj3 : ∀ v, ¬ inCycle C3 (fEmb v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = fEmb v}))
    (hnoMid2 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C2 z ∨ z = fEmb v}))
    (hnoMid3 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d3 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C3 z ∨ z = fEmb v}))
    (K : Finset (Fin aR ⊕ Fin bR))
    (hK4 : 4 ≤ K.card)
    (hK_conn : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin aR ⊕ Fin bR)),
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK_3conn : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y →
      ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hK_umin : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      letI : NeZero (m + d3) := ⟨by omega⟩
      ∀ v ∈ K, u_cur ≤ c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
        (attachSet C3 (fEmb v)).card) w_cap - off)
    (hK_phi : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      letI : NeZero (m + d3) := ⟨by omega⟩
      phi2Loc K (fun v => c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
        (attachSet C3 (fEmb v)).card) w_cap - off) < 1 * bipEdgesInLoc R K)
    (hK_deg : ∀ v ∈ K, u_cur < 1 * (K.filter (R.Adj v)).card)
    (hstep_arith :
      let B1 := (m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)
      let B2 := (m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)
      let B3 := (m + d3) - (u_cur - 3) + 2 + (m + d3) / (u_cur - 4)
      u_next ≤ c0 - (B1 / 3 + B2 / 3 + B3 / 3) - (off + 3)) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    letI : NeZero (m + d3) := ⟨by omega⟩
    ∃ K' : Finset (Fin aR ⊕ Fin bR),
      4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      (∀ v ∈ K', u_next ≤ c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
        (attachSet C3 (fEmb v)).card) w_cap - (off + 3)) ∧
      phi2Loc K' (fun v => c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
        (attachSet C3 (fEmb v)).card) w_cap - (off + 3)) < 1 * bipEdgesInLoc R K' ∧
      ∀ v ∈ K', u_next < 1 * (K'.filter (R.Adj v)).card := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  letI : NeZero (m + d3) := ⟨by omega⟩
  let u0 : Fin aR ⊕ Fin bR → ℕ := fun v =>
    c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
      (attachSet C3 (fEmb v)).card) w_cap - off
  obtain ⟨K1, hK1_sub, hK1_4, hK1_w1, hK1_c, hK1_2c, hK1_3c, hK1_phi, hK1_deg⟩ :=
    single_cycle_core_step hm hd1 (le_refl 1) (by omega : 4 * 1 ≤ u_cur)
      hBipGHLM hKneser hTop2 hB_bip hB_no2m C1 hR_bip hR_free fEmb hfSide hfAdj hfDisj1 hnoMid1
      K u0 hK4 hK_conn hK_2conn hK_3conn hK_umin hK_phi hK_deg
  have hK1_umin : ∀ v ∈ K1, u_cur - 1 ≤ u0 v - 1 := fun v hv => Nat.sub_le_sub_right (hK_umin v (hK1_sub hv)) 1
  obtain ⟨K2, hK2_sub, hK2_4, hK2_w2, hK2_c, hK2_2c, hK2_3c, hK2_phi, hK2_deg⟩ :=
    single_cycle_core_step hm hd2 (le_refl 1) (by omega : 4 * 1 ≤ u_cur - 1)
      hBipGHLM hKneser hTop2 hB_bip hB_no2m C2 hR_bip hR_free fEmb hfSide hfAdj hfDisj2 hnoMid2
      K1 (fun v => u0 v - 1) hK1_4 hK1_c hK1_2c hK1_3c hK1_umin hK1_phi hK1_deg
  have hK2_umin : ∀ v ∈ K2, u_cur - 2 ≤ u0 v - 1 - 1 := fun v hv =>
    by have := hK1_umin v (hK2_sub hv); omega
  obtain ⟨K3, hK3_sub, hK3_4, hK3_w3, _, _, _, hK3_phi, _⟩ :=
    single_cycle_core_step hm hd3 (le_refl 1) (by omega : 4 * 1 ≤ u_cur - 2)
      hBipGHLM hKneser hTop2 hB_bip hB_no2m C3 hR_bip hR_free fEmb hfSide hfAdj hfDisj3 hnoMid3
      K2 (fun v => u0 v - 1 - 1) hK2_4 hK2_c hK2_2c hK2_3c hK2_umin hK2_phi hK2_deg
  have hfn3 : (fun v => u0 v - 1 - 1 - 1) = (fun v =>
      c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
        (attachSet C3 (fEmb v)).card) w_cap - (off + 3)) := by
    funext v; dsimp only [u0]; omega
  rw [hfn3] at hK3_phi
  have hK3_umin : ∀ v ∈ K3, u_next ≤ c0 - min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
      (attachSet C3 (fEmb v)).card) w_cap - (off + 3) := by
    intro v hv
    have hw1 := hK1_w1 v (hK2_sub (hK3_sub hv)); have hw2 := hK2_w2 v (hK3_sub hv); have hw3 := hK3_w3 v hv
    have h1 : (attachSet C1 (fEmb v)).card ≤ ((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3 := by
      have ht1 : u_cur / 1 + 1 - 2 = u_cur - 1 := by omega
      have ht2 : (u_cur - 1) - 1 = u_cur - 2 := by omega
      have h1' : (attachSet C1 (fEmb v)).card * 3 ≤ (m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2) := by
        rw [ht1, ht2] at hw1; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1'
    have h2 : (attachSet C2 (fEmb v)).card ≤ ((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3 := by
      have ht1 : (u_cur - 1) / 1 + 1 - 2 = u_cur - 2 := by omega
      have ht2 : (u_cur - 2) - 1 = u_cur - 3 := by omega
      have h2' : (attachSet C2 (fEmb v)).card * 3 ≤ (m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3) := by
        rw [ht1, ht2] at hw2; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h2'
    have h3 : (attachSet C3 (fEmb v)).card ≤ ((m + d3) - (u_cur - 3) + 2 + (m + d3) / (u_cur - 4)) / 3 := by
      have ht1 : (u_cur - 2) / 1 + 1 - 2 = u_cur - 3 := by omega
      have ht2 : (u_cur - 3) - 1 = u_cur - 4 := by omega
      have h3' : (attachSet C3 (fEmb v)).card * 3 ≤ (m + d3) - (u_cur - 3) + 2 + (m + d3) / (u_cur - 4) := by
        rw [ht1, ht2] at hw3; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h3'
    have hmin_le : min ((attachSet C1 (fEmb v)).card + (attachSet C2 (fEmb v)).card +
        (attachSet C3 (fEmb v)).card) w_cap ≤
        ((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3 +
        ((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3 +
        ((m + d3) - (u_cur - 3) + 2 + (m + d3) / (u_cur - 4)) / 3 :=
      le_trans (min_le_left _ _) (Nat.add_le_add (Nat.add_le_add h1 h2) h3)
    exact le_trans hstep_arith (Nat.sub_le_sub_right (Nat.sub_le_sub_left hmin_le c0) (off + 3))
  obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
    reextract_core (le_refl 1) (by omega) hTop2 hR_bip K3 _ (by omega) hK3_umin hK3_phi
  exact ⟨K', hK'4, hK'c, hK'2c, hK'3c, fun v hv => hK3_umin v (hK'sub hv), hK'phi, hK'deg⟩

/-! ### Part 6: `CycleBounds` Wrappers, Edge Partitions, and `r = 1` Closure -/

private abbrev CycleBounds_T : Prop :=
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      2 * (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if d ≤ m - 2 then 4 * L + (m - 2 - d) * L else 4 * L) ∧
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ S : Finset (Fin L),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
        (⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      S.card ≤ 2 * (L / (d + 3)) + min 2 (L % (d + 3))) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))

private lemma cycle_internal_le {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hCycB : CycleBounds_T) {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C : CycleObj B m d)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inCycle C z})) :
    2 * (Finset.univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.leftSet ∧ p.2 ∈ C.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      if d ≤ m - 2 then 4 * (m + d) + (m - 2 - d) * (m + d) else 4 * (m + d) := by
  let L := m + d
  let G := pullbackBip B C.x C.y C.hx C.hy
  have hG_bip := pullbackBip_isBip B hB_bip C.x C.y C.hx C.hy
  have hG_copy : G ⊑ B.induce {z | inCycle C z} := by
    refine ⟨⟨⟨fun z => match z with
      | Sum.inl i => ⟨Sum.inl (C.x i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      | Sum.inr j => ⟨Sum.inr (C.y j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg Sum.inl (C.hx (Sum.inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg Sum.inr (C.hy (Sum.inr.inj (congrArg Subtype.val huv)))
  have hG_noMid : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G) :=
    fun k hk1 hk2 h => hnoMid k hk1 hk2 (h.trans hG_copy)
  have h1 := hCycB.1 m d hm hd G hG_bip C.hxy C.hyx hG_noMid
  have hcard_eq : (Finset.univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.leftSet ∧ p.2 ∈ C.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _), hp⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (C.hx (congrArg Prod.fst heq)) (C.hy (congrArg Prod.snd heq))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq.1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq.2.1
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hi hj⟩
      show B.Adj (Sum.inl (C.x i)) (Sum.inr (C.y j)); rw [hi, hj]; exact hq.2.2
  rw [hcard_eq]; exact h1

private lemma cycle_attach_le {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hCycB : CycleBounds_T) {B : SimpleGraph (Fin a ⊕ Fin b)}
    (C : CycleObj B m d) (v : Fin a ⊕ Fin b) (hv : ¬ inCycle C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inCycle C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (attachSet C v).card ≤ 2 * ((m + d) / (d + 3)) + min 2 ((m + d) % (d + 3)) := by
  letI : NeZero (m + d) := ⟨by omega⟩
  have hcard : (attachSet C v).card = ((attachSet C v).image zFin).card :=
    (Finset.card_image_of_injective _ zFin_injective).symm
  rw [hcard]
  refine hCycB.2.1 m d hm hd ((attachSet C v).image zFin) ?_
  intro x hx t ht2 htd hx2
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z2, hz2, hz2eq⟩ := Finset.mem_image.mp hx2
  have hstep := attachSet_forb_step hm hd C v hv hnoMid z hz t ht2 htd
  have hzeq : z2 = (((z.val + t) % (m + d) : ℕ) : ZMod (m + d)) := by
    apply ZMod.val_injective (m + d)
    have h1 := congrArg Fin.val hz2eq
    dsimp only [zFin] at h1
    rw [h1, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
  exact hstep (hzeq ▸ hz2)

private lemma two_cycles_cross_le {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (hCycB : CycleBounds_T) {B : SimpleGraph (Fin a ⊕ Fin b)}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    (hdisjL : Disjoint C1.leftSet C2.leftSet) (hdisjR : Disjoint C1.rightSet C2.rightSet)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d1 →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | inCycle C1 z ∨ inCycle C2 z})) :
    (Finset.univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      (m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * ((m + d1) + (m + d2)) := by
  let L1 := m + d1; let L2 := m + d2
  let fL : Fin (L1 + L2) → Fin a := fun i =>
    if h : i.val < L1 then C1.x ⟨i.val, h⟩ else C2.x ⟨i.val - L1, by have := i.isLt; omega⟩
  let fR : Fin (L1 + L2) → Fin b := fun j =>
    if h : j.val < L1 then C1.y ⟨j.val, h⟩ else C2.y ⟨j.val - L1, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.x ⟨i.val, hi⟩ ∈ C1.leftSet := Finset.mem_image_of_mem C1.x (Finset.mem_univ _)
      rw [hij] at h1
      exact absurd (Finset.mem_image_of_mem C2.x (Finset.mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.x ⟨j.val, hj⟩ ∈ C1.leftSet := Finset.mem_image_of_mem C1.x (Finset.mem_univ _)
      rw [← hij] at h1
      exact absurd (Finset.mem_image_of_mem C2.x (Finset.mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hx hij); exact Fin.ext (by omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hy hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.y ⟨i.val, hi⟩ ∈ C1.rightSet := Finset.mem_image_of_mem C1.y (Finset.mem_univ _)
      rw [hij] at h1
      exact absurd (Finset.mem_image_of_mem C2.y (Finset.mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.y ⟨j.val, hj⟩ ∈ C1.rightSet := Finset.mem_image_of_mem C1.y (Finset.mem_univ _)
      rw [← hij] at h1
      exact absurd (Finset.mem_image_of_mem C2.y (Finset.mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hy hij); exact Fin.ext (by omega)
  let G := pullbackBip B fL fR hfL hfR
  have hG_bip := pullbackBip_isBip B hB_bip fL fR hfL hfR
  have hG_copy : G ⊑ B.induce {z | inCycle C1 z ∨ inCycle C2 z} := by
    refine ⟨⟨⟨fun z => match z with
      | Sum.inl i => ⟨Sum.inl (fL i), by
          dsimp only [fL]; split_ifs
          · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      | Sum.inr j => ⟨Sum.inr (fR j), by
          dsimp only [fR]; split_ifs
          · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg Sum.inl (hfL (Sum.inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg Sum.inr (hfR (Sum.inr.inj (congrArg Subtype.val huv)))
  have h1 := hCycB.2.2 m d1 d2 hm hd1 hd12 G hG_bip
    (fun i => by show B.Adj (Sum.inl (fL _)) (Sum.inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C1.hxy i)
    (fun i => by
      show B.Adj (Sum.inr (fR _)) (Sum.inl (fL _)); dsimp only [fL, fR]
      rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C1.hyx i)
    (fun i => by
      show B.Adj (Sum.inl (fL _)) (Sum.inr (fR _)); dsimp only [fL, fR]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have heq : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
      rw [heq]; exact C2.hxy i)
    (fun i => by
      show B.Adj (Sum.inr (fR _)) (Sum.inl (fL _)); dsimp only [fL, fR]
      rw [dif_neg (by omega), dif_neg (by omega)]
      have heq1 : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
      have heq2 : (⟨L1 + (i.val + 1) % L2 - L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩ : Fin L2) =
          ⟨(i.val + 1) % L2, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
      rw [heq1, heq2]; exact C2.hyx i)
    (fun k hk1 hk2 h => hnoMid k hk1 hk2 (h.trans hG_copy))
  have hcard_eq : (Finset.univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨?_, hp.2⟩
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; dsimp only [fL, fR]; rw [dif_pos h1, dif_neg (by omega)]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · right; dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos h2]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (hfL (congrArg Prod.fst heq)) (hfR (congrArg Prod.snd heq))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        refine ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨L1 + j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Or.inl ⟨i.isLt, by omega⟩, ?_⟩
          show B.Adj (Sum.inl (fL _)) (Sum.inr (fR _))
          dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by have := j.isLt; omega⟩ : Fin L2) = j := Fin.ext (by dsimp only; omega)
          rw [hj', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by have := j.isLt; omega⟩ : Fin L2) = j := Fin.ext (by dsimp only; omega)
          rw [hj']; exact Prod.ext hi hj
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
        refine ⟨(⟨L1 + i.val, by have := i.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Or.inr ⟨by omega, j.isLt⟩, ?_⟩
          show B.Adj (Sum.inl (fL _)) (Sum.inr (fR _))
          dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
          rw [hi', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
          rw [hi']; exact Prod.ext hi hj
  rw [hcard_eq]; exact h1

/-- Edge-count partition of a bipartite graph by a pair of subsets `(AC, YC)`. -/
private lemma card_filter_partition {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (AC : Finset (Fin a)) (YC : Finset (Fin b)) :
    (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  let E := Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
    p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E3 := Finset.univ.filter fun p : Fin a × Fin b =>
    p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp2.1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h hp1.2.1
    · exact h hp1.1
  have h12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p hp12 hp3
    simp only [E1, E2, E3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp12 hp3
    rcases hp12 with h1 | h2
    · exact hp3.1 h1.1
    · rcases h2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hp3.1 h
      · exact hp3.2.1 h
  have hunion : E = (E1 ∪ E2) ∪ E3 := by
    ext p; simp only [E, E1, E2, E3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : p.1 ∈ AC <;> by_cases h2 : p.2 ∈ YC <;> tauto
  change E.card = E1.card + E2.card + E3.card
  rw [hunion, Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12]

/-- Extract the induced complement graph on `ACᶜ ⊕ YCᶜ`, returning the side-preserving embedding `fEmb`. -/
private lemma extract_compl {a b k : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (AC : Finset (Fin a)) (YC : Finset (Fin b))
    (hAC : AC.card = k) (hYC : YC.card = k) :
    k ≤ a ∧ k ≤ b ∧
    ∃ (G' : SimpleGraph (Fin (a - k) ⊕ Fin (b - k)))
      (f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b)),
      (∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ v, (f v).isLeft ↔ v.isLeft) ∧
      (∀ u v, G'.Adj u v ↔ G.Adj (f u) (f v)) ∧
      (∀ x : Fin (a - k), ∃ x0 : Fin a, f (Sum.inl x) = Sum.inl x0 ∧ x0 ∉ AC) ∧
      (∀ y : Fin (b - k), ∃ y0 : Fin b, f (Sum.inr y) = Sum.inr y0 ∧ y0 ∉ YC) ∧
      (∀ x0 : Fin a, x0 ∉ AC → ∃ x : Fin (a - k), f (Sum.inl x) = Sum.inl x0) ∧
      (∀ y0 : Fin b, y0 ∉ YC → ∃ y : Fin (b - k), f (Sum.inr y) = Sum.inr y0) ∧
      (Finset.univ.filter fun p : Fin (a - k) × Fin (b - k) =>
        G'.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  have hka : k ≤ a := by
    calc k = AC.card := hAC.symm
      _ ≤ Fintype.card (Fin a) := Finset.card_le_univ _
      _ = a := Fintype.card_fin a
  have hkb : k ≤ b := by
    calc k = YC.card := hYC.symm
      _ ≤ Fintype.card (Fin b) := Finset.card_le_univ _
      _ = b := Fintype.card_fin b
  refine ⟨hka, hkb, ?_⟩
  have hAc : ACᶜ.card = a - k := by rw [Finset.card_compl, Fintype.card_fin, hAC]
  have hYc : YCᶜ.card = b - k := by rw [Finset.card_compl, Fintype.card_fin, hYC]
  let eA : Fin (a - k) ≃ {x : Fin a // x ∈ ACᶜ} := (ACᶜ.equivFinOfCardEq hAc).symm
  let eY : Fin (b - k) ≃ {y : Fin b // y ∈ YCᶜ} := (YCᶜ.equivFinOfCardEq hYc).symm
  let f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b) :=
    { toFun := fun | Sum.inl x => Sum.inl (eA x).1 | Sum.inr y => Sum.inr (eY y).1
      inj' := fun u v huv => by
        cases u <;> cases v
        · exact congrArg Sum.inl (eA.injective (Subtype.ext (Sum.inl.inj huv)))
        · cases huv
        · cases huv
        · exact congrArg Sum.inr (eY.injective (Subtype.ext (Sum.inr.inj huv))) }
  let G' : SimpleGraph (Fin (a - k) ⊕ Fin (b - k)) :=
    { Adj := fun u v => G.Adj (f u) (f v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  refine ⟨G', f, fun u v h => by cases u <;> cases v <;> exact hbip _ _ h,
    fun v => by cases v <;> rfl, fun _ _ => Iff.rfl,
    fun x => ⟨(eA x).1, rfl, Finset.mem_compl.mp (eA x).2⟩,
    fun y => ⟨(eY y).1, rfl, Finset.mem_compl.mp (eY y).2⟩,
    fun x0 hx0 => ⟨eA.symm ⟨x0, Finset.mem_compl.mpr hx0⟩, congrArg Sum.inl (congrArg Subtype.val (eA.apply_symm_apply _))⟩,
    fun y0 hy0 => ⟨eY.symm ⟨y0, Finset.mem_compl.mpr hy0⟩, congrArg Sum.inr (congrArg Subtype.val (eY.apply_symm_apply _))⟩, ?_⟩
  refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨Finset.mem_compl.mp (eA p.1).2, Finset.mem_compl.mp (eY p.2).2, hp⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
      (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(eA.symm ⟨q.1, Finset.mem_compl.mpr hq.1⟩, eY.symm ⟨q.2, Finset.mem_compl.mpr hq.2.1⟩), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change G.Adj (Sum.inl (eA (eA.symm ⟨q.1, Finset.mem_compl.mpr hq.1⟩)).1)
        (Sum.inr (eY (eY.symm ⟨q.2, Finset.mem_compl.mpr hq.2.1⟩)).1)
      rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
    · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))

/-- Sum of `|attachSet C (f v)|` over all `v ∈ Fin aR ⊕ Fin bR` equals the cross-edge count between `C` and `R`. -/
private lemma sum_attach_eq_cross {a b aR bR m d : ℕ} [NeZero (m + d)]
    {B : SimpleGraph (Fin a ⊕ Fin b)} (C : CycleObj B m d)
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (AL : Finset (Fin a)) (YR : Finset (Fin b))
    (hdisjL : Disjoint AL C.leftSet) (hdisjR : Disjoint YR C.rightSet)
    (hAL_sub : ∀ x : Fin aR, ∃ x0 : Fin a, f (Sum.inl x) = Sum.inl x0 ∧ x0 ∈ AL)
    (hYR_sub : ∀ y : Fin bR, ∃ y0 : Fin b, f (Sum.inr y) = Sum.inr y0 ∧ y0 ∈ YR)
    (hAL_surj : ∀ x0 ∈ AL, ∃ x : Fin aR, f (Sum.inl x) = Sum.inl x0)
    (hYR_surj : ∀ y0 ∈ YR, ∃ y : Fin bR, f (Sum.inr y) = Sum.inr y0) :
    (∑ v : Fin aR ⊕ Fin bR, (attachSet C (f v)).card) =
      (Finset.univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ C.leftSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  let E1 := Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ C.leftSet ∧ p.2 ∈ YR ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E2 := Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ AL ∧ p.2 ∈ C.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact Finset.disjoint_left.mp hdisjL hp2.1 hp1.1
  have hun : (Finset.univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C.leftSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)) = E1 ∪ E2 := by
    ext p; simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hun, Finset.card_union_of_disjoint hdisj, Fintype.sum_sum_type]
  have hL_sum : (∑ x : Fin aR, (attachSet C (f (Sum.inl x))).card) = E2.card := by
    let gL : Fin aR → Fin a := fun x => Classical.choose (hAL_sub x)
    have hgL_eq : ∀ x, f (Sum.inl x) = Sum.inl (gL x) := fun x => (Classical.choose_spec (hAL_sub x)).1
    have hgL_mem : ∀ x, gL x ∈ AL := fun x => (Classical.choose_spec (hAL_sub x)).2
    have hE2_eq : E2 = Finset.univ.biUnion (fun x : Fin aR =>
        (attachSet C (f (Sum.inl x))).image (fun j : ZMod (m + d) => (gL x, C.y (zFin j)))) := by
      ext ⟨u, v⟩; simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨huAL, hvC, hadj⟩
        obtain ⟨x, hfx⟩ := hAL_surj u huAL
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC
        have hgx : gL x = u := Sum.inl.inj ((hgL_eq x).symm.trans hfx)
        refine ⟨x, (j.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfx]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hgx, hz]
      · rintro ⟨x, j, hj, hpair⟩
        rw [hgL_eq x] at hj
        have hu : gL x = u := congrArg Prod.fst hpair
        have hv : C.y (zFin j) = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨hgL_mem x, Finset.mem_image_of_mem _ (Finset.mem_univ _), (Finset.mem_filter.mp hj).2⟩
    rw [hE2_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => (Finset.card_image_of_injective _ fun j1 j2 h => zFin_injective (C.hy (congrArg Prod.snd h))).symm
    · intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨j2, _, h2⟩ := Finset.mem_image.mp hp2
      have hfst : gL x1 = gL x2 := (congrArg Prod.fst h2).symm
      exact hne (Sum.inl.inj (f.injective (by rw [hgL_eq x1, hgL_eq x2, hfst])))
  have hR_sum : (∑ y : Fin bR, (attachSet C (f (Sum.inr y))).card) = E1.card := by
    let gR : Fin bR → Fin b := fun y => Classical.choose (hYR_sub y)
    have hgR_eq : ∀ y, f (Sum.inr y) = Sum.inr (gR y) := fun y => (Classical.choose_spec (hYR_sub y)).1
    have hgR_mem : ∀ y, gR y ∈ YR := fun y => (Classical.choose_spec (hYR_sub y)).2
    have hE1_eq : E1 = Finset.univ.biUnion (fun y : Fin bR =>
        (attachSet C (f (Sum.inr y))).image (fun i : ZMod (m + d) => (C.x (zFin i), gR y))) := by
      ext ⟨u, v⟩; simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨huC, hvYR, hadj⟩
        obtain ⟨y, hfy⟩ := hYR_surj v hvYR
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huC
        have hgy : gR y = v := Sum.inr.inj ((hgR_eq y).symm.trans hfy)
        refine ⟨y, (i.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfy]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hgy, hz]
      · rintro ⟨y, i, hi, hpair⟩
        rw [hgR_eq y] at hi
        have hu : C.x (zFin i) = u := congrArg Prod.fst hpair
        have hv : gR y = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hgR_mem y, (Finset.mem_filter.mp hi).2⟩
    rw [hE1_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => (Finset.card_image_of_injective _ fun i1 i2 h => zFin_injective (C.hx (congrArg Prod.fst h))).symm
    · intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨i2, _, h2⟩ := Finset.mem_image.mp hp2
      have hsnd : gR y1 = gR y2 := (congrArg Prod.snd h2).symm
      exact hne (Sum.inr.inj (f.injective (by rw [hgR_eq y1, hgR_eq y2, hsnd])))
  omega

/-- Initial `phi2` setup for `r = 1` with linear weight `u(v) = C - lam * w(v)`:
if `(aR + bR - 2) * C + 2 * lam * w_max < lam * (e_R + e_cross) - (lam - D) * J` (with `e_R <= J`),
then `phi2Loc univ u < D * e_R`. -/
private lemma phi2_init_linear {aR bR D C lam w_max J : ℕ}
    (hD : D ≤ lam) (hab : 2 ≤ aR + bR) (hC_ge : lam * w_max ≤ C)
    (R : SimpleGraph (Fin aR ⊕ Fin bR)) (w : Fin aR ⊕ Fin bR → ℕ)
    (hw_le : ∀ v, w v ≤ w_max)
    (hJ : bipEdgesInLoc R Finset.univ ≤ J)
    (hineq : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
      lam * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, w v)) :
    phi2Loc (Finset.univ : Finset (Fin aR ⊕ Fin bR)) (fun v => C - lam * w v) <
      D * bipEdgesInLoc R Finset.univ := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => C - lam * w v
  have hcard : (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card = aR + bR := by simp
  have hsum : ∑ v : Fin aR ⊕ Fin bR, u v + lam * ∑ v : Fin aR ⊕ Fin bR, w v = (aR + bR) * C := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ v : Fin aR ⊕ Fin bR, u v + lam * w v = C := fun v => by
      have : lam * w v ≤ lam * w_max := Nat.mul_le_mul_left lam (hw_le v)
      dsimp only [u]; omega
    simp_rw [hpt]; rw [Finset.sum_const, hcard, smul_eq_mul]
  have htop2_ge : 2 * (C - lam * w_max) ≤
      (((Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hcard]; omega : 1 < (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card)
    have hmem : u x + u y ∈ (Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2) :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    obtain ⟨mv, hmv⟩ := Finset.max_of_nonempty ⟨_, hmem⟩
    rw [hmv]; dsimp only [Option.getD]
    have hle : u x + u y ≤ mv := WithBot.coe_le_coe.mp (hmv ▸ Finset.le_max hmem)
    have hux : C - lam * w_max ≤ u x := by have := Nat.mul_le_mul_left lam (hw_le x); dsimp only [u]; omega
    have huy : C - lam * w_max ≤ u y := by have := Nat.mul_le_mul_left lam (hw_le y); dsimp only [u]; omega
    omega
  unfold phi2Loc
  set top2 := (((Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
  change 2 * (C - lam * w_max) ≤ top2 at htop2_ge
  change (∑ v : Fin aR ⊕ Fin bR, u v) - top2 < D * bipEdgesInLoc R Finset.univ
  have h1 : (lam - D) * bipEdgesInLoc R Finset.univ ≤ (lam - D) * J := Nat.mul_le_mul_left _ hJ
  have h2 : (lam - D) * bipEdgesInLoc R Finset.univ + D * bipEdgesInLoc R Finset.univ =
      lam * bipEdgesInLoc R Finset.univ := by rw [← Nat.add_mul, Nat.sub_add_cancel hD]
  by_cases hle : top2 ≤ ∑ v : Fin aR ⊕ Fin bR, u v
  · zify [hab, hC_ge, hD, hle] at hsum htop2_ge hineq h1 h2 ⊢
    nlinarith
  · have hzero : (∑ v : Fin aR ⊕ Fin bR, u v) - top2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [hzero]
    have hsw : ∑ v : Fin aR ⊕ Fin bR, w v ≤ (aR + bR) * w_max := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w_max := Finset.sum_le_sum fun v _ => hw_le v
        _ = (aR + bR) * w_max := by rw [Finset.sum_const, hcard, smul_eq_mul]
    by_contra hDe0
    have hDe_eq : D * bipEdgesInLoc R Finset.univ = 0 := by omega
    rw [hDe_eq, add_zero] at h2
    zify [hab, hC_ge, hD] at hsum hsw hineq h1 h2
    nlinarith

/-- Kernel-decidable exact arithmetic checker for `r = 1, d_1 = 1` on `555 <= m <= 1049`. -/
private def checkR1D1 (m : ℕ) : Bool :=
  let D := 1000
  let lam := 1790
  let L := m + 1
  let aR := 3 * m - 2
  let bR := 3 * m - 3
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let e_C1 := (4 * L + (m - 3) * L) / 2
  let J := (m - 1) * (aR + bR - (2 * m - 3))
  let w_max := 2 * (L / 4) + min 2 (L % 4)
  let rhs := lam * (E_tot - e_C1) - (lam - D) * J
  let C := (rhs - 2 * lam * w_max - 1) / (aR + bR - 2)
  let st9 := r1StepState L D C lam 9 w_max
  let u9 := st9.1
  let w_cap := st9.2
  let okSteps :=
    decide (2 * lam * w_max + 2 ≤ rhs) &&
    decide (lam * w_max + 2 * D ≤ C) &&
    decide (4 * D ≤ (r1StepState L D C lam 0 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 1 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 2 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 3 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 4 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 5 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 6 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 7 w_max).1) &&
    decide (4 * D ≤ (r1StepState L D C lam 8 w_max).1) &&
    decide (lam * w_cap + 9 * D ≤ C) &&
    decide (D * ((m + 3) / 2 - 1) ≤ u9)
  let okDirect := decide (D * (m - 1) * aR ≤ u9 * (m - 1 + aR - 2))
  let M_max := (D * (m - 1) * aR - u9 * (m - 1 + aR - 2) + D - 1) / D
  let aK_min := (u9 * (aR - 2)) / (D * aR - u9) + 1
  let bK_min := (u9 * (aK_min - 2)) / (D * (m - 1) - u9) + 1
  let tA := m / 2
  let tB := m / 20
  let A_bad := M_max / (tA + 1)
  let B_bad := M_max / (tB + 1)
  let B_good_min := bK_min - B_bad
  let d_kgood := min (aK_min - tB - A_bad) (bK_min - tA - B_bad)
  let k_good := d_kgood - 2
  let w_good := (L - k_good + 2 + L / (k_good - 1)) / 3
  let okBgood :=
    decide (u9 < D * (m - 1)) &&
    decide (A_bad + tB + 4 ≤ aK_min) &&
    decide (B_bad + tA + 4 ≤ bK_min) &&
    decide (m + 2 ≤ 2 * (aK_min - tB - A_bad)) &&
    decide (3 ≤ k_good) &&
    decide (2 ≤ B_good_min) &&
    decide (w_good ≤ w_cap) &&
    decide (2 * lam * w_cap + D * M_max < (B_good_min - 1) * lam * (w_cap - w_good))
  okSteps && (okDirect || okBgood)

private lemma checkR1D1_all : ∀ a : Fin 15, ∀ b : Fin 33, checkR1D1 (555 + 33 * a.val + b.val) = true := by decide

/-- Kernel-decidable exact arithmetic checker for `r = 1, 2 <= d <= 7` on `555 <= m <= 1049`. -/
private def checkR1D27 (m d : ℕ) : Bool :=
  let D := 1
  let lam := 2
  let L := m + d
  let aR := 3 * m - 1 - d
  let bR := 3 * m - 2 - d
  let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let e_C1 := (4 * L + (m - 2 - d) * L) / 2
  let J := (m - 1) * (aR + bR - (2 * m - 3))
  let w_max := 2 * (L / (d + 3)) + min 2 (L % (d + 3))
  let rhs := 2 * (E_tot - e_C1) - J
  let C := (rhs - 4 * w_max - 1) / (aR + bR - 2)
  let u8 := (r1StepState L D C lam 8 w_max).1
  decide (4 * w_max + 2 ≤ rhs) &&
  decide (2 * w_max + 2 ≤ C) &&
  decide (4 ≤ (r1StepState L D C lam 0 w_max).1) &&
  decide (4 ≤ (r1StepState L D C lam 1 w_max).1) &&
  decide (4 ≤ (r1StepState L D C lam 2 w_max).1) &&
  decide (4 ≤ (r1StepState L D C lam 3 w_max).1) &&
  decide (4 ≤ (r1StepState L D C lam 4 w_max).1) &&
  decide (4 ≤ (r1StepState L D C lam 5 w_max).1) &&
  decide (4 ≤ (r1StepState L D C lam 6 w_max).1) &&
  decide (4 ≤ (r1StepState L D C lam 7 w_max).1) &&
  decide ((m + 3) / 2 - 1 ≤ u8) &&
  decide ((m - 1) * aR ≤ u8 * (m - 1 + aR - 2))

private lemma checkR1D27_d2 : ∀ a : Fin 15, ∀ b : Fin 33, checkR1D27 (555 + 33 * a.val + b.val) 2 = true := by decide
private lemma checkR1D27_d3 : ∀ a : Fin 15, ∀ b : Fin 33, checkR1D27 (555 + 33 * a.val + b.val) 3 = true := by decide
private lemma checkR1D27_d4 : ∀ a : Fin 15, ∀ b : Fin 33, checkR1D27 (555 + 33 * a.val + b.val) 4 = true := by decide
private lemma checkR1D27_d5 : ∀ a : Fin 15, ∀ b : Fin 33, checkR1D27 (555 + 33 * a.val + b.val) 5 = true := by decide
private lemma checkR1D27_d6 : ∀ a : Fin 15, ∀ b : Fin 33, checkR1D27 (555 + 33 * a.val + b.val) 6 = true := by decide
private lemma checkR1D27_d7 : ∀ a : Fin 15, ∀ b : Fin 33, checkR1D27 (555 + 33 * a.val + b.val) 7 = true := by decide

/-- Pure-integer bounds on `C` and `rhs` for `r = 1, d_1 = 1, m >= 1050` (standalone for fast `nlinarith`). -/
private lemma r1_d1_inf_C_bounds (m : ℕ) (hm1050 : 1050 ≤ m) :
    let D := 1000
    let lam := 1790
    let L := m + 1
    let aR1 := 3 * m - 2
    let bR1 := 3 * m - 3
    let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    let e_C1 := (4 * L + (m - 3) * L) / 2
    let J := (m - 1) * (aR1 + bR1 - (2 * m - 3))
    let w_max := 2 * (L / 4) + min 2 (L % 4)
    let rhs := lam * (E_tot - e_C1) - (lam - D) * J
    let C := (rhs - 2 * lam * w_max - 1) / (aR1 + bR1 - 2)
    16475 * m + 1000 ≤ 18 * C ∧ C ≤ 950 * m ∧ 2 * lam * w_max + 2 ≤ rhs := by
  intro D lam L aR1 bR1 E_tot e_C1 J w_max rhs C
  have h2w : 2 * w_max ≤ m + 3 := by dsimp only [w_max, L]; omega
  have hEt : 3 * E_tot ≥ (4 * m - 1) * (4 * m - 2) := by dsimp only [E_tot]; omega
  have hEt3 : 3 * E_tot ≤ (4 * m - 1) * (4 * m - 2) + 2 := by dsimp only [E_tot]; omega
  have he1 : 2 * e_C1 ≤ (m + 1) * (m + 1) := by
    dsimp only [e_C1, L]
    have : 4 * (m + 1) + (m - 3) * (m + 1) = (m + 1) * (m + 1) := by
      have h3 : 3 ≤ m := (by omega); zify [h3]; ring
    omega
  have hJ_eq : J = (m - 1) * (4 * m - 2) := by dsimp only [J, aR1, bR1]; congr 1; omega
  have haRbR : aR1 + bR1 - 2 = 6 * m - 7 := by dsimp only [aR1, bR1]; omega
  have h1 : 1 ≤ m := (by omega); have h2 : 2 ≤ 4 * m := (by omega); have h3 : 1 ≤ 4 * m := (by omega)
  have h7 : 7 ≤ 6 * m := by omega
  have he_le : e_C1 ≤ E_tot := by zify [h1, h2, h3] at hEt he1 hm1050; nlinarith only [hEt, he1, hm1050]
  have hsubJ : (lam - D) * J ≤ lam * (E_tot - e_C1) := by
    dsimp only [D, lam]
    zify [h1, h2, h3, he_le] at hEt he1 hJ_eq hm1050 ⊢; nlinarith only [hEt, he1, hJ_eq, hm1050]
  have hrhs_pos : 2 * lam * w_max + 2 ≤ rhs := by
    dsimp only [rhs, D, lam] at hsubJ ⊢
    zify [h1, h2, h3, he_le, hsubJ] at hEt he1 hJ_eq h2w hm1050 ⊢
    nlinarith only [hEt, he1, hJ_eq, h2w, hm1050]
  have hC_ge : 16475 * m + 1000 ≤ 18 * C := by
    have hdiv : (aR1 + bR1 - 2) * (C + 1) ≥ rhs - 2 * lam * w_max := by
      dsimp only [C]
      rw [mul_add, mul_one]
      have hd1 := Nat.div_add_mod (rhs - 2 * lam * w_max - 1) (aR1 + bR1 - 2)
      have hm1 := Nat.mod_lt (rhs - 2 * lam * w_max - 1) (by dsimp only [aR1, bR1]; omega : 0 < aR1 + bR1 - 2)
      have hpos_r : 2 * lam * w_max + 2 ≤ rhs := hrhs_pos
      omega
    rw [haRbR] at hdiv
    have hsubw : 2 * lam * w_max ≤ rhs := by omega
    dsimp only [rhs, D, lam] at hdiv hsubw hsubJ ⊢
    zify [h1, h2, h3, h7, he_le, hsubJ, hsubw] at hEt he1 hJ_eq h2w hdiv hm1050 ⊢
    nlinarith only [hEt, he1, hJ_eq, h2w, hdiv, hm1050]
  have hC_le : C ≤ 950 * m := by
    have hdiv : (aR1 + bR1 - 2) * C ≤ rhs := le_trans (Nat.mul_div_le _ _) (by omega)
    rw [haRbR] at hdiv
    have he1_ge : (m + 1) * (m + 1) ≤ 2 * e_C1 + 1 := by
      dsimp only [e_C1, L]
      have : 4 * (m + 1) + (m - 3) * (m + 1) = (m + 1) * (m + 1) := by
        have h3' : 3 ≤ m := (by omega); zify [h3']; ring
      omega
    have hrhs_le : rhs + (lam - D) * J + lam * e_C1 ≤ lam * E_tot := by
      dsimp only [rhs, D, lam] at hsubJ ⊢; omega
    dsimp only [D, lam] at hrhs_le
    zify [h1, h2, h3, h7] at hdiv hrhs_le hEt3 hJ_eq he1_ge hm1050 ⊢
    nlinarith only [hdiv, hrhs_le, hEt3, hJ_eq, he1_ge, hm1050]
  exact ⟨hC_ge, hC_le, hrhs_pos⟩

/-- Pure-`ℕ` 9-step iteration bounds for `r = 1, d_1 = 1, m >= 1050`. -/
private lemma r1_d1_inf_steps (m C w_max : ℕ) (hm1050 : 1050 ≤ m)
    (h2w : 2 * w_max ≤ m + 3) (hC_ge : 16475 * m + 1000 ≤ 18 * C) (hC_le : C ≤ 950 * m) :
    781 * m ≤ (r1StepState (m + 1) 1000 C 1790 9 w_max).1 + 28500 ∧
    (∀ t : ℕ, t < 9 → 4000 ≤ (r1StepState (m + 1) 1000 C 1790 t w_max).1) ∧
    1790 * w_max + 2000 ≤ C ∧
    1790 * (r1StepState (m + 1) 1000 C 1790 9 w_max).2 + 9000 ≤ C := by
  have hu0 : 20 * m ≤ (r1StepState (m + 1) 1000 C 1790 0 w_max).1 + 2650 := by
    dsimp only [r1StepState]; omega
  have hstep_gen : ∀ (t at0 bt0 qt : ℕ),
      at0 * m ≤ (r1StepState (m + 1) 1000 C 1790 t w_max).1 + bt0 →
      bt0 + 3000 ≤ at0 * m →
      1000 * (m + 1) < (qt + 1) * (at0 * m - bt0 - 2999) →
      (m + 1) / ((r1StepState (m + 1) 1000 C 1790 t w_max).1 / 1000 - 2) ≤ qt := by
    intro t at0 bt0 qt hut hpos hqt
    set ut := (r1StepState (m + 1) 1000 C 1790 t w_max).1
    have hdiv_ge : at0 * m - bt0 - 2999 ≤ 1000 * (ut / 1000 - 2) := by omega
    have hmul : m + 1 < (qt + 1) * (ut / 1000 - 2) := by nlinarith only [hdiv_ge, hqt]
    have hpos_d : 0 < ut / 1000 - 2 := by omega
    have := (Nat.div_lt_iff_lt_mul hpos_d).mpr hmul
    omega
  have hut_le_C : ∀ t, (r1StepState (m + 1) 1000 C 1790 t w_max).1 ≤ C := fun t => by
    cases t <;> simp [r1StepState] <;> omega
  have hstep_clean : ∀ (t at0 bt0 qt an bn : ℕ),
      at0 ≤ 1000 →
      at0 * m ≤ (r1StepState (m + 1) 1000 C 1790 t w_max).1 + bt0 →
      bt0 + 3000 ≤ at0 * m →
      1000 * (m + 1) < (qt + 1) * (at0 * m - bt0 - 2999) →
      3000 * an * m + 1790 * (1000 - at0) * m + 1790 * (5999 + 1000 * qt + bt0) + 3000 * (t + 1) * 1000 ≤
        3000 * C + 3000 * bn →
      an * m ≤ (r1StepState (m + 1) 1000 C 1790 (t + 1) w_max).1 + bn := by
    intro t at0 bt0 qt an bn hat_le hut hpos hqt harith
    set ut := (r1StepState (m + 1) 1000 C 1790 t w_max).1
    have hq : (m + 1) / (ut / 1000 - 2) ≤ qt := hstep_gen t at0 bt0 qt hut hpos hqt
    have hut_m : ut / 1000 - 1 ≤ m + 1 := by have := hut_le_C t; omega
    dsimp only [r1StepState]
    have hk : ut / 1000 - 1 - 1 = ut / 1000 - 2 := by omega
    rw [hk]
    set Bk := (m + 1) - (ut / 1000 - 1) + 2 + (m + 1) / (ut / 1000 - 2)
    have hBk : 1000 * Bk + ut ≤ 1000 * m + 5999 + 1000 * qt := by dsimp only [Bk]; omega
    have h3w : 3 * (Bk / 3) ≤ Bk := Nat.mul_div_le Bk 3
    have hsub : (C - 1790 * (Bk / 3) - (t + 1) * 1000) + 1790 * (Bk / 3) + (t + 1) * 1000 ≥ C := by omega
    zify [hat_le] at harith hBk h3w hsub hut ⊢
    nlinarith only [harith, hBk, h3w, hsub, hut]
  have hu1 : 330 * m ≤ (r1StepState (m + 1) 1000 C 1790 1 w_max).1 + 46500 :=
    hstep_clean 0 20 2650 68 330 46500 (by omega) hu0 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu2 : 515 * m ≤ (r1StepState (m + 1) 1000 C 1790 2 w_max).1 + 35000 :=
    hstep_clean 1 330 46500 3 515 35000 (by omega) hu1 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu3 : 625 * m ≤ (r1StepState (m + 1) 1000 C 1790 3 w_max).1 + 28000 :=
    hstep_clean 2 515 35000 2 625 28000 (by omega) hu2 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu4 : 691 * m ≤ (r1StepState (m + 1) 1000 C 1790 4 w_max).1 + 24500 :=
    hstep_clean 3 625 28000 1 691 24500 (by omega) hu3 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu5 : 730 * m ≤ (r1StepState (m + 1) 1000 C 1790 5 w_max).1 + 23000 :=
    hstep_clean 4 691 24500 1 730 23000 (by omega) hu4 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu6 : 754 * m ≤ (r1StepState (m + 1) 1000 C 1790 6 w_max).1 + 24000 :=
    hstep_clean 5 730 23000 1 754 24000 (by omega) hu5 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu7 : 768 * m ≤ (r1StepState (m + 1) 1000 C 1790 7 w_max).1 + 25000 :=
    hstep_clean 6 754 24000 1 768 25000 (by omega) hu6 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu8 : 776 * m ≤ (r1StepState (m + 1) 1000 C 1790 8 w_max).1 + 26500 :=
    hstep_clean 7 768 25000 1 776 26500 (by omega) hu7 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hu9 : 781 * m ≤ (r1StepState (m + 1) 1000 C 1790 9 w_max).1 + 28500 :=
    hstep_clean 8 776 26500 1 781 28500 (by omega) hu8 (by omega) (by omega) (by nlinarith only [hC_ge, hm1050])
  have hge4D : ∀ t : ℕ, t < 9 → 4000 ≤ (r1StepState (m + 1) 1000 C 1790 t w_max).1 := by
    intro t ht
    have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
    rcases htc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hC_w9 : 1790 * (r1StepState (m + 1) 1000 C 1790 9 w_max).2 + 9000 ≤ C := by
    have hpos9 : 1 ≤ (r1StepState (m + 1) 1000 C 1790 9 w_max).1 := by omega
    change 1 ≤ C - 1790 * (r1StepState (m + 1) 1000 C 1790 9 w_max).2 - 9000 at hpos9
    omega
  exact ⟨hu9, hge4D, by omega, hC_w9⟩

/-- Pure-`ℕ` `C`-bounds and 8-step iteration bounds for `r = 1, 2 <= d_1 <= 7, m >= 1050`. -/
private lemma r1_d27_inf_bounds_and_steps (m d1 : ℕ) (hm1050 : 1050 ≤ m) (hd1_ge2 : 2 ≤ d1) (hd1_hi : d1 ≤ 7) :
    let L := m + d1
    let aR := 3 * m - 1 - d1
    let bR := 3 * m - 2 - d1
    let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    let e_C1 := (4 * L + (m - 2 - d1) * L) / 2
    let J := (m - 1) * (aR + bR - (2 * m - 3))
    let w_max := 2 * (L / (d1 + 3)) + min 2 (L % (d1 + 3))
    let rhs := 2 * (E_tot - e_C1) - J
    let C := (rhs - 4 * w_max - 1) / (aR + bR - 2)
    4 * w_max + 2 ≤ rhs ∧
    2 * w_max + 2 ≤ C ∧
    805 * m ≤ 1000 * (r1StepState L 1 C 2 8 w_max).1 + 57000 ∧
    (∀ t : ℕ, t < 8 → 4 ≤ (r1StepState L 1 C 2 t w_max).1) ∧
    2 * (r1StepState L 1 C 2 8 w_max).2 + 8 ≤ C := by
  intro L aR bR E_tot e_C1 J w_max rhs C
  have h5w : 5 * w_max ≤ 2 * m + 24 := by
    dsimp only [w_max, L]
    have : 5 * ((m + d1) / (d1 + 3)) ≤ (d1 + 3) * ((m + d1) / (d1 + 3)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul := Nat.mul_div_le (m + d1) (d1 + 3)
    have hmin : min 2 ((m + d1) % (d1 + 3)) ≤ 2 := min_le_left _ _
    omega
  have hEt : 3 * E_tot ≥ (4 * m - 1) * (4 * m - 2) := by dsimp only [E_tot]; omega
  have hEt3 : 3 * E_tot ≤ (4 * m - 1) * (4 * m - 2) + 2 := by dsimp only [E_tot]; omega
  have he1 : 2 * e_C1 ≤ (m + 2) * (m + 2) := by
    dsimp only [e_C1, L]
    have h2m : 2 ≤ m := (by omega); have hsub : d1 ≤ m - 2 := by omega
    have h1 : 4 * (m + d1) + (m - 2 - d1) * (m + d1) ≤ (m + 2) * (m + 2) := by
      zify [h2m, hsub] at hd1_ge2 hd1_hi hm1050 ⊢
      have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
      nlinarith only [hd1_ge2, hd1_hi, hm1050, hd1_sq]
    omega
  have he1_ge : (m - 3) * m ≤ 2 * e_C1 + 1 := by
    dsimp only [e_C1, L]
    have h2m : 2 ≤ m := (by omega); have hsub : d1 ≤ m - 2 := (by omega); have h3m : 3 ≤ m := by omega
    have h1 : (m - 3) * m ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1) := by
      zify [h2m, hsub, h3m] at hd1_ge2 hd1_hi hm1050 ⊢
      have hd1_sq : (d1 : ℤ) * d1 ≤ 49 := by nlinarith only [hd1_ge2, hd1_hi]
      nlinarith only [hd1_ge2, hd1_hi, hm1050, hd1_sq]
    omega
  have hJ_le' : J ≤ (m - 1) * (4 * m - 4) := by
    dsimp only [J, aR, bR]
    exact Nat.mul_le_mul_left _ (by omega)
  have hJ_ge : (m - 1) * (4 * m - 14) ≤ J := by
    dsimp only [J, aR, bR]
    exact Nat.mul_le_mul_left _ (by omega)
  have h1m : 1 ≤ m := (by omega); have h1 : 1 ≤ 4 * m := (by omega); have h2 : 2 ≤ 4 * m := (by omega); have h3 : 4 ≤ 4 * m := by omega
  have h9 : 9 ≤ 6 * m := (by omega); have h14 : 14 ≤ 4 * m := (by omega); have h19 : 19 ≤ 6 * m := (by omega); have h3m : 3 ≤ m := by omega
  have he_le : e_C1 ≤ E_tot := by zify [h1m, h1, h2] at hEt he1 hm1050 ⊢; nlinarith only [hEt, he1, hm1050]
  have hsubJ : J ≤ 2 * (E_tot - e_C1) := by zify [h1m, h1, h2, h3, he_le] at hEt he1 hJ_le' hm1050 ⊢; nlinarith only [hEt, he1, hJ_le', hm1050]
  have hrhs_ok : 4 * w_max + 2 ≤ rhs := by
    dsimp only [rhs]; zify [h1m, h1, h2, h3, he_le, hsubJ] at hEt he1 hJ_le' h5w hm1050 ⊢
    nlinarith only [hEt, he1, hJ_le', h5w, hm1050]
  have hC_ge_lin : 17 * m ≤ 18 * C + 90 := by
    have hdiv : (aR + bR - 2) * (C + 1) ≥ rhs - 4 * w_max := by
      dsimp only [C]
      rw [mul_add, mul_one]
      have hd1 := Nat.div_add_mod (rhs - 4 * w_max - 1) (aR + bR - 2)
      have hm1 := Nat.mod_lt (rhs - 4 * w_max - 1) (by dsimp only [aR, bR]; omega : 0 < aR + bR - 2)
      omega
    have haRbR : aR + bR - 2 ≤ 6 * m - 9 := by dsimp only [aR, bR]; omega
    have hdiv' : (6 * m - 9) * (C + 1) ≥ rhs - 4 * w_max := le_trans hdiv (Nat.mul_le_mul_right _ haRbR)
    have h4w : 4 * w_max ≤ rhs := by omega
    dsimp only [rhs] at hdiv' h4w
    zify [h1m, h1, h2, h3, h9, he_le, hsubJ, h4w] at hEt he1 hJ_le' h5w hdiv' hm1050 ⊢
    nlinarith only [hEt, he1, hJ_le', h5w, hdiv', hm1050]
  have hC_le : C ≤ m := by
    have hdiv : (aR + bR - 2) * C ≤ rhs := le_trans (Nat.mul_div_le _ _) (by omega)
    have haRbR : 6 * m - 19 ≤ aR + bR - 2 := by dsimp only [aR, bR]; omega
    have hdiv' : (6 * m - 19) * C ≤ rhs := le_trans (Nat.mul_le_mul_right _ haRbR) hdiv
    have hrhs_le : rhs + J + 2 * e_C1 ≤ 2 * E_tot := by dsimp only [rhs] at hsubJ ⊢; omega
    zify [h1m, h1, h2, h3m, h14, h19] at hdiv' hrhs_le hEt3 hJ_ge he1_ge hm1050 ⊢
    nlinarith only [hdiv', hrhs_le, hEt3, hJ_ge, he1_ge, hm1050]
  have hut_le_C : ∀ t, (r1StepState L 1 C 2 t w_max).1 ≤ C := fun t => by
    cases t <;> simp [r1StepState] <;> omega
  have hstep_clean2 : ∀ (t an_num bt0 qt nn bn : ℕ),
      an_num ≤ 1000 →
      an_num * m ≤ 1000 * (r1StepState L 1 C 2 t w_max).1 + bt0 →
      4000 + bt0 ≤ an_num * m →
      1000 * (m + 7) < (qt + 1) * (an_num * m - bt0 - 2000) →
      54 * nn * m + 36 * (1000 - an_num) * m + 36 * (bt0 + (10 + qt) * 1000) + 54000 * (t + 1) ≤
        54000 * C + 54 * bn →
      nn * m ≤ 1000 * (r1StepState L 1 C 2 (t + 1) w_max).1 + bn := by
    intro t an_num bt0 qt nn bn han_le hut hpos hqt harith
    set ut := (r1StepState L 1 C 2 t w_max).1
    have hq : L / (ut - 2) ≤ qt := by
      have h1' : an_num * m - bt0 - 2000 ≤ 1000 * (ut - 2) := by omega
      have h2' : 1000 * L < 1000 * ((qt + 1) * (ut - 2)) := by
        have : L ≤ m + 7 := by dsimp only [L]; omega
        nlinarith only [h1', hqt, this]
      have h3' : L < (qt + 1) * (ut - 2) := lt_of_mul_lt_mul_left h2' (Nat.zero_le _)
      have hpos_d : 0 < ut - 2 := by omega
      have := (Nat.div_lt_iff_lt_mul hpos_d).mpr h3'
      omega
    have hut_m : ut - 1 ≤ L := by have := hut_le_C t; dsimp only [L]; omega
    dsimp only [r1StepState]
    have hk : ut / 1 - 1 = ut - 1 := by omega
    rw [hk]
    have hk2 : ut - 1 - 1 = ut - 2 := by omega
    rw [hk2]
    set Bk := L - (ut - 1) + 2 + L / (ut - 2)
    have hBk : Bk + ut ≤ m + 10 + qt := by
      have hq' : (m + d1) / (ut - 2) ≤ qt := hq
      have hut_m' : ut - 1 ≤ m + d1 := hut_m
      have hut_ge : 4 ≤ ut := by omega
      dsimp only [Bk, L]; omega
    have h3w : 3 * (Bk / 3) ≤ Bk := Nat.mul_div_le Bk 3
    have hsub : (C - 2 * (Bk / 3) - (t + 1) * 1) + 2 * (Bk / 3) + (t + 1) ≥ C := by omega
    zify [han_le] at harith hBk h3w hsub hut ⊢
    nlinarith only [harith, hBk, h3w, hsub, hut]
  have h0' : 144 * m ≤ 1000 * (r1StepState L 1 C 2 0 w_max).1 + 14600 := by dsimp only [r1StepState]; omega
  have h1' : 373 * m ≤ 1000 * (r1StepState L 1 C 2 1 w_max).1 + 26500 :=
    hstep_clean2 0 144 14600 7 373 26500 (by omega) h0' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have h2' : 526 * m ≤ 1000 * (r1StepState L 1 C 2 2 w_max).1 + 32500 :=
    hstep_clean2 1 373 26500 2 526 32500 (by omega) h1' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have h3' : 628 * m ≤ 1000 * (r1StepState L 1 C 2 3 w_max).1 + 37500 :=
    hstep_clean2 2 526 32500 2 628 37500 (by omega) h2' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have h4' : 696 * m ≤ 1000 * (r1StepState L 1 C 2 4 w_max).1 + 41000 :=
    hstep_clean2 3 628 37500 1 696 41000 (by omega) h3' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have h5' : 741 * m ≤ 1000 * (r1StepState L 1 C 2 5 w_max).1 + 44000 :=
    hstep_clean2 4 696 41000 1 741 44000 (by omega) h4' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have h6' : 771 * m ≤ 1000 * (r1StepState L 1 C 2 6 w_max).1 + 47000 :=
    hstep_clean2 5 741 44000 1 771 47000 (by omega) h5' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have h7' : 791 * m ≤ 1000 * (r1StepState L 1 C 2 7 w_max).1 + 50000 :=
    hstep_clean2 6 771 47000 1 791 50000 (by omega) h6' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have h8' : 805 * m ≤ 1000 * (r1StepState L 1 C 2 8 w_max).1 + 57000 :=
    hstep_clean2 7 791 50000 1 805 57000 (by omega) h7' (by omega) (by omega) (by nlinarith only [hC_ge_lin, hm1050])
  have hge4 : ∀ t : ℕ, t < 8 → 4 ≤ (r1StepState L 1 C 2 t w_max).1 := by
    intro t ht
    have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases htc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hC_w8 : 2 * (r1StepState L 1 C 2 8 w_max).2 + 8 ≤ C := by
    have hpos8 : 1 ≤ (r1StepState L 1 C 2 8 w_max).1 := by omega
    change 1 ≤ C - 2 * (r1StepState L 1 C 2 8 w_max).2 - 8 at hpos8
    omega
  exact ⟨hrhs_ok, by omega, h8', hge4, hC_w8⟩

/-- Standalone arithmetic helper for `M_max, aK_min, bK_min` bounds in `r = 1, d_1 = 1`
(avoids unfolding `r1StepState` inside `linarith`/`omega`). -/
private lemma r1_d1_bgood_spec (m D u9 : ℕ) (hm : 555 ≤ m) (hD : 1 ≤ D)
    (hvz9 : D * ((m + 3) / 2 - 1) ≤ u9) (hu9_lt : u9 < D * (m - 1))
    (ha2_min : 2 ≤ (u9 * ((3 * m - 2) - 2)) / (D * (3 * m - 2) - u9) + 1) :
    let aR1 := 3 * m - 2
    let M_max := (D * (m - 1) * aR1 - u9 * (m - 1 + aR1 - 2) + D - 1) / D
    let aK_min := (u9 * (aR1 - 2)) / (D * aR1 - u9) + 1
    let bK_min := (u9 * (aK_min - 2)) / (D * (m - 1) - u9) + 1
    (D * (m - 1) * (3 * m - 2) ≤ u9 * (m - 1 + (3 * m - 2) - 2) + D * M_max) ∧
    (∀ aK bK : ℕ, aK ≤ m - 1 → bK ≤ 3 * m - 2 → u9 < D * aK → u9 < D * bK →
      u9 * (aK + bK - 2) < D * aK * bK → aK_min ≤ aK ∧ bK_min ≤ bK) := by
  intro aR1 M_max aK_min bK_min
  have hM_spec : D * (m - 1) * (3 * m - 2) ≤ u9 * (m - 1 + (3 * m - 2) - 2) + D * M_max := by
    change D * (m - 1) * aR1 ≤ u9 * (m - 1 + aR1 - 2) + D * M_max
    dsimp only [M_max]
    have hdiv := Nat.div_add_mod (D * (m - 1) * aR1 - u9 * (m - 1 + aR1 - 2) + D - 1) D
    have hmod := Nat.mod_lt (D * (m - 1) * aR1 - u9 * (m - 1 + aR1 - 2) + D - 1) (by omega : 0 < D)
    omega
  refine ⟨hM_spec, fun aK bK haK hbK hua hub hlt_ab => ?_⟩
  have h4D_u9 : 4 * D ≤ u9 := by
    have h1 : 4 ≤ (m + 3) / 2 - 1 := by omega
    have h2 : 4 * D ≤ D * ((m + 3) / 2 - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left D h1
    omega
  have ha2 : 2 ≤ aK := by
    by_contra hlt2; have h1 : aK ≤ 1 := by omega
    have h2 : D * aK ≤ D * 1 := Nat.mul_le_mul_left D h1
    omega
  have hb2 : 2 ≤ bK := by
    by_contra hlt2; have h1 : bK ≤ 1 := by omega
    have h2 : D * bK ≤ D * 1 := Nat.mul_le_mul_left D h1
    omega
  have hge2 : 2 ≤ aK + bK := by omega
  have haR2 : 2 ≤ aR1 := by dsimp only [aR1]; omega
  have h1 : u9 * (aR1 - 2) < aK * (D * aR1 - u9) := by
    have hbK' : bK ≤ aR1 := hbK
    have hd_pos : u9 ≤ D * aR1 := le_of_lt (lt_of_lt_of_le hub (Nat.mul_le_mul_left D hbK'))
    have hstep1 : (D * aK - u9) * bK ≤ (D * aK - u9) * aR1 := Nat.mul_le_mul_left _ hbK'
    have hstep2 : u9 * (aK + bK - 2) + (D * aK - u9) * bK = D * aK * bK + u9 * (aK - 2) := by
      zify [hge2, ha2, le_of_lt hua]; ring
    zify [hge2, ha2, haR2, hd_pos, le_of_lt hua] at hlt_ab hstep1 hstep2 ⊢
    linarith only [hlt_ab, hstep1, hstep2]
  have ha_ge : aK_min ≤ aK := by
    dsimp only [aK_min]
    have hdiv : (u9 * (aR1 - 2)) / (D * aR1 - u9) < aK :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm (D * aR1 - u9) aK]; exact h1)
    omega
  have hlt_a : u9 * (aK - 2) < (D * aK - u9) * bK := by
    have hstep3 : u9 * (aK + bK - 2) + (D * aK - u9) * bK = D * aK * bK + u9 * (aK - 2) := by
      zify [hge2, ha2, le_of_lt hua]; ring
    omega
  have h2 : u9 * (aK_min - 2) < (D * (m - 1) - u9) * bK :=
    lt_of_le_of_lt (Nat.mul_le_mul_left u9 (by omega))
      (lt_of_lt_of_le hlt_a (Nat.mul_le_mul_right bK (Nat.sub_le_sub_right (Nat.mul_le_mul_left D haK) u9)))
  have hb_ge : bK_min ≤ bK := by
    dsimp only [bK_min]
    have hdiv : (u9 * (aK_min - 2)) / (D * (m - 1) - u9) < bK := Nat.div_lt_of_lt_mul h2
    omega
  exact ⟨ha_ge, hb_ge⟩

/-- Complete closure of `r = 1` (`1 <= d1 <= 7`) for ALL `m >= 555` to infinity! -/
private lemma close_r1 {m d1 : ℕ} (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hCycB : CycleBounds_T) (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T)
    (hBipGHLM : BipGHLM_T) (hJVZ : JacksonVZ_T)
    {B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ B))
    (hB_edges : (4 * m - 1) * (4 * m - 2) ≤
      3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card)
    (C1 : CycleObj B m d1)
    {R : SimpleGraph (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1))}
    (f : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfL_sub : ∀ x : Fin (3 * m - 1 - d1), ∃ x0 : Fin (4 * m - 1), f (Sum.inl x) = Sum.inl x0 ∧ x0 ∉ C1.leftSet)
    (hfR_sub : ∀ y : Fin (3 * m - 2 - d1), ∃ y0 : Fin (4 * m - 2), f (Sum.inr y) = Sum.inr y0 ∧ y0 ∉ C1.rightSet)
    (hfL_surj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.leftSet → ∃ x : Fin (3 * m - 1 - d1), f (Sum.inl x) = Sum.inl x0)
    (hfR_surj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rightSet → ∃ y : Fin (3 * m - 2 - d1), f (Sum.inr y) = Sum.inr y0)
    (hR_card : (Finset.univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.leftSet ∧ p.2 ∉ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  let L := m + d1
  let aR := 3 * m - 1 - d1
  let bR := 3 * m - 2 - d1
  have hE_tot_ge : ((4 * m - 1) * (4 * m - 2) + 2) / 3 ≤
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by omega
  have heC1_le : (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      (4 * L + (m - 2 - d1) * L) / 2 := by
    have h1 := cycle_internal_le (by omega) hd1_lo hCycB hB_bip C1
      (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    simp only [show d1 ≤ m - 2 by omega, ↓reduceIte] at h1
    dsimp only [L]; omega
  have hpart := card_filter_partition B C1.leftSet C1.rightSet
  have hfDisjC : ∀ v, ¬ inCycle C1 (f v) := by
    intro v; cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; rw [hfx]; exact hx0
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; rw [hfy]; exact hy0
  have hnoMidC : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  let w_max := 2 * (L / (d1 + 3)) + min 2 (L % (d1 + 3))
  have hw_le : ∀ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card ≤ w_max :=
    fun v => cycle_attach_le (by omega) hd1_lo hCycB C1 (f v) (hfDisjC v) (hnoMidC v)
  have hcross_eq : ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∉ C1.rightSet) ∨ (p.1 ∉ C1.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    have h1 := sum_attach_eq_cross C1 f C1.leftSetᶜ C1.rightSetᶜ
      disjoint_compl_left disjoint_compl_left
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; exact ⟨x0, hfx, Finset.mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; exact ⟨y0, hfy, Finset.mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfL_surj x0 (Finset.mem_compl.mp hx0))
      (fun y0 hy0 => hfR_surj y0 (Finset.mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [Finset.mem_compl]
  have heR_eq : bipEdgesInLoc R Finset.univ =
      (Finset.univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    unfold bipEdgesInLoc; simp
  have hJ_le : bipEdgesInLoc R Finset.univ ≤ (m - 1) * (aR + bR - (2 * m - 3)) := by
    rw [heR_eq]
    have h1 := hJVZ.1 m aR bR (by omega) R hR_bip hR_free
    have hmin1 : ¬ (min aR bR ≤ m - 1) := by omega
    have hmin2 : ¬ (min aR bR ≤ 2 * m - 2) := by omega
    simp only [hmin1, hmin2, ↓reduceIte] at h1
    exact h1
  have hsum_R_cross : ((4 * m - 1) * (4 * m - 2) + 2) / 3 - (4 * L + (m - 2 - d1) * L) / 2 ≤
      bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card := by
    omega
  -- Dispatch `d1 = 1` vs `2 <= d1 <= 7`!
  by_cases hd1_eq : d1 = 1
  · subst hd1_eq
    have haR_d1 : aR = 3 * m - 2 := by dsimp only [aR]; omega
    have hbR_d1 : bR = 3 * m - 3 := by dsimp only [bR]; omega
    have hm3_d1 : m - 2 - 1 = m - 3 := by omega
    let D := 1000; let lam := 1790
    let aR1 := 3 * m - 2; let bR1 := 3 * m - 3
    let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    let e_C1 := (4 * L + (m - 3) * L) / 2
    let J := (m - 1) * (aR1 + bR1 - (2 * m - 3))
    let rhs := lam * (E_tot - e_C1) - (lam - D) * J
    let C := (rhs - 2 * lam * w_max - 1) / (aR1 + bR1 - 2)
    have hJ_le1 : bipEdgesInLoc R Finset.univ ≤ J :=
      le_trans hJ_le (le_of_eq (by dsimp only [J, aR1, bR1]; rw [haR_d1, hbR_d1]))
    have hsum_R_cross1 : E_tot - e_C1 ≤
        bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card := by
      dsimp only [E_tot, e_C1]; rw [← hm3_d1]; exact hsum_R_cross
    by_cases hm_fin : m ≤ 1049
    · -- Finite band `555 <= m <= 1049`: verified by kernel `decide` (`checkR1D1_all`)!
      have hchk : checkR1D1 m = true := by
        have h1 := checkR1D1_all ⟨(m - 555) / 33, by omega⟩ ⟨(m - 555) % 33, Nat.mod_lt _ (by omega)⟩
        dsimp only at h1
        have heq : 555 + 33 * ((m - 555) / 33) + (m - 555) % 33 = m := by omega
        rw [heq] at h1; exact h1
      unfold checkR1D1 at hchk
      have hsplitB := (Bool.and_eq_true _ _).mp hchk
      have hokS := hsplitB.1
      have hokF := (Bool.or_eq_true _ _).mp hsplitB.2
      have h12 := (Bool.and_eq_true _ _).mp hokS; have hvz9 := of_decide_eq_true h12.2
      have h11 := (Bool.and_eq_true _ _).mp h12.1; have hC_w9 := of_decide_eq_true h11.2
      have h10 := (Bool.and_eq_true _ _).mp h11.1; have hs8 := of_decide_eq_true h10.2
      have h9 := (Bool.and_eq_true _ _).mp h10.1; have hs7 := of_decide_eq_true h9.2
      have h8 := (Bool.and_eq_true _ _).mp h9.1; have hs6 := of_decide_eq_true h8.2
      have h7 := (Bool.and_eq_true _ _).mp h8.1; have hs5 := of_decide_eq_true h7.2
      have h6 := (Bool.and_eq_true _ _).mp h7.1; have hs4 := of_decide_eq_true h6.2
      have h5 := (Bool.and_eq_true _ _).mp h6.1; have hs3 := of_decide_eq_true h5.2
      have h4 := (Bool.and_eq_true _ _).mp h5.1; have hs2 := of_decide_eq_true h4.2
      have h3 := (Bool.and_eq_true _ _).mp h4.1; have hs1 := of_decide_eq_true h3.2
      have h2 := (Bool.and_eq_true _ _).mp h3.1; have hs0 := of_decide_eq_true h2.2
      have h1 := (Bool.and_eq_true _ _).mp h2.1; have hC_2D := of_decide_eq_true h1.2
      have hrhs_ok := of_decide_eq_true h1.1
      clear hchk hsplitB hokS h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      have hC_lt : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
          lam * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) := by
        have hab_eq : aR + bR - 2 = aR1 + bR1 - 2 := by rw [haR_d1, hbR_d1]
        rw [hab_eq]
        have hmul : (aR1 + bR1 - 2) * C ≤ rhs - 2 * lam * w_max - 1 := Nat.mul_div_le _ _
        have hrhs_le : rhs + (lam - D) * J ≤ lam * (E_tot - e_C1) := by
          change rhs + (lam - D) * J ≤ lam * (E_tot - e_C1)
          have hpos_r : 0 < rhs := by change 2 * lam * w_max + 2 ≤ rhs at hrhs_ok; omega
          dsimp only [rhs] at hpos_r ⊢; omega
        have hle_sum : lam * (E_tot - e_C1) ≤
            lam * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) :=
          Nat.mul_le_mul_left lam hsum_R_cross1
        change 2 * lam * w_max + 2 ≤ rhs at hrhs_ok
        change (aR1 + bR1 - 2) * C + 2 * lam * w_max + (lam - D) * J < _
        omega
      have hC_2D' : lam * w_max + 2 * D ≤ C := hC_2D
      have hC_w9' : lam * (r1StepState L D C lam 9 w_max).2 + 9 * D ≤ C := hC_w9
      have hphi0 := phi2_init_linear (by omega : D ≤ lam) (by omega) (by omega) R
        (fun v => (attachSet C1 (f v)).card) hw_le hJ_le1 hC_lt
      have hge4D : ∀ t : ℕ, t < 9 → 4 * D ≤ (r1StepState L D C lam t w_max).1 := by
        intro t ht
        have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
        rcases htc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs0
        · exact hs1
        · exact hs2
        · exact hs3
        · exact hs4
        · exact hs5
        · exact hs6
        · exact hs7
        · exact hs8
      obtain ⟨K9, hK4, hw9, hc, h2c, _, hphi9, hdeg9⟩ :=
        iter_r1_core (by omega) (le_refl 1) (by omega) hBipGHLM hKneser hTop2 hB_bip hB_no2m C1
          hR_bip hR_free f hfSide (fun u v h => (hfAdj u v).mp h) hfDisjC hnoMidC hw_le
          (by omega) hphi0 9 hge4D (by omega)
      clear hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hge4D hC_2D hC_2D' hC_w9 hrhs_ok
      let st9 := r1StepState L D C lam 9 w_max
      have hu9_eq : st9.1 = C - lam * st9.2 - 9 * D := r1StepState_fst L D C lam 9 w_max
      have hvz9' : D * ((m + 3) / 2 - 1) ≤ st9.1 := hvz9
      clear hvz9
      rcases hokF with hdirB | hbgB
      · have hdir : D * (m - 1) * aR1 ≤ st9.1 * (m - 1 + aR1 - 2) := of_decide_eq_true hdirB
        have humin9 : ∀ v ∈ K9, st9.1 ≤ C - lam * (attachSet C1 (f v)).card - 9 * D := by
          intro v hv
          have h1 : lam * (attachSet C1 (f v)).card ≤ lam * st9.2 := Nat.mul_le_mul_left lam (hw9 v hv)
          rw [hu9_eq]; omega
        have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by omega
        have hmax_eq : max aR bR = aR1 := by dsimp only [aR1]; omega
        exact core_close_by_vz (by omega) (by decide) hJVZ hR_bip hR_free K9 _ hK4 hc h2c
          humin9 hphi9 hdeg9 hvz9' (by rw [hmin_eq, hmax_eq]; exact hdir)
      · have bg7 := (Bool.and_eq_true _ _).mp hbgB; have hgain := of_decide_eq_true bg7.2
        have bg6 := (Bool.and_eq_true _ _).mp bg7.1; have hwg := of_decide_eq_true bg6.2
        have bg5 := (Bool.and_eq_true _ _).mp bg6.1; have hBg := of_decide_eq_true bg5.2
        have bg4 := (Bool.and_eq_true _ _).mp bg5.1; have hkg := of_decide_eq_true bg4.2
        have bg3 := (Bool.and_eq_true _ _).mp bg4.1; have hcn := of_decide_eq_true bg3.2
        have bg2 := (Bool.and_eq_true _ _).mp bg3.1; have hBb := of_decide_eq_true bg2.2
        have bg1 := (Bool.and_eq_true _ _).mp bg2.1; have hAb := of_decide_eq_true bg1.2
        have hu9_lt : st9.1 < D * (m - 1) := of_decide_eq_true bg1.1
        clear hbgB bg1 bg2 bg3 bg4 bg5 bg6 bg7
        have hst9_1 := r1StepState_fst L D C lam 9 w_max
        dsimp only [st9] at hvz9' hu9_lt hAb hBb hcn hkg hBg hwg hgain
        rw [hst9_1] at hvz9' hu9_lt hAb hBb hcn hkg hBg hwg hgain hdeg9
        clear hu9_eq hst9_1
        generalize (r1StepState L D C lam 9 w_max).2 = w9 at hC_w9' hw9 hdeg9 hvz9' hu9_lt hAb hBb hcn hkg hBg hwg hgain
        have ha2_min : 2 ≤ ((C - lam * w9 - 9 * D) * ((3 * m - 2) - 2)) / (D * (3 * m - 2) - (C - lam * w9 - 9 * D)) + 1 :=
          le_trans (Nat.le_add_left 2 _) (le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _) hAb)
        have hD1 : 1 ≤ D := by decide
        have haR_le : aR ≤ 3 * m - 2 := le_of_eq haR_d1
        have hbR_le : bR ≤ 3 * m - 2 := le_trans (le_of_eq hbR_d1) (Nat.sub_le_sub_left (by decide : 2 ≤ 3) _)
        obtain ⟨hM_spec, haK_spec⟩ := r1_d1_bgood_spec m D (C - lam * w9 - 9 * D) hm hD1 hvz9' hu9_lt ha2_min
        exact core_close_by_Bgood (tA := m / 2) (tB := m / 20) hm hD1
          hBipGHLM hKneser hJVZ haR_le hbR_le hB_bip hB_no2m C1 hR_bip hR_free f hfSide
          (fun u v h => (hfAdj u v).mp h) hfDisjC hnoMidC K9 hK4 hc h2c hC_w9' hw9 hphi9 hdeg9 hvz9'
          hM_spec haK_spec ⟨hAb, hBb, hcn, hkg, hBg, hwg, hgain⟩
    · -- Infinite symbolic tail `m >= 1050` for `r = 1, d_1 = 1`!
      have hm1050 : 1050 ≤ m := by omega
      have h2w : 2 * w_max ≤ m + 3 := by dsimp only [w_max, L]; omega
      obtain ⟨hC_ge_lin, hC_le, hrhs_pos⟩ := r1_d1_inf_C_bounds m hm1050
      obtain ⟨hu9, hge4D, hC_2D', hC_w9'⟩ := r1_d1_inf_steps m C w_max hm1050 h2w hC_ge_lin hC_le
      have hC_lt : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
          lam * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) := by
        have hab_eq : aR + bR - 2 = aR1 + bR1 - 2 := by rw [haR_d1, hbR_d1]
        rw [hab_eq]
        have hmul : (aR1 + bR1 - 2) * C ≤ rhs - 2 * lam * w_max - 1 := Nat.mul_div_le _ _
        have hrhs_le : rhs + (lam - D) * J ≤ lam * (E_tot - e_C1) := by
          have hpos_r : 0 < rhs := by change 2 * lam * w_max + 2 ≤ rhs at hrhs_pos; omega
          dsimp only [rhs] at hpos_r ⊢; omega
        have hle_sum : lam * (E_tot - e_C1) ≤
            lam * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) :=
          Nat.mul_le_mul_left lam hsum_R_cross1
        change 2 * lam * w_max + 2 ≤ rhs at hrhs_pos
        omega
      have hphi0 := phi2_init_linear (by omega : D ≤ lam) (by omega)
        (by omega) R (fun v => (attachSet C1 (f v)).card) hw_le hJ_le1 hC_lt
      have hC_2D'' : lam * w_max + 2 * D ≤ C := hC_2D'
      have hC_w9'' : lam * (r1StepState L D C lam 9 w_max).2 + 9 * D ≤ C := hC_w9'
      obtain ⟨K9, hK4, hw9, hc, h2c, _, hphi9, hdeg9⟩ :=
        iter_r1_core (by omega) (le_refl 1) (by omega) hBipGHLM hKneser hTop2 hB_bip hB_no2m C1
          hR_bip hR_free f hfSide (fun u v h => (hfAdj u v).mp h) hfDisjC hnoMidC hw_le (by omega)
          hphi0 9 hge4D (by omega)
      let st9 := r1StepState L D C lam 9 w_max
      have hu9_eq : st9.1 = C - lam * st9.2 - 9 * D := r1StepState_fst L D C lam 9 w_max
      have humin9 : ∀ v ∈ K9, st9.1 ≤ C - lam * (attachSet C1 (f v)).card - 9 * D := by
        intro v hv
        have h1 : lam * (attachSet C1 (f v)).card ≤ lam * st9.2 := Nat.mul_le_mul_left lam (hw9 v hv)
        rw [hu9_eq]; omega
      have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by omega
      have hmax_eq : max aR bR = aR := by omega
      have hu9' : 781 * m ≤ st9.1 + 28500 := hu9
      exact core_close_by_vz (by omega) (by omega) hJVZ hR_bip hR_free K9 _ hK4 hc h2c
        humin9 hphi9 hdeg9 (by dsimp only [D]; omega) (by
          rw [hmin_eq, hmax_eq]
          have h1 : 1 ≤ m := (by omega); have h2 : 2 ≤ 3 * m := (by omega)
          have h2s : 2 ≤ m - 1 + (3 * m - 2) := by omega
          have haR_eq : aR = 3 * m - 2 := by omega
          rw [haR_eq]; dsimp only [D]
          zify [h1, h2, h2s] at hu9' hm1050 ⊢
          have h4m : 0 ≤ 4 * (m : ℤ) - 5 := by omega
          have hprod : 0 ≤ (4 * (m : ℤ) - 5) * ((st9.1 : ℤ) + 28500 - 781 * m) := mul_nonneg h4m (by omega)
          have hmsq : 0 ≤ ((m : ℤ) - 1050) * ((m : ℤ) - 1050) := mul_self_nonneg _
          linarith only [hu9', hm1050, h4m, hprod, hmsq])
  · -- `2 <= d1 <= 7`, `D = 1`, `lam = 2`!
    have hd1_ge2 : 2 ≤ d1 := by omega
    let D := 1; let lam := 2
    let E_tot := ((4 * m - 1) * (4 * m - 2) + 2) / 3
    let e_C1 := (4 * L + (m - 2 - d1) * L) / 2
    let J := (m - 1) * (aR + bR - (2 * m - 3))
    let rhs := 2 * (E_tot - e_C1) - J
    let C := (rhs - 4 * w_max - 1) / (aR + bR - 2)
    by_cases hm_fin : m ≤ 1049
    · have hchk : checkR1D27 m d1 = true := by
        have hi : 555 + 33 * ((m - 555) / 33) + (m - 555) % 33 = m := by omega
        have hd_cases : d1 = 2 ∨ d1 = 3 ∨ d1 = 4 ∨ d1 = 5 ∨ d1 = 6 ∨ d1 = 7 := by omega
        rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · have h1 := checkR1D27_d2 ⟨(m - 555) / 33, by omega⟩ ⟨(m - 555) % 33, Nat.mod_lt _ (by omega)⟩; dsimp only at h1; rwa [hi] at h1
        · have h1 := checkR1D27_d3 ⟨(m - 555) / 33, by omega⟩ ⟨(m - 555) % 33, Nat.mod_lt _ (by omega)⟩; dsimp only at h1; rwa [hi] at h1
        · have h1 := checkR1D27_d4 ⟨(m - 555) / 33, by omega⟩ ⟨(m - 555) % 33, Nat.mod_lt _ (by omega)⟩; dsimp only at h1; rwa [hi] at h1
        · have h1 := checkR1D27_d5 ⟨(m - 555) / 33, by omega⟩ ⟨(m - 555) % 33, Nat.mod_lt _ (by omega)⟩; dsimp only at h1; rwa [hi] at h1
        · have h1 := checkR1D27_d6 ⟨(m - 555) / 33, by omega⟩ ⟨(m - 555) % 33, Nat.mod_lt _ (by omega)⟩; dsimp only at h1; rwa [hi] at h1
        · have h1 := checkR1D27_d7 ⟨(m - 555) / 33, by omega⟩ ⟨(m - 555) % 33, Nat.mod_lt _ (by omega)⟩; dsimp only at h1; rwa [hi] at h1
      unfold checkR1D27 at hchk
      have c11 := (Bool.and_eq_true _ _).mp hchk; have hdir8 := of_decide_eq_true c11.2
      have c10 := (Bool.and_eq_true _ _).mp c11.1; have hvz8 := of_decide_eq_true c10.2
      have c9 := (Bool.and_eq_true _ _).mp c10.1; have hs7 := of_decide_eq_true c9.2
      have c8 := (Bool.and_eq_true _ _).mp c9.1; have hs6 := of_decide_eq_true c8.2
      have c7 := (Bool.and_eq_true _ _).mp c8.1; have hs5 := of_decide_eq_true c7.2
      have c6 := (Bool.and_eq_true _ _).mp c7.1; have hs4 := of_decide_eq_true c6.2
      have c5 := (Bool.and_eq_true _ _).mp c6.1; have hs3 := of_decide_eq_true c5.2
      have c4 := (Bool.and_eq_true _ _).mp c5.1; have hs2 := of_decide_eq_true c4.2
      have c3 := (Bool.and_eq_true _ _).mp c4.1; have hs1 := of_decide_eq_true c3.2
      have c2 := (Bool.and_eq_true _ _).mp c3.1; have hs0 := of_decide_eq_true c2.2
      have c1 := (Bool.and_eq_true _ _).mp c2.1; have hC2 := of_decide_eq_true c1.2
      have hrhs_ok := of_decide_eq_true c1.1
      clear hchk c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      have hC_lt : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
          lam * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) := by
        have hmul : (aR + bR - 2) * C ≤ rhs - 4 * w_max - 1 := Nat.mul_div_le _ _
        have hrhs_le : rhs + J ≤ 2 * (E_tot - e_C1) := by
          have hpos_r : 0 < rhs := by change 4 * w_max + 2 ≤ rhs at hrhs_ok; omega
          dsimp only [rhs] at hpos_r ⊢; omega
        have hle_sum : 2 * (E_tot - e_C1) ≤
            2 * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) :=
          Nat.mul_le_mul_left 2 hsum_R_cross
        change 4 * w_max + 2 ≤ rhs at hrhs_ok
        dsimp only [D, lam]; omega
      have hC2' : lam * w_max + 2 * D ≤ C := hC2
      have hphi0 := phi2_init_linear (by omega : D ≤ lam) (by omega) (by omega) R
        (fun v => (attachSet C1 (f v)).card) hw_le hJ_le hC_lt
      have hge4D : ∀ t : ℕ, t < 8 → 4 * D ≤ (r1StepState L D C lam t w_max).1 := by
        intro t ht
        have htc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
        rcases htc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs0
        · exact hs1
        · exact hs2
        · exact hs3
        · exact hs4
        · exact hs5
        · exact hs6
        · exact hs7
      have hC_w8 : lam * (r1StepState L D C lam 8 w_max).2 + 8 * D ≤ C := by
        have hpos8 : 1 ≤ (r1StepState L D C lam 8 w_max).1 := by
          have : (m + 3) / 2 - 1 ≤ (r1StepState L D C lam 8 w_max).1 := hvz8
          omega
        change 1 ≤ C - lam * (r1StepState L D C lam 8 w_max).2 - 8 * D at hpos8
        omega
      obtain ⟨K8, hK4, hw8, hc, h2c, _, hphi8, hdeg8⟩ :=
        iter_r1_core (by omega) hd1_lo (le_refl 1) hBipGHLM hKneser hTop2 hB_bip hB_no2m C1
          hR_bip hR_free f hfSide (fun u v h => (hfAdj u v).mp h) hfDisjC hnoMidC hw_le (by omega)
          hphi0 8 hge4D (by omega)
      clear hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hge4D hC2 hC2' hrhs_ok
      let st8 := r1StepState L D C lam 8 w_max
      have hu8_eq : st8.1 = C - lam * st8.2 - 8 * D := r1StepState_fst L D C lam 8 w_max
      have humin8 : ∀ v ∈ K8, st8.1 ≤ C - lam * (attachSet C1 (f v)).card - 8 * D := by
        intro v hv
        have h1 : lam * (attachSet C1 (f v)).card ≤ lam * st8.2 := Nat.mul_le_mul_left lam (hw8 v hv)
        rw [hu8_eq]; omega
      have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by omega
      have hmax_eq : max aR bR = aR := by omega
      exact core_close_by_vz (by omega) (le_refl 1) hJVZ hR_bip hR_free K8 _ hK4 hc h2c
        humin8 hphi8 hdeg8 (by rw [one_mul]; exact hvz8)
        (by rw [hmin_eq, hmax_eq, one_mul]; exact hdir8)
    · -- Infinite symbolic tail `m >= 1050` for `r = 1, 2 <= d1 <= 7` (`D = 1, lam = 2`)!
      have hm1050 : 1050 ≤ m := by omega
      obtain ⟨hrhs_ok_inf, hC2', hu8_tight, hge4D, hC_w8⟩ :=
        r1_d27_inf_bounds_and_steps m d1 hm1050 hd1_ge2 hd1_hi
      have hC_lt : (aR + bR - 2) * C + 2 * lam * w_max + (lam - D) * J <
          lam * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) := by
        have hmul : (aR + bR - 2) * C ≤ rhs - 4 * w_max - 1 := Nat.mul_div_le _ _
        have hrhs_le : rhs + J ≤ 2 * (E_tot - e_C1) := by
          have hpos_r : 0 < rhs := by change 4 * w_max + 2 ≤ rhs at hrhs_ok_inf; omega
          dsimp only [rhs] at hpos_r ⊢; omega
        have hle_sum : 2 * (E_tot - e_C1) ≤
            2 * (bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card) :=
          Nat.mul_le_mul_left 2 hsum_R_cross
        change 4 * w_max + 2 ≤ rhs at hrhs_ok_inf
        dsimp only [D, lam]; omega
      have hC2'' : lam * w_max + 2 * D ≤ C := hC2'
      have hphi0 := phi2_init_linear (by omega : D ≤ lam) (by omega)
        (by dsimp only [D, lam]; omega) R (fun v => (attachSet C1 (f v)).card) hw_le hJ_le hC_lt
      have hC_w8'' : lam * (r1StepState L D C lam 8 w_max).2 + 8 * D ≤ C := hC_w8
      obtain ⟨K8, hK4, hw8, hc, h2c, _, hphi8, hdeg8⟩ :=
        iter_r1_core (by omega) hd1_lo (le_refl 1) hBipGHLM hKneser hTop2 hB_bip hB_no2m C1
          hR_bip hR_free f hfSide (fun u v h => (hfAdj u v).mp h) hfDisjC hnoMidC hw_le (by omega)
          hphi0 8 hge4D (by omega)
      let st8 := r1StepState L D C lam 8 w_max
      have hu8_eq : st8.1 = C - lam * st8.2 - 8 * D := r1StepState_fst L D C lam 8 w_max
      have humin8 : ∀ v ∈ K8, st8.1 ≤ C - lam * (attachSet C1 (f v)).card - 8 * D := by
        intro v hv
        have h1 : lam * (attachSet C1 (f v)).card ≤ lam * st8.2 := Nat.mul_le_mul_left lam (hw8 v hv)
        rw [hu8_eq]; omega
      have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by omega
      have hmax_eq : max aR bR = aR := by omega
      have hu8' : 805 * m ≤ 1000 * st8.1 + 57000 := hu8_tight
      exact core_close_by_vz (by omega) (le_refl 1) hJVZ hR_bip hR_free K8 _ hK4 hc h2c
        humin8 hphi8 hdeg8 (by omega) (by
          rw [hmin_eq, hmax_eq, one_mul]
          by_cases hu : m - 1 ≤ st8.1
          · exact le_trans (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ (by omega))
          · have h1 : 1 ≤ m := (by omega); have h2 : 1 + d1 ≤ 3 * m := by omega
            have haR_le : aR ≤ 3 * m - 3 := by omega
            have h3 : 3 ≤ 3 * m := by omega
            have haR2 : 2 ≤ m - 1 + aR := by omega
            have haR0 : 0 ≤ aR := Nat.zero_le _
            zify [h1, h2, h3, haR2] at hu8' hm1050 haR_le hu haR0 ⊢
            have hpa : 0 ≤ ((m : ℤ) - 1 - st8.1) * (3 * m - 3 - aR) := mul_nonneg (by omega) (by omega)
            have hpm : 0 ≤ (4 * (m : ℤ) - 6) * (1000 * st8.1 + 57000 - 805 * m) := mul_nonneg (by omega) (by omega)
            have hms : 0 ≤ ((m : ℤ) - 1050) * m := mul_nonneg (by omega) (by omega)
            linarith only [hu8', hm1050, haR_le, hu, haR0, hpa, hpm, hms])

/-- Initial `phi2` setup for `D = 1` with capped weight `u(v) = c0 - min (w v) w_cap`, when at most
`N_exc` vertices exceed `w_cap` (each bounded by `w_tot_max`). -/
private lemma phi2_init_capped {aR bR c0 w_cap w_tot_max N_exc : ℕ}
    (hab : 2 ≤ aR + bR) (hc0 : w_cap ≤ c0)
    (R : SimpleGraph (Fin aR ⊕ Fin bR)) (w : Fin aR ⊕ Fin bR → ℕ)
    (hw_max : ∀ v, w v ≤ w_tot_max)
    (hN_exc : (Finset.univ.filter fun v : Fin aR ⊕ Fin bR => w_cap < w v).card ≤ N_exc)
    (hineq : (aR + bR - 2) * c0 + 2 * w_cap + N_exc * (w_tot_max - w_cap) <
      bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, w v) :
    phi2Loc (Finset.univ : Finset (Fin aR ⊕ Fin bR)) (fun v => c0 - min (w v) w_cap) <
      1 * bipEdgesInLoc R Finset.univ := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => c0 - min (w v) w_cap
  have hcard : (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card = aR + bR := by simp
  have hsum_min : ∑ v : Fin aR ⊕ Fin bR, u v + ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap = (aR + bR) * c0 := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ v : Fin aR ⊕ Fin bR, u v + min (w v) w_cap = c0 := fun v => by
      have : min (w v) w_cap ≤ w_cap := min_le_right _ _
      dsimp only [u]; omega
    simp_rw [hpt]; rw [Finset.sum_const, hcard, smul_eq_mul]
  let E_exc := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => w_cap < w v
  have hsum_gap : ∑ v : Fin aR ⊕ Fin bR, w v ≤
      ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap + N_exc * (w_tot_max - w_cap) := by
    have hpt : ∀ v : Fin aR ⊕ Fin bR, w v ≤ min (w v) w_cap + (if w_cap < w v then w_tot_max - w_cap else 0) := by
      intro v; have := hw_max v; split_ifs with hlt <;> omega
    calc ∑ v, w v ≤ ∑ v, (min (w v) w_cap + if w_cap < w v then w_tot_max - w_cap else 0) :=
          Finset.sum_le_sum fun v _ => hpt v
      _ = (∑ v, min (w v) w_cap) + ∑ v, (if w_cap < w v then w_tot_max - w_cap else 0) := Finset.sum_add_distrib
      _ = (∑ v, min (w v) w_cap) + E_exc.card * (w_tot_max - w_cap) := by
          congr 1; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      _ ≤ (∑ v, min (w v) w_cap) + N_exc * (w_tot_max - w_cap) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hN_exc) _
  have htop2_ge : 2 * (c0 - w_cap) ≤
      (((Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hcard]; omega : 1 < (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card)
    have hmem : u x + u y ∈ (Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2) :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
    obtain ⟨mv, hmv⟩ := Finset.max_of_nonempty ⟨_, hmem⟩
    rw [hmv]; dsimp only [Option.getD]
    have hle : u x + u y ≤ mv := WithBot.coe_le_coe.mp (hmv ▸ Finset.le_max hmem)
    have hux : c0 - w_cap ≤ u x := by have := min_le_right (w x) w_cap; dsimp only [u]; omega
    have huy : c0 - w_cap ≤ u y := by have := min_le_right (w y) w_cap; dsimp only [u]; omega
    omega
  unfold phi2Loc; rw [one_mul]
  set top2 := (((Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)
  change 2 * (c0 - w_cap) ≤ top2 at htop2_ge
  change (∑ v : Fin aR ⊕ Fin bR, u v) - top2 < bipEdgesInLoc R Finset.univ
  by_cases hle : top2 ≤ ∑ v : Fin aR ⊕ Fin bR, u v
  · zify [hab, hc0, hle] at hsum_min hsum_gap htop2_ge hineq ⊢
    nlinarith
  · have hzero : (∑ v : Fin aR ⊕ Fin bR, u v) - top2 = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    rw [hzero]
    by_contra he0
    have he_eq : bipEdgesInLoc R Finset.univ = 0 := by omega
    rw [he_eq, zero_add] at hineq
    have hsm : ∑ v : Fin aR ⊕ Fin bR, min (w v) w_cap ≤ (aR + bR) * w_cap := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w_cap := Finset.sum_le_sum fun v _ => min_le_right _ _
        _ = (aR + bR) * w_cap := by rw [Finset.sum_const, hcard, smul_eq_mul]
    zify [hab, hc0] at hineq hsum_gap hsm; nlinarith

/-- Kneser Jump 1 pigeonhole exception cap: if `2 * (d1 + d2) + 5 < m`, at most `2` vertices in `R`
have BOTH `3 * w1(v) > L1` and `3 * w2(v) > L2`. -/
private lemma jump1_exc_le_two {a b aR bR m d1 d2 : ℕ} (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hgap : 2 * (d1 + d2) + 5 < m) (hKneser : KneserBounds_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    (hdisjC : ∀ z, ¬ (inCycle C1 z ∧ inCycle C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfDisj1 : ∀ v, ¬ inCycle C1 (f v)) (hfDisj2 : ∀ v, ¬ inCycle C2 (f v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v}))
    (hnoMid2 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C2 z ∨ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
      m + d1 < 3 * (attachSet C1 (f v)).card ∧ m + d2 < 3 * (attachSet C2 (f v)).card).card ≤ 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
  have hD1 := (hKneser (m + d1) (by omega) (attachSet C1 (f v)) (attachSet C1 (f w))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attachSet_forb2 (by omega) hd1 C1 (f v) (hfDisj1 v) (hnoMid1 v))
    (attachSet_forb2 (by omega) hd1 C1 (f w) (hfDisj1 w) (hnoMid1 w))).1 hv1 hw1
  have hD2 := (hKneser (m + d2) (by omega) (attachSet C2 (f v)) (attachSet C2 (f w))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv2; omega))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
    (attachSet_forb2 (by omega) hd2 C2 (f v) (hfDisj2 v) (hnoMid2 v))
    (attachSet_forb2 (by omega) hd2 C2 (f w) (hfDisj2 w) (hnoMid2 w))).1 hv2 hw2
  have hsame_f : ((f v).isLeft ∧ (f w).isLeft) ∨ ((f v).isRight ∧ (f w).isRight) := by
    have hfv := hfSide v; have hfw := hfSide w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      · cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hB_no2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdisjC (fun h => hvw (f.injective h))
    hsame_f (hfDisj1 v) (hfDisj2 v) (hfDisj1 w) (hfDisj2 w) (by omega))

/-- Kneser Jump 2 + trivial `|D_j| >= w_j` exception cap: at most `2` vertices in `R` have BOTH
`2 * L1 < 5 * w1(v)` and `7 * w2(v) + 5 * L1 >= 7 * (m + d1 + d2 + 2)`. -/
private lemma jump2_exc_le_two {a b aR bR m d1 d2 : ℕ} (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hKneser : KneserBounds_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    (hdisjC : ∀ z, ¬ (inCycle C1 z ∧ inCycle C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfDisj1 : ∀ v, ¬ inCycle C1 (f v)) (hfDisj2 : ∀ v, ¬ inCycle C2 (f v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
      2 * (m + d1) < 5 * (attachSet C1 (f v)).card ∧
      7 * (m + d1 + d2 + 2) ≤ 5 * (m + d1) + 7 * (attachSet C2 (f v)).card).card ≤ 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
  have hD1 := (hKneser (m + d1) (by omega) (attachSet C1 (f v)) (attachSet C1 (f w))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attachSet_forb2 (by omega) hd1 C1 (f v) (hfDisj1 v) (hnoMid1 v))
    (attachSet_forb2 (by omega) hd1 C1 (f w) (hfDisj1 w) (hnoMid1 w))).2.1 hv1 hw1
  have hD2 : (attachSet C2 (f v)).card ≤
      ((attachSet C2 (f v) ×ˢ attachSet C2 (f w)).image (fun p => p.1 - p.2)).card :=
    diff_card_ge_left (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
  have hsame_f : ((f v).isLeft ∧ (f w).isLeft) ∨ ((f v).isRight ∧ (f w).isRight) := by
    have hfv := hfSide v; have hfw := hfSide w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      · cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hB_no2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdisjC (fun h => hvw (f.injective h))
    hsame_f (hfDisj1 v) (hfDisj2 v) (hfDisj1 w) (hfDisj2 w) (by omega))

/-- Kneser Jump 3 + trivial `|D_j| >= w_j` exception cap: at most `2` vertices in `R` have BOTH
`3 * L1 < 7 * w1(v)` and `4 * (m + d1 + d2 + 2) <= 3 * L1 + 4 * w2(v)`. -/
private lemma jump3_exc_le_two {a b aR bR m d1 d2 : ℕ} (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hKneser : KneserBounds_T)
    {B : SimpleGraph (Fin a ⊕ Fin b)} (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    (hdisjC : ∀ z, ¬ (inCycle C1 z ∧ inCycle C2 z))
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfDisj1 : ∀ v, ¬ inCycle C1 (f v)) (hfDisj2 : ∀ v, ¬ inCycle C2 (f v))
    (hnoMid1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v})) :
    letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
    (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
      3 * (m + d1) < 7 * (attachSet C1 (f v)).card ∧
      4 * (m + d1 + d2 + 2) ≤ 3 * (m + d1) + 4 * (attachSet C2 (f v)).card).card ≤ 2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  apply card_le_two_of_no_same_side_pair
  intro v hv w hw hvw hsame
  obtain ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨hw1, hw2⟩ := (Finset.mem_filter.mp hw).2
  have hD1 := (hKneser (m + d1) (by omega) (attachSet C1 (f v)) (attachSet C1 (f w))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv1; omega))
    (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw1; omega))
    (attachSet_forb2 (by omega) hd1 C1 (f v) (hfDisj1 v) (hnoMid1 v))
    (attachSet_forb2 (by omega) hd1 C1 (f w) (hfDisj1 w) (hnoMid1 w))).2.2.1 hv1 hw1
  have hD2 : (attachSet C2 (f v)).card ≤
      ((attachSet C2 (f v) ×ˢ attachSet C2 (f w)).image (fun p => p.1 - p.2)).card :=
    diff_card_ge_left (Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hw2; omega))
  have hsame_f : ((f v).isLeft ∧ (f w).isLeft) ∨ ((f v).isRight ∧ (f w).isRight) := by
    have hfv := hfSide v; have hfw := hfSide w
    rcases hsame with ⟨hl1, hl2⟩ | ⟨hr1, hr2⟩
    · exact Or.inl ⟨hfv.mpr hl1, hfw.mpr hl2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : f v with
        | inl _ => exfalso; have : v.isLeft := hfv.mp (by rw [h]; rfl); cases v <;> simp at this hr1
        | inr _ => rfl
      · cases h : f w with
        | inl _ => exfalso; have : w.isLeft := hfw.mp (by rw [h]; rfl); cases w <;> simp at this hr2
        | inr _ => rfl
  exact hB_no2m (two_cycle_pigeonhole (by omega) hd1 hd2 C1 C2 hdisjC (fun h => hvw (f.injective h))
    hsame_f (hfDisj1 v) (hfDisj2 v) (hfDisj1 w) (hfDisj2 w) (by omega))

private lemma induce_copy_of_subset {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : ∀ z, S z → T z) : G.induce S ⊑ G.induce T :=
  ⟨⟨⟨fun z => ⟨z.val, hST z.val z.property⟩, fun h => h⟩,
    fun u v h => Subtype.ext (by
      change (⟨u.val, hST u.val u.property⟩ : T) = ⟨v.val, hST v.val v.property⟩ at h
      exact congrArg (Subtype.val : T → V) h)⟩⟩

/-- Pure-`ℕ` quadratic closures for `r = 2`, `d_2 > m / 5` (all 3 cases) and `d_2 <= m / 5` `phi2` init. -/
private lemma r2_hi_arith_case1 (m d1 d2 w1 w2 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hbR_le : 2 * m - 2 - d1 - d2 ≤ m - 1) (hd2m : d2 ≤ m - 2)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (hcr1 : cr1 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w1)
    (hcr2 : cr2 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w2)
    (heR : eR ≤ (2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (hw2 : w2 ≤ 14) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hc1 : 2 * cr1 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr1
    have := Nat.mul_le_mul_left (4 * m - 3 - 2 * d1 - 2 * d2) h2w1
    have : 2 * ((4 * m - 3 - 2 * d1 - 2 * d2) * w1) = (4 * m - 3 - 2 * d1 - 2 * d2) * (2 * w1) := by ring
    omega
  have hc2 : cr2 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * 14 := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr2
    exact le_trans hcr2 (Nat.mul_le_mul_left _ hw2)
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m3 : 3 ≤ 4 * m := by omega
  have hz_4m31 : 2 * d1 ≤ 4 * m - 3 := (by omega); have hz_4m32 : 2 * d2 ≤ 4 * m - 3 - 2 * d1 := by omega
  have hz_2m1 : 1 ≤ 2 * m := (by omega); have hz_2m11 : d1 ≤ 2 * m - 1 := (by omega); have hz_2m12 : d2 ≤ 2 * m - 1 - d1 := by omega
  have hz_2m2 : 2 ≤ 2 * m := (by omega); have hz_2m21 : d1 ≤ 2 * m - 2 := (by omega); have hz_2m22 : d2 ≤ 2 * m - 2 - d1 := by omega
  have hz_1m : 1 ≤ m := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_4m1, hz_4m2, hz_4m3, hz_4m31, hz_4m32,
    hz_2m1, hz_2m11, hz_2m12, hz_2m2, hz_2m21, hz_2m22, hz_1m] at hB heC1 heC2 h12 hc1 hc2 heR hm hd1_lo hd1_hi hbR_le hd2m
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) + 28 * (4 * m - 3 - 2 * d1 - 2 * d2) +
        2 * ((2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))) := by
    linarith only [hB, heC1, heC2, h12, hc1, hc2, heR]
  have hprod : 0 ≤ ((d2 : ℤ) + d1 + 1 - m) * (m - 2 - d2) := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ (m : ℤ) * (d2 + d1 + 1 - m) := mul_nonneg (by omega) (by omega)
  have hd1_m : 0 ≤ (7 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have hd1_d2 : 0 ≤ (7 - (d1 : ℤ)) * d2 := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_hi, hbR_le, hd2m, hprod, hm_d2, hd1_m, hd1_d2, hd1_sq, hm_sq]

private lemma r2_hi_arith_case2 (m d1 d2 w1 w2 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd2m : ¬ d2 ≤ m - 2)
    (hsum_le : d1 + d2 ≤ 2 * m - 2)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (hcr1 : cr1 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w1)
    (hcr2 : cr2 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w2)
    (heR : eR ≤ (2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (hw2 : w2 ≤ 14) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hc1 : 2 * cr1 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr1
    have := Nat.mul_le_mul_left (4 * m - 3 - 2 * d1 - 2 * d2) h2w1
    have : 2 * ((4 * m - 3 - 2 * d1 - 2 * d2) * w1) = (4 * m - 3 - 2 * d1 - 2 * d2) * (2 * w1) := by ring
    omega
  have hc2 : cr2 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * 14 := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr2
    exact le_trans hcr2 (Nat.mul_le_mul_left _ hw2)
  have hd2_ge : m - 1 ≤ d2 := by omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_1m : 1 ≤ m := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m3 : 3 ≤ 4 * m := by omega
  have hz_4m31 : 2 * d1 ≤ 4 * m - 3 := (by omega); have hz_4m32 : 2 * d2 ≤ 4 * m - 3 - 2 * d1 := by omega
  have hz_2m1 : 1 ≤ 2 * m := (by omega); have hz_2m11 : d1 ≤ 2 * m - 1 := (by omega); have hz_2m12 : d2 ≤ 2 * m - 1 - d1 := by omega
  have hz_2m2 : 2 ≤ 2 * m := (by omega); have hz_2m21 : d1 ≤ 2 * m - 2 := (by omega); have hz_2m22 : d2 ≤ 2 * m - 2 - d1 := by omega
  zify [hz_2m, hz_d1, hz_1m, hz_4m1, hz_4m2, hz_4m3, hz_4m31, hz_4m32,
    hz_2m1, hz_2m11, hz_2m12, hz_2m2, hz_2m21, hz_2m22] at hB heC1 heC2 h12 hc1 hc2 heR hm hd1_lo hd1_hi hd2_ge hsum_le
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + 4 * (m + d2) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) + 28 * (4 * m - 3 - 2 * d1 - 2 * d2) +
        2 * ((2 * m - 1 - d1 - d2) * (2 * m - 2 - d1 - d2))) := by
    linarith only [hB, heC1, heC2, h12, hc1, hc2, heR]
  have hprod : 0 ≤ ((d2 : ℤ) - (m - 1)) * (2 * m - 2 - d1 - d2) := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ ((m : ℤ) - d1) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d2' : 0 ≤ (m : ℤ) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d1 : 0 ≤ (m : ℤ) * d1 := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_hi, hd2_ge, hsum_le, hprod, hm_d2, hm_d2', hm_d1, hd1_sq, hm_sq]

private lemma r2_hi_arith_case3 (m d1 d2 w1 w2 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd2_5 : m < 5 * d2 + 5)
    (hbR_gt : ¬ 2 * m - 2 - d1 - d2 ≤ m - 1)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (hcr1 : cr1 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w1)
    (hcr2 : cr2 ≤ (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2)) * w2)
    (heR : eR ≤ (m - 1) * (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) - (m - 1))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (hw2 : w2 ≤ 14) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hc1 : 2 * cr1 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr1
    have := Nat.mul_le_mul_left (4 * m - 3 - 2 * d1 - 2 * d2) h2w1
    have : 2 * ((4 * m - 3 - 2 * d1 - 2 * d2) * w1) = (4 * m - 3 - 2 * d1 - 2 * d2) * (2 * w1) := by ring
    omega
  have hc2 : cr2 ≤ (4 * m - 3 - 2 * d1 - 2 * d2) * 14 := by
    have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) = 4 * m - 3 - 2 * d1 - 2 * d2 := by omega
    rw [hsum] at hcr2
    exact le_trans hcr2 (Nat.mul_le_mul_left _ hw2)
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := by omega
  have hz_1m : 1 ≤ m := (by omega); have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m3 : 3 ≤ 4 * m := by omega
  have hz_4m31 : 2 * d1 ≤ 4 * m - 3 := (by omega); have hz_4m32 : 2 * d2 ≤ 4 * m - 3 - 2 * d1 := by omega
  have hz_2m1 : 1 ≤ 2 * m := (by omega); have hz_2m11 : d1 ≤ 2 * m - 1 := (by omega); have hz_2m12 : d2 ≤ 2 * m - 1 - d1 := by omega
  have hz_2m2 : 2 ≤ 2 * m := (by omega); have hz_2m21 : d1 ≤ 2 * m - 2 := (by omega); have hz_2m22 : d2 ≤ 2 * m - 2 - d1 := by omega
  have h6 : m - 1 ≤ (m - 1) * (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_1m, hz_4m1, hz_4m2, hz_4m3, hz_4m31, hz_4m32,
    hz_2m1, hz_2m11, hz_2m12, hz_2m2, hz_2m21, hz_2m22, h6] at hB heC1 heC2 h12 hc1 hc2 heR hm hd1_lo hd1_hi hd2_5 hbR_gt
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        (4 * m - 3 - 2 * d1 - 2 * d2) * (m + d1 + 4) + 28 * (4 * m - 3 - 2 * d1 - 2 * d2) +
        2 * ((m - 1) * (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) - (m - 1))) := by
    linarith only [hB, heC1, heC2, h12, hc1, hc2, heR]
  have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hd12_prod : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ (m : ℤ) * (5 * d2 + 4 - m) := mul_nonneg (by omega) (by omega)
  have hm_d1 : 0 ≤ (7 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_hi, hd2_5, hd2_sq, hd1_sq, hd12_prod, hm_d2, hm_d1, hm_sq]

private lemma r2_lo_phi_arith (m d1 d2 w1 w2 w_cap c0 eC1 eC2 e12 cr1 cr2 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd2_le5 : 5 * d2 ≤ m)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + e12 + cr1 + cr2 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h2w2 : 2 * w2 ≤ m + d2 + 4)
    (hwc_le : 6 * w_cap ≤ 5 * m + 3 * d1 + 2 * d2 + 12)
    (hc0 : 30 * c0 ≤ 28 * m + 15 * d1 + 10 * d2 + 60 ∨ 21 * c0 ≤ 20 * m + 7 * d1 + 7 * d2) :
    (2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) - 2) * c0 + 2 * w_cap + 2 * (w1 + w2 - w_cap) <
      eR + (cr1 + cr2) := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have hsum : 2 * m - 1 - d1 - d2 + (2 * m - 2 - d1 - d2) - 2 = 4 * m - 5 - 2 * d1 - 2 * d2 := by omega
  rw [hsum]
  have hsub_le : 2 * w_cap + 2 * (w1 + w2 - w_cap) ≤ 2 * w_cap + 2 * (w1 + w2) := by omega
  suffices h : (4 * m - 5 - 2 * d1 - 2 * d2) * c0 + 2 * w_cap + 2 * (w1 + w2) < eR + (cr1 + cr2) by omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := (by omega); have hz_4m5 : 5 ≤ 4 * m := by omega
  have hz_4m51 : 2 * d1 ≤ 4 * m - 5 := (by omega); have hz_4m52 : 2 * d2 ≤ 4 * m - 5 - 2 * d1 := by omega
  rcases hc0 with hcA | hcB
  · have hmulc0 : 30 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) ≤
        (4 * m - 5 - 2 * d1 - 2 * d2) * (28 * m + 15 * d1 + 10 * d2 + 60) := by
      have := Nat.mul_le_mul_left (4 * m - 5 - 2 * d1 - 2 * d2) hcA
      have : 30 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) = (4 * m - 5 - 2 * d1 - 2 * d2) * (30 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_4m1, hz_4m2, hz_4m5, hz_4m51, hz_4m52] at hB heC1 heC2 h12 h2w1 h2w2 hwc_le hmulc0 hm hd1_lo hd1_hi hd12 hd2_le5 ⊢
    by_contra hge
    have hpoly : 20 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        30 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)))) +
        2 * (4 * m - 5 - 2 * d1 - 2 * d2) * (28 * m + 15 * d1 + 10 * d2 + 60) +
        20 * (5 * m + 3 * d1 + 2 * d2 + 12) + 60 * (m + d1 + 4 + (m + d2 + 4)) := by
      linarith only [hB, heC1, heC2, h12, h2w1, h2w2, hwc_le, hmulc0, hge]
    have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
    have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
    have hd12_prod : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
    have hm_d2 : 0 ≤ ((m : ℤ) - 555) * (d2 - 1) := mul_nonneg (by omega) (by omega)
    have hm_d1 : 0 ≤ (7 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_hi, hd12, hd2_le5, hd2_sq, hd1_sq, hd12_prod, hm_d2, hm_d1, hm_sq]
  · have hmulc0 : 21 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) ≤
        (4 * m - 5 - 2 * d1 - 2 * d2) * (20 * m + 7 * d1 + 7 * d2) := by
      have := Nat.mul_le_mul_left (4 * m - 5 - 2 * d1 - 2 * d2) hcB
      have : 21 * ((4 * m - 5 - 2 * d1 - 2 * d2) * c0) = (4 * m - 5 - 2 * d1 - 2 * d2) * (21 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_4m1, hz_4m2, hz_4m5, hz_4m51, hz_4m52] at hB heC1 heC2 h12 h2w1 h2w2 hwc_le hmulc0 hm hd1_lo hd1_hi hd12 hd2_le5 ⊢
    by_contra hge
    have hpoly : 14 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        21 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)))) +
        2 * (4 * m - 5 - 2 * d1 - 2 * d2) * (20 * m + 7 * d1 + 7 * d2) +
        14 * (5 * m + 3 * d1 + 2 * d2 + 12) + 42 * (m + d1 + 4 + (m + d2 + 4)) := by
      linarith only [hB, heC1, heC2, h12, h2w1, h2w2, hwc_le, hmulc0, hge]
    have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
    have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
    have hd12_prod : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
    have hm_d2 : 0 ≤ ((m : ℤ) - 555) * (d2 - 1) := mul_nonneg (by omega) (by omega)
    have hm_d1 : 0 ≤ ((m : ℤ) - 555) * (d1 - 1) := mul_nonneg (by omega) (by omega)
    have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_hi, hd12, hd2_le5, hd2_sq, hd1_sq, hd12_prod, hm_d2, hm_d1, hm_sq]

/-- Helper for 6 sequential rounds of `r2_one_round` + VZ closure (`d_2 <= m / 5`). -/
private lemma r2_six_rounds {m d1 d2 w_cap c0 : ℕ} (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hd12 : d1 ≤ d2) (hd2_le : d2 ≤ m / 5)
    (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T) (hBipGHLM : BipGHLM_T) (hJVZ : JacksonVZ_T)
    {B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    {R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfDisj1 : ∀ v, ¬ inCycle C1 (f v)) (hfDisj2 : ∀ v, ¬ inCycle C2 (f v))
    (hnoMid1_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v}))
    (hnoMid2_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C2 z ∨ z = f v}))
    (hu0_ge : m / 10 ≤ c0 - w_cap) (hA0_ge : 2 * m / 7 ≤ c0 - ((m + d1) + (m + d2)) / 3)
    (hphi0 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
      phi2Loc (Finset.univ : Finset (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
        (fun v => c0 - min ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card) w_cap) <
        1 * bipEdgesInLoc R Finset.univ) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  let aR := 2 * m - 1 - d1 - d2; let bR := 2 * m - 2 - d1 - d2
  obtain ⟨K0, _, hK0_4, hK0_c, hK0_2c, hK0_3c, hK0_phi, hK0_deg⟩ :=
    reextract_core (le_refl 1) (by omega : 2 * 1 ≤ m / 10) hTop2 hR_bip Finset.univ
      (fun v => c0 - min ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card) w_cap)
      (by simp; omega) (fun v _ => by have := min_le_right ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card) w_cap; omega) hphi0
  have hr2_step_help : ∀ (off u_cur u_next q1 : ℕ),
      10 ≤ u_cur → u_cur ≤ m →
      L1 < (q1 + 1) * (u_cur - 2) → L2 < (q1 + 1) * (u_cur - 3) →
      3 * u_next + 3 * (off + 2) + 7 + 2 * q1 ≤ 3 * (c0 - (L1 + L2) / 3) + 2 * u_cur →
      u_next ≤ c0 - (((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3 +
        ((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3) - (off + 2) := by
    intro off u_cur u_next q1 hu10 hum hq1 hq2 harith
    have hd1_q : L1 / (u_cur - 2) ≤ q1 := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < u_cur - 2)).mpr hq1; omega
    have hd2_q : L2 / (u_cur - 3) ≤ q1 := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < u_cur - 3)).mpr hq2; omega
    have h31 : 3 * (((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3) ≤
        (m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2) := Nat.mul_div_le _ 3
    have h32 : 3 * (((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3) ≤
        (m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3) := Nat.mul_div_le _ 3
    dsimp only [L1, L2] at hd1_q hd2_q harith; omega
  have hK0_umin : ∀ v ∈ K0, m / 10 ≤ c0 - min ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card) w_cap - 0 :=
    fun v _ => by have := min_le_right ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card) w_cap; omega
  obtain ⟨K1, hK1_4, hK1_c, hK1_2c, hK1_3c, hK1_um, hK1_phi, hK1_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v K0 hK0_4 hK0_c hK0_2c hK0_3c hK0_umin
      (by simpa using hK0_phi) hK0_deg
      (hr2_step_help 0 (m / 10) (35 * m / 100 - 15) 14 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K2, hK2_4, hK2_c, hK2_2c, hK2_3c, hK2_um, hK2_phi, hK2_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v K1 hK1_4 hK1_c hK1_2c hK1_3c hK1_um hK1_phi hK1_deg
      (hr2_step_help 2 (35 * m / 100 - 15) (51 * m / 100 - 18) 5 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K3, hK3_4, hK3_c, hK3_2c, hK3_3c, hK3_um, hK3_phi, hK3_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v K2 hK2_4 hK2_c hK2_2c hK2_3c hK2_um hK2_phi hK2_deg
      (hr2_step_help 4 (51 * m / 100 - 18) (62 * m / 100 - 21) 3 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K4, hK4_4, hK4_c, hK4_2c, hK4_3c, hK4_um, hK4_phi, hK4_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v K3 hK3_4 hK3_c hK3_2c hK3_3c hK3_um hK3_phi hK3_deg
      (hr2_step_help 6 (62 * m / 100 - 21) (69 * m / 100 - 23) 3 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K5, hK5_4, hK5_c, hK5_2c, hK5_3c, hK5_um, hK5_phi, hK5_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v K4 hK4_4 hK4_c hK4_2c hK4_3c hK4_um hK4_phi hK4_deg
      (hr2_step_help 8 (69 * m / 100 - 23) (73 * m / 100 - 26) 2 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L1, L2]; omega))
  obtain ⟨K6, hK6_4, hK6_c, hK6_2c, _, hK6_um, hK6_phi, hK6_deg⟩ :=
    r2_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v K5 hK5_4 hK5_c hK5_2c hK5_3c hK5_um hK5_phi hK5_deg
      (hr2_step_help 10 (73 * m / 100 - 26) (76 * m / 100 - 29) 2 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L1, L2]; omega))
  have hmin_eq : min (m - 1) (max aR bR) = m - 1 := by dsimp only [aR, bR]; omega
  have hmax_eq : max aR bR = aR := by dsimp only [aR, bR]; omega
  exact core_close_by_vz (by omega) (le_refl 1) hJVZ hR_bip hR_free K6 _ hK6_4 hK6_c hK6_2c
    hK6_um hK6_phi hK6_deg (by omega) (by
      rw [hmin_eq, hmax_eq, one_mul]
      set u6 := 76 * m / 100 - 29
      have hu6 : 76 * m ≤ 100 * u6 + 3000 := by omega
      have h1 : 1 ≤ m := (by omega); have h2 : aR ≤ 2 * m - 3 := by dsimp only [aR]; omega
      have h3 : 3 ≤ 2 * m := (by omega); have h4 : 2 ≤ m - 1 + aR := by dsimp only [aR]; omega
      have hu6_lt : u6 < m - 1 := by omega
      have haR0 : 0 ≤ aR := Nat.zero_le _
      zify [h1, h3, h4] at h2 hm hu6 hu6_lt haR0 ⊢
      have hp1 : 0 ≤ ((m : ℤ) - 1 - u6) * (2 * m - 3 - aR) := mul_nonneg (by omega) (by omega)
      have hp2 : 0 ≤ (3 * (m : ℤ) - 6) * (100 * u6 + 3000 - 76 * m) := mul_nonneg (by omega) (by omega)
      have hp3 : 0 ≤ ((m : ℤ) - 555) * m := mul_nonneg (by omega) (by omega)
      linarith only [h2, hm, hu6, hu6_lt, haR0, hp1, hp2, hp3])

/-- Complete closure of `r = 2` (`1 <= d1 <= 7`, `d1 <= d2`) for ALL `m >= 555` to infinity! -/
private lemma close_r2 {m d1 d2 : ℕ} (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hd12 : d1 ≤ d2) (hle2 : (m + d1) + (m + d2) ≤ 4 * m - 2)
    (hCycB : CycleBounds_T) (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T)
    (hBipGHLM : BipGHLM_T) (hJVZ : JacksonVZ_T)
    {B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (hB_noMid1 : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ B))
    (hB_edges : (4 * m - 1) * (4 * m - 2) ≤
      3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card)
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2)
    (hdisjL : Disjoint C1.leftSet C2.leftSet) (hdisjR : Disjoint C1.rightSet C2.rightSet)
    (hnoMid2 : ∀ k : ℕ, m ≤ k → k < m + d2 →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inCycle C1 z}))
    {R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfL_sub : ∀ x, ∃ x0 : Fin (4 * m - 1), f (Sum.inl x) = Sum.inl x0 ∧ x0 ∉ C1.leftSet ∪ C2.leftSet)
    (hfR_sub : ∀ y, ∃ y0 : Fin (4 * m - 2), f (Sum.inr y) = Sum.inr y0 ∧ y0 ∉ C1.rightSet ∪ C2.rightSet)
    (hfL_surj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.leftSet ∪ C2.leftSet → ∃ x, f (Sum.inl x) = Sum.inl x0)
    (hfR_surj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rightSet ∪ C2.rightSet → ∃ y, f (Sum.inr y) = Sum.inr y0)
    (he_decomp : (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C2.leftSet ∧ p.2 ∈ C2.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∧ p.2 ∈ C2.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      bipEdgesInLoc R Finset.univ) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  let aR := 2 * m - 1 - d1 - d2; let bR := 2 * m - 2 - d1 - d2
  have hdisjC : ∀ z, ¬ (inCycle C1 z ∧ inCycle C2 z) := by
    intro z ⟨h1, h2⟩; cases z with
    | inl u => exact Finset.disjoint_left.mp hdisjL h1 h2
    | inr w => exact Finset.disjoint_left.mp hdisjR h1 h2
  have hfDisj1 : ∀ v, ¬ inCycle C1 (f v) := by
    intro v; cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; rw [hfx]; exact fun h => hx0 (Finset.mem_union_left _ h)
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; rw [hfy]; exact fun h => hy0 (Finset.mem_union_left _ h)
  have hfDisj2 : ∀ v, ¬ inCycle C2 (f v) := by
    intro v; cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; rw [hfx]; exact fun h => hx0 (Finset.mem_union_right _ h)
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; rw [hfy]; exact fun h => hy0 (Finset.mem_union_right _ h)
  have hnoMid1_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L1 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v}) :=
    fun v k' hk1 hk2 h => hB_noMid1 k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hnoMid2_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L2 →
      ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C2 z ∨ z = f v}) := by
    intro v k' hk1 hk2 h
    have hcopy : B.induce {z | inCycle C2 z ∨ z = f v} ⊑ B.induce {z | ¬ inCycle C1 z} :=
      induce_copy_of_subset fun z hz => by
        rcases hz with h2 | h2
        · exact fun h1 => hdisjC z ⟨h1, h2⟩
        · rw [h2]; exact hfDisj1 v
    exact hnoMid2 k' hk1 hk2 (h.trans hcopy)
  have heC1 : 2 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      4 * L1 + (m - 2 - d1) * L1 := by
    have h := cycle_internal_le (by omega) hd1_lo hCycB hB_bip C1
      (fun k hk1 hk2 hc => hB_noMid1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    simp only [show d1 ≤ m - 2 by omega, ↓reduceIte] at h; exact h
  have heC2 : 2 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.leftSet ∧ p.2 ∈ C2.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      if d2 ≤ m - 2 then 4 * L2 + (m - 2 - d2) * L2 else 4 * L2 := by
    apply cycle_internal_le (by omega) (by omega) hCycB hB_bip C2
    intro k hk1 hk2 hc
    have hcopy : B.induce {z | inCycle C2 z} ⊑ B.induce {z | ¬ inCycle C1 z} :=
      induce_copy_of_subset fun z hz h1 => hdisjC z ⟨h1, hz⟩
    exact hnoMid2 k hk1 hk2 (hc.trans hcopy)
  have he12 : (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2) :=
    two_cycles_cross_le (by omega) hd1_lo hd12 hCycB hB_bip C1 C2 hdisjL hdisjR
      (fun k hk1 hk2 hc => hB_noMid1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
  let w1_max := 2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))
  let w2_max := 2 * (L2 / (d2 + 3)) + min 2 (L2 % (d2 + 3))
  have hw1_le : ∀ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card ≤ w1_max :=
    fun v => cycle_attach_le (by omega) hd1_lo hCycB C1 (f v) (hfDisj1 v) (hnoMid1_v v)
  have hw2_le : ∀ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card ≤ w2_max :=
    fun v => cycle_attach_le (by omega) (by omega) hCycB C2 (f v) (hfDisj2 v) (hnoMid2_v v)
  have hcross1 : ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    have h1 := sum_attach_eq_cross C1 f (C1.leftSet ∪ C2.leftSet)ᶜ (C1.rightSet ∪ C2.rightSet)ᶜ
      (Finset.disjoint_of_subset_right Finset.subset_union_left disjoint_compl_left)
      (Finset.disjoint_of_subset_right Finset.subset_union_left disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; exact ⟨x0, hfx, Finset.mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; exact ⟨y0, hfy, Finset.mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfL_surj x0 (Finset.mem_compl.mp hx0))
      (fun y0 hy0 => hfR_surj y0 (Finset.mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [Finset.mem_compl]
  have hcross2 : ∑ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∧ p.2 ∈ C2.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    have h1 := sum_attach_eq_cross C2 f (C1.leftSet ∪ C2.leftSet)ᶜ (C1.rightSet ∪ C2.rightSet)ᶜ
      (Finset.disjoint_of_subset_right Finset.subset_union_right disjoint_compl_left)
      (Finset.disjoint_of_subset_right Finset.subset_union_right disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; exact ⟨x0, hfx, Finset.mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; exact ⟨y0, hfy, Finset.mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfL_surj x0 (Finset.mem_compl.mp hx0))
      (fun y0 hy0 => hfR_surj y0 (Finset.mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [Finset.mem_compl]
  have h2w1 : 2 * w1_max ≤ L1 + 4 := by
    dsimp only [w1_max]; have : 4 * (L1 / (d1 + 3)) ≤ (d1 + 3) * (L1 / (d1 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L1 (d1 + 3); omega
  -- Clean single split at `d2 > m / 5` (DIRECT) vs `d2 <= m / 5` (Jump 1 + 6 sequential rounds)!
  by_cases hd2_hi : m / 5 < d2
  · -- DIRECT pure quadratic contradiction (`w2_max <= 14`)!
    have hw2_14 : w2_max ≤ 14 := by
      dsimp only [w2_max, L2]
      have hdiv : (m + d2) / (d2 + 3) ≤ 6 := by
        have hlt : m + d2 < 7 * (d2 + 3) := by omega
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d2 + 3)).mpr hlt
        omega
      omega
    have hcr1_le : ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card ≤ (aR + bR) * w1_max := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w1_max := Finset.sum_le_sum fun v _ => hw1_le v
        _ = (aR + bR) * w1_max := by simp [Finset.sum_const]
    have hcr2_le : ∑ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card ≤ (aR + bR) * w2_max := by
      calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w2_max := Finset.sum_le_sum fun v _ => hw2_le v
        _ = (aR + bR) * w2_max := by simp [Finset.sum_const]
    have heR_J := hJVZ.1 m aR bR (by omega) R hR_bip hR_free
    have heR_eq : bipEdgesInLoc R Finset.univ =
        (Finset.univ.filter fun p : Fin aR × Fin bR => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
      unfold bipEdgesInLoc; congr 1; ext p; simp
    rw [← heR_eq] at heR_J
    have hmin_le : min aR bR ≤ 2 * m - 2 := by omega
    rw [he_decomp, ← hcross1, ← hcross2] at hB_edges
    set eC1_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
    set eC2_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.leftSet ∧ p.2 ∈ C2.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
    set e12_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
    set cr1_v := ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card
    set cr2_v := ∑ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card
    set eR_v := bipEdgesInLoc R Finset.univ
    change e12_v ≤ L2 * w1_max + 3 * (L1 + L2) at he12
    have hd2_5 : m < 5 * d2 + 5 := by omega
    by_cases hbR_le : bR ≤ m - 1
    · have hmin1 : min aR bR ≤ m - 1 := by omega
      simp only [hmin1, ↓reduceIte] at heR_J
      by_cases hd2m : d2 ≤ m - 2
      · simp only [hd2m, ↓reduceIte] at heC2
        exact r2_hi_arith_case1 m d1 d2 w1_max w2_max eC1_v eC2_v e12_v cr1_v cr2_v eR_v
          hm hd1_lo hd1_hi hbR_le hd2m hB_edges heC1 heC2 he12 hcr1_le hcr2_le heR_J h2w1 hw2_14
      · simp only [hd2m, ↓reduceIte] at heC2
        exact r2_hi_arith_case2 m d1 d2 w1_max w2_max eC1_v eC2_v e12_v cr1_v cr2_v eR_v
          hm hd1_lo hd1_hi hd2m (by omega) hB_edges heC1 heC2 he12 hcr1_le hcr2_le heR_J h2w1 hw2_14
    · have hmin1 : ¬ (min aR bR ≤ m - 1) := by omega
      simp only [hmin1, hmin_le, ↓reduceIte] at heR_J
      have hd2m : d2 ≤ m - 2 := by omega
      simp only [hd2m, ↓reduceIte] at heC2
      have hmax_eq : max aR bR = aR := by omega
      have hmin_eq : min aR bR = bR := by omega
      rw [hmax_eq, hmin_eq] at heR_J
      exact r2_hi_arith_case3 m d1 d2 w1_max w2_max eC1_v eC2_v e12_v cr1_v cr2_v eR_v
        hm hd1_lo hd1_hi hd2_5 hbR_le hB_edges heC1 heC2 he12 hcr1_le hcr2_le heR_J h2w1 hw2_14
  · -- `d2 <= m / 5`: Jump 1 pigeonhole (`<= 2` exceptions) + 6 sequential rounds + VZ!
    have hd2_le : d2 ≤ m / 5 := by omega
    have h2w2 : 2 * w2_max ≤ L2 + 4 := by
      dsimp only [w2_max]; have : 4 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L2 (d2 + 3); omega
    have hgap : 2 * (d1 + d2) + 5 < m := by omega
    have hexc2 := jump1_exc_le_two (by omega) hd1_lo (by omega) hgap hKneser hB_no2m C1 C2 hdisjC
      f hfSide hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v
    let w_cap := max (L1 / 3 + w2_max) (w1_max + L2 / 3)
    have hE_sub : (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attachSet C1 (f v)).card + (attachSet C2 (f v)).card) ⊆
        (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
          L1 < 3 * (attachSet C1 (f v)).card ∧ L2 < 3 * (attachSet C2 (f v)).card) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1 := hw1_le v; have h2 := hw2_le v
      dsimp only [w_cap] at hv
      have hm1 : L1 / 3 + w2_max ≤ max (L1 / 3 + w2_max) (w1_max + L2 / 3) := le_max_left _ _
      have hm2 : w1_max + L2 / 3 ≤ max (L1 / 3 + w2_max) (w1_max + L2 / 3) := le_max_right _ _
      omega
    have hN_exc : (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attachSet C1 (f v)).card + (attachSet C2 (f v)).card).card ≤ 2 :=
      le_trans (Finset.card_le_card hE_sub) hexc2
    -- Set `c0 := max (w_cap + m / 10) ((L1 + L2) / 3 + 2 * m / 7)` (check it satisfies `phi2_init_capped`!)
    let c0 := max (w_cap + m / 10) ((L1 + L2) / 3 + 2 * m / 7)
    have hphi_ineq : (aR + bR - 2) * c0 + 2 * w_cap + 2 * (w1_max + w2_max - w_cap) <
        bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR, ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card) := by
      rw [Finset.sum_add_distrib]
      have hd2m : d2 ≤ m - 2 := by omega
      simp only [hd2m, ↓reduceIte] at heC2
      rw [he_decomp, ← hcross1, ← hcross2] at hB_edges
      set eC1_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
      set eC2_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C2.leftSet ∧ p.2 ∈ C2.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
      set e12_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
      set cr1_v := ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card
      set cr2_v := ∑ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card
      set eR_v := bipEdgesInLoc R Finset.univ
      change e12_v ≤ L2 * w1_max + 3 * (L1 + L2) at he12
      have hwc_le : 6 * w_cap ≤ 5 * m + 3 * d1 + 2 * d2 + 12 := by
        dsimp only [w_cap]
        rcases max_choice (L1 / 3 + w2_max) (w1_max + L2 / 3) with h | h
        · rw [h]
          by_cases hd2_1 : d2 = 1
          · omega
          · have h5w2 : 5 * w2_max ≤ 2 * L2 + 10 := by
              dsimp only [w2_max]
              have : 5 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
              have := Nat.mul_div_le L2 (d2 + 3)
              have hmin : min 2 (L2 % (d2 + 3)) ≤ 2 := min_le_left _ _
              omega
            omega
        · rw [h]; omega
      have hc0_cases : 30 * c0 ≤ 28 * m + 15 * d1 + 10 * d2 + 60 ∨ 21 * c0 ≤ 20 * m + 7 * d1 + 7 * d2 := by
        dsimp only [c0]
        rcases max_choice (w_cap + m / 10) ((L1 + L2) / 3 + 2 * m / 7) with h | h
        · left; rw [h]; omega
        · right; rw [h]; omega
      exact r2_lo_phi_arith m d1 d2 w1_max w2_max w_cap c0 eC1_v eC2_v e12_v cr1_v cr2_v eR_v
        hm hd1_lo hd1_hi hd12 (by omega) hB_edges heC1 heC2 he12 h2w1 h2w2 hwc_le hc0_cases
    have hphi0 := phi2_init_capped (by omega) (by dsimp only [c0]; omega) R
      (fun v => (attachSet C1 (f v)).card + (attachSet C2 (f v)).card)
      (fun v => Nat.add_le_add (hw1_le v) (hw2_le v)) hN_exc hphi_ineq
    exact r2_six_rounds hm hd1_lo hd1_hi hd12 hd2_le hKneser hTop2 hBipGHLM hJVZ hB_bip hB_no2m
      C1 C2 f hR_bip hR_free hfSide (fun u v h => (hfAdj u v).mp h) hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v
      (by dsimp only [c0]; omega) (by dsimp only [c0]; omega) hphi0

/-- Pure-`ℕ` quadratic closures for `r = 3` (`3a`, `3b_d1`, `3b_d2`, `3c_46`, `3c_45`). -/
private lemma r3_3a_arith (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hsum_le : d1 + d2 + d3 ≤ m - 2) (hsum_3 : m < 3 * (d1 + d2 + d3) + 3)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR ≤ (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h2w2 : 2 * w2 ≤ m + d2 + 4) (hw3 : w3 ≤ 22) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 2 * e23 ≤ (m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w2
    have : 2 * ((m + d3) * w2) = (m + d3) * (2 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) = 2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum] at hcr1 hcr2 hcr3
  have hc1 : 2 * cr1 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d1 + 4) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h2w1
    have : 2 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w1) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * w1) := by ring
    omega
  have hc2 : 2 * cr2 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d2 + 4) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h2w2
    have : 2 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w2) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * w2) := by ring
    omega
  have hc3 : cr3 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * 22 := le_trans hcr3 (Nat.mul_le_mul_left _ hw3)
  have hs1 : 2 + d1 ≤ m := (by omega); have hs2 : 2 + d2 ≤ m := (by omega); have hs3 : 2 + d3 ≤ m := by omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := by omega
  have hz_m1 : 1 ≤ m := (by omega); have hz_m11 : d1 ≤ m - 1 := (by omega); have hz_m12 : d2 ≤ m - 1 - d1 := (by omega); have hz_m13 : d3 ≤ m - 1 - d1 - d2 := by omega
  have hz_m22 : d2 ≤ m - 2 - d1 := (by omega); have hz_m23 : d3 ≤ m - 2 - d1 - d2 := by omega
  have hz_2m3 : 3 ≤ 2 * m := (by omega); have hz_2m31 : 2 * d1 ≤ 2 * m - 3 := (by omega); have hz_2m32 : 2 * d2 ≤ 2 * m - 3 - 2 * d1 := (by omega); have hz_2m33 : 2 * d3 ≤ 2 * m - 3 - 2 * d1 - 2 * d2 := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_m1, hz_m11, hz_m12, hz_m13,
    hz_m22, hz_m23, hz_2m3, hz_2m31, hz_2m32, hz_2m33] at hB heC1 heC2 heC3 h12 h13 h23 hc1 hc2 hc3 heR hm hd1_lo hd1_hi hd12 hd23 hsum_le hsum_3
  have hpoly : 2 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      3 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
        ((m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3))) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d1 + 4) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d2 + 4) +
        44 * (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) +
        2 * ((m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))) := by
    linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hc1, hc2, hc3, heR]
  have huv1 : 0 ≤ (3 * ((d1 : ℤ) + d2 + d3) + 2 - m) * (m - 2 - d1 - d2 - d3) := mul_nonneg (by omega) (by omega)
  have huv2 : 0 ≤ ((d3 : ℤ) - d2) * (m - 2 - d1 - d2 - d3) := mul_nonneg (by omega) (by omega)
  have hv2 : 0 ≤ ((d3 : ℤ) - d2) * ((d3 : ℤ) - d2) := mul_self_nonneg _
  have hm_u : 0 ≤ (m : ℤ) * (3 * (d1 + d2 + d3) + 2 - m) := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ ((d1 : ℤ) - 7) * ((d1 : ℤ) - 7) := mul_self_nonneg _
  have hd1_m : 0 ≤ (7 - (d1 : ℤ)) * ((m : ℤ) - 555) := mul_nonneg (by omega) (by omega)
  have hd1_d2 : 0 ≤ (7 - (d1 : ℤ)) * d2 := mul_nonneg (by omega) (by omega)
  have hd1_d3 : 0 ≤ (7 - (d1 : ℤ)) * d3 := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_hi, hd12, hd23, hsum_le, hsum_3, huv1, huv2, hv2, hm_u, hd1_sq, hd1_m, hd1_d2, hd1_d3, hm_sq]

private lemma r3_3b_d1_arith (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 555 ≤ m) (hd1_4 : 4 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hsum_le3 : 3 * (d1 + d2 + d3) ≤ m)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR ≤ (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h7w1 : 7 * w1 ≤ 2 * (m + d1) + 14) (h7w2 : 7 * w2 ≤ 2 * (m + d2) + 14) (h7w3 : 7 * w3 ≤ 2 * (m + d3) + 14) : False := by
  have h12 : 7 * e12 ≤ (m + d2) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h7w1
    have : 7 * ((m + d2) * w1) = (m + d2) * (7 * w1) := by ring
    omega
  have h13 : 7 * e13 ≤ (m + d3) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h7w1
    have : 7 * ((m + d3) * w1) = (m + d3) * (7 * w1) := by ring
    omega
  have h23 : 7 * e23 ≤ (m + d3) * (2 * (m + d2) + 14) + 21 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h7w2
    have : 7 * ((m + d3) * w2) = (m + d3) * (7 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) = 2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum] at hcr1 hcr2 hcr3
  have hc1 : 7 * cr1 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d1) + 14) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h7w1
    have : 7 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w1) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (7 * w1) := by ring
    omega
  have hc2 : 7 * cr2 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d2) + 14) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h7w2
    have : 7 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w2) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (7 * w2) := by ring
    omega
  have hc3 : 7 * cr3 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d3) + 14) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h7w3
    have : 7 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w3) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (7 * w3) := by ring
    omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := by omega
  have hz_m1 : 1 ≤ m := (by omega); have hz_m11 : d1 ≤ m - 1 := (by omega); have hz_m12 : d2 ≤ m - 1 - d1 := (by omega); have hz_m13 : d3 ≤ m - 1 - d1 - d2 := by omega
  have hz_m22 : d2 ≤ m - 2 - d1 := (by omega); have hz_m23 : d3 ≤ m - 2 - d1 - d2 := by omega
  have hz_2m3 : 3 ≤ 2 * m := (by omega); have hz_2m31 : 2 * d1 ≤ 2 * m - 3 := (by omega); have hz_2m32 : 2 * d2 ≤ 2 * m - 3 - 2 * d1 := (by omega); have hz_2m33 : 2 * d3 ≤ 2 * m - 3 - 2 * d1 - 2 * d2 := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_m1, hz_m11, hz_m12, hz_m13,
    hz_m22, hz_m23, hz_2m3, hz_2m31, hz_2m32, hz_2m33] at hB heC1 heC2 heC3 h12 h13 h23 hc1 hc2 hc3 heR hm hd1_4 hd1_hi hd12 hd23 hsum_le3
  have hpoly : 14 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      21 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3))) +
      6 * (((m + d2) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d2))) +
        ((m + d3) * (2 * (m + d1) + 14) + 21 * (m + d1 + (m + d3))) +
        ((m + d3) * (2 * (m + d2) + 14) + 21 * (m + d2 + (m + d3))) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d1) + 14) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d2) + 14) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * (m + d3) + 14)) +
      42 * ((m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3)) := by
    linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hc1, hc2, hc3, heR]
  have hx1 : 0 ≤ (d2 : ℤ) * (m - d3) := mul_nonneg (by omega) (by omega)
  have hx2 : 0 ≤ (d1 : ℤ) * (m - d3) := mul_nonneg (by omega) (by omega)
  have hx3 : 0 ≤ (d1 : ℤ) * (m - d2) := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
  have hd3_sq : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
  have hm_d1 : 0 ≤ (m : ℤ) * d1 := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ (m : ℤ) * d2 := mul_nonneg (by omega) (by omega)
  have hm_d3 : 0 ≤ (m : ℤ) * d3 := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_4, hd1_hi, hd12, hd23, hsum_le3, hx1, hx2, hx3, hd1_sq, hd2_sq, hd3_sq, hm_d1, hm_d2, hm_d3, hm_sq]

private lemma r3_3b_d2_arith (m d1 d2 d3 w1 w2 w3 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd2_9 : 9 ≤ d2) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hsum_le3 : 3 * (d1 + d2 + d3) ≤ m)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (hcr1 : cr1 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w1)
    (hcr2 : cr2 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w2)
    (hcr3 : cr3 ≤ (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3)) * w3)
    (heR : eR ≤ (m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h6w2 : 6 * w2 ≤ m + d2 + 12) (h6w3 : 6 * w3 ≤ m + d3 + 12) : False := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 6 * e23 ≤ (m + d3) * (m + d2 + 12) + 18 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h6w2
    have : 6 * ((m + d3) * w2) = (m + d3) * (6 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) = 2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum] at hcr1 hcr2 hcr3
  have hc1 : 2 * cr1 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d1 + 4) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h2w1
    have : 2 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w1) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (2 * w1) := by ring
    omega
  have hc2 : 6 * cr2 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d2 + 12) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h6w2
    have : 6 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w2) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (6 * w2) := by ring
    omega
  have hc3 : 6 * cr3 ≤ (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d3 + 12) := by
    have := Nat.mul_le_mul_left (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) h6w3
    have : 6 * ((2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * w3) = (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (6 * w3) := by ring
    omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := by omega
  have hz_m1 : 1 ≤ m := (by omega); have hz_m11 : d1 ≤ m - 1 := (by omega); have hz_m12 : d2 ≤ m - 1 - d1 := (by omega); have hz_m13 : d3 ≤ m - 1 - d1 - d2 := by omega
  have hz_m22 : d2 ≤ m - 2 - d1 := (by omega); have hz_m23 : d3 ≤ m - 2 - d1 - d2 := by omega
  have hz_2m3 : 3 ≤ 2 * m := (by omega); have hz_2m31 : 2 * d1 ≤ 2 * m - 3 := (by omega); have hz_2m32 : 2 * d2 ≤ 2 * m - 3 - 2 * d1 := (by omega); have hz_2m33 : 2 * d3 ≤ 2 * m - 3 - 2 * d1 - 2 * d2 := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_m1, hz_m11, hz_m12, hz_m13,
    hz_m22, hz_m23, hz_2m3, hz_2m31, hz_2m32, hz_2m33] at hB heC1 heC2 heC3 h12 h13 h23 hc1 hc2 hc3 heR hm hd1_lo hd1_hi hd2_9 hd12 hd23 hsum_le3
  have hpoly : 12 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      18 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d1 + 4)) +
      6 * (((m + d3) * (m + d2 + 12) + 18 * (m + d2 + (m + d3))) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d2 + 12) +
        (2 * m - 3 - 2 * d1 - 2 * d2 - 2 * d3) * (m + d3 + 12)) +
      36 * ((m - 1 - d1 - d2 - d3) * (m - 2 - d1 - d2 - d3)) := by
    linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hc1, hc2, hc3, heR]
  have hx1 : 0 ≤ (d2 : ℤ) * (m - 3 * d2) := mul_nonneg (by omega) (by omega)
  have hy1 : 0 ≤ (d3 : ℤ) * (m - 3 * d3) := mul_nonneg (by omega) (by omega)
  have hxy : 0 ≤ (d2 : ℤ) * (m - 3 * d3) := mul_nonneg (by omega) (by omega)
  have h12' : 0 ≤ (d1 : ℤ) * (m - 3 * d2) := mul_nonneg (by omega) (by omega)
  have h13' : 0 ≤ (d1 : ℤ) * (m - 3 * d3) := mul_nonneg (by omega) (by omega)
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hd1_m1 : 0 ≤ ((d1 : ℤ) - 1) * m := mul_nonneg (by omega) (by omega)
  have hd2_m9 : 0 ≤ ((d2 : ℤ) - 9) * m := mul_nonneg (by omega) (by omega)
  have hd3_m9 : 0 ≤ ((d3 : ℤ) - 9) * m := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_hi, hd2_9, hd12, hd23, hsum_le3,
    hx1, hy1, hxy, h12', h13', hd1_sq, hd1_m1, hd2_m9, hd3_m9, hm_sq]

private lemma r3_3c_46_arith (m d1 d2 d3 w1 w2 w3 w_cap c0 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hd3_46 : 46 ≤ d3) (hsum_le3 : 3 * (d1 + d2 + d3) ≤ m)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h2w2 : 2 * w2 ≤ m + d2 + 4) (h49w3 : 49 * w3 ≤ 2 * (m + d3) + 98)
    (hwc_le : 294 * w_cap ≤ 257 * m + 12 * d3 + 2700) (hc0 : 294 * c0 ≤ 331 * m + 98 * d3 + 2700) :
    (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2) * c0 + 2 * w_cap + 2 * (w1 + w2 + w3 - w_cap) <
      eR + (cr1 + cr2 + cr3) := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 2 * e23 ≤ (m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w2
    have : 2 * ((m + d3) * w2) = (m + d3) * (2 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2 = 2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum]
  suffices h : (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0 + 2 * w_cap + 2 * (w1 + w2 + w3) < eR + (cr1 + cr2 + cr3) by omega
  have hmulc0 : 294 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
      (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (331 * m + 98 * d3 + 2700) := by
    have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hc0
    have : 294 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (294 * c0) := by ring
    omega
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := by omega
  have hz_2m5 : 5 ≤ 2 * m := (by omega); have hz_2m51 : 2 * d1 ≤ 2 * m - 5 := (by omega); have hz_2m52 : 2 * d2 ≤ 2 * m - 5 - 2 * d1 := (by omega); have hz_2m53 : 2 * d3 ≤ 2 * m - 5 - 2 * d1 - 2 * d2 := by omega
  zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 h12 h13 h23 h2w1 h2w2 h49w3 hwc_le hmulc0 hm hd1_lo hd1_3 hd2_8 hd12 hd23 hd3_46 hsum_le3 ⊢
  by_contra hge
  have hpoly : 196 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
      294 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
        (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
        ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
        ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
        ((m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)))) +
      2 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (331 * m + 98 * d3 + 2700) +
      4 * (257 * m + 12 * d3 + 2700) + 588 * (m + d1 + 4 + (m + d2 + 4)) + 24 * (2 * (m + d3) + 98) := by
    linarith only [hB, heC1, heC2, heC3, h12, h13, h23, h2w1, h2w2, h49w3, hwc_le, hmulc0, hge]
  have hd3_sq : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
  have hd2_sq : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
  have hd1_sq : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
  have hd23_p : 0 ≤ (d2 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
  have hd13_p : 0 ≤ (d1 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
  have hd12_m : 0 ≤ (d1 : ℤ) * (m - d2) := mul_nonneg (by omega) (by omega)
  have hm_d1 : 0 ≤ ((m : ℤ) - 555) * (d1 - 1) := mul_nonneg (by omega) (by omega)
  have hm_d2 : 0 ≤ ((m : ℤ) - 555) * (d2 - 1) := mul_nonneg (by omega) (by omega)
  have hm_d3 : 0 ≤ ((m : ℤ) - 555) * (d3 - 46) := mul_nonneg (by omega) (by omega)
  have hm_sq : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
  linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_8, hd12, hd23, hd3_46, hsum_le3,
    hd3_sq, hd2_sq, hd1_sq, hd23_p, hd13_p, hd12_m, hm_d1, hm_d2, hm_d3, hm_sq]

private lemma r3_3c_45_arith (m d1 d2 d3 w1 w2 w3 w_cap c0 eC1 eC2 eC3 e12 e13 e23 cr1 cr2 cr3 eR : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd3_45 : d3 ≤ 45)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hB : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC1 + eC2 + eC3 + e12 + e13 + e23 + cr1 + cr2 + cr3 + eR))
    (heC1 : 2 * eC1 ≤ 4 * (m + d1) + (m - 2 - d1) * (m + d1))
    (heC2 : 2 * eC2 ≤ 4 * (m + d2) + (m - 2 - d2) * (m + d2))
    (heC3 : 2 * eC3 ≤ 4 * (m + d3) + (m - 2 - d3) * (m + d3))
    (he12 : e12 ≤ (m + d2) * w1 + 3 * (m + d1 + (m + d2)))
    (he13 : e13 ≤ (m + d3) * w1 + 3 * (m + d1 + (m + d3)))
    (he23 : e23 ≤ (m + d3) * w2 + 3 * (m + d2 + (m + d3)))
    (h2w1 : 2 * w1 ≤ m + d1 + 4) (h2w2 : 2 * w2 ≤ m + d2 + 4)
    (hwc_ge : 30 * (w1 + w2 + w3 - w_cap) ≤ 15 * m + 15 * (d1 + d2 + d3) + 300)
    (hwc_le : 15 * w_cap ≤ 16 * m + 15 * (d1 + d2 + d3) + 90)
    (hc0_tight : 255 * c0 ≤ 287 * m + 102 * d3 + 85 * (d1 + d2) + 510 ∨
      17 * c0 ≤ 18 * m + 17 * (d1 + d2 + d3) + 102 ∨
      24 * c0 ≤ 27 * m + 8 * (d1 + d2 + d3)) :
    (m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2) * c0 + 2 * w_cap + 30 * (w1 + w2 + w3 - w_cap) <
      eR + (cr1 + cr2 + cr3) := by
  have h12 : 2 * e12 ≤ (m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2)) := by
    have := Nat.mul_le_mul_left (m + d2) h2w1
    have : 2 * ((m + d2) * w1) = (m + d2) * (2 * w1) := by ring
    omega
  have h13 : 2 * e13 ≤ (m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w1
    have : 2 * ((m + d3) * w1) = (m + d3) * (2 * w1) := by ring
    omega
  have h23 : 2 * e23 ≤ (m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)) := by
    have := Nat.mul_le_mul_left (m + d3) h2w2
    have : 2 * ((m + d3) * w2) = (m + d3) * (2 * w2) := by ring
    omega
  have hsum : m - 1 - d1 - d2 - d3 + (m - 2 - d1 - d2 - d3) - 2 = 2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3 := by omega
  rw [hsum]
  have hz_2m : 2 ≤ m := (by omega); have hz_d1 : d1 ≤ m - 2 := (by omega); have hz_d2 : d2 ≤ m - 2 := (by omega); have hz_d3 : d3 ≤ m - 2 := by omega
  have hz_4m1 : 1 ≤ 4 * m := (by omega); have hz_4m2 : 2 ≤ 4 * m := by omega
  have hz_2m5 : 5 ≤ 2 * m := (by omega); have hz_2m51 : 2 * d1 ≤ 2 * m - 5 := (by omega); have hz_2m52 : 2 * d2 ≤ 2 * m - 5 - 2 * d1 := (by omega); have hz_2m53 : 2 * d3 ≤ 2 * m - 5 - 2 * d1 - 2 * d2 := by omega
  rcases hc0_tight with hcA | hcB | hcC
  · have hmul : 255 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (287 * m + 102 * d3 + 85 * (d1 + d2) + 510) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcA
      have : 255 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (255 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 h12 h13 h23 hwc_ge hwc_le hmul hm hd1_lo hd1_3 hd2_8 hd3_45 hd12 hd23 ⊢
    by_contra hge
    have hpoly : 170 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        255 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
          ((m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)))) +
        2 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (287 * m + 102 * d3 + 85 * (d1 + d2) + 510) +
        68 * (16 * m + 15 * (d1 + d2 + d3) + 90) + 510 * (15 * m + 15 * (d1 + d2 + d3) + 300) := by
      linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hwc_ge, hwc_le, hmul, hge]
    have hq1 : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
    have hq2 : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
    have hq3 : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
    have hq12 : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
    have hq13 : 0 ≤ (d1 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hq23 : 0 ≤ (d2 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ ((d1 : ℤ) - 1) * ((m : ℤ) - 555) := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ ((d2 : ℤ) - 1) * ((m : ℤ) - 555) := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ ((d3 : ℤ) - 1) * ((m : ℤ) - 555) := mul_nonneg (by omega) (by omega)
    have hms : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_8, hd3_45, hd12, hd23, hq1, hq2, hq3, hq12, hq13, hq23, hm1, hm2, hm3, hms]
  · have hmul : 17 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (18 * m + 17 * (d1 + d2 + d3) + 102) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcB
      have : 17 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (17 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 h12 h13 h23 hwc_ge hwc_le hmul hm hd1_lo hd1_3 hd2_8 hd3_45 hd12 hd23 ⊢
    by_contra hge
    have hpoly : 340 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        510 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
          ((m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)))) +
        60 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (18 * m + 17 * (d1 + d2 + d3) + 102) +
        136 * (16 * m + 15 * (d1 + d2 + d3) + 90) + 1020 * (15 * m + 15 * (d1 + d2 + d3) + 300) := by
      linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hwc_ge, hwc_le, hmul, hge]
    have hq1 : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
    have hq2 : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
    have hq3 : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
    have hq12 : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
    have hq13 : 0 ≤ (d1 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hq23 : 0 ≤ (d2 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ (3 - (d1 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ (8 - (d2 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ (45 - (d3 : ℤ)) * m := mul_nonneg (by omega) (by omega)
    have hms : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_8, hd3_45, hd12, hd23, hq1, hq2, hq3, hq12, hq13, hq23, hm1, hm2, hm3, hms]
  · have hmul : 24 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) ≤
        (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (27 * m + 8 * (d1 + d2 + d3)) := by
      have := Nat.mul_le_mul_left (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) hcC
      have : 24 * ((2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * c0) = (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (24 * c0) := by ring
      omega
    zify [hz_2m, hz_d1, hz_d2, hz_d3, hz_4m1, hz_4m2, hz_2m5, hz_2m51, hz_2m52, hz_2m53] at hB heC1 heC2 heC3 h12 h13 h23 hwc_ge hwc_le hmul hm hd1_lo hd1_3 hd2_8 hd3_45 hd12 hd23 ⊢
    by_contra hge
    have hpoly : 480 * (4 * (m : ℤ) - 1) * (4 * m - 2) ≤
        720 * (4 * (m + d1) + (m - 2 - d1) * (m + d1) + (4 * (m + d2) + (m - 2 - d2) * (m + d2)) +
          (4 * (m + d3) + (m - 2 - d3) * (m + d3)) +
          ((m + d2) * (m + d1 + 4) + 6 * (m + d1 + (m + d2))) +
          ((m + d3) * (m + d1 + 4) + 6 * (m + d1 + (m + d3))) +
          ((m + d3) * (m + d2 + 4) + 6 * (m + d2 + (m + d3)))) +
        60 * (2 * m - 5 - 2 * d1 - 2 * d2 - 2 * d3) * (27 * m + 8 * (d1 + d2 + d3)) +
        192 * (16 * m + 15 * (d1 + d2 + d3) + 90) + 1440 * (15 * m + 15 * (d1 + d2 + d3) + 300) := by
      linarith only [hB, heC1, heC2, heC3, h12, h13, h23, hwc_ge, hwc_le, hmul, hge]
    have hq1 : 0 ≤ (d1 : ℤ) * d1 := mul_self_nonneg _
    have hq2 : 0 ≤ (d2 : ℤ) * d2 := mul_self_nonneg _
    have hq3 : 0 ≤ (d3 : ℤ) * d3 := mul_self_nonneg _
    have hq12 : 0 ≤ (d1 : ℤ) * d2 := mul_nonneg (by omega) (by omega)
    have hq13 : 0 ≤ (d1 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hq23 : 0 ≤ (d2 : ℤ) * d3 := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ ((d1 : ℤ) - 1) * ((m : ℤ) - 555) := mul_nonneg (by omega) (by omega)
    have hm2 : 0 ≤ ((d2 : ℤ) - 1) * ((m : ℤ) - 555) := mul_nonneg (by omega) (by omega)
    have hm3 : 0 ≤ ((d3 : ℤ) - 1) * ((m : ℤ) - 555) := mul_nonneg (by omega) (by omega)
    have hms : 0 ≤ ((m : ℤ) - 555) * ((m : ℤ) - 555) := mul_self_nonneg _
    linarith only [hpoly, hm, hd1_lo, hd1_3, hd2_8, hd3_45, hd12, hd23, hq1, hq2, hq3, hq12, hq13, hq23, hm1, hm2, hm3, hms]

/-- Helper for 6 sequential rounds of `r3_one_round` + VZ closure (`d_1 <= 3, d_2 <= 8, sum <= m / 3`). -/
private lemma r3_six_rounds {m d1 d2 d3 w_cap c0 : ℕ} (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3)
    (hd2_8 : d2 ≤ 8) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hsum_le : d1 + d2 + d3 ≤ m / 3)
    (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T) (hBipGHLM : BipGHLM_T) (hJVZ : JacksonVZ_T)
    {B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2) (C3 : CycleObj B m d3)
    {R : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hR_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfDisj1 : ∀ v, ¬ inCycle C1 (f v)) (hfDisj2 : ∀ v, ¬ inCycle C2 (f v)) (hfDisj3 : ∀ v, ¬ inCycle C3 (f v))
    (hnoMid1_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v}))
    (hnoMid2_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C2 z ∨ z = f v}))
    (hnoMid3_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d3 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C3 z ∨ z = f v}))
    (hu0_ge : m / 17 ≤ c0 - w_cap) (hA0_ge : m / 8 ≤ c0 - ((m + d1) + (m + d2) + (m + d3)) / 3)
    (hphi0 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
      phi2Loc (Finset.univ : Finset (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)))
        (fun v => c0 - min ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) w_cap) <
        1 * bipEdgesInLoc R Finset.univ) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
  let aR := m - 1 - d1 - d2 - d3; let bR := m - 2 - d1 - d2 - d3
  obtain ⟨K0, _, hK0_4, hK0_c, hK0_2c, hK0_3c, hK0_phi, hK0_deg⟩ :=
    reextract_core (le_refl 1) (by omega : 2 * 1 ≤ m / 17) hTop2 hR_bip Finset.univ
      (fun v => c0 - min ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) w_cap)
      (by simp; omega)
      (fun v _ => by have := min_le_right ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) w_cap; omega) hphi0
  have hr3_step_help : ∀ (off u_cur u_next q1 q2 q3 : ℕ),
      10 ≤ u_cur → u_cur ≤ m →
      L1 < (q1 + 1) * (u_cur - 2) → L2 < (q2 + 1) * (u_cur - 3) → L3 < (q3 + 1) * (u_cur - 4) →
      3 * u_next + 3 * (off + 3) + 12 + q1 + q2 + q3 ≤ 3 * (c0 - (L1 + L2 + L3) / 3) + 3 * u_cur →
      u_next ≤ c0 - (((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3 +
        ((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3 +
        ((m + d3) - (u_cur - 3) + 2 + (m + d3) / (u_cur - 4)) / 3) - (off + 3) := by
    intro off u_cur u_next q1 q2 q3 hu10 hum hq1 hq2 hq3 harith
    have hd1_q : L1 / (u_cur - 2) ≤ q1 := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < u_cur - 2)).mpr hq1; omega
    have hd2_q : L2 / (u_cur - 3) ≤ q2 := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < u_cur - 3)).mpr hq2; omega
    have hd3_q : L3 / (u_cur - 4) ≤ q3 := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < u_cur - 4)).mpr hq3; omega
    have h31 : 3 * (((m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2)) / 3) ≤
        (m + d1) - (u_cur - 1) + 2 + (m + d1) / (u_cur - 2) := Nat.mul_div_le _ 3
    have h32 : 3 * (((m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3)) / 3) ≤
        (m + d2) - (u_cur - 2) + 2 + (m + d2) / (u_cur - 3) := Nat.mul_div_le _ 3
    have h33 : 3 * (((m + d3) - (u_cur - 3) + 2 + (m + d3) / (u_cur - 4)) / 3) ≤
        (m + d3) - (u_cur - 3) + 2 + (m + d3) / (u_cur - 4) := Nat.mul_div_le _ 3
    dsimp only [L1, L2, L3] at hd1_q hd2_q hd3_q harith; omega
  have hK0_um : ∀ v ∈ K0, m / 17 ≤ c0 - min ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) w_cap - 0 :=
    fun v _ => by have := min_le_right ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) w_cap; omega
  obtain ⟨K1, hK1_4, hK1_c, hK1_2c, hK1_3c, hK1_um, hK1_phi, hK1_deg⟩ :=
    r3_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 C3 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v K0 hK0_4 hK0_c hK0_2c hK0_3c hK0_um
      (by simpa using hK0_phi) hK0_deg
      (hr3_step_help 0 (m / 17) (18 * m / 100 - 28) 19 20 27 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L3]; omega) (by dsimp only [L1, L2, L3]; omega))
  obtain ⟨K2, hK2_4, hK2_c, hK2_2c, hK2_3c, hK2_um, hK2_phi, hK2_deg⟩ :=
    r3_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 C3 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v K1 hK1_4 hK1_c hK1_2c hK1_3c hK1_um hK1_phi hK1_deg
      (hr3_step_help 3 (18 * m / 100 - 28) (30 * m / 100 - 50) 9 9 12 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L3]; omega) (by dsimp only [L1, L2, L3]; omega))
  obtain ⟨K3, hK3_4, hK3_c, hK3_2c, hK3_3c, hK3_um, hK3_phi, hK3_deg⟩ :=
    r3_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 C3 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v K2 hK2_4 hK2_c hK2_2c hK2_3c hK2_um hK2_phi hK2_deg
      (hr3_step_help 6 (30 * m / 100 - 50) (42 * m / 100 - 72) 5 6 7 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L3]; omega) (by dsimp only [L1, L2, L3]; omega))
  obtain ⟨K4, hK4_4, hK4_c, hK4_2c, hK4_3c, hK4_um, hK4_phi, hK4_deg⟩ :=
    r3_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 C3 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v K3 hK3_4 hK3_c hK3_2c hK3_3c hK3_um hK3_phi hK3_deg
      (hr3_step_help 9 (42 * m / 100 - 72) (54 * m / 100 - 95) 4 4 5 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L3]; omega) (by dsimp only [L1, L2, L3]; omega))
  obtain ⟨K5, hK5_4, hK5_c, hK5_2c, hK5_3c, hK5_um, hK5_phi, hK5_deg⟩ :=
    r3_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 C3 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v K4 hK4_4 hK4_c hK4_2c hK4_3c hK4_um hK4_phi hK4_deg
      (hr3_step_help 12 (54 * m / 100 - 95) (66 * m / 100 - 120) 3 3 4 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L3]; omega) (by dsimp only [L1, L2, L3]; omega))
  obtain ⟨K6, hK6_4, hK6_c, hK6_2c, _, hK6_um, hK6_phi, hK6_deg⟩ :=
    r3_one_round (by omega) hd1_lo (by omega) (by omega) (by omega) (by omega) hBipGHLM hKneser hTop2
      hB_bip hB_no2m C1 C2 C3 hR_bip hR_free f hfSide hfAdj
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v K5 hK5_4 hK5_c hK5_2c hK5_3c hK5_um hK5_phi hK5_deg
      (hr3_step_help 15 (66 * m / 100 - 120) (78 * m / 100 - 148) 3 3 4 (by omega) (by omega) (by dsimp only [L1]; omega) (by dsimp only [L2]; omega) (by dsimp only [L3]; omega) (by dsimp only [L1, L2, L3]; omega))
  have hmin_eq : min (m - 1) (max aR bR) = aR := by dsimp only [aR, bR]; omega
  have hmax_eq : max aR bR = aR := by dsimp only [aR, bR]; omega
  exact core_close_by_vz (by omega) (le_refl 1) hJVZ hR_bip hR_free K6 _ hK6_4 hK6_c hK6_2c
    hK6_um hK6_phi hK6_deg (by omega) (by
      rw [hmin_eq, hmax_eq, one_mul]
      set u6 := 78 * m / 100 - 148
      have hu6 : 78 * m ≤ 100 * u6 + 14900 := by omega
      have haR_le : aR ≤ m - 4 := by dsimp only [aR]; omega
      have haR_ge : 200 ≤ aR := by dsimp only [aR]; omega
      have h2a : 2 ≤ aR + aR := by dsimp only [aR]; omega
      have h4m : 4 ≤ m := by omega
      zify [h2a, h4m] at haR_le haR_ge hm hu6 ⊢
      have hsq : 0 ≤ ((aR : ℤ) - 200) * (2 * u6 - aR) := mul_nonneg (by omega) (by omega)
      linarith only [haR_le, haR_ge, hm, hu6, hsq])

private lemma r3_4band_cap (m d1 d2 d3 a1 a2 a3 w1_max w2_max w3_max w_cap : ℕ)
    (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_3 : d1 ≤ 3) (hd2_8 : d2 ≤ 8) (hd3_45 : d3 ≤ 45)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (h1 : a1 ≤ w1_max) (h2 : a2 ≤ w2_max) (h3 : a3 ≤ w3_max)
    (h2w1 : 2 * w1_max ≤ m + d1 + 4) (h2w2 : 2 * w2_max ≤ m + d2 + 4) (h2w3 : 2 * w3_max ≤ m + d3 + 4)
    (hm1 : (16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2 ≤ w_cap)
    (hm2 : m + d1 + d2 + d3 + 6 ≤ w_cap)
    (hgt : w_cap < a1 + a2 + a3)
    (nD12 : ¬ (m + d1 < 3 * a1 ∧ m + d2 < 3 * a2))
    (nD13 : ¬ (m + d1 < 3 * a1 ∧ m + d3 < 3 * a3))
    (nD23 : ¬ (m + d2 < 3 * a2 ∧ m + d3 < 3 * a3))
    (nB12 : ¬ (2 * (m + d1) < 5 * a1 ∧ 7 * (m + d1 + d2 + 2) ≤ 5 * (m + d1) + 7 * a2))
    (nB13 : ¬ (2 * (m + d1) < 5 * a1 ∧ 7 * (m + d1 + d3 + 2) ≤ 5 * (m + d1) + 7 * a3))
    (nB21 : ¬ (2 * (m + d2) < 5 * a2 ∧ 7 * (m + d2 + d1 + 2) ≤ 5 * (m + d2) + 7 * a1))
    (nB23 : ¬ (2 * (m + d2) < 5 * a2 ∧ 7 * (m + d2 + d3 + 2) ≤ 5 * (m + d2) + 7 * a3))
    (nB31 : ¬ (2 * (m + d3) < 5 * a3 ∧ 7 * (m + d3 + d1 + 2) ≤ 5 * (m + d3) + 7 * a1))
    (nB32 : ¬ (2 * (m + d3) < 5 * a3 ∧ 7 * (m + d3 + d2 + 2) ≤ 5 * (m + d3) + 7 * a2))
    (nA12 : ¬ (3 * (m + d1) < 7 * a1 ∧ 4 * (m + d1 + d2 + 2) ≤ 3 * (m + d1) + 4 * a2))
    (nA13 : ¬ (3 * (m + d1) < 7 * a1 ∧ 4 * (m + d1 + d3 + 2) ≤ 3 * (m + d1) + 4 * a3))
    (nA21 : ¬ (3 * (m + d2) < 7 * a2 ∧ 4 * (m + d2 + d1 + 2) ≤ 3 * (m + d2) + 4 * a1))
    (nA23 : ¬ (3 * (m + d2) < 7 * a2 ∧ 4 * (m + d2 + d3 + 2) ≤ 3 * (m + d2) + 4 * a3))
    (nA31 : ¬ (3 * (m + d3) < 7 * a3 ∧ 4 * (m + d3 + d1 + 2) ≤ 3 * (m + d3) + 4 * a1))
    (nA32 : ¬ (3 * (m + d3) < 7 * a3 ∧ 4 * (m + d3 + d2 + 2) ≤ 3 * (m + d3) + 4 * a2)) : False := by
  by_cases hA1 : 3 * (m + d1) < 7 * a1
  · have hq2 : 4 * (m + d1 + d2 + 2) > 3 * (m + d1) + 4 * a2 := Nat.lt_of_not_ge fun h => nA12 ⟨hA1, h⟩
    have hq3 : 4 * (m + d1 + d3 + 2) > 3 * (m + d1) + 4 * a3 := Nat.lt_of_not_ge fun h => nA13 ⟨hA1, h⟩
    clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
    omega
  · by_cases hA2 : 3 * (m + d2) < 7 * a2
    · have hq1 : 4 * (m + d2 + d1 + 2) > 3 * (m + d2) + 4 * a1 := Nat.lt_of_not_ge fun h => nA21 ⟨hA2, h⟩
      have hq3 : 4 * (m + d2 + d3 + 2) > 3 * (m + d2) + 4 * a3 := Nat.lt_of_not_ge fun h => nA23 ⟨hA2, h⟩
      clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
      omega
    · by_cases hA3 : 3 * (m + d3) < 7 * a3
      · have hq1 : 4 * (m + d3 + d1 + 2) > 3 * (m + d3) + 4 * a1 := Nat.lt_of_not_ge fun h => nA31 ⟨hA3, h⟩
        have hq2 : 4 * (m + d3 + d2 + 2) > 3 * (m + d3) + 4 * a2 := Nat.lt_of_not_ge fun h => nA32 ⟨hA3, h⟩
        clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
        omega
      · by_cases hB1 : 2 * (m + d1) < 5 * a1
        · have hq2 : 7 * (m + d1 + d2 + 2) > 5 * (m + d1) + 7 * a2 := Nat.lt_of_not_ge fun h => nB12 ⟨hB1, h⟩
          have hq3 : 7 * (m + d1 + d3 + 2) > 5 * (m + d1) + 7 * a3 := Nat.lt_of_not_ge fun h => nB13 ⟨hB1, h⟩
          clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
          omega
        · by_cases hB2 : 2 * (m + d2) < 5 * a2
          · have hq1 : 7 * (m + d2 + d1 + 2) > 5 * (m + d2) + 7 * a1 := Nat.lt_of_not_ge fun h => nB21 ⟨hB2, h⟩
            have hq3 : 7 * (m + d2 + d3 + 2) > 5 * (m + d2) + 7 * a3 := Nat.lt_of_not_ge fun h => nB23 ⟨hB2, h⟩
            clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
            omega
          · by_cases hB3 : 2 * (m + d3) < 5 * a3
            · have hq1 : 7 * (m + d3 + d1 + 2) > 5 * (m + d3) + 7 * a1 := Nat.lt_of_not_ge fun h => nB31 ⟨hB3, h⟩
              have hq2 : 7 * (m + d3 + d2 + 2) > 5 * (m + d3) + 7 * a2 := Nat.lt_of_not_ge fun h => nB32 ⟨hB3, h⟩
              clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
              omega
            · by_cases hD1 : m + d1 < 3 * a1
              · have hq2 : 3 * a2 ≤ m + d2 := Nat.le_of_not_lt fun h => nD12 ⟨hD1, h⟩
                have hq3 : 3 * a3 ≤ m + d3 := Nat.le_of_not_lt fun h => nD13 ⟨hD1, h⟩
                clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
                omega
              · by_cases hD2 : m + d2 < 3 * a2
                · have hq3 : 3 * a3 ≤ m + d3 := Nat.le_of_not_lt fun h => nD23 ⟨hD2, h⟩
                  clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
                  omega
                · clear nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
                  omega

/-- Complete closure of `r = 3` (`1 <= d1 <= 7`, `d1 <= d2 <= d3`) for ALL `m >= 555` to infinity! -/
private lemma close_r3 {m d1 d2 d3 : ℕ} (hm : 555 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hle3 : (m + d1) + (m + d2) + (m + d3) ≤ 4 * m - 2)
    (hCycB : CycleBounds_T) (hKneser : KneserBounds_T) (hTop2 : Top2CoreEngine_T)
    (hBipGHLM : BipGHLM_T) (hJVZ : JacksonVZ_T)
    {B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hB_bip : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hB_no2m : ¬ (cycleGraph (2 * m) ⊑ B))
    (hB_noMid1 : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ B))
    (hB_edges : (4 * m - 1) * (4 * m - 2) ≤
      3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card)
    (C1 : CycleObj B m d1) (C2 : CycleObj B m d2) (C3 : CycleObj B m d3)
    (hdisj12L : Disjoint C1.leftSet C2.leftSet) (hdisj12R : Disjoint C1.rightSet C2.rightSet)
    (hdisj13L : Disjoint C1.leftSet C3.leftSet) (hdisj13R : Disjoint C1.rightSet C3.rightSet)
    (hdisj23L : Disjoint C2.leftSet C3.leftSet) (hdisj23R : Disjoint C2.rightSet C3.rightSet)
    (hnoMid2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inCycle C1 z}))
    (hnoMid3 : ∀ k : ℕ, m ≤ k → k < m + d3 →
      ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inCycle C1 z ∧ ¬ inCycle C2 z}))
    {R : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hR_bip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hfSide : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfL_sub : ∀ x, ∃ x0 : Fin (4 * m - 1), f (Sum.inl x) = Sum.inl x0 ∧ x0 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet)
    (hfR_sub : ∀ y, ∃ y0 : Fin (4 * m - 2), f (Sum.inr y) = Sum.inr y0 ∧ y0 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet)
    (hfL_surj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet → ∃ x, f (Sum.inl x) = Sum.inl x0)
    (hfR_surj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet → ∃ y, f (Sum.inr y) = Sum.inr y0)
    (he_decomp : (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C2.leftSet ∧ p.2 ∈ C2.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C3.leftSet ∧ p.2 ∈ C3.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C3.rightSet) ∨ (p.1 ∈ C3.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.leftSet ∧ p.2 ∈ C3.rightSet) ∨ (p.1 ∈ C3.leftSet ∧ p.2 ∈ C2.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet ∧ p.2 ∈ C2.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C3.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet ∧ p.2 ∈ C3.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      bipEdgesInLoc R Finset.univ) :
    False := by
  letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩
  letI : NeZero (m + d3) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2; let L3 := m + d3
  let aR := m - 1 - d1 - d2 - d3; let bR := m - 2 - d1 - d2 - d3
  have hR_free : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R) := by
    intro k hkm hcyc
    obtain ⟨emb⟩ := hcyc
    have hcard := Fintype.card_le_of_injective emb emb.injective
    simp [Fintype.card_sum] at hcard; omega
  have hdisj12 : ∀ z, ¬ (inCycle C1 z ∧ inCycle C2 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hdisj12L h1 h2 | inr w => exact Finset.disjoint_left.mp hdisj12R h1 h2
  have hdisj13 : ∀ z, ¬ (inCycle C1 z ∧ inCycle C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hdisj13L h1 h2 | inr w => exact Finset.disjoint_left.mp hdisj13R h1 h2
  have hdisj23 : ∀ z, ¬ (inCycle C2 z ∧ inCycle C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hdisj23L h1 h2 | inr w => exact Finset.disjoint_left.mp hdisj23R h1 h2
  have hfDisj1 : ∀ v, ¬ inCycle C1 (f v) := fun v => by
    cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; rw [hfx]; exact fun h => hx0 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; rw [hfy]; exact fun h => hy0 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hfDisj2 : ∀ v, ¬ inCycle C2 (f v) := fun v => by
    cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; rw [hfx]; exact fun h => hx0 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; rw [hfy]; exact fun h => hy0 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hfDisj3 : ∀ v, ¬ inCycle C3 (f v) := fun v => by
    cases v with
    | inl x => obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; rw [hfx]; exact fun h => hx0 (Finset.mem_union_right _ h)
    | inr y => obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; rw [hfy]; exact fun h => hy0 (Finset.mem_union_right _ h)
  have hnoMid1_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L1 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C1 z ∨ z = f v}) :=
    fun v k' hk1 hk2 h => hB_noMid1 k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hnoMid2_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L2 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C2 z ∨ z = f v}) := by
    intro v k' hk1 hk2 h
    have hcopy : B.induce {z | inCycle C2 z ∨ z = f v} ⊑ B.induce {z | ¬ inCycle C1 z} :=
      induce_copy_of_subset fun z hz => by
        rcases hz with h2 | h2
        · exact fun h1 => hdisj12 z ⟨h1, h2⟩
        · rw [h2]; exact hfDisj1 v
    exact hnoMid2 k' hk1 hk2 (h.trans hcopy)
  have hnoMid3_v : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L3 → ¬ (cycleGraph (2 * k') ⊑ B.induce {z | inCycle C3 z ∨ z = f v}) := by
    intro v k' hk1 hk2 h
    have hcopy : B.induce {z | inCycle C3 z ∨ z = f v} ⊑ B.induce {z | ¬ inCycle C1 z ∧ ¬ inCycle C2 z} :=
      induce_copy_of_subset fun z hz => by
        rcases hz with h3 | h3
        · exact ⟨fun h1 => hdisj13 z ⟨h1, h3⟩, fun h2 => hdisj23 z ⟨h2, h3⟩⟩
        · rw [h3]; exact ⟨hfDisj1 v, hfDisj2 v⟩
    exact hnoMid3 k' hk1 hk2 (h.trans hcopy)
  -- Internal, cross-cycle, and attachment degree bounds!
  have hd1m : d1 ≤ m - 2 := by omega
  have hd2m : d2 ≤ m - 2 := by omega
  have hd3m : d3 ≤ m - 2 := by omega
  have heC1 : 2 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      4 * L1 + (m - 2 - d1) * L1 := by
    have h := cycle_internal_le (by omega) hd1_lo hCycB hB_bip C1
      (fun k hk1 hk2 hc => hB_noMid1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
    simp only [hd1m, ↓reduceIte] at h; exact h
  have heC2 : 2 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.leftSet ∧ p.2 ∈ C2.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      4 * L2 + (m - 2 - d2) * L2 := by
    have h := cycle_internal_le (by omega) (by omega) hCycB hB_bip C2 (fun k hk1 hk2 hc =>
      hnoMid2 k hk1 hk2 (hc.trans (induce_copy_of_subset fun z hz h1 => hdisj12 z ⟨h1, hz⟩)))
    simp only [hd2m, ↓reduceIte] at h; exact h
  have heC3 : 2 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C3.leftSet ∧ p.2 ∈ C3.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
      4 * L3 + (m - 2 - d3) * L3 := by
    have h := cycle_internal_le (by omega) (by omega) hCycB hB_bip C3 (fun k hk1 hk2 hc =>
      hnoMid3 k hk1 hk2 (hc.trans (induce_copy_of_subset fun z hz => ⟨fun h1 => hdisj13 z ⟨h1, hz⟩, fun h2 => hdisj23 z ⟨h2, hz⟩⟩)))
    simp only [hd3m, ↓reduceIte] at h; exact h
  let w1_max := 2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))
  let w2_max := 2 * (L2 / (d2 + 3)) + min 2 (L2 % (d2 + 3))
  let w3_max := 2 * (L3 / (d3 + 3)) + min 2 (L3 % (d3 + 3))
  have he12 : (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ L2 * w1_max + 3 * (L1 + L2) :=
    two_cycles_cross_le (by omega) hd1_lo hd12 hCycB hB_bip C1 C2 hdisj12L hdisj12R
      (fun k hk1 hk2 hc => hB_noMid1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
  have he13 : (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C3.rightSet) ∨ (p.1 ∈ C3.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ L3 * w1_max + 3 * (L1 + L3) :=
    two_cycles_cross_le (by omega) hd1_lo (le_trans hd12 hd23) hCycB hB_bip C1 C3 hdisj13L hdisj13R
      (fun k hk1 hk2 hc => hB_noMid1 k hk1 hk2 (hc.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
  have he23 : (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C2.leftSet ∧ p.2 ∈ C3.rightSet) ∨ (p.1 ∈ C3.leftSet ∧ p.2 ∈ C2.rightSet)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ L3 * w2_max + 3 * (L2 + L3) :=
    two_cycles_cross_le (by omega) (by omega) hd23 hCycB hB_bip C2 C3 hdisj23L hdisj23R
      (fun k hk1 hk2 hc => hnoMid2 k hk1 hk2 (hc.trans (induce_copy_of_subset fun z hz => by
        rcases hz with h2 | h3
        · exact fun h1 => hdisj12 z ⟨h1, h2⟩
        · exact fun h1 => hdisj13 z ⟨h1, h3⟩)))
  have hw1_le : ∀ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card ≤ w1_max :=
    fun v => cycle_attach_le (by omega) hd1_lo hCycB C1 (f v) (hfDisj1 v) (hnoMid1_v v)
  have hw2_le : ∀ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card ≤ w2_max :=
    fun v => cycle_attach_le (by omega) (by omega) hCycB C2 (f v) (hfDisj2 v) (hnoMid2_v v)
  have hw3_le : ∀ v : Fin aR ⊕ Fin bR, (attachSet C3 (f v)).card ≤ w3_max :=
    fun v => cycle_attach_le (by omega) (by omega) hCycB C3 (f v) (hfDisj3 v) (hnoMid3_v v)
  have hcross1 : ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    have h1 := sum_attach_eq_cross C1 f (C1.leftSet ∪ C2.leftSet ∪ C3.leftSet)ᶜ (C1.rightSet ∪ C2.rightSet ∪ C3.rightSet)ᶜ
      (Finset.disjoint_of_subset_right (Finset.subset_union_left.trans Finset.subset_union_left) disjoint_compl_left)
      (Finset.disjoint_of_subset_right (Finset.subset_union_left.trans Finset.subset_union_left) disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; exact ⟨x0, hfx, Finset.mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; exact ⟨y0, hfy, Finset.mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfL_surj x0 (Finset.mem_compl.mp hx0))
      (fun y0 hy0 => hfR_surj y0 (Finset.mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [Finset.mem_compl]
  have hcross2 : ∑ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet ∧ p.2 ∈ C2.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    have h1 := sum_attach_eq_cross C2 f (C1.leftSet ∪ C2.leftSet ∪ C3.leftSet)ᶜ (C1.rightSet ∪ C2.rightSet ∪ C3.rightSet)ᶜ
      (Finset.disjoint_of_subset_right (Finset.subset_union_right.trans Finset.subset_union_left) disjoint_compl_left)
      (Finset.disjoint_of_subset_right (Finset.subset_union_right.trans Finset.subset_union_left) disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; exact ⟨x0, hfx, Finset.mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; exact ⟨y0, hfy, Finset.mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfL_surj x0 (Finset.mem_compl.mp hx0))
      (fun y0 hy0 => hfR_surj y0 (Finset.mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [Finset.mem_compl]
  have hcross3 : ∑ v : Fin aR ⊕ Fin bR, (attachSet C3 (f v)).card =
      (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C3.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet) ∨
         (p.1 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet ∧ p.2 ∈ C3.rightSet)) ∧
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    have h1 := sum_attach_eq_cross C3 f (C1.leftSet ∪ C2.leftSet ∪ C3.leftSet)ᶜ (C1.rightSet ∪ C2.rightSet ∪ C3.rightSet)ᶜ
      (Finset.disjoint_of_subset_right Finset.subset_union_right disjoint_compl_left)
      (Finset.disjoint_of_subset_right Finset.subset_union_right disjoint_compl_left)
      (fun x => by obtain ⟨x0, hfx, hx0⟩ := hfL_sub x; exact ⟨x0, hfx, Finset.mem_compl.mpr hx0⟩)
      (fun y => by obtain ⟨y0, hfy, hy0⟩ := hfR_sub y; exact ⟨y0, hfy, Finset.mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfL_surj x0 (Finset.mem_compl.mp hx0))
      (fun y0 hy0 => hfR_surj y0 (Finset.mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [Finset.mem_compl]
  have heR_le : bipEdgesInLoc R Finset.univ ≤ aR * bR := by
    have h1 := bipEdgesInLoc_le_sides R Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have h2w1 : 2 * w1_max ≤ L1 + 4 := by
    dsimp only [w1_max]; have : 4 * (L1 / (d1 + 3)) ≤ (d1 + 3) * (L1 / (d1 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L1 (d1 + 3); omega
  have h2w2 : 2 * w2_max ≤ L2 + 4 := by
    dsimp only [w2_max]; have : 4 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L2 (d2 + 3); omega
  have h2w3 : 2 * w3_max ≤ L3 + 4 := by
    dsimp only [w3_max]; have : 4 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_div_le L3 (d3 + 3); omega
  have hcr1_le : ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card ≤ (aR + bR) * w1_max := by
    calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w1_max := Finset.sum_le_sum fun v _ => hw1_le v
      _ = (aR + bR) * w1_max := by simp [Finset.sum_const]
  have hcr2_le : ∑ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card ≤ (aR + bR) * w2_max := by
    calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w2_max := Finset.sum_le_sum fun v _ => hw2_le v
      _ = (aR + bR) * w2_max := by simp [Finset.sum_const]
  have hcr3_le : ∑ v : Fin aR ⊕ Fin bR, (attachSet C3 (f v)).card ≤ (aR + bR) * w3_max := by
    calc _ ≤ ∑ _ : Fin aR ⊕ Fin bR, w3_max := Finset.sum_le_sum fun v _ => hw3_le v
      _ = (aR + bR) * w3_max := by simp [Finset.sum_const]
  -- Subcase 3a: `d1 + d2 + d3 > m / 3` -> DIRECT pure quadratic (`w3_max <= 22`)!
  set eC1_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    p.1 ∈ C1.leftSet ∧ p.2 ∈ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  set eC2_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    p.1 ∈ C2.leftSet ∧ p.2 ∈ C2.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  set eC3_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    p.1 ∈ C3.leftSet ∧ p.2 ∈ C3.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  set e12_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C2.rightSet) ∨ (p.1 ∈ C2.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
      B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  set e13_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    ((p.1 ∈ C1.leftSet ∧ p.2 ∈ C3.rightSet) ∨ (p.1 ∈ C3.leftSet ∧ p.2 ∈ C1.rightSet)) ∧
      B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  set e23_v := (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
    ((p.1 ∈ C2.leftSet ∧ p.2 ∈ C3.rightSet) ∨ (p.1 ∈ C3.leftSet ∧ p.2 ∈ C2.rightSet)) ∧
      B.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  set cr1_v := ∑ v : Fin aR ⊕ Fin bR, (attachSet C1 (f v)).card
  set cr2_v := ∑ v : Fin aR ⊕ Fin bR, (attachSet C2 (f v)).card
  set cr3_v := ∑ v : Fin aR ⊕ Fin bR, (attachSet C3 (f v)).card
  set eR_v := bipEdgesInLoc R Finset.univ
  have hB_sum_v : (4 * m - 1) * (4 * m - 2) ≤
      3 * (eC1_v + eC2_v + eC3_v + e12_v + e13_v + e23_v + cr1_v + cr2_v + cr3_v + eR_v) := by
    rw [he_decomp, ← hcross1, ← hcross2, ← hcross3] at hB_edges; exact hB_edges
  by_cases hsum_hi : m / 3 < d1 + d2 + d3
  · have hsum_3 : m < 3 * (d1 + d2 + d3) + 3 := by omega
    have hw3_22 : w3_max ≤ 22 := by
      dsimp only [w3_max, L3]
      have hd3_ge : m / 9 ≤ d3 := by omega
      have hlt : m + d3 < 11 * (d3 + 3) := by omega
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d3 + 3)).mpr hlt
      omega
    exact r3_3a_arith m d1 d2 d3 w1_max w2_max w3_max eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
      hm hd1_lo hd1_hi hd12 hd23 (by omega) hsum_3 hB_sum_v heC1 heC2 heC3 he12 he13 he23 hcr1_le hcr2_le hcr3_le heR_le h2w1 h2w2 hw3_22
  -- Subcase 3b: `d1 >= 4` OR `d2 >= 9` (with `d1 + d2 + d3 <= m / 3`) -> DIRECT pure quadratic!
  have hsum_le3 : 3 * (d1 + d2 + d3) ≤ m := by omega
  by_cases hd12_hi : 4 ≤ d1 ∨ 9 ≤ d2
  · rcases hd12_hi with hd1_4 | hd2_9
    · have h7w1 : 7 * w1_max ≤ 2 * L1 + 14 := by
        dsimp only [w1_max]; have : 7 * (L1 / (d1 + 3)) ≤ (d1 + 3) * (L1 / (d1 + 3)) := Nat.mul_le_mul_right _ (by omega)
        have := Nat.mul_div_le L1 (d1 + 3); omega
      have h7w2 : 7 * w2_max ≤ 2 * L2 + 14 := by
        dsimp only [w2_max]; have : 7 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
        have := Nat.mul_div_le L2 (d2 + 3); omega
      have h7w3 : 7 * w3_max ≤ 2 * L3 + 14 := by
        dsimp only [w3_max]; have : 7 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
        have := Nat.mul_div_le L3 (d3 + 3); omega
      exact r3_3b_d1_arith m d1 d2 d3 w1_max w2_max w3_max eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
        hm hd1_4 hd1_hi hd12 hd23 hsum_le3 hB_sum_v heC1 heC2 heC3 he12 he13 he23 hcr1_le hcr2_le hcr3_le heR_le h7w1 h7w2 h7w3
    · have h6w2 : 6 * w2_max ≤ L2 + 12 := by
        dsimp only [w2_max]; have : 12 * (L2 / (d2 + 3)) ≤ (d2 + 3) * (L2 / (d2 + 3)) := Nat.mul_le_mul_right _ (by omega)
        have := Nat.mul_div_le L2 (d2 + 3); omega
      have h6w3 : 6 * w3_max ≤ L3 + 12 := by
        dsimp only [w3_max]; have : 12 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
        have := Nat.mul_div_le L3 (d3 + 3); omega
      exact r3_3b_d2_arith m d1 d2 d3 w1_max w2_max w3_max eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
        hm hd1_lo hd1_hi hd2_9 hd12 hd23 hsum_le3 hB_sum_v heC1 heC2 heC3 he12 he13 he23 hcr1_le hcr2_le hcr3_le heR_le h2w1 h6w2 h6w3
  -- Subcase 3c: `d1 <= 3`, `d2 <= 8`, `d1 + d2 + d3 <= m / 3` -> 6 sequential rounds via `r3_six_rounds`!
  have hd1_3 : d1 ≤ 3 := by omega
  have hd2_8 : d2 ≤ 8 := by omega
  have hsum_le : d1 + d2 + d3 ≤ m / 3 := by omega
  -- Split `46 <= d3` (Jump 1 on `(C1, C2)` only!) vs `d3 <= 45` (4-Band Kneser Jumps 1, 2, 3)!
  by_cases hd3_46 : 46 ≤ d3
  · have h49w3 : 49 * w3_max ≤ 2 * L3 + 98 := by
      dsimp only [w3_max]; have : 49 * (L3 / (d3 + 3)) ≤ (d3 + 3) * (L3 / (d3 + 3)) := Nat.mul_le_mul_right _ (by omega)
      have := Nat.mul_div_le L3 (d3 + 3); omega
    have hexc12 := jump1_exc_le_two (by omega) hd1_lo (by omega) (by omega : 2 * (d1 + d2) + 5 < m)
      hKneser hB_no2m C1 C2 hdisj12 f hfSide hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v
    let w_cap := max (L1 / 3 + w2_max) (w1_max + L2 / 3) + w3_max
    have hE_sub : (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) ⊆
        (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
          L1 < 3 * (attachSet C1 (f v)).card ∧ L2 < 3 * (attachSet C2 (f v)).card) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
      dsimp only [w_cap] at hv
      have hm1 : L1 / 3 + w2_max ≤ max (L1 / 3 + w2_max) (w1_max + L2 / 3) := le_max_left _ _
      have hm2 : w1_max + L2 / 3 ≤ max (L1 / 3 + w2_max) (w1_max + L2 / 3) := le_max_right _ _
      omega
    have hN_exc : (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card).card ≤ 2 :=
      le_trans (Finset.card_le_card hE_sub) hexc12
    let c0 := max (w_cap + m / 17) ((L1 + L2 + L3) / 3 + m / 8)
    have hphi_ineq : (aR + bR - 2) * c0 + 2 * w_cap + 2 * (w1_max + w2_max + w3_max - w_cap) <
        bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR,
          ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hwc_le : 294 * w_cap ≤ 257 * m + 12 * d3 + 2700 := by
        dsimp only [w_cap]
        rcases max_choice (L1 / 3 + w2_max) (w1_max + L2 / 3) with h | h <;> rw [h] <;> (dsimp only [L1, L2]; omega)
      have hc0_le : 294 * c0 ≤ 331 * m + 98 * d3 + 2700 := by
        dsimp only [c0]
        rcases max_choice (w_cap + m / 17) ((L1 + L2 + L3) / 3 + m / 8) with h | h
        · rw [h]; omega
        · rw [h]; dsimp only [L1, L2, L3]; omega
      exact r3_3c_46_arith m d1 d2 d3 w1_max w2_max w3_max w_cap c0 eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
        hm hd1_lo hd1_3 hd2_8 hd12 hd23 hd3_46 hsum_le3 hB_sum_v heC1 heC2 heC3 he12 he13 he23 h2w1 h2w2 h49w3 hwc_le hc0_le
    exact r3_six_rounds hm hd1_lo hd1_3 hd2_8 hd12 hd23 hsum_le hKneser hTop2 hBipGHLM hJVZ
      hB_bip hB_no2m C1 C2 C3 f hR_bip hR_free hfSide (fun u v h => (hfAdj u v).mp h)
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v
      (by dsimp only [c0]; omega) (by dsimp only [c0]; omega)
      (phi2_init_capped (by omega) (by dsimp only [c0]; omega) R
        (fun v => (attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card)
        (fun v => by have := hw1_le v; have := hw2_le v; have := hw3_le v; omega) hN_exc hphi_ineq)
  · -- `d1 <= 3`, `d2 <= 8`, `d3 <= 45`: 4-Band Kneser Jumps 1, 2, 3 (`<= 30` exceptions)!
    have hd3_45 : d3 ≤ 45 := by omega
    let E_D12 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => L1 < 3 * (attachSet C1 (f v)).card ∧ L2 < 3 * (attachSet C2 (f v)).card
    let E_D13 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => L1 < 3 * (attachSet C1 (f v)).card ∧ L3 < 3 * (attachSet C3 (f v)).card
    let E_D23 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => L2 < 3 * (attachSet C2 (f v)).card ∧ L3 < 3 * (attachSet C3 (f v)).card
    let E_B12 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L1 < 5 * (attachSet C1 (f v)).card ∧ 7 * (m + d1 + d2 + 2) ≤ 5 * L1 + 7 * (attachSet C2 (f v)).card
    let E_B13 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L1 < 5 * (attachSet C1 (f v)).card ∧ 7 * (m + d1 + d3 + 2) ≤ 5 * L1 + 7 * (attachSet C3 (f v)).card
    let E_B21 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L2 < 5 * (attachSet C2 (f v)).card ∧ 7 * (m + d2 + d1 + 2) ≤ 5 * L2 + 7 * (attachSet C1 (f v)).card
    let E_B23 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L2 < 5 * (attachSet C2 (f v)).card ∧ 7 * (m + d2 + d3 + 2) ≤ 5 * L2 + 7 * (attachSet C3 (f v)).card
    let E_B31 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L3 < 5 * (attachSet C3 (f v)).card ∧ 7 * (m + d3 + d1 + 2) ≤ 5 * L3 + 7 * (attachSet C1 (f v)).card
    let E_B32 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 2 * L3 < 5 * (attachSet C3 (f v)).card ∧ 7 * (m + d3 + d2 + 2) ≤ 5 * L3 + 7 * (attachSet C2 (f v)).card
    let E_A12 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L1 < 7 * (attachSet C1 (f v)).card ∧ 4 * (m + d1 + d2 + 2) ≤ 3 * L1 + 4 * (attachSet C2 (f v)).card
    let E_A13 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L1 < 7 * (attachSet C1 (f v)).card ∧ 4 * (m + d1 + d3 + 2) ≤ 3 * L1 + 4 * (attachSet C3 (f v)).card
    let E_A21 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L2 < 7 * (attachSet C2 (f v)).card ∧ 4 * (m + d2 + d1 + 2) ≤ 3 * L2 + 4 * (attachSet C1 (f v)).card
    let E_A23 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L2 < 7 * (attachSet C2 (f v)).card ∧ 4 * (m + d2 + d3 + 2) ≤ 3 * L2 + 4 * (attachSet C3 (f v)).card
    let E_A31 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L3 < 7 * (attachSet C3 (f v)).card ∧ 4 * (m + d3 + d1 + 2) ≤ 3 * L3 + 4 * (attachSet C1 (f v)).card
    let E_A32 := Finset.univ.filter fun v : Fin aR ⊕ Fin bR => 3 * L3 < 7 * (attachSet C3 (f v)).card ∧ 4 * (m + d3 + d2 + 2) ≤ 3 * L3 + 4 * (attachSet C2 (f v)).card
    have hD12 : E_D12.card ≤ 2 := jump1_exc_le_two (by omega) hd1_lo (by omega) (by omega) hKneser hB_no2m C1 C2 hdisj12 f hfSide hfDisj1 hfDisj2 hnoMid1_v hnoMid2_v
    have hD13 : E_D13.card ≤ 2 := jump1_exc_le_two (by omega) hd1_lo (by omega) (by omega) hKneser hB_no2m C1 C3 hdisj13 f hfSide hfDisj1 hfDisj3 hnoMid1_v hnoMid3_v
    have hD23 : E_D23.card ≤ 2 := jump1_exc_le_two (by omega) (by omega) (by omega) (by omega) hKneser hB_no2m C2 C3 hdisj23 f hfSide hfDisj2 hfDisj3 hnoMid2_v hnoMid3_v
    have hB12 : E_B12.card ≤ 2 := jump2_exc_le_two (by omega) hd1_lo (by omega) hKneser hB_no2m C1 C2 hdisj12 f hfSide hfDisj1 hfDisj2 hnoMid1_v
    have hB13 : E_B13.card ≤ 2 := jump2_exc_le_two (by omega) hd1_lo (by omega) hKneser hB_no2m C1 C3 hdisj13 f hfSide hfDisj1 hfDisj3 hnoMid1_v
    have hB21 : E_B21.card ≤ 2 := jump2_exc_le_two (by omega) (by omega) hd1_lo hKneser hB_no2m C2 C1 (fun z ⟨h2, h1⟩ => hdisj12 z ⟨h1, h2⟩) f hfSide hfDisj2 hfDisj1 hnoMid2_v
    have hB23 : E_B23.card ≤ 2 := jump2_exc_le_two (by omega) (by omega) (by omega) hKneser hB_no2m C2 C3 hdisj23 f hfSide hfDisj2 hfDisj3 hnoMid2_v
    have hB31 : E_B31.card ≤ 2 := jump2_exc_le_two (by omega) (by omega) hd1_lo hKneser hB_no2m C3 C1 (fun z ⟨h3, h1⟩ => hdisj13 z ⟨h1, h3⟩) f hfSide hfDisj3 hfDisj1 hnoMid3_v
    have hB32 : E_B32.card ≤ 2 := jump2_exc_le_two (by omega) (by omega) (by omega) hKneser hB_no2m C3 C2 (fun z ⟨h3, h2⟩ => hdisj23 z ⟨h2, h3⟩) f hfSide hfDisj3 hfDisj2 hnoMid3_v
    have hA12 : E_A12.card ≤ 2 := jump3_exc_le_two (by omega) hd1_lo (by omega) hKneser hB_no2m C1 C2 hdisj12 f hfSide hfDisj1 hfDisj2 hnoMid1_v
    have hA13 : E_A13.card ≤ 2 := jump3_exc_le_two (by omega) hd1_lo (by omega) hKneser hB_no2m C1 C3 hdisj13 f hfSide hfDisj1 hfDisj3 hnoMid1_v
    have hA21 : E_A21.card ≤ 2 := jump3_exc_le_two (by omega) (by omega) hd1_lo hKneser hB_no2m C2 C1 (fun z ⟨h2, h1⟩ => hdisj12 z ⟨h1, h2⟩) f hfSide hfDisj2 hfDisj1 hnoMid2_v
    have hA23 : E_A23.card ≤ 2 := jump3_exc_le_two (by omega) (by omega) (by omega) hKneser hB_no2m C2 C3 hdisj23 f hfSide hfDisj2 hfDisj3 hnoMid2_v
    have hA31 : E_A31.card ≤ 2 := jump3_exc_le_two (by omega) (by omega) hd1_lo hKneser hB_no2m C3 C1 (fun z ⟨h3, h1⟩ => hdisj13 z ⟨h1, h3⟩) f hfSide hfDisj3 hfDisj1 hnoMid3_v
    have hA32 : E_A32.card ≤ 2 := jump3_exc_le_two (by omega) (by omega) (by omega) hKneser hB_no2m C3 C2 (fun z ⟨h3, h2⟩ => hdisj23 z ⟨h2, h3⟩) f hfSide hfDisj3 hfDisj2 hnoMid3_v
    let E_all := E_D12 ∪ E_D13 ∪ E_D23 ∪ E_B12 ∪ E_B13 ∪ E_B21 ∪ E_B23 ∪ E_B31 ∪ E_B32 ∪
      E_A12 ∪ E_A13 ∪ E_A21 ∪ E_A23 ∪ E_A31 ∪ E_A32
    have hE_all_card : E_all.card ≤ 30 := by
      have : E_all.card ≤ E_D12.card + E_D13.card + E_D23.card + E_B12.card + E_B13.card + E_B21.card +
          E_B23.card + E_B31.card + E_B32.card + E_A12.card + E_A13.card + E_A21.card + E_A23.card +
          E_A31.card + E_A32.card := by
        dsimp only [E_all]
        repeat (first | apply le_trans (Finset.card_union_le _ _) | apply Nat.add_le_add_right)
        all_goals omega
      omega
    let w_cap := max ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6)
    have hE_sub : (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) ⊆ E_all := by
      intro v hv; by_contra hnot
      have hgt : w_cap < (attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card :=
        (Finset.mem_filter.mp hv).2
      have h1 := hw1_le v; have h2 := hw2_le v; have h3 := hw3_le v
      simp only [E_all, E_D12, E_D13, E_D23, E_B12, E_B13, E_B21, E_B23, E_B31, E_B32,
        E_A12, E_A13, E_A21, E_A23, E_A31, E_A32, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or] at hnot
      rcases hnot with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nD12, nD13⟩, nD23⟩, nB12⟩, nB13⟩, nB21⟩, nB23⟩, nB31⟩, nB32⟩, nA12⟩, nA13⟩, nA21⟩, nA23⟩, nA31⟩, nA32⟩
      set a1 := (attachSet C1 (f v)).card
      set a2 := (attachSet C2 (f v)).card
      set a3 := (attachSet C3 (f v)).card
      have hm1 : (16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2 ≤ w_cap := le_max_left _ _
      have hm2 : m + d1 + d2 + d3 + 6 ≤ w_cap := le_max_right _ _
      exact r3_4band_cap m d1 d2 d3 a1 a2 a3 w1_max w2_max w3_max w_cap
        hm hd1_lo hd1_3 hd2_8 hd3_45 hd12 hd23 h1 h2 h3 h2w1 h2w2 h2w3 hm1 hm2 hgt
        nD12 nD13 nD23 nB12 nB13 nB21 nB23 nB31 nB32 nA12 nA13 nA21 nA23 nA31 nA32
    have hN_exc : (Finset.univ.filter fun v : Fin aR ⊕ Fin bR =>
        w_cap < (attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card).card ≤ 30 :=
      le_trans (Finset.card_le_card hE_sub) hE_all_card
    let c0 := max (w_cap + m / 17) ((L1 + L2 + L3) / 3 + m / 8)
    have hphi_ineq : (aR + bR - 2) * c0 + 2 * w_cap + 30 * (w1_max + w2_max + w3_max - w_cap) <
        bipEdgesInLoc R Finset.univ + ∑ v : Fin aR ⊕ Fin bR,
          ((attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hwc_le : 15 * w_cap ≤ 16 * m + 15 * (d1 + d2 + d3) + 90 := by
        dsimp only [w_cap]
        rcases max_choice ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6) with h | h <;> rw [h] <;> omega
      have hwc_ge : 30 * (w1_max + w2_max + w3_max - w_cap) ≤ 15 * m + 15 * (d1 + d2 + d3) + 300 := by
        have h1 : m ≤ w_cap := by dsimp only [w_cap]; have := le_max_right ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6); omega
        omega
      have hc0_tight : 255 * c0 ≤ 287 * m + 102 * d3 + 85 * (d1 + d2) + 510 ∨
          17 * c0 ≤ 18 * m + 17 * (d1 + d2 + d3) + 102 ∨
          24 * c0 ≤ 27 * m + 8 * (d1 + d2 + d3) := by
        dsimp only [c0, w_cap]
        rcases max_choice (max ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6) + m / 17)
            ((L1 + L2 + L3) / 3 + m / 8) with h | h
        · rw [h]
          rcases max_choice ((16 * m + 6 * d3 + 5 * (d1 + d2)) / 15 + 2) (m + d1 + d2 + d3 + 6) with h2 | h2
          · left; rw [h2]; omega
          · right; left; rw [h2]; omega
        · right; right; rw [h]; omega
      exact r3_3c_45_arith m d1 d2 d3 w1_max w2_max w3_max w_cap c0 eC1_v eC2_v eC3_v e12_v e13_v e23_v cr1_v cr2_v cr3_v eR_v
        hm hd1_lo hd1_3 hd2_8 hd3_45 hd12 hd23 hB_sum_v heC1 heC2 heC3 he12 he13 he23 h2w1 h2w2 hwc_ge hwc_le hc0_tight
    exact r3_six_rounds hm hd1_lo hd1_3 hd2_8 hd12 hd23 hsum_le hKneser hTop2 hBipGHLM hJVZ
      hB_bip hB_no2m C1 C2 C3 f hR_bip hR_free hfSide (fun u v h => (hfAdj u v).mp h)
      hfDisj1 hfDisj2 hfDisj3 hnoMid1_v hnoMid2_v hnoMid3_v
      (by dsimp only [c0]; omega) (by dsimp only [c0]; omega)
      (phi2_init_capped (by omega) (by dsimp only [c0]; omega) R
        (fun v => (attachSet C1 (f v)).card + (attachSet C2 (f v)).card + (attachSet C3 (f v)).card)
        (fun v => by have := hw1_le v; have := hw2_le v; have := hw3_le v; omega) hN_exc hphi_ineq)

/-- Helper: lift a `CycleObj` from an embedded subgraph `G'` to the ambient graph `B`. -/
private noncomputable def liftCycleObj {a b a' b' m d : ℕ}
    {B : SimpleGraph (Fin a ⊕ Fin b)} {G' : SimpleGraph (Fin a' ⊕ Fin b')}
    (f : (Fin a' ⊕ Fin b') ↪ (Fin a ⊕ Fin b))
    (hfAdj : ∀ u v, G'.Adj u v → B.Adj (f u) (f v))
    (hfL : ∀ x : Fin a', ∃ x0 : Fin a, f (Sum.inl x) = Sum.inl x0)
    (hfR : ∀ y : Fin b', ∃ y0 : Fin b, f (Sum.inr y) = Sum.inr y0)
    (C : CycleObj G' m d) : CycleObj B m d where
  x := fun i => Classical.choose (hfL (C.x i))
  y := fun j => Classical.choose (hfR (C.y j))
  hx := fun i j hij => C.hx (Sum.inl.inj (f.injective (by
    dsimp only at hij
    rw [Classical.choose_spec (hfL (C.x i)), Classical.choose_spec (hfL (C.x j)), hij])))
  hy := fun i j hij => C.hy (Sum.inr.inj (f.injective (by
    dsimp only at hij
    rw [Classical.choose_spec (hfR (C.y i)), Classical.choose_spec (hfR (C.y j)), hij])))
  hxy := fun i => by
    have h := hfAdj _ _ (C.hxy i)
    rwa [Classical.choose_spec (hfL (C.x i)), Classical.choose_spec (hfR (C.y i))] at h
  hyx := fun i => by
    have h := hfAdj _ _ (C.hyx i)
    rwa [Classical.choose_spec (hfR (C.y i)), Classical.choose_spec (hfL (C.x _))] at h

/-- Helper: decompose edges of `B` into `C1`, `C2`, `(C1, C2)`, `(C1, R)`, `(C2, R)`, `R`! -/
private lemma edge_decomp_r2 {a b : ℕ} (B : SimpleGraph (Fin a ⊕ Fin b))
    (A1 A2 : Finset (Fin a)) (Y1 Y2 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hY12 : Disjoint Y1 Y2) :
    (Finset.univ.filter fun p : Fin a × Fin b => B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  let E := Finset.univ.filter fun p : Fin a × Fin b => B.Adj (Sum.inl p.1) (Sum.inr p.2)
  let c : Fin a × Fin b → Fin 6 := fun p =>
    if p.1 ∈ A1 ∧ p.2 ∈ Y1 then 0
    else if p.1 ∈ A2 ∧ p.2 ∈ Y2 then 1
    else if (p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1) then 2
    else if (p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1) then 3
    else if (p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2) then 4
    else 5
  have hsum : E.card = ∑ i : Fin 6, (E.filter fun p => c p = i).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp [Finset.mem_biUnion]
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hsum, Fin.sum_univ_six]
  have h0 : E.filter (fun p => c p = 0) = Finset.univ.filter (fun p => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
    ext p; simp only [E, c, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  have h1 : E.filter (fun p => c p = 1) = Finset.univ.filter (fun p => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
    ext p; simp only [E, c, Finset.mem_filter, Finset.mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h2 : E.filter (fun p => c p = 2) = Finset.univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
    ext p; simp only [E, c, Finset.mem_filter, Finset.mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h3 : E.filter (fun p => c p = 3) = Finset.univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
    ext p; simp only [E, c, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h4 : E.filter (fun p => c p = 4) = Finset.univ.filter (fun p => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
    ext p; simp only [E, c, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h5 : E.filter (fun p => c p = 5) = Finset.univ.filter (fun p => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
    ext p; simp only [E, c, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  rw [h0, h1, h2, h3, h4, h5]

/-- Helper: decompose edges of `B` into `C1, C2, C3`, pairs `(Ci, Cj)`, `(Ci, R)`, `R`! -/
private lemma edge_decomp_r3 {a b : ℕ} (B : SimpleGraph (Fin a ⊕ Fin b))
    (A1 A2 A3 : Finset (Fin a)) (Y1 Y2 Y3 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hA13 : Disjoint A1 A3) (hA23 : Disjoint A2 A3)
    (hY12 : Disjoint Y1 Y2) (hY13 : Disjoint Y1 Y3) (hY23 : Disjoint Y2 Y3) :
    (Finset.univ.filter fun p : Fin a × Fin b => B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  have h1 := card_filter_partition B (A1 ∪ A2 ∪ A3) (Y1 ∪ Y2 ∪ Y3)
  -- Split the `inside` term (`p.1 ∈ A1∪A2∪A3 ∧ p.2 ∈ Y1∪Y2∪Y3`) into 6 pieces, and the `cross` term into 3 pieces!
  have hsplit_eq : ∀ (S A B' : Finset (Fin a × Fin b)),
      (∀ p, p ∈ S ↔ p ∈ A ∨ p ∈ B') → (∀ p, ¬ (p ∈ A ∧ p ∈ B')) → S.card = A.card + B'.card := by
    intro S A B' hS hD
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p ha hb => hD p ⟨ha, hb⟩)]
    congr 1; ext p; simp only [Finset.mem_union, hS]
  have ha12 := Finset.disjoint_left.mp hA12; have ha13 := Finset.disjoint_left.mp hA13; have ha23 := Finset.disjoint_left.mp hA23
  have hy12 := Finset.disjoint_left.mp hY12; have hy13 := Finset.disjoint_left.mp hY13; have hy23 := Finset.disjoint_left.mp hY23
  have h_in_eq : (Finset.univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    let S0 := Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let P1 := Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let P2 := Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let P3 := Finset.univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let P12 := Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let P13 := Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let P23 := Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    have s1 := hsplit_eq S0 P1 (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by
        simp only [S0, P1, P2, P3, P12, P13, P23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨(h1 | h2) | h3, (y1 | y2) | y3, hadj⟩
          · exact Or.inl ⟨h1, y1, hadj⟩
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨h1, y2⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inl ⟨h1, y3⟩, hadj⟩))
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨h2, y1⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, y2, hadj⟩))))
          · exact Or.inr (Or.inr ⟨Or.inl ⟨h2, y3⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inr ⟨h3, y1⟩, hadj⟩))
          · exact Or.inr (Or.inr ⟨Or.inr ⟨h3, y2⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨h3, y3, hadj⟩))))
        · rintro (⟨h1, y1, hadj⟩ | ((((⟨h2, y2, hadj⟩ | ⟨h3, y3, hadj⟩) | ⟨⟨h1, y2⟩ | ⟨h2, y1⟩, hadj⟩) | ⟨⟨h1, y3⟩ | ⟨h3, y1⟩, hadj⟩) | ⟨⟨h2, y3⟩ | ⟨h3, y2⟩, hadj⟩))
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inr h3, Or.inr y3, hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inr y2), hadj⟩)
      (fun p ⟨h1, hr⟩ => by
        simp only [P1, P2, P3, P12, P13, P23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hr
        rcases hr with ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩)
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h
        · exact hy12 h1.2.1 h
        · exact ha12 h1.1 h
        · exact hy13 h1.2.1 h
        · exact ha13 h1.1 h
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h)
    have s2 := hsplit_eq (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23) P2 (P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by simp only [Finset.mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P2, P3, P12, P13, P23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hr
        rcases hr with (((⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
        · exact ha23 h1.1 h
        · exact ha12 h h1.1
        · exact hy12 h h1.2.1
        · exact ha12 h h1.1
        · exact ha23 h1.1 h
        · exact hy23 h1.2.1 h
        · exact ha23 h1.1 h)
    have s3 := hsplit_eq (P3 ∪ P12 ∪ P13 ∪ P23) P3 (P12 ∪ P13 ∪ P23)
      (fun p => by simp only [Finset.mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P3, P12, P13, P23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hr
        rcases hr with ((⟨⟨h, _⟩ | ⟨h, _⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩)
        · exact ha13 h h1.1
        · exact ha23 h h1.1
        · exact ha13 h h1.1
        · exact hy13 h h1.2.1
        · exact ha23 h h1.1
        · exact hy23 h h1.2.1)
    have s4 := hsplit_eq (P12 ∪ P13 ∪ P23) P12 (P13 ∪ P23)
      (fun p => by simp only [Finset.mem_union]; tauto)
      (fun p ⟨hl, hr⟩ => by
        simp only [P12, P13, P23, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩ | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h)
    have s5 := hsplit_eq (P13 ∪ P23) P13 P23
      (fun p => by simp only [Finset.mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [P13, P23, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha12 h1 h
        · exact hy23 h h2
        · exact ha23 h h1
        · exact hy12 h2 h)
    change S0.card = P1.card + P2.card + P3.card + P12.card + P13.card + P23.card
    omega
  have h_cr_eq : (Finset.univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧
        B.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
      (Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    let C0 := Finset.univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let C1' := Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let C2' := Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    let C3' := Finset.univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)
    have t1 := hsplit_eq C0 C1' (C2' ∪ C3')
      (fun p => by
        simp only [C0, C1', C2', C3', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨ha, hy⟩ | ⟨ha, hy⟩, hadj⟩
          · rcases ha with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inl ⟨h1, hy⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inl ⟨h2, hy⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inl ⟨h3, hy⟩, hadj⟩)
          · rcases hy with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inr ⟨ha, h1⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inr ⟨ha, h2⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inr ⟨ha, h3⟩, hadj⟩)
        · rintro (⟨⟨h1, hy⟩ | ⟨ha, h1⟩, hadj⟩ | (⟨⟨h2, hy⟩ | ⟨ha, h2⟩, hadj⟩ | ⟨⟨h3, hy⟩ | ⟨ha, h3⟩, hadj⟩))
          · exact ⟨Or.inl ⟨Or.inl (Or.inl h1), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inl h1)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inl (Or.inr h2), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inr h2)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inr h3, hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inr h3⟩, hadj⟩)
      (fun p ⟨hl, hr⟩ => by
        simp only [C1', C2', C3', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩
        · exact ha12 h1 h
        · exact h2 (Or.inl (Or.inr h))
        · exact ha13 h1 h
        · exact h2 (Or.inr h)
        · exact h1 (Or.inl (Or.inr h))
        · exact hy12 h2 h
        · exact h1 (Or.inr h)
        · exact hy13 h2 h)
    have t2 := hsplit_eq (C2' ∪ C3') C2' C3'
      (fun p => by simp only [Finset.mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [C2', C3', Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha23 h1 h
        · exact h2 (Finset.mem_union_right _ h)
        · exact h1 (Finset.mem_union_right _ h)
        · exact hy23 h2 h)
    change C0.card = C1'.card + C2'.card + C3'.card
    omega
  omega

end Erdos556EvenH4H3H4

end

open scoped Classical in
open SimpleGraph Finset Erdos556EvenH4H3H4 in
/-- Main greedy shortest-long-cycle extraction (`r ∈ {1, 2, 3}`) closing ALL `m >= 555` to infinity! -/
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro hCycB hKneser hTop2 hBipGHLM hJVZ m hm B hB_bip hB_no2m hB_hasMid
  by_contra hge
  push Not at hge
  -- Step 1: Extract shortest cycle `C1` of length `2 * (m + d1)` (`1 <= d1 <= 7`)!
  have hex1 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ B := by
    obtain ⟨d, hd1, _, hcyc⟩ := hB_hasMid; exact ⟨m + d, by omega, hcyc⟩
  obtain ⟨k1, hk1_spec, hk1_min⟩ : ∃ k1 : ℕ, (m ≤ k1 ∧ cycleGraph (2 * k1) ⊑ B) ∧
      (∀ k : ℕ, m ≤ k → k < k1 → ¬ (cycleGraph (2 * k) ⊑ B)) :=
    ⟨Nat.find hex1, Nat.find_spec hex1, fun k hkm hlt hck => Nat.find_min hex1 hlt ⟨hkm, hck⟩⟩
  have hk1_gt : m < k1 := by
    by_contra hle; have heq : k1 = m := by omega
    rw [heq] at hk1_spec; exact hB_no2m hk1_spec.2
  have hk1_le7 : k1 ≤ m + 7 := by
    obtain ⟨d, _, hd7, hcyc⟩ := hB_hasMid
    by_contra hgt; exact hk1_min (m + d) (by omega) (by omega) hcyc
  let d1 := k1 - m
  have hd1_lo : 1 ≤ d1 := by omega
  have hd1_hi : d1 ≤ 7 := by omega
  have hmd1 : m + d1 = k1 := by omega
  letI : NeZero (m + d1) := ⟨by omega⟩
  obtain ⟨x1, y1, hx1, hy1, hxy1, hyx1⟩ := unpack_bipCycle (by omega : 2 ≤ m + d1) B hB_bip (by rw [hmd1]; exact hk1_spec.2)
  let C1 : CycleObj B m d1 :=
    { x := x1, y := y1, hx := hx1, hy := hy1, hxy := hxy1,
      hyx := fun i => by
        have h := hyx1 i
        have heq : i + 1 = ⟨(i.val + 1) % (m + d1), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d1)]
          have hi := i.isLt; split_ifs with hlt
          · exact (Nat.mod_eq_of_lt hlt).symm
          · change 0 = (i.val + 1) % (m + d1); have : i.val + 1 = m + d1 := (by omega); rw [this, Nat.mod_self]
        rwa [heq] at h }
  obtain ⟨hka1, hkb1, R1, f1, hR1_bip, hf1_side, hf1_adj, hf1L_sub, hf1R_sub, hf1L_surj, hf1R_surj, hR1_card⟩ :=
    extract_compl B hB_bip C1.leftSet C1.rightSet C1.leftSet_card C1.rightSet_card
  have heq_a1 : 4 * m - 1 - (m + d1) = 3 * m - 1 - d1 := by omega
  have heq_b1 : 4 * m - 2 - (m + d1) = 3 * m - 2 - d1 := by omega
  -- Check whether `R1` has a cycle of length `>= 2 * m`!
  by_cases hex2 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R1
  · -- Step 2: Extract shortest cycle `C2` in `R1`!
    obtain ⟨k2, hk2_spec, hk2_min⟩ : ∃ k2 : ℕ, (m ≤ k2 ∧ cycleGraph (2 * k2) ⊑ R1) ∧
        (∀ k : ℕ, m ≤ k → k < k2 → ¬ (cycleGraph (2 * k) ⊑ R1)) :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun k hkm hlt hck => Nat.find_min hex2 hlt ⟨hkm, hck⟩⟩
    have hR1_copy : R1 ⊑ B := ⟨⟨⟨f1, fun h => (hf1_adj _ _).mp h⟩, f1.injective⟩⟩
    have hk2_ge1 : k1 ≤ k2 := by
      by_contra hlt; exact hk1_min k2 hk2_spec.1 (by omega) (hk2_spec.2.trans hR1_copy)
    let d2 := k2 - m
    have hd12 : d1 ≤ d2 := by omega
    have hmd2 : m + d2 = k2 := by omega
    letI : NeZero (m + d2) := ⟨by omega⟩
    obtain ⟨x2, y2, hx2, hy2, hxy2, hyx2⟩ := unpack_bipCycle (by omega : 2 ≤ m + d2) R1 hR1_bip (by rw [hmd2]; exact hk2_spec.2)
    let C2_R1 : CycleObj R1 m d2 :=
      { x := x2, y := y2, hx := hx2, hy := hy2, hxy := hxy2,
        hyx := fun i => by
          have h := hyx2 i
          have heq : i + 1 = ⟨(i.val + 1) % (m + d2), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d2)]
            have hi := i.isLt; split_ifs with hlt
            · exact (Nat.mod_eq_of_lt hlt).symm
            · change 0 = (i.val + 1) % (m + d2); have : i.val + 1 = m + d2 := (by omega); rw [this, Nat.mod_self]
          rwa [heq] at h }
    let C2 : CycleObj B m d2 := liftCycleObj f1 (fun u v h => (hf1_adj u v).mp h)
      (fun x => by obtain ⟨x0, hx0, _⟩ := hf1L_sub x; exact ⟨x0, hx0⟩)
      (fun y => by obtain ⟨y0, hy0, _⟩ := hf1R_sub y; exact ⟨y0, hy0⟩) C2_R1
    have hdisj12L : Disjoint C1.leftSet C2.leftSet := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨x0, hfx, hx0⟩ := hf1L_sub (C2_R1.x i)
      have hspec := Classical.choose_spec (show ∃ x0, f1 (Sum.inl (C2_R1.x i)) = Sum.inl x0 from ⟨x0, hfx⟩)
      have heq : Classical.choose (show ∃ x0, f1 (Sum.inl (C2_R1.x i)) = Sum.inl x0 from ⟨x0, hfx⟩) = x0 :=
        Sum.inl.inj (hspec.symm.trans hfx)
      exact hx0 (heq ▸ hx1)
    have hdisj12R : Disjoint C1.rightSet C2.rightSet := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy2
      obtain ⟨y0, hfy, hy0⟩ := hf1R_sub (C2_R1.y j)
      have hspec := Classical.choose_spec (show ∃ y0, f1 (Sum.inr (C2_R1.y j)) = Sum.inr y0 from ⟨y0, hfy⟩)
      have heq : Classical.choose (show ∃ y0, f1 (Sum.inr (C2_R1.y j)) = Sum.inr y0 from ⟨y0, hfy⟩) = y0 :=
        Sum.inr.inj (hspec.symm.trans hfy)
      exact hy0 (heq ▸ hy1)
    have hnoMid2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inCycle C1 z}) := by
      intro k hk1 hk2 hcyc
      have hcopy : B.induce {z | ¬ inCycle C1 z} ⊑ R1 := by
        let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inCycle C1 z} → _ := fun ⟨z, hz⟩ =>
          match z, hz with
          | Sum.inl x0, hx0 => Sum.inl (Classical.choose (hf1L_surj x0 hx0))
          | Sum.inr y0, hy0 => Sum.inr (Classical.choose (hf1R_surj y0 hy0))
        have hfg : ∀ z : {z // ¬ inCycle C1 z}, f1 (g z) = z.val := by
          rintro ⟨z, hz⟩; cases z with
          | inl x0 => exact Classical.choose_spec (hf1L_surj x0 hz)
          | inr y0 => exact Classical.choose_spec (hf1R_surj y0 hz)
        refine ⟨⟨⟨g, fun {u v} h => (hf1_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
          fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
      exact hk2_min k hk1 (by omega) (hcyc.trans hcopy)
    have hcard_uL2 : (C1.leftSet ∪ C2.leftSet).card = (m + d1) + (m + d2) := by
      rw [Finset.card_union_of_disjoint hdisj12L, C1.leftSet_card, C2.leftSet_card]
    have hcard_uR2 : (C1.rightSet ∪ C2.rightSet).card = (m + d1) + (m + d2) := by
      rw [Finset.card_union_of_disjoint hdisj12R, C1.rightSet_card, C2.rightSet_card]
    obtain ⟨hka2, hkb2, R2, f2, hR2_bip, hf2_side, hf2_adj, hf2L_sub, hf2R_sub, hf2L_surj, hf2R_surj, hR2_card⟩ :=
      extract_compl B hB_bip (C1.leftSet ∪ C2.leftSet) (C1.rightSet ∪ C2.rightSet) hcard_uL2 hcard_uR2
    -- Check whether `R2` has a cycle of length `>= 2 * m`!
    by_cases hex3 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R2
    · -- Step 3: Extract shortest cycle `C3` in `R2`, then close via `close_r3`!
      obtain ⟨k3, hk3_spec, hk3_min⟩ : ∃ k3 : ℕ, (m ≤ k3 ∧ cycleGraph (2 * k3) ⊑ R2) ∧
          (∀ k : ℕ, m ≤ k → k < k3 → ¬ (cycleGraph (2 * k) ⊑ R2)) :=
        ⟨Nat.find hex3, Nat.find_spec hex3, fun k hkm hlt hck => Nat.find_min hex3 hlt ⟨hkm, hck⟩⟩
      have hR2_to_R1 : R2 ⊑ B.induce {z | ¬ inCycle C1 z} := by
        refine ⟨⟨⟨fun v => ⟨f2 v, by
          cases v with
          | inl x => obtain ⟨x0, hx0, hnot⟩ := hf2L_sub x; rw [hx0]; exact fun h => hnot (Finset.mem_union_left _ h)
          | inr y => obtain ⟨y0, hy0, hnot⟩ := hf2R_sub y; rw [hy0]; exact fun h => hnot (Finset.mem_union_left _ h)⟩,
          fun h => (hf2_adj _ _).mp h⟩, fun u v h => f2.injective (congrArg Subtype.val h)⟩⟩
      have hk3_ge2 : k2 ≤ k3 := by
        by_contra hlt; exact hnoMid2 k3 hk3_spec.1 (by omega) (hk3_spec.2.trans hR2_to_R1)
      let d3 := k3 - m
      have hd23 : d2 ≤ d3 := by omega
      have hmd3 : m + d3 = k3 := by omega
      letI : NeZero (m + d3) := ⟨by omega⟩
      obtain ⟨x3, y3, hx3, hy3, hxy3, hyx3⟩ := unpack_bipCycle (by omega : 2 ≤ m + d3) R2 hR2_bip (by rw [hmd3]; exact hk3_spec.2)
      let C3_R2 : CycleObj R2 m d3 :=
        { x := x3, y := y3, hx := hx3, hy := hy3, hxy := hxy3,
          hyx := fun i => by
            have h := hyx3 i
            have heq : i + 1 = ⟨(i.val + 1) % (m + d3), Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d3)]
              have hi := i.isLt; split_ifs with hlt
              · exact (Nat.mod_eq_of_lt hlt).symm
              · change 0 = (i.val + 1) % (m + d3); have : i.val + 1 = m + d3 := (by omega); rw [this, Nat.mod_self]
            rwa [heq] at h }
      let C3 : CycleObj B m d3 := liftCycleObj f2 (fun u v h => (hf2_adj u v).mp h)
        (fun x => by obtain ⟨x0, hx0, _⟩ := hf2L_sub x; exact ⟨x0, hx0⟩)
        (fun y => by obtain ⟨y0, hy0, _⟩ := hf2R_sub y; exact ⟨y0, hy0⟩) C3_R2
      have hdisj13L : Disjoint C1.leftSet C3.leftSet := by
        rw [Finset.disjoint_left]; intro x hx1 hx3
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := Classical.choose_spec (show ∃ x0, f2 (Sum.inl (C3_R2.x i)) = Sum.inl x0 from ⟨x0, hfx⟩)
        have heq := Sum.inl.inj (hspec.symm.trans hfx)
        exact hx0 (Finset.mem_union_left _ (heq ▸ hx1))
      have hdisj13R : Disjoint C1.rightSet C3.rightSet := by
        rw [Finset.disjoint_left]; intro y hy1 hy3
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := Classical.choose_spec (show ∃ y0, f2 (Sum.inr (C3_R2.y j)) = Sum.inr y0 from ⟨y0, hfy⟩)
        have heq := Sum.inr.inj (hspec.symm.trans hfy)
        exact hy0 (Finset.mem_union_left _ (heq ▸ hy1))
      have hdisj23L : Disjoint C2.leftSet C3.leftSet := by
        rw [Finset.disjoint_left]; intro x hx2 hx3
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := Classical.choose_spec (show ∃ x0, f2 (Sum.inl (C3_R2.x i)) = Sum.inl x0 from ⟨x0, hfx⟩)
        have heq := Sum.inl.inj (hspec.symm.trans hfx)
        exact hx0 (Finset.mem_union_right _ (heq ▸ hx2))
      have hdisj23R : Disjoint C2.rightSet C3.rightSet := by
        rw [Finset.disjoint_left]; intro y hy2 hy3
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := Classical.choose_spec (show ∃ y0, f2 (Sum.inr (C3_R2.y j)) = Sum.inr y0 from ⟨y0, hfy⟩)
        have heq := Sum.inr.inj (hspec.symm.trans hfy)
        exact hy0 (Finset.mem_union_right _ (heq ▸ hy2))
      have hnoMid3 : ∀ k : ℕ, m ≤ k → k < m + d3 →
          ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inCycle C1 z ∧ ¬ inCycle C2 z}) := by
        intro k hk1 hk2 hcyc
        have hcopy : B.induce {z | ¬ inCycle C1 z ∧ ¬ inCycle C2 z} ⊑ R2 := by
          let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inCycle C1 z ∧ ¬ inCycle C2 z} → _ := fun ⟨z, hz⟩ =>
            match z, hz with
            | Sum.inl x0, hx0 => Sum.inl (Classical.choose (hf2L_surj x0 (fun h => by
                rcases Finset.mem_union.mp h with h1 | h2; exact hx0.1 h1; exact hx0.2 h2)))
            | Sum.inr y0, hy0 => Sum.inr (Classical.choose (hf2R_surj y0 (fun h => by
                rcases Finset.mem_union.mp h with h1 | h2; exact hy0.1 h1; exact hy0.2 h2)))
          have hfg : ∀ z : {z // ¬ inCycle C1 z ∧ ¬ inCycle C2 z}, f2 (g z) = z.val := by
            rintro ⟨z, hz⟩; cases z with
            | inl x0 => exact Classical.choose_spec (hf2L_surj x0 (fun h => by
                rcases Finset.mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
            | inr y0 => exact Classical.choose_spec (hf2R_surj y0 (fun h => by
                rcases Finset.mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
          refine ⟨⟨⟨g, fun {u v} h => (hf2_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
            fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
        exact hk3_min k hk1 (by omega) (hcyc.trans hcopy)
      have hcard_uL3 : (C1.leftSet ∪ C2.leftSet ∪ C3.leftSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13L, hdisj23L⟩),
          hcard_uL2, C3.leftSet_card]
      have hcard_uR3 : (C1.rightSet ∪ C2.rightSet ∪ C3.rightSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13R, hdisj23R⟩),
          hcard_uR2, C3.rightSet_card]
      obtain ⟨hka3, hkb3, R3, f3, hR3_bip, hf3_side, hf3_adj, hf3L_sub, hf3R_sub, hf3L_surj, hf3R_surj, hR3_card⟩ :=
        extract_compl B hB_bip (C1.leftSet ∪ C2.leftSet ∪ C3.leftSet) (C1.rightSet ∪ C2.rightSet ∪ C3.rightSet)
          hcard_uL3 hcard_uR3
      have heq_a3 : 4 * m - 1 - ((m + d1) + (m + d2) + (m + d3)) = m - 1 - d1 - d2 - d3 := by omega
      have heq_b3 : 4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)) = m - 2 - d1 - d2 - d3 := by omega
      let e3 : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2) + (m + d3))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)))) :=
        Equiv.sumCongr (finCongr heq_a3.symm) (finCongr heq_b3.symm)
      let R3' : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) :=
        { Adj := fun u v => R3.Adj (e3 u) (e3 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f3' : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e3.toEmbedding.trans f3
      have hdecomp3 := edge_decomp_r3 B C1.leftSet C2.leftSet C3.leftSet C1.rightSet C2.rightSet C3.rightSet
        hdisj12L hdisj13L hdisj23L hdisj12R hdisj13R hdisj23R
      have hR3'_eq : bipEdgesInLoc R3' Finset.univ =
          (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∉ C1.leftSet ∪ C2.leftSet ∪ C3.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∪ C3.rightSet ∧
              B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
        rw [← hR3_card]; unfold bipEdgesInLoc
        refine Finset.card_bij (fun p _ => (finCongr heq_a3.symm p.1, finCongr heq_b3.symm p.2)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.ext ((finCongr heq_a3.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b3.symm).injective (congrArg Prod.snd h))
        · intro q hq; refine ⟨((finCongr heq_a3.symm).symm q.1, (finCongr heq_b3.symm).symm q.2), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          change R3.Adj (e3 (Sum.inl ((finCongr heq_a3.symm).symm q.1))) (e3 (Sum.inr ((finCongr heq_b3.symm).symm q.2)))
          simpa [e3] using hq
      rw [← hR3'_eq] at hdecomp3
      exact close_r3 hm hd1_lo hd1_hi hd12 hd23 hkb3 hCycB hKneser hTop2 hBipGHLM hJVZ
        hB_bip hB_no2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 C3
        hdisj12L hdisj12R hdisj13L hdisj13R hdisj23L hdisj23R hnoMid2 hnoMid3
        f3' (fun u v h => by have := hR3_bip (e3 u) (e3 v) h; cases u <;> cases v <;> exact this)
        (fun v => by have := hf3_side (e3 v); cases v <;> simpa [f3', e3] using this)
        (fun u v => hf3_adj (e3 u) (e3 v))
        (fun x => hf3L_sub (finCongr heq_a3.symm x)) (fun y => hf3R_sub (finCongr heq_b3.symm y))
        (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf3L_surj x0 hx0; exact ⟨(finCongr heq_a3.symm).symm x, by simpa [f3', e3] using hx⟩)
        (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf3R_surj y0 hy0; exact ⟨(finCongr heq_b3.symm).symm y, by simpa [f3', e3] using hy⟩)
        hdecomp3
    · -- `r = 2`: `R2` is `C_{>=2m}`-free! Close via `close_r2`!
      have heq_a2 : 4 * m - 1 - ((m + d1) + (m + d2)) = 2 * m - 1 - d1 - d2 := by omega
      have heq_b2 : 4 * m - 2 - ((m + d1) + (m + d2)) = 2 * m - 2 - d1 - d2 := by omega
      let e2 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2)))) :=
        Equiv.sumCongr (finCongr heq_a2.symm) (finCongr heq_b2.symm)
      let R2' : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) :=
        { Adj := fun u v => R2.Adj (e2 u) (e2 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f2' : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e2.toEmbedding.trans f2
      have hdecomp2 := edge_decomp_r2 B C1.leftSet C2.leftSet C1.rightSet C2.rightSet hdisj12L hdisj12R
      have hR2'_eq : bipEdgesInLoc R2' Finset.univ =
          (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∉ C1.leftSet ∪ C2.leftSet ∧ p.2 ∉ C1.rightSet ∪ C2.rightSet ∧
              B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
        rw [← hR2_card]; unfold bipEdgesInLoc
        refine Finset.card_bij (fun p _ => (finCongr heq_a2.symm p.1, finCongr heq_b2.symm p.2)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.ext ((finCongr heq_a2.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b2.symm).injective (congrArg Prod.snd h))
        · intro q hq; refine ⟨((finCongr heq_a2.symm).symm q.1, (finCongr heq_b2.symm).symm q.2), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          change R2.Adj (e2 (Sum.inl ((finCongr heq_a2.symm).symm q.1))) (e2 (Sum.inr ((finCongr heq_b2.symm).symm q.2)))
          simpa [e2] using hq
      rw [← hR2'_eq] at hdecomp2
      exact close_r2 hm hd1_lo hd1_hi hd12 hkb2 hCycB hKneser hTop2 hBipGHLM hJVZ
        hB_bip hB_no2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 hdisj12L hdisj12R hnoMid2
        f2' (fun u v h => by have := hR2_bip (e2 u) (e2 v) h; cases u <;> cases v <;> exact this)
        (fun k hkm hcyc => hex3 ⟨k, hkm, hcyc.trans ⟨⟨⟨e2, fun h => h⟩, e2.injective⟩⟩⟩)
        (fun v => by have := hf2_side (e2 v); cases v <;> simpa [f2', e2] using this)
        (fun u v => hf2_adj (e2 u) (e2 v))
        (fun x => hf2L_sub (finCongr heq_a2.symm x)) (fun y => hf2R_sub (finCongr heq_b2.symm y))
        (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf2L_surj x0 hx0; exact ⟨(finCongr heq_a2.symm).symm x, by simpa [f2', e2] using hx⟩)
        (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf2R_surj y0 hy0; exact ⟨(finCongr heq_b2.symm).symm y, by simpa [f2', e2] using hy⟩)
        hdecomp2
  · -- `r = 1`: `R1` is `C_{>=2m}`-free! Close via `close_r1`!
    let e1 : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ≃
        (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) :=
      Equiv.sumCongr (finCongr heq_a1.symm) (finCongr heq_b1.symm)
    let R1' : SimpleGraph (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) :=
      { Adj := fun u v => R1.Adj (e1 u) (e1 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
    let f1' : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
      e1.toEmbedding.trans f1
    have hR1'_card : (Finset.univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R1'.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
          p.1 ∉ C1.leftSet ∧ p.2 ∉ C1.rightSet ∧ B.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
      rw [← hR1_card]
      refine Finset.card_bij (fun p _ => (finCongr heq_a1.symm p.1, finCongr heq_b1.symm p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p1 _ p2 _ h; exact Prod.ext ((finCongr heq_a1.symm).injective (congrArg Prod.fst h)) ((finCongr heq_b1.symm).injective (congrArg Prod.snd h))
      · intro q hq; refine ⟨((finCongr heq_a1.symm).symm q.1, (finCongr heq_b1.symm).symm q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        change R1.Adj (e1 (Sum.inl ((finCongr heq_a1.symm).symm q.1))) (e1 (Sum.inr ((finCongr heq_b1.symm).symm q.2)))
        simpa [e1] using hq
    exact close_r1 hm hd1_lo hd1_hi hCycB hKneser hTop2 hBipGHLM hJVZ
      hB_bip hB_no2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 f1'
      (fun u v h => by have := hR1_bip (e1 u) (e1 v) h; cases u <;> cases v <;> exact this)
      (fun k hkm hcyc => hex2 ⟨k, hkm, hcyc.trans ⟨⟨⟨e1, fun h => h⟩, e1.injective⟩⟩⟩)
      (fun v => by have := hf1_side (e1 v); cases v <;> simpa [f1', e1] using this)
      (fun u v => hf1_adj (e1 u) (e1 v))
      (fun x => hf1L_sub (finCongr heq_a1.symm x)) (fun y => hf1R_sub (finCongr heq_b1.symm y))
      (fun x0 hx0 => by obtain ⟨x, hx⟩ := hf1L_surj x0 hx0; exact ⟨(finCongr heq_a1.symm).symm x, by simpa [f1', e1] using hx⟩)
      (fun y0 hy0 => by obtain ⟨y, hy⟩ := hf1R_surj y0 hy0; exact ⟨(finCongr heq_b1.symm).symm y, by simpa [f1', e1] using hy⟩)
      hR1'_card
