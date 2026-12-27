import OMAStatements.S_erdos_172

/-
Erdős 172. 本文件整合并改编自 Epoch Research 公布的 GPT-6.3 Astra 证明。
https://github.com/epoch-research/LeanOpenProblems-results/tree/main/runs/erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7/Erdos172.erdos_172/Submission
按依赖次序合并辅助引理，显式证明方向的外延性，并从正整数序列直接提取有限集及其子集。
-/

/-!
# Uniform polynomial packing

Use additive finite differences, first packing maps into an arbitrary abelian
additive group. This lets us pack all the integer polynomial tuples at once,
and also lets the induction use polynomial-valued shifts.
-/

namespace Erdos172.Pack

noncomputable def bits (v : Finset ℕ) (i : ℕ) : ℤ := if i ∈ v then 1 else 0

namespace PackingAux

private abbrev X := ℕ → ℤ

variable {Y : Type} [AddCommGroup Y] {d e : ℕ}

private def diff (f : X → Y) (y : X) (x : X) := f (x + y) - f x

private def Bound : ℕ → (X → Y) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ y, Bound d (diff f y)

variable {f g : X → Y}

private lemma Bound.const (d : ℕ) (c : Y) : Bound d (fun _ => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    intro y
    exact ih (c - c)

private lemma Bound.up (hf : Bound d f) : Bound (d + 1) f := by
  induction d generalizing f with
  | zero =>
    intro y x z
    exact congrArg₂ (· - ·) (hf (x + y) (z + y)) (hf x z)
  | succ d ih => exact fun y => ih (hf y)

private lemma Bound.mono (hf : Bound d f) (h : d ≤ e) : Bound e f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.up

private lemma Bound.add (hf : Bound d f) (hg : Bound d g) : Bound d (f + g) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ d ih =>
    intro y
    have he : diff (f + g) y = diff f y + diff g y := by
      funext x
      exact add_sub_add_comm (f (x + y)) (g (x + y)) (f x) (g x)
    rw [he]
    exact ih (hf y) (hg y)

private lemma Bound.sub (hf : Bound d f) (hg : Bound d g) : Bound d (f - g) := by
  induction d generalizing f g with
  | zero => exact fun x y => congrArg₂ (· - ·) (hf x y) (hg x y)
  | succ d ih =>
    intro y
    have he : diff (f - g) y = diff f y - diff g y := by
      funext x
      simp only [diff, Pi.sub_apply]
      abel
    rw [he]
    exact ih (hf y) (hg y)

private lemma Bound.shift (hf : Bound d f) (y : X) : Bound d (fun x => f (y + x)) := by
  induction d generalizing f with
  | zero => exact fun x z => hf (y + x) (y + z)
  | succ d ih =>
    intro z
    have h : diff (fun x => f (y + x)) z = fun x => diff f z (y + x) := by
      funext x
      simp only [diff, add_assoc]
    rw [h]
    exact ih (hf z)

private lemma Bound.pi {I : Type} {F : X → I → Y}
    (h : ∀ i, Bound d (fun x => F x i)) : Bound d F := by
  induction d generalizing F with
  | zero => exact fun x y => funext (fun i => h i x y)
  | succ d ih => exact fun y => ih (fun i => h i y)

private lemma Bound.subgroup {H : AddSubgroup Y} {F : X → H}
    (h : Bound d (fun x => (F x).val)) : Bound d F := by
  induction d generalizing F with
  | zero => exact fun x y => Subtype.ext (h x y)
  | succ d ih => exact fun y => ih (h y)

/-- The codomain for the first, lower degree application of packing. -/
private def low (d : ℕ) (Y : Type) [AddCommGroup Y] : AddSubgroup (X → Y) where
  carrier := {f | Bound d f}
  zero_mem' := Bound.const d 0
  add_mem' := fun {f g} hf hg => Bound.add hf hg
  neg_mem' := by
    intro f hf
    change Bound d (-f)
    rw [← zero_sub]
    exact Bound.sub (Bound.const d 0) hf

private def kernel (f : X → Y) (hf : Bound d f) (y : X) : low d Y :=
  ⟨diff f y, hf.up y⟩

private lemma Bound.kernel (hf : Bound d f) : Bound d (kernel f hf) := by
  apply Bound.subgroup
  apply Bound.pi
  intro x
  exact (hf.shift x).sub (Bound.const d (f x))

private lemma Bound.mul {f g : X → ℤ} (hf : Bound d f) (hg : Bound e g) :
    Bound (d + e) (fun x => f x * g x) := by
  induction d generalizing f e g with
  | zero =>
    rw [zero_add]
    induction e generalizing g with
    | zero => exact fun x y => congrArg₂ (· * ·) (hf x y) (hg x y)
    | succ e ih =>
      intro y
      have h : diff (fun x => f x * g x) y = fun x => f x * diff g y x := by
        funext x
        simp only [diff, hf (x + y) x, mul_sub]
      rw [h]
      exact ih (hg y)
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      intro y
      have h : diff (fun x => f x * g x) y = fun x => diff f y x * g x := by
        funext x
        simp only [diff, hg (x + y) x, sub_mul]
      rw [h]
      exact ih (hf y) hg
    | succ e ihe =>
      rw [Nat.add_succ]
      intro y
      have h : diff (fun x => f x * g x) y =
          (fun x => diff f y x * g (y + x)) + (fun x => f x * diff g y x) := by
        funext x
        simp only [diff, Pi.add_apply, add_comm y x]
        ring
      rw [h]
      apply Bound.add _ (ihe (hg y))
      rw [Nat.succ_add]
      exact ih (hf y) (hg.shift y)

end PackingAux

open PackingAux in
/-- The additive finite differences of order `d + 1` vanish. -/
def Deg (d : ℕ) (f : (ℕ → ℤ) → ℤ) : Prop := Bound d f

section Degree

open PackingAux

variable {f g : (ℕ → ℤ) → ℤ} {d e : ℕ}

lemma Deg.const (c : ℤ) : Deg 0 (fun _ ↦ c) := Bound.const 0 c

lemma Deg.var (i : ℕ) : Deg 1 (fun x ↦ x i) := by
  intro y x z
  simp [diff]

lemma Deg.mono (hf : Deg d f) (h : d ≤ e) : Deg e f := Bound.mono hf h

lemma Deg.add (hf : Deg d f) (hg : Deg d g) : Deg d (fun x ↦ f x + g x) :=
  Bound.add hf hg

lemma Deg.mul (hf : Deg d f) (hg : Deg e g) : Deg (d + e) (fun x ↦ f x * g x) :=
  Bound.mul hf hg

end Degree

namespace PackingAux

variable {I J A B T : Type} {d m N : ℕ}

/-- Instead of counting a range, label the fibres using at most `card I / (m+1)`
labels. The extra one avoids any special case for `m = 0`. -/
private def Few {Z : Type} [Fintype I] (m : ℕ) (f : I → Z) : Prop :=
  ∃ p : I → Fin (Fintype.card I / (m + 1)), ∀ i j, p i = p j → f i = f j

private lemma Few.labels {Z : Type} [Fintype I] [Fintype J] {f : I → Z} (p : I → J)
    (hc : Fintype.card J * (m + 1) ≤ Fintype.card I)
    (hp : ∀ i j, p i = p j → f i = f j) : Few m f := by
  have h := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hc
  refine ⟨fun i => Fin.castLE h (Fintype.equivFin J (p i)), fun i j e => hp i j ?_⟩
  exact (Fintype.equivFin J).injective (Fin.castLE_injective h e)

private lemma Few.mono {Z Z' : Type} [Fintype I] {f : I → Z} {g : I → Z'}
    (hf : Few m f) (h : ∀ i j, f i = f j → g i = g j) : Few m g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun i j e => h i j (hp i j e)⟩

private lemma Few.byRows {Z : Type} [Fintype A] [Fintype B] {f : A × B → Z}
    (h : ∀ a, Few m (fun b => f (a,b))) : Few m f := by
  unfold Few at h
  choose p hp using h
  refine Few.labels (fun q => (q.1, p q.1 q.2)) ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · rintro ⟨a,b⟩ ⟨a',b'⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact hp a b b' e

private lemma Few.byCols {Z : Type} [Fintype A] [Fintype B] {f : A × B → Z}
    (h : ∀ b, Few m (fun a => f (a,b))) : Few m f := by
  unfold Few at h
  choose p hp using h
  refine Few.labels (fun q => (p q.2 q.1, q.2)) ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · rintro ⟨a,b⟩ ⟨a',b'⟩ e
    obtain ⟨e, rfl⟩ := Prod.mk.inj e
    exact hp b a a' e

variable {Y : Type} [AddCommGroup Y]

/-- A packing on distinct supports using positions `≥ N`, indexed by a finite type.
The index type is kept flexible so the inductive step can just take products. -/
private def Packed (F : T → X → Y) (m N : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (v : I → Finset ℕ) (W : I → Y),
    Function.Injective v ∧ (∀ i n, n ∈ v i → N ≤ n) ∧
    ∀ t, Few m (fun i => W i + F t (bits (v i)))

private lemma packConst (F : T → X → Y) (hF : ∀ t, Bound 0 (F t)) (m N : ℕ) :
    Packed F m N := by
  refine ⟨Fin (m + 1), inferInstance, inferInstance, fun i => {N + i.val}, fun _ => 0,
    ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel (Finset.singleton_inj.mp h))
  · intro i n hn
    rw [Finset.mem_singleton.mp hn]
    exact Nat.le_add_right _ _
  · intro t
    refine Few.labels (fun _ => ()) (by simp) ?_
    exact fun i j _ => congrArg (0 + ·) (hF t _ _)

/-- Representatives for the degree-`d+1` classes, including the zero class if needed. -/
private def Covers (d : ℕ) (S : Finset (X → Y)) (F : X → Y) : Prop :=
  ∃ R ∈ S, Bound d (F - R)

private noncomputable def adjusted (F G u : X → Y) (b : Finset ℕ) :=
  F + (u + diff (F - G) (bits b))

/-- After omitting the class of `G`, the maps modified by lower-degree terms still
use only representatives in the smaller set. -/
private lemma Covers.remove [DecidableEq (X → Y)] {S : Finset (X → Y)} {F G u : X → Y}
    (h : Covers d (insert G S) F) (hS : ∀ R ∈ insert G S, Bound (d + 1) R)
    (ht : ¬ Bound d (F - G)) (hu : Bound d u) (b : Finset ℕ) :
    Covers d S (adjusted F G u b) := by
  obtain ⟨R, hR, hFR⟩ := h
  have hF : Bound (d + 1) F := by simpa using hFR.up.add (hS R hR)
  have hG := hS G (Finset.mem_insert_self ..)
  have hd : Bound d (diff (F - G) (bits b)) := (hF.sub hG) (bits b)
  refine ⟨R, (Finset.mem_insert.mp hR).resolve_left ?_, ?_⟩
  · exact fun hRG => ht (hRG ▸ hFR)
  · rw [adjusted, add_comm, add_sub_assoc]
    exact (hu.add hd).add hFR

private lemma fresh [Fintype B] (b : B → Finset ℕ) (N : ℕ) :
    ∃ M, N ≤ M ∧ ∀ j n, n ∈ b j → n < M := by
  let s := Finset.univ.biUnion b
  refine ⟨max N (s.sup id + 1), le_max_left .., ?_⟩
  intro j n hn
  have hs : n ∈ s := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hn⟩
  have hl : n ≤ s.sup id := Finset.le_sup (f := id) hs
  exact lt_of_lt_of_le (Nat.lt_succ_of_le hl) (le_max_right ..)

private lemma joinInjective {M : ℕ} {a : A → Finset ℕ} {b : B → Finset ℕ}
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (ha : ∀ i n, n ∈ a i → M ≤ n) (hb : ∀ j n, n ∈ b j → n < M) :
    Function.Injective (fun p : A × B => a p.1 ∪ b p.2) := by
  have left (i j n) : n ∈ a i ∪ b j ∧ M ≤ n ↔ n ∈ a i := by
    constructor
    · rintro ⟨h, hn⟩
      exact (Finset.mem_union.mp h).resolve_right (fun e => (not_lt_of_ge hn) (hb j n e))
    · exact fun h => ⟨Finset.mem_union_left _ h, ha i n h⟩
  have right (i j n) : n ∈ a i ∪ b j ∧ n < M ↔ n ∈ b j := by
    constructor
    · rintro ⟨h, hn⟩
      exact (Finset.mem_union.mp h).resolve_left (fun e => (not_lt_of_ge (ha i n e)) hn)
    · exact fun h => ⟨Finset.mem_union_right _ h, hb j n h⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  change a i ∪ b j = a i' ∪ b j' at h
  refine Prod.ext (hai ?_) (hbi ?_)
  · change a i = a i'
    ext n
    rw [← left i j n, ← left i' j' n, h]
  · change b j = b j'
    ext n
    rw [← right i j n, ← right i' j' n, h]

private lemma joinBits {M : ℕ} {a b : Finset ℕ}
    (ha : ∀ n ∈ a, M ≤ n) (hb : ∀ n ∈ b, n < M) :
    bits (a ∪ b) = bits a + bits b := by
  funext n
  by_cases hn : n ∈ a
  · have hn' : n ∉ b := fun h => (not_lt_of_ge (ha n hn)) (hb n h)
    simp [bits, hn, hn']
  · simp [bits, hn]

/-- Combine the packing for the chosen class `C` with the packing for all the
other maps, on supports strictly beyond the first set of positions. -/
private lemma assemble {F : T → X → Y} {G : X → Y} {C : T → Prop}
    [Fintype B] [Nonempty B] {b : B → Finset ℕ} (hbi : Function.Injective b)
    (hb : ∀ j n, n ∈ b j → N ≤ n) (U : B → X → Y)
    (hu : ∀ t, C t → Few m (fun j => U j + diff (F t - G) (bits (b j))))
    (hv : ∀ M, Packed (fun q : {t // ¬ C t} × B =>
      adjusted (F q.1.val) G (U q.2) (b q.2)) m M) :
    Packed F m N := by
  obtain ⟨M, hNM, hlt⟩ := fresh b N
  obtain ⟨A, iA, nA, a, W, hai, ha, hW⟩ := hv M
  let v (p : A × B) := a p.1 ∪ b p.2
  let w (p : A × B) := W p.1 + U p.2 (bits (a p.1)) -
    G (bits (a p.1) + bits (b p.2)) + G (bits (a p.1))
  refine ⟨A × B, inferInstance, inferInstance, v, w, joinInjective hai hbi ha hlt, ?_, ?_⟩
  · rintro ⟨i,j⟩ n hn
    exact (Finset.mem_union.mp hn).elim (fun h => hNM.trans (ha i n h)) (hb j n)
  · intro t
    have key : (fun p => w p + F t (bits (v p))) = fun p : A × B =>
        W p.1 + adjusted (F t) G (U p.2) (b p.2) (bits (a p.1)) := by
      funext ⟨i,j⟩
      dsimp only [w, v]
      rw [joinBits (ha i) (hlt j)]
      simp only [adjusted, diff, Pi.add_apply, Pi.sub_apply]
      abel
    rw [key]
    by_cases ht : C t
    · apply Few.byRows
      intro i
      apply (hu t ht).mono
      intro j k e
      exact congrArg (fun f : X → Y => W i + (F t (bits (a i)) + f (bits (a i)))) e
    · apply Few.byCols
      intro j
      exact hW (⟨t,ht⟩, j)

private def Stage (d m : ℕ) : Prop :=
  ∀ {Z T : Type} [AddCommGroup Z] [Fintype T] (F : T → X → Z),
    (∀ t, Bound d (F t)) → ∀ N, Packed F m N

/-- The inner induction is on the set of representatives, not the number of maps:
the family can grow when we pair the remaining maps with first-stage supports. -/
private lemma packTop (prev : Stage d m) (S : Finset (X → Y))
    (hS : ∀ R ∈ S, Bound (d + 1) R) :
    ∀ {T : Type} [Fintype T] (F : T → X → Y),
      (∀ t, Covers d S (F t)) → ∀ N, Packed F m N := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T _ F hc N
    refine packConst F ?_ m N
    intro t
    obtain ⟨R, hR, _⟩ := hc t
    exact (Finset.notMem_empty _ hR).elim
  | @insert G S _ ih =>
    intro T _ F hc N
    let C (t : T) := Bound d (F t - G)
    let K (t : {t // C t}) := kernel (F t.val - G) t.property
    have hK (t : {t // C t}) : Bound d (K t) := Bound.kernel t.property
    obtain ⟨B, iB, nB, b, U, hbi, hb, hU⟩ := prev K hK N
    refine assemble (C := C) (G := G) hbi hb (fun j => (U j).val) ?_ ?_
    · intro t ht
      exact (hU ⟨t, ht⟩).mono (fun j k e => congrArg Subtype.val e)
    · intro M
      have hS' : ∀ R ∈ S, Bound (d + 1) R :=
        fun R hR => hS R (Finset.mem_insert_of_mem hR)
      refine ih hS' _ ?_ M
      intro q
      exact (hc q.1.val).remove hS q.1.property (U q.2).property _

private lemma packStage (d m : ℕ) : Stage d m := by
  classical
  induction d with
  | zero =>
    intro Z T _ _ F hF N
    exact packConst F hF m N
  | succ d ih =>
    intro Z T _ _ F hF N
    refine packTop ih (Finset.univ.image F) ?_ F ?_ N
    · intro R hR
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
      exact hF t
    · intro t
      refine ⟨F t, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [sub_self]
      exact Bound.const d 0

/-- Reindex the shifts and labels by the finite set of supports. -/
private lemma packedValues [Fintype T] (F : T → X → Y) (hF : ∀ t, Bound d (F t)) (m : ℕ) :
    ∃ (V : Finset (Finset ℕ)) (_ : V.Nonempty) (L : ℕ) (p : T → V → Fin L)
      (W : V → Y), m * L ≤ V.card ∧
      ∀ (t : T) (u v : V), p t u = p t v →
        W u + F t (bits u.val) = W v + F t (bits v.val) := by
  obtain ⟨I, iI, nI, v, W, vi, _, hw⟩ := packStage d m F hF 0
  let V := Finset.univ.image v
  have hn : V.Nonempty := Finset.univ_nonempty.image v
  have hc : V.card = Fintype.card I := by
    rw [show V = Finset.univ.image v from rfl, Finset.card_image_of_injective _ vi,
      Finset.card_univ]
  have hinv (x : V) : ∃ i, v i = x.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, hi⟩
  choose r hr using hinv
  unfold Few at hw
  choose π hπ using hw
  refine ⟨V, hn, _, fun t x => π t (r x), fun x => W (r x), ?_, ?_⟩
  · rw [hc]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans (Nat.mul_div_le _ _)
  · intro t x y e
    simpa only [hr] using hπ t (r x) (r y) e

/-- Normalize the common shifts modulo the integer span of the evaluation vectors.
If two translated evaluations agree, the shifts differ by a difference of two
basis evaluations, so the same representative can be subtracted at both ends. -/
private lemma linearize {P : Type} [Fintype T] [Fintype I] [Nonempty I]
    (E : P → T → I → ℤ) (W : I → P → ℤ) {L : ℕ} (p : T → I → Fin L)
    (he : ∀ (a : P) (t : T) (u v : I), p t u = p t v →
      W u a + E a t u = W v a + E a t v) :
    ∃ A : I → T → I → ℤ, ∀ (a : P) (t : T) (u v : I), p t u = p t v →
      (∑ j : T, ∑ i : I, A u j i * E a j i) + E a t u =
      (∑ j : T, ∑ i : I, A v j i * E a j i) + E a t v := by
  classical
  let single (t : T) (x : I) (j : T) (i : I) : ℤ :=
    if i = x then if j = t then 1 else 0 else 0
  have unit (a : P) (t : T) (x : I) :
      (∑ j : T, ∑ i : I, single t x j i * E a j i) = E a t x := by
    simp [single, ite_mul]
  let R (x z : I) := ∃ w : T → I → ℤ, ∀ a : P,
    (∑ j : T, ∑ i : I, w j i * E a j i) = W x a - W z a
  have move (t : T) (x y : I) (h : p t x = p t y) (z : I) : R x z → R y z := by
    rintro ⟨w, hw⟩
    refine ⟨fun j i => w j i + single t x j i - single t y j i, fun a => ?_⟩
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw, unit]
    rw [sub_add_eq_add_sub, he a t x y h]
    abel
  let r (x : I) := Classical.epsilon (R x)
  have hr (x : I) : R x (r x) := by
    apply Classical.epsilon_spec
    refine ⟨x, fun _ _ => 0, fun a => ?_⟩
    simp
  unfold R at hr
  choose A hA using hr
  refine ⟨A, ?_⟩
  intro a t x y h
  have hR : R x = R y := funext fun z =>
    propext ⟨move t x y h z, move t y x h.symm z⟩
  have er : r x = r y := congrArg Classical.epsilon hR
  rw [hA x a, hA y a, er, sub_add_eq_add_sub, sub_add_eq_add_sub, he a t x y h]

end PackingAux

open PackingAux in
/-- A single collection of supports, labels and integer-linear shift recipes works
for every tuple of integer-valued maps of degree at most `d`. -/
theorem uniform (T : Type) [Fintype T] (d m : ℕ) :
    ∃ (V : Finset (Finset ℕ)) (_ : V.Nonempty) (L : ℕ) (p : T → V → Fin L)
      (W : V → T → V → ℤ), m * L ≤ V.card ∧
      ∀ (P : T → (ℕ → ℤ) → ℤ), (∀ t, Deg d (P t)) →
      ∀ (t : T) (u v : V), p t u = p t v →
        (∑ j : T, ∑ i : V, W u j i * P j (bits i.val)) + P t (bits u.val) =
        (∑ j : T, ∑ i : V, W v j i * P j (bits i.val)) + P t (bits v.val) := by
  let S := {P : T → (ℕ → ℤ) → ℤ // ∀ t, Deg d (P t)}
  let F (t : T) (x : X) (P : S) := P.val t x
  have hF (t : T) : Bound d (F t) := Bound.pi (fun P => P.property t)
  obtain ⟨V, hV, L, p, W, hc, hw⟩ := packedValues F hF m
  have : Nonempty V := Finset.nonempty_coe_sort.mpr hV
  let E (P : S) (t : T) (v : V) := P.val t (bits v.val)
  obtain ⟨A, hA⟩ := linearize E W p (fun P t u v h => congrFun (hw t u v h) P)
  exact ⟨V, hV, L, p, A, hc, fun P hP => hA ⟨P,hP⟩⟩

end Erdos172.Pack

/-!
# Definitions for a triangular grid

`Lab` holds a block of bits at each level. A choice at level `i` will be made
using block `i` of this label. Only earlier blocks may influence the coloring
being tested at this level.
-/

namespace Erdos172.Grid

abbrev Lab := ℕ → Finset ℕ

def Same {Y : Type} (i : ℕ) (a b : ℕ → Y) : Prop := ∀ k < i, a k = b k

def Low (d : ℕ) (g : Lab → ℤ) : Prop := ∀ (i : ℕ) (u : Lab),
    ∃ P : (ℕ → ℤ) → ℤ, Pack.Deg d P ∧
    ∀ v : Finset ℕ, g (Function.update u i v) = P (Pack.bits v)

/-- The translations used for compression preserve congruences that are fixed
on all continuations of a given prefix. -/
def Cong {Q : Type} (n : ℕ) (g : Q → Lab → ℤ) (W : Lab → ℤ) : Prop :=
  ∀ i ≤ n, ∀ u v : Lab, Same i u v → ∀ m : ℤ,
    (∀ (q : Q) (a b : Lab), Same i u a → Same i u b → m ∣ g q a - g q b) →
    m ∣ W u - W v

def scale {X : Type} (n : ℕ) (w : ℕ → X → ℕ) (t : ℕ → ℕ) (x : X) : ℤ :=
  ∏ l ∈ Finset.range n, (t l : ℤ) ^ w l x

end Erdos172.Grid

/-!
# Compression on a box of labels

Pack the last block first. Its integer translation is a linear combination of
*differences* within that block, so it preserves congruences on earlier prefixes.
Once the last block is fixed, each translated query is still of low degree in
all the other blocks and can be used in the inductive compression.
-/



namespace Erdos172.Grid
namespace CompressAux

open Function

variable {Q K : Type} {d n : ℕ} {V : Finset (Finset ℕ)}

private lemma low_const (d : ℕ) (c : ℤ) : Low d (fun _ ↦ c) :=
  fun _ _ ↦ ⟨fun _ ↦ c, (Pack.Deg.const c).mono (Nat.zero_le _), fun _ ↦ rfl⟩

private lemma low_add {f g : Lab → ℤ} (hf : Low d f) (hg : Low d g) :
    Low d (fun u ↦ f u + g u) := by
  intro i u
  obtain ⟨P, hP, eP⟩ := hf i u
  obtain ⟨R, hR, eR⟩ := hg i u
  exact ⟨_, hP.add hR, fun v ↦ congrArg₂ (· + ·) (eP v) (eR v)⟩

private lemma low_mul (c : ℤ) {f : Lab → ℤ} (hf : Low d f) :
    Low d (fun u ↦ c * f u) := by
  intro i u
  obtain ⟨P, hP, eP⟩ := hf i u
  refine ⟨_, hP.mul (Pack.Deg.const c), ?_⟩
  intro v
  simp only [eP, mul_comm c]

private lemma low_sub {f g : Lab → ℤ} (hf : Low d f) (hg : Low d g) :
    Low d (fun u ↦ f u - g u) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using low_add hf (low_mul (-1) hg)

private lemma low_sum {I : Type} [Fintype I] {f : I → Lab → ℤ} (hf : ∀ j, Low d (f j)) :
    Low d (fun u ↦ ∑ j, f j u) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact low_const d 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact low_add (hf j) ih

private lemma low_fix {f : Lab → ℤ} (hf : Low d f) (n : ℕ) (v : Finset ℕ) :
    Low d (fun u ↦ f (update u n v)) := by
  intro i u
  by_cases h : i = n
  · subst i
    simp only [update_idem]
    exact low_const d (f (update u n v)) n u
  · obtain ⟨P, hP, eP⟩ := hf i (update u n v)
    refine ⟨P, hP, ?_⟩
    intro w
    simp only [update_comm h, eP]

private lemma same_update {i : ℕ} {u v : Lab} (h : Same i u v) (hi : i ≤ n) (x : Finset ℕ) :
    Same i u (update v n x) := by
  intro k hk
  rw [update_of_ne (ne_of_lt (hk.trans_le hi)), h k hk]

/-- Apply a congruence to two continuations of the given prefix. -/
private lemma cong_from {g : Q → Lab → ℤ} {W : Lab → ℤ} (hW : Cong n g W)
    {i : ℕ} (hi : i ≤ n) {u a b : Lab} (ha : Same i u a) (hb : Same i u b) (m : ℤ)
    (hm : ∀ q x y, Same i u x → Same i u y → m ∣ g q x - g q y) : m ∣ W a - W b :=
  hW i hi a b (fun k hk ↦ (ha k hk).symm.trans (hb k hk)) m
    (fun q x y hx hy ↦ hm q x y (fun k hk ↦ (ha k hk).trans (hx k hk))
      (fun k hk ↦ (ha k hk).trans (hy k hk)))

/-- The enlarged queries for the induction, indexed by the fixed last block. -/
private def query (n : ℕ) (R : Lab → ℤ) (g : Q → Lab → ℤ) (p : Q × V) (u : Lab) :=
  R (update u n p.2.val) + g p.1 (update u n p.2.val)

private lemma combine_cong {R W : Lab → ℤ} {g : Q → Lab → ℤ} (hR : Cong n g R)
    (hW : Cong n (query (V := V) n R g) W) :
    Cong n g (fun u ↦ W (update u n ∅) + R u) := by
  intro i hi u v huv m hm
  rw [add_sub_add_comm]
  have hu : Same i u u := fun _ _ ↦ rfl
  refine dvd_add (cong_from hW hi (same_update hu hi ∅) (same_update huv hi ∅) m ?_)
    (hR i hi u v huv m hm)
  intro p a b ha hb
  have ha' := same_update ha hi p.2.val
  have hb' := same_update hb hi p.2.val
  unfold query
  rw [add_sub_add_comm]
  exact dvd_add (cong_from hR hi ha' hb' m hm) (hm p.1 _ _ ha' hb')

/-- At prefix length `n+1`, changing block `n` would no longer preserve the
prefix. Ignore the unused tail instead, which leaves every box value unchanged. -/
private lemma trim_cong {g : Q → Lab → ℤ} {W : Lab → ℤ} (hW : Cong n g W) :
    ∃ Z : Lab → ℤ, Cong (n+1) g Z ∧ ∀ u : Lab, (∀ k ≥ n+1, u k = ∅) → Z u = W u := by
  let trim (u : Lab) : Lab := fun k ↦ if k < n+1 then u k else ∅
  refine ⟨fun u ↦ W (trim u), ?_, ?_⟩
  · intro i hi u v huv m hm
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · refine cong_from hW (Nat.le_of_lt_succ hi) ?_ ?_ m hm
      · intro k hk
        simp only [trim, if_pos (hk.trans hi)]
      · intro k hk
        simp only [trim, if_pos (hk.trans hi), huv k hk]
    · have he : trim u = trim v := by
        funext k
        by_cases h : k < n+1
        · simp only [trim, if_pos h, huv k h]
        · simp only [trim, if_neg h]
      simp only [he, sub_self, dvd_zero]
  · intro u hu
    apply congrArg W
    funext k
    by_cases h : k < n+1
    · simp only [trim, if_pos h]
    · simp only [trim, if_neg h, hu k (le_of_not_gt h)]

/-- Arbitrary colors of the packed values are encoded by one table with `l`
slots per query. Off the support set, the decoded function is immaterial. -/
private lemma tables [Fintype Q] (K : Type) [Fintype K] [Nonempty K] {l : ℕ}
    (p : Q → V → Fin l) :
    ∃ M : Finset (Finset ℕ → Q → K),
      M.card ≤ (Fintype.card K + 1) ^ ((Fintype.card Q + 1) * l) ∧
      ∀ F : Q → Finset ℕ → K, (∀ q (x y : V), p q x = p q y → F q x.val = F q y.val) →
        ∃ h ∈ M, ∀ v ∈ V, ∀ q, F q v = h v q := by
  classical
  let k₀ : K := Classical.choice inferInstance
  let read (t : Q → Fin l → K) (v : Finset ℕ) (q : Q) : K :=
    if hv : v ∈ V then t q (p q ⟨v, hv⟩) else k₀
  refine ⟨Finset.univ.image read, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      ← pow_mul, Nat.mul_comm l]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right l (Nat.le_succ _)))
  · intro F hF
    let t (q : Q) := extend (p q) (fun x ↦ F q x.val) (fun _ ↦ k₀)
    refine ⟨read t, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    intro v hv q
    have hf : FactorsThrough (fun x : V ↦ F q x.val) (p q) := hF q
    simp only [read, dif_pos hv]
    exact (hf.extend_apply (fun _ ↦ k₀) ⟨v, hv⟩).symm

/-- Absorb the choice of a projection into the larger exponent. -/
private lemma projected_card {a b l v : ℕ} (hb : 2 ≤ b) (hl : 0 < l) (ha : a ≤ b ^ l) :
    v * a ≤ b ^ ((v + 1) * l) := by
  rw [Nat.add_mul, one_mul, pow_add]
  refine Nat.mul_le_mul ?_ ha
  calc
    v ≤ 2 ^ v := Nat.lt_two_pow_self.le
    _ ≤ b ^ v := Nat.pow_le_pow_left hb _
    _ ≤ b ^ (v * l) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hl)

section Recipe

variable [Fintype Q]

private def linear (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) (x : V) (u : Lab) : ℤ :=
  ∑ q : Q, ∑ y : V, A x q y * (g q (update u n y.val) - g q (update u n ∅))

private def shift (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) (u : Lab) : ℤ :=
  if h : u n ∈ V then linear n A g ⟨u n, h⟩ u else 0

private lemma shift_eval (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) (u : Lab) (x : V) :
    shift n A g (update u n x.val) = linear n A g x u := by
  simp only [shift, update_self, dif_pos x.property, linear, update_idem]

private lemma shift_cong (n : ℕ) (A : V → Q → V → ℤ) (g : Q → Lab → ℤ) :
    Cong n g (shift n A g) := by
  intro i hi u v huv m hm
  have hdiv (w : Lab) (hw : Same i u w) : m ∣ shift n A g w := by
    unfold shift
    split
    · apply Finset.dvd_sum
      intro q _
      apply Finset.dvd_sum
      intro y _
      exact dvd_mul_of_dvd_right (hm q _ _ (same_update hw hi y.val) (same_update hw hi ∅)) _
    · exact dvd_zero _
  exact dvd_sub (hdiv u (fun _ _ ↦ rfl)) (hdiv v huv)

private lemma query_low (n : ℕ) (A : V → Q → V → ℤ) {g : Q → Lab → ℤ}
    (hg : ∀ q, Low d (g q)) (p : Q × V) : Low d (query n (shift n A g) g p) := by
  unfold query
  simp only [shift_eval, linear]
  apply low_add _ (low_fix (hg p.1) _ _)
  apply low_sum
  intro q
  apply low_sum
  intro y
  exact low_mul _ (low_sub (low_fix (hg q) _ _) (low_fix (hg q) _ _))

end Recipe

/-- Compress one block for every setting of all the other blocks. -/
private lemma last_block (n d m : ℕ) (Q K : Type) [Fintype Q] [Fintype K] [Nonempty K] :
    ∃ (V : Finset (Finset ℕ)) (M : Finset (Finset ℕ → Q → K)) (L : ℕ),
      V.Nonempty ∧ 0 < L ∧ m * L ≤ V.card ∧ M.card ≤ (Fintype.card K + 1) ^ L ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ R : Lab → ℤ, Cong n g R ∧ (∀ p : Q × V, Low d (query n R g p)) ∧
          ∀ (u : Lab) (f : ℤ → K), ∃ h ∈ M, ∀ v ∈ V,
            ∀ q, f (R (update u n v) + g q (update u n v)) = h v q := by
  classical
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · -- With no queries the packing theorem need not supply any slots.
    refine ⟨(Finset.range m).powerset, {fun _ q ↦ isEmptyElim q}, 1, ⟨∅, by simp⟩,
      zero_lt_one, ?_, ?_, ?_⟩
    · rw [mul_one, Finset.card_powerset, Finset.card_range]
      exact Nat.lt_two_pow_self.le
    · simp
    · intro g _
      refine ⟨fun _ ↦ 0, ?_, fun p ↦ isEmptyElim p.1, ?_⟩
      · intro i hi u v huv a ha
        simp
      · exact fun _ _ ↦ ⟨_, Finset.mem_singleton_self _, fun _ _ q ↦ isEmptyElim q⟩
  obtain ⟨V, hV, l, p, A, hc, hpack⟩ := Pack.uniform Q d (m * (Fintype.card Q + 1))
  have hl : 0 < l := by
    obtain ⟨x, hx⟩ := hV
    exact (p (Classical.choice hQ) ⟨x, hx⟩).pos
  obtain ⟨M, hM, htab⟩ := tables K p
  refine ⟨V, M, (Fintype.card Q + 1) * l, hV, Nat.mul_pos (Nat.succ_pos _) hl,
    by rwa [← Nat.mul_assoc], hM, ?_⟩
  intro g hg
  refine ⟨shift n A g, shift_cong n A g, query_low n A hg, ?_⟩
  intro u f
  refine htab (fun q v ↦ f (shift n A g (update u n v) + g q (update u n v))) ?_
  -- Center at the empty block before applying the uniform linear recipe.
  choose P hP eP using fun q ↦ low_sub (hg q) (low_const d (g q (update u n ∅))) n u
  intro q x y h
  apply congrArg f
  rw [shift_eval, shift_eval]
  simpa only [← eP, ← add_sub_assoc, sub_left_inj, linear] using hpack P hP q x y h

/-- Keep the unused blocks empty. In particular, erasing the new block of an
extended label recovers a point in the old box. -/
private lemma build (n d m : ℕ) (Q K : Type) [Fintype Q] [Fintype K] [Nonempty K] :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (B : ℕ → Finset (Finset ℕ))
      (M : ℕ → Finset (Finset ℕ → Q → K)) (L : ℕ → ℕ),
      (∀ u ∈ box, ∀ k ≥ n, u k = ∅) ∧
      (∀ i < n, (B i).Nonempty ∧ 0 < L i ∧ m * L i ≤ (B i).card ∧
        (M i).card ≤ (Fintype.card K + 1) ^ (L i)) ∧
      (∀ u ∈ box, ∀ i < n, u i ∈ B i ∧ ∀ v ∈ B i, update u i v ∈ box) ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ W : Lab → ℤ, Cong n g W ∧
        ∀ u ∈ box, ∀ i < n, ∀ f : ℤ → K, ∃ h ∈ M i, ∀ v ∈ B i,
          ∀ q, f (W (update u i v) + g q (update u i v)) = h v q := by
  classical
  induction n generalizing m Q with
  | zero =>
    refine ⟨{fun _ ↦ ∅}, ⟨_, Finset.mem_singleton_self _⟩, fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ 0,
      ?_, ?_, ?_, ?_⟩
    · intro u hu k _
      rw [Finset.mem_singleton.mp hu]
    · exact fun i hi ↦ (Nat.not_lt_zero i hi).elim
    · exact fun _ _ i hi ↦ (Nat.not_lt_zero i hi).elim
    · intro g _
      refine ⟨fun _ ↦ 0, ?_, fun _ _ i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      intro i hi u v huv a ha
      simp
  | succ n ih =>
    obtain ⟨V, H, l, hV, hl, hc, hH, hlast⟩ := last_block n d m Q K
    obtain ⟨box, hbox, B, M, L, htail, hsize, hclosed, hold⟩ :=
      ih (m * (V.card + 1)) (Q × V)
    let box' := (box ×ˢ V).image (fun p ↦ update p.1 n p.2)
    let B' := update B n V
    let L' := update (fun i ↦ (V.card + 1) * L i) n l
    -- A table for an earlier block is projected at a single last-block value.
    let M' := update (fun i ↦ ((Finset.univ : Finset V) ×ˢ M i).image
      (fun z v q ↦ z.2 v (q, z.1))) n H
    have extend_box (u : Lab) (hu : u ∈ box) (x : Finset ℕ) (hx : x ∈ V) :
        update u n x ∈ box' :=
      Finset.mem_image.mpr ⟨(u, x), Finset.mem_product.mpr ⟨hu, hx⟩, rfl⟩
    have unpack {u : Lab} (hu : u ∈ box') : ∃ a ∈ box, ∃ x ∈ V, update a n x = u := by
      obtain ⟨⟨a, x⟩, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨ha, hx⟩ := Finset.mem_product.mp hp
      exact ⟨a, ha, x, hx, rfl⟩
    have htail' (u : Lab) (hu : u ∈ box') : ∀ k ≥ n+1, u k = ∅ := by
      obtain ⟨a, ha, x, hx, rfl⟩ := unpack hu
      intro k hk
      have hnk := Nat.lt_of_succ_le hk
      rw [update_of_ne hnk.ne', htail a ha k hnk.le]
    refine ⟨box', (hbox.product hV).image _, B', M', L', htail', ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨hB, hL, hcard, hM⟩ := hsize i hi
        simp only [B', M', L', update_of_ne hi.ne]
        refine ⟨hB, Nat.mul_pos (Nat.succ_pos _) hL, by rwa [← Nat.mul_assoc],
          Finset.card_image_le.trans ?_⟩
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe]
        exact projected_card (Nat.succ_le_succ (Fintype.card_pos (α := K))) hL hM
      · simp only [B', M', L', update_self]
        exact ⟨hV, hl, hc, hH⟩
    · intro u hu i hi
      obtain ⟨a, ha, x, hx, rfl⟩ := unpack hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨hai, hup⟩ := hclosed a ha i hi
        simp only [B', update_of_ne hi.ne]
        refine ⟨hai, ?_⟩
        intro v hv
        rw [update_comm hi.ne']
        exact extend_box _ (hup v hv) x hx
      · simp only [B', update_self, update_idem]
        exact ⟨hx, extend_box a ha⟩
    · intro g hg
      obtain ⟨R, hR, hlow, hnew⟩ := hlast g hg
      obtain ⟨U, hU, htest⟩ := hold (query n R g) hlow
      obtain ⟨W, hW, he⟩ := trim_cong (combine_cong hR hU)
      have eval (a : Lab) (ha : a ∈ box) (x : Finset ℕ) (hx : x ∈ V) (q : Q) :
          W (update a n x) + g q (update a n x) =
            U a + (R (update a n x) + g q (update a n x)) := by
        have hz : update a n ∅ = a := update_eq_self_iff.mpr (htail a ha n le_rfl).symm
        rw [he _ (htail' _ (extend_box a ha x hx))]
        simp only [update_idem, hz, add_assoc]
      refine ⟨W, hW, ?_⟩
      intro u hu i hi f
      obtain ⟨a, ha, x, hx, rfl⟩ := unpack hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨h, hm, ht⟩ := htest a ha i hi f
        let y : V := ⟨x, hx⟩
        simp only [B', M', update_of_ne hi.ne]
        refine ⟨fun v q ↦ h v (q, y), Finset.mem_image.mpr
          ⟨(y, h), Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩, ?_⟩
        intro v hv q
        rw [update_comm hi.ne', eval _ ((hclosed a ha i hi).2 v hv) x hx]
        exact ht v hv (q, y)
      · -- The earlier translation is constant along the last block.
        obtain ⟨h, hm, ht⟩ := hnew a (fun z ↦ f (U a + z))
        simp only [B', M', update_self, update_idem]
        refine ⟨h, hm, ?_⟩
        intro v hv q
        rw [eval a ha v hv]
        exact ht v hv q

end CompressAux

/-- Compress every block of a box simultaneously by a common, congruence-preserving
translation. The finite menus are chosen before the queries and colors. -/
theorem compress (n d m : ℕ) (Q K : Type) [Fintype Q] [Fintype K] [Nonempty K] :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (B : ℕ → Finset (Finset ℕ))
      (M : ℕ → Finset (Finset ℕ → Q → K)) (L : ℕ → ℕ),
      (∀ i < n, (B i).Nonempty ∧ 0 < L i ∧ m * L i ≤ (B i).card ∧
        (M i).card ≤ (Fintype.card K + 1) ^ (L i)) ∧
      (∀ u ∈ box, ∀ i < n, u i ∈ B i ∧ ∀ v ∈ B i, Function.update u i v ∈ box) ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ W : Lab → ℤ, Cong n g W ∧
        ∀ u ∈ box, ∀ i < n, ∀ f : ℤ → K, ∃ h ∈ M i, ∀ v ∈ B i,
          ∀ q, f (W (Function.update u i v) + g q (Function.update u i v)) = h v q := by
  obtain ⟨box, hbox, B, M, L, -, hrest⟩ := CompressAux.build n d m Q K
  exact ⟨box, hbox, B, M, L, hrest⟩

end Erdos172.Grid

/-!
# Simultaneous selection by exponential potentials

Sum over all functions on the finite set of coordinates. For each test, its
potential factors over the coordinates and has average at most one. Hence one
function controls the sum of the potentials of all tests.
-/

namespace Erdos172.Grid

namespace SelectAux

variable {E : Type} [Fintype E]

open scoped Classical in
/-- When `old` holds, at least one choice saves at least `1/2` in the sum of
`exp (-hit)`. This pays for the factor `exp r` charged in that case. -/
private lemma coordinate (r : ℝ) (hr : r * Fintype.card E = 1 / 2)
    (old : Prop) (test : E → Prop) (h : old → ∃ e, test e) :
    (∑ e, Real.exp (r * (if old then 1 else 0) - (if test e then 1 else 0))) ≤
      (Fintype.card E : ℝ) := by
  let z := r * (if old then 1 else 0)
  let f (e : E) := Real.exp (-(if test e then 1 else 0))
  have hf (e : E) : 0 ≤ 1 - f e := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    split <;> norm_num
  have hsave : z * Fintype.card E ≤ ∑ e, (1 - f e) := by
    by_cases ho : old
    · obtain ⟨e, he⟩ := h ho
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ 1 - f i)
        (fun i _ ↦ hf i) (Finset.mem_univ e))
      simp only [z, if_pos ho, mul_one, hr, f, if_pos he, Real.exp_neg]
      have htwo : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hi := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr htwo
      linarith
    · simp only [z, if_neg ho, mul_zero, zero_mul]
      exact Finset.sum_nonneg fun e _ ↦ hf e
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hsave
  have hsum : ∑ e, f e ≤ Real.exp (-z) * Fintype.card E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg z)
      (Nat.cast_nonneg (Fintype.card E)))
    rw [sub_mul, one_mul]
    linarith only [hsave]
  simp only [sub_eq_add_neg, Real.exp_add, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg z)).trans ?_
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Factor the sum of each potential over the space of choices, then average
its sum over the tests. -/
private lemma simultaneous [Nonempty E] {I T : Type} [Fintype I] (A : Finset T)
    (d : T → I → E → ℝ)
    (hd : ∀ a ∈ A, ∀ i, ∑ e, Real.exp (d a i e) ≤ (Fintype.card E : ℝ)) :
    ∃ p : I → E, ∀ a ∈ A, Real.exp (∑ i, d a i (p i)) ≤ (A.card : ℝ) := by
  classical
  let w (a : T) (p : I → E) := Real.exp (∑ i, d a i (p i))
  have hw (a : T) (ha : a ∈ A) : ∑ p, w a p ≤ ∑ _ : I → E, (1 : ℝ) := by
    calc
      ∑ p, w a p = ∏ i, ∑ e, Real.exp (d a i e) := by
        simp only [w, Real.exp_sum]
        exact (Fintype.prod_sum (fun (i : I) (e : E) ↦ Real.exp (d a i e))).symm
      _ ≤ ∏ _ : I, (Fintype.card E : ℝ) :=
        Finset.prod_le_prod (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
          (fun i _ ↦ hd a ha i)
      _ = ∑ _ : I → E, (1 : ℝ) := by simp
  have htotal : (∑ p, ∑ a ∈ A, w a p) ≤ ∑ _ : I → E, (A.card : ℝ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hw).trans ?_
    simp [mul_comm]
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htotal
  refine ⟨p, fun a ha ↦ ?_⟩
  exact (Finset.single_le_sum (f := fun u ↦ w u p) (fun _ _ ↦ Real.exp_nonneg _) ha).trans hp

/-- A linear lower bound on the number of coordinates suffices to absorb the
exponential bound on the number of tests. -/
private lemma growth (b : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, ∀ L N : ℕ, m * L ≤ N → (b : ℝ) ^ L ≤ Real.exp (c * N) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((b : ℝ) / c)
  have hb : (b : ℝ) ≤ Real.exp (c * m) := by
    refine ((div_le_iff₀' hc).mp hm).trans ?_
    linarith [Real.add_one_le_exp (c * m)]
  refine ⟨m, fun L N hN ↦ ?_⟩
  calc
    (b : ℝ) ^ L ≤ Real.exp (c * m) ^ L := pow_le_pow_left₀ (by positivity) hb _
    _ = Real.exp (c * ((m : ℝ) * L)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (c * N) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hc.le)

end SelectAux

open scoped Classical in
/-- Universal derandomization on a small family of tests. -/
theorem select (E : Type) [Fintype E] [Nonempty E] (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ {Y T : Type} (V : Finset Y) (A : Finset T) (L : ℕ),
      0 < L → m * L ≤ V.card → A.card ≤ b ^ L →
      ∀ (old : T → Y → Prop) (test : T → Y → E → Prop)
        (_ : ∀ a ∈ A, ∀ y ∈ V, old a y → ∃ e, test a y e),
      ∃ P : Y → E, ∀ a ∈ A,
        (∑ y ∈ V, if old a y then (1:ℝ) else 0) ≤
          2 * (Fintype.card E : ℝ) * (∑ y ∈ V, if test a y (P y) then (1:ℝ) else 0) +
          ε * (V.card : ℝ) := by
  have hq : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let r := (2 * (Fintype.card E : ℝ))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hcoef : r * (2 * Fintype.card E) = 1 := inv_mul_cancel₀ (by positivity)
  have hrq : r * Fintype.card E = 1 / 2 := by linarith only [hcoef]
  obtain ⟨m, hm⟩ := SelectAux.growth b (mul_pos hr hε)
  refine ⟨m, ?_⟩
  intro Y T V A L _ hV hA old test htest
  let d (a : T) (y : Y) (e : E) :=
    r * (if old a y then 1 else 0) - (if test a y e then 1 else 0)
  obtain ⟨p, hp⟩ := SelectAux.simultaneous A (fun a (y : V) ↦ d a y)
    (fun a ha y ↦ SelectAux.coordinate r hrq (old a y) (test a y) (htest a ha y y.property))
  let P := Function.extend Subtype.val p (fun _ : Y ↦ Classical.arbitrary E)
  have hP (y : V) : P y = p y := Subtype.val_injective.extend_apply _ _ y
  refine ⟨P, fun a ha ↦ ?_⟩
  have h : (∑ y ∈ V, d a y (P y)) ≤ r * ε * V.card := by
    rw [← Finset.sum_coe_sort V (fun y ↦ d a y (P y))]
    simp_rw [hP]
    have hcard : (A.card : ℝ) ≤ (b : ℝ) ^ L := by exact_mod_cast hA
    exact Real.exp_le_exp.mp ((hp a ha).trans (hcard.trans (hm L _ hV)))
  simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [mul_add, ← mul_assoc, hcoef, one_mul, ← mul_assoc]
  exact sub_le_iff_le_add'.mp h

end Erdos172.Grid

/-!
# Routing the choices through the blocks of bits

The compression means that all possible color tables, with only one block
varying, can be treated by a single selection of options on that block.
At each step the loss in the fraction of surviving label strings is controlled
by averaging over a free block, using the permutation which exchanges it
with a new copy of itself.
-/

namespace Erdos172.Grid
open Finset Function

lemma Same.mono {Y : Type} {a b : ℕ → Y} {i j : ℕ} (h : Same i a b) (hji : j ≤ i) :
    Same j a b := fun k hk ↦ h k (lt_of_lt_of_le hk hji)

lemma Same.update (i : ℕ) {Y : Type} (u : ℕ → Y) (v : Y) :
    Same i u (Function.update u i v) := fun _ hk ↦ (update_of_ne hk.ne _ _).symm

namespace RouteAux

variable {E Q K : Type} [Fintype E] [Nonempty E] [Fintype K] [Nonempty K]
variable (T : ℕ → (ℕ → E) → (Q → K) → Prop)

private def Good (i : ℕ) (r : ℕ → E) (F : ℕ → Q → K) := ∀ j < i, T j r (F j)

omit [Fintype E] [Nonempty E] [Fintype K] [Nonempty K] in
private lemma good_congr {n : ℕ}
    (hloc : ∀ i < n, ∀ r s, Same (i+1) r s → ∀ f, T i r f ↔ T i s f)
    {i : ℕ} (hi : i ≤ n) {r s : ℕ → E} {F G : ℕ → Q → K}
    (hr : Same i r s) (hF : Same i F G) : Good T i r F ↔ Good T i s G := by
  unfold Good
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by
    rw [hF j hj, hloc _ (hj.trans_le hi) _ _ (hr.mono hj)]

open scoped Classical in
private lemma selectLevels {n : ℕ}
    (hloc : ∀ i < n, ∀ r s, Same (i+1) r s → ∀ f, T i r f ↔ T i s f)
    (hext : ∀ i < n, ∀ r f, ∃ e, T i (Function.update r i e) f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ i < n, ∀ (B : Finset (Finset ℕ)) (M : Finset (Finset ℕ → Q → K)) (L : ℕ),
      0 < L → m * L ≤ B.card → M.card ≤ (Fintype.card K + 1) ^ L →
      ∃ P : Finset ℕ → E, ∀ (r : ℕ → E) (F : ℕ → Finset ℕ → Q → K),
        (∀ j, F j ∈ M) →
        (∑ v ∈ B, if Good T i r (fun j ↦ F j v) then (1:ℝ) else 0) ≤
          2 * (Fintype.card E : ℝ) * (∑ v ∈ B,
            if Good T (i+1) (Function.update r i (P v)) (fun j ↦ F j v) then (1:ℝ) else 0) +
          ε * (B.card : ℝ) := by
  let b := (Fintype.card E * (Fintype.card K + 1)) ^ n
  obtain ⟨m, h⟩ := Grid.select E b hε
  refine ⟨m, ?_⟩
  intro i hi B M L hL hm hc
  let Codes := Fin n → E × (Finset ℕ → Q → K)
  let A : Finset Codes := Fintype.piFinset fun _ ↦ univ ×ˢ M
  have hA : A.card ≤ b ^ L := by
    unfold A Codes
    rw [Fintype.card_piFinset]
    simp only [card_product, card_univ, prod_const, Fintype.card_fin]
    unfold b
    rw [pow_right_comm, mul_pow (Fintype.card E) (_+1) L]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_self_pow hL.ne' _) hc) _
  let R (a : Codes) (k : ℕ) := if h : k < n then (a ⟨k,h⟩).1 else Classical.arbitrary E
  let C (a : Codes) (v : Finset ℕ) (k : ℕ) :=
    if h : k < n then (a ⟨k,h⟩).2 v else Classical.arbitrary (Q → K)
  let old (a : Codes) (v : Finset ℕ) := Good T i (R a) (C a v)
  let test (a : Codes) (v : Finset ℕ) (e : E) :=
    Good T (i+1) (Function.update (R a) i e) (C a v)
  obtain ⟨P,hP⟩ := h B A L hL hm hA old test (by
    intro a _ y _ hg
    obtain ⟨e,he⟩ := hext i hi (R a) (C a y i)
    refine ⟨e, fun j hj ↦ ?_⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hj'
    · exact he
    · exact (hloc j (hj'.trans hi) _ _ ((Same.update i (R a) e).mono hj') _).mp (hg j hj'))
  refine ⟨P, fun r F hF ↦ ?_⟩
  let a : Codes := fun j ↦ (r j, F j)
  have mem : a ∈ A := Fintype.mem_piFinset.mpr fun j ↦ mem_product.mpr ⟨mem_univ _, hF j⟩
  have hr : Same n r (R a) := by intro j hj; simp [R, hj, a]
  have hf (v : Finset ℕ) : Same n (fun k ↦ F k v) (C a v) := by intro j hj; simp [C, hj, a]
  have hr' (v : Finset ℕ) : Same n (Function.update r i (P v))
      (Function.update (R a) i (P v)) := by
    intro j hj; by_cases e : j = i
    · simp [e]
    · simp [update_of_ne e, hr _ hj]
  have ho (v : Finset ℕ) : Good T i r (fun j ↦ F j v) ↔ old a v :=
    good_congr T hloc hi.le (hr.mono hi.le) ((hf v).mono hi.le)
  have hn (v : Finset ℕ) : Good T (i+1) (Function.update r i (P v)) (fun j ↦ F j v) ↔
      test a v (P v) := good_congr T hloc hi ((hr' v).mono hi) ((hf v).mono hi)
  simpa only [ho, hn] using hP a mem

private lemma updateSum (box : Finset Lab) (i : ℕ) (B : Finset (Finset ℕ))
    (hb : ∀ u ∈ box, u i ∈ B ∧ ∀ v ∈ B, Function.update u i v ∈ box) (f : Lab → ℝ) :
    (∑ u ∈ box, ∑ v ∈ B, f (Function.update u i v)) = (∑ u ∈ box, f u) * B.card := by
  let swap : Lab × Finset ℕ → Lab × Finset ℕ := fun ⟨u,v⟩ ↦ (Function.update u i v,u i)
  have invol : Function.Involutive swap := by
    rintro ⟨u,v⟩; simp [swap]
  have mp (a) (ha : a ∈ box ×ˢ B) : swap a ∈ box ×ˢ B := by
    obtain ⟨hu,hv⟩ := mem_product.mp ha
    exact mem_product.mpr ⟨(hb _ hu).2 _ hv,(hb _ hu).1⟩
  calc
    _ = ∑ a ∈ box ×ˢ B, f (swap a).1 := by rw [sum_product]
    _ = ∑ a ∈ box ×ˢ B, f a.1 := sum_bij (fun a _ ↦ swap a) mp
      (fun _ _ _ _ h ↦ invol.injective h) (fun a ha ↦ ⟨_,mp a ha,invol a⟩) (fun _ _ ↦ rfl)
    _ = _ := by simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum, mul_comm _ (B.card:ℝ)]

private lemma stepSum {box : Finset Lab} {i : ℕ} {B : Finset (Finset ℕ)} (hB : B.Nonempty)
    (hb : ∀ u ∈ box, u i ∈ B ∧ ∀ v ∈ B, Function.update u i v ∈ box)
    {I J : Lab → ℝ} {a ε : ℝ}
    (h : ∀ u ∈ box, (∑ v ∈ B, I (Function.update u i v)) ≤
      a * (∑ v ∈ B, J (Function.update u i v)) + ε * B.card) :
    (∑ u ∈ box, I u) ≤ a * (∑ u ∈ box, J u) + ε * box.card := by
  have ht := Finset.sum_le_sum h
  rw [updateSum box i B hb, sum_add_distrib, ← mul_sum, updateSum box i B hb, sum_const,
    nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < B.card by exact_mod_cast hB.card_pos)
  linarith

open scoped Classical in
private lemma survive {box : Finset Lab} (hbox : box.Nonempty) {n : ℕ}
    (I : ℕ → Lab → Prop) (h0 : ∀ u, I 0 u) (a : ℝ) (ha : 1 ≤ a)
    (h : ∀ i < n, (∑ u ∈ box, if I i u then (1:ℝ) else 0) ≤
      a * (∑ u ∈ box, if I (i+1) u then (1:ℝ) else 0) + (2*a)⁻¹ ^ (n+1) * box.card) :
    ∃ u ∈ box, I n u := by
  have ha' : 0 < a := by linarith
  let b := (2*a)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc : (0:ℝ) < box.card := by exact_mod_cast hbox.card_pos
  have bound (i : ℕ) (hi : i ≤ n) : b ^ i * box.card ≤
      ∑ u ∈ box, if I i u then (1:ℝ) else 0 := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have ht := le_trans (ih (by omega)) (h i hi)
      have hε : b ^ (n+1) * box.card ≤ b^(i+1) * box.card :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb.le hb' (by omega)) hc.le
      have hab : 2*a*(b^(i+1) * box.card) = b^i * box.card := by
        rw [pow_succ]; dsimp [b]; field_simp
      apply le_of_mul_le_mul_left _ ha'
      change _ ≤ _ + b^(n+1) * _ at ht
      have hab' : b^(i+1) * box.card ≤ a * (b^(i+1) * box.card) := le_mul_of_one_le_left (by positivity) ha
      linarith
  by_contra! hbad
  have hsum : (∑ u ∈ box, if I n u then (1:ℝ) else 0) = 0 :=
    sum_eq_zero (fun u hu ↦ if_neg (hbad u hu))
  exact (not_lt.mpr ((bound n le_rfl).trans hsum.le)) (by positivity)

end RouteAux

open RouteAux in
theorem route (n d : ℕ) (E Q K : Type) [Fintype E] [Nonempty E] [Fintype Q]
    [Fintype K] [Nonempty K] (T : ℕ → (ℕ → E) → (Q → K) → Prop)
    (hloc : ∀ i < n, ∀ r s, Same (i+1) r s → ∀ f, T i r f ↔ T i s f)
    (hext : ∀ i < n, ∀ r f, ∃ e, T i (Function.update r i e) f) :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (plan : Lab → ℕ → E),
      (∀ u v i, u i = v i → plan u i = plan v i) ∧
      ∀ g : Q → Lab → ℤ, (∀ q, Low d (g q)) →
        ∃ W : Lab → ℤ, Cong n g W ∧
        ∀ f : ℕ → Lab → ℤ → K, (∀ i < n, ∀ u v, Same i u v → f i u = f i v) →
          ∃ u ∈ box, ∀ i < n, T i (plan u) (fun q ↦ f i u (W u + g q u)) := by
  classical
  let a := 2 * (Fintype.card E : ℝ)
  have ha : 1 ≤ a := by
    have : (1:ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
    dsimp [a]; linarith
  let ε := (2*a)⁻¹ ^ (n+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨m,hm⟩ := selectLevels T hloc hext ε hε
  obtain ⟨box,hbox,B,M,L,hB,hboxB,hpack⟩ := compress n d m Q K
  choose! P hP using fun i (hi : i < n) ↦
    hm i hi (B i) (M i) (L i) (hB i hi).2.1 (hB i hi).2.2.1 (hB i hi).2.2.2
  let plan (u : Lab) (i : ℕ) := P i (u i)
  refine ⟨box,hbox,plan,fun u v i h ↦ congrArg (P i) h, fun g hg ↦ ?_⟩
  obtain ⟨W,hW,hcomp⟩ := hpack g hg
  refine ⟨W,hW,fun f hf ↦ ?_⟩
  let table (u : Lab) (j : ℕ) (q : Q) := f j u (W u + g q u)
  let I (i : ℕ) (u : Lab) := Good T i (plan u) (table u)
  refine survive (n := n) hbox I (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim) a ha ?_
  intro i hi
  refine stepSum (hB i hi).1 (fun u hu ↦ hboxB u hu i hi) (fun u hu ↦ ?_)
  choose F hF hFc using fun j ↦ hcomp u hu i hi (f j u)
  have ht (v) (hv : v ∈ B i) :
      Same (i+1) (table (Function.update u i v)) (fun j ↦ F j v) := by
    intro j hj; funext q
    unfold table
    rw [← hf _ (lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hi) _ _
        ((Same.update i u v).mono (Nat.lt_succ_iff.mp hj))]
    exact hFc j v hv q
  have ho (v) (hv : v ∈ B i) : I i (Function.update u i v) ↔
      Good T i (plan u) (fun j ↦ F j v) := by
    apply good_congr T hloc hi.le _ ((ht v hv).mono (by omega))
    exact fun j hj ↦ congrArg (P j) (update_of_ne hj.ne v u)
  have hn (v) (hv : v ∈ B i) : I (i+1) (Function.update u i v) ↔
      Good T (i+1) (Function.update (plan u) i (P i v)) (fun j ↦ F j v) := by
    apply good_congr T hloc hi _ (ht v hv)
    intro j hj; by_cases h : j = i
    · simp [h,plan]
    · simp [plan,update_of_ne h]
  rw [Finset.sum_congr rfl (fun v hv ↦ if_congr (ho v hv) rfl rfl),
      Finset.sum_congr rfl (fun v hv ↦ if_congr (hn v hv) rfl rfl)]
  exact hP i hi (plan u) F hF

end Erdos172.Grid

/-!
# Finite polynomial van der Waerden theorem

We use PET induction for polynomials over a commutative ring, evaluating at
positive natural numbers. A finite tuple of integer polynomials corresponds
via `Polynomial.piEquiv` to a polynomial over the product ring. The inner
induction builds fans of monochromatic petals, retaining finite sets of
possible centers and steps throughout.
-/

namespace Erdos172
namespace PolyRamsey

open Polynomial

noncomputable section

variable {R : Type} [CommRing R]

/-! ### The PET weight -/

open Classical in
/-- The set of distinct leading coefficients at a given degree. -/
def leads (F : Finset R[X]) (n : ℕ) : Finset R :=
  (F.filter fun p ↦ p.natDegree = n).image leadingCoeff

lemma mem_leads {F : Finset R[X]} {n : ℕ} {a : R} :
    a ∈ leads F n ↔ ∃ p ∈ F, p.natDegree = n ∧ p.leadingCoeff = a := by
  classical
  simp [leads, and_assoc]

open Classical in
lemma leads_erase_zero (F : Finset R[X]) {n : ℕ} (hn : 0 < n) :
    leads (F.erase 0) n = leads F n := by
  ext a
  rw [mem_leads, mem_leads]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, (Finset.mem_erase.mp hp).2, h⟩
  · rintro ⟨p, hp, hd, hl⟩
    exact ⟨p, Finset.mem_erase.mpr ⟨ne_zero_of_natDegree_gt (hn.trans_eq hd.symm), hp⟩, hd, hl⟩

/-- Coordinate `n` counts classes at degree `n+1`. Colex compares the
highest differing coordinate first, and is well-founded on `ℕ →₀ ℕ`. -/
def weight (F : Finset R[X]) : Colex (ℕ →₀ ℕ) :=
  toColex <| Finsupp.onFinset (F.image fun p ↦ p.natDegree - 1)
    (fun n ↦ (leads F (n + 1)).card) (by
      intro n hn
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨p, hp, hd, -⟩ := mem_leads.mp ha
      exact Finset.mem_image.mpr ⟨p, hp, by rw [hd, Nat.add_sub_cancel]⟩)

/-- Translate `p` by `e`, remove its new constant term, and subtract `q`. -/
def shiftSub (q p : R[X]) (e : ℕ) : R[X] :=
  taylor (e : R) p - C (p.eval (e : R)) - q

lemma eval_shiftSub (q p : R[X]) (e d : ℕ) :
    (shiftSub q p e).eval (d : R) =
      p.eval ((d + e : ℕ) : R) - p.eval (e : R) - q.eval (d : R) := by
  simp only [shiftSub, eval_sub, taylor_eval, eval_C, Nat.cast_add]

lemma shiftSub_coeff {q p : R[X]} (e : ℕ) (hp : 0 < p.natDegree) :
    (shiftSub q p e).coeff p.natDegree = p.leadingCoeff - q.coeff p.natDegree := by
  rw [shiftSub, coeff_sub, coeff_sub_eq_left_of_lt (by rwa [natDegree_C]),
    coeff_taylor_natDegree]

lemma shiftSub_le {q p : R[X]} (e : ℕ) (h : q.natDegree ≤ p.natDegree) :
    (shiftSub q p e).natDegree ≤ p.natDegree := by
  unfold shiftSub
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_sub_C, natDegree_taylor, max_eq_left h]

lemma shiftSub_high {q p : R[X]} (e : ℕ) (h : q.natDegree < p.natDegree) :
    (shiftSub q p e).natDegree = p.natDegree ∧
    (shiftSub q p e).leadingCoeff = p.leadingCoeff := by
  have hd : (shiftSub q p e).natDegree = p.natDegree := by
    rw [shiftSub, natDegree_sub_eq_left_of_natDegree_lt (by
      rwa [natDegree_sub_C, natDegree_taylor]), natDegree_sub_C, natDegree_taylor]
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd, shiftSub_coeff e (Nat.zero_le _ |>.trans_lt h),
    coeff_eq_zero_of_natDegree_lt h, sub_zero]

open Classical in
def reduceFam (F : Finset R[X]) (q : R[X]) (E : Finset ℕ) : Finset R[X] :=
  (F ×ˢ E).image fun pe ↦ shiftSub q pe.1 pe.2

lemma mem_reduceFam {F : Finset R[X]} {q u : R[X]} {E : Finset ℕ} :
    u ∈ reduceFam F q E ↔ ∃ p ∈ F, ∃ e ∈ E, shiftSub q p e = u := by
  classical
  simp [reduceFam, and_assoc]

variable {F : Finset R[X]} {q : R[X]} {E : Finset ℕ}

/-- Above the minimum degree all classes are preserved, independently of how
many shifts we use. -/
lemma leads_high (hmin : ∀ p ∈ F, q.natDegree ≤ p.natDegree) (hE : E.Nonempty)
    {n : ℕ} (hn : q.natDegree < n) :
    leads (reduceFam F q E) n = leads F n := by
  ext a
  rw [mem_leads, mem_leads]
  constructor
  · rintro ⟨u, hu, hd, hl⟩
    obtain ⟨p, hp, e, -, rfl⟩ := mem_reduceFam.mp hu
    have h := hn.trans_le (hd ▸ shiftSub_le e (hmin p hp))
    obtain ⟨hdeg, hlc⟩ := shiftSub_high e h
    exact ⟨p, hp, hdeg.symm.trans hd, hlc.symm.trans hl⟩
  · rintro ⟨p, hp, hd, hl⟩
    obtain ⟨e, he⟩ := hE
    obtain ⟨hdeg, hlc⟩ := shiftSub_high e (hn.trans_eq hd.symm)
    exact ⟨_, mem_reduceFam.mpr ⟨p, hp, e, he, rfl⟩, hdeg.trans hd, hlc.trans hl⟩

/-- At the minimum degree the class of `q` disappears; every surviving
coefficient comes from a different class by subtracting `q.leadingCoeff`. -/
lemma leads_min (hq : q ∈ F) (hqpos : 0 < q.natDegree)
    (hmin : ∀ p ∈ F, q.natDegree ≤ p.natDegree) :
    (leads (reduceFam F q E) q.natDegree).card < (leads F q.natDegree).card := by
  classical
  have hsub : leads (reduceFam F q E) q.natDegree ⊆
      ((leads F q.natDegree).erase q.leadingCoeff).image (· - q.leadingCoeff) := by
    intro a ha
    obtain ⟨u, hu, hd, rfl⟩ := mem_leads.mp ha
    obtain ⟨p, hp, e, -, rfl⟩ := mem_reduceFam.mp hu
    have hdeg : p.natDegree = q.natDegree := by
      rcases (hmin p hp).eq_or_lt with he | hlt
      · exact he.symm
      · exact (shiftSub_high e hlt).1.symm.trans hd
    have hlc : (shiftSub q p e).leadingCoeff = p.leadingCoeff - q.leadingCoeff := by
      rw [leadingCoeff, hd, ← hdeg, shiftSub_coeff e (hqpos.trans_eq hdeg.symm),
        hdeg, coeff_natDegree]
    have hne : p.leadingCoeff ≠ q.leadingCoeff := by
      intro he
      apply leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hqpos.trans_eq hd.symm))
      rw [hlc, he, sub_self]
    exact Finset.mem_image.mpr ⟨p.leadingCoeff, Finset.mem_erase.mpr
      ⟨hne, mem_leads.mpr ⟨p, hp, hdeg, rfl⟩⟩, hlc.symm⟩
  apply (Finset.card_le_card hsub).trans_lt
  apply Finset.card_image_le.trans_lt
  exact Finset.card_erase_lt_of_mem (mem_leads.mpr ⟨q, hq, rfl, rfl⟩)

open Classical in
lemma weight_lt (hq : q ∈ F) (hqpos : 0 < q.natDegree)
    (hmin : ∀ p ∈ F, q.natDegree ≤ p.natDegree) (hE : E.Nonempty) :
    weight ((reduceFam F q E).erase 0) < weight F := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
  refine Finsupp.Colex.lt_iff.mpr ⟨m, ?_, ?_⟩
  · intro j hj
    change (leads _ (j + 1)).card = (leads F (j + 1)).card
    rw [leads_erase_zero _ (Nat.succ_pos _), leads_high hmin hE (by omega)]
  · change (leads _ (m + 1)).card < (leads F (m + 1)).card
    rw [leads_erase_zero _ (Nat.succ_pos _)]
    simpa only [hm, Nat.succ_eq_add_one] using leads_min (E := E) hq hqpos hmin

/-! ### Building a fan with finitely many possible witnesses -/

variable {K : Type}

/-- One step in `D` makes all the translates from `a` have color `k`.
If `k = c a` this is a full solution. -/
def Petal (F : Finset R[X]) (c : R → K) (a : R) (D : Finset ℕ) (k : K) : Prop :=
  ∃ d ∈ D, 0 < d ∧ ∀ p ∈ F, c (a + p.eval (d : R)) = k

/-- For each finite palette there are finite sets of candidate centers and steps. -/
def Ramsey (F : Finset R[X]) : Prop :=
  ∀ (K : Type) [Fintype K], ∃ (A : Finset R) (D : Finset ℕ),
    ∀ c : R → K, ∃ a ∈ A, Petal F c a D (c a)

/-- There is either a solution or a fan with `s` distinct petal colors,
none of which is the center color. Indexing petals by colors suffices. -/
def Fans (F : Finset R[X]) (K : Type) (s : ℕ) : Prop :=
  ∃ (A : Finset R) (D : Finset ℕ), ∀ c : R → K, ∃ a ∈ A,
    Petal F c a D (c a) ∨
    ∃ T : Finset K, T.card = s ∧ c a ∉ T ∧ ∀ k ∈ T, Petal F c a D k

lemma shiftSub_identity (q p : R[X]) (a b : R) (d e : ℕ) :
    a + b - q.eval (d : R) + p.eval ((d + e : ℕ) : R) =
      a + p.eval (e : R) + (b + (shiftSub q p e).eval (d : R)) := by
  rw [eval_shiftSub]
  abel

/-- Bundle the old test vertices into a single finite palette. After applying
Ramsey for the reduced family, the old petals and the old center can all be
moved to petals at a common new center. -/
lemma fans_succ [Fintype K] (h0 : ∀ p ∈ F, p.eval 0 = 0)
    (hred : ∀ E : Finset ℕ, E.Nonempty → Ramsey (reduceFam F q E))
    {s : ℕ} (hs : Fans F K s) : Fans F K (s + 1) := by
  classical
  obtain ⟨A, D, hold⟩ := hs
  let E := insert 0 D
  let V := (A ×ˢ (F ×ˢ E)).image fun v ↦ v.1 + v.2.1.eval (v.2.2 : R)
  obtain ⟨B, L, hnew⟩ := hred E (Finset.insert_nonempty ..) (V → K)
  let AB := (A ×ˢ B).image fun ab ↦ ab.1 + ab.2
  let A' := AB ∪ (AB ×ˢ L).image fun u ↦ u.1 - q.eval (u.2 : R)
  let D' := D ∪ (L ×ˢ E).image fun de ↦ de.1 + de.2
  refine ⟨A', D', ?_⟩
  intro c
  obtain ⟨b, hb, d, hd, hdpos, hmatch⟩ := hnew fun y v ↦ c (v.val + y)
  obtain ⟨a, ha, h⟩ := hold fun x ↦ c (x + b)
  have hab : a + b ∈ AB :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  rcases h with ⟨e, he, hpos, hm⟩ | ⟨T, hcard, hnot, hpetals⟩
  · -- A full solution for the translated coloring.
    refine ⟨a + b, Finset.mem_union_left _ hab, Or.inl
      ⟨e, Finset.mem_union_left _ he, hpos, ?_⟩⟩
    intro p hp
    rw [add_right_comm]
    exact hm p hp
  · let z := a + b - q.eval (d : R)
    have hz : z ∈ A' := Finset.mem_union_right _ <| Finset.mem_image.mpr
      ⟨(a + b, d), Finset.mem_product.mpr ⟨hab, hd⟩, rfl⟩
    let T' := insert (c (a + b)) T
    have petals : ∀ k ∈ T', Petal F c z D' k := by
      intro k hk
      -- The former center is treated as an extra petal of step zero.
      have horig : ∃ e ∈ E, ∀ p ∈ F, c (a + p.eval (e : R) + b) = k := by
        rcases Finset.mem_insert.mp hk with rfl | hk
        · refine ⟨0, Finset.mem_insert_self .., ?_⟩
          intro p hp
          rw [Nat.cast_zero, h0 p hp, add_zero]
        · obtain ⟨e, he, -, hm⟩ := hpetals k hk
          exact ⟨e, Finset.mem_insert_of_mem he, hm⟩
      obtain ⟨e, he, hm⟩ := horig
      refine ⟨d + e, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(d, e), Finset.mem_product.mpr ⟨hd, he⟩, rfl⟩), Nat.lt_add_right e hdpos, ?_⟩
      intro p hp
      have hv : a + p.eval (e : R) ∈ V := Finset.mem_image.mpr
        ⟨(a, p, e), Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hp, he⟩⟩, rfl⟩
      have hg := hmatch (shiftSub q p e) (mem_reduceFam.mpr ⟨p, hp, e, he, rfl⟩)
      unfold z
      rw [shiftSub_identity]
      exact (congrFun hg ⟨_, hv⟩).trans (hm p hp)
    refine ⟨z, hz, ?_⟩
    by_cases h : c z ∈ T'
    · exact Or.inl (petals _ h)
    · exact Or.inr ⟨T', (Finset.card_insert_of_notMem hnot).trans
        (congrArg Nat.succ hcard), h, petals⟩

lemma ramsey_of_reductions (h0 : ∀ p ∈ F, p.eval 0 = 0)
    (hred : ∀ E : Finset ℕ, E.Nonempty → Ramsey (reduceFam F q E)) : Ramsey F := by
  intro K _
  have fans : ∀ s, Fans F K s := by
    intro s
    induction s with
    | zero =>
      exact ⟨{0}, ∅, fun c ↦ ⟨0, Finset.mem_singleton_self _,
        Or.inr ⟨∅, rfl, Finset.notMem_empty _, fun k hk ↦ (Finset.notMem_empty k hk).elim⟩⟩⟩
    | succ s ih => exact fans_succ h0 hred ih
  obtain ⟨A, D, h⟩ := fans (Fintype.card K)
  refine ⟨A, D, ?_⟩
  intro c
  obtain ⟨a, ha, ha'⟩ := h c
  refine ⟨a, ha, ?_⟩
  rcases ha' with hsol | ⟨T, hcard, hnot, -⟩
  · exact hsol
  · exact (hnot (T.eq_univ_of_card hcard ▸ Finset.mem_univ (c a))).elim

/-! ### PET induction -/

open Classical in
lemma ramsey_of_erase (h : Ramsey (F.erase 0)) : Ramsey F := by
  intro K _
  obtain ⟨A, D, h⟩ := h K
  refine ⟨A, D, ?_⟩
  intro c
  obtain ⟨a, ha, d, hd, hdpos, hm⟩ := h c
  refine ⟨a, ha, d, hd, hdpos, ?_⟩
  intro p hp
  by_cases h : p = 0
  · simp [h]
  · exact hm p (Finset.mem_erase.mpr ⟨h, hp⟩)

lemma ramsey_nonzero (F : Finset R[X]) (h0 : ∀ p ∈ F, p.eval 0 = 0)
    (hn : 0 ∉ F) : Ramsey F := by
  classical
  induction F using (InvImage.wf weight wellFounded_lt).induction with
  | h F ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨q, hq, hmin⟩ := F.exists_min_image natDegree hF
      have hqpos : 0 < q.natDegree := by
        apply Nat.pos_of_ne_zero
        intro hd
        have he := eq_C_of_natDegree_eq_zero hd
        rw [coeff_zero_eq_eval_zero, h0 q hq, map_zero] at he
        exact hn (he ▸ hq)
      apply ramsey_of_reductions (q := q) h0
      intro E hE
      apply ramsey_of_erase
      refine ih _ (weight_lt hq hqpos hmin hE) ?_ (Finset.notMem_erase _ _)
      intro u hu
      obtain ⟨p, -, e, -, rfl⟩ := mem_reduceFam.mp (Finset.mem_of_mem_erase hu)
      simp only [shiftSub, eval_sub, taylor_eval, zero_add, eval_C, h0 q hq, sub_self]
    · intro K _
      exact ⟨{0}, {1}, fun _ ↦ ⟨0, Finset.mem_singleton_self _, 1,
        Finset.mem_singleton_self _, zero_lt_one, fun p hp ↦ (hF ⟨p, hp⟩).elim⟩⟩

/-- Finite polynomial Ramsey theorem over a commutative ring. -/
theorem ramsey (F : Finset R[X]) (h0 : ∀ p ∈ F, p.eval 0 = 0) : Ramsey F := by
  classical
  exact ramsey_of_erase (ramsey_nonzero _ (fun p hp ↦ h0 p (Finset.mem_of_mem_erase hp))
    (Finset.notMem_erase _ _))

/-- Package the candidate pairs as a nonempty finite type of witnesses.
Inserting `(0, 1)` guarantees nonemptiness even if the palette is empty. -/
theorem finite_patterns (K : Type) [Fintype K] (F : Finset R[X])
    (h0 : ∀ p ∈ F, p.eval 0 = 0) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : E → ℕ) (a : E → R),
      (∀ e, 0 < t e) ∧ ∀ c : R → K, ∃ e, ∀ p ∈ F,
        c (a e) = c (a e + p.eval (t e : R)) := by
  classical
  obtain ⟨A, D, h⟩ := ramsey F h0 K
  let W := (insert (0, 1) (A ×ˢ D)).filter fun w ↦ 0 < w.2
  have hW : W.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self .., zero_lt_one⟩⟩
  refine ⟨↥W, inferInstance, hW.to_subtype, fun w ↦ w.val.2, fun w ↦ w.val.1,
    fun w ↦ (Finset.mem_filter.mp w.property).2, ?_⟩
  intro c
  obtain ⟨a, ha, d, hd, hdpos, hm⟩ := h c
  have hw : (a, d) ∈ W := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_product.mpr ⟨ha, hd⟩), hdpos⟩
  exact ⟨⟨(a, d), hw⟩, fun p hp ↦ (hm p hp).symm⟩

/-! ### Tuples of integer polynomials -/

lemma eval_tuple {ι : Type} [Fintype ι] (p : ι → ℤ[X]) (z : ι → ℤ) (x : ι) :
    ((piEquiv (fun _ : ι ↦ ℤ)).symm p).eval z x = (p x).eval (z x) := by
  let f := Pi.evalRingHom (fun _ : ι ↦ ℤ) x
  have h : ((piEquiv (fun _ : ι ↦ ℤ)).symm p).map f = p x :=
    congrFun ((piEquiv (fun _ : ι ↦ ℤ)).apply_symm_apply p) x
  exact (eval_map_apply (p := (piEquiv (fun _ : ι ↦ ℤ)).symm p) f z).symm.trans
    (by rw [h]; rfl)

/-- Finite polynomial van der Waerden for tuples of polynomials vanishing at zero. -/
theorem tupleVDW (ι K : Type) [Fintype ι] [Fintype K] (S : Finset (ι → ℤ[X]))
    (h0 : ∀ p ∈ S, ∀ x, (p x).eval 0 = 0) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : E → ℕ) (a : E → ι → ℤ),
      (∀ e, 0 < t e) ∧ ∀ c : (ι → ℤ) → K, ∃ e, ∀ p ∈ S,
        c (a e) = c (fun x ↦ a e x + (p x).eval (t e : ℤ)) := by
  classical
  let pack := (piEquiv (fun _ : ι ↦ ℤ)).symm
  have hpack : ∀ u ∈ S.image pack, u.eval 0 = 0 := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    funext x
    exact (eval_tuple p 0 x).trans (h0 p hp x)
  obtain ⟨E, hE, hne, t, a, ht, hm⟩ := finite_patterns K _ hpack
  refine ⟨E, hE, hne, t, a, ht, ?_⟩
  intro c
  obtain ⟨e, he⟩ := hm c
  refine ⟨e, ?_⟩
  intro p hp
  refine (he _ (Finset.mem_image_of_mem pack hp)).trans (congrArg c ?_)
  funext x
  exact congrArg (a e x + ·) (eval_tuple p (t e : ι → ℤ) x)

end
end PolyRamsey

/-- The monomial case of polynomial van der Waerden, with the same finite
list of translations and positive steps working for every coloring. -/
theorem polyVDW (X K : Type) [Fintype X] [Fintype K] (w : X → ℕ) (S : Finset (X → ℤ)) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : E → ℕ) (a : E → X → ℤ),
      (∀ e, 0 < t e) ∧ ∀ c : (X → ℤ) → K, ∃ e, ∀ v ∈ S,
        c (a e) = c (fun x ↦ a e x + v x * (t e : ℤ) ^ (w x + 1)) := by
  classical
  let P : (X → ℤ) → X → Polynomial ℤ := fun v x ↦
    Polynomial.C (v x) * Polynomial.X ^ (w x + 1)
  have h0 : ∀ p ∈ S.image P, ∀ x, (p x).eval 0 = 0 := by
    intro p hp x
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    simp [P]
  obtain ⟨E, hE, hne, t, a, ht, hm⟩ := PolyRamsey.tupleVDW X K _ h0
  refine ⟨E, hE, hne, t, a, ht, ?_⟩
  intro c
  obtain ⟨e, he⟩ := hm c
  refine ⟨e, ?_⟩
  intro v hv
  simpa [P] using he _ (Finset.mem_image_of_mem P hv)

end Erdos172

/-!
# Triangular vector grids

Build the grid from the last level back to the first. The finite set of positions
of a tail grid includes its centers as well as its translates. Thus one polynomial
van der Waerden choice at the head can handle every continuation.
-/

namespace Erdos172.Grid
namespace VectorAux

/-- The head map has zero anchor on inactive coordinates. Mask these coordinates
in the coloring, so that on supported inputs we can use the exponent `w x`
even though the exponents in `polyVDW` are strictly positive. -/
private lemma headChoices (X K : Type) [Fintype X] [Fintype K]
    (w : X → ℕ) (D : Finset (X → ℤ)) :
    ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (u : H → ℕ) (a : H → X → ℤ),
      (∀ h, 0 < u h) ∧ (∀ h x, w x = 0 → a h x = 0) ∧
      ∀ c : (X → ℤ) → K, ∃ h, ∀ z ∈ D, (∀ x, w x = 0 → z x = 0) →
        c (a h) = c (fun x ↦ a h x + z x * (u h : ℤ) ^ w x) := by
  let mask : (X → ℤ) → X → ℤ := fun z x ↦ if w x = 0 then 0 else z x
  obtain ⟨H, hH, hne, u, a, hu, hm⟩ := polyVDW X K (fun x ↦ w x - 1) D
  refine ⟨H, hH, hne, u, fun h ↦ mask (a h), hu, ?_, ?_⟩
  · intro h x hx
    simp [mask, hx]
  · intro c
    obtain ⟨h, hh⟩ := hm (fun z ↦ c (mask z))
    refine ⟨h, ?_⟩
    intro z hz hz0
    refine (hh z hz).trans (congrArg c ?_)
    funext x
    by_cases hx : w x = 0
    · simp [mask, hx, hz0 x hx]
    · simp [mask, hx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)]

/-- Strengthen the claim by requiring all centers to vanish on coordinates
that are inactive from the start. -/
private lemma stronger (n : ℕ) (X K : Type) [Fintype X] [Fintype K]
    (w : ℕ → X → ℕ) (hw : ∀ i j, i ≤ j → ∀ x, w i x = 0 → w j x = 0)
    (S : Finset (X → ℤ)) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : ℕ → E → ℕ)
      (b : (ℕ → E) → X → ℤ) (D : Finset (X → ℤ)),
      (∀ i e, 0 < t i e) ∧
      (∀ r x, w 0 x = 0 → b r x = 0) ∧
      (∀ (i : ℕ), i ≤ n → ∀ r s, Same i r s → ∀ x, i = n ∨ w i x = 0 → b r x = b s x) ∧
      (∀ r, b r ∈ D ∧ ∀ v ∈ S, (fun x ↦ b r x + v x * scale n w (fun i ↦ t i (r i)) x) ∈ D) ∧
      (∀ i < n, ∀ (r : ℕ → E) (c : (X → ℤ) → K), ∃ e : E,
        ∀ s, Same i r s → s i = e → ∀ v ∈ S, (∀ x, w i x = 0 → v x = 0) →
        c (b s) = c (fun x ↦ b s x + v x * scale n w (fun l ↦ t l (s l)) x)) := by
  classical
  induction n generalizing w with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ ↦ 1, fun _ ↦ 0, insert 0 S,
      fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
    · intro r
      refine ⟨Finset.mem_insert_self .., ?_⟩
      intro v hv
      simpa [scale] using (show v ∈ insert 0 S from Finset.mem_insert_of_mem hv)
    · intro i hi
      exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    let w' : ℕ → X → ℕ := fun i ↦ w (i + 1)
    have hw' : ∀ i j, i ≤ j → ∀ x, w' i x = 0 → w' j x = 0 :=
      fun i j hij ↦ hw _ _ (Nat.succ_le_succ hij)
    obtain ⟨T, hT, hneT, t, b, D, ht, hz, hp, hD, hm⟩ := ih w' hw'
    obtain ⟨H, hH, hneH, u, a, hu, ha, hh⟩ := headChoices X K (w 0) D
    -- Use the same product alphabet at every level; only the first component
    -- at level zero and the second components thereafter are read.
    let tail : (ℕ → H × T) → ℕ → T := fun r i ↦ (r (i + 1)).2
    let t' : ℕ → H × T → ℕ
      | 0, e => u e.1
      | i + 1, e => t i e.2
    let F : H → (X → ℤ) → X → ℤ := fun h z x ↦ a h x + z x * (u h : ℤ) ^ w 0 x
    let b' : (ℕ → H × T) → X → ℤ := fun r ↦ F (r 0).1 (b (tail r))
    let D' := ((Finset.univ : Finset H) ×ˢ D).image (fun p ↦ F p.1 p.2)
    have hmem (h : H) {z : X → ℤ} (hzd : z ∈ D) : F h z ∈ D' :=
      Finset.mem_image.mpr ⟨(h, z), Finset.mem_product.mpr ⟨Finset.mem_univ _, hzd⟩, rfl⟩
    have htail0 (r : ℕ → H × T) (x : X) (hx : w 0 x = 0) : b (tail r) x = 0 :=
      hz _ x (hw 0 1 (Nat.zero_le _) x hx)
    have hzero (r : ℕ → H × T) (x : X) (hx : w 0 x = 0) : b' r x = 0 := by
      simp [b', F, ha (r 0).1 x hx, htail0 r x hx]
    have hprefix {i : ℕ} {r s : ℕ → H × T} (hrs : Same (i + 1) r s) :
        (r 0).1 = (s 0).1 ∧ Same i (tail r) (tail s) :=
      ⟨congrArg Prod.fst (hrs 0 (Nat.zero_lt_succ i)),
        fun k hk ↦ congrArg Prod.snd (hrs _ (Nat.succ_lt_succ hk))⟩
    -- Both the center and its translate are images under the same head map.
    have hshift (r : ℕ → H × T) (v : X → ℤ) :
        (fun x ↦ b' r x + v x * scale (n + 1) w (fun l ↦ t' l (r l)) x) =
          F (r 0).1 (fun x ↦ b (tail r) x + v x * scale n w' (fun l ↦ t l (tail r l)) x) := by
      funext x
      have hs : scale (n + 1) w (fun l ↦ t' l (r l)) x =
          scale n w' (fun l ↦ t l (tail r l)) x * (u (r 0).1 : ℤ) ^ w 0 x :=
        Finset.prod_range_succ' (fun l ↦ (t' l (r l) : ℤ) ^ w l x) n
      rw [hs]
      simp only [b', F, add_mul, mul_assoc, add_assoc]
    refine ⟨H × T, inferInstance, inferInstance, t', b', D', ?_, hzero, ?_, ?_, ?_⟩
    · rintro (_ | i) e
      · exact hu e.1
      · exact ht i e.2
    · intro i hi r s hrs x hx
      cases i with
      | zero =>
        have hx0 := hx.resolve_left (ne_of_lt (Nat.zero_lt_succ n))
        exact (hzero r x hx0).trans (hzero s x hx0).symm
      | succ i =>
        obtain ⟨h0, htail⟩ := hprefix hrs
        have he := hp i (Nat.le_of_succ_le_succ hi) _ _ htail x (hx.imp_left Nat.succ.inj)
        simp only [b', F, h0, he]
    · intro r
      refine ⟨hmem _ (hD (tail r)).1, ?_⟩
      intro v hv
      rw [hshift]
      exact hmem _ ((hD (tail r)).2 v hv)
    · intro i hi r c
      cases i with
      | zero =>
        -- Compare the two tail positions through the common anchor color.
        obtain ⟨h, hgood⟩ := hh c
        refine ⟨(h, (r 0).2), ?_⟩
        intro s _ hs v hv hv0
        have hs0 : (s 0).1 = h := congrArg Prod.fst hs
        rw [hshift]
        change c (F (s 0).1 (b (tail s))) = _
        rw [hs0]
        refine (hgood _ (hD (tail s)).1 (htail0 s)).symm.trans
          (hgood _ ((hD (tail s)).2 v hv) ?_)
        intro x hx
        simp [htail0 s x hx, hv0 x hx]
      | succ i =>
        -- At later levels the prefix fixes the head map. Pull back the coloring.
        obtain ⟨e, he⟩ := hm i (Nat.lt_of_succ_lt_succ hi) (tail r) (fun z ↦ c (F (r 0).1 z))
        refine ⟨((r 0).1, e), ?_⟩
        intro s hrs hs v hv hv0
        obtain ⟨h0, htail⟩ := hprefix hrs
        rw [hshift]
        change c (F (s 0).1 (b (tail s))) = _
        rw [← h0]
        exact he (tail s) htail (congrArg Prod.snd hs) v hv hv0

end VectorAux

/-- A finite menu of positive steps and centers supporting a color-preserving
choice at each level, uniformly over the subsequent choices. -/
theorem vector (n : ℕ) (X K : Type) [Fintype X] [Fintype K]
    (w : ℕ → X → ℕ) (hw : ∀ i j, i ≤ j → ∀ x, w i x = 0 → w j x = 0)
    (S : Finset (X → ℤ)) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : ℕ → E → ℕ)
      (b : (ℕ → E) → X → ℤ) (D : Finset (X → ℤ)),
      (∀ i e, 0 < t i e) ∧
      (∀ (i : ℕ), i ≤ n → ∀ r s, Same i r s → ∀ x, i = n ∨ w i x = 0 → b r x = b s x) ∧
      (∀ r, b r ∈ D ∧ ∀ v ∈ S, (fun x ↦ b r x + v x * scale n w (fun i ↦ t i (r i)) x) ∈ D) ∧
      (∀ i < n, ∀ (r : ℕ → E) (c : (X → ℤ) → K), ∃ e : E,
        ∀ s, Same i r s → s i = e → ∀ v ∈ S, (∀ x, w i x = 0 → v x = 0) →
        c (b s) = c (fun x ↦ b s x + v x * scale n w (fun l ↦ t l (s l)) x)) := by
  obtain ⟨E, hE, hne, t, b, D, ht, -, hrest⟩ := VectorAux.stronger n X K w hw S
  exact ⟨E, hE, hne, t, b, D, ht, hrest⟩

end Erdos172.Grid

/-!
# A triangular grid lemma

At each level the terms represented by coordinates `x` with `w i x ≠ 0`
enter as possible shifts. While their magnitudes can depend polynomially
on the label blocks, the positive integer scales `t` can be fixed before
these polynomials are known. Each level can test a coloring which depends
on all the earlier label blocks.
-/

namespace Erdos172.Grid
open Finset

section Low
variable {d e : ℕ} {f g : Lab → ℤ}

lemma Low.const (c : ℤ) : Low d (fun _ ↦ c) :=
  fun _ _ ↦ ⟨_, (Pack.Deg.const c).mono (Nat.zero_le _), fun _ ↦ rfl⟩

lemma Low.mono (hf : Low d f) (h : d ≤ e) : Low e f := by
  intro i u
  obtain ⟨P, hp, he⟩ := hf i u
  exact ⟨P, hp.mono h, he⟩

lemma Low.add (hf : Low d f) (hg : Low d g) : Low d (fun u ↦ f u + g u) := by
  intro i u
  obtain ⟨P, hp, he⟩ := hf i u
  obtain ⟨Q, hq, he'⟩ := hg i u
  exact ⟨_, hp.add hq, fun v ↦ congrArg₂ (· + ·) (he v) (he' v)⟩

lemma Low.mul (hf : Low d f) (hg : Low e g) : Low (d+e) (fun u ↦ f u * g u) := by
  intro i u
  obtain ⟨P, hp, he⟩ := hf i u
  obtain ⟨Q, hq, he'⟩ := hg i u
  exact ⟨_, hp.mul hq, fun v ↦ congrArg₂ (· * ·) (he v) (he' v)⟩

lemma Low.sum {X : Type} (s : Finset X) (F : X → Lab → ℤ) (h : ∀ x ∈ s, Low d (F x)) :
    Low d (fun u ↦ ∑ x ∈ s, F x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Low.const (d := d) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun x hx ↦ h x (mem_insert_of_mem hx))

lemma Low.prod {X : Type} (s : Finset X) (F : X → Lab → ℤ) (h : ∀ x ∈ s, Low d (F x)) :
    Low (s.card*d) (fun u ↦ ∏ x ∈ s, F x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; apply Low.const
  | @insert a s ha ih =>
    simp only [prod_insert ha, card_insert_of_notMem ha, add_mul, one_mul, add_comm (s.card*d)]
    exact (h a (mem_insert_self ..)).mul (ih fun x hx ↦ h x (mem_insert_of_mem hx))

end Low

/-- Finite test paths and bounded scales. The offset `U` respects the prefix
congruences of the input, and does not disturb common divisors. -/
theorem grid (n d : ℕ) (X K : Type) [Fintype X] [Fintype K] [Nonempty K]
    (w : ℕ → X → ℕ) (hw : ∀ i j, i ≤ j → ∀ x, w i x = 0 → w j x = 0)
    (S : Finset (X → ℤ)) :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (t : Lab → ℕ → ℕ) (R : ℕ),
      0 < R ∧ (∀ u i, 0 < t u i) ∧ (∀ u i, i < n → t u i ≤ R) ∧
      (∀ u v i, u i = v i → t u i = t v i) ∧
      ∀ F : X → Lab → ℤ, (∀ x, Low d (F x)) → ∃ U : Lab → ℤ,
        (∀ m : ℤ, (∀ x u, m ∣ F x u) → ∀ u, m ∣ U u) ∧
        (∀ i < n, ∀ u v, Same i u v → ∀ m : ℤ,
          (∀ x, w i x = 0 → ∀ a, Same i u a → F x u = F x a) →
          (∀ x, w i x ≠ 0 → ∀ a, Same i u a → m ∣ F x a) → m ∣ U u - U v) ∧
        ∀ f : ℕ → Lab → ℤ → K, (∀ i < n, ∀ u v, Same i u v → f i u = f i v) →
          ∃ u ∈ box, ∀ i < n, ∀ v ∈ S, (∀ x, w i x = 0 → v x = 0) →
            f i u (U u) = f i u (U u + ∑ x, F x u * (v x * scale n w (t u) x)) := by
  classical
  obtain ⟨E,hE,he,step,b,D,hs,hb,hd,hwin⟩ := vector n X K w hw S
  let query (r : ℕ → E) (v : X → ℤ) (x : X) :=
    b r x + v x * scale n w (fun i ↦ step i (r i)) x
  have hq (r) (v) (hv : v ∈ S) : query r v ∈ D := (hd r).2 v hv
  let T (i : ℕ) (r : ℕ → E) (C : D → K) :=
    ∀ s, Same (i+1) r s → ∀ v, ∀ hv : v ∈ S, (∀ x, w i x = 0 → v x = 0) →
      C ⟨b s, (hd s).1⟩ = C ⟨query s v, hq s v hv⟩
  have hl (i) (_hi : i < n) (r s : ℕ → E) (h : Same (i+1) r s) (C) : T i r C ↔ T i s C := by
    constructor
    · exact fun H u hu ↦ H u (fun j hj ↦ (h j hj).trans (hu j hj))
    · exact fun H u hu ↦ H u (fun j hj ↦ (h j hj).symm.trans (hu j hj))
  have hx (i) (hi : i < n) (r : ℕ → E) (C : D → K) : ∃ e, T i (Function.update r i e) C := by
    let c (x : X → ℤ) := if h : x ∈ D then C ⟨x,h⟩ else Classical.arbitrary K
    obtain ⟨e,h⟩ := hwin i hi r c
    refine ⟨e, ?_⟩
    intro s hu v hv hw'
    have hri : Same i r s := fun j hj ↦ ((Same.update i r e) j hj).trans (hu j (by omega))
    have hsi : s i = e := (hu i (by omega)).symm.trans (Function.update_self ..)
    have ht : c (b s) = c (query s v) := h s hri hsi v hv hw'
    simpa only [c, dif_pos (hd s).1, dif_pos (hq s v hv)] using ht
  obtain ⟨box,hbox,plan,hp,hroute⟩ := route n d E D K T hl hx
  let R := 1 + ∑ i ∈ range n, ∑ e, step i e
  let t (u : Lab) (i : ℕ) := step i (plan u i)
  have bound (u : Lab) (i : ℕ) (hi : i < n) : t u i ≤ R := by
    apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (single_le_sum (f := fun j ↦ ∑ e, step j e)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi))
    exact single_le_sum (f := step i) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
  refine ⟨box,hbox,t,R,Nat.add_pos_left Nat.one_pos _,fun u i ↦ hs _ _,bound,
    fun u v i h ↦ congrArg (step i) (hp u v i h), ?_⟩
  intro F hF
  let g (q : D) (u : Lab) := ∑ x, F x u * q.val x
  have hg (q : D) : Low d (g q) := by
    apply Low.sum univ (fun x u ↦ F x u * q.val x)
    intro x _
    exact (hF x).mul (Low.const (d := 0) _)
  obtain ⟨W, hW, h⟩ := hroute g hg
  let zero := fun _ : ℕ ↦ (∅ : Finset ℕ)
  let U (u : Lab) := W u - W zero + ∑ x, F x u * b (plan u) x
  refine ⟨U, ?_, ?_, ?_⟩
  · intro m hm u
    have hg' (q a) : m ∣ g q a := dvd_sum fun x _ ↦ dvd_mul_of_dvd_left (hm x a) _
    exact dvd_add (hW 0 (Nat.zero_le n) u zero (by intro k hk; omega) m
      (fun q a b _ _ ↦ dvd_sub (hg' q a) (hg' q b)))
      (dvd_sum fun x _ ↦ dvd_mul_of_dvd_left (hm x u) _)
  · intro i hi u v huv m hfix hmul
    have hs' : Same i (plan u) (plan v) := fun j hj ↦ hp u v j (huv _ hj)
    unfold U
    rw [add_sub_add_comm, sub_sub_sub_cancel_right, ← sum_sub_distrib]
    apply dvd_add
    · refine hW i hi.le u v huv m ?_
      intro q a b ha hb'
      unfold g
      rw [← sum_sub_distrib]
      apply dvd_sum
      intro x _
      by_cases hzero : w i x = 0
      · rw [← hfix x hzero _ ha, ← hfix x hzero _ hb', sub_self]; exact dvd_zero _
      · exact dvd_sub (dvd_mul_of_dvd_left (hmul x hzero _ ha) _)
          (dvd_mul_of_dvd_left (hmul x hzero _ hb') _)
    · refine dvd_sum fun x _ ↦ ?_
      by_cases hzero : w i x = 0
      · rw [hfix x hzero _ huv, hb i hi.le _ _ hs' x (.inr hzero), sub_self]; exact dvd_zero _
      · exact dvd_sub (dvd_mul_of_dvd_left (hmul x hzero _ (fun _ _ ↦ rfl)) _)
          (dvd_mul_of_dvd_left (hmul x hzero _ huv) _)
  · intro f hf
    obtain ⟨u,hu,hsu⟩ := h (fun i u z ↦ f i u (z - W zero)) (by
      intro i hi u v hv; rw [hf i hi u v hv])
    refine ⟨u,hu, ?_⟩
    intro i hi v hv hw'
    have heq := hsu i hi (plan u) (fun _ _ ↦ rfl) v hv hw'
    change f i u (W u + ∑ x, F x u * b (plan u) x - W zero) =
      f i u (W u + ∑ x, F x u * (b (plan u) x + v x * scale n w (t u) x) - W zero) at heq
    simp only [U, mul_add, sum_add_distrib] at *
    convert heq using 2 <;> abel
end Erdos172.Grid

/-!
# Bit parameters for the array induction

The factors we use are affine on a cube. We only require that after an
affine substitution on its bits we can extend to a degree-one polynomial.
-/

namespace Erdos172.Cube

abbrev Word (B : Type) := B → Bool

def val (b : Bool) : ℤ := if b then 1 else 0

def Linear (f : Finset ℕ → ℤ) : Prop :=
  ∃ P : (ℕ → ℤ) → ℤ, Pack.Deg 1 P ∧ ∀ v, f v = P (Pack.bits v)

def Flat {B : Type} (f : Word B → ℕ) : Prop :=
  ∀ a : Finset ℕ → Word B, (∀ i, Linear (fun v ↦ val (a v i))) →
    Linear (fun v ↦ (f (a v) : ℤ))

def Agree {B : Type} (l : B → ℕ) (i : ℕ) (a b : Word B) : Prop :=
  ∀ x, l x ≤ i → a x = b x

lemma Linear.const (c : ℤ) : Linear (fun _ ↦ c) :=
  ⟨_,(Pack.Deg.const c).mono (by decide : 0 ≤ 1),fun _ ↦ rfl⟩

lemma Linear.add {f g : Finset ℕ → ℤ} (hf : Linear f) (hg : Linear g) :
    Linear (fun v ↦ f v + g v) := by
  obtain ⟨P,hP,he⟩ := hf
  obtain ⟨Q,hQ,he'⟩ := hg
  exact ⟨_, hP.add hQ, fun v ↦ congrArg₂ (· + ·) (he v) (he' v)⟩

lemma Linear.smul (c : ℤ) {f : Finset ℕ → ℤ} (hf : Linear f) :
    Linear (fun v ↦ c * f v) := by
  obtain ⟨P,hP,he⟩ := hf
  exact ⟨_, (Pack.Deg.const c).mul hP, fun v ↦ congrArg (c * ·) (he v)⟩

lemma Flat.scale_add {B : Type} {f : Word B → ℕ} (hf : Flat f) (a d : ℕ) :
    Flat (fun v ↦ a + d * f v) := by
  intro x hx
  simp only [Nat.cast_add, Nat.cast_mul]
  exact (Linear.const _).add ((hf x hx).smul _)

end Erdos172.Cube

/-!
# Coding and finding boxes in bit cubes

Encode a word by adjoining one binary digit at a time. For the density
statement we regard each block of bits as a single letter, and look for
a product of two-element sets of letters.
-/

namespace Erdos172.Cube
open Finset

/-- Each new coordinate is the low bit of the new code. -/
theorem coding (B : Type) [Fintype B] : ∃ e : Word B → ℕ, Flat e ∧ Function.Injective e := by
  classical
  have aux (s : Finset B) : ∃ e : Word B → ℕ, Flat e ∧
      ∀ a b, e a = e b → ∀ i ∈ s, a i = b i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 0, ?_, by simp⟩
      intro a _
      exact Linear.const _
    | insert i s _ ih =>
      obtain ⟨e, he, h⟩ := ih
      refine ⟨fun a ↦ (if a i then 1 else 0) + 2 * e a, ?_, ?_⟩
      · intro a ha
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_mul]
        exact (ha i).add ((he a ha).smul _)
      · intro a b hab j hj
        have h' : a i = b i ∧ e a = e b := by
          cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hab ⊢ <;> omega
        rcases mem_insert.mp hj with rfl | hj
        · exact h'.1
        · exact h a b h'.2 j hj
  obtain ⟨e, he, h⟩ := aux univ
  exact ⟨e, he, fun a b hab ↦ funext fun i ↦ h a b hab i (mem_univ i)⟩

open scoped BigOperators
namespace Box

open Classical in
private noncomputable def hit (p : Prop) : ℝ := if p then 1 else 0

private lemma hit_mul (p q : Prop) : hit p * hit q = hit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hit, hp, hq]

/-- The mean density of an intersection of two slices is at least the square
of the density. The pairs of identical indices cost at most `1 / card X`. -/
private lemma slices {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {δ : ℝ} (hδ : 0 < δ) (hX : 1 / (Fintype.card X : ℝ) < δ ^ 2 / 2)
    (P : X → Y → Prop) (hP : δ ≤ 𝔼 x, 𝔼 y, hit (P x y)) :
    ∃ x z : X, x ≠ z ∧ δ ^ 2 / 2 ≤ 𝔼 y, hit (P x y ∧ P z y) := by
  classical
  have lower : δ ^ 2 ≤ 𝔼 x, 𝔼 z, 𝔼 y, hit (P x y ∧ P z y) := by
    rw [expect_comm] at hP
    calc
      δ ^ 2 ≤ (𝔼 y, 𝔼 x, hit (P x y)) ^ 2 := pow_le_pow_left₀ hδ.le hP _
      _ ≤ 𝔼 y, (𝔼 x, hit (P x y)) ^ 2 := by
        simp only [expect_eq_sum_div_card]
        exact sum_div_card_sq_le_sum_sq_div_card
      _ = 𝔼 y, 𝔼 x, 𝔼 z, hit (P x y ∧ P z y) := by
        simp_rw [sq, Fintype.expect_mul_expect, hit_mul]
      _ = _ := by
        rw [expect_comm]
        exact expect_congr rfl fun _ _ ↦ expect_comm ..
  by_contra! bad
  have upper (x : X) : (𝔼 z, 𝔼 y, hit (P x y ∧ P z y)) ≤ δ ^ 2 / 2 + 1 / Fintype.card X := by
    calc
      _ ≤ 𝔼 z : X, (δ ^ 2 / 2 + if x = z then 1 else 0) := by
        refine expect_le_expect fun z _ ↦ ?_
        split_ifs with hxz
        · refine expect_le univ_nonempty fun y _ ↦ ?_
          unfold hit
          split <;> linarith [sq_nonneg δ]
        · rw [add_zero]
          exact (bad x z hxz).le
      _ = _ := by
        rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
          Fintype.sum_ite_eq]
  have := lower.trans (expect_le univ_nonempty fun x _ ↦ upper x)
  linarith

/-- A dense set of tuples contains two independent choices per coordinate
once the alphabet is sufficiently large. -/
private lemma box (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℝ, ∀ (X : Type) [Fintype X] [Nonempty X], N < Fintype.card X →
      ∀ P : (Fin n → X) → Prop, δ ≤ 𝔼 u, hit (P u) →
        ∃ t : Fin n → Bool → X, (∀ i, Function.Injective (t i)) ∧
          ∀ b : Word (Fin n), P (fun i ↦ t i (b i)) := by
  induction n generalizing δ with
  | zero =>
    refine ⟨0, ?_⟩
    intro X _ _ _ P hP
    obtain ⟨u, -, hu⟩ := exists_lt_of_lt_expect univ_nonempty (hδ.trans_le hP)
    have hu' : P u := by
      by_contra hn
      simp [hit, hn] at hu
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun b ↦ ?_⟩
    exact (congrArg P (Subsingleton.elim u _)).mp hu'
  | succ n ih =>
    have hp : 0 < δ ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := ih _ hp
    refine ⟨max N (1 / (δ ^ 2 / 2)), ?_⟩
    intro X _ _ hX P hP
    obtain ⟨hN', hc⟩ := max_lt_iff.mp hX
    have hc' : 1 / (Fintype.card X : ℝ) < δ ^ 2 / 2 :=
      (one_div_lt (by positivity) hp).mpr hc
    let e := Fin.consEquiv (n := n) (fun _ ↦ X)
    have h : δ ≤ 𝔼 x, 𝔼 u, hit (P (e (x, u))) := by
      rw [← expect_product', univ_product_univ]
      exact hP.trans_eq (Fintype.expect_equiv e _ (fun v ↦ hit (P v)) (fun _ ↦ rfl)).symm
    obtain ⟨x, z, hxz, hQ⟩ := slices hδ hc' (fun x u ↦ P (e (x, u))) h
    obtain ⟨t, ht, htP⟩ := hN X hN' (fun u ↦ P (e (x, u)) ∧ P (e (z, u))) hQ
    let T : Fin (n + 1) → Bool → X := Fin.cons (fun c ↦ cond c x z) t
    refine ⟨T, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro a b hab
        cases a <;> cases b <;> simp [T, hxz, hxz.symm] at hab ⊢
      | succ i => simpa only [T, Fin.cons_succ] using ht i
    · intro b
      let u := fun i : Fin n ↦ t i (b i.succ)
      have he : (fun i ↦ T i (b i)) = e (cond (b 0) x z, u) := by
        funext i
        cases i using Fin.cases <;> simp [T, e, u]
      rw [he]
      have hu := htP (fun i ↦ b i.succ)
      cases b 0
      · exact hu.2
      · exact hu.1

/-- Every Boolean function of a single bit is affine on that bit. -/
private lemma linear_bit {a : Finset ℕ → Bool} (ha : Linear (fun v ↦ val (a v)))
    (p : Bool → Bool) : Linear (fun v ↦ val (p (a v))) := by
  have h : (fun v ↦ val (p (a v))) =
      fun v ↦ val (p false) + (val (p true) - val (p false)) * val (a v) := by
    funext v
    cases a v <;> simp [val]
  rw [h]
  exact (Linear.const _).add (ha.smul _)

end Box

open Classical in
/-- In a sufficiently enlarged cube, every dense set contains a copy of
our original cube given by two distinct block words along each axis. -/
theorem dense (B : Type) [Fintype B] (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ S : Finset (Word (B × Fin m)),
      δ * (Fintype.card (Word (B × Fin m)) : ℝ) ≤ S.card →
      ∃ f : Word B → Word (B × Fin m), (∀ a, f a ∈ S) ∧
       (∀ a b i, (∀ j, f a (i,j) = f b (i,j)) ↔ a i = b i) ∧
       ∀ {g : Word (B × Fin m) → ℕ}, Flat g → Flat (fun a ↦ g (f a)) := by
  obtain ⟨N, hN⟩ := Box.box (Fintype.card B) δ hδ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt N (by norm_num : (1 : ℝ) < 2)
  have hc : N < (Fintype.card (Word (Fin m)) : ℝ) := by
    simpa [Word, Fintype.card_fun] using hm
  refine ⟨m, ?_⟩
  intro S hS
  let e := Fintype.equivFin B
  let E := (e.symm.arrowCongr (Equiv.refl (Word (Fin m)))).trans (Equiv.curry B (Fin m) Bool).symm
  have h : δ ≤ 𝔼 u, Box.hit (E u ∈ S) := by
    rw [Fintype.expect_equiv E _ (fun w ↦ if w ∈ S then (1 : ℝ) else 0)
        (fun _ ↦ by unfold Box.hit; congr 1),
      Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity), sum_boole,
      filter_mem_eq_inter, univ_inter]
    exact hS
  obtain ⟨t, ht, hbox⟩ := hN (Word (Fin m)) hc (fun u ↦ E u ∈ S) h
  let f (a : Word B) (ij : B × Fin m) := t (e ij.1) (a ij.1) ij.2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a
    have he : f a = E (fun k ↦ t k (a (e.symm k))) := by
      funext ⟨i, j⟩
      change t (e i) (a i) j = t (e i) (a (e.symm (e i))) j
      rw [e.symm_apply_apply]
    rw [he]
    exact hbox (fun k ↦ a (e.symm k))
  · intro a b i
    exact ⟨fun hab ↦ ht (e i) (funext hab),
      fun hab j ↦ congrArg (fun c ↦ t (e i) c j) hab⟩
  · intro g hg a ha
    apply hg (fun v ↦ f (a v))
    rintro ⟨i, j⟩
    exact Box.linear_bit (ha i) (fun c ↦ t (e i) c j)

end Erdos172.Cube

/-!
# A logarithmic mean and a sieve estimate

We use a fixed ultrafilter extending `atTop` to take the limit of harmonic
averages. An additive error bounded independently of the cut-off disappears
under this normalization, both in changing variables along an arithmetic
progression and in counting multiples of primes.
-/

namespace Erdos172.Avg

open Filter Finset Topology

def Bd (f : ℕ → ℝ) := ∃ B : ℝ, ∀ x, |f x| ≤ B

variable {f g : ℕ → ℝ}

namespace LogMean

private noncomputable def S (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ x ∈ Ioc 0 N, f x / x

private noncomputable def D (N : ℕ) : ℝ := ∑ x ∈ Ioc 0 N, (1 : ℝ) / x

private noncomputable def M (f : ℕ → ℝ) (N : ℕ) : ℝ := S f N / D N

private lemma S_split (f : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    S f N = S f k + ∑ x ∈ Ioc k N, f x / x :=
  (sum_Ioc_consecutive (fun x ↦ f x / x) k.zero_le hk).symm

private lemma S_const (a : ℝ) (N : ℕ) : S (fun _ ↦ a) N = a * D N := by
  simp only [S, D, mul_sum, ← mul_div_assoc, mul_one]

private lemma S_mul (a : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    S (fun x ↦ a * f x) N = a * S f N := by
  simp only [S, mul_sum, mul_div_assoc]

private lemma D_nonneg (N : ℕ) : 0 ≤ D N :=
  sum_nonneg fun _ _ ↦ by positivity

private lemma D_atTop : Tendsto D atTop atTop := by
  refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr' (.of_forall fun n ↦ ?_)
  rw [D, ← Icc_add_one_left_eq_Ioc, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm]

private lemma D_pos : ∀ᶠ N in (hyperfilter ℕ), 0 < D N :=
  (D_atTop.eventually (eventually_gt_atTop 0)).filter_mono Nat.hyperfilter_le_atTop

end LogMean

open LogMean

noncomputable def μ : (ℕ → ℝ) → ℝ := fun f ↦ limUnder (hyperfilter ℕ) (M f)

namespace LogMean

private lemma tendsto_mean (hf : Bd f) : Tendsto (M f) (hyperfilter ℕ) (𝓝 (μ f)) := by
  obtain ⟨B, hB⟩ := hf
  refine tendsto_nhds_limUnder ?_
  have h : Set.Icc (-B) B ∈ Ultrafilter.map (M f) (hyperfilter ℕ) := by
    apply Ultrafilter.mem_map.mpr
    change ∀ᶠ N in (hyperfilter ℕ), M f N ∈ Set.Icc (-B) B
    filter_upwards [D_pos] with N hN
    rw [Set.mem_Icc, ← abs_le, M, abs_div, abs_of_pos hN, div_le_iff₀ hN, ← S_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hB i) (Nat.cast_nonneg i)
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨l, hl⟩

/-- Bounded errors in the numerator are immaterial to comparison of means. -/
private lemma mu_le_of_sum_le (hf : Bd f) (hg : Bd g) (C : ℝ)
    (h : ∀ᶠ N in atTop, S f N ≤ S g N + C) : μ f ≤ μ g := by
  have h' := (tendsto_mean hg).add ((D_atTop.const_div_atTop C).mono_left Nat.hyperfilter_le_atTop)
  rw [add_zero] at h'
  apply le_of_tendsto_of_tendsto (tendsto_mean hf) h'
  filter_upwards [h.filter_mono Nat.hyperfilter_le_atTop] with N hN
  change S f N / D N ≤ S g N / D N + C / D N
  rw [← add_div]
  exact div_le_div_of_nonneg_right hN (D_nonneg N)

end LogMean

lemma mu_const (a : ℝ) : μ (fun _ ↦ a) = a := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [D_pos] with N hN
  rw [M, S_const, mul_div_cancel_right₀ _ hN.ne']

lemma mu_add (hf : Bd f) (hg : Bd g) : μ (fun x ↦ f x + g x) = μ f + μ g := by
  apply Tendsto.limUnder_eq
  refine ((tendsto_mean hf).add (tendsto_mean hg)).congr' (.of_forall fun N ↦ ?_)
  simp only [M, S, add_div, sum_add_distrib]

lemma mu_mul (a : ℝ) (hf : Bd f) : μ (fun x ↦ a * f x) = a * μ f := by
  apply Tendsto.limUnder_eq
  refine ((tendsto_mean hf).const_mul a).congr' (.of_forall fun N ↦ ?_)
  rw [M, M, S_mul, mul_div_assoc]

lemma mu_mono (hf : Bd f) (hg : Bd g) (h : ∀ᶠ x in Filter.atTop, f x ≤ g x) : μ f ≤ μ g := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  apply mu_le_of_sum_le hf hg (S f k - S g k)
  filter_upwards [eventually_ge_atTop k] with N hN
  rw [S_split f hN, S_split g hN]
  have hle : (∑ x ∈ Ioc k N, f x / x) ≤ ∑ x ∈ Ioc k N, g x / x := by
    refine sum_le_sum fun x hx ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg x)
    exact hk x (mem_Ioc.mp hx).1.le
  linarith

namespace LogMean

private lemma mu_eq_of_sum_close (hf : Bd f) (hg : Bd g) (C : ℝ)
    (h : ∀ᶠ N in atTop, |S f N - S g N| ≤ C) : μ f = μ g := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add', eventually_and] at h
  exact le_antisymm (mu_le_of_sum_le hf hg C h.1) (mu_le_of_sum_le hg hf C h.2)

private lemma summable_sq : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

private noncomputable def residue (f : ℕ → ℝ) (a b y : ℕ) : ℝ :=
  if y % a = b % a then f y else 0

/-- The positive parameters through `N` describe exactly the part of the
residue class in `(b, a*N+b]`. -/
private lemma sum_residue (f : ℕ → ℝ) {a : ℕ} (ha : 0 < a) (b N : ℕ) :
    (∑ x ∈ Ioc 0 N, f (a*x+b) / ↑(a*x+b)) =
      S (residue f a b) (a*N+b) - S (residue f a b) b := by
  rw [S_split _ (Nat.le_add_left b (a*N)), add_sub_cancel_left]
  simp only [residue, ite_div, zero_div, ← sum_filter]
  refine sum_bij (fun x _ ↦ a*x+b) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    obtain ⟨hpos, hle⟩ := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_add_of_pos_left (Nat.mul_pos ha hpos),
      Nat.add_le_add_right (Nat.mul_le_mul_left a hle) b⟩, Nat.mul_add_mod_self_left a x b⟩
  · exact fun _ _ _ _ e ↦ Nat.mul_left_cancel ha (Nat.add_right_cancel e)
  · intro y hy
    obtain ⟨hy, hmod⟩ := mem_filter.mp hy
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hy
    obtain ⟨x, hx⟩ := (Nat.modEq_iff_exists_eq_add (n := a) hlo.le).mp hmod.symm
    rw [add_comm] at hx
    subst y
    refine ⟨x, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero fun e ↦ by simp [e] at hlo
    · exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hhi) ha

/-- The weight discrepancy is bounded by a summable function. -/
private lemma weight_change {B z : ℝ} (hz : |z| ≤ B) {a n : ℕ}
    (ha : 0 < a) (hn : 0 < n) (b : ℕ) :
    |z / n - (a : ℝ) * (z / ↑(a*n+b))| ≤ B * b * (1 / (n : ℝ) ^ 2) := by
  have hle : (n : ℝ) ≤ ↑(a*n+b) :=
    Nat.cast_le.mpr ((Nat.le_mul_of_pos_left n ha).trans (Nat.le_add_right _ _))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB := (abs_nonneg z).trans hz
  have e : z / n - (a : ℝ) * (z / ↑(a*n+b)) = z * b / (n * (↑(a*n+b) : ℝ)) := by
    have hd := hn'.trans_le hle
    field_simp
    push_cast
    ring
  rw [e, abs_div, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast,
    ← mul_div_assoc, mul_one]
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))
    (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_left hle hn'.le

private lemma S_change {B : ℝ} (hf : ∀ x, |f x| ≤ B) {a : ℕ} (ha : 0 < a) (b N : ℕ) :
    |S (fun x ↦ f (a*x+b)) N - (a : ℝ) * (S (residue f a b) (a*N+b) - S (residue f a b) b)| ≤
      B * b * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  rw [← sum_residue f ha, mul_sum, S, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, B * b * (1 / (n : ℝ) ^ 2) :=
      sum_le_sum fun n hn ↦ weight_change (hf _) ha (mem_Ioc.mp hn).1 b
    _ ≤ _ := by
      rw [← mul_sum]
      have hB := (abs_nonneg _).trans (hf 0)
      exact mul_le_mul_of_nonneg_left
        (summable_sq.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)

/-- Moving the cut-off by a bounded factor changes the numerator by `O(1)`. -/
private lemma S_cutoff {B : ℝ} (hf : ∀ x, |f x| ≤ B) {N m C : ℕ}
    (hN : 0 < N) (hm : N ≤ m) (hC : m ≤ C * N) : |S f m - S f N| ≤ (C : ℝ) * B := by
  have hB := (abs_nonneg _).trans (hf 0)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [S_split f hm, add_sub_cancel_left]
  calc
    _ ≤ ∑ _x ∈ Ioc N m, B / N := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx ↦ ?_)
      rw [abs_div, Nat.abs_cast]
      exact div_le_div₀ hB (hf x) hN' (Nat.cast_le.mpr (mem_Ioc.mp hx).1.le)
    _ = (↑(m-N) : ℝ) * (B / N) := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
    _ ≤ (C : ℝ) * N * (B / N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.sub_le m N).trans hC
    _ = _ := by field_simp

end LogMean

lemma mu_affine (hf : Bd f) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    μ (fun x ↦ f (a*x+b)) = a * μ (fun x ↦ if x % a = b % a then f x else 0) := by
  obtain ⟨B, hB⟩ := hf
  let r := residue f a b
  have hr : ∀ x, |r x| ≤ B := by
    intro x
    dsimp [r, residue]
    split
    · exact hB x
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hB 0)
  have hr' : Bd (fun x ↦ (a : ℝ) * r x) := by
    refine ⟨a * B, fun x ↦ ?_⟩
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hr x) (Nat.cast_nonneg _)
  change _ = (a : ℝ) * μ r
  rw [← mu_mul (a : ℝ) ⟨B, hr⟩]
  apply mu_eq_of_sum_close ⟨B, fun x ↦ hB _⟩ hr'
    (B * b * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) + a * (↑(a+b) * B + |S r b|))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hlo : N ≤ a*N+b := (Nat.le_mul_of_pos_left N ha).trans (Nat.le_add_right _ _)
  have hhi : a*N+b ≤ (a+b)*N := by
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN) _
  rw [S_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (S_change hB ha b N) ?_)
  rw [← mul_sub, abs_mul, Nat.abs_cast, sub_right_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (S_cutoff hr hN hlo hhi) le_rfl)) (Nat.cast_nonneg _)

noncomputable def tail (a H n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, if H < p ∧ ¬p ∣ a then (p:ℝ)⁻¹ else 0

namespace LogMean

private lemma small_squares {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, H < p) →
      ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ ε ^ 2 := by
  obtain ⟨T, hT⟩ := summable_iff_vanishing_norm.mp summable_sq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨T.sup id, fun P hP ↦ ?_⟩
  have h : Disjoint P T := disjoint_left.mpr fun {p} hp hp' ↦
    (hP p hp).not_ge (le_sup (f := id) hp')
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hT P h).le)

/-- If `p` and `a` are coprime, each block of length `p` has at most one solution. -/
private lemma quotient_injective {a p : ℕ} (hcop : p.Coprime a) (b : ℕ) (X : Finset ℕ) :
    Set.InjOn (fun x ↦ x / p) ↑(X.filter fun x ↦ p ∣ a*x+b) := by
  intro x hx y hy he
  change x / p = y / p at he
  have hx' : a*x+b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2
  have hy' : a*y+b ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2
  have hxy : x % p = y % p := Nat.ModEq.cancel_left_of_coprime hcop
    (Nat.ModEq.add_right_cancel' b (hx'.trans hy'.symm))
  calc
    x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
    _ = y % p + p * (y / p) := by rw [hxy, he]
    _ = y := Nat.mod_add_div y p

private noncomputable def blockWeight (a b q : ℕ) : ℝ :=
  if q = 0 then (a : ℝ) + b else 1 / q

/-- In the initial block use `p ≤ a*x+b ≤ (a+b)*x`. -/
private lemma block_bound {a b p x : ℕ} (ha : 0 < a) (hx : 0 < x) (hd : p ∣ a*x+b) :
    (p : ℝ) / x ≤ blockWeight a b (x / p) := by
  unfold blockWeight
  split
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hx)]
    have hle : a*x+b ≤ (a+b)*x := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b hx) _
    exact_mod_cast (Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos ha hx) b) hd).trans hle
  · rename_i hq
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)),
      one_mul]
    exact_mod_cast Nat.mul_div_le x p

private lemma sum_divisible {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hpa : ¬p ∣ a) (b N : ℕ) :
    (∑ x ∈ Ioc 0 N with p ∣ a*x+b, (p : ℝ) / x) ≤ (a : ℝ) + b + D N := by
  let X := (Ioc 0 N).filter (fun x ↦ p ∣ a*x+b)
  calc
    _ ≤ ∑ x ∈ X, blockWeight a b (x / p) := by
      refine sum_le_sum fun x hx ↦ ?_
      obtain ⟨hx, hd⟩ := mem_filter.mp hx
      exact block_bound ha (mem_Ioc.mp hx).1 hd
    _ = ∑ q ∈ X.image (fun x ↦ x / p), blockWeight a b q :=
      (sum_image (quotient_injective (hp.coprime_iff_not_dvd.mpr hpa) b (Ioc 0 N))).symm
    _ ≤ ∑ q ∈ Icc 0 N, blockWeight a b q := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
        exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.div_le_self x p).trans
          (mem_Ioc.mp (mem_filter.mp hx).1).2⟩
      · intro q _ _
        unfold blockWeight
        split <;> positivity
    _ = _ := by
      rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
      refine congrArg₂ (· + ·) (if_pos rfl) (sum_congr rfl fun q hq ↦ ?_)
      exact if_neg (mem_Ioc.mp hq).1.ne'

/-- Interchange the finite sums over `x` and `p`. Each prime contributes at
most `(a+b+D N)/p²`, so the cut-off for the square series suffices. -/
private lemma tail_sum {ε : ℝ} {H a : ℕ}
    (hH : ∀ P : Finset ℕ, (∀ p ∈ P, H < p) → ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ ε ^ 2)
    (ha : 0 < a) (b N : ℕ) :
    S (fun x ↦ tail a H (a*x+b)) N ≤ ((a : ℝ) + b + D N) * ε ^ 2 := by
  let P := (Ioc 0 N).biUnion (fun x ↦
    (a*x+b).primeFactors.filter fun p ↦ H < p ∧ ¬p ∣ a)
  have hP : ∀ p ∈ P, p.Prime ∧ H < p ∧ ¬p ∣ a := by
    intro p hp
    obtain ⟨x, _, h⟩ := mem_biUnion.mp hp
    obtain ⟨hprime, h⟩ := mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hprime, h⟩
  calc
    _ ≤ ∑ p ∈ P, ∑ x ∈ Ioc 0 N with p ∣ a*x+b, (p : ℝ)⁻¹ / x := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun x hx ↦ ?_
      dsimp only
      rw [tail, ← sum_filter, sum_div, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
      exact fun p hp ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hp⟩,
        Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
    _ ≤ ∑ p ∈ P, ((a : ℝ) + b + D N) * (1 / (p : ℝ) ^ 2) := by
      refine sum_le_sum fun p h ↦ ?_
      obtain ⟨hp, _, hpa⟩ := hP p h
      calc
        _ = (∑ x ∈ Ioc 0 N with p ∣ a*x+b, (p : ℝ) / x) * (1 / (p : ℝ) ^ 2) := by
          rw [sum_mul]
          refine sum_congr rfl fun x hx ↦ ?_
          have hp' := hp.pos
          have hx' := (mem_Ioc.mp (mem_filter.mp hx).1).1
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_divisible ha hp hpa b N) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hH P fun p hp ↦ (hP p hp).2.1)
        (add_nonneg (by positivity) (D_nonneg N))

end LogMean

lemma mu_tail {ε : ℝ} (hε : 0 < ε) : ∃ H : ℕ, ∀ a : ℕ, 0 < a → ∀ b : ℕ,
    μ (fun x ↦ if ε ≤ tail a H (a*x+b) then (1:ℝ) else 0) ≤ ε := by
  obtain ⟨H, hH⟩ := small_squares hε
  refine ⟨H, fun a ha b ↦ ?_⟩
  let bad := fun x ↦ if ε ≤ tail a H (a*x+b) then (1 : ℝ) else 0
  have hbad : Bd bad := by
    refine ⟨1, fun x ↦ ?_⟩
    unfold bad
    split <;> norm_num
  refine (mu_le_of_sum_le hbad (g := fun _ ↦ ε) ⟨|ε|, fun _ ↦ le_rfl⟩
    (ε * ((a : ℝ) + b)) ?_).trans (mu_const ε).le
  refine .of_forall fun N ↦ ?_
  rw [S_const]
  apply le_of_mul_le_mul_left _ hε
  calc
    ε * S bad N ≤ S (fun x ↦ tail a H (a*x+b)) N := by
      rw [S, mul_sum]
      refine sum_le_sum fun x _ ↦ ?_
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold bad
      split
      · rename_i h
        rwa [mul_one]
      · dsimp only
        rw [mul_zero, tail]
        exact sum_nonneg fun _ _ ↦ by split <;> positivity
    _ ≤ _ := tail_sum hH ha b N
    _ = ε * (ε * D N + ε * ((a : ℝ) + b)) := by ring

end Erdos172.Avg

/-! # Arithmetic parameters for the affine array construction -/

namespace Erdos172
namespace Avg

open Classical in
noncomputable def prob (P : ℕ → Prop) : ℝ := μ (fun n ↦ if P n then (1:ℝ) else 0)

/-- Sum of reciprocal prime divisors. -/
noncomputable def mass (m : ℕ) : ℝ := ∑ p ∈ m.primeFactors, (p:ℝ)⁻¹

def Clean (L : ℕ) (η : ℝ) (x : ℕ) : Prop :=
  1 < x ∧ Nat.ModEq L x 1 ∧ mass x ≤ η

end Avg
end Erdos172

/-!
# A two-stage sieve for affine patterns

First fix the step parameter `t`, keeping its large prime factors of small total
reciprocal weight. For this fixed `t`, sieve the base parameter `k`. A prime
common to two distinct pattern entries must divide `t`, so it suffices to
exclude a further finite set of residue classes in this second sieve.
-/

namespace Erdos172.Avg

namespace Sieve

open Filter Finset

/-! ## Finite unions and selection for the logarithmic mean -/

private lemma bd_const (c : ℝ) : Bd (fun _ ↦ c) := ⟨|c|, fun _ ↦ le_rfl⟩

private lemma bd_add {f g : ℕ → ℝ} (hf : Bd f) (hg : Bd g) : Bd (fun x ↦ f x + g x) := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  exact ⟨B+C, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

private lemma bd_unit {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Bd f := by
  refine ⟨1, fun x ↦ ?_⟩
  rw [abs_of_nonneg (hf x).1]
  exact (hf x).2

private lemma mean_sum {A : Type} (s : Finset A) (f : A → ℕ → ℝ) (hf : ∀ a, Bd (f a)) :
    Bd (fun x ↦ ∑ a ∈ s, f a x) ∧ μ (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, μ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨bd_const 0, mu_const 0⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact ⟨bd_add (hf a) ih.1, (mu_add (hf a) ih.1).trans (congrArg (μ (f a) + ·) ih.2)⟩

open Classical in
private noncomputable def flag (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1 else 0

private lemma flag_unit (P : ℕ → Prop) (x : ℕ) : 0 ≤ flag P x ∧ flag P x ≤ 1 := by
  unfold flag
  split <;> norm_num

private lemma bd_flag (P : ℕ → Prop) : Bd (flag P) := bd_unit (flag_unit P)

private lemma prob_unit (P : ℕ → Prop) : 0 ≤ prob P ∧ prob P ≤ 1 := by
  constructor
  · exact (mu_const 0).symm.le.trans (mu_mono (bd_const 0) (bd_flag P)
      (.of_forall fun x ↦ (flag_unit P x).1))
  · exact (mu_mono (bd_flag P) (bd_const 1)
      (.of_forall fun x ↦ (flag_unit P x).2)).trans (mu_const 1).le

private lemma prob_eq (P : ℕ → Prop) [DecidablePred P] :
    prob P = μ (fun x ↦ if P x then (1:ℝ) else 0) := by
  unfold prob
  refine congrArg μ (funext fun x ↦ ?_)
  by_cases hx : P x <;> simp [hx]

private lemma prob_mono {P Q : ℕ → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  refine mu_mono (bd_flag P) (bd_flag Q) (.of_forall fun x ↦ ?_)
  by_cases hx : P x
  · simp [hx, h x hx]
  · rw [if_neg hx]
    exact (flag_unit Q x).1

private lemma prob_or (P Q : ℕ → Prop) :
    prob (fun x ↦ P x ∨ Q x) ≤ prob P + prob Q := by
  refine le_trans (mu_mono (bd_flag _) (bd_add (bd_flag P) (bd_flag Q)) ?_)
    (mu_add (bd_flag P) (bd_flag Q)).le
  refine .of_forall fun x ↦ ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [flag, hp, hq]

private lemma prob_cover {A : Type} (s : Finset A) (P : A → ℕ → Prop) {Q : ℕ → Prop}
    (h : ∀ x, Q x → ∃ a ∈ s, P a x) : prob Q ≤ ∑ a ∈ s, prob (P a) := by
  obtain ⟨hb, hsum⟩ := mean_sum s (fun a ↦ flag (P a)) (fun a ↦ bd_flag _)
  refine le_trans (mu_mono (bd_flag Q) hb (.of_forall fun x ↦ ?_)) hsum.le
  have hnn : ∀ a ∈ s, 0 ≤ flag (P a) x := fun a _ ↦ (flag_unit (P a) x).1
  by_cases hx : Q x
  · obtain ⟨a, ha, hax⟩ := h x hx
    refine le_trans ?_ (single_le_sum hnn ha)
    simp [flag, hx, hax]
  · rw [if_neg hx]
    exact sum_nonneg hnn

/-- Discarding the bad event and any fixed initial segment costs at most half
of the guaranteed average. -/
private lemma select {A : Type} [Fintype A] [Nonempty A] {α : ℝ} (hα : 0 < α)
    (f : A → ℕ → ℝ) (hf : ∀ a x, 0 ≤ f a x ∧ f a x ≤ 1)
    (hmean : α * Fintype.card A ≤ ∑ a, μ (f a)) {bad : ℕ → Prop}
    (hbad : prob bad < α / 2) (N : ℕ) :
    ∃ x, N < x ∧ ¬bad x ∧ α / 2 * Fintype.card A ≤ ∑ a, f a x := by
  let n : ℝ := Fintype.card A
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hb, hsum⟩ := mean_sum univ f (fun a ↦ bd_unit (hf a))
  have hcost : Bd (fun x ↦ n * flag bad x) := by
    refine ⟨n, fun x ↦ ?_⟩
    rw [abs_mul, abs_of_pos hn, abs_of_nonneg (flag_unit bad x).1]
    exact mul_le_of_le_one_right hn.le (flag_unit bad x).2
  by_contra h
  have hle : μ (fun x ↦ ∑ a, f a x) ≤ μ (fun x ↦ α / 2 * n + n * flag bad x) := by
    apply mu_mono hb (bd_add (bd_const _) hcost)
    filter_upwards [eventually_gt_atTop N] with x hx
    by_cases hx' : bad x
    · rw [flag, if_pos hx', mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      calc
        ∑ a, f a x ≤ ∑ _ : A, (1:ℝ) := sum_le_sum fun a _ ↦ (hf a x).2
        _ = n := by simp [n]
    · rw [flag, if_neg hx', mul_zero, add_zero]
      exact le_of_not_ge fun h' ↦ h ⟨x, hx, hx', h'⟩
  rw [hsum, mu_add (bd_const _) hcost, mu_const, mu_mul n (bd_flag bad)] at hle
  change α * n ≤ _ at hmean
  change μ (flag bad) < α / 2 at hbad
  linarith only [hmean.trans hle, mul_lt_mul_of_pos_left hbad hn]

/-! ## Cost of discarding residue classes -/

private lemma prob_residue {p : ℕ} (hp : 0 < p) (y : ℕ) :
    prob (fun k ↦ k % p = y % p) = (p:ℝ)⁻¹ := by
  rw [prob_eq]
  exact eq_inv_of_mul_eq_one_right ((mu_affine (bd_const 1) hp y).symm.trans (mu_const 1))

/-- The solutions are contained in one residue class, possibly vacuously. -/
private lemma prob_dvd {p D : ℕ} (hp : 0 < p) (hc : p.Coprime D) (c : ℕ) :
    prob (fun k ↦ p ∣ D*k+c) ≤ (p:ℝ)⁻¹ := by
  suffices ∃ y : ℕ, ∀ k, p ∣ D*k+c → k % p = y % p by
    obtain ⟨y, hy⟩ := this
    exact (prob_mono hy).trans (prob_residue hp y).le
  by_cases h : ∃ k, p ∣ D*k+c
  · obtain ⟨y, hy⟩ := h
    refine ⟨y, fun k hk ↦ ?_⟩
    exact Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' c (hk.modEq_zero_nat.trans hy.zero_modEq_nat))
  · exact ⟨0, fun k hk ↦ (h ⟨k, hk⟩).elim⟩

private lemma prob_not_coprime {R D : ℕ} (hR : 0 < R) (hRD : R.Coprime D) (c : ℕ) :
    prob (fun k ↦ ¬(D*k+c).Coprime R) ≤ mass R := by
  calc
    _ ≤ ∑ p ∈ R.primeFactors, prob (fun k ↦ p ∣ D*k+c) := by
      refine prob_cover R.primeFactors (fun p k ↦ p ∣ D*k+c) (fun k hk ↦ ?_)
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := (D*k+c).gcd R) hk
      obtain ⟨hq, hr⟩ := Nat.dvd_gcd_iff.mp hd
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hr, hR.ne'⟩, hq⟩
    _ ≤ mass R := by
      unfold mass
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact prob_dvd hp.pos (hRD.of_dvd_left hd) c

/-- A prime of `t` that can cause a collision, not already excluded by the
modulus `D`. -/
private def Shared (D H t n : ℕ) : Prop :=
  ∃ p ∈ t.primeFactors, H < p ∧ ¬p ∣ D ∧ p ∣ n

private lemma prob_shared (D H t c : ℕ) :
    prob (fun k ↦ Shared D H t (D*k+c)) ≤ tail 1 H t := by
  let s := t.primeFactors.filter fun p ↦ H < p ∧ ¬p ∣ D
  calc
    _ ≤ ∑ p ∈ s, prob (fun k ↦ p ∣ D*k+c) := by
      apply prob_cover s (fun p k ↦ p ∣ D*k+c)
      rintro k ⟨p, hp, hH, hD, hd⟩
      exact ⟨p, mem_filter.mpr ⟨hp, hH, hD⟩, hd⟩
    _ ≤ ∑ p ∈ s, (p:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, _, hD⟩ := mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact prob_dvd hprime.pos (hprime.coprime_iff_not_dvd.mpr hD) c
    _ ≤ tail 1 H t := by
      rw [tail, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
      intro p hp
      obtain ⟨hp, hH, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp, hH, (Nat.prime_of_mem_primeFactors hp).not_dvd_one⟩

/-- Enlarge the uniform tail cutoff if necessary to include all pattern indices. -/
private lemma cutoff_above {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∃ H : ℕ, N ≤ H ∧ ∀ D : ℕ, 0 < D → ∀ c : ℕ,
      prob (fun k ↦ ρ ≤ tail D H (D*k+c)) ≤ ρ := by
  obtain ⟨H, hH⟩ := mu_tail hρ
  refine ⟨max H N, le_max_right _ _, fun D hD c ↦ ?_⟩
  calc
    _ ≤ prob (fun k ↦ ρ ≤ tail D H (D*k+c)) := by
      refine prob_mono fun k hk ↦ hk.trans ?_
      unfold tail
      refine sum_le_sum fun p _ ↦ ?_
      by_cases hp : max H N < p ∧ ¬p ∣ D
      · rw [if_pos hp, if_pos ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩]
      · rw [if_neg hp]
        split <;> positivity
    _ ≤ ρ := by rw [prob_eq]; exact hH D hD c

private def Good (D H t R : ℕ) (ρ : ℝ) (n : ℕ) : Prop :=
  tail D H n < ρ ∧ n.Coprime R ∧ ¬Shared D H t n

private lemma prob_not_good {D H t R : ℕ} {ρ : ℝ} (c : ℕ)
    (hR : 0 < R) (hcop : R.Coprime D) (hmass : mass R ≤ ρ)
    (ht : tail 1 H t < ρ) (hcut : prob (fun k ↦ ρ ≤ tail D H (D*k+c)) ≤ ρ) :
    prob (fun k ↦ ¬Good D H t R ρ (D*k+c)) ≤ ρ + (ρ + ρ) := by
  simp only [Good, not_and_or, not_lt, not_not]
  refine (prob_or _ _).trans (add_le_add hcut ?_)
  exact (prob_or _ _).trans (add_le_add ((prob_not_coprime hR hcop c).trans hmass)
    ((prob_shared D H t c).trans ht.le))

/-! ## Arithmetic of the surviving patterns -/

private lemma large_prime {L H n p : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) (hn : n ≡ 1 [MOD L])
    (hp : p.Prime) (hd : p ∣ n) : H < p ∧ ¬p ∣ L := by
  have hL : ¬p ∣ L := fun h ↦ hp.not_dvd_one ((hn.dvd_iff h).mp hd)
  exact ⟨lt_of_not_ge fun h ↦ hL (hsmall p hp h), hL⟩

/-- Every prime of `n` contributes to the tail or divides `M`. -/
private lemma mass_le {L H M n : ℕ} (hM : 0 < M)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) (hn : n ≡ 1 [MOD L]) :
    mass n ≤ tail (L*M) H n + mass M := by
  have hextra : (∑ p ∈ n.primeFactors, if p ∣ M then (p:ℝ)⁻¹ else 0) ≤ mass M := by
    rw [← sum_filter, mass]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hM.ne'⟩
  refine le_trans ?_ (add_le_add le_rfl hextra)
  rw [mass, tail, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hH, hL⟩ := large_prime hsmall hn hp hd
  by_cases hm : p ∣ M <;> simp [hp.dvd_mul, hH, hL, hm]

/-- A common prime would force the indices to be congruent unless it divides
`t`. But the indices are smaller than the prime, and the latter case was sieved out. -/
private lemma coprime_entries {L M H t b i j : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) (hi : i ≤ H) (hj : j ≤ H) (hij : i ≠ j)
    (ht : 0 < t) (htM : t.Coprime M) (hn : b+L*t*i ≡ 1 [MOD L])
    (hgood : ¬Shared (L*M) H t (b+L*t*i)) : (b+L*t*i).Coprime (b+L*t*j) := by
  refine Nat.coprime_of_dvd fun p hp hpi hpj ↦ ?_
  obtain ⟨hH, hL⟩ := large_prime hsmall hn hp hpi
  have hcL := hp.coprime_iff_not_dvd.mpr hL
  have hpt : p ∣ t := by
    by_contra hpt
    have hc := hcL.mul_right (hp.coprime_iff_not_dvd.mpr hpt)
    have heq : i ≡ j [MOD p] := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel' b (hpi.modEq_zero_nat.trans hpj.zero_modEq_nat))
    exact hij (heq.eq_of_lt_of_lt (hi.trans_lt hH) (hj.trans_lt hH))
  have hD := hp.coprime_iff_not_dvd.mp (hcL.mul_right (htM.of_dvd_left hpt))
  exact hgood ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpt, ht.ne'⟩, hH, hD, hpi⟩

/-- One budget pays for both selections and for the final mass bound. -/
private lemma budget {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {n : ℕ} (hn : 0 < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ + ρ ≤ η ∧ ρ + ρ < δ/2 ∧ (n:ℝ) * (ρ + (ρ + ρ)) < δ/2/2 := by
  let ρ := min (η/2) (δ/(24*n))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hmul : ρ * (24*n) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · linarith only [show ρ ≤ η/2 from min_le_left _ _]
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    linarith only [hρ, hmul, mul_le_mul_of_nonneg_left hn' hρ.le]
  · linarith only [hmul, hδ]

end Sieve

open Sieve Finset

open Classical in
theorem sieve (A : Type) [Fintype A] [Nonempty A] (e : A → ℕ) (he : Function.Injective e)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℕ,
    ∀ (L M R r h : ℕ), 0 < L → 0 < M → 0 < R → (∀ p : ℕ, p.Prime → p ≤ H → p ∣ L) →
      Nat.ModEq L r 1 → R.Coprime (L*M) → mass M ≤ ρ → mass R ≤ ρ →
      ∀ f : A → ℕ → Prop,
        δ * Fintype.card A ≤ ∑ a : A,
          μ (fun t ↦ prob (fun k ↦ f a (r + L * (M*k + (h+e a)*t)))) →
        ∃ b s : ℕ,
          (∀ a, Clean L η (b+s*e a) ∧ Nat.Coprime (b+s*e a) R) ∧
          (∀ a a', a ≠ a' → Nat.Coprime (b+s*e a) (b+s*e a')) ∧
          (δ/4) * Fintype.card A ≤
            ∑ a : A, if f a (b+s*e a) then (1:ℝ) else 0 := by
  obtain ⟨ρ, hρ, hη', hcostT, hcostK⟩ := budget hδ hη (Fintype.card_pos (α := A))
  obtain ⟨H, hH, hcut⟩ := cutoff_above hρ (univ.sup e)
  have heH (a : A) : e a ≤ H := (le_sup (f := e) (mem_univ a)).trans hH
  refine ⟨ρ, hρ, H, ?_⟩
  intro L M R r h hL hM hR hsmall hr hcop hmM hmR f hmean
  -- Fix `t` without losing more than half the mean over `k`.
  have hbadT : prob (fun t ↦ ¬t.Coprime M ∨ ρ ≤ tail 1 H t) < δ/2 := by
    refine lt_of_le_of_lt ((prob_or _ _).trans (add_le_add ?_ ?_)) hcostT
    · simpa only [one_mul, add_zero] using
        (prob_not_coprime hM (Nat.coprime_one_right M) 0).trans hmM
    · simpa only [one_mul, add_zero] using hcut 1 Nat.one_pos 0
  obtain ⟨t, ht, htgood, hwin⟩ := select hδ
    (fun a t ↦ prob (fun k ↦ f a (r + L * (M*k + (h+e a)*t))))
    (fun _ _ ↦ prob_unit _) hmean hbadT 0
  simp only [not_or, not_not, not_le] at htgood
  obtain ⟨htM, htail⟩ := htgood
  -- Each of the progressions in `k` costs at most `3ρ` to sieve.
  let c (a : A) := r + L * ((h+e a)*t)
  have affine (a : A) (k : ℕ) : r + L * (M*k + (h+e a)*t) = L*M*k + c a := by
    unfold c
    ring
  simp only [affine] at hwin
  have hD := Nat.mul_pos hL hM
  have hbadK : prob (fun k ↦ ∃ a, ¬Good (L*M) H t R ρ (L*M*k + c a)) < δ/2/2 := by
    refine lt_of_le_of_lt ?_ hcostK
    calc
      _ ≤ ∑ a, prob (fun k ↦ ¬Good (L*M) H t R ρ (L*M*k + c a)) := by
        apply prob_cover univ (fun a k ↦ ¬Good (L*M) H t R ρ (L*M*k + c a))
        rintro k ⟨a, ha⟩
        exact ⟨a, mem_univ a, ha⟩
      _ ≤ ∑ _ : A, (ρ + (ρ + ρ)) := sum_le_sum fun a _ ↦
        prob_not_good (c a) hR hcop hmR htail (hcut _ hD (c a))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨k, hk, hkgood, hcount⟩ := select (half_pos hδ)
    (fun a ↦ flag (fun k ↦ f a (L*M*k + c a))) (fun _ ↦ flag_unit _) hwin hbadK 1
  -- Express the surviving values as a single affine pattern.
  let b := r + L * (M*k + h*t)
  have heq (a : A) : L*M*k + c a = b + L*t*e a := by
    dsimp [b, c]
    ring
  have hmod (a : A) : b + L*t*e a ≡ 1 [MOD L] := by
    rw [← heq, ← affine, Nat.ModEq, Nat.add_mul_mod_self_left]
    exact hr
  have good (a : A) : Good (L*M) H t R ρ (b + L*t*e a) := by
    rw [← heq]
    exact not_not.mp (fun hbad ↦ hkgood ⟨a, hbad⟩)
  refine ⟨b, L*t, ?_, ?_, ?_⟩
  · intro a
    refine ⟨⟨?_, hmod a, ?_⟩, (good a).2.1⟩
    · rw [← heq]
      exact hk.trans_le ((Nat.le_mul_of_pos_left k hD).trans (Nat.le_add_right _ _))
    · exact (mass_le hM hsmall (hmod a)).trans ((add_le_add (good a).1.le hmM).trans hη')
  · intro a a' haa
    exact coprime_entries hsmall (heH a) (heH a') (he.ne haa) ht htM (hmod a) (good a).2.2
  · simpa only [flag, heq, show δ/2/2 = δ/4 by ring] using hcount

end Erdos172.Avg

/-!
# Distribution of the affine array

The Chinese remainder theorem fixes the intercept and arranges that in row `a`
the two coefficients have common factor `d a`. After factoring it out, the
outer parameter selects the residue class of the inner progression uniformly.
-/

namespace Erdos172.Avg

open Finset

namespace Distribute

private lemma bd_const (c : ℝ) : Bd (fun _ ↦ c) := ⟨|c|, fun _ ↦ le_rfl⟩

private lemma mu_sum (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ i, Bd (f i)) :
    Bd (fun x ↦ ∑ i ∈ s, f i x) ∧ μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨bd_const 0, mu_const 0⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    refine ⟨?_, (mu_add (hf i) ih.1).trans (congrArg (μ (f i) + ·) ih.2)⟩
    obtain ⟨B, hB⟩ := hf i
    obtain ⟨C, hC⟩ := ih.1
    exact ⟨B+C, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

/-- Split a mean according to the residue of `b x`. -/
private lemma mu_split {N : ℕ} (hN : 0 < N) (b : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i, Bd (f i)) :
    μ (fun x ↦ f (b x % N) x) =
      ∑ i ∈ range N, μ (fun x ↦ if b x % N = i then f i x else 0) := by
  have hb (i : ℕ) : Bd (fun x ↦ if b x % N = i then f i x else 0) := by
    obtain ⟨B, hB⟩ := hf i
    refine ⟨B, fun x ↦ ?_⟩
    dsimp only
    split
    · exact hB x
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hB x)
  rw [← (mu_sum (range N) _ hb).2]
  refine congrArg μ (funext fun x ↦ ?_)
  simp [Nat.mod_lt _ hN]

/-- When `u` is a unit modulo `N`, each inner progression occurs on exactly
one residue class of the outer variable. -/
private lemma mu_pair {N u : ℕ} (hN : 0 < N) (hu : u.Coprime N)
    {f : ℕ → ℝ} (hf : Bd f) :
    μ (fun t ↦ μ (fun k ↦ f (N*k + u*t))) = μ f := by
  let g (i : ℕ) := μ (fun k ↦ f (N*k + i))
  have hreduce : μ (fun t ↦ μ (fun k ↦ f (N*k + u*t))) = μ (fun t ↦ g (u*t % N)) := by
    refine congrArg μ (funext fun t ↦ ?_)
    dsimp only [g]
    rw [mu_affine hf hN, mu_affine hf hN, Nat.mod_mod]
  refine hreduce.trans ((mu_split hN (fun t ↦ u*t) (fun i _ ↦ g i) (fun i ↦ bd_const _)).trans ?_)
  refine Eq.trans ?_ (mu_split hN (fun x ↦ x) (fun _ ↦ f) (fun _ ↦ hf)).symm
  refine sum_congr rfl fun i hi ↦ ?_
  have hiN := Nat.mod_eq_of_lt (mem_range.mp hi)
  obtain ⟨y, hy, hyi⟩ := Nat.chineseRemainder hu 0 i
  obtain ⟨v, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hy
  have hv : (u*v) % N = i := Eq.trans hyi hiN
  have hclass (t : ℕ) : (u*t) % N = i ↔ t % N = v % N := by
    rw [← hv]
    change u*t ≡ u*v [MOD N] ↔ t ≡ v [MOD N]
    exact ⟨Nat.ModEq.cancel_left_of_coprime hu.symm, Nat.ModEq.mul_left u⟩
  simp_rw [hclass]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)
  rw [← mu_affine (bd_const (g i)) hN v, mu_const]
  simpa only [hiN] using mu_affine hf hN i

private lemma prob_pair {D N u r z : ℕ} (hD : 0 < D) (hN : 0 < N) (hu : u.Coprime N)
    (hr : r ≡ z [MOD D]) (f : ℕ → Prop) :
    μ (fun t ↦ prob (fun k ↦ f (r + D * (N*k + u*t)))) = prob (fun k ↦ f (z + D*k)) := by
  classical
  let F (x : ℕ) : ℝ := if f x then 1 else 0
  have hF : Bd F := by
    refine ⟨1, fun x ↦ ?_⟩
    unfold F
    split <;> norm_num
  have hg : Bd (fun x ↦ F (D*x + r)) := by
    obtain ⟨B, hB⟩ := hF
    exact ⟨B, fun _ ↦ hB _⟩
  simp_rw [add_comm r, add_comm z]
  refine (mu_pair hN hu hg).trans ?_
  change μ (fun x ↦ F (D*x + r)) = μ (fun x ↦ F (D*x + z))
  rw [mu_affine hF hD, mu_affine hF hD, show r % D = z % D from hr]

/-- A common prime would divide both `h + e a` and `h + e b`, but it is
larger than both indices, so their congruence would imply equality. -/
private lemma coprime_shift {A : Type} {e d : A → ℕ} {L h : ℕ} (he : Function.Injective e)
    (hsmall : ∀ p : ℕ, p.Prime → (∃ a, p ≤ e a) → p ∣ L)
    (hdL : ∀ a, Nat.Coprime (d a) L) (hh : ∀ a, d a ∣ h + e a)
    {a b : A} (hne : b ≠ a) : Nat.Coprime (h + e a) (d b) := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ ?_
  have hpL := hp.coprime_iff_not_dvd.mp ((hdL b).of_dvd_left hpb)
  have hlt (j : A) : e j < p := lt_of_not_ge fun hj ↦ hpL (hsmall p hp ⟨j, hj⟩)
  have heq : e b ≡ e a [MOD p] := Nat.ModEq.add_left_cancel' h
    ((hpb.trans (hh b)).modEq_zero_nat.trans hpa.zero_modEq_nat)
  exact hne (he (heq.eq_of_lt_of_lt (hlt b) (hlt a)))

end Distribute

open Distribute

theorem distribute (A : Type) [Fintype A] (e : A → ℕ) (he : Function.Injective e)
    (L : ℕ) (hL : 0 < L) (hsmall : ∀ p : ℕ, p.Prime → (∃ a, p ≤ e a) → p ∣ L)
    (d z : A → ℕ) (hd : ∀ a, 0 < d a) (hdL : ∀ a, Nat.Coprime (d a) L)
    (hdd : ∀ a a', a ≠ a' → Nat.Coprime (d a) (d a'))
    (hz : ∀ a, Nat.ModEq L (z a) 1) :
    ∃ r h : ℕ, Nat.ModEq L r 1 ∧ ∀ a, ∀ f : ℕ → Prop,
      μ (fun t ↦ prob (fun k ↦ f (r + L * (((∏ j, d j)*k) + (h+e a)*t)))) =
      prob (fun k ↦ f (z a + L * d a * k)) := by
  classical
  have crt (w : A → ℕ) : ∃ x, ∀ a, x ≡ w a [MOD d a] := by
    obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset w d univ (fun a _ ↦ (hd a).ne')
      (fun {a} _ {b} _ hab ↦ hdd a b hab)
    exact ⟨x, fun a ↦ hx a (mem_univ a)⟩
  obtain ⟨r₀, hr₀⟩ := crt z
  have hc : Nat.Coprime (∏ j, d j) L := Nat.Coprime.prod_left fun j _ ↦ hdL j
  obtain ⟨r, hr, hrL⟩ := Nat.chineseRemainder hc r₀ 1
  obtain ⟨h, hh⟩ := crt (fun a ↦ d a * e a - e a)
  have hdiv (a : A) : d a ∣ h + e a := by
    refine Nat.modEq_zero_iff_dvd.mp (((hh a).add_right (e a)).trans ?_)
    rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (hd a))]
    exact (dvd_mul_right _ _).modEq_zero_nat
  refine ⟨r, h, hrL, fun a f ↦ ?_⟩
  have hrz : r ≡ z a [MOD L * d a] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (hdL a).symm).mp
      ⟨hrL.trans (hz a).symm, (hr.of_dvd (dvd_prod_of_mem d (mem_univ a))).trans (hr₀ a)⟩
  let N := ∏ j ∈ univ.erase a, d j
  have hN : 0 < N := prod_pos fun j _ ↦ hd j
  have hM : (∏ j, d j) = d a * N := (mul_prod_erase univ d (mem_univ a)).symm
  have hcop : Nat.Coprime (h + e a) N := Nat.Coprime.prod_right fun b hb ↦
    coprime_shift he hsmall hdL hdiv (mem_erase.mp hb).1
  obtain ⟨u, hu⟩ := hdiv a
  have huN : u.Coprime N := hcop.of_dvd_left (by rw [hu]; exact dvd_mul_left _ _)
  rw [hM, hu]
  simpa only [mul_add, mul_assoc] using prob_pair (Nat.mul_pos hL (hd a)) hN huN hrz f

end Erdos172.Avg

/-!
# Testing a family of rows along a common arithmetic progression

Overlapping rows prescribe compatible residues on the shared factors. We solve
one congruence per factor, then divide the translates by the row products.
-/

namespace Erdos172.Avg

noncomputable def row (n : ℕ) (m : ℕ → ℕ) : Finset ℕ := (Finset.range n).image m
noncomputable def pool {J : Type} (n : ℕ) (B : Finset J) (m : J → ℕ → ℕ) : Finset ℕ :=
  B.biUnion (fun j ↦ row n (m j))
noncomputable def volume (S : Finset ℕ) := ∏ x ∈ S, x

open Finset

namespace TestCRT

/-- Solve the congruences on `S` and modulo `L`, with an arbitrary lower bound. -/
private lemma large_crt {L : ℕ} {S : Finset ℕ} (hL : 0 < L)
    (hm : ∀ x ∈ S, 1 < x ∧ x ≡ 1 [MOD L])
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y)
    (a : ℕ → ℤ) (H : ℕ) :
    ∃ z : ℕ, H ≤ z ∧ z ≡ 1 [MOD L] ∧ ∀ x ∈ S, (z : ℤ) ≡ a x [ZMOD x] := by
  have hpos (x : ℕ) (hx : x ∈ S) : 0 < x := Nat.zero_lt_one.trans (hm x hx).1
  let r (x : ℕ) := (a x % (x : ℤ)).toNat
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r id S (fun x hx ↦ (hpos x hx).ne')
    (fun {x} hx {y} hy hne ↦ hcop x hx y hy hne)
  have hvol : volume S ≡ 1 [MOD L] := Nat.ModEq.prod_one fun x hx ↦ (hm x hx).2
  have hcopL : Nat.Coprime (volume S) L := hvol.gcd_eq.trans (Nat.gcd_one_left _)
  obtain ⟨t, ht, htL⟩ := Nat.chineseRemainder hcopL b 1
  let z := t + L * volume S * H
  have hzt : z ≡ t [MOD L * volume S] := Nat.add_mul_mod_self_left _ _ _
  refine ⟨z, ?_, (hzt.of_mul_right _).trans htL, fun x hx ↦ ?_⟩
  · have hv : 0 < volume S := prod_pos hpos
    exact (Nat.le_mul_of_pos_left H (Nat.mul_pos hL hv)).trans (Nat.le_add_left _ _)
  · have hz : z ≡ b [MOD volume S] := (hzt.of_mul_left _).trans ht
    have hxr : z ≡ r x [MOD x] := (hz.of_dvd (dvd_prod_of_mem id hx)).trans (hb x hx)
    refine (Int.natCast_modEq_iff.mpr hxr).trans ?_
    dsimp only [r]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hpos x hx).ne'))]
    exact Int.mod_modEq _ _

/-- A nonnegative translate divisible by all factors of a row has a natural
quotient, with unchanged residue modulo `L`. -/
private lemma factor_row {L : ℕ} {R : Finset ℕ} {t : ℤ} (ht : 0 ≤ t)
    (htL : t ≡ 1 [ZMOD L]) (hm : ∀ x ∈ R, x ≡ 1 [MOD L])
    (hcop : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Nat.Coprime x y)
    (hd : ∀ x ∈ R, (x : ℤ) ∣ t) :
    ∃ v : ℕ, v ≡ 1 [MOD L] ∧ (volume R : ℤ) * v = t := by
  have hdv : volume R ∣ t.toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg ht, volume, Nat.cast_prod]
    exact prod_dvd_of_coprime (fun {x} hx {y} hy hne ↦ (hcop x hx y hy hne).isCoprime) hd
  obtain ⟨v, hv⟩ := hdv
  have heq : (volume R : ℤ) * v = t := by
    rw [← Nat.cast_mul, ← hv, Int.toNat_of_nonneg ht]
  have hprod : volume R * v ≡ 1 [MOD L] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_mul, heq, Nat.cast_one]
    exact htL
  have hvol : volume R ≡ 1 [MOD L] := Nat.ModEq.prod_one hm
  refine ⟨v, ?_, heq⟩
  simpa only [one_mul] using (hvol.symm.mul_right v).trans hprod

private lemma translation {J : Type} {n L : ℕ} {B : Finset J} {m : J → ℕ → ℕ}
    {U : J → ℤ} (hL : 0 < L) (hb : B.Nonempty)
    (hm : ∀ x ∈ pool n B m, 1 < x ∧ Nat.ModEq L x 1)
    (hcop : ∀ x ∈ pool n B m, ∀ y ∈ pool n B m, x ≠ y → Nat.Coprime x y)
    (hU : ∀ j ∈ B, (L : ℤ) ∣ U j)
    (hmod : ∀ j ∈ B, ∀ k ∈ B, ∀ x ∈ row n (m j), x ∈ row n (m k) → (x : ℤ) ∣ U j - U k) :
    ∃ z : ℤ, ∀ j ∈ B, ∃ v : ℕ, v ≡ 1 [MOD L] ∧ (volume (row n (m j)) : ℤ) * v = z + U j := by
  classical
  -- Each shared modulus needs only one residue, independent of the chosen row.
  have hres (x : ℕ) (hx : x ∈ pool n B m) :
      ∃ a : ℤ, ∀ j ∈ B, x ∈ row n (m j) → a ≡ -U j [ZMOD x] := by
    obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp hx
    exact ⟨-U k, fun j hj hxj ↦ (Int.modEq_iff_dvd.mpr (hmod j hj k hk x hxj hxk)).neg⟩
  choose! a ha using hres
  obtain ⟨z, hz, hzL, hza⟩ := large_crt hL hm hcop a (B.sup' hb (fun j ↦ (-U j).toNat))
  refine ⟨z, fun j hj ↦ ?_⟩
  have hs : row n (m j) ⊆ pool n B m := subset_biUnion_of_mem (fun i ↦ row n (m i)) hj
  refine factor_row ?_ ?_ (fun x hx ↦ (hm x (hs hx)).2)
    (fun x hx y hy ↦ hcop x (hs hx) y (hs hy)) (fun x hx ↦ ?_)
  · exact neg_le_iff_add_nonneg.mp (Int.toNat_le.mp ((le_sup' (fun i ↦ (-U i).toNat) hj).trans hz))
  · simpa only [Nat.cast_one, add_zero] using
      (Int.natCast_modEq_iff.mpr hzL).add (hU j hj).modEq_zero_int
  · have hxz := (hza x (hs hx)).trans (ha x (hs hx) j hj hx)
    simpa only [sub_neg_eq_add] using hxz.symm.dvd

/-- If every parameter passes at least one test, the sum of the probabilities
is at least one. Average the pointwise lower bound on the sum of indicators. -/
private lemma cover {J : Type} {B : Finset J} (P : J → ℕ → Prop)
    (h : ∀ k, ∃ j ∈ B, P j k) : 1 ≤ ∑ j ∈ B, prob (P j) := by
  classical
  let F (j : J) (k : ℕ) := if P j k then (1 : ℝ) else 0
  have hb (j : J) (k : ℕ) : |F j k| ≤ 1 := by
    unfold F
    split <;> norm_num
  have hsum (s : Finset J) : Bd (fun k ↦ ∑ j ∈ s, F j k) ∧
      μ (fun k ↦ ∑ j ∈ s, F j k) = ∑ j ∈ s, prob (P j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact ⟨⟨|0|, fun _ ↦ le_rfl⟩, mu_const 0⟩
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      have hbj : Bd (F j) := ⟨1, hb j⟩
      refine ⟨?_, (mu_add hbj ih.1).trans (congrArg (prob (P j) + ·) ih.2)⟩
      obtain ⟨C, hC⟩ := ih.1
      exact ⟨1+C, fun k ↦ (abs_add_le _ _).trans (add_le_add (hb j k) (hC k))⟩
  rw [← (hsum B).2]
  refine (mu_const 1).symm.le.trans (mu_mono ⟨|1|, fun _ ↦ le_rfl⟩ (hsum B).1 ?_)
  refine .of_forall fun k ↦ ?_
  obtain ⟨j, hj, hp⟩ := h k
  calc
    (1 : ℝ) = F j k := (if_pos hp).symm
    _ ≤ ∑ i ∈ B, F i k := single_le_sum (f := fun i ↦ F i k)
      (fun i _ ↦ by unfold F; split <;> norm_num) hj

end TestCRT

/-- Translate the integer window test to progressions starting at `1` modulo `L`.
Dividing out a row leaves exactly the factors outside that row in the common step. -/
theorem testCRT {J : Type} (n L : ℕ) (hL : 0 < L) (B : Finset J) (hb : B.Nonempty)
    (m : J → ℕ → ℕ) (U : J → ℤ)
    (hm : ∀ x ∈ pool n B m, 1 < x ∧ Nat.ModEq L x 1)
    (hcop : ∀ x ∈ pool n B m, ∀ y ∈ pool n B m, x ≠ y → Nat.Coprime x y)
    (hinj : ∀ j ∈ B, Set.InjOn (m j) (Finset.range n))
    (hU : ∀ j ∈ B, (L:ℤ) ∣ U j)
    (hmod : ∀ j ∈ B, ∀ k ∈ B, ∀ x ∈ row n (m j), x ∈ row n (m k) → (x:ℤ) ∣ U j - U k)
    (f : J → ℕ → Prop)
    (hwin : ∀ z : ℤ, ∃ j ∈ B, ∀ q : ℕ,
      ((∏ i ∈ Finset.range n, m j i) : ℕ) * (q:ℤ) = z + U j → f j q) :
    ∃ v : J → ℕ, (∀ j ∈ B, Nat.ModEq L (v j) 1) ∧
      1 ≤ ∑ j ∈ B, prob (fun k ↦ f j (v j + L * volume (pool n B m \ row n (m j)) * k)) := by
  classical
  obtain ⟨z, hz⟩ := TestCRT.translation hL hb hm hcop hU hmod
  choose! v hvL hv using hz
  refine ⟨v, hvL, ?_⟩
  apply TestCRT.cover
  intro k
  obtain ⟨j, hj, htest⟩ := hwin (z + (L : ℤ) * volume (pool n B m) * k)
  refine ⟨j, hj, htest _ ?_⟩
  have hrow : volume (row n (m j)) = ∏ i ∈ range n, m j i :=
    prod_image (f := id) (hinj j hj)
  have hs : row n (m j) ⊆ pool n B m := subset_biUnion_of_mem (fun i ↦ row n (m i)) hj
  have hsplit : volume (pool n B m \ row n (m j)) * volume (row n (m j)) =
      volume (pool n B m) := prod_sdiff (f := id) hs
  rw [← hrow, ← hsplit, Nat.cast_add, mul_add, hv j hj]
  simp only [Nat.cast_mul]
  ring

end Erdos172.Avg

/-!
# Coupling progressions on a bit cube

The discarded factors are private to their rows, so their products can be
used as the moduli in `Avg.distribute`. The retained factors may be shared;
we sieve against the product of their union, counting each factor only once.
-/

namespace Erdos172.Cube
open Avg Finset

namespace Affine

/-- Shared primes contribute twice on the right, with the excess equal to
    the mass of the gcd. -/
private lemma mass_mul_le (m n : ℕ) : mass (m * n) ≤ mass m + mass n := by
  unfold mass
  rw [← Nat.sum_primeFactors_gcd_add_sum_primeFactors_mul]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ by positivity)

private lemma mass_prod_le {A : Type} (s : Finset A) (g : A → ℕ) {u : ℝ}
    (hg : ∀ a ∈ s, mass (g a) ≤ u) :
    mass (∏ a ∈ s, g a) ≤ (s.card : ℝ) * u := by
  classical
  rw [← nsmul_eq_mul]
  refine le_trans ?_ (sum_le_card_nsmul s (fun a ↦ mass (g a)) u hg)
  clear hg
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (mass_mul_le _ _).trans (add_le_add le_rfl ih)

/-- A product of clean factors is positive and coprime to the base modulus,
    even for the empty product. Its mass costs at most `ε` per factor. -/
private lemma volume_bounds {S : Finset ℕ} {L n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hc : S.card ≤ n) (hS : ∀ x ∈ S, Clean L ε x) :
    0 < volume S ∧ Nat.Coprime (volume S) L ∧ mass (volume S) ≤ (n : ℝ) * ε := by
  have hmod : volume S ≡ 1 [MOD L] := Nat.ModEq.prod_one fun x hx ↦ (hS x hx).2.1
  refine ⟨prod_pos fun x hx ↦ Nat.zero_lt_one.trans (hS x hx).1,
    hmod.gcd_eq.trans (Nat.gcd_one_left _), ?_⟩
  exact (mass_prod_le S id (fun x hx ↦ (hS x hx).2.2)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hε)

/-- Each discarded product is coprime both to all other discarded products
    and to every retained factor, including those in its own row. -/
private lemma coprime_parts {A : Type} [Fintype A] {P R : A → Finset ℕ}
    (hR : ∀ a, R a ⊆ P a)
    (hcop : ∀ a, ∀ x ∈ P a, ∀ b, ∀ y ∈ P b, x ≠ y → Nat.Coprime x y)
    (hsep : ∀ a b, a ≠ b → ∀ x ∈ P a \ R a, x ∉ P b) :
    (∀ a b, a ≠ b → Nat.Coprime (volume (P a \ R a)) (volume (P b \ R b))) ∧
    Nat.Coprime (volume (univ.biUnion R)) (∏ a, volume (P a \ R a)) := by
  have aux (a b : A) (y : ℕ) (hy : y ∈ P b) (hsame : a = b → y ∈ R b) :
      Nat.Coprime (volume (P a \ R a)) y := by
    refine Nat.Coprime.prod_left fun x hx ↦ hcop a x (mem_sdiff.mp hx).1 b y hy ?_
    intro hxy
    subst y
    by_cases hab : a = b
    · subst b
      exact (mem_sdiff.mp hx).2 (hsame rfl)
    · exact hsep a b hab x hx hy
  constructor
  · intro a b hab
    exact Nat.Coprime.prod_right fun y hy ↦
      aux a b y (mem_sdiff.mp hy).1 (fun h ↦ (hab h).elim)
  · refine Nat.Coprime.prod_left fun y hy ↦ Nat.Coprime.prod_right fun a _ ↦ ?_
    obtain ⟨b, _, hb⟩ := mem_biUnion.mp hy
    exact (aux a b y (hR b hb) (fun _ ↦ hb)).symm

end Affine

open Classical in
theorem affine (B : Type) [Fintype B] (N L₀ : ℕ) (hL₀ : 0 < L₀)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (L : ℕ) (_ : 0 < L) (_ : L₀ ∣ L) (ε : ℝ), 0 < ε ∧ ε ≤ η ∧
    ∀ P R : Word B → Finset ℕ,
      (∀ a, R a ⊆ P a) →
      (∀ a, (P a).card ≤ N) →
      (∀ a, ∀ x ∈ P a, Clean L ε x) →
      (∀ a, ∀ x ∈ P a, ∀ b, ∀ y ∈ P b, x ≠ y → Nat.Coprime x y) →
      (∀ a b, a ≠ b → ∀ x ∈ P a \ R a, x ∉ P b) →
      ∀ (z : Word B → ℕ) (f : Word B → ℕ → Prop), (∀ a, Nat.ModEq L (z a) 1) →
      δ * Fintype.card (Word B) ≤ ∑ a, prob (fun k ↦ f a (z a + L * volume (P a \ R a) * k)) →
      ∃ q : Word B → ℕ, Flat q ∧ (∀ a, Clean L η (q a)) ∧
        (∀ a b, a ≠ b → Nat.Coprime (q a) (q b)) ∧
        (∀ a b, ∀ x ∈ R b, Nat.Coprime (q a) x) ∧
        (δ/4) * Fintype.card (Word B) ≤ ((univ.filter fun a ↦ f a (q a)).card : ℝ) := by
  obtain ⟨e, hflat, he⟩ := coding B
  obtain ⟨ρ, hρ, H, hsieve⟩ := Avg.sieve (Word B) e he δ η hδ hη
  -- Include both the sieve cutoff and the largest code in the factorial.
  let K := max H (univ.sup e)
  let L := L₀ * K.factorial
  have hL : 0 < L := Nat.mul_pos hL₀ (Nat.factorial_pos K)
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ K) : p ∣ L :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) L₀
  have hindex : ∀ p : ℕ, p.Prime → (∃ a, p ≤ e a) → p ∣ L := by
    rintro p hp ⟨a, ha⟩
    exact hsmall p hp ((ha.trans (le_sup (f := e) (mem_univ a))).trans (le_max_right _ _))
  -- Either product uses at most `N` factors per word. The extra `1` also
  -- gives a positive denominator when no factors are allowed.
  let ε := min η (ρ / (1 + (N : ℝ) * Fintype.card (Word B)))
  have hε : 0 < ε := by unfold ε; positivity
  have hcost : ((Fintype.card (Word B) * N : ℕ) : ℝ) * ε ≤ ρ := by
    have hdiv : ε * (1 + (N : ℝ) * Fintype.card (Word B)) ≤ ρ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [Nat.cast_mul]
    linarith only [hε, hdiv]
  refine ⟨L, hL, dvd_mul_right _ _, ε, hε, min_le_left _ _, ?_⟩
  intro P R hR hcard hclean hcop hsep z f hz hprob
  let d (a : Word B) := volume (P a \ R a)
  let M := ∏ a, d a
  let V := volume (univ.biUnion R)
  obtain ⟨hdd, hVM⟩ := Affine.coprime_parts hR hcop hsep
  have hd (a : Word B) : 0 < d a ∧ (d a).Coprime L ∧ mass (d a) ≤ (N : ℝ) * ε :=
    Affine.volume_bounds hε.le ((card_le_card sdiff_subset).trans (hcard a))
      fun x hx ↦ hclean a x (mem_sdiff.mp hx).1
  have hM : 0 < M := prod_pos fun a _ ↦ (hd a).1
  have hmM : mass M ≤ ρ := by
    refine (Affine.mass_prod_le univ d fun a _ ↦ (hd a).2.2).trans ?_
    rw [card_univ, ← mul_assoc, ← Nat.cast_mul]
    exact hcost
  have hVcard : (univ.biUnion R).card ≤ Fintype.card (Word B) * N := by
    simpa only [card_univ] using card_biUnion_le_card_mul univ R N
      (fun a _ ↦ (card_le_card (hR a)).trans (hcard a))
  have hVclean : ∀ x ∈ univ.biUnion R, Clean L ε x := by
    intro x hx
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
    exact hclean a x (hR a ha)
  obtain ⟨hV, hVL, hmV⟩ := Affine.volume_bounds hε.le hVcard hVclean
  -- A single pair of parameters realizes all the prescribed marginal means.
  obtain ⟨r, h, hr, hmarg⟩ := Avg.distribute (Word B) e he L hL hindex d z
    (fun a ↦ (hd a).1) (fun a ↦ (hd a).2.1) hdd hz
  have hmean : δ * Fintype.card (Word B) ≤ ∑ a,
      μ (fun t ↦ prob (fun k ↦ f a (r + L * (M*k + (h+e a)*t)))) :=
    hprob.trans_eq (sum_congr rfl fun a _ ↦ (hmarg a (f a)).symm)
  -- Sieve the common pattern against `V`, then restrict coprimality to each
  -- retained factor. The affine change of the code preserves flatness.
  obtain ⟨b, s, hq, hpair, hcount⟩ := hsieve L M V r h hL hM hV
    (fun p hp hpH ↦ hsmall p hp (hpH.trans (le_max_left _ _)))
    hr (hVL.mul_right hVM) hmM (hmV.trans hcost) f hmean
  refine ⟨fun a ↦ b + s * e a, hflat.scale_add b s, fun a ↦ (hq a).1, hpair, ?_, ?_⟩
  · intro a c x hx
    have hxV : x ∈ univ.biUnion R := mem_biUnion.mpr ⟨c, mem_univ c, hx⟩
    exact (hq a).2.of_dvd_right (dvd_prod_of_mem id hxV)
  · simpa only [sum_boole] using hcount

end Erdos172.Cube

/-!
# Affine families, masks and tests

The factors on these cubes are indexed by nodes of a prefix tree. In a
single test the old factors at depth `i` depend on the first `i` blocks of
an internal label, and positions on different branches of the tree must
satisfy matching congruences up to the point of branching.
-/

namespace Erdos172.Cube
open Grid Avg

/-- Affine factors on `n` levels of a bit cube, coprime at distinct nodes. -/
structure Family {B : Type} (n L : ℕ) (η : ℝ) (l : B → ℕ)
    (m : Word B → ℕ → ℕ) : Prop where
  clean : ∀ a i, i < n → Clean L η (m a i)
  flat : ∀ i, i < n → Flat (fun a ↦ m a i)
  fixed : ∀ a b i, i < n → Agree l i a b → m a i = m b i
  cop : ∀ a b i j, i < n → j < n →
    (i ≠ j ∨ ¬ Agree l i a b) → Nat.Coprime (m a i) (m b j)

/-- A test with internal path `u` yields the candidate quotient `q` at
the translated position `z + U u`. The winning predicate may also depend
on the old factors `v u` there. -/
def Window (n L : ℕ) (box : Finset Lab) (f : Lab → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ v : Lab → ℕ → ℕ,
    (∀ i < n, Low 1 (fun u ↦ (v u i : ℤ))) →
    (∀ i < n, ∀ u w, Same i u w → v u i = v w i) →
    ∃ U : Lab → ℤ, (∀ u ∈ box, (L:ℤ) ∣ U u) ∧
      (∀ i < n, ∀ u ∈ box, ∀ w ∈ box, Same i u w → (v u i:ℤ) ∣ U u - U w) ∧
      ∀ z : ℤ, ∃ u ∈ box, ∀ q : ℕ,
        ((∏ i ∈ Finset.range n, v u i) : ℕ) * (q:ℤ) = z + U u → f u (v u) q

/-- A system of test paths in a larger bit cube. An independent random
mask `R : M` allows every external word `a` to use its own test system.
For each distinguished path `p`, change variables by `flip a p` to share
the distinguished path and separate the branches leaving it. -/
structure Mask {B E : Type} (n : ℕ) (box : Finset Lab) (l : B → ℕ) (r : E → ℕ)
    (M : Type) where
  test : Word B → M → Lab → Word E
  flip : Word B → Lab → Equiv.Perm M
  keep : Lab → M → Word B → Word E
  select : ∀ p R a, test a (flip a p R) p = keep p R a
  embed : ∀ p R i, i < n → ∀ a b, Agree r i (keep p R a) (keep p R b) ↔ Agree l i a b
  flat : ∀ p R {g}, Flat g → Flat (fun a ↦ g (keep p R a))
  fixed : ∀ a R i, i < n → ∀ u v, Same i u v → Agree r i (test a R u) (test a R v)
  reflect : ∀ a R i, i < n → ∀ u ∈ box, ∀ v ∈ box,
    Agree r i (test a R u) (test a R v) → Same i u v
  low : ∀ a R {g}, Flat g → Low 1 (fun u ↦ (g (test a R u) : ℤ))
  separate : ∀ R p, p ∈ box → ∀ a b, a ≠ b → ∀ u ∈ box, ∀ v ∈ box, ∀ i < n,
    Agree r i (test a (flip a p R) u) (test b (flip b p R) v) → Same i u p

end Erdos172.Cube

/-!
# Coupling tests by masked copies of path bits

Block `j` of an internal path first becomes visible at level `j + 1`.
Besides recording this block directly, we give each external word its own
copy in which to XOR the block into a shared mask.
-/

namespace Erdos172.Cube
open Grid

/-- In one varying block, a function of one membership bit is affine:
interpolate between its values at `false` and `true`. -/
private lemma linear_read (i j k : ℕ) (u : Lab) (f : Bool → Bool) :
    Linear (fun v ↦ val (f (decide (k ∈ Function.update u i v j)))) := by
  by_cases h : j = i
  · subst j
    have hk : Linear (fun v ↦ Pack.bits v k) := ⟨_, Pack.Deg.var k, fun _ ↦ rfl⟩
    convert (Linear.const (val (f false))).add (hk.smul (val (f true) - val (f false))) using 1
    funext v
    by_cases hv : k ∈ v <;> simp [Pack.bits, hv]
  · simp only [Function.update_of_ne h]
    exact Linear.const _

/-- Couple all the external words while keeping the distinguished path unchanged. -/
theorem mask (n : ℕ) (box : Finset Lab) (B : Type) [Fintype B] (l : B → ℕ) :
    ∃ (E : Type) (_ : Fintype E) (r : E → ℕ) (_ : ∀ i, r i < n)
      (M : Type) (_ : Fintype M) (_ : Nonempty M), Nonempty (Mask n box l r M) := by
  classical
  -- Keep precisely the membership bits that occur in the box at each depth.
  let support (j : ℕ) := box.biUnion (fun u ↦ u j)
  let T := Σ j : Fin (n - 1), ↥(support j)
  let level (t : T) := t.1.val + 1
  let bit (u : Lab) (t : T) := decide (t.2.val ∈ u t.1.val)
  let E := {x : B // l x < n} ⊕ T ⊕ (Word B × T)
  let r : E → ℕ := Sum.elim (fun x ↦ l x.val) (Sum.elim level (fun z ↦ level z.2))
  have hr : ∀ x, r x < n := by
    have ht (t : T) : level t < n := Nat.lt_sub_iff_add_lt.mp t.1.isLt
    rintro (x | (t | z))
    · exact x.property
    · exact ht t
    · exact ht z.2
  -- Only the copy indexed by `a` is toggled. Applying the same toggle twice
  -- cancels it, so changing the mask by the distinguished path is a permutation.
  let M := Word (Word B × T)
  let mix (a : Word B) (R : M) (z : Word B × T) (b : Bool) :=
    R z ^^ (if z.1 = a then b else false)
  let toggle (a : Word B) (u : Lab) (R : M) : M := fun z ↦ mix a R z (bit u z.2)
  have inv (a : Word B) (u : Lab) : Function.Involutive (toggle a u) := by
    intro R
    funext z
    exact Bool.bne_self_right _ _
  let keep (p : Lab) (R : M) (a : Word B) : Word E :=
    Sum.elim (fun x ↦ a x.val) (Sum.elim (bit p) R)
  let test (a : Word B) (R : M) (u : Lab) := keep u (toggle a u R) a
  let flip (a : Word B) (p : Lab) := (inv a p).toPerm (toggle a p)
  -- On the box these bits recover every earlier block, since membership
  -- outside the chosen support is always false.
  have decode {i : ℕ} (hi : i < n) {u v : Lab} (hu : u ∈ box) (hv : v ∈ box)
      (h : ∀ t, level t ≤ i → bit u t = bit v t) : Same i u v := by
    intro j hj
    ext k
    by_cases hk : k ∈ support j
    · let t : T := ⟨⟨j, Nat.lt_sub_iff_add_lt.mpr (lt_of_le_of_lt hj hi)⟩, ⟨k, hk⟩⟩
      exact decide_eq_decide.mp (h t hj)
    · exact iff_of_false (fun hku ↦ hk (Finset.mem_biUnion.mpr ⟨u, hu, hku⟩))
        (fun hkv ↦ hk (Finset.mem_biUnion.mpr ⟨v, hv, hkv⟩))
  refine ⟨E, inferInstance, r, hr, M, inferInstance, inferInstance,
    ⟨{ test, flip, keep, select := ?_, embed := ?_, flat := ?_, fixed := ?_,
       reflect := ?_, low := ?_, separate := ?_ }⟩⟩
  · intro p R a
    exact congrArg (fun S ↦ keep p S a) (inv a p R)
  · intro p R i hi a b
    constructor
    · intro h x hx
      exact h (.inl ⟨x, hx.trans_lt hi⟩) hx
    · rintro h (x | z) hx
      · exact h x.val hx
      · rfl
  · intro p R g hg a ha
    apply hg (fun v ↦ keep p R (a v))
    rintro (x | z)
    · exact ha x.val
    · exact Linear.const (val (Sum.elim (bit p) R z))
  · intro a R i _ u v huv
    have he (t : T) (ht : level t ≤ i) : bit u t = bit v t := by
      unfold bit
      rw [huv t.1.val ht]
    rintro (x | (t | z)) hx
    · rfl
    · exact he t hx
    · exact congrArg (mix a R z) (he z.2 hx)
  · intro a R i hi u hu v hv h
    exact decode hi hu hv (fun t ht ↦ h (.inr (.inl t)) ht)
  · intro a R g hg i u
    apply hg (fun v ↦ test a R (Function.update u i v))
    rintro (x | (t | z))
    · exact Linear.const (val (a x.val))
    · exact linear_read i t.1.val t.2.val u id
    · exact linear_read i z.2.1.val z.2.2.val u (mix a R z)
  · intro R p hp a b hab u hu v _ i hi h
    refine decode hi hu hp fun t ht ↦ ?_
    -- In `a`'s copy the test at `b` leaves R untouched. Thus the two
    -- toggles on the other side cancel, forcing equality with `p`.
    have e : toggle a u (toggle a p R) (a, t) = toggle b v (toggle b p R) (a, t) :=
      h (.inr (.inr (a, t))) ht
    simp only [toggle, mix, if_neg hab, Bool.xor_false] at e
    exact Bool.xor_right_inj.mp (e.trans (Bool.bne_self_right _ (bit p t)).symm)

end Erdos172.Cube

/-!
# Selecting a common path for the tests

Each word and mask gives a table of success probabilities on the box. Changing
masks by a path-dependent permutation preserves their total, and makes any
factor shared by different words lie on the selected path.
-/

namespace Erdos172.Cube
open Grid Avg Finset

namespace Tests

/-- Distinct nodes have coprime factors, whereas a factor greater than one
cannot be coprime to itself. Thus the factor determines the node. -/
private lemma same_node {E : Type} {r : E → ℕ} {n L : ℕ} {ε : ℝ}
    {m : Word E → ℕ → ℕ} (hm : Family n L ε r m)
    {a b : Word E} {i j : ℕ} (hi : i < n) (hj : j < n) (he : m a i = m b j) :
    i = j ∧ Agree r i a b := by
  have hn : ¬ (i ≠ j ∨ ¬ Agree r i a b) := by
    intro h
    have hc := hm.cop a b i j hi hj h
    rw [← he, Nat.coprime_self] at hc
    exact (hm.clean a i hi).1.ne' hc
  simpa only [not_or, not_ne_iff, not_not] using hn

private lemma of_pool {n : ℕ} {box : Finset Lab} {v : Lab → ℕ → ℕ} {x : ℕ}
    (hx : x ∈ pool n box v) : ∃ u ∈ box, ∃ i < n, v u i = x := by
  simpa only [pool, mem_biUnion, row, mem_image, mem_range] using hx

/-- The mask permutation can depend on both the word and the path: reindex
only the mask sum with these two held fixed. Then average over paths and masks. -/
private lemma average {A U M : Type} [Fintype A] [Fintype M] [Nonempty M]
    {box : Finset U} (hb : box.Nonempty) (flip : A → U → Equiv.Perm M)
    (W : A → M → U → ℝ) (hW : ∀ a T, 1 ≤ ∑ u ∈ box, W a T u) :
    ∃ p ∈ box, ∃ R : M, (box.card : ℝ)⁻¹ * Fintype.card A ≤ ∑ a, W a (flip a p R) p := by
  have hword (a : A) : (∑ _ : M, (1 : ℝ)) ≤ ∑ p ∈ box, ∑ R, W a (flip a p R) p := by
    calc
      _ ≤ ∑ T, ∑ p ∈ box, W a T p := sum_le_sum fun T _ ↦ hW a T
      _ = ∑ p ∈ box, ∑ T, W a T p := sum_comm
      _ = _ := sum_congr rfl fun p _ ↦ (Equiv.sum_comp (flip a p) (fun T ↦ W a T p)).symm
  let c := (box.card : ℝ)⁻¹ * Fintype.card A
  have hc : (box.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hb)
  have htotal : (∑ _ ∈ box, ∑ _ : M, c) ≤ ∑ p ∈ box, ∑ R, ∑ a, W a (flip a p R) p := by
    calc
      _ = ∑ _ : A, ∑ _ : M, (1 : ℝ) := by
        rw [sum_comm]
        simp only [c, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hc, mul_one]
        exact mul_comm _ _
      _ ≤ ∑ a, ∑ p ∈ box, ∑ R, W a (flip a p R) p := sum_le_sum fun a _ ↦ hword a
      _ = ∑ p ∈ box, ∑ a, ∑ R, W a (flip a p R) p := sum_comm
      _ = _ := sum_congr rfl fun _ _ ↦ sum_comm
  obtain ⟨p, hp, hsum⟩ := exists_le_of_sum_le hb htotal
  obtain ⟨R, -, hR⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨p, hp, R, hR⟩

end Tests

open scoped Classical in
/-- Select one path and a common mask, keeping the CRT progressions for the
individual words and isolating their factors off the selected path. -/
theorem tests {B E M : Type} [Fintype B] [Fintype M] [Nonempty M]
    {l : B → ℕ} {r : E → ℕ} {n L : ℕ} {ε : ℝ}
    {box : Finset Lab} (hb : box.Nonempty) (hL : 0 < L) (s : Mask n box l r M)
    {m : Word E → ℕ → ℕ} (hm : Family n L ε r m)
    {f : Lab → (ℕ → ℕ) → ℕ → Prop} (h : Window n L box f) :
    ∃ p ∈ box, ∃ (R : M) (P : Word B → Finset ℕ) (z : Word B → ℕ),
      (∀ a, row n (m (s.keep p R a)) ⊆ P a) ∧
      (∀ a, (P a).card ≤ box.card * n) ∧
      (∀ a, ∀ x ∈ P a, Clean L ε x) ∧
      (∀ a, ∀ x ∈ P a, ∀ b, ∀ y ∈ P b, x ≠ y → Nat.Coprime x y) ∧
      (∀ a b, a ≠ b → ∀ x ∈ P a \ row n (m (s.keep p R a)), x ∉ P b) ∧
      (∀ a, Nat.ModEq L (z a) 1) ∧
      (box.card : ℝ)⁻¹ * Fintype.card (Word B) ≤
        ∑ a, prob (fun k ↦ f p (m (s.keep p R a))
          (z a + L * volume (P a \ row n (m (s.keep p R a))) * k)) := by
  let v (a : Word B) (T : M) (u : Lab) := m (s.test a T u)
  -- Cleanliness and coprimality hold even across different tests and masks.
  have hclean (a : Word B) (T : M) : ∀ x ∈ pool n box (v a T), Clean L ε x := by
    intro x hx
    obtain ⟨u, -, i, hi, rfl⟩ := Tests.of_pool hx
    exact hm.clean (s.test a T u) i hi
  have hcop (a : Word B) (T : M) (b : Word B) (S : M) :
      ∀ x ∈ pool n box (v a T), ∀ y ∈ pool n box (v b S), x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨u, -, i, hi, rfl⟩ := Tests.of_pool hx
    obtain ⟨w, -, j, hj, rfl⟩ := Tests.of_pool hy
    apply hm.cop (s.test a T u) (s.test b S w) i j hi hj
    by_cases hij : i = j
    · subst j
      exact .inr fun hag ↦ hxy (hm.fixed _ _ i hi hag)
    · exact .inl hij
  -- For each word and mask, the window gives a covering test on translates.
  -- CRT converts it into a table of quotient probabilities of total at least one.
  have ht (a : Word B) (T : M) :
      ∃ z : Lab → ℕ, (∀ u ∈ box, Nat.ModEq L (z u) 1) ∧
        1 ≤ ∑ u ∈ box, prob (fun k ↦ f u (v a T u)
          (z u + L * volume (pool n box (v a T) \ row n (v a T u)) * k)) := by
    obtain ⟨U, hU, hd, hwin⟩ := h (v a T)
      (fun i hi ↦ s.low a T (hm.flat i hi))
      (fun i hi u w hs ↦ hm.fixed _ _ i hi (s.fixed a T i hi u w hs))
    refine Avg.testCRT n L hL box hb (v a T) U ?_ (hcop a T a T) ?_ hU ?_
      (fun u ↦ f u (v a T u)) hwin
    · intro x hx
      have hc := hclean a T x hx
      exact ⟨hc.1, hc.2.1⟩
    · intro u _ i hi j hj he
      exact (Tests.same_node hm (mem_range.mp hi) (mem_range.mp hj) he).1
    · -- A shared modulus comes from a common prefix, so the window supplies
      -- precisely the divisibility needed for the two CRT residues to agree.
      intro u hu w hw x hx hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, he⟩ := mem_image.mp hy
      have hin := mem_range.mp hi
      have hag := (Tests.same_node hm hin (mem_range.mp hj) he.symm).2
      exact hd i hin u hu w hw (s.reflect a T i hin u hu w hw hag)
  choose z hz hW using ht
  obtain ⟨p, hp, R, hsum⟩ := Tests.average hb s.flip _ hW
  let T (a : Word B) := s.flip a p R
  let P (a : Word B) := pool n box (v a (T a))
  have hkeep (a : Word B) : v a (T a) p = m (s.keep p R a) := congrArg m (s.select p R a)
  refine ⟨p, hp, R, P, fun a ↦ z a (T a) p, ?_, ?_, fun a ↦ hclean a (T a),
    fun a x hx b ↦ hcop a (T a) b (T b) x hx, ?_, fun a ↦ hz a (T a) p hp, ?_⟩
  · intro a
    rw [← hkeep]
    exact subset_biUnion_of_mem (fun u ↦ row n (v a (T a) u)) hp
  · intro a
    exact card_biUnion_le_card_mul box (fun u ↦ row n (v a (T a) u)) n
      (fun _ _ ↦ card_image_le.trans (card_range n).le)
  · -- A factor shared across words forces the path on the first side to
    -- follow p up to its depth. Hence that factor is in the retained row.
    intro a b hab x hx hxb
    obtain ⟨hxa, hout⟩ := mem_sdiff.mp hx
    obtain ⟨u, hu, i, hi, e₁⟩ := Tests.of_pool hxa
    obtain ⟨w, hw, j, hj, e₂⟩ := Tests.of_pool hxb
    have hag := (Tests.same_node hm hi hj (e₁.trans e₂.symm)).2
    have hs := s.separate R p hp a b hab u hu w hw i hi hag
    have he := hm.fixed _ _ i hi (s.fixed a (T a) i hi u p hs)
    apply hout
    rw [← hkeep]
    exact mem_image.mpr ⟨i, mem_range.mpr hi, he.symm.trans e₁⟩
  · simpa only [← hkeep] using hsum

end Erdos172.Cube

/-!
# Adjoining a level to an affine family

The grid only gives one winning path for each translation. We use masking
and arithmetic progressions to pass from that pointwise statement to one
path working for every word in a cube. Its dimension and the arithmetic
quality of the new family can be prescribed in advance.
-/

namespace Erdos172.Cube
open Grid Avg Finset Function

section Family
variable {B E : Type} {l : B → ℕ} {r : E → ℕ} {n L : ℕ} {η : ℝ}

private lemma Family.restrict {m : Word E → ℕ → ℕ} {L₀ : ℕ} {ε : ℝ}
    (hm : Family n L ε r m) (hd : L₀ ∣ L) (he : ε ≤ η) (g : Word B → Word E)
    (hag : ∀ i < n, ∀ a b, Agree r i (g a) (g b) ↔ Agree l i a b)
    (hflat : ∀ {v}, Flat v → Flat (fun a ↦ v (g a))) :
    Family n L₀ η l (fun a ↦ m (g a)) := by
  refine ⟨?_, fun i hi ↦ hflat (hm.flat i hi), ?_, ?_⟩
  · intro a i hi
    obtain ⟨hp, hmod, hmass⟩ := hm.clean (g a) i hi
    exact ⟨hp, hmod.of_dvd hd, hmass.trans he⟩
  · exact fun a b i hi h ↦ hm.fixed _ _ _ hi ((hag i hi a b).mpr h)
  · intro a b i j hi hj h
    exact hm.cop _ _ _ _ hi hj (h.imp_right (mt (hag i hi a b).mp))

/-- Append an affine last factor when every bit has become visible. -/
private lemma Family.extend {m : Word B → ℕ → ℕ} (hm : Family n L η l m)
    (hl : ∀ i, l i < n+1) (q : Word B → ℕ) (hq : Flat q)
    (hc : ∀ a, Clean L η (q a))
    (hp : ∀ a b, a ≠ b → Nat.Coprime (q a) (q b))
    (hx : ∀ a b, ∀ x ∈ row n (m b), Nat.Coprime (q a) x) :
    Family (n+1) L η l (fun a ↦ update (m a) n (q a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a i hi
    by_cases h : i = n
    · subst i; rw [update_self]; exact hc _
    · rw [update_of_ne h]; exact hm.clean a i (by omega)
  · intro i hi
    by_cases h : i = n
    · subst i; simpa only [update_self] using hq
    · simp only [update_of_ne h]; exact hm.flat i (by omega)
  · intro a b i hi hab
    by_cases h : i = n
    · subst i
      have he : a = b := funext fun x ↦ hab x (Nat.lt_succ_iff.mp (hl x))
      rw [he]
    · rw [update_of_ne h, update_of_ne h]; exact hm.fixed a b i (by omega) hab
  · intro a b i j hi hj h
    by_cases hin : i = n
    · subst i
      rw [update_self]
      by_cases hjn : j = n
      · subst j
        rw [update_self]
        exact hp a b (by rintro rfl; exact (h.resolve_left (not_not.mpr rfl)) fun _ _ ↦ rfl)
      · rw [update_of_ne hjn]
        exact hx a b _ (mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩)
    · rw [update_of_ne hin]
      by_cases hjn : j = n
      · subst j
        rw [update_self]
        exact (hx b a _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩)).symm
      · rw [update_of_ne hjn]
        exact hm.cop _ _ _ _ (by omega) (by omega) h

end Family

/-- Given a translated window test, one may append a factor to an old
family (on a sufficiently large auxiliary bit cube). All output words
pass the test on one and the same path. The auxiliary cube and all its
arithmetic requirements are chosen *before* the old family or the test. -/
theorem couple (n : ℕ) (box : Finset Lab) (hb : box.Nonempty)
    (B : Type) [Fintype B] (l : B → ℕ) (hl : ∀ i, l i < n+1)
    (L₀ : ℕ) (hL₀ : 0 < L₀) (η : ℝ) (hη : 0 < η) :
    ∃ (E : Type) (_ : Fintype E) (r : E → ℕ) (_ : ∀ i, r i < n)
      (L : ℕ) (_ : 0 < L) (ε : ℝ), 0 < ε ∧
      ∀ m : Word E → ℕ → ℕ, Family n L ε r m →
      ∀ f : Lab → (ℕ → ℕ) → ℕ → Prop, Window n L box f →
        ∃ p ∈ box, ∃ (g : Word B → Word E) (q : Word B → ℕ),
          Family (n+1) L₀ η l (fun a ↦ update (m (g a)) n (q a)) ∧
          ∀ a, f p (m (g a)) (q a) := by
  classical
  let δ := (box.card : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hb))
  -- Enlarge every bit to a block so that a dense set contains a whole
  -- product of two-point sets, and then enlarge again to hold the masks.
  obtain ⟨d, hdense⟩ := dense B (δ/4) (by positivity)
  let k (x : B × Fin d) := l x.1
  obtain ⟨E, iE, r, hr, M, iM, hM, ⟨s⟩⟩ := mask n box (B × Fin d) k
  obtain ⟨L, hL, hdiv, ε, hε, hle, ha⟩ := affine (B × Fin d) (box.card * n) L₀ hL₀ δ η hδ hη
  refine ⟨E, iE, r, hr, L, hL, ε, hε, ?_⟩
  intro m hm f hf
  -- Fix the common path and mask, then choose all new factors simultaneously.
  obtain ⟨p, hp, R, P, z, hsub, hc, hcl, hcop, hsep, hz, hprob⟩ := tests hb hL s hm hf
  let old := s.keep p R
  let win (a : Word (B × Fin d)) := f p (m (old a))
  obtain ⟨q, hq, hclean, hpair, hx, hcount⟩ :=
    ha P (fun a ↦ row n (m (old a))) hsub hc hcl hcop hsep z win hz hprob
  -- Extend on the enlarged cube, then pull the family back along the
  -- blockwise embedding into the set of winning words.
  have hold : Family n L₀ η k (fun a ↦ m (old a)) :=
    hm.restrict hdiv hle old (s.embed p R) (s.flat p R)
  have hnew := hold.extend (fun x ↦ hl x.1) q hq
    (fun a ↦ ⟨(hclean a).1, (hclean a).2.1.of_dvd hdiv, (hclean a).2.2⟩) hpair hx
  obtain ⟨b, hs, he, hflat⟩ := hdense (univ.filter fun a ↦ win a (q a)) (by
    convert hcount using 1 <;> congr 5 <;> apply Subsingleton.elim)
  refine ⟨p, hp, fun a ↦ old (b a), fun a ↦ q (b a), ?_, fun a ↦ (mem_filter.mp (hs a)).2⟩
  refine hnew.restrict (dvd_refl L₀) le_rfl b ?_ hflat
  intro i _ a a'
  constructor
  · exact fun h x hx ↦ (he a a' x).mp (fun j ↦ h (x,j) hx)
  · exact fun h x hx ↦ (he a a' x.1).mpr (h x.1 hx) x.2

end Erdos172.Cube

/-!
# Triangular sums of products

For the row at index `n`, we allow a translated product on `A ∪ {n}`.
Each summand translates by a product on a set `B` strictly between `A` and
`n`, with at least two more elements than `A`. Coefficients give room to
rescale earlier entries in the inductive step.
-/

namespace Erdos172.Tri
open Finset

def Allowed (n : ℕ) (A B : Finset ℕ) : Prop :=
  B ⊆ range n ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b

def coeff (x : ℕ → ℤ) (A : Finset ℕ) (c : ℕ) : ℤ := (c:ℤ) * ∏ a ∈ A, x a

def Next {K : Type} (n C : ℕ) (χ : ℤ → K) (x : ℕ → ℤ) (y : ℤ) : Prop :=
  ∀ A ⊆ range n, ∀ c : ℕ, 0 < c → c ≤ C →
    ∀ T : Finset (Finset ℕ), (∀ B ∈ T, Allowed n A B) →
    ∀ d : Finset ℕ → ℕ, (∀ B ∈ T, d B ≤ C) →
      χ (coeff x A c * y + ∑ B ∈ T, coeff x B (d B)) = χ (coeff x A c * y)

def Good {K : Type} (n C : ℕ) (χ : ℤ → K) (x : ℕ → ℤ) : Prop :=
  ∀ i < n, Next i C χ x (x i)

/-- Cumulative product, *including* the current level. -/
def run (m : ℕ → ℕ) (i : ℕ) : ℕ := ∏ j ∈ range (i+1), m j

/-- The scalar coefficients `k` are rescaled by cumulative products of the steps. -/
def grow (k t : ℕ → ℕ) (i : ℕ) : ℕ := k i * run t i

/-- Our tuple is constructed from a common multiple `D`, bounded coefficients
`k i`, and the successive factors `m i` of one path in a prefix tree. -/
def pattern (D : ℕ) (k m : ℕ → ℕ) (i : ℕ) : ℤ :=
  (D:ℤ) * (k i:ℤ) * (run m i:ℤ)

/-- A direction records the anchor and one possible summand. -/
structure Dir (n C : ℕ) where
  A : Finset ℕ
  B : Finset ℕ
  c : ℕ
  ha : A ⊆ range n
  hb : Allowed n A B
  hp : 0 < c
  hc : c ≤ C
  deriving DecidableEq

theorem Dir.ext {n C : ℕ} {x y : Dir n C} (ha : x.A = y.A)
    (hb : x.B = y.B) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  simp_all

noncomputable instance {n C : ℕ} : Fintype (Dir n C) := by
  let e (x : Dir n C) : (range n).powerset × (range n).powerset × Fin (C+1) :=
    (⟨x.A, mem_powerset.mpr x.ha⟩, ⟨x.B, mem_powerset.mpr x.hb.1⟩, ⟨x.c, Nat.lt_succ_of_le x.hc⟩)
  apply Fintype.ofInjective e
  intro x y h
  exact Dir.ext (congrArg (fun p ↦ p.1.val) h) (congrArg (fun p ↦ p.2.1.val) h)
    (congrArg (fun p ↦ p.2.2.val) h)

noncomputable def shifts (n C : ℕ) : Finset (Dir n C → ℤ) :=
  Fintype.piFinset fun _ ↦ (range (C+1)).image (fun a : ℕ ↦ (a:ℤ))

variable {n C : ℕ}

def countFrom (i : ℕ) (A : Finset ℕ) : ℕ := (A.filter (i ≤ ·)).card

/-- Exponent of each cumulative-product factor in the quotient of products. -/
def weight (i : ℕ) (x : Dir n C) : ℕ := countFrom i x.B - countFrom i x.A

/-- Either `A` is exhausted by level `i`, or the whole of `B` still lies ahead. -/
private lemma separated (i : ℕ) (x : Dir n C) :
    countFrom i x.A = 0 ∨ countFrom i x.A < countFrom i x.B := by
  by_cases h : ∃ a ∈ x.A, i ≤ a
  · obtain ⟨a, ha, hia⟩ := h
    have hB : countFrom i x.B = x.B.card := congrArg card
      (filter_eq_self.mpr fun b hb ↦ hia.trans (x.hb.2.2 a ha b hb).le)
    right
    rw [hB]
    have hc : countFrom i x.A ≤ x.A.card := card_filter_le ..
    have := x.hb.2.1
    omega
  · left
    unfold countFrom
    rw [filter_eq_empty_iff.mpr (fun a ha hle ↦ h ⟨a,ha,hle⟩), card_empty]

lemma count_weight (i : ℕ) (x : Dir n C) :
    countFrom i x.A + weight i x = countFrom i x.B := by
  apply Nat.add_sub_of_le
  rcases separated i x with h|h <;> omega

lemma weight_le (i : ℕ) (x : Dir n C) : weight i x ≤ n := by
  have h : countFrom i x.B ≤ n :=
    (card_filter_le _ _).trans ((card_le_card x.hb.1).trans (card_range n).le)
  exact (Nat.sub_le ..).trans h

lemma active (i : ℕ) (x : Dir n C) : weight i x ≠ 0 ↔ ∃ b ∈ x.B, i ≤ b := by
  have he : (∃ b ∈ x.B, i ≤ b) ↔ 0 < countFrom i x.B := by
    simp [countFrom, card_pos, Finset.Nonempty]
  rw [he]
  unfold weight
  rcases separated i x with h|h <;> omega

lemma inactive (i j : ℕ) (h : i ≤ j) (x : Dir n C) (hx : weight i x = 0) :
    weight j x = 0 := by
  by_contra hj
  obtain ⟨b, hb, hjb⟩ := (active j x).mp hj
  exact (active i x).mpr ⟨b,hb,h.trans hjb⟩ hx

end Erdos172.Tri

/-!
# Normalizing triangular products

The two cumulative products in a pattern are normalized by the same weights.
The remaining scalar factor can be chosen independently of both paths, using
one common multiple for all bounded coefficients and directions.
-/

namespace Erdos172.Tri
open Grid Finset

variable {n C : ℕ}

/-- Pad each prefix product with ones up to `n` and reverse the products.
The factor at `j` occurs once for each index of `A` at least `j`. -/
private lemma prod_run (m : ℕ → ℕ) {A : Finset ℕ} (hA : A ⊆ range n) :
    (∏ i ∈ A, (run m i : ℤ)) = ∏ j ∈ range n, (m j : ℤ) ^ countFrom j A := by
  calc
    _ = ∏ i ∈ A, ∏ j ∈ range n, if j ≤ i then (m j : ℤ) else 1 := by
      refine prod_congr rfl fun i hi ↦ ?_
      have h : (range n).filter (· ≤ i) = range (i + 1) := by
        ext j
        simp only [mem_filter, mem_range, Nat.lt_succ_iff]
        exact and_iff_right_of_imp fun hji ↦ hji.trans_lt (mem_range.mp (hA hi))
      rw [run, Nat.cast_prod, ← prod_filter, h]
    _ = ∏ j ∈ range n, ∏ i ∈ A, if j ≤ i then (m j : ℤ) else 1 := prod_comm
    _ = _ := by
      refine prod_congr rfl fun j _ ↦ ?_
      rw [← prod_filter, prod_const, countFrom]

/-- Adding exponents, rather than dividing products, also works at zero. -/
private lemma prod_run_scale (m : ℕ → ℕ) (x : Dir n C) :
    (∏ i ∈ x.A, (run m i : ℤ)) * scale n weight m x = ∏ i ∈ x.B, (run m i : ℤ) := by
  rw [prod_run m x.ha, prod_run m x.hb.1, scale, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add, count_weight]

/-- Separate the constant and coefficient factors from the two paths. -/
private lemma prod_pattern (D : ℕ) (k t m : ℕ → ℕ) (A : Finset ℕ) :
    (∏ i ∈ A, pattern D (grow k t) m i) =
      (D : ℤ) ^ A.card * (∏ i ∈ A, (k i : ℤ)) *
        (∏ i ∈ A, (run t i : ℤ)) * (∏ i ∈ A, (run m i : ℤ)) := by
  simp only [pattern, grow, Nat.cast_mul, prod_mul_distrib, prod_const, mul_assoc]

/-- Reserve one factor of `D` to clear `c` and the product of the `k i` on `A`,
while keeping the multiplier divisible by `L`. The size gap pays for this
factor as well as the explicit `D` in the normalization identity. -/
private lemma scalar_factor {D L H : ℕ} {k : ℕ → ℕ} (hH : 0 < H)
    (hD : L * (C * H ^ n).factorial ∣ D) (hk : ∀ i < n, 0 < k i ∧ k i ≤ H)
    (x : Dir n C) :
    ∃ s : ℕ, L ∣ s ∧ x.c * D ^ (x.A.card + 1) * (∏ i ∈ x.A, k i) * s =
      D ^ x.B.card * (∏ i ∈ x.B, k i) := by
  let K := ∏ i ∈ x.A, k i
  have hkA : ∀ i ∈ x.A, 0 < k i ∧ k i ≤ H := fun i hi ↦ hk i (mem_range.mp (x.ha hi))
  have hpos : 0 < K := prod_pos fun i hi ↦ (hkA i hi).1
  have hle : K ≤ H ^ n := calc
    K ≤ ∏ _i ∈ x.A, H := prod_le_prod' fun i hi ↦ (hkA i hi).2
    _ = H ^ x.A.card := prod_const H
    _ ≤ H ^ n := Nat.pow_le_pow_right hH ((card_le_card x.ha).trans (card_range n).le)
  have hdiv : x.c * K ∣ (C * H ^ n).factorial :=
    Nat.dvd_factorial (Nat.mul_pos x.hp hpos) (Nat.mul_le_mul x.hc hle)
  obtain ⟨d, hd⟩ := (Nat.mul_dvd_mul_left L hdiv).trans hD
  let e := x.B.card - (x.A.card + 2)
  refine ⟨L * (d * D ^ e * ∏ i ∈ x.B, k i), Nat.dvd_mul_right .., ?_⟩
  calc
    _ = D ^ (x.A.card + 1) * (L * (x.c * K) * d) * D ^ e * (∏ i ∈ x.B, k i) := by ring
    _ = _ := by rw [← hd, ← pow_succ, ← pow_add, Nat.add_sub_of_le x.hb.2.1]

theorem normalize (n C L H : ℕ) (hL : 0 < L) (hH : 0 < H) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ D : ℕ, 0 < D → D₀ ∣ D →
    ∀ k : ℕ → ℕ, (∀ i < n, 0 < k i ∧ k i ≤ H) →
      ∃ s : Dir n C → ℤ, (∀ x, (L:ℤ) ∣ s x) ∧
        ∀ (x : Dir n C) (t m : ℕ → ℕ),
          coeff (pattern D (grow k t) m) x.A x.c * (D:ℤ) *
            (s x * scale n weight m x * scale n weight t x) =
          ∏ b ∈ x.B, pattern D (grow k t) m b := by
  refine ⟨L * (C * H ^ n).factorial, Nat.mul_pos hL (Nat.factorial_pos _), ?_⟩
  intro D _ hD k hk
  choose s hs hscalar using scalar_factor hH hD hk
  refine ⟨fun x ↦ (s x : ℤ), fun x ↦ Nat.cast_dvd_cast (hs x), ?_⟩
  intro x t m
  have h := congrArg (Nat.cast : ℕ → ℤ) (hscalar x)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, pow_succ] at h
  rw [coeff, prod_pattern, prod_pattern, ← h, ← prod_run_scale m x, ← prod_run_scale t x]
  ring

end Erdos172.Tri

/-!
# A triangular grid for the new row of a product pattern

We test the level just past all the indices of the anchor. Every product
contributing to the shift is then active, and the multiplier of the new
entry is already determined by the earlier choices. The positive powers
in the active directions also supply the congruences for the CRT step.
-/

namespace Erdos172.Tri
open Grid Finset

variable {n C : ℕ}

/-- Realize a list of allowed summands by a grid vector supported on
coordinates active at one level. `x₀` indexes the color of the anchor. -/
private lemma query {A : Finset ℕ} (hA : A ⊆ range n) {c : ℕ} (hp : 0 < c) (hc : c ≤ C)
    {T : Finset (Finset ℕ)} (hne : T.Nonempty) (hT : ∀ B ∈ T, Allowed n A B)
    {d : Finset ℕ → ℕ} (hd : ∀ B ∈ T, d B ≤ C) :
    ∃ i < n, ∃ x₀ : Dir n C, x₀.A = A ∧ x₀.c = c ∧ A ⊆ range i ∧
      ∃ v ∈ shifts n C, (∀ x, weight i x = 0 → v x = 0) ∧
        ∀ (g : Dir n C → ℤ) (G : Finset ℕ → ℤ),
          (∀ x, x.A = A → x.c = c → g x = G x.B) →
          ∑ x, v x * g x = ∑ B ∈ T, (d B:ℤ) * G B := by
  classical
  let i := A.sup Nat.succ
  have hai : A ⊆ range i := fun _ ha ↦ mem_range.mpr (le_sup (f := Nat.succ) ha)
  have ahead (B : Finset ℕ) (hb : B ∈ T) : ∃ b ∈ B, i ≤ b := by
    have hpos : 0 < B.card := by have := (hT B hb).2.1; omega
    obtain ⟨b, h⟩ := card_pos.mp hpos
    exact ⟨b, h, Finset.sup_le (fun a ha ↦ (hT B hb).2.2 a ha b h)⟩
  obtain ⟨B₀, h₀⟩ := hne
  obtain ⟨b, hb, hib⟩ := ahead B₀ h₀
  have hi : i < n := hib.trans_lt (mem_range.mp ((hT _ h₀).1 hb))
  let P (x : Dir n C) := x.A = A ∧ x.c = c ∧ x.B ∈ T
  let v (x : Dir n C) : ℤ := if P x then (d x.B:ℤ) else 0
  refine ⟨i, hi, ⟨A,B₀,c,hA,hT _ h₀,hp,hc⟩, rfl, rfl, hai, v, ?_, ?_, ?_⟩
  · refine Fintype.mem_piFinset.mpr fun x ↦ ?_
    by_cases h : P x
    · exact mem_image.mpr ⟨d x.B, mem_range.mpr (Nat.lt_succ_of_le (hd _ h.2.2)),
        (if_pos h).symm⟩
    · exact mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos C), by simp [v, h]⟩
  · exact fun x hx ↦ if_neg (fun h : P x ↦ (active i x).mpr (ahead _ h.2.2) hx)
  · intro g G hg
    calc
      _ = ∑ x ∈ univ.filter P, v x * g x := by
        symm
        refine sum_subset (filter_subset _ _) fun x h h' ↦ ?_
        have hx : ¬ P x := fun hx ↦ h' (mem_filter.mpr ⟨h,hx⟩)
        simp [v,hx]
      _ = _ := by
        refine sum_bij (fun x _ ↦ x.B) (fun _ hx ↦ (mem_filter.mp hx).2.2.2) ?_ ?_ ?_
        · intro x hx y hy he
          have px := (mem_filter.mp hx).2
          have py := (mem_filter.mp hy).2
          exact Dir.ext (px.1.trans py.1.symm) he (px.2.1.trans py.2.1.symm)
        · intro B hb
          exact ⟨⟨A,B,c,hA,hT _ hb,hp,hc⟩, mem_filter.mpr ⟨mem_univ _,rfl,rfl,hb⟩,rfl⟩
        · intro x hx
          have px := (mem_filter.mp hx).2
          simp only [v, if_pos px, hg x px.1 px.2.1]

/-- Polynomial degree bound in any one block of labels. -/
private lemma low_direction (x : Dir n C) (s : ℤ) (m : Lab → ℕ → ℕ)
    (hm : ∀ i < n, Low 1 (fun u ↦ (m u i:ℤ))) :
    Low (n*n) (fun u ↦ s * scale n weight (m u) x) := by
  have h (i : ℕ) (hi : i ∈ range n) : Low n (fun u ↦ (m u i:ℤ) ^ weight i x) := by
    refine Low.mono ?_ (weight_le i x)
    simpa only [card_range, mul_one, prod_const] using
      Low.prod (range (weight i x)) (fun _ u ↦ (m u i:ℤ)) (fun _ _ ↦ hm i (mem_range.mp hi))
  simpa only [scale, zero_add, card_range] using
    (Low.const (d := 0) s).mul (Low.prod (range n) (fun i u ↦ (m u i:ℤ) ^ weight i x) h)

/-- For each anchor, color the position multiplied by its known prefix product.
The truncation makes this a prefix-dependent table even on unused entries. -/
private def score {K : Type} (χ : ℤ → K) (D i : ℕ) (y : ℕ → ℤ) (z : ℤ)
    (x : Dir n C) : K := χ (coeff y (x.A ∩ range i) x.c * ((D:ℤ) * z))

/-- Each coordinate in the shift is normalized by its anchor product.
Multiplying a grid comparison back out recovers the required sum. -/
private lemma force_next {K : Type} (χ : ℤ → K) (D : ℕ) (y : ℕ → ℤ) (z : ℤ)
    (F G : Dir n C → ℤ)
    (hn : ∀ x, coeff y x.A x.c * (D:ℤ) * (F x * G x) = ∏ b ∈ x.B, y b)
    (hw : ∀ i < n, ∀ v ∈ shifts n C, (∀ x, weight i x = 0 → v x = 0) →
      score (n:=n) (C:=C) χ D i y z = score χ D i y (z + ∑ x, F x * (v x * G x))) :
    Next n C χ y ((D:ℤ) * z) := by
  intro A hA c hp hc T hT d hd
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨i, hi, x₀, h₁, h₂, hai, v, hv, hx, hsum⟩ := query hA hp hc hne hT hd
  let a := coeff y A c
  have he : a * (D:ℤ) * (∑ x, F x * (v x * G x)) = ∑ B ∈ T, coeff y B (d B) := by
    rw [mul_sum]
    calc
      _ = ∑ x, v x * (a * (D:ℤ) * (F x * G x)) := sum_congr rfl fun x _ ↦ by ring
      _ = _ := hsum _ (fun B ↦ ∏ b ∈ B, y b) (by
        intro x hA' hc'
        simpa only [hA',hc'] using hn x)
  have h := congrFun (hw i hi v hv hx) x₀
  simp only [score, h₁, h₂, inter_eq_left.mpr hai] at h
  refine Eq.trans (congrArg χ ?_) h.symm
  rw [← he]
  unfold a
  ring

/-- The earlier entries of a rescaled tuple are known from the earlier
label blocks alone. -/
private lemma old_same (D : ℕ) (k : ℕ → ℕ) (t m : Lab → ℕ → ℕ)
    (ht : ∀ u v i, u i = v i → t u i = t v i)
    (hm : ∀ i < n, ∀ u v, Same i u v → m u i = m v i)
    {i : ℕ} (hi : i < n) {u v : Lab} (huv : Same i u v) {j : ℕ} (hj : j < i) :
    pattern D (grow k (t u)) (m u) j = pattern D (grow k (t v)) (m v) j := by
  have he (l : ℕ) (hl : l ∈ range (j+1)) : l < i := (mem_range.mp hl).trans_le hj
  have ht' : run (t u) j = run (t v) j :=
    prod_congr rfl (fun l hl ↦ ht u v l (huv l (he l hl)))
  have hm' : run (m u) j = run (m v) j :=
    prod_congr rfl (fun l hl ↦ hm l ((he l hl).trans hi) u v (huv.mono (he l hl).le))
  simp only [pattern, grow, ht', hm']

/-- Choose a single finite box with bounded rescalings. For any required
modulus and bound on the old scalar coefficients, a sufficiently divisible
common factor `D` then makes the desired test a `Cube.Window`. -/
theorem product_grid (n C : ℕ) (K : Type) [Fintype K] [Nonempty K] :
    ∃ (box : Finset Lab) (_ : box.Nonempty) (t : Lab → ℕ → ℕ) (R : ℕ),
      0 < R ∧ (∀ u i, i < n → 0 < t u i ∧ t u i ≤ R) ∧
      ∀ (L H : ℕ), 0 < L → 0 < H → ∃ D₀ : ℕ, 0 < D₀ ∧
      ∀ D : ℕ, 0 < D → D₀ ∣ D → ∀ k : ℕ → ℕ, (∀ i < n, 0 < k i ∧ k i ≤ H) →
      ∀ χ : ℤ → K, Cube.Window n L box (fun u m q ↦
        Next n C χ (pattern D (grow k (t u)) m)
          ((D:ℤ) * (((∏ i ∈ range n, m i) : ℕ) * (q:ℤ)))) := by
  classical
  obtain ⟨box, hb, t, R, hR, hp, ht, hloc, hgrid⟩ :=
    grid n (n*n) (Dir n C) (Dir n C → K) weight inactive (shifts n C)
  refine ⟨box, hb, t, R, hR, fun u i hi ↦ ⟨hp u i, ht u i hi⟩, ?_⟩
  intro L H hL hH
  obtain ⟨D₀, hD₀, hnorm⟩ := normalize n C L H hL hH
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD hd k hk χ m hlow hfix
  obtain ⟨s, hs, he⟩ := hnorm D hD hd k hk
  let F (x : Dir n C) (u : Lab) := s x * scale n weight (m u) x
  obtain ⟨U, hU, hmod, hwin⟩ := hgrid F (fun x ↦ low_direction x (s x) m hlow)
  refine ⟨U, fun u _ ↦ hU _ (fun x _ ↦ dvd_mul_of_dvd_left (hs x) _) u, ?_, ?_⟩
  · -- Inactive terms are already fixed; active terms all contain `m u i`.
    intro i hi u _ v _ huv
    refine hmod i hi u v huv (m u i:ℤ) ?_ ?_
    · intro x hx a ha
      refine congrArg (s x * ·) (prod_congr rfl ?_)
      intro j hj
      by_cases hji : j < i
      · rw [hfix j (mem_range.mp hj) u a (ha.mono hji.le)]
      · rw [inactive i j (not_lt.mp hji) x hx, pow_zero, pow_zero]
    · intro x hx a ha
      rw [hfix i hi u a ha]
      exact dvd_mul_of_dvd_right ((dvd_pow_self _ hx).trans
        (dvd_prod_of_mem (fun j ↦ (m a j:ℤ) ^ weight j x) (mem_range.mpr hi))) _
  · intro z
    let y (u : Lab) := pattern D (grow k (t u)) (m u)
    let f (i : ℕ) (u : Lab) (r : ℤ) := score (n:=n) (C:=C) χ D i (y u) (z+r)
    have hf (i) (hi : i < n) (u v) (huv : Same i u v) : f i u = f i v := by
      funext r x
      have hprod : ∏ j ∈ x.A ∩ range i, y u j = ∏ j ∈ x.A ∩ range i, y v j :=
        prod_congr rfl fun _ hj ↦ old_same D k t m hloc hfix hi huv (mem_range.mp (mem_inter.mp hj).2)
      simp only [f, score, coeff, hprod]
    obtain ⟨u, hu, hw⟩ := hwin f hf
    refine ⟨u, hu, ?_⟩
    intro q hq
    rw [hq]
    refine force_next χ D (y u) (z + U u) (fun x ↦ F x u) (scale n weight (t u))
      (fun x ↦ he x (t u) (m u)) ?_
    intro i hi v hv hwv
    simpa only [f, add_assoc] using hw i hi v hv hwv

end Erdos172.Tri

/-!
# Extending a triangular pattern

Growth rescales each old entry by its cumulative product of steps. We absorb
these factors into the coefficients allowed by `Good`, reserving one extra
factor for the anchor's row index. The two updates only affect the new row.
-/

namespace Erdos172.Tri
open Function Finset

/-- Use the same product bound first for the steps, then for the row multipliers. -/
private lemma prod_bound {n R : ℕ} (hR : 0 < R) {f : ℕ → ℕ}
    (hf : ∀ i < n, 0 < f i ∧ f i ≤ R) (S : Finset ℕ) (hS : S ⊆ range n) :
    0 < ∏ j ∈ S, f j ∧ ∏ j ∈ S, f j ≤ R^n := by
  constructor
  · exact prod_pos fun j hj ↦ (hf j (mem_range.mp (hS hj))).1
  · refine (prod_le_pow_card S f R fun j hj ↦ (hf j (mem_range.mp (hS hj))).2).trans ?_
    exact Nat.pow_le_pow_right hR ((card_le_card hS).trans (card_range n).le)

private lemma run_bound {n R : ℕ} (hR : 0 < R) {t : ℕ → ℕ}
    (ht : ∀ i < n, 0 < t i ∧ t i ≤ R) :
    ∀ i < n, 0 < run t i ∧ run t i ≤ R^n :=
  fun i hi ↦ prod_bound hR ht (range (i+1)) (range_mono (Nat.succ_le_of_lt hi))

theorem grow_bound {n H R : ℕ} (hH : 0 < H) (hR : 0 < R)
    {k t : ℕ → ℕ} (hk : ∀ i < n, 0 < k i ∧ k i ≤ H) (ht : ∀ i < n, 0 < t i ∧ t i ≤ R) :
    ∀ i < n+1, 0 < (update (grow k t) n 1) i ∧ (update (grow k t) n 1) i ≤ H * R^n := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [update_of_ne hi.ne, grow]
    obtain ⟨hk₀, hkH⟩ := hk i hi
    obtain ⟨hr₀, hrR⟩ := run_bound hR ht i hi
    exact ⟨Nat.mul_pos hk₀ hr₀, Nat.mul_le_mul hkH hrR⟩
  · rw [update_self]
    exact ⟨Nat.one_pos, Nat.mul_pos hH (Nat.pow_pos hR)⟩

/-- With the anchor value supplied separately, `Next` reads only the strict prefix. -/
private lemma next_prefix {K : Type} {n C : ℕ} {χ : ℤ → K} {x z : ℕ → ℤ} {y : ℤ}
    (hz : ∀ j < n, z j = x j) (h : Next n C χ x y) : Next n C χ z y := by
  have he (S : Finset ℕ) (hS : S ⊆ range n) (e : ℕ) : coeff z S e = coeff x S e :=
    congrArg ((e : ℤ) * ·) (prod_congr rfl fun j hj ↦ hz j (mem_range.mp (hS hj)))
  intro A hA c hc hcC T hT d hd
  have hsum : ∑ B ∈ T, coeff z B (d B) = ∑ B ∈ T, coeff x B (d B) :=
    sum_congr rfl fun B hB ↦ he B (hT B hB).1 (d B)
  rw [he A hA c, hsum]
  exact h A hA c hc hcC T hT d hd

/-- Absorb a pointwise scaling into the available coefficient budget. -/
private lemma good_rescale {K : Type} {n C L : ℕ} (hL : 0 < L)
    {χ : ℤ → K} {x z : ℕ → ℤ} {r : ℕ → ℕ}
    (hr : ∀ i < n, 0 < r i ∧ r i ≤ L) (hz : ∀ i, z i = (r i : ℤ) * x i)
    (h : Good n (C * L^(n+1)) χ x) : Good n C χ z := by
  have he (S : Finset ℕ) (e : ℕ) : coeff z S e = coeff x S (e * ∏ j ∈ S, r j) := by
    simp only [coeff, hz, prod_mul_distrib, Nat.cast_mul, Nat.cast_prod, mul_assoc]
  intro i hi A hA c hc hcC T hT d hd
  -- Each summand uses at most n factors, while the anchor also uses r i.
  let c' := c * ((∏ a ∈ A, r a) * r i)
  let d' (B : Finset ℕ) := d B * ∏ b ∈ B, r b
  obtain ⟨hA₀, hAL⟩ := prod_bound hL hr A (hA.trans (range_mono hi.le))
  obtain ⟨hi₀, hiL⟩ := hr i hi
  have hc' : 0 < c' := Nat.mul_pos hc (Nat.mul_pos hA₀ hi₀)
  have hc'le : c' ≤ C * L^(n+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul hcC (Nat.mul_le_mul hAL hiL)
  have hd' : ∀ B ∈ T, d' B ≤ C * L^(n+1) := by
    intro B hB
    have hb := (prod_bound hL hr B ((hT B hB).1.trans (range_mono hi.le))).2
    exact Nat.mul_le_mul (hd B hB) (hb.trans (Nat.pow_le_pow_right hL (Nat.le_succ n)))
  have anchor : coeff z A c * z i = coeff x A c' * x i := by
    rw [he, hz]
    simp only [coeff, c', Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
  rw [anchor]
  simp only [he]
  exact h i hi A hA c' hc' hc'le T hT d' hd'

theorem preserve {K : Type} {D n C R : ℕ} (hR : 0 < R) {χ : ℤ → K} {k t m : ℕ → ℕ} {q : ℕ}
    (ht : ∀ i < n, 0 < t i ∧ t i ≤ R)
    (h : Good n (C * (R^n)^(n+1)) χ (pattern D k m))
    (hn : Next n C χ (pattern D (grow k t) m)
      ((D:ℤ) * (((∏ i ∈ range n, m i) : ℕ) * (q:ℤ)))) :
    Good (n+1) C χ (pattern D (update (grow k t) n 1) (update m n q)) := by
  -- Even the inclusive product at an earlier index misses the update at n.
  have prefix_eq (j : ℕ) (hj : j < n) :
      pattern D (update (grow k t) n 1) (update m n q) j = pattern D (grow k t) m j := by
    have hnj : n ∉ range (j+1) := fun hmem ↦ hj.not_ge (Nat.le_of_lt_succ (mem_range.mp hmem))
    simp only [pattern, run, update_of_ne hj.ne, prod_update_of_notMem hnj]
  intro i hi
  refine next_prefix (x := pattern D (grow k t) m)
    (fun j hj ↦ prefix_eq j (hj.trans_le (Nat.le_of_lt_succ hi))) ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [prefix_eq i hi]
    refine good_rescale (Nat.pow_pos hR) (run_bound hR ht) ?_ h i hi
    intro j
    simp only [pattern, grow, Nat.cast_mul, mul_assoc, mul_left_comm]
  · -- At the new index the scalar is 1 and the last step of the product is q.
    simpa only [pattern, run, update_self, Nat.cast_one, mul_one, prod_range_succ,
      prod_update_of_notMem notMem_range_self, Nat.cast_mul] using hn

end Erdos172.Tri

/-!
# The affine array induction

A pattern on each word of a bit cube is produced, not just one good tuple.
The scalars are common to all words; the remaining factors are affine on
the cube and coprime at distinct nodes. Enlarging the cube in the induction
hypothesis allows the internal grid labels and the CRT masks to be used as
bits of this same cube.
-/

namespace Erdos172.Tri
open Finset Function

/-- All bounds are fixed uniformly in the coloring and in the choice of
sufficiently divisible `D`. The bit levels indicate the first row where
each bit can enter the pattern. -/
theorem arrays (K : Type) [Fintype K] [Nonempty K] (n : ℕ) :
    ∀ (C : ℕ) (B : Type) [Fintype B] (l : B → ℕ), (∀ i, l i < n) →
    ∀ (L : ℕ), 0 < L → ∀ η : ℝ, 0 < η →
    ∃ H D₀ : ℕ, 0 < H ∧ 0 < D₀ ∧ ∀ D : ℕ, 0 < D → D₀ ∣ D → ∀ χ : ℤ → K,
      ∃ (k : ℕ → ℕ) (m : Cube.Word B → ℕ → ℕ),
        (∀ i < n, 0 < k i ∧ k i ≤ H) ∧ Cube.Family n L η l m ∧
        ∀ a, Good n C χ (pattern D k (m a)) := by
  induction n with
  | zero =>
    intro C B _ l hl L hL η hη
    refine ⟨1,1,one_pos,one_pos,fun _ _ _ _ ↦ ⟨fun _ ↦ 1,fun _ _ ↦ 1,?_,?_,?_⟩⟩
    · simp
    · constructor <;> simp
    · simp [Good]
  | succ n ih =>
    intro C B _ l hl L hL η hη
    -- The box and step bound are independent of every arithmetic choice.
    obtain ⟨box, hb, t, R, hR, ht, hgrid⟩ := product_grid n C K
    obtain ⟨E, iE, r, hr, L', hL', ε, hε, hc⟩ := Cube.couple n box hb B l hl L hL η hη
    -- Now the required coefficient budget for all the old rows is known.
    obtain ⟨H, D₁, hH, hD₁, hold⟩ := ih (C * (R^n)^(n+1)) E r hr L' hL' ε hε
    obtain ⟨D₂, hD₂, hw⟩ := hgrid L' H hL' hH
    refine ⟨H * R^n, D₁ * D₂, Nat.mul_pos hH (Nat.pow_pos hR), Nat.mul_pos hD₁ hD₂, ?_⟩
    intro D hD hdiv χ
    obtain ⟨k, m, hk, hm, hgood⟩ := hold D hD ((Nat.dvd_mul_right ..).trans hdiv) χ
    have htest := hw D hD ((Nat.dvd_mul_left ..).trans hdiv) k hk χ
    obtain ⟨p, _, g, q, hnew, hnext⟩ := hc m hm _ htest
    -- The same path `p` gives the same rescaling for every output word.
    exact ⟨update (grow k (t p)) n 1, fun a ↦ update (m (g a)) n (q a),
      grow_bound hH hR hk (ht p), hnew,
      fun a ↦ preserve hR (ht p) (hgood (g a)) (hnext a)⟩

/-- Forget the auxiliary words and use only unit coefficients. -/
theorem triangular (K : Type) [Fintype K] (χ : ℤ → K) (n : ℕ) :
    ∃ x : ℕ → ℤ, (∀ j < n, 0 < x j) ∧
      ∀ j < n, ∀ A ⊆ range j, ∀ T : Finset (Finset ℕ),
        (∀ B ∈ T, B ⊆ range j ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b) →
        χ (x j * (∏ a ∈ A, x a) + ∑ B ∈ T, ∏ b ∈ B, x b) = χ (x j * (∏ a ∈ A, x a)) := by
  let _ : Nonempty K := ⟨χ 0⟩
  obtain ⟨H, D, _, hD, h⟩ := arrays K n 1 Empty Empty.elim (fun i ↦ i.elim) 1 one_pos 1 one_pos
  obtain ⟨k, m, hk, hm, hg⟩ := h D hD (dvd_refl _) χ
  let a : Cube.Word Empty := Empty.elim
  refine ⟨pattern D k (m a), ?_, ?_⟩
  · intro j hj
    have hrun : 0 < run (m a) j := by
      refine prod_pos fun i hi ↦ Nat.zero_lt_one.trans (hm.clean a i ?_).1
      exact (mem_range.mp hi).trans_le hj
    have hkj := (hk j hj).1
    unfold pattern
    positivity
  · intro j hj A hA T hT
    have he := hg a j hj A hA 1 one_pos le_rfl T hT (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    simpa only [coeff, Nat.cast_one, one_mul, mul_comm] using he

end Erdos172.Tri

/-!
# Extracting simultaneous monochromatic sums and products

We take ultrafilter limits twice: first over the lengths of the available grids,
then over fresh indices in a product. This gives a single coloring of sizes
which can be realized on arbitrarily large finite sets of indices. An additive
idempotent ultrafilter supplies distinct block sizes with monochromatic sums.
-/

namespace Erdos172
namespace ExtractAux

open Finset Filter

variable {K : Type}

private def Good (c : ℤ → K) (n : ℕ) (x : ℕ → ℤ) : Prop :=
  (∀ j < n, 0 < x j) ∧ ∀ j < n, ∀ A ⊆ Finset.range j, ∀ T : Finset (Finset ℕ),
    (∀ B ∈ T, B ⊆ Finset.range j ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b) →
    c (x j * (∏ a ∈ A, x a) + ∑ B ∈ T, ∏ b ∈ B, x b) = c (x j * (∏ a ∈ A, x a))

section FiniteColors

variable [Finite K]

private lemma limitColor (U : Ultrafilter ℕ) (f : ℕ → K) :
    ∃ a, ∀ᶠ i in U, f i = a :=
  Ultrafilter.eventually_exists_iff.mp (.of_forall fun i => ⟨f i, rfl⟩)

/-- The color of `s` with `k` further generic indices. -/
private noncomputable def future (F : Finset ℕ → K) : ℕ → Finset ℕ → K
  | 0, s => F s
  | k + 1, s => (limitColor (hyperfilter ℕ) (fun i => future F k (insert i s))).choose

/-- Realize the colors simultaneously on all subsets of a finite set. Keeping
`r` extra levels of the limits allows one more point to be adjoined. -/
private lemma homogeneous (F : Finset ℕ → K) (m r : ℕ) :
    ∃ t : Finset ℕ, t.card = m ∧ ∀ s ⊆ t, ∀ k ≤ r,
      future F k s = future F (s.card + k) ∅ := by
  induction m generalizing r with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨t, ht, h⟩ := ih (r + 1)
    have fresh : ∀ᶠ i in hyperfilter ℕ, i ∉ t := t.finite_toSet.compl_mem_hyperfilter
    have step : ∀ᶠ i in hyperfilter ℕ, ∀ s ∈ t.powerset, ∀ k ∈ range (r + 1),
        future F k (insert i s) = future F (k + 1) s := by
      simp only [eventually_all_finset]
      exact fun s _ k _ => (limitColor _ (fun i => future F k (insert i s))).choose_spec
    obtain ⟨i, hi, hstep⟩ := (fresh.and step).exists
    refine ⟨insert i t, by rw [card_insert_of_notMem hi, ht], ?_⟩
    intro s hs k hk
    by_cases his : i ∈ s
    · have hsub := subset_insert_iff.mp hs
      have he := hstep (s.erase i) (mem_powerset.mpr hsub) k (mem_range.mpr (Nat.lt_succ_of_le hk))
      rw [insert_erase his] at he
      rw [he, h _ hsub _ (Nat.succ_le_succ hk), show (s.erase i).card + (k + 1) = s.card + k by
        have := card_erase_add_one his
        omega]
    · exact h s ((subset_insert_iff_of_notMem his).mp hs) k (Nat.le_succ_of_le hk)

/-- One size coloring works for every requested length, even though the
integer sequence in the hypothesis can be different for each length. -/
private lemma uniformColor (c : ℤ → K) (h : ∀ n, ∃ x, Good c n x) :
    ∃ d : ℕ → K, ∀ r, ∃ (n : ℕ) (x : ℕ → ℤ) (t : Finset ℕ),
      Good c n x ∧ t.card = r ∧ t ⊆ range n ∧
      ∀ s ⊆ t, c (∏ i ∈ s, x i) = d s.card := by
  choose x hx using h
  let F (s : Finset ℕ) := (limitColor (hyperfilter ℕ) (fun n => c (∏ i ∈ s, x n i))).choose
  refine ⟨fun k => future F k ∅, ?_⟩
  intro r
  obtain ⟨t, ht, hF⟩ := homogeneous F r 0
  have hsub : ∀ᶠ n in hyperfilter ℕ, ∀ i ∈ t, i < n :=
    (eventually_all_finset t).mpr fun i _ =>
      (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop
  have heq : ∀ᶠ n in hyperfilter ℕ, ∀ s ∈ t.powerset, c (∏ i ∈ s, x n i) = F s :=
    (eventually_all_finset t.powerset).mpr fun s _ =>
      (limitColor _ (fun n => c (∏ i ∈ s, x n i))).choose_spec
  obtain ⟨n, hn, hval⟩ := (hsub.and heq).exists
  refine ⟨n, x n, t, hx n, ht, fun i hi => mem_range.mpr (hn i hi), ?_⟩
  intro s hs
  exact (hval s (mem_powerset.mpr hs)).trans (hF s hs 0 le_rfl)

end FiniteColors

section Sizes

local instance : Add (Ultrafilter ℕ) := Ultrafilter.add

/-- An additive idempotent supported on positive integers is unbounded. -/
private lemma largeIdempotent :
    ∃ U : Ultrafilter ℕ, U + U = U ∧ ∀ r : ℕ, ∀ᶠ i in ↑U, r ≤ i := by
  have pos : ∀ (a : Stream' ℕ) (m : ℕ), m ∈ Hindman.FS a → (∀ n, 0 < a.get n) → 0 < m := by
    intro a m hm
    induction hm with
    | head' a => exact fun ha => ha 0
    | tail' a m _ ih => exact fun ha => ih (fun i => ha (i + 1))
    | cons' a m _ _ => exact fun ha => Nat.add_pos_left (ha 0) m
  obtain ⟨U, hU, hFS⟩ := Hindman.exists_idempotent_ultrafilter_le_FS (Stream'.const (1 : ℕ))
  have hpos : ∀ᶠ i in ↑U, 0 < i := hFS.mono fun m hm => pos _ _ hm (by simp)
  refine ⟨U, hU, ?_⟩
  intro r
  induction r with
  | zero => exact .of_forall (fun i => Nat.zero_le i)
  | succ r ih =>
    have h : ∀ᶠ i in ↑(U + U), r + 1 ≤ i := by
      rw [Ultrafilter.eventually_add]
      exact ih.mono fun i hi => hpos.mono fun j hj => Nat.add_le_add hi hj
    rwa [hU] at h

/-- At each step choose the new least size `i`, then require all sums `j`
from the remaining sizes to satisfy both `P j` and `P (i + j)`. -/
private lemma chooseSizes (U : Ultrafilter ℕ) (hU : U + U = U)
    (hlarge : ∀ r : ℕ, ∀ᶠ i in ↑U, r ≤ i)
    (m r : ℕ) (P : ℕ → Prop) (hP : ∀ᶠ i in U, P i) :
    ∃ I : Finset ℕ, I.card = m ∧ (∀ i ∈ I, r ≤ i) ∧
      ∀ S ⊆ I, S.Nonempty → P (∑ i ∈ S, i) := by
  induction m generalizing r P with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    have h : ∀ᶠ i in U, ∀ᶠ j in U, P (i + j) := by
      rw [← Ultrafilter.eventually_add, hU]
      exact hP
    obtain ⟨i, hir, hi, h'⟩ := ((hlarge r).and (hP.and h)).exists
    obtain ⟨I, hc, hI, hS⟩ := ih (i + 1) (fun j => P j ∧ P (i + j)) (hP.and h')
    have hiI : i ∉ I := fun hi => Nat.lt_irrefl _ (hI i hi)
    refine ⟨insert i I, by rw [card_insert_of_notMem hiI, hc], ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hir
      · exact hir.trans (Nat.le_of_lt (hI j hj))
    intro S hsub hne
    by_cases his : i ∈ S
    · rw [← add_sum_erase _ _ his]
      rcases (S.erase i).eq_empty_or_nonempty with h0 | hne'
      · simpa [h0] using hi
      · exact (hS _ (subset_insert_iff.mp hsub) hne').2
    · exact (hS _ ((subset_insert_iff_of_notMem his).mp hsub) hne).1

private lemma sizeColor [Finite K] (d : ℕ → K) (m : ℕ) :
    ∃ (a : K) (I : Finset ℕ), I.card = m ∧ (∀ i ∈ I, 2 ≤ i) ∧
      ∀ S ⊆ I, S.Nonempty → d (∑ i ∈ S, i) = a := by
  obtain ⟨U, hU, hlarge⟩ := largeIdempotent
  obtain ⟨a, ha⟩ := limitColor U d
  exact ⟨a, chooseSizes U hU hlarge m 2 (fun i => d i = a) ha⟩

end Sizes

/-- Index the blocks by their sizes. Put the prefixes `P i` in increasing
order of size, followed by the final indices `j i` in *decreasing* order.
Thus the least size in a sum will have the last final index. -/
private lemma blocks (I t : Finset ℕ) (r : ℕ) (hI : ∀ i ∈ I, 2 ≤ i ∧ i < r)
    (ht : t.card = r * r + r) :
    ∃ (P : ℕ → Finset ℕ) (j : ℕ → ℕ),
      (∀ i ∈ I, insert (j i) (P i) ⊆ t ∧ P i ⊆ range (j i) ∧ (P i).card + 1 = i) ∧
      ∀ i ∈ I, ∀ k ∈ I, i < k → insert (j k) (P k) ⊆ range (j i) ∧
        ∀ a ∈ P i, ∀ b ∈ insert (j k) (P k), a < b := by
  let e (a : ℕ) := if h : a < r * r + r then t.orderEmbOfFin ht ⟨a, h⟩ else 0
  have emem {a : ℕ} (ha : a < r * r + r) : e a ∈ t := by
    simp only [e, dif_pos ha]
    exact t.orderEmbOfFin_mem ht _
  have elt {a b : ℕ} (hab : a < b) (hb : b < r * r + r) : e a < e b := by
    simp only [e, dif_pos hb, dif_pos (hab.trans hb)]
    exact (t.orderEmbOfFin ht).strictMono (Fin.mk_lt_mk.mpr hab)
  let R (i : ℕ) := Ico (i * r) (i * r + (i - 1))
  let J (i : ℕ) := r * r + (r - i)
  let P (i : ℕ) := (R i).image e
  let j (i : ℕ) := e (J i)
  have hJ {i : ℕ} (hi : i ∈ I) : r * r ≤ J i ∧ J i < r * r + r := by
    have := hI i hi
    dsimp [J]
    omega
  have hR {i a : ℕ} (hi : i ∈ I) (ha : a ∈ R i) : i * r ≤ a ∧ a < (i + 1) * r := by
    have := hI i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp ha
    rw [Nat.succ_mul]
    omega
  have bound {i a : ℕ} (hi : i ∈ I) (ha : a ∈ R i) : a < r * r :=
    (hR hi ha).2.trans_le (Nat.mul_le_mul_right r (hI i hi).2)
  have inside {i a : ℕ} (hi : i ∈ I) (ha : a ∈ R i) : a < r * r + r :=
    (bound hi ha).trans_le (Nat.le_add_right _ _)
  have before {i k a : ℕ} (hi : i ∈ I) (hk : k ∈ I) (ha : a ∈ P i) : a < j k := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact elt ((bound hi hb).trans_le (hJ hk).1) (hJ hk).2
  refine ⟨P, j, ?_, ?_⟩
  · intro i hi
    refine ⟨insert_subset_iff.mpr ⟨emem (hJ hi).2, ?_⟩,
      fun _ ha => mem_range.mpr (before hi hi ha), ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact emem (inside hi hb)
    · have mono : StrictMonoOn e (R i) := fun _ _ _ hb hab => elt hab (inside hi hb)
      have := hI i hi
      dsimp [P]
      rw [card_image_of_injOn mono.injOn, Nat.card_Ico]
      omega
  · intro i hi k hk hik
    constructor
    · have hlt : J k < J i := by
        have := hI k hk
        dsimp [J]
        omega
      exact insert_subset_iff.mpr ⟨mem_range.mpr (elt hlt (hJ hi).2),
        fun _ ha => mem_range.mpr (before hk hi ha)⟩
    · intro a ha b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact before hi hk ha
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      apply elt _ (inside hk hb')
      exact (hR hi ha').2.trans_le ((Nat.mul_le_mul_right r hik).trans (hR hk hb').1)

/-- Form the products over the blocks. For a product we take the disjoint
union; for a sum we apply `Good` at the last index of the smallest block. -/
private lemma monochromatic [Finite K] (c : ℤ → K) (h : ∀ n, ∃ x, Good c n x) (m : ℕ) :
    ∃ (a : K) (I : Finset ℕ) (z : ℕ → ℤ), I.card = m ∧ (∀ i ∈ I, 0 < z i) ∧
      ∀ S ⊆ I, S.Nonempty → c (∑ i ∈ S, z i) = a ∧ c (∏ i ∈ S, z i) = a := by
  obtain ⟨d, hd⟩ := uniformColor c h
  obtain ⟨a, I, hc, hmin, hsize⟩ := sizeColor d m
  let r := I.sup id + 1
  have hI (i : ℕ) (hi : i ∈ I) : 2 ≤ i ∧ i < r :=
    ⟨hmin i hi, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  obtain ⟨n, x, t, hx, ht, htn, hcolor⟩ := hd (r * r + r)
  obtain ⟨P, j, hP, hord⟩ := blocks I t r hI ht
  let B (i : ℕ) := insert (j i) (P i)
  let z (i : ℕ) := ∏ b ∈ B i, x b
  have hnot (i : ℕ) (hi : i ∈ I) : j i ∉ P i :=
    fun hj => notMem_range_self ((hP i hi).2.1 hj)
  have hcard (i : ℕ) (hi : i ∈ I) : (B i).card = i :=
    (card_insert_of_notMem (hnot i hi)).trans (hP i hi).2.2
  have hinj : Set.InjOn B I := by
    intro i hi k hk he
    exact (hcard i hi).symm.trans ((congrArg Finset.card he).trans (hcard k hk))
  have disj {i k : ℕ} (hi : i ∈ I) (hk : k ∈ I) (hik : i < k) : Disjoint (B i) (B k) := by
    obtain ⟨hsub, hlt⟩ := hord i hi k hk hik
    refine disjoint_left.mpr fun b hb hb' => ?_
    rcases mem_insert.mp hb with rfl | hb
    · exact notMem_range_self (hsub hb')
    · exact lt_irrefl _ (hlt b hb b hb')
  have products (S : Finset ℕ) (hS : S ⊆ I) (hne : S.Nonempty) : c (∏ i ∈ S, z i) = a := by
    have hdS : Set.PairwiseDisjoint (S : Set ℕ) B := by
      intro i hi k hk hik
      rcases lt_or_gt_of_ne hik with hlt | hlt
      · exact disj (hS hi) (hS hk) hlt
      · exact (disj (hS hk) (hS hi) hlt).symm
    have hsub : S.biUnion B ⊆ t := by
      intro b hb
      obtain ⟨i, hi, hbi⟩ := mem_biUnion.mp hb
      exact (hP i (hS hi)).1 hbi
    have hsum : (S.biUnion B).card = ∑ i ∈ S, i := by
      rw [card_biUnion hdS]
      exact sum_congr rfl fun i hi => hcard i (hS hi)
    rw [← prod_biUnion (f := x) hdS, hcolor _ hsub, hsum]
    exact hsize S hS hne
  refine ⟨a, I, z, hc, ?_, ?_⟩
  · intro i hi
    exact prod_pos fun b hb => hx.1 b (mem_range.mp (htn ((hP i hi).1 hb)))
  intro S hS hne
  refine ⟨?_, products S hS hne⟩
  let i := S.min' hne
  have hiS : i ∈ S := S.min'_mem hne
  have hi := hS hiS
  have hj : j i < n := mem_range.mp (htn ((hP i hi).1 (mem_insert_self _ _)))
  have hz : z i = x (j i) * ∏ b ∈ P i, x b := prod_insert (hnot i hi)
  have inj : Set.InjOn B (S.erase i) := hinj.mono fun _ hk => hS (mem_erase.mp hk).2
  calc
    c (∑ k ∈ S, z k) = c (z i) := by
      rw [← add_sum_erase S z hiS, hz, ← sum_image (f := fun C => ∏ b ∈ C, x b) inj]
      apply hx.2 (j i) hj (P i) (hP i hi).2.1
      intro C hC
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hC
      have hkI := hS (mem_erase.mp hk).2
      have hik : i < k := S.min'_lt_of_mem_erase_min' hne hk
      obtain ⟨hsub, hlt⟩ := hord i hi k hkI hik
      refine ⟨hsub, ?_, hlt⟩
      rw [hcard k hkI]
      have := (hP i hi).2.2
      omega
    _ = a := by simpa using products {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)

/-- Since all the values are positive, taking natural representatives
intertwines both sums and products with the original integer operations. -/
private lemma naturalColors [Finite K] (g : ℕ → K)
    (h : ∀ n, ∃ x, Good (fun z => g z.natAbs) n x) (m : ℕ) :
    ∃ (a : K) (I : Finset ℕ) (z : ℕ → ℕ), I.card = m ∧ (∀ i ∈ I, 0 < z i) ∧
      ∀ S ⊆ I, S.Nonempty → g (∑ i ∈ S, z i) = a ∧ g (∏ i ∈ S, z i) = a := by
  obtain ⟨a, I, y, hc, hpos, hmono⟩ := monochromatic (fun z => g z.natAbs) h m
  let z (i : ℕ) := (y i).toNat
  have hy (i : ℕ) (hi : i ∈ I) : y i = (z i : ℤ) :=
    (Int.toNat_of_nonneg (hpos i hi).le).symm
  refine ⟨a, I, z, hc, ?_, ?_⟩
  · intro i hi
    have := hpos i hi
    rw [hy i hi] at this
    exact_mod_cast this
  intro S hS hne
  have hs : (∑ i ∈ S, y i) = ((∑ i ∈ S, z i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i hi => hy i (hS hi)
  have hp : (∏ i ∈ S, y i) = ((∏ i ∈ S, z i : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i hi => hy i (hS hi)
  simpa only [hs, hp, Int.natAbs_natCast] using hmono S hS hne

private def tag (x : ℕ) : Fin 2 := ⟨x.log2 % 2, Nat.mod_lt _ (by decide)⟩

private lemma tag_double {x : ℕ} (hx : 0 < x) : tag (x + x) ≠ tag x := by
  intro he
  have h := congrArg Fin.val he
  change (x + x).log2 % 2 = x.log2 % 2 at h
  rw [← two_mul, Nat.log2_two_mul hx.ne'] at h
  omega

end ExtractAux

open ExtractAux Finset in
/-- Extract simultaneous monochromatic sums and products from arbitrarily
long positive integer sequences with the triangular stability property. -/
theorem extract
    (h : ∀ (K : Type) [Fintype K] (c : ℤ → K) (n : ℕ), ∃ x : ℕ → ℤ,
      (∀ j < n, 0 < x j) ∧ ∀ j < n, ∀ A ⊆ Finset.range j, ∀ T : Finset (Finset ℕ),
        (∀ B ∈ T, B ⊆ Finset.range j ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b) →
        c (x j * (∏ a ∈ A, x a) + ∑ B ∈ T, ∏ b ∈ B, x b) = c (x j * (∏ a ∈ A, x a))) :
    ∀ (n : ℕ) (color : ℕ → Fin n) (m : ℕ), ∃ A : Finset ℕ,
      m ≤ A.card ∧ (∀ x ∈ A, 0 < x) ∧ ∃ col : Fin n, ∀ B ⊆ A, B.Nonempty →
      color (∑ b ∈ B, b) = col ∧ color (∏ b ∈ B, b) = col := by
  intro n color m
  let g (x : ℕ) := (color x, tag x)
  obtain ⟨a, I, z, hc, hpos, hmono⟩ := naturalColors g (h _ (fun z => g z.natAbs)) m
  -- Two equal values would give a singleton and its double the same tag.
  have hinj : Set.InjOn z I := by
    intro i hi k hk he
    by_contra hne
    have hs := (hmono {k} (singleton_subset_iff.mpr hk) (singleton_nonempty _)).1
    have ht := (hmono {i, k} (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hk⟩)
      (by simp)).1
    rw [sum_singleton] at hs
    rw [sum_pair hne, he] at ht
    exact tag_double (hpos k hk) (congrArg Prod.snd (ht.trans hs.symm))
  refine ⟨I.image z, ?_, ?_, a.1, ?_⟩
  · rw [card_image_of_injOn hinj, hc]
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact hpos i hi
  intro B hB hne
  obtain ⟨J, hJ, heq⟩ := subset_image_iff.mp hB
  subst B
  have hj : Set.InjOn z J := hinj.mono (fun _ hi => hJ hi)
  obtain ⟨hs, hp⟩ := hmono J hJ (image_nonempty.mp hne)
  rw [sum_image hj, prod_image hj]
  exact ⟨congrArg Prod.fst hs, congrArg Prod.fst hp⟩

end Erdos172

theorem OMA.solution : type_of% @OMA.S_erdos_172.main :=
  Erdos172.extract Erdos172.Tri.triangular
