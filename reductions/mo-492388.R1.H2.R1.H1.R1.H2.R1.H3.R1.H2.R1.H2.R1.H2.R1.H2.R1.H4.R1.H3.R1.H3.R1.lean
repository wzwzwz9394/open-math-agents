import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1

open private Level Move LeastHeight Menu WinsWhen
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private Projection RegularInput
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private LimitCuts from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open private restrictMove interval HasLadder ladder ladderIndex ladderIndexSpec
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open private StableCeilings Residual CutExhaustion countable_separated
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
open private NewCutsLocally finite_terminal
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

/-- The points of a move, then its limit cuts, the limit cuts of those cuts, and so on. -/
private def Tower {T : Set ℝ} (e : T ≃ Level T) (A : Move T) : ℕ → Set (Level T)
  | 0 => {v | (e.symm v).val ∈ A.val}
  | d + 1 => LimitCuts (Tower e A d)

/-- The first limit cut of a set above a position. -/
private def Ceiling {T : Set ℝ} (S : Set (Level T)) (b c : Level T) : Prop :=
  c ∈ LimitCuts S ∧ b < c ∧ ∀ a ∈ LimitCuts S, b < a → c ≤ a

/-- One step down from a ceiling to a member below an early ladder point. -/
private def Down {T : Set ℝ} (S : Set (Level T)) (n : ℕ) (c b : Level T) : Prop :=
  b ∈ S ∧ Ceiling S b c ∧ ladderIndex c b ≤ n

/-- A route of ceilings from a cut at depth `d` down to a point of the move. -/
private def Route {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (n : ℕ) :
    ℕ → Level T → Level T → Prop
  | 0, c, v => c = v
  | d + 1, c, v => ∃ b, Down (Tower e A d) n c b ∧ Route e A n d b v

/-- At some round, a route with small parameters joins a chosen cut to the point. -/
private def Caught {T : Set ℝ} (e : T ≃ Level T) (C : Menu T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ (hx : x ∈ T) (n i d : ℕ), i ≤ n ∧ d ≤ n ∧ x ∈ interval i ∧
    ∃ c ∈ C n (A n) (A (n + 1)),
      Route e (restrictMove (A n) (interval i)) n d c (e ⟨x, hx⟩)

private theorem tower_countable {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (d : ℕ) :
    (Tower e A d).Countable := by
  induction d with
  | zero =>
    exact A.property.1.preimage_of_injOn
      ((Subtype.val_injective.comp e.symm.injective).injOn)
  | succ d ih =>
    change (LimitCuts (Tower e A d)).Countable
    apply countable_separated ih
    intro a _ b hb hab
    obtain ⟨y, hy, hay, hyb⟩ := (hb.2 a hab).nonempty
    exact ⟨y, hy, hay, hyb⟩

private theorem limit_ladder {T : Set ℝ} {S : Set (Level T)} (hS : S.Countable)
    {c : Level T} (hc : c ∈ LimitCuts S) : HasLadder c := by
  obtain ⟨l, hl⟩ := (hS.mono (inter_subset_left (t := Iio c))).exists_eq_range hc.1.nonempty
  refine ⟨l, fun n => (hl.symm ▸ mem_range_self n : l n ∈ S ∩ Iio c).2, fun b hb => ?_⟩
  obtain ⟨y, ⟨hy, hby, hyc⟩, hne⟩ := ((hc.2 b hb).sdiff (finite_singleton b)).nonempty
  obtain ⟨n, hn⟩ := (hl ▸ (⟨hy, hyc⟩ : y ∈ S ∩ Iio c) : y ∈ range l)
  exact ⟨n, hn.symm ▸ lt_of_le_of_ne hby (fun h => hne h.symm)⟩

/-- Only finitely many members below a bound `b < c` have `c` as their ceiling. -/
private theorem ceiling_below_finite {T : Set ℝ} (S : Set (Level T)) {b c : Level T}
    (hb : b < c) : {v | v ∈ S ∧ Ceiling S v c ∧ v < b}.Finite := by
  let D := {v | v ∈ S ∧ Ceiling S v c ∧ v < b}
  change D.Finite
  by_contra hD
  have hn : (Set.ofPred (fun z : Level T => (D ∩ Iio z).Infinite)).Nonempty :=
    ⟨b, fun hf => hD (hf.subset fun v hv => ⟨hv, hv.2.2⟩)⟩
  let z := wellFounded_lt.min _ hn
  have hz : (D ∩ Iio z).Infinite := wellFounded_lt.min_mem _ hn
  have hmin (y : Level T) (hy : y < z) : (D ∩ Iio y).Finite := by
    by_contra hinf
    exact wellFounded_lt.not_lt_min _ (show y ∈ Set.ofPred
      (fun z : Level T => (D ∩ Iio z).Infinite) from hinf) hy
  have hzb : z ≤ b := le_of_not_gt fun h => hD ((hmin b h).subset fun v hv => ⟨hv, hv.2.2⟩)
  have hcut : z ∈ LimitCuts S := by
    refine ⟨hz.mono fun v hv => ⟨hv.1.1, hv.2⟩, fun y hy => ?_⟩
    exact (hz.sdiff (hmin y hy)).mono fun v hv =>
      ⟨hv.1.1.1, le_of_not_gt fun h => hv.2 ⟨hv.1.1, h⟩, hv.1.2⟩
  obtain ⟨v, hv, hvz⟩ := hz.nonempty
  exact (hzb.trans_lt hb).not_ge (hv.2.1.2.2 z hcut hvz)

private theorem down_finite {T : Set ℝ} {S : Set (Level T)} (hS : S.Countable)
    (n : ℕ) (c : Level T) : {b | Down S n c b}.Finite := by
  by_cases hc : c ∈ LimitCuts S
  · have hl := limit_ladder hS hc
    refine ((finite_Iic n).biUnion (t := fun u => {v | v ∈ S ∧ Ceiling S v c ∧
      v < ladder c u ∧ ladder c u < c}) fun u _ => ?_).subset ?_
    · by_cases hu : ladder c u < c
      · exact (ceiling_below_finite S hu).subset fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩
      · exact finite_empty.subset fun v hv => (hu hv.2.2.2).elim
    · rintro b ⟨hb, hbc, hn⟩
      exact mem_iUnion₂.mpr ⟨ladderIndex c b, hn, hb, hbc, ladderIndexSpec hl hbc.2.1⟩
  · exact finite_empty.subset fun b hb => (hc hb.2.1.1).elim

private theorem route_finite {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (n d : ℕ) :
    ∀ c, {v | Route e A n d c v}.Finite := by
  induction d with
  | zero => exact fun c => (finite_singleton c).subset fun v hv => Eq.symm hv
  | succ d ih =>
    intro c
    refine ((down_finite (tower_countable e A d) n c).biUnion fun b _ => ih b).subset ?_
    rintro v ⟨b, hb, hv⟩
    exact mem_iUnion₂.mpr ⟨b, hb, hv⟩

/-- The members with only finitely many members above them, at each small depth and interval. -/
private noncomputable def topMenu {T : Set ℝ} (e : T ≃ Level T) : Menu T := by
  classical
  exact fun n A _ => (Finset.range (n + 1)).biUnion fun i =>
    (Finset.range (n + 1)).biUnion fun d =>
      (finite_terminal (Tower e (restrictMove A (interval i)) d)).toFinset

/-- It is enough to catch a cut that has a short route of ceilings down to the point. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (C : Menu T), WinsWhen (Caught e C)

/-- Choose finitely many cuts at each round, so that some cut has a short route to the point.
No terminal cut of the move has such a route at any round. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ (p : ℕ → Projection) (L C : Menu T),
      ∀ (A : ℕ → Move T) (x : ℝ), (∀ n, x ∈ (A n).val) →
        (Residual e h hi p L A x ∧ StableCeilings e h A x ∧
          ((∃ a : Cardinal, Cardinal.mk T = Order.succ a) → CutExhaustion e A x) ∧
            NewCutsLocally e h A x) →
        ¬ Caught e (topMenu e) A x → Caught e C A x

theorem closesRoutes : H1 := by
  classical
  intro T e C
  refine ⟨fun n A B => (Finset.range (n + 1)).biUnion fun i =>
    (Finset.range (n + 1)).biUnion fun d => (C n A B).biUnion fun c =>
      (route_finite e (restrictMove A (interval i)) n d c).toFinset.image
        (fun v => (e.symm v).val), ?_⟩
  rintro A x _ ⟨hx, n, i, d, hi, hd, _, c, hc, hr⟩
  refine ⟨n, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr
        ⟨e ⟨x, hx⟩, (Finite.mem_toFinset _).mpr hr, ?_⟩⟩⟩⟩⟩
  rw [e.symm_apply_apply]

theorem main : H1 → H2 →
    OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  classical
  intro h1 h2 T e h hi hh
  obtain ⟨p, L, C, hC⟩ := h2 T e h hi hh
  obtain ⟨F, hF⟩ := h1 T e C
  obtain ⟨G, hG⟩ := h1 T e (topMenu e)
  refine ⟨p, L, fun n A B => F n A B ∪ G n A B, ?_⟩
  intro A x hx hp
  by_cases ht : Caught e (topMenu e) A x
  · obtain ⟨n, hn⟩ := hG A x hx ht
    exact ⟨n, Finset.mem_union_right _ hn⟩
  · obtain ⟨n, hn⟩ := hF A x hx (hC A x hx hp ht)
    exact ⟨n, Finset.mem_union_left _ hn⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
