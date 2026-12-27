import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1

-- Credit: @Whiteoak789

/-! A covering bound for colored points on a line. The two greedy sweeps use only the finite set of points. -/

namespace SigmaSpur

open Finset Real
open scoped Classical

def Thick (S : Finset ℕ) (Y : ℕ → ℝ) (D H : ℝ) (i : ℕ) : Prop :=
  ∀ j : ℝ, j ≤ H → j ≤ Y i + D * ((S.filter fun k => Y i ≤ Y k ∧ Y k < j).card:ℝ)

lemma sweep (S : Finset ℕ) (Y : ℕ → ℝ) {D H : ℝ} (dp : 0 < D)
    (B : Finset ℕ) (sub : B ⊆ S) (bad : ∀ i ∈ B, ¬Thick S Y D H i)
    (L : ℝ) (lh : L ≤ H) (low : ∀ i ∈ B, L ≤ Y i) :
    D * (B.card:ℝ) ≤ H-L := by
  induction B using Finset.strongInductionOn generalizing L with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with h|s
    · simp [h,lh]
    obtain ⟨i,b,f⟩ := exists_min_image B Y s
    have e := bad i b
    unfold Thick at e
    push Not at e
    obtain ⟨j,v,w⟩ := e
    let A := B.filter fun k => ¬Y k < j
    have ij : Y i < j := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) w
    have a : A ⊆ B := filter_subset _ _
    have r : A ⊂ B := (ssubset_iff_of_subset a).mpr ⟨i,b,by simp [A,ij]⟩
    have d := ih A r (a.trans sub) (fun k m => bad k (a m)) j v
      (fun _ m => not_lt.mp (mem_filter.mp m).2)
    have q : (B.filter fun k => Y k < j) ⊆ S.filter fun k => Y i ≤ Y k ∧ Y k < j := by
      intro k t
      obtain ⟨z,p⟩ := mem_filter.mp t
      exact mem_filter.mpr ⟨sub z,f k z,p⟩
    have c : (B.filter fun k => Y k < j).card + A.card = B.card :=
      card_filter_add_card_filter_not _
    rw [←c, Nat.cast_add, mul_add]
    have g := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card q)) dp.le
    linarith only [g,w,d,low i b]

theorem thick_cost (S : Finset ℕ) (Y : ℕ → ℝ) {D L H : ℝ} (dp : 0 < D)
    (lh : L ≤ H) (b : ∀ i ∈ S, L ≤ Y i ∧ Y i ≤ H) :
    D * ((S.filter fun i => ¬Thick S Y D H i).card:ℝ) ≤ H-L := by
  exact sweep S Y dp _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    L lh (fun i h => (b i (mem_filter.mp h).1).1)

def Dense (S : Finset ℕ) (Y : ℕ → ℝ) (D H : ℝ) (i : ℕ) :=
  Thick S Y D (2*H) i ∧ Thick S (-Y) D 0 i

lemma sparse_count (S : Finset ℕ) (Y : ℕ → ℝ) {D H : ℝ} (dp : 0 < D) (hp : 0 ≤ H)
    (b : ∀ i ∈ S, 0 ≤ Y i ∧ Y i ≤ 2*H) :
    ((S.filter (fun i => ¬Dense S Y D H i)).card:ℝ) ≤ 4*H/D := by
  let U := S.filter fun i => ¬Thick S Y D (2*H) i
  let V := S.filter fun i => ¬Thick S (-Y) D 0 i
  have u : D * (U.card:ℝ) ≤ 2*H := by
    simpa using thick_cost S Y dp (by positivity : 0 ≤ 2*H) b
  have v : D * (V.card:ℝ) ≤ 2*H := by
    have q : ∀ i ∈ S, -(2*H) ≤ (-Y) i ∧ (-Y) i ≤ 0 :=
      fun i h => ⟨neg_le_neg (b i h).2,neg_nonpos.mpr (b i h).1⟩
    simpa using thick_cost S (-Y) dp (by simpa using hp : -(2*H) ≤ 0) q
  have s : (S.filter (fun i => ¬Dense S Y D H i)) ⊆ U ∪ V := by
    intro i h
    obtain ⟨s,a⟩ := mem_filter.mp h
    by_cases f : Thick S Y D (2*H) i
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨s,fun e => a ⟨f,e⟩⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨s,f⟩))
  apply (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans (card_union_le _ _))).trans
  rw [le_div_iff₀ dp,Nat.cast_add]
  linarith only [u,v]

def ClassAt (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) : Finset ℕ :=
  S.filter fun i => f i = a

noncomputable def screen (S : Finset ℕ) (f : ℕ → ℕ) (Z : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (H : ℝ) :=
  S.filter fun i => Dense (ClassAt S f (f i)) (Z (f i)) (D (f i)) H i

theorem screen_loss (S : Finset ℕ) (f : ℕ → ℕ) (Z : ℕ → ℕ → ℝ) (D : ℕ → ℝ) {H : ℝ}
    (dp : ∀ a ∈ S.image f, 0 < D a) (hp : 0 ≤ H)
    (b : ∀ i ∈ S, 0 ≤ Z (f i) i ∧ Z (f i) i ≤ 2*H) :
    (S.card:ℝ) ≤ ((screen S f Z D H).card:ℝ) + 4*H * ∑ a ∈ S.image f, (D a)⁻¹ := by
  let W := screen S f Z D H
  have v : W ⊆ S := filter_subset _ _
  have g : Set.MapsTo f (↑W) (↑(S.image f)) := fun _ h => mem_image_of_mem _ (v h)
  have same (u : ℕ) : ClassAt W f u =
      (ClassAt S f u).filter (Dense (ClassAt S f u) (Z u) (D u) H) := by
    ext i
    constructor
    · intro h
      obtain ⟨k,e⟩ := mem_filter.mp h
      obtain ⟨s,p⟩ := mem_filter.mp k
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨s,e⟩,by simpa only [e] using p⟩
    intro h
    obtain ⟨k,p⟩ := mem_filter.mp h
    obtain ⟨s,e⟩ := mem_filter.mp k
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨s,by simpa only [e] using p⟩,e⟩
  have l (u : ℕ) (hu : u ∈ S.image f) : ((ClassAt S f u).card:ℝ) ≤
      ((ClassAt W f u).card:ℝ) + 4*H * (D u)⁻¹ := by
    rw [same]
    have r : ∀ i ∈ ClassAt S f u, 0 ≤ Z u i ∧ Z u i ≤ 2*H := by
      intro i t
      obtain ⟨a,h⟩ := mem_filter.mp t
      simpa only [h] using b i a
    have j := sparse_count _ (Z u) (dp u hu) hp r
    have p := card_filter_add_card_filter_not (s:=ClassAt S f u) (Dense (ClassAt S f u) (Z u) (D u) H)
    have q := congrArg (Nat.cast : ℕ → ℝ) p
    rw [Nat.cast_add] at q
    rw [←q,←div_eq_mul_inv]
    exact add_le_add (le_refl _) j
  have p : (S.card:ℝ) = ∑ u ∈ S.image f, ((ClassAt S f u).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_image f S
  have q : (W.card:ℝ) = ∑ u ∈ S.image f, ((ClassAt W f u).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise g
  change (S.card:ℝ) ≤ (W.card:ℝ) + _
  rw [p,q,mul_sum,←sum_add_distrib]
  exact sum_le_sum l

lemma total : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1.H1 := by
  intro S F Y k H D h d f r
  dsimp only
  have l := screen_loss S F (fun _ => Y) (fun _ => D) (fun _ _ => d) h r
  apply l.trans
  apply add_le_add
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro i e
    obtain ⟨t,v⟩ := mem_filter.mp e
    refine mem_filter.mpr ⟨t,fun a b u w j g => ?_⟩
    have z := v.1 b g
    have x := v.2 (-a) (neg_nonpos.mpr u)
    simp only [Pi.neg_apply,neg_le_neg_iff,neg_lt_neg_iff] at x
    let A := S.filter fun m => a ≤ Y m ∧ Y m ≤ b ∧ F m = F i
    have low : ((ClassAt S F (F i)).filter fun m => Y m ≤ Y i ∧ a < Y m) ⊆ A := by
      intro m p
      obtain ⟨o,l,q⟩ := mem_filter.mp p
      exact mem_filter.mpr ⟨(mem_filter.mp o).1,q.le,l.trans j,(mem_filter.mp o).2⟩
    have high : ((ClassAt S F (F i)).filter fun m => Y i ≤ Y m ∧ Y m < b) ⊆ A := by
      intro m p
      obtain ⟨o,l,q⟩ := mem_filter.mp p
      exact mem_filter.mpr ⟨(mem_filter.mp o).1,w.trans l,q.le,(mem_filter.mp o).2⟩
    have q := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card low)) d.le
    have p := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card high)) d.le
    change b-a ≤ 2*D*(A.card:ℝ)
    linarith only [q,p,z,x]
  rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr f)
    (show 0≤4*H*D⁻¹ by positivity)
  linarith only [w]

end SigmaSpur

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1.H1 := by
  exact SigmaSpur.total
