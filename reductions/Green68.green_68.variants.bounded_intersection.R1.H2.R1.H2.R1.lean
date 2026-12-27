import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1

-- Reduction Green68.green_68.variants.bounded_intersection.R1.H2.R1.H2.R1 of step Green68.green_68.variants.bounded_intersection.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

/-!
# Detecting many components by a collision on translated rows

Source: Ben Green, 100 open problems, comments on Problem 68, p. 33.
We treat the large k component-count question.

H1 is a finite lemma proved separately. Bezout removes at most N d²
points per row. Choose m points per row with distinct coordinates.
Each point rules out at most 2k others per row. Both projections are
injective, giving one permutation f on all the selected abscissas.

The reduction synchronizes the N domains by averaging over shifts.
The new rows are translates of a single set T of density at least
η^N, for η the density guaranteed on each old row. On the array of
pairs (x,f(x)) each row has a polynomial of degree at most d cutting
out exactly that row. This description uses no factorization conditions.

H2 is the remaining collision problem. With N fixed before the density,
some projection f(x)-ux must repeat a value more than k times.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma card_fiber {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (f : (Fin 2 → ZMod p) → ZMod p) (b : ZMod p)
    (hc : Collinear (ZMod p) {a | f a = b}) :
    (A.filter fun a => f a = b).card ≤ k := by
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  apply ha s (hs.trans (filter_subset _ _)) hcard
  exact hc.subset (fun _ hx => (mem_filter.mp (hs hx)).2)

lemma vertical_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (b : ZMod p) : (A.filter fun a => a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![b,0],![0,1],fun a h => ⟨a 1,?_⟩⟩
  change a 0 = b at h
  change a = a 1 • ![(0:ZMod p),1] + ![b,0]
  ext i
  fin_cases i <;> simp [h]

lemma slope_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (u b : ZMod p) : (A.filter fun a => a 1 - u*a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 1 - u*a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![0,b],![1,u],fun a h => ⟨a 0,?_⟩⟩
  change a 1 - u*a 0 = b at h
  change a = a 0 • ![1,u] + ![0,b]
  ext i
  fin_cases i <;> simp
  linear_combination h

end
end CapSets

namespace SyncCurves
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k d m : ℕ} [hp : Fact p.Prime]

lemma translate (T B : Finset (ZMod p)) :
    ∃ c : ZMod p, T.card * B.card ≤ p * (T.filter fun t => t+c ∈ B).card := by
  let f (c : ZMod p) := (T.filter fun t => t+c ∈ B).card
  have he (t : ZMod p) : (∑ c : ZMod p, if t+c ∈ B then 1 else 0) = B.card := by
    rw [show (∑ c : ZMod p, if t+c ∈ B then 1 else 0) =
        ∑ u : ZMod p, if u ∈ B then 1 else 0 from
      Equiv.sum_comp (Equiv.addLeft t) (fun u => if u ∈ B then 1 else 0)]
    rw [← card_filter]
    simp
  have h : ∑ c : ZMod p, f c = T.card * B.card := by
    unfold f
    simp_rw [card_filter]
    rw [sum_comm]
    simp only [he,sum_const,smul_eq_mul]
  obtain ⟨c,_,hc⟩ := exists_max_image univ f univ_nonempty
  refine ⟨c,?_⟩
  rw [← h]
  exact (sum_le_sum hc).trans_eq (by simp [ZMod.card, f])

lemma align {ι : Type} [DecidableEq ι] (S : Finset ι)
    (B : ι → Finset (ZMod p)) (η : ℝ) (hη : 0 < η)
    (hB : ∀ i ∈ S, η*p ≤ ((B i).card:ℝ)) :
    ∃ (T : Finset (ZMod p)) (c : ι → ZMod p),
      η^S.card*p ≤ (T.card:ℝ) ∧ ∀ i ∈ S, ∀ t ∈ T, t+c i ∈ B i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨univ,fun _ => 0,by simp [ZMod.card],by simp⟩
  | @insert i S hi ih =>
    obtain ⟨T,c,hT,hc⟩ := ih (fun j hj => hB j (mem_insert_of_mem hj))
    obtain ⟨r,hr⟩ := translate T (B i)
    refine ⟨T.filter (fun t => t+r ∈ B i),Function.update c i r,?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ]
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
      apply le_of_mul_le_mul_left _ hp'
      have h := mul_le_mul hT (hB i (mem_insert_self ..)) (by positivity) (by positivity)
      rw [show (p:ℝ)*(η^S.card*η*p) = η^S.card*p*(η*p) by ring]
      exact h.trans (by exact_mod_cast hr)
    intro j hj t ht
    rcases mem_insert.mp hj with rfl|hj'
    · rw [Function.update_self]
      exact (mem_filter.mp ht).2
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj'))]
    exact hc j hj' t (mem_filter.mp ht).1

end
end SyncCurves


open Green68 MvPolynomial Finset SyncCurves
open scoped Classical

/-- Select disjoint rows in one permutation, avoiding all pairwise intersections. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k d m : ℕ),
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A → ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
    ((S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G => ¬ Associated F G)) →
    (∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
      ∃ B ⊆ A, S.card*d^2+S.card*m*(2*k) < B.card ∧ ∀ x ∈ B, eval x F = 0) →
    ∃ (f : Equiv.Perm (ZMod p)) (X : (MvPolynomial (Fin 2) (ZMod p)) → Finset (ZMod p)), ∀ F ∈ S,
      (X F).card = m ∧ ∀ x ∈ X F, ![x,f x] ∈ A ∧ eval ![x,f x] F = 0 ∧
        ∀ G ∈ S, G ≠ F → eval ![x,f x] G ≠ 0

/-- A collision for a permutation on a common translated domain.
Each row has a polynomial that vanishes exactly on that row of the array. -/
def H2 : Prop :=
  ∀ k d : ℕ, 300 < k → ∃ N : ℕ, ∀ η : ℝ, 0 < η →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (S : Finset (MvPolynomial (Fin 2) (ZMod p))) (c : MvPolynomial (Fin 2) (ZMod p) → ZMod p)
      (T : Finset (ZMod p)) (f : Equiv.Perm (ZMod p)),
      S.card = N → η*p ≤ (T.card:ℝ) →
      (∀ F ∈ S, F.totalDegree ≤ d ∧ ∀ G ∈ S, ∀ t ∈ T,
        eval ![t+c G,f (t+c G)] F = 0 ↔ F = G) →
      ∃ u b : ZMod p,
        k < ((S.biUnion fun G => T.image fun t => t+c G).filter fun x => f x-u*x = b).card

lemma scales (δ : ℝ) (hδ : 0 < δ) (N D L : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
      ∃ m : ℕ, η*p ≤ (m:ℝ) ∧ ((↑(N*m*D+L)):ℝ) < δ*p := by
  let η := δ / (2*((N:ℝ)*D+1))
  have he : 0 < η := by unfold η; positivity
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((N:ℝ)*D+L)/δ)
  refine ⟨η,he,P,fun p hp => ⟨⌈η*p⌉₊,Nat.le_ceil _,?_⟩⟩
  have h := (div_lt_iff₀ hδ).mp (hP.trans_le (Nat.cast_le.mpr hp))
  have h' : η * (2*((N:ℝ)*D+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hm := Nat.ceil_lt_add_one (show 0 ≤ η*p by positivity)
  have hn := mul_le_mul_of_nonneg_left hm.le (show (0:ℝ) ≤ N*D by positivity)
  push_cast
  nlinarith only [hn, h, congrArg (fun x : ℝ => x*p) h', show 0 ≤ η*p by positivity]

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1.H2 := by
  intro h₁ h₂ k d hk
  obtain ⟨N,hN⟩ := h₂ k d hk
  refine ⟨N,fun δ hδ => ?_⟩
  obtain ⟨η,hη,P,hP⟩ := scales δ hδ N (2*k) (N*d^2)
  obtain ⟨Q,hQ⟩ := hN (η^N) (pow_pos hη _)
  refine ⟨P+Q,?_⟩
  intro p hp hp' A hA U hU hi
  by_contra! hc
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hc.le
  obtain ⟨m,hm,hl⟩ := hP p (by omega)
  have hr (F) (hF : F ∈ S) : Irreducible F ∧ F.totalDegree ≤ d ∧
      ∃ B ⊆ A, S.card*d^2+S.card*m*(2*k) < B.card ∧ ∀ x ∈ B, eval x F = 0 := by
    obtain ⟨h,g,B,hB,hb,hz⟩ := hi F (hS hF)
    refine ⟨h,g,B,hB,?_,hz⟩
    rw [hs,add_comm]
    exact_mod_cast hl.trans_le hb
  obtain ⟨f,X,hX⟩ := h₁ p k d m A hA S
    (fun _ hx _ hy => hU (hS hx) (hS hy)) hr
  obtain ⟨T,c,hT,hc⟩ := align S X η hη (fun i h => by rw [(hX i h).1];exact hm)
  rw [hs] at hT
  have hz (F) (hF : F ∈ S) : F.totalDegree ≤ d ∧ ∀ G ∈ S, ∀ t ∈ T,
      eval ![t+c G,f (t+c G)] F = 0 ↔ F = G := by
    refine ⟨(hr F hF).2.1,?_⟩
    intro G hG t ht
    have h := ((hX _ hG).2 _ (hc G hG t ht)).2
    exact ⟨fun e => by_contra (fun hn => h.2 F hF hn e),fun e => e.symm ▸ h.1⟩
  obtain ⟨u,b,hb⟩ := hQ p (by omega) S c T f hs hT hz
  apply hb.not_ge
  apply le_trans _ (CapSets.slope_bound hA u b)
  apply card_le_card_of_injOn (fun x => ![x,f x])
  · intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨G,hG,ht⟩ := mem_biUnion.mp hx
    obtain ⟨t,htT,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨((hX G hG).2 _ (hc G hG t htT)).1,h⟩
  exact fun x _ y _ h => congrFun h 0

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1

