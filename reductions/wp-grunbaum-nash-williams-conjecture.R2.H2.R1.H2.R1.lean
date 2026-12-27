import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

-- === MOD 57: GNW.TorusCylArcHole ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
public noncomputable def holeSet : Finset D := Finset.univ.filter fun d => S.cut.face d = S.hIn
open Classical in
public noncomputable def inSec (x : D) : ℤ := if ∃ i, x ∈ S.sector i then 1 else 0
public noncomputable def holeInd (x : D) : ℤ := if S.cut.face (M.α x) = S.hIn then 1 else 0
variable {S}
lemma mem_holeSet {d : D} : d ∈ S.holeSet ↔ S.cut.face d = S.hIn := by
  unfold holeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
lemma ind_holeSet (d : D) :
    (if d ∈ S.holeSet then (1 : ℤ) else 0) = if S.cut.face d = S.hIn then 1 else 0 := by
  by_cases h : S.cut.face d = S.hIn
  · rw [if_pos (mem_holeSet.2 h), if_pos h]
  · rw [if_neg (fun h' => h (mem_holeSet.1 h')), if_neg h]
lemma inSec_eq_one {x : D} (h : ∃ i, x ∈ S.sector i) : S.inSec x = 1 := by
  rw [inSec, if_pos h]
lemma inSec_eq_zero {x : D} (h : ¬ ∃ i, x ∈ S.sector i) : S.inSec x = 0 := by
  rw [inSec, if_neg h]
lemma vert_cut_φ (d : D) : M.vert (S.cut.φ d) = M.head d :=
  vert_eq_of_cut_vert_eq (S.cut.vert_σ (M.α d))
lemma face_α_inC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.α (S.inC i)) = S.hIn :=
  (S.cut.cornerFace_eq (S.inC i)).symm.trans (cut_cornerFace_inC hS i 0)
lemma face_α_outC_ne_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.α (S.outC i)) ≠ S.hIn := fun h =>
  cut_cornerFace_inC_ne_outC hS 0 i (h.symm.trans (S.cut.cornerFace_eq (S.outC i)).symm)
lemma face_σ_outC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.σ (S.outC i)) = S.hIn :=
  (cut_cornerFace_inC_eq_face hS i).symm.trans (cut_cornerFace_inC hS i 0)
lemma face_σ_inC_ne_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.σ (S.inC i)) ≠ S.hIn := fun h =>
  cut_cornerFace_inC_ne_outC hS 0 i ((cut_cornerFace_outC_eq_face hS i).trans h).symm
lemma inC_not_mem_sector' (hS : S.IsSimple) (i j : Fin (n + 1)) : S.inC i ∉ S.sector j := by
  intro h
  have hv : S.vertex i = S.vertex j := mem_sector_vert h
  have hij : i = j := hS.1 hv
  subst hij
  exact inC_not_mem_sector i h
lemma σ_inC_mem_sector (i : Fin (n + 1)) : M.σ (S.inC i) ∈ S.sector i := by
  simpa using pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
lemma σ_outC_not_mem_sector (hS : S.IsSimple) (i j : Fin (n + 1)) :
    M.σ (S.outC i) ∉ S.sector j := by
  intro h
  have hv := mem_sector_vert h
  rw [M.vert_σ, vert_outC] at hv
  have hij : i = j := hS.1 hv
  subst hij
  unfold VFCurve.sector at h
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at ht
  have h2 : (M.σ ^ (S.sectorLen i - t)) (S.inC i) = S.inC i := by
    apply (M.σ ^ (t + 1)).injective
    rw [hteq, ← Perm.mul_apply, ← pow_add,
      show t + 1 + (S.sectorLen i - t) = S.sectorLen i + 1 by omega,
      pow_succ' M.σ (S.sectorLen i), Perm.mul_apply, S.pow_sectorLen i]
  exact pow_inC_ne_inC (S := S) (by omega) (by omega) h2
lemma mem_sector_of_σ_mem {i : Fin (n + 1)} {x : D} (h : M.σ x ∈ S.sector i)
    (hx : x ≠ S.inC i) : x ∈ S.sector i := by
  unfold VFCurve.sector at h
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at ht
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · have h1 : S.inC i = x := by simpa using hteq
    exact absurd h1.symm hx
  · have h1 : (M.σ ^ t) (S.inC i) = x := by
      apply M.σ.injective
      rw [← hteq, pow_succ', Perm.mul_apply]
    rw [← h1]
    exact pow_mem_sector htpos (by omega)
lemma inSec_σ_of_ne (hS : S.IsSimple) {x : D} (hx : ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i) :
    S.inSec (M.σ x) = S.inSec x := by
  have key : (∃ i, M.σ x ∈ S.sector i) ↔ ∃ i, x ∈ S.sector i := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, mem_sector_of_σ_mem hi (hx i).1⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 := cut_σ_mem_sector hS hi
      rwa [cut_σ_of_ne hx] at h1
  by_cases h : ∃ i, x ∈ S.sector i
  · rw [inSec_eq_one h, inSec_eq_one (key.2 h)]
  · rw [inSec_eq_zero h, inSec_eq_zero (fun h' => h (key.1 h'))]
theorem holeSet_balanced (hS : S.IsSimple) : M.Balanced S.holeSet := by
  intro v
  symm
  apply Finset.card_nbij' S.cut.φ S.cut.φ.symm
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_holeSet] at hd ⊢
    exact ⟨by rw [S.cut.face_φ]; exact hd.1, by rw [vert_cut_φ]; exact hd.2⟩
  · intro e he
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_holeSet] at he ⊢
    have h1 : S.cut.φ (S.cut.φ.symm e) = e := S.cut.φ.apply_symm_apply e
    refine ⟨?_, ?_⟩
    · rw [← S.cut.face_φ (S.cut.φ.symm e), h1]; exact he.1
    · rw [← vert_cut_φ (S := S), h1]; exact he.2
  · intro d _
    exact S.cut.φ.symm_apply_apply d
  · intro e _
    exact S.cut.φ.apply_symm_apply e
theorem cls_holeSet (hS : S.IsSimple) (τ : M.TorusCoords) : τ.cls S.holeSet = τ.curveCls S := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  rw [τ.curveCls_eq_radSum S hG]
  have hperm : ∑ d ∈ S.holeSet, G (S.cut.φ d) = ∑ d ∈ S.holeSet, G d :=
    Finset.sum_equiv S.cut.φ (fun d => by simp only [mem_holeSet, S.cut.face_φ])
      (fun d _ => rfl)
  have hω : τ.cls S.holeSet = ∑ d ∈ S.holeSet, (G (M.φ d) - G (S.cut.φ d)) := by
    unfold TorusCoords.cls
    rw [Finset.sum_sub_distrib, hperm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hG]
    abel
  rw [hω]
  have hsub : (Finset.univ.image fun i => M.α (S.inC i)) ⊆ S.holeSet := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    exact mem_holeSet.2 (face_α_inC_eq_hIn hS i)
  have hzero : ∀ d ∈ S.holeSet, d ∉ (Finset.univ.image fun i => M.α (S.inC i)) →
      G (M.φ d) - G (S.cut.φ d) = 0 := by
    intro d hd hnot
    have hne : ∀ i, M.α d ≠ S.inC i ∧ M.α d ≠ S.outC i := by
      intro i
      refine ⟨fun h => hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩), fun h => ?_⟩
      · show M.α (S.inC i) = d
        rw [← h, α_α']
      · apply face_α_outC_ne_hIn hS i
        rw [← h, α_α']
        exact mem_holeSet.1 hd
    rw [cut_φ_of_ne hne, sub_self]
  have hinj : Set.InjOn (fun i => M.α (S.inC i)) (Finset.univ : Finset (Fin (n + 1))) :=
    fun i _ j _ h => inC_injective hS (M.α.injective h)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj]
  unfold VFCurve.radSum
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [cut_φ_α_inC hS i]
  simp only [φ_apply, α_α']
  abel
theorem flow_holeSet_σ (hS : S.IsSimple) (x : D) :
    M.flow S.holeSet (M.σ x) = (S.holeInd x + S.inSec x) - (S.holeInd (M.σ x) + S.inSec (M.σ x)) := by
  have hflow : M.flow S.holeSet (M.σ x) =
      (if S.cut.face (M.σ x) = S.hIn then 1 else 0) - S.holeInd (M.σ x) := by
    show (if M.σ x ∈ S.holeSet then (1 : ℤ) else 0) - (if M.α (M.σ x) ∈ S.holeSet then 1 else 0) =
      (if S.cut.face (M.σ x) = S.hIn then 1 else 0) -
        (if S.cut.face (M.α (M.σ x)) = S.hIn then 1 else 0)
    rw [ind_holeSet, ind_holeSet]
  have hI : ∀ y, S.holeInd y = if S.cut.face (M.α y) = S.hIn then 1 else 0 := fun y => rfl
  have key : (if S.cut.face (M.σ x) = S.hIn then (1 : ℤ) else 0) =
      S.holeInd x + S.inSec x - S.inSec (M.σ x) := by
    by_cases hin : ∃ i, x = S.inC i
    · obtain ⟨i, rfl⟩ := hin
      rw [if_neg (face_σ_inC_ne_hIn hS i), hI, if_pos (face_α_inC_eq_hIn hS i),
        inSec_eq_zero (fun ⟨j, hj⟩ => inC_not_mem_sector' hS i j hj),
        inSec_eq_one ⟨i, σ_inC_mem_sector i⟩] <;> norm_num
    by_cases hout : ∃ i, x = S.outC i
    · obtain ⟨i, rfl⟩ := hout
      rw [if_pos (face_σ_outC_eq_hIn hS i), hI, if_neg (face_α_outC_ne_hIn hS i),
        inSec_eq_one ⟨i, outC_mem_sector (S := S) i⟩,
        inSec_eq_zero (fun ⟨j, hj⟩ => σ_outC_not_mem_sector hS i j hj)] <;> norm_num
    push_neg at hin hout
    have hx : ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i := fun i => ⟨hin i, hout i⟩
    have hf : S.cut.face (M.σ x) = S.cut.face (M.α x) := by
      rw [← cut_σ_of_ne hx]
      exact S.cut.cornerFace_eq x
    rw [inSec_σ_of_ne hS hx, hf, hI]
    ring
  rw [hflow, key]
  ring
theorem crossing_holeSet (hS : S.IsSimple) {n' : ℕ} (S' : M.VFCurve n') :
    S'.crossing S.holeSet = ∑ j, ((S.holeInd (S'.inC j) + S.inSec (S'.inC j)) -
      (S.holeInd (S'.outC j) + S.inSec (S'.outC j))) := by
  have hQ : ∀ c, (-(S.holeInd (M.σ c) + S.inSec (M.σ c))) =
      (-(S.holeInd c + S.inSec c)) + M.flow S.holeSet (M.σ c) := by
    intro c
    rw [flow_holeSet_σ hS c]
    ring
  rw [S'.crossing_eq_crossingN, S'.crossingN_eq_radSum (f := M.flow S.holeSet)
    (Q := fun y => -(S.holeInd y + S.inSec y)) hQ]
  unfold VFCurve.radSum
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  ring
end VFCurve
end GNW.CMap
end

-- === MOD 58: GNW.TorusCylArcGap ===
section
namespace GNW
private lemma periodic_iter_gap {P : ℕ} (E : ℕ → Prop) (hE : ∀ t, E (t + P) ↔ E t) :
    ∀ q x, E (x + P * q) ↔ E x := by
  intro q
  induction q with
  | zero => intro x; simp
  | succ q ih => intro x; rw [Nat.mul_succ, ← add_assoc, hE, ih]
theorem exists_gap {P : ℕ} (hP : 0 < P) (E : ℕ → Prop) [DecidablePred E] (fin fout : ℕ → ℤ)
    (hE : ∀ t, E (t + P) ↔ E t) (hfin : ∀ t, fin (t + P) = fin t)
    (hfout : ∀ t, fout (t + P) = fout t)
    (hsum : ∑ t ∈ (Finset.range P).filter E, (fout t - fin t) ≠ 0) :
    ∃ p e, E p ∧ E e ∧ p < e ∧ e ≤ p + P ∧ (∀ s, p < s → s < e → ¬ E s) ∧ fout p ≠ fin e := by
  classical
  obtain ⟨s, hsP, hEs⟩ : ∃ s, s < P ∧ E s := by
    by_contra hne
    push_neg at hne
    apply hsum
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    exact (hne t ht.1 ht.2).elim
  have hwin : ∀ t, ∃ x, t < x ∧ x ≤ P + t ∧ E x := by
    intro t
    have h1 := Nat.div_add_mod (P + t - s) P
    have h2 := Nat.mod_lt (P + t - s) hP
    refine ⟨s + P * ((P + t - s) / P), ?_, ?_, (periodic_iter_gap E hE _ s).2 hEs⟩
    · generalize P * ((P + t - s) / P) = m at h1 ⊢
      generalize (P + t - s) % P = r at h1 h2
      omega
    · generalize P * ((P + t - s) / P) = m at h1 ⊢
      generalize (P + t - s) % P = r at h1 h2
      omega
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℕ, ∀ t, L t = Nat.findGreatest E (P + t) := ⟨_, fun _ => rfl⟩
  have hLspec : ∀ t, E (L t) ∧ t < L t ∧ L t ≤ P + t ∧ ∀ k, L t < k → k ≤ P + t → ¬ E k := by
    intro t
    obtain ⟨x, hx1, hx2, hx3⟩ := hwin t
    rw [hL]
    exact ⟨Nat.findGreatest_spec hx2 hx3, lt_of_lt_of_le hx1 (Nat.le_findGreatest hx2 hx3),
      Nat.findGreatest_le _, fun k hk1 hk2 => Nat.findGreatest_is_greatest hk1 hk2⟩
  have hstep : ∀ t, L (t + 1) = if E (t + 1) then t + 1 + P else L t := by
    intro t
    rw [hL, hL]
    show Nat.findGreatest E (P + t + 1) = _
    rw [Nat.findGreatest_succ]
    have h2 : E (P + t + 1) ↔ E (t + 1) := by
      rw [show P + t + 1 = t + 1 + P by omega]; exact hE (t + 1)
    by_cases h : E (t + 1)
    · rw [if_pos (h2.2 h), if_pos h]; omega
    · rw [if_neg (mt h2.1 h), if_neg h]
  have hper : L P = L 0 + P := by
    obtain ⟨hE0, -, hle0, hmax0⟩ := hLspec 0
    rw [hL P, Nat.findGreatest_eq_iff]
    refine ⟨by omega, fun _ => (hE _).2 hE0, ?_⟩
    intro k hk1 hk2 hk
    have hk' : E (k - P) := (hE (k - P)).1 (by rwa [Nat.sub_add_cancel (by omega : P ≤ k)])
    exact hmax0 (k - P) (by omega) (by omega) hk'
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ t, g t = fout (L t) := ⟨_, fun _ => rfl⟩
  have hgP : g P = g 0 := by
    rw [hg, hg, hper, hfout]
  have htel : ∑ t ∈ Finset.range P, (g (t + 1) - g t) = 0 := by
    rw [Finset.sum_range_sub g P, hgP, sub_self]
  have hdiff : ∀ t, g (t + 1) - g t = if E (t + 1) then fout (t + 1) - g t else 0 := by
    intro t
    by_cases h : E (t + 1)
    · rw [if_pos h, hg (t + 1), hstep, if_pos h, hfout]
    · rw [if_neg h, hg (t + 1), hstep, if_neg h, ← hg, sub_self]
  have hA : ∑ t ∈ Finset.range P, (if E (t + 1) then fout (t + 1) - g t else 0) = 0 := by
    exact Eq.trans (Finset.sum_congr rfl fun t _ => (hdiff t).symm) htel
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℤ, ∀ t, φ t = if E t then fout t - fin t else 0 :=
    ⟨_, fun _ => rfl⟩
  have hφP : φ P = φ 0 := by
    rw [hφ, hφ]
    have e0 := hE 0
    have f0 := hfout 0
    have i0 := hfin 0
    rw [zero_add] at e0 f0 i0
    rw [f0, i0]
    by_cases h : E 0
    · rw [if_pos (e0.2 h), if_pos h]
    · rw [if_neg (mt e0.1 h), if_neg h]
  have hshift : ∑ t ∈ Finset.range P, φ (t + 1) = ∑ t ∈ Finset.range P, φ t := by
    have h1 := Finset.sum_range_succ φ P
    have h2 := Finset.sum_range_succ' φ P
    rw [hφP] at h1
    linarith
  have hB : ∑ t ∈ Finset.range P, φ (t + 1) ≠ 0 := by
    rw [hshift]
    rw [Finset.sum_filter] at hsum
    intro h0
    apply hsum
    exact Eq.trans (Finset.sum_congr rfl fun t _ => (hφ t).symm) h0
  have hC : ∑ t ∈ Finset.range P, (if E (t + 1) then g t - fin (t + 1) else 0) ≠ 0 := by
    intro h0
    apply hB
    have hsplit : ∀ t, φ (t + 1) = (if E (t + 1) then fout (t + 1) - g t else 0) +
        (if E (t + 1) then g t - fin (t + 1) else 0) := by
      intro t
      rw [hφ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun t _ => hsplit t), Finset.sum_add_distrib, hA, h0, add_zero]
  obtain ⟨t, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  have hEt : E (t + 1) := by
    by_contra h
    rw [if_neg h] at hne
    exact hne rfl
  rw [if_pos hEt] at hne
  obtain ⟨hEL, hltL, hleL, hmaxL⟩ := hLspec t
  refine ⟨L t, t + 1 + P, hEL, (hE (t + 1)).2 hEt, by omega, by omega, ?_, ?_⟩
  · intro k hk1 hk2
    exact hmaxL k hk1 (by omega)
  · rw [hfin, ← hg]
    exact sub_ne_zero.mp hne
end GNW
end

-- === MOD 59: GNW.TorusCylArcSector ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
lemma vert_of_mem_sectorOf (N : CMap D) {c e d : D} (hd : d ∈ N.sectorOf c e) :
    N.vert d = N.vert c := by
  classical
  unfold sectorOf at hd
  rw [Finset.mem_filter] at hd
  obtain ⟨j, -, rfl, -⟩ := hd.2
  exact (N.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma exists_first_pos_arrival (N : CMap D) {x y : D} (hxy : N.σ.SameCycle x y) :
    ∃ T, 0 < T ∧ (N.σ ^ T) x = y ∧ ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y := by
  classical
  obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
  have hex : ∃ t, 0 < t ∧ (N.σ ^ t) x = y := by
    refine ⟨k + orderOf N.σ, by have := orderOf_pos N.σ; omega, ?_⟩
    rw [pow_add, pow_orderOf_eq_one, mul_one, hk]
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun t ht0 htT h => Nat.find_min hex htT ⟨ht0, h⟩⟩
lemma pow_succ_injOn_of_first (N : CMap D) {x y : D} {T : ℕ} (hTy : (N.σ ^ T) x = y)
    (hmin : ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y) :
    Set.InjOn (fun j => (N.σ ^ (j + 1)) x) (Finset.range T : Set ℕ) := by
  have key : ∀ a b, a < b → b < T → (N.σ ^ (a + 1)) x = (N.σ ^ (b + 1)) x → False := by
    intro a b hab hb heq
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : (N.σ ^ (p + 1)) x = x := by
      have : (N.σ ^ (a + 1)) ((N.σ ^ (p + 1)) x) = (N.σ ^ (a + 1)) x := by
        rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
      exact (N.σ ^ (a + 1)).injective this
    have h2 : (N.σ ^ (T - (p + 1))) x = y := by
      have : (N.σ ^ T) x = (N.σ ^ (T - (p + 1))) ((N.σ ^ (p + 1)) x) := by
        rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [h1] at this; rw [← this]; exact hTy
    exact hmin (T - (p + 1)) (by omega) (by omega) h2
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hb hab
  · exact key b a hlt ha hab.symm
lemma sectorOf_eq_image (N : CMap D) {x y : D} {T : ℕ} (hT : 0 < T) (hTy : (N.σ ^ T) x = y)
    (hmin : ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y) :
    N.sectorOf x y = (Finset.range T).image fun j => (N.σ ^ (j + 1)) x := by
  classical
  ext d
  simp only [sectorOf, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJ0, rfl, hJ⟩
    by_cases hJL : J ≤ T
    · exact ⟨J - 1, by omega, by rw [Nat.sub_add_cancel hJ0]⟩
    · exact absurd hTy (hJ _ hT (by omega))
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, Nat.succ_pos _, rfl, fun j' hj'0 hj'j => hmin j' hj'0 (by omega)⟩
lemma sectorOf_congr (N N' : CMap D) {c c' e z : D} (hc : N.σ c = N'.σ c')
    (hreach : N.σ.SameCycle c e) (hz : c = z ∨ e = z)
    (hagree : ∀ x, N.σ.SameCycle c x → x ≠ z → N.σ x = N'.σ x) :
    N.sectorOf c e = N'.sectorOf c' e := by
  obtain ⟨T, hT, hTy, hmin⟩ := N.exists_first_pos_arrival hreach
  have hne : ∀ t, 0 < t → t < T → (N.σ ^ t) c ≠ z := by
    intro t ht0 htT h
    rcases hz with hcz | hez
    · subst hcz
      apply hmin (T - t) (by omega) (by omega)
      rw [← hTy]
      conv_rhs => rw [show T = (T - t) + t by omega, pow_add, Perm.mul_apply, h]
    · exact hmin t ht0 htT (h.trans hez.symm)
  have heq : ∀ t, 0 < t → t ≤ T → (N.σ ^ t) c = (N'.σ ^ t) c' := by
    intro t ht0 htT
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simpa using hc
      · rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih ht (by omega)]
        exact hagree _ (sameCycle_pow_apply _ _ _) (hne t ht (by omega))
  have hTy' : (N'.σ ^ T) c' = e := by rw [← heq T hT le_rfl]; exact hTy
  have hmin' : ∀ t, 0 < t → t < T → (N'.σ ^ t) c' ≠ e := fun t ht0 htT => by
    rw [← heq t ht0 htT.le]; exact hmin t ht0 htT
  rw [N.sectorOf_eq_image hT hTy hmin, N'.sectorOf_eq_image hT hTy' hmin']
  refine Finset.image_congr fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hj
  exact heq (j + 1) (Nat.succ_pos _) (by omega)
lemma sum_sectorOf_eq (N : CMap D) {f Q : D → ℤ} (hQ : ∀ c, Q (N.σ c) = Q c + f (N.σ c))
    {x y : D} (hxy : N.σ.SameCycle x y) : ∑ d ∈ N.sectorOf x y, f d = Q y - Q x := by
  obtain ⟨T, hT, hTy, hmin⟩ := N.exists_first_pos_arrival hxy
  rw [N.sectorOf_eq_image hT hTy hmin, Finset.sum_image (N.pow_succ_injOn_of_first hTy hmin)]
  have := potential_pow' (π := N.σ) (h := f) (G := Q) hQ T x
  rw [hTy] at this
  linarith
variable {M : CMap D}
lemma flow_sum_eq_card_sub (A K : Finset D) :
    ∑ d ∈ K, M.flow A d = ((K.filter (· ∈ A)).card : ℤ) - (K.filter fun d => M.α d ∈ A).card := by
  simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
lemma IsFamily.card_filter_out_le {A : Finset D} (hA : M.IsFamily A) {K : Finset D}
    {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v) : (K.filter (· ∈ A)).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (hA.out_le v)
  intro d hd
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨hd.2, hK d hd.1⟩
lemma IsFamily.card_filter_in_le {A : Finset D} (hA : M.IsFamily A) {K : Finset D}
    {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v) : (K.filter fun d => M.α d ∈ A).card ≤ 1 := by
  refine Finset.card_le_one.2 fun d1 h1 d2 h2 => ?_
  rw [Finset.mem_filter] at h1 h2
  have : M.α d1 = M.α d2 := hA.in_unique h1.2 h2.2 (by
    show M.vert (M.α (M.α d1)) = M.vert (M.α (M.α d2))
    rw [M.α_α', M.α_α', hK d1 h1.1, hK d2 h2.1])
  exact M.α.injective this
lemma IsFamily.flow_sum_bounds {A : Finset D} (hA : M.IsFamily A) {K : Finset D} {v : M.Vertex}
    (hK : ∀ d ∈ K, M.vert d = v) :
    -1 ≤ ∑ d ∈ K, M.flow A d ∧ ∑ d ∈ K, M.flow A d ≤ 1 := by
  rw [flow_sum_eq_card_sub]
  have h1 := hA.card_filter_out_le hK
  have h2 := hA.card_filter_in_le hK
  constructor <;> omega
lemma IsFamily.of_flow_sum_one {A : Finset D} (hA : M.IsFamily A) {K : Finset D} {v : M.Vertex}
    (hK : ∀ d ∈ K, M.vert d = v) (h1 : ∑ d ∈ K, M.flow A d = 1) :
    (∀ d ∈ A, M.vert d = v → d ∈ K) ∧ (∀ e ∈ A, M.head e = v → M.α e ∉ K) := by
  rw [flow_sum_eq_card_sub] at h1
  have ha := hA.card_filter_out_le hK
  have hb0 : (K.filter fun d => M.α d ∈ A).card = 0 := by omega
  obtain ⟨d0, hd0⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter (· ∈ A)).card)
  rw [Finset.mem_filter] at hd0
  refine ⟨fun d hd hdv => ?_, fun e he _ hαe => ?_⟩
  · have : d = d0 := hA.out_unique hd hd0.2 (hdv.trans (hK d0 hd0.1).symm)
    rw [this]; exact hd0.1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
    exact hb0 hαe (by rw [M.α_α']; exact he)
lemma of_flow_sum_zero {A K : Finset D} (hKA : ∀ d ∈ K, d ∉ A)
    (h0 : ∑ d ∈ K, M.flow A d = 0) : ∀ e ∈ A, M.α e ∉ K := by
  rw [flow_sum_eq_card_sub] at h0
  have ha : (K.filter (· ∈ A)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hKA
  rw [ha] at h0
  have hb0 : (K.filter fun d => M.α d ∈ A).card = 0 := by omega
  intro e he hαe
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
  exact hb0 hαe (by rw [M.α_α']; exact he)
lemma IsFamily.potential_diff_bounds {A : Finset D} (hA : M.IsFamily A) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) {x y : D} (hxy : M.vert x = M.vert y) :
    -1 ≤ Q y - Q x ∧ Q y - Q x ≤ 1 := by
  have hs := M.sum_sectorOf_eq (f := M.flow A) hQ ((M.vert_eq_iff _ _).1 hxy)
  have hb := hA.flow_sum_bounds (K := M.sectorOf x y) (v := M.vert x)
    (fun d hd => M.vert_of_mem_sectorOf hd)
  rw [hs] at hb
  exact hb
lemma IsFamily.potential_top_bot {A : Finset D} (hA : M.IsFamily A) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) {x1 y1 x2 y2 : D}
    (h12 : M.vert x1 = M.vert x2) (hy1 : M.vert x1 = M.vert y1) (hy2 : M.vert x1 = M.vert y2)
    (h1 : Q y1 - Q x1 = 1) (h2 : Q y2 - Q x2 = 1) : Q x1 = Q x2 ∧ Q y1 = Q y2 := by
  have b1 := hA.potential_diff_bounds hQ (h12.symm.trans hy1)
  have b2 := hA.potential_diff_bounds hQ hy2
  constructor <;> omega
lemma TorusCoords.potential_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c))
    {n : ℕ} (S : M.VFCurve n) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (i : Fin (n + 1)) : Q (S.outC i) - Q (S.inC i) = 1 := by
  obtain ⟨⟨d0, hd0A, hd0s⟩, -, hin⟩ := TorusCoords.tight_local hτ hA S hSN i
  have hK : ∀ d ∈ S.sector i, M.vert d = S.vertex i := fun d hd => VFCurve.mem_sector_vert hd
  have ha1 := hA.card_filter_out_le hK
  have ha0 : 0 < ((S.sector i).filter (· ∈ A)).card :=
    Finset.card_pos.2 ⟨d0, Finset.mem_filter.2 ⟨hd0s, hd0A⟩⟩
  have hb0 : ((S.sector i).filter fun d => M.α d ∈ A).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hαd
    have hhead : M.head (M.α d) = S.vertex i := by
      show M.vert (M.α (M.α d)) = S.vertex i
      rw [M.α_α']; exact hK d hd
    exact hin (M.α d) hαd hhead (by rw [M.α_α']; exact hd)
  have hsum : ∑ d ∈ S.sector i, M.flow A d = 1 := by
    rw [flow_sum_eq_card_sub, hb0]; omega
  rw [VFCurve.sector_eq_sectorOf, M.sum_sectorOf_eq (f := M.flow A) hQ (S.same_vertex i)] at hsum
  exact hsum
namespace VFCurve
variable {n : ℕ} {S : M.VFCurve n}
lemma not_corner_of_vert_ne_all {x : D} (hx : ∀ i, M.vert x ≠ S.vertex i) :
    ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i :=
  fun i => ⟨fun h => hx i (by rw [h]; rfl), fun h => hx i (by rw [h]; exact VFCurve.vert_outC S i)⟩
lemma not_corner_of_inC_part (hS : S.IsSimple) {i : Fin (n + 1)} {w : D}
    (hwv : M.vert w = S.vertex i) (hws : w ∉ S.sector i) (hwi : w ≠ S.inC i) :
    ∀ j, w ≠ S.inC j ∧ w ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij
    exact ⟨hwi, fun h => hws (by rw [h]; exact outC_mem_sector (S := S) j)⟩
  · have hv : M.vert w ≠ S.vertex j := by
      rw [hwv]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩
lemma cut_sectorOf_of_not {x y : D} (hx : ∀ i, M.vert x ≠ S.vertex i) (hxy : M.vert x = M.vert y) :
    S.cut.sectorOf x y = M.sectorOf x y := by
  have hnc : ∀ w, M.vert w = M.vert x → S.cut.σ w = M.σ w := fun w hw =>
    cut_σ_of_ne (S := S) (not_corner_of_vert_ne_all (fun i => by rw [hw]; exact hx i))
  refine sectorOf_congr S.cut M (hnc x rfl) ?_ (Or.inl rfl) (fun w hw _ => hnc w ?_)
  · exact (S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_iff_of_not hx y).2 hxy)
  · exact (vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 hw)).symm
lemma cut_sectorOf_outC_left (hS : S.IsSimple) (i : Fin (n + 1)) {x : D} (hx : x ∈ S.sector i) :
    S.cut.sectorOf (S.outC i) x = M.sectorOf (S.inC i) x := by
  refine sectorOf_congr S.cut M (cut_σ_outC hS i) ?_ (Or.inl rfl) (fun w hw hwo => ?_)
  · exact ((S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_outC_iff hS i x).2 hx)).symm
  · have hws : w ∈ S.sector i :=
      (cut_vert_eq_outC_iff hS i w).1 ((S.cut.vert_eq_iff _ _).2 hw).symm
    exact cut_σ_of_ne (not_corner_of_mem_sector hS hws hwo)
lemma cut_sectorOf_inC_left (hS : S.IsSimple) (i : Fin (n + 1)) {x : D}
    (hxv : M.vert x = S.vertex i) (hx : x ∉ S.sector i) :
    S.cut.sectorOf (S.inC i) x = M.sectorOf (S.outC i) x := by
  refine sectorOf_congr S.cut M (cut_σ_inC hS i) ?_ (Or.inl rfl) (fun w hw hwi => ?_)
  · exact ((S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_inC_iff hS i x).2 ⟨hxv, hx⟩)).symm
  · obtain ⟨hwv, hws⟩ := (cut_vert_eq_inC_iff hS i w).1 ((S.cut.vert_eq_iff _ _).2 hw).symm
    exact cut_σ_of_ne (not_corner_of_inC_part hS hwv hws hwi)
lemma cut_sectorOf_outC_right (hS : S.IsSimple) (i : Fin (n + 1)) {x : D} (hx : x ∈ S.sector i)
    (hxo : x ≠ S.outC i) : S.cut.sectorOf x (S.outC i) = M.sectorOf x (S.outC i) := by
  have hxo' : S.cut.vert x = S.cut.vert (S.outC i) := (cut_vert_eq_outC_iff hS i x).2 hx
  refine sectorOf_congr S.cut M (cut_σ_of_ne (not_corner_of_mem_sector hS hx hxo))
    ((S.cut.vert_eq_iff _ _).1 hxo') (Or.inr rfl) (fun w hw hwo => ?_)
  have hws : w ∈ S.sector i :=
    (cut_vert_eq_outC_iff hS i w).1 (((S.cut.vert_eq_iff _ _).2 hw).symm.trans hxo')
  exact cut_σ_of_ne (not_corner_of_mem_sector hS hws hwo)
lemma cut_sectorOf_inC_right (hS : S.IsSimple) (i : Fin (n + 1)) {x : D}
    (hxv : M.vert x = S.vertex i) (hx : x ∉ S.sector i) (hxi : x ≠ S.inC i) :
    S.cut.sectorOf x (S.inC i) = M.sectorOf x (S.inC i) := by
  have hxi' : S.cut.vert x = S.cut.vert (S.inC i) := (cut_vert_eq_inC_iff hS i x).2 ⟨hxv, hx⟩
  refine sectorOf_congr S.cut M (cut_σ_of_ne (not_corner_of_inC_part hS hxv hx hxi))
    ((S.cut.vert_eq_iff _ _).1 hxi') (Or.inr rfl) (fun w hw hwi => ?_)
  obtain ⟨hwv, hws⟩ :=
    (cut_vert_eq_inC_iff hS i w).1 (((S.cut.vert_eq_iff _ _).2 hw).symm.trans hxi')
  exact cut_σ_of_ne (not_corner_of_inC_part hS hwv hws hwi)
end VFCurve
end GNW.CMap
end

-- === MOD 60: GNW.TorusCylArc ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
namespace CylArcAux
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
section Index
variable {n' : ℕ} (S' : M.VFCurve n')
public def sIn (j : ℕ) : D := S'.inC (j : Fin (n' + 1))
public def sOut (j : ℕ) : D := S'.outC (j : Fin (n' + 1))
lemma natCast_add_period (j : ℕ) : ((j + (n' + 1) : ℕ) : Fin (n' + 1)) = (j : Fin (n' + 1)) := by
  apply Fin.ext
  simp [Fin.val_natCast]
lemma sIn_add (j : ℕ) : sIn S' (j + (n' + 1)) = sIn S' j := by
  unfold sIn; rw [natCast_add_period]
lemma sOut_add (j : ℕ) : sOut S' (j + (n' + 1)) = sOut S' j := by
  unfold sOut; rw [natCast_add_period]
lemma vert_sOut (j : ℕ) : M.vert (sOut S' j) = M.vert (sIn S' j) := VFCurve.vert_outC S' _
lemma sameCycle_sIn_sOut (j : ℕ) : M.σ.SameCycle (sIn S' j) (sOut S' j) := S'.same_vertex _
lemma cornerFace_sOut (j : ℕ) : M.cornerFace (sOut S' j) = M.cornerFace (sIn S' (j + 1)) := by
  unfold sOut sIn
  rw [S'.same_face, Nat.cast_succ]
variable {S'}
lemma mod_eq_of_vert (hS' : S'.IsSimple) {j k : ℕ} (h : M.vert (sIn S' j) = M.vert (sIn S' k)) :
    j % (n' + 1) = k % (n' + 1) := by
  have h1 : (j : Fin (n' + 1)) = (k : Fin (n' + 1)) := hS'.1 h
  have := congrArg Fin.val h1
  simpa [Fin.val_natCast] using this
lemma mod_eq_of_face (hS' : S'.IsSimple) {j k : ℕ}
    (h : M.cornerFace (sOut S' j) = M.cornerFace (sOut S' k)) :
    j % (n' + 1) = k % (n' + 1) := by
  have h1 : (j : Fin (n' + 1)) = (k : Fin (n' + 1)) := hS'.2 h
  have := congrArg Fin.val h1
  simpa [Fin.val_natCast] using this
end Index
lemma eq_of_mod_eq {N j k : ℕ} (h : j % N = k % N) (hjk : j ≤ k) (hk : k < j + N) : j = k := by
  rcases Nat.eq_zero_or_pos (k - j) with h0 | hpos
  · omega
  · have h1 : (k - j) % N = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have hd := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
    omega
lemma eq_add_of_mod_eq {N j k : ℕ} (h : j % N = k % N) (hjk : j < k) (hk : k ≤ j + N) :
    k = j + N := by
  have hpos : 0 < k - j := by omega
  have h1 : (k - j) % N = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have hd := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero h1)
  omega
lemma sum_range_two_mul (f : ℕ → ℤ) (N : ℕ) :
    ∑ t ∈ Finset.range (2 * N), f t = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring
section Hole
variable {n : ℕ} {S : M.VFCurve n}
lemma inSec_of_vert (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.inSec x = if x ∈ S.sector i then 1 else 0 := by
  unfold VFCurve.inSec
  by_cases h : x ∈ S.sector i
  · rw [if_pos ⟨i, h⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨i', hi'⟩
    have hv := VFCurve.mem_sector_vert hi'
    have hii : i' = i := hS.1 (hv.symm.trans hx)
    exact h (hii ▸ hi')
lemma inSec_of_not {x : D} (hx : ∀ i, M.vert x ≠ S.vertex i) : S.inSec x = 0 := by
  unfold VFCurve.inSec
  rw [if_neg]
  rintro ⟨i, hi⟩
  exact hx i (VFCurve.mem_sector_vert hi)
lemma holeInd_eq (x : D) : S.holeInd x = if S.cut.cornerFace x = S.hIn then 1 else 0 := by
  unfold VFCurve.holeInd
  rw [S.cut.cornerFace_eq]
  rfl
lemma holeInd_of_not {x : D} (hx : ∀ i, M.cornerFace x ≠ S.face i) : S.holeInd x = 0 := by
  unfold VFCurve.holeInd
  rw [if_neg]
  have hz : ∀ i, M.face (M.α x) ≠ S.face i := fun i h => hx i (by rw [M.cornerFace_eq]; exact h)
  exact (VFCurve.cut_face_ne_new_of_not_mem hz).1
lemma cut_cornerFace_inC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.hIn :=
  VFCurve.cut_cornerFace_inC hS i 0
lemma cut_cornerFace_outC_eq_hOut (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.hOut :=
  VFCurve.cut_cornerFace_outC hS i 0
lemma hIn_ne_hOut (hS : S.IsSimple) : S.hIn ≠ S.hOut :=
  VFCurve.cut_cornerFace_inC_ne_outC hS 0 0
lemma cut_cornerFace_hole (hS : S.IsSimple) {x : D} {i : Fin (n + 1)}
    (hx : M.cornerFace x = S.face i) :
    S.cut.cornerFace x = S.hIn ∨ S.cut.cornerFace x = S.hOut := by
  rw [S.cut.cornerFace_eq]
  exact VFCurve.cut_face_of_mem hS (z := M.α x) (by rw [← M.cornerFace_eq]; exact hx)
lemma holeInd_corner (hS : S.IsSimple) {x : D} {i : Fin (n + 1)}
    (hx : x = S.inC i ∨ x = S.outC i) : S.holeInd x = 1 - S.inSec x := by
  rw [holeInd_eq]
  rcases hx with rfl | rfl
  · rw [if_pos (cut_cornerFace_inC_eq_hIn hS i), inSec_of_vert hS (i := i) rfl,
      if_neg (VFCurve.inC_not_mem_sector i)]
    norm_num
  · rw [cut_cornerFace_outC_eq_hOut hS i, if_neg (hIn_ne_hOut hS).symm,
      inSec_of_vert hS (i := i) (VFCurve.vert_outC S i), if_pos (VFCurve.outC_mem_sector i)]
    norm_num
lemma cornerFace_corner {x : D} {i : Fin (n + 1)} (hx : x = S.inC i ∨ x = S.outC i) :
    ∃ i', M.cornerFace x = S.face i' := by
  rcases hx with rfl | rfl
  · exact ⟨i - 1, by unfold VFCurve.face; rw [S.same_face, sub_add_cancel]⟩
  · exact ⟨i, rfl⟩
lemma inSec_eq_of_cut_vert (hS : S.IsSimple) {x y : D} {i : Fin (n + 1)}
    (hx : M.vert x = S.vertex i) (h : S.cut.vert x = S.cut.vert y) : S.inSec x = S.inSec y := by
  have hy : M.vert y = S.vertex i := (VFCurve.vert_eq_of_cut_vert_eq h).symm.trans hx
  rw [inSec_of_vert hS hx, inSec_of_vert hS hy]
  have hiff : x ∈ S.sector i ↔ y ∈ S.sector i := by
    rw [← VFCurve.cut_vert_eq_outC_iff hS i x, ← VFCurve.cut_vert_eq_outC_iff hS i y, h]
  by_cases hs : x ∈ S.sector i
  · rw [if_pos hs, if_pos (hiff.1 hs)]
  · rw [if_neg hs, if_neg (fun h' => hs (hiff.2 h'))]
variable (S) in
open Classical in
public noncomputable def cc (x : D) : D :=
  if h : ∃ i, M.vert x = S.vertex i then
    (if x ∈ S.sector h.choose then S.outC h.choose else S.inC h.choose)
  else x
lemma cc_eq (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    cc S x = if x ∈ S.sector i then S.outC i else S.inC i := by
  unfold cc
  have h : ∃ i, M.vert x = S.vertex i := ⟨i, hx⟩
  rw [dif_pos h]
  have hc : h.choose = i := hS.1 (h.choose_spec.symm.trans hx)
  rw [hc]
lemma cc_corner (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    cc S x = S.inC i ∨ cc S x = S.outC i := by
  rw [cc_eq hS hx]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
lemma vert_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    M.vert (cc S x) = S.vertex i := by
  rcases cc_corner hS hx with h | h <;> rw [h]
  · rfl
  · exact VFCurve.vert_outC S i
lemma cut_vert_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.cut.vert (cc S x) = S.cut.vert x := by
  rw [cc_eq hS hx]
  split_ifs with hs
  · exact ((VFCurve.cut_vert_eq_outC_iff hS i x).2 hs).symm
  · exact ((VFCurve.cut_vert_eq_inC_iff hS i x).2 ⟨hx, hs⟩).symm
lemma cut_cornerFace_cc (hS : S.IsSimple) {x : D} {i : Fin (n + 1)} (hx : M.vert x = S.vertex i) :
    S.cut.cornerFace (cc S x) = if x ∈ S.sector i then S.hOut else S.hIn := by
  rw [cc_eq hS hx]
  split_ifs
  · exact cut_cornerFace_outC_eq_hOut hS i
  · exact cut_cornerFace_inC_eq_hIn hS i
end Hole
section Events
variable {n n' : ℕ} (S : M.VFCurve n) (S' : M.VFCurve n')
public def Ev (t : ℕ) : Prop :=
  (t % 2 = 0 ∧ ∃ i, M.vert (sIn S' (t / 2)) = S.vertex i) ∨
    (t % 2 = 1 ∧ ∃ i, M.cornerFace (sOut S' (t / 2)) = S.face i)
public instance : DecidablePred (Ev S S') := fun t => by unfold Ev; infer_instance
public noncomputable def evIn (t : ℕ) : ℤ :=
  if t % 2 = 0 then 1 - S.inSec (sIn S' (t / 2)) else S.holeInd (sOut S' (t / 2))
public noncomputable def evOut (t : ℕ) : ℤ :=
  if t % 2 = 0 then 1 - S.inSec (sOut S' (t / 2)) else S.holeInd (sIn S' (t / 2 + 1))
lemma Ev_two_mul (j : ℕ) : Ev S S' (2 * j) ↔ ∃ i, M.vert (sIn S' j) = S.vertex i := by
  unfold Ev
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  rw [h1, h2]
  simp
lemma Ev_two_mul_add_one (j : ℕ) :
    Ev S S' (2 * j + 1) ↔ ∃ i, M.cornerFace (sOut S' j) = S.face i := by
  unfold Ev
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2]
  simp
lemma evIn_two_mul (j : ℕ) : evIn S S' (2 * j) = 1 - S.inSec (sIn S' j) := by
  unfold evIn; rw [if_pos (by omega), show 2 * j / 2 = j by omega]
lemma evIn_two_mul_add_one (j : ℕ) : evIn S S' (2 * j + 1) = S.holeInd (sOut S' j) := by
  unfold evIn; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]
lemma evOut_two_mul (j : ℕ) : evOut S S' (2 * j) = 1 - S.inSec (sOut S' j) := by
  unfold evOut; rw [if_pos (by omega), show 2 * j / 2 = j by omega]
lemma evOut_two_mul_add_one (j : ℕ) : evOut S S' (2 * j + 1) = S.holeInd (sIn S' (j + 1)) := by
  unfold evOut; rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]
lemma Ev_add (t : ℕ) : Ev S S' (t + 2 * (n' + 1)) ↔ Ev S S' t := by
  unfold Ev
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, sIn_add, sOut_add]
lemma evIn_add (t : ℕ) : evIn S S' (t + 2 * (n' + 1)) = evIn S S' t := by
  unfold evIn
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, sIn_add, sOut_add]
lemma evOut_add (t : ℕ) : evOut S S' (t + 2 * (n' + 1)) = evOut S S' t := by
  unfold evOut
  have h1 : (t + 2 * (n' + 1)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (n' + 1)) / 2 + 1 = t / 2 + 1 + (n' + 1) := by omega
  have h3 : (t + 2 * (n' + 1)) / 2 = t / 2 + (n' + 1) := by omega
  rw [h1, h2, h3, sIn_add, sOut_add]
theorem crossing_eq_sum (hS : S.IsSimple) :
    S'.crossing S.holeSet = ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (Ev S S'),
      (evOut S S' t - evIn S S' t) := by
  rw [VFCurve.crossing_holeSet hS S', Finset.sum_filter, sum_range_two_mul]
  have hL : ∑ j : Fin (n' + 1), ((S.holeInd (S'.inC j) + S.inSec (S'.inC j)) -
      (S.holeInd (S'.outC j) + S.inSec (S'.outC j))) =
      ∑ j ∈ Finset.range (n' + 1), ((S.holeInd (sIn S' j) + S.inSec (sIn S' j)) -
        (S.holeInd (sOut S' j) + S.inSec (sOut S' j))) := by
    rw [Finset.sum_range (fun j => (S.holeInd (sIn S' j) + S.inSec (sIn S' j)) -
        (S.holeInd (sOut S' j) + S.inSec (sOut S' j)))]
    simp only [sIn, sOut, Fin.cast_val_eq_self]
  rw [hL]
  have h1 : ∀ j, (if Ev S S' (2 * j) then evOut S S' (2 * j) - evIn S S' (2 * j) else 0) =
      S.inSec (sIn S' j) - S.inSec (sOut S' j) := by
    intro j
    rw [evOut_two_mul, evIn_two_mul]
    by_cases h : Ev S S' (2 * j)
    · rw [if_pos h]; ring
    · rw [if_neg h]
      have hn : ∀ i, M.vert (sIn S' j) ≠ S.vertex i := fun i hi => h ((Ev_two_mul S S' j).2 ⟨i, hi⟩)
      rw [inSec_of_not hn, inSec_of_not (by rw [vert_sOut]; exact hn)]
      ring
  have h2 : ∀ j, (if Ev S S' (2 * j + 1) then evOut S S' (2 * j + 1) - evIn S S' (2 * j + 1)
      else 0) = S.holeInd (sIn S' (j + 1)) - S.holeInd (sOut S' j) := by
    intro j
    rw [evOut_two_mul_add_one, evIn_two_mul_add_one]
    by_cases h : Ev S S' (2 * j + 1)
    · rw [if_pos h]
    · rw [if_neg h]
      have hn : ∀ i, M.cornerFace (sOut S' j) ≠ S.face i :=
        fun i hi => h ((Ev_two_mul_add_one S S' j).2 ⟨i, hi⟩)
      rw [holeInd_of_not hn, holeInd_of_not (by rw [← cornerFace_sOut]; exact hn)]
      ring
  simp only [h1, h2]
  have h3 : ∑ j ∈ Finset.range (n' + 1), (S.holeInd (sIn S' j) - S.holeInd (sIn S' (j + 1))) = 0 := by
    rw [Finset.sum_range_sub' (fun j => S.holeInd (sIn S' j))]
    have := sIn_add S' 0
    rw [zero_add] at this
    rw [this, sub_self]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end Events
variable {n n' : ℕ} (S : M.VFCurve n) (S' : M.VFCurve n')
public structure Gap where
  p : ℕ
  e : ℕ
  hp : Ev S S' p
  he : Ev S S' e
  hpe : p < e
  hle : e ≤ p + 2 * (n' + 1)
  hgap : ∀ s, p < s → s < e → ¬ Ev S S' s
  hne : evOut S S' p ≠ evIn S S' e
namespace Gap
variable {S S'} (G : Gap S S')
public def a : ℕ := (G.p + 1) / 2
public def b : ℕ := G.e / 2
public def m : ℕ := G.b - G.a
lemma a_le_b : G.a ≤ G.b := by
  have := G.hpe; unfold a b; omega
lemma b_eq : G.b = G.a + G.m := by
  have := G.a_le_b; unfold m; omega
lemma m_le : G.m ≤ n' + 1 := by
  have := G.hpe; have := G.hle; unfold m a b; omega
lemma p_even (h : G.p % 2 = 0) : G.p = 2 * G.a := by
  unfold a; omega
lemma p_odd (h : G.p % 2 = 1) : G.p = 2 * (G.a - 1) + 1 ∧ 1 ≤ G.a := by
  unfold a; omega
lemma e_even (h : G.e % 2 = 0) : G.e = 2 * G.b := by
  unfold b; omega
lemma e_odd (h : G.e % 2 = 1) : G.e = 2 * G.b + 1 := by
  unfold b; omega
lemma not_both (h : G.m = 0) : ¬ (G.p % 2 = 0 ∧ G.e % 2 = 0) := by
  have := G.hpe; unfold m a b at h; omega
lemma m_eq_N (h : G.m = n' + 1) : G.p % 2 = 0 ∧ G.e % 2 = 0 := by
  have := G.hpe; have := G.hle; unfold m a b at h; omega
lemma nonS_vertex (k : ℕ) (hk : k ≤ G.m) (h0 : k ≠ 0 ∨ G.p % 2 = 1)
    (h1 : k ≠ G.m ∨ G.e % 2 = 1) : ∀ i, M.vert (sIn S' (G.a + k)) ≠ S.vertex i := by
  intro i hi
  have hpe := G.hpe
  have hb := G.b_eq
  refine G.hgap (2 * (G.a + k)) ?_ ?_ ((Ev_two_mul S S' _).2 ⟨i, hi⟩)
  · unfold a; omega
  · unfold b at hb; omega
lemma nonS_face (k : ℕ) (hk : k < G.m) : ∀ i, M.cornerFace (sOut S' (G.a + k)) ≠ S.face i := by
  intro i hi
  have hpe := G.hpe
  have hb := G.b_eq
  refine G.hgap (2 * (G.a + k) + 1) ?_ ?_ ((Ev_two_mul_add_one S S' _).2 ⟨i, hi⟩)
  · unfold a; omega
  · unfold b at hb; omega
lemma start_vertex (h : G.p % 2 = 0) : ∃ i, M.vert (sIn S' G.a) = S.vertex i := by
  have := G.hp
  rw [G.p_even h, Ev_two_mul] at this
  exact this
lemma end_vertex (h : G.e % 2 = 0) : ∃ i, M.vert (sIn S' G.b) = S.vertex i := by
  have := G.he
  rw [G.e_even h, Ev_two_mul] at this
  exact this
lemma start_face (h : G.p % 2 = 1) : ∃ i, M.cornerFace (sIn S' G.a) = S.face i := by
  obtain ⟨hp1, ha⟩ := G.p_odd h
  have := G.hp
  rw [hp1, Ev_two_mul_add_one, cornerFace_sOut, Nat.sub_add_cancel ha] at this
  exact this
lemma end_face (h : G.e % 2 = 1) : ∃ i, M.cornerFace (sOut S' G.b) = S.face i := by
  have := G.he
  rw [G.e_odd h, Ev_two_mul_add_one] at this
  exact this
lemma evOut_p_even (h : G.p % 2 = 0) : evOut S S' G.p = 1 - S.inSec (sOut S' G.a) := by
  rw [G.p_even h, evOut_two_mul]
lemma evOut_p_odd (h : G.p % 2 = 1) : evOut S S' G.p = S.holeInd (sIn S' G.a) := by
  obtain ⟨hp1, ha⟩ := G.p_odd h
  rw [hp1, evOut_two_mul_add_one, Nat.sub_add_cancel ha]
lemma evIn_e_even (h : G.e % 2 = 0) : evIn S S' G.e = 1 - S.inSec (sIn S' G.b) := by
  rw [G.e_even h, evIn_two_mul]
lemma evIn_e_odd (h : G.e % 2 = 1) : evIn S S' G.e = S.holeInd (sOut S' G.b) := by
  rw [G.e_odd h, evIn_two_mul_add_one]
lemma start_not_corner (hS : S.IsSimple) (h : G.p % 2 = 0) (i : Fin (n + 1)) :
    sOut S' G.a ≠ S.inC i ∧ sOut S' G.a ≠ S.outC i := by
  have key : ∀ x, (x = S.inC i ∨ x = S.outC i) → x = sOut S' G.a → False := by
    intro x hx hxe
    obtain ⟨i', hi'⟩ := cornerFace_corner (S := S) hx
    rw [hxe] at hi'
    have hpa := G.p_even h
    have hev : Ev S S' (G.p + 1) := by
      rw [hpa, Ev_two_mul_add_one]; exact ⟨i', hi'⟩
    have he1 : G.e = G.p + 1 := by
      by_contra hne'
      exact G.hgap (G.p + 1) (by omega) (by have := G.hpe; omega) hev
    have hodd : G.e % 2 = 1 := by omega
    have hb : G.b = G.a := by unfold b; omega
    apply G.hne
    rw [G.evOut_p_even h, G.evIn_e_odd hodd, hb,
      holeInd_corner hS (by rw [← hxe]; exact hx)]
  exact ⟨fun h' => key _ (Or.inl rfl) h'.symm, fun h' => key _ (Or.inr rfl) h'.symm⟩
lemma end_not_corner (hS : S.IsSimple) (h : G.e % 2 = 0) (i : Fin (n + 1)) :
    sIn S' G.b ≠ S.inC i ∧ sIn S' G.b ≠ S.outC i := by
  have key : ∀ x, (x = S.inC i ∨ x = S.outC i) → x = sIn S' G.b → False := by
    intro x hx hxe
    obtain ⟨i', hi'⟩ := cornerFace_corner (S := S) hx
    rw [hxe] at hi'
    have heb := G.e_even h
    have hb1 : 1 ≤ G.b := by have := G.hpe; omega
    have hev : Ev S S' (G.e - 1) := by
      rw [show G.e - 1 = 2 * (G.b - 1) + 1 by omega, Ev_two_mul_add_one, cornerFace_sOut,
        Nat.sub_add_cancel hb1]
      exact ⟨i', hi'⟩
    have hp1 : G.p = G.e - 1 := by
      by_contra hne'
      exact G.hgap (G.e - 1) (by have := G.hpe; omega) (by omega) hev
    have hodd : G.p % 2 = 1 := by omega
    have ha : G.a = G.b := by unfold a; omega
    apply G.hne
    rw [G.evOut_p_odd hodd, G.evIn_e_even h, ha, holeInd_corner hS (by rw [← hxe]; exact hx)]
  exact ⟨fun h' => key _ (Or.inl rfl) h'.symm, fun h' => key _ (Or.inr rfl) h'.symm⟩
public noncomputable def aIn (k : ℕ) : D :=
  if k = 0 ∧ G.p % 2 = 0 then cc S (sOut S' (G.a + k)) else sIn S' (G.a + k)
public noncomputable def aOut (k : ℕ) : D :=
  if k = G.m ∧ G.e % 2 = 0 then cc S (sIn S' (G.a + k)) else sOut S' (G.a + k)
lemma kind (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    (G.aIn k = sIn S' (G.a + k) ∧ G.aOut k = sOut S' (G.a + k) ∧
        ∀ i, M.vert (sIn S' (G.a + k)) ≠ S.vertex i) ∨
      (k = 0 ∧ G.p % 2 = 0 ∧ G.aIn k = cc S (sOut S' G.a) ∧ G.aOut k = sOut S' G.a ∧
        ∃ i, M.vert (sOut S' G.a) = S.vertex i) ∨
      (k = G.m ∧ G.e % 2 = 0 ∧ G.aIn k = sIn S' G.b ∧ G.aOut k = cc S (sIn S' G.b) ∧
        ∃ i, M.vert (sIn S' G.b) = S.vertex i) := by
  by_cases h0 : k = 0 ∧ G.p % 2 = 0
  · obtain ⟨rfl, hp0⟩ := h0
    right; left
    have hout : ¬ (0 = G.m ∧ G.e % 2 = 0) := fun h => G.not_both h.1.symm ⟨hp0, h.2⟩
    obtain ⟨i, hi⟩ := G.start_vertex hp0
    refine ⟨rfl, hp0, ?_, ?_, i, (vert_sOut S' _).trans hi⟩
    · unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    · unfold aOut; rw [if_neg hout, add_zero]
  · by_cases h1 : k = G.m ∧ G.e % 2 = 0
    · obtain ⟨hkm, he0⟩ := h1
      right; right
      refine ⟨hkm, he0, ?_, ?_, G.end_vertex he0⟩
      · unfold aIn; rw [if_neg h0, hkm, ← G.b_eq]
      · unfold aOut; rw [if_pos ⟨hkm, he0⟩, hkm, ← G.b_eq]
    · left
      refine ⟨by unfold aIn; rw [if_neg h0], by unfold aOut; rw [if_neg h1], ?_⟩
      exact G.nonS_vertex k hk (by omega) (by omega)
lemma aIn_of_ne (k : ℕ) (hk : k ≠ 0) : G.aIn k = sIn S' (G.a + k) := by
  unfold aIn; rw [if_neg (fun h => hk h.1)]
lemma aOut_of_ne (k : ℕ) (hk : k ≠ G.m) : G.aOut k = sOut S' (G.a + k) := by
  unfold aOut; rw [if_neg (fun h => hk h.1)]
lemma vert_aIn (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    M.vert (G.aIn k) = M.vert (sIn S' (G.a + k)) := by
  rcases G.kind hS k hk with ⟨h1, -, -⟩ | ⟨rfl, -, h1, -, i, hi⟩ | ⟨hkm, -, h1, -, -⟩
  · rw [h1]
  · rw [h1, vert_cc hS hi, ← hi, vert_sOut, add_zero]
  · rw [h1, hkm, ← G.b_eq]
public noncomputable def bL : S.cut.Face := S.cut.cornerFace (G.aIn 0)
public noncomputable def bR : S.cut.Face := S.cut.cornerFace (G.aOut G.m)
lemma bL_hole (hS : S.IsSimple) :
    (G.bL = S.hIn ∨ G.bL = S.hOut) ∧ evOut S S' G.p = if G.bL = S.hIn then 1 else 0 := by
  unfold bL
  by_cases hp0 : G.p % 2 = 0
  · obtain ⟨i, hi⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i := (vert_sOut S' _).trans hi
    have h0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    rw [h0, cut_cornerFace_cc hS hx, G.evOut_p_even hp0, inSec_of_vert hS hx]
    by_cases hs : sOut S' G.a ∈ S.sector i
    · rw [if_pos hs, if_pos hs, if_neg (hIn_ne_hOut hS).symm]
      exact ⟨Or.inr rfl, by norm_num⟩
    · rw [if_neg hs, if_neg hs, if_pos rfl]
      exact ⟨Or.inl rfl, by norm_num⟩
  · have hp1 : G.p % 2 = 1 := by omega
    have h0 : G.aIn 0 = sIn S' G.a := by
      unfold aIn; rw [if_neg (fun h => hp0 h.2), add_zero]
    obtain ⟨i, hi⟩ := G.start_face hp1
    rw [h0, G.evOut_p_odd hp1, holeInd_eq]
    exact ⟨cut_cornerFace_hole hS hi, rfl⟩
lemma bR_hole (hS : S.IsSimple) :
    (G.bR = S.hIn ∨ G.bR = S.hOut) ∧ evIn S S' G.e = if G.bR = S.hIn then 1 else 0 := by
  unfold bR
  by_cases he0 : G.e % 2 = 0
  · obtain ⟨i, hi⟩ := G.end_vertex he0
    have h0 : G.aOut G.m = cc S (sIn S' G.b) := by
      unfold aOut; rw [if_pos ⟨rfl, he0⟩, ← G.b_eq]
    rw [h0, cut_cornerFace_cc hS hi, G.evIn_e_even he0, inSec_of_vert hS hi]
    by_cases hs : sIn S' G.b ∈ S.sector i
    · rw [if_pos hs, if_pos hs, if_neg (hIn_ne_hOut hS).symm]
      exact ⟨Or.inr rfl, by norm_num⟩
    · rw [if_neg hs, if_neg hs, if_pos rfl]
      exact ⟨Or.inl rfl, by norm_num⟩
  · have he1 : G.e % 2 = 1 := by omega
    have h0 : G.aOut G.m = sOut S' G.b := by
      unfold aOut; rw [if_neg (fun h => he0 h.2), ← G.b_eq]
    obtain ⟨i, hi⟩ := G.end_face he1
    rw [h0, G.evIn_e_odd he1, holeInd_eq]
    exact ⟨cut_cornerFace_hole hS hi, rfl⟩
lemma holes (hS : S.IsSimple) :
    (G.bL = S.hOut ∧ G.bR = S.hIn) ∨ (G.bL = S.hIn ∧ G.bR = S.hOut) := by
  obtain ⟨hL, hLv⟩ := G.bL_hole hS
  obtain ⟨hR, hRv⟩ := G.bR_hole hS
  have hne := G.hne
  rw [hLv, hRv] at hne
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · rw [hL, hR] at hne; exact absurd rfl hne
  · exact Or.inr ⟨hL, hR⟩
  · exact Or.inl ⟨hL, hR⟩
  · rw [hL, hR] at hne; exact absurd rfl hne
lemma bL_ne_bR (hS : S.IsSimple) : G.bL ≠ G.bR := by
  rcases G.holes hS with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rw [hL, hR]
  · exact (hIn_ne_hOut hS).symm
  · exact hIn_ne_hOut hS
lemma same_vertex (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) :
    S.cut.σ.SameCycle (G.aIn k) (G.aOut k) := by
  rcases G.kind hS k hk with ⟨h1, h2, h3⟩ | ⟨-, -, h1, h2, i, hi⟩ | ⟨-, -, h1, h2, i, hi⟩
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact (VFCurve.cut_vert_eq_iff_of_not h3 _).2 (vert_sOut S' _).symm
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact cut_vert_cc hS hi
  · rw [h1, h2, ← S.cut.vert_eq_iff]
    exact (cut_vert_cc hS hi).symm
lemma ne' (hS : S.IsSimple) (k : ℕ) (hk : k ≤ G.m) : G.aIn k ≠ G.aOut k := by
  rcases G.kind hS k hk with ⟨h1, h2, -⟩ | ⟨-, hp0, h1, h2, i, hi⟩ | ⟨-, he0, h1, h2, i, hi⟩
  · rw [h1, h2]; exact S'.ne _
  · rw [h1, h2]
    have hnc := G.start_not_corner hS hp0 i
    rcases cc_corner hS hi with h | h <;> rw [h]
    · exact fun e => hnc.1 e.symm
    · exact fun e => hnc.2 e.symm
  · rw [h1, h2]
    have hnc := G.end_not_corner hS he0 i
    rcases cc_corner hS hi with h | h <;> rw [h]
    · exact hnc.1
    · exact hnc.2
lemma innerFace_eq (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) = S.cut.face (M.α (sOut S' (G.a + k))) := by
  rw [G.aOut_of_ne k (by omega), S.cut.cornerFace_eq]
  rfl
lemma nonS_face' (k : ℕ) (hk : k < G.m) : ∀ i, M.face (M.α (sOut S' (G.a + k))) ≠ S.face i :=
  fun i h => G.nonS_face k hk i (by rw [M.cornerFace_eq]; exact h)
lemma same_face (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) = S.cut.cornerFace (G.aIn (k + 1)) := by
  rw [G.innerFace_eq k hk, G.aIn_of_ne (k + 1) (by omega), S.cut.cornerFace_eq]
  refine (VFCurve.cut_face_eq_iff_of_not_mem (G.nonS_face' k hk) _).2 ?_
  show M.face (M.α (sOut S' (G.a + k))) = M.face (M.α (sIn S' (G.a + (k + 1))))
  rw [← M.cornerFace_eq, ← M.cornerFace_eq, cornerFace_sOut, ← add_assoc]
public noncomputable def arc (hS : S.IsSimple) : S.cut.VFArc G.bL G.bR G.m where
  inC k := G.aIn k.val
  outC k := G.aOut k.val
  same_vertex k := G.same_vertex hS k.val (Nat.lt_succ_iff.1 k.isLt)
  ne k := G.ne' hS k.val (Nat.lt_succ_iff.1 k.isLt)
  start := by simp only [Fin.val_zero]; rfl
  stop := rfl
  same_face k := G.same_face k.val k.isLt
@[simp] lemma arc_inC (hS : S.IsSimple) (k : Fin (G.m + 1)) : (G.arc hS).inC k = G.aIn k.val := rfl
@[simp] lemma arc_outC (hS : S.IsSimple) (k : Fin (G.m + 1)) : (G.arc hS).outC k = G.aOut k.val :=
  rfl
lemma vertex_inj (hS : S.IsSimple) (hS' : S'.IsSimple) :
    Injective fun k : Fin (G.m + 1) => S.cut.vert (G.aIn k.val) := by
  have key : ∀ k1 k2 : ℕ, k1 < k2 → k2 ≤ G.m → S.cut.vert (G.aIn k1) ≠ S.cut.vert (G.aIn k2) := by
    intro k1 k2 h12 h2 heq
    have hM := VFCurve.vert_eq_of_cut_vert_eq heq
    rw [G.vert_aIn hS k1 (by omega), G.vert_aIn hS k2 h2] at hM
    have hm := G.m_le
    have hN := eq_add_of_mod_eq (mod_eq_of_vert hS' hM) (by omega) (by omega)
    have hk1 : k1 = 0 := by omega
    have hk2 : k2 = G.m := by omega
    have hmN : G.m = n' + 1 := by omega
    obtain ⟨hp0, he0⟩ := G.m_eq_N hmN
    subst hk1 hk2
    have hA0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    have hAm : G.aIn G.m = sIn S' G.a := by
      rw [G.aIn_of_ne _ (by omega), hmN, sIn_add]
    obtain ⟨i, hi⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i := (vert_sOut S' _).trans hi
    rw [hA0, hAm, cut_vert_cc hS hx] at heq
    have hsec := inSec_eq_of_cut_vert hS hx heq
    apply G.hne
    rw [G.evOut_p_even hp0, G.evIn_e_even he0, G.b_eq, hmN, sIn_add, hsec]
  intro k1 k2 h
  apply Fin.ext
  rcases lt_trichotomy k1.val k2.val with h' | h' | h'
  · exact absurd h (key _ _ h' (Nat.lt_succ_iff.1 k2.isLt))
  · exact h'
  · exact absurd h.symm (key _ _ h' (Nat.lt_succ_iff.1 k1.isLt))
lemma innerFace_inj (hS' : S'.IsSimple) :
    Injective fun k : Fin G.m => S.cut.cornerFace (G.aOut k.val) := by
  have key : ∀ k1 k2 : ℕ, k1 < k2 → k2 < G.m →
      S.cut.cornerFace (G.aOut k1) ≠ S.cut.cornerFace (G.aOut k2) := by
    intro k1 k2 h12 h2 heq
    rw [G.innerFace_eq k1 (by omega), G.innerFace_eq k2 h2] at heq
    have hM := (VFCurve.cut_face_eq_iff_of_not_mem (G.nonS_face' k1 (by omega)) _).1 heq
    rw [← M.cornerFace_eq, ← M.cornerFace_eq] at hM
    have hm := G.m_le
    have := eq_of_mod_eq (mod_eq_of_face hS' hM) (by omega) (by omega)
    omega
  intro k1 k2 h
  apply Fin.ext
  rcases lt_trichotomy k1.val k2.val with h' | h' | h'
  · exact absurd h (key _ _ h' k2.isLt)
  · exact h'
  · exact absurd h.symm (key _ _ h' k1.isLt)
lemma innerFace_ne (hS : S.IsSimple) (k : ℕ) (hk : k < G.m) :
    S.cut.cornerFace (G.aOut k) ≠ G.bL ∧ S.cut.cornerFace (G.aOut k) ≠ G.bR := by
  rw [G.innerFace_eq k hk]
  have h := VFCurve.cut_face_ne_new_of_not_mem (S := S) (G.nonS_face' k hk)
  have hh : ∀ F : S.cut.Face, (F = S.hIn ∨ F = S.hOut) →
      S.cut.face (M.α (sOut S' (G.a + k))) ≠ F := by
    rintro F (rfl | rfl)
    · exact h.1
    · exact h.2
  exact ⟨hh _ (G.bL_hole hS).1, hh _ (G.bR_hole hS).1⟩
lemma isSimple (hS : S.IsSimple) (hS' : S'.IsSimple) : (G.arc hS).IsSimple :=
  ⟨G.vertex_inj hS hS', G.innerFace_inj hS', fun k => G.innerFace_ne hS k.val k.isLt,
    G.bL_ne_bR hS⟩
lemma inner' (k : ℕ) (hk0 : 0 < k) (hkm : k < G.m) :
    ∀ i, M.vert (G.aIn k) ≠ S.vertex i := by
  rw [G.aIn_of_ne k (by omega)]
  exact G.nonS_vertex k hkm.le (Or.inl (by omega)) (Or.inl (by omega))
lemma start' (hS : S.IsSimple) (i : Fin (n + 1)) (hi : M.vert (G.aIn 0) = S.vertex i) :
    G.aIn 0 = S.inC i ∨ G.aIn 0 = S.outC i ∨
      (G.m = 0 ∧ (G.aOut G.m = S.inC i ∨ G.aOut G.m = S.outC i)) := by
  by_cases hp0 : G.p % 2 = 0
  · obtain ⟨i', hi'⟩ := G.start_vertex hp0
    have hx : M.vert (sOut S' G.a) = S.vertex i' := (vert_sOut S' _).trans hi'
    have h0 : G.aIn 0 = cc S (sOut S' G.a) := by
      unfold aIn; rw [if_pos ⟨rfl, hp0⟩, add_zero]
    rw [h0] at hi ⊢
    have hii : i' = i := hS.1 ((vert_cc hS hx).symm.trans hi)
    subst hii
    rcases cc_corner hS hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have h0 : G.aIn 0 = sIn S' G.a := by
      unfold aIn; rw [if_neg (fun h => hp0 h.2), add_zero]
    rw [h0] at hi
    by_cases hme : G.m = 0 ∧ G.e % 2 = 0
    · right; right
      refine ⟨hme.1, ?_⟩
      have hb : G.b = G.a := by rw [G.b_eq, hme.1, add_zero]
      have hm : G.aOut G.m = cc S (sIn S' G.b) := by
        unfold aOut; rw [if_pos ⟨rfl, hme.2⟩, ← G.b_eq]
      rw [hm, hb]
      exact cc_corner hS hi
    · exfalso
      have := G.nonS_vertex 0 (Nat.zero_le _) (Or.inr (by omega)) (by omega)
      rw [add_zero] at this
      exact this i hi
lemma stop' (hS : S.IsSimple) (i : Fin (n + 1)) (hi : M.vert (G.aOut G.m) = S.vertex i) :
    G.aOut G.m = S.inC i ∨ G.aOut G.m = S.outC i ∨
      (G.m = 0 ∧ (G.aIn 0 = S.inC i ∨ G.aIn 0 = S.outC i)) := by
  by_cases he0 : G.e % 2 = 0
  · obtain ⟨i', hi'⟩ := G.end_vertex he0
    have h0 : G.aOut G.m = cc S (sIn S' G.b) := by
      unfold aOut; rw [if_pos ⟨rfl, he0⟩, ← G.b_eq]
    rw [h0] at hi ⊢
    have hii : i' = i := hS.1 ((vert_cc hS hi').symm.trans hi)
    subst hii
    rcases cc_corner hS hi' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have h0 : G.aOut G.m = sOut S' G.b := by
      unfold aOut; rw [if_neg (fun h => he0 h.2), ← G.b_eq]
    rw [h0, vert_sOut] at hi
    by_cases hmp : G.m = 0 ∧ G.p % 2 = 0
    · right; right
      refine ⟨hmp.1, ?_⟩
      have hb : G.b = G.a := by rw [G.b_eq, hmp.1, add_zero]
      have hm : G.aIn 0 = cc S (sOut S' G.a) := by
        unfold aIn; rw [if_pos ⟨rfl, hmp.2⟩, add_zero]
      rw [hm]
      rw [hb] at hi
      exact cc_corner hS ((vert_sOut S' _).trans hi)
    · exfalso
      have := G.nonS_vertex G.m le_rfl (by omega) (Or.inr (by omega))
      rw [← G.b_eq] at this
      exact this i hi
public noncomputable def toCylArc (hS : S.IsSimple) (hS' : S'.IsSimple) : CylArc S where
  m := G.m
  bL := G.bL
  bR := G.bR
  arc := G.arc hS
  simple := G.isSimple hS hS'
  holes := G.holes hS
  inner k hk0 hkm i := G.inner' k.val hk0 hkm i
  start i hi := G.start' hS i hi
  stop i hi := G.stop' hS i hi
variable {τ : M.TorusCoords} {A : Finset D}
lemma apos_k (hτ : τ.IsGood) (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hS : S.IsSimple) {Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c))
    (k : ℕ) (hk : k ≤ G.m) :
    (∀ d ∈ A, S.cut.vert d = S.cut.vert (G.aIn k) →
        d ∈ S.cut.sectorOf (G.aIn k) (G.aOut k)) ∧
      (∀ e ∈ A, S.cut.vert (M.α e) = S.cut.vert (G.aIn k) →
        M.α e ∉ S.cut.sectorOf (G.aIn k) (G.aOut k)) ∧
      ((∀ i, M.vert (G.aIn k) ≠ S.vertex i) → ∃ d ∈ A, S.cut.vert d = S.cut.vert (G.aIn k)) := by
  have hZM : ∀ {d x : D}, S.cut.vert d = S.cut.vert x → M.vert d = M.vert x :=
    fun h => VFCurve.vert_eq_of_cut_vert_eq h
  have noA : ∀ i d, S.cut.vert d = S.cut.vert (S.inC i) → d ∉ A := by
    intro i d hv hdA
    obtain ⟨hdv, hds⟩ := (VFCurve.cut_vert_eq_inC_iff hS i d).1 hv
    exact hds ((TorusCoords.tight_local hτ hA S hSN i).2.1 d hdA hdv)
  have hQS : ∀ i, Q (S.outC i) - Q (S.inC i) = 1 :=
    fun i => TorusCoords.potential_tight hτ hA hQ S hSN i
  have hQS' : ∀ j, Q (sOut S' j) - Q (sIn S' j) = 1 :=
    fun j => TorusCoords.potential_tight hτ hA hQ S' hS'N (j : Fin (n' + 1))
  have one : ∀ {K : Finset D} {x : D}, (∀ d ∈ K, M.vert d = M.vert x) →
      ∑ d ∈ K, M.flow A d = 1 →
      (∀ d ∈ A, S.cut.vert d = S.cut.vert x → d ∈ K) ∧
        (∀ e ∈ A, S.cut.vert (M.α e) = S.cut.vert x → M.α e ∉ K) := by
    intro K x hK h1
    obtain ⟨h1A, h2A⟩ := hA.of_flow_sum_one hK h1
    exact ⟨fun d hd hv => h1A d hd (hZM hv), fun e he hv => h2A e he (hZM hv)⟩
  rcases G.kind hS k hk with ⟨h1, h2, h3⟩ | ⟨-, -, h1, h2, i, hi⟩ | ⟨-, he0, h1, h2, i, hi⟩
  ·
    set j := G.a + k
    rw [h1, h2]
    have hKeq : S.cut.sectorOf (sIn S' j) (sOut S' j) = M.sectorOf (sIn S' j) (sOut S' j) :=
      VFCurve.cut_sectorOf_of_not h3 (vert_sOut S' j).symm
    have hsum : ∑ d ∈ M.sectorOf (sIn S' j) (sOut S' j), M.flow A d = 1 := by
      rw [sum_sectorOf_eq M hQ (sameCycle_sIn_sOut S' j), hQS']
    have hK : ∀ d ∈ M.sectorOf (sIn S' j) (sOut S' j), M.vert d = M.vert (sIn S' j) :=
      fun d hd => vert_of_mem_sectorOf M hd
    obtain ⟨o1, o2⟩ := one hK hsum
    rw [hKeq]
    refine ⟨o1, o2, fun _ => ?_⟩
    obtain ⟨d, hdA, hds⟩ := (TorusCoords.tight_local hτ hA S' hS'N (j : Fin (n' + 1))).1
    have hdv : M.vert d = M.vert (sIn S' j) := VFCurve.mem_sector_vert hds
    refine ⟨d, hdA, (VFCurve.cut_vert_eq_iff_of_not (by rw [hdv]; exact h3) _).2 hdv⟩
  ·
    set x := sOut S' G.a
    rw [h1, h2]
    have hvx : M.vert (sIn S' G.a) = M.vert x := (vert_sOut S' _).symm
    obtain ⟨-, hQx⟩ := hA.potential_top_bot hQ (x1 := sIn S' G.a) (y1 := x) (x2 := S.inC i)
      (y2 := S.outC i) (hvx.trans hi) hvx (hvx.trans (hi.trans (VFCurve.vert_outC S i).symm))
      (hQS' G.a) (hQS i)
    obtain ⟨hQx', -⟩ := hA.potential_top_bot hQ (x1 := sIn S' G.a) (y1 := x) (x2 := S.inC i)
      (y2 := S.outC i) (hvx.trans hi) hvx (hvx.trans (hi.trans (VFCurve.vert_outC S i).symm))
      (hQS' G.a) (hQS i)
    have hsc : ∀ y, M.vert y = S.vertex i → M.σ.SameCycle y x := fun y hy =>
      (M.vert_eq_iff _ _).1 (hy.trans hi.symm)
    by_cases hs : x ∈ S.sector i
    · rw [cc_eq hS hi, if_pos hs, VFCurve.cut_sectorOf_outC_left hS i hs]
      have hsum : ∑ d ∈ M.sectorOf (S.inC i) x, M.flow A d = 1 := by
        rw [sum_sectorOf_eq M hQ (hsc _ rfl), ← hQx', hQS' G.a]
      have hK : ∀ d ∈ M.sectorOf (S.inC i) x, M.vert d = M.vert (S.outC i) := fun d hd =>
        (vert_of_mem_sectorOf M hd).trans (VFCurve.vert_outC S i).symm
      obtain ⟨o1, o2⟩ := one hK hsum
      refine ⟨o1, o2, fun h => absurd (VFCurve.vert_outC S i) (h i)⟩
    · rw [cc_eq hS hi, if_neg hs]
      have hKeq := VFCurve.cut_sectorOf_inC_left hS i hi hs
      have hsum : ∑ d ∈ M.sectorOf (S.outC i) x, M.flow A d = 0 := by
        rw [sum_sectorOf_eq M hQ (hsc _ (VFCurve.vert_outC S i)), hQx, sub_self]
      have hKA : ∀ d ∈ M.sectorOf (S.outC i) x, d ∉ A := by
        intro d hd
        rw [← hKeq] at hd
        exact noA i d (vert_of_mem_sectorOf S.cut hd)
      refine ⟨fun d hdA hv => absurd hdA (noA i d hv), fun e he _ => ?_,
        fun h => absurd rfl (h i)⟩
      rw [hKeq]
      exact of_flow_sum_zero hKA hsum e he
  ·
    set y := sIn S' G.b
    rw [h1, h2]
    have hnc := G.end_not_corner hS he0 i
    have hvy : M.vert y = M.vert (sOut S' G.b) := (vert_sOut S' _).symm
    obtain ⟨hQy, -⟩ := hA.potential_top_bot hQ (x1 := y) (y1 := sOut S' G.b) (x2 := S.inC i)
      (y2 := S.outC i) hi hvy (hi.trans (VFCurve.vert_outC S i).symm) (hQS' G.b) (hQS i)
    have hsc : ∀ z, M.vert z = S.vertex i → M.σ.SameCycle y z := fun z hz =>
      (M.vert_eq_iff _ _).1 (hi.trans hz.symm)
    by_cases hs : y ∈ S.sector i
    · rw [cc_eq hS hi, if_pos hs, VFCurve.cut_sectorOf_outC_right hS i hs hnc.2]
      have hsum : ∑ d ∈ M.sectorOf y (S.outC i), M.flow A d = 1 := by
        rw [sum_sectorOf_eq M hQ (hsc _ (VFCurve.vert_outC S i)), hQy, hQS i]
      have hK : ∀ d ∈ M.sectorOf y (S.outC i), M.vert d = M.vert y := fun d hd =>
        vert_of_mem_sectorOf M hd
      obtain ⟨o1, o2⟩ := one hK hsum
      exact ⟨o1, o2, fun h => absurd hi (h i)⟩
    · rw [cc_eq hS hi, if_neg hs]
      have hKeq := VFCurve.cut_sectorOf_inC_right hS i hi hs hnc.1
      have hyv : S.cut.vert y = S.cut.vert (S.inC i) :=
        (VFCurve.cut_vert_eq_inC_iff hS i y).2 ⟨hi, hs⟩
      have hsum : ∑ d ∈ M.sectorOf y (S.inC i), M.flow A d = 0 := by
        rw [sum_sectorOf_eq M hQ (hsc _ rfl), hQy, sub_self]
      have hKA : ∀ d ∈ M.sectorOf y (S.inC i), d ∉ A := by
        intro d hd
        rw [← hKeq] at hd
        exact noA i d ((vert_of_mem_sectorOf S.cut hd).trans hyv)
      refine ⟨fun d hdA hv => absurd hdA (noA i d (hv.trans hyv)), fun e he _ => ?_,
        fun h => absurd hi (h i)⟩
      rw [hKeq]
      exact of_flow_sum_zero hKA hsum e he
lemma apos (hτ : τ.IsGood) (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hS : S.IsSimple) (hS' : S'.IsSimple) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) : (G.toCylArc hS hS').APos A := by
  refine ⟨fun k d hd hv => ?_, fun k e he hv => ?_, fun k hk => ?_⟩
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).1 d hd hv
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).2.1 e he hv
  · exact (G.apos_k hτ hA hSN hS'N hS hQ k.val (Nat.lt_succ_iff.1 k.isLt)).2.2 hk
end Gap
end CylArcAux
namespace TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
theorem exists_cylArc (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : M.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ CA : CylArc S, CA.APos A := by
  obtain ⟨Q, hQ0⟩ := M.exists_sigmaPotential ((M.balanced_iff_balancedN A).1 hA.balanced)
  have hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c) := fun c => by
    rw [M.flow_eq_flowN]; exact hQ0 c
  have hsum : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) ≠ 0 := by
    rw [← CylArcAux.crossing_eq_sum S S' hS, hτ.1 n' S' S.holeSet (VFCurve.holeSet_balanced hS),
      VFCurve.cls_holeSet hS τ]
    intro h
    apply hcross
    have hanti : det (τ.curveCls S') (τ.curveCls S) = - det (τ.curveCls S) (τ.curveCls S') := by
      unfold det; ring
    rw [hanti, h, neg_zero]
  obtain ⟨p, e, hp, he, hpe, hle, hgap, hne⟩ := exists_gap (by omega) (CylArcAux.Ev S S')
    (CylArcAux.evIn S S') (CylArcAux.evOut S S') (CylArcAux.Ev_add S S')
    (CylArcAux.evIn_add S S') (CylArcAux.evOut_add S S') hsum
  let G : CylArcAux.Gap S S' := ⟨p, e, hp, he, hpe, hle, hgap, hne⟩
  exact ⟨G.toCylArc hS hS', G.apos hτ hA hSN hS'N hS hS' hQ⟩
end TorusCoords
end GNW.CMap
end

-- === MOD 61: GNW.DiscLemma2Defs ===
section
open Classical
namespace GNW
public def directNat (k j : ℕ) : ℕ := 2 * k - 1 - j
public def foldNat (k j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then 0 else if j < k then 2 * k + 1 - j
  else if j = k then k + 1 else if j = k + 1 then k else 2 * k + 1 - j
public def Pairing.direct (k : ℕ) : Pairing (2 * k) where
  π j := ⟨directNat k j, by unfold directNat; omega⟩
  invol j := by
    apply Fin.ext
    have := j.isLt
    show directNat k (directNat k j) = j
    unfold directNat; omega
lemma foldNat_lt {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k) : foldNat k j < 2 * k := by
  unfold foldNat; split_ifs <;> omega
lemma foldNat_foldNat {k j : ℕ} (hk : 2 ≤ k) (hj : j < 2 * k) : foldNat k (foldNat k j) = j := by
  generalize hy : foldNat k j = y
  unfold foldNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega
public def Pairing.fold (k : ℕ) (hk : 2 ≤ k) : Pairing (2 * k) where
  π j := ⟨foldNat k j, foldNat_lt hk j.isLt⟩
  invol j := Fin.ext (foldNat_foldNat hk j.isLt)
public def stripNat (K e1 j : ℕ) : ℕ :=
  if j < K then 2 * K + e1 - 1 - j
  else if j < K + e1 then j
  else if j < 2 * K + e1 then 2 * K + e1 - 1 - j
  else j
public def stripFoldNat (K e1 s e j : ℕ) : ℕ :=
  if j = s - 1 then s
  else if j = s then s - 1
  else if s + 1 ≤ j ∧ j ≤ e - 1 then 2 * K + e1 + 1 - j
  else if j = 2 * K + e1 - e + 1 then 2 * K + e1 - e
  else if j = 2 * K + e1 - e then 2 * K + e1 - e + 1
  else if 2 * K + e1 - e + 2 ≤ j ∧ j ≤ 2 * K + e1 - s then 2 * K + e1 + 1 - j
  else stripNat K e1 j
lemma stripNat_lt {K e1 e2 j : ℕ} (hj : j < 2 * K + e1 + e2) : stripNat K e1 j < 2 * K + e1 + e2 := by
  unfold stripNat; split_ifs <;> omega
lemma stripNat_stripNat {K e1 e2 j : ℕ} (hj : j < 2 * K + e1 + e2) :
    stripNat K e1 (stripNat K e1 j) = j := by
  generalize hy : stripNat K e1 j = y
  unfold stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega
public def Pairing.strip (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripNat K e1 j, stripNat_lt j.isLt⟩
  invol j := Fin.ext (stripNat_stripNat j.isLt)
lemma stripFoldNat_lt {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldNat K e1 s e j < 2 * K + e1 + e2 := by
  unfold stripFoldNat stripNat; split_ifs <;> omega
set_option maxHeartbeats 4000000 in
lemma stripFoldNat_stripFoldNat {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldNat K e1 s e (stripFoldNat K e1 s e j) = j := by
  generalize hy : stripFoldNat K e1 s e j = y
  unfold stripFoldNat stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega
public def Pairing.stripFold (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (s e : ℕ) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ K) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripFoldNat K e1 s e j, stripFoldNat_lt hs hse heK j.isLt⟩
  invol j := Fin.ext (stripFoldNat_stripFoldNat hs hse heK j.isLt)
public def InBlock (K e1 s e j : ℕ) : Prop :=
  (s ≤ j + 1 ∧ j + 1 ≤ e) ∨ (2 * K + e1 - e ≤ j ∧ j ≤ 2 * K + e1 - s)
end GNW
end

-- === MOD 62: GNW.TorusCylDiscDefs ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ}
namespace VFCurve
variable (S : M.VFCurve n)
public def holeC (o : Bool) (p : Fin (n + 1)) (t : ℕ) : D :=
  if o then S.outC (p - (t : Fin (n + 1))) else S.inC (p + 1 + (t : Fin (n + 1)))
public def hole (o : Bool) : S.cut.Face := if o then S.hOut else S.hIn
end VFCurve
namespace CylArc
variable {S : M.VFCurve n} (CA : CylArc S)
public def IsCutC (x : D) : Prop :=
  (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
public def IsArcC (x : D) : Prop := ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
open Classical in
public noncomputable def eS : ℕ := if ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i then 1 else 0
open Classical in
public noncomputable def eE : ℕ :=
  if ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i then 1
  else 0
open Classical in
public noncomputable def oL : Bool := decide (CA.bL = S.hOut)
open Classical in
public noncomputable def pL : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.inC 0) = S.face p then Classical.choose h else 0
open Classical in
public noncomputable def pR : Fin (n + 1) :=
  if h : ∃ p, M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face p then Classical.choose h else 0
public noncomputable def lenL : ℕ := n + 1 - CA.eS
public noncomputable def lenR : ℕ := n + 1 - CA.eE
public noncomputable def N : ℕ := 2 * (CA.m + 1) + CA.lenL + CA.lenR
public noncomputable def w (s : ℕ) : D :=
  if s ≤ CA.m then CA.arc.outC (s : Fin (CA.m + 1))
  else if s ≤ CA.m + CA.lenR then S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)
  else if s ≤ 2 * CA.m + 1 + CA.lenR then
    CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))
  else S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)
public noncomputable def Kk : ℕ := CA.lenL + (CA.m + 1 - CA.eE)
public noncomputable def r0 : ℕ := if CA.oL then CA.N - CA.lenL else CA.eS
public noncomputable def ee (j : ℕ) : D := CA.w ((CA.r0 + j) % CA.N)
public def WalkTo (d y : D) : Prop :=
  ∃ t : ℕ, (CA.disc.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))
public def Next (x y : D) : Prop := CA.WalkTo (CA.disc.σ x) y
public def UO (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.outC i)
public def UI (k : Fin (CA.m + 1)) : Prop := ∃ i, S.cut.vert (CA.arc.inC k) = S.cut.vert (S.inC i)
public def HighPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.High d) ∧
    ∀ d, M.vert d = M.vert x → CA.High d → CA.disc.vert d = CA.disc.vert x
public def LowPart (x : D) : Prop :=
  (∀ d, CA.disc.vert d = CA.disc.vert x → CA.Low d) ∧
    ∀ d, M.vert d = M.vert x → CA.Low d → CA.disc.vert d = CA.disc.vert x
public def MixedPart (x : D) : Prop :=
  ∀ d, CA.disc.vert d = CA.disc.vert x → ¬ CA.High d ∧ ¬ CA.Low d
end CylArc
end GNW.CMap
end

-- === MOD 63: GNW.TorusCylDiscBasic ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
private lemma bool_ne_not_m63 (b : Bool) : b ≠ !b := by cases b <;> decide
namespace VFCurve
lemma hOut_ne_hIn (hS : S.IsSimple) : S.hOut ≠ S.hIn :=
  fun h => VFCurve.cut_cornerFace_inC_ne_outC hS 0 0 h.symm
lemma holeC_true (p : Fin (n + 1)) (t : ℕ) : S.holeC true p t = S.outC (p - (t : Fin (n + 1))) := rfl
lemma holeC_false (p : Fin (n + 1)) (t : ℕ) :
    S.holeC false p t = S.inC (p + 1 + (t : Fin (n + 1))) := rfl
lemma hole_true_eq_hOut : S.hole true = S.hOut := rfl
lemma hole_false_eq_hIn : S.hole false = S.hIn := rfl
lemma hole_injective (hS : S.IsSimple) {o o' : Bool} (h : S.hole o = S.hole o') : o = o' := by
  cases o <;> cases o'
  · rfl
  · rw [hole_false_eq_hIn, hole_true_eq_hOut] at h
    exact absurd h.symm (hOut_ne_hIn hS)
  · rw [hole_true_eq_hOut, hole_false_eq_hIn] at h
    exact absurd h (hOut_ne_hIn hS)
  · rfl
lemma cut_cornerFace_inC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.hole false := by
  rw [hole_false_eq_hIn]
  exact VFCurve.cut_cornerFace_inC hS i 0
lemma cut_cornerFace_outC_eq_hole (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.hole true := by
  rw [hole_true_eq_hOut]
  exact VFCurve.cut_cornerFace_outC hS i 0
lemma cornerFace_inC_eq_face_pred (i : Fin (n + 1)) : M.cornerFace (S.inC i) = S.face (i - 1) :=
  (M.cornerFace_eq _).trans (S.face_α_inC i)
lemma cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)
lemma false_of_pair_cut_vert (hS : S.IsSimple) {i : Fin (n + 1)} {y z : D}
    (hy : y = S.inC i ∨ y = S.outC i) (hz : z = S.inC i ∨ z = S.outC i) (hne : y ≠ z)
    (hv : S.cut.vert y = S.cut.vert z) : False := by
  have h := cut_vert_inC_ne_outC hS i
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact hne rfl
  · exact h hv
  · exact h hv.symm
  · exact hne rfl
lemma exists_face_of_cut_cornerFace_hole {x : D} {o : Bool} (h : S.cut.cornerFace x = S.hole o) :
    ∃ p, M.cornerFace x = S.face p := by
  by_contra hno
  push_neg at hno
  have hz : ∀ i, M.face (M.α x) ≠ S.face i := fun i hi => hno i ((M.cornerFace_eq x).trans hi)
  have h2 := VFCurve.cut_face_ne_new_of_not_mem (S := S) hz
  have e : S.cut.face (M.α x) = S.cut.cornerFace x := (S.cut.cornerFace_eq x).symm
  rw [e, h] at h2
  cases o
  · rw [hole_false_eq_hIn] at h2
    exact h2.1 rfl
  · rw [hole_true_eq_hOut] at h2
    exact h2.2 rfl
lemma holeC_mem_S (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    ∃ j, S.holeC o p t = S.inC j ∨ S.holeC o p t = S.outC j := by
  cases o
  · exact ⟨_, Or.inl (holeC_false p t)⟩
  · exact ⟨_, Or.inr (holeC_true p t)⟩
lemma holeC_inj (hS : S.IsSimple) {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (ht : t ≤ n) (ht' : t' ≤ n)
    (h : S.holeC o p t = S.holeC o p t') : t = t' := by
  cases o
  · simp only [holeC_false] at h
    have h1 := (add_right_inj (p + 1)).1 (VFCurve.inC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1
  · simp only [holeC_true] at h
    have h1 := sub_right_inj.1 (VFCurve.outC_injective hS h)
    exact natCast_inj_of_lt (by omega) (by omega) h1
lemma holeC_ne (hS : S.IsSimple) {o o' : Bool} (ho : o ≠ o') (p p' : Fin (n + 1)) (t t' : ℕ) :
    S.holeC o p t ≠ S.holeC o' p' t' := by
  cases o <;> cases o'
  · exact absurd rfl ho
  · rw [holeC_false, holeC_true]
    exact VFCurve.inC_ne_outC hS _ _
  · rw [holeC_true, holeC_false]
    exact (VFCurve.inC_ne_outC hS _ _).symm
  · exact absurd rfl ho
lemma exists_holeC (o : Bool) (p i : Fin (n + 1)) :
    ∃ t ≤ n, S.holeC o p t = if o then S.outC i else S.inC i := by
  cases o
  · refine ⟨(i - p - 1).val, Nat.lt_succ_iff.1 (i - p - 1).isLt, ?_⟩
    rw [holeC_false, Fin.cast_val_eq_self]
    exact congrArg S.inC (by abel)
  · refine ⟨(p - i).val, Nat.lt_succ_iff.1 (p - i).isLt, ?_⟩
    rw [holeC_true, Fin.cast_val_eq_self, sub_sub_cancel]
    rfl
lemma cut_cornerFace_holeC (hS : S.IsSimple) (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.cut.cornerFace (S.holeC o p t) = S.hole o := by
  cases o
  · rw [holeC_false]
    exact cut_cornerFace_inC_eq_hole hS _
  · rw [holeC_true]
    exact cut_cornerFace_outC_eq_hole hS _
lemma holeC_mod (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p (t + (n + 1)) = S.holeC o p t := by
  have h : ((t + (n + 1) : ℕ) : Fin (n + 1)) = (t : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mod_right])
  simp only [holeC, h]
end VFCurve
namespace CylArc
variable (CA : CylArc S)
lemma eS_le : CA.eS ≤ 1 := by
  unfold eS; split_ifs <;> omega
lemma eE_le : CA.eE ≤ 1 := by
  unfold eE; split_ifs <;> omega
lemma exists_of_eS_eq_one (h : CA.eS = 1) :
    ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  by_contra hc
  unfold eS at h
  split_ifs at h
  all_goals first | omega | contradiction
lemma eS_eq_one_of (h : ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i) : CA.eS = 1 := by
  unfold eS
  split_ifs
  all_goals rfl
lemma not_exists_of_eS_eq_zero (h : CA.eS = 0) :
    ¬ ∃ i, CA.arc.inC 0 = S.inC i ∨ CA.arc.inC 0 = S.outC i := by
  intro hc
  unfold eS at h
  split_ifs at h
lemma exists_of_eE_eq_one (h : CA.eE = 1) :
    ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  by_contra hc
  unfold eE at h
  split_ifs at h
lemma eE_eq_one_of
    (h : ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i) :
    CA.eE = 1 := by
  unfold eE
  split_ifs
  all_goals rfl
lemma not_exists_of_eE_eq_zero (h : CA.eE = 0) :
    ¬ ∃ i, CA.arc.outC (Fin.last CA.m) = S.inC i ∨ CA.arc.outC (Fin.last CA.m) = S.outC i := by
  intro hc
  unfold eE at h
  split_ifs at h
lemma zero_eq_last_of_m (hm : CA.m = 0) : (0 : Fin (CA.m + 1)) = Fin.last CA.m :=
  Fin.ext (by simp [hm])
lemma bL_eq_hole (hS : S.IsSimple) : CA.bL = S.hole CA.oL := by
  rcases CA.holes with ⟨h1, -⟩ | ⟨h1, -⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, VFCurve.hole_true_eq_hOut]
    exact h1
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, VFCurve.hole_false_eq_hIn]
    exact h1
lemma bR_eq_hole (hS : S.IsSimple) : CA.bR = S.hole (!CA.oL) := by
  rcases CA.holes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ho : CA.oL = true := by simp [oL, h1]
    rw [ho, Bool.not_true, VFCurve.hole_false_eq_hIn]
    exact h2
  · have ho : CA.oL = false := by simp [oL, h1, (VFCurve.hOut_ne_hIn hS).symm]
    rw [ho, Bool.not_false, VFCurve.hole_true_eq_hOut]
    exact h2
lemma oL_eq_of_bL (hS : S.IsSimple) {o : Bool} (h : CA.bL = S.hole o) : CA.oL = o :=
  VFCurve.hole_injective hS ((CA.bL_eq_hole hS).symm.trans h)
lemma oL_eq_of_bR (hS : S.IsSimple) {o : Bool} (h : CA.bR = S.hole o) : CA.oL = !o := by
  have := VFCurve.hole_injective hS ((CA.bR_eq_hole hS).symm.trans h)
  rw [← this, Bool.not_not]
lemma cornerFace_inC_zero (hS : S.IsSimple) : M.cornerFace (CA.arc.inC 0) = S.face CA.pL := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.start.trans (CA.bL_eq_hole hS))
  unfold pL
  split_ifs
  all_goals exact Classical.choose_spec h
lemma cornerFace_outC_last (hS : S.IsSimple) :
    M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face CA.pR := by
  have h := VFCurve.exists_face_of_cut_cornerFace_hole (CA.arc.stop.trans (CA.bR_eq_hole hS))
  unfold pR
  split_ifs
  all_goals exact Classical.choose_spec h
lemma inC_zero_eq_holeC (hS : S.IsSimple) (h : CA.eS = 1) : CA.arc.inC 0 = S.holeC CA.oL CA.pL 0 := by
  have hp := CA.cornerFace_inC_zero hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eS_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.inC 0) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bL hS (CA.arc.start.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pL := hp
    rw [ho, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp
lemma outC_last_eq_holeC (hS : S.IsSimple) (h : CA.eE = 1) :
    CA.arc.outC (Fin.last CA.m) = S.holeC (!CA.oL) CA.pR 0 := by
  have hp := CA.cornerFace_outC_last hS
  obtain ⟨i, hi | hi⟩ := CA.exists_of_eE_eq_one h
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole false := by
      rw [hi]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i
    have ho : CA.oL = true := CA.oL_eq_of_bR hS (o := false) (CA.arc.stop.symm.trans hb)
    rw [hi, VFCurve.cornerFace_inC_eq_face_pred] at hp
    rw [ho, Bool.not_true, VFCurve.holeC_false, hi, ← hS.2 hp]
    simp
  · have hb : S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole true := by
      rw [hi]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i
    have ho : CA.oL = false := CA.oL_eq_of_bR hS (o := true) (CA.arc.stop.symm.trans hb)
    rw [hi] at hp
    have hp' : S.face i = S.face CA.pR := hp
    rw [ho, Bool.not_false, VFCurve.holeC_true, hi, ← hS.2 hp']
    simp
lemma inC_zero_not_S (h : CA.eS = 0) (i : Fin (n + 1)) :
    CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i := by
  have hc := CA.not_exists_of_eS_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩
lemma outC_last_not_S (h : CA.eE = 0) (i : Fin (n + 1)) :
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i := by
  have hc := CA.not_exists_of_eE_eq_zero h
  exact ⟨fun h1 => hc ⟨i, Or.inl h1⟩, fun h1 => hc ⟨i, Or.inr h1⟩⟩
lemma arc_eq_S (hS : S.IsSimple) {k : Fin (CA.m + 1)} {i : Fin (n + 1)} {x : D}
    (hx : x = CA.arc.inC k ∨ x = CA.arc.outC k) (hxS : x = S.inC i ∨ x = S.outC i) :
    (x = CA.arc.inC 0 ∧ CA.eS = 1) ∨ (x = CA.arc.outC (Fin.last CA.m) ∧ CA.eE = 1) := by
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hxv : M.vert x = S.vertex i := by
    rcases hxS with rfl | rfl
    · rfl
    · exact VFCurve.vert_outC S i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := by
    rcases hx with rfl | rfl
    · exact hxv
    · exact (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).trans hxv
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, hxS⟩⟩
    · by_cases hm : CA.m = 0
      · have hl := CA.zero_eq_last_of_m hm
        rw [hl] at hxS
        exact Or.inr ⟨by rw [hl], CA.eE_eq_one_of ⟨i, hxS⟩⟩
      · exfalso
        rcases CA.start i hkv with h1 | h1 | h1
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inl h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact VFCurve.false_of_pair_cut_vert hS (Or.inr h1) hxS (CA.arc.ne 0) (hZv 0)
        · exact hm h1.1
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    have hm : CA.m ≠ 0 := fun h => hk0 (by simp [h])
    rcases hx with rfl | rfl
    · exfalso
      rcases CA.stop i hkv' with h1 | h1 | h1
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inl h1) (CA.arc.ne _) (hZv _)
      · exact VFCurve.false_of_pair_cut_vert hS hxS (Or.inr h1) (CA.arc.ne _) (hZv _)
      · exact hm h1.1
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, hxS⟩⟩
lemma holeC_L_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC CA.oL CA.pL t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) CA.oL CA.pL t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega
  · rw [CA.outC_last_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not_m63 _) _ _ _ _ he
lemma holeC_R_not_arc (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    ¬ CA.IsArcC (S.holeC (!CA.oL) CA.pR t) := by
  rintro ⟨k, hk⟩
  obtain ⟨i, hi⟩ := VFCurve.holeC_mem_S (S := S) (!CA.oL) CA.pR t
  rcases CA.arc_eq_S hS hk hi with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [CA.inC_zero_eq_holeC hS hs] at he
    exact VFCurve.holeC_ne hS (bool_ne_not_m63 _).symm _ _ _ _ he
  · rw [CA.outC_last_eq_holeC hS hs] at he
    have := VFCurve.holeC_inj hS h2 (Nat.zero_le n) he
    omega
lemma disc_σ_inC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.inC k) = S.cut.σ (CA.arc.outC k) :=
  VFArc.cut_σ_inC CA.simple k
lemma disc_σ_outC (k : Fin (CA.m + 1)) : CA.disc.σ (CA.arc.outC k) = S.cut.σ (CA.arc.inC k) :=
  VFArc.cut_σ_outC CA.simple k
lemma disc_σ_of_not_arc {x : D} (hx : ¬ CA.IsArcC x) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (A := CA.arc) fun k => ⟨fun h => hx ⟨k, Or.inl h⟩, fun h => hx ⟨k, Or.inr h⟩⟩
lemma disc_φ_of_not_cut {z : D} (hz : ¬ CA.IsCutC (M.α z)) : CA.disc.φ z = M.φ z := by
  have h1 : ¬ CA.IsArcC (M.α z) := fun h => hz (Or.inr h)
  have h2 : ∀ i, M.α z ≠ S.inC i ∧ M.α z ≠ S.outC i := fun i =>
    ⟨fun h => hz (Or.inl ⟨i, Or.inl h⟩), fun h => hz (Or.inl ⟨i, Or.inr h⟩)⟩
  show CA.disc.σ (M.α z) = M.σ (M.α z)
  rw [CA.disc_σ_of_not_arc h1, VFCurve.cut_σ_of_ne h2]
lemma disc_pow_eq_of_not_cut {d : D} {t : ℕ} (H : ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := fun j hj =>
  pow_apply_eq_of_agree M.φ CA.disc.φ d j (fun k hk => CA.disc_φ_of_not_cut (H k (by omega)))
lemma disc_pow_eq_of_not_cut' {d : D} {t : ℕ}
    (H : ∀ k < t, ¬ CA.IsCutC (M.α ((CA.disc.φ ^ k) d))) :
    ∀ j ≤ t, (CA.disc.φ ^ j) d = (M.φ ^ j) d := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have e := ih (by omega)
    have hc : ¬ CA.IsCutC (M.α ((M.φ ^ j) d)) := by
      rw [← e]; exact H j (by omega)
    rw [pow_succ', Perm.mul_apply, e, CA.disc_φ_of_not_cut hc, pow_succ', Perm.mul_apply]
lemma walkTo_iff (d y : D) : CA.WalkTo d y ↔
    ∃ t : ℕ, (M.φ ^ t) d = M.α y ∧ ∀ k < t, ¬ CA.IsCutC (M.α ((M.φ ^ k) d)) := by
  constructor
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut' H
    refine ⟨t, by rw [← E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [← E k hk.le]
    exact H k hk
  · rintro ⟨t, ht, H⟩
    have E := CA.disc_pow_eq_of_not_cut H
    refine ⟨t, by rw [E t le_rfl]; exact ht, fun k hk => ?_⟩
    rw [E k hk.le]
    exact H k hk
lemma onFace_of_hole {z : D} (h : S.cut.face z = S.hOut ∨ S.cut.face z = S.hIn) :
    CA.arc.OnFace z := by
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rcases h with h | h
  · exact Or.inl (h.trans hL.symm)
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inr (Or.inl (h.trans hR.symm))
  · exact Or.inl (h.trans hL.symm)
lemma disc_cornerFace_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) :
    CA.disc.cornerFace x = CA.disc.cornerFace (CA.arc.inC 0) := by
  rw [CA.disc.cornerFace_eq x]
  apply (VFArc.cut_face_eq_bnd_iff CA.simple _).2
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact CA.onFace_of_hole (Or.inr ((S.cut.cornerFace_eq (S.inC i)).symm.trans
      (VFCurve.cut_cornerFace_inC hS i 0)))
  · exact CA.onFace_of_hole (Or.inl ((S.cut.cornerFace_eq (S.outC i)).symm.trans
      (VFCurve.cut_cornerFace_outC hS i 0)))
  · exact VFArc.onFace_α_inC (A := CA.arc) k
  · exact VFArc.onFace_α_outC (A := CA.arc) k
lemma split_of_cut (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : CA.Split x := by
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨i, VFCurve.vert_outC S i⟩
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inr ⟨k, CA.arc.vert_outC k⟩
lemma disc_face_of_ne (hS : S.IsSimple) {z : D}
    (hz : CA.disc.face z ≠ CA.disc.cornerFace (CA.arc.inC 0)) (w : D) :
    CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z := by
  have h1 : ¬ CA.arc.OnFace z := fun h => hz ((VFArc.cut_face_eq_bnd_iff CA.simple z).2 h)
  have h2 : ∀ i, M.face z ≠ S.face i := by
    intro i hi
    apply h1
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact CA.onFace_of_hole (Or.inr h)
    · exact CA.onFace_of_hole (Or.inl h)
  rw [eq_comm (a := CA.disc.face w), VFArc.cut_face_eq_iff_of_not_onFace CA.simple h1 w,
    VFCurve.cut_face_eq_iff_of_not_mem h2 w, eq_comm]
lemma UO_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UO k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = true) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = false) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq hi).trans (VFCurve.vert_outC S i)
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exfalso
      rw [h1] at hi
      exact hio hi
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bL hS (o := true)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inr h1⟩, CA.oL_eq_of_bR hS (o := true)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_outC_eq_hole hS i))⟩
    · exact (hk0 (by simp [hm])).elim
lemma UI_cases (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h : CA.UI k) :
    (k = 0 ∧ CA.eS = 1 ∧ CA.oL = false) ∨ (k = Fin.last CA.m ∧ CA.eE = 1 ∧ CA.oL = true) := by
  obtain ⟨i, hi⟩ := h
  have hZv : ∀ j, S.cut.vert (CA.arc.inC j) = S.cut.vert (CA.arc.outC j) :=
    fun j => (CA.arc.vert_outC j).symm
  have hio := VFCurve.cut_vert_inC_ne_outC hS i
  have hkv : M.vert (CA.arc.inC k) = S.vertex i := VFCurve.vert_eq_of_cut_vert_eq hi
  have hkv' : M.vert (CA.arc.outC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (hZv k)).symm.trans hkv
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext (by simp [hk0])
    subst hk
    rcases CA.start i hkv with h1 | h1 | ⟨hm, h1 | h1⟩
    · exact Or.inl ⟨rfl, CA.eS_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bL hS (o := false)
        (CA.arc.start.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [h1] at hi
      exact hio hi.symm
    · have hl := CA.zero_eq_last_of_m hm
      exact Or.inr ⟨hl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      have hl := CA.zero_eq_last_of_m hm
      apply hio
      rw [← h1, ← hZv, ← hl]
      exact hi.symm
  · have hkm : k.val = CA.m := by
      by_contra hc
      exact CA.inner k (by omega) (by have := k.isLt; omega) i hkv
    have hk : k = Fin.last CA.m := Fin.ext hkm
    subst hk
    rcases CA.stop i hkv' with h1 | h1 | ⟨hm, -⟩
    · exact Or.inr ⟨rfl, CA.eE_eq_one_of ⟨i, Or.inl h1⟩, CA.oL_eq_of_bR hS (o := false)
        (CA.arc.stop.symm.trans (by rw [h1]; exact VFCurve.cut_cornerFace_inC_eq_hole hS i))⟩
    · exfalso
      rw [hZv, h1] at hi
      exact hio hi.symm
    · exact (hk0 (by simp [hm])).elim
lemma UO_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = true) : CA.UO 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_true] at h
  exact ⟨_, congrArg S.cut.vert h⟩
lemma UI_zero (hS : S.IsSimple) (h1 : CA.eS = 1) (h2 : CA.oL = false) : CA.UI 0 := by
  have h := CA.inC_zero_eq_holeC hS h1
  rw [h2, VFCurve.holeC_false] at h
  exact ⟨_, congrArg S.cut.vert h⟩
lemma UO_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = false) : CA.UO (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_false, VFCurve.holeC_true] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩
lemma UI_last (hS : S.IsSimple) (h1 : CA.eE = 1) (h2 : CA.oL = true) : CA.UI (Fin.last CA.m) := by
  have h := CA.outC_last_eq_holeC hS h1
  rw [h2, Bool.not_true, VFCurve.holeC_false] at h
  exact ⟨_, (CA.arc.vert_outC _).symm.trans (congrArg S.cut.vert h)⟩
end CylArc
end GNW.CMap
end

-- === MOD 64: GNW.TorusCylDiscVert ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
section SectorOf
variable (N : CMap D)
private lemma dv_mem_sectorOf {c e x : D} :
    x ∈ N.sectorOf c e ↔ ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = x ∧
      ∀ j' : ℕ, 0 < j' → j' < j → (N.σ ^ j') c ≠ e := by
  simp only [sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]
private lemma dv_vert_of_mem_sectorOf {c e x : D} (hx : x ∈ N.sectorOf c e) :
    N.vert x = N.vert c := by
  obtain ⟨j, -, rfl, -⟩ := (dv_mem_sectorOf N).1 hx
  exact (N.vert_eq_iff _ _).2 (sameCycle_pow_apply N.σ c j).symm
private lemma dv_self_mem_sectorOf {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    e ∈ N.sectorOf c e := by
  classical
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e := by
    obtain ⟨j, hj⟩ := sameCycle_iff_nat.1 h
    refine ⟨j, Nat.pos_of_ne_zero fun h0 => hne ?_, hj⟩
    rw [← hj, h0, pow_zero, Perm.one_apply]
  exact (dv_mem_sectorOf N).2 ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj0 hj' hje => Nat.find_min hex hj' ⟨hj0, hje⟩⟩
private lemma dv_not_mem_sectorOf_left {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) :
    c ∉ N.sectorOf c e := by
  intro hc
  obtain ⟨j, hj0, hjc, hmin⟩ := (dv_mem_sectorOf N).1 hc
  obtain ⟨p, hp⟩ := sameCycle_iff_nat.1 h
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show j * (q + 1) = j * q + j by ring, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (p % j)) c = e := by
    rw [← hp]
    calc (N.σ ^ (p % j)) c = (N.σ ^ (p % j)) ((N.σ ^ (j * (p / j))) c) := by rw [hper]
      _ = (N.σ ^ p) c := by rw [← Perm.mul_apply, ← pow_add, Nat.mod_add_div]
  have hpos : 0 < p % j := by
    refine Nat.pos_of_ne_zero fun h0 => hne ?_
    rw [← hmod, h0, pow_zero, Perm.one_apply]
  exact hmin (p % j) hpos (Nat.mod_lt _ hj0) hmod
private lemma dv_sameCycle_iff {g : Perm D} {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hge : g e = N.σ c) (hg : ∀ x ∈ N.sectorOf c e, x ≠ e → g x = N.σ x) (z : D) :
    g.SameCycle z e ↔ z ∈ N.sectorOf c e := by
  constructor
  · intro hz
    obtain ⟨k, rfl⟩ := sameCycle_iff_nat.1 hz.symm
    clear hz
    induction k with
    | zero => simpa using dv_self_mem_sectorOf N hne h
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hxe : (g ^ k) e = e
      · rw [hxe, hge]
        exact (dv_mem_sectorOf N).2 ⟨1, one_pos, by rw [pow_one],
          fun j' h1 h2 => absurd h2 (by omega)⟩
      · rw [hg _ ih hxe]
        obtain ⟨j, hj0, hjx, hmin⟩ := (dv_mem_sectorOf N).1 ih
        refine (dv_mem_sectorOf N).2 ⟨j + 1, Nat.succ_pos j, ?_, fun j' h1 h2 => ?_⟩
        · rw [pow_succ', Perm.mul_apply, hjx]
        · rcases Nat.lt_or_ge j' j with hlt | hge'
          · exact hmin j' h1 hlt
          · rw [show j' = j by omega, hjx]
            exact hxe
  · intro hz
    obtain ⟨j, hj0, rfl, hmin⟩ := (dv_mem_sectorOf N).1 hz
    have key : ∀ t, 1 ≤ t → t ≤ j → (g ^ t) e = (N.σ ^ t) c := by
      intro t ht1 htj
      induction t with
      | zero => omega
      | succ t ih =>
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simpa using hge
        · rw [pow_succ', Perm.mul_apply, ih ht0 (by omega), pow_succ' N.σ t, Perm.mul_apply]
          exact hg _ ((dv_mem_sectorOf N).2 ⟨t, ht0, rfl, fun j' h1 h2 => hmin j' h1 (by omega)⟩)
            (hmin t ht0 (by omega))
    exact (sameCycle_iff_nat.2 ⟨j, key j hj0 le_rfl⟩).symm
private lemma dv_mul_swap_sameCycle_iff {c e : D} (hne : c ≠ e) (h : N.σ.SameCycle c e) (z : D) :
    (N.σ * swap c e).SameCycle z e ↔ z ∈ N.sectorOf c e := by
  refine dv_sameCycle_iff N hne h ?_ (fun x hx hxe => ?_) z
  · rw [Perm.mul_apply, swap_apply_right]
  · have hxc : x ≠ c := by
      rintro rfl
      exact dv_not_mem_sectorOf_left N hne h hx
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxc hxe]
private lemma dv_mem_sectorOf_or {c e z : D} (hne : c ≠ e) (h : N.σ.SameCycle c e)
    (hz : N.σ.SameCycle z c) : z ∈ N.sectorOf c e ∨ z ∈ N.sectorOf e c := by
  rcases sameCycle_mul_swap_or hne h hz with h1 | h1
  · right
    rw [swap_comm] at h1
    exact (dv_mul_swap_sameCycle_iff N hne.symm h.symm z).1 h1
  · left
    exact (dv_mul_swap_sameCycle_iff N hne h z).1 h1
end SectorOf
private lemma dv_M_vert_S (i : Fin (n + 1)) {x : D} (hx : x = S.inC i ∨ x = S.outC i) :
    M.vert x = S.vertex i := by
  rcases hx with rfl | rfl
  · rfl
  · exact VFCurve.vert_outC S i
private lemma dv_cut_vert_inC_ne_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.vert (S.inC i) ≠ S.cut.vert (S.outC i) := fun h =>
  VFCurve.inC_not_mem_sector (S := S) i ((VFCurve.cut_vert_eq_outC_iff hS i _).1 h)
private lemma dv_S_corner_eq (hS : S.IsSimple) {i : Fin (n + 1)} {x y : D}
    (hx : x = S.inC i ∨ x = S.outC i) (hy : y = S.inC i ∨ y = S.outC i)
    (h : S.cut.vert x = S.cut.vert y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd h (dv_cut_vert_inC_ne_outC hS i)
  · exact absurd h.symm (dv_cut_vert_inC_ne_outC hS i)
  · rfl
namespace CylArc
variable (CA : CylArc S)
private lemma dv_arc_vert {x : D} {k : Fin (CA.m + 1)}
    (hk : x = CA.arc.inC k ∨ x = CA.arc.outC k) : S.cut.vert x = CA.arc.vertex k := by
  rcases hk with rfl | rfl
  · rfl
  · exact CA.arc.vert_outC k
private lemma dv_M_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) (CA.arc.vert_outC k)
private lemma dv_cut_vert_of_disc {y y' : D} (h : CA.disc.vert y = CA.disc.vert y') :
    S.cut.vert y = S.cut.vert y' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h
private lemma dv_not_arc {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) :
    ∀ k', x ≠ CA.arc.inC k' ∧ x ≠ CA.arc.outC k' := by
  intro k'
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · subst h
    have : k' = k := CA.simple.1 (show CA.arc.vertex k' = CA.arc.vertex k from hx)
    rw [this]
  · subst h
    rw [CA.arc.vert_outC] at hx
    have : k' = k := CA.simple.1 hx
    rw [this]
private lemma dv_disc_σ_eq {k : Fin (CA.m + 1)} {x : D} (hx : S.cut.vert x = CA.arc.vertex k)
    (h1 : x ≠ CA.arc.inC k) (h2 : x ≠ CA.arc.outC k) : CA.disc.σ x = S.cut.σ x :=
  VFArc.cut_σ_of_ne (dv_not_arc CA hx h1 h2)
private lemma dv_outC_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.outC k) = CA.arc.vertex k') : CA.arc.outC k ∈ CA.sector k' := by
  have : k = k' := CA.simple.1 ((CA.arc.vert_outC k).symm.trans h)
  rw [← this]
  exact dv_self_mem_sectorOf S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
private lemma dv_inC_not_mem_sector {k k' : Fin (CA.m + 1)}
    (h : S.cut.vert (CA.arc.inC k) = CA.arc.vertex k') : CA.arc.inC k ∉ CA.sector k' := by
  have : k = k' := CA.simple.1 (show CA.arc.vertex k = CA.arc.vertex k' from h)
  rw [← this]
  exact dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
private lemma dv_S_corner_arc (hS : S.IsSimple) {i : Fin (n + 1)} {k : Fin (CA.m + 1)} {x : D}
    (hxS : x = S.inC i ∨ x = S.outC i) (hxk : S.cut.vert x = CA.arc.vertex k) : CA.IsArcC x := by
  have hMv : M.vert (CA.arc.inC k) = S.vertex i :=
    (VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hxk).symm.trans
      (dv_M_vert_S i hxS)
  have hk : k.val = 0 ∨ k.val = CA.m := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    exact CA.inner k (Nat.pos_of_ne_zero hc1) (by have := k.isLt; omega) i hMv
  rcases hk with hk | hk
  · have hk0 : k = 0 := Fin.ext (by simp [hk])
    subst hk0
    rcases CA.start i hMv with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) hxk)⟩
    · exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) hxk)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex 0 = S.cut.vert (CA.arc.outC (Fin.last CA.m)) := by
        rw [CA.arc.vert_outC, hl]
      exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
  · have hkl : k = Fin.last CA.m := Fin.ext (by simp [hk])
    subst hkl
    have hMv' : M.vert (CA.arc.outC (Fin.last CA.m)) = S.vertex i :=
      (dv_M_vert_outC CA _).trans hMv
    have e0 : S.cut.vert x = S.cut.vert (CA.arc.outC (Fin.last CA.m)) :=
      hxk.trans (CA.arc.vert_outC _).symm
    rcases CA.stop i hMv' with h1 | h1 | ⟨hm0, h1 | h1⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inl h1) e0)⟩
    · exact ⟨Fin.last CA.m, Or.inr (dv_S_corner_eq hS hxS (Or.inr h1) e0)⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inl h1) (hxk.trans e))⟩
    · have hl : Fin.last CA.m = 0 := Fin.ext (by simp [hm0])
      have e : CA.arc.vertex (Fin.last CA.m) = CA.arc.vertex 0 := by rw [hl]
      exact ⟨0, Or.inl (dv_S_corner_eq hS hxS (Or.inr h1) (hxk.trans e))⟩
theorem disc_vert_eq_outC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.outC k) ↔ d ∈ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  rw [CMap.vert_eq_iff]
  refine dv_sameCycle_iff S.cut hne hsc (CA.disc_σ_outC k) (fun x hx hxe => ?_) d
  refine dv_disc_σ_eq CA (k := k) (dv_vert_of_mem_sectorOf S.cut hx) (fun h => ?_) hxe
  rw [h] at hx
  exact dv_not_mem_sectorOf_left S.cut hne hsc hx
theorem disc_vert_eq_inC_iff (hS : S.IsSimple) (k : Fin (CA.m + 1)) (d : D) :
    CA.disc.vert d = CA.disc.vert (CA.arc.inC k) ↔
      S.cut.vert d = CA.arc.vertex k ∧ d ∉ CA.sector k := by
  have hne := CA.arc.ne k
  have hsc := CA.arc.same_vertex k
  have key : ∀ z, CA.disc.vert z = CA.disc.vert (CA.arc.inC k) ↔
      z ∈ S.cut.sectorOf (CA.arc.outC k) (CA.arc.inC k) := by
    intro z
    rw [CMap.vert_eq_iff]
    refine dv_sameCycle_iff S.cut hne.symm hsc.symm (CA.disc_σ_inC k) (fun x hx hxc => ?_) z
    refine dv_disc_σ_eq CA (k := k)
      ((dv_vert_of_mem_sectorOf S.cut hx).trans (CA.arc.vert_outC k)) hxc (fun h => ?_)
    rw [h] at hx
    exact dv_not_mem_sectorOf_left S.cut hne.symm hsc.symm hx
  rw [key]
  constructor
  · intro hz
    refine ⟨(dv_vert_of_mem_sectorOf S.cut hz).trans (CA.arc.vert_outC k), fun hs => ?_⟩
    have h1 := (CA.disc_vert_eq_outC_iff hS k d).2 hs
    have h2 := (key d).2 hz
    have h3 : CA.arc.inC k ∈ CA.sector k := (CA.disc_vert_eq_outC_iff hS k _).1 (h2.symm.trans h1)
    exact dv_not_mem_sectorOf_left S.cut hne hsc h3
  · rintro ⟨hz, hs⟩
    rcases dv_mem_sectorOf_or S.cut hne hsc ((S.cut.vert_eq_iff d (CA.arc.inC k)).1 hz) with h | h
    · exact absurd h hs
    · exact h
theorem disc_vert_eq_iff_of_not (hS : S.IsSimple) {d : D} (hd : ∀ k, S.cut.vert d ≠ CA.arc.vertex k)
    (d' : D) : CA.disc.vert d = CA.disc.vert d' ↔ S.cut.vert d = S.cut.vert d' := by
  rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
  refine sameCycle_iff_of_agree (f := S.cut.σ) (g := CA.disc.σ) (fun w hw => ?_) d'
  have hwv : S.cut.vert w = S.cut.vert d := ((S.cut.vert_eq_iff _ _).2 hw).symm
  refine VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨fun hk => hd k ?_, fun hk => hd k ?_⟩)
  · rw [← hwv, hk]; rfl
  · rw [← hwv, hk]; exact (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k).symm
private lemma dv_arc_inj (hS : S.IsSimple) {y y' : D} (hy : CA.IsArcC y) (hy' : CA.IsArcC y')
    (h : CA.disc.vert y = CA.disc.vert y') : y = y' := by
  obtain ⟨k, hk⟩ := hy
  obtain ⟨k', hk'⟩ := hy'
  have hZ : S.cut.vert y = S.cut.vert y' := dv_cut_vert_of_disc CA h
  have hkk : k = k' := CA.simple.1 ((dv_arc_vert CA hk).symm.trans (hZ.trans (dv_arc_vert CA hk')))
  rw [← hkk] at hk'
  have hns : CA.arc.inC k ∉ CA.sector k :=
    dv_not_mem_sectorOf_left S.cut (CA.arc.ne k) (CA.arc.same_vertex k)
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · rfl
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h) hns
  · exact absurd ((CA.disc_vert_eq_outC_iff hS k _).1 h.symm) hns
  · rfl
theorem cut_inj (hS : S.IsSimple) {x x' : D} (hx : CA.IsCutC x) (hx' : CA.IsCutC x')
    (h : CA.disc.vert x = CA.disc.vert x') : x = x' := by
  have hZ := dv_cut_vert_of_disc CA h
  rcases hx with ⟨i, hi⟩ | hxa <;> rcases hx' with ⟨i', hi'⟩ | hxa'
  · have hii : i = i' := hS.1 ((dv_M_vert_S i hi).symm.trans
      ((VFCurve.vert_eq_of_cut_vert_eq hZ).trans (dv_M_vert_S i' hi')))
    subst hii
    exact dv_S_corner_eq hS hi hi' hZ
  · obtain ⟨k', hk'⟩ := hxa'
    exact dv_arc_inj CA hS (dv_S_corner_arc CA hS hi (hZ.trans (dv_arc_vert CA hk')))
      ⟨k', hk'⟩ h
  · obtain ⟨k, hk⟩ := hxa
    exact dv_arc_inj CA hS ⟨k, hk⟩
      (dv_S_corner_arc CA hS hi' (hZ.symm.trans (dv_arc_vert CA hk))) h
  · exact dv_arc_inj CA hS hxa hxa' h
theorem exists_cut_of_split (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ x, CA.IsCutC x ∧ CA.disc.vert d = CA.disc.vert x := by
  by_cases harc : ∃ k, S.cut.vert d = CA.arc.vertex k
  · obtain ⟨k, hk⟩ := harc
    by_cases hs : d ∈ CA.sector k
    · exact ⟨CA.arc.outC k, Or.inr ⟨k, Or.inr rfl⟩, (CA.disc_vert_eq_outC_iff hS k d).2 hs⟩
    · exact ⟨CA.arc.inC k, Or.inr ⟨k, Or.inl rfl⟩, (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hk, hs⟩⟩
  · push_neg at harc
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · by_cases hs : d ∈ S.sector i
      · refine ⟨S.outC i, Or.inl ⟨i, Or.inr rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2 ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hs)
      · refine ⟨S.inC i, Or.inl ⟨i, Or.inl rfl⟩, ?_⟩
        exact (CA.disc_vert_eq_iff_of_not hS harc _).2
          ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hs⟩)
    · exact absurd hk (harc k)
theorem highPart_outC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.outC i)) :
    CA.HighPart (S.outC i) := by
  have hno : ∀ k, S.cut.vert (S.outC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.outC i) (Or.inr rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.outC i) ↔ d ∈ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_outC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 (hd.1 i (hdv.trans (VFCurve.vert_outC S i)))⟩
  have hs := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert hs))
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)
theorem lowPart_inC_S (hS : S.IsSimple) (i : Fin (n + 1)) (hi : ¬ CA.IsArcC (S.inC i)) :
    CA.LowPart (S.inC i) := by
  have hno : ∀ k, S.cut.vert (S.inC i) ≠ CA.arc.vertex k := fun k hk =>
    hi (dv_S_corner_arc CA hS (x := S.inC i) (Or.inl rfl) hk)
  have key : ∀ d, CA.disc.vert d = CA.disc.vert (S.inC i) ↔
      M.vert d = S.vertex i ∧ d ∉ S.sector i := fun d =>
    eq_comm.trans ((CA.disc_vert_eq_iff_of_not hS hno d).trans
      (eq_comm.trans (VFCurve.cut_vert_eq_inC_iff hS i d)))
  refine ⟨fun d hd => ?_, fun d hdv hd => (key d).2 ⟨hdv, hd.1 i hdv⟩⟩
  obtain ⟨hdv, hs⟩ := (key d).1 hd
  refine ⟨fun i' hi' => ?_, fun k hk => ?_⟩
  · have : i' = i := hS.1 (hi'.symm.trans hdv)
    rw [this]
    exact hs
  · exact absurd ((dv_cut_vert_of_disc CA hd).symm.trans hk) (hno k)
theorem highPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UI k) :
    CA.HighPart (CA.arc.outC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
    have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
    refine ⟨fun i hi => ?_, fun k' hk' => ?_⟩
    · by_contra hns
      exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hi, hns⟩)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hMv : M.vert d = M.vert (CA.arc.inC k) := hdv.trans (dv_M_vert_outC CA k)
    have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∈ S.sector i := hd.1 i (hMv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 has).symm
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩⟩).elim
      · push_neg at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hMv.symm).symm
    exact (CA.disc_vert_eq_outC_iff hS k d).2 (hd.2 k hZ)
theorem mixedPart_outC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UI k) :
    CA.MixedPart (CA.arc.outC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  have hs := (CA.disc_vert_eq_outC_iff hS k d).1 hd
  have hZ : S.cut.vert d = CA.arc.vertex k := dv_vert_of_mem_sectorOf S.cut hs
  have h2 := (VFCurve.cut_vert_eq_inC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => h2.2 (hH.1 i h2.1), fun hL => hL.2 k hZ hs⟩
theorem lowPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : ¬ CA.UO k) :
    CA.LowPart (CA.arc.inC k) := by
  refine ⟨fun d hd => ?_, fun d hdv hd => ?_⟩
  · obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
    refine ⟨fun i hi hds => ?_, fun k' hk' => ?_⟩
    · exact hk ⟨i, hZ.symm.trans ((VFCurve.cut_vert_eq_outC_iff hS i d).2 hds)⟩
    · have : k' = k := CA.simple.1 (hk'.symm.trans hZ)
      rw [this]
      exact hs
  · have hZ : S.cut.vert d = CA.arc.vertex k := by
      by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hon
        have hds : d ∉ S.sector i := hd.1 i (hdv.trans hi)
        by_cases has : CA.arc.inC k ∈ S.sector i
        · exact (hk ⟨i, (VFCurve.cut_vert_eq_outC_iff hS i _).2 has⟩).elim
        · exact ((VFCurve.cut_vert_eq_inC_iff hS i d).2 ⟨hdv.trans hi, hds⟩).trans
            ((VFCurve.cut_vert_eq_inC_iff hS i _).2 ⟨hi, has⟩).symm
      · push_neg at hon
        exact ((VFCurve.cut_vert_eq_iff_of_not hon d).2 hdv.symm).symm
    exact (CA.disc_vert_eq_inC_iff hS k d).2 ⟨hZ, hd.2 k hZ⟩
theorem mixedPart_inC (hS : S.IsSimple) (k : Fin (CA.m + 1)) (hk : CA.UO k) :
    CA.MixedPart (CA.arc.inC k) := by
  obtain ⟨i, hi⟩ := hk
  intro d hd
  obtain ⟨hZ, hs⟩ := (CA.disc_vert_eq_inC_iff hS k d).1 hd
  have hds : d ∈ S.sector i := (VFCurve.cut_vert_eq_outC_iff hS i d).1 (hZ.trans hi)
  exact ⟨fun hH => hs (hH.2 k hZ), fun hL => hL.1 i (VFCurve.mem_sector_vert hds) hds⟩
theorem high_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.High d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.outC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have has : CA.arc.outC k ∈ S.sector i :=
        (VFCurve.cut_vert_eq_outC_iff hS i _).1 ((CA.arc.vert_outC k).trans hk.symm)
      refine ⟨CA.arc.outC k, (VFCurve.mem_sector_vert has).trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.mem_sector_vert has))
      rw [this]
      exact has
    · push_neg at ho
      refine ⟨S.outC i, (VFCurve.vert_outC S i).trans hi.symm, fun i' hi' => ?_,
        fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 (hi'.symm.trans (VFCurve.vert_outC S i))
      rw [this]
      exact VFCurve.outC_mem_sector i
  · push_neg at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.outC k, (dv_M_vert_outC CA k).trans hMv.symm, fun i hi => ?_,
        fun k' hk' => dv_outC_mem_sector CA hk'⟩
      exact (hon i ((hMv.trans (dv_M_vert_outC CA k).symm).trans hi)).elim
theorem low_ex (hS : S.IsSimple) {d : D} (hd : CA.Split d) :
    ∃ d', M.vert d' = M.vert d ∧ CA.Low d' := by
  by_cases hon : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hon
    by_cases ho : ∃ k, S.cut.vert (S.inC i) = CA.arc.vertex k
    · obtain ⟨k, hk⟩ := ho
      have h2 := (VFCurve.cut_vert_eq_inC_iff hS i (CA.arc.inC k)).1 hk.symm
      refine ⟨CA.arc.inC k, h2.1.trans hi.symm, fun i' hi' => ?_,
        fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      have : i' = i := hS.1 (hi'.symm.trans h2.1)
      rw [this]
      exact h2.2
    · push_neg at ho
      refine ⟨S.inC i, hi.symm, fun i' hi' => ?_, fun k hk => (ho k hk).elim⟩
      have : i' = i := hS.1 hi'.symm
      rw [this]
      exact VFCurve.inC_not_mem_sector i
  · push_neg at hon
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact (hon i hi).elim
    · have hMv : M.vert d = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) (d' := CA.arc.inC k) hk
      refine ⟨CA.arc.inC k, hMv.symm, fun i hi => ?_, fun k' hk' => dv_inC_not_mem_sector CA hk'⟩
      exact (hon i (hMv.trans hi)).elim
end CylArc
end GNW.CMap
end

-- === MOD 65: GNW.TorusCylDiscCyc ===
section
open Equiv Function
namespace GNW
variable {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α)
public def HitB (z u v : α) : Prop := ∃ n : ℕ, (f ^ n) z = u ∧ ∀ k < n, (f ^ k) z ≠ v
variable {f}
theorem hitB_self (z v : α) : HitB f z z v := ⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
lemma pow_succ_apply_eq_apply (n : ℕ) (z : α) : (f ^ (n + 1)) z = (f ^ n) (f z) := by
  rw [pow_succ, Perm.mul_apply]
lemma pow_mod_apply_of_pow_apply_eq {L : ℕ} {x : α} (hL : (f ^ L) x = x) (t : ℕ) :
    (f ^ (t % L)) x = (f ^ t) x := by
  have h1 : ((f ^ L) ^ (t / L)) x = x := Perm.pow_apply_eq_self_of_apply_eq_self hL _
  have e : (f ^ t) x = (f ^ (t % L)) (((f ^ L) ^ (t / L)) x) := by
    rw [← Perm.mul_apply, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e, h1]
theorem hitB_step {z u v : α} (hu : z ≠ u) (hv : z ≠ v) : HitB f z u v ↔ HitB f (f z) u v := by
  constructor
  · rintro ⟨n, hn, hk⟩
    cases n with
    | zero => exact (hu (by simpa using hn)).elim
    | succ m =>
      refine ⟨m, by rw [← pow_succ_apply_eq_apply]; exact hn, fun k hk' => ?_⟩
      rw [← pow_succ_apply_eq_apply]
      exact hk (k + 1) (by omega)
  · rintro ⟨m, hm, hk⟩
    refine ⟨m + 1, by rw [pow_succ_apply_eq_apply]; exact hm, fun k hk' => ?_⟩
    cases k with
    | zero => simpa using hv
    | succ j =>
      rw [pow_succ_apply_eq_apply]
      exact hk j (by omega)
theorem hitB_trans {z a b c : α} (h1 : HitB f z a b) (h2 : HitB f z b c) : HitB f z a c := by
  obtain ⟨n1, h1a, h1b⟩ := h1
  obtain ⟨n2, h2b, h2c⟩ := h2
  refine ⟨n1, h1a, fun k hk => h2c k ?_⟩
  by_contra hcon
  exact h1b n2 (by omega) h2b
theorem hitB_after {a b : α} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hk⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk' => (hk k hk').1⟩
theorem hitB_total {z a b : α} (h : f.SameCycle z a) : HitB f z a b ∨ HitB f z b a := by
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 h
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f z a b ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exact Or.inr ⟨m, hm, fun k hk => (hmin k hk).1⟩
theorem hitB_antisymm {z a b : α} (hab : a ≠ b) (h : HitB f z a b) : ¬ HitB f z b a := by
  rintro ⟨n2, h2b, h2a⟩
  obtain ⟨n1, h1a, h1b⟩ := h
  rcases lt_trichotomy n1 n2 with hlt | heq | hgt
  · exact h2a n1 hlt h1a
  · subst heq
    exact hab (h1a.symm.trans h2b)
  · exact h1b n2 hgt h2b
theorem hitB_rotate {x y w : α} (hxy : x ≠ y) (hyw : y ≠ w) (hxw : x ≠ w)
    (hy : f.SameCycle x y) (hw : f.SameCycle x w) (h : HitB f (f x) y w) : HitB f (f y) w x := by
  obtain ⟨n, hn, hnw⟩ := h
  have hxy' : (f ^ (n + 1)) x = y := by rw [pow_succ_apply_eq_apply]; exact hn
  have hyw' : f.SameCycle (f y) w := (Perm.SameCycle.refl f y).apply_left.trans (hy.symm.trans hw)
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 hyw'
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f (f y) w x ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exfalso
    have hL : (f ^ ((m + 1) + (n + 1))) x = x := by
      rw [pow_add, Perm.mul_apply, hxy', pow_succ_apply_eq_apply, hm]
    have hnot : ∀ j < (m + 1) + (n + 1), (f ^ j) x ≠ w := by
      intro j hj
      by_cases hj1 : j ≤ n + 1
      · cases j with
        | zero => simpa using hxw
        | succ i =>
          rw [pow_succ_apply_eq_apply]
          by_cases hi : i < n
          · exact hnw i hi
          · have hin : i = n := by omega
            subst hin
            rw [hn]
            exact hyw
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + (n + 1 + 1) := ⟨j - (n + 1 + 1), by omega⟩
        rw [pow_add, Perm.mul_apply, pow_succ' f (n + 1), Perm.mul_apply, hxy']
        exact (hmin k (by omega)).1
    obtain ⟨s, hs⟩ := sameCycle_iff_nat.1 hw
    exact hnot (s % ((m + 1) + (n + 1))) (Nat.mod_lt _ (by omega))
      (by rw [pow_mod_apply_of_pow_apply_eq hL, hs])
theorem firstMark_of_hitB {T : α → Prop} {z u : α} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  have hex : ∃ t : ℕ, (f ^ t) z = u := sameCycle_iff_nat.1 hzu
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨n, hn, hnv⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hn
  exact hnv k (by omega) rfl
end GNW
end

-- === MOD 66: GNW.TorusCylDiscWalk ===
section
open Equiv Function Fin.NatCast
namespace GNW
section WalkAux
variable {β : Type*} [Fintype β] [DecidableEq β] {f : Perm β}
private lemma wk_pow_pow (a b : ℕ) (z : β) : (f ^ a) ((f ^ b) z) = (f ^ (a + b)) z := by
  rw [pow_add, Perm.mul_apply]
private lemma wk_tail {z u v : β} {t : ℕ} (ht : (f ^ t) z = u) (hv : ∀ k < t, (f ^ k) z ≠ v)
    {k : ℕ} (hk : k ≤ t) : HitB f ((f ^ k) z) u v := by
  refine ⟨t - k, ?_, fun j hj => ?_⟩
  · rw [wk_pow_pow, Nat.sub_add_cancel hk, ht]
  · rw [wk_pow_pow]
    exact hv _ (by omega)
private lemma wk_concat {z w u v : β} (h1 : HitB f z w v) (h2 : HitB f w u v) : HitB f z u v := by
  obtain ⟨s, hs, hsv⟩ := h1
  obtain ⟨t, ht, htv⟩ := h2
  refine ⟨t + s, by rw [← wk_pow_pow, hs, ht], fun k hk => ?_⟩
  by_cases hks : k < s
  · exact hsv k hks
  · have e : (f ^ k) z = (f ^ (k - s)) w := by
      rw [← hs, wk_pow_pow, Nat.sub_add_cancel (by omega)]
    rw [e]
    exact htv _ (by omega)
private lemma wk_after {a b : β} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hmin⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk => (hmin k hk).1⟩
private lemma wk_step {z u v : β} (hzu : z ≠ u) (h : HitB f z u v) : HitB f (f z) u v := by
  obtain ⟨t, ht, htv⟩ := h
  cases t with
  | zero => exact absurd ht (by simpa using hzu)
  | succ t =>
    refine ⟨t, ?_, fun k hk => ?_⟩
    · rw [← ht, pow_succ, Perm.mul_apply]
    · have := htv (k + 1) (by omega)
      rwa [pow_succ, Perm.mul_apply] at this
private lemma wk_antisymm {z a b : β} (hab : a ≠ b) (h1 : HitB f z a b) (h2 : HitB f z b a) :
    False := by
  obtain ⟨s, hs, hsb⟩ := h1
  obtain ⟨t, ht, hta⟩ := h2
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact hta s hst hs
  · exact hab (hs.symm.trans ht)
  · exact hsb t hst ht
private lemma wk_side {d u P Q v : β} (h1 : HitB f d u Q) (h2 : HitB f u P Q)
    (hv : ¬ HitB f v P Q) : HitB f d u v := by
  obtain ⟨s, hs, hsQ⟩ := h1
  refine ⟨s, hs, fun k hk heq => hv ?_⟩
  rw [← heq]
  exact wk_concat (wk_tail hs hsQ hk.le) h2
private lemma wk_firstMark {T : β → Prop} {z u : β} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  classical
  have hex : ∃ t : ℕ, (f ^ t) z = u := hzu.exists_nat_pow_eq
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨t', ht', ht'v⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  exact ht'v k (lt_of_lt_of_le hk (Nat.find_min' hex ht')) rfl
private lemma wk_gl1 {T : β → Prop} {P Q : β} (hPQ : f.SameCycle Q P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  refine wk_firstMark (hQ.trans hPQ) (fun v hv hzv hvP => ?_)
  exact wk_side (wk_after hPQ) (hitB_self P Q) (hT v hv (hQ.symm.trans hzv) hvP)
private lemma wk_gl2 {T : β → Prop} {P Q Y : β} (hPQ : P ≠ Q) (hQY : f.SameCycle Q Y)
    (hY : HitB f Y P Q) (hYP : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Q v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Q) = Y ∧ ∀ k < t, ¬ T ((f ^ k) (f Q)) := by
  have hQ : f.SameCycle (f Q) Q := (Perm.SameCycle.refl f Q).apply_left
  have hAfter : HitB f (f Q) Y Q := wk_after hQY
  refine wk_firstMark (hQ.trans hQY) (fun v hv hzv hvY => ?_)
  by_cases hvP : v = P
  · rw [hvP] at hzv ⊢
    have hvQ : f.SameCycle P Q := (hQ.symm.trans hzv).symm
    obtain ⟨s, hs, hsQ⟩ := hAfter
    refine ⟨s, hs, fun k hk heq => ?_⟩
    have h1 : HitB f P Y Q := by rw [← heq]; exact wk_tail hs hsQ hk.le
    exact wk_antisymm hPQ (wk_concat (wk_step (Ne.symm hYP) h1) hY) (wk_after hvQ)
  · exact wk_side hAfter hY (hT v hv (hQ.symm.trans hzv) hvP hvY)
private lemma wk_gl3 {T : β → Prop} {P Q Y : β} (hYP : f.SameCycle Y P)
    (hY : HitB f Y P Q) (hYP' : Y ≠ P)
    (hT : ∀ v, T v → f.SameCycle Y v → v ≠ P → v ≠ Y → ¬ HitB f v P Q) :
    ∃ t : ℕ, (f ^ t) (f Y) = P ∧ ∀ k < t, ¬ T ((f ^ k) (f Y)) := by
  have hY' : f.SameCycle (f Y) Y := (Perm.SameCycle.refl f Y).apply_left
  refine wk_firstMark (hY'.trans hYP) (fun v hv hzv hvP => ?_)
  by_cases hvY : v = Y
  · rw [hvY]; exact wk_after hYP
  · exact wk_side (wk_step hYP' hY) (hitB_self P Q) (hT v hv (hY'.symm.trans hzv) hvP hvY)
end WalkAux
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
private lemma σ_eq_φα (c : D) : M.σ c = M.φ (M.α c) := by
  rw [φ_apply, α_α']
namespace VFCurve
variable (S) in
private def nxP (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC i else S.inC (i + 1)
variable (S) in
private def nxQ (o : Bool) (i : Fin (n + 1)) : D := if o then S.inC (i + 1) else S.outC i
variable (S) in
private def nxX (o : Bool) (i : Fin (n + 1)) : D := if o then S.outC (i + 1) else S.inC i
private def nxF (o : Bool) (p : Fin (n + 1)) (t : ℕ) : Fin (n + 1) :=
  if o then p - (t : Fin (n + 1)) - 1 else p + 1 + (t : Fin (n + 1))
private lemma face_nxP (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxP o i)) = S.face i := by
  cases o
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]
  · exact face_α_outC S i
private lemma face_nxQ (o : Bool) (i : Fin (n + 1)) : M.face (M.α (S.nxQ o i)) = S.face i := by
  cases o
  · exact face_α_outC S i
  · show M.face (M.α (S.inC (i + 1))) = S.face i
    rw [face_α_inC, add_sub_cancel_right]
private lemma nxP_ne_nxQ (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    M.α (S.nxP o i) ≠ M.α (S.nxQ o i) := by
  intro h
  have h' := M.α.injective h
  cases o
  · exact inC_ne_outC hS (i + 1) i h'
  · exact inC_ne_outC hS (i + 1) i h'.symm
private lemma cut_σ_nxX (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1)) :
    S.cut.σ (S.nxX o i) = M.φ (M.α (S.nxQ o i)) := by
  cases o
  · show S.cut.σ (S.inC i) = M.φ (M.α (S.outC i))
    rw [cut_σ_inC hS, φ_apply, α_α']
  · show S.cut.σ (S.outC (i + 1)) = M.φ (M.α (S.inC (i + 1)))
    rw [cut_σ_outC hS, φ_apply, α_α']
private lemma hole_true_ne_false (hS : S.IsSimple) : S.hole true ≠ S.hole false :=
  (cut_cornerFace_inC_ne_outC hS 0 0).symm
private lemma half_iff (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {w : D} (hw : M.face w = S.face i) :
    HitB M.φ w (M.α (S.nxP o i)) (M.α (S.nxQ o i)) ↔ S.cut.face w = S.hole o := by
  cases o
  · exact (cut_face_eq_inC_iff hS hw).symm
  · exact (cut_face_eq_outC_iff hS hw).symm
private lemma holeC_eq_nxX (o : Bool) (p : Fin (n + 1)) (t : ℕ) : S.holeC o p t = S.nxX o (nxF o p t) := by
  cases o
  · rfl
  · show S.outC (p - (t : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1 + 1)
    rw [sub_add_cancel]
private lemma holeC_succ_eq_nxP (o : Bool) (p : Fin (n + 1)) (t : ℕ) :
    S.holeC o p (t + 1) = S.nxP o (nxF o p t) := by
  cases o
  · show S.inC (p + 1 + ((t + 1 : ℕ) : Fin (n + 1))) = S.inC (p + 1 + (t : Fin (n + 1)) + 1)
    rw [Nat.cast_succ, add_assoc (p + 1)]
  · show S.outC (p - ((t + 1 : ℕ) : Fin (n + 1))) = S.outC (p - (t : Fin (n + 1)) - 1)
    rw [Nat.cast_succ, sub_sub]
private lemma holeC_zero_eq_nxP (o : Bool) (p : Fin (n + 1)) : S.holeC o p 0 = S.nxP o p := by
  cases o
  · show S.inC (p + 1 + ((0 : ℕ) : Fin (n + 1))) = S.inC (p + 1)
    rw [Nat.cast_zero, add_zero]
  · show S.outC (p - ((0 : ℕ) : Fin (n + 1))) = S.outC p
    rw [Nat.cast_zero, sub_zero]
private lemma holeC_congr {o : Bool} {p : Fin (n + 1)} {t t' : ℕ} (h : t % (n + 1) = t' % (n + 1)) :
    S.holeC o p t = S.holeC o p t' := by
  have e : (t : Fin (n + 1)) = (t' : Fin (n + 1)) :=
    Fin.ext (by rw [Fin.val_natCast, Fin.val_natCast, h])
  unfold holeC
  rw [e]
private lemma nxF_n (o : Bool) (p : Fin (n + 1)) : nxF o p n = p := by
  have h0 : (n : Fin (n + 1)) + 1 = 0 := by
    have e : ((n + 1 : ℕ) : Fin (n + 1)) = 0 :=
      Fin.ext (by rw [Fin.val_natCast, Nat.mod_self, Fin.val_zero])
    rwa [Nat.cast_succ] at e
  cases o
  · show p + 1 + (n : Fin (n + 1)) = p
    rw [add_assoc, add_comm (1 : Fin (n + 1)), h0, add_zero]
  · show p - (n : Fin (n + 1)) - 1 = p
    rw [sub_sub, h0, sub_zero]
private lemma nxF_ne {o : Bool} {p : Fin (n + 1)} {t : ℕ} (ht : t < n) : nxF o p t ≠ p := by
  have h0 : (t : Fin (n + 1)) + 1 ≠ 0 := by
    intro h
    have e : ((t + 1 : ℕ) : Fin (n + 1)) = 0 := by rw [Nat.cast_succ]; exact h
    have h2 := congrArg Fin.val e
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h2
    omega
  intro h
  apply h0
  cases o
  · change p + 1 + (t : Fin (n + 1)) = p at h
    have h' : p + ((t : Fin (n + 1)) + 1) = p + 0 := by
      rw [add_zero, add_comm (t : Fin (n + 1)), ← add_assoc]; exact h
    exact add_left_cancel h'
  · change p - (t : Fin (n + 1)) - 1 = p at h
    have h' : p - ((t : Fin (n + 1)) + 1) = p - 0 := by
      rw [sub_zero, ← sub_sub]; exact h
    exact sub_right_inj.1 h'
end VFCurve
namespace CylArc
variable (CA : CylArc S)
private def NxEnd (y : D) : Prop :=
  (y = CA.arc.inC 0 ∨ y = CA.arc.outC (Fin.last CA.m)) ∧ ∀ j, y ≠ S.inC j ∧ y ≠ S.outC j
private lemma nxEnd_ne_nxP {y : D} (hy : CA.NxEnd y) (o : Bool) (i : Fin (n + 1)) :
    y ≠ S.nxP o i := by
  cases o
  · exact (hy.2 _).1
  · exact (hy.2 _).2
private lemma nxEnd_unique {y y' : D} (hy : CA.NxEnd y) (hy' : CA.NxEnd y')
    (h : S.cut.cornerFace y = S.cut.cornerFace y') : y = y' := by
  have hLR := CA.simple.2.2.2
  rcases hy.1 with rfl | rfl <;> rcases hy'.1 with rfl | rfl
  · rfl
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h hLR
  · rw [CA.arc.start, CA.arc.stop] at h; exact absurd h.symm hLR
  · rfl
private lemma inner_ne_hole (j : Fin CA.m) :
    CA.arc.innerFace j ≠ S.hIn ∧ CA.arc.innerFace j ≠ S.hOut := by
  obtain ⟨h1, h2⟩ := CA.simple.2.2.1 j
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact ⟨by rw [← hR]; exact h2, by rw [← hL]; exact h1⟩
  · exact ⟨by rw [← hL]; exact h1, by rw [← hR]; exact h2⟩
private lemma inner_not_S (hS : S.IsSimple) (j : Fin CA.m) {z : D}
    (hz : S.cut.face z = CA.arc.innerFace j) (i : Fin (n + 1)) : M.face z ≠ S.face i := by
  intro h
  have hne := CA.inner_ne_hole j
  rcases VFCurve.cut_face_of_mem hS h with h' | h'
  · exact hne.1 (hz.symm.trans h')
  · exact hne.2 (hz.symm.trans h')
private lemma notS_of_face {x : D} (h : ∀ i, M.face (M.α x) ≠ S.face i) :
    ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  constructor
  · rintro rfl; exact h _ (VFCurve.face_α_inC S j)
  · rintro rfl; exact h _ (VFCurve.face_α_outC S j)
private lemma S_corner_face (hS : S.IsSimple) {x : D} {i j : Fin (n + 1)}
    (hx : x = S.inC j ∨ x = S.outC j) (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) := by
  rcases hx with rfl | rfl
  · right
    rw [cornerFace_eq, VFCurve.face_α_inC] at hf
    rw [← hS.2 hf, sub_add_cancel]
  · left
    rw [hS.2 hf]
private lemma cut_corner_cases (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) {i : Fin (n + 1)}
    (hf : M.cornerFace x = S.face i) :
    x = S.outC i ∨ x = S.inC (i + 1) ∨ CA.NxEnd x := by
  by_cases hxS : ∃ j, x = S.inC j ∨ x = S.outC j
  · obtain ⟨j, hj⟩ := hxS
    rcases S_corner_face hS hj hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    push_neg at hxS
    refine ⟨?_, hxS⟩
    have hf' : M.face (M.α x) = S.face i := (M.cornerFace_eq x).symm.trans hf
    rcases hx with ⟨j, hj⟩ | ⟨k, hk | hk⟩
    · exfalso
      rcases hj with h | h
      · exact (hxS j).1 h
      · exact (hxS j).2 h
    · subst hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
          CA.arc.face_α_inC_succ j
        exact CA.inner_not_S hS j hz i hf'
    · subst hk
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · exfalso
        have hz : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
          CA.arc.face_α_outC_castSucc j
        exact CA.inner_not_S hS j hz i hf'
      · exact Or.inr rfl
private lemma inner_corner_cases (hS : S.IsSimple) {k : ℕ} (hk : k < CA.m) {x : D}
    (hx : CA.IsCutC x)
    (hf : M.face (M.α x) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1))))) :
    x = CA.arc.outC (k : Fin (CA.m + 1)) ∨ x = CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hZ : S.cut.face (M.α x) = CA.arc.innerFace ⟨k, hk⟩ := by
    rw [← hz0]; exact ((VFCurve.cut_face_eq_iff_of_not_mem hnS _).2 hf.symm).symm
  have hinj := CA.simple.2.1
  have hne := CA.simple.2.2.1 ⟨k, hk⟩
  rcases hx with ⟨j, hj | hj⟩ | ⟨k', hk' | hk'⟩
  · exfalso; rw [hj, VFCurve.face_α_inC] at hf; exact hnS _ hf.symm
  · exfalso; rw [hj, VFCurve.face_α_outC] at hf; exact hnS _ hf.symm
  · subst hk'
    rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨j, rfl⟩
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.inC 0)) = CA.bL := CA.arc.face_α_inC_zero
      exact hne.1 (hZ.symm.trans h0)
    · right
      have h1 : S.cut.face (M.α (CA.arc.inC j.succ)) = CA.arc.innerFace j :=
        CA.arc.face_α_inC_succ j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_succ_eq_succ hk]
  · subst hk'
    rcases Fin.eq_castSucc_or_eq_last k' with ⟨j, rfl⟩ | rfl
    · left
      have h1 : S.cut.face (M.α (CA.arc.outC j.castSucc)) = CA.arc.innerFace j :=
        CA.arc.face_α_outC_castSucc j
      have e := hinj (h1.symm.trans hZ)
      subst e
      rw [natCast_eq_castSucc hk]
    · exfalso
      have h0 : S.cut.face (M.α (CA.arc.outC (Fin.last CA.m))) = CA.bR := CA.arc.face_α_outC_last
      exact hne.2 (hZ.symm.trans h0)
private lemma mark_side (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {v : D}
    (hvf : M.face v = S.face i) (hv : CA.IsCutC (M.α v)) (hvP : v ≠ M.α (S.nxP o i))
    (hH : HitB M.φ v (M.α (S.nxP o i)) (M.α (S.nxQ o i))) :
    CA.NxEnd (M.α v) ∧ M.cornerFace (M.α v) = S.face i ∧
      S.cut.cornerFace (M.α v) = S.hole o := by
  have hZ : S.cut.face v = S.hole o := (VFCurve.half_iff hS hvf).1 hH
  have hM : M.cornerFace (M.α v) = S.face i := by rw [cornerFace_eq, α_α']; exact hvf
  have hZc : S.cut.cornerFace (M.α v) = S.hole o := by
    rw [cornerFace_eq, VFCurve.cut_α, α_α']; exact hZ
  refine ⟨?_, hM, hZc⟩
  have hvα : ∀ c, M.α v = c → v = M.α c := fun c h => by rw [← h, α_α']
  rcases CA.cut_corner_cases hS hv hM with h | h | h
  · exfalso
    cases o
    · rw [h, VFCurve.cut_cornerFace_outC hS i 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc
    · exact hvP (hvα _ h)
  · exfalso
    cases o
    · exact hvP (hvα _ h)
    · rw [h, VFCurve.cut_cornerFace_inC hS (i + 1) 0] at hZc
      exact VFCurve.hole_true_ne_false hS hZc.symm
  · exact h
private lemma walk_step (hS : S.IsSimple) (o : Bool) (i : Fin (n + 1))
    (hno : ∀ y, CA.NxEnd y → M.cornerFace y = S.face i → S.cut.cornerFace y ≠ S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) (S.nxP o i) := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hPQ : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans (VFCurve.face_nxP o i).symm)
  refine wk_gl1 (T := fun v => CA.IsCutC (M.α v)) hPQ (fun v hv hQv hvP hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, h2, h3⟩ := CA.mark_side hS hvf hv hvP hH
  exact hno _ h1 h2 h3
private lemma walk_ins1 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (S.cut.σ (S.nxX o i)) y := by
  rw [VFCurve.cut_σ_nxX hS, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hQY : M.φ.SameCycle (M.α (S.nxQ o i)) (M.α y) :=
    (M.face_eq_iff _ _).1 ((VFCurve.face_nxQ o i).trans hyf.symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl2 (T := fun v => CA.IsCutC (M.α v)) (VFCurve.nxP_ne_nxQ hS o i) hQY hY hYP
    (fun v hv hQv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hQv).symm.trans (VFCurve.face_nxQ o i)
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']
private lemma walk_ins2 (hS : S.IsSimple) {o : Bool} {i : Fin (n + 1)} {y : D} (hy : CA.NxEnd y)
    (hyM : M.cornerFace y = S.face i) (hyZ : S.cut.cornerFace y = S.hole o) :
    CA.WalkTo (M.σ y) (S.nxP o i) := by
  rw [σ_eq_φα, walkTo_iff]
  have hyf : M.face (M.α y) = S.face i := (M.cornerFace_eq y).symm.trans hyM
  have hYP : M.φ.SameCycle (M.α y) (M.α (S.nxP o i)) :=
    (M.face_eq_iff _ _).1 (hyf.trans (VFCurve.face_nxP o i).symm)
  have hyZ' : S.cut.face (M.α y) = S.hole o := (S.cut.cornerFace_eq y).symm.trans hyZ
  have hY : HitB M.φ (M.α y) (M.α (S.nxP o i)) (M.α (S.nxQ o i)) :=
    (VFCurve.half_iff hS hyf).2 hyZ'
  have hYP' : M.α y ≠ M.α (S.nxP o i) := fun h => CA.nxEnd_ne_nxP hy o i (M.α.injective h)
  refine wk_gl3 (T := fun v => CA.IsCutC (M.α v)) hYP hY hYP' (fun v hv hYv hvP hvY hH => ?_)
  have hvf : M.face v = S.face i := ((M.face_eq_iff _ _).2 hYv).symm.trans hyf
  obtain ⟨h1, -, h3⟩ := CA.mark_side hS hvf hv hvP hH
  apply hvY
  rw [← CA.nxEnd_unique h1 hy (h3.trans hyZ.symm), α_α']
private lemma eS_cases : CA.eS = 0 ∨ CA.eS = 1 := by have := CA.eS_le; omega
private lemma eE_cases : CA.eE = 0 ∨ CA.eE = 1 := by have := CA.eE_le; omega
private lemma eS_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.inC 0)) : CA.eS = 0 := by
  unfold eS
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl
private lemma eE_eq_zero_of_nxEnd (h : CA.NxEnd (CA.arc.outC (Fin.last CA.m))) : CA.eE = 0 := by
  unfold eE
  split_ifs with hc
  · obtain ⟨i, hi | hi⟩ := hc
    · exact absurd hi (h.2 i).1
    · exact absurd hi (h.2 i).2
  · rfl
private lemma hyZ_L (hS : S.IsSimple) : S.cut.cornerFace (CA.arc.inC 0) = S.hole CA.oL :=
  CA.arc.start.trans (CA.bL_eq_hole hS)
private lemma hyZ_R (hS : S.IsSimple) :
    S.cut.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.hole (!CA.oL) :=
  CA.arc.stop.trans (CA.bR_eq_hole hS)
private lemma L_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eS = 1) :
    CA.WalkTo (S.cut.σ (S.holeC CA.oL CA.pL t)) (S.holeC CA.oL CA.pL (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL t, VFCurve.holeC_succ_eq_nxP (S := S) CA.oL CA.pL t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · have he := CA.eS_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_inC_zero hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm
  · rw [CA.arc.stop, ← CA.bL_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ.symm
private lemma R_walk (hS : S.IsSimple) {t : ℕ} (ht : t < n ∨ CA.eE = 1) :
    CA.WalkTo (S.cut.σ (S.holeC (!CA.oL) CA.pR t)) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR t,
    VFCurve.holeC_succ_eq_nxP (S := S) (!CA.oL) CA.pR t]
  refine CA.walk_step hS _ _ (fun y hy hyM hyZ => ?_)
  rcases hy.1 with rfl | rfl
  · rw [CA.arc.start, ← CA.bR_eq_hole hS] at hyZ
    exact CA.simple.2.2.2 hyZ
  · have he := CA.eE_eq_zero_of_nxEnd hy
    have htn : t < n := by rcases ht with h | h; exact h; omega
    rw [CA.cornerFace_outC_last hS] at hyM
    exact VFCurve.nxF_ne htn (hS.2 hyM).symm
theorem next_inC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.inC (k : Fin (CA.m + 1))) (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hsc := (M.face_eq_iff _ _).1 hsame
  have h0 := (Perm.SameCycle.refl M.φ (M.α (CA.arc.outC (k : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_inC, VFCurve.cut_σ_of_ne (notS_of_face hnS), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · have e : v = M.α (CA.arc.outC (k : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc
  · exact (hvu (by rw [← h, α_α'])).elim
theorem next_outC (hS : S.IsSimple) (k : ℕ) (hk : k < CA.m) :
    CA.Next (CA.arc.outC ((k + 1 : ℕ) : Fin (CA.m + 1))) (CA.arc.outC (k : Fin (CA.m + 1))) := by
  have hz0 : S.cut.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) = CA.arc.innerFace ⟨k, hk⟩ :=
    CA.arc.face_α_outC_nat hk
  have hnS := CA.inner_not_S hS ⟨k, hk⟩ hz0
  have hz1 : S.cut.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) =
      CA.arc.innerFace ⟨k, hk⟩ := CA.arc.face_α_inC_nat_succ hk
  have hsame : M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) =
      M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) :=
    (VFCurve.cut_face_eq_iff_of_not_mem hnS _).1 (hz0.trans hz1.symm)
  have hnS1 : ∀ i, M.face (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1)))) ≠ S.face i :=
    fun i h => hnS i (hsame.trans h)
  have hsc := ((M.face_eq_iff _ _).1 hsame).symm
  have h0 :=
    (Perm.SameCycle.refl M.φ (M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))))).apply_left
  unfold Next
  rw [CA.disc_σ_outC, VFCurve.cut_σ_of_ne (notS_of_face hnS1), σ_eq_φα, walkTo_iff]
  refine wk_firstMark (T := fun v => CA.IsCutC (M.α v)) (h0.trans hsc)
    (fun v hv hzv hvu => ?_)
  have hvf : M.face (M.α (M.α v)) = M.face (M.α (CA.arc.outC (k : Fin (CA.m + 1)))) := by
    rw [α_α']; exact ((M.face_eq_iff _ _).2 (h0.symm.trans hzv)).symm.trans hsame.symm
  rcases CA.inner_corner_cases hS hk hv hvf with h | h
  · exact (hvu (by rw [← h, α_α'])).elim
  · have e : v = M.α (CA.arc.inC ((k + 1 : ℕ) : Fin (CA.m + 1))) := by rw [← h, α_α']
    rw [e]; exact wk_after hsc
theorem next_L_first (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (CA.arc.outC 0) (S.holeC CA.oL CA.pL CA.eS) := by
  unfold Next
  rw [CA.disc_σ_outC]
  rcases CA.eS_cases with he | he
  · have hns := CA.inC_zero_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inl rfl, hns⟩ (CA.cornerFace_inC_zero hS) (CA.hyZ_L hS)
  · have hn : 0 < n := by unfold lenL at h; omega
    rw [CA.inC_zero_eq_holeC hS he, he]
    exact CA.L_walk hS (t := 0) (Or.inl hn)
theorem next_L_empty (hS : S.IsSimple) (h : CA.lenL = 0) :
    CA.Next (CA.arc.outC 0) (CA.arc.inC 0) := by
  have he : CA.eS = 1 := by have := CA.eS_le; unfold lenL at h; omega
  have hn : n = 0 := by have := CA.eS_le; unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_outC]
  have hw := CA.L_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.inC_zero_eq_holeC hS he] at hw
  exact hw
theorem next_L_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t < n) :
    CA.Next (S.holeC CA.oL CA.pL t) (S.holeC CA.oL CA.pL (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS h1 h2.le)]
  exact CA.L_walk hS (Or.inl h2)
theorem next_L_last (hS : S.IsSimple) (h : 0 < CA.lenL) :
    CA.Next (S.holeC CA.oL CA.pL n) (CA.arc.inC 0) := by
  have heS : CA.eS ≤ n := by unfold lenL at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_L_not_arc hS heS le_rfl)]
  rcases CA.eS_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) CA.oL CA.pL n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inl rfl, CA.inC_zero_not_S he⟩ (CA.cornerFace_inC_zero hS)
      (CA.hyZ_L hS)
  · have hw := CA.L_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.inC_zero_eq_holeC hS he] at hw
    exact hw
theorem next_R_first (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (S.holeC (!CA.oL) CA.pR CA.eE) := by
  unfold Next
  rw [CA.disc_σ_inC]
  rcases CA.eE_cases with he | he
  · have hns := CA.outC_last_not_S he
    rw [VFCurve.cut_σ_of_ne hns, he, VFCurve.holeC_zero_eq_nxP]
    exact CA.walk_ins2 hS ⟨Or.inr rfl, hns⟩ (CA.cornerFace_outC_last hS) (CA.hyZ_R hS)
  · have hn : 0 < n := by unfold lenR at h; omega
    rw [CA.outC_last_eq_holeC hS he, he]
    exact CA.R_walk hS (t := 0) (Or.inl hn)
theorem next_R_empty (hS : S.IsSimple) (h : CA.lenR = 0) :
    CA.Next (CA.arc.inC (Fin.last CA.m)) (CA.arc.outC (Fin.last CA.m)) := by
  have he : CA.eE = 1 := by have := CA.eE_le; unfold lenR at h; omega
  have hn : n = 0 := by have := CA.eE_le; unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_inC]
  have hw := CA.R_walk hS (t := 0) (Or.inr he)
  rw [VFCurve.holeC_congr (S := S) (t := 0 + 1) (t' := 0) (by simp [hn]),
    ← CA.outC_last_eq_holeC hS he] at hw
  exact hw
theorem next_R_step (hS : S.IsSimple) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t < n) :
    CA.Next (S.holeC (!CA.oL) CA.pR t) (S.holeC (!CA.oL) CA.pR (t + 1)) := by
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS h1 h2.le)]
  exact CA.R_walk hS (Or.inl h2)
theorem next_R_last (hS : S.IsSimple) (h : 0 < CA.lenR) :
    CA.Next (S.holeC (!CA.oL) CA.pR n) (CA.arc.outC (Fin.last CA.m)) := by
  have heE : CA.eE ≤ n := by unfold lenR at h; omega
  unfold Next
  rw [CA.disc_σ_of_not_arc (CA.holeC_R_not_arc hS heE le_rfl)]
  rcases CA.eE_cases with he | he
  · rw [VFCurve.holeC_eq_nxX (S := S) (!CA.oL) CA.pR n, VFCurve.nxF_n]
    exact CA.walk_ins1 hS ⟨Or.inr rfl, CA.outC_last_not_S he⟩ (CA.cornerFace_outC_last hS)
      (CA.hyZ_R hS)
  · have hw := CA.R_walk hS (t := n) (Or.inr he)
    rw [VFCurve.holeC_congr (S := S) (t := n + 1) (t' := 0) (by simp),
      ← CA.outC_last_eq_holeC hS he] at hw
    exact hw
end CylArc
end CMap
end GNW
end

-- === MOD 67: GNW.TorusCylDiscSeq ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
lemma val_natCast_le {m a : ℕ} (ha : a ≤ m) : ((a : Fin (m + 1)) : ℕ) = a :=
  Fin.val_cast_of_lt (by omega)
lemma fin_natCast_inj {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : (a : Fin (m + 1)) = (b : Fin (m + 1))) : a = b := by
  have h' := congrArg Fin.val h
  rwa [val_natCast_le ha, val_natCast_le hb] at h'
lemma fin_natCast_eq_last_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = Fin.last m ↔ a = m := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_last]
lemma fin_natCast_eq_zero_iff {m a : ℕ} (ha : a ≤ m) : (a : Fin (m + 1)) = 0 ↔ a = 0 := by
  rw [Fin.ext_iff, val_natCast_le ha, Fin.val_zero]
variable (CA : CylArc S)
lemma arith : CA.N = 2 * (CA.m + 1) + CA.lenL + CA.lenR ∧ CA.lenL + CA.eS = n + 1 ∧
    CA.lenR + CA.eE = n + 1 ∧ CA.eS ≤ 1 ∧ CA.eE ≤ 1 ∧ CA.Kk = CA.lenL + (CA.m + 1 - CA.eE) := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  refine ⟨rfl, ?_, ?_, h1, h2, rfl⟩
  · unfold lenL; omega
  · unfold lenR; omega
theorem N_eq : CA.N = 2 * CA.Kk + CA.eE + CA.eS := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  omega
lemma w_outC_nat {s : ℕ} (hs : s ≤ CA.m) : CA.w s = CA.arc.outC (s : Fin (CA.m + 1)) := by
  unfold w; rw [if_pos hs]
lemma w_outC_fin {s : ℕ} {k : Fin (CA.m + 1)} (hk : s = k.val) : CA.w s = CA.arc.outC k := by
  have := k.isLt
  have hs : s ≤ CA.m := by omega
  rw [CA.w_outC_nat hs]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hs]
  exact hk
lemma w_holeR {s t : ℕ} (h1 : CA.m < s) (h2 : s ≤ CA.m + CA.lenR)
    (ht : CA.m + CA.lenR - s + CA.eE = t) : CA.w s = S.holeC (!CA.oL) CA.pR t := by
  have c1 : ¬ s ≤ CA.m := by omega
  unfold w; rw [if_neg c1, if_pos h2, ht]
lemma w_inC_nat {s k : ℕ} (h1 : CA.m + CA.lenR < s) (h2 : s ≤ 2 * CA.m + 1 + CA.lenR)
    (hk : 2 * CA.m + 1 + CA.lenR - s = k) : CA.w s = CA.arc.inC (k : Fin (CA.m + 1)) := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  unfold w; rw [if_neg c1, if_neg c2, if_pos h2, hk]
lemma w_inC_fin {s : ℕ} {k : Fin (CA.m + 1)} (h1 : CA.m + CA.lenR < s)
    (h2 : s ≤ 2 * CA.m + 1 + CA.lenR) (hk : 2 * CA.m + 1 + CA.lenR - s = k.val) :
    CA.w s = CA.arc.inC k := by
  have := k.isLt
  have hk' : k.val ≤ CA.m := by omega
  rw [CA.w_inC_nat h1 h2 hk]
  congr 1
  apply Fin.ext
  rw [val_natCast_le hk']
lemma w_holeL {s t : ℕ} (h1 : 2 * CA.m + 1 + CA.lenR < s) (ht : CA.N - 1 - s + CA.eS = t) :
    CA.w s = S.holeC CA.oL CA.pL t := by
  have c1 : ¬ s ≤ CA.m := by omega
  have c2 : ¬ s ≤ CA.m + CA.lenR := by omega
  have c3 : ¬ s ≤ 2 * CA.m + 1 + CA.lenR := by omega
  unfold w; rw [if_neg c1, if_neg c2, if_neg c3, ht]
lemma w_cases (s : ℕ) :
    (s ≤ CA.m ∧ CA.w s = CA.arc.outC (s : Fin (CA.m + 1))) ∨
    (CA.m < s ∧ s ≤ CA.m + CA.lenR ∧
      CA.w s = S.holeC (!CA.oL) CA.pR (CA.m + CA.lenR - s + CA.eE)) ∨
    (CA.m + CA.lenR < s ∧ s ≤ 2 * CA.m + 1 + CA.lenR ∧
      CA.w s = CA.arc.inC ((2 * CA.m + 1 + CA.lenR - s : ℕ) : Fin (CA.m + 1))) ∨
    (2 * CA.m + 1 + CA.lenR < s ∧ CA.w s = S.holeC CA.oL CA.pL (CA.N - 1 - s + CA.eS)) := by
  by_cases h1 : s ≤ CA.m
  · exact Or.inl ⟨h1, CA.w_outC_nat h1⟩
  by_cases h2 : s ≤ CA.m + CA.lenR
  · exact Or.inr (Or.inl ⟨by omega, h2, CA.w_holeR (by omega) h2 rfl⟩)
  by_cases h3 : s ≤ 2 * CA.m + 1 + CA.lenR
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, CA.w_inC_nat (by omega) h3 rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, CA.w_holeL (by omega) rfl⟩))
lemma holeC_isCut (o : Bool) (p : Fin (n + 1)) (t : ℕ) : CA.IsCutC (S.holeC o p t) := by
  cases o
  · rw [VFCurve.holeC_false]; exact Or.inl ⟨_, Or.inl rfl⟩
  · rw [VFCurve.holeC_true]; exact Or.inl ⟨_, Or.inr rfl⟩
theorem w_isCut (hS : S.IsSimple) {s : ℕ} (hs : s < CA.N) : CA.IsCutC (CA.w s) := by
  rcases CA.w_cases s with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact Or.inr ⟨_, Or.inr rfl⟩
  · exact CA.holeC_isCut _ _ _
  · exact Or.inr ⟨_, Or.inl rfl⟩
  · exact CA.holeC_isCut _ _ _
lemma outC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩
lemma inC_ne_holeR (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC (!CA.oL) CA.pR t :=
  fun h => CA.holeC_R_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩
lemma outC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.outC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inr h.symm⟩
lemma inC_ne_holeL (hS : S.IsSimple) {k : Fin (CA.m + 1)} {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.arc.inC k ≠ S.holeC CA.oL CA.pL t :=
  fun h => CA.holeC_L_not_arc hS h1 h2 ⟨k, Or.inl h.symm⟩
theorem w_inj (hS : S.IsSimple) {s s' : ℕ} (hs : s < CA.N) (hs' : s' < CA.N)
    (h : CA.w s = CA.w s') : s = s' := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have hne : (!CA.oL) ≠ CA.oL := by cases CA.oL <;> decide
  rcases CA.w_cases s with ⟨a1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, b1, e1⟩ | ⟨a1, e1⟩ <;>
  rcases CA.w_cases s' with ⟨a2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, b2, e2⟩ | ⟨a2, e2⟩ <;>
  rw [e1, e2] at h
  · exact fin_natCast_inj a1 a2 (VFArc.outC_injective CA.simple h)
  · exact absurd h (CA.outC_ne_holeR hS (by omega) (by omega))
  · exact absurd h.symm (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.outC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (CA.outC_ne_holeR hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega
  · exact absurd h.symm (CA.inC_ne_holeR hS (by omega) (by omega))
  · exact absurd h (VFCurve.holeC_ne hS hne _ _ _ _)
  · exact absurd h (VFArc.inC_ne_outC CA.simple _ _)
  · exact absurd h (CA.inC_ne_holeR hS (by omega) (by omega))
  · have := fin_natCast_inj (by omega) (by omega) (VFArc.inC_injective CA.simple h)
    omega
  · exact absurd h (CA.inC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (CA.outC_ne_holeL hS (by omega) (by omega))
  · exact absurd h.symm (VFCurve.holeC_ne hS hne _ _ _ _)
  · exact absurd h.symm (CA.inC_ne_holeL hS (by omega) (by omega))
  · have := VFCurve.holeC_inj hS (by omega) (by omega) h
    omega
lemma exists_w_arc {x : D} (hx : CA.IsArcC x) : ∃ s < CA.N, CA.w s = x := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  obtain ⟨k, hk | hk⟩ := hx
  · have := k.isLt
    exact ⟨2 * CA.m + 1 + CA.lenR - k.val, by omega,
      (CA.w_inC_fin (s := 2 * CA.m + 1 + CA.lenR - k.val) (k := k) (by omega) (by omega)
        (by omega)).trans hk.symm⟩
  · have := k.isLt
    exact ⟨k.val, by omega, (CA.w_outC_fin (s := k.val) (k := k) rfl).trans hk.symm⟩
lemma exists_w_L (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC CA.oL CA.pL t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eS ≤ t
  · exact ⟨CA.N - 1 + CA.eS - t, by omega,
      CA.w_holeL (s := CA.N - 1 + CA.eS - t) (t := t) (by omega) (by omega)⟩
  · have heS1 : CA.eS = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.inC_zero_eq_holeC hS heS1]
    exact CA.exists_w_arc ⟨0, Or.inl rfl⟩
lemma exists_w_R (hS : S.IsSimple) {t : ℕ} (ht : t ≤ n) :
    ∃ s < CA.N, CA.w s = S.holeC (!CA.oL) CA.pR t := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases hte : CA.eE ≤ t
  · exact ⟨CA.m + CA.lenR + CA.eE - t, by omega,
      CA.w_holeR (s := CA.m + CA.lenR + CA.eE - t) (t := t) (by omega) (by omega) (by omega)⟩
  · have heE1 : CA.eE = 1 := by omega
    have ht0 : t = 0 := by omega
    subst ht0
    rw [← CA.outC_last_eq_holeC hS heE1]
    exact CA.exists_w_arc ⟨Fin.last CA.m, Or.inr rfl⟩
theorem exists_w (hS : S.IsSimple) {x : D} (hx : CA.IsCutC x) : ∃ s < CA.N, CA.w s = x := by
  rcases hx with ⟨i, hi | hi⟩ | hx
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_neg (by decide)))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) false CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_true] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_neg (by decide)))⟩
  · subst hi
    cases hoL : CA.oL
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pR i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_R hS ht
      rw [hoL, Bool.not_false] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_pos rfl))⟩
    · obtain ⟨t, ht, he⟩ := VFCurve.exists_holeC (S := S) true CA.pL i
      obtain ⟨s, hs, hw⟩ := CA.exists_w_L hS ht
      rw [hoL] at hw
      exact ⟨s, hs, hw.trans (he.trans (if_pos rfl))⟩
  · exact CA.exists_w_arc hx
theorem next_w (hS : S.IsSimple) {s : ℕ} (hs : s + 1 < CA.N) : CA.Next (CA.w (s + 1)) (CA.w s) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  by_cases c1 : s + 1 ≤ CA.m
  · rw [CA.w_outC_nat c1, CA.w_outC_nat (s := s) (by omega)]
    exact CA.next_outC hS s (by omega)
  by_cases c2 : s = CA.m
  · rw [CA.w_outC_fin (s := s) (k := Fin.last CA.m) (by rw [Fin.val_last]; exact c2)]
    by_cases hR0 : CA.lenR = 0
    · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
      exact CA.next_R_empty hS hR0
    · rw [CA.w_holeR (s := s + 1) (t := n) (by omega) (by omega) (by omega)]
      exact CA.next_R_last hS (by omega)
  by_cases c3 : s + 1 ≤ CA.m + CA.lenR
  · rw [CA.w_holeR (s := s + 1) (t := CA.m + CA.lenR - s - 1 + CA.eE) (by omega) c3 (by omega),
      CA.w_holeR (s := s) (t := CA.m + CA.lenR - s - 1 + CA.eE + 1) (by omega) (by omega)
        (by omega)]
    exact CA.next_R_step hS (by omega) (by omega)
  by_cases c4 : s = CA.m + CA.lenR
  · rw [CA.w_inC_fin (s := s + 1) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega),
      CA.w_holeR (s := s) (t := CA.eE) (by omega) (by omega) (by omega)]
    exact CA.next_R_first hS (by omega)
  by_cases c5 : s + 1 ≤ 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_inC_nat (s := s + 1) (k := 2 * CA.m + CA.lenR - s) (by omega) c5 (by omega),
      CA.w_inC_nat (s := s) (k := 2 * CA.m + CA.lenR - s + 1) (by omega) (by omega) (by omega)]
    exact CA.next_inC hS _ (by omega)
  by_cases c6 : s = 2 * CA.m + 1 + CA.lenR
  · rw [CA.w_holeL (s := s + 1) (t := n) (by omega) (by omega),
      CA.w_inC_fin (s := s) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_last hS (by omega)
  · rw [CA.w_holeL (s := s + 1) (t := CA.N - 2 - s + CA.eS) (by omega) (by omega),
      CA.w_holeL (s := s) (t := CA.N - 2 - s + CA.eS + 1) (by omega) (by omega)]
    exact CA.next_L_step hS (by omega) (by omega)
theorem next_w_wrap (hS : S.IsSimple) : CA.Next (CA.w 0) (CA.w (CA.N - 1)) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
  by_cases hL0 : CA.lenL = 0
  · rw [CA.w_inC_fin (s := CA.N - 1) (k := 0) (by omega) (by omega) (by rw [Fin.val_zero]; omega)]
    exact CA.next_L_empty hS hL0
  · rw [CA.w_holeL (s := CA.N - 1) (t := CA.eS) (by omega) (by omega)]
    exact CA.next_L_first hS (by omega)
lemma r0_true (h : CA.oL = true) : CA.r0 = CA.N - CA.lenL := by
  unfold r0; simp [h]
lemma r0_false (h : CA.oL = false) : CA.r0 = CA.eS := by
  unfold r0; simp [h]
lemma pos_true_lt (h : CA.oL = true) {j : ℕ} (hj : j < CA.lenL) :
    (CA.r0 + j) % CA.N = CA.N - CA.lenL + j := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  rw [CA.r0_true h]
  exact Nat.mod_eq_of_lt (by omega)
lemma pos_true_ge (h : CA.oL = true) {j : ℕ} (hj1 : CA.lenL ≤ j) (hj2 : j < CA.N) :
    (CA.r0 + j) % CA.N = j - CA.lenL := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + j = (j - CA.lenL) + CA.N := by rw [CA.r0_true h]; omega
  rw [e, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)
lemma pos_false_lt (h : CA.oL = false) {j : ℕ} (hj : CA.eS + j < CA.N) :
    (CA.r0 + j) % CA.N = CA.eS + j := by
  rw [CA.r0_false h]
  exact Nat.mod_eq_of_lt hj
lemma pos_false_last (h : CA.oL = false) (heS1 : CA.eS = 1) : (CA.r0 + (CA.N - 1)) % CA.N = 0 := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have e : CA.r0 + (CA.N - 1) = CA.N := by rw [CA.r0_false h]; omega
  rw [e, Nat.mod_self]
lemma holeL_high (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna
lemma holeL_low (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eS ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC CA.oL CA.pL t) := by
  have hna := CA.holeC_L_not_arc hS h1 h2
  rw [hoL, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna
lemma holeR_high (hS : S.IsSimple) (hoL : CA.oL = false) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.HighPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_false, VFCurve.holeC_true] at hna ⊢
  exact CA.highPart_outC_S hS _ hna
lemma holeR_low (hS : S.IsSimple) (hoL : CA.oL = true) {t : ℕ} (h1 : CA.eE ≤ t) (h2 : t ≤ n) :
    CA.LowPart (S.holeC (!CA.oL) CA.pR t) := by
  have hna := CA.holeC_R_not_arc hS h1 h2
  rw [hoL, Bool.not_true, VFCurve.holeC_false] at hna ⊢
  exact CA.lowPart_inC_S hS _ hna
lemma not_UI (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = false → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = true → k ≠ Fin.last CA.m) : ¬ CA.UI k := by
  intro hU
  rcases CA.UI_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a
lemma not_UO (hS : S.IsSimple) {k : Fin (CA.m + 1)} (h0 : CA.eS = 1 → CA.oL = true → k ≠ 0)
    (h1 : CA.eE = 1 → CA.oL = false → k ≠ Fin.last CA.m) : ¬ CA.UO k := by
  intro hU
  rcases CA.UO_cases hS hU with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact h0 b c a
  · exact h1 b c a
theorem ee_high (hS : S.IsSimple) {j : ℕ} (hj : j < CA.Kk) : CA.HighPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h1 : CA.eS + j ≤ CA.m
    · rw [CA.w_outC_nat h1]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h1]; omega
      · exact absurd (hoL.symm.trans h') (by decide)
    · rw [CA.w_holeR (s := CA.eS + j) (by omega) (by omega) rfl]
      exact CA.holeR_high hS hoL (by omega) (by omega)
  · by_cases h1 : j < CA.lenL
    · rw [CA.pos_true_lt hoL h1, CA.w_holeL (s := CA.N - CA.lenL + j) (by omega) rfl]
      exact CA.holeL_high hS hoL (by omega) (by omega)
    · have h2 : j - CA.lenL ≤ CA.m := by omega
      rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_nat h2]
      refine CA.highPart_outC hS _ (CA.not_UI hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h2]; omega
theorem ee_mixed1 (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk ≤ j) (h2 : j < CA.Kk + CA.eE) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heE1 : CA.eE = 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega),
      CA.w_inC_fin (s := CA.eS + j) (k := Fin.last CA.m) (by omega) (by omega)
        (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_last hS heE1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_outC_fin (s := j - CA.lenL) (k := Fin.last CA.m) (by rw [Fin.val_last]; omega)]
    exact CA.mixedPart_outC hS _ (CA.UI_last hS heE1 hoL)
theorem ee_low (hS : S.IsSimple) {j : ℕ} (h1 : CA.Kk + CA.eE ≤ j) (h2 : j < 2 * CA.Kk + CA.eE) :
    CA.LowPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_lt hoL (j := j) (by omega)]
    by_cases h3 : CA.eS + j ≤ 2 * CA.m + 1 + CA.lenR
    · have h4 : 2 * CA.m + 1 + CA.lenR - (CA.eS + j) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := CA.eS + j) (by omega) h3 rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun _ h' => ?_) (fun h _ => ?_))
      · exact absurd (hoL.symm.trans h') (by decide)
      · rw [Ne, fin_natCast_eq_last_iff h4]; omega
    · rw [CA.w_holeL (s := CA.eS + j) (by omega) rfl]
      exact CA.holeL_low hS hoL (by omega) (by omega)
  · rw [CA.pos_true_ge hoL (by omega) (by omega)]
    by_cases h3 : j - CA.lenL ≤ CA.m + CA.lenR
    · rw [CA.w_holeR (s := j - CA.lenL) (by omega) h3 rfl]
      exact CA.holeR_low hS hoL (by omega) (by omega)
    · have h4 : 2 * CA.m + 1 + CA.lenR - (j - CA.lenL) ≤ CA.m := by omega
      rw [CA.w_inC_nat (s := j - CA.lenL) (by omega) (by omega) rfl]
      refine CA.lowPart_inC hS _ (CA.not_UO hS (fun h _ => ?_) (fun _ h' => ?_))
      · rw [Ne, fin_natCast_eq_zero_iff h4]; omega
      · exact absurd (hoL.symm.trans h') (by decide)
theorem ee_mixed2 (hS : S.IsSimple) {j : ℕ} (h1 : 2 * CA.Kk + CA.eE ≤ j) (h2 : j < CA.N) :
    CA.MixedPart (CA.ee j) := by
  obtain ⟨hN, hL, hR, heS, heE, hK⟩ := CA.arith
  have heS1 : CA.eS = 1 := by omega
  obtain rfl : j = CA.N - 1 := by omega
  unfold ee
  cases hoL : CA.oL
  · rw [CA.pos_false_last hoL heS1, CA.w_outC_fin (s := 0) (k := 0) (by rw [Fin.val_zero])]
    exact CA.mixedPart_outC hS _ (CA.UI_zero hS heS1 hoL)
  · rw [CA.pos_true_ge hoL (by omega) (by omega),
      CA.w_inC_fin (s := CA.N - 1 - CA.lenL) (k := 0) (by omega) (by omega)
        (by rw [Fin.val_zero]; omega)]
    exact CA.mixedPart_inC hS _ (CA.UO_zero hS heS1 hoL)
end CylArc
end GNW.CMap
end

-- === MOD 68: GNW.TorusCylDisc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
public structure CylDisc (CA : CylArc S) where
  m' : ℕ
  c : Fin (m' + 1) → D
  Kk : ℕ
  e1 : ℕ
  e2 : ℕ
  he1 : e1 ≤ 1
  he2 : e2 ≤ 1
  hn : m' + 1 = 2 * Kk + e1 + e2
  hcv : Injective fun i => CA.disc.vert (c i)
  B : CA.disc.Face
  hB : ∀ i, CA.disc.cornerFace (c i) = B
  hseg : ∀ i, CA.disc.FirstHit c (CA.disc.σ (c i)) (i + 1)
  term_split : ∀ i, CA.Split (c i)
  split : ∀ d, CA.Split d → ∃ j : Fin (m' + 1), CA.disc.vert d = CA.disc.vert (c (-j))
  high : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.High d
  high_all : ∀ j : Fin (m' + 1), j.val < Kk → ∀ d, M.vert d = M.vert (c (-j)) → CA.High d →
    CA.disc.vert d = CA.disc.vert (c (-j))
  low : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → CA.Low d
  low_all : ∀ j : Fin (m' + 1), Kk + e1 ≤ j.val → j.val < 2 * Kk + e1 →
    ∀ d, M.vert d = M.vert (c (-j)) → CA.Low d → CA.disc.vert d = CA.disc.vert (c (-j))
  mixed : ∀ j : Fin (m' + 1), (Kk ≤ j.val ∧ j.val < Kk + e1) ∨ 2 * Kk + e1 ≤ j.val →
    ∀ d, CA.disc.vert d = CA.disc.vert (c (-j)) → ¬ CA.High d ∧ ¬ CA.Low d
  high_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.High d'
  low_ex : ∀ d, CA.Split d → ∃ d', M.vert d' = M.vert d ∧ CA.Low d'
  face : ∀ z, CA.disc.face z ≠ B → ∀ w, CA.disc.face w = CA.disc.face z ↔ M.face w = M.face z
  hN : m' + 1 = CA.N
  hKk : Kk = CA.Kk
  he1eq : e1 = CA.eE
  he2eq : e2 = CA.eS
  c_eq : ∀ j : Fin (m' + 1), c (-j) = CA.ee j.val
private lemma mod_cases3 {N A : ℕ} (hN : 0 < N) (hA : A ≤ 2 * N) :
    (A % N = A ∧ A < N) ∨ (A % N = A - N ∧ N ≤ A ∧ A < 2 * N) ∨ (A % N = 0 ∧ A = 2 * N) := by
  rcases Nat.lt_or_ge A N with h1 | h1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  rcases Nat.lt_or_ge A (2 * N) with h2 | h2
  · refine Or.inr (Or.inl ⟨?_, h1, h2⟩)
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  · refine Or.inr (Or.inr ⟨?_, by omega⟩)
    rw [show A = N * 2 by omega, Nat.mul_mod_right]
namespace CylArc
variable (CA : CylArc S)
lemma two_le_N : 2 ≤ CA.N := by
  unfold N; omega
lemma r0_le_N : CA.r0 ≤ CA.N := by
  have := CA.eS_le
  have := CA.two_le_N
  unfold r0; split_ifs <;> omega
public noncomputable def idx (i : ℕ) : ℕ := (CA.r0 + (CA.N - i)) % CA.N
lemma idx_lt (i : ℕ) : CA.idx i < CA.N := Nat.mod_lt _ (by have := CA.two_le_N; omega)
lemma idx_inj {i i' : ℕ} (hi : i < CA.N) (hi' : i' < CA.N) (h : CA.idx i = CA.idx i') : i = i' := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx at h
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
    ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i')) (by omega) (by omega) with
    ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
lemma idx_succ {i : ℕ} (hi : i < CA.N) :
    (CA.idx i = CA.idx ((i + 1) % CA.N) + 1) ∨
      (CA.idx i = 0 ∧ CA.idx ((i + 1) % CA.N) = CA.N - 1) := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.lt_or_ge (i + 1) CA.N with hi1 | hi1
  · rw [Nat.mod_eq_of_lt hi1]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - (i + 1))) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
  · rw [show i + 1 = CA.N by omega, Nat.mod_self]
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - i)) (by omega) (by omega) with
      ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_cases3 (N := CA.N) (A := CA.r0 + (CA.N - 0)) (by omega) (by omega) with
      ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega
lemma idx_neg {j : ℕ} (hj : j < CA.N) : CA.idx ((CA.N - j) % CA.N) = (CA.r0 + j) % CA.N := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  unfold idx
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show CA.N - j < CA.N by omega), show CA.N - (CA.N - j) = j by omega]
lemma exists_idx {s : ℕ} (hs : s < CA.N) : ∃ j < CA.N, (CA.r0 + j) % CA.N = s := by
  have hN := CA.two_le_N
  have hr := CA.r0_le_N
  refine ⟨(s + CA.N - CA.r0) % CA.N, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod_mod, show CA.r0 + (s + CA.N - CA.r0) = s + CA.N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hs]
lemma firstHit_of_next {m' : ℕ} {c : Fin (m' + 1) → D}
    (hc : ∀ j, CA.IsCutC (c j)) {x : D} {j : Fin (m' + 1)} (h : CA.Next x (c j)) :
    CA.disc.FirstHit c (CA.disc.σ x) j := by
  obtain ⟨t, ht, hmin⟩ := h
  refine ⟨t, ht, fun k hk j' hk' => hmin k hk ?_⟩
  have : M.α ((CA.disc.φ ^ k) (CA.disc.σ x)) = c j' := by
    rw [show CA.disc.α = M.α from rfl] at hk'
    rw [hk', M.α_α]
  rw [this]; exact hc j'
end CylArc
theorem CylArc.exists_cylDisc (hS : S.IsSimple) (CA : CylArc S) : Nonempty (CylDisc CA) := by
  classical
  have hN2 := CA.two_le_N
  have hNeq := CA.N_eq
  have hN1 : CA.N - 1 + 1 = CA.N := by omega
  let c : Fin (CA.N - 1 + 1) → D := fun i => CA.w (CA.idx i.val)
  have hcut : ∀ i, CA.IsCutC (c i) := fun i => CA.w_isCut hS (CA.idx_lt _)
  have hneg : ∀ j : Fin (CA.N - 1 + 1), c (-j) = CA.ee j.val := by
    intro j
    have hj : j.val < CA.N := by have := j.isLt; omega
    show CA.w (CA.idx (-j).val) = CA.w ((CA.r0 + j.val) % CA.N)
    have hv : ((-j : Fin (CA.N - 1 + 1)) : ℕ) = (CA.N - j.val) % CA.N := by
      rw [Fin.coe_neg]; congr 1 <;> omega
    rw [hv, CA.idx_neg hj]
  refine ⟨
    { m' := CA.N - 1
      c := c
      Kk := CA.Kk
      e1 := CA.eE
      e2 := CA.eS
      he1 := CA.eE_le
      he2 := CA.eS_le
      hn := by omega
      hcv := ?_
      B := CA.disc.cornerFace (CA.arc.inC 0)
      hB := fun i => CA.disc_cornerFace_of_cut hS (hcut i)
      hseg := ?_
      term_split := fun i => CA.split_of_cut hS (hcut i)
      split := ?_
      high := ?_
      high_all := ?_
      low := ?_
      low_all := ?_
      mixed := ?_
      high_ex := fun d hd => CA.high_ex hS hd
      low_ex := fun d hd => CA.low_ex hS hd
      face := fun z hz w => CA.disc_face_of_ne hS hz w
      hN := hN1
      hKk := rfl
      he1eq := rfl
      he2eq := rfl
      c_eq := hneg }⟩
  · intro i i' h
    have h1 := CA.cut_inj hS (hcut i) (hcut i') h
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hi' : i'.val < CA.N := by have := i'.isLt; omega
    exact Fin.ext (CA.idx_inj hi hi' (CA.w_inj hS (CA.idx_lt _) (CA.idx_lt _) h1))
  · intro i
    apply CA.firstHit_of_next hcut
    have hi : i.val < CA.N := by have := i.isLt; omega
    have hval : (i + 1).val = (i.val + 1) % CA.N := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]; congr 1 <;> omega
    show CA.Next (CA.w (CA.idx i.val)) (CA.w (CA.idx (i + 1).val))
    rw [hval]
    rcases CA.idx_succ hi with h | ⟨h1, h2⟩
    · rw [h]; exact CA.next_w hS (by rw [← h]; exact CA.idx_lt _)
    · rw [h1, h2]; exact CA.next_w_wrap hS
  · intro d hd
    obtain ⟨x, hx, hdx⟩ := CA.exists_cut_of_split hS hd
    obtain ⟨s, hs, rfl⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨⟨j, by omega⟩, ?_⟩
    rw [hneg]
    show CA.disc.vert d = CA.disc.vert (CA.w ((CA.r0 + j) % CA.N))
    rw [hjs]; exact hdx
  · intro j hj d hd
    rw [hneg] at hd
    exact (CA.ee_high hS hj).1 d hd
  · intro j hj d hd hH
    rw [hneg] at hd ⊢
    exact (CA.ee_high hS hj).2 d hd hH
  · intro j hj1 hj2 d hd
    rw [hneg] at hd
    exact (CA.ee_low hS hj1 hj2).1 d hd
  · intro j hj1 hj2 d hd hL
    rw [hneg] at hd ⊢
    exact (CA.ee_low hS hj1 hj2).2 d hd hL
  · intro j hj d hd
    rw [hneg] at hd
    have hjN : j.val < CA.N := by have := j.isLt; omega
    rcases hj with ⟨h1, h2⟩ | h1
    · exact CA.ee_mixed1 hS h1 h2 d hd
    · exact CA.ee_mixed2 hS h1 hjN d hd
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
public noncomputable def K (hMs : M.IsSimple) (hZ : S.cut.IsSphere) : Disc (CA.disc.addApex CD.m' CD.c) :=
  CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
lemma stripNat_lt' (j : Fin (CD.m' + 1)) : stripNat CD.Kk CD.e1 j < CD.m' + 1 := by
  have h1 := j.isLt
  have hn := CD.hn
  have h2 := stripNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)
  omega
public def pairing : Pairing (CD.m' + 1) where
  π j := ⟨stripNat CD.Kk CD.e1 j, CD.stripNat_lt' j⟩
  invol j := by
    apply Fin.ext
    have h1 := j.isLt
    have hn := CD.hn
    exact stripNat_stripNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j.val) (by omega)
end CylDisc
end GNW.CMap
end

-- === MOD 69: GNW.SphereHomology ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {N : CMap D}
public structure SphTreeCotree (M : CMap D) where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
  cover : ∀ d, T.IsTreeDart d ∨ T'.IsTreeDart d
theorem IsSphere.exists_sphTreeCotree (h : N.IsSphere) [Nonempty D] :
    Nonempty N.SphTreeCotree := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hreach : ∀ v, Relation.ReflTransGen (N.AStep fun _ => True) (N.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := N.vert_surjective v
    induction h.1 d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [N.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := N.exists_bfsTree (fun _ => True) (N.vert d0) hreach
  have hreach' : ∀ v, Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (N.homDual.vert d0) v := by
    let R : N.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (N.homDual.AStep fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) v
    let b : N.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : N.BalancedN (fun d => b (N.face d)) := N.balancedN_face b
    have hsupp : ∀ d, N.flowN (fun d => b (N.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (N.face d) → R (N.face (N.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (N.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (N.face (N.α d)) → R (N.face d) := fun hR =>
        hR.tail ⟨N.α d, hT', rfl, by show N.face (N.α (N.α d)) = N.face d; rw [N.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (N.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (N.flowN_α _) hbal hsupp
    have hc : ∀ d, b (N.face (N.α d)) = b (N.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (N.face e) = b (N.face d0) := by
      intro e
      induction h.1 d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← N.face_α_eq_face_σ, hc]; exact ih
        · rw [hc]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := N.homDual.vert_surjective v
    have h0 : b (N.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := N.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (N.homDual.vert d0) hreach'
  have hdual : ∀ d, T'.IsTreeDart d → ¬ T.IsTreeDart d := by
    rintro d ⟨u, hu, rfl | rfl⟩
    · exact T'.par_A u hu
    · exact fun h' => T'.par_A u hu ((T.isTreeDart_α).1 h')
  have hV : Fintype.card N.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.vert d0⟩
  have hF : Fintype.card N.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨N.homDual.vert d0⟩
  have heu : (Fintype.card N.Vertex : ℤ) - Fintype.card N.Edge +
      Fintype.card N.homDual.Vertex = 2 := by
    have := h.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card N.Face = Fintype.card N.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset N.Edge := T.edges
  let E2 : Finset N.Edge := T'.edges
  have hmem1 : ∀ d, N.edge d ∈ E1 ↔ T.IsTreeDart d := T.mem_edges_edge
  have hmem2 : ∀ d, N.edge d ∈ E2 ↔ T'.IsTreeDart d := T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := N.edge_surjective e
    exact hdual d ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card N.Vertex - 1 := T.card_edges
  have hc2 : E2.card = Fintype.card N.homDual.Vertex - 1 := T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hL' : (E1 ∪ E2)ᶜ = ∅ := Finset.card_eq_zero.1 hL
  refine ⟨⟨N.vert d0, T, N.homDual.vert d0, T', fun d => ?_⟩⟩
  by_cases h1 : T.IsTreeDart d
  · exact Or.inl h1
  by_cases h2 : T'.IsTreeDart d
  · exact Or.inr h2
  exfalso
  have hd : N.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [hL'] at hd
  simp at hd
namespace SphTreeCotree
variable {M : CMap D}
theorem exists_vertexPotential (K : M.SphTreeCotree) (η : D → ℤ) (hη : M.IsCocycle η) :
    ∃ P : M.Vertex → ℤ, ∀ d, η d = P (M.head d) - P (M.vert d) := by
  obtain ⟨hηα, hηF⟩ := hη
  set a := K.T.pot η with ha
  refine ⟨a, fun d => ?_⟩
  let ζ : D → ℤ := fun d => η d - (a (M.head d) - a (M.vert d))
  have hζα : ∀ d, ζ (M.homDual.α d) = -ζ d := by
    intro d
    show η (M.α d) - (a (M.head (M.α d)) - a (M.vert (M.α d))) =
      -(η d - (a (M.head d) - a (M.vert d)))
    have hh : M.head (M.α d) = M.vert d := by simp [head]
    have hv : M.vert (M.α d) = M.head d := rfl
    rw [hηα, hh, hv]
    ring
  have hζsum : ∀ v : M.homDual.Vertex,
      ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), ζ d = 0 := by
    intro v
    have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), η d = 0 := hηF v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v),
        (a (M.head d) - a (M.vert d)) = 0 := M.sum_face_coboundary a v
    simp only [ζ]
    rw [Finset.sum_sub_distrib, e1, e2, sub_zero]
  have hζsupp : ∀ d, ζ d ≠ 0 → K.T'.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exfalso
      apply hd
      show η d - (a (M.head d) - a (M.vert d)) = 0
      rw [K.T.eq_coboundary_of_isTreeDart η hηα h]
      ring
    · exact h
  have hζ := K.T'.eq_zero_of_balanced ζ hζα hζsum hζsupp
  have := congrFun hζ d
  simp only [ζ, Pi.zero_apply] at this
  linarith
theorem exists_facePotential (K : M.SphTreeCotree) (n : D → ℤ) (hn : M.BalancedN n) :
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d)) := by
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := K.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d =>
    M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, K.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [K.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  have hgsupp : ∀ d, g d ≠ 0 → K.T.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h
    · exact h
    · exact absurd (hg_dual d h) hd
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hg := K.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨fun F => -p F, fun d => ?_⟩
  have := congrFun hg d
  simp only [g, Pi.zero_apply] at this
  show M.flowN n d = -p (M.homDual.vert d) - -p (M.homDual.head d)
  linarith
end SphTreeCotree
theorem IsSphere.exists_vertexPotential (hs : N.IsSphere) (η : D → ℤ) (hη : N.IsCocycle η) :
    ∃ P : N.Vertex → ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_vertexPotential η hη
theorem IsSphere.exists_vertexPotential₂ (hs : N.IsSphere) (η : D → ℤ × ℤ)
    (hα : ∀ d, η (N.α d) = -η d)
    (hF : ∀ F : N.Face, ∑ d ∈ Finset.univ.filter (fun d => N.face d = F), η d = 0) :
    ∃ P : N.Vertex → ℤ × ℤ, ∀ d, η d = P (N.head d) - P (N.vert d) := by
  have h1 : N.IsCocycle (fun d => (η d).1) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).1 = -(η d).1
      rw [hα]; rfl
    · rw [← Prod.fst_sum, hF F]; rfl
  have h2 : N.IsCocycle (fun d => (η d).2) := by
    refine ⟨fun d => ?_, fun F => ?_⟩
    · show (η (N.α d)).2 = -(η d).2
      rw [hα]; rfl
    · rw [← Prod.snd_sum, hF F]; rfl
  obtain ⟨P1, hP1⟩ := hs.exists_vertexPotential _ h1
  obtain ⟨P2, hP2⟩ := hs.exists_vertexPotential _ h2
  refine ⟨fun v => (P1 v, P2 v), fun d => ?_⟩
  ext
  · exact hP1 d
  · exact hP2 d
theorem IsSphere.exists_facePotential (hs : N.IsSphere) (m : D → ℤ) (hm : N.BalancedN m) :
    ∃ b : N.Face → ℤ, ∀ d, N.flowN m d = b (N.face d) - b (N.face (N.α d)) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact ⟨fun _ => 0, fun d => isEmptyElim d⟩
  · obtain ⟨K⟩ := hs.exists_sphTreeCotree
    exact K.exists_facePotential m hm
end GNW.CMap
end

-- === MOD 70: GNW.TorusLevel ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
omit [Fintype D] [DecidableEq D] in
@[simp] private lemma vert_σ_pow_m70 (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
omit [Fintype D] [DecidableEq D] in
@[simp] private lemma vert_σ_symm_m70 (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  conv_rhs => rw [← M.σ.apply_symm_apply d]
  rw [M.vert_σ]
omit [Fintype D] [DecidableEq D] in
@[simp] private lemma head_α_m70 (d : D) : M.head (M.α d) = M.vert d := by
  simp [head]
omit [Fintype D] [DecidableEq D] in
private lemma vert_α_m70 (d : D) : M.vert (M.α d) = M.head d := rfl
public def IsCornerFace (v : M.Vertex) (F : M.Face) : Prop := ∃ c, M.vert c = v ∧ M.cornerFace c = F
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_cornerFace (c : D) : M.IsCornerFace (M.vert c) (M.cornerFace c) := ⟨c, rfl, rfl⟩
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_face (d : D) : M.IsCornerFace (M.vert d) (M.face d) :=
  ⟨M.σ.symm d, by simp, by simp [cornerFace]⟩
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_face_α (d : D) : M.IsCornerFace (M.vert d) (M.face (M.α d)) :=
  ⟨d, rfl, M.cornerFace_eq d⟩
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_head_face (d : D) : M.IsCornerFace (M.head d) (M.face d) := by
  have := M.isCornerFace_face_α (M.α d)
  simpa [vert_α_m70] using this
omit [Fintype D] [DecidableEq D] in
lemma isCornerFace_head_face_α (d : D) : M.IsCornerFace (M.head d) (M.face (M.α d)) := by
  have := M.isCornerFace_face (M.α d)
  simpa [vert_α_m70] using this
lemma crossing_even (p : M.Face → Prop) [DecidablePred p] (v : M.Vertex) :
    Even (Finset.univ.filter fun d => M.vert d = v ∧ ¬ (p (M.face d) ↔ p (M.face (M.α d)))).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  set S := Finset.univ.filter fun d => M.vert d = v with hS
  have h1 : ((Finset.univ.filter fun d => M.vert d = v ∧
      ¬ (p (M.face d) ↔ p (M.face (M.α d)))).card : ZMod 2) =
      ∑ d ∈ S, ((if p (M.face d) then 1 else 0) + (if p (M.face (M.α d)) then 1 else 0)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases ha : p (M.face d) <;> by_cases hb : p (M.face (M.α d)) <;> simp [ha, hb]; decide
  have h2 : ∑ d ∈ S, (if p (M.face (M.α d)) then (1 : ZMod 2) else 0) =
      ∑ d ∈ S, (if p (M.face d) then (1 : ZMod 2) else 0) := by
    refine Finset.sum_nbij' (fun d => M.σ d) (fun d => M.σ.symm d) ?_ ?_ ?_ ?_ ?_
    · intro d hd; simpa [hS] using hd
    · intro d hd; simpa [hS] using hd
    · intro d _; simp
    · intro d _; simp
    · intro d _; rw [M.face_α_eq_face_σ]
  rw [h1, Finset.sum_add_distrib, h2]
  generalize ∑ d ∈ S, (if p (M.face d) then (1 : ZMod 2) else 0) = x
  fin_cases x <;> decide
lemma degIn_eq_card (F : Finset D) (v : M.Vertex) :
    M.degIn F v = (F.filter fun d => M.vert d = v).card := rfl
omit [Fintype D] [DecidableEq D] in
lemma fReach_symm {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, by simp⟩ ih
omit [Fintype D] [DecidableEq D] in
lemma fReach_mono {F G : Finset D} (hFG : F ⊆ G) {v w : M.Vertex} (h : M.FReach F v w) :
    M.FReach G v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, h1, h2⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨d, hFG hd, h1, h2⟩
omit [Fintype D] [DecidableEq D] in
lemma fReach_single {F : Finset D} {d : D} (hd : d ∈ F) : M.FReach F (M.vert d) (M.head d) :=
  Relation.ReflTransGen.single ⟨d, hd, rfl, rfl⟩
public structure IsSimplePathIn (F Q : Finset D) (x y : M.Vertex) : Prop where
  sub : Q ⊆ F
  α_mem : ∀ d ∈ Q, M.α d ∈ Q
  deg_x : M.degIn Q x = 1
  deg_y : M.degIn Q y = 1
  deg_mid : ∀ v, v ≠ x → v ≠ y → M.degIn Q v = 0 ∨ M.degIn Q v = 2
  reach : M.FReach Q x y
  conn : ∀ d ∈ Q, M.FReach Q (M.vert d) x
namespace IsSimplePathIn
variable {M} {F Q : Finset D} {x y : M.Vertex}
lemma symm (h : M.IsSimplePathIn F Q x y) : M.IsSimplePathIn F Q y x where
  sub := h.sub
  α_mem := h.α_mem
  deg_x := h.deg_y
  deg_y := h.deg_x
  deg_mid v h1 h2 := h.deg_mid v h2 h1
  reach := M.fReach_symm h.α_mem h.reach
  conn d hd := (h.conn d hd).trans h.reach
end IsSimplePathIn
end CMap
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
lemma vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by simp [tDart, ω]
lemma head_α_tDart (i : Fin K.n) : M.head (M.α (K.tDart i)) = K.ω := by simp [K.vert_tDart]
lemma vert_α_tDart (i : Fin K.n) : M.vert (M.α (K.tDart i)) = K.t i := rfl
lemma t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (K.vert_tDart i)
lemma t_injective : Injective K.t := fun i j h => K.term_inj i j h
lemma tDart_injective : Injective K.tDart := fun i j h => K.t_injective (by simp [t, h])
lemma n_pos : 0 < K.n := by
  rw [← K.deg_ω]; exact Finset.card_pos.2 ⟨K.x0, by simp⟩
lemma exists_tDart {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [ω] using K.vert_tDart i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ K.tDart_injective]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩
lemma σ_pow_n : (M.σ ^ K.n) K.x0 = K.x0 := by
  have hv : M.vert ((M.σ ^ K.n) K.x0) = K.ω := by simp [ω]
  obtain ⟨i, hi⟩ := K.exists_tDart hv
  have hlt := i.isLt
  have h2 : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
    apply (M.σ ^ (i : ℕ)).injective
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact hi.symm
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by simp [tDart, h0]
    rw [← hi, this]
  · exfalso
    have : K.tDart ⟨K.n - i, by omega⟩ = K.tDart ⟨0, K.n_pos⟩ := by
      simp [tDart, h2]
    have := congrArg Fin.val (K.tDart_injective this)
    simp at this; omega
lemma σ_pow_mod (k : ℕ) : (M.σ ^ (k % K.n)) K.x0 = (M.σ ^ k) K.x0 := by
  have h : ∀ m : ℕ, (M.σ ^ (K.n * m)) K.x0 = K.x0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, K.σ_pow_n, ih]
  conv_rhs => rw [← Nat.mod_add_div k K.n, pow_add, Perm.mul_apply, h]
public def prev (i : Fin K.n) : Fin K.n := ⟨((i : ℕ) + K.n - 1) % K.n, Nat.mod_lt _ K.n_pos⟩
lemma σ_tDart_prev (i : Fin K.n) : M.σ (K.tDart (K.prev i)) = K.tDart i := by
  simp only [tDart, prev]
  rw [K.σ_pow_mod, ← Perm.mul_apply, ← pow_succ']
  have : (i : ℕ) + K.n - 1 + 1 = i + K.n := by have := K.n_pos; omega
  rw [this, pow_add, Perm.mul_apply, K.σ_pow_n]
public def gap (i : Fin K.n) : M.Face := M.cornerFace (K.tDart i)
lemma face_α_tDart (i : Fin K.n) : M.face (M.α (K.tDart i)) = K.gap i := (M.cornerFace_eq _).symm
lemma face_tDart (i : Fin K.n) : M.face (K.tDart i) = K.gap (K.prev i) := by
  rw [gap, CMap.cornerFace, K.σ_tDart_prev]
lemma eq_α_tDart {d : D} {i : Fin K.n} (h1 : M.vert d = K.t i) (h2 : M.head d = K.ω) :
    d = M.α (K.tDart i) :=
  K.noMulti d _ (by rw [h1]; rfl) (by rw [h2, CMap.head_α_m70, K.vert_tDart])
lemma head_ne_ω_of_not_t {d : D} (hv : ∀ i, M.vert d ≠ K.t i) : M.head d ≠ K.ω := by
  intro h
  obtain ⟨i, hi⟩ := K.exists_tDart (show M.vert (M.α d) = K.ω from h)
  apply hv i
  simp [t, hi]
public def IsLip (g : M.Face → ℤ) : Prop :=
  ∀ c c' : D, M.vert c = M.vert c' → M.vert c ≠ K.ω →
    |g (M.cornerFace c) - g (M.cornerFace c')| ≤ 1
variable {K} in
lemma IsLip.le {g : M.Face → ℤ} (hg : K.IsLip g) {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : |g F - g F'| ≤ 1 := by
  obtain ⟨c, rfl, rfl⟩ := hF
  obtain ⟨c', hc', rfl⟩ := hF'
  exact hg c c' hc'.symm hv
variable {K} in
lemma IsLip.faces {g : M.Face → ℤ} (hg : K.IsLip g) {d : D} (hd : M.vert d ≠ K.ω) :
    |g (M.face d) - g (M.face (M.α d))| ≤ 1 :=
  hg.le hd (M.isCornerFace_face d) (M.isCornerFace_face_α d)
public def IsStep (t a b : ℤ) : Prop := (a = t - 1 ∧ b = t) ∨ (a = t ∧ b = t - 1)
public instance (t a b : ℤ) : Decidable (IsStep t a b) := by unfold IsStep; infer_instance
lemma IsStep.symm {t a b : ℤ} (h : IsStep t a b) : IsStep t b a := by
  unfold IsStep at *; omega
lemma isStep_iff_cross {t a b : ℤ} (h : |a - b| ≤ 1) : IsStep t a b ↔ ¬ (a < t ↔ b < t) := by
  rw [abs_le] at h
  unfold IsStep
  constructor
  · intro h1 h2; omega
  · intro h1
    by_cases ha : a < t <;> by_cases hb : b < t <;> simp_all <;> omega
public def layer (g : M.Face → ℤ) (t : ℤ) : Finset D :=
  Finset.univ.filter fun d =>
    M.vert d ≠ K.ω ∧ M.head d ≠ K.ω ∧ IsStep t (g (M.face d)) (g (M.face (M.α d)))
lemma mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} :
    d ∈ K.layer g t ↔
      M.vert d ≠ K.ω ∧ M.head d ≠ K.ω ∧ IsStep t (g (M.face d)) (g (M.face (M.α d))) := by
  simp [layer]
lemma α_mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} (h : d ∈ K.layer g t) :
    M.α d ∈ K.layer g t := by
  rw [mem_layer] at *
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, by simpa using h1, by simpa using h3.symm⟩
lemma layer_deg_ω (g : M.Face → ℤ) (t : ℤ) : M.degIn (K.layer g t) K.ω = 0 := by
  rw [CMap.degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  exact (K.mem_layer.1 hd).1 h
public def Straddles (g : M.Face → ℤ) (t : ℤ) (i : Fin K.n) : Prop :=
  IsStep t (g (K.gap (K.prev i))) (g (K.gap i))
public instance (g : M.Face → ℤ) (t : ℤ) : DecidablePred (K.Straddles g t) := fun i => by
  unfold Straddles; infer_instance
theorem layer_deg_even {g : M.Face → ℤ} (hg : K.IsLip g) (t : ℤ) {v : M.Vertex}
    (hv : v ≠ K.ω) (hvt : ∀ i, v ≠ K.t i) : Even (M.degIn (K.layer g t) v) := by
  have := M.crossing_even (fun F => g F < t) v
  rw [CMap.degIn_eq_card]
  convert this using 2
  ext d
  simp only [Finset.mem_filter, K.mem_layer, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, rfl⟩
    exact ⟨rfl, (isStep_iff_cross (hg.faces h1)).1 h3⟩
  · rintro ⟨rfl, h5⟩
    exact ⟨⟨hv, K.head_ne_ω_of_not_t hvt, (isStep_iff_cross (hg.faces hv)).2 h5⟩, rfl⟩
theorem layer_deg_t_odd_iff {g : M.Face → ℤ} (hg : K.IsLip g) (t : ℤ) (i : Fin K.n) :
    Odd (M.degIn (K.layer g t) (K.t i)) ↔ K.Straddles g t i := by
  set e := M.α (K.tDart i) with he_def
  set C := Finset.univ.filter fun d =>
    M.vert d = K.t i ∧ ¬ (g (M.face d) < t ↔ g (M.face (M.α d)) < t) with hC_def
  have hC : Even C.card := M.crossing_even (fun F => g F < t) (K.t i)
  have hL : (K.layer g t).filter (fun d => M.vert d = K.t i) = C.erase e := by
    ext d
    simp only [Finset.mem_filter, K.mem_layer, Finset.mem_erase, Finset.mem_univ, true_and, C]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨?_, h4, (isStep_iff_cross (hg.faces h1)).1 h3⟩
      rintro rfl
      exact h2 (K.head_α_tDart i)
    · rintro ⟨hne, h4, h5⟩
      have h1 : M.vert d ≠ K.ω := h4 ▸ K.t_ne_ω i
      have h2 : M.head d ≠ K.ω := fun h => hne (K.eq_α_tDart h4 h)
      exact ⟨⟨h1, h2, (isStep_iff_cross (hg.faces h1)).2 h5⟩, h4⟩
  have hve : M.vert e = K.t i := rfl
  have heC : e ∈ C ↔ K.Straddles g t i := by
    have hclose := hg.faces (show M.vert e ≠ K.ω from hve ▸ K.t_ne_ω i)
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hve]
    rw [← isStep_iff_cross hclose]
    simp only [e, CMap.α_α', K.face_α_tDart, K.face_tDart, Straddles]
    constructor <;> intro h <;> exact IsStep.symm h
  rw [CMap.degIn_eq_card, hL, ← heC]
  by_cases he : e ∈ C
  · simp only [he, iff_true]
    rw [Finset.card_erase_of_mem he]
    obtain ⟨k, hk⟩ := hC
    have : 0 < C.card := Finset.card_pos.2 ⟨e, he⟩
    exact ⟨k - 1, by omega⟩
  · simp only [he, iff_false]
    rw [Finset.erase_eq_of_notMem he, Nat.not_odd_iff_even]
    exact hC
theorem layer_unique {g : M.Face → ℤ} (hg : K.IsLip g) {t t' : ℤ} {v : M.Vertex}
    (h : M.degIn (K.layer g t) v ≠ 0) (h' : M.degIn (K.layer g t') v ≠ 0) : t = t' := by
  obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 h
  obtain ⟨d', hd'⟩ := Finset.card_ne_zero.1 h'
  simp only [Finset.mem_filter, K.mem_layer] at hd hd'
  obtain ⟨⟨h1, -, h3⟩, rfl⟩ := hd
  obtain ⟨⟨-, -, h3'⟩, hv⟩ := hd'
  have a1 := hg.le h1 (M.isCornerFace_face d) (by rw [← hv]; exact M.isCornerFace_face d')
  have a2 := hg.le h1 (M.isCornerFace_face d) (by rw [← hv]; exact M.isCornerFace_face_α d')
  have a3 := hg.le h1 (M.isCornerFace_face_α d) (by rw [← hv]; exact M.isCornerFace_face d')
  have a4 := hg.le h1 (M.isCornerFace_face_α d) (by rw [← hv]; exact M.isCornerFace_face_α d')
  rw [abs_le] at a1 a2 a3 a4
  unfold IsStep at h3 h3'
  omega
end Disc
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public def dartGraph (F : Finset D) : SimpleGraph M.Vertex :=
  SimpleGraph.fromRel fun v w => ∃ d ∈ F, M.vert d = v ∧ M.head d = w
omit [Fintype D] [DecidableEq D] in
lemma dartGraph_adj {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex} :
    (M.dartGraph F).Adj v w ↔ v ≠ w ∧ ∃ d ∈ F, M.vert d = v ∧ M.head d = w := by
  simp only [dartGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | ⟨d, hd, h1, h2⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, M.α d, hF d hd, by rw [vert_α_m70, h2], by rw [head_α_m70, h1]⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩
lemma reachable_of_fReach {F : Finset D} {v w : M.Vertex} (h : M.FReach F v w) :
    (M.dartGraph F).Reachable v w := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    by_cases hbc : M.vert d = M.head d
    · rw [← hbc]; exact ih
    · refine ih.trans (SimpleGraph.Adj.reachable ?_)
      simp only [dartGraph, SimpleGraph.fromRel_adj]
      exact ⟨hbc, Or.inl ⟨d, hd, rfl, rfl⟩⟩
omit [Fintype D] [DecidableEq D] in
lemma fReach_of_walk {F Q : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {x y : M.Vertex}
    (p : (M.dartGraph F).Walk x y)
    (hQ : ∀ d ∈ F, s(M.vert d, M.head d) ∈ p.edges → d ∈ Q) :
    ∀ {a b : M.Vertex} (q : (M.dartGraph F).Walk a b), (∀ e ∈ q.edges, e ∈ p.edges) →
      ∀ u ∈ q.support, M.FReach Q a u := by
  intro a b q
  induction q with
  | nil =>
    intro _ u hu
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    rw [hu]
    exact Relation.ReflTransGen.refl
  | cons hadj q' ih =>
    rename_i a' c _
    intro hq u hu
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Relation.ReflTransGen.refl
    · have hedge : s(a', c) ∈ p.edges := hq _ (by simp)
      obtain ⟨-, d, hd, h1, h2⟩ := (M.dartGraph_adj hF).1 hadj
      have hdQ : d ∈ Q := hQ d hd (by rw [h1, h2]; exact hedge)
      exact Relation.ReflTransGen.head ⟨d, hdQ, h1, h2⟩
        (ih (fun e he => hq e (by simp [he])) u hu)
public def level (g : M.Face → ℤ) (d : D) : ℤ := max (g (M.face d)) (g (M.face (M.α d)))
omit [Fintype D] [DecidableEq D] in
lemma level_α (g : M.Face → ℤ) (d : D) : M.level g (M.α d) = M.level g d := by
  simp [level, max_comm]
public def layerUnion (g : M.Face → ℤ) (Q : ℤ → Finset D) : Finset D :=
  Finset.univ.filter fun d => d ∈ Q (M.level g d)
end CMap
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
include K in
theorem exists_simplePath {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {x y : M.Vertex}
    (hxy : x ≠ y) (h : M.FReach F x y) : ∃ Q, M.IsSimplePathIn F Q x y := by
  obtain ⟨p, hp⟩ := (M.reachable_of_fReach h).some.toPath
  set Q := F.filter fun d => s(M.vert d, M.head d) ∈ p.edges with hQdef
  have hQ : ∀ d ∈ F, s(M.vert d, M.head d) ∈ p.edges → d ∈ Q := fun d hd he =>
    Finset.mem_filter.2 ⟨hd, he⟩
  have hdeg : ∀ v, M.degIn Q v = (p.toSubgraph.neighborSet v).ncard := by
    intro v
    have hset : p.toSubgraph.neighborSet v =
        (((Q.filter fun d => M.vert d = v).image M.head : Finset M.Vertex) : Set M.Vertex) := by
      ext w
      simp only [SimpleGraph.Subgraph.mem_neighborSet,
        SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_filter, Q]
      constructor
      · intro hw
        obtain ⟨-, d, hd, h1, h2⟩ := (M.dartGraph_adj hF).1 (p.adj_of_mem_edges hw)
        exact ⟨d, ⟨⟨hd, by rw [h1, h2]; exact hw⟩, h1⟩, h2⟩
      · rintro ⟨d, ⟨⟨_, he⟩, h1⟩, h2⟩
        rw [← h1, ← h2]
        exact he
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, CMap.degIn_eq_card]
    intro d hd e he hde
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd he
    exact K.noMulti d e (by rw [hd.2, he.2]) hde
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hxy
  have hQα : ∀ d ∈ Q, M.α d ∈ Q := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hF d hd.1, ?_⟩
    rw [CMap.vert_α_m70, CMap.head_α_m70, Sym2.eq_swap]
    exact hd.2
  have hreach := M.fReach_of_walk hF p hQ p (fun e he => he)
  refine ⟨Q, Finset.filter_subset _ _, hQα, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdeg, hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
  · rw [hdeg, hp.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
  · intro v hvx hvy
    rw [hdeg]
    by_cases hv : v ∈ p.support
    · right
      obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hv
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hvx (by rw [← hk, SimpleGraph.Walk.getVert_zero])
      have hkl' : k < p.length := by
        rcases lt_or_eq_of_le hkl with h | h
        · exact h
        · exact absurd (by rw [← hk, h, SimpleGraph.Walk.getVert_length]) hvy
      rw [← hk]
      exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hk0 hkl'
    · left
      rw [Set.ncard_eq_zero]
      ext w
      simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hw
      exact hv (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hw)
  · exact hreach y p.end_mem_support
  · intro d hd
    have hmem : M.vert d ∈ p.support :=
      p.fst_mem_support_of_mem_edges (Finset.mem_filter.1 hd).2
    exact M.fReach_symm hQα (hreach _ hmem)
theorem layer_fReach {g : M.Face → ℤ} (hg : K.IsLip g) {t : ℤ} {i j : Fin K.n} (hij : i ≠ j)
    (hi : K.Straddles g t i) (hj : K.Straddles g t j)
    (honly : ∀ k, K.Straddles g t k → k = i ∨ k = j) :
    M.FReach (K.layer g t) (K.t i) (K.t j) := by
  classical
  set L := K.layer g t with hL
  set C := Finset.univ.filter fun v => M.FReach L (K.t i) v with hC
  set E := L.filter fun d => M.vert d ∈ C with hE
  have hEeven : ((E.card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => M.α d) ?_ ?_ ?_ ?_
    · intro d _; simp only [Nat.cast_one]; decide
    · intro d _ _; exact M.α_ne d
    · intro d hd
      simp only [E, C, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨K.α_mem_layer hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩
    · intro d _; simp
  have hsum : E.card = ∑ v ∈ C, M.degIn L v := by
    rw [Finset.card_eq_sum_card_fiberwise (s := E) (f := M.vert) (t := C)
      (fun d hd => (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [CMap.degIn_eq_card, hE, Finset.filter_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hv, h3⟩
  have hti : K.t i ≠ K.t j := K.t_injective.ne hij
  have hterm : ∀ v, ((M.degIn L v : ℕ) : ZMod 2) =
      (if v = K.t i then 1 else 0) + (if v = K.t j then 1 else 0) := by
    intro v
    by_cases hω : v = K.ω
    · subst hω
      rw [K.layer_deg_ω]
      simp [(K.t_ne_ω i).symm, (K.t_ne_ω j).symm]
    by_cases ht : ∃ k, v = K.t k
    · obtain ⟨k, rfl⟩ := ht
      by_cases hk : K.Straddles g t k
      · rw [(ZMod.natCast_eq_one_iff_odd).2 ((K.layer_deg_t_odd_iff hg t k).2 hk)]
        rcases honly k hk with rfl | rfl
        · simp [hti]
        · simp [hti.symm]
      · have hev : Even (M.degIn L (K.t k)) :=
          Nat.not_odd_iff_even.1 (mt (K.layer_deg_t_odd_iff hg t k).1 hk)
        rw [(ZMod.natCast_eq_zero_iff_even).2 hev]
        have hki : k ≠ i := fun h => hk (h ▸ hi)
        have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [K.t_injective.ne hki, K.t_injective.ne hkj]
    · have ht' : ∀ k, v ≠ K.t k := fun k h => ht ⟨k, h⟩
      rw [(ZMod.natCast_eq_zero_iff_even).2 (K.layer_deg_even hg t hω ht')]
      simp [ht' i, ht' j]
  rw [hsum, Nat.cast_sum] at hEeven
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hEeven
  have hiC : K.t i ∈ C := by simp [C]; exact Relation.ReflTransGen.refl
  by_contra hjC
  have hjC' : K.t j ∉ C := by simpa [C] using hjC
  simp only [hiC, hjC', ite_true, ite_false] at hEeven
  exact absurd hEeven (by decide)
theorem exists_layer_path {g : M.Face → ℤ} (hg : K.IsLip g) {t : ℤ} {i j : Fin K.n}
    (hij : i ≠ j) (hi : K.Straddles g t i) (hj : K.Straddles g t j)
    (honly : ∀ k, K.Straddles g t k → k = i ∨ k = j) :
    ∃ Q, M.IsSimplePathIn (K.layer g t) Q (K.t i) (K.t j) :=
  K.exists_simplePath (fun _ hd => K.α_mem_layer hd) (K.t_injective.ne hij)
    (K.layer_fReach hg hij hi hj honly)
lemma level_of_mem_layer {g : M.Face → ℤ} {t : ℤ} {d : D} (h : d ∈ K.layer g t) :
    M.level g d = t := by
  obtain ⟨-, -, h3⟩ := K.mem_layer.1 h
  unfold CMap.level
  unfold IsStep at h3
  rcases h3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact max_eq_right (by omega)
  · exact max_eq_left (by omega)
lemma mem_layerUnion {g : M.Face → ℤ} {Q : ℤ → Finset D} (hsub : ∀ t, Q t ⊆ K.layer g t)
    {d : D} : d ∈ M.layerUnion g Q ↔ ∃ t, d ∈ Q t := by
  simp only [CMap.layerUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨t, ht⟩
    rwa [K.level_of_mem_layer (hsub t ht)]
lemma degIn_layerUnion_eq {g : M.Face → ℤ} (hg : K.IsLip g) {Q : ℤ → Finset D}
    (hsub : ∀ t, Q t ⊆ K.layer g t) {t : ℤ} {d0 : D} (hd0 : d0 ∈ Q t) :
    M.degIn (M.layerUnion g Q) (M.vert d0) = M.degIn (Q t) (M.vert d0) := by
  rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
  congr 1
  ext d
  simp only [Finset.mem_filter, K.mem_layerUnion hsub]
  constructor
  · rintro ⟨⟨t', ht'⟩, hv⟩
    have : t' = t := K.layer_unique hg (v := M.vert d0)
      (Finset.card_ne_zero.2 ⟨d, Finset.mem_filter.2 ⟨hsub t' ht', hv⟩⟩)
      (Finset.card_ne_zero.2 ⟨d0, Finset.mem_filter.2 ⟨hsub t hd0, rfl⟩⟩)
    subst this
    exact ⟨ht', hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨t, h⟩, hv⟩
lemma degIn_layerUnion_zero {g : M.Face → ℤ} {Q : ℤ → Finset D}
    (hsub : ∀ t, Q t ⊆ K.layer g t) {v : M.Vertex} (h : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v) :
    M.degIn (M.layerUnion g Q) v = 0 := by
  rw [CMap.degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd hv
  obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
  exact h t d ht hv
theorem isLinkage_layerUnion {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2)
    (hflat : ∀ i, g (K.gap (K.prev i)) = g (K.gap i) →
      ∀ c, M.vert c = K.t i → g (M.cornerFace c) = g (K.gap i))
    (P : Pairing K.n)
    (hP : ∀ i, P.π i ≠ i → ∃ t, K.Straddles g t i ∧ K.Straddles g t (P.π i))
    (hPfix : ∀ i, P.π i = i → g (K.gap (K.prev i)) = g (K.gap i))
    (Q : ℤ → Finset D)
    (hQ0 : ∀ t, (∀ i, ¬ K.Straddles g t i) → Q t = ∅)
    (hQ : ∀ t i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
      M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j)) :
    K.IsLinkage P (M.layerUnion g Q) := by
  have hpair : ∀ t, (∃ i, K.Straddles g t i) →
      ∃ i j, i ≠ j ∧ K.Straddles g t i ∧ K.Straddles g t j := by
    rintro t ⟨i, hi⟩
    rcases hcount t with h0 | h2
    · exact absurd h0 (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩)
    · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 h2
      have ha : a ∈ Finset.univ.filter (K.Straddles g t) := by rw [hs]; simp
      have hb : b ∈ Finset.univ.filter (K.Straddles g t) := by rw [hs]; simp
      exact ⟨a, b, hab, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩
  have hpath : ∀ t, ∀ d ∈ Q t,
      ∃ i j, i ≠ j ∧ M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j) := by
    intro t d hd
    by_cases hs : ∃ i, K.Straddles g t i
    · obtain ⟨i, j, hij, hi, hj⟩ := hpair t hs
      exact ⟨i, j, hij, hQ t i j hij hi hj⟩
    · rw [hQ0 t (fun i hi => hs ⟨i, hi⟩)] at hd
      simp at hd
  have hsub : ∀ t, Q t ⊆ K.layer g t := by
    intro t d hd
    obtain ⟨i, j, -, hp⟩ := hpath t d hd
    exact hp.sub hd
  have hflat' : ∀ i, P.π i = i → ∀ t, ∀ d ∈ Q t, M.vert d ≠ K.t i := by
    intro i hi t d hd hv
    have h3 := (K.mem_layer.1 (hsub t hd)).2.2
    have e1 := hflat i (hPfix i hi) (M.σ.symm d) (by simpa using hv)
    have e2 := hflat i (hPfix i hi) d hv
    rw [show M.cornerFace (M.σ.symm d) = M.face d by simp [CMap.cornerFace]] at e1
    rw [M.cornerFace_eq] at e2
    rw [e1, e2] at h3
    unfold IsStep at h3
    omega
  have hunion : ∀ t, Q t ⊆ M.layerUnion g Q := fun t d hd =>
    (K.mem_layerUnion hsub).2 ⟨t, hd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    obtain ⟨i, j, -, hp⟩ := hpath t d ht
    exact hunion t (hp.α_mem d ht)
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    exact (K.mem_layer.1 (hsub t ht)).1
  · intro v
    by_cases h : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h
      rw [K.degIn_layerUnion_eq hg hsub hd]
      obtain ⟨i, j, -, hp⟩ := hpath t d hd
      by_cases hvi : M.vert d = K.t i
      · rw [hvi, hp.deg_x]; omega
      by_cases hvj : M.vert d = K.t j
      · rw [hvj, hp.deg_y]; omega
      rcases hp.deg_mid _ hvi hvj with h | h <;> omega
    · have h' : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v := fun t d hd hv => h ⟨t, d, hd, hv⟩
      rw [K.degIn_layerUnion_zero hsub h']
      omega
  · intro i
    by_cases hπ : P.π i = i
    · simp only [hπ, ↓reduceIte]
      exact K.degIn_layerUnion_zero hsub (hflat' i hπ)
    · simp only [hπ, ↓reduceIte]
      obtain ⟨t, hi, hπi⟩ := hP i hπ
      have hp := hQ t i (P.π i) (Ne.symm hπ) hi hπi
      have hpos : 0 < M.degIn (Q t) (K.t i) := by rw [hp.deg_x]; omega
      rw [CMap.degIn_eq_card] at hpos
      obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hd
      rw [← hd.2, K.degIn_layerUnion_eq hg hsub hd.1, hd.2, hp.deg_x]
  · intro v hv
    by_cases h : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h
      rw [K.degIn_layerUnion_eq hg hsub hd]
      obtain ⟨i, j, -, hp⟩ := hpath t d hd
      rcases hp.deg_mid _ (hv i) (hv j) with h | h <;> omega
    · have h' : ∀ t, ∀ d ∈ Q t, M.vert d ≠ v := fun t d hd hv => h ⟨t, d, hd, hv⟩
      rw [K.degIn_layerUnion_zero hsub h']
      omega
  · intro i
    by_cases hπ : P.π i = i
    · rw [hπ]
      exact Relation.ReflTransGen.refl
    · obtain ⟨t, hi, hπi⟩ := hP i hπ
      exact M.fReach_mono (hunion t) (hQ t i (P.π i) (Ne.symm hπ) hi hπi).reach
  · intro d hd
    obtain ⟨t, ht⟩ := (K.mem_layerUnion hsub).1 hd
    obtain ⟨i, j, -, hp⟩ := hpath t d ht
    exact ⟨i, M.fReach_mono (hunion t) (hp.conn d ht)⟩
theorem exists_layerPaths {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2) :
    ∃ Q : ℤ → Finset D, (∀ t, (∀ i, ¬ K.Straddles g t i) → Q t = ∅) ∧
      ∀ t i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
        M.IsSimplePathIn (K.layer g t) (Q t) (K.t i) (K.t j) := by
  have key : ∀ t, ∃ Qt : Finset D, ((∀ i, ¬ K.Straddles g t i) → Qt = ∅) ∧
      ∀ i j, i ≠ j → K.Straddles g t i → K.Straddles g t j →
        M.IsSimplePathIn (K.layer g t) Qt (K.t i) (K.t j) := by
    intro t
    rcases hcount t with h0 | h2
    · refine ⟨∅, fun _ => rfl, fun i j _ hi _ => ?_⟩
      exact absurd h0 (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩)
    · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 h2
      have hmem : ∀ k, K.Straddles g t k ↔ k = a ∨ k = b := by
        intro k
        have := Finset.ext_iff.1 hs k
        simpa using this
      obtain ⟨Qt, hQt⟩ := K.exists_layer_path hg hab ((hmem a).2 (Or.inl rfl))
        ((hmem b).2 (Or.inr rfl)) (fun k hk => (hmem k).1 hk)
      refine ⟨Qt, fun h => absurd ((hmem a).2 (Or.inl rfl)) (h a), ?_⟩
      intro i j hij hi hj
      rcases (hmem i).1 hi with rfl | rfl <;> rcases (hmem j).1 hj with rfl | rfl
      · exact absurd rfl hij
      · exact hQt
      · exact hQt.symm
      · exact absurd rfl hij
  choose Q hQ0 hQ using key
  exact ⟨Q, hQ0, hQ⟩
theorem exists_isLinkage {g : M.Face → ℤ} (hg : K.IsLip g)
    (hcount : ∀ t, (Finset.univ.filter (K.Straddles g t)).card = 0 ∨
      (Finset.univ.filter (K.Straddles g t)).card = 2)
    (hflat : ∀ i, g (K.gap (K.prev i)) = g (K.gap i) →
      ∀ c, M.vert c = K.t i → g (M.cornerFace c) = g (K.gap i))
    (P : Pairing K.n)
    (hP : ∀ i, P.π i ≠ i → ∃ t, K.Straddles g t i ∧ K.Straddles g t (P.π i))
    (hPfix : ∀ i, P.π i = i → g (K.gap (K.prev i)) = g (K.gap i)) :
    ∃ F, K.IsLinkage P F := by
  obtain ⟨Q, hQ0, hQ⟩ := K.exists_layerPaths hg hcount
  exact ⟨_, K.isLinkage_layerUnion hg hcount hflat P hP hPfix Q hQ0 hQ⟩
public def faceGraph : SimpleGraph M.Face where
  Adj F F' := F ≠ F' ∧ ∃ c c', M.vert c = M.vert c' ∧ M.vert c ≠ K.ω ∧
    M.cornerFace c = F ∧ M.cornerFace c' = F'
  symm := ⟨fun _ _ ⟨hne, c, c', h1, h2, h3, h4⟩ => ⟨hne.symm, c', c, h1.symm, h1 ▸ h2, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
public noncomputable def faceDist (F F' : M.Face) : ℕ := K.faceGraph.dist F F'
lemma faceGraph_adj_of_corner {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') (hne : F ≠ F') :
    K.faceGraph.Adj F F' := by
  obtain ⟨c, rfl, rfl⟩ := hF
  obtain ⟨c', hc', rfl⟩ := hF'
  exact ⟨hne, c, c', hc'.symm, hv, rfl, rfl⟩
lemma faceDist_le_one {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : K.faceDist F F' ≤ 1 := by
  by_cases h : F = F'
  · subst h; simp [faceDist]
  · rw [faceDist, SimpleGraph.dist_eq_one_iff_adj.2 (K.faceGraph_adj_of_corner hv hF hF' h)]
lemma faceGraph_reachable_of_corner {v : M.Vertex} (hv : v ≠ K.ω) {F F' : M.Face}
    (hF : M.IsCornerFace v F) (hF' : M.IsCornerFace v F') : K.faceGraph.Reachable F F' := by
  by_cases h : F = F'
  · subst h; exact SimpleGraph.Reachable.refl _
  · exact (K.faceGraph_adj_of_corner hv hF hF' h).reachable
lemma faceGraph_reachable_α (d : D) : K.faceGraph.Reachable (M.face d) (M.face (M.α d)) := by
  by_cases h : M.vert d = K.ω
  · exact K.faceGraph_reachable_of_corner (K.head_ne d h) (M.isCornerFace_head_face d)
      (M.isCornerFace_head_face_α d)
  · exact K.faceGraph_reachable_of_corner h (M.isCornerFace_face d) (M.isCornerFace_face_α d)
theorem faceGraph_connected : K.faceGraph.Connected := by
  have : Nonempty M.Face := ⟨M.face K.x0⟩
  refine ⟨fun F F' => ?_⟩
  obtain ⟨d, rfl⟩ := M.face_surjective F
  obtain ⟨e, rfl⟩ := M.face_surjective F'
  induction K.sphere.1 d e with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih =>
    rcases hst with rfl | rfl
    · rw [← M.face_α_eq_face_σ]
      exact ih.trans (K.faceGraph_reachable_α _)
    · exact ih.trans (K.faceGraph_reachable_α _)
variable {K} in
theorem IsLip.abs_sub_le_faceDist {g : M.Face → ℤ} (hg : K.IsLip g) (F F' : M.Face) :
    |g F - g F'| ≤ K.faceDist F F' := by
  obtain ⟨p, hp⟩ := K.faceGraph_connected.exists_walk_length_eq_dist F F'
  rw [faceDist, ← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons u v w hadj p ih =>
    have h12 : |g u - g v| ≤ 1 := by
      obtain ⟨-, c1, c2, h1, h2, e1, e2⟩ := hadj
      rw [← e1, ← e2]
      exact hg c1 c2 h1 h2
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have := abs_sub_le (g u) (g v) (g w)
    linarith
lemma univ_nonempty_fin : (Finset.univ : Finset (Fin K.n)).Nonempty :=
  ⟨⟨0, K.n_pos⟩, Finset.mem_univ _⟩
public noncomputable def extend (val : Fin K.n → ℤ) (F : M.Face) : ℤ :=
  Finset.univ.inf' K.univ_nonempty_fin fun i => val i + (K.faceDist (K.gap i) F : ℤ)
theorem extend_gap (val : Fin K.n → ℤ)
    (hval : ∀ i j, |val i - val j| ≤ (K.faceDist (K.gap i) (K.gap j) : ℤ)) (j : Fin K.n) :
    K.extend val (K.gap j) = val j := by
  apply le_antisymm
  · refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
    simp [faceDist]
  · refine Finset.le_inf' _ _ fun i _ => ?_
    have := hval i j
    rw [abs_le] at this
    linarith
theorem extend_isLip (val : Fin K.n → ℤ) : K.IsLip (K.extend val) := by
  have key : ∀ F F', K.faceDist F F' ≤ 1 → K.extend val F' ≤ K.extend val F + 1 := by
    intro F F' hFF
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' K.univ_nonempty_fin
      (fun i => val i + (K.faceDist (K.gap i) F : ℤ))
    have htri : K.faceDist (K.gap i) F' ≤ K.faceDist (K.gap i) F + K.faceDist F F' :=
      K.faceGraph_connected.dist_triangle
    have h2 : (K.faceDist (K.gap i) F' : ℤ) ≤ K.faceDist (K.gap i) F + 1 := by
      exact_mod_cast htri.trans (Nat.add_le_add_left hFF _)
    calc K.extend val F' ≤ val i + (K.faceDist (K.gap i) F' : ℤ) :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ ≤ val i + K.faceDist (K.gap i) F + 1 := by linarith
      _ = K.extend val F + 1 := by rw [extend, hi]
  intro c c' hcc hc
  have hF : M.IsCornerFace (M.vert c) (M.cornerFace c) := M.isCornerFace_cornerFace c
  have hF' : M.IsCornerFace (M.vert c) (M.cornerFace c') := ⟨c', hcc.symm, rfl⟩
  have k1 := key _ _ (K.faceDist_le_one hc hF hF')
  have k2 := key _ _ (K.faceDist_le_one hc hF' hF)
  rw [abs_le]
  constructor <;> linarith
variable {K} in
theorem IsLip.max {g h : M.Face → ℤ} (hg : K.IsLip g) (hh : K.IsLip h) :
    K.IsLip fun F => max (g F) (h F) := fun c c' hcc hc =>
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hg c c' hcc hc) (hh c c' hcc hc))
variable {K} in
theorem IsLip.min {g h : M.Face → ℤ} (hg : K.IsLip g) (hh : K.IsLip h) :
    K.IsLip fun F => min (g F) (h F) := fun c c' hcc hc =>
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hg c c' hcc hc) (hh c c' hcc hc))
end Disc
end GNW
end

-- === MOD 71: GNW.TorusCylLinkVert ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
section General
variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)
theorem balanced_of_ne (C : Finset E) (v0 : N.Vertex)
    (h : ∀ v, v ≠ v0 → (C.filter fun d => N.vert d = v).card = (C.filter fun d => N.head d = v).card) :
    N.Balanced C := by
  have e1 : C.card = ∑ v, (C.filter fun d => N.vert d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.vert x))
  have e2 : C.card = ∑ v, (C.filter fun d => N.head d = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (N.head x))
  have s1 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.vert d = v).card) (Finset.mem_univ v0)
  have s2 := Finset.add_sum_erase (Finset.univ : Finset N.Vertex)
    (fun v => (C.filter fun d => N.head d = v).card) (Finset.mem_univ v0)
  have s3 : ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.vert d = v).card =
      ∑ v ∈ (Finset.univ : Finset N.Vertex).erase v0, (C.filter fun d => N.head d = v).card :=
    Finset.sum_congr rfl fun v hv => h v (Finset.ne_of_mem_erase hv)
  intro v
  by_cases hv : v = v0
  · subst hv
    omega
  · exact h v hv
lemma flowN_ind_cases (C : Finset E) (x : E) :
    N.flowN (ind C) x = -1 ∨ N.flowN (ind C) x = 0 ∨ N.flowN (ind C) x = 1 := by
  unfold flowN ind
  split_ifs <;> simp
lemma mem_of_flowN_ind_eq_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = 1) : x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega
lemma α_mem_of_flowN_ind_eq_neg_one {C : Finset E} {x : E} (h : N.flowN (ind C) x = -1) :
    N.α x ∈ C := by
  unfold flowN ind at h
  by_contra hx
  rw [if_neg hx] at h
  split_ifs at h <;> omega
end General
namespace CylArc
variable {CA : CylArc S}
lemma lk_high_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hd : d ∈ A) : CA.High d :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi, fun k hk => hpos.1 k d hd hk⟩
lemma lk_low_of_mem {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {e : D}
    (he : e ∈ A) : CA.Low (M.α e) :=
  ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
    fun k hk => hpos.2.1 k e he hk⟩
lemma lk_not_high_low {d : D} (hs : CA.Split d) (hh : CA.High d) (hl : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hl.1 i hi (hh.1 i hi)
  · exact hl.2 k hk (hh.2 k hk)
lemma lk_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d : D}
    (hs : CA.Split d) : ∃ d' ∈ A, M.vert d' = M.vert d := by
  by_cases hS0 : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hS0
    obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨d', hd'A, (VFCurve.mem_sector_vert hd's).trans hi.symm⟩
  · push_neg at hS0
    rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact absurd hi (hS0 i)
    have hv : M.vert d = M.vert (CA.arc.inC k) :=
      VFCurve.vert_eq_of_cut_vert_eq (S := S) (show S.cut.vert d = S.cut.vert (CA.arc.inC k) from hk)
    obtain ⟨d', hd'A, hd'k⟩ := hpos.2.2 k (fun i h => hS0 i (hv.trans h))
    exact ⟨d', hd'A, (VFCurve.vert_eq_of_cut_vert_eq (S := S)
      (show S.cut.vert d' = S.cut.vert (CA.arc.inC k) from hd'k)).trans hv.symm⟩
lemma lk_disc_vert_iff_of_not_split {d0 : D} (h0 : ¬ CA.Split d0) (d : D) :
    CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 :=
  ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split h0 h.symm).symm⟩
lemma lk_split_of_disc_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') (hs : CA.Split d) :
    CA.Split d' :=
  (CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).1 hs
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma lk_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
public def lkHi (j : Fin (CD.m' + 1)) : Prop := j.val < CD.Kk
public def lkLo (j : Fin (CD.m' + 1)) : Prop := CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
public instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkHi j) := by unfold lkHi; infer_instance
public instance (j : Fin (CD.m' + 1)) : Decidable (CD.lkLo j) := by unfold lkLo; infer_instance
public def lkP (A : Finset D) : D ⊕ (Fin (CD.m' + 1) × Bool) → Prop
  | Sum.inl d => d ∈ A
  | Sum.inr (i, true) => CD.lkHi (-i)
  | Sum.inr (i, false) => CD.lkLo (-i)
public instance (A : Finset D) : DecidablePred (CD.lkP A) := by
  intro x
  rcases x with d | ⟨i, _ | _⟩ <;> unfold lkP <;> infer_instance
public def lkA (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  Finset.univ.filter (CD.lkP A)
@[simp] lemma mem_lkA_inl {A : Finset D} {d : D} : Sum.inl d ∈ CD.lkA A ↔ d ∈ A := by
  simp [lkA, lkP]
@[simp] lemma mem_lkA_inr_true {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, true) ∈ CD.lkA A ↔ CD.lkHi (-i) := by
  simp [lkA, lkP]
@[simp] lemma mem_lkA_inr_false {A : Finset D} {i : Fin (CD.m' + 1)} :
    Sum.inr (i, false) ∈ CD.lkA A ↔ CD.lkLo (-i) := by
  simp [lkA, lkP]
lemma lk_vert_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert d = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]
lemma lk_vert_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, true)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [Ne, CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]
lemma lk_vert_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (i, false)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [CA.disc.addApex_vert_eq_iff CD.lk_hc]
  simp [apexVLabel]
lemma lk_head_inl (d d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔
      CA.disc.vert (M.α d) = CA.disc.vert d0 := by
  rw [head, addApex_α_inl]
  exact CD.lk_vert_inl _ _
lemma lk_head_inr_true (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, true)) =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) ↔ CA.disc.vert (CD.c i) = CA.disc.vert d0 := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_false _ _
lemma lk_head_inr_false (i : Fin (CD.m' + 1)) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).head (Sum.inr (i, false)) ≠
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  rw [head, addApex_α_inr]
  exact CD.lk_vert_inr_true _ _
lemma lk_vert_cases (v : (CA.disc.addApex CD.m' CD.c).Vertex) :
    v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true)) ∨
      ∃ d0, v = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  obtain ⟨x, rfl⟩ := (CA.disc.addApex CD.m' CD.c).vert_surjective v
  rcases x with d | ⟨i, _ | _⟩
  · exact Or.inr ⟨d, rfl⟩
  · exact Or.inr ⟨CD.c i, CA.disc.addApex_vert_inr_false CD.lk_hc i⟩
  · exact Or.inl (CA.disc.addApex_vert_inr_true i)
public def lkOut (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).vert x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)
public def lkIn (A : Finset D) (d0 : D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (CD.lkA A).filter fun x => (CA.disc.addApex CD.m' CD.c).head x =
    (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)
lemma mem_lkOut {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkOut A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkOut]
lemma mem_lkIn {A : Finset D} {d0 : D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.lkIn A d0 ↔ x ∈ CD.lkA A ∧ (CA.disc.addApex CD.m' CD.c).head x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0) := by
  simp [lkIn]
lemma lk_term_iff {j : Fin (CD.m' + 1)} {d0 : D} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j)))
    (i : Fin (CD.m' + 1)) : CA.disc.vert (CD.c i) = CA.disc.vert d0 ↔ -i = j := by
  constructor
  · intro h
    have := CD.hcv (h.trans hj)
    rw [this, neg_neg]
  · rintro rfl
    rw [hj, neg_neg]
theorem lk_vertex {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) (d0 : D) :
    (CD.lkOut A d0).card ≤ 1 ∧ (CD.lkIn A d0).card ≤ 1 ∧
      (CD.lkOut A d0).card = (CD.lkIn A d0).card ∧
      ∀ j : Fin (CD.m' + 1), CA.disc.vert d0 = CA.disc.vert (CD.c (-j)) →
        ((CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val) →
        CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  by_cases h0 : CA.Split d0
  · obtain ⟨j, hj⟩ := CD.split d0 h0
    have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
    have hterm := CD.lk_term_iff hj
    have hsp : ∀ d, M.vert d = M.vert d0 → CA.Split d := fun d hd =>
      (CA.split_iff_of_vert_eq hd).2 h0
    rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
    ·
      obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
      have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
        (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
      have hout : CD.lkOut A d0 = {Sum.inl d1} := by
        ext x
        rw [mem_lkOut, Finset.mem_singleton]
        rcases x with d | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_vert_inl]
          constructor
          · rintro ⟨hdA, hdv⟩
            rw [hA.out_unique hdA hd1A ((CA.vert_eq_of_disc_vert_eq hdv).trans hd1v.symm)]
          · intro h
            cases h
            exact ⟨hd1A, hd1⟩
        · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
          simp only [reduceCtorEq, iff_false, not_and]
          rintro hlo rfl
          unfold lkLo at hlo
          omega
        · simp [lk_vert_inr_true]
      have hin : CD.lkIn A d0 = {Sum.inr (-j, true)} := by
        ext x
        rw [mem_lkIn, Finset.mem_singleton]
        rcases x with e | ⟨i, _ | _⟩
        · rw [mem_lkA_inl, lk_head_inl]
          simp only [reduceCtorEq, iff_false, not_and]
          intro heA hev
          have hh := CD.high j hjH (M.α e) (hev.trans hj)
          exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hev)) hh (hLo heA)
        · simp [lk_head_inr_false]
        · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
          constructor
          · rintro ⟨-, rfl⟩
            simp
          · intro h
            simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
            subst h
            refine ⟨?_, by rw [neg_neg]⟩
            unfold lkHi
            rw [neg_neg]
            exact hjH
      refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
      intro j' hj' hmix
      have : -j = -j' := by
        have := CD.hcv (hj.symm.trans hj')
        exact this
      have hjj : j = j' := neg_injective this
      subst hjj
      omega
    rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
    · rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
      ·
        have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
          constructor
          · ext x
            rw [mem_lkOut]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with d | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_vert_inl]
              intro hdA hdv
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) d (hdv.trans hj)).1 (hHi hdA)
            · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
              rintro hlo rfl
              unfold lkLo at hlo
              omega
            · intro _; exact CD.lk_vert_inr_true _ _
          · ext x
            rw [mem_lkIn]
            simp only [Finset.notMem_empty, iff_false, not_and]
            rcases x with e | ⟨i, _ | _⟩
            · rw [mem_lkA_inl, lk_head_inl]
              intro heA hev
              exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
            · intro _; exact CD.lk_head_inr_false _ _
            · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
              rintro hhi rfl
              unfold lkHi at hhi
              omega
        refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
        intro _ _ _; exact hmix
      ·
        obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
        obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
        have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
          (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
        have hout : CD.lkOut A d0 = {Sum.inr (-j, false)} := by
          ext x
          rw [mem_lkOut, Finset.mem_singleton]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            simp only [reduceCtorEq, iff_false, not_and]
            intro hdA hdv
            have hl := CD.low j hjM hjL d (hdv.trans hj)
            exact CylArc.lk_not_high_low (hsp _ (CA.vert_eq_of_disc_vert_eq hdv)) (hHi hdA) hl
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            constructor
            · rintro ⟨-, rfl⟩
              simp
            · intro h
              simp only [Sum.inr.injEq, Prod.mk.injEq, and_true] at h
              subst h
              refine ⟨?_, by rw [neg_neg]⟩
              unfold lkLo
              rw [neg_neg]
              exact ⟨hjM, hjL⟩
          · simp [lk_vert_inr_true]
        have hin : CD.lkIn A d0 = {Sum.inl e1} := by
          ext x
          rw [mem_lkIn, Finset.mem_singleton]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            constructor
            · rintro ⟨heA, hev⟩
              rw [hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)]
            · intro h
              cases h
              exact ⟨he1A, he1⟩
          · simp [lk_head_inr_false]
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            simp only [reduceCtorEq, iff_false, not_and]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
        refine ⟨by rw [hout]; simp, by rw [hin]; simp, by rw [hout, hin]; simp, ?_⟩
        intro j' hj' hmix
        have hjj : j = j' := neg_injective (CD.hcv (hj.symm.trans hj'))
        subst hjj
        omega
    ·
      have hmix : CD.lkOut A d0 = ∅ ∧ CD.lkIn A d0 = ∅ := by
        constructor
        · ext x
          rw [mem_lkOut]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with d | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_vert_inl]
            intro hdA hdv
            exact (CD.mixed j (Or.inr hjL) d (hdv.trans hj)).1 (hHi hdA)
          · rw [mem_lkA_inr_false, lk_vert_inr_false, hterm]
            rintro hlo rfl
            unfold lkLo at hlo
            omega
          · intro _; exact CD.lk_vert_inr_true _ _
        · ext x
          rw [mem_lkIn]
          simp only [Finset.notMem_empty, iff_false, not_and]
          rcases x with e | ⟨i, _ | _⟩
          · rw [mem_lkA_inl, lk_head_inl]
            intro heA hev
            exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
          · intro _; exact CD.lk_head_inr_false _ _
          · rw [mem_lkA_inr_true, lk_head_inr_true, hterm]
            rintro hhi rfl
            unfold lkHi at hhi
            omega
      refine ⟨by rw [hmix.1]; simp, by rw [hmix.2]; simp, by rw [hmix.1, hmix.2], ?_⟩
      intro _ _ _; exact hmix
  ·
    have hout : CD.lkOut A d0 = (A.filter fun d => M.vert d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkOut, Finset.mem_map]
      rcases x with d | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_vert_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · rw [mem_lkA_inr_false, lk_vert_inr_false]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
      · simp [lk_vert_inr_true]
    have hin : CD.lkIn A d0 = (A.filter fun d => M.head d = M.vert d0).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      rw [mem_lkIn, Finset.mem_map]
      rcases x with e | ⟨i, _ | _⟩
      · rw [mem_lkA_inl, lk_head_inl, CylArc.lk_disc_vert_iff_of_not_split h0]
        simp
      · simp [lk_head_inr_false]
      · rw [mem_lkA_inr_true, lk_head_inr_true]
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false,
          not_and]
        intro _ h
        exact h0 (CylArc.lk_split_of_disc_vert h (CD.term_split i))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hout, Finset.card_map]; exact hA.out_le _
    · rw [hin, Finset.card_map]; exact hA.in_le _
    · rw [hout, hin, Finset.card_map, Finset.card_map]; exact (hA.in_eq_out _).symm
    · intro j hj _
      exact absurd (CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))) h0
theorem lk_balanced {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    (CA.disc.addApex CD.m' CD.c).Balanced (CD.lkA A) := by
  refine balanced_of_ne _ _ ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) fun v hv => ?_
  rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
  · exact absurd h hv
  · exact (CD.lk_vertex hτ hA hSN hpos d0).2.2.1
end CylDisc
end GNW.CMap
end

-- === MOD 72: GNW.TorusCylLinkCorner ===
section
open Equiv Function
namespace GNW.CMap
variable {E : Type*} [Fintype E] [DecidableEq E] (N : CMap E)
private lemma vert_σ_pow_lnk (n : ℕ) (x : E) : N.vert ((N.σ ^ n) x) = N.vert x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]
private lemma corner_step_lnk (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) (y : E) :
    b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
  rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring
private lemma pow_succ_ne_lnk {π : Perm E} {c c' : E} {k : ℕ} (hk : (π ^ k) c = c')
    (hmin : ∀ m < k, (π ^ m) c ≠ c') {i j : ℕ} (hij : i < j) (hj : j < k)
    (heq : (π ^ (i + 1)) c = (π ^ (j + 1)) c) : False := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h1 : (π ^ (p + 1)) c = c := by
    have : (π ^ (i + 1)) ((π ^ (p + 1)) c) = (π ^ (i + 1)) c := by
      rw [← Perm.mul_apply, ← pow_add, heq]
      have e : i + 1 + (p + 1) = i + p + 1 + 1 := by omega
      rw [e]
    exact (π ^ (i + 1)).injective this
  have h2 : (π ^ (k - (p + 1))) c = c' := by
    have : (π ^ k) c = (π ^ (k - (p + 1))) ((π ^ (p + 1)) c) := by
      rw [← Perm.mul_apply, ← pow_add]
      have e : k = k - (p + 1) + (p + 1) := by omega
      rw [← e]
    rw [h1] at this
    rw [← this]
    exact hk
  exact hmin _ (by omega) h2
theorem exists_corner_sub (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {c c' : E} (h : N.vert c = N.vert c') :
    ∃ T : Finset E, (∀ x ∈ T, N.vert x = N.vert c) ∧
      b (N.cornerFace c) - b (N.cornerFace c') = ∑ x ∈ T, f x := by
  classical
  have hsc : N.σ.SameCycle c c' := (N.vert_eq_iff c c').1 h
  have hex : ∃ k : ℕ, (N.σ ^ k) c = c' := hsc.exists_nat_pow_eq
  have hk : (N.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (N.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' (π := N.σ) (h := fun x => -f x)
    (G := fun y => b (N.cornerFace y)) (corner_step_lnk N b f hb) (Nat.find hex) c
  rw [hk] at hpot
  refine ⟨(Finset.range (Nat.find hex)).image (fun j => (N.σ ^ (j + 1)) c), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact vert_σ_pow_lnk N _ _
  · rw [Finset.sum_image]
    · rw [hpot, Finset.sum_neg_distrib]; ring
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact pow_succ_ne_lnk hk hmin hlt hj hij
      · exact pow_succ_ne_lnk hk hmin hlt hi hij.symm
theorem abs_corner_sub_le (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hf : ∀ x, N.vert x = v → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  rw [hsum]
  have hTv : ∀ x ∈ T, N.vert x = v := fun x hx => (hT x hx).trans hc
  have hpt : ∀ x ∈ T,
      f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
    intro x hx
    rcases hf x (hTv x hx) with h | h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hp x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hq x y (hTv x hx.1) (hTv y hy.1) hx.2 hy.2
  rw [abs_le]
  constructor <;> omega
theorem corner_eq_of_zero (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex}
    (hz : ∀ x, N.vert x = v → f x = 0) {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    b (N.cornerFace c) = b (N.cornerFace c') := by
  obtain ⟨T, hT, hsum⟩ := exists_corner_sub N b f hb (hc.trans hc'.symm)
  have h0 : ∑ x ∈ T, f x = 0 := Finset.sum_eq_zero fun x hx => hz x ((hT x hx).trans hc)
  exact sub_eq_zero.1 (hsum.trans h0)
end GNW.CMap
end

-- === MOD 73: GNW.TorusCylLinkArith ===
section
namespace GNW
public def svNat (K e1 i : ℕ) : ℕ :=
  if i < K then i + 1 else if i < K + e1 then K else if i < 2 * K + e1 then 2 * K + e1 - 1 - i else 0
public def hStep (K e1 i : ℕ) : ℤ :=
  (if i < K then 1 else 0) - (if K + e1 ≤ i ∧ i < 2 * K + e1 then 1 else 0)
public def StrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Prop :=
  (i < K ∧ u = i) ∨ (K + e1 ≤ i ∧ i < 2 * K + e1 ∧ u = ((2 * K + e1 - 1 - i : ℕ) : ℤ))
public instance instDecidableStrQ (K e1 : ℕ) (u : ℤ) (i : ℕ) : Decidable (StrQ K e1 u i) := by
  unfold StrQ; infer_instance
lemma svNat_zero (K e1 : ℕ) : (svNat K e1 0 : ℤ) = hStep K e1 0 := by
  unfold svNat hStep
  split_ifs <;> omega
lemma svNat_succ (K e1 i : ℕ) : (svNat K e1 (i + 1) : ℤ) = svNat K e1 i + hStep K e1 (i + 1) := by
  unfold svNat hStep
  split_ifs <;> omega
lemma isStep_sv_iff {K e1 e2 : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) {i : ℕ} (hi : i < 2 * K + e1 + e2)
    (β t : ℤ) :
    Disc.IsStep t (β - svNat K e1 ((i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2)))
      (β - svNat K e1 i) ↔ StrQ K e1 (β - t) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hp : (0 + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = 2 * K + e1 + e2 - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega
  · have hp : (i + (2 * K + e1 + e2) - 1) % (2 * K + e1 + e2) = i - 1 := by
      rw [show i + (2 * K + e1 + e2) - 1 = (i - 1) + (2 * K + e1 + e2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    unfold Disc.IsStep StrQ svNat
    split_ifs <;> omega
lemma card_strQ {K e1 e2 n : ℕ} (hn : n = 2 * K + e1 + e2) (u : ℤ) :
    (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 0 ∨
      (Finset.univ.filter fun i : Fin n => StrQ K e1 u i).card = 2 := by
  by_cases hu : 0 ≤ u ∧ u < K
  · right
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
    have hk : k < K := by omega
    rw [Finset.card_eq_two]
    refine ⟨⟨k, by omega⟩, ⟨2 * K + e1 - 1 - k, by omega⟩, ?_, ?_⟩
    · intro h
      rw [Fin.mk.injEq] at h
      omega
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      unfold StrQ
      omega
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    unfold StrQ
    omega
lemma strQ_pair {K e1 i : ℕ} (h : stripNat K e1 i ≠ i) :
    ∃ u : ℤ, StrQ K e1 u i ∧ StrQ K e1 u (stripNat K e1 i) := by
  by_cases h1 : i < K
  · have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; simp [h1]
    refine ⟨i, ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega
  · have h2 : K + e1 ≤ i ∧ i < 2 * K + e1 := by
      unfold stripNat at h; split_ifs at h <;> omega
    have hs : stripNat K e1 i = 2 * K + e1 - 1 - i := by
      unfold stripNat; split_ifs <;> omega
    refine ⟨((2 * K + e1 - 1 - i : ℕ) : ℤ), ?_, ?_⟩
    · unfold StrQ; omega
    · rw [hs]; unfold StrQ; omega
lemma hStep_of_fix {K e1 i : ℕ} (h : stripNat K e1 i = i) : hStep K e1 i = 0 := by
  unfold stripNat at h
  unfold hStep
  split_ifs at h ⊢ <;> omega
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma pairing_val_strip (j : Fin (CD.m' + 1)) :
    (CD.pairing.π j).val = stripNat CD.Kk CD.e1 j.val := rfl
theorem pairing_noncrossing' : CD.pairing.NonCrossing := by
  intro i j h1 h2 h3
  rw [Fin.lt_def, pairing_val_strip] at h2
  rw [Fin.lt_def, pairing_val_strip, pairing_val_strip] at h3
  rw [Fin.lt_def] at h1
  unfold stripNat at h2 h3
  split_ifs at h2 h3 <;> omega
theorem pairing_leaves' : CD.pairing.leaves.card ≤ 3 := by
  have hsub : CD.pairing.leaves.map Fin.valEmbedding ⊆ {CD.Kk - 1, CD.Kk, CD.m'} := by
    intro x hx
    simp only [Finset.mem_map, Pairing.leaves, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hil := i.isLt
    have hn := CD.hn
    have he1 := CD.he1
    have he2 := CD.he2
    by_cases hlast : i.val = CD.m'
    · exact Or.inr (Or.inr hlast)
    · have hmod : (i.val + 1) % (CD.m' + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.ext_iff, pairing_val_strip, hmod] at hi
      unfold stripNat at hi
      split_ifs at hi <;> omega
  calc CD.pairing.leaves.card = (CD.pairing.leaves.map Fin.valEmbedding).card :=
        (Finset.card_map _).symm
    _ ≤ ({CD.Kk - 1, CD.Kk, CD.m'} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 3 := Finset.card_le_three
theorem pairing_fix_iff' (j : Fin (CD.m' + 1)) :
    CD.pairing.π j = j ↔ (CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val := by
  rw [Fin.ext_iff, pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega
theorem pairing_high_low' (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    CD.Kk + CD.e1 ≤ (CD.pairing.π j).val ∧ (CD.pairing.π j).val < 2 * CD.Kk + CD.e1 := by
  rw [pairing_val_strip]
  unfold stripNat
  simp only [hj, ite_true]
  omega
theorem pairing_low_high' (j : Fin (CD.m' + 1)) (hj1 : CD.Kk + CD.e1 ≤ j.val)
    (hj2 : j.val < 2 * CD.Kk + CD.e1) : (CD.pairing.π j).val < CD.Kk := by
  rw [pairing_val_strip]
  unfold stripNat
  split_ifs <;> omega
end CylDisc
end CMap
end GNW
end

-- === MOD 74: GNW.TorusCylLink ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem pairing_noncrossing : CD.pairing.NonCrossing := CD.pairing_noncrossing'
theorem pairing_leaves : CD.pairing.leaves.card ≤ 3 := CD.pairing_leaves'
theorem pairing_fix_iff (j : Fin (CD.m' + 1)) :
    CD.pairing.π j = j ↔ (CD.Kk ≤ j.val ∧ j.val < CD.Kk + CD.e1) ∨ 2 * CD.Kk + CD.e1 ≤ j.val :=
  CD.pairing_fix_iff' j
theorem pairing_high_low (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    CD.Kk + CD.e1 ≤ (CD.pairing.π j).val ∧ (CD.pairing.π j).val < 2 * CD.Kk + CD.e1 :=
  CD.pairing_high_low' j hj
theorem pairing_low_high (j : Fin (CD.m' + 1)) (hj1 : CD.Kk + CD.e1 ≤ j.val)
    (hj2 : j.val < 2 * CD.Kk + CD.e1) : (CD.pairing.π j).val < CD.Kk :=
  CD.pairing_low_high' j hj1 hj2
theorem exists_linkage {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    ∃ F, (CD.K hMs hZ).IsLinkage CD.pairing F := by
  have hbal : (CA.disc.addApex CD.m' CD.c).BalancedN (ind (CD.lkA A)) :=
    ((CA.disc.addApex CD.m' CD.c).balanced_iff_balancedN _).1 (CD.lk_balanced hτ hA hSN hpos)
  obtain ⟨b, hb⟩ := (CD.K hMs hZ).sphere.exists_facePotential _ hbal
  have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
  have hKn2 : (CD.K hMs hZ).n = 2 * CD.Kk + CD.e1 + CD.e2 := hKn.trans CD.hn
  have htD : ∀ i : Fin (CD.K hMs hZ).n,
      (CD.K hMs hZ).tDart i = Sum.inr (-(Fin.cast hKn i), true) := fun i =>
    CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
      (Fin.cast hKn i)
  have hgap : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) - b ((CD.K hMs hZ).gap i) =
        hStep CD.Kk CD.e1 i.val := by
    intro i
    rw [← (CD.K hMs hZ).face_tDart, ← (CD.K hMs hZ).face_α_tDart, ← hb, htD]
    simp only [CMap.flowN, CMap.ind, addApex_α_inr, Bool.not_true, mem_lkA_inr_true,
      mem_lkA_inr_false, lkHi, lkLo, neg_neg, Fin.coe_cast, hStep]
  obtain ⟨β, hβ⟩ : ∃ β, β = b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev ⟨0, (CD.K hMs hZ).n_pos⟩)) :=
    ⟨_, rfl⟩
  have hval : ∀ k (hk : k < (CD.K hMs hZ).n),
      b ((CD.K hMs hZ).gap ⟨k, hk⟩) = β - (svNat CD.Kk CD.e1 k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := hgap ⟨0, hk⟩
      rw [svNat_zero, hβ]
      simp only at h1
      linarith
    | succ k ih =>
      intro hk
      have h1 := hgap ⟨k + 1, hk⟩
      have hprev : (CD.K hMs hZ).prev ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext
        show (k + 1 + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n = k
        rw [show k + 1 + (CD.K hMs hZ).n - 1 = k + (CD.K hMs hZ).n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprev, ih (by omega)] at h1
      rw [svNat_succ]
      simp only at h1
      push_cast
      linarith
  have hval' : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap i) = β - (svNat CD.Kk CD.e1 i.val : ℤ) :=
    fun i => hval i.val i.isLt
  have hvalP : ∀ i : Fin (CD.K hMs hZ).n, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) =
      β - (svNat CD.Kk CD.e1 ((i.val + (2 * CD.Kk + CD.e1 + CD.e2) - 1) %
        (2 * CD.Kk + CD.e1 + CD.e2)) : ℤ) := by
    intro i
    rw [hval' ((CD.K hMs hZ).prev i)]
    have : ((CD.K hMs hZ).prev i).val = (i.val + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n := rfl
    rw [this]
    generalize (i : ℕ) = iv
    rw [hKn2]
  have hstr : ∀ (t : ℤ) (i : Fin (CD.K hMs hZ).n),
      (CD.K hMs hZ).Straddles b t i ↔ StrQ CD.Kk CD.e1 (β - t) i.val := by
    intro t i
    unfold Disc.Straddles
    rw [hvalP i, hval' i]
    have := i.isLt
    exact isStep_sv_iff CD.he1 CD.he2 (by omega) β t
  have hstr' : ∀ (u : ℤ) (i : Fin (CD.K hMs hZ).n), StrQ CD.Kk CD.e1 u i.val →
      (CD.K hMs hZ).Straddles b (β - u) i := by
    intro u i h
    rw [hstr, sub_sub_cancel]
    exact h
  have hcount : ∀ t, (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 0 ∨
      (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 2 := by
    intro t
    have e : Finset.univ.filter ((CD.K hMs hZ).Straddles b t) =
        Finset.univ.filter fun i : Fin (CD.K hMs hZ).n => StrQ CD.Kk CD.e1 (β - t) i.val :=
      Finset.filter_congr fun i _ => hstr t i
    rw [e]
    exact card_strQ hKn2 (β - t)
  have hLip : (CD.K hMs hZ).IsLip b := by
    intro c c' hcc hcω
    rcases CD.lk_vert_cases ((CA.disc.addApex CD.m' CD.c).vert c) with h | ⟨d0, hd0⟩
    · exact absurd h hcω
    · obtain ⟨hO, hI, -, -⟩ := CD.lk_vertex hτ hA hSN hpos d0
      refine abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) b _ hb
        (fun x _ => (CA.disc.addApex CD.m' CD.c).flowN_ind_cases _ x) ?_ ?_ hd0 (hcc.symm.trans hd0)
      · intro x y hx hy hfx hfy
        exact Finset.card_le_one.1 hO x
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfx, hx⟩) y
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfy, hy⟩)
      · intro x y hx hy hfx hfy
        apply (CA.disc.addApex CD.m' CD.c).α.injective
        exact Finset.card_le_one.1 hI _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfx,
            by rw [CMap.head_α]; exact hx⟩) _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfy,
            by rw [CMap.head_α]; exact hy⟩)
  have hflat : ∀ i, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) = b ((CD.K hMs hZ).gap i) →
      ∀ c, (CA.disc.addApex CD.m' CD.c).vert c = (CD.K hMs hZ).t i →
        b ((CA.disc.addApex CD.m' CD.c).cornerFace c) = b ((CD.K hMs hZ).gap i) := by
    intro i hi c hc
    have h0 : hStep CD.Kk CD.e1 i.val = 0 := by
      rw [← hgap i, hi, sub_self]
    have hmix : (CD.Kk ≤ (Fin.cast hKn i).val ∧ (Fin.cast hKn i).val < CD.Kk + CD.e1) ∨
        2 * CD.Kk + CD.e1 ≤ (Fin.cast hKn i).val := by
      rw [Fin.coe_cast]
      unfold hStep at h0
      split_ifs at h0 <;> omega
    have ht : (CD.K hMs hZ).t i =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
      show (CA.disc.addApex CD.m' CD.c).head ((CD.K hMs hZ).tDart i) = _
      rw [htD, head, addApex_α_inr, Bool.not_true]
      exact CA.disc.addApex_vert_inr_false CD.lk_hc (-(Fin.cast hKn i))
    obtain ⟨-, -, -, hm⟩ := CD.lk_vertex hτ hA hSN hpos (CD.c (-(Fin.cast hKn i)))
    obtain ⟨ho, hin⟩ := hm (Fin.cast hKn i) rfl hmix
    have hz : ∀ x, (CA.disc.addApex CD.m' CD.c).vert x =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) →
        (CA.disc.addApex CD.m' CD.c).flowN (ind (CD.lkA A)) x = 0 := by
      intro x hx
      rcases (CA.disc.addApex CD.m' CD.c).flowN_ind_cases (CD.lkA A) x with h | h | h
      · exfalso
        have hm : (CA.disc.addApex CD.m' CD.c).α x ∈ CD.lkIn A (CD.c (-(Fin.cast hKn i))) :=
          CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one h,
            by rw [CMap.head_α]; exact hx⟩
        rw [hin] at hm
        exact Finset.notMem_empty _ hm
      · exact h
      · exfalso
        have hm : x ∈ CD.lkOut A (CD.c (-(Fin.cast hKn i))) :=
          CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one h, hx⟩
        rw [ho] at hm
        exact Finset.notMem_empty _ hm
    obtain ⟨y, hy⟩ : ∃ y, y = (CA.disc.addApex CD.m' CD.c).α ((CD.K hMs hZ).tDart i) := ⟨_, rfl⟩
    have hc' : (CA.disc.addApex CD.m' CD.c).vert ((CA.disc.addApex CD.m' CD.c).σ.symm y) =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
      have h1 := (CA.disc.addApex CD.m' CD.c).vert_σ ((CA.disc.addApex CD.m' CD.c).σ.symm y)
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1, hy, (CD.K hMs hZ).vert_α_tDart, ht]
    have hcf : (CA.disc.addApex CD.m' CD.c).cornerFace ((CA.disc.addApex CD.m' CD.c).σ.symm y) =
        (CD.K hMs hZ).gap i := by
      rw [cornerFace, Equiv.apply_symm_apply, hy, (CD.K hMs hZ).face_α_tDart]
    rw [← hcf]
    exact corner_eq_of_zero (CA.disc.addApex CD.m' CD.c) b _ hb hz (hc.trans ht) hc'
  have hP : ∀ i : Fin (CD.K hMs hZ).n, CD.pairing.π i ≠ i →
      ∃ t, (CD.K hMs hZ).Straddles b t i ∧ (CD.K hMs hZ).Straddles b t (CD.pairing.π i) := by
    intro i hi
    have hi' : stripNat CD.Kk CD.e1 i.val ≠ i.val := fun h => hi (Fin.ext h)
    obtain ⟨u, hu1, hu2⟩ := strQ_pair hi'
    exact ⟨β - u, hstr' u i hu1, hstr' u (CD.pairing.π i) hu2⟩
  have hPfix : ∀ i : Fin (CD.K hMs hZ).n, CD.pairing.π i = i →
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) = b ((CD.K hMs hZ).gap i) := by
    intro i hi
    have h1 := hgap i
    rw [hStep_of_fix (show stripNat CD.Kk CD.e1 i.val = i.val from congrArg Fin.val hi)] at h1
    linarith
  exact (CD.K hMs hZ).exists_isLinkage hLip hcount hflat CD.pairing hP hPfix
end CylDisc
end GNW.CMap
end

-- === MOD 75: GNW.DiscOrient ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (N : CMap D)
private lemma or_reach_head {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.head e = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, _, e, he, _, hb⟩
  · exact absurd h.symm hab
  · exact ⟨e, he, hb⟩
private lemma or_reach_vert {G : Finset D} {a b : N.Vertex} (h : N.FReach G a b) (hab : a ≠ b) :
    ∃ e ∈ G, N.vert e = a := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, ha, _⟩, _⟩
  · exact absurd h hab
  · exact ⟨e, he, ha⟩
private lemma or_degIn_erase (F : Finset D) (e : D) (v : N.Vertex) :
    N.degIn (F.erase e) v + (if e ∈ F ∧ N.vert e = v then 1 else 0) = N.degIn F v := by
  unfold degIn
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 h)
  · rw [Finset.erase_eq_of_notMem (by simpa [Finset.mem_filter] using h), add_zero]
private lemma or_card_filter_insert {O : Finset D} {e : D} (he : e ∉ O) (p : D → Prop)
    [DecidablePred p] :
    ((insert e O).filter p).card = (O.filter p).card + (if p e then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => he (Finset.mem_filter.1 h').1)]
  · rw [add_zero]
private lemma or_reach_erase {F : Finset D} (hα : ∀ e ∈ F, N.α e ∈ F) {d : D} {x y : N.Vertex}
    (hdv : N.vert d = x) (hdy : N.head d = y) (hxy : x ≠ y)
    (huniq : ∀ e ∈ F, N.vert e = x → e = d) {a b : N.Vertex} (ha : a ≠ x)
    (h : N.FReach F a b) :
    N.FReach ((F.erase d).erase (N.α d)) a (if b = x then y else b) := by
  induction h with
  | refl => rw [if_neg ha]; try exact Relation.ReflTransGen.refl
  | @tail b' c' _ hbc ih =>
    obtain ⟨e, he, heb, hec⟩ := hbc
    by_cases hcx : c' = x
    · have h1 : N.α e = d := huniq _ (hα e he) (hec.trans hcx)
      have he' : e = N.α d := by rw [← h1, N.α_α']
      have hb : b' = y := by rw [← heb, he']; exact hdy
      rw [if_pos hcx]
      rw [hb, if_neg (Ne.symm hxy)] at ih
      exact ih
    · rw [if_neg hcx]
      by_cases hbx : b' = x
      · have hed : e = d := huniq e he (heb.trans hbx)
        rw [if_pos hbx] at ih
        have hc : c' = y := by rw [← hec, hed]; exact hdy
        rw [hc]; exact ih
      · rw [if_neg hbx] at ih
        refine Relation.ReflTransGen.tail ih ⟨e, ?_, heb, hec⟩
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, he⟩⟩
        · intro hed
          apply hcx
          rw [← hec, hed]
          show N.vert (N.α (N.α d)) = x
          rw [N.α_α']; exact hdv
        · intro hed
          exact hbx (by rw [← heb, hed]; exact hdv)
private theorem or_main (n : ℕ) : ∀ (F : Finset D), F.card = n → (∀ d ∈ F, N.α d ∈ F) →
    (∀ v, N.degIn F v ≤ 2) → ∀ (st : N.Vertex → Prop) [DecidablePred st],
    (∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w)) →
    (∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) →
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro F hcard hα hle st _ hst hacyc
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨d0, hd0⟩
  · refine ⟨∅, Finset.empty_subset _, by simp, fun v => ?_⟩
    simp [degIn]
  obtain ⟨x, hx1, -⟩ := hacyc d0 hd0
  obtain ⟨d, hdx⟩ := Finset.card_eq_one.1
    (show (F.filter fun d => N.vert d = x).card = 1 from hx1)
  have hdmem : d ∈ F.filter (fun d => N.vert d = x) := by
    rw [hdx]; exact Finset.mem_singleton_self d
  have hdF : d ∈ F := (Finset.mem_filter.1 hdmem).1
  have hdv : N.vert d = x := (Finset.mem_filter.1 hdmem).2
  have huniq : ∀ e ∈ F, N.vert e = x → e = d := fun e he hev => by
    have : e ∈ F.filter (fun d => N.vert d = x) := Finset.mem_filter.2 ⟨he, hev⟩
    rw [hdx] at this
    exact Finset.mem_singleton.1 this
  obtain ⟨y, hdy⟩ : ∃ y, N.head d = y := ⟨_, rfl⟩
  have hαd : N.α d ∈ F := hα d hdF
  have hαdv : N.vert (N.α d) = y := hdy
  have hαdh : N.head (N.α d) = x := by
    show N.vert (N.α (N.α d)) = x
    rw [N.α_α']; exact hdv
  have hxy : x ≠ y := by
    intro h
    exact N.α_ne d (huniq (N.α d) hαd (hαdv.trans h.symm))
  obtain ⟨F', hF'⟩ : ∃ F', F' = (F.erase d).erase (N.α d) := ⟨_, rfl⟩
  have hmem' : ∀ e, e ∈ F' ↔ e ≠ N.α d ∧ e ≠ d ∧ e ∈ F := by
    intro e; rw [hF', Finset.mem_erase, Finset.mem_erase]
  have hF'sub : F' ⊆ F := fun e he => ((hmem' e).1 he).2.2
  have hcard' : F'.card < n := by
    have h1 := Finset.card_erase_add_one hdF
    have h2 := Finset.card_erase_add_one
      (Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩ : N.α d ∈ F.erase d)
    rw [hF']; omega
  have hα' : ∀ e ∈ F', N.α e ∈ F' := by
    intro e he
    rw [hmem'] at he ⊢
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨fun h => h2 (N.α.injective h), fun h => h1 ?_, hα e h3⟩
    rw [← h, N.α_α']
  have hdeg : ∀ v, N.degIn F' v + (if y = v then 1 else 0) + (if x = v then 1 else 0) =
      N.degIn F v := by
    intro v
    have h1 := N.or_degIn_erase (F.erase d) (N.α d) v
    have h2 := N.or_degIn_erase F d v
    have hm : N.α d ∈ F.erase d := Finset.mem_erase.2 ⟨N.α_ne d, hαd⟩
    simp only [hm, hdF, true_and, hαdv, hdv] at h1 h2
    rw [hF']; omega
  have hdeg_x : N.degIn F' x = 0 := by
    have := hdeg x
    rw [if_neg hxy.symm, if_pos rfl] at this
    omega
  have hdeg_y : N.degIn F' y + 1 = N.degIn F y := by
    have := hdeg y
    rw [if_pos rfl, if_neg hxy] at this
    omega
  have hdeg_o : ∀ v, v ≠ x → v ≠ y → N.degIn F' v = N.degIn F v := by
    intro v hvx hvy
    have := hdeg v
    rw [if_neg (Ne.symm hvy), if_neg (Ne.symm hvx)] at this
    omega
  have hle' : ∀ v, N.degIn F' v ≤ 2 := by
    intro v; have := hdeg v; have := hle v; omega
  have hyF' : (∃ e ∈ F', N.vert e = y) → N.degIn F y = 2 := by
    rintro ⟨e, he, hey⟩
    have h1 : 0 < N.degIn F' y := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hey⟩⟩
    have := hle y
    omega
  have hreach_y : ∀ u, u ≠ y → N.FReach F' u y → N.degIn F y = 2 := by
    intro u hu h
    obtain ⟨e, he, hey⟩ := N.or_reach_head h hu
    exact hyF' ⟨N.α e, hα' e he, hey⟩
  have hfromx : ∀ w, w ≠ x → N.FReach F x w → N.FReach F y w := by
    intro w hw h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hex, hec⟩, hcw⟩
    · exact absurd h hw.symm
    · have hed : e = d := huniq e he hex
      have hc : c = y := by rw [← hec, hed]; exact hdy
      rw [hc] at hcw
      exact hcw
  have hR : ∀ {a b : N.Vertex}, a ≠ x → N.FReach F a b → N.FReach F' a (if b = x then y else b) := by
    intro a b ha h
    rw [hF']
    exact N.or_reach_erase hα hdv hdy hxy huniq ha h
  obtain ⟨st', hsty, hsto⟩ : ∃ st' : N.Vertex → Prop, (st' y ↔ st x) ∧ ∀ v, v ≠ y → (st' v ↔ st v) :=
    ⟨fun v => if v = y then st x else st v, by simp, fun v hv => by simp [hv]⟩
  have hst' : ∀ v, N.degIn F' v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F' w = 1 ∧ N.FReach F' v w ∧ (st' v ↔ ¬ st' w) := by
    intro v hv
    by_cases hvy : v = y
    · rw [hvy] at hv ⊢
      have hy2 : N.degIn F y = 2 := by have := hdeg_y; omega
      obtain ⟨w, hwx, hw1, hxw, hstw⟩ := hst x hx1
      have hyw := hR hxy.symm (hfromx w hwx hxw)
      rw [if_neg hwx] at hyw
      have hwy : w ≠ y := by intro h; rw [h] at hw1; omega
      refine ⟨w, hwy, ?_, hyw, ?_⟩
      · rw [hdeg_o w hwx hwy]; exact hw1
      · rw [hsty, hsto w hwy]; exact hstw
    · have hvx : v ≠ x := by intro h; rw [h, hdeg_x] at hv; exact absurd hv (by decide)
      have hv1 : N.degIn F v = 1 := by rw [← hdeg_o v hvx hvy]; exact hv
      obtain ⟨w, hwv, hw1, hvw, hstw⟩ := hst v hv1
      have hvw' := hR hvx hvw
      by_cases hwx : w = x
      · rw [if_pos hwx] at hvw'
        have hy2 := hreach_y v hvy hvw'
        refine ⟨y, Ne.symm hvy, by have := hdeg_y; omega, hvw', ?_⟩
        rw [hsto v hvy, hsty, ← hwx]; exact hstw
      · rw [if_neg hwx] at hvw'
        have hwy : w ≠ y := by
          intro h
          rw [h] at hvw' hw1
          have := hreach_y v hvy hvw'
          omega
        refine ⟨w, hwv, ?_, hvw', ?_⟩
        · rw [hdeg_o w hwx hwy]; exact hw1
        · rw [hsto v hvy, hsto w hwy]; exact hstw
  have hacyc' : ∀ e ∈ F', ∃ w, N.degIn F' w = 1 ∧ N.FReach F' (N.vert e) w := by
    intro e he
    obtain ⟨_, hed, heF⟩ := (hmem' e).1 he
    have hux : N.vert e ≠ x := fun h => hed (huniq e heF h)
    obtain ⟨w, hw1, hw⟩ := hacyc e heF
    have hw' := hR hux hw
    refine ⟨if w = x then y else w, ?_, hw'⟩
    by_cases hw'' : (if w = x then y else w) = y
    · rw [hw'']
      have hy2 : N.degIn F y = 2 := by
        by_cases huy : N.vert e = y
        · exact hyF' ⟨e, he, huy⟩
        · rw [hw''] at hw'
          exact hreach_y _ huy hw'
      have := hdeg_y
      omega
    · have hwx : w ≠ x := fun h => hw'' (if_pos h)
      rw [if_neg hwx] at hw'' ⊢
      rw [hdeg_o w hwx hw'']; exact hw1
  have hsty1 : N.degIn F y = 1 → (st y ↔ ¬ st x) := by
    intro hy1
    obtain ⟨w, hwx, _, hxw, hstw⟩ := hst x hx1
    have hyw := hR hxy.symm (hfromx w hwx hxw)
    rw [if_neg hwx] at hyw
    have hwy : w = y := by
      by_contra hwy
      obtain ⟨e, he, hey⟩ := N.or_reach_vert hyw (Ne.symm hwy)
      have := hyF' ⟨e, he, hey⟩
      omega
    rw [hwy] at hstw
    tauto
  obtain ⟨O', hO'sub, hO'α, hO'cnt⟩ := ih F'.card hcard' F' rfl hα' hle' st' hst' hacyc'
  obtain ⟨e0, he0, hve0, hhe0⟩ : ∃ e0, (e0 = d ∨ e0 = N.α d) ∧
      N.vert e0 = (if st x then x else y) ∧ N.head e0 = (if st x then y else x) := by
    by_cases hsx : st x
    · exact ⟨d, Or.inl rfl, by rw [if_pos hsx, hdv], by rw [if_pos hsx, hdy]⟩
    · exact ⟨N.α d, Or.inr rfl, by rw [if_neg hsx]; exact hαdv, by rw [if_neg hsx]; exact hαdh⟩
  have he0F : e0 ∈ F := by rcases he0 with h | h <;> rw [h] <;> assumption
  have he0F' : e0 ∉ F' := by
    intro h
    obtain ⟨h1, h2, _⟩ := (hmem' e0).1 h
    rcases he0 with h | h
    · exact h2 h
    · exact h1 h
  have he0O' : e0 ∉ O' := fun h => he0F' (hO'sub h)
  refine ⟨insert e0 O', Finset.insert_subset he0F (hO'sub.trans hF'sub), ?_, fun v => ?_⟩
  · intro z hz
    by_cases hzF' : z ∈ F'
    · have hαz := hα' z hzF'
      have hz0 : z ≠ e0 := fun h => he0F' (h ▸ hzF')
      have hαz0 : N.α z ≠ e0 := fun h => he0F' (h ▸ hαz)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hz0, hαz0, false_or]
      exact hO'α z hzF'
    · have hzd : z = d ∨ z = N.α d := by
        by_contra hc
        push_neg at hc
        exact hzF' ((hmem' z).2 ⟨hc.2, hc.1, hz⟩)
      have hzO' : z ∉ O' := fun h => hzF' (hO'sub h)
      have hαzF' : N.α z ∉ F' := fun h => hzF' (by simpa using hα' _ h)
      have hαzO' : N.α z ∉ O' := fun h => hαzF' (hO'sub h)
      rw [Finset.mem_insert, Finset.mem_insert]
      simp only [hzO', hαzO', or_false]
      have hne := N.α_ne d
      rcases hzd with h | h <;> rcases he0 with h' | h' <;> rw [h, h'] <;>
        simp [hne, Ne.symm hne]
  · rw [or_card_filter_insert he0O', or_card_filter_insert he0O', (hO'cnt v).1, (hO'cnt v).2,
      hve0, hhe0]
    by_cases hvx : v = x
    · rw [hvx, hdeg_x, hx1]
      by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm]
    by_cases hvy : v = y
    · rw [hvy]
      have hy12 : N.degIn F y = 1 ∨ N.degIn F y = 2 := by
        have := hle y
        have : 0 < N.degIn F y := Finset.card_pos.2 ⟨N.α d, Finset.mem_filter.2 ⟨hαd, hαdv⟩⟩
        omega
      rcases hy12 with hy1 | hy2
      · have hy0 : N.degIn F' y = 0 := by have := hdeg_y; omega
        have h := hsty1 hy1
        rw [hy0, hy1]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, h]
      · have hy1' : N.degIn F' y = 1 := by have := hdeg_y; omega
        rw [hy1', hy2]
        by_cases hsx : st x <;> simp [hsx, hxy, hxy.symm, hsty]
    · rw [hdeg_o v hvx hvy]
      by_cases hsx : st x <;> simp [hsx, Ne.symm hvx, Ne.symm hvy, hsto v hvy]
theorem exists_orientation (F : Finset D) (hα : ∀ d ∈ F, N.α d ∈ F)
    (hle : ∀ v, N.degIn F v ≤ 2) (st : N.Vertex → Prop) [DecidablePred st]
    (hst : ∀ v, N.degIn F v = 1 →
      ∃ w, w ≠ v ∧ N.degIn F w = 1 ∧ N.FReach F v w ∧ (st v ↔ ¬ st w))
    (hacyc : ∀ d ∈ F, ∃ w, N.degIn F w = 1 ∧ N.FReach F (N.vert d) w) :
    ∃ O ⊆ F, (∀ d ∈ F, d ∈ O ↔ N.α d ∉ O) ∧ ∀ v,
      (O.filter fun d => N.vert d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ st v) then 1 else 0) ∧
        (O.filter fun d => N.head d = v).card =
          (if N.degIn F v = 2 ∨ (N.degIn F v = 1 ∧ ¬ st v) then 1 else 0) :=
  N.or_main F.card F rfl hα hle st hst hacyc
end GNW.CMap
end

-- === MOD 76: GNW.TorusCylGlueBase ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
section SectorOf
variable {N : CMap D}
lemma mem_sectorOf_right {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) : e ∈ N.sectorOf c e := by
  classical
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hex : ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = e :=
    ⟨k, Nat.pos_of_ne_zero (by rintro rfl; exact hne (by simpa using hk)), hk⟩
  unfold sectorOf
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j' hj'0 hj' h' => Nat.find_min hex hj' ⟨hj'0, h'⟩⟩
lemma not_mem_sectorOf_left {c e : D} (h : N.σ.SameCycle c e) (hne : c ≠ e) :
    c ∉ N.sectorOf c e := by
  classical
  unfold sectorOf
  rw [Finset.mem_filter]
  rintro ⟨-, j, hj0, hjc, hjmin⟩
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hper : ∀ q : ℕ, (N.σ ^ (j * q)) c = c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hjc, ih]
  have hmod : (N.σ ^ (k % j)) c = e := by
    rw [← hk]
    conv_rhs => rw [← Nat.mod_add_div k j]
    rw [pow_add, Perm.mul_apply, hper]
  have hpos : 0 < k % j := by
    rcases Nat.eq_zero_or_pos (k % j) with h0 | h0
    · rw [h0, pow_zero, Perm.one_apply] at hmod
      exact absurd hmod hne
    · exact h0
  exact hjmin (k % j) hpos (Nat.mod_lt _ hj0) hmod
end SectorOf
variable {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
variable (CA : CylArc S)
public def LocPos (X : Finset D) : Prop :=
  (∀ d ∈ X, CA.Split d → CA.High d) ∧ ∀ e ∈ X, CA.Split (M.α e) → CA.Low (M.α e)
variable {CA}
lemma LocPos.mono {X Y : Finset D} (h : CA.LocPos X) (hYX : Y ⊆ X) : CA.LocPos Y :=
  ⟨fun d hd => h.1 d (hYX hd), fun e he => h.2 e (hYX he)⟩
variable (CA)
lemma not_high_and_low {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)
lemma split_inC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.inC k) := Or.inr ⟨k, rfl⟩
lemma split_outC (k : Fin (CA.m + 1)) : CA.Split (CA.arc.outC k) :=
  Or.inr ⟨k, VFArc.vert_outC CA.arc k⟩
lemma vert_inC_eq_vert_outC (k : Fin (CA.m + 1)) :
    M.vert (CA.arc.inC k) = M.vert (CA.arc.outC k) :=
  VFCurve.vert_eq_of_cut_vert_eq (S := S) ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))
public def delta (P : CA.disc.Vertex → ℤ × ℤ) (k : Fin (CA.m + 1)) : ℤ × ℤ :=
  P (CA.disc.vert (CA.arc.inC k)) - P (CA.disc.vert (CA.arc.outC k))
lemma high_outC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.High (CA.arc.outC k) := by
  refine ⟨fun i hi => absurd ((CA.vert_inC_eq_vert_outC k).trans hi) (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 ((VFArc.vert_outC CA.arc k).symm.trans hk')
  subst this
  exact mem_sectorOf_right (CA.arc.same_vertex k) (CA.arc.ne k)
lemma low_inC (k : Fin (CA.m + 1)) (hk : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) :
    CA.Low (CA.arc.inC k) := by
  refine ⟨fun i hi => absurd hi (hk i), fun k' hk' => ?_⟩
  have : k = k' := CA.simple.1 hk'
  subst this
  exact not_mem_sectorOf_left (CA.arc.same_vertex k) (CA.arc.ne k)
theorem locPos_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    CA.LocPos A :=
  ⟨fun d hd _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 d hd hi,
      fun k hk => hpos.1 k d hd hk⟩,
    fun e he _ => ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e he hi,
      fun k hk => hpos.2.1 k e he hk⟩⟩
theorem covers_split_of_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hpos : CA.APos A) : ∀ d, CA.Split d → ∃ e ∈ A, M.vert e = M.vert d := by
  intro d hd
  have hS : ∀ i, M.vert d = S.vertex i → ∃ e ∈ A, M.vert e = M.vert d := by
    intro i hi
    obtain ⟨e, he, hes⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
    exact ⟨e, he, (VFCurve.mem_sector_vert hes).trans hi.symm⟩
  rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hS i hi
  · have hdk : M.vert d = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
    by_cases hon : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
    · obtain ⟨i, hi⟩ := hon
      exact hS i (hdk.trans hi)
    · push_neg at hon
      obtain ⟨e, he, hek⟩ := hpos.2.2 k hon
      exact ⟨e, he, (VFCurve.vert_eq_of_cut_vert_eq (S := S) hek).trans hdk.symm⟩
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma high_part {y : D} (hs : CA.Split y) (hH : CA.High y) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact ⟨j, h1, hj⟩
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact (CA.not_high_and_low hs hH (CD.low j h2.1 h2.2 y hj)).elim
  · exact ((CD.mixed j (by omega) y hj).1 hH).elim
lemma low_part {y : D} (hs : CA.Split y) (hL : CA.Low y) :
    ∃ j : Fin (CD.m' + 1), CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 ∧
      CA.disc.vert y = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨j, hj⟩ := CD.split y hs
  have hjl := j.isLt
  have hn := CD.hn
  by_cases h1 : j.val < CD.Kk
  · exact (CA.not_high_and_low hs (CD.high j h1 y hj) hL).elim
  by_cases h2 : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
  · exact ⟨j, h2.1, h2.2, hj⟩
  · exact ((CD.mixed j (by omega) y hj).2 hL).elim
include CD in
lemma high_eq {y y' : D} (hs : CA.Split y) (hH : CA.High y) (hH' : CA.High y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj, hy⟩ := CD.high_part hs hH
  exact hy.trans (CD.high_all j hj y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hH').symm
include CD in
lemma low_eq {y y' : D} (hs : CA.Split y) (hL : CA.Low y) (hL' : CA.Low y')
    (hv : M.vert y = M.vert y') : CA.disc.vert y = CA.disc.vert y' := by
  obtain ⟨j, hj1, hj2, hy⟩ := CD.low_part hs hL
  exact hy.trans
    (CD.low_all j hj1 hj2 y' (hv.symm.trans (CA.vert_eq_of_disc_vert_eq hy)) hL').symm
end CylDisc
end GNW.CMap
end

-- === MOD 77: GNW.TorusCylGlueFamSetup ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma fam_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
lemma fam_vl (d : D) : (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.vert d) :=
  CA.disc.addApex_vert_inl CD.fam_hc d
lemma fam_hl (d : D) : (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
    CA.disc.apexIncl CD.c (CA.disc.head d) :=
  CA.disc.addApex_head_inl CD.fam_hc d
section
variable (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
lemma fam_t (j : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t j = CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) :=
  CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg j
lemma fam_ω : (CD.K hMs hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
lemma fam_t_inj {i j : Fin (CD.m' + 1)} (h : (CD.K hMs hZ).t i = (CD.K hMs hZ).t j) : i = j := by
  rw [CD.fam_t hMs hZ, CD.fam_t hMs hZ] at h
  exact neg_injective (CD.hcv (CA.disc.apexIncl_injective CD.fam_hc h))
lemma fam_apexIncl_eq_t_iff (x : CA.disc.Vertex) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j ↔ x = CA.disc.vert (CD.c (-j)) := by
  rw [CD.fam_t hMs hZ]
  exact (CA.disc.apexIncl_injective CD.fam_hc).eq_iff
lemma fam_inl {F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))}
    (hF : (CD.K hMs hZ).IsLinkage CD.pairing F) {x : D ⊕ (Fin (CD.m' + 1) × Bool)} (hx : x ∈ F) :
    ∃ d, x = Sum.inl d := by
  rcases x with d | ⟨i, _ | _⟩
  · exact ⟨d, rfl⟩
  · exact absurd (CA.disc.addApex_head_inr_false i) (hF.avoid _ (hF.α_mem _ hx))
  · exact absurd (CA.disc.addApex_vert_inr_true i) (hF.avoid _ hx)
lemma fam_not_t {d : D} (hd : ¬ CA.Split d) (j : Fin (CD.m' + 1)) :
    CA.disc.apexIncl CD.c (CA.disc.vert d) ≠ (CD.K hMs hZ).t j := by
  intro h
  rw [CD.fam_apexIncl_eq_t_iff hMs hZ] at h
  exact hd ((CA.split_iff_of_vert_eq (CA.vert_eq_of_disc_vert_eq h)).2 (CD.term_split (-j)))
lemma fam_ne_ω (x : CA.disc.Vertex) : CA.disc.apexIncl CD.c x ≠ (CD.K hMs hZ).ω := by
  rw [CD.fam_ω hMs hZ]
  exact CA.disc.apexIncl_ne_apexVertex CD.fam_hc x
public structure FamOrient (F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) : Prop where
  sub : O ⊆ F
  α_iff : ∀ d ∈ F, d ∈ O ↔ (CA.disc.addApex CD.m' CD.c).α d ∉ O
  inner : ∀ v, v ≠ (CD.K hMs hZ).ω → (∀ j, v ≠ (CD.K hMs hZ).t j) →
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = v).card = 1 ∧
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = v).card = 1
  term_out : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j).card =
      if j.val < CD.Kk then 1 else 0
  term_in : ∀ j : Fin (CD.m' + 1),
    (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j).card =
      if CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1 then 1 else 0
end
end CylDisc
end GNW.CMap
end

-- === MOD 78: GNW.TorusCylGlueFamOrient ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem fam_orient (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) : ∃ O, CD.FamOrient hMs hZ F O := by
  classical
  let st : (CA.disc.addApex CD.m' CD.c).Vertex → Prop :=
    fun v => ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ v = (CD.K hMs hZ).t j
  have hst_t : ∀ j : Fin (CD.m' + 1), st ((CD.K hMs hZ).t j) ↔ j.val < CD.Kk := by
    intro j
    constructor
    · rintro ⟨j', hj', h⟩
      obtain rfl := CD.fam_t_inj hMs hZ h
      exact hj'
    · intro h
      exact ⟨j, h, rfl⟩
  have hdeg1 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j ≠ j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 1 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact absurd h' hj
    · exact h
  have hdeg0 : ∀ j : Fin (CD.m' + 1), CD.pairing.π j = j →
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) = 0 := by
    intro j hj
    have h := hF.deg_t j
    split_ifs at h with h'
    · exact h
    · exact absurd hj h'
  have hdeg01 : ∀ j : Fin (CD.m' + 1),
      (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t j) ≤ 1 := by
    intro j
    have h := hF.deg_t j
    split_ifs at h <;> omega
  have hst : ∀ v, (CA.disc.addApex CD.m' CD.c).degIn F v = 1 →
      ∃ w, w ≠ v ∧ (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
        (CA.disc.addApex CD.m' CD.c).FReach F v w ∧ (st v ↔ ¬ st w) := by
    intro v hv
    have hex : ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := by
      by_contra hcon
      exact hF.deg_ne_one v (fun i hi => hcon ⟨i, hi⟩) hv
    obtain ⟨i, rfl⟩ := hex
    have hπi : CD.pairing.π i ≠ i := by
      intro h
      rw [hdeg0 i h] at hv
      omega
    refine ⟨(CD.K hMs hZ).t (CD.pairing.π i), fun h => hπi (CD.fam_t_inj hMs hZ h), ?_,
      hF.conn i, ?_⟩
    · apply hdeg1
      rw [CD.pairing.invol]
      exact Ne.symm hπi
    · rw [hst_t, hst_t]
      rcases Nat.lt_or_ge i.val CD.Kk with hi | hi
      · have := CD.pairing_high_low i hi
        constructor
        · intro _ h
          omega
        · intro _
          exact hi
      · have hi2 : CD.Kk + CD.e1 ≤ i.val ∧ i.val < 2 * CD.Kk + CD.e1 := by
          by_contra hc
          exact hπi ((CD.pairing_fix_iff i).2 (by omega))
        have := CD.pairing_low_high i hi2.1 hi2.2
        constructor
        · intro h
          omega
        · intro h
          exact absurd this h
  have hacyc : ∀ d ∈ F, ∃ w, (CA.disc.addApex CD.m' CD.c).degIn F w = 1 ∧
      (CA.disc.addApex CD.m' CD.c).FReach F ((CA.disc.addApex CD.m' CD.c).vert d) w := by
    intro d hd
    obtain ⟨i, hi⟩ := hF.noCycle d hd
    refine ⟨_, ?_, hi⟩
    have hpos : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K hMs hZ).t i) := by
      unfold CMap.degIn
      rw [Finset.card_pos]
      rcases Relation.ReflTransGen.cases_tail hi with h | ⟨c, _, e, he, _, hec⟩
      · exact ⟨d, Finset.mem_filter.2 ⟨hd, h.symm⟩⟩
      · exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem e he, hec⟩⟩
    have h := hF.deg_t i
    split_ifs at h <;> omega
  obtain ⟨O, hOF, hOα, hOcnt⟩ :=
    (CA.disc.addApex CD.m' CD.c).exists_orientation F hF.α_mem hF.deg_le st hst hacyc
  refine ⟨O, ⟨hOF, hOα, ?_, ?_, ?_⟩⟩
  ·
    intro v hv hvt
    have h0 : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 := by
      have hs : (CA.disc.addApex CD.m' CD.c).degIn F v ≠ 0 ∨
          ∃ i : Fin (CD.m' + 1), v = (CD.K hMs hZ).t i := hspan v hv
      rcases hs with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hvt i)
    have h2 : (CA.disc.addApex CD.m' CD.c).degIn F v = 2 := by
      have h1 := hF.deg_ne_one v hvt
      have := hF.deg_le v
      omega
    rw [(hOcnt v).1, (hOcnt v).2, if_pos (Or.inl h2), if_pos (Or.inl h2)]
    exact ⟨rfl, rfl⟩
  ·
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).1]
    by_cases hj : j.val < CD.Kk
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [if_pos hj, if_pos (Or.inr ⟨hdeg1 j hπ, (hst_t j).2 hj⟩)]
    · rw [if_neg hj, if_neg]
      rintro (h | ⟨_, h⟩)
      · have := hdeg01 j
        omega
      · exact hj ((hst_t j).1 h)
  ·
    intro j
    rw [(hOcnt ((CD.K hMs hZ).t j)).2]
    by_cases hj : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
    · have hπ : CD.pairing.π j ≠ j := fun h => by
        have := (CD.pairing_fix_iff j).1 h
        omega
      rw [if_pos hj, if_pos (Or.inr ⟨hdeg1 j hπ, fun h => by
        have := (hst_t j).1 h
        omega⟩)]
    · rw [if_neg hj, if_neg]
      rintro (h | ⟨h1, h⟩)
      · have := hdeg01 j
        omega
      · refine h ((hst_t j).2 ?_)
        by_contra hk
        have hπ : CD.pairing.π j = j := (CD.pairing_fix_iff j).2 (by omega)
        rw [hdeg0 j hπ] at h1
        omega
end CylDisc
end GNW.CMap
end

-- === MOD 79: GNW.TorusCylGlueFamCount ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem fam_count (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O) :
    M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' := by
  have hout : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_vl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_vl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  have hin : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.head d = x).card =
      (O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = CA.disc.apexIncl CD.c x).card := by
    intro x
    refine Finset.card_bij (fun d _ => Sum.inl d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨(hA'O d).1 hd.1, by rw [CD.fam_hl, hd.2]⟩
    · intro d _ d' _ h
      exact Sum.inl_injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨d, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
      rw [CD.fam_hl] at hz
      exact ⟨d, Finset.mem_filter.2 ⟨(hA'O d).2 hz.1, CA.disc.apexIncl_injective CD.fam_hc hz.2⟩,
        rfl⟩
  have hle : ∀ x : CA.disc.Vertex, (A'.filter fun d => CA.disc.vert d = x).card ≤ 1 ∧
      (A'.filter fun d => CA.disc.head d = x).card ≤ 1 := by
    intro x
    rw [hout, hin]
    by_cases ht : ∃ j, CA.disc.apexIncl CD.c x = (CD.K hMs hZ).t j
    · obtain ⟨j, hj⟩ := ht
      rw [hj, hO.term_out j, hO.term_in j]
      constructor <;> split_ifs <;> omega
    · push_neg at ht
      have := hO.inner _ (CD.fam_ne_ω hMs hZ x) ht
      omega
  have hhigh : ∀ d ∈ A', CA.Split d → CA.High d := by
    intro d hd hs
    obtain ⟨j, hj⟩ := CD.split d hs
    have hmem : Sum.inl d ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).vert z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O d).1 hd, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_out j] at hpos
    split_ifs at hpos with hjK
    · exact CD.high j hjK d hj
    · omega
  have hlow : ∀ e ∈ A', CA.Split (M.α e) → CA.Low (M.α e) := by
    intro e he hs
    obtain ⟨j, hj⟩ := CD.split (M.α e) hs
    have hmem : Sum.inl e ∈
        O.filter fun z => (CA.disc.addApex CD.m' CD.c).head z = (CD.K hMs hZ).t j := by
      rw [Finset.mem_filter, CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ]
      exact ⟨(hA'O e).1 he, hj⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hO.term_in j] at hpos
    split_ifs at hpos with hjK
    · exact CD.low j hjK.1 hjK.2 (M.α e) hj
    · omega
  have hcnt : ∀ v : M.Vertex, (A'.filter fun d => M.vert d = v).card = 1 ∧
      (A'.filter fun d => M.head d = v).card = 1 := by
    intro v
    obtain ⟨d0, rfl⟩ := M.vert_surjective v
    by_cases hs0 : CA.Split d0
    · constructor
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have hse : CA.Split e := (CA.split_iff_of_vert_eq he.2).2 hs0
          have hse' : CA.Split e' := (CA.split_iff_of_vert_eq he'.2).2 hs0
          have hv : CA.disc.vert e = CA.disc.vert e' :=
            CD.high_eq hse (hhigh e he.1 hse) (hhigh e' he'.1 hse') (he.2.trans he'.2.symm)
          exact Finset.card_le_one.1 (hle (CA.disc.vert e)).1 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv.symm⟩)
        · obtain ⟨d', hd'v, hH⟩ := CD.high_ex d0 hs0
          obtain ⟨j, hjK, hj⟩ := CD.high_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hH
          have h1 := hO.term_out j
          rw [if_pos hjK] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_vl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          exact (CA.vert_eq_of_disc_vert_eq (hz.2.trans hj.symm)).trans hd'v
      · apply le_antisymm
        · apply Finset.card_le_one.2
          intro e he e' he'
          rw [Finset.mem_filter] at he he'
          have he2 : M.vert (M.α e) = M.vert d0 := he.2
          have he2' : M.vert (M.α e') = M.vert d0 := he'.2
          have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq he2).2 hs0
          have hse' : CA.Split (M.α e') := (CA.split_iff_of_vert_eq he2').2 hs0
          have hv : CA.disc.vert (M.α e) = CA.disc.vert (M.α e') :=
            CD.low_eq hse (hlow e he.1 hse) (hlow e' he'.1 hse') (he2.trans he2'.symm)
          have hv' : CA.disc.head e' = CA.disc.head e := hv.symm
          exact Finset.card_le_one.1 (hle (CA.disc.head e)).2 e
            (Finset.mem_filter.2 ⟨he.1, rfl⟩) e' (Finset.mem_filter.2 ⟨he'.1, hv'⟩)
        · obtain ⟨d', hd'v, hL⟩ := CD.low_ex d0 hs0
          obtain ⟨j, hj1, hj2, hj⟩ := CD.low_part ((CA.split_iff_of_vert_eq hd'v).2 hs0) hL
          have h1 := hO.term_in j
          rw [if_pos ⟨hj1, hj2⟩] at h1
          obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq h1.symm)
          rw [Finset.mem_filter] at hz
          obtain ⟨e, rfl⟩ := CD.fam_inl hMs hZ hF (hO.sub hz.1)
          rw [CD.fam_hl, CD.fam_apexIncl_eq_t_iff hMs hZ] at hz
          refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(hA'O e).2 hz.1, ?_⟩⟩
          have h2 : CA.disc.vert (M.α e) = CA.disc.vert d' := hz.2.trans hj.symm
          exact (CA.vert_eq_of_disc_vert_eq h2).trans hd'v
    · have hiff : ∀ e, M.vert e = M.vert d0 ↔ CA.disc.vert e = CA.disc.vert d0 := fun e =>
        ⟨fun h => (CA.disc_vert_eq_of_not_split hs0 h.symm).symm, CA.vert_eq_of_disc_vert_eq⟩
      have hiff' : ∀ e, M.head e = M.vert d0 ↔ CA.disc.head e = CA.disc.vert d0 := fun e =>
        hiff (M.α e)
      have hinner := hO.inner _ (CD.fam_ne_ω hMs hZ (CA.disc.vert d0)) (CD.fam_not_t hMs hZ hs0)
      constructor
      · rw [Finset.filter_congr (fun e _ => hiff e), hout]
        exact hinner.1
      · rw [Finset.filter_congr (fun e _ => hiff' e), hin]
        exact hinner.2
  refine ⟨⟨fun v => (hcnt v).1.le, fun v => (hcnt v).2.trans (hcnt v).1.symm,
    fun d hd hαd => ?_⟩, fun v => ?_, ⟨hhigh, hlow⟩⟩
  · have h1 := (hO.α_iff _ (hO.sub ((hA'O d).1 hd))).1 ((hA'O d).1 hd)
    rw [CMap.addApex_α_inl] at h1
    exact h1 ((hA'O (M.α d)).1 hαd)
  · obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.one_pos.trans_eq (hcnt v).1.symm)
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.1, hd.2⟩
end CylDisc
end GNW.CMap
end

-- === MOD 80: GNW.TorusCylGlueFamCyc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem fam_cycles (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F O : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))} (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hO : CD.FamOrient hMs hZ F O) {A' : Finset D} (hA'O : ∀ d, d ∈ A' ↔ Sum.inl d ∈ O)
    (hA' : M.IsFamily A') : ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  intro C hC
  by_contra hns
  push_neg at hns
  obtain ⟨hCyc, hCA'⟩ := hA'.mem_famCycles hC
  have hCF : M.IsFamily C := hCyc.1
  obtain ⟨e0, he0⟩ := hCyc.2.1
  have he0O : Sum.inl e0 ∈ O := (hA'O e0).1 (hCA' he0)
  obtain ⟨i, hi⟩ := hF.noCycle _ (hO.sub he0O)
  have step : ∀ (e : D) (f : D ⊕ (Fin (CD.m' + 1) × Bool)), e ∈ C → f ∈ F →
      (CA.disc.addApex CD.m' CD.c).vert f = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) →
      ∃ e' ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') =
        (CA.disc.addApex CD.m' CD.c).head f := by
    intro e f heC hfF hfv
    obtain ⟨f', rfl⟩ := CD.fam_inl hMs hZ hF hfF
    rw [CD.fam_vl, CD.fam_vl] at hfv
    have hdv : CA.disc.vert f' = CA.disc.vert e := CA.disc.apexIncl_injective CD.fam_hc hfv
    have hv : M.vert f' = M.vert e := CA.vert_eq_of_disc_vert_eq hdv
    by_cases hfO : Sum.inl f' ∈ O
    · have hf'A : f' ∈ A' := (hA'O f').2 hfO
      have hfe : f' = e := hA'.out_unique hf'A (hCA' heC) hv
      subst hfe
      refine ⟨M.famNext C f', hCF.famNext_mem heC, ?_⟩
      rw [CD.fam_vl, CD.fam_hl]
      congr 1
      exact CA.disc_vert_eq_of_not_split (hns _ (hCF.famNext_mem heC)) (hCF.vert_famNext heC)
    · have hαO : Sum.inl (M.α f') ∈ O := not_not.1 (mt (hO.α_iff _ hfF).2 hfO)
      have hαA : M.α f' ∈ A' := (hA'O _).2 hαO
      obtain ⟨h, hhC, hh⟩ := (hCF.exists_head_iff (M.vert e)).2 ⟨e, heC, rfl⟩
      have hhα : h = M.α f' := hA'.in_unique (hCA' hhC) hαA (by
        rw [hh, ← hv]
        show M.vert f' = M.vert (M.α (M.α f'))
        rw [M.α_α'])
      exact ⟨M.α f', hhα ▸ hhC, rfl⟩
  have key : ∀ w, (CA.disc.addApex CD.m' CD.c).FReach F
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl e0)) w →
      ∃ e ∈ C, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) = w := by
    intro w hw
    unfold CMap.FReach at hw
    induction hw with
    | refl => exact ⟨e0, he0, rfl⟩
    | tail _ hst ih =>
      obtain ⟨e, heC, he⟩ := ih
      obtain ⟨f, hfF, hfv, hfh⟩ := hst
      obtain ⟨e', he'C, he'⟩ := step e f heC hfF (hfv.trans he.symm)
      exact ⟨e', he'C, he'.trans hfh⟩
  obtain ⟨e, heC, he⟩ := key _ hi
  rw [CD.fam_vl] at he
  exact CD.fam_not_t hMs hZ (hns e heC) i he
end CylDisc
end GNW.CMap
end

-- === MOD 81: GNW.TorusCylGlueFam ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem exists_family (hMs : M.IsSimple) (hS : S.IsSimple) (hZ : S.cut.IsSphere)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) :
    ∃ A' : Finset D, M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧ CA.LocPos A' ∧
      ∀ C ∈ M.famCycles A', ∃ d ∈ C, CA.Split d := by
  obtain ⟨O, hO⟩ := CD.fam_orient hMs hZ F hF hspan
  have hmem : ∀ d, d ∈ Finset.univ.filter (fun d => Sum.inl d ∈ O) ↔ Sum.inl d ∈ O := fun d => by
    simp
  obtain ⟨hA', hcov, hpos⟩ := CD.fam_count hMs hZ hF hO hmem
  exact ⟨_, hA', hcov, hpos, CD.fam_cycles hMs hZ hF hO hmem hA'⟩
end CylDisc
end GNW.CMap
end

-- === MOD 82: GNW.TorusCylGluePot ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
private lemma sum_comp_eq_card_smul {V : Type*} [Fintype V] [DecidableEq V] (X : Finset D)
    (g : D → V) (P : V → ℤ × ℤ) :
    ∑ d ∈ X, P (g d) = ∑ x, ((X.filter fun d => g d = x).card : ℤ) • P x := by
  rw [← Finset.sum_fiberwise' X g P]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_const, natCast_zsmul]
private lemma card_filter_eq_ite {β : Type*} [DecidableEq β] {X : Finset D} (g : D → β) (x : β)
    {e : D} (he : e ∈ X) (hu : ∀ d ∈ X, g d = x → d = e) :
    (X.filter fun d => g d = x).card = if g e = x then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hgd⟩
      exact hu d hd hgd
    · rintro rfl
      exact ⟨he, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hgd
    rw [hu d hd hgd] at hgd
    exact h hgd
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
include CD in
theorem exists_potential (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    ∃ P : CA.disc.Vertex → ℤ × ℤ, ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d) := by
  have hsph := CA.disc_isSphere hZ
  have htot : ∑ d, τ.ω d = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ M.face τ.ω]
    exact Finset.sum_eq_zero fun F _ => τ.ω_face F
  have hne : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := CA.disc.face_surjective F
    have hfil : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hFB w
    rw [hfil]
    exact τ.ω_face (M.face z)
  have hF : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      calc ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CD.B), τ.ω d
          = ∑ F, ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d :=
            (Finset.sum_eq_single CD.B (fun F _ hF => hne F hF)
              (fun h => absurd (Finset.mem_univ _) h)).symm
        _ = ∑ d, τ.ω d := Finset.sum_fiberwise _ _ _
        _ = 0 := htot
    · exact hne F hFB
  exact hsph.exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hF
include CD in
theorem cls_eq_of_locPos {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) {X Y : Finset D}
    (hX : M.IsFamily X) (hY : M.IsFamily Y) (hXp : CA.LocPos X) (hYp : CA.LocPos Y)
    (hXs : ∀ d, CA.Split d → ∃ e ∈ X, M.vert e = M.vert d)
    (hYs : ∀ d, CA.Split d → ∃ e ∈ Y, M.vert e = M.vert d) : τ.cls X = τ.cls Y := by
  have hcls : ∀ Z : Finset D, τ.cls Z = ∑ x, (((Z.filter fun d => CA.disc.head d = x).card : ℤ) -
      (Z.filter fun d => CA.disc.vert d = x).card) • P x := by
    intro Z
    unfold TorusCoords.cls
    rw [Finset.sum_congr rfl fun d _ => hP d, Finset.sum_sub_distrib,
      sum_comp_eq_card_smul Z CA.disc.head P, sum_comp_eq_card_smul Z CA.disc.vert P,
      ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [hcls X, hcls Y]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  obtain ⟨d0, rfl⟩ := CA.disc.vert_surjective x
  by_cases hs : CA.Split d0
  ·
    obtain ⟨e, he, hev⟩ := hXs d0 hs
    obtain ⟨e', he', he'v⟩ := hYs d0 hs
    have hes : CA.Split e := (CA.split_iff_of_vert_eq hev).2 hs
    have he's : CA.Split e' := (CA.split_iff_of_vert_eq he'v).2 hs
    have hee' : CA.disc.vert e = CA.disc.vert e' :=
      CD.high_eq hes (hXp.1 e he hes) (hYp.1 e' he' he's) (hev.trans he'v.symm)
    obtain ⟨f, hf, hfv⟩ := (hX.exists_head_iff (M.vert d0)).2 ⟨e, he, hev⟩
    obtain ⟨f', hf', hf'v⟩ := (hY.exists_head_iff (M.vert d0)).2 ⟨e', he', he'v⟩
    have hfv' : M.vert (M.α f) = M.vert d0 := hfv
    have hf'v' : M.vert (M.α f') = M.vert d0 := hf'v
    have hfs : CA.Split (M.α f) := (CA.split_iff_of_vert_eq hfv').2 hs
    have hf's : CA.Split (M.α f') := (CA.split_iff_of_vert_eq hf'v').2 hs
    have hff' : CA.disc.head f = CA.disc.head f' :=
      CD.low_eq hfs (hXp.2 f hf hfs) (hYp.2 f' hf' hf's) (hfv'.trans hf'v'.symm)
    have cX1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he
      (fun d hd hgd => hX.out_unique hd he ((CA.vert_eq_of_disc_vert_eq hgd).trans hev.symm))
    have cY1 := card_filter_eq_ite CA.disc.vert (CA.disc.vert d0) he'
      (fun d hd hgd => hY.out_unique hd he' ((CA.vert_eq_of_disc_vert_eq hgd).trans he'v.symm))
    have cX2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf
      (fun d hd hgd => hX.in_unique hd hf
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hfv.symm))
    have cY2 := card_filter_eq_ite CA.disc.head (CA.disc.vert d0) hf'
      (fun d hd hgd => hY.in_unique hd hf'
        ((CA.vert_eq_of_disc_vert_eq (d := M.α d) hgd).trans hf'v.symm))
    rw [cX1, cY1, cX2, cY2, hee', hff']
  ·
    have hiff : ∀ d, CA.disc.vert d = CA.disc.vert d0 ↔ M.vert d = M.vert d0 := fun d =>
      ⟨CA.vert_eq_of_disc_vert_eq, fun h => (CA.disc_vert_eq_of_not_split hs h.symm).symm⟩
    have hbal : ∀ Z : Finset D, M.IsFamily Z →
        ((Z.filter fun d => CA.disc.head d = CA.disc.vert d0).card : ℤ) -
          (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0).card = 0 := by
      intro Z hZ
      have h1 : (Z.filter fun d => CA.disc.vert d = CA.disc.vert d0) =
          Z.filter fun d => M.vert d = M.vert d0 := Finset.filter_congr fun d _ => hiff d
      have h2 : (Z.filter fun d => CA.disc.head d = CA.disc.vert d0) =
          Z.filter fun d => M.head d = M.vert d0 := Finset.filter_congr fun d _ => hiff (M.α d)
      rw [h1, h2, hZ.in_eq_out, sub_self]
    rw [hbal X hX, hbal Y hY]
end CylDisc
end GNW.CMap
end

-- === MOD 83: GNW.TorusCylGlueDeltaArc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
variable (CA : CylArc S)
lemma innerFace_not_mem (hS : S.IsSimple) (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) : ∀ j, M.face x ≠ S.face j := by
  intro j hj
  have hne := CA.simple.2.2.1 i
  have hholes := CA.holes
  simp only [VFCurve.hIn, VFCurve.hOut] at hholes
  rcases VFCurve.cut_face_of_mem hS hj with h | h <;> rw [hx] at h <;>
    rcases hholes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne.2 (h.trans h2.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.1 (h.trans h1.symm)
  · exact hne.2 (h.trans h2.symm)
lemma head_sub_vert_φ {P : CA.disc.Vertex → ℤ × ℤ} (i : Fin CA.m) {x : D}
    (hx : S.cut.face x = CA.arc.innerFace i) :
    P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x)) =
      (if x = M.α (CA.arc.inC i.succ) then CA.delta P i.succ else 0) -
        (if x = M.α (CA.arc.outC i.castSucc) then CA.delta P i.castSucc else 0) := by
  have hne := CA.simple.2.2.1 i
  have hφ : S.cut.φ x = S.cut.σ (M.α x) := rfl
  have hhead : CA.disc.head x = CA.disc.vert (M.α x) := rfl
  by_cases h1 : ∃ k, M.α x = CA.arc.inC k
  · obtain ⟨k, hk⟩ := h1
    have hxk : x = M.α (CA.arc.inC k) := by rw [← hk, M.α_α']
    have hk' : k = i.succ := by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · exfalso
        rw [hxk] at hx
        exact hne.1 (hx.symm.trans (VFArc.face_α_inC_zero CA.arc))
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_inC_succ CA.arc j).symm.trans hx)]
    subst hk'
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [if_pos hxk, if_neg hx2, sub_zero]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.outC i.succ) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_outC CA.simple i.succ).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    rfl
  by_cases h2 : ∃ k, M.α x = CA.arc.outC k
  · obtain ⟨k, hk⟩ := h2
    have hxk : x = M.α (CA.arc.outC k) := by rw [← hk, M.α_α']
    have hk' : k = i.castSucc := by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · rw [hxk] at hx
        rw [CA.simple.2.1 ((VFArc.face_α_outC_castSucc CA.arc j).symm.trans hx)]
      · exfalso
        rw [hxk] at hx
        exact hne.2 (hx.symm.trans (VFArc.face_α_outC_last CA.arc))
    subst hk'
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h
      apply VFArc.inC_ne_outC CA.simple i.succ i.castSucc
      rw [← hk, h, M.α_α']
    rw [if_neg hx1, if_pos hxk]
    have e2 : S.cut.φ x = CA.disc.σ (CA.arc.inC i.castSucc) := by
      rw [hφ, hk]
      exact (VFArc.cut_σ_inC CA.simple i.castSucc).symm
    rw [hhead, e2, CMap.vert_σ, hk]
    unfold delta
    abel
  · push_neg at h1 h2
    have hx1 : x ≠ M.α (CA.arc.inC i.succ) := by
      intro h; exact h1 i.succ (by rw [h, M.α_α'])
    have hx2 : x ≠ M.α (CA.arc.outC i.castSucc) := by
      intro h; exact h2 i.castSucc (by rw [h, M.α_α'])
    rw [if_neg hx1, if_neg hx2, sub_zero, hhead, hφ,
      ← VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨h1 k, h2 k⟩)]
    change P (CA.disc.vert (M.α x)) - P (CA.disc.vert (CA.disc.σ (M.α x))) = 0
    rw [CMap.vert_σ, sub_self]
theorem delta_castSucc_eq_succ (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (i : Fin CA.m) :
    CA.delta P i.castSucc = CA.delta P i.succ := by
  have hd2face : S.cut.face (M.α (CA.arc.outC i.castSucc)) = CA.arc.innerFace i :=
    VFArc.face_α_outC_castSucc CA.arc i
  have hd1face : S.cut.face (M.α (CA.arc.inC i.succ)) = CA.arc.innerFace i :=
    VFArc.face_α_inC_succ CA.arc i
  have hz2 := CA.innerFace_not_mem hS i hd2face
  have hO : ∀ x, x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc)))
      ↔ S.cut.face x = CA.arc.innerFace i := by
    intro x
    rw [Finset.mem_filter, ← hd2face]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).2 h.symm).symm
    · intro h; exact ((VFCurve.cut_face_eq_iff_of_not_mem hz2 x).1 h.symm).symm
  have hω := τ.ω_face (M.face (M.α (CA.arc.outC i.castSucc)))
  have hb : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert (S.cut.φ x)) =
      ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      P (CA.disc.vert x) := by
    refine Finset.sum_nbij' (fun x => S.cut.φ x) (fun x => S.cut.φ.symm x) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [hO] at ha ⊢
      rw [CMap.face_φ]; exact ha
    · intro a ha
      rw [hO] at ha ⊢
      rw [← CMap.face_φ, Equiv.apply_symm_apply]; exact ha
    · intro a _; exact Equiv.symm_apply_apply _ _
    · intro a _; exact Equiv.apply_symm_apply _ _
    · intro a _; rfl
  have hsum : ∑ x ∈ Finset.univ.filter (fun d => M.face d = M.face (M.α (CA.arc.outC i.castSucc))),
      (P (CA.disc.head x) - P (CA.disc.vert (S.cut.φ x))) = 0 := by
    rw [Finset.sum_sub_distrib, hb, ← Finset.sum_sub_distrib, ← hω]
    exact Finset.sum_congr rfl fun x _ => (hP x).symm
  rw [Finset.sum_congr rfl fun x hx => CA.head_sub_vert_φ (P := P) i ((hO x).1 hx),
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos ((hO _).2 hd1face), if_pos ((hO _).2 hd2face)] at hsum
  exact (sub_eq_zero.1 hsum).symm
theorem delta_eq (hS : S.IsSimple) {τ : M.TorusCoords} {P : CA.disc.Vertex → ℤ × ℤ}
    (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)) (k : Fin (CA.m + 1)) :
    CA.delta P k = CA.delta P 0 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← CA.delta_castSucc_eq_succ hS hP i, ih]
end CylArc
end GNW.CMap
end

-- === MOD 84: GNW.TorusCylGlueDeltaCurve ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace VFCurve
lemma segDisp_eq_of_cut_invariant (hS : S.IsSimple) {τ : M.TorusCoords} {Q : D → ℤ × ℤ}
    (hQ : ∀ x, Q (S.cut.σ x) = Q x) (hω : ∀ d, τ.ω d = Q (M.α d) - Q d) (i : Fin (n + 1)) :
    τ.segDisp S i = Q (S.inC (i + 1)) - Q (S.inC i) := by
  unfold TorusCoords.segDisp
  set L := S.segLen i with hL
  set d0 := M.σ (S.outC i) with hd0
  have hLspec : (M.φ ^ L) d0 = M.σ (S.inC (i + 1)) := S.pow_segLen i
  have hLmin : ∀ t, t < L → (M.φ ^ t) d0 ≠ M.σ (S.inC (i + 1)) :=
    fun t ht => Nat.find_min (S.exists_segLen i) ht
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exfalso
      have h' := hLspec
      rw [h, pow_zero, Perm.one_apply] at h'
      exact inC_ne_outC hS (i + 1) i (M.σ.injective h').symm
    · exact h
  have hface : ∀ t, M.face ((M.φ ^ t) d0) = S.face i := fun t =>
    (M.face_eq_iff _ _).2 (Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _))
  have hnc : ∀ t, t + 1 < L → ∀ j,
      M.α ((M.φ ^ t) d0) ≠ S.inC j ∧ M.α ((M.φ ^ t) d0) ≠ S.outC j := by
    intro t ht j
    have hstep : (M.φ ^ (t + 1)) d0 = M.σ (M.α ((M.φ ^ t) d0)) := by
      rw [pow_succ', Perm.mul_apply, φ_apply]
    have hf := hface (t + 1)
    rw [hstep] at hf
    constructor
    · intro hj
      rw [hj] at hstep hf
      have hj' : S.face (j - 1) = S.face i := by
        rw [← hf]
        show M.cornerFace (S.outC (j - 1)) = M.cornerFace (S.inC j)
        rw [S.same_face (j - 1), sub_add_cancel]
      have hji : j = i + 1 := by rw [← hS.2 hj', sub_add_cancel]
      rw [hji] at hstep
      exact hLmin (t + 1) ht hstep
    · intro hj
      rw [hj] at hstep hf
      have hji : j = i := hS.2 hf
      rw [hji] at hstep
      have hstep' : (M.φ ^ (t + 1)) d0 = d0 := hstep
      apply hLmin (L - (t + 1)) (by omega)
      rw [← hLspec]
      conv_rhs => rw [show L = (L - (t + 1)) + (t + 1) by omega, pow_add, Perm.mul_apply, hstep']
  have hend : M.α ((M.φ ^ (L - 1)) d0) = S.inC (i + 1) := by
    apply M.σ.injective
    have h' := hLspec
    rw [show L = (L - 1) + 1 by omega, pow_succ', Perm.mul_apply, φ_apply] at h'
    exact h'
  have hstepQ : ∀ t, t + 1 < L → Q ((M.φ ^ (t + 1)) d0) = Q (M.α ((M.φ ^ t) d0)) := by
    intro t ht
    rw [pow_succ', Perm.mul_apply, φ_apply, ← cut_σ_of_ne (S := S) (hnc t ht), hQ]
  have h0Q : Q d0 = Q (S.inC i) := by
    rw [hd0, ← cut_σ_inC hS i, hQ]
  let g : ℕ → ℤ × ℤ := fun t => if t = 0 then Q (S.inC i) else Q (M.α ((M.φ ^ (t - 1)) d0))
  have hg1 : ∀ t, g (t + 1) = Q (M.α ((M.φ ^ t) d0)) := fun t => by simp [g]
  have hg0 : ∀ t, t < L → g t = Q ((M.φ ^ t) d0) := by
    intro t ht
    rcases t with _ | t
    · simp [g, h0Q]
    · rw [hg1, hstepQ t ht]
  have hterm : ∀ t ∈ Finset.range L, τ.ω ((M.φ ^ t) d0) = g (t + 1) - g t := by
    intro t ht
    rw [hω, hg1, hg0 t (Finset.mem_range.1 ht)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub, show L = (L - 1) + 1 by omega, hg1, hend]
  simp [g]
end VFCurve
namespace CylArc
variable (CA : CylArc S)
lemma disc_potential_cut_σ {P : CA.disc.Vertex → ℤ × ℤ} (h0 : ∀ k, CA.delta P k = 0) (x : D) :
    P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) := by
  by_cases hx : ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
  · obtain ⟨k, rfl | rfl⟩ := hx
    · rw [← VFArc.cut_σ_outC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact (sub_eq_zero.1 h).symm
    · rw [← VFArc.cut_σ_inC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact sub_eq_zero.1 h
  · push_neg at hx
    rw [← VFArc.cut_σ_of_ne (A := CA.arc) hx, CMap.vert_σ]
theorem curveCls_eq_zero_of_delta (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    (h0 : ∀ k, CA.delta P k = 0) : τ.curveCls S = 0 := by
  have hQ : ∀ x, P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) :=
    CA.disc_potential_cut_σ h0
  have hω : ∀ d, τ.ω d = P (CA.disc.vert (M.α d)) - P (CA.disc.vert d) := fun d => hP d
  unfold TorusCoords.curveCls
  rw [Finset.sum_congr rfl (fun i _ =>
      VFCurve.segDisp_eq_of_cut_invariant (Q := fun x => P (CA.disc.vert x)) hS hQ hω i),
    Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
end CylArc
end GNW.CMap
end

-- === MOD 85: GNW.TorusCylGlueDelta ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
include CD in
theorem cls_ne_zero_of_avoid (hS : S.IsSimple) {τ : M.TorusCoords} (hY : τ.curveCls S ≠ 0)
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C)
    (havoid : ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) (hsplit : ∃ d ∈ C, CA.Split d) :
    τ.cls C ≠ 0 := by
  classical
  set δ0 := CA.delta P 0
  have hδ : ∀ k, CA.delta P k = δ0 := fun k => CA.delta_eq hS hP k
  have hδ0 : δ0 ≠ 0 := by
    intro h0
    exact hY (CA.curveCls_eq_zero_of_delta hS hP (fun k => (hδ k).trans h0))
  have hsum1 : τ.cls C = ∑ d ∈ C, (P (CA.disc.head d) - P (CA.disc.vert d)) := by
    unfold TorusCoords.cls
    exact Finset.sum_congr rfl fun d _ => hP d
  have hnext : ∑ d ∈ C, P (CA.disc.vert d) = ∑ d ∈ C, P (CA.disc.vert (M.famNext C d)) := by
    symm
    refine Finset.sum_bij (fun d _ => M.famNext C d) (fun d hd => hC.famNext_mem hd)
      (fun d₁ h₁ d₂ h₂ h => hC.famNext_inj h₁ h₂ h) (fun b hb => ?_) (fun d _ => rfl)
    obtain ⟨a, ha, hab⟩ := (hC.exists_head_iff (M.vert b)).2 ⟨b, hb, rfl⟩
    exact ⟨a, ha, hC.famNext_eq_of ha hb hab.symm⟩
  have hterm : ∀ d ∈ C, P (CA.disc.head d) - P (CA.disc.vert (M.famNext C d)) =
      if CA.Split (M.α d) then δ0 else 0 := by
    intro d hd
    have he := hC.famNext_mem hd
    have hev : M.vert (M.famNext C d) = M.vert (M.α d) := hC.vert_famNext hd
    by_cases hs : CA.Split (M.α d)
    · simp only [hs, ↓reduceIte]
      have hnS : ∀ i, M.vert (M.α d) ≠ S.vertex i := fun i hi => havoid _ he i (hev.trans hi)
      obtain ⟨k, hk⟩ : ∃ k, S.cut.vert (M.α d) = CA.arc.vertex k := by
        rcases hs with ⟨i, hi⟩ | h
        · exact absurd hi (hnS i)
        · exact h
      have hdk : M.vert (M.α d) = M.vert (CA.arc.inC k) :=
        VFCurve.vert_eq_of_cut_vert_eq (S := S) hk
      have hkS : ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i := fun i hi => hnS i (hdk.trans hi)
      have h1 : CA.disc.vert (M.α d) = CA.disc.vert (CA.arc.inC k) :=
        CD.low_eq hs (hCp.2 d hd hs) (CA.low_inC k hkS) hdk
      have hse : CA.Split (M.famNext C d) := (CA.split_iff_of_vert_eq hev).2 hs
      have h2 : CA.disc.vert (M.famNext C d) = CA.disc.vert (CA.arc.outC k) :=
        CD.high_eq hse (hCp.1 _ he hse) (CA.high_outC k hkS)
          (hev.trans (hdk.trans (CA.vert_inC_eq_vert_outC k)))
      have h1' : CA.disc.head d = CA.disc.vert (CA.arc.inC k) := h1
      rw [h1', h2]
      exact hδ k
    · simp only [hs, ↓reduceIte]
      have : CA.disc.head d = CA.disc.vert (M.famNext C d) :=
        CA.disc_vert_eq_of_not_split hs hev.symm
      rw [this, sub_self]
  have hcls : τ.cls C = ∑ d ∈ C, (if CA.Split (M.α d) then δ0 else 0) := by
    rw [hsum1, Finset.sum_sub_distrib, hnext, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  obtain ⟨d0, hd0, hs0⟩ := hsplit
  obtain ⟨d, hd, hdv⟩ := (hC.exists_head_iff (M.vert d0)).2 ⟨d0, hd0, rfl⟩
  have hsd : CA.Split (M.α d) :=
    (CA.split_iff_of_vert_eq (show M.vert d0 = M.vert (M.α d) from hdv.symm)).1 hs0
  rw [hcls, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
  intro h
  rcases smul_eq_zero.1 h with h | h
  · have h' := Finset.card_eq_zero.1 h
    rw [Finset.filter_eq_empty_iff] at h'
    exact h' hd hsd
  · exact hδ0 h
end CylDisc
end GNW.CMap
end

-- === MOD 86: GNW.TorusCylGlueCross ===
section
open Equiv Function
namespace GNW
lemma det_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (y : ℤ × ℤ) :
    det (∑ i ∈ s, f i) y = ∑ i ∈ s, det (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_left, ih]
lemma det_eq_zero_of_ne_zero {x y z : ℤ × ℤ} (hx : x ≠ 0) (hy : det x y = 0) (hz : det x z = 0) :
    det y z = 0 := by
  by_contra h
  apply hx
  have h1 : det y z * x.1 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.1 * hz - z.1 * hy
  have h2 : det y z * x.2 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.2 * hz - z.2 * hy
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left h) ((mul_eq_zero.1 h2).resolve_left h)
lemma eq_or_eq_neg_of_det_eq_zero {x y : ℤ × ℤ} (hx : Lattice.Primitive x)
    (hy : Lattice.Primitive y) (h : det x y = 0) : x = y ∨ x = -y := by
  obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hy h
  have h1 : Int.gcd (t * y.1) (t * y.2) = 1 := hx
  have hy' : Int.gcd y.1 y.2 = 1 := hy
  rw [Int.gcd_mul_left, hy', mul_one] at h1
  rcases Int.natAbs_eq_iff.1 h1 with ht | ht
  · left
    rw [ht]
    simp
  · right
    rw [ht]
    simp
lemma eq_of_nsmul_eq_nsmul {x a : ℤ × ℤ} (hx : Lattice.Primitive x) (ha : Lattice.Primitive a)
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (h : r • x = k • a) : r = k ∧ x = a := by
  have hc1 : (r : ℤ) * x.1 = (k : ℤ) * a.1 := by
    have := congrArg Prod.fst h
    simpa [Prod.smul_fst, nsmul_eq_mul] using this
  have hc2 : (r : ℤ) * x.2 = (k : ℤ) * a.2 := by
    have := congrArg Prod.snd h
    simpa [Prod.smul_snd, nsmul_eq_mul] using this
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdet : det x a = 0 := by
    have e : (r : ℤ) * det x a = 0 := by
      unfold det
      linear_combination a.2 * hc1 - a.1 * hc2
    exact (mul_eq_zero.1 e).resolve_left hr'
  have ha0 := ha.ne_zero
  rcases eq_or_eq_neg_of_det_eq_zero hx ha hdet with hxa | hxa
  · subst hxa
    refine ⟨?_, rfl⟩
    by_contra hne
    have hrk : ((r : ℤ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.1 = 0 by linear_combination hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.2 = 0 by linear_combination hc2)).resolve_left hrk)
  · subst hxa
    exfalso
    simp only [Prod.fst_neg, Prod.snd_neg] at hc1 hc2
    have hrk : ((r : ℤ) + k) ≠ 0 := by positivity
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.1 = 0 by linear_combination -hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.2 = 0 by linear_combination -hc2)).resolve_left hrk)
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
theorem CylArc.det_cls_curveCls_of_locPos (CA : CylArc S) {τ : M.TorusCoords} (hτ : τ.IsGood)
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C) :
    0 ≤ det (τ.cls C) (τ.curveCls S) ∧
      (det (τ.cls C) (τ.curveCls S) = 0 → ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) := by
  classical
  have hcr := hτ.1 n S C hC.balanced
  have hsec : ∀ i, ∑ d ∈ S.sector i, M.flow C d = (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    intro i
    have h0 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hαd
      have hv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
      have hs : CA.Split (M.α (M.α d)) := by
        rw [M.α_α']
        exact Or.inl ⟨i, hv⟩
      have hL := hCp.2 (M.α d) hαd hs
      rw [M.α_α'] at hL
      exact hL.1 i hv hd
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [h0]
    simp
  have hcross : S.crossing C = ∑ i, (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    unfold VFCurve.crossing
    exact Finset.sum_congr rfl fun i _ => hsec i
  rw [← hcr, hcross]
  refine ⟨Finset.sum_nonneg (fun i _ => by positivity), fun h0 d hd i hdi => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i
    (Finset.mem_univ _)
  have hH := hCp.1 d hd (Or.inl ⟨i, hdi⟩)
  have hmem : d ∈ (S.sector i).filter (· ∈ C) := Finset.mem_filter.2 ⟨hH.1 i hdi, hd⟩
  have : 0 < ((S.sector i).filter (· ∈ C)).card := Finset.card_pos.2 ⟨d, hmem⟩
  omega
end CMap
end GNW
end

-- === MOD 87: GNW.TorusCylGlue ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
theorem glue {τ : M.TorusCoords} (hM : M.IsTorus) (hMs : M.IsSimple) (hS : S.IsSimple)
    (hZ : S.cut.IsSphere) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (ha : a ≠ 0) (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (F : Finset (D ⊕ (Fin (CD.m' + 1) × Bool))) (hF : (CD.K hMs hZ).IsLinkage CD.pairing F)
    (hspan : (CD.K hMs hZ).Spans F) :
    ∃ A' : Finset D, M.IsFamily A' ∧ (∀ v : M.Vertex, ∃ d ∈ A', M.vert d = v) ∧
      τ.cls A' = τ.cls A ∧ (M.famCycles A').card = (M.famCycles A).card ∧
      ∀ C ∈ M.famCycles A', τ.cls C = a := by
  classical
  obtain ⟨A', hA', hcov, hA'p, hA'split⟩ := CD.exists_family hMs hS hZ F hF hspan
  obtain ⟨P, hP⟩ := CD.exists_potential hZ τ
  have hApos := CA.locPos_of_tight hτ hA hSN hpos
  have hAs := CA.covers_split_of_tight hτ hA hSN hpos
  have hcls : τ.cls A' = τ.cls A :=
    CD.cls_eq_of_locPos hP hA' hA hA'p hApos (fun d _ => hcov (M.vert d)) hAs
  have hdetA : det (τ.cls A') (τ.curveCls S) = (n : ℤ) + 1 := by
    rw [hcls, ← hSN]
    push_cast
    ring
  have hY : τ.curveCls S ≠ 0 := by
    intro h
    rw [h, det_zero_right] at hdetA
    omega
  have hcyc' : ∀ C ∈ M.famCycles A', M.IsCyc C ∧ M.IsFamily C ∧ CA.LocPos C := fun C hC =>
    ⟨(hA'.mem_famCycles hC).1, (hA'.mem_famCycles hC).1.1, hA'p.mono (hA'.mem_famCycles hC).2⟩
  have hsum : det (τ.cls A') (τ.curveCls S) =
      ∑ C ∈ M.famCycles A', det (τ.cls C) (τ.curveCls S) := by
    rw [TorusCoords.cls_eq_sum_famCycles hA', det_sum_left]
  obtain ⟨C0, hC0, hC0pos⟩ : ∃ C0 ∈ M.famCycles A', 0 < det (τ.cls C0) (τ.curveCls S) := by
    by_contra h
    push_neg at h
    have : ∑ C ∈ M.famCycles A', det (τ.cls C) (τ.curveCls S) ≤ 0 := Finset.sum_nonpos h
    omega
  have hposC : ∀ C ∈ M.famCycles A', 0 < det (τ.cls C) (τ.curveCls S) := by
    intro C hC
    obtain ⟨-, hCF, hCp⟩ := hcyc' C hC
    obtain ⟨h0, hav⟩ := CA.det_cls_curveCls_of_locPos hτ hCF hCp
    rcases h0.lt_or_eq with h | h
    · exact h
    exfalso
    have hne := CD.cls_ne_zero_of_avoid hS hY hP hCF hCp (hav h.symm) (hA'split C hC)
    have hCC0 : C ≠ C0 := by
      rintro rfl
      omega
    have hdisj := TorusCoords.det_cls_eq_zero_of_disjoint hτ hCF (hcyc' C0 hC0).2.1
      (hA'.famCycles_vertex_disjoint hC hC0 hCC0)
    have h3 := det_eq_zero_of_ne_zero hne h.symm hdisj
    have h4 : det (τ.cls C0) (τ.curveCls S) = 0 := by
      unfold det at h3 ⊢
      linear_combination -h3
    omega
  have hprim : ∀ C ∈ M.famCycles A', Lattice.Primitive (τ.cls C) := by
    intro C hC
    rcases TorusCoords.cls_cyc_primitive hτ (hcyc' C hC).1 with h | h
    · have := hposC C hC
      rw [h, det_zero_left] at this
      omega
    · exact h
  have hall : ∀ C ∈ M.famCycles A', τ.cls C = τ.cls C0 := by
    intro C hC
    have hdet : det (τ.cls C) (τ.cls C0) = 0 := by
      by_cases hCC0 : C = C0
      · rw [hCC0, det_self]
      · exact TorusCoords.det_cls_eq_zero_of_disjoint hτ (hcyc' C hC).2.1 (hcyc' C0 hC0).2.1
          (hA'.famCycles_vertex_disjoint hC hC0 hCC0)
    rcases eq_or_eq_neg_of_det_eq_zero (hprim C hC) (hprim C0 hC0) hdet with h | h
    · exact h
    · exfalso
      have := hposC C hC
      rw [h, det_neg_left] at this
      omega
  have hA'sum : τ.cls A' = (M.famCycles A').card • τ.cls C0 := by
    rw [TorusCoords.cls_eq_sum_famCycles hA', Finset.sum_congr rfl hall, Finset.sum_const]
  have hAsum : τ.cls A = (M.famCycles A).card • a := by
    rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const]
  have hAne : (M.famCycles A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.card_empty, zero_smul] at hAsum
    rw [hcls, hAsum, det_zero_left] at hdetA
    omega
  obtain ⟨C1, hC1⟩ := hAne
  have haprim : Lattice.Primitive a := by
    rcases TorusCoords.cls_cyc_primitive hτ (hA.mem_famCycles hC1).1 with h | h
    · exact absurd ((hcyc C1 hC1).symm.trans h) ha
    · rwa [hcyc C1 hC1] at h
  have hcard0 : 0 < (M.famCycles A').card := Finset.card_pos.2 ⟨C0, hC0⟩
  have hcard1 : 0 < (M.famCycles A).card := Finset.card_pos.2 ⟨C1, hC1⟩
  obtain ⟨hrk, hba⟩ := eq_of_nsmul_eq_nsmul (hprim C0 hC0) haprim hcard0 hcard1
    (hA'sum.symm.trans (hcls.trans hAsum))
  exact ⟨A', hA', hcov, hcls, hrk, fun C hC => (hall C hC).trans hba⟩
end CylDisc
end GNW.CMap
end

-- === MOD 88: GNW.DiscCycle ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (G : PGraph V)
public def InArc (v x y w : V) : Prop :=
  ∃ j, 0 < j ∧ (G.rot v)^[j] x = w ∧ ∀ j' ≤ j, (G.rot v)^[j'] x ≠ y
public def ConnOn (A : Set V) : Prop := ∀ x ∈ A, ∀ y ∈ A, G.ReachIn A x y
public def cycAt (C : List V) (h : C ≠ []) (k : ℕ) : V :=
  C.get ⟨k % C.length, Nat.mod_lt _ (List.length_pos_of_ne_nil h)⟩
private lemma mod_two_aux (L j : ℕ) (h : j < 2 * L) : j % L = if j < L then j else j - L := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
private lemma mod_ne_aux (L k d : ℕ) (hd : 0 < d) (hdL : d < L) : (k + d) % L ≠ k % L := by
  intro h
  rw [← Nat.mod_add_mod k L d] at h
  have hr : k % L < L := Nat.mod_lt _ (by omega)
  rw [mod_two_aux L (k % L + d) (by omega)] at h
  split_ifs at h <;> omega
section cycTools
variable {C : List V} (hC : C ≠ [])
lemma cycAt_mem (k : ℕ) : cycAt C hC k ∈ C := List.get_mem _ _
lemma cycAt_congr {k k' : ℕ} (h : k % C.length = k' % C.length) : cycAt C hC k = cycAt C hC k' := by
  unfold cycAt; congr 1; exact Fin.ext h
lemma cycAt_of_lt {k : ℕ} (hk : k < C.length) : cycAt C hC k = C[k] := by
  unfold cycAt; simp [Nat.mod_eq_of_lt hk]
lemma cycAt_eq_iff (hnd : C.Nodup) {k k' : ℕ} :
    cycAt C hC k = cycAt C hC k' ↔ k % C.length = k' % C.length := by
  unfold cycAt; rw [hnd.get_inj_iff, Fin.ext_iff]
lemma exists_cycAt {v : V} (hv : v ∈ C) : ∃ i, i < C.length ∧ cycAt C hC i = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  exact ⟨i, hi, cycAt_of_lt hC hi⟩
public def cycE (C : List V) (hC : C ≠ []) (u v : V) : Prop :=
  ∃ k, (cycAt C hC k = u ∧ cycAt C hC (k + 1) = v) ∨ (cycAt C hC (k + 1) = u ∧ cycAt C hC k = v)
lemma cycE_symm {u v : V} (h : cycE C hC u v) : cycE C hC v u := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨k, Or.inl ⟨h.2, h.1⟩⟩
lemma cycE_mem {u v : V} (h : cycE C hC u v) : u ∈ C := by
  obtain ⟨k, h | h⟩ := h
  · rw [← h.1]; exact cycAt_mem hC _
  · rw [← h.1]; exact cycAt_mem hC _
lemma cycE_iff (hnd : C.Nodup) (k : ℕ) {u : V} :
    cycE C hC (cycAt C hC k) u ↔ u = cycAt C hC (k + 1) ∨ u = cycAt C hC (k + C.length - 1) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  constructor
  · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      rw [← h2]
      rw [cycAt_eq_iff hC hnd] at h1 ⊢
      exact Nat.ModEq.add_right 1 h1
    · right
      rw [← h2]
      rw [cycAt_eq_iff hC hnd] at h1 ⊢
      have := Nat.ModEq.add_right (C.length - 1) h1
      rw [show j + 1 + (C.length - 1) = j + C.length by omega,
        show k + (C.length - 1) = k + C.length - 1 by omega] at this
      unfold Nat.ModEq at this
      rwa [Nat.add_mod_right] at this
  · rintro (h | h)
    · exact ⟨k, Or.inl ⟨rfl, h.symm⟩⟩
    · refine ⟨k + C.length - 1, Or.inr ⟨?_, h.symm⟩⟩
      rw [cycAt_eq_iff hC hnd, show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right]
lemma cycAt_adj_lt (hcy : G.IsCycle C) {r : ℕ} (hr : r < C.length) :
    G.adj (cycAt C hC r) (cycAt C hC (r + 1)) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  rcases Nat.lt_or_ge (r + 1) C.length with h1 | h1
  · rw [cycAt_of_lt hC hr, cycAt_of_lt hC h1]
    exact hcy.1.2.1.getElem r h1
  · have hr1 : r + 1 = C.length := by omega
    rw [cycAt_congr hC (show (r + 1) % C.length = 0 % C.length by
      rw [hr1, Nat.mod_self, Nat.zero_mod]), cycAt_of_lt hC hr, cycAt_of_lt hC hL]
    obtain ⟨a, b, ha, hb, hba⟩ := hcy.2.2
    have h0 : C[0] = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL] at ha
      exact Option.some.inj ha
    have hl : C[r] = b := by
      rw [List.getLast?_eq_getElem?, show C.length - 1 = r by omega,
        List.getElem?_eq_getElem hr] at hb
      exact Option.some.inj hb
    rw [h0, hl]
    exact hba
lemma cycAt_adj (hcy : G.IsCycle C) (k : ℕ) : G.adj (cycAt C hC k) (cycAt C hC (k + 1)) := by
  have hL : 0 < C.length := List.length_pos_of_ne_nil hC
  have e1 : cycAt C hC k = cycAt C hC (k % C.length) := cycAt_congr hC (Nat.mod_mod _ _).symm
  have e2 : cycAt C hC (k + 1) = cycAt C hC (k % C.length + 1) :=
    cycAt_congr hC (Nat.mod_add_mod k C.length 1).symm
  rw [e1, e2]
  exact G.cycAt_adj_lt hC hcy (Nat.mod_lt _ hL)
lemma cycE_adj (hcy : G.IsCycle C) {u v : V} (h : cycE C hC u v) : G.adj u v := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · rw [← h1, ← h2]; exact G.cycAt_adj hC hcy k
  · rw [← h1, ← h2]; exact G.adj_symm (G.cycAt_adj hC hcy k)
lemma cycE_even (hcy : G.IsCycle C) (v : V) :
    Even (G.verts.filter (fun u => cycE C hC v u)).card := by
  have hL3 : 3 ≤ C.length := hcy.2.1
  have hnd : C.Nodup := hcy.1.2.2.1
  by_cases hv : v ∈ C
  · obtain ⟨r, hr, rfl⟩ := exists_cycAt hC hv
    have hne : cycAt C hC (r + 1) ≠ cycAt C hC (r + C.length - 1) := by
      rw [Ne, cycAt_eq_iff hC hnd, mod_two_aux _ (r + 1) (by omega),
        mod_two_aux _ (r + C.length - 1) (by omega)]
      split_ifs <;> omega
    have heq : G.verts.filter (fun u => cycE C hC (cycAt C hC r) u) =
        {cycAt C hC (r + 1), cycAt C hC (r + C.length - 1)} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rw [cycE_iff hC hnd]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rcases h with rfl | rfl <;> exact hcy.1.2.2.2 _ (cycAt_mem hC _)
    rw [heq, Finset.card_pair hne]
    exact even_two
  · rw [Finset.filter_false_of_mem (fun u _ h => hv (cycE_mem hC h))]
    simp
lemma cycle_jordan (hcy : G.IsCycle C) : ∃ s : V → V → Bool,
    (∀ {u v}, G.adj u v → s v (G.rot v u) = s u v) ∧
      (∀ {u v}, G.adj u v → (s u v ≠ s v u ↔ cycE C hC u v)) :=
  G.jordan (cycE C hC) (fun h => cycE_symm hC h) (fun h => G.cycE_adj hC hcy h)
    (fun v => G.cycE_even hC hcy v)
end cycTools
section sideAux
variable {G} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, G.adj u v → s v (G.rot v u) = s u v)
  (hflip : ∀ {u v}, G.adj u v → (s u v ≠ s v u ↔ E u v))
include hface hflip
lemma sA_symm {x y : V} (h : G.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))
lemma sA_rot {x w : V} (hw : G.adj x w) (j : ℕ) (hj : 0 < j)
    (hmin : ∀ j', 0 < j' → j' < j → ¬ E x ((G.rot x)^[j'] w)) :
    s x ((G.rot x)^[j] w) = s w x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hface (G.adj_symm hw)
    · rw [Function.iterate_succ_apply']
      have hadj := G.rot_iterate_adj hw j
      rw [hface (G.adj_symm hadj), sA_symm hface hflip hadj (hmin j hpos (by omega))]
      exact ih hpos (fun j' h0 h1 => hmin j' h0 (by omega))
lemma sA_off {x y z : V} (hy : G.adj x y) (hz : G.adj x z) (hx : ∀ w, ¬ E x w) :
    s x y = s x z := by
  obtain ⟨m, rfl⟩ := G.rot_orbit hy hz
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; rfl
  · rw [sA_rot hface hflip hy m hpos (fun j' _ _ => hx _)]
    exact (sA_symm hface hflip hy (hx y)).symm
lemma sA_arc {x q p : V} (hq : G.adj x q) (hp : G.adj x p) (hE : ∀ w, E x w → w = q ∨ w = p)
    {j : ℕ} (hj0 : 0 < j) (hjp : ∀ j' < j, (G.rot x)^[j'] q ≠ p) :
    s x ((G.rot x)^[j] q) = s q x := by
  apply sA_rot hface hflip hq j hj0
  intro j' h0 h1 hEj
  rcases hE _ hEj with he | he
  · obtain ⟨m, hm⟩ := G.rot_orbit hq hp
    have hper : Function.IsPeriodicPt (G.rot x) j' q := he
    have := hper.iterate_mod_apply m
    rw [hm] at this
    exact hjp (m % j') (lt_trans (Nat.mod_lt m h0) h1) this
  · exact hjp j' h1 he
lemma sA_dartSeq {u v : V} (h : G.adj u v) (n : ℕ) :
    G.adj (G.dartSeq u v n).1 (G.dartSeq u v n).2 ∧
      s (G.dartSeq u v n).1 (G.dartSeq u v n).2 = s u v := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih => exact ⟨G.rot_adj (G.adj_symm ih.1), (hface ih.1).trans ih.2⟩
end sideAux
theorem cycle_sides {C : List V} (hC : G.IsCycle C) : ∃ side : V → Prop,
    (∀ u v, G.adj u v → u ∉ C → v ∉ C → (side u ↔ side v)) ∧
    (∀ k w, G.adj (cycAt C hC.1.1 k) w → w ∉ C →
      (G.InArc (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + 1)) (cycAt C hC.1.1 (k + C.length - 1)) w
        → side w) ∧
      (G.InArc (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + C.length - 1)) (cycAt C hC.1.1 (k + 1)) w
        → ¬ side w)) ∧
    (∀ a b x, G.adj a b → G.OnFace a b x → x ∉ C → a ∉ C → (side x ↔ side a)) ∧
    (∀ k x, G.OnFace (cycAt C hC.1.1 k) (cycAt C hC.1.1 (k + 1)) x → x ∉ C → ¬ side x) := by
  have hne : C ≠ [] := hC.1.1
  have hnd : C.Nodup := hC.1.2.2.1
  have hL3 : 3 ≤ C.length := hC.2.1
  obtain ⟨s, hface, hflip⟩ := G.cycle_jordan hne hC
  set c := cycAt C hne with hc
  set b0 := s (c 1) (c 0) with hb0def
  have hoff : ∀ x, x ∉ C → ∀ w, ¬ cycE C hne x w := fun x hx w h => hx (cycE_mem hne h)
  have hside : ∀ x y, x ∉ C → G.adj x y → ((∃ y', G.adj x y' ∧ s x y' = b0) ↔ s x y = b0) :=
    fun x y hx hxy => ⟨fun ⟨y', hy', hs⟩ => (sA_off hface hflip hxy hy' (hoff x hx)).trans hs,
      fun h => ⟨y, hxy, h⟩⟩
  have hEk : ∀ k w, cycE C hne (c k) w → w = c (k + 1) ∨ w = c (k + C.length - 1) :=
    fun k w h => (cycE_iff hne hnd k).1 h
  have hprev : ∀ k, c (k + C.length - 1 + 1) = c k := fun k =>
    cycAt_congr hne (by rw [show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right])
  have hadjp : ∀ k, G.adj (c k) (c (k + C.length - 1)) := fun k => by
    have : G.adj (c (k + C.length - 1)) (c (k + C.length - 1 + 1)) := G.cycAt_adj hne hC _
    rw [hprev] at this
    exact G.adj_symm this
  have hstep : ∀ k, s (c (k + 1)) (c k) = s (c (k + 1 + 1)) (c (k + 1)) := by
    intro k
    have hq : G.adj (c (k + 1)) (c (k + 1 + 1)) := G.cycAt_adj hne hC (k + 1)
    have hp : G.adj (c (k + 1)) (c (k + 1 + C.length - 1)) := hadjp (k + 1)
    have hpk : c (k + 1 + C.length - 1) = c k :=
      cycAt_congr hne (by rw [show k + 1 + C.length - 1 = k + C.length by omega, Nat.add_mod_right])
    have hex : ∃ m, (G.rot (c (k + 1)))^[m] (c (k + 1 + 1)) = c (k + 1 + C.length - 1) :=
      G.rot_orbit hq hp
    have hm := Nat.find_spec hex
    have hm0 : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · exfalso
        rw [h0, hpk] at hm
        simp only [Function.iterate_zero, id_eq] at hm
        rw [hc, cycAt_eq_iff hne hnd] at hm
        exact mod_ne_aux C.length k 2 (by norm_num) (by omega) hm
      · exact h0
    have := sA_arc hface hflip hq hp (hEk (k + 1)) hm0 (fun j' hj' => Nat.find_min hex hj')
    rw [hm, hpk] at this
    exact this
  have hb0 : ∀ k, s (c (k + 1)) (c k) = b0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, hstep k]
  refine ⟨fun x => ∃ y, G.adj x y ∧ s x y = b0, ?_, ?_, ?_, ?_⟩
  · intro u v huv hu hv
    show (∃ y, G.adj u y ∧ s u y = b0) ↔ (∃ y, G.adj v y ∧ s v y = b0)
    rw [hside u v hu huv, hside v u hv (G.adj_symm huv),
      sA_symm hface hflip huv (hoff u hu v)]
  · intro k w hw hwC
    have hwE : ¬ cycE C hne (c k) w := by
      intro h; rcases hEk k w h with rfl | rfl <;> exact hwC (cycAt_mem hne _)
    have hsw : s w (c k) = s (c k) w := sA_symm hface hflip hw hwE
    have hqk : G.adj (c k) (c (k + 1)) := G.cycAt_adj hne hC k
    constructor
    · rintro ⟨j, hj0, rfl, hjp⟩
      show ∃ y, _
      rw [hside _ (c k) hwC (G.adj_symm hw), hsw,
        sA_arc hface hflip hqk (hadjp k) (hEk k) hj0 (fun j' hj' => hjp j' hj'.le)]
      exact hb0 k
    · rintro ⟨j, hj0, rfl, hjp⟩
      show ¬ ∃ y, _
      rw [hside _ (c k) hwC (G.adj_symm hw), hsw,
        sA_arc hface hflip (hadjp k) hqk (fun w h => (hEk k w h).symm) hj0
          (fun j' hj' => hjp j' hj'.le)]
      have h1 := hb0 (k + C.length - 1)
      rw [hprev] at h1
      have h2 : s (c k) (c (k + C.length - 1)) ≠ s (c (k + C.length - 1)) (c k) :=
        (hflip (hadjp k)).2 ((cycE_iff hne hnd k).2 (Or.inr rfl))
      rw [h1] at h2
      exact fun h => h2 h.symm
  · rintro a b x hab ⟨n, rfl⟩ hx ha
    obtain ⟨hd, hs⟩ := sA_dartSeq hface hflip hab n
    have hs' : s (G.faceSeq a b n) (G.dartSeq a b n).2 = s a b := hs
    have e1 := hside (G.faceSeq a b n) _ hx hd
    have e2 := hside a b ha hab
    show (∃ y, _) ↔ (∃ y, _)
    rw [e1, e2, hs']
  · rintro k x ⟨n, rfl⟩ hx
    have hab : G.adj (c k) (c (k + 1)) := G.cycAt_adj hne hC k
    obtain ⟨hd, hs⟩ := sA_dartSeq hface hflip hab n
    have hs' : s (G.faceSeq (c k) (c (k + 1)) n) (G.dartSeq (c k) (c (k + 1)) n).2 =
        s (c k) (c (k + 1)) := hs
    have e1 := hside (G.faceSeq (c k) (c (k + 1)) n) _ hx hd
    show ¬ ∃ y, _
    rw [e1, hs']
    have h2 : s (c k) (c (k + 1)) ≠ s (c (k + 1)) (c k) :=
      (hflip hab).2 ((cycE_iff hne hnd k).2 (Or.inl rfl))
    rw [hb0 k] at h2
    exact h2
end PGraph
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n)
private lemma val_finRotate_cy {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
private lemma t_ne_ω_cy (i : Fin n) : D.t i ≠ D.ω := by
  intro h
  have := D.t_adj i
  rw [h] at this
  exact D.Γ.adj_irrefl _ this
lemma t_mem_seg (i : Fin n) : D.t i ∈ D.seg i := ⟨t_ne_ω_cy D i, ⟨0, rfl⟩⟩
lemma t_succ_mem_seg (i : Fin n) : D.t (finRotate n i) ∈ D.seg i :=
  ⟨t_ne_ω_cy D _, ⟨2, D.t_rot i⟩⟩
private def tC (hn : 0 < n) (j : ℕ) : V := D.t ⟨j % n, Nat.mod_lt _ hn⟩
private lemma rot_tC (hn : 0 < n) (j : ℕ) : D.Γ.rot D.ω (tC D hn j) = tC D hn (j + 1) := by
  unfold tC
  rw [D.t_rot]
  congr 1
  apply Fin.ext
  rw [val_finRotate_cy]
  simp [Nat.mod_add_mod]
private lemma tC_congr (hn : 0 < n) {i j : ℕ} (h : i % n = j % n) : tC D hn i = tC D hn j := by
  unfold tC; congr 1; exact Fin.ext h
private lemma t_finRotate_tC (hn : 0 < n) (j : Fin n) : D.t (finRotate n j) = tC D hn (j.val + 1) := by
  unfold tC; congr 1; exact Fin.ext (val_finRotate_cy j)
private lemma bool_ne_aux {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all
private lemma cyc_of_path {a c : Fin n} (hac : a < c) {P : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hPω : D.ω ∉ P) :
    ∃ hC : D.Γ.IsCycle (D.ω :: P),
      PGraph.cycAt (D.ω :: P) hC.1.1 0 = D.ω ∧
      PGraph.cycAt (D.ω :: P) hC.1.1 (0 + 1) = D.t a ∧
      PGraph.cycAt (D.ω :: P) hC.1.1 (0 + (D.ω :: P).length - 1) = D.t c := by
  obtain ⟨⟨hne, hch, hnd, hmem⟩, hhd, hlast⟩ := hP
  cases P with
  | nil => exact absurd rfl hne
  | cons b P' =>
    have hb : b = D.t a := Option.some.inj hhd
    subst hb
    have hac' : D.t a ≠ D.t c := fun h => (ne_of_lt hac) (D.t_inj h)
    have hlen : 2 ≤ (D.t a :: P').length := by
      cases P' with
      | nil => exact absurd (by simpa using hlast) hac'
      | cons b' P'' => simp
    have hlast' : (D.ω :: D.t a :: P').getLast? = some (D.t c) := by
      rw [List.getLast?_cons_cons]; exact hlast
    have hcyc : D.Γ.IsCycle (D.ω :: D.t a :: P') := by
      refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, ?_, D.ω, D.t c, rfl, hlast',
        D.Γ.adj_symm (D.t_adj c)⟩
      · exact List.isChain_cons_cons.2 ⟨D.t_adj a, hch⟩
      · exact List.nodup_cons.2 ⟨hPω, hnd⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact D.ω_mem
        · exact hmem x hx
      · simp only [List.length_cons] at hlen ⊢; omega
    refine ⟨hcyc, ?_, ?_, ?_⟩
    · rw [PGraph.cycAt_of_lt _ (by simp)]; rfl
    · rw [PGraph.cycAt_of_lt _ (by simp)]; rfl
    · have hL' : (D.ω :: D.t a :: P').length - 1 < (D.ω :: D.t a :: P').length := by simp
      rw [PGraph.cycAt_congr hcyc.1.1 (k' := (D.ω :: D.t a :: P').length - 1)
        (by rw [Nat.zero_add]), PGraph.cycAt_of_lt _ hL']
      have h2 : (D.ω :: D.t a :: P')[(D.ω :: D.t a :: P').length - 1]? = some (D.t c) := by
        rw [← List.getLast?_eq_getElem?]; exact hlast'
      rw [List.getElem?_eq_getElem hL'] at h2
      exact Option.some.inj h2
theorem seg_separate {a c : Fin n} (hac : a < c) {P : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hPω : D.ω ∉ P) {j j' : Fin n}
    (hj : a ≤ j ∧ j < c) (hj' : c ≤ j' ∨ j' < a) {x y : V} (hx : x ∈ D.seg j) (hy : y ∈ D.seg j')
    (hxP : x ∉ P) (hyP : y ∉ P) : ¬ D.ReachOff {z | z ∈ P} x y := by
  intro hr
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hcn := c.isLt
  have hac2 : a.val < c.val := Fin.lt_def.1 hac
  have hj1 : a.val ≤ j.val := Fin.le_def.1 hj.1
  have hj2 : j.val < c.val := Fin.lt_def.1 hj.2
  have hj'n := j'.isLt
  obtain ⟨hC, hc0, hc1, hcl⟩ := cyc_of_path D hac hP hPω
  have hne : D.ω :: P ≠ [] := hC.1.1
  have hnd : (D.ω :: P).Nodup := hC.1.2.2.1
  obtain ⟨s, hface, hflip⟩ := D.Γ.cycle_jordan hne hC
  have hEω : ∀ z, PGraph.cycE (D.ω :: P) hne D.ω z ↔ z = D.t a ∨ z = D.t c := by
    intro z
    have := PGraph.cycE_iff hne hnd 0 (u := z)
    rw [hc1, hcl] at this
    rwa [hc0] at this
  have hoff : ∀ z, z ≠ D.ω → z ∉ P → ∀ w, ¬ PGraph.cycE (D.ω :: P) hne z w := by
    intro z hz hzP w h
    rcases List.mem_cons.1 (PGraph.cycE_mem hne h) with h' | h'
    · exact hz h'
    · exact hzP h'
  have hadjT : ∀ i, D.Γ.adj D.ω (tC D hn i) := fun i => D.t_adj _
  have hstepF : ∀ i, s D.ω (tC D hn (i + 1)) = s (tC D hn i) D.ω := by
    intro i; rw [← rot_tC D hn i]; exact hface (D.Γ.adj_symm (hadjT i))
  have hsame : ∀ i, i % n ≠ a.val → i % n ≠ c.val →
      s D.ω (tC D hn (i + 1)) = s D.ω (tC D hn i) := by
    intro i hia hic
    rw [hstepF]
    apply PGraph.sA_symm hface hflip (hadjT i)
    rw [hEω]
    rintro (h | h)
    · exact hia (congrArg Fin.val (D.t_inj h))
    · exact hic (congrArg Fin.val (D.t_inj h))
  have hflipF : ∀ i, (i % n = a.val ∨ i % n = c.val) →
      s D.ω (tC D hn (i + 1)) = !s D.ω (tC D hn i) := by
    intro i h
    rw [hstepF]
    have hE : PGraph.cycE (D.ω :: P) hne D.ω (tC D hn i) := by
      rw [hEω]
      rcases h with h | h
      · exact Or.inl (congrArg D.t (Fin.ext h))
      · exact Or.inr (congrArg D.t (Fin.ext h))
    exact bool_ne_aux ((hflip (hadjT i)).2 hE)
  have hA : ∀ d, a.val + 1 + d ≤ c.val → s D.ω (tC D hn (a.val + 1 + d)) = s D.ω (tC D hn (a.val + 1)) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [show a.val + 1 + (d + 1) = a.val + 1 + d + 1 by omega,
        hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  have hB : ∀ d, c.val + 1 + d ≤ n → s D.ω (tC D hn (c.val + 1 + d)) = !s D.ω (tC D hn (a.val + 1)) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h1 := hA (c.val - a.val - 1) (by omega)
      rw [show a.val + 1 + (c.val - a.val - 1) = c.val by omega] at h1
      rw [Nat.add_zero, hflipF c.val (Or.inr (Nat.mod_eq_of_lt hcn)), h1]
    | succ d ih =>
      intro hd
      rw [show c.val + 1 + (d + 1) = c.val + 1 + d + 1 by omega,
        hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  have hCa : ∀ i, i ≤ a.val → s D.ω (tC D hn i) = !s D.ω (tC D hn (a.val + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h1 := hB (n - c.val - 1) (by omega)
      rw [show c.val + 1 + (n - c.val - 1) = n by omega,
        tC_congr D hn (show n % n = 0 % n by rw [Nat.mod_self, Nat.zero_mod])] at h1
      exact h1
    | succ i ih =>
      intro hi
      rw [hsame _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      exact ih (by omega)
  have hval : ∀ (k : Fin n) (z : V), z ∈ D.seg k →
      ∃ w, D.Γ.adj z w ∧ s z w = s D.ω (tC D hn (k.val + 1)) := by
    intro k z hz
    obtain ⟨-, m, rfl⟩ := hz
    have h0 : D.Γ.adj (D.t k) D.ω := D.Γ.adj_symm (D.t_adj k)
    obtain ⟨hd, hs⟩ := PGraph.sA_dartSeq hface hflip h0 m
    refine ⟨(D.Γ.dartSeq (D.t k) D.ω m).2, hd, ?_⟩
    have e1 : s (D.Γ.faceSeq (D.t k) D.ω m) (D.Γ.dartSeq (D.t k) D.ω m).2 = s (D.t k) D.ω := hs
    rw [e1, ← hface h0, D.t_rot k, t_finRotate_tC D hn k]
  obtain ⟨x', hxx', hsx⟩ := hval j x hx
  obtain ⟨y', hyy', hsy⟩ := hval j' y hy
  have hxω : x ≠ D.ω := hx.1
  have hprop : ∀ u, D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P}} x u →
      ∀ w, D.Γ.adj u w → s u w = s x x' := by
    intro u hu
    induction hu with
    | refl => intro w hw; exact PGraph.sA_off hface hflip hw hxx' (hoff x hxω hxP)
    | tail _ hbc ih =>
      intro w hw
      obtain ⟨hadj, ⟨-, hbω, hbP⟩, ⟨-, hcω, hcP⟩⟩ := hbc
      rw [PGraph.sA_off hface hflip hw (D.Γ.adj_symm hadj) (hoff _ hcω hcP),
        PGraph.sA_symm hface hflip hadj (hoff _ hbω hbP _)]
      exact ih _ hadj
  have heq := hprop y hr y' hyy'
  rw [hsy, hsx] at heq
  have hjv := hA (j.val - a.val) (by omega)
  rw [show a.val + 1 + (j.val - a.val) = j.val + 1 by omega] at hjv
  have hj'v : s D.ω (tC D hn (j'.val + 1)) = !s D.ω (tC D hn (a.val + 1)) := by
    rcases hj' with h | h
    · have h' := Fin.le_def.1 h
      have := hB (j'.val - c.val) (by omega)
      rwa [show c.val + 1 + (j'.val - c.val) = j'.val + 1 by omega] at this
    · have h' := Fin.lt_def.1 h
      exact hCa _ (by omega)
  have key : ∀ b : Bool, b = !b → False := by decide
  exact key _ (hjv.symm.trans (heq.symm.trans hj'v))
theorem crossing {a b c e : Fin n} (hab : a < b) (hbc : b < c) (hce : c < e) {P Q : List V}
    (hP : D.Γ.IsPathFT P (D.t a) (D.t c)) (hQ : D.Γ.IsPathFT Q (D.t b) (D.t e))
    (hPω : D.ω ∉ P) (hQω : D.ω ∉ Q) : ¬ List.Disjoint P Q := by
  intro hdisj
  have hbP : D.t b ∉ P := fun h => hdisj h hQ.first_mem
  have heP : D.t e ∉ P := fun h => hdisj h hQ.last_mem
  apply D.seg_separate (lt_trans hab hbc) hP hPω ⟨hab.le, hbc⟩ (Or.inl hce.le)
    (D.t_mem_seg b) (D.t_mem_seg e) hbP heP
  exact hQ.reachIn (fun z hz => ⟨hQ.1.2.2.2 z hz, fun h => hQω (h ▸ hz), fun h => hdisj h hz⟩)
end PDisc
end GNW
end

-- === MOD 89: GNW.DiscTools ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*}
lemma subRot_eq_of (P : PGraph V) {K : V → V → Prop} {v u : V} {k : ℕ} (hk0 : 0 < k)
    (hk : K v ((P.rot v)^[k] u)) (hmin : ∀ k', 0 < k' → k' < k → ¬ K v ((P.rot v)^[k'] u)) :
    P.subRot K v u = (P.rot v)^[k] u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨k, hk0, hk⟩
  unfold subRot
  rw [dif_pos hex]
  have : Nat.find hex = k := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hk0, hk⟩
    · rcases Nat.lt_or_ge (Nat.find hex) k with hlt | hge
      · exact absurd (Nat.find_spec hex).2 (hmin _ (Nat.find_spec hex).1 hlt)
      · exact hge
  rw [this]
end PGraph
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n)
private lemma val_finRotate_dt {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
public def tN (hn : 0 < n) (j : ℕ) : V := D.t ⟨j % n, Nat.mod_lt _ hn⟩
lemma tN_val (hn : 0 < n) (i : Fin n) : D.tN hn i.val = D.t i := by
  unfold tN; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
lemma tN_of_lt (hn : 0 < n) {j : ℕ} (hj : j < n) : D.tN hn j = D.t ⟨j, hj⟩ := D.tN_val hn ⟨j, hj⟩
lemma tN_eq_of_mod (hn : 0 < n) {i j : ℕ} (h : i % n = j % n) : D.tN hn i = D.tN hn j := by
  unfold tN; congr 1; exact Fin.ext h
lemma rot_tN (hn : 0 < n) (j : ℕ) : D.Γ.rot D.ω (D.tN hn j) = D.tN hn (j + 1) := by
  unfold tN
  rw [D.t_rot]
  congr 1
  apply Fin.ext
  rw [val_finRotate_dt]
  simp [Nat.mod_add_mod]
lemma rot_iterate_tN (hn : 0 < n) (j k : ℕ) :
    (D.Γ.rot D.ω)^[k] (D.tN hn j) = D.tN hn (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rot_tN, Nat.add_assoc]
public noncomputable def subData (W : Finset V) (hW : W ⊆ D.Γ.verts) : D.Γ.SubData where
  W := W
  K := fun u v => D.Γ.adj u v ∧ u ∈ W ∧ v ∈ W
  K_symm := fun ⟨h, hu, hv⟩ => ⟨D.Γ.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := hW
public noncomputable def sub (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) : PDisc V m where
  Γ := D.Γ.restrict (D.subData W hW)
  ω := D.ω
  t j := D.t (Fin.castLE hmn j)
  ω_mem := hω
  t_adj j := ⟨D.t_adj _, hω, (ht _).2 j.2⟩
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h.1
    have him : (i : ℕ) < m := (ht i).1 (hi ▸ h.2.2)
    exact ⟨⟨i, him⟩, by rw [← hi]; rfl⟩
  t_inj a b h := by
    have := D.t_inj h
    exact Fin.castLE_injective hmn this
  t_rot := by
    intro j
    have hn : 0 < n := by omega
    show D.Γ.subRot (D.subData W hW).K D.ω (D.t (Fin.castLE hmn j)) =
      D.t (Fin.castLE hmn (finRotate m j))
    rw [← D.tN_val hn (Fin.castLE hmn j), ← D.tN_val hn (Fin.castLE hmn (finRotate m j))]
    simp only [Fin.val_castLE]
    have hK : ∀ i, i < n → ((D.subData W hW).K D.ω (D.tN hn i) ↔ i < m) := by
      intro i hi
      rw [D.tN_of_lt hn hi]
      exact ⟨fun h => (ht _).1 h.2.2, fun h => ⟨D.t_adj _, hω, (ht _).2 h⟩⟩
    rcases Nat.lt_or_ge (j.val + 1) m with h1 | h1
    · have hv : (finRotate m j).val = j.val + 1 := by
        rw [val_finRotate_dt]; exact Nat.mod_eq_of_lt h1
      rw [hv]
      have := PGraph.subRot_eq_of D.Γ (K := (D.subData W hW).K) (v := D.ω) (u := D.tN hn j)
        (k := 1) one_pos (by rw [D.rot_iterate_tN]; exact (hK _ (by omega)).2 h1)
        (fun k' h0 h1 => by omega)
      rw [this, D.rot_iterate_tN]
    · have hjm : j.val + 1 = m := by omega
      have hv : (finRotate m j).val = 0 := by rw [val_finRotate_dt, hjm, Nat.mod_self]
      rw [hv]
      have hlast : D.tN hn (j.val + (n - m + 1)) = D.tN hn 0 :=
        D.tN_eq_of_mod hn (by rw [show j.val + (n - m + 1) = n by omega, Nat.mod_self, Nat.zero_mod])
      have := PGraph.subRot_eq_of D.Γ (K := (D.subData W hW).K) (v := D.ω) (u := D.tN hn j)
        (k := n - m + 1) (by omega)
        (by rw [D.rot_iterate_tN, hlast]; exact (hK 0 hn).2 hm)
        (fun k' h0 h1 => by rw [D.rot_iterate_tN, hK _ (by omega)]; omega)
      rw [this, D.rot_iterate_tN, hlast]
lemma sub_reach_of (W : Finset V) (hW : W ⊆ D.Γ.verts) {a b : V}
    (h : D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} a b) :
    (D.Γ.restrict (D.subData W hW)).ReachIn ↑W a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hab, ⟨haW, -⟩, ⟨hbW, -⟩⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨⟨hab, haW, hbW⟩, haW, hbW⟩
lemma sub_reach_ω (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) : (D.Γ.restrict (D.subData W hW)).ReachIn ↑W x D.ω := by
  by_cases hxω : x = D.ω
  · subst hxω; exact Relation.ReflTransGen.refl
  obtain ⟨i, him, hr⟩ := hcon x hx hxω
  have hr' := D.sub_reach_of W hW hr
  have hti : D.t i ∈ W := (ht i).2 him
  exact Relation.ReflTransGen.tail (PGraph.reachIn_symm _ hr')
    ⟨⟨D.Γ.adj_symm (D.t_adj i), hti, hω⟩, hti, hω⟩
lemma sub_deg (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (hxω : x ≠ D.ω) : ∃ w, (D.subData W hW).K x w := by
  have h := PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx)
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨c, -, hc⟩
  · exact absurd h hxω
  · exact ⟨c, (D.subData W hW).K_symm hc.1⟩
lemma sub_seg_lt (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (i : Fin n) (hi : (i : ℕ) + 1 < m) (hxi : x ∈ D.seg i) :
    x ∈ (D.sub W hW hω hm hmn ht).seg ⟨i, by omega⟩ := by
  obtain ⟨hxω, hxf⟩ := hxi
  refine ⟨hxω, ?_⟩
  have hti : D.t (Fin.castLE hmn ⟨i, by omega⟩) = D.t i := congrArg D.t (Fin.ext rfl)
  show (D.Γ.restrict (D.subData W hW)).OnFace (D.t (Fin.castLE hmn ⟨i, by omega⟩)) D.ω x
  rw [hti]
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData W hW) h0 hxf
  have hiW : D.t i ∈ W := (ht i).2 (by omega)
  exact D.Γ.merged_onFace (D.subData W hW) h0 ⟨h0, hiW, hω⟩ PGraph.Merged.base hu hx
    (D.sub_deg W hW hω ht hcon hx hxω)
    (Relation.ReflTransGen.trans (D.sub_reach_ω W hW hω ht hcon hiW)
      (PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx)))
lemma sub_seg_ge (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m)
    (hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < m ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x)
    {x : V} (hx : x ∈ W) (i : Fin n) (hi : m ≤ (i : ℕ) + 1) (hxi : x ∈ D.seg i) :
    x ∈ (D.sub W hW hω hm hmn ht).seg ⟨m - 1, by omega⟩ := by
  have hn : 0 < n := by omega
  obtain ⟨hxω, hxf⟩ := hxi
  refine ⟨hxω, ?_⟩
  show (D.Γ.restrict (D.subData W hW)).OnFace (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) D.ω x
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  have hrot : D.Γ.rot D.ω (D.t i) = D.tN hn (i.val + 1) := by rw [← D.tN_val hn i, D.rot_tN]
  have walk : ∀ d, i.val + 1 + d ≤ n →
      D.Γ.Merged (D.subData W hW) (D.t i) D.ω D.ω (D.tN hn (i.val + 1 + d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero, ← hrot]
      exact PGraph.Merged.step PGraph.Merged.base
    | succ d ih =>
      intro hd
      have hm1 := ih (by omega)
      have hnK : ¬ (D.subData W hW).K D.ω (D.tN hn (i.val + 1 + d)) := by
        rintro ⟨-, -, hW'⟩
        rw [D.tN_of_lt hn (by omega)] at hW'
        have := (ht _).1 hW'
        simp at this
        omega
      have := PGraph.Merged.step (PGraph.Merged.cross hm1 hnK)
      rw [D.rot_tN] at this
      exact this
  have hb : D.tN hn (i.val + 1 + (n - i.val - 1)) = D.t (Fin.castLE hmn ⟨0, hm⟩) := by
    rw [← D.tN_val hn]
    apply D.tN_eq_of_mod
    rw [show i.val + 1 + (n - i.val - 1) = n by omega]
    simp
  have h1 := walk (n - i.val - 1) (by omega)
  rw [hb] at h1
  have hbW : D.t (Fin.castLE hmn ⟨0, hm⟩) ∈ W := (ht _).2 (by simpa using hm)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData W hW) h0 hxf
  have hface := D.Γ.merged_onFace (D.subData W hW) h0 ⟨D.t_adj _, hω, hbW⟩ h1 hu hx
    (D.sub_deg W hW hω ht hcon hx hxω)
    (PGraph.reachIn_symm _ (D.sub_reach_ω W hW hω ht hcon hx))
  have hrotm : (D.Γ.restrict (D.subData W hW)).rot D.ω (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) =
      D.t (Fin.castLE hmn ⟨0, hm⟩) := by
    have h := (D.sub W hW hω hm hmn ht).t_rot ⟨m - 1, by omega⟩
    have hf : finRotate m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
      apply Fin.ext
      rw [val_finRotate_dt]
      show (m - 1 + 1) % m = 0
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hf] at h
    exact h
  obtain ⟨k, hk⟩ := hface
  have hd1 : (D.Γ.restrict (D.subData W hW)).DartOnFace
      (D.t (Fin.castLE hmn ⟨m - 1, by omega⟩)) D.ω D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) :=
    ⟨1, by rw [← hrotm]; rfl⟩
  have hd2 : (D.Γ.restrict (D.subData W hW)).DartOnFace D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) x
      ((D.Γ.restrict (D.subData W hW)).dartSeq D.ω (D.t (Fin.castLE hmn ⟨0, hm⟩)) k).2 :=
    ⟨k, Prod.ext hk rfl⟩
  obtain ⟨N, hN⟩ := PGraph.dartOnFace_trans _ hd1 hd2
  exact ⟨N, congrArg Prod.fst hN⟩
public def rotate (k : Fin n) : PDisc V n where
  Γ := D.Γ
  ω := D.ω
  t i := D.t ((finRotate n ^ (k : ℕ)) i)
  ω_mem := D.ω_mem
  t_adj i := D.t_adj _
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h
    exact ⟨(finRotate n ^ (k : ℕ)).symm i, by simp [hi]⟩
  t_inj a b h := by
    have := D.t_inj h
    exact (finRotate n ^ (k : ℕ)).injective this
  t_rot i := by
    show D.Γ.rot D.ω (D.t ((finRotate n ^ (k : ℕ)) i)) = D.t ((finRotate n ^ (k : ℕ)) (finRotate n i))
    rw [D.t_rot]
    congr 1
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
lemma rotate_seg (k i : Fin n) : (D.rotate k).seg i = D.seg ((finRotate n ^ (k : ℕ)) i) := rfl
end PDisc
end GNW
end

-- === MOD 90: GNW.DiscExtendDefs ===
section
open Classical
namespace GNW
public def Pairing.extendLast {m : ℕ} (P : Pairing m) : Pairing (m + 2) where
  π i := if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
    else if (i : ℕ) = m then ⟨m + 1, by omega⟩ else ⟨m, by omega⟩
  invol i := by
    apply Fin.ext
    by_cases h : (i : ℕ) < m
    · have h2 : ((Fin.castLE (by omega) (P.π ⟨i, h⟩) : Fin (m + 2)) : ℕ) < m := by
        simp only [Fin.coe_castLE]; exact (P.π _).isLt
      simp only [h, dif_pos, h2]
      simp only [Fin.coe_castLE, Fin.eta, P.invol]
    · have hi := i.isLt
      by_cases h' : (i : ℕ) = m
      · simp [h']
      · have e : (i : ℕ) = m + 1 := by omega
        simp [e]
lemma Pairing.extendLast_lt {m : ℕ} (P : Pairing m) (i : Fin m) :
    P.extendLast.π (Fin.castLE (by omega) i) = Fin.castLE (by omega) (P.π i) := by
  apply Fin.ext
  simp [Pairing.extendLast, i.isLt]
lemma Pairing.extendLast_m {m : ℕ} (P : Pairing m) :
    P.extendLast.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  apply Fin.ext
  simp [Pairing.extendLast]
lemma Pairing.extendLast_m1 {m : ℕ} (P : Pairing m) :
    P.extendLast.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by
  apply Fin.ext
  simp [Pairing.extendLast]
public structure ExtData (V : Type*) (m : ℕ) where
  D : PDisc V (m + 2)
  Q : List V
  hm : 1 ≤ m
  hQ : D.Γ.IsPathFT Q (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩)
  hQω : D.ω ∉ Q
  hQt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ Q
  facial : (∀ k < Q.length, D.Γ.faceSeq (D.t ⟨m, by omega⟩) D.ω (k + 2) = Q.reverse.getD k D.ω) ∧
    D.Γ.dartSeq (D.t ⟨m, by omega⟩) D.ω (Q.length + 1) = (D.t ⟨m, by omega⟩, D.ω)
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
public noncomputable def Lset : Finset V :=
  E.D.Γ.verts.filter fun x => x ≠ E.D.ω ∧ x ∉ E.Q ∧
    ∃ i : Fin (m + 2), (i : ℕ) < m ∧ E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x
public noncomputable def W : Finset V := insert E.D.ω E.Lset
lemma W_sub : E.W ⊆ E.D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact E.D.ω_mem
  · exact (Finset.mem_filter.1 hx).1
lemma ω_mem_W : E.D.ω ∈ E.W := Finset.mem_insert_self _ _
lemma t_mem_W (i : Fin (m + 2)) : E.D.t i ∈ E.W ↔ (i : ℕ) < m := by
  have hne : E.D.t i ≠ E.D.ω := fun h => E.D.Γ.adj_ne (E.D.t_adj i) h.symm
  constructor
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd h hne
    · have hQ := (Finset.mem_filter.1 h).2.2.1
      by_contra hlt
      have hi := i.isLt
      rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
      · have : i = ⟨m, by omega⟩ := Fin.ext e
        rw [this] at hQ
        exact hQ (E.hQ.first_mem)
      · have : i = ⟨m + 1, by omega⟩ := Fin.ext e
        rw [this] at hQ
        exact hQ (E.hQ.last_mem)
  · intro h
    refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨E.D.Γ.adj_mem' (E.D.t_adj i), hne,
      E.hQt i h, i, h, Relation.ReflTransGen.refl⟩)
public noncomputable def old : PDisc V m :=
  E.D.sub E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
public def qi (k : ℕ) : V := E.Q.getD k E.D.ω
public def prev (k : ℕ) : V := if k = 0 then E.D.ω else E.qi (k - 1)
public def AttEdge (k : ℕ) (w : V) : Prop := k < E.Q.length ∧ w ∈ E.Lset ∧ E.D.Γ.adj (E.qi k) w
public noncomputable def aIdx (k : ℕ) (w : V) : ℕ :=
  if h : ∃ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w then Nat.find h else 0
public def AttLt (k : ℕ) (w : V) (k' : ℕ) (w' : V) : Prop :=
  k < k' ∨ (k = k' ∧ E.aIdx k w < E.aIdx k' w')
public def First (k0 k : ℕ) (w : V) : Prop :=
  E.AttEdge k w ∧ k0 ≤ k ∧ ∀ k' w', E.AttEdge k' w' → k0 ≤ k' → ¬ E.AttLt k' w' k w
public def Last (k : ℕ) (w : V) : Prop :=
  E.AttEdge k w ∧ ∀ k' w', E.AttEdge k' w' → ¬ E.AttLt k w k' w'
variable {π' : Pairing m} (P' : E.old.Linkage π')
public noncomputable def anchors (w : V) : Finset V :=
  if w ∈ P'.sel then {w} else E.old.Γ.att P'.S w
public def SameGroup (w w' : V) : Prop :=
  (∃ r, E.anchors P' w = {r} ∧ E.anchors P' w' = {r}) ∨
  (w ∉ P'.sel ∧ w' ∉ P'.sel ∧ 2 ≤ (E.anchors P' w).card ∧
    E.old.Γ.comp P'.S w = E.old.Γ.comp P'.S w')
public def TwoAnchor (w : V) : Prop := w ∉ P'.sel ∧ 2 ≤ (E.old.Γ.att P'.S w).card
public def StrictIn (w : V) (k0 : ℕ) : Prop :=
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ k < k0) ∧
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ k0 < k)
public def KeepOK (k0 : ℕ) : Prop :=
  ∀ k w, E.AttEdge k w → E.TwoAnchor P' w → ¬ E.StrictIn P' w k0
public def StartOK : Prop :=
  E.D.Γ.ConnOn (E.Lset : Set V) ∧ ∀ k w, E.First 0 k w → ¬ E.TwoAnchor P' w
public def EndOK : Prop :=
  E.D.Γ.ConnOn (E.Lset : Set V) ∧ ∀ k w, E.Last k w → ¬ E.TwoAnchor P' w
end ExtData
end GNW
end

-- === MOD 91: GNW.DiscExtendBasic ===
section
open Classical
namespace GNW
private lemma ite_eq_left_of_eq_true {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : c = True) :
    (if c then a else b) = a := if_pos (of_eq_true h)
private lemma ite_eq_right_of_eq_false {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : c = False) :
    (if c then a else b) = b := if_neg (of_eq_false h)
namespace ExtRot
variable {V : Type*} (G : PGraph V)
public noncomputable def deg (v b : V) : ℕ :=
  if h : ∃ d, 0 < d ∧ (G.rot v)^[d] b = b then Nat.find h else 0
public noncomputable def idx (v b y : V) : ℕ :=
  if h : ∃ j, (G.rot v)^[j] b = y then Nat.find h else 0
variable {G}
lemma er_deg_eq {v b : V} (hb : G.adj v b) : deg G v b = Nat.find (G.rot_period hb) := by
  unfold deg
  split_ifs with h
  · rfl
  · exact absurd (G.rot_period hb) h
lemma er_deg_le {v b : V} (hb : G.adj v b) {d : ℕ} (hd0 : 0 < d) (hd : (G.rot v)^[d] b = b) :
    deg G v b ≤ d := by
  rw [er_deg_eq hb]; exact Nat.find_min' _ ⟨hd0, hd⟩
lemma er_deg_min {v b : V} (hb : G.adj v b) {d : ℕ} (hd0 : 0 < d) (hd : d < deg G v b) :
    (G.rot v)^[d] b ≠ b := by
  rw [er_deg_eq hb] at hd
  exact fun h => Nat.find_min (G.rot_period hb) hd ⟨hd0, h⟩
lemma er_idx_eq {v b y : V} (h : ∃ j, (G.rot v)^[j] b = y) : idx G v b y = Nat.find h := by
  unfold idx
  split_ifs
  rfl
lemma er_idx_le {v b y : V} {j : ℕ} (h : (G.rot v)^[j] b = y) : idx G v b y ≤ j := by
  rw [er_idx_eq ⟨j, h⟩]; exact Nat.find_min' _ h
lemma deg_pos {v b : V} (hb : G.adj v b) : 0 < deg G v b := by
  rw [er_deg_eq hb]; exact (Nat.find_spec (G.rot_period hb)).1
lemma iterate_deg {v b : V} (hb : G.adj v b) : (G.rot v)^[deg G v b] b = b := by
  rw [er_deg_eq hb]; exact (Nat.find_spec (G.rot_period hb)).2
lemma iterate_add_deg {v b : V} (hb : G.adj v b) (j : ℕ) :
    (G.rot v)^[j + deg G v b] b = (G.rot v)^[j] b := by
  rw [Function.iterate_add_apply, iterate_deg hb]
lemma idx_spec {v b y : V} (hb : G.adj v b) (hy : G.adj v y) : (G.rot v)^[idx G v b y] b = y := by
  rw [er_idx_eq (G.rot_orbit hb hy)]; exact Nat.find_spec (G.rot_orbit hb hy)
lemma idx_lt {v b y : V} (hb : G.adj v b) (hy : G.adj v y) : idx G v b y < deg G v b := by
  by_contra hge'
  have hge : deg G v b ≤ idx G v b y := Nat.le_of_not_lt hge'
  have h1 := idx_spec hb hy
  have h2 : (G.rot v)^[idx G v b y - deg G v b] b = y := by
    rw [← iterate_add_deg hb, Nat.sub_add_cancel hge]; exact h1
  have h3 := er_idx_le h2
  have h4 := deg_pos hb
  omega
lemma idx_iterate {v b : V} (hb : G.adj v b) {j : ℕ} (hj : j < deg G v b) :
    idx G v b ((G.rot v)^[j] b) = j := by
  have hle : idx G v b ((G.rot v)^[j] b) ≤ j := er_idx_le rfl
  have hs := idx_spec hb (G.rot_iterate_adj hb j)
  by_contra hne
  have hlt : idx G v b ((G.rot v)^[j] b) < j := lt_of_le_of_ne hle hne
  have h1 : (G.rot v)^[idx G v b ((G.rot v)^[j] b)]
      ((G.rot v)^[j - idx G v b ((G.rot v)^[j] b)] b) =
      (G.rot v)^[idx G v b ((G.rot v)^[j] b)] b := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]; exact hs.symm
  have h2 := G.rot_iterate_inj (G.rot_iterate_adj hb _) hb _ h1
  exact er_deg_min hb (by omega) (by omega) h2
lemma idx_inj {v b y y' : V} (hb : G.adj v b) (hy : G.adj v y) (hy' : G.adj v y')
    (h : idx G v b y = idx G v b y') : y = y' := by
  calc y = (G.rot v)^[idx G v b y] b := (idx_spec hb hy).symm
    _ = (G.rot v)^[idx G v b y'] b := by rw [h]
    _ = y' := idx_spec hb hy'
lemma idx_self {v b : V} : idx G v b b = 0 :=
  Nat.le_zero.1 (er_idx_le (j := 0) rfl)
lemma idx_rot {v b y : V} (hb : G.adj v b) (hy : G.adj v y) (h : idx G v b y + 1 < deg G v b) :
    idx G v b (G.rot v y) = idx G v b y + 1 := by
  have hs : G.rot v y = (G.rot v)^[idx G v b y + 1] b := by
    rw [Function.iterate_succ_apply', idx_spec hb hy]
  rw [hs, idx_iterate hb h]
lemma rot_eq_iff {v b y : V} (hb : G.adj v b) (hy : G.adj v y) :
    G.rot v y = b ↔ idx G v b y + 1 = deg G v b := by
  have hs : G.rot v y = (G.rot v)^[idx G v b y + 1] b := by
    rw [Function.iterate_succ_apply', idx_spec hb hy]
  have hlt := idx_lt hb hy
  constructor
  · intro h
    have := er_deg_le hb (Nat.succ_pos _) (by rw [← hs]; exact h)
    omega
  · intro h
    rw [hs, h, iterate_deg hb]
lemma er_iter_x {v b x : V} (hb : G.adj v b) (hx : G.adj v x) (j : ℕ) :
    (G.rot v)^[j] x = (G.rot v)^[j + idx G v b x] b := by
  rw [Function.iterate_add_apply, idx_spec hb hx]
lemma inArc_of_idx {v b x y w : V} (hb : G.adj v b) (hx : G.adj v x) (hy : G.adj v y)
    (hw : G.adj v w) (h1 : idx G v b x < idx G v b w) (h2 : idx G v b w < idx G v b y) :
    G.InArc v x y w := by
  have hlt := idx_lt hb hy
  refine ⟨idx G v b w - idx G v b x, by omega, ?_, ?_⟩
  · rw [er_iter_x hb hx, Nat.sub_add_cancel h1.le, idx_spec hb hw]
  · intro j' hj' he
    rw [er_iter_x hb hx] at he
    have := idx_iterate hb (j := j' + idx G v b x) (by omega)
    rw [he] at this
    omega
lemma inArc_of_idx_wrap {v b x y w : V} (hb : G.adj v b) (hx : G.adj v x) (hy : G.adj v y)
    (hw : G.adj v w) (hyx : idx G v b y < idx G v b x)
    (h : idx G v b x < idx G v b w ∨ idx G v b w < idx G v b y) : G.InArc v x y w := by
  have hxl := idx_lt hb hx
  have hwl := idx_lt hb hw
  have hyl := idx_lt hb hy
  rcases h with h | h
  · refine ⟨idx G v b w - idx G v b x, by omega, ?_, ?_⟩
    · rw [er_iter_x hb hx, Nat.sub_add_cancel h.le, idx_spec hb hw]
    · intro j' hj' he
      rw [er_iter_x hb hx] at he
      have := idx_iterate hb (j := j' + idx G v b x) (by omega)
      rw [he] at this
      omega
  · refine ⟨deg G v b - idx G v b x + idx G v b w, by omega, ?_, ?_⟩
    · rw [er_iter_x hb hx, show deg G v b - idx G v b x + idx G v b w + idx G v b x
          = idx G v b w + deg G v b by omega, iterate_add_deg hb, idx_spec hb hw]
    · intro j' hj' he
      rw [er_iter_x hb hx] at he
      by_cases hc : j' + idx G v b x < deg G v b
      · have := idx_iterate hb hc
        rw [he] at this
        omega
      · have hk : j' + idx G v b x = (j' + idx G v b x - deg G v b) + deg G v b := by omega
        rw [hk, iterate_add_deg hb] at he
        have := idx_iterate hb (j := j' + idx G v b x - deg G v b) (by omega)
        rw [he] at this
        omega
lemma merged_trans (SD : G.SubData) {a b c d e f : V} (h1 : G.Merged SD a b c d)
    (h2 : G.Merged SD c d e f) : G.Merged SD a b e f := by
  induction h2 with
  | base => exact h1
  | step _ ih => exact PGraph.Merged.step ih
  | cross _ hK ih => exact PGraph.Merged.cross ih hK
lemma merged_around (SD : G.SubData) {u0 v0 x y : V} (h0 : G.adj u0 v0) (hx : x ∉ SD.W)
    (h : G.Merged SD u0 v0 y x) {z : V} (hz : G.adj x z) :
    G.Merged SD u0 v0 x z ∧ G.Merged SD u0 v0 z x := by
  have hyx : G.adj y x := G.merged_adj SD h0 h
  have hnK : ∀ w, ¬ SD.K x w := fun w hK => hx (SD.K_mem hK)
  have key : ∀ n, G.Merged SD u0 v0 ((G.rot x)^[n] y) x := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact PGraph.Merged.cross (PGraph.Merged.step ih) (hnK _)
  obtain ⟨n, hn⟩ := G.rot_orbit (G.adj_symm hyx) hz
  have hzx : G.Merged SD u0 v0 z x := by rw [← hn]; exact key n
  exact ⟨PGraph.Merged.cross hzx (fun hK => hnK z (SD.K_symm hK)), hzx⟩
lemma merged_along (SD : G.SubData) {u0 v0 y p r : V} {l : List V} (h0 : G.adj u0 v0)
    (hl : G.IsPathFT l p r)
    (hdel : ∀ x ∈ l, x ≠ r → x ∉ SD.W) (hp : G.Merged SD u0 v0 y p) (hpr : p ≠ r) :
    ∃ x, x ∉ SD.W ∧ G.adj x r ∧ G.Merged SD u0 v0 x r := by
  induction l generalizing y p with
  | nil => exact absurd hl.2.1 (by simp)
  | cons a t ih =>
    have ha : a = p := by simpa using hl.2.1
    rw [ha] at hl hdel
    cases t with
    | nil => exact (hpr (by simpa using hl.2.2)).elim
    | cons q t' =>
      have hpq : G.adj p q := (List.isChain_cons_cons.1 hl.1.isChain).1
      have hpW : p ∉ SD.W := hdel p (by simp) hpr
      have hm := (merged_around SD h0 hpW hp hpq).1
      by_cases hqr : q = r
      · rw [← hqr]; exact ⟨p, hpW, hpq, hm⟩
      · have hl' : G.IsPathFT (q :: t') q r := by
          refine ⟨hl.1.subseg (List.suffix_cons _ _).isInfix (by simp), rfl, ?_⟩
          have := hl.2.2
          rwa [List.getLast?_cons_cons] at this
        exact ih hl' (fun x hx hxr => hdel x (List.mem_cons_of_mem _ hx) hxr) hm hqr
end ExtRot
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
public def nxt (k : ℕ) : V := if k + 1 < E.Q.length then E.qi (k + 1) else E.D.ω
public def IsX (x : V) : Prop := x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ E.Q ∧ x ∉ E.Lset
public def qseg (k1 k3 : ℕ) : List V := (List.range (k3 + 1 - k1)).map fun i => E.qi (k3 - i)
lemma Q_nodup : E.Q.Nodup := E.hQ.1.2.2.1
lemma two_le_length : 2 ≤ E.Q.length := by
  have hne : E.D.t ⟨m, by omega⟩ ≠ E.D.t ⟨m + 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val (E.D.t_inj h)
    simp at this
  exact E.hQ.two_le_length hne
lemma qi_eq_getElem {k : ℕ} (hk : k < E.Q.length) : E.qi k = E.Q[k] :=
  List.getD_eq_getElem E.Q E.D.ω hk
lemma qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  rw [E.qi_eq_getElem hk]; exact List.getElem_mem hk
lemma qi_inj {j k : ℕ} (hj : j < E.Q.length) (hk : k < E.Q.length) (h : E.qi j = E.qi k) :
    j = k := by
  rw [E.qi_eq_getElem hj, E.qi_eq_getElem hk] at h
  exact (E.Q_nodup.getElem_inj_iff).1 h
lemma mem_Q {x : V} : x ∈ E.Q ↔ ∃ k < E.Q.length, E.qi k = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, E.qi_eq_getElem hk⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, (E.qi_eq_getElem hk).symm⟩
lemma qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl
lemma qi_last : E.qi (E.Q.length - 1) = E.D.t ⟨m + 1, by omega⟩ := by
  have h := E.hQ.2.2
  rw [List.getLast?_eq_getElem?] at h
  unfold qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl
lemma qi_adj {k : ℕ} (hk : k + 1 < E.Q.length) : E.D.Γ.adj (E.qi k) (E.qi (k + 1)) := by
  rw [E.qi_eq_getElem (by omega), E.qi_eq_getElem hk]
  exact List.isChain_iff_getElem.mp E.hQ.1.2.1 k hk
lemma qi_verts {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.D.Γ.verts :=
  E.hQ.mem_verts (E.qi_mem hk)
lemma qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ E.qi_mem hk)
lemma adj_prev {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.adj (E.qi k) (E.prev k) := by
  unfold prev
  split_ifs with h
  · subst h; rw [E.qi_zero]; exact E.D.Γ.adj_symm (E.D.t_adj _)
  · have := E.qi_adj (k := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    exact E.D.Γ.adj_symm this
lemma adj_nxt {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.adj (E.qi k) (E.nxt k) := by
  unfold nxt
  split_ifs with h
  · exact E.qi_adj h
  · have hk' : k = E.Q.length - 1 := by omega
    rw [hk', E.qi_last]; exact E.D.Γ.adj_symm (E.D.t_adj _)
lemma bx_faceSeq_qi {j : ℕ} (hj : j < E.Q.length) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1 - j) = E.qi j := by
  have h := E.facial.1 (E.Q.length - 1 - j) (by omega)
  rw [show E.Q.length - 1 - j + 2 = E.Q.length + 1 - j by omega,
    List.getD_reverse (l := E.Q) (E.Q.length - 1 - j) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - j) = j by omega] at h
  exact h
lemma bx_faceSeq_L2 :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 2) = E.D.ω := by
  show (E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1)).2 = E.D.ω
  rw [E.facial.2]
lemma rot_nxt {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.rot (E.qi k) (E.nxt k) = E.prev k := by
  have key : E.D.Γ.rot (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1))
      (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k)) =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) := rfl
  have h1 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1) = E.qi k := by
    rw [show E.Q.length - k + 1 = E.Q.length + 1 - k by omega]; exact E.bx_faceSeq_qi hk
  have h2 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k) = E.nxt k := by
    unfold nxt
    split_ifs with h
    · rw [show E.Q.length - k = E.Q.length + 1 - (k + 1) by omega]; exact E.bx_faceSeq_qi h
    · rw [show E.Q.length - k = 1 by omega]; rfl
  have h3 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) = E.prev k := by
    unfold prev
    split_ifs with h
    · subst h; rw [Nat.sub_zero]; exact E.bx_faceSeq_L2
    · rw [show E.Q.length - k + 2 = E.Q.length + 1 - (k - 1) by omega]
      exact E.bx_faceSeq_qi (by omega)
  rw [h1, h2, h3] at key
  exact key
public def _milestoneProp_3 : Prop := ∀ {V : Type} {m : ℕ} (E : ExtData V m) {k : ℕ} (hk : k < E.Q.length), E.prev k ≠ E.nxt k
lemma bx_qi_or (j : ℕ) : E.qi j ∈ E.Q ∨ E.qi j = E.D.ω := by
  by_cases h : j < E.Q.length
  · exact Or.inl (E.qi_mem h)
  · right; unfold qi; exact List.getD_eq_default _ _ (by omega)
lemma bx_not_mem_Lset {x : V} (h : x ∈ E.Q ∨ x = E.D.ω) : x ∉ E.Lset := by
  intro hx
  rcases h with h | h
  · exact (Finset.mem_filter.1 hx).2.2.1 h
  · exact (Finset.mem_filter.1 hx).2.1 h
lemma prev_not_mem_Lset (k : ℕ) : E.prev k ∉ E.Lset := by
  unfold prev
  split_ifs
  · exact E.bx_not_mem_Lset (Or.inr rfl)
  · exact E.bx_not_mem_Lset (E.bx_qi_or _)
lemma nxt_not_mem_Lset (k : ℕ) : E.nxt k ∉ E.Lset := by
  unfold nxt
  split_ifs
  · exact E.bx_not_mem_Lset (E.bx_qi_or _)
  · exact E.bx_not_mem_Lset (Or.inr rfl)
lemma dartSeq_Q {k : ℕ} (hk : k < E.Q.length) {i : ℕ} (hi : i ≤ k) :
    E.D.Γ.dartSeq (E.qi k) (E.prev k) i = (E.qi (k - i), E.prev (k - i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (by omega)
    show ((E.D.Γ.dartSeq (E.qi k) (E.prev k) i).2,
      E.D.Γ.rot (E.D.Γ.dartSeq (E.qi k) (E.prev k) i).2 (E.D.Γ.dartSeq (E.qi k) (E.prev k) i).1) = _
    rw [ih]
    have hp : E.prev (k - i) = E.qi (k - (i + 1)) := by
      unfold prev; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.sub_sub]
    have hn : E.nxt (k - (i + 1)) = E.qi (k - i) := by
      unfold nxt; rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; congr 1; omega
    dsimp only
    rw [hp, ← hn, E.rot_nxt (by omega)]
lemma bx_faceSeq_add (n : ℕ) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1 + n) =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω n := by
  unfold PGraph.faceSeq
  rw [PGraph.dartSeq_shift, E.facial.2]
lemma bx_faceSeq_mod (n : ℕ) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω n =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (n % (E.Q.length + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < E.Q.length + 1
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨d, rfl⟩ : ∃ d, n = E.Q.length + 1 + d := ⟨n - (E.Q.length + 1), by omega⟩
      rw [E.bx_faceSeq_add, Nat.add_mod_left, ih d (by omega)]
lemma mem_seg_m {x : V} : x ∈ E.D.seg ⟨m, by omega⟩ ↔ x ∈ E.Q := by
  constructor
  · rintro ⟨hxω, n, hn⟩
    rw [E.bx_faceSeq_mod] at hn
    have hr := Nat.mod_lt n (show 0 < E.Q.length + 1 by omega)
    have hL := E.two_le_length
    rcases (show n % (E.Q.length + 1) = 0 ∨ n % (E.Q.length + 1) = 1 ∨
        2 ≤ n % (E.Q.length + 1) by omega) with h | h | h
    · rw [h] at hn; rw [← hn]; exact E.hQ.first_mem
    · rw [h] at hn; exact absurd hn.symm hxω
    · obtain ⟨k, hk⟩ : ∃ k, n % (E.Q.length + 1) = k + 2 := ⟨n % (E.Q.length + 1) - 2, by omega⟩
      rw [hk, E.facial.1 k (by omega)] at hn
      rw [← hn, List.getD_eq_getElem E.Q.reverse E.D.ω (n := k) (by simp; omega)]
      exact List.mem_reverse.1 (List.getElem_mem _)
  · intro hx
    refine ⟨fun h => E.hQω (h ▸ hx), ?_⟩
    obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hx
    exact ⟨_, E.bx_faceSeq_qi hj⟩
lemma adj_ω_iff {x : V} : E.D.Γ.adj E.D.ω x ↔ ∃ i, E.D.t i = x :=
  ⟨E.D.t_all x, fun ⟨i, hi⟩ => hi ▸ E.D.t_adj i⟩
lemma t_lt_mem_Lset {i : Fin (m + 2)} (hi : (i : ℕ) < m) : E.D.t i ∈ E.Lset := by
  rcases Finset.mem_insert.1 ((E.t_mem_W i).2 hi) with h | h
  · exact absurd h (fun h => E.D.Γ.adj_ne (E.D.t_adj i) h.symm)
  · exact h
lemma Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (Finset.mem_filter.1 hx).1
lemma Lset_ne_ω {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (Finset.mem_filter.1 hx).2.1
lemma Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (Finset.mem_filter.1 hx).2.2.1
lemma Lset_adj {x y : V} (hx : x ∈ E.Lset) (h : E.D.Γ.adj x y) :
    y ∈ E.Lset ∨ y ∈ E.Q ∨ y = E.D.ω := by
  by_cases hyω : y = E.D.ω
  · exact Or.inr (Or.inr hyω)
  by_cases hyQ : y ∈ E.Q
  · exact Or.inr (Or.inl hyQ)
  left
  obtain ⟨hxv, hxω, hxQ, i, hi, hr⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨E.D.Γ.adj_mem' h, hyω, hyQ, i, hi, ?_⟩
  exact Relation.ReflTransGen.tail hr ⟨h, ⟨hxv, hxω, hxQ⟩, ⟨E.D.Γ.adj_mem' h, hyω, hyQ⟩⟩
lemma bx_t_mem_Lset_or_Q (i : Fin (m + 2)) : E.D.t i ∈ E.Lset ∨ E.D.t i ∈ E.Q := by
  by_cases him : (i : ℕ) < m
  · exact Or.inl (E.t_lt_mem_Lset him)
  · right
    rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
    · rw [show i = ⟨m, by omega⟩ from Fin.ext e]; exact E.hQ.first_mem
    · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext e]; exact E.hQ.last_mem
lemma IsX_adj {x y : V} (hx : E.IsX x) (h : E.D.Γ.adj x y) : E.IsX y ∨ y ∈ E.Q := by
  obtain ⟨hxv, hxω, hxQ, hxL⟩ := hx
  by_cases hyQ : y ∈ E.Q
  · exact Or.inr hyQ
  left
  refine ⟨E.D.Γ.adj_mem' h, ?_, hyQ, ?_⟩
  · rintro rfl
    obtain ⟨i, hi⟩ := E.D.t_all x (E.D.Γ.adj_symm h)
    rcases E.bx_t_mem_Lset_or_Q i with h' | h'
    · exact hxL (hi ▸ h')
    · exact hxQ (hi ▸ h')
  · intro hyL
    rcases E.Lset_adj hyL (E.D.Γ.adj_symm h) with h' | h' | h'
    · exact hxL h'
    · exact hxQ h'
    · exact hxω h'
lemma vert_cases {x : V} (hx : x ∈ E.D.Γ.verts) :
    x = E.D.ω ∨ x ∈ E.Q ∨ x ∈ E.Lset ∨ E.IsX x := by
  by_cases h1 : x = E.D.ω
  · exact Or.inl h1
  by_cases h2 : x ∈ E.Q
  · exact Or.inr (Or.inl h2)
  by_cases h3 : x ∈ E.Lset
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr ⟨hx, h1, h2, h3⟩))
lemma mem_qseg {k1 k3 : ℕ} {x : V} : x ∈ E.qseg k1 k3 ↔ ∃ j, k1 ≤ j ∧ j ≤ k3 ∧ E.qi j = x := by
  unfold qseg
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨k3 - i, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨k3 - j, by omega, by congr 1; omega⟩
lemma old_adj {u v : V} : E.old.Γ.adj u v ↔ E.D.Γ.adj u v ∧ u ∈ E.W ∧ v ∈ E.W := Iff.rfl
lemma old_verts : E.old.Γ.verts = E.W := rfl
lemma old_ω : E.old.ω = E.D.ω := rfl
lemma old_t (i : Fin m) : E.old.t i = E.D.t (Fin.castLE (by omega) i) := rfl
lemma old_reachIn {A : Set V} (hA : A ⊆ ↑E.W) {x y : V} :
    E.old.Γ.ReachIn A x y ↔ E.D.Γ.ReachIn A x y := by
  constructor
  · intro h
    exact E.D.Γ.reachIn_of_restrict (E.D.subData E.W E.W_sub) h
  · intro h
    unfold PGraph.ReachIn at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.tail ih ⟨⟨hbc.1, hA hbc.2.1, hA hbc.2.2⟩, hbc.2.1, hbc.2.2⟩
lemma bx_Lset_reach {x : V} (hx : x ∈ E.Lset) :
    ∃ i : Fin (m + 2), (i : ℕ) < m ∧ E.D.Γ.ReachIn (E.Lset : Set V) (E.D.t i) x := by
  obtain ⟨-, -, -, i, hi, hr⟩ := Finset.mem_filter.1 hx
  refine ⟨i, hi, ?_⟩
  have hr' : Relation.ReflTransGen
      (E.D.Γ.adjIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}) (E.D.t i) x := hr
  clear hr hx
  unfold PGraph.ReachIn
  induction hr' with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    refine Relation.ReflTransGen.tail ih ⟨hbc.1, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.1.1, hbc.2.1.2.1, hbc.2.1.2.2, i, hi, hb⟩
    · exact Finset.mem_filter.2 ⟨hbc.2.2.1, hbc.2.2.2.1, hbc.2.2.2.2, i, hi,
        Relation.ReflTransGen.tail hb hbc⟩
lemma bx_hcon : ∀ x ∈ E.W, x ≠ E.D.ω → ∃ i : Fin (m + 2), (i : ℕ) < m ∧
      E.D.Γ.ReachIn {z | z ∈ E.W ∧ z ≠ E.D.ω} (E.D.t i) x := by
  intro x hx hxω
  have hxL : x ∈ E.Lset := by
    rcases Finset.mem_insert.1 hx with h | h
    · exact absurd h hxω
    · exact h
  obtain ⟨i, hi, hr⟩ := E.bx_Lset_reach hxL
  have hsub : (E.Lset : Set V) ⊆ {z | z ∈ E.W ∧ z ≠ E.D.ω} := fun z hz =>
    show z ∈ E.W ∧ z ≠ E.D.ω from ⟨Finset.mem_insert_of_mem hz, (Finset.mem_filter.1 hz).2.1⟩
  exact ⟨i, hi, E.D.Γ.reachIn_mono hsub hr⟩
lemma bx_rot_ω_tm1 :
    E.D.Γ.rot E.D.ω (E.D.t ⟨m - 1, by omega⟩) = E.D.t ⟨m, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  have hm := E.hm
  rw [← E.D.tN_of_lt hn (j := m - 1) (by omega), E.D.rot_tN hn,
    E.D.tN_of_lt hn (j := m - 1 + 1) (by omega)]
  congr 1
  apply Fin.ext
  show m - 1 + 1 = m
  omega
lemma bx_merged_Q (k : ℕ) (hk : k < E.Q.length) {z : V} (hz : E.D.Γ.adj (E.qi k) z) :
    E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, by omega⟩) E.D.ω (E.qi k) z := by
  have hm1 : m - 1 < m + 2 := by omega
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, hm1⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hQW : ∀ j < E.Q.length, E.qi j ∉ (E.D.subData E.W E.W_sub).W := by
    intro j hj h
    rcases Finset.mem_insert.1 h with h | h
    · exact E.qi_ne_ω hj h
    · exact (Finset.mem_filter.1 h).2.2.1 (E.qi_mem hj)
  have hstart : E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, hm1⟩) E.D.ω
      E.D.ω (E.qi 0) := by
    have h := PGraph.Merged.step (PGraph.Merged.base (P := E.D.Γ) (D := E.D.subData E.W E.W_sub)
      (u0 := E.D.t ⟨m - 1, hm1⟩) (v0 := E.D.ω))
    rw [E.bx_rot_ω_tm1, ← E.qi_zero] at h
    exact h
  induction k generalizing z with
  | zero => exact (ExtRot.merged_around _ h0 (hQW 0 hk) hstart hz).1
  | succ k ih =>
    have h1 := ih (by omega) (E.qi_adj hk)
    exact (ExtRot.merged_around _ h0 (hQW _ hk) h1 hz).1
lemma mem_old_seg_of_adj {w : V} (hw : w ∈ E.Lset) {k : ℕ} (hk : k < E.Q.length)
    (hadj : E.D.Γ.adj (E.qi k) w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, by omega⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hwW : w ∈ E.W := Finset.mem_insert_of_mem hw
  have hwω : w ≠ E.D.ω := (Finset.mem_filter.1 hw).2.1
  have htW : E.D.t ⟨m - 1, by omega⟩ ∈ E.W := (E.t_mem_W _).2 (by show m - 1 < m; omega)
  refine ⟨hwω, ?_⟩
  show (E.D.Γ.restrict (E.D.subData E.W E.W_sub)).OnFace (E.D.t ⟨m - 1, by omega⟩) E.D.ω w
  exact E.D.Γ.merged_onFace (E.D.subData E.W E.W_sub) h0 ⟨h0, htW, E.ω_mem_W⟩
    PGraph.Merged.base (E.bx_merged_Q k hk hadj) hwW
    (E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.bx_hcon hwW hwω)
    (PGraph.reachIn_trans _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.bx_hcon htW)
      (PGraph.reachIn_symm _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.bx_hcon hwW)))
lemma mem_old_seg_of_seg {x : V} (hx : x ∈ E.Lset)
    (hs : x ∈ E.D.seg ⟨m - 1, by have := E.hm; omega⟩) :
    x ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  exact E.D.sub_seg_ge E.W E.W_sub E.ω_mem_W (by omega) (by omega) E.t_mem_W E.bx_hcon
    (Finset.mem_insert_of_mem hx) ⟨m - 1, by omega⟩ (by show m ≤ m - 1 + 1; omega) hs
lemma mem_old_seg_of_seg' {x : V} (hx : x ∈ E.Lset) (hs : x ∈ E.D.seg ⟨m + 1, by omega⟩) :
    x ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  exact E.D.sub_seg_ge E.W E.W_sub E.ω_mem_W (by omega) (by omega) E.t_mem_W E.bx_hcon
    (Finset.mem_insert_of_mem hx) ⟨m + 1, by omega⟩ (by show m ≤ m + 1 + 1; omega) hs
variable {π' : Pairing m} (P' : E.old.Linkage π')
lemma S_eq : P'.S = insert E.D.ω P'.sel := rfl
lemma mem_sel {x : V} : x ∈ P'.sel ↔ ∃ i, x ∈ P'.path i := by
  unfold PDisc.Linkage.sel
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
lemma sel_sub_Lset : P'.sel ⊆ E.Lset := by
  intro x hx
  obtain ⟨i, hi⟩ := (E.mem_sel P').1 hx
  have hW : x ∈ E.W := (P'.isPath i).mem_verts hi
  rcases Finset.mem_insert.1 hW with h | h
  · subst h; exact absurd hi (P'.avoid i)
  · exact h
lemma ω_not_mem_sel : E.D.ω ∉ P'.sel := by
  intro h
  obtain ⟨i, hi⟩ := (E.mem_sel P').1 h
  exact P'.avoid i hi
lemma path_isPathFT (i : Fin m) :
    E.D.Γ.IsPathFT (P'.path i) (E.D.t (Fin.castLE (by omega) i))
      (E.D.t (Fin.castLE (by omega) (π'.π i))) :=
  PGraph.IsPathFT.of_restrict (D := E.D.subData E.W E.W_sub) (P'.isPath i)
lemma t_mem_sel (i : Fin m) : E.D.t (Fin.castLE (by omega) i) ∈ P'.sel :=
  (E.mem_sel P').2 ⟨i, (P'.isPath i).first_mem⟩
lemma exists_route {r : V} (hr : r ∈ P'.sel) (r' : V) (hrr' : r ≠ r') :
    ∃ (i : Fin m) (l : List V), E.D.Γ.IsPathFT l r (E.D.t (Fin.castLE (by omega) i)) ∧
      (∀ x ∈ l, x ∈ P'.sel) ∧ r' ∉ l := by
  obtain ⟨i, hi⟩ := (E.mem_sel P').1 hr
  have hp := E.path_isPathFT P' i
  obtain ⟨l1, l2, he, h1, h2⟩ := hp.exists_split hi
  have hsel : ∀ x ∈ P'.path i, x ∈ P'.sel := fun x hx => (E.mem_sel P').2 ⟨i, hx⟩
  by_cases hr' : r' ∈ l1 ++ [r]
  · refine ⟨π'.π i, r :: l2, h2, fun x hx => hsel x ?_, ?_⟩
    · rw [he]; exact List.mem_append_right _ hx
    · intro hr2
      have hnd := hp.isPath.nodup
      rw [he] at hnd
      have hr'1 : r' ∈ l1 := by
        rcases List.mem_append.1 hr' with h | h
        · exact h
        · exact absurd (List.mem_singleton.1 h).symm hrr'
      have hr'2 : r' ∈ l2 := by
        rcases List.mem_cons.1 hr2 with h | h
        · exact absurd h.symm hrr'
        · exact h
      have hd := List.disjoint_of_nodup_append hnd
      exact hd hr'1 (List.mem_cons_of_mem _ hr'2)
  · refine ⟨i, (l1 ++ [r]).reverse, h1.reverse, fun x hx => hsel x ?_, ?_⟩
    · rw [he]
      rcases List.mem_append.1 (List.mem_reverse.1 hx) with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (List.mem_cons_self ..)
    · rwa [List.mem_reverse]
public def OComp (w : V) : Set V :=
  {z | z ∈ E.Lset ∧ z ∉ P'.sel ∧ E.D.Γ.ReachIn {x | x ∈ E.Lset ∧ x ∉ P'.sel} w z}
lemma bx_W_sdiff_S {z : V} : z ∈ E.W \ P'.S ↔ z ∈ E.Lset ∧ z ∉ P'.sel := by
  rw [E.S_eq P', Finset.mem_sdiff, ExtData.W, Finset.mem_insert, Finset.mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (Or.inl h1) h2
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, fun h => h.elim (fun h => (Finset.mem_filter.1 h1).2.1 h) h2⟩
lemma bx_mem_sel_of_adj_ω {z : V} (hz : z ∈ E.Lset) (h : E.D.Γ.adj z E.D.ω) : z ∈ P'.sel := by
  obtain ⟨i, hi⟩ := E.D.t_all z (E.D.Γ.adj_symm h)
  have him : (i : ℕ) < m := (E.t_mem_W i).1 (by rw [hi]; exact Finset.mem_insert_of_mem hz)
  have := E.t_mem_sel P' ⟨i, him⟩
  rw [show E.D.t (Fin.castLE (by omega) (⟨i, him⟩ : Fin m)) = E.D.t i from rfl, hi] at this
  exact this
lemma mem_old_comp {w z : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) :
    z ∈ E.old.Γ.comp P'.S w ↔ z ∈ E.OComp P' w := by
  have hset : (↑(E.old.Γ.verts \ P'.S) : Set V) = {x | x ∈ E.Lset ∧ x ∉ P'.sel} := by
    ext x
    rw [Finset.mem_coe, E.old_verts, E.bx_W_sdiff_S P']
    rfl
  rw [PGraph.mem_comp, hset,
    E.old_reachIn (A := {x | x ∈ E.Lset ∧ x ∉ P'.sel}) (fun x hx => Finset.mem_insert_of_mem hx.1),
    E.old_verts, E.bx_W_sdiff_S P']
  unfold OComp
  exact and_assoc
lemma mem_old_att {w p : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) :
    p ∈ E.old.Γ.att P'.S w ↔ p ∈ P'.sel ∧ ∃ z ∈ E.OComp P' w, E.D.Γ.adj z p := by
  rw [PGraph.mem_att]
  constructor
  · rintro ⟨hpS, z, hz, hadj⟩
    have hz' := (E.mem_old_comp P' hw hws).1 hz
    have hadj' : E.D.Γ.adj z p := hadj.1
    refine ⟨?_, z, hz', hadj'⟩
    rw [E.S_eq P'] at hpS
    rcases Finset.mem_insert.1 hpS with h | h
    · subst h
      exact absurd (E.bx_mem_sel_of_adj_ω P' hz'.1 hadj') hz'.2.1
    · exact h
  · rintro ⟨hp, z, hz, hadj⟩
    refine ⟨by rw [E.S_eq P']; exact Finset.mem_insert_of_mem hp, z,
      (E.mem_old_comp P' hw hws).2 hz, hadj, ?_, ?_⟩
    · exact Finset.mem_insert_of_mem hz.1
    · exact Finset.mem_insert_of_mem (E.sel_sub_Lset P' hp)
lemma OComp_adj {w z y : V} (hz : z ∈ E.OComp P' w) (h : E.D.Γ.adj z y) :
    y ∈ E.OComp P' w ∨ y ∈ P'.sel ∨ y ∈ E.Q := by
  obtain ⟨hzL, hzs, hr⟩ := hz
  rcases E.Lset_adj hzL h with hy | hy | hy
  · by_cases hys : y ∈ P'.sel
    · exact Or.inr (Or.inl hys)
    · exact Or.inl ⟨hy, hys, Relation.ReflTransGen.tail hr ⟨h, ⟨hzL, hzs⟩, ⟨hy, hys⟩⟩⟩
  · exact Or.inr (Or.inr hy)
  · subst hy; exact absurd (E.bx_mem_sel_of_adj_ω P' hzL h) hzs
lemma OComp_eq {w z : V} (hz : z ∈ E.OComp P' w) : E.OComp P' z = E.OComp P' w := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, PGraph.reachIn_trans _ hz.2.2 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, PGraph.reachIn_trans _ (PGraph.reachIn_symm _ hz.2.2) h3⟩
lemma self_mem_OComp {w : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) : w ∈ E.OComp P' w :=
  ⟨hw, hws, Relation.ReflTransGen.refl⟩
lemma bx_OComp_mem_left {w z : V} (hz : z ∈ E.OComp P' w) : w ∈ E.Lset ∧ w ∉ P'.sel := by
  by_cases h : w = z
  · subst h; exact ⟨hz.1, hz.2.1⟩
  · exact (E.D.Γ.reachIn_mem_left hz.2.2 h).1
lemma anchors_of_sel {w : V} (h : w ∈ P'.sel) : E.anchors P' w = {w} := by
  unfold anchors; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
lemma mem_anchors {w p : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel) :
    p ∈ E.anchors P' w ↔ p ∈ P'.sel ∧ ∃ z ∈ E.OComp P' w, E.D.Γ.adj z p := by
  unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]; exact E.mem_old_att P' hw hws
lemma anchors_sub_sel {w : V} (hw : w ∈ E.Lset) : E.anchors P' w ⊆ P'.sel := by
  intro p hp
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws, Finset.mem_singleton] at hp; exact hp ▸ hws
  · exact ((E.mem_anchors P' hw hws).1 hp).1
lemma anchors_nonempty {w : V} (hw : w ∈ E.Lset) : (E.anchors P' w).Nonempty := by
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws]; exact Finset.singleton_nonempty w
  obtain ⟨i, hi, hr⟩ := E.bx_Lset_reach hw
  have hr' := PGraph.reachIn_symm _ hr
  have key : ∀ y, E.D.Γ.ReachIn (E.Lset : Set V) w y →
      y ∈ E.OComp P' w ∨ ∃ p ∈ P'.sel, ∃ z ∈ E.OComp P' w, E.D.Γ.adj z p := by
    intro y hy
    unfold PGraph.ReachIn at hy
    induction hy with
    | refl => exact Or.inl (E.self_mem_OComp P' hw hws)
    | @tail b c _ hbc ih =>
      rcases ih with hb | hex
      · by_cases hcs : c ∈ P'.sel
        · exact Or.inr ⟨c, hcs, b, hb, hbc.1⟩
        · exact Or.inl ⟨hbc.2.2, hcs,
            Relation.ReflTransGen.tail hb.2.2 ⟨hbc.1, ⟨hb.1, hb.2.1⟩, ⟨hbc.2.2, hcs⟩⟩⟩
      · exact Or.inr hex
  have hti : E.D.t i ∈ P'.sel := E.t_mem_sel P' ⟨i, hi⟩
  rcases key _ hr' with h | ⟨p, hp, z, hz, hadj⟩
  · exact absurd hti h.2.1
  · exact ⟨p, (E.mem_anchors P' hw hws).2 ⟨hp, z, hz, hadj⟩⟩
lemma anchors_eq_of_mem {w z : V} (hz : z ∈ E.OComp P' w) : E.anchors P' z = E.anchors P' w := by
  obtain ⟨hw, hws⟩ := E.bx_OComp_mem_left P' hz
  ext p
  rw [E.mem_anchors P' hz.1 hz.2.1, E.mem_anchors P' hw hws, E.OComp_eq P' hz]
lemma anchors_card_le_two (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {k : ℕ} {w : V}
    (h : E.AttEdge k w) : (E.anchors P' w).card ≤ 2 := by
  obtain ⟨hk, hw, hadj⟩ := h
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws, Finset.card_singleton]; omega
  · unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]
    have hwS : w ∈ E.old.Γ.verts \ P'.S := by
      rw [E.old_verts]; exact (E.bx_W_sdiff_S P').2 ⟨hw, hws⟩
    exact hC w hwS ⟨w, E.old.Γ.mem_comp_self hwS, E.mem_old_seg_of_adj hw hk hadj⟩
lemma anchors_card_le_three (hT : P'.IsTutte) {w : V} (hw : w ∈ E.Lset) :
    (E.anchors P' w).card ≤ 3 := by
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws, Finset.card_singleton]; omega
  · unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]
    exact hT w (by rw [E.old_verts]; exact (E.bx_W_sdiff_S P').2 ⟨hw, hws⟩)
lemma twoAnchor_iff {w : V} (hw : w ∈ E.Lset) :
    E.TwoAnchor P' w ↔ 2 ≤ (E.anchors P' w).card := by
  unfold TwoAnchor anchors
  by_cases hws : w ∈ P'.sel
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hws), Finset.card_singleton]; simp [hws]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hws)]; simp [hws]
lemma bx_mem_Lset_of_nonempty {w : V} (h : (E.anchors P' w).Nonempty) : w ∈ E.Lset := by
  by_cases hws : w ∈ P'.sel
  · exact E.sel_sub_Lset P' hws
  · unfold anchors at h; rw [ite_eq_right_of_eq_false _ _ (eq_false hws)] at h
    obtain ⟨p, hp⟩ := h
    obtain ⟨-, z, hz, -⟩ := (PGraph.mem_att _).1 hp
    have hwv := E.old.Γ.mem_of_mem_comp hz
    rw [E.old_verts] at hwv
    exact ((E.bx_W_sdiff_S P').1 hwv).1
lemma bx_att_eq_of_comp_eq {w w' : V} (h : E.old.Γ.comp P'.S w = E.old.Γ.comp P'.S w') :
    E.old.Γ.att P'.S w = E.old.Γ.att P'.S w' := by
  unfold PGraph.att; rw [h]
lemma bx_eq_singleton {w r : V} (hr : r ∈ E.anchors P' w) (h1 : (E.anchors P' w).card ≤ 1) :
    E.anchors P' w = {r} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun x hx => Finset.card_le_one.1 h1 x hx r hr⟩
lemma sameGroup_refl {w : V} (hw : w ∈ E.Lset) : E.SameGroup P' w w := by
  obtain ⟨r, hr⟩ := E.anchors_nonempty P' hw
  by_cases h1 : (E.anchors P' w).card ≤ 1
  · have := E.bx_eq_singleton P' hr h1
    exact Or.inl ⟨r, this, this⟩
  · right
    have hws : w ∉ P'.sel := fun h => by
      rw [E.anchors_of_sel P' h, Finset.card_singleton] at h1; omega
    exact ⟨hws, hws, by omega, rfl⟩
lemma sameGroup_symm {w w' : V} (h : E.SameGroup P' w w') : E.SameGroup P' w' w := by
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨r, h2, h1⟩
  · refine Or.inr ⟨h2, h1, ?_, h4.symm⟩
    unfold anchors at h3 ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h3
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ← E.bx_att_eq_of_comp_eq P' h4]
    exact h3
lemma sameGroup_anchors {w w' : V} (h : E.SameGroup P' w w') :
    E.anchors P' w = E.anchors P' w' := by
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, -, h4⟩
  · rw [h1, h2]
  · unfold anchors; rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]; exact E.bx_att_eq_of_comp_eq P' h4
lemma sameGroup_trans {w w' w'' : V} (h : E.SameGroup P' w w') (h' : E.SameGroup P' w' w'') :
    E.SameGroup P' w w'' := by
  have ha := E.sameGroup_anchors P' h
  have ha' := E.sameGroup_anchors P' h'
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rcases h' with ⟨r', h1', h2'⟩ | ⟨h1', h2', h3', h4'⟩
    · exact Or.inl ⟨r, h1, by rw [← ha', h2]⟩
    · rw [h2, Finset.card_singleton] at h3'; omega
  · rcases h' with ⟨r', h1', h2'⟩ | ⟨h1', h2', h3', h4'⟩
    · rw [ha, h1', Finset.card_singleton] at h3; omega
    · exact Or.inr ⟨h1, h2', h3, h4.trans h4'⟩
lemma sameGroup_mem_Lset {w w' : V} (h : E.SameGroup P' w w') : w ∈ E.Lset ∧ w' ∈ E.Lset := by
  have key : ∀ {a b : V}, E.SameGroup P' a b → a ∈ E.Lset := by
    intro a b hab
    apply E.bx_mem_Lset_of_nonempty P'
    rcases hab with ⟨r, h1, -⟩ | ⟨-, -, h3, -⟩
    · rw [h1]; exact Finset.singleton_nonempty r
    · exact Finset.card_pos.1 (by omega)
  exact ⟨key h, key (E.sameGroup_symm P' h)⟩
lemma sameGroup_of_OComp {w z : V} (hw : w ∈ E.Lset) (hws : w ∉ P'.sel)
    (hz : z ∈ E.OComp P' w) : E.SameGroup P' w z := by
  have hanc := E.anchors_eq_of_mem P' hz
  obtain ⟨r, hr⟩ := E.anchors_nonempty P' hw
  by_cases h1 : (E.anchors P' w).card ≤ 1
  · have := E.bx_eq_singleton P' hr h1
    exact Or.inl ⟨r, this, hanc.trans this⟩
  · refine Or.inr ⟨hws, hz.2.1, by omega, ?_⟩
    exact (E.old.Γ.comp_eq_of_mem ((E.mem_old_comp P' hw hws).2 hz)).symm
lemma bx_reach_sub {A : Set V} {w z : V} (h : E.D.Γ.ReachIn A w z) :
    E.D.Γ.ReachIn {y | y ∈ A ∧ E.D.Γ.ReachIn A w y} w z := by
  unfold PGraph.ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨hbc.1, ⟨hbc.2.1, hb⟩, ⟨hbc.2.2, Relation.ReflTransGen.tail hb hbc⟩⟩
lemma bx_reach_anchor {w r : V} (h : E.anchors P' w = {r}) :
    E.D.Γ.ReachIn {z | E.anchors P' z = {r}} w r := by
  by_cases hws : w ∈ P'.sel
  · rw [E.anchors_of_sel P' hws] at h
    rw [Finset.singleton_inj.1 h]; exact Relation.ReflTransGen.refl
  have hw : w ∈ E.Lset :=
    E.bx_mem_Lset_of_nonempty P' (by rw [h]; exact Finset.singleton_nonempty r)
  have hr : r ∈ E.anchors P' w := by rw [h]; exact Finset.mem_singleton_self r
  obtain ⟨hrs, z, hz, hzr⟩ := (E.mem_anchors P' hw hws).1 hr
  have h1 : E.D.Γ.ReachIn {z | E.anchors P' z = {r}} w z := by
    refine E.D.Γ.reachIn_mono ?_ (E.bx_reach_sub hz.2.2)
    rintro y ⟨⟨hy1, hy1'⟩, hy2⟩
    show E.anchors P' y = {r}
    rw [E.anchors_eq_of_mem P' ⟨hy1, hy1', hy2⟩, h]
  refine Relation.ReflTransGen.tail h1 ⟨hzr, ?_, ?_⟩
  · show E.anchors P' z = {r}
    rw [E.anchors_eq_of_mem P' hz, h]
  · show E.anchors P' r = {r}
    exact E.anchors_of_sel P' hrs
lemma sameGroup_reach {w w' : V} (h : E.SameGroup P' w w') :
    E.D.Γ.ReachIn {z | E.SameGroup P' w z} w w' := by
  have hL := E.sameGroup_mem_Lset P' h
  rcases h with ⟨r, h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · have hsub : {z | E.anchors P' z = {r}} ⊆ {z | E.SameGroup P' w z} := by
      intro z hz
      show E.SameGroup P' w z
      exact Or.inl ⟨r, h1, hz⟩
    exact E.D.Γ.reachIn_mono hsub (E.D.Γ.reachIn_trans (E.bx_reach_anchor P' h1)
      (E.D.Γ.reachIn_symm (E.bx_reach_anchor P' h2)))
  · have hw' : w' ∈ E.OComp P' w := by
      have : w' ∈ E.old.Γ.comp P'.S w := by
        rw [h4]
        exact E.old.Γ.mem_comp_self (by rw [E.old_verts]; exact (E.bx_W_sdiff_S P').2 ⟨hL.2, h2⟩)
      exact (E.mem_old_comp P' hL.1 h1).1 this
    refine E.D.Γ.reachIn_mono ?_ (E.bx_reach_sub hw'.2.2)
    rintro y ⟨⟨hy1, hy1'⟩, hy2⟩
    exact E.sameGroup_of_OComp P' hL.1 h1 ⟨hy1, hy1', hy2⟩
lemma sameGroup_sel {w z : V} (h : E.SameGroup P' w z) (hz : z ∈ P'.sel) :
    E.anchors P' w = {z} := by
  rw [E.sameGroup_anchors P' h]; exact E.anchors_of_sel P' hz
end ExtData
end GNW
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1

def H1 : Prop := GNW.ExtData._milestoneProp_3

def H2 : Prop := GNW.ExtData._milestoneProp_3 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1
