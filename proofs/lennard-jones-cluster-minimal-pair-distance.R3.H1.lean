-- Credit: @longvvy
import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R3

open OMA.S_lennard_jones_cluster_minimal_pair_distance
open OMA.R_lennard_jones_cluster_minimal_pair_distance_R3
open Finset Metric MeasureTheory
open scoped RealInnerProductSpace

namespace LJExchange
noncomputable section
abbrev Pt := EuclideanSpace ℝ (Fin 3)
variable {N : ℕ}

def put (x : Fin N → Pt) (i : Fin N) (p : Pt) (a : Fin N) : Pt :=
  if a = i then p else x a

abbrev rest (i j : Fin N) := (univ.erase i).erase j

def links (x : Fin N → Pt) (s : Finset (Fin N)) (p : Pt) :=
  ∑ b ∈ s, pairEnergy (dist p (x b))

lemma put_injective {x : Fin N → Pt} (hx : Function.Injective x) {i : Fin N} {p : Pt}
    (hp : ∀ b, b ≠ i → p ≠ x b) : Function.Injective (put x i p) := by
  intro a b h
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact ha.trans hb.symm
  · exact (hp b hb (by simpa [put, ha, hb] using h)).elim
  · exact (hp a ha (by simpa [put, ha, hb] using h.symm)).elim
  · exact hx (by simpa [put, ha, hb] using h)

lemma change_one (x : Fin N → Pt) (i : Fin N) (p : Pt) :
    energy (put x i p) - energy x =
      links x (univ.erase i) p - links x (univ.erase i) (x i) := by
  let y := put x i p
  let F := fun a b => if a = i then
      pairEnergy (dist (y a) (y b)) - pairEnergy (dist (x a) (x b)) else 0
  have hd (a) : F a a = 0 := by simp [F]
  have hs : (∑ a, ∑ b, F a b) = energy y - energy x := by
    rw [← pair_sum F hd]
    simp only [energy, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    have h : a ≠ b := (mem_Ioi.mp hb).ne
    by_cases ha : a = i
    · have hb' : b ≠ i := ha ▸ h.symm
      simp only [F, if_pos ha, if_neg hb', add_zero]
    by_cases hb' : b = i
    · simp only [F, if_pos hb', if_neg ha, zero_add, dist_comm (x b) (x a), dist_comm (y b) (y a)]
    · simp [F, y, put, ha, hb']
  have hs' : ∑ b, F i b = energy y - energy x := by
    simpa only [F, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true] using hs
  change energy y - energy x = _
  rw [← hs', ← add_sum_erase _ _ (mem_univ i), hd, zero_add]
  unfold links
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun b hb => by simp [F, y, put, (mem_erase.mp hb).1]

lemma change_two (x : Fin N → Pt) (i j : Fin N) (hij : i ≠ j) (p q : Pt) :
    energy (put (put x i p) j q) - energy x =
      links (put x i p) (univ.erase j) q + links x (rest i j) p -
      (pairEnergy (dist (x i) (x j)) + links x (rest i j) (x i) + links x (rest i j) (x j)) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ _⟩
  have he (y : Fin N → Pt) (a b : Fin N) (h : b ∈ univ.erase a) (u : Pt) :
      links y (univ.erase a) u = pairEnergy (dist u (y b)) + links y (rest a b) u :=
    (add_sum_erase _ _ h).symm
  have hm : links (put x i p) (rest j i) (x j) = links x (rest i j) (x j) := by
    unfold links rest
    rw [erase_right_comm]
    exact sum_congr rfl fun b hb => by simp [put, (mem_erase.mp (mem_erase.mp hb).2).1]
  have h := change_one (put x i p) j q
  rw [show put x i p j = x j by simp [put, hij.symm], he _ j i hi (x j), hm,
      show put x i p i = p by simp [put], dist_comm (x j) p] at h
  have g := change_one x i p
  rw [he _ i j hj p, he _ i j hj (x i)] at g
  linear_combination h + g

/-- Among the nonisolated centres choose one farthest from a fixed centre.
The nearest other centre on its sphere passes through the contact distance. -/
lemma contacts (x : Fin N → Pt) (hx : Function.Injective x) (s : Finset (Fin N))
    {i c : Fin N} (hi : i ∈ s) (hc : c ∈ s) (hci : c ≠ i) {m : ℝ} (hm : 0 < m)
    (hclose : dist (x i) (x c) < 2*m) :
    ∃ p : Pt, (∀ b ∈ s, m ≤ dist p (x b)) ∧
      ∃ a ∈ s, ∃ b ∈ s.erase a, dist p (x a) = m ∧ dist p (x b) = m := by
  classical
  let t := s.filter fun a => ∃ b ∈ s.erase a, dist (x a) (x b) < 2*m
  have hct : c ∈ t := mem_filter.mpr ⟨hc, i, mem_erase.mpr ⟨hci.symm, hi⟩,
    by rwa [dist_comm]⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image t (fun b => dist (x b) (x i)) ⟨_, hct⟩
  obtain ⟨has,b,hb,hab⟩ := mem_filter.mp ha
  let r := dist (x a) (x i)
  have hr : 0 < r := (dist_pos.mpr (hx.ne hci)).trans_le (hmax c hct)
  let v := AffineMap.lineMap (x a) (x i) (-(m/r))
  have hv : v ∈ sphere (x a) m := by
    unfold v
    rw [mem_sphere, dist_lineMap_left, norm_neg, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact div_mul_cancel₀ _ hr.ne'
  have hvi : dist v (x i) = r + m := by
    unfold v
    rw [dist_lineMap_right, sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by positivity),
      add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
  let u := dist (x a) (x b)
  have hu : 0 < u := dist_pos.mpr (hx.ne (mem_erase.mp hb).1.symm)
  let w := AffineMap.lineMap (x a) (x b) (m/u)
  have hw : w ∈ sphere (x a) m := by
    unfold w
    rw [mem_sphere, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_mul_cancel₀ _ hu.ne'
  have hwb : dist w (x b) ≤ m := by
    unfold w
    rw [dist_lineMap_right, Real.norm_eq_abs]
    change |1-m/u| * u ≤ m
    have he : |1-m/u| * u = |u-m| := by
      rw [show u-m = (1-m/u)*u by rw [sub_mul, one_mul, div_mul_cancel₀ _ hu.ne'],
        abs_mul, abs_of_pos hu]
    rw [he,abs_le]
    change u < 2*m at hab
    constructor <;> linarith only [hu,hab]
  have hne : (s.erase a).Nonempty := ⟨b,hb⟩
  let f := fun z : Pt => (s.erase a).inf' hne fun k => dist z (x k)
  have hf : Continuous f :=
    Continuous.finset_inf'_apply (f := fun k z => dist z (x k)) hne
      fun _ _ => continuous_id.dist continuous_const
  have hwf : f w ≤ m := (inf'_le (fun k => dist w (x k)) hb).trans hwb
  have hvf : m ≤ f v := by
    refine le_inf' hne _ fun k hk => ?_
    obtain ⟨hka,hks⟩ := mem_erase.mp hk
    by_cases h : dist (x k) (x a) < 2*m
    · have hkt : k ∈ t := mem_filter.mpr ⟨hks,a,mem_erase.mpr ⟨hka.symm,has⟩,h⟩
      have he : dist (x k) (x i) ≤ r := hmax k hkt
      linarith only [he, hvi, dist_triangle v (x k) (x i)]
    · have he := dist_triangle (x k) v (x a)
      rw [dist_comm (x k) v, mem_sphere.mp hv] at he
      linarith only [he,h]
  have hdim : 1 < Module.rank ℝ Pt :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Pt])
  obtain ⟨p,hp,hfp⟩ := (isPreconnected_sphere hdim (x a) m).intermediate_value hw hv
    hf.continuousOn (show m ∈ Set.Icc (f w) (f v) from ⟨hwf,hvf⟩)
  obtain ⟨k,hk,hfk⟩ := exists_mem_eq_inf' hne (fun k => dist p (x k))
  refine ⟨p, ?_, a, has, k, hk, mem_sphere.mp hp, hfk.symm.trans hfp⟩
  intro k hks
  by_cases hka : k = a
  · subst k
    exact (mem_sphere.mp hp).ge
  · exact hfp.ge.trans (inf'_le (fun k => dist p (x k)) (mem_erase.mpr ⟨hka,hks⟩))

lemma two_bonds (x : Fin N → Pt) (hx : Function.Injective x) (s : Finset (Fin N))
    {i c : Fin N} (hi : i ∈ s) (hc : c ∈ s) (hci : c ≠ i)
    (hclose : dist (x i) (x c) < 2*(28/25)) :
    ∃ p, (∀ b ∈ s, p ≠ x b) ∧ links x s p ≤ -1/2 := by
  let m := (2:ℝ) ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  have hm6 : m^6 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have hl : 28/25 < m := lt_of_not_ge fun h => by
    have he := pow_le_pow_left₀ hm.le h 6
    linarith only [he,hm6]
  obtain ⟨p,hp,a,ha,b,hb,hpa,hpb⟩ := contacts x hx s hi hc hci hm
    (by linarith only [hl,hclose])
  refine ⟨p,fun k hk => dist_pos.mp (hm.trans_le (hp k hk)),?_⟩
  have he : pairEnergy m = -1/4 := by
    unfold pairEnergy
    rw [show m^12 = (m^6)^2 by rw [← pow_mul], hm6]
    norm_num
  unfold links
  rw [← add_sum_erase _ _ ha, ← add_sum_erase _ _ hb, hpa, hpb, he, ← add_assoc,
    show (-1/4:ℝ)+ -1/4 = -1/2 by norm_num]
  apply add_le_of_nonpos_right
  refine sum_nonpos fun k hk => ?_
  have h : 1 ≤ dist p (x k)^6 :=
    (by linarith only [hm6] : 1 ≤ m^6).trans
      (pow_le_pow_left₀ hm.le (hp k (mem_of_mem_erase (mem_of_mem_erase hk))) _)
  apply sub_nonpos.mpr
  apply inv_anti₀ (zero_lt_one.trans_le h)
  rw [show dist p (x k)^12 = (dist p (x k)^6)^2 by rw [← pow_mul]]
  exact le_self_pow₀ h (by decide)

/-- The linear term of the shift cancels with the axial force. Here r
is the original distance in shortest-bond units and w is the ratio
of the two squared distances, new over old. -/
def D₃ (w : ℝ) := (w^3)⁻¹ + 3*w - 4
def D₆ (w : ℝ) := (w^6)⁻¹ + 6*w - 7
def axial (x : Fin N → Pt) (i j k : Fin N) :=
  (dist (x i) (x k)^6-2) * ⟪x k-x i, x j-x i⟫ / dist (x i) (x k)^14

lemma force_rest (x : Fin N → Pt) (i j : Fin N) (hij : i ≠ j)
    (hd : 0 < dist (x i) (x j)) (hf : ∑ b, axial x i j b = 0) :
    dist (x i) (x j)^12 * (∑ b ∈ rest i j, axial x i j b) = 2 - dist (x i) (x j)^6 := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  unfold rest
  rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), hf]
  simp only [axial, dist_self, sub_self, inner_zero_left, mul_zero, zero_div,
    real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm (x j) (x i)]
  field_simp
  ring

def Better (x : Fin N → Pt) (i j : Fin N) : Prop :=
  ∃ p q : Pt, let z := fun a => if a = i then p else if a = j then q else x a
             Function.Injective z ∧ energy z < energy x

lemma three_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ D₃ w := by
  have he : D₃ w = (w-1)^2*(3*w^2+2*w+1)/w^3 := by unfold D₃; field_simp; ring
  rw [he]
  positivity

/-! Joint comparison for the entire range, using the test of Zhang and Cui.
The multiplier below is six times their derivative multiplier.
Source https://raw.githubusercontent.com/DelicateNorman/pc-90225-contact/092b156f2ac7e49d48ef57785c4a7576e072077b/submission/proof.md
-/

def shift (a b : Pt) := AffineMap.lineMap a b (9/64 : ℝ)
def shifted (x : Fin N → Pt) (i j : Fin N) := put x i (shift (x i) (x j))

def Triple (x : Fin N → Pt) (i j : Fin N) : Prop :=
  ∃ (p : Pt) (m : ℝ), 0 < m ∧ m^6 = 2 ∧
    (∀ b ∈ univ.erase j, m ≤ dist p (shifted x i j b)) ∧
    ∃ s : Finset (Fin N), s ⊆ univ.erase j ∧ s.card = 3 ∧
      ∀ k ∈ s, dist p (shifted x i j k) = m

def Q : ℝ := (22/25:ℝ)^6

def radiusSq (r s : ℝ) := (1-9/64)*r^2+(9/64)*s^2-(9/64)*(1-9/64)
def component (q l r s : ℝ) :=
  (radiusSq r s ^ 6)⁻¹ - q*(radiusSq r s ^ 3)⁻¹ -
    2*((r^12)⁻¹ - q*(r^6)⁻¹) + l*((q*r^6-2)*((r^2+1-s^2)/2)/r^14)

def row (x : Fin N → Pt) (i j : Fin N) (q l : ℝ) :=
  let d := dist (x i) (x j)
  ∑ k ∈ rest i j, component q l (dist (x i) (x k) / d) (dist (x j) (x k) / d)

def threshold (q l g : ℝ) := 1-q+g*q^2+l*(2-q)

def Test (x : Fin N → Pt) (i j : Fin N) (l g : ℝ) :=
  row x i j Q l + row x j i Q l < 2*threshold Q l g

/-- The outstanding packing assertion only uses the separation and the two
radii from each external point. The triple option refers to the displaced sets. -/
def Packing : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ (x : Fin n → Pt) (i j : Fin n), i ≠ j →
    39/50 < dist (x i) (x j) → dist (x i) (x j) ≤ 22/25 →
    (∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) →
    Test x i j (3/4) (1/2) ∨
      (Triple x i j ∧ Triple x j i ∧ Test x i j (6*9394610392/2^36) (3/4))

lemma component_mono {q l r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ r+1)
    (hl : 0 ≤ l) (hu : l ≤ 1) (hq : q ≤ Q) :
    component q l r s ≤ component Q l r s := by
  have hr' := zero_lt_one.trans_le hr
  have hrr : 1 ≤ r^2 := one_le_pow₀ hr
  have hss : 1 ≤ s^2 := one_le_pow₀ hs
  let t := radiusSq r s
  have ht : (55/64)*r^2 ≤ t := by unfold t radiusSq; linarith only [hss]
  have ht' := lt_of_lt_of_le (by positivity) ht
  have hc : (t^3)⁻¹ ≤ 2*(r^6)⁻¹ + l*((r^2+1-s^2)/2)/r^8 := by
    rcases le_total (s^2) (r^2+1) with h | h
    · have hpow : r^6 ≤ 2*t^3 := by
        linarith only [pow_le_pow_left₀ (by positivity) ht 3, pow_nonneg hr'.le 6]
      have hh : 0 ≤ l*((r^2+1-s^2)/2)/r^8 :=
        div_nonneg (mul_nonneg hl (by linarith only [h])) (by positivity)
      apply le_trans _ (le_add_of_nonneg_right hh)
      field_simp
      linarith only [hpow]
    · have hrt : r^2 ≤ t := by unfold t radiusSq; linarith only [h]
      have ht6 : r^6 ≤ t^3 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg r) hrt 3
      apply (inv_anti₀ (pow_pos hr' 6) ht6).trans
      have hz : -r^2 ≤ l*((r^2+1-s^2)/2) := by
        have hh := pow_le_pow_left₀ (zero_le_one.trans hs) hsr 2
        have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu)
          (by linarith only [h] : (r^2+1-s^2)/2 ≤ 0)
        linarith only [hh,he,mul_nonneg hr'.le (sub_nonneg.mpr hr)]
      have ht0 := div_le_div_of_nonneg_right hz (pow_nonneg hr'.le 8)
      have he : -r^2/r^8 = -(r^6)⁻¹ := by field_simp
      rw [he] at ht0
      linarith only [ht0]
  have he : component Q l r s - component q l r s =
      (Q-q)*(2*(r^6)⁻¹ + l*((r^2+1-s^2)/2)/r^8 - (t^3)⁻¹) := by
    unfold component
    change (t^6)⁻¹ - Q*(t^3)⁻¹ - _ + _ - ((t^6)⁻¹ - q*(t^3)⁻¹ - _ + _) = _
    field_simp
    ring
  rw [← sub_nonneg,he]
  exact mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hc)

lemma row_mono (x : Fin N → Pt) (i j : Fin N) {l : ℝ}
    (hd : 0 < dist (x i) (x j)) (hu : dist (x i) (x j) ≤ 22/25)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    row x i j (dist (x i) (x j)^6) l ≤ row x i j Q l := by
  refine sum_le_sum fun k hk => ?_
  apply component_mono _ _ _ hl hl' (pow_le_pow_left₀ hd.le hu 6)
  · exact (one_le_div hd).mpr (hmin _ _ (mem_erase.mp (mem_erase.mp hk).2).1.symm)
  · exact (one_le_div hd).mpr (hmin _ _ (mem_erase.mp hk).1.symm)
  · have h := dist_triangle (x j) (x i) (x k)
    rw [dist_comm (x j) (x i)] at h
    field_simp
    linarith only [h]

lemma shift_dist (a b : Pt) : dist (shift a b) a = (9/64)*dist a b := by
  rw [shift, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (by norm_num)]

lemma shift_relations (a b c : Pt) (hd : 0 < dist a b) :
    radiusSq (dist a c/dist a b) (dist b c/dist a b) =
      dist (shift a b) c ^ 2 / dist a b ^ 2 ∧
    ((dist a c/dist a b)^2+1-(dist b c/dist a b)^2)/2 =
      ⟪c-a,b-a⟫ / dist a b ^ 2 := by
  have hs : dist (shift a b) c ^ 2 = dist a c ^ 2 - 2*(9/64)*⟪c-a,b-a⟫ +
      (9/64)^2*dist a b ^ 2 := by
    rw [dist_comm, dist_comm a c, dist_comm a b, shift, AffineMap.lineMap_apply_module',
      dist_eq_norm, show c - ((9/64 : ℝ) • (b-a) + a) = c-a - (9/64 : ℝ) • (b-a) by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num), ← dist_eq_norm, ← dist_eq_norm]
    ring
  have h : dist b c ^ 2 = dist a c ^ 2 - 2*⟪c-a,b-a⟫ + dist a b ^ 2 := by
    rw [dist_comm b c, dist_comm a c, dist_comm a b, dist_eq_norm,
      show c-b = c-a-(b-a) by abel, norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm]
  unfold radiusSq
  rw [hs,div_pow,div_pow,h]
  constructor <;> field_simp <;> ring

lemma shift_away {a b c : Pt} (hd : 0 < dist a b) (h : dist a b ≤ dist a c) :
    0 < dist (shift a b) c := by
  have h' := dist_triangle a (shift a b) c
  rw [dist_comm a (shift a b), shift_dist] at h'
  linarith only [hd,h,h']

lemma row_identity (x : Fin N → Pt) (i j : Fin N) (hij : i ≠ j) (l : ℝ)
    (hd : 0 < dist (x i) (x j))
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (hf : ∑ b, axial x i j b = 0) :
    let d := dist (x i) (x j)
    let s := rest i j
    row x i j (d^6) l =
      d^12*(links x s (shift (x i) (x j)) - 2*links x s (x i)) + l*(2-d^6) := by
  intro d s
  have hforce : d^12 * (∑ b ∈ s, axial x i j b) = 2 - d^6 := force_rest x i j hij hd hf
  rw [← hforce]
  unfold links
  rw [mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h := hmin i k (mem_erase.mp (mem_erase.mp hk).2).1.symm
  have hr := hd.trans_le h
  have ht := shift_away hd h
  obtain ⟨he,hz⟩ := shift_relations (x i) (x j) (x k) hd
  unfold component d pairEnergy axial
  rw [he,hz]
  field_simp

lemma triple_cost (x : Fin N → Pt) (i j : Fin N) (h : Triple x i j) :
    ∃ p, (∀ k ∈ univ.erase j, p ≠ shifted x i j k) ∧
      links (shifted x i j) (univ.erase j) p ≤ -(3/4) := by
  obtain ⟨p,m,hm,hm6,hp,s,hs,hn,he⟩ := h
  refine ⟨p, fun k hk => dist_pos.mp (hm.trans_le (hp k hk)), ?_⟩
  let F := fun k => pairEnergy (dist p (shifted x i j k))
  have h₁ : ∑ k ∈ s, F k = -(3/4) := by
    have hv : pairEnergy m = -1/4 := by
      unfold pairEnergy
      rw [show m^12 = (m^6)^2 by rw [← pow_mul], hm6]
      norm_num
    rw [sum_congr (s₂ := s) (g := fun _ => -(1/4:ℝ)) rfl (fun k hk => by
      unfold F
      rw [he k hk, hv]
      norm_num), sum_const, hn]
    norm_num
  have h₂ : ∑ k ∈ univ.erase j \ s, F k ≤ 0 := by
    refine sum_nonpos fun k hk => ?_
    have h : 1 ≤ dist p (shifted x i j k)^6 :=
      (by linarith only [hm6] : 1 ≤ m^6).trans
        (pow_le_pow_left₀ hm.le (hp k (mem_sdiff.mp hk).1) _)
    apply sub_nonpos.mpr
    apply inv_anti₀ (zero_lt_one.trans_le h)
    rw [show dist p (shifted x i j k)^12 = (dist p (shifted x i j k)^6)^2 by rw [← pow_mul]]
    exact le_self_pow₀ h (by decide)
  change (∑ k ∈ univ.erase j, F k) ≤ _
  rw [← sum_sdiff hs, h₁]
  exact add_le_of_nonpos_left h₂

lemma shift_trial (x : Fin N → Pt) (i j : Fin N) (hij : i ≠ j) {g : ℝ}
    (hd : 0 < dist (x i) (x j)) (hu : dist (x i) (x j) ≤ 22/25)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (hc : ∃ c, c ≠ i ∧ c ≠ j ∧ dist (x i) (x c) < 12/5*dist (x i) (x j))
    (hg : g = 1/2 ∨ g = 3/4 ∧ Triple x i j)
    (hbad : ¬ Better x i j) :
    pairEnergy (dist (x i) (x j)) + g + links x (rest i j) (x i) +
      links x (rest i j) (x j) ≤ links x (rest i j) (shift (x i) (x j)) := by
  let p := shift (x i) (x j)
  have hx : Function.Injective x := by
    intro a b hab
    by_contra h
    exact dist_pos.mp (hd.trans_le (hmin a b h)) hab
  have hy : Function.Injective (shifted x i j) :=
    put_injective hx (fun k hk => dist_pos.mp (shift_away hd (hmin i k hk.symm)))
  have htrial : ∃ q, (∀ k ∈ univ.erase j, q ≠ shifted x i j k) ∧
      links (shifted x i j) (univ.erase j) q ≤ -g := by
    rcases hg with rfl | ⟨rfl, ht⟩
    · obtain ⟨c,hci,hcj,hclose⟩ := hc
      have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
      have hc' : c ∈ univ.erase j := mem_erase.mpr ⟨hcj,mem_univ _⟩
      have hnear : dist (shifted x i j i) (shifted x i j c) < 2*(28/25) := by
        simp only [shifted, put, if_true, if_neg hci]
        linarith only [shift_dist (x i) (x j), hclose, hu,
          dist_triangle (shift (x i) (x j)) (x i) (x c)]
      simpa only [neg_div] using two_bonds _ hy _ hi hc' hci hnear
    · exact triple_cost _ _ _ ht
  obtain ⟨q,hq,hq'⟩ := htrial
  have h : energy x ≤ energy (put (shifted x i j) j q) := by
    by_contra! hlt
    apply hbad
    refine ⟨p,q,?_⟩
    have he : (fun a => if a = i then p else if a = j then q else x a) =
        put (shifted x i j) j q := by
      funext a
      by_cases ha : a = i
      · subst a
        simp [put,hij,shifted,p]
      · simp [put,ha,shifted]
    rw [he]
    exact ⟨put_injective hy (fun k hk => hq k (mem_erase.mpr ⟨hk,mem_univ _⟩)),hlt⟩
  unfold shifted at h hq'
  linarith only [change_two x i j hij (shift (x i) (x j)) q,h,hq']

lemma lower_row (x : Fin N → Pt) (i j : Fin N) (hij : i ≠ j) {g l : ℝ}
    (hd : 0 < dist (x i) (x j)) (hu : dist (x i) (x j) ≤ 22/25)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (hf : ∑ b, axial x i j b = 0)
    (hc : ∃ c, c ≠ i ∧ c ≠ j ∧ dist (x i) (x c) < 12/5*dist (x i) (x j))
    (hg : g = 1/2 ∨ g = 3/4 ∧ Triple x i j)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hbad : ¬ Better x i j) :
    threshold Q l g + dist (x i) (x j)^12 *
      (links x (rest i j) (x j) - links x (rest i j) (x i)) ≤ row x i j Q l := by
  let d := dist (x i) (x j)
  have hq : d^6 ≤ Q := pow_le_pow_left₀ hd.le hu 6
  have hg' : 0 ≤ g ∧ g ≤ 1 := by rcases hg with h|⟨h,_⟩ <;> rw [h] <;> norm_num
  have ht : threshold Q l g ≤ threshold (d^6) l g := by
    have hle : g*(Q+d^6) ≤ 1 := by
      have hQ : Q ≤ 1/2 := by norm_num [Q]
      have h₁ : 0 ≤ d^6 := pow_nonneg hd.le _
      exact (mul_le_of_le_one_left (by linarith only [hq,h₁]) hg'.2).trans
        (by linarith only [hQ,hq])
    unfold threshold
    linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hle),
      mul_nonneg hl (sub_nonneg.mpr hq)]
  have hd' : 0 < d := hd
  have hpair : d^12 * pairEnergy d = 1-d^6 := by unfold pairEnergy; field_simp
  have htrial := shift_trial x i j hij hd hu hmin hc hg hbad
  apply le_trans _ (row_mono x i j hd hu hmin hl hl')
  rw [row_identity x i j hij l hd hmin hf]
  unfold threshold at ht ⊢
  unfold d at *
  linarith only [ht, hpair, mul_le_mul_of_nonneg_left htrial (pow_nonneg hd.le 12)]

/-- Reduction to a joint packing estimate at the single fixed value Q. -/
theorem of_packing (hp : Packing) : H1 := by
  intro n hn x i j hij d hlow hu hmin hf
  have hd : 0 < dist (x i) (x j) := lt_trans (by norm_num : (0:ℝ) < 39/50) hlow
  change Better x i j
  by_contra hbad
  have hbad' : ¬ Better x j i := by
    rintro ⟨q,p,hpq⟩
    apply hbad
    refine ⟨p,q,?_⟩
    have he : (fun a => if a = i then p else if a = j then q else x a) =
        (fun a => if a = j then q else if a = i then p else x a) := by
      funext a
      by_cases ha : a = i
      · subst a
        simp [hij]
      · simp [ha]
    rw [he]
    exact hpq
  obtain ⟨hf',c,hci,hcj,hc⟩ := hf j (.inr rfl)
  have hj : ∑ b, axial x j i b = 0 := by
    rw [← neg_eq_zero, ← sum_neg_distrib]
    simp only [axial, ← neg_div, ← mul_neg, ← inner_neg_right, neg_sub]
    exact hf'
  have htest : ∃ l g : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ (g = 1/2 ∨ g = 3/4 ∧ Triple x i j) ∧
      (g = 1/2 ∨ g = 3/4 ∧ Triple x j i) ∧ Test x i j l g := by
    rcases hp n hn x i j hij hlow hu hmin with ht | ⟨hi,hj',ht⟩
    · exact ⟨3/4,1/2,by norm_num,by norm_num,.inl rfl,.inl rfl,ht⟩
    · exact ⟨6*9394610392/2^36,3/4,by norm_num,by norm_num,.inr ⟨rfl,hi⟩,.inr ⟨rfl,hj'⟩,ht⟩
  obtain ⟨l,g,hl,hl',hgi,hgj,ht⟩ := htest
  obtain ⟨hfi,hci'⟩ := hf i (.inl rfl)
  have h₁ := lower_row x i j hij hd hu hmin hfi hci' hgi hl hl' hbad
  unfold d at hu hmin hc
  rw [dist_comm (x i) (x j)] at hd hu hmin hc
  have h₂ := lower_row x j i hij.symm hd hu hmin hj ⟨c,hcj,hci,hc⟩ hgj hl hl' hbad'
  rw [dist_comm (x j) (x i), show rest j i = rest i j from erase_right_comm] at h₂
  unfold Test at ht
  linarith only [ht,h₁,h₂]

/-! Geometry of the free boundary after displacement. -/

open scoped InnerProductSpace

def Clear (x : Fin N → Pt) (s : Finset (Fin N)) (m : ℝ) (p : Pt) :=
  ∀ k ∈ s, m ≤ dist p (x k)

def Touch (x : Fin N → Pt) (s : Finset (Fin N)) (m : ℝ) :=
  ∃ p, Clear x s m p ∧ ∃ t : Finset (Fin N), t ⊆ s ∧ t.card = 3 ∧
    ∀ k ∈ t, dist p (x k) = m

def Active (x : Fin N → Pt) (s : Finset (Fin N)) (m : ℝ) (i : Fin N) :=
  ∃ p, Clear x s m p ∧ dist p (x i) = m

def Rim (x : Fin N → Pt) (s : Finset (Fin N)) (m : ℝ) (i j : Fin N) :=
  ∃ p, Clear x s m p ∧ dist p (x i) = m ∧ dist p (x j) = m

lemma circle_conn (a b : Pt) (hab : a ≠ b) {m : ℝ} (hm : 0 < m) :
    IsPreconnected {p | dist p a = m ∧ dist p b = m} := by
  let u := b-a
  let E := (ℝ ∙ u)ᗮ
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdim : 1 < Module.rank ℝ E := by
    apply Module.one_lt_rank_of_one_lt_finrank
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ E = 3 at h
    omega
  let c := a + (1/2:ℝ) • u
  let R := Real.sqrt (m^2 - ‖u‖^2/4)
  let f : E → Pt := fun v => c + v.val
  have hA (v : Pt) : dist (c+v) a ^ 2 = ‖u‖^2/4 + ⟪u,v⟫ + ‖v‖^2 := by
    rw [dist_eq_norm, show c+v-a = (1/2:ℝ) • u + v by unfold c; abel,
      norm_add_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  have hB (v : Pt) : dist (c+v) b ^ 2 = ‖u‖^2/4 - ⟪u,v⟫ + ‖v‖^2 := by
    rw [dist_eq_norm, show c+v-b = v - (1/2:ℝ) • u by unfold c u; module,
      norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm u,
      Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  rcases le_or_gt 0 (m^2 - ‖u‖^2/4) with h | h
  · have hr : R^2 = m^2 - ‖u‖^2/4 := Real.sq_sqrt h
    have he : {p | dist p a = m ∧ dist p b = m} = f '' sphere (0 : E) R := by
      ext p
      constructor
      · rintro ⟨ha,hb⟩
        have h1 := hA (p-c)
        have h2 := hB (p-c)
        rw [add_sub_cancel,ha] at h1
        rw [add_sub_cancel,hb] at h2
        have hv : p-c ∈ E := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (by linarith only [h1,h2])
        refine ⟨⟨p-c,hv⟩,?_,add_sub_cancel _ _⟩
        rw [mem_sphere,dist_zero_right,← Submodule.norm_coe]
        change ‖p-c‖ = R
        apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        linarith only [h1,h2,hr]
      · rintro ⟨v,hv,rfl⟩
        rw [mem_sphere,dist_zero_right,← Submodule.norm_coe] at hv
        have ho : ⟪u,v.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
        change dist (c+v.val) a = m ∧ dist (c+v.val) b = m
        rw [← sq_eq_sq₀ dist_nonneg hm.le,← sq_eq_sq₀ (dist_nonneg (x := c+v.val) (y := b)) hm.le,
          hA,hB,ho,hv,hr]
        constructor <;> ring
    rw [he]
    exact (isPreconnected_sphere hdim 0 R).image _ (continuous_const.add continuous_subtype_val).continuousOn
  · have he : {p | dist p a = m ∧ dist p b = m} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨ha,hb⟩
      have h1 := hA (p-c)
      have h2 := hB (p-c)
      rw [add_sub_cancel,ha] at h1
      rw [add_sub_cancel,hb] at h2
      linarith only [h1,h2,h,sq_nonneg ‖p-c‖]
    rw [he]
    exact isPreconnected_empty

variable {x : Fin N → Pt} {s : Finset (Fin N)} {m : ℝ} {i j k : Fin N}

lemma rim_clear (hm : 0 < m) (hn : ¬ Touch x s m) (hi : i ∈ s) (hj : j ∈ s)
    (hij : x i ≠ x j) (hv : Rim x s m i j) {p : Pt}
    (ha : dist p (x i) = m) (hb : dist p (x j) = m) : Clear x s m p := by
  obtain ⟨q,hq,hqi,hqj⟩ := hv
  intro k hk
  by_contra! h
  have hki : k ≠ i := fun he => by subst k; exact h.ne ha
  have hkj : k ≠ j := fun he => by subst k; exact h.ne hb
  let t := (s.erase i).erase j
  have hkt : k ∈ t := mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hki,hk⟩⟩
  have ht : t.Nonempty := ⟨_,hkt⟩
  let f := fun p : Pt => t.inf' ht fun l => dist p (x l)
  have hf : Continuous f := Continuous.finset_inf'_apply (f := fun l p => dist p (x l))
    ht fun _ _ => continuous_id.dist continuous_const
  have h0 : m ∈ Set.Icc (f p) (f q) :=
    ⟨(inf'_le (fun l => dist p (x l)) hkt).trans h.le,
      le_inf' ht _ fun l hl => hq l (mem_of_mem_erase (mem_of_mem_erase hl))⟩
  obtain ⟨z,⟨hzi,hzj⟩,hz⟩ := (circle_conn _ _ hij hm).intermediate_value
    (a := p) (b := q) ⟨ha,hb⟩ ⟨hqi,hqj⟩ hf.continuousOn h0
  obtain ⟨l,hl,he⟩ := exists_mem_eq_inf' ht (fun l => dist z (x l))
  obtain ⟨hlj,hl'⟩ := mem_erase.mp hl
  obtain ⟨hli,hls⟩ := mem_erase.mp hl'
  have hij' : i ≠ j := ne_of_apply_ne x hij
  apply hn
  refine ⟨z,?_,{l,i,j},?_,?_,?_⟩
  · intro a has
    by_cases hai : a = i
    · exact hai.symm ▸ hzi.ge
    by_cases haj : a = j
    · exact haj.symm ▸ hzj.ge
    exact hz.ge.trans (inf'_le (fun b => dist z (x b))
      (show a ∈ t from mem_erase.mpr ⟨haj,mem_erase.mpr ⟨hai,has⟩⟩))
  · simp [insert_subset_iff,hls,hi,hj]
  · simp [hli,hlj,hij']
  · simpa [hzi,hzj] using he.symm.trans hz

lemma cap_cover (hm : 0 < m) (hn : ¬ Touch x s m) (hi : i ∈ s)
    (hx : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → x a ≠ x b) (ha : Active x s m i)
    {p : Pt} (hp : dist p (x i) = m) (hk : k ∈ s) (hpk : dist p (x k) < m) :
    ∃ j ∈ s, j ≠ i ∧ Rim x s m i j ∧ dist p (x j) < m := by
  classical
  let v := (s.erase i).filter fun j => Rim x s m i j
  let t := (s.erase i) \ v
  let A := {p : Pt | ∀ j ∈ t, m < dist p (x j)} ∪ ⋃ j ∈ v, ball (x j) m
  let B := {p : Pt | ∀ j ∈ v, m < dist p (x j)} ∩ ⋃ j ∈ t, ball (x j) m
  have hop (u : Finset (Fin N)) : IsOpen {p : Pt | ∀ j ∈ u, m < dist p (x j)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun j _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hA : IsOpen A := (hop t).union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)
  have hB : IsOpen B := (hop v).inter (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)
  have ho (q : Pt) (hqi : dist q (x i) = m) (hq : Clear x s m q) :
      ∀ j ∈ t, m < dist q (x j) := by
    intro j hj
    obtain ⟨hjs,hjv⟩ := mem_sdiff.mp hj
    exact (hq j (mem_of_mem_erase hjs)).lt_of_ne fun h =>
      hjv (mem_filter.mpr ⟨hjs,q,hq,hqi,h.symm⟩)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro q (h | h) ⟨h',h''⟩
    · obtain ⟨j,hj,hqj⟩ := Set.mem_iUnion₂.mp h''
      exact (h j hj).not_ge (mem_ball.mp hqj).le
    · obtain ⟨j,hj,hqj⟩ := Set.mem_iUnion₂.mp h
      exact (h' j hj).not_ge (mem_ball.mp hqj).le
  have hc : sphere (x i) m ⊆ A ∪ B := by
    intro q hq
    have hqi := mem_sphere.mp hq
    by_cases hv : ∃ j ∈ v, dist q (x j) < m
    · obtain ⟨j,hj,hqj⟩ := hv
      exact .inl (.inr (Set.mem_iUnion₂.mpr ⟨_,hj,mem_ball.mpr hqj⟩))
    by_cases hf : Clear x s m q
    · exact .inl (.inl (ho q hqi hf))
    right
    constructor
    · intro j hj
      obtain ⟨hjs,hv'⟩ := mem_filter.mp hj
      obtain ⟨hji,hjs'⟩ := mem_erase.mp hjs
      exact lt_of_le_of_ne (le_of_not_gt fun h => hv ⟨j,hj,h⟩) fun h =>
        hf (rim_clear hm hn hi hjs' (hx _ hi _ hjs' hji.symm) hv' hqi h.symm)
    · unfold Clear at hf
      push Not at hf
      obtain ⟨j,hj,hqj⟩ := hf
      have hji : j ≠ i := fun he => by subst j; exact hqj.ne hqi
      exact Set.mem_iUnion₂.mpr ⟨j,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hji,hj⟩,
        fun h => hv ⟨j,h,hqj⟩⟩,mem_ball.mpr hqj⟩
  obtain ⟨q,hq,hqi⟩ := ha
  have dim : 1 < Module.rank ℝ Pt := Module.one_lt_rank_of_one_lt_finrank (by simp [Pt])
  have hpA : p ∈ A := (isPreconnected_sphere dim (x i) m).subset_left_of_subset_union
    hA hB hd hc ⟨q,mem_sphere.mpr hqi,.inl (ho q hqi hq)⟩ (mem_sphere.mpr hp)
  rcases hpA with h|h
  · have hki : k ≠ i := fun he => by subst k; exact hpk.ne hp
    have hkv : k ∈ v := by
      by_contra he
      exact hpk.not_ge (h k (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hki,hk⟩,he⟩)).le
    exact ⟨k,hk,hki,(mem_filter.mp hkv).2,hpk⟩
  · obtain ⟨j,hj,hqj⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨hjs,hv⟩ := mem_filter.mp hj
    exact ⟨j,mem_of_mem_erase hjs,(mem_erase.mp hjs).1,hv,mem_ball.mp hqj⟩

/-- A direction in the plane of the circle maximizing the projection on v. -/
lemma support_plane (u v w : Pt) (hu : u ≠ 0) (hw : ⟪u,w⟫ = 0) :
    ∃ t : Pt, ‖t‖ = ‖w‖ ∧ ⟪u,t⟫ = 0 ∧ 0 ≤ ⟪t,v⟫ ∧
      ‖u‖^2*⟪t,v⟫^2 = ‖w‖^2*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) := by
  let z := ‖u‖^2 • v - ⟪u,v⟫ • u
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hz : ⟪u,z⟫ = 0 := by
    unfold z
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hv : ⟪z,v⟫ = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
    unfold z
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    ring
  have he : ‖z‖^2 = ‖u‖^2*⟪z,v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; unfold z
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm u z,hz]
    ring
  rw [← hv]
  by_cases h : z = 0
  · have ht : ⟪w,v⟫ = 0 := by
      apply (mul_eq_zero.mp (show ‖u‖^2*⟪w,v⟫ = 0 from ?_)).resolve_left hpos.ne'
      have hh : ⟪z,w⟫ = 0 := by rw [h,inner_zero_left]
      unfold z at hh
      rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,hw,real_inner_comm w v] at hh
      linarith only [hh]
    exact ⟨w,rfl,hw,ht.ge,by rw [ht,h,inner_zero_left]; ring⟩
  have hn := norm_pos_iff.mpr h
  have hp : 0 < ⟪z,v⟫ := pos_of_mul_pos_right (he ▸ sq_pos_of_pos hn : 0 < ‖u‖^2*⟪z,v⟫) hpos.le
  refine ⟨(‖w‖/‖z‖) • z,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
  · rw [real_inner_smul_right,hz,mul_zero]
  · rw [real_inner_smul_left]
    positivity
  · rw [real_inner_smul_left]
    field_simp
    linarith only [congrArg (fun a : ℝ => ‖w‖^2*a) he]

lemma rim_angle (hm : 0 < m) (hn : ¬ Touch x s m) (hi : i ∈ s) (hj : j ∈ s)
    (hij : x i ≠ x j) (hv : Rim x s m i j) (hk : k ∈ s) :
    let X := dist (x i) (x j)^2
    let B := dist (x i) (x k)^2
    let Z := ⟪x j-x i,x k-x i⟫
    Z ≤ B ∧ (4*m^2-X)*(X*B-Z^2) ≤ X*(B-Z)^2 := by
  let u := x j-x i
  let v := x k-x i
  let c := x i + (1/2:ℝ) • u
  have hi' (t : Pt) : dist (c+t) (x i)^2 = ‖u‖^2/4 + ⟪u,t⟫ + ‖t‖^2 := by
    rw [dist_eq_norm, show c+t-x i = (1/2:ℝ) • u + t by unfold c; abel,
      norm_add_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  have hj' (t : Pt) : dist (c+t) (x j)^2 = ‖u‖^2/4 - ⟪u,t⟫ + ‖t‖^2 := by
    rw [dist_eq_norm, show c+t-x j = t - (1/2:ℝ) • u by unfold c u; module,
      norm_sub_sq_real,norm_smul,real_inner_smul_right,real_inner_comm u,
      Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  obtain ⟨p,_,ha,hb⟩ := id hv
  have h1 := hi' (p-c)
  have h2 := hj' (p-c)
  rw [add_sub_cancel,ha] at h1
  rw [add_sub_cancel,hb] at h2
  obtain ⟨t,ht,hu,htv,he⟩ := support_plane u v (p-c) (sub_ne_zero.mpr hij.symm)
    (by linarith only [h1,h2])
  have hai : dist (c+t) (x i) = m := by
    rw [← sq_eq_sq₀ dist_nonneg hm.le,hi',ht,hu]
    linarith only [h1,h2]
  have haj : dist (c+t) (x j) = m := by
    rw [← sq_eq_sq₀ dist_nonneg hm.le,hj',ht,hu]
    linarith only [h1,h2]
  have ha' := pow_le_pow_left₀ hm.le (rim_clear hm hn hi hj hij hv hai haj k hk) 2
  rw [dist_eq_norm, show c+t-x k = (c+t-x i)-v by unfold v; abel, norm_sub_sq_real,
    ← dist_eq_norm, hai, show c+t-x i = (1/2:ℝ) • u + t by unfold c; abel,
    inner_add_left,real_inner_smul_left] at ha'
  have hle : 2*⟪t,v⟫ ≤ ‖v‖^2-⟪u,v⟫ := by linarith only [ha']
  dsimp only
  rw [dist_comm (x i) (x j),dist_comm (x i) (x k),dist_eq_norm,dist_eq_norm]
  refine ⟨by change ⟪u,v⟫ ≤ ‖v‖^2; linarith only [htv,hle],?_⟩
  have h3 : 4*m^2-‖u‖^2 = 4*‖p-c‖^2 := by linarith only [h1,h2]
  change (4*m^2-‖u‖^2)*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) ≤ ‖u‖^2*(‖v‖^2-⟪u,v⟫)^2
  rw [h3,mul_assoc,← he]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) (sq_nonneg ‖u‖)]

lemma dot_length (a b c : Pt) :
    dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2 - 2*⟪b-a,c-a⟫ := by
  rw [dist_comm a b,dist_comm a c,dist_eq_norm,show b-c = b-a-(c-a) by abel,
    norm_sub_sq_real,← dist_eq_norm,← dist_eq_norm]
  ring

lemma pole_algebra {M X B Z : ℝ} (hX : 0 < X) (hB : 0 < B) (hZ : 0 < Z)
    (hp : X^2*B ≤ 4*M*Z^2) (hz : Z ≤ B)
    (he : (4*M-X)*(X*B-Z^2) ≤ X*(B-Z)^2) (hd : 0 ≤ X*B-Z^2) :
    X ≤ Z := by
  have h : X*(X*B-Z^2)^2 ≤ X*(Z*(B-Z))^2 := by
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg Z),
      mul_le_mul_of_nonneg_right hp hd]
  have h' := (sq_le_sq₀ hd (mul_nonneg hZ.le (sub_nonneg.mpr hz))).mp
    (le_of_mul_le_mul_left h hX)
  exact le_of_mul_le_mul_right (by linarith only [h'] : X*B ≤ Z*B) hB

lemma exposed_step (hm : 0 < m) (hn : ¬ Touch x s m)
    (hx : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → x a ≠ x b)
    (hi : i ∈ s) (ha : Active x s m i) (hk : k ∈ s) (hki : k ≠ i)
    (hl : dist (x i) (x k) < 2*m) :
    ∃ j ∈ s, j ≠ i ∧ Rim x s m i j ∧
      dist (x i) (x j)^2 + dist (x j) (x k)^2 ≤ dist (x i) (x k)^2 := by
  let L := dist (x i) (x k)
  have hL : 0 < L := dist_pos.mpr (hx _ hi _ hk hki.symm)
  let p := AffineMap.lineMap (x i) (x k) (m/L)
  have hpi : dist p (x i) = m := by
    rw [show p = AffineMap.lineMap (x i) (x k) (m/L) from rfl,dist_lineMap_left,
      Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_mul_cancel₀ _ hL.ne'
  have hpk : dist p (x k) < m := by
    unfold p
    rw [dist_lineMap_right,Real.norm_eq_abs]
    change |1-m/L| * L < m
    rw [show |1-m/L| * L = |(1-m/L)*L| by rw [abs_mul,abs_of_pos hL],sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',abs_lt]
    change L < 2*m at hl
    constructor <;> linarith only [hL,hl]
  obtain ⟨j,hj,hji,hv,hpj⟩ := cap_cover hm hn hi hx ha hpi hk hpk
  refine ⟨j,hj,hji,hv,?_⟩
  have hij := hx i hi j hj hji.symm
  let X := dist (x i) (x j)^2
  let Z := ⟪x j-x i,x k-x i⟫
  have hX : 0 < X := sq_pos_of_pos (dist_pos.mpr hij)
  have h0 : X*L < 2*m*Z := by
    have h := (sq_lt_sq₀ dist_nonneg hm.le).mpr hpj
    rw [dist_comm,dot_length (x i),dist_comm (x i) p,hpi,show p-x i = (m/L) • (x k-x i) by
      unfold p; rw [AffineMap.lineMap_apply_module']; abel,real_inner_smul_right] at h
    change X + m^2 - 2*(m/L*Z) < m^2 at h
    field_simp at h
    linarith only [h]
  have hZ := pos_of_mul_pos_right ((mul_pos hX hL).trans h0) (by positivity : 0 ≤ 2*m)
  have hd : 0 ≤ X*L^2-Z^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x j-x i) (x k-x i)) 2
    rw [sq_abs,mul_pow,← dist_eq_norm,← dist_eq_norm,dist_comm (x j) (x i),
      dist_comm (x k) (x i)] at hs
    exact sub_nonneg.mpr hs
  obtain ⟨hz,he⟩ := rim_angle hm hn hi hj hij hv hk
  have hXZ : X ≤ Z := pole_algebra (M := m^2) hX (sq_pos_of_pos hL) hZ
    (by linarith only [pow_le_pow_left₀ (mul_pos hX hL).le h0.le 2]) hz he hd
  rw [dot_length (x i) (x j) (x k)]
  unfold X Z at hXZ
  linarith only [hXZ]

lemma all_active (hm : 0 < m) (hn : ¬ Touch x s m)
    (hx : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → x a ≠ x b) (hk : k ∈ s) :
    Active x s m k := by
  classical
  by_contra hn'
  let t := s.filter fun a => ¬ Active x s m a
  let o : Pt := x k + EuclideanSpace.single 0 (1 : ℝ)
  have hok : dist (x k) o = 1 := by
    rw [dist_comm,dist_eq_norm,show o-x k = EuclideanSpace.single 0 (1 : ℝ) by unfold o; abel]
    simp
  have hkt : k ∈ t := mem_filter.mpr ⟨hk,hn'⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image t (fun b => dist (x b) o) ⟨k,hkt⟩
  obtain ⟨has,hna⟩ := mem_filter.mp ha
  let r := dist (x a) o
  have hr : 0 < r := by unfold r; linarith only [hok,hmax k hkt]
  let p := AffineMap.lineMap (x a) o (-(m/r))
  have hpa : dist p (x a) = m := by
    unfold p
    rw [dist_lineMap_left,norm_neg,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_mul_cancel₀ _ hr.ne'
  have hpo : dist p o = r+m := by
    unfold p
    rw [dist_lineMap_right,sub_neg_eq_add,Real.norm_eq_abs,abs_of_pos (by positivity),
      add_mul,one_mul,div_mul_cancel₀ _ hr.ne']
  have hf : ¬ Clear x s m p := fun h => hna ⟨_,h,hpa⟩
  unfold Clear at hf
  push Not at hf
  obtain ⟨b,hb,hpb⟩ := hf
  let u := s.filter (Active x s m)
  have hbu : b ∈ u := by
    refine mem_filter.mpr ⟨hb,?_⟩
    by_contra he
    have hh : dist (x b) o ≤ r := hmax b (mem_filter.mpr ⟨hb,he⟩)
    linarith only [dist_triangle p (x b) o,hpo,hpb,hh]
  obtain ⟨i,hi,hmin⟩ := exists_min_image u (fun c => dist (x c) (x a)) ⟨b,hbu⟩
  obtain ⟨his,hai⟩ := mem_filter.mp hi
  have hne : a ≠ i := fun h => hna (h.symm ▸ hai)
  have hlt : dist (x i) (x a) < 2*m := by
    have hh := dist_triangle (x b) p (x a)
    rw [dist_comm (x b) p] at hh
    linarith only [hmin b hbu,hh,hpa,hpb]
  obtain ⟨j,hj,hji,⟨y,hy,_,hyj⟩,hle⟩ := exposed_step hm hn hx his hai has hne hlt
  have hu' : j ∈ u := mem_filter.mpr ⟨hj,y,hy,hyj⟩
  linarith only [hle,pow_le_pow_left₀ dist_nonneg (hmin j hu') 2,
    sq_pos_of_pos (dist_pos.mpr (hx _ his _ hj hji.symm))]

/-- Squared circumradius comparison, concave in each squared side. -/
def volTest (M A B C : ℝ) := M*(4*A*B-(A+B-C)^2)-A*B*C

lemma corner {a l h M : ℝ} (hl : l ≤ a) (hh : a ≤ h) (hm : 0 ≤ M) (b c : ℝ) :
    ∃ t, (t = l ∨ t = h) ∧ volTest M t b c ≤ volTest M a b c := by
  rcases le_total 0 (M*(2*b+2*c-l-h)-b*c) with h'|h'
  · refine ⟨l,.inl rfl,?_⟩
    unfold volTest
    linarith only [mul_nonneg (sub_nonneg.mpr hl) h',
      mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hl)) (sub_nonneg.mpr hh)]
  · refine ⟨h,.inr rfl,?_⟩
    unfold volTest
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) h',
      mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hl)) (sub_nonneg.mpr hh)]

lemma corners {A B C d M : ℝ} (hd : 0 < d) (hm : 161/100*d^2 ≤ M)
    (ha : 879/1000*d^2 ≤ A) (ha' : A ≤ 7569/2500*d^2)
    (hb : 879/1000*d^2 ≤ B) (hb' : B ≤ 7569/2500*d^2)
    (hc : 879/1000*d^2 ≤ C) (hc' : C ≤ 7569/2500*d^2) :
    0 < volTest M A B C := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ 161/100*d^2).trans hm
  obtain ⟨a,ha₀,h₁⟩ := corner ha ha' hm' B C
  obtain ⟨b,hb₀,h₂⟩ := corner hb hb' hm' a C
  obtain ⟨c,hc₀,h₃⟩ := corner hc hc' hm' a b
  have hp : 0 < volTest M c a b := by
    unfold volTest
    rcases ha₀ with rfl|rfl <;> rcases hb₀ with rfl|rfl <;> rcases hc₀ with rfl|rfl <;>
      linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg hd.le 4),pow_pos hd 6]
  unfold volTest at *
  linarith only [h₁,h₂,h₃,hp]

def CloseSet (x : Fin N → Pt) (s : Finset (Fin N)) (d : ℝ) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 879/1000*d^2 ≤ dist (x a) (x b)^2

lemma no_short_triangle {d : ℝ} (hd : 0 < d) (hm : 14/11*d ≤ m) (hn : ¬ Touch x s m)
    (hx : CloseSet x s d) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : dist (x i) (x j)^2 ≤ 7569/2500*d^2)
    (hb : dist (x i) (x k)^2 ≤ 7569/2500*d^2)
    (hc : dist (x j) (x k)^2 ≤ 7569/2500*d^2) : False := by
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hM : 161/100*d^2 ≤ m^2 := by linarith only [pow_le_pow_left₀ (by positivity) hm 2,sq_nonneg d]
  have he (a) (hta : a ∈ s) (b) (htb : b ∈ s) (hab : a ≠ b) : x a ≠ x b := by
    intro hh
    have h := hx a hta b htb hab
    rw [hh,dist_self] at h
    linarith only [h,sq_pos_of_pos hd]
  have aux (j k : Fin N) (hj : j ∈ s) (hk : k ∈ s) (hij : i ≠ j)
      (hik : i ≠ k) (hjk : j ≠ k) (hv : Rim x s m i j)
      (ha : dist (x i) (x j)^2 ≤ 7569/2500*d^2)
      (hb : dist (x i) (x k)^2 ≤ 7569/2500*d^2)
      (hc : dist (x j) (x k)^2 ≤ 7569/2500*d^2) : False := by
    have hp := corners hd hM (hx i hi j hj hij) ha (hx i hi k hk hik) hb (hx j hj k hk hjk) hc
    unfold volTest at hp
    rw [dot_length (x i) (x j) (x k)] at hp
    have h := (rim_angle hm' hn hi hj (he _ hi _ hj hij) hv hk).2
    linarith only [hp,h]
  have hlt : dist (x i) (x k) < 2*m := by
    apply (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 2*m)).mp
    linarith only [hb,hM,sq_pos_of_pos hd]
  obtain ⟨l,hl,hli,hv,hle⟩ := exposed_step hm' hn he hi (all_active hm' hn he hi)
    hk hik.symm hlt
  by_cases hlk : l = k
  · subst l
    rw [dist_comm (x j) (x k)] at hc
    exact aux k j hk hj hik hij hjk.symm hv hb ha hc
  exact aux l k hl hk hli.symm hik hlk hv
    (by linarith only [hle,hb,sq_nonneg (dist (x l) (x k))]) hb
    (by linarith only [hle,hb,sq_nonneg (dist (x i) (x l))])

def Sparse (s : Finset (Fin N)) (y : Fin N → Pt) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
    dist (y i) (y j) ≤ 87/50 → dist (y i) (y k) ≤ 87/50 → dist (y j) (y k) ≤ 87/50 → False

def scaleAt (x : Fin N → Pt) (i j : Fin N) (k : Fin N) :=
  (dist (x i) (x j))⁻¹ • (x k-x i)

lemma sep_shift (hd : 0 < dist (x i) (x j))
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    CloseSet (shifted x i j) (univ.erase j) (dist (x i) (x j)) := by
  let d := dist (x i) (x j)
  have h (k : Fin N) (hki : k ≠ i) (hkj : k ≠ j) :
      879/1000*d^2 ≤ dist (shift (x i) (x j)) (x k)^2 := by
    have ht := (shift_relations (x i) (x j) (x k) hd).1
    have hk := one_le_pow₀ ((one_le_div hd).mpr (hmin i k hki.symm)) (n := 2)
    have hk' := one_le_pow₀ ((one_le_div hd).mpr (hmin j k hkj.symm)) (n := 2)
    apply (le_div_iff₀ (pow_pos hd 2)).mp
    rw [← ht,radiusSq]
    linarith only [hk,hk']
  intro a ha b hb hab
  by_cases hai : a = i
  · subst a
    simpa only [shifted,put,if_true,if_neg hab.symm] using h b hab.symm (mem_erase.mp hb).1
  by_cases hbi : b = i
  · subst b
    rw [dist_comm (shifted _ _ _ a)]
    simpa only [shifted,put,if_true,if_neg hab] using h a hab (mem_erase.mp ha).1
  simp only [shifted,put,if_neg hai,if_neg hbi]
  linarith only [pow_le_pow_left₀ hd.le (hmin a b hab) 2,sq_nonneg (dist (x i) (x j))]

lemma sparse_of_missing (hd : 0 < dist (x i) (x j)) (hu : dist (x i) (x j) ≤ 22/25)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (hno : ¬ Triple x i j) : Sparse (rest i j) (scaleAt x i j) := by
  let m := (2:ℝ) ^ ((↑(6:ℕ) : ℝ)⁻¹)
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  have hm6 : m^6 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have hl : 28/25 < m := lt_of_not_ge fun h => by
    linarith only [pow_le_pow_left₀ hm.le h 6,hm6]
  have hn : ¬ Touch (shifted x i j) (univ.erase j) m := by
    rintro ⟨p,hp,ht⟩
    exact hno ⟨p,m,hm,hm6,hp,ht⟩
  have hs (a) (ha : a ∈ rest i j) : a ∈ univ.erase j :=
    mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_univ _⟩
  have h (a) (ha : a ∈ rest i j) (b) (hb : b ∈ rest i j)
      (he : dist (scaleAt x i j a) (scaleAt x i j b) ≤ 87/50) :
      dist (shifted x i j a) (shifted x i j b)^2 ≤ 7569/2500*dist (x i) (x j)^2 := by
    rw [scaleAt,scaleAt,dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← div_eq_inv_mul,div_le_iff₀ hd] at he
    simp only [shifted,put,if_neg (mem_erase.mp (mem_erase.mp ha).2).1,
      if_neg (mem_erase.mp (mem_erase.mp hb).2).1]
    linarith only [pow_le_pow_left₀ dist_nonneg he 2]
  intro a ha b hb c hc hab hac hbc h1 h2 h3
  exact no_short_triangle hd (by linarith only [hu,hl] : 14/11*dist (x i) (x j) ≤ m)
    hn (sep_shift hd hmin) (hs a ha) (hs b hb) (hs c hc) hab hac hbc
      (h a ha b hb h1) (h a ha c hc h2) (h b hb c hc h3)

/-! Inversion of balls of radius 0.87. In the absence of a free triple
these balls have multiplicity at most two. A single clipped volume then
suffices for the sparse comparison. -/

def wide (x : Pt) :=
  let u := (‖x‖^2-(87/100)^2)⁻¹
  ball (u • x) (u*(87/100)) ∩ ball 0 (27/25)

lemma wide_pos {x : Pt} (h : 1 ≤ ‖x‖) : 0 < ‖x‖^2-(87/100)^2 := by
  linarith only [one_le_pow₀ h (n := 2)]

lemma wide_overlap {x y p : Pt} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖)
    (h : p ∈ wide x) (h' : p ∈ wide y) : dist x y ≤ 87/50 := by
  let u := (‖x‖^2-(87/100)^2)⁻¹
  let v := (‖y‖^2-(87/100)^2)⁻¹
  have hu : 0 < u := inv_pos.mpr (wide_pos hx)
  have hv : 0 < v := inv_pos.mpr (wide_pos hy)
  have hp : u*(‖x‖^2-(87/100)^2) = 1 := inv_mul_cancel₀ (wide_pos hx).ne'
  have hq : v*(‖y‖^2-(87/100)^2) = 1 := inv_mul_cancel₀ (wide_pos hy).ne'
  by_contra! hlt
  have hd : u*(87/100)+v*(87/100) ≤ dist (u • x) (v • y) := by
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    have h2 := pow_le_pow_left₀ (by norm_num) hlt.le 2
    rw [dist_eq_norm,norm_sub_sq_real] at h2
    rw [dist_eq_norm,norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,
      real_inner_smul_right,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hv]
    linear_combination u*v*h2 - (u-v)*hp + (u-v)*hq
  exact (Set.disjoint_left.mp (ball_disjoint_ball hd)) h.1 h'.1

lemma wide_budget {y : Fin N → Pt} (hs : Sparse s y) (hr : ∀ k ∈ s, 1 ≤ ‖y k‖) :
    (∑ k ∈ s, 6/Real.pi * volume.real (wide (y k))) ≤ 16*(27/25:ℝ)^3 := by
  classical
  let C := ball (0 : Pt) (27/25)
  let F := fun k => (wide (y k)).indicator (fun _ => (1:ℝ))
  have hpoint (p : Pt) : (∑ k ∈ s, F k p) ≤ C.indicator (fun _ => (2:ℝ)) p := by
    let t := s.filter fun k => p ∈ wide (y k)
    have he : ∑ k ∈ s, F k p = t.card := by
      unfold F t
      simp only [Set.indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [he]
    by_cases hp : p ∈ C
    · rw [Set.indicator_of_mem hp]
      have ht : t.card ≤ 2 := by
        by_contra! h
        obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
        obtain ⟨ha,ha'⟩ := mem_filter.mp ha
        obtain ⟨hb,hb'⟩ := mem_filter.mp hb
        obtain ⟨hc,hc'⟩ := mem_filter.mp hc
        exact hs a ha b hb c hc hab hac hbc
          (wide_overlap (hr _ ha) (hr _ hb) ha' hb') (wide_overlap (hr _ ha) (hr _ hc) ha' hc')
          (wide_overlap (hr _ hb) (hr _ hc) hb' hc')
      exact_mod_cast ht
    · have ht : t = ∅ := eq_empty_of_forall_notMem fun k hk => hp (mem_filter.mp hk).2.2
      rw [ht,card_empty,Nat.cast_zero,Set.indicator_of_notMem hp]
  have hmeas (k : Fin N) : MeasurableSet (wide (y k)) :=
    measurableSet_ball.inter measurableSet_ball
  have hf (k : Fin N) (_ : k ∈ s) : Integrable (F k) volume :=
    (integrable_indicator_iff (hmeas k)).mpr
      (integrableOn_const (measure_ne_top_of_subset Set.inter_subset_right measure_ball_ne_top))
  have hg : Integrable (C.indicator (fun _ => (2:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top)
  have h := integral_mono (integrable_finsetSum s hf) hg hpoint
  rw [integral_finsetSum s hf,integral_indicator measurableSet_ball,setIntegral_const] at h
  unfold F at h
  simp only [integral_indicator (hmeas _),setIntegral_const,smul_eq_mul,mul_one] at h
  rw [← mul_sum]
  have he := ball_vol (0 : Pt) (by norm_num : (0:ℝ) < 27/25)
  linarith only [he,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6/Real.pi)]

/-- Extension of R3.lens_integral allowing either radius to be larger. -/
lemma clip_integral {R a d : ℝ} (hR : a - R < d)
    (h1 : R-a < d) (h2 : d < R+a) (g : ℝ → ℝ) (hi : Integrable g)
    (hn : ∀ t, 0 ≤ g t) (h : ∀ t c, c ≤ a^2-(t-d)^2 → c ≤ R^2-t^2 → Real.pi*c ≤ g t) :
    (R+a-d)^2 * (d^2+2*d*(R+a)-3*(R-a)^2) / (2*d) ≤
      6 / Real.pi * ∫ t, g t := by
  let m := (d^2+R^2-a^2)/(2*d)
  have hd : 0 < d := by linarith only [hR,h1]
  have hm : 2*d*m = d^2+R^2-a^2 := mul_div_cancel₀ _ (by positivity)
  have hl : d-a ≤ m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    rw [hm]
    linarith only [sq_le_sq' (by linarith : -R ≤ d-a) (by linarith : d-a ≤ R)]
  have hr : m ≤ R := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    rw [hm]
    linarith only [sq_le_sq' (by linarith : -a ≤ d-R) (by linarith : d-R ≤ a)]
  have ha' : ∫ t in (d-a)..m, Real.pi*(a^2-(t-d)^2) ≤ ∫ t in (d-a)..m, g t := by
    apply intervalIntegral.integral_mono_on hl (Continuous.intervalIntegrable (by fun_prop) _ _)
      hi.intervalIntegrable
    intro t ht
    apply h t _ le_rfl
    linarith only [hm, mul_le_mul_of_nonneg_left ht.2 hd.le]
  have hR' : ∫ t in m..R, Real.pi*(R^2-(t-0)^2) ≤ ∫ t in m..R, g t := by
    apply intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _)
      hi.intervalIntegrable
    intro t ht
    rw [sub_zero]
    apply h t _ _ le_rfl
    linarith only [hm, mul_le_mul_of_nonneg_left ht.1 hd.le]
  have hs := add_le_add ha' hR'
  rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_of_le (hl.trans hr), disk_integral, disk_integral] at hs
  have hp := Real.pi_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall hn))) (by positivity : 0 ≤ 6 / Real.pi))
  apply le_of_eq
  unfold m
  field_simp
  ring

lemma clip :
  ∀ (x : EuclideanSpace ℝ (Fin 3)) (R a : ℝ), 0 < a → 0 < R → a - R < ‖x‖ →
    R - a < ‖x‖ → ‖x‖ < R + a →
    (R + a - ‖x‖)^2 * (‖x‖^2 + 2*‖x‖*(R+a) - 3*(R-a)^2) / (2*‖x‖) ≤
      6 / Real.pi * volume.real (ball x a ∩ ball 0 R) := by
  intro x R a ha hp hR h1 h2
  obtain ⟨f,hf,hd⟩ := axis x
  let S := ball x a ∩ ball 0 R
  let s := f ⁻¹' S
  let T := fun t : ℝ => (fun w => (t,w)) ⁻¹' s
  have hm : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have hs : volume s ≠ ⊤ :=
    (hf.measure_preimage hm.nullMeasurableSet).trans_ne
      (measure_ne_top_of_subset Set.inter_subset_left measure_ball_ne_top)
  have hv := fubini s (hm.preimage hf.measurable) hs
  rw [← hf.measureReal_preimage hm.nullMeasurableSet, hv.2]
  apply clip_integral hR h1 h2 _ hv.1 (fun _ => measureReal_nonneg)
  intro t c hc hc'
  have ht : volume (T t) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (measure_ball_ne_top (x := 0) (r := R))
    intro w hw
    have h : dist (f (t,w)) 0 < R := hw.2
    rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hp.le]
    have hsq := (sq_lt_sq₀ dist_nonneg hp.le).mpr h
    rw [(hd t w).2] at hsq
    exact (le_add_of_nonneg_left (sq_nonneg t)).trans_lt hsq
  apply disk_lower _ ht
  intro w hw
  change f (t,w) ∈ S
  constructor
  · rw [mem_ball, ← sq_lt_sq₀ dist_nonneg ha.le, (hd t w).1]
    linarith only [hc, hw]
  · rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hp.le, (hd t w).2]
    linarith only [hc', hw]

/-- The three radial envelopes use a chord in Q*r⁶ up to 2, followed by
the tangent bound on the slope. -/
def sbase (r : ℝ) := Q*r^6-1+27/512*(Q*r^6-2)/r^2
def sA (r : ℝ) := sbase r + (613/1000-17/100*Q*r^6)
def sB (r : ℝ) := sbase r + 302/1000/r*(271/100-17/20*Q*r^6)
def sC (r : ℝ) := sbase r + (332/1000+101/1000*Q*r^5)
def wideSupply (r : ℝ) :=
  58625/658503*((2700*r-151)^2*
    (6136841061+6978340300*r-552690000*r^2-2187000000*r^3)/(7812500000*r*(100*r+87)^3))

lemma interval_parameter {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    ∃ z : ℝ, 0 ≤ z ∧ x = (a+b*z)/(1+z) := by
  let z := (x-a)/(b-x)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  refine ⟨z,hz,?_⟩
  rw [eq_div_iff (by positivity)]
  have h : z*(b-x) = x-a := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
  linear_combination -h

set_option maxHeartbeats 4000000 in
lemma wideA {r : ℝ} (hr : 1 ≤ r) (hs : r < 4849/2700) :
    sA r ≤ wideSupply r * r^12 := by
  rcases lt_or_ge r (23/20) with h|h
  · obtain ⟨z,hz,rfl⟩ := interval_parameter hr h
    apply sub_nonneg.mp
    unfold sA sbase wideSupply Q
    field_simp
    ring_nf
    positivity
  · obtain ⟨z,hz,rfl⟩ := interval_parameter h hs
    apply sub_nonneg.mp
    unfold sA sbase wideSupply Q
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 4000000 in
lemma wideB {r : ℝ} (hr : 1 ≤ r) (hs : r < 4849/2700) :
    sB r ≤ wideSupply r * r^12 := by
  rcases lt_or_ge r (23/20) with h|h
  · obtain ⟨z,hz,rfl⟩ := interval_parameter hr h
    apply sub_nonneg.mp
    unfold sB sbase wideSupply Q
    field_simp
    ring_nf
    positivity
  · obtain ⟨z,hz,rfl⟩ := interval_parameter h hs
    apply sub_nonneg.mp
    unfold sB sbase wideSupply Q
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 4000000 in
lemma wideC {r : ℝ} (hr : 1 ≤ r) (hs : r < 4849/2700) :
    sC r ≤ wideSupply r * r^12 := by
  rcases lt_or_ge r (23/20) with h|h
  · obtain ⟨z,hz,rfl⟩ := interval_parameter hr h
    apply sub_nonneg.mp
    unfold sC sbase wideSupply Q
    field_simp
    ring_nf
    positivity
  · obtain ⟨z,hz,rfl⟩ := interval_parameter h hs
    apply sub_nonneg.mp
    unfold sC sbase wideSupply Q
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 4000000 in
lemma wideTail {r : ℝ} (hr : 4849/2700 ≤ r) :
    sC r ≤ 469/1000*((r^2-(87/100)^2)⁻¹)^3 * r^12 := by
  let z := r-4849/2700
  have hz : 0 ≤ z := sub_nonneg.mpr hr
  have he : r = z+4849/2700 := by unfold z; ring
  have hp : 0 < (z+4849/2700)^2-(87/100)^2 := by nlinarith
  apply sub_nonneg.mp
  rw [he]
  unfold sC sbase Q
  generalize ht : (z+4849/2700)^2-(87/100)^2 = t at hp ⊢
  field_simp
  subst t
  ring_nf
  positivity

def slopeG (w : ℝ) := (w^6)⁻¹ - 1 + 16/3*(w-1)
def slopeH (w : ℝ) := 1 - (w^3)⁻¹ - 8/3*(w-1)

lemma leftG {w : ℝ} (hl : 87/100 ≤ w) (hu : w ≤ 1) :
    slopeG w ≤ 613/1000 := by
  rcases hu.eq_or_lt with rfl|h
  · norm_num [slopeG]
  obtain ⟨z,hz,rfl⟩ := interval_parameter hl h
  apply sub_nonneg.mp
  unfold slopeG
  field_simp
  ring_nf
  positivity

lemma leftH {w : ℝ} (hl : 87/100 ≤ w) (hu : w ≤ 1) :
    slopeG w + 2*slopeH w ≤ 273/1000 := by
  rcases hu.eq_or_lt with rfl|h
  · norm_num [slopeG,slopeH]
  obtain ⟨z,hz,rfl⟩ := interval_parameter hl h
  apply sub_nonneg.mp
  unfold slopeG slopeH
  field_simp
  ring_nf
  positivity

lemma leftFar {w : ℝ} (hl : 55/64 ≤ w) (hu : w ≤ 1) :
    slopeG w + 2*slopeH w ≤ 332/1000 := by
  rcases hu.eq_or_lt with rfl|h
  · norm_num [slopeG,slopeH]
  obtain ⟨z,hz,rfl⟩ := interval_parameter hl h
  apply sub_nonneg.mp
  unfold slopeG slopeH
  field_simp
  ring_nf
  positivity

lemma rightG {w : ℝ} (hl : 1 ≤ w) (hu : w ≤ 651/500) :
    slopeG w ≤ 271/100*(w-1) := by
  rcases hu.eq_or_lt with rfl|h
  · norm_num [slopeG]
  obtain ⟨z,hz,rfl⟩ := interval_parameter hl h
  apply sub_nonneg.mp
  unfold slopeG
  field_simp
  ring_nf
  positivity

lemma rightH {w : ℝ} (hl : 1 ≤ w) (hu : w ≤ 651/500) :
    slopeG w + 2*slopeH w ≤ w-1 := by
  rcases hu.eq_or_lt with rfl|h
  · norm_num [slopeG,slopeH]
  obtain ⟨z,hz,rfl⟩ := interval_parameter hl h
  apply sub_nonneg.mp
  unfold slopeG slopeH
  field_simp
  ring_nf
  positivity

lemma farH {w : ℝ} (hw : 0 < w) : slopeH w ≤ (w-1)/3 := by
  have he : (w-1)/3 - slopeH w = (w-1)^2*(3*w^2+2*w+1)/w^3 := by
    unfold slopeH
    field_simp
    ring
  rw [← sub_nonneg,he]
  positivity

lemma sparse_shape {r w : ℝ} (hr : 1 ≤ r)
    (hl : 55/64+(9/64)^2/r^2 ≤ w) (hu : w ≤ 1+302/1000/r) :
    let V := sbase r + (slopeG w + Q*r^6*slopeH w)
    V ≤ sC r ∨ (r < 4849/2700 ∧ (V ≤ sA r ∨ V ≤ sB r)) := by
  intro V
  have hr' := zero_lt_one.trans_le hr
  have hw : 55/64 ≤ w := by linarith only [hl,show 0 ≤ (9/64:ℝ)^2/r^2 by positivity]
  have hw' : w ≤ 651/500 := by
    linarith only [hu,div_le_self (by norm_num : (0:ℝ) ≤ 302/1000) hr]
  have hq : 0 < Q := by norm_num [Q]
  have hq' : 0 ≤ Q*r^6 := by positivity
  rcases le_total 2 (Q*r^6) with h|h
  · left
    have h0 : slopeG w+2*slopeH w ≤ 332/1000 := by
      rcases le_total w 1 with h1|h1
      · exact leftFar hw h1
      · linarith only [rightH h1 hw',hw']
    have h1 : slopeH w ≤ 101/1000/r := by
      have he : w-1 ≤ 303/1000/r := by
        have he := div_le_div_of_nonneg_right (by norm_num : (302:ℝ)/1000 ≤ 303/1000) hr'.le
        linarith only [hu,he]
      linarith only [farH (by linarith only [hw] : 0 < w),he,
        (show 303/1000/r = 3*(101/1000/r) by ring)]
    have h2 : Q*r^6*(101/1000/r) = 101/1000*Q*r^5 := by field_simp
    unfold V sC
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h),h2,h0,
      show 0 ≤ 101/1000/r by positivity]
  have hs : r < 13/10 := by
    by_contra! hn
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn 6) hq.le
    exact (by norm_num [Q] : (2:ℝ) < Q*(13/10)^6).not_ge (he.trans h)
  right
  refine ⟨by linarith only [hs],?_⟩
  rcases le_total w 1 with h1|h1
  · left
    have h2 : 87/100 ≤ w := by
      have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ (9/64)^2)
        (by positivity) (pow_le_pow_left₀ hr'.le hs.le 2)
      linarith only [he,hl]
    unfold V sA
    linarith only [mul_le_mul_of_nonneg_left (leftG h2 h1) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (leftH h2 h1) hq']
  · right
    have hn : 0 ≤ 271/100-17/20*Q*r^6 := by linarith only [h]
    unfold V sB
    linarith only [mul_le_mul_of_nonneg_left (rightG h1 hw') (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (rightH h1 hw') hq', mul_le_mul_of_nonneg_right
        (show w-1 ≤ 302/1000/r by linarith only [hu]) hn,
      mul_nonneg hq' (sub_nonneg.mpr h1)]

lemma sparse_component {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ r+1) :
    let V := component Q (3/4) r s * r^12
    V ≤ sC r ∨ (r < 4849/2700 ∧ (V ≤ sA r ∨ V ≤ sB r)) := by
  have hr' := zero_lt_one.trans_le hr
  let w := radiusSq r s/r^2
  have hl : 55/64+(9/64)^2/r^2 ≤ w := by
    unfold w radiusSq
    field_simp
    linarith only [one_le_pow₀ hs (n := 2)]
  have hu : w ≤ 1+302/1000/r := by
    unfold w radiusSq
    field_simp
    linarith only [pow_le_pow_left₀ (zero_le_one.trans hs) hsr 2,hr]
  have hw : 0 < w := lt_of_lt_of_le (by positivity) hl
  have he : component Q (3/4) r s * r^12 = sbase r + (slopeG w + Q*r^6*slopeH w) := by
    have h : radiusSq r s = w*r^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hr'.ne')).symm
    have h' : (r^2+1-s^2)/2 = (r^2+(9/64)^2-w*r^2)/(2*(9/64)) := by
      unfold radiusSq at h
      field_simp
      linarith only [h]
    unfold component sbase slopeG slopeH
    rw [h,h']
    field_simp
    ring
  dsimp only
  rw [he]
  exact sparse_shape hr hl hu

lemma supply_clip (x : Pt) (hr : 1 ≤ ‖x‖) (hs : ‖x‖ < 4849/2700) :
    wideSupply ‖x‖ ≤ 58625/658503 * (6/Real.pi * volume.real (wide x)) := by
  let u := (‖x‖^2-(87/100)^2)⁻¹
  have hx := wide_pos hr
  have hu : 0 < u := inv_pos.mpr hx
  have hr' := zero_lt_one.trans_le hr
  have he : ‖u • x‖ = u*‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hu]
  have h₀ : u*(87/100)-27/25 < ‖u • x‖ := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hr hu.le,hu]
  have h₁ : 27/25-u*(87/100) < ‖u • x‖ := by
    rw [he]
    unfold u
    generalize ht' : ‖x‖^2-(87/100)^2 = t at hx ⊢
    field_simp
    subst t
    linarith only [mul_pos (sub_pos.mpr hs) (by positivity : 0 < ‖x‖+87/100)]
  have h₂ : ‖u • x‖ < 27/25+u*(87/100) := by
    rw [he]
    unfold u
    generalize ht' : ‖x‖^2-(87/100)^2 = t at hx ⊢
    field_simp
    subst t
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (by linarith only [hr] : 0 ≤ ‖x‖-87/100),hr]
  have h := clip (u • x) (27/25) (u*(87/100)) (by positivity) (by norm_num) h₀ h₁ h₂
  rw [he] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 58625/658503))
  apply le_of_eq
  unfold wideSupply u
  generalize ht : ‖x‖^2-(87/100)^2 = t at hx ⊢
  field_simp
  subst t
  ring

lemma wide_majorant (x : Pt) {s : ℝ} (hr : 1 ≤ ‖x‖) (hs : 1 ≤ s) (hsr : s ≤ ‖x‖+1) :
    component Q (3/4) ‖x‖ s ≤ 58625/658503 * (6/Real.pi * volume.real (wide x)) := by
  have hr' := zero_lt_one.trans_le hr
  apply le_of_mul_le_mul_right _ (pow_pos hr' 12)
  have h := sparse_component hr hs hsr
  rcases lt_or_ge ‖x‖ (4849/2700) with ht|ht
  · apply le_trans _ (mul_le_mul_of_nonneg_right (supply_clip x hr ht) (pow_pos hr' 12).le)
    rcases h with h|⟨_,h|h⟩
    · exact h.trans (wideC hr ht)
    · exact h.trans (wideA hr ht)
    · exact h.trans (wideB hr ht)
  let u := (‖x‖^2-(87/100)^2)⁻¹
  have hx := wide_pos hr
  have hu : 0 < u := inv_pos.mpr hx
  have hsub : ball (u • x) (u*(87/100)) ⊆ ball 0 (27/25) := by
    apply ball_subset_ball'
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    unfold u
    generalize ht' : ‖x‖^2-(87/100)^2 = t at hx ⊢
    field_simp
    subst t
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (by positivity : 0 ≤ ‖x‖+87/100)]
  have hvol : 6/Real.pi * volume.real (wide x) = 8*(u*(87/100))^3 := by
    unfold wide
    rw [Set.inter_eq_self_of_subset_left hsub,ball_vol _ (by positivity)]
  rw [hvol]
  refine le_trans (b := 469/1000*u^3*‖x‖^12) ?_ ?_
  · exact (h.resolve_right fun he => ht.not_gt he.1).trans (wideTail ht)
  · exact le_of_eq (by ring)

lemma sparse_row (hd : 0 < dist (x i) (x j))
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (hs : Sparse (rest i j) (scaleAt x i j)) :
    row x i j Q (3/4) < threshold Q (3/4) (1/2) := by
  have hdist (k) : ‖scaleAt x i j k‖ = dist (x i) (x k)/dist (x i) (x j) := by
    rw [scaleAt,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm,
      dist_comm (x k),div_eq_inv_mul]
  have hr (k) (hk : k ∈ rest i j) : 1 ≤ ‖scaleAt x i j k‖ := by
    rw [hdist]
    exact (one_le_div hd).mpr (hmin _ _ (mem_erase.mp (mem_erase.mp hk).2).1.symm)
  calc
    _ ≤ ∑ k ∈ rest i j, 58625/658503 * (6/Real.pi * volume.real (wide (scaleAt x i j k))) := by
      refine sum_le_sum fun k hk => ?_
      rw [← hdist]
      apply wide_majorant _ (hr k hk)
      · exact (one_le_div hd).mpr (hmin _ _ (mem_erase.mp hk).1.symm)
      · rw [hdist]
        have h := dist_triangle (x j) (x i) (x k)
        rw [dist_comm (x j) (x i)] at h
        field_simp
        linarith only [h]
    _ ≤ 58625/658503 * (16*(27/25:ℝ)^3) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (wide_budget hs hr) (by norm_num)
    _ < _ := by norm_num [threshold,Q]

lemma test_of_missing (hd : 0 < dist (x i) (x j)) (hu : dist (x i) (x j) ≤ 22/25)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (hno : ¬ Triple x i j) : Test x i j (3/4) (1/2) := by
  have h := sparse_of_missing hd hu hmin hno
  have h₁ := sparse_row hd hmin h
  have h' : Sparse (rest j i) (scaleAt x j i) := by
    rw [show rest j i = rest i j from erase_right_comm]
    have he (a b) : dist (scaleAt x j i a) (scaleAt x j i b) =
        dist (scaleAt x i j a) (scaleAt x i j b) := by
      simp only [scaleAt,dist_smul₀,dist_sub_right,dist_comm (x j) (x i)]
    intro a ha b hb c hc hab hac hbc
    rw [he,he,he]
    exact h a ha b hb c hc hab hac hbc
  rw [dist_comm (x i) (x j)] at hd hmin
  unfold Test
  linarith only [h₁,sparse_row hd hmin h']

lemma triples_of_failed_test (hd : 0 < dist (x i) (x j)) (hu : dist (x i) (x j) ≤ 22/25)
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (ht : ¬ Test x i j (3/4) (1/2)) : Triple x i j ∧ Triple x j i := by
  constructor
  · by_contra h
    exact ht (test_of_missing hd hu hmin h)
  · by_contra h
    rw [dist_comm (x i) (x j)] at hd hu hmin
    apply ht
    unfold Test
    rw [add_comm]
    exact test_of_missing hd hu hmin h

/-! Dense comparison. We count a site with squared distance below 1/6
twice in the variance inequality. This proves the improved local weight
without estimating the centroid. We use ordinary inversion for the tail
and integrate the local inequality only over finitely many rings. -/

/-- Local weight used in the meridian estimate. -/
def kernel (v : ℝ) := max 0 (max (1-2*v) (min 1 (4/3-4*v)))
def coeff (v : ℝ) : ℝ := if v < 1/6 then 2 else if v < 1/2 then 1 else 0

set_option maxHeartbeats 1000000 in
lemma kernel_hinges (v : ℝ) (hv : 0 ≤ v) :
    kernel v = 2*max (1/2-v) 0 + 2*max (1/6-v) 0 - 4*max (1/12-v) 0 := by
  unfold kernel
  simp only [max_def,min_def]
  split_ifs <;> linarith

lemma coeff_nn (v : ℝ) : 0 ≤ coeff v := by unfold coeff; split_ifs <;> norm_num

lemma variance_bound (x : Fin N → Pt) (s : Finset (Fin N))
    (d : Fin N → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (x i) (x j)) :
    let S := ∑ i ∈ s, d i
    S * (∑ i ∈ s, d i*(1-2*‖x i‖^2)) ≤ ∑ i ∈ s, d i ^ 2 := by
  intro S
  let c := ∑ i ∈ s, d i • x i
  have h (i) (hi : i ∈ s) : ∑ j ∈ s, d i*d j*(1-dist (x i) (x j)^2) ≤ d i^2 := by
    rw [← add_sum_erase _ _ hi,dist_self]
    have ht : ∑ j ∈ s.erase i, d i*d j*(1-dist (x i) (x j)^2) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hd i) (hd j))
        (sub_nonpos.mpr (one_le_pow₀ (hx i hi j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm)))
    linarith only [ht]
  have he (i j : Fin N) :
      d i*d j*(1-dist (x i) (x j)^2) =
        d i*(1/2-‖x i‖^2)*d j + d i*(d j*(1/2-‖x j‖^2)) +
          2*⟪d i • x i,d j • x j⟫ := by
    rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
    ring
  have hh := sum_le_sum h
  simp only [he,sum_add_distrib,← mul_sum,← sum_mul,← inner_sum,← sum_inner] at hh
  have ha : ∑ i ∈ s, d i * (1-2*‖x i‖^2) = 2*∑ i ∈ s, d i * (1/2-‖x i‖^2) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [ha]
  unfold S
  have hpos : 0 ≤ ⟪c,c⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  unfold c at hpos
  linarith only [hh,hpos]

lemma exists_pos_of_sum_pos {s : Finset (Fin N)} {f : Fin N → ℝ}
    (hp : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! h
  exact hp.not_ge (sum_nonpos h)

lemma dpos {v : ℝ} (hk : 0 < kernel v) : 1 ≤ coeff v := by
  have hl : v < 1/2 := by
    by_contra! h
    unfold kernel at hk
    exact hk.not_ge (max_le le_rfl (max_le (by linarith only [h])
      ((min_le_right _ _).trans (by linarith only [h]))))
  unfold coeff
  rw [if_pos hl]
  split <;> norm_num

lemma kernel_packing (x : Fin N → Pt) (s : Finset (Fin N))
    (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (x i) (x j)) :
    (∑ i ∈ s, kernel (‖x i‖^2)) ≤ 1 := by
  let d := fun i => coeff (‖x i‖^2)
  let S := ∑ i ∈ s, d i
  have hd (i) : 0 ≤ d i := coeff_nn _
  have hv := variance_bound x s d hd hx
  by_contra! h
  have large (i) (hi : i ∈ s) (hdi : d i = 2) : 3 ≤ S := by
    have hp : 0 < ∑ j ∈ s.erase i, kernel (‖x j‖^2) := by
      rw [← add_sum_erase _ _ hi] at h
      have hle : kernel (‖x i‖^2) ≤ 1 := by
        unfold kernel
        exact max_le zero_le_one (max_le (sub_le_self _ (by positivity)) (min_le_left _ _))
      linarith only [h,hle]
    obtain ⟨j,hj,hk⟩ := exists_pos_of_sum_pos hp
    have h1 : 1 ≤ d j := dpos hk
    unfold S
    rw [← add_sum_erase _ _ hi,hdi]
    linarith only [single_le_sum (f := d) (fun a _ => hd a) hj,h1]
  have hi (i) (hi : i ∈ s) :
      S*kernel (‖x i‖^2) ≤ S*(d i*(1-2*‖x i‖^2)) + d i - d i^2 := by
    have hn : 0 ≤ S := sum_nonneg fun i _ => hd i
    by_cases ht : ‖x i‖^2 < 1/6
    · have he : d i = 2 := if_pos ht
      have ht' : kernel (‖x i‖^2) ≤ 4/3-4*‖x i‖^2 := by
        unfold kernel
        exact max_le (by linarith only [ht]) (max_le (by linarith only [ht]) (min_le_right _ _))
      rw [he]
      linarith only [large i hi he,mul_le_mul_of_nonneg_left ht' hn]
    by_cases ht' : ‖x i‖^2 < 1/2
    · have he : d i = 1 := by simp only [d,coeff,if_neg ht,ht',if_true]
      have hle : kernel (‖x i‖^2) ≤ 1-2*‖x i‖^2 := by
        unfold kernel
        exact max_le (by linarith only [ht']) (max_le le_rfl
          ((min_le_right _ _).trans (by linarith only [ht])))
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left hle hn]
    · have he : d i = 0 := by simp only [d,coeff,if_neg ht,ht',if_false]
      have hh : kernel (‖x i‖^2) = 0 := by
        unfold kernel
        exact max_eq_left (max_le (by linarith only [ht'])
          ((min_le_right _ _).trans (by linarith only [ht'])))
      rw [he,hh]
      ring_nf
      exact le_rfl
  have hp : 0 < S := by
    obtain ⟨i,hi,hk⟩ := exists_pos_of_sum_pos (zero_lt_one.trans h)
    apply lt_of_lt_of_le _ (single_le_sum (f := d) (fun a _ => hd a) hi)
    exact zero_lt_one.trans_le (dpos hk)
  have hsum := sum_le_sum hi
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum] at hsum
  have hz := mul_lt_mul_of_pos_left h hp
  unfold S at hsum hz
  dsimp only at hv
  linarith only [hsum,hz,hv]

section
open Real Submodule

def cyl (h a t : ℝ) : Pt := WithLp.toLp 2 ![h*cos t, h*sin t, a]
def axisPt (a : ℝ) : Pt := cyl 0 a 0

lemma cyl_dist (h a t r z u : ℝ) :
    dist (cyl h a t) (cyl r z u)^2 =
      (h-r)^2+(a-z)^2+2*h*r*(1-cos (t-u)) := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,cos_sub]
  simp [cyl,Real.norm_eq_abs,sq_abs]
  linear_combination h^2 * (sin_sq_add_cos_sq t) + r^2 * (sin_sq_add_cos_sq u)

lemma cyl_axis (r z u a : ℝ) : dist (cyl r z u) (axisPt a)^2 = r^2+(z-a)^2 := by
  rw [axisPt,cyl_dist]
  ring

def average (r z h a : ℝ) :=
  (∫ t in (0:ℝ)..(2*π), kernel ((h-r)^2+(a-z)^2+2*h*r*(1-cos t)))/(2*π)


lemma cyl_exists (p : Pt) : ∃ r z u, 0 ≤ r ∧ p = cyl r z u := by
  let c : ℂ := ⟨p 0,p 1⟩
  refine ⟨‖c‖,p 2,c.arg,norm_nonneg _,?_⟩
  ext k
  fin_cases k
  · exact (Complex.norm_mul_cos_arg c).symm
  · exact (Complex.norm_mul_sin_arg c).symm
  · rfl

def onRing (x : Pt) (h a : ℝ) :=
  (∫ t in (0:ℝ)..(2*π), kernel (dist (cyl h a t) x ^ 2))/(2*π)

lemma ring_cyl (h a r z u : ℝ) : onRing (cyl r z u) h a = average r z h a := by
  let f := fun t => kernel ((h-r)^2+(a-z)^2+2*h*r*(1-cos t))
  have hp : Function.Periodic f (2*π) := by
    intro t
    unfold f
    rw [cos_add_two_pi]
  unfold onRing
  simp only [cyl_dist]
  change (∫ t in (0:ℝ)..(2*π), f (t-u))/(2*π) = (∫ t in (0:ℝ)..(2*π), f t)/(2*π)
  rw [intervalIntegral.integral_comp_sub_right,show 2*π-u = (0-u)+2*π by ring,
    hp.intervalIntegral_add_eq (0-u) 0,zero_add]

lemma cont_ring (x : Pt) (h a : ℝ) :
    Continuous (fun t => kernel (dist (cyl h a t) x ^ 2)) := by
  obtain ⟨r,z,u,_,rfl⟩ := cyl_exists x
  simp only [cyl_dist,kernel]
  fun_prop

lemma ring_nn (x : Pt) (h a : ℝ) : 0 ≤ onRing x h a := by
  apply div_nonneg _ (by positivity : 0 ≤ 2*π)
  apply intervalIntegral.integral_nonneg (by positivity)
  exact fun _ _ => le_max_left _ _

lemma ring_budget (y : Fin N → Pt) (s : Finset (Fin N))
    (hy : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j)) (h a : ℝ) :
    ∑ k ∈ s, onRing (y k) h a ≤ 1 := by
  let f := fun k t => kernel (dist (cyl h a t) (y k)^2)
  have hf (k) (_ : k ∈ s) : IntervalIntegrable (f k) volume 0 (2*π) :=
    (cont_ring (y k) h a).intervalIntegrable _ _
  have he (t : ℝ) : ∑ k ∈ s, f k t ≤ 1 := by
    have H := kernel_packing (fun k => cyl h a t - y k) s (by
      intro i _ j _ hij
      rw [dist_sub_left]
      exact hy _ _ hij)
    simpa only [f,dist_eq_norm] using H
  have hc : Continuous (fun t => ∑ k ∈ s, f k t) :=
    continuous_finsetSum _ fun k _ => cont_ring (y k) h a
  unfold onRing
  rw [← sum_div,div_le_iff₀ (by positivity : 0 < 2*π),← intervalIntegral.integral_finsetSum hf]
  apply (intervalIntegral.integral_mono_on (by positivity) (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun t _ => he t)).trans
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact le_of_eq (by ring)
end

def mult : ℝ := 6*9394610392/2^36

lemma dense_remainder {w : ℝ} (hw : 4/5 ≤ w) : D₆ w ≤ 20*D₃ w := by
  have hw' : 0 < w := by linarith only [hw]
  let z := w-4/5
  have hz : 0 ≤ z := sub_nonneg.mpr hw
  have he : (20*D₃ w-D₆ w)*w^6 =
      (5*z-1)^2*(168750*z^5+784375*z^4+1480000*z^3+1394625*z^2+644350*z+111571)/78125 := by
    unfold D₃ D₆ z
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hw' 6)
  rw [← sub_nonneg,← sub_mul,he]
  positivity

lemma dense_tail {r s : ℝ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ r+1) :
    component Q mult r s ≤ Q*((r^6)⁻¹ + 7/128*(r^7)⁻¹) := by
  let w := radiusSq r s/r^2
  let t := (r^2+1-s^2)/2
  have hr' : 0 < r := by linarith only [hr]
  have hQ : 0 < Q := by norm_num [Q]
  have hw : 4/5 ≤ w := by
    unfold w radiusSq
    field_simp
    linarith only [one_le_pow₀ hs (n := 2),sq_nonneg r]
  have hw' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/5) hw
  have hq : 20 ≤ Q*r^6 := (by norm_num [Q] : (20:ℝ) ≤ Q*2^6).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr 6) hQ.le)
  have ht : -r ≤ t := by
    unfold t
    linarith only [pow_le_pow_left₀ (zero_le_one.trans hs) hsr 2]
  have he : component Q mult r s * r^12 =
      Q*r^6-1 + (Q*r^6-2)*(3*(9/64)^2 + (mult-6*(9/64))*t)/r^2 +
      (D₆ w-Q*r^6*D₃ w) := by
    have he' : radiusSq r s = w*r^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hr'.ne')).symm
    have ht' : 2*(9/64)*t = r^2+(9/64)^2-w*r^2 := by
      unfold radiusSq at he'
      unfold t
      linarith only [he']
    unfold component D₃ D₆
    rw [show (r^2+1-s^2)/2 = t from rfl]
    rw [he',show t = (r^2+(9/64)^2-w*r^2)/(2*(9/64)) by rw [← ht']; ring]
    field_simp
    ring
  have h₁ : 3*(9/64)^2+(mult-6*(9/64))*t ≤ 7/128*r := by
    unfold mult
    linarith only [ht,hr]
  have h₂ : (Q*r^6-2)*(3*(9/64)^2+(mult-6*(9/64))*t)/r^2 ≤ 7/128*Q*r^5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith only [hq] : 0 ≤ Q*r^6-2),hr']
  have h₃ := three_nonneg hw'
  have h₄ : D₆ w ≤ Q*r^6*D₃ w :=
    (dense_remainder hw).trans (mul_le_mul_of_nonneg_right hq h₃)
  apply le_of_mul_le_mul_right _ (pow_pos hr' 12)
  have h : Q*((r^6)⁻¹+7/128*(r^7)⁻¹)*r^12 = Q*r^6 + 7/128*Q*r^5 := by
    field_simp
  rw [he,h]
  linarith only [h₂,h₄]

/-- Outside 19/6 a whole inverted half-unit ball pays for one component. -/
def clipped (r : ℝ) :=
  if r ≤ 13/6 then 0 else
    (6*r-13)^2*(1083+1334*r+276*r^2-216*r^3)/(32768*r*(2*r+1)^3)

def residual (r s : ℝ) :=
  if 19/6 ≤ r then 0 else component Q mult r s - 19/40*clipped r

def extMass (x : Pt) :=
  let u := (‖x‖^2-1/4)⁻¹
  6/Real.pi * volume.real (ball (u • x) (u/2) ∩ ball 0 (3/8))

lemma ext_clip (x : Pt) (hr : 1 ≤ ‖x‖) (hu : ‖x‖ < 19/6) : clipped ‖x‖ ≤ extMass x := by
  unfold clipped
  split
  · unfold extMass
    exact mul_nonneg (by positivity) measureReal_nonneg
  rename_i hn
  have hl := lt_of_not_ge hn
  let u := (‖x‖^2-1/4)⁻¹
  have hp : 0 < ‖x‖^2-1/4 := by linarith only [one_le_pow₀ hr (n := 2)]
  have hpos := zero_lt_one.trans_le hr
  have hu' : 0 < u := inv_pos.mpr hp
  have he : ‖u • x‖ = u*‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hu']
  have ha : u/2 < 3/8 := by
    have hv := inv_anti₀ (by norm_num : 0 < (4:ℝ)) (by
      linarith only [pow_le_pow_left₀ (by norm_num) hl.le 2] : 4 ≤ ‖x‖^2-1/4)
    unfold u
    linarith only [hv]
  have h1 : 3/8-u/2 < ‖u • x‖ := by
    rw [he,sub_lt_iff_lt_add',inverted_extent hr]
    exact (lt_inv_comm₀ (by norm_num) (by linarith only [hr])).mpr (by norm_num; linarith only [hu])
  have h2 : ‖u • x‖ < 3/8+u/2 := by
    rw [he]
    unfold u
    generalize ht : ‖x‖^2-1/4 = t at hp ⊢
    field_simp
    subst t
    linarith only [mul_pos (sub_pos.mpr hl) (by linarith only [hr] : 0 < ‖x‖-1/2)]
  have h := lens (u • x) (3/8) (u/2) (by positivity) ha h1 h2
  rw [he] at h
  apply le_trans _ h
  apply le_of_eq
  unfold u
  generalize ht : ‖x‖^2-1/4 = t at hp ⊢
  field_simp
  subst t
  ring

lemma residual_bound (x : Pt) {s : ℝ} (hr : 1 ≤ ‖x‖) (hs : 1 ≤ s) (hsr : s ≤ ‖x‖+1) :
    component Q mult ‖x‖ s ≤ residual ‖x‖ s + 19/40*extMass x := by
  unfold residual
  split
  · rename_i h
    have hh : (‖x‖^6)⁻¹ ≤ extMass x := whole_ball x hr
      ((inv_le_comm₀ (by linarith only [hr]) (by norm_num)).mpr (by norm_num; linarith only [h]))
    rw [zero_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num))
    apply (dense_tail (by linarith only [h] : 2 ≤ ‖x‖) hs hsr).trans
    have hp := zero_lt_one.trans_le hr
    unfold Q
    field_simp
    linarith only [h]
  · rename_i h
    linarith only [ext_clip x hr (lt_of_not_ge h)]


/-- Radii, heights and weights in units of 2⁻²⁰, 2⁻²⁰ and 2⁻³⁶. -/
abbrev Entry := ℕ × ℕ × ℕ

def ringCost : List Entry → ℕ
  | [] => 0
  | e :: t => e.2.2 + ringCost t

def evaluateRings (f : ℝ → ℝ → ℝ) : List Entry → ℝ
  | [] => 0
  | e :: t => (e.2.2 : ℝ)/2^36 * f (e.1/2^20) (e.2.1/2^20) + evaluateRings f t

def circles (x : Pt) (h a : ℝ) := onRing x h a + onRing x h (-a)

lemma ring_total (y : Fin N → Pt) (s : Finset (Fin N))
    (hy : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j)) (t : List Entry) :
    (∑ k ∈ s, evaluateRings (circles (y k)) t) ≤ 2*(ringCost t : ℝ)/2^36 := by
  induction t with
  | nil => simp [evaluateRings,ringCost]
  | cons e t ih =>
    let h := (e.1:ℝ)/2^20
    let a := (e.2.1:ℝ)/2^20
    have hle : (∑ k ∈ s, circles (y k) h a) ≤ 2 := by
      unfold circles
      rw [sum_add_distrib]
      linarith only [ring_budget y s hy h a,ring_budget y s hy h (-a)]
    simp only [evaluateRings,ringCost,sum_add_distrib,← mul_sum,Nat.cast_add]
    unfold h a at hle
    linarith only [ih,mul_le_mul_of_nonneg_left hle (by positivity : (0:ℝ) ≤ e.2.2/2^36)]

lemma ring_total_nn (x : Pt) (t : List Entry) : 0 ≤ evaluateRings (circles x) t := by
  induction t with
  | nil => exact le_rfl
  | cons e t ih =>
    rw [evaluateRings]
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (ring_nn _ _ _) (ring_nn _ _ _))) ih

def symAvg (r z h a : ℝ) := average r z h a + average r z h (-a)

lemma symAvg_abs (r z : ℝ) : symAvg r |z| = symAvg r z := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  funext a b
  unfold symAvg average
  rw [show (b - -z)^2 = (-b-z)^2 by ring,show (-b - -z)^2 = (b-z)^2 by ring,add_comm]

/-! Coordinates use powers of two. Each pair of circles has one entry.
Its two orientations have consecutive indices in the interval certificate. -/

def coords : ℕ := 0xa4a738a376be270ed101173775444c88e64bf2011f657862c33e6614b400c9c2bed1ceb6a6246500def0259128112607f600c41c0f500000263aad00ff07bb253473637652000835f5b39065e4d660013ded27409824252c6901b956878661d7e246cc01665861848293a23ace0192a193a21f33e34b6f013abf66a162726325d1017d5f7870999c22b70301174dfa97a656e02f5800de7dd573e06fdfe56001d384e203587ea0640802faaf00c26d82e15ceb026e5297c08daf5fea2600b9ddc8a62e721f0e0301baa5f134af34deb787042cc6aef259f15dab4a0414f81400d33d9e71a500fd2414968211dd05b80389ac63d40d20dc47b604ec2a9181c2e85ca52301f3b5ef98876d9af52c0330e1dcf68a3a5ae5d20527685114bd9f5af65c07f7335d90d8565a961b0065729d30000019e1f001c09a5a19048718b821033647e334cad41838f50858a53723156f58f77f007d529da98de316ce34097ef4a4241adf158c62084de15eb3192d96fea90dfc4217b1b2361731db0c1b94feb067d11658810073f3c0da26dd14816a01b12ce71654b7958c2201fa958ca5b64f16948015f6683eb1c38554447c05efc52fd0000014319604fa1adae70dd19445df06dc968b757e075339331456ab1413b210d2ac7600b434efda6ed291ea2b043c521cc600a01183a12d221d7754134090c1a249567812810a69127ce813b37666a093f4d26a7d004c8437192c04905e8301d92534086b8591000d01817c67e73bf48e8c8d07d60d307563d3d060021aaaf7bd949b890fe7de00da799feae331cd4f900113384aa947734d3b1700f158f888b7fe4d30b70258f38b77b06d4d123007314586768faacd534b003b4cce3a9ce489fcd1028ea07e78959009661b02162ea946b831cac1f5077fca7966a246089e53009b4816fa3086c670441de1575c15d77f06abcd004773acbbce1a448ee000916ded69657ec423c71474f90295c987043053018d39cb8808e7c194d8018bed2af6e998c0d34f03da93856652c9c00000
def hitRaw (i : ℕ) := Nat.shiftRight coords (Nat.mul 80 (Nat.div i 2))
def hitH (i : ℕ) := Nat.mod (hitRaw i) 4194304
def hitA (i : ℕ) := Nat.mod (Nat.div (hitRaw i) 4194304) 4194304
def hitW (i : ℕ) := Nat.mod (Nat.div (hitRaw i) 17592186044416) 68719476736
def flipH (i : ℕ) := Nat.beq (Nat.mod i 2) 1

def circleList : ℕ → List Entry
  | 0 => []
  | n+1 => (hitH (2*n),hitA (2*n),hitW (2*n)) :: circleList n

def rings := circleList 74

lemma cost_value : ringCost rings = 120708690643 := by decide +kernel

set_option maxRecDepth 4096 in
lemma rings_cost : (ringCost rings : ℝ)/2^36 + 19/40*(8*(3/8)^3) < threshold Q mult (3/4) := by
  rw [cost_value]
  norm_num [threshold,Q,mult]

/-- One bounded, two-variable majorization. The two radii are measured
from the nearer and farther endpoints of the normalized shortest pair. -/
def Meridian : Prop :=
  ∀ r z : ℝ, 0 ≤ r → 0 ≤ z → 1 ≤ r^2+(z-1/2)^2 → r^2+(z-1/2)^2 < (19/6)^2 →
    let u := Real.sqrt (r^2+(z-1/2)^2)
    let v := Real.sqrt (r^2+(z+1/2)^2)
    residual u v + residual v u ≤ evaluateRings (symAvg r z) rings

lemma meridian_bound (H : Meridian) (x : Pt)
    (ha : 1 ≤ dist x (axisPt (1/2))) (hb : 1 ≤ dist x (axisPt (-1/2))) :
    let u := dist x (axisPt (1/2))
    let v := dist x (axisPt (-1/2))
    residual u v + residual v u ≤ evaluateRings (circles x) rings := by
  obtain ⟨r,z,t,hr,rfl⟩ := cyl_exists x
  intro u v
  have h₁ : u^2 = r^2+(z-1/2)^2 := cyl_axis _ _ _ _
  have h₂ : v^2 = r^2+(z+1/2)^2 := by
    unfold v
    rw [cyl_axis]
    ring
  change 1 ≤ u at ha
  change 1 ≤ v at hb
  have he : circles (cyl r z t) = symAvg r |z| := by
    rw [symAvg_abs]
    funext h a
    rw [circles,symAvg,ring_cyl,ring_cyl]
  have hx (a b : ℝ) (ha' : 1 ≤ a) (hab : a ≤ b)
      (h1 : a^2 = r^2+(|z|-1/2)^2) (h2 : b^2 = r^2+(|z|+1/2)^2) :
      residual a b + residual b a ≤ evaluateRings (circles (cyl r z t)) rings := by
    rcases lt_or_ge a (19/6) with h|h
    · have H' := H r |z| hr (abs_nonneg _) (h1 ▸ one_le_pow₀ ha' (n := 2))
        (h1 ▸ (sq_lt_sq₀ (zero_le_one.trans ha') (by norm_num : (0:ℝ) ≤ 19/6)).mpr h)
      dsimp only at H'
      rw [← h1,← h2,Real.sqrt_sq (zero_le_one.trans ha'),Real.sqrt_sq
        (zero_le_one.trans (ha'.trans hab))] at H'
      rwa [he]
    rw [residual,if_pos h,residual,if_pos (h.trans hab),zero_add]
    exact ring_total_nn _ _
  rcases le_total 0 z with hz|hz
  · refine hx u v ha ?_ ?_ ?_
    · apply (sq_le_sq₀ (zero_le_one.trans ha) (zero_le_one.trans hb)).mp
      linarith only [hz,h₁,h₂]
    · rwa [abs_of_nonneg hz]
    · rwa [abs_of_nonneg hz]
  · rw [add_comm]
    refine hx v u hb ?_ ?_ ?_
    · apply (sq_le_sq₀ (zero_le_one.trans hb) (zero_le_one.trans ha)).mp
      linarith only [hz,h₁,h₂]
    · rw [abs_of_nonpos hz,h₂]
      ring
    · rw [abs_of_nonpos hz,h₁]
      ring


lemma aligned (x : Fin N → Pt) (i j : Fin N) (hd : 0 < dist (x i) (x j))
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    ∃ y : Fin N → Pt, (∀ a b, a ≠ b → 1 ≤ dist (y a) (y b)) ∧
      y i = axisPt (1/2) ∧ y j = axisPt (-1/2) ∧
      ∀ a b, dist (y a) (y b) = dist (x a) (x b)/dist (x i) (x j) := by
  let u := fun k => (dist (x i) (x j))⁻¹ • (x k-x i)
  let a := axisPt (1/2)
  let b := axisPt (-1/2)
  have hu (k l) : dist (u k) (u l) = dist (x k) (x l)/dist (x i) (x j) := by
    unfold u
    rw [dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]
  have hi : u i = 0 := by simp [u]
  have hb : ‖b-a‖ = 1 := by
    rw [← dist_eq_norm,← sq_eq_sq₀ dist_nonneg zero_le_one]
    unfold b a axisPt
    rw [cyl_dist]
    ring
  have he : ‖u j‖ = ‖b-a‖ := by
    rw [hb,← dist_zero_left,← hi,hu,div_self hd.ne']
  let f := Submodule.reflection (ℝ ∙ (u j - (b-a)))ᗮ
  have hf : f (u j) = b-a := Submodule.reflection_sub he
  let y := fun k => f (u k)+a
  have he' (k l) : dist (y k) (y l) = dist (x k) (x l)/dist (x i) (x j) := by
    unfold y
    rw [dist_add_right,f.isometry.dist_eq,hu]
  refine ⟨y,fun k l h => ?_,?_,?_,he'⟩
  · rw [he']
    exact (one_le_div hd).mpr (hmin k l h)
  · unfold y
    rw [hi,map_zero,zero_add]
  · unfold y
    rw [hf,sub_add_cancel]

def remainderSum (x : Fin N → Pt) (i j : Fin N) :=
  ∑ k ∈ rest i j, residual (dist (x k) (x i)) (dist (x k) (x j))

lemma row_remainder {x y : Fin N → Pt} (i j : Fin N) (hdx : 0 < dist (x i) (x j))
    (hy : ∀ a b, a ≠ b → 1 ≤ dist (y a) (y b))
    (he : ∀ a b, dist (y a) (y b) = dist (x a) (x b)/dist (x i) (x j)) :
    row x i j Q mult ≤ remainderSum y i j + 19/40*(8*(3/8)^3) := by
  let v := fun k => y k-y i
  have hv (k) : ‖v k‖ = dist (y k) (y i) := (dist_eq_norm _ _).symm
  have hr (k) (hk : k ∈ rest i j) : 1 ≤ ‖v k‖ := by
    rw [hv]
    exact hy _ _ (mem_erase.mp (mem_erase.mp hk).2).1
  have hsep (a b) (hab : a ≠ b) : 1 ≤ dist (v a) (v b) := by
    unfold v
    rw [dist_sub_right]
    exact hy _ _ hab
  have htail : ∑ k ∈ rest i j, extMass (v k) ≤ 8*(3/8:ℝ)^3 :=
    inverted_budget _ v hr hsep (by norm_num : (0:ℝ) < 3/8)
  have hd : dist (y i) (y j) = 1 := by
    rw [he,div_self hdx.ne']
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 19/40)))
  unfold remainderSum
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hs := hy k j (mem_erase.mp hk).1
  have hsr : dist (y k) (y j) ≤ ‖v k‖+1 := by
    rw [hv,← hd]
    exact dist_triangle _ _ _
  have hh := residual_bound (v k) (hr k hk) hs hsr
  rw [hv] at hh
  rw [← he,← he,dist_comm (y i) (y k),dist_comm (y j) (y k)]
  exact hh

lemma dense_test (H : Meridian) (x : Fin N → Pt) (i j : Fin N)
    (hd : 0 < dist (x i) (x j))
    (hmin : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b)) :
    Test x i j mult (3/4) := by
  obtain ⟨y,hy,hi,hj,he⟩ := aligned x i j hd hmin
  have h₁ := row_remainder i j hd hy he
  rw [dist_comm (x i) (x j)] at hd he
  have h₂ := row_remainder j i hd hy he
  have hsum : remainderSum y i j + remainderSum y j i ≤
      2*(ringCost rings : ℝ)/2^36 := by
    apply le_trans _ (ring_total y (rest i j) hy rings)
    unfold remainderSum
    rw [show rest j i = rest i j from erase_right_comm,← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have hki := hy k i (mem_erase.mp (mem_erase.mp hk).2).1
    have hkj := hy k j (mem_erase.mp hk).1
    rw [hi] at hki
    rw [hj] at hkj
    rw [hi,hj]
    exact meridian_bound H _ hki hkj
  unfold Test
  linarith only [h₁,h₂,hsum,rings_cost]


lemma packing_of_meridian (H : Meridian) : Packing := by
  intro n _ x i j _ hl hu hmin
  have hd : 0 < dist (x i) (x j) := by linarith only [hl]
  by_cases ht : Test x i j (3/4) (1/2)
  · exact .inl ht
  obtain ⟨hi,hj⟩ := triples_of_failed_test hd hu hmin ht
  exact .inr ⟨hi,hj,dense_test H x i j hd hmin⟩

theorem of_meridian (H : Meridian) : H1 :=
  of_packing (packing_of_meridian H)


/-! On each rectangle the two positive hinges are bounded using selected
angles. For the negative hinge, two tangents control the two sides of the
selected angle. The resulting lower bound is quadratic in the coordinates. -/

section
open Real

def capMean (m b : ℝ) :=
  (∫ t in (0:ℝ)..π, max (m-b+b*cos t) 0)/π

def primitive (m b t : ℝ) := (m-b)*t + b*sin t

lemma int_primitive (m b t : ℝ) :
    ∫ u in (0:ℝ)..t, (m-b+b*cos u) = primitive m b t := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => b*cos u).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos,
    smul_eq_mul,sin_zero]
  unfold primitive
  ring

lemma capMean_lower (m b : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    primitive m b t / π ≤ capMean m b := by
  let f := fun u => max (m-b+b*cos u) 0
  have hc : Continuous f := by unfold f; fun_prop
  unfold capMean
  rw [← int_primitive]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  apply le_trans _ (intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht ht'
    (Filter.Eventually.of_forall fun _ => le_max_right _ _) (hc.intervalIntegrable _ _))
  exact intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hc.intervalIntegrable _ _) fun _ _ => le_max_left _ _

lemma capMean_middle {m b : ℝ} (hm : 0 < m) (hb : m < 2*b) :
    ∃ t ∈ Set.Icc (0:ℝ) π, m-b+b*cos t = 0 ∧ capMean m b = primitive m b t/π := by
  have hbp : 0 < b := by linarith only [hm,hb]
  let t := arccos ((b-m)/b)
  have ht : 0 ≤ t := arccos_nonneg _
  have ht' : t ≤ π := arccos_le_pi _
  have hz : m-b+b*cos t = 0 := by
    unfold t
    rw [cos_arccos ((le_div_iff₀ hbp).mpr (by linarith only [hb]))
      ((div_le_iff₀ hbp).mpr (by linarith only [hm])),mul_div_cancel₀ _ hbp.ne']
    ring
  refine ⟨t,⟨ht,ht'⟩,hz,?_⟩
  let f := fun u => max (m-b+b*cos u) 0
  have hc : Continuous f := by unfold f; fun_prop
  have h₁ : ∫ u in (0:ℝ)..t, f u = primitive m b t := by
    rw [← int_primitive]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro u hu
    exact max_eq_left (by linarith only [hz,mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi hu.1 ht' hu.2) hbp.le])
  have h₂ : ∫ u in t..π, f u = 0 := by
    have he : ∫ u in t..π, f u = ∫ _ in t..π, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht']
      intro u hu
      exact max_eq_right (by linarith only [hz,mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ht hu.2 hu.1) hbp.le])
    simp [he]
  change (∫ u in (0:ℝ)..π, f u)/π = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable t π),h₁,h₂,add_zero]

def ringMean (v b : ℝ) := (∫ t in (0:ℝ)..π, kernel (v+b*(1-cos t)))/π

lemma ringMean_eq (r z h a : ℝ) :
    average r z h a = ringMean ((h-r)^2+(a-z)^2) (2*h*r) := by
  let f := fun t => kernel ((h-r)^2+(a-z)^2+2*h*r*(1-cos t))
  have hc : Continuous f := by unfold f kernel; fun_prop
  have he : (∫ t in (0:ℝ)..π, f t) = ∫ t in π..2*π, f t := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2*π)
    rw [show 2*π-π = π by ring,sub_zero] at h
    simpa only [f,cos_two_pi_sub] using h
  change (∫ t in (0:ℝ)..2*π, f t)/(2*π) = (∫ t in (0:ℝ)..π, f t)/π
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
    (hc.intervalIntegrable π (2*π)),← he]
  ring

lemma ringMean_exact {v b : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) : ringMean v b = 2*capMean (1/2-v) b + 2*capMean (1/6-v) b - 4*capMean (1/12-v) b := by
  let g (c t : ℝ) := max (c-v-b+b*cos t) 0
  have hc (c : ℝ) : Continuous (g c) := by unfold g; fun_prop
  have he (t : ℝ) : kernel (v+b*(1-cos t)) = 2*g (1/2) t+2*g (1/6) t-4*g (1/12) t := by
    rw [kernel_hinges _ (add_nonneg hv (mul_nonneg hb (sub_nonneg.mpr (cos_le_one t))))]
    unfold g
    ring_nf
  have hi (c w : ℝ) : IntervalIntegrable (fun t => w*g c t) volume 0 π :=
    (Continuous.const_mul (hc c) w).intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun t => 2*g (1/2) t+2*g (1/6) t) volume 0 π :=
    (hi _ _).add (hi _ _)
  have hx : ringMean v b = 2*capMean (1/2-v) b + 2*capMean (1/6-v) b -
      4*capMean (1/12-v) b := by
    unfold ringMean
    simp only [he]
    rw [intervalIntegral.integral_sub hi' (hi _ _),intervalIntegral.integral_add (hi _ _) (hi _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    unfold capMean g
    ring
  exact hx
end

section
open Real
def seriesZ (x : ℝ) := ∑ j ∈ range 20, ((x:ℂ)*Complex.I)^j / (j.factorial:ℂ)
def spl (x : ℝ) := x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800+
  x^13/6227020800-x^15/1307674368000+x^17/355687428096000-x^19/121645100408832000
def cpl (x : ℝ) := x^2/2-x^4/24+x^6/720-x^8/40320+x^10/3628800-
  x^12/479001600+x^14/87178291200-x^16/20922789888000+x^18/6402373705728000

set_option maxHeartbeats 2000000 in
lemma seriesZ_eq (x : ℝ) : seriesZ x =
    ↑(1-cpl x) + ↑(spl x)*Complex.I := by
  unfold seriesZ cpl spl
  have hi (n : ℕ) : Complex.I^(n+4) = Complex.I^n := by rw [pow_add,Complex.I_pow_four,mul_one]
  norm_num [sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq,
    hi 0,hi 1,hi 2,hi 3,hi 4,hi 5,hi 6,hi 7,hi 8,hi 9,hi 10,hi 11,hi 12,hi 13,hi 14,hi 15]
  ring

lemma seriesZ_error {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 16/5) :
    |sin x - spl x| ≤ 1/50000000 ∧ |(1-cos x)-cpl x| ≤ 1/50000000 := by
  have hn : ‖(x:ℂ)*Complex.I‖ = x := by simp [abs_of_nonneg hx]
  have he : ‖Complex.exp ((x:ℂ)*Complex.I) - seriesZ x‖ ≤ 1/50000000 := by
    apply (Complex.exp_bound' (n := 20) (by rw [hn]; norm_num; linarith)).trans
    rw [hn]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hx' 20)
      (by positivity)) (by norm_num)).trans (by norm_num [Nat.factorial])
  rw [seriesZ_eq,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at he
  have h₁ := (Complex.abs_im_le_norm _).trans he
  have h₂ := (Complex.abs_re_le_norm _).trans he
  simp at h₁ h₂
  simp only [one_div]
  exact ⟨h₁,by rw [show 1-cos x-cpl x = -(cos x-(1-cpl x)) by ring,abs_neg]; exact h₂⟩
end

section
open Real
def testc (i v : ℕ) :=
  let y := 574518408534685142840542818451182504198538796824202909571624201973923840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*i^2+
    2262148405533406959013313417146012883732748681439507178696315023111180508593380934444646400000000000000000000000000000000000000000000000000000000000000000000000000000000000000*i^6+
    636224224950560736183458327173561794850720964232613501042894191553637115061163799408089290253612976439296000000000000000000000000000000000000000000000000000000000*i^10+
    37539157984873041017522012783636844468630975248562909700112699228271600609943821524973100255745820388292609009298859622400000000000000000000000000000*i^14+
    724555243506541135044338227285141002530540663797594248398082818858385055875837444884151782683678099323806039911840239807210965507264601*i^18
  let z := 1802530098095679857715699085736215527846415360510307857925253940152901858806988800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*i^4+
    1520872784215809338081048453189312811363833157233664592726408298145064709376668213814798210564096000000000000000000000000000000000000000000000000000000000000000000000000*i^8+
    181466345246675350494379683344039706918983947541128585017717734889094799389691906226503262744423193659561234923520000000000000000000000000000000000000000000*i^12+
    5888885466479990933667591343363663609845718761362641918886926171653668795849461270867170827335704421851132968132102607636686438400000000000000*i^16+227386270742491199625802101013330177330148608766377984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*v
  Nat.ble y (z+227386270742491199625802101013330177330148608766377984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) && Nat.ble z (y+227386270742491199625802101013330177330148608766377984000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 800000 in
lemma testc_ok {i v : ℕ} (h : testc i v = true) :
    |(v:ℝ)-134217728*(cpl (3.14159265*(i/512:ℝ)))| ≤ 1 := by
  simp only [testc,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨ha,hb⟩ := h
  have ha' := (Nat.cast_le (α := ℝ)).mpr ha
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at ha' hb'
  unfold cpl
  try rw [div_div_eq_mul_div]
  rw [abs_le]
  constructor <;> linarith only [ha',hb']

def tests (i v : ℕ) :=
  let y := 579866104111550795601622555337077808186703391248698580232306688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*i^1+
    6849614372763583459319656525797619005816378369939169860115964972581027063466557440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*i^5+
    3210731433344486380393324512288549268434758887493291917977973073861803275350744006942351777857536000000000000000000000000000000000000000000000000000000000000000000000000*i^9+
    265220043052833204568708767964365725496976538713957162718202843299446245261857401407966307088003129194743343349760000000000000000000000000000000000000000000*i^13+
    6581695521359989867040249148465271093356979792111188026991270427142335713008221420380955630551669647951266258500585267358649548800000000000000*i^17
  let z := 3638616587386339237990104516857489193257412379886618427286953279168184320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*i^3+
    6140117100733533174464707846539177827274603563907233770747140777016061380467748250635468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000*i^7+
    1098932752187332180680518928754334009287608938219968774528635421774464107832919289886699683165331504758784000000000000000000000000000000000000000000000000000000000*i^11+
    47549600114172518622194549525940002993599235314846352286809419022477360772595507264965926990611372491837304745111888855040000000000000000000000000000*i^15+
    724555243506541135044338227285141002530540663797594248398082818858385055875837444884151782683678099323806039911840239807210965507264601*i^19+2212013641782954389959802838657675965067685666079325028352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*v
  Nat.ble y (z+2212013641782954389959802838657675965067685666079325028352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) && Nat.ble z (y+2212013641782954389959802838657675965067685666079325028352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 800000 in
lemma tests_ok {i v : ℕ} (h : tests i v = true) :
    |(v:ℝ)-134217728*(spl (3.14159265*(i/512:ℝ))/(314159265/100000000))| ≤ 1 := by
  simp only [tests,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨ha,hb⟩ := h
  have ha' := (Nat.cast_le (α := ℝ)).mpr ha
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at ha' hb'
  unfold spl
  try rw [div_div_eq_mul_div]
  rw [abs_le]
  constructor <;> linarith only [ha',hb']

def sineData : ℕ := 0x400000000000007fffb10807fffcfffd88601fffcdfff4e5a05ffea3ffd88600fff977ff84a3827fe64ffe9cbc05ffa75ffc38ee0dfee63ff621e41ffcb67fe7062047f6a2ffc255909fe64dff6ac7615fbb9bfe9cdac2ff4e67fcbe76067e3c6ff872bf0dfb981feea9d01df529bfd88da43fe5b27fa6f22887c0e6ff3857f11f6a35fe4323625e9fabfc264704fcca27f782c30a78916fed5e5c15eee95fd747482dd8f33fa755805fa7457f3f9ca8c73770fe5fe4919e3cd5fc7eb0035c0d9bf8764fc6f73287efd4c50e6c712fdd66691dd4b39fb61fbe3da0763f6297d07f2ddb7eb1456106331efd3980f21c1001fa1e8424576923f38f3ac8ed4f17e5b93912576bcfc894be25a8181f8b47aa4d41f7bf0a7efc9e66017dfc4419448d18fbc5e292989619f724172550173bed740e8addea47d9365a9637168faef6322d64435f56d9745cb3d3be9f4158bd3c777d210871821ee8fa05eeb3138255f3913ee6457e83e6288eccc7d1c7ca53e09a090def909a933504701f18f5746bec833e212104db9e387c201999bec296f7fab9938c88e1ef682fc73707a3ddb13b8ea9d767b91af99dcaf6cf6d94993c83ea5ed1c1d47ae2a3bd906bd0f978877afa1609fa52bef5a585d4035f1deaab7aa8241dabd4134d1082d207a59644217a7fef45f9dd43de125e816a80898cfb3ced7af516b8fb79afb31234aaa2f307c3d477bbbde55e0b490c2e5bc954b212519dc78fd1caa515636f19e2cd4b0e5f5e28210097e27d3c38b2f1334d8b7841bc826da648f02310a4e956fddf832709eeaa93bd7c0ad4151d6777daf8a899680ee96a9a5210625dc61c6aa5da543b7283454f249476b11402a5228cecf9350557ead1d91e6a4acb06b3b090a595cc3a475dc096ac0462ceb4af2858dfc8dd5b992cb36be13a9b66296a2cec74feb0aadafd32e98c2475c33301d233c64ba0bacba29a7a1775e5b74192bdaf54380e7bd0fc5f785f9ce8d8fac08ec739b3e0498455e8732b9e630f1508e5ddfbd62aed65cac77f2c6f430b93a224991119272362ce3286dcee3ef32965d6159c6e229acd3aebb8bc806d9d8f647138fd3b4149eae1f100468eda05c2de28ed36201383b0e0da9cd707034366b59a586dfe3b396bf4fd1bebc1b6d9687e37b5df25b5c9d36f2800b3717ce2ddc79d86eebb45ba7ca46df4d74b72d0839c182b36e14856b88cc52db9d11571d1509b6206bae50ffbb6a09e69ccf6436cf9ef0b9f903ad96464974a55f9b1a81d2eaaf30b610b755d822bd6bd8692bb5c518d71def07767721ad14696f02a34b57d6935e306696ab02073cb6782d4ca0a57a171ada866050f5802fb4e6cabded9f996981428be07420d2691277cb3efda39da8efab04fb44cf325f7ecaa684bfe33f4e7b4cffb6557f3d8a19ebc11cffb9c733affa2a01ec066710830c08bf14cd8162c81b385599c2007049bcfb30ff7fe0b9c2365cf01cc1bf736cafb6c9841580594b03950955a8326d054e14fb816487abfc2e8d1ec869e6686631d18f878470de695b1c73b3a1e08af633ab414407df0c5cd359889c00d8a48ad9124de5311eb35626c24761e84d7c51c6eac325c138abfd3d84f483b168ae7b073879a2f26f16090ac54626560c073f228cce4157f8bd931a9cf6afc5d26e3735625f34059c7256c0bdb832a8ec6f857a0f83b1e83712f15ae9e3eec5c5dd28f1c819898baf2eeb90a9ab174805bb223dbcae63374e464aae5c6c7f4c90288cb82493b92760f16edf3c925cb46adae88064d4f355b020d749e045cb54d905942bdd5692d04b292b832cf7bca253f8dc59937164ab29e6b26e54c95cad25636a94d2c5debac3ef1565a469c5820e3b4b79724af875269752add5d98d052f62032b84429a60377c56aa9d84c34a2cac98fbc98c333d57b89cf3237522ac7cd3e65ca935530d884ce412ea9a3c489a1c2b551cae2b34dd692a09ae4e6aff0353b3cefcd87a78a6a82189b5d5f14bd08b73753dea94a031a6fd3ff5233bbace1f47aa3a68889c869d945ca837399a52a888e9327448c950b0d9d4eaadbca09f7029d97b8d3fb9b853bb06aa7c67e62785cb04f2b6514f2a4e69d934fe9e90871399f1973d95d42702e09e7c0f144da3997cf9d8be9a82a029f70e19337b97f3f4a44263e2e127f5f634c19b37d004826976dd9ea038a612d5026140cd7825788512824d194a8defc505f222945576ba0e7b59271db77421f3424b2041e84d7c449008b6d0ad5d09139f0da17df5520e5409433f43a3eac9ce86fefe4771c3b50ef2728e1bc2ea1fb4d91aa7b73442d7aa322f4da88c27445e1d61d1247648afb680a25fab9146611944e9b4225aa4168a21de4451005514d42287d95baa2aaff90e214694573d32191f6628b1d0842bf801d16984884b6196a2dd3e107da4dd45cbc2a0c90ab28bb3ca412d936d17939081921d2a2f65f501921f145f174a00000028be60e3f9b784517c5d27e6de2ea2f65f4fb49b2745e4e41f36f5528bb3ca3e096c95172f0a7b49e6aa2dd3e0f501ffb45a6121e6e09a28b1d083c77ae6515cf4c7826a46a2aaff8eebbfed4535089da55bee8a21de3ae67ba513a6d07504980a25fab8e878a7b4491d91cdd0b2a88c2743956123d10b5ea71e43d2a1fb4d8e238f1543bc9c9c15363686fefe37c6afe50cfd0e6ec60f3a17df54dbfdd2742b5741b4dfbe684d7c43638922d087cd06baa895a0e7b58d5c8411417c889a877af2824d1934abf6850335e06892262a038a60cf9932340120999c1d1f27f5f6333211a0cfd2910657d5fe9f70e18c9719a33e762f98fd1f667c0f14319839acf65750626cb029e90870c3526bd3ca939983981a2785cb0301191f4eec1aa5f608fe9d97b8cbd3c98d3aab6f177716d27448c92e8d5f2ce6694a5c597789c869d8b731117387d1e96b5fcea6fd3ff2d0bdd2cdd4f7a5957de89b5d5f0b130c43361e9e15f651b66aff032b8d475cd375a4565c3b89a1c2b4ab3c9e133904b953832c665ca932a11d8ccc8dd48536704498c333ca5558a130d28b147bbd6a60377c2899cbf4bd880c5078ada9752adc9f7c7152de5c913c10eae5a469c27255ad4b177ae4d91ab495cad2499b23a92aca799308436253f8dc25b4bedca4ae0c4ab26fb942bdd493f7ca5278117125177fe4d4f35244830e4972d1a47db6c592760f08e4e02f240a23119cc8b6464aae22dfe91c88f6f2450d11590a9ab088b5c3b20662610ea51663eec5c217c1f1c7a0dc44247cd68ec6f84832fe9b1c95b0103a2d96373562201d09bc6a73da3f8c0de8cce4147dbd4ed1899580f8c786a2f26f11ec2df1c5a2b9e3cda3ed8abfd3c785eca31471ba8ee14cae26c2471d6dd4a44937943a32ca7889c00c73152fd101f7c0e38c4ca1e08af1c1e1eec379a56379619a86631d06de15030ba3478d92fab614fb811ad3f1b42556a03504937841580468c3f8f06fdcd8cf008060b9c23198f7fec126f3e327e9d481b385463bdf3f022fc50c5005da01ec061850fb93fee71c30049ab7f3d8a05ed0074fd39ed0bb30cddf7ecaa171895cbeac13e2d96ed97cb3efc59faf5ef81d080b193545ed9f9915e67ec3d600be2b35f5b7a171ac553f7e4f2d9e08a8296cde3066914bae5abc0a8d228e21107767720509e5b6ed714609ef48add822bd1395f8bbaabcc2269b9b774a55f84c1843ee7e40e895f6199ccf6431277e51b943fee2462eeb71d150847adea6e2331488d2f7c9c182b31160d6eb7d35d222386286eebb44435ffd4dc5f38884a20ddb5c9d31050f92b65a1f8201c4c76bf4fd03f2f266d6696187c4f1f5a9cd700f4875cb4d88041e0effc68eda043b1c0b2d0527a87437f959d8f640e47759b34ebae1c10cd765d615837274c8ca1b7386c5ddb99111920d4e203b1bd0c21a2204362aed643351868c3c542064c1fb98455e80c5c9c1b023b1c1842f045f785f82f9b50abd50e005d65861775e5b0b730e72e82eb21673db95c333002c053d6b6bf4c856499d96a2cec0a919b52cdaf8414b50d858dfc8c288fda6b0118b04f6f5a95cc3a409b86572b2c1ac1306cb0557ead0253bb00a948a3048d7cbd4f249408e78e5a97695011695665210624220941ea265a004283f554151d6081f36427baaa40fdcef64e956fc1ef90e09b699203c74d11334d8b075f7c025f89f40e61d334b0e5f41c0b8d694558d836ab4e12519dc06a87d32430b960cf83c3477bbbc194133c8d2aa88312850d16b8fb05fa56022633ec0ba062343de124169a6f085e9ff82becb31082d200555215a09076a0a5a7a34035f1c1417a7e7e94af826f9430f9788704b8f8b1eb8a8e0926b673c83ea411b941a772bdb0224ec48ea9d760425f411cdc1e8080546738c88e00f7f99a6fb0a581dedefcdb9e38039c2a31afb20c06f656d35047000d6b07e682437819d7714cc7d1c031bb049915fa005fa11531382540b7bde46087ba0160bea8bd3c7702a49a3172cf4e05109ce2d6443409b269658dc5a0128bf18addea40236fa395405ce043a1d72989618080eefa51234600f581049e660101d2e1593507de0376b4225a81800691b1c495daf00c70c548ed4f101785ef915da4802c67f121c1000053aea8418cc7809d68307f2ddb01278108f681d802299971dd4b38040acec39b1c480789b046f732800e05400d7036601a01b719e3cd403018d631cddc0058aa805fa74500a2e2e0b763cc012a1a415eee94021f4f429e245803d9b904fcca2006f372897a7ea00c7a8111f6a34016437621f0398027725c3fe5b2004558c077d4a60078d410dfb98000d062819f8f1801632542ff4e600254e2857eee6003daa709fe64c0063e7811fda88009de1c1ffcb6000f1c4837fb98001634405ffa74001ed7209ff99000277a00fff970002c69817ffa8000277a01fffcc00013be01ffff00000000000000

def sn (i : ℕ) := Nat.mod (Nat.shiftRight sineData (Nat.mul 55 i)) 67108864
def cs (i : ℕ) := Nat.mod (Nat.shiftRight sineData (Nat.add (Nat.mul 55 i) 26)) 536870912
def anglesOK : ℕ → Bool := Nat.rec true fun i r => tests i (sn i) && testc i (cs i) && r

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma angles_checked : anglesOK 513 = true := by decide +kernel

lemma angles_at {n i : ℕ} (h : anglesOK n = true) (hi : i < n) :
    tests i (sn i) = true ∧ testc i (cs i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (tests n (sn n) && testc n (cs n) && anglesOK n) = true at h
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

def phase (i : ℕ) := (i:ℝ)/512*π

set_option maxHeartbeats 600000 in
lemma table_bounds {i : ℕ} (h : i ≤ 512) :
    |(sn i:ℝ)-134217728*(sin (phase i)/π)| ≤ 8 ∧
    |(cs i:ℝ)-134217728*(1-cos (phase i))| ≤ 8 := by
  obtain ⟨hs,hc⟩ := angles_at angles_checked (Nat.lt_succ_of_le h)
  have hs' := abs_le.mp (tests_ok hs)
  have hc' := abs_le.mp (testc_ok hc)
  let x := 3.14159265*(i/512:ℝ)
  have hi : (i:ℝ) ≤ 512 := by exact_mod_cast h
  have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hu : x ≤ 16/5 := by unfold x; linarith only [hi]
  obtain ⟨hu₁,hu₂⟩ := seriesZ_error (x := x) (by unfold x; positivity) hu
  have hp : 3.14159265 ≤ π := by linarith only [pi_gt_d20]
  have hp' : π ≤ 3.141592654 := by linarith only [pi_lt_d20]
  have hx : |phase i-x| ≤ 0.000000004 := by
    unfold phase x
    rw [abs_le]
    constructor <;> linarith only [hi,mul_le_mul_of_nonneg_right hp h0,
      mul_le_mul_of_nonneg_right hp' h0]
  have h₁ := abs_le.mp ((abs_sin_sub_sin_le _ _).trans hx)
  have h₂ := abs_le.mp ((abs_cos_sub_cos_le _ _).trans hx)
  have h₃ : |sin (phase i)/π - sin (phase i)/(314159265/100000000)| ≤ 0.000000001 := by
    rw [← mul_one_div,← mul_one_div (sin (phase i)) (314159265/100000000),← mul_sub,abs_mul]
    apply (mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)).trans
    rw [one_mul,abs_le]
    constructor <;> field_simp <;> linarith only [hp,hp']
  unfold x at *
  simp only [div_div_eq_mul_div] at h₃ hs'
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hs'.1,hs'.2,(abs_le.mp hu₁).1,(abs_le.mp hu₁).2,
      h₁.1,h₁.2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]
  · rw [abs_le]
    constructor <;> linarith only [hc'.1,hc'.2,(abs_le.mp hu₂).1,(abs_le.mp hu₂).2,h₂.1,h₂.2]
end

structure Rect where
  x : ℕ
  y : ℕ
  w : ℕ
  d : ℕ

def minDist2 (x w h : ℕ) :=
  let t := Nat.add (Nat.sub x h) (Nat.sub h (Nat.add x w))
  Nat.mul t t

def maxDist2 (x w h : ℕ) :=
  let u := Nat.sub (Nat.add x w) h
  let v := Nat.sub h x
  let t := Nat.add u (Nat.sub v u)
  Nat.mul t t

def south (b : Rect) (i : ℕ) :=
  Nat.add (Nat.mul 256 b.y) (if flipH i then hitA i else 0)

def north (i : ℕ) := if flipH i then 0 else hitA i

def nearD (b : Rect) (i : ℕ) :=
  Nat.add (minDist2 (Nat.mul 256 b.x) (Nat.mul 256 b.w) (hitH i))
    (minDist2 (south b i) (Nat.mul 256 b.d) (north i))

def farD (b : Rect) (i : ℕ) :=
  Nat.add (maxDist2 (Nat.mul 256 b.x) (Nat.mul 256 b.w) (hitH i))
    (maxDist2 (south b i) (Nat.mul 256 b.d) (north i))

def tanCost (i k : ℕ) :=
  if Nat.beq i 0 then Nat.mul k 134217728 else
  Nat.sub (Nat.add (Nat.mul 512 (Nat.add (sn i) 32))
    (Nat.add (Nat.mul i (cs i)) (Nat.mul k 134217728)))
    (Nat.add (Nat.mul i 134217728) (Nat.mul k (cs i)))

def extra (b : Rect) (i j p q k : ℕ) :=
  if Nat.beq j 0 then 0 else
  let u := Nat.mul k (Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 6144 (hitH i))
    (Nat.add b.x b.w)) (cs p)) (Nat.mul 1610612736 (farD b i))) 147573952589676412928)
  let v := Nat.mul (Nat.sub 512 k) (Nat.sub 147573952589676412928
    (Nat.add (Nat.mul 1610612736 (nearD b i)) (Nat.mul (Nat.mul (Nat.mul 6144 (hitH i)) b.x) (cs q))))
  Nat.add u (Nat.sub v u)

def charge (j p q k : ℕ) :=
  if Nat.beq j 0 then 0 else
    Nat.add (tanCost p k) (Nat.sub (tanCost q k) (tanCost p k))

structure Form where
  c : ℤ
  u : ℤ
  v : ℤ
  f : ℕ

def Form.plus (s t : Form) : Form :=
  ⟨s.c+t.c,s.u+t.u,s.v+t.v,Nat.add s.f t.f⟩
def Form.zero : Form := ⟨0,0,0,0⟩

def hit (b : Rect) (i t j p q k : ℕ) : Form :=
  let h := hitH i
  let a := hitA i
  let g := hitW i
  let U := Nat.mul 134217728 (Nat.sub (Nat.add t j) (Nat.mul 2 k))
  let D := Nat.mul 6 U
  let A := Nat.mul 147573952589676412928 (Nat.add (Nat.mul 3 t) j)
  let B := Nat.add (Nat.mul 147573952589676412928 k)
    (Nat.add (Nat.mul D (Nat.add (Nat.mul h h) (Nat.mul a a))) (extra b i j p q k))
  let E := Nat.mul 512 (Nat.add (Nat.sub (sn t) 8) (Nat.sub (sn j) 8))
  let V := Nat.mul 2 (charge j p q k)
  let M := Nat.mul 12 (Nat.mul h g)
  let R := Nat.mul (Nat.mul 2 a) (Nat.mul g D)
  ⟨Int.subNatNat (Nat.mul g A) (Nat.mul g B),
   Int.subNatNat (Nat.mul M E) (Nat.mul M V),
   if flipH i then -(R:ℤ) else ↑R,Nat.mul g D⟩

def unpack (n z : ℕ) :=
  let gap := Nat.mod z 16
  if Nat.beq gap 0 then Nat.div z 16 else
    Nat.add (Nat.sub n gap) (Nat.mul 256 (Nat.div z 16))

def hitSum (b : Rect) : ℕ → ℕ → ℕ → Form :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Form) (fun _ _ => Form.zero) fun _ r n a =>
    let z := unpack n a
    let i := Nat.mod z 256
    let t := Nat.add (Nat.mod (Nat.div z 256) 512) 1
    let tail := Nat.div z 262144
    if Nat.ble n i then Form.zero else
    if Nat.beq (Nat.mod (Nat.div z 131072) 2) 0 then
      (hit b i t 0 0 0 0).plus (r i tail)
    else
      let j := Nat.add (Nat.mod tail 512) 1
      let s := Nat.div tail 1024
      if Nat.beq (Nat.mod (Nat.div tail 512) 2) 0 then
        (hit b i t j 0 0 0).plus (r i s)
      else
        let p := Nat.mod s 513
        let q := Nat.add 1 (Nat.mod (Nat.div s 513) 512)
        let k := Nat.mod (Nat.div s 262656) 513
        (hit b i t j p q k).plus (r i (Nat.div s 134742528))

section
open Real
lemma angle_range {i : ℕ} (hi : i ≤ 512) : phase i ∈ Set.Icc (0:ℝ) π := by
  unfold phase
  refine ⟨by positivity,?_⟩
  have h : (i:ℝ) ≤ 512 := by exact_mod_cast hi
  exact mul_le_of_le_one_left pi_pos.le (by linarith only [h])

lemma sin_support {t s : ℝ} (ht : t ∈ Set.Icc (0:ℝ) π) (hs : s ∈ Set.Icc (0:ℝ) π) :
    sin t ≤ sin s + cos s*(t-s) := by
  rcases le_total s t with h|h
  · have hh := intervalIntegral.integral_mono_on (μ := volume) h
      (continuous_cos.intervalIntegrable _ _)
      ((continuous_const (y := cos s)).intervalIntegrable _ _)
      (fun _ hx => cos_le_cos_of_nonneg_of_le_pi hs.1 (hx.2.trans ht.2) hx.1)
    rw [integral_cos,intervalIntegral.integral_const,smul_eq_mul] at hh
    linarith only [hh]
  · have hh := intervalIntegral.integral_mono_on (μ := volume) h
      ((continuous_const (y := cos s)).intervalIntegrable _ _)
      (continuous_cos.intervalIntegrable _ _)
      (fun _ hx => cos_le_cos_of_nonneg_of_le_pi (ht.1.trans hx.1) hs.2 hx.2)
    rw [integral_cos,intervalIntegral.integral_const,smul_eq_mul] at hh
    linarith only [hh]

lemma tangent {i k : ℕ} (hi : i ≤ 512) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) π) :
    68719476736*(sin t/π) ≤ tanCost i k +
      (134217728-(cs i:ℝ))*(512*(t/π)-k) := by
  have hi' := angle_range hi
  by_cases h : i = 0
  · subst i
    have he : tanCost 0 k = k*134217728 := rfl
    rw [he,show cs 0 = 0 by decide +kernel]
    push_cast
    linarith only [div_le_div_of_nonneg_right (sin_le ht.1) pi_pos.le]
  have ha : ((sn i:ℝ)+32)*512+i*(cs i:ℝ)+k*134217728 ≤
      tanCost i k + (i*134217728+(k:ℝ)*cs i) := by
    unfold tanCost
    rw [if_neg (by simpa only [Nat.beq_eq] using h)]
    let a := 512*(sn i + 32)+(i*cs i+k*134217728)
    let b := i*134217728+k*cs i
    have he := (Nat.cast_le (α := ℝ)).mpr (show a ≤ (a-b)+b from (show ∀ u v : ℕ, u ≤ u-v+v from fun _ _ => by omega) a b)
    rw [Nat.cast_add] at he
    change _ ≤ ((a-b:ℕ):ℝ) + _
    unfold a b at *
    push_cast at *
    linarith only [he]
  obtain ⟨h₁,h₂⟩ := table_bounds hi
  have hz : phase i/π = i/512 := mul_div_cancel_right₀ _ pi_pos.ne'
  have hs : sin t/π ≤ sin (phase i)/π + cos (phase i)*(t/π-i/512) := by
    rw [← hz,← sub_div,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (sin_support ht hi') pi_pos.le
  have ht' : |t/π-i/512| ≤ 1 := by
    rw [← hz,← sub_div,abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos,abs_le]
    constructor <;> linarith only [ht.1,ht.2,hi'.1,hi'.2]
  have hd := (abs_le.mp (show |((cs i:ℝ)-134217728*(1-cos (phase i)))*(t/π-i/512)| ≤ 8*1 by
    rw [abs_mul]; exact mul_le_mul h₂ ht' (abs_nonneg _) (by norm_num))).2
  linarith only [hd,ha,hs,(abs_le.mp h₁).1]

lemma arc_lower {i : ℕ} (hi : i ≤ 512) (m : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    i*134217728*(m-b) + 512*((sn i-8:ℕ):ℝ)*b ≤ 68719476736*capMean m b := by
  obtain ⟨ht,hu⟩ := angle_range hi
  have ha : ((sn i-8:ℕ):ℝ) ≤ 134217728*(sin (phase i)/π) := by
    by_cases h : 8 ≤ sn i
    · rw [Nat.cast_sub h]
      push_cast
      linarith only [(abs_le.mp (table_bounds hi).1).2]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      exact mul_nonneg (by norm_num) (div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht hu) pi_pos.le)
  have hh := capMean_lower m b ht hu
  rw [primitive,add_div,mul_div_assoc,mul_div_assoc,
    show phase i/π = i/512 from mul_div_cancel_right₀ _ pi_pos.ne'] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ha hb]

lemma cap_pick (m : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ t ∈ Set.Icc (0:ℝ) π, capMean m b = (m-b)*(t/π)+b*(sin t/π) := by
  by_cases hm : m ≤ 0
  · refine ⟨0,⟨le_rfl,pi_pos.le⟩,?_⟩
    have he (t : ℝ) : max (m-b+b*cos t) 0 = 0 :=
      max_eq_right (by linarith only [hm,mul_le_mul_of_nonneg_left (cos_le_one t) hb])
    simp [capMean,he]
  by_cases h : 2*b ≤ m
  · refine ⟨π,⟨pi_pos.le,le_rfl⟩,?_⟩
    have he (t : ℝ) : max (m-b+b*cos t) 0 = m-b+b*cos t :=
      max_eq_left (by linarith only [h,mul_le_mul_of_nonneg_left (neg_one_le_cos t) hb])
    simp only [capMean,he,int_primitive,primitive,sin_pi,mul_zero,add_zero,mul_div_assoc]
    ring
  obtain ⟨t,ht,_,he⟩ := capMean_middle (lt_of_not_ge hm) (lt_of_not_ge h)
  exact ⟨t,ht,by rw [he,primitive,add_div,mul_div_assoc,mul_div_assoc]⟩
end

section
open Real
lemma arc_upper {p q k : ℕ} (hp : p ≤ 512) (hq : q ≤ 512) (_hk : k ≤ 512)
    {m b g e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e)
    (hg : tanCost p k ≤ g) (hg' : tanCost q k ≤ g)
    (hm : k*(cs p*b-134217728*m) ≤ e)
    (hm' : (512-k:ℝ)*(134217728*m-cs q*b) ≤ e) :
    68719476736*capMean m b ≤ g*b+k*134217728*(m-b)+e := by
  obtain ⟨t,ht,heq⟩ := cap_pick m hb
  let a := 512*(t/π)
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (div_nonneg ht.1 pi_pos.le)
  have hu : a ≤ 512 := mul_le_of_le_one_right (by norm_num) ((div_le_one pi_pos).mpr ht.2)
  rw [heq]
  rcases le_total a k with hl|hl
  · have h : (k-a)*(cs p*b-134217728*m) ≤ e := by
      rcases le_total 0 (cs p*b-134217728*m) with hz|hz
      · exact (mul_le_mul_of_nonneg_right (sub_le_self _ ha) hz).trans hm
      exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hz).trans he
    unfold a at h
    linarith only [h,mul_le_mul_of_nonneg_right (tangent (k := k) hp ht) hb,
      mul_le_mul_of_nonneg_right hg hb]
  · have h : (a-k)*(134217728*m-cs q*b) ≤ e := by
      rcases le_total 0 (134217728*m-cs q*b) with hz|hz
      · exact (mul_le_mul_of_nonneg_right (sub_le_sub hu le_rfl) hz).trans hm'
      exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hz).trans he
    unfold a at h
    linarith only [h,mul_le_mul_of_nonneg_right (tangent (k := k) hq ht) hb,
      mul_le_mul_of_nonneg_right hg' hb]

lemma ring_base {b : ℝ} (v : ℝ) :
    2*capMean (1/2-v) b ≤ ringMean v b := by
  unfold capMean ringMean
  rw [← mul_div_assoc,← intervalIntegral.integral_const_mul]
  refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _) ?_) pi_pos.le
  intro x _
  unfold kernel
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact max_le (le_trans (by linarith only) ((le_max_left _ _).trans (le_max_right _ _)))
    (by rw [mul_zero]; exact le_max_left _ _)

lemma dt_bounds {x w a : ℕ} {v : ℝ} (hx : x ≤ v) (hx' : v ≤ x+(w:ℝ)) :
    minDist2 x w a ≤ (v-a)^2 ∧ (v-a)^2 ≤ maxDist2 x w a := by
  change (((x-a+(a-(x+w))) * (x-a+(a-(x+w))):ℕ):ℝ) ≤ _ ∧
    _ ≤ (((x+w-a+(a-x-(x+w-a)))*(x+w-a+(a-x-(x+w-a))):ℕ):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,← sq,← sq]
  constructor
  · rcases le_total a x with h|h
    · rw [Nat.sub_eq_zero_of_le (by omega : a ≤ x+w),add_zero,Nat.cast_sub h]
      gcongr
      · exact sub_nonneg.mpr (by exact_mod_cast h)
    rw [Nat.sub_eq_zero_of_le h,zero_add]
    by_cases hh : a ≤ x+w
    · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]; simpa using sq_nonneg (v-a)
    rw [Nat.cast_sub (le_of_not_ge hh),Nat.cast_add, show (v-a)^2 = (a-v)^2 by ring]
    apply pow_le_pow_left₀
    · exact sub_nonneg.mpr (by exact_mod_cast le_of_not_ge hh)
    · linarith only [hx']
  · rw [← sq_abs (v-a)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have h₁ : a ≤ x+(x+w-a+(a-x-(x+w-a))) := by omega
    have h₂ : x+w ≤ a+(x+w-a+(a-x-(x+w-a))) := by omega
    have r₁ := (Nat.cast_le (α := ℝ)).mpr h₁
    have r₂ := (Nat.cast_le (α := ℝ)).mpr h₂
    rw [Nat.cast_add] at r₁
    rw [Nat.cast_add,Nat.cast_add] at r₂
    rw [abs_le]
    constructor <;> linarith only [hx,hx',r₁,r₂]
end

lemma nat_guard (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  rw [sub_le_iff_le_add,← Nat.cast_add]
  exact_mod_cast (show a ≤ a-b+b by omega)

lemma neg_arc (b : Rect) (i j p q k : ℕ) (hj : j ≠ 0)
    (hp : p ≤ 512) (hq : q ≤ 512) (hk : k ≤ 512)
    {v r : ℝ} (hr : 0 ≤ r)
    (hr₀ : 6144*hitH i*(b.x:ℝ) ≤ 13194139533312*r)
    (hr₁ : 13194139533312*r ≤ 6144*hitH i*(b.x+(b.w:ℝ)))
    (hv₀ : nearD b i ≤ 1099511627776*v)
    (hv₁ : 1099511627776*v ≤ farD b i) :
    68719476736*capMean (1/12-v) r ≤ charge j p q k*r +
      k*134217728*(1/12-v-r)+extra b i j p q k/13194139533312 := by
  have he : charge j p q k = tanCost p k+(tanCost q k-tanCost p k) := by
    unfold charge
    rw [if_neg (by simpa only [Nat.beq_eq] using hj)]
    rfl
  have hh : extra b i j p q k = max
      (k*((6144*hitH i*(b.x+b.w)*cs p+1610612736*farD b i)-147573952589676412928))
      ((512-k)*(147573952589676412928-(1610612736*nearD b i+6144*hitH i*b.x*cs q))) := by
    unfold extra
    rw [if_neg (by simpa only [Nat.beq_eq] using hj)]
    exact (show ∀ u v : ℕ, u+(v-u) = max u v from fun _ _ => by omega) _ _
  refine arc_upper hp hq hk hr (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_ ?_ ?_ ?_
  · rw [he]; exact_mod_cast Nat.le_add_right _ _
  · rw [he]; exact_mod_cast (show tanCost q k ≤ tanCost p k + (tanCost q k-tanCost p k) by omega)
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 13194139533312),hh,Nat.cast_max]
    apply le_trans _ (le_max_left _ _)
    rw [Nat.cast_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (nat_guard _ _) (Nat.cast_nonneg _))
    push_cast
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hv₁,mul_le_mul_of_nonneg_right hr₁ (Nat.cast_nonneg (cs p))]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 13194139533312),hh,Nat.cast_max]
    apply le_trans _ (le_max_right _ _)
    rw [Nat.cast_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (nat_guard _ _) (Nat.cast_nonneg _))
    rw [Nat.cast_sub hk]
    push_cast
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast hk))
    linarith only [hv₀,mul_le_mul_of_nonneg_right hr₀ (Nat.cast_nonneg (cs q))]

def Form.value (f : Form) (x y : ℝ) :=
  (f.c:ℝ)+f.u*x+f.v*y-f.f*(x^2+y^2)

def ordinate (i : ℕ) : ℝ := if flipH i then -(hitA i:ℝ) else hitA i

lemma subNat_cast (a b : ℕ) : ((Int.subNatNat a b:ℤ):ℝ) = (a:ℝ)-b := by
  rw [Int.subNatNat_eq_coe,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

def pay (b : Rect) (i t j p q k : ℕ) (v r : ℝ) :=
  134217728*t*(1/2-v-r) + 512*((sn t-8:ℕ):ℝ)*r +
  (134217728*j*(1/6-v-r)+512*((sn j-8:ℕ):ℝ)*r) -
  2*(charge j p q k*r+k*134217728*(1/12-v-r)+extra b i j p q k/13194139533312)

set_option maxHeartbeats 1200000 in
lemma form_bound (b : Rect) (i t j p q k : ℕ) (x y : ℝ) :
    (hit b i t j p q k).value x y ≤ (hitW i:ℝ)*6597069766656*
      pay b i t j p q k (((hitH i-x)^2+(ordinate i-y)^2)/1099511627776)
        (2*hitH i*x/1099511627776) := by
  have hh : ((hitA i:ℝ))^2 = (ordinate i)^2 := by simp [ordinate]
  let U := 134217728*(t+j-2*k)
  have hu : 134217728*((t:ℝ)+j-2*k) ≤ (U:ℝ) := by
    have h := nat_guard (t+j) (2*k)
    unfold U
    push_cast at *
    linarith only [h]
  have hv : (↑(if flipH i then -((2*hitA i*(hitW i*(6*U)):ℕ):ℤ) else
      ↑(2*hitA i*(hitW i*(6*U)):ℕ) : ℤ):ℝ) = 2*ordinate i*(hitW i*(6*(U:ℝ))) := by
    unfold ordinate
    split <;> push_cast <;> ring
  let h := hitH i
  let a := hitA i
  let g := hitW i
  change ((Int.subNatNat (g*(147573952589676412928*(3*t+j)))
    (g*(147573952589676412928*k+(6*U*(h*h+a*a)+extra b i j p q k))) : ℤ):ℝ) +
    ((Int.subNatNat (12*(h*g)*(512*((sn t-8)+(sn j-8))))
      (12*(h*g)*(2*charge j p q k)) : ℤ):ℝ)*x +
    (↑(if flipH i then -((2*a*(g*(6*U)):ℕ):ℤ) else ↑(2*a*(g*(6*U)):ℕ) : ℤ):ℝ)*y -
    ((g*(6*U):ℕ):ℝ)*(x^2+y^2) ≤ _
  unfold h a g
  rw [subNat_cast,subNat_cast,hv]
  push_cast
  rw [← sq,← sq,hh]
  unfold pay
  have h₀ := mul_le_mul_of_nonneg_right hu (show 0 ≤ 6*(hitW i:ℝ)*
    ((hitH i:ℝ)^2+x^2+(ordinate i-y)^2) by positivity)
  linear_combination h₀

def Within (b : Rect) (x y : ℝ) :=
  b.x ≤ x ∧ x ≤ b.x+(b.w:ℝ) ∧ b.y ≤ y ∧ y ≤ b.y+(b.d:ℝ)

def weight (x y : ℝ) (i : ℕ) :=
  (hitW i : ℝ)*226673591177742970257408*
    ringMean (((hitH i-256*x)^2+(ordinate i-256*y)^2)/1099511627776)
      (2*hitH i*(256*x)/1099511627776)

lemma weight_nn (x y : ℝ) (i : ℕ) : 0 ≤ weight x y i := by
  unfold weight ringMean
  apply mul_nonneg (by positivity)
  exact div_nonneg (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ =>
    le_max_left _ _) Real.pi_pos.le

lemma box_offsets (b : Rect) (i : ℕ) (x y : ℝ) (h : Within b x y) :
    nearD b i ≤ (hitH i-256*x)^2+(ordinate i-256*y)^2 ∧
    (hitH i-256*x)^2+(ordinate i-256*y)^2 ≤ farD b i := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have a := dt_bounds (x := 256*b.x) (w := 256*b.w) (a := hitH i) (v := 256*x)
    (by push_cast; linarith only [h₁]) (by push_cast; linarith only [h₂])
  have c : (minDist2 (south b i) (256*b.d) (north i) : ℝ) ≤ (ordinate i-256*y)^2 ∧
      (ordinate i-256*y)^2 ≤ maxDist2 (south b i) (256*b.d) (north i) := by
    change (minDist2 (256*b.y+if flipH i then hitA i else 0) _ _ : ℝ) ≤ _ ∧
      _ ≤ (maxDist2 (256*b.y+if flipH i then hitA i else 0) _ _ : ℝ)
    unfold north ordinate
    split
    · have t := dt_bounds (x := 256*b.y+hitA i) (w := 256*b.d) (a := 0) (v := 256*y+hitA i)
        (by push_cast; linarith only [h₃]) (by push_cast; linarith only [h₄])
      rwa [show -(hitA i:ℝ)-256*y = -(256*y+hitA i-(↑(0:ℕ):ℝ)) by push_cast; ring,neg_sq]
    · rw [add_zero,show ((hitA i:ℝ)-256*y)^2 = (256*y-hitA i)^2 by ring]
      exact dt_bounds (by push_cast; linarith only [h₃]) (by push_cast; linarith only [h₄])
  rw [show ((hitH i:ℝ)-256*x)^2 = (256*x-hitH i)^2 by ring]
  unfold nearD farD
  have add_cast (a b : ℕ) : ((Nat.add a b:ℕ):ℝ) = (a:ℝ) + b := Nat.cast_add a b
  simp only [add_cast]
  exact And.intro (add_le_add a.1 c.1) (add_le_add a.2 c.2)

set_option maxHeartbeats 1000000 in
lemma hit_bound (b : Rect) (i t j p q k : ℕ) (x y : ℝ) (h : Within b x y)
    (ht : t ≤ 512) (hj : j ≤ 512) (hp : p ≤ 512) (hq : q ≤ 512) (hk : k ≤ 512)
    (hj₀ : j = 0 → k = 0) :
    (hit b i t j p q k).value (256*x) (256*y) ≤ weight x y i := by
  let v := ((hitH i-256*x)^2+(ordinate i-256*y)^2)/1099511627776
  let r := 2*hitH i*(256*x)/1099511627776
  have hx := (Nat.cast_nonneg _).trans h.1
  have hr : 0 ≤ r := by unfold r; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hl : pay b i t j p q k v r ≤ 34359738368*ringMean v r := by
    have ha := arc_lower ht (1/2-v) hr
    unfold pay
    by_cases hz : j = 0
    · specialize hj₀ hz
      subst j k
      rw [show sn 0 = 0 by decide +kernel,show charge 0 p q 0 = 0 from rfl,
        show extra b i 0 p q 0 = 0 from rfl]
      norm_num
      linarith only [ha,ring_base (b := r) v]
    have hh := box_offsets b i x y h
    have hn := neg_arc b i j p q k hz hp hq hk (v := v) hr
      (by unfold r; linarith only [mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (hitH i))])
      (by unfold r; linarith only [mul_le_mul_of_nonneg_left h.2.1 (Nat.cast_nonneg (hitH i))])
      (by unfold v; linarith only [hh.1]) (by unfold v; linarith only [hh.2])
    rw [ringMean_exact hv hr]
    linarith only [ha,arc_lower hj (1/6-v) hr,hn]
  refine (form_bound b i t j p q k (256*x) (256*y)).trans ?_
  change (hitW i:ℝ)*6597069766656*pay b i t j p q k v r ≤
    (hitW i:ℝ)*226673591177742970257408*ringMean v r
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (hitW i))]

lemma Form.zero_value (x y : ℝ) : Form.zero.value x y = 0 := by
  simp [Form.zero,Form.value]

lemma Form.plus_value (f g : Form) (x y : ℝ) :
    (f.plus g).value x y = f.value x y + g.value x y := by
  unfold Form.plus Form.value
  dsimp
  push_cast
  ring

lemma less512 (n : ℕ) : Nat.add (Nat.mod n 512) 1 ≤ 512 := Nat.mod_lt _ (by decide)
lemma at512 (n : ℕ) : Nat.mod n 513 ≤ 512 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

set_option maxHeartbeats 600000 in
lemma hitSum_upper (b : Rect) (x y : ℝ) (h : Within b x y) (d n s : ℕ) :
    (hitSum b d n s).value (256*x) (256*y) ≤ ∑ i ∈ range n, weight x y i := by
  have hz : Form.zero.value (256*x) (256*y) ≤ ∑ i ∈ range n, weight x y i := by
    rw [Form.zero_value]
    exact sum_nonneg fun i _ => weight_nn x y i
  induction d generalizing s n with
  | zero => exact hz
  | succ d ih =>
    have step (t j p q k a : ℕ) (hi : ¬ Nat.ble n (Nat.mod (unpack n s) 256) = true)
        (ht : t ≤ 512) (hj : j ≤ 512) (hp : p ≤ 512) (hq : q ≤ 512) (hk : k ≤ 512)
        (hh : j = 0 → k = 0) :
        ((hit b (Nat.mod (unpack n s) 256) t j p q k).plus (hitSum b d (Nat.mod (unpack n s) 256) a)).value
          (256*x) (256*y) ≤ ∑ i ∈ range n, weight x y i := by
      let i := Nat.mod (unpack n s) 256
      rw [Form.plus_value]
      have hi' : i+1 ≤ n := lt_of_not_ge (fun h' => hi (Nat.ble_eq.mpr h'))
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := weight x y) (range_mono hi')
        (fun _ _ _ => weight_nn _ _ _))
      rw [sum_range_succ,add_comm]
      apply add_le_add
      · apply ih
        rw [Form.zero_value]
        exact sum_nonneg fun l _ => weight_nn _ _ _
      · exact hit_bound b i t j p q k x y h ht hj hp hq hk hh
    unfold hitSum
    dsimp only
    split
    · exact hz
    rename_i hi
    split
    · exact step _ _ _ _ _ _ hi (less512 _) (by decide) (by decide) (by decide) (by decide) (by simp)
    split
    · exact step _ _ _ _ _ _ hi (less512 _) (less512 _) (by decide) (by decide) (by decide) (by simp)
    · exact step _ _ _ _ _ _ hi (less512 _) (less512 _) (at512 _)
        (by rw [show ∀ a, Nat.add 1 a = Nat.add a 1 from Nat.add_comm 1]; exact less512 _)
        (at512 _) (fun he => (Nat.succ_ne_zero _ he).elim)

def factor : ℝ := 15576890575604482885591488987660288

lemma even_odd (n : ℕ) : hitRaw (2*n+1) = hitRaw (2*n) := by
  have h : Nat.div (2*n+1) 2 = Nat.div (2*n) 2 := by
    change (2*n+1)/2 = 2*n/2
    omega
  unfold hitRaw
  rw [h]

set_option maxHeartbeats 600000 in
lemma weights_eq (x y : ℝ) (n : ℕ) : (∑ i ∈ range (2*n), weight x y i) =
    factor*evaluateRings (symAvg (x/4096) (y/4096)) (circleList n) := by
  induction n with
  | zero => simp [evaluateRings,circleList]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      circleList,evaluateRings,symAvg,ringMean_eq,ringMean_eq]
    have h₁ : ordinate (2*n) = hitA (2*n) := by
      unfold ordinate flipH
      rw [if_neg (by rw [Nat.beq_eq]; change ¬(2*n)%2 = 1; omega)]
    have h₂ : ordinate (2*n+1) = -(hitA (2*n):ℝ) := by
      unfold ordinate flipH hitA
      rw [if_pos (by rw [Nat.beq_eq]; change (2*n+1)%2 = 1; omega),even_odd]
    have h₃ : hitW (2*n+1) = hitW (2*n) := by unfold hitW; rw [even_odd]
    have h₄ : hitH (2*n+1) = hitH (2*n) := by unfold hitH; rw [even_odd]
    have te (h a : ℝ) :
        ringMean (((h-256*x)^2+(a-256*y)^2)/1099511627776) (2*h*(256*x)/1099511627776) =
        ringMean ((h/2^20-x/4096)^2+(a/2^20-y/4096)^2) (2*(h/2^20)*(x/4096)) := by
      congr 1 <;> ring
    unfold weight
    rw [h₁,h₂,h₃,h₄,te,te,neg_div]
    unfold factor symAvg
    ring

/-! The radial upper bounds are affine in squared radius. After clearing
denominators a fractional linear substitution gives polynomials with
natural coefficients on both sides. Base 2^640 separates coefficients,
with one guard bit per digit. A second derivative bound controls the
interpolation in the axial coordinate. -/

section
open Polynomial
def bits (i : ℕ) := 639 + i*640
def stride : ℕ := 2^(639+1)
def guards : ℕ → ℕ
  | 0 => 0
  | n+1 => guards n ||| 2^bits n

lemma guards_on {i n : ℕ} (h : i < n) : (guards n).testBit (bits i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [guards,Nat.testBit_or,Nat.testBit_two_pow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hl
    · simp
    · rw [ih hl]; rfl

def packedOK (a b c d : ℕ) : Bool :=
  Nat.ble a (2^639-1) && Nat.ble b (2^639-1) && Nat.ble c d &&
    Nat.ble d (2^bits 35-1) && Nat.beq (Nat.land (Nat.sub d c) (guards 35)) 0

lemma split_eval (p : ℕ[X]) (x : ℕ) :
    p.eval x = p.divX.eval x*x + p.coeff 0 := by
  simpa only [eval_add,eval_mul,eval_X,eval_C] using
    congrArg (Polynomial.eval x) p.divX_mul_X_add.symm

lemma digit_step {k : ℕ} (p q : ℕ[X]) (hp : p.eval 1 < 2^k) (hq : q.eval 1 < 2^k)
    (D : ℕ) (he : q.eval (2^(k+1)) = p.eval (2^(k+1)) + D)
    (hd : D.testBit k = false) :
    p.coeff 0 ≤ q.coeff 0 ∧ q.divX.eval (2^(k+1)) =
      p.divX.eval (2^(k+1)) + D / (2^(k+1)) := by
  rw [split_eval,mul_one] at hp hq
  rw [split_eval q,split_eval p] at he
  have hm : D % 2^(k+1) < 2^k := by
    by_contra! h
    have hx := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
      (Nat.mod_lt D (Nat.pow_pos (by decide)))
    rw [Nat.testBit_mod_two_pow,hd,Bool.and_false] at hx
    exact Bool.false_ne_true hx
  have h₂ := pow_succ (2:ℕ) k
  generalize 2^(k+1) = b at *
  have h₁ : q.coeff 0 = p.coeff 0 + D % b := by
    have ht := congrArg (· % b) he
    rw [mul_comm _ b,Nat.mul_add_mod,add_assoc,mul_comm _ b,Nat.mul_add_mod,
        Nat.add_mod (p.coeff 0),Nat.mod_eq_of_lt (show p.coeff 0 < b by omega),
        Nat.mod_eq_of_lt (show q.coeff 0 < b by omega),
        Nat.mod_eq_of_lt (show p.coeff 0+D%b < b by omega)] at ht
    exact ht
  refine ⟨(Nat.le_add_right _ _).trans h₁.ge,?_⟩
  have ha := Nat.mod_add_div D b
  rw [mul_comm _ b,mul_comm _ b] at he
  apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
  rw [mul_add]
  omega

lemma digit_cmp {k : ℕ} (p q : ℕ[X]) (hp : p.eval 1 < 2^k) (hq : q.eval 1 < 2^k)
    (D : ℕ) (he : q.eval (2^(k+1)) = p.eval (2^(k+1)) + D)
    (hd : ∀ i, D.testBit (k+i*(k+1)) = false) (n : ℕ) : p.coeff n ≤ q.coeff n := by
  induction n generalizing p q D with
  | zero => exact (digit_step p q hp hq D he (by simpa using hd 0)).1
  | succ n ih =>
    have hh := (digit_step p q hp hq D he (by simpa using hd 0)).2
    rw [split_eval,mul_one] at hp hq
    rw [← coeff_divX,← coeff_divX]
    apply ih _ _ (by omega) (by omega) _ hh
    intro i
    rw [Nat.testBit_div_two_pow,show k+i*(k+1)+(k+1) = k+(i+1)*(k+1) by ring]
    exact hd _

lemma small_digit {a n : ℕ} (h : a ≤ 2^n-1) : a < 2^n :=
  lt_of_le_of_lt h (Nat.sub_lt (Nat.pow_pos (by decide)) Nat.one_pos)

lemma packed_sound (p q : ℕ[X]) (h : packedOK (p.eval 1) (q.eval 1)
    (p.eval stride) (q.eval stride) = true) {t : ℝ} (ht : 0 ≤ t) :
    p.eval₂ (Nat.castRingHom ℝ) t ≤ q.eval₂ (Nat.castRingHom ℝ) t := by
  simp only [packedOK,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  have hh : ∀ i, (q.eval stride - p.eval stride).testBit (bits i) = false := by
    intro i
    by_cases hi : i < 35
    · change (q.eval stride - p.eval stride) &&& guards 35 = 0 at he
      have hj := congrArg (fun n : ℕ => n.testBit (bits i)) he
      simpa only [Nat.testBit_and,guards_on hi,Bool.and_true,Nat.zero_testBit] using hj
    · apply Nat.testBit_lt_two_pow
      have hpow : 2^bits 35 ≤ (2:ℕ)^bits i := Nat.pow_le_pow_right (by decide)
        (by unfold bits; omega)
      exact lt_of_le_of_lt (Nat.sub_le _ _) ((small_digit hd).trans_le hpow)
  have hc' := digit_cmp p q (small_digit ha) (small_digit hb) _ (Nat.add_sub_of_le hc).symm hh
  clear ha hb hc hd he hh
  rw [eval₂_eq_sum_range,eval₂_eq_sum_range]
  apply le_trans (b := ∑ i ∈ range (p.natDegree+q.natDegree+1),
    Nat.castRingHom ℝ (p.coeff i) * t^i)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _)
  apply le_trans (b := ∑ i ∈ range (p.natDegree+q.natDegree+1),
    Nat.castRingHom ℝ (q.coeff i) * t^i)
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht _)
    simpa using hc' i
  · refine le_of_eq (sum_subset (range_mono (by omega)) ?_).symm
    intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simp only [mem_range] at hi; omega),map_zero,zero_mul]
end

section
open Polynomial
def tilted (l z : ℕ) := Nat.sub (Nat.add (Nat.mul l l) (Nat.add (Nat.mul 1152 z) 331776)) 23592960

def cut0 (l : ℕ) := Nat.sub (Nat.mul 6 l) 53248
def cut1 (l d : ℕ) := if Nat.ble 53248 (Nat.mul 6 l) then Nat.mul 6 d else 0

def curve {R : Type} [CommSemiring R] (l d z a c : ℕ) (x : R) : R × R :=
  let o := 1+x
  let b := 4096*o
  let u := d*x
  let r := l*o+u
  let y := (tilted l z : R)*o^2+u*(2*l*o+u)
  let k := (cut0 l : R)*o+(cut1 l d : R)*x
  let s := (483570327845851669882470400000000000000:R)
  let q := (224572036499092230674490102721911193600:R)
  let m := (96838906541524176076800000000000000:R)
  let f := (44972383957577658766404323849011200:R)
  let p := (1801439850948198400000000000000:R)
  let h := (2*r+b)^3
  let w := 7009762748009629614080000000000000*k^2*r^13*y^6*b
  let side := fun (i j : R) => h*(i*b^2+y^6*j)
  let part := fun (i j e g : R) =>
    side i (j*b^14+e*b^8*r^6 + g*r^14)
  (part (s*r^14*b^12) (2*m*z*b^2) (2*q*r^2+f*20480*b^2) (p*4294967296*(r^2+b^2))
      + w*(216*r^3),
   part (q*b^6*r^14*y^3) (2*m*20480*b^2+2*s*r^2) (f*z*b^2) (p*((a:R)*r^2+(c:R)*b^2))
      + w*(1083*b^3+1334*r*b^2+276*r^2*b))

def curveOK (l d z a c : ℕ) :=
  let v := curve l d z a c (1:ℕ)
  let u := curve l d z a c stride
  packedOK v.1 v.2 u.1 u.2

set_option maxHeartbeats 1600000 in
lemma curve_mono (l d z a c : ℕ) (h : curveOK l d z a c = true) {t : ℝ} (ht : 0 ≤ t) :
    (curve l d z a c t).1 ≤ (curve l d z a c t).2 := by
  let P := curve l d z a c (X : ℕ[X])
  have hx : packedOK (P.1.eval 1) (P.2.eval 1) (P.1.eval stride) (P.2.eval stride) = true := by
    have aux (x : ℕ) : (P.1.eval x,P.2.eval x) = curve l d z a c x := by
      simp only [P,curve,eval_add,eval_mul,eval_pow,eval_natCast,eval_ofNat,eval_one,eval_X]
    have ha : ∀ x, P.1.eval x = (curve l d z a c x).1 := fun x => congrArg Prod.fst (aux x)
    have hb : ∀ x, P.2.eval x = (curve l d z a c x).2 := fun x => congrArg Prod.snd (aux x)
    rw [ha,hb,ha,hb]
    exact h
  have hh := packed_sound P.1 P.2 hx ht
  simpa only [P,curve,eval₂_add,eval₂_mul,eval₂_pow,eval₂_natCast,eval₂_ofNat,eval₂_one,eval₂_X,
    Nat.coe_castRingHom] using hh
end

def expanded (b r y k z a c : ℝ) :=
  let s := (483570327845851669882470400000000000000:ℝ)
  let q := (224572036499092230674490102721911193600:ℝ)
  let m := (96838906541524176076800000000000000:ℝ)
  let f := (44972383957577658766404323849011200:ℝ)
  let p := (1801439850948198400000000000000:ℝ)
  let h := (2*r+b)^3
  let w := 7009762748009629614080000000000000*k^2*r^13*y^6*b
  let side := fun (i j : ℝ) => h*(i*b^2+y^6*j)
  let part := fun (i j e g : ℝ) =>
    side i (j*b^14+e*b^8*r^6 + g*r^14)
  (part (s*r^14*b^12) (2*m*z*b^2) (2*q*r^2+f*20480*b^2) (p*4294967296*(r^2+b^2))
      + w*(216*r^3),
   part (q*b^6*r^14*y^3) (2*m*20480*b^2+2*s*r^2) (f*z*b^2) (p*((a:ℝ)*r^2+(c:ℝ)*b^2))
      + w*(1083*b^3+1334*r*b^2+276*r^2*b))


def ridge (x : ℝ) := (x^6)⁻¹-Q*(x^3)⁻¹
def level (n : ℕ) := ((n:ℝ)-4294967296)/268435456
def htZ (n : ℕ) := ((n:ℝ)-20480)/4096
def slant (r v : ℝ) := r^2+9/32*v+(9/64)^2
def burden (r v : ℝ) := ridge (slant r v) - 2*((r^12)⁻¹-Q*(r^6)⁻¹) +
    mult*v*(2-Q*r^6)/r^14 - 19/40*clipped r

set_option maxHeartbeats 3200000 in
lemma expand_bound {z a c : ℕ} {r y k b : ℝ} (hb : 0 < b) (hr : 0 < r) (hy : 0 < y)
    (h : let v := expanded b (r*b) (y*b^2) (k*b) z a c; v.1 ≤ v.2) :
    ridge y - 2*((r^12)⁻¹-Q*(r^6)⁻¹) + mult*htZ z*(2-Q*r^6)/r^14 -
      19/40*(k^2*(1083+1334*r+276*r^2-216*r^3)/(32768*r*(2*r+1)^3))
        ≤ level a*r^2 + level c := by
  dsimp only [expanded] at h
  unfold ridge level htZ Q mult
  apply le_of_mul_le_mul_right _ (show 0 < (483570327845851669882470400000000000000:ℝ)*
    b^31*r^14*y^6*(2*r+1)^3 by positivity)
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma curve_bound {l d z a c : ℕ} (h : curveOK l d z a c = true)
    (hp : 23592960 < l*l+(1152*z+331776))
    {r : ℝ} (hr : 1 ≤ r) (hr' : r < 19/6)
    (hl : l ≤ 4096*r) (hu : 4096*r < l+(d:ℝ)) :
    burden r (htZ z) ≤ level a*r^2 + level c := by
  let t := (4096*r-l)/(l+d-4096*r)
  let b := 4096*(1+t)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have hb : 0 < b := by unfold b; positivity
  have hr0 := zero_lt_one.trans_le hr
  have he : l*(1+t)+d*t = r*b := by
    have hh : t*(l+d-4096*r) = 4096*r-l := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    unfold b
    linear_combination hh
  have hj : (tilted l z : ℝ) = (l:ℝ)*l+(1152*z+331776)-23592960 := by
    change ((l*l+(1152*z+331776)-23592960:ℕ):ℝ) = _
    rw [Nat.cast_sub hp.le]
    push_cast
    rfl
  have hpos : 0 < (tilted l z : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp
  have hy : (tilted l z : ℝ)*(1+t)^2+d*t*(2*l*(1+t)+d*t) = slant r (htZ z)*b^2 := by
    rw [hj]
    unfold slant htZ
    rw [add_mul _ _ (b^2), add_mul _ _ (b^2),← mul_pow,← he]
    unfold b
    ring
  have hyy : 0 < slant r (htZ z) := by
    apply pos_of_mul_pos_left _ (sq_nonneg b)
    rw [← hy]
    clear h hp hj hy
    have ht' : 0 < 1+t := add_pos_of_pos_of_nonneg zero_lt_one ht
    have hd' := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) ht
    exact add_pos_of_pos_of_nonneg (mul_pos hpos (sq_pos_of_pos ht'))
      (mul_nonneg hd' (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Nat.cast_nonneg _)) ht'.le) hd'))
  have H := curve_mono l d z a c h ht
  change (let v := expanded b (l*(1+t)+d*t) ((tilted l z : ℝ)*(1+t)^2+d*t*(2*l*(1+t)+d*t)) ((cut0 l : ℝ)*(1+t)+(cut1 l d : ℝ)*t) z a c; v.1 ≤ v.2) at H
  rw [he,hy] at H
  dsimp only [burden]
  by_cases hw : 53248 ≤ 6*l
  · have hk : (cut0 l : ℝ)*(1+t)+(cut1 l d : ℝ)*t = (6*r-13)*b := by
      change (((6*l-53248:ℕ):ℝ))*(1+t)+((if Nat.ble 53248 (6*l) then 6*d else 0 : ℕ):ℝ)*t = _
      rw [if_pos (Nat.ble_eq.mpr hw),Nat.cast_sub hw]
      push_cast
      unfold b at he ⊢
      linear_combination 6*he
    rw [hk] at H
    have hc : 13/6 ≤ r := by
      have h' : (53248:ℝ) ≤ 6*l := by exact_mod_cast hw
      linarith only [h',hl]
    have hclip : clipped r =
        (6*r-13)^2*(1083+1334*r+276*r^2-216*r^3)/(32768*r*(2*r+1)^3) := by
      unfold clipped
      split
      · have : 6*r-13 = 0 := by linarith
        simp [this]
      · rfl
    rw [hclip]
    exact expand_bound (a := a) (c := c) (z := z) (k := 6*r-13) hb hr0 hyy H
  · have hk : (cut0 l : ℝ)*(1+t)+(cut1 l d : ℝ)*t = 0*b := by
      change (((6*l-53248:ℕ):ℝ))*(1+t)+((if Nat.ble 53248 (6*l) then 6*d else 0 : ℕ):ℝ)*t = _
      rw [if_neg (fun h' => hw (Nat.ble_eq.mp h')),Nat.sub_eq_zero_of_le (le_of_not_ge hw)]
      simp
    rw [hk] at H
    have hx := expand_bound (a := a) (c := c) (z := z) (k := 0) hb hr0 hyy H
    have hc : 0 ≤ clipped r := by
      unfold clipped
      split
      · exact le_rfl
      have hh : r^2 ≤ 19/6*r := by linarith only [mul_le_mul_of_nonneg_right hr'.le hr0.le]
      have ht' : 0 ≤ 1083+1334*r+276*r^2-216*r^3 := by
        linarith only [hr,hh,mul_le_mul_of_nonneg_right hr'.le (sq_nonneg r)]
      clear H h hp hj hpos hw hk hx
      exact div_nonneg (mul_nonneg (sq_nonneg _) ht')
        (mul_nonneg (mul_nonneg (by norm_num) hr0.le)
          (pow_nonneg (add_nonneg (mul_nonneg (by norm_num) hr0.le) zero_le_one) _))
    simp at hx
    exact (sub_le_self _ (mul_nonneg (by norm_num) hc)).trans hx

lemma ridge_cvx : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => ridge x + 3/128*x^2) := by
  let f := fun x : ℝ => ridge x + 3/128*x^2
  let g := fun x : ℝ => -6/(x^7)+3*Q/(x^4)+3/64*x
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have h := hasDerivAt_id' x
    convert ((((h.fun_pow 6).fun_inv (by positivity)).sub
      (((h.fun_pow 3).fun_inv (by positivity)).const_mul Q)).add
        ((h.fun_pow 2).const_mul (3/128))) using 1 <;> try rfl
    unfold g
    norm_num
    field_simp
    ring
  have hg (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (42/x^8-12*Q/x^5+3/64) x := by
    have h := hasDerivAt_id' x
    simp only [div_eq_mul_inv]
    unfold g
    simp only [div_eq_mul_inv]
    convert (((((h.fun_pow 7).fun_inv (by positivity)).const_mul (-6)).add
      (((h.fun_pow 4).fun_inv (by positivity)).const_mul (3*Q))).add
        (h.const_mul (3*64⁻¹))) using 1 <;> try rfl
    norm_num
    field_simp
    ring
  have hh (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv f) (42/x^8-12*Q/x^5+3/64) x :=
    (hg x hx).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioi_mem_nhds hx) fun t ht => (hf t ht).deriv)
  refine convexOn_of_deriv2_nonneg' (f := f) (convex_Ioi _) (fun x hx =>
    (hf x hx).differentiableAt.differentiableWithinAt) (fun x hx =>
    (hh x hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change 0 < x at hx
  change 0 ≤ deriv (deriv f) x
  rw [(hh x hx).deriv]
  have hu := weighted_powers hx.le (show (0:ℝ) ≤ 43/20 by norm_num)
    (show 3+5 = 8 from rfl) (by decide)
  unfold Q
  field_simp
  norm_num at hu
  linarith only [hu,pow_pos hx 3]

lemma burden_interp {r l u a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hl : 0 < slant r l) (hu : 0 < slant r u) :
    burden r (a*l+b*u) ≤ a*burden r l+b*burden r u+(u-l)^2/2048 := by
  have hh := ridge_cvx.2 (show slant r l ∈ Set.Ioi 0 from hl)
    (show slant r u ∈ Set.Ioi 0 from hu) ha hb hab
  simp only [smul_eq_mul] at hh
  have he : slant r (a*l+b*u) = a*slant r l+b*slant r u := by
    unfold slant
    linear_combination -(r^2+(9/64)^2)*hab
  rw [← he] at hh
  have hi : 3/128*(a*(slant r l)^2+b*(slant r u)^2-(slant r (a*l+b*u))^2) ≤
      (u-l)^2/2048 := by
    rw [he]
    have h : 0 ≤ 1/4-a*b := by nlinarith only [sq_nonneg (a-b),congrArg (·^2) hab]
    have h' : a*(slant r l)^2+b*(slant r u)^2-(a*slant r l+b*slant r u)^2 =
        a*b*(9/32)^2*(u-l)^2 := by
      unfold slant
      linear_combination -(a*(r^2+9/32*l+(9/64)^2)^2+b*(r^2+9/32*u+(9/64)^2)^2)*hab
    rw [h']
    linarith only [mul_nonneg h (sq_nonneg (u-l)),sq_nonneg (u-l)]
  unfold burden
  linear_combination hh+hi+(2*((r^12)⁻¹-Q*(r^6)⁻¹)+19/40*clipped r)*hab

structure Line where
  l : ℕ
  d : ℕ
  a : ℕ
  c : ℕ
  e : ℕ
  flat : Bool

def subline (n : ℕ) : Line × ℕ :=
  let l := Nat.mod n 16384
  let t := Nat.div n 16384
  if Nat.beq l 0 then (⟨0,0,4294967296,4294967296,4294967296,true⟩,t)
  else
    let d := Nat.mod t 2048
    let u := Nat.div t 2048
    let j := Nat.mod u 32
    let v := Nat.div u 32
    if Nat.beq j 0 then (⟨l,d,4294967296,4294967296,4294967296,true⟩,v)
    else
      let b := Nat.pow 2 j
      let r := Nat.mul 2 b
      let w := Nat.div v r
      let z := Nat.div w r
      let a := Nat.sub (Nat.add 4294967296 (Nat.mod v r)) b
      let c := Nat.sub (Nat.add 4294967296 (Nat.mod w r)) b
      let e := Nat.sub (Nat.add c (Nat.mod z r)) b
      (⟨l,d,a,c,e,false⟩, Nat.div z r)

def Line.limit (l : Line) (d c : ℕ) := if l.flat then 4294967296-(d*d+127)/128 else c

def lineOK (l : Line) (z d low high : ℕ) :=
  if Nat.ble 6056574976 (Nat.mul 36 low) then l.flat else
    Nat.ble (Nat.mul l.l l.l) low &&
    Nat.ble (Nat.add high 1) (Nat.mul (Nat.add l.l l.d) (Nat.add l.l l.d)) &&
    Nat.ble 23592961 (Nat.add (Nat.mul l.l l.l) (Nat.add (Nat.mul 1152 z) 331776)) &&
    (Nat.ble (Nat.add 1 (Nat.mul 36 high)) 6056574976 ||
      (Nat.beq l.a 4294967296 && Nat.ble 4294967296 l.c && Nat.ble 4294967296 l.e)) &&
    Nat.ble d 18432 &&
    curveOK l.l l.d z l.a (l.limit d l.c) && curveOK l.l l.d (Nat.add z d) l.a (l.limit d l.e)

def Line.swap (l : Line) : Line := ⟨l.l,l.d,l.a,l.e,l.c,l.flat⟩

def clamp (v : ℕ) := Nat.add 16777216 (Nat.sub v 16777216)

def lowA (b : Rect) :=
  clamp (Nat.add (Nat.mul b.x b.x) (minDist2 b.y b.d 2048))
def lowB (b : Rect) :=
  clamp (Nat.add (Nat.mul b.x b.x) (Nat.pow (Nat.add b.y 2048) 2))
def highA (b : Rect) :=
  (b.x+b.w)^2 + maxDist2 b.y b.d 2048
def highB (b : Rect) :=
  (b.x+b.w)^2+(b.y+b.d+2048)^2

def outside (b : Rect) :=
  Nat.ble (highA b) 16777215 || Nat.ble 6056574976 (Nat.mul 36 (lowA b))

def Line.fee (l : Line) (n d : ℕ) : ℤ :=
  if l.flat then 0 else ((n:ℤ)-4294967296)*128 + (d:ℤ)*d

def price (a b : Line) (s : Form) (d : ℕ) (x y : ℤ) (i j : ℕ) : ℤ :=
  (((a.a:ℤ)-4294967296)*(x*x+(y-2048)^2)+((b.a:ℤ)-4294967296)*(x*x+(y+2048)^2))*3458764513820540928+
    (a.fee i d+b.fee j d)*453347182355485940514816 -
    s.c-(s.u*x+s.v*y)*256+s.f*(x*x+y*y)*65536

def flatOK (l : Line) :=
  !l.flat || (Nat.beq l.a 4294967296 && Nat.beq l.c 4294967296 && Nat.beq l.e 4294967296)

def planeOK (b : Rect) (a c : Line) (s : Form) :=
  let L := ((a.a:ℤ)+c.a-8589934592)*3458764513820540928 + s.f*65536
  let extraCost := max 0 (-L)*((b.w:ℤ)^2+(b.d:ℤ)^2)
  let f := fun x y i j => decide (4*price a c s b.d x y i j + extraCost ≤ 0)
  f b.x b.y a.c c.c && f (b.x+b.w) b.y a.c c.c &&
  f b.x (b.y+b.d) a.e c.e && f (b.x+b.w) (b.y+b.d) a.e c.e

def insideOK (b : Rect) (n : ℕ) :=
  let a := subline n
  let c := subline a.2
  let r := hitSum b (Nat.mod c.2 64) 148 (Nat.div c.2 64)
  Nat.ble (Nat.add b.y b.d) 18432 &&
  flatOK a.1 && flatOK c.1 &&
  lineOK a.1 (Nat.add b.y 18432) b.d (lowA b) (highA b) &&
  lineOK c.1.swap (Nat.sub 18432 (Nat.add b.y b.d)) b.d (lowB b) (highB b) &&
  planeOK b a.1 c.1 r

def Line.allow (l : Line) (r : ℝ) (d : ℕ) (u v : ℝ) : ℝ :=
  level l.a*r^2 + (u*l.fee l.c d+v*l.fee l.e d)/34359738368

lemma Line.swap_allow (l : Line) (r : ℝ) (d : ℕ) (u v : ℝ) :
    l.swap.allow r d v u = l.allow r d u v := by
  unfold Line.allow
  rw [add_comm (v*_)]
  rfl

lemma flat_swap {l : Line} (h : flatOK l = true) : flatOK l.swap = true := by
  simp only [flatOK,Line.swap,Bool.or_eq_true,Bool.and_eq_true] at *
  tauto

lemma flat_vals {l : Line} (h : flatOK l = true) (hf : l.flat = true) :
    l.a = 4294967296 ∧ l.c = 4294967296 ∧ l.e = 4294967296 := by
  simp only [flatOK,hf,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.beq_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

lemma flat_allow {l : Line} (h : flatOK l = true) (hf : l.flat = true) (r : ℝ) (d : ℕ) (u v : ℝ) :
    l.allow r d u v = 0 := by
  norm_num [Line.allow,Line.fee,level,hf,(flat_vals h hf).1]

lemma tilt_pos {r : ℝ} {l z : ℕ} (hl : l ≤ 4096*r)
    (h : 23592960 < l*l+(1152*z+331776)) : 0 < slant r (htZ z) := by
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
  have hh := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast at hh
  unfold slant htZ
  linarith only [hs,hh]

lemma fee_sum {l : Line} (hf : l.flat = false) (d : ℕ) {a b : ℝ} (he : a+b = 1) :
    a*level l.c+b*level l.e+((d:ℝ)/4096)^2/2048 =
    (a*l.fee l.c d+b*l.fee l.e d)/34359738368 := by
  simp only [Line.fee,hf,Bool.false_eq_true,if_false,level]
  push_cast
  linear_combination -(d:ℝ)^2/34359738368*he

set_option maxHeartbeats 850000 in
lemma line_bound {l : Line} {z d low high : ℕ} (h : lineOK l z d low high = true)
    (hf : flatOK l = true)
    {r s u v : ℝ} (hr : 1 ≤ r)
    (hlo : low ≤ 16777216*r^2) (hhi : 16777216*r^2 ≤ high)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    (hz : (s^2-r^2-1)/2 = u*htZ z+v*htZ (z+d)) :
    residual r s ≤ l.allow r d u v := by
  unfold lineOK at h
  split at h
  · rename_i ha
    have hm : (6056574976:ℝ) ≤ 36*low := by
      exact_mod_cast (Nat.ble_eq.mp ha : 6056574976 ≤ 36*low)
    have ht : 19/6 ≤ r := (sq_le_sq₀ (by norm_num) (zero_le_one.trans hr)).mp
      (by linarith only [hm,hlo])
    rw [residual,if_pos ht,flat_allow hf h]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,hh⟩,hd⟩,ha⟩,hb⟩ := h
  by_cases hc : 19/6 ≤ r
  · rw [residual,if_pos hc]
    rcases hh with hh|⟨⟨hx,hy⟩,hw⟩
    · have hm : (1:ℝ)+36*high ≤ 6056574976 := by
        exact_mod_cast (hh : 1+36*high ≤ 6056574976)
      linarith only [hm,hhi,pow_le_pow_left₀ (by norm_num) hc 2]
    cases ht : l.flat
    · rw [Line.allow,hx,← fee_sum ht d he]
      have hy' : 0 ≤ level l.c := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hy)) (by norm_num)
      have hw' : 0 ≤ level l.e := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hw)) (by norm_num)
      rw [show level 4294967296 = 0 by norm_num [level],zero_mul,zero_add]
      exact add_nonneg (add_nonneg (mul_nonneg hu hy') (mul_nonneg hv hw'))
        (div_nonneg (sq_nonneg _) (by norm_num))
    exact (flat_allow hf ht r d u v).ge
  have hrp := zero_lt_one.trans_le hr
  have hl : l.l ≤ 4096*r := by
    have hh : (l.l:ℝ)*l.l ≤ low := by exact_mod_cast (h₀ : l.l*l.l ≤ low)
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hrp.le)).mp
      (by linarith only [hh,hlo])
  have ht : 4096*r < l.l+(l.d:ℝ) := by
    have hh : (high:ℝ)+1 ≤ (l.l+(l.d:ℝ))*(l.l+(l.d:ℝ)) := by
      exact_mod_cast (h₁ : high+1 ≤ (l.l+l.d)*(l.l+l.d))
    exact (sq_lt_sq₀ (mul_nonneg (by norm_num) hrp.le)
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp (by linarith only [hh,hhi])
  have hs : 23592960 < l.l*l.l+(1152*z+331776) := h₂
  have hs' : 23592960 < l.l*l.l+(1152*(z+d)+331776) := lt_of_lt_of_le hs
    (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) le_rfl))
  have hq := curve_bound ha hs hr (lt_of_not_ge hc) hl ht
  have hq' := curve_bound hb hs' hr (lt_of_not_ge hc) hl ht
  clear ha hb
  have hy : residual r s = burden r (u*htZ z+v*htZ (z+d)) := by
    rw [← hz,residual,if_neg hc,burden,component,ridge,show slant r ((s^2-r^2-1)/2) =
        radiusSq r s by unfold slant radiusSq; ring]
    ring
  rw [hy]
  have hi := burden_interp hu hv he (tilt_pos hl hs) (tilt_pos hl hs')
  rw [show htZ (z+d)-htZ z = d/4096 by unfold htZ; push_cast; ring] at hi
  cases hflat : l.flat
  · simp only [Line.limit,hflat,Bool.false_eq_true,if_false] at hq hq'
    rw [Line.allow,← fee_sum hflat d he]
    linear_combination hi+u*hq+v*hq'+level l.a*r^2*he
  obtain ⟨hA,hC,hE⟩ := flat_vals hf hflat
  rw [hA,hC] at hq
  rw [hA,hE] at hq'
  rw [flat_allow hf hflat]
  have heq : level 4294967296 = 0 := by norm_num [level]
  rw [heq,zero_mul,zero_add] at hq hq'
  have hc' : level (l.limit d 4294967296) + ((d:ℝ)/4096)^2/2048 ≤ 0 := by
    unfold Line.limit level
    rw [if_pos hflat]
    clear * - hd
    have hsq := Nat.mul_le_mul hd hd
    have h₀ : (4294967296-(d*d+127)/128)*128+d*d ≤ 4294967296*128 := by omega
    have hg := (Nat.cast_le (α := ℝ)).mpr h₀
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hg
    norm_num only [Nat.cast_ofNat] at hg
    linarith only [hg]
  linear_combination hi+u*hq+v*hq'+hc'+level (l.limit d 4294967296)*he

lemma blend {w x d : ℝ} (ha : w ≤ x) (hb : x ≤ w+d) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ x = w+a*d := by
  rcases lt_or_ge 0 d with h|h
  · refine ⟨(x-w)/d,div_nonneg (sub_nonneg.mpr ha) h.le,
      (div_le_iff₀ h).mpr (by linarith),?_⟩
    rw [div_mul_cancel₀ _ h.ne']
    ring
  exact ⟨0,le_rfl,zero_le_one,by linarith⟩

lemma interp_one {a d L p q : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : 4*p+max 0 (-L)*d^2 ≤ 0) (hq : 4*q+max 0 (-L)*d^2 ≤ 0) :
    (1-a)*p+a*q-L*(1-a)*a*d^2 ≤ 0 := by
  have h := mul_le_mul_of_nonneg_right (le_max_right 0 (-L))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') ha) (sq_nonneg d))
  have ht := mul_nonneg (mul_nonneg (le_max_left 0 (-L)) (sq_nonneg (a-1/2))) (sq_nonneg d)
  linarith only [h,ht,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha') hp,
    mul_nonpos_of_nonneg_of_nonpos ha hq]

def debit (a b : Line) (s : Form) (d : ℕ) (x y : ℝ) (i j : ℕ) :=
  (((a.a:ℝ)-4294967296)*(x*x+(y-2048)^2)+((b.a:ℝ)-4294967296)*(x*x+(y+2048)^2))*3458764513820540928+
    ((a.fee i d:ℝ)+b.fee j d)*453347182355485940514816 -
    s.c-(s.u*x+s.v*y)*256+s.f*(x*x+y*y)*65536

def bend (a b : Line) (s : Form) : ℝ :=
  ((a.a:ℝ)+b.a-8589934592)*3458764513820540928+s.f*65536

lemma horiz {a c : Line} {s : Form} {w x y z q : ℝ} {d i j : ℕ}
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hp : 4*debit a c s d x y i j+max 0 (-bend a c s)*(w^2+q^2) ≤ 0)
    (hq : 4*debit a c s d (x+w) y i j+max 0 (-bend a c s)*(w^2+q^2) ≤ 0) :
    4*debit a c s d (x+z*w) y i j+max 0 (-bend a c s)*q^2 ≤ 0 := by
  have he : debit a c s d (x+z*w) y i j = (1-z)*debit a c s d x y i j+
      z*debit a c s d (x+w) y i j-bend a c s*(1-z)*z*w^2 := by
    unfold debit bend
    ring
  rw [he]
  let t := max 0 (-bend a c s)*q^2/4
  have H := interp_one (L := bend a c s) (d := w) (p := debit a c s d x y i j+t)
    (q := debit a c s d (x+w) y i j+t) hz hz'
    (by unfold t; linarith only [hp]) (by unfold t; linarith only [hq])
  unfold t at H
  linarith only [H]

lemma debit_cast {a c : Line} {s : Form} {w d : ℕ} {x y : ℤ} {i j : ℕ}
    (h : 4*price a c s d x y i j +
      max 0 (-(((a.a:ℤ)+c.a-8589934592)*3458764513820540928+s.f*65536))*
        ((w:ℤ)^2+(d:ℤ)^2) ≤ 0) :
    4*debit a c s d x y i j+max 0 (-bend a c s)*((w:ℝ)^2+(d:ℝ)^2) ≤ 0 := by
  unfold debit bend
  unfold price at h
  exact_mod_cast h

set_option maxHeartbeats 1000000 in
lemma plane_bound {b : Rect} {a c : Line} {s : Form} (h : planeOK b a c s = true)
    {x z r t : ℝ} (hx : b.x ≤ x) (hx' : x ≤ b.x+(b.w:ℝ))
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hr : 16777216*r^2 = x^2+(b.y+z*b.d-2048)^2)
    (ht : 16777216*t^2 = x^2+(b.y+z*b.d+2048)^2) :
    factor*(a.allow r b.d (1-z) z+c.allow t b.d (1-z) z) ≤
      s.value (256*x) (256*(b.y+z*b.d)) := by
  obtain ⟨v,hv,hv',rfl⟩ := blend hx hx'
  simp only [planeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  have g₁ := debit_cast h₁
  have g₂ := debit_cast h₂
  have g₃ := debit_cast h₃
  have g₄ := debit_cast h₄
  push_cast at g₁ g₂ g₃ g₄
  have H := interp_one hz hz' (horiz hv hv' g₁ g₂) (horiz hv hv' g₃ g₄)
  unfold Line.allow factor Form.value level
  unfold debit bend at H
  linear_combination H+3458764513820540928*((a.a:ℝ)-4294967296)*hr+
    3458764513820540928*((c.a:ℝ)-4294967296)*ht

lemma clamp_le {a : ℕ} {x : ℝ} (h : a ≤ x) (h' : 16777216 ≤ x) : clamp a ≤ x := by
  have he : clamp a = max 16777216 a := by
    change 16777216+(a-16777216) = max _ _
    omega
  rw [he,Nat.cast_max]
  exact max_le (by simpa using h') h

lemma radius_boxes {b : Rect} {x y : ℝ} (h : Within b x y)
    {r t : ℝ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hr' : 16777216*r^2 = x^2+(y-2048)^2)
    (ht' : 16777216*t^2 = x^2+(y+2048)^2) :
    (lowA b ≤ 16777216*r^2 ∧ 16777216*r^2 ≤ highA b) ∧
    (lowB b ≤ 16777216*t^2 ∧ 16777216*t^2 ≤ highB b) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hx := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2
  have hx' := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans ha) hb 2
  have hy := dt_bounds (a := 2048) hc hd
  have hy' := pow_le_pow_left₀ (show 0 ≤ (b.y:ℝ)+2048 by positivity)
    (show (b.y:ℝ)+2048 ≤ y+2048 by linarith only [hc]) 2
  have hy'' := pow_le_pow_left₀ (show 0 ≤ y+2048 by linarith only [hc,Nat.cast_nonneg (α := ℝ) b.y])
    (show y+2048 ≤ b.y+(b.d:ℝ)+2048 by linarith only [hd]) 2
  norm_num only [Nat.cast_ofNat] at hy
  refine ⟨⟨clamp_le ?_ ?_,?_⟩,⟨clamp_le ?_ ?_,?_⟩⟩
  · change ((b.x*b.x+minDist2 b.y b.d 2048:ℕ):ℝ) ≤ _
    rw [hr',Nat.cast_add,Nat.cast_mul,← sq]
    exact add_le_add hx hy.1
  · linarith only [one_le_pow₀ hr (n := 2)]
  · change _ ≤ (((b.x+b.w)^2+maxDist2 b.y b.d 2048:ℕ):ℝ)
    rw [hr',Nat.cast_add,Nat.cast_pow,Nat.cast_add]
    exact add_le_add hx' hy.2
  · change ((b.x*b.x+(b.y+2048)^2:ℕ):ℝ) ≤ _
    rw [ht']
    push_cast
    linarith only [hx,hy']
  · linarith only [one_le_pow₀ ht (n := 2)]
  · change _ ≤ (((b.x+b.w)^2+(b.y+b.d+2048)^2:ℕ):ℝ)
    rw [ht']
    push_cast
    exact add_le_add hx' hy''

lemma outside_false {b : Rect} {r : ℝ} (h : outside b = true) (hr : 1 ≤ r)
    (hr' : r < 19/6) (hl : lowA b ≤ 16777216*r^2) (hh : 16777216*r^2 ≤ highA b) : False := by
  simp only [outside,Bool.or_eq_true,Nat.ble_eq] at h
  rcases h with h|h
  · have ha : (highA b:ℝ) ≤ 16777215 := by exact_mod_cast h
    linarith only [ha,hh,one_le_pow₀ hr (n := 2)]
  · have ha : (6056574976:ℝ) ≤ 36*lowA b := by exact_mod_cast (h : 6056574976 ≤ 36*lowA b)
    linarith only [ha,hl,(sq_lt_sq₀ (zero_le_one.trans hr) (by norm_num)).mpr hr']

lemma two_lines {b : Rect} {a c : Line} {f : Form} (hb : b.y+b.d ≤ 18432)
    (ha : flatOK a = true) (hc : flatOK c = true)
    (h₁ : lineOK a (b.y+18432) b.d (lowA b) (highA b) = true)
    (h₂ : lineOK c.swap (18432-(b.y+b.d)) b.d (lowB b) (highB b) = true)
    (hp : planeOK b a c f = true) {x y : ℝ} (h : Within b x y)
    {r t : ℝ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hr' : 16777216*r^2 = x^2+(y-2048)^2)
    (ht' : 16777216*t^2 = x^2+(y+2048)^2) :
    factor*(residual r t+residual t r) ≤ f.value (256*x) (256*y) := by
  obtain ⟨⟨hrl,hrh⟩,⟨htl,hth⟩⟩ := radius_boxes h hr ht hr' ht'
  obtain ⟨v,hv,hv',rfl⟩ := blend h.2.2.1 h.2.2.2
  have he : (t^2-r^2-1)/2 = (1-v)*htZ (b.y+18432)+v*htZ (b.y+18432+b.d) := by
    unfold htZ
    push_cast
    linarith only [hr',ht']
  have he' : (r^2-t^2-1)/2 = v*htZ (18432-(b.y+b.d))+(1-v)*htZ (18432-(b.y+b.d)+b.d) := by
    unfold htZ
    rw [Nat.cast_add (18432-(b.y+b.d)),Nat.cast_sub hb]
    push_cast
    linarith only [hr',ht']
  have H := line_bound h₁ ha hr hrl hrh (sub_nonneg.mpr hv') hv (by ring) he
  have K := line_bound h₂ (flat_swap hc) ht htl hth hv (sub_nonneg.mpr hv') (by ring) he'
  rw [Line.swap_allow] at K
  exact (mul_le_mul_of_nonneg_left (add_le_add H K) (by unfold factor; norm_num)).trans
    (plane_bound hp h.1 h.2.1 hv hv' hr' ht')

def Rect.left (b : Rect) (x : ℕ) : Rect := ⟨b.x,b.y,x,b.d⟩
def Rect.right (b : Rect) (x : ℕ) : Rect := ⟨b.x+x,b.y,b.w-x,b.d⟩
def Rect.lower (b : Rect) (x : ℕ) : Rect := ⟨b.x,b.y,b.w,x⟩
def Rect.upper (b : Rect) (x : ℕ) : Rect := ⟨b.x,b.y+x,b.w,b.d-x⟩

def inspect : ℕ → Rect → ℕ → Bool :=
  Nat.rec (motive := fun _ => Rect → ℕ → Bool) (fun _ _ => false) fun _ f b n =>
    let t := Nat.mod n 4
    if Nat.beq t 0 then outside b else
    if Nat.beq t 1 then insideOK b (Nat.div n 4) else
    let w := Nat.mod (Nat.div n 4) 16384
    let i := Nat.mod (Nat.div n 65536) 65536
    let s := Nat.div n 4294967296
    let v := Nat.mod s (Nat.pow 2 i)
    let u := Nat.shiftRight s i
    if Nat.beq t 2 then f (b.left w) v && f (b.right w) u
    else f (b.lower w) v && f (b.upper w) u

def Major (b : Rect) : Prop :=
  ∀ x y r t : ℝ, Within b x y → 1 ≤ r → r < 19/6 → 1 ≤ t →
    16777216*r^2 = x^2+(y-2048)^2 → 16777216*t^2 = x^2+(y+2048)^2 →
    residual r t + residual t r ≤ evaluateRings (symAvg (x/4096) (y/4096)) rings

lemma major_inside {b : Rect} {n : ℕ} (h : insideOK b n = true) : Major b := by
  intro x y r t hw hr _ ht hr' ht'
  simp only [insideOK,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,ha⟩,hc⟩,h₁⟩,h₂⟩,hp⟩ := h
  let a := subline n
  let c := subline a.2
  have hh := hitSum_upper b x y hw (Nat.mod c.2 64) 148 (Nat.div c.2 64)
  rw [show 148 = 2*74 from rfl,weights_eq] at hh
  apply le_of_mul_le_mul_left _ (by norm_num [factor] : 0 < factor)
  exact (two_lines hd ha hc h₁ h₂ hp hw hr ht hr' ht').trans hh

lemma major_outside {b : Rect} (h : outside b = true) : Major b := by
  intro x y r t hw hr hr₁ ht hr' ht'
  obtain ⟨⟨hl,hu⟩,_⟩ := radius_boxes hw hr ht hr' ht'
  exact (outside_false h hr hr₁ hl hu).elim

lemma split_horizontal {b : Rect} (w : ℕ) (a : Major (b.left w)) (c : Major (b.right w)) :
    Major b := by
  intro x y r t h hr hr₁ ht hr' ht'
  obtain ⟨hl,hu,hy,hy'⟩ := h
  rcases le_total x (b.x+(w:ℝ)) with hw | hw
  · exact a x y r t ⟨hl,hw,hy,hy'⟩ hr hr₁ ht hr' ht'
  have hh := nat_guard b.w w
  apply c x y r t _ hr hr₁ ht hr' ht'
  simp only [Within,Rect.right,Nat.cast_add]
  exact ⟨hw,by linarith only [hu,hh],hy,hy'⟩

lemma split_vertical {b : Rect} (d : ℕ) (a : Major (b.lower d)) (c : Major (b.upper d)) :
    Major b := by
  intro x y r t h hr hr₁ ht hr' ht'
  obtain ⟨hl,hu,hy,hy'⟩ := h
  rcases le_total y (b.y+(d:ℝ)) with hw | hw
  · exact a x y r t ⟨hl,hu,hy,hw⟩ hr hr₁ ht hr' ht'
  have hh := nat_guard b.d d
  apply c x y r t _ hr hr₁ ht hr' ht'
  simp only [Within,Rect.upper,Nat.cast_add]
  exact ⟨hl,hu,hw,by linarith only [hy',hh]⟩

lemma inspect_sound {n b s} (h : inspect n b s = true) : Major b := by
  induction n generalizing b s with
  | zero => exact Bool.false_ne_true h |>.elim
  | succ n ih =>
    unfold inspect at h
    dsimp only at h
    split at h
    · exact major_outside h
    split at h
    · exact major_inside h
    split at h
    · rw [Bool.and_eq_true] at h
      exact split_horizontal _ (ih h.1) (ih h.2)
    rw [Bool.and_eq_true] at h
    exact split_vertical _ (ih h.1) (ih h.2)

/-- The top levels splice independently checked subtrees. The index bounds
the binary depth of each packed subtree, including its leaves. -/
inductive Blocks (n : ℕ) : Rect → Prop
  | leaf {b : Rect} (s : ℕ) (h : inspect n b s = true) : Blocks n b
  | h {b : Rect} (w : ℕ) : Blocks n (b.left w) → Blocks n (b.right w) → Blocks n b
  | v {b : Rect} (d : ℕ) : Blocks n (b.lower d) → Blocks n (b.upper d) → Blocks n b

lemma blocks_major {n b} (h : Blocks n b) : Major b := by
  induction h with
  | leaf _ h => exact inspect_sound h
  | h w _ _ h₁ h₂ => exact split_horizontal w h₁ h₂
  | v d _ _ h₁ h₂ => exact split_vertical d h₁ h₂

def Covers (n : ℕ) (w l d : ℝ) : Prop :=
  ∃ b : Rect, (b.x:ℝ) = 4096*w ∧ (b.y:ℝ) = 4096*l ∧
    (b.w:ℝ) = 4096*d ∧ (b.d:ℝ) = 4096*d ∧ Blocks n b

lemma meridian_of_cover {n : ℕ} (hc : Covers n 0 0 4) : Meridian := by
  obtain ⟨b,hx,hy,hw,hd,h⟩ := hc
  intro r z hr hz hlo hhi u v
  have hr' : r ≤ 4 := by
    by_contra! h'
    linarith only [hhi,sq_nonneg (z-1/2),pow_le_pow_left₀ (by norm_num) h'.le 2]
  have hz' : z ≤ 4 := by
    by_contra! h'
    have hs : (7:ℝ)/2 ≤ z-1/2 := by linarith only [h']
    linarith only [hhi,sq_nonneg r,pow_le_pow_left₀ (by norm_num) hs 2]
  have hi : Within b (4096*r) (4096*z) := by
    unfold Within
    rw [hx,hy,hw,hd]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hu : u^2 = r^2+(z-1/2)^2 := Real.sq_sqrt (by positivity)
  have hv : v^2 = r^2+(z+1/2)^2 := Real.sq_sqrt (by positivity)
  have hu' : 1 ≤ u := (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    (by linarith only [hu,hlo])
  have hv' : 1 ≤ v := (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    (by linarith only [hv,hlo,hz])
  have hu'' : u < 19/6 := (sq_lt_sq₀ (zero_le_one.trans hu') (by norm_num)).mp (hu.trans_lt hhi)
  have hm := blocks_major h _ _ u v hi hu' hu'' hv' (by linarith only [hu]) (by linarith only [hv])
  rwa [mul_div_cancel_left₀ _ (by norm_num : (4096:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (4096:ℝ) ≠ 0)] at hm

theorem of_cover {n : ℕ} (hc : Covers n 0 0 4) : H1 := of_meridian (meridian_of_cover hc)

-- Limit the number of concurrent kernel checks. Each small subtree has its
-- own reduction cache, released before checking the next one in its region.
set_option maxHeartbeats 4000000 in
private lemma region0 : Blocks 17 ⟨0,0,7680,5760⟩ :=
  .h 5760
    (.v 3840
      (.v 1920
        (.h 4800
          (.v 480
            (.h 4470
              (.leaf 0x14652813fec0a7718452eefb79f2ec14e78a863680b2f3d56cbad3f7a080ac6b184be2044a221db8412a082b28088021424819087e2861f75a2f87916647c2630fc2131632f0d77a6abf1fb1c68f9b3bb0e8c69e27a2a5707fae2e8a4701cc693288352d78a300d4a48c034db71ff181acf25aee5c6d2568fcd929929ac91c62a3e8b7830d189406fc071a6c03907cf6986979c5526f0a648f50e5643672dd609c8ad9f7a90214531f8ea3198044d1109c1f94c41a94443c4802e140070ea2b7ed8b038e05ea5c2fc91880201b90f40c77dd0ba492d936d8ff7ef1d3bdecc26dd1da713af777a105dddf5306bfad31432e1ce5c18a398fc77194c0225088ce0f4a620e4a421c2401705a4ae9c8813fb07328645ea558fcdc368d95a72e3b788ad0bb49e9027401e3924822f7930f054aac3f38cc99e951879ae2a83a3405c4d2ff89700c4a420a4a28e03c22fc213d26cd984fe95b43492477d4bc432583a9fcc351cad8ca478d01f801c6070203c391b84d4702608ff8bac04eff42f360c632998416968bc048c41cbd54f320c8968d324712117e95d5f4d6cec50bcb1a383a4290da61658808dc42e4ee5cd0ebff551914188b66310925f2f0120f62560dc8d6c2fa834af645919f7d9aa4f972c8eff0dd9e9bc22289ba034a0787d5afabe9769abf4bf287fc6d1a1001c8b66510625df12e04e4601a43dbc2cb896fff163791366351007a4fcf7873ce0c9d5c257c3a5b5033664e7d6c7cc5c82b651484f0fb2000f71d8eecf4227775dfc38f0f101400100002d0201123c0202f53ed2067c41be (by decide +kernel))
              (.v 240
                (.leaf 0x139a85d33b6c5512392c082a1ee5df27049d23fd3f62427e87905aa57fdd7bdf9124d4807cfa66520b31e6d1e674bcac782dc1189a531104438f0d84325903a032ecceb08b018b1b98c89250d1f77d9dae7a1893cd78e045a76ad029102c20bab32fe69e65c3002ae68360cd1453ebe9379b8bc0efe5849309e84821cecb8599247ff2ccb7698ccd700d11ca6220086be1a085cb207404557dc1587c34b25b190e6a013f3a5cda4c557b68792c0704d859cd21f64e907beba6c950ef3c583e787e0d862b9675a22bd1e33fe94047b5ebab7f19aaa12f6321f6ad498cf8f79d663396405c4929887e21bf8662182c81d012cec68a4774e56f9d643927c4fa1e3b6b5a35ed331b70e29be20596025f40a43ea461d451c804d0e6b3d9574058e33d539dfcd7fe68dab3a62282635e8ad6f49bae0ee8f74f321324c0644b2a084529887e21af8642162c81d03082a626ef96f53c69643c2758fbf774aa16e6988839de438a652815b0079043a012d4a499d2becbcc2e2f8bcbb682c8449cb1fa579078452ace0d00f6f63c74adeecbeff11580a7b388eb6ae177cd5d9e91181b084e2695043d10eb83e10cc4325903e05f5cffff2b77a963a6080a70cfcc843d296a14bf28ef040536240b6405ae7ec91481fcccdba8126794dea3ea6393dfa9da2329012df18a6e2b662c2d47fa20ce8f74f321263e024472a083f29087c219a4819065941e05250c842fb702193687dd38d8446513f2a51b722092d565e0f255361938b98e503cbff51917860aa1b65743dab1dd7aad3e0fbf9a0d292c4420c67300894223b8452a084329887621bf85cb006c1ca2761eb21d930138c0864cd1f80ee8506b97f1f938bc8834c11028a01e30526016a (by decide +kernel))
                (.leaf 0x147951332a62d70a6049c32565e1d3af263f19d032fb946d4ee902157b68f9cbc506d442480fb1e613a6288aa55108251111842ef0e1600d804013386e3849a5b17b6851a91efbdc0a3127537f145ef0269347691b9f03cf2c183c9903d0aa5eccc1fad7d0fe0ac211047bbc0644f7452bef06d7baa129ae53a7810bd51f85f331dbb102a2394844310cfc375803602529cfab2a6167074ec8a25165f82664fcae34cc3bd7604da6de815780f1d3f16603e7ad4a0c393d4f973efdc1b85268dd57c768c7707d953e35dd4f75d6ee1350831a3d4999cea85e2795441d94444410b343c10f043510a16410810a29feb20ea59f52e322c94167ef87227aa1c32ffc378e85225acd1e5444a23ebffb89b263c34a02fddd8d5b6d79197e62d1fecbe2a5b75a9e92f541bd16d2336d161c0a0562795442094844210c783c10d042b5903e02d801e70f76d96f0a5c8954fb5fb572d33ce8e36417c0c8924c2102b3016ba3cc93aff151aa894468d411c3bff1ebd8baf2a4180de63b03ab9d14ea526f2e1c1ba1ea577296f69d303c492a0837288884215f862212ac81d055e36f0d992ed22f27e460a73afb28f84429aa7f043cdcd0a94a0502a8016a085f034a (by decide +kernel))))
            (.v 480
              (.h 4440
                (.leaf 0xa3cc92ab27660c6fc4b6e77c7762756c83295e1a72a32e57dde7a416c440677de25fbd6064432c084ee0f4a6225888e9005c1ad05fcbbcd90c96c19f459938d7dc0b148918915f5b8867bc1fe8b333138951ccd022697805042fd77583221af65005d11d4dd1fc0d1c40da822477395326e8f042e1a1e4846f94e58c1e7a1ce64f2d81d1123799c4542f012189985f4913ad7a3573c9194bc9fc09a3630a1ad4aff21f8fe8f943ed019803c302ed02d28514f2f3c52b3194f899854711b4d2228f81d2b1f00b22019ff4de8722f91c15d20947d5f773bbf1320c0b3cd16fffbe2968003469c6d1f7a1dc418c41d8f8c390007e2fb8bc3b7f8875bda47ba5f834400100002d0201153c0202d040b2 (by decide +kernel))
                (.leaf 0x1479511280d09a879b17765ab4dfca46a1aea21525d1587e0ca039dad5336adbf5943fb0c99a49e2d8562795040e92c4169312003958032011b93e64168664a43d9a1e2a983f7349e16111bdb39216b42fd2b668ca5068ff3aeed88e308c20aeec82ad8aa4e8c8dc817cf7275661c51a90133600e89254112c40d92d20098080eaf9e7f51d8c548f6879a978fe20e2827fc4efa9f23e3b182919343c90ae2ab8ade940c728a4433c22ac379e5ba82113cb27c02c060e5ed12d8cec3cdcf343394707f47d90147f23b30eee745c12c8eda036002d40812070d4fc59a19b5329dcfd2cca4fd8e801723c76bd9df6f18760a74d48175f1ea9d0ea0bc98545b20208f0822895441893840b924420f0e44245903a00cf25655654a65847cfa19ea6b3fb2a3031cf5d98d8702343152d169f8b34336a652dc9adff8db1ebac4120fd555c01af56b648808ff5fb68c994f4a0667c985a11ee716044914caa20e4a0224084fe1c0850b207401f90cc769fbcce7f1c3433949c7ecf3bc59b762eb3b5a323192f440aa0078e9f8b34346fb1bfaa992c8e7ab374c4866d07a8986df9facdfd9bc48e0a1bc73f59e2a1c876c0b32f0744d2a882b27088e9001aac01901916cb1eef52b387564d0d1510dfbf4d38d8a9702f23b58f62a927069a52a61ee6006cc529c6b78ae9c959dee069adfa16f741845f2e883d2b40472a081f26888c9004c08f968c581338d0afe9343213f57e8abb60c05365dc09539d8a04869021e016a04ce02fe0a6103c3 (by decide +kernel)))
              (.leaf 0x410ff396dcd99f76708f332fbf6fc5e6d5dda0a2aa5f63acc2f693310055052eb8d53205441281088c1b4062b007c00223ac12a1b0d52fcc346fd6957ff01e990cf199f20f7269c2648d3bd76d8caf0f68c5f7202a5f82b0c628670e2c356294beca8e050b84218762b900044432824013001ae4f188718b40d01bd1245945fe74c943e847bb5bce65f62d524c65e174998a732ceb10e085785e300a56a2def5bcec6304de113fc7af0c9ba257259fb02dbd207c4729088c20ec9c90054018924cb5e8b4cacecab44755a97f66f592ca3527c23579ad8c549d5026204b381901b1e2c793980e2d15dba441584efe899fb1a318c25d807250110441a939200980c7d299e7c5e98e7727e8e92a66fe3a08024f2913e32afaeb83c51c0407c808d81a9c258f6aee96c21d63b3f2570d84fb14abdd04670ae096e0f75910c612fc0132690292724005ab005c1640d7d569718c2180474b594a87f0c7f90942f31ac8166457a4a50ff76aee96c019e9b5903013c48cec8ac443b174be7c01c26fd3fe027fe4b6d77bb4b4942e7f1acafe5ee5318f0aeea50788da0d280cb812d442c419e1997f5b1ebf8dedc2a61afd0acbc80f9cc4875abf324f0f3400100003c02010f41a204fe469a (by decide +kernel))))
          (.v 960
            (.h 450
              (.leaf 0x250048571d5be3d0e71e405214aa6a462ffacc49c65a7875bb3620a6260644b64876258858b0b58f803017f24909df3bfdb8108864e48000a415803200067be0f52b26a2331fa276b343fcbc378d55edbba285d9226a0ab3f689e6db792cf286103ccb61e34e8b33302644bb402b281ace122b522fa32a743461c6499c2c63d0ae2a95041693041c9352003d1099640d801ef87906361d9bf71fe89eab48fba2852e1023fe68383045533940a7c0e1a1ec091b7440e124587437cbf8483c86cbd50a834fc2d3b53e10e1bad3196855930191109751fec25917f3289c207a2894840f91c435f101600d805b26d87eadd9a489dbe8e4aacefdc8f9f977b0abbbe9764c02908d07a545d5db1f14c747488ba8df3b5edb1f9937ea20389eba45d66a03ce2a64f1cbdad2f28541bbd994c32ae90dd3a9e8c8fed60f8825010524a10a841ae0f442e5903e00f39863cec0b6737d37a2f0a91bdb6717562dce6a7a1dcae26e8ca4baad61bc7f6cc7438df6fd9a89caa8b69995de2d32e9876ca1b2178178fcac5a8558cdcd789b1db68b92dce9ff3feec99efe1b8a6531110438f0f04375903a0210bde14183669c5fefa2b6a623f56d69c7ccfab3705279282a13b40a858f26e3dd9f41fa0cea896cf430f0bf13f67e3cf539540e2b800e764120cfb4add74c1d927fc14e6dc87c59105b82312ca42228867e1d2c01b00ad6230cf1f334b9780d0c452f9f66d8fb054ab91fb06e057a786cc59d9b8d14684599fb0129de2a123050a8efd80b78f3dbb0b188724c63edceee8a0fd893f2a98f7310974f447f6763206bd08a2895044010ebc3858036036d62f2c2bbd77dd88c8bd5189fbd49dd575a95befc7cc8b7503902c30387059501aa0893070b0ba3046a0e6e0b43 (by decide +kernel))
              (.leaf 0x159a028676f0276baa91e5a8af1e3f7849629eb8dfe7c62693dc9bcbc9a0b874174df5f18fcebd6b2bc6e7119412d51300e86e445802dffc196f3ac3657178bdcad45a3dfea9dbfe2c6e95d4733ca5e5611f4cb148c079d1f6d113b8d76f039f10a1b44d4f36d8475da567d3ab80066f9f1fea1da71e45f2a88a0224886420cb00f008c8421c3852c12330250049083015d4ab58539fd223580dfcf9fffbc419562ee58c99f53c502b0025a (by decide +kernel)))
            (.h 480
              (.v 480
                (.leaf 0xc3d4d96a958aaa995bbc76edd24203aee20e43b94c112ae51588091cb5a2f249d29f4ca216a52e91461154a2420306f0202c01cffe882f679046bd12d86464afe0ffbf66db9430c5e771b02f9410771278363c6da7f21731c8c42d19d166fd90e4edfa3dd39c425fa605dafa5bc03cc81b0883a94ae3b1244f28907ec1a407ab0073ffba41f0f94eacb64cf9190badbfed10a8311d1e58aa6b917e9aea04ea05a5ed7465443dd3dc8197400014ef80fb09aba9c0c6bb57db37657f2ccbfd6e26c9aa64b8d93bbabaaf1ceb51573b5cfe1b89e5020e983060ec43b10fc41d70b980127ff4ecfea57fb58c11a327056c67e3e87a38d8ef52793b9904da502dd043b8393c7b083b92c02ff482b7334fb9191d98fa4996d10ba677a1316aa46c893a1e0970e56d7e353d546792c2dacaf2d83e239412003b580320027c262290e668fba15a25cb30bfa5349227e1a5a01ea6742c52e640a78078a1eb8613160c3d0ed9345ffc6766f82403b8daaac2500d069b3f26f372bbb129174b3cc7885534cfe1c777abb60d6a158964f20d3806905600c7ff8f4ff3f9be577551b24356ed7fa9ebfd5ed2de548118206a0633036e3f19a624b37473aebefd8102d8ed48d14efa231fa9739e76b4a561f400cee98a1aa6d9defe9637f8bc72f61ea981910c9e419304901e883ee12b001f000ce8718a90fb40401ed10c5881fe12d733e7bcb53c6b3c9054c8102d103c2059201e3 (by decide +kernel))
                (.h 311
                  (.leaf 0x10437b4574b51b1274089f17b64f39975a6b0dbec786ef619ae52788aa22cb70dce72eee42e8a65220364820bd03e80ea02f8081a0127fdbb378ebd9b6264cab238d86480022d53357d0c368e5f21c9393649819724dcd55a9b83c5d13696e3bcb1fb36e07a215cdc9a547b41530c68a22323d0fb296ebe22c8a652210d83980f602f60041ff8238ee2aebd7801e9c8df5f61fe7e586d3c1ef435e7603ea73e813981e1cd424ef59a027552f07229adde57264c03c2611a1e0b632ec5f914713849d829d2109b6a84b144a4422b07501d4058c0083fe4197de6e4a2ed4d1992d4bc73fecbc73ff41f976ce45b41f933966a22b0031cbfbe027c3eaf826a48b5227bb3ab0749a47c97b448b389e26d47ce300443201589a512111280d7fd8d3fd922d65a9651f261172d7fe0ab93e0fc3cb5317ead89d4b05023e01e204c3034a (by decide +kernel))
                  (.leaf 0x1ff439f97fcee524a9df75a421212196dd59f6a41a4911504195ddb5ad3f5646b15ca440b4924192080e170877019b026413b4026ffdb7b6ce4bc8ccbdfb646831fb002ce9eb880d7f402b715c9fc34549b2c2c009f9886dcd3e61676d42cec7e1d7d82c9de4335ca4f115041f645d5ff8f6a46b15ca440748e416207cc19086421ec066c0b104ad00abff6fb5bd3968323b72d91a0c5b3ffe6e702a85938754ac0b04ff502ad01e3d36e44b556a7d720e86c528a667718e1ba57bb155b412d9384fc289585304c0f91a77c9073de91ac5729108a413207901f406701234024ffdcfb71c1766c4f7fde46830e0ffdd52c948184b7771702cd40466c3c63ed2b11bb496aefb323d91bfa0c864d07bec91378c251279449ad4813e6ef0e31e6c1e0a73ff05c6715ca4421307301fc064c0083ff7a97d0d2aa303aead91a2c15bff08cb5244cb201577c0b55039028e01e3053c03c3 (by decide +kernel))))
              (.v 510
                (.leaf 0x22d55bd21dec5127625b2908a36cde2c61677d4e1bd703d9d41a494829e2ba28c940bc20c90896db59c761f4cf5b66b605f6c088624380e182a20ada0117fed1136b8c57663984327a18767ffc0d7c8ba3f5d8d18727bd4bf6b5f43dedb2652a45c24d3296c7ebcc49985c67bae6ae8aafcdb748443d1615134899aee024d743b235662162d84e89e0d7713734e1e93ba803a1a91042b70dd82b66041ff66cce41bd318ac940ca555ef1ffb413f5a36fd6eba8aca15534502f605a3 (by decide +kernel))
                (.leaf 0x1afece04a8e606250171928677c6a2e0e5b46202c1fe9a4dcdece00ac1813cc1d43e10fa2d944814918829401e40805a4280ed80107fc97ab2c18916c30997270999180079ebf01d3a582a35b243159179d4d8da49cb2e887573f2b9d1961305125a62e3108be1f063a83b8b9ac1bf8ee2d948818924831401a4180fa037608082d68049ffa2ced0ce441a799f9c92665a60012c9e00bab59f3602c8f75285a347a4b5bc4ae93d32564b185ada7bfb895faff4999266162e29a43718a2523d802976cd610fb20687dc3b8b652202e45209503e80424180e202c68049ff6527d69e9f19ee373c91b644dfff9e8ec0a10183d5a7c8ad5409a294a10b1358eb5f45b62ae9922ca470fb2afbabf4b0503322c48208e1d1ac4f5105879a3a8b252203a4620a903e80fe03660045ffadbbd9f425d99513dc89c645dfff999d28898dbeb6c9c86452a1d441e7d498e3ccdfd30aaab6f1acb135feb94687da50fd3666489d66dfea5ca17634d8340cc5e1060e62c948843208503b80264080d602768045ffaed1df4bb4590dbfcc89b6321ffe53ad616719b66b0bc86852c902a802370540016a0820046b0ab603c2 (by decide +kernel))))))
        (.v 960
          (.h 5167
            (.h 5055
              (.leaf 0x8ce5ca88eed117c028b3e25fc2e10693756cefd201e78d34851097608e289488139310179214002560031ff77d4c06b3a9beb1a3c9096a2e02f4274457033270c65c8a94d6df2452037c1b797242fb2c0656bbfff1b5c45de8d8a02bc994a4b0383480e041389650211d012919400b7fdb23f24ba3a6c97173241d9e880a7e9c90717adec5ac72279344408980f0e2b7fce3465fed39065c98e503ebb0fd6b0330d23db9450afc40de21289251212900c919400a7fb46ef27c7c76c650cb26919908127fee2af55df6343dee8592598810580f1435c26bad06536264331ced5172c14dc555acd803df8d61e5319033d1f65726ee0fb0cc7644098764d20f504380d202d60041fed27ad6b7fc59e8fd0c96f637e02ae3e2a56207689cb4c8584dd1a05f00b54d0379787333ab1b62b24b5ab41dfb4ce5486c59dc83a1220ea8440a44928903526107a8214060b007bfdaf27bb35e5b27e0079386c29c04743a08d5893c292c8743052c0409180b4813441e0e43c869316d6454f977320a061b6e29ae87c77d45c593c2a0bf798a0b87e50212504350029fec28fd1dad99a60facc9fe638a0264f007310734b626ed3f095a3bacf40437982647db3d4ed67dff0931e811c8302b3267e0110fc9e90033fe2f37d3dfb0affde1793eabce402883aca6d21cb83e84b5e0fd474101c30783a0e343f46d1b9827a2228ba5d3e016002eafeecb4a97a9b44cb525ba604a46951d7a6653367d74ee93c4381818302d93965999f79366a04ab2302e078443df5674ef8d640df130400100003c02010c43820288474206924b02 (by decide +kernel))
              (.leaf 0x115bf454626fd5dfe59e4969ff0223ceda9d9879300c6d2771621ce417c5529103326a039249060c11c053012b401effc32cf4a6a4b1b6cbb0295b4080e4ccec9745c79158b8824fc182c7ad0803a30323d785a83dd37a8ffbd2f79009be555a9c6b6042c8a652204a4b406e4920ad82880aa0256803dff7fd9f8a7cb60db25e05235dd01be8d7fd567c6611970fe9f0a047603c7cc2956c4543c010a89b1b7626a15930ca1a21e914a32896480478f436169f2393446c4113ca0423a031239046c16c05b01334022ffbb90623637adc9a16647a349b019577831a3761b640702193cb409dc0f0ea48dddf72108579b9cdc09be6cba8bef6b7fabb6bbb8e9c20ccf7eb187977c57be4c06380f88a4e210501191603380be02668045ff6e2ccd463c1ac7b87c8f166c6026a2ace63d1d4df99603da780df6e6965e2db3cb2a8b8d8982c72f023caa697876803451122c7728bd3485b14ca440dc9641ca08501bc060c0083fed46fada07333c38ed91dcc8d402b1e56d441db88ea4c0724efd024303c304da0783 (by decide +kernel)))
            (.v 480
              (.h 113
                (.leaf 0x543d510022300d50d07798ec337fdbc18eb1e8b824895b901245767313259206e2593c84240624780d203280a9a0107fef2af194dbb6d9ea4f2291a54803565706df36227db380f0a1a30104bcc62056a4d0b3d307b23884f4b6e01a14ebcfd0dd4b06f8be33696b3f49ec66c12a0744527107e80a48b01b406501534022ffdd40e54bc3ad82e2de452b40f00590fda7aa0463777b01d9430409dc078ebd659b1cc35b843a03665a8cbe61ddb385c66a4976a24e2427b3b57a9f55f29bca9cbc90030ec9841ca01721c073019c052d008bfee209a2e50134cc8cb91dccb9401c80f5809251e16efc07350bd027603c3 (by decide +kernel))
                (.leaf 0x8e75b18eb756e4e4db7fe202d6eb4b6c0e9cb3b34bd4043f930ada82864e2d124683daf44230f48f01e407701ab401eff32daf826beb155e1f06bdabf800cdaff6795a575759f22fd5cc6bf069c643c6c1c766bcf8b27a9bf4e2c84c211089420ac1345d3febf85b84f9d0edda56c61901c170f48f01cc07101934020ff8fe5fc1dd630916fb042dad5800e887cc37615d1263722855377dfaf630cf0f546737e4162b0a5028e7925bd71bec8aef1abe5b0ec5b1de4d964e178964e210101a91c81860de035207582e6804dff82d3c37df35babb6ac90d697e0071bcd927ad9af6240c8a15285027a025a9b99375d075a58b16ae32110c7aac9794e9b5c9fdb0e2d30d3809cf3967dab767c7e33c19603e2092c838405a4570b443d80e0817407c83068051ff8627c62e89db71cd3c926689e002d4bef302e57ccbc4c8bd5445bc2278c3efb0ddd1642661010603696b4b3f4b5e3bdca445e0494101d43cfb339d9182a2193083b40524580ea03580b5a0107fef5af2873fb6c4a32b2291a15800b14f4ad8206f99b2f21cd4a06db02a2a2ccb7d08860796c065993ff35b5209bfb10082387248cb22d6008e0e22c94881d92c837403a4380f203660041ffbbd6ce5a5c9aaf723c8a46732001f34d252c05bf3e7bc8735281025a01e304e401c607b003c30cd204b2 (by decide +kernel)))
              (.h 113
                (.leaf 0x10aa4e5661764f582781a2b40faa526b5a297c78fb3aee1217406664ac19fe94f0f9f5381a40887e4a20c582680b082a60a5a0107fe40977089b196781d814cdc8c011799907c963b0fb639106a2fbee9658168f14153b52fbd44440daabd96012bd7f1ca695a965e3d52b2fe169f9e14e81904eed4c0187a4920b582b80b882760a5a0107fe27efa92c218d338f814cda0401135b82072abd347e39100a282050803c7c246066e1066534349d3cca224094bfb1671b9886ff53333f90b119349b6242c8a651201e4840764920a182e80be02a68045ff83f9f94b1d60c9c5e052b5e1008308f55d74be2df5f01f94447236b6637b47f6e78c5c38c694517908a08b1c24d381fa95a8489736f964c6c4b13ca0422a035244063018c054d0083ff7e5f847cb43786825914ad50c01e3b7a79c1b066c3cc07c50e9024e01e304d103c3 (by decide +kernel))
                (.leaf 0x56efd61d62a25392a023ae7fa555da17ced034e13dc7f7d8d6596fc90e37a5efe31ca90fb137ed2330d508822592882e60ce03720bd83468049fe9ecfc3656f69d6b0e0f637630021517ef1d10ae74006490ab36ed5ed7111fce2814149489156d5da70355ea4f3053538d6d67a00055698d1f8f52d48927c33c15cf3e85b05a2392882f60be03320b583068049fed85bcfa0e267c7fce0a4374100403cf9e697eb96a876451aa58d0814640dc0d1ddfcb714e1822362bba0811a178e21fb8a109c116fdbc5edd6192fed26b18699681b1049301ac06d018b4020ffc9b8f46172b1d0bbf02a5b54800a393bebee75efab132209523409a4078c14a4078bed7c1ecbb9a8b156e294d4250ec58205138fea701bf3fd719c053f770d3e240be29f1b39a52b3c211149441930550181058c16b4020ffb239e94f8a339969f034dbbc801e36f90503365a923f22414c87678fd61c05e0d85689db77399fe29d4834b49362e8e0a966c21d318374eb89e69278b37d58d2c34c8322092603080c882860b5a0117fd5e2f9b5a318fbb9181a4da2c00eb83bbf2e634916839116a5ab6aa673206b8e3644921683b862299aac8de49aa4dd46ba85d63b8d92d673ed5e47ba499ca1d8580143d244067019c05cd0083ff11b7f15508c1e027c0aa6bde004887d97845daee61dc88252ad026901e3050a04b307ae01e2 (by decide +kernel)))))
          (.h 4800
            (.h 4080
              (.leaf 0x16475f66fb055c4c05db7a430776b0398d6693600dfeb180c096cc1be6a96ca1467a2060e591198a2851c0866071e2d28003feac03d91cf9d9a6ef1ca10619e069d9f306270f91e37379bbe17c800201d00f0703c2aefca2d9ab89f996695ac9708320d4c2d41f0bf2307b4bf08e400100002d0201093c02 (by decide +kernel))
              (.v 480
                (.leaf 0x2fec1452d3c77c37dd2820fcd125bfc9c8f41fb2dca30314172192a471a95fce01b124a8822a8014ffbf4bee4276b2b6f7303bdb50808daa6125b6c78d4bd7687d24eefad501c11204e3610b840fd305842212c620d783d09d81281d11ca44104a6822a8012ffbb2df6341731679b303c1af6804b1a53640e02bbc5879d8f8496901ef01e3ac2d017c79af9ff48e66c9e52ceb591a2d1f29a7ec2c693d081e81d11ca240cca0822a8012ffb570e0e79c0de53a564a53489013cd7c4078be596d65fdb21a9152040e07875580b68e45cb2cbc0242b401e97d7c9b1dc6931c0312a508240dca040bca2820a8016ff6100e29c326dc1eafe4ffb35b02d6500118ad99eae3418b853114c657a782bcd0ed8cc2bed3eb4c617c6732c01729e09a427a600eff54d86737f00d5703f651031fb01d704dcebc7730dc45e842f17d410d01b2043a03c907be (by decide +kernel))
                (.h 492
                  (.leaf 0x8a442d7bf2327bc8d793ce96eb1c5b07d780ca23551f10b7fa7ccb9fb9eaffb380b1648a0522795d04120f201f5a03dfe1a09c7a18768e529e0d3b6f10318b40716d78b74d9d17b1c8925b35093bda77260d79d3e25e80869ee53f2ca53d5d87ec0d4266507fb61dc61830c07c492b2080a005bfbfa0f9f7c04cf398dc1b96ce208a5ffc47cfa035c7611f63f91ea4087c065aab2471cc53e9ce49d87f3986de323fa257bf30c60f0447c08459bd65b0038865640f540097f7574f6c414d9729e183a0d7240d6c018960adff8de8fc4e12245a5aa22dd234f640b8b1cb81f74c8f0c14c08b1c4d1023e09640d4aa9803bfb4413d64004c64bb8c1ee69da06090fc2e60677f0521907e95142f501c802d203ee04ee (by decide +kernel))
                  (.leaf 0xd37660e48bd9591699ae77deaa96e41ac2a92250b786232fb9ee80682e956eaad5a41f36184592c2086421c05b01331020ffdd41d10a44b73954b0285d0c80e90fb6f6503599279814c9af324b89544014fc1c5fa9e1156bfed41116c29c6674dc0445f6fd91bec37f603522d998b62b961044210602b5a039ffb649aabbb46d2c6be051398d0202e939900f7c490c70295340408fc05ae087f9cc10906ed983d2de6e47b79a734686554a81237fc7ec316ecdcf84c62638258aa584109400b7fd92f6bb7d7db2376f8186e48c0bd3e8252df67766249911e977a043202ad317b84eed2a89642868e6edcff9198a5a2c30ed4ccc23a1b906e6f592c165133d11c552ba08a41fc050b406bfebdc771f84ad61c43c0e670f204994a303b307668a61c8c04c21a294a115386b1e2c8de869b33be014f511240431022c6a2fd2039104e2895d04350021ff51cbc2864f698c63e061380b01c1f6880121ce9e6c3ed08a4add01f00156805b11aca22732b364aece4ecb41405f23bf35e3bc35aedfff9a599146232839904e2695504520ee0215a035ff86e1cdbb2867cee8e078b753010869c8d4ce6e8905c1d0fe4a51023801e3069d04b3 (by decide +kernel)))))
            (.h 240
              (.v 480
                (.leaf 0x2b3be234d32c0aa7eebc7fea8b77b7b64c742b954fda80b59d970aaf9eebe78d570f44f2a2033249079014c056c4073fefac37fe45ed40b77c0ac70d60667d3c8888b1a00eee1f13dc6933c3a4d6383707aebd0b2786c3ea775d4a330c9a78eae16e37ad8096d00bb39dfd201b124a480d49241c2901affb90ce84d96b3b490702b1bc880dc52c59556300050180f29de2047a04b759deff5906e69b4191bcd86b003bcb2d4350c2cd404cb599d4a44d386c735c7ce0ea4138965340564820e60248099880f7fb704f468e619d291d8234dc541351b8c96ea5f390e9c09d4d910259016a9c124bc9cb6e8cd38d53bbe75d1957c74fa17f95f3e8794fdcf34ce1ef2a5f09e2894881e941017920833806d81e208d88117fd0217a86da58d2bb581fed84c05486a8e7fd5642b1cd91a69a1204ce05a75724c862512e79cb54447ed747de29e984ed5c4b7b8c6c9dc3d00fe71c33d77dd8a6833d0844329202323906aa4063fbf77bcb5e98c84434c1886b7e0aa9ab043f2d3d5890dc8a34c1d024d00f2 (by decide +kernel))
                (.leaf 0x262eee9b5a94d6cd8b55fca56d582d90ab5319d2406d8fdc5b33acf3e56c0e832f4a78ea2f9610129188049160345a039ffb22392980870b532e0553b3b006cdbec7c52ed9b974644d2898c14f0b48ef4565cc4b357088bdee63a13b88e96aef87d4cbb7f905ede377545cf892503c425253c1bc5d2c200d2290890184056c4083ff55cb34fa0adf247dc0ab753e02e3a1ce214887f724e04da7b4814000f1423492e1627d1136d58e68c6621c836616401997fcd28fc8ea1c0f69489e088df6d998d2c6b16cae80a48e421c06101731020ffbeb2d06261375a0c303add01806a0770537347b1caeb231d3f8652b2894101af252c1a4f28d03a8a414d5a402a3556baa1c0601e63afb0dd6432cea28be2c95d00b91884180b602a6203dff7191a9871a6d643ce062398d056dd17eff25d2d3d9711c9d1204aa02d409bc05a78f94e2e34ea99137aa0fe5f6339946da3249418b76fc4d90c6f5afdcdcb4dbaa82f8ae56405e48210202e80b5880e7fee826af77adb431b5812ae68c03830ba6e98b0acf39c08e4fed8ee6dfba238b0b7f23358af5aedd3bddf5f683bdad60d383503ef77e6ccfa29c5d3c53154aa80c49041fc0590163101cffdb11da5919b5dccbb0251c8f80792de789cae57589b811a9f1a04a602d7c05e547c9a542ddaaa3357e5e356ff4d8a7b958d70468ba882e19dd45af4caa9c258a65640464720fa02980a1880e7fd89a6ea7a6dab500581b0e1f40c04a57feb5dba9b5cc0a64dc1024901e2072502d3 (by decide +kernel)))
              (.h 240
                (.v 480
                  (.leaf 0x4f5b7233ec8490f9da5cc23ddadcd31e9ae94d6eaad65eb8410923395a8ec37e7712cdbd5d8a6e0b8864a20f602e608c8316091a0117fd2c66c31ce9b1a2238200e43c01e8bfc35049b3a04e59156a4b34daeab024839ec2305f21c57963d36025fa819155ca6fafff69bb0ec60787e5cfaaba268a25440764a20f602c80b981e68041ffa055b4fffa6bb644605539130066fce3d3736edbd1964492876d11259a41c466b080bcd9112229e11e769b3c9db8502bf5e333f24827f3e7c7510944d29203b251077014b040416b1020ffccd0e0a29db4eb27b02adc32806f1afb24d6df32d958120a10204ac03c609c003c5221d44470780cf75541e6d933dc0bdc8f383094fc185edc35b6899b6f30242591fb3c134b009a38707b1141c171049441bb03c413b052416b04ed009bfe646391e58ed16ec8c0fe6f7e0114f8d25957dc099c9c8a251a99a0c5c8c6184e9e3ecc45d963f4c3d76d13c867fca7b7747d9a670fda231f973dda10262294501d928838809582320ad88117fe4b8f38e8359f3e0b8156deec03a35f76288717a42dc08e502594fd9fc3255f0d1f83be91fb92174387f99ce4f72659f75c74418413dac318aa53207a4f40764920d181d8098828608da0117fe30077078ed9657c38156dc4403bc5710c02d36b237c08c4fd1026401e304e801e207c103c3 (by decide +kernel))
                  (.leaf 0x1d096a4e563c7492bfdfbc06effe62e4b94d51c188e88b774e56dfc2dba4d2c59cacd5aa83e8be57406a4820464680de03462041ff972d8a0b6d71f2826093bb7d00496afa0fa56b9b23d648ea956d80aa51f9e207382ec9b3f42d988c4834d9faa7d90cf0b273f6640b61be7dc093ea5a537aa5d0fdb139680143b249005224069019b1020ffdc5dca9d27b8303ff03d5d6b801bd0fb05a94616a7d7241d48a40a34070ea6221aacf0cf2bcb4e82ec8b62ed6881ae353f002acaa433693eb6a554004d9eb19916cd67a9821aa0262092884180cd81c20cd82068045ff83059d78fa6f3772606e3a65004e027704920c0640de452a998e641b67d37793345b83a4db892417b6939dbdabd70db773cb6819443536ef58efa75f57184572aa0392490830184060c407bfeeda34d2852dbc117c0dc7382011d72d5f3109b96251c8a7515d026301e2051602f3 (by decide +kernel)))
                (.v 360
                  (.leaf 0xfa4c0bae59e4eb3899c1ae7f8d3ffe81ad63717c6367746bf316944c06adffce9f7a9d08a2faf56c7dd827ee5d6518b0b62793083b609883060c483660c5a0147fc87a6840559bb860983a2e5dc006addfe49d6ab4c6df92d0ac9b20fc6187d706857025e46d982f210cf2eaa72f6b2536d1f1803534f066c26ce69d29b6a370a9c07a2492c83c80bd82a20cd82a68045ff814bac3f0f6d1a18607fb965002cc1fa3263eb8fc26646aaa00c3f0d5c2149fd334f7697625abb8f78b15a11c4686552abecb885dfc4362cebe93a941266528ef6b04c1c391249641bb048414b05a4183058d0093fee9537a51ead52067c0ff70da0064adee95ca17ed9dac8d0538502ab02d3054d02d2 (by decide +kernel))
                  (.leaf 0x5100e28a73cdb532d868508b0f65c16e8a69373a7e1ec782bac2c5037fb35579056ebfdf29d109f48d1b0acb9f46ed5c0786a4780f203a6099a0117fc8e3f808c968e522b9fa78ce0016566004edc6b16651a424abfb250cf170d094a842929a16b2adb68ae7f5cd66d0e90201f7740a15d1b0964bf77d7afaa09e2692c80b90a03760a483960b5a0107fd0f3e2191d9c93d8b83feec2c0075b9ffebdfab18db7936aaccb46d4754fdf3fc4b195bfeaba1a13616d57dcfcecad87de6dd37cb4870f79756e270fe8c22d7c211149440448701b2d01affcb74c82e93b88a85b0359db1801024ff2f79557f28bf229154f672bb7e0266237d023e07b92f47709ea6fb7959cf19376942b36ad2216c38586ecef91530cc47259081019304a41a304ed0083ff15fb3dc47ade0febc0d574c2005604f78175d6b32aac8a05491026a02d304e501e2077905a3 (by decide +kernel))))))))
      (.v 960
        (.h 4320
          (.h 3840
            (.leaf 0x67f73934232e8f7a87f7e3f5f2b74336c8df0951e4e6c12cc640e4bc70028a6010ffa664c41dfdb9056730471d9082383d51fb1ccfd1d5709d90645bde9e98f8e07a9f540286407214773a303d311b008ff9e9bc773dcb88c3cb046dd4881c59cf9826656f0a3ecb5c21087a202fe04b50825bc6cb13dd239a8961c194733a98006ff959ccb34e5b801b6304a1cf5817a62a8fff34fbb60e33c3a485063405ac0b4ae8bba6fbf200e90f086d85d0ab2ea128b2663600dff27019ecb796ed5a1608e397f038a2ef1bad308e93c5eef84010ed662812e3e9d8c0017fc51069befedb66d1d8238e3ac0b806cc6325763e0d511d7d2048372024204b5fefebfb04d9f6c2f736094b841047ec8f06da65a5c4c36a9747aa0008071016946e02f26404918b987101b03d41c97159e5c3b164d06c027a600afec917ece82db303b6f0a49a7b836f58d0161774ae6e08f6fa5b9000406d41e0c16702d0e2a58c201fb898431a4f06001bf5e05bc8a8d8ca19b5c432666a254e81901605167aa5faa7e8f8400100002d0201663482 (by decide +kernel))
            (.v 480
              (.leaf 0xbcb74c7752adc1b0a4c470e6d6de348d4d0f645b2d22c6f3390212b305e41d508c4124b0819907ea406bfe0f9b3bda82de1947c145732e0569fe4fa82ea6deea4c76401212697d27612812d55c52b02afc22366f097eb43f8da67201a5638007a574c019fef1cfa642ea6dcfd160a338ff0453d02121211dc0f9d6fb2048cc203a2043d1344626473809d8e5db1736644833444953244713410a0c1de0904104ae98043fe905f77ce1ad50d79c12f6faa02f4b8e596b962c28aa3770a0a29880ef0169cef14439cba459cf1c2f690793a4d414edd8751acd06c00bcac9802bfc1d8b717f68d638bdc1c46ede0bb44342076c81d9a9954f09521f4cef143b8caf439beec1065098414d115ce00631a4d06c006ca89802bfbde8b80ebced3d645c1d66dd60875189307fcda703060fee949423501bf01e2039b034a (by decide +kernel))
              (.h 240
                (.leaf 0x269fc31d4c836501ca33f2908a2e3253298571b597639d233ce39c47d74e68d59a1400e27982043a0d081195183d52031ff46d7e67afda02abae2fde658231864d1ac4dde3e96722e12826de9860b1c1e57c9547f79c7c55a02f364ad84c8f272609e62208e6038014930087fce4efe86e166b511b8bf78a2067c9094e3078d29bd57a17290f203ba03c50437ce6dde35c8b8e80af2146781dc3229b630b97b9fddad52af585e2e990822978e001595530087fe5e2e159069c9b9eb817eef240bcb9c244e113ab3133342dd23170c15d1824a73853d44a756d798d05ea8acb8125d4c23164c86c0034a69802bff1faf15cf3ce35038c0c0769a045d2a0bdcc643148489362dd1cc40750078a564fd9b9882b10c149c610396ad19fd59e9e733f546c9fe9c3f184cc40b4b67001d90272aa6012ffb5b1cb948737fa31f0461d0c817f73b0f336fadd58d78d92c45b5021602d30641052b (by decide +kernel))
                (.leaf 0x1f4b77a28c44de0afd346d6c04c6ed787369ac703e8d252d5ab9ab209f596d35c61b0562c980828612084180e481e959021210e0215a041ffa087bd2935ab0b7ae2b1ef58136016db62f65478cf819499cb3ca41463e589d8951e0e56ca6b845fbae87d858a322a3007ae2b2acef5ed044d084532f408c41f407a4114ae8141087011ad01cffaae1eb9980d22d757160f52c22ecff251c36f33e4dc4e266ed11394ce0f56ffff62891060a7a2586944f324db92091c4e45ff39a6bd97ddd978860a8a25e811483c80ec81e9590242105480e7fd2fef984986817eeb8b079d60bfe86b1d748ec128f604e25d4813600b5027b012dc102f65d800e4755523f8e0bb49f1475bb1e62e3cba4f25396db2dafc685d3ab7e3505c5330408b41b10312ab080a4063feeb5fa700ab4a5395c43bd7904fa946a3c6670d6d9b01d52f769751dc3bb19be01ed687371b601be42162def2e33c4aeecd9fc10c5d32104d2f1c007440dcaa9804bfecf77edaa533793c5c433cad032c5f1b5a8d3b77b43e439a56e810b80f18244007947bdddfddd91e8abf4c33862fbaf14488fb30261e6eb1dd05b9e378ca6420925c38010082395d02c2109480b7fece9601778dcc88ab814ef184099000b4d12de0df4cf914a970b028692b2129be61a5400ed73abcbef631faa719fa02442b2c3e8d265207e5a38010c82496130097feb12e27f235c744c3814eee640bd30237bee3765fa7f9148953a042003c71ef79878572a35f25db718cfcb87d01a832d419ba43d5977e348ca65207e5b810283f207a5740a083f52031ff52838b50ac71a6a6e0863b150414a90a4b375e8726c3d0e148f5023501e206bb03c3 (by decide +kernel)))))
          (.h 240
            (.leaf 0x27390c61a523d2b52ac2e4c22ce56b3953976136077bd41d410d01cc8741c79decacbf980e418cf658e1e6110944d2ba058423c058b4073fea2875464e36051adc8dbe1301431dee529e0d7daa164962746c53b7b1a2c11545dfdf23c27c853bc5aaac07841f3a6bb14cdf5092b2de66dc52f18a6920c6d85db9523056289610312119480c7fd6b5f54e4769450bb9047a2e05e667e923ee82ea49e08e26b08136012df173b6c79e60bf2488f2f52eb3b502a5852d5fba4e039d799224b0245d25fa6fc517c596114238aa5940d884652031ff4edbf4be959cb892e301e53818226ecc27024e09cf81629bdbee996320a2b0817acb0f2c0168cf8d2e9934b082c8429b7dcf9340797487d9baff49c0d8cfc4d80f89e5840cc84452035ffa02782e64772cf1760603c1f04b7326885326f52c9b02c53114095c078812f4096e69a178e61025f2fba49042247bf2d0dfb3f011d59f8196f4c05756bc53313482caac4b15cb281c908aa4063ff636b0f00b4e45ffdc0a977c2061163159043c684196050a68cc924117c0a716a065f604b5434f6d9bbe2560470f2d23adf07f9e5e497edb6596258ae5940ec8445202dffaa9391709370ce366054bb1f01d567acf60258003b5e450a624811200f1f9ed865361cc2f266464587d84ab1a47843bb5c6c2888ac100519f340399e49f0ee9104552c207a421404eb406bfe79c3449ce4dcd7fac109733a0982c107695f7dea7cbc8ce4acd023f03c3b143be1c87a6ab9a71088317b67aa423839f9773c68c3b4335f0c1ee7db8e4f0e8a514e84228961037210a0255a039ff4dd7936a10708b816085ba93053b658c81f6bd9e09ae46b254cc106e0ca88e1fbd8ef788e04ce921fd273ccfced107840123225f93c5980f89e584c021ff2c8baa733b6d33dc6085390d03ae9440095c0f62638dd0cf491101f303c3046001e20b520783 (by decide +kernel))
            (.h 240
              (.leaf 0x453b5a580e68750ee363d5c4a9393ddc2b42ff719ba177cac31c82f0cda151ffcd19879b87a0af16ca4268ae58604e4a52029ff6a5f876059b8ecdee475f8e8038a0bfb37bd573412b24a947376e6617c78839bb5bb1ceba1534961020157be6c513e5b8820ca4d8a0abcdda3dd3a7713dd093d948159ffd522f8b65940e480f9260335a03dfed243c272b1aa5f52e601e9880ad1ff9d104d64eac5725813e640a6012ce083706524046241b2c4bafe00fc872aed71e82275a41aeecbe5352f5806f57a83a867174b281e900923c062b4063ff29ff01c4eae643fcc121781a02792ac3689c1eb3eb6c9274e61024602d3d35a23ac12c3426768cdd7c4dc17d236e0ac9a5d26d8ff77fec189c00a3e120770f2860de2e965041211a0315a035ff8bf78b62e071b1b7606cbb7f027abcf0a300416dd7f02d93bf68a6308a5fe84ec7d29d0ee1797fe667cbf2253ff9097be78ba8e32e5a483b1d106c6c654348b659410884480be02762041ffaa5d97d4d86feec9e054bac30410a5c29eebad0fcd71389c9a04b203c7e7ae053a7eeec077b3ffd09dfc9d782e39a565ca4fb202f3de630b680254071b77628073d45f164b281f908b016ad01cffc0e5c92f44b85a4670365d7681ffb2c280b9f223f39816e9a83862b46416773f3b422085e0f735235a0951db01208dbff809cd65d1635e21db1316c592c2080421c056b406bff45a33f49fadd94a4c0a9745e033f0951ee4db1135d7c89d4c8d023501e304a901e2098804b3 (by decide +kernel))
              (.h 600
                (.leaf 0xbc88e557aa59c89f44f89100b6bed2b88f083544795b150c4c4eff8ad121a4fbfb0bf5d75557252807919e95c181988a4d80f5680d7fa619dcae7f6fc311baeb7c9a00b9b4607c5a46aa592ba5dea5f368983dca910679665621eaa5303eb92387f6f842a5ea9f0c6a4ef74792950ff1712a88725d2a0a18c80579260e0fa34084a1e92a03c80dd880f7f93a5f026f96aed17ba3179b6005466607dec66a96577a38ca8eb559a55114ec62e770d66778522471fad51c08dd60f8162d8ab374308a3bd867a974288b4147f184b28211031254071017b101eff868bebec8ad27fab72eef344022f0bea47e72e3d67d92e8a2e3c935867c0cee138207b4ee91eda8bf3af4860401552f2493f04cea33c7f84d095193ca5e6a418c258404646205a4880e203262039ff7db980332173424a6074bc79006ad1fb0a378b79b0fe44e29acea2506107fe6a19e8cb6763334617c1634ab5176dd529611543aa4e296c48eb400ef791b4cc7f184b0803488409c9101b4060c4073ff571703ea9ee5ff53c0bc78e600ca9eec5e11985f39fc8a152319a7c93fa5ed10e83c7f94b299b4a87b6702639bd22d0f573de1d7dcb19502799d2c846d6423c8be59410c80b91e0345a039ffa451883d9c72220fe05e3be500ac4d6a791fadf1a0f6450a846813080e16a20f3ebd3c38d42740514602dd17a247e7c2844ed4410d9f89af96277bc4327d32381522c31493a5007517cb0803c8a40448d01a405cc408bff8d371cbd1ce29643c0d676b200c5e3d263081c40974c8f3500d029b016b07b703860a5103c30cdd04b20fa10783 (by decide +kernel))
                (.leaf 0x14e7ac0ed5047e1faf96869eec03c6b5312592572dd23787b9765a7fde08c82b8dcdc6cea1e89e4c810a0028f1880e7f6437d80a2771137fbbc07cd5ff4a64f82d345691c8ecab758e5 (by decide +kernel))))))
        (.h 3600
          (.h 3360
            (.h 2880
              (.leaf 0x1e031c1ab145262f32afd9294e3232b093cd4b0094488b42f1e51d40ccee415cf782f10d6c2b9c014ffa231bb297ede242f71cafcf48bbddddbb5e1dcd058c0f245a5b9e37112edc83bf358e5c9359e142b7644f59c6c0ca518a2068e690a1d881e9eb05a30021ff3907820be9b95a8ee391f6c8ca34b9796910ce0b25723c510f407d8096a05672652c8b3ad1c612a8da99dcde2f31cf52860ac8b55b05f4950e643be0a66004bfe4edf2655fb6a1da5c87be232cdde72c36f89a4db08e4a220ca80f18259402c1979d4f99d13e6ab95045ae4839a8582ca36878205679218e85e21950212138e00d7fdce6ebbab06b82ceb92d7a9a1ec59a1334897e085f57a382803a03e4038702967b6a48c7dcf7d4e58c117280e06f07f202d966d620eab3624a86c21bf043214cc80b7f9956ef282a6aa6c1b9827916df40a43b3a2f7784f0bc905400101f505a280591d7ca38cbd395e481e576413d42c44d0f043b60bc42e19014ff7485f62f94cf187373a6ecbc360e090f1b0b6ed79560ecb8a00080d68169c0652998eaca585f38e43dbf99d566e487dc10630033fc97d7057b44e59f2fc28b737adf0b718b0ea60daaee53a0a8800200001e04034c3c051563a03007ce19cc0047f7e07e76fdcdbc98b785f4de4456754fc12dca0fd4e97d3e0e9400100001e02014d0783 (by decide +kernel))
              (.v 600
                (.leaf 0x14f5bc9c8267564e4cfa853a37d440fd6a7d06f1e4f780ccd84104d682790c070053fed2374456b362fb7dc6ebe1d050192515c2f461c4ff7d10a4605a2a658af460bb25a2b33737800b3b73088c63a9eb0229b985336021ff55ebc79939a7db96e379e9281c6dc93c38350bf77efcd90b448501b4021fc7eece774dd8929a681b38045a662a3627e0e99bee168d27bc1b0868412c85b3802dfe9707d0a551a5a3dee559e3685d88602035d77d6c4542d96a41e901e803c2afc08465fb02003948a346344835b6f0d88a369eb0219c18542170e0097fded3fe3ad666ac7eb914778a04674d66851981c2ce8f270cc2070d3aa9d6386557a2c3aab4236e78d6821f609e2b5df52118a67321890582168e00a7fcc44635fc71c525dd8342e8241d34dd832b0f8dc6bf0b6e194400101e703c303cc052b (by decide +kernel))
                (.leaf 0x29d4c072ffe898373a30b7b794cc1be405a1cfd29488a5ddbb231a72047b3d10d9431105b382082407cc441ec08141526020ffc867a50808e378737165041c0d385fd0840cb3f6e39917496ab7313453111849090ab5f502b19c2fb89b6c0a26f5a0e4a6218b1cd8ca3a9ec86ca1888289bd03d21808383a039ff8aab5376f9c4b402e2c6055824772b56056e75003bf22ed285408ec078ab9a0f2041dcb08617ded5c1bb17201e328faa0b5123dc2e8336bc51d4793d90d1432905137208a430906d01dd05698083ff697ecd354b80474dc56400f065c79e6bbe1cc9126b03852476aed8de062eef9650484fc904064fedb55b1ffe76957ca3a8f27b218e8059a08259b504a218083060c8838a0c130117fde94e002ad6e80d7b8dc7e2e1bf40cd59262f0aac4608423c68123810f825d81b7e55e8fa08ac6f6f557e6f8403fb65e2749f0d015d68412180e11b2e168de7b21b2861207e6e40e885d38035ff5f0f615125c16b8ee356004887b387608eda59a8a381b090d3b62a8f8adfc805038a1c903bfd0f67e50e47d4650493b90653de0c04094da81990b67005bfead6ed58f0b7e3885c6a3fb32e3eebdfc8a7f4565171b08e6a03e003c59f986c396436face399509d6c75467fe29e966606b3ab651f92178d67bc1988119b10412170e00b7fcf3ee44d516d6e7bb9017cc620e1fc276ac7bd188b5c926450d021102d3066b03c2 (by decide +kernel))))
            (.v 637
              (.leaf 0x109dcf4628dd4c6540e5642aa1be72df028d2b21f20df5a396db87509d4a5585740e8b66d414481f98c83860f703e4c041ffc19377ba99bc109ae28dfcf821b5964caa62a948f581ba93a303cacda2eb21b4030cf24f5961da5f2a3f482edb015bb45c726f558ed96058ae6c414c81e98c83460f30404c03dffa6138a7fb9b77952e2e5f7d837c563b2d25791d5f381da91b2047802d7c2c809e66ff9bcf5a9899ac03c94596c80df847782a36417414dc23174de413cd282c103f311058c1ee08a9807bfde3d75e27c35cee2dc86bdb10bf2f5132a595dafc37647ca3dac234f58f9144c5dc112d24cb7ca8ddd830891ecf3815cde4114d282b902d309c014ff7083debc16d55b0f721af52421b88a2a99313ab5097743ed19340784078b652f3a5649d6191931f79de094d49dc9853ba8098e80d807e349c881599505d204a5f80db0474c035fea80bfef78d997fe2e50ddcb8331b2913f1690dd36c56d95343dd021e03c3067d0783 (by decide +kernel))
              (.leaf 0x8c8fcb594866eea33dd62022494894458cdc9034ebafd7acfded60963b6d4f245ba30872339c1045208263211183f211a8344c045ffa9933a11a1cab0eae3420c680d3e53fd9ecd58830b323f53366099dc308ba0e9265512b259771a95bd43dcc279a31436f724df5e660edad3208b132845862339bd04b208e642106046a0e930107fec3ed2f39271a4bbb89d8236035891ee65a5d8d344cc8b34cad96b825f0110437101fa15aa817dfb9ba0a4b11e9c56d78e4ddc536daf5390b913f3a82e2f9bd048206e6320f4e80354c039ffac6355f01dc4260ee20e068812d80f6e5ae8701220b22252ec4097805a813c0066e017d7a8f637fd67513ec8b915d4dc20ba9348457defa17c654f66660eda52a57054a552052309b904e208e6420f5840c0f530107fea9cd83c8570658bb89c80c6046a37d1efb19d8096bc8b24b919318cf354de3d14b420c7f2de49f7082e66f8e0b34bbd025c7f3d602d34105b37209840dcc67001c26018ffd2b9b5e8b8df767f7105006418c507b0965d2604f2c0884a910224016a04b60197 (by decide +kernel))))
          (.h 240
            (.v 480
              (.leaf 0xd9bc9870c15cfe39b518f2e0ff28942cfb5a87446191513cd04dd1681cc640f2b632ddc18371d94035fa70645732106ec22908b425b06aa4093febf170f50eb70b645c60bf2307065ee1b1154a8d12702cd2e967ced7ef7d08a427124afb86826f58378c9a94444c84050aca25bd2d12df6f80e806c593520b24144c841ab086421509298083feaf3723dea36b8a15c603ed1094aeda1e0a360bf68702cd2a44099005abcd60aa776948364ccb946e5a2f07c5dee9c5bbb873c2a8d26f20a26740325c209e6320b9842c13183352039ff91e7aeb31dae7cb2e2b9f0e81ae501716653c5513b32331264408c0065eebc4d54985c2a79a03f161abbddb388a0665eeedc5bec00c659785a309bc8299a505920926320bd84020fe8484c041feda6fa83d61b04416e435ef38552979401810ce458b323792354093003cbc5481706d0e6e1487ba45780c701ba893cea6cc0ce379c482399901397882498a040c13583252031ff93d7cceef1a6aafee301ea381075fa84c5847095692e87aa3faf49cd3761d4b8ef4d4714223f0886b2d1f5c97911ec7339103b322037301041309c009c98053fec487d8d0633ccb1dc6ebc71037b314442e58f35f795d10946cd020301e3043a034b (by decide +kernel))
              (.leaf 0x28fbc01ecf0f466a08657d99b20b138689ac5654867f4c2fdf7f7345786672520a14d2db7f07223f486c137084a2d994848612084da10130117fd87ecb7f33736582b90e83c201905ee33da0967d1afda1fa9f032e364f0d693c82f99689371b34742f55c3b76110e55f192bb721128cb12e837013c84a34a7e118b6652109847212a8454c041ffa47f4f3a15c5dceae28a08580a44e7d792075dd774322a938f62baaeb44d3699a4beeb6d585235b9aa86253b3a9ce8001a62e581a0b37a305ef1380c398db421164ca41f308c4245090c19a9022ffcd4db41a34dff9fb714500d4072c0bb6e047b7595ad915699fa04ea03c609f80787ac2a89bccc0bcb449a3e504ff124aef08a48f739373bb7befa85a46c6dad1210b53123f0ce369bd04b20a665211a04aa0f530107fd60ccdeba172d73fb90d82f2025140e14f7316a342dda1fe9c4b9a4f32c31f1faa1eadc0f5612e2414f0c268247363736cf8246deac52bc4719cda8289053329080c22108f42126020ffcf55ad2d56e19a9171430284078b87c7cb2734d0cdf915699b38612c72f50430c78137ff4980daeb01104584c3523636ca7d5db9b52b5029184d882a9051321074c21908b422a6020ffca07ba33c8de7bb17144ff2414e05bf9ac87073d86c0ab4b95024901e304b503c3074901e2 (by decide +kernel)))
            (.h 480
              (.v 480
                (.h 240
                  (.leaf 0x3195f795f4c59f6e09fcdbce5ee34097c7d3f52b3f77d054c68274840efd48e3d86d10584637a82b8c26420f184a212684f60f5480f7fda05dbf59e6f9183b8d97fae039ec2e6045599c8d19c8cf4e1dba1b050ea7a5ceb4e4a22ba1bc67db5752f7b16f182c64ec32c23238df25081ce9da4a8cf387fd0722e98c834612084580a085160f548117fdbc3e56f986d3d39b8bf7da20911bff117ef83dc8fe05da65ad59458ad826390b36200341f9a584cd4cf34213797ca9a6d463a39e52960e4b7e3530c3e118ae6220ad846210602f202a5360f948117fd702ef08c86acf15b8bf7b9a0cc7cb0e2feecf5f74e05ca5ac813e012d82948259f06da6e57d45361fb4ffdf72618d23cfdfea8b36bc616123f9d92f25f900a4758fd71a38dd9f8c8822f1c2d174c841d3090423d09ac1ca9022ffaed1be9ba8dd7def71b0fd940adff198aad33bf60df919e994ba93ce9039e2d5b917b66df96339b31e932b7a93496fb49e6c101269d6491f41ecab45014e5c3ed08457319062c231087010909ec1ca9022ffb26dd27d96d88963717cf97435efee2513e7e9feb5c5da59ae2c8dcaa35f66b512d7b279dfef4491c2dc6f8130ca6fb2b8d99695f38ebf6d43b0581628984e005160e9480c7fd411f3562069ad28b8be7aae09729341f845f5829c3c8ba49d10237025b04e104b3079b01e2 (by decide +kernel))
                  (.leaf 0x21c79c3281d3941751522c6238317a981ad74a8d237841ec648fbb00bbe76c262e4bd3c43b8ce6420f980293484b80ac8129498435203dff4a675c3091c31b12e43602e80448a3806d12dad3285e8782848f2fb21fe7d1a29a06babb1af407c27ed64e8e22d8e4e101d0e22407fce979edf894910c8ca31988836612c84780c88199518445203dff97a781f451b9ebc2e299fc7806cb5fa9599b63f4da7229d3e070b24580ba2acd3fb5843513febd4bff755dc4fc30760a7316c2e395aebbd02a9a3214c5f30905ec25108901b903b2ab088a4073ff1a473c3e8b65e6ddc533ec301233be9aa1eee484b16453a73a813780f1828601e1d3e018abc080ab57fc984cee4ec3f8b56540eed08605e4647e8aa28a63c53eaf650246563ec1a46532107ac26109501310a0c2029020ff9eb1b4b08cdff7ef721aff9406de69e62ac3af5fb2991e29e1b2ede1a831249112b4f5ab2109b86f08b1e1004f6dd790e621a9015403d03419ff289a1214c5f319068c25108d017902529b082a407bff1fdf2251d36c3d8dc52bf1501539568adf94e7d094645426fac49409107aea64a8340575ebade01ab9464021f497b57c7c6f1da7059d42ceb47764a831ca938a03316cc2416b090421406640b4a8c20a9022ffc23dd77112d753c7714af91c0dfe637ce92526bf15c0a84ce5029701e3053503c307d701e2 (by decide +kernel)))
                (.leaf 0x53e0458a44dc34a17022a7eb00d2023a41d10cffbc284a5e21fa74c4ec7a4ba55a7a1105ee5245cf672046d329094c08ca0407ca3425b080a408bfdca5e3f4683a259c5cfe41c10085eeb206174b36d122d1bc5211e0dbb7d91a3f92baf0ffb0dd31bb4ac9e81ec54a20ea49e70c4c960303bce748be40198e3d2221021a318ca66212d84d214284560e148117fdc42c76fbd7453a0b960849a00e623e48e3716643f0ba302a1c390c46c7309fa83173d28057bf9fba8631b3662e1ab0078a021355b003c9dba1d24c37e330a858e1bc6732908ac26909d425b07aa4083feb2868279bb929e1dc8e412f00952e30f18ae34a6a0cd10e5039ea23c27b95e3510b718771845825ed5ff09fbc155c21aeae3665abbe54890d390a37e58c55184ca422b0944265090c1ba9020ffd557a17b2ae460e3716305dc019daec1dd6c4d519e9343053e9793beafe7c4aca2b6f4d0243fb17532af69b7d9e25f48a57fbfa8912e550c1526447ffc26956b20268c265210184a212a84a60e148107fe866d6abd270ce68b8b18146024c63f233cc17f6a66c8c14e6d028201e3050c025a07b103c30a6404b2 (by decide +kernel)))
              (.leaf 0x20710f0d5e896a53764a0819a0aa3296c8423a00dc851613603f5a031fc86a7d9fc26dc5cb6a7b0553ffe12fe3858faf2d9859a52ace3cbadcc2ae7cd772588211a5ef1c31b590ae7cabb7b9ae037f5e79c76428d24521eb085488ae55fe19eef9ddeb682b114a6429d01927308d016ad020ff879382f38eeb795b752909d4007746c49015ed1d47774a855136b24068118f093be74805ce3e3b5455e6f55ee1fa7d8f2fc9e43a8fb8954aed72f878e1d9f414a2cae4f49a97ba2338ce7442ba90bc492aa04c407c930192d01cff5879a7b35ce35ddb74b0ff0c022772c3a65bcd26f7a748d146770c1d3f31bf2263c027f6ac2013e73838bacba3631c97e63057ecebaa124cdfce418d26320fd81293e82e2062526119480c7fd5b9d3c6c7718d0cb90d81b200a1d1e2140fa68fa653a1dca43366d33dbc2ded21aa0f3c453169468f34a989b404b5dd9004617b3c355bed5a1a353c83a348c66120d184c211e037208255408484680a5680f7fccc7e044ea6e94f0b90c7e82028336f328a0d793d07c8e95009029903c3051a01e2081207830ae50782 (by decide +kernel)))))))
    (.v 2880
      (.v 1920
        (.v 960
          (.h 1380
            (.leaf 0x17e710a916330794a13007f85e700585cac71905725b479457d46e16a461eeafbbf545d7c6dd01c4699e9c41b1d06d77ecfb064351c886820f405af00b3fdc2a76f7508d7d1fac1ed715e00e3c9df4b6065bd0b60c03708f173828697332fe56613f35720a9bd2a2dc70b7641701653b3869843730f72f7b2e1ada84a1d8f04078d59c107fa6997507da19e9769845cdb8c011a4181688137fc79d9382d4ba047407852ced539222e15dc058c4d7abd8506176612613dd1b2dcc6d66292f4aefc23d93b3e1956a0be65f76befc95207a2591843e70dd83810bc42760c042a6f061fef828d2e87fda9ed3ecce25f86008722e2e9ac990f03fcc8d5b9502c90f02 (by decide +kernel))
            (.v 480
              (.h 135
                (.leaf 0x9ff5c08cda6e6123ed79276a9c833b6f0b8b660621a0069a2468c8dda007e9af091a1195bde4fe97447d3e58cecd5d11a8d7613a5a878726678f78b26f480b85a3790bde0157fe224ebb5c05b46c8f8226e81c00d70381636ed4df55c0f87239 (by decide +kernel))
                (.v 240
                  (.h 196
                    (.h 101
                      (.leaf 0x200ca03d011611d864961002a513b273603d3f3a629cbc58be5942e34efafa1adec65b3c4207a30efeb7d721e43d180815e7c89087c6ae02e406a9602363a51a6a2ef793c13c63acbdd483a1a8e24068bc42e109c423708e081c7ff30ee96543db9ac07814cec2c0062535b5d10da7cb1c0a07521 (by decide +kernel))
                      (.leaf 0x19f85ad7801180d578ef1bb7439cfb23fa2bf7be3d76eedf8932293e7d72556f0547825eca667ea2490ded4743941e6449638cb443b29927918a15ed8fa52d098c739cb37b521486a38106e00d8c442f10a44231069825108d41f107ede7ffb9466191a5c1133b80ecf08400208f4967aadd1680c07376a9adda5eada726bb9f5e2dc8a3410b987f60995e1567ab8391768e15146068b1c0186a8d7be8b5c77763232f7206c9eac5ed9c162bd53d5d52e8fbe9f5546ab3731670ebc370e47020bc019180813180850213384a21228402105bafff1edcce499380a17b0161e148006d1679b12dbdb4fb80acef6b9dbd991fc8e07ec7731e2495bbda0feafab55f00a90c728ae29e1ddd164da04f2c6fd96bdab688f53c014fc02278654fa4261e477e757965b1f7d3e29ccb6164acc0d68661b8e0416802a30101a2f109c4251059824108d41e107ade7ff89967b3569bd7e2f80aeef3c003963473490dd6156c055770103b500be077c025b (by decide +kernel)))
                    (.leaf 0x284dc1e7f348e66972e57dd5e3c231e1b1bb1aff552a76700a0bc48d56ba3bf3e43fddd961651a1a2bda8615fed15d2d7a6980a9a5da6e2f1fe0035a69ad03d987a1c8e041b804a32103e3110a84271071828109d423108c41fa75ffda5b876e287298f9e0583d3d0011dbc6df24b8dfae302a9e637a08e8052b722e0df4aba4571af2be97748190e1588fa3abf559fc7e495c65ff9c805bab598f59e3becb58c1ec4ca45e0d509299256a5d7b6865ba6e2f0fc3ed51682d01d806e1c8e041a1039c0f8c440b8c0429109841a10454261095421108441c1062637ff57b6451019c51075813ef214004feb3061fee09e4dc099781903fa017e (by decide +kernel)))
                  (.h 214
                    (.leaf 0x18d75ef400f755b768578658cadd4e5585147b0e3c5b4120567c1e216722193c1b9b9e7b2f4a0bc9237858a742fada6f584344fe26b7c4ada80ab8bc3ed2cd29a37b405c311b88430084622170856210883ec130844a0f883e20ed3effe8d5c7c5cd38be523021de5a8009e66960085b9bce380e8ed2b079cec28a3db79d3005fb258dcb1036de30d01c1ee0bceade8f40c96139bb55aaf19d43a3d1f397475fd669ee498dffcc77d43d9aa5c092faaf49545d51ae82be6ccfad8826178d841f802e3010b442a2075824107e0c1c7ff2f8669a725bffed181b6ee5400591764f356d92080c0c974490391025e (by decide +kernel))
                    (.leaf 0x9bddcfff937540180d71cf3319135da7a680b45c9c18ba785885f16aa14fbcdbdac42ae6d89840ebdff2882480445a970121f7b7e915db3356f680b8623610920148cc4068bc42d108842360a44245088422108a9d7ff62eff2fb9675645b8987bfa00104b9586d170b150e0483c50ca68d9e0b43d1d0575dc9d24539c28c48fa569f6eb710577ad4fce2f62828ef9225217e902cfa0e71d12f97cdffaec07112a5c0538c02c3a0e313fad34e75e0886236108e0128c842e10b0420709c422508042010804111056207ffa92e1daed9ca4d4b80d4f5d400240f3f31a8de8eb8c060778d03a3011ecaf845010a2342874fec0aa742f5785c4ae3bdef5af0afcc193ec9819d7e8a081c6102b791c9283256390df4bd9d7233e3459435773896133ffaf0004383ad34fb741386a3710820138c84098bc42c109042060a0425508842210804171052217ffaf1617be39cb2c6d81b6f4b400237b2cf0a8e1237bc0d677f103d401e3 (by decide +kernel)))))
              (.h 337
                (.leaf 0x66e32cf18e91f1ccf971c93a87042003481323941a237403f26d93bb878aac29888ed6b8dd9ed2e9eb0f1ca9f4b783702df8b3a9ace2029a2587a3a103e3310a20108c442a10b84171099826107581c10829d7fe81de130c59cbc47f81cef4ac0087df603e68d9d2adc09775059806fe4c54550bf32191167a163f5216c3447bd3c1f2179302dbc819d1cdc549c199b941d9c1ea3d5d58dcf67cc407a6d74962bb8b75ac6a4b387ca406e1d8e440b8cc42780223010a042c208dc18706e9b7fe3086548c31c322098350ecb400a37f8e6280d30c8dc16170d90360043a (by decide +kernel))
                (.v 240
                  (.h 50
                    (.leaf 0x5681b090186a4982af95dfa0e7c3fecd2d2ba337441b40e558501739c8c474f71deacc9e6f75aed22ac4bb540ea43feeb7c3702dfc374aabe9065c2787e3a105235109e0128c842c10b841c109182710820c1c7ff4c760ebe05cc46e38100f6a400443f4cfdc2dc99b3c05f76a9 (by decide +kernel))
                    (.leaf 0x88a9bb9d14640d7f986628387f3ee8f5fbbbb6a20dfb0e73978f01567c6fdd61f3050bbe6d75be006a2c6902676dcd2b846ed97152630c742154411d08271a085100a4662160813178838213b052210a84221088462060839103ffaeefcc46fb46533dc5cbe57000773ce55dcb7db08b02b5ddb64eb4a986372e1b8e1e2862dc09ac35e31a44b0b88819cbac57eb3343694929b19c525df4f9fd49c7314cb488ef8f642705ad935d26896d4d57d5016168d442680563310b44078b841f1095829108d4221088423a75ffd8efead5bda1f1a6e209f3a8003d265be235c1f9f980eef143ce6f9cf72a65abb7336992aebc5d74e2530e185d627e775b1190a50cf3036ef045e0534b3a62eca672812ebb9e5708ddd306b0b708a402987e3a105a35109a0138c842d10b841e109182810894211084421103a5f7ffab5e03e721cdb1c180baf82400212b3e281edeb60dc05077c5037900e6071201e3 (by decide +kernel)))
                  (.leaf 0x4123472f037a54d2fe9fce33a321827afafe6b393a07efd989430ec28adb542cac5384c7ce0943886f64092a967e56114c3f1d081d19085900a466215081d181052c14883ea100840212103f0ebff627f91cf83552135c5b3f07000d0acead52b7ce99b022dde768b243b4ec0760a1f0f20997555bf040f16415040db7bb9822bb33a280f6fe2a2de3abe8bb56b8fc720669653f209c3897064492a9a8236f13c3f1d08191908570094642148815179050c138838a0f083c21153affd435f3da34d15be3716cf924003a2751d9e2dbee89c08b760d036e0196 (by decide +kernel))))))
          (.h 1320
            (.leaf 0x30b1ec29c8e170f86564f294b49c932e9b11567f933cfe10dbfa2c661344720b07641db0684169042c139050412be024ff5c19cd66ecb81559b0bcdcc2800e9cb1587796e69ce726eda4160b127b4781a9e20f62adf4967507faf0de2b934814908824405a40810e04060d083a68041ff18cdd556ee67cfb2e1f8b519000bf17649af6bfda06e5e8ad02c79f4c81d780608ab4c30426b2f0c2a80200b384f412d32e285ee6c12c592207a2591842e70fd838107043560b8419106e01578061ff3506c0abf59c1eeaccc6a658a003503ea61d9583bfc5cc045a51027f0963049a0f02 (by decide +kernel))
            (.v 480
              (.leaf 0x13a17bb7a1e3835de6d8dd88f7f3c0b5f9eb484c5b869563e75ebc952ef3d696d759a16e2afa2d047ccdbc35bb68cdb8721c8e042b103e3120958108c4422104a3120122e609e024a61ffb3779242b5b7e936e32602a800457e952bc1ba01a38110ed3bb7d6c2420499150691da84e479b661b07a00e5593b3372e70daea4ea6ec90b8a140b76366708dea7f38e856431a2487a3910bc42f207d8138c842610463120b18288094821869ffb19fae5e55b11ecee315fce80057fe881a39bbd913811eedf20608078764ed615f7bc377a8bd435ad716e2991364b7865830b5d0944d2f1816e8e028b599627f0edbbef735145cd6049a8959bb7c4b52c59a80d4391c085a202c60411301d188846207460416304cc0c08316e3fea36f7dedc35a3d0dc93becd00160ad8875a3665f6b0299d3767cc71e0e1bc35a6ba29a59c4df3c9e54810498c8441a178b7a75c14438613715f7c08afee07c889ea87fe67d48fd1ab476f8768d8ab6a1286a3810b042e207d82e107c42e20a582180729b7fe334e0deea5ccb71f8436f06400722ba7f54acf3d3bc1ac6f09032e05de069d079e (by decide +kernel))
              (.h 262
                (.leaf 0x10d9d100123b22bf752ea7361d4b5be66204ef14955b1e501b78135a6d143cb3ecf1b4afa774730470fc78c0946a407c664159040c171058c0ec0374abfe694f75c7235c02a5c9fbeb7000db0eaf74933991570225c3f68f8ad48ba17db5d52c5febbc05f618cd0fb0d32e96ded4b87223c039a7920a3c1eafbc9d8dc90fc3f1eb01d1a1013189055415be01cff8ba5effa9ad2584d72c8f6a4003e1bd61a3ec7a455c0af6ea5027e025a (by decide +kernel))
                (.h 169
                  (.leaf 0x6b83de4c6358920cdaf856732bdb973b90de236b9972d0df6a8108fd0b7d8c6e01bdd4fbcc99c4b329eeb7e639aa822f13aa0285a3520bc82640ac8098bc8098bd81e807c821861ffd77b7568b1be925ee2120ab8000e26f4a005ac063980b2e81b78b5badc7eee942ec21c1110a644bc9196be3f8c90e0f8e346b10bb154242a6dd72ba33802c8863d603a3310704148d082e209502a20b882e7c04dffd3fb8866f1ba0c8ee20e0618000f4723c379a4dc0180b0e57a055002a5687549ea36530df2c6068399724e68b2f04ef99cf4f3ff87da93bfb610d8ca9754b5bb65d8d3383977e60a6208f18128d0420104e3420b482340b08088bc8028b981f807c820869ffd47b8e6759b8b1aee33a02a80015170a1ccda8d64d815ee5939ad03823ed7d8c67d4d3d1c5d0db52f9c44a7111a911f94c721bfbaf1b7ae154139ac8d8311e99a74bf112d8e1c433bba2718130b46c2128821199052c17101518105ac10c1030ffd2cfd33866d97d417204fe04001e6b8225f4d4dafec0b972dd030903c3063505a3 (by decide +kernel))
                  (.leaf 0x54a40245bba765984d69d52cb5e7a1ed62c8fc9777e912c67368180f951c869bd8fa0293f81b5fc4db45e9ecd2c0ce0b0202e178d482e209502d203e31203a30608a022208c81e665ffb71f61ee2dc33d8ae4120c18001e2eb2b6c5b5d05b8162eac34bb2e9ecb523bc5e6c42f827582d5f8d1caa51436dbc90c99b9c8414d8f15d5fe1e89298f5e398b662418c66642182abb1e6b397cd97218c030a466415301317902318901717b049011d30ffd9e3bea71ede7339720302cc001997564316db5a01c0b97581032903c3 (by decide +kernel)))))))
        (.v 480
          (.h 1440
            (.leaf 0x1dd941e4927ac8af0884ef41eb6fd826aab3c0b1db1e66cd07580d4642bbf8c8475cdeac981b72174471f903481610251a100f19105881010524163e02cffce19c34e4edd35d571c90163fff50bde306cc64ff7c0816ea1944de17c90c6327b27989972e11caa1329371ca894db44088ffc0d159e7f557f1108f3a35712e32e02c88a3f60ac80d8cc83172041ff8ffba242bdb3b296e395fc57fff31f04609b6fccb6f2205b30409e8078a6ee96b2c7d0fc391bf3f37fc67a37c8195affe0afa9bcee6721bdd7cb3bd62c03988561ba6655ad7a015c431f305e406c66417c054415be020ffc69ddd4820d6f2957292fa5c0005cff5430ac29284c0f26cc1029a03c3c28288a45a1950b750b7c56cf64e52f9e4fe037baaaa1040455cf4a8fef5510e2adb52d488dbfbec2b702dc4ebc8bd892208f982b20c482e72041fee59fe8bd99a26ab6e721e7c7fff86f2802ae6cb824b23e5a40724ae3838014683ad01fa3615bb4d3d1ef34d9f7ecfb516749bf6caa3293acacee63552e496496d499240b4e229b4a821286e3d68039ff319998511b705b0d614cb9c4fffeae6f42c04ca394ae4f530c0814183c1405f900fbee494682b1c66ff969b5b79ed7590ad60780a5b05a38c7f54dde546d68cd7772ee85420cf47e4150b47d005472d0073fd813b92b0aed25501c29e6d4a001202f846729681fc7c9ea5a010273078207dc12c2 (by decide +kernel))
            (.h 240
              (.v 240
                (.leaf 0x149962148fe004bb0324ce1750f5440f7e87c346dcaae83f5afdd730418b0cdc4cf38ad5f864423c94102700d226160585e35202e3220ad02720b48058bd817806881f20759b7ffaebd8ed1270a780b86d83de00000dc7c2f26965f1602db96cf2c600a25e07954d4d094a2f45fc02afed104d40fd2792131b468f7c3308332f4a5eb94552831270d83613324659380e168d48078c482a40a082e20162f606601b207c81c66dffeb5f6b093dc0ece6e1b60da80001cf1f0be9a5979d80b6e5b205fc01e7264cf1e4fb243aef2eede1b614c641cc95b3042af701f7fd8b4f762d62993d796ae1c5bb2174451f301119082e20b46a4181050814905c40245ec0dc03840f9036ccbffab66ed01bb7c8eb5c45414100010fe3d76ab4b46ef0171cb640b8c078f52ee19e0ab07eb6d0d9ffc1375d68c341a584f2cff82e31f6bdb230034eed5eba099c793d566efaa36e66845b1147c406a06040a46841810528131058416b02b00c103640c336ffd0efc50a54dcd8c571f300ec000563b379bacd36cdc09870810306025a (by decide +kernel))
                (.h 130
                  (.leaf 0x52658892fe6aada99f608bbc36580479b6cb41f78b5ea8be29529d1a45f555bb7ce81bfc13cc8e5d2baeb20c6238f881f40ac8168d48108d082f408482a20b4815c04881a206d9c7ffac2d6c9cd712178b8698459fffe33d6af6567139ce02cb8a4fade1ef724f5341227cda5827e4c3316662d25d28414994bd5478f3b87ec6b004061bc5c1bac70574c4eba0c6238f881d40b08168d480e8cc82e408882b20b4812e06c81b66dffeaa762c3e9c2c726e1a60f77fffa975c58199c0dff80b0e28205fc01e7354799e37ef53ff52b32a868c73d990c2b8ca90da252a420324a34ebc7c1b8c51d0eccec20c6238f881940b88158d480b8c882c409082b20b9f001a661ffd40b6e9131c011fae21e0ba7fffa9f5df80d9bccf380b2e26a057003c77c702dcd61448798eb22e1e27d5c2a116a69e801b039a68b000c6206e3501fd5110aefe2e0dd6382ba626dc85f11c7e40da05840a46a405c66416a042415105af800c334ffd20dba31eadf5b757147049bfff61fc28f82cac653c036708102f100b6 (by decide +kernel))
                  (.leaf 0x17865e7e6bad7a9777664844634b2b1d2de344ecd9b7490f259d25aed4dc509a2df17f43e3c941107df88adc0088623620423320b902420b08078bf819207881e665ffb32f4eee99c7688ee2ba12f7fff12f141065a74331808ae6a30ea69ed0879454121d4fd6b6fcfc5e9322d49676b549b06de1873ae5abbdb7c92d385c62fe87c7928220fbf114364090bc6a407c664172048416105c409a02500b903a40eb38ffd781accb02e27bc1714d081bfff7e799d330d1339dc03b7289030100ca (by decide +kernel))))
              (.leaf 0x28fa8e2828a3e6558df26a7db98b062557ac0f8b31baf6c0f5a2b7a10c4bd6fa874792822903f318bb82d0d46c40a468417a04c417101d18303100e1044411332ffe70198b0bce70ac372570c0bfffaaf62c362d993ddc0f87445a48ead5673f826f5cde03791aa90e0b0ea1abc688e24d7ec1e9c29f086414c07ea375b1c4dc2bffe4ad64e95e1b36d61386a3620363220ad02a203230204231607a020208c821669ffab2f4296edca524ee45213f800086eaff045b6349d8130eb536835ec7e9950c0e6005318e59f8c2ce796c1a2fcc2dc00a8ccc4cf38ad5f864423c94104720da362a0d86636203a3220b102720b880b8c181a8074821207d987ff464d411ce71c75ab89984ddfffffbbb3dd66b4b95602e3a20dc6fcdad4f705ccf3f6c4dfe9aaba5fd343c1df6f651d39db100653f6936647a9c090381c019b44cf92138104c2f1a900b189052815100f17901718303b00f104240f32effe7dfb0d1c2e19587712f078400047f76787ad6974fc05c744102ef025b05dd016a090c04b3 (by decide +kernel))))
          (.h 1200
            (.h 960
              (.leaf 0x27e5ce351076074877521f1dbd17cad08cc173e60675ff11391b9f079c7ddcb9b34b409a4c5c1a6e178f1c38a73764b00b43b1f405ce008bfef0575b5963616a35c903edcfff6d8e9a383ad2964b6467334ce0e0de9e097f1a67fd865f29428184561d969b174507d26e0989f6d42dbcb0ab4d949dbed8fbf44d20d952061c87a3e80b9c00e7fda92f6b08f695956b91d7b95fff437d48082da35423c8c66655026f03c3d49e385bfa6eb3b60a6b72e8ddeeaf0c15503db8606881864f42ecbc7546edd7ab8825cc4f6167fdee1778da6d8b064351ec054416b9022ffa49ec0fa8cb9a2f870839def7ff77d787dd95639d127256186967df9aea016e6da8cedccaf5eb6a1f3579f89e38368e029f26114e0f4a6367c63646a1745125406c414301b1d9068c05472d0083fdeabf449024ddcdb9c2a371b5fff4c8f74ea696a1abcca0e5a290272078205240c32 (by decide +kernel))
              (.leaf 0x17df6a35e0cb22fe1e46db281ffbe5527d001bac95e0cded7b692cf5861f24b4d03d5daf403a91eef76596268823e20a101c200631203a3420c981d20948197e05dffb2076e3c15bffefae32e0867ffd41313f3026e7504b222dad77fff655d4a1701e7927ab50344c3c2d6fb4eac9f1cfd63871746e04bac422929706ab95e7f74239deeb318430fc7c413b060403466418ba026ffd475c35006dd166171970123ffe71595fa93b62a5879118d2fa053203c531ef0d7317c8cac06c788f6553afa192259d6a868f6d319aff2856fad24a8f89ecec2a320e686ff9430fb159e638268863f608c83120c882e8095f0147fd9c2e89aa26ceee7b9707de9fff332c931cf1b40bcac906692502b904b3 (by decide +kernel)))
            (.h 240
              (.v 240
                (.leaf 0x7f7f2ba7ecb7afad8dabaa842748d22aceb029d19dfb693e3515ee70735e7ee1f0838ed3b3217c471f904a81310251a10251a9062c131056f80abffa756b3f30b898155c474204fffc1ef4defe3202ca30191bd5697c78c4a5d9ea6b147b0911ae0c8143cf7594a3239c312796ee0a74137f8f5fb7c0c0ce2cb76a42f88e3f2085029204e34203e3420bd82720adf0167ff470da7c6d7044efb88d8309fffa35eb254263cb5b6031379c815780f1ef4dec8245a57151c70b3b60779af9bf4457cdd54c49b85dccf09c2929ffbd7e032861f63b4e4c45b1147e411204c407466406466417b048414be02cffccffbd764ede93657205021bffe0ebfeee74c0e1d5c0a76ce102af025a (by decide +kernel))
                (.leaf 0x271bdfcd586f4292bb86865a07d25cf831fb1aff467450b8295518edc678010e990be00e9c73fc1c788b2228f882940848108d08148d88098cd00f20888292079f8177fea32d2eded7204bdb91c83e5ffe9d9eed54f6337b060663708c71caeec65cc9b597cdd6ab8cfb8f755fcfe9a29aa7a3c9eecaba714d46ccd51d90f8abd80e9c73fc1a768a6218f8828407c80b8c88108d48326080827206df8177fe7d3d843e470c619b8bb831dfff349c0daa49bf7d48c8556d2502db00f2 (by decide +kernel)))
              (.h 240
                (.leaf 0x6805578a4bcb5598010ffd0354ea61669b75b577df8292f78198ee0d1dbce3e8940a6f919f6e11adcd7659d041ba5ceb8ac5afd67064311b90211a202c4131058410bf003acc3ff6f9e5150839fd89dca7431efff75be6f225b43f753041dc386e65f1309ce25b3d99bcb3b3607ebda4f5b8b0489170528a4b15fbaf56f7df887b9fdb9fa5e3fc4ef2d59dc353feb26ab5ef3deaba6ec5a4090ac6a402c6280f90544171039809903840fb36ffdb359c80bee6276971cb0babffebab8f6150d2d4d5c0887281c65523a035e2e03e9492491a1a441c4b69fae79e17afc576482b9ce0e6bcfdc3e1071da7a683088e3e2095027205635205235200e3160a082c7c055ffd7c746b1edc92b7ee29e14e7ffe4b763f6859adef58102e17ba4f8d4a377af1def8ccfac0f9f2a60b6e2e322cd82895cb59ce94a05e45be5a6df1ebf6e80815c596f5506311c7e411205240ac6a409468418203c414905a40c703240db38ffeb0faab646e2ecbf714d087bfff5dbb46fdccd0c96c08070a102f901e305c401e2091203c3 (by decide +kernel))
                (.leaf 0x91521dfdf9288457fd02f97171769411a1bac9d33ce1f6b2b5ef01417a91ddf7939076f65d563c19fdde0c92ee710dfc2b0dc6e409c68c149013179048fc011b2affe305827ad8ebc4dd729b12cbffe6375b4640daac24c106749d9d09f5528604dd40abb2d476d09bc6ea6e3f19d0c09716e7ea5ccd9e49d2745e82d19dc353feba7c85968feb0371f6201b0c46c405c648109058406c6040fa02300c9040411b32ffe0a58e186ce955db72950ee3ffefef600ebad9f9dec0ff7461030803c3 (by decide +kernel)))))))
      (.h 1440
        (.v 960
          (.h 960
            (.h 480
              (.leaf 0x1ef95a70415b40936d2f3eb4849aca4cf085f2acd6ffeff506981b7a505d464780a476525f5c0361a91200f8f582c20fd83220ada8107fadbce6cf066d6c52baa87b71ffa40def2b98978eb11ca4a5c4da9a372ff847367c0ae8e4550446d0e22b3a061df73805eb6b4caf638e2b537678e62a92c83c60a883660dc8108f18078e1a00f7fa330f8a1a268e1ecb9ee7951ffb976edf7a797a2a1cc9405ea5db3fc1941fed55909f15a7db824fc4192622ccb68c6e10e7370d23d99e0a8cacc2becfe1bc5325907901ab06841d306ad0073fe365f10dc42e4b0f7c1f27671ffcd75fa4a26963ea2ec9435aed026803c204f40783 (by decide +kernel))
              (.v 540
                (.leaf 0x15705c1d9481d220fb4bcd729ae1eb36f5ef625fcde5c7e40d514014c6f95201c2b83c906a1e8fd8178ee02b201e347203dffa9e74c204dc7bc3ae3621007ff9a4332e2666bb081f2259a3566db44a883982d36e86286ced05aa760409c6fb9f348a64c601a344a7d519c8f4f17bbb6b966eddb92fa4170d478416b05a402466419ba024ffd0dbb53aaae0625771ad041bffd40f9d5d74b57d20d9120d0aa052a06579e76701f012758e6f97fad16b0ef84a6a91d10e94e49ff739baca7eb02557bc0be0fcca0f8c9094b65eee9a2c6d17b02c2d1d905ac1490644195030fc0b3fe5e96f050c37b78adcc8bfe0ffe506eaf99fad09298e48032b881610177471506dd498adbd59b3cbf3c467e1ca1c13193b8da5b54f5f0fe84944305d37d2b86d2e212bd26b83bc940e86e3d20a182c20c8830806df0157fed53e678206d6156b9417e75fff25cd58105da1f553c93d6525029b021fea8ca347b524dcb3c657a38f6d3d361983bd48d5e6d4bbb517bdb79a29d226c283c7c52b41f0c0211d279ccc982a178f58128ea02620bdc8127faac1eac4ed6c6524b9e27c3dffb2d2e12e5d58f815fc90e625d029c02d2 (by decide +kernel))
                (.leaf 0x28d2bd1968972a55394c946ecf4457feb5dc3fb7147026c9c834a5cba812144d2bb57a93bf265d5eb745e54a978607e2190583520d203172041ff9b8b32acb5cda2bae81e0e07ff53fb48e1b569d4eef283591e773c14708370402e247d83e4900a7f0392346c191ebc83464101e44886515bae82fab767794d2ae1687e4060323820c582620c4833a075f8137feb12d4244871ba80b9e381a1ffe290d5103a1a30a3fc9fc63d5029a02d3 (by decide +kernel))))
            (.v 480
              (.h 300
                (.v 240
                  (.h 112
                    (.leaf 0x35554e63a60ac9d990ba9e03837041ae505bc94f60eeefa89078c7cb26492f0925432b534b68ccac2d11e85a1d8f482d60bc80c8d08038ce0202075f8157ff30bd773eb70ecfab8a38351fff4d7c950149b3b0c4c8816a0dbb30ccda34d0646b0aa996d8a9f267802d0308c2e560a5f3df473fec5c37d2b9eecea234d2ad0551041d87a3d20a982f202a3420ca0212069f8167ff259dbee216fe2eab8a28235fff60aca3439db26d4fc88069cd02a801e3 (by decide +kernel))
                    (.leaf 0x183837e89c5cc464b0c1e0a7dfa297ba692fab177944c915286caecc1cfbdadaf61af032ed5b12ed055d102387e3d20b5015201a32204e36203a34606c8252085f8157fe9e5d08aae7286b7b8cb850dffde2fff72bc6069c6603636a4caab59c86f1f0c863347ea6235dfd878522f2f7c5e74b3f80eda81914fca4f5adf26d9db332b8bd0a41d87a3d20b900f20c08118d480c8d1816208c8207e059ffd1274a0051c84422e28e12e7ffd85b0f39616edbde72209af264eed19d51b74283548b422e84ee296c9e66331987a93ad8c7b94974f9d74de5d455aa59a0ab214430fc7a416202841890211a901119b032412103cfc0bbffcf66ac4ceb8af7bdc3fc216fffdb7623d240dd409ee43cb5d2c30d0493a8532dec3afa3e7de724104c9afddefcec7d2c7b6ee6b650a02262f7d92d603b88d2ca37f975388e1f8f882b60c480f8d48038ce0242071f8157ff9c4d7aced70e185b880839dfffbb5c4d60f9ba031bc8796b8902bf00f3059e01e3088b01c6 (by decide +kernel)))
                  (.leaf 0x275db2d165aea82c529d7e1cef50b2050cedab04e1682cd73e5652ce6635c3de2e8d77f329e4889ffd084391e1062c1810291b10251b5048fc09bff5a765478bb9ecd35c854328ffeaabffb9d93036c2f02f5b2961e7542bd9da8731df25e8ecff9c2f10a2f612eebf39c7162bc3fee2e1cd45b7ba84080e26353a81037b00d86a3c20c182e203e352036358079f0137fe864d06ec9728ac1b90b8475ffe6f6c6e2b81b72be8c8bf6a5102ae025a (by decide +kernel)))
                (.leaf 0xb6f0df947938fb4f5a9b11094eedb6e77a44e9f273d7f91834bb0db33f1482074e5eaa2467792de52ec88ea6fffd77b553b6210b5d988a8a1aedbb57d034291b3036413904afc00b32cffb3b59079fee8d06f73590c0bff7f33cd4c20c92163c0fa6e75 (by decide +kernel)))
              (.h 255
                (.leaf 0x3df42b9eaeeea719d81611a8f999697c490331c65f5edd07b16d7124d1df0474c1bd27ca06af4ae7be620c240785639203e3660b08148d88168e28297e049ff723f024159d7faaae5aa23e7fe642fcd1fad89c8db8166db7b413c5f3e2093cf75c1463e7770b4e3eb5b0b34f754a60def2f5275e1f94f2ff907749f2799fc8b46e38800d00a138e080a8d582b203e35204e378061f0127fd81dc4dce8751b08b9be86c5ffc4dfc298439bd366ac91b6af902c502d2 (by decide +kernel))
                (.leaf 0x5f34a52da07983fc4662522286f72b592af6ac492bc65ab7bb06fe52dc90fb740d24049dcd7a79414054c332deb874572f197a5f6abcbabdbc38c0bc371cc03a417304540790248bbffbd1f12056de416ac21e3ce7ffc8bf2fb2a9a2dfbd8100e3e37b5804ab723248bc35bf5fec1869869df36e9681dd715754bb29d4d6165941e1153f9b8f2262c1a2dbd7b4df6dc5fc741157edffc48461a8e602020b201a8048810459ff93e7b5c286e0c3561cb1a0bffb117a2a73ecfcb43c0a0712902e50387beb5b2a5ddf28c17597e13528e75634e20e45323e763db3383c21e3708715aa09b549f0b04366b3f1b8a7dbcd8012359461c2ecb6f3060a86638807082b7e04dff63e7d25b86d55a9622b174bff8753c1ccf6cade38c0b36f7102cc01c2c282cc30f4459d15d07af63862ef4aab5075e3ae1badaab3c6add4aae5a6a0b3633cd62da328e6cd87ae0b6dca8d30d657d0c55fb7f70a0b86238808882a7e049ff9bf7fbb056c4f99624513cbffc203c2332ecae1eec1006ee502d002d3 (by decide +kernel)))))
          (.v 960
            (.h 960
              (.leaf 0x6206738b07f4d643610e6aaedad50a683edefe858acde443cd8c6040606f16e2927d32f0cc01ac0ee359e4388c0d0b474d405bfe1caecb254e01446c94e3287fe8aaf05f7016fbd02327f5a616ceafb6f7b6687520dfdce6a1267452de9fc2f97e99017d54d24bc8f800a618ac307fd4de1b35ca933e3697cd8338aa239098302042386a03dfec2dff9aa76c6fe5649f0edbff4d6392e79eb67e1ab93cece7a052a0f070e9e66f681c785b8aac3bcbb4302829e16347897bcb474f2268a64b811204060908348091c8107f8f1cc89e9f749167bc5680b1ff0d65df8bed594974ecb825e4102090962 (by decide +kernel))
              (.v 480
                (.h 292
                  (.leaf 0x222b43d509200bfeea4b6c99eb90018e6c25561d308286d6346c8281050462ad58c6ae10039c654743b9e9f22a9dad3810324645bd6b0f633fdb266b60586238a0b5f8147fc8bfddc265be6b4d8c9c6dcffc67fedf755b31e22303cdbd86b61edc74ee148ea7631fa8faf7e8ba1e4b3efb6df1f5de8bd7c8cf1ecaaf24c358c5148c1e76ccb3db962741af3d9173c366a0b85e3980223320523774045ff05e7a5f8d6e770b63911733fef23be6c728c4ec71c1376ca902c202d2 (by decide +kernel))
                  (.v 240
                    (.leaf 0x5c080480b7f53be148f9e5f62ccadfae260800b57f21079405f03c1f311a6203224728cdb68727d452f6bb893dfcec681f6bb09b0da2be8621b8e601720be022a051167ff407d26325c2993584b48b2fff480e1356e351575f01f1cbe6e03eddb592cf0bcc87ad12f3c80bc05551c039884990a8db9800c4227338e175fdcedd0a544599e97c7fab3d91eb75d09f0f4be2575bc58d0cc371cc034417c04140a22cfff387b0fa0b8087fb07090c9fff4b5c5d4b569a57fe035b95edc63d8c879a82cd59654738dfd4617cd5bc1d1b0f29b60b5fe0da05602d2b9f3d01249cb491af69c9a6d7d305d9bcc4282a07e60bda45c66fb5a8dbc58d0c4371cc0364173f00268b3ffccaee518edf569ec1c240c7ffd37f204bada5389980d6e502062401e60c4203c77ee8d5f2544f1204e48e88a86783d3f15bf6433e8c81e5bce2931baaa02c867451e9f1ef3eae0f5fe42220cbb22c3f9e8327cda36726fbe68357aec0f86a39a0ba01fe51ff9557778fc6f8f1361c91e23ff9b33a3d392cf9317c09a711502ed017a (by decide +kernel))
                    (.leaf 0x1613069b38ae07a639dcdc5cbcfb66385ee6b223da553e73357f2e0c89c573d0524fdaf4b41813a4d99ed4ecfa80a6acf0ffcade5218e2a9e02da436c0bc371cc022402461012d02c8bbff51fe2debee3ac0ac3564b87ff45a6e77075add3618114e7a37ee89477855bfd84088ea6e8b10d22d0a7a346325c79f82fd8aa232b89738dbd3d68f0e3fcaaaa0fd2ecd3763bdf8e9798989bc222fbccb7e1b37ace0c86a39a0be023e55ffa21731c2b7136d561ef2303ff988f8c6fe2d32fd0c0b7721102f101d6 (by decide +kernel))))
                (.leaf 0x9f982f98da01049f58c76d77f6a2788a514088391ba64fd291d53528e34e1fa09c682738581a096f535c7d714cc5754780f0bc6f403c63014f26ffdd37539f53a2966b0fd9751ffcf53a8c1ed6df5ec6062bab0d5ea3b04cf84755d3ada289f9d7ea246cef7bed9fea4cc8a673518c28add4918a50f94cffbebf9f6d7441c1e41e9978e83af58b07a8e0c86638a01a30809e815455ffb13ee1173730e4161f72993ff9e7b6631ced8ebe5c0bf742d02d703c3cf05d8dc58268e6fd2f191624ea5c84ee46ff25f283991b70567cc12298277e627d7661c82b22dcfbe382817d99c3db25f707f606a8e81a168de82f2061826e59ff5beee349d7307e7634326cbff21eb791a86d6284dc11472659ffdb23ddc4f47542a91fc5c095388ee86a795b34942440606188331cb8b4ac350083f0b0abbef3f71478461c8ec82b60c08118da82d7e049ff41ef12d8071f77363f9214bfef047ab181cce95c9c1886ed5029003c2058005a2 (by decide +kernel))))
            (.h 1080
              (.h 960
                (.leaf 0xbf354dd91f33d330b6256958de2730747d0ef79d2a5395de631bb1c1a14926ccd86bd4cd3a5b1ac0f25c106a55cd5f40d0cc78c07c6e4094710131031011904ac0ff2cfff087127b33b806bb0bf9dfdffda1ba923036dd4fce05cba8ac1443f68f10e74e640243017bc1c983dde8dd529e41a25ea26ca2f28d59915d67b338c4d024e1e1fc4505c371fb0231d102b1d30271c101d1b36026ffe32b26c913b1826b1039b55ffbd6db436b86c3ab1607039ba815401c3d7f4d630df33c8418df92588f59b0d0ecd312d6ce59ef7c9e8667c7a12c678550e860a3ff4ad80b3000d6bf0c1268421c9018088e08138e980a8d88048d5b0137fe6bf985869d72dfd8d34c82ffc0d5e2d62634d333705cdc1540b340e1add68b5136357cc219a8ef67d39a8b866b5b934803d21abb4633a400059693f3f0232390dd2c5e9d1d173ea03b4aa20685639a0b9d0137fc847b3bdddce1385957c902ff901ff0454ab2d59430915b1140a00258e152e24a66a6c576517435be3e9c1028b37e99d6ad9de57746f6fd7063154990229078c1d1066c1a10590113a028ff0b4b8acf1b90d8fb4638bd1feeb91c95efc5b5b720cbd663bd023e0962 (by decide +kernel))
                (.leaf 0x9e939261e7689b47e0b44f63c5e2e61d5fd538d119ce905770db6572f800fb8320e2aa414228e5bd730c0167560ee14170dc78c09c7040b471014504a4143047cabffcd8c19662eef8aec2ae7e27ff89c66f9f89bee6cf8148ee1b34fe6869b48768bca816a234bf21ed97ce3f201cc0f76da82358f8e9efea18826af025e05e767560dd77a64a6d36c9802198ed8168e48148e1b0027209e00137ff961882f61dc5b2d841cf60fff132cfaeacb79e10f01b5dc16a8972716625eeec9084fa9565287dc5170c179e806fce300e4e5837ad138850dbedefd0bf1b8321d8fd8108e48188ed8158e08138e1b0026209a00137ff91d8af025db783d841cf10fff043d2bb22372e1cf01b9d8b40ac003c8166c078e8a9df97b67b1cc00e2ebfcb7a822570aa232206982239a26e6e3c5f7ab52f72f0d38368460f61a8eaa6d927b5c7f53eb45a203c311d10211b303e416d0524124002affe1d7275153b15f4b1039b59ffbfd3acbba76d5731606bba40caf3ddc0d2321f497a2d0f1f046e91aa4704c26dff9ff93e445bd0ed881d5993ebf1bb280f4e38362d8b39187bf410d6ae0361b8ee02820ca82b7e04dff69bea472674656d635f2bd3feec5f833f40d494abc131717502af078305ae0b43 (by decide +kernel)))
              (.v 480
                (.leaf 0x3df7450b4cd1dec1ff0ed635df0214a634bb75dd6f7a95892a27bc8f77495dfe5aea415b8f8abd74dc52c31a2487e3c204a3660a880c8cc80480bc82760ae81045dffca863a0417699fd61e7397bffa4472608dce202d0c0bf78598aa91ea31b0ba439fdc17a217e60d2ea070b6055a239192d20ecbb2e61095ec60508eae0af5cb6948dc487a1e8f080f8d5828201232a0b882560a3947ff141956b95d826dd891cd70ffe57dd04159b7909e303f1d7c7cb1d2988c4c066a26e781b53c7b478ec3cd6697c3643a53716c1450f284de78a0cd23c99fea6dc1bd5eb66a2853810b4391d90171ab04e418d058fc0a3ff7f7cdfc14eaf8e2c3b267a7ff0e56b8c145b48bad816ce94a056a02d40b060815259237dd4cb0a205a449333402b09aedff62339bfdef90c5698b7d40f9ffa19bd7e05f65c1c6ffa12c3f1e100b19b05a408c6b4181044c14f28ffdfff3e25dba9f13b14a98b9ffcd0ba445746e9f04e095ba94f75c17226c9e9355b6a74c91385b7af2810668ce7bb08f9a9e94d4ec1cc102a67848da6af00f42728c1c8763c20c982b202e34a0b6026e4dffb77ea3b757463cb62172e73ff856b70e2bcd74912c0da7331028b021e054503c3 (by decide +kernel))
                (.v 240
                  (.leaf 0xde4c89e957925fb78c3e460d78218029205ac06cada25ed198f513cf2ea86fe747d0c00fd8aa71f65edebe1c1d0762eefce1026188e182320be82d20ad82ae55ffe8f6005de77bc8d617f407bffd39b108f1ee4e569c0bc79f9c50fa08ab3217f71e5b40bc5353b68844b5d4582f5d1810343e742fc0dc39e1464745ae6f2c3760557af6ee03f0ec7640b46ec13106240a405c4153055cb3ffcecc319beee8422c3027b87ffa4e635c315c7067f8178f25a057e03c7444cc77ccc09f6cdc73e848a9e6b91007a7d568bbd18609ffeda36335796e013e674a0c7ee63b444b752b774095bb046c0290e47640ac70c11905f4161052c1472cffe61f11ae8bb866ab0ed9de9ffcd2595c32c709cbf605d3bf2fdf195ab6d81adf7b6c2ed03ef11ffd2b38cdd9e38508619bb0f153c1e49582d465bc855f49a70ac6e127b1c43482c89b7054331d10291c405d415104f000a3ffca7c53ed0edd19ec2aa7807ff904e73896dbe68978142ee0b403438980305c8696a80e99054fc7af9f59aee6e8112da4f95c042c5d02da9df347d4c5491e7fee2d68ebfb1f5a6d60361b8ec8128de02fa0ac8268004dffe3564406176624561553943ffc69f4608b0dd7907c0a1763502b901e3059f01e20899034a (by decide +kernel))
                  (.leaf 0x3c25ea3bac2d38621ab2b686c7cb64dce2d9eae67533e0d1a85b87bbda2b1a64481efdbb2a678eae8a86028569cbca10b75d01ac07c371d303c4169041016105ac1572affd687b4b8ce1e1dd48150f6ffd61bff1598ce6d5f71b0f66b24d01ebf48edaab6347494e73622d8fd2c6fdb09e9a066ad9eba3923ab5e21b2731111e6fefa4ed22dc53bb44ca87061bf366b97b4e0c86639607082c207a02a20ad828e59ffa64fbd75dc08ada903a0a5ffd0b18956f4724e15e06d3cc2817900f17e6fd9f428ac816d3c5c34e5aee210211427e92df4e8321a796925415cac0150f0caeffd5803dadbbaaf2f9fe1bbe2c5725ca4d5376b1a0686239605c829a0a082a609b957ff457f7a616fcc26a2aa8327ff972e432ba5c519878148f16bf9bf1df71cc36f578975714d832dd364e7a2be44144fa48efe75b5c8c9c97a7d423d4b82507a0aeebb5b2b5f33f7ce522f761da877e0586239205a3880b282920a5826e55ffe6fe109087769bd61573ec3ffc9d72d93e8e0e713c0a377d902f101e305ff01e2 (by decide +kernel)))))))
        (.v 1440
          (.v 960
            (.v 480
              (.h 180
                (.leaf 0x48afdfb278770649a22fb63c47a2dec57ca0ed7a58932910202208f723750a8b8006b2fbf1a3ce020dba862f1c3c456441ea110b81cbd9806c2f1bb03e4149050fc00e32affbefd83b680eb869b735510a3ff974396580cd1cfcdc0f9713d (by decide +kernel))
                (.leaf 0x157fdcbfac83d870dc02079090a0f23e801dd3d13e0b43b375f571baf63e9f28dacf0724e49282894c8bdae25a08fa0b8098186d25e0bb40fc391c3042416105b00db02e411903840e932ffe393be0acb7bf3fb0d28f81fff31f9fbc436f4bae6056bb86dca7d28df681bc21f5364da5b1d3e1b10ec11f42613dbb3fd823e043d18430094a82744856e1595ee3b61d3319616fb45a2bc075a1786e37609082d20adf8023651ffc3bfa39066e899b61a31c5bffe8e744faf0ddd10fc0ab76b502d7025bd0d90690dd58d57333ed0e0ccd55fe1b5814ca0f199e7d51c8b7e8795ea02751223401efd729a1ba1522a209d9f652f0479b03563cb5dc1ad084351c3040415905700ac04040b10304c3fef3bf8ee8cdb5092c4a230f7ff8ba6cc0431b21a3d8186e8ca063604b50c40d0d20d3e0c9f4145884078dfd9681b9359410f0c4cad0d7edfffcc4a2093709bd936b726ac2b2c970364e7069ab85338851de1ace640e9ecb832188d9013209882d20a1f80222050819261fface7d6b5a6d543d62bd1553ffe5bf5d6314da661bc1417409033502d3 (by decide +kernel)))
              (.h 240
                (.v 300
                  (.leaf 0x22292e59827a27739df94584fb3b46b65706c0f3d7d2a6152534c8ec81aec2f2532eaea379811df44f25384c8e5c83eb24753694430ec73012905f00fc03840d22affee47b580837efdcb07f908dfff44fb0b2ab6cd51e60363aa2c2487f2fa53341fe4dfceecd3391c2cd6faea0545132b3944c08f3bdca9ab7e5dd5f788d93ba530a0b9effd188627425a0194bb17661f87639809882e807601d655ffdb1f838496f48f360ff1f63ffe9836610c6d8fbf3c06b750102d7016ba11e94bc1fd332be95c071dc3366ae96194d44798977a5eaafe1163b7e25546f6738a8619aab3f1196fdeb7a71aa0ab32cf04741e80350e473012105b00e403040aa2cffd7cbd033cb74ae3b0e68dd5ffe5a1c193586a54f8605c395a8172812d4a712313bf35c15c314af0fd8c8a5776fb000f299349775ac7a968650b5868b0a5602570b6fbc2f60268e2209cda96d394083e20e81cf05a1b8e5818209c82c806601b659ffc8b7bc4306de7df62131963ffe0b3802876d52c24c103725902ef01e3 (by decide +kernel))
                  (.leaf 0x8dc9df696802bd83d12e442b75b7a1cbc551777ee3124981b400b56044f4e07334ab673cd9eaee00cd98240d25ff48804579538a3a1f4e2387a3a808c8068c2022806881b2058967fef09d32b61c26845867c884fff382d7602d368fadf0279d476a7beb131702dad515da5b0aad37bb244734ee83fc1d82031de1af89e1285b0e025bd71fa0cf5dbb35b8907d1d0b23e9bf7942909d723993441d87239808082f807e015205c81125dffb50f729616fb0f7619f1f23ffc6c77bbb9cd5c21bc09f7349030e01e2 (by decide +kernel)))
                (.v 240
                  (.leaf 0xc672e6a99313de975dad41ca4b4b2a3fec47bf1cc9633fe6e95a9fa54e1dfa089ec2f2dba19ffcfab0f88b669af08dd0961e8e581c20a88088be020808881e2078977feb31d1832dc32125877c89efff4b4cd0b8f380a91b028ddf9736a577516e0312dbe5aa4e65e70d2088608feb535451af38441081ed9b8a795f7d62364ee94c2c36820d5f75a171f29ce7aee7db88e1e8e5818209c8038be01f807c81c459ffd3375d24570379d615321a3ffe53b4c4c10dcbde7c08e7661c58103bdd806e0547e7c1b69a89f8405e83eeb9389c1e3be0ef629159a3acb4ac70315fd80a2ba8349e6e21f74998f332ace7aee6da8821d8e581c20a482e8076020206c81a25dffd0e77c7ee6f780761531f6bffe6bf51ec96dbf076c08d7609030401e3061a01e2 (by decide +kernel))
                  (.leaf 0x3b6ca749661ee60382845c3b9c603d6d4268f7852162654451b6d44b4a7c9943cb1e02c8de573e26fc000be9168af0ade8a61f8e9814209880f8c582b2096020208481e265ffb4a70c076721e8b61e526e3ffcdf3298d04e1a0d5c0aa7895d935c98bc983cd73b10159812753fd6eb8bcc1272504d2d01314acc62f22d383c98b66763d9a9f99e73758993983b27562787e3a809080d8c6024807481e451ffd79f2045671a35161532633ffe2af400a16de7943c0917725d934e523ee70f2b594ba23f26c2e49d0c19429b4e652b1f70bf227abe1f5b52da0f2c92df19ecfe6e7f81921b9abba3722587a3a6050826202a30808a01e207481b259ffd56f3e58e70f103615523e3ffe3df46498cdd97fbc08f76c102e401e305cc01e2 (by decide +kernel)))))
            (.h 240
              (.leaf 0x41848ce5b887eb7822e00bfa1f47e80378d9a1be05c6dbe377f8cc03ab9f8c4b4e5b0627286ff0a55eff526e4bdaafb77e70f5f371f0e2287a3a80608108c881360a20112074813269ffb65edccf8732a1561f12a53ffb693412f98de4c9dc0b876b1a036c8d9177b4d3a4bde5f0ade8eb93f875fa2f9cbb902da709f1d11aa2546055ef9cd86a8a672da19511ff4cbd29692a689d113799d34d84c10761c8e6014202e31809a81945dffaf16fd0e1726f7f61f32773ffac175c6fb4da6060c0b874e5030401e291e2a4de2603f1109190d03b35ad86de35bdf35d316b37c319858f6c7f0a22b2ac3d0e4625bf21196bd0dcc4ad86cd9bcefb77a4045b6e47cb88e1e8ea01e20323180960162071177feb1bc704edc6f47d886c934ffee11d515e536e561f0339d536a9d2156a0335e61100f26c58c0dc336283e3da7effc60f71a35603952e9fb97f8cc207d44a10dca07f1da2ab51c3868abc079571757b797241e8763980688078c2024e51ffd38f2e617714aab6127250bffd67f6d11c4d7e91fc0777465aa7443d7a17e925b60555ebb4d71c4c31629976c4e7f53271007b41dd8305deb1b54c6189e6497847d507443a58fa3f3f1d86e25c907a1d8e601d20be022e49ffd0ef4e475708b9d612722a3ffd78f7581dcd6a96ec07673ed02c801e305d6016a090403c3 (by decide +kernel))
              (.v 180
                (.leaf 0x1dd46b2089898f9ab169bb9ebab0e6bd0bc32a1a135d1a672c2bc3f1755406eb3a35ec23ba4b11f20872599d236e10857e68ecbd70aa208ea023204e3260a882880788222074997ff31db6bcd9ccdb158674adcfff600c7cfaa38c17930285e59764da3542cc903265f676ff26f3613304c770bdd6c08fa355e52547a975009ddcaa736c795a2d7de66d595d226c0ea49638eaad60a21f8ea021204232809a01b207c81a25dffc73efc116727797619f2883ffd22737e892df9dc0c0a1779102f201e2 (by decide +kernel))
                (.leaf 0x120b8b1392d0cf420faaa17c792ac87c3771b5635908c92020e87db51ee3c65513875128780471a848a20b8e47cb5460389cc6a4babab6d3bc49d701e158cc81960ae0172089177ff837a84221d1e65d8834be6fff860c65dd2b8f4a9b0429e40676ba6336795f53a80c39da924692263a2b52437e9d73e6c24c1d860419071a05dda914d3aa657f52a612baf5c879ff6d096b3a5036cdb71739ff20485633205582a80708232070987ff443aba301d0bbbd85c4beafff5cac4c5d0392972f021dea1702f8841fa00582b91bfb5124f63186dab6ec12dfb1628d422f5d795578b80774cbb2e388067ea980a92830aea21b3a025e6e49cd89e1f8ea01d204e3380a60182080819261ffcc3ece349737dbb61cf2c03ffd12f2a8f80e178e3c0c2784102f6025a062602d3 (by decide +kernel)))))
          (.h 240
            (.v 960
              (.v 660
                (.leaf 0x16903741645c6d392694b09903e7e74302f842e7bcfa78a4e50c9e0c9be60e56699a6d92f711db930ddc1f775a67ea856408130b46d407c64412b05940d22affeb6b283acbb13dfb12b9b41ffe2158e428b71b020e090bc38f6cdd8676a3ba8616aaf33ffc91ddfd8e04ff03b70a1e4556beeb571466a848f03b75d958bf57e9bb9009db1f9c32c50957a17813d084351c5021191042c15d0368bbff63ed0ab48ea2396c5f26047ff35be5d9555c1d5a5828eedb205bc09670e3c56e6358021ebf56f2fe902e9c3102efcd7c7bbb2647ddcf2aaf3db28102f9fb72e85b9d8d0f10145b23eae5bb7c3bc5340ec41a8723980308108c881a60a681c45dffcb8ebb08873e83362592c63ffc38f40595cde7278c11d75f502e902d3 (by decide +kernel))
                (.leaf 0x4e8638cdd13faee89a72d8b9b062337df2b6dcff7f1d680f286711652c59c21468a1fdd8008a07446d4ed8fb8e4812158d982c204a34a03e3220a982ea069147ff17d84bce5dd8fbd8944f46ffd2c5fff7d2ce4a1371c6f66b8a31405473663400dcd58c8fa6956116f9d00df153017dba012cac0db938d8f1b0c11e3d616a639f13c411e102b1bb054406c674044604153059c9bffc3ac35542ee739ac3027b67ff9aa61cb529ca6c2f8156f4bb575c534c443c29acb9493cdc1ca780ca9398e16e772e7552abe2407c4a2d9e7af9a33f3d2c08a6208f08118d582d204a35a02e31209d82ce4dffdf66397f1769c5761813a6bffcc3b1a09d4e3a64ec0a979790295025b055d01e2 (by decide +kernel)))
              (.leaf 0x2a5414f15dec336c9a8b64ae9779dae52ea0fffa75893ee3444fbc36859b2cac5ed5bcb49e6b364fb1b896f1752ed43f0ec74c0f905a411c05a417b05b406a2affee2f60072e50b0d47ed24affeeb5e05ab0d65163721afb735fcfdb74435ff82a62d5f3c78cb161ffb6e9453c1450642ee06ff62754b78b7dd449e89aea834d5a1631a634ee3e086e1c8e982220b882080b882e60b7947ff8f3c38a771cc32a3a28e37ff959f3ec096a37ddb9007d1902b9016ba866a7d595db173de664e1a87810070c8180b2f9518f2b399810d957353016a9d279f373913c15a231e4e6eba316e96f60e603e1a8e1827201231206e0088c082d60ba816455ffa51f78329c345ba92ba181ffb0ffdc4c9da5bcc6e3e5f266f091947b3a1bb6d822e89e6d41fd4855442472ce485582ce77aa111a94bc10b95f5f2d95385e5a870ea25cade3dc7064351cb048418505c416b059c9bffa19f30f3b83e555143440bffa857ebd9133dee35c463e18de11f974acad99c24ac460fd48aedbe681ed48fe93048550f4a4cdf742f9b6d8c5a99f40b90532135b4c05a1bceb7c0786238609c8048ca82f20ad82ce4dffe69e009d377bbd76141410bffd2eb0583cee65db7c08a7b5102bb021f0586016a089c043b (by decide +kernel)))
            (.v 960
              (.leaf 0x1d2db2de84a93503f51b72da7677fd6399fe81c6f577612daec5d058eda3723dc1924d9dac7087d4fde7cc704d53f44d73fabd5522d3e71ce3e048523320b180c8c281f455ffaf1faaa8dc16a4a955a08dffc3dfc5d2f9ab92aee4e9f537402e5e7b99cffab1ce345669bd19fd73fa3b09e434ab9a824dcf70bd2a23605858290c01423f004afff51a15ff94443dafe2bc4022158d0829602a2fa081147ff4998639dddd202d8aa4efeffe12df1c87ad20c49726ef7e2058a07874e82c212eb81c66c104fcbbf9c3aca5bc064fd75b148140e935f86b79ee97a97282953e61f00c0e330739fc66e81a737d03c33d199a04c2d1a104ac02c5d410a2affed17213663b3977b12c9c19ffd15bfd13c99d82bee47dec07a213d3446b7dcd651f103ea60677b0607a5a20031a56c0853f09b1a2f15d67125f5dd3c85ebc5ac64bc00b05396726826b5e63eecd5026168d082160b6822459ffddee6428f75c1eb6231351bffd923088f7ce6114bc1147a41ef965896ca0cebbd1613819269e0ba6d3a983598946687c946a31d7975c4fe732f45805fd5f038f2fa4a0d7bc7da768618984d4693b0c66aec40985a34207982ca08881825dffdb6e83c1c7519576233320bffd9671196f8e4e06ec112798d02f8025b05e604b308d90783 (by decide +kernel))
              (.leaf 0xe884f8a00036e1a1c00f9eb281fce89937f9e96cdefa3c845be260b1df4c2daeac5390b4b43d90bb27762687e3a608482e209600a8c08108c580d8c281944dffdeae08399d0bb9a8cba7f9ffe2e379cee9bdcdfee30e09079e74865872bde9ee102491cdafd197f2ee2cecac5bc5845467050d2bd2e2746c2988b42793718430ec72c129060411401d18901b18301d18724ffee1f3320ee6afed465d33cfff103c4a77edd138b718502ba052a043f1e8be219f4b2855dd40d9a65665954a17322ea32093898f15f6e17158c904aef6802f0ee4413d14e54f06e38861e8e982220bc823801e2f202a30601e2fa059147fed43a210d730a3ea40695f7fef56e7ac836d4004b8c7801502cd016afffdeabf564eb71eed1298ab83b79dc034b445d93003e7686562a1a1c6515a48753bb786f577b1f40350e472c13901318903d007c6240345ec06c6140e228fff2f76ab90e4aa0d475d23efff543d12274da19e57202ff03efbb240a9cceb1a940efeb9e91b131cdb43af37e36efdffcc34c8f355c24370479863d046c6f7fe50461a8e1829203a33206a0118c882e603630a075147ff6d3c8a84719ef2a4068ca7ff8b1ebd5a06c4290b90d7ebd02b101e3058c034b (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
private lemma region1 : Blocks 17 ⟨7680,0,8704,5760⟩ :=
  .h 1440
    (.v 2400
      (.h 480
        (.h 240
          (.v 960
            (.v 480
              (.v 330
                (.leaf 0xefe34f13771320b407f5e4597afd4810232538008077aaafe2bdfb25dc78b55d13431e5a78d7cd47651f671550f33e9b0f26fd12a5dbbe08becbefd0c98c221cc8d90912d0b4190bc66208c62200c5a2138844c158850a13084c211883a20cc3effebf3eaadaed3d6697224f9e40023cb020818e6ef09c10d7af5f91cc4b6359045ac695110cf605a5d0e91c49b7b1dbab5221409e22d0c426024c8494564439c343cfa6bb96423835c5036a39999c2c3400a1b83189de780ae89c245de2dccb1f608856eb379d016148c842b10a441e60a84295098426108842097dffd12fe52fa9a3b2fee461f0c800b40fd6bab67dc9fb9167b7d03d802d3 (by decide +kernel))
                (.leaf 0x1ae402adacb94a29436c108e5798bcd99a7654c897301c972e4d8f4ba3c5725c9d82e6c6fb175011d8b84f3dc3faad45b3a280b0f8270d6dc3e743d79cef05e4c268368dc0d86234103e30102e2f109042560ac4275098426109481d875ffd89fbd3391ada246e365fa1800417e050781cdb75b81a0f6cb10e78b598e59f94f06a469b8501a76e2e4e70562ee8d16a781b15ed75d0405928d5a45d07be2189588c54c247f73d0cc154e8452266ebf87db7b051068d381d3b9980c05a9440b0b466205c5e20345c2118848c15084ca120848211d3affe9c1f07244d243d170d0fb3c00251b1836d0e3f1d9c05b7a7903b900f2 (by decide +kernel)))
              (.v 240
                (.h 150
                  (.leaf 0x393bffa347b214f6d0b2c23687f7821d064ef7b00375a382bb97f7551f6fe07784d7e84b52a8c78b5ba003ef1ce5b29d6dcd5ea1cb487561520a85e3410b440f8c041e10a182b10914241090425104c41f879ffd4c7ba86edae36aee301fb18003fc63323e9c797af8160f38bc9e01ddcdb9a11edc51b14c7c21e12a432de19fe11c5e8856b406bb2e4465d8f8c0beac7ed4b606b187af1adb82c4b0198ae97cf08d22c210c46820545e206c5e211084ec15884ca12884a212d36fff3a5ddbcacd6f83770cafee400136b0da42ce55f03c05c7b5983cf4bd38366280c1d5e53f325e7ee2cf4590b85505448434de1bdbd2a370c1a9479b6853703c8326b205c5012d6f04b9fe99679710590182ae98fac978f08b20c0d0b46620345c205c5e210884cc150848a120848212538fff2a1e8df12d42c0b70c8fcac0015131bff92e37159c05c7a310390012e06f1016b (by decide +kernel))
                  (.leaf 0x55ea589c102757928df3dccfaab009e50470ad93f1e873701ad5563086502999ff806ab1473d17d2a58eb46b6e0f1ac667eb95d43ebab10b4331a0815170823180842214300b16084ca13084c2138830210c3affe1a1ced4dcdaa7777147011c002dbf0175f8e6fc4ec0857c15 (by decide +kernel)))
                (.h 90
                  (.leaf 0x1b98f06efc4b4f08476c8b68274cdfd9e879e0183ae67cd989abd047f0b3850f5d2e5cdff170df67145ac48661afcd1b898ed99ab73d1493cdb3500f0b466215882318883021530542102844211084c410c3cffdc5fd6e03ad8a8af7152ff1c002f0b263bece2118bc07f7931 (by decide +kernel))
                  (.leaf 0x6e94a51f7d7ac9c33a3a68c0a21cd1ba7d0ae7afd1bf201b2b15d1aa35ae39af9a112cc4f88262315fb5be51c7b3c84cc39c6ef9e40c71ea0c99e4ba17527c32dc070ac6420c8858c01c582112848212085041243afff0e5bf7c2ade477f70e3053c001327098100e5f01ec05c7bc19b83fa3db9b1e9aec767f52015974b203fbf567da40aff5763bb6693e0a379e84ecb92e3b8cda8ad79311fa7323a1b25b5356c7828a8dd2a653700d85e3410ac4148c882c60ac421508c423109c823875ffdf5f9172f1b8256ae1c606180029762f79adc813d180baf52a06a6025d370755455109bbe22019638fd5638506278d807a93a45760a8525da2ea5311f37e8c3f8a4f858e734071625a808a8f08de95eb6e6ae901564df6037bdb8270c4682160827188838215b058211a848212084e2088844406b42fff03fca1044dbc92d716f01c40015870d1430e5796fc0a87add039501e3 (by decide +kernel)))))
            (.v 660
              (.v 270
                (.h 90
                  (.leaf 0x2913feb59e0a7ca13d14f5e9299805c6fe5ebcb2f80706c644451b4b8f94801ed5f0c670cb846bb02c37498b74391c1beeb59d6d35a16d03e15582dca00c01c2b19884e209c64416b05220e283e20f884c411c3affd865c8f5dedc060f717501c4002bd32e0e54e100acc07b78ad (by decide +kernel))
                  (.leaf 0x603cda7e46d206a4984fd7e195e16afb2f54bdfc82504c3ba1afbd9354a6e9ff4e076bec9264a39d9233a6a524fbaab9251260e3784d5159ad1cd093f822168cc80b8b982b107542110844282094819671ffdd0f6e92f1c06562e2fe0bd80024862f66b5c8241d814cf4231ead2f9f8413b4968abd8697092b56f4fb314746f5b3e364b45d589a7a7cecdf96c045501d6ee67c8b44c1a7fa297fda9092eada31946d1d2d4dd6c2ea0f484e81e168c88078b582b1081423108c4282094817671ffde2b72d045bf65c2e1e20d1800274e19f52dcaf72d80baf6f38fc50f4416f75556ca802c7dfd0325855adb152a73fc99831feb055a621550fd55655554ad2cb482d7c03b7075968b88e46b64d5625c25f40442f19885220ac64416b05620fa844211084e412436ffedbdc23fb4dd9c5570f3045c0015431b5116e38fa4c05d7a510341012e06d5021f (by decide +kernel)))
                (.leaf 0x3eb1c090e9a25198f54a25d5e90eb82f32aef2e3a96357daeef1d8e12369fa9911f0d457fd4e391881795fec155410e962d1e0431a2570d6ac652011406a432028020985a3220463060a0411506841a109c826207d9d7ff43dd525fa71988eb92783ca00083994280370edcee07ebc16f8ce58b25b5110ad2e7bfcb5df35ea7ca9126c83feac8e0c0d57fa80e6e84179eca8bab52386de469c5b0ee13bf8f3648ca8ddb482b3a57370b0ac4a9a8620985a33203e3060a4416507441d109c82620759d7ff804d8d11970c1adb90d830a0006c592dfea711a12e07d3c30f52b0a6bcf317855b4c55e62d3102537e7c6225e94d927068ec4f84e05530a8fe319fe1299f67e74a028fd23f02125ca33906bc1e69c82fcea5ed2e8a695cb555144130b46440645ec148832a0f083c213904a40db3afff3e1b6ec38e04ab3720304f4000b7b23a842e27c5bc0f97889037f016b0703034b (by decide +kernel)))
              (.v 420
                (.leaf 0x403ebe3a87301e5fd4993590041b0bf4e9a721542e27d30071e285372656a95d315b8a818fd0738df8c9482ba89c2b8d38f1f7afa8f7f703cc3b26a3c0785632608e025209c82440489a7ff8ceca3ba873fe48b90d871200019195fc9f70ade8e0793c00c07f2dca84b8cb4f57031c7fe95700cb86f483eb232f020eeb7808bdfccbc1a4b45aadeceeb4469d0c35ee6df7f19b3001f812a6c801fc158059396c08a799b32b02c2919304b012904e411b32ffed7b9ae21ae69a2f72370c040006db2b84c4e16b9fc0f478050337025b817fab8481eff4f19423caa58660f1a4e71889a03300555119c589d21dde8e4bec0b8a49a52dac04299a6a684c50a5393c06b260172db92d16e627ee357b314c046d1af0442b19102718b04d013104e410b36ffecf1a2208ae5026f723709f4000a272a4b8ae1965bc0f778150364025b (by decide +kernel))
                (.leaf 0x1d0ffbed27bcb6594187699945e3cab4f91029b9d574a0b1a2682784155a3af6ef4a2cf246ff7929c28fd6ba614e5aa506b96d6b07a3b602d5cd3f80f0ac6440ea03b010904c41320344dbffc4b61213d3ad6fc5c8a44d0ffff36cac166385f7c703d5e0375d62022e9314d7941c8314cb617ecc6b7a9ae9eea3d63767e85756914beed36ccc7a2ab5cde60f5cddd3f1259d89ff87dd50d8f51e03c2d19102e810c048413904c80c132ffe7ad87b044eab29771ab133400009b1ee378e31bdec07b79e18795aef94db198388d50d1172f6d7c03317f5f5dac995e90c29dece260042a5c56562c903f0e46e409466416a054407c6040a46440aa03f011104c41232effe4bb912e76e8abe171ad0fe4000063382c1adf9fe6c07c780102c001e205d60387 (by decide +kernel)))))
          (.v 1200
            (.v 660
              (.v 270
                (.leaf 0x27fd7c6b988dcaccf28773dad8ff869d345731709fdaa1862873ea49bf193eae782570a7343b406d9172e8176c914e7af0b856855b6a72a4c8c620bdaa902a168c840c8b842a108c41950362d10162b50a842a109c423107a1e7ff968e22cb36e9b6eb8b581ba00180ba5ba75b37ab2e2ca00c66f76fe7dcbf3f726e130c2fef9c3e2e1b1aa943fc3688f706b83ab32ce3faee3b54ccb7c8a0ed20c5d761a20a78a423b8b5e6f9339990c8004d3837e2ef6b01186233101a2d10ac420107540c8b44098b142a10a8426109041b87dffe64792d0b1b80886e2d204b80063ce710506d7078b8b380ad03a6021fb0574d4e12ba30ca1fbc410df91f1aa6583e507ace1f29afa73e769ab1aa22f66bb57f7ae653e0f80c7fc8f52de05fc351aadc64cedf9d23578e9f5c0b9aa8826168c84058b442a108441a501e2c10ad42910a4425108841a87dffc507ae14b1b165b2e27dff4800ddef0d0d16b090fb8977ed5039c016a (by decide +kernel))
                (.leaf 0x2a09915ab31d8ff637d7653e927b0b5ab03f2fa67017517ee7e046dbe6d247b147ca8b1ed4121d2fbdd5a8c76430ef6c94e1ea31e804e3ac1b7629d87e01a148c442310a580e8b842850a042810a441c108e1b7ff658dde3386fa044b91d81e6001d63cb7bb9aa4bb2e439f6869dfb377e4842e7f5f418a534573e6b5773f08fdb3fac961efaa1f25536f5684cf56d8fd6078bee5aab48a0ab5cebf984e0802203b0dc6a209462208c60213084e207a81b168852a148852214083e210c38fff34bc1de52ddd17b721502ac0029d7842dc35937e5c823f12db264882b8ea83ecdcd7cdf5c6a3d401232971b1cba7c6229748521768c00f1d060b60ff6c9dd6c11edd55c85bc839938c791c15964926d99e620bd7a5016148c840f8bc428109441450362d10a942910a4427108041f879ffed2b8c0ea5b9aa62e40203c800413eec3836b9564b8ff7e85038b016b0702034b (by decide +kernel)))
              (.v 300
                (.v 75
                  (.leaf 0x146d49e22360a295c0843d5682e7efc1aff6ad74d92bb2128f55777c6b1ca68e7feb8f18381dc4da55fa3b1da5d81296ad14e9692e3ac1974093a78826158c842010ad80e8b842750a042810a44191090811675ffefdb6c9835c0fe26e3f20b28002e0f4b0f86a1de5b8fa7d71 (by decide +kernel))
                  (.leaf 0x12e5aaa4ee426b53f025f813fb48890109c540b21080016ec266e61a446f5b7a886254ed954156058e8abee2754844dc6f58540f90b055bfa071ce0f8623310744078b580f8b8425509c42710ac826205d9d7ff4a4d4ab0b71b866b8bd84f2001d77c6f2e1ab5992e261fb16a0980fa15e7bbd0a70df7bbc53c7f9429159595153b8224005f03d84a562e7135941ef5cb5de6b49dbd1d20bc7e5221ea7bd3a839a2ebaf715610be9bea9a40a85e3210684048b580a8b4423509442510a482520599d7ff98eda000a707d1fb89983c200103bf0db59a0b42ee221f3a6b0f9dde5b77df1f86b3d35dd41fb018de511849ab37cf5869816da4ae495fe59b57eff77bc3302ca21f5e6ec4d5a58e8bc124752667479cc1e31d862fa8fc86e81e168c841d10b180b8b4425509842610a4824871ffe66f71f1cdbfa9eae2620ca800451fab66e688ef8b8897d29037201c3071201e2 (by decide +kernel)))
                (.leaf 0x24c62d6dc3adf742917866f960c79ed7353521c8b2535bd5cae8d4d5bc3cc5aae42952e451bead7e62ef65aab8639b27e4fdbb3085f45edebc0bc3319882a207c5ec0645a211284a212880715905040e338ffe781a19be8e52b5571c70b6400360fac842b4f1a45c59beecde3318579dc306478829e1e5179b62d6fc2f69a1f4d93eb7fe4df7dacc7489a20343c8c87081307275e067424b777d825628c308721b6adf5c3da589508c3119901d17b00b16083ea118846215104e40db38fff245ab150ae2ff5371030a1c000e970094f4e71ee4c0687c75a825d2c57bfb69997bcd0c44591e8376c2cb601b2feed1cef718535faa3dd35adbf4c7f18461a0cfda27805b91536b6291b4772836d237a2f22f6b59836178cc416102a2e60222c108542410904292098819671ffe45760e99dc38ec6e206117800406fef7cc677628b86a7ca9036801e306e7016a (by decide +kernel))))
            (.v 720
              (.v 240
                (.h 173
                  (.leaf 0x8c4a9fc75eb0f28052914d71ed4b0413588fe330febbbd11acac0ad38bf150befc6180536d2c9cf279a37025db3f2dfa5f2cd31095db8184c462ebb5b2d9605c0cc331a102918b003158836a1088422151052410b38fff37999c098e6db7171310eac001527e21ec3416685c3dbe86c9d5c0462d8421be538397ed48adaada560f808309abf6864f31b43a3d5174cf3e87bd2c1140a76c3ee1d8afd10bcdeea2847c844d913583cadb5c359e07c0c4331a102518300f16083ca118846215105040fb3afff3539ec7bee5c1e3712f0d3c00182fda1a4343719dc3ebe9a81b600f1c7f2b6e3553937066da2116982d1419d75f4988c46bb79061f360962d26dc81feaf533bea4a91b041cb99ded3120f59a2f8feac7326580017dc82728acd68c666998270c466408c60c158836a100840214905040f33affe48fa49a2ee474ed712b0b840018bb06b6e8e6515ac0527c1d037f00f2 (by decide +kernel))
                  (.leaf 0x8075875cfbe2fb51e2f3f563d35868db58efa24eb50661d6df27377237e520eda4813316c1247ab760363546b2a6ee580eea10ad39b05b91e2be5126abce819c5620dd9a5816148c580a8b041e508c423101e2b20a882166dffd1f727f401d04172e26e210800527f446126a347bb8597ecd (by decide +kernel)))
                (.v 240
                  (.leaf 0x3a0a132f1d71f8f0fc730d6ca676652cea0bcef098d39164c330e3374b508c43d95d377b29f2a6e5374f7bea8ae9fef2c0cf9b09246dc3b5fa21949610e7c4802eaac8b930c6eed54170bc64c15882ea0f883e215105441220204f3ffa3de33ee43a67dedc6844790007b7f009fcd28927710efb83303b05cbf580fc81b52fbf5dc06e92177e13f8ffcd07da7807c8c7ef4d5203d70795d4b2568a247fb6c2aa145e2955600c5b7871bd2cf5585c904d4140bf01d274a72e76bd4f80f0ac64c14882aa0e883a214905241133cffe615975714e7637971a30e7400116304f57ee6903ec0877be1038d01e2 (by decide +kernel))
                  (.leaf 0xa57b16ae0c42f6b0d9d78b2ce1eb9c7dec24fab43ca9d0de4a44390c0b2c22f6a244a7e429f72b43899022c7e2887bd8138840535d98bf51d8fd9191babe06fcdfeda1a605a198cd829606c41b10a88048ac827405c9c7ff50cc2608975aa19b8bd8ad600096bdf5541a54182e199f837364072bb0bcaecff1956614b15b1fa7c0afd712d9bdadefce441051acb204bc14fb9513c9a89d28c1d0d4206694c0bf6291d0927fc5b271bf9a6db7275ef232d1bcb9daff480943119b050c0d08342149054413338ffe88188659cea90fb7137141c001437f1b49b3d5ccdc203e96d44726a9c991c86c8a72deb4ad9307c33393f9263c63bdb1e653688b14fe50d55ddbb60bdf8719fcf457d1dcac13c8773c75c30efe63b0f13f8665b1235a7ed9796dafdab9430542f19304ec0c08302141052412b38ffe6bb8e67cee94b7d7175118c000ac709b29ee5f00bc0627bc5037b016a0712024a (by decide +kernel))))
              (.v 240
                (.h 60
                  (.leaf 0xa7e5370c4b6095b261c81500ceacdc8e9f1d2fd90c83e3403a9e81baa414dbcc0859b4b9c864a9923c9f233920d6541a04ede6558751a63eafa6a267ecd01f0bc66409a048e08084c414904e80c136ffe79d8580c8eb285b714914d40003eb0d4210e576f6c03e7bc1 (by decide +kernel))
                  (.leaf 0x2c2618fc0d8d87a69a2cdee8e6d5fbc8f0ae69054d062cd37d9b5864c7f79fb5244336ef8666d1b11372d908689f42a400fa85961817ef05b5f350e7e1b86a332059025605041410a08028ac82940749b7ff075f93779b3e705851c677000111f01ffcd2838770b6fc339980ab53ebb4721e59bf8f3dd4e1e3482d0f3dd816510a85bce935f4b7b10852558a0f9499a042cefb9a5c0404e1f0cf3e855c752275fa002b2690cec2d0c46640b204ac088822213905441420364e3ffbc4606431bafda8dc5245d500011bffa464ce844b70b6f962069002d56867587f42691d72d7a042835a62da62bd12da4b8cc756f13fc81228b578ee5523ac2ea39050afb4bbbfcf71820bfd8302b784daf17d4ef397c4f176d0835aed81a605a198cd827605841610a082a209d019275fff4e70559fdd77baee2f62d0800060fbf591684681b8b67cb1036900f3 (by decide +kernel)))
                (.leaf 0xb098a574e8688d4410aeb524383dc7cf4e1bd0282faab3069979f67209857097d6f204802290cd31f20d16c1a41596f1d50b30e5e1a866332079022809882a20a901f259ffaf9fbae666e05fd61b91b93fffbc7c881db480f5dc403ed0ef2bb1d3690c4407e8d92ee0dbe14a00d2ed577d1fb7e4f4a0f6a1fafe3faf36c3bfa38230cf9aa4582db8f22ece1eb85f30fe3012862332079020809082820a5967ff4f5f753e5b4956d8524682ffff72c1bcb4b993b8701f5ef361e9304f0890785462fef99bbe7bbe14c3dab4ff3ac63e27a81dd5f8dfff240779dd076615cce3019cd32174a353361e973c83b27e501386233206d022809482920a101c261ffd27ffb2e36c651f61471843ffff77079cd6e6387fc07c7bc102f601e305ef01e2 (by decide +kernel))))))
        (.v 960
          (.h 240
            (.v 480
              (.v 240
                (.leaf 0xde82184310ce2c47cf4c1180ed534671f1d072e12a67b3114654d80c2b34cdf860bfdde33683f88aefa16e7ddc530bbb7db37265c0ea87d28583aeed9826d2dd1f93e924fb3d20284e2f10462e503a2c103a2c10a4427108041c779ffdd3b4e89f1c7e676e25616e800838d7044b713549b88f84e1876400cef1599751cd44d990a57cb28fe0de9a9ce97895d55ee4b4aca6731f2eadc6ed13ae8a64cd79fe21dff3ef8f09856857baba4b68b8e48bfeac852188cc40f8bc42b109041b50462e10322d502a2b102a2b10a042510821e7ffb03d96d8370a7d3b8b183ee0012637c8fe5bd5606e2ba0a560d2f3affd761aa9ff166a17e401689db5f6145d07a8cab112ff4839aedd62b7cd77be5d185fb5edf61bd521a3b0b5e2f12d97d10e6b76c098c2f82ba1986633102e2d100a2c108441e50422e103a2d502a2c102a2c109c426107841b77dffec836d8595c0d55ee2c20dd8004bfdd4b756fc332b8af830103ba01e3077c025a (by decide +kernel))
                (.leaf 0x6f40cc61f78b134ae3488480658f01706c254d9fd3e14e5d8dbbefb439d24dfa6b971626e30d8624cbcb3f687264f53fad19a8189f1dabf718e7879a232a0553ce6eb9739df700342b17881916281b16081b16080f158848212082a20533effededa00524e58e3f71350d5c003ceed1a9db83dc85c44c210c3f5b2e3d795ef1860c3da6dbfec98a13690116b2614ceca7557642dbc723716c283c5cc91b1a1fb79ad5c20b35ac7a4111aa461f0ef34c96309a0cc61e86574b1694012138c0428109c415504a2f10222c50222b10222b10a8422108c41377dffd6ff59cb1dc55b66e35611a8008a6e1b8b46ebb87b8c481d503cb025a (by decide +kernel)))
              (.v 240
                (.leaf 0xdda2d8526f596e4fb532c220ea4600ca58d6b49bee7e795104a5b76e48e499bc2ffa06be85d5700dad0c1c296e14a092d42f724839fd966de29496b796cb55c7324c203c2b180854a05456205456206458210084e205082acf3ffb5fe61fadb9cc995c4fc3dd000dc5ba240edfa647710706fb0db91fc76fe0faf7ee74b2581294c3fceaead39986328bbfde8d1c88bd3db07b322bbaba11fe9a1ef89e4f07495828559cb0f1dd28f22c0c85e32109042b604e2f10a54028a84028a84078ac41e1098812671ffd60b493e11c90fcae36615e8007d1e4ec5a6df9d0b8be812d0361025a (by decide +kernel))
                (.leaf 0x1b988e8b26a85f13c52cfd22342bee1cfaad9c452e90662fdfcf8b269e47f0a648c1569f7a2d067101f2d91839c578eda3f5772a8554046ec3d786604a249b13c40d0a45e2142854215081d1688342149036cebffb2be4ea62ba0fae5c6f43fb000c7bc3414edd88ef7171040b0db87ca36d98a5129254f3d143b777b378550f99e183e826ee14168272f11cc35c43d61a2afb89d5211372bf22b0d662c37f268bf7605e198cc41e102a2d604a2f109d42910a440a8b041810a0819671ffd4833db739cb90fae29a1a880070fe9c02c6cce2eb87d80a1034d016a (by decide +kernel))))
            (.h 240
              (.v 480
                (.v 180
                  (.leaf 0x3ea6a6fa6fc88494c65a86bf82e7a77af2a00a3dce35e9cfa84102cff806ee514ac53bc30615c6ecfcd32973260af364a1441677886175ada51ea9aa07e55d455b486279115e795f1104d33e4ef78ae327839d9021251ca1775016128b84058a8428108841e779ffe9f32f5589cedf12e4561c6800549ce0d07733bd3b9138675 (by decide +kernel))
                  (.leaf 0x155d54f941771600c5591c91ab61cf4d19059df11cecbd1d048af8e1104dcd626eefefd9040082fc40445d8aa7cbb5c104c70e720f12f5353b49f1d6db073680717a754730646afeade170941123daff68e51b3a00909c5c207458213084d0d3ffb8562f064ba7d445c62c4cd000f439b2f62e6a61b71630ebb5a57c4da112f38fbe54b3770dfd2f90ed56aa05db15d61b08f9af468263f1be7dd181ba24a76daf223c7e46dbbc04e6b1ff29d6f644bbc66a4a4ad560f49bee9bf69da41f0b46020745aa0845a20845a206458212084d0e3ffd726520963a04855c4f4435000869a983f8e3762971270b0b58ffafb39400b722d7508bec69fc79d10ea6f0c39ccff5debb875061678673cbe7e65a3dae518179237147a75000e84a9aab7dae75a12a227766bc1971db02a168c04118b94118b44118b44098ac426109041a771ffebfb3189e1ce4eb6e2721f2800470d30561721e35b89685f50371025b071d01e2 (by decide +kernel)))
                (.h 120
                  (.leaf 0x9c06ee047e1ec0e1ca92ce674aec3bb75eb562565dc759c5ac6a8674582e00454b75b5bfbe906e9371a3aab1addb4017328d40ec493f8faf8cc0a4593a57c83a168c042850262b10262b10462d10704048a881d671ffde4f0fb1c1d580f6e30228c80056dd92f0f70bba2b8998459a42ec5f844e6aa61bae5f009e8edd28fe34944abf2c66b226fee1c5b184b0f7183ad23d01416121cdbbebe411c1efdc94d98f04fe04b852a1b874a19b41185e3010122a50362c10362c10422d108042820659b7ffbd1c6917574d12fb898899e000c075df029c47852e22e1386b6c1bb89839ae3566eccc77c88a118d75f461cdce00b167e3e50c030e38bc97944ba485dc4bce27f4a817440c06cc48bfcea1bbfee6dca4e5ccb66abe1d765d046178c040a8ad40e8b040e8b040f8b0422109c81566dffef6f213905d1cc86e25e24480032fd642337164dab88d852d037e01e3070403c3 (by decide +kernel))
                  (.leaf 0x1999e8d52b76e9dfa56a96533eaeaf0cc33d3908158c778961bcc2ea03b97b3344edad16d8a2f218c74a5586de4a020390615c619e23bd5b4ed510e80476bc16507a90b649d16649c3300d0a45c20f081515903ccdbffc436067a6bb02065c5fc5fd000999a4bf18e48d2d71330c6b2c1a33706fe9fe3bb90af260e43db80b8bf33b8abee1a14facf4044d368a3371b001c32c445fda1bea5417bd8f6111383a8f90ac4f600247b1777f2e18ac5f0b22a68866188c440b8b14118b44118b44128b442210a4819671ffe2770d80edd5f7e2e2ea2b7800576d04cd772bb99b8a086b9039503c3 (by decide +kernel))))
              (.leaf 0x2114cf065fe737db8b9515a9f18d38b22acbd9002e24990c41b8c14ba8cdddd39737df24fc0172661ea88a360c1c75ff3ec9313faf57dcd25a43704b1212dfa75482558ca9f7f046178bc42410ac414761ff99bf7b9426fb0e3639d1db400478606d0f3b06425cc2c56cdcfc9349ffae8828d995d55169cce237b8a7d3dcd9347ca8b1bc2d84866fe6708db11d09d62d7d729e4c4b7d2582db6d163c232b9de81f4dab41ea2a56063f46f2fa507a59f1378d60642d178840206c5640fb2effdfafe62d6b6d630b1098d7a0014ff2a1539d0070ae3762046dd174f193fee75dfb1f3755c21bb59074a740c5d846c3922f4a6f8db8ad36d02c3d6edb1692ef3e532e3e23d5849c9f513c15b13ed04a7f033ca1d4c6773814c3843829b64e41f44c24845552969e20984e2e1094429859ffc0c7fa8786c86db6205184c0030ee4139f3a415f5c73c45c81c38259838801694f7803df2a5a6daca33d7caae8910e7960fdd67488a70d0517b5befdb3913529ca368584c043f6caaa32c751dfe3ed097d58501ac12e0f4d8cf0227adb5bb71bf1638042ef2745c54dc2e29b000be65be32ad4eac080a1a3cda6ada8102a118b04078a44251081dc7ff001f99679b48475915455f001d3bfb622366218b221898d040705a3 (by decide +kernel))))
          (.h 480
            (.h 240
              (.v 705
                (.v 300
                  (.leaf 0xcdc7d6a8a88f4b291b20afcd4d58e30fcc0f36b17ea29ed4d0cb6aca825d8def8548ca90a52b9edf947b29ac7b22edd9316134a2432b800bca17fa643cf40f0a460c08c5c211284c213081d16900d159042cdbffcda63029dba77625c8bc45b000657cff2d2da8bc17201002b8b2db63093370b89c6c0ee8d954127698f7dbf38980545e7903fa2497af8fb3f325e7a93cea79a0f064e78105964f111a767854d24af0939437fbc0d101f80384e2f109542810a040f8b48058a881f665ffe84f17755dd3d3eae29a26980035ce270236e92f0b88b8231fdecc7912806506f167a05ef6ab1793b75315a868175f72210eb75718a713c03a5eafe484d810de4cd55b0c53264f52369e50c093e49a01d86a3410604108bd8118b8424509c42710322c20a481e66dffe5432cb86dcf42cae29a1f88003ceeac2336c9166b88b8055034801e206b9025b (by decide +kernel))
                  (.leaf 0xf9b6b609d6b72a0244f391a29d5256223052131fb4c7043806960beec68d692ea2b5d2502cf73db01ec3b1556a5d61f33eb9b37db1f907283801ed26737a28021626fe1794380abe188663360262c1065421108440c8b080c8b082640589e7ffa8ec0782a7611fcb9148b360006e7a9e8e1b2ae8ae3e1fe86777c3cf0c14c67468c5a956f46b53229cbfb0a6d8e4cd65ab4daa95db0060edb0add5e4bfc22f9b71e7144d2b577c8d453dc0df48b0f371a08acbfa11d09612d8f52cc1c415b09c31193019160838a118846206c58405c58412b38fff8a7818f44ec083372031554000ae74f77236668bdc7b3fe081d380b5db50f2ea6b79386e32eaa2480dd71049405fb0eba198eb0571fa9724551c9ae09a29915d2dc15c458117cac8efc62f957aa7bc7091b941391ccfd946ae51c47d9660e1eab832168c980f8b441f5094425103a2c202a2b209100d271ffe2270c9b2dd62266e48e265800336e925696cfde8b8ff7fd903a702d3 (by decide +kernel)))
                (.v 255
                  (.leaf 0x501b4ad4032b7637c4b8625d93cc4b0db818ce7b94c27297cb76913710ad68e9792cc200275425082403600f440bc6f33fce75bd295f72b345f2c51bcb640fc371a3052c0e883a204456406c58414a0384dbffb5af9ce92db219ac43a33d8000ddeb36b36c7e0ab8f37f859ac40756e7a3931499f4cf8db4b60075520f05437e405e23431baf9e72d16a81e3e27dc699fee49d99682fda1c1c6eaf182468a20318478bc347e58e05b187e1a8cd8068ac416508042010322c203e2d20a1987ff5fdf3acb5b635d585346e5000289cce5e6db3f9d70fd02dbd0999db84dfcff9d8ae5a6e65ede3f88656d9c748d94da46663f630919f5012ed43baeb56a542ccff08ade6afec802fbca145d0fe9f88a49e09dbeb4f98e378ebe1a8663360a981e10784078ac80a8b0827669ffe98b00f359d86b22e29a305800169ef3b396b7a6ab87e7f8d036501e206e8021f (by decide +kernel))
                  (.leaf 0x9806a435b56bf05b4c6cd4c27774338b2a6408fc08bea80ed3c4765713b7c8e788c81eae33cc7c8345c08b21f17ee584d26a28821b8d081e4092028202e2c202a2b651ffbb6f75a806fbaef62891eebfffd475909c364204dc7c3fc0ce0f4a5f1c1af071f788520e883e35a83bbb297f559330ba4d53f3c9ed226eb9c7eec2e41308cd2fc07b213f72415622a34823d6c0cf3bddb4d55104371a304ec0c0830215101b16100315203e4cbff6fbf5108edd0482c50e3718000c8eb5f2d6c743ab8f17f81033b03c3 (by decide +kernel))))
              (.v 720
                (.leaf 0x1eacef74cc8732413c50ecda3c25e99fd76ebc939278556ad7fab7db031cf40d1c3e34f9cd5d7c3ebb8d0dbfa1b478f54a9378da0fe4a7a384e026209e88767bed3c22a3622130e0207a201443a3589493065d60584a2e20a101a265ffc227a63db6e966762771c3c00147ed242638412bdc7f41b0e6ec1f4b684c7d1ec80eee95d90a6cd605bda0817ec9fd2edf8e66f978ab78f8dc4a053993e21cbf5699467a37726ae3de657af4458b7a18e3ab222aee95b57aa94c9f36dd7284681e148b88128b482665dffb5dfbd3b56e055161bd1c44002196ab08ab8cda75c49c2baf5a55956a339453eb52806be9b5c412448024a0e79de7753c35c0d76b04bf592336fbd837b2ca7b3a3717a1dd9ad3d322725e18a5e2b540dd5082ae4031ce2205a31d935229081a138bc422509c427104a2e203e2c20959b7feb2dfcbb81b2b61586fc631000977b90420dff1eb7129072a071403c50b409582d55b39ce463bf7fe56d162657e006724ceb8d4be7b3e70f1271d7dc515930e585381cd0879f3f522bc4b374259773b4d7989fb82a47763f8d281c9d23f578ae6bbb5e81f56601f615a0784e2e106040d8b082266dffe80b0153f5d8769ae4822da800354d78b43712161b9058401039102d30aaf0783 (by decide +kernel))
                (.leaf 0xd9e3ef14a775de03285c392b2f82e56828cd09a5f9f4ec7fd2a274dcb07a6be0bafec22ec1ebf4de1b086eb31ee3aee5165546a0440a2e80e4550f0f57c5b4ec57089f85400e118b48118b481a2094997ff23dc7b495c711058a1c966ffffa5b60414e0b0b171f10683d2d6ab322ece667e038db917a44c5c8d901f3ac3decbe61ff845244d57aaf135df79ede5e5a99ad4da80811337830ca1ee1602c99e388533d7eed850f6a6b32ce99a0684e2e203a2c4088977ff195d2e2f1c2f5058a0c895000161b66ad4e097ef71e3068206500787e8e7296865d59370d1c5424905c9b082e254f5c92c35e896fbf1b1774dc6a42b4b050923bcac8dcee60fec3635a5ff32140be03018b79624f6fc1b7bc50f9f46d7acd2c45db659be79d096acd774dd0342717101115203c4c3ff880ef195edf5aa2c4fa3e68001a0dafc1d70592fb8f88341039103c3 (by decide +kernel))))
            (.v 960
              (.h 180
                (.leaf 0x10f556d375df328221c285fccaf033127e4d517cca9a671bed747d99e0d20e24e653b2b33db6b397990d8bc570570cf1373fd2cfaf959b432526e443edb8f14d5a72a662fbe0230b45e40745681092effe7739495fb8c4ebb10793060005733c0271cc276ae2f21c061b9fbf5ff62c684a69752ea01ef49fbcae8f7d65f0e1db914dd89a3493b2856e9e4db5ace478cc96bfe388229ceb788006679819ad2d03173dae61d386b65ae0ee986ccd16d17f26695db2fa0e0c85a2f201a29659ffcd8f5161a709caf6207232c0010ce73a10b994375c61438e81b981e1f65585ae415d51c79bfa4401a939e7ca9ba6493162449dcb2adb3188174e548a187ed07c41da48e7aca0691db624a0899b5d36e28dc2562d0958857602da2f931547dc4a4259f6f6db372060a8522e209d957ff327de57c9beb10d87fc81d0005a39b1130e6b72171910eab73f123f373fedc617cf094b163b5f629d3b7b1aaa2ad6467a6e032aea0df8296c357be7f08836734c87ae187347e5146cd61c163bfcefdbd8606281930b7384280b906d28ff7b6d9b2fb02c25169048cb3ff984f4181edd765ec3f23bc800380cc4eb2739f63b8ce87a5035103c306cb0783 (by decide +kernel))
                (.leaf 0x2290b59ac4350173ab1a55045df7bc9182a26548b836884050c695f2a3900b338b361d53e84934fd32444daaf0977fa7203474dd4e0818762eff82935e65352945ce20d3a8701e108b1021251ffb6aec9e4b73af57624d2da400146e09868bafbb25c46c650ce1f7ef2ad868c1d478e124a3c67add6c9aecbffaf63e209554835db96bb99fd3ff5fe4d6998f7a2128af32f27e7e087047effc939a2d546aff5a555c79303431fa52600d1682006118b1022259ffd666ea52472f5d1620b2b3c000956319233a77cc5c5e44e8cf7169fd2ef0a4ce83b356bf5157562cca9a45aacba020223d0b65455034cd08eaa6953c01b35bdc4c9fe3566a366aa37bfaed8082bb833e439de547b1042e52f3681438330c45e405c54c9bffaabe1de9ae449eec40a50c8001c6c5b787750941b8c289ed032703c3067b02d2a4f122faedb68434197f4f882220a45158cf02024cf98f9889441edc7cb5814a2fbaac873a2a2073229cfb98da892001e00562f22fc57c997777c0887c3ebfea4c9622d6acd6a83f0538831c31a811c07c2d17104eca3ff59ae60cd6e2dafac6fe4668004f8c1f5d075d5f4b9598a21037c0783 (by decide +kernel)))
              (.h 240
                (.leaf 0x35749362dfb6b1a30735d2cc8a102e53748c060a638a8a08c6cfbebc3d8855a067eb5bc033181148b492fffa857dabc55d91673d6aff84a7470d9140b636531ead6cc7e7b832158b881d209c987ff7bfb28d7dcea0258944b48ffffc39b1896e6bbd171ed0e0b92e43b069dfd903988926aa234d95c55d246efa617b512582472989798823cf7c43d808c4470f530e38895dd75ad59350c98b6cd129c2e15ef34c6c03ba68c37bec1007a841b8d9b90204c27169030412930ffe4ef6eb9cb99e38b0ed96420002832a3b69d000bae1ea23863d536e2fae441d8f32b09e81186fa1f18f9624de63816582230b8ce9b4301d53182c9ad4086fa232d654d728e7be56fec2c9b2bcf5315dda5aec865d2da6b52fb6b364c3e0070945a40b10484c3ff873e0b090e4ae5ac3ba5238000aad0b3eb72a855b87a8701033601e206b104b3 (by decide +kernel))
                (.leaf 0x12f09bac8fa6e1a5734faac00f1962d6cf6a2383256bc2792b317695772e39726f3d53a587a2f590ee62dfbd2ad27ee0ebbc7612a7341e5eed018685a178bc81e201e28255ffdc3686202751eed628333140000061c2e5babfb6dc7bc560de31df24147ce7e08f58fde3d7c0cc487e33b638a72235035a40aa9e0abb548fcdfa19dc6d2297de232d2b24d9ecb6f2031e4c286334f07c419e28624f0c69f4601b0ac5c40c904c4bbffb58d531fae8bfbac4fa5fe800085c39de0757a31b8f18ac1031303c3 (by decide +kernel)))))))
      (.v 1440
        (.h 720
          (.v 960
            (.v 480
              (.h 300
                (.leaf 0x441633947ac91a05c93c255f0de84f76e407570ebf91c934f1a198cf59cbfa97de9c50a2f80ba9322515cefc1887fe8186223bc8ac563188c96a5a65a006128c4827404082a606c82320a081920809c7fef1beac96db99a258af468afffc5cc7b7a4b8cb9b304f5e1b65fd5d8c00e39fe5a2f2baffc0af48b32753050bd8e4eb4d629088e79afc340cfedd3c3aa3045e33f4cce04e3dff906bb427ae2bf1e40985632208d019808082620a1977fe357f45329b5dbf589d4618fffc80c5b782390dbf30341e777c3037b54b83b2a8cfde14f0f5020981654fe58b65268cff2efacd2b53c255667b7420332f740634210d46c407c64811905a409462411202d00e904841332effdf4581dbeaebe23771f5155bffeee3356bf6e00298c084782102c601c205ce04b3 (by decide +kernel))
                (.leaf 0x4416d1e313fe158049fea224fc52f3376d18cc57fec2216988b53f66850c0d716e47326fc0300f4b7a0968acf6c1192a46a18cfc96e50ec03890621a8cc827407480b8b182420a880d8b081e2098997fe065cb2185c5dc7d8df489afff7f1d34efad9c3df7226ff3b48a03f5cbed91ff04f0060e37d2c960994768a31f31ee9e62fa62b495d8a786e90cafdaa5a855d2c2910e58a4f6a7875de16da16befa0743119904c80d4042414105440d90464c3fed02eebfa6df73a2c63a3af7ffaadf9ecd868ce9eb8d87ccd030502d2 (by decide +kernel)))
              (.h 480
                (.leaf 0xed9d0b73a2ee2af96009c637d8bb4803ccd0e67b3de1ea0c33a5fead6cf03eaa2cc4ffa79bce53efe1c098c272e96daf48dc8921d8e100e209880e8bc80c8be020404c82120a482420989a7ff41bbd0e69cac0ad896ca22fff6cfed4b3cd34a837212fa031e8f2a430b46db7ee28a8eb39fb1ea5735033636087bdb73a0509cb5304d28c65e74571aa1c23e11155947019ad2db7b8349193b96da93a0684e3120b201a609082a2084825265ffa9a7289ca71842562d92383ffce57cb6e13479625c8a3e3681810259cdc23f5f5b533083eab59be3137cf00748d91c6f8d236ffb6cd18c1b67b3b085e0fc9f36b29bc19207ba61cdfebaf26db8861d8e1824201a2e20b9f8026207c821255ffb10f472d170c8c7629f2143ffe02b18ed6ae3f37bc1127929b0997645fbab349eb1a56fbe7acc53cad941b75a6e48da96a47353cdb44d09c947ea7b89252fdf02abe8d0072186c4ba9a83b833a1086a36405c828203a2f20af821209c81c45dffa9ff817ab6f67a362991d2bffe6231fb5a6e30a15c10d78b1030403c3060303c2 (by decide +kernel))
                (.leaf 0x2d3577abc40c2c93495689b9e9270be4c75a520b8ec7ee4362fb1d74825fb8e4345dea0c2b4eb6e0f27d388e1d8dd012209c8138c08108be023406482520362c209c829265ffd9ae9d2157497df619731e3ffe54f0580eb77f715c49c146d1c6b5aae696ae4472adf053299c22a4e62d138cf8e1a8c32273c90af68190f6727f0ad3adb83ca3522587637609c8118bc80f8be022405c82320222b209882825dffd58ebf35e73db0761992eb3ffe147461f4b687e1dc49c05a816a00f15a9b2203971d8aaceb5d3f00dcdf22957a2c1fe65297d9819025bfa4555679b07cec016076ae1b4de3b9949f7a13e522518adfca359eef54b36b503c802296e81a138bc81f407082620362c209482826dffe6aecb73b7398bd62112cd3fff0d7329de36d64adc7ec03cea917f99a6b6cf64e8923abe68824b2df9e7776e8c7d40abcad0926ac00e90e74fec230a9360df2f50526b6f58f424751d73201b0bc64416403680f904e406c5841190504c3ffaa9dd0908e5f00ac4b253c7ffd60e797186d5fbab903802902f302d3065f0493 (by decide +kernel))))
            (.v 240
              (.h 480
                (.leaf 0x49f07382662cb1f7655e2f619bc8567b1b1ec53edddebbcdc7481c9d826deb3180bf0c204320ba6db717a5ef8550fc70c11101116902718c04ac0f9052413104e4b3ff90ad6dd2ae8108ec3ae5d97ff98aeedfc16b8fd4b8a17f49ccfbc236f9811a4c3b97d1fd53b0702748b80f63299ac86999dbaea7d484d96a1835ca9a0c20d04d36db8bd2b7a2987e39608482c20463180920282094825255ffc27ed8cf773495d61d92bb3ffc497c287ab498175c513eb6816480f14185b7ab3ff92b734ea07c910229577eec61d6f3a81ff7c54c540b68c9966c0a06d8cc6f31d635f2a73b024c2ec2f2ade8a21f8e581f20ac80e8c20226064825208882225dffb7f70efbc72139d629f258bffdb1f10d2ece507b7c11879bd02f303c2 (by decide +kernel))
                (.leaf 0x126b3540fb4b621f121a9ff9651b165875642c203f19f8985462d792bd57509ce26aee0ed602d0d5944bb05c3b90adc6b1c71026158ca02760808068ac82920a4957ff89b9f6afdd5090588e4cdefff93bc3d3d2dd7259721102bb175988511210477f5688529c9c9a62593a203576d13347fe499b58be354c20fa6db70794ea84f0f46ec12902117902718c04ac1190191610504014524a3ffdd0d066d8ea4516c25e6a17ffe3edf37046f5675b88682fde67df52fc8242b544198d2e02285302b27c4e5db0761781e2e3dfce3ee7b5908c6de40e1389b79bcdd1e55ac1443d1c304840745c409463012b04440345641390504b3ffd95d476a0e8e246c25e63d7ffdfae738dd6d6e06b886812102e001e205b5016b (by decide +kernel)))
              (.leaf 0x11faa4f3b6bf7b8bbfffd39438ffe428b87b34e296c0471bcba61c9fcbd0720aea8334cf7b82aa5728a6632db2e58c3d4760cc07c3119c054c0e905241510524a3ffa77cb4a7cebfd52c5426c37ffa14df70196f4f26b91c81c98736a34624f9bf05c94d4e89486c1c09cd957eb1c6ecf8a0c75ba2ec652ce297cda95fecc47ddb7b9285de2f994b6dba5b473fc72dc190bc67014b032413904e41312affe51b4bef03a5a1fb15097fdffe0dfc03321ad2f2ee475f8640b880f0a90c8fc8d42e279aa7af3923fb61f55a0fe4876f7a75291d73b6ce91d20982afe2d35e0595aa1636b7c5b3296ddb7678a5360585232809e0242095127ff089b1e74dcea0d5877cb3cffed01fc82e4cf4ec97152f883986004aba5b28bed8545d0d3b69f2122bf62d226fc41f0e856d8fcd281f5a5580cf00463a67aabcaf7e2b8823a605c828204a32809a022208c820251ffbbbee943b72e88561e129ebffd46b11fb74e4d360c0a97a6d02ad01e2057603c2 (by decide +kernel))))
          (.h 240
            (.v 660
              (.v 480
                (.leaf 0x5fb9b898178e328e347a50b1c7ea7c5a83f334f024f21573f35db7ed67433fd110367211868ff1e28363486913ab399153e593d8db72b397805439ae42bb0ab697c078522e20908078a8987ffa3dab7025d0fe1d85fcc38fffdfdaca4c8e2cd4571430a3b6d1823bc9969863303e1758b7d5759541eea5a4e07d3770de9fdb56b067accd6df535498723f97a940ee17d3e76763472b6f4e6b22420f97fa9674ce03c291710444014524bbffd06d85b54e7964ec2fa5e27fff30d6e4c071458fb8a084f902f901e3a4d2eca3757b9a16d0249b6ac8bf2f441647e25bac566d9c300683ba7880bf3ff820651b1fbc9540a076314e6edd2e2b81404133c713e9b48666f39d8c79b1dd774dd0342717103e414130ffe71771b6eb98b61b0f695c1fffbf75e449dc47ac6e29213140c880f0f371aaf24283ce51f5482fb96dbad3593aee04b0aece047201267c130c85b80712bb172992fb214f2a5d48a15184f86fedbb297623458410dc66413a03e807a04c405c5640945a410104e4cbff287de801ee5748ec4e65207ffcb9de3bbc6f9385b87c835d0326016a (by decide +kernel))
                (.leaf 0x17ee6e25933d4ec50d3ee27a407c5cfd436a1dc29813b66cacf9c3a517bad324a085ce3c4d5dda6389886728202f798c3f0878135dd6158404ba0b216628695c078522e209880b8a8977ff7cfa3d4a1d395ad861cce4fffc61a90e94e39b1b71190b83df4e1b578bd7356d5b561710350ad223042e524c2052edd70d22c1dbea188ec22cc4c944a21fa97dba2391823dca520b702d0c464416202e80e2042414902517104a4024524c3ffb76d63700e8515ec31260a7ffde8db92467031c2b88b83e502fd01e2 (by decide +kernel)))
              (.v 300
                (.leaf 0x37d582cdcc903dc66351e627bdbc128dcbae22d222a5b3ca97c391b102885f54723f44258848e7870ea665262cb60d293d816148c08128c2024406c82620462d20a480c8ac977ffac799c1a5d6f1c58864d8afffc6fab3754e32551720109237ee6ea9a5b8043984be8471da9b4b45e7335a470c4bbafe67d3187c8b5c708af6e1f99ab446b91a1735c5cab16472f60b473583e8a6d942e2a791d291a068522e20a080d8ac977ff8399c1c15d62945862cd9afffb9fa6ad0ee42363711f0c1bef9ed03e2bf4a6b378a94571dc4332603919b6e9b8a292a37082c7ec75322fc41788b148fcb0a9bbc7644b8ccb2d8a30542d18901b17201e810a03c413902316904e4044544c3ffbb3d22178e9b562c3166677ffd7ada3ccf708045b88f843102fd01e2061d02d3 (by decide +kernel))
                (.leaf 0x31b736cccb5df05aaf87b8a9be6656d8a285fa250f7aee6c1fb847aa0a6f799ac01ca5a89cffeb76ed5aa1072989be188663380ad82020322b203a2c20322b24dffdb7e201cc772b41629d3c53ffdbe68c64a393dc55c8d42bceb96d8612d57c7d5bc8e3131439afa804392ca18034d8f2a79d008e5ea9729174555135aa1078842b1ba4e451af4c2eae6a15330cc3118904e80b104840845a404c54406c564b3ffb0cc91016ecbaf2c5367067ffbffd400ed71efe5b91684d502ff03c3 (by decide +kernel))))
            (.v 720
              (.h 240
                (.h 120
                  (.leaf 0x1d6f9096bd9482f92b0fdcd477e758fea18d56331a146c84cb2056838bfe4d30cddca28d847a3435f20fdd35799ae9581e08f026bcad2742c72fe2d49d3c614fcb60842d17904e407c564c3ffb1bcd2abaeb63a6c3866da7ffdd6cdeef97344a5b893879dc9f00d41ee12ea11fe416941d5996092659dbed514e28a27cff6f05612f93bab4faa64906e3f17a130e20bc35b8382cf2b6f526f1f3a52f7ba67f25bf358230b45e412101715130ffeb274874bba6f8db0df9995fff9eb3c8ec5cc0432e2321d440c180f0e2f35355cb4ab83e100c374ea051632841a1fe2fbfea4a8538e01469c9bab011cb62f88746bca451271f95853cd500c6fd19f978ffec8af0daeede4c63935fa4583ae505c2b179042401c524bbffa7ad723f2e807fac36e5f57fff2bd0086472cea4b885871d032e03c3 (by decide +kernel))
                  (.leaf 0x2249fb9c7b600a418899ff5663d79489babd5bde1451d8dd05261dfe0920bc74583233c347dee77b981142fc29af2b49d0c1dbfcb5275b25581334310bc5e41410231612cffee5324a4cbb2cfcb0e09d0dfff8872035a5d2274ae24a25f610329f8a8b24ff90f37d10516a62613692fe62f692b408ea5c79acf00f8278dbdbb1770f5e1adc1c96f97b7a7358f1d297c5db81daf89da1885e2f209480e8ac977ff6999bc9c5d651a586ecd9efffd63925b92e898bd7119125a05aa0787f58a84304d2f1801abe612d939269e3ed32cf3ff7e03d3c070f735a67e4676321e5d21635af8d9f777823cb58248fea2b1ad07ed333f381b8167d277ea998c0fa0ac2f179044404c524abffb08d2a6cae992a2c36a6607fff4dc9f256742233b88588fd031d03c3 (by decide +kernel)))
                (.leaf 0x1b41b50eb67e6369e6fbe62ff5e7d6235b35d9f6c21dc865f118ea51a28424dc1c44c28c8e79973bee0092c5d2afc29aad1f2e20f1debd62e65ac24c19e18d38c969fd5282e148b4967ff857870805dd0c5d8a44f56fffcf783ce58eba9b7721316b39e9850fa9df7fa337bc175855f688b788997a5a7783abc3a4955a10d7e578058515a8a4865e30c198d7c9509e2d81474799558b2d43343450543ce20d48a428dc0784a2c255ffe7e63a9a976a84562553aabfff95e14b0abad872dc7fc58e817b0169e09b8b187a48ea86a5d83d2ddb49747decf6bd8a3a07c3edd2dec627ed66c8eaf3d4f503d01b451b06db1aaef9eecde6936f0cfcd3ad7fbe5fe7709ab1fa2bf087c4b09949020e4331810464074564c3ffaadcbced2ebe236c57e6cb7fff41c321cc75945cb9028ad9034704b3 (by decide +kernel)))
              (.h 240
                (.leaf 0x4416264213b0c15207e191a37cf5f783f8977d0f72cf3e8434220f398810ff181298996c56cd9fca1057f159b8b275df41093057bf2746e3ae4fdab347fad3ac1a6e81a128b4937ff0ebe8fe9707a42a5368527ffc8cc5d94b7503ebb91a892989b1ecd3fb6ea2eac881a2e8b597fa1653b28b4799eba872caab591667eb8ccc4275150b44434912e6f02c4846bd0da633627f992d5cc7dbecb9a6681a148b4927ff093ff6f46f9c4aa39a8367ffd2bc502df752de1b89e8a65da410bad7c0dea8ebd73f90ec23be6417660a5b5f87daa8a6cf0f31989d0a414b2b24b34c7eaa63a4f055afcc2eae722a7faab2ec751740d09c5c407456408c584a3ffbc0c37b30ee802ec39e7d07ffcc2ca8822740117b89e888d02d801e205c403c3f1a98bbeae02185226f0bc12f25d0159db6212369e2b9a8e095fa06e346f0f9e4bb9d2c5d784493c00cc4695d4d0444dd96c04e83d57721f4b08bdf2bf65d21853caac0b094584bbffb9fc67698ed9452c52e7537ffd6fc9994b7438abb90f8809030803c3 (by decide +kernel))
                (.leaf 0x61201b93bb7fa5de0f3dec9215f1c85bd69104dfa40d1e3f328608053a89eb120e4468bbbb3b4f69ad15d60fdd73b775be0c01b81094d756e00761c072be64fbe4230b45c49bff9c1da4ed3937b1529b48dbffd59fcdfb4da1e7ac46633674e10212717be7c33ab6d611feb1b31f9825483f53ae91fbdae43cd8974bd603fb47451f36baa0fa90cdd5ddcef7f31155603ec27877659079968f2d2fee2ca0f6a160fba4250b45c4a3ff94beb4f3b89713529744ebffdadff86d8d90efac45231040c400f0f6ba45267527ba69f2d6abdb0770f62a3a054c48af5be5b8b759dc2bf443dbcd4ca58091bed00d176d8c1df129a576a09da9f68a77215ca716c4ce1b3ab801af7bf15f6cfd462b5e64036158b8977ff1a3f94096fdf36a5268227ffe0dc0eed3760756b90e8bc1033603c3 (by decide +kernel))))))
        (.v 960
          (.v 480
            (.h 660
              (.h 300
                (.leaf 0x3a9ca02f9f70db71a3cec5abe6fc02b4031fbc9678508e81a2e9b8b334d4572ea2585bf7f16bf5889d6d634cdbf58336adb8fa201d084331ac05b00f104c41012affe5d3365efbacd4eb1819985ffd2f7dc8989a61c7ae589f086f3862dddf85075b34c828fa90e64c06e1ba18611b45edc8f8c0095f2c13cb11a2096f67a783ca0b2b144f51beedb9476b8d00d8623480ae0232098823249ffc8ee8ebb774e2bb624f313bffb047bbc0fb4b443dc77be78ed090d683b9edb76ee4b6a1d753d386f96fb740a1bebb941087c2fdcc8b310d675c3426c064a879a62afd162a912cc65b76dcbd4b18022168d202a807c824207c947ff87da9f8c9d151158524c2cfffa08c14b96b99fecb0231eea60e445a1e3a960472bc43ebc7944497a42c30916e92e100d2484c915728b4fc2230e2fae28a1766f929ac113cc65b76dd1da82c00e158ce029808482444dffe05ec1a5f73c58b61492e6bffe8d70aadc8e5c75cc08b7b3902ba01e305b301c6088e03c3 (by decide +kernel))
                (.leaf 0x41c6614bfc75d41141946b218168ae26bd9f1ab3e939237c79b33315a1f0602f4c3269acfc3ac0e8d2a8fc61bb1ad48738b138cca5c86ad6f000f09c5e406c5cc09104c404c5641392effd83f10ca9bb9298b1b09d39ffc983701ed5c0674ae48a0a267e5de02a6c61c1c360f784979017b9c9be1c9b1dcf4b778d2802d4635fa92818ee972a31bd55e21a85f75db9f726620d4371ac01116c048414904a49bff48dc96ca8ec9c9ec6ca6bd7fef5ce790996d5efab9257fc902ae02d2 (by decide +kernel)))
              (.h 300
                (.leaf 0x45deffdc98f8b2063bb2eb677eae15b73f9720f799aa7b2b6e40f8eba98a62d518b461c0ebc8894780c2c38e738b90e3ea9316a4f41e00709c5c404c54493ff8a1e407ab8d88952114733ffd84e4d2243a187f5c66c432d7890cd81461601d1105a4eba3980060e511de15a70b61f28a59bb2b14a484faa8307e8d9bf79858cd48220692dc8e92e6568bff80384a2f809880f8b482924dffbdef9eb2dc1ff6a908a1b5ffe8a3442085ca4e32e33a18740b14096ada30169000ffcc66c4517ff49208566194a07b0ff41fea2f64d70546d8bb383f9eaea637eaf5ec9b15e8594c2187234205d80d8b581a20a48108b48098a8947feec7ff9406f9c3ea6027e17ffae0d07eca72b9deb95a854902c203c3 (by decide +kernel))
                (.leaf 0x383ced94244e23d4bdefe780440154395fdaa0b22837e1842f896c387010d64f6dc07b426640286aec7264d6c62f1da11bd91bffa91bf7633187bb45f6606cfb80022138b0927ff9736afd8750b0ea472a587ffc09ebdd71b9acfd886c754c82df708f08004c77795eaa4001927f063d1bca006871c68651130813aca6012f29d575436d13dce8d6871b428a3a58f59ceb1bc115f6cfc8182a148b4927ff91f7fa467452cea472a037ffc31f01ae1b8063d8864710815a012dd422767694a1d2eb0870675052f0e33cc7785c6c52d485f614dee8b19ad9625c425b3b8b55a34d1f427a23940d4ad16f9fc0b930beeb66f41c190ac5a49bffba3cb669b9c0bb525b4cf3ffdd5fa41d6db2642c44236340ac40b4f789d5d55d4c58c016514f31c19d7791bd7384e7f6f2f84806a9589df50a1728e478e436c34ee228960d330f0e39d2384c936b0a648f72bb729c190b45e407c564a3ff99dd05683992ed52a14b03ffdfa614a353ad7badc924556ff74637ef786db09f25a00a8eb129565772a55ce759f6e38e50414c1a706b9343bef8a9b19ab3b0355bc787bbbe4d15d07b408255303d3ac5525e6d64c7874812118b0947ff217c481371d77ea53e8d77ffc35c3a7e1757903b91f89dd02e703c305da03c2 (by decide +kernel))))
            (.h 720
              (.h 480
                (.leaf 0x430f7f582dd074cfec539a3d6c11714748d88caf483678764c0a94ced03752569c3256b60a4546c6ca7cf85d5961231213166616e2c4099939a7d544b82a158c682944dffb7ff90f21c27c7a953a129ffdadf782425be77d2e4c207462ef7ee8170de89d431b3db19e9d7d4b8e5103d4dd3b379a4fa55393a31f53ac5c0968d8a2c272877d87ba61cdfebbb2fea57cc2187236208d8118c282944dffd7fe0eebf777dad62a73d93ffb6bf17019b73da2dc95c05e815f81e1d121e49cb1dfb3ba6268a9073f2d1d0de3b1e60ff6b1b59c8f4b7182d0947ff96eeb3a2a541a9af5ea08a7b7b3262d005f60341f896dc2f0d46a412301d17d04c8a3ff47ec5b8d2edcbfec7be6f87fe808f0cc2e6b1ef1b9787d2502d703c2 (by decide +kernel))
                (.leaf 0x20c2bcba54b9670d58b48549c4052cbf79de971ca6ee3b2530a686f1ce1dbe71e1f4f41a7cce760d2d1b31b773567553af4b20c43319403c406458412126ffeabf4755ae603ed467d30efff5f39a2f34e6db7971550ef30c3e3e37488dccb072df184aafa6f18e52f63b3c516e990fc843350211f5a317a5b887e2e643fe3b0e2e4a51ec6d374e6acea8f458f60c85e31808480d8b1137ff48bc0c1f71f1bea33a9177ffb07cff6c872cce9b8a786a902c502d3b94c7216afeeb3e9b62211e94adb45895fd6cf5e2d13646e9f4f49a736ae929d21843dc52397c436f37e4db2e90e2e4ef2d9483f4a744ba6c8c06c2f19403c40445641192cffcf8794d0ce332ad4a0d170ffe947a97288e37d0371bf09ba05de03c59b8b01b8bcce14b285f3c653fe817fcf49f23249186ef6f6c92a8d8bb9944d21b1bb94419ee5f2d1dba341ff3be0639ab5e3a53a1dcb22101e148c2023202e2c2098957ff77be62ae708bfaa42286e7ffc7ed5a5d6718b98b908845902e101e3 (by decide +kernel)))
              (.h 420
                (.leaf 0x20e3a58a10be00afcdf454cdb08097ffb6b243a3f0e9b80cd18f1f3dbb220b1b9ff5b75c54472c0b1a9f205038881f91674ad4d1a82e158b882824dffd48d800c1d5a8da922a9f5ffdc47f330e6cb9c961e7192b8b2c978fe137ee9ff01d9f723e318de5be16cdb35969ec6f2f7ad9950bdee375ec04437411bbe8bfa8af7910d8e6976e552bcd3a836168bc80a8a8917ff41782ef174332ea4829ed7ffba5c16ac375ea5ab8ee8b9502a903c3df0761a8f66ca406d7c146d1127aad13bde008d59b9689815dd735bac44e80ce1e1d13736267490f883cbb0bb9f596c859d765508201db84042e0599234a0300384a2d209c947fefe78bdbb73e3aaa5de99a7ff909c5f65974fc04b93e88b984958cee1a1a7704b93486c0609ff28d48e5cc5f91759a055253951ed6469731d6265bc8d3a589ac0f0616ee054bbb54caa397d1091bb7c60f802ed382ed8b9342ea0b00384a2d20a0957ff56bb09de728e0aa4b692c7ffbecc92921744d1db91987f5031802d3063003c2 (by decide +kernel))
                (.leaf 0x4f728764fdb87a263b9c6db404a64137e376bbb51a6b8aabe087d7194a4dc9e535ebe7ca22d8319d24669a4ba62e83fd468e562f11b26057acd0cf91c31a6f060141f15924ffdc066b59cedbb554be5622ffe707b76dbb7fbb8b0f59109af6904006f530fda71dfc9ad28499f2b01ca75d99ce426c8466d8dc6d7d2525356d3e3109a186a76bff795674cd712605e178bc8098a4917ff6733fc7e76833aa48ab0c7ff895e82905bb11dd87947a4eb7f4eb277323e89b803139c3371bf5634e6082b8d4dea8fa914061e8f12f8c34eddd3ef5ec6dc90eeea2dbdd2afdcaa97e68f0d43117901f15922ffeb26c1fd2eac5d549054fcfff197e03b436ff3fb0ed8e4d029b03c3053c02d2 (by decide +kernel)))))
          (.h 480
            (.h 240
              (.v 480
                (.leaf 0x2e605798b95ea57e91314724f05ebbfff1b7ca513ae4b4843feb5f06437e47478b595ce099b5cfcdae00f1c07bb1cf5db6881e22472d86ccb549603b4090ac65412224ffe7ef5a0a4e54c7d46a52a6ffefb5ba05f0df9ed7716905bb90c280e46b7c7a854141442da53ce7f88d4410dcc93f3533400b86aed1aa4f893e520b441d25ae45855f459c0e97532b40985e3420b98128c6822449ffcbaf0b909c75bea8d4a3edffdb1b90dafdb8693ee2d204840a9c078ae3209921c3794a1ab77cb444a01ac6125a9a41089bb5d1a4add8d39fca6203e02c720fd9f15704a5c5a5b33022c0572b6a6b305696b2dbadeb6eb9700184e31a095147fe847e3ccb70a28aa5f28317ff117e6f21c6d7f42b94a7f7902de04b3 (by decide +kernel))
                (.leaf 0xc511d4eccc1aeb99e00865b325a44a35fef5f132b009c1e4a159b01cc33df77bfef5c3ab961588cd42d649240a187d53427116a305354df9500a148ca820449ffcc5d864edd5541a8fea9d1ffd76b495625c8fc56e34a159700e3a016d02bec962d97d9ae3a0f0df97c14dc9e93441e7e3aad4399ac672bc8a83e768ed877f2ab9f57285988118b2b369eb36a00434090ac65411224ffe2ef12bd4e7e08d47ed39cffeadbaffa46e1f141719b07da056207871c74ab4fe0aac106d1889f2e141eba4bafc29a61a6215fb14ff8e64dace5cc8709e62ee8dd0961e8e982320bc824804231204a32604a31a075137ff207751fc74a636a3fea1e7ff490d874f270daecb8d383b186a03870d30a391b81c8ab9520c2a6a3df1da4fdc187f7d18a5b9f8541b9931987d861ff99cb0804118a5ac99ec968c245fcfbc0385233203230604a31a081137ff03f9e07e7331bea3fa9777ff40cdeb86f6f67fab8ce823102c803c3058101e2 (by decide +kernel)))
              (.v 480
                (.leaf 0x531bd7583c351858c327a20a4360581d7c251a7af2c0e71f00e5f0994c40dee0f7144dfda5cfd639cde15a9e60b95823771b6ce9e1c1186233a09881724dffe5ee1d545d00f2a8fea769ffef1f4a929dc8cacee42614065c4ea365780b1e2cb8305c6bd3c66391acea6767647490d7bc107ea2c99661906d0fe8d0f1ccbbc97723b7fd0a11e4878ab92f165f2570cf989743f82b0c467414224ffe98f2a93ee708bd46bd36cfff297a50672e4709571690b6b4f0b15a0b4186b22001560095bcf9b5704c6b6fbf3b1f9bce07c83b758017f7065d79e39117bac0bdb52e7415ebd0f14705c6bf622df6eff2047382a178ca827449ffcf2eac34dcae7da8d8a571ffe1a3637eadc3196ee2d20fd40b4c078817400bce59f5a1efb6200035de704b1a9ad2ac8e8c9cf64c58a7dc65064796d5510f2ab1698e499d64c62e522397e93cbedbaaca37d96b92dbb665832178ca8282074937ff3c3bf78771fd42a4b28e67ff90cd9a953709eafb91f830102c602d3 (by decide +kernel))
                (.leaf 0x158ff7a889d1b833990c01b3ff1de75bcf5e421af06d194d504cce5342bdb3a44153420a1910279d1cec7f420100b5592dec3ab35301b0bc65411220fff1f67ba9ced1b5d48b5610fff56d9244fee88d8f72330f6358ff244f4f32f8879a27e73531e610065b20396f3f340662239548ae9b431a8ba2e9f172ae35cd6fc6d114348557f69086ff6d3be2bea6a83cf81d0c467412224fff0e6aa9beeb84b548b5542fff523986f50e739f172330d7a059804b74f7e4a444aa683fa3249507928228db80e284d0229ecdc684347882fb81e248adf920a90e85ab86031cee1d7df1d5a8d9e6ff46797046188ce825204c937ff62f6fc9074d936a4aea267ff952cfa2c472de9ab92385a902b502d3 (by decide +kernel))))
            (.h 480
              (.v 360
                (.h 240
                  (.leaf 0xedae6f393be516252c35b4ed6941de73b5bf341879992409801d97411ba6c73c4c02b5ef1ea01cbd827264b33971dfa87b6cb2aa40f43519c024415103c4abffc75b935dba6155521f5173ffdfd64d6023a16655c8843dcda66731924813a5d74d51f9f50727254da274525775961a1bc110bc9e8ffb020a118a6eee9b5886296e3e9ce8bf771cc1d86a33a02a2b2088927ff3cb83c187426eea3ba9f87ff9b3c9da2c742148b8bb8855f2b2b66e7c6a89f045c9f0987e3fa9ee6fdf9f183fc6a5d88f226bfb35d5b445f58b10a0e9b9575f16c17ac700eae84e8bf769c41886633a00a2a2080937ff2b399ca0735ce2a3ba99c7ff8dccf8cd472e2c1b8bc868d02b401e205670387 (by decide +kernel))
                  (.leaf 0x638ab1565579be49a49ac8dd5215c2e025c10abb011b43f14c32c437ef3f473eba61cb109046f10acad37d15cbaed27a10d12c391a402c406c58410928fff6068e52eec7fd5480d5e6fffabd824568ebed77721316bbebb0d6dcedd0dcde69faad5a3d5a6a2b642814c1f31cbe03f17063ebfe3ce819007ffeefc32da7d35cb5e7e61efb11c391a4034407c58411924fff5a6af902eb5f05480d556fffac384d4b2eb67dd7211159205280387471a9d9fd5748e682c69a1daf91fb71579751dcc45d057e22609c0f747e4169c9f418adee589bd0a49acba2fbde750861b8ce01d20422d2090937ff96b6a3b5750d86a446a557ffcd7c2dfa7759e5ab90f8a1d0299021f (by decide +kernel)))
                (.leaf 0x1ceb55c9f5eb725dd9fd7fbef699c8e23b71ea8a6762bf8651d8ea3da097b349e9dbb4737f696a29a3a26edbf5aead87e1b8ce827439ffdaec36865e0b39aa05ade5ffcebfc6a736df1c36433151bf19da14d869cd39bdce00128360ae9768a07dd3113807d97a03198ff979c969121853b97a8997599db5ad3c67c268723480348098ac81e245ffc76c81965de354a974ada9ffbfefd92bb6d5ecb625519b3fdda217c9bba076bc67f8a2ffa67e5dfade88bc27e0fee11d033b44bd739cfa8a0f51696af693ed110aa48a37eaea87528410dc6941421efff00e73bb8ed666d4acd5fefff5d9858acceb47fd72b512fb9a5b219cc0f019d4c78c0b32620dfc37902fd01a9f557b51490b044fc158f7d912cd1d10e8fc4198387bc151be542286e3480388048a881d249ffdf5d209d5d8d87a8e8abe1ffed070a2791d6b196e3362a961c5e9eee887589db2c8d466d31555fc156e31b42753a8ab15fbabdb11f04a7cd59f7da14ce9d5088a41b90b879df41329554187a1a8ce829206c937ff6f36172c755836a3a6a877ffa7ac8cfe77458ebb8ce887502a2025a055502d307f904b20aa105a3 (by decide +kernel)))
              (.leaf 0x14757d1225af7ed1295294187f854fad68f71e89fd12abbc36834568d5462593d66a5ad571a789e1d8ce80c8a90c7feb07371b9d191944af647bffa24e5dfbae30186c9124336e12445af6096b38aca9deac486e001e5afc1af4e269953ad285836c6c25618990f63d79cd51716efedb3ff4cd261f57630542516904447bff8abe798ae405ca202aff5ffe22f5a9fe707bf164231f2204fa070f97f620dceb02539f6b9892a18a39fc7131844de0e9607ab459fd62d3317d78c8250241a526bfaedee4c687a10bb3ff81385e2e209c917ff3bf0281e7886caa5d6bfd7ff58dd17379c3b505890c912e3f113e1fc8439204007b8acd05a877a49695bbbf307012009f599172ed3d62a7e501c2e5534160fad28ab0ce982476724747d181d5be70642b17104c49bff9238eda5bbd28552c15c33ff9d9f11240deb146c41a3fa40ac4096a01fa05ed5225844e6d265c8c49c7b3404b33232321ddbebd8a9d1806ba7e420a4d1416fa840af5f535f48f23d38050945a41211efff15e530e4ee7b8d476570afff1abdd730b70e09b0cc8e99807e91cac300a55b66c2de3e401186915b8b0062ea18db3bcc6035ec80e37a8c7c59a01fcc5ac6bcc19561bf1b9408ccef4217657c0110a45c413124fff04e87eb2ecb93d475d620fff1bfec6b436afc2b0ca8dad02a402ef052a025a0a9105df (by decide +kernel)))))))
    (.v 2880
      (.h 1440
        (.v 1920
          (.v 960
            (.h 480
              (.v 450
                (.leaf 0x5914a0930cf52a24b40fd5841ca6a899e246851e5c6d52f6673e273dea5b56fb8cfd53a8085adb26623eb9bca320881d36e6d74e22575ce3a1dcddd182028edd53d3285b0474310bc5c20545220545220fbaafff45b72817398f98b15b959600138f1e38d71d8e562a126e38cb256cac5dc83d5aaf3c7a272dd8e7bc55e47d0e4600dd0c96b2533f7cdabf65c58ff64e09befe7fb79f7703f71778e6d86815cfd86f820743f1e1779fd1ff9a2dee280b8522d10462b109842375dffeb6edcebf73494d618b2e2c0026ddde27ae5c52ec3065986d86d014c7366dcd77c3994b1efddfaa0abefaae38d0671bb41e27a72bdcc62a0dc4b2f110c77d0f878ae30ffe8605a52eb72489efcc81cd66e0ee3b9932482e73f93ef305bd448150a45a2084562130846ebbffd08e28f04e41842c31a53280059bca134dc661e58614a0881ad812d035d01c3ec67c403d0b23113d776f50ffba4a935776d15b7463d1f081334c20b512749be3d6284bdfa2df4baf4390e538bf02c71ed09503a834cf447027ab097907325fc229e148bcbf1118de1d49a5bc44446cb9a72638b5d8c83a158b440c8a84271081db7ff1cdd28f5dc34b5d88dc907001957baed637e5c7b10990a903d302d2 (by decide +kernel))
                (.leaf 0x1c5fce6e37bf94fae1a979e88efcee7b3f9ee66d3839061ff2383f1c9f75d97311f9d92b66f0dfa20231f429071a05dd374737218d1433cb061c7586aed668c737794d8e2d9468c23836148b4821655ffd47eda4b1736459646b28c400386ec8266e0909ac8363e076e6047fd0980556eb17298f8eeb8a53cccece80f914011648a6ebec024c45b9e51cdf20dc59d2883325d6bc21b8268f4eb2839135db26f693c30b96c276ea393ed05ce1eb2288872188bc426103e2a2071957ffb97bd409dcb2b358fc49df0006b7a96f6b8564db1f39049035a025b (by decide +kernel)))
              (.h 480
                (.leaf 0xa7885c43bb65d505112fd99fdb779a9d591d1484f4471a80b5b1e918467b171999f68ffc4af37462d1a4c850d95dd4baa09e3d596a4a64eb4491b06e0f8562c2089927ffb538eb7f5dad895908ce0f0005d75729c3a2c35b1fb96f5dcd2de385d2b151648ac902e0002b1634a28a61be7291e523eb1f1413158d33a9d07765324acaf957c60556bfe5be0f0425415a8f65a1239be504ce1cb068b9cd4058422a106841d651ffe4ce54f6f76328b645b354c00289d3f254e9518ac84a5db40c48168e301fe4059e6a65e979a72226bd1a87a18bdeb4b23ab2fa92282339b32b9026daf8a048a77faf49497c0b98a3226152da42cb39936b2b59ec241d0ac58207c522130842e9bffd02cba0d2ec0952c6be6cd8005719d4d29d616258d2cd12d04b0ae1f22a098a939852c68cade15cc9bffa68b332c71ad3adb2a59781800a20e62341984650a91feb08cbfc35d466c4efc585de7f47fe68b7d8c83a158b440f8a84271089d37ff8a7aa0d49d1b5b58634cb1000d6b61a9839ec06b0bb984d02ff01e2060a05a3 (by decide +kernel))
                (.leaf 0xd0d9771f2c539917411eaf27d27966f402befb3e002bbb881fadd8ca02da628bc77c53f203a1c8f68969cf70997e40cb0556180160405c27151040c8bffcf1dc8dfb92f35542146ac000f3c2c1eeeee29ac7ea79a71f84003816339ad22383c6a20a7d5bcacdf9637a6aabd085cf0238f20f7ffeed976693f6ede953820b84a015dc8a84fa146a0283a28105c41b649ffe53f2d351c6d39aa15a2420009b60c2c177a22164053dba053208770d3b1247d69c43b523396c767055159ba227487b77c94a739c39bca12afa15a1ffb113545f126fc53d3481509454203c4c212083ce83ffb81dc5e0b92c3d52214aa400401e81ba38bd5951ff483398ebecbd24c392c94cb882fb5e9cd8977eb217cdb534d0583fea83212880995b8e2927dcdd20e52d28f1657ebe41d0a456205c50212883e209324ffe9aff29e6dfe91d4c4505b0009eb0991f3bbd57b1789f75029904b20529070b (by decide +kernel))))
            (.h 960
              (.leaf 0xe034724de0559f7915cbe978861c3a8926d6f20c251dd7cec5c1a2312e824816ef313e99173e52de9dcf41c3244e3fcf8c1ccdabd070642916204848bff8f5f2ac5385d595485407c000e7d8f88ae79afec7b2580760113ed6655fa67894994e97ae6d00e4a315c2f4593719c5352085a36a6aec5c126131b248e6c91a8491be47b49bc949c2641bcbdacf1711c3517901d14b24fff41b02fca3bdf37b22a9ea6000956c1f2e73ed8b63e72c6381e5ce5c12e42b08492ee75583b4232b1f61b2224e4c003fb9da96596b90bead82960650e9cc0bd0d4decbd9f5ce9d169b1992e82fe4343fe66b618ec7c21c8622e2099927ffa1188a639dcc3ad912ce990006135c86dba0f26b1fb968102ed04b305ce0963b1798c63d3f5450d241d26c33a00623de0a7f145110d5636819b41a454c7ff54aeaff40a2ac5110ce94f6e7f3ca9984472873e9ce8e34309db71d35bb9b3672c6bf45c1909c5840710464abff8c5ce169aeb4276c9c26248003e5e1dac9bdcd6d8fa4740ed5f02a623574892cb7ee0e11e4182af62309f7b3f9b4cdda6f75910e8f1ea0c6a8472d40edcf071b59e41820ebd2a037764d57a0c5d8ea8818a79b42866f62ee60b8095c382198622f209d957ff145aaa851d1b2459324b07000ddbbc8f2b7e54cb20a8ed1032b0783066c0782 (by decide +kernel))
              (.leaf 0x1540020e7e12e7872eb58ff54902893bc0b58d4ac5d596398c1bf3f9d30393fc817e00c7a6681a108a502223dffe1ad3892dd84d0a91dabd200083ff0881bf52fa8bfa231a2e72ecb91bc009332f63296dad89b6b0fcab4db65e3a3f7f22adce8e21b9a565d5e41e2acdc71026128a9023241ffdccdd7eadd2d5da91fa92a0004b630cff76e427617f3ec2046605a54be3ee8a8bf7ecc29de8af9e283854e4a4f9e128d807baa88b9adc7ba2112e1e43056623c8390bc5a405c4e80f91efff616f165ee943ed4cbd4110001db09fc93bbc1eb1749f890239032bd5f64b51a7b85903e60ee595e11c6291d82741850246cf428e677c2435c0a95b821c8041f54b1a26e4cef68c3477362c32268ebd41708c54811122ffe00f428e8e65cad495d32d0004db2ea503aff70b08e9d81029c01e2bef91ce3929d6cf6351b046c42cc503c341d93f7c42fdfb954a0fffaeab439198c4f67123dcc3557cf78600350bc5840244c80e120fff6a72d8d0e730bd500d2bd00021b119003b981eb1ec9dd9c8a8d17d0e6d95c20b15df3e66881157cbf4f749a254b8134b25556c1b599a19e26784f88c6b6a24607dd490730d5607f1bcb07c2b16104680b922fff3974e858e60655509522f0003470ee77bba56fb1f59e0d029c03c305280693 (by decide +kernel))))
          (.h 960
            (.h 480
              (.leaf 0x462493d38c0c7cf089489acb363a05d34a3dca4264d047fe8845c93cfb362978349e2e73c0969d313911ccb3848a6bc040585d51263020061e68d88a440f80f8562d24dffbbef5dfd1c4c28a9aea1e5fff9f7575e7708c1f628b22fb3240c4db0b6335f6981639f707137e87351c359c25d3e1790094081522d101f8a05c619c3bf780582e1bc84969a2c4d0335799db6147c6399f5ccc51edac58648d68a434ea0b8522c255ffd6c6116b3777a63628b3ec3ffef6f8329edbf7e6c33a3ac40c5c0b4a5626e525ec2b136088c587c994d2541c563fae7c89a94bff2c44a7298d89e2e0499838655e102479f02f8eae76e5e517b37399834b236a30cd41e03c2115122ffdcd7f770edfa1354b9502cfffff7a8b71b8565fb0fc9241ac056c8fd92efcaf6d78786a8b5600ae4c654719e12e536ff783d5a34592160813081929258ae3954387b4d2faa571e70bd5772d8c74e60b787b496281e8662f208480e8a8967ff5318e9dc5dab66d8bace76ffffb3de8a4b70cfbb0fc8e8102f803c2dd2858aee64777be11009cf6fef60b9cf1c4f8f55b04a3bc4a883f9ab32674dc828399ea72cd33fb5719ac2fe430a43cc81129ff163d7d97396360a3e1785e2e206c80589c967ff91590a3b1da2b3d90ccdb30001a3c5d55b7ac60b1e18e8102f803c308f20963 (by decide +kernel))
              (.v 510
                (.leaf 0x6851346dfd5749875fc1cfeefe891e8d7d26d9134a2f7f5e0256c32f81d9d7c682953f12f459372733c7b66250f6519ebd9f6f37b796343236a30cd41d0342515126fff50f48cbee62c354fa524500000b6422039e56eb1e69609d8036a69a048127616da215dd83c8ab2aae2fcedcf6cf816eabaa47c129c8de4dfe7e93a898ceb556c5b8f6a2ebe9d2732b6a2448390c45c40e101b14124ffe4af80710e43465523d12700016f64ba9b9e200b1e3960102b405a3 (by decide +kernel))
                (.leaf 0x19659f67a02e23569485b7bb5b3d7cbd7f7ad075f21f57702090f2cb5a3fc546f56b2ffe5e2032f6a44e267f0d42f1691effef26b3922eb552d48f556efffeb3450feba89bfb0c89aeda698c165a6fd5c7c9f6daa780ced4a9f40d3eb330a994e9b9775d291a6d972960700186798d11288a7cddab28353c8910ec3116920fff66ef097ae934e5470d4a4ffff07637b439e3f0b0bf9841bef98a8ef10805cadc8d2b022b1e028a1319b74250c535b74e53082f7ac2e56ef884df1308a7cddad13891f4310b45847bffd8bc3cd53a089b51c150abfffd4d94f46e768d6c2fa6074092808dc13580b4abd9ee6478a1c8471d464d9b71a78353c363d4adf79932dc148e4a48a30265c7f900e72043f11916feb649bbf8e97995b51c6ae2303e148ac927ffa5b8539a742d12a63e9cd7fffd5abce69d13dbd8b84bfe81478151f4a626b0c62205f9b4fd0b4cb0d17f17837572fae57d8174c788ab18b688723d99fd8ddc2c811fbd408bbc9829f71f9949fcd7dc6a334ff1e307346c452207c07c2d16126ffdc5f559c0e5a31d498d2c2fffd8380d6ab93e2fb095961d02e701e2 (by decide +kernel))))
            (.leaf 0xba3417e7100a3fc0d258a2742fb5f19ae49533d7d4f4b1c11c126d982b31921c50bb0166385604c07c2915920ffeae61e6e8f053954ec575cffff33051753bd3feb147a069beafc95b4402e8ca85b24d3b35ecdedffa32f8eecc971430dc4b362f8fa7946e694e0c24885b1d85eb2c04ce0a434e34d079340b81085a2c249ffcd5cfa421da643a96eac25fffd9e517b4763d9361a13b32051e05a5b475170c4f737c0f7b8de9120b11896ac573c9f781df033990e368455283a3fba576c0d5bf01a1b4435a8b21b5d0c63ff9fb00383e28245ffe96cd5559dba98a9aaac660000b6180d077643362dd3ec30512ed568aa3011bd032ccaf108015e8ea4850f2b6c8d1644537d900fc018fcd70642915903040444c473ffd599b2afbb6ed352015b440006dfed00b7e319516b44631a65400c5af25d253735b36e23d4eee1f7c89f4562b844e12f54c1bea3b209116f78878ab381d6148562c206480a89c8f7ff9df5cb487592caa406ac08000798c9a01db707d85acfb081250169023f01e1ce036ed4cf4b51118ef42787a255ec0c0115863af611b5acfc8dd9e7bfa8ea01f9f4a879dd6dc5083c4e6255d2020ef565203cfd90241d14124ffe48ee50a8e9a6b549454a100015b2ff00baf8cfb07f9d81028f01e209cd0783 (by decide +kernel))))
        (.h 960
          (.h 480
            (.v 1440
              (.v 480
                (.leaf 0x75eeda1361c3ae98eae9b0bf34284361879fbea954bca7c110945220644e210884506bffe4fa322dbb2d1d523f58fc00167b2f65baa3eb5227550bb77ab740ccc494f938b503a363275280b5722a652f4a104c2514880f12884620f8836e6bffe63a8f28bafb2f5237578400183ae36dbacd59522f563203c007878713ca675ce3c9f28df95b748fe7e3da47ed0bd0c273fa9689d696ffdfbe2fef67a8617a0783e281090423106c40d641ffdfce11039d0ee9a950a812001c6e6ccb9cdabfa93ea6cd024103c2 (by decide +kernel))
                (.leaf 0x7cfca40ef3109787eb50d63e8256a030fc91fd02bba152b7b224540507c4e41031afff17e1f5d2f0486549b58090006feec164e971f546cd4fad5803a29f3777f243dfab0aa7ca58c84fffcc895302bed4230fed1ed2ec750eb557560642514904480b91effee3e86a22eced154d5d5c900087f65eb6e5251d4a952a2810c02596e4cc8529ca39100c8f59afd7fa5ad2a28b57fbe04fcddf533a2d8f004842281070404894818635ffe42cb0235dce37a925ae3a0012ada9985d47faa8edaa89bbeb2c72f9f4d4579468cabf3ecc84b44183c353b35a2bed2b73327f71a452b8a706c2915083820745040eb1cfff756b5aaceb52954b0d54900056f54918e5c4254a352eeddb4547a422cb3cf361b67416c2f2adf5bc6d727aaa393794790476d39a7635526ed680b84e2a108040889881863dffef3da52e5d4abea95ea9aa000c2e89661ccab7a94aa64d023303c3047804b206930783 (by decide +kernel)))
              (.leaf 0x75e0921818c309eed9f2168752b52be4998aaf4341bdeab25f2f8dc270642514916fff07de3b03abd268866d217fff9ba06ca7345cea7c29507cf637442bbba3f09ae91598dbadb8dd8f3efcee1f4e977ccd5cbc4702be00883e28231ffdc1d1080743ddd112d96cfffff74806ce6496d4f6528880eb821dead6040373112db863f31bd1c753fae078a52ab784c8120e8a081620908b7ff22754645cfd6f4307678c00075c30063a15d351eb51837af94af90c0247a630478714ebab2c024c91442c71240984a2920122540788c7ff0efd943dc79d742ff62ac00123c23893a1cd75203518203780f070408f8dd54bc55956354d84487d44015deffdb92079f27483c4d86c1d6282e128a8818202626235ffde8c0e48de21e0a985b04200041f0e7d5c7d2aa8f5a501f3ecda6585dbeae1f00a642261a4fb96d0b9372565572f8176148562b202e272018820239ffdb7c9d0cddd864a981adc6000adf073d1c816ca902a50101e40783040103c207ab0e8b (by decide +kernel)))
            (.v 1470
              (.leaf 0xb903840cb0422092840210081312900d12903a80a116fff32e39c2ba6cb6886ecf38001672d5587736baa7c6b2f7040d902ec110830a110844204c4a207084640d316fff4bead27b9fc768842cb280017f29163775a3ea7d2b40405900f0ec40b901ec108832a1108442119042409b14fff62e4d78ba537a8496d5e80018b0868f7860faa426c446c206082b0108838a118846211882e20fc14fff67eab49b9f83e8486d278001bb02609789202a43ac5d405300f0f8209883840ab00912883ca04c4a204c4a205c4c20c884640ab18ffe87fff64b8a6ae857ac3d8003f339edb76c4f2a4a2b55406400f0ac2098825010883ea03448203448210883a20d8824e5bffb6bd7012e5326a186b23600205fda467174c50ba5882f041a1064410101d803894423503a27103a2710904201078416735ffe9dc754d9ded06a912af7200138cc3fe9dc3bda900ae39019702d20322078307aa0f03 (by decide +kernel))
              (.leaf 0x10206580c8070822200a242064823221ffb0f74949d77e66656f5d7fffe712f1f780b6aa42ac156c40d302ec07881e2101003121044406903e453ff5c7e9e7b924a4cc45d6b0001762c494efe11d47b5820e481960758191064423201224207d019225ffd939a50e7778dd0b95c4f0002f62a338eff24d47fd82080a40385815d8745ce8172079813807c80689480d89c81c202e26225ffd0b8585478ab650cc5cfcffff9691c82ec8b55485564ace81c207d81c6050414108c80d89880889481220888b7ff3be9e9bddac3d43176e9c00069a6244bb13f551ed5903f00b103c40f3042c0e883a20544c406c4e411203845bffa278da64e9a99a174b50a00070d2cad9d8c5ea8ffac81016d070b02fb0e8b047703c2 (by decide +kernel))))
          (.h 480
            (.v 1440
              (.leaf 0x5d817105c41d206c810619ffc7b7f9edd64ce659ef6a80036eb2b4dd996342276ffb9103d41b106c41c2062067ff2af584c732a29958bbf20011fa400876e865092dc44808703c1e0415507441d1064413919ffe778855378839d0a45d41000adcbe8dbbcf2e84dae58404441e0e44073036c0d0834210104040bb10fff78c20e5bc5f2a84aaec18001e77a8c1cd83f41ff68831807440f507441d108081f204d887ffbce419c5e0285424f741400123b5ed6e7358a104b47d012d03c3d203a01d105941f107c420103c41c20218a7ff7f685e6ddc3b742b37094002b7a6b0ee825ca126b4cdca07441b50844211074418105a087ff89ed67f1d779d42936da4003438c9e8e9bafa137b5a9012c078302940f03052e03c2 (by decide +kernel))
              (.leaf 0x19c0a103840f902640f90c04478453fffeb8ffa0e99f5a1f0b435b103840e2036423ff2ac0112f1b3a45ff0ca80008ec7425d85ed41fd6f833603201b2080820203881f21dffc0b1a145e15d26606fe880009788ed9cca3341fd68020238078404560e1724073022e04083840f903880c910fff0190f3af05e5342b7cc4000639809ae9204a1e1b4019b01e207883840e902e80810effe358f3a4f075332ed7f540012b6314eec372a100b7c189024c0cb02a20a8840410903880a912ffdd9e11cae770932f178240015bc3e0ce65a2a100b401013803c20274078303bd0b43 (by decide +kernel)))
            (.h 480
              (.leaf 0x9102a80b906fe6205a40007242c8a200003b1ac1d106a67ceee970814205101421008ab1c08000beed4973fb799e8bb8500b204b3c204880e60c050f24380015d8e377656d98f2bf41a103040ab06ff87e1a0b9d92051315f8000be135ede2d5f41e5770201b60784033e09670204880660c05c71b780035d7b607678398ffbf419805c8182045847fe7f81645e32dc8ba61a10003ec1c1f3c64868402ee0403b80f0ad80d1034415204e057fea191aa9e064c92660a7000add3e8ee91073403777a01f20f07cc09882620a101d02bff5af0438e7e1248fefe78006ee2335756579a12bc45d101d4161058410a15ffda324aede090a68c6f8d80086d73e7769aa9a21bd1900fc078302150f0305011e03 (by decide +kernel))
              (.leaf 0x137e188800d04b14bb8602003412c400740f07f0c5590019070a8ce53d000bfaa79ba2b790a5c30185644b001138a773a98490b7c339007007830100025a01590f038f31bd0210c3bd003807828bf166021fc489003807820058078300d00f03 (by decide +kernel))))))
      (.h 1440
        (.h 480
          (.v 960
            (.v 480
              (.leaf 0x19b8dda94e159d05a80c79e4914b95cf3c6542663813da3083574ca4954bb1abdbfa7f9c4b5187f7fc1c1909ebe257d4767ca1137082ad38c0672882198bc927ff63b8d74073dc5aa5229c37ffdbfccf3d1c57035886c99af7444d2a8aacfddce68a4f41c789ca42a5194a9711bd718a39a787c353f290f0d19002a9043a4fa793f34b4567ecea7dfe540c0844e70d7c4d0b0461076188b8937ff5afaacde72cf96a5169527ffe47cfdcd1c45e6d8844968816601e1fb5d129f8a03b1f3df67ae3e0245bf7936c898bbd1bc7f276eab994abbaf3c5584d092e667fef6d1658bc22130266de726f6bfc00012ea1f518be470876188b8937ff4f7b091c729496a3169757ffd4dde0b7dbefd3583cc8e6f8b7b0d9b8b590051c96ea3b0f977d038222e0a3a748bea2714935cd5b1ab09e201af726d427e914b59be525b3029c2b7226a26d5997b98eb9f4e6f2943030f9d3f5f74609e7b5d1b3c350bc5c4b3ff9e7e5c6ab8cb9551f74793ffe72f5d2eadce29ec2d63de40cd4096aa64741097f301dc3837a3064d8fa348776e47b18f0a4316188ec31bf0735dabfe788b538061310615aa6ff05342b193fb8ef48f1918e1a1176bfbc07fdf6476ca1ab697d542ad0b42f1712cffe6e7c3c76e18a1d4a350fcfffb6fd4044b74ec4b1098f15032203c3096303c2 (by decide +kernel))
              (.leaf 0x1b471855d15196ccabb86e189d1eb60ecda29daca3f35e29eee079edc5db40a7f807121d3e479cc2f5c366871e10f17312583339a0a218662f245ffdd9d4a8b1d7976a94aaad1fff367166687206ff622f287b27bf51c819963854526dfb621038a1ae123b3525b03a215670d013e8b1074e824bbb9b5b86458e498c4f1918854a1ead5643bd8450d45e483ffb69b80263a7219529551cbffea1e4c722e356bac44a4eb40a1c0f0f6368e863d9dbb97c8b5a0de007887ac579dc79611f09423cb020c0d6d5eb07ae900ada06487ee0d240cdff223ac7b9d3adc0217542b02bc38b0d2f0c57db412221c8622e24dffe14dfa131d17e8a92ca819fff38f763516fce15621b216b71608fa30b3d4f4cfe79a2a6b55364e859cad2dd169d9d907b83177b37bf6dd797071ec4279cfb487a83210f2f09a681490721b07d75358328961640b16b3292021d8622f249ffe52e4fa2dce768a91ca6e1fff687833ee6f7ec9620d20a31cca1ec367cf01e36dbda35dfe485687bfbbe1f34cbe82faa70ba9a3f79b39201343cb148c40955b6f10dd1b572f5135d4b2d15057a0ee790671ba9847019943444aa5888f10e43117928fff2074fbe4e5ccc548e52d4fffbafc71adb79dfab1058ff50319025b062d04b3093e03c2 (by decide +kernel)))
            (.v 960
              (.leaf 0x33ce7ebe68393fbc3eb6b379ed9093c84519c70ca5a541cc95d955a9ebe6015cdacce732c6ad4380f0945646bff99bbdab6e698fa150b305ffef3ec421773d71562512edb8e33be6c38b61b6d364082782654ade04adee1ee74700cadd64f57f6291886f0e54284c8d461d9f0039a35fa300d8562c23dffc8bfb8cc7180a50a7d870fff7f36d8dd39abc8b125967d025103c3b6d96eca68af92467a70ccc9902eceaefc2f5d52597dfc4b70db3a50c5bc11440c60cf1f4bcfd0f7306c1c80350bc5c47bffc458c2d7bbea1f529d5d9bffe19de0d0ae5bfc2c48256a67c5d9a237e9f23437bee86c7bd69d6f687b897a48ffba8ae5a1c7748443f0cc7005c4450b095a113bfc0e591b516281f8662e23dffdfecd5d59db80ba94dacc5fff1f7047ac726ddb623929ca04ca0786099e0f07125e8d9018c1813685ed09377e13ebc2a2bc8ffb557be0bb993a584c7551db63d79dcfa4c705f849ad72abf9949963c03a6c71ab9130542515920ffe01e2d732efcadd4edd6e6ffeb0b940db38d094b16792d980fed24eee7dd0a673158872b5cac8b291bd9b309556d4c55657b13deee76b7ffe270a796933220408f3aa686e057775d76905590357e341085a2d245ffd2ed208ddd9006a96fab29ffe7df506ed70b1a9625d2393d29501f736e71f053d6854c778a3e57dd26b032bf73a7283d6318d001a54ab0f9f01be622359bd4003482549baf2bcbabf80f4845948382a4659fa859c3da47100d42f17126fff176cde42ea629d49654cefff94fb34fe3815fab110913902f102d305b80783087103c2 (by decide +kernel))
              (.leaf 0xa6970eb16fd1277c01d078604ed7f97dafb474299d019679c39496bf10f39f31ed4c8c0b08c5640f91affdbbdd6eae7a3d32a77823ffddacb9f82ebff46c4da6ff6fbe1984e15539e0091167cd92ca3fc91feba32dab2684995d850b2cfbbdd4006c2b16904645bffb0b149ecf0af0a152b9bdffeea67824575715d6267357203e20787f9dbdc50f6dda2ea68dd238265d9743c81bf69baf5b6d87b3137d21bfce672ee8c687a0933b20a0b84a2c20848e7fe99e7e27ddc8b143d76d9bffa91d6c984e8492ec62e5cb408bc0f0b194ac140c84603b3ac20f23158d2554573a819262077612be9128483f96e6c2ad401876198bc8098a08e7fe9c6bfbf9d8a7143616bf3ffbd0d2a95ae9ae42c4f665562077e32e7a9c25426f83159a6867f7a85591f3d8c533efeef86b1958ec25356e458e8c3667d9f0b34c04188622f200a2723dff965d618173e0dd109d918ffeaa773b1eb98b43b1b294d9025204b204860783 (by decide +kernel))))
          (.v 1200
            (.h 480
              (.h 240
                (.leaf 0x734a8537a6d34426f661eaf5a5d7ea4e058a10ef1544e3218f1f303a7c1e1ec150a0b5b91bc0c8ed93b51e2c228662e23dffe52c25e45e1409a94caff5fff50eae2ba7451376237312bbceae97515f4a647bba0bea9cbbd37b28e390be39f6f2ebc3591882dec6b45f884c51563e61cce8840921a8bc8e7ff8d724b40776ec6a52ab827ffd8daf7c2dcfeba588b4bf8811901e1e6b3e55363e3e9a7cc9a8cf58b05df67fc1a7b0bc970e435341a47667a36b15e736a70712c4068b85910f812c351791efff0be8040eed0dc54a45614fffbcb65e3fb9d741b1119765024303c3e593e2dad36c8862106b908c91d252fa91ae95001ebb1ba6e06969bf933ec62e573ee433b812d218c6941ed3ebe76b88e1a8bc917ff7ef5b673759b62a51ea967ffe45b5f1a5cdaf4d886cb76d62b676bc8d6c59ef88ee2d130e360d6b10bad946ccad4674192ca402877a7305a37f8a870f19c4fbfc97f7f881cd1af99ad60cb51043317124ffeefeed73ae955254a2d44cfffd6770e8bb999cab108968d028f03c305140783 (by decide +kernel))
                (.leaf 0x252f243c695eb478b894589a015dbbb001e1f248d63eed4142466436b6c28644d278308a198b88d7ff4c77c465cd3374295665bffeedcbf850ebe7f2c46a7117e7907884a7addbe25af7bc0a4662470ef89936cb34bf90d12260d1a49ad0426942bb6352d362cddaca87c0961a8b8907ff39b05eee787236a6fabdc7ffc7b9ce5a5d6352d89c4d8e812183c1e9bc731ecc5cf08424e65df4764a0563bd4a37fc08dd8501834008bae2f2d30b230a0769f5f4360490d45c47bffca995d40bb9af5528d5b53fff56d08f2cea65a6c4326aa64948f2d2179f7f35414e3d98bc0e6351c5d233db2978a014508459c58df9cca91f9b894f6f860cbda798ad60cb510c3317122fff1f689e48ecbe7d4a1d5fafffe0f46ae7ba81aab1069a4d025a03c3049f0783 (by decide +kernel)))
              (.leaf 0x2d47d402c6f0bbbaab0a516ce6a3a7952b400ae002245cffa60acc67a882198b48b7ff72e8d411dbce144336ccbffe7bfbf59b8061d54093ff32aa87b8ce85dbb9f2d3d3a88154007bcfb964951c9531e206111f4dfcd0c140f95f9590c677388a198b48e7ff1bf03a01d4daf44a76743fff08c0d56cef7da6c84a7c54086c168e287665ead8faa611371a59476d19c097efc63987d93f2680fd2a3568cb51043116916ffe32e6c533a338a860ad0e7ffd6ff14687041a6a4728856164b0aeec211dab484fed1a43ca8a9bf510f1535dd415aea3c5214d92605544ba76388e1a8b88d7feebfe4321c6cf5430961c3fff2ac6d5d0ed904ac472797407f00f0bab143490e78b999c056e8fdd26f9bee70bb574310af2719ee5d4054a3b3fec359766754c8920ec311611efff5e600f46f1464d509d7a8fffecb0f7523ba303b1f39e09021a0387062a0963 (by decide +kernel)))
            (.v 720
              (.leaf 0x16a39d1bc4373237a073417a18d9c95eb459ab917afadee4f3439ce30965f39c1909c54463ff336a4a9bb6504cdededcfff3d765936e527754aa529afaef7e72d0d60365ffa5fa0278f2e483fcd8cf89f2fbc0281da71a67fbe81d0a45645bff0efc5ad3961bccdfdd46fff0b7e3280e07e4d4ab50c680e801e1664d2da17adf4ce027589ebd7caedf4327e0ddc5a4cf59dfe22ce37886e178b08c7ff6be2a159e1911444f70a3ffe1df4fe8b849a9541d4152038c08770d3cdf27548d4e42530d660407af1723c594f0cb3285ce3569ec27e885bf5fc0c4f15e94cea68339ccada7f0a0742b1591effd9bcfd12bb924e874edc87ffadf8d9ac1db276d8afcee4cae142bb79acade1b5e74ae6c3cd5dac300aef3b71ef001b009b7cbf27820cbda8b130fc311691affeaee2c1b3a6e4e852ed487ffda9940ee5d9114d88f4e7e80fe01e1ebad7508dd9f94aacd8df02fc822fa2efd517c0143628b6605475c82078311bc0e66d5c81026138ac8d7ff52ee0261d6a95429f6c33ffe58cea9fceb03b2c49e6c3669ada415b807b46f7820bfd993b7e430d1b22f25466e904fae9c1c03ee25ee0e444090fcf9c3602361585a2c239ffd17d312874079d0a6da00fff9ab44d353a8b04b1239a25022e03c3e77ad414b5880afd1599c8b534fb921269c7ce297393c0d880b8f2323a6e539d6eb5344988530578fa5e7f08399b596261e8622e23dffcdfee38472599d0a658fafffa0b4e60b3a57cbb11f9951026c03c306e703c20b710782 (by decide +kernel))
              (.leaf 0x13b3e3a8d3ebb1a9e03698ba04c211490404380eee2e2fff186e0faee9da7d4be547ced5b7eaeffb56d8f5f610266995470b9be0c84a2a2084887f9fba383740ae277f0ae7ff70ba8fd772ee46a5fe959405c40f0a102c45870fd59b31f11cf33608fce5f091ffcbbf213286c601b09c56411116ff8cff5e7b92b99213bef1ffd1ffb6141c1a3da9baa0f1e5b127eaacf1b9262c213af6ff63f92ba81a5fe2e301091d8e75aa2a0684a2b20808b7ff03d19da770a39923bf01fff1e620ec97731f961fb3f03154030b583e748eab4163489c0e945ff8f631fdc7a50616324cb60f5d690942b169048463ff75f602e3a0f0cc915e5afff8e71cc503b5aeab0fa9e4501e103c303d402d205a60782d2a58a8f26a0755b76dfae91da991de602cc869bbd7bd21df0a42f16101513916ff963d1e5b9b95929cbe69ffdfeece445ca648aa54a3418f1e9ad6662fcaad1a7ff71c5fb8dcd8cf924fc21c8622d202227225ffb2779b1dd69ae650ef6c7ff953ff5706fb3d2a416855636ab833749615ade3154165459c0896e48a6193f0e1f92f9a53c61e8622e201e2722dffa87e1eb9caeb66512eda7ffc0d8c5d35db7f65883cf5080e9816942c9512b1c94672136dbd3c2e59a90589c97e02ed3e234d33026e2c690a6e361143317101f1491afff28c2a66bc52f6863ee727ffdd78b84a9dbd22d8c64eec80fe0169c30b682652df094e79af5476a4399f165fa2b0b40a2e2e159a5c0c3fc28dda213639970a354081e8662e202a2823dffaff98def77835d0bedc20fff18f32e65bae916b1029c09023301e207fc078209d80783 (by decide +kernel)))))
        (.h 960
          (.h 480
            (.v 1440
              (.leaf 0x2285285bf8b89d24406b98fa9a62df2e2a756fca70642714912ffa73ce2539b3d91bdc031fff20d625c5d6fc4a945ab0d92260421996336447905dd2a2cffa042355b2d842cd0ac2d15912ffcb7bc506eb7f1338179d3ffdcdc8f5cb9e0eb528f4eb2031e07853e806fd39a8bf3b3f1030518ffb1d89cf0b004d052158a8887fededcdd275e05997dbd91fff7bda5439d4b00a923aa39ba75af179940a8d2d0316bff3b68aa2163313d37e690942915112ffd95f56b6e515f32ef7623fff41ba5613a63bd5231532a031e0b47c753786fcbf002ec3441d6a18661336f3060a7f99a59c07c2eb9ab9793eb9ac0370bc5846bff4c32764aefc01a221b7b1ffedfea7de5cb9a8a94ea5d901e503c2ead653e622809716a40969b0a6f8dcbef39ab978ee681701f0a454453ffc4351468ed4e1a219b615fffd0e6f345cdc0ca9f4a58101a003c306f50f03 (by decide +kernel))
              (.leaf 0x3a40f304b403c4a40e10a0003ffea78d4d6bbe94954295b63f3f99bbf6bbe150db02c1d139040430112e448fff9f65866eee816550e5634807d021dfcfdd65f36786e4db80f0845041190c037f8fa3ffddf93e4c3bafa352bd5c4b555cad989b2563e6ad6b762dd4036138a88058948801c1c4a9ffeadd734add667fa961aa81012903c20243070b89197e0f7ad3989ce414ee2d670a52ab784c00e0d89c880193c4b5ffeffceaa31dafb2a91bad5d82055afe4b40698cb7c09199e6cf60c2e00707c5043bff4fc747af00ca45fb0a97ffd6b6b4f1751b22a57aa66689171de7779d5c60f78374edb07c7ee7b6d83ac505c2514912ffd13c98739bc4917ec0adfff64de34d9d28e0a95aa8c5018203c3030804b204600783 (by decide +kernel)))
            (.v 1440
              (.leaf 0x21009301840f100b1210151290c036f8da3ffdc7df8fce4a6ea141b275c4c76035e454c6bd4aa9a3f01e1089c867fb4b659d75b3226eb0e07ffd3b22b057789f6a50ebb0404e80f0b8b9b74c25f12eaf110b192b6500441f1390effc7fe6b0e43d44ff6118fffe6e2c38eeff06d4fb572a80a38169c780c206c823208480d898867fd779f661dceac8e160eefffd060a692f0f955497d884d658dc4eab2cf6931e9b870e97b30022128a0877ff44c244c78c439950c049fffb9cd9735db8eba912adc5fd02fdcfe4a689597148da559001108c5043bff9e6b9863b3f54ca75f3afffe5e7bb02ed4845486d6a680a6821d816201e165669ed15e25af569a749a793228fd8160d898887ff57d7f85767bd9a1abce5fffe4ca6db9dd566a9f3acfd015b03c305770c33 (by decide +kernel))
              (.leaf 0x18c0d503e40b1080003ffe034bc64ed988a140b821f806e822206c840001fff09b6d8d75cb7509d5b6a80528259d88136082823206c850001ffd95dc597738a750cb599c805a01e15a01d80488078948202140007ffaff85271cd1cd4459638b6806e01a202e2620162421600040008000e5258e43ffcf3ebe84e4010a23eb01d0105078301e30d23 (by decide +kernel))))
          (.h 960
            (.h 480
              (.leaf 0x850364089060003ffb375b903a332cd2b5d78c281e2064830001ffee18303478df351245c88804c03c1cc02640f903e420000fff4ace32a3bb63a899edb1402942d0f440f904241bfac96790001c86b2897ffe7eb560dd99df44036c531207481d2088840281c6d9fff6bb78e175cea510e5a94805b03c1fc05103040f103241090c04f5878bfff63842b8ea58ca20ab47900cf0783029a12c3 (by decide +kernel))
              (.leaf 0x2df2267ff93f21539467133d866200aa0b4534040007fedbab25ddb56c941e02e803b05a1d88182080007ff6ac986e7826a9a87bd9592034410000fffa3bb84cebcaf3435793b5203081920c0007ffe9e70aa74dd29a09bbf100950783013c0f0301e31e03 (by decide +kernel)))
            (.leaf 0x956532800c81e165f1eb400640f0800e42d0e34c635001a0782003a078394647c800c81e153e50c800c012d7fee41c9ff2b835e45a802600b5005200f1fff3f34dd7702a24eb140401540f0b6b24240060078bc810001ffd5e2e91d3b589cac36d007205a200ca0f03025c1683 (by decide +kernel))))))

set_option maxHeartbeats 4000000 in
private lemma region2 : Blocks 17 ⟨0,5760,4800,10624⟩ :=
  .h 2880
    (.v 3840
      (.v 2880
        (.h 960
          (.v 460
            (.h 480
              (.v 375
                (.leaf 0x206078501e05cbcd42925778f939233704813ffffd8daffd1ff240448077ff9f3dbf4836f509cb81b7fae017e1f4d188af94e6c42bae8144001000005878181e1407817305ec797f2ffe4e48d084c1afffff636fff47fc9061201dfff09b6f96b9bd4ee6e049ff0803d9ba74ed855b37a5913fa03500040000169c07a8043a06078501e05cc17b1e5fcbff93923563090bffffd8daffd1ff243448077ffe13dbd7f56f56a7b80b7fd2007ca6dd5a37900d75a7e6e8074001000005c300000436020a0586 (by decide +kernel))
                (.v 56
                  (.leaf 0x8181e1407817305ec797f2ffe4e48da1da86fffff6367ff47fc40067ff45fd97d266febe5b837801a02a9059cb021781034be38e84140298181e1407817305ec797f2ffe4e48dadea8ffffff636bff47fc9091201dfff2f76c6f4dbe150ae061ffa8033074b46a329339f39e03a0810004072800ce06078501e05cc17b1e5fcbff93923578a22bffffd8b8ffd1ff10019ffe26b6562f5bfce92e082013806e4d2738da1613dd1d72fa08d013606078501e05cc17b1e5fcbff93923775b22bffffd8d3ffd1ff247c48077ff866dafcf66f8d03b81f7fe201e1bdcd3fba648de8e991e81a40018181e1407817305ec797f2ffe4e48d9644a9fffff629bff47fc40067ffe1dda6cc66faf6db809803200764f6d3ac2c4ce116357e80b40318181e1407817305ec797f2ffe4e48e6eb10ffffff631fff47fc9311201dffee976c7bf9be106ae049ffc804619eb58645333598e99fa04100040000005e06078501e05cc17b1e5fcbff93923809eb7fffffd86affd1ff10019fff9836b5cfdbe552ee01e006801a1583580fee635d75203a021006606078501e05cc17b1e5fcbff93923cac3d6fffffd8b0ffd1ff253848077ffd45db53596f7700b80b7ff200b1e26d77b1de0d0d5983e8084001000000178181e1407817305ec797f2ffe4e48f3b1762fffff6207ff47fc9881201dfff8636ceeb1bdf2d2e021fff801f31275fdebec33c61bb3a01d00040000008c07a802ba06078501e05cc17b1e5fcbff9392435f97ffffffd9ff47fc40067ffe18db3bac6f7cb4b8087ffe007cc49d7f7afb0cf186ece80740010000002301d200aa05e6003f07c201c609cc00570ba802d20d9200730f6e03c2 (by decide +kernel))
                  (.leaf 0x4080602003ff9797e5fffffff27fc9ff6347ff47fc40067ff899d76dd8706b17b82b80be018b7a6c3bbdfb521ef02ae83940bd (by decide +kernel))))
              (.v 319
                (.leaf 0x40c0f0a03c0b94275d5d1ee7210ed4b8d6a8c4e775597ffa0b5ab91ce2403bff8f5ef07683767c5dc1d3f7d019b08360d696469044907f41820008000021bc101c1c1186fab2be1320b80106784f03bf2231e75975bee1b3bff41436523a987518021ffd51b7842a1bb3846e0b9fc3809fe4ab13b1f8d45109607a08d00040000119c0874043a080e0e08c37d631eb45708512377a82350d5b522b3a8d4675a3ffa077be91dcc330c010fff941bb79daddc2457030fe94019ebc59369631205a37e9d02a8002000007850407070461beaed67e2ee8b2d4ab13f95c24bd09d8b86a35ad0ffd042dd08ec61ac60087ffc98de51e76ebc5eb8127f3200d3ec5ca451fdcffb3b0ae80940010000049f000004a2023d04cf047a0586 (by decide +kernel))
                (.leaf 0x2080e0e08c37d76036994d15a94f75ecbbc13edddc395368ffe81ef3e2002bff8b96b6d9d3848dddc32404102baf9deea1b0b145ac50b823502d6080e0e08c37d76036994d15a8525a947548b0b57b83910555a5ffa069cd0800cffeeafb2f1badfdcc97096fffc0743d7ff78597632131e7e074403501de00878203838230df59eb6623658b992509ecb21a583fab8e3bdb567ffe828edc476b0e630043ff93b6dbdaab7b8e8dc263fbd017c41d605665ac94268697430a000c101c1c1186fafbee67366a67c913534eb8ff077d9ce97275b5fff47fc40067ffb16db9fd06f6600b8247fb60128acacb34228cffff875e83140018203838230df5be8bd55648feb3c8a290c658c55af232d1676a7fe806744479b0a430043ffb8dee6a99b78d5adc133fb3010fdbae5711ae47f85c67f40fa000c101c1c1186faea2553fa5266be3d5209d46d310789653298b5bff47108f51201dffe54f733455bc706ee071fde8067db97361f5593d3d55e3a05500040000008c081402da080e0e08c37d7bc735b9fa3b7e542975f32345e0d84878345b1ffa3fe47c0900efff7a9b97a68de3ed9702aff14020e4319f787119d9782f7d01c80020000008f0407070461bec303a0e5c4787c561503961bdbf96c041888ed9ffd1ff23f048077ffe55dcb46e6f20f5b80b7f9e006b4ced2a8dff8e1a54eae80440010000006b02050112042a021e086c00830a6303c20c8000cb (by decide +kernel))))
            (.leaf 0x4064bb1ab68147ed73b1dc8b7038f8935807fe84421f68b28a010ffd79f3dde8e6009d46b522cffc28068be97ed2596e6474b23ac06529f75c4a28f2fe5ffc90d597cd927bcfff09523fe2803bff5b1d1d28b9697d517f4863ff0279a6cea1343450f918ac86a03240b450093d3e49797e5fffffff47ffff85391ff14019ffec8e53089cd70ca82ea64dffe1c0cfa21c9a74489c82f664d8049e9f24bcbf2fffffffa3ffffb3fe4ffa3fe2803bffd91ca61139ae19505d4c9bffc3799f526534e72e3905ccc9a02ee01e50093d3e49797e5fffffff27fc9ffffe1ff47fc50077ff033a9dc272968aa22290c7fe7a3f54d61c67ac373222590c405dc087c125c078a0127a7c92b1dc26dffffe4ffb1a289f23962803bff425e56dc38ad8351c142c3fee6edbb3739322dbef91f8c2c3010024e578fffffffc9ff27fd98c46c51871401dff17063236876b1f7650b3003fd0159ff5c562b0e8299544b00202e012c7017ffffffffd9ff67fc30037f2fc7c06fddc9fc359f8448107d098784bd082c791b09b8249203020180800ffe52f9e373ffffd1ff67fd1ff10015fef7eb18ae71d20a62e6760d886acc36fa43f013599926d9ca43618100c04007ff27f42ce9ffffe4ff93fecffa3fe4868900effbf85a3c7f6e38a297187026414b40f777d38447549439e0f6413101980233033107d3048516d307a22303 (by decide +kernel)))
          (.v 960
            (.h 960
              (.v 439
                (.leaf 0x10399528ebf4b91f18c8c0079165a6b3b5da9da790ef49ab0c84d27d9cc4f507e42b92012ff93e7aafcece1f4b37256ff4c32069669f855b267b94decb0a0fac1634463ba13e2a027624e94c0ddeb02955e8ed32adf90f2a51ce5641ec96679cb080bb8189618021ff9033597011c2e34ae335ffd8230a30e4ddc5452c6913bc23c81ab0303a67bf37962c5a7ff32a44ebab758ef16bd494c449db18825c60067fe18adbdb616f639eb8a57ed60a8faf9946aef947bce59f0682030c12212092c6538765308a6b859bbb19d584327f4c1276e60357e807366750460c00effe0d5b92cdade5de970c6fe240cc71bbac208a0519dcb3e086400181c24160680a479b7dfdff47ba92fe820a7943f1ef617fe83566646f311830043ff7cceff0a5372f24dc2cbf2b037624fea8a630139544d7813d000606078501e05ca13aeae8f73602716315e52a576bc2c9ffd05ed208e3620460087ff795e018cc6e4d53b8277ea201f6ea3c156ef791f8d563e8114001000000730202012e040000e7060b04b207ed01cb0a2b096280ca531368a9c53eefae23261e1aeead37b4444821b4989518021ffa817838511b8a4fee3d9f408393ee4f0354462f1acbdd910400180ca5332362d491887c985853aeb3de910c23358911801dff51e3a06ea5b173b2e4c9eba86cb7f1d2223d344ac6eed8cc40010194021f0360034f (by decide +kernel))
                (.leaf 0x814b3db6ea1bce7b3a194c384036d3e54f58e41d1591c14230033fdb38ff2644d7c54ec62e18581d59dfc8375875c7cd92da0646d9814b3d9ae24004e6a17aeb938b3ef70659a64c058fd4364047010e685010f183413016ffbcdb90a860e8063d72a7069c15e7186b5c6ada82144decec220ec0a59ecd7120940d6e68450457f1ec0baef364c9276a071d237189d21b706026029ffaa2b3bb825c9f2b2e42206e8251124e392ae243f3a8bd996429101e3019703f40467 (by decide +kernel)))
              (.h 480
                (.leaf 0x41274b30ebce6f7e952703bd373fd0aca74e77628b24ba8e9b185512447f57027906a2a10486224025fe6cafd1f336cff7163a70d8414d421eb72f94a3e9ab748552706093a5988431e837d3c6507dbaf555709aef2f2951a45a793a0a59971212e6a0fc7950110302a90d248053feb8c646e8b39f56ddca9c1ab07ae927a6020f288a4dad1a4468d022a0387824e9662211c67f6d62a1c80535ad5c88d1fd7a4d8b704a38def1651438c9c23f705c694e90eb02f90da43b503e42db04a7007bfeb63696d5d38cee3dc98c03f0c491d379dc2eab2adcbd18a43e981db258320a4a2b114b3ee77b8ecbc53e244b13fcb77cc8aa50ad9832a6286a21cf04030025ff41a36e7d75be1006e3e1fa590412fb8718586b51e7724790c66052cf6d5f524eef2a3517023d7c4482f2b128cd355c700c53343110d648043fe661ef99f6374fb15c79bed1196631766bb68a8d875bd118414d01ce03c203ec02f3067c05df (by decide +kernel))
                (.leaf 0x2093a59906fc5b08159297d21deea99f310bc13ae16fcb88f4cc47c942cc1551839ea20edc4ceaff0fc0cc654460d0c219c01cff9337b4f50b7d2e6b1728a6e01c3246d6dd965c79ceba3829d8303b60962be47a69134ab96e06a5d737db38ba8a132f28e9e1bbc28c9d4e10214340bc438904f42505243530927006bfe76dfb942ed9564ac4f21ee80b4f15b8678d16cf7b7e8ca2624c0ed89754247b38205bf0d2a4383e668bd3dc636e2919f7714610892653443fc0ca43a1031405072435b0984149d01cffd58787d150ea065772270b640711b4d84080abaa86bb45cd29d40944087c12ec13be076f6a8a0a545f2fd1843d05cfed155c30ae5d44fb28c688712a4aa5887781b081f9dc80b9ee84a21b585338035ff718326f685ceecc2e43a0f281a978f98950dd92946f689824e2f80c6c5aa8f908b7b35d0435bec5c865d3f2d03794fa9919c894910d903910533d10e942b10dac2b9c018ffabdba51f12e36a7771d102cc2930e9c949b8b5d6da191d8908b03b60d70d24d6b92090acf9c73dd517abfd8c2fe0fbe3c9670cf114854a50e24104f382990d6c291c016ffa7f7a907f2e27bef71d101943658c7b4cdcf398a05f91d88e5a044803c408d4065f03b66cf99f94adff806d5ea96672adc3e74a95ee3662691b79791448b4d10f103490eb82010d06405bfec7ee68a1d397b5a5c854153059bebb30c469b24788ed12c47bd81db378117d116178ed098c4f7ce191c651a7f65a064196c148a06e3ea5886c81bc877c1348676128e00c7fd113d78446708683b90a7fa22a815ed37ecc1e0542fc92e45110228032b046503c20b520657 (by decide +kernel))))
            (.h 960
              (.leaf 0x814b3d954da9f834732fd58b35a8f28eafe845542582f632328444f57ca0c8451114844a8f01affcdef1ce68e73edd49d5264ffb85ce4fe8f2d8392964b0b2e2c0652989e9469d92e4722305fe12f6e3eab23cdb8f0a00effcac7392f6e6333d492d1f8ffb12467bf4e4d40400e4a2323080c403c17fc9ff27fc92420cbaf438d0fc23208fe41f08a8225687726035ff04de0ed8b77745966a1317bfc7201e071ce2ed040f9736b28bff27fc9ff27fd94044808e3233d09d227c680a7f3ffdb775fdcd9135a2444e90a7b8a7bdd5acaa2150ed49e4a85016d0f03032b1a43 (by decide +kernel))
              (.v 1695
                (.leaf 0x25ff0a087dbe3c63d92b4997fc35f04044f854e2660bac0e213d100b0c7ad43416659d05ce007469431025391400627406bff4b1c72acb9d14d52334a63ff1e8986398437524d59260d0ebbfbebb7d566f74db71b5b5be995aef4552ebe92c0ba4c93a9f40ae8e809a8721b8a00b7fe80f9b8a473265ea4529137fe109f1e886d6d0050324ad9c24079c0f0ad64c08332a764b50184bf7db3ead6a13554ba88d7a01520113be5931b5951dbc096b7dede2dfe20651361521d8da8a21bca002d3a039ffb7cefe851c73a2a90ba205ffa4f5ceaaed9a9a381c94a64d9b1589390b1c971bde0dd75f4a1f86e99a1e81f30bbeb5e7305805b3526b766add9e11b13005f131d18d003d9808c45e2a8f68d21ae84332035ff25affc481bda05a9d99c8dff028fde1d109923a14ca0f5fa9029405a3053207fb814b3d94cd17f031d1db5d0c5a458e7ef1e098db9661facd23a1af8100158600dc775051084c063ff891d1299b971ad51cf4843ff5e6197399035bf2bb9238cbcb02967b35c4762a3f4273f18673c075861a93bcf62747d0b7afe5791e3c2d91ea62264883801e8b26039fe84cffaf59bdf11aab19aedfe528ae3f619d89babdcad95cf90219096304400782bf14127485bd779ca0821d2f71e0a27ff5b188c6a8bec85673acf021bfcdcc2b4a14e0d00eff984335f50babf82b23195c5febd5df9695dd63d6fcca4f599d81dbc54ffbe3b1a3775b2ea6aff1f3171c3d59e26979da9019a018c243a5603b218b86432029fec326feecf723c0d646b1d1400f8e7cf1f03ec6ec7eb494d4bc408081e0e03294c54e10b1fc90046a783b86150146f18a67b148b2427c8a0a114827a3c980c7f5d41b87509cc5fada19c61f02ef5e755a70eb0bd2d7d4604eed01de096206180f03 (by decide +kernel))
                (.h 720
                  (.leaf 0x357c91a408274c1365758a08a4c0cd6166c78a231adc8287bef2bb04e8b33ab47038a0f08c7b4b1072c3f90e043895020fff1deb4156eaf395445d4eeffdbc8f4bef831995830299b1776ab5e34b07cd01c71dc7375ed78315e651df80e8203a6f4f94411f1411e4ca78837a4e016a0886f28035ffccddca43dd278da8c1a7b9ff7c1bfc582e6001e3e06db528810d8119f1dd445d4fca4bad207592410e60a15d005b10d06d62059910600a22d11c8f50905f4b41004351401affd656e748ae92bb5482538effc8a6605107adef3c2e48934acc024f4897ed514bdb3ce6307a7af6acb95d27e78b8907120d6a120eea320529881f48612803dffa89df8561d0d97a918a635ff881bc436dedb8d4d4c93267e901fb04b2042f0782 (by decide +kernel))
                  (.leaf 0x809f94b6f3afb140cfd7cc84afae0598f91c526fc3a2700528ef475c3270e39820b9f386721d2241fb04f3f90433a10373a5056c159d024ffee5e98676ebeaa543f5580ffd57aec083fb30e9cb0201b9a63547f33d6fa10472871b01d0964cc00f42eecef2a27a71a0c56f115baaa7a25ec31fd71548549107ec1250040dce8409ce8540129d022ffee1e9ee10ebb12d43ed562ffd45aedd7a3b2c1f730201b8240a0003ca8482810505d0a61454380bbdfa6605777c0f25d7f56cbcbc3b52891f63efc7594357f00dc8349907ac0f500405ce4439d03ac0c1d024ffedb6a85b8eb5d254465526ffd2a6f08877b24fdd3025db54409f0078a57d0d1ef42c1b69ca372ae12892c8bcc8c791153ef2acebfd465cf424dd557ee9530a47242f1ed21015d0440b4e643915005274083ffb1db47a5ba7ab151575133ff3e37de024ac49e49c0c76bb1027201c3 (by decide +kernel)))))))
        (.h 1680
          (.h 960
            (.h 480
              (.leaf 0x80c9cb4fcb0de5ba48e5cbefffff615fff67fc50057fdeff923adcb05b426962b3fe909f5b6f32d9780ac139715d80ca54ef6cbc7ffa42a2a88fffff67fd9ff14015ff7b7e564f72b3a5097d8a8ffa377d747ba364d20b04c1c54405980f0a0127a469708367ffffa3fecffb3fe28033ff57f905e1bbb723526f5943fe1033af9aeacc3c1fc13c6ca180ca531a5758e476b868e979fffffffd9ff22511ff1401dff7b3d9d1b5d41bea973a701ff347bc4cc8b9b7f3e6c9796701018805a302fa0a53 (by decide +kernel))
              (.v 510
                (.leaf 0x4065298b1c97fa0ba0b45df7b3fb07fec15ffe44122c703c90dc3c04bffa9195d94bb86c3516d5993ff0043bc220eca0872c0c76ce180ca5317228d22b4616890cccbf37ffd9ff23151681401dff7d8d8c32dd4b7ca988a729ff3aafc34f3c5ba2b49c9996745018805a3 (by decide +kernel))
                (.v 212
                  (.leaf 0x10191f6d858df5af30ae7f31a57fec437fe41da05b9f119cc4411143c04bffa23f39cee2c05a072b125ffbe61b94dde6ae52de03c38b2c0648cd435896b2d15986c3e79ffb0f3ff90c8820678462208e44691183c053ffe1d84945bc1839508d6093ffaa6786f74cd294d8c04a709580c93bce922e5cfa2cf1995d3bff61e7ff2151029d148c662188861e025fff87c1c529e105da820b0bdffeabbc273d76971fce010b880c0652988be39f09a447458e2321a67fec397fe430205ba3410e4428f012fffc2e1a41ef01ded4105822fff50de35085b46429b0081c23406d401ee03294c465380fd3627a2d72b99d5bff61cfff2151016d308c4620c8811e029fff0cc2a175e093ea840b039ffd4a5c515be690887e021383a80e1806702b6808903a80079c06499f64c4d2acd195d3e1717ffb0f9ffb2be46840e03c03bffb3ff4978e2aeea05cb145ffca5fba74c06ab511e03138b4c06529895bc74d1b55b461f1b6bc17fec347fe413a2c6461b0e04370f014fff5fe1468cf04f9d42dd804ffe359e2ac39b47f68f0181c0c406e404fc0d940b4a03294c4c628e3226d3a2e3799dd67ff618bff219d005d4c8bb408088121f0780b7ffc7b1616177c3f6a13abce7ff5ddf3543999edf9780badeba03a201af0194a627e5a2f6859bd1a9f0ebfffffb093ffb32e28033ff94584aafbc188351b55e43feca9f8b472ad1fc29c0dd6f39018101e2 (by decide +kernel))
                  (.leaf 0x80c9e41017d2ef98eeae3759d1258a8bff652c8e981e078077feed74f809cf217418d6713ff46c744485edcd73bc0d6739d80c8f55e206dcf7a36837dee0fff22d508effd953236986f21dc78097ff837aa965c95e340cb64e3ffa97b600d76d8a0f3c076728501a8011b (by decide +kernel)))))
            (.h 480
              (.h 240
                (.leaf 0x406497d48545273800f9ea114912ed43ffb0918e11ba820112444d0f012ffdbee8178ba01c2832acf47fe823e79cf41bbdf0181aae85302933b674101c059cf77633e346cfd0278d68cef8859416323233105c225c8991e029ffa95f3c7671c6450695872ffc477da2a5035d98670379c504076c0bbe0323cd687562ed5494ac55f10ffd875e4488220ec863c908bd41bc89b2264780b7ff8af10f4b77f00aa20ebce7feb5371eca61a2940f8118df4b0191e2a23cd20def115b6e5947fec3bfb443aa0a798b0ba44a11243c04bffe2d86b833c065950816003ffad6b8beaf8d1cc58c042706180ca5310f39b22d475e89db1da724ffd86cf08883415b3382548911e025fff0fc63501deb37a83eaf25ffd517ce316a679438e020b7c080da807181c50079406529896c4f910147b43b4e2297e7fec0e6ca45c10f2433e5844c210644d911e3c063feba1a86b03aeac553ed4f5bfc3efbf641aac0cefdc201681501df0783077a0947 (by decide +kernel))
                (.leaf 0x1dbd4c08e060f885d5d22cbba51a5e9de08816417b07235d060226c8a22174800b7ff48f1735dd298741276a33ff89f32e21a2e00dd5c0a175a18149e5713f88c8aecd548fdda4cbb457502a3fcc53f11ccd85919c836113c451109c4005bff9b3b95fae6757a094b339ffbd7da444c86e1a7a605139e280f480f1c0a51319180c6c41112f84c3d109efd71881f3dd30a0e66ec408c041e88a12284780a7ff16b00217787eeea42ebe07fd801eebaa29aadf798230e02a03bc07870293701227a1f8a0598def4d303c95e975acbd6fc5f1950fa73c4d886228c89e1e029ffe08c8dd41dd4f4a88eadbdffa72dd338f866cd07e04eb72ac0a59ecb0812ab69a859fa80b7273edc7ce04947652294943f90675c5588e228c89a1e02dffc51d0b425d9199a8d7aad9ff55d1eb841362cda6607335ba80f60177c0a59ecb61363790ae80d45838fcd49c1b548bb1b594d39e419db15625c8a21c029ffbe1da9949d398aa8d0a80dff9f19c32972dba11fcc8e068b101d702d305e10783 (by decide +kernel)))
              (.v 480
                (.leaf 0x80c91676e466a5dd85f55146a39d3ae8062f286a819eb0122a909022988a18118980c7ff373245db774daaa356b497fdd347467bd19c6b3381cadc0301924115e68aa86acd1da1963f0789881d6e84e51d3ddfe44e905644b914e44fc0ae4c06bffc619fa99bb31b150e957c3ff5cf3c9d8bac7c2a0c07e6ce180c92ca3053527cdd50b4f99099b382b76dc49eb1d5a427cbfd03a22648a6227605c26035ffedad3c605d7613a84eab05ffcbf5f152b861c37ee02d360280f68071c0a59ec9a38e93fd08e2df17a5ddbcbc4c8fc0fb6733d9e89c1fa7ac21895229889d1e02dffcfed22ce9d847aa8a2aad5ff7667ee12436258c2e05335dc80f600b540a59eca4db57a0dd98d107869af6173df7bbae3acb25d7ce1ca227bc0904522708a61c031ffca1d9b595d4182a8b8a881ffb260c17e165bc7131c8ca696d01f3025b081904b3 (by decide +kernel))
                (.leaf 0xbf623c383fc94312cd92dde724cd6fd50ac1ec825d206533dec40cda0837113e45290e14261501afff25de0733a9f0a81aed8e7ff76ee40fbd5c3fa4f80f6edf32289acad5b0acc008980b112247f58b4ee7f482db7d18731d4d77c119683a914245290d54269501cffefae5821ba29ca81d6d3a7ff59de6198c9bf56cf810aeb5a041002a77d9146fccd8c88bebcf2c79f25cd0dab338233a5f73b0b35ce37b918483f914645310c701210a654073ff893be136e62baa09eb2f9ffb30ba382596e3a17e052b9f2c0a4d664366a0abba36abed4b4b991ab737bc4b0658bc884a9beff231907a22888a5216c800c7ff0ef88a11cb8d9413b6573ff61c74c956cdb9f12c0a3738501f701e28149d031f04d65e98a9bd2711b8c9d999ccefc5b2b612a8e33b5fe45ca10e452914842750985406bffa918003fbc3f6351a95fe3ff164b71210ad621b9c0e470c5020802d306510507 (by decide +kernel)))))
          (.v 480
            (.h 720
              (.h 240
                (.leaf 0x4064595827b64c19e4d2cf5a5e91f144f4d56cb84d4f7791148419112a41254e405544423b0ba42610be54083ff7af91bd1bbab8952295983fe976f9c8c4ecf6301c1266ded80c8d7fa86d0bd2a9dfbd590467a6c71f131e3349e9f2f3225c84a2268823a9c89f819c84e28039ffe89d0e5a5d8f93a872ab99ffbf2fe593ca63c872e043b66481028097c064728a4d248e6f093c9e054010aa8a26a3671fa4fcf979a0a644e104553913d0359301afff396a701ceb63fd4395538ffdd43f9073630d55630221ae960323c0aaaae9c1a20ed7edb5ac7a4685ede9f92d27a7cbcd05c227c820a9b04f28031ffe01d95669d44ada881a90dffd30fc02815dbe4c35c8976a4901e2016b03ef0297 (by decide +kernel))
                (.leaf 0x5aa20b49e83f994581415b7d826c5348039ffc29c5ed1798c2539eba8342e380738cc1f90a9f216986f21a0872a048d0117fec431876977b70aa55eb487fcdbd7015905a7ddc582d2de23287606ce58fbc578eebce46d992c2a0ee8ae2016e84c2071e13f209e49a8c83ca7084861dc86921bca8107ffae33d5327675e6a1d6b057ff2acf63ec9197a431811cdc1b60e65ae99ae1eb42d3dbb276944de8fc89ad9eb7f24dcde12e77bcc0426926a320e29b81e886a21b8a8107ff6f35034375d0faa282a987fe81ff9c74218e57418172d8c20440038608c005a763ec5f6cd35c79175c2c27ceac97b0972e576a19e6e4227c846225483ea98834a88855619c85d21aca8107feffb1b4c8779ceaa462b577fd5eff15f299a46e178256ddc30194a65c6b3b6b777b502809489a27838b78d52cf572912642c10314d907d53105b4f9084c3810be43415020fff26679672ecf64d44355fcffdb7eee4d2332a6bdf0271b6260127a4ce23c835415a784391a62b80d52cf572a0c641353c41e54a41253903a90c050073ff9bfab0e03ace6b5183535bfeef6fe09276c40fa8c0d76b4501ea025b043503c3067503c2 (by decide +kernel)))
              (.v 225
                (.h 240
                  (.leaf 0x31cd8090b646ae6fc31113704c391bca7079df9fe768e7f2d305ac30fb1b5b5144644012c8d4d10a4c3c10de43a9501efff44e56592ee270d444d6a6ffe2d2e4211db4514930291beb78f4f921b104000ee4ce092609706c7e1f1970e96a42cdf17360720ff75fdb9391078e0412253242630f443790e940e9a022fff85e71d18ed393d4355642ffeccde8cb943390913021dbba40960034ecfad236dcbb20c485adec798f7ba7fe4849c89361d87383eeb8cf8c230439757c3d8100f4874b908cc3e90e243a15020fff27687078ec812d43355e4ffde2eeb8f00331e7f301a9ba6716c7609c34a79a94e9a7772e76bb73001c80f6ca34b0f733ae058068d06f925103d0160ac854bc0fa43810e65407bffc91a32753b13fd50cb572bff7587b4accacb6947c0696e45023e00f2f5f1405d6546a3174abd14a8282fed414c3d025b84626727a21a2a02923de5d150f105c191fd32421b0f843710e454083ffc81a549cbb012f50e55653ff709fbe6630c9cceac07e6d9d024c01e207160167 (by decide +kernel))
                  (.leaf 0x8c4e168e012128ffeae65427fb6afd4b03a5072fc89dca63b38f9d719110f0548f24d2c429b0f240b4e640ecee54073ffb4392c623ba29951895a9bff4a2380e33ed3d00ec0de702d842dc1e4afac727b854e82cc532b45b713509c4b0e1af8b60f557ef677d63c373ea20c8d499092c0ecfa40f4e840f4ec540109d020fff3a6727caed3555439563cffe255e5f206b40951b01f9bea6764a4f5f87ad62c3bcdfa5dbeba4c0cfe9fe2ec1c194f2280fcc0d11989f9e5e43a7ff1948b4a9090c08cfa405ce44064ea54083ffcd19fb483b325d50e1580bff8323a513b2cdfca6c07d6ef1026a01e204fc0157 (by decide +kernel)))
                (.leaf 0x133055186f12cf40230b3af5872f47c2da7eee973a3afbae66d86d21455ab18908884a9369b218d87121c08189e0a80f7feb17f1fb9c4f65423f5f7bff38c753898adacc75c1537205a120d557a85b56405144efb1f22b1877fec631225fe40d2fd707597271159c47a3a1dc954d10b4c3b10e24094ee5407bffd9b8aa653be71551775d2bffa36f708322d654c3c0f370ed0248012f (by decide +kernel))))
            (.h 480
              (.leaf 0x8151dc4455f9b7822a234e327a13a72d5558c3c4101375ba41bd76840906750907b5290f2c2110a64369501cffd3ddf24f3a909a845ed307fe575e388439c564b58250ec3b4c7ea789fb3d502a1ed8c16abb074f63a8d3c61a2bd494e770902559211441cd4841dd4843730a642c10da5407bff9b7bfb9ae612ba0a1b2e9ffc15da0252c6ebceb605b3a26e9e6c453060ef0d7c35aec921ef8740252ba54dced711156414911e41e54a41cd48432b0b842d90da54083ff917ee514e31dfa0a2b10dffb9b7add1916cb51b605b3940810e00f1823701e1c0a91799c8f717e0633372e4fbfdff15ade9a72e1aa519a6cba0833b190792284822a9887880e88612a039ffd75b95e875692d04b5b10ffe721c6980938b8167029ddca67c070f90578e3a0c4fb87da31eb37b7ee4c95bbd62c2428f338dd640ed80840101f5190455310e0c18108043115020ffe9fe73d53a0efa8256d197ff23e661edd9bf5911814ceaea048203871f80a1618ba9971863db09179af75c8b7b216ca1619d0f3addc45ca10e40d54a40fd4c433b08242290c25407bff8b3cc092e54bea0acb251ffb517a617396ddb21e05f39b2eea63827791dd39db7c26092543f8c7bc31b824a78bc08b14234820a9881ba9485c61388482184a80f7ff1affb989c43b7413d60ebff69576ad742d71407c0b07191020f01e3045903ff08f703c2 (by decide +kernel))
              (.h 240
                (.leaf 0xc5f3b1e1dcd9c78f60b1cf1986ee48e81fea1c43895cc668033bb6b05941c7215800180341a09e49a8c87e612c85e21d28423403dffccfadae5761fd50615b66ffe2aec1cad6b9647eb035de1e7922bf3e3eba552633fa2593864d77f29d05d9984bdacf844ea6e1d8077cc6b68bd6a1007c0f42a09e49a8c876615c86221d283a34041ffc6dc96fc746fdd061da3effde26c8bee8b86e2070361d8e409e0096e074bb390aae1b6c6fcb3f6bb4302994a6491c9284925d9e59a493eaa49a838be1723009647a8886c618886521d0a80f7fec87a306dc9f2541c56373ff416f458248dcc55fc0f57389024602d3 (by decide +kernel))
                (.v 300
                  (.leaf 0x6a5ed7bc0274820a75570a8b6d2e174140cbbfd4612ce3377522902a6ac618d0819e52a6c874618c86e20a67ba148d0107fefc6fa761d46f941d36a43ff71170e38dae4a8c1c0fe77b59c72c0b6378445ebeb5d8f9c93294750c17a711fddcc16ae76bd2e0971fe1a4209524fa7c875618086a200678a120d0107feef722cf5d1f4541c968a3ff638f1d6e50e28941c0fa7675024c03c28ec9b0d3ef833039a4fb38e9a73e52d31b042975892790e4852a7390b29c2071d95a4fa7486d61a886e207279a11cd0107ff39f7e3a5cc46741c964f3ff8d3b327516df93e8c11874b1024c01e3 (by decide +kernel))
                  (.leaf 0x13011631c4b4521700a38bf3e3e536c6b25488b068dfc2db4ca2e1f2700cff11b653a6c87c616486c20b27ba168d003744045ffc7f9b8d47735ad0665c26ffc515ecee06d2334971a8f5fb973e5201d2d36969561738e70b4d01c7a541eaa32ab2495c95799e0568903b3f86694a9d21f585821a88239ea85634041ffc69a093f76e9450665beeffc257f3803ed0760f71a6f4b2049003c5f860f6c534e2a46ce61cac73f280ea328b5a65060c3f31d671ffe9b00e90a97a51a7c87d6158867205679a148d00f7ff14e95671da81741976eebfefe3fe81a233ade55c69bcdccbfdabfc01683f0239dd438a4b0b32b1e5a6ca99526b5595779cdb39a36be2b0388525193aa021f98532194877a130d00f7ff0fea7d69d966941956e23ff7987007ab4e67cb1c0d27921024f01e204a903c2 (by decide +kernel))))))))
      (.v 1920
        (.h 1440
          (.h 960
            (.v 1200
              (.leaf 0xffa3fe4417fe8ffb14c4b88b00cfeb4d0c2b9f2e04531407fead2ca4da673c564b9258501ffa3fe4ffa3fec870a00aff6f7a1244ee38934fb7743fd62b71af95370c76dd473dd0808a84b1c0647d1f5dac6c0875168ab47b3ebb13f617fec9a120d03a0f010ffc36d1969bb6342861ad897fd94f61e402dc9155f8328ec7bff2693ff47fc9ff429fff67fc50067fe13e9a125da4a142e56c03fec14b143ae2e3d071c1777601013d078202f705a3 (by decide +kernel))
              (.leaf 0x203269371ef9cb2cd474897a9dffe12fa1bc80050001ff9dff35425710c1d62671ff3182d3225bbedb71ce26cafcf55fffec32124d4439000c0003febd8f5ce42dc3296c58a2c2736630cb426b7e4c892fa7827d75ffc2794359000a0003ff6a4f1cd12ddba12c2de35c636edd7dfe66ebea590498aa0a836597ffb0c04a050d240038000ffd433ec814367cc7b0b88acd013602a7b0a1bb9a15212bd96b4c4a251d8aac4ffe15fa0b080060158caa1ff5a8fb95146dd1ff62b51562026e0384078a096501a0cc09f5b8371fa32d806c439556a7fec4812774369000e011991c3ffbe360fa2b3ac83fdc4bc47a80a500e1833b0385c024f578fffffffd1ff87fc58040001ff9bcf3de8070d64b62371f93ff27fd086ffe1ff160100007ff04de40885bb426584d46ca8061011bd7103dffc967ffd0aeffe1ff160140007ff5a3f039f9b6508d830c622ffd0efffc8fdffd0d4ffe1ff1601403ab2307fefd5c0bdc975d516b8ee88c100f7038701fb04d703db0782 (by decide +kernel)))
            (.leaf 0xcdab62b9c905f6e19120cc74a6f0c1610af7d513c40030000ffe2b3867a738fd86b0d4926580c9784d013b6311af8f450a67e580d70aa25480050001ffc39f17bcb71ba53619f23ea02360785a4e45e42092283da5d701d8d52a605fdbc18e706a54c1a03b227080070001ffb9ff56a02703d9f61e31e5303035267385d0d8b8bdd7d5b9e6be1e4da60d282796b09816489c2001c0007fe593eac8edb8aacd89045d480ad01c38169032bd976b22a58a62c94e8117ef326ddfe68db530ff37042a8a25bc2a06c2268800700b4c94dffb56ff7caf6c3023618f132399052ff2ec62ae71882b69adecd7ccbbe8991d027504f2ce1303d112e40043ebff8bcc8e9c4771647fec12c7a6d9745c70b93185d501a903c380d1887b22400270f9770e9d3b2c3ffd8e823fa093221480087fa71d4a9776bbe9afcba59fe6793909229b8123aec3deaa7a3dea10030e65bf38462399c996b7abfc7610b07239d031224489e2188800b7febae9b405da2ad42416d3bff347f0ef710e481aac13876f101c203c3036c0f0306d714df (by decide +kernel)))
          (.v 960
            (.h 480
              (.leaf 0x1656ba8ec37314e235f6361fce3b91a96551780e928cd574310244c91344004bfdc1d7270ec186469b02c7fdaebd2f88571df21b9c0815981d3a7e4b7be090898fc64ebdd9c5e6ca2ee9b0ca8a6160fe5ab7904622488a2223880097fcefe93e27447b99b6bae1ff236fa64d69b1dadae74dee540788177e05492e546b52f231bf399dbdcf250aa444b74692f5d0422daa8321136452910342b15016ffea2cadc73bc5c2833ee2d7fe624fc825b6773f8b8f0796d815231389771b1231d30186987fb217de49b33dca420596839113e410d4c43f406843015016fff1dd38cabb411a81eadf87ff78460feb2dcad11d8116f1c302a4d7caf943c9b665f8b3b65118a41d48a262bcc82cb5106722748a521d880097ff8aeb5505d889140eb6ec3ffb82f111e76e42369c084782101cd03c203e0015705e60387 (by decide +kernel))
              (.h 480
                (.leaf 0x2540486f23f4e0a6b62f9658da3c780d0b170d29aa132f7c443983b7064614dd0c74281a016fef17fbace226c4db60daffbda99b3326e634b173ab05bb26d2dfbb8cbaebc08c3f73b29c6c9f1fff7c512ed1666ea6c91e60b2905e205a952284891811086ca128d00d7fd1fdc8ac75b6399c6bbedff3c07893b71b91bf2e7a1f4a4088c177eff57b2666569db7236ba6a4cc5e0caeb4cf5162bb65e914aad15eaf6dafbcef54fe82790aa32221822214086fa108d00d7ff7e616ae5e1ee5418d7463ff703792a4d35121bdc773dbad8862506a7942a9cf6b8d85d8610825e2f471fad635214f867e10c81f47d4f8c75fea61213493511108c1f10b4439d08e68073ffba72bcfeef10fa09eb919ffb237e22701a20bf2e2c9eae60547894da4257eb2802377214d3add7b1e95ccd335b0424d8683b10554f1079529106c14909a4361501affedeced4dbb896e8266e1d7feb1efdce74671966b8ac79c1021603c2048f01c706fa0387 (by decide +kernel))
                (.leaf 0x3f537bc9903dd96bb8b597e6454629f5b5930f33fd11f857b6f9863b7deb6c3290a95813706434029fd3cedc65cc868a3ac12dff5a472a47c1cf5632e9760be793b73f0de31f909690d59c76ac5ea1288cfcdca576d355ece09abf78c49837e22cb92a4ea7082da3182f217480f9de85e34035ff70769075d7cc66636f257fdbc9de9ae96f28f3b9b67e7d025a04b386588655d37ecdeb02563ed45c8f6b66358be475c9c11f865a175496e00ce819e52a6c81aa0d84c219c8269ea85d34039ff9c7f9a41c746e639eea77fe670eb02556c0b66b8fb7d01eedee6a326ece50d4ea5006c21bc989bec1e47907f255ef505a24f26879439543dff1fc4a927d3e442b08c43110ef42a9a01cffe5fc3cd7bc303a8392e747fe42bf097b46a9d15b8f77bd1025803c204bc02d3 (by decide +kernel))))
            (.leaf 0x2c1fe7a9d0dae8ee94464789753342248c13c5376559429ca126860340091100b0001ff9806d3c7073576f63db2603d37faae557af194048c2c9c277e49f2de9cb41de3a9ef417d06004b23544400281a0100003ff1bfdea4aae5262ac6d247861a87dbc2d817cc75a8c72b7e33e78d976a61a0e6eb6607020dea32001c0007fe205c1f0f1c88f5d8cac8a280ad8169018303c1788021b0e82477896723fca1c1e493484dd6530c844191404002e1a0120003ff556ea500ce0cc02c74a375612671f7863a2bdbe90d879ba60448cdd6530ec447113c4002f1a01204278e8bfe964f78c20dbce4ec96e21540580168c0b64249e55384aa2b7db57ba6b6a2776b8e084a43f119aa6bb8a0662066a42001c0007fe99dc12c21c8c4f58a1c8fcd78db1e81d1ce57907b254074fa63e80e9d951dccd7740b04519000e0003ff455e27484e3afeec4fa456405440f0be6d1235520d4f1ac547ee665c811082482009a5b9beeb81cc8a42001c0007fef75d802e5c013d587ec76080ab8151e81975090c4649266003412af161215492bcc0436ce37641024521000e02959403fefa2f49640dcc5fec5922a576b06d1244b672c93d7044334090c5b07a4e4c119a70bb186c22388a12002004bb1917fed9dc446c5751a11b94986e1017a03c3030307fb07660782 (by decide +kernel))))
        (.v 960
          (.h 1920
            (.h 960
              (.leaf 0x14d9a22c6a754ffd167835858040001ffbb0ff0565be753a9039fa995a8b547b9d77ff471e0f2a0ac80050001ffd63e3a84276906f6209384a01d6070f00933fddb0d67ff47fe10ba14480050001ffc1c6850d97503f162652fda01d80877fe6cfcfffffa3fe1c010000ffea7b03eab3bca1bb1189ed180bffffffffe8ff870040003ffa97c1282aef19cec4467b2403080f0bfe4ffa3fe1c018000ffce5738ce63ab99db1ce97c100aa070b026d0782ff93fe8ffc28a2c020000ffdd3b6d35939920bb120940100b803c3 (by decide +kernel))
              (.leaf 0xe931a49c66dcffd0fb8322883200140007feeb7e9553705c6aa5ce7fd71fae7a5865a5ffa04d8940656b512840028000ffdebf1c5653b5069b1d49ac1f3076a03814e54bff88ddfa8028ba56b72024227480060001ffd78e814ab7517df61ff311b042a4854ac39838f2110b47e86643a21b1dcc76e409e404d4240030000ffe8df5a2e639fe30b0dc9659954ec8ab5308dde5e05e2cde6bd4684e58a25db9e03a228080060001ffcfeec111f73b40561af2b8a0286070c056005a746aed066873c05c4ca240ca75d62044bc2899200140007fe8abac3b35d0545d8c5ca96808d021d029882d1d29bb1fda8e1dffa2f107ad11040028000ffaa134335bba899ab2e794c100eb03c2075a0b43 (by decide +kernel)))
            (.leaf 0x45bfd09b80baa1a0ba8c2000f8d0050001ffc7aec4e2dc9e80a961a39994a8802c7ac9e3cd070e1cc20ffec84d1ed26400259a00c0003ff641f8731380a9753013f020256087773679e540149da6370a05a3112ed5a2ec3291e97200150d0070001ffd86632d9076bc4f62af382bd424f7ce92d7c8cefca9f234e437df077a3d54c5993a98200178d0022440240007ff4799a75e9d6667588dccd2cd2a3bd475225fd825b6b5f2e069fbd70e801bc954e1000ac68038000ffe7833e7dc3a98d9b11798ad014703c202d10387042d070b84a531d15a62181016565447900080003ff83de5ec4b8bd61529d441bbbfc087c0e678e103876acc87649af601320869720008cd0070001ffd4de0e31d77775d62db3bd202780877563e80b2dc629e6567ab3028629da20bed2c57dac98763fa74800463401c0007fe8019ba675d61b958f74be6db46eaad9f43c38413199b94df0652cd9701f104f4e9000c0003ffa61cb4c32ebd4cac43a69d776dada56fe79b97cf6a936d9d16e5e238c5325a302c90675010006a68038000ffe4c34f8c23a3a95b10f97010162038702b303c20435070b06940782 (by decide +kernel)))
          (.v 960
            (.h 960
              (.leaf 0x3fe14008000ffe4d652216ee79bd4c8d630ce6122f8f7fe871c12a2c018000ffbc972bb28e70ced538d1a2cc611d9afffe87ac0dc2c018000ffbbb7332b4e6c59d53051928066012d7fc28010001ffe44d8f5c5d4de3a8a0aa09c703d07ffffd13b0e0080007fe507ac34772ac22a72a8c2602fffffffffa1ec1c010000ffe7af213d0e746c54725342c05fffffffff47fc38020001ffc58f1ff69c668ca8e4a30100bf0387019e0386027c070b0327070a04ff0963 (by decide +kernel))
              (.leaf 0x7c60cd42e900060003ff8efd675ce4f59a1b3b0d1e9c1ee8722000c0007ff32f1ed347796c2a73eb2f660834410d437900080003ff9059a2d83b6fa7537f568a016a0f0402f60b4795f083e412744110004c68028000ffde46d8c40e9ee154e953a0f8962d4ffa1a13f050d10640020000ffdb0708ef8e838bd4e0d2de806c03c100e502d1e076239cb66c1ae8462000c0007ff60b09c1e78419aa562bc96e391128ffd102e818a80f200100007ff5af127ba77f8e2a546ba24036012ca8320f152796845c11d42e900080003ff997a70dc3afef7530353c201b2096781e291b0bff41b206a1600c0007fe7633c78476a246a9eea524032c168a0268ecb3fff43420b0a1bc80040001ffadfe7cbc5cc9e1a9e6a3b100da05a3049f0f02 (by decide +kernel)))
            (.h 1920
              (.leaf 0x22ac731001a070bffb2b2022bbee191d4c195005805a39ef1a840068258ffeb9df7b8eaac2463704040160168c02c83c0a7014008000ffc4ec1d0e3c688a8cfad97636b18178b0040003ff977abb2ae790fa134b369ddff850020003ff91fc2e94e61d9a121b2a100900782014e03c3ff850020003fe88b52c58ed64ca3e6b20100880f02029e0f03 (by decide +kernel))
              (.leaf 0xcfe382800c81e1ffd035d437596e268b0d466428010001ffa6b1f425e08b66872f7040210168c03e4258ea828025200080007fe2fff7da71e7e99d7b959e70a0040007ff05e42f71dfd1543916ff2010e0f05ca14024100040003ffa6b7c8a2ea7eba1a1b481009d038701fe0963 (by decide +kernel)))))))
    (.h 960
      (.v 2880
        (.h 480
          (.v 2400
            (.v 600
              (.v 450
                (.leaf 0x2c74128c0db16b4a5f1fbb6cf0708c59e68045ce33e2a489dcb63e0e0ef5678f24bc8cf713548846e32d0845f38a03a42f109274073ff46d6034873ae51edc7b43bd009f7c745cd10b0c9472d11a4f31b2230e10ca6f8b0a74a27ff11d51ee696d082e0552b5c38a593ae8e4eacfd3a672706b469c7580f8ba7140bc8602111833210508107fe38bc7656c7445e3b90084e6026381e57772d6562041a2469a0a04fe058f51fd2bd60a358bf75e5b418475bd169d51705e27d3a5771e1b712edf23b18b5bb49c76d886fcc1517ce081d901d3090850212101effdaf3991a52e633ad7121082c035cabc29d4fed52d8fb427d33f6ea32b9d0abbac77e93bbfc711bc8329f2fb8cb7f15e64f2daf5d76164733d10e342f105538206c42f907a74073ff63d6754c2b94e485c47c1b10255c17d615ecb86af6e44f25e2811d80f1026b00d3eac0308b36ed231f187e9837ab15f70d7fc4cdd42fcb3d4e9da9a00d054a7ab5c0088ba78208e7ba13c8219c185a20fa03742039ff733b13e551d33776e49e15580f4021a06b8ed88e43fe8a2a61aeb42b632bd8114d3cb6e1ff080d7ad76b158a77a0c32ff6485e727d3fe1d4bf4a296842329e880d9da85720826f408485b20e0e80e7feb8ecc3bd973295eb8bf83ae02dc2ce1aeff86a63085a1da959bab00a1834d898f39a9a23aee5401182c9ca23da780651277bd935e8ce58a875996c8148ce7a21ca85b207a6f40b085c20d0e80e7fe98fd1ac1f71e928b8bf820a07e2e7e83ba6da4809ec8ee4969027101c3050f038707a303c2 (by decide +kernel))
                (.leaf 0x30775f60382792a74a7c9aa8e39c55f8fbe6745c349e69c93c579736e37250d17595a3a0365206d5ef84c6f3fa7253d55f146842299c185a212182820fd08127fda33f07de9b5930d89b445300823e750813b3016316d1964f15 (by decide +kernel)))
              (.leaf 0xb80f115b86c3ab9b44dc16e87373e04be08a3f1ca85f1b3c2029f3e59c899fe55e36194cfcf9e85cf498e8148be7320426b812a04d3a039ffc75e83e61cbcfca8dca47dffbebcc31dc61ba9ca2c90568e9e08e810a33a4a21182e4822261336424f9d40b9298c19dddb6d8e94f87ac428250092570bc76efeb6984a7207ff77d060a8aa71a14a0503a031ff924f2b55dc59bda933a121ff8326cb977b9ae84a5c95665cd02980387d73d49901632992ca7246d432cd5c37f7e4928956126e49a9903e00a1ceaa97b1d8a32ab77570a0e89a38f243a2481e9c48672a0118e80d7fd317cc50a715c4ea6368147fcb04339c3506a9873f265192040a280b4abdfb08adbaba545aefb2ca39ebfbdb21d1115ee0a9f3862ac270de8a3c0daa9b14f7c2e8fd2d30bdbf14a8f1d5cd4a579228a207a6ea15d821213ce80f7feec7fa4496f8e9aa4167a17feca875b47b767531c325458b540ae0078f5385c361b945abbf603b9c2c43a09776f0ddedcc56328f0cd86a6f3f73daf606af2e44f1fe3946392e89204269a18a0553a035ff5106409ce76679164293103fd6723caf366b0d2dc59430bc3b26759cb6ac15fed55129ab6dc25ff19a7564f1a7c0efbcb2ca9297e8ddecbe4549dd2c815e49a3305f32029ff43165461c75fdb364272eb3fd5177dc4286aef70ef9432b872045807854d35ac57e2f31bf61b3f0a2f47b6655222788b5fa5e4e1b9646807f220e6aa82867f506913247a2485aa05a6a61308513a039feea4ed7534732a4164c92063ff8fe8c590566d0d6bb74a5d5706eee3c395f03f097d8dfaa89ecc0a823aef135a512a06650dc32a717261b25dd0b3040be3ac122dd39016716e12c5e3ab00d89a6f615884d80fd08107fb5f9d932b9bf2d1d8fbc56f008b1af46d63d30f4a60d23a510502b205a305390d230a0e14a3 (by decide +kernel)))
            (.h 240
              (.v 255
                (.leaf 0x330d30b2482481eccd29d579497aab7f0dabebacc6864eb9dd25fac467dc3b9769c4bb7d5b7c7469328291c5064154ea40d4e3018407a74083ffcafb7abd3a5de1511950dbff81a3daba58c5333ec0ac6c1dcd710826295745a3834ccf20f321f1c53022888add46f9fb3a769327dfb2eb296004c111e6d62228f28520a27420326f80ea0413a03dffb93e2e399ceef8a8f1a5b9ffab51c0b65a5bdf2aec90c6991027c02d3 (by decide +kernel))
                (.leaf 0xaae85abda0c72d43c2313aba356254e979862eeaf61d3e5baab261c0e58c903eb36429128e210582f9f882f9d48299d601c80e4e8117ff7b34061e765daaa23aaf17fecd372e11a5a0a7998134df2346d5c3bf55f31ce2ad715033b8ec0c1d034cc298ada0206a02296d5b47f42c04ac5bff3b7aaf9897d92a34aa2068d68020be75209a7380b203f3a049ffdbbd5849dd67b0a87eaa55ffabe1d929e865f5a960403730de1662bebfa325e46844ec52a3de1ccf5d058e28c7ad06879fa2c935d94c9434d5e819f8615481461068c1a502416cea411ce7014407874093ffb65acd4d3abf5350fd5423ff5307ba13e0caa303c0816df9028f00f2055901c7dcadf79ea7694f7db440e4e185b71e893f0b64056bf670d66ab07e1d700c6855f8c3b91290210182b9fc8289d48229d4a80323a041ffdd7d1cec9d885ca88eab41ffae35d2beaa66fe21604cb764f0e0ff29a8eda696517d436e4d9681917e0a4bbc0c1cf5eb6a7fedf7184b32f835d0217a10e47f469066c19502413cea40e4e7011406e74093ffb55af70e3aa7fd511b5323ff4d1bc62f40c8a078c0986d31028f01c3052001e2 (by decide +kernel)))
              (.v 180
                (.leaf 0x1cba63542586e4c159fe2726532862a18f777870854beaced169ee2025d8660f7a37a9f7b6debfce536adc9a971408dbc0a1e87e359d48269c204120a984b3a049ffe0cdb999dd3150a87ba8adffb9bde42cfb642b4ce04436aac28b6188831b895245a6c39a445a914da95e91a82d317280b59e53c94ba050661bb7542228b90e470b4693a104337408d0269d01affef3f03988e828bd43e53aaffda25f8ed6a30ef61f0225b05409b405afe10b5707c186cdb05bd98a5b29dcac9193571b0b71586a497d32fa3ae35cfd6f9bb6696da350ff6cf2204902b43217f8c247064633a103d37c08040eb09074093ff797c00f3ba12a551a14d93fec97fe90b7ac2e288c0d86b3902ce01e2 (by decide +kernel))
                (.leaf 0x128c2ae57cb5462889af9ac187155d39655f9c2171d8ca4d7057cd21017f128bbaba3475ce1fdc1840eed5014fd344f7d983bf846309d60288104e80f7ff77f36d0c76b1dea2eab0a7fed067063465a713c181aee083342a71e90dd88125f3c517b2cd94a21c0563e771ea17acf77c960ac513f5c1253363ff31ad4a4e858b85cf6aac221c8d67620b67480c08386110e8117ffc9b47756761faaa1ceadf7ff862f2f424da0803b812adf420558016f9b96c367157c65ef6b7c4885998a40b764637af9daba6d0a6f71e0dabdecd7cfc0df1e41b13b670f33169494a7bfd95880371b4ea4164e701a906cc231d024fff81e9f12cebb135433d580ffee49e82496b3b46330201bd5600e05daec4279cf0e58fd89de4e7e5093337b77ff49f55c77848e778815b8eec03ae8b4a7570a0e8f33fc029b8a1706a359d482a9ca03a20c18483a041ffe47d776d1d567ea887a9bdffc217d9c94565e1e1604fb712815980a9c4353defaf148efbb79f952de1b33b6f7bbafff8f3a96808ac822b8a518eef2fae3627dfee6b305d0faaf4c3c73c71f176b416014633a904d394068416b0867409bffa65b006c3aa333512752f3ff318fbcd70aca3981c0946dbd02d300f20889021f (by decide +kernel)))))
          (.v 1920
            (.v 960
              (.leaf 0x1ad1907c7ac5a3a2fb147972ef577c7f547022aaadfc7d1bfe70b99824786dafe8e35d93aa6e38313c329e527b7ffb27d4c1e413c6d3830172e90b0c1f109e8408bfece4e24b0ee3879ac65e3ce7ff528389fea8da2204168f3ab72f39e36ac44387b82224e8af4e65c6e73e6606b5ca27ddf2f93f528bd1f9d69e086464be2d3c996e93139c5f1c4e280c90373010aac20909e8408bfe528ed8d90df373ec6da2d3800ce9796aea55952eae690229ca8152021dd55bc63fb129937366b0bfa92e0a84dc7fad991a5254762798d693d684ec5d614d585f67b0035e9198a0f9d9a30c7de118ae6421458482146834609948127f8f7df858e9b2d86d8e64391007c9073217f6323fbded198521d826774cc5b62eeb5bacc2830d058995eadc0f6eb0f66834281e91829a2fea3a7a2249a02c98ca389c5030207e622141841213508107fc7a9f56eb9b3b8058afc40700686cb3beb3ab18e47fd19850dde85debfed20e48f0b6001c74cbbfacfa1a32875cce3643390c6e2b2e364c3a4b2c683054771c4e2820104f321099026d06698083fefade235603a7a015c8c42fb009a14730f027b243e32d1205025933ad26cefbdb80ddc1e0400816ad274c24cb5165100c969b47568ab725208dc8dd829232cb21f6030ec6b38a07840ecc6424307c42450549808bfee41e3bb53ba235b5c8bc269011383328d191b2dd69fd1214e3902a802d2053c038707d805a20abb070b (by decide +kernel))
              (.leaf 0x59ff5551b1c0538fac84307cd5cc18d55462c22e2b43ed4e5d2a11d2087d96620cb1bc93deb30d02916cd642dc02530b08840d4b902421020ffbe57ec528df7ecd49bcf48ffbe6be726da6d55a9f64a732a6e9e448d5caf1c2fea2c1e1c73364752db6447e65369c065a03d7efdbbb8a4cf3fb1519a49a0482199a82499984d20725d8131080f7fec158c9d29daad9d89ccd86ffb4eaed2a80acc1498e4a7b11a813a01e1f68af8181f6a3d01c39bb7443d122670cd52db988477b14251013e6a59a29e387fd4192ce7d67f06b8c42f16cd4c2a10392ec09e84073ff3e4ce5692eaa8fec4ea5e47fd6fab9e77fd6098fa325457c97fdc350e9150b80c6ae30c488185bf7a466301e5021ad2e3d73e9b9b2da5aa9731e3127bf2939866fed50208d26d616481997183e4003dff89feb7ca473d36d62772833feb6d1eb62adad3a89592a2b852050a07860a4c0f07c81328e8419fb592019c3c3757020a6c55dead116916f32ccae3f8f4f454d15eb186692a85209e6ca18183e2164e80d7fee2582c965ddd34d89a4ea2ffb6416adf90ccf9c1864a631a2c0a0b02c4be2217c34bd272d12ab505dc4dd3e94554db7093ff7158ee9be5e77fd8b0cf2550b80d4ccc2490b47406bff522c92016ec66d2c4da66f7fd6b038c4dd362736c32539806409140f0f5f0ae45745e5a3ec025e3b97e134a74d68c5929c36b34e38ddadb9d001a362e5eed6f6ba3e1839cf61d18ee3900bff0b4573630a842cb06242521022ff87ab58b3a3a00cab21792b5fed1b5f9febcd62e9fbca1459e902b20783078503c2 (by decide +kernel)))
            (.v 480
              (.h 240
                (.leaf 0x2df852c0a0f74cdfa4b1cfb7859a80b7bccb53a259213451833844ac5dd5e835f9c846e72547e388e273208e6b8138820405c85480c908117ff4c386c3d73e83aa2429b97fe7f77b489298adaf1812cd903061927f43b716ed0b5a978201e1456454cc19563a4fff88dd9f497fdccb6f6b0423f8c4d1e137b9dc551446d39903f36409b02940588407bffa29c7c9cb9cb3751474c43ff32bfeebeaac1efabc0b46b550289025a98e28c297053376a8d200271de187e50dc4cd9728b76dc0b7fe9c0017d947b444ae2d03ea618c3b1ace440b4d1029b04242a9d01effe6af4dc76e5798d460d22effe46ee0df13cde4baf647134dadf75ed7e58005720866daced20d3e5c5333b81da9b1b1f21b1eb8e58d100d3f7e96598935f60b2cc9ca51da935862309c285960c48573a039ff8a3f43fe9c4b30a934a0cdff8184c9e48e9b11d2fc94a6679028f03c3052005a3 (by decide +kernel))
                (.leaf 0x1dff0ea1d5d29c9d611990393355f5d1daee6e3f01d9ff3f205d2d6997d33fe6a070706814438ea71208e68814d82c20465980f9080f7fe72f8445d74041aa44e9887fce1278c359591faf7820ad973187718aefaa618b3f82233567fbe48c5652a23eeb1a382075b5e23e59f7bbb67cd946f716452408ea7220926a8140822408c85780e508117ff07f825a474132aa37a9a87fdfd9f975b298ff8f581ded92398634d9c9a48d353a2798708462ee8c50ee13fb0ddcba7d64b84d6c4c2e37c16503a41f9682f1b46f38903533c0aac17100d2c407a84083ffadfcfd6cb98087513f4a4bff55abf34a3cc13c46c0b66b3902850197052d02d2f5c7f07dc11b126cbea36af4b64d3738bc2352c89ce1dd18022d5b2c51f3749c7b871c42d18e788e85d1acde408cc902cb06a4094b5020a1020ffec7f653b8e49c1d45551eaffebed60c07c4de7dc66467b502c9f84cf1d101adce6a465b9394911cb18195a9e4374f84582d7ee377d339be13cc1c1902152f0251d0b1806e339ba85c60ec81696e0444203dffc77f2b755c5966a8c7a211ffc626c5eba91b6c57ec8e96871029301e3054c034b (by decide +kernel)))
              (.v 300
                (.leaf 0x70bdccbeaf31e44824594c91478850bcf3531357629308c0306ed8fba0956ee7a116b3fa2feb7ea7ac137a29af06a309ba046815203142039ffa51d345d5d7d75a958a971ff4801c2fa2669abf660af37a8d29aca1589dd45eadcc6419e7bbf4ab4e100f41c20e5f68c3d16140c8919d45d00cba0d17642005b0cee5d6956ed4061d135d82b18ce301f1072c271d020ffef2e93344ec1e8d465d55affdc18e35fcc347eccb03d1be47dff75fde623d419f28f526aec026dde5a7bfb5647509ac1b9f3f20bf7262258f35ba2c6c6ca3b970cf821d33f94d0345b374091029c05c84073ff853b09b0ba9f795197521bfeff43a4d67ace489bc0c96eb5fe224c02739cc10e7d7b69bf0136541e4e32be7c309b7a8949719405cb8d57e34567ee4da83584c7eddc89c811d4e8416cdf022c0a10132101cfff0d6bb780eab7e543f54eeffdf9be951b133888ff0229bc76d3749dccb9e55c0aa525a9179e46fbe203d8ca207da5c58d576f1f77baf268e971c0b3e1b8cc791cce84144dd024c0a50162101effefa6e3426e951ed43f543cffdcffefc80d327b44f022db75409b005ec1488071ad2bd08941f5afe848f5723bd8888d60b0a851365b1cbc74cd5e0a6373c7546146c0f26c5e2257e2f8884e098f0691c4ea4154e1021905cc27403e84083ffb05b3f8eba8039512951ebff517fb90834caea2bc09e6df1ccfe7db572f0d5ab3f935bae72964e6bf6750dc7d0997fe43d6f04313e089e004351448582c2c78e04717c6f3a104b374091028404a8407bffcd3be03a3a24b150cf4fd3ff903fd4255cc66295c0756cf90288011b055a01c20d5202f3102b04b2 (by decide +kernel))
                (.leaf 0x1b86556742d5aee6734c1f43f7687aea87fcdb8b5fed42c8f24388f80b249df335b78b06bdccd2fc7be881d3863c491bce701b409874063ffa0f93357bba161528b58c3ff3b476107b0d8f6c4c186711d (by decide +kernel))))))
        (.v 2880
          (.v 960
            (.h 480
              (.v 600
                (.leaf 0x1818a952ff0f4c2d4e290d515d229a9559f2ec69ac5998254baef052af3253dd4b880b6baadf2ddcf482fb5dfc6e4268e27ba158d0107ff4df24751d1e1b41eb686bffa1b30fe2e2e479f7c130774da42eccba599dfbd6dd1ad9e2d690dffbc4d9a73102cdc66cbc8204de0ea3df07ad42270d19949a91b194b11dce53f1a238e279a1358353a03dff21bfd045714805108d6fcff87a6d0a505b7665a30865c7d681718e90069f0443e13a573b82c847043a84257504fa654e88290818a916825e6ed962064c550a8df9ebd258827194f454073ff2cbe2f10e3e87a127b095ff8a859e1b926f2009609e39ecdc908321866f9f9165df6a3a5e357df0a9acc1f34329b3d595470c11a80c1738a325524428b03f3d10573a905b3c15005a7407bff811903d23bb9a3525159ebfedc037241fad63473c13e7065026303c304de03c2078c0783 (by decide +kernel))
                (.leaf 0x2a2929bb453c8aa263515f2bdd7727163f6a3e0f7189d3bd13e892437c62b7553bd09f7514c4ca02be45cf2f33492147b3dd0be6802550629c08bff2672bffaef227a17cb77dff2bd7bed4fdabc8f6e5e9ed070995f0d75c65ae7896394b147f87ca768a742e8857e2b95cedfb870efb7eda93641549577e573f360d94082399ee85f34011910107fef4647a5ddf267422b7133fef51f7d6d5b573135c93bde6c24a3dba61b251a531b30c5e9e1a454f742d0d202493f53850ec6126732e42519d035217a925c2c1ff41ca6400e339ee85d34041ffdeb8ffc877e255047dce2ffde03e0b6e4d5564f7136f94ba79d3f2b9ff9f0234a5400cd8daad82613693f61234b1768d277d5b2c6106f0a619e03521b4ad7deb050141b75816339ee85a34041ffdc1a3e8576b59d047dc08ffdaa3f1904ed0f6357136f60204d8038609dc043de9ae8bec4c195746aea03bd1a779736df653d2f434a855b31eb541525c7d1912e95a30a8cd449bc847b57528431bcf742c9a020ffe8cda767bad9568386d817fe7d0ff386d66d0deb909790d0261021f09fa05a2 (by decide +kernel)))
              (.leaf 0x32791176f3865ea036a9baa7389b3c1752b030b2bba749f952ff0f8d75d496643920ac5f5f1874d2b4853c502f30b055429d0849c08bff30706a94f156aa1c2b89dff448b93aa45b6ccaae75df42648d619735b2c73a935aef91c22f80d4290fab2e25ba7b7471706e609445cebfe731af436ed9376f5fbdf5109b1fcf5406cc4680282201cffccffe09ee385931d37533ff42672a4ff36c04adc7bbf3cc79323b17ef5e402e28a041047f066c8dad03462263927ab615a10a4cf177d359d90984f507eb3d4e2fac84d9027aa1798253a03dffc619f8fb76fb450745be6ffc855e38ea0d4ba1f71eef7a204cc05de0a0205a5d35466003f8c8fc1fb274d54cd1a8afde9042e3de5bd0636a242fd01e4215f99e0492304d6b3d5af496c11e6ff144e90278a165838a12e83c4e045ffb17bc40e75483d0b5da36ffb431f87ae0cf77877346f14b817120c24be304c7eae7b76de49c615b0da09cbdd61135a35e02d8cbe68f0dd6028041400a12b34044e3668e7243d8f276a13d844a109100f7fd8a7cc2a1c7a4343dd5e1bfec1732c1274e0d4c9c2217399028d05a305490927 (by decide +kernel)))
            (.v 960
              (.leaf 0xa9b3c9824032e6cce1466f155de5a3c7701be4a91e8a8164872a1b4d0055a0c9380c0256c499ff47cfdc8ec6d29c9656d0e2b3661fbf6a89aa46cc1a540093066530daf32a90a0fdc61e248ea8360dc86421de86a340151100d7fb59bff7dd51e4935df72ffbd879a1a06e6b271759f032a03f00bbf06d9be42775e19b7ba7a7e229ebaf01f5456ebe54ad49661b5c6fd056b265394987385a47e5c0bb7ef75c0955886801b114ce6802ad07ec0a2a01effcc1afe1cec6d5330b79d3ff46e6bbda0387071dce4c032e6ac318a56da0b9e86323d9bd689118815f4f3d0113f734ffb6fa1cafa8675fecf84b253849cebbb671ac1f8d67aa18cd004844039ff8cbb89ddcec9e64daede7fe3e9e2a3986e2991b9577e49026705a205210387 (by decide +kernel))
              (.leaf 0x17153fb0e413210f81fe06b2c2dcf06bd55350d462a37e6158b0ec63359a00a688050000ffe37b2d33abaf87eb17099f5874f800ddc0359f0261f09b59dd75c06b93a8ca14a8289a8d004d440240007ff8cb974f55d774f5870cd6ac98b8ed2599a5052e95a2bbc252fb2a8a520c2bed3861d203e2c9acd0050440240007ff7dda240ddd3c565870cc5080ba012d817681e146829dd938a2e48396a9ae09f417712c5b357d2d6b1d7dd442f1288e329b4d0055a0b1380b0001ffd4deade0974297762b32bfb275600398101f2d5a02d6b43620676163f2c0199e4fb942564402938c982ca1346b371a00b088050000ffb2038fbc4b8d666b2738efd01b10783036b0a53b8b24215f3aa02a6192ad8ba46eefddd921ae51a4e84ea02667340109100a0001ffe30e7e7b8752ab56231315b654ca2897536f5766af6b98d70c075ffb7374a54a50af40bcd268023220140003ff8f3d6d834e7ee06c5c25544059c0e1e5936374ce3a9ea71418779ec4f034608a8baf528679469380f0866a0866c340135100c7cb794c2000395ce508ff9033a62053853cab2d68c6901ca096304d80782 (by decide +kernel))))
          (.v 1440
            (.leaf 0x3a60d740c4e4400241a0080003ff75d92d83bbb26d54c3567baeb0a6970c45c6d0543d1acf64002c9a007288038000ffde76e91aee95c154d2d390c868ddb743db8c0208e68020015cd0030440180007fedff871107405dea68e979404140f0808dc168ffe07db6718e62878b1b04790e8420004e6134010d10070001ffa3bf484c1c52e6a9f8a091f764e6a39eea4d81ae47e1ddab970b0cdfc258e4cb185480f8966734013110090001ffd98e1cf1a772feb63153a1202e60786057212c74e81bc0f540d4f2400209a00a0003ff6959e6333b4e23542554438e82ac107409cf84001c9a00a0003ff607a5b073b0ed15421523201a807858204aff1ac41bd6b5d2e88e3aa1c80052340180007fec07a1565731646a7968eb4041c168f070fcd8d2947af88acc2c23ba7e499228e200178d00304401c0007fe42ffbd966fb1b2a7de78378b6c25d929a65a005e31553499b69748f3249d4950874321a007a88050000ffeb0b259753b1f8fb16b9ab1015a038702b2096305c10782 (by decide +kernel))
            (.leaf 0x1646316800d03c1ffda38d179e087492e6058802c02d1d440008000ffdb19baeceee3f33577c2b342802c200080007fec0df0d3758639961bd15ec14015100040003ff5874defba2a14cafde12804c81e100a903c100fa0259c814024100040003ffa4f017acf1c11a1aeb9959b81e50b240018000ffea1d844b3b092e85ded7f708500ca400199a0060003ff97fba620e6b48a17ab26500b203c301740783850a013080020001ffcd59920b7776050d05bccd160bd433100060003ff25bc6064e617ca251b05500a307830160078203af0c33 (by decide +kernel)))))
      (.v 1920
        (.v 1440
          (.h 480
            (.v 1080
              (.leaf 0xb8ca9de31cc6d6771664c36fad3f300a213649a92b1fbe81dfddd67904f46f797cc90b20b9a239c5ee0276c590579f29c3fb03314cbcc2410372b21020ffe56f4ec29ba34a1b1379591ffb2b5e8de34180bd9ac9955e7daa756bac54ed4e3c91e8f1eb9df5e36350c6e1caee18b38ca00c82287d0787da6133bb088acd3d9430a1c36faa305c2d144b90114ae8406bfe8cddae9c8e6518ac6ba4817fc7bbbc11c135d149a326b1730786f5be1d5ab6f033236a1cd8867874b958096c04c0597edaa87d753a800c66c267e5320b12158001fc292fe0744b2f90412dc0292aa101aff98737c0b1393372b1ac906dff2900fbf27c55f1d23c9ae5a35028e03c2053c05a3d2955abf0b4c7ec9b87f5d540f5c97e71b59266aa145ed5da9de80aaf371745d4b89956ce72b155d961cf71a238c263205e57613881b95a8354c045fef49f618db6fef41643116abffbcdfc44bb9ed201813494958674a548684834a9dd39dea100809e825df35db19ef12207c2ea6dd9648e7ad6b02791257c2935d7e2505242f8ce65214984e205254a10130107fc7aff34f9db4e6f58d943fb001cca72433dd333ab0bd2035371029603c305640963 (by decide +kernel))
              (.leaf 0x158b695fa69315649af40919812117bc9dcd7d774161b78e1d94a93f86ee39960622fa612bae7516b75191fc5f0604706fc30c62f97d845207a5542008d70127ff2e78b1909db2cf58604e40ffd4276808a70d40c80645e3310f8d956f19e3857fa0cfa68a6a3f6f950585917cac77236bc1f11e5dbac4cdf9d60c337b0f7302bc79cfb7f22086f6bbf8a62e97d844206a5542041ffc9963668e76967f618137d3ff4701a69eb534639b9917aca72054c02d5f3b5cf72efeaac62832bb6aaa881a12e84943a405d1f6d3dc85ddc3e1cdf6aeab9aaec8e72aae59c5ca52edc0147f2e6948b3662a8ba5f611c81f959080215c04dffdc965438075f859615334f3ff8c7dafeba9b37cf079184c80a05b0032f4b6f3439a1d0091e24cfb3433bb2b4dd50adf00fba780bbcb8b990ef5e75f5fa5b6c02a9580e8a554debfbc1fd543278209c552fb0844094a884006ae024ffcfb7299ee3b0052b1419951ff5d4ddb256ad971419c944623902c102d2a1a34416140d728b2cb225310433af791cde08d800034a5d05776272b9f1e3b8314e294bf7fccbae03f08604d2c12c8e706a2b97d84720725642006d70127ff7219e1f0dd4d27d8754c04ffe40ef0410c2c72dc56497b090816080b5e740d804047e20ab764f5647089e83fd4b773cf41f12eb02c0c3f57d91c54efc33a93f905e2d5bd04e0783f194d4c2b104b2f307e42921020ffb8ab383aabab272b17b9749ff1551e3a25918955efc9675ff1029301e2 (by decide +kernel)))
            (.v 960
              (.leaf 0x4de52fdaa27e8101c2410524b83b0b9e6969999728432501bdc94424de640e1bf142daea0b6c96b55594e5b93dd23ea9b07613250a50ca2e96682f4c035ff6cb69449874a83163612ae3fe8225b43e3e332fc979350c41b7412a4b52ae6d7022eb9f119e3e26324b3c4ef69138ecbe037d6555b979e1032e4b5f42986e30ed2e2e5ba74075d1c274a8e0c31a32178a65942039ff5a56b60ee73e923635f2763fe5525c9eac730fa28d9354beba05580785ccfbe27c6c53b704663e7578adf4cb077bc528c508b1ad01946e6ed50c629ee47211f4c7b64ac264763737975d983f154b1420a6020ff3827a0266b86d02b2f78b6dff036ef71e9a16a8c82caf658fd027d0963 (by decide +kernel))
              (.h 240
                (.leaf 0x16778d5da28ea24eb70c02f9025ae912c7069db04c0f57d1d19b096c7b17261544def8a9f52b6f4867ccef2780afd08609b042513cae8400f505eb808bff4ffc40fbeee1992c4a671f7fdda6727ff296c5883324219d96ffe44d128f29aa8b933bdd1a582d8f8ab60673b506e282890834b505e95a84c5d4940e8e67fb74150e32ad5ab2583fe632f352409892564200b170117ff26986b07ddc9e4d868ceb8ffd439651d3b0d8714e646533dee5b3831c5341d446448205df405c2b88e06fd550af9baa557319e46d0e5f7caf12194a5b74883f67abec5fc5053be8e63197d84620865542009d70127ff9358635d1dcbd9583e4f14ffe97465a03ced79e07e441b3f6de7cf905bbbbe4eb482f2250bb99b988c9065975c842f7261b337c3746426f0941e06440172dddc057d2a2446cf3a388c65f6120823959080285c049ffe2ce3059e76b5df60f939abffa0cd9e7e49b5299939106cda2055c02f60afc02d55acc08c4b0b59d94a59e247a6efb9ad9e4ac75d510a069639117b01581688409714ae1c400fc70887085c0bf8f4fb0a0aaa4807f221820ba0744b2ba10056b809bffb60c8aec2ec9042c2d66d07ff16af48af4e693fb73233596040b5c070c2d200b4b9d9bd9ebd71112d6cb82411009d74f20c7238beb29795c706580ec862085ab8b1d6b5ca83205398f3187b9640b73f2ef1a06752b982b144b084016ae020ffdef7346aabac6b0b10d98b9ff9d39d7bf9859c9b4dc928636d02be02d3 (by decide +kernel))
                (.leaf 0x132720b5083b5004cd231a52b84b50f2cbd0c13ec1f8320d26ef46a7558e0a7aeed549aa6bbe09a8d929ec43f416407243383514cae8401a2e01effdfbf03e643bc5c7b1449dc1ff9e13c3fdaf1ba229fc95468b99bde8e64f4c6ff6c6676ae4df2ebb2b92c29e0b8c29abe233da45b5517d30beb6cbf17f2d5f3f294c1e6b8c2af1564486745c5b164b08401aae01effd95721912bb2ce1b1469a69ff9020cd39049acdc6ec954660102a803c3 (by decide +kernel)))))
          (.h 240
            (.v 255
              (.leaf 0x23ae72ffe5daf9d283af523336b5ed8a408ef86f8b23d0342aa42a858cbd94b63ddd1de46a59b30d1ca057a4aa27b601b13cbcc1b109c84093ffd65c0398aef45f6c28a7c47ff63373487116b12f4323319aa689154511fc9be9a33651c51e38fc785dbcadaf5c664fcc0b5800826221a2d9ece2073c738f7bdc4fe9565fdc8346f23b5a11a074512fb07442821022ffe43711063bb8025b1049c75ff9a5cd348f19a32d6dc921646502b202d3 (by decide +kernel))
              (.leaf 0x8bba73f3f68c34bfb588ff06bbfb2368234f730e192d94d98cf2fdf0d88c5bc89e4321dff6a4f8af8b7eedd4d509292490244f2f3060425a1022ffefd78e9c8e3104543b517efff09960f52a0de3a9c6444b544dc4c43163390dae0ddd9e95f0410897daba680ddf95229e38350deffc0e694922b0cae6d924fa4b1d2dd90d80a5dba2b6b504098a25e60c884dc03581054051ffde5f5e519c3a69a876a1f9ffe017c4bbd99b87b6dc88969a502c7011bdd4e3dec6e781c7c3e6d6a56367116e998f72aaa86033855f8a3195aaf35ccef0dbd5fd9e1fca81360b81968630f8c8807adc19144bcc1a909c84093ffaa1f4ce1381c175107418bffaf418ff15d367b25d9128d12a055602a7f1c536041e09f94c789c67bf51dea12d63117b6d32e821a37ed794a74e99ebd48790ff90bc5f3510b500ccc0c2310492f305e425a1022ffc777c3856e1115d4715040ffc98de3dadeeda262b6469b414c658eb292bf0f914fd3a0e4503aeffff6aead19a42e149087a9d58256fe53dbc93731c0e168be6aa06260611482297604b4203dff8cbf9a8e9c160fa8e8a025ff8fb1c943a05b20771c8dc679d026700f2050901a6 (by decide +kernel)))
            (.h 240
              (.v 240
                (.leaf 0xf7f1e6a971e057e9429273c48601b313f0e2b20840ac887a527f86afa35816306decb269577e266e49d864a76282c8ba5f60f881394908127ff093f04016ff952a2e28027ff25d3194e6c6d98dcf233da2f65fda25c867ca25df74152a36b8124fedeab0d3e42016969b10ebef7390da95e37a1caf815b60a892a70c4bda3cd0b8f5585d17cbec20903129a1001100f2e028ffef0f069c13bb56cb0b99e51ffc524cb560e1af1ed3c8cf674502d201e3e16229e50b6b3fa30eb45e9e94e1a3ef76e0bdca5b0375328840a431851a2ed6d3cdaea2e91ebd5edc712334cf03adad250fc592fb07a405ca4840082e026ffddef05b0d3bba97b0f49df1ff85f4ccba2c5ad138ac8e466ad02c400f2 (by decide +kernel))
                (.leaf 0xcc324e8518d85002d75dd2992cdf279dab0daca49501723d341b8fc86707c7d241c7604c4cdf72d7029c8a3e6f8e9fc610ae2e97d83a20265042006970127fe57fc281571bcbea4068947fd107fe3a78983972581ecd62bacca73fe0fe4a0adb9e7d79e56f54be2c9a934c3b0050e840ce0beada670a1aa6d96fde27a21f62ec85c0930dc1536e98104592f306e427210042a8093ff7c3dff1cb8e93551514643ff109bf58044c109ecc0a66b79de8dcd9808e8ef2a1cdecf96e2a614a8f30c42057ad99f9705da27ea6d4c9034e5c1a34ebf8df14dbf33fae19dc4d80f8aa5e60cc84d42041ffdf2ef8755c7853a864a3bdffc2f5fcdc29601d48603535dafc758dcdfc7d67c978e7d600935ddb2e0c1a8e25d37d1356d8c6bd619c181e9f2391d4d6aae83197727361fbbc32f4d40168ae5e60d884e42045ffdd3f3cff1c4ee5a864a2a9ffdfd2c210e99bc45fbc86a6ac5029b012f0548012eb58fe6777334d6cb27f8e5fe2d20ddeb4a2c42c8220c74954057a142370bbe0289150932cc15ad56c76e2241227f3130386d8822c97d83a2141080185404dffd40f7b549c2905a88fa161ffd809c44bb55b93196c8a469a502c0016b0af9025a (by decide +kernel)))
              (.leaf 0x4c5022b0e2c7e8113bdda6a77184cfb7e196bdccdf50b2ca738cb29c2d87e7696c18b81f46b8a1c45a0e63197983d2062514200c602a5c049ffd2ae662c5cd0d6a93aa499ffb4cbd51e9c66ec8f60c6b6b6c164f10712c0f0998c8195f9d3d53c143e00cc84e00344339a71a6591585b9b58b8f56150acffefc06e1bf015f446f40d2e67209c4b2a21005d019904cbc0a3fed13de43b38ff5952f343e3fe2e77c123eaca36d3c15e6cc19f575ff873bdbf1c375f607a7c5b1b8198fad938f9d60123c8a29a87c413925e52b8286e0dbeb4013b9bb1019fa04b502d03a229510802980b881f5e04dff5e1f32319c5933a994a0b1fefbf5f11a9262630460c3b570815a81695df26ef191e7a354142d2f8a5cddc06aaa8902525fbe36b5c7bef5f4a2bf3508eb0dc47b6430cbd9e5298c6ff1c4632fb07e40cca484083ff5ebe4d0038bbfd51e14413feed77ee9616c2636bc0fe6b39c203320d22aa3d997e33fc01738099ba0f145a95df174c2a82e8448d180ba554986baa71277676c5e07cc12a23b8ca5f610c81f951080285c045ffa39fcd621bf788a8f09f7dffb2b9c4748b9b935a9c8ff690d029c02d3053f02d20af705a3 (by decide +kernel)))))
        (.v 2880
          (.h 480
            (.v 960
              (.leaf 0x97c639972791e397d43f38ba42659f226c9edec46a96341b3ec36091122a3a709e4e174950c9d1ad54731bcdd01e908cc29c0648401aaa01effe3fe17630f04e9d4c756f6ffcc45cc516db803f3b0731cfe6df42816dd10ae73e8acb58cd71dab47df4ef4d0fca948376e6d304ba25336f767b256e5867a65c1a8c26a8124838407881895e03c4200c550117fece73ddf8767e62a6b2a7e7fdc0eec9a525b136db83d4e0c2053208777ff2269606a5d7c3a9e2b9dad995fb9e643f5d9a99e7ea43e70121ee7584af91705a7d15f10c68001ccf5f02bc90bc512e4092840172a020ffb086f92b0e8aaf54f2d298ff7030e867d033d3c430761b4d7668a863407596a82aa879f4e92705e4448a49371c1b3185a0835b1231d54bddae784911dcdf429b06040f4b50212101cffd8ceef2cae8f3a54a05358ffb435eac5d43361877058db5b7720df775adc30de65a77a08e16f46e789c9669b0f0fa1457d57e07264fd74fd7c472ef6586a894c2b808cf982a2797582b2125080f7fe997a03a8730102a3f29207fd5dffac6a858cc2cd81f4d85b8bc340ec43ff564e577eb00ba8d35cb8b6440ebf72b77bd00ef297ffd88cb89b3d656d00e1a0046d1b4da4084c302d3078410cb8c12908e8408bff425d6a503942db522f46d3fe8d9bf3d4c2c160c3c1246a81029902ee052e0387079a04b20a45070b (by decide +kernel))
              (.leaf 0x2ffd8e460221daefb3dbab8ef39e976225252f96507826662bdbb8d71e83226e5a2b4a366d67ced81a8a65ea12982e54030097f1b17fd05de12689bd2efd942458cf19332f9bcbc4b759a0ec8c1f1ee5498bb27ddf98a0b2ef85f1fb273018fa2dd4c36a1346533b02742dd09ac1baa01aff4b74ae33b59d9263bfa1ff725f19c8c5d31d46ea261187d3fc5794bce3d260ff7f66a967672ce0e560df4860052361ef07e3e7353fbde80f61caad2b203e24985835a05e57a13183a5403dff4d3b0fb5cffca67d6e937fdae0d98b27707773ba257f61026205a304bb0d2382cadff8ade24043352337fabadf2f2c395c490d6290da9061329610bb3cd0301379c3a695a409ce859610e8514400e9500e7fe8a690439db07f43816bbbfebc0f64e2ab5eacc5cfabda2cfabf5d6e426575799401ecdf0647aec509c929e017c4eabfe47f51751970540c7cff5109b1e4df01510a0c269d008ec1e2a01cffc89e8a83ba007a85becb07fd02efc239c67ccebb97f792180bfb2f53f44b8ec1e42fe9f399a9103feb17a3dd59b1affdcbc12dcfb4cd1a5fc6ba73d863697aea4d8f672a14184b3a00d1500e7fe2278593dcbfef42dd62e3ff247b0de12ee4e4f7c17e7731026c03c204eb04b307600963 (by decide +kernel)))
            (.v 1260
              (.v 735
                (.leaf 0x2523ec19dbef8d814760b71af3edf183122b39bb5cadfc226d068875c1f17630f272fe7880f42112caf021608ac20d066bc083ffae781803bc36db521f5f4bff801f0f29c4e4be9cc12777fda225ac3407df5c35ab480912b05ebc669a77e34306ddd3621fa3820b24a67b5a58198aa5a811d0803fa0c9780f7ff46b2685a774422a43eb3e7feda965b4f2dc1115f8250eb4a046605dfec70bcebb672790cef7ccff3c137fd76d901572a16c5d0146d15bfdeef12892bf57d574b149952da12779113ec8308eeb24a209c4b2cc08641d5080c1dd054bc0a3ff3fb9493e3b9947537156f3feb9d33ced28de77aac1be736902d503c2885fac5149d89d417c88efe2fd8eeab3b026339d2d5533237b1a258b5bafb52023bd0c75f169b5aa3f03447174bac1a909981b306f0121054bc0a3ff175b45193a863d54214ca3fe7b43772612d618dcc2446ee902a005a3 (by decide +kernel))
                (.leaf 0x57f0058f325982949cb3dd5513ff8f6864dd09238976c0fa3699e029213580893e031c0524c611a8355e03dffa19af5fa7613c50b9dac8ffb869d07b22d9cfc37300fa7b048fa8d83f6f83ef86f6aca88ea03e3246810364b1792aa0571d944317195c88122399b202a213d84e3a0129842a0b1780f7fe6670267dd421942e36843feb42f8f62d353b39dcbfbd92812901e1488848dd77a3d8e4cf6771f0ffccf41c5cc6802e5948229c1fd37fdbc0ae435ca7c883b45719ccf01d9088c0dca901d108d423b0854182f022ffd39f36283956aa863ac377fdc1ffeeb3b6724fcb9cd7839028b0387 (by decide +kernel)))
              (.leaf 0xb75d438cde5a036f5353dc5ad97e338904981ae278b662451ef17a4c6b6783083c8ca5ea0664f60e9500b0001ffd796f177b72ae7b62d5261b76d9761d0c9e42a7ce168a5c4cc418e542d9380f5c0350ecfc097e98242d48a4a0dcc9fff0644328b07ea8060000ffdf0b8cf5ab8e0a8b13b91bdf55010d68fe028b5a56d8f4d143df27b6c9f4c86e54ed40d8d79f6b20fce0d19844611fa84224949842a091780c012ac8b1ffb19f67ce06feae5627b1d5a03de070f32724a95c697b2c4024d97f93f136bd42f439ceb805327595f6687b5364e1704a31581e3573b97b19c612f5033283078a80600fd63b2ffad77b8b06b7dd78b1ff8cd9021503c20619070ba9526b272c7d032de2030dbd4d21d599967be38030450edd9e191eca937693094c1a4bd32e62e5bc2f2a1f742573f484a21949843a099780d7f85b78dc74bc227f70877fd4f3fb0961b2f70d915c3f8dce226901baaa9df90148d8611c8018840091c7686496b36ba7db52419278e80893d44cf983aaecd947068a254d647e5a708c3f28b08b4162f01cffb279ee5eee6cd340379b3ff1a8e65caa39b2dbdd18418ae01c3240071718c814dc98a16f415adf0c9cb93a95ca81e12d134895ebfcb64f090478184c9153862883554302c3327b08b4182f01effd7bc281fbc4a8a8736e1e7fe123dc39e26fd834ba017f19026f04b305230a5307c00ff3 (by decide +kernel))))
          (.v 960
            (.leaf 0x5b920041528316a2958bc447a8c35a69f61044cdcd9db035144b1421b040a8048000ffcf4fea0ecdfeea54d74f9aea9e77118667ea72cd60d8eb945ba8b9fbd89ec14b4737d6009c4b2c50809c048000ffe52708a86bbb717b1ad9d91017303c2cb1f625541ee45db0d010948719dad2b9e62e71a991fab9d0bc88a2e97284860b1500a0001ffbc3e61b1c75d3a96437310397d63c2f1e2a3617fb821a52ed96c298af8b3fe3c0724fc422141af9dfc18e23197a812935835540280007ff1f9ad8c69d00c7d8daca9280dd01e181b284b1d01fd6a1ac943c4e9f1f4e3d59748148d3c0d3bf0d2359a4d001795e8374e0280007ff3638cc3d1db0a1d8ea4daede08f217b9aeb7d3940dd02169a7956a309e3e73a41ece796ba1189a5ba10938090001ffc3c6766ec755d3562ed312ba549539b0ae3e3172208b5484d92028e131d543a1a912399b0d001c96910090001ffbdc694f9674b64162e92e1a02d80784060c09678d311c99f203cb6df4e318bb1758e6de4f18c9bbc97f09e1e66a18ef073499953a08cdbcf95a83313cbb422b040a8060000ffcdf776823b9676db21291e901f105a306a70782 (by decide +kernel))
            (.v 960
              (.leaf 0x25d02b3290002b2b9a008c88020000ffdbbe78a48ed4f8553dd4c2d3d4622eff0cb89654f6c3b164be6800cca541ba700e0003ff3ebca97439c731543548838d1a29786a9a94f742846f4ac3a1e8b66134004652a0c938070001ff95feb7c5dca9feaa19a2a9013903c202770783c74144e04002b9a007c88020000ffee3e91d94ec5ced4c1d532ebec440b2d30ec653ad04740bcba680232200c0003ffac1bc6feba4323530b4e3a020c070f26582367e22a07d9dbc0a5525d01b407c4d311a009a88038000ffe1a761b90e509dd4d95196c00144a78d23fa85cca83d03e2e2f44b5687a2f998d0052a0b538090001ffbebfb5db5c0f4ca99a9fb1014b03c3029907fb04ac0782 (by decide +kernel))
              (.leaf 0x341943a00320b4600720785bce096e440008000ffd2ba60f2edfa7354577aa01040b4601781e07248002c340080007ff43e2808de193744e36ecb550ae4001f9a0060003ff8cb7db54ea906a279b2f900a904b38d43110009a6801a220080003ff507f9a88e2f02a2b8adb100c005a302450f03 (by decide +kernel)))))))

set_option maxHeartbeats 4000000 in
private lemma region3 : Blocks 17 ⟨4800,5760,11584,10624⟩ :=
  .v 1920
    (.v 960
      (.h 2400
        (.h 1680
          (.h 1440
            (.h 960
              (.leaf 0x464105149499533c2933bc8656ce628d0afd1040aad8205203e8368dfc07bed04a9314c83ced38424bd6c3369cfd0261c91082760e5900f7feb53f55696fd7dea46a7e17fe9d174118fd9f453f825ade6348de83bc8f623fbc45092553c77c6404d7c6e0d00d537451b77f42b3091ce2feb26b348224632b505cc1ec05a409c84b806bffa20c2d632ee85a2c4627617fe4d6fb475198c80f18258d8a204b807852d7e3559831ec11184b47d83c431bd4dc5cf548c621f299cb554ebbf36863b9e87d4f43e2457828541c15948a03288199cbeaec00885e4380d990107fe9c59030b1d9c8d5901ccc4ffa18bfd9a0cb0876e308d1a5540aac12ce66e31d741e7a8cdf07840e6f731e53fba72a5ccd5763c82b7102018d28448f4ad823dc91a6dd376b30fe3196283560fa02920f570107fd3ed9cd641d5aa55949cad2ff97496732846d63cbde553b1c8813f83c15237fab043b34f8b0d14f1e17ae4ca039fbe2ca977251fe2e7f8f216bc11ba723dca396086b17cad422308f01c2d01aff8bef6b26fb9aeccb3a08f35ff362ad7e622da09b3fcc215ecd024b0783 (by decide +kernel))
              (.v 600
                (.leaf 0x2693edd239044c4ae0c1a45d76d9bb41642a342d610ef2c6817ecfbcdb3b05665f7c551248a41130311f305441ab6003700083ff8dff84d13804bf516b4193ffa06763e4a2d8f4dfc0b073c59c549f7496bd315d0eff81cf23b7a7fe732b507b897dbc752fe51d0e8340f7706c95791da1244522c0291eb201afff0b301793bbd463b0b59fadffca95beb1a66a8d6ee058b91c811c80f16227a102c34fb06c75805f0bf08d372944e2331265f508645437a112f4d0e2b77f620cb8d78f22df4389c121e8864460ac8148f182c20cdb0107ff20d88aa79dc2e958a2ce6cffd216e39ff0b4a87570515c1040a640e1f4da03508d6eb67d66c29b15a8080173991213c38960f98cfb4cb519e1d9945b96c393010c08704a6eddc3c405a4bc21287e4480263a64039ff9ca63ab9c7691d363653543fe9a2fbea3becb1c1cc1946d25028e03c2f21eff6504d32d5e52e30f78085af6cf50c40831e3d90669c49df0b991de864d861c715f3b68d5c84139616db623c0c4212872425c035ffb44e6f8ea757ce963c52f33ff0b6fd9d1f8c6f9fac2176b11028003c3 (by decide +kernel))
                (.h 240
                  (.leaf 0x1bbe4f6cf72da7a37b2a1f0137f35e006bf654f363eee6ff4cf43f9271cded6f01c878b66452b62392a9650e443229056c07479017b6024ffdbafa8360e2410548ed0c8ffdc09db4432b5e5deb04b5c887113e25b290646fba5da898b36f6e2cb2b5394ae1c8bf013fb26680a3b41c64c0b21fef29c4f43b6f9e4c2d10c8a4122036407476c0f105ed808bff5c3fdb2f37cf35523d3e7bff62db8ba4c4d2f64ec12d706d029a02d3 (by decide +kernel))
                  (.leaf 0x6cb26fda275cdff0fda8f0f70d78f0b724f18c7788cf03f841b197e38c66e2b615a887b5f7042f8964620b9018206a3e6088834a09681c80051ffd12e8c961cbc7da89fa5adffd6a196d7e2705e1060493bc4c85f9843c4fa10d9d323cedbbeb2bac733e6ba2bd19949c915006164174d9f606f4825f4ed543daf9801644923105c80b10311f3040419d048ec0abff9e7d6bc0394841514149fbffa77b3a823adeeb40c092769902a3012ed4513e94bc573eff45a8b6ea78dae92b1d773ecfd588488d2bf3ebd41ae61a45f5a466d43f79a116c4b23105680e90331f304841a504740dc0028fff0b77e2cee3d2bd44ed1f6fff285d0e25637696b702b1d7440a78054eb4c2a047760d21493672a4ac80bb3c8bca0472241aa36c174cf25448f075a25f68eef2ac8254c279deafa298924620b18168f581f20ca82076051ffabff0706dc7465a8eda31dffb21da7e1906df1efe0683a58814f80b546580c39e23b6e31b4ad117db5120f014303fe5512104fa6249238550921f706fd8ab29f72f61126fd6fc531248a413204240bc7cc13106940fd033000abff935ee673b8667951f742cbffa04f5c9824da116ac113737102b7021f (by decide +kernel)))))
            (.v 480
              (.leaf 0x1d962fb4b8f8b44428e92eeccc5174447e5d049f70fcc401fd914af960354abab64cfd6f719125507c60e6c0361c8f982f2032378030821a08a00137ff4cbe75b570672aa3228517ff776692bd41b9c5e181aaea8beb8d484b8e8debb91a1f79f4e746692af2369bfe5191c3578ee0a71ffe479893aee659d95c3f8088126c0d3640c150dc7cc18901d1bd03f009bf024ffe87fefa66df881d448d060ffeed2d3b2c83705b170225d6165dc33fefae48ebc5868b611daa97ed8eae17797f94f59e7deddd3e7b86bdf28622dc2d8255b6ffdd322b9543e4090d47cc183501cfff38f033acbbcc3cb0919fe1ffda89b0a0056cb01860453a28813980b5029d00e3d1852ac5a5b0587d98880dc9d4205c4596b26d065d98134d0a32f4be3575b93899ed1d140c13c4722305a40cc7ac17106cd800f40020ffe6eb034e63bcc4cb0d89f4dffb1a5b493956c1b3e605739c4813e0079501c75c285cdbc8ddecee410399940d84f5e4ad9f3842134e2a0ee58089fb401fb73420a8261173a07e1c235fc6b61d51d034331eb06240446cd801040022fff74f0c53b3b9eaeb0d19e61ffe66fb5ec3c6bee21607a3974d7f4f6d1c692524562590feedea0a273b09758f38b44c775e0d7a805fac40b68610198604b2b506ff7abf946a1b8824260cc8178f18336a045ffd29635ebf76a96d6247385bff7f077ed188d51226c12b7171029302d3057303ff (by decide +kernel))
              (.v 240
                (.leaf 0x25163b5ed1562a68f04f37cf4bb84ebc81ee249041bf8f78525bb2fa68d4c8566555b74b1895c73572478621e8fd82c203e38a09a82480049ffabeef1f7dc81efa8f6a385ffbef5956d3b709a406068bbb4faee29921b3017b7cd65f9873bea4ba7ceff0cc070f32a6bc50a94e8b1658c0d7fa7cea6314badb21e580943b1fb05440546f412d04500093ffc13dc7a2b9127750ed495bffcd2f2f767ee08194c07277bdbbf04cd75c5a9c50f7a21f0e4762ec7f99b79d57f6603cf7e22c4d58f281910bfde6fe762d4bad71d640044371fb05241b504940fc0024ffefa787cfee377a543b51fcfff263cf26eeb7a918301c9db240a0804bb924597be2684e9b56b68c733bccec866d7c92a24a1612abfb56e4a37bb81c991aac8aa5e562d0b6ea31a9505c391f3058403c6d411504100093ff8c5ebb9b38810b51a74433ffa327463fe0dd510ac0d175750296025b07e3025a (by decide +kernel))
                (.leaf 0x30a1d60136028f8ef9cf8f08069bfecb5e0ce076f7ee71c635055b0cd43aa0c85d746b5a189147fe1987a3f609c80c8de829a08e00127fed8b917dd739acaa46e97c7ff0ec627706dc8c143820cf17ba113e13bbc381a51858da9665dfb47fe5c40b54b7eb11b3cf251c7c898f4d6eb4fa5e170fa74d1ade8d85abd182a1c8fd82320d6828a07e00137ff68f95a8e736fbea25e9a87ff7dfe3db765c597758122f15b8a3623e76c22430b1b7ec99e571dc67ca38af7dc09bcb5c3cb7b9daeef0157542db652377943a28d5f371f3600c150e47ec13106d4135041000a3ffae9d6be23948b7512f4a3bffbb2f2de904e0b7dfc0907795029d01e30555016a (by decide +kernel)))))
          (.v 240
            (.h 240
              (.h 120
                (.leaf 0x316639d030ea939acd1e7644ccdb6dbe37d4f09ac1540dbe0482c7491db97b31134ae417aca51a58bb23ddf1ee8874dc210e47cc1a10271c360038412c0024ffed7ff4d7adf5655436d078fff37ad0b387b7750070189dab7ba2f8765c342b0600f1b88cefb9963f753c37ea74657739f1aa0cd9cf6804d54665b785c911850af1cdbf1ae8864c8130dc7cc1990211c36004900083ffd98c08c58ef470ac1b68167ff95ce9d52b1b83b1380c6ebba056201e5fdd995a08fa9fbf9a08d932d0fc71f9bcb5b93231f61d40338caec77cf9e2732727c482a34a0422a05d637a96260f4ba80221a8f5835204237808681d209181be51ffde1619a9b7739a561833d13ffa613583c98dac4b5c0b474ad02d9025b (by decide +kernel))
                (.leaf 0x57724c711737dd263b4df21b5da24fcd28d2130688c1b8dd3bb463a869b8e5aceda74952c9d91eed8d7bcca9c198763e601a35205a39a08602020a181fe51ffd48fa4755c15faa87ea1ddffe3eb96d592706a1fe036bc0ec5dc837cbf0624a5343f69f78a6bb21a5435be77f80ab90559f3aa3b4b8ae839daca122593b23ddf1ef89852c2b0ec7cc1a10291cc03e410403c413b03bcabffa5df9753b7fb5b50fd428bffc47738b428df4670c06e774d02bf00f2bb2130eb12e7cdeb33e33fb3c48aa464c8cc3c44bb21a9cb89a083f51902c5a7597fd291b0329d7b1307a755c190e47ac0546c40a471011903d010104ec0ff2afff9130067abbdb35b082a075ffee4b9ec9046f4cd86045bb62dd90904db181253b098524cf80ff4071064cd6c8eb787764d9a36b1601ca38449598651522db69621a4e164d8cb90261b8f580d8d88148e281ca09981fe51fff31e0e49f7772cf60fb3f7bffdfa744dfc2dd9023c087765102bf00f305ac01ff (by decide +kernel)))
              (.h 240
                (.leaf 0x10d4140ab95d45f6dea9c8b7409db5e3e0f4dd3d714a1537988f7f95d13b281c086da304d87da96c6ac96fff51f3abe260463f5dc190cc7501190490119056c11f28fff0479ce60e2bd0d471515efff64ec4c9cdb92123703f9e467d2bd3f35b232529976f5b02f640e051bf8928685792175b0d7a1fe21417160e976633e5db245ae046bfca2de715bb25bc3ddd6ae60c150d47501390450131056c12f2affe4ffb8b96e1b0c5460d118fff042c51e2fb91514f02c9e6667a4e8abe34de02ab6884b02636de232aab7db5e6522e4ebf6abce341a0f4ce7cab7e4b0882c2f5dc3c5ae36e0b43b1eb01f1b902f1cc04a4104048414b045cabff8b5f8532380845518341ebffb91729644ee175fec0b277f502ca01e205ce025b (by decide +kernel))
                (.leaf 0x21041a957958cc613a9ef1d6aaed338c08047aa524344f7a4c566b6cbfeb273c5cb91e33f434b735c772a06f268c3b0ec76c0a105041340524173053ca3ff6d3d787639470f523148bbff608fb779db4b77d5c7bbe3ed2590abdd22d02a9d41e9c268b8201b9d19c28ea7134d5ac16146d7fdc338e0657b57b041eb26a57e7432d42c70661c8ee025209a02620b5827e49ffd9fed9f69c90cba897a4d5ffd42ff3e1c19f55fae229f0966a6357030ebd1c957f91a5c523c5aaa58a27550e2f8b5419115daaeb567e05f03d22ac553f37dae324ba9f584cd6f11799b819a09c371d4050411c050416304fca3ffae9e6d9038b30f512f46dbffd28b0482bae67491c0897b4102d601e30593016a (by decide +kernel))))
            (.h 240
              (.leaf 0x25756c42efc6548b0b63406d055f75d4b992ad2be461490816e8f6f45040a64abdec6b5819926056258864060a88148e682ca0a1810e4dffbd9ddaf31d2465a952a759ff9a83ef3b49a09422e53deaa6b8d9a7d56eb6ecf6d58b727be27d9300a20ee4bf46b5c7392b87bff8f0c939e1bbd95d8c62773dded970218824060b88158e6829a0a200127feccfa499272ed1ea54a9187ff1ede21426dc9b7f3829af12a051a0787544c5ab050fa3898d87bc2ec520916d24a7b333da0cae978fcdc11938d3aaf5e832aa94b418431047ec19102f1cd04d414c0020ffeb8f7c330e3f005455520afff1e5c649c8b8e97b70299e4b6ceaff879d153daed5cdfb9eb9cd5481fe8c52722315f7e1521e29fb95fd1be7dbfca914af97e717102c603c94918761e8fd833205a39807082480708286077947ff507d62b9711106a2aa8a87ff89ee4ca851c3b3d3814cf062059a03c71772d1bfad052fa9364693ccc9ac6211d22a848363ef61ee72f9ac66d060ed6a95f9cfafee322489f044e5100b43d1fb062409c71411c02e413302fca3ff48deec333865d7520f42e3ff7e07353520dfcb9ac0e5769902b101e2082503c3 (by decide +kernel))
              (.h 240
                (.leaf 0x59cd2b86f831ea7f8e473851f730c4c2329c4eaebc04ed799bad6458ce9f9868bc66250a4e6c03e1b8ea830a0b600117ff78f45328764582a306afa7ff456e676626d78dcb8b8801dc7d6e301b60dacc8a02618ff876fd6635c6c5aec9b0a1afb4766cc311876e8c537cc39d454be03c331d505f415c0022ffedeeaab3aeb6fa5460d560ffe5f3db1a7ed771fb7172fd1a048603c5430d03a46d46c9f62b77b2a6adbef382915c2346a425c6b1d910ceef021afb68e53b2e79357afc06254a8f7d03a1a8ea82e805882c6073947ff66b685c475119aa432a3a7ff2caf07ce96b06b8b91c7d450289025bd247d3240cfc7925331102de259fae222cd9806546859a63729b4600955c97c1276bf2869c70de30ed577ca81d0dc75415d058c0ff24ffe6a70d6bee801b5492535cffde13efc678d255377258f783f7c8690b45e9a452bbad67dbccfe682f5531fc9bc7094b3df2a6a2ffca1971a01084a242def844da3d75fc1c129f5a074351d403c41440404163043ca3ff667d776eb9475152a747a3ff9dd303b15ae69bcbc14a79cd02b103c305480693 (by decide +kernel))
                (.leaf 0x4590afc38f1018a7a8aeea5c9f9b596324dfc45551e35604ab7721690305beef5ce62d2a757a87a1d8ee83280648306087937ff64b309d376f9bea4aeb277ff36add95f36fa15ab930815d8f2d8ef159742b14e0c634c58b818287e2be1ed89ebd94c16654496c5beba05398c5b15ad261043d1dd06100e9060c11f24fff36e940a2ec3add47855a2fff025c5ac10dcc157721100da04a6038726737cb6a80a5c655e4166d36f515e7e64f64d47120e74b0b807fb4095f6643f198972c5a8e2187a3ba0ba02120c1825e49ffd40d8f5fdd4f0da926a919ffc9f7a1a345b4329ee4b1fbc64f34f5a0f3355e97fb316a0fb99988b6fafd200fd958c60d36d7d790b5636f4e93a21bbe11321b196ea1e87a3b808882a809482f609f927fef7389dc673e7d6a54e9907fec90f0aaef6b082ab9497d0d028203c304f50693 (by decide +kernel))))))
        (.h 1440
          (.v 480
            (.h 480
              (.h 240
                (.leaf 0xa672a8ab799a78dbc8e122ccf507138bb7a75a4d36436325c879eb040382c1320f6655f45110479011105b013901d193055c93ffc1dadfa53ac145520b53ebffbc26ffe89b78a34dc8a4090cfcbe5cf73e831205ad4c1d04878a7fcfcc46b1e769ce184a7a4dad5afbdffc32676a1eb3ef1546dcace8a2208ed814209c82a80ac80e8c582ce49ffc90dc8531d2f9fa8f8a899ffc7e7893535ba1bf6e3560466d75a92d4e5a37bec53c03243090a54c2b20c807cad9792388aa95ba822b0468143dab011895b539b1343f1dc04e414c052404460c15724ffe25f098b6e829c547c53aaffe073d31154d98ccd71acfee2050203c55fd0bfdeab31c517457525ece017a175225d7e9a2a28226774c2b84a378fe957336467abe43070cd98e47d408e1e8ed81a20ac82680b08078c182ca021147ff7a79a35a735086a3f697c7ff79eebf4cd6c334fb90d7e9102b901e308170567 (by decide +kernel))
                (.leaf 0x1b8dc63b80f15e0d2cd73c83d26c9af11993e9e5a601f0578a09de674602da814e444478ecef1bd40671e2699295a068563360b680744dffe84cdd6e5db063a8fcaca1ffe81f4d3a75c80e0ee4361217b2b90326ac154c0cfb1aa2844e9c386b660f45332e4a4485b7f46fe7c7dc33444978b71f9ddef4ee9c1e771f384d0b801c2919b05d407228fff1b698ca8ec18c5483d58afff209adb5fee26ded7229070a0512043feb860452923dce2d084f19318b4134ca96a34b905852f68fe0ce8d3f1136a05c593d7c6c7715e7c5510476c0d1054415405a409464c03c5d409a26fff016c7172ea82bd48654bcfff0f7b58428e0a4df722f0503c0b93c4f2ddfc317eeeb4b0ef1e698f1b280242bfa8902f163db5f10089b0f3fa13c01d15ac14c411db03c4161051002c5e409464c0645f40ba24fff636d9712e9db55448d4e8fff739b4eeaee0bd8d7125073316646c0b70a30202a879a581572c23fed109aad43407c914935f1d4a02b70ad50d2ee73145e8e69d589e1f8ed81d20b082780b880f8c58058bb927ffab37fd5e7440eea246a217ffb0ce13a256ec75eb89281e9029d01e20559015708190387 (by decide +kernel)))
              (.leaf 0xe674002f757fe9221338c41870b10b13059586898bcfd5dbcda9bb90441259c3b787640d9b2c1a596d92aec1386632a0890e7fe00f6eeb9ce355455160ebff452f44778dd9a76ca023046b1fffb21d1bda3dd70f9a435dd81f2eaaf270b0950969a26578a966fcac0458d3ca58bffbaa06072d63b60686ceaf364b5f3605b482e158c78f7fec570ebe778225ea7fab717ff004c3131c759596b9ac88a9029603c28d360da08046c45f1849591f963f6fe1b3af0b7e652e7c46f5ce476a83a91e682170f7fdda3f7a02390e0cc094331ab01917d02888bffd718a57abbf3a951fb5e5bffd9fe44d88ba2fb1dc86c3e8e01ca1f273715706e31a4ea528c1feefe337386f366a621b4ca5f78b35c422919e3f3bb5e2dc39fe6c9b626ab1e84036188d18128c681b441ffbd9cbdbf9dc256a941acc5ffc7d72b02e1cfaaa6e3c61d96d617223b00bb20cd0e4119b94f29021704676a7a032431ba5f2555a3975cca2e45d50ca401ffdeef51ecc6ab72f4055ae505c2f1a301b17d02c89bffbbf996b63b748f51d55a4bffc24670063b9990cdc6cc342f64fa423f6eb99e0354ca35dbe85b0733caf540725c752a38a3b16208c686dd628d37eb166d576c71ea3ba2dd85aac69fc0785633604230a069127ff6af4fdb575ef12a3aaac87ff7edd266d772390cb8d68549029b02d3055a025a080305a30a9403c2 (by decide +kernel)))
            (.h 480
              (.leaf 0x12699f5ce1a94b7bcf389ebe92693062b936b3b1428cc235dd2b39c7543514d95a2bb9febab0e2ccf6c21026168d1829e41ff9ebf9bca718ecd0c05810ffe58f927196e87e8772d30dab985c45dbc41ca67852e63fb7e5212d9033ab855e94775596f405568a7b1f3f993538033fbe6f48107c9d6d527ad000885a3460af917ff7c31f556778e3ea49eb817ff770cf51ed72e82fb92b856d027102d38a1ea0920e541055dc3dff0c7d7f94b37e5ab6a675f61ff5493ed7b9fc4a91330c13c411dc01e40746700f102119304bc93ffbf787e2f3c0765524d5e33ffb2ee8dfecb92d14dc96424cec4744614e74b4a4764b60d544e5efaf4bc493da79fcb2e65c1ad4e05f035cde25a8fa9e8a2208f201820163180888108c9827e4dffe29caaae9dcb2fa90fad51ffdddf5ae4a5c4e8fee4720d7409a4096e48d975db7cb3c6414cd8e536fd1ffbd102dd81cc493ddcd2362bee091e4f0c68d57975e15c431e505f0131023193055c8bffc299d7ccbb50415183598bffbc8ec1038b8725b5c5a41e6d53f7c3b77c6c37af36d28b6342a6d88a4b0c1f0d82a1dcbcb458db91bc7e18714adaab8288823ca0be02420363160a3917ff7bf4c2a9760b22a306ae27ff68bde6b546f6c89b8b4822d024f01e204be025b09b803c2 (by decide +kernel))
              (.leaf 0x86960d90487f07ecd9258746c3bd89b54b8963df911f6bbc9fd4d914b76d1c2a87a3660422ee29ffbffd2261cc75664a6eed7ff981bdb4f1cac28d8954a6af2c71c848cdbbbd1a6a101a8758e8a6cf3766c388174a23aa0b296cfcc0557954bf65162787a3660322de31ffdb192d2c77d105094dc8cffefe7a48c138674fb12a9189021b03c2cd2d8ec6606b226bd7b9e18253e5c711dda03f0ecbb310cca2e6dada672879d862b8745ad4ad4b7905c29185036873ff7cb49e0eed9f2a229b5b9ffcb1f5286170a7cf646b1eaa046e09673f2ef03e015f9506b64d31bb9b055a62e9ed6335eb7f9d9975b95b7d847c2ee5cc7b7f3394d62d6e175388a1c8d980c8bb8e7fe19f0ebe5d3cc343b3678bff262f757fadc3626c61633673c16e0e3106ec6a5a254b3afb8db87eec025ee74c967a2dc5d00401b6c8ca9fcf1e4cda9db715064cf192300621a8d582be3dffbe7d171c74145d0be59a8ffdf3ff3f43367ff8b17d8a8da5967546a5ac2cd762e71b796c8645dd6747f394a8dce1d3f051718abc539a8584e0f7a3f85e6fbfb1864b00bc351ab00f17720ffdaffaa8db8ec2685f6c237ff729c3956c75745bb97c88b5026003c304d604b207490782 (by decide +kernel))))
          (.h 1920
            (.h 960
              (.leaf 0x3bb32cbde4b6da337e86a2ba933f94c7707b1613dae555c69e036148ba821429fa3c0b98000e54f811bffb92c37710eead36ca027356d5b70f2f13a5c466254b0cbcaea8c8a7d140fc26ad5330cc3118504c853ff0ef0a04e71e6454f0387ffbe9893085dc7b4d89e4f60c1029b5b430a2cab47a154d499cce6d11f8166213dc950e948821a8c680b8a481a231ffbdf4d2fddb712654ef9d7ffbcb904a2dda3c0d89cceaa80e801e1e5b0e59998207bef724f9be58ebf5878f0805fbba093c2b4f18b1aad6d243f0d463413a18ffb5fcc44ce9a8933e5772bffad1cf0efeeae2d2c66a676407840f0816601e0eeccb5b5e30c5fa0d1bd872c8ec88bee6850dc78e4b360be99646ae036158be81f429ff73f2ffa1decce67eaf727ff42d9f1519d56f858d6ccb6fdfa34af57e011e9864329aff2c9191def831102cc68c28d76d0d6c06c2917d03a853febcf5200ba2daccfe5d88ffe2bb6273339e8aeb1b0960d01cf03c292c887a75b40cd5125e6ed77c5e1e40bf658a9cabf86181d8419c2e4504426167162eb587e1b8ca826431ffa17982b2779b85153dafaffe24f774e4397aa9b27b92ed0214078305f20782 (by decide +kernel))
              (.leaf 0x3b40d4032405452c13503c830000fff4766bfd8eddced524d5a6e5b001d209d80689e8224140007ffb973863576d0f6a53eb4060a06202120362a603a2aa08d060178ca21ffea5db0149d4463a950a98500ea03c29194bbda2a87d65ded1424901e0f8aa80789881922008d31ce7ffae76d9cb750d9ea8b29f5404a812cc0c74258fd3a85965fa25fe679f3255e8cb1a940ed0241d15d03e84012be3b2ffeebf3cd7ce6ae3d5265236f265802976df30e654b4fda71a3a1d7d4877f03a148b6825204c8a0262c395ffda1f15581c7bd4aa4da21dd4ab694bad1291ba4ec7b64aea8f2e2aa5a043c4210bc5d40645240d914ffcdb2b7abbd759204c159ffe8af8e691c330faa12a0d101a40387031b096304760782 (by decide +kernel)))
            (.h 960
              (.leaf 0x12604e81140c0007ff39ea0c1747279956bce9cb03340b2060003ffc3b28264efb66a1c8b885009804b28b03340da060003ffcc31c9e8f05b4a181b98dd206581ea079040001ffe09ba20d759b9d0c1dafe805281e100ae83c1fd81ea069030001ffda9c483a74fbcd0c9da82c1b00122091822a071050001ffd29f1dd37232250cbd8c2805e01e16482160928222050850001ffea5c045d9e29bcaa69aee500b70783024b0782 (by decide +kernel))
              (.leaf 0x99f1a7400681e0a5dc445001a0782003a0783ffc97b6fae56444b361d0e602680a40c0007ff7cc402f789ef9968c01d009303c29a041020001ffedb0e495e2e826846fba768164080007ff8ad494d76e769a3abd1d008605a3012c092702540782 (by decide +kernel))))))
      (.h 2160
        (.h 1200
          (.h 480
            (.v 480
              (.leaf 0x233c68d3eb0989b7693353af1cf08abb641cd0f9a3054bd0e7a78337f27918f8c6e2d8899c0073174ac84017905501f1056bc083fef79eb1ccb8850752fb40ebfea283b56832cc474bc17f6d4dc38cb44acada2d16d7f5dd199a8e96e3d92a6af2bbcb07284b90b1053e03c91636bd288a3e4ac050907d8c62d95d0802a209203a208d78127fdaf3f2f1a6fed86a5ee7aa7fcb827d993798634bb82fed54a051607853b9a09d3e2da647c6c699c9737e802724aad7c0af9ebdfa06e0b49e53f2a469f662bed6350f9edd8abb66ae1cc9e4ab341e4612c5046c1a9034c0e107a40f2f02affe6f70e4cfbb9291b18b9c2dffbd73c1d8b61bd8545c9d968a902d902d3 (by decide +kernel))
              (.leaf 0x23be6847a778bdcdf473bc0071b3c00647d7326c0e40f63aea3737d7859caaecc21683cf0fc9de2806c4528e068c1d407041a2f024ffed7ed3bcee9f5254a4d3e8ffe55cd5c35036ae93b066dc8d60713bf05836e2ceda69df5754d9fea4e28c853ff4ee30ce12fc031bb1e03313ca48401c407641a2f01effe2cef7edae8ad454895384ffd818d7925ab6667f704a1ca964b2c882676ca727f9a002042f5a4a3050de04617175032a3931e1b2d1cdcb2b14469b5c02525626f9847533104e2594d0803480dc82f5e04dffbefe55739cdaeba90fa54dffa041c43ae869946b6093b80c814781e102638169c3e884722c7fe25ab756f74060bb8582ed46113c0cae2059ab98a7e072c4f2e5b0ba2b9510802420ce03d20c578117fef6ba166c72fd2aa44a9247fe990f022e55a8b8dd8252e13b5e780e77145013edec88187f7734d7321136478acb052de649e440656f44097474dd3d5c7db5157cc63ecab84314caa8400f105f01c1054bc09bff6bdde10338ff455221459bff2857b0751accdd46c1296e05029903c204f702d3 (by decide +kernel)))
            (.h 480
              (.v 360
                (.leaf 0x2217a0ab87aa3d7ee308783a67f5a952ede4cc448e079d0c44109c9a9ed7d29d4407fbc2d7a1d39d100ad45d03437219064c1c404d40b3b026ffe827459c6e5e4cd479d26effe517d6b7e8b68c7570439cd362999c0f3b4657852eafa7771da2ee522e288eb2da2bc93c8e4dbd26953953ae25701524bf3537fcc685c16308130e4884173070c8093ff4b5e499938c493528143c3ff387f7af2b2d577bac14a70fd027a0387c969448009c6a0b4071f7156c8eac0a6cadfb5ea53b589e4796388c8559dce0f83b22aba74f3692bc988117cac8401b104ec121027211058c1a403cd80a3fec53ed12f38749353633fdbfe856fa19e44cf8e87c1a46e2902b803c2 (by decide +kernel))
                (.leaf 0x10e9f164e2c7a9d2587c31f7e040af8f63dd82fd1fec5088148964fc0d101920f600a8fc83b60c99001676045ffc10d12725d92a5a9c0a9a9ffb2538da2e471af3be0ff3af4c0a194ba39b80a76007f6e95dff0423960e809732c2140b96e2f8aa514200ac836606881990883860dd90107fe52f6e31d74db46a64a9ca7fe17a65feff9c0e6c382f2eacb55b174250a9a015e1041f0bb6dfd734302d79f04db0e7b113b5edca617c55296054813106f006c8041b3064c8093ff70fbdcd4ba2efd52b54d33ff4ddf4b67b8dc7cb8c175736d9b77a52735ad53a80581ce9281b2a26681c7417317c7d156c39ec6914879b747116ca8840171062c0c9023209064c1a4038d80a3ff9f5d0113b9853f521b498bff893b6a2bfad7e7bcc13871f50268021f04c104b2070705a3 (by decide +kernel)))
              (.v 300
                (.leaf 0xd2456f9e8ac136bbd82e947f4daa07e6e996c7e4b067fbe74ecb34c63fc2391401f59cf88c6356a87a21914834603e3c80b9b0117ff71f88f2773e286a2ca9c87ff6f9662025dc07403817aeda39f731dc074a1b9534480ca1eca20c12c0a0a221dc7b0a9f70d0b8161888b8f8fc87ab994cff61d23d2d0610445229062c08479017d042ec09bffb41cfc9ab9889b51654b53ffb3eb414648ddecaac0bc75b5029101c3f03b40f508ef78b4eed5bec56b7aab8cc510257d1ea75e74437069da40c2f52a243fd60ebb6efb7f0e0506d84a1f914832601e3b80b281d7604dffb19e8eec5cbae3a8efa4e5ffadb9a6ecee6e0e76606b3a50814c80b56ef904d1f1ac0a9b5eaf170241e57dcf9d4ebe24faaeb65c161974491aaf5517ff20cac15b1c4e0ba7a4d43910c8a417b01d1e405cd8093ffc8bdc585b91237518b47d3ffc82357da6edaab30c0eb73e10283012f (by decide +kernel))
                (.leaf 0x163ca72f44bfcd5dc59edc7e42a41c4a1fcadef61a21c07c43266068c1f40312090211f306f012d04cec08bffb2b8c1b93be0dd52315c73ff58dfa1bfdb4fd31dc95bdf6e369b2e8aaece6c724d2815b72a45753ffccd46a9bd698c27773bf5beb18d220deba0fde03e1d90c83b60e6029a095d8127fed0744b5e76497ea5faa8f7febb9e0b2db9cc7cc382faf17a04a40967a794dc0016295ae8a9145dc32f565e1274244abd5b293f000d7f12586af22f35b571f69416c9204251048841bb0151dc058d808bff963b90ea3a5a3552354fb3ff90ff24572ce20902c12c76e5026902d3 (by decide +kernel)))))
          (.h 480
            (.v 480
              (.h 240
                (.leaf 0x8899e65086632c293ae762d1aa60935d1241d9db1396ebf5e56db58571f69436ec2b04b11c8a41c302d1ec061414bb022ffe89ea9fa4eb724548e54f2ffe967c07304b9aea3704b5e706450cf05e508ef5ca7ae53e92f1502f8834d296e185552ecbfa5e3ef76311301f59c781249a878a624914835605e3d6050832a09e81780051ffc94de0221d2037a923a775ffcc278c1a0d71de9be098bbf481458177f8e2a3ae56580c086c5a9140e431ce1d682df8a47ac99e39e0d914be18c58d4a28665466476a42e8964620c581a8f981d20d28277604dffdcfe33be9cefe0a8a3a711ffe03790851b713dbae052bc26d4d2232190f7f20ac8b3c6baee5b902c98520b84dc17445fc81124037fdd1cba31470cca8cc8d534531248c418b02d1eb03241936002b0009bffb55ce6cc3995b351454c03ffb93b34aa72dfbb60c0a576d1028f01e2052b01c7 (by decide +kernel))
                (.leaf 0x22aa0ab86a40615357cd6f1ba384f7ea7dec22686f625c24b9475c4b9df7328f146853f2b1727563400f8723e6054834a0ba82080049ffc7acf643dda204a94fab39ff9c3bccf85da93432e549f0568e2933b96a0c474156d28c74742c39a9c56f51ee25e3771cd6e085f0243b01f8ac47651b07b6ac61987a3f60848098da82ca08e00127ff03b61d49754952a42aa4f7fe585fb7a58682ad9b8f17b4dbc2524d7f8ffb038492a6b08d3ae956672b4ba16f5f93e72a627c1cb1fce805cbf84874006e976e9a35ff5ad24170e47ec0f106b415503f0009bff797b8ba7ba5e7d5215504bff8a1b079b26e5f823c0f279cd029801e2052e03c3 (by decide +kernel)))
              (.h 240
                (.leaf 0x735d24f809e68836ae1a33bada596fc6595165a6cbd9d5b9ae11b649c6febd80f56e8ca0473e81d0f48440bc7ec06c75015d05b4074002affdccfd19438ba7283c2c367feeb9e51bed6dbdaab8ee7fa1ebc30de1c8eac29412876ca20c8afcd452e35b0bdb235ec9f7995903f7b891018fc0261c9088158fd8038e6029a0a9d8127ff6af070e8784fdaa346c057fed02eb29e36c3cedb8c37e950250016ad070f65a4598a03cf7bc6d50fecd3565d3595ddc165f5d7d8b970433b8c8bbba77c7621287e4320463d60423b80b682ca03e00137ffa1f194e377b846a386ba77ff454eee1616b5517b8ff7d69f0d271ae26197eeeb5928b2bafc8aeb82402aae519c09ed7ac59eaded8124f96f51b87a219108078ed8138f202fa0add8117ff58f33e4176d866a46eb0f7feb8df6bc38695d86b92c7b91025402d304dc0493 (by decide +kernel))
                (.leaf 0x1b062bcce1c65251f0dcc21fbe70c7bdfdcfbaa271b79f982cea0b830044351fb02d1e4061418bb01effd78f197ab97612842ec9e7fedd9da2688705da1b8f88249addda45d2689c525ce2447e179bd09ceff1207d78190cdd7fd46c21487e4220623f604e3b80ba82f76041ffaa3f02cd721a2d085d8b8ffd7e9bf7054de195971f501b2042e03c5471ac66bac5fbbe4515544be9625684e6f64f2d44736e9bb74be6adb105e16085bee6bbb843f9c35693ae0a8663d80ca82fa07600127ff3df1304b77f0aaa53ab947fea0ce7a7cc6d2c49b9527e71027503c3 (by decide +kernel))))
            (.h 240
              (.v 480
                (.leaf 0x7565736b31b50f7d76da10efbedea2912a48131a63bd42abb9afb58009eea22b1d5e7dbba0f43f1fb034406c6d418d04d0008bffb738d75dbbd72d523f5c4bff88d720cfbb70534dc96bfcec44ebd84c2be5b419251503f2a66b25fc1519edf12151137aa653155ef6361e80dfc4d10c80c1110271c506341440020ffeb76669faedbdbd46fd670ffdff3d0f390d9edd771a2febbe3af47e38a6123596855c6db9e9f6dc6db489c354f1887e769345523b18c879fd7a10c4120304040746f417d04d00083ffa85a14bb3b2d6151c15783ff71577bd12b59c8bdc693eec812300f17d74e7e1b20d868c67c296bde234c6cae32e91736553c3a7e55cc2c73b2098eaf7b1af6254b77cd89621901825204e38a0ba828601f937ff91755cc175b36aa3aea967ff522f2fb3d6a5c73b9057cd1027b01c3074704b3 (by decide +kernel))
                (.leaf 0x564226f706fa7e141e0911dd6b2d9341f957b387f26a9f9dc945d7cd7971de140e0a86a3c80ca80a8d28238003dffcb1c409574d7c506cdaaeffea159dd112e5d9c171a30b83899a1299a269392879518d38ecccaced4981eb5410229a1b3a3d559b55daf75ffd00a188f2031a0ce82080039ffc7fd10df740afd06cda26ffe7cba78472e3a97771a308a2045003c53f81b3d60629c5ca1192a7e2e3dc41e52007fa88c3e8dd383880356b15794250ec7d01a50674124001effcb0f94eb38fd528602c1c7fe9e6da8c7970527bb9788159021104b3 (by decide +kernel)))
              (.v 480
                (.leaf 0xa369a9861e252fe75eb866880015fa2c1d6e0efeabaaafde7d1ea0538585628bb70c36d14ff801c2b1c50151a50570007bffa89818cd3c3b3552a35f33ff7cfecac34384d785ca8c106d7c713d1fae865ece498fce74a3ea15c53d7b43a437d5de6fb788cfa37d56fdf09891a6b50a0b86639a0ca82c605b917ff3ab27c6c7743eea4b6b4b7fee45e0b3e36edffdb91e80a59f495e471ecf3743edb3866b816c47dee9f824481608e6b33e0c6bf8b434eafc2a88a4060988168e6831a0ae00117ff2e336e1076c11aa392b277fec63e7022b6d5439b8bd7fe1023800f2049b03c3 (by decide +kernel))
                (.leaf 0xd784942d133e29352bcf021586dab2af4023d0fc48c5fa6143d5cd39715da804138723d801a34a05237a0a200107ff3b6ab01dd97bf41c16ed3ffb4be313513a6ba85c6a444cc817b9aa6503c7fcfa14cd5a4284beb9e4793dcf895c8e5fa6143d5cd3971de1c180d86e3d80ce8108da82680041ffcbdb7c2d7596ed06fdb2affeb3994f356e7cfaf71ab0e42046403c5f9f74a9c28c3c77d0fda0cfed707b527ebe70b7dc977efd0c264f6ccfb8721e8fa00c8d68118da8288003dffdf1c8ca8748ec5074da72fff33d9a022ce6b92172070c131d3c76a008d3af70b78bdcd40e790fd21b18929cbc8e4e1ffd46bdfdd11c411fb02e408c6d407c6b4154001effe31f03b3b98d828482ca77ff4efd1e8057248dbb92d844d022502d304610493 (by decide +kernel))))))
        (.h 1200
          (.v 480
            (.h 600
              (.leaf 0x170bc33c865eb2753adea0648245ec3306d51506674ea949aaffa53c82ec84e3732f887101f0cc6f409464c10f1cffd91dc5d93ac7f684fad6b7fe8c1ffae4db1718588c454ad5d794cd008290a35618d6381654fffbdd5ff392ae3f8128c77b647c9d70c3463a261deeedf832178da00b2032316077907fea773acc1d0ef742ef66ebff925e333d83a6a91dcb243d4812601c36617d47c775044cb7f518618af9f9012e86e5da301ff0c741692a79fdbb448d35fea097a7fda786058523580648118c9823e45ffc73eb7837272850b958a2ffeecf94a1e8e8042373250c3204b405a79ad0986ba12ad6532df8c16db30089c9be3ed50d6417972c7ed8f28af87c378e1e3a074331cd0271b505cc0b720ffd9af2fdf39637e854ac777ff2bcceada07306b8b9508519f5e1c53cbe69940061ed7f76e81f8546c7007f002bfda28bc3bf5c25467cc69cc62ca9f2588561c8ea80e8d282f6077917ff4ff0d0347825caa54abba7ff143d65aef714ea4b94e82f9024c03c3049d03c2 (by decide +kernel))
              (.leaf 0x1c91b4647b5bf5482f8ba26e387dc7eddc65bbb7ed7f0f135e3e12e2c40b9beabb653e10761b8d5827e31ffa8bafbf5d03ee6412f2a7ff531c9e961c63ef5873499acaf4dbac2b0da58cb0adfe9a5a78b5beaefcccaf880b61966efba7de14660c096b487f33d572c63af0cc351a304dc6bff44fd0a7393ab4c82ddb4ffe807a8251b84ebcb0e7919d023701e288acdfce1acf018a082b70f16720cb8dcf2a3f5139296830537b3cada9776acbaff2b2762f2d18ea2c26104391ab055c73ff997286acef79ba154b89dffce2f72b626fd28d62951f5a048e0787ffee67c74f509f0c45e7d17f2d239158c0a73fc56c6f695fc8aa353d4b69d6b4c16ef042ba10c8fd1d9006c311a3049c73ff9871f50eeffe6a153b8f5ffc78791f8a6f0f67629b1ce3ef9e769ffd27bdb2ea18462daa45021d637f7a4900dcfdb4d844f0b8a5924d65aa230275ed6d08699ffc08c331ab051c73ff8a764108ebf28a154b61dffc24fcee9b6d91c5629718ea04900787413aec1468744dbbfbd09a67e98e7774d595b86278493d1767981240cf3f204c4b0cd8b571a78bdb71e8b760ac8022168cd824e41ff853b705875b1dd0deda72ffbad7fbf633645aeb16a8add026501e2073505a2 (by decide +kernel)))
            (.h 720
              (.leaf 0x5e36c9bd4d888f84bbe1497d6354f8c4d4d12d74fd04266d85890b2cdb61a7eaadfc3d0ec7341740016ffdbfe0764e735d336b75b3ffa17f2255cde2f92c7b63476e176e183353a6a086ad66c5be4d02f4b86ea1e89d00873b924fb26f311d9ded3eb7079535a1b87238a03631606b8e7fef5e311f9e0d5b43997093ff59ff7a5cedc0b2ec7522f77637beb1608cb7f4c7fd41f447ac2d52dc19dee60128914202e046eee820cc9e30f60783f440e86a38a0bd813e39ffb53a6e73769ec509c5b90ffe70b80cb0cec24d1722714aa046203c409120967ca1e3cb0caee5cda2f6c86fde3566f396b25dac9fedcdaf5cd67bc9369364f95b6d05c331c50570005bffbb71bb90f023ba0c1ba19ffcf47f627d6c81a7617917d38e6712a791624d4a6c1436530c4973cf1abed7ec201e759d8f06b304c4d0b8a6d1ec17022a00385e37a0a6000e7ff6e66b431dd3f3418371fbffca2e0ca89bae6dfdc5e4536811700f14146238e22ea04e471e38039b51b3b6c4e21eb720e4b541ddbaaa81d16f4d076ec8e965ec150bc6f4164001effecbd593bbb2d728426dc67ff911c3b8ed755ef1b91b88fd8512e9dbd6eadb3ac07a03096f1f6bd1666285aa60b32dde8ecc528e78e4b79c4e915a98aab3bd59603c2d1bd05ac07720ffe68e2582ba69428486d367ff6fec85a2e74648eb92d874d024c02d3048f052b090903c2 (by decide +kernel))
              (.leaf 0x44cf8f8c980c6b496cf938a97b1b6c57d24aeec442efb80f2e16dbf48d000e138c581be29ffa96d72575c31221d8463ffd12d98118e738d6c46e5a06ebacd7df9cec18c3873a577de275cfdf7983c438b1844269064b9dffdaabf7b2fcb3560a85a33607f8c7ff44c0fed78ca0990ec065ffe72eeb58b72ec2762392a5a041a04b793da4de00bdce932a060f5f2206a947ae4f476630baeb8da8a79c06363925d698657cf016a1ae9dc3a340e86234608f8e7ff0bd6f1c766699926be3dffe03f0ea3972228962592742048805a7edac7bc686e38e9ede4e6e113fc9fdfb9435f44222a284c4de2bcf9f0a663c563d9bc38aa1f8e68118c5819e35ffaf3355edddd62654efae7ff457c7b3a5c70d9d8a8494efffb485d87579c7fee1e95224735b5858d9b7fa5e3930257b78ee8e0504f3ac8ef7988a18d27e19aa04c2b19b03fc6bff497702fb9eb04ca9ddeaffe64bab942383ad1b14e9081023703c3047d03c2 (by decide +kernel))))
          (.h 1440
            (.h 480
              (.leaf 0x2fde7755b736d28365c727d8c20f8b27ecd6d99614b09a7fb4b321286633608b8801dec3d5ffcb265f68775f0056333358bcf2d2a32dc8d41e58dcc778db678f089c3ef8d798072d16d9f2ed0036178c981fe21ff07db05dd4ac897bc389ffe12e8a2dd750a8f630131a315e6ec30bd1c73ef05f65ffe4d95c2d380650ef2c42dc8d4f595aa9d08390d468c12712ffbd3630ebb0169117c245ffe0bea0a0f748e3d6201318b7be61b8bc949558fa7a415b5f27c032b13377925a47d982e71cf7eb9b09dc463e1886634608f8b7fdbdf4359c9c8c88c605affee47660b7b9cecab10196c901f5025a03ed03c305d504b2c409e02594e35fccfaecf69b5ce2d03bf6435fa27e9ef6697cbb742297c8704d0ec6ac15714ffb5796378ef92134077b73ff80bd792aee7fb7ec70658b651301546be729a25b5eab04ac986251a2a12293569dc496fc6fe1e4ccb4dea3b760450e46ac14716ffd83ae52eeccb332a97bd3ffb56ddcd1ae5be72c52e5347102e76eda122c2c121b9215a365f5ed9606d9fc6f2b564842ead30526faf9d0926723b1343b1b3057c63ff4cfb69db96dfccaa5d92ffebd38f4d8b8e50db14992e9020e03c3042e03c206380783 (by decide +kernel))
              (.leaf 0x274f58d24b32bcd2b57a5f8dd0f06429173041c30000ffeccefbfa6e8e0354c653def6ef3e59d298b618feb657542880f85a306087860001ffd17ec6f71ca5b5a98ea479010f03c2e5ce709bf2eaea927cbfbaaf0d72c9588310cc62c1370e03e9933bffc83df836b9113154254583dbbd31c3f74374da393e9e014f57b012d7ee1f86a3260222aa05d090254c5adffcfaf956e5c2eebaa50a01d015d05a302b40927a1c41b60e9d92650565ece49c277e33e32bc84a198c9823e200a9f1707ff59783d41dde498594a4e96d1f47dcfc84d763d96ce6ff7ad133f446a58b910ab60142587234601a2ae2007fb0bf7ff5758d6e19db29558dcce64f25a5de9f88f8268036299ab83f1d6a34d1958a596de644ef90d89a1d8d18038ab8a7fbedbbf45d677c900e02affe6233b5b63abc33b1bd997901cb03c20363078304cc0782 (by decide +kernel)))
            (.h 1440
              (.leaf 0x5681e603f830001ffdb38de9b78405d142dbcafd818a02d030001ffdc99f5007730fd0d05beed682360728104100007ff557287add292f434768da014c078402bc0f076a08a826606b840001ffbc7e7e1772e68515fd804ee81fa02229608a8154140007ffa8314b2e7803e2a932b6640304168c061c1e0b3010d00d15d01b15b039c28000fff58e61306ee303d51455e6e26444b47c728302c2116304540620c0003ffbbd9f4babb4e87534b57ab050939f90636697436300d8522e609280c41c0007ff5b36ffc274ef4aa6a2a1f4040c0f0bafb17fdeb2908f964edd03a158b9828a065080001ffea3df65edd1f07aa1aa6d1010603c303330acb041e0782 (by decide +kernel))
              (.leaf 0x5d58a5a003412c50962c0800d02ef500008000ffd6f4c3dbb722918bc23d007b038600d507839400020003ff31fff5ee49b64a0af9664c047040003ff9de74923bbea4ccddf62e5812e080007ff13f63cc7318f999ebb4d008703c2012e078301cc0782 (by decide +kernel)))))))
    (.h 1920
      (.h 960
        (.v 1920
          (.h 480
            (.v 960
              (.leaf 0x1bc7f7021b0fbe828e90cce689c19b410b421134b9018907ec0fca301e108d40cc96c0d493012107cbc083ff96b693cceb81aa11cb5d9ffb88f8d0fd5b87d3ee4fdfbf7fa002183282a3ff01bdff3d3b8196675c9f800188356df3f780f896548104841a04248605a4780a883d5e045ffc4fd1f1073f71508ed9baffd795d97406d798397282f9d2044a054f95c1a5e7fdae9315082cfb33913d88e6041862b8906e46275b707b88680c65a0e01c0e88a5480fc844a03249602a46807c8395e049ff84fd740f73a71d0c05920ffa61de5a7e6d48c1d72f6f65a04d805a58d1f6609103d6b5a99bf0d2f0b0b8c9016b6335cfa1d2835db2643d14cacc15908b822b01722c05841daf022ffe9bf934e38f74684e2c2b7ff01af9f98a687047b98679cddf4118516a4515bdb77688e2d94f037899dfe3662dfbe060f976bc920b22c9618312123042610e02f20e978127ff7cb0a83378325aa576ba37ff43d60cc251cc1305834eefea045e04b703877f1b80318c49a6920c4799d5a970bf6726f4103c9f9bae03173d761087f31d4612d307440c49b81e307f01a1070bc09bff4059dfffbb4bad543952fbfeea77300a94e0866bc24c739d025905a306ed09bb (by decide +kernel))
              (.v 270
                (.leaf 0x3b2d0c18bf2e8a402693fc5e5232bffd7f3dfa0c7e9aaa39de01244be33a1bb07885bf3030c8f50f0b0644325c03441faf020ffde9fb652e3e11315d76b3ffa9be8f5e53914f5dc5ac23ccf2e7efc367ba77f85ff5675443cd8c1688fe4bcc06c46a9b5d26b6cec32edc000f778322293d81e92a83e5e03dffdd186d19787175057dd44ffe8adabb722e283c1716b06aa045c03c56eb8566a96062d6412b79c52d2670ca540c20a1501f1d6e3efd4b4bf925826a77933b89ba7348e40443d25403e41faf020ffed3cc47e3bb516838ee287ff38dda4545703f7cb8ff81a5024d021f899381744dc61bb1e66c5b57aa462eab166f1e8a15c6131c04c4253023274066403c9940e49ac0b49141d2f020ffd89d0070bb7e6a856adc47fe415dfd8856ef2e2b9697f69022c03c2 (by decide +kernel))
                (.leaf 0x22df50467a7396b0732730962ea380dd858ff39ee2fed7373acd1a1e436cfd88c293050170ffd5c088d3a7de4d401f0ec9541caf01affab338ebbb86d919dc161ff9267ecf886cb34963ab1153a322bb77cc4754fe8b174cf2ed32f5a8ebc0ee842985c6307ef7105c079c56538cdf00247329b56da6821087a4ba0ed780d7fedec71db7813e9969bec9ffd02718863dd334dee6a21944093c0b4e6fbbadd144d6a7be2dcaeed774c912d755673a43b8244b2ce61d10aaf19def61aa470bb499803e2192e83e5e039ffb736770dd7faa63fef797ff445c971b6740fc8b917864da389b28e2e4f9110720227e8b317f37849a5341700029c1c831704b5d7e90f227a74e5be79ac88f03a2092e00e20f978107ff42ef3107397a98c2bc75ffe1273b2799cb7ba6e38614240928065e2059f709a3d65a157fe95a2d03b2426dc96f675e9d2e01a129d3ff92ef939b40201f39d04e2394181992683a5e03dff7cbcd309cca3a6566ebb7fe944d2a7867205a7b96882d9023603c206ee043b (by decide +kernel))))
            (.v 960
              (.v 480
                (.leaf 0xc144d6517f3604a54d90cfe6206248f70414c5329b06c409c8e417d080c0c48b01d102b20b05ac808bff23fcd11ae56d8a17cb135ff7e5ba87919b21752e601f4f7f9fda46e918bb15a815a31a0d074bf3b59aefea48c62c959836204e49c105811912038200e3f609d90107fe187f4a45c517f42f55edbfec997b29beb4b73a5cc03d58810b81e17ec0a2d8e7a679360545931f87b55beae00ba0398ba5660f481f930823a0e984180f483e60be00fa05dd8147ff5cb1cf5b779b5ea626b3c7fe6c0fefff6673bf7b9d0789d022302d3 (by decide +kernel))
                (.leaf 0x7c2e6c537209a61cee34c7a7f36f5f18fd8066c6445c4190c408db069aa4eb0f8820ce3bc44d7bbf4f854380f0dc86c0fb2022ffe7dc6164bc13728462e567ff1f1d0c0447278c2b92c8419e4923112ded6b7e68596203433a80afadec1b446fb0fce700e4db8b7a99f5dec1141bd453e9fb6c77b37eb44e0070d486c12320034ec09bffc0f48ca8ed71ca0d6b7cdffdb1b5bd145c42edee3d20b2666d7bc97d785d93235eef21a1c3436b19cd2d7eb8d33b661ab52a1a6a27d7a59dba0dc0e87e4780d8819909828640071d8147ff206f3a1dd50b342276aa3ff7c8eee07db7bc6f5c944056812b8169827a8249c8d32a02d1d89278ab4f8e9fd5d2a9034cbab0940927a287bc1553a949da3214c308c4325405a40ac84bc083ff7933f2c0ee065a10eb7c1ffad7360b101c30bd6e4160916da941d013660323413337beb0fea99824ca278e15bd1913997db63c42663ed88e931cebb0643f24c056407482bc083ff72b531e4ecd65a10db6e9ffa64372d1c9bec69ae41e043408f0078b5c15bd7baea4cb4b6f172920b18db8b91db6347487d2c64e2ced1f6a983389890ef1b0b719c40d0dc8f019101f202f022ffd77e6b2dba21168516ce47fe65be6a7a26d54b2b9547e31024a03c306e703c2 (by decide +kernel)))
              (.v 360
                (.leaf 0x1ae09bb543c6a64237bd58789440146be72b733ae1c431787b2f0ad170ce708c759eb405a87c0786e435e039ffb6b4b7addb1fe643ef9d7ff587c32d08756d5bb9258881e81c88b882dac859300a787e277ee54130a675c57fbd87b1bbea400c5e89a9ce1502c25979c7f95e04b580221c91181764041ffadbbb30dcea9e6442efd7ff425c990bf740f0ab9268655025402d3885f326d234146f904d04839b58f9f4f3f1b6d9c63bdbad1cd19f72d2ab6ac2a783d7847c4312c9900e102520af01cffe0fc46b4ea21b31d57aabffb45e48a3a3a12d45c824352e338ecde64f1a91e54b0228e8614e17b9c619634b9cc0733715f799d53350d0809f4ed4742c3b124970111027212f020ffec3e7b10e6231316f7853ffcf4e6b1b3b9989c5c6c42cee5b379561817d2e1f8cb45670ded775d5eb17afcb237f58eaba15597b49878e2315d063e02911c970131027212f020ffeeec2c7abc432a8396e917ff565d1fe73722b19b90183f5023b021f049b036f06f403c2 (by decide +kernel))
                (.leaf 0x1c75d15424f34c93f703131cd230c92bdcee9811d5a1a1a549b7fc06e1b5685f14499409480bc058093633affe3c7aed01b81945b1458f55aa80383cf7e28999ccbc83d807cbbd542c7eb4f925d4c545afdff2b603e9debd2c631449940bc84bc06bfce5fb3338b131327847bff1f8f65afadc4c66c69a2e64081812cf8374e1324a3cc0d4600f5abbf895373afa1e7f3d7e67ed08ac269be90e4f104faa67dbe2df85384312c9940347ebc063fd6cc6f9eefcd648030417fcebfee3d71b843c58f7c4f2811d8169727889f99a35108dd89e27872374e320298b8892ea6ea7c989498256b61f841126d9374cbe8a2f29e8f009f320485a425e039ffd1714309e1342650afd47ff923c160bd75d09eb9888865025301e3 (by decide +kernel)))))
          (.v 1440
            (.h 480
              (.leaf 0x7327a17f45af335ed5fde3f83c6e6971472f3558720c652dd09cc1daa0120003ff574c9fec4ec714aca4262c64a1ec65a7eb27c2a8511e99924ecd9fb7e746b755d7250999c4d31cfe03713ca2c21504cbc050000ffe53b5812dba1408b1c6956d01a603c3c07fe86feae696a4d84a9ccda2e234bdee190bff1f8932bc5df32090600f90ca2b94d81491a8305e02c0007fef17b98121cbd4058b349e0c1883afadb18d8d68c998b5396bfb970449e5cd59b2b5a9735c92b09ae854b4209863ea1e8a253611282a5e0340007fecd9c4b86dc7ba3d8b248e680ec01e101da821dd421642ee855f3cdb4883bff506cb68dcb7492c8327a2881fc1160d481d7220d511dacfd95edeffe700186a48a0d5780d0170c885ffabe742f8470d361630f1f63585b8b33ba3147e0d0b37667428d79cb35709779bf5c4d32f25af939f515f1b0c4bf5f613c5329b01723505cbc068060e4b4ffe993add82b81960b0d38ffdec2e3b16712656982fcd1e76dfaa7126798db6c1dccd8bed8085c62a61080e16efd0298a653604247a0c5780c7f6416f9834278c3c771ffce4f8c84b6f03c361a71c62042e043e085805a5dc0f924044783e1ac44011f69d5325955e693a7a3b8477f8cac3d45c3928c25159767344dac568ff0380f5b0643724d06ebc063f917c82365bbcb1e26cffdd1fd376f373461b19f8bd1024d02d308bf070b (by decide +kernel))
              (.leaf 0x1be3ac5db8364ac5a16bfcc706299dff15645a0793e32c1a8924d60fe8265e0240007fef498281b5de7b0594bce40e7765fcb6c8153d74db18128782b3717c6216e96524050541db0d22c945846a0d1780a0001ffa27e82f89752d5965352c6203140f07fad426105348e4d3ebcf7468a40e3b3f3a8eb9254ff55ea856864a217ec3ed020370be9e1888e4aa0ed780b01dbca61ffb496ef36d72caa164152493eecabc2b98ec47d48ad095cfb6abee7ea32f31144da04520770d6ae2c89e4ba0363f5e028042f2597ff3cfc70d75c6e8dd8904914ca921db4c767784edfed4f49305937b75884e1ad0080298574f57a178a0af58ee7f01f89b5b0bc4925d078bc058084e3e8ffe3efa8fda383ae5b11f8ff901eb03c203b102d305b10783 (by decide +kernel)))
            (.v 1080
              (.leaf 0x21900021271a001d24d06ac06aa00a0003ffb5d89e2cbbfc6353e15b1b1ebaacb1543d2387d36486a60b87e4ea0f9824540140007ff4ab4d124761292a7d2a5c4046c12cf4eda182b86e65c835d9c5664d2de1c8a252a04e4660d280e5e0200007fe99f8e49873d0c2a85e9376871c0caea184728ec3edafbedc657ee8258aa54a0464660c950080001ff9bfeb046dcaf4caa19a2ed014603c202aa0783b1f28a6ec9008882573400424ca0cd38050001ffd2fd1002dd97cca9e6aa1de3c7ba4ff8fbfde2536ef76ef73961a982e2194a83d606550080001ffc88e06d81d0f77a9eaa5e9013c04b3800083455fad5b9e1c99bb7e2f9b0b3056a0cc532b5088c142a0100003ff953de017390fc95371452b0e9b6e748e03058216150aa5c1463e672f6338ba58a03a4860c550080001ffc09fcdfe9c0214a9bc9f41015103c302b80783052c0782 (by decide +kernel))
              (.leaf 0x25fc815001a03c3d0f049400681e0e334005910020001ff85f13219e228e6a16f5964200094d0020001ffbef4829ddc18667bef51762000d8d0020001ffb27f7519c886e67cae5a4026010ec05402588082021cf72000f0d00314400c0007ff8f653769df0b744936dabf9000886801ca20060003ffa93720fceb49da285b36d00b103c390400261a0087413270080003ff5e3defe8e4b26a2f8ae5500c005a302620c33 (by decide +kernel)))))
        (.v 960
          (.h 480
            (.h 240
              (.v 480
                (.leaf 0xbd377c4b151164b5dfc740ac8d3ddec14eaca51752ac5e66d326f18a9c2e6e5ff0ddc70643d21b062c80143b020ffebadda21baad6682cad8f7ff529d8666970b8bcb8b58301f3dd76de0f8fa4a6106fea67d37f69bee2357dd5ad7189c9733d1ce1face369727f868dc8121b90d82f640091d8107ff54f1a4f1d2a8541656a9bffa10eeadcbb7c6ce5c5b40d8811c80f142c67fba47fffad3e68e6f2eeb1fe43a5723778d8d57a22a5f943aa05f47f7711d51af5ee03c3521306700ed04cec09bff62bbf878e6427a13db241ffaa4f8de805b88cb2e529fcc6848f9db59f5a34359881d03ae5d05b14ca2c1e903b256070c07c8300a48040ac80c1ac0454133b022ffe8afea9cb89f5a838ec297ff356ec022f6c0609b9017ddd020a01e3046b0567 (by decide +kernel))
                (.leaf 0xb2975b61b80dd67260805efee84275de928a9ce15cc39e7af85dfd6f969cd019b96f1dbea7430b44322b04cc8011bb022ffd61ee5d8e57193225767bffa576463293a1ee3dc93c356defe9db2ac87b0e9d14195a5bf0c7f3eaacf949bd65f801aa92bd4bbcad97bbaee96042510488c15320048ec08bffb2b22820efb65a0fab92dffd60b3b688dcb9c76e44a13c71b4d360f102cf8f03db92bd42263ebeb7035ba82ef6b209d569f13f5a38c14c0916872dc4fa7dd186b4210f488c16c01f412bb028ffeabd4c57bb366e83eedc87ff46ed4dedf718be1b9138339026a025b04b704b3 (by decide +kernel)))
              (.v 480
                (.leaf 0x38e9f9b3a78a7475f042a93117cbb81e5c731d0b2f58349bc48771dacccd78f223e9350fc8178824360d2020a0b1d8127ff33eb7eb5d8ad542316d2bff98fe93986390ee2dc9541eaf7f1fb55966daebc00589a6e141b363ba19963a098b9fcfab03baceeaea10603e1e909836809282c76041ffd0fc8fbc74884507f5a4affe84bb22b04e13023722d0462042c04b795c1204b9294daad59aeba61e8090f76136e19be6a1b3242a16154922570f5d090261c9058048e2029a0b9d80f7ff3776f675cd73341816723ff9db6e574137def95c5fc0faccced16ae59077938cad5b460411349ec1d903523e070c0948300c48040d482c1bc04d415bb020ffe57f4107394bba8302ca57ff279e236ad6e6b05b8bf809501fb01e20449025b (by decide +kernel))
                (.leaf 0x1051189414f4ed43e4cb9183638ced390e9328aa862f25618be6ca0e83bea7c77ebdd80551248ac14b20052ec083ff837014bbaa85cc7ddebcfff04982521cebba877227131b6ee5009ef9c8ef6aca496078c729f5902cea63b7ad284a20debf11dddefeb3e2888e4560b59002a76041ffbb7dce49cadf663eeedc7ff75cc5fa5274d955b91387d90211025bd2a613ac8c4cf036cf3c6fa7c06d91b98c98b14451c792bbb8bff2cd1fabed2bf284511488c184035415bb024ffe92c88ed3bef9e845ee407ff47acbba0d739c57b92a85d1022802d3 (by decide +kernel))))
            (.v 360
              (.leaf 0xd01faf180bc592b3e88cd0bffce332d5023974931d64f0a0609a2290980f8e602ca01a34a06e000e7ff4fe47b51df55b423971f3ffb3e62cb26ba7aac5c964400e2041f2ba1f0848e1a3baa2f1e47a8d339cfa3b49025fbd1f88220cc3f20b02b1dc05f40346940f4001effe77d706a3b166a8472da87ff57bcb4ee673ba54b92c8625021302d38d1081049835a1917ac3bb64c23ba9b752379bcf1d8e080fc4321b06f0145062ec073ff9d753accecd79a119b6f5ffd20737c959cc8ac2e4ae14f6590d8dac3162039304147dd7d4a7fbbd838aa3e7a0f981440f1a22e47d0874210f482c07c73016506340ac001effe48e373dba55a6846ad257ff33ed498ee71a550b92c8355022e02d3042403c2 (by decide +kernel))
              (.leaf 0x7932b0e10634aea18a22f4717e6a31b1a2fe178fede737f881944d22b05cc80183b018ffd35900b4f014933937c4bff5cbf73e8adc171ac7fa2c874909f599e1bf617f28d8482012162fc896a8d2eeb0c225911835809a8048d1d80b7fdaae68b274a929991bbd9ff7f87d11226d7cc162f5152b64d5bb094b4c0daa97b52787f15535e59d0bb8e0db85ec5d5ee0f7882e8964560ca020a0c1d80f7fec6eef8f73ad19938bbbdffdb930535f1d76c26e5562487b15eebadffa3936506ba4740c5dd10ee01c8af44dcbf80ae24911835809a83276031ffd618355078ab95074dd4affed0588a764ea6b6d71d511bb1b3bca509361ab5f8413bea22267add5892897701e54fda6c57b85111c88c1a40474183b01cffe98c8dc13beade83a6e557ff55dc92da9742a50b8ea872d01f1025a03e602d3060104b207ea05a3 (by decide +kernel))))
          (.v 1920
            (.h 480
              (.v 960
                (.leaf 0x177d9ef3d4e6933f141211621d049811d1420c3f575fe79b6a73c9f7c7ec9f3ce2c15882435e006dd80c0194c82dffa9cefb0d9728577631325e376d4af3fce0b445e0fbc7c0b7c903a054ecde56a652b2dda0692623d5177b7c190dc84bc0500956442ffe8878b77638ee91b148922dab2985acfe45ee637f9469d429ce4e4726e3ac30c29133eee90daf1f07baff6fa68421f911780b00e6c715ffcdd73b7a17101d761d922e3b7d7136503edbb62be8ce288095f95f784c82ca8ac3d4417d10dc0a74633d9176b6c150e486bc053f96f0b73777bc736300ffe46bb0658380f25b0eb8ff901f1025a03cc02d3059904b2ae8acadaa193244f6206d3bbc6d5f8804988677a7a6d50db9553dcf788169f90bc43222f0038ec06bfdbfece2dff0814dc455ffdaef68f5f6ff4db63251d03df99ccd4ae2a7479d756cccc840e1f0f28223698ba83f2323d3f6c00f6e01544922b040c80133b01cff5a77de9baaae91fcbff9ff5be7a534c6e897763bd17d3c75949ddd35d0078ba9f4ef66d0d2ef402a0f012cb2b7d8f7ad5c9c5324a3d4f7ac3a8860ac4322af003aec07bfe54ea4a0e8332465f00c7fe3aff2c41db6406d8d44574cb216ce849d22e2f7e58a5a973670c40a6b556e7ff5bf5538f627626c0c68777e9983560e1c8864560819002176041ffb636366dd889664bef6d7ff61ec1e09575b764b94f88c5023702d3047904b20699078308b00963 (by decide +kernel))
                (.leaf 0x8697e41ed9ebd880ee65a4bab7b0c22617c96e9ec063a40b57e96d36161688246a0e178090001ffb7fe311c976dc33654134db10326dcbfd59997086e949444fbb7bee0905da321f9ee564e2c89a49a04e3e5e0240007ff5879d6d3dd5a5dd8bbcc8aca690bdced38ff00ee4ee83443cee36f0d90f6a5094d3be2b56fc71472f4170d482bc048000ffe77f5a246ba0a33b1779621018f03c3ae8b7cec344b0f518dcabfadf13943e650f9245ae08240de0ad245713c95408c7ebc050000ffcb2b631fab9da74b1ed9465018c02d204d90783 (by decide +kernel)))
              (.leaf 0x1040cecb6c61ece6dd3d95263d9f81a21f6cba0f5f8622091280c8e978070001ff6f3fc08c5c1338ab019d71bb6a781d7f95b74c006317f47c23aaa5f542d77bd8b84e7481cf478321b90178017760200007ff95b90b1a9d9e5258df4d9ee5d57c66dfb0598ffb4f26e233046960f8e4856f17f1acbaf04466aa09c3f20af003aec048000fff12b36ababacd38b1c19911019702d3034805a3c6d38631de3944b6c85a3cab364c32f3f02064084f23c5abece405311c86bc013bb0140003ff783d32200e96122c6e25c57bd333aab8123d614bd236a1e01d86fe0d350bb3e3def56372f6d11c4521af0044ec0500df64a8ffd85f66e7b39c590b1ba9499019a03c2eb405e7c6a94aca8a7eb033092af78bd8977247d5f3a777c871844b22af0054ec0500da6320ffe55b824bf392a96b1eb91f5ef4c45a44e71776465237db1c4865df9abfc4d0f3c0f1cb5bf1919c4d22b04ec80173b016ff1dfacd6e4f7c51660b0ffcc53ae296b82b05b2508dd501dc05a3038c092706f00f03 (by decide +kernel)))
            (.v 1320
              (.leaf 0x393400fe836609950040001ffba9dd802736ab511c589cfce4872a1006139128098fd833540100007ff0db271e9776216aa76ac1403a41e0e0db6527b9614770506aab82b0f48ac06c7b4182f00a0003ff5cfc042e3a2c89554149d2023a0f07490008e6800a48f41db04ca8028000ffea4e25bb0f00835518569ac68651d4d70b8d6af84a1f92e81290d835540140007fee2f52b8075e55ea85aa3976562df6bd9ec855a8331249f40a488c1ad02ebc030000ffd80ee0ef0e9bd0d50bd36c808b81e1012003c1da0d427ca7563216a09e2b706695e07b27bc8d5e681988e4a60323fa0b578080001ff971f12b6dc7869aa9da095016b078304c50782 (by decide +kernel))
              (.leaf 0x29dc775001a03c3c3b09d40068168e46800f220040003fe10ec716e8b0e4beef7b6b3400a910020001ff6a37ee59d6a866bdee8c402601e080530258f33400d68214e00c0007ff74e29d61e19f5457f6ddb91a0071415b01ea8020000ffe40d14b4bb7bda88d6d7c7e3400fe82f603d50040001ffbf3c695774c7e50d8d9fcd6400221a0087418a70080003ff707bdfcce68f2a1b1b20900bf03c201960782026d05a303360963 (by decide +kernel))))))
      (.v 1920
        (.h 2400
          (.v 960
            (.h 960
              (.leaf 0x25cba834650ef77610009140ce6c9877dd1c064670561c8e2824800280c070697fe383b6133dcdb5cd979c92eda26647ec004d15e7f48e1f77d4adb8cb3c03d45896aad3227b574cc2d36ed511043d1cd05900053ff03659963be24cd20de8cffd5bba5f23b8628db2588ed501fb05a391c21c9718d5571871751f0be3dc5d3f7f303289a4360ce026a0d9d80a7fb0fbcb99d678494d5f7affc12fa7bf4b85882b2a78ded82a60b9b4eef82dacfbb7e5ef1d6cc192df2786692534783125536e3887dbd9992b79fe0c85a37a08e000c7fe18e5fd674c669a09bb0dffa0bfc01186df19f646315a2042e096716d197982470138d9e60b95a031f9ba0b45ee6980f75a00b61b0d504cc56beb6d15e9f832188e282880031ffb13fd111c763e650ae967ff153f99af1b3b5dd8ae4594c61118583f16c1f5d145752864af7eb16743293352c1b97f65839c600c22068623b80c68138da82580039ffd4d9354677bf5d0645cc4ffef0784c9daeb41637173142b478e998738da360502a3ca7218608bb23b8470e4cc11fcc240f43f20b02f1dc06140846d411c001cffe97ce52c3b99a28322e2f7ff6dec55cc174ffbab8b989010205016a043b02d2067102d30a6c0782 (by decide +kernel))
              (.leaf 0x1444764e0e4002a1086633a09e00050001ffd92d7f52dd5e2da995a981d9dee7ffaf36ccc61e86e35a09e00050001ffd1be386d1cf6c7a997a67500ec03c2890b2ab14c4d733340430e46b416c000c0003ff50fdfbfa39151155bb424a01e612c7b7c2598a400c2c73221f8c8010c3b1bd04d00043fc2e6b840003d84e54efff373035493be2b1b3869bb98a8cc72f0d0ac63f154f614c3f1c505cc07710f9b6c5240007310c799ffb95e13880777e67658f38eb8f2042a40e49c85ba6ced483b914e61443f1cd05500038123639cffeeab2de81bb0413b2809911b36823832aab828d2756508b8598432502c88239a01a2d8001c066f1a67ff8cf9b4b75d693c58da4cdcd1a2b687ecbceb2b0f0d38f7aab3130438b95816c411cd02118302bc43fe2f8427bbe1b133b87b3ffc0cd31e4ee97672c6d65ea406740e1f7a6a352ff868c9bc98b5a78cd0c0b5a67001b6d5fe71c1dee6e8e2b88239a0ba00097fbfd8379de21dc8f760d4ffd9bf6a5a8b9b893b1c394cd01ce038604f8070b0651096207b80b4309290f02 (by decide +kernel)))
            (.h 960
              (.leaf 0x53e739f7aa532fa9f6bff7162aa524370fc7cbc017bb00c0003ff679f7275382ab754a93e03ad63f2ab4c6ca456cec543da478a2228fd8268062835a05200090001ffb2fe3c1a776a97364e7353b25e8f8aaf3c50bdbb34673c53adf4c82f8924160899000b8c9d8070001ffd7264d8907642dd62a7377304d940932501034853c6ad8534ce97c6d73b8d3d2b7748802852357601c057f2567ff405a3e579d392d58a8cc4280b70259816d0169021f04b1ee1bfa43acc500e740db01b46413c43202f0056ec028000fff5cb0bc76bba9b3b0f89f2dbb8219592f720d43e065bbbf3bce5be88b2239057802e7601c0007ffa638eddc1da738587c4ea2809c8153c652abbe23f26645fb59ed5caff465437fe745dad4f6b222b88e425e00a9d8090001ffcd265b9f275fabf6389341a02e4096504478b13b6e1d6f853017d6ef2bc56dc8f2bd72ccf88a31896435e00bdd8080001ffee067b8357550516341318b1c8fe652cfa44a8a9e8369d59193823b3f1bd765081723489a4360919003176024079721c7ff3bfaaaa41d159bd909cade80c5021dc8e10e08d246a358d410660b976ce8ce6032a1b44d223056c8005c66ec0400e762a2ffe6e3752c53978bcb2019315017303c304a909bb08d30782 (by decide +kernel))
              (.leaf 0x728295e00add8030001ffcffef3d2725b2d118d820f682a5e003a2fa05a00040001ffe4bc5f3cddf8e8aa33ad4500c304b3dde2a8ba27ee9beb903a168ca820800180007ff69b459b376641ea966a73403c8168eca016325e00262f7600c0007ff5eb42178768012a95ea7d6ccce1929feb4fc4150ac6740cc00080003ffa11bca3dba4f0d54b14c9201d20b47730171bc02641d3032c8019501500038000ffc1676f25ae4eebd5a4504e807703c163642ad857610836fcba1186e36a08600060001ffd30f70fa1c48d9ab7e9e2500fb03c303f20f02 (by decide +kernel))))
          (.v 960
            (.h 1080
              (.leaf 0x13d04100010000ffdefde01d3ac4c689f6cf471780078ae8218000c0007ff6777157dcdfbb42c566b38a0322ca09a00030001ffd61fe747715d650b058688055025980bd81c34601ba00e2aa0a1813e140007ff9c303ec37890c6aaf2b7a40304168fcc0b4033417d04b00028000fff0be3dd22ef58d552cd64ad5d76f40e674250342917d00f153025c30000ffe516860d4ecf2fd505d556c101dd40bb7f2903a178ca8028aa00050001ffe1ad76cf9d62c0a96ea9fdc9cce1ffbe1440049852188ca8108b600060001ffde8e13c51d0bbaa96ca77900fc04b3020b03c2031f096303fe0782 (by decide +kernel))
              (.leaf 0xd7e42e800c81e1001c83c1e0386c3700008000ffe8320183c0fe921ac1a5007d03c300b70782a3b0020003ff50ea6f0e911a495afe56d40c400040003ff5a6fe433adcdcd635d80804784b1c340ec00040003ff537250b8f010aa31eb60d009305a201e00d22 (by decide +kernel)))
            (.h 960
              (.leaf 0x20760040007ff06e2adc755289a59bb6d92812800080007ff1ee10279e31b14439721b3502100010000fff07cbc91bbce7285d2e2969a06a00020001ffdd9b93e875a0c50b8dafa8049825980a301e100fc84b1e978026760080007ff91685f6ddc3db441d6d4bc5e00a680f8000c0007ff76701529d4f25444568120150087795e001e2ba06e00030001ffc43d7dc873ca250e55970c4bc007c5d40ec00060003ff72fff99ce2971a1ceafd100b303c20185070b03070782 (by decide +kernel))
              (.leaf 0x4738d2a00340b453e630c800d03857fc87e2a272936279f0a04015410e802bc1e0edca29ffe9292342ff200eb26940148038ffed1acbc107bc3fe440802780b57fc3e9fbdd37901fd8c2a00a408777760040007fe879dec5dd5948fc60bc803f02d176807800080007fe98cfa22777df9addbc31008f096302b60782 (by decide +kernel)))))
        (.h 1920
          (.h 960
            (.v 1920
              (.leaf 0x29a0ad8245400c0007ff77e7a8f9dcc3343d16ddb83057410af0060003ffb2785b9cea12aa1eab3fd00a103c3b0d003aa0e182f540100007fe837b0dc1ca30945435eca016e0f05bd074c1b505cbc020000ffe3163fe08ef693d5eb54b8805903c1e5406c78c1e5072bc010bb00a0003febfbc2ac53a2d5758b5437ba754916fab55fe0f82b2a84a1b90280b8e578040001ffaa7e7826dcd27baa58a3a192b89fa9ded025f98bfa90b961dac5c1fcf67ae844cd4138763f5e0089d8080001ff8e8ff94edbed63aa579df101680783029505a203870f03 (by decide +kernel))
              (.v 600
                (.leaf 0x668164e0080007ff48c7235783ba99d5be9982820604550030001ffd5790509d42fa66e6f0f65a09981c5400c0007ff43ff0417203e99bcb9e5009e02ef015c05dfa28204e0080007ff74e63cc74bf89906bd5db2826605150030001ffda3f0e81c914a641eedd40278096e43400c6829604d50040001ffd6f8aada7852c50c05ca6805b81e14c6801a505ec112a0080003ffa27592b8ecbeca20eb57500b704b302fc0782 (by decide +kernel))
                (.leaf 0xc5e41e800c81e1801c82d174f83ca00340f07ff03fec5dc7758a3fc171a3400928164e00c0007fec5ce5e4777b39a39bd2d00a40782011905a3 (by decide +kernel))))
            (.v 1440
              (.leaf 0x105e0040007ff8dd348f76dcb98d5bf89baf0020003ffc2734313a5e34c6adeec8040812de28195e0080007fefcefb1073bb79941bc39008f025ae503ebc010000fff57c2fd6bc4d5a8552e8c402480b4e1a08178020001ffc3d911ec77fc950ed5c1ed54132f0040003ff6bf7a3cceae50a2a7b3210093078201460a528e8275e0080007feefedf17dd6fef44a5687b4d05cbc0143b0060003ff55bf5e84e33eda24faf1900a90783ca8325e008dd8030001ff91bc98fc1de389ac50a84d00ac096202280f03 (by decide +kernel))
              (.h 480
                (.v 480
                  (.leaf 0x32c0a2a0040003ffda6e0d9baf56ccbddeb8cd50010001ffe4b60971d944a632afc972a8008000fff13d2c6ae8cd331937b42010204b5ca05178020001ffe13cd9e5cd30e64b2f014023c087e4608150020001ffde18682278904d0a25d18804981690142021dc740e2f0040003ffe1320740f0092a197b8c5009301e3 (by decide +kernel))
                  (.leaf 0xd8e534800c82d1801c81e160385e2003412c7ffc36511877a6d224b862b49c008000ffdefe4bd395449126c0e9007d02d3aa0598085400c0007fedecb3c977c8899b0be89009c03c201b105a3 (by decide +kernel)))
                (.leaf 0x6c32a240064168c00e40f0b01c359ffe176288bb1c491c7c139005802d300920c33ffccbab3c3a1c0912ec18dca01d78020001ffc6b323d9de8f66652fab4023810ea4a8008000fff0fae4fcecd9331597ef39540040007ff7eeb14b7436798adbdb90081025b0122016a024804b3 (by decide +kernel)))))
          (.h 480
            (.leaf 0x1036428800d03c1801d01e154f85b200340f07ffa06c62a76355235382fb8bc008000ffe4b9235cf001f32ab7efa010005a525e000dd8020001ffde352a19db25e675ef604025c0b4c06bc1e0eabc0093b0040003ffa8f0d1abaa9dccbb5e8cf17801b760080007ff3ffd7c5723389976bab500970387cd040bc010000ffe56c7eabbc07b686e6e29402480b4a25e0085d8020001ffed9a1dee77039d0e55b86cabc0133b0040003ff9b787c42ea0f6a257b34d009b05a3015607fb03760f03 (by decide +kernel))
            (.leaf 0x67f2a3400640f0800e4168eeac4cd001a0782003a0963fa643c800c83c1801c81e154d87237760040007fdbfd835dd191c951df6c803f03c1805c0781809883c169985da00341687ffa8e503377c0122f9851beec008000ffe6d86d56f147332f97f820100078401f00967abc00cbb0040003ff946bb973b43b4d18de52d978021760080007fed7fe5b7723599a59b901009705a3014d0a5302bf0782 (by decide +kernel))))))

lemma checked : Covers 17 0 0 4 :=
  ⟨⟨0,0,16384,16384⟩,by norm_num,by norm_num,by norm_num,by norm_num,
    .v 5760 (.h 7680 region0 region1) (.h 4800 region2 region3)⟩

end
end LJExchange

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R3.H1 :=
  LJExchange.of_cover LJExchange.checked
