import OMAStatements.S_mo_264140
namespace MO264140Proof
open Classical Manifold Topology Set Filter
open scoped ContDiff
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S2 := Metric.sphere (0 : E3) 1
noncomputable def mk2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]
noncomputable def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]
noncomputable def mk4 (a b c d : ℝ) : E4 := WithLp.toLp 2 ![a, b, c, d]
@[simp] lemma mk2_0 (a b : ℝ) : (mk2 a b).ofLp 0 = a := rfl
@[simp] lemma mk2_1 (a b : ℝ) : (mk2 a b).ofLp 1 = b := rfl
@[simp] lemma mk3_0 (a b c : ℝ) : (mk3 a b c).ofLp 0 = a := rfl
@[simp] lemma mk3_1 (a b c : ℝ) : (mk3 a b c).ofLp 1 = b := rfl
@[simp] lemma mk3_2 (a b c : ℝ) : (mk3 a b c).ofLp 2 = c := rfl
@[simp] lemma mk4_0 (a b c d : ℝ) : (mk4 a b c d).ofLp 0 = a := rfl
@[simp] lemma mk4_1 (a b c d : ℝ) : (mk4 a b c d).ofLp 1 = b := rfl
@[simp] lemma mk4_2 (a b c d : ℝ) : (mk4 a b c d).ofLp 2 = c := rfl
@[simp] lemma mk4_3 (a b c d : ℝ) : (mk4 a b c d).ofLp 3 = d := rfl
lemma continuous_e_of_coords {α : Type*} [TopologicalSpace α] {n : ℕ}
   {f : α -> EuclideanSpace ℝ (Fin n)} (h : ∀ i, Continuous (fun a => (f a).ofLp i)) :
   Continuous f :=
 (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi h)
lemma contDiff_e_of_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
   {f : E -> EuclideanSpace ℝ (Fin n)} (h : ∀ i, ContDiff ℝ ∞ (fun a => (f a).ofLp i)) :
   ContDiff ℝ ∞ f :=
 (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.mpr h)
lemma contDiffOn_e_of_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
   {s : Set E} {f : E -> EuclideanSpace ℝ (Fin n)}
   (h : ∀ i, ContDiffOn ℝ ∞ (fun a => (f a).ofLp i) s) :
   ContDiffOn ℝ ∞ f s :=
 (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr h)
lemma contDiffAt_e_of_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
   {x : E} {f : E -> EuclideanSpace ℝ (Fin n)}
   (h : ∀ i, ContDiffAt ℝ ∞ (fun a => (f a).ofLp i) x) :
   ContDiffAt ℝ ∞ f x :=
 (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr h)
lemma continuous_e3_coord (k : Fin 3) : Continuous (fun v : E3 => v.ofLp k) :=
 (EuclideanSpace.proj k).continuous
lemma norm_sq_e3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
 rw [EuclideanSpace.norm_sq_eq]
 simp [Fin.sum_univ_three]
lemma inner_e3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
 rw [EuclideanSpace.inner_eq_star_dotProduct]
 simp [dotProduct, Fin.sum_univ_three, mul_comm]
lemma mem_S2_iff (v : E3) : v ∈ S2 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
 rw [Metric.mem_sphere, dist_zero_right]
 constructor
 · intro h
   have h2 : ‖v‖ ^ 2 = 1 := by rw [h]; norm_num
   linarith [norm_sq_e3 v]
 · intro h
   have h2 : ‖v‖ ^ 2 = 1 := by linarith [norm_sq_e3 v]
   nlinarith [norm_nonneg v]
lemma e3_ext {u v : E3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
 ext i; fin_cases i <;> assumption
lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
 ext i; fin_cases i <;> assumption
lemma e4_ext {u v : E4} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) :
   u = v := by
 ext i; fin_cases i <;> assumption
noncomputable def cross3 (u v : E3) : E3 :=
 mk3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
noncomputable def det3 (u v w : E3) : ℝ :=
 inner ℝ (cross3 u v) w
lemma det3_eq (u v w : E3) :
   det3 u v w = (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
     (u 0 * v 1 - u 1 * v 0) * w 2 := by
 simp [det3, cross3, inner_e3]
lemma cross3_neg_left (u v : E3) : cross3 (-u) v = -cross3 u v := by
 apply e3_ext <;> simp [cross3] <;> ring
lemma cross3_neg_right (u v : E3) : cross3 u (-v) = -cross3 u v := by
 apply e3_ext <;> simp [cross3] <;> ring
lemma cross3_anticomm (u v : E3) : cross3 u v = -cross3 v u := by
 apply e3_ext <;> simp [cross3] <;> ring
lemma inner_cross3_left (u v : E3) : inner ℝ (cross3 u v) u = 0 := by
 rw [<- det3, det3_eq]; ring
lemma inner_cross3_right (u v : E3) : inner ℝ (cross3 u v) v = 0 := by
 rw [<- det3, det3_eq]; ring
lemma norm_sq_cross3 (u v : E3) :
   ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
 rw [norm_sq_e3, norm_sq_e3, norm_sq_e3, inner_e3]
 simp only [cross3, mk3_0, mk3_1, mk3_2]
 ring
def rp2Rel (x y : S2) : Prop := x.1 = y.1 \/ x.1 = -y.1
def rp2Setoid : Setoid S2 where
 r := rp2Rel
 iseqv := {
   refl := fun _ => Or.inl rfl
   symm := fun h => by
     rcases h with h | h
     · exact Or.inl h.symm
     · exact Or.inr (by rw [h, neg_neg])
   trans := fun h1 h2 => by
     rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
     · exact Or.inl (h1.trans h2)
     · exact Or.inr (h1.trans h2)
     · exact Or.inr (by rw [h1, h2])
     · exact Or.inl (by rw [h1, h2, neg_neg])
 }
abbrev RP2 : Type := Quotient rp2Setoid
def rp2Proj : S2 -> RP2 := Quotient.mk rp2Setoid
lemma continuous_rp2Proj : Continuous rp2Proj := continuous_quotient_mk'
lemma rp2Proj_eq_iff (x y : S2) : rp2Proj x = rp2Proj y ↔ x.1 = y.1 \/ x.1 = -y.1 :=
 Quotient.eq (r := rp2Setoid)
lemma rp2Proj_neg (x : S2) :
   rp2Proj ⟨-x.1, by simp⟩ = rp2Proj x :=
 (rp2Proj_eq_iff _ _).mpr (Or.inr rfl)
noncomputable def veroneseS2 (x : E3) : E4 :=
 mk4 (x 0 * x 1) (x 0 * x 2) (x 1 * x 2) (x 0 ^ 2 + 2 * x 1 ^ 2)
lemma veroneseS2_neg (x : E3) : veroneseS2 (-x) = veroneseS2 x := by
 apply e4_ext <;> simp [veroneseS2]
noncomputable def veronese : RP2 -> E4 :=
 Quotient.lift (fun x : S2 => veroneseS2 x.1) (fun _ _ h => by
   rcases h with h | h
   · rw [h]
   · rw [h, veroneseS2_neg])
lemma continuous_veroneseS2 : Continuous veroneseS2 := by
 apply continuous_e_of_coords
 intro i
 fin_cases i
 · change Continuous (fun x : E3 => x 0 * x 1); fun_prop
 · change Continuous (fun x : E3 => x 0 * x 2); fun_prop
 · change Continuous (fun x : E3 => x 1 * x 2); fun_prop
 · change Continuous (fun x : E3 => x 0 ^ 2 + 2 * x 1 ^ 2); fun_prop
lemma continuous_veronese : Continuous veronese :=
 Continuous.quotient_lift (continuous_veroneseS2.comp continuous_subtype_val) _
lemma veroneseS2_inj_on_S2 {x y : E3} (hx : x ∈ S2) (hy : y ∈ S2)
   (heq : veroneseS2 x = veroneseS2 y) : x = y \/ x = -y := by
 have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := (mem_S2_iff x).mp hx
 have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := (mem_S2_iff y).mp hy
 have h01 : x 0 * x 1 = y 0 * y 1 := congrArg (fun v : E4 => v 0) heq
 have h02 : x 0 * x 2 = y 0 * y 2 := congrArg (fun v : E4 => v 1) heq
 have h12 : x 1 * x 2 = y 1 * y 2 := congrArg (fun v : E4 => v 2) heq
 have h3 : x 0 ^ 2 + 2 * x 1 ^ 2 = y 0 ^ 2 + 2 * y 1 ^ 2 := congrArg (fun v : E4 => v 3) heq
 have hsq : x 0 ^ 2 = y 0 ^ 2 /\ x 1 ^ 2 = y 1 ^ 2 /\ x 2 ^ 2 = y 2 ^ 2 := by
   have h0sq : x 0 ^ 2 = y 0 ^ 2 := by
     have hA : x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) = y 0 ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by
       calc x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2)
           = (x 0 * x 1) ^ 2 + (x 0 * x 2) ^ 2 := by ring
         _ = (y 0 * y 1) ^ 2 + (y 0 * y 2) ^ 2 := by rw [h01, h02]
         _ = y 0 ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by ring
     have hB : (x 0 ^ 2 - y 0 ^ 2) * (1 - x 0 ^ 2 - y 0 ^ 2) = 0 := by nlinarith
     have hC : x 1 ^ 2 * (x 0 ^ 2 + x 2 ^ 2) = y 1 ^ 2 * (y 0 ^ 2 + y 2 ^ 2) := by
       calc x 1 ^ 2 * (x 0 ^ 2 + x 2 ^ 2)
           = (x 0 * x 1) ^ 2 + (x 1 * x 2) ^ 2 := by ring
         _ = (y 0 * y 1) ^ 2 + (y 1 * y 2) ^ 2 := by rw [h01, h12]
         _ = y 1 ^ 2 * (y 0 ^ 2 + y 2 ^ 2) := by ring
     have hD : (x 1 ^ 2 - y 1 ^ 2) * (1 - x 1 ^ 2 - y 1 ^ 2) = 0 := by nlinarith
     by_contra hne
     have hsum0 : 1 - x 0 ^ 2 - y 0 ^ 2 = 0 :=
       (mul_eq_zero.mp hB).resolve_left (sub_ne_zero.mpr hne)
     have h1ne : x 1 ^ 2 ≠ y 1 ^ 2 := fun h1 => hne (by linarith)
     have hsum1 : 1 - x 1 ^ 2 - y 1 ^ 2 = 0 :=
       (mul_eq_zero.mp hD).resolve_left (sub_ne_zero.mpr h1ne)
     have hx2 : x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (y 2)]
     have hy2 : y 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (y 2)]
     exact h1ne (by linarith)
   exact ⟨h0sq, by linarith, by linarith⟩
 rcases hsq with ⟨h0s, h1s, h2s⟩
 have h0pm : x 0 = y 0 \/ x 0 = -y 0 := sq_eq_sq_iff_eq_or_eq_neg.mp h0s
 have h1pm : x 1 = y 1 \/ x 1 = -y 1 := sq_eq_sq_iff_eq_or_eq_neg.mp h1s
 have h2pm : x 2 = y 2 \/ x 2 = -y 2 := sq_eq_sq_iff_eq_or_eq_neg.mp h2s
 have hnz : ∀ a b : ℝ, a * b = 0 -> a = 0 \/ b = 0 := fun a b h => mul_eq_zero.mp h
 rcases h0pm with h0 | h0 <;> rcases h1pm with h1 | h1 <;> rcases h2pm with h2 | h2
 · left; exact e3_ext h0 h1 h2
 · by_cases hy2 : y 2 = 0
   · left; exact e3_ext h0 h1 (by linarith)
   · have hy0 : y 0 = 0 := (hnz _ _ (by have := h02; rw [h0, h2] at this; linarith)).resolve_right hy2
     have hy1 : y 1 = 0 := (hnz _ _ (by have := h12; rw [h1, h2] at this; linarith)).resolve_right hy2
     right; exact e3_ext (by simp [h0, hy0]) (by simp [h1, hy1]) (by simp [h2])
 · by_cases hy1 : y 1 = 0
   · left; exact e3_ext h0 (by linarith) h2
   · have hy0 : y 0 = 0 := (hnz _ _ (by have := h01; rw [h0, h1] at this; linarith)).resolve_right hy1
     have hy2 : y 2 = 0 := (hnz _ _ (by have := h12; rw [h1, h2] at this; linarith)).resolve_left hy1
     right; exact e3_ext (by simp [h0, hy0]) (by simp [h1]) (by simp [h2, hy2])
 · by_cases hy0 : y 0 = 0
   · right; exact e3_ext (by simp [h0, hy0]) (by simp [h1]) (by simp [h2])
   · have hy1 : y 1 = 0 := (hnz _ _ (by have := h01; rw [h0, h1] at this; linarith)).resolve_left hy0
     have hy2 : y 2 = 0 := (hnz _ _ (by have := h02; rw [h0, h2] at this; linarith)).resolve_left hy0
     left; exact e3_ext h0 (by linarith) (by linarith)
 · by_cases hy0 : y 0 = 0
   · left; exact e3_ext (by linarith) h1 h2
   · have hy1 : y 1 = 0 := (hnz _ _ (by have := h01; rw [h0, h1] at this; linarith)).resolve_left hy0
     have hy2 : y 2 = 0 := (hnz _ _ (by have := h02; rw [h0, h2] at this; linarith)).resolve_left hy0
     right; exact e3_ext (by simp [h0]) (by simp [h1, hy1]) (by simp [h2, hy2])
 · by_cases hy1 : y 1 = 0
   · right; exact e3_ext (by simp [h0]) (by simp [h1, hy1]) (by simp [h2])
   · have hy0 : y 0 = 0 := (hnz _ _ (by have := h01; rw [h0, h1] at this; linarith)).resolve_right hy1
     have hy2 : y 2 = 0 := (hnz _ _ (by have := h12; rw [h1, h2] at this; linarith)).resolve_left hy1
     left; exact e3_ext (by linarith) h1 (by linarith)
 · by_cases hy2 : y 2 = 0
   · right; exact e3_ext (by simp [h0]) (by simp [h1]) (by simp [h2, hy2])
   · have hy0 : y 0 = 0 := (hnz _ _ (by have := h02; rw [h0, h2] at this; linarith)).resolve_right hy2
     have hy1 : y 1 = 0 := (hnz _ _ (by have := h12; rw [h1, h2] at this; linarith)).resolve_right hy2
     left; exact e3_ext (by linarith) (by linarith) h2
 · right; exact e3_ext (by simp [h0]) (by simp [h1]) (by simp [h2])
lemma injective_veronese : Function.Injective veronese := by
 intro a b hab
 induction a using Quotient.ind with
 | _ x =>
   induction b using Quotient.ind with
   | _ y =>
     exact (rp2Proj_eq_iff x y).mpr (veroneseS2_inj_on_S2 x.2 y.2 hab)
instance instT2RP2 : T2Space RP2 :=
 T2Space.of_injective_continuous injective_veronese continuous_veronese
lemma isEmbedding_veronese : IsEmbedding veronese :=
 (continuous_veronese.isClosedEmbedding injective_veronese).isEmbedding
def rp2Open (k : Fin 3) : Set RP2 :=
 {p | Quotient.lift (fun x : S2 => x.1 k ≠ 0) (fun _ _ h => by
   rcases h with h | h
   · rw [h]
   · simp [h]) p}
lemma isOpen_rp2Open (k : Fin 3) : IsOpen (rp2Open k) := by
 change IsOpen (rp2Proj ⁻¹' rp2Open k)
 exact isOpen_ne.preimage ((continuous_e3_coord k).comp continuous_subtype_val)
noncomputable def normPos (v : E3) (hv : v ≠ 0) : S2 :=
 ⟨‖v‖⁻¹ • v, by
   rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
   exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩
noncomputable def chartToFun (k : Fin 3) : RP2 -> E2 :=
 Quotient.lift (fun x : S2 =>
   match k with
   | 0 => mk2 (x.1 1 / x.1 0) (x.1 2 / x.1 0)
   | 1 => mk2 (x.1 0 / x.1 1) (x.1 2 / x.1 1)
   | 2 => mk2 (x.1 0 / x.1 2) (x.1 1 / x.1 2))
 (fun _ _ h => by
   rcases h with h | h
   · rw [h]
   · fin_cases k <;> apply e2_ext <;> simp [h])
noncomputable def chartLift (k : Fin 3) (u : E2) : E3 :=
 match k with
 | 0 => mk3 1 (u 0) (u 1)
 | 1 => mk3 (u 0) 1 (u 1)
 | 2 => mk3 (u 0) (u 1) 1
lemma chartLift_ne_zero (k : Fin 3) (u : E2) : chartLift k u ≠ 0 := by
 intro h
 fin_cases k
 · have := congrArg (fun v : E3 => v 0) h; simp [chartLift] at this
 · have := congrArg (fun v : E3 => v 1) h; simp [chartLift] at this
 · have := congrArg (fun v : E3 => v 2) h; simp [chartLift] at this
noncomputable def chartInvFun (k : Fin 3) (u : E2) : RP2 :=
 rp2Proj (normPos (chartLift k u) (chartLift_ne_zero k u))
lemma continuous_chartLift (k : Fin 3) : Continuous (chartLift k) := by
 apply continuous_e_of_coords
 intro i
 fin_cases k <;> fin_cases i <;> simp [chartLift] <;> fun_prop
lemma continuous_chartInvFun (k : Fin 3) : Continuous (chartInvFun k) := by
 apply continuous_rp2Proj.comp
 refine Continuous.subtype_mk ?_ _
 exact ((continuous_norm.comp (continuous_chartLift k)).inv₀
   (fun u => norm_ne_zero_iff.mpr (chartLift_ne_zero k u))).smul (continuous_chartLift k)
lemma isOpenMap_rp2Proj : IsOpenMap (rp2Proj : S2 -> RP2) := by
 intro U hU
 change IsOpen (rp2Proj ⁻¹' (rp2Proj '' U))
 let hneg : Homeomorph S2 S2 := {
   toFun := fun x => ⟨-x.1, by simp⟩
   invFun := fun x => ⟨-x.1, by simp⟩
   left_inv := fun x => Subtype.ext (neg_neg x.1)
   right_inv := fun x => Subtype.ext (neg_neg x.1)
   continuous_toFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) (fun _ => by simp)
   continuous_invFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) (fun _ => by simp)
 }
 have hpre : rp2Proj ⁻¹' (rp2Proj '' U) = U ∪ hneg '' U := by
   ext x
   simp only [mem_preimage, mem_image, mem_union, rp2Proj_eq_iff]
   constructor
   · rintro ⟨y, hy, hxy | hxy⟩
     · left; convert hy using 1; exact Subtype.ext hxy.symm
     · right; refine ⟨y, hy, Subtype.ext ?_⟩
       change -y.1 = x.1; rw [hxy, neg_neg]
   · rintro (hx | ⟨y, hy, rfl⟩)
     · exact ⟨x, hx, Or.inl rfl⟩
     · exact ⟨y, hy, Or.inr (by change y.1 = -(-y.1); rw [neg_neg])⟩
 rw [hpre]
 exact hU.union (hneg.isOpenMap U hU)
lemma continuousOn_chartToFun (k : Fin 3) : ContinuousOn (chartToFun k) (rp2Open k) := by
 rw [continuousOn_iff_continuous_domRestrict]
 have hq : IsQuotientMap (fun x : {x : S2 // x.1 k ≠ 0} => (⟨rp2Proj x.1, x.2⟩ : rp2Open k)) := by
   refine IsOpenMap.isQuotientMap ?_ ?_ ?_
   · intro V hV
     rw [isOpen_induced_iff] at hV ⊢
     rcases hV with ⟨W, hW, rfl⟩
     refine ⟨rp2Proj '' (W ∩ {x : S2 | x.1 k ≠ 0}),
       isOpenMap_rp2Proj _ (hW.inter (isOpen_ne.preimage ((continuous_e3_coord k).comp continuous_subtype_val))), ?_⟩
     ext ⟨q, hq⟩
     simp only [mem_preimage, mem_image]
     constructor
     · rintro ⟨x, ⟨hxW, hxk⟩, hxq⟩
       exact ⟨⟨x, hxk⟩, hxW, Subtype.ext hxq⟩
     · rintro ⟨⟨x, hxk⟩, hxW, hxq⟩
       exact ⟨x, ⟨hxW, hxk⟩, congrArg Subtype.val hxq⟩
   · exact (continuous_rp2Proj.comp continuous_subtype_val).subtype_mk _
   · rintro ⟨q, hq⟩
     induction q using Quotient.ind with
     | _ x => exact ⟨⟨x, hq⟩, rfl⟩
 rw [hq.continuous_iff]
 apply continuous_e_of_coords
 intro i
 have hc : ∀ m : Fin 3, Continuous (fun x : {x : S2 // x.1 k ≠ 0} => x.1.1 m) := fun m =>
   (continuous_e3_coord m).comp (continuous_subtype_val.comp continuous_subtype_val)
 fin_cases k <;> fin_cases i
 · exact (hc 1).div (hc 0) (fun x => x.2)
 · exact (hc 2).div (hc 0) (fun x => x.2)
 · exact (hc 0).div (hc 1) (fun x => x.2)
 · exact (hc 2).div (hc 1) (fun x => x.2)
 · exact (hc 0).div (hc 2) (fun x => x.2)
 · exact (hc 1).div (hc 2) (fun x => x.2)
noncomputable def rp2Chart (k : Fin 3) : OpenPartialHomeomorph RP2 E2 where
 toFun := chartToFun k
 invFun := chartInvFun k
 source := rp2Open k
 target := univ
 map_source' := fun _ _ => mem_univ _
 map_target' := fun u _ => by
   have hnorm : ‖chartLift k u‖ ≠ 0 := norm_ne_zero_iff.mpr (chartLift_ne_zero k u)
   change (normPos (chartLift k u) (chartLift_ne_zero k u)).1 k ≠ 0
   have hinv : ‖chartLift k u‖⁻¹ ≠ 0 := inv_ne_zero hnorm
   fin_cases k
   · change ‖chartLift 0 u‖⁻¹ * 1 ≠ 0; simpa using hinv
   · change ‖chartLift 1 u‖⁻¹ * 1 ≠ 0; simpa using hinv
   · change ‖chartLift 2 u‖⁻¹ * 1 ≠ 0; simpa using hinv
 left_inv' := fun p hp => by
   induction p using Quotient.ind with
   | _ x =>
     have hxk : x.1 k ≠ 0 := hp
     change rp2Proj (normPos (chartLift k (chartToFun k (rp2Proj x))) _) = rp2Proj x
     rw [rp2Proj_eq_iff]
     have hscale : chartLift k (chartToFun k (rp2Proj x)) = (x.1 k)⁻¹ • x.1 := by
       fin_cases k
       · have hx0 : x.1 0 ≠ 0 := hxk
         apply e3_ext
         · simp [chartLift, inv_mul_cancel₀ hx0]
         · simp [chartLift, chartToFun, rp2Proj, div_eq_inv_mul]
         · simp [chartLift, chartToFun, rp2Proj, div_eq_inv_mul]
       · have hx1 : x.1 1 ≠ 0 := hxk
         apply e3_ext
         · simp [chartLift, chartToFun, rp2Proj, div_eq_inv_mul]
         · simp [chartLift, inv_mul_cancel₀ hx1]
         · simp [chartLift, chartToFun, rp2Proj, div_eq_inv_mul]
       · have hx2 : x.1 2 ≠ 0 := hxk
         apply e3_ext
         · simp [chartLift, chartToFun, rp2Proj, div_eq_inv_mul]
         · simp [chartLift, chartToFun, rp2Proj, div_eq_inv_mul]
         · simp [chartLift, inv_mul_cancel₀ hx2]
     have hnorm_x : ‖x.1‖ = 1 := by
       have := Metric.mem_sphere.mp x.2; rwa [dist_zero_right] at this
     have hnorm_eq : ‖chartLift k (chartToFun k (rp2Proj x))‖ = |x.1 k|⁻¹ := by
       rw [hscale, norm_smul, Real.norm_eq_abs, abs_inv, hnorm_x, mul_one]
     have hvec : (normPos (chartLift k (chartToFun k (rp2Proj x))) (chartLift_ne_zero _ _)).1 =
         (|x.1 k| * (x.1 k)⁻¹) • x.1 := by
       dsimp [normPos]; rw [hnorm_eq, inv_inv, hscale, smul_smul]
     rcases lt_or_gt_of_ne hxk with hlt | hgt
     · right
       rw [hvec, abs_of_neg hlt]
       have : -x.1 k * (x.1 k)⁻¹ = -1 := by field_simp
       rw [this, neg_one_smul]
     · left
       rw [hvec, abs_of_pos hgt, mul_inv_cancel₀ hxk, one_smul]
 right_inv' := fun u _ => by
   have hnorm : ‖chartLift k u‖ ≠ 0 := norm_ne_zero_iff.mpr (chartLift_ne_zero k u)
   fin_cases k
   · have hn0 : ‖chartLift 0 u‖ ≠ 0 := hnorm
     apply e2_ext
     · change (‖chartLift 0 u‖⁻¹ * u 0) / (‖chartLift 0 u‖⁻¹ * 1) = u 0; field_simp
     · change (‖chartLift 0 u‖⁻¹ * u 1) / (‖chartLift 0 u‖⁻¹ * 1) = u 1; field_simp
   · have hn1 : ‖chartLift 1 u‖ ≠ 0 := hnorm
     apply e2_ext
     · change (‖chartLift 1 u‖⁻¹ * u 0) / (‖chartLift 1 u‖⁻¹ * 1) = u 0; field_simp
     · change (‖chartLift 1 u‖⁻¹ * u 1) / (‖chartLift 1 u‖⁻¹ * 1) = u 1; field_simp
   · have hn2 : ‖chartLift 2 u‖ ≠ 0 := hnorm
     apply e2_ext
     · change (‖chartLift 2 u‖⁻¹ * u 0) / (‖chartLift 2 u‖⁻¹ * 1) = u 0; field_simp
     · change (‖chartLift 2 u‖⁻¹ * u 1) / (‖chartLift 2 u‖⁻¹ * 1) = u 1; field_simp
 open_source := isOpen_rp2Open k
 open_target := isOpen_univ
 continuousOn_toFun := continuousOn_chartToFun k
 continuousOn_invFun := (continuous_chartInvFun k).continuousOn
lemma rp2_covered (p : RP2) : ∃ k : Fin 3, p ∈ (rp2Chart k).source := by
 induction p using Quotient.ind with
 | _ x =>
   have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := (mem_S2_iff x.1).mp x.2
   by_cases h0 : x.1 0 ≠ 0
   · exact ⟨0, h0⟩
   · by_cases h1 : x.1 1 ≠ 0
     · exact ⟨1, h1⟩
     · refine ⟨2, fun h2 => ?_⟩
       simp only [ne_eq, not_not] at h0 h1
       rw [h0, h1, h2] at hsq
       norm_num at hsq
noncomputable instance instChartedSpaceRP2 : ChartedSpace E2 RP2 where
 atlas := {rp2Chart 0, rp2Chart 1, rp2Chart 2}
 chartAt p := rp2Chart (Classical.choose (rp2_covered p))
 mem_chart_source p := Classical.choose_spec (rp2_covered p)
 chart_mem_atlas p := by
   generalize Classical.choose (rp2_covered p) = k
   fin_cases k <;> simp
lemma contDiffOn_rp2_trans (j k : Fin 3) :
   ContDiffOn ℝ ∞ ((rp2Chart j).symm ≫ₕ rp2Chart k) ((rp2Chart j).symm ≫ₕ rp2Chart k).source := by
 apply contDiffOn_e_of_coords
 intro i
 have hsrc : ∀ u ∈ ((rp2Chart j).symm ≫ₕ rp2Chart k).source,
     chartLift j u k ≠ 0 := by
   intro u hu
   have hmem : chartInvFun j u ∈ rp2Open k := hu.2
   intro h0
   apply hmem
   simp [normPos, h0]
 have hfun : EqOn (fun u : E2 => (((rp2Chart j).symm ≫ₕ rp2Chart k) u).ofLp i)
     (fun u : E2 => match k, i with
       | 0, 0 => chartLift j u 1 / chartLift j u 0
       | 0, 1 => chartLift j u 2 / chartLift j u 0
       | 1, 0 => chartLift j u 0 / chartLift j u 1
       | 1, 1 => chartLift j u 2 / chartLift j u 1
       | 2, 0 => chartLift j u 0 / chartLift j u 2
       | 2, 1 => chartLift j u 1 / chartLift j u 2)
     ((rp2Chart j).symm ≫ₕ rp2Chart k).source := by
   intro u hu
   have hnorm : ‖chartLift j u‖ ≠ 0 := norm_ne_zero_iff.mpr (chartLift_ne_zero j u)
   have hinv : ‖chartLift j u‖⁻¹ ≠ 0 := inv_ne_zero hnorm
   fin_cases k <;> fin_cases i
   · change (‖chartLift j u‖⁻¹ * chartLift j u 1) / (‖chartLift j u‖⁻¹ * chartLift j u 0) = _; rw [mul_div_mul_left _ _ hinv]
   · change (‖chartLift j u‖⁻¹ * chartLift j u 2) / (‖chartLift j u‖⁻¹ * chartLift j u 0) = _; rw [mul_div_mul_left _ _ hinv]
   · change (‖chartLift j u‖⁻¹ * chartLift j u 0) / (‖chartLift j u‖⁻¹ * chartLift j u 1) = _; rw [mul_div_mul_left _ _ hinv]
   · change (‖chartLift j u‖⁻¹ * chartLift j u 2) / (‖chartLift j u‖⁻¹ * chartLift j u 1) = _; rw [mul_div_mul_left _ _ hinv]
   · change (‖chartLift j u‖⁻¹ * chartLift j u 0) / (‖chartLift j u‖⁻¹ * chartLift j u 2) = _; rw [mul_div_mul_left _ _ hinv]
   · change (‖chartLift j u‖⁻¹ * chartLift j u 1) / (‖chartLift j u‖⁻¹ * chartLift j u 2) = _; rw [mul_div_mul_left _ _ hinv]
 refine ContDiffOn.congr ?_ hfun
 have hcd : ∀ m : Fin 3, ContDiff ℝ ∞ (fun u : E2 => (chartLift j u).ofLp m) := by
   intro m
   fin_cases j <;> fin_cases m <;> simp [chartLift] <;> fun_prop
 fin_cases k <;> fin_cases i <;>
   exact (hcd _).contDiffOn.div (hcd _).contDiffOn (fun u hu => hsrc u hu)
instance instIsManifoldRP2 : IsManifold (𝓡 2) ∞ RP2 := by
 refine isManifold_of_contDiffOn (I := 𝓡 2) (n := ∞) (M := RP2) ?_
 intro e e' he he'
 simp only [atlas] at he he'
 rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
 all_goals
   simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
     contDiffOn_rp2_trans _ _
noncomputable def veroneseInChart (k : Fin 3) (u : E2) : E4 :=
 let v := chartLift k u
 let s := 1 + u 0 ^ 2 + u 1 ^ 2
 mk4 (v 0 * v 1 / s) (v 0 * v 2 / s) (v 1 * v 2 / s) ((v 0 ^ 2 + 2 * v 1 ^ 2) / s)
lemma veronese_comp_chartInv (k : Fin 3) (u : E2) :
   veronese ((rp2Chart k).symm u) = veroneseInChart k u := by
 have hs : ‖chartLift k u‖ ^ 2 = 1 + u 0 ^ 2 + u 1 ^ 2 := by
   rw [norm_sq_e3]
   fin_cases k <;> simp [chartLift] <;> ring
 have hnpos : ‖chartLift k u‖ ≠ 0 := norm_ne_zero_iff.mpr (chartLift_ne_zero k u)
 change veroneseS2 (‖chartLift k u‖⁻¹ • chartLift k u) = veroneseInChart k u
 apply e4_ext
 · simp only [veroneseS2, veroneseInChart, mk4_0, PiLp.smul_apply, smul_eq_mul, <- hs]; field_simp
 · simp only [veroneseS2, veroneseInChart, mk4_1, PiLp.smul_apply, smul_eq_mul, <- hs]; field_simp
 · simp only [veroneseS2, veroneseInChart, mk4_2, PiLp.smul_apply, smul_eq_mul, <- hs]; field_simp
 · simp only [veroneseS2, veroneseInChart, mk4_3, PiLp.smul_apply, smul_eq_mul, <- hs]; field_simp
lemma contDiff_veroneseInChart (k : Fin 3) : ContDiff ℝ ∞ (veroneseInChart k) := by
 have hs_pos : ∀ u : E2, 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := fun u => by nlinarith
 have hv : ∀ m : Fin 3, ContDiff ℝ ∞ (fun u : E2 => (chartLift k u).ofLp m) := by
   intro m; fin_cases k <;> fin_cases m <;> simp [chartLift] <;> fun_prop
 have hs : ContDiff ℝ ∞ (fun u : E2 => 1 + u 0 ^ 2 + u 1 ^ 2) := by fun_prop
 apply contDiff_e_of_coords
 intro i
 fin_cases i
 · exact ((hv 0).mul (hv 1)).div hs hs_pos
 · exact ((hv 0).mul (hv 2)).div hs hs_pos
 · exact ((hv 1).mul (hv 2)).div hs hs_pos
 · exact (((hv 0).pow 2).add (contDiff_const.mul ((hv 1).pow 2))).div hs hs_pos
lemma injective_fderiv_veroneseInChart (k : Fin 3) (u : E2) :
   Function.Injective (fderiv ℝ (veroneseInChart k) u) := by
 set a := u 0
 set b := u 1
 set s := 1 + a ^ 2 + b ^ 2
 have hs : 0 < s := by dsimp [s]; positivity
 have hs0 : s ≠ 0 := ne_of_gt hs
 have hderiv : ∀ (w : E2) (i : Fin 4),
     HasDerivAt (fun t : ℝ => (veroneseInChart k (u + t • w)).ofLp i)
       ((fderiv ℝ (veroneseInChart k) u w).ofLp i) 0 := by
   intro w i
   have hdiff : HasFDerivAt (veroneseInChart k) (fderiv ℝ (veroneseInChart k) u) u :=
     ((contDiff_veroneseInChart k).differentiable (by simp) u).hasFDerivAt
   have hcoord : HasFDerivAt (fun x : E2 => (veroneseInChart k x).ofLp i)
       ((EuclideanSpace.proj i).comp (fderiv ℝ (veroneseInChart k) u)) u := by
     simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp u hdiff
   have hline : HasDerivAt (fun t : ℝ => u + t • w) w (0 : ℝ) := by
     have h1 : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) (0 : ℝ) :=
       (hasDerivAt_id (0 : ℝ)).smul_const w
     simpa using h1.const_add u
   have hu0 : u + (0 : ℝ) • w = u := by simp
   have hcoord' : HasFDerivAt (fun x : E2 => (veroneseInChart k x).ofLp i)
       ((EuclideanSpace.proj i).comp (fderiv ℝ (veroneseInChart k) u)) (u + (0 : ℝ) • w) := by
     rwa [hu0]
   exact hcoord'.comp_hasDerivAt (0 : ℝ) hline
 rw [injective_iff_map_eq_zero]
 intro w hw
 set p := w 0
 set q := w 1
 have h0 : (fderiv ℝ (veroneseInChart k) u w).ofLp 0 = 0 := by rw [hw]; rfl
 have h1 : (fderiv ℝ (veroneseInChart k) u w).ofLp 1 = 0 := by rw [hw]; rfl
 have h2 : (fderiv ℝ (veroneseInChart k) u w).ofLp 2 = 0 := by rw [hw]; rfl
 have h3 : (fderiv ℝ (veroneseInChart k) u w).ofLp 3 = 0 := by rw [hw]; rfl
 have hda : HasDerivAt (fun t : ℝ => a + t * p) p 0 := by
   simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p).const_add a
 have hdb : HasDerivAt (fun t : ℝ => b + t * q) q 0 := by
   simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add b
 have hda2 : HasDerivAt (fun t : ℝ => (a + t * p) ^ 2) (2 * a * p) 0 := by
   have h := hda.pow 2
   have heq : (2 : ℕ) * (a + 0 * p) ^ (2 - 1) * p = 2 * a * p := by norm_num
   rwa [heq] at h
 have hdb2 : HasDerivAt (fun t : ℝ => (b + t * q) ^ 2) (2 * b * q) 0 := by
   have h := hdb.pow 2
   have heq : (2 : ℕ) * (b + 0 * q) ^ (2 - 1) * q = 2 * b * q := by norm_num
   rwa [heq] at h
 have hds : HasDerivAt (fun t : ℝ => 1 + (a + t * p) ^ 2 + (b + t * q) ^ 2)
     (2 * a * p + 2 * b * q) 0 := (hda2.const_add 1).add hdb2
 have hs_val : (1 : ℝ) + (a + 0 * p) ^ 2 + (b + 0 * q) ^ 2 = s := by dsimp [s]; ring
 have hdiv_zero : ∀ {g : ℝ -> ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (i : Fin 4)
     (heq : ∀ t, (veroneseInChart k (u + t • w)).ofLp i =
       g t / (1 + (a + t * p) ^ 2 + (b + t * q) ^ 2))
     (hi : (fderiv ℝ (veroneseInChart k) u w).ofLp i = 0),
     g' * s - g 0 * (2 * a * p + 2 * b * q) = 0 := by
   intro g g' hg i heq hi
   have hd : HasDerivAt (fun t : ℝ => g t / (1 + (a + t * p) ^ 2 + (b + t * q) ^ 2))
       ((g' * (1 + (a + 0 * p) ^ 2 + (b + 0 * q) ^ 2) - g 0 * (2 * a * p + 2 * b * q)) /
         (1 + (a + 0 * p) ^ 2 + (b + 0 * q) ^ 2) ^ 2) 0 :=
     hg.div hds (by rw [hs_val]; exact hs0)
   have hd' : HasDerivAt (fun t : ℝ => (veroneseInChart k (u + t • w)).ofLp i)
       ((g' * s - g 0 * (2 * a * p + 2 * b * q)) / s ^ 2) 0 := by
     rw [hs_val] at hd
     exact hd.congr_of_eventuallyEq (Eventually.of_forall heq)
   have huniq := hd'.unique (hderiv w i)
   rw [hi] at huniq
   exact (div_eq_zero_iff.mp huniq).resolve_right (pow_ne_zero 2 hs0)
 have elim_ab : ∀ (eA : p * s - a * (2 * a * p + 2 * b * q) = 0)
     (eB : q * s - b * (2 * a * p + 2 * b * q) = 0),
     (p = 0 /\ q = 0) \/ (a ^ 2 + b ^ 2 = 1 /\ p = (a * p + b * q) * a /\ q = (a * p + b * q) * b) := by
   intro eA eB
   by_cases hunit : a ^ 2 + b ^ 2 = 1
   · right
     have hs2 : s = 2 := by dsimp [s]; linarith
     rw [hs2] at eA eB
     exact ⟨hunit, by linarith, by linarith⟩
   · left
     have hcomb : (1 - a ^ 2 - b ^ 2) * (a * p + b * q) = 0 := by
       have hid : a * (p * s - a * (2 * a * p + 2 * b * q)) + b * (q * s - b * (2 * a * p + 2 * b * q)) =
           (1 - a ^ 2 - b ^ 2) * (a * p + b * q) := by
         dsimp [s]; ring
       rw [eA, eB] at hid; linarith
     have hapbq : a * p + b * q = 0 :=
       (mul_eq_zero.mp hcomb).resolve_left (fun h => hunit (by linarith))
     have hp0 : p * s = 0 := by
       have : 2 * a * p + 2 * b * q = 0 := by linarith
       rw [this, mul_zero, sub_zero] at eA; exact eA
     have hq0 : q * s = 0 := by
       have : 2 * a * p + 2 * b * q = 0 := by linarith
       rw [this, mul_zero, sub_zero] at eB; exact eB
     exact ⟨(mul_eq_zero.mp hp0).resolve_right hs0, (mul_eq_zero.mp hq0).resolve_right hs0⟩
 fin_cases k
 ·
   have f0 := hdiv_zero hda 0 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h0
   have f1 := hdiv_zero hdb 1 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h1
   have f2 := hdiv_zero (hda.mul hdb) 2 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h2
   have hnum3 : HasDerivAt (fun t : ℝ => 1 + 2 * (a + t * p) ^ 2) (4 * a * p) 0 := by
     have h := (hda2.const_mul 2).const_add 1
     have heq : 2 * (2 * a * p) = 4 * a * p := by ring
     rwa [heq] at h
   have f3 := hdiv_zero hnum3 3 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h3
   rcases elim_ab (by simpa using f0) (by simpa using f1) with ⟨hp0, hq0⟩ | ⟨hunit, hp_eq, hq_eq⟩
   · exact e2_ext hp0 hq0
   · set r := a * p + b * q
     have hs2 : s = 2 := by dsimp [s]; linarith
     have h2r : 2 * a * p + 2 * b * q = 2 * r := by dsimp [r]; ring
     have hf2 : 2 * a * b * r = 0 := by
       simp only [Pi.mul_apply, zero_mul, add_zero] at f2
       rw [hs2, h2r, hp_eq, hq_eq] at f2
       linarith
     have hf3 : 2 * (2 * a ^ 2 - 1) * r = 0 := by
       simp only [zero_mul, add_zero] at f3
       rw [hs2, h2r, hp_eq] at f3
       linarith
     have hr0 : r = 0 := by
       by_contra hr
       have hab0 : a * b = 0 := by
         have : (2 * a * b) * r = 0 := by linarith
         linarith [(mul_eq_zero.mp this).resolve_right hr]
       have ha2 : 2 * a ^ 2 - 1 = 0 := by
         have : (2 * (2 * a ^ 2 - 1)) * r = 0 := by linarith
         linarith [(mul_eq_zero.mp this).resolve_right hr]
       have : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
       nlinarith [hab0, ha2, hunit]
     exact e2_ext (by change p = 0; rw [hp_eq, hr0, zero_mul])
       (by change q = 0; rw [hq_eq, hr0, zero_mul])
 ·
   have f0 := hdiv_zero hda 0 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h0
   have f2 := hdiv_zero hdb 2 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h2
   have hnum3 : HasDerivAt (fun t : ℝ => (a + t * p) ^ 2 + 2) (2 * a * p) 0 := hda2.add_const 2
   have f3 := hdiv_zero hnum3 3 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h3
   rcases elim_ab (by simpa using f0) (by simpa using f2) with ⟨hp0, hq0⟩ | ⟨hunit, hp_eq, hq_eq⟩
   · exact e2_ext hp0 hq0
   · set r := a * p + b * q
     have hs2 : s = 2 := by dsimp [s]; linarith
     have h2r : 2 * a * p + 2 * b * q = 2 * r := by dsimp [r]; ring
     have hf3 : 2 * (a ^ 2 - 2) * r = 0 := by
       simp only [zero_mul, add_zero] at f3
       rw [hs2, h2r, hp_eq] at f3
       linarith
     have hr0 : r = 0 := by
       have hne : 2 * (a ^ 2 - 2) ≠ 0 := by nlinarith [sq_nonneg b]
       exact (mul_eq_zero.mp hf3).resolve_left hne
     exact e2_ext (by change p = 0; rw [hp_eq, hr0, zero_mul])
       (by change q = 0; rw [hq_eq, hr0, zero_mul])
 ·
   have f1 := hdiv_zero hda 1 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h1
   have f2 := hdiv_zero hdb 2 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h2
   have hnum3 : HasDerivAt (fun t : ℝ => (a + t * p) ^ 2 + 2 * (b + t * q) ^ 2)
       (2 * a * p + 4 * b * q) 0 := by
     have h := hda2.add (hdb2.const_mul 2)
     have heq : 2 * a * p + 2 * (2 * b * q) = 2 * a * p + 4 * b * q := by ring
     rwa [heq] at h
   have f3 := hdiv_zero hnum3 3 (fun t => by simp [veroneseInChart, chartLift, a, b, p, q]) h3
   rcases elim_ab (by simpa using f1) (by simpa using f2) with ⟨hp0, hq0⟩ | ⟨hunit, hp_eq, hq_eq⟩
   · exact e2_ext hp0 hq0
   · set r := a * p + b * q
     have hs2 : s = 2 := by dsimp [s]; linarith
     have h2r : 2 * a * p + 2 * b * q = 2 * r := by dsimp [r]; ring
     have hf3 : 2 * (a ^ 2 + 2 * b ^ 2) * r = 0 := by
       simp only [zero_mul, add_zero] at f3
       rw [hs2, h2r, hp_eq, hq_eq] at f3
       linarith
     have hr0 : r = 0 := by
       have hne : 2 * (a ^ 2 + 2 * b ^ 2) ≠ 0 := by nlinarith [sq_nonneg b]
       exact (mul_eq_zero.mp hf3).resolve_left hne
     exact e2_ext (by change p = 0; rw [hp_eq, hr0, zero_mul])
       (by change q = 0; rw [hq_eq, hr0, zero_mul])
lemma mem_maximalAtlas_E4 (c : OpenPartialHomeomorph E4 E4)
   (hc : ContDiffOn ℝ ∞ c c.source) (hcs : ContDiffOn ℝ ∞ c.symm c.target) :
   c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ E4 := by
 intro e' he'
 have heq : e' = OpenPartialHomeomorph.refl E4 := by simpa [atlas] using he'
 subst heq
 constructor
 · change c.symm ≫ₕ OpenPartialHomeomorph.refl E4 ∈ contDiffGroupoid ∞ (𝓡 4)
   simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
   refine ⟨?_, ?_⟩
   · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hcs
   · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hc
 · change (OpenPartialHomeomorph.refl E4).symm ≫ₕ c ∈ contDiffGroupoid ∞ (𝓡 4)
   simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
   refine ⟨?_, ?_⟩
   · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hc
   · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hcs
lemma isImmersionAt_veronese {k : Fin 3} {p : RP2} (hp : p ∈ (rp2Chart k).source) :
   IsImmersionAtOfComplement E2 (𝓡 2) (𝓡 4) ∞ veronese p := by
 set u₀ : E2 := rp2Chart k p
 set g : E2 -> E4 := veroneseInChart k
 have hg : ContDiff ℝ ∞ g := contDiff_veroneseInChart k
 have hinj : Function.Injective (fderiv ℝ g u₀) := injective_fderiv_veroneseInChart k u₀
 set L : E2 →L[ℝ] E4 := fderiv ℝ g u₀
 have hrank : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 := by
   rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
 obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range L.toLinearMap)
 have hWdim : Module.finrank ℝ W = 2 := by
   have hsum := Submodule.finrank_add_eq_of_isCompl hW
   rw [hrank, finrank_euclideanSpace_fin] at hsum
   omega
 have heqW : E2 ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq E2 W (by rw [finrank_euclideanSpace_fin, hWdim])
 let K : E2 →L[ℝ] E4 := (W.subtype.comp heqW.toLinearMap).toContinuousLinearMap
 let Ψ : E2 × E2 -> E4 := fun z => g z.1 + K z.2
 let DΨ : (E2 × E2) →L[ℝ] E4 := L.coprod K
 have hDΨ_inj : Function.Injective DΨ := by
   intro z₁ z₂ hz
   have hsub : L (z₁.1 - z₂.1) + K (z₁.2 - z₂.2) = 0 := by
     have : DΨ (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
     simpa [DΨ] using this
   have hmem : L (z₁.1 - z₂.1) = -K (z₁.2 - z₂.2) := eq_neg_of_add_eq_zero_left hsub
   have hbot : L (z₁.1 - z₂.1) ∈ LinearMap.range L.toLinearMap ⊓ W := by
     refine ⟨⟨z₁.1 - z₂.1, rfl⟩, ?_⟩
     rw [hmem]
     exact W.neg_mem (heqW (z₁.2 - z₂.2)).2
   rw [hW.inf_eq_bot, Submodule.mem_bot] at hbot
   have h1 : z₁.1 = z₂.1 := sub_eq_zero.mp (hinj (by rw [hbot, map_zero]))
   have hK0 : K (z₁.2 - z₂.2) = 0 := by rw [hbot, zero_add] at hsub; exact hsub
   have h2 : z₁.2 = z₂.2 := by
     have : heqW (z₁.2 - z₂.2) = 0 := Subtype.ext hK0
     exact sub_eq_zero.mp (heqW.injective (by rw [this, map_zero]))
   exact Prod.ext h1 h2
 have hDΨ_bij : Function.Bijective DΨ :=
   ⟨hDΨ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp) |>.mp hDΨ_inj⟩
 let eDΨ : (E2 × E2) ≃L[ℝ] E4 :=
   (LinearEquiv.ofBijective DΨ.toLinearMap hDΨ_bij).toContinuousLinearEquiv
 have hΨ_cd : ContDiff ℝ ∞ Ψ := (hg.comp contDiff_fst).add (K.contDiff.comp contDiff_snd)
 let pt0 : E2 × E2 := (u₀, (0 : E2))
 have hΨ_fderiv : HasFDerivAt Ψ (eDΨ : (E2 × E2) →L[ℝ] E4) pt0 := by
   have h1 : HasFDerivAt (fun z : E2 × E2 => g z.1)
       (L.comp (ContinuousLinearMap.fst ℝ E2 E2)) pt0 := by
     simpa [Function.comp_def] using
       ((hg.differentiable (by simp) u₀).hasFDerivAt.comp pt0 (hasFDerivAt_fst (𝕜 := ℝ) (p := pt0)))
   have h2 : HasFDerivAt (fun z : E2 × E2 => K z.2)
       (K.comp (ContinuousLinearMap.snd ℝ E2 E2)) pt0 := by
     simpa [Function.comp_def] using
       (K.hasFDerivAt.comp pt0 (hasFDerivAt_snd (𝕜 := ℝ) (p := pt0)))
   have hsum : (eDΨ : (E2 × E2) →L[ℝ] E4) =
       L.comp (ContinuousLinearMap.fst ℝ E2 E2) + K.comp (ContinuousLinearMap.snd ℝ E2 E2) := by
     apply ContinuousLinearMap.ext
     rintro ⟨a, b⟩
     simp [eDΨ, DΨ]
   rw [hsum]
   exact h1.add h2
 have hΨ_strict : HasStrictFDerivAt Ψ (eDΨ : (E2 × E2) →L[ℝ] E4) pt0 :=
   hΨ_cd.contDiffAt.hasStrictFDerivAt' hΨ_fderiv (by simp)
 let Ψ_loc0 := hΨ_strict.toOpenPartialHomeomorph Ψ
 let S : Set (E2 × E2) :=
   {z | z ∈ Ψ_loc0.source /\ ‖(eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (fderiv ℝ Ψ z) -
     ContinuousLinearMap.id ℝ (E2 × E2)‖ < 1}
 have hS_open : IsOpen S := by
   have hfcont : Continuous (fun z => fderiv ℝ Ψ z) :=
     hΨ_cd.continuous_fderiv (by simp)
   have hnorm_cont : Continuous (fun z => ‖(eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (fderiv ℝ Ψ z) -
       ContinuousLinearMap.id ℝ (E2 × E2)‖) := by
     have hcomp : Continuous (fun z => (eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (fderiv ℝ Ψ z)) :=
       (ContinuousLinearMap.compL ℝ (E2 × E2) E4 (E2 × E2) (eDΨ.symm : E4 →L[ℝ] E2 × E2)).continuous.comp hfcont
     exact (hcomp.sub continuous_const).norm
   exact Ψ_loc0.open_source.inter (isOpen_lt hnorm_cont continuous_const)
 have hpt0_S : pt0 ∈ S := by
   refine ⟨hΨ_strict.mem_toOpenPartialHomeomorph_source, ?_⟩
   rw [hΨ_fderiv.fderiv]
   have hcomp : (eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (eDΨ : (E2 × E2) →L[ℝ] E4) =
       ContinuousLinearMap.id ℝ (E2 × E2) := by
     apply ContinuousLinearMap.ext; intro x; simp
   rw [hcomp, sub_self, norm_zero]
   norm_num
 let Ψ_loc := Ψ_loc0.restrOpen S hS_open
 let codC : OpenPartialHomeomorph E4 E4 :=
   Ψ_loc.symm.trans eDΨ.toHomeomorph.toOpenPartialHomeomorph
 let U : Set E2 := {u | (u, (0 : E2)) ∈ Ψ_loc.source}
 have hU_open : IsOpen U :=
   Ψ_loc.open_source.preimage (continuous_id.prodMk continuous_const)
 have hu₀_mem : u₀ ∈ U := ⟨hΨ_strict.mem_toOpenPartialHomeomorph_source, hpt0_S⟩
 let domOpen : Set RP2 := (rp2Chart k).source ∩ (rp2Chart k) ⁻¹' U
 have hdomOpen : IsOpen domOpen :=
   (rp2Chart k).continuousOn_toFun.isOpen_inter_preimage (rp2Chart k).open_source hU_open
 let domC : OpenPartialHomeomorph RP2 E2 := (rp2Chart k).restrOpen domOpen hdomOpen
 have hΨ_pt0 : Ψ_loc pt0 = veronese p := by
   change Ψ (u₀, 0) = veronese p
   simp only [Ψ, map_zero, add_zero, g, <- veronese_comp_chartInv k u₀, u₀]
   rw [(rp2Chart k).left_inv hp]
 have hmem_tgt : veronese p ∈ Ψ_loc.target := by
   rw [<- hΨ_pt0]
   exact Ψ_loc.map_source hu₀_mem
 have hp_dom : p ∈ domC.source := ⟨hp, ⟨hp, hu₀_mem⟩⟩
 have hfp_cod : veronese p ∈ codC.source := ⟨hmem_tgt, mem_univ _⟩
 have hdom_max : domC ∈ IsManifold.maximalAtlas (𝓡 2) ∞ RP2 := by
   have hch_atlas : rp2Chart k ∈ atlas E2 RP2 := by
     change rp2Chart k ∈ ({rp2Chart 0, rp2Chart 1, rp2Chart 2} : Set _)
     fin_cases k <;> simp
   have hch : rp2Chart k ∈ IsManifold.maximalAtlas (𝓡 2) ∞ RP2 :=
     StructureGroupoid.subset_maximalAtlas _ hch_atlas
   have hrestr : (rp2Chart k).restr domOpen ∈ IsManifold.maximalAtlas (𝓡 2) ∞ RP2 :=
     restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 2)) hch hdomOpen
   have hEq : domC = (rp2Chart k).restr domOpen := by
     ext x
     · rfl
     · rfl
     · simp [domC, hdomOpen.interior_eq]
   rwa [hEq]
 have hcod_max : codC ∈ IsManifold.maximalAtlas (𝓡 4) ∞ E4 := by
   apply mem_maximalAtlas_E4
   · have hsymm : ContDiffOn ℝ ∞ Ψ_loc.symm Ψ_loc.target := by
       intro y hy
       set z := Ψ_loc.symm y
       have hz_src : z ∈ Ψ_loc.source := Ψ_loc.map_target hy
       have hzS : z ∈ S := hz_src.2
       have hlt : ‖(eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (fderiv ℝ Ψ z) -
           ContinuousLinearMap.id ℝ (E2 × E2)‖ < 1 := hzS.2
       have hinj_z : Function.Injective (fderiv ℝ Ψ z) := by
         rw [injective_iff_map_eq_zero]
         intro v hv
         by_contra hv0
         have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
         have h1 : ((eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (fderiv ℝ Ψ z) -
             ContinuousLinearMap.id ℝ (E2 × E2)) v = -v := by
           simp [hv]
         have h2 : ‖v‖ <= ‖(eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (fderiv ℝ Ψ z) -
             ContinuousLinearMap.id ℝ (E2 × E2)‖ * ‖v‖ := by
           simpa [h1] using ContinuousLinearMap.le_opNorm
             ((eDΨ.symm : E4 →L[ℝ] E2 × E2).comp (fderiv ℝ Ψ z) - ContinuousLinearMap.id ℝ (E2 × E2)) v
         nlinarith
       have hbij_z : Function.Bijective (fderiv ℝ Ψ z) :=
         ⟨hinj_z, LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp) |>.mp hinj_z⟩
       let ez : (E2 × E2) ≃L[ℝ] E4 :=
         (LinearEquiv.ofBijective (fderiv ℝ Ψ z).toLinearMap hbij_z).toContinuousLinearEquiv
       have hfd_z : HasFDerivAt Ψ_loc (ez : (E2 × E2) →L[ℝ] E4) z :=
         (hΨ_cd.differentiable (by simp) z).hasFDerivAt
       exact (Ψ_loc.contDiffAt_symm hy hfd_z hΨ_cd.contDiffAt).contDiffWithinAt
     exact eDΨ.contDiff.comp_contDiffOn (hsymm.mono (fun y hy => hy.1))
   · exact hΨ_cd.comp eDΨ.symm.contDiff |>.contDiffOn
 refine IsImmersionAtOfComplement.mk_of_charts eDΨ domC codC hp_dom hfp_cod hdom_max hcod_max ?_ ?_
 · intro q hq
   have hq_src : q ∈ (rp2Chart k).source := hq.1
   have hqu : rp2Chart k q ∈ U := hq.2.2
   have hΨ_q : Ψ_loc (rp2Chart k q, 0) = veronese q := by
     change Ψ (rp2Chart k q, 0) = veronese q
     simp only [Ψ, map_zero, add_zero, g, <- veronese_comp_chartInv k (rp2Chart k q)]
     rw [(rp2Chart k).left_inv hq_src]
   refine ⟨?_, mem_univ _⟩
   rw [<- hΨ_q]
   exact Ψ_loc.map_source hqu
 · intro u hu
   have hu_tgt : u ∈ domC.target := by simpa [OpenPartialHomeomorph.extend] using hu
   have hu_dom : domC.symm u ∈ domC.source := domC.map_target hu_tgt
   have huU : u ∈ U := by
     have h1 : (rp2Chart k).symm u ∈ domOpen := hu_dom.2
     simpa [(rp2Chart k).right_inv (mem_univ u)] using h1.2
   change eDΨ (Ψ_loc.symm (veronese ((rp2Chart k).symm u))) = eDΨ (u, 0)
   have hΨ_u : Ψ_loc (u, 0) = veronese ((rp2Chart k).symm u) := by
     change Ψ (u, 0) = _
     simp [Ψ, g, veronese_comp_chartInv]
   rw [<- hΨ_u, Ψ_loc.left_inv huU]
lemma isSmoothEmbedding_veronese : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ veronese := by
 refine ⟨?_, isEmbedding_veronese⟩
 have hcomp : IsImmersionOfComplement E2 (𝓡 2) (𝓡 4) ∞ veronese := by
   intro p
   obtain ⟨k, hk⟩ := rp2_covered p
   exact isImmersionAt_veronese hk
 exact hcomp.isImmersion
structure LiftedData where
 F : E3 -> E3
 H : E3 -> ℝ
 N : E3 -> E3
 F_even : ∀ v, F (-v) = F v
 H_even : ∀ v, H (-v) = H v
 F_scale : ∀ c : ℝ, 0 < c -> ∀ v, F (c • v) = F v
 H_scale : ∀ c : ℝ, 0 < c -> ∀ v, H (c • v) = H v
 F_smooth : ContDiffOn ℝ ∞ F ({(0 : E3)}ᶜ)
 H_smooth : ContDiffOn ℝ ∞ H ({(0 : E3)}ᶜ)
 sep : ∀ x y : E3, x ∈ S2 -> y ∈ S2 -> F x = F y -> H x = H y -> x = y \/ x = -y
 F_imm : ∀ x : E3, x ∈ S2 -> ∀ w : E3, inner ℝ x w = 0 -> fderiv ℝ F x w = 0 -> w = 0
 N_cont : ContinuousOn N S2
 N_unit : ∀ x : E3, x ∈ S2 -> ‖N x‖ = 1
 N_odd : ∀ x : E3, x ∈ S2 -> N (-x) = -N x
 N_orth : ∀ x : E3, x ∈ S2 -> ∀ w : E3, inner ℝ (N x) (fderiv ℝ F x w) = 0
 N_pos : ∀ x u w : E3, x ∈ S2 -> cross3 u w = x →
   0 < inner ℝ (cross3 (fderiv ℝ F x u) (fderiv ℝ F x w)) (N x)
noncomputable def gaussVec (A : E3 →L[ℝ] E3) (x : E3) : E3 :=
 let e0 := mk3 1 0 0
 let e1 := mk3 0 1 0
 let e2 := mk3 0 0 1
 x 0 • cross3 (A e1) (A e2) + x 1 • cross3 (A e2) (A e0) + x 2 • cross3 (A e0) (A e1)
lemma cross3_A_eq_gaussVec (A : E3 →L[ℝ] E3) (u w : E3) :
   cross3 (A u) (A w) = gaussVec A (cross3 u w) := by
 have hu : u = u 0 • mk3 1 0 0 + u 1 • mk3 0 1 0 + u 2 • mk3 0 0 1 := by
   apply e3_ext <;> simp
 have hw : w = w 0 • mk3 1 0 0 + w 1 • mk3 0 1 0 + w 2 • mk3 0 0 1 := by
   apply e3_ext <;> simp
 have hAu : A u = u 0 • A (mk3 1 0 0) + u 1 • A (mk3 0 1 0) + u 2 • A (mk3 0 0 1) := by
   conv_lhs => rw [hu]; simp [map_add, map_smul]
 have hAw : A w = w 0 • A (mk3 1 0 0) + w 1 • A (mk3 0 1 0) + w 2 • A (mk3 0 0 1) := by
   conv_lhs => rw [hw]; simp [map_add, map_smul]
 rw [hAu, hAw]
 apply e3_ext <;> simp [cross3, gaussVec] <;> ring
lemma exists_frame_S2 (x : E3) (hx : x ∈ S2) :
   ∃ u w : E3, ‖u‖ = 1 /\ ‖w‖ = 1 /\ inner ℝ x u = 0 /\ inner ℝ x w = 0 ∧
     inner ℝ u w = 0 /\ cross3 u w = x := by
 have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := (mem_S2_iff x).mp hx
 by_cases hxy : x 0 = 0 /\ x 1 = 0
 · rcases hxy with ⟨h0, h1⟩
   have h2 : x 2 ^ 2 = 1 := by nlinarith
   refine ⟨mk3 1 0 0, mk3 0 (x 2) 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
   · have : ‖mk3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_e3]; simp
     nlinarith [norm_nonneg (mk3 1 0 0)]
   · have : ‖mk3 0 (x 2) 0‖ ^ 2 = 1 := by rw [norm_sq_e3]; simp [h2]
     nlinarith [norm_nonneg (mk3 0 (x 2) 0)]
   · simp [inner_e3, h0]
   · simp [inner_e3, h1]
   · simp [inner_e3]
   · apply e3_ext <;> simp [cross3, h0, h1]
 · set r2 := x 0 ^ 2 + x 1 ^ 2
   have hr2_pos : 0 < r2 := by
     dsimp [r2]
     by_contra hle
     have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
     have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
     exact hxy ⟨h0, h1⟩
   set r := Real.sqrt r2
   have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
   have hr_sq : r ^ 2 = r2 := Real.sq_sqrt (le_of_lt hr2_pos)
   have hr0 : r ≠ 0 := ne_of_gt hr_pos
   let u := mk3 (-x 1 / r) (x 0 / r) 0
   let w := cross3 x u
   have hu_sq : ‖u‖ ^ 2 = 1 := by
     rw [norm_sq_e3]; simp only [u, mk3_0, mk3_1, mk3_2]
     have : (-x 1 / r) ^ 2 + (x 0 / r) ^ 2 + 0 ^ 2 = (x 0 ^ 2 + x 1 ^ 2) / r ^ 2 := by ring
     rw [this, hr_sq]; exact div_self (ne_of_gt hr2_pos)
   have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
   have hxu : inner ℝ x u = 0 := by
     simp only [inner_e3, u, mk3_0, mk3_1, mk3_2]; ring
   have hx_norm : ‖x‖ = 1 := by have := Metric.mem_sphere.mp hx; rwa [dist_zero_right] at this
   have hw_sq : ‖w‖ ^ 2 = 1 := by
     rw [norm_sq_cross3, hxu, hx_norm, hu_norm]; norm_num
   have hw_norm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
   have hxw : inner ℝ x w = 0 := by
     rw [real_inner_comm]; exact inner_cross3_left x u
   have huw : inner ℝ u w = 0 := by
     rw [real_inner_comm]; exact inner_cross3_right x u
   have hcross : cross3 u w = x := by
     have hr2_ne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := ne_of_gt hr2_pos
     apply e3_ext <;> simp only [w, u, cross3, mk3_0, mk3_1, mk3_2, zero_mul, mul_zero, sub_zero, zero_sub]
     · have h1 : (x 0 / r) * (x 0 * (x 0 / r) - x 1 * (-x 1 / r)) =
           x 0 * (x 0 ^ 2 + x 1 ^ 2) / r ^ 2 := by ring
       rw [h1, hr_sq]; dsimp [r2]; exact mul_div_cancel_right₀ _ hr2_ne
     · have h1 : -((-x 1 / r) * (x 0 * (x 0 / r) - x 1 * (-x 1 / r))) =
           x 1 * (x 0 ^ 2 + x 1 ^ 2) / r ^ 2 := by ring
       rw [h1, hr_sq]; dsimp [r2]; exact mul_div_cancel_right₀ _ hr2_ne
     · have h1 : (-x 1 / r) * (x 2 * (-x 1 / r)) - (x 0 / r) * -(x 2 * (x 0 / r)) =
           x 2 * (x 0 ^ 2 + x 1 ^ 2) / r ^ 2 := by ring
       rw [h1, hr_sq]; dsimp [r2]; exact mul_div_cancel_right₀ _ hr2_ne
   exact ⟨u, w, hu_norm, hw_norm, hxu, hxw, huw, hcross⟩
lemma gaussVec_ne_zero {A : E3 →L[ℝ] E3} {x : E3} (hx : x ∈ S2)
   (hinj : ∀ w : E3, inner ℝ x w = 0 -> A w = 0 -> w = 0) :
   gaussVec A x ≠ 0 := by
 obtain ⟨u, w, hu, hw, hxu, hxw, huw, hcross⟩ := exists_frame_S2 x hx
 rw [<- hcross, <- cross3_A_eq_gaussVec]
 intro h0
 have hsq : ‖A u‖ ^ 2 * ‖A w‖ ^ 2 - (inner ℝ (A u) (A w)) ^ 2 = 0 := by
   rw [<- norm_sq_cross3, h0, norm_zero]; norm_num
 have hAu0 : A u ≠ 0 := fun h => by
   have := hinj u hxu h; rw [this, norm_zero] at hu; norm_num at hu
 have hAw0 : A w ≠ 0 := fun h => by
   have := hinj w hxw h; rw [this, norm_zero] at hw; norm_num at hw
 set c := inner ℝ (A u) (A w) / ‖A u‖ ^ 2
 have hdiff_sq : ‖A (w - c • u)‖ ^ 2 = 0 := by
   rw [map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
     inner_smul_right, real_inner_comm (A u) (A w)]
   have hnu : ‖A u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hAu0)
   dsimp [c]; field_simp [hnu]; linarith
 have hzero : A (w - c • u) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
 have horth : inner ℝ x (w - c • u) = 0 := by
   rw [inner_sub_right, inner_smul_right, hxw, hxu]; ring
 have hwcu : w - c • u = 0 := hinj _ horth hzero
 have hinner_w : inner ℝ w (w - c • u) = 1 := by
   rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, real_inner_comm, huw]
   ring
 rw [hwcu, inner_zero_right] at hinner_w
 norm_num at hinner_w
lemma inner_gaussVec_apply {A : E3 →L[ℝ] E3} {x : E3} (hx : x ∈ S2) (hAx : A x = 0) (z : E3) :
   inner ℝ (gaussVec A x) (A z) = 0 := by
 obtain ⟨u, w, hu, hw, hxu, hxw, huw, hcross⟩ := exists_frame_S2 x hx
 have hx_norm : ‖x‖ = 1 := by have := Metric.mem_sphere.mp hx; rwa [dist_zero_right] at this
 set a := inner ℝ z u
 set b := inner ℝ z w
 set c := inner ℝ z x
 have hz : z = a • u + b • w + c • x := by
   set r := z - (a • u + b • w + c • x)
   have hru : inner ℝ r u = 0 := by
     dsimp [r]
     rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
       inner_smul_left, real_inner_self_eq_norm_sq, hu, real_inner_comm u w, huw, hxu]
     simp [a]
   have hrw : inner ℝ r w = 0 := by
     dsimp [r]
     rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
       inner_smul_left, real_inner_self_eq_norm_sq, hw, huw, hxw]
     simp [b]
   have hrx : inner ℝ r x = 0 := by
     dsimp [r]
     rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
       inner_smul_left, real_inner_self_eq_norm_sq, hx_norm, real_inner_comm x u, hxu,
       real_inner_comm x w, hxw]
     simp [c]
   have hr_sq : ‖r‖ ^ 2 = 0 := by
     have hcr : cross3 r x = 0 := by
       have hbac : cross3 (cross3 u w) r = (inner ℝ u r) • w - (inner ℝ w r) • u := by
         apply e3_ext <;> simp [cross3, inner_e3] <;> ring
       rw [hcross, real_inner_comm r u, hru, real_inner_comm r w, hrw] at hbac
       simp only [zero_smul, sub_self] at hbac
       rw [cross3_anticomm r x, hbac, neg_zero]
     have hsq' := norm_sq_cross3 r x
     rw [hcr, norm_zero, hx_norm, hrx] at hsq'
     nlinarith
   exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hr_sq))
 rw [<- hcross, <- cross3_A_eq_gaussVec, hz]
 simp only [map_add, map_smul, hAx, smul_zero, add_zero, inner_add_right, inner_smul_right,
   inner_cross3_left, inner_cross3_right, mul_zero, add_zero]
noncomputable def ratioVec (k : Fin 3) (v : E3) : E2 :=
 match k with
 | 0 => mk2 (v 1 / v 0) (v 2 / v 0)
 | 1 => mk2 (v 0 / v 1) (v 2 / v 1)
 | 2 => mk2 (v 0 / v 2) (v 1 / v 2)
lemma contDiffAt_ratioVec (k : Fin 3) {v : E3} (hv : v k ≠ 0) :
   ContDiffAt ℝ ∞ (ratioVec k) v := by
 apply contDiffAt_e_of_coords
 intro i
 have hc : ∀ m : Fin 3, ContDiffAt ℝ ∞ (fun x : E3 => x.ofLp m) v := fun m =>
   (EuclideanSpace.proj m : E3 →L[ℝ] ℝ).contDiff.contDiffAt
 fin_cases k <;> fin_cases i
 · exact (hc 1).div (hc 0) hv
 · exact (hc 2).div (hc 0) hv
 · exact (hc 0).div (hc 1) hv
 · exact (hc 2).div (hc 1) hv
 · exact (hc 0).div (hc 2) hv
 · exact (hc 1).div (hc 2) hv
lemma fderiv_ratioVec_inj_on_perp (k : Fin 3) {x : E3} (hx : x ∈ S2) (hxk : x k ≠ 0) :
   ∀ w : E3, inner ℝ x w = 0 -> fderiv ℝ (ratioVec k) x w = 0 -> w = 0 := by
 intro w hxw hw0
 have hderiv : ∀ i : Fin 2,
     HasDerivAt (fun t : ℝ => (ratioVec k (x + t • w)).ofLp i)
       ((fderiv ℝ (ratioVec k) x w).ofLp i) 0 := by
   intro i
   have hcd := (contDiffAt_ratioVec k hxk).differentiableAt (by simp) |>.hasFDerivAt
   have hc : HasFDerivAt (fun v : E3 => (ratioVec k v).ofLp i)
       ((EuclideanSpace.proj i).comp (fderiv ℝ (ratioVec k) x)) (x + (0 : ℝ) • w) := by
     simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp x hcd
   have hl : HasDerivAt (fun t : ℝ => x + t • w) w (0 : ℝ) := by
     simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
   exact hc.comp_hasDerivAt (0 : ℝ) hl
 have hq : ∀ m : Fin 3, HasDerivAt (fun t : ℝ => x m + t * w m) (w m) 0 := fun m => by
   simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w m)).const_add (x m)
 have hratio_zero : ∀ (m : Fin 3) (i : Fin 2)
     (heq : ∀ t, (ratioVec k (x + t • w)).ofLp i = (x m + t * w m) / (x k + t * w k)),
     w m * x k = x m * w k := by
   intro m i heq
   have hd := ((hq m).div (hq k) (by simpa using hxk)).congr_of_eventuallyEq (Eventually.of_forall heq)
   have huniq := hd.unique (hderiv i)
   rw [hw0] at huniq
   have hnum : (w m * (x k + 0 * w k) - (x m + 0 * w m) * w k) / (x k + 0 * w k) ^ 2 = 0 := huniq
   have hz := (div_eq_zero_iff.mp hnum).resolve_right (by simpa using pow_ne_zero 2 hxk)
   linarith
 have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := (mem_S2_iff x).mp hx
 have hdot : x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0 := by rwa [inner_e3] at hxw
 fin_cases k
 · have hx0 : x 0 ≠ 0 := hxk
   have h1 : w 1 * x 0 = x 1 * w 0 := hratio_zero 1 0 (fun t => by simp [ratioVec])
   have h2 : w 2 * x 0 = x 2 * w 0 := hratio_zero 2 1 (fun t => by simp [ratioVec])
   have hw0_eq : w 0 = 0 := by
     have hid : w 0 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
         x 0 * (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) +
         x 1 * (x 1 * w 0 - w 1 * x 0) + x 2 * (x 2 * w 0 - w 2 * x 0) := by ring
     rw [hsq, hdot, h1, h2] at hid; linarith
   have hw1_eq : w 1 = 0 := (mul_eq_zero.mp (by rw [h1, hw0_eq, mul_zero])).resolve_right hx0
   have hw2_eq : w 2 = 0 := (mul_eq_zero.mp (by rw [h2, hw0_eq, mul_zero])).resolve_right hx0
   exact e3_ext hw0_eq hw1_eq hw2_eq
 · have hx1 : x 1 ≠ 0 := hxk
   have h0 : w 0 * x 1 = x 0 * w 1 := hratio_zero 0 0 (fun t => by simp [ratioVec])
   have h2 : w 2 * x 1 = x 2 * w 1 := hratio_zero 2 1 (fun t => by simp [ratioVec])
   have hw1_eq : w 1 = 0 := by
     have hid : w 1 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
         x 1 * (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) +
         x 0 * (x 0 * w 1 - w 0 * x 1) + x 2 * (x 2 * w 1 - w 2 * x 1) := by ring
     rw [hsq, hdot, h0, h2] at hid; linarith
   have hw0_eq : w 0 = 0 := (mul_eq_zero.mp (by rw [h0, hw1_eq, mul_zero])).resolve_right hx1
   have hw2_eq : w 2 = 0 := (mul_eq_zero.mp (by rw [h2, hw1_eq, mul_zero])).resolve_right hx1
   exact e3_ext hw0_eq hw1_eq hw2_eq
 · have hx2 : x 2 ≠ 0 := hxk
   have h0 : w 0 * x 2 = x 0 * w 2 := hratio_zero 0 0 (fun t => by simp [ratioVec])
   have h1 : w 1 * x 2 = x 1 * w 2 := hratio_zero 1 1 (fun t => by simp [ratioVec])
   have hw2_eq : w 2 = 0 := by
     have hid : w 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) =
         x 2 * (x 0 * w 0 + x 1 * w 1 + x 2 * w 2) +
         x 0 * (x 0 * w 2 - w 0 * x 2) + x 1 * (x 1 * w 2 - w 1 * x 2) := by ring
     rw [hsq, hdot, h0, h1] at hid; linarith
   have hw0_eq : w 0 = 0 := (mul_eq_zero.mp (by rw [h0, hw2_eq, mul_zero])).resolve_right hx2
   have hw1_eq : w 1 = 0 := (mul_eq_zero.mp (by rw [h1, hw2_eq, mul_zero])).resolve_right hx2
   exact e3_ext hw0_eq hw1_eq hw2_eq
noncomputable def extractLiftedData (e : RP2 -> E4) (he : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ e)
   (P : E4 →L[ℝ] E3) (hP : Function.Surjective P)
   (hImm : IsImmersion (𝓡 2) (𝓡 3) ∞ (P ∘ e)) : LiftedData := by
 have hker_ne : LinearMap.ker P.toLinearMap ≠ ⊥ := by
   intro hbot
   have hsum := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
   have hrange : LinearMap.range P.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hP
   rw [hrange, hbot, finrank_top, finrank_bot, finrank_euclideanSpace_fin,
     finrank_euclideanSpace_fin] at hsum
   omega
 have hv₀_ex := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
 let v₀ : E4 := Classical.choose hv₀_ex
 have hv₀_ker : v₀ ∈ LinearMap.ker P.toLinearMap := (Classical.choose_spec hv₀_ex).1
 have hv₀_ne : v₀ ≠ 0 := (Classical.choose_spec hv₀_ex).2
 have hPv₀ : P v₀ = 0 := hv₀_ker
 let basePt : RP2 := rp2Proj ⟨mk3 1 0 0, by rw [mem_S2_iff]; norm_num⟩
 let rp2OfVec : E3 -> RP2 := fun v => if hv : v = 0 then basePt else rp2Proj (normPos v hv)
 have hrp2_neg : ∀ v, rp2OfVec (-v) = rp2OfVec v := by
   intro v
   by_cases hv : v = 0
   · simp [rp2OfVec, hv]
   · have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
     simp only [rp2OfVec, hv, hnv, dite_false]
     rw [rp2Proj_eq_iff]
     right; simp [normPos]
 have hrp2_scale : ∀ c : ℝ, 0 < c -> ∀ v, rp2OfVec (c • v) = rp2OfVec v := by
   intro c hc v
   by_cases hv : v = 0
   · simp [rp2OfVec, hv]
   · have hcv : c • v ≠ 0 := smul_ne_zero (ne_of_gt hc) hv
     simp only [rp2OfVec, hv, hcv, dite_false]
     rw [rp2Proj_eq_iff]
     left
     simp only [normPos, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv_rev, smul_smul]
     rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), mul_one]
 have hrp2_chart : ∀ (k : Fin 3) (v : E3), v k ≠ 0 →
     rp2OfVec v = (rp2Chart k).symm (ratioVec k v) := by
   intro k v hvk
   have hv0 : v ≠ 0 := fun h => hvk (by rw [h]; rfl)
   simp only [rp2OfVec, hv0, dite_false]
   change rp2Proj (normPos v hv0) = chartInvFun k (ratioVec k v)
   rw [chartInvFun, rp2Proj_eq_iff]
   have hscale : chartLift k (ratioVec k v) = (v k)⁻¹ • v := by
     fin_cases k
     · have h0 : v 0 ≠ 0 := hvk
       apply e3_ext <;> simp [chartLift, ratioVec, div_eq_inv_mul, inv_mul_cancel₀ h0]
     · have h1 : v 1 ≠ 0 := hvk
       apply e3_ext <;> simp [chartLift, ratioVec, div_eq_inv_mul, inv_mul_cancel₀ h1]
     · have h2 : v 2 ≠ 0 := hvk
       apply e3_ext <;> simp [chartLift, ratioVec, div_eq_inv_mul, inv_mul_cancel₀ h2]
   have hnorm : ‖chartLift k (ratioVec k v)‖ = |v k|⁻¹ * ‖v‖ := by
     rw [hscale, norm_smul, Real.norm_eq_abs, abs_inv]
   have hvec : (normPos (chartLift k (ratioVec k v)) (chartLift_ne_zero _ _)).1 =
       (|v k| * (v k)⁻¹ * ‖v‖⁻¹) • v := by
     dsimp [normPos]; rw [hnorm, mul_inv_rev, inv_inv, hscale, smul_smul]
     congr 1; ring
   rcases lt_or_gt_of_ne hvk with hlt | hgt
   · right
     rw [hvec, abs_of_neg hlt]
     have : -v k * (v k)⁻¹ = -1 := by field_simp
     rw [this]; simp [normPos]
   · left
     rw [hvec, abs_of_pos hgt, mul_inv_cancel₀ hvk, one_mul]; rfl
 let F : E3 -> E3 := fun v => P (e (rp2OfVec v))
 let H : E3 -> ℝ := fun v => inner ℝ (e (rp2OfVec v)) v₀
 have he_chart_cd : ∀ k : Fin 3, ContDiff ℝ ∞ (fun u : E2 => e ((rp2Chart k).symm u)) := by
   intro k
   rw [contDiff_iff_contDiffAt]
   intro u
   have hmd : ContMDiffAt (𝓡 2) (𝓡 4) ∞ e ((rp2Chart k).symm u) := he.contMDiff _
   have hch_mem : rp2Chart k ∈ IsManifold.maximalAtlas (𝓡 2) ∞ RP2 :=
     StructureGroupoid.subset_maximalAtlas _ (by
       change rp2Chart k ∈ ({rp2Chart 0, rp2Chart 1, rp2Chart 2} : Set _)
       fin_cases k <;> simp)
   have hinv_md : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (rp2Chart k).symm u :=
     contMDiffAt_symm_of_mem_maximalAtlas hch_mem (mem_univ u)
   exact (contMDiffAt_iff_contDiffAt.mp (hmd.comp u hinv_md))
 have hF_smooth : ContDiffOn ℝ ∞ F ({(0 : E3)}ᶜ) := by
   intro v hv
   have hv0 : v ≠ 0 := hv
   have hk : ∃ k : Fin 3, v k ≠ 0 := by
     by_contra hall; push Not at hall
     exact hv0 (e3_ext (hall 0) (hall 1) (hall 2))
   obtain ⟨k, hvk⟩ := hk
   have hev : F =ᶠ[𝓝 v] fun w => P (e ((rp2Chart k).symm (ratioVec k w))) := by
     filter_upwards [(isOpen_ne.preimage (continuous_e3_coord k)).mem_nhds hvk] with w hw
     simp only [F, hrp2_chart k w hw]
   exact ((P.contDiff.comp (he_chart_cd k)).contDiffAt.comp v
     (contDiffAt_ratioVec k hvk)).congr_of_eventuallyEq hev |>.contDiffWithinAt
 have hH_smooth : ContDiffOn ℝ ∞ H ({(0 : E3)}ᶜ) := by
   intro v hv
   have hv0 : v ≠ 0 := hv
   have hk : ∃ k : Fin 3, v k ≠ 0 := by
     by_contra hall; push Not at hall
     exact hv0 (e3_ext (hall 0) (hall 1) (hall 2))
   obtain ⟨k, hvk⟩ := hk
   have hev : H =ᶠ[𝓝 v] fun w => inner ℝ (e ((rp2Chart k).symm (ratioVec k w))) v₀ := by
     filter_upwards [(isOpen_ne.preimage (continuous_e3_coord k)).mem_nhds hvk] with w hw
     simp only [H, hrp2_chart k w hw]
   have hinner_cd : ContDiff ℝ ∞ (fun y : E4 => inner ℝ y v₀) := by
     have heq_in : (fun y : E4 => inner ℝ y v₀) = ⇑(innerSL ℝ v₀) :=
       funext fun y => real_inner_comm v₀ y
     rw [heq_in]
     exact (innerSL ℝ v₀).contDiff
   exact ((hinner_cd.comp (he_chart_cd k)).contDiffAt.comp v
     (contDiffAt_ratioVec k hvk)).congr_of_eventuallyEq hev |>.contDiffWithinAt
 have hsep : ∀ x y : E3, x ∈ S2 -> y ∈ S2 -> F x = F y -> H x = H y -> x = y \/ x = -y := by
   intro x y hx hy hFx hHx
   have hx0 : x ≠ 0 := by intro h; rw [h, mem_S2_iff] at hx; norm_num at hx
   have hy0 : y ≠ 0 := by intro h; rw [h, mem_S2_iff] at hy; norm_num at hy
   have hpx : rp2OfVec x = rp2Proj ⟨x, hx⟩ := by
     simp only [rp2OfVec, hx0, dite_false]
     congr 1; apply Subtype.ext
     have hnx : ‖x‖ = 1 := by have := Metric.mem_sphere.mp hx; rwa [dist_zero_right] at this
     simp [normPos, hnx]
   have hpy : rp2OfVec y = rp2Proj ⟨y, hy⟩ := by
     simp only [rp2OfVec, hy0, dite_false]
     congr 1; apply Subtype.ext
     have hny : ‖y‖ = 1 := by have := Metric.mem_sphere.mp hy; rwa [dist_zero_right] at this
     simp [normPos, hny]
   have hdiff_ker : e (rp2OfVec x) - e (rp2OfVec y) ∈ LinearMap.ker P.toLinearMap := by
     change P (e (rp2OfVec x) - e (rp2OfVec y)) = 0
     rw [map_sub]; exact sub_eq_zero.mpr hFx
   have hker_dim : Module.finrank ℝ (LinearMap.ker P.toLinearMap) = 1 := by
     have hsum := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
     have hrange : LinearMap.range P.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hP
     rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hsum
     omega
   have hspan_eq : Submodule.span ℝ {v₀} = LinearMap.ker P.toLinearMap := by
     apply Submodule.eq_of_le_of_finrank_eq
     · rw [Submodule.span_singleton_le_iff_mem]; exact hv₀_ker
     · rw [finrank_span_singleton hv₀_ne, hker_dim]
   rw [<- hspan_eq, Submodule.mem_span_singleton] at hdiff_ker
   obtain ⟨c, hc⟩ := hdiff_ker
   have hdot0 : inner ℝ (e (rp2OfVec x) - e (rp2OfVec y)) v₀ = 0 := by
     rw [inner_sub_left]; exact sub_eq_zero.mpr hHx
   rw [<- hc, inner_smul_left, real_inner_self_eq_norm_sq] at hdot0
   have hc0 : c = 0 := (mul_eq_zero.mp hdot0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀_ne))
   have heeq : e (rp2OfVec x) = e (rp2OfVec y) := sub_eq_zero.mp (by rw [<- hc, hc0, zero_smul])
   have hrpeq : rp2OfVec x = rp2OfVec y := he.isEmbedding.injective heeq
   rw [hpx, hpy, rp2Proj_eq_iff] at hrpeq
   exact hrpeq
 have hF_imm : ∀ x : E3, x ∈ S2 -> ∀ w : E3, inner ℝ x w = 0 -> fderiv ℝ F x w = 0 -> w = 0 := by
   intro x hx w hxw hw0
   have hx0 : x ≠ 0 := by intro h; rw [h, mem_S2_iff] at hx; norm_num at hx
   have hk : ∃ k : Fin 3, x k ≠ 0 := by
     by_contra hall; push Not at hall
     exact hx0 (e3_ext (hall 0) (hall 1) (hall 2))
   obtain ⟨k, hxk⟩ := hk
   set p := rp2OfVec x
   set u₀ := ratioVec k x
   have hp_eq : p = (rp2Chart k).symm u₀ := hrp2_chart k x hxk
   obtain ⟨Fc, _, _, himm_p⟩ := hImm.isImmersionAt p
   let domC := himm_p.domChart
   let codC := himm_p.codChart
   let eqv := himm_p.equiv
   have hp_dom : p ∈ domC.source := himm_p.mem_domChart_source
   have hfp_cod : (P ∘ e) p ∈ codC.source := himm_p.mem_codChart_source
   have hdom_max := himm_p.domChart_mem_maximalAtlas
   have hcod_max := himm_p.codChart_mem_maximalAtlas
   have hch_max : rp2Chart k ∈ IsManifold.maximalAtlas (𝓡 2) ∞ RP2 :=
     StructureGroupoid.subset_maximalAtlas _ (by
       change rp2Chart k ∈ ({rp2Chart 0, rp2Chart 1, rp2Chart 2} : Set _)
       fin_cases k <;> simp)
   set φ : E2 -> E2 := fun u => domC ((rp2Chart k).symm u)
   set φinv : E2 -> E2 := fun z => rp2Chart k (domC.symm z)
   have hφ_cd : ContDiffAt ℝ ∞ φ u₀ := by
     have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ domC p :=
       contMDiffAt_of_mem_maximalAtlas hdom_max hp_dom
     have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (rp2Chart k).symm u₀ :=
       contMDiffAt_symm_of_mem_maximalAtlas hch_max (mem_univ u₀)
     rw [hp_eq] at h1
     exact contMDiffAt_iff_contDiffAt.mp (h1.comp u₀ h2)
   have hφinv_cd : ContDiffAt ℝ ∞ φinv (φ u₀) := by
     have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (rp2Chart k) p :=
       contMDiffAt_of_mem_maximalAtlas hch_max (by rw [hp_eq]; exact (rp2Chart k).map_target (mem_univ u₀))
     have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ domC.symm (domC p) :=
       contMDiffAt_symm_of_mem_maximalAtlas hdom_max (domC.map_source hp_dom)
     have hφu : φ u₀ = domC p := by simp [φ, hp_eq]
     rw [hφu]
     have h3 : domC.symm (domC p) = p := domC.left_inv hp_dom
     rw [<- h3] at h1
     exact contMDiffAt_iff_contDiffAt.mp (h1.comp (domC p) h2)
   have hφ_left : (φinv ∘ φ) =ᶠ[𝓝 u₀] id := by
     have hopen : IsOpen ((rp2Chart k).symm ⁻¹' domC.source) :=
       domC.open_source.preimage (continuous_chartInvFun k)
     filter_upwards [hopen.mem_nhds (by simpa [<- hp_eq] using hp_dom)] with u hu
     change rp2Chart k (domC.symm (domC ((rp2Chart k).symm u))) = u
     rw [domC.left_inv hu, (rp2Chart k).right_inv (mem_univ u)]
   have hφ_inj : Function.Injective (fderiv ℝ φ u₀) := by
     have hcomp := (hφinv_cd.differentiableAt (by simp)).hasFDerivAt.comp u₀
       (hφ_cd.differentiableAt (by simp)).hasFDerivAt
     have hid := (hasFDerivAt_id (𝕜 := ℝ) u₀).congr_of_eventuallyEq hφ_left
     have heq := hcomp.unique hid
     intro v₁ v₂ hv
     have := congrArg (fun L : E2 →L[ℝ] E2 => L v₁ = L v₂) heq
     have h1 : fderiv ℝ φinv (φ u₀) (fderiv ℝ φ u₀ v₁) = v₁ := by
       simpa using congrArg (fun L : E2 →L[ℝ] E2 => L v₁) heq
     have h2 : fderiv ℝ φinv (φ u₀) (fderiv ℝ φ u₀ v₂) = v₂ := by
       simpa using congrArg (fun L : E2 →L[ℝ] E2 => L v₂) heq
     rw [<- h1, <- h2, hv]
   set g := fun u : E2 => P (e ((rp2Chart k).symm u))
   have hg_cd : ContDiffAt ℝ ∞ g u₀ := (P.contDiff.comp (he_chart_cd k)).contDiffAt
   have hcod_cd : ContDiffAt ℝ ∞ codC (g u₀) := by
     have hg_u0 : g u₀ = (P ∘ e) p := by simp [g, hp_eq]
     rw [hg_u0]
     exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_of_mem_maximalAtlas hcod_max hfp_cod)
   have hlocal_eq : (codC ∘ g) =ᶠ[𝓝 u₀] (fun u => eqv (φ u, 0)) := by
     have hopen : IsOpen ((rp2Chart k).symm ⁻¹' domC.source) :=
       domC.open_source.preimage (continuous_chartInvFun k)
     filter_upwards [hopen.mem_nhds (by simpa [<- hp_eq] using hp_dom)] with u hu
     have hmem_tgt : domC ((rp2Chart k).symm u) ∈ (domC.extend (𝓡 2)).target := by
       simpa [OpenPartialHomeomorph.extend] using domC.map_source hu
     have hwr := himm_p.writtenInCharts hmem_tgt
     simpa [Function.comp_def, g, φ, domC, codC, eqv, OpenPartialHomeomorph.extend, domC.left_inv hu] using hwr
   have hg_inj : Function.Injective (fderiv ℝ g u₀) := by
     have hL : HasFDerivAt (codC ∘ g) ((fderiv ℝ codC (g u₀)).comp (fderiv ℝ g u₀)) u₀ :=
       (hcod_cd.differentiableAt (by simp)).hasFDerivAt.comp u₀ (hg_cd.differentiableAt (by simp)).hasFDerivAt
     let inl : E2 →L[ℝ] E2 × Fc := ContinuousLinearMap.inl ℝ E2 Fc
     have hR : HasFDerivAt (fun u => eqv (φ u, 0))
         (((eqv : E2 × Fc →L[ℝ] E3).comp inl).comp (fderiv ℝ φ u₀)) u₀ := by
       have hlin : HasFDerivAt (fun z : E2 => eqv (z, 0)) ((eqv : E2 × Fc →L[ℝ] E3).comp inl) (φ u₀) :=
         ((eqv : E2 × Fc →L[ℝ] E3).comp inl).hasFDerivAt
       exact hlin.comp u₀ (hφ_cd.differentiableAt (by simp)).hasFDerivAt
     have heq := (hL.congr_of_eventuallyEq hlocal_eq.symm).unique hR
     intro v₁ v₂ hv
     have h1 := congrArg (fun L : E2 →L[ℝ] E3 => L v₁) heq
     have h2 := congrArg (fun L : E2 →L[ℝ] E3 => L v₂) heq
     simp only [ContinuousLinearMap.comp_apply] at h1 h2
     rw [hv] at h1
     have heqv_eq : eqv (fderiv ℝ φ u₀ v₁, 0) = eqv (fderiv ℝ φ u₀ v₂, 0) := h1.symm.trans h2
     have hpair := eqv.injective heqv_eq
     exact hφ_inj (congrArg Prod.fst hpair)
   have hFg_ev : F =ᶠ[𝓝 x] (g ∘ ratioVec k) := by
     filter_upwards [(isOpen_ne.preimage (continuous_e3_coord k)).mem_nhds hxk] with v hv
     simp only [F, g, Function.comp_def, hrp2_chart k v hv]
   have hF_fd : HasFDerivAt F ((fderiv ℝ g u₀).comp (fderiv ℝ (ratioVec k) x)) x :=
     ((hg_cd.differentiableAt (by simp)).hasFDerivAt.comp x
       ((contDiffAt_ratioVec k hxk).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hFg_ev
   rw [hF_fd.fderiv, ContinuousLinearMap.comp_apply] at hw0
   have hrat0 : fderiv ℝ (ratioVec k) x w = 0 := hg_inj (by rw [hw0, map_zero])
   exact fderiv_ratioVec_inj_on_perp k hx hxk w hxw hrat0
 let G : E3 -> E3 := fun x => gaussVec (fderiv ℝ F x) x
 let N : E3 -> E3 := fun x => ‖G x‖⁻¹ • G x
 have hG_ne : ∀ x : E3, x ∈ S2 -> G x ≠ 0 := fun x hx => gaussVec_ne_zero hx (hF_imm x hx)
 have hF_rad : ∀ x : E3, x ∈ S2 -> fderiv ℝ F x x = 0 := by
   intro x hx
   have hx0 : x ≠ 0 := by intro h; rw [h, mem_S2_iff] at hx; norm_num at hx
   have hcd : DifferentiableAt ℝ F x :=
     (hF_smooth.contDiffAt (isOpen_ne.mem_nhds hx0)).differentiableAt (by simp)
   have hline : HasDerivAt (fun t : ℝ => (1 + t) • x) x 0 := by
     have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add 1
     simpa using h1.smul_const x
   have hcomp := (by simpa using hcd.hasFDerivAt : HasFDerivAt F (fderiv ℝ F x) ((1 + (0 : ℝ)) • x)).comp_hasDerivAt 0 hline
   have hconst : (fun t : ℝ => F ((1 + t) • x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => F x := by
     filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
     exact congrArg (fun p => P (e p)) (hrp2_scale (1 + t) (by linarith [mem_Ioi.mp ht]) x)
   exact (hcomp.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const (0 : ℝ) (F x))
 have hG_odd : ∀ x : E3, x ∈ S2 -> G (-x) = -G x := by
   intro x hx
   have hx0 : x ≠ 0 := by intro h; rw [h, mem_S2_iff] at hx; norm_num at hx
   have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
   have hdiff_nx : DifferentiableAt ℝ F (-x) :=
     (hF_smooth.contDiffAt (isOpen_ne.mem_nhds hnx0)).differentiableAt (by simp)
   have hcomp : HasFDerivAt (fun v => F (-v)) (-(fderiv ℝ F (-x))) x := by
     have h1 := hdiff_nx.hasFDerivAt.comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg
     simpa [Function.comp_def] using h1
   have heq_f : (fun v => F (-v)) = F := funext (fun v => congrArg (fun p => P (e p)) (hrp2_neg v))
   rw [heq_f] at hcomp
   have hfd_neg : fderiv ℝ F (-x) = -(fderiv ℝ F x) := by
     rw [hcomp.fderiv, neg_neg]
   dsimp [G]
   rw [hfd_neg]
   apply e3_ext <;> simp [gaussVec, cross3] <;> ring
 have hG_cont : ContinuousOn G S2 := by
   have hfd_cont : ContinuousOn (fun x => fderiv ℝ F x) ({(0 : E3)}ᶜ) :=
     hF_smooth.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)
   have hfd_S2 : ContinuousOn (fun x => fderiv ℝ F x) S2 :=
     hfd_cont.mono (fun x hx h0 => by rw [h0, mem_S2_iff] at hx; norm_num at hx)
   have hcol : ∀ v : E3, ContinuousOn (fun x => fderiv ℝ F x v) S2 := fun v =>
     ((ContinuousLinearMap.apply ℝ E3 v).continuous).comp_continuousOn hfd_S2
   have hcross_cont : ∀ (u v : E3 -> E3), ContinuousOn u S2 -> ContinuousOn v S2 →
       ContinuousOn (fun x => cross3 (u x) (v x)) S2 := by
     intro u v hu hv
     rw [continuousOn_iff_continuous_domRestrict] at hu hv ⊢
     apply continuous_e_of_coords; intro i
     have hu_c : ∀ m, Continuous (fun x : S2 => (u x.1).ofLp m) := fun m => (continuous_e3_coord m).comp hu
     have hv_c : ∀ m, Continuous (fun x : S2 => (v x.1).ofLp m) := fun m => (continuous_e3_coord m).comp hv
     fin_cases i
     · exact ((hu_c 1).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 1))
     · exact ((hu_c 2).mul (hv_c 0)).sub ((hu_c 0).mul (hv_c 2))
     · exact ((hu_c 0).mul (hv_c 1)).sub ((hu_c 1).mul (hv_c 0))
   have hc0 := hcross_cont _ _ (hcol (mk3 0 1 0)) (hcol (mk3 0 0 1))
   have hc1 := hcross_cont _ _ (hcol (mk3 0 0 1)) (hcol (mk3 1 0 0))
   have hc2 := hcross_cont _ _ (hcol (mk3 1 0 0)) (hcol (mk3 0 1 0))
   exact (((continuous_e3_coord 0).continuousOn.smul hc0).add
     ((continuous_e3_coord 1).continuousOn.smul hc1)).add
     ((continuous_e3_coord 2).continuousOn.smul hc2)
 exact {
   F := F
   H := H
   N := N
   F_even := fun v => congrArg (fun p => P (e p)) (hrp2_neg v)
   H_even := fun v => congrArg (fun p => inner ℝ (e p) v₀) (hrp2_neg v)
   F_scale := fun c hc v => congrArg (fun p => P (e p)) (hrp2_scale c hc v)
   H_scale := fun c hc v => congrArg (fun p => inner ℝ (e p) v₀) (hrp2_scale c hc v)
   F_smooth := hF_smooth
   H_smooth := hH_smooth
   sep := hsep
   F_imm := hF_imm
   N_cont := (hG_cont.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hG_ne x hx))).smul hG_cont
   N_unit := fun x hx => by
     dsimp [N]
     rw [norm_smul, norm_inv, norm_norm]
     exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hG_ne x hx))
   N_odd := fun x hx => by
     dsimp [N]
     rw [hG_odd x hx, norm_neg, smul_neg]
   N_orth := fun x hx w => by
     dsimp [N, G]
     rw [inner_smul_left, inner_gaussVec_apply hx (hF_rad x hx) w, mul_zero]
   N_pos := fun x u w hx hcross => by
     dsimp [N]
     rw [cross3_A_eq_gaussVec, hcross, inner_smul_right, real_inner_self_eq_norm_sq]
     have hgn : 0 < ‖G x‖ := norm_pos_iff.mpr (hG_ne x hx)
     have : ‖G x‖⁻¹ * ‖G x‖ ^ 2 = ‖G x‖ := by field_simp [ne_of_gt hgn]
     linarith
 }
lemma quad_at_most_two_roots {a b c : ℝ} (hne : a ≠ 0 \/ b ≠ 0 \/ c ≠ 0)
   {t1 t2 t3 : ℝ} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
   (r1 : a + b * t1 + c * t1 ^ 2 = 0)
   (r2 : a + b * t2 + c * t2 ^ 2 = 0)
   (r3 : a + b * t3 + c * t3 ^ 2 = 0) : False := by
 have d12 : (t1 - t2) * (b + c * (t1 + t2)) = 0 := by nlinarith
 have d13 : (t1 - t3) * (b + c * (t1 + t3)) = 0 := by nlinarith
 have e12 : b + c * (t1 + t2) = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
 have e13 : b + c * (t1 + t3) = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
 have ec : c * (t2 - t3) = 0 := by linarith
 have hc0 : c = 0 := (mul_eq_zero.mp ec).resolve_right (sub_ne_zero.mpr h23)
 have hb0 : b = 0 := by rw [hc0, zero_mul, add_zero] at e12; exact e12
 have ha0 : a = 0 := by rw [hb0, hc0] at r1; linarith
 rcases hne with h | h | h <;> contradiction
lemma exists_avoiding_planes (S : Finset (E3 × ℝ)) (hS : ∀ p ∈ S, p.1 ≠ 0)
   (center : E3) {ε : ℝ} (hε : 0 < ε) :
   ∃ x : E3, ‖x - center‖ < ε /\ ∀ p ∈ S, inner ℝ p.1 x ≠ p.2 := by
 have hv_ex : ∃ v : E3, v ≠ 0 /\ ∀ p ∈ S, inner ℝ p.1 v ≠ 0 := by
   let bad (p : E3 × ℝ) : Finset ℕ :=
     (Finset.range (2 * S.card + 1)).filter (fun k =>
       inner ℝ p.1 (mk3 1 (k : ℝ) ((k : ℝ) ^ 2)) = 0)
   have hbad_le : ∀ p ∈ S, (bad p).card <= 2 := by
     intro p hp
     by_contra hgt
     have h3 : 3 <= (bad p).card := by omega
     obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
     rw [Finset.card_eq_three] at ht_card
     obtain ⟨k1, k2, k3, h12, h13, h23, rfl⟩ := ht_card
     have hk1 : k1 ∈ bad p := ht_sub (by simp)
     have hk2 : k2 ∈ bad p := ht_sub (by simp)
     have hk3 : k3 ∈ bad p := ht_sub (by simp)
     simp only [bad, Finset.mem_filter, inner_e3, mk3_0, mk3_1, mk3_2] at hk1 hk2 hk3
     have hne : p.1 0 ≠ 0 \/ p.1 1 ≠ 0 \/ p.1 2 ≠ 0 := by
       by_contra hall
       push Not at hall
       exact hS p hp (e3_ext hall.1 hall.2.1 hall.2.2)
     exact quad_at_most_two_roots hne
       (Nat.cast_injective.ne h12) (Nat.cast_injective.ne h13) (Nat.cast_injective.ne h23)
       (by linarith [hk1.2]) (by linarith [hk2.2]) (by linarith [hk3.2])
   have hunion_card : (S.biUnion bad).card < (Finset.range (2 * S.card + 1)).card := by
     calc (S.biUnion bad).card
         <= ∑ p ∈ S, (bad p).card := Finset.card_biUnion_le
       _ <= ∑ _p ∈ S, 2 := Finset.sum_le_sum hbad_le
       _ = 2 * S.card := by simp [mul_comm]
       _ < 2 * S.card + 1 := by omega
       _ = (Finset.range (2 * S.card + 1)).card := by simp
   have hne_diff : (Finset.range (2 * S.card + 1) \ S.biUnion bad).Nonempty := by
     rw [Finset.nonempty_iff_ne_empty]
     intro hempty
     have hsub : Finset.range (2 * S.card + 1) ⊆ S.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
     have hle := Finset.card_le_card hsub
     omega
   obtain ⟨k, hk⟩ := hne_diff
   rw [Finset.mem_sdiff, Finset.mem_biUnion] at hk
   refine ⟨mk3 1 (k : ℝ) ((k : ℝ) ^ 2), ?_, ?_⟩
   · intro h0
     have := congrArg (fun u : E3 => u 0) h0
     simp at this
   · intro p hp h0
     apply hk.2
     exact ⟨p, hp, Finset.mem_filter.mpr ⟨hk.1, h0⟩⟩
 obtain ⟨v, hv0, hv_orth⟩ := hv_ex
 have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
 let s (m : ℕ) : ℝ := ε / (2 * ‖v‖ * ((m : ℝ) + 2))
 have hs_pos : ∀ m, 0 < s m := fun m => by dsimp [s]; positivity
 have hs_inj : Function.Injective s := by
   intro m1 m2 h
   dsimp [s] at h
   have hd1 : 2 * ‖v‖ * ((m1 : ℝ) + 2) ≠ 0 := by positivity
   have hd2 : 2 * ‖v‖ * ((m2 : ℝ) + 2) ≠ 0 := by positivity
   have hmul : ε * (2 * ‖v‖ * ((m2 : ℝ) + 2)) = ε * (2 * ‖v‖ * ((m1 : ℝ) + 2)) := by
     have := (div_eq_div_iff hd1 hd2).mp h; linarith
   have hpos : 0 < ε * (2 * ‖v‖) := by positivity
   have h2 : (m1 : ℝ) = (m2 : ℝ) := by nlinarith
   exact Nat.cast_injective h2
 let badM (p : E3 × ℝ) : Finset ℕ :=
   (Finset.range (S.card + 1)).filter (fun m => inner ℝ p.1 (center + s m • v) = p.2)
 have hbadM_le : ∀ p ∈ S, (badM p).card <= 1 := by
   intro p hp
   rw [Finset.card_le_one]
   intro m1 hm1 m2 hm2
   simp only [badM, Finset.mem_filter, inner_add_right, inner_smul_right] at hm1 hm2
   have hdiff : (s m1 - s m2) * inner ℝ p.1 v = 0 := by linarith [hm1.2, hm2.2]
   have hseq : s m1 = s m2 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (hv_orth p hp))
   exact hs_inj hseq
 have hunionM : (S.biUnion badM).card < (Finset.range (S.card + 1)).card := by
   calc (S.biUnion badM).card
       <= ∑ p ∈ S, (badM p).card := Finset.card_biUnion_le
     _ <= ∑ _p ∈ S, 1 := Finset.sum_le_sum hbadM_le
     _ = S.card := by simp
     _ < S.card + 1 := by omega
     _ = (Finset.range (S.card + 1)).card := by simp
 have hneM : (Finset.range (S.card + 1) \ S.biUnion badM).Nonempty := by
   rw [Finset.nonempty_iff_ne_empty]
   intro hempty
   have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
   omega
 obtain ⟨m, hm⟩ := hneM
 rw [Finset.mem_sdiff, Finset.mem_biUnion] at hm
 refine ⟨center + s m • v, ?_, ?_⟩
 · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos m)]
   dsimp [s]
   have hm2 : (2 : ℝ) <= (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
   have hcalc : ε / (2 * ‖v‖ * ((m : ℝ) + 2)) * ‖v‖ = ε / (2 * ((m : ℝ) + 2)) := by
     field_simp [ne_of_gt hnv]
   rw [hcalc]
   have h4 : (4 : ℝ) <= 2 * ((m : ℝ) + 2) := by linarith
   have : ε / (2 * ((m : ℝ) + 2)) <= ε / 4 := by
     exact div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num) h4
   linarith
 · intro p hp heq
   apply hm.2
   exact ⟨p, hp, Finset.mem_filter.mpr ⟨hm.1, heq⟩⟩
lemma exists_orth_ne_zero (u : E3) : ∃ w : E3, w ≠ 0 /\ inner ℝ w u = 0 := by
 by_cases h0 : u 0 = 0
 · refine ⟨mk3 1 0 0, ?_, ?_⟩
   · intro h; have := congrArg (fun v : E3 => v 0) h; simp at this
   · simp [inner_e3, h0]
 · refine ⟨mk3 (-u 1) (u 0) 0, ?_, ?_⟩
   · intro h; have := congrArg (fun v : E3 => v 1) h; simp [h0] at this
   · simp [inner_e3]; ring
lemma exists_general_position (M : ℕ) (f : Fin M -> E3) {ε : ℝ} (hε : 0 < ε) :
   ∃ g : Fin M -> E3,
     (∀ i, ‖g i - f i‖ < ε) ∧
     (∀ i j, i ≠ j -> g i ≠ g j) ∧
     (∀ i j k, i ≠ j -> i ≠ k -> j ≠ k -> cross3 (g j - g i) (g k - g i) ≠ 0) ∧
     (∀ i j k l, i ≠ j -> i ≠ k -> i ≠ l -> j ≠ k -> j ≠ l -> k ≠ l →
       det3 (g j - g i) (g k - g i) (g l - g i) ≠ 0) := by
 induction M with
 | zero =>
   exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
     fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
 | succ m ih =>
   obtain ⟨g0, hg_dist, hg_inj, hg_ncol, hg_ncop⟩ := ih (fun i => f i.castSucc)
   let e0 : E3 := mk3 1 0 0
   have he0 : e0 ≠ 0 := fun h => by have := congrArg (fun v : E3 => v 0) h; simp [e0] at this
   let S_pts : Finset (E3 × ℝ) := Finset.univ.image (fun i : Fin m => (e0, inner ℝ e0 (g0 i)))
   let S_lines : Finset (E3 × ℝ) :=
     ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)).image (fun p =>
       let w := Classical.choose (exists_orth_ne_zero (g0 p.2 - g0 p.1))
       (w, inner ℝ w (g0 p.1)))
   let S_planes : Finset (E3 × ℝ) :=
     ((Finset.univ : Finset (Fin m × Fin m × Fin m)).filter (fun p =>
       p.1 ≠ p.2.1 /\ p.1 ≠ p.2.2 /\ p.2.1 ≠ p.2.2)).image (fun p =>
       let n := cross3 (g0 p.2.1 - g0 p.1) (g0 p.2.2 - g0 p.1)
       (n, inner ℝ n (g0 p.1)))
   let S : Finset (E3 × ℝ) := S_pts ∪ S_lines ∪ S_planes
   have hS : ∀ p ∈ S, p.1 ≠ 0 := by
     intro p hp
     simp only [S, Finset.mem_union, S_pts, S_lines, S_planes, Finset.mem_image,
       Finset.mem_filter, Finset.mem_univ, true_and] at hp
     rcases hp with (⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩) | ⟨⟨i, j, k⟩, ⟨hij, hik, hjk⟩, rfl⟩
     · exact he0
     · exact (Classical.choose_spec (exists_orth_ne_zero (g0 j - g0 i))).1
     · exact hg_ncol i j k hij hik hjk
   obtain ⟨x_last, hx_dist, hx_avoid⟩ := exists_avoiding_planes S hS (f (Fin.last m)) hε
   let g : Fin (m + 1) -> E3 := Fin.snoc g0 x_last
   have hg_cast : ∀ i : Fin m, g i.castSucc = g0 i := fun i => by simp [g]
   have hg_last : g (Fin.last m) = x_last := by simp [g]
   have hdet_symm : ∀ a b c d : E3,
       det3 (b - a) (c - a) (d - a) = 0 ↔ det3 (a - b) (c - b) (d - b) = 0 := by
     intro a b c d
     have h : det3 (b - a) (c - a) (d - a) = -det3 (a - b) (c - b) (d - b) := by
       simp only [det3_eq, PiLp.sub_apply]; ring
     rw [h, neg_eq_zero]
   have hdet_swap23 : ∀ a b c d : E3,
       det3 (b - a) (c - a) (d - a) = 0 ↔ det3 (b - a) (d - a) (c - a) = 0 := by
     intro a b c d
     have h : det3 (b - a) (c - a) (d - a) = -det3 (b - a) (d - a) (c - a) := by
       simp only [det3_eq, PiLp.sub_apply]; ring
     rw [h, neg_eq_zero]
   have hdet_swap12 : ∀ a b c d : E3,
       det3 (b - a) (c - a) (d - a) = 0 ↔ det3 (c - a) (b - a) (d - a) = 0 := by
     intro a b c d
     have h : det3 (b - a) (c - a) (d - a) = -det3 (c - a) (b - a) (d - a) := by
       simp only [det3_eq, PiLp.sub_apply]; ring
     rw [h, neg_eq_zero]
   have hcross_symm1 : ∀ a b c : E3, cross3 (b - a) (c - a) = 0 ↔ cross3 (c - a) (b - a) = 0 := by
     intro a b c; rw [cross3_anticomm, neg_eq_zero]
   have hcross_symm2 : ∀ a b c : E3, cross3 (b - a) (c - a) = 0 ↔ cross3 (a - b) (c - b) = 0 := by
     intro a b c
     have h : cross3 (b - a) (c - a) = -cross3 (a - b) (c - b) := by
       apply e3_ext <;> simp [cross3] <;> ring
     rw [h, neg_eq_zero]
   have hx_ne : ∀ i : Fin m, x_last ≠ g0 i := by
     intro i heq
     apply hx_avoid (e0, inner ℝ e0 (g0 i))
     · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
     · rw [heq]
   have hx_ncol : ∀ i j : Fin m, i ≠ j -> cross3 (g0 j - g0 i) (x_last - g0 i) ≠ 0 := by
     intro i j hij hcr
     let w := Classical.choose (exists_orth_ne_zero (g0 j - g0 i))
     have hw_orth : inner ℝ w (g0 j - g0 i) = 0 :=
       (Classical.choose_spec (exists_orth_ne_zero (g0 j - g0 i))).2
     have hu0 : g0 j - g0 i ≠ 0 := sub_ne_zero.mpr (hg_inj j i hij.symm)
     have hv_par : ∃ t : ℝ, x_last - g0 i = t • (g0 j - g0 i) := by
       set u := g0 j - g0 i
       set v := x_last - g0 i
       set t := inner ℝ u v / ‖u‖ ^ 2
       refine ⟨t, ?_⟩
       have hsq : ‖v - t • u‖ ^ 2 = 0 := by
         have h1 : ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 = 0 := by
           rw [<- norm_sq_cross3, hcr, norm_zero]; norm_num
         rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
           inner_smul_right, real_inner_comm u v]
         have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
         dsimp [t]; field_simp [hnu]; linarith
       exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
     obtain ⟨t, ht⟩ := hv_par
     have hin : inner ℝ w x_last = inner ℝ w (g0 i) := by
       have h0 : inner ℝ w (x_last - g0 i) = 0 := by rw [ht, inner_smul_right, hw_orth, mul_zero]
       rw [inner_sub_right] at h0; linarith
     apply hx_avoid (w, inner ℝ w (g0 i))
     · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
         ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
     · exact hin
   have hx_ncop : ∀ i j k : Fin m, i ≠ j -> i ≠ k -> j ≠ k →
       det3 (g0 j - g0 i) (g0 k - g0 i) (x_last - g0 i) ≠ 0 := by
     intro i j k hij hik hjk hdet
     apply hx_avoid (cross3 (g0 j - g0 i) (g0 k - g0 i),
       inner ℝ (cross3 (g0 j - g0 i) (g0 k - g0 i)) (g0 i))
     · exact Finset.mem_union_right _ (Finset.mem_image.mpr
         ⟨(i, j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩, rfl⟩)
     · rw [det3, inner_sub_right] at hdet; linarith
   have hsplit : ∀ a : Fin (m + 1), a = Fin.last m \/ ∃ a' : Fin m, a = a'.castSucc :=
     fun a => Fin.lastCases (Or.inl rfl) (fun a' => Or.inr ⟨a', rfl⟩) a
   refine ⟨g, ?_, ?_, ?_, ?_⟩
   · intro i
     rcases hsplit i with rfl | ⟨j, rfl⟩
     · rwa [hg_last]
     · rw [hg_cast]; exact hg_dist j
   · intro i j hij
     rcases hsplit i with rfl | ⟨i', rfl⟩ <;> rcases hsplit j with rfl | ⟨j', rfl⟩
     · exact (hij rfl).elim
     · rw [hg_last, hg_cast]; exact hx_ne j'
     · rw [hg_cast, hg_last]; exact (hx_ne i').symm
     · rw [hg_cast, hg_cast]
       exact hg_inj i' j' (fun h => hij (by rw [h]))
   · intro i j k hij hik hjk
     rcases hsplit i with rfl | ⟨i', rfl⟩ <;> rcases hsplit j with rfl | ⟨j', rfl⟩ <;>
       rcases hsplit k with rfl | ⟨k', rfl⟩
     · exact (hij rfl).elim
     · exact (hij rfl).elim
     · exact (hik rfl).elim
     · rw [hg_last, hg_cast, hg_cast]
       intro h; rw [hcross_symm2, hcross_symm1] at h
       exact hx_ncol j' k' (fun h' => hjk (by rw [h'])) h
     · exact (hjk rfl).elim
     · rw [hg_cast, hg_last, hg_cast]
       intro h; rw [hcross_symm1] at h
       exact hx_ncol i' k' (fun h' => hik (by rw [h'])) h
     · rw [hg_cast, hg_cast, hg_last]
       exact hx_ncol i' j' (fun h' => hij (by rw [h']))
     · rw [hg_cast, hg_cast, hg_cast]
       exact hg_ncol i' j' k' (fun h => hij (by rw [h])) (fun h => hik (by rw [h])) (fun h => hjk (by rw [h]))
   · intro i j k l hij hik hil hjk hjl hkl
     rcases hsplit i with rfl | ⟨i', rfl⟩ <;> rcases hsplit j with rfl | ⟨j', rfl⟩ <;>
       rcases hsplit k with rfl | ⟨k', rfl⟩ <;> rcases hsplit l with rfl | ⟨l', rfl⟩
     all_goals try exact (hij rfl).elim
     all_goals try exact (hik rfl).elim
     all_goals try exact (hil rfl).elim
     all_goals try exact (hjk rfl).elim
     all_goals try exact (hjl rfl).elim
     all_goals try exact (hkl rfl).elim
     · rw [hg_last, hg_cast, hg_cast, hg_cast]
       intro h; rw [hdet_symm, hdet_swap12, hdet_swap23, hdet_swap12] at h
       exact hx_ncop j' l' k' (fun e => hjl (by rw [e])) (fun e => hjk (by rw [e])) (fun e => hkl (by rw [e])) h
     · rw [hg_cast, hg_last, hg_cast, hg_cast]
       intro h; rw [hdet_swap12, hdet_swap23] at h
       exact hx_ncop i' k' l' (fun e => hik (by rw [e])) (fun e => hil (by rw [e])) (fun e => hkl (by rw [e])) h
     · rw [hg_cast, hg_cast, hg_last, hg_cast]
       intro h; rw [hdet_swap23] at h
       exact hx_ncop i' j' l' (fun e => hij (by rw [e])) (fun e => hil (by rw [e])) (fun e => hjl (by rw [e])) h
     · rw [hg_cast, hg_cast, hg_cast, hg_last]
       exact hx_ncop i' j' k' (fun e => hij (by rw [e])) (fun e => hik (by rw [e])) (fun e => hjk (by rw [e]))
     · rw [hg_cast, hg_cast, hg_cast, hg_cast]
       exact hg_ncop i' j' k' l' (fun e => hij (by rw [e])) (fun e => hik (by rw [e]))
         (fun e => hil (by rw [e])) (fun e => hjk (by rw [e])) (fun e => hjl (by rw [e])) (fun e => hkl (by rw [e]))
structure OctV (N : ℕ) where
 a : ℤ
 b : ℤ
 c : ℤ
 hsum : |a| + |b| + |c| = (N : ℤ)
deriving DecidableEq
lemma OctV.ext {N : ℕ} {v w : OctV N} (ha : v.a = w.a) (hb : v.b = w.b) (hc : v.c = w.c) :
   v = w := by
 cases v; cases w; simp only [OctV.mk.injEq]; exact ⟨ha, hb, hc⟩
noncomputable instance instFintypeOctV (N : ℕ) : Fintype (OctV N) := by
 let f : OctV N -> Fin (2 * N + 1) × Fin (2 * N + 1) × Fin (2 * N + 1) := fun v =>
   have ha1 : 0 <= v.a + (N : ℤ) := by have := v.hsum; have := abs_nonneg v.b; have := abs_nonneg v.c; linarith [neg_abs_le v.a]
   have ha2 : v.a + (N : ℤ) < (2 * N + 1 : ℤ) := by have := v.hsum; have := abs_nonneg v.b; have := abs_nonneg v.c; linarith [le_abs_self v.a]
   have hb1 : 0 <= v.b + (N : ℤ) := by have := v.hsum; have := abs_nonneg v.a; have := abs_nonneg v.c; linarith [neg_abs_le v.b]
   have hb2 : v.b + (N : ℤ) < (2 * N + 1 : ℤ) := by have := v.hsum; have := abs_nonneg v.a; have := abs_nonneg v.c; linarith [le_abs_self v.b]
   have hc1 : 0 <= v.c + (N : ℤ) := by have := v.hsum; have := abs_nonneg v.a; have := abs_nonneg v.b; linarith [neg_abs_le v.c]
   have hc2 : v.c + (N : ℤ) < (2 * N + 1 : ℤ) := by have := v.hsum; have := abs_nonneg v.a; have := abs_nonneg v.b; linarith [le_abs_self v.c]
   (⟨(v.a + N).toNat, by omega⟩, ⟨(v.b + N).toNat, by omega⟩, ⟨(v.c + N).toNat, by omega⟩)
 refine Fintype.ofInjective f ?_
 intro v w h
 have h1 := congrArg (fun p => (p.1.1 : ℤ)) h
 have h2 := congrArg (fun p => (p.2.1.1 : ℤ)) h
 have h3 := congrArg (fun p => (p.2.2.1 : ℤ)) h
 dsimp [f] at h1 h2 h3
 have hva : 0 <= v.a + (N : ℤ) := by linarith [v.hsum, abs_nonneg v.b, abs_nonneg v.c, neg_abs_le v.a]
 have hwa : 0 <= w.a + (N : ℤ) := by linarith [w.hsum, abs_nonneg w.b, abs_nonneg w.c, neg_abs_le w.a]
 have hvb : 0 <= v.b + (N : ℤ) := by linarith [v.hsum, abs_nonneg v.a, abs_nonneg v.c, neg_abs_le v.b]
 have hwb : 0 <= w.b + (N : ℤ) := by linarith [w.hsum, abs_nonneg w.a, abs_nonneg w.c, neg_abs_le w.b]
 have hvc : 0 <= v.c + (N : ℤ) := by linarith [v.hsum, abs_nonneg v.a, abs_nonneg v.b, neg_abs_le v.c]
 have hwc : 0 <= w.c + (N : ℤ) := by linarith [w.hsum, abs_nonneg w.a, abs_nonneg w.b, neg_abs_le w.c]
 rw [Int.toNat_of_nonneg hva, Int.toNat_of_nonneg hwa] at h1
 rw [Int.toNat_of_nonneg hvb, Int.toNat_of_nonneg hwb] at h2
 rw [Int.toNat_of_nonneg hvc, Int.toNat_of_nonneg hwc] at h3
 exact OctV.ext (by omega) (by omega) (by omega)
def OctV.neg {N : ℕ} (v : OctV N) : OctV N :=
 ⟨-v.a, -v.b, -v.c, by simp [v.hsum]⟩
@[simp] lemma OctV.neg_neg {N : ℕ} (v : OctV N) : v.neg.neg = v := by
 apply OctV.ext <;> simp [OctV.neg]
lemma OctV.neg_ne_self {N : ℕ} (hN : 0 < N) (v : OctV N) : v.neg ≠ v := by
 intro h
 have ha : v.a = 0 := by have := congrArg OctV.a h; simp [OctV.neg] at this; omega
 have hb : v.b = 0 := by have := congrArg OctV.b h; simp [OctV.neg] at this; omega
 have hc : v.c = 0 := by have := congrArg OctV.c h; simp [OctV.neg] at this; omega
 have hs := v.hsum
 rw [ha, hb, hc, abs_zero] at hs
 omega
def OctV.isPos {N : ℕ} (v : OctV N) : Bool :=
 decide (0 < v.c \/ (v.c = 0 /\ 0 < v.b) \/ (v.c = 0 /\ v.b = 0 /\ 0 < v.a))
lemma OctV.isPos_neg {N : ℕ} (hN : 0 < N) (v : OctV N) : v.neg.isPos = !v.isPos := by
 have hs := v.hsum
 have hnz : v.a ≠ 0 \/ v.b ≠ 0 \/ v.c ≠ 0 := by
   by_contra hall; push Not at hall
   rw [hall.1, hall.2.1, hall.2.2, abs_zero] at hs; omega
 have hiff : (0 < v.neg.c \/ (v.neg.c = 0 /\ 0 < v.neg.b) \/ (v.neg.c = 0 /\ v.neg.b = 0 /\ 0 < v.neg.a)) ↔
     ¬(0 < v.c \/ (v.c = 0 /\ 0 < v.b) \/ (v.c = 0 /\ v.b = 0 /\ 0 < v.a)) := by
   simp only [OctV.neg]; omega
 cases h1 : v.isPos <;> cases h2 : v.neg.isPos <;>
   simp only [OctV.isPos, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 <;>
   first | rfl | exact (hiff.mp h2 h1).elim | exact (h2 (hiff.mpr h1)).elim
abbrev PosOctV (N : ℕ) := {v : OctV N // v.isPos = true}
def OctV.canon {N : ℕ} (hN : 0 < N) (v : OctV N) : PosOctV N :=
 if h : v.isPos = true then ⟨v, h⟩
 else ⟨v.neg, by rw [OctV.isPos_neg hN]; simp [h]⟩
lemma OctV.canon_neg {N : ℕ} (hN : 0 < N) (v : OctV N) : v.neg.canon hN = v.canon hN := by
 unfold OctV.canon
 by_cases h : v.isPos = true
 · have h2 : v.neg.isPos = false := by rw [OctV.isPos_neg hN, h]; rfl
   simp [h, h2]
 · have hf : v.isPos = false := by cases hb : v.isPos <;> simp_all
   have h2 : v.neg.isPos = true := by rw [OctV.isPos_neg hN, hf]; rfl
   simp [h, h2]
lemma OctV.canon_eq_iff {N : ℕ} (hN : 0 < N) (v w : OctV N) :
   v.canon hN = w.canon hN ↔ v = w \/ v = w.neg := by
 constructor
 · intro h
   unfold OctV.canon at h
   split_ifs at h with hv hw hw
   · left; exact congrArg Subtype.val h
   · right; exact congrArg Subtype.val h
   · right
     have := congrArg Subtype.val h
     calc v = v.neg.neg := (OctV.neg_neg v).symm
       _ = w.neg := congrArg OctV.neg this
   · left
     have := congrArg Subtype.val h
     calc v = v.neg.neg := (OctV.neg_neg v).symm
       _ = w.neg.neg := congrArg OctV.neg this
       _ = w := OctV.neg_neg w
 · rintro (rfl | rfl)
   · rfl
   · exact OctV.canon_neg hN w
noncomputable def OctV.toIntE3 {N : ℕ} (v : OctV N) : E3 :=
 mk3 (v.a : ℝ) (v.b : ℝ) (v.c : ℝ)
noncomputable def OctV.toE3 {N : ℕ} (v : OctV N) : E3 :=
 mk3 ((v.a : ℝ) / (N : ℝ)) ((v.b : ℝ) / (N : ℝ)) ((v.c : ℝ) / (N : ℝ))
lemma OctV.toE3_neg {N : ℕ} (v : OctV N) : v.neg.toE3 = -v.toE3 := by
 apply e3_ext <;> simp [OctV.toE3, OctV.neg, neg_div]
lemma OctV.toE3_eq_inv_smul {N : ℕ} (v : OctV N) :
   v.toE3 = ((N : ℝ)⁻¹) • v.toIntE3 := by
 apply e3_ext <;> simp [OctV.toE3, OctV.toIntE3, div_eq_inv_mul]
lemma OctV.l1_toIntE3 {N : ℕ} (v : OctV N) :
   |(v.toIntE3 0)| + |(v.toIntE3 1)| + |(v.toIntE3 2)| = (N : ℝ) := by
 simp only [OctV.toIntE3, mk3_0, mk3_1, mk3_2]
 have := v.hsum
 exact_mod_cast this
lemma OctV.l1_toE3 {N : ℕ} (hN : 0 < N) (v : OctV N) :
   |(v.toE3 0)| + |(v.toE3 1)| + |(v.toE3 2)| = 1 := by
 have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
 rw [OctV.toE3_eq_inv_smul]
 simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
 have := OctV.l1_toIntE3 v
 calc (N : ℝ)⁻¹ * |v.toIntE3 0| + (N : ℝ)⁻¹ * |v.toIntE3 1| + (N : ℝ)⁻¹ * |v.toIntE3 2|
     = (N : ℝ)⁻¹ * (|v.toIntE3 0| + |v.toIntE3 1| + |v.toIntE3 2|) := by ring
   _ = (N : ℝ)⁻¹ * (N : ℝ) := by rw [this]
   _ = 1 := inv_mul_cancel₀ (ne_of_gt hNr)
lemma OctV.norm_toE3_bounds {N : ℕ} (hN : 0 < N) (v : OctV N) :
   (1 : ℝ) / 2 <= ‖v.toE3‖ /\ ‖v.toE3‖ <= 1 := by
 have hl1 := OctV.l1_toE3 hN v
 have hsq := norm_sq_e3 v.toE3
 have h1 : (1 : ℝ) / 3 <= ‖v.toE3‖ ^ 2 := by
   nlinarith [sq_nonneg (|v.toE3 0| - |v.toE3 1|), sq_nonneg (|v.toE3 1| - |v.toE3 2|),
     sq_nonneg (|v.toE3 2| - |v.toE3 0|), sq_abs (v.toE3 0), sq_abs (v.toE3 1), sq_abs (v.toE3 2)]
 have h2 : ‖v.toE3‖ ^ 2 <= 1 := by
   nlinarith [abs_nonneg (v.toE3 0), abs_nonneg (v.toE3 1), abs_nonneg (v.toE3 2),
     sq_abs (v.toE3 0), sq_abs (v.toE3 1), sq_abs (v.toE3 2)]
 constructor
 · nlinarith [norm_nonneg v.toE3]
 · nlinarith [norm_nonneg v.toE3]
lemma OctV.toE3_ne_zero {N : ℕ} (hN : 0 < N) (v : OctV N) : v.toE3 ≠ 0 := by
 intro h
 have := (OctV.norm_toE3_bounds hN v).1
 rw [h, norm_zero] at this
 linarith
noncomputable def OctV.toS2 {N : ℕ} (hN : 0 < N) (v : OctV N) : E3 :=
 ‖v.toE3‖⁻¹ • v.toE3
lemma OctV.toS2_mem {N : ℕ} (hN : 0 < N) (v : OctV N) : v.toS2 hN ∈ S2 := by
 rw [Metric.mem_sphere, dist_zero_right, OctV.toS2, norm_smul, norm_inv, norm_norm]
 exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (OctV.toE3_ne_zero hN v))
lemma OctV.toS2_neg {N : ℕ} (hN : 0 < N) (v : OctV N) :
   v.neg.toS2 hN = -v.toS2 hN := by
 simp [OctV.toS2, OctV.toE3_neg]
def sgnZ (b : Bool) : ℤ := if b then 1 else -1
@[simp] lemma sgnZ_not (b : Bool) : sgnZ (!b) = -sgnZ b := by cases b <;> rfl
@[simp] lemma abs_sgnZ (b : Bool) : |sgnZ b| = 1 := by cases b <;> simp [sgnZ]
@[simp] lemma sgnZ_mul_self (b : Bool) : sgnZ b * sgnZ b = 1 := by cases b <;> rfl
structure OctT (N : ℕ) where
 sx : Bool
 sy : Bool
 sz : Bool
 kind : Bool
 u : ℕ
 v : ℕ
 huv : if kind then u + v + 1 < N else u + v < N
deriving DecidableEq
lemma OctT.ext {N : ℕ} {t1 t2 : OctT N}
   (hx : t1.sx = t2.sx) (hy : t1.sy = t2.sy) (hz : t1.sz = t2.sz)
   (hk : t1.kind = t2.kind) (hu : t1.u = t2.u) (hv : t1.v = t2.v) : t1 = t2 := by
 cases t1; cases t2; simp only [OctT.mk.injEq] at *; exact ⟨hx, hy, hz, hk, hu, hv⟩
noncomputable instance instFintypeOctT (N : ℕ) : Fintype (OctT N) := by
 let f : OctT N -> Bool × Bool × Bool × Bool × Fin N × Fin N := fun t =>
   (t.sx, t.sy, t.sz, t.kind,
     ⟨t.u, by have := t.huv; cases hk : t.kind <;> simp [hk] at this <;> omega⟩,
     ⟨t.v, by have := t.huv; cases hk : t.kind <;> simp [hk] at this <;> omega⟩)
 refine Fintype.ofInjective f ?_
 intro t1 t2 h
 simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
 exact OctT.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
def OctT.neg {N : ℕ} (t : OctT N) : OctT N :=
 ⟨!t.sx, !t.sy, !t.sz, t.kind, t.u, t.v, t.huv⟩
@[simp] lemma OctT.neg_neg {N : ℕ} (t : OctT N) : t.neg.neg = t := by
 cases t; simp [OctT.neg]
lemma OctT.neg_ne_self {N : ℕ} (t : OctT N) : t.neg ≠ t := by
 intro h
 have := congrArg OctT.sz h
 cases hz : t.sz <;> simp [OctT.neg, hz] at this
def OctT.parity {N : ℕ} (t : OctT N) : Bool := xor (xor (!t.sx) (!t.sy)) (!t.sz)
lemma OctT.parity_neg {N : ℕ} (t : OctT N) : t.neg.parity = !t.parity := by
 cases hx : t.sx <;> cases hy : t.sy <;> cases hz : t.sz <;> simp [OctT.parity, OctT.neg, hx, hy, hz]
lemma abs_natCast_int (n : ℕ) : |(n : ℤ)| = (n : ℤ) := abs_of_nonneg (Int.natCast_nonneg n)
lemma abs_natCast_add_one (n : ℕ) : |((n : ℤ) + 1)| = (n : ℤ) + 1 := abs_of_nonneg (by omega)
def OctT.rawV {N : ℕ} (t : OctT N) (i : Fin 3) : OctV N :=
 if hk : t.kind = false then
   let w : ℕ := N - 1 - t.u - t.v
   have hw : t.u + t.v + w + 1 = N := by have := t.huv; simp [hk] at this; omega
   match i with
   | 0 => ⟨sgnZ t.sx * t.u, sgnZ t.sy * t.v, sgnZ t.sz * (w + 1), by
       simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one]; omega⟩
   | 1 => ⟨sgnZ t.sx * (t.u + 1), sgnZ t.sy * t.v, sgnZ t.sz * w, by
       simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one]; omega⟩
   | 2 => ⟨sgnZ t.sx * t.u, sgnZ t.sy * (t.v + 1), sgnZ t.sz * w, by
       simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one]; omega⟩
 else
   let w : ℕ := N - 2 - t.u - t.v
   have hw : t.u + t.v + w + 2 = N := by
     have := t.huv; have hkt : t.kind = true := Bool.eq_true_of_not_eq_false hk
     simp [hkt] at this; omega
   match i with
   | 0 => ⟨sgnZ t.sx * (t.u + 1), sgnZ t.sy * (t.v + 1), sgnZ t.sz * w, by
       simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one]; omega⟩
   | 1 => ⟨sgnZ t.sx * t.u, sgnZ t.sy * (t.v + 1), sgnZ t.sz * (w + 1), by
       simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one]; omega⟩
   | 2 => ⟨sgnZ t.sx * (t.u + 1), sgnZ t.sy * t.v, sgnZ t.sz * (w + 1), by
       simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one]; omega⟩
lemma OctT.rawV_neg {N : ℕ} (t : OctT N) (i : Fin 3) : t.neg.rawV i = (t.rawV i).neg := by
 unfold OctT.rawV
 by_cases hk : t.kind = false
 · have hkn : t.neg.kind = false := hk
   simp only [hk, hkn, dite_true]
   fin_cases i <;> apply OctV.ext <;> simp [OctT.neg, OctV.neg]
 · have hkn : t.neg.kind ≠ false := hk
   simp only [hk, hkn]
   fin_cases i <;> apply OctV.ext <;> simp [OctT.neg, OctV.neg]
def OctT.vert {N : ℕ} (t : OctT N) (i : Fin 3) : OctV N :=
 if t.parity then
   match i with
   | 0 => t.rawV 0
   | 1 => t.rawV 2
   | 2 => t.rawV 1
 else t.rawV i
lemma OctT.vert_neg_0 {N : ℕ} (t : OctT N) : t.neg.vert 0 = (t.vert 0).neg := by
 unfold OctT.vert; rw [OctT.parity_neg]; cases t.parity <;> simp [OctT.rawV_neg]
lemma OctT.vert_neg_1 {N : ℕ} (t : OctT N) : t.neg.vert 1 = (t.vert 2).neg := by
 unfold OctT.vert; rw [OctT.parity_neg]; cases t.parity <;> simp [OctT.rawV_neg]
lemma OctT.vert_neg_2 {N : ℕ} (t : OctT N) : t.neg.vert 2 = (t.vert 1).neg := by
 unfold OctT.vert; rw [OctT.parity_neg]; cases t.parity <;> simp [OctT.rawV_neg]
def OctT.edge {N : ℕ} (t : OctT N) (i : Fin 3) : OctV N × OctV N :=
 match i with
 | 0 => (t.vert 0, t.vert 1)
 | 1 => (t.vert 1, t.vert 2)
 | 2 => (t.vert 2, t.vert 0)
def OctT.oppRaw {N : ℕ} (t : OctT N) (r : Fin 3) : OctT N :=
 if hk : t.kind = false then
   have hlt : t.u + t.v < N := by have := t.huv; simp [hk] at this; exact this
   match r with
   | 0 =>
     if hv : t.v = 0 then ⟨t.sx, !t.sy, t.sz, false, t.u, 0, by simp; omega⟩
     else ⟨t.sx, t.sy, t.sz, true, t.u, t.v - 1, by simp; omega⟩
   | 1 =>
     if hw : t.u + t.v + 1 = N then ⟨t.sx, t.sy, !t.sz, false, t.u, t.v, by simp; omega⟩
     else ⟨t.sx, t.sy, t.sz, true, t.u, t.v, by simp; omega⟩
   | 2 =>
     if hu : t.u = 0 then ⟨!t.sx, t.sy, t.sz, false, 0, t.v, by simp; omega⟩
     else ⟨t.sx, t.sy, t.sz, true, t.u - 1, t.v, by simp; omega⟩
 else
   have hlt : t.u + t.v + 1 < N := by
     have := t.huv; have hkt : t.kind = true := Bool.eq_true_of_not_eq_false hk
     simp [hkt] at this; exact this
   match r with
   | 0 => ⟨t.sx, t.sy, t.sz, false, t.u, t.v + 1, by simp; omega⟩
   | 1 => ⟨t.sx, t.sy, t.sz, false, t.u, t.v, by simp; omega⟩
   | 2 => ⟨t.sx, t.sy, t.sz, false, t.u + 1, t.v, by simp; omega⟩
lemma OctT.oppRaw_invol {N : ℕ} (t : OctT N) (r : Fin 3) : (t.oppRaw r).oppRaw r = t := by
 rcases t with ⟨sx, sy, sz, kind, u, v, huv⟩
 unfold OctT.oppRaw
 cases kind
 · fin_cases r
   · by_cases hv : v = 0
     · simp [hv]
     · simp only [hv, ↓reduceDIte, Bool.true_eq_false]; apply OctT.ext <;> simp <;> omega
   · by_cases hw : u + v + 1 = N
     · simp [hw]
     · simp only [hw, ↓reduceDIte, Bool.true_eq_false]
   · by_cases hu : u = 0
     · simp [hu]
     · simp only [hu, ↓reduceDIte, Bool.true_eq_false]; apply OctT.ext <;> simp <;> omega
 · fin_cases r
   · simp only [Bool.true_eq_false, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
     apply OctT.ext <;> simp
   · have hne : u + v + 1 ≠ N := by simp at huv; omega
     simp only [Bool.true_eq_false, ↓reduceDIte, hne]
   · simp only [Bool.true_eq_false, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
     apply OctT.ext <;> simp
lemma OctT.oppRaw_ne {N : ℕ} (t : OctT N) (r : Fin 3) : t.oppRaw r ≠ t := by
 intro h
 rcases t with ⟨sx, sy, sz, kind, u, v, huv⟩
 unfold OctT.oppRaw at h
 cases kind
 · fin_cases r
   · by_cases hv : v = 0
     · simp [hv] at h
     · simp [hv] at h
   · by_cases hw : u + v + 1 = N
     · simp [hw] at h
     · simp [hw] at h
   · by_cases hu : u = 0
     · simp [hu] at h
     · simp [hu] at h
 · fin_cases r <;> simp at h
lemma OctT.oppRaw_neg {N : ℕ} (t : OctT N) (r : Fin 3) :
   t.neg.oppRaw r = (t.oppRaw r).neg := by
 rcases t with ⟨sx, sy, sz, kind, u, v, huv⟩
 unfold OctT.oppRaw OctT.neg
 cases kind
 · fin_cases r
   · by_cases hv : v = 0 <;> simp [hv]
   · by_cases hw : u + v + 1 = N <;> simp [hw]
   · by_cases hu : u = 0 <;> simp [hu]
 · fin_cases r <;> simp
def fin3Rev (i : Fin 3) : Fin 3 :=
 match i with
 | 0 => 2
 | 1 => 1
 | 2 => 0
@[simp] lemma fin3Rev_invol (i : Fin 3) : fin3Rev (fin3Rev i) = i := by fin_cases i <;> rfl
def OctT.rawOfEdge {N : ℕ} (t : OctT N) (i : Fin 3) : Fin 3 :=
 if t.parity then fin3Rev i else i
def OctT.oppTri {N : ℕ} (t : OctT N) (i : Fin 3) : OctT N :=
 t.oppRaw (t.rawOfEdge i)
def OctT.oppIdx {N : ℕ} (t : OctT N) (i : Fin 3) : Fin 3 :=
 let r := t.rawOfEdge i
 let t' := t.oppRaw r
 if t'.parity then fin3Rev r else r
def fin3Next (r : Fin 3) : Fin 3 :=
 match r with
 | 0 => 1
 | 1 => 2
 | 2 => 0
lemma OctT.opp_invol {N : ℕ} (t : OctT N) (i : Fin 3) :
   (t.oppTri i).oppTri (t.oppIdx i) = t /\ (t.oppTri i).oppIdx (t.oppIdx i) = i := by
 set r := t.rawOfEdge i
 set t' := t.oppRaw r
 have hr' : t'.rawOfEdge (t.oppIdx i) = r := by
   unfold OctT.rawOfEdge OctT.oppIdx
   change (if t'.parity then fin3Rev (if t'.parity then fin3Rev r else r) else (if t'.parity then fin3Rev r else r)) = r
   cases t'.parity <;> simp
 have ht'' : t'.oppTri (t.oppIdx i) = t := by
   unfold OctT.oppTri; rw [hr']; exact OctT.oppRaw_invol t r
 refine ⟨ht'', ?_⟩
 unfold OctT.oppIdx
 change (if (t'.oppRaw (t'.rawOfEdge (t.oppIdx i))).parity then fin3Rev (t'.rawOfEdge (t.oppIdx i))
   else t'.rawOfEdge (t.oppIdx i)) = i
 rw [hr', OctT.oppRaw_invol t r]
 dsimp [r, OctT.rawOfEdge]
 cases t.parity <;> simp
lemma OctT.opp_edge {N : ℕ} (t : OctT N) (i : Fin 3) :
   (t.oppTri i).edge (t.oppIdx i) = ((t.edge i).2, (t.edge i).1) := by
 have hraw : ∀ (s : OctT N) (r : Fin 3),
     ((s.oppRaw r).parity = s.parity →
       (s.oppRaw r).rawV r = s.rawV (fin3Next r) /\ (s.oppRaw r).rawV (fin3Next r) = s.rawV r) ∧
     ((s.oppRaw r).parity ≠ s.parity →
       (s.oppRaw r).rawV r = s.rawV r /\ (s.oppRaw r).rawV (fin3Next r) = s.rawV (fin3Next r)) := by
   intro s r
   rcases s with ⟨sx, sy, sz, kind, u, v, huv⟩
   unfold OctT.oppRaw OctT.rawV OctT.parity fin3Next
   cases kind
   · simp only [Bool.false_eq_true, ↓reduceIte] at huv
     fin_cases r
     · by_cases hv : v = 0
       · constructor
         · intro hp; cases sx <;> cases sy <;> cases sz <;> simp [hv] at hp
         · intro _; simp only [hv, ↓reduceDIte]; constructor <;> apply OctV.ext <;> simp <;> omega
       · constructor
         · intro _; simp only [hv, ↓reduceDIte, Bool.true_eq_false]; constructor <;> apply OctV.ext <;> simp <;> omega
         · intro hp; simp [hv] at hp
     · by_cases hw : u + v + 1 = N
       · have h0 : N - 1 - u - v = 0 := by omega
         constructor
         · intro hp; cases sx <;> cases sy <;> cases sz <;> simp [hw] at hp
         · intro _; simp only [hw, ↓reduceDIte]; constructor <;> apply OctV.ext <;> simp [h0]
       · constructor
         · intro _; simp only [hw, ↓reduceDIte, Bool.true_eq_false]; constructor <;> apply OctV.ext <;> simp <;> omega
         · intro hp; simp [hw] at hp
     · by_cases hu : u = 0
       · constructor
         · intro hp; cases sx <;> cases sy <;> cases sz <;> simp [hu] at hp
         · intro _; simp only [hu, ↓reduceDIte]; constructor <;> apply OctV.ext <;> simp <;> omega
       · constructor
         · intro _; simp only [hu, ↓reduceDIte, Bool.true_eq_false]; constructor <;> apply OctV.ext <;> simp <;> omega
         · intro hp; simp [hu] at hp
   · simp only [↓reduceIte] at huv
     fin_cases r
     · constructor
       · intro _; simp only [Bool.true_eq_false, ↓reduceDIte]; constructor <;> apply OctV.ext <;> simp <;> omega
       · intro hp; simp at hp
     · constructor
       · intro _; simp only [Bool.true_eq_false, ↓reduceDIte]; constructor <;> apply OctV.ext <;> simp <;> omega
       · intro hp; simp at hp
     · constructor
       · intro _; simp only [Bool.true_eq_false, ↓reduceDIte]; constructor <;> apply OctV.ext <;> simp <;> omega
       · intro hp; simp at hp
 have hedge_raw : ∀ (s : OctT N) (r : Fin 3),
     s.edge (if s.parity then fin3Rev r else r) =
     if s.parity then (s.rawV (fin3Next r), s.rawV r) else (s.rawV r, s.rawV (fin3Next r)) := by
   intro s r
   unfold OctT.edge OctT.vert
   cases hp : s.parity <;> fin_cases r <;> simp [fin3Rev, fin3Next]
 set r := t.rawOfEdge i
 have hi_eq : i = if t.parity then fin3Rev r else r := by
   dsimp [r, OctT.rawOfEdge]; cases t.parity <;> simp
 have hed_t : t.edge i =
     if t.parity then (t.rawV (fin3Next r), t.rawV r) else (t.rawV r, t.rawV (fin3Next r)) := by
   conv_lhs => rw [hi_eq]
   exact hedge_raw t r
 have hed_t' : (t.oppTri i).edge (t.oppIdx i) =
     if (t.oppRaw r).parity then ((t.oppRaw r).rawV (fin3Next r), (t.oppRaw r).rawV r)
     else ((t.oppRaw r).rawV r, (t.oppRaw r).rawV (fin3Next r)) :=
   hedge_raw (t.oppRaw r) r
 rw [hed_t, hed_t']
 by_cases hpar : (t.oppRaw r).parity = t.parity
 · obtain ⟨h0, h1⟩ := (hraw t r).1 hpar
   rw [hpar, h0, h1]; cases t.parity <;> simp
 · obtain ⟨h0, h1⟩ := (hraw t r).2 hpar
   have hnot : (t.oppRaw r).parity = !t.parity := by
     cases hp : t.parity <;> cases hp' : (t.oppRaw r).parity <;> simp_all
   rw [hnot, h0, h1]; cases t.parity <;> simp
lemma OctT.oppTri_sz_ne_iff_equator {N : ℕ} (t : OctT N) (i : Fin 3) :
   (t.oppTri i).sz ≠ t.sz ↔ (t.edge i).1.c = 0 /\ (t.edge i).2.c = 0 := by
 set r := t.rawOfEdge i
 have hed_c : ((t.edge i).1.c = 0 /\ (t.edge i).2.c = 0) ↔
     ((t.rawV r).c = 0 /\ (t.rawV (fin3Next r)).c = 0) := by
   unfold OctT.edge OctT.vert
   dsimp [r, OctT.rawOfEdge]
   cases hp : t.parity <;> fin_cases i <;> simp [fin3Rev, fin3Next, and_comm]
 rw [hed_c]
 change (t.oppRaw r).sz ≠ t.sz ↔ _
 suffices hgen : ∀ (s : OctT N) (r' : Fin 3),
     (s.oppRaw r').sz ≠ s.sz ↔ (s.rawV r').c = 0 /\ (s.rawV (fin3Next r')).c = 0 from hgen t r
 intro s r'
 rcases s with ⟨sx, sy, sz, kind, u, v, huv⟩
 unfold OctT.oppRaw OctT.rawV fin3Next
 cases kind
 · simp only [Bool.false_eq_true, ↓reduceIte] at huv
   fin_cases r'
   · by_cases hv : v = 0 <;> simp [hv, sgnZ] <;> omega
   · by_cases hw : u + v + 1 = N
     · have h0 : N - 1 - u - v = 0 := by omega
       simp [hw, h0, sgnZ]
     · simp [hw, sgnZ]; omega
   · by_cases hu : u = 0 <;> simp [hu, sgnZ] <;> omega
 · simp only [↓reduceIte] at huv
   fin_cases r' <;> simp [sgnZ] <;> omega
lemma OctT.opp_neg {N : ℕ} (t : OctT N) (i : Fin 3) :
   t.neg.oppTri (fin3Rev i) = (t.oppTri i).neg ∧
   t.neg.oppIdx (fin3Rev i) = fin3Rev (t.oppIdx i) := by
 have hr : t.neg.rawOfEdge (fin3Rev i) = t.rawOfEdge i := by
   unfold OctT.rawOfEdge; rw [OctT.parity_neg]; cases t.parity <;> simp
 constructor
 · unfold OctT.oppTri; rw [hr, OctT.oppRaw_neg]
 · dsimp only [OctT.oppIdx]; rw [hr, OctT.oppRaw_neg, OctT.parity_neg]
   cases (t.oppRaw (t.rawOfEdge i)).parity <;> simp
lemma OctT.edge_neg {N : ℕ} (t : OctT N) (i : Fin 3) :
   t.neg.edge (fin3Rev i) = ((t.edge i).2.neg, (t.edge i).1.neg) := by
 unfold OctT.edge
 fin_cases i
 · simp [fin3Rev, OctT.vert_neg_0, OctT.vert_neg_2]
 · simp [fin3Rev, OctT.vert_neg_1, OctT.vert_neg_2]
 · simp [fin3Rev, OctT.vert_neg_0, OctT.vert_neg_1]
lemma OctT.det3_int_verts {N : ℕ} (t : OctT N) :
   det3 ((t.vert 1).toIntE3 - (t.vert 0).toIntE3)
     ((t.vert 2).toIntE3 - (t.vert 0).toIntE3)
     (t.vert 0).toIntE3 = (N : ℝ) := by
 rcases t with ⟨sx, sy, sz, kind, u, v, huv⟩
 have hsgn_prod : (sgnZ sx : ℝ) * (sgnZ sy : ℝ) * (sgnZ sz : ℝ) =
     if (OctT.mk sx sy sz kind u v huv).parity then -1 else 1 := by
   cases sx <;> cases sy <;> cases sz <;> simp [OctT.parity, sgnZ]
 unfold OctT.vert OctT.rawV OctV.toIntE3
 cases kind
 · simp only [Bool.false_eq_true, ↓reduceIte] at huv
   have hw : ((N - 1 - u - v : ℕ) : ℝ) = (N : ℝ) - 1 - (u : ℝ) - (v : ℝ) := by
     have hnat : (N - 1 - u - v) + u + v + 1 = N := by omega
     have hcast : ((N - 1 - u - v : ℕ) : ℝ) + (u : ℝ) + (v : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hnat
     linarith
   cases hp : (OctT.mk sx sy sz false u v huv).parity <;>
     simp only [hp, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, det3_eq, PiLp.sub_apply, mk3_0, mk3_1, mk3_2,
       Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, hw]
   · rw [hp] at hsgn_prod; simp only [Bool.false_eq_true, ↓reduceIte] at hsgn_prod
     have htot :
         (((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * ↑v) * ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) -
         ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) * ((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * ↑v)) * ((sgnZ sx : ℝ) * ↑u) +
         (((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) * ((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * ↑u) -
         ((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * ↑u) * ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1))) * ((sgnZ sy : ℝ) * ↑v) +
         (((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * ↑u) * ((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * ↑v) -
         ((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * ↑v) * ((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * ↑u)) * ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) =
         ((sgnZ sx : ℝ) * (sgnZ sy : ℝ) * (sgnZ sz : ℝ)) * (N : ℝ) := by ring
     rw [htot, hsgn_prod, one_mul]
   · rw [hp] at hsgn_prod; simp only [↓reduceIte] at hsgn_prod
     have htot :
         (((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * ↑v) * ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) -
         ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) * ((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * ↑v)) * ((sgnZ sx : ℝ) * ↑u) +
         (((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) * ((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * ↑u) -
         ((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * ↑u) * ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v) - (sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1))) * ((sgnZ sy : ℝ) * ↑v) +
         (((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * ↑u) * ((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * ↑v) -
         ((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * ↑v) * ((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * ↑u)) * ((sgnZ sz : ℝ) * (↑N - 1 - ↑u - ↑v + 1)) =
         -((sgnZ sx : ℝ) * (sgnZ sy : ℝ) * (sgnZ sz : ℝ)) * (N : ℝ) := by ring
     rw [htot, hsgn_prod]; ring
 · simp only [↓reduceIte] at huv
   have hw : ((N - 2 - u - v : ℕ) : ℝ) = (N : ℝ) - 2 - (u : ℝ) - (v : ℝ) := by
     have hnat : (N - 2 - u - v) + u + v + 2 = N := by omega
     have hcast : ((N - 2 - u - v : ℕ) : ℝ) + (u : ℝ) + (v : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hnat
     linarith
   cases hp : (OctT.mk sx sy sz true u v huv).parity <;>
     simp only [hp, Bool.true_eq_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, det3_eq, PiLp.sub_apply,
       mk3_0, mk3_1, mk3_2, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, hw]
   · rw [hp] at hsgn_prod; simp only [Bool.false_eq_true, ↓reduceIte] at hsgn_prod
     have htot :
         (((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * (↑v + 1)) * ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) -
         ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) * ((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * (↑v + 1))) * ((sgnZ sx : ℝ) * (↑u + 1)) +
         (((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) * ((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * (↑u + 1)) -
         ((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * (↑u + 1)) * ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v))) * ((sgnZ sy : ℝ) * (↑v + 1)) +
         (((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * (↑u + 1)) * ((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * (↑v + 1)) -
         ((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * (↑v + 1)) * ((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * (↑u + 1))) * ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) =
         ((sgnZ sx : ℝ) * (sgnZ sy : ℝ) * (sgnZ sz : ℝ)) * (N : ℝ) := by ring
     rw [htot, hsgn_prod, one_mul]
   · rw [hp] at hsgn_prod; simp only [↓reduceIte] at hsgn_prod
     have htot :
         (((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * (↑v + 1)) * ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) -
         ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) * ((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * (↑v + 1))) * ((sgnZ sx : ℝ) * (↑u + 1)) +
         (((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) * ((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * (↑u + 1)) -
         ((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * (↑u + 1)) * ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v + 1) - (sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v))) * ((sgnZ sy : ℝ) * (↑v + 1)) +
         (((sgnZ sx : ℝ) * (↑u + 1) - (sgnZ sx : ℝ) * (↑u + 1)) * ((sgnZ sy : ℝ) * (↑v + 1) - (sgnZ sy : ℝ) * (↑v + 1)) -
         ((sgnZ sy : ℝ) * ↑v - (sgnZ sy : ℝ) * (↑v + 1)) * ((sgnZ sx : ℝ) * ↑u - (sgnZ sx : ℝ) * (↑u + 1))) * ((sgnZ sz : ℝ) * (↑N - 2 - ↑u - ↑v)) =
         -((sgnZ sx : ℝ) * (sgnZ sy : ℝ) * (sgnZ sz : ℝ)) * (N : ℝ) := by ring
     rw [htot, hsgn_prod]; ring
lemma OctT.edge_norm_sq_int {N : ℕ} (t : OctT N) (i j : Fin 3) (hij : i ≠ j) :
   ‖(t.vert i).toIntE3 - (t.vert j).toIntE3‖ ^ 2 = 2 := by
 have hsgn : ∀ b : Bool, (sgnZ b : ℝ) ^ 2 = 1 := fun b => by cases b <;> simp [sgnZ]
 suffices hraw : ∀ (r1 r2 : Fin 3), r1 ≠ r2 -> ‖(t.rawV r1).toIntE3 - (t.rawV r2).toIntE3‖ ^ 2 = 2 by
   by_cases hp : t.parity
   · let σ : Fin 3 -> Fin 3 := fun m => match m with | 0 => 0 | 1 => 2 | 2 => 1
     have hσ_inj : Function.Injective σ := by decide
     have hv : ∀ m, t.vert m = t.rawV (σ m) := fun m => by fin_cases m <;> simp [OctT.vert, hp, σ]
     rw [hv i, hv j]; exact hraw (σ i) (σ j) (hσ_inj.ne hij)
   · have hv : ∀ m, t.vert m = t.rawV m := fun m => by simp [OctT.vert, hp]
     rw [hv i, hv j]; exact hraw i j hij
 intro r1 r2 hr
 rcases t with ⟨sx, sy, sz, kind, u, v, huv⟩
 rw [norm_sq_e3]
 unfold OctT.rawV OctV.toIntE3
 cases kind
 · fin_cases r1 <;> fin_cases r2 <;>
     first | exact (hr rfl).elim |
     (simp only [↓reduceDIte, PiLp.sub_apply, mk3_0, mk3_1, mk3_2, Int.cast_mul, Int.cast_add,
       Int.cast_one, Int.cast_natCast];
      ring_nf; simp [hsgn]; norm_num)
 · fin_cases r1 <;> fin_cases r2 <;>
     first | exact (hr rfl).elim |
     (simp only [Bool.true_eq_false, ↓reduceDIte, PiLp.sub_apply, mk3_0, mk3_1, mk3_2,
       Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast];
      ring_nf; simp [hsgn]; norm_num)
def OctT.box {N : ℕ} (t : OctT N) : ℤ × ℤ × ℤ :=
 let w : ℕ := if t.kind then N - 2 - t.u - t.v else N - 1 - t.u - t.v
 (if t.sx then (t.u : ℤ) else -((t.u : ℤ) + 1),
  if t.sy then (t.v : ℤ) else -((t.v : ℤ) + 1),
  if t.sz then (w : ℤ) else -((w : ℤ) + 1))
lemma OctT.box_sign_bounds {N : ℕ} (t : OctT N) :
   (0 <= t.box.1 \/ t.box.1 + 1 <= 0) ∧
   (0 <= t.box.2.1 \/ t.box.2.1 + 1 <= 0) ∧
   (0 <= t.box.2.2 \/ t.box.2.2 + 1 <= 0) := by
 unfold OctT.box
 refine ⟨?_, ?_, ?_⟩
 · cases t.sx <;> simp <;> omega
 · cases t.sy <;> simp <;> omega
 · cases t.sz <;> simp <;> omega
lemma OctT.vert_in_box {N : ℕ} (t : OctT N) (i : Fin 3) :
   ((t.vert i).a = t.box.1 \/ (t.vert i).a = t.box.1 + 1) ∧
   ((t.vert i).b = t.box.2.1 \/ (t.vert i).b = t.box.2.1 + 1) ∧
   ((t.vert i).c = t.box.2.2 \/ (t.vert i).c = t.box.2.2 + 1) := by
 rcases t with ⟨sx, sy, sz, kind, u, v, huv⟩
 unfold OctT.vert OctT.rawV OctT.box
 cases kind <;> cases hp : (OctT.mk sx sy sz _ u v huv).parity <;> fin_cases i <;>
   cases sx <;> cases sy <;> cases sz <;>
   simp [hp, sgnZ] <;> omega
lemma OctT.corner_of_box_is_vert {N : ℕ} (t : OctT N) (v : OctV N)
   (ha : v.a = t.box.1 \/ v.a = t.box.1 + 1)
   (hb : v.b = t.box.2.1 \/ v.b = t.box.2.1 + 1)
   (hc : v.c = t.box.2.2 \/ v.c = t.box.2.2 + 1) :
   ∃ i : Fin 3, t.vert i = v := by
 have hlt := t.huv
 have hv := v.hsum
 suffices hraw : ∃ j : Fin 3, t.rawV j = v by
   obtain ⟨j, hj⟩ := hraw
   by_cases hp : t.parity
   · fin_cases j
     · exact ⟨0, by simpa [OctT.vert, hp] using hj⟩
     · exact ⟨2, by simpa [OctT.vert, hp] using hj⟩
     · exact ⟨1, by simpa [OctT.vert, hp] using hj⟩
   · exact ⟨j, by simp [OctT.vert, hp, hj]⟩
 unfold OctT.box at ha hb hc
 cases hk : t.kind
 · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlt ha hb hc
   set w : ℕ := N - 1 - t.u - t.v
   have hw : t.u + t.v + w + 1 = N := by omega
   have ha' : v.a = sgnZ t.sx * t.u \/ v.a = sgnZ t.sx * (t.u + 1) := by
     cases hx : t.sx <;> simp [hx, sgnZ] at ha ⊢ <;> omega
   have hb' : v.b = sgnZ t.sy * t.v \/ v.b = sgnZ t.sy * (t.v + 1) := by
     cases hy : t.sy <;> simp [hy, sgnZ] at hb ⊢ <;> omega
   have hc' : v.c = sgnZ t.sz * w \/ v.c = sgnZ t.sz * (w + 1) := by
     cases hz : t.sz <;> simp [hz, sgnZ] at hc ⊢ <;> omega
   rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2 <;> rcases hc' with hc1 | hc2
   · rw [ha1, hb1, hc1] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · refine ⟨0, OctV.ext ?_ ?_ ?_⟩ <;> simp [OctT.rawV, hk, w, ha1, hb1, hc2]
   · refine ⟨2, OctV.ext ?_ ?_ ?_⟩ <;> simp [OctT.rawV, hk, w, ha1, hb2, hc1]
   · rw [ha1, hb2, hc2] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · refine ⟨1, OctV.ext ?_ ?_ ?_⟩ <;> simp [OctT.rawV, hk, w, ha2, hb1, hc1]
   · rw [ha2, hb1, hc2] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · rw [ha2, hb2, hc1] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · rw [ha2, hb2, hc2] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
 · simp only [hk, ↓reduceIte] at hlt ha hb hc
   set w : ℕ := N - 2 - t.u - t.v
   have hw : t.u + t.v + w + 2 = N := by omega
   have ha' : v.a = sgnZ t.sx * t.u \/ v.a = sgnZ t.sx * (t.u + 1) := by
     cases hx : t.sx <;> simp [hx, sgnZ] at ha ⊢ <;> omega
   have hb' : v.b = sgnZ t.sy * t.v \/ v.b = sgnZ t.sy * (t.v + 1) := by
     cases hy : t.sy <;> simp [hy, sgnZ] at hb ⊢ <;> omega
   have hc' : v.c = sgnZ t.sz * w \/ v.c = sgnZ t.sz * (w + 1) := by
     cases hz : t.sz <;> simp [hz, sgnZ] at hc ⊢ <;> omega
   rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2 <;> rcases hc' with hc1 | hc2
   · rw [ha1, hb1, hc1] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · rw [ha1, hb1, hc2] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · rw [ha1, hb2, hc1] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · refine ⟨1, OctV.ext ?_ ?_ ?_⟩ <;> simp [OctT.rawV, hk, w, ha1, hb2, hc2]
   · rw [ha2, hb1, hc1] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
   · refine ⟨2, OctV.ext ?_ ?_ ?_⟩ <;> simp [OctT.rawV, hk, w, ha2, hb1, hc2]
   · refine ⟨0, OctV.ext ?_ ?_ ?_⟩ <;> simp [OctT.rawV, hk, w, ha2, hb2, hc1]
   · rw [ha2, hb2, hc2] at hv; simp only [abs_mul, abs_sgnZ, one_mul, abs_natCast_int, abs_natCast_add_one] at hv; omega
lemma OctT.opposite_edge_linf {N : ℕ} (t : OctT N) (i j1 j2 : Fin 3)
   (h1 : j1 ≠ i) (h2 : j2 ≠ i) (h12 : j1 ≠ j2) (α : ℝ) :
   let P := (1 - α) • (t.vert j1).toIntE3 + α • (t.vert j2).toIntE3
   ∃ k : Fin 3, |(P - (t.vert i).toIntE3).ofLp k| = 1 := by
 intro P
 have hraw : ∀ (s : OctT N) (r0 r1 r2 : Fin 3), r1 ≠ r0 -> r2 ≠ r0 -> r1 ≠ r2 →
     ∃ k : Fin 3, |(((1 - α) • (s.rawV r1).toIntE3 + α • (s.rawV r2).toIntE3) - (s.rawV r0).toIntE3).ofLp k| = 1 := by
   intro s r0 r1 r2 hr1 hr2 hr12
   rcases s with ⟨sx, sy, sz, kind, u, v, huv⟩
   unfold OctT.rawV OctV.toIntE3
   cases kind
   · fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;>
       first | exact (hr1 rfl).elim | exact (hr2 rfl).elim | exact (hr12 rfl).elim |
       (first | (refine ⟨0, ?_⟩; simp; cases sx <;> simp [sgnZ] <;> ring_nf <;> norm_num; done)
              | (refine ⟨1, ?_⟩; simp; cases sy <;> simp [sgnZ] <;> ring_nf <;> norm_num; done)
              | (refine ⟨2, ?_⟩; simp; cases sz <;> simp [sgnZ] <;> ring_nf <;> norm_num; done))
   · fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;>
       first | exact (hr1 rfl).elim | exact (hr2 rfl).elim | exact (hr12 rfl).elim |
       (first | (refine ⟨0, ?_⟩; simp; cases sx <;> simp [sgnZ] <;> ring_nf <;> norm_num; done)
              | (refine ⟨1, ?_⟩; simp; cases sy <;> simp [sgnZ] <;> ring_nf <;> norm_num; done)
              | (refine ⟨2, ?_⟩; simp; cases sz <;> simp [sgnZ] <;> ring_nf <;> norm_num; done))
 by_cases hp : t.parity
 · let σ : Fin 3 -> Fin 3 := fun m => match m with | 0 => 0 | 1 => 2 | 2 => 1
   have hσ_inj : Function.Injective σ := by decide
   have hv : ∀ m, t.vert m = t.rawV (σ m) := fun m => by fin_cases m <;> simp [OctT.vert, hp, σ]
   simpa [P, hv] using hraw t (σ i) (σ j1) (σ j2) (hσ_inj.ne h1) (hσ_inj.ne h2) (hσ_inj.ne h12)
 · have hv : ∀ m, t.vert m = t.rawV m := fun m => by simp [OctT.vert, hp]
   simpa [P, hv] using hraw t i j1 j2 h1 h2 h12
lemma box_mono_aux {x0 x1 x2 m0 m1 m2 M0 M1 M2 N : ℤ}
   (h0 : x0 = m0 \/ x0 = M0) (h1 : x1 = m1 \/ x1 = M1) (h2 : x2 = m2 \/ x2 = M2)
   (hm0 : |m0| <= |M0| /\ |M0| <= |m0| + 1) (hm1 : |m1| <= |M1| /\ |M1| <= |m1| + 1)
   (hm2 : |m2| <= |M2| /\ |M2| <= |m2| + 1)
   (hsum : |x0| + |x1| + |x2| = N)
   (huniq : ∀ y0 y1 y2, (y0 = m0 \/ y0 = M0) -> (y1 = m1 \/ y1 = M1) -> (y2 = m2 \/ y2 = M2) →
     |y0| + |y1| + |y2| = N -> y0 = x0 /\ y1 = x1 /\ y2 = x2) :
   (|x0| = |m0| /\ |x1| = |m1| /\ |x2| = |m2|) ∨
   (|x0| = |M0| /\ |x1| = |M1| /\ |x2| = |M2|) := by
 by_contra hmix
 rcases h0 with hx0 | hx0 <;> rcases h1 with hx1 | hx1 <;> rcases h2 with hx2 | hx2
 · exact hmix (Or.inl ⟨by rw [hx0], by rw [hx1], by rw [hx2]⟩)
 · by_cases e2 : |m2| = |M2|
   · exact hmix (Or.inl ⟨by rw [hx0], by rw [hx1], by rw [hx2, e2]⟩)
   · by_cases e0 : |m0| = |M0|
     · by_cases e1 : |m1| = |M1|
       · exact hmix (Or.inr ⟨by rw [hx0, e0], by rw [hx1, e1], by rw [hx2]⟩)
       · have hd := huniq m0 M1 m2 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
         exact e1 (by rw [<- hx1, <- hd.2.1])
     · have hd := huniq M0 m1 m2 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
       exact e0 (by rw [<- hx0, <- hd.1])
 · by_cases e1 : |m1| = |M1|
   · exact hmix (Or.inl ⟨by rw [hx0], by rw [hx1, e1], by rw [hx2]⟩)
   · by_cases e0 : |m0| = |M0|
     · by_cases e2 : |m2| = |M2|
       · exact hmix (Or.inr ⟨by rw [hx0, e0], by rw [hx1], by rw [hx2, e2]⟩)
       · have hd := huniq m0 m1 M2 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
         exact e2 (by rw [<- hx2, <- hd.2.2])
     · have hd := huniq M0 m1 m2 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
       exact e0 (by rw [<- hx0, <- hd.1])
 · by_cases e0 : |m0| = |M0|
   · exact hmix (Or.inr ⟨by rw [hx0, e0], by rw [hx1], by rw [hx2]⟩)
   · by_cases e1 : |m1| = |M1|
     · by_cases e2 : |m2| = |M2|
       · exact hmix (Or.inl ⟨by rw [hx0], by rw [hx1, e1], by rw [hx2, e2]⟩)
       · have hd := huniq M0 M1 m2 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
         exact e0 (by rw [<- hx0, <- hd.1])
     · have hd := huniq M0 m1 M2 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
       exact e0 (by rw [<- hx0, <- hd.1])
 · by_cases e0 : |m0| = |M0|
   · exact hmix (Or.inl ⟨by rw [hx0, e0], by rw [hx1], by rw [hx2]⟩)
   · by_cases e1 : |m1| = |M1|
     · by_cases e2 : |m2| = |M2|
       · exact hmix (Or.inr ⟨by rw [hx0], by rw [hx1, e1], by rw [hx2, e2]⟩)
       · have hd := huniq m0 m1 M2 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
         exact e2 (by rw [<- hx2, <- hd.2.2])
     · have hd := huniq m0 M1 m2 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
       exact e1 (by rw [<- hx1, <- hd.2.1])
 · by_cases e1 : |m1| = |M1|
   · exact hmix (Or.inr ⟨by rw [hx0], by rw [hx1, e1], by rw [hx2]⟩)
   · by_cases e0 : |m0| = |M0|
     · by_cases e2 : |m2| = |M2|
       · exact hmix (Or.inl ⟨by rw [hx0, e0], by rw [hx1], by rw [hx2, e2]⟩)
       · have hd := huniq M0 M1 m2 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
         exact e1 (by rw [<- hx1, <- hd.2.1])
     · have hd := huniq m0 M1 M2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
       exact e1 (by rw [<- hx1, <- hd.2.1])
 · by_cases e2 : |m2| = |M2|
   · exact hmix (Or.inr ⟨by rw [hx0], by rw [hx1], by rw [hx2, e2]⟩)
   · by_cases e0 : |m0| = |M0|
     · by_cases e1 : |m1| = |M1|
       · exact hmix (Or.inl ⟨by rw [hx0, e0], by rw [hx1, e1], by rw [hx2]⟩)
       · have hd := huniq M0 m1 M2 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
         exact e2 (by rw [<- hx2, <- hd.2.2])
     · have hd := huniq m0 M1 M2 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (by rw [hx0, hx1, hx2] at hsum; omega)
       exact e2 (by rw [<- hx2, <- hd.2.2])
 · exact hmix (Or.inr ⟨by rw [hx0], by rw [hx1], by rw [hx2]⟩)
lemma box_inter_lemma (N : ℕ) (a0 a1 a2 b0 b1 b2 : ℤ)
   (ha0 : 0 <= a0 \/ a0 + 1 <= 0) (ha1 : 0 <= a1 \/ a1 + 1 <= 0) (ha2 : 0 <= a2 \/ a2 + 1 <= 0)
   (P Q : E3)
   (hP0 : (a0 : ℝ) <= P 0 /\ P 0 <= (a0 : ℝ) + 1)
   (hP1 : (a1 : ℝ) <= P 1 /\ P 1 <= (a1 : ℝ) + 1)
   (hP2 : (a2 : ℝ) <= P 2 /\ P 2 <= (a2 : ℝ) + 1)
   (hQ0 : (b0 : ℝ) <= Q 0 /\ Q 0 <= (b0 : ℝ) + 1)
   (hQ1 : (b1 : ℝ) <= Q 1 /\ Q 1 <= (b1 : ℝ) + 1)
   (hQ2 : (b2 : ℝ) <= Q 2 /\ Q 2 <= (b2 : ℝ) + 1)
   (hPl1 : |P 0| + |P 1| + |P 2| = (N : ℝ))
   (hclose0 : |P 0 - Q 0| < 1 / 6) (hclose1 : |P 1 - Q 1| < 1 / 6) (hclose2 : |P 2 - Q 2| < 1 / 6) :
   ∃ V : OctV N,
     (V.a = a0 \/ V.a = a0 + 1) /\ (V.b = a1 \/ V.b = a1 + 1) /\ (V.c = a2 \/ V.c = a2 + 1) ∧
     (V.a = b0 \/ V.a = b0 + 1) /\ (V.b = b1 \/ V.b = b1 + 1) /\ (V.c = b2 \/ V.c = b2 + 1) ∧
     ((∀ W : OctV N,
       (W.a = a0 \/ W.a = a0 + 1) -> (W.b = a1 \/ W.b = a1 + 1) -> (W.c = a2 \/ W.c = a2 + 1) →
       (W.a = b0 \/ W.a = b0 + 1) -> (W.b = b1 \/ W.b = b1 + 1) -> (W.c = b2 \/ W.c = b2 + 1) →
       W = V) →
       (|P 0 - V.a| < 2 / 3 /\ |P 1 - V.b| < 2 / 3 /\ |P 2 - V.c| < 2 / 3 ∧
        |Q 0 - V.a| < 5 / 6 /\ |Q 1 - V.b| < 5 / 6 /\ |Q 2 - V.c| < 5 / 6)) := by
 let l0 : ℤ := max a0 b0; let r0 : ℤ := min (a0 + 1) (b0 + 1)
 let l1 : ℤ := max a1 b1; let r1 : ℤ := min (a1 + 1) (b1 + 1)
 let l2 : ℤ := max a2 b2; let r2 : ℤ := min (a2 + 1) (b2 + 1)
 have hlr0 : l0 <= r0 /\ r0 <= l0 + 1 := by
   have h1 : (a0 : ℝ) <= (b0 : ℝ) + 1 + 1 / 6 := by linarith [abs_lt.mp hclose0]
   have h2 : (b0 : ℝ) <= (a0 : ℝ) + 1 + 1 / 6 := by linarith [abs_lt.mp hclose0]
   have hi1 : a0 <= b0 + 1 := by
     by_contra h; push Not at h
     have : (b0 + 2 : ℤ) <= a0 := by omega
     have : (b0 : ℝ) + 2 <= (a0 : ℝ) := by exact_mod_cast this
     linarith
   have hi2 : b0 <= a0 + 1 := by
     by_contra h; push Not at h
     have : (a0 + 2 : ℤ) <= b0 := by omega
     have : (a0 : ℝ) + 2 <= (b0 : ℝ) := by exact_mod_cast this
     linarith
   dsimp [l0, r0]; omega
 have hlr1 : l1 <= r1 /\ r1 <= l1 + 1 := by
   have h1 : (a1 : ℝ) <= (b1 : ℝ) + 1 + 1 / 6 := by linarith [abs_lt.mp hclose1]
   have h2 : (b1 : ℝ) <= (a1 : ℝ) + 1 + 1 / 6 := by linarith [abs_lt.mp hclose1]
   have hi1 : a1 <= b1 + 1 := by
     by_contra h; push Not at h
     have : (b1 + 2 : ℤ) <= a1 := by omega
     have : (b1 : ℝ) + 2 <= (a1 : ℝ) := by exact_mod_cast this
     linarith
   have hi2 : b1 <= a1 + 1 := by
     by_contra h; push Not at h
     have : (a1 + 2 : ℤ) <= b1 := by omega
     have : (a1 : ℝ) + 2 <= (b1 : ℝ) := by exact_mod_cast this
     linarith
   dsimp [l1, r1]; omega
 have hlr2 : l2 <= r2 /\ r2 <= l2 + 1 := by
   have h1 : (a2 : ℝ) <= (b2 : ℝ) + 1 + 1 / 6 := by linarith [abs_lt.mp hclose2]
   have h2 : (b2 : ℝ) <= (a2 : ℝ) + 1 + 1 / 6 := by linarith [abs_lt.mp hclose2]
   have hi1 : a2 <= b2 + 1 := by
     by_contra h; push Not at h
     have : (b2 + 2 : ℤ) <= a2 := by omega
     have : (b2 : ℝ) + 2 <= (a2 : ℝ) := by exact_mod_cast this
     linarith
   have hi2 : b2 <= a2 + 1 := by
     by_contra h; push Not at h
     have : (a2 + 2 : ℤ) <= b2 := by omega
     have : (a2 : ℝ) + 2 <= (b2 : ℝ) := by exact_mod_cast this
     linarith
   dsimp [l2, r2]; omega
 have clamp1 : ∀ (a b l r : ℤ) (p q : ℝ),
     l = max a b -> r = min (a + 1) (b + 1) -> l <= r →
     (a : ℝ) <= p -> p <= (a : ℝ) + 1 -> (b : ℝ) <= q -> q <= (b : ℝ) + 1 -> |p - q| < 1 / 6 →
     ∃ c : ℝ, (l : ℝ) <= c /\ c <= (r : ℝ) /\ |c - p| < 1 / 6 := by
   intro a b l r p q hl hr hlr hp1 hp2 hq1 hq2 hcl
   refine ⟨max (l : ℝ) (min (r : ℝ) p), ?_, ?_, ?_⟩
   · exact le_max_left _ _
   · exact max_le (by exact_mod_cast hlr) (min_le_left _ _)
   · rw [abs_lt]
     have hlr' : (l : ℝ) <= (r : ℝ) := by exact_mod_cast hlr
     have hmax : (l : ℝ) = max (a : ℝ) (b : ℝ) := by rw [hl]; push_cast; rfl
     have hmin : (r : ℝ) = min ((a : ℝ) + 1) ((b : ℝ) + 1) := by rw [hr]; push_cast; rfl
     have hcl' := abs_lt.mp hcl
     constructor
     ·
       have : p - 1 / 6 < min (r : ℝ) p := lt_min (by rw [hmin]; exact lt_min (by linarith) (by linarith)) (by linarith)
       linarith [le_max_right (l : ℝ) (min (r : ℝ) p)]
     ·
       have h1 : (l : ℝ) < p + 1 / 6 := by rw [hmax]; exact max_lt (by linarith) (by linarith)
       have h2 : min (r : ℝ) p < p + 1 / 6 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
       linarith [max_lt h1 h2]
 obtain ⟨c0, hc0l, hc0r, hcp0⟩ := clamp1 a0 b0 l0 r0 (P 0) (Q 0) rfl rfl hlr0.1 hP0.1 hP0.2 hQ0.1 hQ0.2 hclose0
 obtain ⟨c1, hc1l, hc1r, hcp1⟩ := clamp1 a1 b1 l1 r1 (P 1) (Q 1) rfl rfl hlr1.1 hP1.1 hP1.2 hQ1.1 hQ1.2 hclose1
 obtain ⟨c2, hc2l, hc2r, hcp2⟩ := clamp1 a2 b2 l2 r2 (P 2) (Q 2) rfl rfl hlr2.1 hP2.1 hP2.2 hQ2.1 hQ2.2 hclose2
 have hbox_sub : ∀ (a l r : ℤ), (0 <= a \/ a + 1 <= 0) -> a <= l -> r <= a + 1 -> l <= r →
     (0 <= l \/ r <= 0) := by intro a l r ha hl hr hlr; omega
 have hs0 : 0 <= l0 \/ r0 <= 0 := hbox_sub a0 l0 r0 ha0 (le_max_left _ _) (min_le_left _ _) hlr0.1
 have hs1 : 0 <= l1 \/ r1 <= 0 := hbox_sub a1 l1 r1 ha1 (le_max_left _ _) (min_le_left _ _) hlr1.1
 have hs2 : 0 <= l2 \/ r2 <= 0 := hbox_sub a2 l2 r2 ha2 (le_max_left _ _) (min_le_left _ _) hlr2.1
 have habs_ord : ∀ (l r : ℤ) (c : ℝ), (0 <= l \/ r <= 0) -> l <= r -> r <= l + 1 -> (l : ℝ) <= c -> c <= (r : ℝ) →
     ∃ m M : ℤ,
       (|m| <= |M| /\ |M| <= |m| + 1 /\ ((|m| : ℤ) : ℝ) <= |c| /\ |c| <= ((|M| : ℤ) : ℝ) ∧
         (m = l \/ m = r) /\ (M = l \/ M = r) /\ |c| - ((|m| : ℤ) : ℝ) = |c - (m : ℝ)| ∧
         ((|M| : ℤ) : ℝ) - |c| = |c - (M : ℝ)|) := by
   intro l r c hs hlr hlr1 hcl hcr
   by_cases h0 : 0 <= l
   · have hcr0 : (0 : ℝ) <= c := le_trans (by exact_mod_cast h0) hcl
     have hl_abs : |l| = l := abs_of_nonneg h0
     have hr_abs : |r| = r := abs_of_nonneg (le_trans h0 hlr)
     refine ⟨l, r, by rw [hl_abs, hr_abs]; omega, by rw [hl_abs, hr_abs]; omega, ?_, ?_, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
     · rw [abs_of_nonneg hcr0, hl_abs]; exact hcl
     · rw [abs_of_nonneg hcr0, hr_abs]; exact hcr
     · rw [abs_of_nonneg hcr0, abs_of_nonneg (sub_nonneg.mpr hcl), hl_abs]
     · rw [abs_of_nonneg hcr0, abs_of_nonpos (sub_nonpos.mpr hcr), hr_abs]; ring
   · have hr0 : r <= 0 := hs.resolve_left h0
     have hcr0 : c <= 0 := le_trans hcr (by exact_mod_cast hr0)
     have hr_abs : |r| = -r := abs_of_nonpos hr0
     have hl_abs : |l| = -l := abs_of_nonpos (le_trans hlr hr0)
     refine ⟨r, l, by rw [hr_abs, hl_abs]; omega, by rw [hr_abs, hl_abs]; omega, ?_, ?_, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
     · rw [abs_of_nonpos hcr0, hr_abs]; push_cast; linarith
     · rw [abs_of_nonpos hcr0, hl_abs]; push_cast; linarith
     · rw [abs_of_nonpos hcr0, abs_of_nonpos (sub_nonpos.mpr hcr), hr_abs]; push_cast; ring
     · rw [abs_of_nonpos hcr0, abs_of_nonneg (sub_nonneg.mpr hcl), hl_abs]; push_cast; ring
 obtain ⟨m0, M0, ho0⟩ := habs_ord l0 r0 c0 hs0 hlr0.1 hlr0.2 hc0l hc0r
 obtain ⟨m1, M1, ho1⟩ := habs_ord l1 r1 c1 hs1 hlr1.1 hlr1.2 hc1l hc1r
 obtain ⟨m2, M2, ho2⟩ := habs_ord l2 r2 c2 hs2 hlr2.1 hlr2.2 hc2l hc2r
 have hcl1 : |(|c0| + |c1| + |c2|) - (N : ℝ)| < 1 / 2 := by
   rw [<- hPl1]
   have e0 : abs (|c0| - |P 0|) < 1 / 6 := lt_of_le_of_lt (abs_abs_sub_abs_le c0 (P 0)) hcp0
   have e1 : abs (|c1| - |P 1|) < 1 / 6 := lt_of_le_of_lt (abs_abs_sub_abs_le c1 (P 1)) hcp1
   have e2 : abs (|c2| - |P 2|) < 1 / 6 := lt_of_le_of_lt (abs_abs_sub_abs_le c2 (P 2)) hcp2
   rw [abs_lt] at e0 e1 e2 ⊢
   constructor <;> linarith
 have hmin_le : |m0| + |m1| + |m2| <= (N : ℤ) := by
   by_contra hgt; push Not at hgt
   have h1 : ((N : ℤ) + 1 : ℤ) <= |m0| + |m1| + |m2| := by omega
   have h1r : (N : ℝ) + 1 <= ((|m0| : ℤ) : ℝ) + ((|m1| : ℤ) : ℝ) + ((|m2| : ℤ) : ℝ) := by exact_mod_cast h1
   linarith [abs_lt.mp hcl1, ho0.2.2.1, ho1.2.2.1, ho2.2.2.1]
 have hmax_ge : (N : ℤ) <= |M0| + |M1| + |M2| := by
   by_contra hlt; push Not at hlt
   have h1 : |M0| + |M1| + |M2| <= (N : ℤ) - 1 := by omega
   have h1r : ((|M0| : ℤ) : ℝ) + ((|M1| : ℤ) : ℝ) + ((|M2| : ℤ) : ℝ) <= (N : ℝ) - 1 := by exact_mod_cast h1
   linarith [abs_lt.mp hcl1, ho0.2.2.2.1, ho1.2.2.2.1, ho2.2.2.2.1]
 have hmem_box : ∀ (x : ℤ) (a b l r : ℤ), l = max a b -> r = min (a + 1) (b + 1) -> l <= r →
     (x = l \/ x = r) -> (x = a \/ x = a + 1) /\ (x = b \/ x = b + 1) := by
   intro x a b l r hl hr hlr hx; subst hl hr; omega
 have hm0_bd : |m0| <= |M0| /\ |M0| <= |m0| + 1 := ⟨ho0.1, ho0.2.1⟩
 have hm1_bd : |m1| <= |M1| /\ |M1| <= |m1| + 1 := ⟨ho1.1, ho1.2.1⟩
 have hm2_bd : |m2| <= |M2| /\ |M2| <= |m2| + 1 := ⟨ho2.1, ho2.2.1⟩
 have hex_corner : ∃ (x0 x1 x2 : ℤ), (x0 = m0 \/ x0 = M0) /\ (x1 = m1 \/ x1 = M1) /\ (x2 = m2 \/ x2 = M2) ∧
     |x0| + |x1| + |x2| = (N : ℤ) := by
   by_cases h1 : |m0| + |m1| + |m2| = (N : ℤ)
   · exact ⟨m0, m1, m2, Or.inl rfl, Or.inl rfl, Or.inl rfl, h1⟩
   · have hlt1 : |m0| + |m1| + |m2| < (N : ℤ) := lt_of_le_of_ne hmin_le h1
     by_cases h2 : |M0| + |m1| + |m2| = (N : ℤ)
     · exact ⟨M0, m1, m2, Or.inr rfl, Or.inl rfl, Or.inl rfl, h2⟩
     · have hlt2 : |M0| + |m1| + |m2| < (N : ℤ) := lt_of_le_of_ne (by omega) h2
       by_cases h3 : |M0| + |M1| + |m2| = (N : ℤ)
       · exact ⟨M0, M1, m2, Or.inr rfl, Or.inr rfl, Or.inl rfl, h3⟩
       · have hlt3 : |M0| + |M1| + |m2| < (N : ℤ) := lt_of_le_of_ne (by omega) h3
         exact ⟨M0, M1, M2, Or.inr rfl, Or.inr rfl, Or.inr rfl, by omega⟩
 obtain ⟨vx, vy, vz, hvx, hvy, hvz, hvsum⟩ := hex_corner
 let V : OctV N := ⟨vx, vy, vz, hvsum⟩
 have hVx_lr : V.a = l0 \/ V.a = r0 := by rcases hvx with rfl | rfl; exact ho0.2.2.2.2.1; exact ho0.2.2.2.2.2.1
 have hVy_lr : V.b = l1 \/ V.b = r1 := by rcases hvy with rfl | rfl; exact ho1.2.2.2.2.1; exact ho1.2.2.2.2.2.1
 have hVz_lr : V.c = l2 \/ V.c = r2 := by rcases hvz with rfl | rfl; exact ho2.2.2.2.2.1; exact ho2.2.2.2.2.2.1
 have hVab0 := hmem_box V.a a0 b0 l0 r0 rfl rfl hlr0.1 hVx_lr
 have hVab1 := hmem_box V.b a1 b1 l1 r1 rfl rfl hlr1.1 hVy_lr
 have hVab2 := hmem_box V.c a2 b2 l2 r2 rfl rfl hlr2.1 hVz_lr
 refine ⟨V, hVab0.1, hVab1.1, hVab2.1, hVab0.2, hVab1.2, hVab2.2, ?_⟩
 intro huniq
 have hmono : (|V.a| = |m0| /\ |V.b| = |m1| /\ |V.c| = |m2|) ∨
              (|V.a| = |M0| /\ |V.b| = |M1| /\ |V.c| = |M2|) := by
   refine box_mono_aux hvx hvy hvz hm0_bd hm1_bd hm2_bd hvsum ?_
   intro y0 y1 y2 hy0 hy1 hy2 hys
   have hy0' : y0 = l0 \/ y0 = r0 := by rcases hy0 with rfl | rfl; exact ho0.2.2.2.2.1; exact ho0.2.2.2.2.2.1
   have hy1' : y1 = l1 \/ y1 = r1 := by rcases hy1 with rfl | rfl; exact ho1.2.2.2.2.1; exact ho1.2.2.2.2.2.1
   have hy2' : y2 = l2 \/ y2 = r2 := by rcases hy2 with rfl | rfl; exact ho2.2.2.2.2.1; exact ho2.2.2.2.2.2.1
   let W : OctV N := ⟨y0, y1, y2, hys⟩
   have hW0 := hmem_box W.a a0 b0 l0 r0 rfl rfl hlr0.1 hy0'
   have hW1 := hmem_box W.b a1 b1 l1 r1 rfl rfl hlr1.1 hy1'
   have hW2 := hmem_box W.c a2 b2 l2 r2 rfl rfl hlr2.1 hy2'
   have hWV := huniq W hW0.1 hW1.1 hW2.1 hW0.2 hW1.2 hW2.2
   exact ⟨congrArg OctV.a hWV, congrArg OctV.b hWV, congrArg OctV.c hWV⟩
 have heq_of_abs : ∀ (x y l r : ℤ), (0 <= l \/ r <= 0) -> l <= r -> (x = l \/ x = r) -> (y = l \/ y = r) -> |x| = |y| -> x = y := by
   intro x y l r hs hlr hx hy habs
   rcases hs with h0 | h0
   · have hx0 : 0 <= x := by rcases hx with rfl | rfl <;> omega
     have hy0 : 0 <= y := by rcases hy with rfl | rfl <;> omega
     rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at habs; exact habs
   · have hx0 : x <= 0 := by rcases hx with rfl | rfl <;> omega
     have hy0 : y <= 0 := by rcases hy with rfl | rfl <;> omega
     rw [abs_of_nonpos hx0, abs_of_nonpos hy0] at habs; omega
 have hsum_c : |c0 - (V.a : ℝ)| + |c1 - (V.b : ℝ)| + |c2 - (V.c : ℝ)| < 1 / 2 := by
   rcases hmono with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
   · have e0 : V.a = m0 := heq_of_abs V.a m0 l0 r0 hs0 hlr0.1 hVx_lr ho0.2.2.2.2.1 h0
     have e1 : V.b = m1 := heq_of_abs V.b m1 l1 r1 hs1 hlr1.1 hVy_lr ho1.2.2.2.2.1 h1
     have e2 : V.c = m2 := heq_of_abs V.c m2 l2 r2 hs2 hlr2.1 hVz_lr ho2.2.2.2.2.1 h2
     rw [e0, e1, e2, <- ho0.2.2.2.2.2.2.1, <- ho1.2.2.2.2.2.2.1, <- ho2.2.2.2.2.2.2.1]
     have hN : ((|m0| : ℤ) : ℝ) + ((|m1| : ℤ) : ℝ) + ((|m2| : ℤ) : ℝ) = (N : ℝ) := by
       have : |m0| + |m1| + |m2| = (N : ℤ) := by rw [<- h0, <- h1, <- h2]; exact hvsum
       exact_mod_cast this
     linarith [abs_lt.mp hcl1]
   · have e0 : V.a = M0 := heq_of_abs V.a M0 l0 r0 hs0 hlr0.1 hVx_lr ho0.2.2.2.2.2.1 h0
     have e1 : V.b = M1 := heq_of_abs V.b M1 l1 r1 hs1 hlr1.1 hVy_lr ho1.2.2.2.2.2.1 h1
     have e2 : V.c = M2 := heq_of_abs V.c M2 l2 r2 hs2 hlr2.1 hVz_lr ho2.2.2.2.2.2.1 h2
     rw [e0, e1, e2, <- ho0.2.2.2.2.2.2.2, <- ho1.2.2.2.2.2.2.2, <- ho2.2.2.2.2.2.2.2]
     have hN : ((|M0| : ℤ) : ℝ) + ((|M1| : ℤ) : ℝ) + ((|M2| : ℤ) : ℝ) = (N : ℝ) := by
       have : |M0| + |M1| + |M2| = (N : ℤ) := by rw [<- h0, <- h1, <- h2]; exact hvsum
       exact_mod_cast this
     linarith [abs_lt.mp hcl1]
 have hc0 : |c0 - (V.a : ℝ)| < 1 / 2 := by linarith [abs_nonneg (c1 - (V.b : ℝ)), abs_nonneg (c2 - (V.c : ℝ))]
 have hc1 : |c1 - (V.b : ℝ)| < 1 / 2 := by linarith [abs_nonneg (c0 - (V.a : ℝ)), abs_nonneg (c2 - (V.c : ℝ))]
 have hc2 : |c2 - (V.c : ℝ)| < 1 / 2 := by linarith [abs_nonneg (c0 - (V.a : ℝ)), abs_nonneg (c1 - (V.b : ℝ))]
 have hpv0 : |P 0 - (V.a : ℝ)| < 2 / 3 := by
   have h1 := abs_add_le (P 0 - c0) (c0 - (V.a : ℝ))
   rw [sub_add_sub_cancel, abs_sub_comm (P 0) c0] at h1; linarith
 have hpv1 : |P 1 - (V.b : ℝ)| < 2 / 3 := by
   have h1 := abs_add_le (P 1 - c1) (c1 - (V.b : ℝ))
   rw [sub_add_sub_cancel, abs_sub_comm (P 1) c1] at h1; linarith
 have hpv2 : |P 2 - (V.c : ℝ)| < 2 / 3 := by
   have h1 := abs_add_le (P 2 - c2) (c2 - (V.c : ℝ))
   rw [sub_add_sub_cancel, abs_sub_comm (P 2) c2] at h1; linarith
 refine ⟨hpv0, hpv1, hpv2, ?_, ?_, ?_⟩
 · have h1 := abs_add_le (Q 0 - P 0) (P 0 - (V.a : ℝ))
   rw [sub_add_sub_cancel, abs_sub_comm (Q 0) (P 0)] at h1; linarith
 · have h1 := abs_add_le (Q 1 - P 1) (P 1 - (V.b : ℝ))
   rw [sub_add_sub_cancel, abs_sub_comm (Q 1) (P 1)] at h1; linarith
 · have h1 := abs_add_le (Q 2 - P 2) (P 2 - (V.c : ℝ))
   rw [sub_add_sub_cancel, abs_sub_comm (Q 2) (P 2)] at h1; linarith
noncomputable def OctT.baryInt {N : ℕ} (t : OctT N) (l0 l1 l2 : ℝ) : E3 :=
 l0 • (t.vert 0).toIntE3 + l1 • (t.vert 1).toIntE3 + l2 • (t.vert 2).toIntE3
lemma OctT.baryInt_in_box {N : ℕ} (t : OctT N) {l0 l1 l2 : ℝ}
   (h0 : 0 <= l0) (h1 : 0 <= l1) (h2 : 0 <= l2) (hsum : l0 + l1 + l2 = 1) :
   ((t.box.1 : ℝ) <= (t.baryInt l0 l1 l2) 0 /\ (t.baryInt l0 l1 l2) 0 <= (t.box.1 : ℝ) + 1) ∧
   ((t.box.2.1 : ℝ) <= (t.baryInt l0 l1 l2) 1 /\ (t.baryInt l0 l1 l2) 1 <= (t.box.2.1 : ℝ) + 1) ∧
   ((t.box.2.2 : ℝ) <= (t.baryInt l0 l1 l2) 2 /\ (t.baryInt l0 l1 l2) 2 <= (t.box.2.2 : ℝ) + 1) ∧
   |(t.baryInt l0 l1 l2) 0| + |(t.baryInt l0 l1 l2) 1| + |(t.baryInt l0 l1 l2) 2| = (N : ℝ) := by
 have vb0 := OctT.vert_in_box t 0
 have vb1 := OctT.vert_in_box t 1
 have vb2 := OctT.vert_in_box t 2
 have h1d : ∀ (a : ℤ) (x0 x1 x2 : ℤ),
     (x0 = a \/ x0 = a + 1) -> (x1 = a \/ x1 = a + 1) -> (x2 = a \/ x2 = a + 1) →
     (a : ℝ) <= l0 * (x0 : ℝ) + l1 * (x1 : ℝ) + l2 * (x2 : ℝ) ∧
     l0 * (x0 : ℝ) + l1 * (x1 : ℝ) + l2 * (x2 : ℝ) <= (a : ℝ) + 1 := by
   intro a x0 x1 x2 hx0 hx1 hx2
   have g0 : (a : ℝ) <= (x0 : ℝ) /\ (x0 : ℝ) <= (a : ℝ) + 1 := by rcases hx0 with rfl | rfl <;> push_cast <;> constructor <;> linarith
   have g1 : (a : ℝ) <= (x1 : ℝ) /\ (x1 : ℝ) <= (a : ℝ) + 1 := by rcases hx1 with rfl | rfl <;> push_cast <;> constructor <;> linarith
   have g2 : (a : ℝ) <= (x2 : ℝ) /\ (x2 : ℝ) <= (a : ℝ) + 1 := by rcases hx2 with rfl | rfl <;> push_cast <;> constructor <;> linarith
   have hlow : (l0 + l1 + l2) * (a : ℝ) <= l0 * (x0 : ℝ) + l1 * (x1 : ℝ) + l2 * (x2 : ℝ) := by nlinarith
   have hhi : l0 * (x0 : ℝ) + l1 * (x1 : ℝ) + l2 * (x2 : ℝ) <= (l0 + l1 + l2) * ((a : ℝ) + 1) := by nlinarith
   rw [hsum, one_mul] at hlow hhi
   exact ⟨hlow, hhi⟩
 have b0 := h1d t.box.1 _ _ _ vb0.1 vb1.1 vb2.1
 have b1 := h1d t.box.2.1 _ _ _ vb0.2.1 vb1.2.1 vb2.2.1
 have b2 := h1d t.box.2.2 _ _ _ vb0.2.2 vb1.2.2 vb2.2.2
 have hb_simp : ∀ k : Fin 3, (t.baryInt l0 l1 l2) k =
     l0 * (t.vert 0).toIntE3 k + l1 * (t.vert 1).toIntE3 k + l2 * (t.vert 2).toIntE3 k := by
   intro k; simp [OctT.baryInt]
 refine ⟨by simpa [hb_simp, OctV.toIntE3] using b0,
         by simpa [hb_simp, OctV.toIntE3] using b1,
         by simpa [hb_simp, OctV.toIntE3] using b2, ?_⟩
 have hsg := OctT.box_sign_bounds t
 have hl1_coord : ∀ (a : ℤ) (x0 x1 x2 : ℤ), (0 <= a \/ a + 1 <= 0) →
     (x0 = a \/ x0 = a + 1) -> (x1 = a \/ x1 = a + 1) -> (x2 = a \/ x2 = a + 1) →
     |l0 * (x0 : ℝ) + l1 * (x1 : ℝ) + l2 * (x2 : ℝ)| =
     l0 * |(x0 : ℝ)| + l1 * |(x1 : ℝ)| + l2 * |(x2 : ℝ)| := by
   intro a x0 x1 x2 ha hx0 hx1 hx2
   rcases ha with ha | ha
   · have p0 : (0 : ℝ) <= (x0 : ℝ) := by rcases hx0 with h | h <;> rw [h]; exact_mod_cast ha; exact_mod_cast (by omega : (0 : ℤ) <= a + 1)
     have p1 : (0 : ℝ) <= (x1 : ℝ) := by rcases hx1 with h | h <;> rw [h]; exact_mod_cast ha; exact_mod_cast (by omega : (0 : ℤ) <= a + 1)
     have p2 : (0 : ℝ) <= (x2 : ℝ) := by rcases hx2 with h | h <;> rw [h]; exact_mod_cast ha; exact_mod_cast (by omega : (0 : ℤ) <= a + 1)
     rw [abs_of_nonneg (by nlinarith), abs_of_nonneg p0, abs_of_nonneg p1, abs_of_nonneg p2]
   · have p0 : (x0 : ℝ) <= 0 := by rcases hx0 with h | h <;> rw [h]; exact_mod_cast (by omega : a <= (0 : ℤ)); exact_mod_cast ha
     have p1 : (x1 : ℝ) <= 0 := by rcases hx1 with h | h <;> rw [h]; exact_mod_cast (by omega : a <= (0 : ℤ)); exact_mod_cast ha
     have p2 : (x2 : ℝ) <= 0 := by rcases hx2 with h | h <;> rw [h]; exact_mod_cast (by omega : a <= (0 : ℤ)); exact_mod_cast ha
     rw [abs_of_nonpos (by nlinarith), abs_of_nonpos p0, abs_of_nonpos p1, abs_of_nonpos p2]; ring
 rw [hb_simp 0, hb_simp 1, hb_simp 2]
 simp only [OctV.toIntE3, mk3_0, mk3_1, mk3_2]
 rw [hl1_coord t.box.1 _ _ _ hsg.1 vb0.1 vb1.1 vb2.1,
     hl1_coord t.box.2.1 _ _ _ hsg.2.1 vb0.2.1 vb1.2.1 vb2.2.1,
     hl1_coord t.box.2.2 _ _ _ hsg.2.2 vb0.2.2 vb1.2.2 vb2.2.2]
 have s0 : |((t.vert 0).a : ℝ)| + |((t.vert 0).b : ℝ)| + |((t.vert 0).c : ℝ)| = (N : ℝ) := by
   exact_mod_cast (t.vert 0).hsum
 have s1 : |((t.vert 1).a : ℝ)| + |((t.vert 1).b : ℝ)| + |((t.vert 1).c : ℝ)| = (N : ℝ) := by
   exact_mod_cast (t.vert 1).hsum
 have s2 : |((t.vert 2).a : ℝ)| + |((t.vert 2).b : ℝ)| + |((t.vert 2).c : ℝ)| = (N : ℝ) := by
   exact_mod_cast (t.vert 2).hsum
 nlinarith
lemma OctT.disjoint_baryInt_dist {N : ℕ} (s t : OctT N)
   (hdisj : ∀ i j : Fin 3, s.vert i ≠ t.vert j)
   {a0 a1 a2 b0 b1 b2 : ℝ}
   (ha0 : 0 <= a0) (ha1 : 0 <= a1) (ha2 : 0 <= a2) (hasum : a0 + a1 + a2 = 1)
   (hb0 : 0 <= b0) (hb1 : 0 <= b1) (hb2 : 0 <= b2) (hbsum : b0 + b1 + b2 = 1) :
   (1 : ℝ) / 6 <= ‖s.baryInt a0 a1 a2 - t.baryInt b0 b1 b2‖ := by
 by_contra hlt
 push Not at hlt
 have hcoord : ∀ k : Fin 3, |(s.baryInt a0 a1 a2 - t.baryInt b0 b1 b2) k| < 1 / 6 := fun k =>
   lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (s.baryInt a0 a1 a2 - t.baryInt b0 b1 b2) k) hlt
 have hs := OctT.baryInt_in_box s ha0 ha1 ha2 hasum
 have ht := OctT.baryInt_in_box t hb0 hb1 hb2 hbsum
 have hsg := OctT.box_sign_bounds s
 obtain ⟨V, ha, hb, hc, ha', hb', hc', _⟩ := box_inter_lemma N
   s.box.1 s.box.2.1 s.box.2.2 t.box.1 t.box.2.1 t.box.2.2
   hsg.1 hsg.2.1 hsg.2.2 (s.baryInt a0 a1 a2) (t.baryInt b0 b1 b2)
   hs.1 hs.2.1 hs.2.2.1 ht.1 ht.2.1 ht.2.2.1 hs.2.2.2
   (hcoord 0) (hcoord 1) (hcoord 2)
 obtain ⟨i, hi⟩ := OctT.corner_of_box_is_vert s V ha hb hc
 obtain ⟨j, hj⟩ := OctT.corner_of_box_is_vert t V ha' hb' hc'
 exact hdisj i j (hi.trans hj.symm)
lemma OctT.vertex_sharing_cone_bound {N : ℕ} (s t : OctT N)
   (i0 i1 i2 j0 j1 j2 : Fin 3)
   (hi1 : i1 ≠ i0) (hi2 : i2 ≠ i0) (hi12 : i1 ≠ i2)
   (hj1 : j1 ≠ j0) (hj2 : j2 ≠ j0) (hj12 : j1 ≠ j2)
   (hshared : s.vert i0 = t.vert j0)
   (honly : ∀ i j : Fin 3, s.vert i = t.vert j -> s.vert i = s.vert i0)
   {l1 l2 m1 m2 : ℝ} (hl1 : 0 <= l1) (hl2 : 0 <= l2) (hm1 : 0 <= m1) (hm2 : 0 <= m2) :
   (1 : ℝ) / 12 * (l1 + l2 + m1 + m2) ≤
     ‖(l1 • ((s.vert i1).toIntE3 - (s.vert i0).toIntE3) + l2 • ((s.vert i2).toIntE3 - (s.vert i0).toIntE3)) -
      (m1 • ((t.vert j1).toIntE3 - (t.vert j0).toIntE3) + m2 • ((t.vert j2).toIntE3 - (t.vert j0).toIntE3))‖ := by
 by_cases hzero : l1 + l2 + m1 + m2 = 0
 · rw [hzero, mul_zero]; exact norm_nonneg _
 have hpos : 0 < l1 + l2 + m1 + m2 := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
 set sc := max (l1 + l2) (m1 + m2)
 have hsc_pos : 0 < sc := lt_of_lt_of_le (by linarith) (le_trans (by linarith [le_max_left (l1 + l2) (m1 + m2), le_max_right (l1 + l2) (m1 + m2)] : (l1 + l2 + m1 + m2) / 2 <= sc) le_rfl)
 have hsc_ge : (l1 + l2 + m1 + m2) / 2 <= sc := by
   have := le_max_left (l1 + l2) (m1 + m2)
   have := le_max_right (l1 + l2) (m1 + m2)
   linarith
 let al1 := l1 / sc; let al2 := l2 / sc; let al0 := 1 - al1 - al2
 let bm1 := m1 / sc; let bm2 := m2 / sc; let bm0 := 1 - bm1 - bm2
 have hal1 : 0 <= al1 := div_nonneg hl1 (le_of_lt hsc_pos)
 have hal2 : 0 <= al2 := div_nonneg hl2 (le_of_lt hsc_pos)
 have hal0 : 0 <= al0 := by
   dsimp [al0, al1, al2]
   rw [sub_sub, <- add_div]
   have : (l1 + l2) / sc <= 1 := (div_le_one hsc_pos).mpr (le_max_left _ _)
   linarith
 have hbm1 : 0 <= bm1 := div_nonneg hm1 (le_of_lt hsc_pos)
 have hbm2 : 0 <= bm2 := div_nonneg hm2 (le_of_lt hsc_pos)
 have hbm0 : 0 <= bm0 := by
   dsimp [bm0, bm1, bm2]
   rw [sub_sub, <- add_div]
   have : (m1 + m2) / sc <= 1 := (div_le_one hsc_pos).mpr (le_max_right _ _)
   linarith
 let P : E3 := al0 • (s.vert i0).toIntE3 + al1 • (s.vert i1).toIntE3 + al2 • (s.vert i2).toIntE3
 let Q : E3 := bm0 • (t.vert j0).toIntE3 + bm1 • (t.vert j1).toIntE3 + bm2 • (t.vert j2).toIntE3
 have hPQ_scale :
     (l1 • ((s.vert i1).toIntE3 - (s.vert i0).toIntE3) + l2 • ((s.vert i2).toIntE3 - (s.vert i0).toIntE3)) -
     (m1 • ((t.vert j1).toIntE3 - (t.vert j0).toIntE3) + m2 • ((t.vert j2).toIntE3 - (t.vert j0).toIntE3)) =
     sc • (P - Q) := by
   apply e3_ext <;> simp only [P, Q, al0, al1, al2, bm0, bm1, bm2, hshared,
     PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp [ne_of_gt hsc_pos] <;> ring
 suffices hPQ : (1 : ℝ) / 6 <= ‖P - Q‖ by
   rw [hPQ_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
   nlinarith
 have hperm_bary : ∀ (tri : OctT N) (k0 k1 k2 : Fin 3) (c0 c1 c2 : ℝ),
     k1 ≠ k0 -> k2 ≠ k0 -> k1 ≠ k2 -> 0 <= c0 -> 0 <= c1 -> 0 <= c2 -> c0 + c1 + c2 = 1 →
     ∃ x0 x1 x2 : ℝ, 0 <= x0 /\ 0 <= x1 /\ 0 <= x2 /\ x0 + x1 + x2 = 1 ∧
       c0 • (tri.vert k0).toIntE3 + c1 • (tri.vert k1).toIntE3 + c2 • (tri.vert k2).toIntE3 = tri.baryInt x0 x1 x2 := by
   intro tri k0 k1 k2 c0 c1 c2 hk1 hk2 hk12 hc0 hc1 hc2 hcsum
   fin_cases k0 <;> fin_cases k1 <;> fin_cases k2
   all_goals try exact (hk1 rfl).elim
   all_goals try exact (hk2 rfl).elim
   all_goals try exact (hk12 rfl).elim
   · exact ⟨c0, c1, c2, hc0, hc1, hc2, by linarith, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c0, c2, c1, hc0, hc2, hc1, by linarith, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c1, c0, c2, hc1, hc0, hc2, by linarith, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c2, c0, c1, hc2, hc0, hc1, by linarith, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c1, c2, c0, hc1, hc2, hc0, by linarith, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c2, c1, c0, hc2, hc1, hc0, by linarith, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
 obtain ⟨x0, x1, x2, hx0, hx1, hx2, hxsum, hPeq⟩ :=
   hperm_bary s i0 i1 i2 al0 al1 al2 hi1 hi2 hi12 hal0 hal1 hal2 (by dsimp [al0]; ring)
 obtain ⟨y0, y1, y2, hy0, hy1, hy2, hysum, hQeq⟩ :=
   hperm_bary t j0 j1 j2 bm0 bm1 bm2 hj1 hj2 hj12 hbm0 hbm1 hbm2 (by dsimp [bm0]; ring)
 have hs_box := OctT.baryInt_in_box s hx0 hx1 hx2 hxsum
 have ht_box := OctT.baryInt_in_box t hy0 hy1 hy2 hysum
 rw [<- hPeq] at hs_box; rw [<- hQeq] at ht_box
 by_contra hlt
 push Not at hlt
 have hcoord : ∀ k : Fin 3, |(P - Q) k| < 1 / 6 := fun k =>
   lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (P - Q) k) hlt
 have hsg := OctT.box_sign_bounds s
 obtain ⟨V, ha, hb, hc, ha', hb', hc', huniq_bound⟩ := box_inter_lemma N
   s.box.1 s.box.2.1 s.box.2.2 t.box.1 t.box.2.1 t.box.2.2
   hsg.1 hsg.2.1 hsg.2.2 P Q
   hs_box.1 hs_box.2.1 hs_box.2.2.1 ht_box.1 ht_box.2.1 ht_box.2.2.1 hs_box.2.2.2
   (hcoord 0) (hcoord 1) (hcoord 2)
 have hV_eq : V = s.vert i0 := by
   obtain ⟨i, hi⟩ := OctT.corner_of_box_is_vert s V ha hb hc
   obtain ⟨j, hj⟩ := OctT.corner_of_box_is_vert t V ha' hb' hc'
   rw [<- hi]; exact honly i j (hi.trans hj.symm)
 have hW_uniq : ∀ W : OctV N,
     (W.a = s.box.1 \/ W.a = s.box.1 + 1) -> (W.b = s.box.2.1 \/ W.b = s.box.2.1 + 1) -> (W.c = s.box.2.2 \/ W.c = s.box.2.2 + 1) →
     (W.a = t.box.1 \/ W.a = t.box.1 + 1) -> (W.b = t.box.2.1 \/ W.b = t.box.2.1 + 1) -> (W.c = t.box.2.2 \/ W.c = t.box.2.2 + 1) →
     W = V := by
   intro W h1 h2 h3 h4 h5 h6
   obtain ⟨i, hi⟩ := OctT.corner_of_box_is_vert s W h1 h2 h3
   obtain ⟨j, hj⟩ := OctT.corner_of_box_is_vert t W h4 h5 h6
   rw [hV_eq, <- hi]; exact honly i j (hi.trans hj.symm)
 have hbd := huniq_bound hW_uniq
 rw [hV_eq] at hbd
 rcases max_choice (l1 + l2) (m1 + m2) with hsc1 | hsc2
 · have hal0_zero : al0 = 0 := by
     dsimp [al0, al1, al2]
     have : l1 + l2 = sc := hsc1.symm
     rw [sub_sub, <- add_div, this, div_self (ne_of_gt hsc_pos), sub_self]
   have hP_edge : P = (1 - al2) • (s.vert i1).toIntE3 + al2 • (s.vert i2).toIntE3 := by
     have : al1 = 1 - al2 := by linarith
     simp only [P, hal0_zero, zero_smul, zero_add, this]
   obtain ⟨k, hk⟩ := OctT.opposite_edge_linf s i0 i1 i2 hi1 hi2 hi12 al2
   rw [<- hP_edge] at hk
   fin_cases k
   · change |P 0 - ((s.vert i0).a : ℝ)| = 1 at hk; linarith [hbd.1]
   · change |P 1 - ((s.vert i0).b : ℝ)| = 1 at hk; linarith [hbd.2.1]
   · change |P 2 - ((s.vert i0).c : ℝ)| = 1 at hk; linarith [hbd.2.2.1]
 · have hbm0_zero : bm0 = 0 := by
     dsimp [bm0, bm1, bm2]
     have : m1 + m2 = sc := hsc2.symm
     rw [sub_sub, <- add_div, this, div_self (ne_of_gt hsc_pos), sub_self]
   have hQ_edge : Q = (1 - bm2) • (t.vert j1).toIntE3 + bm2 • (t.vert j2).toIntE3 := by
     have : bm1 = 1 - bm2 := by linarith
     simp only [Q, hbm0_zero, zero_smul, zero_add, this]
   obtain ⟨k, hk⟩ := OctT.opposite_edge_linf t j0 j1 j2 hj1 hj2 hj12 bm2
   rw [<- hQ_edge, <- hshared] at hk
   fin_cases k
   · change |Q 0 - ((s.vert i0).a : ℝ)| = 1 at hk; linarith [hbd.2.2.2.1]
   · change |Q 1 - ((s.vert i0).b : ℝ)| = 1 at hk; linarith [hbd.2.2.2.2.1]
   · change |Q 2 - ((s.vert i0).c : ℝ)| = 1 at hk; linarith [hbd.2.2.2.2.2]
def eqVert (N : ℕ) (k : Fin (2 * N + 1)) : OctV N :=
 if h : k.1 <= N then
   ⟨(N : ℤ) - k.1, k.1, 0, by
     rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_zero]; omega⟩
 else
   ⟨(N : ℤ) - k.1, (2 * N : ℤ) - k.1, 0, by
     rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega), abs_zero]; omega⟩
lemma eqVert_c (N : ℕ) (k : Fin (2 * N + 1)) : (eqVert N k).c = 0 := by
 unfold eqVert; split_ifs <;> rfl
lemma eqVert_ends (N : ℕ) : eqVert N ⟨2 * N, by omega⟩ = (eqVert N ⟨0, by omega⟩).neg := by
 unfold eqVert OctV.neg
 by_cases h0 : N = 0
 · subst h0; apply OctV.ext <;> simp
 · have h1 : ¬(2 * N <= N) := by omega
   have h2 : (0 : ℕ) <= N := by omega
   apply OctV.ext <;> simp [h1, h2] <;> omega
def eqTri (N : ℕ) (j : Fin (2 * N)) : OctT N :=
 if h : j.1 < N then
   ⟨true, true, true, false, N - 1 - j.1, j.1, by simp; omega⟩
 else
   ⟨false, true, true, false, j.1 - N, 2 * N - 1 - j.1, by simp; omega⟩
lemma eqTri_sz (N : ℕ) (j : Fin (2 * N)) : (eqTri N j).sz = true := by
 unfold eqTri; split_ifs <;> rfl
lemma eqTri_edge_one (N : ℕ) (j : Fin (2 * N)) :
   (eqTri N j).edge 1 = (eqVert N ⟨j.1, by omega⟩, eqVert N ⟨j.1 + 1, by omega⟩) := by
 unfold eqTri eqVert OctT.edge OctT.vert OctT.rawV OctT.parity
 by_cases h : j.1 < N
 · have h1 : j.1 <= N := by omega
   have h2 : j.1 + 1 <= N := by omega
   simp only [h, h1, h2, ↓reduceDIte, ↓reduceIte, Bool.not_true, Bool.false_xor, Bool.false_eq_true, sgnZ]
   ext <;> simp <;> omega
 · have h1 : ¬(j.1 + 1 <= N) := by omega
   by_cases heq : j.1 = N
   · have h2 : j.1 <= N := by omega
     simp only [h, h1, h2, ↓reduceDIte, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_xor,
       Bool.false_eq_true, sgnZ]
     ext <;> simp <;> omega
   · have h2 : ¬(j.1 <= N) := by omega
     simp only [h, h1, h2, ↓reduceDIte, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.true_xor,
       Bool.false_eq_true, sgnZ]
     ext <;> simp <;> omega
lemma equator_edge_eq_eqTri {N : ℕ} (t : OctT N) (i : Fin 3)
   (hsz : t.sz = true) (heq : (t.edge i).1.c = 0 /\ (t.edge i).2.c = 0) :
   (t.sy = true /\ ∃ j : Fin (2 * N), t = eqTri N j /\ i = 1) ∨
   (t.sy = false /\ ∃ j : Fin (2 * N), t.oppTri i = (eqTri N j).neg /\ t.oppIdx i = 1) := by
 have hne_sz : (t.oppTri i).sz ≠ t.sz := (OctT.oppTri_sz_ne_iff_equator t i).mpr heq
 set r := t.rawOfEdge i
 have hr1 : r = 1 /\ t.kind = false /\ t.u + t.v + 1 = N := by
   suffices hgen : ∀ (s : OctT N) (r' : Fin 3), (s.oppRaw r').sz ≠ s.sz →
       r' = 1 /\ s.kind = false /\ s.u + s.v + 1 = N from hgen t r hne_sz
   intro s r' hsne
   rcases s with ⟨sx, sy, sz, kind, u, v, huv⟩
   unfold OctT.oppRaw at hsne
   cases kind
   · fin_cases r'
     · by_cases hv : v = 0 <;> simp [hv] at hsne
     · by_cases hw : u + v + 1 = N
       · exact ⟨rfl, rfl, hw⟩
       · simp [hw] at hsne
     · by_cases hu : u = 0 <;> simp [hu] at hsne
   · fin_cases r' <;> simp at hsne
 obtain ⟨hr1_eq, hk, huv⟩ := hr1
 have hi1 : i = 1 := by
   dsimp [r, OctT.rawOfEdge] at hr1_eq
   cases hp : t.parity <;> fin_cases i <;> simp [hp, fin3Rev] at hr1_eq ⊢
 cases hy : t.sy
 · right
   refine ⟨rfl, ?_⟩
   cases hx : t.sx
   · refine ⟨⟨t.v, by omega⟩, ?_, ?_⟩
     · apply OctT.ext <;> simp [OctT.oppTri, OctT.oppRaw, OctT.neg, eqTri, OctT.rawOfEdge,
         hi1, hk, huv, hx, hy, hsz, fin3Rev, show t.v < N by omega] <;> omega
     · unfold OctT.oppIdx OctT.rawOfEdge; simp [hi1, fin3Rev]
   · refine ⟨⟨N + t.u, by omega⟩, ?_, ?_⟩
     · apply OctT.ext <;> simp [OctT.oppTri, OctT.oppRaw, OctT.neg, eqTri, OctT.rawOfEdge,
         hi1, hk, huv, hx, hy, hsz, fin3Rev, show ¬(N + t.u < N) by omega] <;> omega
     · unfold OctT.oppIdx OctT.rawOfEdge; simp [hi1, fin3Rev]
 · left
   refine ⟨rfl, ?_⟩
   cases hx : t.sx
   · refine ⟨⟨N + t.u, by omega⟩, ?_, hi1⟩
     apply OctT.ext <;> simp [eqTri, hk, hx, hy, hsz, show ¬(N + t.u < N) by omega] <;> omega
   · refine ⟨⟨t.v, by omega⟩, ?_, hi1⟩
     apply OctT.ext <;> simp [eqTri, hk, hx, hy, hsz, show t.v < N by omega] <;> omega
lemma OctT.vert_inj {N : ℕ} (t : OctT N) : Function.Injective t.vert := by
 intro i j hij
 by_contra hne
 have h := OctT.edge_norm_sq_int t i j hne
 rw [hij, sub_self, norm_zero] at h
 norm_num at h
lemma OctT.box_spanned {N : ℕ} (t : OctT N) :
   (∃ i j : Fin 3, (t.vert i).a = t.box.1 /\ (t.vert j).a = t.box.1 + 1) ∧
   (∃ i j : Fin 3, (t.vert i).b = t.box.2.1 /\ (t.vert j).b = t.box.2.1 + 1) ∧
   (∃ i j : Fin 3, (t.vert i).c = t.box.2.2 /\ (t.vert j).c = t.box.2.2 + 1) := by
 have hraw :
     (∃ i j : Fin 3, (t.rawV i).a = t.box.1 /\ (t.rawV j).a = t.box.1 + 1) ∧
     (∃ i j : Fin 3, (t.rawV i).b = t.box.2.1 /\ (t.rawV j).b = t.box.2.1 + 1) ∧
     (∃ i j : Fin 3, (t.rawV i).c = t.box.2.2 /\ (t.rawV j).c = t.box.2.2 + 1) := by
   rcases t with ⟨sx, sy, sz, kind, u, v, huv⟩
   unfold OctT.rawV OctT.box
   cases kind
   · refine ⟨?_, ?_, ?_⟩
     · cases sx
       · exact ⟨1, 0, by simp [sgnZ], by simp [sgnZ]⟩
       · exact ⟨0, 1, by simp [sgnZ], by simp [sgnZ]⟩
     · cases sy
       · exact ⟨2, 0, by simp [sgnZ], by simp [sgnZ]⟩
       · exact ⟨0, 2, by simp [sgnZ], by simp [sgnZ]⟩
     · cases sz
       · exact ⟨0, 1, by simp [sgnZ], by simp [sgnZ]⟩
       · exact ⟨1, 0, by simp [sgnZ], by simp [sgnZ]⟩
   · refine ⟨?_, ?_, ?_⟩
     · cases sx
       · exact ⟨0, 1, by simp [sgnZ], by simp [sgnZ]⟩
       · exact ⟨1, 0, by simp [sgnZ], by simp [sgnZ]⟩
     · cases sy
       · exact ⟨0, 2, by simp [sgnZ], by simp [sgnZ]⟩
       · exact ⟨2, 0, by simp [sgnZ], by simp [sgnZ]⟩
     · cases sz
       · exact ⟨1, 0, by simp [sgnZ], by simp [sgnZ]⟩
       · exact ⟨0, 1, by simp [sgnZ], by simp [sgnZ]⟩
 have hlift : ∀ (P : OctV N -> Prop), (∃ i, P (t.rawV i)) -> ∃ i, P (t.vert i) := by
   intro P ⟨i, hi⟩
   by_cases hp : t.parity
   · fin_cases i
     · exact ⟨0, by simpa [OctT.vert, hp] using hi⟩
     · exact ⟨2, by simpa [OctT.vert, hp] using hi⟩
     · exact ⟨1, by simpa [OctT.vert, hp] using hi⟩
   · exact ⟨i, by simpa [OctT.vert, hp] using hi⟩
 refine ⟨?_, ?_, ?_⟩
 · rcases hraw.1 with ⟨i, j, hi, hj⟩
   obtain ⟨i', hi'⟩ := hlift (fun v => v.a = t.box.1) ⟨i, hi⟩
   obtain ⟨j', hj'⟩ := hlift (fun v => v.a = t.box.1 + 1) ⟨j, hj⟩
   exact ⟨i', j', hi', hj'⟩
 · rcases hraw.2.1 with ⟨i, j, hi, hj⟩
   obtain ⟨i', hi'⟩ := hlift (fun v => v.b = t.box.2.1) ⟨i, hi⟩
   obtain ⟨j', hj'⟩ := hlift (fun v => v.b = t.box.2.1 + 1) ⟨j, hj⟩
   exact ⟨i', j', hi', hj'⟩
 · rcases hraw.2.2 with ⟨i, j, hi, hj⟩
   obtain ⟨i', hi'⟩ := hlift (fun v => v.c = t.box.2.2) ⟨i, hi⟩
   obtain ⟨j', hj'⟩ := hlift (fun v => v.c = t.box.2.2 + 1) ⟨j, hj⟩
   exact ⟨i', j', hi', hj'⟩
lemma fin3_eq_or {a b c : Fin 3} (h1 : b ≠ a) (h2 : c ≠ a) (h12 : b ≠ c) (m : Fin 3) :
   m = a \/ m = b \/ m = c := by
 fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;> simp_all
lemma OctT.edge_triangle_cone_bound {N : ℕ} (s t : OctT N) (i0 i1 i2 j0 j1 j2 : Fin 3)
   (hi1 : i1 ≠ i0) (hi2 : i2 ≠ i0) (hi12 : i1 ≠ i2)
   (hj1 : j1 ≠ j0) (hj2 : j2 ≠ j0) (hj12 : j1 ≠ j2)
   (hshared : s.vert i0 = t.vert j0)
   (hnotb : ∀ j : Fin 3, t.vert j ≠ s.vert i1)
   {u m1 m2 : ℝ} (hu : 0 <= u) (hm1 : 0 <= m1) (hm2 : 0 <= m2) :
   (1 : ℝ) / 12 * (u + m1 + m2) ≤
     ‖u • ((s.vert i1).toIntE3 - (s.vert i0).toIntE3) -
      (m1 • ((t.vert j1).toIntE3 - (t.vert j0).toIntE3) +
       m2 • ((t.vert j2).toIntE3 - (t.vert j0).toIntE3))‖ := by
 by_cases honly : ∀ i j : Fin 3, s.vert i = t.vert j -> s.vert i = s.vert i0
 · have h := OctT.vertex_sharing_cone_bound s t i0 i1 i2 j0 j1 j2 hi1 hi2 hi12 hj1 hj2 hj12
     hshared honly hu le_rfl hm1 hm2
   simpa using h
 ·
   push Not at honly
   obtain ⟨i', j', hij', hne0⟩ := honly
   have hi'_eq : i' = i2 := by
     have hne1 : i' ≠ i1 := fun h => hnotb j' (by rw [<- hij', h])
     have hne0' : i' ≠ i0 := fun h => hne0 (by rw [h])
     fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases i' <;> simp_all
   subst i'
   have hj'_ne0 : j' ≠ j0 := fun h => hne0 (by rw [hij', h, hshared])
   have hcase : ∀ (k1 k2 : Fin 3) (n1 n2 : ℝ),
       k1 ≠ j0 -> k2 ≠ j0 -> k1 ≠ k2 -> 0 <= n1 -> 0 <= n2 -> t.vert k1 = s.vert i2 →
       (1 : ℝ) / 12 * (u + n1 + n2) ≤
         ‖u • ((s.vert i1).toIntE3 - (s.vert i0).toIntE3) -
          (n1 • ((t.vert k1).toIntE3 - (t.vert j0).toIntE3) +
           n2 • ((t.vert k2).toIntE3 - (t.vert j0).toIntE3))‖ := by
     intro k1 k2 n1 n2 hk1 hk2 hk12 hn1 hn2 htk1
     set a := s.vert i0
     set b := s.vert i1
     set c := s.vert i2
     set d := t.vert k2
     have hbox_ne : s.box ≠ t.box := by
       intro heq
       have hb_box := OctT.vert_in_box s i1
       rw [heq] at hb_box
       obtain ⟨j, hj⟩ := OctT.corner_of_box_is_vert t b hb_box.1 hb_box.2.1 hb_box.2.2
       exact hnotb j hj
     have ha_s := OctT.vert_in_box s i0
     have hb_s := OctT.vert_in_box s i1
     have hc_s := OctT.vert_in_box s i2
     have ha_t := OctT.vert_in_box t j0
     have hc_t := OctT.vert_in_box t k1
     have hd_t := OctT.vert_in_box t k2
     rw [<- hshared] at ha_t; rw [htk1] at hc_t
     have hsp_s := OctT.box_spanned s
     have hsp_t := OctT.box_spanned t
     have hall_s : ∀ m : Fin 3, m = i0 \/ m = i1 \/ m = i2 := fin3_eq_or hi1 hi2 hi12
     have hall_t : ∀ m : Fin 3, m = j0 \/ m = k1 \/ m = k2 := fin3_eq_or hk1 hk2 hk12
     have hcoord_sep : ∀ (xa xb xc xd bs bt : ℤ),
         (xa = bs \/ xa = bs + 1) -> (xb = bs \/ xb = bs + 1) -> (xc = bs \/ xc = bs + 1) →
         (xa = bt \/ xa = bt + 1) -> (xc = bt \/ xc = bt + 1) -> (xd = bt \/ xd = bt + 1) →
         bs ≠ bt →
         (∃ x ∈ ({xa, xb, xc} : Set ℤ), x = bs) -> (∃ x ∈ ({xa, xb, xc} : Set ℤ), x = bs + 1) →
         (∃ x ∈ ({xa, xc, xd} : Set ℤ), x = bt) -> (∃ x ∈ ({xa, xc, xd} : Set ℤ), x = bt + 1) →
         xc = xa /\ ((xb = xa + 1 /\ xd = xa - 1) \/ (xb = xa - 1 /\ xd = xa + 1)) := by
       intro xa xb xc xd bs bt has hbs hcs hat hct hdt hne hs1 hs2 ht1 ht2
       simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left] at hs1 hs2 ht1 ht2
       omega
     set V : E3 := u • (b.toIntE3 - a.toIntE3) - (n1 • (c.toIntE3 - a.toIntE3) + n2 • (d.toIntE3 - a.toIntE3))
     rw [<- hshared, htk1]
     change (1 : ℝ) / 12 * (u + n1 + n2) <= ‖V‖
     have hclose_2 : ∀ (idx0 idx1 : Fin 3),
         ((c.toIntE3 idx0 = a.toIntE3 idx0) ∧
           ((b.toIntE3 idx0 - a.toIntE3 idx0 = 1 /\ d.toIntE3 idx0 - a.toIntE3 idx0 = -1) ∨
            (b.toIntE3 idx0 - a.toIntE3 idx0 = -1 /\ d.toIntE3 idx0 - a.toIntE3 idx0 = 1))) →
         (|c.toIntE3 idx1 - a.toIntE3 idx1| = 1 /\ |b.toIntE3 idx1 - a.toIntE3 idx1| <= 1 ∧
           |d.toIntE3 idx1 - a.toIntE3 idx1| <= 1) →
         (1 : ℝ) / 12 * (u + n1 + n2) <= ‖V‖ := by
       intro idx0 idx1 ⟨hc0, hbd0⟩ ⟨hc1, hb1, hd1⟩
       have hv0 : |V idx0| = u + n2 := by
         have hval : V idx0 = u * (b.toIntE3 idx0 - a.toIntE3 idx0) -
             (n1 * (c.toIntE3 idx0 - a.toIntE3 idx0) + n2 * (d.toIntE3 idx0 - a.toIntE3 idx0)) := by
           simp [V]
         rw [hval, hc0, sub_self, mul_zero, zero_add]
         rcases hbd0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
         · rw [h1, h2]; have : u * 1 - n2 * -1 = u + n2 := by ring
           rw [this, abs_of_nonneg (by linarith)]
         · rw [h1, h2]; have : u * -1 - n2 * 1 = -(u + n2) := by ring
           rw [this, abs_neg, abs_of_nonneg (by linarith)]
       have hv1 : n1 - u - n2 <= |V idx1| := by
         have hval : V idx1 = u * (b.toIntE3 idx1 - a.toIntE3 idx1) -
             n1 * (c.toIntE3 idx1 - a.toIntE3 idx1) - n2 * (d.toIntE3 idx1 - a.toIntE3 idx1) := by
           simp [V]; ring
         have htr : |n1 * (c.toIntE3 idx1 - a.toIntE3 idx1)| ≤
             |V idx1| + |u * (b.toIntE3 idx1 - a.toIntE3 idx1)| + |n2 * (d.toIntE3 idx1 - a.toIntE3 idx1)| := by
           have hdecomp : -(n1 * (c.toIntE3 idx1 - a.toIntE3 idx1)) =
               (V idx1 + -(u * (b.toIntE3 idx1 - a.toIntE3 idx1))) + n2 * (d.toIntE3 idx1 - a.toIntE3 idx1) := by
             linarith [hval]
           rw [<- abs_neg, hdecomp]
           have h1 := abs_add_le (V idx1 + -(u * (b.toIntE3 idx1 - a.toIntE3 idx1))) (n2 * (d.toIntE3 idx1 - a.toIntE3 idx1))
           have h2 := abs_add_le (V idx1) (-(u * (b.toIntE3 idx1 - a.toIntE3 idx1)))
           rw [abs_neg] at h2
           linarith
         rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn1, abs_of_nonneg hu, abs_of_nonneg hn2, hc1, mul_one] at htr
         nlinarith
       have hle0 : |V idx0| <= ‖V‖ := by simpa using PiLp.norm_apply_le V idx0
       have hle1 : |V idx1| <= ‖V‖ := by simpa using PiLp.norm_apply_le V idx1
       linarith
     have hac_ne : a ≠ c := fun h => hi2 (s.vert_inj h).symm
     have hex_idx1 : ∃ idx1 : Fin 3, |c.toIntE3 idx1 - a.toIntE3 idx1| = 1 ∧
         |b.toIntE3 idx1 - a.toIntE3 idx1| <= 1 /\ |d.toIntE3 idx1 - a.toIntE3 idx1| <= 1 := by
       have hbd1 : ∀ (x y z : ℤ), (x = z \/ x = z + 1) -> (y = z \/ y = z + 1) -> |(x : ℝ) - (y : ℝ)| <= 1 := by
         intro x y z hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> push_cast <;> norm_num
       have hbd1' : ∀ (x y z : ℤ), (x = z \/ x = z + 1) -> (y = z \/ y = z + 1) -> x ≠ y -> |(x : ℝ) - (y : ℝ)| = 1 := by
         intro x y z hx hy hne; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
         · exact (hne rfl).elim
         · push_cast; norm_num
         · push_cast; norm_num
         · exact (hne rfl).elim
       by_cases h0 : c.a ≠ a.a
       · exact ⟨0, hbd1' c.a a.a s.box.1 hc_s.1 ha_s.1 h0, hbd1 b.a a.a s.box.1 hb_s.1 ha_s.1, hbd1 d.a a.a t.box.1 hd_t.1 ha_t.1⟩
       · by_cases h1 : c.b ≠ a.b
         · exact ⟨1, hbd1' c.b a.b s.box.2.1 hc_s.2.1 ha_s.2.1 h1, hbd1 b.b a.b s.box.2.1 hb_s.2.1 ha_s.2.1, hbd1 d.b a.b t.box.2.1 hd_t.2.1 ha_t.2.1⟩
         · have h2 : c.c ≠ a.c := fun h2 =>
             hac_ne (OctV.ext (not_ne_iff.mp h0).symm (not_ne_iff.mp h1).symm h2.symm)
           exact ⟨2, hbd1' c.c a.c s.box.2.2 hc_s.2.2 ha_s.2.2 h2, hbd1 b.c a.c s.box.2.2 hb_s.2.2 ha_s.2.2, hbd1 d.c a.c t.box.2.2 hd_t.2.2 ha_t.2.2⟩
     obtain ⟨idx1, hidx1⟩ := hex_idx1
     by_cases hb0 : s.box.1 ≠ t.box.1
     · have hs1 : ∃ x ∈ ({a.a, b.a, c.a} : Set ℤ), x = s.box.1 := by
         obtain ⟨i, _, hi, _⟩ := hsp_s.1
         rcases hall_s i with rfl | rfl | rfl
         · exact ⟨a.a, by simp, hi⟩
         · exact ⟨b.a, by simp, hi⟩
         · exact ⟨c.a, by simp, hi⟩
       have hs2 : ∃ x ∈ ({a.a, b.a, c.a} : Set ℤ), x = s.box.1 + 1 := by
         obtain ⟨_, j, _, hj⟩ := hsp_s.1
         rcases hall_s j with rfl | rfl | rfl
         · exact ⟨a.a, by simp, hj⟩
         · exact ⟨b.a, by simp, hj⟩
         · exact ⟨c.a, by simp, hj⟩
       have ht1 : ∃ x ∈ ({a.a, c.a, d.a} : Set ℤ), x = t.box.1 := by
         obtain ⟨i, _, hi, _⟩ := hsp_t.1
         rcases hall_t i with rfl | rfl | rfl
         · exact ⟨a.a, by simp, by rw [hshared]; exact hi⟩
         · exact ⟨c.a, by simp, by rw [<- htk1]; exact hi⟩
         · exact ⟨d.a, by simp, hi⟩
       have ht2 : ∃ x ∈ ({a.a, c.a, d.a} : Set ℤ), x = t.box.1 + 1 := by
         obtain ⟨_, j, _, hj⟩ := hsp_t.1
         rcases hall_t j with rfl | rfl | rfl
         · exact ⟨a.a, by simp, by rw [hshared]; exact hj⟩
         · exact ⟨c.a, by simp, by rw [<- htk1]; exact hj⟩
         · exact ⟨d.a, by simp, hj⟩
       obtain ⟨hc0, hbd0⟩ := hcoord_sep a.a b.a c.a d.a s.box.1 t.box.1 ha_s.1 hb_s.1 hc_s.1 ha_t.1 hc_t.1 hd_t.1 hb0 hs1 hs2 ht1 ht2
       refine hclose_2 0 idx1 ⟨by simp [OctV.toIntE3, hc0], ?_⟩ hidx1
       rcases hbd0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
       · left; simp only [OctV.toIntE3, mk3_0, h1, h2]; push_cast; constructor <;> ring
       · right; simp only [OctV.toIntE3, mk3_0, h1, h2]; push_cast; constructor <;> ring
     · by_cases hb1 : s.box.2.1 ≠ t.box.2.1
       · have hs1 : ∃ x ∈ ({a.b, b.b, c.b} : Set ℤ), x = s.box.2.1 := by
           obtain ⟨i, _, hi, _⟩ := hsp_s.2.1
           rcases hall_s i with rfl | rfl | rfl
           · exact ⟨a.b, by simp, hi⟩
           · exact ⟨b.b, by simp, hi⟩
           · exact ⟨c.b, by simp, hi⟩
         have hs2 : ∃ x ∈ ({a.b, b.b, c.b} : Set ℤ), x = s.box.2.1 + 1 := by
           obtain ⟨_, j, _, hj⟩ := hsp_s.2.1
           rcases hall_s j with rfl | rfl | rfl
           · exact ⟨a.b, by simp, hj⟩
           · exact ⟨b.b, by simp, hj⟩
           · exact ⟨c.b, by simp, hj⟩
         have ht1 : ∃ x ∈ ({a.b, c.b, d.b} : Set ℤ), x = t.box.2.1 := by
           obtain ⟨i, _, hi, _⟩ := hsp_t.2.1
           rcases hall_t i with rfl | rfl | rfl
           · exact ⟨a.b, by simp, by rw [hshared]; exact hi⟩
           · exact ⟨c.b, by simp, by rw [<- htk1]; exact hi⟩
           · exact ⟨d.b, by simp, hi⟩
         have ht2 : ∃ x ∈ ({a.b, c.b, d.b} : Set ℤ), x = t.box.2.1 + 1 := by
           obtain ⟨_, j, _, hj⟩ := hsp_t.2.1
           rcases hall_t j with rfl | rfl | rfl
           · exact ⟨a.b, by simp, by rw [hshared]; exact hj⟩
           · exact ⟨c.b, by simp, by rw [<- htk1]; exact hj⟩
           · exact ⟨d.b, by simp, hj⟩
         obtain ⟨hc0, hbd0⟩ := hcoord_sep a.b b.b c.b d.b s.box.2.1 t.box.2.1 ha_s.2.1 hb_s.2.1 hc_s.2.1 ha_t.2.1 hc_t.2.1 hd_t.2.1 hb1 hs1 hs2 ht1 ht2
         refine hclose_2 1 idx1 ⟨by simp [OctV.toIntE3, hc0], ?_⟩ hidx1
         rcases hbd0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
         · left; simp only [OctV.toIntE3, mk3_1, h1, h2]; push_cast; constructor <;> ring
         · right; simp only [OctV.toIntE3, mk3_1, h1, h2]; push_cast; constructor <;> ring
       · have hb2 : s.box.2.2 ≠ t.box.2.2 := by
           intro h2; push Not at hb0 hb1
           exact hbox_ne (Prod.ext hb0 (Prod.ext hb1 h2))
         have hs1 : ∃ x ∈ ({a.c, b.c, c.c} : Set ℤ), x = s.box.2.2 := by
           obtain ⟨i, _, hi, _⟩ := hsp_s.2.2
           rcases hall_s i with rfl | rfl | rfl
           · exact ⟨a.c, by simp, hi⟩
           · exact ⟨b.c, by simp, hi⟩
           · exact ⟨c.c, by simp, hi⟩
         have hs2 : ∃ x ∈ ({a.c, b.c, c.c} : Set ℤ), x = s.box.2.2 + 1 := by
           obtain ⟨_, j, _, hj⟩ := hsp_s.2.2
           rcases hall_s j with rfl | rfl | rfl
           · exact ⟨a.c, by simp, hj⟩
           · exact ⟨b.c, by simp, hj⟩
           · exact ⟨c.c, by simp, hj⟩
         have ht1 : ∃ x ∈ ({a.c, c.c, d.c} : Set ℤ), x = t.box.2.2 := by
           obtain ⟨i, _, hi, _⟩ := hsp_t.2.2
           rcases hall_t i with rfl | rfl | rfl
           · exact ⟨a.c, by simp, by rw [hshared]; exact hi⟩
           · exact ⟨c.c, by simp, by rw [<- htk1]; exact hi⟩
           · exact ⟨d.c, by simp, hi⟩
         have ht2 : ∃ x ∈ ({a.c, c.c, d.c} : Set ℤ), x = t.box.2.2 + 1 := by
           obtain ⟨_, j, _, hj⟩ := hsp_t.2.2
           rcases hall_t j with rfl | rfl | rfl
           · exact ⟨a.c, by simp, by rw [hshared]; exact hj⟩
           · exact ⟨c.c, by simp, by rw [<- htk1]; exact hj⟩
           · exact ⟨d.c, by simp, hj⟩
         obtain ⟨hc0, hbd0⟩ := hcoord_sep a.c b.c c.c d.c s.box.2.2 t.box.2.2 ha_s.2.2 hb_s.2.2 hc_s.2.2 ha_t.2.2 hc_t.2.2 hd_t.2.2 hb2 hs1 hs2 ht1 ht2
         refine hclose_2 2 idx1 ⟨by simp [OctV.toIntE3, hc0], ?_⟩ hidx1
         rcases hbd0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
         · left; simp only [OctV.toIntE3, mk3_2, h1, h2]; push_cast; constructor <;> ring
         · right; simp only [OctV.toIntE3, mk3_2, h1, h2]; push_cast; constructor <;> ring
   have hj'_or : j' = j1 \/ j' = j2 := (fin3_eq_or hj1 hj2 hj12 j').resolve_left hj'_ne0
   rcases hj'_or with hj'1 | hj'2
   · rw [hj'1] at hij'
     exact hcase j1 j2 m1 m2 hj1 hj2 hj12 hm1 hm2 hij'.symm
   · rw [hj'2] at hij'
     have h := hcase j2 j1 m2 m1 hj2 hj1 hj12.symm hm2 hm1 hij'.symm
     rw [add_comm (m2 • _) (m1 • _)] at h
     linarith
structure PLImmersionData where
 N : ℕ
 hN : 3 <= N
 p : OctV N -> E3
 n : OctV N -> E3
 h : OctT N -> ℝ
 c_h : ℝ
 hc_h : 0 < c_h
 p_even : ∀ v, p v.neg = p v
 n_odd : ∀ v, n v.neg = -n v
 n_unit : ∀ v, ‖n v‖ = 1
 h_even : ∀ t, h t.neg = h t
 gp_ne : ∀ v w : OctV N, v.canon (by omega) ≠ w.canon (by omega) -> p v ≠ p w
 gp_ncol : ∀ v0 v1 v2 : OctV N,
   v0.canon (by omega) ≠ v1.canon (by omega) →
   v0.canon (by omega) ≠ v2.canon (by omega) →
   v1.canon (by omega) ≠ v2.canon (by omega) →
   cross3 (p v1 - p v0) (p v2 - p v0) ≠ 0
 gp_ncop : ∀ v0 v1 v2 v3 : OctV N,
   v0.canon (by omega) ≠ v1.canon (by omega) →
   v0.canon (by omega) ≠ v2.canon (by omega) →
   v0.canon (by omega) ≠ v3.canon (by omega) →
   v1.canon (by omega) ≠ v2.canon (by omega) →
   v1.canon (by omega) ≠ v3.canon (by omega) →
   v2.canon (by omega) ≠ v3.canon (by omega) →
   det3 (p v1 - p v0) (p v2 - p v0) (p v3 - p v0) ≠ 0
 ori_pos : ∀ (t : OctT N) (i : Fin 3),
   0 < inner ℝ (cross3 (p (t.vert 1) - p (t.vert 0)) (p (t.vert 2) - p (t.vert 0))) (n (t.vert i))
 vshare_disj : ∀ (s t : OctT N) (i0 j0 : Fin 3),
   s.vert i0 = t.vert j0 →
   (∀ i j : Fin 3, s.vert i = t.vert j -> s.vert i = s.vert i0) →
   ∀ a0 a1 a2 b0 b1 b2 : ℝ,
     0 <= a0 -> 0 <= a1 -> 0 <= a2 -> a0 + a1 + a2 = 1 →
     0 <= b0 -> 0 <= b1 -> 0 <= b2 -> b0 + b1 + b2 = 1 →
     a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2) =
     b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2) →
     (match i0 with | 0 => a0 | 1 => a1 | 2 => a2) = 1 ∧
     (match j0 with | 0 => b0 | 1 => b1 | 2 => b2) = 1
 height_sep : ∀ (s t : OctT N),
   (∀ i j : Fin 3, (s.vert i).canon (by omega) ≠ (t.vert j).canon (by omega)) →
   (∃ a0 a1 a2 b0 b1 b2 : ℝ, 0 <= a0 /\ 0 <= a1 /\ 0 <= a2 /\ a0 + a1 + a2 = 1 ∧
     0 <= b0 /\ 0 <= b1 /\ 0 <= b2 /\ b0 + b1 + b2 = 1 ∧
     a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2) =
     b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2)) →
   c_h <= |h s - h t|
 height_adj : ∀ (s : OctT N) (i : Fin 3), |h s - h (s.oppTri i)| < c_h / 2
 shifted_edge_disj_vshare : ∀ (s t : OctT N) (i : Fin 3) (δ : ℝ), 0 < δ →
   let a := (s.edge i).1; let b := (s.edge i).2
   (∃ j0 : Fin 3, t.vert j0 = a) →
   (∀ j : Fin 3, t.vert j ≠ b) →
   ∀ (u b0 b1 b2 : ℝ), 0 <= u -> u <= 1 →
     0 <= b0 -> 0 <= b1 -> 0 <= b2 -> b0 + b1 + b2 = 1 →
     ((1 - u) • (p a + δ • n a) + u • (p b + δ • n b)) ≠
     b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2)
 shifted_edge_disj_vshare_right : ∀ (s t : OctT N) (i : Fin 3) (δ : ℝ), 0 < δ →
   let a := (s.edge i).1; let b := (s.edge i).2
   (∃ j0 : Fin 3, t.vert j0 = b) →
   (∀ j : Fin 3, t.vert j ≠ a) →
   ∀ (u b0 b1 b2 : ℝ), 0 <= u -> u <= 1 →
     0 <= b0 -> 0 <= b1 -> 0 <= b2 -> b0 + b1 + b2 = 1 →
     ((1 - u) • (p a + δ • n a) + u • (p b + δ • n b)) ≠
     b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2)
 shifted_tri_point_disj : ∀ (s t : OctT N) (i0 j0 : Fin 3),
   s ≠ t -> s.vert i0 = t.vert j0 →
   ∀ (a0 a1 a2 b0 b1 b2 r : ℝ),
     0 <= a0 -> 0 <= a1 -> 0 <= a2 -> a0 + a1 + a2 = 1 →
     0 <= b0 -> 0 <= b1 -> 0 <= b2 -> b0 + b1 + b2 = 1 →
     (r ≠ 0 \/ (0 < a0 /\ 0 < a1 /\ 0 < a2)) →
     (a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2) + r • n (s.vert i0)) ≠
     (b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2))
lemma gaussVec_eq_proj {A : E3 →L[ℝ] E3} {u : E3} (hu : u ∈ S2) (hAu : A u = 0) (z : E3) :
   gaussVec A z = (inner ℝ z u) • gaussVec A u := by
 obtain ⟨e1, e2, he1, he2, hue1, hue2, he12, hcr⟩ := exists_frame_S2 u hu
 have hu_norm : ‖u‖ = 1 := by have := Metric.mem_sphere.mp hu; rwa [dist_zero_right] at this
 have hz : z = (inner ℝ z e1) • e1 + (inner ℝ z e2) • e2 + (inner ℝ z u) • u := by
   set r := z - ((inner ℝ z e1) • e1 + (inner ℝ z e2) • e2 + (inner ℝ z u) • u)
   have hre1 : inner ℝ r e1 = 0 := by
     dsimp [r]; rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
       inner_smul_left, real_inner_self_eq_norm_sq, he1, real_inner_comm e1 e2, he12, hue1]; simp
   have hre2 : inner ℝ r e2 = 0 := by
     dsimp [r]; rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
       inner_smul_left, real_inner_self_eq_norm_sq, he2, he12, hue2]; simp
   have hru : inner ℝ r u = 0 := by
     dsimp [r]; rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
       inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, real_inner_comm u e1, hue1,
       real_inner_comm u e2, hue2]; simp
   have hcr0 : cross3 r u = 0 := by
     have hbac : cross3 (cross3 e1 e2) r = (inner ℝ e1 r) • e2 - (inner ℝ e2 r) • e1 := by
       apply e3_ext <;> simp [cross3, inner_e3] <;> ring
     rw [hcr, real_inner_comm r e1, hre1, real_inner_comm r e2, hre2] at hbac
     simp only [zero_smul, sub_self] at hbac
     rw [cross3_anticomm r u, hbac, neg_zero]
   have hsq := norm_sq_cross3 r u
   rw [hcr0, norm_zero, hu_norm, hru] at hsq
   exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))
 have hge1 : gaussVec A e1 = 0 := by
   have he1_cr : cross3 e2 u = e1 := by
     have hbac : cross3 e2 (cross3 e1 e2) = (inner ℝ e2 e2) • e1 - (inner ℝ e2 e1) • e2 := by
       apply e3_ext <;> simp only [cross3, inner_e3, PiLp.sub_apply, PiLp.smul_apply, mk3_0, mk3_1, mk3_2, smul_eq_mul] <;> ring
     rw [hcr, real_inner_self_eq_norm_sq, he2, real_inner_comm e1 e2, he12] at hbac
     simpa using hbac
   rw [<- he1_cr, <- cross3_A_eq_gaussVec, hAu]
   apply e3_ext <;> simp [cross3]
 have hge2 : gaussVec A e2 = 0 := by
   have he2_cr : cross3 u e1 = e2 := by
     have hbac : cross3 (cross3 e1 e2) e1 = (inner ℝ e1 e1) • e2 - (inner ℝ e2 e1) • e1 := by
       apply e3_ext <;> simp only [cross3, inner_e3, PiLp.sub_apply, PiLp.smul_apply, mk3_0, mk3_1, mk3_2, smul_eq_mul] <;> ring
     rw [hcr, real_inner_self_eq_norm_sq, he1, real_inner_comm e1 e2, he12] at hbac
     simpa using hbac
   rw [<- he2_cr, <- cross3_A_eq_gaussVec, hAu]
   apply e3_ext <;> simp [cross3]
 have hadd : ∀ v w : E3, gaussVec A (v + w) = gaussVec A v + gaussVec A w := by
   intro v w; apply e3_ext <;> simp [gaussVec] <;> ring
 have hlin_s : ∀ (a : ℝ) (v : E3), gaussVec A (a • v) = a • gaussVec A v := by
   intro a v; apply e3_ext <;> simp [gaussVec] <;> ring
 conv_lhs => rw [hz]
 rw [hadd, hadd, hlin_s, hlin_s, hlin_s, hge1, hge2, smul_zero, smul_zero, add_zero, zero_add]
lemma l1_perp_bound {p q : E3}
   (hp : |p 0| + |p 1| + |p 2| = 1) (hq : |q 0| + |q 1| + |q 2| = 1)
   (hclose : ‖q - p‖ <= 1 / 4) :
   let u := ‖p‖⁻¹ • p
   (1 : ℝ) / 2 * ‖q - p‖ <= ‖(q - p) - (inner ℝ u (q - p)) • u‖ := by
 intro u
 have hp_sq : (1 : ℝ) / 3 <= ‖p‖ ^ 2 := by
   rw [norm_sq_e3]
   nlinarith [sq_nonneg (|p 0| - |p 1|), sq_nonneg (|p 1| - |p 2|), sq_nonneg (|p 2| - |p 0|),
     sq_abs (p 0), sq_abs (p 1), sq_abs (p 2)]
 have hp_ge : (1 : ℝ) / 2 <= ‖p‖ := by nlinarith [norm_nonneg p]
 have hp_le : ‖p‖ <= 1 := by
   have : ‖p‖ ^ 2 <= 1 := by
     rw [norm_sq_e3]
     nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2),
       sq_abs (p 0), sq_abs (p 1), sq_abs (p 2)]
   nlinarith [norm_nonneg p]
 have hp0 : ‖p‖ ≠ 0 := by linarith
 have hu_norm : ‖u‖ = 1 := by
   dsimp [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0]
 set w := q - p
 set α := inner ℝ u w
 set w_perp := w - α • u
 have hwp_orth : inner ℝ u w_perp = 0 := by
   dsimp [w_perp]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]; ring
 have hpyth : ‖w‖ ^ 2 = ‖w_perp‖ ^ 2 + α ^ 2 := by
   have h1 : w = w_perp + α • u := by dsimp [w_perp]; abel
   conv_lhs => rw [h1]
   rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm,
     inner_smul_right, real_inner_comm u w_perp, hwp_orth]; ring
 set t := α / ‖p‖
 have hq_eq : q = (1 + t) • p + w_perp := by
   have hu_eq : α • u = t • p := by dsimp [u, t]; rw [smul_smul]; congr 1
   have : q = p + w := by dsimp [w]; abel
   rw [this, show w = w_perp + α • u by dsimp [w_perp]; abel, hu_eq, add_smul, one_smul]; abel
 have ht_abs : |t| <= 1 / 2 := by
   have hα_le : |α| <= ‖w‖ := by
     have := abs_real_inner_le_norm u w; rwa [hu_norm, one_mul] at this
   dsimp [t]; rw [abs_div, abs_of_pos (by linarith : 0 < ‖p‖)]
   rw [div_le_iff₀ (by linarith : 0 < ‖p‖)]; linarith
 have h1t_pos : 0 <= 1 + t := by linarith [abs_le.mp ht_abs]
 set l1_wp := |w_perp 0| + |w_perp 1| + |w_perp 2|
 have hl1_sq : l1_wp ^ 2 <= 3 * ‖w_perp‖ ^ 2 := by
   rw [norm_sq_e3]
   dsimp [l1_wp]
   nlinarith [sq_nonneg (|w_perp 0| - |w_perp 1|), sq_nonneg (|w_perp 1| - |w_perp 2|),
     sq_nonneg (|w_perp 2| - |w_perp 0|), sq_abs (w_perp 0), sq_abs (w_perp 1), sq_abs (w_perp 2)]
 have ht_le_l1 : |t| <= l1_wp := by
   have hupper : 1 <= (1 + t) + l1_wp := by
     have h0 : |((1 + t) • p + w_perp) 0| <= (1 + t) * |p 0| + |w_perp 0| := by
       simpa [abs_mul, abs_of_nonneg h1t_pos] using abs_add_le ((1 + t) * p 0) (w_perp 0)
     have h1 : |((1 + t) • p + w_perp) 1| <= (1 + t) * |p 1| + |w_perp 1| := by
       simpa [abs_mul, abs_of_nonneg h1t_pos] using abs_add_le ((1 + t) * p 1) (w_perp 1)
     have h2 : |((1 + t) • p + w_perp) 2| <= (1 + t) * |p 2| + |w_perp 2| := by
       simpa [abs_mul, abs_of_nonneg h1t_pos] using abs_add_le ((1 + t) * p 2) (w_perp 2)
     have hq0 : |q 0| <= (1 + t) * |p 0| + |w_perp 0| := by rwa [hq_eq]
     have hq1 : |q 1| <= (1 + t) * |p 1| + |w_perp 1| := by rwa [hq_eq]
     have hq2 : |q 2| <= (1 + t) * |p 2| + |w_perp 2| := by rwa [hq_eq]
     have hsum : |q 0| + |q 1| + |q 2| <= (1 + t) * (|p 0| + |p 1| + |p 2|) + l1_wp := by
       dsimp [l1_wp]; linarith
     rw [hq, hp, mul_one] at hsum; exact hsum
   have hlower : (1 + t) <= 1 + l1_wp := by
     have hsub : (1 + t) • p = q + (-w_perp) := by rw [hq_eq]; abel
     have h0 : (1 + t) * |p 0| <= |q 0| + |w_perp 0| := by
       have := abs_add_le (q 0) (-w_perp 0)
       have heq : (1 + t) * p 0 = q 0 + (-w_perp 0) := by
         have := congrArg (fun v : E3 => v 0) hsub; simpa using this
       rw [<- heq, abs_mul, abs_of_nonneg h1t_pos, abs_neg] at this; exact this
     have h1 : (1 + t) * |p 1| <= |q 1| + |w_perp 1| := by
       have := abs_add_le (q 1) (-w_perp 1)
       have heq : (1 + t) * p 1 = q 1 + (-w_perp 1) := by
         have := congrArg (fun v : E3 => v 1) hsub; simpa using this
       rw [<- heq, abs_mul, abs_of_nonneg h1t_pos, abs_neg] at this; exact this
     have h2 : (1 + t) * |p 2| <= |q 2| + |w_perp 2| := by
       have := abs_add_le (q 2) (-w_perp 2)
       have heq : (1 + t) * p 2 = q 2 + (-w_perp 2) := by
         have := congrArg (fun v : E3 => v 2) hsub; simpa using this
       rw [<- heq, abs_mul, abs_of_nonneg h1t_pos, abs_neg] at this; exact this
     dsimp [l1_wp]; nlinarith
   rw [abs_le]; constructor <;> linarith
 have hα_sq : α ^ 2 <= 3 * ‖w_perp‖ ^ 2 := by
   have hαt : α = t * ‖p‖ := by dsimp [t]; field_simp [hp0]
   rw [hαt, mul_pow]
   have htsq : t ^ 2 <= l1_wp ^ 2 := by
     rw [<- sq_abs t]; nlinarith [abs_nonneg t, show 0 <= l1_wp by dsimp [l1_wp]; positivity]
   have hpsq : ‖p‖ ^ 2 <= 1 := by nlinarith [hp_le, norm_nonneg p]
   nlinarith [sq_nonneg t, hpsq, htsq, hl1_sq]
 have h4 : ‖w‖ ^ 2 <= 4 * ‖w_perp‖ ^ 2 := by linarith
 nlinarith [norm_nonneg w, norm_nonneg w_perp]
structure LiftedCtx (D : LiftedData) where
 M2 : ℝ
 L_F : ℝ
 L_H : ℝ
 c_imm : ℝ
 c_ori : ℝ
 δ0 : ℝ
 c_sep : ℝ
 η_N : ℝ
 N : ℕ
 ε : ℝ
 p : OctV N -> E3
 n : OctV N -> E3
 h : OctT N -> ℝ
 hM2_pos : 0 < M2
 hLF_pos : 0 < L_F
 hLH_pos : 0 < L_H
 hcimm_pos : 0 < c_imm
 hcori_pos : 0 < c_ori
 hδ0_pos : 0 < δ0
 hcsep_pos : 0 < c_sep
 hηN_pos : 0 < η_N
 hN3 : 3 <= N
 hNpos : 0 < N
 hNr : (0 : ℝ) < (N : ℝ)
 hε_pos : 0 < ε
 hLF_bd : ∀ z : E3, (1 : ℝ) / 3 <= ‖z‖ -> ‖z‖ <= 2 -> ‖fderiv ℝ D.F z‖ <= L_F
 hF_lip : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 -> ‖D.F y - D.F x‖ <= L_F * ‖y - x‖
 hH_lip : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 -> |D.H y - D.H x| <= L_H * ‖y - x‖
 hF_fd_lip : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 -> ‖fderiv ℝ D.F y - fderiv ℝ D.F x‖ <= M2 * ‖y - x‖
 hF_taylor : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 →
   ‖D.F y - D.F x - fderiv ℝ D.F x (y - x)‖ <= M2 * ‖y - x‖ ^ 2
 hcimm_bd : ∀ x ∈ S2, ∀ w : E3, inner ℝ x w = 0 -> c_imm * ‖w‖ <= ‖fderiv ℝ D.F x w‖
 hF_fd_scale : ∀ (c : ℝ), 0 < c -> ∀ v : E3, v ≠ 0 -> fderiv ℝ D.F (c • v) = c⁻¹ • fderiv ℝ D.F v
 hF_fd_rad : ∀ u ∈ S2, fderiv ℝ D.F u u = 0
 hcori_bd : ∀ x ∈ S2, c_ori <= inner ℝ (gaussVec (fderiv ℝ D.F x) x) (D.N x)
 hδ0_12 : δ0 <= 1 / 12
 hδ0_M2 : δ0 <= c_imm / (8 * M2)
 hcsep_bd : ∀ x y : E3, x ∈ S2 -> y ∈ S2 -> δ0 / 4 <= ‖x - y‖ -> δ0 / 4 <= ‖x + y‖ →
   c_sep <= ‖D.F x - D.F y‖ + |D.H x - D.H y|
 hηN_half : η_N <= 1 / 2
 hηN_ori : η_N <= c_ori / (16 * (L_F + 1) ^ 2)
 hN_100 : (100 : ℝ) < (N : ℝ)
 hN_M2 : 2000 * M2 / c_imm < (N : ℝ)
 hN_ori : 400 * (L_F + 1) * M2 / c_ori < (N : ℝ)
 hN_LF : 400 * L_F / c_sep < (N : ℝ)
 hN_LH : 400 * L_H / c_sep < (N : ℝ)
 hN_δ0 : 40 / δ0 < (N : ℝ)
 hε_imm : ε <= c_imm / (2000 * (N : ℝ))
 hε_ori : ε <= c_ori / (400 * (L_F + 1) * (N : ℝ) ^ 2)
 hε_sep : ε <= c_sep / 100
 hp_even : ∀ v, p v.neg = p v
 hp_close : ∀ v : OctV N, ‖p v - D.F v.toE3‖ < ε
 hn_def : ∀ v, n v = D.N (v.toS2 hNpos)
 hh_def : ∀ t, h t = (D.H (t.vert 0).toE3 + D.H (t.vert 1).toE3 + D.H (t.vert 2).toE3) / 3
 hgp_ne : ∀ v w : OctV N, v.canon hNpos ≠ w.canon hNpos -> p v ≠ p w
 hgp_ncol : ∀ v0 v1 v2 : OctV N,
   v0.canon hNpos ≠ v1.canon hNpos -> v0.canon hNpos ≠ v2.canon hNpos →
   v1.canon hNpos ≠ v2.canon hNpos -> cross3 (p v1 - p v0) (p v2 - p v0) ≠ 0
 hgp_ncop : ∀ v0 v1 v2 v3 : OctV N,
   v0.canon hNpos ≠ v1.canon hNpos -> v0.canon hNpos ≠ v2.canon hNpos →
   v0.canon hNpos ≠ v3.canon hNpos -> v1.canon hNpos ≠ v2.canon hNpos →
   v1.canon hNpos ≠ v3.canon hNpos -> v2.canon hNpos ≠ v3.canon hNpos →
   det3 (p v1 - p v0) (p v2 - p v0) (p v3 - p v0) ≠ 0
 htri_edge_le : ∀ (t : OctT N) (i j : Fin 3), ‖(t.vert i).toE3 - (t.vert j).toE3‖ <= 2 / (N : ℝ)
 h2N_lt : (2 : ℝ) / (N : ℝ) <= 1 / 6
 hN_tri_close : ∀ (t : OctT N) (i j : Fin 3), ‖n (t.vert i) - n (t.vert j)‖ < η_N
set_option maxHeartbeats 800000 in
lemma exists_LiftedCtx (D : LiftedData) : Nonempty (LiftedCtx D) := by
 let Ann : Set E3 := {v | (1 : ℝ) / 3 <= ‖v‖ /\ ‖v‖ <= 2}
 have hAnn_compact : IsCompact Ann := by
   refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset ?_ (fun v hv => by
     rw [Metric.mem_closedBall, dist_zero_right]; exact hv.2)
   exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
 have hAnn_sub : Ann ⊆ ({(0 : E3)}ᶜ) := fun v hv h0 => by
   have h0' : v = 0 := h0; rw [h0'] at hv; simp only [Ann, mem_ofPred_eq, norm_zero] at hv; linarith
 have hAnn_ne : Ann.Nonempty := ⟨mk3 1 0 0, by
   have h1 : ‖mk3 1 0 0‖ = 1 := by
     have : ‖mk3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_e3]; simp
     nlinarith [norm_nonneg (mk3 1 0 0)]
   change (1 : ℝ) / 3 <= ‖mk3 1 0 0‖ /\ ‖mk3 1 0 0‖ <= 2
   rw [h1]; norm_num⟩
 have hF_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ D.F) ({(0 : E3)}ᶜ) :=
   D.F_smooth.fderiv_of_isOpen isOpen_ne (by simp)
 have hF_fd2_cont : ContinuousOn (fun v => ‖fderiv ℝ (fderiv ℝ D.F) v‖) Ann :=
   ((hF_fd_cd.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).mono hAnn_sub).norm
 have hF_fd_cont : ContinuousOn (fun v => ‖fderiv ℝ D.F v‖) Ann :=
   ((D.F_smooth.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).mono hAnn_sub).norm
 have hH_fd_cont : ContinuousOn (fun v => ‖fderiv ℝ D.H v‖) Ann :=
   ((D.H_smooth.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).mono hAnn_sub).norm
 obtain ⟨x_M2, _, hM2_max⟩ := hAnn_compact.exists_isMaxOn hAnn_ne hF_fd2_cont
 let M2 : ℝ := max 1 ‖fderiv ℝ (fderiv ℝ D.F) x_M2‖
 have hM2_pos : 0 < M2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 have hM2_bd : ∀ z ∈ Ann, ‖fderiv ℝ (fderiv ℝ D.F) z‖ <= M2 := fun z hz =>
   le_trans (hM2_max hz) (le_max_right _ _)
 obtain ⟨x_LF, _, hLF_max⟩ := hAnn_compact.exists_isMaxOn hAnn_ne hF_fd_cont
 let L_F : ℝ := max 1 ‖fderiv ℝ D.F x_LF‖
 have hLF_pos : 0 < L_F := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 have hLF_bd : ∀ z ∈ Ann, ‖fderiv ℝ D.F z‖ <= L_F := fun z hz =>
   le_trans (hLF_max hz) (le_max_right _ _)
 obtain ⟨x_LH, _, hLH_max⟩ := hAnn_compact.exists_isMaxOn hAnn_ne hH_fd_cont
 let L_H : ℝ := max 1 ‖fderiv ℝ D.H x_LH‖
 have hLH_pos : 0 < L_H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 have hLH_bd : ∀ z ∈ Ann, ‖fderiv ℝ D.H z‖ <= L_H := fun z hz =>
   le_trans (hLH_max hz) (le_max_right _ _)
 have hseg_Ann : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 →
     ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ann := by
   intro x y hx1 hx2 hxy t ht
   have ht0 : 0 <= t := ht.1; have ht1 : t <= 1 := ht.2
   have htsm : ‖t • (y - x)‖ <= 1 / 6 := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]; nlinarith [norm_nonneg (y - x)]
   constructor
   · have htr := norm_sub_le (x + t • (y - x)) (t • (y - x))
     rw [add_sub_cancel_right] at htr; linarith
   · exact le_trans (norm_add_le _ _) (by linarith)
 have hF_lip : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 →
     ‖D.F y - D.F x‖ <= L_F * ‖y - x‖ := by
   intro x y hx1 hx2 hxy
   let g : ℝ -> E3 := fun t => D.F (x + t • (y - x))
   let g' : ℝ -> E3 := fun t => fderiv ℝ D.F (x + t • (y - x)) (y - x)
   have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := by
     intro t ht
     have hz := hAnn_sub (hseg_Ann x y hx1 hx2 hxy t ht)
     have hfd := ((D.F_smooth.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
     have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
       simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
     exact (hfd.comp_hasDerivAt t hl).hasDerivWithinAt
   have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ <= L_F * ‖y - x‖ := by
     intro t ht
     have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ D.F (x + t • (y - x))) (y - x)
     have h2 := hLF_bd _ (hseg_Ann x y hx1 hx2 hxy t ⟨ht.1, le_of_lt ht.2⟩)
     exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
   simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hgd hbd
 have hH_lip : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 →
     |D.H y - D.H x| <= L_H * ‖y - x‖ := by
   intro x y hx1 hx2 hxy
   let g : ℝ -> ℝ := fun t => D.H (x + t • (y - x))
   let g' : ℝ -> ℝ := fun t => fderiv ℝ D.H (x + t • (y - x)) (y - x)
   have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := by
     intro t ht
     have hz := hAnn_sub (hseg_Ann x y hx1 hx2 hxy t ht)
     have hfd := ((D.H_smooth.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
     have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
       simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
     exact (hfd.comp_hasDerivAt t hl).hasDerivWithinAt
   have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ <= L_H * ‖y - x‖ := by
     intro t ht
     have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ D.H (x + t • (y - x))) (y - x)
     have h2 := hLH_bd _ (hseg_Ann x y hx1 hx2 hxy t ⟨ht.1, le_of_lt ht.2⟩)
     exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
   simpa [g, Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' hgd hbd
 have hF_fd_lip : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 →
     ‖fderiv ℝ D.F y - fderiv ℝ D.F x‖ <= M2 * ‖y - x‖ := by
   intro x y hx1 hx2 hxy
   let g : ℝ -> (E3 →L[ℝ] E3) := fun t => fderiv ℝ D.F (x + t • (y - x))
   let g' : ℝ -> (E3 →L[ℝ] E3) := fun t => fderiv ℝ (fderiv ℝ D.F) (x + t • (y - x)) (y - x)
   have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := by
     intro t ht
     have hz := hAnn_sub (hseg_Ann x y hx1 hx2 hxy t ht)
     have hfd := ((hF_fd_cd.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
     have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
       simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
     exact (hfd.comp_hasDerivAt t hl).hasDerivWithinAt
   have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ <= M2 * ‖y - x‖ := by
     intro t ht
     have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ D.F) (x + t • (y - x))) (y - x)
     have h2 := hM2_bd _ (hseg_Ann x y hx1 hx2 hxy t ⟨ht.1, le_of_lt ht.2⟩)
     exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
   simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hgd hbd
 have hF_taylor : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> ‖x‖ <= 1 -> ‖y - x‖ <= 1 / 6 →
     ‖D.F y - D.F x - fderiv ℝ D.F x (y - x)‖ <= M2 * ‖y - x‖ ^ 2 := by
   intro x y hx1 hx2 hxy
   let g : ℝ -> E3 := fun t => D.F (x + t • (y - x)) - D.F x - t • fderiv ℝ D.F x (y - x)
   let g' : ℝ -> E3 := fun t => (fderiv ℝ D.F (x + t • (y - x)) - fderiv ℝ D.F x) (y - x)
   have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc (0 : ℝ) 1) t := by
     intro t ht
     have hz := hAnn_sub (hseg_Ann x y hx1 hx2 hxy t ht)
     have hfd := ((D.F_smooth.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
     have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
       simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
     have h1 : HasDerivAt (fun s : ℝ => D.F (x + s • (y - x)) - D.F x)
         (fderiv ℝ D.F (x + t • (y - x)) (y - x)) t := (hfd.comp_hasDerivAt t hl).sub_const _
     have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ D.F x (y - x))
         (fderiv ℝ D.F x (y - x)) t := by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ D.F x (y - x))
     exact (h1.sub h2).hasDerivWithinAt
   have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ <= M2 * ‖y - x‖ ^ 2 := by
     intro t ht
     have hxt : ‖(x + t • (y - x)) - x‖ <= 1 / 6 := by
       rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
       nlinarith [ht.2, norm_nonneg (y - x)]
     have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ D.F (x + t • (y - x)) - fderiv ℝ D.F x) (y - x)
     have h2 := hF_fd_lip x (x + t • (y - x)) hx1 hx2 hxt
     rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h2
     have h3 : M2 * (t * ‖y - x‖) * ‖y - x‖ <= M2 * ‖y - x‖ ^ 2 := by
       have ht1 : t <= 1 := le_of_lt ht.2
       have hmul : M2 * (t * ‖y - x‖) * ‖y - x‖ = t * (M2 * ‖y - x‖ ^ 2) := by ring
       rw [hmul]
       nlinarith [ht1, mul_nonneg (le_of_lt hM2_pos) (sq_nonneg ‖y - x‖)]
     exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) h3)
   have hres := norm_image_sub_le_of_norm_deriv_le_segment_01' hgd hbd
   have hg1 : g 1 = D.F y - D.F x - fderiv ℝ D.F x (y - x) := by dsimp [g]; simp
   have hg0 : g 0 = 0 := by dsimp [g]; simp
   simpa [hg1, hg0] using hres
 have hKtan_comp : IsCompact ({p : E3 × E3 | p.1 ∈ S2 /\ p.2 ∈ S2 /\ inner ℝ p.1 p.2 = 0}) := by
   refine ((isCompact_sphere (0 : E3) 1).prod (isCompact_sphere (0 : E3) 1)).of_isClosed_subset ?_
     (fun p hp => ⟨hp.1, hp.2.1⟩)
   exact ((Metric.isClosed_sphere (x := (0 : E3)) (ε := 1)).preimage continuous_fst).inter
     (((Metric.isClosed_sphere (x := (0 : E3)) (ε := 1)).preimage continuous_snd).inter
       (isClosed_eq (continuous_inner.comp (continuous_fst.prodMk continuous_snd)) continuous_const))
 have hKtan_ne : ({p : E3 × E3 | p.1 ∈ S2 /\ p.2 ∈ S2 /\ inner ℝ p.1 p.2 = 0}).Nonempty :=
   ⟨(mk3 1 0 0, mk3 0 1 0), by rw [mem_S2_iff]; norm_num, by rw [mem_S2_iff]; norm_num, by simp [inner_e3]⟩
 have hKtan_cont : ContinuousOn (fun p : E3 × E3 => ‖fderiv ℝ D.F p.1 p.2‖)
     {p : E3 × E3 | p.1 ∈ S2 /\ p.2 ∈ S2 /\ inner ℝ p.1 p.2 = 0} := by
   have hfd : ContinuousOn (fun x => fderiv ℝ D.F x) S2 :=
     (D.F_smooth.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).mono
       (fun x hx h0 => by rw [h0, mem_S2_iff] at hx; norm_num at hx)
   have hcomp : ContinuousOn (fun p : E3 × E3 => (fderiv ℝ D.F p.1, p.2))
       {p : E3 × E3 | p.1 ∈ S2 /\ p.2 ∈ S2 /\ inner ℝ p.1 p.2 = 0} :=
     (hfd.comp continuous_fst.continuousOn (fun p hp => hp.1)).prodMk continuous_snd.continuousOn
   exact ((isBoundedBilinearMap_apply.continuous).comp_continuousOn hcomp).norm
 obtain ⟨p_imm, hp_imm, hcimm_min⟩ := hKtan_comp.exists_isMinOn hKtan_ne hKtan_cont
 let c_imm : ℝ := ‖fderiv ℝ D.F p_imm.1 p_imm.2‖
 have hcimm_pos : 0 < c_imm := by
   refine norm_pos_iff.mpr (fun h0 => ?_)
   have hw0 := D.F_imm _ hp_imm.1 _ hp_imm.2.2 h0
   have := hp_imm.2.1; rw [hw0, mem_S2_iff] at this; norm_num at this
 have hcimm_bd : ∀ x ∈ S2, ∀ w : E3, inner ℝ x w = 0 -> c_imm * ‖w‖ <= ‖fderiv ℝ D.F x w‖ := by
   intro x hx w hxw
   by_cases hw0 : w = 0
   · simp [hw0]
   · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
     let u := ‖w‖⁻¹ • w
     have huS2 : u ∈ S2 := by
       rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
       exact inv_mul_cancel₀ (ne_of_gt hnw)
     have hxu : inner ℝ x u = 0 := by rw [inner_smul_right, hxw, mul_zero]
     have hmin : c_imm <= ‖fderiv ℝ D.F x u‖ := isMinOn_iff.mp hcimm_min (x, u) ⟨hx, huS2, hxu⟩
     have hsc : ‖fderiv ℝ D.F x u‖ = ‖w‖⁻¹ * ‖fderiv ℝ D.F x w‖ := by
       dsimp [u]; rw [map_smul, norm_smul, norm_inv, norm_norm]
     rw [hsc] at hmin
     have := mul_le_mul_of_nonneg_left hmin (le_of_lt hnw)
     rwa [<- mul_assoc, mul_inv_cancel₀ (ne_of_gt hnw), one_mul, mul_comm] at this
 have hF_fd_scale : ∀ (c : ℝ), 0 < c -> ∀ v : E3, v ≠ 0 →
     fderiv ℝ D.F (c • v) = c⁻¹ • fderiv ℝ D.F v := by
   intro c hc v hv
   have hcv : c • v ≠ 0 := smul_ne_zero (ne_of_gt hc) hv
   have hfd_cv := ((D.F_smooth.contDiffAt (isOpen_ne.mem_nhds hcv)).differentiableAt (by simp)).hasFDerivAt
   have hsc_fd : HasFDerivAt (fun w : E3 => c • w) (c • ContinuousLinearMap.id ℝ E3) v :=
     (c • ContinuousLinearMap.id ℝ E3).hasFDerivAt
   have hcomp := hfd_cv.comp v hsc_fd
   have heq : (D.F ∘ fun w : E3 => c • w) = D.F := funext (fun w => D.F_scale c hc w)
   rw [heq] at hcomp
   have hfd_v := hcomp.fderiv
   apply ContinuousLinearMap.ext; intro w
   have hw_eq := congrArg (fun L : E3 →L[ℝ] E3 => L w) hfd_v
   simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
     smul_apply] at hw_eq ⊢
   rw [hw_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
 have hF_fd_rad : ∀ u ∈ S2, fderiv ℝ D.F u u = 0 := by
   intro u hu
   have hu0 : u ≠ 0 := fun h => by rw [h, mem_S2_iff] at hu; norm_num at hu
   have hcd := ((D.F_smooth.contDiffAt (isOpen_ne.mem_nhds hu0)).differentiableAt (by simp)).hasFDerivAt
   have hline : HasDerivAt (fun t : ℝ => (1 + t) • u) u (0 : ℝ) := by
     simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u
   have hcomp := (by simpa using hcd : HasFDerivAt D.F (fderiv ℝ D.F u) ((1 + (0 : ℝ)) • u)).comp_hasDerivAt 0 hline
   have hconst : (fun t : ℝ => D.F ((1 + t) • u)) =ᶠ[𝓝 (0 : ℝ)] fun _ => D.F u := by
     filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
     exact D.F_scale (1 + t) (by linarith [mem_Ioi.mp ht]) u
   exact (hcomp.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const (0 : ℝ) (D.F u))
 have hG_S2_cont : ContinuousOn (fun x => inner ℝ (gaussVec (fderiv ℝ D.F x) x) (D.N x)) S2 := by
   have hfd_S2 : ContinuousOn (fun x => fderiv ℝ D.F x) S2 :=
     (D.F_smooth.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).mono
       (fun x hx h0 => by rw [h0, mem_S2_iff] at hx; norm_num at hx)
   have hcol : ∀ v : E3, ContinuousOn (fun x => fderiv ℝ D.F x v) S2 := fun v =>
     ((ContinuousLinearMap.apply ℝ E3 v).continuous).comp_continuousOn hfd_S2
   have hcross_cont : ∀ (u v : E3 -> E3), ContinuousOn u S2 -> ContinuousOn v S2 →
       ContinuousOn (fun x => cross3 (u x) (v x)) S2 := by
     intro u v hu hv
     rw [continuousOn_iff_continuous_domRestrict] at hu hv ⊢
     apply continuous_e_of_coords; intro i
     have hu_c : ∀ m, Continuous (fun x : S2 => (u x.1).ofLp m) := fun m => (continuous_e3_coord m).comp hu
     have hv_c : ∀ m, Continuous (fun x : S2 => (v x.1).ofLp m) := fun m => (continuous_e3_coord m).comp hv
     fin_cases i
     · exact ((hu_c 1).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 1))
     · exact ((hu_c 2).mul (hv_c 0)).sub ((hu_c 0).mul (hv_c 2))
     · exact ((hu_c 0).mul (hv_c 1)).sub ((hu_c 1).mul (hv_c 0))
   have hg_cont : ContinuousOn (fun x => gaussVec (fderiv ℝ D.F x) x) S2 :=
     (((continuous_e3_coord 0).continuousOn.smul (hcross_cont _ _ (hcol (mk3 0 1 0)) (hcol (mk3 0 0 1)))).add
      ((continuous_e3_coord 1).continuousOn.smul (hcross_cont _ _ (hcol (mk3 0 0 1)) (hcol (mk3 1 0 0))))).add
      ((continuous_e3_coord 2).continuousOn.smul (hcross_cont _ _ (hcol (mk3 1 0 0)) (hcol (mk3 0 1 0))))
   exact continuous_inner.comp_continuousOn (hg_cont.prodMk D.N_cont)
 have hS2_ne : S2.Nonempty := ⟨mk3 1 0 0, by rw [mem_S2_iff]; norm_num⟩
 obtain ⟨x_ori, hx_ori, hcori_min⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn hS2_ne hG_S2_cont
 let c_ori : ℝ := inner ℝ (gaussVec (fderiv ℝ D.F x_ori) x_ori) (D.N x_ori)
 have hcori_pos : 0 < c_ori := by
   obtain ⟨u, w, _, _, _, _, _, hcr⟩ := exists_frame_S2 _ hx_ori
   have := D.N_pos _ u w hx_ori hcr
   rwa [cross3_A_eq_gaussVec, hcr] at this
 have hcori_bd : ∀ x ∈ S2, c_ori <= inner ℝ (gaussVec (fderiv ℝ D.F x) x) (D.N x) :=
   fun x hx => hcori_min hx
 let δ0 : ℝ := min (1 / 12) (c_imm / (8 * M2))
 have hδ0_pos : 0 < δ0 := lt_min (by norm_num) (by positivity)
 let Kfar : Set (E3 × E3) := {p | p.1 ∈ S2 /\ p.2 ∈ S2 /\ δ0 / 4 <= ‖p.1 - p.2‖ /\ δ0 / 4 <= ‖p.1 + p.2‖}
 have hKfar_comp : IsCompact Kfar := by
   refine ((isCompact_sphere (0 : E3) 1).prod (isCompact_sphere (0 : E3) 1)).of_isClosed_subset ?_
     (fun p hp => ⟨hp.1, hp.2.1⟩)
   exact ((Metric.isClosed_sphere (x := (0 : E3)) (ε := 1)).preimage continuous_fst).inter
     (((Metric.isClosed_sphere (x := (0 : E3)) (ε := 1)).preimage continuous_snd).inter
       ((isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd).norm)))
 have hKfar_ne : Kfar.Nonempty := by
   refine ⟨(mk3 1 0 0, mk3 0 1 0), by rw [mem_S2_iff]; norm_num, by rw [mem_S2_iff]; norm_num, ?_, ?_⟩
   · have hsq : ‖mk3 1 0 0 - mk3 0 1 0‖ ^ 2 = 2 := by rw [norm_sq_e3]; simp; norm_num
     have hle : δ0 <= 1 / 12 := min_le_left _ _
     nlinarith [norm_nonneg (mk3 1 0 0 - mk3 0 1 0)]
   · have hsq : ‖mk3 1 0 0 + mk3 0 1 0‖ ^ 2 = 2 := by rw [norm_sq_e3]; simp; norm_num
     have hle : δ0 <= 1 / 12 := min_le_left _ _
     nlinarith [norm_nonneg (mk3 1 0 0 + mk3 0 1 0)]
 have hF_S2_cont : ContinuousOn D.F S2 :=
   D.F_smooth.continuousOn.mono (fun x hx h0 => by rw [h0, mem_S2_iff] at hx; norm_num at hx)
 have hH_S2_cont : ContinuousOn D.H S2 :=
   D.H_smooth.continuousOn.mono (fun x hx h0 => by rw [h0, mem_S2_iff] at hx; norm_num at hx)
 have hKfar_cont : ContinuousOn (fun p : E3 × E3 => ‖D.F p.1 - D.F p.2‖ + |D.H p.1 - D.H p.2|) Kfar :=
   ((hF_S2_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)).sub
     (hF_S2_cont.comp continuous_snd.continuousOn (fun p hp => hp.2.1))).norm.add
   ((hH_S2_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)).sub
     (hH_S2_cont.comp continuous_snd.continuousOn (fun p hp => hp.2.1))).abs
 obtain ⟨p_sep, hp_sep, hcsep_min⟩ := hKfar_comp.exists_isMinOn hKfar_ne hKfar_cont
 let c_sep : ℝ := ‖D.F p_sep.1 - D.F p_sep.2‖ + |D.H p_sep.1 - D.H p_sep.2|
 have hcsep_pos : 0 < c_sep := by
   by_contra hle; push Not at hle
   have hF0 : D.F p_sep.1 = D.F p_sep.2 :=
     sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [abs_nonneg (D.H p_sep.1 - D.H p_sep.2)]))
   have hH0 : D.H p_sep.1 = D.H p_sep.2 :=
     sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [norm_nonneg (D.F p_sep.1 - D.F p_sep.2)]))
   rcases D.sep _ _ hp_sep.1 hp_sep.2.1 hF0 hH0 with heq | hneg
   · have := hp_sep.2.2.1; rw [heq, sub_self, norm_zero] at this; linarith
   · have := hp_sep.2.2.2; rw [hneg, neg_add_cancel, norm_zero] at this; linarith
 have hcsep_bd : ∀ x y : E3, x ∈ S2 -> y ∈ S2 -> δ0 / 4 <= ‖x - y‖ -> δ0 / 4 <= ‖x + y‖ →
     c_sep <= ‖D.F x - D.F y‖ + |D.H x - D.H y| :=
   fun x y hx hy h1 h2 => isMinOn_iff.mp hcsep_min (x, y) ⟨hx, hy, h1, h2⟩
 let η_N : ℝ := min (1 / 2) (c_ori / (16 * (L_F + 1) ^ 2))
 have hηN_pos : 0 < η_N := lt_min (by norm_num) (by positivity)
 obtain ⟨δ_N, hδN_pos, hδN_spec'⟩ := Metric.uniformContinuousOn_iff.mp
   ((isCompact_sphere (0 : E3) 1).uniformContinuousOn_of_continuous D.N_cont) η_N hηN_pos
 have hδN_spec : ∀ x ∈ S2, ∀ y ∈ S2, ‖x - y‖ < δ_N -> ‖D.N x - D.N y‖ < η_N := by
   intro x hx y hy hlt
   simpa [dist_eq_norm] using hδN_spec' x hx y hy (by simpa [dist_eq_norm] using hlt)
 let R_need : ℝ := max 100 (max (2000 * M2 / c_imm) (max (400 * (L_F + 1) * M2 / c_ori)
   (max (400 * L_F / c_sep) (max (400 * L_H / c_sep) (max (40 / δ0) (40 / δ_N))))))
 let N : ℕ := Nat.ceil R_need + 10
 have hN3 : 3 <= N := by dsimp [N]; omega
 have hNpos : 0 < N := by omega
 have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
 have hN_ge : R_need < (N : ℝ) := by
   have := Nat.le_ceil R_need
   have : (Nat.ceil R_need : ℝ) + 10 = (N : ℝ) := by dsimp [N]; push_cast; ring
   linarith
 have hN_100 : (100 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_ge
 have hN_M2 : 2000 * M2 / c_imm < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
 have hN_ori : 400 * (L_F + 1) * M2 / c_ori < (N : ℝ) :=
   lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN_ge
 have hN_LF : 400 * L_F / c_sep < (N : ℝ) :=
   lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN_ge
 have hN_LH : 400 * L_H / c_sep < (N : ℝ) :=
   lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hN_ge
 have hN_δ0 : 40 / δ0 < (N : ℝ) :=
   lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hN_ge
 have hN_δN : 40 / δ_N < (N : ℝ) :=
   lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hN_ge
 let ε : ℝ := min (c_imm / (2000 * (N : ℝ)))
   (min (c_ori / (400 * (L_F + 1) * (N : ℝ) ^ 2)) (c_sep / 100))
 have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
 let eqv := Fintype.equivFin (PosOctV N)
 let f0 : Fin (Fintype.card (PosOctV N)) -> E3 := fun idx => D.F (eqv.symm idx).1.toE3
 obtain ⟨g, hgp⟩ := exists_general_position (Fintype.card (PosOctV N)) f0 hε_pos
 let p : OctV N -> E3 := fun v => g (eqv (v.canon hNpos))
 let n : OctV N -> E3 := fun v => D.N (v.toS2 hNpos)
 let h : OctT N -> ℝ := fun t => (D.H (t.vert 0).toE3 + D.H (t.vert 1).toE3 + D.H (t.vert 2).toE3) / 3
 have hp_even : ∀ v, p v.neg = p v := fun v => by dsimp [p]; rw [OctV.canon_neg]
 have hp_close : ∀ v : OctV N, ‖p v - D.F v.toE3‖ < ε := by
   intro v
   have h1 := hgp.1 (eqv (v.canon hNpos))
   have hFeq : D.F (v.canon hNpos).1.toE3 = D.F v.toE3 := by
     unfold OctV.canon; split_ifs
     · rfl
     · rw [OctV.toE3_neg, D.F_even]
   simpa [p, f0, hFeq] using h1
 have htri_edge_le : ∀ (t : OctT N) (i j : Fin 3), ‖(t.vert i).toE3 - (t.vert j).toE3‖ <= 2 / (N : ℝ) := by
   intro t i j
   by_cases hij : i = j
   · rw [hij, sub_self, norm_zero]; positivity
   · have h2 := OctT.edge_norm_sq_int t i j hij
     have hsc : (t.vert i).toE3 - (t.vert j).toE3 = ((N : ℝ)⁻¹) • ((t.vert i).toIntE3 - (t.vert j).toIntE3) := by
       rw [OctV.toE3_eq_inv_smul, OctV.toE3_eq_inv_smul, smul_sub]
     rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNr)]
     have hle2 : ‖(t.vert i).toIntE3 - (t.vert j).toIntE3‖ <= 2 := by nlinarith [norm_nonneg ((t.vert i).toIntE3 - (t.vert j).toIntE3)]
     rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hle2 (le_of_lt hNr)
 have h2N_lt : (2 : ℝ) / (N : ℝ) <= 1 / 6 := by
   rw [div_le_div_iff₀ hNr (by norm_num)]; linarith
 have hS2_lip : ∀ x y : E3, (1 : ℝ) / 2 <= ‖x‖ -> (1 : ℝ) / 2 <= ‖y‖ →
     ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ <= 4 * ‖x - y‖ := by
   intro x y hx hy
   have hde : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
     rw [smul_sub, sub_smul]; abel
   rw [hde]
   have h1 : ‖‖x‖⁻¹ • (x - y)‖ <= 2 * ‖x - y‖ := by
     rw [norm_smul, norm_inv, norm_norm]
     have : ‖x‖⁻¹ <= 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
     nlinarith [norm_nonneg (x - y)]
   have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ <= 2 * ‖x - y‖ := by
     rw [norm_smul, Real.norm_eq_abs]
     have hdiff : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
       field_simp [show ‖x‖ ≠ 0 by linarith, show ‖y‖ ≠ 0 by linarith]
     rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < ‖x‖ * ‖y‖)]
     have hmul : |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
       field_simp [show ‖x‖ ≠ 0 by linarith, show ‖y‖ ≠ 0 by linarith]
     rw [hmul]
     have htr : |‖y‖ - ‖x‖| <= ‖x - y‖ := by
       rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
     rw [div_le_iff₀ (by linarith : 0 < ‖x‖)]; nlinarith [norm_nonneg (x - y)]
   exact le_trans (norm_add_le _ _) (by linarith)
 have hN_tri_close : ∀ (t : OctT N) (i j : Fin 3), ‖n (t.vert i) - n (t.vert j)‖ < η_N := by
   intro t i j
   refine hδN_spec _ (OctV.toS2_mem hNpos _) _ (OctV.toS2_mem hNpos _) ?_
   have h1 := hS2_lip (t.vert i).toE3 (t.vert j).toE3
     (OctV.norm_toE3_bounds hNpos _).1 (OctV.norm_toE3_bounds hNpos _).1
   have h2 := htri_edge_le t i j
   have h3 : (8 : ℝ) / (N : ℝ) < δ_N := by
     rw [div_lt_iff₀ hNr]; have := (div_lt_iff₀ hδN_pos).mp hN_δN; linarith
   have h42 : 4 * ((2 : ℝ) / (N : ℝ)) = 8 / (N : ℝ) := by ring
   dsimp [OctV.toS2]; linarith
 exact ⟨{
   M2 := M2, L_F := L_F, L_H := L_H, c_imm := c_imm, c_ori := c_ori, δ0 := δ0,
   c_sep := c_sep, η_N := η_N, N := N, ε := ε, p := p, n := n, h := h,
   hM2_pos := hM2_pos, hLF_pos := hLF_pos, hLH_pos := hLH_pos, hcimm_pos := hcimm_pos,
   hcori_pos := hcori_pos, hδ0_pos := hδ0_pos, hcsep_pos := hcsep_pos, hηN_pos := hηN_pos,
   hN3 := hN3, hNpos := hNpos, hNr := hNr, hε_pos := hε_pos,
   hLF_bd := fun z h1 h2 => hLF_bd z ⟨h1, h2⟩,
   hF_lip := hF_lip, hH_lip := hH_lip, hF_fd_lip := hF_fd_lip, hF_taylor := hF_taylor,
   hcimm_bd := hcimm_bd, hF_fd_scale := hF_fd_scale, hF_fd_rad := hF_fd_rad,
   hcori_bd := hcori_bd,
   hδ0_12 := min_le_left _ _, hδ0_M2 := min_le_right _ _,
   hcsep_bd := hcsep_bd,
   hηN_half := min_le_left _ _, hηN_ori := min_le_right _ _,
   hN_100 := hN_100, hN_M2 := hN_M2, hN_ori := hN_ori, hN_LF := hN_LF, hN_LH := hN_LH,
   hN_δ0 := hN_δ0,
   hε_imm := min_le_left _ _,
   hε_ori := le_trans (min_le_right _ _) (min_le_left _ _),
   hε_sep := le_trans (min_le_right _ _) (min_le_right _ _),
   hp_even := hp_even, hp_close := hp_close,
   hn_def := fun _ => rfl, hh_def := fun _ => rfl,
   hgp_ne := fun v w hne => hgp.2.1 _ _ (eqv.injective.ne hne),
   hgp_ncol := fun v0 v1 v2 h01 h02 h12 =>
     hgp.2.2.1 _ _ _ (eqv.injective.ne h01) (eqv.injective.ne h02) (eqv.injective.ne h12),
   hgp_ncop := fun v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 =>
     hgp.2.2.2 _ _ _ _ (eqv.injective.ne h01) (eqv.injective.ne h02) (eqv.injective.ne h03)
       (eqv.injective.ne h12) (eqv.injective.ne h13) (eqv.injective.ne h23),
   htri_edge_le := htri_edge_le, h2N_lt := h2N_lt, hN_tri_close := hN_tri_close
 }⟩
set_option maxHeartbeats 600000 in
lemma LiftedCtx.ori_pos {D : LiftedData} (C : LiftedCtx D) (t : OctT C.N) (i : Fin 3) :
   0 < inner ℝ (cross3 (C.p (t.vert 1) - C.p (t.vert 0)) (C.p (t.vert 2) - C.p (t.vert 0))) (C.n (t.vert i)) := by
 rcases C with ⟨M2, L_F, L_H, c_imm, c_ori, δ0, c_sep, η_N, N, ε, p, n, h,
   hM2_pos, hLF_pos, hLH_pos, hcimm_pos, hcori_pos, hδ0_pos, hcsep_pos, hηN_pos,
   hN3, hNpos, hNr, hε_pos, hLF_bd, hF_lip, hH_lip, hF_fd_lip, hF_taylor, hcimm_bd,
   hF_fd_scale, hF_fd_rad, hcori_bd, hδ0_12, hδ0_M2, hcsep_bd, hηN_half, hηN_ori,
   hN_100, hN_M2, hN_ori, hN_LF, hN_LH, hN_δ0, hε_imm, hε_ori, hε_sep,
   hp_even, hp_close, hn_def, hh_def, hgp_ne, hgp_ncol, hgp_ncop,
   htri_edge_le, h2N_lt, hN_tri_close⟩
 dsimp only at t ⊢
 set v0 := (t.vert 0).toE3
 set e1 := (t.vert 1).toE3 - v0
 set e2 := (t.vert 2).toE3 - v0
 set A := fderiv ℝ D.F v0
 set u0 := (t.vert 0).toS2 hNpos
 have hv0_bd := OctV.norm_toE3_bounds hNpos (t.vert 0)
 have he1_le : ‖e1‖ <= 2 / (N : ℝ) := htri_edge_le t 1 0
 have he2_le : ‖e2‖ <= 2 / (N : ℝ) := htri_edge_le t 2 0
 have hlead : c_ori / (N : ℝ) ^ 2 <= inner ℝ (cross3 (A e1) (A e2)) (n (t.vert 0)) := by
   have hAu : A = ‖v0‖⁻¹ • fderiv ℝ D.F u0 := by
     have hv0_eq : v0 = ‖v0‖ • u0 := by
       dsimp [u0, OctV.toS2]; rw [smul_smul, mul_inv_cancel₀ (by linarith [hv0_bd.1]), one_smul]
     have hu0_ne : u0 ≠ 0 := fun h => by
       have hmem : u0 ∈ S2 := OctV.toS2_mem hNpos (t.vert 0); rw [h, mem_S2_iff] at hmem; norm_num at hmem
     have hsc := hF_fd_scale ‖v0‖ (by linarith [hv0_bd.1]) u0 hu0_ne
     rwa [<- hv0_eq] at hsc
   have hcr_eq : cross3 (A e1) (A e2) =
       (‖v0‖⁻¹ ^ 2 * inner ℝ (cross3 e1 e2) u0) • gaussVec (fderiv ℝ D.F u0) u0 := by
     have hsc2 : cross3 (A e1) (A e2) = (‖v0‖⁻¹ ^ 2) • cross3 (fderiv ℝ D.F u0 e1) (fderiv ℝ D.F u0 e2) := by
       rw [hAu]; apply e3_ext <;> simp [cross3] <;> ring
     rw [hsc2, cross3_A_eq_gaussVec, gaussVec_eq_proj (OctV.toS2_mem hNpos _) (hF_fd_rad u0 (OctV.toS2_mem hNpos _)),
       smul_smul]
   rw [hcr_eq, inner_smul_left]
   have hdet : inner ℝ (cross3 e1 e2) u0 = 1 / (‖v0‖ * (N : ℝ) ^ 2) := by
     have hdet_int := OctT.det3_int_verts t
     have he1_sc : e1 = ((N : ℝ)⁻¹) • ((t.vert 1).toIntE3 - (t.vert 0).toIntE3) := by
       dsimp [e1, v0]; rw [OctV.toE3_eq_inv_smul, OctV.toE3_eq_inv_smul, smul_sub]
     have he2_sc : e2 = ((N : ℝ)⁻¹) • ((t.vert 2).toIntE3 - (t.vert 0).toIntE3) := by
       dsimp [e2, v0]; rw [OctV.toE3_eq_inv_smul, OctV.toE3_eq_inv_smul, smul_sub]
     have hv0_sc : v0 = ((N : ℝ)⁻¹) • (t.vert 0).toIntE3 := OctV.toE3_eq_inv_smul _
     have hd : det3 e1 e2 v0 = 1 / (N : ℝ) ^ 2 := by
       rw [he1_sc, he2_sc, hv0_sc]
       have hscale_det : det3 ((N : ℝ)⁻¹ • ((t.vert 1).toIntE3 - (t.vert 0).toIntE3))
           ((N : ℝ)⁻¹ • ((t.vert 2).toIntE3 - (t.vert 0).toIntE3))
           ((N : ℝ)⁻¹ • (t.vert 0).toIntE3) =
           ((N : ℝ)⁻¹) ^ 3 * det3 ((t.vert 1).toIntE3 - (t.vert 0).toIntE3)
             ((t.vert 2).toIntE3 - (t.vert 0).toIntE3) (t.vert 0).toIntE3 := by
         simp only [det3_eq, PiLp.smul_apply, smul_eq_mul]; ring
       rw [hscale_det, hdet_int]; field_simp [ne_of_gt hNr]
     dsimp [u0, OctV.toS2]
     rw [inner_smul_right, <- det3, hd]
     dsimp [v0]
     field_simp [ne_of_gt hNr, show ‖(t.vert 0).toE3‖ ≠ 0 by linarith [hv0_bd.1]]
   rw [hdet]
   have hcoef : 1 / (N : ℝ) ^ 2 <= ‖v0‖⁻¹ ^ 2 * (1 / (‖v0‖ * (N : ℝ) ^ 2)) := by
     have h1 : 1 <= ‖v0‖⁻¹ := by rw [one_le_inv₀ (by linarith [hv0_bd.1])]; exact hv0_bd.2
     have h13 : 1 <= ‖v0‖⁻¹ ^ 3 := one_le_pow₀ h1
     have h2 : ‖v0‖⁻¹ ^ 2 * (1 / (‖v0‖ * (N : ℝ) ^ 2)) = (‖v0‖⁻¹ ^ 3) * (1 / (N : ℝ) ^ 2) := by
       field_simp [ne_of_gt hNr, show ‖v0‖ ≠ 0 by linarith [hv0_bd.1]]
     rw [h2]; nlinarith [show (0 : ℝ) < 1 / (N : ℝ) ^ 2 by positivity]
   have hcori := hcori_bd u0 (OctV.toS2_mem hNpos _)
   have hn0 : n (t.vert 0) = D.N u0 := hn_def (t.vert 0)
   rw [hn0]
   have hpos_coef : 0 <= ‖v0‖⁻¹ ^ 2 * (1 / (‖v0‖ * (N : ℝ) ^ 2)) := by positivity
   calc c_ori / (N : ℝ) ^ 2 = (1 / (N : ℝ) ^ 2) * c_ori := by ring
     _ <= (‖v0‖⁻¹ ^ 2 * (1 / (‖v0‖ * (N : ℝ) ^ 2))) * c_ori := by nlinarith [hcori_pos]
     _ <= (‖v0‖⁻¹ ^ 2 * (1 / (‖v0‖ * (N : ℝ) ^ 2))) * inner ℝ (gaussVec (fderiv ℝ D.F u0) u0) (D.N u0) :=
         mul_le_mul_of_nonneg_left hcori hpos_coef
     _ = _ := by simp
 set w1 := p (t.vert 1) - p (t.vert 0)
 set w2 := p (t.vert 2) - p (t.vert 0)
 have herr1 : ‖w1 - A e1‖ <= 4 * M2 / (N : ℝ) ^ 2 + 2 * ε := by
   have hde : w1 - A e1 = (p (t.vert 1) - D.F (t.vert 1).toE3) - (p (t.vert 0) - D.F v0) +
       (D.F (t.vert 1).toE3 - D.F v0 - A e1) := by dsimp [w1, v0]; abel
   rw [hde]
   have ht1 := hF_taylor v0 (t.vert 1).toE3 hv0_bd.1 hv0_bd.2 (le_trans he1_le h2N_lt)
   have ht1' : M2 * ‖e1‖ ^ 2 <= 4 * M2 / (N : ℝ) ^ 2 := by
     have hsq : ‖e1‖ ^ 2 <= 4 / (N : ℝ) ^ 2 := by
       have h2 : (2 / (N : ℝ)) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
       nlinarith only [he1_le, norm_nonneg e1, h2]
     calc M2 * ‖e1‖ ^ 2 <= M2 * (4 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hM2_pos)
       _ = 4 * M2 / (N : ℝ) ^ 2 := by ring
   have hp1 := hp_close (t.vert 1); have hp0 := hp_close (t.vert 0)
   calc ‖(p (t.vert 1) - D.F (t.vert 1).toE3) - (p (t.vert 0) - D.F v0) + (D.F (t.vert 1).toE3 - D.F v0 - A e1)‖
       <= ‖(p (t.vert 1) - D.F (t.vert 1).toE3) - (p (t.vert 0) - D.F v0)‖ + ‖D.F (t.vert 1).toE3 - D.F v0 - A e1‖ := norm_add_le _ _
     _ <= (‖p (t.vert 1) - D.F (t.vert 1).toE3‖ + ‖p (t.vert 0) - D.F v0‖) + M2 * ‖e1‖ ^ 2 := add_le_add (norm_sub_le _ _) ht1
     _ <= 4 * M2 / (N : ℝ) ^ 2 + 2 * ε := by linarith only [ht1', hp1, hp0]
 have herr2 : ‖w2 - A e2‖ <= 4 * M2 / (N : ℝ) ^ 2 + 2 * ε := by
   have hde : w2 - A e2 = (p (t.vert 2) - D.F (t.vert 2).toE3) - (p (t.vert 0) - D.F v0) +
       (D.F (t.vert 2).toE3 - D.F v0 - A e2) := by dsimp [w2, v0]; abel
   rw [hde]
   have ht2 := hF_taylor v0 (t.vert 2).toE3 hv0_bd.1 hv0_bd.2 (le_trans he2_le h2N_lt)
   have ht2' : M2 * ‖e2‖ ^ 2 <= 4 * M2 / (N : ℝ) ^ 2 := by
     have hsq : ‖e2‖ ^ 2 <= 4 / (N : ℝ) ^ 2 := by
       have h2 : (2 / (N : ℝ)) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
       nlinarith only [he2_le, norm_nonneg e2, h2]
     calc M2 * ‖e2‖ ^ 2 <= M2 * (4 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hM2_pos)
       _ = 4 * M2 / (N : ℝ) ^ 2 := by ring
   have hp2 := hp_close (t.vert 2); have hp0 := hp_close (t.vert 0)
   calc ‖(p (t.vert 2) - D.F (t.vert 2).toE3) - (p (t.vert 0) - D.F v0) + (D.F (t.vert 2).toE3 - D.F v0 - A e2)‖
       <= ‖(p (t.vert 2) - D.F (t.vert 2).toE3) - (p (t.vert 0) - D.F v0)‖ + ‖D.F (t.vert 2).toE3 - D.F v0 - A e2‖ := norm_add_le _ _
     _ <= (‖p (t.vert 2) - D.F (t.vert 2).toE3‖ + ‖p (t.vert 0) - D.F v0‖) + M2 * ‖e2‖ ^ 2 := add_le_add (norm_sub_le _ _) ht2
     _ <= 4 * M2 / (N : ℝ) ^ 2 + 2 * ε := by linarith only [ht2', hp2, hp0]
 have hAe1_le : ‖A e1‖ <= 2 * L_F / (N : ℝ) := by
   have h1 := ContinuousLinearMap.le_opNorm A e1
   have h2 := hLF_bd v0 (by linarith [hv0_bd.1]) (by linarith [hv0_bd.2])
   calc ‖A e1‖ <= ‖A‖ * ‖e1‖ := h1
     _ <= L_F * (2 / (N : ℝ)) := mul_le_mul h2 he1_le (norm_nonneg _) (le_of_lt hLF_pos)
     _ = 2 * L_F / (N : ℝ) := by ring
 have hAe2_le : ‖A e2‖ <= 2 * L_F / (N : ℝ) := by
   have h1 := ContinuousLinearMap.le_opNorm A e2
   have h2 := hLF_bd v0 (by linarith [hv0_bd.1]) (by linarith [hv0_bd.2])
   calc ‖A e2‖ <= ‖A‖ * ‖e2‖ := h1
     _ <= L_F * (2 / (N : ℝ)) := mul_le_mul h2 he2_le (norm_nonneg _) (le_of_lt hLF_pos)
     _ = 2 * L_F / (N : ℝ) := by ring
 have hnorm_cross : ∀ x y : E3, ‖cross3 x y‖ <= ‖x‖ * ‖y‖ := by
   intro x y
   have h := norm_sq_cross3 x y
   have hsq : ‖cross3 x y‖ ^ 2 <= (‖x‖ * ‖y‖) ^ 2 := by nlinarith only [h, sq_nonneg (inner ℝ x y)]
   nlinarith only [hsq, norm_nonneg (cross3 x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]
 have hcr_diff : cross3 w1 w2 - cross3 (A e1) (A e2) =
     cross3 (w1 - A e1) (A e2) + cross3 (A e1) (w2 - A e2) + cross3 (w1 - A e1) (w2 - A e2) := by
   apply e3_ext <;> simp [cross3] <;> ring
 have herr_lt : 4 * M2 / (N : ℝ) ^ 2 + 2 * ε <= c_ori / (50 * (L_F + 1) * (N : ℝ)) := by
   have h1 : 4 * M2 / (N : ℝ) ^ 2 <= c_ori / (100 * (L_F + 1) * (N : ℝ)) := by
     have hN_ori' : 400 * (L_F + 1) * M2 < (N : ℝ) * c_ori := (div_lt_iff₀ hcori_pos).mp hN_ori
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hmul : 4 * M2 * (100 * (L_F + 1) * (N : ℝ)) = (400 * (L_F + 1) * M2) * (N : ℝ) := by ring
     rw [hmul]; nlinarith only [hN_ori', hNr]
   have h2 : 2 * ε <= c_ori / (100 * (L_F + 1) * (N : ℝ)) := by
     have hε2 : ε <= c_ori / (400 * (L_F + 1) * (N : ℝ) ^ 2) := hε_ori
     have hN1 : (1 : ℝ) <= (N : ℝ) := by linarith only [hN_100]
     have hcalc : 2 * (c_ori / (400 * (L_F + 1) * (N : ℝ) ^ 2)) <= c_ori / (100 * (L_F + 1) * (N : ℝ)) := by
       rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
       have hL : 2 * c_ori * (100 * (L_F + 1) * (N : ℝ)) = 200 * (c_ori * (L_F + 1) * (N : ℝ)) := by ring
       have hR : c_ori * (400 * (L_F + 1) * (N : ℝ) ^ 2) = 400 * (N : ℝ) * (c_ori * (L_F + 1) * (N : ℝ)) := by ring
       rw [hL, hR]; nlinarith only [show 0 < c_ori * (L_F + 1) * (N : ℝ) by positivity, hN1]
     linarith only [hε2, hcalc]
   have hadd : c_ori / (100 * (L_F + 1) * (N : ℝ)) + c_ori / (100 * (L_F + 1) * (N : ℝ)) =
       c_ori / (50 * (L_F + 1) * (N : ℝ)) := by
     field_simp [ne_of_gt hNr, show L_F + 1 ≠ 0 by linarith only [hLF_pos]]; ring
   linarith only [h1, h2, hadd]
 have hcori_le_LF2 : c_ori <= 4 * (L_F + 1) ^ 2 := by
   obtain ⟨u, w, hu, hw, _, _, _, hcr⟩ := exists_frame_S2 (mk3 1 0 0) (by rw [mem_S2_iff]; norm_num)
   have h1 := hcori_bd (mk3 1 0 0) (by rw [mem_S2_iff]; norm_num)
   have hge : cross3 (fderiv ℝ D.F (mk3 1 0 0) u) (fderiv ℝ D.F (mk3 1 0 0) w) =
       gaussVec (fderiv ℝ D.F (mk3 1 0 0)) (mk3 1 0 0) := by rw [cross3_A_eq_gaussVec, hcr]
   rw [<- hge] at h1
   have h2 := abs_real_inner_le_norm (cross3 (fderiv ℝ D.F (mk3 1 0 0) u) (fderiv ℝ D.F (mk3 1 0 0) w))
     (D.N (mk3 1 0 0))
   rw [D.N_unit _ (by rw [mem_S2_iff]; norm_num), mul_one] at h2
   have h3 := hnorm_cross (fderiv ℝ D.F (mk3 1 0 0) u) (fderiv ℝ D.F (mk3 1 0 0) w)
   have hmk1 : ‖mk3 1 0 0‖ = 1 := by
     have hsq : ‖mk3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_e3]; simp
     nlinarith only [hsq, norm_nonneg (mk3 1 0 0)]
   have h4 : ‖fderiv ℝ D.F (mk3 1 0 0) u‖ <= L_F := by
     have := ContinuousLinearMap.le_opNorm (fderiv ℝ D.F (mk3 1 0 0)) u
     rw [hu, mul_one] at this; exact le_trans this (hLF_bd _ (by rw [hmk1]; norm_num) (by rw [hmk1]; norm_num))
   have h5 : ‖fderiv ℝ D.F (mk3 1 0 0) w‖ <= L_F := by
     have := ContinuousLinearMap.le_opNorm (fderiv ℝ D.F (mk3 1 0 0)) w
     rw [hw, mul_one] at this; exact le_trans this (hLF_bd _ (by rw [hmk1]; norm_num) (by rw [hmk1]; norm_num))
   have h6 : ‖fderiv ℝ D.F (mk3 1 0 0) u‖ * ‖fderiv ℝ D.F (mk3 1 0 0) w‖ <= L_F ^ 2 := by
     nlinarith only [h4, h5, norm_nonneg (fderiv ℝ D.F (mk3 1 0 0) u), norm_nonneg (fderiv ℝ D.F (mk3 1 0 0) w), hLF_pos]
   have h7 : inner ℝ (cross3 (fderiv ℝ D.F (mk3 1 0 0) u) (fderiv ℝ D.F (mk3 1 0 0) w)) (D.N (mk3 1 0 0)) <= L_F ^ 2 :=
     le_trans (le_abs_self _) (le_trans h2 (le_trans h3 h6))
   nlinarith only [h1, h7, hLF_pos]
 have herr_cr : ‖cross3 w1 w2 - cross3 (A e1) (A e2)‖ <= c_ori / (4 * (N : ℝ) ^ 2) := by
   rw [hcr_diff]
   have h1 : ‖cross3 (w1 - A e1) (A e2)‖ <= (c_ori / (50 * (L_F + 1) * (N : ℝ))) * (2 * L_F / (N : ℝ)) :=
     le_trans (hnorm_cross _ _) (mul_le_mul (le_trans herr1 herr_lt) hAe2_le (norm_nonneg _) (by positivity))
   have h2 : ‖cross3 (A e1) (w2 - A e2)‖ <= (2 * L_F / (N : ℝ)) * (c_ori / (50 * (L_F + 1) * (N : ℝ))) :=
     le_trans (hnorm_cross _ _) (mul_le_mul hAe1_le (le_trans herr2 herr_lt) (norm_nonneg _) (by positivity))
   have h3 : ‖cross3 (w1 - A e1) (w2 - A e2)‖ <= (c_ori / (50 * (L_F + 1) * (N : ℝ))) ^ 2 := by
     rw [sq]; exact le_trans (hnorm_cross _ _) (mul_le_mul (le_trans herr1 herr_lt) (le_trans herr2 herr_lt) (norm_nonneg _) (by positivity))
   have h12 : (c_ori / (50 * (L_F + 1) * (N : ℝ))) * (2 * L_F / (N : ℝ)) <= c_ori / (25 * (N : ℝ) ^ 2) := by
     have heq : (c_ori / (50 * (L_F + 1) * (N : ℝ))) * (2 * L_F / (N : ℝ)) =
         (c_ori / (25 * (N : ℝ) ^ 2)) * (L_F / (L_F + 1)) := by
       field_simp [ne_of_gt hNr, show L_F + 1 ≠ 0 by linarith only [hLF_pos]]; ring
     rw [heq]
     have hle1 : L_F / (L_F + 1) <= 1 := (div_le_one (by linarith only [hLF_pos])).mpr (by linarith only [hLF_pos])
     nlinarith only [hle1, show 0 < c_ori / (25 * (N : ℝ) ^ 2) by positivity]
   have h3' : (c_ori / (50 * (L_F + 1) * (N : ℝ))) ^ 2 <= c_ori / (25 * (N : ℝ) ^ 2) := by
     have heq : (c_ori / (50 * (L_F + 1) * (N : ℝ))) ^ 2 =
         (c_ori / (25 * (N : ℝ) ^ 2)) * (c_ori / (100 * (L_F + 1) ^ 2)) := by
       field_simp [ne_of_gt hNr, show L_F + 1 ≠ 0 by linarith only [hLF_pos]]; ring
     rw [heq]
     have hle1 : c_ori / (100 * (L_F + 1) ^ 2) <= 1 :=
       (div_le_one (by positivity)).mpr (by nlinarith only [hcori_le_LF2, hLF_pos])
     nlinarith only [hle1, show 0 < c_ori / (25 * (N : ℝ) ^ 2) by positivity]
   have hsum3 : c_ori / (25 * (N : ℝ) ^ 2) + c_ori / (25 * (N : ℝ) ^ 2) + c_ori / (25 * (N : ℝ) ^ 2) ≤
       c_ori / (4 * (N : ℝ) ^ 2) := by
     have he : c_ori / (25 * (N : ℝ) ^ 2) + c_ori / (25 * (N : ℝ) ^ 2) + c_ori / (25 * (N : ℝ) ^ 2) =
         3 * (c_ori / (25 * (N : ℝ) ^ 2)) := by ring
     rw [he, show 3 * (c_ori / (25 * (N : ℝ) ^ 2)) = (3 * c_ori) / (25 * (N : ℝ) ^ 2) by ring,
       div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith only [hcori_pos, sq_pos_of_pos hNr]
   have h2' : ‖cross3 (A e1) (w2 - A e2)‖ <= c_ori / (25 * (N : ℝ) ^ 2) := by
     have hcomm : (2 * L_F / (N : ℝ)) * (c_ori / (50 * (L_F + 1) * (N : ℝ))) =
         (c_ori / (50 * (L_F + 1) * (N : ℝ))) * (2 * L_F / (N : ℝ)) := by ring
     linarith only [h2, h12, hcomm]
   exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
     (by linarith only [h1, h12, h2', h3, h3', hsum3]))
 have hcr_norm : ‖cross3 w1 w2‖ <= 8 * (L_F + 1) ^ 2 / (N : ℝ) ^ 2 := by
   have hA_norm : ‖cross3 (A e1) (A e2)‖ <= 4 * L_F ^ 2 / (N : ℝ) ^ 2 := by
     have := hnorm_cross (A e1) (A e2)
     have hmul : (2 * L_F / (N : ℝ)) * (2 * L_F / (N : ℝ)) = 4 * L_F ^ 2 / (N : ℝ) ^ 2 := by ring
     calc ‖cross3 (A e1) (A e2)‖ <= ‖A e1‖ * ‖A e2‖ := this
       _ <= (2 * L_F / (N : ℝ)) * (2 * L_F / (N : ℝ)) := mul_le_mul hAe1_le hAe2_le (norm_nonneg _) (by positivity)
       _ = 4 * L_F ^ 2 / (N : ℝ) ^ 2 := hmul
   have htr : ‖cross3 w1 w2‖ <= ‖cross3 (A e1) (A e2)‖ + ‖cross3 w1 w2 - cross3 (A e1) (A e2)‖ := by
     have := norm_add_le (cross3 (A e1) (A e2)) (cross3 w1 w2 - cross3 (A e1) (A e2)); simpa using this
   have hc4 : c_ori / (4 * (N : ℝ) ^ 2) <= (L_F + 1) ^ 2 / (N : ℝ) ^ 2 := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hcori_le_LF2, sq_pos_of_pos hNr]
   have h4L : 4 * L_F ^ 2 / (N : ℝ) ^ 2 <= 4 * (L_F + 1) ^ 2 / (N : ℝ) ^ 2 := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [sq_pos_of_pos hNr, hLF_pos]
   have h58 : 4 * (L_F + 1) ^ 2 / (N : ℝ) ^ 2 + (L_F + 1) ^ 2 / (N : ℝ) ^ 2 <= 8 * (L_F + 1) ^ 2 / (N : ℝ) ^ 2 := by
     have hpos : 0 <= (L_F + 1) ^ 2 / (N : ℝ) ^ 2 := by positivity
     have h5 : 4 * (L_F + 1) ^ 2 / (N : ℝ) ^ 2 + (L_F + 1) ^ 2 / (N : ℝ) ^ 2 = 5 * ((L_F + 1) ^ 2 / (N : ℝ) ^ 2) := by ring
     have h8 : 8 * (L_F + 1) ^ 2 / (N : ℝ) ^ 2 = 8 * ((L_F + 1) ^ 2 / (N : ℝ) ^ 2) := by ring
     linarith only [hpos, h5, h8]
   linarith only [htr, hA_norm, herr_cr, hc4, h4L, h58]
 have hsplit : inner ℝ (cross3 w1 w2) (n (t.vert i)) =
     inner ℝ (cross3 (A e1) (A e2)) (n (t.vert 0)) +
     inner ℝ (cross3 w1 w2 - cross3 (A e1) (A e2)) (n (t.vert 0)) +
     inner ℝ (cross3 w1 w2) (n (t.vert i) - n (t.vert 0)) := by
   rw [inner_sub_left, inner_sub_right]; ring
 rw [hsplit]
 have hd1 : |inner ℝ (cross3 w1 w2 - cross3 (A e1) (A e2)) (n (t.vert 0))| <= c_ori / (4 * (N : ℝ) ^ 2) := by
   have h1 := abs_real_inner_le_norm (cross3 w1 w2 - cross3 (A e1) (A e2)) (n (t.vert 0))
   have hnu : ‖n (t.vert 0)‖ = 1 := by rw [hn_def]; exact D.N_unit _ (OctV.toS2_mem hNpos _)
   rw [hnu, mul_one] at h1; exact le_trans h1 herr_cr
 have hd2 : |inner ℝ (cross3 w1 w2) (n (t.vert i) - n (t.vert 0))| <= c_ori / (2 * (N : ℝ) ^ 2) := by
   have h1 := abs_real_inner_le_norm (cross3 w1 w2) (n (t.vert i) - n (t.vert 0))
   have h2 : ‖n (t.vert i) - n (t.vert 0)‖ <= c_ori / (16 * (L_F + 1) ^ 2) :=
     le_trans (le_of_lt (hN_tri_close t i 0)) hηN_ori
   have h3 := mul_le_mul hcr_norm h2 (norm_nonneg _) (by positivity)
   have h4 : (8 * (L_F + 1) ^ 2 / (N : ℝ) ^ 2) * (c_ori / (16 * (L_F + 1) ^ 2)) = c_ori / (2 * (N : ℝ) ^ 2) := by
     field_simp [ne_of_gt hNr, show L_F + 1 ≠ 0 by linarith]; ring
   linarith
 have hpos_rhs : 0 < c_ori / (4 * (N : ℝ) ^ 2) := by positivity
 have hsum : c_ori / (4 * (N : ℝ) ^ 2) + c_ori / (2 * (N : ℝ) ^ 2) + c_ori / (4 * (N : ℝ) ^ 2) = c_ori / (N : ℝ) ^ 2 := by ring
 linarith [abs_le.mp hd1, abs_le.mp hd2]
set_option maxHeartbeats 600000 in
lemma LiftedCtx.pl_cone_lower {D : LiftedData} (C : LiftedCtx D)
   (V A1 A2 B1 B2 : OctV C.N) (l1 l2 m1 m2 : ℝ)
   (hA1 : ‖A1.toE3 - V.toE3‖ <= 2 / (C.N : ℝ)) (hA2 : ‖A2.toE3 - V.toE3‖ <= 2 / (C.N : ℝ))
   (hB1 : ‖B1.toE3 - V.toE3‖ <= 2 / (C.N : ℝ)) (hB2 : ‖B2.toE3 - V.toE3‖ <= 2 / (C.N : ℝ))
   (hl1 : 0 <= l1) (hl2 : 0 <= l2) (hm1 : 0 <= m1) (hm2 : 0 <= m2)
   (hW_ge : (1 : ℝ) / 12 * (l1 + l2 + m1 + m2) / (C.N : ℝ) ≤
     ‖(l1 • (A1.toE3 - V.toE3) + l2 • (A2.toE3 - V.toE3)) -
      (m1 • (B1.toE3 - V.toE3) + m2 • (B2.toE3 - V.toE3))‖)
   (hP_l1 : ∀ (sc : ℝ), 0 < sc -> l1 + l2 <= sc -> m1 + m2 <= sc →
     |(V.toE3 + (l1 / sc) • (A1.toE3 - V.toE3) + (l2 / sc) • (A2.toE3 - V.toE3)) 0| +
     |(V.toE3 + (l1 / sc) • (A1.toE3 - V.toE3) + (l2 / sc) • (A2.toE3 - V.toE3)) 1| +
     |(V.toE3 + (l1 / sc) • (A1.toE3 - V.toE3) + (l2 / sc) • (A2.toE3 - V.toE3)) 2| = 1)
   (hQ_l1 : ∀ (sc : ℝ), 0 < sc -> l1 + l2 <= sc -> m1 + m2 <= sc →
     |(V.toE3 + (m1 / sc) • (B1.toE3 - V.toE3) + (m2 / sc) • (B2.toE3 - V.toE3)) 0| +
     |(V.toE3 + (m1 / sc) • (B1.toE3 - V.toE3) + (m2 / sc) • (B2.toE3 - V.toE3)) 1| +
     |(V.toE3 + (m1 / sc) • (B1.toE3 - V.toE3) + (m2 / sc) • (B2.toE3 - V.toE3)) 2| = 1) :
   C.c_imm / (48 * (C.N : ℝ)) * (l1 + l2 + m1 + m2) ≤
     ‖(l1 • (C.p A1 - C.p V) + l2 • (C.p A2 - C.p V)) - (m1 • (C.p B1 - C.p V) + m2 • (C.p B2 - C.p V))‖ := by
 rcases C with ⟨M2, L_F, L_H, c_imm, c_ori, δ0, c_sep, η_N, N, ε, p, n, h,
   hM2_pos, hLF_pos, hLH_pos, hcimm_pos, hcori_pos, hδ0_pos, hcsep_pos, hηN_pos,
   hN3, hNpos, hNr, hε_pos, hLF_bd, hF_lip, hH_lip, hF_fd_lip, hF_taylor, hcimm_bd,
   hF_fd_scale, hF_fd_rad, hcori_bd, hδ0_12, hδ0_M2, hcsep_bd, hηN_half, hηN_ori,
   hN_100, hN_M2, hN_ori, hN_LF, hN_LH, hN_δ0, hε_imm, hε_ori, hε_sep,
   hp_even, hp_close, hn_def, hh_def, hgp_ne, hgp_ncol, hgp_ncop,
   htri_edge_le, h2N_lt, hN_tri_close⟩
 dsimp only at V A1 A2 B1 B2 hA1 hA2 hB1 hB2 hW_ge hP_l1 hQ_l1 ⊢
 set W := (l1 • (A1.toE3 - V.toE3) + l2 • (A2.toE3 - V.toE3)) -
          (m1 • (B1.toE3 - V.toE3) + m2 • (B2.toE3 - V.toE3))
 set S := l1 + l2 + m1 + m2
 by_cases hS0 : S = 0
 · rw [hS0, mul_zero]; exact norm_nonneg _
 have hSpos : 0 < S := lt_of_le_of_ne (by dsimp [S]; linarith) (Ne.symm hS0)
 set sc := max (l1 + l2) (m1 + m2)
 have hsc_pos : 0 < sc := by
   have := le_max_left (l1 + l2) (m1 + m2); have := le_max_right (l1 + l2) (m1 + m2); linarith
 set P0 := V.toE3 + (l1 / sc) • (A1.toE3 - V.toE3) + (l2 / sc) • (A2.toE3 - V.toE3)
 set Q0 := V.toE3 + (m1 / sc) • (B1.toE3 - V.toE3) + (m2 / sc) • (B2.toE3 - V.toE3)
 have hPQ_eq : W = sc • (P0 - Q0) := by
   apply e3_ext <;> simp only [W, P0, Q0, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
     field_simp [ne_of_gt hsc_pos] <;> ring
 have hPQ_close : ‖Q0 - P0‖ <= 1 / 4 := by
   have hP_V : ‖P0 - V.toE3‖ <= 2 / (N : ℝ) := by
     have : P0 - V.toE3 = (l1 / sc) • (A1.toE3 - V.toE3) + (l2 / sc) • (A2.toE3 - V.toE3) := by dsimp [P0]; abel
     rw [this]
     have h1 : ‖(l1 / sc) • (A1.toE3 - V.toE3)‖ <= (l1 / sc) * (2 / (N : ℝ)) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl1 (le_of_lt hsc_pos))]
       exact mul_le_mul_of_nonneg_left hA1 (div_nonneg hl1 (le_of_lt hsc_pos))
     have h2 : ‖(l2 / sc) • (A2.toE3 - V.toE3)‖ <= (l2 / sc) * (2 / (N : ℝ)) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl2 (le_of_lt hsc_pos))]
       exact mul_le_mul_of_nonneg_left hA2 (div_nonneg hl2 (le_of_lt hsc_pos))
     have hsum : l1 / sc + l2 / sc <= 1 := by rw [<- add_div]; exact (div_le_one hsc_pos).mpr (le_max_left _ _)
     exact le_trans (norm_add_le _ _) (by nlinarith [show (0 : ℝ) < 2 / (N : ℝ) by positivity])
   have hQ_V : ‖Q0 - V.toE3‖ <= 2 / (N : ℝ) := by
     have : Q0 - V.toE3 = (m1 / sc) • (B1.toE3 - V.toE3) + (m2 / sc) • (B2.toE3 - V.toE3) := by dsimp [Q0]; abel
     rw [this]
     have h1 : ‖(m1 / sc) • (B1.toE3 - V.toE3)‖ <= (m1 / sc) * (2 / (N : ℝ)) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm1 (le_of_lt hsc_pos))]
       exact mul_le_mul_of_nonneg_left hB1 (div_nonneg hm1 (le_of_lt hsc_pos))
     have h2 : ‖(m2 / sc) • (B2.toE3 - V.toE3)‖ <= (m2 / sc) * (2 / (N : ℝ)) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm2 (le_of_lt hsc_pos))]
       exact mul_le_mul_of_nonneg_left hB2 (div_nonneg hm2 (le_of_lt hsc_pos))
     have hsum : m1 / sc + m2 / sc <= 1 := by rw [<- add_div]; exact (div_le_one hsc_pos).mpr (le_max_right _ _)
     exact le_trans (norm_add_le _ _) (by nlinarith [show (0 : ℝ) < 2 / (N : ℝ) by positivity])
   have htr : ‖Q0 - P0‖ <= ‖Q0 - V.toE3‖ + ‖P0 - V.toE3‖ := by
     have := norm_sub_le (Q0 - V.toE3) (P0 - V.toE3); simpa using this
   have h2N_8 : (2 : ℝ) / (N : ℝ) <= 1 / 8 := by
     rw [div_le_div_iff₀ hNr (by norm_num)]; linarith [hN_100]
   linarith
 have hP0_l1 := hP_l1 sc hsc_pos (le_max_left _ _) (le_max_right _ _)
 have hQ0_l1 := hQ_l1 sc hsc_pos (le_max_left _ _) (le_max_right _ _)
 have hperp := l1_perp_bound hP0_l1 hQ0_l1 hPQ_close
 have hP0_bd : (1 : ℝ) / 2 <= ‖P0‖ /\ ‖P0‖ <= 1 := by
   have hsq := norm_sq_e3 P0
   have h1 : (1 : ℝ) / 3 <= ‖P0‖ ^ 2 := by
     nlinarith only [hsq, hP0_l1, sq_nonneg (|P0 0| - |P0 1|), sq_nonneg (|P0 1| - |P0 2|), sq_nonneg (|P0 2| - |P0 0|),
       sq_abs (P0 0), sq_abs (P0 1), sq_abs (P0 2)]
   have h2 : ‖P0‖ ^ 2 <= 1 := by
     nlinarith only [hsq, hP0_l1, abs_nonneg (P0 0), abs_nonneg (P0 1), abs_nonneg (P0 2),
       sq_abs (P0 0), sq_abs (P0 1), sq_abs (P0 2)]
   exact ⟨by nlinarith only [h1, norm_nonneg P0], by nlinarith only [h2, norm_nonneg P0]⟩
 set uP := ‖P0‖⁻¹ • P0
 have huP_S2 : uP ∈ S2 := by
   rw [Metric.mem_sphere, dist_zero_right]; dsimp [uP]
   rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith only [hP0_bd.1])]
 have hfd_P0 : c_imm / 2 * ‖Q0 - P0‖ <= ‖fderiv ℝ D.F P0 (Q0 - P0)‖ := by
   have hsc_fd : fderiv ℝ D.F P0 = ‖P0‖⁻¹ • fderiv ℝ D.F uP := by
     have hP0_eq : P0 = ‖P0‖ • uP := by
       dsimp [uP]; rw [smul_smul, mul_inv_cancel₀ (by linarith only [hP0_bd.1]), one_smul]
     have huP_ne : uP ≠ 0 := fun h => by rw [h, mem_S2_iff] at huP_S2; norm_num at huP_S2
     have hsc := hF_fd_scale ‖P0‖ (by linarith only [hP0_bd.1]) uP huP_ne
     rwa [<- hP0_eq] at hsc
   have hrad := hF_fd_rad uP huP_S2
   set wp := (Q0 - P0) - (inner ℝ uP (Q0 - P0)) • uP
   have hwp_orth : inner ℝ uP wp = 0 := by
     dsimp [wp]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
       (by have := Metric.mem_sphere.mp huP_S2; rwa [dist_zero_right] at this : ‖uP‖ = 1)]; ring
   have hfd_eq : fderiv ℝ D.F uP (Q0 - P0) = fderiv ℝ D.F uP wp := by
     have : Q0 - P0 = wp + (inner ℝ uP (Q0 - P0)) • uP := by dsimp [wp]; abel
     conv_lhs => rw [this]
     rw [map_add, map_smul, hrad, smul_zero, add_zero]
   rw [hsc_fd, ContinuousLinearMap.smul_apply, norm_smul, norm_inv, norm_norm, hfd_eq]
   have h1 := hcimm_bd uP huP_S2 wp hwp_orth
   have h2 : 1 <= ‖P0‖⁻¹ := (one_le_inv₀ (by linarith only [hP0_bd.1])).mpr hP0_bd.2
   have h1' : c_imm / 2 * ‖Q0 - P0‖ <= ‖fderiv ℝ D.F uP wp‖ := by nlinarith only [h1, hperp, hcimm_pos]
   nlinarith only [h1', h2, norm_nonneg (fderiv ℝ D.F uP wp)]
 have hV_bd := OctV.norm_toE3_bounds hNpos V
 have hP0_V : ‖P0 - V.toE3‖ <= 2 / (N : ℝ) := by
   have : P0 - V.toE3 = (l1 / sc) • (A1.toE3 - V.toE3) + (l2 / sc) • (A2.toE3 - V.toE3) := by dsimp [P0]; abel
   rw [this]
   have h1 : ‖(l1 / sc) • (A1.toE3 - V.toE3)‖ <= (l1 / sc) * (2 / (N : ℝ)) := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl1 (le_of_lt hsc_pos))]
     exact mul_le_mul_of_nonneg_left hA1 (div_nonneg hl1 (le_of_lt hsc_pos))
   have h2 : ‖(l2 / sc) • (A2.toE3 - V.toE3)‖ <= (l2 / sc) * (2 / (N : ℝ)) := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl2 (le_of_lt hsc_pos))]
     exact mul_le_mul_of_nonneg_left hA2 (div_nonneg hl2 (le_of_lt hsc_pos))
   have hsum : l1 / sc + l2 / sc <= 1 := by rw [<- add_div]; exact (div_le_one hsc_pos).mpr (le_max_left _ _)
   exact le_trans (norm_add_le _ _) (by nlinarith only [h1, h2, hsum, show (0 : ℝ) < 2 / (N : ℝ) by positivity])
 have hfd_V_ge : c_imm / 3 * ‖W‖ <= ‖fderiv ℝ D.F V.toE3 W‖ := by
   have hP0W : c_imm / 2 * ‖W‖ <= ‖fderiv ℝ D.F P0 W‖ := by
     have hW_neg : W = (-sc) • (Q0 - P0) := by rw [hPQ_eq, neg_smul, <- smul_neg, neg_sub]
     rw [hW_neg, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hsc_pos]
     nlinarith only [hfd_P0, hsc_pos]
   have hdiff := ContinuousLinearMap.le_opNorm (fderiv ℝ D.F P0 - fderiv ℝ D.F V.toE3) W
   have hlip := hF_fd_lip V.toE3 P0 hV_bd.1 hV_bd.2 (le_trans hP0_V h2N_lt)
   have h2MN : M2 * (2 / (N : ℝ)) <= c_imm / 6 := by
     have hNM := (div_lt_iff₀ hcimm_pos).mp hN_M2
     rw [mul_div_assoc', div_le_div_iff₀ hNr (by norm_num)]; linarith only [hNM, hM2_pos]
   have htr : ‖fderiv ℝ D.F P0 W‖ <= ‖fderiv ℝ D.F V.toE3 W‖ + ‖(fderiv ℝ D.F P0 - fderiv ℝ D.F V.toE3) W‖ := by
     have heqW : fderiv ℝ D.F P0 W = fderiv ℝ D.F V.toE3 W + (fderiv ℝ D.F P0 - fderiv ℝ D.F V.toE3) W := by simp
     rw [heqW]; exact norm_add_le _ _
   have hbound : ‖(fderiv ℝ D.F P0 - fderiv ℝ D.F V.toE3) W‖ <= c_imm / 6 * ‖W‖ :=
     le_trans hdiff (mul_le_mul_of_nonneg_right (le_trans hlip (by nlinarith only [hP0_V, h2MN, hM2_pos])) (norm_nonneg _))
   linarith only [hP0W, htr, hbound]
 have herr_each : ∀ X : OctV N, ‖X.toE3 - V.toE3‖ <= 2 / (N : ℝ) →
     ‖(p X - p V) - fderiv ℝ D.F V.toE3 (X.toE3 - V.toE3)‖ <= 4 * M2 / (N : ℝ) ^ 2 + 2 * ε := by
   intro X hX
   have hde : (p X - p V) - fderiv ℝ D.F V.toE3 (X.toE3 - V.toE3) =
       (p X - D.F X.toE3) - (p V - D.F V.toE3) + (D.F X.toE3 - D.F V.toE3 - fderiv ℝ D.F V.toE3 (X.toE3 - V.toE3)) := by abel
   rw [hde]
   have ht := hF_taylor V.toE3 X.toE3 hV_bd.1 hV_bd.2 (le_trans hX h2N_lt)
   have ht' : M2 * ‖X.toE3 - V.toE3‖ ^ 2 <= 4 * M2 / (N : ℝ) ^ 2 := by
     have hsq : ‖X.toE3 - V.toE3‖ ^ 2 <= 4 / (N : ℝ) ^ 2 := by
       have h2 : (2 / (N : ℝ)) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
       nlinarith only [hX, norm_nonneg (X.toE3 - V.toE3), h2]
     calc M2 * ‖X.toE3 - V.toE3‖ ^ 2 <= M2 * (4 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hM2_pos)
       _ = 4 * M2 / (N : ℝ) ^ 2 := by ring
   exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_sub_le _ _) ht)
     (by linarith only [ht', hp_close X, hp_close V]))
 set LHS := (l1 • (p A1 - p V) + l2 • (p A2 - p V)) - (m1 • (p B1 - p V) + m2 • (p B2 - p V))
 have hdiff_pl : ‖LHS - fderiv ℝ D.F V.toE3 W‖ <= (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) * S := by
   have hde : LHS - fderiv ℝ D.F V.toE3 W =
       (l1 • ((p A1 - p V) - fderiv ℝ D.F V.toE3 (A1.toE3 - V.toE3)) +
        l2 • ((p A2 - p V) - fderiv ℝ D.F V.toE3 (A2.toE3 - V.toE3))) -
       (m1 • ((p B1 - p V) - fderiv ℝ D.F V.toE3 (B1.toE3 - V.toE3)) +
        m2 • ((p B2 - p V) - fderiv ℝ D.F V.toE3 (B2.toE3 - V.toE3))) := by
     dsimp [LHS, W]; simp only [map_sub, map_add, map_smul, smul_sub]; abel
   rw [hde]
   have e1 : ‖l1 • ((p A1 - p V) - fderiv ℝ D.F V.toE3 (A1.toE3 - V.toE3))‖ <= l1 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl1]; exact mul_le_mul_of_nonneg_left (herr_each A1 hA1) hl1
   have e2 : ‖l2 • ((p A2 - p V) - fderiv ℝ D.F V.toE3 (A2.toE3 - V.toE3))‖ <= l2 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hl2]; exact mul_le_mul_of_nonneg_left (herr_each A2 hA2) hl2
   have e3 : ‖m1 • ((p B1 - p V) - fderiv ℝ D.F V.toE3 (B1.toE3 - V.toE3))‖ <= m1 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm1]; exact mul_le_mul_of_nonneg_left (herr_each B1 hB1) hm1
   have e4 : ‖m2 • ((p B2 - p V) - fderiv ℝ D.F V.toE3 (B2.toE3 - V.toE3))‖ <= m2 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm2]; exact mul_le_mul_of_nonneg_left (herr_each B2 hB2) hm2
   have hsumS : l1 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) + l2 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) +
       (m1 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) + m2 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε)) =
       (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) * S := by dsimp [S]; ring
   exact le_trans (norm_sub_le _ _) (le_trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
     (by linarith only [e1, e2, e3, e4, hsumS]))
 have herr_sm : 4 * M2 / (N : ℝ) ^ 2 + 2 * ε <= c_imm / (144 * (N : ℝ)) := by
   have h1 : 4 * M2 / (N : ℝ) ^ 2 <= c_imm / (500 * (N : ℝ)) := by
     have hNM := (div_lt_iff₀ hcimm_pos).mp hN_M2
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith only [hNM, hNr]
   have h2 : 2 * ε <= c_imm / (1000 * (N : ℝ)) := by
     have hε1 : ε <= c_imm / (2000 * (N : ℝ)) := hε_imm
     have heq : 2 * (c_imm / (2000 * (N : ℝ))) = c_imm / (1000 * (N : ℝ)) := by ring
     linarith only [hε1, heq]
   have h3 : c_imm / (500 * (N : ℝ)) + c_imm / (1000 * (N : ℝ)) <= c_imm / (144 * (N : ℝ)) := by
     have heq : c_imm / (500 * (N : ℝ)) + c_imm / (1000 * (N : ℝ)) = 3 * (c_imm / (1000 * (N : ℝ))) := by ring
     rw [heq, show 3 * (c_imm / (1000 * (N : ℝ))) = (3 * c_imm) / (1000 * (N : ℝ)) by ring,
       div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith only [hcimm_pos, hNr]
   linarith only [h1, h2, h3]
 have hmain_ge : c_imm / (36 * (N : ℝ)) * S <= ‖fderiv ℝ D.F V.toE3 W‖ := by
   have h1 : c_imm / 3 * ((1 : ℝ) / 12 * S / (N : ℝ)) = c_imm / (36 * (N : ℝ)) * S := by ring
   have h2 : c_imm / 3 * ((1 : ℝ) / 12 * S / (N : ℝ)) <= c_imm / 3 * ‖W‖ :=
     mul_le_mul_of_nonneg_left hW_ge (by positivity)
   linarith only [h1, h2, hfd_V_ge]
 have htr := norm_sub_le LHS (LHS - fderiv ℝ D.F V.toE3 W)
 rw [sub_sub_cancel] at htr
 have hgap : c_imm / (48 * (N : ℝ)) * S + c_imm / (144 * (N : ℝ)) * S = c_imm / (36 * (N : ℝ)) * S := by ring
 have herr_mul : (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) * S <= c_imm / (144 * (N : ℝ)) * S :=
   mul_le_mul_of_nonneg_right herr_sm (le_of_lt hSpos)
 linarith only [htr, hgap, herr_mul, hdiff_pl, hmain_ge]
lemma octT_tri_l1 {N : ℕ} (hNpos : 0 < N) (t : OctT N) (i0 i1 i2 : Fin 3) (c1 c2 : ℝ)
   (hi1 : i1 ≠ i0) (hi2 : i2 ≠ i0) (hi12 : i1 ≠ i2) (hc1 : 0 <= c1) (hc2 : 0 <= c2) (hcs : c1 + c2 <= 1) :
   let P := (t.vert i0).toE3 + c1 • ((t.vert i1).toE3 - (t.vert i0).toE3) + c2 • ((t.vert i2).toE3 - (t.vert i0).toE3)
   |P 0| + |P 1| + |P 2| = 1 := by
 have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
 intro P
 have hperm : ∃ x0 x1 x2 : ℝ, 0 <= x0 /\ 0 <= x1 /\ 0 <= x2 /\ x0 + x1 + x2 = 1 ∧
     ((1 - c1 - c2) • (t.vert i0).toIntE3 + c1 • (t.vert i1).toIntE3 + c2 • (t.vert i2).toIntE3) = t.baryInt x0 x1 x2 := by
   have hc0 : 0 <= 1 - c1 - c2 := by linarith
   fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
   all_goals try exact (hi1 rfl).elim
   all_goals try exact (hi2 rfl).elim
   all_goals try exact (hi12 rfl).elim
   · exact ⟨1 - c1 - c2, c1, c2, hc0, hc1, hc2, by ring, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨1 - c1 - c2, c2, c1, hc0, hc2, hc1, by ring, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c1, 1 - c1 - c2, c2, hc1, hc0, hc2, by ring, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c2, 1 - c1 - c2, c1, hc2, hc0, hc1, by ring, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c1, c2, 1 - c1 - c2, hc1, hc2, hc0, by ring, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
   · exact ⟨c2, c1, 1 - c1 - c2, hc2, hc1, hc0, by ring, by apply e3_ext <;> simp [OctT.baryInt] <;> ring⟩
 obtain ⟨x0, x1, x2, hx0, hx1, hx2, hxsum, hP_int⟩ := hperm
 have hP_sc : P = ((N : ℝ)⁻¹) • t.baryInt x0 x1 x2 := by
   rw [<- hP_int]
   apply e3_ext <;> simp only [P, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.sub_apply,
     PiLp.smul_apply, smul_eq_mul] <;> ring
 have hl1_int := (OctT.baryInt_in_box t hx0 hx1 hx2 hxsum).2.2.2
 rw [hP_sc]
 simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
 calc (N : ℝ)⁻¹ * |t.baryInt x0 x1 x2 0| + (N : ℝ)⁻¹ * |t.baryInt x0 x1 x2 1| + (N : ℝ)⁻¹ * |t.baryInt x0 x1 x2 2|
     = (N : ℝ)⁻¹ * (|t.baryInt x0 x1 x2 0| + |t.baryInt x0 x1 x2 1| + |t.baryInt x0 x1 x2 2|) := by ring
   _ = (N : ℝ)⁻¹ * (N : ℝ) := by rw [hl1_int]
   _ = 1 := inv_mul_cancel₀ (ne_of_gt hNr)
lemma fin3_compl (i0 : Fin 3) : ∃ i1 i2 : Fin 3, i1 ≠ i0 /\ i2 ≠ i0 /\ i1 ≠ i2 := by
 fin_cases i0
 · exact ⟨1, 2, by decide, by decide, by decide⟩
 · exact ⟨0, 2, by decide, by decide, by decide⟩
 · exact ⟨0, 1, by decide, by decide, by decide⟩
lemma tri_bary_center (v0 v1 v2 : E3) (a0 a1 a2 : ℝ) (hsum : a0 + a1 + a2 = 1)
   (i0 i1 i2 : Fin 3) (hi1 : i1 ≠ i0) (hi2 : i2 ≠ i0) (hi12 : i1 ≠ i2) :
   let f : Fin 3 -> E3 := fun k => match k with | 0 => v0 | 1 => v1 | 2 => v2
   let c : Fin 3 -> ℝ := fun k => match k with | 0 => a0 | 1 => a1 | 2 => a2
   a0 • v0 + a1 • v1 + a2 • v2 = f i0 + c i1 • (f i1 - f i0) + c i2 • (f i2 - f i0) := by
 intro f c
 have h0 : a0 = 1 - a1 - a2 := by linarith
 fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
   first | exact (hi1 rfl).elim | exact (hi2 rfl).elim | exact (hi12 rfl).elim |
   (apply e3_ext <;> simp only [f, c, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0] <;> ring)
lemma LiftedCtx.vshare_disj {D : LiftedData} (C : LiftedCtx D) (s t : OctT C.N) (i0 j0 : Fin 3)
   (hshared : s.vert i0 = t.vert j0)
   (honly : ∀ i j : Fin 3, s.vert i = t.vert j -> s.vert i = s.vert i0)
   (a0 a1 a2 b0 b1 b2 : ℝ)
   (ha0 : 0 <= a0) (ha1 : 0 <= a1) (ha2 : 0 <= a2) (hasum : a0 + a1 + a2 = 1)
   (hb0 : 0 <= b0) (hb1 : 0 <= b1) (hb2 : 0 <= b2) (hbsum : b0 + b1 + b2 = 1)
   (heq : a0 • C.p (s.vert 0) + a1 • C.p (s.vert 1) + a2 • C.p (s.vert 2) =
          b0 • C.p (t.vert 0) + b1 • C.p (t.vert 1) + b2 • C.p (t.vert 2)) :
   (match i0 with | 0 => a0 | 1 => a1 | 2 => a2) = 1 ∧
   (match j0 with | 0 => b0 | 1 => b1 | 2 => b2) = 1 := by
 have hpl_cone_lower := C.pl_cone_lower
 rcases C with ⟨M2, L_F, L_H, c_imm, c_ori, δ0, c_sep, η_N, N, ε, p, n, h,
   hM2_pos, hLF_pos, hLH_pos, hcimm_pos, hcori_pos, hδ0_pos, hcsep_pos, hηN_pos,
   hN3, hNpos, hNr, hε_pos, hLF_bd, hF_lip, hH_lip, hF_fd_lip, hF_taylor, hcimm_bd,
   hF_fd_scale, hF_fd_rad, hcori_bd, hδ0_12, hδ0_M2, hcsep_bd, hηN_half, hηN_ori,
   hN_100, hN_M2, hN_ori, hN_LF, hN_LH, hN_δ0, hε_imm, hε_ori, hε_sep,
   hp_even, hp_close, hn_def, hh_def, hgp_ne, hgp_ncol, hgp_ncop,
   htri_edge_le, h2N_lt, hN_tri_close⟩
 dsimp only at s t hshared honly heq hpl_cone_lower ⊢
 have htri_l1 := octT_tri_l1 hNpos
 obtain ⟨i1, i2, hi1, hi2, hi12⟩ := fin3_compl i0
 obtain ⟨j1, j2, hj1, hj2, hj12⟩ := fin3_compl j0
 let ca : Fin 3 -> ℝ := fun k => match k with | 0 => a0 | 1 => a1 | 2 => a2
 let cb : Fin 3 -> ℝ := fun k => match k with | 0 => b0 | 1 => b1 | 2 => b2
 have hca_nn : ∀ k, 0 <= ca k := fun k => by fin_cases k <;> assumption
 have hcb_nn : ∀ k, 0 <= cb k := fun k => by fin_cases k <;> assumption
 have hca_sum : ca i0 + ca i1 + ca i2 = 1 := by
   fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
     first | exact (hi1 rfl).elim | exact (hi2 rfl).elim | exact (hi12 rfl).elim | (dsimp [ca]; linarith)
 have hcb_sum : cb j0 + cb j1 + cb j2 = 1 := by
   fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
     first | exact (hj1 rfl).elim | exact (hj2 rfl).elim | exact (hj12 rfl).elim | (dsimp [cb]; linarith)
 have hdiff0 : (ca i1 • (p (s.vert i1) - p (s.vert i0)) + ca i2 • (p (s.vert i2) - p (s.vert i0))) -
     (cb j1 • (p (t.vert j1) - p (s.vert i0)) + cb j2 • (p (t.vert j2) - p (s.vert i0))) = 0 := by
   have hmatch_s : ∀ k : Fin 3, (match k with | 0 => p (s.vert 0) | 1 => p (s.vert 1) | 2 => p (s.vert 2)) = p (s.vert k) := by
     intro k; fin_cases k <;> rfl
   have hmatch_t : ∀ k : Fin 3, (match k with | 0 => p (t.vert 0) | 1 => p (t.vert 1) | 2 => p (t.vert 2)) = p (t.vert k) := by
     intro k; fin_cases k <;> rfl
   have hs_eq : a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2) =
       p (s.vert i0) + ca i1 • (p (s.vert i1) - p (s.vert i0)) + ca i2 • (p (s.vert i2) - p (s.vert i0)) := by
     have h1 := tri_bary_center (p (s.vert 0)) (p (s.vert 1)) (p (s.vert 2)) a0 a1 a2 hasum i0 i1 i2 hi1 hi2 hi12
     simpa only [hmatch_s] using h1
   have ht_eq : b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2) =
       p (t.vert j0) + cb j1 • (p (t.vert j1) - p (t.vert j0)) + cb j2 • (p (t.vert j2) - p (t.vert j0)) := by
     have h1 := tri_bary_center (p (t.vert 0)) (p (t.vert 1)) (p (t.vert 2)) b0 b1 b2 hbsum j0 j1 j2 hj1 hj2 hj12
     simpa only [hmatch_t] using h1
   rw [hs_eq, ht_eq, <- hshared] at heq
   have h1 : ca i1 • (p (s.vert i1) - p (s.vert i0)) + ca i2 • (p (s.vert i2) - p (s.vert i0)) =
       cb j1 • (p (t.vert j1) - p (s.vert i0)) + cb j2 • (p (t.vert j2) - p (s.vert i0)) := by
     have := congrArg (fun z => z - p (s.vert i0)) heq
     simpa [add_assoc] using this
   exact sub_eq_zero.mpr h1
 have hcone_int := OctT.vertex_sharing_cone_bound s t i0 i1 i2 j0 j1 j2 hi1 hi2 hi12 hj1 hj2 hj12
   hshared honly (hca_nn i1) (hca_nn i2) (hcb_nn j1) (hcb_nn j2)
 have hcone_e3 : (1 : ℝ) / 12 * (ca i1 + ca i2 + cb j1 + cb j2) / (N : ℝ) ≤
     ‖(ca i1 • ((s.vert i1).toE3 - (s.vert i0).toE3) + ca i2 • ((s.vert i2).toE3 - (s.vert i0).toE3)) -
      (cb j1 • ((t.vert j1).toE3 - (s.vert i0).toE3) + cb j2 • ((t.vert j2).toE3 - (s.vert i0).toE3))‖ := by
   have hsc : (ca i1 • ((s.vert i1).toE3 - (s.vert i0).toE3) + ca i2 • ((s.vert i2).toE3 - (s.vert i0).toE3)) -
       (cb j1 • ((t.vert j1).toE3 - (s.vert i0).toE3) + cb j2 • ((t.vert j2).toE3 - (s.vert i0).toE3)) =
       ((N : ℝ)⁻¹) • ((ca i1 • ((s.vert i1).toIntE3 - (s.vert i0).toIntE3) + ca i2 • ((s.vert i2).toIntE3 - (s.vert i0).toIntE3)) -
        (cb j1 • ((t.vert j1).toIntE3 - (t.vert j0).toIntE3) + cb j2 • ((t.vert j2).toIntE3 - (t.vert j0).toIntE3))) := by
     rw [<- hshared]; apply e3_ext <;> simp only [OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
   rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div]
   exact div_le_div_of_nonneg_right hcone_int (le_of_lt hNr)
 have hlow := hpl_cone_lower (s.vert i0) (s.vert i1) (s.vert i2) (t.vert j1) (t.vert j2)
   (ca i1) (ca i2) (cb j1) (cb j2)
   (htri_edge_le s i1 i0) (htri_edge_le s i2 i0)
   (by rw [hshared]; exact htri_edge_le t j1 j0) (by rw [hshared]; exact htri_edge_le t j2 j0)
   (hca_nn i1) (hca_nn i2) (hcb_nn j1) (hcb_nn j2) hcone_e3
   (fun sc hsc hl _ => htri_l1 s i0 i1 i2 (ca i1 / sc) (ca i2 / sc) hi1 hi2 hi12
     (div_nonneg (hca_nn i1) (le_of_lt hsc)) (div_nonneg (hca_nn i2) (le_of_lt hsc))
     (by rw [<- add_div]; exact (div_le_one hsc).mpr hl))
   (fun sc hsc _ hm => by
     rw [hshared]
     exact htri_l1 t j0 j1 j2 (cb j1 / sc) (cb j2 / sc) hj1 hj2 hj12
       (div_nonneg (hcb_nn j1) (le_of_lt hsc)) (div_nonneg (hcb_nn j2) (le_of_lt hsc))
       (by rw [<- add_div]; exact (div_le_one hsc).mpr hm))
 rw [hdiff0, norm_zero] at hlow
 have hsum0 : ca i1 + ca i2 + cb j1 + cb j2 = 0 := by
   have hcpos : 0 < c_imm / (48 * (N : ℝ)) := by positivity
   nlinarith only [hlow, hcpos, hca_nn i1, hca_nn i2, hcb_nn j1, hcb_nn j2]
 have hi10 : ca i1 = 0 := by linarith only [hsum0, hca_nn i1, hca_nn i2, hcb_nn j1, hcb_nn j2]
 have hi20 : ca i2 = 0 := by linarith only [hsum0, hca_nn i1, hca_nn i2, hcb_nn j1, hcb_nn j2]
 have hj10 : cb j1 = 0 := by linarith only [hsum0, hca_nn i1, hca_nn i2, hcb_nn j1, hcb_nn j2]
 have hj20 : cb j2 = 0 := by linarith only [hsum0, hca_nn i1, hca_nn i2, hcb_nn j1, hcb_nn j2]
 exact ⟨by change ca i0 = 1; linarith only [hca_sum, hi10, hi20], by change cb j0 = 1; linarith only [hcb_sum, hj10, hj20]⟩
set_option maxHeartbeats 600000 in
lemma LiftedCtx.shifted_core {D : LiftedData} (C : LiftedCtx D)
   (s t : OctT C.N) (i0 i1 i2 j0 : Fin 3) (δ : ℝ)
   (hi1 : i1 ≠ i0) (hi2 : i2 ≠ i0) (hi12 : i1 ≠ i2) (hδ : 0 < δ)
   (hshared : t.vert j0 = s.vert i0) (hnotb : ∀ j : Fin 3, t.vert j ≠ s.vert i1)
   (u b0 b1 b2 : ℝ) (hu0 : 0 <= u) (hu1 : u <= 1)
   (hb0 : 0 <= b0) (hb1 : 0 <= b1) (hb2 : 0 <= b2) (hbsum : b0 + b1 + b2 = 1) :
   ((1 - u) • (C.p (s.vert i0) + δ • C.n (s.vert i0)) + u • (C.p (s.vert i1) + δ • C.n (s.vert i1))) ≠
   b0 • C.p (t.vert 0) + b1 • C.p (t.vert 1) + b2 • C.p (t.vert 2) := by
 intro heq
 have hpl_cone_lower := C.pl_cone_lower
 rcases C with ⟨M2, L_F, L_H, c_imm, c_ori, δ0, c_sep, η_N, N, ε, p, n, h,
   hM2_pos, hLF_pos, hLH_pos, hcimm_pos, hcori_pos, hδ0_pos, hcsep_pos, hηN_pos,
   hN3, hNpos, hNr, hε_pos, hLF_bd, hF_lip, hH_lip, hF_fd_lip, hF_taylor, hcimm_bd,
   hF_fd_scale, hF_fd_rad, hcori_bd, hδ0_12, hδ0_M2, hcsep_bd, hηN_half, hηN_ori,
   hN_100, hN_M2, hN_ori, hN_LF, hN_LH, hN_δ0, hε_imm, hε_ori, hε_sep,
   hp_even, hp_close, hn_def, hh_def, hgp_ne, hgp_ncol, hgp_ncop,
   htri_edge_le, h2N_lt, hN_tri_close⟩
 dsimp only at s t hshared hnotb heq hpl_cone_lower ⊢
 have htri_l1 := octT_tri_l1 hNpos
 obtain ⟨j1, j2, hj1, hj2, hj12⟩ := fin3_compl j0
 let cb : Fin 3 -> ℝ := fun k => match k with | 0 => b0 | 1 => b1 | 2 => b2
 have hcb_nn : ∀ k, 0 <= cb k := fun k => by fin_cases k <;> assumption
 set a := s.vert i0
 set b := s.vert i1
 set LHS := u • (p b - p a) - (cb j1 • (p (t.vert j1) - p a) + cb j2 • (p (t.vert j2) - p a))
 set RHS := -δ • ((1 - u) • n a + u • n b)
 have hLR : LHS = RHS := by
   have hmatch_t : ∀ k : Fin 3, (match k with | 0 => p (t.vert 0) | 1 => p (t.vert 1) | 2 => p (t.vert 2)) = p (t.vert k) := by
     intro k; fin_cases k <;> rfl
   have ht_eq : b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2) =
       p a + cb j1 • (p (t.vert j1) - p a) + cb j2 • (p (t.vert j2) - p a) := by
     have h1 := tri_bary_center (p (t.vert 0)) (p (t.vert 1)) (p (t.vert 2)) b0 b1 b2 hbsum j0 j1 j2 hj1 hj2 hj12
     simpa only [hmatch_t, hshared] using h1
   rw [ht_eq] at heq
   apply e3_ext
   · have hci := congrArg (fun v : E3 => v 0) heq
     simp only [LHS, RHS, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hci ⊢
     linarith only [hci]
   · have hci := congrArg (fun v : E3 => v 1) heq
     simp only [LHS, RHS, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hci ⊢
     linarith only [hci]
   · have hci := congrArg (fun v : E3 => v 2) heq
     simp only [LHS, RHS, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hci ⊢
     linarith only [hci]
 have hRHS_norm : ‖RHS‖ <= δ := by
   dsimp [RHS]
   rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
   have h1 : ‖(1 - u) • n a + u • n b‖ <= 1 := by
     have ha1 : ‖(1 - u) • n a‖ = 1 - u := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hn_def, D.N_unit _ (OctV.toS2_mem hNpos _), mul_one]
     have hb1 : ‖u • n b‖ = u := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0, hn_def, D.N_unit _ (OctV.toS2_mem hNpos _), mul_one]
     exact le_trans (norm_add_le _ _) (by linarith)
   nlinarith
 have hcone_int := OctT.edge_triangle_cone_bound s t i0 i1 i2 j0 j1 j2 hi1 hi2 hi12 hj1 hj2 hj12
   hshared.symm hnotb hu0 (hcb_nn j1) (hcb_nn j2)
 have hcone_e3 : (1 : ℝ) / 12 * (u + 0 + cb j1 + cb j2) / (N : ℝ) ≤
     ‖(u • (b.toE3 - a.toE3) + (0 : ℝ) • ((s.vert i2).toE3 - a.toE3)) -
      (cb j1 • ((t.vert j1).toE3 - a.toE3) + cb j2 • ((t.vert j2).toE3 - a.toE3))‖ := by
   have hsc : (u • (b.toE3 - a.toE3) + (0 : ℝ) • ((s.vert i2).toE3 - a.toE3)) -
       (cb j1 • ((t.vert j1).toE3 - a.toE3) + cb j2 • ((t.vert j2).toE3 - a.toE3)) =
       ((N : ℝ)⁻¹) • (u • (b.toIntE3 - a.toIntE3) -
         (cb j1 • ((t.vert j1).toIntE3 - (t.vert j0).toIntE3) + cb j2 • ((t.vert j2).toIntE3 - (t.vert j0).toIntE3))) := by
     rw [hshared]; apply e3_ext <;> simp only [OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
   rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div, add_zero]
   exact div_le_div_of_nonneg_right hcone_int (le_of_lt hNr)
 have hLHS_ge := hpl_cone_lower a b (s.vert i2) (t.vert j1) (t.vert j2) u 0 (cb j1) (cb j2)
   (htri_edge_le s i1 i0) (htri_edge_le s i2 i0)
   (by rw [<- hshared]; exact htri_edge_le t j1 j0) (by rw [<- hshared]; exact htri_edge_le t j2 j0)
   hu0 le_rfl (hcb_nn j1) (hcb_nn j2) hcone_e3
   (fun sc hsc hl _ => htri_l1 s i0 i1 i2 (u / sc) (0 / sc) hi1 hi2 hi12
     (div_nonneg hu0 (le_of_lt hsc)) (by simp)
     (by simp only [zero_div, add_zero]; exact (div_le_one hsc).mpr (by linarith)))
   (fun sc hsc _ hm => by
     rw [<- hshared]
     exact htri_l1 t j0 j1 j2 (cb j1 / sc) (cb j2 / sc) hj1 hj2 hj12
       (div_nonneg (hcb_nn j1) (le_of_lt hsc)) (div_nonneg (hcb_nn j2) (le_of_lt hsc))
       (by rw [<- add_div]; exact (div_le_one hsc).mpr hm))
 simp only [zero_smul, add_zero] at hLHS_ge
 have hRHS_in : δ / 2 <= |inner ℝ RHS (n a)| := by
   have hde : inner ℝ RHS (n a) = -δ * (1 + u * inner ℝ (n b - n a) (n a)) := by
     dsimp [RHS]
     have h1 : (1 - u) • n a + u • n b = n a + u • (n b - n a) := by
       rw [sub_smul, one_smul, smul_sub]; abel
     rw [h1, inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
       hn_def a, D.N_unit _ (OctV.toS2_mem hNpos a)]; simp
   rw [hde, abs_mul, abs_neg, abs_of_pos hδ]
   have hnb_na : ‖n b - n a‖ < 1 / 2 := lt_of_lt_of_le (hN_tri_close s i1 i0) hηN_half
   have hin_le : |inner ℝ (n b - n a) (n a)| <= 1 / 2 := by
     have h1 := abs_real_inner_le_norm (n b - n a) (n a)
     have hnu : ‖n a‖ = 1 := by rw [hn_def]; exact D.N_unit _ (OctV.toS2_mem hNpos a)
     rw [hnu, mul_one] at h1; linarith only [h1, hnb_na]
   have hge : 1 / 2 <= 1 + u * inner ℝ (n b - n a) (n a) := by
     nlinarith only [abs_le.mp hin_le, hu0, hu1]
   rw [abs_of_nonneg (by linarith only [hge])]; nlinarith only [hge, hδ]
 have hin_each : ∀ X : OctV N, ‖X.toE3 - a.toE3‖ <= 2 / (N : ℝ) →
     |inner ℝ (p X - p a) (n a)| <= 4 * M2 / (N : ℝ) ^ 2 + 2 * ε := by
   intro X hX
   have ha_bd := OctV.norm_toE3_bounds hNpos a
   have horth : inner ℝ (fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a) = 0 := by
     have hsc : fderiv ℝ D.F a.toE3 = ‖a.toE3‖⁻¹ • fderiv ℝ D.F (a.toS2 hNpos) := by
       have ha_eq : a.toE3 = ‖a.toE3‖ • a.toS2 hNpos := by
         dsimp [OctV.toS2]; rw [smul_smul, mul_inv_cancel₀ (by linarith only [ha_bd.1]), one_smul]
       have haS2_ne : a.toS2 hNpos ≠ 0 := fun h => by
         have := OctV.toS2_mem hNpos a; rw [h, mem_S2_iff] at this; norm_num at this
       have h1 := hF_fd_scale ‖a.toE3‖ (by linarith only [ha_bd.1]) (a.toS2 hNpos) haS2_ne
       rwa [<- ha_eq] at h1
     rw [hsc, ContinuousLinearMap.smul_apply, inner_smul_left, real_inner_comm, hn_def]
     rw [D.N_orth _ (OctV.toS2_mem hNpos _), mul_zero]
   have hsub : inner ℝ (p X - p a) (n a) =
       inner ℝ ((p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a) := by
     rw [inner_sub_left (p X - p a), horth, sub_zero]
   rw [hsub]
   have h1 := abs_real_inner_le_norm ((p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a)
   have hna_norm : ‖n a‖ = 1 := by rw [hn_def a]; exact D.N_unit _ (OctV.toS2_mem hNpos a)
   rw [hna_norm, mul_one] at h1
   have hde : (p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3) =
       (p X - D.F X.toE3) - (p a - D.F a.toE3) + (D.F X.toE3 - D.F a.toE3 - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) := by abel
   have h1' : |inner ℝ ((p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a)| ≤
       ‖(p X - D.F X.toE3) - (p a - D.F a.toE3) + (D.F X.toE3 - D.F a.toE3 - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3))‖ := by
     rw [<- hde]; exact h1
   have ht := hF_taylor a.toE3 X.toE3 ha_bd.1 ha_bd.2 (le_trans hX h2N_lt)
   have ht' : M2 * ‖X.toE3 - a.toE3‖ ^ 2 <= 4 * M2 / (N : ℝ) ^ 2 := by
     have hsq : ‖X.toE3 - a.toE3‖ ^ 2 <= 4 / (N : ℝ) ^ 2 := by
       have h2 : (2 / (N : ℝ)) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
       nlinarith only [hX, norm_nonneg (X.toE3 - a.toE3), h2]
     calc M2 * ‖X.toE3 - a.toE3‖ ^ 2 <= M2 * (4 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hM2_pos)
       _ = 4 * M2 / (N : ℝ) ^ 2 := by ring
   have htr : ‖(p X - D.F X.toE3) - (p a - D.F a.toE3) +
       (D.F X.toE3 - D.F a.toE3 - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3))‖ ≤
       ‖p X - D.F X.toE3‖ + ‖p a - D.F a.toE3‖ + M2 * ‖X.toE3 - a.toE3‖ ^ 2 :=
     le_trans (norm_add_le _ _) (add_le_add (norm_sub_le _ _) ht)
   linarith only [h1', htr, ht', hp_close X, hp_close a]
 have hLHS_in : |inner ℝ LHS (n a)| <= (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) * (u + cb j1 + cb j2) := by
   dsimp [LHS]
   rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
   simp only [conj_trivial]
   have e1 : |u * inner ℝ (p b - p a) (n a)| <= u * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) := by
     rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_mul_of_nonneg_left (hin_each b (htri_edge_le s i1 i0)) hu0
   have e2 : |cb j1 * inner ℝ (p (t.vert j1) - p a) (n a)| <= cb j1 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) := by
     rw [abs_mul, abs_of_nonneg (hcb_nn j1)]
     exact mul_le_mul_of_nonneg_left (hin_each (t.vert j1) (by rw [<- hshared]; exact htri_edge_le t j1 j0)) (hcb_nn j1)
   have e3 : |cb j2 * inner ℝ (p (t.vert j2) - p a) (n a)| <= cb j2 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) := by
     rw [abs_mul, abs_of_nonneg (hcb_nn j2)]
     exact mul_le_mul_of_nonneg_left (hin_each (t.vert j2) (by rw [<- hshared]; exact htri_edge_le t j2 j0)) (hcb_nn j2)
   have hsum_e : u * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) + cb j1 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) +
       cb j2 * (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) = (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) * (u + cb j1 + cb j2) := by ring
   exact le_trans (abs_sub _ _) (le_trans (add_le_add le_rfl (abs_add_le _ _)) (by linarith only [e1, e2, e3, hsum_e]))
 have herr_sm : 4 * M2 / (N : ℝ) ^ 2 + 2 * ε <= 3 * c_imm / (1000 * (N : ℝ)) := by
   have h1 : 4 * M2 / (N : ℝ) ^ 2 <= 2 * c_imm / (1000 * (N : ℝ)) := by
     have hNM := (div_lt_iff₀ hcimm_pos).mp hN_M2
     rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hNr]
   have h2 : 2 * ε <= c_imm / (1000 * (N : ℝ)) := by
     have hε1 : ε <= c_imm / (2000 * (N : ℝ)) := hε_imm
     have : 2 * (c_imm / (2000 * (N : ℝ))) = c_imm / (1000 * (N : ℝ)) := by ring
     linarith
   have h3 : 2 * c_imm / (1000 * (N : ℝ)) + c_imm / (1000 * (N : ℝ)) = 3 * c_imm / (1000 * (N : ℝ)) := by ring
   linarith
 have hS_le : u + cb j1 + cb j2 <= 48 * (N : ℝ) / c_imm * δ := by
   have h1 : c_imm / (48 * (N : ℝ)) * (u + cb j1 + cb j2) <= δ := by rw [<- hLR] at hRHS_norm; linarith
   have h2 := mul_le_mul_of_nonneg_left h1 (show 0 <= 48 * (N : ℝ) / c_imm by positivity)
   have hcancel : 48 * (N : ℝ) / c_imm * (c_imm / (48 * (N : ℝ)) * (u + cb j1 + cb j2)) = u + cb j1 + cb j2 := by
     field_simp [ne_of_gt hcimm_pos, ne_of_gt hNr]
   linarith
 rw [hLR] at hLHS_in
 have hmul : (4 * M2 / (N : ℝ) ^ 2 + 2 * ε) * (u + cb j1 + cb j2) ≤
     (3 * c_imm / (1000 * (N : ℝ))) * (48 * (N : ℝ) / c_imm * δ) :=
   mul_le_mul herr_sm hS_le (by linarith [hcb_nn j1, hcb_nn j2]) (by positivity)
 have hprod : (3 * c_imm / (1000 * (N : ℝ))) * (48 * (N : ℝ) / c_imm * δ) = 144 / 1000 * δ := by
   field_simp [ne_of_gt hcimm_pos, ne_of_gt hNr]; ring
 linarith
set_option maxHeartbeats 800000 in
lemma LiftedCtx.height_sep {D : LiftedData} (C : LiftedCtx D) (s t : OctT C.N)
   (hdisj : ∀ i j : Fin 3, (s.vert i).canon C.hNpos ≠ (t.vert j).canon C.hNpos)
   (hinter : ∃ a0 a1 a2 b0 b1 b2 : ℝ, 0 <= a0 /\ 0 <= a1 /\ 0 <= a2 /\ a0 + a1 + a2 = 1 ∧
     0 <= b0 /\ 0 <= b1 /\ 0 <= b2 /\ b0 + b1 + b2 = 1 ∧
     a0 • C.p (s.vert 0) + a1 • C.p (s.vert 1) + a2 • C.p (s.vert 2) =
     b0 • C.p (t.vert 0) + b1 • C.p (t.vert 1) + b2 • C.p (t.vert 2)) :
   C.c_sep / 4 <= |C.h s - C.h t| := by
 rcases C with ⟨M2, L_F, L_H, c_imm, c_ori, δ0, c_sep, η_N, N, ε, p, n, h,
   hM2_pos, hLF_pos, hLH_pos, hcimm_pos, hcori_pos, hδ0_pos, hcsep_pos, hηN_pos,
   hN3, hNpos, hNr, hε_pos, hLF_bd, hF_lip, hH_lip, hF_fd_lip, hF_taylor, hcimm_bd,
   hF_fd_scale, hF_fd_rad, hcori_bd, hδ0_12, hδ0_M2, hcsep_bd, hηN_half, hηN_ori,
   hN_100, hN_M2, hN_ori, hN_LF, hN_LH, hN_δ0, hε_imm, hε_ori, hε_sep,
   hp_even, hp_close, hn_def, hh_def, hgp_ne, hgp_ncol, hgp_ncop,
   htri_edge_le, h2N_lt, hN_tri_close⟩
 dsimp only at s t hdisj hinter ⊢
 rcases hinter with ⟨a0, a1, a2, b0, b1, b2, ha0, ha1, ha2, hasum, hb0, hb1, hb2, hbsum, heq⟩
 set P : E3 := ((N : ℝ)⁻¹) • s.baryInt a0 a1 a2
 set Q : E3 := ((N : ℝ)⁻¹) • t.baryInt b0 b1 b2
 have hP_l1 : |P 0| + |P 1| + |P 2| = 1 := by
   have hl := (OctT.baryInt_in_box s ha0 ha1 ha2 hasum).2.2.2
   dsimp [P]; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
   calc (N : ℝ)⁻¹ * |s.baryInt a0 a1 a2 0| + (N : ℝ)⁻¹ * |s.baryInt a0 a1 a2 1| + (N : ℝ)⁻¹ * |s.baryInt a0 a1 a2 2|
       = (N : ℝ)⁻¹ * (|s.baryInt a0 a1 a2 0| + |s.baryInt a0 a1 a2 1| + |s.baryInt a0 a1 a2 2|) := by ring
     _ = (N : ℝ)⁻¹ * (N : ℝ) := by rw [hl]
     _ = 1 := inv_mul_cancel₀ (ne_of_gt hNr)
 have hQ_l1 : |Q 0| + |Q 1| + |Q 2| = 1 := by
   have hl := (OctT.baryInt_in_box t hb0 hb1 hb2 hbsum).2.2.2
   dsimp [Q]; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
   calc (N : ℝ)⁻¹ * |t.baryInt b0 b1 b2 0| + (N : ℝ)⁻¹ * |t.baryInt b0 b1 b2 1| + (N : ℝ)⁻¹ * |t.baryInt b0 b1 b2 2|
       = (N : ℝ)⁻¹ * (|t.baryInt b0 b1 b2 0| + |t.baryInt b0 b1 b2 1| + |t.baryInt b0 b1 b2 2|) := by ring
     _ = (N : ℝ)⁻¹ * (N : ℝ) := by rw [hl]
     _ = 1 := inv_mul_cancel₀ (ne_of_gt hNr)
 have hnorm_of_l1 : ∀ x : E3, |x 0| + |x 1| + |x 2| = 1 -> (1 : ℝ) / 2 <= ‖x‖ /\ ‖x‖ <= 1 := by
   intro x hx
   have hsq := norm_sq_e3 x
   have h1 : (1 : ℝ) / 3 <= ‖x‖ ^ 2 := by
     nlinarith only [hsq, hx, sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 2| - |x 0|),
       sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
   have h2 : ‖x‖ ^ 2 <= 1 := by
     nlinarith only [hsq, hx, abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
       sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
   exact ⟨by nlinarith only [h1, norm_nonneg x], by nlinarith only [h2, norm_nonneg x]⟩
 have hP_bd := hnorm_of_l1 P hP_l1
 have hQ_bd := hnorm_of_l1 Q hQ_l1
 have hPL_quad : ∀ (tri : OctT N) (c0 c1 c2 : ℝ),
     0 <= c0 -> 0 <= c1 -> 0 <= c2 -> c0 + c1 + c2 = 1 →
     let X := ((N : ℝ)⁻¹) • tri.baryInt c0 c1 c2
     (1 : ℝ) / 2 <= ‖X‖ -> ‖X‖ <= 1 →
     ‖(c0 • p (tri.vert 0) + c1 • p (tri.vert 1) + c2 • p (tri.vert 2)) - D.F X‖ <= 4 * M2 / (N : ℝ) ^ 2 + ε := by
   intro tri c0 c1 c2 hc0 hc1 hc2 hcsum X hX1 hX2
   have hc0' : c0 = 1 - c1 - c2 := by linarith only [hcsum]
   have hX_eq : X = c0 • (tri.vert 0).toE3 + c1 • (tri.vert 1).toE3 + c2 • (tri.vert 2).toE3 := by
     apply e3_ext <;> simp only [X, OctT.baryInt, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
   have hv_dist : ∀ i : Fin 3, ‖(tri.vert i).toE3 - X‖ <= 2 / (N : ℝ) := by
     intro i
     have hde : (tri.vert i).toE3 - X =
         c0 • ((tri.vert i).toE3 - (tri.vert 0).toE3) +
         c1 • ((tri.vert i).toE3 - (tri.vert 1).toE3) +
         c2 • ((tri.vert i).toE3 - (tri.vert 2).toE3) := by
       rw [hX_eq]; apply e3_ext <;>
         (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc0']; ring)
     rw [hde]
     have h0 : ‖c0 • ((tri.vert i).toE3 - (tri.vert 0).toE3)‖ <= c0 * (2 / (N : ℝ)) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (htri_edge_le tri i 0) hc0
     have h1 : ‖c1 • ((tri.vert i).toE3 - (tri.vert 1).toE3)‖ <= c1 * (2 / (N : ℝ)) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1]; exact mul_le_mul_of_nonneg_left (htri_edge_le tri i 1) hc1
     have h2 : ‖c2 • ((tri.vert i).toE3 - (tri.vert 2).toE3)‖ <= c2 * (2 / (N : ℝ)) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc2]; exact mul_le_mul_of_nonneg_left (htri_edge_le tri i 2) hc2
     exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
       (by nlinarith only [h0, h1, h2, hcsum, show (0 : ℝ) < 2 / (N : ℝ) by positivity]))
   have hzero_lin : c0 • ((tri.vert 0).toE3 - X) + c1 • ((tri.vert 1).toE3 - X) + c2 • ((tri.vert 2).toE3 - X) = 0 := by
     rw [hX_eq]; apply e3_ext <;>
       (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hc0']; ring)
   have hde : (c0 • p (tri.vert 0) + c1 • p (tri.vert 1) + c2 • p (tri.vert 2)) - D.F X =
       (c0 • (p (tri.vert 0) - D.F (tri.vert 0).toE3) + c1 • (p (tri.vert 1) - D.F (tri.vert 1).toE3) + c2 • (p (tri.vert 2) - D.F (tri.vert 2).toE3)) +
       (c0 • (D.F (tri.vert 0).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 0).toE3 - X)) +
        c1 • (D.F (tri.vert 1).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 1).toE3 - X)) +
        c2 • (D.F (tri.vert 2).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 2).toE3 - X))) := by
     have hlin0 : c0 • fderiv ℝ D.F X ((tri.vert 0).toE3 - X) + c1 • fderiv ℝ D.F X ((tri.vert 1).toE3 - X) +
         c2 • fderiv ℝ D.F X ((tri.vert 2).toE3 - X) = 0 := by
       rw [<- map_smul, <- map_smul, <- map_smul, <- map_add, <- map_add, hzero_lin, map_zero]
     apply e3_ext
     · have h0 := congrArg (fun v : E3 => v 0) hlin0
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 ⊢
       rw [hc0'] at h0 ⊢; linear_combination h0
     · have h0 := congrArg (fun v : E3 => v 1) hlin0
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 ⊢
       rw [hc0'] at h0 ⊢; linear_combination h0
     · have h0 := congrArg (fun v : E3 => v 2) hlin0
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 ⊢
       rw [hc0'] at h0 ⊢; linear_combination h0
   rw [hde]
   have hpart1 : ‖c0 • (p (tri.vert 0) - D.F (tri.vert 0).toE3) + c1 • (p (tri.vert 1) - D.F (tri.vert 1).toE3) +
       c2 • (p (tri.vert 2) - D.F (tri.vert 2).toE3)‖ <= ε := by
     have e0 : ‖c0 • (p (tri.vert 0) - D.F (tri.vert 0).toE3)‖ <= c0 * ε := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) hc0
     have e1 : ‖c1 • (p (tri.vert 1) - D.F (tri.vert 1).toE3)‖ <= c1 * ε := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) hc1
     have e2 : ‖c2 • (p (tri.vert 2) - D.F (tri.vert 2).toE3)‖ <= c2 * ε := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc2]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) hc2
     have hsum_e : c0 * ε + c1 * ε + c2 * ε = ε := by rw [<- add_mul, <- add_mul, hcsum, one_mul]
     exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [e0, e1, e2, hsum_e]))
   have hpart2 : ‖c0 • (D.F (tri.vert 0).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 0).toE3 - X)) +
       c1 • (D.F (tri.vert 1).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 1).toE3 - X)) +
       c2 • (D.F (tri.vert 2).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 2).toE3 - X))‖ <= 4 * M2 / (N : ℝ) ^ 2 := by
     have ht_i : ∀ i : Fin 3, ‖D.F (tri.vert i).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert i).toE3 - X)‖ <= 4 * M2 / (N : ℝ) ^ 2 := by
       intro i
       have ht := hF_taylor X (tri.vert i).toE3 hX1 hX2 (le_trans (hv_dist i) h2N_lt)
       have hsq : ‖(tri.vert i).toE3 - X‖ ^ 2 <= 4 / (N : ℝ) ^ 2 := by
         have h2 : (2 / (N : ℝ)) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
         nlinarith only [hv_dist i, norm_nonneg ((tri.vert i).toE3 - X), h2]
       have hm : M2 * ‖(tri.vert i).toE3 - X‖ ^ 2 <= 4 * M2 / (N : ℝ) ^ 2 :=
         calc M2 * ‖(tri.vert i).toE3 - X‖ ^ 2 <= M2 * (4 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hM2_pos)
           _ = 4 * M2 / (N : ℝ) ^ 2 := by ring
       linarith only [ht, hm]
     have e0 : ‖c0 • (D.F (tri.vert 0).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 0).toE3 - X))‖ <= c0 * (4 * M2 / (N : ℝ) ^ 2) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (ht_i 0) hc0
     have e1 : ‖c1 • (D.F (tri.vert 1).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 1).toE3 - X))‖ <= c1 * (4 * M2 / (N : ℝ) ^ 2) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1]; exact mul_le_mul_of_nonneg_left (ht_i 1) hc1
     have e2 : ‖c2 • (D.F (tri.vert 2).toE3 - D.F X - fderiv ℝ D.F X ((tri.vert 2).toE3 - X))‖ <= c2 * (4 * M2 / (N : ℝ) ^ 2) := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc2]; exact mul_le_mul_of_nonneg_left (ht_i 2) hc2
     have hsum_m : c0 * (4 * M2 / (N : ℝ) ^ 2) + c1 * (4 * M2 / (N : ℝ) ^ 2) + c2 * (4 * M2 / (N : ℝ) ^ 2) =
         4 * M2 / (N : ℝ) ^ 2 := by rw [<- add_mul, <- add_mul, hcsum, one_mul]
     exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [e0, e1, e2, hsum_m]))
   exact le_trans (norm_add_le _ _) (by linarith only [hpart1, hpart2])
 have hDF_PQ : ‖D.F P - D.F Q‖ <= 8 * M2 / (N : ℝ) ^ 2 + 2 * ε := by
   have h1 := hPL_quad s a0 a1 a2 ha0 ha1 ha2 hasum hP_bd.1 hP_bd.2
   have h2 := hPL_quad t b0 b1 b2 hb0 hb1 hb2 hbsum hQ_bd.1 hQ_bd.2
   have hde : D.F P - D.F Q = ((b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2)) - D.F Q) -
       ((a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2)) - D.F P) := by rw [heq]; abel
   have h8 : 4 * M2 / (N : ℝ) ^ 2 + 4 * M2 / (N : ℝ) ^ 2 = 8 * M2 / (N : ℝ) ^ 2 := by ring
   rw [hde]; exact le_trans (norm_sub_le _ _) (by linarith only [h1, h2, h8])
 set uP := ‖P‖⁻¹ • P
 set uQ := ‖Q‖⁻¹ • Q
 have huP_S2 : uP ∈ S2 := by
   rw [Metric.mem_sphere, dist_zero_right]; dsimp [uP]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [hP_bd.1])]
 have huQ_S2 : uQ ∈ S2 := by
   rw [Metric.mem_sphere, dist_zero_right]; dsimp [uQ]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [hQ_bd.1])]
 have hnot_close : ∀ (t' : OctT N) (d0 d1 d2 : ℝ),
     (∀ i j : Fin 3, s.vert i ≠ t'.vert j) →
     0 <= d0 -> 0 <= d1 -> 0 <= d2 -> d0 + d1 + d2 = 1 →
     let Q' := ((N : ℝ)⁻¹) • t'.baryInt d0 d1 d2
     D.F Q' = D.F Q →
     δ0 / 4 <= ‖uP - ‖Q'‖⁻¹ • Q'‖ := by
   intro t' d0 d1 d2 hdisj' hd0 hd1 hd2 hdsum Q' hFQ'
   by_contra hlt; push Not at hlt
   have hQ'_l1 : |Q' 0| + |Q' 1| + |Q' 2| = 1 := by
     have hl := (OctT.baryInt_in_box t' hd0 hd1 hd2 hdsum).2.2.2
     dsimp [Q']; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
     calc (N : ℝ)⁻¹ * |t'.baryInt d0 d1 d2 0| + (N : ℝ)⁻¹ * |t'.baryInt d0 d1 d2 1| + (N : ℝ)⁻¹ * |t'.baryInt d0 d1 d2 2|
         = (N : ℝ)⁻¹ * (|t'.baryInt d0 d1 d2 0| + |t'.baryInt d0 d1 d2 1| + |t'.baryInt d0 d1 d2 2|) := by ring
       _ = (N : ℝ)⁻¹ * (N : ℝ) := by rw [hl]
       _ = 1 := inv_mul_cancel₀ (ne_of_gt hNr)
   have hQ'_bd := hnorm_of_l1 Q' hQ'_l1
   set uQ' := ‖Q'‖⁻¹ • Q'
   have huQ'_norm : ‖uQ'‖ = 1 := by
     dsimp [uQ']; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [hQ'_bd.1])]
   have hPQ'_le : ‖Q' - P‖ <= δ0 := by
     have hl1_uP : |uP 0| + |uP 1| + |uP 2| = ‖P‖⁻¹ := by
       dsimp [uP]; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
       rw [abs_of_pos (inv_pos.mpr (by linarith only [hP_bd.1]))]
       have : ‖P‖⁻¹ * |P 0| + ‖P‖⁻¹ * |P 1| + ‖P‖⁻¹ * |P 2| = ‖P‖⁻¹ * (|P 0| + |P 1| + |P 2|) := by ring
       rw [this, hP_l1, mul_one]
     have hl1_uQ' : |uQ' 0| + |uQ' 1| + |uQ' 2| = ‖Q'‖⁻¹ := by
       dsimp [uQ']; simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
       rw [abs_of_pos (inv_pos.mpr (by linarith only [hQ'_bd.1]))]
       have : ‖Q'‖⁻¹ * |Q' 0| + ‖Q'‖⁻¹ * |Q' 1| + ‖Q'‖⁻¹ * |Q' 2| = ‖Q'‖⁻¹ * (|Q' 0| + |Q' 1| + |Q' 2|) := by ring
       rw [this, hQ'_l1, mul_one]
     have hnorm_diff : |‖P‖ - ‖Q'‖| <= 2 * ‖uP - uQ'‖ := by
       have hl1_diff : |‖P‖⁻¹ - ‖Q'‖⁻¹| <= 2 * ‖uP - uQ'‖ := by
         rw [<- hl1_uP, <- hl1_uQ']
         have h0 := abs_abs_sub_abs_le (uP 0) (uQ' 0)
         have h1 := abs_abs_sub_abs_le (uP 1) (uQ' 1)
         have h2 := abs_abs_sub_abs_le (uP 2) (uQ' 2)
         have hsq : (|uP 0 - uQ' 0| + |uP 1 - uQ' 1| + |uP 2 - uQ' 2|) ^ 2 <= 3 * ‖uP - uQ'‖ ^ 2 := by
           have hnsq := norm_sq_e3 (uP - uQ')
           simp only [PiLp.sub_apply] at hnsq
           nlinarith only [hnsq, sq_nonneg (|uP 0 - uQ' 0| - |uP 1 - uQ' 1|), sq_nonneg (|uP 1 - uQ' 1| - |uP 2 - uQ' 2|),
             sq_nonneg (|uP 2 - uQ' 2| - |uP 0 - uQ' 0|), sq_abs (uP 0 - uQ' 0), sq_abs (uP 1 - uQ' 1), sq_abs (uP 2 - uQ' 2)]
         have hlin : |uP 0 - uQ' 0| + |uP 1 - uQ' 1| + |uP 2 - uQ' 2| <= 2 * ‖uP - uQ'‖ := by
           nlinarith only [hsq, norm_nonneg (uP - uQ'), abs_nonneg (uP 0 - uQ' 0), abs_nonneg (uP 1 - uQ' 1), abs_nonneg (uP 2 - uQ' 2)]
         have hsum_le : abs ((|uP 0| + |uP 1| + |uP 2|) - (|uQ' 0| + |uQ' 1| + |uQ' 2|)) ≤
             abs (|uP 0| - |uQ' 0|) + abs (|uP 1| - |uQ' 1|) + abs (|uP 2| - |uQ' 2|) := by
           have : (|uP 0| + |uP 1| + |uP 2|) - (|uQ' 0| + |uQ' 1| + |uQ' 2|) =
               (|uP 0| - |uQ' 0|) + (|uP 1| - |uQ' 1|) + (|uP 2| - |uQ' 2|) := by ring
           rw [this]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
         linarith only [h0, h1, h2, hlin, hsum_le]
       have heq_mul : |‖P‖ - ‖Q'‖| = (‖P‖ * ‖Q'‖) * |‖P‖⁻¹ - ‖Q'‖⁻¹| := by
         have h1 : ‖P‖⁻¹ - ‖Q'‖⁻¹ = (‖Q'‖ - ‖P‖) / (‖P‖ * ‖Q'‖) := by
           field_simp [show ‖P‖ ≠ 0 by linarith only [hP_bd.1], show ‖Q'‖ ≠ 0 by linarith only [hQ'_bd.1]]
         have hPQpos : 0 < ‖P‖ * ‖Q'‖ := mul_pos (by linarith only [hP_bd.1]) (by linarith only [hQ'_bd.1])
         rw [h1, abs_div, abs_of_pos hPQpos, abs_sub_comm]
         field_simp [show ‖P‖ ≠ 0 by linarith only [hP_bd.1], show ‖Q'‖ ≠ 0 by linarith only [hQ'_bd.1]]
       rw [heq_mul]
       have hprod_le : ‖P‖ * ‖Q'‖ <= 1 := by nlinarith only [hP_bd.1, hP_bd.2, hQ'_bd.1, hQ'_bd.2]
       nlinarith only [hprod_le, hl1_diff, abs_nonneg (‖P‖⁻¹ - ‖Q'‖⁻¹)]
     have hde : Q' - P = ‖P‖ • (uQ' - uP) + (‖Q'‖ - ‖P‖) • uQ' := by
       have hP_eq : ‖P‖ • uP = P := by dsimp [uP]; rw [smul_smul, mul_inv_cancel₀ (by linarith only [hP_bd.1]), one_smul]
       have hQ'_eq : ‖Q'‖ • uQ' = Q' := by dsimp [uQ']; rw [smul_smul, mul_inv_cancel₀ (by linarith only [hQ'_bd.1]), one_smul]
       rw [smul_sub, sub_smul, hP_eq, hQ'_eq]; abel
     rw [hde]
     have h1 : ‖‖P‖ • (uQ' - uP)‖ <= ‖uP - uQ'‖ := by
       rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hP_bd.1]), norm_sub_rev]
       nlinarith only [hP_bd.2, norm_nonneg (uP - uQ')]
     have h2 : ‖(‖Q'‖ - ‖P‖) • uQ'‖ <= 2 * ‖uP - uQ'‖ := by
       rw [norm_smul, Real.norm_eq_abs, huQ'_norm, mul_one, abs_sub_comm]; exact hnorm_diff
     have htr := le_trans (norm_add_le _ _) (add_le_add h1 h2)
     linarith only [htr, hlt, hδ0_pos]
   have hdist_ge : (1 : ℝ) / (6 * (N : ℝ)) <= ‖Q' - P‖ := by
     have hdis := OctT.disjoint_baryInt_dist s t' hdisj' ha0 ha1 ha2 hasum hd0 hd1 hd2 hdsum
     have hsc : Q' - P = (-((N : ℝ)⁻¹)) • (s.baryInt a0 a1 a2 - t'.baryInt d0 d1 d2) := by
       dsimp [P, Q']; rw [neg_smul, smul_sub]; abel
     rw [hsc, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div]
     have : (1 : ℝ) / 6 / (N : ℝ) = 1 / (6 * (N : ℝ)) := by ring
     rw [<- this]; exact div_le_div_of_nonneg_right hdis (le_of_lt hNr)
   have hperp := l1_perp_bound hP_l1 hQ'_l1 (by linarith only [hPQ'_le, hδ0_12])
   have hfd_ge : c_imm / 2 * ‖Q' - P‖ <= ‖fderiv ℝ D.F P (Q' - P)‖ := by
     have hsc_fd : fderiv ℝ D.F P = ‖P‖⁻¹ • fderiv ℝ D.F uP := by
       have hP_eq : P = ‖P‖ • uP := by dsimp [uP]; rw [smul_smul, mul_inv_cancel₀ (by linarith only [hP_bd.1]), one_smul]
       have huP_ne : uP ≠ 0 := fun h => by rw [h, mem_S2_iff] at huP_S2; norm_num at huP_S2
       have h1 := hF_fd_scale ‖P‖ (by linarith only [hP_bd.1]) uP huP_ne; rwa [<- hP_eq] at h1
     set wp := (Q' - P) - (inner ℝ uP (Q' - P)) • uP
     have hwp_orth : inner ℝ uP wp = 0 := by
       dsimp [wp]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
         (by have := Metric.mem_sphere.mp huP_S2; rwa [dist_zero_right] at this : ‖uP‖ = 1)]; ring
     have hfd_eq : fderiv ℝ D.F uP (Q' - P) = fderiv ℝ D.F uP wp := by
       have : Q' - P = wp + (inner ℝ uP (Q' - P)) • uP := by dsimp [wp]; abel
       conv_lhs => rw [this]; rw [map_add, map_smul, hF_fd_rad uP huP_S2, smul_zero, add_zero]
     rw [hsc_fd, ContinuousLinearMap.smul_apply, norm_smul, norm_inv, norm_norm, hfd_eq]
     have h1 := hcimm_bd uP huP_S2 wp hwp_orth
     have h2 : 1 <= ‖P‖⁻¹ := (one_le_inv₀ (by linarith only [hP_bd.1])).mpr hP_bd.2
     have h1' : c_imm / 2 * ‖Q' - P‖ <= ‖fderiv ℝ D.F uP wp‖ := by nlinarith only [h1, hperp, hcimm_pos]
     nlinarith only [h1', h2, norm_nonneg (fderiv ℝ D.F uP wp)]
   have htay := hF_taylor P Q' hP_bd.1 hP_bd.2 (by linarith only [hPQ'_le, hδ0_12])
   have hM2_le : M2 * ‖Q' - P‖ ^ 2 <= c_imm / 8 * ‖Q' - P‖ := by
     have h1 : M2 * δ0 <= c_imm / 8 := by
       have := (le_div_iff₀ (by positivity : 0 < 8 * M2)).mp hδ0_M2; linarith only [this]
     have h2 : M2 * ‖Q' - P‖ <= c_imm / 8 := by nlinarith only [h1, hPQ'_le, hM2_pos]
     nlinarith only [h2, norm_nonneg (Q' - P)]
   have hDF_ge : (3 : ℝ) / 8 * c_imm * ‖Q' - P‖ <= ‖D.F P - D.F Q‖ := by
     rw [<- hFQ', norm_sub_rev (D.F P)]
     have htr := norm_sub_le (D.F Q' - D.F P) (D.F Q' - D.F P - fderiv ℝ D.F P (Q' - P))
     rw [sub_sub_cancel] at htr; linarith only [htr, htay, hM2_le, hfd_ge]
   have h16 : c_imm / (16 * (N : ℝ)) <= ‖D.F P - D.F Q‖ := by
     have heq16 : (3 : ℝ) / 8 * c_imm * (1 / (6 * (N : ℝ))) = c_imm / (16 * (N : ℝ)) := by ring
     nlinarith only [hDF_ge, hdist_ge, heq16, hcimm_pos]
   have h8M2 : 8 * M2 / (N : ℝ) ^ 2 + 2 * ε <= c_imm / (200 * (N : ℝ)) := by
     have h1 : 8 * M2 / (N : ℝ) ^ 2 <= 4 * c_imm / (1000 * (N : ℝ)) := by
       have hNM := (div_lt_iff₀ hcimm_pos).mp hN_M2
       rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hNM, hNr]
     have h2 : 2 * ε <= c_imm / (1000 * (N : ℝ)) := by
       have hε1 : ε <= c_imm / (2000 * (N : ℝ)) := hε_imm
       have heq2 : 2 * (c_imm / (2000 * (N : ℝ))) = c_imm / (1000 * (N : ℝ)) := by ring
       linarith only [hε1, heq2]
     have h3 : 4 * c_imm / (1000 * (N : ℝ)) + c_imm / (1000 * (N : ℝ)) = c_imm / (200 * (N : ℝ)) := by ring
     linarith only [h1, h2, h3]
   have h16_gt : c_imm / (200 * (N : ℝ)) < c_imm / (16 * (N : ℝ)) := by
     rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hcimm_pos, hNr]
   linarith only [hDF_PQ, h8M2, h16, h16_gt]
 have hfar_minus : δ0 / 4 <= ‖uP - uQ‖ :=
   hnot_close t b0 b1 b2 (fun i j hij => hdisj i j (by rw [hij])) hb0 hb1 hb2 hbsum rfl
 have hfar_plus : δ0 / 4 <= ‖uP + uQ‖ := by
   have hQneg : ((N : ℝ)⁻¹) • t.neg.baryInt b0 b2 b1 = -Q := by
     dsimp [Q]; apply e3_ext <;>
       simp [OctT.baryInt, OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, OctV.toIntE3, OctV.neg] <;> ring
   have hdisj_neg : ∀ i j : Fin 3, s.vert i ≠ t.neg.vert j := by
     intro i j hij
     let j' : Fin 3 := match j with | 0 => 0 | 1 => 2 | 2 => 1
     have h1 : (s.vert i).canon hNpos = (t.neg.vert j).canon hNpos := congrArg (OctV.canon hNpos) hij
     have hcan : (t.neg.vert j).canon hNpos = (t.vert j').canon hNpos := by
       fin_cases j <;> simp [j', OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, OctV.canon_neg]
     exact hdisj i j' (h1.trans hcan)
   have h1 := hnot_close t.neg b0 b2 b1 hdisj_neg hb0 hb2 hb1 (by linarith) (by rw [hQneg, D.F_even])
   rw [hQneg, norm_neg, smul_neg, sub_neg_eq_add] at h1
   exact h1
 have hsep_PQ := hcsep_bd uP uQ huP_S2 huQ_S2 hfar_minus hfar_plus
 have hFuP : D.F uP = D.F P := D.F_scale ‖P‖⁻¹ (inv_pos.mpr (by linarith [hP_bd.1])) P
 have hFuQ : D.F uQ = D.F Q := D.F_scale ‖Q‖⁻¹ (inv_pos.mpr (by linarith [hQ_bd.1])) Q
 have hHuP : D.H uP = D.H P := D.H_scale ‖P‖⁻¹ (inv_pos.mpr (by linarith [hP_bd.1])) P
 have hHuQ : D.H uQ = D.H Q := D.H_scale ‖Q‖⁻¹ (inv_pos.mpr (by linarith [hQ_bd.1])) Q
 rw [hFuP, hFuQ, hHuP, hHuQ] at hsep_PQ
 have hDF_small : ‖D.F P - D.F Q‖ <= c_sep / 4 := by
   have h1 : ‖D.F P - (a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2))‖ <= 2 * L_F / (N : ℝ) + ε := by
     have ha0' : a0 = 1 - a1 - a2 := by linarith only [hasum]
     have hP_eq : P = a0 • (s.vert 0).toE3 + a1 • (s.vert 1).toE3 + a2 • (s.vert 2).toE3 := by
       apply e3_ext <;> simp only [P, OctT.baryInt, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
     have hde : D.F P - (a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2)) =
         (a0 • (D.F P - D.F (s.vert 0).toE3) + a1 • (D.F P - D.F (s.vert 1).toE3) + a2 • (D.F P - D.F (s.vert 2).toE3)) +
         (a0 • (D.F (s.vert 0).toE3 - p (s.vert 0)) + a1 • (D.F (s.vert 1).toE3 - p (s.vert 1)) + a2 • (D.F (s.vert 2).toE3 - p (s.vert 2))) := by
       apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ha0']; ring)
     rw [hde]
     have hv_d : ∀ i : Fin 3, ‖(s.vert i).toE3 - P‖ <= 2 / (N : ℝ) := by
       intro i
       have hd : (s.vert i).toE3 - P = a0 • ((s.vert i).toE3 - (s.vert 0).toE3) +
           a1 • ((s.vert i).toE3 - (s.vert 1).toE3) + a2 • ((s.vert i).toE3 - (s.vert 2).toE3) := by
         rw [hP_eq]; apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ha0']; ring)
       rw [hd]
       have h0 : ‖a0 • ((s.vert i).toE3 - (s.vert 0).toE3)‖ <= a0 * (2 / (N : ℝ)) := by
         rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]; exact mul_le_mul_of_nonneg_left (htri_edge_le s i 0) ha0
       have h1 : ‖a1 • ((s.vert i).toE3 - (s.vert 1).toE3)‖ <= a1 * (2 / (N : ℝ)) := by
         rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha1]; exact mul_le_mul_of_nonneg_left (htri_edge_le s i 1) ha1
       have h2 : ‖a2 • ((s.vert i).toE3 - (s.vert 2).toE3)‖ <= a2 * (2 / (N : ℝ)) := by
         rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha2]; exact mul_le_mul_of_nonneg_left (htri_edge_le s i 2) ha2
       have hsum_2 : a0 * (2 / (N : ℝ)) + a1 * (2 / (N : ℝ)) + a2 * (2 / (N : ℝ)) = 2 / (N : ℝ) := by
         rw [<- add_mul, <- add_mul, hasum, one_mul]
       exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [h0, h1, h2, hsum_2]))
     have hf_i : ∀ i : Fin 3, ‖D.F P - D.F (s.vert i).toE3‖ <= 2 * L_F / (N : ℝ) := by
       intro i; rw [norm_sub_rev]
       have hfl := hF_lip P (s.vert i).toE3 hP_bd.1 hP_bd.2 (le_trans (hv_d i) h2N_lt)
       have hmul : L_F * (2 / (N : ℝ)) = 2 * L_F / (N : ℝ) := by ring
       nlinarith only [hfl, hmul, hv_d i, hLF_pos]
     have hpart1 : ‖a0 • (D.F P - D.F (s.vert 0).toE3) + a1 • (D.F P - D.F (s.vert 1).toE3) + a2 • (D.F P - D.F (s.vert 2).toE3)‖ <= 2 * L_F / (N : ℝ) := by
       have e0 : ‖a0 • (D.F P - D.F (s.vert 0).toE3)‖ <= a0 * (2 * L_F / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]; exact mul_le_mul_of_nonneg_left (hf_i 0) ha0
       have e1 : ‖a1 • (D.F P - D.F (s.vert 1).toE3)‖ <= a1 * (2 * L_F / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha1]; exact mul_le_mul_of_nonneg_left (hf_i 1) ha1
       have e2 : ‖a2 • (D.F P - D.F (s.vert 2).toE3)‖ <= a2 * (2 * L_F / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha2]; exact mul_le_mul_of_nonneg_left (hf_i 2) ha2
       have hsum_f : a0 * (2 * L_F / (N : ℝ)) + a1 * (2 * L_F / (N : ℝ)) + a2 * (2 * L_F / (N : ℝ)) = 2 * L_F / (N : ℝ) := by
         rw [<- add_mul, <- add_mul, hasum, one_mul]
       exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [e0, e1, e2, hsum_f]))
     have hpart2 : ‖a0 • (D.F (s.vert 0).toE3 - p (s.vert 0)) + a1 • (D.F (s.vert 1).toE3 - p (s.vert 1)) + a2 • (D.F (s.vert 2).toE3 - p (s.vert 2))‖ <= ε := by
       have e0 : ‖a0 • (D.F (s.vert 0).toE3 - p (s.vert 0))‖ <= a0 * ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) ha0
       have e1 : ‖a1 • (D.F (s.vert 1).toE3 - p (s.vert 1))‖ <= a1 * ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha1, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) ha1
       have e2 : ‖a2 • (D.F (s.vert 2).toE3 - p (s.vert 2))‖ <= a2 * ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha2, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) ha2
       have hsum_e : a0 * ε + a1 * ε + a2 * ε = ε := by rw [<- add_mul, <- add_mul, hasum, one_mul]
       exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [e0, e1, e2, hsum_e]))
     exact le_trans (norm_add_le _ _) (by linarith only [hpart1, hpart2])
   have h2 : ‖D.F Q - (b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2))‖ <= 2 * L_F / (N : ℝ) + ε := by
     have hb0' : b0 = 1 - b1 - b2 := by linarith only [hbsum]
     have hQ_eq : Q = b0 • (t.vert 0).toE3 + b1 • (t.vert 1).toE3 + b2 • (t.vert 2).toE3 := by
       apply e3_ext <;> simp only [Q, OctT.baryInt, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
     have hde : D.F Q - (b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2)) =
         (b0 • (D.F Q - D.F (t.vert 0).toE3) + b1 • (D.F Q - D.F (t.vert 1).toE3) + b2 • (D.F Q - D.F (t.vert 2).toE3)) +
         (b0 • (D.F (t.vert 0).toE3 - p (t.vert 0)) + b1 • (D.F (t.vert 1).toE3 - p (t.vert 1)) + b2 • (D.F (t.vert 2).toE3 - p (t.vert 2))) := by
       apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb0']; ring)
     rw [hde]
     have hv_d : ∀ i : Fin 3, ‖(t.vert i).toE3 - Q‖ <= 2 / (N : ℝ) := by
       intro i
       have hd : (t.vert i).toE3 - Q = b0 • ((t.vert i).toE3 - (t.vert 0).toE3) +
           b1 • ((t.vert i).toE3 - (t.vert 1).toE3) + b2 • ((t.vert i).toE3 - (t.vert 2).toE3) := by
         rw [hQ_eq]; apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb0']; ring)
       rw [hd]
       have h0 : ‖b0 • ((t.vert i).toE3 - (t.vert 0).toE3)‖ <= b0 * (2 / (N : ℝ)) := by
         rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left (htri_edge_le t i 0) hb0
       have h1 : ‖b1 • ((t.vert i).toE3 - (t.vert 1).toE3)‖ <= b1 * (2 / (N : ℝ)) := by
         rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb1]; exact mul_le_mul_of_nonneg_left (htri_edge_le t i 1) hb1
       have h2 : ‖b2 • ((t.vert i).toE3 - (t.vert 2).toE3)‖ <= b2 * (2 / (N : ℝ)) := by
         rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb2]; exact mul_le_mul_of_nonneg_left (htri_edge_le t i 2) hb2
       have hsum_2 : b0 * (2 / (N : ℝ)) + b1 * (2 / (N : ℝ)) + b2 * (2 / (N : ℝ)) = 2 / (N : ℝ) := by
         rw [<- add_mul, <- add_mul, hbsum, one_mul]
       exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [h0, h1, h2, hsum_2]))
     have hf_i : ∀ i : Fin 3, ‖D.F Q - D.F (t.vert i).toE3‖ <= 2 * L_F / (N : ℝ) := by
       intro i; rw [norm_sub_rev]
       have hfl := hF_lip Q (t.vert i).toE3 hQ_bd.1 hQ_bd.2 (le_trans (hv_d i) h2N_lt)
       have hmul : L_F * (2 / (N : ℝ)) = 2 * L_F / (N : ℝ) := by ring
       nlinarith only [hfl, hmul, hv_d i, hLF_pos]
     have hpart1 : ‖b0 • (D.F Q - D.F (t.vert 0).toE3) + b1 • (D.F Q - D.F (t.vert 1).toE3) + b2 • (D.F Q - D.F (t.vert 2).toE3)‖ <= 2 * L_F / (N : ℝ) := by
       have e0 : ‖b0 • (D.F Q - D.F (t.vert 0).toE3)‖ <= b0 * (2 * L_F / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_left (hf_i 0) hb0
       have e1 : ‖b1 • (D.F Q - D.F (t.vert 1).toE3)‖ <= b1 * (2 * L_F / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb1]; exact mul_le_mul_of_nonneg_left (hf_i 1) hb1
       have e2 : ‖b2 • (D.F Q - D.F (t.vert 2).toE3)‖ <= b2 * (2 * L_F / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb2]; exact mul_le_mul_of_nonneg_left (hf_i 2) hb2
       have hsum_f : b0 * (2 * L_F / (N : ℝ)) + b1 * (2 * L_F / (N : ℝ)) + b2 * (2 * L_F / (N : ℝ)) = 2 * L_F / (N : ℝ) := by
         rw [<- add_mul, <- add_mul, hbsum, one_mul]
       exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [e0, e1, e2, hsum_f]))
     have hpart2 : ‖b0 • (D.F (t.vert 0).toE3 - p (t.vert 0)) + b1 • (D.F (t.vert 1).toE3 - p (t.vert 1)) + b2 • (D.F (t.vert 2).toE3 - p (t.vert 2))‖ <= ε := by
       have e0 : ‖b0 • (D.F (t.vert 0).toE3 - p (t.vert 0))‖ <= b0 * ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) hb0
       have e1 : ‖b1 • (D.F (t.vert 1).toE3 - p (t.vert 1))‖ <= b1 * ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb1, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) hb1
       have e2 : ‖b2 • (D.F (t.vert 2).toE3 - p (t.vert 2))‖ <= b2 * ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb2, norm_sub_rev]; exact mul_le_mul_of_nonneg_left (le_of_lt (hp_close _)) hb2
       have hsum_e : b0 * ε + b1 * ε + b2 * ε = ε := by rw [<- add_mul, <- add_mul, hbsum, one_mul]
       exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [e0, e1, e2, hsum_e]))
     exact le_trans (norm_add_le _ _) (by linarith only [hpart1, hpart2])
   have hde : D.F P - D.F Q = (D.F P - (a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2))) -
       (D.F Q - (b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2))) := by rw [heq]; abel
   have h4 : 2 * L_F / (N : ℝ) + 2 * L_F / (N : ℝ) = 4 * L_F / (N : ℝ) := by ring
   have htr : ‖D.F P - D.F Q‖ <= 4 * L_F / (N : ℝ) + 2 * ε := by rw [hde]; exact le_trans (norm_sub_le _ _) (by linarith only [h1, h2, h4])
   have h4LF : 4 * L_F / (N : ℝ) <= c_sep / 100 := by
     have := (div_lt_iff₀ hcsep_pos).mp hN_LF
     rw [div_le_div_iff₀ hNr (by norm_num)]; linarith only [this]
   have h2ε : 2 * ε <= c_sep / 50 := by
     have : ε <= c_sep / 100 := hε_sep; linarith only [this]
   linarith only [htr, h4LF, h2ε, hcsep_pos]
 have hH_close_tri : ∀ (tri : OctT N) (c0 c1 c2 : ℝ),
     0 <= c0 -> 0 <= c1 -> 0 <= c2 -> c0 + c1 + c2 = 1 →
     let X := ((N : ℝ)⁻¹) • tri.baryInt c0 c1 c2
     (1 : ℝ) / 2 <= ‖X‖ -> ‖X‖ <= 1 -> |D.H X - h tri| <= 2 * L_H / (N : ℝ) := by
   intro tri c0 c1 c2 hc0 hc1 hc2 hcsum X hX1 hX2
   have hc0' : c0 = 1 - c1 - c2 := by linarith only [hcsum]
   have hX_eq : X = c0 • (tri.vert 0).toE3 + c1 • (tri.vert 1).toE3 + c2 • (tri.vert 2).toE3 := by
     apply e3_ext <;> simp only [X, OctT.baryInt, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
   have hv_d : ∀ i : Fin 3, ‖(tri.vert i).toE3 - X‖ <= 2 / (N : ℝ) := by
     intro i
     have hd : (tri.vert i).toE3 - X = c0 • ((tri.vert i).toE3 - (tri.vert 0).toE3) +
         c1 • ((tri.vert i).toE3 - (tri.vert 1).toE3) + c2 • ((tri.vert i).toE3 - (tri.vert 2).toE3) := by
       rw [hX_eq]; apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc0']; ring)
     rw [hd]
     have h0 : ‖c0 • ((tri.vert i).toE3 - (tri.vert 0).toE3)‖ <= c0 * (2 / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (htri_edge_le tri i 0) hc0
     have h1 : ‖c1 • ((tri.vert i).toE3 - (tri.vert 1).toE3)‖ <= c1 * (2 / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1]; exact mul_le_mul_of_nonneg_left (htri_edge_le tri i 1) hc1
     have h2 : ‖c2 • ((tri.vert i).toE3 - (tri.vert 2).toE3)‖ <= c2 * (2 / (N : ℝ)) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc2]; exact mul_le_mul_of_nonneg_left (htri_edge_le tri i 2) hc2
     have hsum_2 : c0 * (2 / (N : ℝ)) + c1 * (2 / (N : ℝ)) + c2 * (2 / (N : ℝ)) = 2 / (N : ℝ) := by
       rw [<- add_mul, <- add_mul, hcsum, one_mul]
     exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by linarith only [h0, h1, h2, hsum_2]))
   have hHi : ∀ i : Fin 3, |D.H X - D.H (tri.vert i).toE3| <= 2 * L_H / (N : ℝ) := by
     intro i; rw [abs_sub_comm]
     have hhl := hH_lip X (tri.vert i).toE3 hX1 hX2 (le_trans (hv_d i) h2N_lt)
     have hmul : L_H * (2 / (N : ℝ)) = 2 * L_H / (N : ℝ) := by ring
     nlinarith only [hhl, hmul, hv_d i, hLH_pos]
   rw [hh_def]
   have heq3 : D.H X - (D.H (tri.vert 0).toE3 + D.H (tri.vert 1).toE3 + D.H (tri.vert 2).toE3) / 3 =
       ((D.H X - D.H (tri.vert 0).toE3) + (D.H X - D.H (tri.vert 1).toE3) + (D.H X - D.H (tri.vert 2).toE3)) / 3 := by ring
   rw [heq3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
   have htr : |(D.H X - D.H (tri.vert 0).toE3) + (D.H X - D.H (tri.vert 1).toE3) + (D.H X - D.H (tri.vert 2).toE3)| ≤
       |D.H X - D.H (tri.vert 0).toE3| + |D.H X - D.H (tri.vert 1).toE3| + |D.H X - D.H (tri.vert 2).toE3| :=
     le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
   linarith only [htr, hHi 0, hHi 1, hHi 2]
 have hHP := hH_close_tri s a0 a1 a2 ha0 ha1 ha2 hasum hP_bd.1 hP_bd.2
 have hHQ := hH_close_tri t b0 b1 b2 hb0 hb1 hb2 hbsum hQ_bd.1 hQ_bd.2
 have h4LH : 4 * L_H / (N : ℝ) <= c_sep / 100 := by
   have := (div_lt_iff₀ hcsep_pos).mp hN_LH
   rw [div_le_div_iff₀ hNr (by norm_num)]; linarith only [this]
 have h4LH' : 2 * L_H / (N : ℝ) + 2 * L_H / (N : ℝ) = 4 * L_H / (N : ℝ) := by ring
 have htrH : |D.H P - D.H Q| <= |D.H P - h s| + |h s - h t| + |h t - D.H Q| := by
   have h1 := abs_add_le (D.H P - h s) (h s - D.H Q)
   have h2 := abs_add_le (h s - h t) (h t - D.H Q)
   rw [sub_add_sub_cancel] at h1 h2; linarith only [h1, h2]
 rw [abs_sub_comm (h t)] at htrH
 linarith only [hsep_PQ, hDF_small, htrH, hHP, hHQ, h4LH, h4LH', hcsep_pos]
lemma LiftedCtx.height_adj {D : LiftedData} (C : LiftedCtx D) (s : OctT C.N) (i : Fin 3) :
   |C.h s - C.h (s.oppTri i)| < (C.c_sep / 4) / 2 := by
 rcases C with ⟨M2, L_F, L_H, c_imm, c_ori, δ0, c_sep, η_N, N, ε, p, n, h,
   hM2_pos, hLF_pos, hLH_pos, hcimm_pos, hcori_pos, hδ0_pos, hcsep_pos, hηN_pos,
   hN3, hNpos, hNr, hε_pos, hLF_bd, hF_lip, hH_lip, hF_fd_lip, hF_taylor, hcimm_bd,
   hF_fd_scale, hF_fd_rad, hcori_bd, hδ0_12, hδ0_M2, hcsep_bd, hηN_half, hηN_ori,
   hN_100, hN_M2, hN_ori, hN_LF, hN_LH, hN_δ0, hε_imm, hε_ori, hε_sep,
   hp_even, hp_close, hn_def, hh_def, hgp_ne, hgp_ncol, hgp_ncop,
   htri_edge_le, h2N_lt, hN_tri_close⟩
 dsimp only at s ⊢
 set v := (s.edge i).1
 have hv_s : ∃ k : Fin 3, s.vert k = v := by
   fin_cases i; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
 have hv_t : ∃ k : Fin 3, (s.oppTri i).vert k = v := by
   have hed := OctT.opp_edge s i
   have hv2 : ((s.oppTri i).edge (s.oppIdx i)).2 = v := by rw [hed]
   revert hv2; generalize (s.oppIdx i) = idx; intro hv2
   fin_cases idx; exact ⟨1, hv2⟩; exact ⟨2, hv2⟩; exact ⟨0, hv2⟩
 obtain ⟨ks, hks⟩ := hv_s
 obtain ⟨kt, hkt⟩ := hv_t
 have hv_bd := OctV.norm_toE3_bounds hNpos v
 have hHs : |h s - D.H v.toE3| <= 2 * L_H / (N : ℝ) := by
   have hi : ∀ k : Fin 3, |D.H (s.vert k).toE3 - D.H v.toE3| <= 2 * L_H / (N : ℝ) := by
     intro k; rw [<- hks]
     have hhl := hH_lip (s.vert ks).toE3 (s.vert k).toE3
       (by rw [hks]; exact hv_bd.1) (by rw [hks]; exact hv_bd.2) (le_trans (htri_edge_le s k ks) h2N_lt)
     have hmul : L_H * (2 / (N : ℝ)) = 2 * L_H / (N : ℝ) := by ring
     nlinarith only [hhl, hmul, htri_edge_le s k ks, hLH_pos]
   rw [hh_def]
   have heq3 : (D.H (s.vert 0).toE3 + D.H (s.vert 1).toE3 + D.H (s.vert 2).toE3) / 3 - D.H v.toE3 =
       ((D.H (s.vert 0).toE3 - D.H v.toE3) + (D.H (s.vert 1).toE3 - D.H v.toE3) + (D.H (s.vert 2).toE3 - D.H v.toE3)) / 3 := by ring
   rw [heq3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
   have htr : |(D.H (s.vert 0).toE3 - D.H v.toE3) + (D.H (s.vert 1).toE3 - D.H v.toE3) + (D.H (s.vert 2).toE3 - D.H v.toE3)| ≤
       |D.H (s.vert 0).toE3 - D.H v.toE3| + |D.H (s.vert 1).toE3 - D.H v.toE3| + |D.H (s.vert 2).toE3 - D.H v.toE3| :=
     le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
   linarith only [htr, hi 0, hi 1, hi 2]
 have hHt : |h (s.oppTri i) - D.H v.toE3| <= 2 * L_H / (N : ℝ) := by
   have hi : ∀ k : Fin 3, |D.H ((s.oppTri i).vert k).toE3 - D.H v.toE3| <= 2 * L_H / (N : ℝ) := by
     intro k; rw [<- hkt]
     have hhl := hH_lip ((s.oppTri i).vert kt).toE3 ((s.oppTri i).vert k).toE3
       (by rw [hkt]; exact hv_bd.1) (by rw [hkt]; exact hv_bd.2) (le_trans (htri_edge_le (s.oppTri i) k kt) h2N_lt)
     have hmul : L_H * (2 / (N : ℝ)) = 2 * L_H / (N : ℝ) := by ring
     nlinarith only [hhl, hmul, htri_edge_le (s.oppTri i) k kt, hLH_pos]
   rw [hh_def]
   have heq3 : (D.H ((s.oppTri i).vert 0).toE3 + D.H ((s.oppTri i).vert 1).toE3 + D.H ((s.oppTri i).vert 2).toE3) / 3 - D.H v.toE3 =
       ((D.H ((s.oppTri i).vert 0).toE3 - D.H v.toE3) + (D.H ((s.oppTri i).vert 1).toE3 - D.H v.toE3) + (D.H ((s.oppTri i).vert 2).toE3 - D.H v.toE3)) / 3 := by ring
   rw [heq3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
   have htr : |(D.H ((s.oppTri i).vert 0).toE3 - D.H v.toE3) + (D.H ((s.oppTri i).vert 1).toE3 - D.H v.toE3) + (D.H ((s.oppTri i).vert 2).toE3 - D.H v.toE3)| ≤
       |D.H ((s.oppTri i).vert 0).toE3 - D.H v.toE3| + |D.H ((s.oppTri i).vert 1).toE3 - D.H v.toE3| + |D.H ((s.oppTri i).vert 2).toE3 - D.H v.toE3| :=
     le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
   linarith only [htr, hi 0, hi 1, hi 2]
 have h4LH : 4 * L_H / (N : ℝ) < c_sep / 8 := by
   have := (div_lt_iff₀ hcsep_pos).mp hN_LH
   rw [div_lt_div_iff₀ hNr (by norm_num)]; linarith only [this, hLH_pos]
 have h4LH' : 2 * L_H / (N : ℝ) + 2 * L_H / (N : ℝ) = 4 * L_H / (N : ℝ) := by ring
 have htr := abs_sub_le (h s) (D.H v.toE3) (h (s.oppTri i))
 rw [abs_sub_comm (D.H v.toE3)] at htr
 linarith only [htr, hHs, hHt, h4LH, h4LH']
lemma OctT.box_inj {N : ℕ} {s t : OctT N} (h : s.box = t.box) : s = t := by
 rcases s with ⟨sx1, sy1, sz1, k1, u1, v1, huv1⟩
 rcases t with ⟨sx2, sy2, sz2, k2, u2, v2, huv2⟩
 simp only [OctT.box, Prod.mk.injEq] at h
 rcases h with ⟨h1, h2, h3⟩
 have hsx : sx1 = sx2 := by cases sx1 <;> cases sx2 <;> simp at h1 <;> first | rfl | omega
 have hsy : sy1 = sy2 := by cases sy1 <;> cases sy2 <;> simp at h2 <;> first | rfl | omega
 have hsz : sz1 = sz2 := by cases sz1 <;> cases sz2 <;> simp at h3 <;> first | rfl | omega
 subst hsx; subst hsy; subst hsz
 have hu : u1 = u2 := by cases sx1 <;> simp at h1 <;> omega
 have hv : v1 = v2 := by cases sy1 <;> simp at h2 <;> omega
 subst hu; subst hv
 have hk : k1 = k2 := by
   cases k1 <;> cases k2 <;> cases sz1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at huv1 huv2 h3 <;> first | rfl | omega
 subst hk; rfl
lemma OctT.exists_vert_not_mem {N : ℕ} {s t : OctT N} (hne : s ≠ t) :
   ∃ i : Fin 3, ∀ j : Fin 3, t.vert j ≠ s.vert i := by
 by_contra hall; push Not at hall
 have hbox_eq : s.box = t.box := by
   have hsp := OctT.box_spanned s
   have hv_t : ∀ i : Fin 3, ((s.vert i).a = t.box.1 \/ (s.vert i).a = t.box.1 + 1) ∧
       ((s.vert i).b = t.box.2.1 \/ (s.vert i).b = t.box.2.1 + 1) ∧
       ((s.vert i).c = t.box.2.2 \/ (s.vert i).c = t.box.2.2 + 1) := by
     intro i; obtain ⟨j, hj⟩ := hall i; rw [<- hj]; exact OctT.vert_in_box t j
   have h1 : s.box.1 = t.box.1 := by
     obtain ⟨i1, i2, hi1, hi2⟩ := hsp.1
     have ha1 := (hv_t i1).1; have ha2 := (hv_t i2).1; omega
   have h2 : s.box.2.1 = t.box.2.1 := by
     obtain ⟨i1, i2, hi1, hi2⟩ := hsp.2.1
     have hb1 := (hv_t i1).2.1; have hb2 := (hv_t i2).2.1; omega
   have h3 : s.box.2.2 = t.box.2.2 := by
     obtain ⟨i1, i2, hi1, hi2⟩ := hsp.2.2
     have hc1 := (hv_t i1).2.2; have hc2 := (hv_t i2).2.2; omega
   exact Prod.ext h1 (Prod.ext h2 h3)
 exact hne (OctT.box_inj hbox_eq)
set_option maxHeartbeats 600000 in
lemma LiftedCtx.shifted_tri_point_disj {D : LiftedData} (C : LiftedCtx D)
   (s t : OctT C.N) (i0 j0 : Fin 3) (hne : s ≠ t) (hshared : s.vert i0 = t.vert j0)
   (a0 a1 a2 b0 b1 b2 r : ℝ)
   (ha0 : 0 <= a0) (ha1 : 0 <= a1) (ha2 : 0 <= a2) (hasum : a0 + a1 + a2 = 1)
   (hb0 : 0 <= b0) (hb1 : 0 <= b1) (hb2 : 0 <= b2) (hbsum : b0 + b1 + b2 = 1)
   (hcond : r ≠ 0 \/ (0 < a0 /\ 0 < a1 /\ 0 < a2)) :
   (a0 • C.p (s.vert 0) + a1 • C.p (s.vert 1) + a2 • C.p (s.vert 2) + r • C.n (s.vert i0)) ≠
   (b0 • C.p (t.vert 0) + b1 • C.p (t.vert 1) + b2 • C.p (t.vert 2)) := by
 intro heq
 have hpl_cone_lower := C.pl_cone_lower
 rcases C with ⟨M2, L_F, L_H, c_imm, c_ori, δ0, c_sep, η_N, N, ε, p, n, h,
   hM2_pos, hLF_pos, hLH_pos, hcimm_pos, hcori_pos, hδ0_pos, hcsep_pos, hηN_pos,
   hN3, hNpos, hNr, hε_pos, hLF_bd, hF_lip, hH_lip, hF_fd_lip, hF_taylor, hcimm_bd,
   hF_fd_scale, hF_fd_rad, hcori_bd, hδ0_12, hδ0_M2, hcsep_bd, hηN_half, hηN_ori,
   hN_100, hN_M2, hN_ori, hN_LF, hN_LH, hN_δ0, hε_imm, hε_ori, hε_sep,
   hp_even, hp_close, hn_def, hh_def, hgp_ne, hgp_ncol, hgp_ncop,
   htri_edge_le, h2N_lt, hN_tri_close⟩
 dsimp only at s t hne hshared heq hpl_cone_lower ⊢
 have htri_l1 := octT_tri_l1 hNpos
 set a := s.vert i0
 have ha_bd := OctV.norm_toE3_bounds hNpos a
 have hna_norm : ‖n a‖ = 1 := by rw [hn_def a]; exact D.N_unit _ (OctV.toS2_mem hNpos a)
 have hin_each : ∀ X : OctV N, ‖X.toE3 - a.toE3‖ <= 2 / (N : ℝ) →
     |inner ℝ (p X - p a) (n a)| <= 3 * c_imm / (1000 * (N : ℝ)) := by
   intro X hX
   have horth : inner ℝ (fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a) = 0 := by
     have ha_pos : 0 < ‖a.toE3‖ := by linarith only [ha_bd.1]
     have haS2_ne : a.toS2 hNpos ≠ 0 := fun h => by
       have := OctV.toS2_mem hNpos a; rw [h, mem_S2_iff] at this; norm_num at this
     have hsc := hF_fd_scale ‖a.toE3‖ ha_pos (a.toS2 hNpos) haS2_ne
     have hsm : ‖a.toE3‖ • a.toS2 hNpos = a.toE3 := by
       dsimp [OctV.toS2]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ha_pos), one_smul]
     rw [hsm] at hsc
     have h0 : inner ℝ (n a) (fderiv ℝ D.F (a.toS2 hNpos) (X.toE3 - a.toE3)) = 0 := by
       rw [hn_def a]; exact D.N_orth _ (OctV.toS2_mem hNpos a) _
     rw [real_inner_comm, hsc, ContinuousLinearMap.smul_apply, inner_smul_right, h0, mul_zero]
   have hsub : inner ℝ (p X - p a) (n a) =
       inner ℝ ((p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a) := by
     rw [inner_sub_left (p X - p a), horth, sub_zero]
   rw [hsub]
   have h1 := abs_real_inner_le_norm ((p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a)
   rw [hna_norm, mul_one] at h1
   have hde : (p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3) =
       (p X - D.F X.toE3) - (p a - D.F a.toE3) + (D.F X.toE3 - D.F a.toE3 - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) := by abel
   have h1' : |inner ℝ ((p X - p a) - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3)) (n a)| ≤
       ‖(p X - D.F X.toE3) - (p a - D.F a.toE3) + (D.F X.toE3 - D.F a.toE3 - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3))‖ := by
     rw [<- hde]; exact h1
   have ht := hF_taylor a.toE3 X.toE3 ha_bd.1 ha_bd.2 (le_trans hX h2N_lt)
   have ht' : M2 * ‖X.toE3 - a.toE3‖ ^ 2 <= 4 * M2 / (N : ℝ) ^ 2 := by
     have hsq : ‖X.toE3 - a.toE3‖ ^ 2 <= 4 / (N : ℝ) ^ 2 := by
       have h2 : (2 / (N : ℝ)) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
       nlinarith only [hX, norm_nonneg (X.toE3 - a.toE3), h2]
     calc M2 * ‖X.toE3 - a.toE3‖ ^ 2 <= M2 * (4 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hM2_pos)
       _ = 4 * M2 / (N : ℝ) ^ 2 := by ring
   have htr : ‖(p X - D.F X.toE3) - (p a - D.F a.toE3) +
       (D.F X.toE3 - D.F a.toE3 - fderiv ℝ D.F a.toE3 (X.toE3 - a.toE3))‖ ≤
       ‖p X - D.F X.toE3‖ + ‖p a - D.F a.toE3‖ + M2 * ‖X.toE3 - a.toE3‖ ^ 2 :=
     le_trans (norm_add_le _ _) (add_le_add (norm_sub_le _ _) ht)
   have herr_sm : 4 * M2 / (N : ℝ) ^ 2 + 2 * ε <= 3 * c_imm / (1000 * (N : ℝ)) := by
     have h1m : 4 * M2 / (N : ℝ) ^ 2 <= 2 * c_imm / (1000 * (N : ℝ)) := by
       have hNM := (div_lt_iff₀ hcimm_pos).mp hN_M2
       rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hNM, hNr]
     have h2m : 2 * ε <= c_imm / (1000 * (N : ℝ)) := by
       have hε1 : ε <= c_imm / (2000 * (N : ℝ)) := hε_imm
       have : 2 * (c_imm / (2000 * (N : ℝ))) = c_imm / (1000 * (N : ℝ)) := by ring
       linarith only [hε1, this]
     have h3m : 2 * c_imm / (1000 * (N : ℝ)) + c_imm / (1000 * (N : ℝ)) = 3 * c_imm / (1000 * (N : ℝ)) := by ring
     linarith only [h1m, h2m, h3m]
   linarith only [h1', htr, ht', hp_close X, hp_close a, herr_sm]
 have hcore_zero : ∀ (U1 U2 V1 V2 : OctV N) (c1 c2 d1 d2 sgn : ℝ),
     0 <= c1 -> 0 <= c2 -> 0 <= d1 -> 0 <= d2 -> |sgn| = 1 →
     ‖U1.toE3 - a.toE3‖ <= 2 / (N : ℝ) -> ‖U2.toE3 - a.toE3‖ <= 2 / (N : ℝ) →
     ‖V1.toE3 - a.toE3‖ <= 2 / (N : ℝ) -> ‖V2.toE3 - a.toE3‖ <= 2 / (N : ℝ) →
     (c1 • (p U1 - p a) + c2 • (p U2 - p a)) - (d1 • (p V1 - p a) + d2 • (p V2 - p a)) = (sgn * r) • n a →
     c_imm / (48 * (N : ℝ)) * (c1 + c2 + d1 + d2) ≤
       ‖(c1 • (p U1 - p a) + c2 • (p U2 - p a)) - (d1 • (p V1 - p a) + d2 • (p V2 - p a))‖ →
     r = 0 /\ c1 + c2 + d1 + d2 = 0 := by
   intro U1 U2 V1 V2 c1 c2 d1 d2 sgn hc1 hc2 hd1 hd2 hsgn hU1 hU2 hV1 hV2 hveq hlow
   set S := c1 + c2 + d1 + d2
   have hnorm : ‖(sgn * r) • n a‖ = |r| := by
     rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn, one_mul, hna_norm, mul_one]
   rw [hveq, hnorm] at hlow
   have hin_rhs : |inner ℝ ((sgn * r) • n a) (n a)| = |r| := by
     rw [inner_smul_left, real_inner_self_eq_norm_sq, hna_norm]
     simp only [conj_trivial, one_pow, mul_one, abs_mul, hsgn, one_mul]
   have hin_lhs : |inner ℝ ((c1 • (p U1 - p a) + c2 • (p U2 - p a)) -
       (d1 • (p V1 - p a) + d2 • (p V2 - p a))) (n a)| <= 3 * c_imm / (1000 * (N : ℝ)) * S := by
     rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
       inner_smul_left, inner_smul_left]
     simp only [conj_trivial]
     have e1 : |c1 * inner ℝ (p U1 - p a) (n a)| <= c1 * (3 * c_imm / (1000 * (N : ℝ))) := by
       rw [abs_mul, abs_of_nonneg hc1]; exact mul_le_mul_of_nonneg_left (hin_each U1 hU1) hc1
     have e2 : |c2 * inner ℝ (p U2 - p a) (n a)| <= c2 * (3 * c_imm / (1000 * (N : ℝ))) := by
       rw [abs_mul, abs_of_nonneg hc2]; exact mul_le_mul_of_nonneg_left (hin_each U2 hU2) hc2
     have e3 : |d1 * inner ℝ (p V1 - p a) (n a)| <= d1 * (3 * c_imm / (1000 * (N : ℝ))) := by
       rw [abs_mul, abs_of_nonneg hd1]; exact mul_le_mul_of_nonneg_left (hin_each V1 hV1) hd1
     have e4 : |d2 * inner ℝ (p V2 - p a) (n a)| <= d2 * (3 * c_imm / (1000 * (N : ℝ))) := by
       rw [abs_mul, abs_of_nonneg hd2]; exact mul_le_mul_of_nonneg_left (hin_each V2 hV2) hd2
     have hsm : c1 * (3 * c_imm / (1000 * (N : ℝ))) + c2 * (3 * c_imm / (1000 * (N : ℝ))) +
         (d1 * (3 * c_imm / (1000 * (N : ℝ))) + d2 * (3 * c_imm / (1000 * (N : ℝ)))) =
         3 * c_imm / (1000 * (N : ℝ)) * S := by dsimp [S]; ring
     exact le_trans (abs_sub _ _) (le_trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)) (by linarith only [e1, e2, e3, e4, hsm]))
   rw [hveq, hin_rhs] at hin_lhs
   have hS_nn : 0 <= S := by dsimp [S]; linarith only [hc1, hc2, hd1, hd2]
   have hcoeff_lt : 3 * c_imm / (1000 * (N : ℝ)) < c_imm / (48 * (N : ℝ)) := by
     rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hcimm_pos, hNr]
   have hS0 : S = 0 := by
     by_contra hSne
     have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hSne)
     have h1 : 3 * c_imm / (1000 * (N : ℝ)) * S < c_imm / (48 * (N : ℝ)) * S :=
       mul_lt_mul_of_pos_right hcoeff_lt hSpos
     linarith only [hlow, hin_lhs, h1]
   have hr0 : r = 0 := by
     have : |r| <= 0 := by rw [hS0, mul_zero] at hin_lhs; exact hin_lhs
     exact abs_eq_zero.mp (le_antisymm this (abs_nonneg r))
   exact ⟨hr0, hS0⟩
 obtain ⟨i1, i2, hi1, hi2, hi12⟩ := fin3_compl i0
 obtain ⟨j1, j2, hj1, hj2, hj12⟩ := fin3_compl j0
 let ca : Fin 3 -> ℝ := fun k => match k with | 0 => a0 | 1 => a1 | 2 => a2
 let cb : Fin 3 -> ℝ := fun k => match k with | 0 => b0 | 1 => b1 | 2 => b2
 have hca_nn : ∀ k, 0 <= ca k := fun k => by fin_cases k <;> assumption
 have hcb_nn : ∀ k, 0 <= cb k := fun k => by fin_cases k <;> assumption
 have hca_pos : (0 < a0 /\ 0 < a1 /\ 0 < a2) -> ∀ k : Fin 3, 0 < ca k := fun ⟨h0, h1, h2⟩ k => by
   fin_cases k <;> assumption
 have hmatch_s : ∀ k : Fin 3, (match k with | 0 => p (s.vert 0) | 1 => p (s.vert 1) | 2 => p (s.vert 2)) = p (s.vert k) := by
   intro k; fin_cases k <;> rfl
 have hmatch_t : ∀ k : Fin 3, (match k with | 0 => p (t.vert 0) | 1 => p (t.vert 1) | 2 => p (t.vert 2)) = p (t.vert k) := by
   intro k; fin_cases k <;> rfl
 have hs_eq : a0 • p (s.vert 0) + a1 • p (s.vert 1) + a2 • p (s.vert 2) =
     p a + ca i1 • (p (s.vert i1) - p a) + ca i2 • (p (s.vert i2) - p a) := by
   have h1 := tri_bary_center (p (s.vert 0)) (p (s.vert 1)) (p (s.vert 2)) a0 a1 a2 hasum i0 i1 i2 hi1 hi2 hi12
   simpa only [hmatch_s] using h1
 have ht_eq : b0 • p (t.vert 0) + b1 • p (t.vert 1) + b2 • p (t.vert 2) =
     p a + cb j1 • (p (t.vert j1) - p a) + cb j2 • (p (t.vert j2) - p a) := by
   have h1 := tri_bary_center (p (t.vert 0)) (p (t.vert 1)) (p (t.vert 2)) b0 b1 b2 hbsum j0 j1 j2 hj1 hj2 hj12
   simpa only [hmatch_t, <- hshared] using h1
 rw [hs_eq, ht_eq] at heq
 have hedge_case : ∀ (k1 k2 m1 m2 : Fin 3),
     k1 ≠ i0 -> k2 ≠ i0 -> k1 ≠ k2 -> m1 ≠ j0 -> m2 ≠ j0 -> m1 ≠ m2 →
     s.vert k1 = t.vert m1 -> (∀ j : Fin 3, t.vert j ≠ s.vert k2) -> (∀ i : Fin 3, s.vert i ≠ t.vert m2) →
     (ca k1 • (p (s.vert k1) - p a) + ca k2 • (p (s.vert k2) - p a)) -
     (cb m1 • (p (t.vert m1) - p a) + cb m2 • (p (t.vert m2) - p a)) = (-1 * r) • n a -> False := by
   intro k1 k2 m1 m2 hk1 hk2 hk12 hm1 hm2 hm12 hsh1 hnot_s hnot_t hdiff
   by_cases hle : ca k1 <= cb m1
   · have hveq : (ca k2 • (p (s.vert k2) - p a) + (0 : ℝ) • (p (s.vert k1) - p a)) -
         ((cb m1 - ca k1) • (p (t.vert m1) - p a) + cb m2 • (p (t.vert m2) - p a)) = (-1 * r) • n a := by
       rw [<- hsh1] at hdiff ⊢
       have h0 := congrArg (fun v : E3 => v 0) hdiff
       have h1 := congrArg (fun v : E3 => v 1) hdiff
       have h2 := congrArg (fun v : E3 => v 2) hdiff
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
       apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; first | linarith only [h0] | linarith only [h1] | linarith only [h2])
     have hcone_int := OctT.edge_triangle_cone_bound s t i0 k2 k1 j0 m1 m2 hk2 hk1 hk12.symm hm1 hm2 hm12
       hshared hnot_s (hca_nn k2) (sub_nonneg.mpr hle) (hcb_nn m2)
     have hcone_e3 : (1 : ℝ) / 12 * (ca k2 + 0 + (cb m1 - ca k1) + cb m2) / (N : ℝ) ≤
         ‖(ca k2 • ((s.vert k2).toE3 - a.toE3) + (0 : ℝ) • ((s.vert k1).toE3 - a.toE3)) -
          ((cb m1 - ca k1) • ((t.vert m1).toE3 - a.toE3) + cb m2 • ((t.vert m2).toE3 - a.toE3))‖ := by
       have hsc : (ca k2 • ((s.vert k2).toE3 - a.toE3) + (0 : ℝ) • ((s.vert k1).toE3 - a.toE3)) -
           ((cb m1 - ca k1) • ((t.vert m1).toE3 - a.toE3) + cb m2 • ((t.vert m2).toE3 - a.toE3)) =
           ((N : ℝ)⁻¹) • (ca k2 • ((s.vert k2).toIntE3 - (s.vert i0).toIntE3) -
             ((cb m1 - ca k1) • ((t.vert m1).toIntE3 - (t.vert j0).toIntE3) + cb m2 • ((t.vert m2).toIntE3 - (t.vert j0).toIntE3))) := by
         rw [<- hshared]; apply e3_ext <;> simp only [a, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
       rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div, add_zero]
       exact div_le_div_of_nonneg_right hcone_int (le_of_lt hNr)
     have hlow := hpl_cone_lower a (s.vert k2) (s.vert k1) (t.vert m1) (t.vert m2) (ca k2) 0 (cb m1 - ca k1) (cb m2)
       (htri_edge_le s k2 i0) (htri_edge_le s k1 i0) (by rw [hshared]; exact htri_edge_le t m1 j0) (by rw [hshared]; exact htri_edge_le t m2 j0)
       (hca_nn k2) le_rfl (sub_nonneg.mpr hle) (hcb_nn m2) hcone_e3
       (fun sc hsc hl _ => htri_l1 s i0 k2 k1 (ca k2 / sc) (0 / sc) hk2 hk1 hk12.symm
         (div_nonneg (hca_nn k2) (le_of_lt hsc)) (by simp)
         (by simp only [zero_div, add_zero]; exact (div_le_one hsc).mpr (by linarith only [hl])))
       (fun sc hsc _ hm => by
         rw [hshared]
         exact htri_l1 t j0 m1 m2 ((cb m1 - ca k1) / sc) (cb m2 / sc) hm1 hm2 hm12
           (div_nonneg (sub_nonneg.mpr hle) (le_of_lt hsc)) (div_nonneg (hcb_nn m2) (le_of_lt hsc))
           (by rw [<- add_div]; exact (div_le_one hsc).mpr hm))
     obtain ⟨hr0, hS0⟩ := hcore_zero (s.vert k2) (s.vert k1) (t.vert m1) (t.vert m2) (ca k2) 0 (cb m1 - ca k1) (cb m2) (-1)
       (hca_nn k2) le_rfl (sub_nonneg.mpr hle) (hcb_nn m2) (by norm_num)
       (htri_edge_le s k2 i0) (htri_edge_le s k1 i0) (by rw [hshared]; exact htri_edge_le t m1 j0) (by rw [hshared]; exact htri_edge_le t m2 j0)
       hveq hlow
     rcases hcond with hne0 | hpos
     · exact hne0 hr0
     · linarith only [hS0, hca_pos hpos k2, hle, hcb_nn m2]
   · push Not at hle
     have hveq : (cb m2 • (p (t.vert m2) - p a) + (0 : ℝ) • (p (t.vert m1) - p a)) -
         ((ca k1 - cb m1) • (p (s.vert k1) - p a) + ca k2 • (p (s.vert k2) - p a)) = (1 * r) • n a := by
       rw [<- hsh1] at hdiff ⊢
       have h0 := congrArg (fun v : E3 => v 0) hdiff
       have h1 := congrArg (fun v : E3 => v 1) hdiff
       have h2 := congrArg (fun v : E3 => v 2) hdiff
       simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
       apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; first | linarith only [h0] | linarith only [h1] | linarith only [h2])
     have hcone_int := OctT.edge_triangle_cone_bound t s j0 m2 m1 i0 k1 k2 hm2 hm1 hm12.symm hk1 hk2 hk12
       hshared.symm hnot_t (hcb_nn m2) (sub_nonneg.mpr (le_of_lt hle)) (hca_nn k2)
     have hcone_e3 : (1 : ℝ) / 12 * (cb m2 + 0 + (ca k1 - cb m1) + ca k2) / (N : ℝ) ≤
         ‖(cb m2 • ((t.vert m2).toE3 - a.toE3) + (0 : ℝ) • ((t.vert m1).toE3 - a.toE3)) -
          ((ca k1 - cb m1) • ((s.vert k1).toE3 - a.toE3) + ca k2 • ((s.vert k2).toE3 - a.toE3))‖ := by
       have hsc : (cb m2 • ((t.vert m2).toE3 - a.toE3) + (0 : ℝ) • ((t.vert m1).toE3 - a.toE3)) -
           ((ca k1 - cb m1) • ((s.vert k1).toE3 - a.toE3) + ca k2 • ((s.vert k2).toE3 - a.toE3)) =
           ((N : ℝ)⁻¹) • (cb m2 • ((t.vert m2).toIntE3 - (t.vert j0).toIntE3) -
             ((ca k1 - cb m1) • ((s.vert k1).toIntE3 - (s.vert i0).toIntE3) + ca k2 • ((s.vert k2).toIntE3 - (s.vert i0).toIntE3))) := by
         rw [<- hshared]; apply e3_ext <;> simp only [a, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
       rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div, add_zero]
       exact div_le_div_of_nonneg_right hcone_int (le_of_lt hNr)
     have hlow := hpl_cone_lower a (t.vert m2) (t.vert m1) (s.vert k1) (s.vert k2) (cb m2) 0 (ca k1 - cb m1) (ca k2)
       (by rw [hshared]; exact htri_edge_le t m2 j0) (by rw [hshared]; exact htri_edge_le t m1 j0) (htri_edge_le s k1 i0) (htri_edge_le s k2 i0)
       (hcb_nn m2) le_rfl (sub_nonneg.mpr (le_of_lt hle)) (hca_nn k2) hcone_e3
       (fun sc hsc hl _ => by
         rw [hshared]
         exact htri_l1 t j0 m2 m1 (cb m2 / sc) (0 / sc) hm2 hm1 hm12.symm
           (div_nonneg (hcb_nn m2) (le_of_lt hsc)) (by simp)
           (by simp only [zero_div, add_zero]; exact (div_le_one hsc).mpr (by linarith only [hl])))
       (fun sc hsc _ hm => htri_l1 s i0 k1 k2 ((ca k1 - cb m1) / sc) (ca k2 / sc) hk1 hk2 hk12
         (div_nonneg (sub_nonneg.mpr (le_of_lt hle)) (le_of_lt hsc)) (div_nonneg (hca_nn k2) (le_of_lt hsc))
         (by rw [<- add_div]; exact (div_le_one hsc).mpr hm))
     obtain ⟨hr0, hS0⟩ := hcore_zero (t.vert m2) (t.vert m1) (s.vert k1) (s.vert k2) (cb m2) 0 (ca k1 - cb m1) (ca k2) 1
       (hcb_nn m2) le_rfl (sub_nonneg.mpr (le_of_lt hle)) (hca_nn k2) (by norm_num)
       (by rw [hshared]; exact htri_edge_le t m2 j0) (by rw [hshared]; exact htri_edge_le t m1 j0) (htri_edge_le s k1 i0) (htri_edge_le s k2 i0)
       hveq hlow
     rcases hcond with hne0 | hpos
     · exact hne0 hr0
     · linarith only [hS0, hca_pos hpos k2, hle, hcb_nn m2]
 have hdiff0 : (ca i1 • (p (s.vert i1) - p a) + ca i2 • (p (s.vert i2) - p a)) -
     (cb j1 • (p (t.vert j1) - p a) + cb j2 • (p (t.vert j2) - p a)) = (-1 * r) • n a := by
   have h0 := congrArg (fun v : E3 => v 0) heq
   have h1 := congrArg (fun v : E3 => v 1) heq
   have h2 := congrArg (fun v : E3 => v 2) heq
   simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
   apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
 by_cases honly : ∀ i j : Fin 3, s.vert i = t.vert j -> s.vert i = a
 · have hcone_int := OctT.vertex_sharing_cone_bound s t i0 i1 i2 j0 j1 j2 hi1 hi2 hi12 hj1 hj2 hj12
     hshared honly (hca_nn i1) (hca_nn i2) (hcb_nn j1) (hcb_nn j2)
   have hcone_e3 : (1 : ℝ) / 12 * (ca i1 + ca i2 + cb j1 + cb j2) / (N : ℝ) ≤
       ‖(ca i1 • ((s.vert i1).toE3 - a.toE3) + ca i2 • ((s.vert i2).toE3 - a.toE3)) -
        (cb j1 • ((t.vert j1).toE3 - a.toE3) + cb j2 • ((t.vert j2).toE3 - a.toE3))‖ := by
     have hsc : (ca i1 • ((s.vert i1).toE3 - a.toE3) + ca i2 • ((s.vert i2).toE3 - a.toE3)) -
         (cb j1 • ((t.vert j1).toE3 - a.toE3) + cb j2 • ((t.vert j2).toE3 - a.toE3)) =
         ((N : ℝ)⁻¹) • ((ca i1 • ((s.vert i1).toIntE3 - (s.vert i0).toIntE3) + ca i2 • ((s.vert i2).toIntE3 - (s.vert i0).toIntE3)) -
           (cb j1 • ((t.vert j1).toIntE3 - (t.vert j0).toIntE3) + cb j2 • ((t.vert j2).toIntE3 - (t.vert j0).toIntE3))) := by
       rw [<- hshared]; apply e3_ext <;> simp only [a, OctV.toE3_eq_inv_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
     rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div]
     exact div_le_div_of_nonneg_right hcone_int (le_of_lt hNr)
   have hlow := hpl_cone_lower a (s.vert i1) (s.vert i2) (t.vert j1) (t.vert j2) (ca i1) (ca i2) (cb j1) (cb j2)
     (htri_edge_le s i1 i0) (htri_edge_le s i2 i0) (by rw [hshared]; exact htri_edge_le t j1 j0) (by rw [hshared]; exact htri_edge_le t j2 j0)
     (hca_nn i1) (hca_nn i2) (hcb_nn j1) (hcb_nn j2) hcone_e3
     (fun sc hsc hl _ => htri_l1 s i0 i1 i2 (ca i1 / sc) (ca i2 / sc) hi1 hi2 hi12
       (div_nonneg (hca_nn i1) (le_of_lt hsc)) (div_nonneg (hca_nn i2) (le_of_lt hsc))
       (by rw [<- add_div]; exact (div_le_one hsc).mpr hl))
     (fun sc hsc _ hm => by
       rw [hshared]
       exact htri_l1 t j0 j1 j2 (cb j1 / sc) (cb j2 / sc) hj1 hj2 hj12
         (div_nonneg (hcb_nn j1) (le_of_lt hsc)) (div_nonneg (hcb_nn j2) (le_of_lt hsc))
         (by rw [<- add_div]; exact (div_le_one hsc).mpr hm))
   obtain ⟨hr0, hS0⟩ := hcore_zero (s.vert i1) (s.vert i2) (t.vert j1) (t.vert j2) (ca i1) (ca i2) (cb j1) (cb j2) (-1)
     (hca_nn i1) (hca_nn i2) (hcb_nn j1) (hcb_nn j2) (by norm_num)
     (htri_edge_le s i1 i0) (htri_edge_le s i2 i0) (by rw [hshared]; exact htri_edge_le t j1 j0) (by rw [hshared]; exact htri_edge_le t j2 j0)
     hdiff0 hlow
   rcases hcond with hne0 | hpos
   · exact hne0 hr0
   · linarith only [hS0, hca_pos hpos i1, hca_nn i2, hcb_nn j1, hcb_nn j2]
 · push Not at honly
   obtain ⟨i', j', hij', hne0⟩ := honly
   have hi'_ne0 : i' ≠ i0 := fun h => hne0 (by rw [h])
   have hj'_ne0 : j' ≠ j0 := fun h => hne0 (by rw [hij', h, hshared])
   obtain ⟨is_out, his_out⟩ := OctT.exists_vert_not_mem hne
   obtain ⟨jt_out, hjt_out⟩ := OctT.exists_vert_not_mem hne.symm
   have his_ne0 : is_out ≠ i0 := fun h => his_out j0 (by rw [h]; exact hshared.symm)
   have his_ne' : is_out ≠ i' := fun h => his_out j' (by rw [h, hij'])
   have hjt_ne0 : jt_out ≠ j0 := fun h => hjt_out i0 (by rw [h]; exact hshared)
   have hjt_ne' : jt_out ≠ j' := fun h => hjt_out i' (by rw [h, hij'])
   have hdiff' : (ca i' • (p (s.vert i') - p a) + ca is_out • (p (s.vert is_out) - p a)) -
       (cb j' • (p (t.vert j') - p a) + cb jt_out • (p (t.vert jt_out) - p a)) = (-1 * r) • n a := by
     have hsi : (i' = i1 /\ is_out = i2) \/ (i' = i2 /\ is_out = i1) := by
       rcases (fin3_eq_or hi1 hi2 hi12 i').resolve_left hi'_ne0 with rfl | rfl <;>
       rcases (fin3_eq_or hi1 hi2 hi12 is_out).resolve_left his_ne0 with rfl | rfl
       · exact (his_ne' rfl).elim
       · exact Or.inl ⟨rfl, rfl⟩
       · exact Or.inr ⟨rfl, rfl⟩
       · exact (his_ne' rfl).elim
     have htj : (j' = j1 /\ jt_out = j2) \/ (j' = j2 /\ jt_out = j1) := by
       rcases (fin3_eq_or hj1 hj2 hj12 j').resolve_left hj'_ne0 with rfl | rfl <;>
       rcases (fin3_eq_or hj1 hj2 hj12 jt_out).resolve_left hjt_ne0 with rfl | rfl
       · exact (hjt_ne' rfl).elim
       · exact Or.inl ⟨rfl, rfl⟩
       · exact Or.inr ⟨rfl, rfl⟩
       · exact (hjt_ne' rfl).elim
     rcases hsi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases htj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
     · exact hdiff0
     · rw [add_comm (cb j' • _)]; exact hdiff0
     · rw [add_comm (ca i' • _)]; exact hdiff0
     · rw [add_comm (ca i' • _), add_comm (cb j' • _)]; exact hdiff0
   exact hedge_case i' is_out j' jt_out hi'_ne0 his_ne0 his_ne'.symm hj'_ne0 hjt_ne0 hjt_ne'.symm
     hij' his_out hjt_out hdiff'
lemma exists_PLImmersionData (D : LiftedData) : Nonempty PLImmersionData := by
 obtain ⟨C⟩ := exists_LiftedCtx D
 exact ⟨{
   N := C.N
   hN := C.hN3
   p := C.p
   n := C.n
   h := C.h
   c_h := C.c_sep / 4
   hc_h := by have := C.hcsep_pos; positivity
   p_even := C.hp_even
   n_odd := fun v => by rw [C.hn_def, C.hn_def, OctV.toS2_neg C.hNpos, D.N_odd _ (OctV.toS2_mem C.hNpos _)]
   n_unit := fun v => by rw [C.hn_def]; exact D.N_unit _ (OctV.toS2_mem C.hNpos _)
   h_even := fun t => by
     rw [C.hh_def, C.hh_def, OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2,
       OctV.toE3_neg, OctV.toE3_neg, OctV.toE3_neg, D.H_even, D.H_even, D.H_even]; ring
   gp_ne := C.hgp_ne
   gp_ncol := C.hgp_ncol
   gp_ncop := C.hgp_ncop
   ori_pos := C.ori_pos
   vshare_disj := C.vshare_disj
   height_sep := C.height_sep
   height_adj := C.height_adj
   shifted_edge_disj_vshare := fun s t i δ hδ ⟨j0, hj0⟩ hnotb u b0 b1 b2 hu0 hu1 hb0 hb1 hb2 hbsum => by
     fin_cases i
     · exact C.shifted_core s t 0 1 2 j0 δ (by decide) (by decide) (by decide) hδ hj0 hnotb u b0 b1 b2 hu0 hu1 hb0 hb1 hb2 hbsum
     · exact C.shifted_core s t 1 2 0 j0 δ (by decide) (by decide) (by decide) hδ hj0 hnotb u b0 b1 b2 hu0 hu1 hb0 hb1 hb2 hbsum
     · exact C.shifted_core s t 2 0 1 j0 δ (by decide) (by decide) (by decide) hδ hj0 hnotb u b0 b1 b2 hu0 hu1 hb0 hb1 hb2 hbsum
   shifted_edge_disj_vshare_right := fun s t i δ hδ ⟨j0, hj0⟩ hnota u b0 b1 b2 hu0 hu1 hb0 hb1 hb2 hbsum => by
     have hcomm : (1 - u) • (C.p (s.edge i).1 + δ • C.n (s.edge i).1) + u • (C.p (s.edge i).2 + δ • C.n (s.edge i).2) =
         (1 - (1 - u)) • (C.p (s.edge i).2 + δ • C.n (s.edge i).2) + (1 - u) • (C.p (s.edge i).1 + δ • C.n (s.edge i).1) := by
       rw [sub_sub_cancel, add_comm]
     rw [hcomm]
     fin_cases i
     · exact C.shifted_core s t 1 0 2 j0 δ (by decide) (by decide) (by decide) hδ hj0 hnota (1 - u) b0 b1 b2 (by linarith) (by linarith) hb0 hb1 hb2 hbsum
     · exact C.shifted_core s t 2 1 0 j0 δ (by decide) (by decide) (by decide) hδ hj0 hnota (1 - u) b0 b1 b2 (by linarith) (by linarith) hb0 hb1 hb2 hbsum
     · exact C.shifted_core s t 0 2 1 j0 δ (by decide) (by decide) (by decide) hδ hj0 hnota (1 - u) b0 b1 b2 (by linarith) (by linarith) hb0 hb1 hb2 hbsum
   shifted_tri_point_disj := C.shifted_tri_point_disj
 }⟩
def segMeetsTri (a b v0 v1 v2 : E3) : Prop :=
 ∃ u b0 b1 b2 : ℝ, 0 <= u /\ u <= 1 /\ 0 <= b0 /\ 0 <= b1 /\ 0 <= b2 /\ b0 + b1 + b2 = 1 ∧
   (1 - u) • a + u • b = b0 • v0 + b1 • v1 + b2 • v2
def segPiercesTri (a b v0 v1 v2 : E3) : Prop :=
 ∃ u b0 b1 b2 : ℝ, 0 < u /\ u < 1 /\ 0 < b0 /\ 0 < b1 /\ 0 < b2 /\ b0 + b1 + b2 = 1 ∧
   (1 - u) • a + u • b = b0 • v0 + b1 • v1 + b2 • v2
lemma segPiercesTri_symm (a b v0 v1 v2 : E3) :
   segPiercesTri a b v0 v1 v2 ↔ segPiercesTri b a v0 v1 v2 := by
 constructor <;> rintro ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
 · refine ⟨1 - u, b0, b1, b2, by linarith, by linarith, hb0, hb1, hb2, hbsum, ?_⟩
   rw [sub_sub_cancel, add_comm]; exact heq
 · refine ⟨1 - u, b0, b1, b2, by linarith, by linarith, hb0, hb1, hb2, hbsum, ?_⟩
   rw [sub_sub_cancel, add_comm]; exact heq
lemma segMeetsTri_of_segPiercesTri {a b v0 v1 v2 : E3} (h : segPiercesTri a b v0 v1 v2) :
   segMeetsTri a b v0 v1 v2 := by
 rcases h with ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
 exact ⟨u, b0, b1, b2, le_of_lt hu0, le_of_lt hu1, le_of_lt hb0, le_of_lt hb1, le_of_lt hb2, hbsum, heq⟩
def GenPos5 (a b v0 v1 v2 : E3) : Prop :=
 det3 (v1 - v0) (v2 - v0) (a - v0) ≠ 0 ∧
 det3 (v1 - v0) (v2 - v0) (b - v0) ≠ 0 ∧
 det3 (b - a) (v1 - a) (v2 - a) ≠ 0 ∧
 det3 (b - a) (v2 - a) (v0 - a) ≠ 0 ∧
 det3 (b - a) (v0 - a) (v1 - a) ≠ 0
lemma det3_cramer_sums (a b v0 v1 v2 : E3) :
   (-det3 (v1 - v0) (v2 - v0) (a - v0)) + det3 (v1 - v0) (v2 - v0) (b - v0) =
     det3 (v1 - v0) (v2 - v0) (b - a) ∧
   det3 (b - a) (v1 - a) (v2 - a) + det3 (b - a) (v2 - a) (v0 - a) + det3 (b - a) (v0 - a) (v1 - a) =
     det3 (v1 - v0) (v2 - v0) (b - a) := by
 constructor <;> simp only [det3_eq, PiLp.sub_apply] <;> ring
lemma seg_tri_cramer_fwd {a b v0 v1 v2 : E3} {u b0 b1 b2 : ℝ}
   (hbsum : b0 + b1 + b2 = 1)
   (heq : (1 - u) • a + u • b = b0 • v0 + b1 • v1 + b2 • v2) :
   let D := det3 (v1 - v0) (v2 - v0) (b - a)
   (-det3 (v1 - v0) (v2 - v0) (a - v0)) = u * D ∧
   det3 (v1 - v0) (v2 - v0) (b - v0) = (1 - u) * D ∧
   det3 (b - a) (v1 - a) (v2 - a) = b0 * D ∧
   det3 (b - a) (v2 - a) (v0 - a) = b1 * D ∧
   det3 (b - a) (v0 - a) (v1 - a) = b2 * D := by
 intro D
 have hb0' : b0 = 1 - b1 - b2 := by linarith
 set dx := b 0 - a 0
 set dy := b 1 - a 1
 set dz := b 2 - a 2
 have hbx : b 0 = a 0 + dx := by dsimp [dx]; ring
 have hby : b 1 = a 1 + dy := by dsimp [dy]; ring
 have hbz : b 2 = a 2 + dz := by dsimp [dz]; ring
 have hax : a 0 = v0 0 + b1 * (v1 0 - v0 0) + b2 * (v2 0 - v0 0) - u * dx := by
   have h0 := congrArg (fun x : E3 => x 0) heq
   simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0', hbx] at h0; linarith
 have hay : a 1 = v0 1 + b1 * (v1 1 - v0 1) + b2 * (v2 1 - v0 1) - u * dy := by
   have h1 := congrArg (fun x : E3 => x 1) heq
   simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0', hby] at h1; linarith
 have haz : a 2 = v0 2 + b1 * (v1 2 - v0 2) + b2 * (v2 2 - v0 2) - u * dz := by
   have h2 := congrArg (fun x : E3 => x 2) heq
   simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0', hbz] at h2; linarith
 refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
   (dsimp only [D]; simp only [det3_eq, PiLp.sub_apply, hb0', hbx, hby, hbz, hax, hay, haz]; ring)
lemma seg_tri_cramer_bwd {a b v0 v1 v2 : E3}
   (hD : det3 (v1 - v0) (v2 - v0) (b - a) ≠ 0) :
   let D := det3 (v1 - v0) (v2 - v0) (b - a)
   let u := (-det3 (v1 - v0) (v2 - v0) (a - v0)) / D
   let b0 := det3 (b - a) (v1 - a) (v2 - a) / D
   let b1 := det3 (b - a) (v2 - a) (v0 - a) / D
   let b2 := det3 (b - a) (v0 - a) (v1 - a) / D
   b0 + b1 + b2 = 1 /\ (1 - u) • a + u • b = b0 • v0 + b1 • v1 + b2 • v2 := by
 intro D u b0 b1 b2
 have hsums := det3_cramer_sums a b v0 v1 v2
 constructor
 · dsimp only [b0, b1, b2]
   rw [<- add_div, <- add_div, hsums.2, div_self hD]
 · apply e3_ext <;>
     (dsimp only [u, b0, b1, b2, D]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
      field_simp [hD]; simp only [det3_eq, PiLp.sub_apply]; ring)
lemma segMeetsTri_iff_segPiercesTri {a b v0 v1 v2 : E3} (hgp : GenPos5 a b v0 v1 v2) :
   segMeetsTri a b v0 v1 v2 ↔ segPiercesTri a b v0 v1 v2 := by
 constructor
 · rintro ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
   have hc := seg_tri_cramer_fwd hbsum heq
   dsimp only at hc
   have hD : det3 (v1 - v0) (v2 - v0) (b - a) ≠ 0 := by
     intro h0; rw [h0, mul_zero] at hc; exact hgp.1 (neg_eq_zero.mp hc.1)
   have hu0' : 0 < u := lt_of_le_of_ne hu0 (fun h => hgp.1 (neg_eq_zero.mp (by rw [hc.1, <- h, zero_mul])))
   have hu1' : u < 1 := lt_of_le_of_ne hu1 (fun h => hgp.2.1 (by rw [hc.2.1, h, sub_self, zero_mul]))
   have hb0' : 0 < b0 := lt_of_le_of_ne hb0 (fun h => hgp.2.2.1 (by rw [hc.2.2.1, <- h, zero_mul]))
   have hb1' : 0 < b1 := lt_of_le_of_ne hb1 (fun h => hgp.2.2.2.1 (by rw [hc.2.2.2.1, <- h, zero_mul]))
   have hb2' : 0 < b2 := lt_of_le_of_ne hb2 (fun h => hgp.2.2.2.2 (by rw [hc.2.2.2.2, <- h, zero_mul]))
   exact ⟨u, b0, b1, b2, hu0', hu1', hb0', hb1', hb2', hbsum, heq⟩
 · exact segMeetsTri_of_segPiercesTri
lemma segPiercesTri_iff_signs {a b v0 v1 v2 : E3} (hgp : GenPos5 a b v0 v1 v2) :
   let cu0 := -det3 (v1 - v0) (v2 - v0) (a - v0)
   let cu1 := det3 (v1 - v0) (v2 - v0) (b - v0)
   let cb0 := det3 (b - a) (v1 - a) (v2 - a)
   let cb1 := det3 (b - a) (v2 - a) (v0 - a)
   let cb2 := det3 (b - a) (v0 - a) (v1 - a)
   segPiercesTri a b v0 v1 v2 ↔
     0 < cu0 * cu1 /\ 0 < cu0 * cb0 /\ 0 < cu0 * cb1 /\ 0 < cu0 * cb2 := by
 intro cu0 cu1 cb0 cb1 cb2
 constructor
 · rintro ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
   have hc := seg_tri_cramer_fwd hbsum heq
   dsimp only at hc
   have hD : det3 (v1 - v0) (v2 - v0) (b - a) ≠ 0 := by
     intro h0; rw [h0, mul_zero] at hc; exact hgp.1 (neg_eq_zero.mp hc.1)
   have hD2 : 0 < det3 (v1 - v0) (v2 - v0) (b - a) ^ 2 := sq_pos_of_ne_zero hD
   have h1 : cu0 * cu1 = u * (1 - u) * det3 (v1 - v0) (v2 - v0) (b - a) ^ 2 := by
     dsimp only [cu0, cu1]; rw [hc.1, hc.2.1]; ring
   have h2 : cu0 * cb0 = u * b0 * det3 (v1 - v0) (v2 - v0) (b - a) ^ 2 := by
     dsimp only [cu0, cb0]; rw [hc.1, hc.2.2.1]; ring
   have h3 : cu0 * cb1 = u * b1 * det3 (v1 - v0) (v2 - v0) (b - a) ^ 2 := by
     dsimp only [cu0, cb1]; rw [hc.1, hc.2.2.2.1]; ring
   have h4 : cu0 * cb2 = u * b2 * det3 (v1 - v0) (v2 - v0) (b - a) ^ 2 := by
     dsimp only [cu0, cb2]; rw [hc.1, hc.2.2.2.2]; ring
   refine ⟨?_, ?_, ?_, ?_⟩
   · rw [h1]; exact mul_pos (mul_pos hu0 (by linarith)) hD2
   · rw [h2]; exact mul_pos (mul_pos hu0 hb0) hD2
   · rw [h3]; exact mul_pos (mul_pos hu0 hb1) hD2
   · rw [h4]; exact mul_pos (mul_pos hu0 hb2) hD2
 · rintro ⟨h1, h2, h3, h4⟩
   have hsums := det3_cramer_sums a b v0 v1 v2
   set D := det3 (v1 - v0) (v2 - v0) (b - a)
   have hD_eq : D = cu0 + cu1 := hsums.1.symm
   have hcu0_ne : cu0 ≠ 0 := neg_ne_zero.mpr hgp.1
   rcases lt_or_gt_of_ne hcu0_ne with hneg | hpos
   · have hcu1 : cu1 < 0 := by nlinarith
     have hcb0 : cb0 < 0 := by nlinarith
     have hcb1 : cb1 < 0 := by nlinarith
     have hcb2 : cb2 < 0 := by nlinarith
     have hDneg : D < 0 := by linarith
     have hbwd := seg_tri_cramer_bwd (ne_of_lt hDneg)
     refine ⟨cu0 / D, cb0 / D, cb1 / D, cb2 / D, div_pos_of_neg_of_neg hneg hDneg, ?_,
       div_pos_of_neg_of_neg hcb0 hDneg, div_pos_of_neg_of_neg hcb1 hDneg,
       div_pos_of_neg_of_neg hcb2 hDneg, hbwd.1, hbwd.2⟩
     rw [div_lt_one_of_neg hDneg]; linarith
   · have hcu1 : 0 < cu1 := by nlinarith
     have hcb0 : 0 < cb0 := by nlinarith
     have hcb1 : 0 < cb1 := by nlinarith
     have hcb2 : 0 < cb2 := by nlinarith
     have hDpos : 0 < D := by linarith
     have hbwd := seg_tri_cramer_bwd (ne_of_gt hDpos)
     refine ⟨cu0 / D, cb0 / D, cb1 / D, cb2 / D, div_pos hpos hDpos, ?_,
       div_pos hcb0 hDpos, div_pos hcb1 hDpos, div_pos hcb2 hDpos, hbwd.1, hbwd.2⟩
     rw [div_lt_one hDpos]; linarith
lemma segPiercesTri_det3_ne_zero {a b v0 v1 v2 : E3} (hgp : GenPos5 a b v0 v1 v2)
   (hp : segPiercesTri a b v0 v1 v2) :
   det3 (v1 - v0) (v2 - v0) (b - a) ≠ 0 := by
 rcases hp with ⟨u, b0, b1, b2, _, _, _, _, _, hbsum, heq⟩
 have hc := seg_tri_cramer_fwd hbsum heq
 dsimp only at hc
 intro h0; rw [h0, mul_zero] at hc; exact hgp.1 (neg_eq_zero.mp hc.1)
lemma fin6_interval_tails_eq_heads (c m : Fin 6 -> ℝ)
   (hsumA : c 0 + c 1 + c 2 = 1 /\ m 0 + m 1 + m 2 = 0)
   (hm_ne : ∃ k : Fin 3, m ⟨k.1, by omega⟩ ≠ 0)
   (hno_double : ∀ k l : Fin 6, k ≠ l -> ∀ t : ℝ, c k + m k * t = 0 -> c l + m l * t ≠ 0) :
   let isRoot : Fin 6 -> Prop := fun k => m k ≠ 0 /\ ∀ l : Fin 6, l ≠ k -> 0 < c l + m l * (-c k / m k)
   (Finset.univ.filter (fun k : Fin 6 => isRoot k /\ 0 < m k)).card =
   (Finset.univ.filter (fun k : Fin 6 => isRoot k /\ m k < 0)).card := by
 classical
 intro isRoot
 let L : Finset (Fin 6) := Finset.univ.filter (fun k => 0 < m k)
 let R : Finset (Fin 6) := Finset.univ.filter (fun k => m k < 0)
 have hL_ne : L.Nonempty := by
   by_contra h
   rw [Finset.not_nonempty_iff_eq_empty] at h
   have hle : ∀ k : Fin 6, m k <= 0 := fun k => by
     by_contra hgt; push Not at hgt
     have : k ∈ L := by simp [L, hgt]
     rw [h] at this; exact Finset.notMem_empty k this
   have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
   rcases hm_ne with ⟨k, hk⟩
   fin_cases k
   · exact hk (by change m 0 = 0; linarith [hsumA.2])
   · exact hk (by change m 1 = 0; linarith [hsumA.2])
   · exact hk (by change m 2 = 0; linarith [hsumA.2])
 have hR_ne : R.Nonempty := by
   by_contra h
   rw [Finset.not_nonempty_iff_eq_empty] at h
   have hge : ∀ k : Fin 6, 0 <= m k := fun k => by
     by_contra hlt; push Not at hlt
     have : k ∈ R := by simp [R, hlt]
     rw [h] at this; exact Finset.notMem_empty k this
   have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
   rcases hm_ne with ⟨k, hk⟩
   fin_cases k
   · exact hk (by change m 0 = 0; linarith [hsumA.2])
   · exact hk (by change m 1 = 0; linarith [hsumA.2])
   · exact hk (by change m 2 = 0; linarith [hsumA.2])
 let r : Fin 6 -> ℝ := fun k => -c k / m k
 have hroot_zero : ∀ k : Fin 6, m k ≠ 0 -> c k + m k * r k = 0 := fun k hk => by
   dsimp only [r]; field_simp [hk]; ring
 have hval_diff : ∀ k : Fin 6, m k ≠ 0 -> ∀ t : ℝ, c k + m k * t = m k * (t - r k) := fun k hk t => by
   dsimp only [r]; field_simp [hk]; ring
 obtain ⟨kL, hkL_mem, hkL_max⟩ := Finset.exists_max_image L r hL_ne
 obtain ⟨kR, hkR_mem, hkR_min⟩ := Finset.exists_min_image R r hR_ne
 have hmL : 0 < m kL := (Finset.mem_filter.mp hkL_mem).2
 have hmR : m kR < 0 := (Finset.mem_filter.mp hkR_mem).2
 have hkL_strict : ∀ k ∈ L, k ≠ kL -> r k < r kL := fun k hk hne => by
   have hle := hkL_max k hk
   refine lt_of_le_of_ne hle (fun heq => ?_)
   have hmk : 0 < m k := (Finset.mem_filter.mp hk).2
   exact hno_double kL k hne.symm (r kL) (hroot_zero kL (ne_of_gt hmL))
     (by rw [<- heq]; exact hroot_zero k (ne_of_gt hmk))
 have hkR_strict : ∀ k ∈ R, k ≠ kR -> r kR < r k := fun k hk hne => by
   have hle := hkR_min k hk
   refine lt_of_le_of_ne hle (fun heq => ?_)
   have hmk : m k < 0 := (Finset.mem_filter.mp hk).2
   exact hno_double kR k hne.symm (r kR) (hroot_zero kR (ne_of_lt hmR))
     (by rw [heq]; exact hroot_zero k (ne_of_lt hmk))
 let T := Finset.univ.filter (fun k : Fin 6 => isRoot k /\ 0 < m k)
 let H := Finset.univ.filter (fun k : Fin 6 => isRoot k /\ m k < 0)
 by_cases hcond : r kL < r kR /\ ∀ l : Fin 6, m l = 0 -> 0 < c l
 · have hT_eq : T = {kL} := by
     ext k; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
     constructor
     · rintro ⟨⟨_, hpos⟩, hmk⟩
       by_contra hne
       have hlt := hkL_strict k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩) hne
       have hpos' := hpos kL (Ne.symm hne)
       rw [hval_diff kL (ne_of_gt hmL)] at hpos'
       nlinarith
     · rintro rfl
       refine ⟨⟨ne_of_gt hmL, ?_⟩, hmL⟩
       intro l hl
       rcases lt_trichotomy (m l) 0 with hml_neg | hml_zero | hml_pos
       · rw [hval_diff l (ne_of_lt hml_neg)]
         have hle := hkR_min l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml_neg⟩)
         nlinarith [hcond.1]
       · rw [hml_zero, zero_mul, add_zero]; exact hcond.2 l hml_zero
       · rw [hval_diff l (ne_of_gt hml_pos)]
         have hlt := hkL_strict l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml_pos⟩) hl
         nlinarith
   have hH_eq : H = {kR} := by
     ext k; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
     constructor
     · rintro ⟨⟨_, hpos⟩, hmk⟩
       by_contra hne
       have hlt := hkR_strict k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩) hne
       have hpos' := hpos kR (Ne.symm hne)
       rw [hval_diff kR (ne_of_lt hmR)] at hpos'
       nlinarith
     · rintro rfl
       refine ⟨⟨ne_of_lt hmR, ?_⟩, hmR⟩
       intro l hl
       rcases lt_trichotomy (m l) 0 with hml_neg | hml_zero | hml_pos
       · rw [hval_diff l (ne_of_lt hml_neg)]
         have hlt := hkR_strict l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml_neg⟩) hl
         nlinarith
       · rw [hml_zero, zero_mul, add_zero]; exact hcond.2 l hml_zero
       · rw [hval_diff l (ne_of_gt hml_pos)]
         have hle := hkL_max l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml_pos⟩)
         nlinarith [hcond.1]
   change T.card = H.card
   rw [hT_eq, hH_eq, Finset.card_singleton, Finset.card_singleton]
 · have hT_eq : T = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem]
     intro k hk
     simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk
     obtain ⟨⟨_, hpos⟩, hmk⟩ := hk
     have hk_eq : k = kL := by
       by_contra hne
       have hlt := hkL_strict k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩) hne
       have hpos' := hpos kL (Ne.symm hne)
       rw [hval_diff kL (ne_of_gt hmL)] at hpos'
       nlinarith
     rw [hk_eq] at hpos
     apply hcond
     constructor
     · have hne : kR ≠ kL := fun h => by rw [h] at hmR; linarith
       have hpos' := hpos kR hne
       rw [hval_diff kR (ne_of_lt hmR)] at hpos'
       nlinarith
     · intro l hml
       have hne : l ≠ kL := fun h => by rw [h] at hml; linarith
       have hpos' := hpos l hne
       rw [hml, zero_mul, add_zero] at hpos'
       exact hpos'
   have hH_eq : H = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem]
     intro k hk
     simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hk
     obtain ⟨⟨_, hpos⟩, hmk⟩ := hk
     have hk_eq : k = kR := by
       by_contra hne
       have hlt := hkR_strict k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩) hne
       have hpos' := hpos kR (Ne.symm hne)
       rw [hval_diff kR (ne_of_lt hmR)] at hpos'
       nlinarith
     rw [hk_eq] at hpos
     apply hcond
     constructor
     · have hne : kL ≠ kR := fun h => by rw [h] at hmL; linarith
       have hpos' := hpos kL hne
       rw [hval_diff kL (ne_of_gt hmL)] at hpos'
       nlinarith
     · intro l hml
       have hne : l ≠ kR := fun h => by rw [h] at hml; linarith
       have hpos' := hpos l hne
       rw [hml, zero_mul, add_zero] at hpos'
       exact hpos'
   change T.card = H.card
   rw [hT_eq, hH_eq]
def GenPos6 (V : Fin 6 -> E3) : Prop :=
 ∀ i0 i1 i2 i3 : Fin 6,
   i0 ≠ i1 -> i0 ≠ i2 -> i0 ≠ i3 -> i1 ≠ i2 -> i1 ≠ i3 -> i2 ≠ i3 →
   det3 (V i1 - V i0) (V i2 - V i0) (V i3 - V i0) ≠ 0
lemma GenPos6.cross3_ne_zero {V : Fin 6 -> E3} (hgp : GenPos6 V) (i0 i1 i2 : Fin 6)
   (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
   cross3 (V i1 - V i0) (V i2 - V i0) ≠ 0 := by
 have hex : ∃ i3 : Fin 6, i3 ≠ i0 /\ i3 ≠ i1 /\ i3 ≠ i2 := by
   have hcard : ({i0, i1, i2} : Finset (Fin 6)).card <= 3 :=
     le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
   have hne : (Finset.univ \ ({i0, i1, i2} : Finset (Fin 6))).Nonempty := by
     rw [Finset.nonempty_iff_ne_empty]
     intro hem
     have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {i0, i1, i2} := Finset.sdiff_eq_empty_iff_subset.mp hem
     have := Finset.card_le_card hsub
     simp at this; omega
   obtain ⟨i3, hi3⟩ := hne
   simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and] at hi3
   push Not at hi3
   exact ⟨i3, hi3.1, hi3.2.1, hi3.2.2⟩
 obtain ⟨i3, h30, h31, h32⟩ := hex
 intro h0
 have hd := hgp i0 i1 i2 i3 h01 h02 h30.symm h12 h31.symm h32.symm
 rw [det3, h0, inner_zero_left] at hd
 exact hd rfl
lemma bary_unique_of_cross3_ne_zero {v0 v1 v2 : E3} (hcr : cross3 (v1 - v0) (v2 - v0) ≠ 0)
   {a0 a1 a2 b0 b1 b2 : ℝ} (ha : a0 + a1 + a2 = 1) (hb : b0 + b1 + b2 = 1)
   (heq : a0 • v0 + a1 • v1 + a2 • v2 = b0 • v0 + b1 • v1 + b2 • v2) :
   a0 = b0 /\ a1 = b1 /\ a2 = b2 := by
 have hlin : (a1 - b1) • (v1 - v0) + (a2 - b2) • (v2 - v0) = 0 := by
   have ha0 : a0 = 1 - a1 - a2 := by linarith
   have hb0 : b0 = 1 - b1 - b2 := by linarith
   have he0 := congrArg (fun x : E3 => x 0) heq
   have he1 := congrArg (fun x : E3 => x 1) heq
   have he2 := congrArg (fun x : E3 => x 2) heq
   simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha0, hb0] at he0 he1 he2
   apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; linarith)
 have hcr1 : (a2 - b2) • cross3 (v1 - v0) (v2 - v0) = 0 := by
   apply e3_ext <;>
     (have h0 := congrArg (fun x : E3 => x 0) hlin;
      have h1 := congrArg (fun x : E3 => x 1) hlin;
      have h2 := congrArg (fun x : E3 => x 2) hlin;
      simp only [cross3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        mk3_0, mk3_1, mk3_2, smul_eq_mul] at h0 h1 h2 ⊢;
      first
      | linear_combination (v1 1 - v0 1) * h2 - (v1 2 - v0 2) * h1
      | linear_combination (v1 2 - v0 2) * h0 - (v1 0 - v0 0) * h2
      | linear_combination (v1 0 - v0 0) * h1 - (v1 1 - v0 1) * h0)
 have h2eq : a2 = b2 := sub_eq_zero.mp ((smul_eq_zero.mp hcr1).resolve_right hcr)
 have hcr2 : (a1 - b1) • cross3 (v1 - v0) (v2 - v0) = 0 := by
   apply e3_ext <;>
     (have h0 := congrArg (fun x : E3 => x 0) hlin;
      have h1 := congrArg (fun x : E3 => x 1) hlin;
      have h2 := congrArg (fun x : E3 => x 2) hlin;
      simp only [cross3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        mk3_0, mk3_1, mk3_2, smul_eq_mul] at h0 h1 h2 ⊢;
      first
      | linear_combination (v2 2 - v0 2) * h1 - (v2 1 - v0 1) * h2
      | linear_combination (v2 0 - v0 0) * h2 - (v2 2 - v0 2) * h0
      | linear_combination (v2 1 - v0 1) * h0 - (v2 0 - v0 0) * h1)
 have h1eq : a1 = b1 := sub_eq_zero.mp ((smul_eq_zero.mp hcr2).resolve_right hcr)
 exact ⟨by linarith, h1eq, h2eq⟩
lemma tri_line_dir_identity (a0 a1 a2 nB : E3) :
   inner ℝ (a1 - a0) nB • a2 + inner ℝ (a2 - a1) nB • a0 + inner ℝ (a0 - a2) nB • a1 =
     cross3 (cross3 (a1 - a0) (a2 - a0)) nB := by
 apply e3_ext <;> simp only [cross3, inner_e3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
   mk3_0, mk3_1, mk3_2, smul_eq_mul] <;> ring
set_option maxHeartbeats 800000 in
lemma tri_inter_tails_eq_heads (V : Fin 6 -> E3) (hgp : GenPos6 V) :
   let a0 := V 0; let a1 := V 1; let a2 := V 2
   let b0 := V 3; let b1 := V 4; let b2 := V 5
   let nA := cross3 (a1 - a0) (a2 - a0)
   let nB := cross3 (b1 - b0) (b2 - b0)
   let edgeP : Fin 6 -> Prop := fun k => match k with
     | 0 => segPiercesTri a0 a1 b0 b1 b2
     | 1 => segPiercesTri a1 a2 b0 b1 b2
     | 2 => segPiercesTri a2 a0 b0 b1 b2
     | 3 => segPiercesTri b0 b1 a0 a1 a2
     | 4 => segPiercesTri b1 b2 a0 a1 a2
     | 5 => segPiercesTri b2 b0 a0 a1 a2
   let signV : Fin 6 -> ℝ := fun k => match k with
     | 0 => inner ℝ (a1 - a0) nB
     | 1 => inner ℝ (a2 - a1) nB
     | 2 => inner ℝ (a0 - a2) nB
     | 3 => -inner ℝ (b1 - b0) nA
     | 4 => -inner ℝ (b2 - b1) nA
     | 5 => -inner ℝ (b0 - b2) nA
   (Finset.univ.filter (fun k : Fin 6 => edgeP k /\ 0 < signV k)).card =
   (Finset.univ.filter (fun k : Fin 6 => edgeP k /\ signV k < 0)).card := by
 classical
 intro a0 a1 a2 b0 b1 b2 nA nB edgeP signV
 by_cases hex : ∃ k : Fin 6, edgeP k
 ·
   have hx0 : ∃ α0 α1 α2 β0 β1 β2 : ℝ,
       α0 + α1 + α2 = 1 /\ β0 + β1 + β2 = 1 ∧
       α0 • a0 + α1 • a1 + α2 • a2 = β0 • b0 + β1 • b1 + β2 • b2 := by
     obtain ⟨k, hk⟩ := hex
     fin_cases k
     · rcases hk with ⟨u, c0, c1, c2, _, _, _, _, _, hcs, heq⟩
       exact ⟨1 - u, u, 0, c0, c1, c2, by ring, hcs, by simpa using heq⟩
     · rcases hk with ⟨u, c0, c1, c2, _, _, _, _, _, hcs, heq⟩
       exact ⟨0, 1 - u, u, c0, c1, c2, by ring, hcs, by simpa using heq⟩
     · rcases hk with ⟨u, c0, c1, c2, _, _, _, _, _, hcs, heq⟩
       refine ⟨u, 0, 1 - u, c0, c1, c2, by ring, hcs, ?_⟩
       rw [zero_smul, add_zero, add_comm]; exact heq
     · rcases hk with ⟨u, c0, c1, c2, _, _, _, _, _, hcs, heq⟩
       exact ⟨c0, c1, c2, 1 - u, u, 0, hcs, by ring, by simpa using heq.symm⟩
     · rcases hk with ⟨u, c0, c1, c2, _, _, _, _, _, hcs, heq⟩
       exact ⟨c0, c1, c2, 0, 1 - u, u, hcs, by ring, by simpa using heq.symm⟩
     · rcases hk with ⟨u, c0, c1, c2, _, _, _, _, _, hcs, heq⟩
       refine ⟨c0, c1, c2, u, 0, 1 - u, hcs, by ring, ?_⟩
       simp only [zero_smul, add_zero]; rw [add_comm (u • b0)]; exact heq.symm
   obtain ⟨α0, α1, α2, β0, β1, β2, hαs, hβs, hx0_eq⟩ := hx0
   set x0 := α0 • a0 + α1 • a1 + α2 • a2
   have hnA_ne : nA ≠ 0 := hgp.cross3_ne_zero 0 1 2 (by decide) (by decide) (by decide)
   have hnB_ne : nB ≠ 0 := hgp.cross3_ne_zero 3 4 5 (by decide) (by decide) (by decide)
   set d := cross3 nA nB
   have hd_ne : d ≠ 0 := by
     intro hd0
     have hsq := norm_sq_cross3 nA nB
     change ‖d‖ ^ 2 = ‖nA‖ ^ 2 * ‖nB‖ ^ 2 - inner ℝ nA nB ^ 2 at hsq
     rw [hd0, norm_zero] at hsq
     set lam := inner ℝ nA nB / ‖nA‖ ^ 2
     have hnA2 : 0 < ‖nA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnA_ne)
     have hpar : nB = lam • nA := by
       have hnsq : ‖nB - lam • nA‖ ^ 2 = 0 := by
         rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, real_inner_comm nA nB]
         dsimp only [lam]
         field_simp [ne_of_gt hnA2]
         nlinarith [hsq]
       exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
     have hdet0 : det3 (a1 - a0) (a2 - a0) (b0 - a0) = 0 := by
       have hxA : inner ℝ nA (x0 - a0) = 0 := by
         have hα0 : α0 = 1 - α1 - α2 := by linarith
         dsimp only [x0, nA]; rw [inner_e3]
         simp only [cross3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mk3_0, mk3_1, mk3_2, smul_eq_mul, hα0]
         ring
       have hxB : inner ℝ nB (x0 - b0) = 0 := by
         have hβ0 : β0 = 1 - β1 - β2 := by linarith
         rw [hx0_eq]; dsimp only [nB]; rw [inner_e3]
         simp only [cross3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mk3_0, mk3_1, mk3_2, smul_eq_mul, hβ0]
         ring
       have hlam_ne : lam ≠ 0 := fun h => hnB_ne (by rw [hpar, h, zero_smul])
       have hxB' : inner ℝ nA (x0 - b0) = 0 := by
         rw [hpar, inner_smul_left] at hxB
         simp only [conj_trivial] at hxB
         exact (mul_eq_zero.mp hxB).resolve_left hlam_ne
       change inner ℝ nA (b0 - a0) = 0
       have hsub : b0 - a0 = (x0 - a0) - (x0 - b0) := by abel
       rw [hsub, inner_sub_right, hxA, hxB', sub_zero]
     exact hgp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hdet0
   let c : Fin 6 -> ℝ := fun k => match k with
     | 0 => α2 | 1 => α0 | 2 => α1 | 3 => β2 | 4 => β0 | 5 => β1
   have hsumA : c 0 + c 1 + c 2 = 1 /\ signV 0 + signV 1 + signV 2 = 0 := by
     refine ⟨by dsimp [c]; linarith, ?_⟩
     dsimp only [signV]; simp only [inner_e3, PiLp.sub_apply]; ring
   have hsumB : c 3 + c 4 + c 5 = 1 /\ signV 3 + signV 4 + signV 5 = 0 := by
     refine ⟨by dsimp [c]; linarith, ?_⟩
     dsimp only [signV]; simp only [inner_e3, PiLp.sub_apply]; ring
   have hlineA : ∀ t : ℝ,
       (c 1 + signV 1 * t) • a0 + (c 2 + signV 2 * t) • a1 + (c 0 + signV 0 * t) • a2 = x0 + t • d := by
     intro t
     have hid := tri_line_dir_identity a0 a1 a2 nB
     have h0 := congrArg (fun x : E3 => x 0) hid
     have h1 := congrArg (fun x : E3 => x 1) hid
     have h2 := congrArg (fun x : E3 => x 2) hid
     dsimp only [c, signV, x0, d, nA] at h0 h1 h2 ⊢
     simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
     apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; first | linear_combination t * h0 | linear_combination t * h1 | linear_combination t * h2)
   have hlineB : ∀ t : ℝ,
       (c 4 + signV 4 * t) • b0 + (c 5 + signV 5 * t) • b1 + (c 3 + signV 3 * t) • b2 = x0 + t • d := by
     intro t
     have hid := tri_line_dir_identity b0 b1 b2 nA
     have hd_swap : cross3 nB nA = -d := cross3_anticomm nB nA
     rw [hd_swap] at hid
     have h0 := congrArg (fun x : E3 => x 0) hid
     have h1 := congrArg (fun x : E3 => x 1) hid
     have h2 := congrArg (fun x : E3 => x 2) hid
     rw [hx0_eq]
     dsimp only [c, signV, d, nB] at h0 h1 h2 ⊢
     simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
     apply e3_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; first | linear_combination -t * h0 | linear_combination -t * h1 | linear_combination -t * h2)
   have hm_ne : ∃ k : Fin 3, signV ⟨k.1, by omega⟩ ≠ 0 := by
     by_contra hall; push Not at hall
     have h0 : signV 0 = 0 := hall 0
     have h1 : signV 1 = 0 := hall 1
     have h2 : signV 2 = 0 := hall 2
     have hline1 := hlineA 1
     have hline0 := hlineA 0
     simp only [h0, h1, h2, zero_mul, add_zero, one_smul, zero_smul] at hline1 hline0
     rw [hline0] at hline1
     exact hd_ne (by rw [<- add_sub_cancel_left x0 d, <- hline1, sub_self])
   have hparam : ∀ (u0 u1 u2 w0 w1 w2 : ℝ),
       u0 + u1 + u2 = 1 -> w0 + w1 + w2 = 1 →
       u0 • a0 + u1 • a1 + u2 • a2 = w0 • b0 + w1 • b1 + w2 • b2 →
       ∃ t : ℝ, u0 = c 1 + signV 1 * t /\ u1 = c 2 + signV 2 * t /\ u2 = c 0 + signV 0 * t ∧
                w0 = c 4 + signV 4 * t /\ w1 = c 5 + signV 5 * t /\ w2 = c 3 + signV 3 * t := by
     intro u0 u1 u2 w0 w1 w2 hus hws heqx
     set x := u0 • a0 + u1 • a1 + u2 • a2
     have hperpA : inner ℝ nA (x - x0) = 0 := by
       have hu0 : u0 = 1 - u1 - u2 := by linarith
       have hα0 : α0 = 1 - α1 - α2 := by linarith
       dsimp only [x, x0, nA]; rw [inner_e3]
       simp only [cross3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mk3_0, mk3_1, mk3_2, smul_eq_mul, hu0, hα0]
       ring
     have hperpB : inner ℝ nB (x - x0) = 0 := by
       have hw0 : w0 = 1 - w1 - w2 := by linarith
       have hβ0 : β0 = 1 - β1 - β2 := by linarith
       have hxB : x = w0 • b0 + w1 • b1 + w2 • b2 := heqx
       rw [hxB, hx0_eq]; dsimp only [nB]; rw [inner_e3]
       simp only [cross3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mk3_0, mk3_1, mk3_2, smul_eq_mul, hw0, hβ0]
       ring
     have hcr_xd : cross3 (x - x0) d = 0 := by
       have hbac : cross3 (x - x0) (cross3 nA nB) =
           inner ℝ (x - x0) nB • nA - inner ℝ (x - x0) nA • nB := by
         apply e3_ext <;> simp only [cross3, inner_e3, PiLp.sub_apply, PiLp.smul_apply,
           mk3_0, mk3_1, mk3_2, smul_eq_mul] <;> ring
       dsimp only [d]; rw [hbac, real_inner_comm nB (x - x0), real_inner_comm nA (x - x0),
         hperpB, hperpA, zero_smul, zero_smul, sub_self]
     set t := inner ℝ (x - x0) d / ‖d‖ ^ 2
     have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
     have hx_eq_line : x = x0 + t • d := by
       have hsub0 : x - x0 - t • d = 0 := by
         have hsq := norm_sq_cross3 (x - x0) d
         rw [hcr_xd, norm_zero] at hsq
         have hnsq : ‖(x - x0) - t • d‖ ^ 2 = 0 := by
           rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
           dsimp only [t]
           field_simp [ne_of_gt hd2]
           nlinarith [hsq]
         exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
       have : x - x0 = t • d := sub_eq_zero.mp hsub0
       rw [<- this]; abel
     have hA_eq := bary_unique_of_cross3_ne_zero hnA_ne hus (by linear_combination hsumA.1 + t * hsumA.2)
       (hx_eq_line.trans (hlineA t).symm)
     have hB_eq := bary_unique_of_cross3_ne_zero hnB_ne hws (by linear_combination hsumB.1 + t * hsumB.2)
       (heqx.symm.trans (hx_eq_line.trans (hlineB t).symm))
     exact ⟨t, hA_eq.1, hA_eq.2.1, hA_eq.2.2, hB_eq.1, hB_eq.2.1, hB_eq.2.2⟩
   have hno_double : ∀ k l : Fin 6, k ≠ l -> ∀ t : ℝ, c k + signV k * t = 0 -> c l + signV l * t ≠ 0 := by
     intro k l hkl t hkt hlt
     have hAB : (c 1 + signV 1 * t) • a0 + (c 2 + signV 2 * t) • a1 + (c 0 + signV 0 * t) • a2 =
                (c 4 + signV 4 * t) • b0 + (c 5 + signV 5 * t) • b1 + (c 3 + signV 3 * t) • b2 :=
       (hlineA t).trans (hlineB t).symm
     set u0 := c 1 + signV 1 * t
     set u1 := c 2 + signV 2 * t
     set u2 := c 0 + signV 0 * t
     set w0 := c 4 + signV 4 * t
     set w1 := c 5 + signV 5 * t
     set w2 := c 3 + signV 3 * t
     have hus : u0 + u1 + u2 = 1 := by dsimp [u0, u1, u2]; linear_combination hsumA.1 + t * hsumA.2
     have hws : w0 + w1 + w2 = 1 := by dsimp [w0, w1, w2]; linear_combination hsumB.1 + t * hsumB.2
     have hcopl_pt : ∀ (p q0 q1 q2 : E3) (r0 r1 r2 : ℝ), r0 + r1 + r2 = 1 →
         p = r0 • q0 + r1 • q1 + r2 • q2 -> det3 (q1 - q0) (q2 - q0) (p - q0) = 0 := by
       intro p q0 q1 q2 r0 r1 r2 hrs hp
       have hr0 : r0 = 1 - r1 - r2 := by linarith
       rw [hp]; simp only [det3_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hr0]; ring
     have hcopl_lines : ∀ (p0 p1 q0 q1 : E3) (r s : ℝ),
         (1 - r) • p0 + r • p1 = (1 - s) • q0 + s • q1 -> det3 (p1 - p0) (q0 - p0) (q1 - p0) = 0 := by
       intro p0 p1 q0 q1 r s heq
       have hdet : det3 (p1 - p0) (q0 - p0) (q1 - p0) =
           det3 (p1 - p0) ((1 - s) • q0 + s • q1 - ((1 - r) • p0 + r • p1)) (q1 - q0) := by
         simp only [det3_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
       rw [hdet, heq, sub_self]; simp [det3_eq]
     have hA_pt : (u1 = 0 /\ u2 = 0 -> False) /\ (u0 = 0 /\ u2 = 0 -> False) /\ (u0 = 0 /\ u1 = 0 -> False) := by
       refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
       · have h0 : u0 = 1 := by linarith only [hus, h1, h2]
         rw [h0, h1, h2, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hAB
         exact hgp 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hcopl_pt a0 b0 b1 b2 w0 w1 w2 hws hAB)
       · have h0 : u1 = 1 := by linarith only [hus, h1, h2]
         rw [h0, h1, h2, one_smul, zero_smul, zero_smul, zero_add, add_zero] at hAB
         exact hgp 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hcopl_pt a1 b0 b1 b2 w0 w1 w2 hws hAB)
       · have h0 : u2 = 1 := by linarith only [hus, h1, h2]
         rw [h0, h1, h2, one_smul, zero_smul, zero_smul, zero_add, zero_add] at hAB
         exact hgp 3 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hcopl_pt a2 b0 b1 b2 w0 w1 w2 hws hAB)
     have hB_pt : (w1 = 0 /\ w2 = 0 -> False) /\ (w0 = 0 /\ w2 = 0 -> False) /\ (w0 = 0 /\ w1 = 0 -> False) := by
       refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
       · have h0 : w0 = 1 := by linarith only [hws, h1, h2]
         rw [h0, h1, h2, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hAB
         exact hgp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hcopl_pt b0 a0 a1 a2 u0 u1 u2 hus hAB.symm)
       · have h0 : w1 = 1 := by linarith only [hws, h1, h2]
         rw [h0, h1, h2, one_smul, zero_smul, zero_smul, zero_add, add_zero] at hAB
         exact hgp 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hcopl_pt b1 a0 a1 a2 u0 u1 u2 hus hAB.symm)
       · have h0 : w2 = 1 := by linarith only [hws, h1, h2]
         rw [h0, h1, h2, one_smul, zero_smul, zero_smul, zero_add, zero_add] at hAB
         exact hgp 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hcopl_pt b2 a0 a1 a2 u0 u1 u2 hus hAB.symm)
     have hcross : ∀ (iA iB : Fin 3),
         (match iA with | 0 => u2 | 1 => u0 | 2 => u1) = 0 →
         (match iB with | 0 => w2 | 1 => w0 | 2 => w1) = 0 -> False := by
       intro iA iB hA0 hB0
       have hAe : ∃ (p0 p1 : Fin 6) (r : ℝ), p0 ≠ p1 /\ p0.1 < 3 /\ p1.1 < 3 ∧
           u0 • a0 + u1 • a1 + u2 • a2 = (1 - r) • V p0 + r • V p1 := by
         fin_cases iA <;> dsimp only at hA0
         · exact ⟨0, 1, u1, by decide, by decide, by decide, by rw [hA0, show u0 = 1 - u1 by linarith only [hus, hA0], zero_smul, add_zero]⟩
         · exact ⟨1, 2, u2, by decide, by decide, by decide, by rw [hA0, show u1 = 1 - u2 by linarith only [hus, hA0], zero_smul, zero_add]⟩
         · exact ⟨2, 0, u0, by decide, by decide, by decide, by rw [hA0, show u2 = 1 - u0 by linarith only [hus, hA0], zero_smul, add_zero, add_comm]⟩
       have hBe : ∃ (q0 q1 : Fin 6) (s : ℝ), q0 ≠ q1 /\ 3 <= q0.1 /\ 3 <= q1.1 ∧
           w0 • b0 + w1 • b1 + w2 • b2 = (1 - s) • V q0 + s • V q1 := by
         fin_cases iB <;> dsimp only at hB0
         · exact ⟨3, 4, w1, by decide, by decide, by decide, by rw [hB0, show w0 = 1 - w1 by linarith only [hws, hB0], zero_smul, add_zero]⟩
         · exact ⟨4, 5, w2, by decide, by decide, by decide, by rw [hB0, show w1 = 1 - w2 by linarith only [hws, hB0], zero_smul, zero_add]⟩
         · exact ⟨5, 3, w0, by decide, by decide, by decide, by rw [hB0, show w2 = 1 - w0 by linarith only [hws, hB0], zero_smul, add_zero, add_comm]⟩
       obtain ⟨p0, p1, r, hpne, hp0, hp1, hAeq⟩ := hAe
       obtain ⟨q0, q1, s, hqne, hq0, hq1, hBeq⟩ := hBe
       have hne1 : p0 ≠ q0 := fun h => by rw [h] at hp0; omega
       have hne2 : p0 ≠ q1 := fun h => by rw [h] at hp0; omega
       have hne3 : p1 ≠ q0 := fun h => by rw [h] at hp1; omega
       have hne4 : p1 ≠ q1 := fun h => by rw [h] at hp1; omega
       exact hgp p0 p1 q0 q1 hpne hne1 hne2 hne3 hne4 hqne (hcopl_lines (V p0) (V p1) (V q0) (V q1) r s (hAeq.symm.trans (hAB.trans hBeq)))
     fin_cases k <;> fin_cases l
     · exact hkl rfl
     · exact hA_pt.2.1 ⟨hlt, hkt⟩
     · exact hA_pt.1 ⟨hlt, hkt⟩
     · exact hcross 0 0 hkt hlt
     · exact hcross 0 1 hkt hlt
     · exact hcross 0 2 hkt hlt
     · exact hA_pt.2.1 ⟨hkt, hlt⟩
     · exact hkl rfl
     · exact hA_pt.2.2 ⟨hkt, hlt⟩
     · exact hcross 1 0 hkt hlt
     · exact hcross 1 1 hkt hlt
     · exact hcross 1 2 hkt hlt
     · exact hA_pt.1 ⟨hkt, hlt⟩
     · exact hA_pt.2.2 ⟨hlt, hkt⟩
     · exact hkl rfl
     · exact hcross 2 0 hkt hlt
     · exact hcross 2 1 hkt hlt
     · exact hcross 2 2 hkt hlt
     · exact hcross 0 0 hlt hkt
     · exact hcross 1 0 hlt hkt
     · exact hcross 2 0 hlt hkt
     · exact hkl rfl
     · exact hB_pt.2.1 ⟨hlt, hkt⟩
     · exact hB_pt.1 ⟨hlt, hkt⟩
     · exact hcross 0 1 hlt hkt
     · exact hcross 1 1 hlt hkt
     · exact hcross 2 1 hlt hkt
     · exact hB_pt.2.1 ⟨hkt, hlt⟩
     · exact hkl rfl
     · exact hB_pt.2.2 ⟨hkt, hlt⟩
     · exact hcross 0 2 hlt hkt
     · exact hcross 1 2 hlt hkt
     · exact hcross 2 2 hlt hkt
     · exact hB_pt.1 ⟨hkt, hlt⟩
     · exact hB_pt.2.2 ⟨hlt, hkt⟩
     · exact hkl rfl
   let isRoot : Fin 6 -> Prop := fun k => signV k ≠ 0 /\ ∀ l : Fin 6, l ≠ k -> 0 < c l + signV l * (-c k / signV k)
   have hedge_iff : ∀ k : Fin 6, edgeP k ↔ isRoot k := by
     intro k
     have hroot_t : ∀ (k : Fin 6), isRoot k →
         let t := -c k / signV k
         c k + signV k * t = 0 /\ ∀ l : Fin 6, l ≠ k -> 0 < c l + signV l * t := fun k ⟨hmk, hpos⟩ =>
       ⟨by field_simp [hmk]; ring, hpos⟩
     fin_cases k
     · constructor
       · rintro ⟨u, w0, w1, w2, hu0, hu1, hw0, hw1, hw2, hws, heq⟩
         obtain ⟨t, ht1, ht2, ht0, ht4, ht5, ht3⟩ := hparam (1 - u) u 0 w0 w1 w2 (by ring) hws (by simpa using heq)
         have hmk : signV 0 ≠ 0 := by
           have hgp5 : GenPos5 a0 a1 b0 b1 b2 :=
             ⟨hgp 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 0 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
           have hd := segPiercesTri_det3_ne_zero hgp5 ⟨u, w0, w1, w2, hu0, hu1, hw0, hw1, hw2, hws, heq⟩
           simpa [signV, det3, nB, real_inner_comm] using hd
         have ht_eq : t = -c 0 / signV 0 := by field_simp [hmk]; linarith only [ht0]
         refine ⟨hmk, fun l hl => ?_⟩
         rw [<- ht_eq]
         fin_cases l
         · exact (hl rfl).elim
         · linarith only [ht1, hu1]
         · linarith only [ht2, hu0]
         · linarith only [ht3, hw2]
         · linarith only [ht4, hw0]
         · linarith only [ht5, hw1]
       · intro hr
         obtain ⟨h0, hpos⟩ := hroot_t 0 hr
         set t := -c 0 / signV 0
         have hAB := (hlineA t).trans (hlineB t).symm
         rw [h0, zero_smul, add_zero] at hAB
         have h12 : (c 1 + signV 1 * t) + (c 2 + signV 2 * t) = 1 := by linear_combination hsumA.1 + t * hsumA.2 - h0
         have h345 : (c 4 + signV 4 * t) + (c 5 + signV 5 * t) + (c 3 + signV 3 * t) = 1 := by linear_combination hsumB.1 + t * hsumB.2
         refine ⟨c 2 + signV 2 * t, c 4 + signV 4 * t, c 5 + signV 5 * t, c 3 + signV 3 * t,
           hpos 2 (by decide), by linarith only [h12, hpos 1 (by decide)],
           hpos 4 (by decide), hpos 5 (by decide), hpos 3 (by decide), h345, ?_⟩
         have : 1 - (c 2 + signV 2 * t) = c 1 + signV 1 * t := by linarith only [h12]
         rw [this]; exact hAB
     · constructor
       · rintro ⟨u, w0, w1, w2, hu0, hu1, hw0, hw1, hw2, hws, heq⟩
         obtain ⟨t, ht1, ht2, ht0, ht4, ht5, ht3⟩ := hparam 0 (1 - u) u w0 w1 w2 (by ring) hws (by simpa using heq)
         have hmk : signV 1 ≠ 0 := by
           have hgp5 : GenPos5 a1 a2 b0 b1 b2 :=
             ⟨hgp 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 3 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 1 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
           have hd := segPiercesTri_det3_ne_zero hgp5 ⟨u, w0, w1, w2, hu0, hu1, hw0, hw1, hw2, hws, heq⟩
           simpa [signV, det3, nB, real_inner_comm] using hd
         have ht_eq : t = -c 1 / signV 1 := by field_simp [hmk]; linarith only [ht1]
         refine ⟨hmk, fun l hl => ?_⟩
         rw [<- ht_eq]
         fin_cases l
         · linarith only [ht0, hu0]
         · exact (hl rfl).elim
         · linarith only [ht2, hu1]
         · linarith only [ht3, hw2]
         · linarith only [ht4, hw0]
         · linarith only [ht5, hw1]
       · intro hr
         obtain ⟨h0, hpos⟩ := hroot_t 1 hr
         set t := -c 1 / signV 1
         have hAB := (hlineA t).trans (hlineB t).symm
         rw [h0, zero_smul, zero_add] at hAB
         have h12 : (c 2 + signV 2 * t) + (c 0 + signV 0 * t) = 1 := by linear_combination hsumA.1 + t * hsumA.2 - h0
         have h345 : (c 4 + signV 4 * t) + (c 5 + signV 5 * t) + (c 3 + signV 3 * t) = 1 := by linear_combination hsumB.1 + t * hsumB.2
         refine ⟨c 0 + signV 0 * t, c 4 + signV 4 * t, c 5 + signV 5 * t, c 3 + signV 3 * t,
           hpos 0 (by decide), by linarith only [h12, hpos 2 (by decide)],
           hpos 4 (by decide), hpos 5 (by decide), hpos 3 (by decide), h345, ?_⟩
         have : 1 - (c 0 + signV 0 * t) = c 2 + signV 2 * t := by linarith only [h12]
         rw [this]; exact hAB
     · constructor
       · rintro ⟨u, w0, w1, w2, hu0, hu1, hw0, hw1, hw2, hws, heq⟩
         obtain ⟨t, ht1, ht2, ht0, ht4, ht5, ht3⟩ := hparam u 0 (1 - u) w0 w1 w2 (by ring) hws
           (by rw [zero_smul, add_zero, add_comm]; exact heq)
         have hmk : signV 2 ≠ 0 := by
           have hgp5 : GenPos5 a2 a0 b0 b1 b2 :=
             ⟨hgp 3 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 2 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 2 0 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
           have hd := segPiercesTri_det3_ne_zero hgp5 ⟨u, w0, w1, w2, hu0, hu1, hw0, hw1, hw2, hws, heq⟩
           simpa [signV, det3, nB, real_inner_comm] using hd
         have ht_eq : t = -c 2 / signV 2 := by field_simp [hmk]; linarith only [ht2]
         refine ⟨hmk, fun l hl => ?_⟩
         rw [<- ht_eq]
         fin_cases l
         · linarith only [ht0, hu1]
         · linarith only [ht1, hu0]
         · exact (hl rfl).elim
         · linarith only [ht3, hw2]
         · linarith only [ht4, hw0]
         · linarith only [ht5, hw1]
       · intro hr
         obtain ⟨h0, hpos⟩ := hroot_t 2 hr
         set t := -c 2 / signV 2
         have hAB := (hlineA t).trans (hlineB t).symm
         rw [h0, zero_smul, add_zero, add_comm] at hAB
         have h12 : (c 1 + signV 1 * t) + (c 0 + signV 0 * t) = 1 := by linear_combination hsumA.1 + t * hsumA.2 - h0
         have h345 : (c 4 + signV 4 * t) + (c 5 + signV 5 * t) + (c 3 + signV 3 * t) = 1 := by linear_combination hsumB.1 + t * hsumB.2
         refine ⟨c 1 + signV 1 * t, c 4 + signV 4 * t, c 5 + signV 5 * t, c 3 + signV 3 * t,
           hpos 1 (by decide), by linarith only [h12, hpos 0 (by decide)],
           hpos 4 (by decide), hpos 5 (by decide), hpos 3 (by decide), h345, ?_⟩
         have : 1 - (c 1 + signV 1 * t) = c 0 + signV 0 * t := by linarith only [h12]
         rw [this]; exact hAB
     · constructor
       · rintro ⟨u, u0, u1, u2, hu0, hu1, hu0', hu1', hu2', hus, heq⟩
         obtain ⟨t, ht1, ht2, ht0, ht4, ht5, ht3⟩ := hparam u0 u1 u2 (1 - u) u 0 hus (by ring) (by simpa using heq.symm)
         have hmk : signV 3 ≠ 0 := by
           have hgp5 : GenPos5 b0 b1 a0 a1 a2 :=
             ⟨hgp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 3 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
           have hd := segPiercesTri_det3_ne_zero hgp5 ⟨u, u0, u1, u2, hu0, hu1, hu0', hu1', hu2', hus, heq⟩
           exact neg_ne_zero.mpr (by simpa [det3, nA, real_inner_comm] using hd)
         have ht_eq : t = -c 3 / signV 3 := by field_simp [hmk]; linarith only [ht3]
         refine ⟨hmk, fun l hl => ?_⟩
         rw [<- ht_eq]
         fin_cases l
         · linarith only [ht0, hu2']
         · linarith only [ht1, hu0']
         · linarith only [ht2, hu1']
         · exact (hl rfl).elim
         · linarith only [ht4, hu1]
         · linarith only [ht5, hu0]
       · intro hr
         obtain ⟨h0, hpos⟩ := hroot_t 3 hr
         set t := -c 3 / signV 3
         have hBA := (hlineB t).trans (hlineA t).symm
         rw [h0, zero_smul, add_zero] at hBA
         have h12 : (c 4 + signV 4 * t) + (c 5 + signV 5 * t) = 1 := by linear_combination hsumB.1 + t * hsumB.2 - h0
         have h012 : (c 1 + signV 1 * t) + (c 2 + signV 2 * t) + (c 0 + signV 0 * t) = 1 := by linear_combination hsumA.1 + t * hsumA.2
         refine ⟨c 5 + signV 5 * t, c 1 + signV 1 * t, c 2 + signV 2 * t, c 0 + signV 0 * t,
           hpos 5 (by decide), by linarith only [h12, hpos 4 (by decide)],
           hpos 1 (by decide), hpos 2 (by decide), hpos 0 (by decide), h012, ?_⟩
         have : 1 - (c 5 + signV 5 * t) = c 4 + signV 4 * t := by linarith only [h12]
         rw [this]; exact hBA
     · constructor
       · rintro ⟨u, u0, u1, u2, hu0, hu1, hu0', hu1', hu2', hus, heq⟩
         obtain ⟨t, ht1, ht2, ht0, ht4, ht5, ht3⟩ := hparam u0 u1 u2 0 (1 - u) u hus (by ring) (by simpa using heq.symm)
         have hmk : signV 4 ≠ 0 := by
           have hgp5 : GenPos5 b1 b2 a0 a1 a2 :=
             ⟨hgp 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 4 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 4 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 4 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
           have hd := segPiercesTri_det3_ne_zero hgp5 ⟨u, u0, u1, u2, hu0, hu1, hu0', hu1', hu2', hus, heq⟩
           exact neg_ne_zero.mpr (by simpa [det3, nA, real_inner_comm] using hd)
         have ht_eq : t = -c 4 / signV 4 := by field_simp [hmk]; linarith only [ht4]
         refine ⟨hmk, fun l hl => ?_⟩
         rw [<- ht_eq]
         fin_cases l
         · linarith only [ht0, hu2']
         · linarith only [ht1, hu0']
         · linarith only [ht2, hu1']
         · linarith only [ht3, hu0]
         · exact (hl rfl).elim
         · linarith only [ht5, hu1]
       · intro hr
         obtain ⟨h0, hpos⟩ := hroot_t 4 hr
         set t := -c 4 / signV 4
         have hBA := (hlineB t).trans (hlineA t).symm
         rw [h0, zero_smul, zero_add] at hBA
         have h12 : (c 5 + signV 5 * t) + (c 3 + signV 3 * t) = 1 := by linear_combination hsumB.1 + t * hsumB.2 - h0
         have h012 : (c 1 + signV 1 * t) + (c 2 + signV 2 * t) + (c 0 + signV 0 * t) = 1 := by linear_combination hsumA.1 + t * hsumA.2
         refine ⟨c 3 + signV 3 * t, c 1 + signV 1 * t, c 2 + signV 2 * t, c 0 + signV 0 * t,
           hpos 3 (by decide), by linarith only [h12, hpos 5 (by decide)],
           hpos 1 (by decide), hpos 2 (by decide), hpos 0 (by decide), h012, ?_⟩
         have : 1 - (c 3 + signV 3 * t) = c 5 + signV 5 * t := by linarith only [h12]
         rw [this]; exact hBA
     · constructor
       · rintro ⟨u, u0, u1, u2, hu0, hu1, hu0', hu1', hu2', hus, heq⟩
         obtain ⟨t, ht1, ht2, ht0, ht4, ht5, ht3⟩ := hparam u0 u1 u2 u 0 (1 - u) hus (by ring)
           (by simp only [zero_smul, add_zero]; rw [add_comm (u • b0)]; exact heq.symm)
         have hmk : signV 5 ≠ 0 := by
           have hgp5 : GenPos5 b2 b0 a0 a1 a2 :=
             ⟨hgp 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 5 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 5 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hgp 5 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
           have hd := segPiercesTri_det3_ne_zero hgp5 ⟨u, u0, u1, u2, hu0, hu1, hu0', hu1', hu2', hus, heq⟩
           exact neg_ne_zero.mpr (by simpa [det3, nA, real_inner_comm] using hd)
         have ht_eq : t = -c 5 / signV 5 := by field_simp [hmk]; linarith only [ht5]
         refine ⟨hmk, fun l hl => ?_⟩
         rw [<- ht_eq]
         fin_cases l
         · linarith only [ht0, hu2']
         · linarith only [ht1, hu0']
         · linarith only [ht2, hu1']
         · linarith only [ht3, hu1]
         · linarith only [ht4, hu0]
         · exact (hl rfl).elim
       · intro hr
         obtain ⟨h0, hpos⟩ := hroot_t 5 hr
         set t := -c 5 / signV 5
         have hBA := (hlineB t).trans (hlineA t).symm
         rw [h0, zero_smul, add_zero, add_comm] at hBA
         have h12 : (c 4 + signV 4 * t) + (c 3 + signV 3 * t) = 1 := by linear_combination hsumB.1 + t * hsumB.2 - h0
         have h012 : (c 1 + signV 1 * t) + (c 2 + signV 2 * t) + (c 0 + signV 0 * t) = 1 := by linear_combination hsumA.1 + t * hsumA.2
         refine ⟨c 4 + signV 4 * t, c 1 + signV 1 * t, c 2 + signV 2 * t, c 0 + signV 0 * t,
           hpos 4 (by decide), by linarith only [h12, hpos 3 (by decide)],
           hpos 1 (by decide), hpos 2 (by decide), hpos 0 (by decide), h012, ?_⟩
         have : 1 - (c 4 + signV 4 * t) = c 3 + signV 3 * t := by linarith only [h12]
         rw [this]; exact hBA
   have hmain := fin6_interval_tails_eq_heads c signV hsumA hm_ne hno_double
   simpa [hedge_iff] using hmain
 · push Not at hex
   have h1 : Finset.univ.filter (fun k : Fin 6 => edgeP k /\ 0 < signV k) = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem]; intro k hk; simp only [Finset.mem_filter] at hk; exact hex k hk.2.1
   have h2 : Finset.univ.filter (fun k : Fin 6 => edgeP k /\ signV k < 0) = ∅ := by
     rw [Finset.eq_empty_iff_forall_notMem]; intro k hk; simp only [Finset.mem_filter] at hk; exact hex k hk.2.1
   rw [h1, h2]
lemma tri_inter_total_even (V : Fin 6 -> E3) (hgp : GenPos6 V) :
   let a0 := V 0; let a1 := V 1; let a2 := V 2
   let b0 := V 3; let b1 := V 4; let b2 := V 5
   let edgeP : Fin 6 -> Prop := fun k => match k with
     | 0 => segPiercesTri a0 a1 b0 b1 b2
     | 1 => segPiercesTri a1 a2 b0 b1 b2
     | 2 => segPiercesTri a2 a0 b0 b1 b2
     | 3 => segPiercesTri b0 b1 a0 a1 a2
     | 4 => segPiercesTri b1 b2 a0 a1 a2
     | 5 => segPiercesTri b2 b0 a0 a1 a2
   Even (Finset.univ.filter edgeP).card := by
 classical
 intro a0 a1 a2 b0 b1 b2 edgeP
 let nA := cross3 (a1 - a0) (a2 - a0)
 let nB := cross3 (b1 - b0) (b2 - b0)
 let signV : Fin 6 -> ℝ := fun k => match k with
   | 0 => inner ℝ (a1 - a0) nB
   | 1 => inner ℝ (a2 - a1) nB
   | 2 => inner ℝ (a0 - a2) nB
   | 3 => -inner ℝ (b1 - b0) nA
   | 4 => -inner ℝ (b2 - b1) nA
   | 5 => -inner ℝ (b0 - b2) nA
 have hsign_ne : ∀ k : Fin 6, edgeP k -> signV k ≠ 0 := by
   intro k hk
   fin_cases k
   · have hgp5 : GenPos5 a0 a1 b0 b1 b2 :=
       ⟨hgp 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 0 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     simpa [signV, det3, nB, real_inner_comm] using segPiercesTri_det3_ne_zero hgp5 hk
   · have hgp5 : GenPos5 a1 a2 b0 b1 b2 :=
       ⟨hgp 3 4 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 3 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 1 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     simpa [signV, det3, nB, real_inner_comm] using segPiercesTri_det3_ne_zero hgp5 hk
   · have hgp5 : GenPos5 a2 a0 b0 b1 b2 :=
       ⟨hgp 3 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 2 0 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 2 0 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     simpa [signV, det3, nB, real_inner_comm] using segPiercesTri_det3_ne_zero hgp5 hk
   · have hgp5 : GenPos5 b0 b1 a0 a1 a2 :=
       ⟨hgp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 3 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     exact neg_ne_zero.mpr (by simpa [det3, nA, real_inner_comm] using segPiercesTri_det3_ne_zero hgp5 hk)
   · have hgp5 : GenPos5 b1 b2 a0 a1 a2 :=
       ⟨hgp 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 4 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 4 5 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 4 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     exact neg_ne_zero.mpr (by simpa [det3, nA, real_inner_comm] using segPiercesTri_det3_ne_zero hgp5 hk)
   · have hgp5 : GenPos5 b2 b0 a0 a1 a2 :=
       ⟨hgp 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 5 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 5 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hgp 5 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     exact neg_ne_zero.mpr (by simpa [det3, nA, real_inner_comm] using segPiercesTri_det3_ne_zero hgp5 hk)
 have heq := tri_inter_tails_eq_heads V hgp
 set T := Finset.univ.filter (fun k : Fin 6 => edgeP k /\ 0 < signV k)
 set H := Finset.univ.filter (fun k : Fin 6 => edgeP k /\ signV k < 0)
 have hpart : Finset.univ.filter edgeP = T ∪ H := by
   ext k; simp only [T, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
   constructor
   · intro hk
     rcases lt_or_gt_of_ne (hsign_ne k hk) with hlt | hgt
     · exact Or.inr ⟨hk, hlt⟩
     · exact Or.inl ⟨hk, hgt⟩
   · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
 have hdisj : Disjoint T H := by
   rw [Finset.disjoint_left]; intro k hkT hkH
   simp only [T, H, Finset.mem_filter] at hkT hkH
   linarith [hkT.2.2, hkH.2.2]
 rw [hpart, Finset.card_union_of_disjoint hdisj, heq]
 exact ⟨H.card, rfl⟩
def PLImmersionData.antiDisj (G : PLImmersionData) (s t : OctT G.N) : Prop :=
 ∀ i j : Fin 3, (s.vert i).canon (by have := G.hN; omega) ≠ (t.vert j).canon (by have := G.hN; omega)
noncomputable def PLImmersionData.triNorm (G : PLImmersionData) (t : OctT G.N) : E3 :=
 cross3 (G.p (t.vert 1) - G.p (t.vert 0)) (G.p (t.vert 2) - G.p (t.vert 0))
def PLImmersionData.edgePierces (G : PLImmersionData) (s : OctT G.N) (i : Fin 3) (t : OctT G.N) : Prop :=
 segPiercesTri (G.p (s.edge i).1) (G.p (s.edge i).2) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2))
lemma OctT.vert_canon_inj {N : ℕ} (hN : 3 <= N) (t : OctT N) :
   Function.Injective (fun i : Fin 3 => (t.vert i).canon (by omega)) := by
 intro i j hij
 rcases (OctV.canon_eq_iff (by omega) _ _).mp hij with heq | hneg
 · exact t.vert_inj heq
 · have hbox_i := OctT.vert_in_box t i
   have hbox_j := OctT.vert_in_box t j
   rw [hneg] at hbox_i
   have hneg_a : (t.vert j).neg.a = -(t.vert j).a := rfl
   have hneg_b : (t.vert j).neg.b = -(t.vert j).b := rfl
   have hneg_c : (t.vert j).neg.c = -(t.vert j).c := rfl
   rw [hneg_a, hneg_b, hneg_c] at hbox_i
   have ha : (t.vert j).a = 0 := by
     rcases hbox_i.1 with h1 | h1 <;> rcases hbox_j.1 with h2 | h2 <;> omega
   have hb : (t.vert j).b = 0 := by
     rcases hbox_i.2.1 with h1 | h1 <;> rcases hbox_j.2.1 with h2 | h2 <;> omega
   have hc : (t.vert j).c = 0 := by
     rcases hbox_i.2.2 with h1 | h1 <;> rcases hbox_j.2.2 with h2 | h2 <;> omega
   have hsum := (t.vert j).hsum
   rw [ha, hb, hc, abs_zero] at hsum
   omega
lemma OctT.vert_canon_ne {N : ℕ} (hN : 3 <= N) (t : OctT N) {i j : Fin 3} (hij : i ≠ j) :
   (t.vert i).canon (by omega) ≠ (t.vert j).canon (by omega) :=
 fun h => hij (OctT.vert_canon_inj hN t h)
lemma PLImmersionData.genPos6_of_antiDisj (G : PLImmersionData) {s t : OctT G.N}
   (hdisj : G.antiDisj s t) :
   GenPos6 (fun k : Fin 6 => match k with
     | 0 => G.p (s.vert 0) | 1 => G.p (s.vert 1) | 2 => G.p (s.vert 2)
     | 3 => G.p (t.vert 0) | 4 => G.p (t.vert 1) | 5 => G.p (t.vert 2)) := by
 let W : Fin 6 -> OctV G.N := fun k => match k with
   | 0 => s.vert 0 | 1 => s.vert 1 | 2 => s.vert 2
   | 3 => t.vert 0 | 4 => t.vert 1 | 5 => t.vert 2
 have hcanon : ∀ i j : Fin 6, i ≠ j -> (W i).canon (by have := G.hN; omega) ≠ (W j).canon (by have := G.hN; omega) := by
   intro i j hij
   fin_cases i <;> fin_cases j
   · exact (hij rfl).elim
   · exact OctT.vert_canon_ne G.hN s (by decide)
   · exact OctT.vert_canon_ne G.hN s (by decide)
   · exact hdisj 0 0
   · exact hdisj 0 1
   · exact hdisj 0 2
   · exact OctT.vert_canon_ne G.hN s (by decide)
   · exact (hij rfl).elim
   · exact OctT.vert_canon_ne G.hN s (by decide)
   · exact hdisj 1 0
   · exact hdisj 1 1
   · exact hdisj 1 2
   · exact OctT.vert_canon_ne G.hN s (by decide)
   · exact OctT.vert_canon_ne G.hN s (by decide)
   · exact (hij rfl).elim
   · exact hdisj 2 0
   · exact hdisj 2 1
   · exact hdisj 2 2
   · exact (hdisj 0 0).symm
   · exact (hdisj 1 0).symm
   · exact (hdisj 2 0).symm
   · exact (hij rfl).elim
   · exact OctT.vert_canon_ne G.hN t (by decide)
   · exact OctT.vert_canon_ne G.hN t (by decide)
   · exact (hdisj 0 1).symm
   · exact (hdisj 1 1).symm
   · exact (hdisj 2 1).symm
   · exact OctT.vert_canon_ne G.hN t (by decide)
   · exact (hij rfl).elim
   · exact OctT.vert_canon_ne G.hN t (by decide)
   · exact (hdisj 0 2).symm
   · exact (hdisj 1 2).symm
   · exact (hdisj 2 2).symm
   · exact OctT.vert_canon_ne G.hN t (by decide)
   · exact OctT.vert_canon_ne G.hN t (by decide)
   · exact (hij rfl).elim
 intro i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
 have heqW : ∀ k : Fin 6, (match k with
     | 0 => G.p (s.vert 0) | 1 => G.p (s.vert 1) | 2 => G.p (s.vert 2)
     | 3 => G.p (t.vert 0) | 4 => G.p (t.vert 1) | 5 => G.p (t.vert 2)) = G.p (W k) := by
   intro k; fin_cases k <;> rfl
 simp only [heqW]
 exact G.gp_ncop (W i0) (W i1) (W i2) (W i3)
   (hcanon i0 i1 h01) (hcanon i0 i2 h02) (hcanon i0 i3 h03)
   (hcanon i1 i2 h12) (hcanon i1 i3 h13) (hcanon i2 i3 h23)
lemma PLImmersionData.genPos5_of_edge_disj (G : PLImmersionData) {a b : OctV G.N} {t : OctT G.N}
   (hab : a.canon (by have := G.hN; omega) ≠ b.canon (by have := G.hN; omega))
   (ha : ∀ j : Fin 3, a.canon (by have := G.hN; omega) ≠ (t.vert j).canon (by have := G.hN; omega))
   (hb : ∀ j : Fin 3, b.canon (by have := G.hN; omega) ≠ (t.vert j).canon (by have := G.hN; omega)) :
   GenPos5 (G.p a) (G.p b) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) := by
 have h01 := OctT.vert_canon_ne G.hN t (i := 0) (j := 1) (by decide)
 have h02 := OctT.vert_canon_ne G.hN t (i := 0) (j := 2) (by decide)
 have h12 := OctT.vert_canon_ne G.hN t (i := 1) (j := 2) (by decide)
 refine ⟨G.gp_ncop _ _ _ _ h01 h02 (ha 0).symm h12 (ha 1).symm (ha 2).symm,
         G.gp_ncop _ _ _ _ h01 h02 (hb 0).symm h12 (hb 1).symm (hb 2).symm,
         G.gp_ncop _ _ _ _ hab (ha 1) (ha 2) (hb 1) (hb 2) h12,
         G.gp_ncop _ _ _ _ hab (ha 2) (ha 0) (hb 2) (hb 0) h02.symm,
         G.gp_ncop _ _ _ _ hab (ha 0) (ha 1) (hb 0) (hb 1) h01⟩
lemma PLImmersionData.antiDisj_of_edgePierces (G : PLImmersionData) {s t : OctT G.N} {i : Fin 3}
   (ha : ∀ j : Fin 3, (s.edge i).1.canon (by have := G.hN; omega) ≠ (t.vert j).canon (by have := G.hN; omega))
   (hb : ∀ j : Fin 3, (s.edge i).2.canon (by have := G.hN; omega) ≠ (t.vert j).canon (by have := G.hN; omega))
   (hp : G.edgePierces s i t) :
   G.antiDisj s t := by
 have hNpos : 0 < G.N := by have := G.hN; omega
 rcases hp with ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
 intro ks kt hcan
 have hne_end : s.vert ks ≠ (s.edge i).1 /\ s.vert ks ≠ (s.edge i).2 := by
   constructor
   · intro h; rw [<- h] at ha; exact ha kt hcan
   · intro h; rw [<- h] at hb; exact hb kt hcan
 have hzero_ks : ∃ a0 a1 a2 : ℝ, 0 <= a0 /\ 0 <= a1 /\ 0 <= a2 /\ a0 + a1 + a2 = 1 ∧
     (match ks with | 0 => a0 | 1 => a1 | 2 => a2) = 0 ∧
     a0 • G.p (s.vert 0) + a1 • G.p (s.vert 1) + a2 • G.p (s.vert 2) =
     b0 • G.p (t.vert 0) + b1 • G.p (t.vert 1) + b2 • G.p (t.vert 2) := by
   fin_cases i <;> fin_cases ks
   all_goals simp only [OctT.edge] at hne_end heq
   all_goals try exact (hne_end.1 rfl).elim
   all_goals try exact (hne_end.2 rfl).elim
   · exact ⟨1 - u, u, 0, by linarith, by linarith, le_rfl, by ring, rfl, by simpa using heq⟩
   · exact ⟨0, 1 - u, u, le_rfl, by linarith, by linarith, by ring, rfl, by simpa using heq⟩
   · refine ⟨u, 0, 1 - u, by linarith, le_rfl, by linarith, by ring, rfl, ?_⟩
     rw [zero_smul, add_zero, add_comm]; exact heq
 obtain ⟨a0, a1, a2, ha0, ha1, ha2, hasum, hks0, hseq⟩ := hzero_ks
 have honly_any : ∀ (t' : OctT G.N), (∀ j : Fin 3, (s.edge i).1 ≠ t'.vert j) →
     (∀ j : Fin 3, (s.edge i).2 ≠ t'.vert j) →
     ∀ (i' j' : Fin 3), s.vert i' = t'.vert j' -> s.vert i' = s.vert ks := by
   intro t' hna hnb i' j' hij'
   have hi'_ne1 : s.vert i' ≠ (s.edge i).1 := fun h => hna j' (by rw [<- h, hij'])
   have hi'_ne2 : s.vert i' ≠ (s.edge i).2 := fun h => hnb j' (by rw [<- h, hij'])
   fin_cases i <;> fin_cases ks <;> fin_cases i' <;> simp only [OctT.edge] at hne_end hi'_ne1 hi'_ne2 <;>
     first | rfl | exact (hne_end.1 rfl).elim | exact (hne_end.2 rfl).elim |
             exact (hi'_ne1 rfl).elim | exact (hi'_ne2 rfl).elim
 rcases (OctV.canon_eq_iff hNpos _ _).mp hcan with hsame | hneg
 · have hna : ∀ j : Fin 3, (s.edge i).1 ≠ t.vert j := fun j h => ha j (congrArg (OctV.canon hNpos) h)
   have hnb : ∀ j : Fin 3, (s.edge i).2 ≠ t.vert j := fun j h => hb j (congrArg (OctV.canon hNpos) h)
   have h1 := (G.vshare_disj s t ks kt hsame (honly_any t hna hnb) a0 a1 a2 b0 b1 b2
     ha0 ha1 ha2 hasum (le_of_lt hb0) (le_of_lt hb1) (le_of_lt hb2) hbsum hseq).1
   linarith
 · let kt' : Fin 3 := match kt with | 0 => 0 | 1 => 2 | 2 => 1
   have hsame_neg : s.vert ks = t.neg.vert kt' := by
     fin_cases kt <;> simp [kt', OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, hneg]
   have hna : ∀ j : Fin 3, (s.edge i).1 ≠ t.neg.vert j := fun j h => by
     have hc := congrArg (OctV.canon hNpos) h
     fin_cases j <;> simp [OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, OctV.canon_neg] at hc
     · exact ha 0 hc
     · exact ha 2 hc
     · exact ha 1 hc
   have hnb : ∀ j : Fin 3, (s.edge i).2 ≠ t.neg.vert j := fun j h => by
     have hc := congrArg (OctV.canon hNpos) h
     fin_cases j <;> simp [OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, OctV.canon_neg] at hc
     · exact hb 0 hc
     · exact hb 2 hc
     · exact hb 1 hc
   have hseq_neg : a0 • G.p (s.vert 0) + a1 • G.p (s.vert 1) + a2 • G.p (s.vert 2) =
       b0 • G.p (t.neg.vert 0) + b2 • G.p (t.neg.vert 1) + b1 • G.p (t.neg.vert 2) := by
     rw [hseq, OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, G.p_even, G.p_even, G.p_even]
     abel
   have h1 := (G.vshare_disj s t.neg ks kt' hsame_neg (honly_any t.neg hna hnb) a0 a1 a2 b0 b2 b1
     ha0 ha1 ha2 hasum (le_of_lt hb0) (le_of_lt hb2) (le_of_lt hb1) (by linarith) hseq_neg).1
   linarith
def eqTriNeg (N : ℕ) (j : Fin (2 * N)) : OctT N :=
 (eqTri N j).neg.oppTri 1
lemma eqTriNeg_props (N : ℕ) (j : Fin (2 * N)) :
   (eqTriNeg N j).sz = true ∧
   (eqTriNeg N j).sy = false ∧
   (eqTriNeg N j).oppTri 1 = (eqTri N j).neg ∧
   (eqTriNeg N j).oppIdx 1 = 1 ∧
   (eqTriNeg N j).edge 1 = (((eqTri N j).edge 1).1.neg, ((eqTri N j).edge 1).2.neg) := by
 have heq_c : ((eqTri N j).edge 1).1.c = 0 /\ ((eqTri N j).edge 1).2.c = 0 := by
   rw [eqTri_edge_one]; exact ⟨eqVert_c N _, eqVert_c N _⟩
 have hneg_c : ((eqTri N j).neg.edge 1).1.c = 0 /\ ((eqTri N j).neg.edge 1).2.c = 0 := by
   have hed := OctT.edge_neg (eqTri N j) 1
   change (eqTri N j).neg.edge 1 = (((eqTri N j).edge 1).2.neg, ((eqTri N j).edge 1).1.neg) at hed
   rw [hed]; exact ⟨by simp [OctV.neg, heq_c.2], by simp [OctV.neg, heq_c.1]⟩
 have hsz_ne : (eqTriNeg N j).sz ≠ (eqTri N j).neg.sz :=
   (OctT.oppTri_sz_ne_iff_equator (eqTri N j).neg 1).mpr hneg_c
 have hneg_sz : (eqTri N j).neg.sz = false := by simp [OctT.neg, eqTri_sz]
 have hsz_t : (eqTriNeg N j).sz = true := by
   cases h : (eqTriNeg N j).sz <;> simp_all
 have hoppIdx1 : (eqTri N j).neg.oppIdx 1 = 1 := by
   unfold OctT.oppIdx OctT.rawOfEdge
   have h1 : fin3Rev 1 = 1 := rfl
   cases (eqTri N j).neg.parity <;> cases ((eqTri N j).neg.oppRaw 1).parity <;> simp [h1]
 have hinvol := OctT.opp_invol (eqTri N j).neg 1
 rw [hoppIdx1] at hinvol
 have hedge1 : (eqTriNeg N j).edge 1 = (((eqTri N j).edge 1).1.neg, ((eqTri N j).edge 1).2.neg) := by
   have h1 := OctT.opp_edge (eqTri N j).neg 1
   rw [hoppIdx1] at h1
   have h2 := OctT.edge_neg (eqTri N j) 1
   change (eqTri N j).neg.edge 1 = (((eqTri N j).edge 1).2.neg, ((eqTri N j).edge 1).1.neg) at h2
   rw [h2] at h1
   exact h1
 have hsy_f : (eqTriNeg N j).sy = false := by
   have hj := j.2
   unfold eqTriNeg eqTri OctT.neg OctT.oppTri OctT.oppRaw OctT.rawOfEdge OctT.parity
   by_cases h : j.1 < N
   · simp only [h, ↓reduceDIte, Bool.not_true, Bool.false_xor, Bool.true_xor, Bool.false_eq_true,
       ↓reduceIte, fin3Rev]
     have hw : N - 1 - j.1 + j.1 + 1 = N := by omega
     simp [hw]
   · simp only [h, ↓reduceDIte, Bool.not_true, Bool.not_false, Bool.false_xor, Bool.true_xor,
       Bool.false_eq_true, ↓reduceIte, fin3Rev]
     have hw : j.1 - N + (2 * N - 1 - j.1) + 1 = N := by omega
     simp [hw]
 exact ⟨hsz_t, hsy_f, hinvol.1, hinvol.2, hedge1⟩
lemma eqTri_inj (N : ℕ) : Function.Injective (eqTri N) := by
 intro j1 j2 h
 have hj1 := j1.2; have hj2 := j2.2
 have h1 := congrArg (fun t : OctT N => (t.edge 1).1) h
 rw [eqTri_edge_one, eqTri_edge_one] at h1
 have ha := congrArg OctV.a h1
 unfold eqVert at ha
 apply Fin.ext
 by_cases h1' : j1.1 <= N <;> by_cases h2' : j2.1 <= N <;> simp only [h1', h2', ↓reduceDIte] at ha <;> omega
lemma eqTriNeg_inj (N : ℕ) : Function.Injective (eqTriNeg N) := by
 intro j1 j2 h
 have h1 : (eqTriNeg N j1).oppTri 1 = (eqTriNeg N j2).oppTri 1 := congrArg (fun t => t.oppTri 1) h
 rw [(eqTriNeg_props N j1).2.2.1, (eqTriNeg_props N j2).2.2.1] at h1
 have h2 := congrArg OctT.neg h1
 simp only [OctT.neg_neg] at h2
 exact eqTri_inj N h2
noncomputable def PLImmersionData.crossingCount (G : PLImmersionData) : ℕ := by
 classical
 exact ((Finset.univ : Finset (Fin (2 * G.N) × OctT G.N)).filter (fun jt =>
   jt.2.sz = true /\ G.antiDisj (eqTri G.N jt.1) jt.2 /\ G.edgePierces (eqTri G.N jt.1) 1 jt.2)).card
theorem PLImmersionData.even_crossingCount (G : PLImmersionData) :
   Even G.crossingCount := by
 classical
 have hNpos : 0 < G.N := by have := G.hN; omega
 let Cross : Finset (OctT G.N × Fin 3 × OctT G.N) :=
   Finset.univ.filter (fun sit =>
     sit.1.sz = true /\ sit.2.2.sz = true /\ G.antiDisj sit.1 sit.2.2 ∧
     G.edgePierces sit.1 sit.2.1 sit.2.2)
 let isTail : OctT G.N × Fin 3 × OctT G.N -> Prop := fun sit =>
   if G.h sit.2.2 < G.h sit.1 then
     0 < inner ℝ (G.p (sit.1.edge sit.2.1).2 - G.p (sit.1.edge sit.2.1).1) (G.triNorm sit.2.2)
   else
     inner ℝ (G.p (sit.1.edge sit.2.1).2 - G.p (sit.1.edge sit.2.1).1) (G.triNorm sit.2.2) < 0
 have hCross_hsep : ∀ sit ∈ Cross, G.c_h <= |G.h sit.1 - G.h sit.2.2| := by
   intro ⟨s, i, t⟩ hmem
   simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
   rcases hmem.2.2.2 with ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
   apply G.height_sep s t hmem.2.2.1
   fin_cases i
   · exact ⟨1 - u, u, 0, b0, b1, b2, by linarith, by linarith, le_rfl, by ring,
       by linarith, by linarith, by linarith, hbsum, by simpa [OctT.edge] using heq⟩
   · exact ⟨0, 1 - u, u, b0, b1, b2, le_rfl, by linarith, by linarith, by ring,
       by linarith, by linarith, by linarith, hbsum, by simpa [OctT.edge] using heq⟩
   · refine ⟨u, 0, 1 - u, b0, b1, b2, by linarith, le_rfl, by linarith, by ring,
       by linarith, by linarith, by linarith, hbsum, ?_⟩
     rw [zero_smul, add_zero, add_comm]; simpa [OctT.edge] using heq
 have hCross_in_ne : ∀ sit ∈ Cross,
     inner ℝ (G.p (sit.1.edge sit.2.1).2 - G.p (sit.1.edge sit.2.1).1) (G.triNorm sit.2.2) ≠ 0 := by
   intro ⟨s, i, t⟩ hmem
   simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
   have hhs := OctT.vert_canon_inj G.hN s
   have hdisj := hmem.2.2.1
   have hgp5 : GenPos5 (G.p (s.edge i).1) (G.p (s.edge i).2) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) := by
     fin_cases i
     · exact G.genPos5_of_edge_disj (OctT.vert_canon_ne G.hN s (by decide)) (hdisj 0) (hdisj 1)
     · exact G.genPos5_of_edge_disj (OctT.vert_canon_ne G.hN s (by decide)) (hdisj 1) (hdisj 2)
     · exact G.genPos5_of_edge_disj (OctT.vert_canon_ne G.hN s (by decide)) (hdisj 2) (hdisj 0)
   have hd := segPiercesTri_det3_ne_zero hgp5 hmem.2.2.2
   simpa [PLImmersionData.triNorm, det3, real_inner_comm] using hd
 have hTotal_eq : (Cross.filter isTail).card = (Cross.filter (fun x => ¬isTail x)).card := by
   let Pairs : Finset (OctT G.N × OctT G.N) :=
     Finset.univ.filter (fun ab => ab.1.sz = true /\ ab.2.sz = true /\ G.antiDisj ab.1 ab.2 /\ G.h ab.2 < G.h ab.1)
   let toPair : OctT G.N × Fin 3 × OctT G.N -> OctT G.N × OctT G.N := fun sit =>
     if G.h sit.2.2 < G.h sit.1 then (sit.1, sit.2.2) else (sit.2.2, sit.1)
   have hmap : ∀ sit ∈ Cross, toPair sit ∈ Pairs := by
     intro ⟨s, i, t⟩ hmem
     have hsep := hCross_hsep (s, i, t) hmem
     simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
     simp only [Pairs, toPair, Finset.mem_filter, Finset.mem_univ, true_and]
     by_cases hlt : G.h t < G.h s
     · simp only [hlt, ↓reduceIte]; exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, trivial⟩
     · simp only [hlt, ↓reduceIte]
       have hgt : G.h s < G.h t := by
         have := G.hc_h
         rcases lt_or_gt_of_ne (show G.h s ≠ G.h t by intro heq; rw [heq, sub_self, abs_zero] at hsep; linarith) with h1 | h2
         · exact h1
         · exact (hlt h2).elim
       exact ⟨hmem.2.1, hmem.1, fun i' j' h => hmem.2.2.1 j' i' h.symm, hgt⟩
   rw [Finset.card_eq_sum_card_fiberwise (f := toPair) (t := Pairs) (fun x hx => hmap x (Finset.mem_filter.mp hx).1),
       Finset.card_eq_sum_card_fiberwise (f := toPair) (t := Pairs) (fun x hx => hmap x (Finset.mem_filter.mp hx).1)]
   apply Finset.sum_congr rfl
   intro ⟨A, B⟩ hAB
   simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
   let V : Fin 6 -> E3 := fun k => match k with
     | 0 => G.p (A.vert 0) | 1 => G.p (A.vert 1) | 2 => G.p (A.vert 2)
     | 3 => G.p (B.vert 0) | 4 => G.p (B.vert 1) | 5 => G.p (B.vert 2)
   have hpair_eq := tri_inter_tails_eq_heads V (G.genPos6_of_antiDisj hAB.2.2.1)
   let embed : Fin 6 -> OctT G.N × Fin 3 × OctT G.N := fun k => match k with
     | 0 => (A, 0, B) | 1 => (A, 1, B) | 2 => (A, 2, B)
     | 3 => (B, 0, A) | 4 => (B, 1, A) | 5 => (B, 2, A)
   have hAB_ne : A ≠ B := fun h => by rw [h] at hAB; exact lt_irrefl _ hAB.2.2.2
   have hT_bij : ((Cross.filter isTail).filter (fun x => toPair x = (A, B))).card =
       (Finset.univ.filter (fun k : Fin 6 =>
         (match k with
           | 0 => segPiercesTri (V 0) (V 1) (V 3) (V 4) (V 5)
           | 1 => segPiercesTri (V 1) (V 2) (V 3) (V 4) (V 5)
           | 2 => segPiercesTri (V 2) (V 0) (V 3) (V 4) (V 5)
           | 3 => segPiercesTri (V 3) (V 4) (V 0) (V 1) (V 2)
           | 4 => segPiercesTri (V 4) (V 5) (V 0) (V 1) (V 2)
           | 5 => segPiercesTri (V 5) (V 3) (V 0) (V 1) (V 2)) ∧
         0 < (match k with
           | 0 => inner ℝ (V 1 - V 0) (cross3 (V 4 - V 3) (V 5 - V 3))
           | 1 => inner ℝ (V 2 - V 1) (cross3 (V 4 - V 3) (V 5 - V 3))
           | 2 => inner ℝ (V 0 - V 2) (cross3 (V 4 - V 3) (V 5 - V 3))
           | 3 => -inner ℝ (V 4 - V 3) (cross3 (V 1 - V 0) (V 2 - V 0))
           | 4 => -inner ℝ (V 5 - V 4) (cross3 (V 1 - V 0) (V 2 - V 0))
           | 5 => -inner ℝ (V 3 - V 5) (cross3 (V 1 - V 0) (V 2 - V 0))))).card := by
     symm
     refine Finset.card_bij (fun k _ => embed k) ?_ ?_ ?_
     · intro k hk
       simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
       have hnotlt : ¬(G.h A < G.h B) := not_lt.mpr (le_of_lt hAB.2.2.2)
       have hdisjBA : G.antiDisj B A := fun i' j' h => hAB.2.2.1 j' i' h.symm
       refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
       · fin_cases k <;> exact ⟨by first | exact hAB.1 | exact hAB.2.1, by first | exact hAB.2.1 | exact hAB.1,
           by first | exact hAB.2.2.1 | exact hdisjBA, hk.1⟩
       · fin_cases k <;> simp only [embed, isTail, PLImmersionData.triNorm, OctT.edge, V, hAB.2.2.2, hnotlt, ↓reduceIte, neg_pos] at hk ⊢ <;> exact hk.2
       · fin_cases k <;> simp only [embed, toPair, hAB.2.2.2, hnotlt, ↓reduceIte]
     · intro k1 _ k2 _ h
       fin_cases k1 <;> fin_cases k2 <;> simp [embed, hAB_ne, hAB_ne.symm] at h ⊢
     · intro ⟨s, i, t⟩ hmem
       simp only [Cross, isTail, toPair, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
       obtain ⟨⟨⟨hs, ht, hdisj, hp⟩, htail⟩, htp⟩ := hmem
       by_cases hlt : G.h t < G.h s
       · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at htp htail
         rcases htp with ⟨rfl, rfl⟩
         fin_cases i
         · exact ⟨0, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge] using ⟨hp, htail⟩, rfl⟩
         · exact ⟨1, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge] using ⟨hp, htail⟩, rfl⟩
         · exact ⟨2, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge] using ⟨hp, htail⟩, rfl⟩
       · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at htp htail
         rcases htp with ⟨rfl, rfl⟩
         fin_cases i
         · exact ⟨3, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge, neg_pos] using ⟨hp, htail⟩, rfl⟩
         · exact ⟨4, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge, neg_pos] using ⟨hp, htail⟩, rfl⟩
         · exact ⟨5, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge, neg_pos] using ⟨hp, htail⟩, rfl⟩
   have hH_bij : ((Cross.filter (fun x => ¬isTail x)).filter (fun x => toPair x = (A, B))).card =
       (Finset.univ.filter (fun k : Fin 6 =>
         (match k with
           | 0 => segPiercesTri (V 0) (V 1) (V 3) (V 4) (V 5)
           | 1 => segPiercesTri (V 1) (V 2) (V 3) (V 4) (V 5)
           | 2 => segPiercesTri (V 2) (V 0) (V 3) (V 4) (V 5)
           | 3 => segPiercesTri (V 3) (V 4) (V 0) (V 1) (V 2)
           | 4 => segPiercesTri (V 4) (V 5) (V 0) (V 1) (V 2)
           | 5 => segPiercesTri (V 5) (V 3) (V 0) (V 1) (V 2)) ∧
         (match k with
           | 0 => inner ℝ (V 1 - V 0) (cross3 (V 4 - V 3) (V 5 - V 3))
           | 1 => inner ℝ (V 2 - V 1) (cross3 (V 4 - V 3) (V 5 - V 3))
           | 2 => inner ℝ (V 0 - V 2) (cross3 (V 4 - V 3) (V 5 - V 3))
           | 3 => -inner ℝ (V 4 - V 3) (cross3 (V 1 - V 0) (V 2 - V 0))
           | 4 => -inner ℝ (V 5 - V 4) (cross3 (V 1 - V 0) (V 2 - V 0))
           | 5 => -inner ℝ (V 3 - V 5) (cross3 (V 1 - V 0) (V 2 - V 0))) < 0)).card := by
     symm
     refine Finset.card_bij (fun k _ => embed k) ?_ ?_ ?_
     · intro k hk
       simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
       have hnotlt : ¬(G.h A < G.h B) := not_lt.mpr (le_of_lt hAB.2.2.2)
       have hdisjBA : G.antiDisj B A := fun i' j' h => hAB.2.2.1 j' i' h.symm
       refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
       · fin_cases k <;> exact ⟨by first | exact hAB.1 | exact hAB.2.1, by first | exact hAB.2.1 | exact hAB.1,
           by first | exact hAB.2.2.1 | exact hdisjBA, hk.1⟩
       · fin_cases k <;> simp only [embed, isTail, PLImmersionData.triNorm, OctT.edge, V, hAB.2.2.2, hnotlt, ↓reduceIte, neg_lt_zero] at hk ⊢ <;>
           exact not_lt.mpr (le_of_lt hk.2)
       · fin_cases k <;> simp only [embed, toPair, hAB.2.2.2, hnotlt, ↓reduceIte]
     · intro k1 _ k2 _ h
       fin_cases k1 <;> fin_cases k2 <;> simp [embed, hAB_ne, hAB_ne.symm] at h ⊢
     · intro ⟨s, i, t⟩ hmem
       have hmemC : (s, i, t) ∈ Cross := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
       have hne_in := hCross_in_ne (s, i, t) hmemC
       simp only [Cross, isTail, toPair, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
       obtain ⟨⟨⟨hs, ht, hdisj, hp⟩, hntail⟩, htp⟩ := hmem
       by_cases hlt : G.h t < G.h s
       · simp only [hlt, ↓reduceIte, Prod.mk.injEq, not_lt] at htp hntail
         rcases htp with ⟨rfl, rfl⟩
         have hneg : inner ℝ (G.p (s.edge i).2 - G.p (s.edge i).1) (G.triNorm t) < 0 := lt_of_le_of_ne hntail hne_in
         fin_cases i
         · exact ⟨0, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge] using ⟨hp, hneg⟩, rfl⟩
         · exact ⟨1, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge] using ⟨hp, hneg⟩, rfl⟩
         · exact ⟨2, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge] using ⟨hp, hneg⟩, rfl⟩
       · simp only [hlt, ↓reduceIte, Prod.mk.injEq, not_lt] at htp hntail
         rcases htp with ⟨rfl, rfl⟩
         have hpos : 0 < inner ℝ (G.p (s.edge i).2 - G.p (s.edge i).1) (G.triNorm t) := lt_of_le_of_ne hntail hne_in.symm
         fin_cases i
         · exact ⟨3, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge, neg_lt_zero] using ⟨hp, hpos⟩, rfl⟩
         · exact ⟨4, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge, neg_lt_zero] using ⟨hp, hpos⟩, rfl⟩
         · exact ⟨5, by simpa [V, PLImmersionData.edgePierces, PLImmersionData.triNorm, OctT.edge, neg_lt_zero] using ⟨hp, hpos⟩, rfl⟩
   rw [hT_bij, hH_bij]; exact hpair_eq
 let Cross_int := Cross.filter (fun sit => (sit.1.oppTri sit.2.1).sz = true)
 let Cross_bd := Cross.filter (fun sit => (sit.1.oppTri sit.2.1).sz = false)
 have hInt_eq : (Cross_int.filter isTail).card = (Cross_int.filter (fun x => ¬isTail x)).card := by
   let flip : OctT G.N × Fin 3 × OctT G.N -> OctT G.N × Fin 3 × OctT G.N :=
     fun sit => (sit.1.oppTri sit.2.1, sit.1.oppIdx sit.2.1, sit.2.2)
   have hflip_invol : ∀ sit, flip (flip sit) = sit := fun ⟨s, i, t⟩ => by
     dsimp only [flip]; rw [(OctT.opp_invol s i).1, (OctT.opp_invol s i).2]
   have hflip_mem : ∀ sit ∈ Cross_int, flip sit ∈ Cross_int := by
     intro ⟨s, i, t⟩ hmem
     simp only [Cross_int, Cross, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
     obtain ⟨⟨hs, ht, hdisj, hp⟩, hs'⟩ := hmem
     have hed := OctT.opp_edge s i
     have hp' : G.edgePierces (s.oppTri i) (s.oppIdx i) t := by
       dsimp only [PLImmersionData.edgePierces]; rw [hed]
       exact (segPiercesTri_symm _ _ _ _ _).mp hp
     have hdisj' : G.antiDisj (s.oppTri i) t := by
       apply G.antiDisj_of_edgePierces _ _ hp'
       · intro j; rw [hed]; fin_cases i
         · exact hdisj 1 j
         · exact hdisj 2 j
         · exact hdisj 0 j
       · intro j; rw [hed]; fin_cases i
         · exact hdisj 0 j
         · exact hdisj 1 j
         · exact hdisj 2 j
     exact ⟨⟨hs', ht, hdisj', hp'⟩, by rw [(OctT.opp_invol s i).1]; exact hs⟩
   have hflip_tail : ∀ sit ∈ Cross_int, (isTail (flip sit) ↔ ¬isTail sit) := by
     intro ⟨s, i, t⟩ hmem
     have hmemC : (s, i, t) ∈ Cross := (Finset.mem_filter.mp hmem).1
     have hsep := hCross_hsep (s, i, t) hmemC
     have hne_in := hCross_in_ne (s, i, t) hmemC
     have hadj := G.height_adj s i
     have hed := OctT.opp_edge s i
     have hin_neg : inner ℝ (G.p ((s.oppTri i).edge (s.oppIdx i)).2 - G.p ((s.oppTri i).edge (s.oppIdx i)).1) (G.triNorm t) =
         -inner ℝ (G.p (s.edge i).2 - G.p (s.edge i).1) (G.triNorm t) := by
       rw [hed]; dsimp only
       rw [show G.p (s.edge i).1 - G.p (s.edge i).2 = -(G.p (s.edge i).2 - G.p (s.edge i).1) by abel, inner_neg_left]
     have hlt_iff : G.h t < G.h (s.oppTri i) ↔ G.h t < G.h s := by
       dsimp only at hsep
       rw [abs_lt] at hadj
       have := G.hc_h
       rcases le_or_gt (G.h t) (G.h s) with h1 | h1
       · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hsep
         constructor <;> intro h <;> linarith
       · rw [abs_of_neg (sub_neg.mpr h1)] at hsep
         constructor <;> intro h <;> linarith
     dsimp only [isTail, flip]
     rw [hin_neg]
     by_cases hlt : G.h t < G.h s
     · have hlt' : G.h t < G.h (s.oppTri i) := hlt_iff.mpr hlt
       simp only [hlt, hlt', ↓reduceIte, neg_pos, not_lt]
       exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne_in⟩
     · have hlt' : ¬(G.h t < G.h (s.oppTri i)) := mt hlt_iff.mp hlt
       simp only [hlt, hlt', ↓reduceIte, neg_lt_zero, not_lt]
       exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne_in.symm⟩
   refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
   · intro x hx
     simp only [Finset.mem_filter] at hx ⊢
     exact ⟨hflip_mem x hx.1, fun h => (hflip_tail x hx.1).mp h hx.2⟩
   · intro x1 _ x2 _ h
     have := congrArg flip h; rwa [hflip_invol, hflip_invol] at this
   · intro y hy
     simp only [Finset.mem_filter] at hy
     have hx_mem := hflip_mem y hy.1
     refine ⟨flip y, Finset.mem_filter.mpr ⟨hx_mem, (hflip_tail y hy.1).mpr hy.2⟩, hflip_invol y⟩
 have hBd_eq : (Cross_bd.filter isTail).card = (Cross_bd.filter (fun x => ¬isTail x)).card := by
   have hsplit : ∀ P : OctT G.N × Fin 3 × OctT G.N -> Prop, [DecidablePred P] →
       (Cross.filter P).card = (Cross_int.filter P).card + (Cross_bd.filter P).card := by
     intro P _
     have hunion : Cross.filter P = Cross_int.filter P ∪ Cross_bd.filter P := by
       ext x; simp only [Cross_int, Cross_bd, Finset.mem_union, Finset.mem_filter]
       cases h : (x.1.oppTri x.2.1).sz <;> simp [h]
     have hdisj : Disjoint (Cross_int.filter P) (Cross_bd.filter P) := by
       rw [Finset.disjoint_left]; intro x h1 h2
       simp only [Cross_int, Cross_bd, Finset.mem_filter] at h1 h2
       rw [h1.1.2] at h2; cases h2.1.2
     rw [hunion, Finset.card_union_of_disjoint hdisj]
   have h1 := hsplit isTail
   have h2 := hsplit (fun x => ¬isTail x)
   omega
 let KSet : Finset (Fin (2 * G.N) × OctT G.N) :=
   Finset.univ.filter (fun jt =>
     jt.2.sz = true /\ G.antiDisj (eqTri G.N jt.1) jt.2 /\ G.edgePierces (eqTri G.N jt.1) 1 jt.2)
 have hK_eq : G.crossingCount = KSet.card := by
   unfold PLImmersionData.crossingCount; congr 1
 let K_tail : Finset (Fin (2 * G.N) × OctT G.N) := KSet.filter (fun jt => isTail (eqTri G.N jt.1, 1, jt.2))
 let K_head : Finset (Fin (2 * G.N) × OctT G.N) := KSet.filter (fun jt => ¬isTail (eqTri G.N jt.1, 1, jt.2))
 have hNeg_iff : ∀ (j : Fin (2 * G.N)) (t : OctT G.N),
     ((j, t) ∈ KSet ↔ (eqTriNeg G.N j, 1, t) ∈ Cross_bd) ∧
     ((j, t) ∈ KSet -> (isTail (eqTriNeg G.N j, 1, t) ↔ isTail (eqTri G.N j, 1, t))) := by
   intro j t
   obtain ⟨hszN, hsyN, hoppN, hoppIdxN, hedgeN⟩ := eqTriNeg_props G.N j
   have hed_p : G.p ((eqTriNeg G.N j).edge 1).1 = G.p ((eqTri G.N j).edge 1).1 ∧
       G.p ((eqTriNeg G.N j).edge 1).2 = G.p ((eqTri G.N j).edge 1).2 := by
     rw [hedgeN]; exact ⟨G.p_even _, G.p_even _⟩
   have hp_iff : G.edgePierces (eqTriNeg G.N j) 1 t ↔ G.edgePierces (eqTri G.N j) 1 t := by
     dsimp only [PLImmersionData.edgePierces]; rw [hed_p.1, hed_p.2]
   have hmem_iff : (j, t) ∈ KSet ↔ (eqTriNeg G.N j, 1, t) ∈ Cross_bd := by
     simp only [KSet, Cross_bd, Cross, Finset.mem_filter, Finset.mem_univ, true_and, hszN,
       hoppN, OctT.neg, eqTri_sz, Bool.not_true]
     constructor
     · rintro ⟨ht, hdisj, hp⟩
       have hpN := hp_iff.mpr hp
       have hdisjN : G.antiDisj (eqTriNeg G.N j) t := by
         apply G.antiDisj_of_edgePierces _ _ hpN
         · intro k; rw [hedgeN]; dsimp only; rw [OctV.canon_neg]; exact hdisj 1 k
         · intro k; rw [hedgeN]; dsimp only; rw [OctV.canon_neg]; exact hdisj 2 k
       exact ⟨⟨ht, hdisjN, hpN⟩, trivial⟩
     · rintro ⟨⟨ht, hdisjN, hpN⟩, _⟩
       have hp := hp_iff.mp hpN
       have hdisj : G.antiDisj (eqTri G.N j) t := by
         apply G.antiDisj_of_edgePierces _ _ hp
         · intro k
           have h1 := hdisjN 1 k
           change ((eqTriNeg G.N j).edge 1).1.canon _ ≠ _ at h1
           rw [hedgeN] at h1; dsimp only at h1; rwa [OctV.canon_neg] at h1
         · intro k
           have h1 := hdisjN 2 k
           change ((eqTriNeg G.N j).edge 1).2.canon _ ≠ _ at h1
           rw [hedgeN] at h1; dsimp only at h1; rwa [OctV.canon_neg] at h1
       exact ⟨ht, hdisj, hp⟩
   refine ⟨hmem_iff, ?_⟩
   intro hK
   have hC1 : (eqTri G.N j, 1, t) ∈ Cross := by
     simp only [KSet, Cross, Finset.mem_filter, Finset.mem_univ, true_and, eqTri_sz] at hK ⊢
     exact hK
   have hsep := hCross_hsep _ hC1
   have hadj : |G.h (eqTri G.N j) - G.h (eqTriNeg G.N j)| < G.c_h / 2 := by
     rw [<- G.h_even (eqTri G.N j)]; exact G.height_adj (eqTri G.N j).neg 1
   have hlt_iff : G.h t < G.h (eqTriNeg G.N j) ↔ G.h t < G.h (eqTri G.N j) := by
     dsimp only at hsep
     rw [abs_lt] at hadj
     have := G.hc_h
     rcases le_or_gt (G.h t) (G.h (eqTri G.N j)) with h1 | h1
     · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hsep
       constructor <;> intro h <;> linarith
     · rw [abs_of_neg (sub_neg.mpr h1)] at hsep
       constructor <;> intro h <;> linarith
   dsimp only [isTail]
   rw [hed_p.1, hed_p.2]
   by_cases hlt : G.h t < G.h (eqTri G.N j)
   · simp only [hlt, hlt_iff.mpr hlt, ↓reduceIte]
   · simp only [hlt, mt hlt_iff.mp hlt, ↓reduceIte]
 have hBd_double : ∀ (P : OctT G.N × Fin 3 × OctT G.N -> Prop) [DecidablePred P],
     (∀ (j : Fin (2 * G.N)) (t : OctT G.N), (j, t) ∈ KSet -> (P (eqTriNeg G.N j, 1, t) ↔ P (eqTri G.N j, 1, t))) →
     (Cross_bd.filter P).card = 2 * (KSet.filter (fun jt => P (eqTri G.N jt.1, 1, jt.2))).card := by
   intro P _ hP_inv
   let BdPos := (Cross_bd.filter P).filter (fun sit => sit.1.sy = true)
   let BdNeg := (Cross_bd.filter P).filter (fun sit => sit.1.sy = false)
   have hpart : Cross_bd.filter P = BdPos ∪ BdNeg := by
     ext x; simp only [BdPos, BdNeg, Finset.mem_union, Finset.mem_filter]
     cases h : x.1.sy <;> simp [h]
   have hdisj : Disjoint BdPos BdNeg := by
     rw [Finset.disjoint_left]; intro x h1 h2
     simp only [BdPos, BdNeg, Finset.mem_filter] at h1 h2
     rw [h1.2] at h2; cases h2.2
   have hPos_card : BdPos.card = (KSet.filter (fun jt => P (eqTri G.N jt.1, 1, jt.2))).card := by
     symm
     refine Finset.card_bij (fun jt _ => (eqTri G.N jt.1, 1, jt.2)) ?_ ?_ ?_
     · intro ⟨j, t⟩ hmem
       simp only [KSet, BdPos, Cross_bd, Cross, Finset.mem_filter, Finset.mem_univ, true_and, eqTri_sz] at hmem ⊢
       have hsy : (eqTri G.N j).sy = true := by unfold eqTri; split_ifs <;> rfl
       have hopp_sz : ((eqTri G.N j).oppTri 1).sz = false := by
         have hne := (OctT.oppTri_sz_ne_iff_equator (eqTri G.N j) 1).mpr
           (by rw [eqTri_edge_one]; exact ⟨eqVert_c _ _, eqVert_c _ _⟩)
         rw [eqTri_sz] at hne
         cases h : ((eqTri G.N j).oppTri 1).sz <;> simp_all
       exact ⟨⟨⟨hmem.1, hopp_sz⟩, hmem.2⟩, hsy⟩
     · intro ⟨j1, t1⟩ _ ⟨j2, t2⟩ _ h
       simp only [Prod.mk.injEq] at h
       exact Prod.ext (eqTri_inj G.N h.1) h.2.2
     · intro ⟨s, i, t⟩ hmem
       simp only [BdPos, Cross_bd, Cross, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
       obtain ⟨⟨⟨⟨hs, ht, hdisj, hp⟩, hs'⟩, hP⟩, hsy⟩ := hmem
       have heqc : (s.edge i).1.c = 0 /\ (s.edge i).2.c = 0 :=
         (OctT.oppTri_sz_ne_iff_equator s i).mp (by rw [hs, hs']; decide)
       rcases equator_edge_eq_eqTri s i hs heqc with ⟨_, j, rfl, rfl⟩ | ⟨hsyf, _⟩
       · exact ⟨(j, t), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hdisj, hp⟩, hP⟩, rfl⟩
       · rw [hsy] at hsyf; cases hsyf
   have hNeg_card : BdNeg.card = (KSet.filter (fun jt => P (eqTri G.N jt.1, 1, jt.2))).card := by
     symm
     refine Finset.card_bij (fun jt _ => (eqTriNeg G.N jt.1, 1, jt.2)) ?_ ?_ ?_
     · intro ⟨j, t⟩ hmem
       simp only [Finset.mem_filter] at hmem
       refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hNeg_iff j t).1.mp hmem.1,
         (hP_inv j t hmem.1).mpr hmem.2⟩, (eqTriNeg_props G.N j).2.1⟩
     · intro ⟨j1, t1⟩ _ ⟨j2, t2⟩ _ h
       simp only [Prod.mk.injEq] at h
       exact Prod.ext (eqTriNeg_inj G.N h.1) h.2.2
     · intro ⟨s, i, t⟩ hmem
       simp only [BdNeg, Cross_bd, Cross, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
       obtain ⟨⟨⟨⟨hs, ht, hdisj, hp⟩, hs'⟩, hP⟩, hsy⟩ := hmem
       have heqc : (s.edge i).1.c = 0 /\ (s.edge i).2.c = 0 :=
         (OctT.oppTri_sz_ne_iff_equator s i).mp (by rw [hs, hs']; decide)
       rcases equator_edge_eq_eqTri s i hs heqc with ⟨hsyt, _⟩ | ⟨_, j, hopp_eq, hidx_eq⟩
       · rw [hsy] at hsyt; cases hsyt
       · have hs_eq : s = eqTriNeg G.N j := by
           have := (OctT.opp_invol s i).1
           rw [hopp_eq, hidx_eq] at this; exact this.symm
         have hi_eq : i = 1 := by
           have := (OctT.opp_invol s i).2
           rw [hopp_eq, hidx_eq] at this
           have hidx1 : (eqTri G.N j).neg.oppIdx 1 = 1 := by
             unfold OctT.oppIdx OctT.rawOfEdge
             have h1 : fin3Rev 1 = 1 := rfl
             cases (eqTri G.N j).neg.parity <;> cases ((eqTri G.N j).neg.oppRaw 1).parity <;> simp [h1]
           exact this.symm.trans hidx1
         subst hs_eq; subst hi_eq
         have hmemB : (eqTriNeg G.N j, 1, t) ∈ Cross_bd := by
           simp only [Cross_bd, Cross, Finset.mem_filter, Finset.mem_univ, true_and]
           exact ⟨⟨hs, ht, hdisj, hp⟩, hs'⟩
         have hK := (hNeg_iff j t).1.mpr hmemB
         exact ⟨(j, t), Finset.mem_filter.mpr ⟨hK, (hP_inv j t hK).mp hP⟩, rfl⟩
   rw [hpart, Finset.card_union_of_disjoint hdisj, hPos_card, hNeg_card]; omega
 have h2a := hBd_double isTail (fun j t hK => (hNeg_iff j t).2 hK)
 have h2b := hBd_double (fun x => ¬isTail x) (fun j t hK => not_congr ((hNeg_iff j t).2 hK))
 have ha_eq_b : K_tail.card = K_head.card := by
   change (KSet.filter (fun jt => isTail (eqTri G.N jt.1, 1, jt.2))).card =
          (KSet.filter (fun jt => ¬isTail (eqTri G.N jt.1, 1, jt.2))).card
   omega
 have hK_sum : KSet.card = K_tail.card + K_head.card := by
   have hunion : KSet = K_tail ∪ K_head := by
     ext x; simp only [K_tail, K_head, Finset.mem_union, Finset.mem_filter]
     by_cases h : isTail (eqTri G.N x.1, 1, x.2) <;> simp [h]
   have hdisj : Disjoint K_tail K_head := by
     rw [Finset.disjoint_left]; intro x h1 h2
     simp only [K_tail, K_head, Finset.mem_filter] at h1 h2
     exact h2.2 h1.2
   rw [hunion, Finset.card_union_of_disjoint hdisj]
 rw [hK_eq, hK_sum, ha_eq_b]
 exact ⟨K_head.card, rfl⟩
lemma continuous_det3_right (u v : E3) : Continuous (fun w : E3 => det3 u v w) := by
 have h : (fun w : E3 => det3 u v w) = fun w => inner ℝ (cross3 u v) w := rfl
 rw [h]; exact continuous_const.inner continuous_id
lemma continuous_det3_comp {α : Type*} [TopologicalSpace α] {f g h : α -> E3}
   (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
   Continuous (fun p => det3 (f p) (g p) (h p)) := by
 have h1 : ∀ k : Fin 3, Continuous (fun p => f p k) := fun k => (continuous_e3_coord k).comp hf
 have h2 : ∀ k : Fin 3, Continuous (fun p => g p k) := fun k => (continuous_e3_coord k).comp hg
 have h3 : ∀ k : Fin 3, Continuous (fun p => h p k) := fun k => (continuous_e3_coord k).comp hh
 have heq : (fun p => det3 (f p) (g p) (h p)) = fun p =>
     (f p 1 * g p 2 - f p 2 * g p 1) * h p 0 +
     (f p 2 * g p 0 - f p 0 * g p 2) * h p 1 +
     (f p 0 * g p 1 - f p 1 * g p 0) * h p 2 := by
   ext p; exact det3_eq (f p) (g p) (h p)
 rw [heq]
 exact ((((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))).mul (h3 0)).add
   ((((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))).mul (h3 1)) |>.add
   ((((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))).mul (h3 2))
lemma exists_not_segMeetsTri_ball {a b v0 v1 v2 : E3} (hmiss : ¬ segMeetsTri a b v0 v1 v2) :
   ∃ η : ℝ, 0 < η /\ ∀ a' b' : E3, ‖a' - a‖ < η -> ‖b' - b‖ < η -> ¬ segMeetsTri a' b' v0 v1 v2 := by
 let K : Set (ℝ × ℝ × ℝ) := {x | 0 <= x.1 /\ x.1 <= 1 /\ 0 <= x.2.1 /\ 0 <= x.2.2 /\ x.2.1 + x.2.2 <= 1}
 have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
   rintro ⟨u, b1, b2⟩ ⟨hu0, hu1, hb1, hb2, hbs⟩
   exact ⟨⟨hu0, hu1⟩, ⟨hb1, by linarith⟩, ⟨hb2, by linarith⟩⟩
 have hK_closed : IsClosed K := by
   have h1 : IsClosed {x : ℝ × ℝ × ℝ | 0 <= x.1} := isClosed_le continuous_const continuous_fst
   have h2 : IsClosed {x : ℝ × ℝ × ℝ | x.1 <= 1} := isClosed_le continuous_fst continuous_const
   have h3 : IsClosed {x : ℝ × ℝ × ℝ | 0 <= x.2.1} := isClosed_le continuous_const (continuous_fst.comp continuous_snd)
   have h4 : IsClosed {x : ℝ × ℝ × ℝ | 0 <= x.2.2} := isClosed_le continuous_const (continuous_snd.comp continuous_snd)
   have h5 : IsClosed {x : ℝ × ℝ × ℝ | x.2.1 + x.2.2 <= 1} :=
     isClosed_le ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)) continuous_const
   exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
 have hK_compact : IsCompact K :=
   (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hK_closed hK_sub
 have hK_ne : K.Nonempty := ⟨(0, 0, 0), by norm_num [K]⟩
 let f : ℝ × ℝ × ℝ -> ℝ := fun x =>
   ‖((1 - x.1) • a + x.1 • b) - ((1 - x.2.1 - x.2.2) • v0 + x.2.1 • v1 + x.2.2 • v2)‖
 have hf_cont : Continuous f := by
   have hu : Continuous (fun x : ℝ × ℝ × ℝ => x.1) := continuous_fst
   have hb1 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1) := continuous_fst.comp continuous_snd
   have hb2 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) := continuous_snd.comp continuous_snd
   exact ((((continuous_const.sub hu).smul continuous_const).add (hu.smul continuous_const)).sub
     (((((continuous_const.sub hb1).sub hb2).smul continuous_const).add (hb1.smul continuous_const)).add
       (hb2.smul continuous_const))).norm
 obtain ⟨xm, hxm_mem, hxm_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
 have hm_pos : 0 < f xm := by
   refine lt_of_le_of_ne (norm_nonneg _) (fun h0 => hmiss ?_)
   have heq := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
   rcases hxm_mem with ⟨hu0, hu1, hb1, hb2, hbs⟩
   exact ⟨xm.1, 1 - xm.2.1 - xm.2.2, xm.2.1, xm.2.2, hu0, hu1, by linarith, hb1, hb2, by ring, heq⟩
 refine ⟨f xm / 2, by linarith, fun a' b' ha' hb' hmeet => ?_⟩
 rcases hmeet with ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
 have hmem : (u, b1, b2) ∈ K := ⟨hu0, hu1, hb1, hb2, by linarith⟩
 have hle : f xm <= f (u, b1, b2) := hxm_min hmem
 have hb0' : b0 = 1 - b1 - b2 := by linarith
 have hdiff : ((1 - u) • a + u • b) - ((1 - b1 - b2) • v0 + b1 • v1 + b2 • v2) =
     (1 - u) • (a - a') + u • (b - b') := by
   rw [<- hb0', <- heq]; apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
 have hbd : f (u, b1, b2) < f xm / 2 := by
   change ‖((1 - u) • a + u • b) - ((1 - b1 - b2) • v0 + b1 • v1 + b2 • v2)‖ < f xm / 2
   rw [hdiff]
   have h1 : ‖(1 - u) • (a - a')‖ <= (1 - u) * ‖a' - a‖ := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev]
   have h2 : ‖u • (b - b')‖ <= u * ‖b' - b‖ := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0, norm_sub_rev]
   have htr := norm_add_le ((1 - u) • (a - a')) (u • (b - b'))
   have hmax : (1 - u) * ‖a' - a‖ + u * ‖b' - b‖ <= max ‖a' - a‖ ‖b' - b‖ := by
     nlinarith [le_max_left ‖a' - a‖ ‖b' - b‖, le_max_right ‖a' - a‖ ‖b' - b‖]
   have hmlt : max ‖a' - a‖ ‖b' - b‖ < f xm / 2 := max_lt ha' hb'
   linarith
 linarith
lemma exists_segPiercesTri_ball {a b v0 v1 v2 : E3} (hgp : GenPos5 a b v0 v1 v2)
   (hp : segPiercesTri a b v0 v1 v2) :
   ∃ η : ℝ, 0 < η /\ ∀ a' b' : E3, ‖a' - a‖ < η -> ‖b' - b‖ < η →
     GenPos5 a' b' v0 v1 v2 /\ segPiercesTri a' b' v0 v1 v2 := by
 let cu0 : E3 × E3 -> ℝ := fun q => -det3 (v1 - v0) (v2 - v0) (q.1 - v0)
 let cu1 : E3 × E3 -> ℝ := fun q => det3 (v1 - v0) (v2 - v0) (q.2 - v0)
 let cb0 : E3 × E3 -> ℝ := fun q => det3 (q.2 - q.1) (v1 - q.1) (v2 - q.1)
 let cb1 : E3 × E3 -> ℝ := fun q => det3 (q.2 - q.1) (v2 - q.1) (v0 - q.1)
 let cb2 : E3 × E3 -> ℝ := fun q => det3 (q.2 - q.1) (v0 - q.1) (v1 - q.1)
 have hcu0_c : Continuous cu0 := ((continuous_det3_right _ _).comp (continuous_fst.sub continuous_const)).neg
 have hcu1_c : Continuous cu1 := (continuous_det3_right _ _).comp (continuous_snd.sub continuous_const)
 have hsub21 : Continuous (fun q : E3 × E3 => q.2 - q.1) := continuous_snd.sub continuous_fst
 have hv0f : Continuous (fun q : E3 × E3 => v0 - q.1) := continuous_const.sub continuous_fst
 have hv1f : Continuous (fun q : E3 × E3 => v1 - q.1) := continuous_const.sub continuous_fst
 have hv2f : Continuous (fun q : E3 × E3 => v2 - q.1) := continuous_const.sub continuous_fst
 have hcb0_c : Continuous cb0 := continuous_det3_comp hsub21 hv1f hv2f
 have hcb1_c : Continuous cb1 := continuous_det3_comp hsub21 hv2f hv0f
 have hcb2_c : Continuous cb2 := continuous_det3_comp hsub21 hv0f hv1f
 have hsigns := (segPiercesTri_iff_signs hgp).mp hp
 let U : Set (E3 × E3) :=
   {q | cu0 q ≠ 0 /\ cu1 q ≠ 0 /\ cb0 q ≠ 0 /\ cb1 q ≠ 0 /\ cb2 q ≠ 0 ∧
        0 < cu0 q * cu1 q /\ 0 < cu0 q * cb0 q /\ 0 < cu0 q * cb1 q /\ 0 < cu0 q * cb2 q}
 have hU_open : IsOpen U :=
   (isOpen_ne_fun hcu0_c continuous_const).inter
     ((isOpen_ne_fun hcu1_c continuous_const).inter
       ((isOpen_ne_fun hcb0_c continuous_const).inter
         ((isOpen_ne_fun hcb1_c continuous_const).inter
           ((isOpen_ne_fun hcb2_c continuous_const).inter
             ((isOpen_lt continuous_const (hcu0_c.mul hcu1_c)).inter
               ((isOpen_lt continuous_const (hcu0_c.mul hcb0_c)).inter
                 ((isOpen_lt continuous_const (hcu0_c.mul hcb1_c)).inter
                   (isOpen_lt continuous_const (hcu0_c.mul hcb2_c)))))))))
 have hab_mem : (a, b) ∈ U := ⟨neg_ne_zero.mpr hgp.1, hgp.2.1, hgp.2.2.1, hgp.2.2.2.1, hgp.2.2.2.2,
   hsigns.1, hsigns.2.1, hsigns.2.2.1, hsigns.2.2.2⟩
 obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (a, b) hab_mem
 refine ⟨η, hη_pos, fun a' b' ha' hb' => ?_⟩
 have hdist : dist (a', b') (a, b) < η := by
   rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rwa [dist_eq_norm], by rwa [dist_eq_norm]⟩
 have hmem := hball hdist
 have hgp' : GenPos5 a' b' v0 v1 v2 :=
   ⟨neg_ne_zero.mp hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1⟩
 exact ⟨hgp', (segPiercesTri_iff_signs hgp').mpr ⟨hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1,
   hmem.2.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.2⟩⟩
lemma exists_segPiercesTri_stable {a b v0 v1 v2 : E3}
   (h : (GenPos5 a b v0 v1 v2 /\ segPiercesTri a b v0 v1 v2) \/ ¬ segMeetsTri a b v0 v1 v2) :
   ∃ η : ℝ, 0 < η /\ ∀ a' b' : E3, ‖a' - a‖ < η -> ‖b' - b‖ < η →
     (segPiercesTri a' b' v0 v1 v2 ↔ segPiercesTri a b v0 v1 v2) := by
 rcases h with ⟨hgp, hp⟩ | hmiss
 · obtain ⟨η, hη, hball⟩ := exists_segPiercesTri_ball hgp hp
   exact ⟨η, hη, fun a' b' ha' hb' => iff_of_true (hball a' b' ha' hb').2 hp⟩
 · obtain ⟨η, hη, hball⟩ := exists_not_segMeetsTri_ball hmiss
   exact ⟨η, hη, fun a' b' ha' hb' =>
     iff_of_false (fun hp' => hball a' b' ha' hb' (segMeetsTri_of_segPiercesTri hp'))
       (fun hp => hmiss (segMeetsTri_of_segPiercesTri hp))⟩
lemma exists_add_one_genPos {α : Type*} [Fintype α] [DecidableEq α] (g : α -> E3)
   (hg_inj : ∀ i j, i ≠ j -> g i ≠ g j)
   (hg_ncol : ∀ i j k, i ≠ j -> i ≠ k -> j ≠ k -> cross3 (g j - g i) (g k - g i) ≠ 0)
   (hg_ncop : ∀ i j k l, i ≠ j -> i ≠ k -> i ≠ l -> j ≠ k -> j ≠ l -> k ≠ l →
     det3 (g j - g i) (g k - g i) (g l - g i) ≠ 0)
   (center : E3) {ε : ℝ} (hε : 0 < ε) :
   ∃ x : E3, ‖x - center‖ < ε ∧
     let g' : α ⊕ Unit -> E3 := Sum.elim g (fun _ => x)
     (∀ i j, i ≠ j -> g' i ≠ g' j) ∧
     (∀ i j k, i ≠ j -> i ≠ k -> j ≠ k -> cross3 (g' j - g' i) (g' k - g' i) ≠ 0) ∧
     (∀ i j k l, i ≠ j -> i ≠ k -> i ≠ l -> j ≠ k -> j ≠ l -> k ≠ l →
       det3 (g' j - g' i) (g' k - g' i) (g' l - g' i) ≠ 0) := by
 classical
 let e0 : E3 := mk3 1 0 0
 have he0 : e0 ≠ 0 := fun h => by have := congrArg (fun v : E3 => v 0) h; simp [e0] at this
 let S_pts : Finset (E3 × ℝ) := Finset.univ.image (fun i : α => (e0, inner ℝ e0 (g i)))
 let S_lines : Finset (E3 × ℝ) :=
   ((Finset.univ : Finset (α × α)).filter (fun p => p.1 ≠ p.2)).image (fun p =>
     let w := Classical.choose (exists_orth_ne_zero (g p.2 - g p.1))
     (w, inner ℝ w (g p.1)))
 let S_planes : Finset (E3 × ℝ) :=
   ((Finset.univ : Finset (α × α × α)).filter (fun p =>
     p.1 ≠ p.2.1 /\ p.1 ≠ p.2.2 /\ p.2.1 ≠ p.2.2)).image (fun p =>
     let n := cross3 (g p.2.1 - g p.1) (g p.2.2 - g p.1)
     (n, inner ℝ n (g p.1)))
 let S : Finset (E3 × ℝ) := S_pts ∪ S_lines ∪ S_planes
 have hS : ∀ p ∈ S, p.1 ≠ 0 := by
   intro p hp
   simp only [S, Finset.mem_union, S_pts, S_lines, S_planes, Finset.mem_image,
     Finset.mem_filter, Finset.mem_univ, true_and] at hp
   rcases hp with (⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩) | ⟨⟨i, j, k⟩, ⟨hij, hik, hjk⟩, rfl⟩
   · exact he0
   · exact (Classical.choose_spec (exists_orth_ne_zero (g j - g i))).1
   · exact hg_ncol i j k hij hik hjk
 obtain ⟨x, hx_dist, hx_avoid⟩ := exists_avoiding_planes S hS center hε
 have hx_ne : ∀ i : α, x ≠ g i := fun i heq =>
   hx_avoid (e0, inner ℝ e0 (g i))
     (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
     (by rw [heq])
 have hx_ncol : ∀ i j : α, i ≠ j -> cross3 (g j - g i) (x - g i) ≠ 0 := by
   intro i j hij hcr
   let w := Classical.choose (exists_orth_ne_zero (g j - g i))
   have hw_orth : inner ℝ w (g j - g i) = 0 := (Classical.choose_spec (exists_orth_ne_zero (g j - g i))).2
   have hu0 : g j - g i ≠ 0 := sub_ne_zero.mpr (hg_inj j i hij.symm)
   set u := g j - g i; set v := x - g i; set t := inner ℝ u v / ‖u‖ ^ 2
   have hsq : ‖v - t • u‖ ^ 2 = 0 := by
     have h1 : ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 = 0 := by
       rw [<- norm_sq_cross3, hcr, norm_zero]; norm_num
     rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, real_inner_comm u v]
     have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
     dsimp [t]; field_simp [hnu]; linarith
   have ht : x - g i = t • (g j - g i) := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
   have hin : inner ℝ w x = inner ℝ w (g i) := by
     have h0 : inner ℝ w (x - g i) = 0 := by rw [ht, inner_smul_right, hw_orth, mul_zero]
     rw [inner_sub_right] at h0; linarith
   exact hx_avoid (w, inner ℝ w (g i))
     (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
       ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))) hin
 have hx_ncop : ∀ i j k : α, i ≠ j -> i ≠ k -> j ≠ k -> det3 (g j - g i) (g k - g i) (x - g i) ≠ 0 := by
   intro i j k hij hik hjk hdet
   apply hx_avoid (cross3 (g j - g i) (g k - g i), inner ℝ (cross3 (g j - g i) (g k - g i)) (g i))
     (Finset.mem_union_right _ (Finset.mem_image.mpr
       ⟨(i, j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩, rfl⟩))
   rw [det3, inner_sub_right] at hdet; linarith
 have hdet_symm : ∀ a b c d : E3, det3 (b - a) (c - a) (d - a) = 0 ↔ det3 (a - b) (c - b) (d - b) = 0 :=
   fun a b c d => by have h : det3 (b - a) (c - a) (d - a) = -det3 (a - b) (c - b) (d - b) := by simp only [det3_eq, PiLp.sub_apply]; ring
                     rw [h, neg_eq_zero]
 have hdet_swap12 : ∀ a b c d : E3, det3 (b - a) (c - a) (d - a) = 0 ↔ det3 (c - a) (b - a) (d - a) = 0 :=
   fun a b c d => by have h : det3 (b - a) (c - a) (d - a) = -det3 (c - a) (b - a) (d - a) := by simp only [det3_eq, PiLp.sub_apply]; ring
                     rw [h, neg_eq_zero]
 have hdet_swap23 : ∀ a b c d : E3, det3 (b - a) (c - a) (d - a) = 0 ↔ det3 (b - a) (d - a) (c - a) = 0 :=
   fun a b c d => by have h : det3 (b - a) (c - a) (d - a) = -det3 (b - a) (d - a) (c - a) := by simp only [det3_eq, PiLp.sub_apply]; ring
                     rw [h, neg_eq_zero]
 have hcross_symm1 : ∀ a b c : E3, cross3 (b - a) (c - a) = 0 ↔ cross3 (c - a) (b - a) = 0 :=
   fun a b c => by rw [cross3_anticomm, neg_eq_zero]
 have hcross_symm2 : ∀ a b c : E3, cross3 (b - a) (c - a) = 0 ↔ cross3 (a - b) (c - b) = 0 :=
   fun a b c => by have h : cross3 (b - a) (c - a) = -cross3 (a - b) (c - b) := by apply e3_ext <;> simp [cross3] <;> ring
                   rw [h, neg_eq_zero]
 refine ⟨x, hx_dist, ?_, ?_, ?_⟩
 · rintro (i | ⟨⟩) (j | ⟨⟩) hij
   · exact hg_inj i j (fun h => hij (by rw [h]))
   · exact (hx_ne i).symm
   · exact hx_ne j
   · exact (hij rfl).elim
 · rintro (i | ⟨⟩) (j | ⟨⟩) (k | ⟨⟩) hij hik hjk
   · exact hg_ncol i j k (fun h => hij (by rw [h])) (fun h => hik (by rw [h])) (fun h => hjk (by rw [h]))
   · exact hx_ncol i j (fun h => hij (by rw [h]))
   · intro h; rw [hcross_symm1] at h; exact hx_ncol i k (fun h' => hik (by rw [h'])) h
   · exact (hjk rfl).elim
   · intro h; rw [hcross_symm2, hcross_symm1] at h; exact hx_ncol j k (fun h' => hjk (by rw [h'])) h
   · exact (hik rfl).elim
   · exact (hij rfl).elim
   · exact (hij rfl).elim
 · rintro (i | ⟨⟩) (j | ⟨⟩) (k | ⟨⟩) (l | ⟨⟩) hij hik hil hjk hjl hkl
   · exact hg_ncop i j k l (fun h => hij (by rw [h])) (fun h => hik (by rw [h])) (fun h => hil (by rw [h]))
       (fun h => hjk (by rw [h])) (fun h => hjl (by rw [h])) (fun h => hkl (by rw [h]))
   · exact hx_ncop i j k (fun h => hij (by rw [h])) (fun h => hik (by rw [h])) (fun h => hjk (by rw [h]))
   · intro h; rw [hdet_swap23] at h; exact hx_ncop i j l (fun e => hij (by rw [e])) (fun e => hil (by rw [e])) (fun e => hjl (by rw [e])) h
   · exact (hkl rfl).elim
   · intro h; rw [hdet_swap12, hdet_swap23] at h; exact hx_ncop i k l (fun e => hik (by rw [e])) (fun e => hil (by rw [e])) (fun e => hkl (by rw [e])) h
   · exact (hjl rfl).elim
   · exact (hjk rfl).elim
   · exact (hjk rfl).elim
   · intro h; rw [hdet_symm, hdet_swap12, hdet_swap23, hdet_swap12] at h
     exact hx_ncop j l k (fun e => hjl (by rw [e])) (fun e => hjk (by rw [e])) (fun e => hkl (by rw [e])) h
   · exact (hil rfl).elim
   · exact (hik rfl).elim
   · exact (hik rfl).elim
   · exact (hij rfl).elim
   · exact (hij rfl).elim
   · exact (hij rfl).elim
   · exact (hij rfl).elim
lemma exists_extend_genPos {α : Type*} [Fintype α] [DecidableEq α] (g : α -> E3)
   (hg_inj : ∀ i j, i ≠ j -> g i ≠ g j)
   (hg_ncol : ∀ i j k, i ≠ j -> i ≠ k -> j ≠ k -> cross3 (g j - g i) (g k - g i) ≠ 0)
   (hg_ncop : ∀ i j k l, i ≠ j -> i ≠ k -> i ≠ l -> j ≠ k -> j ≠ l -> k ≠ l →
     det3 (g j - g i) (g k - g i) (g l - g i) ≠ 0)
   (M : ℕ) (f : Fin M -> E3) {ε : ℝ} (hε : 0 < ε) :
   ∃ γ : Fin M -> E3,
     (∀ i, ‖γ i - f i‖ < ε) ∧
     let comb : α ⊕ Fin M -> E3 := Sum.elim g γ
     (∀ i j, i ≠ j -> comb i ≠ comb j) ∧
     (∀ i j k, i ≠ j -> i ≠ k -> j ≠ k -> cross3 (comb j - comb i) (comb k - comb i) ≠ 0) ∧
     (∀ i j k l, i ≠ j -> i ≠ k -> i ≠ l -> j ≠ k -> j ≠ l -> k ≠ l →
       det3 (comb j - comb i) (comb k - comb i) (comb l - comb i) ≠ 0) := by
 induction M with
 | zero =>
   refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
   · rintro (i | i) (j | j) hij
     · exact hg_inj i j (fun h => hij (by rw [h]))
     · exact Fin.elim0 j
     · exact Fin.elim0 i
     · exact Fin.elim0 i
   · rintro (i | i) (j | j) (k | k) hij hik hjk
     · exact hg_ncol i j k (fun h => hij (by rw [h])) (fun h => hik (by rw [h])) (fun h => hjk (by rw [h]))
     all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | exact Fin.elim0 k
   · rintro (i | i) (j | j) (k | k) (l | l) hij hik hil hjk hjl hkl
     · exact hg_ncop i j k l (fun h => hij (by rw [h])) (fun h => hik (by rw [h])) (fun h => hil (by rw [h]))
         (fun h => hjk (by rw [h])) (fun h => hjl (by rw [h])) (fun h => hkl (by rw [h]))
     all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | exact Fin.elim0 k | exact Fin.elim0 l
 | succ m ih =>
   obtain ⟨γ0, hdist0, hinj0, hncol0, hncop0⟩ := ih (fun i => f i.castSucc)
   obtain ⟨x, hx_dist, hinj1, hncol1, hncop1⟩ :=
     exists_add_one_genPos (Sum.elim g γ0) hinj0 hncol0 hncop0 (f (Fin.last m)) hε
   let γ : Fin (m + 1) -> E3 := Fin.snoc γ0 x
   let e_eq : α ⊕ Fin (m + 1) ≃ (α ⊕ Fin m) ⊕ Unit :=
     { toFun := fun s => match s with
         | Sum.inl a => Sum.inl (Sum.inl a)
         | Sum.inr i => Fin.lastCases (Sum.inr ()) (fun j => Sum.inl (Sum.inr j)) i
       invFun := fun s => match s with
         | Sum.inl (Sum.inl a) => Sum.inl a
         | Sum.inl (Sum.inr j) => Sum.inr j.castSucc
         | Sum.inr () => Sum.inr (Fin.last m)
       left_inv := fun s => by
         cases s with
         | inl a => rfl
         | inr i => refine Fin.lastCases ?_ ?_ i <;> simp
       right_inv := fun s => by
         rcases s with (a | j) | ⟨⟩ <;> simp }
   have hcomp : ∀ s : α ⊕ Fin (m + 1), Sum.elim g γ s = Sum.elim (Sum.elim g γ0) (fun _ => x) (e_eq s) := by
     rintro (a | i)
     · rfl
     · refine Fin.lastCases ?_ ?_ i <;> simp [γ, e_eq]
   refine ⟨γ, ?_, ?_, ?_, ?_⟩
   · intro i; refine Fin.lastCases ?_ ?_ i
     · simpa [γ] using hx_dist
     · intro j; simpa [γ] using hdist0 j
   · intro i j hij; rw [hcomp i, hcomp j]; exact hinj1 _ _ (fun h => hij (e_eq.injective h))
   · intro i j k hij hik hjk; rw [hcomp i, hcomp j, hcomp k]
     exact hncol1 _ _ _ (fun h => hij (e_eq.injective h)) (fun h => hik (e_eq.injective h)) (fun h => hjk (e_eq.injective h))
   · intro i j k l hij hik hil hjk hjl hkl; rw [hcomp i, hcomp j, hcomp k, hcomp l]
     exact hncop1 _ _ _ _ (fun h => hij (e_eq.injective h)) (fun h => hik (e_eq.injective h)) (fun h => hil (e_eq.injective h))
       (fun h => hjk (e_eq.injective h)) (fun h => hjl (e_eq.injective h)) (fun h => hkl (e_eq.injective h))
lemma PLImmersionData.shifted_eq_edge_disj_inc (G : PLImmersionData) (j : Fin (2 * G.N))
   (t : OctT G.N) (δ : ℝ) (hδ : 0 < δ)
   (hinc : (∃ k : Fin 3, ((eqTri G.N j).edge 1).1.canon (by have := G.hN; omega) = (t.vert k).canon (by have := G.hN; omega)) ∨
           (∃ k : Fin 3, ((eqTri G.N j).edge 1).2.canon (by have := G.hN; omega) = (t.vert k).canon (by have := G.hN; omega))) :
   let a := ((eqTri G.N j).edge 1).1
   let b := ((eqTri G.N j).edge 1).2
   ¬ segMeetsTri (G.p a + δ • G.n a) (G.p b + δ • G.n b) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) := by
 have hNpos : 0 < G.N := by have := G.hN; omega
 set s := eqTri G.N j
 set a := (s.edge 1).1
 set b := (s.edge 1).2
 have hmiss_has_a : ∀ t' : OctT G.N, (∃ k : Fin 3, t'.vert k = a) →
     ¬ segMeetsTri (G.p a + δ • G.n a) (G.p b + δ • G.n b) (G.p (t'.vert 0)) (G.p (t'.vert 1)) (G.p (t'.vert 2)) := by
   intro t' ⟨ka, hka⟩ ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
   by_cases hhas_b : ∃ kb : Fin 3, t'.vert kb = b
   · obtain ⟨kb, hkb⟩ := hhas_b
     have hori_a : 0 < inner ℝ (G.triNorm t') (G.n a) := by rw [<- hka]; exact G.ori_pos t' ka
     have hori_b : 0 < inner ℝ (G.triNorm t') (G.n b) := by rw [<- hkb]; exact G.ori_pos t' kb
     have hplane : ∀ (v : OctV G.N), (∃ k : Fin 3, t'.vert k = v) →
         inner ℝ (G.triNorm t') (G.p v - G.p (t'.vert 0)) = 0 := by
       rintro v ⟨k, rfl⟩
       fin_cases k <;> simp [PLImmersionData.triNorm, inner_cross3_left, inner_cross3_right]
     have hLHS : inner ℝ (G.triNorm t') (((1 - u) • (G.p a + δ • G.n a) + u • (G.p b + δ • G.n b)) - G.p (t'.vert 0)) =
         δ * ((1 - u) * inner ℝ (G.triNorm t') (G.n a) + u * inner ℝ (G.triNorm t') (G.n b)) := by
       have hde : ((1 - u) • (G.p a + δ • G.n a) + u • (G.p b + δ • G.n b)) - G.p (t'.vert 0) =
           (1 - u) • (G.p a - G.p (t'.vert 0)) + u • (G.p b - G.p (t'.vert 0)) +
           (δ * (1 - u)) • G.n a + (δ * u) • G.n b := by
         apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
       rw [hde, inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
         inner_smul_right, inner_smul_right, hplane a ⟨ka, hka⟩, hplane b ⟨kb, hkb⟩]
       ring
     have hRHS : inner ℝ (G.triNorm t') ((b0 • G.p (t'.vert 0) + b1 • G.p (t'.vert 1) + b2 • G.p (t'.vert 2)) - G.p (t'.vert 0)) = 0 := by
       have hb0' : b0 = 1 - b1 - b2 := by linarith
       have hde : (b0 • G.p (t'.vert 0) + b1 • G.p (t'.vert 1) + b2 • G.p (t'.vert 2)) - G.p (t'.vert 0) =
           b1 • (G.p (t'.vert 1) - G.p (t'.vert 0)) + b2 • (G.p (t'.vert 2) - G.p (t'.vert 0)) := by
         apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb0'] <;> ring
       rw [hde, inner_add_right, inner_smul_right, inner_smul_right]
       dsimp only [PLImmersionData.triNorm]; rw [inner_cross3_left, inner_cross3_right]; ring
     rw [heq] at hLHS
     have hpos : 0 < δ * ((1 - u) * inner ℝ (G.triNorm t') (G.n a) + u * inner ℝ (G.triNorm t') (G.n b)) := by
       apply mul_pos hδ
       by_cases hu : u = 0
       · subst hu; linarith [hori_a]
       · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
         have h1 : 0 <= (1 - u) * inner ℝ (G.triNorm t') (G.n a) := mul_nonneg (sub_nonneg.mpr hu1) (le_of_lt hori_a)
         have h2 : 0 < u * inner ℝ (G.triNorm t') (G.n b) := mul_pos hu_pos hori_b
         linarith
     linarith
   · push Not at hhas_b
     exact G.shifted_edge_disj_vshare s t' 1 δ hδ ⟨ka, hka⟩ hhas_b u b0 b1 b2 hu0 hu1 hb0 hb1 hb2 hbsum heq
 have hmiss_has_b : ∀ t' : OctT G.N, (∃ k : Fin 3, t'.vert k = b) →
     ¬ segMeetsTri (G.p a + δ • G.n a) (G.p b + δ • G.n b) (G.p (t'.vert 0)) (G.p (t'.vert 1)) (G.p (t'.vert 2)) := by
   intro t' ⟨kb, hkb⟩ hmeet
   by_cases hhas_a : ∃ ka : Fin 3, t'.vert ka = a
   · exact hmiss_has_a t' hhas_a hmeet
   · push Not at hhas_a
     rcases hmeet with ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
     exact G.shifted_edge_disj_vshare_right s t' 1 δ hδ ⟨kb, hkb⟩ hhas_a u b0 b1 b2 hu0 hu1 hb0 hb1 hb2 hbsum heq
 have hneg_meet : ∀ {p q : E3}, segMeetsTri p q (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) →
     segMeetsTri p q (G.p (t.neg.vert 0)) (G.p (t.neg.vert 1)) (G.p (t.neg.vert 2)) := by
   rintro p q ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
   refine ⟨u, b0, b2, b1, hu0, hu1, hb0, hb2, hb1, by linarith, ?_⟩
   rw [heq, OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, G.p_even, G.p_even, G.p_even]; abel
 rcases hinc with ⟨k, hk⟩ | ⟨k, hk⟩
 · rcases (OctV.canon_eq_iff hNpos _ _).mp hk with hsame | hneg
   · exact hmiss_has_a t ⟨k, hsame.symm⟩
   · let k' : Fin 3 := match k with | 0 => 0 | 1 => 2 | 2 => 1
     have hk' : t.neg.vert k' = a := by fin_cases k <;> simp [k', OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, hneg]
     exact fun h => hmiss_has_a t.neg ⟨k', hk'⟩ (hneg_meet h)
 · rcases (OctV.canon_eq_iff hNpos _ _).mp hk with hsame | hneg
   · exact hmiss_has_b t ⟨k, hsame.symm⟩
   · let k' : Fin 3 := match k with | 0 => 0 | 1 => 2 | 2 => 1
     have hk' : t.neg.vert k' = b := by fin_cases k <;> simp [k', OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, hneg]
     exact fun h => hmiss_has_b t.neg ⟨k', hk'⟩ (hneg_meet h)
lemma finset_exists_pos_le {ι : Type*} (S : Finset ι) (f : ι -> ℝ) (hf : ∀ i ∈ S, 0 < f i) :
   ∃ η : ℝ, 0 < η /\ ∀ i ∈ S, η <= f i := by
 by_cases hne : S.Nonempty
 · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S f hne
   exact ⟨f i0, hf i0 hi0, fun i hi => hmin i hi⟩
 · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
   exact ⟨1, zero_lt_one, fun i hi => (Finset.notMem_empty i hi).elim⟩
lemma finset_even_card_of_fpf_invol {α : Type*} [DecidableEq α] (S : Finset α) (f : α -> α)
   (hmem : ∀ x ∈ S, f x ∈ S) (hne : ∀ x ∈ S, f x ≠ x) (hinvol : ∀ x ∈ S, f (f x) = x) :
   Even S.card := by
 induction hn : S.card using Nat.strong_induction_on generalizing S with
 | h n ih =>
   by_cases hneS : S.Nonempty
   · obtain ⟨a, ha⟩ := hneS
     let b := f a
     have hb : b ∈ S := hmem a ha
     have hab : b ≠ a := hne a ha
     let S' := (S.erase b).erase a
     have hsub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
     have ha_in : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab.symm, ha⟩
     have hcard : S.card = S'.card + 2 := by
       have h1 : S'.card + 1 = (S.erase b).card := Finset.card_erase_add_one ha_in
       have h2 : (S.erase b).card + 1 = S.card := Finset.card_erase_add_one hb
       omega
     have hS'_ev : Even S'.card := by
       apply ih S'.card (by omega) S'
       · intro x hx
         have hxS : x ∈ S := hsub hx
         have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
         have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
         refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
         · intro hfxa; exact hxb (by have := congrArg f hfxa; rwa [hinvol x hxS] at this)
         · intro hfxb; exact hxa (by have := congrArg f hfxb; rwa [hinvol x hxS, hinvol a ha] at this)
       · intro x hx; exact hne x (hsub hx)
       · intro x hx; exact hinvol x (hsub hx)
       · rfl
     rw [<- hn, hcard]; exact hS'_ev.add ⟨1, rfl⟩
   · rw [Finset.not_nonempty_iff_eq_empty] at hneS; subst hneS; simp only [Finset.card_empty] at hn; rw [<- hn]; exact ⟨0, rfl⟩
lemma PLImmersionData.surf_crossings_even (G : PLImmersionData) (A B C : E3) :
   Even (∑ t ∈ Finset.univ.filter (fun t : OctT G.N => t.sz = true), ∑ i : Fin 3,
     if segPiercesTri (G.p (t.edge i).1) (G.p (t.edge i).2) A B C then 1 else 0) := by
 classical
 let PosTris : Finset (OctT G.N) := Finset.univ.filter (fun t => t.sz = true)
 let E_all : Finset (OctT G.N × Fin 3) := PosTris ×ˢ Finset.univ
 let P_surf : OctT G.N × Fin 3 -> Prop := fun ti =>
   segPiercesTri (G.p (ti.1.edge ti.2).1) (G.p (ti.1.edge ti.2).2) A B C
 have heq_card : (∑ t ∈ PosTris, ∑ i : Fin 3,
     if segPiercesTri (G.p (t.edge i).1) (G.p (t.edge i).2) A B C then 1 else 0) =
     (E_all.filter P_surf).card := by
   rw [Finset.card_filter, Finset.sum_product]
 rw [heq_card]
 let E_int := (E_all.filter P_surf).filter (fun ti => (ti.1.oppTri ti.2).sz = true)
 let E_bd := (E_all.filter P_surf).filter (fun ti => (ti.1.oppTri ti.2).sz = false)
 have hpart : E_all.filter P_surf = E_int ∪ E_bd := by
   ext x; simp only [E_int, E_bd, Finset.mem_union, Finset.mem_filter]
   cases h : (x.1.oppTri x.2).sz <;> simp [h]
 have hdisj : Disjoint E_int E_bd := by
   rw [Finset.disjoint_left]; intro x h1 h2; simp only [E_int, E_bd, Finset.mem_filter] at h1 h2
   rw [h1.2] at h2; cases h2.2
 rw [hpart, Finset.card_union_of_disjoint hdisj]
 apply Even.add
 · let inv : OctT G.N × Fin 3 -> OctT G.N × Fin 3 := fun ti => (ti.1.oppTri ti.2, ti.1.oppIdx ti.2)
   refine finset_even_card_of_fpf_invol E_int inv ?_ ?_ ?_
   · intro ⟨t, i⟩ hx
     simp only [E_int, E_all, PosTris, P_surf, inv, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true] at hx ⊢
     refine ⟨⟨hx.2, ?_⟩, by rw [(OctT.opp_invol t i).1]; exact hx.1.1⟩
     rw [OctT.opp_edge]; exact (segPiercesTri_symm _ _ _ _ _).mp hx.1.2
   · intro ⟨t, i⟩ _ h
     exact OctT.oppRaw_ne t (t.rawOfEdge i) (congrArg Prod.fst h)
   · intro ⟨t, i⟩ _
     dsimp only [inv]; rw [(OctT.opp_invol t i).1, (OctT.opp_invol t i).2]
 · let E_bd_pos := E_bd.filter (fun ti => ti.1.sy = true)
   let E_bd_neg := E_bd.filter (fun ti => ti.1.sy = false)
   have hp2 : E_bd = E_bd_pos ∪ E_bd_neg := by
     ext x; simp only [E_bd_pos, E_bd_neg, Finset.mem_union, Finset.mem_filter]
     cases h : x.1.sy <;> simp [h]
   have hd2 : Disjoint E_bd_pos E_bd_neg := by
     rw [Finset.disjoint_left]; intro x h1 h2; simp only [E_bd_pos, E_bd_neg, Finset.mem_filter] at h1 h2
     rw [h1.2] at h2; cases h2.2
   rw [hp2, Finset.card_union_of_disjoint hd2]
   have hcard_eq2 : E_bd_pos.card = E_bd_neg.card := by
     let J_set : Finset (Fin (2 * G.N)) := Finset.univ.filter (fun j => P_surf (eqTri G.N j, 1))
     have hpos_J : E_bd_pos.card = J_set.card := by
       symm
       refine Finset.card_bij (fun j _ => (eqTri G.N j, 1)) ?_ ?_ ?_
       · intro j hj
         simp only [J_set, Finset.mem_filter, Finset.mem_univ, true_and] at hj
         have hsy : (eqTri G.N j).sy = true := by unfold eqTri; split_ifs <;> rfl
         have hopp_sz : ((eqTri G.N j).oppTri 1).sz = false := by
           have hne := (OctT.oppTri_sz_ne_iff_equator (eqTri G.N j) 1).mpr
             (by rw [eqTri_edge_one]; exact ⟨eqVert_c _ _, eqVert_c _ _⟩)
           rw [eqTri_sz] at hne
           cases h : ((eqTri G.N j).oppTri 1).sz
           · rfl
           · exact (hne h).elim
         simp only [E_bd_pos, E_bd, E_all, PosTris, Finset.mem_filter, Finset.mem_product,
           Finset.mem_univ, true_and, and_true, eqTri_sz, hsy, hopp_sz]
         exact hj
       · intro j1 _ j2 _ h; exact eqTri_inj G.N (congrArg Prod.fst h)
       · intro ⟨t, i⟩ ht
         simp only [E_bd_pos, E_bd, E_all, PosTris, Finset.mem_filter, Finset.mem_product,
           Finset.mem_univ, true_and, and_true] at ht
         obtain ⟨⟨⟨ht_sz, hP⟩, hopp⟩, hsy⟩ := ht
         have heqc := (OctT.oppTri_sz_ne_iff_equator t i).mp (by rw [ht_sz, hopp]; decide)
         rcases equator_edge_eq_eqTri t i ht_sz heqc with ⟨_, j, rfl, rfl⟩ | ⟨hsyf, _⟩
         · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩
         · rw [hsy] at hsyf; cases hsyf
     have hneg_J : E_bd_neg.card = J_set.card := by
       symm
       refine Finset.card_bij (fun j _ => (eqTriNeg G.N j, 1)) ?_ ?_ ?_
       · intro j hj
         simp only [J_set, Finset.mem_filter, Finset.mem_univ, true_and] at hj
         obtain ⟨hszN, hsyN, hoppN, _, hedgeN⟩ := eqTriNeg_props G.N j
         have hPN : P_surf (eqTriNeg G.N j, 1) := by
           dsimp only [P_surf]; rw [hedgeN]; dsimp only; rw [G.p_even, G.p_even]; exact hj
         simp only [E_bd_neg, E_bd, E_all, PosTris, Finset.mem_filter, Finset.mem_product,
           Finset.mem_univ, true_and, and_true, hszN, hsyN, hoppN, OctT.neg, eqTri_sz, Bool.not_true]
         exact hPN
       · intro j1 _ j2 _ h; exact eqTriNeg_inj G.N (congrArg Prod.fst h)
       · intro ⟨t, i⟩ ht
         simp only [E_bd_neg, E_bd, E_all, PosTris, Finset.mem_filter, Finset.mem_product,
           Finset.mem_univ, true_and, and_true] at ht
         obtain ⟨⟨⟨ht_sz, hP⟩, hopp⟩, hsy⟩ := ht
         have heqc := (OctT.oppTri_sz_ne_iff_equator t i).mp (by rw [ht_sz, hopp]; decide)
         rcases equator_edge_eq_eqTri t i ht_sz heqc with ⟨hsyt, _⟩ | ⟨_, j, hopp_eq, hidx_eq⟩
         · rw [hsy] at hsyt; cases hsyt
         · have ht_eq : t = eqTriNeg G.N j := by
             have := (OctT.opp_invol t i).1; rw [hopp_eq, hidx_eq] at this; exact this.symm
           have hi_eq : i = 1 := by
             have := (OctT.opp_invol t i).2; rw [hopp_eq, hidx_eq] at this
             have hidx1 : (eqTri G.N j).neg.oppIdx 1 = 1 := by
               unfold OctT.oppIdx OctT.rawOfEdge; have h1 : fin3Rev 1 = 1 := rfl
               cases (eqTri G.N j).neg.parity <;> cases ((eqTri G.N j).neg.oppRaw 1).parity <;> simp [h1]
             exact this.symm.trans hidx1
           subst ht_eq; subst hi_eq
           have hP0 : P_surf (eqTri G.N j, 1) := by
             dsimp only [P_surf] at hP ⊢
             rw [(eqTriNeg_props G.N j).2.2.2.2] at hP; dsimp only at hP; rwa [G.p_even, G.p_even] at hP
           exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩, rfl⟩
     rw [hpos_J, hneg_J]
   rw [hcard_eq2]; exact ⟨E_bd_neg.card, rfl⟩
set_option maxHeartbeats 1200000 in
theorem PLImmersionData.odd_crossingCount (G : PLImmersionData) :
   Odd G.crossingCount := by
 classical
 have hNpos : 0 < G.N := by have := G.hN; omega
 let PosTris : Finset (OctT G.N) := Finset.univ.filter (fun t => t.sz = true)
 let σ0 : OctT G.N := eqTri G.N ⟨0, by omega⟩
 have hσ0_mem : σ0 ∈ PosTris := Finset.mem_filter.mpr ⟨Finset.mem_univ _, eqTri_sz G.N _⟩
 let v0 : OctV G.N := eqVert G.N ⟨0, by omega⟩
 have hv0_eq : σ0.vert 1 = v0 := by
   have h := eqTri_edge_one G.N ⟨0, by omega⟩
   exact congrArg Prod.fst h
 let FarTris : Finset (OctT G.N) := PosTris.filter (fun t => ∀ k : Fin 3, v0.canon hNpos ≠ (t.vert k).canon hNpos)
 have hfar_miss : ∀ t ∈ FarTris, ¬ segMeetsTri (G.p v0) (G.p v0) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) := by
   intro t ht ⟨u, b0, b1, b2, _, _, _, _, _, hbsum, heq⟩
   have hne := (Finset.mem_filter.mp ht).2
   have h01 := OctT.vert_canon_ne G.hN t (i := 0) (j := 1) (by decide)
   have h02 := OctT.vert_canon_ne G.hN t (i := 0) (j := 2) (by decide)
   have h12 := OctT.vert_canon_ne G.hN t (i := 1) (j := 2) (by decide)
   have hdet := G.gp_ncop (t.vert 0) (t.vert 1) (t.vert 2) v0 h01 h02 (hne 0).symm h12 (hne 1).symm (hne 2).symm
   have hv0_eq_b : G.p v0 = b0 • G.p (t.vert 0) + b1 • G.p (t.vert 1) + b2 • G.p (t.vert 2) := by
     have : (1 - u) • G.p v0 + u • G.p v0 = G.p v0 := by rw [<- add_smul, sub_add_cancel, one_smul]
     rwa [this] at heq
   have hb0' : b0 = 1 - b1 - b2 := by linarith
   apply hdet
   rw [hv0_eq_b]; simp only [det3_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb0']; ring
 have hρ_each : ∀ t ∈ FarTris, ∃ ρ : ℝ, 0 < ρ ∧
     ∀ a' b' : E3, ‖a' - G.p v0‖ < ρ -> ‖b' - G.p v0‖ < ρ →
       ¬ segMeetsTri a' b' (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) :=
   fun t ht => exists_not_segMeetsTri_ball (hfar_miss t ht)
 obtain ⟨ρ, hρ_pos, hρ_le⟩ := finset_exists_pos_le FarTris
   (fun t => if h : t ∈ FarTris then Classical.choose (hρ_each t h) else 1)
   (fun t ht => by simp only [ht, ↓reduceDIte]; exact (Classical.choose_spec (hρ_each t ht)).1)
 have hρ_miss : ∀ t ∈ FarTris, ∀ a' b' : E3, ‖a' - G.p v0‖ < ρ -> ‖b' - G.p v0‖ < ρ →
     ¬ segMeetsTri a' b' (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) := by
   intro t ht a' b' ha' hb'
   have hspec := (Classical.choose_spec (hρ_each t ht)).2
   have hle := hρ_le t ht; simp only [ht, ↓reduceDIte] at hle
   exact hspec a' b' (lt_of_lt_of_le ha' hle) (lt_of_lt_of_le hb' hle)
 let Dσ := ‖G.p (σ0.vert 0) - G.p v0‖ + ‖G.p (σ0.vert 2) - G.p v0‖ + 1
 have hDσ_pos : 0 < Dσ := by dsimp [Dσ]; linarith [norm_nonneg (G.p (σ0.vert 0) - G.p v0), norm_nonneg (G.p (σ0.vert 2) - G.p v0)]
 let r0 : ℝ := min (1 / 4) (ρ / (4 * Dσ))
 have hr0_pos : 0 < r0 := lt_min (by norm_num) (by positivity)
 have hr0_lt : r0 < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
 let p_int : E3 := r0 • G.p (σ0.vert 0) + (1 - 2 * r0) • G.p (σ0.vert 1) + r0 • G.p (σ0.vert 2)
 have hp_int_close : ‖p_int - G.p v0‖ < ρ / 2 := by
   have hde : p_int - G.p v0 = r0 • (G.p (σ0.vert 0) - G.p v0) + r0 • (G.p (σ0.vert 2) - G.p v0) := by
     dsimp only [p_int]; rw [hv0_eq]
     apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
   rw [hde]
   have h1 : ‖r0 • (G.p (σ0.vert 0) - G.p v0)‖ = r0 * ‖G.p (σ0.vert 0) - G.p v0‖ := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]
   have h2 : ‖r0 • (G.p (σ0.vert 2) - G.p v0)‖ = r0 * ‖G.p (σ0.vert 2) - G.p v0‖ := by
     rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]
   have hle : r0 <= ρ / (4 * Dσ) := min_le_right _ _
   have hmul : r0 * Dσ <= ρ / 4 := by
     calc r0 * Dσ <= ρ / (4 * Dσ) * Dσ := mul_le_mul_of_nonneg_right hle (le_of_lt hDσ_pos)
       _ = ρ / 4 := by field_simp [ne_of_gt hDσ_pos]
   have htr := norm_add_le (r0 • (G.p (σ0.vert 0) - G.p v0)) (r0 • (G.p (σ0.vert 2) - G.p v0))
   rw [h1, h2] at htr
   dsimp only [Dσ] at hmul
   nlinarith [hr0_pos, hρ_pos]
 let DisjPairs : Finset (Fin (2 * G.N) × OctT G.N) :=
   (Finset.univ : Finset (Fin (2 * G.N) × OctT G.N)).filter (fun jt =>
     jt.2.sz = true ∧
     (∀ k : Fin 3, ((eqTri G.N jt.1).edge 1).1.canon hNpos ≠ (jt.2.vert k).canon hNpos) ∧
     (∀ k : Fin 3, ((eqTri G.N jt.1).edge 1).2.canon hNpos ≠ (jt.2.vert k).canon hNpos))
 have hdisj_ball : ∀ jt ∈ DisjPairs, ∃ η : ℝ, 0 < η ∧
     ∀ a' b' : E3, ‖a' - G.p ((eqTri G.N jt.1).edge 1).1‖ < η →
       ‖b' - G.p ((eqTri G.N jt.1).edge 1).2‖ < η →
       (segPiercesTri a' b' (G.p (jt.2.vert 0)) (G.p (jt.2.vert 1)) (G.p (jt.2.vert 2)) ↔
        G.edgePierces (eqTri G.N jt.1) 1 jt.2) ∧
       (G.edgePierces (eqTri G.N jt.1) 1 jt.2 -> GenPos5 a' b' (G.p (jt.2.vert 0)) (G.p (jt.2.vert 1)) (G.p (jt.2.vert 2))) ∧
       (¬ G.edgePierces (eqTri G.N jt.1) 1 jt.2 -> ¬ segMeetsTri a' b' (G.p (jt.2.vert 0)) (G.p (jt.2.vert 1)) (G.p (jt.2.vert 2))) := by
   intro ⟨j, t⟩ hmem
   simp only [DisjPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
   have hgp5 := G.genPos5_of_edge_disj (OctT.vert_canon_ne G.hN (eqTri G.N j) (i := 1) (j := 2) (by decide)) hmem.2.1 hmem.2.2
   by_cases hp : G.edgePierces (eqTri G.N j) 1 t
   · obtain ⟨η, hη, hb⟩ := exists_segPiercesTri_ball hgp5 hp
     exact ⟨η, hη, fun a' b' ha' hb' => ⟨iff_of_true (hb a' b' ha' hb').2 hp,
       fun _ => (hb a' b' ha' hb').1, fun hn => (hn hp).elim⟩⟩
   · have hmiss : ¬ segMeetsTri (G.p ((eqTri G.N j).edge 1).1) (G.p ((eqTri G.N j).edge 1).2)
         (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) :=
       fun hm => hp ((segMeetsTri_iff_segPiercesTri hgp5).mp hm)
     obtain ⟨η, hη, hb⟩ := exists_not_segMeetsTri_ball hmiss
     exact ⟨η, hη, fun a' b' ha' hb' => ⟨iff_of_false (fun hp' => hb a' b' ha' hb' (segMeetsTri_of_segPiercesTri hp')) hp,
       fun hp0 => (hp hp0).elim, fun _ => hb a' b' ha' hb'⟩⟩
 obtain ⟨η_eq, hη_eq_pos, hη_eq_le⟩ := finset_exists_pos_le DisjPairs
   (fun jt => if h : jt ∈ DisjPairs then Classical.choose (hdisj_ball jt h) else 1)
   (fun jt hjt => by simp only [hjt, ↓reduceDIte]; exact (Classical.choose_spec (hdisj_ball jt hjt)).1)
 let δ : ℝ := min (ρ / 2) (η_eq / 2)
 have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
 have hδ_lt_ρ : δ <= ρ / 2 := min_le_left _ _
 have hδ_lt_η : δ < η_eq := lt_of_le_of_lt (min_le_right _ _) (by linarith)
 let M : ℕ := 2 * G.N + 3
 let nextIdx : Fin M -> Fin M := fun k => ⟨(k.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
 let γ0 : Fin M -> E3 := fun k =>
   if h1 : k.1 < 2 * G.N + 1 then
     G.p (eqVert G.N ⟨k.1, h1⟩) + δ • G.n (eqVert G.N ⟨k.1, h1⟩)
   else if k.1 = 2 * G.N + 1 then
     p_int - δ • G.n v0
   else
     p_int + δ • G.n v0
 have hγ0_eq_j : ∀ j : Fin (2 * G.N),
     γ0 ⟨j.1, by omega⟩ = G.p ((eqTri G.N j).edge 1).1 + δ • G.n ((eqTri G.N j).edge 1).1 ∧
     γ0 (nextIdx ⟨j.1, by omega⟩) = G.p ((eqTri G.N j).edge 1).2 + δ • G.n ((eqTri G.N j).edge 1).2 := by
   intro j
   have hj := j.2
   have h1 : j.1 < 2 * G.N + 1 := by omega
   have h2 : (j.1 + 1) % M = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
   have h3 : j.1 + 1 < 2 * G.N + 1 := by omega
   rw [eqTri_edge_one]
   constructor
   · simp only [γ0, h1, ↓reduceDIte]
   · simp only [γ0, nextIdx, h2, h3, ↓reduceDIte]
 have hγ0_2N : γ0 ⟨2 * G.N, by omega⟩ = G.p v0 - δ • G.n v0 := by
   have h1 : 2 * G.N < 2 * G.N + 1 := by omega
   simp only [γ0, h1, ↓reduceDIte]
   rw [eqVert_ends G.N, G.p_even, G.n_odd, smul_neg, sub_eq_add_neg]
 have hγ0_2N1 : γ0 ⟨2 * G.N + 1, by omega⟩ = p_int - δ • G.n v0 := by
   have h1 : ¬(2 * G.N + 1 < 2 * G.N + 1) := by omega
   simp only [γ0, h1, ↓reduceDIte, ↓reduceIte]
 have hγ0_2N2 : γ0 ⟨2 * G.N + 2, by omega⟩ = p_int + δ • G.n v0 := by
   have h1 : ¬(2 * G.N + 2 < 2 * G.N + 1) := by omega
   have h2 : 2 * G.N + 2 ≠ 2 * G.N + 1 := by omega
   simp only [γ0, h1, h2, ↓reduceDIte, ↓reduceIte]
 have hγ0_0 : γ0 ⟨0, by omega⟩ = G.p v0 + δ • G.n v0 := by
   have h1 : 0 < 2 * G.N + 1 := by omega
   simp only [γ0, h1, ↓reduceDIte]; rfl
 have hdetour_inc : ∀ (t : OctT G.N), t.sz = true -> t ≠ σ0 →
     (∃ k : Fin 3, v0.canon hNpos = (t.vert k).canon hNpos) →
     ∀ (a0 a1 a2 b0 b1 b2 r : ℝ),
       0 <= a0 -> 0 <= a1 -> 0 <= a2 -> a0 + a1 + a2 = 1 →
       0 <= b0 -> 0 <= b1 -> 0 <= b2 -> b0 + b1 + b2 = 1 →
       (r ≠ 0 \/ (0 < a0 /\ 0 < a1 /\ 0 < a2)) →
       (a0 • G.p (σ0.vert 0) + a1 • G.p (σ0.vert 1) + a2 • G.p (σ0.vert 2) + r • G.n v0) ≠
       (b0 • G.p (t.vert 0) + b1 • G.p (t.vert 1) + b2 • G.p (t.vert 2)) := by
   intro t ht_sz ht_ne ⟨kt, hkt⟩ a0 a1 a2 b0 b1 b2 r ha0 ha1 ha2 hasum hb0 hb1 hb2 hbsum hcond
   rw [<- hv0_eq] at hkt ⊢
   rcases (OctV.canon_eq_iff hNpos _ _).mp hkt with hsame | hneg
   · exact G.shifted_tri_point_disj σ0 t 1 kt ht_ne.symm hsame a0 a1 a2 b0 b1 b2 r
       ha0 ha1 ha2 hasum hb0 hb1 hb2 hbsum hcond
   · let kt' : Fin 3 := match kt with | 0 => 0 | 1 => 2 | 2 => 1
     have hsame_neg : σ0.vert 1 = t.neg.vert kt' := by
       fin_cases kt <;> simp [kt', OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, hneg]
     have hne_neg : σ0 ≠ t.neg := fun h => by
       have := congrArg OctT.sz h; simp [σ0, eqTri_sz, OctT.neg, ht_sz] at this
     intro heq
     have heq_neg : a0 • G.p (σ0.vert 0) + a1 • G.p (σ0.vert 1) + a2 • G.p (σ0.vert 2) + r • G.n (σ0.vert 1) =
         b0 • G.p (t.neg.vert 0) + b2 • G.p (t.neg.vert 1) + b1 • G.p (t.neg.vert 2) := by
       rw [heq, OctT.vert_neg_0, OctT.vert_neg_1, OctT.vert_neg_2, G.p_even, G.p_even, G.p_even]; abel
     exact G.shifted_tri_point_disj σ0 t.neg 1 kt' hne_neg hsame_neg a0 a1 a2 b0 b2 b1 r
       ha0 ha1 ha2 hasum hb0 hb2 hb1 (by linarith) hcond heq_neg
 let targetCross : Fin M × OctT G.N -> Prop := fun kt =>
   if h : kt.1.1 < 2 * G.N then
     G.antiDisj (eqTri G.N ⟨kt.1.1, h⟩) kt.2 /\ G.edgePierces (eqTri G.N ⟨kt.1.1, h⟩) 1 kt.2
   else if kt.1.1 = 2 * G.N + 1 then
     kt.2 = σ0
   else
     False
 have hγ0_classify : ∀ (k : Fin M) (t : OctT G.N), t ∈ PosTris →
     (targetCross (k, t) →
       GenPos5 (γ0 k) (γ0 (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) ∧
       segPiercesTri (γ0 k) (γ0 (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2))) ∧
     (¬ targetCross (k, t) →
       ¬ segMeetsTri (γ0 k) (γ0 (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2))) := by
   intro k t ht_mem
   have ht_sz : t.sz = true := (Finset.mem_filter.mp ht_mem).2
   by_cases hk : k.1 < 2 * G.N
   · let j : Fin (2 * G.N) := ⟨k.1, hk⟩
     have hk_eq : k = ⟨j.1, by omega⟩ := Fin.ext rfl
     rw [hk_eq]
     obtain ⟨he1, he2⟩ := hγ0_eq_j j
     rw [he1, he2]
     have htc : targetCross (⟨j.1, by omega⟩, t) ↔ G.antiDisj (eqTri G.N j) t /\ G.edgePierces (eqTri G.N j) 1 t := by
       simp only [targetCross, j.2, ↓reduceDIte]
     by_cases hinc : (∃ m : Fin 3, ((eqTri G.N j).edge 1).1.canon hNpos = (t.vert m).canon hNpos) ∨
                     (∃ m : Fin 3, ((eqTri G.N j).edge 1).2.canon hNpos = (t.vert m).canon hNpos)
     · have hnot_anti : ¬ G.antiDisj (eqTri G.N j) t := by
         intro had
         rcases hinc with ⟨m, hm⟩ | ⟨m, hm⟩
         · exact had 1 m hm
         · exact had 2 m hm
       exact ⟨fun h => (hnot_anti (htc.mp h).1).elim, fun _ => G.shifted_eq_edge_disj_inc j t δ hδ_pos hinc⟩
     · push Not at hinc
       have hjt_mem : (j, t) ∈ DisjPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_sz, hinc.1, hinc.2⟩
       have hspec := (Classical.choose_spec (hdisj_ball (j, t) hjt_mem)).2
       have hle := hη_eq_le (j, t) hjt_mem; simp only [hjt_mem, ↓reduceDIte] at hle
       have hd1 : ‖(G.p ((eqTri G.N j).edge 1).1 + δ • G.n ((eqTri G.N j).edge 1).1) - G.p ((eqTri G.N j).edge 1).1‖ <
           Classical.choose (hdisj_ball (j, t) hjt_mem) := by
         rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, G.n_unit, mul_one]
         exact lt_of_lt_of_le hδ_lt_η hle
       have hd2 : ‖(G.p ((eqTri G.N j).edge 1).2 + δ • G.n ((eqTri G.N j).edge 1).2) - G.p ((eqTri G.N j).edge 1).2‖ <
           Classical.choose (hdisj_ball (j, t) hjt_mem) := by
         rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, G.n_unit, mul_one]
         exact lt_of_lt_of_le hδ_lt_η hle
       obtain ⟨hiff, hgp_imp, hmiss_imp⟩ := hspec _ _ hd1 hd2
       constructor
       · intro h
         have hp := (htc.mp h).2
         exact ⟨hgp_imp hp, hiff.mpr hp⟩
       · intro hn
         have hnp : ¬ G.edgePierces (eqTri G.N j) 1 t := fun hp =>
           hn (htc.mpr ⟨G.antiDisj_of_edgePierces hinc.1 hinc.2 hp, hp⟩)
         exact hmiss_imp hnp
   · have hk_lt := k.2
     have hcases : k.1 = 2 * G.N \/ k.1 = 2 * G.N + 1 \/ k.1 = 2 * G.N + 2 := by omega
     have hdist_p0_m : ‖(G.p v0 - δ • G.n v0) - G.p v0‖ < ρ := by
       rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, G.n_unit, mul_one]; linarith
     have hdist_p0_p : ‖(G.p v0 + δ • G.n v0) - G.p v0‖ < ρ := by
       rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, G.n_unit, mul_one]; linarith
     have hdist_pi_m : ‖(p_int - δ • G.n v0) - G.p v0‖ < ρ := by
       have hde : (p_int - δ • G.n v0) - G.p v0 = (p_int - G.p v0) - δ • G.n v0 := by abel
       rw [hde]; have htr := norm_sub_le (p_int - G.p v0) (δ • G.n v0)
       rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, G.n_unit, mul_one] at htr; linarith
     have hdist_pi_p : ‖(p_int + δ • G.n v0) - G.p v0‖ < ρ := by
       have hde : (p_int + δ • G.n v0) - G.p v0 = (p_int - G.p v0) + δ • G.n v0 := by abel
       rw [hde]; have htr := norm_add_le (p_int - G.p v0) (δ • G.n v0)
       rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, G.n_unit, mul_one] at htr; linarith
     rcases hcases with hk0 | hk1 | hk2
     ·
       have hk_eq : k = ⟨2 * G.N, by omega⟩ := Fin.ext hk0
       have hn_eq : nextIdx k = ⟨2 * G.N + 1, by omega⟩ := Fin.ext (by simp [nextIdx, hk0, Nat.mod_eq_of_lt (show 2 * G.N + 1 < M by omega)])
       rw [hn_eq, hk_eq, hγ0_2N, hγ0_2N1]
       have htc_f : ¬ targetCross (⟨2 * G.N, by omega⟩, t) := by simp [targetCross]
       refine ⟨fun h => (htc_f h).elim, fun _ => ?_⟩
       by_cases hfar : t ∈ FarTris
       · exact hρ_miss t hfar _ _ hdist_p0_m hdist_pi_m
       · have hinc : ∃ m : Fin 3, v0.canon hNpos = (t.vert m).canon hNpos := by
           by_contra hall; push Not at hall; exact hfar (Finset.mem_filter.mpr ⟨ht_mem, hall⟩)
         rintro ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
         have hrew : (1 - u) • (G.p v0 - δ • G.n v0) + u • (p_int - δ • G.n v0) =
             (u * r0) • G.p (σ0.vert 0) + (1 - 2 * u * r0) • G.p (σ0.vert 1) + (u * r0) • G.p (σ0.vert 2) + (-δ) • G.n v0 := by
           dsimp only [p_int]; rw [hv0_eq]
           apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
         rw [hrew] at heq
         by_cases hts : t = σ0
         · subst hts
           have hori : 0 < inner ℝ (G.triNorm σ0) (G.n v0) := by rw [<- hv0_eq]; exact G.ori_pos σ0 1
           have hin_eq := congrArg (fun x : E3 => inner ℝ (G.triNorm σ0) (x - G.p (σ0.vert 0))) heq
           have hL : inner ℝ (G.triNorm σ0) (((u * r0) • G.p (σ0.vert 0) + (1 - 2 * u * r0) • G.p (σ0.vert 1) + (u * r0) • G.p (σ0.vert 2) + (-δ) • G.n v0) - G.p (σ0.vert 0)) =
               -δ * inner ℝ (G.triNorm σ0) (G.n v0) := by
             have hde : ((u * r0) • G.p (σ0.vert 0) + (1 - 2 * u * r0) • G.p (σ0.vert 1) + (u * r0) • G.p (σ0.vert 2) + (-δ) • G.n v0) - G.p (σ0.vert 0) =
                 (1 - 2 * u * r0) • (G.p (σ0.vert 1) - G.p (σ0.vert 0)) + (u * r0) • (G.p (σ0.vert 2) - G.p (σ0.vert 0)) + (-δ) • G.n v0 := by
               apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
             rw [hde, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
             dsimp only [PLImmersionData.triNorm]; rw [inner_cross3_left, inner_cross3_right]; ring
           have hR : inner ℝ (G.triNorm σ0) ((b0 • G.p (σ0.vert 0) + b1 • G.p (σ0.vert 1) + b2 • G.p (σ0.vert 2)) - G.p (σ0.vert 0)) = 0 := by
             have hb0' : b0 = 1 - b1 - b2 := by linarith
             have hde : (b0 • G.p (σ0.vert 0) + b1 • G.p (σ0.vert 1) + b2 • G.p (σ0.vert 2)) - G.p (σ0.vert 0) =
                 b1 • (G.p (σ0.vert 1) - G.p (σ0.vert 0)) + b2 • (G.p (σ0.vert 2) - G.p (σ0.vert 0)) := by
               apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb0'] <;> ring
             rw [hde, inner_add_right, inner_smul_right, inner_smul_right]
             dsimp only [PLImmersionData.triNorm]; rw [inner_cross3_left, inner_cross3_right]; ring
           rw [hL, hR] at hin_eq; nlinarith
         · exact hdetour_inc t ht_sz hts hinc (u * r0) (1 - 2 * u * r0) (u * r0) b0 b1 b2 (-δ)
             (mul_nonneg hu0 (le_of_lt hr0_pos)) (by nlinarith) (mul_nonneg hu0 (le_of_lt hr0_pos)) (by ring)
             hb0 hb1 hb2 hbsum (Or.inl (neg_ne_zero.mpr (ne_of_gt hδ_pos))) heq
     ·
       have hk_eq : k = ⟨2 * G.N + 1, by omega⟩ := Fin.ext hk1
       have hn_eq : nextIdx k = ⟨2 * G.N + 2, by omega⟩ := Fin.ext (by simp [nextIdx, hk1, Nat.mod_eq_of_lt (show 2 * G.N + 2 < M by omega)])
       rw [hn_eq, hk_eq, hγ0_2N1, hγ0_2N2]
       have htc : targetCross (⟨2 * G.N + 1, by omega⟩, t) ↔ t = σ0 := by
         simp only [targetCross, show ¬(2 * G.N + 1 < 2 * G.N) by omega, ↓reduceDIte, ↓reduceIte]
       constructor
       · intro h
         have rfl_t := htc.mp h; subst rfl_t
         have hp_σ0 : segPiercesTri (p_int - δ • G.n v0) (p_int + δ • G.n v0) (G.p (σ0.vert 0)) (G.p (σ0.vert 1)) (G.p (σ0.vert 2)) := by
           refine ⟨1 / 2, r0, 1 - 2 * r0, r0, by norm_num, by norm_num, hr0_pos, by linarith, hr0_pos, by ring, ?_⟩
           dsimp only [p_int]; apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
         have hD_pos : 0 < det3 (G.p (σ0.vert 1) - G.p (σ0.vert 0)) (G.p (σ0.vert 2) - G.p (σ0.vert 0))
             ((p_int + δ • G.n v0) - (p_int - δ • G.n v0)) := by
           have hsub : (p_int + δ • G.n v0) - (p_int - δ • G.n v0) = (2 * δ) • G.n v0 := by
             apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
           rw [hsub, det3, inner_smul_right]
           have hori : 0 < inner ℝ (G.triNorm σ0) (G.n v0) := by rw [<- hv0_eq]; exact G.ori_pos σ0 1
           exact mul_pos (by linarith) hori
         rcases hp_σ0 with ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
         have hc := seg_tri_cramer_fwd hbsum heq
         dsimp only at hc
         have hgp5 : GenPos5 (p_int - δ • G.n v0) (p_int + δ • G.n v0) (G.p (σ0.vert 0)) (G.p (σ0.vert 1)) (G.p (σ0.vert 2)) :=
           ⟨neg_ne_zero.mp (by rw [hc.1]; exact ne_of_gt (mul_pos hu0 hD_pos)),
            by rw [hc.2.1]; exact ne_of_gt (mul_pos (by linarith) hD_pos),
            by rw [hc.2.2.1]; exact ne_of_gt (mul_pos hb0 hD_pos),
            by rw [hc.2.2.2.1]; exact ne_of_gt (mul_pos hb1 hD_pos),
            by rw [hc.2.2.2.2]; exact ne_of_gt (mul_pos hb2 hD_pos)⟩
         exact ⟨hgp5, ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩⟩
       · intro hn
         have hts : t ≠ σ0 := fun h => hn (htc.mpr h)
         by_cases hfar : t ∈ FarTris
         · exact hρ_miss t hfar _ _ hdist_pi_m hdist_pi_p
         · have hinc : ∃ m : Fin 3, v0.canon hNpos = (t.vert m).canon hNpos := by
             by_contra hall; push Not at hall; exact hfar (Finset.mem_filter.mpr ⟨ht_mem, hall⟩)
           rintro ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
           have hrew : (1 - u) • (p_int - δ • G.n v0) + u • (p_int + δ • G.n v0) =
               r0 • G.p (σ0.vert 0) + (1 - 2 * r0) • G.p (σ0.vert 1) + r0 • G.p (σ0.vert 2) + ((2 * u - 1) * δ) • G.n v0 := by
             dsimp only [p_int]; apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
           rw [hrew] at heq
           exact hdetour_inc t ht_sz hts hinc r0 (1 - 2 * r0) r0 b0 b1 b2 ((2 * u - 1) * δ)
             (le_of_lt hr0_pos) (by linarith) (le_of_lt hr0_pos) (by ring)
             hb0 hb1 hb2 hbsum (Or.inr ⟨hr0_pos, by linarith, hr0_pos⟩) heq
     ·
       have hk_eq : k = ⟨2 * G.N + 2, by omega⟩ := Fin.ext hk2
       have hn_eq : nextIdx k = ⟨0, by omega⟩ := Fin.ext (by simp [nextIdx, hk2, M])
       rw [hn_eq, hk_eq, hγ0_2N2, hγ0_0]
       have htc_f : ¬ targetCross (⟨2 * G.N + 2, by omega⟩, t) := by
         simp only [targetCross, show ¬(2 * G.N + 2 < 2 * G.N) by omega, show ¬(2 * G.N + 2 = 2 * G.N + 1) by omega,
           ↓reduceDIte, ↓reduceIte, not_false_eq_true]
       refine ⟨fun h => (htc_f h).elim, fun _ => ?_⟩
       by_cases hfar : t ∈ FarTris
       · exact hρ_miss t hfar _ _ hdist_pi_p hdist_p0_p
       · have hinc : ∃ m : Fin 3, v0.canon hNpos = (t.vert m).canon hNpos := by
           by_contra hall; push Not at hall; exact hfar (Finset.mem_filter.mpr ⟨ht_mem, hall⟩)
         rintro ⟨u, b0, b1, b2, hu0, hu1, hb0, hb1, hb2, hbsum, heq⟩
         have hrew : (1 - u) • (p_int + δ • G.n v0) + u • (G.p v0 + δ • G.n v0) =
             ((1 - u) * r0) • G.p (σ0.vert 0) + (1 - 2 * (1 - u) * r0) • G.p (σ0.vert 1) + ((1 - u) * r0) • G.p (σ0.vert 2) + δ • G.n v0 := by
           dsimp only [p_int]; rw [hv0_eq]
           apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
         rw [hrew] at heq
         by_cases hts : t = σ0
         · subst hts
           have hori : 0 < inner ℝ (G.triNorm σ0) (G.n v0) := by rw [<- hv0_eq]; exact G.ori_pos σ0 1
           have hin_eq := congrArg (fun x : E3 => inner ℝ (G.triNorm σ0) (x - G.p (σ0.vert 0))) heq
           have hL : inner ℝ (G.triNorm σ0) ((((1 - u) * r0) • G.p (σ0.vert 0) + (1 - 2 * (1 - u) * r0) • G.p (σ0.vert 1) + ((1 - u) * r0) • G.p (σ0.vert 2) + δ • G.n v0) - G.p (σ0.vert 0)) =
               δ * inner ℝ (G.triNorm σ0) (G.n v0) := by
             have hde : (((1 - u) * r0) • G.p (σ0.vert 0) + (1 - 2 * (1 - u) * r0) • G.p (σ0.vert 1) + ((1 - u) * r0) • G.p (σ0.vert 2) + δ • G.n v0) - G.p (σ0.vert 0) =
                 (1 - 2 * (1 - u) * r0) • (G.p (σ0.vert 1) - G.p (σ0.vert 0)) + ((1 - u) * r0) • (G.p (σ0.vert 2) - G.p (σ0.vert 0)) + δ • G.n v0 := by
               apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
             rw [hde, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
             dsimp only [PLImmersionData.triNorm]; rw [inner_cross3_left, inner_cross3_right]; ring
           have hR : inner ℝ (G.triNorm σ0) ((b0 • G.p (σ0.vert 0) + b1 • G.p (σ0.vert 1) + b2 • G.p (σ0.vert 2)) - G.p (σ0.vert 0)) = 0 := by
             have hb0' : b0 = 1 - b1 - b2 := by linarith
             have hde : (b0 • G.p (σ0.vert 0) + b1 • G.p (σ0.vert 1) + b2 • G.p (σ0.vert 2)) - G.p (σ0.vert 0) =
                 b1 • (G.p (σ0.vert 1) - G.p (σ0.vert 0)) + b2 • (G.p (σ0.vert 2) - G.p (σ0.vert 0)) := by
               apply e3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb0'] <;> ring
             rw [hde, inner_add_right, inner_smul_right, inner_smul_right]
             dsimp only [PLImmersionData.triNorm]; rw [inner_cross3_left, inner_cross3_right]; ring
           rw [hL, hR] at hin_eq; nlinarith
         · exact hdetour_inc t ht_sz hts hinc ((1 - u) * r0) (1 - 2 * (1 - u) * r0) ((1 - u) * r0) b0 b1 b2 δ
             (mul_nonneg (by linarith) (le_of_lt hr0_pos)) (by nlinarith) (mul_nonneg (by linarith) (le_of_lt hr0_pos)) (by ring)
             hb0 hb1 hb2 hbsum (Or.inl (ne_of_gt hδ_pos)) heq
 let AllPairs : Finset (Fin M × OctT G.N) := Finset.univ ×ˢ PosTris
 have hstab_each : ∀ kt ∈ AllPairs, ∃ η : ℝ, 0 < η ∧
     ∀ a' b' : E3, ‖a' - γ0 kt.1‖ < η -> ‖b' - γ0 (nextIdx kt.1)‖ < η →
       (segPiercesTri a' b' (G.p (kt.2.vert 0)) (G.p (kt.2.vert 1)) (G.p (kt.2.vert 2)) ↔ targetCross kt) := by
   intro ⟨k, t⟩ hmem
   have ht_mem : t ∈ PosTris := (Finset.mem_product.mp hmem).2
   have hcl := hγ0_classify k t ht_mem
   by_cases htc : targetCross (k, t)
   · obtain ⟨hgp5, hp⟩ := hcl.1 htc
     obtain ⟨η, hη, hb⟩ := exists_segPiercesTri_ball hgp5 hp
     exact ⟨η, hη, fun a' b' ha' hb' => iff_of_true (hb a' b' ha' hb').2 htc⟩
   · obtain ⟨η, hη, hb⟩ := exists_not_segMeetsTri_ball (hcl.2 htc)
     exact ⟨η, hη, fun a' b' ha' hb' => iff_of_false (fun hp' => hb a' b' ha' hb' (segMeetsTri_of_segPiercesTri hp')) htc⟩
 obtain ⟨η_pert, hη_pert_pos, hη_pert_le⟩ := finset_exists_pos_le AllPairs
   (fun kt => if h : kt ∈ AllPairs then Classical.choose (hstab_each kt h) else 1)
   (fun kt hkt => by simp only [hkt, ↓reduceDIte]; exact (Classical.choose_spec (hstab_each kt hkt)).1)
 let gBase : PosOctV G.N -> E3 := fun x => G.p x.1
 have hcanon_pos : ∀ x : PosOctV G.N, x.1.canon hNpos = x := fun x => by
   unfold OctV.canon; simp [x.2]
 have hgBase_inj : ∀ x y : PosOctV G.N, x ≠ y -> gBase x ≠ gBase y := fun x y hxy =>
   G.gp_ne x.1 y.1 (by rwa [hcanon_pos, hcanon_pos])
 have hgBase_ncol : ∀ x y z : PosOctV G.N, x ≠ y -> x ≠ z -> y ≠ z →
     cross3 (gBase y - gBase x) (gBase z - gBase x) ≠ 0 := fun x y z hxy hxz hyz =>
   G.gp_ncol x.1 y.1 z.1 (by rwa [hcanon_pos, hcanon_pos]) (by rwa [hcanon_pos, hcanon_pos]) (by rwa [hcanon_pos, hcanon_pos])
 have hgBase_ncop : ∀ x y z w : PosOctV G.N, x ≠ y -> x ≠ z -> x ≠ w -> y ≠ z -> y ≠ w -> z ≠ w →
     det3 (gBase y - gBase x) (gBase z - gBase x) (gBase w - gBase x) ≠ 0 := fun x y z w h1 h2 h3 h4 h5 h6 =>
   G.gp_ncop x.1 y.1 z.1 w.1 (by rwa [hcanon_pos, hcanon_pos]) (by rwa [hcanon_pos, hcanon_pos])
     (by rwa [hcanon_pos, hcanon_pos]) (by rwa [hcanon_pos, hcanon_pos]) (by rwa [hcanon_pos, hcanon_pos])
     (by rwa [hcanon_pos, hcanon_pos])
 let fExt : Fin (M + 1) -> E3 := Fin.snoc γ0 0
 obtain ⟨γExt, hγExt_dist, _, _, hγExt_ncop⟩ :=
   exists_extend_genPos gBase hgBase_inj hgBase_ncol hgBase_ncop (M + 1) fExt hη_pert_pos
 let γ : Fin M -> E3 := fun k => γExt k.castSucc
 let P0 : E3 := γExt (Fin.last M)
 have hγ_pierce : ∀ (k : Fin M) (t : OctT G.N), t ∈ PosTris →
     (segPiercesTri (γ k) (γ (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) ↔ targetCross (k, t)) := by
   intro k t ht_mem
   have hmem : (k, t) ∈ AllPairs := Finset.mem_product.mpr ⟨Finset.mem_univ _, ht_mem⟩
   have hspec := (Classical.choose_spec (hstab_each (k, t) hmem)).2
   have hle := hη_pert_le (k, t) hmem; simp only [hmem, ↓reduceDIte] at hle
   have h1 : ‖γ k - γ0 k‖ < η_pert := by simpa [γ, fExt] using hγExt_dist k.castSucc
   have h2 : ‖γ (nextIdx k) - γ0 (nextIdx k)‖ < η_pert := by simpa [γ, fExt] using hγExt_dist (nextIdx k).castSucc
   exact hspec (γ k) (γ (nextIdx k)) (lt_of_lt_of_le h1 hle) (lt_of_lt_of_le h2 hle)
 have hgp_canon : ∀ v : OctV G.N, G.p v = gBase (v.canon hNpos) := fun v => by
   unfold gBase OctV.canon; split_ifs with h
   · rfl
   · exact (G.p_even v).symm
 have hcone_even : ∀ (k : Fin M) (t : OctT G.N),
     Even (
       (if segPiercesTri P0 (γ k) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
       (if segPiercesTri (γ k) (γ (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
       (if segPiercesTri (γ (nextIdx k)) P0 (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
       (if segPiercesTri (G.p (t.edge 0).1) (G.p (t.edge 0).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
       (if segPiercesTri (G.p (t.edge 1).1) (G.p (t.edge 1).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
       (if segPiercesTri (G.p (t.edge 2).1) (G.p (t.edge 2).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0)) := by
   intro k t
   let idx : Fin 6 -> PosOctV G.N ⊕ Fin (M + 1) := fun m => match m with
     | 0 => Sum.inr (Fin.last M)
     | 1 => Sum.inr k.castSucc
     | 2 => Sum.inr (nextIdx k).castSucc
     | 3 => Sum.inl ((t.vert 0).canon hNpos)
     | 4 => Sum.inl ((t.vert 1).canon hNpos)
     | 5 => Sum.inl ((t.vert 2).canon hNpos)
   have hnext_ne : k ≠ nextIdx k := by
     intro h; have h1 := congrArg Fin.val h; dsimp [nextIdx] at h1
     have hk := k.2; by_cases hlt : k.1 + 1 < M
     · rw [Nat.mod_eq_of_lt hlt] at h1; omega
     · have heq : k.1 + 1 = M := by omega
       rw [heq, Nat.mod_self] at h1; omega
   have hidx_inj : Function.Injective idx := by
     have h01 := OctT.vert_canon_ne G.hN t (i := 0) (j := 1) (by decide)
     have h02 := OctT.vert_canon_ne G.hN t (i := 0) (j := 2) (by decide)
     have h12 := OctT.vert_canon_ne G.hN t (i := 1) (j := 2) (by decide)
     intro a b hab
     fin_cases a <;> fin_cases b <;>
       simp only [idx, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at hab <;>
       first | rfl
             | exact (Fin.castSucc_ne_last _ hab.symm).elim
             | exact (Fin.castSucc_ne_last _ hab).elim
             | exact (hnext_ne (Fin.castSucc_injective _ hab)).elim
             | exact (hnext_ne (Fin.castSucc_injective _ hab).symm).elim
             | exact (h01 hab).elim | exact (h01 hab.symm).elim
             | exact (h02 hab).elim | exact (h02 hab.symm).elim
             | exact (h12 hab).elim | exact (h12 hab.symm).elim
   let V : Fin 6 -> E3 := fun m => Sum.elim gBase γExt (idx m)
   have hgp6 : GenPos6 V := fun i0 i1 i2 i3 h01 h02 h03 h12 h13 h23 =>
     hγExt_ncop (idx i0) (idx i1) (idx i2) (idx i3)
       (fun h => h01 (hidx_inj h)) (fun h => h02 (hidx_inj h)) (fun h => h03 (hidx_inj h))
       (fun h => h12 (hidx_inj h)) (fun h => h13 (hidx_inj h)) (fun h => h23 (hidx_inj h))
   have hev := tri_inter_total_even V hgp6
   dsimp only at hev
   have hcard_eq : (Finset.univ.filter (fun m : Fin 6 => match m with
       | 0 => segPiercesTri (V 0) (V 1) (V 3) (V 4) (V 5)
       | 1 => segPiercesTri (V 1) (V 2) (V 3) (V 4) (V 5)
       | 2 => segPiercesTri (V 2) (V 0) (V 3) (V 4) (V 5)
       | 3 => segPiercesTri (V 3) (V 4) (V 0) (V 1) (V 2)
       | 4 => segPiercesTri (V 4) (V 5) (V 0) (V 1) (V 2)
       | 5 => segPiercesTri (V 5) (V 3) (V 0) (V 1) (V 2))).card =
       (if segPiercesTri P0 (γ k) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
       (if segPiercesTri (γ k) (γ (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
       (if segPiercesTri (γ (nextIdx k)) P0 (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
       (if segPiercesTri (G.p (t.edge 0).1) (G.p (t.edge 0).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
       (if segPiercesTri (G.p (t.edge 1).1) (G.p (t.edge 1).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
       (if segPiercesTri (G.p (t.edge 2).1) (G.p (t.edge 2).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) := by
     rw [Finset.card_filter, Fin.sum_univ_six]
     dsimp only [V, idx, P0, γ, OctT.edge]
     simp only [Sum.elim_inl, Sum.elim_inr, <- hgp_canon]
     rfl
   rwa [hcard_eq] at hev
 have hsum_even : ∀ {ι : Type} (S : Finset ι) (f : ι -> ℕ), (∀ x ∈ S, Even (f x)) -> Even (∑ x ∈ S, f x) := by
   intro ι S f hf
   induction S using Finset.induction_on with
   | empty => simp
   | insert a s ha ih =>
     rw [Finset.sum_insert ha]
     exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
 have hTotal_ev : Even (∑ k : Fin M, ∑ t ∈ PosTris,
     ((if segPiercesTri P0 (γ k) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
      (if segPiercesTri (γ k) (γ (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
      (if segPiercesTri (γ (nextIdx k)) P0 (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
      (if segPiercesTri (G.p (t.edge 0).1) (G.p (t.edge 0).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
      (if segPiercesTri (G.p (t.edge 1).1) (G.p (t.edge 1).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
      (if segPiercesTri (G.p (t.edge 2).1) (G.p (t.edge 2).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0))) :=
   hsum_even Finset.univ _ (fun k _ => hsum_even PosTris _ (fun t _ => hcone_even k t))
 let S_base := ∑ k : Fin M, ∑ t ∈ PosTris,
   if segPiercesTri (γ k) (γ (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0
 let S_lat := ∑ k : Fin M, ∑ t ∈ PosTris,
   ((if segPiercesTri P0 (γ k) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
    (if segPiercesTri (γ (nextIdx k)) P0 (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0))
 let S_surf := ∑ k : Fin M, ∑ t ∈ PosTris, ∑ i : Fin 3,
   if segPiercesTri (G.p (t.edge i).1) (G.p (t.edge i).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0
 have hdecomp : (∑ k : Fin M, ∑ t ∈ PosTris,
     ((if segPiercesTri P0 (γ k) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
      (if segPiercesTri (γ k) (γ (nextIdx k)) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
      (if segPiercesTri (γ (nextIdx k)) P0 (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0) +
      (if segPiercesTri (G.p (t.edge 0).1) (G.p (t.edge 0).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
      (if segPiercesTri (G.p (t.edge 1).1) (G.p (t.edge 1).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0) +
      (if segPiercesTri (G.p (t.edge 2).1) (G.p (t.edge 2).2) P0 (γ k) (γ (nextIdx k)) then 1 else 0))) =
     S_base + S_lat + S_surf := by
   dsimp only [S_base, S_lat, S_surf]
   simp only [Fin.sum_univ_three, <- Finset.sum_add_distrib]
   apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro t _; ring
 have hLat_ev : Even S_lat := by
   let e_next : Fin M ≃ Fin M :=
     { toFun := nextIdx
       invFun := fun k => ⟨(k.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩
       left_inv := fun k => Fin.ext (by
         have hk := k.2
         dsimp only [nextIdx, M] at hk ⊢
         by_cases h : k.1 + 1 < 2 * G.N + 3
         · rw [Nat.mod_eq_of_lt h, show k.1 + 1 + (2 * G.N + 3) - 1 = k.1 + (2 * G.N + 3) by omega,
             Nat.add_mod_right, Nat.mod_eq_of_lt hk]
         · have heq : k.1 + 1 = 2 * G.N + 3 := by omega
           rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
       right_inv := fun k => Fin.ext (by
         have hk := k.2
         dsimp only [nextIdx, M] at hk ⊢
         by_cases h0 : k.1 = 0
         · have hm : (2 * G.N + 3 - 1) % (2 * G.N + 3) = 2 * G.N + 2 := Nat.mod_eq_of_lt (by omega)
           rw [h0, zero_add, hm, show 2 * G.N + 2 + 1 = 2 * G.N + 3 by omega, Nat.mod_self]
         · have hm : (k.1 - 1) % (2 * G.N + 3) = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
           rw [show k.1 + (2 * G.N + 3) - 1 = (k.1 - 1) + (2 * G.N + 3) by omega,
             Nat.add_mod_right, hm, show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk]) }
   let g_lat : Fin M -> ℕ := fun k => ∑ t ∈ PosTris,
     if segPiercesTri P0 (γ k) (G.p (t.vert 0)) (G.p (t.vert 1)) (G.p (t.vert 2)) then 1 else 0
   have hlat_eq : S_lat = (∑ k : Fin M, g_lat k) + (∑ k : Fin M, g_lat (e_next k)) := by
     dsimp only [S_lat, g_lat, e_next]
     simp only [Finset.sum_add_distrib]
     congr 1
     apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro t _
     simp only [segPiercesTri_symm (γ (nextIdx k)) P0]; rfl
   rw [hlat_eq, Fintype.sum_equiv e_next _ g_lat (fun _ => rfl)]
   exact ⟨∑ k : Fin M, g_lat k, rfl⟩
 have hSurf_ev : Even S_surf :=
   hsum_even Finset.univ _ (fun k _ => G.surf_crossings_even P0 (γ k) (γ (nextIdx k)))
 have hBase_eq : S_base = G.crossingCount + 1 := by
   have h1 : S_base = (AllPairs.filter targetCross).card := by
     dsimp only [S_base, AllPairs]
     rw [Finset.card_filter, Finset.sum_product]
     apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro t ht
     simp only [hγ_pierce k t ht]; rfl
   rw [h1]
   let BaseEq := (AllPairs.filter targetCross).filter (fun kt => kt.1.1 < 2 * G.N)
   let BaseClose := (AllPairs.filter targetCross).filter (fun kt => ¬(kt.1.1 < 2 * G.N))
   have hpart : AllPairs.filter targetCross = BaseEq ∪ BaseClose := by
     ext x; simp only [BaseEq, BaseClose, Finset.mem_union, Finset.mem_filter]
     by_cases h : x.1.1 < 2 * G.N <;> simp [h]
   have hdisj : Disjoint BaseEq BaseClose := by
     rw [Finset.disjoint_left]; intro x h1 h2; simp only [BaseEq, BaseClose, Finset.mem_filter] at h1 h2
     exact h2.2 h1.2
   have hClose_eq : BaseClose = {(⟨2 * G.N + 1, by omega⟩, σ0)} := by
     ext ⟨k, t⟩
     simp only [BaseClose, AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
       Finset.mem_singleton, Prod.mk.injEq]
     constructor
     · rintro ⟨⟨ht_mem, htc⟩, hnotlt⟩
       simp only [targetCross, hnotlt, ↓reduceDIte] at htc
       by_cases hk1 : k.1 = 2 * G.N + 1
       · simp only [hk1, ↓reduceIte] at htc
         exact ⟨Fin.ext hk1, htc⟩
       · simp only [hk1, ↓reduceIte] at htc
     · rintro ⟨rfl, rfl⟩
       refine ⟨⟨hσ0_mem, ?_⟩, show ¬(2 * G.N + 1 < 2 * G.N) by omega⟩
       simp only [targetCross, show ¬(2 * G.N + 1 < 2 * G.N) by omega, ↓reduceDIte, ↓reduceIte]
   have hEq_card : BaseEq.card = G.crossingCount := by
     unfold PLImmersionData.crossingCount
     refine Finset.card_bij (fun kt h => (⟨kt.1.1, (Finset.mem_filter.mp h).2⟩, kt.2)) ?_ ?_ ?_
     · intro ⟨k, t⟩ hmem
       simp only [BaseEq, AllPairs, PosTris, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem ⊢
       obtain ⟨⟨ht_sz, htc⟩, hlt⟩ := hmem
       simp only [targetCross, hlt, ↓reduceDIte] at htc
       exact ⟨ht_sz, htc.1, htc.2⟩
     · intro ⟨k1, t1⟩ _ ⟨k2, t2⟩ _ h
       simp only [Prod.mk.injEq, Fin.mk.injEq] at h
       exact Prod.ext (Fin.ext h.1) h.2
     · intro ⟨j, t⟩ hmem
       simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
       refine ⟨(⟨j.1, by omega⟩, t), ?_, rfl⟩
       simp only [BaseEq, AllPairs, PosTris, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
         targetCross, j.2, ↓reduceDIte, and_true]
       exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
   rw [hpart, Finset.card_union_of_disjoint hdisj, hEq_card, hClose_eq, Finset.card_singleton]
 rw [hdecomp] at hTotal_ev
 rcases hTotal_ev with ⟨a, ha⟩
 rcases hLat_ev with ⟨b, hb⟩
 rcases hSurf_ev with ⟨c, hc⟩
 rw [hBase_eq] at ha
 refine ⟨a - b - c - 1, ?_⟩
 omega
end MO264140Proof
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264140.main) := by
 intro hmain
 obtain ⟨e, he, P, hP, hImm⟩ := hmain 2 (by omega) MO264140Proof.RP2
   ⟨MO264140Proof.veronese, MO264140Proof.isSmoothEmbedding_veronese⟩
 let D := MO264140Proof.extractLiftedData e he P hP hImm
 obtain ⟨G⟩ := MO264140Proof.exists_PLImmersionData D
 exact (Nat.not_even_iff_odd.mpr G.odd_crossingCount) G.even_crossingCount
