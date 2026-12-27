import OMAStatements.S_identical_atomic_surroundings_radius_below_ten_r

/-!
# A regularity radius strictly below ten covering radii in three dimensions

Source: https://arxiv.org/abs/1909.05805 and https://arxiv.org/abs/2306.11127
Credit: @Cameron-Lyons

We take c = 10 - 1/10^12. Rescale the covering radius to one. A System
is a putative counterexample. Its centered L-clusters agree at L = c.
G X x t is the stabilizer at radius t, and its height counts prime factors
of its order with multiplicity.

The main steps are System.no_surround, System.height2, System.bridge,
Gap.wide, System.polygon, Polygon.parallel and Polygon.common.
The last two give the same nearest displacement vectors at every site.
A nonidentity rotation then survives all the way to L, contradicting
the forced chain of strict subgroup inclusions in System.last.

The proof uses no classification theorem for finite subgroups of O(3).
It counts pole stabilizers and uses explicit circle inequalities.
-/

/-! ## 1. Propagation of local matches and the strict decrease of stabilizers -/

open Set Metric
open scoped RealInnerProductSpace

noncomputable section
namespace Crystal

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev O := E ≃ₗᵢ[ℝ] E

abbrev eps : ℝ := 1 / 1000000000000
abbrev b : ℝ := 2 - eps
abbrev L : ℝ := 8 + b

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}

def Match (X : Set E) (x y : E) (t : ℝ) (A : O) : Prop :=
  ∀ v : E, ‖v‖ ≤ t → (x + v ∈ X ↔ y + A v ∈ X)

def Global (X : Set E) (x y : E) (A : O) : Prop :=
  ∀ v : E, x + v ∈ X ↔ y + A v ∈ X

structure System (X : Set E) : Prop where
  sep : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → r ≤ dist x y
  cover : ∀ z : E, ∃ x ∈ X, dist x z ≤ 1
  same : ∀ x ∈ X, ∀ y ∈ X, ∃ A : O, Match X x y L A
  bad : ¬ ∀ x ∈ X, ∀ y ∈ X, ∃ A : O, Global X x y A

@[simp] lemma one_app (v : E) : (1 : O) v = v := rfl
@[simp] lemma mul_app (A B : O) (v : E) : (A * B) v = A (B v) := rfl
@[simp] lemma inv_app (A : O) (v : E) : A⁻¹ v = A.symm v := rfl
@[simp] lemma nmap (A : O) (v : E) : ‖A v‖ = ‖v‖ := A.norm_map v

lemma Match.mono {u : ℝ} (h : Match X x y t A) (hu : u ≤ t) : Match X x y u A :=
  fun v hv => h v (hv.trans hu)

lemma Match.trans (h : Match X x y t A) (k : Match X y z t B) :
    Match X x z t (B * A) :=
  fun v hv => (h v hv).trans (k (A v) (by simpa using hv))

lemma Match.rev (h : Match X x y t A) : Match X y x t A⁻¹ := by
  intro v hv
  simpa using (h (A.symm v) (by simpa using hv)).symm

lemma Match.step (h : Match X x y (t + d) A) {u : E} (hu : ‖u‖ ≤ d) :
    Match X (x+u) (y+A u) t A := by
  intro v hv
  simpa only [map_add, add_assoc] using h (u+v) (by
    have := norm_add_le u v
    linarith)

def G (X : Set E) (x : E) (t : ℝ) : Subgroup O where
  carrier := {A | Match X x x t A}
  one_mem' := by intro v _; rfl
  mul_mem' := fun {A B} h k => Match.trans k h
  inv_mem' := fun h => Match.rev h

lemma mem_G : A ∈ G X x t ↔ Match X x x t A := Iff.rfl

lemma G_anti (h : t ≤ d) : G X x d ≤ G X x t :=
  fun _ ha => Match.mono ha h

lemma Match.extend (h : Match X x y t A) (k : Match X x y d B)
    (ht : t ≤ d) (he : G X x t = G X x d) : Match X x y d A := by
  have h' : B⁻¹ * A ∈ G X x t := h.trans (k.rev.mono ht)
  rw [he, mem_G] at h'
  simpa only [mul_inv_cancel_left] using h'.trans k

lemma Match.conj (h : Match X x y t A) (k : Match X y y t B) :
    Match X x x t (A⁻¹ * B * A) := by
  rw [mul_assoc]
  exact (h.trans k).trans h.rev

lemma Match.move_eq (h : Match X x y d A) (ht : t ≤ d)
    (he : G X x t = G X x d) : G X y t = G X y d := by
  refine le_antisymm ?_ (G_anti ht)
  intro B hB
  have hc : A⁻¹ * B * A ∈ G X x t := (h.mono ht).conj hB
  rw [he, mem_G] at hc
  rw [mem_G]
  have := h.rev.conj hc
  simpa only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using this

lemma System.finite (P : System X) (z : E) (t : ℝ) : (X ∩ closedBall z t).Finite := by
  obtain ⟨r, hr, h⟩ := P.sep
  obtain ⟨u, hu⟩ := (isCompact_closedBall z t).elim_finite_subcover
    (fun x : E => ball x (r / 2)) (fun _ => isOpen_ball) (by
      intro y _
      exact mem_iUnion.mpr ⟨y, mem_ball_self (half_pos hr)⟩)
  have hs (x : E) : (X ∩ ball x (r/2)).Subsingleton := by
    rintro v ⟨hv,hv'⟩ w ⟨hw,hw'⟩
    by_contra hn
    have := h v hv w hw hn
    have := dist_triangle_right v w x
    rw [mem_ball] at hv' hw'
    linarith
  apply (u.finite_toSet.biUnion (fun x _ => (hs x).finite)).subset
  rintro x ⟨hx,hx'⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hu hx')
  exact mem_iUnion₂.mpr ⟨y,hy,hx,hxy⟩

lemma System.closest (P : System X) {Y : Set E} (h : Y ⊆ X) (hne : Y.Nonempty) (z : E) :
    ∃ x ∈ Y, ∀ y ∈ Y, dist x z ≤ dist y z := by
  obtain ⟨v,hv⟩ := hne
  have hf : (Y ∩ closedBall z (dist v z)).Finite :=
    (P.finite z (dist v z)).subset (fun _ u => ⟨h u.1,u.2⟩)
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := hf.isCompact.exists_isMinOn
    ⟨v,hv,mem_closedBall.mpr le_rfl⟩ (continuous_id.dist (continuous_const (y := z))).continuousOn
  refine ⟨x,hx,fun y hy => ?_⟩
  rcases le_total (dist y z) (dist v z) with ht | ht
  · exact hm ⟨hy,ht⟩
  · exact (mem_closedBall.mp hx').trans ht

inductive Path (X : Set E) (d : ℝ) (x : E) : E → Prop
  | start (hx : x ∈ X) : Path X d x x
  | step {y z : E} (h : Path X d x y) (hz : z ∈ X) (hzy : dist z y ≤ d) : Path X d x z

lemma Path.mem (h : Path X d x y) : y ∈ X := by cases h <;> assumption

lemma Path.trans (h : Path X d x y) (k : Path X d y z) : Path X d x z := by
  induction k with
  | start => exact h
  | step _ hz hd ih => exact ih.step hz hd

lemma Path.rev (h : Path X d x y) : Path X d y x := by
  induction h with
  | start hx => exact .start hx
  | step h hz hd ih =>
    rw [dist_comm] at hd
    exact ((Path.start hz).step h.mem hd).trans ih

def Dense (X : Set E) (d t : ℝ) :=
  ∀ x ∈ X, ∀ z ∈ X, ∃ y, Path X d x y ∧ dist z y ≤ t

lemma System.propagate (P : System X) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hl : t+d ≤ L) (hx : x ∈ X) (_hy : y ∈ X) (ha : Match X x y (t+d) A)
    (he : G X x t = G X x (t+d)) (hp : Path X d x z) :
    Match X z (y+A (z-x)) (t+d) A := by
  induction hp with
  | start => simpa using ha
  | @step w z h hw hdist ih =>
    have hu : ‖z-w‖ ≤ d := by rwa [dist_eq_norm] at hdist
    have m := ih.step hu
    rw [add_sub_cancel,add_assoc, ← map_add, show w-x+(z-w)=z-x by abel] at m
    have hm : y + A (z-x) ∈ X := by
      simpa using (m 0 (by simpa using ht)).mp (by simpa using hw)
    obtain ⟨B,hB⟩ := P.same z hw _ hm
    obtain ⟨D,hD⟩ := P.same x hx z hw
    exact m.extend (hB.mono hl) (by linarith) ((hD.mono hl).move_eq (by linarith) he)

lemma System.send (P : System X) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hl : t+d ≤ L) (hx : x ∈ X) (hy : y ∈ X) (ha : Match X x y (t+d) A)
    (he : G X x t = G X x (t+d)) (hp : Dense X d (t+d)) (hz : z ∈ X) :
    y+A (z-x) ∈ X := by
  obtain ⟨w,hw,hw'⟩ := hp x hx z hz
  rw [dist_eq_norm] at hw'
  have m := P.propagate ht hd hl hx hy ha he hw
  have q := (m (z-w) hw').mp (by simpa using hz)
  rwa [add_assoc, ← map_add, show w-x+(z-w)=z-x by abel] at q

lemma System.drop (P : System X) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hl : t+d ≤ L) (hx : x ∈ X) (hp : Dense X d (t+d)) :
    G X x (t+d) < G X x t := by
  refine lt_of_le_of_ne (G_anti (by linarith)) ?_
  intro he
  apply P.bad
  intro v hv w hw
  obtain ⟨A,hA⟩ := P.same v hv w hw
  obtain ⟨B,hB⟩ := P.same x hx v hv
  have ev := (hB.mono hl).move_eq (show t ≤ t + d by linarith) he.symm
  have ew := (hA.mono hl).move_eq (show t ≤ t + d by linarith) ev
  refine ⟨A, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa using P.send ht hd hl hv hw (hA.mono hl) ev hp h
  · simpa using P.send ht hd hl hw hv (hA.rev.mono hl) ew hp h

lemma System.nonempty (P : System X) : X.Nonempty := by
  obtain ⟨x,hx,_⟩ := P.cover 0
  exact ⟨x,hx⟩

lemma System.close_path (P : System X) (d : ℝ) (hx : x ∈ X) (z : E) :
    ∃ y, Path X d x y ∧ ∀ w, Path X d x w → dist y z ≤ dist w z :=
  P.closest (Y := {y | Path X d x y}) (fun _ h => Path.mem h) ⟨x,.start hx⟩ z

end Crystal
end

/-! ## 2. Voronoi cells, connectivity and the common nearest distance s -/

noncomputable section
namespace Crystal

open Filter Topology

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}

def vec (X : Set E) (x : E) (r : ℝ) := {v : E | x+v ∈ X ∧ ‖v‖ ≤ r}

lemma System.fv (P : System X) (x : E) (r : ℝ) : (vec X x r).Finite := by
  apply ((P.finite x r).image (fun y => y-x)).subset
  rintro v ⟨hv,h⟩
  exact ⟨x+v, ⟨hv, by simpa [mem_closedBall, dist_eq_norm]⟩, by simp⟩

def cell (X : Set E) (x : E) : Set E :=
  closedBall 0 2 ∩ {w | ∀ v ∈ vec X x 4, 2 * ⟪w, v⟫ ≤ ‖v‖^2}

lemma cell_compact (X : Set E) (x : E) : IsCompact (cell X x) := by
  unfold cell
  simp only [Set.ofPred_forall]
  refine (isCompact_closedBall _ _).inter_right (isClosed_iInter fun v =>
    isClosed_iInter fun _ => ?_)
  exact isClosed_le (by fun_prop) continuous_const

lemma cell_zero (X : Set E) (x : E) : 0 ∈ cell X x :=
  ⟨mem_closedBall_self (by norm_num), fun v _ => by simp⟩

lemma System.cell_le (P : System X) {w : E} (hw : w ∈ cell X x) : ‖w‖ ≤ 1 := by
  obtain ⟨y,hy,hy'⟩ := P.cover (x+w)
  let v := y-x
  have h : ‖w-v‖ ≤ 1 := by
    rwa [dist_comm,dist_eq_norm, show x+w-y=w-v by unfold v; abel] at hy'
  have hv : v ∈ vec X x 4 := by
    refine ⟨by simpa [v],?_⟩
    have h2 : ‖w‖ ≤ 2 := by simpa [mem_closedBall] using hw.1
    have := norm_sub_le w (w-v)
    rw [sub_sub_cancel] at this
    linarith
  have he := hw.2 v hv
  have hi : ‖w-v‖^2 ≤ 1^2 := by gcongr
  rw [norm_sub_sq_real] at hi
  nlinarith [norm_nonneg w]

lemma System.move (P : System X) {w u : E} (hw : w ∈ cell X x)
    (h : ∀ v ∈ vec X x 4, 2 * ⟪w,v⟫ = ‖v‖^2 → ⟪u,v⟫ ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ w+t • u ∈ cell X x := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w+t • u‖ < 2 := by
    have hc : Continuous (fun t : ℝ => ‖w+t • u‖) := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      (hc.continuousAt.eventually (gt_mem_nhds (by simpa using (P.cell_le hw).trans_lt (show (1:ℝ) < 2 by norm_num))))
  have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ∈ vec X x 4, 2 * ⟪w+t • u,v⟫ ≤ ‖v‖^2 := by
    rw [(P.fv x 4).eventually_all]
    intro v hv
    rcases (hw.2 v hv).eq_or_lt with heq|hlt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [inner_add_left,real_inner_smul_left]
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t from le_of_lt ht) (h v hv heq)]
    · have hc : Continuous (fun t : ℝ => 2 * ⟪w+t • u,v⟫) := by fun_prop
      apply eventually_nhdsWithin_of_eventually_nhds
      have h0 : 2*⟪w+(0:ℝ) • u,v⟫ < ‖v‖^2 := by simpa
      exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ h => le_of_lt h
  obtain ⟨t,ht,ht',ht''⟩ := (he.and (hq.and (eventually_mem_nhdsWithin))).exists
  exact ⟨t,ht'',by simpa [mem_closedBall] using ht.le,ht'⟩

lemma cap_norm {u v : E} (hu : ‖u‖ = 1) (h : ‖v‖^2 ≤ 2 * ⟪u,v⟫) :
    ‖v‖ ≤ 2 := by
  have := real_inner_le_norm u v
  rw [hu] at this
  nlinarith [norm_nonneg v]

lemma System.cap (P : System X) (x : E) (u : E) (hu : ‖u‖ = 1) :
    ∃ v ∈ vec X x 2, v ≠ 0 ∧ ‖v‖^2 ≤ 2 * ⟪u,v⟫ := by
  by_contra! h
  have hs (v : E) (hv : v ∈ vec X x 4) (hne : v ≠ 0) :
      2 * ⟪u,v⟫ < ‖v‖^2 := by
    by_contra! he
    exact (h v ⟨hv.1,cap_norm hu he⟩ hne).not_ge he
  have hc : u ∈ cell X x := by
    refine ⟨by norm_num [mem_closedBall,hu], fun v hv => ?_⟩
    by_cases he : v = 0
    · simp [he]
    exact (hs v hv he).le
  obtain ⟨t,ht,ht'⟩ := P.move (u := u) hc (by
    intro v hv he
    by_cases hv0 : v = 0
    · simp [hv0]
    exact ((hs v hv hv0).ne he).elim)
  have := P.cell_le ht'
  rw [show u + t • u = (1+t) • u by rw [add_smul,one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),hu] at this
  linarith

def unitV (v : E) : E := ‖v‖⁻¹ • v

lemma uv_norm {v : E} (hv : v ≠ 0) : ‖unitV v‖ = 1 := by
  rw [unitV,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma uv_cancel (v : E) : ‖v‖ • unitV v = v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [unitV, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

lemma System.path (P : System X) (hx : x ∈ X) (hz : z ∈ X) : Path X 2 x z := by
  obtain ⟨y,hp,hm⟩ := P.close_path 2 hx z
  apply hp.step hz
  by_contra! h
  have he : z-y ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (by linarith))
  obtain ⟨v,hv,hv0,hv'⟩ := P.cap y _ (uv_norm he)
  have hi : ‖z-y‖^2 ≤ ‖z-y-v‖^2 := by
    have := hm _ (hp.step hv.1 (by simpa [dist_eq_norm] using hv.2))
    rw [dist_comm,dist_comm (y+v),dist_eq_norm,dist_eq_norm,← sub_sub] at this
    gcongr
  rw [norm_sub_sq_real (z-y) v,show ⟪z-y,v⟫=‖z-y‖*⟪unitV (z-y),v⟫ by
    rw [←real_inner_smul_left,uv_cancel]] at hi
  rw [dist_eq_norm] at h
  have hpv : 0 < ⟪unitV (z-y),v⟫ := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv0)]
  nlinarith

lemma System.dense (P : System X) (ht : 0 ≤ t) : Dense X 2 t := by
  exact fun _ hx _ hz => ⟨_,P.path hx hz, by simpa⟩

structure Space (X : Set E) (s : ℝ) : Prop where
  pos : 0 < s
  sep : ∀ x ∈ X, ∀ y ∈ X, y ≠ x → s ≤ dist y x
  hit : ∀ x ∈ X, ∃ v : E, x+v ∈ X ∧ ‖v‖ = s

variable {s : ℝ}

lemma Space.step (S : Space X s) (hx : x ∈ X) {v : E} (hv : x+v ∈ X)
    (h : v ≠ 0) : s ≤ ‖v‖ := by
  simpa [dist_eq_norm] using S.sep x hx _ hv (by simpa using h)

lemma Space.pair (S : Space X s) {v w : E} (hv : x+v ∈ X) (hw : x+w ∈ X)
    (h : v ≠ w) : s ≤ ‖v-w‖ := by
  simpa [dist_eq_norm] using S.sep _ hw _ hv (by simpa using h)

lemma System.spacing (P : System X) : ∃ s, Space X s := by
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨v,⟨hv,hv'⟩,hv0,_⟩ := P.cap x (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨y,⟨hy,hne⟩,hm⟩ := P.closest (Y := {z | z ∈ X ∧ z ≠ x}) (fun _ h => h.1)
    ⟨_,hv,by simpa using hv0⟩ x
  have hs : dist y x ≤ 2 := (hm _ ⟨hv,by simpa using hv0⟩).trans
    (by simpa [dist_eq_norm] using hv')
  refine ⟨dist y x, dist_pos.mpr hne, ?_, ?_⟩
  · intro a ha c hc hn
    rw [dist_eq_norm c]
    by_contra! h
    obtain ⟨A,hA⟩ := P.same a ha x hx
    have he := (hA (c-a) (by unfold L b eps; linarith)).mp (by simpa using hc)
    have hh := hm _ ⟨he,by simpa [sub_eq_zero] using hn⟩
    rw [dist_eq_norm (x+_),add_sub_cancel_left, nmap] at hh
    exact h.not_ge hh
  · intro z hz
    obtain ⟨A,hA⟩ := P.same x hx z hz
    rw [dist_eq_norm] at hs ⊢
    exact ⟨A (y-x), (hA _ (by unfold L b eps; linarith)).mp (by simpa using hy), nmap _ _⟩

lemma perp (a c : E) : ∃ u : E, ‖u‖ = 1 ∧ ⟪u,a⟫ = 0 ∧ ⟪u,c⟫ = 0 := by
  let U := Submodule.span ℝ ({a,c} : Set E)
  have h : U ≠ ⊤ := by
    intro he
    have hle : Module.finrank ℝ U ≤ 2 := by
      have hi := finrank_span_le_card (R := ℝ) ({a,c} : Set E)
      apply hi.trans
      simpa using (Finset.card_insert_le a {c})
    rw [he,finrank_top] at hle
    simp [E] at hle
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Uᗮ ≠ ⊥ from mt Submodule.orthogonal_eq_bot_iff.mp h)
  have hh := (U.mem_orthogonal' v).mp hv
  refine ⟨unitV v,uv_norm hv0,?_,?_⟩
  · rw [unitV,real_inner_smul_left,hh a (Submodule.subset_span (by simp)),mul_zero]
  · rw [unitV,real_inner_smul_left,hh c (Submodule.subset_span (by simp)),mul_zero]

lemma System.active (P : System X) (x : E) :
    ∃ w ∈ cell X x, ∀ u : E, ‖u‖ = 1 →
      ∃ v ∈ vec X x 4, 2 * ⟪w,v⟫ = ‖v‖^2 ∧ ⟪u,v⟫ ≠ 0 := by
  obtain ⟨w,hw,hmax⟩ := (cell_compact X x).exists_isMaxOn
    ⟨_,cell_zero X x⟩ continuous_norm.continuousOn
  refine ⟨w,hw, fun u hu => ?_⟩
  by_contra! h
  have step (a : E) (ha : ‖a‖ = 1) (h : ∀ v ∈ vec X x 4,
      2 * ⟪w,v⟫ = ‖v‖^2 → ⟪a,v⟫ ≤ 0) : ⟪a,w⟫ < 0 := by
    obtain ⟨t,ht,ht'⟩ := P.move hw h
    have he : ‖w+t • a‖ ≤ ‖w‖ := hmax ht'
    have hsq : ‖w+t • a‖^2 ≤ ‖w‖^2 := by gcongr
    rw [norm_add_sq_real,real_inner_comm,real_inner_smul_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht,ha] at hsq
    by_contra! hn
    nlinarith [mul_nonneg ht.le hn]
  have h₁ := step u hu fun v hv e => (h v hv e).le
  have h₂ := step (-u) (by simpa) fun v hv e => by rw [inner_neg_left,h v hv e]; simp
  rw [inner_neg_left] at h₂
  linarith

lemma four_sum (w a c f : E) :
    ‖a‖^2 + ‖c‖^2 + ‖f‖^2 + ‖a-c‖^2 + ‖a-f‖^2 + ‖c-f‖^2 +
    ‖(4:ℝ) • w - (a+c+f)‖^2 =
    4*(‖w‖^2 + ‖w-a‖^2 + ‖w-c‖^2 + ‖w-f‖^2) := by
  simp only [norm_sub_sq_real, norm_add_sq_real, norm_smul, real_inner_smul_left,
    inner_add_left, inner_add_right, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  ring

lemma System.spacing_sq (P : System X) (S : Space X s) : 6*s^2 ≤ 16 := by
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨w,hw,h⟩ := P.active x
  have hex (a c : E) : ∃ v ∈ vec X x 4, 2 * ⟪w,v⟫ = ‖v‖^2 ∧ v ≠ 0 ∧ v ≠ a ∧ v ≠ c := by
    obtain ⟨u,hu,hu',hu''⟩ := perp a c
    obtain ⟨v,hv,hv',hn⟩ := h u hu
    exact ⟨v,hv,hv',fun e => hn (by simp [e]),
      fun e => hn (by rw [e,hu']),fun e => hn (by rw [e,hu''])⟩
  obtain ⟨a,ha,ea,ha0,_⟩ := hex 0 0
  obtain ⟨c,hc,ec,hc0,hca,_⟩ := hex a 0
  obtain ⟨f,hf,ef,hf0,hfa,hfc⟩ := hex a c
  have sq (v : E) (h : s ≤ ‖v‖) : s^2 ≤ ‖v‖^2 := pow_le_pow_left₀ S.pos.le h 2
  have hi := four_sum w a c f
  rw [norm_sub_sq_real w a,norm_sub_sq_real w c,norm_sub_sq_real w f] at hi
  have hw' := P.cell_le hw
  have hh : ‖w‖^2 ≤ 1 := by nlinarith [norm_nonneg w]
  linarith only [hi, ea, ec, ef, hh, sq_nonneg ‖(4:ℝ) • w - (a+c+f)‖,
    sq _ (S.step hx ha.1 ha0),sq _ (S.step hx hc.1 hc0),sq _ (S.step hx hf.1 hf0),
    sq _ (S.pair ha.1 hc.1 hca.symm),sq _ (S.pair ha.1 hf.1 hfa.symm),
    sq _ (S.pair hc.1 hf.1 hfc.symm)]

lemma System.spacing_le (P : System X) (S : Space X s) : s ≤ 1.64 := by
  nlinarith [P.spacing_sq S]

end Crystal
end

/-! ## 3. Why the cluster at radius two cannot admit central inversion -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}

abbrev minus : O := LinearIsometryEquiv.neg ℝ

@[simp] lemma minus_app (v : E) : minus v = -v := rfl

lemma Match.minus (h : Match X x y t A) (k : Crystal.minus ∈ G X x t) :
    Crystal.minus ∈ G X y t := by
  have hc : A⁻¹⁻¹ * Crystal.minus * A⁻¹ = Crystal.minus := by
    ext v
    simp
  rw [mem_G] at k ⊢
  rw [← hc]
  exact h.rev.conj k

lemma System.gap (P : System X) : ∃ D : ℝ, 2 < D ∧
    ∀ x ∈ X, ∀ v : E, x+v ∈ X → 2 < ‖v‖ → D ≤ ‖v‖ := by
  obtain ⟨z,hz⟩ := P.nonempty
  let Y := {y ∈ X | 2 < dist y z}
  by_cases he : Y.Nonempty
  · obtain ⟨a,ha,hm⟩ := P.closest (Y := Y) (fun _ h => h.1) he z
    refine ⟨min 3 (dist a z),lt_min (by norm_num) ha.2, ?_⟩
    intro x hx v hv h
    by_cases hv3 : 3 ≤ ‖v‖
    · exact min_le_of_left_le hv3
    obtain ⟨A,hA⟩ := P.same x hx z hz
    have hu := (hA v (by unfold L b eps; linarith)).mp hv
    apply min_le_of_right_le
    simpa [dist_eq_norm] using hm _ ⟨hu,by simpa [dist_eq_norm]⟩
  · refine ⟨3,by norm_num, fun x hx v hv h => ?_⟩
    by_contra! h3
    obtain ⟨A,hA⟩ := P.same x hx z hz
    have hu := (hA v (by unfold L b eps; linarith)).mp hv
    exact he ⟨_,hu,by simpa [dist_eq_norm]⟩

lemma System.mid (P : System X) (x v : E) : ∃ u : E, x+u ∈ X ∧
    ‖u+u-v‖ ≤ 2 ∧ ‖u‖ ≤ ‖v‖/2+1 ∧ ‖v-u‖ ≤ ‖v‖/2+1 := by
  obtain ⟨y,hy,h⟩ := P.cover (x+(1/2:ℝ) • v)
  let u := y-x
  have he : ‖u - (1/2:ℝ) • v‖ ≤ 1 := by
    rwa [dist_eq_norm,←sub_sub] at h
  have hh : ‖(1/2:ℝ) • v‖ = ‖v‖/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  refine ⟨u,by simpa [u],?_,?_,?_⟩
  · rw [show u+u-v=(2:ℝ) • (u-(1/2:ℝ) • v) by module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  · have := norm_add_le (u-(1/2:ℝ) • v) ((1/2:ℝ) • v)
    rw [sub_add_cancel,hh] at this
    linarith
  · have := norm_sub_le ((1/2:ℝ) • v) (u-(1/2:ℝ) • v)
    rw [show (1/2:ℝ) • v - (u-(1/2:ℝ) • v) = v-u by module,hh] at this
    linarith

lemma System.no_minus (P : System X) (hx : x ∈ X) : minus ∉ G X x 2 := by
  intro hm
  have hi (y : E) (hy : y ∈ X) : Match X y y 2 minus := by
    obtain ⟨A,hA⟩ := P.same x hx y hy
    exact (hA.mono (show 2 ≤ L by norm_num [L,b,eps])).minus hm
  obtain ⟨D,hD,hg⟩ := P.gap
  let a := (D-2)/2
  have ha : 0 < a := by unfold a; linarith
  have aux (n : ℕ) : ∀ x ∈ X, ∀ y ∈ X, ∀ A : O, Match X x y 2 A →
      ∀ v : E, x+v ∈ X → ‖v‖ ≤ 2+n*a → y+A v ∈ X := by
    induction n with
    | zero =>
      intro x hx y _ A h v hv hv'
      exact (h _ (by simpa using hv')).mp hv
    | succ n ih =>
      intro z hz y hy A h v hv hv'
      rcases le_or_gt ‖v‖ 2 with le | lt
      · exact (h _ le).mp hv
      have hd := hg z hz v hv lt
      obtain ⟨u,hu,hu',hua,hub⟩ := P.mid z v
      have hh : ‖v‖/2+1 ≤ 2+n*a := by
        rw [Nat.cast_succ] at hv'
        unfold a at *
        linarith
      have h1 := ih _ hz _ hy A h _ hu (hua.trans hh)
      have h2 := ih _ hu _ hu minus (hi _ hu) (v-u) (by simpa using hv) (hub.trans hh)
      rw [minus_app,show z+u+ -(v-u) = z+(u+u-v) by abel] at h2
      have h3 := (h _ hu').mp h2
      have h4 := ih _ h1 _ h1 minus (hi _ h1) (A (u-v)) (by
        rw [add_assoc, ←map_add, show u+(u-v) = u+u-v by abel]
        exact h3) (by rw [nmap,norm_sub_rev]; exact hub.trans hh)
      rwa [minus_app,←map_neg,add_assoc,←map_add,show u+ -(u-v) = v by abel] at h4
  have send (x : E) (hx : x ∈ X) (y : E) (hy : y ∈ X) (A : O) (h : Match X x y 2 A)
      (v : E) (hv : x+v ∈ X) : y+A v ∈ X := by
    obtain ⟨n,hn⟩ := exists_nat_gt (‖v‖/a)
    rw [div_lt_iff₀ ha] at hn
    exact aux n x hx y hy A h v hv (by linarith)
  apply P.bad
  intro z hz y hy
  obtain ⟨A,hA⟩ := P.same z hz y hy
  have h := hA.mono (show 2 ≤ L by norm_num [L,b,eps])
  refine ⟨A,fun v => ⟨send z hz y hy A h v,fun hv => ?_⟩⟩
  simpa using send y hy z hz _ h.rev (A v) hv

end Crystal
end

/-! ## 4. Surrounding nearest directions and the length of a subgroup chain -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {s : ℝ}

def shell (X : Set E) (x : E) (s : ℝ) := {v : E | ‖v‖ = 1 ∧ x+s • v ∈ X}

def Surround (X : Set E) (x : E) (s : ℝ) :=
  ∀ u : E, ‖u‖ = 1 → ∃ v ∈ shell X x s, 1 ≤ 3 * ⟪u,v⟫

lemma shell_norm {v : E} (hs : 0 < s) (hv : v ∈ shell X x s) : ‖s • v‖ = s := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,hv.1,mul_one]

lemma Space.shell_ne (S : Space X s) (hx : x ∈ X) : (shell X x s).Nonempty := by
  obtain ⟨v,hv,he⟩ := S.hit x hx
  have hn : v ≠ 0 := norm_pos_iff.mp (he.trans_gt S.pos)
  exact ⟨unitV v,uv_norm hn,by rwa [←he,uv_cancel]⟩

lemma System.shell_finite (P : System X) (S : Space X s) (x : E) :
    (shell X x s).Finite := by
  apply ((P.fv x s).image unitV).subset
  intro v hv
  have hm := shell_norm S.pos hv
  exact ⟨s • v,⟨hv.2,hm.le⟩,by rw [unitV,hm,smul_smul,inv_mul_cancel₀ S.pos.ne',one_smul]⟩

lemma Space.shell_dot (S : Space X s) {v w : E} (hv : v ∈ shell X x s)
    (hw : w ∈ shell X x s) (hn : v ≠ w) : ⟪v,w⟫ ≤ 1/2 := by
  have hm := S.pair hv.2 hw.2 (fun h => hn ((smul_right_injective E S.pos.ne') h))
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos S.pos] at hm
  have hh : 1 ≤ ‖v-w‖ := le_of_mul_le_mul_left (by simpa) S.pos
  have he := norm_sub_sq_real v w
  rw [hv.1,hw.1] at he
  nlinarith

lemma Match.shell (h : Match X x y t A) (hs : 0 < s) (ht : s ≤ t)
    {v : E} (hv : v ∈ Crystal.shell X x s) : A v ∈ Crystal.shell X y s := by
  have q := (h (s • v) ((shell_norm hs hv).le.trans ht)).mp hv.2
  rw [map_smul] at q
  exact ⟨by simpa using hv.1,q⟩

lemma Match.surround (h : Match X x y t A) (hs : 0 < s) (ht : s ≤ t)
    (h₀ : Surround X x s) : Surround X y s := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h₀ (A.symm u) (by simpa)
  refine ⟨A v,h.shell hs ht hv,?_⟩
  have hi : ⟪u,A v⟫ = ⟪A.symm u,v⟫ := by
    simpa using A.inner_map_map (A.symm u) v
  rwa [hi]

lemma System.surround_dense (P : System X) (S : Space X s) (hx : x ∈ X)
    (hs : Surround X x s) (ht : 2*s ≤ t) : Dense X s t := by
  intro a ha z _
  obtain ⟨y,hp,hm⟩ := P.close_path s ha z
  refine ⟨y,hp,?_⟩
  by_contra! he
  obtain ⟨A,hA⟩ := P.same x hx y hp.mem
  have hu : z-y ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (by linarith [S.pos]))
  have hy := hA.surround S.pos ((P.spacing_le S).trans (by norm_num [L,b,eps])) hs
  obtain ⟨v,hv,hv'⟩ := hy _ (uv_norm hu)
  have hi : ‖z-y‖^2 ≤ ‖z-y-s • v‖^2 := by
    have := hm _ (hp.step hv.2 (by simp [dist_eq_norm,shell_norm S.pos hv]))
    rw [dist_comm,dist_comm (y+_),dist_eq_norm,dist_eq_norm,← sub_sub] at this
    gcongr
  rw [norm_sub_sq_real (z-y),shell_norm S.pos hv,real_inner_smul_right,
    show ⟪z-y,v⟫=‖z-y‖*⟪unitV (z-y),v⟫ by rw [←real_inner_smul_left,uv_cancel]] at hi
  rw [dist_eq_norm] at he
  have hq : 2*(‖z-y‖*⟪unitV (z-y),v⟫) > s := by
    nlinarith [S.pos, mul_le_mul_of_nonneg_left hv' (norm_nonneg (z-y))]
  nlinarith [mul_lt_mul_of_pos_left hq S.pos]

def factors (n : ℕ) : ℕ := n.primeFactorsList.length
def height (H : Subgroup O) : ℕ := factors (Nat.card H)

variable {H K : Subgroup O}

lemma factors_zero {n : ℕ} (h : n ≠ 0) : factors n = 0 ↔ n = 1 := by
  simp [factors,Nat.primeFactorsList_eq_nil,h]

lemma factors_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    factors (m*n) = factors m + factors n := by
  simpa only [factors, List.length_append] using (Nat.perm_primeFactorsList_mul hm hn).length_eq

lemma sub_fin (h : H ≤ K) (hk : Finite K) : Finite H :=
  Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

lemma height_lt (h : H < K) (hk : Finite K) : height H < height K := by
  have hf := sub_fin h.le hk
  have hlt : Nat.card H < Nat.card K := by
    have ht : (K : Set O).Finite := Set.toFinite _
    exact Set.ncard_lt_ncard (show (H : Set O) ⊂ (K : Set O) from h) ht
  obtain ⟨n,hn⟩ := Subgroup.card_dvd_of_le h.le
  have hn' : n ≠ 0 := by intro e; rw [e,mul_zero] at hn; omega
  have hn1 : n ≠ 1 := by intro e; rw [e,mul_one] at hn; omega
  have hn2 := mt (factors_zero hn').mp hn1
  unfold height
  rw [hn,factors_mul Nat.card_pos.ne' hn']
  omega

lemma System.chain (P : System X) (hx : x ∈ X) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hf : Finite (G X x t)) (hp : Dense X d (t+d)) (n : ℕ)
    (hl : t+n*d ≤ L) :
    height (G X x (t+n*d)) + n ≤ height (G X x t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc t] at hl ⊢
    have hu : t ≤ t+n*d := le_add_of_nonneg_right (by positivity)
    have hp' : Dense X d (t+n*d+d) := by
      intro z hz w hw
      obtain ⟨y,hy,hy'⟩ := hp _ hz _ hw
      exact ⟨y,hy,by linarith⟩
    have he := height_lt (P.drop (ht.trans hu) hd hl hx hp') (sub_fin (G_anti hu) hf)
    have := ih (by linarith)
    omega

lemma System.surround_count (P : System X) (S : Space X s) (hx : x ∈ X)
    (hs : Surround X x s) (hf : Finite (G X x s)) :
    5 ≤ height (G X x s) ∧ (s ≤ 1.59 → 5 ≤ height (G X x 2)) := by
  have h := P.spacing_le S
  constructor
  · have := P.chain hx S.pos.le S.pos.le hf (P.surround_dense S hx hs (by linarith)) 5
      (by norm_num [L,b,eps]; linarith)
    omega
  · intro h'
    have := P.chain hx (show (0:ℝ) ≤ 2 by norm_num) S.pos.le
      (sub_fin (G_anti (by linarith)) hf) (P.surround_dense S hx hs (by linarith)) 5
      (by norm_num [L,b,eps]; linarith)
    omega

lemma System.final_chain (P : System X) (hx : x ∈ X) (hf : Finite (G X x 2))
    (h : height (G X x 2) ≤ 3) :
    G X x 2 = G X x (2+b) ∧ height (G X x 2) = 3 ∧
    height (G X x L) = 0 ∧ G X x 2 < G X x b := by
  have hk : G X x (2+b) ≤ G X x 2 := G_anti (by norm_num [b,eps])
  have ht := P.chain hx (show 0 ≤ 2+b by norm_num [b,eps]) (show (0:ℝ) ≤ 2 by norm_num)
    (sub_fin hk hf) (P.dense (by norm_num [b,eps])) 3 (by norm_num [L,b,eps])
  rw [show 2+b+(3:ℕ)*(2:ℝ)=L by norm_num [L,b,eps]] at ht
  have he : G X x 2 = G X x (2+b) := by
    by_contra hne
    have := height_lt (lt_of_le_of_ne hk (Ne.symm hne)) hf
    omega
  rw [← he] at ht
  refine ⟨he,by omega,by omega,?_⟩
  have hu := P.drop (show 0 ≤ b by norm_num [b,eps]) (show (0:ℝ) ≤ 2 by norm_num)
    (by norm_num [L,b,eps]) hx (P.dense (by norm_num [b,eps]))
  rwa [add_comm, ← he] at hu

end Crystal
end

/-! ## 5. Linear isometries, proper rotations and orthonormal frames -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}

open Module LinearMap

def op (A : O) : Module.End ℝ E := A.toLinearEquiv.toLinearMap

@[simp] lemma op_app (A : O) (x : E) : op A x = A x := rfl
@[simp] lemma op_mul (A B : O) : op (A*B) = op A * op B := rfl
@[simp] lemma op_one : op (1 : O) = 1 := rfl

def sign : O →* ℝ where
  toFun A := LinearMap.det (op A)
  map_one' := by rw [op_one,map_one]
  map_mul' A B := by rw [op_mul,map_mul]

lemma det_neg (f : Module.End ℝ E) : LinearMap.det (-f) = -LinearMap.det f := by
  have h := LinearMap.det_smul (-1:ℝ) f
  norm_num [E] at h
  exact h

@[simp] lemma sign_minus : sign minus = -1 := by
  show LinearMap.det (op minus) = -1
  rw [show op minus = -(1:Module.End ℝ E) from rfl,det_neg,map_one]

lemma det_star (f : Module.End ℝ E) : LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix e.toBasis,LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose,
    LinearMap.det_toMatrix, star_trivial]

lemma adj_op (A : O) : LinearMap.adjoint (op A) = op A⁻¹ := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left]
  change ⟪v,A w⟫ = ⟪A.symm v,w⟫
  simpa using A.inner_map_map (A.symm v) w

@[simp] lemma sign_inv (A : O) : sign A⁻¹ = sign A := by
  change LinearMap.det (op A⁻¹) = LinearMap.det (op A)
  rw [←adj_op, det_star]

lemma sign_cases (A : O) : sign A = 1 ∨ sign A = -1 := by
  have h := map_mul sign A A⁻¹
  rw [mul_inv_cancel,map_one, sign_inv] at h
  exact or_iff_not_imp_left.mpr fun hn => by
    have : (sign A-1)*(sign A+1)=0 := by nlinarith
    rcases mul_eq_zero.mp this with h1|h1
    · exact (hn (by linarith)).elim
    · linarith

lemma axis (ha : sign A = 1) : ∃ v : E, ‖v‖ = 1 ∧ A v = v := by
  have hd : LinearMap.det (op A - 1) = 0 := by
    have h₀ : LinearMap.adjoint (1 : Module.End ℝ E) = 1 := by
      simp
    have he : op A * (op A⁻¹ - 1) = -(op A - 1) := by
      rw [mul_sub,←op_mul,mul_inv_cancel,op_one,mul_one,neg_sub]
    have hd := congrArg LinearMap.det he
    rw [map_mul,det_neg,show LinearMap.det (op A) = 1 from ha,one_mul,
      ← adj_op,show LinearMap.adjoint (op A) - 1 = LinearMap.adjoint (op A - 1) by rw [map_sub,h₀],
      det_star] at hd
    linarith
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
  rw [mem_ker,LinearMap.sub_apply,Module.End.one_apply,op_app,sub_eq_zero] at hv
  exact ⟨unitV v,uv_norm hv0,by rw [unitV,map_smul,hv]⟩

lemma minus_comm (A : O) : A * minus = minus * A := by
  ext v
  simp

@[simp] lemma minus_sq : minus * minus = (1 : O) := by
  ext v
  simp

def proper : O →* O where
  toFun A := if sign A = 1 then A else minus * A
  map_one' := by simp
  map_mul' A B := by
    rw [map_mul]
    rcases sign_cases A with h|h <;> rcases sign_cases B with k|k <;>
      norm_num [h,k,← mul_assoc,minus_comm A]
    rw [mul_assoc,minus_comm A,←mul_assoc,minus_sq,one_mul]

lemma proper_or (A : O) : proper A = A ∨ proper A = minus * A := by
  change (if sign A = 1 then A else minus * A) = A ∨
    (if sign A = 1 then A else minus * A) = minus * A
  split <;> simp

lemma proper_sign (A : O) : sign (proper A) = 1 := by
  change sign (if sign A = 1 then A else minus * A) = 1
  rcases sign_cases A with h|h <;> norm_num [h]

structure Frame (e a c : E) : Prop where
  he : ‖e‖ = 1
  ha : ‖a‖ = 1
  hc : ‖c‖ = 1
  hea : ⟪e,a⟫ = 0
  hec : ⟪e,c⟫ = 0
  hac : ⟪a,c⟫ = 0

variable {e a c : E}

lemma frame_of (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (h : ⟪e,a⟫ = 0) : ∃ c, Frame e a c := by
  obtain ⟨c,hc,h₁,h₂⟩ := perp e a
  exact ⟨c,he,ha,hc,h,by rwa [real_inner_comm],by rwa [real_inner_comm]⟩

lemma frame (he : ‖e‖ = 1) : ∃ a c, Frame e a c := by
  obtain ⟨a,ha,hea,_⟩ := perp e e
  exact ⟨a,frame_of he ha (by rwa [real_inner_comm])⟩

lemma Frame.onb (F : Frame e a c) :
    ∃ f : OrthonormalBasis (Fin 3) ℝ E, f 0 = e ∧ f 1 = a ∧ f 2 = c := by
  let v : Fin 3 → E := ![e,a,c]
  have ho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v,F.he,F.ha,F.hc,F.hea,F.hec,F.hac] <;>
      rw [real_inner_comm] <;> first | exact F.hea | exact F.hec | exact F.hac
  have htop := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E])
  refine ⟨OrthonormalBasis.mk ho htop.ge,?_,?_,?_⟩ <;> simp [v]

lemma Frame.expand (F : Frame e a c) (v : E) :
    ⟪e,v⟫ • e + ⟪a,v⟫ • a + ⟪c,v⟫ • c = v := by
  obtain ⟨f,he,ha,hc⟩ := F.onb
  simpa [Fin.sum_univ_succ,OrthonormalBasis.repr_apply_apply,he,ha,hc,add_assoc] using f.sum_repr v

lemma Frame.dot (F : Frame e a c) (v w : E) :
    ⟪v,w⟫ = ⟪e,v⟫ * ⟪e,w⟫ + ⟪a,v⟫ * ⟪a,w⟫ + ⟪c,v⟫ * ⟪c,w⟫ := by
  conv_lhs => rw [← F.expand v]
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]

lemma Frame.norm (F : Frame e a c) (v : E) :
    ‖v‖^2 = ⟪e,v⟫^2 + ⟪a,v⟫^2 + ⟪c,v⟫^2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using F.dot v v

lemma Frame.ext (F : Frame e a c) {v w : E} (h₁ : ⟪e,v⟫ = ⟪e,w⟫)
    (h₂ : ⟪a,v⟫ = ⟪a,w⟫) (h₃ : ⟪c,v⟫ = ⟪c,w⟫) : v = w := by
  have h := F.expand v
  rw [h₁,h₂,h₃,F.expand] at h
  exact h.symm

lemma Frame.sign_formula (F : Frame e a c) {r : ℝ} (h : A e = r • e) :
    sign A = r * (⟪a,A a⟫ * ⟪c,A c⟫ - ⟪a,A c⟫ * ⟪c,A a⟫) := by
  obtain ⟨f,he,ha,hc⟩ := F.onb
  change LinearMap.det (op A) = _
  rw [← LinearMap.det_toMatrix f.toBasis,Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,he,ha,hc,op_app,h,
    real_inner_smul_right,real_inner_self_eq_norm_sq,F.he,
    show ⟪a,e⟫ = 0 by rw [real_inner_comm,F.hea],
    show ⟪c,e⟫ = 0 by rw [real_inner_comm,F.hec]]
  ring

lemma sign_sq (A : O) : sign A ^ 2 = 1 := by rcases sign_cases A with h|h <;> norm_num [h]

lemma dot_image (h : A e = sign A • e) (v : E) : ⟪e,A v⟫ = sign A * ⟪e,v⟫ := by
  have he := A.inner_map_map e v
  rw [h,real_inner_smul_left] at he
  rw [← he,← mul_assoc,← sq,sign_sq,one_mul]

lemma Frame.plane_info (F : Frame e a c) (h : A e = sign A • e) :
    ⟪a,A a⟫^2 + ⟪c,A a⟫^2 = 1 ∧
    ⟪a,A c⟫ = -⟪c,A a⟫ ∧ ⟪c,A c⟫ = ⟪a,A a⟫ := by
  have h₀ := F.norm (A a)
  rw [nmap,F.ha,dot_image h,F.hea] at h₀
  have h₁ := F.dot (A a) (A c)
  rw [A.inner_map_map,F.hac,dot_image h,F.hea] at h₁
  have h₂ := F.sign_formula h
  have h₃ : ⟪a,A a⟫ * ⟪c,A c⟫ - ⟪a,A c⟫ * ⟪c,A a⟫ = 1 := by
    have hn : sign A ≠ 0 := by rcases sign_cases A with hh|hh <;> norm_num [hh]
    exact mul_left_cancel₀ hn (h₂.symm.trans (mul_one _).symm)
  have he : ⟪a,A a⟫^2 + ⟪c,A a⟫^2 = 1 := by linarith
  refine ⟨he,?_,?_⟩
  · linear_combination -⟪a,A c⟫ * he - ⟪a,A a⟫ * h₁ - ⟪c,A a⟫ * h₃
  · linear_combination -⟪c,A c⟫ * he - ⟪c,A a⟫ * h₁ + ⟪a,A a⟫ * h₃

lemma Frame.plane_a (F : Frame e a c) (h : A e = sign A • e) :
    A a = ⟪a,A a⟫ • a + ⟪c,A a⟫ • c := by
  have he := F.expand (A a)
  rw [dot_image h,F.hea,mul_zero,zero_smul,zero_add] at he
  exact he.symm

lemma Frame.plane_c (F : Frame e a c) (h : A e = sign A • e) :
    A c = (-⟪c,A a⟫) • a + ⟪a,A a⟫ • c := by
  obtain ⟨_,hu,hv⟩ := F.plane_info h
  have he := F.expand (A c)
  rw [dot_image h,F.hec,mul_zero,zero_smul,zero_add,hu,hv] at he
  exact he.symm

lemma Frame.Oext (F : Frame e a c) (h₁ : A e = B e) (h₂ : A a = B a) (h₃ : A c = B c) :
    A = B := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [← F.expand v]
  simp only [map_add,map_smul,h₁,h₂,h₃]

lemma Frame.Oeq (F : Frame e a c) (h : A e = sign A • e) (k : B e = sign B • e)
    (hs : sign A = sign B) (hv : A a = B a) : A = B := by
  apply F.Oext (h.trans (by rw [hs,k])) hv
  rw [F.plane_c h,F.plane_c k,hv]

end Crystal
end

/-! ## 6. Invariant lines, finite stabilizers and the projection to proper rotations -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

def Along (e v : E) : Prop := ∃ r : ℝ, v = r • e

def hor (e v : E) : E := v - ⟪e,v⟫ • e

lemma along_scalar (r : ℝ) (e : E) : Along e (r • e) := ⟨r,rfl⟩

lemma along_self (e : E) : Along e e := ⟨1, (one_smul ℝ e).symm⟩
lemma along_zero (e : E) : Along e 0 := ⟨0, (zero_smul ℝ e).symm⟩

lemma Along.trans (h : Along e v) (k : Along v w) : Along e w := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := k
  exact ⟨s*r,(mul_smul _ _ _).symm⟩

lemma Along.symm (h : Along e v) (hv : v ≠ 0) : Along v e := by
  obtain ⟨r,rfl⟩ := h
  have hr : r ≠ 0 := by intro h; simp [h] at hv
  exact ⟨r⁻¹,by rw [smul_smul,inv_mul_cancel₀ hr,one_smul]⟩

lemma Along.map (h : Along e v) (A : O) : Along (A e) (A v) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r,map_smul _ _ _⟩

lemma Along.eq_sign (h : Along e v) (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    v = e ∨ v = -e := by
  obtain ⟨r,rfl⟩ := h
  rw [norm_smul,Real.norm_eq_abs,he,mul_one,abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hv
  rcases hv with h|h <;> simp [h]

lemma hor_perp (he : ‖e‖ = 1) (v : E) : ⟪e,hor e v⟫ = 0 := by
  simp [hor,inner_sub_right,real_inner_smul_right,he]

lemma hor_ne (h : ¬ Along e v) : hor e v ≠ 0 := fun hh => h ⟨_,sub_eq_zero.mp hh⟩

lemma fix_along (hs : sign A = 1) (ha : A ≠ 1) (he : ‖e‖ = 1) (h : A e = e)
    (k : A v = v) : Along e v := by
  by_contra hn
  obtain ⟨c,F⟩ := frame_of he (uv_norm (hor_ne hn))
    (by rw [unitV,real_inner_smul_right,hor_perp he,mul_zero])
  apply ha
  apply F.Oeq (by rw [hs,h,one_smul]) (by simp) (by simpa)
  simp only [unitV,hor,map_smul,map_sub,k,h,one_app]

lemma fix_two (he : v ≠ 0) (hw : ¬ Along v w) (hs : sign A = sign B)
    (hv : A v = B v) (h : A w = B w) : A = B := by
  have h₁ : sign (B⁻¹*A) = 1 := by rw [map_mul,sign_inv,hs,←sq,sign_sq]
  have h₂ : (B⁻¹*A) (unitV v) = unitV v := by simp [unitV,hv]
  have h₃ : (B⁻¹*A) w = w := by simp [h]
  by_contra hn
  apply hw
  apply (show Along v (unitV v) from along_scalar _ _).trans
  exact fix_along h₁ (fun e => hn ((inv_mul_eq_one.mp e).symm)) (uv_norm he) h₂ h₃

def Wide (X : Set E) (x : E) (t : ℝ) : Prop :=
  ∃ v ∈ vec X x t, v ≠ 0 ∧ ∃ w ∈ vec X x t, ¬ Along v w

lemma Match.vec (h : Match X x y t A) (hv : v ∈ Crystal.vec X x t) :
    A v ∈ Crystal.vec X y t := ⟨(h _ hv.2).mp hv.1, by simpa using hv.2⟩

lemma Wide.mono (h : Wide X x t) (ht : t ≤ d) : Wide X x d := by
  obtain ⟨v,hv,hne,w,hw,hn⟩ := h
  exact ⟨v,⟨hv.1,hv.2.trans ht⟩,hne,w,⟨hw.1,hw.2.trans ht⟩,hn⟩

lemma Wide.map (h : Wide X x t) (k : Match X x y t A) : Wide X y t := by
  obtain ⟨v,hv,hne,w,hw,hn⟩ := h
  exact ⟨_,k.vec hv,by simpa,_,k.vec hw,fun e => hn (by simpa using e.map A.symm)⟩

lemma System.finiteG (P : System X) (h : Wide X x t) : Finite (G X x t) := by
  obtain ⟨v,hv,hne,w,hw,hn⟩ := h
  have : Finite (Crystal.vec X x t) := (P.fv x t).to_subtype
  let f : G X x t → vec X x t × vec X x t × Bool := fun A =>
    (⟨A.val v, (mem_G.mp A.property).vec hv⟩,⟨A.val w,(mem_G.mp A.property).vec hw⟩,
      decide (sign A.val = 1))
  apply Finite.of_injective f
  intro A B he
  simp only [f,Prod.mk.injEq,Subtype.mk.injEq,decide_eq_decide] at he
  apply Subtype.ext
  apply fix_two hne hn _ he.1 he.2.1
  by_cases hh : sign A.val = 1
  · exact hh.trans (he.2.2.mp hh).symm
  · exact ((sign_cases A.val).resolve_left hh).trans
      ((sign_cases B.val).resolve_left (mt he.2.2.mpr hh)).symm

lemma System.wide2 (P : System X) (x : E) : Wide X x 2 := by
  obtain ⟨v,hv,hne,_⟩ := P.cap x (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨u,hu,hu',_⟩ := perp v v
  obtain ⟨w,hw,hw0,he⟩ := P.cap x u hu
  refine ⟨v,hv,hne,w,hw,?_⟩
  rintro ⟨r,hr⟩
  have hh : ⟪u,w⟫ = 0 := by rw [hr,real_inner_smul_right,hu',mul_zero]
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw0)]

lemma surround_wide (h : Surround X x s) (hs : 0 < s) : Wide X x s := by
  obtain ⟨v,hv,_⟩ := h (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨u,hu,hu',_⟩ := perp v v
  obtain ⟨w,hw,he⟩ := h u hu
  refine ⟨s • v,⟨hv.2,(shell_norm hs hv).le⟩,norm_pos_iff.mp ((shell_norm hs hv).trans_gt hs),
    s • w,⟨hw.2,(shell_norm hs hw).le⟩,?_⟩
  rintro ⟨r,hr⟩
  rw [smul_comm r s] at hr
  have : w = r • v := smul_right_injective E hs.ne' hr
  rw [this,real_inner_smul_right,hu',mul_zero] at he
  norm_num at he

def AxisLine (H : Subgroup O) (e : E) : Prop :=
  ∀ A ∈ H, A e = e ∨ A e = -e

def Irred (H : Subgroup O) := ¬ ∃ e, ‖e‖ = 1 ∧ AxisLine H e

def Special (H : Subgroup O) := ∀ A ∈ H, sign A = 1

lemma proper_special (H : Subgroup O) : Special (H.map proper) := by
  rintro A ⟨B,_,rfl⟩
  exact proper_sign B

lemma Irred.proj (hi : Irred H) : Irred (H.map proper) := by
  rintro ⟨e,he,h⟩
  apply hi
  refine ⟨e,he, fun A ha => ?_⟩
  have q := h _ (Subgroup.mem_map_of_mem proper ha)
  rcases proper_or A with h|h
  · rwa [h] at q
  · simpa [h,neg_eq_iff_eq_neg,or_comm] using q

lemma proper_ker : proper A = 1 ↔ A = 1 ∨ A = minus := by
  constructor
  · intro h
    rcases proper_or A with k|k
    · exact Or.inl (k.symm.trans h)
    right
    have hh := congrArg (minus * ·) (k.symm.trans h)
    rwa [←mul_assoc,minus_sq,one_mul,mul_one] at hh
  · rintro (rfl|rfl)
    · exact map_one _
    · change (if sign minus = 1 then minus else minus * minus) = 1
      norm_num

lemma proper_finite (H : Subgroup O) (hf : Finite H) : Finite (H.map proper) := by
  exact ((Set.toFinite (H : Set O)).image proper).to_subtype

lemma card_proper₁ (h : minus ∉ H) : Nat.card (H.map proper) = Nat.card H := by
  change (proper '' (H : Set O)).ncard = (H : Set O).ncard
  apply Set.InjOn.ncard_image
  intro A ha B hb he
  have hp : proper (A⁻¹ * B) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  rcases proper_ker.mp hp with k|k
  · exact inv_mul_eq_one.mp k
  · exact (h (k ▸ H.mul_mem (H.inv_mem ha) hb)).elim

lemma proper_sub (h : minus ∈ H) : H.map proper ≤ H := by
  rintro A ⟨B,hb,rfl⟩
  rcases proper_or B with k|k
  · rwa [k]
  · rw [k]
    exact H.mul_mem h hb

lemma card_proper₂ (h : minus ∈ H) : Nat.card H = Nat.card (H.map proper) * 2 := by
  let K := H.map proper
  have hh : K ≤ H := proper_sub h
  let f : K × Bool → H := fun p => if p.2 then
    ⟨minus * p.1.val,H.mul_mem h (hh p.1.property)⟩ else ⟨p.1.val,hh p.1.property⟩
  have hs (A : K) : sign A.val = 1 := proper_special H _ A.property
  have hn (A B : K) : minus * A.val ≠ B.val := by
    intro he
    have := congrArg sign he
    norm_num [hs] at this
  have eq : Nat.card (K × Bool) = Nat.card H := by
    apply Nat.card_eq_of_bijective f
    constructor
    · rintro ⟨A,u⟩ ⟨B,v⟩
      cases u <;> cases v <;> simp [f,hn,Ne.symm (hn B A)]
    · rintro ⟨A,ha⟩
      let B : K := ⟨proper A,Subgroup.mem_map_of_mem _ ha⟩
      rcases proper_or A with k|k
      · exact ⟨(B,false),Subtype.ext (by simpa [f,B])⟩
      · exact ⟨(B,true),Subtype.ext (by simp [f,B,k,←mul_assoc])⟩
  simpa [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),K] using eq.symm

end Crystal
end

/-! ## 7. Counting the fixed poles of all nonidentity rotations -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

open MulAction

scoped instance actionO : MulAction O E where
  smul A x := A x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] lemma action_app (A : H) (v : E) : A • v = A.val v := rfl

lemma orb_mem : w ∈ orbit H v ↔ ∃ A ∈ H, A v = w := by
  rw [mem_orbit_iff]
  exact ⟨fun ⟨A,h⟩ => ⟨_,A.property,h⟩, fun ⟨A,h,e⟩ => ⟨⟨A,h⟩,e⟩⟩

lemma orb_fin (H : Subgroup O) [Finite H] (v : E) : (orbit H v).Finite :=
  Set.finite_range (fun g : H => g • v)

lemma orb_size (H : Subgroup O) [Finite H] (v : E) :
    (orbit H v).ncard * Nat.card (stabilizer H v) = Nat.card H := by
  classical
  let _ := Fintype.ofFinite H
  let _ := (orb_fin H v).fintype
  let _ := Fintype.ofFinite (stabilizer H v)
  change Nat.card (orbit H v) * Nat.card (stabilizer H v) = Nat.card H
  simp only [Nat.card_eq_fintype_card]
  exact card_orbit_mul_card_stabilizer_eq_card_group H v

lemma orb_dvd (H : Subgroup O) [Finite H] (v : E) : (orbit H v).ncard ∣ Nat.card H :=
  ⟨_,(orb_size H v).symm⟩

lemma orb_norm (h : w ∈ orbit H v) : ‖w‖ = ‖v‖ := by
  obtain ⟨A,_,rfl⟩ := orb_mem.mp h
  exact A.norm_map _

lemma orb_move (ha : A ∈ H) (h : w ∈ orbit H v) : A w ∈ orbit H v := by
  obtain ⟨B,hb,rfl⟩ := orb_mem.mp h
  exact orb_mem.mpr ⟨_,H.mul_mem ha hb,rfl⟩

lemma orb_ge (hi : Irred H) [Finite H] (hv : ‖v‖ = 1) : 3 ≤ (orbit H v).ncard := by
  have hx := mem_orbit_self (M := H) v
  have hp : 0 < (orbit H v).ncard := (Set.ncard_pos (orb_fin H v)).mpr ⟨_,hx⟩
  by_contra! h
  apply hi
  have hor : (orbit H v).ncard = 1 ∨ (orbit H v).ncard = 2 := by omega
  rcases hor with h|h
  · obtain ⟨a,ha⟩ := Set.ncard_eq_one.mp h
    refine ⟨v,hv, fun A hA => Or.inl ?_⟩
    have hm := orb_move hA hx
    rw [ha,mem_singleton_iff] at hx hm
    exact hm.trans hx.symm
  · obtain ⟨a,c,hne,he⟩ := Set.ncard_eq_two.mp h
    refine ⟨unitV (a-c),uv_norm (sub_ne_zero.mpr hne),fun A hA => ?_⟩
    have h₁ := orb_move hA (show a ∈ orbit H v by simp [he])
    have h₂ := orb_move hA (show c ∈ orbit H v by simp [he])
    have hn := A.injective.ne hne
    simp only [he,mem_insert_iff,mem_singleton_iff] at h₁ h₂
    rcases h₁ with hg|hg <;> rcases h₂ with hh|hh
    · exact (hn (hg.trans hh.symm)).elim
    · left; simp [unitV,hg,hh]
    · right; rw [unitV,map_smul,map_sub,hg,hh,←neg_sub a c,smul_neg]
    · exact (hn (hg.trans hh.symm)).elim

def poles (H : Subgroup O) : Set E :=
  {v | ‖v‖ = 1 ∧ ∃ A ∈ H, A ≠ 1 ∧ A v = v}

lemma two_poles (hs : Special H) (ha : A ∈ H) (hn : A ≠ 1) :
    ∃ e : E, e ≠ -e ∧ {v ∈ poles H | A v = v} = {e,-e} := by
  obtain ⟨e,he,h⟩ := axis (hs A ha)
  have he0 : e ≠ -e := by
    intro k
    have hh := congrArg (fun v => ⟪e,v⟫) k
    norm_num [he] at hh
  refine ⟨e,he0,Set.ext fun v => ⟨?_,?_⟩⟩
  · rintro ⟨hv,hv'⟩
    exact (fix_along (hs _ ha) hn he h hv').eq_sign he hv.1
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl)
    · exact ⟨⟨he,A,ha,hn,h⟩,h⟩
    · have he' : A (-e) = -e := by simp [h]
      exact ⟨⟨by simpa,A,ha,hn,he'⟩,he'⟩

lemma poles_fin (hs : Special H) [Finite H] : (poles H).Finite := by
  let s := (H : Set O) \ {1}
  have hf : s.Finite := (Set.toFinite (H : Set O)).sdiff
  have hp (A : O) (ha : A ∈ s) : {v ∈ poles H | A v = v}.Finite := by
    obtain ⟨e,_,h⟩ := two_poles hs ha.1 ha.2
    rw [h]
    exact Set.toFinite _
  apply (hf.biUnion hp).subset
  rintro x ⟨hx,A,ha,hn,he⟩
  exact mem_iUnion₂.mpr ⟨A,⟨ha,hn⟩,⟨hx,A,ha,hn,he⟩,he⟩

def Stable (H : Subgroup O) (s : Set E) := ∀ A ∈ H, ∀ v ∈ s, A v ∈ s

lemma poles_stable (H : Subgroup O) : Stable H (poles H) := by
  rintro A ha v ⟨hv,B,hb,hn,he⟩
  refine ⟨by simpa, A*B*A⁻¹, H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha),?_,by simp [he]⟩
  intro he'
  apply hn
  have := congrArg (fun g : O => A⁻¹ * g * A) he'
  simpa [mul_assoc] using this

lemma Stable.orb {S : Set E} (h : Stable H S) (hv : v ∈ S) : orbit H v ⊆ S := by
  intro u hu
  obtain ⟨A,ha,rfl⟩ := orb_mem.mp hu
  exact h A ha v hv

lemma Stable.diff {S : Set E} (h : Stable H S) (v : E) : Stable H (S \ orbit H v) := by
  rintro A ha u ⟨hu,hn⟩
  exact ⟨h A ha u hu, fun k => hn (by simpa using orb_move (H.inv_mem ha) k)⟩

lemma pole_stab (hv : v ∈ poles H) [Finite H] :
    2 ≤ Nat.card (stabilizer H v) := by
  obtain ⟨_,A,ha,hn,he⟩ := hv
  have hm : (⟨A,ha⟩ : H) ∈ stabilizer H v := by rwa [mem_stabilizer_iff,action_app]
  have hne : (⟨A,ha⟩ : H) ≠ 1 := fun e => hn (congrArg Subtype.val e)
  exact (Set.ncard_pair hne).symm.le.trans (Set.ncard_le_ncard
    (show ({⟨A,ha⟩,1} : Set H) ⊆ stabilizer H v by
      intro B hb
      rcases Set.mem_insert_iff.mp hb with h|h
      · rwa [h]
      · rw [Set.mem_singleton_iff.mp h]; exact (stabilizer H v).one_mem))

lemma pole_orb (hv : v ∈ poles H) [Finite H] :
    2 * (orbit H v).ncard ≤ Nat.card H := by
  rw [←orb_size H v,mul_comm 2]
  exact Nat.mul_le_mul_left _ (pole_stab hv)

def mass (H : Subgroup O) (S : Finset E) : ℕ := ∑ v ∈ S, (Nat.card (stabilizer H v) - 1)

lemma mass_total (hs : Special H) [Finite H] (T : Finset E) (ht : (T : Set E) = poles H) :
    mass H T = (Nat.card H - 1)*2 := by
  classical
  let _ := Fintype.ofFinite H
  let U := (Finset.univ : Finset H).erase 1
  let m (v : E) (A : H) : ℕ := if A.val v = v then 1 else 0
  have row (v : E) : (∑ A ∈ U, m v A) = Nat.card (stabilizer H v) - 1 := by
    let F : Finset H := Finset.univ.filter fun A => A.val v = v
    have hf : (F : Set H) = (stabilizer H v : Set H) := by
      ext A
      simp [F,mem_stabilizer_iff]
    have hn : F.card = Nat.card (stabilizer H v) := by
      rw [←Set.ncard_coe_finset F,hf]
      rfl
    have he : U.filter (fun A => A.val v = v) = F.erase 1 := by
      ext A
      simp [U,F]
    simp only [m,←Finset.sum_filter, Finset.sum_const,smul_eq_mul,mul_one,he,←hn]
    exact Finset.card_erase_of_mem (by simp [F])
  have col (A : H) (ha : A ∈ U) : (∑ v ∈ T, m v A) = 2 := by
    have hne : A.val ≠ 1 := fun e => (Finset.mem_erase.mp ha).1 (Subtype.ext e)
    obtain ⟨e,he,eq⟩ := two_poles hs A.property hne
    simp only [m,←Finset.sum_filter, Finset.sum_const,smul_eq_mul,mul_one]
    rw [← Set.ncard_coe_finset,Finset.coe_filter]
    change {x ∈ (T : Set E) | A.val x = x}.ncard = 2
    rw [ht,eq,Set.ncard_pair he]
  have hu : U.card = Nat.card H - 1 := by simp [U,Nat.card_eq_fintype_card]
  unfold mass
  simp_rw [←row]
  rw [Finset.sum_comm,Finset.sum_congr rfl col,Finset.sum_const,smul_eq_mul,hu]

lemma mass_orb (H : Subgroup O) [Finite H] (v : E) (T : Finset E)
    (ht : (T : Set E) = orbit H v) : mass H T + T.card = Nat.card H := by
  classical
  have he (w : E) (hw : w ∈ T) : Nat.card (stabilizer H w) = Nat.card (stabilizer H v) := by
    have ho : orbit H w = orbit H v := orbit_eq_iff.mpr (by rwa [←ht])
    have he := orb_size H w
    rw [ho] at he
    apply Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (orb_fin H v)).mpr ⟨_,mem_orbit_self v⟩)
    exact he.trans (orb_size H v).symm
  have hk : T.card = (orbit H v).ncard := by rw [←ht,Set.ncard_coe_finset]
  unfold mass
  rw [Finset.sum_congr rfl (fun w hw => congrArg (· - 1) (he w hw)),Finset.sum_const,
    smul_eq_mul,hk,←Nat.mul_succ]
  have hp : 0 < Nat.card (stabilizer H v) := Nat.card_pos
  rw [show (Nat.card (stabilizer H v) - 1).succ = Nat.card (stabilizer H v) by omega, orb_size]

structure Part (H : Subgroup O) (T : Finset E) : Prop where
  stable : Stable H T
  sub : (T : Set E) ⊆ poles H

def Slice (N r : ℕ) := 3 ≤ r ∧ 2*r ≤ N ∧ r ∣ N

lemma take_orbit (hi : Irred H) [Finite H] {T : Finset E} (h : Part H T) (hp : 0 < mass H T) :
    ∃ r : ℕ, Slice (Nat.card H) r ∧ ∃ U : Finset E, Part H U ∧
      mass H T + r = Nat.card H + mass H U := by
  classical
  have hn : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => by simp [he,mass] at hp)
  obtain ⟨v,hv⟩ := hn
  let V := (orb_fin H v).toFinset
  have hV : (V : Set E) = orbit H v := Set.Finite.coe_toFinset _
  have cv : V.card = (orbit H v).ncard := by rw [←hV,Set.ncard_coe_finset]
  have hv' := h.sub hv
  have hvsub : V ⊆ T := by
    rw [←Finset.coe_subset,hV]
    exact h.stable.orb hv
  refine ⟨V.card,?_,T \ V,?_,?_⟩
  · rw [cv]
    exact ⟨orb_ge hi hv'.1,pole_orb hv',orb_dvd H v⟩
  · constructor
    · rw [Finset.coe_sdiff,hV]
      exact h.stable.diff _
    · exact fun _ hw => h.sub (Finset.mem_sdiff.mp hw).1
  · have he : mass H (T \ V) + mass H V = mass H T :=
      Finset.sum_sdiff hvsub
    have := mass_orb H v V hV
    omega

lemma part_small (hi : Irred H) [Finite H] {T : Finset E} (h : Part H T)
    (hp : 2 * mass H T < Nat.card H) : mass H T = 0 := by
  by_contra! hn
  obtain ⟨r,⟨_,hr,_⟩,_,_,he⟩ := take_orbit hi h (Nat.pos_of_ne_zero hn)
  omega

lemma slice_cases {N r : ℕ} (h : Slice N r) :
    2*r = N ∨ 3*r = N ∨ 4*r ≤ N := by
  obtain ⟨hr,h2,k,rfl⟩ := h
  by_cases he : k ≤ 3
  · interval_cases k <;> omega
  · exact .inr (.inr (by nlinarith))

lemma slice_last {N r : ℕ} (h : Slice N r) (he : 6*r = N+12) (hs : 3*r ≤ N) :
    N = 12 ∨ N = 24 ∨ N = 60 := by
  obtain ⟨hr,h₂,hd⟩ := h
  have h₃ : r ∣ 12 := by
    have := Nat.dvd_sub (show r ∣ 6*r from dvd_mul_left r 6) hd
    rwa [he, Nat.add_sub_cancel_left] at this
  have hu := Nat.le_of_dvd (by decide) h₃
  interval_cases r <;> norm_num at h₃ <;> omega

lemma slice_two {N r s : ℕ} (h : Slice N r) (k : Slice N s)
    (he : 2*r + 2*s = N+4) : N = 12 ∨ N = 24 ∨ N = 60 := by
  have hr := h.1
  have ht := k.1
  rcases slice_cases h with e|e|e
  · have := k.1; omega
  · exact slice_last k (by omega) (by have := k.1; omega)
  · rcases slice_cases k with f|f|f
    · have := h.1; omega
    · exact slice_last h (by omega) (by have := h.1; omega)
    · omega

lemma slice_three {N r s t : ℕ} (h : Slice N r) (k : Slice N s)
    (l : Slice N t) (he : r+s+t = N+2) : N = 12 ∨ N = 24 ∨ N = 60 := by
  have aux {q : ℕ} (ha : Slice N q) : 2*q = N ∨ 3*q ≤ N := by
    rcases slice_cases ha with e|e|e <;> omega
  rcases aux h with e|e
  · exact slice_two k l (by omega)
  rcases aux k with f|f
  · exact slice_two h l (by omega)
  rcases aux l with g|g
  · exact slice_two h k (by omega)
  omega

lemma special_card (hi : Irred H) (hs : Special H) [Finite H] :
    Nat.card H = 12 ∨ Nat.card H = 24 ∨ Nat.card H = 60 := by
  have hn : 3 ≤ Nat.card H := by
    let u : E := EuclideanSpace.single 0 1
    exact (orb_ge hi (v := u) (by simp [u])).trans (Nat.le_of_dvd Nat.card_pos (orb_dvd H u))
  have he := (poles_fin hs).coe_toFinset
  have ht : Part H (poles_fin hs).toFinset := ⟨by rw [he]; exact poles_stable H, he.subset⟩
  have hm := mass_total hs _ he
  obtain ⟨r,hr,U,hU,h₁⟩ := take_orbit hi ht (by omega)
  have hr' := hr.1
  obtain ⟨s,hs',V,hV,h₂⟩ := take_orbit hi hU (by omega)
  have hs'' := hs'.1
  obtain ⟨t,ht',W,hW,h₃⟩ := take_orbit hi hV (by omega)
  have h₄ := part_small hi hW (by
    have := hr.2.1;have := hs'.2.1; have := ht'.2.1
    omega)
  exact slice_three hr hs' ht' (by omega)

lemma Irred.card_cases (hi : Irred H) [Finite H] :
    Nat.card (H.map proper) = 12 ∨ Nat.card (H.map proper) = 24 ∨ Nat.card (H.map proper) = 60 := by
  have := proper_finite H inferInstance
  exact special_card hi.proj (proper_special H)

end Crystal
end

/-! ## 8. The first two moments of an irreducible orbit -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

lemma unit_ne (h : ‖v‖ = 1) : v ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)

lemma Irred.move (h : Irred H) (he : ‖e‖ = 1) : ∃ A ∈ H, ¬ Along e (A e) := by
  by_contra! he'
  exact h ⟨e,he,fun A ha => (he' A ha).eq_sign he (by simpa)⟩

lemma Irred.fixed (h : Irred H) (hv : ∀ A ∈ H, A v = v) : v = 0 := by
  by_contra! hn
  obtain ⟨A,ha,hA⟩ := h.move (uv_norm hn)
  apply hA
  rw [unitV,map_smul,hv A ha]
  exact along_self _

lemma Frame.normal (F : Frame e a c) (h : ⟪e,v⟫ = 0) (k : ⟪a,v⟫ = 0) : Along c v := by
  refine ⟨⟪c,v⟫,?_⟩
  simpa [h,k] using (F.expand v).symm

lemma exists_normal (he : ‖e‖ = 1) (h : ¬Along e a) :
    ∃ c : E, ‖c‖ = 1 ∧ ∀ v : E, ⟪e,v⟫ = 0 → ⟪a,v⟫ = 0 → Along c v := by
  obtain ⟨c,F⟩ := frame_of he (uv_norm (hor_ne h)) (by
    rw [unitV,real_inner_smul_right,hor_perp he,mul_zero])
  refine ⟨c,F.hc, fun v hv hv' => F.normal hv ?_⟩
  simp [unitV,hor,real_inner_smul_left,inner_sub_left,hv,hv']

lemma Irred.scalar (hi : Irred H) (T : E → E)
    (ht : ∀ u v, ⟪u,T v⟫ = ⟪T u,v⟫)
    (hc : ∀ A ∈ H, ∀ v, T (A v) = A (T v)) : ∃ r : ℝ, ∀ v, T v = r • v := by
  have hn (v : E) : T (-v) = -T v := by
    apply ext_inner_left ℝ
    intro u
    rw [ht,inner_neg_right,inner_neg_right,ht]
  obtain ⟨A,ha,hA⟩ := hi.proj.move (e := EuclideanSpace.single 0 1) (by simp)
  have ha1 : A ≠ 1 := by intro e; rw [e,one_app] at hA; exact hA (along_self _)
  have hsign := proper_special H _ ha
  obtain ⟨p,hp,hpa⟩ := axis hsign
  have hp' : A (T p) = T p := by
    have hm : T (A p) = A (T p) := by
      obtain ⟨B,hb,rfl⟩ := ha
      rcases proper_or B with h|h
      · rw [h,hc B hb]
      · simp [h,hn,hc B hb]
    exact hm.symm.trans (congrArg T hpa)
  obtain ⟨r,hr⟩ := fix_along hsign ha1 hp hpa hp'
  obtain ⟨B,hb,hB⟩ := hi.move hp
  have hr' : T (B p) = r • B p := by rw [hc B hb,hr,map_smul]
  obtain ⟨c,hc',h₀⟩ := exists_normal hp hB
  have hh (u : E) : Along c (T u - r • u) := by
    apply h₀ <;>
      rw [inner_sub_right,ht,real_inner_smul_right] <;>
      first | rw [hr,real_inner_smul_left,sub_self] | rw [hr',real_inner_smul_left,sub_self]
  refine ⟨r,fun u => ?_⟩
  by_contra h
  obtain ⟨D,hd,hD⟩ := hi.move hc'
  have h₁ := ((hh u).symm (sub_ne_zero.mpr h)).map D
  rw [map_sub,map_smul,←hc D hd] at h₁
  exact hD ((hh _).trans h₁)

variable {T : Finset E}

lemma Stable.sum_eq (h : Stable H T) (ha : A ∈ H) {M : Type} [AddCommMonoid M]
    (f : E → M) : (∑ v ∈ T, f (A v)) = ∑ v ∈ T, f v := by
  apply Finset.sum_bij (fun v _ => A v)
  · exact fun v hv => h A ha v hv
  · exact fun _ _ _ _ he => A.injective he
  · intro v hv
    exact ⟨A⁻¹ v,h A⁻¹ (H.inv_mem ha) v hv,by simp⟩
  · intros; rfl

def moment (T : Finset E) (u : E) : E := ∑ v ∈ T, ⟪v,u⟫ • v

lemma moment_self (T : Finset E) (u v : E) :
    ⟪u,moment T v⟫ = ⟪moment T u,v⟫ := by
  simp only [moment,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right]
  exact Finset.sum_congr rfl (fun x _ => by rw [real_inner_comm u x,mul_comm])

lemma moment_sq (T : Finset E) (u : E) :
    ⟪moment T u,u⟫ = ∑ v ∈ T, ⟪v,u⟫^2 := by
  simp only [moment,sum_inner,real_inner_smul_left,sq]

lemma Stable.moment_map (h : Stable H T) (ha : A ∈ H) (u : E) :
    moment T (A u) = A (moment T u) := by
  unfold moment
  rw [← h.sum_eq ha (fun v => ⟪v,A u⟫ • v)]
  simp only [A.inner_map_map,map_sum,map_smul]

lemma Irred.moment_eq (hi : Irred H) (h : Stable H T) (ht : ∀ v ∈ T, ‖v‖ = 1) :
    ∀ v, moment T v = (T.card / (3:ℝ)) • v := by
  obtain ⟨r,hr⟩ := hi.scalar _ (moment_self T) (fun _ ha u => h.moment_map ha u)
  have sqsum (u : E) (hu : ‖u‖ = 1) : (∑ v ∈ T, ⟪u,v⟫^2) = r := by
    simp_rw [real_inner_comm _ u]
    rw [← moment_sq,hr, real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    ring
  let e : E := EuclideanSpace.single 0 1
  obtain ⟨a,c,F⟩ := frame (e := e) (by simp [e])
  have hsum : (∑ v ∈ T, ((⟪e,v⟫^2 + ⟪a,v⟫^2) + ⟪c,v⟫^2)) = ∑ _v ∈ T, (1:ℝ) :=
    Finset.sum_congr rfl (fun v hv => by rw [← F.norm,ht v hv,one_pow])
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sqsum e F.he,sqsum a F.ha,
    sqsum c F.hc,Finset.sum_const, nsmul_eq_mul] at hsum
  have : r = (T.card:ℝ)/3 := by linarith
  rwa [← this]

lemma Stable.shell (hs : Space X s) (ht : s ≤ t) :
    Stable (G X x t) (Crystal.shell X x s) :=
  fun _ ha _ hv => (mem_G.mp ha).shell hs.pos ht hv

lemma System.surround (P : System X) (S : Space X s) (hx : x ∈ X) (ht : s ≤ t)
    (hi : Irred (G X x t)) : Surround X x s := by
  classical
  let T := (P.shell_finite S x).toFinset
  have ht' : (T : Set E) = shell X x s := Set.Finite.coe_toFinset _
  have hst : Stable (G X x t) T := ht'.symm ▸ (Stable.shell S ht (x := x))
  have hunit (v : E) (hv : v ∈ T) : ‖v‖ = 1 := ((Set.ext_iff.mp ht' v).mp hv).1
  have hz : (∑ v ∈ T, v) = 0 := hi.fixed fun A ha => by
    rw [map_sum]; exact hst.sum_eq ha id
  intro u hu
  have he : (∑ v ∈ T, ⟪u,v⟫) = 0 := by rw [← inner_sum,hz];simp
  have hm : (∑ v ∈ T, ⟪u,v⟫^2) = (T.card:ℝ)/3 := by
    simp_rw [real_inner_comm _ u]
    rw [←moment_sq,hi.moment_eq hst hunit, real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    ring
  by_contra! h
  have htne : T.Nonempty := by
    obtain ⟨v,hv⟩ := S.shell_ne hx
    exact ⟨v,(Set.ext_iff.mp ht' v).mpr hv⟩
  have hpos : 0 < ∑ v ∈ T, (1 + ⟪u,v⟫) := by
    rw [Finset.sum_add_distrib,he,Finset.sum_const,nsmul_eq_mul]
    have hh := Finset.card_pos.mpr htne
    positivity
  have le (v : E) (hv : v ∈ T) : 0 ≤ 1 + ⟪u,v⟫ := by
    have := real_inner_le_norm (-u) v
    rw [inner_neg_left,norm_neg,hu,hunit v hv] at this
    linarith
  have hvp : ∃ v ∈ T, 0 < 1 + ⟪u,v⟫ := by
    by_contra! hn
    exact hpos.not_ge (Finset.sum_nonpos hn)
  obtain ⟨v,hv,hv'⟩ := hvp
  have hlt : 0 < ∑ w ∈ T, ((1 + ⟪u,w⟫) * (1 - 3*⟪u,w⟫)) :=
    Finset.sum_pos' (fun w hw => mul_nonneg (le w hw) (sub_nonneg.mpr
      (h w ((Set.ext_iff.mp ht' w).mp hw)).le)) ⟨v,hv,mul_pos hv' (sub_pos.mpr
        (h v ((Set.ext_iff.mp ht' v).mp hv)))⟩
  simp_rw [show ∀ x : ℝ, (1+x)*(1-3*x) = 1 - 2*x - 3*x^2 from fun x => by ring,
    Finset.sum_sub_distrib,←Finset.mul_sum,he,hm,Finset.sum_const,nsmul_eq_mul] at hlt
  linarith

end Crystal
end

/-! ## 9. Circle packing bounds from nonnegative Fourier sums -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

open scoped ComplexConjugate

def phase (a c v : E) : ℂ := ⟨⟪a,v⟫,⟪c,v⟫⟩

lemma circle_moment {ι : Type} [Fintype ι] (z : ι → ℂ) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, (((z i * conj (z j)) ^ n : ℂ).re) := by
  simp_rw [mul_pow, ←map_pow, ←Complex.re_sum, ←Finset.mul_sum,← map_sum,← Finset.sum_mul]
  rw [Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma circle_pair (F : Frame e a c) (hv : ‖v‖ = 1) (he : ⟪e,v⟫ = 0) :
    Complex.normSq (phase a c v) = 1 := by
  have := F.norm v
  rw [hv,he] at this
  rw [Complex.normSq_apply]
  simp only [phase]
  nlinarith

lemma phase_re (F : Frame e a c) (he : ⟪e,v⟫ = 0) (w : E) :
    (phase a c v * conj (phase a c w)).re = ⟪v,w⟫ := by
  rw [F.dot v w,he]
  simp [phase]

def kernel (t : ℝ) : ℝ := (t+1)*(2*t+1)^2*(2*t-1)
def kernel' (t : ℝ) : ℝ := 2*(5*t+4)^2*(10*t-3)

lemma kernel_eval (z : ℂ) (h : Complex.normSq z = 1) :
    kernel z.re = 3 + 6*(z^1).re + 5*(z^2).re + 3*(z^3).re + (z^4).re ∧
    kernel' z.re = 229+455*(z^1).re+325*(z^2).re+125*(z^3).re := by
  rw [Complex.normSq_apply] at h
  simp only [kernel,kernel',pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
  have hs : z.im^2 = 1 - z.re^2 := by nlinarith
  constructor
  · ring_nf
    simp only [show z.im^4=(1-z.re^2)^2 by rw [show 4=2*2 by decide,pow_mul,hs],hs]
    ring
  · linear_combination (375*z.re+325)*hs

variable {ι : Type} [Fintype ι]

lemma circle_bounds (he : ‖e‖ = 1) (v : ι → E)
    (hv : ∀ i, ‖v i‖ = 1) (hp : ∀ i, ⟪e,v i⟫ = 0) :
    3 * (Fintype.card ι:ℝ)^2 ≤ ∑ i, ∑ j, kernel ⟪v i,v j⟫ ∧
    229 * (Fintype.card ι:ℝ)^2 ≤ ∑ i, ∑ j, kernel' ⟪v i,v j⟫ ∧
    0 ≤ ∑ i, ∑ j, ⟪v i,v j⟫ := by
  obtain ⟨a,c,F⟩ := frame he
  let z (i : ι) := phase a c (v i)
  let m (n : ℕ) (i j : ι) := ((z i * conj (z j)) ^ n : ℂ).re
  have h (n : ℕ) : 0 ≤ ∑ i, ∑ j, m n i j := circle_moment z n
  have hn (i j : ι) : Complex.normSq (z i * conj (z j)) = 1 := by
    rw [map_mul,Complex.normSq_conj,circle_pair F (hv i) (hp i),circle_pair F (hv j) (hp j)]
    norm_num
  have hf (i j : ι) : kernel ⟪v i,v j⟫ =
      3+6*m 1 i j+5*m 2 i j+3*m 3 i j + m 4 i j := by
    rw [←phase_re F (hp i)]
    exact (kernel_eval _ (hn i j)).1
  have hg (i j : ι) : kernel' ⟪v i,v j⟫ =
      229+455*m 1 i j+325*m 2 i j+125*m 3 i j := by
    rw [←phase_re F (hp i)]
    exact (kernel_eval _ (hn i j)).2
  refine ⟨?_,?_,?_⟩
  · simp_rw [hf,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith [h 1,h 2,h 3,h 4]
  · simp_rw [hg,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith [h 1,h 2,h 3]
  · simpa only [m,z,pow_one,phase_re F (hp _)] using h 1

lemma diag_bound (f : ι → ι → ℝ) (a d : ℝ) (hd : ∀ i, f i i ≤ a)
    (ho : ∀ i j, i ≠ j → f i j ≤ d) :
    (∑ i, ∑ j, f i j) ≤ Fintype.card ι * ((a-d)+Fintype.card ι*d) ∧
    ((Fintype.card ι:ℝ) * ((a-d)+Fintype.card ι*d) ≤ ∑ i, ∑ j, f i j →
      ∀ i j, i ≠ j → f i j = d) := by
  classical
  let g (i j : ι) := (if i = j then a-d else 0) + d
  have he (i j : ι) : f i j ≤ g i j := by
    by_cases h : i = j
    · subst j; simpa [g] using hd i
    · simpa [g,h] using ho i j h
  have ht : (∑ i, ∑ j, g i j) = Fintype.card ι * ((a-d)+Fintype.card ι*d) := by
    simp [g,Finset.sum_add_distrib,Finset.sum_const]
    ring
  rw [← ht]
  have hrow (i : ι) : (∑ j, f i j) ≤ ∑ j, g i j := Finset.sum_le_sum fun j _ => he i j
  refine ⟨Finset.sum_le_sum fun i _ => hrow i,fun h i j hn => ?_⟩
  by_contra hnd
  apply h.not_gt
  apply Finset.sum_lt_sum (fun i _ => hrow i)
  refine ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun j _ => he i j)
    ⟨j,Finset.mem_univ _,?_⟩⟩
  simpa [g,hn] using lt_of_le_of_ne (ho i j hn) hnd

lemma circle_six (he : ‖e‖ = 1) (v : ι → E)
    (hv : ∀ i, ‖v i‖ = 1) (hp : ∀ i, ⟪e,v i⟫ = 0)
    (hl : ∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ 1/2) :
    Fintype.card ι ≤ 6 ∧ (6 ≤ Fintype.card ι → ∀ i j, i ≠ j →
      ⟪v i,v j⟫ = -1 ∨ ⟪v i,v j⟫ = -(1/2) ∨ ⟪v i,v j⟫ = 1/2) := by
  have hb := (circle_bounds he v hv hp).1
  have hdiag (i) : kernel ⟪v i,v i⟫ ≤ 18 := by norm_num [kernel,hv]
  have hoff (i j) (h : i ≠ j) : kernel ⟪v i,v j⟫ ≤ 0 := by
    have q := real_inner_le_norm (-(v i)) (v j)
    rw [inner_neg_left,norm_neg,hv,hv] at q
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (sq_nonneg _))
      (by linarith [hl i j h])
  obtain ⟨h,g⟩ := diag_bound (fun i j => kernel ⟪v i,v j⟫) _ _ hdiag hoff
  constructor
  · by_contra! hn
    have h' : (6:ℝ) < Fintype.card ι := by exact_mod_cast hn
    nlinarith
  · intro hn i j hij
    have h' : (6:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have h₀ := g (by nlinarith) i j hij
    simp only [kernel,mul_eq_zero,sq_eq_zero_iff] at h₀
    rcases h₀ with (h₁|h₁)|h₁
    · left;linarith
    · right;left;linarith
    · right;right;linarith

lemma circle_close (he : ‖e‖ = 1) (v : ι → E)
    (hv : ∀ i, ‖v i‖ = 1) (hp : ∀ i, ⟪e,v i⟫ = 0)
    (hn : 6 ≤ Fintype.card ι) : ∃ i j, i ≠ j ∧ 1/2 ≤ ⟪v i,v j⟫ := by
  by_contra! h
  have hh := (circle_six he v hv hp (fun i j hn => (h i j hn).le)).2 hn
  have h₁ := (circle_bounds he v hv hp).2.2
  have h₂ := (diag_bound (fun i j => ⟪v i,v j⟫) 1 (-(1/2))
    (fun i => by simp [hv]) (fun i j hn => by
      rcases hh i j hn with hj|hj|hj <;> linarith [h i j hn])).1
  have h' : (6:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  nlinarith

lemma circle_five (he : ‖e‖ = 1) (v : ι → E)
    (hv : ∀ i, ‖v i‖ = 1) (hp : ∀ i, ⟪e,v i⟫ = 0)
    (hn : 5 ≤ Fintype.card ι) : ∃ i j, i ≠ j ∧ 3/10 ≤ ⟪v i,v j⟫ := by
  by_contra! h
  have h₁ := (circle_bounds he v hv hp).2.1
  have h₂ := (diag_bound (fun i j => kernel' ⟪v i,v j⟫) 1134 0
    (fun i => by norm_num [kernel',hv]) (fun i j hn => by
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      · linarith [h i j hn])).1
  have h' : (5:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  nlinarith

end Crystal
end

/-! ## 10. Controlling a nearest shell that has no invariant axis -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

lemma hor_bin (he : ‖e‖ = 1) (v w : E) :
    ⟪hor e v,hor e w⟫ = ⟪v,w⟫ - ⟪e,v⟫*⟪e,w⟫ := by
  rw [hor,hor,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,real_inner_comm e v]
  ring

lemma hor_sq (he : ‖e‖ = 1) (v : E) :
    ‖hor e v‖^2 = ‖v‖^2 - ⟪e,v⟫^2 := by
  simpa only [real_inner_self_eq_norm_sq,sq] using hor_bin he v v

lemma hor_dot (he : ‖e‖ = 1) (v w : E) :
    ⟪v,w⟫ = ⟪e,v⟫*⟪e,w⟫ +
      ‖hor e v‖*‖hor e w‖*⟪unitV (hor e v), unitV (hor e w)⟫ := by
  have h := hor_bin he v w
  rw [mul_assoc, ←real_inner_smul_right _ _ ‖hor e w‖,uv_cancel,
    ←real_inner_smul_left _ _ ‖hor e v‖,uv_cancel,h]
  ring

lemma unit_hor (he : ‖e‖ = 1) (v : E) : ⟪e,unitV (hor e v)⟫ = 0 := by
  rw [unitV,real_inner_smul_right,hor_perp he,mul_zero]

lemma bilinear {x y : ℝ} (h : 0.2 ≤ x) (h' : x ≤ 0.633)
    (k : 0.2 ≤ y) (k' : y ≤ 0.633) :
    1/2 < x*y + (1.07-0.47*x)*(1.07-0.47*y)*(1/2) := by
  have u : 0 ≤ x-0.2 := by linarith
  have v : 0 ≤ y-0.2 := by linarith
  have w : 0 ≤ 0.633-x := by linarith
  have z : 0 ≤ 0.633-y := by linarith
  linarith only [mul_nonneg u v, mul_nonneg w z, mul_nonneg u z, mul_nonneg v w, u,v,w,z]

lemma band_info (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hu : ⟪e,v⟫^2 < 2/5)
    (hl : 0.2 ≤ ⟪e,v⟫) :
    ⟪e,v⟫ ≤ 0.633 ∧ 0.77 ≤ ‖hor e v‖ ∧ 1.07 - 0.47*⟪e,v⟫ ≤ ‖hor e v‖ := by
  have hh := hor_sq he v
  rw [hv] at hh
  have ha : ⟪e,v⟫ ≤ 0.633 := by nlinarith
  refine ⟨ha,by nlinarith [norm_nonneg (hor e v)],?_⟩
  have hq : (1.07 - 0.47*⟪e,v⟫)^2 ≤ ‖hor e v‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha)]
  nlinarith [norm_nonneg (hor e v)]

lemma band_dot (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : ⟪e,v⟫^2 < 2/5) (k : ⟪e,w⟫^2 < 2/5) (hd : ⟪v,w⟫ ≤ 1/2)
    (hl : 0.2 ≤ ⟪e,v⟫) (hl' : 0.2 ≤ ⟪e,w⟫) :
    ⟪unitV (hor e v),unitV (hor e w)⟫ < 1/2 ∧
    (0.6 ≤ ⟪e,v⟫ → 0.6 ≤ ⟪e,w⟫ → ⟪unitV (hor e v),unitV (hor e w)⟫ < 3/10) := by
  obtain ⟨u,hv₁,hv₂⟩ := band_info he hv h hl
  obtain ⟨t,hw₁,hw₂⟩ := band_info he hw k hl'
  rw [hor_dot he] at hd
  constructor
  · by_contra! hn
    apply (bilinear hl u hl' t).not_ge
    refine le_trans ?_ hd
    have ha : 0 ≤ 1.07 - 0.47*⟪e,v⟫ := by linarith
    have hb : 0 ≤ 1.07 - 0.47*⟪e,w⟫ := by linarith
    gcongr
  · intro ha hb
    by_contra! hn
    have h₀ : (0.6:ℝ)*0.6 + 0.77*0.77*(3/10) ≤ 1/2 := le_trans (by gcongr) hd
    norm_num at h₀

variable {T : Finset E}

lemma band_card (S : Space X s) (he : ‖e‖ = 1) (hv : ∀ v ∈ T, v ∈ shell X x s)
    (hu : ∀ v ∈ T, ⟪e,v⟫^2 < 2/5) (hl : ∀ v ∈ T, 0.2 ≤ ⟪e,v⟫) :
    T.card ≤ 5 ∧ ((∀ v ∈ T, 0.6 ≤ ⟪e,v⟫) → T.card ≤ 4) := by
  let f (v : T) := unitV (hor e v.val)
  have h₁ (v : T) : ‖f v‖ = 1 := by
    have hh := (band_info he (hv _ v.property).1 (hu _ v.property) (hl _ v.property)).2.1
    exact uv_norm (norm_pos_iff.mp (by linarith))
  have h₂ (v : T) : ⟪e,f v⟫ = 0 := unit_hor he _
  have h₃ (v w : T) (h : v ≠ w) := band_dot he (hv _ v.property).1 (hv _ w.property).1
    (hu _ v.property) (hu _ w.property)
    (S.shell_dot (hv _ v.property) (hv _ w.property) (fun q => h (Subtype.ext q)))
    (hl _ v.property) (hl _ w.property)
  constructor
  · by_contra! h
    obtain ⟨v,w,q,hd⟩ := circle_close he f h₁ h₂ (by rw [Fintype.card_coe]; omega)
    exact (h₃ v w q).1.not_ge hd
  · intro h₀
    by_contra! h
    obtain ⟨v,w,q,hd⟩ := circle_five he f h₁ h₂ (by rw [Fintype.card_coe]; omega)
    exact ((h₃ v w q).2 (h₀ _ v.property) (h₀ _ w.property)).not_ge hd

lemma band_sum (S : Space X s) (he : ‖e‖ = 1)
    (hv : ∀ v ∈ T, v ∈ shell X x s) (hu : ∀ v ∈ T, ⟪e,v⟫^2 < 2/5) :
    ∑ v ∈ T, ((if 0.2 ≤ ⟪e,v⟫ then (0.32:ℝ) else 0) +
              (if 0.6 ≤ ⟪e,v⟫ then (0.04:ℝ) else 0)) ≤ 1.76 := by
  have haux (r : ℝ) (hr : 0.2 ≤ r) :
      (T.filter fun v => r ≤ ⟪e,v⟫).card ≤ 5 ∧
      (0.6 ≤ r → (T.filter fun v => r ≤ ⟪e,v⟫).card ≤ 4) := by
    have h₀ := band_card (T := T.filter fun v => r ≤ ⟪e,v⟫) S he
      (fun v h => hv v (Finset.mem_filter.mp h).1) (fun v h => hu v (Finset.mem_filter.mp h).1)
      (fun v h => hr.trans (Finset.mem_filter.mp h).2)
    exact ⟨h₀.1,fun hh => h₀.2 (fun v h => hh.trans (Finset.mem_filter.mp h).2)⟩
  have h₁ : ((T.filter fun v => 0.2 ≤ ⟪e,v⟫).card:ℝ) ≤ 5 := by
    exact_mod_cast (haux _ le_rfl).1
  have h₂ : ((T.filter fun v => 0.6 ≤ ⟪e,v⟫).card:ℝ) ≤ 4 := by
    exact_mod_cast (haux _ (by norm_num : (0.2:ℝ) ≤ 0.6)).2 le_rfl
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
      Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith

lemma band_small (S : Space X s) (he : ‖e‖ = 1) (hv : ∀ v ∈ T, v ∈ shell X x s)
    (hu : ∀ v ∈ T, ⟪e,v⟫^2 < 2/5) (hm : ∀ v, moment T v = (T.card / (3:ℝ)) • v) :
    T.card < 12 := by
  by_contra! hn
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let B (u v : E) := (if 0.2 ≤ ⟪u,v⟫ then (0.32:ℝ) else 0) +
                     (if 0.6 ≤ ⟪u,v⟫ then (0.04:ℝ) else 0)
  have h₁ : ∑ v ∈ T, B e v ≤ 1.76 := band_sum S he hv hu
  have h₂ : ∑ v ∈ T, B (-e) v ≤ 1.76 := band_sum S (by simpa) hv (by
    intro v hv'
    simpa using hu v hv')
  have hpt (v : E) (h : v ∈ T) :
      ⟪e,v⟫^2 < 0.04 + B e v + B (-e) v := by
    have hk := hu v h
    simp only [B,inner_neg_left]
    split_ifs <;> first | linarith | nlinarith [sq_nonneg (⟪e,v⟫-0.2)]
  have hs := Finset.sum_lt_sum_of_nonempty hne hpt
  have hid : ∑ v ∈ T, ⟪e,v⟫^2 = T.card / (3:ℝ) := by
    simp_rw [real_inner_comm _ e]
    rw [←moment_sq,hm,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
    ring
  rw [hid,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  have hn' : (12:ℝ) ≤ T.card := by exact_mod_cast hn
  linarith

lemma System.extra (P : System X) (hx : x ∈ X) (h : minus ∈ G X x s) :
    ∃ w ∈ vec X x 2, s < ‖w‖ := by
  by_contra! hn
  apply P.no_minus hx
  rw [mem_G] at h ⊢
  intro v hv
  constructor
  · intro hk
    exact (h v (hn _ ⟨hk,hv⟩)).mp hk
  · intro hk
    have hh := hn (minus v) ⟨hk,by simpa⟩
    rw [nmap] at hh
    exact (h v hh).mpr hk

lemma Space.long_dot (S : Space X s) (hv : v ∈ shell X x s) (hw : x+w ∈ X)
    (hh : s < ‖w‖) : 2*s*⟪w,v⟫ ≤ ‖w‖^2 := by
  have hn : w ≠ s • v := fun h => hh.ne (by rw [h,shell_norm S.pos hv])
  have hp := pow_le_pow_left₀ S.pos.le (S.pair hw hv.2 hn) 2
  rw [norm_sub_sq_real,shell_norm S.pos hv,real_inner_smul_right] at hp
  linarith

lemma Space.proj_sq (S : Space X s) (hv : v ∈ shell X x s) (hw : x+w ∈ X)
    (hh : s < ‖w‖) (hw' : ‖w‖ ≤ 2) (hs : 1.59 < s) (h : minus ∈ G X x s) :
    ⟪unitV w,v⟫^2 < 2/5 := by
  have h₀ (v : E) (hv : v ∈ shell X x s) : ⟪unitV w,v⟫ < 0.63 := by
    have hm := S.long_dot hv hw hh
    rw [show ⟪w,v⟫ = ‖w‖ * ⟪unitV w,v⟫ by rw [← real_inner_smul_left,uv_cancel]] at hm
    have hr : 2*s*⟪unitV w,v⟫ ≤ ‖w‖ := by
      apply le_of_mul_le_mul_left _ (show 0 < ‖w‖ by linarith)
      linarith
    by_contra! hn
    nlinarith
  have hu := h₀ v hv
  have hv' := h₀ _ ((mem_G.mp h).shell S.pos le_rfl hv)
  rw [minus_app,inner_neg_right] at hv'
  nlinarith

open MulAction

lemma small_orbit (hi : Irred H) (hs : Special H) [Finite H]
    (hn : Nat.card H = 24 ∨ Nat.card H = 60) (hv : ‖v‖ = 1)
    (hu : (orbit H v).ncard < 12) : (orbit H v).ncard = 6 ∨ (orbit H v).ncard = 8 := by
  classical
  have hr := orb_ge hi hv
  have hvp : v ∈ poles H := by
    refine ⟨hv,?_⟩
    by_contra! h
    have he : stabilizer H v = ⊥ := by
      rw [eq_bot_iff]
      intro A ha
      rw [Subgroup.mem_bot]
      by_contra hh
      exact h _ A.property (fun e => hh (Subtype.ext e)) ha
    have hu' := orb_size H v
    rw [Subgroup.card_eq_one.mpr he,mul_one] at hu'
    omega
  let V := (orb_fin H v).toFinset
  let W := (poles_fin hs).toFinset
  have he : (W : Set E) = poles H := (poles_fin hs).coe_toFinset
  have he' : (V : Set E) = orbit H v := (orb_fin H v).coe_toFinset
  have hf : V ⊆ W := by
    rw [←Finset.coe_subset,he,he']
    exact (poles_stable H).orb hvp
  have hw : Part H (W \ V) := by
    constructor
    · rw [Finset.coe_sdiff,he,he']
      exact (poles_stable H).diff _
    · rw [Finset.coe_sdiff,he]
      exact sdiff_subset
  have hmass := mass_total hs W he
  have hm := mass_orb H v V he'
  rw [←Set.ncard_coe_finset V,he'] at hm
  have heq : mass H (W \ V) + mass H V = mass H W := Finset.sum_sdiff hf
  obtain ⟨s,hs',U,hU,h₁⟩ := take_orbit hi hw (by omega)
  obtain ⟨t,ht',Y,hY,h₂⟩ := take_orbit hi hU (by have := hs'.1; omega)
  have h₃ := part_small hi hY (by have := hs'.2.1; have := ht'.2.1; omega)
  have hd := orb_dvd H v
  have hlow : Nat.card H + 12 ≤ 6*(orbit H v).ncard := by
    rcases slice_cases hs' with h|h|h <;> rcases slice_cases ht' with k|k|k <;> omega
  have h24 : Nat.card H = 24 := by omega
  rw [h24] at hd
  have : 6 ≤ (orbit H v).ncard := by omega
  interval_cases (orbit H v).ncard <;> norm_num at hd <;> omega

lemma Stable.small_card (h : Stable H T) (hi : Irred H) (hs : Special H) [Finite H]
    (hn : Nat.card H = 24 ∨ Nat.card H = 60) (he : T.Nonempty)
    (hv : ∀ v ∈ T, ‖v‖ = 1) (hu : T.card < 12) : T.card = 6 ∨ T.card = 8 := by
  classical
  have hh {U : Finset E} (hU : U ⊆ T) (hu' : Stable H U) (v : E) (hv' : v ∈ U) :
      (orbit H v).ncard = 6 ∨ (orbit H v).ncard = 8 := by
    apply small_orbit hi hs hn (hv _ (hU hv'))
    apply lt_of_le_of_lt (Set.ncard_le_ncard (hu'.orb hv'))
    rw [Set.ncard_coe_finset]
    exact lt_of_le_of_lt (Finset.card_le_card hU) hu
  obtain ⟨v,hv'⟩ := he
  have h₀ := hh (Finset.Subset.refl T) h v hv'
  let V := (orb_fin H v).toFinset
  have hV : (V : Set E) = orbit H v := (orb_fin H v).coe_toFinset
  have heq : V.card = (orbit H v).ncard := by rw [←hV,Set.ncard_coe_finset]
  have hf : V ⊆ T := by rw [←Finset.coe_subset,hV]; exact h.orb hv'
  by_cases hne : (T \ V).Nonempty
  · obtain ⟨w,hw⟩ := hne
    have hst : Stable H (T \ V : Finset E) := by
      rw [Finset.coe_sdiff,hV]
      exact h.diff _
    have h₁ := hh Finset.sdiff_subset hst w hw
    have h₂ := Set.ncard_le_ncard (hst.orb hw)
    rw [Set.ncard_coe_finset,Finset.card_sdiff_of_subset hf] at h₂
    omega
  · have he' : T \ V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have := Finset.card_sdiff_of_subset hf
    have := Finset.card_le_card hf
    rw [he',Finset.card_empty] at *
    omega

structure SmallShell (X : Set E) (x : E) (s : ℝ) (T : Finset E) : Prop where
  eq : (T : Set E) = shell X x s
  neg : ∀ v ∈ T, -v ∈ T
  card : T.card = 6 ∨ T.card = 8
  mom : ∀ v, moment T v = (T.card / (3:ℝ)) • v

lemma fact_p {p : ℕ} (hp : Nat.Prime p) : factors p = 1 := by
  rw [factors,Nat.primeFactorsList_prime hp]; rfl

lemma fact_2 : factors 2 = 1 := fact_p (by decide)
lemma fact_3 : factors 3 = 1 := fact_p (by decide)
lemma fact_4 : factors 4 = 2 := by
  rw [show 4=2*2 from rfl,factors_mul (by decide) (by decide),fact_2]
lemma fact_5 : factors 5 = 1 := fact_p (by decide)
lemma fact_6 : factors 6 = 2 := by
  rw [show 6=2*3 from rfl,factors_mul (by decide) (by decide),fact_2,fact_3]
lemma fact_12 : factors 12 = 3 := by
  rw [show 12=2*6 from rfl,factors_mul (by decide) (by decide),fact_2,fact_6]
lemma fact_24 : factors 24 = 4 := by
  rw [show 24=12*2 from rfl,factors_mul (by decide) (by decide),fact_12,fact_2]
lemma fact_60 : factors 60 = 4 := by
  rw [show 60=12*5 from rfl,factors_mul (by decide) (by decide),fact_12,fact_5]
  
lemma System.smallShell (P : System X) (S : Space X s) (hx : x ∈ X)
    (hs : 1.59 < s) (hi : Irred (G X x s)) (h : minus ∈ G X x s)
    (hm : 5 ≤ height (G X x s)) (hf : Finite (G X x s)) :
    ∃ T, SmallShell X x s T := by
  let T := (P.shell_finite S x).toFinset
  have he : (T : Set E) = shell X x s := Set.Finite.coe_toFinset _
  have hst : Stable (G X x s) T := by rw [he]; exact Stable.shell S le_rfl
  have hv (v : E) (hh : v ∈ T) := (Set.ext_iff.mp he v).mp hh
  have hu (v : E) (hh : v ∈ T) := (hv v hh).1
  have hmoment := hi.moment_eq hst hu
  refine ⟨T,he,fun v hh => hst _ h _ hh,?_,hmoment⟩
  have hk : Stable ((G X x s).map proper) T :=
    fun _ ha _ hv => hst _ (proper_sub h ha) _ hv
  have hsize : Nat.card ((G X x s).map proper) = 24 ∨ Nat.card ((G X x s).map proper) = 60 := by
    apply hi.card_cases.resolve_left
    intro h₀
    rw [height, card_proper₂ h,h₀] at hm
    rw [show 12*2=24 from rfl,fact_24] at hm
    omega
  have hpf := proper_finite _ hf
  apply hk.small_card hi.proj (proper_special _) hsize _ hu
  · obtain ⟨w,hw,hw'⟩ := P.extra hx h
    apply band_small S (uv_norm (norm_pos_iff.mp (S.pos.trans hw'))) hv _ hmoment
    exact fun v h' => S.proj_sq (hv v h') hw.1 hw' hw.2 hs h
  · obtain ⟨v,hv⟩ := S.shell_ne hx
    exact ⟨v,(Set.ext_iff.mp he v).mpr hv⟩

end Crystal
end

/-! ## 11. The six- and eight-point cases and a missing covering direction -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {T U V : Finset E}

def Apart (v w : E) := v ≠ w ∧ v ≠ -w

lemma Apart.flip (h : Apart v w) : Apart w v :=
  ⟨Ne.symm h.1, fun he => h.2 ((neg_eq_iff_eq_neg.mpr he).symm)⟩

lemma Apart.neg (h : Apart v w) : Apart (-v) w := by
  exact ⟨fun e => h.2 (neg_eq_iff_eq_neg.mp e),fun e => h.1 (neg_injective e)⟩

lemma unit_apart (he : ‖v‖ = 1) : v ≠ -v := by
  intro h
  have := congrArg (fun u => ⟪v,u⟫) h
  norm_num [he] at this

lemma peel (hv : v ∈ T) (hv' : -v ∈ T) (hu : ‖v‖ = 1) :
    ∃ U : Finset E, U.card+2 = T.card ∧ (∀ w, w ∈ U ↔ w ∈ T ∧ Apart w v) ∧
    ∀ f : E → ℝ, (∑ w ∈ U, f w) + f (-v) + f v = ∑ w ∈ T, f w := by
  classical
  have hn : -v ∈ T.erase v := Finset.mem_erase.mpr ⟨(unit_apart hu).symm,hv'⟩
  refine ⟨(T.erase v).erase (-v),?_,?_,?_⟩
  · rw [Finset.card_erase_of_mem hn,Finset.card_erase_of_mem hv]
    have hq := Finset.card_pos.mpr (show (T.erase v).Nonempty from ⟨_,hn⟩)
    rw [Finset.card_erase_of_mem hv] at hq
    omega
  · simp only [Finset.mem_erase,Apart]; tauto
  · intro f
    rw [Finset.sum_erase_add _ _ hn,Finset.sum_erase_add _ _ hv]

lemma SmallShell.unit (h : SmallShell X x s T) (hv : v ∈ T) : ‖v‖ = 1 :=
  ((Set.ext_iff.mp h.eq _).mp hv).1

lemma SmallShell.sum (h : SmallShell X x s T) (u : E) :
    (∑ v ∈ T, ⟪v,u⟫^2) = T.card/ (3:ℝ)*‖u‖^2 := by
  rw [←moment_sq,h.mom,real_inner_smul_left,real_inner_self_eq_norm_sq]

lemma SmallShell.peel₂ (h : SmallShell X x s T) (hv : v ∈ T) (hw : w ∈ T)
    (ha : Apart v w) :
    ∃ U : Finset E, U.card + 4 = T.card ∧
      (∀ u, u ∈ U ↔ u ∈ T ∧ Apart u v ∧ Apart u w) ∧
      ∀ u : E, (∑ z ∈ U, ⟪z,u⟫^2) + 2*⟪v,u⟫^2 + 2*⟪w,u⟫^2 =
        T.card/ (3:ℝ)*‖u‖^2 := by
  obtain ⟨V,hV,hV',hs⟩ := peel hv (h.neg _ hv) (h.unit hv)
  have h₁ := (hV' w).mpr ⟨hw,ha.flip⟩
  have h₂ := (hV' (-w)).mpr ⟨h.neg _ hw,ha.flip.neg⟩
  obtain ⟨U,hU,hU',ht⟩ := peel h₁ h₂ (h.unit hw)
  refine ⟨U,by omega,by intro u; simp only [hU',hV',and_assoc],fun u => ?_⟩
  have e := hs (fun z => ⟪z,u⟫^2)
  rw [h.sum,← ht] at e
  simp only [inner_neg_left, neg_sq] at e
  linarith

lemma SmallShell.upper (h : SmallShell X x s T) (hv : v ∈ T) (hw : w ∈ T)
    (ha : Apart v w) : ⟪v,w⟫ ≤ T.card/(6:ℝ) - 1 := by
  obtain ⟨U,_,_,hs⟩ := h.peel₂ hv hw ha
  have he := hs (v+w)
  rw [norm_add_sq_real,inner_add_right, inner_add_right w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm v w,h.unit hv,h.unit hw] at he
  have hp : 0 ≤ ∑ z ∈ U, ⟪z,v+w⟫^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h.card with hm|hm <;> rw [hm] at he ⊢ <;>
    norm_num at he ⊢ <;> nlinarith

lemma SmallShell.abs_dot (h : SmallShell X x s T) (hv : v ∈ T) (hw : w ∈ T)
    (ha : Apart v w) : |⟪v,w⟫| ≤ T.card/(6:ℝ) - 1 := by
  have hm := h.upper (h.neg _ hv) hw ha.neg
  rw [inner_neg_left] at hm
  rw [abs_le]
  exact ⟨by linarith,h.upper hv hw ha⟩

lemma SmallShell.dot8 (h : SmallShell X x s T) (h8 : T.card = 8) (hv : v ∈ T)
    (hw : w ∈ T) (ha : Apart v w) : |⟪v,w⟫| = 1/3 := by
  have hi := h.abs_dot hv hw ha
  rw [h8] at hi
  obtain ⟨U,hU,hU',hs⟩ := h.peel₂ hv hw ha
  have hh : (∑ z ∈ U, ⟪z,w⟫^2) ≤ ∑ _z ∈ U, (1/3 : ℝ)^2 := by
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz',_,hzw⟩ := (hU' _).mp hz
    have he := h.abs_dot hz' hw hzw
    rw [h8] at he
    norm_num at he
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have he := hs w
  rw [real_inner_self_eq_norm_sq,h.unit hw, h8, ←sq_abs ⟪v,w⟫] at he
  rw [Finset.sum_const,nsmul_eq_mul,show U.card=4 by omega] at hh
  norm_num at he hh hi
  nlinarith [abs_nonneg ⟪v,w⟫,sq_abs ⟪v,w⟫]

lemma SmallShell.third (h : SmallShell X x s T) (h8 : T.card = 8) (hv : v ∈ T)
    (hw : w ∈ T) (ha : Apart v w) (he : ⟪v,w⟫ = 1/3) :
    ∃ z ∈ T, ⟪z,v⟫ = -(1/3) ∧ ⟪z,w⟫ = 1/3 := by
  obtain ⟨U,hU,hU',hs⟩ := h.peel₂ hv hw ha
  have h₁ := hs (v+w)
  rw [h8,norm_add_sq_real,inner_add_right, inner_add_right w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm v w,he,h.unit hv,h.unit hw] at h₁
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have hh : ⟪z,v+w⟫^2 ≤ ∑ u ∈ U, ⟪u,v+w⟫^2 :=
    Finset.single_le_sum (f := fun u => ⟪u,v+w⟫^2) (fun _ _ => sq_nonneg _) hz
  norm_num at h₁
  rw [inner_add_right] at hh
  obtain ⟨hz',h₃,_⟩ := (hU' z).mp hz
  have h₄ := h.dot8 h8 hz' hv h₃
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1/3)] at h₄
  have h₅ : ⟪z,v⟫ + ⟪z,w⟫ = 0 := by nlinarith
  rcases h₄ with e|e
  · exact ⟨-z,h.neg _ hz',by rw [inner_neg_left,e],by rw [inner_neg_left];linarith⟩
  · exact ⟨z,hz',e,by linarith⟩

lemma SmallShell.two (h : SmallShell X x s T) :
    ∃ v ∈ T, ∃ w ∈ T, Apart v w ∧ 0 ≤ ⟪v,w⟫ := by
  have hc := h.card
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨U,hU,hU',_⟩ := peel hv (h.neg _ hv) (h.unit hv)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨hw',ha⟩ := (hU' _).mp hw
  rcases le_total 0 ⟪v,w⟫ with e|e
  · exact ⟨v,hv,w,hw',ha.flip,e⟩
  · exact ⟨-v,h.neg _ hv,w,hw',ha.flip.neg,by rw [inner_neg_left]; linarith⟩

def mix (v w z : E) := v+v+w+z

lemma mix_dot (v w z u : E) : ⟪mix v w z,u⟫ = 2*⟪v,u⟫ + ⟪w,u⟫ + ⟪z,u⟫ := by
  simp only [mix,inner_add_left]
  ring

lemma mix_norm (v w z : E) :
    ‖mix v w z‖^2 = 2*⟪mix v w z,v⟫ + ⟪mix v w z,w⟫ + ⟪mix v w z,z⟫ := by
  rw [← real_inner_self_eq_norm_sq,mix_dot v w z (mix v w z),
    real_inner_comm (mix v w z),real_inner_comm (mix v w z) w,
    real_inner_comm (mix v w z) z]

lemma SmallShell.choose (h : SmallShell X x s T) :
    ∃ v ∈ T, ∃ w ∈ T, ∃ z ∈ T, 20/3 ≤ ‖mix v w z‖^2 ∧
      ⟪mix v w z,v⟫ ≤ 2 ∧ ⟪mix v w z,w⟫ ≤ 2 ∧ ⟪mix v w z,z⟫ ≤ 2 := by
  obtain ⟨v,hv,w,hw,ha,ht⟩ := h.two
  have ve : ⟪v,v⟫ = 1 := by simp [h.unit hv]
  have we : ⟪w,w⟫ = 1 := by simp [h.unit hw]
  rcases h.card with h6|h8
  · have hh := h.upper hv hw ha
    rw [h6] at hh
    norm_num at hh
    refine ⟨v,hv,w,hw,w,hw,?_⟩
    rw [mix_norm]
    simp only [mix_dot,ve,we,real_inner_comm v w,le_antisymm hh ht]
    norm_num
  · have hh := h.dot8 h8 hv hw ha
    rw [abs_of_nonneg ht] at hh
    obtain ⟨z,hz,h₁,h₂⟩ := h.third h8 hv hw ha hh
    have ze : ⟪z,z⟫ = 1 := by simp [h.unit hz]
    refine ⟨v,hv,w,hw,z,hz,?_⟩
    rw [mix_norm]
    simp only [mix_dot,ve,we,ze,real_inner_comm v w,real_inner_comm z v,real_inner_comm z w,
      hh,h₁,h₂]
    norm_num

lemma SmallShell.cover (h : SmallShell X x s T) (P : System X) (S : Space X s)
    (hx : x ∈ X) (hs : 1.59 < s) : False := by
  obtain ⟨v,hv,w,hw,z,hz,hu,hv',hw',hz'⟩ := h.choose
  let u := mix v w z
  have h₀ : 4 < s * ‖u‖ := by
    have hi : 2.58 < ‖u‖ := by
      have : 20/3 ≤ ‖u‖^2 := hu
      nlinarith [norm_nonneg u]
    nlinarith
  have nn : u ≠ 0 := by intro h'; simp [h'] at h₀; norm_num at h₀
  have hT : ∀ a ∈ T, a ∈ shell X x s := fun a ha => (Set.ext_iff.mp h.eq a).mp ha
  have he (a : E) (ha : a ∈ T) : ⟪u,a⟫ ≤ 2 := by
    by_cases h₁ : v = a
    · exact h₁ ▸ hv'
    by_cases h₂ : w = a
    · exact h₂ ▸ hw'
    by_cases h₃ : z = a
    · exact h₃ ▸ hz'
    unfold u
    rw [mix_dot]
    linarith [S.shell_dot (hT v hv) (hT a ha) h₁,S.shell_dot (hT w hw) (hT a ha) h₂,
      S.shell_dot (hT z hz) (hT a ha) h₃]
  obtain ⟨y,hy,hy0,hy'⟩ := P.cap x _ (uv_norm nn)
  have h₁ : ‖u‖*‖y‖^2 ≤ 2 * ⟪u,y⟫ := by
    have := mul_le_mul_of_nonneg_left hy' (norm_nonneg u)
    rw [mul_left_comm,←real_inner_smul_left,uv_cancel] at this
    exact this
  rcases (S.step hx hy.1 hy0).eq_or_lt with hh|hh
  · have hm : unitV y ∈ shell X x s := ⟨uv_norm hy0, by rw [hh,uv_cancel]; exact hy.1⟩
    have h₂ := he _ ((Set.ext_iff.mp h.eq _).mpr hm)
    have h₃ : ⟪u,y⟫ ≤ ‖y‖*2 := by
      have hh' := mul_le_mul_of_nonneg_left h₂ (norm_nonneg y)
      rw [← real_inner_smul_right,uv_cancel] at hh'
      exact hh'
    rw [hh] at h₀
    nlinarith [mul_lt_mul_of_pos_right h₀ (norm_pos_iff.mpr hy0)]
  · have h₂ (a : E) (ha : a ∈ T) : 2*s*⟪a,y⟫ ≤ ‖y‖^2 := by
      rw [real_inner_comm]
      exact S.long_dot (hT _ ha) hy.1 hh
    have h₃ : 2*s*⟪u,y⟫ ≤ 4*‖y‖^2 := by
      unfold u;rw [mix_dot]
      linarith [h₂ v hv,h₂ w hw,h₂ z hz]
    nlinarith only [mul_lt_mul_of_pos_right h₀ (sq_pos_of_pos (norm_pos_iff.mpr hy0)),
      mul_le_mul_of_nonneg_left h₁ S.pos.le,h₃]

end Crystal
end

/-! ## 12. Axial subgroups and the first displacement away from the axis -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

def planes (H : Subgroup O) (e : E) : Subgroup O where
  carrier := {A | A ∈ H ∧ A e = sign A • e}
  one_mem' := ⟨H.one_mem,by simp⟩
  mul_mem' := by
    rintro A B ⟨ha,h⟩ ⟨hb,k⟩
    exact ⟨H.mul_mem ha hb,by rw [mul_app,k,map_smul,h,smul_smul,map_mul,mul_comm]⟩
  inv_mem' := by
    rintro A ⟨ha,h⟩
    refine ⟨H.inv_mem ha,A.injective ?_⟩
    rw [inv_app,LinearIsometryEquiv.apply_symm_apply,map_smul,h,smul_smul,sign_inv,←sq,sign_sq,one_smul]

def rot (H : Subgroup O) (e : E) : Subgroup O where
  carrier := {A | A ∈ H ∧ sign A = 1 ∧ A e = e}
  one_mem' := ⟨H.one_mem,by simp⟩
  mul_mem' := by
    rintro A B ⟨ha,h,h'⟩ ⟨hb,k,k'⟩
    exact ⟨H.mul_mem ha hb,by rw [map_mul,h,k,mul_one],by rw [mul_app,k',h']⟩
  inv_mem' := by
    rintro A ⟨ha,h,h'⟩
    exact ⟨H.inv_mem ha,by rw [sign_inv,h],A.injective (by simp [h'])⟩

lemma rot_le : rot H e ≤ H := fun _ ha => ha.1
lemma planes_le : planes H e ≤ H := fun _ ha => ha.1
lemma rot_planes : rot H e ≤ planes H e := fun A ha =>
  ⟨ha.1, by rw [ha.2.1,ha.2.2,one_smul]⟩
lemma rot_fixed (ha : A ∈ rot H e) : A e = sign A • e := (rot_planes ha).2

lemma binary_card (hf : Finite H) (h : K ≤ H)
    (hp : ∀ A ∈ H, A ∉ K → ∀ B ∈ H, B ∉ K → A⁻¹*B ∈ K) :
    Nat.card H = Nat.card K ∨ Nat.card H = 2*Nat.card K := by
  classical
  have hk := sub_fin h hf
  by_cases he : H ≤ K
  · exact Or.inl (by rw [le_antisymm he h])
  obtain ⟨A,ha,hn⟩ := Set.not_subset.mp (show ¬(H : Set O) ⊆ (K : Set O) from he)
  let f : Bool × K → H := fun p => if p.1 then ⟨A*p.2.val,H.mul_mem ha (h p.2.property)⟩
    else ⟨p.2.val,h p.2.property⟩
  have hn' (B C : K) : A*B.val ≠ C.val := by
    intro e
    apply hn
    rw [show A = C.val*B.val⁻¹ by rw [←e,mul_inv_cancel_right]]
    exact K.mul_mem C.property (K.inv_mem B.property)
  right
  have heq : Nat.card (Bool × K) = Nat.card H := by
    apply Nat.card_eq_of_bijective f
    constructor
    · rintro ⟨u,B⟩ ⟨v,C⟩
      cases u <;> cases v <;> simp [f,hn',Ne.symm (hn' C B)]
    · rintro ⟨B,hb⟩
      by_cases hh : B ∈ K
      · exact ⟨(false,⟨B,hh⟩),rfl⟩
      · exact ⟨(true,⟨A⁻¹*B,hp A ha hn B hb hh⟩),Subtype.ext (by simp [f])⟩
  simpa [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool)] using heq.symm

lemma planes_card (hf : Finite H) (he : AxisLine H e) :
    Nat.card H = Nat.card (planes H e) ∨ Nat.card H = 2 * Nat.card (planes H e) := by
  have aux (A : O) (ha : A ∈ H) (hn : A ∉ planes H e) : A e = -(sign A • e) := by
    have hh : A e ≠ sign A • e := fun q => hn ⟨ha,q⟩
    rcases he A ha with h|h <;> rcases sign_cases A with k|k <;> simp [h,k] at hh ⊢
  apply binary_card hf planes_le
  intro A ha hn B hb hm
  refine ⟨H.mul_mem (H.inv_mem ha) hb,A.injective ?_⟩
  rw [mul_app,inv_app,LinearIsometryEquiv.apply_symm_apply,map_smul,aux A ha hn,
    aux B hb hm,map_mul,sign_inv,smul_neg,smul_smul,mul_right_comm,←sq, sign_sq, one_mul]

lemma rot_card (hf : Finite H) (e : E) :
    Nat.card (planes H e) = Nat.card (rot H e) ∨
    Nat.card (planes H e) = 2 * Nat.card (rot H e) := by
  have aux (A : O) (ha : A ∈ planes H e) (hn : A ∉ rot H e) : sign A = -1 :=
    (sign_cases A).resolve_left fun q => hn ⟨ha.1,q,by rw [ha.2,q,one_smul]⟩
  apply binary_card (sub_fin planes_le hf) rot_planes
  intro A ha hn B hb hm
  have hk : A⁻¹*B ∈ planes H e := (planes H e).mul_mem ((planes H e).inv_mem ha) hb
  have hs : sign (A⁻¹*B) = 1 := by rw [map_mul,sign_inv,aux A ha hn,aux B hb hm];norm_num
  exact ⟨hk.1,hs,by rw [hk.2,hs,one_smul]⟩

lemma height_bin (hf : Finite K) (h : Nat.card H = Nat.card K ∨ Nat.card H = 2*Nat.card K) :
    height H = height K ∨ height H = 1 + height K := by
  rcases h with h|h
  · exact Or.inl (by rw [height,height,h])
  · exact Or.inr (by rw [height,height,h,factors_mul (by decide) Nat.card_pos.ne',fact_2])

lemma Wide.off (h : Wide X x t) (_he : ‖e‖ = 1) : ∃ v ∈ vec X x t, ¬Along e v := by
  by_contra! hn
  obtain ⟨v,hv,hv0,w,hw,hn'⟩ := h
  exact hn' (((hn v hv).symm hv0).trans (hn w hw))

structure First (X : Set E) (x e v : E) (t : ℝ) : Prop where
  site : x ∈ X
  unit : ‖e‖ = 1
  le : t ≤ L
  mem : v ∈ vec X x t
  off : ¬ Along e v
  near : ∀ w, x+w ∈ X → ‖w‖ < ‖v‖ → Along e w

lemma System.first (P : System X) (hx : x ∈ X) (h : Wide X x t) (ht : t ≤ L)
    (he : ‖e‖ = 1) : ∃ v, First X x e v t := by
  let V := {v ∈ vec X x t | ¬Along e v}
  have hf : V.Finite := (P.fv x t).subset (fun _ hv => hv.1)
  obtain ⟨u,hu,hu'⟩ := h.off he
  obtain ⟨v,hv,hm⟩ := hf.isCompact.exists_isMinOn ⟨u,hu,hu'⟩ continuous_norm.continuousOn
  refine ⟨v,hx,he,ht,hv.1,hv.2,fun w hw hlt => ?_⟩
  by_contra hn
  exact hlt.not_ge (hm (show w ∈ V from ⟨⟨hw,hlt.le.trans hv.1.2⟩,hn⟩))

lemma First.pos (F : First X x e v t) : 0 < ‖v‖ :=
  norm_pos_iff.mpr fun eq => F.off (eq.symm ▸ along_zero e)

lemma First.line (F : First X x e v t) (P : System X) (hy : y ∈ X)
    (hu : y+u ∈ X) (hw : y+w ∈ X) (hu' : ‖u‖ < ‖v‖) (hw' : ‖w‖ < ‖v‖)
    (hu0 : u ≠ 0) : Along u w := by
  obtain ⟨A,hA⟩ := P.same y hy x F.site
  have hh : ‖v‖ ≤ L := F.mem.2.trans F.le
  have h₁ := F.near _ ((hA _ (hu'.le.trans hh)).mp hu) (by simpa)
  have h₂ := F.near _ ((hA _ (hw'.le.trans hh)).mp hw) (by simpa)
  simpa using ((h₁.symm (by simpa)).trans h₂).map A.symm

lemma sphere_line (h : Along (w-u) (z-u)) (hw : w ≠ u) (hz : z ≠ u)
    (h₁ : ‖u‖ = ‖w‖) (h₂ : ‖u‖ = ‖z‖) : z = w := by
  obtain ⟨r,hr⟩ := h
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  have hn : r ≠ 0 := by intro e;rw [e,zero_smul] at hr;exact hz (sub_eq_zero.mp hr)
  have hsq := norm_add_sq_real u (w-u)
  rw [add_sub_cancel,h₁] at hsq
  have hsq' := norm_add_sq_real u (z-u)
  rw [add_sub_cancel,h₂,hr,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hsq'
  have he : (r-1)*r*‖w-u‖^2 = 0 := by linear_combination r*hsq - hsq'
  have he' := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpos.ne')).resolve_right hn
  rw [sub_eq_zero.mp he',one_smul] at hr
  exact sub_left_inj.mp hr

lemma First.triangle (F : First X x e v t) (P : System X) (hy : y+u ∈ X)
    (hw : y+w ∈ X) (hz : y+z ∈ X) (hw' : ‖w-u‖ < ‖v‖) (hz' : ‖z-u‖ < ‖v‖)
    (hw0 : w ≠ u) (hz0 : z ≠ u) (h₁ : ‖u‖ = ‖w‖) (h₂ : ‖u‖ = ‖z‖) : z = w :=
  sphere_line (F.line P hy (by simpa [add_assoc] using hw) (by simpa [add_assoc] using hz)
    hw' hz' (sub_ne_zero.mpr hw0)) hw0 hz0 h₁ h₂

end Crystal
end

/-! ## 13. Bounds on rotations from separation of the first orbit -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

variable {r : ℝ}

structure Spin (e : E) (A : O) (r : ℝ) : Prop where
  fixed : A e = sign A • e
  turn : ∀ u, ⟪e,u⟫ = 0 → A u + A⁻¹ u = (2*r) • u

lemma Frame.spin (F : Frame e a c) (h : A e = sign A • e) :
    Spin e A ⟪a,A a⟫ := by
  refine ⟨h,fun u hu => ?_⟩
  have hk : A⁻¹ e = sign A⁻¹ • e := by
    apply A.injective
    rw [inv_app, LinearIsometryEquiv.apply_symm_apply,map_smul,h,smul_smul,
      sign_inv,←sq,sign_sq,one_smul]
  have h₁ : ⟪a,A⁻¹ a⟫ = ⟪a,A a⟫ := by
    rw [← A.inner_map_map a (A⁻¹ a), inv_app,LinearIsometryEquiv.apply_symm_apply,real_inner_comm]
  have h₂ : ⟪c,A⁻¹ a⟫ = -⟪c,A a⟫ := by
    rw [← A.inner_map_map c (A⁻¹ a), inv_app,LinearIsometryEquiv.apply_symm_apply,real_inner_comm]
    exact (F.plane_info h).2.1
  have hu' := F.expand u
  rw [hu,zero_smul,zero_add] at hu'
  have h₃ := F.plane_a hk
  have h₄ := F.plane_c hk
  rw [h₁,h₂] at h₃ h₄
  rw [←hu',map_add,map_smul,map_smul,map_add,map_smul,map_smul,h₃,h₄]
  have he₁ := F.plane_a h
  have he₂ := F.plane_c h
  generalize ⟪a,A a⟫ = x at *
  generalize ⟪c,A a⟫ = y at *
  rw [he₁,he₂]
  module

lemma spin_of (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (hp : ⟪e,a⟫ = 0) (h : A e = sign A • e) :
    Spin e A ⟪a,A a⟫ := by
  obtain ⟨c,F⟩ := frame_of he ha hp
  exact F.spin h

lemma Spin.dot (h : Spin e A r) (hv : ⟪e,v⟫ = 0) : ⟪v,A v⟫ = r * ‖v‖^2 := by
  have he := congrArg (fun u => ⟪v,u⟫) (h.turn v hv)
  change ⟪v,A v + A⁻¹ v⟫ = ⟪v,(2*r) • v⟫ at he
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    ←A.inner_map_map v (A⁻¹ v),inv_app,LinearIsometryEquiv.apply_symm_apply,real_inner_comm v (A v)] at he
  linarith

lemma Spin.square (h : Spin e A r) : Spin e (A*A) (2*r^2-1) := by
  have hf := h.fixed
  refine ⟨by rw [mul_app,hf,map_smul,hf,smul_smul,map_mul], fun u hu => ?_⟩
  have h₁ := h.turn u hu
  have h₂ := congrArg A h₁
  have h₃ := congrArg A.symm h₁
  simp only [map_add,inv_app,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply,map_smul] at h₁ h₂ h₃
  simp only [mul_inv_rev,mul_app,inv_app]
  rw [eq_sub_of_add_eq h₂,eq_sub_of_add_eq' h₃]
  calc
    _ = (2*r) • (A u + A.symm u) - (u+u) := by module
    _ = _ := by rw [h₁]; module

lemma Spin.disp (h : Spin e A r) (hv : ⟪e,v⟫ = 0) :
    ‖A v - v‖^2 = (2-2*r)*‖v‖^2 := by
  rw [norm_sub_rev,norm_sub_sq_real,h.dot hv,nmap]
  ring

lemma Spin.shift (h : Spin e A r) (he : ‖e‖ = 1) (v : E) :
    ‖A v - v‖^2 = (2-2*r)*‖hor e v‖^2 + (sign A - 1)^2 * ⟪e,v⟫^2 := by
  have hh := h.disp (hor_perp he v)
  have h₀ : ⟪e,A (hor e v)-hor e v⟫ = 0 := by
    rw [inner_sub_right,dot_image h.fixed,hor_perp he,mul_zero,sub_zero]
  have hv : A v - v = (A (hor e v)-hor e v) + ((sign A-1)*⟪e,v⟫) • e := by
    rw [hor,map_sub,map_smul,h.fixed]
    module
  rw [hv,norm_add_sq_real,real_inner_smul_right,real_inner_comm e,h₀,hh,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]
  ring

lemma Spin.moving (h : Spin e A r) (he : ‖e‖ = 1) (hA : sign A = 1)
    (h₁ : A ≠ 1) (hv : ¬ Along e v) (hr : -1 < r) : A⁻¹ v ≠ A v := by
  intro hq
  let w := hor e v
  have h₀ : A e = e := by rw [h.fixed,hA,one_smul]
  have he' : A⁻¹ e = e := A.injective (by simp [h₀])
  have hx : A⁻¹ w = A w := by rw [show w = hor e v from rfl,hor,map_sub,map_smul,map_sub,map_smul,h₀,he',hq]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr (hor_ne hv)
  have hy := h.turn w (hor_perp he v)
  rw [hx,←two_smul ℝ] at hy
  have hh := congrArg norm hy
  simp only [norm_smul,nmap,Real.norm_eq_abs,abs_mul] at hh
  have habs := mul_right_cancel₀ hn.ne' hh
  have hrr : |r| = 1 := by norm_num at habs;linarith
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hrr
  have hh' : ‖A v - v‖^2 = 0 := by
    rw [h.shift he,hA,hrr.resolve_right (by linarith)]
    ring
  exact hv (fix_along hA h₁ he h₀ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh'))))

lemma First.disp (F : First X x e v t) (P : System X) (h : A ∈ G X x t)
    (hm : A⁻¹ v ≠ A v) : ‖v‖ ≤ ‖A v-v‖ := by
  have hn : A v ≠ v := fun h₀ => hm (A.injective (by simp [h₀]))
  have hn' : A⁻¹ v ≠ v := fun h₀ => hn (by
    have := congrArg A h₀
    simpa using this.symm)
  by_contra! h'
  have h'' : ‖A⁻¹ v-v‖ < ‖v‖ := by
    rw [←A.norm_map (A⁻¹ v-v),map_sub,inv_app,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
    exact h'
  exact hm (F.triangle P F.mem.1 ((mem_G.mp h).vec F.mem).1
    ((mem_G.mp ((G X x t).inv_mem h)).vec F.mem).1 h' h'' hn hn' (nmap _ _).symm (nmap _ _).symm)

lemma First.rot_dot (F : First X x e v t) (P : System X)
    (ha : ‖a‖ = 1) (hp : ⟪e,a⟫ = 0)
    (h : A ∈ rot (G X x t) e) (hn : A ≠ 1) : ⟪a,A a⟫ ≤ 1/2 := by
  have hk := spin_of F.unit ha hp (rot_fixed h)
  by_contra! he
  have hm := hk.moving F.unit h.2.1 hn F.off (by linarith)
  have hs := pow_le_pow_left₀ (norm_nonneg v) (F.disp P h.1 hm) 2
  rw [hk.shift F.unit,h.2.1] at hs
  have hh := hor_sq F.unit v
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (hor_ne F.off))
  nlinarith [sq_nonneg ⟪e,v⟫]

lemma First.packing (F : First X x e v t) (P : System X)
    (ha : ‖a‖ = 1) (hp : ⟪e,a⟫ = 0) (A B : rot (G X x t) e)
    (hn : A ≠ B) : ⟪A.val a,B.val a⟫ ≤ 1/2 := by
  have hh := F.rot_dot P ha hp
    ((rot (G X x t) e).mul_mem ((rot (G X x t) e).inv_mem A.property) B.property)
    (fun h => hn (Subtype.ext (inv_mul_eq_one.mp h)))
  rwa [←A.val.inner_map_map, mul_app,inv_app,LinearIsometryEquiv.apply_symm_apply] at hh

lemma First.rot_bound (F : First X x e v t) (P : System X) (hf : Finite (G X x t)) :
    Nat.card (rot (G X x t) e) ≤ 6 := by
  obtain ⟨a,c,W⟩ := frame F.unit
  have hk := sub_fin (rot_le (e := e)) hf
  let _ := Fintype.ofFinite (rot (G X x t) e)
  rw [Nat.card_eq_fintype_card]
  exact (circle_six F.unit (fun A : rot (G X x t) e => A.val a)
    (fun A => by simp [W.ha])
    (fun A => by rw [dot_image (rot_fixed A.property), W.hea,mul_zero])
    (F.packing P W.ha W.hea)).1

lemma height_six (hf : Finite H) (h : Nat.card H ≤ 6) :
    height H ≤ 2 ∧ (2 ≤ height H → Nat.card H = 4 ∨ Nat.card H = 6) := by
  have hp : 0 < Nat.card H := Nat.card_pos
  unfold height
  interval_cases (Nat.card H) <;>
    simp [fact_2,fact_3,fact_4,fact_5,fact_6,(factors_zero (n := 1) one_ne_zero).mpr rfl]

lemma height_planes (hf : Finite H) (he : AxisLine H e) :
    height H ≤ height (rot H e) + 2 ∧
    (height (rot H e) < height H - 1 → ∃ A ∈ planes H e, sign A = -1) := by
  have h₁ := height_bin (sub_fin planes_le hf) (planes_card hf he)
  have h₂ := height_bin (sub_fin rot_le hf) (rot_card hf e)
  refine ⟨by omega,fun hh => ?_⟩
  by_contra! hn
  have heq : planes H e = rot H e := by
    apply le_antisymm _ rot_planes
    intro A ha
    have hs := (sign_cases A).resolve_right (hn _ ha)
    exact ⟨ha.1,hs,by rw [ha.2,hs,one_smul]⟩
  rw [heq] at h₁
  omega

lemma First.big (F : First X x e v t) (P : System X) (hf : Finite (G X x t))
    (he : AxisLine (G X x t) e) (hh : 4 ≤ height (G X x t)) :
    (Nat.card (rot (G X x t) e) = 4 ∨ Nat.card (rot (G X x t) e) = 6) ∧
      ∃ A ∈ planes (G X x t) e, sign A = -1 := by
  obtain ⟨h₁,h₂⟩ := height_six (sub_fin rot_le hf) (F.rot_bound P hf)
  obtain ⟨h₃,h₄⟩ := height_planes hf he
  exact ⟨h₂ (by omega),h₄ (by omega)⟩

lemma System.point_bound (P : System X) (hx : x ∈ X) (hw : Wide X x t) (ht : t ≤ L) :
    (minus ∉ G X x t → height (G X x t) ≤ 4) ∧
    (5 ≤ height (G X x t) → Irred (G X x t) ∧ minus ∈ G X x t) := by
  have hf := P.finiteG hw
  by_cases hi : Irred (G X x t)
  · have hb (hn : minus ∉ G X x t) : height (G X x t) ≤ 4 := by
      unfold height
      rw [←card_proper₁ hn]
      rcases hi.card_cases with h|h|h
      · rw [h,fact_12];decide
      · rw [h,fact_24]
      · rw [h,fact_60]
    exact ⟨hb,fun h => ⟨hi,by by_contra hn; have := hb hn;omega⟩⟩
  rw [Irred,not_not] at hi
  obtain ⟨e,he,h⟩ := hi
  obtain ⟨v,F⟩ := P.first hx hw ht he
  have h₁ := (height_six (sub_fin rot_le hf) (F.rot_bound P hf)).1
  have h₂ := (height_planes hf h).1
  exact ⟨fun _ => by omega,fun h' => by omega⟩

lemma System.no_surround (P : System X) (S : Space X s)
    (hx : x ∈ X) (hs : Surround X x s) : False := by
  have hw := surround_wide hs S.pos
  have hf := P.finiteG hw
  have h₂ := (P.point_bound hx (P.wide2 x) (by norm_num [L,b,eps])).1 (P.no_minus hx)
  obtain ⟨hm,hq⟩ := P.surround_count S hx hs hf
  obtain ⟨hi,hn⟩ := (P.point_bound hx hw ((P.spacing_le S).trans
    (by norm_num [L,b,eps]))).2 hm
  have hl : 1.59 < s := by by_contra! hg;have := hq hg;omega
  obtain ⟨T,hT⟩ := P.smallShell S hx hl hi hn hm hf
  exact hT.cover P S hx hl

lemma System.line_axis (P : System X) (S : Space X s) (hx : x ∈ X) (ht : s ≤ t) :
    ∃ e : E, ‖e‖ = 1 ∧ AxisLine (G X x t) e := by
  by_contra h
  exact P.no_surround S hx (P.surround S hx ht h)

end Crystal
end

/-! ## 14. Finding a quarter-turn or sixth-turn and choosing a nearby vertex -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}

variable {r : ℝ}

lemma Spin.dot_unit (h : Spin e A r) (hv : ‖v‖ = 1) (hp : ⟪e,v⟫ = 0) :
    ⟪v,A v⟫ = r := by rw [h.dot hp,hv,one_pow,mul_one]

lemma Spin.one_plane (h : Spin e A 1) (hp : ⟪e,v⟫ = 0) : A v = v := by
  have := h.disp hp
  norm_num [sub_eq_zero] at this
  exact this

lemma Spin.neg_plane (h : Spin e A (-1)) (hp : ⟪e,v⟫ = 0) : A v = -v := by
  have hs : ‖v+A v‖^2 = 0 := by
    rw [norm_add_sq_real,h.dot hp,nmap]
    ring
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)

lemma Spin.tangent (h : Spin e A r) (hp : ⟪e,v⟫ = 0) : ⟪e,A v⟫ = 0 := by
  rw [dot_image h.fixed,hp,mul_zero]

lemma Spin.axis_sq (h : Spin e A r) : A (A e) = e := by
  rw [h.fixed,map_smul,h.fixed,smul_smul,←sq,sign_sq,one_smul]

lemma Spin.double (h : Spin e A r) (hp : ⟪e,v⟫ = 0) : A (A v) = (2*r) • (A v) - v := by
  have he := h.turn _ (h.tangent hp)
  rw [inv_app,LinearIsometryEquiv.symm_apply_apply] at he
  exact eq_sub_of_add_eq he

lemma Spin.half (h : Spin e A r) (hp : ⟪e,v⟫ = 0) (hr : r = 0 ∨ r = 1/2) :
    (if r = 0 then A*A else A*A*A) v = -v := by
  rcases hr with rfl|rfl
  · simp only [if_true,mul_app,h.double hp]; simp
  · rw [if_neg (by norm_num : (1:ℝ)/2 ≠ 0),mul_app,mul_app,h.double (h.tangent hp),h.double hp]
    module

lemma Spin.opp (h : Spin e A r) (ha : A ∈ rot H e) (hr : r = 0 ∨ r = 1/2) :
    ∃ R ∈ rot H e, ∀ v, ⟪e,v⟫ = 0 → R v = -v := by
  refine ⟨_,?_,fun v hp => h.half hp hr⟩
  split
  · exact (rot H e).mul_mem ha ha
  · exact (rot H e).mul_mem ((rot H e).mul_mem ha ha) ha

lemma rot_inj (F : Frame e a c) (H : Subgroup O) :
    Function.Injective (fun A : rot H e => A.val a) := by
  intro A B he
  exact Subtype.ext (F.Oeq (rot_fixed A.property) (rot_fixed B.property)
    (A.property.2.1.trans B.property.2.1.symm) he)

lemma get_quarter (he : ‖e‖ = 1) (hf : Finite H) (hq : Nat.card (rot H e) = 4) :
    ∃ A ∈ rot H e, Spin e A 0 := by
  classical
  obtain ⟨a,c,F⟩ := frame he
  have hf' := sub_fin (rot_le (e := e)) hf
  have he' : ∃ A : rot H e, A.val a ≠ a ∧ A.val a ≠ -a := by
    by_contra! hn
    let Y := ({a,-a} : Set E)
    have hh (A : rot H e) : A.val a ∈ Y := or_iff_not_imp_left.mpr (hn A)
    have hle := Nat.card_le_card_of_injective (fun A => (⟨_,hh A⟩ : Y)) (fun A B h =>
      rot_inj F H (congrArg Subtype.val h))
    have hy : Nat.card Y = 2 := Set.ncard_pair (unit_apart F.ha)
    change Nat.card (rot H e) ≤ Nat.card Y at hle
    omega
  obtain ⟨A,ha,ha'⟩ := he'
  have h := spin_of he F.ha F.hea (rot_fixed A.property)
  have h₀ : A ^ (Nat.card (rot H e)) = 1 := pow_card_eq_one'
  rw [hq,show (4:ℕ) = (2+2) from rfl,pow_add,pow_two] at h₀
  have h₁ := congrArg Subtype.val h₀
  change A.val*A.val*(A.val*A.val)=(1:O) at h₁
  have hh := h.square.square.dot_unit F.ha F.hea
  rw [h₁,one_app,real_inner_self_eq_norm_sq,F.ha] at hh
  have hn : ⟪a,A.val a⟫^2 ≠ 1 := by
    intro e
    have q := sq_eq_one_iff.mp e
    rcases q with q|q
    · rw [q] at h
      exact ha (h.one_plane F.hea)
    · rw [q] at h
      exact ha' (h.neg_plane F.hea)
  have hz : ⟪a,A.val a⟫^2 * (⟪a,A.val a⟫^2 - 1) = 0 := by nlinarith
  have hzero := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn))
  rw [hzero] at h
  exact ⟨_,A.property,h⟩

lemma First.get_sixth (F : First X x e v t) (P : System X) (hf : Finite (G X x t))
    (h₆ : Nat.card (rot (G X x t) e) = 6) :
    ∃ A ∈ rot (G X x t) e, Spin e A (1/2) := by
  obtain ⟨a,c,W⟩ := frame F.unit
  have hk := sub_fin (rot_le (e := e)) hf
  let _ := Fintype.ofFinite (rot (G X x t) e)
  rw [Nat.card_eq_fintype_card] at h₆
  obtain ⟨A,B,hne,hg⟩ := circle_close F.unit (fun A : rot (G X x t) e => A.val a)
    (fun A => by simp [W.ha])
    (fun A => by rw [dot_image (rot_fixed A.property), W.hea,mul_zero]) h₆.ge
  have hm := (rot (G X x t) e).mul_mem ((rot (G X x t) e).inv_mem A.property) B.property
  have h₁ := W.spin (rot_fixed hm)
  have h₂ : ⟪a, (A.val⁻¹ * B.val) a⟫ = 1/2 := by
    rw [← A.val.inner_map_map,mul_app,inv_app,LinearIsometryEquiv.apply_symm_apply]
    exact le_antisymm (F.packing P W.ha W.hea A B hne) hg
  rw [h₂] at h₁
  exact ⟨_,hm,h₁⟩

structure Wheel (H : Subgroup O) (e : E) (A : O) (r : ℝ) : Prop where
  unit : ‖e‖ = 1
  mem : A ∈ rot H e
  spin : Spin e A r
  angle : r = 0 ∨ r = 1/2

lemma First.wheel (F : First X x e v t) (P : System X) (hf : Finite (G X x t))
    (he : AxisLine (G X x t) e) (hh : 4 ≤ height (G X x t)) :
    ∃ A r, Wheel (G X x t) e A r := by
  rcases (F.big P hf he hh).1 with h|h
  · obtain ⟨A,ha,h'⟩ := get_quarter F.unit hf h
    exact ⟨A,0,F.unit,ha,h',Or.inl rfl⟩
  · obtain ⟨A,ha,h'⟩ := F.get_sixth P hf h
    exact ⟨A,1/2,F.unit,ha,h',Or.inr rfl⟩

lemma Wheel.opposite (W : Wheel H e A r) :
    ∃ R ∈ rot H e, ∀ v, ⟪e,v⟫ = 0 → R v = -v :=
  W.spin.opp W.mem W.angle

lemma Wheel.acute (W : Wheel H e A r) (hv : ‖v‖ = 1) (hp : ⟪e,v⟫ = 0)
    (hu : ‖u‖ = 1) (hq : ⟪e,u⟫ = 0)
    (h₁ : ⟪u,A v⟫ ≤ ⟪u,v⟫) (h₂ : ⟪u,A⁻¹ v⟫ ≤ ⟪u,v⟫) :
    0 ≤ ⟪u,v⟫ ∧ (1+r)/2 ≤ ⟪u,v⟫^2 := by
  obtain ⟨c,F⟩ := frame_of W.unit hv hp
  have hd := W.spin.dot_unit hv hp
  have ht := congrArg (fun w => ⟪u,w⟫) (W.spin.turn v hp)
  change ⟪u,A v + A⁻¹ v⟫ = ⟪u,(2*r) • v⟫ at ht
  rw [inner_add_right,real_inner_smul_right] at ht
  have hf := (F.plane_info W.spin.fixed).1
  rw [hd] at hf
  have he₁ := F.norm u
  rw [hu,hq,real_inner_comm u v,real_inner_comm u c] at he₁
  have ha : ⟪u,A v⟫ = r*⟪u,v⟫ + ⟪c,A v⟫ * ⟪u,c⟫ := by
    conv_lhs => rw [F.plane_a W.spin.fixed]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hd]
  have hh := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  rw [show ⟪u,A⁻¹ v⟫ = (2*r)*⟪u,v⟫ - ⟪u,A v⟫ by linarith,ha] at hh
  have hb : (⟪c,A v⟫ * ⟪u,c⟫)^2 = (1-r^2)*(1-⟪u,v⟫^2) := by
    rw [mul_pow,show ⟪c,A v⟫^2 = 1-r^2 by linarith,show ⟪u,c⟫^2 = 1-⟪u,v⟫^2 by linarith]
  rcases W.angle with hr|hr <;> rw [hr] at ht hh hb ⊢ <;> constructor <;> linarith

lemma Wheel.best (W : Wheel H e A r) (hf : Finite H)
    (hv : ‖v‖ = 1) (hp : ⟪e,v⟫ = 0) (hu : ‖u‖ = 1) (hq : ⟪e,u⟫ = 0) :
    ∃ B ∈ rot H e, 0 ≤ ⟪u,B v⟫ ∧ (1+r)/2 ≤ ⟪u,B v⟫^2 := by
  classical
  have hk := sub_fin (rot_le (e := e)) hf
  let _ := Fintype.ofFinite (rot H e)
  obtain ⟨B,_,hb⟩ := Finset.exists_max_image Finset.univ
    (fun B : rot H e => ⟪u,B.val v⟫) Finset.univ_nonempty
  refine ⟨B.val,B.property,W.acute (by simpa) (by
    rw [dot_image (rot_fixed B.property),hp,mul_zero]) hu hq ?_ ?_⟩
  · exact hb ⟨_, (rot H e).mul_mem W.mem B.property⟩ (Finset.mem_univ _)
  · exact hb ⟨_, (rot H e).mul_mem ((rot H e).inv_mem W.mem) B.property⟩ (Finset.mem_univ _)

lemma Wheel.pick (W : Wheel H e A r) (hf : Finite H)
    (hv : ‖v‖ = 1) (hp : ⟪e,v⟫ = 0) (hu : ‖u‖ = 1) (hq : ⟪e,u⟫ = 0) :
    ∃ B ∈ rot H e, 0 ≤ ⟪u,B v⟫ ∧ 1/2 ≤ ⟪u,B v⟫^2 := by
  obtain ⟨B,hb,h₀,h₁⟩ := W.best hf hv hp hu hq
  exact ⟨B,hb,h₀,by rcases W.angle with h|h <;> linarith⟩

end Crystal
end

/-! ## 15. Axis reversal, displacement estimates and the axial nearest neighbors -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

lemma hor_decomp (e v : E) : ⟪e,v⟫ • e + hor e v = v := by
  rw [hor,add_sub_cancel]

lemma hor_image (h : A e = sign A • e) (v : E) : hor e (A v) = A (hor e v) := by
  rw [hor, hor, map_sub,map_smul,h,dot_image h,smul_smul,mul_comm]

lemma Wheel.flip (W : Wheel H e A r) (hf : Finite H) (hb : B ∈ planes H e)
    (hs : sign B = -1) :
    ∃ D ∈ H, sign D = -1 ∧ ∃ q : ℝ, 0.7 ≤ q ∧ Spin e D q := by
  obtain ⟨a,c,F⟩ := frame W.unit
  obtain ⟨C,hc,h₀,h₁⟩ := W.pick hf (v := B a) (by simpa using F.ha)
    (by rw [dot_image hb.2,F.hea,mul_zero]) F.ha F.hea
  have h := (planes H e).mul_mem (rot_planes hc) hb
  exact ⟨C*B,h.1,by rw [map_mul,hc.2.1,hs,one_mul],⟪a,C (B a)⟫,
    by nlinarith, F.spin h.2⟩

lemma Wheel.reflect (W : Wheel H e A r) (hb : B ∈ H) (hs : sign B = -1)
    (h : Spin e B 1) : minus ∈ H := by
  obtain ⟨C,hc,hc'⟩ := W.opposite
  have heq : C*B = minus := by
    apply LinearIsometryEquiv.ext
    intro v
    conv_lhs => rw [←hor_decomp e v]
    rw [mul_app,map_add,map_smul,h.fixed,hs,neg_one_smul,h.one_plane (hor_perp W.unit v),
      map_add,map_smul,map_neg,hc.2.2,hc' _ (hor_perp W.unit v),
      smul_neg,←neg_add,hor_decomp,minus_app]
  exact heq ▸ H.mul_mem hc.1 hb

lemma Spin.sq_neq (h : Spin e B q) (he : ‖e‖ = 1) (hv : ¬ Along e v)
    (hq : 0.7 ≤ q) (hn : q ≠ 1) : B⁻¹ v ≠ B v := by
  intro ht
  have hh : (B*B) v = v := by rw [mul_app,←ht,inv_app, B.apply_symm_apply]
  have heq : B*B = 1 := fix_two (unit_ne he) hv
    (by rw [map_mul,←sq,sign_sq,map_one]) h.axis_sq hh
  obtain ⟨a,c,F⟩ := frame he
  have h₁ := h.square.dot_unit F.ha F.hea
  rw [heq,one_app,real_inner_self_eq_norm_sq,F.ha] at h₁
  apply hn
  nlinarith

lemma First.high (F : First X x e v t) (P : System X) (W : Wheel (G X x t) e A r)
    (hf : Finite (G X x t)) (hb : B ∈ planes (G X x t) e)
    (hs : sign B = -1) (hn : minus ∉ G X x t) : ‖v‖ < 3*|⟪e,v⟫| := by
  obtain ⟨D,hD,hd,q,hq,h⟩ := W.flip hf hb hs
  have hq₁ : q ≠ 1 := fun h' => hn (W.reflect hD hd (h' ▸ h))
  have hm := F.disp P hD (h.sq_neq F.unit F.off hq hq₁)
  have hi := pow_le_pow_left₀ (norm_nonneg v) hm 2
  rw [h.shift F.unit,hd] at hi
  have hh := hor_sq F.unit v
  have hl : (2-2*q)*‖hor e v‖^2 ≤ 0.6 * ‖hor e v‖^2 := by
    gcongr
    linarith
  by_contra! he
  have h₂ := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_abs] at h₂
  nlinarith only [hi,hh,hl,h₂,sq_pos_of_pos F.pos]

lemma Wheel.motion (W : Wheel H e A r) (hv : ¬Along e v) :
    A⁻¹ v ≠ A v := by
  have h₀ : A ≠ 1 := by
    intro he
    obtain ⟨a,c,F⟩ := frame W.unit
    have he' := W.spin.dot_unit F.ha F.hea
    rw [he,one_app,real_inner_self_eq_norm_sq,F.ha] at he'
    rcases W.angle with h|h <;> linarith
  exact W.spin.moving W.unit W.mem.2.1 h₀ hv (by rcases W.angle with h|h <;> linarith)

lemma First.radial (F : First X x e v t) (P : System X) (W : Wheel (G X x t) e A r) :
    ‖v‖^2 ≤ (2-2*r)*‖hor e v‖^2 := by
  have hi := pow_le_pow_left₀ (norm_nonneg v) (F.disp P W.mem.1 (W.motion F.off)) 2
  simpa only [W.spin.shift W.unit,W.mem.2.1,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,
    add_zero] using hi

lemma First.hor_le (F : First X x e v t) (P : System X) (W : Wheel (G X x t) e A r) :
    0.7 * ‖v‖ ≤ ‖hor e v‖ := by
  have hi := F.radial P W
  rcases W.angle with h|h <;> rw [h] at hi <;> nlinarith [sq_nonneg ‖hor e v‖, norm_nonneg (hor e v)]

lemma Wheel.pick_raw (W : Wheel H e A r) (hf : Finite H)
    (hp : ⟪e,v⟫ = 0) (hq : ⟪e,u⟫ = 0) :
    ∃ B ∈ rot H e, 0.7 * ‖u‖*‖v‖ ≤ ⟪u,B v⟫ := by
  by_cases hv : v = 0
  · exact ⟨1,(rot H e).one_mem,by simp [hv]⟩
  by_cases hu : u = 0
  · exact ⟨1,(rot H e).one_mem,by simp [hu]⟩
  obtain ⟨B,hb,h₀,h₁⟩ := W.pick hf (uv_norm hv) (by rw [unitV,real_inner_smul_right,hp,mul_zero])
    (uv_norm hu) (by rw [unitV,real_inner_smul_right,hq,mul_zero])
  have he : 0.7 ≤ ⟪unitV u,B (unitV v)⟫ := by nlinarith
  have := mul_le_mul_of_nonneg_right he (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  have hh : ⟪unitV u,B (unitV v)⟫*(‖u‖*‖v‖) = ⟪u,B v⟫ := by
    rw [mul_comm,mul_assoc,←real_inner_smul_right,←map_smul,uv_cancel,
      ←real_inner_smul_left,uv_cancel]
  rw [hh] at this
  exact ⟨B,hb,by linarith⟩

lemma Wheel.pick_signed (W : Wheel H e A r) (hf : Finite H)
    (hb : B ∈ planes H e) (hs : sign B = -1) (u v : E) :
    ∃ C ∈ planes H e, ⟪e,u⟫*⟪e,C v⟫ = |⟪e,u⟫| * |⟪e,v⟫| ∧
      0.7 * ‖hor e u‖ * ‖hor e v‖ ≤ ⟪hor e u,hor e (C v)⟫ := by
  obtain ⟨D,hd,he⟩ : ∃ D ∈ planes H e, ⟪e,u⟫*⟪e,D v⟫ = |⟪e,u⟫| * |⟪e,v⟫| := by
    rw [←abs_mul]
    rcases le_total 0 (⟪e,u⟫*⟪e,v⟫) with h|h
    · exact ⟨1,(planes H e).one_mem,by rw [one_app,abs_of_nonneg h]⟩
    · exact ⟨B,hb,by rw [dot_image hb.2,hs,abs_of_nonpos h];ring⟩
  obtain ⟨R,hR,hR'⟩ := W.pick_raw hf (hor_perp W.unit (D v)) (hor_perp W.unit u)
  refine ⟨R * D, (planes H e).mul_mem (rot_planes hR) hd, ?_,?_⟩
  · rw [mul_app,dot_image (rot_fixed hR), hR.2.1,one_mul,he]
  · rw [hor_image hd.2 v,nmap] at hR'
    rwa [hor_image ((planes H e).mul_mem (rot_planes hR) hd).2,mul_app]

lemma First.replace (F : First X x e v t) (hw : x+w ∈ X)
    (hn : ‖w‖ = ‖v‖) (ho : ¬Along e w) : First X x e w t :=
  ⟨F.site,F.unit,F.le,⟨hw,hn.le.trans F.mem.2⟩,ho,
    fun u hu hl => F.near u hu (hl.trans_eq hn)⟩

lemma First.long (F : First X x e v t) (P : System X) (S : Space X s)
    (W : Wheel (G X x t) e A r) (hf : Finite (G X x t)) (hb : B ∈ planes (G X x t) e)
    (hs : sign B = -1) (hn : minus ∉ G X x t) : s < ‖v‖ := by
  have h₀ := S.step F.site F.mem.1 (norm_pos_iff.mp F.pos)
  apply lt_of_le_of_ne h₀
  intro he
  apply P.no_surround S F.site
  intro u hu
  obtain ⟨C,hc,h₁,h₂⟩ := W.pick_signed hf hb hs u v
  have hn' : ‖C v‖ = s := (nmap _ _).trans he.symm
  have hcv := (mem_G.mp hc.1).vec F.mem
  have hcv' : x+s • unitV (C v) ∈ X := by rw [←hn',uv_cancel]; exact hcv.1
  refine ⟨unitV (C v),⟨uv_norm (norm_pos_iff.mp (hn'.trans_gt S.pos)),hcv'⟩,?_⟩
  have h₃ := F.high P W hf hb hs hn
  have h₄ := F.hor_le P W
  have h₅ : 1 ≤ |⟪e,u⟫| + ‖hor e u‖ := by
    have := norm_add_le (⟪e,u⟫ • e) (hor e u)
    rwa [hor_decomp,norm_smul,Real.norm_eq_abs,F.unit,mul_one,hu] at this
  have hh := hor_bin F.unit u (C v)
  rw [h₁] at hh
  have hpt : ‖v‖ ≤ 3*⟪u,C v⟫ := by
    have h₆ := mul_le_mul_of_nonneg_left h₃.le (abs_nonneg ⟪e,u⟫)
    have h₇ := mul_le_mul_of_nonneg_left h₄ (norm_nonneg (hor e u))
    have h₈ := mul_le_mul_of_nonneg_right h₅ (norm_nonneg v)
    linarith only [h₆,h₇,h₈,h₂,hh,mul_nonneg (norm_nonneg v) (norm_nonneg (hor e u))]
  apply le_of_mul_le_mul_left _ F.pos
  rw [mul_one,mul_left_comm,← real_inner_smul_right,← nmap C v,uv_cancel,nmap]
  exact hpt

lemma axial (he : ‖e‖ = 1) (hv : Along e v) (hn : ‖v‖ = s) :
    v = s • e ∨ v = -(s • e) := by
  obtain ⟨r,rfl⟩ := hv
  rw [norm_smul,Real.norm_eq_abs,he,mul_one] at hn
  rw [← hn]
  rcases le_total 0 r with h|h
  · exact Or.inl (by rw [abs_of_nonneg h])
  · exact Or.inr (by rw [abs_of_nonpos h,neg_smul,neg_neg])

lemma First.ax (F : First X x e v t) (S : Space X s) (hl : s < ‖v‖)
    (hb : B ∈ planes (G X x t) e) (hs : sign B = -1) :
    x+s • e ∈ X ∧ x+ -(s • e) ∈ X := by
  obtain ⟨u,hu,he⟩ := S.hit x F.site
  have hlt : ‖u‖ < ‖v‖ := he.trans_lt hl
  have hu' := ((mem_G.mp hb.1) u (hlt.le.trans F.mem.2)).mp hu
  rcases axial F.unit (F.near _ hu hlt) he with h|h
  · rw [h,map_smul,hb.2,hs,neg_one_smul,smul_neg] at hu'
    exact ⟨h ▸ hu,hu'⟩
  · rw [h,map_neg,map_smul,hb.2,hs,neg_one_smul,smul_neg,neg_neg] at hu'
    exact ⟨hu',h ▸ hu⟩

end Crystal
end

/-! ## 16. Why two close squares of equal horizontal radius have to coincide -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

lemma image_unit (A : O) (u : E) : unitV (A u) = A (unitV u) := by
  rw [unitV,nmap,unitV,map_smul]

def bearing (e u : E) := unitV (hor e u)

lemma bearing_unit (h : ¬Along e u) : ‖bearing e u‖ = 1 := uv_norm (hor_ne h)
lemma bearing_perp (he : ‖e‖ = 1) (u : E) : ⟪e,bearing e u⟫ = 0 := unit_hor he u
lemma bearing_map (h : A e = sign A • e) (u : E) :
    bearing e (A u) = A (bearing e u) := by rw [bearing,hor_image h,image_unit];rfl

lemma by_hor (he : ‖e‖ = 1) (ha : ‖hor e u‖ = ‖hor e w‖) :
    ‖w-u‖^2 = (⟪e,u⟫-⟪e,w⟫)^2 +
      (2 - 2*⟪bearing e u,bearing e w⟫)*‖hor e w‖^2 := by
  rw [norm_sub_sq_real,real_inner_comm u w,hor_dot he,ha, bearing,bearing]
  linear_combination -hor_sq he u - hor_sq he w + (‖hor e u‖ + ‖hor e w‖)*ha

lemma rot_z (h : A ∈ rot H e) (u : E) : ⟪e,A u⟫ = ⟪e,u⟫ := by
  rw [dot_image (rot_fixed h),h.2.1,one_mul]

lemma rot_r (h : A ∈ rot H e) (u : E) : ‖hor e (A u)‖ = ‖hor e u‖ := by
  rw [hor_image (rot_fixed h),nmap]

lemma Wheel.other (W : Wheel H e A 0) (hu : ¬Along e u) (hw : ¬Along e w) :
    ∃ C ∈ rot H e, hor e (C w) ≠ hor e w ∧
      0 ≤ ⟪bearing e u,bearing e (C w)⟫ ∧
      ⟪bearing e u,bearing e (C w)⟫^2 + ⟪bearing e u,bearing e w⟫^2 = 1 := by
  have hp := bearing_perp W.unit w
  have hv := bearing_unit hw
  have hd := W.spin.dot_unit hv hp
  have F : Frame e (bearing e w) (A (bearing e w)) :=
    ⟨W.unit,hv,by simpa,hp,W.spin.tangent hp,hd⟩
  have h := F.norm (bearing e u)
  rw [bearing_unit hu,bearing_perp W.unit,real_inner_comm (bearing e u),
    real_inner_comm (bearing e u)] at h
  have ha : bearing e (A w) ≠ bearing e w := by
    rw [bearing_map W.spin.fixed]
    intro eq
    rw [eq,real_inner_self_eq_norm_sq,hv] at hd
    norm_num at hd
  have hb : bearing e (A⁻¹ w) = -(A (bearing e w)) := by
    rw [bearing_map (rot_fixed ((rot H e).inv_mem W.mem))]
    exact eq_neg_of_add_eq_zero_right (by simpa using W.spin.turn _ hp)
  rcases le_total 0 (⟪bearing e u,A (bearing e w)⟫) with h₀|h₀
  · refine ⟨A,W.mem,fun h' => ha (congrArg unitV h'),?_⟩
    rw [bearing_map W.spin.fixed]
    exact ⟨h₀,by linarith⟩
  · refine ⟨A⁻¹,(rot H e).inv_mem W.mem,fun h' => ha ?_,?_⟩
    · have heq := congrArg unitV h'
      change bearing e (A⁻¹ w) = bearing e w at heq
      rw [bearing_map (rot_fixed ((rot H e).inv_mem W.mem))] at heq
      rw [bearing_map W.spin.fixed]
      exact (A.symm.injective (by simpa using heq.symm))
    · rw [hb,inner_neg_right]
      exact ⟨by linarith,by linarith⟩

lemma off_of_hor (he : ‖e‖ = 1) (hp : 0 < ‖hor e u‖) : ¬ Along e u := by
  rintro ⟨r,rfl⟩
  simp [hor,real_inner_smul_right,he] at hp

lemma Along.shadow (h : Along (v-u) (w-u)) (e : E) :
    Along (hor e v-hor e u) (hor e w-hor e u) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  have h' := congrArg (fun a => ⟪e,a⟫) hr
  change ⟪e,w-u⟫ = ⟪e,r • (v-u)⟫ at h'
  rw [inner_sub_right,real_inner_smul_right,inner_sub_right] at h'
  have he : ⟪e,w⟫ = ⟪e,u⟫ + r*(⟪e,v⟫-⟪e,u⟫) := by linarith
  have hw : w = u+r • (v-u) := by rw [←hr,add_sub_cancel]
  unfold hor
  rw [he,hw]
  module

lemma First.close (F : First X x e v t) (P : System X) (S : Space X s)
    (W : Wheel (G X x t) e A 0) (hu : x+u ∈ X)
    (ha : ‖hor e u‖ = ‖hor e v‖)
    (h₁ : (⟪e,u⟫-⟪e,v⟫)^2 + ‖hor e v‖^2 < ‖v‖^2)
    (h₂ : (⟪e,u⟫-⟪e,v⟫)^2 + ‖hor e v‖^2/2 ≤ s^2)
    (hd : 1/2 ≤ ⟪bearing e u,bearing e v⟫) : u = v := by
  by_contra hn
  have hn : u ≠ v := hn
  have hp := norm_pos_iff.mpr (hor_ne F.off)
  have ho := off_of_hor F.unit (ha.symm ▸ hp : 0 < ‖hor e u‖)
  have hh := pow_le_pow_left₀ S.pos.le (S.pair F.mem.1 hu hn.symm) 2
  rw [by_hor F.unit ha] at hh
  have h₃ : ⟪bearing e u,bearing e v⟫ ≤ 3/4 := by
    by_contra! h'
    linarith only [hh,h₂,mul_lt_mul_of_pos_right h' (sq_pos_of_pos hp)]
  obtain ⟨C,hc,hc',hc₀,hc₂⟩ := W.other ho F.off
  have hd' : 1/2 ≤ ⟪bearing e u,bearing e (C v)⟫ := by nlinarith
  have aux (D : O) (hm : D ∈ rot (G X x t) e)
      (hg : 1/2 ≤ ⟪bearing e u,bearing e (D v)⟫)
      (hj : ⟪bearing e u,bearing e (D v)⟫ < 1) :
      ‖D v-u‖ < ‖v‖ ∧ hor e (D v) ≠ hor e u := by
    constructor
    · have he := by_hor F.unit (ha.trans (rot_r hm v).symm)
      rw [rot_z hm,rot_r hm] at he
      have : ‖D v-u‖^2 < ‖v‖^2 := by
        linarith only [he,h₁,mul_le_mul_of_nonneg_right hg (sq_nonneg ‖hor e v‖)]
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
    · intro eq
      have hq : bearing e (D v) = bearing e u := congrArg unitV eq
      rw [hq,real_inner_self_eq_norm_sq,bearing_unit ho] at hj
      norm_num at hj
  obtain ⟨hv,hm⟩ := aux 1 ((rot (G X x t) e).one_mem) hd (by rw [one_app];linarith)
  obtain ⟨hw,hn'⟩ := aux C hc hd' (by nlinarith)
  have hw' := ((mem_G.mp hc.1) _ F.mem.2).mp F.mem.1
  have h := F.line P hu (u := v-u) (w := C v-u) (by simpa [add_assoc] using F.mem.1)
    (by simpa [add_assoc] using hw') hv hw (sub_ne_zero.mpr hn.symm)
  exact hc' (sphere_line (h.shadow e) hm hn' ha (ha.trans (rot_r hc v).symm))

lemma First.bracket (F : First X x e v t) (P : System X) (S : Space X s)
    (W : Wheel (G X x t) e A 0) (hf : Finite (G X x t)) (hu : x+u ∈ X)
    (ha : ‖hor e u‖ = ‖hor e v‖)
    (h₁ : (⟪e,u⟫-⟪e,v⟫)^2 + ‖hor e v‖^2 < ‖v‖^2)
    (h₂ : (⟪e,u⟫-⟪e,v⟫)^2 + ‖hor e v‖^2/2 ≤ s^2) :
    ∃ C ∈ rot (G X x t) e, u = C v := by
  have ho := off_of_hor F.unit (ha.symm ▸ norm_pos_iff.mpr (hor_ne F.off) : 0 < ‖hor e u‖)
  obtain ⟨C,hc,h₃,h₄⟩ := W.pick hf (bearing_unit F.off) (bearing_perp F.unit v)
    (bearing_unit ho) (bearing_perp F.unit u)
  have he := rot_r hc v
  have hu' := ((mem_G.mp hc.1) _ F.mem.2).mp F.mem.1
  have T := F.replace hu' (nmap C v) (off_of_hor F.unit (he.trans_gt (norm_pos_iff.mpr (hor_ne F.off))))
  refine ⟨C,hc,T.close P S W hu (ha.trans he.symm) ?_ ?_ ?_⟩
  · rwa [he,rot_z hc,nmap]
  · rwa [he,rot_z hc]
  · rw [bearing_map (rot_fixed hc)]
    nlinarith

end Crystal
end

/-! ## 17. The two squares have heights ±s/2 and give an impossible distance shell -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

lemma len (hs : 0 ≤ s) (he : ‖e‖ = 1) : ‖s • e‖ = s := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,he,mul_one]

lemma Along.add (h : Along e u) (k : Along e v) : Along e (u+v) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := k
  exact ⟨r+s,(add_smul _ _ _).symm⟩

lemma Along.neg (h : Along e u) : Along e (-u) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨-r,(neg_smul _ _).symm⟩

lemma First.axial_bound (F : First X x e v t) (P : System X) (S : Space X s)
    (hl : s < ‖v‖) (hy : x+s • e ∈ X) : 2*⟪e,v⟫ ≤ s := by
  have hs := len S.pos.le F.unit
  have hh : ‖v‖ ≤ ‖v-s • e‖ := by
    by_contra! h
    have h₁ := F.line P hy (u := -(s • e)) (w := v-s • e) (by simpa using F.site)
      (by simpa [add_assoc] using F.mem.1) (by rwa [norm_neg,hs]) h
      (neg_ne_zero.mpr (norm_pos_iff.mp (hs.trans_gt S.pos)))
    have := (along_scalar s e).add ((along_scalar s e).neg.trans h₁)
    exact F.off (by simpa using this)
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [norm_sub_sq_real,hs,real_inner_smul_right,real_inner_comm e v] at hh'
  exact le_of_mul_le_mul_left (by linarith) S.pos

lemma First.exchange (F : First X x e v t) (P : System X) (S : Space X s)
    (hl : s < ‖v‖) (hy : x+s • e ∈ X) (hb : B ∈ planes (G X x t) e) (hs : sign B = -1) :
    ∃ C : O, Match X x (x+s • e) t C ∧ C e = -e := by
  obtain ⟨D,hD⟩ := P.same (x+s • e) hy x F.site
  have hD' := hD.mono F.le
  have h₁ := len S.pos.le F.unit
  have h₂ : ‖D (-(s • e))‖ < ‖v‖ := by rwa [nmap,norm_neg,h₁]
  have h₃ := F.near _ ((hD' _ (by rw [norm_neg,h₁];exact hl.le.trans F.mem.2)).mp
    (by simpa using F.site)) h₂
  have h₄ := h₃.trans (((along_scalar s e).neg.map D).symm
    (norm_pos_iff.mp (by rw [nmap,norm_neg,h₁];exact S.pos)))
  suffices ∃ C : O, Match X (x+s • e) x t C ∧ C e = -e by
    obtain ⟨C,hc,hc'⟩ := this
    exact ⟨C⁻¹,hc.rev,C.injective (by simp [hc'])⟩
  rcases h₄.eq_sign F.unit (by simpa using F.unit) with he|he
  · exact ⟨B*D,hD'.trans (mem_G.mp hb.1),by rw [mul_app,he,hb.2,hs,neg_one_smul]⟩
  · exact ⟨D,hD',he⟩

lemma First.top (F : First X x e v t) (P : System X) (S : Space X s)
    (W : Wheel (G X x t) e A 0) (hf : Finite (G X x t)) (hb : B ∈ planes (G X x t) e)
    (hs : sign B = -1) (hn : minus ∉ G X x t) (hp : 0 ≤ ⟪e,v⟫) : 2*⟪e,v⟫ = s := by
  have hl := F.long P S W hf hb hs hn
  have hy := (F.ax S hl hb hs).1
  have h := F.high P W hf hb hs hn
  rw [abs_of_nonneg hp] at h
  have h₀ := F.axial_bound P S hl hy
  obtain ⟨C,hc,he⟩ := F.exchange P S hl hy hb hs
  have ha : ⟪e,s • e + C v⟫ = s-⟪e,v⟫ := by
    have hh := C.inner_map_map e v
    rw [he,inner_neg_left] at hh
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,F.unit]
    linarith
  have hr : ‖hor e (s • e + C v)‖ = ‖hor e v‖ := by
    have hu : hor e (s • e + C v) = C (hor e v) := by
      rw [hor,ha,hor,map_sub,map_smul,he]
      module
    rw [hu,nmap]
  have hu : x+(s • e + C v) ∈ X := by
    rw [←add_assoc]
    exact (hc v F.mem.2).mp F.mem.1
  have hp' := F.pos
  obtain ⟨R,hR,hR'⟩ := F.bracket P S W hf hu hr (by
    rw [ha,hor_sq F.unit]
    nlinarith [mul_pos S.pos (sub_pos.mpr (hl.trans h))]) (by
    rw [ha,hor_sq F.unit]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr h₀)])
  rw [hR',rot_z hR] at ha
  linarith

structure Stage (X : Set E) (x e : E) (s t : ℝ) (A B : O) : Prop where
  P : System X
  S : Space X s
  W : Wheel (G X x t) e A 0
  hf : Finite (G X x t)
  hb : B ∈ planes (G X x t) e
  hs : sign B = -1
  hn : minus ∉ G X x t

variable (T : Stage X x e s t A B)
include T

lemma Stage.longer (F : First X x e v t) : s < ‖v‖ :=
  F.long T.P T.S T.W T.hf T.hb T.hs T.hn

lemma Stage.sign (F : First X x e v t) : 2*⟪e,v⟫ = s ∨ 2*⟪e,v⟫ = -s := by
  rcases le_total 0 ⟪e,v⟫ with h|h
  · exact Or.inl (F.top T.P T.S T.W T.hf T.hb T.hs T.hn h)
  have h₁ := hor_ne F.off
  have h₂ : ¬Along e (B v) := off_of_hor F.unit (by
    rw [hor_image T.hb.2,nmap];exact norm_pos_iff.mpr h₁)
  have F' := F.replace (((mem_G.mp T.hb.1) v F.mem.2).mp F.mem.1) (nmap B v) h₂
  have ha := F'.top T.P T.S T.W T.hf T.hb T.hs T.hn
    (by rw [dot_image T.hb.2,T.hs];linarith)
  rw [dot_image T.hb.2,T.hs] at ha
  right
  linarith

lemma Stage.gap (F : First X x e v t) : 2*‖v‖ < 3*s := by
  have ht := F.high T.P T.W T.hf T.hb T.hs T.hn
  have := T.S.pos
  rcases Stage.sign T F with h|h <;> rcases abs_cases ⟪e,v⟫ with h'|h' <;> linarith

lemma Stage.all (F : First X x e v t) (hu : x+u ∈ X) (he : ‖u‖ = ‖v‖) :
    First X x e u t := by
  obtain ⟨hy,hz⟩ := F.ax T.S (Stage.longer T F) T.hb T.hs
  have hl := Stage.longer T F
  have hg := Stage.gap T F
  have ha := len T.S.pos.le F.unit
  have aux : ‖‖v‖ • e - s • e‖ < s := by
    rw [← sub_smul,len (sub_nonneg.mpr hl.le) F.unit]
    linarith
  refine F.replace hu he fun h => ?_
  rcases axial F.unit h he with h|h
  · have h' := T.S.pair hu hy (by intro hh;rw [hh,ha] at he;linarith)
    rw [h] at h'
    exact aux.not_ge h'
  · have h' := T.S.pair hu hz (by intro hh;rw [hh,norm_neg,ha] at he;linarith)
    rw [h,neg_sub_neg,norm_sub_rev] at h'
    exact aux.not_ge h'

lemma Stage.unique (F : First X x e v t) (hu : x+u ∈ X)
    (he : ‖u‖ = ‖v‖) (hd : ⟪e,u⟫ = ⟪e,v⟫) :
    ∃ C ∈ rot (G X x t) e, u = C v := by
  have ha : ‖hor e u‖ = ‖hor e v‖ := by
    have hh : ‖hor e u‖^2 = ‖hor e v‖^2 := by rw [hor_sq F.unit,hor_sq F.unit,he,hd]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  have hh := Stage.gap T F
  have hh' : ⟪e,v⟫^2 = s^2/4 := by
    rcases Stage.sign T F with h|h <;> nlinarith [congrArg (fun z : ℝ => z^2) h]
  have hsp := T.S.pos
  apply F.bracket T.P T.S T.W T.hf hu ha
  · rw [hd,hor_sq F.unit,hh']
    nlinarith
  · rw [hd,hor_sq F.unit,hh']
    nlinarith [F.pos]

lemma Stage.no_pair (F : First X x e v t) (hu : x+u ∈ X) (he : ‖u‖ = ‖v‖) :
    ‖u-v‖ ≠ s := by
  intro hd
  have hs := T.S.pos
  have hl := Stage.longer T F
  have F' := Stage.all T F hu he
  by_cases hh : ⟪e,u⟫ = ⟪e,v⟫
  · obtain ⟨C,hc,rfl⟩ := Stage.unique T F hu he hh
    have hsp := spin_of F.unit (bearing_unit F.off) (bearing_perp F.unit v) (rot_fixed hc)
    have hq : -1 < ⟪bearing e v,C (bearing e v)⟫ := by
      by_contra! h'
      have hd' := hsp.shift F.unit v
      rw [hc.2.1,hd] at hd'
      linarith only [hd',pow_lt_pow_left₀ hl hs.le (by decide : 2 ≠ 0),
        F.radial T.P T.W, mul_le_mul_of_nonneg_right h' (sq_nonneg ‖hor e v‖),sq_nonneg ‖hor e v‖]
    have hc₀ : C ≠ 1 := by intro h;rw [h,one_app,sub_self,norm_zero] at hd;linarith
    have hm := F.disp T.P hc.1 (hsp.moving F.unit hc.2.1 hc₀ F.off hq)
    exact hl.not_ge (hm.trans_eq hd)
  have h₁ : ⟪e,u⟫ = -⟪e,v⟫ ∧ (⟪e,u⟫-⟪e,v⟫)^2 = s^2 := by
    rcases Stage.sign T F with h|h <;> rcases Stage.sign T F' with h'|h' <;>
      first | exact (hh (by linarith)).elim | constructor <;> nlinarith
  have hz := hor_sq F.unit (u-v)
  rw [hd,inner_sub_right,h₁.2,sub_self,sq_eq_zero_iff,norm_eq_zero] at hz
  have ha : bearing e u = bearing e v := by
    apply congrArg unitV
    rw [hor,inner_sub_right,sub_smul] at hz
    rw [hor,hor]
    exact sub_eq_zero.mp (by linear_combination (norm := module) hz)
  obtain ⟨D,hD,hD',q,hq,h⟩ := T.W.flip T.hf T.hb T.hs
  have hu' := ((mem_G.mp hD) u F'.mem.2).mp hu
  obtain ⟨C,hc,hc'⟩ := Stage.unique T F hu' ((nmap D u).trans he)
    (by rw [dot_image h.fixed,hD',h₁.1];ring)
  have hk := congrArg (bearing e) hc'
  rw [bearing_map (rot_fixed hc),bearing_map h.fixed,ha] at hk
  have hi := h.dot_unit (bearing_unit F.off) (bearing_perp F.unit v)
  rw [hk] at hi
  have : C = 1 := by
    by_contra hc₀
    linarith [F.rot_dot T.P (bearing_unit F.off) (bearing_perp F.unit v) hc hc₀]
  rw [this,one_app,real_inner_self_eq_norm_sq,bearing_unit F.off,one_pow] at hi
  exact T.hn (T.W.reflect hD hD' (hi.symm ▸ h))

lemma Stage.absurd (F : First X x e v t) : False := by
  obtain ⟨hy,hz⟩ := F.ax T.S (Stage.longer T F) T.hb T.hs
  have h₀ := len T.S.pos.le F.unit
  obtain ⟨w,hw,hw',hd⟩ : ∃ w, x+w ∈ X ∧ ‖w‖ = s ∧ ‖w-v‖ = ‖v‖ := by
    rcases Stage.sign T F with h|h
    · refine ⟨_,hy,h₀,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
      rw [norm_sub_sq_real,h₀,real_inner_smul_left]
      linear_combination -s*h
    · refine ⟨_,hz,by rw [norm_neg,h₀],(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
      rw [norm_sub_sq_real,norm_neg,h₀,inner_neg_left,real_inner_smul_left]
      linear_combination s*h
  obtain ⟨C,hC⟩ := T.P.same (x+v) F.mem.1 x F.site
  have hl := F.mem.2.trans F.le
  have h₁ := (hC (-v) (by rwa [norm_neg])).mp (by simpa using F.site)
  have h₂ := (hC (w-v) (by rwa [hd])).mp (by simpa [add_assoc] using hw)
  have F' := Stage.all T F h₁ (by rw [nmap,norm_neg])
  apply Stage.no_pair T F' h₂ (by rw [nmap,nmap,hd,norm_neg])
  rw [←map_sub,sub_neg_eq_add,sub_add_cancel,nmap,hw']

end Crystal
end

/-! ## 18. The remaining symmetry chain forces a gap longer than b between components -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

lemma System.height2 (P : System X) (S : Space X s) (hx : x ∈ X) :
    height (G X x 2) ≤ 3 := by
  by_contra! hh
  have h₄ : 4 ≤ height (G X x 2) := hh
  have hw := P.wide2 x
  have hf := P.finiteG hw
  obtain ⟨e,he,hl⟩ := P.line_axis S hx (t := 2) (by linarith [P.spacing_le S])
  obtain ⟨v,F⟩ := P.first hx hw (by norm_num [L,b,eps]) he
  obtain ⟨A,r,W⟩ := F.wheel P hf hl h₄
  obtain ⟨B,hb,hs⟩ := (F.big P hf hl h₄).2
  have hn := P.no_minus hx
  rcases W.angle with h|h
  · subst r
    exact Stage.absurd ⟨P,S,W,hf,hb,hs,hn⟩ F
  · have hh' := F.high P W hf hb hs hn
    have hrad := F.radial P W
    rw [h,hor_sq he] at hrad
    nlinarith [sq_abs ⟪e,v⟫,F.pos]

lemma System.last (P : System X) (S : Space X s) (hx : x ∈ X) :
    G X x 2 = G X x (2+b) ∧ height (G X x 2) = 3 ∧
    height (G X x L) = 0 ∧ G X x 2 < G X x b :=
  P.final_chain hx (P.finiteG (P.wide2 _)) (P.height2 S hx)

lemma System.breaks (P : System X) (S : Space X s) :
    ∃ x ∈ X, ∃ y ∈ X, dist y x ≤ 2 ∧ ¬Path X b x y := by
  by_contra! h
  have hd : Dense X b (2+b) := by
    intro x hx y hy
    refine ⟨y,?_,by norm_num [b,eps]⟩
    induction P.path hx hy with
    | start => exact .start hx
    | step h' hz hd ih => exact (ih h'.mem).trans (h _ h'.mem _ hz hd)
  obtain ⟨x,hx⟩ := P.nonempty
  have hl := P.drop (by norm_num : (0:ℝ) ≤ 2) (by norm_num [b,eps] : 0 ≤ b)
    (by norm_num [L,b,eps]) hx hd
  exact hl.ne (P.last S hx).1.symm

structure Gap (X : Set E) (x y : E) (d : ℝ) : Prop where
  left : x ∈ X
  right : y ∈ X
  len : dist y x = d
  low : b < d
  high : d ≤ 2
  cut : ¬Path X b x y
  near : ∀ z ∈ X, ∀ w ∈ X, dist w z < d → Path X b z w

lemma System.bridge (P : System X) (S : Space X s) : ∃ x y d, Gap X x y d := by
  obtain ⟨p,hp,q,hq,hd,hn⟩ := P.breaks S
  let D := {d : ℝ | d ≤ 2 ∧ ∃ x ∈ X, ∃ y ∈ X, dist y x = d ∧ ¬Path X b x y}
  have hf : D.Finite := by
    apply ((P.fv p 2).image norm).subset
    rintro d ⟨hl,x,hx,y,hy,rfl,_⟩
    obtain ⟨A,ha⟩ := P.same x hx p hp
    rw [dist_eq_norm] at *
    exact ⟨A (y-x),⟨(ha _ (by norm_num [L,b,eps];linarith)).mp (by simpa using hy),
      by rwa [nmap]⟩,nmap _ _⟩
  obtain ⟨d,⟨hl,x,hx,y,hy,he,hc⟩,hm⟩ := hf.isCompact.exists_isMinOn
    ⟨_,hd,p,hp,q,hq,rfl,hn⟩ continuous_id.continuousOn
  refine ⟨x,y,d,hx,hy,he,?_,hl,hc,?_⟩
  · exact lt_of_not_ge fun hk => hc ((Path.start hx).step hy (he.le.trans hk))
  · intro z hz w hw ht
    by_contra hn'
    exact ht.not_ge (hm (show dist w z ∈ D from ⟨ht.le.trans hl,z,hz,w,hw,rfl,hn'⟩))

lemma Gap.rev (h : Gap X x y d) : Gap X y x d :=
  ⟨h.right,h.left,(dist_comm _ _).trans h.len,h.low,h.high,fun k => h.cut k.rev,h.near⟩

lemma Gap.pos (h : Gap X x y d) : 0 < d := (by norm_num [b,eps] : 0 < b).trans h.low

lemma Gap.axis (h : Gap X x y d) : ∃ e : E, ‖e‖ = 1 ∧ y-x = d • e := by
  have hd := h.len
  rw [dist_eq_norm] at hd
  exact ⟨unitV (y-x),uv_norm (norm_pos_iff.mp (hd.trans_gt h.pos)),by rw [←hd,uv_cancel]⟩

lemma Gap.proj (h : Gap X x y d) (he : y-x = d • e) (hv : d ≤ dist y (x+v)) :
    2*d*⟪e,v⟫ ≤ ‖v‖^2 := by
  have hd := h.len
  have hh := pow_le_pow_left₀ h.pos.le hv 2
  rw [dist_eq_norm,he] at hd
  rw [dist_eq_norm,←sub_sub,he,norm_sub_sq_real,hd,real_inner_smul_left] at hh
  linarith

structure Face (X : Set E) (x e : E) (d : ℝ) : Prop where
  site : x ∈ X
  unit : ‖e‖ = 1
  low : b < d
  high : d ≤ 2
  tilt : ∀ v, x+v ∈ X → ‖v‖ < d → 2*d*⟪e,v⟫ ≤ ‖v‖^2

lemma Gap.face (h : Gap X x y d) (hu : ‖e‖ = 1) (he : y-x = d • e) :
    Face X x e d := by
  refine ⟨h.left,hu,h.low,h.high,fun v hv hn => h.proj he ?_⟩
  by_contra! hl
  exact h.cut ((h.near _ h.left _ hv (by simpa [dist_eq_norm] using hn)).trans
    (h.near _ hv _ h.right hl))

structure Spot (X : Set E) (x e : E) (d : ℝ) (u : E) (t : ℝ) (v : E) : Prop where
  site : x+v ∈ X
  side : 2*d*⟪e,v⟫ ≤ ‖v‖^2
  hit : ‖v-t • u‖^2 - d*⟪e,v⟫ < eps

lemma Gap.spot (h : Gap X x y d) (he : y-x = d • e) (hp : ⟪e,u⟫ = 0)
    (hz : z ∈ X) (hv : d ≤ dist y z)
    (hh : dist z ((1/2:ℝ) • (x+y) + t • u) ≤ 1) :
    Spot X x e d u t (z-x) := by
  refine ⟨by simpa using hz,h.proj he (by simpa using hv),?_⟩
  have h₁ := pow_le_pow_left₀ dist_nonneg hh 2
  have h₂ : z - ((1/2:ℝ) • (x+y) + t • u) = z-x - t • u - (1/2:ℝ) • (d • e) := by
    rw [←he];module
  have h₃ := h.len
  rw [dist_eq_norm,he] at h₃
  rw [dist_eq_norm,h₂,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
    h₃,real_inner_smul_right,real_inner_comm (d • e),real_inner_smul_left,
    inner_sub_right,real_inner_smul_right,hp] at h₁
  have h₄ := h.low
  unfold b at h₄
  linarith [sq_nonneg (d-2)]

lemma Gap.spots (h : Gap X x y d) (P : System X) (he : y-x = d • e) (hp : ⟪e,u⟫ = 0)
    (t : ℝ) : (∃ v, Spot X x e d u t v) ∨ (∃ v, Spot X y (-e) d u t v) := by
  obtain ⟨z,hz,hh⟩ := P.cover ((1/2:ℝ) • (x+y) + t • u)
  rcases le_or_gt d (dist y z) with hv|hv
  · exact Or.inl ⟨_,h.spot he hp hz hv hh⟩
  have hw : d ≤ dist x z := by
    by_contra! h'
    exact h.cut ((h.near _ hz _ h.left h').rev.trans (h.near _ hz _ h.right hv))
  exact Or.inr ⟨_,h.rev.spot (by rw [smul_neg,←he,neg_sub]) (by rw [inner_neg_left,hp,neg_zero])
    hz hw (by rwa [add_comm y x])⟩

end Crystal
end

/-! ## 19. Three transverse tests near a gap give two independent very short steps -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

lemma Spot.size (h : Spot X x e d u t v) (hu : ‖u‖ = 1) (ht : 0.00001 ≤ t) :
    0.49*t < ‖v‖ ∧ ‖v‖ < 4*t := by
  have ha := h.hit
  have hb := h.side
  have hc := norm_sub_norm_le v (t • u)
  have hd := norm_sub_norm_le (t • u) v
  rw [norm_sub_rev] at hd
  rw [len (by linarith : 0 ≤ t) hu] at hc hd
  unfold eps at ha
  constructor
  · by_contra! hn
    have h₀ : 0.51*t ≤ ‖v-t • u‖ := by linarith
    nlinarith [norm_nonneg v]
  · by_contra! hn
    have h₀ : 0.75*‖v‖ ≤ ‖v-t • u‖ := by linarith
    nlinarith [norm_nonneg v]

lemma Gap.scale (h : Gap X x y d) (P : System X) (ht : 0.00001 ≤ t) (hl : t ≤ 0.01)
    (hz : z ∈ X) : ∃ v : E, z+v ∈ X ∧ 0.49*t < ‖v‖ ∧ ‖v‖ < 4*t := by
  obtain ⟨e,he,he'⟩ := h.axis
  obtain ⟨u,hu,hp,_⟩ := perp e e
  rw [real_inner_comm e u] at hp
  have aux (w a : E) (hw : w ∈ X) (hh : ∃ v, Spot X w a d u t v) :
      ∃ v : E, z+v ∈ X ∧ 0.49*t < ‖v‖ ∧ ‖v‖ < 4*t := by
    obtain ⟨v,hv⟩ := hh
    obtain ⟨C,hC⟩ := P.same w hw z hz
    have hk := hv.size hu ht
    refine ⟨C v,(hC _ (by unfold L b eps;linarith [hk.2])).mp hv.site,?_⟩
    rwa [nmap]
  exact (h.spots P he' hp t).elim (aux x e h.left) (aux y (-e) h.right)

def Twin (X : Set E) (x : E) :=
  ∃ v w : E, x+v ∈ X ∧ x+w ∈ X ∧ ‖v‖ ≤ 0.0008 ∧ ‖w‖ ≤ 0.0008 ∧ ⟪v,w⟫ < 0

lemma Twin.transfer (h : Twin X x) (P : System X) (hx : x ∈ X) (hy : y ∈ X) :
    Twin X y := by
  obtain ⟨v,w,hv,hw,hv',hw',hd⟩ := h
  obtain ⟨A,ha⟩ := P.same x hx y hy
  exact ⟨A v,A w,(ha _ (by unfold L b eps;linarith)).mp hv,
    (ha _ (by unfold L b eps;linarith)).mp hw,by rwa [nmap],by rwa [nmap],
    by rwa [A.inner_map_map]⟩

lemma Gap.twin (h : Gap X x y d) (P : System X) (hn : ¬Wide X x 0.05) : Twin X x := by
  obtain ⟨v,hv,hv₁,hv₂⟩ := h.scale P (t := 0.00001) le_rfl (by norm_num) h.left
  obtain ⟨w,hw,hw₁,hw₂⟩ := h.scale P (t := 0.0001) (by norm_num) (by norm_num) h.left
  have hl : Along v w := by
    by_contra hh
    exact hn ⟨v,⟨hv,by linarith⟩,norm_pos_iff.mp (by linarith),w,⟨hw,by linarith⟩,hh⟩
  obtain ⟨r,rfl⟩ := hl
  rw [norm_smul,Real.norm_eq_abs] at hw₁ hw₂
  rcases lt_or_ge r 0 with hr|hr
  · exact ⟨v,r • v,hv,hw,by linarith,by rw [norm_smul,Real.norm_eq_abs]; linarith,by
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      exact mul_neg_of_neg_of_pos hr (sq_pos_of_pos (by linarith))⟩
  rw [abs_of_nonneg hr] at hw₁ hw₂
  have h₁ : r > 1 := by by_contra! hh;nlinarith [norm_nonneg v]
  have hu : Twin X (x+v) := by
    refine ⟨-v,r • v-v,by simpa using h.left,by simpa [add_assoc] using hw,
      by rw [norm_neg];linarith,?_,?_⟩
    · have := norm_sub_le (r • v) v
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at this
      linarith
    · rw [inner_neg_left,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
      linarith [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos (by linarith : 0 < ‖v‖))]
  exact hu.transfer P hv h.left

structure Rail (X : Set E) (x e : E) (d : ℝ) (a : E) : Prop where
  unit : ‖a‖ = 1
  flat : |d*⟪e,a⟫| ≤ 0.0004
  line : ∀ v, x+v ∈ X → ‖v‖ ≤ 0.05 → Along a v

lemma Face.rail (F : Face X x e d) (h : Twin X x) (hn : ¬Wide X x 0.05) :
    ∃ a, Rail X x e d a := by
  obtain ⟨v,w,hv,hw,hv',hw',hd⟩ := h
  have hv₀ : v ≠ 0 := by intro h; simp [h] at hd
  have hw₀ : w ≠ 0 := by intro h; simp [h] at hd
  have h₁ : ∀ u, x+u ∈ X → ‖u‖ ≤ 0.05 → Along (unitV v) u := by
    intro u hu hu'
    apply (show Along (unitV v) v from ⟨‖v‖,(uv_cancel _).symm⟩).trans
    by_contra hk
    exact hn ⟨v,⟨hv,by linarith⟩,hv₀,u,⟨hu,hu'⟩,hk⟩
  have h₂ : unitV w = -unitV v := by
    have hh := (h₁ w hw (by linarith)).trans (show Along w (unitV w) from along_scalar _ _)
    apply (hh.eq_sign (uv_norm hv₀) (uv_norm hw₀)).resolve_left
    intro he
    have hj : ⟪v,w⟫ = ‖v‖*‖w‖ := by
      conv_lhs => rw [← uv_cancel v,← uv_cancel w]
      rw [he,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,uv_norm hv₀]
      ring
    linarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  have aux (u : E) (hu : x+u ∈ X) (hu' : ‖u‖ ≤ 0.0008) (hu₀ : u ≠ 0) :
      d*⟪e,unitV u⟫ ≤ 0.0004 := by
    have hh := F.tilt u hu (by have := F.low;unfold b eps at this;linarith)
    have hk : ⟪e,u⟫ = ‖u‖*⟪e,unitV u⟫ := by rw [← real_inner_smul_right,uv_cancel]
    rw [hk] at hh
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu₀)
    linarith only [hh,mul_le_mul_of_nonneg_left hu' (norm_nonneg u)]
  have := aux w hw hw' hw₀
  rw [h₂,inner_neg_right] at this
  exact ⟨_,uv_norm hv₀,abs_le.mpr ⟨by linarith,aux v hv hv' hv₀⟩,h₁⟩

lemma small_inner (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) : |⟪a,c⟫| ≤ 1 := by
  have h := real_inner_le_norm a c
  have h' := real_inner_le_norm (-a) c
  rw [inner_neg_left,norm_neg,ha,hc] at h'
  rw [ha,hc] at h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma dodge (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪e,u⟫ = 0 ∧ |⟪u,v⟫| ≤ 0.8 ∧ |⟪u,w⟫| ≤ 0.8 := by
  obtain ⟨a,ha,hp,hq⟩ := perp e v
  rw [real_inner_comm e] at hp
  obtain ⟨c,F⟩ := frame_of he ha hp
  obtain ⟨h₁,h₂⟩ := abs_le.mp (small_inner ha hw)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (small_inner F.hc hw)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (small_inner F.hc hv)
  obtain ⟨r,hr,hd⟩ : ∃ r : ℝ, (r = 0.6 ∨ r = -0.6) ∧
      |0.8*⟪a,w⟫ + r*⟪c,w⟫| ≤ 0.8 := by
    rcases le_total 0 ⟪a,w⟫ with h|h <;> rcases le_total 0 ⟪c,w⟫ with k|k
    · exact ⟨_,Or.inr rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨_,Or.inl rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨_,Or.inl rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨_,Or.inr rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨(0.8:ℝ) • a+r • c,?_,?_,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,F.hac,norm_smul,
      norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,F.ha,F.hc]
    rcases hr with h|h <;> norm_num [h]
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hp,F.hec];ring
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hq]
    rcases hr with h|h <;> rw [h] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rwa [inner_add_left,real_inner_smul_left,real_inner_smul_left]

lemma Rail.miss (h : Rail X x e d a) (hu : ‖u‖ = 1) (ha : |⟪u,a⟫| ≤ 0.8)
    (hv : Spot X x e d u 0.01 v) : False := by
  have hl := (hv.size hu (by norm_num)).2
  obtain ⟨r,hr⟩ := h.line v hv.site (by linarith)
  have h₁ := (le_abs_self (d*⟪e,v⟫)).trans (show |d*⟪e,v⟫| ≤ ‖v‖*0.0004 by
    rw [hr,norm_smul,h.unit,mul_one,Real.norm_eq_abs,real_inner_smul_right,mul_left_comm,
      abs_mul]
    exact mul_le_mul_of_nonneg_left h.flat (abs_nonneg r))
  have h₂ := (le_abs_self ⟪v,u⟫).trans (show |⟪v,u⟫| ≤ ‖v‖*0.8 by
    rw [hr,norm_smul,h.unit,mul_one,Real.norm_eq_abs,real_inner_comm u,real_inner_smul_right,
      abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have h₃ := hv.hit
  rw [norm_sub_sq_real,real_inner_smul_right,len (by norm_num : (0:ℝ) ≤ 0.01) hu] at h₃
  unfold eps at h₃
  linarith only [hl,h₁,h₂,h₃,sq_nonneg (‖v‖-0.008)]

lemma Gap.wide (h : Gap X x y d) (P : System X) (hz : z ∈ X) : Wide X z 0.05 := by
  by_contra hn
  have aux (w : E) (hw : w ∈ X) : ¬Wide X w 0.05 := by
    obtain ⟨A,ha⟩ := P.same w hw z hz
    exact fun hk => hn (hk.map (ha.mono (by norm_num [L,b,eps])))
  obtain ⟨e,he,he'⟩ := h.axis
  have hf := h.face he he'
  have hg := h.rev.face (e := -e) (by rwa [norm_neg]) (by rw [smul_neg,←he',neg_sub])
  have ht := h.twin P (aux x h.left)
  obtain ⟨v,hv⟩ := hf.rail ht (aux x h.left)
  obtain ⟨w,hw⟩ := hg.rail (ht.transfer P h.left h.right) (aux y h.right)
  obtain ⟨u,hu,hp,hv',hw'⟩ := dodge he hv.unit hw.unit
  rcases h.spots P he' hp 0.01 with ⟨v,hq⟩|⟨v,hq⟩
  · exact hv.miss hu hv' hq
  · exact hw.miss hu hw' hq

lemma System.wide_small (P : System X) (S : Space X s) (hx : x ∈ X) :
    Wide X x 0.05 := by
  obtain ⟨p,q,d,h⟩ := P.bridge S
  exact h.wide P hx

lemma System.tiny (P : System X) (S : Space X s) : s ≤ 0.05 := by
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨v,hv,hv₀,_⟩ := P.wide_small S hx
  exact (S.step hx hv.1 hv₀).trans hv.2

end Crystal
end

/-! ## 20. The gap forces the nearest directions into a plane of reflection -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

variable {f : E}

lemma Face.pos (F : Face X x f d) : 1.99 < d := (by norm_num [b,eps] : 1.99 < b).trans F.low

lemma Face.dot (F : Face X x f d) (hv : x+v ∈ X) (hl : ‖v‖ ≤ 0.1) :
    ⟪f,v⟫ ≤ 0.03*‖v‖ := by
  have hh := F.tilt v hv (by linarith [F.pos])
  apply le_of_mul_le_mul_left _ (by linarith [F.pos] : 0 < 2*d)
  linarith only [hh,mul_le_mul_of_nonneg_right hl (norm_nonneg v),
    mul_le_mul_of_nonneg_right F.pos.le (norm_nonneg v),norm_nonneg v]

structure Rim (X : Set E) (x f : E) (d : ℝ) (e : E) (s : ℝ) (A B : O) (r : ℝ) : Prop where
  P : System X
  S : Space X s
  face : Face X x f d
  W : Wheel (G X x b) e A r
  hf : Finite (G X x b)
  hb : B ∈ planes (G X x b) e
  hs : sign B = -1

variable (T : Rim X x f d e s A B r)
include T

lemma Rim.low (F : First X x e v b) : ‖v‖ ≤ 0.05 := by
  obtain ⟨w,hw,hn⟩ := (T.P.wide_small T.S F.site).off F.unit
  exact (le_of_not_gt fun hh => hn (F.near w hw.1 hh)).trans hw.2

lemma Rim.leaning (F : First X x e v b) :
    ‖hor e f‖ ≤ 0.07 ∧ 0.99 < |⟪e,f⟫| ∧ |⟪e,v⟫| < 0.1*‖v‖ := by
  obtain ⟨C,hc,h₁,h₂⟩ := T.W.pick_signed T.hf T.hb T.hs f v
  have h₃ := T.face.dot (((mem_G.mp hc.1) v F.mem.2).mp F.mem.1) (by
    rw [nmap];linarith [T.low F])
  rw [nmap] at h₃
  rw [hor_bin F.unit,h₁] at h₂
  have h₄ := mul_le_mul_of_nonneg_left (F.hor_le T.P T.W)
    (show 0 ≤ 0.7 * ‖hor e f‖ by positivity)
  have h₅ : ‖hor e f‖ ≤ 0.07 := by
    apply le_of_mul_le_mul_right _ F.pos
    linarith only [h₂,h₃,h₄,F.pos,mul_nonneg (abs_nonneg ⟪e,f⟫) (abs_nonneg ⟪e,v⟫)]
  have h₆ := hor_sq F.unit f
  rw [T.face.unit] at h₆
  have h₇ : 0.99 < |⟪e,f⟫| := by
    nlinarith [norm_nonneg (hor e f),abs_nonneg ⟪e,f⟫,sq_abs ⟪e,f⟫]
  refine ⟨h₅,h₇,?_⟩
  linarith only [h₂,h₃,F.pos,mul_le_mul_of_nonneg_right h₇.le (abs_nonneg ⟪e,v⟫),
    mul_nonneg (show 0 ≤ 0.7 * ‖hor e f‖ by positivity) (norm_nonneg (hor e v))]

lemma Rim.no_axis (F : First X x e v b) (hw : x+w ∈ X) (hn : ‖w‖ = s) :
    ¬Along e w := by
  intro ha
  have hl := T.P.tiny T.S
  have hg : s ≤ b := by unfold b eps;linarith
  have hb := ((mem_G.mp T.hb.1) w (hn.le.trans hg)).mp hw
  have h₁ := T.face.dot hw (by linarith)
  have h₂ := T.face.dot hb (by rw [nmap];linarith)
  have hs := T.S.pos
  rw [nmap,hn] at h₂
  rw [hn] at h₁
  have hh := (T.leaning F).2.1
  rw [real_inner_comm f e] at hh
  obtain ⟨h₃,h₄⟩ : -0.03 ≤ ⟪f,e⟫ ∧ ⟪f,e⟫ ≤ 0.03 := by
    rcases axial F.unit ha hn with hw'|hw'
    · rw [hw',real_inner_smul_right] at h₁
      rw [hw',map_smul,T.hb.2,T.hs,neg_one_smul,real_inner_smul_right,inner_neg_right] at h₂
      exact ⟨le_of_mul_le_mul_left (by linarith) hs,le_of_mul_le_mul_left (by linarith) hs⟩
    · rw [hw',inner_neg_right,real_inner_smul_right] at h₁
      rw [hw',map_neg,map_smul,T.hb.2,T.hs,neg_one_smul,smul_neg,neg_neg,real_inner_smul_right] at h₂
      exact ⟨le_of_mul_le_mul_left (by linarith) hs,le_of_mul_le_mul_left (by linarith) hs⟩
  exact hh.not_ge (le_trans (abs_le.mpr ⟨h₃,h₄⟩) (by norm_num))

lemma Rim.nearest (F : First X x e v b) : ‖v‖ = s := by
  obtain ⟨w,hw,hn⟩ := T.S.hit x F.site
  exact le_antisymm (le_of_not_gt fun h => T.no_axis F hw hn (F.near _ hw (hn.trans_lt h)))
    (T.S.step F.site F.mem.1 (norm_pos_iff.mp F.pos))

lemma Rim.reflector (F : First X x e v b) :
    ∃ D ∈ G X x b, sign D = -1 ∧ Spin e D 1 := by
  obtain ⟨D,hD,hd,q,hq,h⟩ := T.W.flip T.hf T.hb T.hs
  have hm : q = 1 := by
    by_contra hn
    have hi := pow_le_pow_left₀ (norm_nonneg v) (F.disp T.P hD (h.sq_neq F.unit F.off hq hn)) 2
    rw [h.shift F.unit,hd] at hi
    have h₁ := (T.leaning F).2.2
    have h₂ := pow_lt_pow_left₀ h₁ (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at h₂
    have h₃ := hor_sq F.unit v
    linarith only [hi,h₂,h₃,sq_nonneg ⟪e,v⟫,sq_nonneg ‖v‖,
      mul_le_mul_of_nonneg_right hq (sq_nonneg ‖hor e v‖)]
  exact ⟨D,hD,hd,hm ▸ h⟩

lemma Rim.flat (F : First X x e v b) (hu : u ∈ shell X x s) : ⟪e,u⟫ = 0 := by
  obtain ⟨D,hD,hd,h⟩ := T.reflector F
  have hs := T.S.pos
  have h₀ := len hs.le hu.1
  have F' := F.replace hu.2 (h₀.trans (T.nearest F).symm) (T.no_axis F hu.2 h₀)
  have h₁ := (T.leaning F').2.2
  have h₂ := pow_lt_pow_left₀ h₁ (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs,h₀] at h₂
  have hv := ((mem_G.mp hD) _ F'.mem.2).mp hu.2
  have he : D (s • u) = s • u := by
    by_contra hn
    have hi := pow_le_pow_left₀ hs.le (T.S.pair hv hu.2 hn) 2
    rw [h.shift F.unit,hd] at hi
    linarith only [hi,h₂,sq_pos_of_pos hs]
  have hh := dot_image h.fixed (s • u)
  rw [hd,he,real_inner_smul_right] at hh
  exact (mul_eq_zero.mp (show s * ⟪e,u⟫ = 0 by linarith)).resolve_left hs.ne'

end Crystal
end

/-! ## 21. The nearest neighbors at the other end of an edge lie in the same plane -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

variable {f : E}

lemma hor_le_norm (he : ‖e‖ = 1) (v : E) : ‖hor e v‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hor_sq he]; nlinarith)

lemma Rim.tilt (T : Rim X x f d e s A B r) (F : First X x e v b)
    (hw : x+w ∈ X) (hl : ‖w‖ ≤ 0.1) : ⟪e,f⟫*⟪e,w⟫ ≤ 0.1*‖w‖ := by
  have h₁ := T.face.dot hw hl
  have h₂ := real_inner_le_norm (-(hor e f)) (hor e w)
  rw [inner_neg_left,norm_neg,hor_bin F.unit] at h₂
  linarith only [h₁,h₂,mul_le_mul (T.leaning F).1 (hor_le_norm F.unit w)
    (norm_nonneg _) (by norm_num)]

lemma Rim.neighbor (T : Rim X x f d e s A B r) (F : First X x e v b)
    (hu : u ∈ shell X x s) (hw : w ∈ shell X (x+s • u) s) : ⟪e,w⟫ = 0 := by
  obtain ⟨D,hD,hd,h⟩ := T.reflector F
  have hp := T.flat F hu
  have hs := T.S.pos
  have hl : ‖s • u+s • w‖ ≤ 2*s := by
    have := norm_add_le (s • u) (s • w)
    rw [len hs.le hu.1,len hs.le hw.1] at this
    linarith
  have ht : ‖s • u+s • w‖ ≤ 0.1 := by linarith [T.P.tiny T.S]
  have hu' : x+(s • u+s • w) ∈ X := by rw [←add_assoc];exact hw.2
  have hv := ((mem_G.mp hD) _ (ht.trans (by norm_num [b,eps]))).mp hu'
  have h₁ := T.tilt F hu' ht
  have h₂ := T.tilt F hv (by rwa [nmap])
  rw [dot_image h.fixed,hd,nmap] at h₂
  have h₃ : |⟪e,f⟫| * |⟪e,s • w⟫| ≤ 0.2*s := by
    rw [inner_add_right,real_inner_smul_right,hp] at h₁ h₂
    rw [←abs_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₄ : |⟪e,s • w⟫| ≤ 0.3*s := by
    linarith only [h₃,mul_le_mul_of_nonneg_right (T.leaning F).2.1.le
      (abs_nonneg ⟪e,s • w⟫),hs]
  rw [map_add,map_smul,h.one_plane hp,←add_assoc] at hv
  have he : D (s • w) = s • w := by
    by_contra hn
    have hi := pow_le_pow_left₀ hs.le (T.S.pair hv hw.2 hn) 2
    rw [h.shift F.unit,hd] at hi
    have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₄ 2
    rw [sq_abs] at h₅
    linarith only [hi,h₅,sq_pos_of_pos hs]
  have hh := dot_image h.fixed (s • w)
  rw [hd,he,real_inner_smul_right] at hh
  exact (mul_eq_zero.mp (show s * ⟪e,w⟫ = 0 by linarith)).resolve_left hs.ne'

lemma System.finite_b (P : System X) (S : Space X s) (hx : x ∈ X) :
    Finite (G X x b) :=
  P.finiteG ((P.wide_small S hx).mono (by norm_num [b,eps]))

lemma System.height_b (P : System X) (S : Space X s) (hx : x ∈ X) :
    height (G X x b) = 4 := by
  obtain ⟨e,he,he'⟩ := P.line_axis S hx ((P.tiny S).trans (by norm_num [b,eps]) : s ≤ b)
  have hst := P.last S hx
  have h₁ := height_lt hst.2.2.2 (P.finite_b S hx)
  have hl : height (G X x b) < 5 := by
    by_contra! h
    exact ((P.point_bound hx ((P.wide_small S hx).mono (by norm_num [b,eps] : 0.05 ≤ b))
      (by norm_num [L,b,eps])).2 h).1 ⟨e,he,he'⟩
  omega

structure Polygon (X : Set E) (x : E) (s : ℝ) (e : E) (A : O) (r : ℝ) : Prop where
  P : System X
  S : Space X s
  site : x ∈ X
  W : Wheel (G X x b) e A r
  inv : minus ∈ G X x b
  flat : ∀ v ∈ shell X x s, ⟪e,v⟫ = 0
  neighbor : ∀ v ∈ shell X x s, ∀ w ∈ shell X (x+s • v) s, ⟪e,w⟫ = 0

lemma Face.polygon (F : Face X x f d) (P : System X) (S : Space X s) :
    ∃ e A r, Polygon X x s e A r := by
  have hx := F.site
  have hw := (P.wide_small S hx).mono (by norm_num [b,eps] : 0.05 ≤ b)
  have hf := P.finiteG hw
  obtain ⟨e,he,hL⟩ := P.line_axis S hx ((P.tiny S).trans (by norm_num [b,eps]) : s ≤ b)
  obtain ⟨v,V⟩ := P.first hx hw (by norm_num [L,b,eps]) he
  have hh := (P.height_b S hx).ge
  obtain ⟨A,r,W⟩ := V.wheel P hf hL hh
  obtain ⟨B,hb,hs⟩ := (V.big P hf hL hh).2
  have T : Rim X x f d e s A B r := ⟨P,S,F,W,hf,hb,hs⟩
  obtain ⟨D,hD,hD',h⟩ := T.reflector V
  exact ⟨e,A,r,P,S,hx,W,W.reflect hD hD' h,fun _ hv => T.flat V hv,
    fun _ hu _ hw => T.neighbor V hu hw⟩

lemma System.polygon (P : System X) (S : Space X s) :
    ∃ x e A r, Polygon X x s e A r := by
  obtain ⟨x,y,d,h⟩ := P.bridge S
  obtain ⟨f,hf,he⟩ := h.axis
  exact ⟨x,(h.face hf he).polygon P S⟩

lemma image_inner (A : O) (u v : E) : ⟪A u,v⟫ = ⟪u,A⁻¹ v⟫ := by
  rw [←A.inner_map_map u (A⁻¹ v),inv_app,A.apply_symm_apply]

lemma Wheel.conj (W : Wheel (G X x t) e A r) (M : Match X x y t B) :
    Wheel (G X y t) (B e) (B*A*B⁻¹) r := by
  have h₁ : B*A*B⁻¹ ∈ G X y t := ((M.rev.trans (mem_G.mp W.mem.1)).trans M
    |> fun h => by rw [←mul_assoc] at h;exact mem_G.mpr h)
  have h₂ : sign (B*A*B⁻¹) = 1 := by
    rw [map_mul,map_mul,W.mem.2.1,mul_one,sign_inv,←sq,sign_sq]
  have h₃ : (B*A*B⁻¹) (B e) = B e := by simp [W.mem.2.2]
  refine ⟨by simpa using W.unit,⟨h₁,h₂,h₃⟩,⟨by rw [h₃,h₂,one_smul],?_⟩,W.angle⟩
  intro u hu
  rw [image_inner] at hu
  rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_app,mul_app,mul_app,mul_app,←map_add,
    W.spin.turn _ hu,map_smul,inv_app,B.apply_symm_apply]

lemma Polygon.transfer (T : Polygon X x s e A r) (hy : y ∈ X) :
    ∃ f C, Polygon X y s f C r := by
  obtain ⟨B,hB⟩ := T.P.same x T.site y hy
  have hl := T.P.tiny T.S
  have hm := hB.mono (by norm_num [L,b,eps] : b ≤ L)
  have ht : s ≤ L := by unfold L b eps;linarith
  refine ⟨B e,B*A*B⁻¹,T.P,T.S,hy,T.W.conj hm,hm.minus T.inv,?_,?_⟩
  · intro v hv
    rw [image_inner]
    exact T.flat _ (hB.rev.shell T.S.pos ht hv)
  · intro v hv w hw
    have h := (hB.rev.mono (by unfold L b eps;linarith : s+s ≤ L)).step
      ((shell_norm T.S.pos hv).le)
    rw [map_smul] at h
    rw [image_inner]
    exact T.neighbor _ (hB.rev.shell T.S.pos ht hv) _ (h.shell T.S.pos le_rfl hw)

end Crystal
end

/-! ## 22. Nearest steps preserve the entire polygon along each component -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

variable {f : E}
lemma Wheel.swap (W : Wheel H e A r) : Wheel H (-e) A r := by
  have hm : A ∈ rot H (-e) := ⟨W.mem.1,W.mem.2.1,by rw [map_neg,W.mem.2.2]⟩
  exact ⟨by rw [norm_neg,W.unit],hm,⟨rot_fixed hm,fun u hu =>
    W.spin.turn u (by simpa using hu)⟩,W.angle⟩

lemma Wheel.either (W : Wheel H e A r) (V : Wheel K e B r) : A = B ∨ A = B⁻¹ := by
  obtain ⟨a,c,F⟩ := frame W.unit
  have h₁ := W.spin.dot_unit F.ha F.hea
  have h₂ := V.spin.dot_unit F.ha F.hea
  have ha := (F.plane_info W.spin.fixed).1
  have hb := (F.plane_info V.spin.fixed).1
  rw [h₁] at ha
  rw [h₂] at hb
  have he : ⟪c,A a⟫^2 = ⟪c,B a⟫^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact Or.inl (F.Oeq W.spin.fixed V.spin.fixed (W.mem.2.1.trans V.mem.2.1.symm)
      (F.ext ((W.spin.tangent F.hea).trans (V.spin.tangent F.hea).symm)
        (h₁.trans h₂.symm) h))
  · have hm := (rot K e).inv_mem V.mem
    right
    apply F.Oeq W.spin.fixed (rot_fixed hm) (W.mem.2.1.trans hm.2.1.symm)
    apply F.ext
    · rw [W.spin.tangent F.hea,dot_image (rot_fixed hm),F.hea,mul_zero]
    · rw [←image_inner,real_inner_comm a (B a),h₁,h₂]
    · rw [←image_inner,real_inner_comm a (B c),(F.plane_info V.spin.fixed).2.1,h]

lemma Polygon.swap (T : Polygon X x s e A r) : Polygon X x s (-e) A r :=
  ⟨T.P,T.S,T.site,T.W.swap,T.inv,
    fun v hv => by rw [inner_neg_left,T.flat v hv,neg_zero],
    fun v hv w hw => by rw [inner_neg_left,T.neighbor v hv w hw,neg_zero]⟩

lemma Polygon.support (T : Polygon X x s e A r) (hu : ‖u‖ = 1) (hp : ⟪e,u⟫ = 0) :
    ∃ v ∈ shell X x s, 0 ≤ ⟪u,v⟫ ∧ 1/2 ≤ ⟪u,v⟫^2 := by
  obtain ⟨a,ha⟩ := T.S.shell_ne T.site
  obtain ⟨C,hc,h₀,h₁⟩ := T.W.pick (T.P.finite_b T.S T.site) ha.1 (T.flat a ha) hu hp
  exact ⟨_,(mem_G.mp hc.1).shell T.S.pos ((T.P.tiny T.S).trans (by norm_num [b,eps])) ha,h₀,h₁⟩

lemma Polygon.normal (T : Polygon X x s e A r) (hf : ‖f‖ = 1)
    (h : ∀ w ∈ shell X x s, ⟪f,w⟫ = 0) : f = e ∨ f = -e := by
  suffices Along e f from this.eq_sign T.W.unit hf
  by_contra hn
  obtain ⟨v,hv,h₀,h₁⟩ := T.support (bearing_unit hn) (bearing_perp T.W.unit f)
  rw [bearing,unitV,real_inner_smul_left,hor,inner_sub_left,h v hv,
    real_inner_smul_left,T.flat v hv] at h₁
  norm_num at h₁

lemma Polygon.same_turn (T : Polygon X x s e A r) (V : Polygon X y s e B r) :
    A ∈ G X y b := by
  rcases T.W.either V.W with h|h
  · exact h.symm ▸ V.W.mem.1
  · rw [h]
    exact (G X y b).inv_mem V.W.mem.1

lemma Polygon.orient (T : Polygon X x s e A r) (hy : y ∈ X)
    (h : ∀ w ∈ shell X y s, ⟪e,w⟫ = 0) : Polygon X y s e A r := by
  obtain ⟨f,B,V⟩ := T.transfer hy
  obtain ⟨C,U⟩ : ∃ C, Polygon X y s e C r := by
    rcases V.normal T.W.unit h with he|he
    · exact ⟨B,he.symm ▸ V⟩
    · rw [he]
      exact ⟨B,V.swap⟩
  have ha : A ∈ rot (G X y b) e := ⟨T.same_turn U,T.W.mem.2⟩
  exact ⟨T.P,T.S,hy,⟨T.W.unit,ha,T.W.spin,T.W.angle⟩,U.inv,h,U.neighbor⟩

lemma Polygon.next (T : Polygon X x s e A r) (hu : u ∈ shell X x s) :
    Polygon X (x+s • u) s e A r := T.orient hu.2 (T.neighbor u hu)

lemma Polygon.shell_map (T : Polygon X x s e A r) (ha : B ∈ G X x b)
    (hu : u ∈ shell X x s) : B u ∈ shell X x s :=
  (mem_G.mp ha).shell T.S.pos ((T.P.tiny T.S).trans (by norm_num [b,eps])) hu

lemma Polygon.neg (T : Polygon X x s e A r) (hu : u ∈ shell X x s) :
    -u ∈ shell X x s := by simpa only [minus_app] using T.shell_map T.inv hu

lemma Polygon.shared (T : Polygon X x s e A r) (V : Polygon X y s e A r)
    (hu : u ∈ shell X x s) (hu' : u ∈ shell X y s) : shell X x s = shell X y s := by
  let H := G X x b ⊓ G X y b
  have hf : Finite H := sub_fin inf_le_left (T.P.finite_b T.S T.site)
  have W : Wheel H e A r := ⟨T.W.unit,⟨⟨T.W.mem.1,V.W.mem.1⟩,T.W.mem.2⟩,T.W.spin,T.W.angle⟩
  have aux (v : E) (h : ‖v‖ = 1) (hp : ⟪e,v⟫ = 0) :
      ∃ w ∈ shell X x s, w ∈ shell X y s ∧ 1/2 < ⟪v,w⟫ := by
    obtain ⟨C,hc,h₁,h₂⟩ := W.pick hf hu.1 (T.flat u hu) h hp
    exact ⟨C u,T.shell_map hc.1.1 hu,V.shell_map hc.1.2 hu',by nlinarith⟩
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,hw',hg⟩ := aux v hv.1 (T.flat v hv)
    exact (show v = w from by by_contra hn;exact hg.not_ge (T.S.shell_dot hv hw hn)).symm ▸ hw'
  · intro hv
    obtain ⟨w,hw,hw',hg⟩ := aux v hv.1 (V.flat v hv)
    exact (show v = w from by by_contra hn;exact hg.not_ge (T.S.shell_dot hv hw' hn)).symm ▸ hw

lemma Polygon.step (T : Polygon X x s e A r) (hy : y ∈ X) (hd : dist y x ≤ s) :
    Polygon X y s e A r ∧ ⟪e,y-x⟫ = 0 ∧ shell X x s = shell X y s := by
  by_cases he : y = x
  · exact he.symm ▸ (show Polygon X x s e A r ∧ ⟪e,x-x⟫ = 0 ∧ shell X x s = shell X x s
      from ⟨T,by simp,rfl⟩)
  have hl := le_antisymm hd (T.S.sep _ T.site _ hy he)
  rw [dist_eq_norm] at hl
  obtain ⟨u,hu,rfl⟩ : ∃ u ∈ shell X x s, y = x+s • u := by
    have hh : y = x+s • unitV (y-x) := by rw [←hl,uv_cancel,add_sub_cancel]
    exact ⟨_,⟨uv_norm (sub_ne_zero.mpr he),by rwa [←hh]⟩,hh⟩
  have V := T.next hu
  refine ⟨V,by rw [add_sub_cancel_left,real_inner_smul_right,T.flat _ hu,mul_zero],?_⟩
  exact T.shared V (T.neg hu) ⟨by rw [norm_neg,hu.1],by simpa using T.site⟩

lemma Polygon.path (T : Polygon X x s e A r) (hy : Path X s x y) :
    Polygon X y s e A r ∧ ⟪e,y-x⟫ = 0 ∧ shell X x s = shell X y s := by
  induction hy with
  | start => exact ⟨T,by simp,rfl⟩
  | @step y z _ hz hd ih =>
    obtain ⟨V,hh,hk⟩ := ih.1.step hz hd
    exact ⟨V,by rw [←sub_add_sub_cancel z y x,inner_add_right,hh,ih.2.1,add_zero],
      ih.2.2.trans hk⟩

end Crystal
end

/-! ## 23. The covering radius within each plane forces all planes to be parallel -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

variable {f : E}

lemma Polygon.approx (T : Polygon X x s e A r) (z : E) :
    ∃ y, Path X s x y ∧ 2*‖z-y‖^2 ≤ s^2 + 2*⟪e,z-x⟫^2 := by
  obtain ⟨y,hp,hm⟩ := T.P.close_path s T.site z
  obtain ⟨V,hv,_⟩ := T.path hp
  have he : ⟪e,z-x⟫ = ⟪e,z-y⟫ := by
    rw [←sub_add_sub_cancel z y x,inner_add_right,hv,add_zero]
  refine ⟨y,hp,?_⟩
  rw [he]
  suffices 2*‖hor e (z-y)‖^2 ≤ s^2 by rw [hor_sq T.W.unit] at this; linarith
  by_cases hn : hor e (z-y) = 0
  · rw [hn,norm_zero];nlinarith
  obtain ⟨v,hs,h₀,h₁⟩ := V.support (uv_norm hn) (unit_hor T.W.unit _)
  have hk := hm _ (hp.step hs.2 (by simpa [dist_eq_norm] using (shell_norm T.S.pos hs).le))
  rw [dist_comm y,dist_comm (y+_),dist_eq_norm,dist_eq_norm,←sub_sub] at hk
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hk 2
  rw [norm_sub_sq_real (z-y),real_inner_smul_right,shell_norm T.S.pos hs] at h₂
  have h₃ : 2*⟪z-y,v⟫ ≤ s := le_of_mul_le_mul_left (by linarith) T.S.pos
  have h₄ : ⟪z-y,v⟫ = ‖hor e (z-y)‖ * ⟪unitV (hor e (z-y)),v⟫ := by
    rw [← real_inner_smul_left,uv_cancel,hor,inner_sub_left (z-y),real_inner_smul_left,V.flat v hs,
      mul_zero,sub_zero]
  rw [h₄] at h₃
  have h₅ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [mul_pow,mul_pow] at h₅
  linarith only [h₅,mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖hor e (z-y)‖)]

lemma intersect_planes (x y : E) (he : ‖e‖ = 1) (hn : ¬Along e f) :
    ∃ z : E, ⟪e,z-x⟫ = 0 ∧ ⟪f,z-y⟫ = 0 := by
  have hp := hor_perp he f
  have hh : ⟪f,hor e f⟫ = ‖hor e f‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => lhs;rw [hor]
    rw [inner_sub_left,real_inner_smul_left,hp,mul_zero,sub_zero]
  refine ⟨x+(⟪f,y-x⟫/‖hor e f‖^2) • hor e f,?_,?_⟩
  · rw [add_sub_cancel_left,real_inner_smul_right,hp,mul_zero]
  · rw [inner_sub_right,inner_add_right,real_inner_smul_right,hh,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (hor_ne hn))),inner_sub_right]
    ring

lemma Polygon.parallel (T : Polygon X x s e A r) (V : Polygon X y s f B r) :
    Along e f := by
  by_contra hn
  obtain ⟨z,hz,hz'⟩ := intersect_planes x y T.W.unit hn
  obtain ⟨p,hp,hp'⟩ := T.approx z
  rw [hz] at hp'
  obtain ⟨q,hq,hq'⟩ := V.approx p
  have hh : |⟪f,p-y⟫| ≤ ‖z-p‖ := by
    rw [←sub_add_sub_cancel p z y,inner_add_right,hz',add_zero,norm_sub_rev]
    have h₁ := real_inner_le_norm f (p-z)
    have h₂ := real_inner_le_norm (-f) (p-z)
    rw [inner_neg_left,norm_neg,V.W.unit] at h₂
    rw [V.W.unit] at h₁
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hi := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hi
  have hd : dist q p ≤ s := by
    rw [dist_comm,dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) T.S.pos.le).mp (by linarith)
  have U := (T.path (hp.step hq.mem hd)).1
  have R := (V.path hq).1
  rcases U.normal R.W.unit R.flat with h|h
  · exact hn (h.symm ▸ along_self e)
  · exact hn ⟨-1,by rw [neg_one_smul];exact h⟩

lemma Polygon.every (T : Polygon X x s e A r) (hy : y ∈ X) : Polygon X y s e A r := by
  obtain ⟨f,B,V⟩ := T.transfer hy
  apply T.orient hy
  rcases (T.parallel V).eq_sign T.W.unit V.W.unit with h|h
  · exact h ▸ V.flat
  · intro w hw
    have := V.flat w hw
    simpa [h] using this

end Crystal
end

/-! ## 24. The square of the polygon rotation survives and forces angular alignment -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

variable {f : E}

lemma proper_square (A : O) : proper A * proper A = A*A := by
  rcases proper_or A with h|h
  · rw [h]
  rw [h,←mul_assoc,mul_assoc minus A minus,minus_comm A,←mul_assoc,minus_sq,one_mul]

lemma Polygon.square (T : Polygon X x s e A r) : A*A ∈ G X x (2+b) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := T.P.last T.S T.site
  have h₄ := T.P.height_b T.S T.site
  have h₅ := proper_finite _ (T.P.finite_b T.S T.site)
  have he : (G X x 2).map proper = (G X x b).map proper := by
    apply le_antisymm (Subgroup.map_mono h₃.le)
    by_contra hh
    have ht := height_lt (lt_of_le_not_ge (Subgroup.map_mono h₃.le) hh) h₅
    rw [height,card_proper₁ (T.P.no_minus T.site),←height] at ht
    rw [height,card_proper₂ T.inv,factors_mul Nat.card_pos.ne' (by decide),fact_2,←height] at h₄
    omega
  have ha := Subgroup.mem_map_of_mem proper T.W.mem.1
  rw [←he] at ha
  obtain ⟨C,hc,hc'⟩ := ha
  rw [←h₁,←proper_square A,←hc',proper_square]
  exact (G X x 2).mul_mem hc hc

def delta (A : O) (v : E) := v - A v

lemma delta_add (A : O) (u v : E) : delta A (u+v) = delta A u + delta A v := by
  rw [delta,map_add,delta,delta];abel

lemma delta_sub (A : O) (u v : E) : delta A (u-v) = delta A u - delta A v := by
  rw [delta,map_sub,delta,delta];abel

lemma delta_smul (A : O) (s : ℝ) (v : E) : delta A (s • v) = s • delta A v := by
  rw [delta,map_smul,delta,smul_sub]

lemma Polygon.translated (T : Polygon X x s e A r) (hy : y ∈ X)
    (hd : dist y x ≤ 2) (hu : u ∈ shell X x s) :
    y+s • delta (A*A) u ∈ X := by
  have hR := mem_G.mp ((G X x (2+b)).inv_mem T.square)
  have hR' := mem_G.mp (T.next hu).square
  rw [dist_eq_norm] at hd
  have h₁ := (hR (y-x) (hd.trans (by norm_num [b,eps]))).mp (by simpa using hy)
  have h₂ : ‖(A*A)⁻¹ (y-x)-s • u‖ ≤ 2+b := by
    have h := norm_sub_le ((A*A)⁻¹ (y-x)) (s • u)
    rw [nmap,shell_norm T.S.pos hu] at h
    unfold b eps
    linarith [T.P.tiny T.S]
  have h₃ := (hR' _ h₂).mp (by simpa [add_assoc] using h₁)
  rw [map_sub,inv_app,LinearIsometryEquiv.apply_symm_apply,map_smul] at h₃
  rwa [show y+s • delta (A*A) u = x+s • u + (y-x-s • (A*A) u) by rw [delta,smul_sub];abel]

lemma Space.close_steps (S : Space X s) (hv : x+s • v ∈ X) (hw : x+s • w ∈ X)
    (hn : v ≠ w) : 1 ≤ ‖v-w‖^2 := by
  have h := S.pair hv hw (fun hh => hn (smul_right_injective E S.pos.ne' hh))
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos S.pos] at h
  have hl : 1 ≤ ‖v-w‖ := le_of_mul_le_mul_left (by rwa [mul_one]) S.pos
  nlinarith

lemma Polygon.best (T : Polygon X x s e A r) (hu : ‖u‖ = 1) (hp : ⟪e,u⟫ = 0) :
    ∃ v ∈ shell X x s, 0 ≤ ⟪u,v⟫ ∧ (1+r)/2 ≤ ⟪u,v⟫^2 := by
  obtain ⟨a,ha⟩ := T.S.shell_ne T.site
  obtain ⟨C,hc,h₀,h₁⟩ := T.W.best (T.P.finite_b T.S T.site) ha.1 (T.flat a ha) hu hp
  exact ⟨_,T.shell_map hc.1 ha,h₀,h₁⟩

lemma Polygon.hex (T : Polygon X x s e A (1/2)) (hu : ‖u‖ = 1) (hp : ⟪e,u⟫ = 0)
    (ht : x+s • delta (A*A) u ∈ X) : u ∈ shell X x s := by
  obtain ⟨v,hv,h₀,h₁⟩ := T.best hu hp
  have hw := T.translated T.site (by simp) hv
  have hd : ‖delta (A*A) u - delta (A*A) v‖^2 = 3*‖u-v‖^2 := by
    rw [←delta_sub,delta,norm_sub_rev,T.W.spin.square.disp
      (by rw [inner_sub_right,hp,T.flat v hv,sub_zero])]
    ring
  have he : delta (A*A) u = delta (A*A) v := by
    by_contra hn
    have hk := T.S.close_steps ht hw hn
    rw [hd,norm_sub_sq_real,hu,hv.1] at hk
    nlinarith
  rw [he,sub_self,norm_zero] at hd
  have : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  rwa [this]

lemma Polygon.square_step (T : Polygon X x s e A 0) (hu : ‖u‖ = 1) (hp : ⟪e,u⟫ = 0)
    (ht : x+s • delta (A*A) u ∈ X) : u ∈ shell X x s := by
  obtain ⟨v,hv,h₀,h₁⟩ := T.best hu hp
  have hd (w : E) (hw : ⟪e,w⟫ = 0) : delta (A*A) w = (2:ℝ) • w := by
    rw [delta,mul_app,T.W.spin.double hw,mul_zero,zero_smul]
    module
  rw [hd u hp] at ht
  have hw := T.translated T.site (by simp) hv
  rw [hd v (T.flat v hv)] at hw
  by_cases he : u = v
  · rwa [he]
  have hk := T.S.close_steps ht hw (fun h => he (smul_right_injective E (by norm_num : (2:ℝ) ≠ 0) h))
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),mul_pow,norm_sub_sq_real,
    hu,hv.1] at hk
  have hj := T.shell_map T.W.mem.1 hv
  have hA := T.W.spin.dot_unit hv.1 (T.flat v hv)
  obtain ⟨w,hw',hh,hc⟩ : ∃ w ∈ shell X x s, ⟪v,w⟫ = 0 ∧ 0 ≤ ⟪u,w⟫ := by
    rcases le_total 0 ⟪u,A v⟫ with h|h
    · exact ⟨_,hj,hA,h⟩
    · exact ⟨_,T.neg hj,by rw [inner_neg_right,hA,neg_zero],by rw [inner_neg_right];linarith⟩
  have F : Frame e v w := ⟨T.W.unit,hv.1,hw'.1,T.flat _ hv,T.flat _ hw',hh⟩
  have h₂ := F.norm u
  rw [hu,hp,real_inner_comm u v,real_inner_comm u w] at h₂
  have h₃ : 0.7 ≤ ⟪u,v⟫ := by nlinarith
  have h₄ : ⟪u,v⟫ ≤ 0.875 := by linarith
  have h₅ : 1.25 < ⟪u,v⟫ + ⟪u,w⟫ := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]
  have h₆ : x+s • (v+w) ∈ X := by
    rw [smul_add,←add_assoc]
    have h₇ := (T.step hv.2 (by simpa [dist_eq_norm] using (shell_norm T.S.pos hv).le)).2.2
    exact (show w ∈ shell X (x+s • v) s from h₇ ▸ hw').2
  have h₇ : ‖v+w‖^2 = 2 := by rw [norm_add_sq_real,hv.1,hw'.1,hh];norm_num
  have h₈ : ‖(2:ℝ) • u‖^2 = 4 := by rw [len (by norm_num) hu];norm_num
  have h₉ := T.S.close_steps ht h₆ (by intro he';rw [he',h₇] at h₈;norm_num at h₈)
  rw [norm_sub_sq_real,h₈,h₇,real_inner_smul_left,inner_add_right] at h₉
  linarith

lemma Polygon.across (T : Polygon X x s e A r) (hy : y ∈ X) (hd : dist y x ≤ 2) :
    shell X x s ⊆ shell X y s := by
  intro u hu
  have ht := T.translated hy hd hu
  have V := T.every hy
  have hp := T.flat u hu
  rcases T.W.angle with h|h
  · subst r; exact V.square_step hu.1 hp ht
  · subst r; exact V.hex hu.1 hp ht

lemma Polygon.common (T : Polygon X x s e A r) (hy : y ∈ X) : shell X x s = shell X y s := by
  induction T.P.path T.site hy with
  | start => rfl
  | @step y z h hz hd ih =>
    exact (ih h.mem).trans (Set.Subset.antisymm ((T.every h.mem).across hz hd)
      ((T.every hz).across h.mem (by rwa [dist_comm])))

end Crystal
end

/-! ## 25. Translation along paths gives a global rotation, contradicting height zero -/

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}

def Shift (X : Set E) (v : E) := ∀ z ∈ X, z+v ∈ X

lemma shift_zero (X : Set E) : Shift X 0 := fun _ h => by simpa

lemma Shift.add (hu : Shift X u) (hv : Shift X v) : Shift X (u+v) := by
  intro z hz
  rw [←add_assoc]
  exact hv _ (hu _ hz)

lemma Polygon.shift_step (T : Polygon X x s e A r) (hy : y ∈ X) (hd : dist y x ≤ s) :
    Shift X (y-x) := by
  by_cases he : y = x
  · rw [he,sub_self];exact shift_zero X
  have hl := le_antisymm hd (T.S.sep _ T.site _ hy he)
  rw [dist_eq_norm] at hl
  have hv : s • unitV (y-x) = y-x := by rw [←hl,uv_cancel]
  have hu : unitV (y-x) ∈ shell X x s :=
    ⟨uv_norm (sub_ne_zero.mpr he),by rw [hv,add_sub_cancel];exact hy⟩
  intro z hz
  rw [T.common hz] at hu
  simpa only [hv] using hu.2

lemma Polygon.shift_path (T : Polygon X x s e A r) (hy : Path X s x y) :
    Shift X (y-x) := by
  induction hy with
  | start => rw [sub_self];exact shift_zero X
  | @step y z h hz hd ih =>
    rw [←sub_add_sub_cancel z y x]
    exact ((T.every h.mem).shift_step hz hd).add ih

lemma Polygon.shift_plane (T : Polygon X x s e A r) (hy : y ∈ X) (hp : ⟪e,y-x⟫ = 0) :
    Shift X (y-x) := by
  obtain ⟨p,hh,h⟩ := T.approx y
  rw [hp] at h
  have hd : dist y p ≤ s := by
    rw [dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) T.S.pos.le).mp (by linarith [sq_nonneg s])
  exact T.shift_path (hh.step hy hd)

lemma Polygon.shift_delta (T : Polygon X x s e A r) (hy : y ∈ X) (hd : dist y x ≤ 2) :
    Shift X (delta (A*A) (x-y)) := by
  have hc := (mem_G.mp T.square) (y-x)
    (by rw [←dist_eq_norm];exact hd.trans (by norm_num [b,eps]))
  have h₁ := hc.mp (by simpa using hy)
  have h₂ : ⟪e,x+(A*A) (y-x)-y⟫ = 0 := by
    rw [inner_sub_right,inner_add_right,rot_z ((rot _ e).mul_mem T.W.mem T.W.mem),
      inner_sub_right]
    ring
  have hg := (T.every hy).shift_plane h₁ h₂
  rwa [show delta (A*A) (x-y) = x+(A*A) (y-x)-y by
    rw [delta,← neg_sub y x,map_neg];abel]

lemma Polygon.shift_all (T : Polygon X x s e A r) (hy : y ∈ X) :
    Shift X (delta (A*A) (x-y)) := by
  induction T.P.path T.site hy with
  | start => rw [sub_self,delta,map_zero,sub_self]; exact shift_zero X
  | @step y z h hz hd ih =>
    rw [←sub_add_sub_cancel x y z,delta_add]
    exact (ih h.mem).add ((T.every h.mem).shift_delta hz hd)

lemma Polygon.survives (T : Polygon X x s e A r) : A*A ∈ G X x L := by
  have hm : MapsTo (A*A) (vec X x L) (vec X x L) := by
    intro v hv
    have hk := T.shift_all hv.1 _ hv.1
    rw [delta,show x-(x+v) = -v by abel,map_neg] at hk
    refine ⟨?_,by rw [nmap];exact hv.2⟩
    rwa [show x+(A*A) v = x+v+(-v - -(A*A) v) by abel]
  have hi := ((T.P.fv x L).injOn_iff_bijOn_of_mapsTo hm).mp (A*A).injective.injOn
  rw [mem_G]
  intro v hv
  refine ⟨fun hv' => (hm (show v ∈ vec X x L from ⟨hv',hv⟩)).1,fun hv' => ?_⟩
  obtain ⟨w,hw,h⟩ := hi.surjOn (show (A*A) v ∈ vec X x L from ⟨hv',by rwa [nmap]⟩)
  exact (A*A).injective h ▸ hw.1

lemma System.absurd (P : System X) : False := by
  obtain ⟨s,S⟩ := P.spacing
  obtain ⟨x,e,A,r,T⟩ := P.polygon S
  have hf : Finite (G X x L) := sub_fin (G_anti (by norm_num [L,b,eps])) (P.finiteG (P.wide2 x))
  have ht := (factors_zero (Nat.card_pos.ne' : Nat.card (G X x L) ≠ 0)).mp (P.last S T.site).2.2.1
  have he := (Subgroup.eq_bot_iff_forall _).mp (Subgroup.eq_bot_of_card_eq _ ht) _ T.survives
  obtain ⟨v,hv⟩ := S.shell_ne T.site
  have h := T.W.spin.square.dot_unit hv.1 (T.flat v hv)
  rw [he,one_app,real_inner_self_eq_norm_sq,hv.1] at h
  rcases T.W.angle with hr|hr <;> norm_num [hr] at h

end Crystal
end

/-! ## 26. Returning from the normalized setting to arbitrary Delone parameters -/

open OMA.S_identical_atomic_surroundings_radius_below_ten_r

noncomputable section
namespace Crystal

variable {X : Set E} {x y z : E} {A B : O} {t d : ℝ}
variable {e a c v w u : E} {H K : Subgroup O} {s : ℝ}
variable {r q : ℝ}
variable {R : ℝ}

lemma linear_part (g : E ≃ᵢ E) : ∃ A : O, ∀ x v, g (x+v) = g x + A v := by
  let f : E ≃ᵃⁱ[ℝ] E := g.toRealAffineIsometryEquiv
  refine ⟨f.linearIsometryEquiv,fun x v => ?_⟩
  rw [add_comm x v,add_comm (g x)]
  exact f.map_vadd x v

lemma reg (h : ∀ x ∈ X, ∀ y ∈ X, ∃ A : O, Global X x y A) : IsRegularSystem X := by
  intro x hx y hy
  obtain ⟨A,hA⟩ := h x hx y hy
  let g := ((IsometryEquiv.addLeft (-x)).trans A.toIsometryEquiv).trans
    (IsometryEquiv.addLeft y)
  have hg (z : E) : g z = y + A (z-x) := by
    change y + A (-x+z) = _
    rw [add_comm (-x),sub_eq_add_neg]
  refine ⟨g,by rw [hg,sub_self,map_zero,add_zero],?_⟩
  have hh (z : E) : z ∈ X ↔ g z ∈ X := by
    rw [hg,←hA,add_sub_cancel]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (hh w).mp hw
  · intro hz
    obtain ⟨w,rfl⟩ := g.surjective z
    exact ⟨w,(hh w).mpr hz,rfl⟩

def scaled (X : Set E) (R : ℝ) := {v : E | R • v ∈ X}

lemma scale_cancel (hR : 0 < R) (x : E) : R • R⁻¹ • x = x := by
  rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]

lemma scale_distance (hR : 0 < R) (x y : E) : dist (R • x) (R • y) = R*dist x y := by
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR,dist_eq_norm]

lemma unscale (hR : 0 < R)
    (h : ∀ x ∈ scaled X R, ∀ y ∈ scaled X R, ∃ A : O, Global (scaled X R) x y A) :
    IsRegularSystem X := by
  apply reg
  intro x hx y hy
  obtain ⟨A,ha⟩ := h (R⁻¹ • x) (show R • R⁻¹ • x ∈ X by rwa [scale_cancel hR])
    (R⁻¹ • y) (show R • R⁻¹ • y ∈ X by rwa [scale_cancel hR])
  refine ⟨A,fun v => ?_⟩
  have h' := ha (R⁻¹ • v)
  change R • (R⁻¹ • x + R⁻¹ • v) ∈ X ↔ R • (R⁻¹ • y + A (R⁻¹ • v)) ∈ X at h'
  simpa only [map_smul,smul_add,scale_cancel hR] using h'

lemma scale_same (hR : 0 < R)
    (h : ClustersEquivalent X (R • x) (R • y) (L*R)) :
    ∃ A : O, Match (scaled X R) x y L A := by
  obtain ⟨g,hg,hh⟩ := h
  obtain ⟨A,hA⟩ := linear_part g
  have hd (p v : E) (hv : ‖v‖ ≤ L) : R • (p+v) ∈ Metric.closedBall (R • p) (L*R) := by
    rw [Metric.mem_closedBall,scale_distance hR,dist_eq_norm,add_sub_cancel_left,mul_comm L]
    exact mul_le_mul_of_nonneg_left hv hR.le
  have ht (v : E) : g (R • (x+v)) = R • (y+A v) := by
    rw [smul_add,hA,hg,map_smul,smul_add]
  refine ⟨A,fun v hv => ?_⟩
  change R • (x+v) ∈ X ↔ R • (y+A v) ∈ X
  constructor
  · intro h₁
    have h₂ := Set.mem_image_of_mem g
      (show R • (x+v) ∈ cluster X (R • x) (L*R) from ⟨h₁,hd x v hv⟩)
    rw [hh,ht] at h₂
    exact h₂.1
  · intro h₁
    have h₂ : R • (y+A v) ∈ cluster X (R • y) (L*R) :=
      ⟨h₁,hd y (A v) (by rwa [nmap])⟩
    rw [←hh,←ht] at h₂
    obtain ⟨z,hz,hz'⟩ := h₂
    exact g.injective hz' ▸ hz.1

lemma criterion (hr : 0 < r) (hrR : r < R) (hD : IsDelone X r R)
    (h : ∀ x ∈ X, ∀ y ∈ X, ClustersEquivalent X x y (L*R)) : IsRegularSystem X := by
  have hR := hr.trans hrR
  by_contra hn
  apply System.absurd (X := scaled X R)
  refine ⟨⟨r/R,div_pos hr hR,?_⟩,?_,?_,fun hg => hn (unscale hR hg)⟩
  · intro x hx y hy hxy
    rw [div_le_iff₀ hR,mul_comm,←scale_distance hR]
    by_contra! hd
    have hx' : R • x ∈ X ∩ Metric.ball (R • y) r := ⟨hx,hd⟩
    have hy' : R • y ∈ X ∩ Metric.ball (R • y) r := ⟨hy,Metric.mem_ball_self hr⟩
    exact hxy (smul_right_injective E hR.ne' (hD.1 _ hx' hy'))
  · intro z
    obtain ⟨w,hw,hw'⟩ := hD.2 (R • z)
    refine ⟨R⁻¹ • w,show R • R⁻¹ • w ∈ X by rwa [scale_cancel hR],?_⟩
    apply le_of_mul_le_mul_left _ hR
    rw [←scale_distance hR,scale_cancel hR,mul_one]
    exact hw'
  · intro x hx y hy
    exact scale_same hR (h _ hx _ hy)

end Crystal
end

theorem OMA.solution : type_of% @OMA.S_identical_atomic_surroundings_radius_below_ten_r.main := by
  refine ⟨Crystal.L,by norm_num [Crystal.L,Crystal.b,Crystal.eps],?_⟩
  intro r R X hr hrR hD h
  exact Crystal.criterion hr hrR hD h
