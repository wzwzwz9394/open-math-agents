-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8d55196e55a47e0a41295747e7d8547f9b5a01f7/proofs/Hilbert5.hilbert_smith_conjecture.R1.H2.lean (via LTS Wiki)
-- Credit: @longvvy (Newman's theorem core), ported to Euclidean domains by @ordinarybob
-- Credit: @longvvy
import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R2
/-!
# Newman's prime-period theorem on Euclidean domains

We use the product of three finite differences, with coefficients in ZMod p.
We identify cochains that agree near the diagonal up to a coboundary whose
primitive has compact support in the first variable. A coordinate corner gives
a nonzero class by summing over the six tetrahedra in each cube of a fine grid.
Moving its center in a chart preserves its class.

Near the boundary of the fixed interior we choose two points, one in the
interior and one moved. Three invariant functions have a standard corner at
the first point, and all other simultaneous changes occur in the free locus.
On each of finitely many free patches, we replace the functions by step
functions with disjoint sets of thresholds. Thus simultaneous changes occur
at isolated corners. Each free orbit contributes p equal classes, since we
can move their centers into the open fixed set. Only the first corner survives,
contradicting exactness of the product of differences. Taking a product with
the real line gives the two-dimensional case.
-/

open Set Filter Topology Metric
noncomputable section
namespace NewmanGrid

abbrev E := Fin 3 → ℝ
abbrev C (X : Type) (p : ℕ) := X → X → X → X → ZMod p
abbrev B (X : Type) (p : ℕ) := X → X → X → ZMod p
variable {X : Type} [TopologicalSpace X] {p : ℕ}

def δ (b : B X p) : C X p :=
  fun x y z t => b y z t - b x z t + b x y t - b x y z

def Near (x : X) (c d : C X p) : Prop :=
  ∃ s ∈ 𝓝 x, ∀ a ∈ s, ∀ b ∈ s, ∀ u ∈ s, ∀ v ∈ s, c a b u v = d a b u v

def exacts (X : Type) [TopologicalSpace X] (p : ℕ) : AddSubgroup (C X p) where
  carrier := {c | ∃ (b : B X p) (K : Set X), IsCompact K ∧
    (∀ x ∉ K, ∀ y z, b x y z = 0) ∧ ∀ x, Near x c (δ b)}
  zero_mem' := by
    refine ⟨0, ∅, isCompact_empty, fun _ _ _ _ => rfl, fun x =>
      ⟨univ, univ_mem, fun _ _ _ _ _ _ _ _ => ?_⟩⟩
    simp [δ]
  add_mem' := by
    rintro c d ⟨a, K, hK, ha, hc⟩ ⟨b, L, hL, hb, hd⟩
    refine ⟨a + b, K ∪ L, hK.union hL, fun x hx y z => ?_, fun x => ?_⟩
    · simp [ha x (fun h => hx (.inl h)), hb x (fun h => hx (.inr h))]
    obtain ⟨s, hs, he⟩ := hc x
    obtain ⟨t, ht, hf⟩ := hd x
    refine ⟨s ∩ t, inter_mem hs ht, fun w hw y hy z hz u hu => ?_⟩
    simp only [Pi.add_apply, he w hw.1 y hy.1 z hz.1 u hu.1, hf w hw.2 y hy.2 z hz.2 u hu.2, δ]
    ring
  neg_mem' := by
    rintro c ⟨a, K, hK, ha, hc⟩
    refine ⟨-a, K, hK, fun x hx y z => by simp [ha x hx], fun x => ?_⟩
    obtain ⟨s, hs, he⟩ := hc x
    refine ⟨s, hs, fun w hw y hy z hz u hu => ?_⟩
    simp only [Pi.neg_apply, he w hw y hy z hz u hu, δ]
    ring

abbrev Q (X : Type) [TopologicalSpace X] (p : ℕ) := C X p ⧸ exacts X p
def I : C X p →+ Q X p := QuotientAddGroup.mk' _

lemma congrI {c d : C X p} (h : ∀ x, Near x c d) : I c = I d := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨0, ∅, isCompact_empty, fun _ _ _ _ => rfl, fun x => ?_⟩
  obtain ⟨s, hs, he⟩ := h x
  refine ⟨s, hs, fun a ha b hb u hu v hv => ?_⟩
  simp [he a ha b hb u hu v hv, δ]

def D (u v w : X → ZMod p) : C X p :=
  fun a b c d => (u b - u a) * (v c - v b) * (w d - w c)

lemma exactD {u : X → ZMod p} (v w : X → ZMod p) {K : Set X}
    (hK : IsCompact K) (hu : ∀ x ∉ K, u x = 0) : I (D u v w) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨fun a b c => u a * (v b - v a) * (w c - w b), K, hK,
    fun x hx y z => by simp [hu x hx], fun x => ⟨univ, univ_mem, fun a _ b _ c _ d _ => ?_⟩⟩
  simp only [D, δ]
  ring

def flat {A : Type} (u : X → A) (x : X) := ∀ᶠ y in 𝓝 x, u y = u x

lemma flat_of {A : Type} {u : X → A} {x : X} {a : A} (h : ∀ᶠ y in 𝓝 x, u y = a) :
    flat u x := by rw [← h.self_of_nhds] at h; exact h

lemma openFlat {A : Type} (u : X → A) : IsOpen {x | flat u x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨s, hs, ho, he⟩ := mem_nhds_iff.mp (show {y | u y = u x} ∈ 𝓝 x from hx)
  exact mem_of_superset (ho.mem_nhds he) (fun y hy =>
    flat_of (show ∀ᶠ z in 𝓝 y, u z = u x from mem_of_superset (ho.mem_nhds hy) hs))

def cut (p : ℕ) (t r : ℝ) : ZMod p := if t < r then 1 else 0

lemma flatCut {v : X → ℝ} (hv : Continuous v) {x : X} {r : ℝ} (h : v x ≠ r) :
    flat (fun y => cut p r (v y)) x := by
  rcases lt_or_gt_of_ne h with h | h
  · exact flat_of ((hv.continuousAt.eventually (gt_mem_nhds h)).mono fun y hy =>
      show cut p r (v y) = 0 by simp [cut, not_lt.mpr (le_of_lt hy)])
  · exact flat_of ((hv.continuousAt.eventually (lt_mem_nhds h)).mono fun y hy =>
      show cut p r (v y) = 1 by simp [cut, show r < v y from hy])

def step (p : ℕ) (e : X → E) (i : Fin 3) (t : E) (y : X) := cut p (t i) (e y i)

def corner (p : ℕ) (e : X → E) (i j k : Fin 3) (t : E) : C X p :=
  D (step p e i t) (step p e j t) (step p e k t)

lemma van {x : X} {u v w : X → ZMod p}
    (h : flat u x ∨ flat v x ∨ flat w x) : Near x (D u v w) 0 := by
  rcases h with h|h|h
  · exact ⟨_, h, fun _ ha _ hb _ _ _ _ => by simp only [Set.mem_ofPred_eq] at ha hb; simp [D, ha, hb]⟩
  · exact ⟨_, h, fun _ _ _ hb _ hc _ _ => by simp only [Set.mem_ofPred_eq] at hb hc; simp [D, hb, hc]⟩
  · exact ⟨_, h, fun _ _ _ _ _ hc _ hd => by simp only [Set.mem_ofPred_eq] at hc hd; simp [D, hc, hd]⟩

abbrev Axes (i j k : Fin 3) := ∀ l, l = i ∨ l = j ∨ l = k

lemma off {e : X → E} (he : Continuous e) {i j k} (ha : Axes i j k)
    {t : E} {x : X} (hx : e x ≠ t) : Near x (corner p e i j k t) 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hx
  have h : flat (step p e l t) x := flatCut ((continuous_apply l).comp he) hl
  apply van
  rcases ha l with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

-- A cubic grid detects the class of a coordinate corner.

def tet (c : C E p) (P : ℕ → ℕ → ℕ → E) (i j k : ℕ) : ZMod p :=
  c (P i j k) (P (i+1) j k) (P (i+1) (j+1) k) (P (i+1) (j+1) (k+1)) -
  c (P i j k) (P (i+1) j k) (P (i+1) j (k+1)) (P (i+1) (j+1) (k+1)) -
  c (P i j k) (P i (j+1) k) (P (i+1) (j+1) k) (P (i+1) (j+1) (k+1)) +
  c (P i j k) (P i (j+1) k) (P i (j+1) (k+1)) (P (i+1) (j+1) (k+1)) +
  c (P i j k) (P i j (k+1)) (P (i+1) j (k+1)) (P (i+1) (j+1) (k+1)) -
  c (P i j k) (P i j (k+1)) (P i (j+1) (k+1)) (P (i+1) (j+1) (k+1))

def square (b : B E p) (f : ℕ → ℕ → E) (i j : ℕ) : ZMod p :=
  b (f i j) (f (i+1) j) (f (i+1) (j+1)) - b (f i j) (f i (j+1)) (f (i+1) (j+1))

def total (n : ℕ) (F : ℕ → ℕ → ℕ → ZMod p) : ZMod p :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, F i j k

lemma stokes (n : ℕ) (P : ℕ → ℕ → ℕ → E) (b : B E p)
    (hb : ∀ i j k, i = 0 ∨ i = n ∨ j = 0 ∨ j = n ∨ k = 0 ∨ k = n →
      ∀ x y, b (P i j k) x y = 0) : total n (tet (δ b) P) = 0 := by
  let A := fun i j k => square b (P i) j k
  let F := fun i j k => square b (fun r s => P r j s) i k
  let G := fun i j k => square b (fun r s => P r s k) i j
  have eq (i j k) : tet (δ b) P i j k =
      (A (i+1) j k - A i j k) - (F i (j+1) k - F i j k) + (G i j (k+1) - G i j k) := by
    simp only [tet, δ, A, F, G, square]
    ring
  have a (j k) : ∑ i ∈ Finset.range n, (A (i+1) j k - A i j k) = 0 := by
    rw [Finset.sum_range_sub (fun i => A i j k)]
    simp [A, square, hb 0 j k (by simp), hb n j k (by simp)]
  have f (i k) : ∑ j ∈ Finset.range n, (F i (j+1) k - F i j k) = 0 := by
    rw [Finset.sum_range_sub (fun j => F i j k)]
    simp [F, square, hb i 0 k (by simp), hb i n k (by simp)]
  have g (i j) : ∑ k ∈ Finset.range n, (G i j (k+1) - G i j k) = 0 := by
    rw [Finset.sum_range_sub (fun k => G i j k)]
    simp [G, square, hb i j 0 (by simp), hb i j n (by simp)]
  have h (i) : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (F i (j+1) k - F i j k) = 0 := by
    rw [Finset.sum_comm]
    simp [f]
  have h' (j) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, (A (i+1) j k - A i j k) = 0 := by
    rw [Finset.sum_comm]
    simp [a]
  let U := fun i j k => A (i+1) j k - A i j k
  let V := fun i j k => F i (j+1) k - F i j k
  let W := fun i j k => G i j (k+1) - G i j k
  calc
    _ = total n U - total n V + total n W := by
      have eq' (i j k) : tet (δ b) P i j k = U i j k - V i j k + W i j k := eq i j k
      simp only [total, eq', Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 0 := by
      have hu : total n U = 0 := by
        unfold total U
        rw [Finset.sum_comm]
        simp only [h', Finset.sum_const_zero]
      simp [hu, show total n V = 0 by simp only [total, V, h, Finset.sum_const_zero],
        show total n W = 0 by simp only [total, W, g, Finset.sum_const_zero]]

def mesh (a : E) (T : ℕ → ℝ) (i j k : ℕ) : E :=
  ![a 0 + T i, a 1 + T j, a 2 + T k]

lemma count (a : E) (T : ℕ → ℝ) (n : ℕ) (h0 : T 0 < 0) (hn : 0 < T n) :
    total n (tet (corner p id 0 1 2 a) (mesh a T)) = 1 := by
  let u := fun i => cut p 0 (T i)
  have eq (i j k) : tet (corner p id 0 1 2 a) (mesh a T) i j k =
      (u (i+1) - u i) * (u (j+1) - u j) * (u (k+1) - u k) := by
    simp [tet, corner, D, step, mesh, cut, u]
  have hu : ∑ i ∈ Finset.range n, (u (i+1) - u i) = 1 := by
    rw [Finset.sum_range_sub u]
    simp [u, cut, hn, not_lt.mpr h0.le]
  simp only [total, eq, ← Finset.mul_sum, hu, mul_one]

lemma grid [Fact p.Prime] (a : E) (b : B E p) (K : Set E) (hk : IsCompact K)
    (hb : ∀ x ∉ K, ∀ y z, b x y z = 0)
    (h : ∀ x, Near x (corner p id 0 1 2 a) (δ b)) : False := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball a).mp (hk.insert a).isBounded
  have rp : 0 < R := pos_of_mem_ball (hR (mem_insert a K))
  choose U hu he using h
  obtain ⟨ε, hp, hc⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall a R)
    (c := fun x => interior (U x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / ε)
  have np : (0 : ℝ) < n := lt_trans (by positivity) hn
  let s := 2 * R / n
  have sp : 0 < s := by unfold s; positivity
  have se : s < ε := by rw [div_lt_iff₀ hp, mul_comm (n : ℝ)] at hn; exact (div_lt_iff₀ np).mpr hn
  have sn : n * s = 2 * R := by unfold s; field_simp
  let T := fun i : ℕ => (min i n : ℕ) * s - R
  have t0 : T 0 = -R := by simp [T]
  have tn : T n = R := by simp [T, sn]; ring
  have bd (i) : |T i| ≤ R := by
    have hi : (↑(min i n) : ℝ) * s ≤ n * s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right i n) sp.le
    rw [abs_le]
    unfold T
    constructor <;> linarith [show (0 : ℝ) ≤ ↑(min i n) * s by positivity]
  let P := mesh a T
  have face (i j k) (hf : i = 0 ∨ i = n ∨ j = 0 ∨ j = n ∨ k = 0 ∨ k = n) :
      ∀ y z, b (P i j k) y z = 0 := by
    apply hb
    intro hm
    have hh := (dist_pi_lt_iff rp).mp (hR (mem_insert_of_mem a hm))
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    simp [P, mesh] at h₀ h₁ h₂
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [t0, tn, abs_of_pos rp] at h₀ h₁ h₂
  have diff (i : ℕ) (hi : i < n) : dist (T (i+1)) (T i) < ε := by
    rw [Real.dist_eq]
    simp only [T, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi),
      Nat.cast_succ]
    convert se using 1
    rw [show ((i : ℝ) + 1) * s - R - (i * s - R) = s by ring, abs_of_pos sp]
  have hit (i j k) (hi : i < n) (hj : j < n) (hl : k < n) :
      tet (corner p id 0 1 2 a) P i j k = tet (δ b) P i j k := by
    have mem : P i j k ∈ closedBall a R := by
      apply (dist_pi_le_iff rp.le).mpr
      intro l
      fin_cases l <;> simp [P, mesh, bd]
    obtain ⟨x, hx⟩ := hc _ mem
    have m (u v w : ℕ) (hu : u = i ∨ u = i+1) (hv : v = j ∨ v = j+1)
        (hw : w = k ∨ w = k+1) : P u v w ∈ U x := by
      apply interior_subset
      apply hx
      apply (dist_pi_lt_iff hp).mpr
      intro l
      fin_cases l
      · rcases hu with hh|hh <;> rw [hh] <;> simp [P, mesh, hp, diff i hi]
      · rcases hv with hh|hh <;> rw [hh] <;> simp [P, mesh, hp, diff j hj]
      · rcases hw with hh|hh <;> rw [hh] <;> simp [P, mesh, hp, diff k hl]
    unfold tet
    repeat' first | (apply he x <;> apply m <;> simp) | (apply congrArg₂ (· - ·)) | (apply congrArg₂ (· + ·))
  apply one_ne_zero (α := ZMod p)
  rw [← count (p := p) a T n (by linarith) (by linarith), ← stokes n P b face]
  unfold total
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun k hk' => hit i j k (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hk')
lemma essential [Fact p.Prime] {e : X → E} (he : IsOpenEmbedding e) (a : X) :
    I (corner p e 0 1 2 (e a)) ≠ 0 := by
  classical
  intro bad
  obtain ⟨b, K, hK, hb, h⟩ := (QuotientAddGroup.eq_zero_iff (N := exacts X p) _).mp bad
  let : Nonempty X := ⟨a⟩
  let r := Function.invFun e
  have re : Function.LeftInverse r e := Function.leftInverse_invFun he.injective
  let b' : B E p := fun x y z => if x ∈ e '' K then b (r x) (r y) (r z) else 0
  have be (x y z) : b' (e x) (e y) (e z) = b x y z := by
    simp only [b', re x, re y, re z, he.injective.mem_set_image]
    split
    · rfl
    · exact (hb x (by assumption) _ _).symm
  have hc := hK.image he.continuous
  refine grid (e a) b' _ hc (fun x hx y z => if_neg hx) (fun x => ?_)
  by_cases hx : x ∈ range e
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨s, hs, hd⟩ := h u
    refine ⟨e '' s, by rw [← he.map_nhds_eq]; exact image_mem_map hs, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
    simp only [δ, be]
    exact hd i hi j hj k hk l hl
  · have ne : x ≠ e a := fun h' => hx ⟨a, h'.symm⟩
    obtain ⟨s, hs, hd⟩ := off (p := p) continuous_id (i := 0) (j := 1) (k := 2)
      (by decide) (t := e a) (x := x) ne
    have hn : x ∉ e '' K := fun h' => hx (image_subset_range _ _ h')
    refine ⟨s ∩ (e '' K)ᶜ, inter_mem hs (hc.isClosed.isOpen_compl.mem_nhds hn),
      fun i hi j hj k hk l hl => ?_⟩
    rw [hd _ hi.1 _ hj.1 _ hk.1 _ hl.1]
    simp only [δ, b', if_neg (show i ∉ e '' K from hi.2), if_neg (show j ∉ e '' K from hj.2)]
    simp

-- A compactly truncated primitive moves the center of a corner.

def joiner (u v w u' v' w' : X → ZMod p) : B X p := fun a b c =>
  (u a - u' a) * (v b - v a) * (w c - w b)
  - (u' b - u' a) * (v b - v' b) * (w c - w b)
  + (u' b - u' a) * (v' c - v' b) * (w c - w' c)

lemma changeD (u v w u' v' w' : X → ZMod p) (K : Set X) (hk : IsCompact K)
    (H : ∀ x ∉ interior K, ∃ s ∈ 𝓝 x, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      joiner u v w u' v' w' a b c = 0) : I (D u v w) = I (D u' v' w') := by
  classical
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  let B' := joiner u v w u' v' w'
  let g := fun a b c => if a ∈ K then B' a b c else 0
  refine ⟨g, K, hk, fun _ h _ _ => if_neg h, fun x => ?_⟩
  have hs : ∃ s ∈ 𝓝 x, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, g a b c = B' a b c := by
    by_cases h : x ∈ interior K
    · exact ⟨K, mem_interior_iff_mem_nhds.mp h, fun a ha _ _ _ _ => if_pos ha⟩
    obtain ⟨s, hs, ht⟩ := H x h
    refine ⟨s, hs, fun a ha b hb c hc => ?_⟩
    simp [g, B', ht a ha b hb c hc]
  obtain ⟨s, hs, ht⟩ := hs
  refine ⟨s, hs, fun a ha b hb c hc d hd => ?_⟩
  rw [δ, ht b hb c hc d hd, ht a ha c hc d hd, ht a ha b hb d hd, ht a ha b hb c hc]
  simp only [Pi.sub_apply, D, B', joiner]
  ring

lemma move [PreconnectedSpace X] {e : X → E} (he : IsOpenEmbedding e)
    {i j k} (ha : Axes i j k) (x y : X) :
    I (corner p e i j k (e x)) = I (corner p e i j k (e y)) := by
  suffices h : IsLocallyConstant (fun z => I (corner p e i j k (e z))) from
    h.apply_eq_of_preconnectedSpace x y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (he.isOpen_range.mem_nhds (mem_range_self a))
  have hk : IsCompact (e ⁻¹' closedBall (e a) r) := by
    rw [he.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hsub]
    exact isCompact_closedBall _ _
  filter_upwards [he.continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (e a) hr)] with b hb
  apply changeD _ _ _ _ _ _ _ hk
  intro t ht
  have hn : ¬dist (e t) (e a) < r := by
    intro hh
    exact ht (mem_interior_iff_mem_nhds.mpr (he.continuous.continuousAt.preimage_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hh) ball_subset_closedBall)))
  rw [dist_pi_lt_iff hr] at hn
  push Not at hn
  obtain ⟨l, hl⟩ := hn
  have hl' := (dist_pi_lt_iff hr).mp (show dist (e b) (e a) < r from hb) l
  rw [Real.dist_eq, abs_lt] at hl'
  rw [Real.dist_eq, le_abs] at hl
  have hc : ∃ c, ∀ᶠ z in 𝓝 t, step p e l (e b) z = c ∧ step p e l (e a) z = c := by
    have hc := (continuous_apply l).comp he.continuous
    rcases hl with h|h
    · refine ⟨1, ?_⟩
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
        (show max (e b l) (e a l) < e t l by rw [max_lt_iff]; constructor <;> linarith))] with z hz
      obtain ⟨h1, h2⟩ := max_lt_iff.mp (show max (e b l) (e a l) < e z l from hz)
      simp [step, cut, h1, h2]
    · refine ⟨0, ?_⟩
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
        (show e t l < min (e b l) (e a l) by rw [lt_min_iff]; constructor <;> linarith))] with z hz
      obtain ⟨h1, h2⟩ := lt_min_iff.mp (show e z l < min (e b l) (e a l) from hz)
      simp [step, cut, not_lt.mpr h1.le, not_lt.mpr h2.le]
  obtain ⟨c, hc⟩ := hc
  refine ⟨_, hc, fun u hu v hv w hw => ?_⟩
  rcases ha l with rfl|rfl|rfl
  · simp [joiner, hu.1, hu.2, hv.2]
  · simp [joiner, hu.1, hv.1, hv.2, hw.2]
  · simp [joiner, hv.1, hw.1, hw.2]

-- On a compact subset of the flat locus we can preserve values locally.

variable {e : X → E}

def agrees (e : X → E) (s : Finset ℝ) (x y : X) :=
  ∀ i : Fin 3, ∀ r ∈ s, (r < e x i ↔ r < e y i)

def tiled (e : X → E) (s : Finset ℝ) (u : X → ZMod p) :=
  ∀ x y, agrees e s x y → u x = u y

lemma tile (he : IsOpenEmbedding e) {K : Set X} (hk : IsCompact K)
    (u : X → ZMod p) (hu : ∀ x ∈ K, flat u x) (avoid : Finset ℝ) :
    ∃ (s : Finset ℝ) (v : X → ZMod p), Disjoint s avoid ∧ tiled e s v ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, v y = u y := by
  classical
  have localbox (x : X) (hx : x ∈ K) :
      ∃ (s : Finset ℝ) (U : Set X), Disjoint s avoid ∧ U ∈ 𝓝 x ∧
        ∀ y ∈ U, ∀ z, agrees e s y z → u z = u x := by
    have hem : e '' {y | u y = u x} ∈ 𝓝 (e x) := by
      rw [← he.map_nhds_eq]
      exact image_mem_map (hu x hx)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hem
    have pick (a b : ℝ) (h : a < b) : ∃ t ∈ Ioo a b, t ∉ avoid :=
      (Ioo_infinite h).exists_notMem_finset avoid
    choose l hl la using fun i => pick (e x i - r) (e x i) (by linarith)
    choose m hm ma using fun i => pick (e x i) (e x i + r) (by linarith)
    let U := {y | ∀ i, e y i ∈ Ioo (l i) (m i)}
    refine ⟨Finset.univ.image l ∪ Finset.univ.image m, U, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro t ht
      rcases Finset.mem_union.mp ht with ht|ht
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact la i
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact ma i
    · exact (eventually_all.mpr fun i => ((continuous_apply i).comp he.continuous).continuousAt
        |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨(hl i).2, (hm i).1⟩) :
          ∀ᶠ y in 𝓝 x, ∀ i, e y i ∈ Ioo (l i) (m i))
    intro y hy z hz
    have hin : e z ∈ ball (e x) r := by
      apply (dist_pi_lt_iff hr).mpr
      intro i
      have h1 := (hz i (l i) (by simp)).mp (hy i).1
      have h2 := not_lt.mp (mt (hz i (m i) (by simp)).mpr (not_lt.mpr (hy i).2.le))
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(hl i).1, (hm i).2]
    exact (he.injective.mem_set_image.mp (hb hin) : u z = u x)
  choose s U hs hU heq using localbox
  obtain ⟨t, ht⟩ := hk.elim_nhds_subcover' (fun x hx => interior (U x hx))
    (fun x hx => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hU x hx)))
  let b := t.biUnion fun x => s x x.2
  let key := fun (x : X) (i : Fin 3) (r : ↥b) => r.val < e x i
  let v := fun x => Function.extend key u (fun _ => 0) (key x)
  refine ⟨b, v, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro r hr
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hr
    exact Finset.disjoint_left.mp (hs _ x.2) hx
  · intro x y h
    have : key x = key y := by funext i r; exact propext (h i r r.2)
    exact congrArg (fun z => Function.extend key u (fun _ => 0) z) this
  · intro x hx
    obtain ⟨a, ha, hax⟩ := mem_iUnion₂.mp (ht hx)
    have H : ∀ᶠ y in 𝓝 x, ∀ z, agrees e b y z → u z = u y := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hax] with y hy
      intro z hz
      refine (heq _ a.2 _ hy z (fun i r hr => hz i r ?_)).trans
        (heq _ a.2 _ hy y (fun _ _ _ => Iff.rfl)).symm
      exact Finset.mem_biUnion.mpr ⟨a, ha, hr⟩
    filter_upwards [H] with y hy
    unfold v Function.extend
    split
    next h =>
      apply hy
      intro i r hr
      exact Iff.of_eq (congrFun (congrFun (Classical.choose_spec h) i) ⟨r, hr⟩).symm
    next h => exact (h ⟨y, rfl⟩).elim

lemma strata (he : Continuous e) (s : Finset ℝ) (x : X) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, (∀ i, e x i ∈ s → (e x i < e y i ↔ e x i < e z i)) →
      agrees e s y z := by
  classical
  have H : ∀ᶠ y in 𝓝 x, ∀ i, ∀ t ∈ s, e x i ≠ t → (t < e y i ↔ t < e x i) := by
    refine eventually_all.mpr fun i => (eventually_all_finite s.finite_toSet).mpr fun t _ => ?_
    by_cases h : e x i = t
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hc := (continuous_apply i).comp he
    rcases lt_or_gt_of_ne h with h|h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact fun _ => iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr h.le)
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact fun _ => iff_of_true hy h
  refine ⟨_, H, fun y hy z hz h i t ht => ?_⟩
  by_cases a : e x i = t
  · subst t; exact h i ht
  exact (hy i t ht a).trans (hz i t ht a).symm

lemma active {u : X → ZMod p} {s : Finset ℝ} (he : Continuous e)
    (hu : tiled e s u) {x} (h : ¬flat u x) : ∃ i, e x i ∈ s := by
  by_contra! hn
  obtain ⟨U, hU, heq⟩ := strata he s x
  apply h
  filter_upwards [hU] with y hy
  exact hu y x (heq _ hy _ (mem_of_mem_nhds hU) (fun i hi => (hn i hi).elim))

lemma slope {u : X → ZMod p} {s : Finset ℝ} (he : Continuous e)
    (hu : tiled e s u) {x} (i : Fin 3) (hl : ∀ j, e x j ∈ s → j = i) :
    ∃ d : ZMod p, ∀ᶠ y in 𝓝 x, u y = u x + d * step p e i (e x) y := by
  classical
  obtain ⟨U, hU, heq⟩ := strata he s x
  have hh (y) (hy : y ∈ U) (z) (hz : z ∈ U)
      (h : e x i < e y i ↔ e x i < e z i) : u y = u z := by
    refine hu y z (heq _ hy _ hz ?_)
    intro j hj
    rw [hl j hj]; exact h
  by_cases h : ∃ z ∈ U, e x i < e z i
  · obtain ⟨z, hz, h⟩ := h
    refine ⟨u z - u x, ?_⟩
    filter_upwards [hU] with y hy
    by_cases a : e x i < e y i
    · rw [hh y hy z hz (iff_of_true a h)]
      simp [step, cut, a]
    · rw [hh y hy x (mem_of_mem_nhds hU) (iff_of_false a (lt_irrefl _))]
      simp [step, cut, a]
  · refine ⟨0, ?_⟩
    filter_upwards [hU] with y hy
    simpa using hh y hy x (mem_of_mem_nhds hU)
      (iff_of_false (fun a => h ⟨y, hy, a⟩) (lt_irrefl _))

structure Trio (X : Type) (p : ℕ) where
  u : X → ZMod p
  v : X → ZMod p
  w : X → ZMod p

def Trio.c (F : Trio X p) := D F.u F.v F.w
def calm (F : Trio X p) (x : X) := flat F.u x ∨ flat F.v x ∨ flat F.w x
def pts (F : Trio X p) := {x | ¬calm F x}
def model (e : X → E) (F : Trio X p) (x : X) :=
  ∃ i j k, Axes i j k ∧ ∃ n : ℕ, Near x F.c (n • corner p e i j k (e x))
def keep (F H : Trio X p) (x : X) :=
  (flat F.u x ∧ H.u =ᶠ[𝓝 x] F.u) ∨ (flat F.v x ∧ H.v =ᶠ[𝓝 x] F.v) ∨
    (flat F.w x ∧ H.w =ᶠ[𝓝 x] F.w)

lemma tiles [NeZero p] {e : X → E} (he : IsOpenEmbedding e)
    (F : Trio X p) {K : Set X} (hk : IsCompact K) (hK : ∀ x ∈ K, calm F x) :
    ∃ H : Trio X p, (∀ x ∈ K, keep F H x) ∧ (pts H).Finite ∧ ∀ x ∈ pts H, model e H x := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨L, hl, hL, ls⟩ := exists_compact_between
    (hk.diff ((openFlat F.v).union (openFlat F.w))) (openFlat F.u)
    (fun x hx => (hK x hx.1).resolve_right hx.2)
  obtain ⟨M, hm, hM, ms⟩ := exists_compact_between
    (hk.diff ((show IsOpen (interior L) from isOpen_interior).union (openFlat F.w))) (openFlat F.v) (by
      intro x hx
      by_contra hv
      exact hx.2 (.inl (hL ⟨hx.1, fun h => hx.2 (.inr (h.resolve_left hv))⟩)))
  let N := K \ (interior L ∪ interior M)
  have ns (x) (hx : x ∈ N) : flat F.w x := by
    by_contra hw
    exact hx.2 (.inr (hM ⟨hx.1, fun h => hx.2 (.inl (h.resolve_right hw))⟩))
  obtain ⟨s, u, _, hu, eu⟩ := tile he hl F.u (fun _ hx => ls hx) ∅
  obtain ⟨t, v, hts, hv, ev⟩ := tile he hm F.v (fun _ hx => ms hx) s
  obtain ⟨r, w, hr, hw, ew⟩ := tile he (hk.diff (isOpen_interior.union isOpen_interior))
    F.w ns (s ∪ t)
  let H : Trio X p := ⟨u, v, w⟩
  have act (x) (hx : x ∈ pts H) : ∃ i j k, e x i ∈ s ∧ e x j ∈ t ∧ e x k ∈ r ∧
      Axes i j k ∧ (∀ l, e x l ∈ s → l = i) ∧ (∀ l, e x l ∈ t → l = j) ∧
        (∀ l, e x l ∈ r → l = k) := by
    obtain ⟨i, hi⟩ := active he.continuous hu (x := x) (fun h => hx (.inl h))
    obtain ⟨j, hj⟩ := active he.continuous hv (x := x) (fun h => hx (.inr (.inl h)))
    obtain ⟨k, hkk⟩ := active he.continuous hw (x := x) (fun h => hx (.inr (.inr h)))
    have st (l) (hs : e x l ∈ s) (ht : e x l ∈ t) := Finset.disjoint_left.mp hts ht hs
    have sr (l) (hs : e x l ∈ s) (hr' : e x l ∈ r) :=
      Finset.disjoint_left.mp hr hr' (Finset.mem_union_left _ hs)
    have tr (l) (ht : e x l ∈ t) (hr' : e x l ∈ r) :=
      Finset.disjoint_left.mp hr hr' (Finset.mem_union_right _ ht)
    have ij : i ≠ j := fun h => st i hi (h.symm ▸ hj)
    have ik : i ≠ k := fun h => sr i hi (h.symm ▸ hkk)
    have jk : j ≠ k := fun h => tr j hj (h.symm ▸ hkk)
    have ax : Axes i j k := by intro l; omega
    refine ⟨i, j, k, hi, hj, hkk, ax, ?_, ?_, ?_⟩
    · intro l h
      rcases ax l with rfl|rfl|rfl
      · rfl
      · exact (st l h hj).elim
      · exact (sr l h hkk).elim
    · intro l h
      rcases ax l with rfl|rfl|rfl
      · exact (st l hi h).elim
      · rfl
      · exact (tr l h hkk).elim
    · intro l h
      rcases ax l with rfl|rfl|rfl
      · exact (sr l hi h).elim
      · exact (tr l hj h).elim
      · rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x hx
    by_cases a : x ∈ interior L ∪ interior M
    · rcases a with a|a
      · exact .inl ⟨ls (interior_subset a), eu x (interior_subset a)⟩
      · exact .inr (.inl ⟨ms (interior_subset a), ev x (interior_subset a)⟩)
    exact .inr (.inr ⟨ns x ⟨hx,a⟩, ew x ⟨hx,a⟩⟩)
  · have hf : {y : E | ∀ i, y i ∈ s ∪ t ∪ r}.Finite :=
      Set.Finite.pi' (ι := Fin 3) (κ := fun _ => ℝ) (t := fun _ => ↑(s ∪ t ∪ r : Finset ℝ))
        (fun _ => (s ∪ t ∪ r : Finset ℝ).finite_toSet)
    apply (hf.preimage he.injective.injOn).subset
    intro x hx l
    obtain ⟨i,j,k,hi,hj,hₖ,ax,_⟩ := act x hx
    rcases ax l with rfl|rfl|rfl <;> simp [*]
  intro x hx
  obtain ⟨i,j,k,_,_,_,ax,ai,aj,ak⟩ := act x hx
  obtain ⟨a, ha⟩ := slope he.continuous hu i ai
  obtain ⟨b, hb⟩ := slope he.continuous hv j aj
  obtain ⟨c, hc⟩ := slope he.continuous hw k ak
  refine ⟨i, j, k, ax, (a*b*c).val, _, (ha.and (hb.and hc)),
    fun y hy z hz l hl' m hm' => ?_⟩
  change D u v w y z l m = _
  simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, corner, D,
    hy.1, hz.1, hz.2.1, hl'.2.1, hl'.2.2, hm'.2.2]
  ring

-- Equivariant modifications in finitely many patches with disjoint translates.

structure Cyc (X : Type) [TopologicalSpace X] (p : ℕ) where
  g : ZMod p → X ≃ₜ X
  zero : ∀ x, g 0 x = x
  add : ∀ i j x, g (i+j) x = g i (g j x)
  free : ∀ x, (∃ i, g i x ≠ x) → Function.Injective (fun j => g j x)

def cyclic (f : X ≃ₜ X) (hp : p.Prime) (h : ∀ x, f^[p] x = x) : Cyc X p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let g := fun i : ZMod p => f ^ i.val
  have iter (n : ℕ) (x : X) : (f ^ n) x = f^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']
  have add (i j : ZMod p) (x : X) : g (i+j) x = g i (g j x) := by
    have hx : Function.IsPeriodicPt f p x := h x
    simp only [g, iter, ZMod.val_add, hx.iterate_mod_apply, Function.iterate_add_apply]
  have zero (x : X) : g 0 x = x := by simp [g]
  refine ⟨g, zero, add, fun x hm i j hij => ?_⟩
  have per : Function.IsPeriodicPt f p x := h x
  have hmp : Function.minimalPeriod f x = p := by
    rcases (Nat.dvd_prime hp).mp per.minimalPeriod_dvd with hv|hv
    · obtain ⟨l, hl⟩ := hm
      have hf : f x = x := Function.minimalPeriod_eq_one_iff_isFixedPt.mp hv
      exact (hl ((iter _ _).trans (Function.iterate_fixed hf l.val))).elim
    exact hv
  have hij' : g (i-j) x = x := by
    apply (g j).injective
    rw [← add, show j+(i-j) = i by abel, show g i x = g j x from hij]
  have dv := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    (show Function.IsPeriodicPt f (i-j).val x from (iter _ _).symm.trans hij')
  rw [hmp] at dv
  exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt dv (ZMod.val_lt _)))

namespace Cyc
variable (G : Cyc X p)
def trav (x : X) := ∃ i, G.g i x ≠ x
def sat (U : Set X) := {x | ∃ i, G.g i x ∈ U}
def thin (U : Set X) := ∀ (x : X) (i j), G.g i x ∈ U → G.g j x ∈ U → i = j
def inv (u : X → ZMod p) := ∀ i x, u (G.g i x) = u x

lemma plus (U : Set X) (i) (x : X) : G.g i x ∈ G.sat U ↔ x ∈ G.sat U := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j+i, by rw [G.add]; exact hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j-i, by rw [← G.add, sub_add_cancel]; exact hj⟩

lemma sub (U : Set X) : U ⊆ G.sat U := fun x hx => ⟨0, by rw [G.zero]; exact hx⟩
lemma openSat {U : Set X} (h : IsOpen U) : IsOpen (G.sat U) := by
  have : G.sat U = ⋃ i, (G.g i) ⁻¹' U := by ext; simp [sat]
  rw [this]; exact isOpen_iUnion fun i => h.preimage (G.g i).continuous

lemma symm (i) (x : X) : G.g (-i) (G.g i x) = x := by rw [← G.add, neg_add_cancel, G.zero]

lemma hit [NeZero p] {U : Set X} (h : IsCompact U) : IsCompact (G.sat U) := by
  have : G.sat U = ⋃ i, (G.g i) ⁻¹' U := by ext; simp [sat]
  rw [this]; exact isCompact_iUnion fun i => (G.g i).isCompact_preimage.mpr h

lemma thinAround [T2Space X] [NeZero p] {x : X} (hx : G.trav x) :
    ∃ V ∈ 𝓝 x, G.thin V := by
  have H : ∀ᶠ y in 𝓝 (x,x), ∀ i, i ≠ (0 : ZMod p) → G.g i y.1 ≠ y.2 := by
    refine eventually_all.mpr fun i => ?_
    by_cases a : i = 0
    · exact Eventually.of_forall fun _ h => (h a).elim
    have h : G.g i x ≠ x := fun eq => a (G.free x hx (eq.trans (G.zero x).symm))
    exact ((isClosed_eq ((G.g i).continuous.comp (continuous_fst (Y := X))) continuous_snd
      ).isOpen_compl.eventually_mem (x := (x,x)) h).mono fun _ hy _ => hy
  rw [nhds_prod_eq] at H
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp H
  refine ⟨U ∩ V, inter_mem hU hV, fun y i j hi hj => ?_⟩
  by_contra ne
  apply h (show (G.g i y, G.g j y) ∈ U ×ˢ V from ⟨hi.1, hj.2⟩) (j-i) (sub_ne_zero.mpr (Ne.symm ne))
  change G.g (j-i) (G.g i y) = G.g j y
  rw [← G.add, sub_add_cancel]

def liftFn (u : X → ZMod p) (x : X) : ZMod p := by
  classical
  exact if ∀ i, u (G.g i x) = u x then u x else 0

lemma liftInv (u : X → ZMod p) : G.inv (G.liftFn u) := by
  intro i x
  have h : (∀ j, u (G.g j (G.g i x)) = u (G.g i x)) ↔ ∀ j, u (G.g j x) = u x := by
    simp only [← G.add]
    constructor
    · intro a j
      have h1 := a (j-i)
      have h2 := a (-i)
      rw [sub_add_cancel] at h1
      rw [neg_add_cancel, G.zero] at h2
      exact h1.trans h2.symm
    · intro a j; exact (a (j+i)).trans (a i).symm
  unfold liftFn
  by_cases h' : ∀ j, u (G.g j x) = u x
  · rw [if_pos (h.mpr h'), if_pos h', h' i]
  · rw [if_neg (mt h.mp h'), if_neg h']

lemma liftFlat [NeZero p] {u : X → ZMod p} {x : X} (hx : ¬G.trav x) (hu : flat u x) :
    flat (G.liftFn u) x := by
  refine flat_of (a := u x) ?_
  have h : ∀ᶠ y in 𝓝 x, ∀ i, u (G.g i y) = u x := by
    refine eventually_all.mpr fun i => ?_
    have hs : {y | u y = u x} ∈ 𝓝 (G.g i x) := by
      rw [show G.g i x = x by by_contra hh; exact hx ⟨i,hh⟩]
      exact hu
    exact (G.g i).continuous.continuousAt.preimage_mem_nhds hs
  filter_upwards [h, show ∀ᶠ y in 𝓝 x, u y = u x from hu] with y hy ha
  exact (if_pos (show ∀ i, u (G.g i y) = u y from fun i => (hy i).trans ha.symm)).trans ha

end Cyc

namespace Cyc
variable (G : Cyc X p)

def same (F : Trio X p) := G.inv F.u ∧ G.inv F.v ∧ G.inv F.w

def patch (D : Set X) (u v : X → ZMod p) (x : X) : ZMod p := by
  classical
  exact if h : ∃ i, G.g i x ∈ D then v (G.g h.choose x) else u x

lemma onPatch {D : Set X} (hd : G.thin D) (u v : X → ZMod p) (i) (x : X)
    (hx : G.g i x ∈ D) : G.patch D u v x = v (G.g i x) := by
  have h : ∃ j, G.g j x ∈ D := ⟨i,hx⟩
  unfold patch
  rw [dif_pos h, hd x h.choose i h.choose_spec hx]

lemma noPatch {D : Set X} (u v : X → ZMod p) {x} (hx : x ∉ G.sat D) :
    G.patch D u v x = u x := dif_neg hx

lemma invPatch {D : Set X} (hd : G.thin D) {u : X → ZMod p}
    (hu : G.inv u) (v : X → ZMod p) : G.inv (G.patch D u v) := by
  intro i x
  by_cases h : x ∈ G.sat D
  · obtain ⟨j,hj⟩ := h
    rw [G.onPatch hd _ _ j x hj,
      G.onPatch hd _ _ (j-i) (G.g i x) (by rw [← G.add, sub_add_cancel]; exact hj),
      ← G.add, sub_add_cancel]
  rw [G.noPatch _ _ (mt (G.plus D i x).mp h), G.noPatch _ _ h, hu]

lemma liftCalm {F : Trio X p} (hf : G.same F) (i) {x} (h : calm F (G.g i x)) :
    calm F x := by
  have aux (u) (hu : G.inv u) (ha : flat u (G.g i x)) : flat u x := by
    have hh := (G.g i).continuous.continuousAt (x := x) |>.eventually
      (show ∀ᶠ y in 𝓝 (G.g i x), u y = u (G.g i x) from ha)
    exact hh.mono fun y hy => (hu i y).symm.trans (hy.trans (hu i x))
  exact h.imp (aux _ hf.1) (Or.imp (aux _ hf.2.1) (aux _ hf.2.2))

lemma edge [NeZero p] [T2Space X] {D L : Set X} (hL : IsCompact L) (hl : G.thin L)
    (ds : D ⊆ L) {x} (hx : x ∈ L) {u v : X → ZMod p}
    (hh : flat u x ∧ v =ᶠ[𝓝 x] u) : flat (G.patch D u v) x := by
  have ht : ∀ᶠ y in 𝓝 x, ∀ i, G.g i y ∈ D → i = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ _ => hi
    have hn : G.g i x ∉ L := fun h => hi (hl x _ _ h (by rw [G.zero]; exact hx))
    filter_upwards [(G.g i).continuous.continuousAt.preimage_mem_nhds
      (hL.isClosed.isOpen_compl.mem_nhds hn)] with y hy
    exact fun h => (hy (ds h)).elim
  refine flat_of (a := u x) ?_
  filter_upwards [ht, hh.2, show ∀ᶠ y in 𝓝 x, u y = u x from hh.1] with y hy he hu
  unfold patch
  split
  next h => rw [hy _ h.choose_spec, G.zero, he, hu]
  next => exact hu

def good (e : X → E) (a : X) (F : Trio X p) (U : Set X) :=
  G.same F ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, F.u x = 0) ∧ Near a F.c (corner p e 0 1 2 (e a)) ∧
  (pts F \ U).Finite ∧ ∀ x ∈ pts F \ U, x ≠ a → G.trav x ∧ ∃ i, model (e ∘ G.g i) F x

lemma pullModel {e : X → E} {F H : Trio X p} {x} {i}
    (h : model e H (G.g i x))
    (he : ∀ᶠ y in 𝓝 x, F.u y = H.u (G.g i y) ∧ F.v y = H.v (G.g i y) ∧
      F.w y = H.w (G.g i y)) : model (e ∘ G.g i) F x := by
  obtain ⟨l,j,k,ha,n,s,hs,hd⟩ := h
  refine ⟨l,j,k,ha,n,_,he.and ((G.g i).continuous.continuousAt.preimage_mem_nhds hs),
    fun a ha' b hb c hc d hd' => ?_⟩
  simp only [Trio.c, D, ha'.1.1, hb.1.1, hb.1.2.1, hc.1.2.1, hc.1.2.2, hd'.1.2.2]
  exact hd _ ha'.2 _ hb.2 _ hc.2 _ hd'.2

def region (U : Set X) := ∀ i x, G.g i x ∈ U ↔ x ∈ U

end Cyc

namespace Cyc
variable (G : Cyc X p)
lemma shrink [T2Space X] [Fact p.Prime] {e : X → E} (he : IsOpenEmbedding e)
    {a : X} (ha : ¬G.trav a) {U V T : Set X} (ho : IsOpen U) (hi : G.region U)
    (hv : IsOpen V) (ht : G.thin V) (hc : IsCompact T) (ts : T ⊆ V)
    {F : Trio X p} (hf : G.good e a F (G.sat T ∪ U)) :
    ∃ J, G.good e a J U := by
  classical
  obtain ⟨hs,⟨K,hK,hk⟩,hn,hf,hm⟩ := hf
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨L,hL,h1,h2⟩ := exists_compact_between
    (hc.union (hf.inter_of_left V).isCompact) hv (union_subset ts inter_subset_right)
  let D := interior L
  have dL : D ⊆ L := interior_subset
  have td : T ⊆ D := subset_union_left.trans h1
  have tl : G.thin L := fun x i j s t => ht x i j (h2 s) (h2 t)
  have th : G.thin D := fun x i j s t => tl x i j (dL s) (dL t)
  have na : a ∉ G.sat L := by
    rintro ⟨i,h⟩
    have eq (j) : G.g j a = a := by by_contra h'; exact ha ⟨j,h'⟩
    rw [eq] at h
    exact one_ne_zero (tl a 1 0 (by rw [eq]; exact h) (by rw [eq]; exact h))
  have hd : ∀ x ∈ L \ (D ∪ U), calm F x := by
    intro x hx
    by_contra hh
    have nx : x ∉ G.sat T := by
      rintro ⟨i,h⟩
      have iz := tl x i 0 (dL (td h)) (by rw [G.zero]; exact hx.1)
      rw [iz,G.zero] at h
      exact hx.2 (.inl (td h))
    exact hx.2 (.inl (h1 (.inr ⟨⟨hh, fun h => h.elim nx (fun u => hx.2 (.inr u))⟩,h2 hx.1⟩)))
  obtain ⟨H,keepH,finH,modH⟩ := tiles he F (hL.diff (isOpen_interior.union ho)) hd
  let J : Trio X p := ⟨G.patch D F.u H.u, G.patch D F.v H.v, G.patch D F.w H.w⟩
  have js : G.same J := ⟨G.invPatch th hs.1 _, G.invPatch th hs.2.1 _, G.invPatch th hs.2.2 _⟩
  have out {x} (hx : x ∉ G.sat L) : J.u x = F.u x ∧ J.v x = F.v x ∧ J.w x = F.w x := by
    have h : x ∉ G.sat D := by rintro ⟨i,hi⟩; exact hx ⟨i,dL hi⟩
    exact ⟨G.noPatch _ _ h, G.noPatch _ _ h, G.noPatch _ _ h⟩
  have sameout {x} (hx : x ∉ G.sat L) : Near x J.c F.c := by
    refine ⟨(G.sat L)ᶜ, (G.hit hL).isClosed.isOpen_compl.mem_nhds hx,
      fun b hb c hc' d hd' f hf' => ?_⟩
    simp only [Trio.c,NewmanGrid.D, (out hb).1,(out hc').1,(out hc').2.1,(out hd').2.1,
      (out hd').2.2,(out hf').2.2]
  have edgeH (x) (hx : x ∈ L \ (D ∪ U)) : calm J x := by
    rcases keepH x hx with h|h|h
    · exact .inl (G.edge hL tl dL hx.1 h)
    · exact .inr (.inl (G.edge hL tl dL hx.1 h))
    · exact .inr (.inr (G.edge hL tl dL hx.1 h))
  have get (x) (hx : x ∈ pts J \ U) :
      (x ∈ pts F \ (G.sat T ∪ U) ∧ x ∉ G.sat L) ∨
      ∃ i, G.g i x ∈ pts H ∧ G.trav x ∧ model (e ∘ G.g i) J x := by
    by_cases h : x ∈ G.sat L
    · obtain ⟨i,hi'⟩ := h
      have hh : G.g i x ∈ D := by
        by_contra h'
        exact hx.1 (G.liftCalm js i (edgeH _ ⟨hi', fun hh => hh.elim h'
          (fun hu => hx.2 ((hi i x).mp hu))⟩))
      have loc : ∀ᶠ y in 𝓝 x, J.u y = H.u (G.g i y) ∧ J.v y = H.v (G.g i y) ∧
          J.w y = H.w (G.g i y) := by
        filter_upwards [(G.g i).continuous.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hh)] with y hy
        exact ⟨G.onPatch th _ _ i y hy, G.onPatch th _ _ i y hy, G.onPatch th _ _ i y hy⟩
      have act : G.g i x ∈ pts H := by
        intro hy
        apply hx.1
        have aux {u v : X → ZMod p} (eq : ∀ᶠ y in 𝓝 x, u y = v (G.g i y))
            (hv : flat v (G.g i x)) : flat u x := by
          apply flat_of (a := v (G.g i x))
          filter_upwards [eq, (G.g i).continuous.continuousAt.preimage_mem_nhds
            (show {z | v z = v (G.g i x)} ∈ 𝓝 (G.g i x) from hv)] with y he' hy'
          exact he'.trans hy'
        exact hy.imp (aux (loc.mono fun _ hl => hl.1)) (Or.imp
          (aux (loc.mono fun _ hl => hl.2.1)) (aux (loc.mono fun _ hl => hl.2.2)))
      have tr : G.trav x := by
        by_contra nh
        have h' (j) : G.g j x = G.g i x := by
          have h'' (l) : G.g l x = x := by by_contra ne; exact nh ⟨l,ne⟩
          rw [h'', h'']
        exact one_ne_zero (th x 1 0 (by rw [h' 1]; exact hh) (by rw [h' 0]; exact hh))
      exact .inr ⟨i,act,tr,G.pullModel (modH _ act) loc⟩
    · refine .inl ⟨⟨?_, fun hh => hh.elim ?_ hx.2⟩,h⟩
      · intro hc'
        apply hx.1
        have he' := (G.hit hL).isClosed.isOpen_compl.mem_nhds h
        have aux {u v : X → ZMod p} (eq : ∀ y ∉ G.sat L, u y = v y)
            (hv : flat v x) : flat u x := by
          refine flat_of (a := v x) ?_
          filter_upwards [he',show ∀ᶠ y in 𝓝 x, v y = v x from hv] with y hy hv'
          exact (eq y hy).trans hv'
        exact hc'.imp (aux (fun _ hy => (out hy).1)) (Or.imp
          (aux (fun _ hy => (out hy).2.1)) (aux (fun _ hy => (out hy).2.2)))
      · rintro ⟨i,h'⟩; exact h ⟨i,dL (td h')⟩
  refine ⟨J,js,⟨K ∪ G.sat L, hK.union (G.hit hL), fun x hx => ?_⟩, ?_,?_,?_⟩
  · exact (out (fun h => hx (.inr h))).1.trans (hk x (fun h => hx (.inl h)))
  · obtain ⟨s,hs',h'⟩ := sameout na
    obtain ⟨t,ht',h''⟩ := hn
    exact ⟨s ∩ t,inter_mem hs' ht',fun b hb c hc' d hd' f hf' =>
      (h' b hb.1 c hc'.1 d hd'.1 f hf'.1).trans (h'' b hb.2 c hc'.2 d hd'.2 f hf'.2)⟩
  · apply (hf.union (show (G.sat (pts H)).Finite by
      have eq : G.sat (pts H) = ⋃ i, (G.g i) ⁻¹' pts H := by ext; simp [sat]
      rw [eq]; exact finite_iUnion fun i => finH.preimage (G.g i).injective.injOn)).subset
    intro x hx
    rcases get x hx with h|⟨i,h,_⟩
    · exact .inl h.1
    · exact .inr ⟨i,h⟩
  · intro x hx ne
    rcases get x hx with ⟨h,h'⟩|⟨i,_,h⟩
    · obtain ⟨tr,i,j,k,l,ax,n,t,ht',h''⟩ := hm x h ne
      obtain ⟨s,hs',h'''⟩ := sameout h'
      exact ⟨tr,i,j,k,l,ax,n,s ∩ t,inter_mem hs' ht',fun b hb c hc' d hd' f hf' =>
        (h''' b hb.1 c hc'.1 d hd'.1 f hf'.1).trans (h'' b hb.2 c hc'.2 d hd'.2 f hf'.2)⟩
    · exact ⟨h.1,i,h.2⟩

end Cyc

namespace Cyc
variable (G : Cyc X p) [T2Space X] [Fact p.Prime]
lemma finishTiles {e : X → E} (he : IsOpenEmbedding e)
    {a : X} (ha : ¬G.trav a) (F : Trio X p) (hs : G.same F)
    (hk : ∃ K, IsCompact K ∧ ∀ x ∉ K, F.u x = 0)
    (hn : Near a F.c (corner p e 0 1 2 (e a))) (h0 : ∀ x ∈ pts F, x ≠ a → G.trav x)
    (iso : ∀ᶠ x in 𝓝 a, x ∈ pts F → x = a) :
    ∃ J, G.good e a J ∅ := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  have pc : IsCompact (pts F) := by
    obtain ⟨K,hK,hu⟩ := hk
    have cl : IsClosed (pts F) := ((openFlat F.u).union
      ((openFlat F.v).union (openFlat F.w))).isClosed_compl
    apply hK.of_isClosed_subset cl
    intro x hx
    by_contra hh
    exact hx (.inl (flat_of (a := 0) (mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hh)
      (fun y hy => hu y hy))))
  obtain ⟨O,ho,oo,ao⟩ := mem_nhds_iff.mp iso
  let P := pts F \ O
  have hh (x) (hx : x ∈ P) : ∃ V T : Set X, IsOpen V ∧ G.thin V ∧ IsCompact T ∧
      T ⊆ V ∧ x ∈ interior T := by
    obtain ⟨S,hS,h⟩ := G.thinAround (h0 x hx.1 (fun e => hx.2 (e.symm ▸ ao)))
    have xS := mem_interior_iff_mem_nhds.mpr hS
    obtain ⟨L,hL,hl,ls⟩ := exists_compact_between isCompact_singleton isOpen_interior
      (singleton_subset_iff.mpr xS)
    exact ⟨_,L,isOpen_interior,fun y i j s t => h y i j (interior_subset s) (interior_subset t),
      hL,ls,hl rfl⟩
  choose V T vo vt tc ts ti using hh
  let A (x : P) := T x x.2
  let U (s : Finset P) := ⋃ x ∈ s, G.sat (interior (A x))
  have ih (s : Finset P) : ∀ J, G.good e a J (U s) → ∃ J', G.good e a J' ∅ := by
    induction s using Finset.induction_on with
    | empty =>
      intro J h
      exact ⟨J,by simpa [U] using h⟩
    | @insert x s _ ind =>
      intro J h
      have incl : U (insert x s) ⊆ G.sat (A x) ∪ U s := by
        intro y hy
        obtain ⟨z,hz,hmem⟩ := mem_iUnion₂.mp hy
        rcases Finset.mem_insert.mp hz with hzx|hz
        · subst z
          obtain ⟨i,h⟩ := hmem
          exact .inl ⟨i, interior_subset h⟩
        exact .inr (mem_iUnion₂.mpr ⟨z,hz,hmem⟩)
      obtain ⟨ss,ck,n,ff,mm⟩ := h
      have sub : pts J \ (G.sat (A x) ∪ U s) ⊆ pts J \ U (insert x s) :=
        sdiff_subset_sdiff_right incl
      have op : IsOpen (U s) :=
        isOpen_iUnion fun _ => isOpen_iUnion fun _ => G.openSat isOpen_interior
      have reg : G.region (U s) := by
        intro i y
        simp only [U, mem_iUnion, G.plus]
      obtain ⟨L,hL⟩ := G.shrink he ha op reg (vo _ x.2) (vt _ x.2) (tc _ x.2)
        (ts _ x.2) (F := J) ⟨ss,ck,n,ff.subset sub,fun y hy => mm y (sub hy)⟩
      exact ind L hL
  obtain ⟨s,ss⟩ := (pc.diff oo).elim_finite_subcover (fun x : P => interior (A x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ti x hx⟩)
  have onlyA (x) (hx : x ∈ pts F \ U s) : x = a := by
    by_cases o : x ∈ O
    · exact ho o hx.1
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (ss ⟨hx.1,o⟩)
    exact (hx.2 (mem_iUnion₂.mpr ⟨y,hy,G.sub _ h⟩)).elim
  exact ih s F ⟨hs,hk,hn,(finite_singleton a).subset (fun _ hx => onlyA _ hx),
    fun x hx ne => (ne (onlyA x hx)).elim⟩

end Cyc

-- The sum of the contributions from a free orbit has zero class.

variable {c d b : C X p} {x : X}
lemma Near.symm (h : Near x c d) : Near x d c := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun _ ha _ hb _ hc _ hd => (he _ ha _ hb _ hc _ hd).symm⟩

lemma Near.trans (h : Near x c d) (h' : Near x d b) : Near x c b := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,ht,hf⟩ := h'
  exact ⟨s ∩ t,inter_mem hs ht,fun _ ha _ hb _ hc _ hd =>
    (he _ ha.1 _ hb.1 _ hc.1 _ hd.1).trans (hf _ ha.2 _ hb.2 _ hc.2 _ hd.2)⟩

lemma Near.minus (h : Near x c d) : Near x (c-d) 0 := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun _ ha _ hb _ hc _ hd => sub_eq_zero.mpr (he _ ha _ hb _ hc _ hd)⟩

lemma Near.without (h : Near x d 0) : Near x (c-d) c := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun _ ha _ hb _ hc _ hd => by simp [he _ ha _ hb _ hc _ hd]⟩

lemma Near.mul (h : Near x c d) (n : ℕ) : Near x (n • c) (n • d) := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun _ ha _ hb _ hc _ hd => by simp only [Pi.smul_apply, he _ ha _ hb _ hc _ hd]⟩

lemma nearSum [NeZero p] (f : ZMod p → C X p) (i : ZMod p)
    (h : ∀ j, j ≠ i → Near x (f j) 0) : Near x (∑ j, f j) (f i) := by
  classical
  have aux (j) : ∃ s ∈ 𝓝 x, ∀ a ∈ s, ∀ b ∈ s, ∀ u ∈ s, ∀ v ∈ s,
      j ≠ i → f j a b u v = 0 := by
    by_cases hj : j = i
    · exact ⟨univ, univ_mem, fun _ _ _ _ _ _ _ _ hn => (hn hj).elim⟩
    obtain ⟨s,hs,hh⟩ := h j hj
    exact ⟨s,hs,fun _ ha _ hb _ hu _ hv _ => hh _ ha _ hb _ hu _ hv⟩
  choose s hs ht using aux
  refine ⟨⋂ j, s j, iInter_mem.mpr hs, fun a ha b hb u hu v hv => ?_⟩
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_single i (fun j _ hj => ht j a (mem_iInter.mp ha j) b
    (mem_iInter.mp hb j) u (mem_iInter.mp hu j) v (mem_iInter.mp hv j) hj)
    (fun hn => (hn (Finset.mem_univ _)).elim)

namespace Cyc
variable (G : Cyc X p) [Fact p.Prime]
def invariant (c : C X p) := ∀ i a b u v,
  c (G.g i a) (G.g i b) (G.g i u) (G.g i v) = c a b u v

lemma orbit [ConnectedSpace X] {e : X → E} (he : IsOpenEmbedding e)
    {a : X} (ha : ∀ᶠ z in 𝓝 a, ¬G.trav z) {x : X} (hx : G.trav x)
    (i : ZMod p) {j k l} (ax : Axes j k l) (n : ℕ) :
    ∃ d : C X p, G.invariant d ∧ I d = 0 ∧
      Near x d (n • corner p (e ∘ G.g i) j k l (e (G.g i x))) ∧
      ∀ y, (¬∃ r, G.g r y = x) → Near y d 0 := by
  let t := e (G.g i x)
  let f (r : ZMod p) := corner p (e ∘ G.g r) j k l t
  have hz (r) (y) (ne : G.g r y ≠ G.g i x) : Near y (f r) 0 :=
    off (he.continuous.comp (G.g r).continuous) ax (fun h => ne (he.injective h))
  refine ⟨n • ∑ r, f r, ?_,?_,?_,?_⟩
  · intro r u v w z
    simp only [Pi.smul_apply, Finset.sum_apply]
    apply congrArg (n • ·)
    apply Fintype.sum_equiv (Equiv.addRight r)
    intro h
    simp only [Equiv.coe_addRight, f, corner, D, step, Function.comp_apply, G.add]
  · have eq (r) : I (f r) = I (corner p e j k l (e a)) := by
      have er := he.comp (G.g r).isOpenEmbedding
      have m := move (p := p) er ax ((G.g r).symm (G.g i x)) a
      have fa : G.g r a = a := by by_contra h; exact ha.self_of_nhds ⟨r,h⟩
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply, fa] at m
      apply m.trans
      apply congrI
      intro y
      by_cases hy : y = a
      · subst y
        have h : ∀ᶠ z in 𝓝 a, G.g r z = z := ha.mono fun z hn => by
          by_contra hh; exact hn ⟨r,hh⟩
        refine ⟨_,h,fun u hu v hv w hw z hz' => ?_⟩
        simp only [corner, D, step, Function.comp_apply, show G.g r u = u from hu,
          show G.g r v = v from hv, show G.g r w = w from hw, show G.g r z = z from hz']
      · have ne : e (G.g r y) ≠ e a := fun h => hy ((G.g r).injective
          ((he.injective h).trans fa.symm))
        exact (off er.continuous ax ne).trans (off he.continuous ax (fun h => hy (he.injective h))).symm
    rw [map_nsmul, map_sum]
    simp only [eq, Finset.sum_const, Finset.card_univ, ZMod.card]
    have z : ∀ d : C X p, p • I d = 0 := by
      intro d
      rw [← map_nsmul, show p • d = 0 by
        ext; simp [Pi.smul_apply, nsmul_eq_mul], map_zero]
    rw [z, smul_zero]
  · exact (nearSum f i (fun r ne => hz r x (fun h => ne (G.free x hx h)))).mul n
  · intro y hy
    have all (r) : Near y (f r) 0 := by
      apply hz
      intro h
      exact hy ⟨-i+r, by rw [G.add, h, G.symm]⟩
    simpa only [smul_zero] using
      (((nearSum f 0 (fun r _ => all r)).trans (all 0)).mul n)

end Cyc

namespace Cyc
variable (G : Cyc X p) [Fact p.Prime] [ConnectedSpace X]

lemma eliminate {e : X → E} (he : IsOpenEmbedding e) {a : X}
    (ha : ∀ᶠ z in 𝓝 a, ¬G.trav z) (F : Trio X p) (hf : G.good e a F ∅) : False := by
  classical
  obtain ⟨hs, ⟨K,hK,hk⟩,hn,fin,hm⟩ := hf
  let A := corner p e 0 1 2 (e a)
  let M (c : C X p) (x : X) := G.trav x ∧ ∃ i j k l, Axes j k l ∧ ∃ n : ℕ,
    Near x c (n • corner p (e ∘ G.g i) j k l (e (G.g i x)))
  have main (s : Finset X) (c : C X p) (hc : G.invariant c) (ca : Near a c A)
      (hh : ∀ x, x ≠ a → Near x c 0 ∨ x ∈ s ∧ M c x) : I c = I A := by
    induction s using Finset.induction_on generalizing c with
    | empty =>
      apply congrI
      intro x
      by_cases h : x = a
      · exact h.symm ▸ ca
      have hz := (hh x h).resolve_right (fun t => Finset.notMem_empty _ t.1)
      exact hz.trans (off he.continuous (i := 0) (j := 1) (k := 2) (by decide)
        (fun e' => h (he.injective e'))).symm
    | @insert x s _ ih =>
      by_cases h : x ≠ a ∧ ¬Near x c 0
      · obtain ⟨_,tr,i,j,k,l,ax,n,nx⟩ := (hh x h.1).resolve_left h.2
        obtain ⟨d,di,iz,dn,df⟩ := G.orbit he ha tr i ax n
        have sub : Near x (c-d) 0 := (nx.trans dn.symm).minus
        have inv : G.invariant (c-d) := by
          intro i u v w z; simp only [Pi.sub_apply, hc i u v w z, di i u v w z]
        have na : ¬∃ r, G.g r a = x := by
          rintro ⟨r,hr⟩
          exact ha.self_of_nhds ⟨r,fun e' => h.1 (hr.symm.trans e')⟩
        rw [← sub_zero (I c), ← iz, ← map_sub]
        apply ih _ inv ((df a na).without.trans ca)
        intro y hy
        by_cases u : ∃ r, G.g r y = x
        · obtain ⟨r,hr⟩ := u
          obtain ⟨S,hS,he'⟩ := sub
          rw [← hr] at hS
          left
          refine ⟨_, (G.g r).continuous.continuousAt.preimage_mem_nhds hS,
            fun u hu v hv w hw z hz => ?_⟩
          exact (inv r u v w z).symm.trans (he' _ hu _ hv _ hw _ hz)
        have dv : Near y (c-d) c := (df y u).without
        rcases hh y hy with h'|⟨hy',ty,i',j',k',l',ax',n',ny⟩
        · exact .inl (dv.trans h')
        have ne : y ≠ x := fun h' => u ⟨0,(G.zero _).trans h'⟩
        exact .inr ⟨(Finset.mem_insert.mp hy').resolve_left ne,ty,i',j',k',l',ax',n',
          dv.trans ny⟩
      apply ih c hc ca
      intro y hy
      rcases hh y hy with h'|⟨hy',m⟩
      · exact .inl h'
      rcases Finset.mem_insert.mp hy' with rfl|hy'
      · exact .inl (by by_contra h'; exact h ⟨hy,h'⟩)
      exact .inr ⟨hy',m⟩
  have ci : G.invariant F.c := by
    intro i u v w z; simp only [Trio.c,D,hs.1 i,hs.2.1 i,hs.2.2 i]
  have eq : I F.c = I A := by
    apply main fin.toFinset F.c ci hn
    intro x hx
    by_cases h : calm F x
    · exact .inl (van h)
    have hp : x ∈ pts F \ ∅ := ⟨h,notMem_empty _⟩
    obtain ⟨tr,i,j,k,l,ax,n,h'⟩ := hm x hp hx
    exact .inr ⟨fin.mem_toFinset.mpr hp,tr,i,j,k,l,ax,n,h'⟩
  exact essential (p := p) he a (eq.symm.trans (exactD F.v F.w hK hk))

end Cyc

-- Build the initial three functions using a segment in a chart.

namespace Cyc
variable (G : Cyc X p) [Fact p.Prime]

lemma initial {e : X → E} (he : IsOpenEmbedding e)
    {a b : X} (ha : ∀ᶠ y in 𝓝 a, ¬G.trav y) (hb : G.trav b)
    {c : E} {r : ℝ} (hr : 0 < r) (hc : closedBall c r ⊆ range e)
    (h₁ : e a ∈ ball c r) (h₂ : e b ∈ ball c r) (hne : e a 0 ≠ e b 0) :
    ∃ F, G.same F ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, F.u x = 0) ∧
      Near a F.c (corner p e 0 1 2 (e a)) ∧ (∀ x ∈ pts F, x ≠ a → G.trav x) ∧
      ∀ᶠ x in 𝓝 a, x ∈ pts F → x = a := by
  classical
  let t (x : X) := 2 * ((e x 0 - e a 0) / (e b 0 - e a 0)) - 1
  have te : Continuous t := by unfold t; have := he.continuous; fun_prop
  have ta : t a = -1 := by simp [t]
  have tb : t b = 1 := by simp [t, sub_ne_zero.mpr hne.symm]; norm_num
  let s := fun x => min 1 (max 0 (t x))
  have se : Continuous s := continuous_const.min (continuous_const.max te)
  let L := fun x => (1 - s x) • e a + s x • e b
  have le : Continuous L := by unfold L; fun_prop
  have inB (x) : L x ∈ ball c r :=
    convex_ball c r h₁ h₂ (sub_nonneg.mpr (min_le_left _ _))
      (le_min zero_le_one (le_max_left _ _)) (sub_add_cancel _ _)
  have lb : L b = e b := by simp [L,s,tb]
  have la : L a = e a := by simp [L,s,ta]
  let u (x : X) : ZMod p := if e x ∈ ball c r then
    step p e 0 (e a) x - step p e 0 (e b) x else 0
  let v := fun (i : Fin 3) x => cut p 0 (e x i - L x i)
  let F : Trio X p := ⟨G.liftFn u, G.liftFn (v 1), G.liftFn (v 2)⟩
  have fix {x} (hx : ¬G.trav x) (z : X → ZMod p) : G.liftFn z x = z x := by
    unfold liftFn
    apply if_pos
    intro i
    exact congrArg z (show G.g i x = x by by_contra h; exact hx ⟨i,h⟩)
  have act (x) (hx : x ∈ pts F) (hz : ¬G.trav x) : x = a := by
    have hu : ¬ flat u x := fun h => hx (.inl (G.liftFlat hz h))
    have hv (i : Fin 3) (hi : i = 1 ∨ i = 2) : e x i = L x i := by
      by_contra hn
      have hv : flat (v i) x := flatCut (((continuous_apply i).comp he.continuous).sub
        ((continuous_apply i).comp le)) (sub_ne_zero.mpr hn)
      rcases hi with rfl|rfl
      · exact hx (.inr (.inl (G.liftFlat hz hv)))
      · exact hx (.inr (.inr (G.liftFlat hz hv)))
    have co := (continuous_apply (0 : Fin 3)).comp he.continuous
    have h0 : dist (e x 0) (c 0) < r := by
      by_contra! hh
      have da := (dist_pi_lt_iff hr).mp h₁ 0
      have db := (dist_pi_lt_iff hr).mp h₂ 0
      rw [Real.dist_eq, abs_lt] at da db
      rw [Real.dist_eq, le_abs] at hh
      apply hu
      apply flat_of (a := 0)
      rcases hh with hh|hh
      · filter_upwards [co.continuousAt.eventually (lt_mem_nhds
          (show max (e a 0) (e b 0) < e x 0 by rw [max_lt_iff]; constructor <;> linarith))]
          with y hy
        have h := max_lt_iff.mp (show max (e a 0) (e b 0) < e y 0 from hy)
        simp [u, step, cut, h.1, h.2]
      · filter_upwards [co.continuousAt.eventually (gt_mem_nhds
          (show e x 0 < min (e a 0) (e b 0) by rw [lt_min_iff]; constructor <;> linarith))]
          with y hy
        have h := lt_min_iff.mp (show e y 0 < min (e a 0) (e b 0) from hy)
        simp [u, step, cut, not_lt.mpr h.1.le, not_lt.mpr h.2.le]
    have heB : e x ∈ ball c r := by
      apply (dist_pi_lt_iff hr).mpr
      intro i
      rcases (show Axes 0 1 2 by decide) i with h|h|h
      · rw [h]; exact h0
      · rw [hv i (.inl h)]; exact (dist_pi_lt_iff hr).mp (inB x) i
      · rw [hv i (.inr h)]; exact (dist_pi_lt_iff hr).mp (inB x) i
    have ax : e x 0 = e a 0 ∨ e x 0 = e b 0 := by
      by_contra! hn
      have h : flat (step p e 0 (e a)) x := flatCut co hn.1
      have h' : flat (step p e 0 (e b)) x := flatCut co hn.2
      apply hu
      unfold flat at *
      filter_upwards [he.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds heB),
        h, h'] with y hy ha' hb'
      simp only [u, if_pos heB, if_pos (show e y ∈ ball c r from hy), ha', hb']
    have line (z) (h : e x 0 = e z 0) (lz : L z = e z) : x = z := by
      have hL : L x = e z := by
        rw [← lz]; simp only [L,s,t,h]
      apply he.injective
      funext i
      rcases (show Axes 0 1 2 by decide) i with h'|h'|h'
      · rw [h']; exact h
      · rw [hv i (.inl h'), hL]
      · rw [hv i (.inr h'), hL]
    exact ax.elim (fun h => line a h la) (fun h => (hz ((line b h lb).symm ▸ hb)).elim)
  refine ⟨F, ⟨G.liftInv _, G.liftInv _, G.liftInv _⟩, ?_, ?_,
    fun x hx ne => by by_contra h; exact ne (act x hx h), ha.mono fun x h hx => act x hx h⟩
  · refine ⟨e ⁻¹' closedBall c r, ?_,fun x hx => ?_⟩
    · rw [he.isEmbedding.isCompact_iff, image_preimage_eq_of_subset hc]
      exact isCompact_closedBall _ _
    have hh : e x ∉ ball c r := fun h => hx (ball_subset_closedBall h)
    have ux : u x = 0 := if_neg hh
    simp [F,liftFn,ux]
  · have hstep : flat (step p e 0 (e b)) a :=
      flatCut ((continuous_apply _).comp he.continuous) hne
    have near : ∀ᶠ y in 𝓝 a, F.u y = step p e 0 (e a) y - step p e 0 (e b) a ∧
        F.v y = step p e 1 (e a) y ∧ F.w y = step p e 2 (e a) y := by
      unfold flat at hstep
      filter_upwards [ha, hstep, he.continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds h₁),te.continuousAt.eventually
        (gt_mem_nhds (show t a < 0 by linarith))] with y hy hs hi ht
      have ly : L y = e a := by simp [L,s,max_eq_left (le_of_lt ht)]
      simp only [F, fix hy, u, if_pos (show e y ∈ ball c r from hi), hs]
      simp [v,ly,step,cut]
    refine ⟨_,near, fun y hy z hz w hw l hl => ?_⟩
    simp only [Trio.c, corner, D, hy.1,hz.1,hz.2.1,hw.2.1,hw.2.2,hl.2.2]
    ring

end Cyc

lemma pick {e : X → E} (he : IsOpenEmbedding e) {U : Set X}
    (ho : IsOpen U) (hu : U.Nonempty) (r : ℝ) : ∃ x ∈ U, e x 0 ≠ r := by
  obtain ⟨x,hx⟩ := hu
  by_cases hn : e x 0 = r
  · obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp (he.isOpenMap _ ho) _ (mem_image_of_mem e hx)
    let y := Function.update (e x) 0 (r + d / 2)
    have hy : y ∈ ball (e x) d := by
      apply (dist_pi_lt_iff hd).mpr
      intro i
      by_cases hi : i = 0
      · subst i; simp [y, hn, abs_of_pos hd]; linarith
      · simpa [y, hi] using hd
    obtain ⟨z,hz,ez⟩ := hb hy
    exact ⟨z,hz,by rw [ez]; simp [y, hd.ne']⟩
  exact ⟨x,hx,hn⟩

lemma allFixed [T2Space X] [ConnectedSpace X] [Fact p.Prime] (G : Cyc X p)
    {e : X → E} (he : IsOpenEmbedding e) {U : Set X}
    (ho : IsOpen U) (hu : U.Nonempty) (hf : ∀ x ∈ U, ¬G.trav x) :
    ∀ x, ¬G.trav x := by
  classical
  let S := {x | ¬G.trav x}
  have h : closure (interior S) ⊆ interior S := by
    intro x hx
    obtain ⟨r,hr,hc⟩ := nhds_basis_closedBall.mem_iff.mp
      (he.isOpen_range.mem_nhds (mem_range_self x))
    let V := e ⁻¹' ball (e x) r
    have vo : IsOpen V := isOpen_ball.preimage he.continuous
    have vx : x ∈ V := mem_ball_self hr
    refine mem_interior.mpr ⟨V, ?_, vo, vx⟩
    intro b hb
    show ¬G.trav b
    intro hmv
    obtain ⟨a,⟨h₁,ha⟩,hne⟩ := pick he (vo.inter isOpen_interior)
      (mem_closure_iff.mp hx _ vo vx) (e b 0)
    have fa : ∀ᶠ y in 𝓝 a, ¬G.trav y := mem_interior_iff_mem_nhds.mp ha
    obtain ⟨F,hs,hk,hn,h0,iso⟩ := G.initial he fa hmv hr hc h₁ hb hne
    obtain ⟨J,hj⟩ := G.finishTiles he fa.self_of_nhds F hs hk hn h0 iso
    exact G.eliminate he fa J hj
  have cl : IsClopen (interior S) := ⟨closure_subset_iff_isClosed.mp h,isOpen_interior⟩
  have hU : U ⊆ S := fun x hx => hf x hx
  have eq := cl.eq_univ (hu.mono (interior_maximal hU ho))
  exact fun x => interior_subset (show x ∈ interior S by rw [eq]; trivial)

lemma three [T2Space X] [ConnectedSpace X] {e : X → E} (he : IsOpenEmbedding e)
    (f : X ≃ₜ X) (p : ℕ) (hp : p.Prime) (per : ∀ x, f^[p] x = x)
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) (hf : ∀ x ∈ U, f x = x) :
    ∀ x, f x = x := by
  let : Fact p.Prime := ⟨hp⟩
  let G := cyclic f hp per
  have hg (i : ZMod p) (x : X) : G.g i x = (f ^ i.val) x := rfl
  have fixed (x) (hx : x ∈ U) : ¬G.trav x := by
    rintro ⟨i,h⟩
    apply h
    rw [hg]
    generalize i.val = n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Homeomorph.mul_apply,ih,hf x hx]
  intro x
  by_contra h
  apply allFixed G he ho hu fixed x
  exact ⟨1, by rw [hg, ZMod.val_one, pow_one]; exact h⟩

def cons3 : (ℝ × (Fin 2 → ℝ)) ≃ₜ E where
  toEquiv := Fin.consEquiv (fun _ : Fin 3 => ℝ)
  continuous_toFun := by
    apply continuous_pi
    intro i
    change Continuous (fun z => (Fin.consEquiv (fun _ : Fin 3 => ℝ)) z i)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.consEquiv_apply, Fin.cons_zero]
      exact continuous_fst
    · simp only [Fin.consEquiv_apply, Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

lemma two [T2Space X] [ConnectedSpace X] {e : X → Fin 2 → ℝ} (he : IsOpenEmbedding e)
    (f : X ≃ₜ X) (p : ℕ) (hp : p.Prime) (per : ∀ x, f^[p] x = x)
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) (hf : ∀ x ∈ U, f x = x) :
    ∀ x, f x = x := by
  let g := (Homeomorph.refl ℝ).prodCongr f
  have hg (n : ℕ) (z : ℝ × X) : g^[n] z = (z.1, f^[n] z.2) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have emb := cons3.isOpenEmbedding.comp ((Homeomorph.refl ℝ).isOpenEmbedding.prodMap he)
  intro x
  have eq := three emb g p hp (fun z => by rw [hg,per])
    (isOpen_univ.prod ho) (univ_nonempty.prod hu)
    (fun z hz => Prod.ext rfl (hf z.2 hz.2)) (0,x)
  exact congrArg Prod.snd eq

end NewmanGrid

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R2.H1 := by
  intro n hn Y _ _ _ e he f p hp per h
  obtain ⟨U,ho,hu,hf⟩ := h
  have emb := (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenEmbedding.comp he
  rcases hn with rfl | rfl
  · exact NewmanGrid.two emb f p hp per ho hu hf
  · exact NewmanGrid.three emb f p hp per ho hu hf
