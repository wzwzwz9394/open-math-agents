import FormalConjectures.Wikipedia.SquarePacking

/-
17 个单位正方形的最小容器边长

取 d = 2048 · 2^n。用有限格点上的有理中心和非零方向向量生成像素集合。
对 k = 0, …, 17d - 1，检查边长为 k/d 的居中方框能否容纳 17 个两两不交的
像素集合。令 C(d) 为未通过检查的 k 的个数。下面从 Index 到 digit 的定义只做
有限枚举和有理数运算。枚举规模很大，公式给出了求任意精度近似的有限步骤。

级数首项为 (C(2048) - 1024) / 2048，随后第 n 次修正量为
(C(2d) + 1024 - 2 C(d)) / (2d)，从 n = 0 开始。分子在 0 到 1713 之间。

记真实最小边长为 L。将排布的中心和方向舍入，再缩小像素模板，可得 C(d) ≤ Ld + 1。
反过来，若两个缩小的方块相交，就有一个格点带有两个标记。排除这种情况后，
按 d/(d-20) 放大中心间距，得到 Ld - 344 ≤ C(d)。两侧估计见 countBounds。
因此加完前 n 项修正后的有理数 (C(d) - 1024) / d 与 L 相差至多 2^(-n)。
定理 Pixel17.precision 给出了这个误差界。
-/

open Filter Topology
noncomputable section
namespace Pixel17

abbrev Idx := Fin 17
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Frame := ℂ × ℂ
abbrev Layout := Idx → Frame

def box (z : ℂ) : ℝ := max |z.re| |z.im|

lemma boxNN (z : ℂ) : 0 ≤ box z :=
  (abs_nonneg _).trans (le_max_left _ _)

lemma boxNorm (z : ℂ) : box z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

lemma normBox (z : ℂ) : ‖z‖ ≤ 2 * box z := by
  unfold box
  linarith [Complex.norm_le_abs_re_add_abs_im z, le_max_left |z.re| |z.im|,
    le_max_right |z.re| |z.im|]

lemma boxLip (z w : ℂ) : box z ≤ box w + ‖z-w‖ := by
  apply max_le
  · have h := Complex.abs_re_le_norm (z-w)
    rw [Complex.sub_re] at h
    linarith [show |w.re| ≤ box w from le_max_left _ _, abs_sub_abs_le_abs_sub z.re w.re]
  · have h := Complex.abs_im_le_norm (z-w)
    rw [Complex.sub_im] at h
    linarith [show |w.im| ≤ box w from le_max_right _ _, abs_sub_abs_le_abs_sub z.im w.im]

lemma boxScale (z : ℂ) {r : ℝ} (hr : 0 ≤ r) : box (r • z) = r * box z := by
  simp [box, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]

def coords (L : ℝ) : ℂ ≃ᵢ Plane :=
  (IsometryEquiv.mk' (fun z : ℂ => z + (⟨L/2,L/2⟩ : ℂ))
    (fun z => z - (⟨L/2,L/2⟩ : ℂ)) (fun _ => sub_add_cancel _ _)
    (isometry_add_right _)).trans Complex.orthonormalBasisOneI.repr.toIsometryEquiv

lemma memSq (L : ℝ) (z : ℂ) : coords L z ∈ SquarePacking.Square L ↔ box z < L/2 := by
  change 0 < z.re + L/2 ∧ z.re + L/2 < L ∧ 0 < z.im + L/2 ∧ z.im + L/2 < L ↔ _
  rw [box, max_lt_iff, abs_lt, abs_lt]
  constructor <;> intro h <;> constructor <;> try constructor
  all_goals try constructor
  all_goals linarith

lemma boxRigidity {a b : ℂ} (h : ‖a‖ = ‖b‖) (k : ‖a-1‖ = ‖b-1‖) :
    box a = box b := by
  have h₁ := Complex.sq_norm_sub_sq_re a
  have h₂ := Complex.sq_norm_sub_sq_re b
  have h₃ := Complex.sq_norm_sub_sq_re (a-1)
  have h₄ := Complex.sq_norm_sub_sq_re (b-1)
  rw [h] at h₁
  rw [k, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h₃
  rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h₄
  have e : a.re = b.re := by linarith
  rw [e] at h₁
  rw [box, box, e, (sq_eq_sq_iff_abs_eq_abs _ _).mp (show a.im ^ 2 = b.im ^ 2 by linarith)]

def face (p : Frame) (w : ℂ) : ℝ := box (p.2 * (w-p.1))

lemma getFrame (f : ℂ ≃ᵢ ℂ) : ∃ p : Frame, ‖p.2‖ = 1 ∧ ∀ w, face p w = box (f w) := by
  have e (w z : ℂ) : ‖w - f.symm z‖ = ‖f w - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← f.dist_eq w (f.symm z), f.apply_symm_apply]
  let u := f.symm 1 - f.symm 0
  have hu : ‖u‖ = 1 := by simp [u, e]
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  refine ⟨(f.symm 0,u⁻¹), by simp [hu], fun w => ?_⟩
  change box (u⁻¹ * (w - f.symm 0)) = _
  apply boxRigidity
  · simp [hu, e]
  · rw [show u⁻¹ * (w - f.symm 0) - 1 = u⁻¹ * (w - f.symm 1) by
          nth_rw 1 [← inv_mul_cancel₀ hn]
          rw [← mul_sub]
          unfold u
          ring]
    rw [norm_mul, norm_inv, hu, inv_one, one_mul, e]

def place (p : Frame) (hp : ‖p.2‖ = 1) : ℂ ≃ᵢ ℂ :=
  IsometryEquiv.mk' (fun w => p.2 * (w-p.1)) (fun z => z / p.2 + p.1)
    (fun z => by
      rw [add_sub_cancel_right, mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by simp [hp]))])
    (by
      rw [isometry_iff_dist_eq]
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, hp, one_mul])

def Good (L : ℝ) (p : Layout) : Prop :=
  (∀ i, ‖(p i).2‖ = 1) ∧
  (∀ i w, face (p i) w < 1/2 → box w ≤ L/2) ∧
  (∀ i j, i ≠ j → ∀ w, face (p i) w < 1/2 → face (p j) w < 1/2 → False)


lemma faceLip (p : Frame) (hp : ‖p.2‖ = 1) (w z : ℂ) :
    face p w ≤ face p z + ‖w-z‖ := by
  have h := boxLip (p.2 * (w-p.1)) (p.2 * (z-p.1))
  rwa [← mul_sub, sub_sub_sub_cancel_right, norm_mul, hp, one_mul] at h

lemma Good.strict {L p} (h : Good L p) (i : Idx) (w : ℂ) (hw : face (p i) w < 1/2) :
    box w < L/2 := by
  let t := (1/2 - face (p i) w) / 4
  have ht : 0 < t := by unfold t; linarith
  let v : ℂ := ⟨t,t⟩
  have hv : ‖v‖ < 1/2 - face (p i) w := by
    have hh : box v = t := by simp [box, v, abs_of_pos ht]
    linarith [normBox v, show 4*t = 1/2 - face (p i) w by unfold t; ring]
  have hh (z : ℂ) (hz : ‖z-w‖ = ‖v‖) := h.2.1 i z (by linarith [faceLip (p i) (h.1 i) z w])
  have a := hh (w+v) (by simp)
  have b := hh (w-v) (by simp)
  simp only [box, max_le_iff, abs_le, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, v] at a b
  rw [box, max_lt_iff, abs_lt, abs_lt]
  constructor <;> constructor <;> linarith

lemma toGood {L : ℝ} (P : SquarePacking.Packing 17 SquarePacking.UnitSquare
    (SquarePacking.Square L)) : ∃ p, Good L p := by
  let f := fun i => ((coords L).trans (P.embeddings i).symm).trans (coords 1).symm
  choose p hp he using fun i => getFrame (f i)
  have mem (i : Idx) (w : ℂ) (hw : face (p i) w < 1/2) :
      coords L w ∈ P.embeddings i '' SquarePacking.UnitSquare := by
    rw [he] at hw
    refine ⟨coords 1 (f i w), (memSq 1 _).mpr hw, ?_⟩
    change P.embeddings i (coords 1 ((coords 1).symm ((P.embeddings i).symm (coords L w)))) = _
    simp
  exact ⟨p,hp,fun i w hw => ((memSq L w).mp (P.inside i (mem i w hw))).le,
    fun i j hij w hi hj => Set.disjoint_left.mp (P.disjoint hij) (mem i w hi) (mem j w hj)⟩

lemma toPack {L p} (h : Good L p) :
    Nonempty (SquarePacking.Packing 17 SquarePacking.UnitSquare (SquarePacking.Square L)) := by
  let f (i : Idx) := ((coords 1).symm.trans (place (p i) (h.1 i)).symm).trans (coords L)
  have mem (i : Idx) (x : Plane) (hx : x ∈ f i '' SquarePacking.UnitSquare) :
      face (p i) ((coords L).symm x) < 1/2 := by
    obtain ⟨y,hy,rfl⟩ := hx
    change box (place (p i) (h.1 i) ((coords L).symm
      (coords L ((place (p i) (h.1 i)).symm ((coords 1).symm y))))) < 1/2
    rw [IsometryEquiv.symm_apply_apply, IsometryEquiv.apply_symm_apply, ← memSq]
    rwa [IsometryEquiv.apply_symm_apply]
  refine ⟨⟨f,fun i j hij => Set.disjoint_left.mpr fun {x} hi hj =>
    h.2.2 i j hij _ (mem i x hi) (mem j x hj),fun i x hx => ?_⟩⟩
  have H := (memSq L _).mpr (h.strict i _ (mem i x hx))
  rwa [IsometryEquiv.apply_symm_apply] at H

lemma row : ∃ p, Good 17 p := by
  let p : Layout := fun i => ((i.val : ℂ) - 8, 1)
  have hx (i : Idx) (w : ℂ) (hw : face (p i) w < 1/2) :
      |w.re - (i.val - 8 : ℝ)| < 1/2 ∧ |w.im| < 1/2 := by
    simpa [face, box, p, max_lt_iff] using hw
  refine ⟨p, fun _ => norm_one, ?_, ?_⟩
  · intro i w hw
    obtain ⟨a,b⟩ := hx i w hw
    rw [abs_lt] at a
    rw [box, max_le_iff, abs_le]
    have ht : (i.val : ℝ) ≤ 16 := by exact_mod_cast (show i.val ≤ 16 by omega)
    exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],by linarith⟩,by linarith⟩
  · intro i j hij w hi hj
    have a := abs_lt.mp (hx i w hi).1
    have b := abs_lt.mp (hx j w hj).1
    apply hij
    apply Fin.ext
    have h1 : i.val < j.val + 1 := by exact_mod_cast (show (i.val : ℝ) < j.val + 1 by linarith)
    have h2 : j.val < i.val + 1 := by exact_mod_cast (show (j.val : ℝ) < i.val + 1 by linarith)
    omega

lemma closedGood : IsClosed {a : ℝ × Layout | Good a.1 a.2} := by
  unfold Good
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)
    (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun i => isClosed_iInter fun w => ?_
    simp only [imp_iff_not_or, not_lt, Set.ofPred_or]
    exact (isClosed_le continuous_const (by unfold face box; fun_prop)).union
      (isClosed_le continuous_const (by fun_prop))
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_iInter fun w => ?_
    simp only [imp_iff_not_or, or_false, not_lt, Set.ofPred_or]
    exact (isClosed_le continuous_const (by unfold face box; fun_prop)).union
      (isClosed_le continuous_const (by unfold face box; fun_prop))

lemma Good.center {L p} (h : Good L p) (i : Idx) : box (p i).1 ≤ L/2 :=
  h.2.1 i _ (by norm_num [face, box])

lemma least : ∃ L, (∃ p, Good L p) ∧ L ≤ 17 ∧ ∀ x p, Good x p → L ≤ x := by
  let K := Set.Icc (0 : ℝ) 17 ×ˢ Metric.closedBall (0 : Layout) 20
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have mem {L p} (h : Good L p) (hl : L ≤ 17) : (L,p) ∈ K := by
    refine ⟨⟨by linarith [h.center 0, boxNN (p 0).1], hl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Prod.norm_def, max_le_iff, h.1]
    exact ⟨by linarith [normBox (p i).1, h.center i], by norm_num⟩
  obtain ⟨p,hp⟩ := row
  obtain ⟨⟨L,q⟩,⟨hm,hq⟩,hmin⟩ := (hk.inter_right closedGood).exists_isMinOn
    ⟨(17,p),mem hp le_rfl,hp⟩ continuous_fst.continuousOn
  have hL : L ≤ 17 := hm.1.2
  refine ⟨L,⟨q,hq⟩,hL,fun x r hr => ?_⟩
  rcases le_total x 17 with hx|hx
  · exact hmin (show (x,r) ∈ K ∩ {a : ℝ × Layout | Good a.1 a.2} from ⟨mem hr hx,hr⟩)
  · exact hL.trans hx


end Pixel17
end

namespace Pixel17

/- 每个格点坐标都是有界整数除以 d。用平方不等式判定像素是否属于旋转后的模板，消去平方根。 -/
abbrev Index (d : ℕ) := ↥(Finset.Icc (-(32*d : ℤ)) (32*d : ℤ))
abbrev Grid (d : ℕ) := Index d × Index d
abbrev Tile (d : ℕ) := Grid d × Grid d
abbrev Code (d : ℕ) := Idx → Tile d

variable {d : ℕ}

def val (a : Index d) : ℚ := (a.val : ℚ) / d
def size (w : Grid d) : ℚ := max |val w.1| |val w.2|
def lengthSq (a : Grid d) : ℚ := val a.1 ^ 2 + val a.2 ^ 2

def ink (b : Tile d) (w : Grid d) : Prop :=
  let x := val w.1 - val b.1.1
  let y := val w.2 - val b.1.2
  let a := val b.2.1
  let c := val b.2.2
  (max |a*x - c*y| |a*y + c*x|)^2 < lengthSq b.2 * (1/2 - 8 / (d : ℚ))^2

instance (b : Tile d) (w : Grid d) : Decidable (ink b w) := by
  unfold ink
  dsimp only
  infer_instance

def pass (k : ℕ) (A : Code d) : Prop :=
  (∀ i, size (A i).1 ≤ 10 ∧ 0 < lengthSq (A i).2) ∧
  (∀ i w, ink (A i) w → size w ≤ (k : ℚ) / d / 2) ∧
  (∀ i j, i ≠ j → ∀ w, ink (A i) w → ink (A j) w → False)

instance (k : ℕ) (A : Code d) : Decidable (pass k A) := by
  unfold pass
  infer_instance

def admissible (d k : ℕ) : Prop := ∃ A : Code d, pass k A

instance (d k : ℕ) : Decidable (admissible d k) := by
  unfold admissible
  infer_instance

def blanks (d : ℕ) : Finset ℕ := (Finset.range (17*d)).filter fun k => ¬admissible d k
def count (d : ℕ) : ℕ := (blanks d).card

def scale (n : ℕ) : ℕ := 2048 * 2^n
def coeff (n : ℕ) : ℚ := ((count (scale n) : ℚ) - 1024) / scale n
def digit (n : ℕ) : ℕ := count (scale (n+1)) + 1024 - 2 * count (scale n)

noncomputable section

def pt (z : Grid d) : ℂ := ⟨val z.1, val z.2⟩

lemma ptBox (z : Grid d) : box (pt z) = (size z : ℝ) := by
  simp [box, pt, size]

lemma ptSq (z : Grid d) : ‖pt z‖^2 = (lengthSq z : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pt, lengthSq, sq]

lemma ptPos (z : Grid d) : 0 < lengthSq z ↔ pt z ≠ 0 := by
  have e : (0:ℝ) < lengthSq z ↔ pt z ≠ 0 := by
    rw [← ptSq, sq_pos_iff, norm_ne_zero_iff]
  exact_mod_cast e

def readTile (b : Tile d) : Frame := (pt b.1, NormedSpace.normalize (pt b.2))

lemma readUnit {b : Tile d} (h : 0 < lengthSq b.2) : ‖(readTile b).2‖ = 1 :=
  NormedSpace.norm_normalize ((ptPos _).mp h)

lemma inkIff (hd : 2048 ≤ d) {b : Tile d} (hb : 0 < lengthSq b.2) (w : Grid d) :
    ink b w ↔ face (readTile b) (pt w) < 1/2 - 8 / (d : ℝ) := by
  have hd' : (2048 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < (1:ℝ)/2 - 8 / d := by
    have : 8 / (d:ℝ) < 1/2 := (div_lt_iff₀ (by linarith : (0:ℝ)<d)).mpr (by linarith)
    linarith
  have e : ink b w ↔ box (pt b.2 * (pt w - pt b.1))^2 <
      ‖pt b.2‖^2 * (1/2 - 8 / (d:ℝ))^2 := by
    rw [ptSq]
    simp only [ink, box, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, pt]
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    rfl
  rw [e]
  have hq : 0 < ‖pt b.2‖ := norm_pos_iff.mpr ((ptPos _).mp hb)
  have eq : box (pt b.2 * (pt w - pt b.1)) = ‖pt b.2‖ * face (readTile b) (pt w) := by
    unfold face readTile
    dsimp only
    rw [← boxScale _ hq.le, ← smul_mul_assoc, NormedSpace.norm_smul_normalize]
  rw [eq, mul_pow, mul_lt_mul_iff_right₀ (sq_pos_of_pos hq)]
  exact sq_lt_sq₀ (boxNN _) hr.le

lemma snapReal (hd : 2048 ≤ d) (x : ℝ) (hx : |x| ≤ 30) :
    ∃ a : Index d, |(val a : ℝ) - x| ≤ 1 / (d:ℝ) := by
  have h : (2048 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have h1 := Int.floor_le (x*d)
  have h2 := Int.lt_floor_add_one (x*d)
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hg : ⌊x*d⌋ ∈ Finset.Icc (-(32*d : ℤ)) (32*d : ℤ) := by
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (show -(32*(d:ℝ)) ≤ (⌊x*d⌋ : ℝ) by nlinarith)
    · exact_mod_cast (show (⌊x*d⌋ : ℝ) ≤ 32*(d:ℝ) by nlinarith)
  refine ⟨⟨⌊x*d⌋,hg⟩, ?_⟩
  simp only [val, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [abs_le]
  constructor <;> field_simp
  · rw [mul_comm (d:ℝ) x]
    linarith
  · linarith

lemma snap (hd : 2048 ≤ d) (z : ℂ) (hz : box z ≤ 30) :
    ∃ b : Grid d, ‖pt b - z‖ ≤ 2 / (d:ℝ) := by
  obtain ⟨x,hx⟩ := snapReal hd z.re (le_trans (le_max_left _ _) hz)
  obtain ⟨y,hy⟩ := snapReal hd z.im (le_trans (le_max_right _ _) hz)
  refine ⟨(x,y), ?_⟩
  have h := Complex.norm_le_abs_re_add_abs_im (pt (x,y) - z)
  simp only [Complex.sub_re, Complex.sub_im, pt] at h
  change ‖pt (x,y) - z‖ ≤ |(val x : ℝ) - z.re| + |(val y : ℝ) - z.im| at h
  rw [show 2/(d:ℝ) = 1/d + 1/d by ring]
  exact h.trans (add_le_add hx hy)

lemma tilt {u q : ℂ} (hu : ‖u‖ = 1) (hq : q ≠ 0) :
    ‖NormedSpace.normalize q - u‖ ≤ 2 * ‖q-u‖ := by
  have he : ‖NormedSpace.normalize q - q‖ = |‖q‖ - ‖u‖| := by
    have e : NormedSpace.normalize q - q = (1 - ‖q‖) • NormedSpace.normalize q := by
      rw [sub_smul, one_smul, NormedSpace.norm_smul_normalize]
    rw [e, norm_smul, NormedSpace.norm_normalize hq, hu, Real.norm_eq_abs, mul_one, abs_sub_comm]
  linarith [norm_sub_le_norm_sub_add_norm_sub (NormedSpace.normalize q) q u,
    abs_norm_sub_norm_le q u]


/- 对已标记的像素，中心舍入误差至多为 2/d，方向归一化后的误差至多为 4/d。 -/
lemma faceErr (p q : Frame) (hp : ‖p.2‖ = 1) (hq : ‖q.2‖ = 1) (w : ℂ)
    (hw : face q w < 1/2) :
    face p w ≤ face q w + (‖q.1-p.1‖ + ‖q.2-p.2‖) := by
  have hw' : ‖w - q.1‖ ≤ 1 := by
    have t := normBox (q.2 * (w - q.1))
    rw [norm_mul, hq, one_mul] at t
    unfold face at hw
    linarith
  refine (boxLip (p.2 * (w-p.1)) (q.2 * (w-q.1))).trans
    (add_le_add le_rfl ?_)
  rw [show p.2 * (w-p.1) - q.2 * (w-q.1) =
    p.2 * (q.1-p.1) + (p.2-q.2) * (w-q.1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hp, one_mul, norm_sub_rev p.2]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hw')

lemma encode (hd : 2048 ≤ d) (p : Frame) (hp : ‖p.2‖ = 1) (hc : box p.1 ≤ 17/2) :
    ∃ b : Tile d, (size b.1 ≤ 10 ∧ 0 < lengthSq b.2) ∧
      ∀ w, ink b w → face p (pt w) < 1/2 := by
  have hd' : (2048 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 2 / (d:ℝ) < 1 := by rw [div_lt_iff₀ (by linarith : (0:ℝ) < d)]; linarith
  obtain ⟨c,hc'⟩ := snap hd p.1 (by linarith)
  obtain ⟨a,ha⟩ := snap hd p.2 (by linarith [boxNorm p.2])
  have han : pt a ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, hp] at ha
    linarith
  have ha' := (ptPos _).mpr han
  refine ⟨(c,a), ⟨?_,ha'⟩,fun w hw => ?_⟩
  · have h : (size c : ℝ) ≤ 10 := by
      rw [← ptBox]
      linarith [boxLip (pt c) p.1]
    exact_mod_cast h
  · let b : Tile d := (c,a)
    have h := (inkIff hd (b := b) ha' w).mp hw
    have hs : 0 ≤ 8 / (d:ℝ) := by positivity
    have e := faceErr p (readTile b) hp (readUnit (b := b) ha') (pt w) (by linarith)
    have ht' : ‖(readTile b).2 - p.2‖ ≤ 2 * (2 / (d:ℝ)) :=
      (tilt hp han).trans (by gcongr)
    have hc'' : ‖(readTile b).1 - p.1‖ ≤ 2 / (d:ℝ) := hc'
    rw [show 8/(d:ℝ) = 4*(2/d) by ring] at h hs
    linarith

lemma digital (hd : 2048 ≤ d) {L p} (h : Good L p) (hL : L ≤ 17)
    (k : ℕ) (hk : L ≤ k / (d:ℝ)) : admissible d k := by
  choose A hA using fun i => encode hd (p i) (h.1 i) (by linarith [h.center i])
  refine ⟨A,fun i => (hA i).1,?_,?_⟩
  · intro i w hw
    have t := h.2.1 i (pt w) ((hA i).2 w hw)
    rw [ptBox] at t
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    linarith
  · exact fun i j hij w hi hj => h.2.2 i j hij _ ((hA i).2 w hi) ((hA j).2 w hj)


/- 缩小后的方块中，每一点附近的格点都带有该方块的标记，从而排除方块重叠。 -/
lemma nearInk (hd : 2048 ≤ d) {b : Tile d} (hb : 0 < lengthSq b.2)
    (w : ℂ) (hw : face (readTile b) w < 1/2 - 10/(d:ℝ))
    (z : Grid d) (hz : ‖pt z - w‖ ≤ 2 / (d:ℝ)) : ink b z := by
  rw [inkIff hd hb]
  have e := faceLip (readTile b) (readUnit hb) (pt z) w
  rw [show 10/(d:ℝ) = 8/d + 2/d by ring] at hw
  linarith

lemma nearPixel (hd : 2048 ≤ d) {b : Tile d}
    (hb : size b.1 ≤ 10 ∧ 0 < lengthSq b.2)
    (w : ℂ) (hw : face (readTile b) w < 1/2 - 10/(d:ℝ)) :
    ∃ z : Grid d, ‖pt z - w‖ ≤ 2 / (d:ℝ) := by
  have hc : box (readTile b).1 ≤ 10 := by
    change box (pt b.1) ≤ 10
    rw [ptBox]
    exact_mod_cast hb.1
  have ht := normBox ((readTile b).2 * (w - (readTile b).1))
  rw [norm_mul, readUnit hb.2, one_mul] at ht
  unfold face at hw
  apply snap hd
  linarith [boxLip w (readTile b).1, show 0 ≤ 10/(d:ℝ) by positivity]

def expand (r : ℝ) (q : Frame) : Frame := (r⁻¹ • q.1, q.2)

lemma expandFace {r : ℝ} (hr : 0 < r) (q : Frame) (w : ℂ) :
    face q (r • w) = r * face (expand r q) w := by
  unfold face expand
  dsimp only
  rw [← boxScale _ hr.le, ← mul_smul_comm, smul_sub, smul_inv_smul₀ hr.ne']

lemma physical (hd : 2048 ≤ d) {k : ℕ} (h : admissible d k) :
    ∃ p, Good (((k:ℝ)+4) / ((d:ℝ)-20)) p := by
  obtain ⟨A,hA⟩ := h
  have hd' : (2048:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  let r : ℝ := (d - 20 : ℝ) / d
  have hr : 0 < r := div_pos (by linarith) hp
  let p := fun i => expand r (readTile (A i))
  have small (i : Idx) (w : ℂ) (hw : face (p i) w < 1/2) :
      face (readTile (A i)) (r • w) < 1/2 - 10/(d:ℝ) := by
    rw [expandFace hr, show 1/2 - 10/(d:ℝ) = r * (1/2) by unfold r; field_simp; ring]
    exact mul_lt_mul_of_pos_left hw hr
  refine ⟨p,fun i => readUnit (b := A i) (hA.1 i).2,?_,?_⟩
  · intro i w hw
    have hi := small i w hw
    obtain ⟨z,hz⟩ := nearPixel hd (hA.1 i) _ hi
    have hm := hA.2.1 i z (nearInk hd (hA.1 i).2 _ hi z hz)
    have hs : box (pt z) ≤ (k:ℝ) / d / 2 := by
      rw [ptBox]
      have ht := (Rat.cast_le (K := ℝ)).mpr hm
      push_cast at ht
      exact ht
    have e := boxLip (r • w) (pt z)
    rw [boxScale _ hr.le, norm_sub_rev] at e
    apply le_of_mul_le_mul_left _ hr
    rw [show r * (((k:ℝ)+4) / ((d:ℝ)-20) / 2) = (k:ℝ)/d/2 + 2/d by
      have : (0:ℝ) < d-20 := by linarith
      unfold r
      field_simp
      ring]
    linarith
  · intro i j hij w hi hj
    obtain ⟨z,hz⟩ := nearPixel hd (hA.1 i) _ (small i w hi)
    exact hA.2.2 i j hij z (nearInk hd (hA.1 i).2 _ (small i w hi) z hz)
      (nearInk hd (hA.1 j).2 _ (small j w hj) z hz)

lemma upwards {k l : ℕ} (h : admissible d k) (hk : k ≤ l) : admissible d l := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,hA.1,fun i w hw => (hA.2.1 i w hw).trans ?_,hA.2.2⟩
  gcongr

lemma countLe {k : ℕ} (h : admissible d k) : count d ≤ k := by
  have hs : blanks d ⊆ Finset.range k := by
    intro j hj
    rw [Finset.mem_range]
    exact lt_of_not_ge fun hkj => (Finset.mem_filter.mp hj).2 (upwards h hkj)
  simpa [count] using Finset.card_le_card hs

lemma testCount (h : count d < 17*d) : admissible d (count d) := by
  by_contra hn
  have hs : Finset.range (count d+1) ⊆ blanks d := by
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj'.trans_lt h),
      fun ht => hn (upwards ht hj')⟩
  have ht := Finset.card_le_card hs
  rw [Finset.card_range] at ht
  exact (Nat.not_succ_le_self (count d)) ht


lemma countBounds {L p} (h : Good L p) (hL : L ≤ 17)
    (hmin : ∀ x q, Good x q → L ≤ x) (hd : 2048 ≤ d) :
    L * d - 344 ≤ (count d : ℝ) ∧ (count d : ℝ) ≤ L * d + 1 := by
  have hd' : (2048:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  constructor
  · by_cases hc : count d < 17*d
    · obtain ⟨q,hq⟩ := physical hd (testCount hc)
      have e := (le_div_iff₀ (by linarith : 0 < (d:ℝ)-20)).mp (hmin _ q hq)
      linarith
    · have he : 17 * (d:ℝ) ≤ count d := by exact_mod_cast le_of_not_gt hc
      linarith [mul_le_mul_of_nonneg_right hL hp.le]
  · have hn : 0 ≤ L := by linarith [h.center 0, boxNN (p 0).1]
    have ht := countLe (digital hd h hL ⌈L*d⌉₊ ((le_div_iff₀ hp).mpr (Nat.le_ceil _)))
    exact (Nat.cast_le.mpr ht).trans (Nat.ceil_lt_add_one (mul_nonneg hn hp.le)).le

lemma big (n : ℕ) : 2048 ≤ scale n :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma twice (n : ℕ) : (scale (n+1) : ℝ) = 2 * scale n := by
  unfold scale
  push_cast
  ring

def Bounds (L : ℝ) : Prop := ∀ n : ℕ, L * scale n - 344 ≤ (count (scale n) : ℝ) ∧
  (count (scale n) : ℝ) ≤ L * scale n + 1

lemma seriesData : ∃ L, Bounds L ∧ (∃ p, Good L p) ∧ ∀ x p, Good x p → L ≤ x := by
  obtain ⟨L,⟨p,hp⟩,hl,hm⟩ := least
  exact ⟨L,fun n => countBounds hp hl hm (big n),⟨p,hp⟩,hm⟩

lemma digitFormula {L : ℝ} (h : Bounds L) (n : ℕ) :
    (digit n : ℝ) = count (scale (n+1)) + 1024 - 2 * (count (scale n) : ℝ) ∧
    digit n ≤ 1713 := by
  have a := h n
  have b := h (n+1)
  rw [twice] at b
  have ht : 2 * count (scale n) ≤ count (scale (n+1)) + 1024 := by
    exact_mod_cast (show 2 * (count (scale n) : ℝ) ≤ (count (scale (n+1)) : ℝ) + 1024 by
      linarith)
  have hu : count (scale (n+1)) + 1024 ≤ 1713 + 2 * count (scale n) := by
    exact_mod_cast (show (count (scale (n+1)) : ℝ) + 1024 ≤
      1713 + 2 * (count (scale n) : ℝ) by linarith)
  unfold digit
  exact ⟨by rw [Nat.cast_sub ht]; push_cast; rfl, Nat.sub_le_iff_le_add.mpr hu⟩

lemma tailBound {L : ℝ} (h : Bounds L) (n : ℕ) :
    L - (1/2:ℝ)^n ≤ (coeff n : ℝ) ∧ (coeff n : ℝ) ≤ L := by
  have hn : 0 < (scale n : ℝ) := by
    have : (2048:ℝ) ≤ scale n := by exact_mod_cast big n
    linarith
  have e : (1/2:ℝ)^n * scale n = 2048 := by
    unfold scale
    push_cast
    rw [div_pow, one_pow]
    field_simp
  unfold coeff
  push_cast
  rw [le_div_iff₀ hn, div_le_iff₀ hn]
  constructor <;> linarith [h n]

lemma expansion {L : ℝ} (h : Bounds L) :
    HasSum (fun n : ℕ => (digit n : ℝ) / scale (n+1)) (L - (coeff 0 : ℝ)) := by
  have e (n : ℕ) : (digit n : ℝ) / scale (n+1) = (coeff (n+1) : ℝ) - coeff n := by
    rw [(digitFormula h n).1]
    unfold coeff
    push_cast
    rw [twice]
    ring
  have ht : Tendsto (fun n : ℕ => (coeff n : ℝ)) atTop (𝓝 L) := by
    have hz : Tendsto (fun n : ℕ => L - (1/2:ℝ)^n) atTop (𝓝 L) := by
      simpa using (tendsto_const_nhds (x := L)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds
      (fun n => (tailBound h n).1) (fun n => (tailBound h n).2)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  simp_rw [e, Finset.sum_range_sub (fun n => (coeff n : ℝ))]
  exact ht.sub tendsto_const_nhds

end
end Pixel17

/-- 整数系数上界为 1713 的二进级数。第 n 个有理近似的误差不超过 2^(-n)。 -/
noncomputable def OMA.answer : ℝ :=
  (Pixel17.coeff 0 : ℝ) + ∑' n : ℕ, (Pixel17.digit n : ℝ) / Pixel17.scale (n+1)

namespace Pixel17

lemma value {L : ℝ} (h : Bounds L) : OMA.answer = L := by
  rw [OMA.answer, (expansion h).tsum_eq, add_sub_cancel]

theorem precision (n : ℕ) :
    digit n ≤ 1713 ∧ 0 ≤ OMA.answer - (coeff n : ℝ) ∧
      OMA.answer - (coeff n : ℝ) ≤ (1/2:ℝ)^n := by
  obtain ⟨L,h,-⟩ := seriesData
  rw [value h]
  exact ⟨(digitFormula h n).2, sub_nonneg.mpr (tailBound h n).2, by linarith [tailBound h n]⟩

end Pixel17

theorem OMA.solution : SquarePacking.least_seventeen_square_packing_in_square.answer = OMA.answer →
    type_of% @SquarePacking.least_seventeen_square_packing_in_square := by
  intro h
  rw [h]
  obtain ⟨L,hb,⟨p,hp⟩,hm⟩ := Pixel17.seriesData
  rw [Pixel17.value hb]
  refine ⟨Pixel17.toPack hp, ?_⟩
  rintro x ⟨P⟩
  obtain ⟨q,hq⟩ := Pixel17.toGood P
  exact hm x q hq
