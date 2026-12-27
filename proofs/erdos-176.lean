import OMAStatements.S_erdos_176

/-
固定长度的反例构造改编自 Cinna Davis 和 OpenAI Codex 的公开 Lean 代码。
https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/
https://github.com/1337isnot1337/solved-conjectures/tree/main/lean/Conjectures
下方各段标明原模块名。最后两条定理将反例用于本题的自然数区间。

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Conjectures.Erdos176Patterns
/-!
A quantitative word-counting lemma for the paired scales construction.
Threshold tests of linear functionals shatter only linearly independent
subfamilies. A dummy scalar accounts for all affine offsets. We count
strict signs, including equality on the nonpositive side of each test.
-/

namespace E176
open Finset Module
open scoped Classical
noncomputable section

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [Fintype ι] [FiniteDimensional ℝ V] in
private theorem independent (l : ι → Dual ℝ V)
    (A : Finset (Finset ι)) (h : ∀ T ∈ A, ∃ v, ∀ i, i ∈ T ↔ 0 < l i v)
    {s : Finset ι} (hs : A.Shatters s) :
    LinearIndependent ℝ (fun i : s => l i.val) := by
  have nonpos (g : s → ℝ) (hg : ∑ i : s, g i • l i.val = 0) (j : s) : g j ≤ 0 := by
    by_contra! hj
    let t := s.filter fun a => ∃ ha : a ∈ s, 0 < g ⟨a, ha⟩
    obtain ⟨T, hT, ht⟩ := hs (show t ⊆ s from filter_subset _ _)
    obtain ⟨v, hv⟩ := h T hT
    have hsign (i : s) : 0 < l i.val v ↔ 0 < g i := by
      have e : i.val ∈ T ↔ i.val ∈ s ∩ T := by simp [i.property]
      rw [← hv, e, ht]
      exact ⟨fun h => by obtain ⟨_, hp⟩ := (mem_filter.mp h).2; exact hp,
        fun hp => mem_filter.mpr ⟨i.property, i.property, hp⟩⟩
    have hzero := congrArg (fun f : Dual ℝ V => f v) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at hzero
    have hpos : 0 < ∑ i : s, g i * l i.val v := by
      refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ _, mul_pos hj ((hsign j).mpr hj)⟩
      by_cases hi : 0 < g i
      · exact (mul_pos hi ((hsign i).mpr hi)).le
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hi)
        (not_lt.mp (fun hf => hi ((hsign i).mp hf)))
    exact hpos.ne' hzero
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hneg := nonpos (fun i => -g i) (by
    ext v
    have he := congrArg (fun f : Dual ℝ V => f v) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, neg_mul, sum_neg_distrib] at he ⊢
    exact neg_eq_zero.mpr he) i
  exact le_antisymm (nonpos g hg i) (neg_nonpos.mp hneg)

/-- The empty slot in a list of at most d indices is encoded by none. -/
private theorem few (A : Finset (Finset ι)) (d : ℕ) (h : ∀ s ∈ A, s.card ≤ d) :
    A.card ≤ (Fintype.card ι + 1)^d := by
  let decode := fun f : Fin d → Option ι => univ.filter fun i => ∃ j, f j = some i
  have sub : A ⊆ univ.image decode := by
    intro s hs
    obtain ⟨e⟩ : Nonempty (s ↪ Fin d) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h s hs)
    let f := fun j => if hj : ∃ i, e i = j then some hj.choose.val else none
    refine mem_image.mpr ⟨f, mem_univ _, ?_⟩
    ext a
    rw [show decode f = _ from rfl, mem_filter]
    constructor
    · rintro ⟨_, j, hj⟩
      unfold f at hj
      split at hj
      · exact Option.some.inj hj ▸ Subtype.property _
      contradiction
    intro ha
    let i : s := ⟨a, ha⟩
    have he : ∃ b, e b = e i := ⟨i, rfl⟩
    refine ⟨mem_univ _, e i, ?_⟩
    unfold f
    rw [dif_pos he, e.injective he.choose_spec]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

theorem patterns (l : ι → Dual ℝ V)
    (A : Finset (Finset ι)) (h : ∀ T ∈ A, ∃ v, ∀ i, i ∈ T ↔ 0 < l i v) :
    A.card ≤ (Fintype.card ι + 1)^(finrank ℝ V) := by
  refine (card_le_card_shatterer A).trans (few _ _ ?_)
  intro s hs
  have hi := independent l A h (mem_shatterer.mp hs)
  simpa using hi.fintype_card_le_finrank

/-- For any number of samples, count the arrays of floors of linear
measurements that fall in the given box. -/
theorem floors (l : ι → Dual ℝ V) (T : ℕ) :
    ∃ W : Finset (ι → ℤ),
      W.card ≤ (Fintype.card ι * (2*T+1)+1)^(finrank ℝ V+1) ∧
      ∀ v, (∀ i, |l i v| ≤ (T:ℝ)) → (fun i => ⌊l i v⌋) ∈ W := by
  let J := ↥(Icc (-(T:ℤ)) T)
  let a : ι × J → Dual ℝ (V × ℝ) := fun p =>
    (p.2.val : ℝ) • LinearMap.snd ℝ V ℝ - (l p.1).comp (LinearMap.fst ℝ V ℝ)
  let code := fun v : V => (univ : Finset (ι × J)).filter fun p => l p.1 v < (p.2.val:ℝ)
  let valid := fun v : V => ∀ i, |l i v| ≤ (T:ℝ)
  let P := univ.filter (fun s => ∃ v, valid v ∧ code v = s)
  have hp : P.card ≤ (Fintype.card ι * (2*T+1)+1)^(finrank ℝ V+1) := by
    have hJ : Fintype.card J = 2*T+1 := by
      unfold J
      rw [Fintype.card_coe, Int.card_Icc]
      omega
    have hh := patterns a P (by
      intro s hs
      obtain ⟨v, _, rfl⟩ := (mem_filter.mp hs).2
      exact ⟨(v, 1), fun p => by simp [code, a, sub_pos]⟩)
    simpa only [Fintype.card_prod, hJ, finrank_prod, finrank_self] using hh
  have hw : ∀ s : P, ∃ v, valid v ∧ code v = s.val := fun s => (mem_filter.mp s.property).2
  choose v hv he using hw
  let result := fun s => fun i => ⌊l i (v s)⌋
  refine ⟨univ.image result, card_image_le.trans (by simpa using hp), ?_⟩
  intro x hx
  let s : P := ⟨code x, mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩⟩
  refine mem_image.mpr ⟨s, mem_univ _, ?_⟩
  funext i
  have handle (x y : V) (hy : valid y) (heq : code x = code y) : ⌊l i y⌋ ≤ ⌊l i x⌋ := by
    by_contra! hlt
    have hj : ⌊l i y⌋ ∈ Icc (-(T:ℤ)) T := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hy i)
      exact mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; exact hlo),
        (Int.floor_mono hhi).trans (by simp)⟩
    let j : J := ⟨_, hj⟩
    have hm : (i, j) ∈ code x := mem_filter.mpr ⟨mem_univ _, Int.floor_lt.mp hlt⟩
    rw [heq] at hm
    exact (Int.floor_le (l i y)).not_gt (mem_filter.mp hm).2
  exact le_antisymm (handle x (v s) (hv s) (he s).symm) (handle (v s) x hx (he s))

end
end E176

-- Conjectures.Erdos176Labels
/-!
The labels for Erdős 176 use fractional parts of projections and
fractional parts of scaled sums of squares. Here the progression has
constant integral step (the fixed-length version).
-/
namespace E176
noncomputable section
open Finset

def Rel (x y : ℝ) : Prop := ∃ z : ℤ, x = y + z

variable {x y u v : ℝ}

theorem Rel.refl (x : ℝ) : Rel x x := ⟨0, by simp⟩

theorem Rel.symm (h : Rel x y) : Rel y x := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨-z, by push_cast; ring⟩

theorem Rel.trans (h : Rel x y) (k : Rel y u) : Rel x u := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨w, rfl⟩ := k
  exact ⟨w+z, by push_cast; ring⟩

theorem Rel.add (h : Rel x y) (k : Rel u v) : Rel (x+u) (y+v) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨w, rfl⟩ := k
  exact ⟨z+w, by push_cast; ring⟩

theorem Rel.sub (h : Rel x y) (k : Rel u v) : Rel (x-u) (y-v) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨w, rfl⟩ := k
  exact ⟨z-w, by push_cast; ring⟩

theorem Rel.mul (h : Rel x y) (k : ℤ) : Rel (k*x) (k*y) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨k*z, by push_cast; ring⟩

theorem Rel.nmul (h : Rel x y) (k : ℕ) : Rel (k*x) (k*y) := by
  simpa using h.mul (k:ℤ)

theorem Rel.sum {α : Type} (s : Finset α) {f g : α → ℝ} (h : ∀ a, Rel (f a) (g a)) :
    Rel (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  choose z hz using h
  refine ⟨∑ a ∈ s, z a, ?_⟩
  simp only [hz, sum_add_distrib, Int.cast_sum]

theorem relFrac (x : ℝ) : Rel (Int.fract x) x :=
  ⟨-⌊x⌋, by simp [Int.fract, sub_eq_add_neg]⟩

theorem Rel.frac (h : Rel x y) : Int.fract x = Int.fract y := by
  obtain ⟨z, rfl⟩ := h
  exact Int.fract_add_intCast ..

theorem Rel.eq (h : Rel x y) (hs : |x-y| < 1) : x = y := by
  obtain ⟨z, rfl⟩ := h
  rw [add_sub_cancel_left] at hs
  have hh : |z| < 1 := by exact_mod_cast hs
  have hz : z = 0 := by have := abs_lt.mp hh; omega
  simp [hz]

theorem cell {A : ℝ} (ha : 0 < A) (h : ⌊A*x⌋ = ⌊A*y⌋) : A*|x-y| < 1 := by
  rw [← abs_of_pos ha, ← abs_mul, mul_sub, abs_lt]
  have h1 := Int.floor_le (A*x)
  have h2 := Int.lt_floor_add_one (A*x)
  rw [h] at h1 h2
  constructor <;> linarith [Int.floor_le (A*y), Int.lt_floor_add_one (A*y)]

abbrev Scale (D : ℕ) := Fin D ⊕ Fin D

def level {D : ℕ} : Scale D → ℕ
  | .inl e => e.val
  | .inr e => (e.val + 1) * D

theorem pair {D s : ℕ} (hd : 0 < D) (hs : s ≤ D^2) :
    ∃ j : Fin D, ∃ e : Scale D, j.val ≤ level e ∧ level e + j.val = s := by
  by_cases h : s < D
  · exact ⟨⟨0, hd⟩, .inl ⟨s,h⟩, Nat.zero_le _, rfl⟩
  have ht : 1 ≤ s / D := (Nat.le_div_iff_mul_le hd).mpr (by simpa using not_lt.mp h)
  have hu : s / D ≤ D := Nat.div_le_of_le_mul (by rw [mul_comm, ← sq]; exact hs)
  let j : Fin D := ⟨s%D, Nat.mod_lt _ hd⟩
  let e : Fin D := ⟨s/D-1, by omega⟩
  have hh : level (.inr e) = s/D*D := by
    change (e.val+1)*D = _
    rw [show e.val + 1 = s/D from Nat.sub_add_cancel ht]
  refine ⟨j, .inr e, ?_, ?_⟩
  · rw [hh]
    exact j.isLt.le.trans (by simpa using Nat.mul_le_mul_right D ht)
  rw [hh, add_comm, mul_comm]
  exact Nat.mod_add_div ..

abbrev Coord (D : ℕ) := Fin D × Fin D
abbrev Obs (D : ℕ) := Fin D × Scale D
abbrev Label (D : ℕ) := (Coord D → ℤ) × (Obs D → ℤ)

def pt (a : ℤ) (d i : ℕ) : ℤ := a + (i:ℤ)*d
def U (B : ℕ) := B^12
def Q (B D : ℕ) := B^(D^2/4)
variable {D : ℕ}

def yval (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) (j : ℕ) (r : Fin D) : ℝ :=
  Int.fract ((B:ℝ)^j * (θ r * n))

def normAt (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) (j E : ℕ) : ℝ :=
  (B:ℝ)^(E-j) * ∑ r, yval B θ n j r ^ 2

def lab (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) : Label D :=
  (fun p => ⌊(U B:ℝ) * yval B θ n p.1.val p.2⌋,
   fun p => if p.1.val ≤ level p.2 then
     ⌊(U B:ℝ) * Int.fract (normAt B θ n p.1.val (level p.2))⌋ else 0)

def word (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) : Fin B → Label D :=
  fun i => lab B θ (pt a d i.val)

theorem line (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d i j : ℕ) (r : Fin D) :
    Rel (yval B θ (pt a d i) j r) (yval B θ a j r + i * yval B θ d j r) := by
  unfold yval pt
  refine (relFrac _).trans (Rel.trans ?_ (((relFrac _).add ((relFrac _).nmul i)).symm))
  push_cast
  ring_nf
  exact Rel.refl _

theorem scale (B : ℕ) (θ : Fin D → ℝ) (n : ℤ) (j E : ℕ) (h : j ≤ E) (r : Fin D) :
    Rel ((B:ℝ)^(E-j) * yval B θ n j r) (yval B θ n E r) := by
  have hh := (relFrac ((B:ℝ)^j * (θ r * n))).nmul (B^(E-j))
  push_cast at hh
  rw [← mul_assoc _ ((B:ℝ)^j), ← pow_add, Nat.sub_add_cancel h] at hh
  exact hh.trans (relFrac _).symm

end
end E176

-- Conjectures.Erdos176Measurements
/-!
Jointly track the integer parts and subdivided fractional parts of many
linear measurements in at most ten times D squared dimensions.
-/
namespace E176
noncomputable section
open Finset Module
open scoped Classical

def K (B : ℕ) := 16 * B^3
def budget (B D : ℕ) := B^(242 * D^2)

theorem numcells {B D n r : ℕ} (hb : 10 ≤ B) (hd : 0 < D)
    (hn : n ≤ 2 * B^3) (hr : r ≤ 10*D^2) :
    (n*2*(2*(U B*K B)+1)+1)^(r+1) ≤ budget B D := by
  have hb1 : 1 ≤ B := by omega
  have h18 : 1 ≤ B^18 := one_le_pow₀ hb1
  have h4 : 133 ≤ B^4 := by
    exact (by decide : 133 ≤ 10^4).trans (Nat.pow_le_pow_left hb _)
  have hc : n*2*(2*(U B*K B)+1)+1 ≤ B^22 := by
    calc
      _ ≤ (2*B^3)*2*(2*(U B*K B)+1)+1 := by gcongr
      _ = 128*B^18 + 4*B^3+1 := by unfold U K; ring
      _ ≤ 133 * B^18 := by
        have : B^3 ≤ B^18 := Nat.pow_le_pow_right hb1 (by decide)
        omega
      _ ≤ B^4 * B^18 := by gcongr
      _ = B^22 := by ring
  have hr1 : r+1 ≤ 11*D^2 := by have := one_le_pow₀ (show 1 ≤ D from hd) (n:=2); omega
  calc
    _ ≤ (B^22)^(r+1) := Nat.pow_le_pow_left hc _
    _ ≤ (B^22)^(11*D^2) := Nat.pow_le_pow_right (one_le_pow₀ hb1) hr1
    _ = budget B D := by rw [budget, ← pow_mul]; ring

def readout (B : ℕ) (x : ℝ) : ℤ × ℤ :=
  (⌊x⌋, ⌊(U B:ℝ) * Int.fract x⌋)

theorem measurements {B D : ℕ} (hb : 10 ≤ B) (hd : 0 < D)
    {ι α : Type} [Fintype ι] [Fintype α] (hn : Fintype.card ι ≤ 2 * B^3)
    (hr : Fintype.card α ≤ 10*D^2) (l : ι → Dual ℝ (α → ℝ)) :
    ∃ W : Finset (ι → ℤ × ℤ), W.card ≤ budget B D ∧
      ∀ v, (∀ i, |l i v| ≤ (K B:ℝ)) → (fun i => readout B (l i v)) ∈ W := by
  let L : ι × Bool → Dual ℝ (α → ℝ) := fun p =>
    if p.2 then (U B:ℝ) • l p.1 else l p.1
  obtain ⟨W, hw, hmem⟩ := floors L (U B * K B)
  let dec := fun f : ι × Bool → ℤ => fun i =>
    (f (i,false), f (i,true) - (U B:ℤ) * f (i,false))
  refine ⟨W.image dec, card_image_le.trans (hw.trans ?_), ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_bool, finrank_pi] using
      numcells hb hd hn hr
  intro v hv
  have hu : (1:ℝ) ≤ (U B:ℝ) := by
    exact_mod_cast (one_le_pow₀ (show 1 ≤ B by omega) (n:=12))
  have he (i : ι × Bool) : |L i v| ≤ ((U B * K B:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    rcases i with ⟨i, _|_⟩
    · exact (hv i).trans (le_mul_of_one_le_left (by positivity) hu)
    change |(U B:ℝ) * l i v| ≤ _
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
  refine mem_image.mpr ⟨_, hmem v he, ?_⟩
  funext i
  change (⌊l i v⌋, ⌊(U B:ℝ) * l i v⌋ - (U B:ℤ)*⌊l i v⌋) = _
  unfold readout Int.fract
  rw [mul_sub, ← Int.cast_natCast (R:=ℝ) (U B), ← Int.cast_mul, Int.floor_sub_intCast]

variable {B D : ℕ}
abbrev Entry (B D : ℕ) := Fin B × Coord D
abbrev Track (B D : ℕ) := Entry B D → ℤ × ℤ

def L (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d i j : ℕ) (r : Fin D) :=
  yval B θ a j r + (i:ℝ) * yval B θ d j r

theorem Lbounds (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) (i : Fin B) (j : ℕ) (r : Fin D) :
    0 ≤ L B θ a d i.val j r ∧ L B θ a d i.val j r ≤ B := by
  unfold L yval
  refine ⟨add_nonneg (Int.fract_nonneg _) (mul_nonneg (by positivity) (Int.fract_nonneg _)), ?_⟩
  exact (add_le_add (Int.fract_lt_one _).le
    (mul_le_of_le_one_right (Nat.cast_nonneg i.val) (Int.fract_lt_one _).le)).trans
      (by exact_mod_cast (show 1 + i.val ≤ B by omega))

def record (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) : Track B D :=
  fun p => readout B (L B θ a d p.1.val p.2.1.val p.2.2)

theorem tracks (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) (θ : Fin D → ℝ) :
    ∃ W : Finset (Track B D), W.card ≤ budget B D ∧ ∀ a d, record B θ a d ∈ W := by
  let l : Entry B D → Dual ℝ (Coord D × Bool → ℝ) :=
    fun p => LinearMap.proj (p.2,false) + (p.1.val:ℝ) • LinearMap.proj (p.2,true)
  have hn : Fintype.card (Entry B D) ≤ 2*B^3 := by
    simp only [Entry, Coord, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_left B (Nat.mul_le_mul hdb hdb)).trans (by nlinarith)
  have hr : Fintype.card (Coord D × Bool) ≤ 10*D^2 := by
    simp only [Coord, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith
  obtain ⟨W, hw, hm⟩ := measurements hb hd hn hr l
  refine ⟨W, hw, fun a d => ?_⟩
  let v : Coord D × Bool → ℝ := fun x =>
    yval B θ (if x.2 then d else a) x.1.1.val x.1.2
  apply hm v
  rintro ⟨i,j,r⟩
  obtain ⟨hlo,hhi⟩ := Lbounds θ a d i j.val r
  change |L B θ a d i.val j.val r| ≤ _
  rw [abs_of_nonneg hlo]
  apply hhi.trans
  have : B ≤ B^3 := Nat.le_self_pow (by decide) _
  exact_mod_cast (show B ≤ K B by unfold K; omega)

end
end E176

-- Conjectures.Erdos176Expansion
/-!
Reducing a quadratic observation modulo one. After fixing the carries,
the remaining tests are linear in three coefficients per pair and the
two vectors attached to its higher scale.
-/
namespace E176
open Finset Module
noncomputable section

variable {B D : ℕ}
abbrev Param (D : ℕ) := Obs D × Fin 3 ⊕ Scale D × Fin D × Bool
abbrev Test (B D : ℕ) := Fin B × Obs D

def obsMap (T : Track B D) (p : Test B D) : Dual ℝ (Param D → ℝ) :=
  LinearMap.proj (.inl (p.2,0)) +
    (p.1.val:ℝ) • LinearMap.proj (.inl (p.2,1)) +
    (p.1.val:ℝ)^2 • LinearMap.proj (.inl (p.2,2)) -
    (2:ℝ) • ∑ r, ((T (p.1,p.2.1,r)).1:ℝ) •
      (LinearMap.proj (.inr (p.2.2,r,false)) +
        (p.1.val:ℝ) • LinearMap.proj (.inr (p.2.2,r,true)))

def params (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) : Param D → ℝ
  | .inr (e,r,s) => yval B θ (if s then d else a) (level e) r
  | .inl ((j,e),t) =>
    Int.fract ((B:ℝ)^(level e-j.val) * ∑ r,
      let x := yval B θ a j.val r
      let v := yval B θ d j.val r
      if t = 0 then x^2 else if t = 1 then 2*x*v else v^2)

theorem obsEval (T : Track B D) (i : Fin B) (j : Fin D) (e : Scale D) (v : Param D → ℝ) :
    obsMap T (i,j,e) v =
      v (.inl ((j,e),0)) + (i.val:ℝ)*v (.inl ((j,e),1)) +
      (i.val:ℝ)^2*v (.inl ((j,e),2)) -
      2*∑ r, ((T (i,j,r)).1:ℝ) * (v (.inr (e,r,false)) + i.val*v (.inr (e,r,true))) := by
  simp only [obsMap, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, LinearMap.proj_apply]

theorem liftL (θ : Fin D → ℝ) (a : ℤ) (d i j E : ℕ) (h : j ≤ E) (r : Fin D) :
    Rel ((B:ℝ)^(E-j) * L B θ a d i j r) (L B θ a d i E r) := by
  unfold L
  rw [mul_add, mul_left_comm _ (i:ℝ)]
  exact (scale B θ a j E h r).add ((scale B θ d j E h r).nmul i)

theorem exactFrac (B : ℕ) (θ : Fin D → ℝ) (a : ℤ) (d i j : ℕ) (r : Fin D) :
    yval B θ (pt a d i) j r = Int.fract (L B θ a d i j r) := by
  have hh := (line B θ a d i j r).frac
  simpa only [L, yval, Int.fract_fract] using hh

theorem quad (k : ℕ) (x z : ℝ) (h : Rel ((k:ℝ)*x) z) :
    Rel ((k:ℝ)*Int.fract x ^ 2) ((k:ℝ)*x^2 - 2*(⌊x⌋:ℝ)*z) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨k * ⌊x⌋^2 - 2 * ⌊x⌋ * w, ?_⟩
  unfold Int.fract
  push_cast
  linear_combination -2 * (⌊x⌋:ℝ) * hw

private theorem poly (θ : Fin D → ℝ) (a : ℤ) (d : ℕ)
    (i : Fin B) (j : Fin D) (e : Scale D) :
    let v := params B θ a d
    Rel ((B:ℝ)^(level e-j.val) * ∑ r, L B θ a d i.val j.val r ^ 2)
      (v (.inl ((j,e),0)) + i.val*v (.inl ((j,e),1)) + (i.val:ℝ)^2*v (.inl ((j,e),2))) := by
  let x := yval B θ a j.val
  let z := yval B θ d j.val
  let c := (B:ℝ)^(level e-j.val)
  have h0 := relFrac (c * ∑ r, x r ^ 2)
  have h1 := (relFrac (c * ∑ r, 2*x r*z r)).nmul i.val
  have h2 := (relFrac (c * ∑ r, z r^2)).nmul (i.val^2)
  rw [Nat.cast_pow] at h2
  refine Rel.trans ?_ ((h0.add h1).add h2).symm
  change Rel (c * ∑ r, (x r + i.val*z r)^2) _
  have he : c * (∑ r, (x r + i.val*z r)^2) =
      c * (∑ r, x r^2) + i.val * (c * ∑ r, 2*x r*z r) +
      (i.val:ℝ)^2 * (c * ∑ r, z r^2) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [he]
  exact Rel.refl _

theorem obsCorrect (θ : Fin D → ℝ) (a : ℤ) (d : ℕ)
    (i : Fin B) (j : Fin D) (e : Scale D) (h : j.val ≤ level e) :
    Rel (normAt B θ (pt a d i.val) j.val (level e))
      (obsMap (record B θ a d) (i,j,e) (params B θ a d)) := by
  rw [obsEval]
  refine Rel.trans ?_ ((poly θ a d i j e).sub (Rel.refl _))
  unfold normAt
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply Rel.sum
  intro r
  rw [exactFrac, ← mul_assoc (2:ℝ)]
  have he := quad (B^(level e-j.val)) (L B θ a d i.val j.val r)
    (L B θ a d i.val (level e) r) (by push_cast; exact liftL θ a d _ _ _ h r)
  push_cast at he
  exact he

end
end E176

-- Conjectures.Erdos176Words
/-!
At fixed length B and dimension D, the joint set of label words on
*all* progressions has size at most B raised to 484 D squared.
-/
namespace E176
noncomputable section
open Finset Module
open scoped Classical

variable {B D : ℕ}

private theorem obsBound (hb : 10 ≤ B) (hdb : D ≤ B) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ)
    (p : Test B D) :
    |obsMap (record B θ a d) p (params B θ a d)| ≤ (K B:ℝ) := by
  obtain ⟨i,j,e⟩ := p
  rw [obsEval]
  let v := params B θ a d
  have hc (t : Fin 3) : v (.inl ((j,e),t)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hi : (i.val:ℝ) ≤ B := by exact_mod_cast i.isLt.le
  have hi0 : (0:ℝ) ≤ i.val := by positivity
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have u : 0 ≤ ∑ r, ((record B θ a d (i,j,r)).1:ℝ) * L B θ a d i.val (level e) r := by
    refine sum_nonneg (fun r _ => mul_nonneg ?_ (Lbounds θ a d i _ r).1)
    have hx : 0 ≤ (record B θ a d (i,j,r)).1 := Int.floor_nonneg.mpr (Lbounds θ a d i j.val r).1
    exact_mod_cast hx
  have w : (∑ r, ((record B θ a d (i,j,r)).1:ℝ) * L B θ a d i.val (level e) r) ≤ (B:ℝ)^3 := by
    calc
      _ ≤ ∑ _ : Fin D, (B:ℝ) * B := by
        refine sum_le_sum (fun r _ => mul_le_mul ?_ (Lbounds θ a d i _ r).2
          (Lbounds θ a d i _ r).1 (by positivity))
        exact (Int.floor_le _).trans (Lbounds θ a d i _ r).2
      _ = (D:ℝ) * (B*B:ℝ) := by simp
      _ ≤ (B:ℝ) * (B*B:ℝ) := by gcongr
      _ = (B:ℝ)^3 := by ring
  have hi1 := mul_le_of_le_one_right hi0 (hc 1).2
  have hi2 := mul_le_of_le_one_right (sq_nonneg (i.val:ℝ)) (hc 2).2
  have h3 : (B:ℝ)^2 ≤ (B:ℝ)^3 := pow_le_pow_right₀ h1 (by decide)
  have h2 : (B:ℝ) ≤ (B:ℝ)^2 := le_self_pow₀ h1 (by decide)
  change |v (.inl ((j,e),0)) + (i.val:ℝ)*v (.inl ((j,e),1)) +
      (i.val:ℝ)^2*v (.inl ((j,e),2)) -
      2*∑ r, ((record B θ a d (i,j,r)).1:ℝ) * L B θ a d i.val (level e) r| ≤ _
  rw [abs_le]
  unfold K
  push_cast
  constructor
  · linarith [(hc 0).1, mul_nonneg hi0 (hc 1).1,
      mul_nonneg (sq_nonneg (i.val:ℝ)) (hc 2).1]
  · linarith [(hc 0).2, pow_le_pow_left₀ hi0 hi 2]

private def decode (T : Track B D) (f : Test B D → ℤ × ℤ) : Fin B → Label D :=
  fun i => (fun p => (T (i,p)).2,
    fun p => if p.1.val ≤ level p.2 then (f (i,p)).2 else 0)

private theorem decode_actual (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) :
    decode (record B θ a d)
      (fun p => readout B (obsMap (record B θ a d) p (params B θ a d))) = word B θ a d := by
  funext i
  apply Prod.ext
  · funext p
    simp only [decode, record, readout, word, lab, exactFrac]
  funext p
  simp only [decode, word, lab, readout]
  split
  · next h => rw [(obsCorrect θ a d i p.1 p.2 h).frac]
  rfl

theorem words (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) (θ : Fin D → ℝ) :
    ∃ W : Finset (Fin B → Label D), W.card ≤ B^(484*D^2) ∧ ∀ a d, word B θ a d ∈ W := by
  have hn : Fintype.card (Test B D) ≤ 2*B^3 := by
    simp only [Test, Obs, Scale, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    calc
      _ ≤ B * (B * (B+B)) := by gcongr
      _ = _ := by ring
  have hr : Fintype.card (Param D) ≤ 10*D^2 := by
    simp only [Param, Obs, Scale, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_fin]
    exact le_of_eq (by ring)
  obtain ⟨W, hw, hm⟩ := tracks hb hd hdb θ
  choose M hM h using fun T : Track B D => measurements hb hd hn hr (obsMap T)
  refine ⟨W.biUnion (fun T => (M T).image (decode T)), ?_, fun a d => ?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ W, budget B D := sum_le_sum (fun T _ => card_image_le.trans (hM T))
      _ = W.card * budget B D := by simp
      _ ≤ budget B D * budget B D := Nat.mul_le_mul_right _ hw
      _ = _ := by rw [budget, ← pow_add]; ring
  refine mem_biUnion.mpr ⟨_, hm a d, mem_image.mpr ⟨_, ?_, decode_actual θ a d⟩⟩
  exact h _ _ (obsBound hb hdb θ a d)

end
end E176

-- Conjectures.Erdos176Detect
/-!
Select a scale at which a difference of two equal labels is detectable
by a quadratic test. We use the difference itself, without dividing it
by the distance between the two positions.
-/
namespace E176
open Finset
open scoped Classical
noncomputable section

def theta (B D : ℕ) (r : Fin D) := 1 / (Q B D:ℝ)^(r.val+1)

variable {B D : ℕ}

def delta (B D : ℕ) (a : ℤ) (d p j : ℕ) (r : Fin D) :=
  yval B (theta B D) (pt a d p) j r - yval B (theta B D) a j r

def energy (B D : ℕ) (a : ℤ) (d p : ℕ) :=
  ∑ r, delta B D a d p 0 r ^ 2

theorem raw (B D : ℕ) (a : ℤ) (d p : ℕ) (r : Fin D) :
    Rel (delta B D a d p 0 r) (((p*d:ℕ):ℝ) / (Q B D:ℝ)^(r.val+1)) := by
  unfold delta yval
  refine ((relFrac _).sub (relFrac _)).trans ?_
  unfold theta pt
  push_cast
  ring_nf
  exact Rel.refl _

theorem gap_small (hb : 10 ≤ B) {a : ℤ} {d p : ℕ}
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a) (j r : Fin D) :
    (B:ℝ)^12 * |delta B D a d p j.val r| < 1 := by
  have h := congrFun (congrArg Prod.fst hp) (j,r)
  have hu : (0:ℝ) < (U B:ℝ) := by
    have : 0 < B := by omega
    unfold U
    positivity
  have he := cell hu (x:=yval B (theta B D) (pt a d p) j.val r)
    (y:=yval B (theta B D) a j.val r) h
  simpa only [delta, U, Nat.cast_pow] using he

theorem gap_quarter (hb : 10 ≤ B) {x : ℝ} (hx : (B:ℝ)^12 * |x| < 1) : |x| < 1/4 := by
  have h : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h4 : (4:ℝ) ≤ (B:ℝ)^12 := by
    exact (by norm_num : (4:ℝ) ≤ 10^12).trans (pow_le_pow_left₀ (by norm_num) h _)
  linarith [mul_le_mul_of_nonneg_right h4 (abs_nonneg x)]

private theorem first {q x D : ℕ} (hq : 0 < q) (hx : 0 < x) (h : 2*x < q^D) :
    ∃ r : Fin D, let z := (x:ℝ)/(q:ℝ)^(r.val+1)
                 1 ≤ 2*(q:ℝ)*z ∧ z < 1/2 := by
  have hex : ∃ n : ℕ, 2*x < q^n := ⟨D,h⟩
  let n := Nat.find hex
  have hs : 2*x < q^n := Nat.find_spec hex
  have hn : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega, pow_zero] at hs
    omega
  have hd : n ≤ D := Nat.find_min' hex h
  let r : Fin D := ⟨n-1, by omega⟩
  have hm : q^r.val ≤ 2*x := le_of_not_gt (Nat.find_min hex (show r.val < n from
    Nat.sub_lt hn (by decide)))
  have hr : r.val+1 = n := Nat.sub_add_cancel hn
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨r, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity), pow_succ, one_mul]
    have hr' : (q:ℝ)^r.val ≤ 2*x := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right hr' hqr.le]
  rw [hr, div_lt_iff₀ (by positivity)]
  have : (2:ℝ)*x < (q:ℝ)^n := by exact_mod_cast hs
  linarith

theorem energy_ge (hb : 10 ≤ B) {a : ℤ} {d p : ℕ}
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hx : 0 < p*d) (h : 2*(p*d) < (Q B D)^D) :
    1 ≤ (B:ℝ)^6 * ((B:ℝ)^(D^2) * energy B D a d p) := by
  have hq : 0 < Q B D := pow_pos (by omega : 0 < B) _
  obtain ⟨r, hl, hu⟩ := first hq hx h
  have hsmall := gap_quarter hb (gap_small hb hp (⟨0, Nat.zero_lt_of_lt r.isLt⟩) r)
  change |delta B D a d p 0 r| < 1/4 at hsmall
  have he := (raw B D a d p r).eq (by
    rw [abs_lt]
    have hnon : 0 ≤ ((p*d:ℕ):ℝ)/(Q B D:ℝ)^(r.val+1) := by positivity
    constructor <;> linarith [(abs_lt.mp hsmall).1, (abs_lt.mp hsmall).2])
  rw [← he] at hl
  have hsq : 1 ≤ (2*(Q B D:ℝ)*delta B D a d p 0 r)^2 := one_le_pow₀ hl
  have hE : delta B D a d p 0 r ^ 2 ≤ energy B D a d p :=
    single_le_sum (f:=fun i => delta B D a d p 0 i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h4 : (4:ℝ) ≤ (B:ℝ)^6 := (by norm_num : (4:ℝ) ≤ 10^6).trans
    (pow_le_pow_left₀ (by norm_num) h10 _)
  have hQ : (Q B D:ℝ)^2 ≤ (B:ℝ)^(D^2) := by
    rw [Q, Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine hsq.trans ?_
  rw [mul_pow, mul_pow, mul_assoc, show (2:ℝ)^2 = 4 by norm_num]
  have hE0 := (sq_nonneg _).trans hE
  gcongr

theorem energy_at (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) {a : ℤ} {d p : ℕ}
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hx : 0 < p*d) (h : 2*(p*d) < (Q B D)^D) :
    ∃ s ≤ D^2, 1 ≤ (B:ℝ)^6 * ((B:ℝ)^s * energy B D a d p) ∧
      (B:ℝ)^6 * ((B:ℝ)^s * energy B D a d p) < B := by
  have hex : ∃ s : ℕ, 1 ≤ (B:ℝ)^6 * ((B:ℝ)^s * energy B D a d p) :=
    ⟨_, energy_ge hb hp hx h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (energy_ge hb hp hx h), Nat.find_spec hex, ?_⟩
  have hb' : (10:ℝ) ≤ B := by exact_mod_cast hb
  cases hs : Nat.find hex with
  | zero =>
    rw [pow_zero, one_mul, energy, mul_sum]
    calc
      _ < ∑ _ : Fin D, (1:ℝ) := by
        have : Nonempty (Fin D) := ⟨⟨0,hd⟩⟩
        refine sum_lt_sum_of_nonempty univ_nonempty fun r _ => ?_
        have h0 : (B:ℝ)^12 * |delta B D a d p 0 r| < 1 :=
          gap_small hb hp ⟨0,hd⟩ r
        have h1 := gap_quarter hb h0
        refine lt_of_le_of_lt (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)) h0
        · exact pow_le_pow_right₀ (by linarith) (by decide)
        · rw [← sq_abs]
          nlinarith [abs_nonneg (delta B D a d p 0 r)]
      _ ≤ (B:ℝ) := by simpa using (show (D:ℝ) ≤ B by exact_mod_cast hdb)
  | succ t =>
    have hl := lt_of_not_ge (Nat.find_min hex (show t < Nat.find hex by omega))
    rw [pow_succ _ t]
    linarith [mul_lt_mul_of_pos_right hl (show (0:ℝ) < B by linarith)]

end
end E176

-- Conjectures.Erdos176Rigid
/-!
Small congruent quantities agree exactly. This forces the coordinate
differences at the selected scale to be linear in the position.
-/
namespace E176
noncomputable section
open Finset

variable {B D : ℕ}

theorem less (hb : 10 ≤ B) {x c : ℝ} (h : (B:ℝ)^12 * |x| < 1)
    (hc : 0 ≤ c) (hu : c ≤ (B:ℝ)^2) :
    |c*x| < 1/4 ∧ (B:ℝ)^6 * |c*x| < 1/4 := by
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h4 : (4:ℝ) ≤ (B:ℝ)^4 :=
    (by norm_num : (4:ℝ) ≤ 10^4).trans (pow_le_pow_left₀ (by norm_num) h10 _)
  have he : 4 * ((B:ℝ)^6 * |c*x|) < 1 := by
    rw [abs_mul, abs_of_nonneg hc]
    refine lt_of_le_of_lt ?_ h
    calc
      _ ≤ (B:ℝ)^4 * ((B:ℝ)^6 * ((B:ℝ)^2 * |x|)) := by gcongr
      _ = _ := by ring
  have h1 : (1:ℝ) ≤ (B:ℝ)^6 := one_le_pow₀ (by linarith)
  constructor <;> linarith [le_mul_of_one_le_left (abs_nonneg (c*x)) h1]

theorem proportional (hb : 10 ≤ B) {a : ℤ} {d p q : ℕ} (hpB : p ≤ B) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a) (r : Fin D) :
    (p:ℝ)*delta B D a d q 0 r = (q:ℝ)*delta B D a d p 0 r := by
  let z : Fin D := ⟨0, Nat.zero_lt_of_lt r.isLt⟩
  have h2 : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have h1 := (less hb (gap_small hb hq z r) (Nat.cast_nonneg p)
    (by exact_mod_cast hpB.trans h2)).1
  have h0 := (less hb (gap_small hb hp z r) (Nat.cast_nonneg q)
    (by exact_mod_cast hqB.trans h2)).1
  apply Rel.eq
  · refine ((raw B D a d q r).nmul p).trans (Rel.trans ?_ ((raw B D a d p r).nmul q).symm)
    push_cast
    ring_nf
    exact Rel.refl _
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  change |(p:ℝ)*delta B D a d q z.val r| + |(q:ℝ)*delta B D a d p z.val r| < 1
  linarith

theorem base_small (hb : 10 ≤ B) {x : ℝ} (hx : (B:ℝ)^6*x^2 < B) :
    (B:ℝ)*|x| < 1/4 := by
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h3 : (16:ℝ) ≤ (B:ℝ)^3 :=
    (by norm_num : (16:ℝ) ≤ 10^3).trans (pow_le_pow_left₀ (by norm_num) h10 _)
  have hg : (B:ℝ)^3 * ((B:ℝ)^3*x^2) < B := by linarith
  have hh : 16*((B:ℝ)^3*x^2) < B := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right h3 (by positivity)) hg
  have hh' : 16*((B:ℝ)^2*x^2) < 1 :=
    lt_of_mul_lt_mul_left (a:=(B:ℝ)) (by linarith) (by positivity)
  have he : ((B:ℝ)*|x|)^2 < (1/4:ℝ)^2 := by rw [mul_pow, sq_abs]; linarith
  nlinarith

theorem both_small (hb : 10 ≤ B) {a : ℤ} {d p q s : ℕ} (hpos : 0 < p)
    (hpB : p ≤ B) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a)
    (j : Fin D) (hj : j.val + j.val ≤ s)
    (hs : (B:ℝ)^6 * ((B:ℝ)^s * energy B D a d p) < B) (r : Fin D) :
    |(B:ℝ)^j.val * delta B D a d p 0 r| < 1/4 ∧
    |(B:ℝ)^j.val * delta B D a d q 0 r| < 1/4 := by
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hd : delta B D a d p 0 r ^ 2 ≤ energy B D a d p :=
    single_le_sum (f:=fun i => delta B D a d p 0 i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
  have he : ((B:ℝ)^j.val * delta B D a d p 0 r)^2 ≤ (B:ℝ)^s * energy B D a d p := by
    rw [mul_pow, ← pow_mul, mul_two]
    exact mul_le_mul (pow_le_pow_right₀ h1 hj) hd (sq_nonneg _) (by positivity)
  have hx := base_small hb (lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity)) hs)
  refine ⟨lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) h1) hx, ?_⟩
  have h1p : (1:ℝ) ≤ p := by exact_mod_cast hpos
  refine lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) h1p) ?_
  rw [← Nat.abs_cast (R:=ℝ) p, ← abs_mul, mul_left_comm, proportional hb hpB hqB hp hq,
    mul_left_comm, abs_mul, Nat.abs_cast]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hqB) (abs_nonneg _)) hx

theorem lifted (hb : 10 ≤ B) {a : ℤ} {d p : ℕ}
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (j r : Fin D) (h : |(B:ℝ)^j.val * delta B D a d p 0 r| < 1/4) :
    delta B D a d p j.val r = (B:ℝ)^j.val * delta B D a d p 0 r := by
  have hg := gap_quarter hb (gap_small hb hp j r)
  apply Rel.eq
  · have e (n : ℤ) := scale B (theta B D) n 0 j.val (Nat.zero_le _) r
    simp only [Nat.sub_zero] at e
    unfold delta
    rw [mul_sub]
    exact ((e _).sub (e _)).symm
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith)

end
end E176

-- Conjectures.Erdos176Quadratic
/-!
The second difference of the quadratic observations. Multiplying by
the smaller positive position again keeps the entire calculation
integral modulo one, even when the three positions are unevenly spaced.
-/
namespace E176
open Finset
noncomputable section

variable {B D : ℕ}

theorem identity (x y z u v p q k : ℝ) (h : p*v = q*u)
    (hy : y-x = k*u) (hz : z-x = k*v) :
    p^2*(z^2-x^2) - p*q*(y^2-x^2) = q*(q-p)*k^2*u^2 := by
  rw [show y = x+k*u by linarith, show z = x+k*v by linarith]
  linear_combination (k^2*(p*v + q*u) + 2*p*k*x) * h

def F (B D : ℕ) (a : ℤ) (d j E t : ℕ) :=
  normAt B (theta B D) (pt a d t) j E - normAt B (theta B D) a j E

theorem quadratic (hb : 10 ≤ B) {a : ℤ} {d p q : ℕ} (hpos : 0 < p)
    (hpB : p ≤ B) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a)
    (j : Fin D) (E : ℕ) (hj : j.val ≤ E)
    (hs : (B:ℝ)^6 * ((B:ℝ)^(E+j.val) * energy B D a d p) < B) :
    (p:ℝ)^2 * F B D a d j.val E q - (p:ℝ)*q * F B D a d j.val E p =
      (q:ℝ)*(q-p)*((B:ℝ)^(E+j.val)*energy B D a d p) := by
  unfold F normAt energy
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have ht := both_small hb hpos hpB hqB hp hq j (Nat.add_le_add_right hj j.val) hs r
  have hi := identity (yval B (theta B D) a j.val r)
    (yval B (theta B D) (pt a d p) j.val r)
    (yval B (theta B D) (pt a d q) j.val r) _ _ _ _ _
    (proportional hb hpB hqB hp hq r) (lifted hb hp j r ht.1) (lifted hb hq j r ht.2)
  have he : (B:ℝ)^(E+j.val) = (B:ℝ)^(E-j.val) * ((B:ℝ)^j.val)^2 := by
    rw [← pow_mul, ← pow_add, show E-j.val+j.val*2 = E+j.val by omega]
  rw [he]
  linear_combination (B:ℝ)^(E-j.val) * hi

theorem detect (hb : 10 ≤ B) {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hq : q ≤ B)
    {z : ℝ} (hl : 1 ≤ (B:ℝ)^6*z) (hu : (B:ℝ)^6*z < B) :
    1 ≤ (B:ℝ)^6*((q:ℝ)*(q-p)*z) ∧ |(q:ℝ)*(q-p)*z| < 1/4 := by
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq2 : (q:ℝ) ≤ B := by exact_mod_cast hq
  have hqp : (1:ℝ) ≤ q-p := by
    have : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
    linarith
  have hqp' : (q:ℝ)-p ≤ B := (sub_le_self _ (by positivity)).trans hq2
  have hz : 0 < z := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  have hlo := one_le_mul_of_one_le_of_one_le hq1 hqp
  constructor
  · exact hl.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz.le hlo) (by positivity))
  rw [abs_of_pos (mul_pos (by linarith) hz)]
  have hb3 : (4:ℝ) ≤ (B:ℝ)^3 :=
    (by norm_num : (4:ℝ) ≤ 10^3).trans (pow_le_pow_left₀ (by norm_num) h10 _)
  have hb6 : (B:ℝ)*4*((q:ℝ)*(q-p)) ≤ (B:ℝ)^6 := by
    calc
      _ ≤ (B:ℝ)*((B:ℝ)^3)*(B*B:ℝ) := by
        have : (0:ℝ) ≤ q-p := by linarith
        gcongr
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left (a:=(B:ℝ)) _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hb6 hz.le]

theorem near (hb : 10 ≤ B) {a : ℤ} {d t : ℕ}
    (hp : lab B (theta B D) (pt a d t) = lab B (theta B D) a)
    (j : Fin D) (e : Scale D) (hj : j.val ≤ level e) (k : ℕ) (hk : k ≤ B^2) :
    ∃ x : ℝ, Rel ((k:ℝ)*F B D a d j.val (level e) t) x ∧
      |x| < 1/4 ∧ (B:ℝ)^6 * |x| < 1/4 := by
  let P := normAt B (theta B D) (pt a d t) j.val (level e)
  let R := normAt B (theta B D) a j.val (level e)
  have h := congrFun (congrArg Prod.snd hp) (j,e)
  simp only [lab, hj, ite_true, U, Nat.cast_pow] at h
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hm := cell (x:=Int.fract P) (y:=Int.fract R) (A:=(B:ℝ)^12)
    (by have : (0:ℝ) < B := by linarith
        positivity) h
  exact ⟨_, ((relFrac P).symm.sub (relFrac R).symm).nmul k,
    less hb hm (Nat.cast_nonneg k) (by exact_mod_cast hk)⟩

theorem distinct (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) {a : ℤ} {d p q : ℕ}
    (hpos : 0 < p) (hpq : p < q) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a)
    (hdp : 0 < d) (hstep : 2*(B*d) < (Q B D)^D) : False := by
  have hpB := hpq.le.trans hqB
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d hpB)) hstep
  obtain ⟨s,hs,hl,hu⟩ := energy_at hb hd hdb hp (Nat.mul_pos hpos hdp) h
  obtain ⟨j,e,hj,he⟩ := pair hd hs
  subst s
  obtain ⟨x,hx,hx1,hx2⟩ := near hb hq j e hj (p^2) (Nat.pow_le_pow_left hpB 2)
  obtain ⟨y,hy,hy1,hy2⟩ := near hb hp j e hj (p*q) (by rw [sq]; exact Nat.mul_le_mul hpB hqB)
  have hrel := hx.sub hy
  rw [Nat.cast_pow, Nat.cast_mul, quadratic hb hpos hpB hqB hp hq j _ hj hu] at hrel
  obtain ⟨hlo,hhi⟩ := detect hb hpos hpq hqB hl hu
  have hsmall := abs_sub x y
  have heq := hrel.eq (lt_of_le_of_lt (abs_sub _ _) (by linarith))
  rw [heq, mul_sub] at hlo
  have hnon : 0 ≤ (B:ℝ)^6 := by positivity
  linarith [mul_le_mul_of_nonneg_left (le_abs_self x) hnon,
    mul_le_mul_of_nonneg_left (neg_le_abs y) hnon]

end
end E176

-- Conjectures.Erdos176Moments
/-!
Sign a finite family of words by independent fair signs, one per
letter. This is a sum over finite functions, with no probability space
or measurability hypotheses.
-/
namespace E176
noncomputable section
open Finset Real
open scoped Classical

variable {α : Type} {B : ℕ}

def Sparse (w : Fin B → α) : Prop :=
  ∀ i j k, i < j → j < k → w j = w i → w k = w i → False

def sign (b : Bool) : ℝ := if b then 1 else -1

def disc (w : Fin B → α) (σ : α → Bool) : ℝ := ∑ i, sign (σ (w i))

theorem two {w : Fin B → α} (h : Sparse w) (x : α) :
    (univ.filter fun i => w i = x).card ≤ 2 := by
  let S := univ.filter fun i => w i = x
  by_cases hS : S.Nonempty
  · have sub : S ⊆ {S.min' hS, S.max' hS} := by
      intro j hj
      by_contra hh
      simp only [mem_insert, mem_singleton, not_or] at hh
      exact h _ _ _ (lt_of_le_of_ne (S.min'_le j hj) (Ne.symm hh.1))
        (lt_of_le_of_ne (S.le_max' j hj) hh.2)
        ((mem_filter.mp hj).2.trans (mem_filter.mp (S.min'_mem hS)).2.symm)
        ((mem_filter.mp (S.max'_mem hS)).2.trans (mem_filter.mp (S.min'_mem hS)).2.symm)
    exact (card_le_card sub).trans card_le_two
  change S.card ≤ 2
  simp [not_nonempty_iff_eq_empty.mp hS]

theorem moment [Fintype α] {w : Fin B → α} (h : Sparse w) (t : ℝ) :
    (∑ σ : α → Bool, exp (t * disc w σ)) ≤
      (2:ℝ)^(Fintype.card α) * exp (t^2 * B) := by
  let m := fun x => ((univ.filter fun i => w i = x).card : ℝ)
  have ht : (∑ x, m x) = B := by
    simpa [m] using sum_fiberwise univ w (fun _ => (1:ℝ))
  have hf (σ : α → Bool) : (∑ x, m x * sign (σ x)) = disc w σ := by
    simpa [m, disc] using sum_fiberwise_of_maps_to' (s:=univ) (t:=univ)
      (g:=w) (fun _ _ => mem_univ _) (fun x => sign (σ x))
  have hs : (∑ x, (t*m x)^2/2) ≤ t^2*B := by
    rw [← ht, mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    have hu : m x ≤ 2 := by unfold m; exact_mod_cast two h x
    have hm : 0 ≤ m x := Nat.cast_nonneg _
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show m x^2 ≤ 2*m x by nlinarith) (sq_nonneg t)]
  let f := fun x b => exp (t * (m x * sign b))
  calc
    _ = ∑ σ : α → Bool, ∏ x, f x (σ x) := by
      refine sum_congr rfl (fun σ _ => ?_)
      rw [← hf σ, mul_sum, exp_sum]
    _ = ∏ x, ∑ b, f x b := (Fintype.prod_sum f).symm
    _ ≤ ∏ x, 2 * exp ((t*m x)^2/2) := by
      refine Finset.prod_le_prod (fun x _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun x _ => ?_)
      rw [Fintype.sum_bool]
      simp only [f, sign, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_neg]
      have hc := cosh_le_exp_half_sq (t*m x)
      rw [cosh_eq] at hc
      linarith
    _ = 2^(Fintype.card α) * exp (∑ x, (t*m x)^2/2) := by
      rw [prod_mul_distrib, prod_const, card_univ, exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) (by positivity)

private theorem signed [Fintype α] (W : Finset (Fin B → α)) (h : ∀ w ∈ W, Sparse w)
    {ε : ℝ} (he : 0 < ε) (hw : 2*(W.card:ℝ) < exp (ε^2*B/4)) :
    ∃ σ : α → Bool, ∀ w ∈ W, |disc w σ| < ε*B := by
  let t := ε/2
  let E := exp (t^2 * B)
  let N := (2:ℝ)^(Fintype.card α)
  let f := fun (σ : α → Bool) (w : Fin B → α) => exp (t*disc w σ) + exp ((-t)*disc w σ)
  have hb (w) (hW : w ∈ W) : (∑ σ, f σ w) ≤ N*E + N*E := by
    unfold f
    rw [sum_add_distrib]
    apply add_le_add (moment (h w hW) t)
    simpa only [neg_sq] using moment (h w hW) (-t)
  have hE : 2*(W.card:ℝ) < E := by unfold E t; rw [show (ε/2)^2*B = ε^2*B/4 by ring]; exact hw
  have hs : (∑ σ : α → Bool, ∑ w ∈ W, f σ w) < ∑ _ : α → Bool, exp (t * (ε*B)) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ W, (N*E + N*E) := sum_le_sum hb
      _ = 2 * W.card * (N*E) := by rw [sum_const, nsmul_eq_mul]; ring
      _ < E * (N*E) := mul_lt_mul_of_pos_right hE (by unfold N E; positivity)
      _ = N * exp (t*(ε*B)) := by
        rw [mul_left_comm, show t*(ε*B) = t^2*B + t^2*B by unfold t; ring, exp_add]
      _ = _ := by simp [N]
  obtain ⟨σ,_,hσ⟩ := exists_lt_of_sum_lt hs
  refine ⟨σ, fun w hw => ?_⟩
  have hl := lt_of_le_of_lt (single_le_sum (f:=f σ)
    (fun _ _ => add_nonneg (exp_pos _).le (exp_pos _).le) hw) hσ
  unfold f at hl
  have ht : 0 < t := half_pos he
  rw [abs_lt]
  constructor
  · have hh := exp_lt_exp.mp (lt_of_le_of_lt (le_add_of_nonneg_left (exp_pos _).le) hl)
    exact lt_of_mul_lt_mul_left (a:=t) (by linarith) ht.le
  exact lt_of_mul_lt_mul_left
    (exp_lt_exp.mp (lt_of_le_of_lt (le_add_of_nonneg_right (exp_pos _).le) hl)) ht.le

theorem signing (W : Finset (Fin B → α)) (h : ∀ w ∈ W, Sparse w)
    {ε : ℝ} (he : 0 < ε) (hw : 2*(W.card:ℝ) < exp (ε^2*B/4)) :
    ∃ σ : α → Bool, ∀ w ∈ W, |disc w σ| < ε*B := by
  let T := W.biUnion fun w => univ.image w
  have ht (w : W) (i : Fin B) : w.val i ∈ T :=
    mem_biUnion.mpr ⟨_, w.property, mem_image_of_mem _ (mem_univ _)⟩
  let g := fun w : W => fun i : Fin B => (⟨w.val i, ht w i⟩ : T)
  let M := univ.image g
  have hn : M.card ≤ W.card := card_image_le.trans (by simp)
  have hm : ∀ w ∈ M, Sparse w := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact fun i j k hij hjk hj hk => h v.val v.property i j k hij hjk
      (congrArg Subtype.val hj) (congrArg Subtype.val hk)
  obtain ⟨τ,hτ⟩ := signed M hm he (lt_of_le_of_lt (by gcongr) hw)
  let σ := fun x => if hx : x ∈ T then τ ⟨x,hx⟩ else false
  refine ⟨σ, fun w hw => ?_⟩
  let v : W := ⟨w,hw⟩
  have heq : disc w σ = disc (g v) τ := by
    refine sum_congr rfl fun i _ => ?_
    have hwi : w i ∈ T := ht v i
    simp only [σ, dif_pos hwi]
    rfl
  rw [heq]
  exact hτ _ (mem_image_of_mem g (mem_univ v))

end
end E176

-- Conjectures.Erdos176Threshold
/-!
Explicit estimates for the dimension and step threshold.
We take γ = ε / 100 and c = γ³ / 128.
-/
namespace E176
open Real Filter
open scoped Topology
noncomputable section

def R (B : ℕ) := Real.sqrt ((B:ℝ) / log (B:ℝ))

theorem R_atTop : Tendsto R atTop atTop := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine tendsto_atTop.2 (fun t => ?_)
  by_cases ht : t ≤ 0
  · exact Eventually.of_forall fun n => ht.trans (Real.sqrt_nonneg _)
  have ht' := not_le.mp ht
  filter_upwards [h.eventually_lt_const (show 0 < 1/t^2 by positivity),
    eventually_ge_atTop 2] with n hn h2
  have h1 : (1:ℝ) < n := by exact_mod_cast h2
  have hl := log_pos h1
  have hh := (div_lt_div_iff₀ (by linarith : (0:ℝ) < n) (sq_pos_of_pos ht')).mp hn
  exact (Real.le_sqrt ht'.le (by positivity)).mpr
    ((le_div_iff₀ hl).mpr (by linarith))

variable {B D : ℕ} {γ : ℝ}

theorem R_sq (hb : 10 ≤ B) : R B ^ 2 * log B = B := by
  have h1 : (1:ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hl := log_pos h1
  rw [R, sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']

private theorem room (hb : 10 ≤ B) (hd : 10 ≤ D) (hg : 0 < γ)
    (hu : (D:ℝ) ≤ γ * R B) :
    2*((B:ℝ)^(484*D^2)) < exp ((100*γ)^2*B/4) := by
  have hb' : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hd' : (10:ℝ) ≤ D := by exact_mod_cast hd
  have hl := log_pos (show (1:ℝ) < B by linarith)
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ B)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) hl.le
  have h3 : (D:ℝ)^2 * log B ≤ γ^2 * B := by
    rw [mul_pow, mul_assoc, R_sq hb] at h2
    exact h2
  have h4 : 1 ≤ (D:ℝ)^2 := one_le_pow₀ (by linarith)
  have h5 : 0 < γ^2 * B := by have : 0 < B := by omega
                              positivity
  apply (log_lt_iff_lt_exp (by have : 0 < B := by omega
                               positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h4 hl.le]

private theorem steps (hb : 10 ≤ B) (hd : 10 ≤ D) (hg : 0 < γ)
    (hl : γ * R B ≤ 2*D) (d : ℕ) (hd0 : 0 < d)
    (h : (d:ℝ) ≤ exp ((γ^3/128)*B * R B)) :
    2*(B*d) < (Q B D)^D := by
  have hb' : (10:ℝ) ≤ B := by exact_mod_cast hb
  have hd' : (10:ℝ) ≤ D := by exact_mod_cast hd
  have hd3 : (1000:ℝ) ≤ (D:ℝ)^3 :=
    (by norm_num : (1000:ℝ) ≤ 10^3).trans (pow_le_pow_left₀ (by norm_num) hd' _)
  have hp := log_pos (show (1:ℝ) < B by linarith)
  have h1 := log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ B)
  have h2 : γ^3 * B * R B ≤ 8 * (D:ℝ)^3 * log B := by
    have hr : 0 ≤ R B := Real.sqrt_nonneg _
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 3) hp.le
    calc
      _ = (γ * R B)^3 * log B := by
        have H := R_sq hb
        linear_combination -γ^3 * R B * H
      _ ≤ (2*(D:ℝ))^3 * log B := he
      _ = _ := by ring
  have hsq : 100 ≤ D^2 := (by decide : 100 ≤ 10^2).trans (Nat.pow_le_pow_left hd 2)
  have hu : (D:ℝ)^2 ≤ 8*((D^2 / 4:ℕ):ℝ) := by
    exact_mod_cast (show D^2 ≤ 8*(D^2/4) by omega)
  have hd1 := (log_le_iff_le_exp (by positivity : (0:ℝ) < d)).mpr h
  have hbp : 0 < B := by omega
  suffices HH : 2*((B:ℝ)*d) < ((B:ℝ)^(D^2/4))^D by
    unfold Q
    exact_mod_cast HH
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg D) hp.le),
    mul_le_mul_of_nonneg_right hd3 hp.le]

theorem thresholds {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop,
      ∃ D : ℕ, 10 ≤ B ∧ 10 ≤ D ∧ D ≤ B ∧
      2*((B:ℝ)^(484*D^2)) < exp (ε^2*B/4) ∧
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ exp (c*B*R B) → 2*(B*d) < (Q B D)^D := by
  let γ := ε / 100
  have hg : 0 < γ := by unfold γ; positivity
  refine ⟨γ^3/128, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 10, R_atTop.eventually (eventually_ge_atTop (20/γ)),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with B hb hr hlog
  change (1:ℝ) ≤ log B at hlog
  have h20 : 20 ≤ γ*R B := by rw [mul_comm]; exact (div_le_iff₀ hg).mp hr
  let D := ⌊γ * R B⌋₊
  have hd : 10 ≤ D := Nat.le_floor (by norm_num; linarith)
  have hu : (D:ℝ) ≤ γ * R B := Nat.floor_le (by linarith)
  have hl : γ*R B ≤ 2*D := by
    have hlt : γ*R B < (D:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hr0 : 0 ≤ R B := Real.sqrt_nonneg _
  have hR : R B ≤ B := by
    have h := mul_le_mul_of_nonneg_left hlog (sq_nonneg (R B))
    rw [R_sq hb] at h
    have hh : (10:ℝ) ≤ B := by exact_mod_cast hb
    nlinarith
  have hdb : (D:ℝ) ≤ B := hu.trans ((mul_le_of_le_one_left hr0
    (show γ ≤ 1 by unfold γ; linarith)).trans hR)
  refine ⟨D, hb, hd, by exact_mod_cast hdb, ?_, steps hb hd hg hl⟩
  have hh := room hb hd hg hu
  rw [show 100*γ = ε by unfold γ; ring] at hh
  exact hh

end
end E176

-- Conjectures.Erdos176Proportional
/-!
Erdős 176, proportional thresholds. For every sufficiently large length,
one signing controls all integer starts and all steps up to the indicated
superexponential bound. The signing here can depend on the length.
-/
namespace E176
open Finset Filter Real
open scoped Classical
noncomputable section

theorem rebase (a : ℤ) (d i j : ℕ) (h : i ≤ j) :
    pt (pt a d i) d (j-i) = pt a d j := by
  unfold pt
  rw [Int.ofNat_sub h]
  ring

private theorem sparse_word {B D : ℕ} (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B)
    (a : ℤ) (d : ℕ) (hdp : 0 < d) (hstep : 2*(B*d) < (Q B D)^D) :
    Sparse (word B (theta B D) a d) := by
  intro i j k hij hjk hj hk
  change i.val < j.val at hij
  change j.val < k.val at hjk
  apply distinct hb hd hdb (a:=pt a d i.val) (d:=d) (p:=j.val-i.val) (q:=k.val-i.val)
    (by omega) (by omega) (by omega) _ _ hdp hstep
  · rw [rebase a d _ _ hij.le]
    exact hj
  rw [rebase a d _ _ (hij.trans hjk).le]
  exact hk

/-- Discrepancy on the whole integer line, simultaneously in the
starting point and the step, at each sufficiently large length. -/
theorem fixed_length (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ∃ X : ℤ → ℝ, (∀ n, X n = 1 ∨ X n = -1) ∧
      ∀ (a : ℤ) (d : ℕ), 0 < d →
        (d:ℝ) ≤ exp (c*k*Real.sqrt ((k:ℝ)/log k)) →
        |∑ i : Fin k, X (a + (i.val:ℤ)*d)| < ε*k := by
  obtain ⟨c,hc,h⟩ := thresholds he he1
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with B hB
  obtain ⟨D,hb,hd,hdb,hsize,hstep⟩ := hB
  have hd0 : 0 < D := by omega
  obtain ⟨W,hw,hm⟩ := words hb hd0 hdb (theta B D)
  let M := W.filter Sparse
  have hn : (M.card:ℝ) ≤ (B:ℝ)^(484*D^2) := by
    exact_mod_cast (show M.card ≤ B^(484*D^2) from (card_filter_le W Sparse).trans hw)
  obtain ⟨σ,hσ⟩ := signing M (fun _ h => (mem_filter.mp h).2) he
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (by norm_num)) hsize)
  refine ⟨fun n => E176.sign (σ (lab B (theta B D) n)), fun n => ?_, fun a d hd hbound => ?_⟩
  · have H (b : Bool) : E176.sign b = 1 ∨ E176.sign b = -1 := by cases b <;> simp [E176.sign]
    exact H _
  exact hσ _ (mem_filter.mpr ⟨hm a d, sparse_word hb hd0 hdb a d hd (hstep d hd hbound)⟩)

/-- Forcing at length N with step positive and both endpoints in [1,N].
Only the values of the signing on that interval are inspected. -/
def Forces (k N : ℕ) (ε : ℝ) : Prop :=
  ∀ X : ℤ → ℝ, (∀ n, X n = 1 ∨ X n = -1) →
    ∃ (a d : ℕ), 0 < a ∧ 0 < d ∧ a + (k-1)*d ≤ N ∧
      ε*k ≤ |∑ i : Fin k, X ((a:ℤ) + (i.val:ℤ)*d)|

/-- Every forcing length eventually exceeds every fixed exponential. -/
theorem superexponential (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Forces k N ε → C^k < (N:ℝ) := by
  obtain ⟨c,hc,h⟩ := fixed_length ε he he1
  filter_upwards [h, R_atTop.eventually (eventually_ge_atTop (log C / c)),
    eventually_ge_atTop 2] with k hk hR hk2
  intro N hN
  obtain ⟨X,hX,havoid⟩ := hk
  obtain ⟨a,d,_,hd,hend,hlarge⟩ := hN X hX
  have hdn : d ≤ N := by
    have hmul := Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
    omega
  by_contra! hn
  have hbound : (d:ℝ) ≤ exp (c*k*R k) := by
    have hstep : log C ≤ R k * c := (div_le_iff₀ hc).mp hR
    refine le_trans (by exact_mod_cast hdn : (d:ℝ) ≤ N) (hn.trans ?_)
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    linarith [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg k)]
  exact (havoid a d hd hbound).not_ge hlarge

end
end E176

open Filter

/-- 将整数轴上的实值符号限制到自然数上，并把区间求和换成 Fin 求和。 -/
private theorem force_of_nat_signs (k N : ℕ) (ε : ℝ)
    (h : ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
        ε * k ≤ |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)|) :
    E176.Forces k N ε := by
  classical
  intro X hX
  let f : ℕ → ℤ := fun n => if X (n : ℤ) = 1 then 1 else -1
  have hf (n : ℕ) : f n = 1 ∨ f n = -1 := by
    unfold f
    split <;> simp
  have hcast (n : ℕ) : (f n : ℝ) = X (n : ℤ) := by
    rcases hX (n : ℤ) with hn | hn <;> norm_num [f, hn]
  obtain ⟨a, d, ha, hd, he, hs⟩ := h f hf
  refine ⟨a, d, ha, hd, he, ?_⟩
  rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range] at hs
  simpa only [hcast, Nat.cast_add, Nat.cast_mul] using hs

/-- 取阈值 k/2。若存在指数上界，取更大的整数底数 M，
则 M^k 同时满足强制条件和严格下界 M^k < M^k，矛盾。 -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_176.main) := by
  intro h
  obtain ⟨C, hC, hforce⟩ := h (1/2) (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hpos : 0 < (M : ℝ) := by linarith
  obtain ⟨k, hk, hk1⟩ := ((E176.superexponential (1/2) (by norm_num)
    (by norm_num) M hpos).and (eventually_ge_atTop 1)).exists
  have hb : C ^ k ≤ ((M ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by linarith) hM.le k
  have hlt := hk (M ^ k) (force_of_nat_signs k (M ^ k) _ (hforce k hk1 (M ^ k) hb))
  rw [Nat.cast_pow] at hlt
  exact (lt_irrefl _) hlt
