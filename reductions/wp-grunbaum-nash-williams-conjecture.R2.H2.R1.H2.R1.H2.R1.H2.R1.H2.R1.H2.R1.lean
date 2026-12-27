import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

-- === MOD 193: GNW.TorusFiveShortSimple ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
theorem fs_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hΔp : Lattice.Primitive (XA - XB))
    (hΔ : det (XA - XB) Y = 1) (hle : det XA Y ≤ det XA (XA - XB)) {c₁ c₂ : ℤ}
    (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁)
    (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁) (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) :
    False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eΔ : det (XA - XB) Y = det (XA - XB) Z₁ + det (XA - XB) Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have d1 : 0 ≤ det (XA - XB) Z₁ := by rw [tdet_sub_left]; linarith
  have d2 : 0 ≤ det (XA - XB) Z₂ := by rw [tdet_sub_left]; linarith
  have key : ∀ Z : ℤ × ℤ, det (XA - XB) Z = 0 → 1 ≤ det XA Z → det XA Y ≤ det XA Z := by
    intro Z hZ0 h1
    obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hΔp (V := Z) (by
      simp only [Lattice.det]
      simp only [det] at hZ0
      linarith)
    have e : det XA (t • (XA - XB)) = t * det XA (XA - XB) := by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e] at h1 ⊢
    have hpos : 0 < det XA (XA - XB) := by linarith
    have ht : 1 ≤ t := by
      by_contra h
      push_neg at h
      nlinarith
    nlinarith
  rcases (show det (XA - XB) Z₁ = 0 ∨ det (XA - XB) Z₂ = 0 by omega) with h | h
  · have := key Z₁ h (by linarith)
    linarith
  · have := key Z₂ h (by linarith)
    linarith
theorem fs_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB)) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine fs_lattice hΔp hΔ hle (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega
theorem fs_isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hΔp : Lattice.Primitive (XA - XB)) (hΔ : det (XA - XB) Y = 1)
    (hle : det XA Y ≤ det XA (XA - XB))
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple := by
  have hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m := by
    intro m S' hS'
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := fs_split τ hY hwdA hwdB hΔp hΔ hle hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
end GNW.CMap.TorusCoords
end

-- === MOD 194: GNW.TorusFiveShortBarrier ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
public structure FsBarrier (St : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (Λ : St.FsLift S)
    (T : ℤ × ℤ) where
  u : ℤ
  v : ℤ
  hvu : v < u
  hlen : u - v < det (τ.cls St.A) (St.Y - T)
  w : ℤ → D
  wz : ℤ → ℤ × ℤ
  cl : ℤ → D
  ch : ℤ → D
  w_mem : ∀ r, v < r → r ≤ u → w r ∈ St.A
  w_row : ∀ r, v < r → r ≤ u → St.lev (w r) (wz r) = r
  cl_vert : ∀ r, v < r → r ≤ u → M.vert (cl r) = M.vert (w r)
  ch_vert : ∀ r, v < r → r ≤ u → M.vert (ch r) = M.vert (w r)
  ne : ∀ r, v < r → r ≤ u → cl r ≠ ch r
  link : ∀ r, v < r → r < u → FsHs M St.G (ch r) (wz r) (cl (r + 1)) (wz (r + 1))
  top : FsHs M St.G (ch u) (wz u) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
  bot : FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T)))
    (Λ.pos (v - det (τ.cls St.A) T) + T) (cl (v + 1)) (wz (v + 1))
namespace FsBarrier
variable {St : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} {Λ : St.FsLift S} {T : ℤ × ℤ}
  (Br : St.FsBarrier S Λ T)
public noncomputable def bo (r : ℤ) : D := if r ≤ Br.u then Br.w r else Λ.o r
public noncomputable def bz (r : ℤ) : ℤ × ℤ := if r ≤ Br.u then Br.wz r else Λ.pos r
public noncomputable def bci (r : ℤ) : D := if r ≤ Br.u then Br.cl r else S.inC (Λ.idx r)
public noncomputable def bco (r : ℤ) : D := if r ≤ Br.u then Br.ch r else S.outC (Λ.idx r)
lemma fs_ext_decomp {β : ℤ} (hβ : 0 < β) (r₀ r : ℤ) :
    r = (r₀ + (r - r₀) % β) + ((r - r₀) / β) * β ∧ r₀ ≤ r₀ + (r - r₀) % β ∧
      r₀ + (r - r₀) % β < r₀ + β := by
  have h1 := Int.emod_add_mul_ediv (r - r₀) β
  have h2 := Int.emod_nonneg (r - r₀) hβ.ne'
  have h3 := Int.emod_lt_of_pos (r - r₀) hβ
  refine ⟨?_, by omega, by omega⟩
  linarith [mul_comm β ((r - r₀) / β)]
variable (hτ : τ.IsGood) (hcS : τ.curveCls S = St.Y)
  (hnS : ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y)
  {B : Finset D} (hB : M.IsFamily B) (hAB : τ.cls St.A - τ.cls B = St.Y)
  (hT : det T St.Y = 1) (hσ : 0 ≤ det (τ.cls St.A) T)
include hτ hcS hnS hB hAB hT hσ
theorem exists_curve :
    ∃ m, ∃ S₂ : M.VFCurve m, ∃ Λ₂ : St.FsLift S₂, S₂.IsSimple ∧ St.FsTransverse S₂ ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) → Λ₂.sep r = Λ.sep r) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        Λ₂.sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) T)) T) ∧
      (∀ r, Br.u < r → r ≤ Br.v + det (τ.cls St.A) (St.Y - T) →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx r) ∧ S₂.outC (Λ₂.idx r) = S.outC (Λ.idx r)) ∧
      (∀ r, Br.u - det (τ.cls St.A) (St.Y - T) < r → r ≤ Br.v →
        S₂.inC (Λ₂.idx r) = S.inC (Λ.idx (r - det (τ.cls St.A) T)) ∧
        S₂.outC (Λ₂.idx r) = S.outC (Λ.idx (r - det (τ.cls St.A) T))) := by
  set β := det (τ.cls St.A) (St.Y - T) with hβdef
  set σ := det (τ.cls St.A) T with hσdef
  set N := det (τ.cls St.A) St.Y with hNdef
  have hβN : β = N - σ := by rw [hβdef, det_sub_right]
  have hβpos : 0 < β := by have := Br.hvu; have := Br.hlen; omega
  set r₀ := Br.v + 1 with hr₀
  set Yc := St.Y - T with hYc
  have base : ∀ r, r₀ ≤ r → r < r₀ + β →
      Br.bo r ∈ St.A ∧ St.lev (Br.bo r) (Br.bz r) = r ∧
      M.vert (Br.bci r) = M.vert (Br.bo r) ∧ M.vert (Br.bco r) = M.vert (Br.bo r) ∧
      Br.bci r ≠ Br.bco r := by
    intro r h1 h2
    by_cases hu : r ≤ Br.u
    · simp only [bo, bz, bci, bco, if_pos hu]
      have hv : Br.v < r := by omega
      exact ⟨Br.w_mem r hv hu, Br.w_row r hv hu, Br.cl_vert r hv hu, Br.ch_vert r hv hu,
        Br.ne r hv hu⟩
    · simp only [bo, bz, bci, bco, if_neg hu]
      exact ⟨Λ.o_mem r, Λ.row r, (Λ.o_vert r).symm, (S.fsVert_outC _).trans (Λ.o_vert r).symm,
        S.ne _⟩
  let o := fsExt β r₀ Br.bo
  let z := fsExtZ β r₀ Yc Br.bz
  let ci := fsExt β r₀ Br.bci
  let co := fsExt β r₀ Br.bco
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = β := ⟨(β - 1).toNat, by omega⟩
  have hgen : ∀ r, ∃ r', r₀ ≤ r' ∧ r' < r₀ + β ∧ ∃ q : ℤ, r = r' + q * β ∧
      o r = Br.bo r' ∧ z r = Br.bz r' + q • Yc ∧ ci r = Br.bci r' ∧ co r = Br.bco r' := by
    intro r
    obtain ⟨h1, h2, h3⟩ := fs_ext_decomp hβpos r₀ r
    exact ⟨_, h2, h3, _, h1, rfl, rfl, rfl, rfl⟩
  have hlevYc : ∀ (d : D) (x : ℤ × ℤ) (q : ℤ), St.lev d (x + q • Yc) = St.lev d x + q * β := by
    intro d x q
    rw [St.lev_shift]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hβdef, hYc]
    ring
  have hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc := fun r => by
    rw [hm]; exact fsExtZ_per hβpos r₀ Yc _ r
  have hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r := fun r => by rw [hm]; exact fsExt_per r₀ _ r
  have hmem : ∀ r, o r ∈ St.A := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -⟩ := hgen r
    rw [ho]; exact (base r' h1 h2).1
  have hrow : ∀ r, St.lev (o r) (z r) = r := fun r => by
    obtain ⟨r', h1, h2, q, hr, ho, hz, -⟩ := hgen r
    rw [ho, hz, hlevYc, (base r' h1 h2).2.1, hr]
  have hvi : ∀ r, M.vert (ci r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, hi, -⟩ := hgen r
    rw [ho, hi]; exact (base r' h1 h2).2.2.1
  have hvo : ∀ r, M.vert (co r) = M.vert (o r) := fun r => by
    obtain ⟨r', h1, h2, q, -, ho, -, -, hc⟩ := hgen r
    rw [ho, hc]; exact (base r' h1 h2).2.2.2.1
  have hne : ∀ r, ci r ≠ co r := fun r => by
    obtain ⟨r', h1, h2, q, -, -, -, hi, hc⟩ := hgen r
    rw [hi, hc]; exact (base r' h1 h2).2.2.2.2
  have hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β →
      FsHs M St.G (Br.bco r) (Br.bz r) (Br.bci (r + 1)) (Br.bz (r + 1)) := by
    intro r h1 h2
    by_cases hu : r + 1 ≤ Br.u
    · have hu' : r ≤ Br.u := by omega
      simp only [bco, bz, bci, if_pos hu, if_pos hu']
      exact Br.link r (by omega) (by omega)
    · by_cases hu' : r ≤ Br.u
      · have hru : r = Br.u := by omega
        simp only [bco, bz, bci, if_neg hu, if_pos hu']
        rw [hru]
        exact Br.top
      · simp only [bco, bz, bci, if_neg hu, if_neg hu']
        exact Λ.hs r
  have hwrap : FsHs M St.G (Br.bco (r₀ + β - 1)) (Br.bz (r₀ + β - 1)) (Br.bci r₀)
      (Br.bz r₀ + Yc) := by
    have hu1 : ¬ (r₀ + β - 1 ≤ Br.u) := by have := Br.hlen; omega
    have hu2 : r₀ ≤ Br.u := by have := Br.hvu; omega
    simp only [bco, bz, bci, if_neg hu1, if_pos hu2]
    have e1 : r₀ + β - 1 = (Br.v - σ) + ((n : ℤ) + 1) := by push_cast at hnS; omega
    rw [e1, Λ.idx_period, Λ.pos_period, hcS]
    have := Br.bot.shift Yc
    rw [hYc, add_assoc, add_sub_cancel] at this
    exact this
  have hhs : ∀ r, FsHs M St.G (co r) (z r) (ci (r + 1)) (z (r + 1)) :=
    fsExt_hs hβpos r₀ Yc St.G Br.bz Br.bci Br.bco hbase hwrap
  obtain ⟨S₂, Λ₂, hcls, hΛo, hΛpos, hcorn⟩ := fs_curve_of_rows St m Yc r₀ o z ci co hpo hpz hpi hpc
    hmem hrow hvi hvo hne hhs
  have hn₂ : (((m + 1 : ℕ)) : ℤ) = det (τ.cls St.A) (τ.curveCls S₂) := by
    rw [hcls]; push_cast; rw [hm]
  refine ⟨m, S₂, Λ₂, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hTY : det T Yc = 1 := by rw [hYc, det_sub_right, det_self, sub_zero]; exact hT
    have hΔ : det (τ.cls St.A - τ.cls B) Yc = 1 := by
      rw [hAB, hYc, det_sub_right, det_self, zero_sub]
      have : det St.Y T = -det T St.Y := by simp only [det]; ring
      rw [this, hT]; ring
    refine fs_isSimple_of_card τ (fs_primitive hTY)
      (fun k S' => det_cls_curveCls_le hτ St.hA S') (fun k S' => det_cls_curveCls_le hτ hB S')
      (by rw [hAB]; exact fs_primitive hT) hΔ ?_ S₂ hcls ?_
    · rw [hAB]; show β ≤ N; omega
    · rw [← hcls]; exact hn₂
  · have h := tight_local hτ St.hA S₂ hn₂ i
    exact ⟨h.2.1, h.2.2⟩
  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o r, Λ.pos r)
    rw [hΛo, hΛpos]
    show (fsExt β r₀ Br.bo r, fsExtZ β r₀ Yc Br.bz r) = _
    rw [fsExt_base _ hr1 hr2, fsExtZ_base _ _ hr1 hr2]
    simp only [bo, bz, if_neg hu]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have eo : o r = Λ.o (r + β) := by
      have := hpo r
      rw [hm] at this
      rw [← this]
      show fsExt β r₀ Br.bo (r + β) = _
      rw [fsExt_base _ hr1 hr2]
      simp only [bo, if_neg hu]
    have ez : z r = Λ.pos (r + β) - Yc := by
      have := hpz r
      rw [hm] at this
      rw [eq_sub_iff_add_eq, ← this]
      show fsExtZ β r₀ Yc Br.bz (r + β) = _
      rw [fsExtZ_base _ _ hr1 hr2]
      simp only [bz, if_neg hu]
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    apply Subtype.ext
    show (Λ₂.o r, Λ₂.pos r) = (Λ.o (r - σ), Λ.pos (r - σ) + T)
    rw [hΛo, hΛpos, eo, ez, e1, Λ.o_period, Λ.pos_period, hcS, hYc]
    congr 1
    abel
  · intro r h1 h2
    have hr1 : r₀ ≤ r := by have := Br.hvu; omega
    have hr2 : r < r₀ + β := by omega
    have hu : ¬ r ≤ Br.u := by omega
    rw [(hcorn r).1, (hcorn r).2]
    show fsExt β r₀ Br.bci r = _ ∧ fsExt β r₀ Br.bco r = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu, and_self]
  · intro r h1 h2
    have := Br.hvu
    have hr1 : r₀ ≤ r + β := by omega
    have hr2 : r + β < r₀ + β := by omega
    have hu : ¬ r + β ≤ Br.u := by omega
    have e1 : r + β = (r - σ) + ((n : ℤ) + 1) := by
      push_cast at hnS; omega
    have ei : ci r = ci (r + β) := by have := hpi r; rw [hm] at this; exact this.symm
    have eo : co r = co (r + β) := by have := hpc r; rw [hm] at this; exact this.symm
    rw [(hcorn r).1, (hcorn r).2, ei, eo]
    show fsExt β r₀ Br.bci (r + β) = _ ∧ fsExt β r₀ Br.bco (r + β) = _
    rw [fsExt_base _ hr1 hr2, fsExt_base _ hr1 hr2]
    simp only [bci, bco, if_neg hu]
    rw [e1, Λ.idx_period]
    exact ⟨rfl, rfl⟩
theorem reach_shift
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    {g h : St.Gap} (hg : Λ.Right g)
    (hg1 : Br.u < St.gRow g) (hg2 : St.gRow g ≤ Br.v + det (τ.cls St.A) (St.Y - T))
    (hgh : Relation.ReflTransGen St.gArc g h)
    (hh1 : Br.u - det (τ.cls St.A) (St.Y - T) < St.gRow h) (hh2 : St.gRow h ≤ Br.v) :
    Λ.Right (St.gAdd h (-T)) := by
  obtain ⟨m, S₂, Λ₂, hS₂, htr₂, hsame, hshift, -, -⟩ :=
    Br.exists_curve hτ hcS hnS hB hAB hT hσ
  have hg₂ : Λ₂.Right g := by
    obtain ⟨k, hk⟩ := hg
    exact ⟨k, by rw [hsame _ hg1 hg2]; exact hk⟩
  have key : ∀ x, Relation.ReflTransGen St.gArc g x → Λ₂.Right x := by
    intro x hx
    induction hx with
    | refl => exact hg₂
    | tail _ hbc ih => exact Λ₂.right_closed hS₂ htr₂ (hcross m S₂) ih hbc
  obtain ⟨k, hk⟩ := key h hgh
  rw [hshift _ hh1 hh2] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd h (-T)) = St.gRow h - det (τ.cls St.A) T := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  have e : ∀ (x : St.Gap) (w : ℤ × ℤ) (j : ℕ),
      ((St.gNext ^ j) (St.gAdd x w)).1 = (((St.gNext ^ j) x).1.1, ((St.gNext ^ j) x).1.2 + w) := by
    intro x w j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [St.fsNext_pow_succ_val, St.fsNext_pow_succ_val, ih]
      refine Prod.ext rfl ?_
      show ((St.gNext ^ j) x).1.2 + w + τ.ω ((St.gNext ^ j) x).1.1 =
        ((St.gNext ^ j) x).1.2 + τ.ω ((St.gNext ^ j) x).1.1 + w
      abel
  apply Subtype.ext
  simp only [St.gAdd_val, e, add_neg_cancel_right, Prod.mk.eta]
end FsBarrier
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 195: GNW.TorusFiveShortWalk ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma fs_cover_phi_zpow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    ∀ (i : ℤ) (d : D) (z : ℤ × ℤ),
      (τ.cover.φ ^ i) (d, z) = ((M.φ ^ i) d, z + (G ((M.φ ^ i) d) - G d)) := by
  intro i
  induction i using Int.induction_on with
  | zero => intro d z; simp
  | succ i ih =>
    intro d z
    rw [zpow_add_one, Perm.mul_apply, cover_φ_apply, ih, zpow_add_one, Perm.mul_apply, hG]
    refine Prod.ext rfl ?_
    simp only
    abel
  | pred i ih =>
    intro d z
    have hinv : (τ.cover.φ)⁻¹ (d, z) = (M.φ⁻¹ d, z - τ.ω (M.φ⁻¹ d)) := by
      rw [Perm.inv_eq_iff_eq, cover_φ_apply]
      refine Prod.ext ?_ ?_
      · exact (Equiv.apply_symm_apply M.φ d).symm
      · show z = z - τ.ω (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d); abel
    rw [zpow_sub_one, Perm.mul_apply, hinv, ih, zpow_sub_one, Perm.mul_apply]
    have hG' : G d = G (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d) := by
      have h0 := hG (M.φ⁻¹ d)
      rwa [show M.φ (M.φ⁻¹ d) = d from Equiv.apply_symm_apply M.φ d] at h0
    refine Prod.ext rfl ?_
    simp only
    rw [hG']
    abel
lemma fs_cover_face_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {d d' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.face (d, z) = τ.cover.face (d', z')) :
    M.face d = M.face d' ∧ z - G d = z' - G d' := by
  obtain ⟨i, hi⟩ := ((τ.cover.face_eq_iff _ _).1 h)
  rw [fs_cover_phi_zpow hG] at hi
  have h1 : (M.φ ^ i) d = d' := congrArg Prod.fst hi
  have h2 : z + (G ((M.φ ^ i) d) - G d) = z' := congrArg Prod.snd hi
  refine ⟨(M.face_eq_iff _ _).2 ⟨i, h1⟩, ?_⟩
  rw [← h2, h1]
  abel
lemma fs_hs_of_cornerFace {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {c c' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.cornerFace (c, z) = τ.cover.cornerFace (c', z')) :
    FsHs M G c z c' z' :=
  fs_cover_face_eq hG h
lemma FsHs.symm {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z') :
    FsHs M G c' z' c z := ⟨h.1.symm, h.2.symm⟩
lemma FsHs.trans {G : D → ℤ × ℤ} {c c' c'' : D} {z z' z'' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (h' : FsHs M G c' z' c'' z'') : FsHs M G c z c'' z'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
lemma FsHs.H_eq (U : τ.TightSetup) {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M U.G c z c' z') :
    U.H (c, z) = U.H (c', z') :=
  U.H_face c z c' z' h.1 h.2
variable {n : ℕ} {S : M.VFCurve n}
lemma fs_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · have := M.vert_σ (M.σ.symm p.1)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply, Equiv.apply_symm_apply]
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩
lemma fs_sameSV_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 h.2)
lemma fs_lGap_fst (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k) :=
  (τ.cover.cornerFace_eq _).symm
lemma fs_rGap_fst (T : ℤ × ℤ) (k : ℤ) :
    (τ.rGap S T k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k + T) := rfl
lemma fs_sPos_zero : τ.sPos S 0 = 0 := by
  simp [TorusCoords.sPos]
lemma fs_sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hNpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  obtain ⟨a, q, ha0, haN, hdec, hka, hkq⟩ : ∃ a q : ℤ, 0 ≤ a ∧ a < (n : ℤ) + 1 ∧
      k = a + q * ((n : ℤ) + 1) ∧ k % ((n : ℤ) + 1) = a ∧ k / ((n : ℤ) + 1) = q :=
    ⟨k % ((n : ℤ) + 1), k / ((n : ℤ) + 1), Int.emod_nonneg _ hNpos.ne',
      Int.emod_lt_of_pos _ hNpos,
      by have := Int.emod_add_mul_ediv k ((n : ℤ) + 1)
         linarith [mul_comm ((n : ℤ) + 1) (k / ((n : ℤ) + 1))], rfl, rfl⟩
  have hidx : sIdx n k = sIdx n (a.toNat : ℤ) := by
    apply Fin.ext
    simp only [sIdx]
    rw [hka, Int.toNat_of_nonneg ha0, Int.emod_eq_of_lt ha0 haN]
  unfold TorusCoords.sPos
  rw [hka, hkq]
  by_cases hlast : a + 1 < (n : ℤ) + 1
  · have e1 : (k + 1) % ((n : ℤ) + 1) = a + 1 := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith,
        Int.add_mul_ediv_right _ _ hNpos.ne', Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show (a + 1).toNat = a.toNat + 1 by omega, Finset.sum_range_succ, hidx, add_assoc]
  · have e1 : (k + 1) % ((n : ℤ) + 1) = 0 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q + 1 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hNpos.ne']
    rw [e1, e2, show (0 : ℤ).toNat = 0 from rfl, Finset.sum_range_zero, add_zero, add_smul,
      one_smul, add_assoc, hidx]
    congr 1
    have hat : a.toNat = n := by omega
    rw [hat, ← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n,
      Finset.sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ)))]
    show ∑ i, τ.segDisp S i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply Fin.ext
    simp only [sIdx]
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
    simp
lemma FsLift.pos_eq_sPos {U : τ.TightSetup} (Λ : U.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r) :
    ∀ r, Λ.pos r = τ.sPos S r + Λ.pos 0 := by
  intro r
  induction r using Int.induction_on with
  | zero => rw [fs_sPos_zero, zero_add]
  | succ i ih => rw [Λ.pos_succ, fs_sPos_succ, ih, hidx]; abel
  | pred i ih =>
    have h1 := Λ.pos_succ (-(i : ℤ) - 1)
    have h2 := fs_sPos_succ (τ := τ) (S := S) (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2, hidx] at h1
    set x := -(i : ℤ) - 1
    set sg := τ.segDisp S (sIdx n x)
    calc Λ.pos x = (Λ.pos x + sg) - sg := by abel
      _ = (τ.sPos S x + sg + Λ.pos 0) - sg := by rw [h1]
      _ = τ.sPos S x + Λ.pos 0 := by abel
variable (St : τ.TightSetup)
theorem fs_barrier_of_walk (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (Λ : St.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r)
    (hHo : ∀ r, St.H (S.outC (Λ.idx r), Λ.pos r) = r + 1)
    (T : ℤ × ℤ) {u v : ℤ} (hvu : v < u) (hlen : u - v < det (τ.cls St.A) (St.Y - T))
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls St.A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    ∃ Br : St.FsBarrier S Λ T, Br.u = u ∧ Br.v = v := by
  classical
  set z₀ := Λ.pos 0 with hz₀
  have hpos : ∀ r, Λ.pos r = τ.sPos S r + z₀ := Λ.pos_eq_sPos hidx
  set L := p.length with hL
  have hstep : ∀ t : ℕ, ∃ (z : ℤ × ℤ) (c c' : D), t < L →
      M.vert c = M.vert c' ∧ (p.getVert t).1 = τ.cover.cornerFace (c, z) ∧
        (p.getVert (t + 1)).1 = τ.cover.cornerFace (c', z) := by
    intro t
    by_cases ht : t < L
    · obtain ⟨-, q₁, q₂, hsv, hX, hY⟩ := p.adj_getVert_succ ht
      obtain ⟨c, hc, hcX⟩ := fs_sAt_corner hX
      obtain ⟨c', hc', hcY⟩ := fs_sAt_corner hY
      refine ⟨q₁.2, c, c', fun _ => ⟨?_, hcX, ?_⟩⟩
      · rw [hc, hc', fs_sameSV_vert hsv]
      · rw [hcY, hsv.1]
    · exact ⟨0, S.inC 0, S.inC 0, fun h => absurd h ht⟩
  choose z c c' hzc using hstep
  have hHsh : ∀ (d : D) (x : ℤ × ℤ), St.H (d, x + z₀) = St.H (d, x) + det (τ.cls St.A) z₀ :=
    fun d x => St.H_shift d x z₀
  set c₀ := det (τ.cls St.A) z₀ with hc₀
  have hstart : ∀ (d : D) (x : ℤ × ℤ), (p.getVert 0).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = u + 1 - c₀ := by
    intro d x h
    rw [p.getVert_zero, fs_lGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo u
    rw [hpos u, hidx u, hHsh] at e
    linarith
  have hend : ∀ (d : D) (x : ℤ × ℤ), (p.getVert L).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = v + 1 - c₀ := by
    intro d x h
    rw [hL, p.getVert_length, fs_rGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo (v - det (τ.cls St.A) T)
    rw [hpos (v - det (τ.cls St.A) T), hidx (v - det (τ.cls St.A) T), hHsh] at e
    rw [St.H_shift]
    linarith
  have hvert : ∀ t, t < L → St.H (c' t, z t) ≤ St.H (c t, z t) + 1 ∧
      St.H (c t, z t) ≤ St.H (c' t, z t) + 1 := by
    intro t ht
    obtain ⟨o, ho, hov⟩ := hspan (M.vert (c t))
    have h1 := St.H_bound ho hov.symm (z t)
    have h2 := St.H_bound ho (((hzc t ht).1).symm.trans hov.symm) (z t)
    omega
  have hlink : ∀ t, t + 1 < L → FsHs M St.G (c' t) (z t) (c (t + 1)) (z (t + 1)) := by
    intro t ht
    exact fs_hs_of_cornerFace St.hG (((hzc t (by omega)).2.2).symm.trans (hzc (t + 1) ht).2.1)
  have hL1 : 1 ≤ L := by
    by_contra h0
    have h0' : p.length = 0 := by omega
    have hX : (p.getVert L).1 = τ.cover.cornerFace (S.outC (sIdx n u), τ.sPos S u) := by
      rw [hL, h0', p.getVert_zero, fs_lGap_fst]
    have h1 := hstart _ _ (by rw [p.getVert_zero, fs_lGap_fst])
    have h2 := hend _ _ hX
    omega
  have hfwd : ∀ t, t < L → u + 1 - t - c₀ ≤ St.H (c t, z t) := by
    intro t
    induction t with
    | zero => intro _; have := hstart _ _ (hzc 0 (by omega)).2.1; push_cast; omega
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := (hvert t (by omega)).2
      have h3 := (hlink t ht).H_eq St
      push_cast at h1 ⊢
      omega
  have hlast : St.H (c' (L - 1), z (L - 1)) = v + 1 - c₀ := by
    apply hend
    have := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega] at this
    exact this
  have hp' : (L : ℤ) ≤ u - v := hp
  have hLeq : (L : ℤ) = u - v := by
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have h1 := hfwd L' (by omega)
    have h2 := (hvert L' (by omega)).2
    have h3 : St.H (c' L', z L') = v + 1 - c₀ := by
      rw [show L' = L - 1 by omega]; exact hlast
    have h4 : (L : ℤ) = (L' : ℤ) + 1 := by exact_mod_cast hL'
    omega
  have hbwd : ∀ s, s < L → St.H (c (L - 1 - s), z (L - 1 - s)) ≤ v + 2 + s - c₀ ∧
      St.H (c' (L - 1 - s), z (L - 1 - s)) ≤ v + 1 + s - c₀ := by
    intro s
    induction s with
    | zero =>
      intro _
      have h2 := (hvert (L - 1) (by omega)).2
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
      exact ⟨by omega, by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1a, h1b⟩ := ih (by omega)
      have h3 := (hlink (L - 1 - (s + 1)) (by omega)).H_eq St
      rw [show L - 1 - (s + 1) + 1 = L - 1 - s by omega] at h3
      have h2 := (hvert (L - 1 - (s + 1)) (by omega)).2
      push_cast
      constructor <;> omega
  have hH : ∀ t, t < L → St.H (c t, z t) = u + 1 - t - c₀ ∧
      St.H (c' t, z t) = u - t - c₀ := by
    intro t ht
    have h1 := hfwd t ht
    have h2 := hbwd (L - 1 - t) (by omega)
    rw [show L - 1 - (L - 1 - t) = t by omega] at h2
    have h3 := (hvert t ht).1
    have h4 := (hvert t ht).2
    have : ((L - 1 - t : ℕ) : ℤ) = (L : ℤ) - 1 - t := by omega
    rw [this] at h2
    constructor <;> omega
  let aO : D → D := fun d => Classical.choose (hspan (M.vert d))
  have haO : ∀ d, aO d ∈ St.A ∧ M.vert (aO d) = M.vert d := fun d =>
    Classical.choose_spec (hspan (M.vert d))
  let ti : ℤ → ℕ := fun r => (u - r).toNat
  have hti : ∀ r, v < r → r ≤ u → ti r < L ∧ ((ti r : ℕ) : ℤ) = u - r := by
    intro r h1 h2
    exact ⟨by simp only [ti]; omega, by simp only [ti]; omega⟩
  refine ⟨{
    u := u
    v := v
    hvu := hvu
    hlen := hlen
    w := fun r => aO (c (ti r))
    wz := fun r => z (ti r) + z₀
    cl := fun r => c' (ti r)
    ch := fun r => c (ti r)
    w_mem := fun r _ _ => (haO _).1
    w_row := fun r h1 h2 => ?_
    cl_vert := fun r h1 h2 => ?_
    ch_vert := fun r h1 h2 => (haO _).2.symm
    ne := fun r h1 h2 => ?_
    link := fun r h1 h2 => ?_
    top := ?_
    bot := ?_ }, rfl, rfl⟩
  ·
    obtain ⟨ht, htv⟩ := hti r h1 h2
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have b1 := St.H_bound (haO (c (ti r))).1 (haO (c (ti r))).2.symm (z (ti r) + z₀)
    have b2 := St.H_bound (haO (c (ti r))).1
      (((hzc (ti r) ht).1).symm.trans (haO (c (ti r))).2.symm) (z (ti r) + z₀)
    rw [hHsh] at b1 b2
    show St.lev (aO (c (ti r))) (z (ti r) + z₀) = r
    omega
  · obtain ⟨ht, -⟩ := hti r h1 h2
    exact ((hzc (ti r) ht).1.symm).trans (haO _).2.symm
  · obtain ⟨ht, -⟩ := hti r h1 h2
    intro hcc
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have hcc' : c' (ti r) = c (ti r) := hcc
    rw [hcc'] at hB
    omega
  · obtain ⟨ht, htv⟩ := hti r h1 (by omega)
    obtain ⟨ht', htv'⟩ := hti (r + 1) (by omega) h2
    have e : ti r = ti (r + 1) + 1 := by omega
    have h := hlink (ti (r + 1)) (by omega)
    rw [← e] at h
    exact (h.symm.shift z₀)
  ·
    obtain ⟨ht, htv⟩ := hti u hvu le_rfl
    have e0 : ti u = 0 := by simp only [ti]; omega
    show FsHs M St.G (c (ti u)) (z (ti u) + z₀) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
    rw [e0]
    have h1 : FsHs M St.G (c 0) (z 0) (S.outC (sIdx n u)) (τ.sPos S u) := by
      have := (hzc 0 (by omega)).2.1
      rw [p.getVert_zero, fs_lGap_fst] at this
      exact fs_hs_of_cornerFace St.hG this.symm
    have h2 := h1.shift z₀
    rw [← hpos u, ← hidx u] at h2
    exact h2.trans (Λ.hs u)
  ·
    obtain ⟨ht, htv⟩ := hti (v + 1) (by omega) (by omega)
    have e0 : ti (v + 1) = L - 1 := by simp only [ti]; omega
    show FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T))) (Λ.pos (v - det (τ.cls St.A) T) + T) (c' (ti (v + 1)))
      (z (ti (v + 1)) + z₀)
    rw [e0]
    have h1 := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega, p.getVert_length, fs_rGap_fst] at h1
    have h2 := (fs_hs_of_cornerFace St.hG h1).shift z₀
    rw [hidx, hpos]
    rw [show τ.sPos S (v - det (τ.cls St.A) T) + z₀ + T = τ.sPos S (v - det (τ.cls St.A) T) + T + z₀ by abel]
    exact h2
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 196: GNW.TorusStripWalk ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace VFCurve
variable {n : ℕ} {S : M.VFCurve n}
lemma strip_mem_sector_vert {i : Fin (n + 1)} {d : D} (hd : d ∈ S.sector i) :
    M.vert d = S.vertex i := by
  unfold VFCurve.sector at hd
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma strip_pow_inC_ne_inC {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ≠ S.inC i := by
  intro h
  have hL := S.pow_sectorLen i
  have h2 : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - t)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - t) + t by omega, pow_add, Perm.mul_apply, h]
  rw [h2] at hL
  by_cases h0 : S.sectorLen i - t = 0
  · rw [h0, pow_zero, Perm.one_apply] at hL; exact S.ne i hL
  · exact S.sectorLen_min i (by omega) (by omega) hL
lemma strip_inC_not_mem_sector (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  unfold VFCurve.sector at h
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hj
  exact strip_pow_inC_ne_inC (S := S) (Nat.succ_pos j) (by omega) hj'
lemma strip_pow_mem_sector {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ∈ S.sector i := by
  unfold VFCurve.sector
  exact Finset.mem_image.2 ⟨t - 1, by rw [Finset.mem_range]; omega, by rw [Nat.sub_add_cancel ht0]⟩
lemma strip_not_corner_of_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (hxe : x ≠ S.outC i) : ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij; exact ⟨fun h => strip_inC_not_mem_sector (S := S) j (h ▸ hx), hxe⟩
  · have hv : M.vert x ≠ S.vertex j := by
      rw [strip_mem_sector_vert hx]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩
lemma strip_cut_σ_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i) :
    S.cut.σ x ∈ S.sector i := by
  by_cases hxe : x = S.outC i
  · rw [hxe, VFCurve.cut_σ_outC hS]
    simpa using strip_pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
  · rw [VFCurve.cut_σ_of_ne (S := S) (strip_not_corner_of_mem_sector hS hx hxe)]
    unfold VFCurve.sector at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < S.sectorLen i := by
      by_contra hcon
      apply hxe
      rw [show j + 1 = S.sectorLen i by omega]; exact S.pow_sectorLen i
    rw [← Perm.mul_apply, ← pow_succ']
    exact strip_pow_mem_sector (by omega) (by omega)
lemma strip_cut_σ_pow_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : x ∈ S.sector i) (k : ℕ) : (S.cut.σ ^ k) x ∈ S.sector i := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact strip_cut_σ_mem_sector hS ih
lemma strip_mem_sector_of_cut_σ (hS : S.IsSimple) {i : Fin (n + 1)} {x : D}
    (hx : S.cut.σ x ∈ S.sector i) : x ∈ S.sector i := by
  obtain ⟨k, hk⟩ := ((Equiv.Perm.SameCycle.refl S.cut.σ x).apply_left).exists_nat_pow_eq
  rw [← hk]
  exact strip_cut_σ_pow_mem_sector hS hx k
lemma strip_sector_disjoint (hS : S.IsSimple) {i j : Fin (n + 1)} {d : D} (hi : d ∈ S.sector i)
    (hj : d ∈ S.sector j) : i = j :=
  hS.1 ((strip_mem_sector_vert hi).symm.trans (strip_mem_sector_vert hj))
lemma inSec_cut_σ_iff (hS : S.IsSimple) (d : D) : S.InSec (S.cut.σ d) ↔ S.InSec d :=
  ⟨fun ⟨i, hi⟩ => ⟨i, strip_mem_sector_of_cut_σ hS hi⟩,
    fun ⟨i, hi⟩ => ⟨i, strip_cut_σ_mem_sector hS hi⟩⟩
lemma crossingN_single (hS : S.IsSimple) (e : D) :
    S.crossingN (fun d => if d = e then 1 else 0) = S.secInd e := by
  unfold crossingN secInd
  simp only [Finset.sum_ite_eq']
  by_cases h : S.InSec e
  · rw [if_pos h]
    obtain ⟨i0, hi0⟩ := h
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0]
    · intro j _ hj
      rw [if_neg]
      intro hej
      exact hj (strip_sector_disjoint hS hej hi0)
    · intro h; exact absurd (Finset.mem_univ i0) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h' => h ⟨i, h'⟩
lemma crossingN_add (f g : D → ℤ) :
    S.crossingN (fun d => f d + g d) = S.crossingN f + S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_add_distrib]
lemma crossingN_sub (f g : D → ℤ) :
    S.crossingN (fun d => f d - g d) = S.crossingN f - S.crossingN g := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib]
lemma crossingN_comb (a b c : ℤ) (f g h : D → ℤ) :
    S.crossingN (fun d => a * f d - b * g d - c * h d) =
      a * S.crossingN f - b * S.crossingN g - c * S.crossingN h := by
  unfold crossingN
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
lemma strip_vert_prod_swap (l : List (Fin (n + 1))) (z : D) :
    M.vert ((l.map fun i => swap (S.inC i) (S.outC i)).prod z) = M.vert z := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    rw [← ih]
    generalize (l.map fun i => swap (S.inC i) (S.outC i)).prod z = w
    by_cases h1 : w = S.inC i
    · rw [h1, swap_apply_left, S.vert_outC, S.vert_inC]
    by_cases h2 : w = S.outC i
    · rw [h2, swap_apply_right, S.vert_inC, S.vert_outC]
    rw [swap_apply_of_ne_of_ne h1 h2]
lemma strip_vert_cut_σ (d : D) : M.vert (S.cut.σ d) = M.vert d := by
  rw [VFCurve.cut_σ, Perm.mul_apply, M.vert_σ, strip_vert_prod_swap]
end VFCurve
namespace TorusCoords
variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)
lemma strip_sameCycle_invariant {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma pairN_comb (a b c : ℤ) (m₁ m₂ m₃ : D → ℤ) :
    τ.pairN (fun d => a * m₁ d - b * m₂ d - c * m₃ d) =
      a • τ.pairN m₁ - b • τ.pairN m₂ - c • τ.pairN m₃ := by
  unfold pairN
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
theorem crossingN_faceBd (b : M.Face → ℤ) :
    S.crossingN (fun d => b (M.face d) - b (M.face (M.α d))) = 0 := by
  have hQ : ∀ c, (fun c => -b (M.cornerFace c)) (M.σ c) =
      (fun c => -b (M.cornerFace c)) c +
        (fun d => b (M.face d) - b (M.face (M.α d))) (M.σ c) := by
    intro c
    simp only [CMap.cornerFace]
    rw [M.face_α_eq_face_σ (M.σ c)]
    ring
  rw [S.crossingN_eq_radSum (f := fun d => b (M.face d) - b (M.face (M.α d)))
    (Q := fun c => -b (M.cornerFace c)) hQ]
  have h0 := S.radSum_vert_face (fun _ => (0 : ℤ)) (fun F => -b F)
  simpa only [zero_add] using h0
variable {τ}
theorem crossingN_balancedN (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {C₁ C₂ : Finset D}
    (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂) (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {m : D → ℤ} (hm : M.BalancedN m) :
    S.crossingN (M.flowN m) = det (τ.pairN m) (τ.curveCls S) := by
  have hb₁ := (M.balanced_iff_balancedN C₁).1 h₁
  have hb₂ := (M.balanced_iff_balancedN C₂).1 h₂
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = det (τ.cls C₁) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = det (τ.pairN m) (τ.cls C₂) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = det (τ.cls C₁) (τ.pairN m) := ⟨_, rfl⟩
  set m' : D → ℤ := fun d => δ * m d - x * ind C₁ d - y * ind C₂ d with hm'
  have hfl : ∀ d, M.flowN m' d =
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d := by
    intro d; simp only [flowN, hm']; ring
  have hbal : M.BalancedN m' := by
    intro v
    simp only [hfl, Finset.sum_sub_distrib, ← Finset.mul_sum, hm v, hb₁ v, hb₂ v]
    ring
  have hpair : τ.pairN m' = 0 := by
    rw [hm', pairN_comb, ← cls_eq_pairN, ← cls_eq_pairN, hδ, hx, hy]
    ext <;> simp [det] <;> ring
  obtain ⟨b, hb⟩ := hZ m' hbal hpair
  have h0 : S.crossingN (M.flowN m') = 0 := by
    rw [show M.flowN m' = fun d => b (M.face d) - b (M.face (M.α d)) from funext hb]
    exact crossingN_faceBd S b
  have hlin : S.crossingN (M.flowN m') =
      δ * S.crossingN (M.flowN m) - x * S.crossingN (M.flowN (ind C₁)) -
        y * S.crossingN (M.flowN (ind C₂)) := by
    rw [show M.flowN m' = fun d =>
      δ * M.flowN m d - x * M.flowN (ind C₁) d - y * M.flowN (ind C₂) d from funext hfl]
    exact VFCurve.crossingN_comb _ _ _ _ _ _
  have e₁ : S.crossingN (M.flowN (ind C₁)) = det (τ.cls C₁) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₁ h₁
  have e₂ : S.crossingN (M.flowN (ind C₂)) = det (τ.cls C₂) (τ.curveCls S) := by
    rw [← M.flow_eq_flowN, ← S.crossing_eq_crossingN]; exact hτ.1 n S C₂ h₂
  rw [hlin, e₁, e₂] at h0
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact hdet
  apply mul_left_cancel₀ hδ0
  rw [hδ, hx, hy] at h0
  rw [hδ]
  unfold det at h0 ⊢
  linear_combination h0
variable {S}
lemma secInd_cut_σ (hS : S.IsSimple) (d : D) : S.secInd (S.cut.σ d) = S.secInd d := by
  rw [VFCurve.secInd, VFCurve.secInd]
  by_cases h : S.InSec d
  · rw [if_pos ((VFCurve.inSec_cut_σ_iff hS d).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((VFCurve.inSec_cut_σ_iff hS d).1 h')), if_neg h]
variable (τ)
theorem cylReach_walk (hS : S.IsSimple) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    ∃ m : D → ℤ,
      (∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN m d =
        (if v = M.vert p.1 then 1 else 0) - (if v = M.vert q.1 then 1 else 0)) ∧
      τ.pairN m = q.2 - p.2 ∧
      S.crossingN (M.flowN m) = S.secInd p.1 - S.secInd q.1 := by
  induction h with
  | refl =>
    refine ⟨0, fun v => ?_, ?_, ?_⟩
    · simp [flowN]
    · simp [pairN]
    · simp [VFCurve.crossingN, flowN]
  | @tail x y _ hxy ih =>
    obtain ⟨m, hv, hp, hc⟩ := ih
    rcases hxy with rfl | rfl
    · refine ⟨m, fun v => ?_, hp, ?_⟩
      · rw [hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (S.cut.σ x.1) then 1 else 0)
        rw [VFCurve.strip_vert_cut_σ]
      · rw [hc]
        show _ = S.secInd p.1 - S.secInd (S.cut.σ x.1)
        rw [secInd_cut_σ hS]
    · have hαiff : ∀ d, (M.α d = x.1) ↔ (d = M.α x.1) := fun d =>
        ⟨fun h => by rw [← h, M.α_α'], fun h => by rw [h, M.α_α']⟩
      have hfl : ∀ d, M.flowN (fun d => m d + if d = x.1 then 1 else 0) d =
          M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) := by
        intro d
        simp only [flowN]
        rw [if_congr (hαiff d) rfl rfl]
        ring
      refine ⟨fun d => m d + if d = x.1 then 1 else 0, fun v => ?_, ?_, ?_⟩
      · simp only [hfl, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_filter, Finset.mem_univ, true_and, hv v]
        show _ = (if v = M.vert p.1 then 1 else 0) - (if v = M.vert (M.α x.1) then 1 else 0)
        simp only [@eq_comm _ (M.vert x.1) v, @eq_comm _ (M.vert (M.α x.1)) v]
        ring
      · unfold pairN at hp ⊢
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp]
        show _ = (x.2 + τ.ω x.1) - p.2
        abel
      · rw [show M.flowN (fun d => m d + if d = x.1 then 1 else 0) = fun d =>
            M.flowN m d + ((if d = x.1 then 1 else 0) - (if d = M.α x.1 then 1 else 0)) from
            funext hfl, VFCurve.crossingN_add, VFCurve.crossingN_sub,
          VFCurve.crossingN_single hS, VFCurve.crossingN_single hS, hc]
        show _ = S.secInd p.1 - S.secInd (M.α x.1)
        ring
variable {τ}
theorem cylReach_same_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0)
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) (hd : p.1 = q.1) :
    det (q.2 - p.2) (τ.curveCls S) = 0 := by
  obtain ⟨m, hv, hp, hc⟩ := cylReach_walk τ hS h
  have hbal : M.BalancedN m := fun v => by rw [hv v, hd, sub_self]
  have := crossingN_balancedN S hτ hZ h₁ h₂ hdet hbal
  rw [hc, hd, sub_self, hp] at this
  exact this.symm
end TorusCoords
end GNW.CMap
end

-- === MOD 197: GNW.TorusStripHeight ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)
public def InStrip (X : τ.SFace S) : Prop := (τ.stripGraph S).Reachable (τ.lGap S 0) X
public def sshift (w : ℤ × ℤ) (X : τ.SFace S) : τ.SFace S := (τ.shiftFace w X.1, X.2)
public structure IsHeight (C : Finset D) (ψ : τ.cover.Face → ℤ) : Prop where
  rot : ∀ p : D × ℤ × ℤ, ψ (τ.cover.cornerFace (M.σ p.1, p.2)) =
    ψ (τ.cover.cornerFace p) + M.flow C (M.σ p.1)
  shift : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), ψ (τ.shiftFace w F) = ψ F + det (τ.cls C) w
public def PosCross (C : Finset D) : Prop := ∀ i, ∑ d ∈ S.sector i, M.flow C d = 1
section Aux
variable {τ S}
lemma strip_cover_face_φ_pow (j : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ j) p) = τ.cover.face p :=
  (τ.cover.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma strip_cover_φ_pow (j : ℕ) (d : D) (z : ℤ × ℤ) :
    (τ.cover.φ ^ j) (d, z) = ((M.φ ^ j) d, z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply]
    refine Prod.ext ?_ ?_
    · show M.φ ((M.φ ^ j) d) = (M.φ ^ (j + 1)) d
      rw [pow_succ', Perm.mul_apply]
    · show z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d) + τ.ω ((M.φ ^ j) d) =
        z + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.φ ^ t) d)
      rw [Finset.sum_range_succ, add_assoc]
lemma strip_cover_α_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.cover.α (shift w p) = shift w (τ.cover.α p) := by
  refine Prod.ext rfl ?_
  show p.2 + w + τ.ω p.1 = p.2 + τ.ω p.1 + w
  abel
lemma strip_sface_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.sface S (shift w p) = τ.sshift S w (τ.sface S p) := rfl
lemma strip_shiftFace_neg (w : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace (-w) (τ.shiftFace w F) = F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w + -w = p.2
  abel
lemma strip_shiftFace_injective (w : ℤ × ℤ) : Injective (τ.shiftFace w) := fun F G h => by
  rw [← strip_shiftFace_neg w F, h, strip_shiftFace_neg]
lemma strip_sshift_neg (w : ℤ × ℤ) (X : τ.SFace S) : τ.sshift S (-w) (τ.sshift S w X) = X :=
  Prod.ext (strip_shiftFace_neg w X.1) rfl
lemma strip_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y :=
  strip_sameCycle_invariant hv h
lemma strip_cover_face_proj {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) :
    M.face p.1 = M.face q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1)
    (fun r => by simp only [cover_φ_apply]; exact M.face_φ r.1)
    ((τ.cover.face_eq_iff _ _).1 h)
lemma strip_cover_face_inv {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) : p.2 - G p.1 = q.2 - G q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1)
    (fun r => by simp only [cover_φ_apply, hG]; abel) ((τ.cover.face_eq_iff _ _).1 h)
lemma sIdx_eq_iff {k l : ℤ} : sIdx n k = sIdx n l ↔ k % ((n : ℤ) + 1) = l % ((n : ℤ) + 1) := by
  rw [Fin.ext_iff, ← sIdx_val, ← sIdx_val, Nat.cast_inj]
lemma sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  rw [sIdx_eq_iff]
  have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
  rwa [one_mul] at this
lemma sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', ← Nat.cast_inj (R := ℤ), sIdx_val]
  push_cast
  rw [sIdx_val]
  exact Int.add_emod k 1 _
lemma sIdx_fin (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)
lemma emod_succ_cases (k : ℤ) :
    ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) ∧
        (k + 1) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) + 1 ∧ k % ((n : ℤ) + 1) + 1 < (n : ℤ) + 1) ∨
      ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 ∧ (k + 1) % ((n : ℤ) + 1) = 0 ∧
        k % ((n : ℤ) + 1) + 1 = (n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  have hr1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ hN
  have hqr : k % ((n : ℤ) + 1) + ((n : ℤ) + 1) * (k / ((n : ℤ) + 1)) = k :=
    Int.emod_add_mul_ediv k _
  rcases lt_or_eq_of_le (show k % ((n : ℤ) + 1) + 1 ≤ (n : ℤ) + 1 by omega) with hlt | heq
  · left
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := k % ((n : ℤ) + 1) + 1)
      (q := k / ((n : ℤ) + 1)) hN).2 ⟨by linear_combination hqr, by omega, hlt⟩
    exact ⟨h1, h2, hlt⟩
  · right
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := 0)
      (q := k / ((n : ℤ) + 1) + 1) hN).2 ⟨by linear_combination hqr - heq, le_refl _, hN⟩
    exact ⟨h1, h2, heq⟩
end Aux
variable {τ S}
lemma IsHeight.add_const {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (c : ℤ) :
    τ.IsHeight C (fun F => ψ F + c) :=
  ⟨fun p => by simp only [h.rot p]; ring, fun F w => by simp only [h.shift F w]; ring⟩
variable (τ S)
lemma sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  unfold sPos
  rcases emod_succ_cases (n := n) k with ⟨h1, h2, hlt⟩ | ⟨h1, h2, heq⟩
  · have e : sIdx n (((k % ((n : ℤ) + 1)).toNat : ℕ) : ℤ) = sIdx n k := by
      rw [Int.toNat_of_nonneg hr0, sIdx_eq_iff, Int.emod_emod]
    rw [h1, h2, show (k % ((n : ℤ) + 1) + 1).toNat = (k % ((n : ℤ) + 1)).toNat + 1 by omega,
      Finset.sum_range_succ, e]
    abel
  · have hn : (k % ((n : ℤ) + 1)).toNat = n := by omega
    have e : sIdx n k = sIdx n ((n : ℕ) : ℤ) := by
      rw [sIdx_eq_iff, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (n : ℤ)) (by omega)]
      omega
    rw [h1, h2, hn, e]
    simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero, add_smul, one_smul]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n]
    unfold curveCls
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) (n + 1)]
    simp only [sIdx_fin]
lemma sPos_add (k : ℤ) : τ.sPos S (k + (n + 1)) = τ.sPos S k + τ.curveCls S := by
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  unfold sPos
  have h1 : (k + ((n : ℤ) + 1)) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 := by
    have := Int.add_mul_ediv_right k 1 hN
    rwa [one_mul] at this
  have h2 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h1, h2, add_smul, one_smul]
  abel
section Shift
variable {τ S}
lemma stripGraph_adj_sshift_of (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) := by
  obtain ⟨hne, p, q, hpq, hX, hY⟩ := h
  refine ⟨fun h' => hne ?_, shift w p, shift w q, ⟨?_, hpq.2⟩, ?_, ?_⟩
  · rw [← strip_sshift_neg w X, h', strip_sshift_neg]
  · show p.2 + w = q.2 + w
    rw [hpq.1]
  · rcases hX with rfl | rfl
    · exact Or.inl (strip_sface_shift w p).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]
  · rcases hY with rfl | rfl
    · exact Or.inl (strip_sface_shift w q).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]
public def sshiftHom (w : ℤ × ℤ) : τ.stripGraph S →g τ.stripGraph S where
  toFun := τ.sshift S w
  map_rel' h := stripGraph_adj_sshift_of w h
lemma sshiftHom_apply (w : ℤ × ℤ) (X : τ.SFace S) :
    sshiftHom (τ := τ) (S := S) w X = τ.sshift S w X := rfl
lemma Reachable.sshift (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
  have := h.map (sshiftHom (τ := τ) (S := S) w)
  simpa only [sshiftHom_apply] using this
lemma sdist_sshift_le (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) ≤ τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  unfold sdist
  rw [← hp]
  have := SimpleGraph.dist_le (p.map (sshiftHom (τ := τ) (S := S) w))
  rw [SimpleGraph.Walk.length_map] at this
  simpa only [sshiftHom_apply] using this
end Shift
variable {τ S}
lemma stripGraph_adj_sshift (w : ℤ × ℤ) {X Y : τ.SFace S} :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) ↔ (τ.stripGraph S).Adj X Y := by
  refine ⟨fun h => ?_, stripGraph_adj_sshift_of w⟩
  have := stripGraph_adj_sshift_of (-w) h
  rwa [strip_sshift_neg, strip_sshift_neg] at this
lemma sdist_sshift (w : ℤ × ℤ) (X Y : τ.SFace S) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) = τ.sdist S X Y := by
  by_cases h : (τ.stripGraph S).Reachable X Y
  · apply le_antisymm (sdist_sshift_le w h)
    have := sdist_sshift_le (-w) (Reachable.sshift w h)
    rwa [strip_sshift_neg, strip_sshift_neg] at this
  · have h' : ¬ (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
      intro h'
      apply h
      have := Reachable.sshift (-w) h'
      rwa [strip_sshift_neg, strip_sshift_neg] at this
    unfold sdist
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h, SimpleGraph.dist_eq_zero_of_not_reachable h']
lemma lGap_snd (hS : S.IsSimple) (k : ℤ) : (τ.lGap S k).2 = S.cut.cornerFace (S.outC 0) := by
  show S.cut.face (M.α (S.outC (sIdx n k))) = _
  rw [CMap.cornerFace_eq, VFCurve.cut_α, CMap.face_eq_iff]
  exact VFCurve.cut_sameCycle_outC hS _ _
lemma rGap_snd (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).2 = S.cut.cornerFace (S.inC 0) := by
  show S.cut.face (M.σ (S.outC (sIdx n k))) = _
  rw [← VFCurve.cut_cornerFace_inC_eq_face hS]
  exact VFCurve.cut_cornerFace_inC hS _ _
lemma rGap_fst (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).1 = τ.shiftFace T (τ.lGap S k).1 := by
  show τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k + T) =
    τ.shiftFace T (τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)))
  rw [shiftFace_face, ← strip_cover_α_shift, τ.cover.face_α_eq_face_σ]
  rfl
lemma lGap_add (k : ℤ) : τ.lGap S (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.lGap S k) := by
  unfold lGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift, ← strip_cover_α_shift]
  rfl
lemma rGap_add (T : ℤ × ℤ) (k : ℤ) :
    τ.rGap S T (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.rGap S T k) := by
  unfold rGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift]
  show τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + τ.curveCls S + T) =
    τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T + τ.curveCls S)
  rw [add_right_comm]
lemma lGap_fst_eq (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  have e1 : (τ.lGap S k).1 = τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k) := by
    show τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) = _
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  have e2 : (τ.cover.φ ^ S.segLen (sIdx n k)) (M.σ (S.outC (sIdx n k)), τ.sPos S k) =
      (M.σ (S.inC (sIdx n k + 1)), τ.sPos S k + τ.segDisp S (sIdx n k)) := by
    rw [strip_cover_φ_pow, S.pow_segLen]
    rfl
  rw [e1, sPos_succ, sIdx_succ, ← e2, strip_cover_face_φ_pow]
lemma lGap_witness (hS : S.IsSimple) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.lGap S k) p ∧ τ.SAt S (τ.lGap S (k + 1)) q := by
  refine ⟨(M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)),
    (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)), ⟨rfl, ?_⟩, Or.inl ?_, Or.inr rfl⟩
  · have h : S.cut.σ.SameCycle (S.outC (sIdx n (k + 1))) (S.cut.σ (S.outC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rw [VFCurve.cut_σ_outC hS] at h
    exact h.symm
  · refine Prod.ext (lGap_fst_eq k) ?_
    rw [lGap_snd hS]
    show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
    rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
    exact VFCurve.cut_cornerFace_outC hS _ _
lemma rGap_witness (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.rGap S T k) p ∧ τ.SAt S (τ.rGap S T (k + 1)) q := by
  refine ⟨(S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T),
    (M.σ (S.outC (sIdx n (k + 1))), τ.sPos S (k + 1) + T), ⟨rfl, ?_⟩, Or.inr ?_, Or.inl rfl⟩
  · have h : S.cut.σ.SameCycle (S.inC (sIdx n (k + 1))) (S.cut.σ (S.inC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rwa [VFCurve.cut_σ_inC hS] at h
  · refine Prod.ext ?_ ?_
    · rw [rGap_fst, lGap_fst_eq]
      show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
        τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
      rw [τ.cover.face_α_eq_face_σ]
      rfl
    · rw [rGap_snd hS]
      exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)
lemma lGap_fst_ne (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.lGap S k).1 ≠ (τ.lGap S (k + 1)).1 := by
  intro h
  have h' : τ.cover.face (M.α (S.outC (sIdx n k)), τ.sPos S k + τ.ω (S.outC (sIdx n k))) =
      τ.cover.face (M.α (S.outC (sIdx n (k + 1))),
        τ.sPos S (k + 1) + τ.ω (S.outC (sIdx n (k + 1)))) := h
  have hf := strip_cover_face_proj h'
  dsimp only at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hi := hS.2 hf
  have hn : n = 0 := by
    have hm := sIdx_eq_iff.1 hi
    rcases emod_succ_cases (n := n) k with ⟨-, h2, -⟩ | ⟨-, h2, heq⟩
    · omega
    · omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hz := strip_cover_face_inv hG h'
  dsimp only at hz
  rw [← hi, sPos_succ] at hz
  have hseg : τ.segDisp S (sIdx n k) = 0 := by linear_combination -hz
  apply hΓ
  have hall : ∀ i : Fin (n + 1), i = sIdx n k := fun i =>
    Fin.ext (by have := i.isLt; have := (sIdx n k).isLt; omega)
  unfold curveCls
  rw [Finset.sum_eq_single (sIdx n k) (fun i _ hi' => absurd (hall i) hi')
    (fun h0 => absurd (Finset.mem_univ _) h0)]
  exact hseg
lemma lGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.lGap S k) (τ.lGap S (k + 1)) :=
  ⟨fun h => lGap_fst_ne hS hΓ k (congrArg Prod.fst h), lGap_witness hS k⟩
lemma rGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  refine ⟨fun h => ?_, rGap_witness hS T k⟩
  have h1 := congrArg Prod.fst h
  rw [rGap_fst, rGap_fst] at h1
  exact lGap_fst_ne hS hΓ k (strip_shiftFace_injective T h1)
lemma lGap_reach_succ (hS : S.IsSimple) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.lGap S k) (τ.lGap S (k + 1)) := by
  by_cases h : τ.lGap S k = τ.lGap S (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, lGap_witness hS k⟩
lemma rGap_reach_succ (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  by_cases h : τ.rGap S T k = τ.rGap S T (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, rGap_witness hS T k⟩
lemma inStrip_lGap (hS : S.IsSimple) (k : ℤ) : τ.InStrip S (τ.lGap S k) := by
  unfold InStrip
  induction k using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih => exact ih.trans (lGap_reach_succ hS _)
  | pred i ih =>
    have h := lGap_reach_succ (τ := τ) hS (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact ih.trans h.symm
lemma InStrip.of_adj {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    τ.InStrip S Y :=
  SimpleGraph.Reachable.trans hX h.reachable
lemma InStrip.sshift_curveCls (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.InStrip S (τ.sshift S (τ.curveCls S) X) := by
  have h1 := Reachable.sshift (τ.curveCls S) hX
  rw [← lGap_add] at h1
  exact SimpleGraph.Reachable.trans (inStrip_lGap hS _) h1
lemma IsHeight.lGap_succ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S (k + 1)).1 = ψ (τ.lGap S k).1 + 1 := by
  have e1 : (τ.lGap S k).1 = τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    lGap_fst_eq k
  have e2 : (τ.lGap S (k + 1)).1 =
      τ.cover.cornerFace (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    (τ.cover.cornerFace_eq _).symm
  rw [e1, e2, ← S.pow_sectorLen (sIdx n (k + 1))]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen (sIdx n (k + 1))) (S.inC (sIdx n (k + 1))),
      τ.sPos S (k + 1))) = ψ (τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1))) +
      ∑ j ∈ Finset.range (S.sectorLen (sIdx n (k + 1))),
        M.flow C ((M.σ ^ (j + 1)) (S.inC (sIdx n (k + 1)))) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, τ.sPos S (k + 1))))
      (h := M.flow C) (fun c => hC.rot (c, τ.sPos S (k + 1))) _ _
  rw [hP, ← S.sum_sector (M.flow C) (sIdx n (k + 1)), hpos (sIdx n (k + 1))]
lemma IsHeight.rGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (T : ℤ × ℤ)
    (k : ℤ) : ψ (τ.rGap S T k).1 = ψ (τ.lGap S k).1 + det (τ.cls C) T := by
  rw [rGap_fst, hC.shift]
lemma strip_abs_flow_partial {C : Finset D} (hC : M.IsFamily C) {P : D → ℤ}
    (hP : ∀ c, P (M.σ c) = P c + M.flow C (M.σ c)) {c c' : D} (h : M.vert c = M.vert c') :
    |P c' - P c| ≤ 1 := by
  classical
  have hex : ∃ t : ℕ, (M.σ ^ t) c = c' := ((M.vert_eq_iff _ _).1 h).exists_nat_pow_eq
  have ht : (M.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (M.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' hP (Nat.find hex) c
  rw [ht] at hpot
  have hinj : Set.InjOn (fun j => (M.σ ^ (j + 1)) c) (Finset.range (Nat.find hex) : Set ℕ) := by
    have key : ∀ a b, a < b → b < Nat.find hex → (M.σ ^ (a + 1)) c = (M.σ ^ (b + 1)) c → False := by
      intro a b hab hb heq
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have h1 : (M.σ ^ (p + 1)) c = c := by
        have : (M.σ ^ (a + 1)) ((M.σ ^ (p + 1)) c) = (M.σ ^ (a + 1)) c := by
          rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
        exact (M.σ ^ (a + 1)).injective this
      have h2 : (M.σ ^ (Nat.find hex - (p + 1))) c = c' := by
        have : (M.σ ^ Nat.find hex) c = (M.σ ^ (Nat.find hex - (p + 1))) ((M.σ ^ (p + 1)) c) := by
          rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
        rw [h1] at this; rw [← this]; exact ht
      exact hmin _ (by omega) h2
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b hlt hb hab
    · exact key b a hlt ha hab.symm
  set T := (Finset.range (Nat.find hex)).image (fun j => (M.σ ^ (j + 1)) c) with hT
  have hsum : ∑ j ∈ Finset.range (Nat.find hex), M.flow C ((M.σ ^ (j + 1)) c) =
      ∑ d ∈ T, M.flow C d := (Finset.sum_image hinj).symm
  have hTv : ∀ d ∈ T, M.vert d = M.vert c := by
    intro d hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hflow : ∑ d ∈ T, M.flow C d =
      ((T.filter (· ∈ C)).card : ℤ) - (T.filter (fun d => M.α d ∈ C)).card := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (T.filter (· ∈ C)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hC.out_le (M.vert c))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hTv d hd.1⟩
  have h2 : (T.filter (fun d => M.α d ∈ C)).card ≤ 1 := by
    rw [← Finset.card_image_of_injective _ M.α.injective]
    refine le_trans (Finset.card_le_card ?_) (hC.in_le (M.vert c))
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hd.2, ?_⟩
    show M.vert (M.α (M.α d)) = M.vert c
    rw [M.α_α']
    exact hTv d hd.1
  rw [hpot, add_sub_cancel_left, hsum, hflow, abs_le]
  constructor <;> omega
lemma strip_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · rw [← M.vert_σ (M.σ.symm p.1), Equiv.apply_symm_apply]
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply]
      simp
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩
lemma IsHeight.sLip {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hCf : M.IsFamily C) : τ.SLip S ψ := by
  intro X Y hXY
  obtain ⟨-, p, q, hpq, hX, hY⟩ := hXY
  obtain ⟨c, hc, hcX⟩ := strip_sAt_corner hX
  obtain ⟨c', hc', hcY⟩ := strip_sAt_corner hY
  have hv : M.vert p.1 = M.vert q.1 :=
    strip_sameCycle_inv (VFCurve.strip_vert_cut_σ (S := S)) hpq.2
  rw [hcX, hcY, ← hpq.1, abs_sub_comm]
  exact strip_abs_flow_partial (P := fun x => ψ (τ.cover.cornerFace (x, p.2))) hCf
    (fun x => hC.rot (x, p.2)) (hc.trans (hv.trans hc'.symm))
variable (τ S)
public noncomputable def fL (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + τ.sdist S (τ.lGap S k) X}
public noncomputable def gR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + 1 + τ.sdist S (τ.rGap S T k) X}
public noncomputable def hR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ := min (τ.fL S X) (τ.gR S T X)
public noncomputable def mdist (a : ℤ → ℤ) (G : ℤ → τ.SFace S) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}
variable {τ S}
section MDist
lemma SLip.abs_le_length {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (p : (τ.stripGraph S).Walk X Y) : |χ X.1 - χ Y.1| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons U V W h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    have h1 := hχ U V h
    calc |χ U.1 - χ W.1| ≤ |χ U.1 - χ V.1| + |χ V.1 - χ W.1| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
lemma SLip.le_dist {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (hr : (τ.stripGraph S).Reachable X Y) : χ Y.1 ≤ χ X.1 + τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h := hχ.abs_le_length p
  rw [hp] at h
  have := (abs_le.1 h).1
  unfold sdist
  linarith
variable {a : ℤ → ℤ} {G : ℤ → τ.SFace S} (hG : ∀ k, τ.InStrip S (G k)) {χ : τ.cover.Face → ℤ}
  (hχ : τ.SLip S χ) (hχG : ∀ k, χ (G k).1 = a k)
include hG hχ hχG
theorem mdist_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.mdist S a G X = a k + τ.sdist S (G k) X) ∧
      ∀ k, τ.mdist S a G X ≤ a k + τ.sdist S (G k) X := by
  have hbdd : BddBelow {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X} := by
    refine ⟨χ X.1, ?_⟩
    rintro v ⟨k, rfl⟩
    have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
    rw [hχG k] at this
    exact this
  have hne : {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}.Nonempty := ⟨_, 0, rfl⟩
  exact ⟨Int.csInf_mem hne hbdd, fun k => csInf_le hbdd ⟨k, rfl⟩⟩
theorem mdist_ge {X : τ.SFace S} (hX : τ.InStrip S X) : χ X.1 ≤ τ.mdist S a G X := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  rw [hk]
  have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
  rw [hχG k] at this
  exact this
theorem mdist_G (k : ℤ) : τ.mdist S a G (G k) = a k := by
  apply le_antisymm
  · have := (mdist_spec hG hχ hχG (hG k)).2 k
    simpa [sdist] using this
  · have := mdist_ge hG hχ hχG (hG k)
    rwa [hχG k] at this
theorem mdist_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.mdist S a G X - τ.mdist S a G Y| ≤ 1 := by
  have key : ∀ {U V : τ.SFace S}, τ.InStrip S U → (τ.stripGraph S).Adj U V →
      τ.mdist S a G V ≤ τ.mdist S a G U + 1 := by
    intro U V hU hUV
    obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hU
    have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hU hUV)).2 k
    have h2 : τ.sdist S (G k) V ≤ τ.sdist S (G k) U + 1 := by
      have := hUV.reachable.dist_triangle_right (G k)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hUV] at this
      exact this
    have h2' : (τ.sdist S (G k) V : ℤ) ≤ τ.sdist S (G k) U + 1 := by exact_mod_cast h2
    rw [hk]
    linarith
  rw [abs_le]
  constructor <;> linarith [key hX h, key (InStrip.of_adj hX h) h.symm]
theorem mdist_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ G k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.mdist S a G Y = τ.mdist S a G X - 1 := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  have hr : (τ.stripGraph S).Reachable X (G k) := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hX) (hG k)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨Y, hXY, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (hne k) p
  refine ⟨Y, hXY, le_antisymm ?_ ?_⟩
  · have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hX hXY)).2 k
    have h2 : τ.sdist S (G k) Y ≤ p'.length := by
      unfold sdist
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have h3 : τ.sdist S (G k) X = p'.length + 1 := by
      unfold sdist
      rw [SimpleGraph.dist_comm, ← hp]
    have h2' : (τ.sdist S (G k) Y : ℤ) ≤ p'.length := by exact_mod_cast h2
    rw [hk, h3]
    push_cast
    linarith
  · have := mdist_lip hG hχ hχG hX hXY
    rw [abs_le] at this
    linarith [this.2]
theorem mdist_shift (c : ℤ × ℤ) (N : ℤ) (hGs : ∀ k, G (k + N) = τ.sshift S c (G k))
    (has : ∀ k, a (k + N) = a k + N) {X : τ.SFace S} (hX : τ.InStrip S X)
    (hX' : τ.InStrip S (τ.sshift S c X)) :
    τ.mdist S a G (τ.sshift S c X) = τ.mdist S a G X + N := by
  obtain ⟨⟨k, hk⟩, hle⟩ := mdist_spec hG hχ hχG hX
  obtain ⟨⟨k', hk'⟩, hle'⟩ := mdist_spec hG hχ hχG hX'
  apply le_antisymm
  · have := hle' (k + N)
    rw [hGs, sdist_sshift, has] at this
    rw [hk]
    linarith
  · have := hle (k' - N)
    have e1 := hGs (k' - N)
    rw [sub_add_cancel] at e1
    have e2 := has (k' - N)
    rw [sub_add_cancel] at e2
    rw [hk', e1, sdist_sshift, e2]
    linarith
end MDist
section F
variable (hS : S.IsSimple) {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ)
  (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
include hS hψ hψL
theorem fL_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.fL S X = k + τ.sdist S (τ.lGap S k) X) ∧
      ∀ k, τ.fL S X ≤ k + τ.sdist S (τ.lGap S k) X :=
  mdist_spec (a := fun k => k) (inStrip_lGap hS) hψ hψL hX
theorem fL_ge {X : τ.SFace S} (hX : τ.InStrip S X) : ψ X.1 ≤ τ.fL S X :=
  mdist_ge (a := fun k => k) (inStrip_lGap hS) hψ hψL hX
theorem fL_lGap (k : ℤ) : τ.fL S (τ.lGap S k) = k :=
  mdist_G (a := fun k => k) (inStrip_lGap hS) hψ hψL k
theorem fL_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.fL S X - τ.fL S Y| ≤ 1 :=
  mdist_lip (a := fun k => k) (inStrip_lGap hS) hψ hψL hX h
theorem fL_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.lGap S k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.fL S Y = τ.fL S X - 1 :=
  mdist_descent (a := fun k => k) (inStrip_lGap hS) hψ hψL hX hne
theorem fL_shift {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.fL S (τ.sshift S (τ.curveCls S) X) = τ.fL S X + (n + 1) :=
  mdist_shift (a := fun k => k) (inStrip_lGap hS) hψ hψL (τ.curveCls S) ((n : ℤ) + 1)
    lGap_add (fun _ => rfl) hX (InStrip.sshift_curveCls hS hX)
end F
section G
variable (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
  {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
include hS hR0 hφ hφR
lemma strip_sLip_add_one : τ.SLip S (fun F => φ F + 1) := fun X Y h => by
  show |φ X.1 + 1 - (φ Y.1 + 1)| ≤ 1
  rw [show φ X.1 + 1 - (φ Y.1 + 1) = φ X.1 - φ Y.1 by ring]
  exact hφ X Y h
lemma strip_rGap_add_one : ∀ k, (fun F => φ F + 1) (τ.rGap S T k).1 = (fun k : ℤ => k + 1) k :=
  fun k => by
    show φ (τ.rGap S T k).1 + 1 = k + 1
    rw [hφR]
theorem gR_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.gR S T X = k + 1 + τ.sdist S (τ.rGap S T k) X) ∧
      ∀ k, τ.gR S T X ≤ k + 1 + τ.sdist S (τ.rGap S T k) X :=
  mdist_spec (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX
theorem gR_ge {X : τ.SFace S} (hX : τ.InStrip S X) : φ X.1 + 1 ≤ τ.gR S T X :=
  mdist_ge (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX
theorem gR_rGap (k : ℤ) : τ.gR S T (τ.rGap S T k) = k + 1 :=
  mdist_G (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) k
theorem gR_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.gR S T X - τ.gR S T Y| ≤ 1 :=
  mdist_lip (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX h
theorem gR_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.rGap S T k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.gR S T Y = τ.gR S T X - 1 :=
  mdist_descent (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX hne
theorem gR_shift (hT : det T (τ.curveCls S) = 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.gR S T (τ.sshift S (τ.curveCls S) X) = τ.gR S T X + (n + 1) :=
  mdist_shift (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) (τ.curveCls S) ((n : ℤ) + 1) (rGap_add T)
    (fun k => by ring) hX (InStrip.sshift_curveCls hS hX)
end G
theorem le_hR (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) (hχL : ∀ k, χ (τ.lGap S k).1 = k)
    (hχR : ∀ k, χ (τ.rGap S T k).1 = k + 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    χ X.1 ≤ τ.hR S T X := by
  have hφ : τ.SLip S (fun F => χ F - 1) := fun X Y h => by
    show |χ X.1 - 1 - (χ Y.1 - 1)| ≤ 1
    rw [show χ X.1 - 1 - (χ Y.1 - 1) = χ X.1 - χ Y.1 by ring]
    exact hχ X Y h
  have hφR : ∀ k, (fun F => χ F - 1) (τ.rGap S T k).1 = k := fun k => by
    show χ (τ.rGap S T k).1 - 1 = k
    rw [hχR]
    ring
  have h1 := fL_ge hS hχ hχL hX
  have h2 := gR_ge hS hR0 hφ hφR hX
  unfold hR
  refine le_min h1 ?_
  have : χ X.1 - 1 + 1 ≤ τ.gR S T X := h2
  linarith
theorem fL_lt_gR_lGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφL : ∀ k, φ (τ.lGap S k).1 = k)
    (hφR : ∀ k, φ (τ.rGap S T k).1 = k) (k : ℤ) :
    τ.fL S (τ.lGap S k) = k ∧ k + 1 ≤ τ.gR S T (τ.lGap S k) := by
  refine ⟨fL_lGap hS hφ hφL k, ?_⟩
  have := gR_ge hS hR0 hφ hφR (inStrip_lGap hS k)
  rwa [hφL] at this
theorem gR_lt_fL_rGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    (hψR : ∀ k, k + 2 ≤ ψ (τ.rGap S T k).1) (k : ℤ) :
    τ.gR S T (τ.rGap S T k) = k + 1 ∧ k + 2 ≤ τ.fL S (τ.rGap S T k) := by
  refine ⟨gR_rGap hS hR0 hφ hφR k, ?_⟩
  exact le_trans (hψR k) (fL_ge hS hψ hψL (hR0 k))
end GNW.CMap.TorusCoords
end

-- === MOD 198: GNW.TorusInterval ===
section
namespace GNW.TorusInterval
public def InMod (N a b x y : ℤ) : Prop := ∃ j : ℤ, x ≤ a + j * N ∧ b + j * N ≤ y
theorem shift_mul (N : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (j : ℤ) :
    ∀ u v, P u v → P (u + j * N) (v + j * N) := by
  refine Int.induction_on j ?_ ?_ ?_
  · intro u v h
    simpa using h
  · intro k ih u v h
    have h' := hadd _ _ (ih u v h)
    have e1 : u + ((k : ℤ) + 1) * N = u + (k : ℤ) * N + N := by ring
    have e2 : v + ((k : ℤ) + 1) * N = v + (k : ℤ) * N + N := by ring
    rw [e1, e2]
    exact h'
  · intro k ih u v h
    have h' := hsub _ _ (ih u v h)
    have e1 : u + (-(k : ℤ) - 1) * N = u + -(k : ℤ) * N - N := by ring
    have e2 : v + (-(k : ℤ) - 1) * N = v + -(k : ℤ) * N - N := by ring
    rw [e1, e2]
    exact h'
theorem explicit_of_inMod (N x y : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N))
    (h : ∃ u v, P u v ∧ InMod N u v x y) :
    ∃ u v, P u v ∧ x ≤ u ∧ v ≤ y := by
  obtain ⟨u, v, hp, j, h1, h2⟩ := h
  exact ⟨u + j * N, v + j * N, shift_mul N P hadd hsub j u v hp, h1, h2⟩
theorem normalize (N x : ℤ) (hN : 0 < N) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (r s : ℤ) (h : P r s) :
    ∃ r' s', P r' s' ∧ s' - r' = s - r ∧ x ≤ r' ∧ r' < x + N := by
  have h1 := Int.mul_ediv_add_emod (r - x) N
  have h2 := Int.emod_nonneg (r - x) (ne_of_gt hN)
  have h3 := Int.emod_lt_of_pos (r - x) hN
  have hs := shift_mul N P hadd hsub (-((r - x) / N)) r s h
  have e1 : r + -((r - x) / N) * N = r - N * ((r - x) / N) := by ring
  have e2 : s + -((r - x) / N) * N = s - N * ((r - x) / N) := by ring
  rw [e1, e2] at hs
  generalize N * ((r - x) / N) = Q at h1 hs
  generalize (r - x) % N = t at h1 h2 h3
  exact ⟨_, _, hs, by omega, by omega, by omega⟩
theorem red_blue_everywhere (N m n : ℤ) (Red Blue : ℤ → ℤ → Prop)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 2 * (m + n) ≤ N)
    (hRed_le : ∀ u v, Red u v → u ≤ v)
    (hRed_add : ∀ u v, Red u v → Red (u + N) (v + N))
    (hRed_sub : ∀ u v, Red u v → Red (u - N) (v - N))
    (hBlue_add : ∀ a b, Blue a b → Blue (a + N) (b + N))
    (hBlue_sub : ∀ a b, Blue a b → Blue (a - N) (b - N))
    (fact1 : ∀ x a b, Blue a b → x + m < a → b < x + N →
        ∃ u v, Red u v ∧ InMod N u v x (x + m - 1))
    (fact2 : ∀ y u v, Red u v → y + n - 1 < u → v < y - 1 + N →
        ∃ a b, Blue a b ∧ InMod N a b y (y + n - 1))
    (R₀ : ∃ u v, Red u v ∧ v - u + 1 ≤ m) :
    (∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1) ∧
    (∀ y, ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1) := by
  have hN0 : 0 < N := by omega
  have redIn : ∀ x, (∃ u v, Red u v ∧ InMod N u v x (x + m - 1)) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 :=
    fun x h => explicit_of_inMod N x (x + m - 1) Red hRed_add hRed_sub h
  have blueIn : ∀ y, (∃ a b, Blue a b ∧ InMod N a b y (y + n - 1)) →
      ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1 :=
    fun y h => explicit_of_inMod N y (y + n - 1) Blue hBlue_add hBlue_sub h
  have fromY : ∀ x y u v, x + m + 1 ≤ y → y + n ≤ x + N → Red u v →
      y + n - 1 < u → v < y - 1 + N →
      ∃ u' v', Red u' v' ∧ x ≤ u' ∧ v' ≤ x + m - 1 := by
    intro x y u v hy1 hy2 hr hu hv
    obtain ⟨a, b, hb, ha1, hb1⟩ := blueIn y (fact2 y u v hr hu hv)
    exact redIn x (fact1 x a b hb (by omega) (by omega))
  have step : ∀ x r s, Red r s → s - r + 1 ≤ m → x ≤ r → r < x + N →
      (r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x r s hr hc hx1 hx2 hcase
    rcases hcase with h | h
    · by_cases hmt : s - x ≤ m - 1
      · exact fromY x (x + m + 1) (r + N) (s + N) le_rfl (by omega) (hRed_add r s hr)
          (by omega) (by omega)
      · exact fromY x (s + 2) (r + N) (s + N) (by omega) (by omega) (hRed_add r s hr)
          (by omega) (by omega)
    · exact fromY x (x + m + 1) r s le_rfl (by omega) hr (by omega) (by omega)
  have redAll : ∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x
    obtain ⟨r0, s0, hr0, hc0⟩ := R₀
    obtain ⟨r, s, hr, hrs, hx1, hx2⟩ := normalize N x hN0 Red hRed_add hRed_sub r0 s0 hr0
    by_cases hcase : r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x
    · exact step x r s hr (by omega) hx1 hx2 hcase
    ·
      obtain ⟨u1, v1, hr1, hu1, hv1⟩ :=
        step (x + 1) r s hr (by omega) (by omega) (by omega) (Or.inl (by omega))
      have hle := hRed_le u1 v1 hr1
      exact step x u1 v1 hr1 (by omega) (by omega) (by omega) (Or.inl (by omega))
  refine ⟨redAll, fun y => ?_⟩
  obtain ⟨u, v, hr, hu, hv⟩ := redAll (y + n)
  exact blueIn y (fact2 y u v hr (by omega) (by omega))
end GNW.TorusInterval
end

-- === MOD 199: GNW.TorusStripReachAux ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}
lemma sr_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm
lemma sr_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm
lemma sr_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma sr_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]
lemma sr_ι_cover_φ {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (r : D × ℤ × ℤ) :
    (τ.cover.φ r).2 - G (τ.cover.φ r).1 = r.2 - G r.1 := by
  simp only [cover_φ_apply]
  rw [hG]
  abel
lemma sr_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, sr_ι_cover_φ hG]
    exact ih
lemma sr_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sr_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sr_cover_φ_pow_fst m p).trans hm
    have a2 := (sr_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)
lemma sr_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sr_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)
lemma sr_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm
lemma sr_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel
lemma sr_cylReach_σ_pow (x : D) (z : ℤ × ℤ) (k : ℕ) :
    τ.CylReach S (x, z) ((S.cut.σ ^ k) x, z) := by
  induction k with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail (Or.inl ?_)
    rw [pow_succ', Perm.mul_apply]
lemma sr_cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q := by
  obtain ⟨k, hk⟩ := h.2.exists_nat_pow_eq
  have hq : q = ((S.cut.σ ^ k) p.1, p.2) := Prod.ext hk.symm h.1.symm
  rw [hq]
  exact sr_cylReach_σ_pow p.1 p.2 k
lemma sr_cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    rcases hst with rfl | rfl
    · exact sr_cylReach_of_sameSV ⟨rfl, ((Perm.SameCycle.refl _ _).apply_right).symm⟩
    · exact Relation.ReflTransGen.single (Or.inr (τ.cover.α_α _).symm)
lemma sr_cylStep_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    τ.CylStep S (p.1, p.2 + w) (q.1, q.2 + w) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel
lemma sr_cylReach_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    τ.CylReach S (p.1, p.2 + w) (q.1, q.2 + w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (sr_cylStep_shift w hst)
lemma sr_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    rewrite [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sr_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))
lemma sr_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
  apply VFCurve.cut_φ_of_ne
  intro j
  constructor
  · intro h
    apply hz (j - 1)
    rw [← S.face_α_inC j, ← h, M.α_α']
  · intro h
    apply hz j
    rw [← S.face_α_outC j, ← h, M.α_α']
lemma sr_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sr_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx
theorem sr_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sr_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sr_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, sr_cover_face_pow, h1])
          (by rw [sr_cover_φ_pow_fst, sr_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (sr_cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push_neg at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
      sr_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sr_eq_of_cover_face_eq (by rw [sr_cover_face_pow, h1]) (by rw [sr_cover_φ_pow_fst, hm])
    rwa [heq] at hr
lemma sr_reachable_of_cylStep {p q : D × ℤ × ℤ} (h : τ.CylStep S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  rcases eq_or_ne (τ.sface S p) (τ.sface S q) with he | he
  · rw [he]
  · apply SimpleGraph.Adj.reachable
    show τ.SAdj S _ _
    refine ⟨he, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨p, (S.cut.σ p.1, p.2), ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩,
        Or.inl rfl, Or.inl rfl⟩
    · exact ⟨p, p, ⟨rfl, Perm.SameCycle.refl _ _⟩, Or.inl rfl, Or.inr rfl⟩
lemma sr_reachable_of_cylReach {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    (τ.stripGraph S).Reachable (τ.sface S p) (τ.sface S q) := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hst ih => exact ih.trans (sr_reachable_of_cylStep hst)
lemma sr_lstep (hS : S.IsSimple) (k : ℤ)
    (hsucc : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  rw [sr_sIdx_succ k]
  generalize sIdx n k = i at hsucc ⊢
  have hface : τ.sface S (τ.cover.α (S.outC i, τ.sPos S k)) =
      τ.sface S (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)) := by
    refine Prod.ext ?_ ?_
    · show τ.cover.face _ = τ.cover.face _
      rw [sr_cover_face_eq_iff hG]
      refine ⟨?_, ?_⟩
      · show M.face (M.α (S.outC i)) = M.cornerFace (S.inC (i + 1))
        rw [← S.same_face, M.cornerFace_eq]
      · show (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i)) =
          τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1)))
        rw [hsucc, sr_segDisp_eq hG i]
        have := hG (M.α (S.outC i))
        rw [M.φ_apply, M.α_α', τ.ω_α] at this
        rw [this]
        abel
    · show S.cut.face (M.α (S.outC i)) = S.cut.face (M.σ (S.inC (i + 1)))
      rw [← VFCurve.cut_σ_outC hS (i + 1)]
      show S.cut.face (S.cut.α (S.outC i)) = S.cut.cornerFace (S.outC (i + 1))
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS i (i + 1)]
  refine (sr_cylReach_of_sface_eq hS hface).trans
    ((sr_cylReach_of_sameSV (p := (M.σ (S.inC (i + 1)), τ.sPos S (k + 1)))
      (q := (S.outC (i + 1), τ.sPos S (k + 1))) ⟨rfl, ?_⟩).tail
      (Or.inr rfl))
  show S.cut.σ.SameCycle (M.σ (S.inC (i + 1))) (S.outC (i + 1))
  rw [← VFCurve.cut_σ_outC hS (i + 1)]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm
lemma sr_cylReach_lgap (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k)) (k : ℤ) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.trans (sr_lstep hS i (hsucc i))
  | pred i ih =>
    have := sr_lstep (τ := τ) hS (-(i : ℤ) - 1) (hsucc _)
    rw [sub_add_cancel] at this
    exact ih.trans (sr_cylReach_symm this)
lemma sr_cylReach_base_shift (hS : S.IsSimple)
    (hsucc : ∀ k : ℤ, τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k))
    (hadd : τ.sPos S (0 + (n + 1)) = τ.sPos S 0 + τ.curveCls S) :
    τ.CylReach S (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0))
      ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
        (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) := by
  have h := sr_cylReach_lgap (τ := τ) hS hsucc (0 + (n + 1))
  rw [sr_sIdx_add, hadd] at h
  have e : ((τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).1,
      (τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)).2 + τ.curveCls S) =
      τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0 + τ.curveCls S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    abel
  rw [e]
  exact h
lemma sr_cylReach_zsmul_of {b : D × ℤ × ℤ} {w : ℤ × ℤ} (hb : τ.CylReach S b (b.1, b.2 + w))
    (k : ℤ) : τ.CylReach S b (b.1, b.2 + k • w) := by
  have hstep : ∀ x : ℤ × ℤ, τ.CylReach S (b.1, x) (b.1, x + w) := by
    intro x
    have := sr_cylReach_shift (τ := τ) (S := S) (x - b.2) hb
    have e1 : (b.1, b.2 + (x - b.2)) = (b.1, x) := by
      simp only [Prod.mk.injEq, true_and]; abel
    have e2 : ((b.1, b.2 + w).1, (b.1, b.2 + w).2 + (x - b.2)) = (b.1, x + w) := by
      simp only [Prod.mk.injEq, true_and]; abel
    rwa [e1, e2] at this
  induction k using Int.induction_on with
  | zero =>
    rewrite [zero_smul, add_zero]
    exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine ih.trans ?_
    rw [add_smul, one_smul, ← add_assoc]
    exact hstep _
  | pred i ih =>
    rw [sub_smul, one_smul]
    refine ih.trans (sr_cylReach_symm ?_)
    have e : b.2 + (-(i : ℤ) • w - w) + w = b.2 + -(i : ℤ) • w := by
      rw [add_assoc, sub_add_cancel]
    have := hstep (b.2 + (-(i : ℤ) • w - w))
    rwa [e] at this
lemma sr_eq_smul_of_det {a Γ w : ℤ × ℤ} (ha : det a Γ = 1) (hw : det w Γ = 0) :
    w = det a w • Γ := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  obtain ⟨w1, w2⟩ := w
  simp only [det] at ha hw ⊢
  refine Prod.ext ?_ ?_
  · show w1 = (a1 * w2 - a2 * w1) * g1
    linear_combination (-w1) * ha + a1 * hw
  · show w2 = (a1 * w2 - a2 * w1) * g2
    linear_combination (-w2) * ha + a2 * hw
end GNW.CMap.TorusCoords
end

-- === MOD 200: GNW.TorusStripReach ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)
public noncomputable def sBase : D × ℤ × ℤ := τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)
lemma sface_sBase : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl
public def InStripD (p : D × ℤ × ℤ) : Prop := τ.CylReach S (τ.sBase S) p
variable {τ S}
lemma cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p :=
  sr_cylReach_symm h
lemma cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q :=
  sr_cylReach_of_sameSV h
lemma InStripD.cylReach {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (h : τ.CylReach S p q) :
    τ.InStripD S q :=
  Relation.ReflTransGen.trans hp h
lemma InStripD.α {p : D × ℤ × ℤ} (hp : τ.InStripD S p) : τ.InStripD S (τ.cover.α p) :=
  Relation.ReflTransGen.tail hp (Or.inr rfl)
lemma InStripD.inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) :
    τ.InStrip S (τ.sface S p) :=
  sr_reachable_of_cylReach hp
theorem inStrip_iff (hS : S.IsSimple) (X : τ.SFace S) :
    τ.InStrip S X ↔ ∃ p, τ.InStripD S p ∧ τ.sface S p = X := by
  constructor
  · intro hX
    have hX' : Relation.ReflTransGen (τ.stripGraph S).Adj (τ.lGap S 0) X :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).1 hX
    clear hX
    induction hX' with
    | refl => exact ⟨τ.sBase S, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨-, p', q', hpq', hX', hY'⟩ := hadj
      have hp' : τ.InStripD S p' := by
        rcases hX' with h | h
        · exact hp.cylReach (sr_cylReach_of_sface_eq hS h)
        · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS h)).α
          rwa [τ.cover.α_α] at h1
      have hq' := hp'.cylReach (cylReach_of_sameSV hpq')
      rcases hY' with h | h
      · exact ⟨q', hq', h.symm⟩
      · exact ⟨τ.cover.α q', hq'.α, h.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp.inStrip hS
theorem InStripD.shift (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) (k : ℤ) :
    τ.InStripD S (p.1, p.2 + k • τ.curveCls S) := by
  have h1 : τ.CylReach S (τ.sBase S) ((τ.sBase S).1, (τ.sBase S).2 + k • τ.curveCls S) :=
    sr_cylReach_zsmul_of (sr_cylReach_base_shift hS (τ.sPos_succ S) (τ.sPos_add S 0)) k
  exact Relation.ReflTransGen.trans h1 (sr_cylReach_shift _ hp)
theorem InStripD.eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (hq : τ.InStripD S q) (hpq : p.1 = q.1) :
    ∃ k : ℤ, q.2 = p.2 + k • τ.curveCls S := by
  have hr : τ.CylReach S p q := Relation.ReflTransGen.trans (cylReach_symm hp) hq
  have h0 : det (q.2 - p.2) (τ.curveCls S) = 0 := by
    exact cylReach_same_dart hτ hZ hS h₁ h₂ hdet hr hpq
  refine ⟨det a (q.2 - p.2), ?_⟩
  rw [← sr_eq_smul_of_det ha h0]
  abel
theorem inStrip_sface_eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {X Y : τ.SFace S} (hX : τ.InStrip S X) (hY : τ.InStrip S Y) (hXY : X.2 = Y.2)
    (hin : X.2 ≠ S.cut.cornerFace (S.inC 0)) (hout : X.2 ≠ S.cut.cornerFace (S.outC 0)) :
    ∃ k : ℤ, Y = τ.sshift S (k • τ.curveCls S) X := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨q, hq, rfl⟩ := (inStrip_iff hS Y).1 hY
  have hXY' : S.cut.face p.1 = S.cut.face q.1 := hXY
  have hnv : ∀ i, M.face p.1 ≠ S.face i := by
    intro i hi
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact hin h
    · exact hout h
  have hMf : M.face p.1 = M.face q.1 := (VFCurve.cut_face_eq_iff_of_not_mem hnv q.1).1 hXY'
  obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
  have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
    sr_cut_φ_of_not_mem fun i hi => hnv i (by
      rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
  have hr1 : ((τ.cover.φ ^ m) p).1 = q.1 := by rw [sr_cover_φ_pow_fst, hm]
  obtain ⟨k, hk⟩ := InStripD.eq_shift hτ hZ hS h₁ h₂ hdet ha (hp.cylReach hr) hq hr1
  refine ⟨k, ?_⟩
  have hq_eq : q = shift (k • τ.curveCls S) ((τ.cover.φ ^ m) p) := Prod.ext hr1.symm hk
  show (τ.cover.face q, S.cut.face q.1) =
    (τ.shiftFace (k • τ.curveCls S) (τ.cover.face p), S.cut.face p.1)
  rw [← hXY', hq_eq, ← shiftFace_face, sr_cover_face_pow]
end GNW.CMap.TorusCoords
end

-- === MOD 201: GNW.TorusFiveRedBlueLift ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
lemma rbl_sum_ω (τ : M.TorusCoords) : ∑ d, τ.ω d = 0 := by
  have h : ∑ d, τ.ω d = ∑ d, τ.ω (M.α d) := (Equiv.sum_comp M.α _).symm
  simp only [τ.ω_α, Finset.sum_neg_distrib] at h
  ext
  · have := congrArg Prod.fst h
    simp only [Prod.fst_neg] at this
    simp only [Prod.fst_zero]
    linarith
  · have := congrArg Prod.snd h
    simp only [Prod.snd_neg] at this
    simp only [Prod.snd_zero]
    linarith
namespace CylArc
variable (CA : CylArc S)
public structure DPos (τ : M.TorusCoords) where
  P : CA.disc.Vertex → ℤ × ℤ
  hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d)
variable {CA}
namespace DPos
variable {τ : M.TorusCoords} (L : CA.DPos τ)
public def pt (d : D) : D × ℤ × ℤ := (d, L.P (CA.disc.vert d))
lemma pt_fst (d : D) : (L.pt d).1 = d := rfl
lemma P_head (d : D) : L.P (CA.disc.vert (M.α d)) = L.P (CA.disc.vert d) + τ.ω d := by
  have h := L.hP d
  have e : CA.disc.head d = CA.disc.vert (M.α d) := rfl
  rw [e] at h
  rw [h]; abel
lemma cover_α_pt (d : D) : τ.cover.α (L.pt d) = L.pt (M.α d) := by
  rw [τ.cover_α_apply]
  simp only [pt]
  rw [L.P_head]
lemma pt_of_vert {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') : (L.pt d).2 = (L.pt d').2 := by
  simp only [pt, h]
lemma sameSV {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') :
    TorusCoords.SameSV S (L.pt d) (L.pt d') :=
  ⟨L.pt_of_vert h, S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc)
    ((CA.disc.vert_eq_iff _ _).1 h)⟩
public def shift (w : ℤ × ℤ) : CA.DPos τ where
  P v := L.P v + w
  hP d := by rw [L.hP d]; abel
lemma shift_pt (w : ℤ × ℤ) (d : D) : (L.shift w).pt d = (d, L.P (CA.disc.vert d) + w) := rfl
theorem inStripD_pt (hZ : S.cut.IsSphere) {d₀ : D} (h₀ : τ.InStripD S (L.pt d₀)) (d : D) :
    τ.InStripD S (L.pt d) := by
  have hc := (CA.disc_isSphere hZ).1 d₀ d
  induction hc with
  | refl => exact h₀
  | tail _ hxy ih =>
    rename_i x y _
    rcases hxy with rfl | rfl
    · exact ih.cylReach (TorusCoords.cylReach_of_sameSV (L.sameSV (CA.disc.vert_σ x).symm))
    · have := ih.α
      rwa [L.cover_α_pt] at this
end DPos
theorem exists_dPos (CD : CylDisc CA) (hZ : S.cut.IsSphere) (τ : M.TorusCoords) :
    Nonempty (CA.DPos τ) := by
  classical
  have hF : ∀ F : CA.disc.Face, F ≠ CD.B →
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F hFB
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective F
    have hz : CA.disc.face z ≠ CD.B := hFB
    have e : Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z) =
        Finset.univ.filter (fun d => M.face d = M.face z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact CD.face z hz w
    show ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = CA.disc.face z), τ.ω d = 0
    rw [e]
    exact τ.ω_face (M.face z)
  have hall : ∀ F : CA.disc.Face,
      ∑ d ∈ Finset.univ.filter (fun d => CA.disc.face d = F), τ.ω d = 0 := by
    intro F
    by_cases hFB : F = CD.B
    · subst hFB
      have : Fintype CA.disc.Face := Fintype.ofFinite _
      have h1 := Finset.sum_fiberwise (Finset.univ : Finset D) CA.disc.face τ.ω
      rw [rbl_sum_ω τ, Finset.sum_eq_single CD.B (fun F _ hFne => hF F hFne)
        (fun h => absurd (Finset.mem_univ _) h)] at h1
      exact h1
    · exact hF F hFB
  obtain ⟨P, hP⟩ := (CA.disc_isSphere hZ).exists_vertexPotential₂ τ.ω (fun d => τ.ω_α d) hall
  exact ⟨⟨P, hP⟩⟩
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma cutCorner_mem (hS : S.IsSimple) {x : D}
    (hx : (∃ i, x = S.inC i ∨ x = S.outC i) ∨ ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k) :
    ∃ j, CD.c j = x := by
  obtain ⟨-, hE2, hE2', -, -⟩ := CD.order hS
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact (hE2' i).1
  · exact (hE2' i).2
  · exact (hE2 k).1
  · exact (hE2 k).2
lemma cut_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : S.cut.σ x = M.σ x :=
  VFCurve.cut_σ_of_ne fun i =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inl ⟨i, Or.inr h⟩); hx j hj⟩
lemma disc_σ_eq (hS : S.IsSimple) {x : D} (hx : ∀ j, CD.c j ≠ x) : CA.disc.σ x = M.σ x := by
  have h1 : CA.disc.σ x = S.cut.σ x := VFArc.cut_σ_of_ne (A := CA.arc) fun k =>
    ⟨fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inl h⟩); hx j hj,
     fun h => let ⟨j, hj⟩ := CD.cutCorner_mem hS (Or.inr ⟨k, Or.inr h⟩); hx j hj⟩
  rw [h1, CD.cut_σ_eq hS hx]
variable {τ : M.TorusCoords} (L : CA.DPos τ)
lemma sface_pt_φ (hS : S.IsSimple) {x : D} (hx : ∀ j, x ≠ M.α (CD.c j)) :
    τ.sface S (L.pt (CA.disc.φ x)) = τ.sface S (L.pt x) := by
  have hαx : ∀ j, CD.c j ≠ M.α x := fun j h => hx j (by rw [h, M.α_α'])
  have h1 : CA.disc.σ (M.α x) = M.σ (M.α x) := CD.disc_σ_eq hS hαx
  have h2 : S.cut.σ (M.α x) = M.σ (M.α x) := CD.cut_σ_eq hS hαx
  have hφ : CA.disc.φ x = M.φ x := by
    rw [φ_apply, φ_apply]
    exact h1
  have hpt : L.pt (CA.disc.φ x) = τ.cover.φ (L.pt x) := by
    rw [τ.cover_φ_apply]
    simp only [CylArc.DPos.pt]
    rw [hφ]
    congr 1
    have e : CA.disc.vert (M.φ x) = CA.disc.vert (M.α x) := by
      rw [← hφ, φ_apply]
      exact CA.disc.vert_σ _
    rw [e, L.P_head]
  rw [hpt]
  show (τ.cover.face (τ.cover.φ (L.pt x)), S.cut.face (τ.cover.φ (L.pt x)).1) =
    (τ.cover.face (L.pt x), S.cut.face (L.pt x).1)
  rw [τ.cover.face_φ]
  congr 1
  have e : (τ.cover.φ (L.pt x)).1 = S.cut.φ x := by
    rw [τ.cover_φ_apply, φ_apply]
    show M.φ x = S.cut.σ (M.α x)
    rw [h2]; rfl
  rw [e, S.cut.face_φ]
  rfl
lemma sface_pt_firstHitAt (hS : S.IsSimple) {x : D} {j : Fin (CD.m' + 1)} {nn : ℕ}
    (h : CA.disc.FirstHitAt CD.c x j nn) :
    τ.sface S (L.pt (M.α (CD.c j))) = τ.sface S (L.pt x) := by
  obtain ⟨hend, hmin⟩ := h
  have key : ∀ k ≤ nn, τ.sface S (L.pt ((CA.disc.φ ^ k) x)) = τ.sface S (L.pt x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, CD.sface_pt_φ L hS (fun j' => hmin k (by omega) j')]
      exact ih (by omega)
  have := key nn le_rfl
  rw [hend] at this
  exact this
public noncomputable def liftD : D ⊕ (Fin (CD.m' + 1) × Bool) → τ.SFace S
  | Sum.inl d => τ.sface S (L.pt d)
  | Sum.inr (i, false) => τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1))))
  | Sum.inr (i, true) => τ.sface S (L.pt (CA.disc.σ (CD.c i)))
lemma liftD_φ (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.liftD L ((CA.disc.addApex CD.m' CD.c).φ y) = CD.liftD L y := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ i, d = M.α (CD.c i)
    · obtain ⟨i, rfl⟩ := hd
      rw [show M.α (CD.c i) = CA.disc.α (CD.c i) from rfl, addApex_φ_inl_αc CA.disc hc i]
      show τ.sface S (L.pt (CA.disc.σ (CD.c (i - 1)))) = τ.sface S (L.pt (M.α (CD.c i)))
      obtain ⟨nn, hnn⟩ := CD.hseg (i - 1)
      rw [sub_add_cancel] at hnn
      exact (CD.sface_pt_firstHitAt L hS hnn).symm
    · push_neg at hd
      rw [addApex_φ_inl_of CA.disc (fun i h => hd i h)]
      exact CD.sface_pt_φ L hS hd
  · rw [addApex_φ_inr_false CA.disc]
    rfl
  · rw [addApex_φ_inr_true CA.disc hc]
    rfl
public noncomputable def faceLift (hS : S.IsSimple) : (CA.disc.addApex CD.m' CD.c).Face → τ.SFace S :=
  Quotient.lift (CD.liftD L) (fun _ _ hab => TorusCoords.strip_sameCycle_inv (CD.liftD_φ L hS) hab)
lemma faceLift_face (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).face y) = CD.liftD L y := rfl
lemma faceLift_corner (hS : S.IsSimple) (y : D ⊕ (Fin (CD.m' + 1) × Bool))
    (hy : (CA.disc.addApex CD.m' CD.c).vert y ≠ CA.disc.apexVertex CD.m' CD.c) :
    ∃ x : D, (CA.disc.addApex CD.m' CD.c).vert y = CA.disc.apexIncl CD.c (CA.disc.vert x) ∧
      τ.SAt S (CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace y)) (L.pt x) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  rcases y with d | ⟨i, _ | _⟩
  · refine ⟨d, addApex_vert_inl CA.disc hc d, Or.inr ?_⟩
    rw [cornerFace_eq, addApex_α_inl, faceLift_face]
    show τ.sface S (L.pt (M.α d)) = τ.sface S (τ.cover.α (L.pt d))
    rw [L.cover_α_pt]
  · refine ⟨CA.disc.σ (CD.c i), ?_, Or.inl ?_⟩
    · rw [addApex_vert_inr_false CA.disc hc, addApex_vert_inl CA.disc hc, CA.disc.vert_σ]
    · rw [cornerFace, addApex_σ_inr_false CA.disc hc, faceLift_face]
      rfl
  · exact absurd (addApex_vert_inr_true CA.disc i) hy
theorem faceLift_adj (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (h : (CD.K hMs hZ).faceGraph.Adj F F') :
    CD.faceLift L hS F = CD.faceLift L hS F' ∨
      (τ.stripGraph S).Adj (CD.faceLift L hS F) (CD.faceLift L hS F') := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  obtain ⟨-, c₁, c₂, hv, hω, rfl, rfl⟩ := h
  have hω₁ : (CA.disc.addApex CD.m' CD.c).vert c₁ ≠ CA.disc.apexVertex CD.m' CD.c := hω
  have hω₂ : (CA.disc.addApex CD.m' CD.c).vert c₂ ≠ CA.disc.apexVertex CD.m' CD.c := by
    rw [← hv]; exact hω
  obtain ⟨x₁, hx₁, hX₁⟩ := CD.faceLift_corner L hS c₁ hω₁
  obtain ⟨x₂, hx₂, hX₂⟩ := CD.faceLift_corner L hS c₂ hω₂
  have hxx : CA.disc.vert x₁ = CA.disc.vert x₂ :=
    CA.disc.apexIncl_injective hc (hx₁.symm.trans (hv.trans hx₂))
  by_cases heq : CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₁) =
      CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace c₂)
  · exact Or.inl heq
  · exact Or.inr ⟨heq, L.pt x₁, L.pt x₂, L.sameSV hxx, hX₁, hX₂⟩
theorem exists_strip_walk (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    {F F' : (CA.disc.addApex CD.m' CD.c).Face} (w : (CD.K hMs hZ).faceGraph.Walk F F') :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | cons hadj _ ih =>
    obtain ⟨w', hw'⟩ := ih
    rcases CD.faceLift_adj L hS hMs hZ hadj with heq | hadj'
    · refine ⟨w'.copy heq.symm rfl, ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]
      omega
    · refine ⟨SimpleGraph.Walk.cons hadj' w', ?_⟩
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
      omega
theorem exists_strip_walk_faceDist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (F F' : (CA.disc.addApex CD.m' CD.c).Face) :
    ∃ w' : (τ.stripGraph S).Walk (CD.faceLift L hS F) (CD.faceLift L hS F'),
      w'.length ≤ (CD.K hMs hZ).faceDist F F' := by
  obtain ⟨w, hw⟩ := (CD.K hMs hZ).faceGraph_connected.exists_walk_length_eq_dist F F'
  obtain ⟨w', hw'⟩ := CD.exists_strip_walk L hS hMs hZ w
  exact ⟨w', hw'.trans (le_of_eq hw)⟩
theorem faceLift_gap (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (L.pt (CA.disc.σ (CD.c (-j - 1)))) := by
  show CD.faceLift L hS ((CA.disc.addApex CD.m' CD.c).cornerFace
    ((CA.disc.apexDisc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg).tDart j)) = _
  rw [apexDisc_cornerFace_tDart, faceLift_face]
  rfl
theorem faceLift_gap' (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (j : Fin (CD.m' + 1)) :
    CD.faceLift L hS ((CD.K hMs hZ).gap j) = τ.sface S (τ.cover.α (L.pt (CD.c (-j)))) := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have e1 : (CD.K hMs hZ).gap j = (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) :=
    apexDisc_cornerFace_tDart CA.disc (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have e2 : (CA.disc.addApex CD.m' CD.c).face (Sum.inr (-j - 1, true)) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-j)))) := by
    have h1 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inr (-j, false))
    rw [addApex_φ_inr_false CA.disc] at h1
    have h2 := (CA.disc.addApex CD.m' CD.c).face_φ (Sum.inl (M.α (CD.c (-j))))
    rw [show M.α (CD.c (-j)) = CA.disc.α (CD.c (-j)) from rfl, addApex_φ_inl_αc CA.disc hc] at h2
    rw [h1]
    exact h2
  rw [e1, e2, faceLift_face]
  show τ.sface S (L.pt (M.α (CD.c (-j)))) = _
  rw [L.cover_α_pt]
end CylDisc
end GNW.CMap
end

-- === MOD 202: GNW.TorusFiveRedBlueCyl ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
section CylPot
variable {τ : M.TorusCoords}
theorem rbc_cylPot (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) :
    ∃ g : S.cut.Face → ℤ,
      (∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x))) ∧
      g S.hOut - g S.hIn = d := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push_neg at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  refine ⟨g, fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x))), ?_⟩
  have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
  have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
    rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
    unfold TorusCoords.pairN
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
  rw [hpAB, hd] at hpair
  have hC : τ.curveCls S ≠ 0 := by
    intro h
    rw [h] at hSN
    simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
    omega
  have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
      τ.curveCls S = 0 := by
    rw [sub_smul, hpair, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
    linarith
  · exact absurd h hC
theorem rbc_bL (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d)
    (CA : CylArc S) (hpos : CA.APos A) : CA.bL = S.hIn := by
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨g, hgc, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB hd
  have hmono : ∀ k : Fin (CA.m + 1),
      g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
    | succ i ih =>
      have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
      rw [← CA.arc.same_face i] at h2
      linarith
  have hLR : g CA.bL ≤ g CA.bR := by
    have h := hmono (Fin.last CA.m)
    rwa [CA.arc.start, CA.arc.stop] at h
  rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
  · exfalso
    rw [hL, hR] at hLR
    linarith
  · exact hL
end CylPot
namespace TorusCoords
variable {τ : M.TorusCoords}
lemma rbc_face_σ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (w : D) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ w, z)) = ψ (τ.cover.face (w, z)) + M.flow C w := by
  have h := hC.rot (M.σ.symm w, z)
  simp only [Equiv.apply_symm_apply] at h
  have e1 : τ.cover.cornerFace (w, z) = τ.cover.face (M.σ w, z) := rfl
  have e2 : τ.cover.cornerFace (M.σ.symm w, z) = τ.cover.face (w, z) := by
    show τ.cover.face (τ.cover.σ (M.σ.symm w, z)) = _
    rw [cover_σ_apply, Equiv.apply_symm_apply]
  rw [e1, e2] at h
  exact h
lemma rbc_face_α {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (p : D × ℤ × ℤ) :
    ψ (τ.cover.face (τ.cover.α p)) = ψ (τ.cover.face p) + M.flow C p.1 := by
  rw [← τ.cover.cornerFace_eq]
  show ψ (τ.cover.face (τ.cover.σ p)) = _
  rw [cover_σ_apply]
  exact rbc_face_σ hC p.1 p.2
lemma rbc_sector {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross S C) (i : Fin (n + 1)) (z : ℤ × ℤ) :
    ψ (τ.cover.face (M.σ (S.outC i), z)) = ψ (τ.cover.face (M.σ (S.inC i), z)) + 1 := by
  rw [← S.pow_sectorLen i]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen i) (S.inC i), z)) =
      ψ (τ.cover.cornerFace (S.inC i, z)) +
      ∑ j ∈ Finset.range (S.sectorLen i), M.flow C ((M.σ ^ (j + 1)) (S.inC i)) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, z)))
      (h := M.flow C) (fun c => hC.rot (c, z)) _ _
  rw [← S.sum_sector (M.flow C) i, hpos i] at hP
  exact hP
variable {A B : Finset D} {ψA ψB : τ.cover.Face → ℤ} {g : S.cut.Face → ℤ}
public def rbcG (ψA ψB : τ.cover.Face → ℤ) (g : S.cut.Face → ℤ) (p : D × ℤ × ℤ) : ℤ :=
  ψA (τ.cover.face p) - ψB (τ.cover.face p) - g (S.cut.face p.1)
lemma rbcG_α (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (p : D × ℤ × ℤ) : rbcG (S := S) ψA ψB g (τ.cover.α p) = rbcG (S := S) ψA ψB g p := by
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + (M.flow A x - M.flow B x) :=
    (facePot_iff g (fun x => M.flow A x - M.flow B x)).1 hg
  unfold rbcG
  rw [rbc_face_α hA, rbc_face_α hB, cover_α_apply, hg2]
  ring
lemma rbcG_σ (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (x : D) (z : ℤ × ℤ) :
    rbcG (S := S) ψA ψB g (S.cut.σ x, z) = rbcG (S := S) ψA ψB g (x, z) := by
  have hg' : ∀ w, g (S.cut.face (S.cut.σ w)) = g (S.cut.face w) + (M.flow A w - M.flow B w) := by
    intro w
    have h := hg (S.cut.σ.symm w)
    rw [Equiv.apply_symm_apply] at h
    have e1 : S.cut.cornerFace w = S.cut.face (S.cut.σ w) := rfl
    have e2 : S.cut.cornerFace (S.cut.σ.symm w) = S.cut.face w := by
      show S.cut.face (S.cut.σ (S.cut.σ.symm w)) = _
      rw [Equiv.apply_symm_apply]
    rw [e1, e2] at h
    exact h
  unfold rbcG
  rw [hg']
  by_cases hx : ∃ i, x = S.inC i ∨ x = S.outC i
  · obtain ⟨i, rfl | rfl⟩ := hx
    · rw [VFCurve.cut_σ_inC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.inC i) z
      have hB1 := rbc_face_σ hB (S.inC i) z
      show ψA (τ.cover.face (M.σ (S.outC i), z)) - ψB (τ.cover.face (M.σ (S.outC i), z)) -
        (g (S.cut.face (S.inC i)) + (M.flow A (S.inC i) - M.flow B (S.inC i))) =
        ψA (τ.cover.face (S.inC i, z)) - ψB (τ.cover.face (S.inC i, z)) - g (S.cut.face (S.inC i))
      linarith
    · rw [VFCurve.cut_σ_outC hS]
      have hAs := rbc_sector hA hpA i z
      have hBs := rbc_sector hB hpB i z
      have hA1 := rbc_face_σ hA (S.outC i) z
      have hB1 := rbc_face_σ hB (S.outC i) z
      show ψA (τ.cover.face (M.σ (S.inC i), z)) - ψB (τ.cover.face (M.σ (S.inC i), z)) -
        (g (S.cut.face (S.outC i)) + (M.flow A (S.outC i) - M.flow B (S.outC i))) =
        ψA (τ.cover.face (S.outC i, z)) - ψB (τ.cover.face (S.outC i, z)) - g (S.cut.face (S.outC i))
      linarith
  · push_neg at hx
    rw [VFCurve.cut_σ_of_ne (fun i => hx i)]
    have hA1 := rbc_face_σ hA x z
    have hB1 := rbc_face_σ hB x z
    show ψA (τ.cover.face (M.σ x, z)) - ψB (τ.cover.face (M.σ x, z)) -
      (g (S.cut.face x) + (M.flow A x - M.flow B x)) =
      ψA (τ.cover.face (x, z)) - ψB (τ.cover.face (x, z)) - g (S.cut.face x)
    linarith
theorem rbcG_cylReach (hS : S.IsSimple) (hA : τ.IsHeight A ψA) (hB : τ.IsHeight B ψB)
    (hpA : PosCross S A) (hpB : PosCross S B)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) :
    rbcG (S := S) ψA ψB g q = rbcG (S := S) ψA ψB g p := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    rename_i y w _
    rcases hst with rfl | rfl
    · rw [rbcG_σ hS hA hB hpA hpB hg]; exact ih
    · rw [rbcG_α hA hB hg]; exact ih
end TorusCoords
end GNW.CMap
end

-- === MOD 203: GNW.TorusFiveRedBlueAlign ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace TorusCoords
variable {τ : M.TorusCoords}
lemma rba_sIdx_add_mul (k t : ℤ) : sIdx n (k + t * (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + t * (n + 1))
  have h2 := sIdx_val n k
  rw [Int.add_mul_emod_self_right] at h1
  exact_mod_cast h1.trans h2.symm
lemma rba_sIdx_fin (q : Fin (n + 1)) : sIdx n (q.val : ℤ) = q := by
  apply Fin.ext
  have h1 := sIdx_val n (q.val : ℤ)
  rw [Int.emod_eq_of_lt (by positivity) (by have := q.isLt; omega)] at h1
  exact_mod_cast h1
lemma rba_sPos_add_mul (k t : ℤ) :
    τ.sPos S (k + t * (n + 1)) = τ.sPos S k + t • τ.curveCls S := by
  unfold sPos
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  rw [Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hN, add_smul]
  abel
lemma rba_lGap_of_pos (k t : ℤ) :
    τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k + t • τ.curveCls S)) =
      τ.lGap S (k + t * (n + 1)) := by
  unfold lGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul]
lemma rba_rGap_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq, shiftFace_face]
    show τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = _
    rw [← τ.cover.cornerFace_eq]
    rfl
  · rw [rGap_snd hS]
    show S.cut.face (M.α (S.inC (sIdx n (k + 1)))) = S.cut.cornerFace (S.inC 0)
    rw [← VFCurve.cut_cornerFace_inC hS (sIdx n (k + 1)) 0]
    exact (S.cut.cornerFace_eq _).symm
lemma rba_rGap_shift (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S (T + t • τ.curveCls S) k = τ.rGap S T (k + t * (n + 1)) := by
  unfold rGap
  rw [rba_sIdx_add_mul, rba_sPos_add_mul,
    show τ.sPos S k + (T + t • τ.curveCls S) = τ.sPos S k + t • τ.curveCls S + T by abel]
lemma rba_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S k).1 = ψ (τ.lGap S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hC.lGap_succ hS hpos, ih]; ring
  | pred k ih =>
    have h := hC.lGap_succ hS hpos (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, ih] at h
    linarith
lemma rba_decomp {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    X = det X Γ • T + det T X • Γ := by
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-X.2) * h
end TorusCoords
public def copyVal (Kk e1 j : ℕ) : ℤ :=
  if j < Kk then 1 else if j < Kk + e1 then 0 else if j < 2 * Kk + e1 then -1 else 0
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma hHL {d : D} (hs : CA.Split d) (hH : CA.High d) (hL : CA.Low d) : False := by
  rcases hs with ⟨i, hi⟩ | ⟨k, hk⟩
  · exact hL.1 i hi (hH.1 i hi)
  · exact hL.2 k hk (hH.2 k hk)
theorem copy_flow {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), M.flow A y =
      copyVal CD.Kk CD.e1 j.val := by
  classical
  have hsplit : CA.Split (CD.c (-j)) := CD.term_split _
  obtain ⟨dp, hdpA, hdpv⟩ : ∃ dp ∈ A, M.vert dp = M.vert (CD.c (-j)) := by
    rcases hsplit with ⟨i, hi⟩ | ⟨k, hk⟩
    · obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
      exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans hi.symm⟩
    · have hvk : M.vert (CD.c (-j)) = M.vert (CA.arc.inC k) := VFCurve.vert_eq_of_cut_vert_eq hk
      by_cases hS0 : ∃ i, M.vert (CA.arc.inC k) = S.vertex i
      · obtain ⟨i, hi⟩ := hS0
        obtain ⟨⟨d, hdA, hds⟩, -, -⟩ := TorusCoords.tight_local hτ hA S hSN i
        exact ⟨d, hdA, (VFCurve.mem_sector_vert hds).trans (hi.symm.trans hvk.symm)⟩
      · push_neg at hS0
        obtain ⟨d, hdA, hdv⟩ := hpos.2.2 k hS0
        exact ⟨d, hdA, VFCurve.vert_eq_of_cut_vert_eq (hdv.trans hk.symm)⟩
  obtain ⟨e, heA, hev⟩ : ∃ e ∈ A, M.head e = M.vert (CD.c (-j)) :=
    (hA.exists_head_iff _).2 ⟨dp, hdpA, hdpv⟩
  have hHdp : CA.High dp :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.1 dp hdpA hi,
     fun k hk => hpos.1 k dp hdpA hk⟩
  have hLe : CA.Low (M.α e) :=
    ⟨fun i hi => (TorusCoords.tight_local hτ hA S hSN i).2.2 e heA hi,
     fun k hk => hpos.2.1 k e heA hk⟩
  have hsdp : CA.Split dp := (CA.split_iff_of_vert_eq hdpv).2 hsplit
  have hse : CA.Split (M.α e) := (CA.split_iff_of_vert_eq hev).2 hsplit
  have hflow : ∀ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
      M.flow A y = (if y = dp then 1 else 0) - (if y = M.α e then 1 else 0) := by
    intro y hy
    have hyv : M.vert y = M.vert (CD.c (-j)) :=
      CA.vert_eq_of_disc_vert_eq (Finset.mem_filter.1 hy).2
    unfold CMap.flow
    congr 1
    · by_cases h : y = dp
      · rw [if_pos (h ▸ hdpA), if_pos h]
      · rw [if_neg h, if_neg]
        intro hyA
        exact h (hA.out_unique hyA hdpA (hyv.trans hdpv.symm))
    · by_cases h : y = M.α e
      · rw [if_pos (by rw [h, M.α_α']; exact heA), if_pos h]
      · rw [if_neg h, if_neg]
        intro hyA
        apply h
        have := hA.in_unique hyA heA (by
          show M.vert (M.α (M.α y)) = M.head e
          rw [M.α_α', hyv, hev])
        rw [← this, M.α_α']
  rw [Finset.sum_congr rfl hflow, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold copyVal
  by_cases h1 : j.val < CD.Kk
  · rw [if_pos h1, if_pos (CD.high_all j h1 dp hdpv hHdp), if_neg]
    · norm_num
    · intro hin
      exact hHL hse (CD.high j h1 _ hin) hLe
  rw [if_neg h1]
  by_cases h2 : j.val < CD.Kk + CD.e1
  · rw [if_pos h2, if_neg, if_neg]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inl ⟨by omega, h2⟩) _ hin).1 hHdp
  rw [if_neg h2]
  by_cases h3 : j.val < 2 * CD.Kk + CD.e1
  · rw [if_pos h3, if_neg, if_pos (CD.low_all j (by omega) h3 (M.α e) hev hLe)]
    · norm_num
    · intro hin
      exact hHL hsdp hHdp (CD.low j (by omega) h3 _ hin)
  · rw [if_neg h3, if_neg, if_neg]
    · norm_num
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).2 hLe
    · intro hin
      exact (CD.mixed j (Or.inr (by omega)) _ hin).1 hHdp
variable {τ : M.TorusCoords}
lemma sum_copy_σ (j : Fin (CD.m' + 1)) (f : D → ℤ) :
    ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f (CA.disc.σ y) =
      ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))), f y := by
  refine Finset.sum_nbij' (CA.disc.σ) (CA.disc.σ.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [CA.disc.vert_σ]; exact ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have := CA.disc.vert_σ (CA.disc.σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]; exact ha
  · intro a _; simp
  · intro a _; simp
theorem height_step (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {A : Finset D}
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) (j : Fin (CD.m' + 1)) :
    ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 =
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (j - 1 : Fin (CD.m' + 1)))).1 +
        ∑ y ∈ Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))),
          M.flow A y := by
  classical
  have hcv := CD.hcv
  rw [CD.faceLift_gap' L hS hMs hZ j, CD.faceLift_gap L hS hMs hZ (j - 1),
    show -(j - 1) - 1 = -j by rw [neg_sub, sub_sub_cancel_left]]
  set z := L.P (CA.disc.vert (CD.c (-j))) with hz
  set x₀ := CA.disc.σ (CD.c (-j)) with hx₀
  have hpt0 : L.pt x₀ = (x₀, z) := by
    show (x₀, L.P (CA.disc.vert x₀)) = (x₀, z)
    rw [hx₀, CA.disc.vert_σ]
  have hptc : L.pt (CD.c (-j)) = (CD.c (-j), z) := rfl
  rw [hpt0, hptc]
  show ψ (τ.cover.face (τ.cover.α (CD.c (-j), z))) = ψ (τ.cover.face (x₀, z)) + _
  rw [← τ.cover.cornerFace_eq]
  set H : D → ℤ := fun y => ψ (τ.cover.cornerFace (y, z)) with hH
  have hHσ : ∀ y, H (M.σ y) = H y + M.flow A (M.σ y) := fun y => hψ.rot (y, z)
  set C := Finset.univ.filter (fun y => CA.disc.vert y = CA.disc.vert (CD.c (-j))) with hC
  have hcC : CD.c (-j) ∈ C := by simp [hC]
  have hterm : ∀ y ∈ C, y ≠ CD.c (-j) →
      H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y) = 0 := by
    intro y hy hne
    have hnot : ∀ i, CD.c i ≠ y := by
      intro i hi
      apply hne
      have h1 : CA.disc.vert (CD.c i) = CA.disc.vert (CD.c (-j)) := by
        rw [hi]; exact (Finset.mem_filter.1 hy).2
      have := hcv h1
      rw [← hi, this]
    rw [CD.disc_σ_eq hS hnot, hHσ]
    ring
  have hsum := Finset.sum_eq_single_of_mem (CD.c (-j)) hcC hterm
  have e1 : ∑ y ∈ C, (H (CA.disc.σ y) - H y - M.flow A (CA.disc.σ y)) =
      -∑ y ∈ C, M.flow A y := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, CD.sum_copy_σ j H, CD.sum_copy_σ j]
    ring
  rw [e1] at hsum
  have hx0 : H x₀ = ψ (τ.cover.face (x₀, z)) + M.flow A x₀ := by
    show ψ (τ.cover.face (τ.cover.σ (x₀, z))) = _
    rw [TorusCoords.cover_σ_apply]
    exact TorusCoords.rbc_face_σ hψ x₀ z
  show H (CD.c (-j)) = _
  rw [← hx₀] at hsum
  linarith
lemma stripVal_step {Kk e1 e2 m' : ℕ} (hn : m' + 1 = 2 * Kk + e1 + e2) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (_hK : 1 ≤ Kk) {t : ℕ} (ht : t + 1 ≤ m') :
    stripVal Kk e1 (t + 1) = stripVal Kk e1 t + copyVal Kk e1 (t + 1) := by
  unfold stripVal copyVal
  split_ifs <;> push_cast <;> omega
theorem height_gap {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (L : CA.DPos τ) :
    ∃ κ : ℤ, ∀ j : Fin (CD.m' + 1),
      ψ (CD.faceLift L hS ((CD.K hMs hZ).gap j)).1 = κ + stripVal CD.Kk CD.e1 j.val := by
  have hK : 1 ≤ CD.Kk := by rw [CD.Kk_eq hS]; omega
  refine ⟨ψ (CD.faceLift L hS ((CD.K hMs hZ).gap (0 : Fin (CD.m' + 1)))).1 - 1, fun j => ?_⟩
  obtain ⟨t, ht⟩ := j
  induction t with
  | zero =>
    show _ = _ + stripVal CD.Kk CD.e1 0
    rw [show stripVal CD.Kk CD.e1 0 = 1 by unfold stripVal; rw [if_pos (by omega)]; rfl]
    have : (⟨0, ht⟩ : Fin (CD.m' + 1)) = 0 := rfl
    rw [this]; ring
  | succ t ih =>
    have ih' := ih (by omega)
    have hstep := CD.height_step hS hMs hZ hψ L ⟨t + 1, ht⟩
    have hprev : (⟨t + 1, ht⟩ : Fin (CD.m' + 1)) - 1 = ⟨t, by omega⟩ := by
      apply Fin.ext
      rw [Fin.coe_sub_one, if_neg (by intro h; simp [Fin.ext_iff] at h)]
      simp
    rw [hprev, ih', CD.copy_flow hτ hA hSN hpos] at hstep
    rw [hstep]
    show _ = _ + stripVal CD.Kk CD.e1 (t + 1)
    rw [stripVal_step CD.hn CD.he1 CD.he2 hK (by have := CD.hn; omega)]
    ring
theorem exists_align (hτ : τ.IsGood) (hZc : τ.ZeroClassBd) (hS : S.IsSimple) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    (hpos : CA.APos A) :
    ∃ (L : CA.DPos τ) (c : ℤ),
      (∀ (i : ℕ) (hi : i - 1 < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨i - 1, hi⟩ : Fin (CD.m' + 1))) = τ.lGap S (c + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < CD.m' + 1),
        CD.Kk < n + 1 + (j + 1) → j + 1 ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
          τ.rGap S T (c + j - det (τ.cls A) T)) := by
  classical
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  have hbL : CA.bL = S.hIn :=
    rbc_bL hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd) one_pos CA hpos
  obtain ⟨-, -, -, -, hE3'⟩ := CD.order hS
  obtain ⟨r₀, r₁, hE⟩ := hE3' hbL
  obtain ⟨L₀⟩ := CA.exists_dPos CD hZ τ
  set d₀ := S.outC (sIdx n 0) with hd₀
  set L := L₀.shift (τ.sPos S 0 - L₀.P (CA.disc.vert d₀)) with hL
  have hL0 : L.pt d₀ = (d₀, τ.sPos S 0) := by
    rw [hL, CylArc.DPos.shift_pt]
    congr 1; abel
  have hbase : τ.InStripD S (L.pt d₀) := by
    have h0 : τ.InStripD S (τ.sBase S) := Relation.ReflTransGen.refl
    have h := h0.α
    rw [TorusCoords.sBase, τ.cover.α_α] at h
    rw [hL0]; exact h
  have hall : ∀ d, τ.InStripD S (L.pt d) := L.inStripD_pt hZ hbase
  obtain ⟨ψA, hψA1, hψA2⟩ := TorusCoords.exists_height hτ A hA.balanced
  obtain ⟨ψB, hψB1, hψB2⟩ := TorusCoords.exists_height hτ B hB.balanced
  have hψA : τ.IsHeight A ψA := ⟨hψA1, hψA2⟩
  have hψB : τ.IsHeight B ψB := ⟨hψB1, hψB2⟩
  have hpA : TorusCoords.PosCross S A := fun i => hb_sum_sector hτ hA hSN i
  have hpB : TorusCoords.PosCross S B := fun i => hb_sum_sector hτ hB hSNB i
  obtain ⟨κ, hκ⟩ := CD.height_gap hτ hS hMs hZ hA hSN hpos hψA L
  obtain ⟨g, hg, hgd⟩ := rbc_cylPot hZ hτ hS hA hB hSN hSB (d := 1) (by rw [one_smul]; exact hd)
  have hconst : ∀ p, τ.InStripD S p →
      TorusCoords.rbcG (S := S) ψA ψB g p = TorusCoords.rbcG (S := S) ψA ψB g (τ.sBase S) :=
    fun p hp => TorusCoords.rbcG_cylReach hS hψA hψB hpA hpB hg hp
  have hdet : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd]; abel
    rw [hB', GNW.det_sub_right, GNW.det_self, zero_sub, ← hSN]
    push_cast
    omega
  set c := κ - ψA (τ.lGap S 0).1 with hc
  have hKk := CD.Kk_eq hS
  refine ⟨L, c, ?_, ?_⟩
  ·
    intro i hi h1 h2
    have hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE i hi hi' h1 h2).1
    set q : Fin (n + 1) := ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    rw [CD.faceLift_gap' L hS hMs hZ, he]
    have hp : τ.InStripD S (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ)) := by
      have h0 : τ.InStripD S (τ.cover.α (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ))) :=
        TorusCoords.sr_cylReach_lgap (τ := τ) hS (τ.sPos_succ S) (q.val : ℤ)
      have h := h0.α
      rwa [τ.cover.α_α] at h
    obtain ⟨t, ht⟩ := TorusCoords.InStripD.eq_shift hτ hZc hS hA.balanced hB.balanced hdet hTΓ
      hp (hall (S.outC q)) (by rw [TorusCoords.rba_sIdx_fin]; rfl)
    have hpt : L.pt (S.outC q) =
        (S.outC (sIdx n (q.val : ℤ)), τ.sPos S (q.val : ℤ) + t • τ.curveCls S) := by
      rw [TorusCoords.rba_sIdx_fin]
      exact Prod.ext rfl ht
    rw [hpt, TorusCoords.rba_lGap_of_pos]
    congr 1
    have hh := hκ ⟨i - 1, hi⟩
    rw [CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_lGap_of_pos,
      TorusCoords.rba_height_lGap hψA hS hpA] at hh
    have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
      unfold stripVal
      rw [if_pos (by omega)]
      omega
    rw [hsv] at hh
    linarith
  ·
    intro j hj h1 h2
    have hj1 : j + 1 - 1 < CD.m' + 1 := by have := CD.hn; omega
    have hj2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by have := CD.hn; omega
    have he := (hE (j + 1) hj1 hj2 h1 h2).2
    have hJ : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1)) =
        ⟨2 * CD.Kk + CD.e1 - (j + 1), hj2⟩ := Fin.ext (by simp only; omega)
    set q : Fin (n + 1) := ⟨(r₁ + (j + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ with hq
    set k : ℤ := (q.val : ℤ) with hk
    set T' : ℤ × ℤ := (L.pt (S.inC q)).2 - τ.sPos S k with hT'
    have hpt : L.pt (S.inC q) = (S.inC (sIdx n ((k - 1) + 1)), τ.sPos S ((k - 1) + 1) + T') := by
      rw [sub_add_cancel, hk, TorusCoords.rba_sIdx_fin]
      refine Prod.ext rfl ?_
      show (L.pt (S.inC q)).2 = τ.sPos S k + ((L.pt (S.inC q)).2 - τ.sPos S k)
      abel
    have hgapR : CD.faceLift L hS
        ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin (CD.m' + 1))) =
        τ.rGap S T' (k - 1) := by
      rw [hJ, CD.faceLift_gap' L hS hMs hZ, he, hpt, TorusCoords.rba_rGap_inC hS]
    have hR0 : τ.InStripD S (τ.cover.α (L.pt (S.inC q))) := (hall _).α
    have hG := hconst _ hR0
    have hGsface : ∀ p : D × ℤ × ℤ, TorusCoords.rbcG (S := S) ψA ψB g p =
        ψA (τ.sface S p).1 - ψB (τ.sface S p).1 - g (τ.sface S p).2 := fun _ => rfl
    rw [hGsface, hGsface] at hG
    have hRface : τ.sface S (τ.cover.α (L.pt (S.inC q))) = τ.rGap S T' (k - 1) := by
      rw [hpt, TorusCoords.rba_rGap_inC hS]
    have hbaseface : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl
    rw [hRface, hbaseface, TorusCoords.rGap_snd hS, TorusCoords.lGap_snd hS] at hG
    rw [hψA.rGap, hψB.rGap, TorusCoords.rba_height_lGap hψA hS hpA,
      TorusCoords.rba_height_lGap hψB hS hpB] at hG
    have hgd' : g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = 1 := hgd
    have hdetAB : det (τ.cls A) T' - det (τ.cls B) T' = det (τ.curveCls S) T' := by
      rw [← hd]; unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hT'1 : det T' (τ.curveCls S) = 1 := by
      have : det (τ.curveCls S) T' = -det T' (τ.curveCls S) := by unfold det; ring
      linarith
    have hT'eq : T' = T + det T (T' - T) • τ.curveCls S := by
      have h0 : det (T' - T) (τ.curveCls S) = 0 := by
        have : det (T' - T) (τ.curveCls S) = det T' (τ.curveCls S) - det T (τ.curveCls S) := by
          unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [this, hT'1, hTΓ, sub_self]
      have := TorusCoords.rba_decomp hTΓ (T' - T)
      rw [h0, zero_smul, zero_add] at this
      rw [← this]; abel
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift]
    congr 1
    have hh := hκ ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩
    rw [hgapR, hT'eq, TorusCoords.rba_rGap_shift, hψA.rGap, TorusCoords.rba_height_lGap hψA hS hpA]
      at hh
    have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
      unfold stripVal
      rw [if_neg (by omega), if_pos (by omega)]
      omega
    rw [hsv] at hh
    linarith
end CylDisc
end GNW.CMap
end

-- === MOD 204: GNW.TorusFiveRedBlue ===
section
namespace GNW.CMap.TorusCoords.FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
public def StripWalkLe {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (X Y : τ.SFace S0) (len : ℤ) : Prop :=
  ∃ p : (τ.stripGraph S0).Walk X Y, (p.length : ℤ) ≤ len
public noncomputable def RGap {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) : τ.SFace S0 :=
  τ.rGap S0 F.T (j - det (τ.cls F.A) F.T)
public def IsRed {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (u v : ℤ) : Prop :=
  u ≤ v ∧ v - u + 1 < (n0 + 1 : ℤ) ∧ StripWalkLe S0 (τ.lGap S0 u) (F.RGap S0 v) (v - u + 1)
public def IsBlue {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (a b : ℤ) : Prop :=
  a ≤ b ∧ b - a + 1 < (n0 + 1 : ℤ) ∧ StripWalkLe S0 (τ.lGap S0 b) (F.RGap S0 (a - 1)) (b - a + 1)
section Shift
variable {F}
lemma stripWalkLe_sshift {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {X Y : τ.SFace S0} {len : ℤ}
    (w : ℤ × ℤ) (h : StripWalkLe S0 X Y len) :
    StripWalkLe S0 (τ.sshift S0 w X) (τ.sshift S0 w Y) len := by
  obtain ⟨p, hp⟩ := h
  let q : (τ.stripGraph S0).Walk (τ.sshift S0 w X) (τ.sshift S0 w Y) :=
    p.map (sshiftHom (τ := τ) (S := S0) w)
  have e : q.length = p.length := SimpleGraph.Walk.length_map _ _
  exact ⟨q, by rw [e]; exact hp⟩
lemma lGap_sub' {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (k : ℤ) :
    τ.lGap S0 (k - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (τ.lGap S0 k) := by
  have h := lGap_add (τ := τ) (S := S0) (k - (n0 + 1))
  rw [sub_add_cancel] at h
  rw [h, strip_sshift_neg]
lemma rGap_sub' {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (T : ℤ × ℤ) (k : ℤ) :
    τ.rGap S0 T (k - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (τ.rGap S0 T k) := by
  have h := rGap_add (τ := τ) (S := S0) T (k - (n0 + 1))
  rw [sub_add_cancel] at h
  rw [h, strip_sshift_neg]
lemma RGap_add {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) :
    F.RGap S0 (j + (n0 + 1)) = τ.sshift S0 (τ.curveCls S0) (F.RGap S0 j) := by
  unfold RGap
  rw [show j + ((n0 : ℤ) + 1) - det (τ.cls F.A) F.T =
    (j - det (τ.cls F.A) F.T) + (n0 + 1) by ring, rGap_add]
lemma RGap_sub {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (j : ℤ) :
    F.RGap S0 (j - (n0 + 1)) = τ.sshift S0 (-τ.curveCls S0) (F.RGap S0 j) := by
  unfold RGap
  rw [show j - ((n0 : ℤ) + 1) - det (τ.cls F.A) F.T =
    (j - det (τ.cls F.A) F.T) - (n0 + 1) by ring, rGap_sub']
lemma isRed_add {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {u v : ℤ} (h : F.IsRed S0 u v) :
    F.IsRed S0 (u + (n0 + 1)) (v + (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_add, RGap_add, show v + ((n0 : ℤ) + 1) - (u + (n0 + 1)) + 1 = v - u + 1 by ring]
  exact stripWalkLe_sshift _ h3
lemma isRed_sub {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {u v : ℤ} (h : F.IsRed S0 u v) :
    F.IsRed S0 (u - (n0 + 1)) (v - (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_sub', RGap_sub, show v - ((n0 : ℤ) + 1) - (u - (n0 + 1)) + 1 = v - u + 1 by ring]
  exact stripWalkLe_sshift _ h3
lemma isBlue_add {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {a b : ℤ} (h : F.IsBlue S0 a b) :
    F.IsBlue S0 (a + (n0 + 1)) (b + (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_add, show a + ((n0 : ℤ) + 1) - 1 = (a - 1) + (n0 + 1) by ring, RGap_add,
    show b + ((n0 : ℤ) + 1) - (a + (n0 + 1)) + 1 = b - a + 1 by ring]
  exact stripWalkLe_sshift _ h3
lemma isBlue_sub {n0 : ℕ} {S0 : ρ.toCMap.VFCurve n0} {a b : ℤ} (h : F.IsBlue S0 a b) :
    F.IsBlue S0 (a - (n0 + 1)) (b - (n0 + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [lGap_sub', show a - ((n0 : ℤ) + 1) - 1 = (a - 1) - (n0 + 1) by ring, RGap_sub,
    show b - ((n0 : ℤ) + 1) - (a - (n0 + 1)) + 1 = b - a + 1 by ring]
  exact stripWalkLe_sshift _ h3
end Shift
lemma kℓ_le : (F.k : ℤ) * F.ℓ ≤ det (τ.cls F.A) (τ.curveCls F.S) := by
  have hN : 0 < det (τ.cls F.A) (τ.curveCls F.S) := by rw [← F.hSA]; positivity
  exact kℓ_le_N (XA := τ.cls F.A) (XB := τ.cls F.B) (a := F.a) (b := F.b)
    (by rw [cls_eq_card_smul F.hA F.hcA, F.hk]) (by rw [cls_eq_card_smul F.hB F.hcB, F.hℓ])
    F.hd F.hTΓ F.hSB hN
theorem redBlue_of_facts {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (fact1 : ∀ x a b, F.IsBlue S0 a b → x + ((F.k : ℤ) - 1) < a → b < x + (n0 + 1) →
      ∃ u v, F.IsRed S0 u v ∧ TorusInterval.InMod (n0 + 1) u v x (x + ((F.k : ℤ) - 1) - 1))
    (fact2 : ∀ y u v, F.IsRed S0 u v → y + ((F.ℓ : ℤ) - 1) - 1 < u → v < y - 1 + (n0 + 1) →
      ∃ a b, F.IsBlue S0 a b ∧ TorusInterval.InMod (n0 + 1) a b y (y + ((F.ℓ : ℤ) - 1) - 1))
    (R₀ : ∃ u v, F.IsRed S0 u v ∧ v - u + 1 ≤ (F.k : ℤ) - 1) :
    (∀ x : ℤ, ∃ u v, F.IsRed S0 u v ∧ x ≤ u ∧ v ≤ x + ((F.k : ℤ) - 1) - 1) ∧
    (∀ y : ℤ, ∃ a b, F.IsBlue S0 a b ∧ y ≤ a ∧ b ≤ y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hk : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hl : (2 : ℤ) ≤ F.ℓ := by exact_mod_cast F.hℓ2
  have hkl := F.kℓ_le
  push_cast at hS0N
  rw [← hS0N] at hkl
  exact TorusInterval.red_blue_everywhere (n0 + 1) ((F.k : ℤ) - 1) ((F.ℓ : ℤ) - 1)
    (F.IsRed S0) (F.IsBlue S0) (by linarith) (by linarith)
    (by nlinarith [mul_nonneg (show (0 : ℤ) ≤ F.k - 2 by linarith) (show (0 : ℤ) ≤ F.ℓ - 2 by linarith)])
    (fun u v h => h.1) (fun u v h => isRed_add h) (fun u v h => isRed_sub h)
    (fun a b h => isBlue_add h) (fun a b h => isBlue_sub h) fact1 fact2 R₀
theorem red0 (hH : ¬ G.IsHamiltonian) {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    ∃ u v, F.IsRed S0 u v ∧ v - u + 1 ≤ (F.k : ℤ) - 1 := by
  classical
  have hMs := ρ.toCMap_isSimple
  have hSN : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls S0) := by rw [hS0Γ]; exact hS0N
  have hZ : S0.cut.IsSphere := cut_isSphere_of_tight F.hT F.hτ F.hA hS0 hSN
  have hcross : det (τ.curveCls F.S') (τ.curveCls S0) ≠ 0 := by rw [hS0Γ]; exact F.hδ
  obtain ⟨CA, hpos, hCA⟩ :=
    exists_cylArc_short F.hT F.hτ F.hA S0 hS0 hSN F.S' F.hS' F.hS'A hcross
  have hn0 : (n0 : ℤ) = F.n := by
    have h1 := F.hSA
    rw [← hS0N] at h1
    have h2 : F.n + 1 = n0 + 1 := by exact_mod_cast h1
    omega
  have ha0 : (CA.a0 : ℤ) ≤ n0 + 1 - F.k := by
    have := F.hshort (CA.a0 : ℤ) (by positivity) (by rwa [hS0Γ] at hCA)
    rw [hn0]; exact this
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  obtain ⟨CD⟩ := CA.exists_cylDisc hS0
  have hKk := CD.Kk_eq hS0
  have hSB0 : det (τ.cls F.B) (τ.curveCls S0) = det (τ.cls F.A) (τ.curveCls S0) := by
    rw [hS0Γ]; exact F.hSB
  have hd0 : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT0 : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  obtain ⟨L, c, hLs, hRs⟩ :=
    CD.exists_align F.hτ F.hZ hS0 hMs hZ F.hA F.hB hSN hSB0 hd0 hT0 hpos
  by_contra hno
  push_neg at hno
  apply hH
  refine fold_core F.h4 F.hnp ρ F.hT F.hτ F.hA F.hcA F.hk S0 hS0 hSN CA hpos CD hZ
    (s := CA.a0 + 1) (e := CA.a0 + F.k) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_
  intro i j hi hj hsi hij hje
  have hi' : i - 1 < CD.m' + 1 := hi
  have hj' : 2 * CD.Kk + CD.e1 - 1 - j < CD.m' + 1 := hj
  show (j : ℤ) - i + 2 ≤ (CD.K hMs hZ).faceDist
    ((CD.K hMs hZ).gap (⟨i - 1, hi'⟩ : Fin (CD.m' + 1)))
    ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj'⟩ : Fin (CD.m' + 1)))
  by_contra hlt
  push_neg at hlt
  obtain ⟨w, hw⟩ := CD.exists_strip_walk_faceDist L hS0 hMs hZ
    ((CD.K hMs hZ).gap (⟨i - 1, hi'⟩ : Fin (CD.m' + 1)))
    ((CD.K hMs hZ).gap (⟨2 * CD.Kk + CD.e1 - 1 - j, hj'⟩ : Fin (CD.m' + 1)))
  have eL := hLs i hi' (by omega) (by omega)
  have eR := hRs j hj' (by omega) (by omega)
  let w' : (τ.stripGraph S0).Walk (τ.lGap S0 (c + i)) (F.RGap S0 (c + j)) := w.copy eL eR
  have hlen : w'.length = w.length := SimpleGraph.Walk.length_copy _ _ _
  have hred : F.IsRed S0 (c + i) (c + j) := by
    refine ⟨by omega, by omega, w', ?_⟩
    rw [hlen]
    omega
  have := hno _ _ hred
  omega
end GNW.CMap.TorusCoords.FiveData
end

-- === MOD 205: GNW.TorusFiveRedBlueGen ===
section
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def IsRedG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (u v : ℤ) :
    Prop :=
  u ≤ v ∧ v - u + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)),
      (p.length : ℤ) ≤ v - u + 1
public def IsBlueG (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (a b : ℤ) :
    Prop :=
  a ≤ b ∧ b - a + 1 < (n + 1 : ℤ) ∧
    ∃ p : (τ.stripGraph S).Walk (τ.lGap S b) (τ.rGap S T (a - 1 - det (τ.cls A) T)),
      (p.length : ℤ) ≤ b - a + 1
public def Fact1 (τ : M.TorusCoords) (A : Finset D) (T : ℤ × ℤ) {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    Prop :=
  ∀ x a b, τ.IsBlueG A T S a b → x + ((k : ℤ) - 1) < a → b < x + (n + 1) →
    ∃ u v, τ.IsRedG A T S u v ∧ TorusInterval.InMod (n + 1) u v x (x + ((k : ℤ) - 1) - 1)
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma isRed_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (u v : ℤ) :
    F.IsRed S0 u v ↔ τ.IsRedG F.A F.T S0 u v := Iff.rfl
lemma isBlue_iff {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (a b : ℤ) :
    F.IsBlue S0 a b ↔ τ.IsBlueG F.A F.T S0 a b := by
  unfold IsBlue IsBlueG StripWalkLe RGap
  rw [show a - 1 - det (τ.cls F.A) F.T = a - 1 - det (τ.cls F.A) F.T from rfl]
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 206: GNW.TorusMirrorZero ===
section
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace TorusCoords
theorem ZeroClassBd.mirror {τ : M.TorusCoords} (hZ : τ.ZeroClassBd) : τ.mirror.ZeroClassBd := by
  intro m hm hp
  have hm' : M.BalancedN m := by
    intro v
    have h := hm (M.vertEquiv v)
    have hfil : (Finset.univ.filter fun d => M.reverse.vert d = M.vertEquiv v) =
        Finset.univ.filter fun d => M.vert d = v := by
      apply Finset.filter_congr
      intro d _
      rw [CMap.reverse_vert]
      exact M.vertEquiv.injective.eq_iff
    rw [hfil] at h
    exact h
  have hp' : τ.pairN m = 0 := by
    have h1 := τ.mirror_pairN m
    exact Lattice.mirror.injective ((h1.symm.trans hp).trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := hZ m hm' hp'
  refine ⟨fun f => -b (M.faceEquiv f), fun d => ?_⟩
  show M.flowN m d = -b (M.faceEquiv (M.reverse.face d)) - -b (M.faceEquiv (M.reverse.face (M.α d)))
  rw [CMap.faceEquiv_face, CMap.faceEquiv_face, M.α_α', hb d]
  ring
end TorusCoords
end GNW.CMap
end

-- === MOD 207: GNW.TorusFiveRedBlueFact2 ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
open GNW.TorusMirrorAux
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def rbmΨ : Perm (D × ℤ × ℤ) := Equiv.prodCongr (Equiv.refl D) Lattice.mirror.toEquiv
@[simp] lemma rbmΨ_apply (p : D × ℤ × ℤ) : (rbmΨ p : D × ℤ × ℤ) = (p.1, Lattice.mirror p.2) := rfl
lemma rbmΨ_rbmΨ (p : D × ℤ × ℤ) : rbmΨ (rbmΨ p) = p := by
  rcases p with ⟨d, z⟩
  simp
variable (τ : M.TorusCoords)
public def rbmE : Perm (D × ℤ × ℤ) := τ.cover.α * rbmΨ
lemma rbmE_apply (p : D × ℤ × ℤ) : τ.rbmE p = τ.cover.α (p.1, Lattice.mirror p.2) := rfl
lemma rbmΨ_α (p : D × ℤ × ℤ) : rbmΨ (τ.mirror.cover.α p) = τ.cover.α (rbmΨ p) := by
  rcases p with ⟨d, z⟩
  simp only [rbmΨ_apply, cover_α_apply, reverse_α, mirror_ω, map_add, lmirror_mirror]
lemma rbm_cover_φ_key (p : D × ℤ × ℤ) :
    τ.cover.φ (τ.rbmE (τ.mirror.cover.φ p)) = τ.rbmE p := by
  rcases p with ⟨d, z⟩
  simp only [rbmE_apply, cover_φ_apply, cover_α_apply, cover_σ_apply, φ_apply, reverse_σ,
    reverse_α, mirror_ω, map_add, lmirror_mirror, α_α', perm_apply_inv, τ.ω_α]
  refine Prod.ext rfl ?_
  simp only
  abel
lemma rbm_cover_φ : τ.mirror.cover.φ = τ.rbmE⁻¹ * τ.cover.φ⁻¹ * τ.rbmE⁻¹⁻¹ := by
  rw [inv_inv]
  refine Equiv.ext fun p => ?_
  apply τ.rbmE.injective
  rw [Perm.mul_apply, Perm.mul_apply, perm_apply_inv, Perm.eq_inv_iff_eq]
  exact τ.rbm_cover_φ_key p
public def rbmF₁ : τ.mirror.cover.Face ≃ τ.cover.Face :=
  Quotient.congr τ.rbmE fun a b => by
    show τ.mirror.cover.φ.SameCycle a b ↔ τ.cover.φ.SameCycle (τ.rbmE a) (τ.rbmE b)
    rw [τ.rbm_cover_φ, Perm.sameCycle_conj, inv_inv, Perm.sameCycle_inv]
lemma rbmF₁_face (p : D × ℤ × ℤ) :
    τ.rbmF₁ (τ.mirror.cover.face p) = τ.cover.face (τ.rbmE p) := rfl
variable {n : ℕ} (S : M.VFCurve n)
lemma rbm_cut_σ (hS : S.IsSimple) : S.reverse.cut.σ = S.cut.σ⁻¹ := by
  have hS' : S.reverse.IsSimple := (VFCurve.reverse_isSimple_iff S).2 hS
  refine Equiv.ext fun x => ?_
  rw [Perm.eq_inv_iff_eq]
  by_cases hx : ∃ i, x = M.σ (S.inC i) ∨ x = M.σ (S.outC i)
  · obtain ⟨i, hi | hi⟩ := hx
    · have h := VFCurve.cut_σ_inC hS' i
      simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply] at h
      rw [hi, h, VFCurve.cut_σ_outC hS i]
    · have h := VFCurve.cut_σ_outC hS' i
      simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply] at h
      rw [hi, h, VFCurve.cut_σ_inC hS i]
  · push_neg at hx
    have h1 : S.reverse.cut.σ x = M.σ⁻¹ x := by
      rw [VFCurve.cut_σ_of_ne (S := S.reverse) fun i => ⟨(hx i).1, (hx i).2⟩]
      rfl
    have h2 : S.cut.σ (M.σ⁻¹ x) = M.σ (M.σ⁻¹ x) := by
      refine VFCurve.cut_σ_of_ne fun i => ⟨fun h => (hx i).1 ?_, fun h => (hx i).2 ?_⟩
      · rw [← h, perm_apply_inv]
      · rw [← h, perm_apply_inv]
    rw [h1, h2, perm_apply_inv]
lemma rbm_cut_φ (hS : S.IsSimple) : S.reverse.cut.φ = M.α * S.cut.φ⁻¹ * M.α⁻¹ := by
  refine Equiv.ext fun x => ?_
  show S.reverse.cut.σ (M.α x) = M.α ((S.cut.σ * M.α)⁻¹ (M.α⁻¹ x))
  rw [rbm_cut_σ S hS, mul_inv_rev, Perm.mul_apply, α_inv_apply, α_inv_apply, α_α']
public def rbmF₂ (hS : S.IsSimple) : S.reverse.cut.Face ≃ S.cut.Face :=
  Quotient.congr M.α fun a b => by
    show S.reverse.cut.φ.SameCycle a b ↔ S.cut.φ.SameCycle (M.α a) (M.α b)
    rw [rbm_cut_φ S hS, Perm.sameCycle_conj, Perm.sameCycle_inv, α_inv_apply, α_inv_apply]
lemma rbmF₂_face (hS : S.IsSimple) (d : D) :
    rbmF₂ S hS (S.reverse.cut.face d) = S.cut.face (M.α d) := rfl
public def rbmΦ (hS : S.IsSimple) : τ.mirror.SFace S.reverse ≃ τ.SFace S :=
  Equiv.prodCongr τ.rbmF₁ (rbmF₂ S hS)
lemma rbmΦ_sface (hS : S.IsSimple) (p : D × ℤ × ℤ) :
    τ.rbmΦ S hS (τ.mirror.sface S.reverse p) = τ.sface S (τ.cover.α (rbmΨ p)) := rfl
lemma rbmΦ_sface_α (hS : S.IsSimple) (p : D × ℤ × ℤ) :
    τ.rbmΦ S hS (τ.mirror.sface S.reverse (τ.mirror.cover.α p)) = τ.sface S (rbmΨ p) := by
  rw [rbmΦ_sface, rbmΨ_α, τ.cover.α_α']
lemma rbm_sAt (hS : S.IsSimple) (X : τ.mirror.SFace S.reverse) (p : D × ℤ × ℤ) :
    τ.SAt S (τ.rbmΦ S hS X) (rbmΨ p) ↔ τ.mirror.SAt S.reverse X p := by
  unfold SAt
  rw [← rbmΦ_sface_α τ S hS, ← rbmΦ_sface τ S hS, (τ.rbmΦ S hS).injective.eq_iff,
    (τ.rbmΦ S hS).injective.eq_iff, or_comm]
lemma rbm_sameSV (hS : S.IsSimple) (p q : D × ℤ × ℤ) :
    SameSV S (rbmΨ p) (rbmΨ q) ↔ SameSV S.reverse p q := by
  unfold SameSV
  rw [rbm_cut_σ S hS, Perm.sameCycle_inv]
  simp only [rbmΨ_apply, Lattice.mirror.injective.eq_iff]
public def rbmIso (hS : S.IsSimple) : τ.mirror.stripGraph S.reverse ≃g τ.stripGraph S where
  toEquiv := τ.rbmΦ S hS
  map_rel_iff' := by
    intro X Y
    show τ.SAdj S (τ.rbmΦ S hS X) (τ.rbmΦ S hS Y) ↔ τ.mirror.SAdj S.reverse X Y
    constructor
    · rintro ⟨hne, p, q, hpq, hX, hY⟩
      refine ⟨fun h => hne (by rw [h]), rbmΨ p, rbmΨ q, ?_, ?_, ?_⟩
      · rw [← rbm_sameSV S hS, rbmΨ_rbmΨ, rbmΨ_rbmΨ]; exact hpq
      · rw [← rbm_sAt τ S hS, rbmΨ_rbmΨ]; exact hX
      · rw [← rbm_sAt τ S hS, rbmΨ_rbmΨ]; exact hY
    · rintro ⟨hne, p, q, hpq, hX, hY⟩
      exact ⟨fun h => hne ((τ.rbmΦ S hS).injective h), rbmΨ p, rbmΨ q,
        (rbm_sameSV S hS p q).2 hpq, (rbm_sAt τ S hS X p).2 hX, (rbm_sAt τ S hS Y q).2 hY⟩
lemma rbmIso_apply (hS : S.IsSimple) (X : τ.mirror.SFace S.reverse) :
    τ.rbmIso S hS X = τ.rbmΦ S hS X := rfl
lemma rbm_segDisp (i : Fin (n + 1)) :
    τ.mirror.segDisp S.reverse i = Lattice.mirror (τ.segDisp S i) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨G', hG'def⟩ : ∃ G' : D → ℤ × ℤ, ∀ e, G' e = Lattice.mirror (G (M.σ e)) :=
    ⟨_, fun _ => rfl⟩
  have hG' : ∀ d, G' (M.reverse.φ d) = G' d + τ.mirror.ω d := by
    intro d
    have h1 := hG (M.α d)
    rw [φ_apply, α_α', τ.ω_α] at h1
    rw [hG'def, hG'def, φ_apply, reverse_σ, reverse_α, perm_apply_inv, mirror_ω, ← map_add,
      h1]
    congr 1
    abel
  rw [sr_segDisp_eq (τ := τ.mirror) (S := S.reverse) hG' i, sr_segDisp_eq (τ := τ) (S := S) hG i,
    hG'def, hG'def]
  simp only [VFCurve.reverse_inC, VFCurve.reverse_outC, reverse_σ, perm_inv_apply, map_sub]
lemma rbm_sPos (k : ℤ) : τ.mirror.sPos S.reverse k = Lattice.mirror (τ.sPos S k) := by
  unfold sPos
  rw [τ.mirror_curveCls S, map_add, map_zsmul, map_sum]
  simp only [rbm_segDisp]
lemma rbm_sface_add (p : D × ℤ × ℤ) (w : ℤ × ℤ) :
    τ.sface S (p.1, p.2 + w) = τ.sshift S w (τ.sface S p) := rfl
lemma rbm_lGap (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.rbmΦ S hS (τ.mirror.lGap S.reverse k) = τ.sshift S (-T) (τ.rGap S T k) := by
  unfold lGap rGap
  rw [rbmΦ_sface_α, ← rbm_sface_add]
  simp only [rbmΨ_apply, VFCurve.reverse_outC, rbm_sPos, lmirror_mirror, add_neg_cancel_right]
lemma rbm_rGap (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.rbmΦ S hS (τ.mirror.rGap S.reverse (Lattice.mirror (-T)) k) =
      τ.sshift S (-T) (τ.lGap S k) := by
  unfold lGap rGap
  rw [rbmΦ_sface, ← rbm_sface_add]
  simp only [rbmΨ_apply, VFCurve.reverse_outC, reverse_σ, perm_inv_apply, rbm_sPos, map_add,
    lmirror_mirror, cover_α_apply]
  congr 2
  abel
variable {τ S}
lemma rbm_sshift_neg' (T : ℤ × ℤ) (X : τ.SFace S) : τ.sshift S T (τ.sshift S (-T) X) = X := by
  have h := strip_sshift_neg (τ := τ) (S := S) (-T) X
  rwa [neg_neg] at h
public def sshiftIso (w : ℤ × ℤ) : τ.stripGraph S ≃g τ.stripGraph S where
  toFun := τ.sshift S w
  invFun := τ.sshift S (-w)
  left_inv X := strip_sshift_neg w X
  right_inv X := rbm_sshift_neg' w X
  map_rel_iff' := stripGraph_adj_sshift w
lemma rbm_walk_len {G₁ : Type*} {G₂ : Type*} {H₁ : SimpleGraph G₁} {H₂ : SimpleGraph G₂}
    (e : H₁ ≃g H₂) {x y : G₁} {x' y' : G₂} (hx : e x = x') (hy : e y = y') (p : H₁.Walk x y) :
    ∃ q : H₂.Walk x' y', q.length = p.length :=
  ⟨(p.map e.toHom).copy hx hy, by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]⟩
lemma rbm_det_B {A B : Finset D} (hB : M.IsFamily B) (hd : τ.cls A - τ.cls B = τ.curveCls S)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) :
    det (τ.mirror.cls (B.image M.α)) (Lattice.mirror (-T)) = -det (τ.cls A) T - 1 := by
  rw [mirror_cls, cls_reverse hB]
  have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd]; abel
  rw [hB']
  unfold det at hTΓ ⊢
  simp only [Lattice.mirror_apply, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  linear_combination -hTΓ
theorem rbm_red_blue (hS : S.IsSimple) {A B : Finset D} (hB : M.IsFamily B)
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    {u v : ℤ} (h : τ.IsRedG A T S u v) :
    τ.mirror.IsBlueG (B.image M.α) (Lattice.mirror (-T)) S.reverse
      (u - det (τ.cls A) T) (v - det (τ.cls A) T) := by
  obtain ⟨h1, h2, p, hp⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  rw [rbm_det_B hB hd hTΓ,
    show u - det (τ.cls A) T - 1 - (-det (τ.cls A) T - 1) = u by ring]
  obtain ⟨p₀, hp₀⟩ := rbm_walk_len (sshiftIso (τ := τ) (S := S) (-T)) rfl rfl p
  obtain ⟨q, hq⟩ := rbm_walk_len (τ.rbmIso S hS).symm
    ((Equiv.symm_apply_eq _).2 (rbm_rGap τ S hS T u).symm)
    ((Equiv.symm_apply_eq _).2 (rbm_lGap τ S hS T (v - det (τ.cls A) T)).symm) p₀
  refine ⟨q.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_reverse, hq, hp₀]
  linarith
theorem rbm_red_blue' (hS : S.IsSimple) {A B : Finset D} (hB : M.IsFamily B)
    (hd : τ.cls A - τ.cls B = τ.curveCls S) {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1)
    {u v : ℤ} (h : τ.mirror.IsRedG (B.image M.α) (Lattice.mirror (-T)) S.reverse u v) :
    τ.IsBlueG A T S (u + det (τ.cls A) T + 1) (v + det (τ.cls A) T + 1) := by
  obtain ⟨h1, h2, p, hp⟩ := h
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : v - det (τ.mirror.cls (B.image M.α)) (Lattice.mirror (-T)) =
      v + det (τ.cls A) T + 1 := by rw [rbm_det_B hB hd hTΓ]; ring
  rw [show u + det (τ.cls A) T + 1 - 1 - det (τ.cls A) T = u by ring]
  obtain ⟨q, hq⟩ := rbm_walk_len (τ.rbmIso S hS) (rbm_lGap τ S hS T u)
    (y' := τ.sshift S (-T) (τ.lGap S (v + det (τ.cls A) T + 1)))
    (by rw [rbmIso_apply, e1]; exact rbm_rGap τ S hS T (v + det (τ.cls A) T + 1)) p
  obtain ⟨q₁, hq₁⟩ := rbm_walk_len (sshiftIso (τ := τ) (S := S) T) (rbm_sshift_neg' T _)
    (rbm_sshift_neg' T _) q
  refine ⟨q₁.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_reverse, hq₁, hq]
  linarith
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem fact2_of_mirror {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S)
    (h1 : τ.mirror.Fact1 (F.B.image ρ.toCMap.α) (Lattice.mirror (-F.T)) S0.reverse F.ℓ) :
    ∀ y u v, F.IsRed S0 u v → y + ((F.ℓ : ℤ) - 1) - 1 < u → v < y - 1 + (n0 + 1) →
      ∃ a b, F.IsBlue S0 a b ∧
        TorusInterval.InMod (n0 + 1) a b y (y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hd : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  intro y u v hr hy hv
  have hb := rbm_red_blue hS0 F.hB hd hT ((F.isRed_iff S0 u v).1 hr)
  obtain ⟨u', v', hr', j, hj1, hj2⟩ :=
    h1 (y - det (τ.cls F.A) F.T - 1) _ _ hb (by linarith) (by linarith)
  refine ⟨u' + det (τ.cls F.A) F.T + 1, v' + det (τ.cls F.A) F.T + 1,
    (F.isBlue_iff S0 _ _).2 (rbm_red_blue' hS0 F.hB hd hT hr'), j, ?_, ?_⟩
  · linarith
  · linarith
theorem mirror_hyps {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    ρ.reverse.toCMap.IsTorus ∧ τ.mirror.IsGood ∧ τ.mirror.ZeroClassBd ∧
    ρ.reverse.toCMap.IsFamily (F.B.image ρ.toCMap.α) ∧
    ρ.reverse.toCMap.IsFamily (F.A.image ρ.toCMap.α) ∧
    (∀ C ∈ ρ.reverse.toCMap.famCycles (F.B.image ρ.toCMap.α),
      τ.mirror.cls C = Lattice.mirror (-F.b)) ∧
    (ρ.reverse.toCMap.famCycles (F.B.image ρ.toCMap.α)).card = F.ℓ ∧
    S0.reverse.IsSimple ∧
    ((n0 + 1 : ℕ) : ℤ) = det (τ.mirror.cls (F.B.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) ∧
    det (τ.mirror.cls (F.A.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) =
      det (τ.mirror.cls (F.B.image ρ.toCMap.α)) (τ.mirror.curveCls S0.reverse) ∧
    τ.mirror.cls (F.B.image ρ.toCMap.α) - τ.mirror.cls (F.A.image ρ.toCMap.α) =
      τ.mirror.curveCls S0.reverse ∧
    det (Lattice.mirror (-F.T)) (τ.mirror.curveCls S0.reverse) = 1 := by
  have hdm : ∀ x y : ℤ × ℤ, det (Lattice.mirror (-x)) (Lattice.mirror y) = det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show (-x1) * (-y2) - (-(-x2)) * y1 = x1 * y2 - x2 * y1
    ring
  have hclsA : τ.mirror.cls (F.A.image ρ.toCMap.α) = Lattice.mirror (-τ.cls F.A) := by
    rw [τ.mirror_cls, cls_reverse F.hA]
  have hclsB : τ.mirror.cls (F.B.image ρ.toCMap.α) = Lattice.mirror (-τ.cls F.B) := by
    rw [τ.mirror_cls, cls_reverse F.hB]
  have hcS := τ.mirror_curveCls S0
  refine ⟨?_, F.hτ.mirror, ZeroClassBd.mirror F.hZ, ?_, ?_, ?_, ?_, (VFCurve.reverse_isSimple_iff S0).2 hS0,
    ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.RotationSystem.reverse_toCMap]
    exact (CMap.reverse_isTorus_iff ρ.toCMap).2 F.hT
  · exact (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 F.hB.reverse
  · exact (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 F.hA.reverse
  · intro C hC
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, F.hB.famCycles_reverse,
      Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    rw [τ.mirror_cls, cls_reverse (F.hB.mem_famCycles hC0).1.isFamily, F.hcB C0 hC0]
  · rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, F.hB.famCycles_reverse,
      Finset.card_image_of_injective _ (Finset.image_injective ρ.toCMap.α.injective), F.hℓ]
  · rw [hclsB, hcS, hdm, hS0Γ, F.hSB]; exact hS0N
  · rw [hclsA, hclsB, hcS, hdm, hdm, hS0Γ, F.hSB]
  · rw [hclsA, hclsB, hcS, ← map_sub, hS0Γ, ← F.hd]
    congr 1
    abel
  · rw [hcS, hdm, hS0Γ]; exact F.hTΓ
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 208: GNW.TorusSixDataAlg ===
section
open Equiv Function
namespace GNW
lemma sixa_det_smul_left (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma sixa_det_smul_right (t : ℤ) (x y : ℤ × ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma sixa_det_comm (x y : ℤ × ℤ) : det y x = - det x y := by
  unfold det; ring
lemma sixa_eq_smul_of_det {a w g : ℤ × ℤ} (h1 : det a g = 1) (h0 : det w g = 0) :
    w = det a w • g := by
  unfold det at h1 h0 ⊢
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination a.1 * h0 - w.1 * h1
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination a.2 * h0 - w.2 * h1
lemma sixa_eq_of_det {x y g : ℤ × ℤ} (hx : det x g = 1) (hy : det y g = 1) (hxy : det x y = 0) :
    x = y := by
  unfold det at hx hy hxy
  ext
  · linear_combination y.1 * hx - x.1 * hy - g.1 * hxy
  · linear_combination y.2 * hx - x.2 * hy - g.2 * hxy
namespace CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
theorem sixa_cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hAa, Finset.sum_const, natCast_zsmul]
theorem sixa_cls_eq_of_famCycles (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) {C C' : Finset D}
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) : τ.cls C = τ.cls C' := by
  by_cases hne : C = C'
  · rw [hne]
  exact sixa_eq_of_det (hAc C hC) (hAc C' hC')
    (det_cls_eq_zero_of_disjoint hτ (hA.mem_famCycles hC).1.1 (hA.mem_famCycles hC').1.1
      (hA.famCycles_vertex_disjoint hC hC' hne))
theorem sixa_exists_famCycles_cls (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {g : ℤ × ℤ} {n : ℕ} (hAk : (M.famCycles A).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) g = 1) :
    ∃ a : ℤ × ℤ, (∀ C ∈ M.famCycles A, τ.cls C = a) ∧ det a g = 1 := by
  obtain ⟨C0, hC0⟩ : (M.famCycles A).Nonempty := by
    rw [← Finset.card_pos, hAk]; exact Nat.succ_pos n
  exact ⟨τ.cls C0, fun C hC => sixa_cls_eq_of_famCycles hτ hA hAc hC hC0, hAc C0 hC0⟩
theorem sixa_sum_sector_flow_of_tight (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d = 1 := by
  classical
  have hsec : ∀ j, ∀ d ∈ S.sector j, M.vert d = S.vertex j := by
    intro j d hd
    unfold VFCurve.sector at hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set a : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (· ∈ A)).card with ha
  set b : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (fun d => M.α d ∈ A)).card with hb
  have hflow : ∀ j, ∑ d ∈ S.sector j, M.flow A d = (a j : ℤ) - b j := by
    intro j
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : ∀ j, a j ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hA.out_le (S.vertex j))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hsec j d hd.1⟩
  have hsum : ∑ j, ((a j : ℤ) - b j) = n + 1 := by
    have h1 := hτ.1 n S A hA.balanced
    unfold VFCurve.crossing at h1
    simp only [hflow] at h1
    rw [h1, ← hSN]; push_cast; ring
  have hone : ∀ j, (a j : ℤ) - b j = 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ((a j : ℤ) - b j) := by
      intro j _; have := ha1 j; omega
    have hz : ∑ j, (1 - ((a j : ℤ) - b j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ _)
    linarith
  exact (hflow i).trans (hone i)
end CMap.TorusCoords
end GNW
end

-- === MOD 209: GNW.TorusSixDataRGap ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}
lemma srg_cycle_vert (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1)
    {i : Fin (n + 1)} {d0 : D} (hd0A : d0 ∈ A) (hd0 : d0 ∈ S.sector i)
    {e : D} (he : e ∈ M.famCycle A d0) {j : Fin (n + 1)} (hej : M.vert e = S.vertex j) :
    e = d0 := by
  classical
  have hCmem : M.famCycle A d0 ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hCmem
  have hCbal : M.Balanced (M.famCycle A d0) := hCcyc.isFamily.balanced
  have hcross : S.crossing (M.famCycle A d0) = 1 := by
    rw [hτ.1 n S _ hCbal, hAa _ hCmem, ha]
  have hloc := tight_local hτ hA S htight
  have hflow : ∀ i', ∀ d ∈ S.sector i', M.flow (M.famCycle A d0) d =
      if d ∈ M.famCycle A d0 then 1 else 0 := by
    intro i' d hd
    have hα : M.α d ∉ M.famCycle A d0 := by
      intro hαC
      refine (hloc i').2.2 (M.α d) (hCA hαC) ?_ (by rw [M.α_α']; exact hd)
      rw [CMap.head, M.α_α']
      exact VFCurve.mem_sector_vert hd
    simp [CMap.flow, hα]
  have hnn : ∀ i', ∀ x ∈ S.sector i', 0 ≤ M.flow (M.famCycle A d0) x := by
    intro i' x hx
    rw [hflow i' x hx]
    split_ifs <;> norm_num
  have hfnn : ∀ i', 0 ≤ ∑ d ∈ S.sector i', M.flow (M.famCycle A d0) d := fun i' =>
    Finset.sum_nonneg (hnn i')
  have hfpos : ∀ i', ∀ d ∈ S.sector i', d ∈ M.famCycle A d0 →
      1 ≤ ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x := by
    intro i' d hd hdC
    have h1 := Finset.single_le_sum (f := M.flow (M.famCycle A d0)) (hnn i') hd
    rw [hflow i' d hd] at h1
    simpa [hdC] using h1
  have heA : e ∈ A := hCA he
  have hej' : e ∈ S.sector j := (hloc j).2.1 e heA hej
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hne (hA.out_unique heA hd0A (hej.trans (VFCurve.mem_sector_vert hd0).symm))
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i' => ∑ x ∈ S.sector i', M.flow (M.famCycle A d0) x)
    (Finset.subset_univ ({i, j} : Finset (Fin (n + 1)))) (fun x _ _ => hfnn x)
  rw [Finset.sum_pair hij] at h2
  have h2' : (∑ x ∈ S.sector i, M.flow (M.famCycle A d0) x) +
      ∑ x ∈ S.sector j, M.flow (M.famCycle A d0) x ≤ S.crossing (M.famCycle A d0) := h2
  have h3 := hfpos i d0 hd0 (IsFamily.self_mem_famCycle hd0A)
  have h4 := hfpos j e hej' he
  omega
theorem srg_inStripD_rGap (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    (htight : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) {a : ℤ × ℤ}
    (hAa : ∀ C ∈ M.famCycles A, τ.cls C = a) (ha : det a (τ.curveCls S) = 1) (k : ℤ) :
    τ.InStripD S (M.σ (S.outC (sIdx n k)), τ.sPos S k + a) := by
  classical
  have hloc := tight_local hτ hA S htight
  obtain ⟨d0, hd0A, hd0⟩ := (hloc (sIdx n k)).1
  have hL : τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) :=
    sr_cylReach_lgap hS (τ.sPos_succ S) k
  have hstart : τ.InStripD S (d0, τ.sPos S k) := by
    have h1 := hL.α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1
      ((VFCurve.cut_vert_eq_outC_iff hS _ d0).2 hd0).symm⟩)
  have hper : d0 ∈ periodicPts (M.famNext A) := by
    obtain ⟨N, hN, hperN⟩ := hA.famNext_exists_period
    exact ⟨N, hN, hperN d0 hd0A⟩
  have hLpos : 0 < minimalPeriod (M.famNext A) d0 := minimalPeriod_pos_of_mem_periodicPts hper
  obtain ⟨L', hL'⟩ : ∃ L', minimalPeriod (M.famNext A) d0 = L' + 1 :=
    ⟨minimalPeriod (M.famNext A) d0 - 1, by omega⟩
  have hmemC : ∀ j, (M.famNext A)^[j] d0 ∈ M.famCycle A d0 := fun j =>
    IsFamily.mem_famCycle.2 ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  have hoff : ∀ j, 0 < j → j ≤ L' → ∀ i', M.vert ((M.famNext A)^[j] d0) ≠ S.vertex i' := by
    intro j hj0 hjL i' hv
    have h1 := srg_cycle_vert hτ hA htight hAa ha hd0A hd0 (hmemC j) hv
    have h2 : j = 0 := iterate_injOn_Iio_minimalPeriod (f := M.famNext A) (x := d0)
      (show j ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega)
      (show 0 ∈ Set.Iio (minimalPeriod (M.famNext A) d0) by rw [Set.mem_Iio]; omega) h1
    omega
  have hwalk : ∀ j, j ≤ L' → τ.InStripD S (M.α ((M.famNext A)^[j] d0),
      τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := hstart.α
      simpa using h1
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hv := hoff (j + 1) (by omega) hj
      have hvj : M.vert (M.α ((M.famNext A)^[j] d0)) = M.vert ((M.famNext A)^[j + 1] d0) := by
        rw [Function.iterate_succ_apply']
        exact (hA.vert_famNext (hA.famNext_iterate_mem hd0A j)).symm
      have hsame : S.cut.vert (M.α ((M.famNext A)^[j] d0)) =
          S.cut.vert ((M.famNext A)^[j + 1] d0) :=
        (VFCurve.cut_vert_eq_iff_of_not (fun i' h => hv i' (hvj.symm.trans h)) _).2 hvj
      have h2 := (h1.cylReach (cylReach_of_sameSV (q := ((M.famNext A)^[j + 1] d0,
        τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)))
        ⟨rfl, (S.cut.vert_eq_iff _ _).1 hsame⟩)).α
      have e : (M.α ((M.famNext A)^[j + 1] d0),
          τ.sPos S k + ∑ t ∈ Finset.range (j + 1 + 1), τ.ω ((M.famNext A)^[t] d0)) =
          τ.cover.α ((M.famNext A)^[j + 1] d0,
            τ.sPos S k + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.famNext A)^[t] d0)) := by
        simp only [cover_α_apply]
        rw [Finset.sum_range_succ _ (j + 1), add_assoc]
      rw [e]
      exact h2
  have hCimage : M.famCycle A d0 =
      (Finset.range (minimalPeriod (M.famNext A) d0)).image (fun j => (M.famNext A)^[j] d0) := by
    ext x
    rw [IsFamily.mem_famCycle, Finset.mem_image]
    constructor
    · rintro ⟨_, m, rfl⟩
      exact ⟨m % _, Finset.mem_range.2 (Nat.mod_lt _ hLpos), iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨hA.famNext_iterate_mem hd0A j, j, rfl⟩
  have hsumC : ∑ t ∈ Finset.range (L' + 1), τ.ω ((M.famNext A)^[t] d0) = a := by
    rw [← hAa (M.famCycle A d0) (IsFamily.mem_famCycles_iff.2 ⟨d0, hd0A, rfl⟩), ← hL']
    unfold cls
    rw [hCimage, Finset.sum_image]
    intro x hx y hy hxy
    exact iterate_injOn_Iio_minimalPeriod (by simpa using hx) (by simpa using hy) hxy
  have hend := hwalk L' le_rfl
  rw [hsumC] at hend
  obtain ⟨e, he⟩ : ∃ e, e = (M.famNext A)^[L'] d0 := ⟨_, rfl⟩
  rw [← he] at hend
  have heA : e ∈ A := he ▸ hA.famNext_iterate_mem hd0A L'
  have hfe : M.famNext A e = d0 := by
    have h1 : (M.famNext A)^[L' + 1] d0 = d0 := by rw [← hL']; exact iterate_minimalPeriod
    rw [he]
    exact (Function.iterate_succ_apply' (M.famNext A) L' d0).symm.trans h1
  have hhead : M.head e = S.vertex (sIdx n k) := by
    rw [← hA.vert_famNext heA, hfe]
    exact VFCurve.mem_sector_vert hd0
  have hnot : M.α e ∉ S.sector (sIdx n k) := (hloc _).2.2 e heA hhead
  have hcut : S.cut.vert (M.α e) = S.cut.vert (M.σ (S.outC (sIdx n k))) := by
    rw [(VFCurve.cut_vert_eq_inC_iff hS _ (M.α e)).2 ⟨hhead, hnot⟩, ← VFCurve.cut_σ_inC hS]
    exact (S.cut.vert_σ _).symm
  exact hend.cylReach (cylReach_of_sameSV ⟨rfl, (S.cut.vert_eq_iff _ _).1 hcut⟩)
end GNW.CMap.TorusCoords
end

-- === MOD 210: GNW.TorusSixData ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public structure SixData (τ : M.TorusCoords) where
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  hn : 1 ≤ n
  A : Finset D
  B : Finset D
  hA : M.IsFamily A
  hB : M.IsFamily B
  a : ℤ × ℤ
  b : ℤ × ℤ
  hAa : ∀ C ∈ M.famCycles A, τ.cls C = a
  hBb : ∀ C ∈ M.famCycles B, τ.cls C = b
  hAk : (M.famCycles A).card = n + 1
  hBk : (M.famCycles B).card = n + 1
  ha : det a (τ.curveCls S) = 1
  hb : det b (τ.curveCls S) = 1
  e : ℤ
  he : 1 ≤ e
  hab : a - b = e • τ.curveCls S
namespace SixData
variable {τ : M.TorusCoords}
theorem exists_of (hτ : τ.IsGood) {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple) (hN : 1 ≤ n)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hAk : (M.famCycles A).card = n + 1) (hBk : (M.famCycles B).card = n + 1)
    (hAc : ∀ C ∈ M.famCycles A, det (τ.cls C) (τ.curveCls S) = 1)
    (hBc : ∀ C ∈ M.famCycles B, det (τ.cls C) (τ.curveCls S) = 1)
    (hne : τ.cls A ≠ τ.cls B) : Nonempty (SixData τ) := by
  obtain ⟨a, hAa, ha⟩ := sixa_exists_famCycles_cls hτ hA hAk hAc
  obtain ⟨b, hBb, hb⟩ := sixa_exists_famCycles_cls hτ hB hBk hBc
  have hclsA := sixa_cls_eq_card_smul (τ := τ) hA hAa
  have hclsB := sixa_cls_eq_card_smul (τ := τ) hB hBb
  rw [hAk] at hclsA
  rw [hBk] at hclsB
  have hab0 : det (a - b) (τ.curveCls S) = 0 := by
    simp only [det, Prod.fst_sub, Prod.snd_sub] at ha hb ⊢
    linear_combination ha - hb
  have hw := sixa_eq_smul_of_det ha hab0
  have he0 : det a (a - b) ≠ 0 := by
    intro h0
    apply hne
    have hab' : a = b := by
      rw [← sub_eq_zero, hw, h0, zero_smul]
    rw [hclsA, hclsB, hab']
  rcases lt_or_gt_of_ne he0 with hlt | hgt
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := B, B := A, hA := hB, hB := hA, a := b
      b := a, hAa := hBb, hBb := hAa, hAk := hBk, hBk := hAk, ha := hb, hb := ha
      e := -det a (a - b), he := by omega, hab := by rw [neg_smul, ← hw, neg_sub] }⟩
  · exact ⟨{
      n := n, S := S, hS := hS, hn := hN, A := A, B := B, hA := hA, hB := hB, a := a
      b := b, hAa := hAa, hBb := hBb, hAk := hAk, hBk := hBk, ha := ha, hb := hb
      e := det a (a - b), he := by omega, hab := hw }⟩
variable (E : SixData τ)
theorem cls_A : τ.cls E.A = ((E.n + 1 : ℕ) : ℤ) • E.a := by
  rw [sixa_cls_eq_card_smul E.hA E.hAa, E.hAk]
theorem cls_B : τ.cls E.B = ((E.n + 1 : ℕ) : ℤ) • E.b := by
  rw [sixa_cls_eq_card_smul E.hB E.hBb, E.hBk]
theorem tight_A : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.A) (τ.curveCls E.S) := by
  rw [E.cls_A, sixa_det_smul_left, E.ha, mul_one]
theorem tight_B : ((E.n + 1 : ℕ) : ℤ) = det (τ.cls E.B) (τ.curveCls E.S) := by
  rw [E.cls_B, sixa_det_smul_left, E.hb, mul_one]
theorem posCross_A (hτ : τ.IsGood) : PosCross E.S E.A :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hA E.S E.tight_A i
theorem posCross_B (hτ : τ.IsGood) : PosCross E.S E.B :=
  fun i => sixa_sum_sector_flow_of_tight hτ E.hB E.S E.tight_B i
theorem sixd_det_a_b : det E.a E.b = -E.e := by
  have hb' : E.b = E.a - E.e • τ.curveCls E.S := by rw [← E.hab, sub_sub_cancel]
  rw [hb', det_sub_right, det_self, sixa_det_smul_right, E.ha]
  ring
theorem det_cls_A_B : det (τ.cls E.A) (τ.cls E.B) ≠ 0 := by
  rw [E.cls_A, E.cls_B, sixa_det_smul_left, sixa_det_smul_right, E.sixd_det_a_b]
  have he := E.he
  have hN : (0 : ℤ) < ((E.n + 1 : ℕ) : ℤ) := by positivity
  exact mul_ne_zero hN.ne' (mul_ne_zero hN.ne' (by omega))
theorem det_a_a : det (τ.cls E.A) E.a = 0 := by
  rw [E.cls_A, sixa_det_smul_left, det_self, mul_zero]
theorem det_B_a : det (τ.cls E.B) E.a = ((E.n + 1 : ℕ) : ℤ) * E.e := by
  rw [E.cls_B, sixa_det_smul_left, sixa_det_comm, E.sixd_det_a_b, neg_neg]
theorem sixd_height_lGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hpos : PosCross E.S C) (k : ℤ) : ψ (τ.lGap E.S k).1 = ψ (τ.lGap E.S 0).1 + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hC.lGap_succ E.hS hpos, ih]; ring
  | pred i ih =>
    have h1 := hC.lGap_succ E.hS hpos (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    linarith
theorem exists_heightA (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.A ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.A E.hA.balanced
  have hH : τ.IsHeight E.A h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_A hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_a_a]; ring
theorem exists_heightB (hτ : τ.IsGood) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight E.B ψ ∧ (∀ k, ψ (τ.lGap E.S k).1 = k) ∧
      ∀ k, ψ (τ.rGap E.S E.a k).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ E.B E.hB.balanced
  have hH : τ.IsHeight E.B h := ⟨hrot, hsh⟩
  have hL := E.sixd_height_lGap hH (E.posCross_B hτ)
  refine ⟨fun F => h F + -h (τ.lGap E.S 0).1, hH.add_const _, fun k => ?_, fun k => ?_⟩
  · show h (τ.lGap E.S k).1 + -h (τ.lGap E.S 0).1 = k
    rw [hL k]; ring
  · show h (τ.rGap E.S E.a k).1 + -h (τ.lGap E.S 0).1 = k + ((E.n + 1 : ℕ) : ℤ) * E.e
    rw [hH.rGap (S := E.S) E.a k, hL k, E.det_B_a]; ring
theorem inStrip_rGap (hτ : τ.IsGood) (k : ℤ) : τ.InStrip E.S (τ.rGap E.S E.a k) :=
  InStripD.inStrip E.hS (srg_inStripD_rGap hτ E.hS E.hA E.tight_A E.hAa E.ha k)
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 211: GNW.TorusSixLevelBase ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}
lemma sl_sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one']
  have h1 := sIdx_val n (k + 1)
  have h2 := sIdx_val n k
  have key : ((((sIdx n k : ℕ) + 1 % (n + 1)) % (n + 1) : ℕ) : ℤ) = (k + 1) % ((n : ℤ) + 1) := by
    push_cast
    rw [h2, ← Int.add_emod]
  exact_mod_cast h1.trans key.symm
lemma sl_sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  apply Fin.ext
  have h1 := sIdx_val n (k + (n + 1))
  have h2 := sIdx_val n k
  have h3 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h3] at h1
  exact_mod_cast h1.trans h2.symm
lemma sl_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma sl_cover_φ_pow_fst (m : ℕ) (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).1 = (M.φ ^ m) p.1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, cover_φ_apply, ih, pow_succ', Perm.mul_apply]
lemma sl_ι_cover_φ_pow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (m : ℕ)
    (p : D × ℤ × ℤ) : ((τ.cover.φ ^ m) p).2 - G ((τ.cover.φ ^ m) p).1 = p.2 - G p.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, cover_φ_apply, hG, ← ih]
    exact add_sub_add_right_eq_sub _ _ _
lemma sl_cover_face_eq_iff {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} :
    τ.cover.face p = τ.cover.face q ↔ M.face p.1 = M.face q.1 ∧ p.2 - G p.1 = q.2 - G q.1 := by
  constructor
  · intro h
    have hsc := (τ.cover.face_eq_iff p q).1 h
    refine ⟨sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1) (fun r => ?_) hsc,
      sl_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1) (fun r => ?_) hsc⟩
    · simp only [cover_φ_apply, M.face_φ]
    · simp only [cover_φ_apply]
      rw [hG]
      abel
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 h1).exists_nat_pow_eq
    have a1 : ((τ.cover.φ ^ m) p).1 = q.1 := (sl_cover_φ_pow_fst m p).trans hm
    have a2 := (sl_ι_cover_φ_pow hG m p).trans h2
    rw [a1] at a2
    have e : (τ.cover.φ ^ m) p = q := Prod.ext a1 ((sub_left_inj).1 a2)
    rw [← e]
    exact (τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)
lemma sl_eq_of_cover_face_eq {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q)
    (h1 : p.1 = q.1) : p = q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h2 := ((sl_cover_face_eq_iff hG).1 h).2
  rw [h1] at h2
  exact Prod.ext h1 ((sub_left_inj).1 h2)
lemma sl_cover_face_pow (m : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ m) p) = τ.cover.face p :=
  ((τ.cover.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ m)).symm
lemma sl_segDisp_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (i : Fin (n + 1)) :
    τ.segDisp S i = G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
  unfold segDisp
  rw [← S.pow_segLen i, potential_pow hG]
  abel
lemma sl_cylReach_cover_φ_pow {p : D × ℤ × ℤ} {m : ℕ}
    (h : ∀ j < m, S.cut.φ ((M.φ ^ j) p.1) = M.φ ((M.φ ^ j) p.1)) :
    τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  induction m with
  | zero =>
    simp only [pow_zero, Perm.one_apply]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    refine (ih fun j hj => h j (by omega)).trans ?_
    have hm := h m (by omega)
    rw [← sl_cover_φ_pow_fst (τ := τ) m p] at hm
    set r := (τ.cover.φ ^ m) p with hr
    have e : (τ.cover.φ ^ (m + 1)) p = (S.cut.σ (τ.cover.α r).1, (τ.cover.α r).2) := by
      rw [pow_succ', Perm.mul_apply, ← hr]
      exact Prod.ext hm.symm rfl
    rw [e]
    exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single (Or.inl rfl))
lemma sl_cut_φ_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) : S.cut.φ z = M.φ z := by
  apply VFCurve.cut_φ_of_ne
  intro j
  constructor
  · intro h
    apply hz (j - 1)
    rw [← S.face_α_inC j, ← h, M.α_α']
  · intro h
    apply hz j
    rw [← S.face_α_outC j, ← h, M.α_α']
lemma sl_reach_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} {i : Fin (n + 1)} {x y : D}
    (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hp : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ τ.CylReach S p ((τ.cover.φ ^ m) p) := by
  classical
  have hex' : ∃ m : ℕ, (M.φ ^ m) p.1 = x := let ⟨m, hm, _⟩ := hex; ⟨m, hm⟩
  obtain ⟨m0, hm0, hy⟩ := hex
  refine ⟨Nat.find hex', Nat.find_spec hex', sl_cylReach_cover_φ_pow fun j hj => ?_⟩
  have hjx : (M.φ ^ j) p.1 ≠ x := Nat.find_min hex' hj
  have hjy : (M.φ ^ j) p.1 ≠ y := hy j (lt_of_lt_of_le hj (Nat.find_min' hex' hm0))
  have hw : M.φ.SameCycle (M.α (S.outC i)) ((M.φ ^ j) p.1) := by
    rw [← M.face_eq_iff, S.face_α_outC, ← hp]
    exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j)
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjx hjy
  · exact VFCurve.cut_φ_agree_on_face hS i _ hw hjy hjx
theorem sl_cylReach_of_sface_eq (hS : S.IsSimple) {p q : D × ℤ × ℤ}
    (h : τ.sface S p = τ.sface S q) : τ.CylReach S p q := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have h1 : τ.cover.face p = τ.cover.face q := congrArg Prod.fst h
  have h2 : S.cut.face p.1 = S.cut.face q.1 := congrArg Prod.snd h
  have hMf : M.face p.1 = M.face q.1 := ((sl_cover_face_eq_iff hG).1 h1).1
  by_cases hv : ∃ i, M.face p.1 = S.face i
  · obtain ⟨i, hi⟩ := hv
    have hqi : M.face q.1 = S.face i := hMf.symm.trans hi
    have key : ∀ x y, ((x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
        (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i))) →
        (∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) →
        (∃ m : ℕ, (M.φ ^ m) q.1 = x ∧ ∀ k < m, (M.φ ^ k) q.1 ≠ y) → τ.CylReach S p q := by
      intro x y hxy hpx hqx
      obtain ⟨m, hm, hr⟩ := sl_reach_anchor (τ := τ) hS hxy hi hpx
      obtain ⟨m', hm', hr'⟩ := sl_reach_anchor (τ := τ) hS hxy hqi hqx
      have heq : (τ.cover.φ ^ m) p = (τ.cover.φ ^ m') q :=
        sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, sl_cover_face_pow, h1])
          (by rw [sl_cover_φ_pow_fst, sl_cover_φ_pow_fst, hm, hm'])
      rw [heq] at hr
      exact hr.trans (cylReach_symm hr')
    rcases VFCurve.cut_face_of_mem hS hi with hc | hc
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_inC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_inC_iff hS hqi).1 (h2.symm.trans hc))
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩) ((VFCurve.cut_face_eq_outC_iff hS hi).1 hc)
        ((VFCurve.cut_face_eq_outC_iff hS hqi).1 (h2.symm.trans hc))
  · push_neg at hv
    obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
    have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sl_cylReach_cover_φ_pow fun j _ =>
      sl_cut_φ_of_not_mem fun i hi => hv i (by
        rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
    have heq : (τ.cover.φ ^ m) p = q :=
      sl_eq_of_cover_face_eq (by rw [sl_cover_face_pow, h1]) (by rw [sl_cover_φ_pow_fst, hm])
    rwa [heq] at hr
theorem inStripD_of_inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ}
    (h : τ.InStrip S (τ.sface S p)) : τ.InStripD S p := by
  obtain ⟨q, hq, hqe⟩ := (inStrip_iff hS _).1 h
  exact hq.cylReach (sl_cylReach_of_sface_eq hS hqe)
lemma sface_σ_inC (hS : S.IsSimple) (k : ℤ) :
    τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) = τ.lGap S k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold lGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.cornerFace (S.inC (i + 1)) = M.face (M.α (S.outC i))
      rw [← S.same_face, M.cornerFace_eq]
    · show τ.sPos S (k + 1) - G (M.σ (S.inC (i + 1))) =
        (τ.sPos S k + τ.ω (S.outC i)) - G (M.α (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.outC i))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.σ (S.inC (i + 1))) = S.cut.face (M.α (S.outC i))
    rw [← VFCurve.cut_σ_outC hS (i + 1)]
    show S.cut.cornerFace (S.outC (i + 1)) = S.cut.face (S.cut.α (S.outC i))
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS (i + 1) i]
lemma sface_α_inC (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    τ.sface S (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T)) = τ.rGap S T k := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsucc := τ.sPos_succ S k
  rw [sl_sIdx_succ k]
  unfold rGap
  generalize sIdx n k = i at hsucc ⊢
  refine Prod.ext ?_ ?_
  · show τ.cover.face _ = τ.cover.face _
    rw [sl_cover_face_eq_iff hG]
    refine ⟨?_, ?_⟩
    · show M.face (M.α (S.inC (i + 1))) = M.face (M.σ (S.outC i))
      rw [S.face_α_inC, add_sub_cancel_right]
      rfl
    · show (τ.sPos S (k + 1) + T + τ.ω (S.inC (i + 1))) - G (M.α (S.inC (i + 1))) =
        (τ.sPos S k + T) - G (M.σ (S.outC i))
      rw [hsucc, sl_segDisp_eq hG i]
      have := hG (M.α (S.inC (i + 1)))
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
  · show S.cut.face (M.α (S.inC (i + 1))) = S.cut.face (M.σ (S.outC i))
    rw [← VFCurve.cut_cornerFace_inC_eq_face hS i]
    show S.cut.face (S.cut.α (S.inC (i + 1))) = S.cut.cornerFace (S.inC i)
    rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS (i + 1) i]
lemma inStripD_lGap (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) := by
  have step : ∀ k : ℤ, τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
      (τ.cover.α (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1))) := by
    intro k
    have h1 : τ.CylReach S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
        (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) :=
      sl_cylReach_of_sface_eq hS (sface_σ_inC hS k).symm
    have h2 : τ.CylReach S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))
        (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) := by
      apply cylReach_of_sameSV
      refine ⟨rfl, ?_⟩
      rw [← VFCurve.cut_σ_outC hS]
      exact ((Perm.SameCycle.refl _ _).apply_right).symm
    exact (h1.trans h2).tail (Or.inr rfl)
  induction k using Int.induction_on with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact ih.cylReach (step i)
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    exact ih.cylReach (cylReach_symm this)
lemma inStripD_outC (hS : S.IsSimple) (k : ℤ) :
    τ.InStripD S (S.outC (sIdx n k), τ.sPos S k) := by
  have := (inStripD_lGap (τ := τ) hS k).α
  rwa [τ.cover.α_α] at this
namespace SixData
variable (E : SixData τ)
lemma N_two : (2 : ℤ) ≤ (E.n : ℤ) + 1 := by have := E.hn; omega
lemma inStripD_inC (hτ : τ.IsGood) (k : ℤ) :
    τ.InStripD E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) := by
  have h1 : τ.InStripD E.S (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) :=
    inStripD_of_inStrip E.hS (E.inStrip_rGap hτ k)
  refine h1.cylReach (cylReach_of_sameSV ⟨rfl, ?_⟩)
  rw [← VFCurve.cut_σ_inC E.hS]
  exact ((Perm.SameCycle.refl _ _).apply_right).symm
public noncomputable abbrev ht : τ.SFace E.S → ℤ := τ.hR E.S E.a
lemma ht_lip (hτ : τ.IsGood) {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X)
    (h : (τ.stripGraph E.S).Adj X Y) : |E.ht X - E.ht Y| ≤ 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hf := fL_lip E.hS hψs hψL hX h
  have hg := gR_lip E.hS (E.inStrip_rGap hτ) hψs hψR hX h
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hf hg)
lemma ht_lGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.lGap E.S k) = k := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  obtain ⟨h1, h2⟩ := fL_lt_gR_lGap E.hS (E.inStrip_rGap hτ) hψs hψL hψR k
  show min _ _ = k
  rw [h1]
  exact min_eq_left (by omega)
lemma ht_rGap (hτ : τ.IsGood) (k : ℤ) : E.ht (τ.rGap E.S E.a k) = k + 1 := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  obtain ⟨χ, hχ, hχL, hχR⟩ := E.exists_heightB hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  have hχs := hχ.sLip (S := E.S) E.hB
  have hNe : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) * E.e := by
    have := E.he; have := E.N_two; push_cast; nlinarith
  obtain ⟨h1, h2⟩ := gR_lt_fL_rGap E.hS (E.inStrip_rGap hτ) hψs hψR hχs hχL
    (fun k => by rw [hχR k]; omega) k
  show min _ _ = k + 1
  rw [h1]
  exact min_eq_right (by omega)
lemma ht_sshift (hτ : τ.IsGood) {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    E.ht (τ.sshift E.S (τ.curveCls E.S) X) = E.ht X + ((E.n : ℤ) + 1) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA hτ
  have hψs := hψ.sLip (S := E.S) E.hA
  show min _ _ = min _ _ + _
  rw [fL_shift E.hS hψs hψL hX, gR_shift E.hS (E.inStrip_rGap hτ) hψs hψR E.ha hX,
    min_add_add_right]
lemma ht_shift_dart (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) = E.ht (τ.sface E.S p) + j * ((E.n : ℤ) + 1) := by
  have key : ∀ j : ℤ, E.ht (τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S)) =
      E.ht (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) + ((E.n : ℤ) + 1) := by
    intro j
    have hin : τ.InStrip E.S (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) :=
      (hp.shift E.hS j).inStrip E.hS
    have e : τ.sface E.S (p.1, p.2 + (j + 1) • τ.curveCls E.S) =
        τ.sshift E.S (τ.curveCls E.S) (τ.sface E.S (p.1, p.2 + j • τ.curveCls E.S)) := by
      rw [show p.2 + (j + 1) • τ.curveCls E.S = p.2 + j • τ.curveCls E.S + τ.curveCls E.S by
        rw [add_smul, one_smul, add_assoc]]
      rfl
    rw [e, E.ht_sshift hτ hin]
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [key, ih]; ring
  | pred i ih =>
    have := key (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [this] at ih
    linarith
lemma ht_near (hτ : τ.IsGood) {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hpq : SameSV E.S p q)
    {X Y : τ.SFace E.S} (hX : τ.SAt E.S X p) (hY : τ.SAt E.S Y q) : |E.ht X - E.ht Y| ≤ 1 := by
  by_cases hXY : X = Y
  · rw [hXY, sub_self, abs_zero]; exact zero_le_one
  · have hXin : τ.InStrip E.S X := by
      rcases hX with rfl | rfl
      · exact hp.inStrip E.hS
      · exact hp.α.inStrip E.hS
    exact E.ht_lip hτ hXin ⟨hXY, p, q, hpq, hX, hY⟩
public noncomputable def Lay (r : ℤ) : Finset D := by
  classical
  exact Finset.univ.filter fun d => ∃ z : ℤ × ℤ, τ.InStripD E.S (d, z) ∧
    E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
    ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r
lemma ht_shift_dart_α (hτ : τ.IsGood) {p : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (j : ℤ) :
    E.ht (τ.sface E.S (τ.cover.α (p.1, p.2 + j • τ.curveCls E.S))) =
      E.ht (τ.sface E.S (τ.cover.α p)) + j * ((E.n : ℤ) + 1) := by
  have e : τ.cover.α (p.1, p.2 + j • τ.curveCls E.S) =
      ((τ.cover.α p).1, (τ.cover.α p).2 + j • τ.curveCls E.S) := by
    simp only [cover_α_apply, Prod.mk.injEq, true_and]
    exact add_right_comm _ _ _
  rw [e]
  exact E.ht_shift_dart hτ hp.α j
lemma eq_shift_dart (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z z' : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (hp' : τ.InStripD E.S (d, z')) :
    ∃ k : ℤ, z' = z + k • τ.curveCls E.S :=
  InStripD.eq_shift hτ hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hp hp' rfl
lemma mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    d ∈ E.Lay r ↔ E.ht (τ.sface E.S (τ.cover.α (d, z))) = E.ht (τ.sface E.S (d, z)) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (τ.cover.α (d, z))) - r := by
  classical
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z', hp', h1, h2⟩
    obtain ⟨k, rfl⟩ := E.eq_shift_dart hτ hZ hp hp'
    have a1 := E.ht_shift_dart hτ hp k
    have a2 := E.ht_shift_dart_α hτ hp k
    simp only at a1 a2
    rw [a1, a2] at h1
    rw [a2] at h2
    refine ⟨by linarith, ?_⟩
    have h3 : ((E.n : ℤ) + 1) ∣ k * ((E.n : ℤ) + 1) := dvd_mul_left _ _
    have := dvd_sub h2 h3
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) + k * ((E.n : ℤ) + 1) - r -
      k * ((E.n : ℤ) + 1) = E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this
  · rintro ⟨h1, h2⟩
    exact ⟨z, hp, h1, h2⟩
lemma α_mem_Lay_iff (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.α d ∈ E.Lay r ↔ E.ht (τ.sface E.S (d, z)) = E.ht (τ.sface E.S (τ.cover.α (d, z))) + 1 ∧
      ((E.n : ℤ) + 1) ∣ E.ht (τ.sface E.S (d, z)) - r := by
  have hq : τ.InStripD E.S (M.α d, z + τ.ω d) := hp.α
  rw [E.mem_Lay_iff hτ hZ hq r]
  have e1 : τ.cover.α (M.α d, z + τ.ω d) = (d, z) := τ.cover.α_α (d, z)
  rw [e1]
  rfl
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 212: GNW.TorusSixLevelFlow ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma six_ediv_step {N : ℤ} (hN : 0 < N) (x y : ℤ) (hxy : x = y + 1) :
    x / N - y / N = if N ∣ x then 1 else 0 := by
  subst hxy
  have h1 := Int.emod_add_mul_ediv y N
  have h2 := Int.emod_nonneg y hN.ne'
  have h3 := Int.emod_lt_of_pos y hN
  generalize y % N = s at h1 h2 h3
  generalize y / N = q at h1 h2 h3 ⊢
  subst h1
  by_cases hs : s + 1 = N
  · have e : (s + N * q + 1) / N = q + 1 ∧ (s + N * q + 1) % N = 0 :=
      (Int.ediv_emod_unique hN).2 ⟨by linear_combination -hs, le_refl _, hN⟩
    rw [if_pos (Int.dvd_iff_emod_eq_zero.2 e.2), e.1]
    ring
  · have e : (s + N * q + 1) / N = q ∧ (s + N * q + 1) % N = s + 1 :=
      (Int.ediv_emod_unique hN).2 ⟨by ring, by omega, by omega⟩
    rw [if_neg (by rw [Int.dvd_iff_emod_eq_zero, e.2]; omega), e.1]
    ring
lemma six_flow_arith {N : ℤ} (hN : 0 < N) {A B r : ℤ} (h : |B - A| ≤ 1) :
    ((if A = B + 1 ∧ N ∣ A - r then 1 else 0) - (if B = A + 1 ∧ N ∣ B - r then 1 else 0) : ℤ) =
      (A - r) / N - (B - r) / N := by
  rw [abs_le] at h
  rcases (by omega : A = B ∨ A = B + 1 ∨ B = A + 1) with e | e | e
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, e]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = if N ∣ A - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    rw [i1, i2, six_ediv_step hN (A - r) (B - r) (by omega)]
    ring
  · have i1 : (if A = B + 1 ∧ N ∣ A - r then (1 : ℤ) else 0) = 0 :=
      if_neg (fun h' => absurd h'.1 (by omega))
    have i2 : (if B = A + 1 ∧ N ∣ B - r then (1 : ℤ) else 0) = if N ∣ B - r then 1 else 0 :=
      if_congr ⟨fun h' => h'.2, fun h' => ⟨e, h'⟩⟩ rfl rfl
    rw [i1, i2, ← six_ediv_step hN (B - r) (A - r) (by omega)]
    ring
lemma six_sIdx_eq_iff (n : ℕ) (x y : ℤ) : sIdx n x = sIdx n y ↔ ((n : ℤ) + 1) ∣ x - y := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
lemma six_sIdx_natCast (n : ℕ) (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  apply Fin.ext
  have h1 := sIdx_val n ((i : ℕ) : ℤ)
  have h2 : ((i : ℕ) : ℤ) % ((n : ℤ) + 1) = ((i : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)
  rw [h2] at h1
  exact_mod_cast h1
namespace SixData
variable (E : SixData τ)
public abbrev sv (k : ℤ) : M.Vertex := E.S.vertex (sIdx E.n k)
lemma sv_eq_iff (x y : ℤ) : E.sv x = E.sv y ↔ ((E.n : ℤ) + 1) ∣ x - y := by
  rw [← six_sIdx_eq_iff]
  exact E.hS.1.eq_iff
lemma sv_ne (r : ℤ) : E.sv r ≠ E.sv (r - 1) := by
  rw [Ne, sv_eq_iff, show r - (r - 1) = 1 by ring]
  intro h
  have := Int.le_of_dvd one_pos h
  have := E.N_two
  omega
lemma Lay_congr {r r' : ℤ} (h : ((E.n : ℤ) + 1) ∣ r - r') : E.Lay r = E.Lay r' := by
  classical
  ext d
  unfold Lay
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h1
    have := dvd_add h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r + (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' by ring] at this
  · intro h1
    have := dvd_sub h1 h
    rwa [show E.ht (τ.sface E.S (τ.cover.α (d, z))) - r' - (r - r') =
      E.ht (τ.sface E.S (τ.cover.α (d, z))) - r by ring] at this
lemma sector_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k) → E.ht X = k - 1 ∨ E.ht X = k := by
  have h0 := inStripD_outC (τ := τ) E.hS k
  have hsv : SameSV E.S (E.S.outC (sIdx E.n k), τ.sPos E.S k) (d, τ.sPos E.S k) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_outC_iff E.hS _ d).2 hd).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have h1 := E.ht_near hτ hp hsv.symm hX (Or.inr rfl : τ.SAt E.S (τ.lGap E.S k) _)
  have hq : SameSV E.S (d, τ.sPos E.S k) (M.σ (E.S.inC (sIdx E.n k)), τ.sPos E.S k) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_outC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have e := sface_σ_inC (τ := τ) E.hS (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hq hX (Or.inl e.symm)
  rw [E.ht_lGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega
lemma R_lift (hτ : τ.IsGood) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) :
    τ.InStripD E.S (d, τ.sPos E.S k + E.a) ∧
      ∀ X, τ.SAt E.S X (d, τ.sPos E.S k + E.a) → E.ht X = k ∨ E.ht X = k + 1 := by
  have h0 := E.inStripD_inC hτ k
  have hsv : SameSV E.S (E.S.inC (sIdx E.n k), τ.sPos E.S k + E.a) (d, τ.sPos E.S k + E.a) :=
    ⟨rfl, (CMap.vert_eq_iff _ _ _).1 ((VFCurve.cut_vert_eq_inC_iff E.hS _ d).2 ⟨hv, hd⟩).symm⟩
  have hp : τ.InStripD E.S (d, τ.sPos E.S k + E.a) := h0.cylReach (cylReach_of_sameSV hsv)
  refine ⟨hp, fun X hX => ?_⟩
  have hq : SameSV E.S (d, τ.sPos E.S k + E.a) (M.σ (E.S.outC (sIdx E.n k)), τ.sPos E.S k + E.a) := by
    refine ⟨rfl, hsv.2.symm.trans ?_⟩
    rw [← VFCurve.cut_σ_inC E.hS]
    exact (Perm.SameCycle.refl _ _).apply_right
  have h1 := E.ht_near hτ hp hq hX (Or.inl rfl : τ.SAt E.S (τ.rGap E.S E.a k) _)
  have e := sface_α_inC (τ := τ) E.hS E.a (k - 1)
  rw [sub_add_cancel] at e
  have h2 := E.ht_near hτ hp hsv.symm hX (Or.inr e.symm)
  rw [E.ht_rGap hτ] at h1 h2
  rw [abs_le] at h1 h2
  omega
lemma lift_of_mem {d : D} {r : ℤ} (hd : d ∈ E.Lay r) : ∃ z, τ.InStripD E.S (d, z) := by
  classical
  unfold Lay at hd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
  obtain ⟨z, hz, -⟩ := hd
  exact ⟨z, hz⟩
lemma lift_of_mem_or {d : D} {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ z, τ.InStripD E.S (d, z) := by
  rcases hd with hd | hd
  · exact E.lift_of_mem hd
  · obtain ⟨z, hz⟩ := E.lift_of_mem hd
    have := hz.α
    simp only [cover_α_apply, CMap.α_α'] at this
    exact ⟨_, this⟩
lemma lay_pair (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) {r : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ∃ t, ((E.n : ℤ) + 1) ∣ t - r ∧
      ((E.ht (τ.sface E.S (τ.cover.α (d, z))) = t ∧ E.ht (τ.sface E.S (d, z)) = t - 1) ∨
        (E.ht (τ.sface E.S (τ.cover.α (d, z))) = t - 1 ∧ E.ht (τ.sface E.S (d, z)) = t)) := by
  rcases hd with hd | hd
  · obtain ⟨h1, h2⟩ := (E.mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inl ⟨rfl, by omega⟩⟩
  · obtain ⟨h1, h2⟩ := (E.α_mem_Lay_iff hτ hZ hp r).1 hd
    exact ⟨_, h2, Or.inr ⟨by omega, rfl⟩⟩
theorem lay_level (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D}
    (h : E.S.cut.vert d = E.S.cut.vert d') {r r' : ℤ}
    (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') :
    ((E.n : ℤ) + 1) ∣ r - r' := by
  obtain ⟨z, hp⟩ := E.lift_of_mem_or hd
  have hsv : SameSV E.S (d, z) (d', z) := ⟨rfl, (CMap.vert_eq_iff _ _ _).1 h⟩
  have hp' : τ.InStripD E.S (d', z) := hp.cylReach (cylReach_of_sameSV hsv)
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp hd
  obtain ⟨t', ht1', ht2'⟩ := E.lay_pair hτ hZ hp' hd'
  have a1 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a2 := E.ht_near hτ hp hsv (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  have a3 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d', z)) _)
  have a4 := E.ht_near hτ hp hsv (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d', z))) _)
  rw [abs_le] at a1 a2 a3 a4
  have htt : t = t' := by omega
  subst htt
  have := dvd_sub ht1' ht1
  rwa [show t - r' - (t - r) = r - r' by ring] at this
theorem lay_sector (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - k := by
  obtain ⟨hp, hX⟩ := E.sector_lift hτ hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k := by omega
  subst htk
  exact dvd_sub_comm.1 ht1
theorem lay_R (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {k : ℤ} {d : D} (hv : M.vert d = E.sv k)
    (hd : d ∉ E.S.sector (sIdx E.n k)) {r : ℤ} (h : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r) :
    ((E.n : ℤ) + 1) ∣ r - (k + 1) := by
  obtain ⟨hp, hX⟩ := E.R_lift hτ hv hd
  obtain ⟨t, ht1, ht2⟩ := E.lay_pair hτ hZ hp h
  have b1 := hX _ (Or.inl rfl)
  have b2 := hX _ (Or.inr rfl)
  have htk : t = k + 1 := by omega
  subst htk
  exact dvd_sub_comm.1 ht1
theorem α_not_mem_Lay (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {r r' : ℤ}
    (hd : d ∈ E.Lay r) : M.α d ∉ E.Lay r' := by
  intro h'
  obtain ⟨z, hp⟩ := E.lift_of_mem hd
  have h1 := ((E.mem_Lay_iff hτ hZ hp r).1 hd).1
  have h2 := ((E.α_mem_Lay_iff hτ hZ hp r').1 h').1
  omega
lemma flow_Lay_eq (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d : D} {z : ℤ × ℤ}
    (hp : τ.InStripD E.S (d, z)) (r : ℤ) :
    M.flow (E.Lay r) d = (E.ht (τ.sface E.S (τ.cover.α (d, z))) - r) / ((E.n : ℤ) + 1) -
      (E.ht (τ.sface E.S (d, z)) - r) / ((E.n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have hn := E.ht_near hτ hp ⟨rfl, Perm.SameCycle.refl _ _⟩
    (Or.inl rfl : τ.SAt E.S (τ.sface E.S (d, z)) _)
    (Or.inr rfl : τ.SAt E.S (τ.sface E.S (τ.cover.α (d, z))) _)
  unfold CMap.flow
  simp only [E.mem_Lay_iff hτ hZ hp r, E.α_mem_Lay_iff hτ hZ hp r]
  exact six_flow_arith hN hn
lemma vert_cut_σ (d : D) : M.vert (E.S.cut.σ d) = M.vert d :=
  VFCurve.vert_eq_of_cut_vert_eq (E.S.cut.vert_σ d)
lemma sface_cover_α (d : D) (z : ℤ × ℤ) :
    τ.sface E.S (τ.cover.α (d, z)) = (τ.cover.face (M.σ d, z), E.S.cut.face (E.S.cut.σ d)) := by
  refine Prod.ext ?_ ?_
  · show τ.cover.face (τ.cover.α (d, z)) = τ.cover.face (M.σ d, z)
    rw [← τ.cover.face_φ (τ.cover.α (d, z)), CMap.φ_apply, τ.cover.α_α']
    rfl
  · show E.S.cut.face (M.α d) = E.S.cut.face (E.S.cut.σ d)
    rw [← E.S.cut.face_φ (M.α d), CMap.φ_apply, VFCurve.cut_α, M.α_α']
lemma sum_tele (v : M.Vertex) (z : D → ℤ × ℤ)
    (hzσ : ∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) (G : τ.SFace E.S → ℤ) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (d, z d))) =
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (G (τ.sface E.S (τ.cover.α (d, z d))) - G (τ.sface E.S (E.S.cut.σ d, z d))) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  symm
  refine Finset.sum_equiv E.S.cut.σ (fun d => ?_) (fun d hd => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E.vert_cut_σ]
  · rw [hzσ d (Finset.mem_filter.1 hd).2]
theorem flow_Lay_sum (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (r : ℤ) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
      (if v = E.sv r then 1 else 0) - (if v = E.sv (r - 1) then 1 else 0) := by
  classical
  have hN : (0 : ℤ) < (E.n : ℤ) + 1 := by have := E.N_two; omega
  have tele : ∀ z : D → ℤ × ℤ, (∀ d, M.vert d = v → τ.InStripD E.S (d, z d)) →
      (∀ d, M.vert d = v → z (E.S.cut.σ d) = z d) →
      ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow (E.Lay r) d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
          ((E.ht (τ.sface E.S (τ.cover.α (d, z d))) - r) / ((E.n : ℤ) + 1) -
            (E.ht (τ.sface E.S (E.S.cut.σ d, z d)) - r) / ((E.n : ℤ) + 1)) := by
    intro z hz hzσ
    rw [Finset.sum_congr rfl (fun d hd =>
      E.flow_Lay_eq hτ hZ (hz d (Finset.mem_filter.1 hd).2) r)]
    exact E.sum_tele v z hzσ (fun X => (E.ht X - r) / ((E.n : ℤ) + 1))
  have hzero : ∀ c (w : ℤ × ℤ), E.S.cut.σ c = M.σ c →
      τ.sface E.S (τ.cover.α (c, w)) = τ.sface E.S (E.S.cut.σ c, w) := by
    intro c w h
    rw [E.sface_cover_α]
    show _ = (τ.cover.face (E.S.cut.σ c, w), E.S.cut.face (E.S.cut.σ c))
    rw [h]
  by_cases hv : ∃ i, v = E.S.vertex i
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, sIdx E.n k = i := ⟨_, six_sIdx_natCast E.n i⟩
    set i := sIdx E.n k with hi
    let z : D → ℤ × ℤ := fun d => if d ∈ E.S.sector i then τ.sPos E.S k else τ.sPos E.S k + E.a
    have hz : ∀ d, M.vert d = E.S.vertex i → τ.InStripD E.S (d, z d) := by
      intro d hd
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, if_pos hs]
        exact (E.sector_lift hτ hs).1
      · simp only [z, if_neg hs]
        exact (E.R_lift hτ hd hs).1
    have hzσ : ∀ d, M.vert d = E.S.vertex i → z (E.S.cut.σ d) = z d := by
      intro d _
      by_cases hs : d ∈ E.S.sector i
      · simp only [z, if_pos hs, if_pos (VFCurve.cut_σ_mem_sector E.hS hs)]
      · have hs' : E.S.cut.σ d ∉ E.S.sector i := by
          intro h
          apply hs
          rw [← VFCurve.cut_vert_eq_outC_iff E.hS] at h ⊢
          rw [← h, E.S.cut.vert_σ]
        simp only [z, if_neg hs, if_neg hs']
    have hσc : ∀ c, M.vert c = E.S.vertex i → c ≠ E.S.outC i → c ≠ E.S.inC i →
        E.S.cut.σ c = M.σ c := by
      intro c hc h1 h2
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => ?_, fun h => ?_⟩)
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_inC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h2 h
      · have hj : j = i :=
          E.hS.1 ((VFCurve.vert_outC E.S j).symm.trans ((congrArg M.vert h).symm.trans hc))
        subst hj
        exact h1 h
    rw [tele z hz hzσ, Finset.sum_eq_add (E.S.outC i) (E.S.inC i) (E.S.ne i).symm ?_ ?_ ?_]
    · have zo : z (E.S.outC i) = τ.sPos E.S k := if_pos (VFCurve.outC_mem_sector i)
      have zi : z (E.S.inC i) = τ.sPos E.S k + E.a := if_neg (VFCurve.inC_not_mem_sector i)
      rw [zo, zi, VFCurve.cut_σ_outC E.hS, VFCurve.cut_σ_inC E.hS]
      have e1 : τ.sface E.S (τ.cover.α (E.S.outC i, τ.sPos E.S k)) = τ.lGap E.S k := rfl
      have e2 : τ.sface E.S (M.σ (E.S.inC i), τ.sPos E.S k) = τ.lGap E.S (k - 1) := by
        have := sface_σ_inC (τ := τ) E.hS (k - 1)
        rwa [sub_add_cancel] at this
      have e3 : τ.sface E.S (τ.cover.α (E.S.inC i, τ.sPos E.S k + E.a)) =
          τ.rGap E.S E.a (k - 1) := by
        have := sface_α_inC (τ := τ) E.hS E.a (k - 1)
        rwa [sub_add_cancel] at this
      have e4 : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S k + E.a) = τ.rGap E.S E.a k := rfl
      rw [e1, e2, e3, e4, E.ht_lGap hτ, E.ht_lGap hτ, E.ht_rGap hτ, E.ht_rGap hτ, sub_add_cancel]
      have c1 : (k - r) / ((E.n : ℤ) + 1) - (k - 1 - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv r then 1 else 0 := by
        rw [six_ediv_step hN (k - r) (k - 1 - r) (by ring)]
        exact if_congr (E.sv_eq_iff k r).symm rfl rfl
      have c2 : (k + 1 - r) / ((E.n : ℤ) + 1) - (k - r) / ((E.n : ℤ) + 1) =
          if E.S.vertex i = E.sv (r - 1) then 1 else 0 := by
        rw [six_ediv_step hN (k + 1 - r) (k - r) (by ring)]
        refine if_congr ?_ rfl rfl
        rw [E.sv_eq_iff, show k - (r - 1) = k + 1 - r by ring]
      rw [← c1, ← c2]
      ring
    · intro c hc hne
      have hcv := (Finset.mem_filter.1 hc).2
      rw [hzero c (z c) (hσc c hcv hne.1 hne.2), sub_self]
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_outC E.S i⟩)).elim
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, VFCurve.vert_inC E.S i⟩)).elim
  · push_neg at hv
    rw [if_neg (hv _), if_neg (hv _), sub_self]
    have hσc : ∀ c, M.vert c = v → E.S.cut.σ c = M.σ c := by
      intro c hc
      refine VFCurve.cut_σ_of_ne (fun j => ⟨fun h => hv j ?_, fun h => hv j ?_⟩)
      · rw [← hc, h]; rfl
      · rw [← hc, h]; exact VFCurve.vert_outC E.S j
    by_cases hex : ∃ d0 z0, M.vert d0 = v ∧ τ.InStripD E.S (d0, z0)
    · obtain ⟨d0, z0, hd0, hp0⟩ := hex
      have hz : ∀ d, M.vert d = v → τ.InStripD E.S (d, z0) := by
        intro d hd
        have hc : E.S.cut.vert d0 = E.S.cut.vert d :=
          (VFCurve.cut_vert_eq_iff_of_not (fun i h => hv i (hd0.symm.trans h)) d).2
            (hd0.trans hd.symm)
        exact hp0.cylReach (cylReach_of_sameSV ⟨rfl, (CMap.vert_eq_iff _ _ _).1 hc⟩)
      rw [tele (fun _ => z0) hz (fun _ _ => rfl)]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hzero d z0 (hσc d (Finset.mem_filter.1 hd).2), sub_self]
    · push_neg at hex
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdv := (Finset.mem_filter.1 hd).2
      have h1 : d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem h
        exact hex d z hdv hz
      have h2 : M.α d ∉ E.Lay r := fun h => by
        obtain ⟨z, hz⟩ := E.lift_of_mem_or (Or.inr h)
        exact hex d z hdv hz
      simp [CMap.flow, h1, h2]
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 213: GNW.TorusSixLevelPath ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public structure IsDPath (L : Finset D) (x y : M.Vertex) (m : ℕ) (e : ℕ → D) : Prop where
  pos : 0 < m
  mem : ∀ t < m, e t ∈ L
  start : M.vert (e 0) = x
  chain : ∀ t, t + 1 < m → M.head (e t) = M.vert (e (t + 1))
  stop : M.head (e (m - 1)) = y
  inj : ∀ s < m, ∀ t < m, M.vert (e s) = M.vert (e t) → s = t
  ne_y : ∀ t < m, M.vert (e t) ≠ y
variable {M}
private lemma dpath_trunc {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}
    (h : M.IsDPath L x y m e) {s : ℕ} (hs0 : 0 < s) (hs : s < m) :
    M.IsDPath L x (M.vert (e s)) s e where
  pos := hs0
  mem t ht := h.mem t (ht.trans hs)
  start := h.start
  chain t ht := h.chain t (ht.trans hs)
  stop := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simpa using h.chain s' hs
  inj a ha b hb hab := h.inj a (ha.trans hs) b (hb.trans hs) hab
  ne_y t ht heq := by
    have := h.inj t (ht.trans hs) s hs heq
    omega
private lemma dpath_snoc {L : Finset D} {x : M.Vertex} {m : ℕ} {e : ℕ → D} {d : D}
    (h : M.IsDPath L x (M.vert d) m e) (hd : d ∈ L) (hwv : M.head d ≠ M.vert d)
    (hw : ∀ t < m, M.vert (e t) ≠ M.head d) :
    M.IsDPath L x (M.head d) (m + 1) (fun t => if t < m then e t else d) where
  pos := Nat.succ_pos m
  mem t ht := by
    show (if t < m then e t else d) ∈ L
    split_ifs with h1
    · exact h.mem t h1
    · exact hd
  start := by
    show M.vert (if 0 < m then e 0 else d) = x
    rw [if_pos h.pos]; exact h.start
  chain t ht := by
    show M.head (if t < m then e t else d) = M.vert (if t + 1 < m then e (t + 1) else d)
    have htm : t < m := by omega
    rw [if_pos htm]
    by_cases h1 : t + 1 < m
    · rw [if_pos h1]; exact h.chain t h1
    · rw [if_neg h1]
      have h2 := h.stop
      rwa [show m - 1 = t by omega] at h2
  stop := by
    show M.head (if m + 1 - 1 < m then e (m + 1 - 1) else d) = M.head d
    rw [if_neg (by omega)]
  inj a ha b hb hab := by
    change M.vert (if a < m then e a else d) = M.vert (if b < m then e b else d) at hab
    by_cases h1 : a < m <;> by_cases h2 : b < m
    · rw [if_pos h1, if_pos h2] at hab; exact h.inj a h1 b h2 hab
    · rw [if_pos h1, if_neg h2] at hab; exact absurd hab (h.ne_y a h1)
    · rw [if_neg h1, if_pos h2] at hab; exact absurd hab.symm (h.ne_y b h2)
    · omega
  ne_y t ht := by
    show M.vert (if t < m then e t else d) ≠ M.head d
    split_ifs with h1
    · exact hw t h1
    · exact fun h' => hwv h'.symm
private lemma dpath_of_reach {L : Finset D} {x w : M.Vertex} (hw : M.FReach L x w) :
    w = x ∨ ∃ m e, M.IsDPath L x w m e := by
  induction hw with
  | refl => exact Or.inl rfl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    by_cases hwx : M.head d = x
    · exact Or.inl hwx
    right
    rcases ih with hvx | ⟨m, e, hp⟩
    · exact ⟨1, fun _ => d,
        { pos := Nat.one_pos
          mem := fun _ _ => hd
          start := hvx
          chain := fun t ht => absurd ht (by omega)
          stop := rfl
          inj := fun s hs t ht _ => by omega
          ne_y := fun t _ heq => hwx (heq.symm.trans hvx) }⟩
    · by_cases hwv : M.head d = M.vert d
      · exact ⟨m, e, by rw [hwv]; exact hp⟩
      by_cases hex : ∃ s < m, M.vert (e s) = M.head d
      · obtain ⟨s, hs, hse⟩ := hex
        have hs0 : 0 < s := by
          rcases Nat.eq_zero_or_pos s with rfl | h0
          · exact absurd (hse.symm.trans hp.start) hwx
          · exact h0
        exact ⟨s, e, by rw [← hse]; exact dpath_trunc hp hs0 hs⟩
      · push_neg at hex
        exact ⟨m + 1, _, dpath_snoc hp hd hwv hex⟩
theorem exists_dpath {L : Finset D} {x y : M.Vertex} (hxy : x ≠ y)
    (hflow : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d =
      (if v = x then 1 else 0) - (if v = y then 1 else 0)) :
    ∃ m e, M.IsDPath L x y m e := by
  classical
  have hreach : M.FReach L x y := by
    by_contra hy
    have hxP : M.FReach L x x := Relation.ReflTransGen.refl
    have key : ∀ v, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        (if v = x then 1 else 0) := by
      intro v
      rw [hflow v]
      by_cases hvx : v = x
      · subst hvx; simp [hxP, hxy]
      · by_cases hvy : v = y
        · subst hvy; simp [hy, hvx]
        · simp [hvx, hvy]
    have hS : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) = 1 := by
      rw [Finset.sum_congr rfl (fun v _ => key v)]; simp
    have hS' : ∑ v : M.Vertex, (if M.FReach L x v then
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow L d else 0) =
        ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) := by
      rw [← Finset.sum_fiberwise Finset.univ M.vert
        (fun d => if M.FReach L x (M.vert d) then M.flow L d else 0)]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_pos hv]
      · symm; refine Finset.sum_eq_zero fun d hd => ?_
        rw [(Finset.mem_filter.1 hd).2, if_neg hv]
    have hle : ∑ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) ≤ 0 := by
      have e1 : ∀ d, (if M.FReach L x (M.vert d) then M.flow L d else 0) =
          (if d ∈ L ∧ M.FReach L x (M.vert d) then (1 : ℤ) else 0) -
          (if M.α d ∈ L ∧ M.FReach L x (M.head (M.α d)) then 1 else 0) := by
        intro d
        have hh : M.head (M.α d) = M.vert d := by simp [CMap.head]
        rw [hh]
        by_cases h1 : d ∈ L <;> by_cases h2 : M.α d ∈ L <;>
          by_cases h3 : M.FReach L x (M.vert d) <;> simp [CMap.flow, h1, h2, h3]
      rw [Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_sub_distrib,
        Equiv.sum_comp M.α (fun d => if d ∈ L ∧ M.FReach L x (M.head d) then (1 : ℤ) else 0),
        sub_nonpos]
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases h1 : d ∈ L ∧ M.FReach L x (M.vert d)
      · rw [if_pos h1, if_pos ⟨h1.1, h1.2.tail ⟨d, h1.1, rfl, rfl⟩⟩]
      · rw [if_neg h1]; split_ifs <;> norm_num
    rw [hS'] at hS
    linarith
  rcases dpath_of_reach hreach with h | h
  · exact absurd h.symm hxy
  · exact h
namespace IsDPath
variable {L : Finset D} {x y : M.Vertex} {m : ℕ} {e : ℕ → D}
lemma head_eq (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) :
    M.head (e t) = if t + 1 < m then M.vert (e (t + 1)) else y := by
  split_ifs with h1
  · exact h.chain t h1
  · have : t = m - 1 := by omega
    rw [this]; exact h.stop
lemma e_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m) (hst : e s = e t) :
    s = t :=
  h.inj s hs t ht (by rw [hst])
lemma head_inj (h : M.IsDPath L x y m e) {s t : ℕ} (hs : s < m) (ht : t < m)
    (hst : M.head (e s) = M.head (e t)) : s = t := by
  rw [h.head_eq hs, h.head_eq ht] at hst
  by_cases h1 : s + 1 < m <;> by_cases h2 : t + 1 < m
  · rw [if_pos h1, if_pos h2] at hst
    have := h.inj _ h1 _ h2 hst
    omega
  · rw [if_pos h1, if_neg h2] at hst; exact absurd hst (h.ne_y _ h1)
  · rw [if_neg h1, if_pos h2] at hst; exact absurd hst.symm (h.ne_y _ h2)
  · omega
lemma head_ne_x (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) ≠ x := by
  intro hx
  rw [h.head_eq ht] at hx
  split_ifs at hx with h1
  · have := h.inj _ h1 0 h.pos (hx.trans h.start.symm)
    omega
  · exact h.ne_y 0 h.pos (h.start.trans hx.symm)
lemma vert_eq_x_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.vert (e t) = x ↔ t = 0 := by
  constructor
  · intro hx; exact h.inj t ht 0 h.pos (hx.trans h.start.symm)
  · rintro rfl; exact h.start
lemma head_eq_y_iff (h : M.IsDPath L x y m e) {t : ℕ} (ht : t < m) : M.head (e t) = y ↔ t + 1 = m := by
  rw [h.head_eq ht]
  split_ifs with h1
  · exact ⟨fun hy => absurd hy (h.ne_y _ h1), fun h2 => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
end IsDPath
end GNW.CMap
end

-- === MOD 214: GNW.TorusSixLevelQ ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma sl_eq_of_dvd {a b N : ℤ} (h : N ∣ a - b) (ha0 : 0 ≤ a) (ha : a < N) (hb0 : 0 ≤ b)
    (hb : b < N) : a = b := by
  obtain ⟨c, hc⟩ := h
  have h1 : c < 1 := by
    by_contra h'
    push_neg at h'
    nlinarith
  have h2 : -1 < c := by
    by_contra h'
    push_neg at h'
    nlinarith
  have : c = 0 := by omega
  subst this
  linarith
lemma sl_not_dvd_one {N : ℤ} (hN : 2 ≤ N) : ¬ N ∣ 1 := fun h => by
  have := Int.le_of_dvd one_pos h
  omega
lemma sl_sIdx_eq_iff {n : ℕ} {k l : ℤ} : sIdx n k = sIdx n l ↔ ((n : ℤ) + 1) ∣ k - l := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val, sIdx_val]
  constructor
  · intro h
    exact (Int.ModEq.dvd (show l ≡ k [ZMOD ((n : ℤ) + 1)] from h.symm))
  · intro h
    exact (Int.modEq_iff_dvd.2 h).symm
lemma sl_sIdx_fin {n : ℕ} (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)
namespace SixData
variable (E : SixData τ)
public def idx (k : ℤ) : ℕ := (k % ((E.n : ℤ) + 1)).toNat
lemma idx_cast (k : ℤ) : ((E.idx k : ℕ) : ℤ) = k % ((E.n : ℤ) + 1) := by
  unfold idx
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
lemma idx_lt (k : ℤ) : E.idx k < E.n + 1 := by
  have h1 := E.idx_cast k
  have h2 : k % ((E.n : ℤ) + 1) < (E.n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
  omega
lemma dvd_sub_idx (k : ℤ) : ((E.n : ℤ) + 1) ∣ k - (E.idx k : ℤ) := by
  rw [E.idx_cast]
  have := Int.emod_add_mul_ediv k ((E.n : ℤ) + 1)
  exact ⟨k / ((E.n : ℤ) + 1), by linarith⟩
lemma idx_of_lt {i : ℕ} (hi : i < E.n + 1) : E.idx (i : ℤ) = i := by
  have h1 := E.idx_cast (i : ℤ)
  have h2 : (i : ℤ) % ((E.n : ℤ) + 1) = i := Int.emod_eq_of_lt (by omega) (by omega)
  omega
lemma idx_congr {k l : ℤ} (h : ((E.n : ℤ) + 1) ∣ k - l) : E.idx k = E.idx l := by
  have h1 := E.idx_cast k
  have h2 := E.idx_cast l
  have h3 : k % ((E.n : ℤ) + 1) = l % ((E.n : ℤ) + 1) := (Int.modEq_iff_dvd.2 h).symm
  omega
lemma eq_of_dvd_lt {i j : ℕ} (hi : i < E.n + 1) (hj : j < E.n + 1)
    (h : ((E.n : ℤ) + 1) ∣ (i : ℤ) - j) : i = j := by
  have := sl_eq_of_dvd h (by omega) (by omega) (by omega) (by omega)
  omega
lemma sv_eq_iff_dvd {k l : ℤ} : E.sv k = E.sv l ↔ ((E.n : ℤ) + 1) ∣ k - l := by
  constructor
  · intro h
    exact sl_sIdx_eq_iff.1 (E.hS.1 h)
  · intro h
    show E.S.vertex _ = E.S.vertex _
    rw [sl_sIdx_eq_iff.2 h]
lemma q_vertex_eq_sv (i : Fin (E.n + 1)) : E.S.vertex i = E.sv ((i : ℕ) : ℤ) := by
  show E.S.vertex i = E.S.vertex (sIdx E.n _)
  rw [sl_sIdx_fin]
section Path
variable {E} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {m : ℤ → ℕ} {e : ℤ → ℕ → D}
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he
lemma path_vert_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.vert (e r t) = E.sv k) :
    t = 0 ∧ ((E.n : ℤ) + 1) ∣ r - k := by
  have hmem := (he r).mem t ht
  by_cases hsec : e r t ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inl hmem)
    refine ⟨((he r).vert_eq_x_iff ht).1 (hk.trans ((E.sv_eq_iff_dvd).2 ?_)), hd⟩
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk hsec (Or.inl hmem)
    exfalso
    apply (he r).ne_y t ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    have : k - (r - 1) = -(r - (k + 1)) := by ring
    rw [this]; exact (dvd_neg).2 hd
lemma path_head_S {r : ℤ} {t : ℕ} (ht : t < m r) {k : ℤ} (hk : M.head (e r t) = E.sv k) :
    t + 1 = m r ∧ ((E.n : ℤ) + 1) ∣ r - 1 - k := by
  have hmem : M.α (M.α (e r t)) ∈ E.Lay r := by rw [M.α_α']; exact (he r).mem t ht
  have hk' : M.vert (M.α (e r t)) = E.sv k := hk
  by_cases hsec : M.α (e r t) ∈ E.S.sector (sIdx E.n k)
  · have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
    exfalso
    apply (he r).head_ne_x ht
    rw [hk]
    apply (E.sv_eq_iff_dvd).2
    rw [← neg_sub]; exact (dvd_neg).2 hd
  · have hd := E.lay_R hτ hZ hk' hsec (Or.inr hmem)
    have hy : M.head (e r t) = E.sv (r - 1) := by
      rw [hk]
      apply (E.sv_eq_iff_dvd).2
      have : k - (r - 1) = -(r - (k + 1)) := by ring
      rw [this]; exact (dvd_neg).2 hd
    refine ⟨((he r).head_eq_y_iff ht).1 hy, ?_⟩
    have : r - 1 - k = r - (k + 1) := by ring
    rw [this]; exact hd
lemma path_zero_sector (r : ℤ) : e r 0 ∈ E.S.sector (sIdx E.n r) := by
  by_contra hsec
  have hd := E.lay_R hτ hZ (he r).start hsec (Or.inl ((he r).mem 0 (he r).pos))
  apply sl_not_dvd_one E.N_two
  have : r - (r + 1) = -1 := by ring
  rw [this] at hd
  exact (dvd_neg).1 hd
lemma path_last_not_sector (r : ℤ) :
    M.α (e r (m r - 1)) ∉ E.S.sector (sIdx E.n (r - 1)) := by
  intro hsec
  have hmem : M.α (M.α (e r (m r - 1))) ∈ E.Lay r := by
    rw [M.α_α']; exact (he r).mem _ (by have := (he r).pos; omega)
  have hd := E.lay_sector hτ hZ hsec (Or.inr hmem)
  apply sl_not_dvd_one E.N_two
  have : r - (r - 1) = 1 := by ring
  rwa [this] at hd
end Path
lemma level_nonS (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) {d d' : D} (hv : M.vert d = M.vert d')
    (hnS : ∀ k : ℤ, M.vert d ≠ E.sv k) {r r' : ℤ} (hd : d ∈ E.Lay r ∨ M.α d ∈ E.Lay r)
    (hd' : d' ∈ E.Lay r' ∨ M.α d' ∈ E.Lay r') : ((E.n : ℤ) + 1) ∣ r - r' := by
  refine E.lay_level hτ hZ ?_ hd hd'
  refine (VFCurve.cut_vert_eq_iff_of_not (S := E.S) (fun i => ?_) d').2 hv
  rw [E.q_vertex_eq_sv]
  exact hnS _
variable (m : ℤ → ℕ) (e : ℤ → ℕ → D)
public def Qset : Finset D := (Finset.range (E.n + 1)).biUnion fun i => (Finset.range (m i)).image (e i)
variable {E m e}
lemma mem_Qset {d : D} : d ∈ E.Qset m e ↔ ∃ i < E.n + 1, ∃ t < m i, e i t = d := by
  unfold Qset
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
section Q
variable (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
include hτ hZ he
lemma isFamily_Q : M.IsFamily (E.Qset m e) := by
  refine DigraphAux.isFamily_of ?_ ?_ ?_ ?_
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.vert (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_vert_S hτ hZ he ht hk
        have h2 := path_vert_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - k - ((i' : ℤ) - k) = i - i' by ring] at this
      · push_neg at hS
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ hv hS (Or.inl ((he i).mem t ht))
          (Or.inl ((he i').mem t' ht')))
    subst hii
    rw [(he i).inj t ht t' ht' hv]
  · intro d hd d' hd' hv
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
    have hii : i = i' := by
      by_cases hS : ∃ k : ℤ, M.head (e i t) = E.sv k
      · obtain ⟨k, hk⟩ := hS
        have h1 := path_head_S hτ hZ he ht hk
        have h2 := path_head_S hτ hZ he ht' (hv.symm.trans hk)
        refine E.eq_of_dvd_lt hi hi' ?_
        have := dvd_sub h1.2 h2.2
        rwa [show (i : ℤ) - 1 - k - ((i' : ℤ) - 1 - k) = i - i' by ring] at this
      · push_neg at hS
        have hm1 : M.α (M.α (e i t)) ∈ E.Lay i := by rw [M.α_α']; exact (he i).mem t ht
        have hm2 : M.α (M.α (e i' t')) ∈ E.Lay i' := by rw [M.α_α']; exact (he i').mem t' ht'
        exact E.eq_of_dvd_lt hi hi' (E.level_nonS hτ hZ (d := M.α (e i t)) (d' := M.α (e i' t'))
          hv hS (Or.inr hm1) (Or.inr hm2))
    subst hii
    rw [(he i).head_inj ht ht' hv]
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · have hj := E.idx_lt ((i : ℤ) + 1)
        have hmj := (he (E.idx ((i : ℤ) + 1))).pos
        refine ⟨e (E.idx ((i : ℤ) + 1)) (m (E.idx ((i : ℤ) + 1)) - 1),
          mem_Qset.2 ⟨_, hj, _, by omega, rfl⟩, ?_⟩
        rw [(he _).stop, (he i).start]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) + 1)
        rw [show ((E.idx ((i : ℤ) + 1) : ℕ) : ℤ) - 1 - (i : ℤ) =
          -(((i : ℤ) + 1) - (E.idx ((i : ℤ) + 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
      · refine ⟨e i (t - 1), mem_Qset.2 ⟨i, hi, t - 1, by omega, rfl⟩, ?_⟩
        have := (he i).chain (t - 1) (by omega)
        rw [this, Nat.sub_add_cancel htp]
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
      by_cases hlast : t + 1 < m i
      · exact ⟨e i (t + 1), mem_Qset.2 ⟨i, hi, t + 1, hlast, rfl⟩, ((he i).chain t hlast).symm⟩
      · have hj := E.idx_lt ((i : ℤ) - 1)
        refine ⟨e (E.idx ((i : ℤ) - 1)) 0, mem_Qset.2 ⟨_, hj, 0, (he _).pos, rfl⟩, ?_⟩
        rw [(he _).start, show t = m i - 1 by omega, (he i).stop]
        apply E.sv_eq_iff_dvd.2
        have := E.dvd_sub_idx ((i : ℤ) - 1)
        rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
          -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
        exact (dvd_neg).2 this
  · intro d hd hαd
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
    obtain ⟨i', hi', t', ht', h'⟩ := mem_Qset.1 hαd
    have hm : M.α (e i t) ∈ E.Lay i' := h' ▸ (he i').mem t' ht'
    exact E.α_not_mem_Lay hτ hZ ((he i).mem t ht) hm
lemma famNext_Q_succ {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t + 1 < m i) :
    M.famNext (E.Qset m e) (e i t) = e i (t + 1) :=
  (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, t, by omega, rfl⟩)
    (mem_Qset.2 ⟨i, hi, t + 1, ht, rfl⟩) ((he i).chain t ht).symm
lemma famNext_Q_last {i : ℕ} (hi : i < E.n + 1) :
    M.famNext (E.Qset m e) (e i (m i - 1)) = e (E.idx ((i : ℤ) - 1)) 0 := by
  have hmi := (he i).pos
  refine (isFamily_Q hτ hZ he).famNext_eq_of (mem_Qset.2 ⟨i, hi, m i - 1, by omega, rfl⟩)
    (mem_Qset.2 ⟨_, E.idx_lt _, 0, (he _).pos, rfl⟩) ?_
  rw [(he _).start, (he i).stop]
  apply E.sv_eq_iff_dvd.2
  have := E.dvd_sub_idx ((i : ℤ) - 1)
  rw [show ((E.idx ((i : ℤ) - 1) : ℕ) : ℤ) - ((i : ℤ) - 1) =
    -(((i : ℤ) - 1) - (E.idx ((i : ℤ) - 1) : ℤ)) by ring]
  exact (dvd_neg).2 this
lemma famNext_Q_iter {i : ℕ} (hi : i < E.n + 1) {t : ℕ} :
    ∀ s : ℕ, t + s < m i → (M.famNext (E.Qset m e))^[s] (e i t) = e i (t + s) := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    rw [Function.iterate_succ_apply', ih (by omega), famNext_Q_succ hτ hZ he hi (by omega)]
    rfl
lemma reach_Q_last {i : ℕ} (hi : i < E.n + 1) {t : ℕ} (ht : t < m i) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i t) = e (E.idx ((i : ℤ) - 1)) 0 := by
  refine ⟨(m i - 1 - t) + 1, ?_⟩
  rw [Function.iterate_succ_apply', famNext_Q_iter hτ hZ he hi _ (by omega),
    show t + (m i - 1 - t) = m i - 1 by omega, famNext_Q_last hτ hZ he hi]
lemma reach_Q_start {i : ℕ} (hi : i < E.n + 1) :
    ∀ s : ℕ, ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] (e i 0) = e (E.idx ((i : ℤ) - s)) 0 := by
  intro s
  induction s with
  | zero => exact ⟨0, by simp [E.idx_of_lt hi]⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := reach_Q_last hτ hZ he (E.idx_lt ((i : ℤ) - s)) (t := 0) (he _).pos
    have heq : E.idx (((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1) = E.idx ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) := by
      apply E.idx_congr
      have := E.dvd_sub_idx ((i : ℤ) - s)
      rw [show ((E.idx ((i : ℤ) - s) : ℕ) : ℤ) - 1 - ((i : ℤ) - ((s + 1 : ℕ) : ℤ)) =
        -(((i : ℤ) - s) - (E.idx ((i : ℤ) - s) : ℤ)) by push_cast; ring]
      exact (dvd_neg).2 this
    refine ⟨k' + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hk', heq]
lemma reach_Q {d d' : D} (hd : d ∈ E.Qset m e) (hd' : d' ∈ E.Qset m e) :
    ∃ k : ℕ, (M.famNext (E.Qset m e))^[k] d = d' := by
  obtain ⟨i, hi, t, ht, rfl⟩ := mem_Qset.1 hd
  obtain ⟨i', hi', t', ht', rfl⟩ := mem_Qset.1 hd'
  obtain ⟨k1, hk1⟩ := reach_Q_last hτ hZ he hi ht
  set j := E.idx ((i : ℤ) - 1) with hj
  have hjl := E.idx_lt ((i : ℤ) - 1)
  set s := E.idx ((j : ℤ) - i') with hs
  obtain ⟨k2, hk2⟩ := reach_Q_start hτ hZ he hjl s
  have hjs : E.idx ((j : ℤ) - s) = i' := by
    rw [← E.idx_of_lt hi']
    apply E.idx_congr
    have := E.dvd_sub_idx ((j : ℤ) - i')
    rw [show (j : ℤ) - (s : ℤ) - (i' : ℤ) = ((j : ℤ) - i') - (E.idx ((j : ℤ) - i') : ℤ) by
      rw [hs]; ring]
    exact this
  rw [hjs] at hk2
  refine ⟨t' + k2 + k1, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hk2,
    famNext_Q_iter hτ hZ he hi' t' (by omega), zero_add]
theorem famCycles_Q : M.famCycles (E.Qset m e) = {E.Qset m e} := by
  have hne : (E.Qset m e).Nonempty := ⟨e 0 0, mem_Qset.2 ⟨0, by omega, 0, (he 0).pos, rfl⟩⟩
  have hcyc : ∀ d ∈ E.Qset m e, M.famCycle (E.Qset m e) d = E.Qset m e := by
    intro d hd
    ext d'
    rw [IsFamily.mem_famCycle]
    exact ⟨fun h => h.1, fun h => ⟨h, reach_Q hτ hZ he hd h⟩⟩
  unfold famCycles
  rw [Finset.image_congr (g := fun _ => E.Qset m e) (fun d hd => hcyc d hd)]
  exact Finset.image_const hne _
lemma Q_sector_unique {i : ℕ} (hi : i < E.n + 1) {d : D}
    (hd : d ∈ E.S.sector (sIdx E.n i)) (hdQ : d ∈ E.Qset m e) : d = e i 0 := by
  obtain ⟨j, hj, t, ht, rfl⟩ := mem_Qset.1 hdQ
  have hv : M.vert (e j t) = E.sv i := VFCurve.mem_sector_vert hd
  obtain ⟨rfl, hdv⟩ := path_vert_S hτ hZ he ht hv
  have : j = i := E.eq_of_dvd_lt hj hi hdv
  rw [this]
lemma Q_sector_noα {k : ℤ} {d : D} (hd : d ∈ E.S.sector (sIdx E.n k)) :
    M.α d ∉ E.Qset m e := by
  intro hdQ
  obtain ⟨j, hj, t, ht, h'⟩ := mem_Qset.1 hdQ
  have hv : M.head (e j t) = E.sv k := by
    rw [h']; show M.vert (M.α (M.α d)) = _; rw [M.α_α']; exact VFCurve.mem_sector_vert hd
  have h1 := (path_head_S hτ hZ he ht hv).2
  have hm : M.α d ∈ E.Lay j := h' ▸ (he j).mem t ht
  have h2 := E.lay_sector hτ hZ hd (Or.inr hm)
  apply sl_not_dvd_one E.N_two
  have := dvd_sub h2 h1
  rwa [show (j : ℤ) - k - ((j : ℤ) - 1 - k) = 1 by ring] at this
theorem posCross_Q : PosCross E.S (E.Qset m e) := by
  intro i
  have hi : (i : ℕ) < E.n + 1 := i.isLt
  have hsi : sIdx E.n ((i : ℕ) : ℤ) = i := sl_sIdx_fin i
  have h0 : e ((i : ℕ) : ℤ) 0 ∈ E.S.sector i := by
    have := path_zero_sector hτ hZ he ((i : ℕ) : ℤ)
    rwa [hsi] at this
  have h0Q : e ((i : ℕ) : ℤ) 0 ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, 0, (he _).pos, rfl⟩
  rw [Finset.sum_eq_single (e ((i : ℕ) : ℤ) 0)]
  · have hα : M.α (e ((i : ℕ) : ℤ) 0) ∉ E.Qset m e :=
      Q_sector_noα hτ hZ he (k := ((i : ℕ) : ℤ)) (by rw [hsi]; exact h0)
    simp [CMap.flow, h0Q, hα]
  · intro d hd hne
    have hd' : d ∈ E.S.sector (sIdx E.n ((i : ℕ) : ℤ)) := by rw [hsi]; exact hd
    have h1 : d ∉ E.Qset m e := fun h => hne (Q_sector_unique hτ hZ he hi hd' h)
    have h2 : M.α d ∉ E.Qset m e := Q_sector_noα hτ hZ he hd'
    simp [CMap.flow, h1, h2]
  · intro h; exact absurd h0 h
end Q
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 215: GNW.TorusSixLevelLift ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma IsHeight.face_σ' {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (y : D)
    (z : ℤ × ℤ) : ψ (τ.cover.face (M.σ y, z)) = ψ (τ.cover.face (y, z)) + M.flow C y := by
  have := h.rot (M.σ.symm y, z)
  simp only [CMap.cornerFace, cover_σ_apply, Equiv.apply_symm_apply] at this
  exact this
lemma IsHeight.face_α' {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ)
    (p : D × ℤ × ℤ) : ψ (τ.cover.face (τ.cover.α p)) = ψ (τ.cover.face p) + M.flow C p.1 := by
  rw [τ.cover.face_α_eq_face_σ, cover_σ_apply]
  exact h.face_σ' p.1 p.2
lemma IsHeight.face_σ_pow {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (y : D)
    (z : ℤ × ℤ) : ∀ j : ℕ, ψ (τ.cover.face ((M.σ ^ j) y, z)) =
      ψ (τ.cover.face (y, z)) + ∑ l ∈ Finset.range j, M.flow C ((M.σ ^ l) y)
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', Perm.mul_apply, h.face_σ', h.face_σ_pow y z j, Finset.sum_range_succ]
    ring
namespace SixData
variable (E : SixData τ)
public noncomputable def lpos (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) : ℤ × ℤ :=
  τ.sPos E.S r + ∑ s ∈ Finset.range t, τ.ω (e r s)
variable {E}
lemma lpos_zero (e : ℤ → ℕ → D) (r : ℤ) : E.lpos e r 0 = τ.sPos E.S r := by
  simp [lpos]
lemma lpos_succ (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) :
    E.lpos e r (t + 1) = E.lpos e r t + τ.ω (e r t) := by
  simp only [lpos, Finset.sum_range_succ, add_assoc]
lemma α_lift (e : ℤ → ℕ → D) (r : ℤ) (t : ℕ) :
    τ.cover.α (e r t, E.lpos e r t) = (M.α (e r t), E.lpos e r (t + 1)) := by
  rw [lpos_succ]
  rfl
section Lift
variable {m : ℤ → ℕ} {e : ℤ → ℕ → D} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
  (he : ∀ r, M.IsDPath (E.Lay r) (E.sv r) (E.sv (r - 1)) (m r) (e r))
  {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight (E.Qset m e) ψ) (hψL : ∀ k, ψ (τ.lGap E.S k).1 = k)
include hτ hZ he hψ hψL
theorem lift_spec {i : ℕ} (hi : i < E.n + 1) : ∀ t < m i,
    τ.InStripD E.S (e i t, E.lpos e i t) ∧
    E.ht (τ.sface E.S (e i t, E.lpos e i t)) = (i : ℤ) - 1 ∧
    E.ht (τ.sface E.S (τ.cover.α (e i t, E.lpos e i t))) = i ∧
    ψ (τ.cover.face (e i t, E.lpos e i t)) = (i : ℤ) - 1 ∧
    ψ (τ.cover.face (τ.cover.α (e i t, E.lpos e i t))) = i := by
  have hQf := isFamily_Q hτ hZ he
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : e i 0 ∈ E.S.sector (sIdx E.n i) := path_zero_sector hτ hZ he i
    have h0Q : e i 0 ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, 0, (he i).pos, rfl⟩
    rw [lpos_zero]
    obtain ⟨hD, hfaces⟩ := E.sector_lift hτ h0
    obtain ⟨hup, -⟩ := (E.mem_Lay_iff hτ hZ hD i).1 ((he i).mem 0 (he i).pos)
    have hb := hfaces _ (Or.inl rfl)
    have ha := hfaces _ (Or.inr rfl)
    have hbefore : ψ (τ.cover.face (e i 0, τ.sPos E.S i)) = (i : ℤ) - 1 := by
      have hmem := h0
      unfold VFCurve.sector at hmem
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 hmem
      rw [Finset.mem_range] at hj
      rw [← hje, pow_succ, Perm.mul_apply, hψ.face_σ_pow]
      have hsum : ∑ l ∈ Finset.range j, M.flow (E.Qset m e)
          ((M.σ ^ l) (M.σ (E.S.inC (sIdx E.n i)))) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [Finset.mem_range] at hl
        have e1 : (M.σ ^ l) (M.σ (E.S.inC (sIdx E.n i))) =
            (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) := by
          rw [pow_succ, Perm.mul_apply]
        rw [e1]
        have hsec : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ∈ E.S.sector (sIdx E.n i) :=
          VFCurve.pow_mem_sector (by omega) (by omega)
        have hne : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ≠ e i 0 := by
          rw [← hje]
          intro hc
          have := (E.S.sector_injOn (sIdx E.n i)) (by simp; omega) (by simp; omega) hc
          omega
        have hn1 : (M.σ ^ (l + 1)) (E.S.inC (sIdx E.n i)) ∉ E.Qset m e :=
          fun hq => hne (Q_sector_unique hτ hZ he hi hsec hq)
        have hn2 := Q_sector_noα hτ hZ he hsec
        simp [CMap.flow, hn1, hn2]
      rw [hsum, add_zero]
      have e2 := sface_σ_inC (τ := τ) E.hS ((i : ℤ) - 1)
      rw [sub_add_cancel] at e2
      have e3 := congrArg Prod.fst e2
      change τ.cover.face (M.σ (E.S.inC (sIdx E.n i)), τ.sPos E.S i) = (τ.lGap E.S ((i : ℤ) - 1)).1
        at e3
      rw [e3, hψL]
    have hflow : M.flow (E.Qset m e) (e i 0) = 1 := by
      have hn2 : M.α (e i 0) ∉ E.Qset m e := hQf.α_not_mem _ h0Q
      simp [CMap.flow, h0Q, hn2]
    refine ⟨hD, by omega, by omega, hbefore, ?_⟩
    rw [hψ.face_α', hbefore, hflow]
    ring
  | succ t ih =>
    intro ht
    obtain ⟨hD, hb, ha, hψb, hψa⟩ := ih (by omega)
    have hQt : e i t ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, t, by omega, rfl⟩
    have hQt1 : e i (t + 1) ∈ E.Qset m e := mem_Qset.2 ⟨i, hi, t + 1, ht, rfl⟩
    have hv : M.vert (e i (t + 1)) = M.head (e i t) := ((he i).chain t ht).symm
    have hnS : ∀ k : ℤ, M.vert (e i (t + 1)) ≠ E.sv k := by
      intro k hk
      have := (path_vert_S hτ hZ he ht hk).1
      omega
    have hcut : E.S.cut.vert (M.α (e i t)) = E.S.cut.vert (e i (t + 1)) := by
      refine (VFCurve.cut_vert_eq_iff_of_not (S := E.S) (fun j => ?_) _).2 hv.symm
      rw [E.q_vertex_eq_sv]
      intro hc
      exact hnS _ (hv.trans hc)
    rw [α_lift] at ha hψa
    have hDα : τ.InStripD E.S (M.α (e i t), E.lpos e i (t + 1)) := by
      have := hD.α
      rwa [α_lift] at this
    have hSV : SameSV E.S (M.α (e i t), E.lpos e i (t + 1)) (e i (t + 1), E.lpos e i (t + 1)) :=
      ⟨rfl, (CMap.vert_eq_iff _ _ _).1 hcut⟩
    have hD1 : τ.InStripD E.S (e i (t + 1), E.lpos e i (t + 1)) :=
      hDα.cylReach (cylReach_of_sameSV hSV)
    have hαα : τ.sface E.S (τ.cover.α (M.α (e i t), E.lpos e i (t + 1))) =
        τ.sface E.S (e i t, E.lpos e i t) := by
      rw [← α_lift, τ.cover.α_α]
    have hX1 : ∀ Y, τ.SAt E.S Y (e i (t + 1), E.lpos e i (t + 1)) → E.ht Y = (i : ℤ) - 1 ∨ E.ht Y = i := by
      intro Y hY
      have h1 := E.ht_near hτ hDα hSV (Or.inl rfl) hY
      have h2 := E.ht_near hτ hDα hSV (Or.inr rfl) hY
      rw [ha] at h1
      rw [hαα, hb] at h2
      rw [abs_le] at h1 h2
      omega
    obtain ⟨hup, -⟩ := (E.mem_Lay_iff hτ hZ hD1 i).1 ((he i).mem (t + 1) ht)
    have hb1 := hX1 _ (Or.inl rfl)
    have ha1 := hX1 _ (Or.inr rfl)
    set y₀ := M.α (e i t) with hy₀
    set y₁ := e i (t + 1) with hy₁
    set z := E.lpos e i (t + 1) with hz
    have hy₀Q : y₀ ∉ E.Qset m e := hQf.α_not_mem _ hQt
    have hsc : M.σ.SameCycle y₀ y₁ := (M.vert_eq_iff _ _).1 hv.symm
    have hex : ∃ j : ℕ, (M.σ ^ j) y₀ = y₁ := hsc.exists_nat_pow_eq
    classical
    set j := Nat.find hex with hjdef
    have hj : (M.σ ^ j) y₀ = y₁ := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Perm.one_apply] at hj
      exact hy₀Q (hj ▸ hQt1)
    have hzero : ∀ l < j - 1, M.flow (E.Qset m e) ((M.σ ^ l) (M.σ y₀)) = 0 := by
      intro l hl
      have e1 : (M.σ ^ l) (M.σ y₀) = (M.σ ^ (l + 1)) y₀ := by rw [pow_succ, Perm.mul_apply]
      rw [e1]
      set x := (M.σ ^ (l + 1)) y₀ with hx
      have hx1 : x ≠ y₁ := Nat.find_min hex (by omega)
      have hx0 : x ≠ y₀ := by
        intro hc
        apply Nat.find_min hex (m := j - (l + 1)) (by omega)
        have : (M.σ ^ j) y₀ = (M.σ ^ (j - (l + 1))) ((M.σ ^ (l + 1)) y₀) := by
          rw [← Perm.mul_apply (M.σ ^ (j - (l + 1))) (M.σ ^ (l + 1)) y₀, ← pow_add,
            Nat.sub_add_cancel (by omega)]
        rw [← hx, hc] at this
        rw [← this, hj]
      have hxv : M.vert x = M.vert y₀ := by
        rw [hx]
        exact M.vert_σ_pow (l + 1) y₀
      have hn1 : x ∉ E.Qset m e := fun hq =>
        hx1 (hQf.out_unique hq hQt1 (hxv.trans hv.symm))
      have hn2 : M.α x ∉ E.Qset m e := by
        intro hq
        have : M.α x = e i t := hQf.in_unique hq hQt (by
          show M.vert (M.α (M.α x)) = M.vert (M.α (e i t))
          rw [M.α_α']; exact hxv)
        apply hx0
        rw [hy₀, ← this, M.α_α']
      simp [CMap.flow, hn1, hn2]
    have hψ1 : ψ (τ.cover.face (y₁, z)) = (i : ℤ) - 1 := by
      have e1 : y₁ = (M.σ ^ (j - 1)) (M.σ y₀) := by
        rw [← hj, ← Perm.mul_apply (M.σ ^ (j - 1)) M.σ y₀, ← pow_succ,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      rw [e1, hψ.face_σ_pow, Finset.sum_eq_zero (fun l hl => hzero l (Finset.mem_range.1 hl)),
        add_zero, hψ.face_σ']
      have hfl : M.flow (E.Qset m e) y₀ = -1 := by
        have : M.α y₀ ∈ E.Qset m e := by rw [hy₀, M.α_α']; exact hQt
        simp [CMap.flow, hy₀Q, this]
      rw [hfl, hψa]
      ring
    have hfl1 : M.flow (E.Qset m e) y₁ = 1 := by
      have : M.α y₁ ∉ E.Qset m e := hQf.α_not_mem _ hQt1
      simp [CMap.flow, hQt1, this]
    refine ⟨hD1, by omega, by omega, hψ1, ?_⟩
    rw [hψ.face_α', hψ1, hfl1]
    ring
theorem lift_end {i : ℕ} (hi : i < E.n + 1) :
    E.lpos e i (m i) = τ.sPos E.S ((i : ℤ) - 1) + E.a := by
  have hm := (he i).pos
  obtain ⟨hD, -, ha, -, -⟩ := lift_spec hτ hZ he hψ hψL hi (m i - 1) (by omega)
  rw [α_lift, Nat.sub_add_cancel hm] at ha
  have hDα : τ.InStripD E.S (M.α (e i (m i - 1)), E.lpos e i (m i)) := by
    have := hD.α
    rwa [α_lift, Nat.sub_add_cancel hm] at this
  have hv : M.vert (M.α (e i (m i - 1))) = E.sv ((i : ℤ) - 1) := (he i).stop
  have hns := path_last_not_sector hτ hZ he (i : ℤ)
  obtain ⟨hR, hRf⟩ := E.R_lift hτ hv hns
  obtain ⟨k, hk⟩ := E.eq_shift_dart hτ hZ hR hDα
  have hsh := E.ht_shift_dart hτ hR k
  simp only at hsh
  rw [← hk, ha] at hsh
  have hb := hRf _ (Or.inl rfl)
  have hN := E.N_two
  have hk0 : k = 0 := by
    rcases hb with hb | hb <;> rw [hb] at hsh
    · have h1 : k * ((E.n : ℤ) + 1) = 1 := by linarith
      have : k ≥ 1 ∨ k ≤ 0 := by omega
      rcases this with h | h <;> nlinarith
    · have h1 : k * ((E.n : ℤ) + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · omega
  rw [hk, hk0, zero_smul, add_zero]
theorem cls_Q : τ.cls (E.Qset m e) = ((E.n : ℤ) + 1) • E.a - τ.curveCls E.S := by
  have hdisj : ((Finset.range (E.n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i : ℕ => (Finset.range (m i)).image (e i)) := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hdi hdj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hdi
    obtain ⟨t', ht', h'⟩ := Finset.mem_image.1 hdj
    rw [Finset.mem_range] at ht ht'
    have hm1 := (he i).mem t ht
    have hm2 : e i t ∈ E.Lay j := h' ▸ (he j).mem t' ht'
    have := E.lay_level hτ hZ rfl (Or.inl hm1) (Or.inl hm2)
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hij (E.eq_of_dvd_lt hi hj this)
  have hpath : ∀ i ∈ Finset.range (E.n + 1),
      ∑ d ∈ (Finset.range (m i)).image (e i), τ.ω d =
        τ.sPos E.S ((i : ℤ) - 1) + E.a - τ.sPos E.S i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_image (fun s hs t ht hst => (he i).e_inj (Finset.mem_range.1 hs)
      (Finset.mem_range.1 ht) hst)]
    have := lift_end hτ hZ he hψ hψL hi
    unfold lpos at this
    rw [← this]
    abel
  unfold cls Qset
  rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl hpath, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have htel : ∑ i ∈ Finset.range (E.n + 1), (τ.sPos E.S ((i : ℤ) - 1) - τ.sPos E.S i) =
      - τ.curveCls E.S := by
    have := Finset.sum_range_sub' (fun i : ℕ => τ.sPos E.S ((i : ℤ) - 1)) (E.n + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
    rw [this]
    have h2 := τ.sPos_add E.S (-1)
    rw [show (-1 : ℤ) + ((E.n : ℤ) + 1) = E.n by ring] at h2
    rw [h2, show ((0 : ℕ) : ℤ) - 1 = -1 by simp]
    abel
  rw [Finset.sum_const, Finset.card_range, ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib, htel]
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  push_cast
  abel
end Lift
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 216: GNW.TorusSixLevel ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma det_smul_right' (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  unfold det
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
lemma det_Na_sub_a {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) a = 1 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination h
lemma det_Na_sub_Γ {a Γ : ℤ × ℤ} {N : ℤ} (h : det a Γ = 1) : det (N • a - Γ) Γ = N := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨g1, g2⟩ := Γ
  simp only [det, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul] at h ⊢
  linear_combination N * h
namespace SixData
variable (E : SixData τ)
theorem exists_levelCycle (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hM : M.IsTorus) :
    ∃ (Q : Finset D) (hQ : τ.cover.Face → ℤ),
      M.IsFamily Q ∧ M.famCycles Q = {Q} ∧ PosCross E.S Q ∧ τ.IsHeight Q hQ ∧
      (∀ k, hQ (τ.lGap E.S k).1 = k) ∧ (∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1) ∧
      ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
        τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
        τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1 := by
  choose m e he using fun r : ℤ => exists_dpath (E.sv_ne r) (E.flow_Lay_sum hτ hZ r)
  have hQf := isFamily_Q hτ hZ he
  have hpos := posCross_Q hτ hZ he
  obtain ⟨ψ, hψ, hψL⟩ : ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight (E.Qset m e) ψ ∧
      ∀ k, ψ (τ.lGap E.S k).1 = k := by
    obtain ⟨ψ₀, hrot, hshift⟩ := exists_height hτ (E.Qset m e) hQf.balanced
    have hψ₀ : τ.IsHeight (E.Qset m e) ψ₀ := ⟨hrot, hshift⟩
    refine ⟨fun F => ψ₀ F + -ψ₀ (τ.lGap E.S 0).1, hψ₀.add_const _, ?_⟩
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have := hψ₀.lGap_succ E.hS hpos i
      simp only at ih ⊢
      rw [this]
      linarith
    | pred i ih =>
      have := hψ₀.lGap_succ E.hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      simp only at ih ⊢
      linarith
  have hcls := cls_Q hτ hZ he hψ hψL
  have hdetA : det (τ.cls (E.Qset m e)) E.a = 1 := by
    rw [hcls]; exact det_Na_sub_a E.ha
  have hdetΓ : det (τ.cls (E.Qset m e)) (τ.curveCls E.S) = (E.n : ℤ) + 1 := by
    rw [hcls]; exact det_Na_sub_Γ E.ha
  refine ⟨E.Qset m e, ψ, hQf, famCycles_Q hτ hZ he, hpos, hψ, hψL, ?_, ?_⟩
  · intro k
    rw [hψ.rGap, hψL, hdetA]
  · intro p hpQ hpin
    obtain ⟨i, hi, t, ht, hpe⟩ := mem_Qset.1 hpQ
    have hpD : τ.InStripD E.S p := inStripD_of_inStrip E.hS hpin
    obtain ⟨hL, h1, h2, h3, h4⟩ := lift_spec hτ hZ he hψ hψL hi t ht
    have hpD' : τ.InStripD E.S (e i t, p.2) := by rw [hpe]; exact hpD
    obtain ⟨k, hk⟩ := E.eq_shift_dart hτ hZ hL hpD'
    have hp : p = (e i t, E.lpos e i t + k • τ.curveCls E.S) := Prod.ext hpe.symm hk
    have hshF : ∀ q : D × ℤ × ℤ, ψ (τ.cover.face (q.1, q.2 + k • τ.curveCls E.S)) =
        ψ (τ.cover.face q) + k * ((E.n : ℤ) + 1) := by
      intro q
      have e1 : τ.cover.face (q.1, q.2 + k • τ.curveCls E.S) =
          τ.shiftFace (k • τ.curveCls E.S) (τ.cover.face q) := by
        rw [shiftFace_face]; rfl
      rw [e1, hψ.shift, det_smul_right', hdetΓ]
    subst hp
    constructor
    · show E.ht _ = ψ (τ.cover.face _)
      rw [E.ht_shift_dart hτ hL k, hshF (e i t, E.lpos e i t), h1, h3]
    · show E.ht _ = ψ (τ.cover.face _)
      have e2 : τ.cover.α (e i t, E.lpos e i t + k • τ.curveCls E.S) =
          ((τ.cover.α (e i t, E.lpos e i t)).1,
            (τ.cover.α (e i t, E.lpos e i t)).2 + k • τ.curveCls E.S) := by
        simp only [cover_α_apply, Prod.mk.injEq, true_and]
        exact add_right_comm _ _ _
      rw [E.ht_shift_dart_α hτ hL k, e2, hshF, h2, h4]
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 217: GNW.TorusSixArcBase ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylArc
variable (CA : CylArc S) (Q : Finset D)
public def QUp (k : Fin (CA.m + 1)) : Prop :=
  (∃ o ∈ Q, o ∈ CA.sector k) ∧ ∀ e ∈ Q, M.α e ∉ CA.sector k
public def QDown (k : Fin (CA.m + 1)) : Prop :=
  (∀ o ∈ Q, o ∉ CA.sector k) ∧ ∃ e ∈ Q, M.α e ∈ CA.sector k
end CylArc
namespace TorusCoords
variable {τ : M.TorusCoords}
section Vertex
variable (τ S) in
public def AtV (X : τ.SFace S) (u : D × ℤ × ℤ) : Prop := ∃ r, SameSV S u r ∧ τ.SAt S X r
variable (τ S) in
public def scf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (S.cut.σ q.1, q.2)
variable (τ S) in
public def ccf (q : D × ℤ × ℤ) : τ.SFace S := τ.sface S (τ.cover.α q)
lemma sameSV_refl (p : D × ℤ × ℤ) : SameSV S p p := ⟨rfl, Perm.SameCycle.refl _ _⟩
lemma SameSV.trans {p q r : D × ℤ × ℤ} (h1 : SameSV S p q) (h2 : SameSV S q r) : SameSV S p r :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
lemma SameSV.cut_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : S.cut.vert p.1 = S.cut.vert q.1 :=
  (S.cut.vert_eq_iff _ _).2 h.2
lemma SameSV.vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq h.cut_vert
lemma sameSV_cut_σ (p : D × ℤ × ℤ) : SameSV S p (S.cut.σ p.1, p.2) :=
  ⟨rfl, (Perm.SameCycle.refl _ _).apply_right⟩
lemma sameSV_of_cut_vert {p q : D × ℤ × ℤ} (h2 : p.2 = q.2) (h : S.cut.vert p.1 = S.cut.vert q.1) :
    SameSV S p q :=
  ⟨h2, (S.cut.vert_eq_iff _ _).1 h⟩
lemma AtV.congr {X : τ.SFace S} {u v : D × ℤ × ℤ} (h : SameSV S u v) (hX : τ.AtV S X u) :
    τ.AtV S X v := by
  obtain ⟨r, hr, hX⟩ := hX
  exact ⟨r, h.symm.trans hr, hX⟩
lemma atV_sface (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) p := ⟨p, sameSV_refl p, Or.inl rfl⟩
lemma atV_ccf (q : D × ℤ × ℤ) : τ.AtV S (τ.ccf S q) q := ⟨q, sameSV_refl q, Or.inr rfl⟩
lemma atV_scf (q : D × ℤ × ℤ) : τ.AtV S (τ.scf S q) q :=
  ⟨(S.cut.σ q.1, q.2), sameSV_cut_σ q, Or.inl rfl⟩
lemma atV_sface_α (p : D × ℤ × ℤ) : τ.AtV S (τ.sface S p) (τ.cover.α p) :=
  ⟨τ.cover.α p, sameSV_refl _, Or.inr (by rw [τ.cover.α_α])⟩
lemma scf_snd (q : D × ℤ × ℤ) : (τ.scf S q).2 = S.cut.cornerFace q.1 := rfl
lemma ccf_snd (q : D × ℤ × ℤ) : (τ.ccf S q).2 = S.cut.cornerFace q.1 := by
  show S.cut.face (M.α q.1) = _
  rw [S.cut.cornerFace_eq]
  rfl
lemma ccf_fst (q : D × ℤ × ℤ) : (τ.ccf S q).1 = τ.cover.cornerFace q :=
  (τ.cover.cornerFace_eq q).symm
lemma scf_fst (q : D × ℤ × ℤ) : (τ.scf S q).1 = τ.cover.face (S.cut.σ q.1, q.2) := rfl
lemma scf_eq_ccf {q : D × ℤ × ℤ} (hq : ∀ i, q.1 ≠ S.inC i ∧ q.1 ≠ S.outC i) :
    τ.scf S q = τ.ccf S q := by
  refine Prod.ext ?_ ((scf_snd q).trans (ccf_snd q).symm)
  rw [scf_fst, ccf_fst, VFCurve.cut_σ_of_ne hq]
  rfl
lemma AtV.cases {X : τ.SFace S} {u : D × ℤ × ℤ} (h : τ.AtV S X u) :
    ∃ q, SameSV S u q ∧ (X = τ.scf S q ∨ X = τ.ccf S q) := by
  obtain ⟨r, hr, hX | hX⟩ := h
  · refine ⟨(S.cut.σ.symm r.1, r.2), hr.trans ⟨rfl, ⟨-1, by rw [zpow_neg_one]; rfl⟩⟩, Or.inl ?_⟩
    · rw [hX]
      show _ = τ.sface S (S.cut.σ (S.cut.σ.symm r.1), r.2)
      rw [Equiv.apply_symm_apply]
  · exact ⟨r, hr, Or.inr hX⟩
lemma AtV.adj {X Y : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.AtV S X u) (hY : τ.AtV S Y u)
    (hne : X ≠ Y) : (τ.stripGraph S).Adj X Y := by
  obtain ⟨r, hr, hX⟩ := hX
  obtain ⟨r', hr', hY⟩ := hY
  exact ⟨hne, r, r', hr.symm.trans hr', hX, hY⟩
lemma exists_atV_of_adj {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    ∃ u, τ.AtV S X u ∧ τ.AtV S Y u := by
  obtain ⟨-, p, q, hpq, hX, hY⟩ := h
  exact ⟨p, ⟨p, sameSV_refl p, hX⟩, ⟨q, hpq, hY⟩⟩
lemma AtV.inStripD (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hX : τ.InStrip S X)
    (h : τ.AtV S X u) : τ.InStripD S u := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨r, hr, hX | hX⟩ := h
  · exact (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).cylReach
      (cylReach_of_sameSV hr.symm)
  · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS hX)).α
    rw [τ.cover.α_α] at h1
    exact h1.cylReach (cylReach_of_sameSV hr.symm)
lemma AtV.inStrip (hS : S.IsSimple) {X : τ.SFace S} {u : D × ℤ × ℤ} (hu : τ.InStripD S u)
    (h : τ.AtV S X u) : τ.InStrip S X := by
  obtain ⟨r, hr, rfl | rfl⟩ := h
  · exact (hu.cylReach (cylReach_of_sameSV hr)).inStrip hS
  · exact (hu.cylReach (cylReach_of_sameSV hr)).α.inStrip hS
lemma AtV.translate {X : τ.SFace S} {u : D × ℤ × ℤ} (w : ℤ × ℤ) (h : τ.AtV S X u) :
    τ.AtV S (τ.sshift S w X) (u.1, u.2 + w) := by
  obtain ⟨r, hr, hX⟩ := h
  refine ⟨(r.1, r.2 + w), ⟨by rw [hr.1], hr.2⟩, ?_⟩
  rcases hX with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    show _ = τ.sface S (τ.cover.α (TorusCoords.shift w r))
    rw [strip_cover_α_shift]
    rfl
lemma shiftFace_add (w w' : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace w (τ.shiftFace w' F) = τ.shiftFace (w' + w) F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w' + w = p.2 + (w' + w)
  abel
lemma sshift_add (w w' : ℤ × ℤ) (X : τ.SFace S) :
    τ.sshift S w (τ.sshift S w' X) = τ.sshift S (w' + w) X :=
  Prod.ext (shiftFace_add w w' X.1) rfl
lemma sshift_zero (X : τ.SFace S) : τ.sshift S 0 X = X := by
  obtain ⟨p, hp⟩ := τ.cover.face_surjective X.1
  refine Prod.ext ?_ rfl
  show τ.shiftFace 0 X.1 = X.1
  rw [← hp, shiftFace_face]
  congr 1
  exact Prod.ext rfl (add_zero _)
lemma InStrip.sshift_zsmul (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) (t : ℤ) :
    τ.InStrip S (τ.sshift S (t • τ.curveCls S) X) := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  exact (hp.shift hS t).inStrip hS
lemma lGap_add_zsmul (k t : ℤ) :
    τ.lGap S (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.lGap S k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, lGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := lGap_add (τ := τ) (S := S) (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel
lemma rGap_add_zsmul (T : ℤ × ℤ) (k t : ℤ) :
    τ.rGap S T (k + t * (n + 1)) = τ.sshift S (t • τ.curveCls S) (τ.rGap S T k) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [show k + (↑t + 1) * ((n : ℤ) + 1) = (k + ↑t * (n + 1)) + (n + 1) by ring, rGap_add, ih,
      sshift_add, add_smul, one_smul]
  | pred t ih =>
    have e := rGap_add (τ := τ) (S := S) T (k + (-↑t - 1) * (n + 1))
    rw [show k + (-↑t - 1) * ((n : ℤ) + 1) + (n + 1) = k + -↑t * (n + 1) by ring, ih] at e
    have e2 := congrArg (τ.sshift S (-τ.curveCls S)) e
    rw [sshift_add, sshift_add, add_neg_cancel, sshift_zero] at e2
    rw [← e2]
    congr 1
    rw [sub_smul, neg_smul, one_smul]
    abel
end Vertex
namespace SixData
variable (E : SixData τ)
public structure ArcCtx where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  Q : Finset D
  hQ : τ.cover.Face → ℤ
  hQf : M.IsFamily Q
  hQ1 : M.famCycles Q = {Q}
  hQpos : PosCross E.S Q
  hQh : τ.IsHeight Q hQ
  hQL : ∀ k, hQ (τ.lGap E.S k).1 = k
  hQR : ∀ k, hQ (τ.rGap E.S E.a k).1 = k + 1
  hQlev : ∀ p : D × ℤ × ℤ, p.1 ∈ Q → τ.InStrip E.S (τ.sface E.S p) →
    τ.hR E.S E.a (τ.sface E.S p) = hQ (τ.sface E.S p).1 ∧
    τ.hR E.S E.a (τ.sface E.S (τ.cover.α p)) = hQ (τ.sface E.S (τ.cover.α p)).1
public structure StripArc (C : E.ArcCtx) where
  m : ℕ
  p : ℕ
  hp : p < m
  Z : ℕ → τ.SFace E.S
  V : ℕ → D × ℤ × ℤ
  inStrip : ∀ k ≤ m + 1, τ.InStrip E.S (Z k)
  atL : ∀ k ≤ m, τ.AtV E.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV E.S (Z (k + 1)) (V k)
  up : ∀ k ≤ p, C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 + 1
  down : ∀ k, p < k → k ≤ m → C.hQ (Z (k + 1)).1 = C.hQ (Z k).1 - 1
  start : ∃ j, Z 0 = τ.lGap E.S j
  stop : ∃ j, Z (m + 1) = τ.rGap E.S E.a j
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ E.S.hOut ∧ (Z k).2 ≠ E.S.hIn
  face_inj : ∀ k k', 1 ≤ k → k ≤ m → 1 ≤ k' → k' ≤ m → (Z k).2 = (Z k').2 → k = k'
  vert_inj : ∀ k k', k ≤ m → k' ≤ m → E.S.cut.vert (V k).1 = E.S.cut.vert (V k').1 → k = k'
  inner : ∀ k, 0 < k → k < m → ∀ i, M.vert (V k).1 ≠ E.S.vertex i
  startS : ∀ i, M.vert (V 0).1 = E.S.vertex i → (V 0).1 ∈ E.S.sector i
  stopS : ∀ i, M.vert (V m).1 = E.S.vertex i → (V m).1 ∉ E.S.sector i
variable {E}
namespace ArcCtx
variable (C : E.ArcCtx)
include C
lemma q_lip : τ.SLip E.S C.hQ := C.hQh.sLip C.hQf
lemma hR0 : ∀ k, τ.InStrip E.S (τ.rGap E.S E.a k) := E.inStrip_rGap C.hτ
lemma φ_lip : τ.SLip E.S (fun F => C.hQ F - 1) := fun X Y h => by
  show |C.hQ X.1 - 1 - (C.hQ Y.1 - 1)| ≤ 1
  rw [show C.hQ X.1 - 1 - (C.hQ Y.1 - 1) = C.hQ X.1 - C.hQ Y.1 by ring]
  exact C.q_lip X Y h
lemma φR : ∀ k, (fun F => C.hQ F - 1) (τ.rGap E.S E.a k).1 = k := fun k => by
  show C.hQ (τ.rGap E.S E.a k).1 - 1 = k
  rw [C.hQR]
  ring
lemma f_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.fL E.S X - τ.fL E.S Y| ≤ 1 :=
  fL_lip E.hS C.q_lip C.hQL hX h
lemma g_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 :=
  gR_lip E.hS C.hR0 C.φ_lip C.φR hX h
lemma h_lip {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : (τ.stripGraph E.S).Adj X Y) :
    |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  have h1 := C.f_lip hX h
  have h2 := C.g_lip hX h
  unfold hR
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)
lemma q_adj {X Y : τ.SFace E.S} (h : (τ.stripGraph E.S).Adj X Y) : |C.hQ X.1 - C.hQ Y.1| ≤ 1 :=
  C.q_lip X Y h
lemma f_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.fL E.S X - τ.fL E.S Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.f_lip hX (hXu.adj hYu h)
lemma g_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.gR E.S E.a X - τ.gR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.g_lip hX (hXu.adj hYu h)
lemma h_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hX : τ.InStrip E.S X) (hXu : τ.AtV E.S X u)
    (hYu : τ.AtV E.S Y u) : |τ.hR E.S E.a X - τ.hR E.S E.a Y| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.h_lip hX (hXu.adj hYu h)
lemma q_atV {X Y : τ.SFace E.S} {u : D × ℤ × ℤ} (hXu : τ.AtV E.S X u) (hYu : τ.AtV E.S Y u) :
    |C.hQ X.1 - C.hQ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.q_adj (hXu.adj hYu h)
lemma f_lGap (k : ℤ) : τ.fL E.S (τ.lGap E.S k) = k := fL_lGap E.hS C.q_lip C.hQL k
lemma g_rGap (k : ℤ) : τ.gR E.S E.a (τ.rGap E.S E.a k) = k + 1 :=
  gR_rGap E.hS C.hR0 C.φ_lip C.φR k
lemma g_lGap (k : ℤ) : k + 1 ≤ τ.gR E.S E.a (τ.lGap E.S k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightA C.hτ
  exact (fL_lt_gR_lGap E.hS C.hR0 (hψ.sLip E.hA) hψL hψR k).2
lemma f_rGap (k : ℤ) : k + 2 ≤ τ.fL E.S (τ.rGap E.S E.a k) := by
  obtain ⟨ψ, hψ, hψL, hψR⟩ := E.exists_heightB C.hτ
  refine (gR_lt_fL_rGap E.hS C.hR0 C.φ_lip C.φR (hψ.sLip E.hB) hψL (fun k => ?_) k).2
  rw [hψR]
  have h1 : (2 : ℤ) ≤ ((E.n + 1 : ℕ) : ℤ) := by have := E.hn; push_cast; omega
  have h2 := E.he
  nlinarith
lemma h_lGap (k : ℤ) : τ.hR E.S E.a (τ.lGap E.S k) = k := by
  unfold hR
  rw [C.f_lGap]
  exact min_eq_left (by linarith [C.g_lGap k])
lemma h_rGap (k : ℤ) : τ.hR E.S E.a (τ.rGap E.S E.a k) = k + 1 := by
  unfold hR
  rw [C.g_rGap]
  exact min_eq_right (by linarith [C.f_rGap k])
lemma q_le_h {X : τ.SFace E.S} (hX : τ.InStrip E.S X) : C.hQ X.1 ≤ τ.hR E.S E.a X :=
  le_hR E.hS C.hR0 C.q_lip C.hQL C.hQR hX
lemma lGap_inj {k k' : ℤ} (h : τ.lGap E.S k = τ.lGap E.S k') : k = k' := by
  have := congrArg (τ.fL E.S) h
  rwa [C.f_lGap, C.f_lGap] at this
lemma rGap_inj {k k' : ℤ} (h : τ.rGap E.S E.a k = τ.rGap E.S E.a k') : k = k' := by
  have := congrArg (τ.gR E.S E.a) h
  rw [C.g_rGap, C.g_rGap] at this
  linarith
lemma lGap_ne_rGap (k k' : ℤ) : τ.lGap E.S k ≠ τ.rGap E.S E.a k' := by
  intro h
  have h1 := C.g_lGap k
  have h2 := C.f_rGap k'
  rw [h, C.g_rGap] at h1
  rw [← h, C.f_lGap] at h2
  linarith
lemma det_Q : det (τ.cls C.Q) (τ.curveCls E.S) = E.n + 1 := by
  have h1 := C.hQh.shift (τ.lGap E.S 0).1 (τ.curveCls E.S)
  have h2 := C.hQL (0 + (E.n + 1))
  rw [lGap_add] at h2
  rw [C.hQL] at h1
  change C.hQ (τ.shiftFace (τ.curveCls E.S) (τ.lGap E.S 0).1) = _ at h2
  rw [h1] at h2
  linarith
lemma q_shift (X : τ.SFace E.S) (t : ℤ) :
    C.hQ (τ.sshift E.S (t • τ.curveCls E.S) X).1 = C.hQ X.1 + t * (E.n + 1) := by
  show C.hQ (τ.shiftFace (t • τ.curveCls E.S) X.1) = _
  rw [C.hQh.shift, ← C.det_Q]
  congr 1
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
lemma f_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.fL E.S (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.fL E.S X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := fL_shift E.hS C.q_lip C.hQL (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith
lemma g_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.gR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.gR E.S E.a X + t * (E.n + 1) := by
  induction t using Int.induction_on with
  | zero => simp [sshift_zero]
  | succ t ih =>
    rw [add_smul, one_smul, ← sshift_add,
      gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX t), ih]
    ring
  | pred t ih =>
    have h1 := gR_shift E.hS C.hR0 C.φ_lip C.φR E.ha (InStrip.sshift_zsmul E.hS hX (-↑t - 1))
    rw [sshift_add, show (-↑t - 1) • τ.curveCls E.S + τ.curveCls E.S = (-↑t : ℤ) • τ.curveCls E.S by
      rw [sub_smul, one_smul]; abel, ih] at h1
    linarith
lemma h_shift {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (t : ℤ) :
    τ.hR E.S E.a (τ.sshift E.S (t • τ.curveCls E.S) X) = τ.hR E.S E.a X + t * (E.n + 1) := by
  unfold hR
  rw [C.f_shift hX, C.g_shift hX, min_add_add_right]
lemma sface_eq_shift {X Y : τ.SFace E.S} (hX : τ.InStrip E.S X) (hY : τ.InStrip E.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ E.S.hIn) (hout : X.2 ≠ E.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift E.S (t • τ.curveCls E.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B E.ha hX hY h hin
    hout
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD E.S u) (hv : τ.InStripD E.S v)
    (h : E.S.cut.vert u.1 = E.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV E.S (u.1, u.2 + t • τ.curveCls E.S) v := by
  have hw : SameSV E.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD E.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls E.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm
end ArcCtx
end SixData
end TorusCoords
end GNW.CMap
end

-- === MOD 218: GNW.TorusSixArcHole ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace SixData
variable {E : SixData τ}
section Aux
variable {n : ℕ} {S : M.VFCurve n}
lemma sah_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) {i : Fin (n + 1)}
    {x y : D} (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hi : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ p' : D × ℤ × ℤ, τ.InStripD S p' ∧ p'.1 = x ∧ τ.cover.face p' = τ.cover.face p := by
  obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hex
  exact ⟨(τ.cover.φ ^ m) p, hp.cylReach hr, (sr_cover_φ_pow_fst m p).trans hm,
    sr_cover_face_pow m p⟩
end Aux
namespace ArcCtx
variable (C : E.ArcCtx)
include C
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hq : τ.InStripD E.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface E.S q = τ.sshift E.S (t • τ.curveCls E.S) (τ.sface E.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls E.S) p := Prod.ext h.symm ht
  rw [e]
  rfl
lemma sah_corner (i : Fin (E.n + 1)) (z : ℤ × ℤ) :
    C.hQ (τ.cover.cornerFace (E.S.outC i, z)) = C.hQ (τ.cover.cornerFace (E.S.inC i, z)) + 1 := by
  have hP := potential_pow' (π := M.σ) (G := fun c => C.hQ (τ.cover.cornerFace (c, z)))
    (h := M.flow C.Q) (fun c => C.hQh.rot (c, z)) (E.S.sectorLen i) (E.S.inC i)
  rw [E.S.pow_sectorLen i, ← E.S.sum_sector (M.flow C.Q) i, C.hQpos i] at hP
  exact hP
theorem lGap_of_hOut {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hOut) :
    ∃ k, X = τ.lGap E.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff E.hS hi).1 hc)
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC E.hS i 0, E.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD E.S
      (τ.cover.α (E.S.outC (sIdx E.n ((i : ℕ) : ℤ)), τ.sPos E.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap E.hS (τ.sPos_succ E.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]
theorem rGap_of_hIn {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hIn) :
    ∃ k, X = τ.rGap E.S E.a k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff E.hS hi).1 hc)
  have hcx : E.S.cut.face (M.α (E.S.inC (i + 1))) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC E.hS (i + 1) 0, E.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, hcx]
  have hq : τ.InStripD E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    have := srg_inStripD_rGap C.hτ E.hS E.hA E.tight_A E.hAa E.ha ((i : ℕ) : ℤ)
    rwa [sIdx_fin] at this
  have hqR : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) =
      τ.rGap E.S E.a ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hqi : M.face (M.σ (E.S.outC i)) = E.S.face i := rfl
  have hqc : E.S.cut.face (M.σ (E.S.outC i)) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face E.hS i, VFCurve.cut_cornerFace_inC E.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := sah_anchor E.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff E.hS hqi).1 hqc)
  have hqsf : τ.sface E.S q' = τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    refine Prod.ext hq'f ?_
    show E.S.cut.face q'.1 = E.S.cut.face (M.σ (E.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]
theorem lcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) :
    SameSV E.S r (E.S.outC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧
      τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) := by
  have hsv : SameSV E.S r (E.S.outC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i r.1).2 hi)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.outC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hout : E.S.cut.cornerFace (E.S.outC i) = E.S.hOut := VFCurve.cut_cornerFace_outC E.hS i 0
  obtain ⟨k, hk⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hout)
  obtain ⟨k', hk'⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hout)
  have e1 : (τ.scf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.outC i), r.2) = τ.cover.face (M.σ (E.S.inC i), r.2)
    rw [VFCurve.cut_σ_outC E.hS]
  have e2 : (τ.ccf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hk, hk', C.hQL k, C.hQL k'] at h1
  exact ⟨k, hk, by rw [hk', h1]⟩
theorem rcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) :
    SameSV E.S r (E.S.inC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
      τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k := by
  have hsv : SameSV E.S r (E.S.inC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff E.hS i r.1).2 ⟨hv, hi⟩)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.inC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hin : E.S.cut.cornerFace (E.S.inC i) = E.S.hIn := VFCurve.cut_cornerFace_inC E.hS i 0
  obtain ⟨ka, hka⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hin)
  obtain ⟨kb, hkb⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hin)
  have e1 : (τ.scf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.inC i), r.2) = τ.cover.face (M.σ (E.S.outC i), r.2)
    rw [VFCurve.cut_σ_inC E.hS]
  have e2 : (τ.ccf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hka, hkb, C.hQR ka, C.hQR kb] at h1
  have hab : ka = kb + 1 := by linarith
  exact ⟨kb, by rw [hka, hab], hkb⟩
theorem lcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧ τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) ∧
    ∀ X, τ.AtV E.S X r → (τ.fL E.S X = k ∨ τ.fL E.S X = k + 1) ∧ k + 1 ≤ τ.gR E.S E.a X ∧
      (C.hQ X.1 = k ∨ C.hQ X.1 = k + 1) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.lcopy hr hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.lGap E.S k) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.lGap E.S (k + 1)) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have f1 := C.f_atV (inStrip_lGap E.hS k) hA hX
  have f2 := C.f_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have g2 := C.g_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.f_lGap k] at f1
  rw [C.f_lGap (k + 1)] at f2
  rw [C.hQL k] at q1
  rw [C.hQL (k + 1)] at q2
  have g0 := C.g_lGap (k + 1)
  rw [abs_le] at f1 f2 g2 q1 q2
  refine ⟨by omega, by omega, by omega⟩
theorem rcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
    τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k ∧
    ∀ X, τ.AtV E.S X r → (τ.gR E.S E.a X = k + 1 ∨ τ.gR E.S E.a X = k + 2) ∧
      k + 2 ≤ τ.fL E.S X ∧ (C.hQ X.1 = k + 1 ∨ C.hQ X.1 = k + 2) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.rcopy hr hv hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.rGap E.S E.a (k + 1)) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.rGap E.S E.a k) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have g1 := C.g_atV (C.hR0 (k + 1)) hA hX
  have g2 := C.g_atV (C.hR0 k) hB hX
  have f1 := C.f_atV (C.hR0 (k + 1)) hA hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.g_rGap (k + 1)] at g1
  rw [C.g_rGap k] at g2
  rw [C.hQR (k + 1)] at q1
  rw [C.hQR k] at q2
  have f0 := C.f_rGap (k + 1)
  rw [abs_le] at g1 g2 f1 q1 q2
  refine ⟨by omega, by omega, by omega⟩
end ArcCtx
end SixData
end GNW.CMap.TorusCoords
end

-- === MOD 219: GNW.TorusFiveBlueArcBase ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public structure BlueCtx (τ : M.TorusCoords) where
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  n : ℕ
  S : M.VFCurve n
  hS : S.IsSimple
  A : Finset D
  hA : M.IsFamily A
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  B : Finset D
  hB : M.Balanced B
  hAB : det (τ.cls A) (τ.cls B) ≠ 0
  T : ℤ × ℤ
  hT : det T (τ.curveCls S) = 1
  hR : ∀ k, τ.InStrip S (τ.rGap S T k)
  ψ : τ.cover.Face → ℤ
  hψ : τ.IsHeight A ψ
  hψL : ∀ k, ψ (τ.lGap S k).1 = k
namespace BlueCtx
variable {τ : M.TorusCoords} (C : BlueCtx τ)
lemma ψ_adj {X Y : τ.SFace C.S} (h : (τ.stripGraph C.S).Adj X Y) : |C.ψ X.1 - C.ψ Y.1| ≤ 1 :=
  C.hψ.sLip C.hA X Y h
lemma ψ_atV {X Y : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) :
    |C.ψ X.1 - C.ψ Y.1| ≤ 1 := by
  by_cases h : X = Y
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · exact C.ψ_adj (hX.adj hY h)
lemma ψ_rGap (k : ℤ) : C.ψ (τ.rGap C.S C.T k).1 = k + det (τ.cls C.A) C.T := by
  rw [C.hψ.rGap (S := C.S) C.T k, C.hψL]
lemma ψ_sshift (X : τ.SFace C.S) (t : ℤ) :
    C.ψ (τ.sshift C.S (t • τ.curveCls C.S) X).1 = C.ψ X.1 + t * (C.n + 1) := by
  show C.ψ (τ.shiftFace (t • τ.curveCls C.S) X.1) = _
  rw [C.hψ.shift]
  have h := C.hSA
  push_cast at h
  rw [h]
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
lemma lGap_inj {k k' : ℤ} (h : τ.lGap C.S k = τ.lGap C.S k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simpa only [C.hψL] using this
lemma rGap_inj {k k' : ℤ} (h : τ.rGap C.S C.T k = τ.rGap C.S C.T k') : k = k' := by
  have := congrArg (fun X : τ.SFace C.S => C.ψ X.1) h
  simp only [C.ψ_rGap] at this
  linarith
lemma corner (i : Fin (C.n + 1)) (z : ℤ × ℤ) :
    C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = C.ψ (τ.cover.cornerFace (C.S.inC i, z)) + 1 := by
  have h : C.ψ (τ.cover.cornerFace (C.S.outC i, z)) - C.ψ (τ.cover.cornerFace (C.S.inC i, z)) = 1 :=
    potential_tight C.hτ C.hA (Q := fun c => C.ψ (τ.cover.cornerFace (c, z)))
      (fun c => C.hψ.rot (c, z)) C.S C.hSA i
  linarith
lemma sameSV_outC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i) :
    SameSV C.S u (C.S.outC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff C.hS i u.1).2 hu)
lemma sameSV_inC {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) : SameSV C.S u (C.S.inC i, u.2) :=
  sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff C.hS i u.1).2 ⟨hv, hu⟩)
lemma inC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.inC j) : M.vert u.1 = C.S.vertex j ∧ u.1 ∉ C.S.sector j :=
  (VFCurve.cut_vert_eq_inC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)
lemma outC_corner {u q : D × ℤ × ℤ} (hq : SameSV C.S u q) {j : Fin (C.n + 1)}
    (h : q.1 = C.S.outC j) : u.1 ∈ C.S.sector j :=
  (VFCurve.cut_vert_eq_outC_iff C.hS j u.1).1 (by rw [← h]; exact hq.cut_vert)
lemma scf_outC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.outC i, z)).1 = τ.cover.cornerFace (C.S.inC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.outC i), z) = τ.cover.face (M.σ (C.S.inC i), z)
  rw [VFCurve.cut_σ_outC C.hS]
lemma scf_inC_fst (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.scf C.S (C.S.inC i, z)).1 = τ.cover.cornerFace (C.S.outC i, z) := by
  rw [scf_fst]
  show τ.cover.face (C.S.cut.σ (C.S.inC i), z) = τ.cover.face (M.σ (C.S.outC i), z)
  rw [VFCurve.cut_σ_inC C.hS]
lemma ccf_outC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.outC i, z)).2 = C.S.hOut :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_outC C.hS i 0)
lemma ccf_inC_snd (z : ℤ × ℤ) (i : Fin (C.n + 1)) :
    (τ.ccf C.S (C.S.inC i, z)).2 = C.S.hIn :=
  (ccf_snd _).trans (VFCurve.cut_cornerFace_inC C.hS i 0)
lemma lcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hu : u.1 ∈ C.S.sector i)
    {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u) (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.outC i, u.2)).1 = C.ψ X.1 ∧
      C.ψ (τ.ccf C.S (C.S.outC i, u.2)).1 = C.ψ Y.1 := by
  have hsv := C.sameSV_outC hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.outC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.outC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_outC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega
lemma rcopy_vals {u : D × ℤ × ℤ} {i : Fin (C.n + 1)} (hv : M.vert u.1 = C.S.vertex i)
    (hu : u.1 ∉ C.S.sector i) {X Y : τ.SFace C.S} (hX : τ.AtV C.S X u) (hY : τ.AtV C.S Y u)
    (hXY : C.ψ Y.1 = C.ψ X.1 + 1) :
    C.ψ (τ.scf C.S (C.S.inC i, u.2)).1 = C.ψ Y.1 ∧
      C.ψ (τ.ccf C.S (C.S.inC i, u.2)).1 = C.ψ X.1 := by
  have hsv := C.sameSV_inC hv hu
  have hA : τ.AtV C.S (τ.scf C.S (C.S.inC i, u.2)) u := (atV_scf _).congr hsv.symm
  have hB : τ.AtV C.S (τ.ccf C.S (C.S.inC i, u.2)) u := (atV_ccf _).congr hsv.symm
  have hc := C.corner i u.2
  rw [← C.scf_inC_fst, ← ccf_fst (τ := τ) (S := C.S)] at hc
  have h1 := C.ψ_atV hA hX
  have h2 := C.ψ_atV hA hY
  have h3 := C.ψ_atV hB hX
  have h4 := C.ψ_atV hB hY
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> omega
lemma exists_noncut {X : τ.SFace C.S} {u : D × ℤ × ℤ} (hX : τ.AtV C.S X u)
    (hnc : ∀ q : D × ℤ × ℤ, SameSV C.S u q → C.S.cut.cornerFace q.1 = X.2 →
      ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) :
    ∃ q, SameSV C.S u q ∧ (∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j) ∧
      τ.scf C.S q = X ∧ τ.ccf C.S q = X := by
  obtain ⟨q, hq, hXq⟩ := hX.cases
  have hc : C.S.cut.cornerFace q.1 = X.2 := by
    rcases hXq with h | h
    · rw [h]; exact (scf_snd q).symm
    · rw [h]; exact (ccf_snd q).symm
  have hn := hnc q hq hc
  have he : τ.scf C.S q = τ.ccf C.S q := scf_eq_ccf hn
  rcases hXq with h | h
  · exact ⟨q, hq, hn, h.symm, he.symm.trans h.symm⟩
  · exact ⟨q, hq, hn, he.trans h.symm, h.symm⟩
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD C.S p) (hq : τ.InStripD C.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface C.S q = τ.sshift C.S (t • τ.curveCls C.S) (τ.sface C.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls C.S) p := Prod.ext h.symm ht
  rw [e]
  rfl
theorem lGap_of_hOut {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hOut) :
    ∃ k, X = τ.lGap C.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff C.hS hi).1 hc)
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC C.hS i 0, C.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD C.S
      (τ.cover.α (C.S.outC (sIdx C.n ((i : ℕ) : ℤ)), τ.sPos C.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap C.hS (τ.sPos_succ C.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]
theorem rGap_of_hIn {X : τ.SFace C.S} (hX : τ.InStrip C.S X) (h : X.2 = C.S.hIn) :
    ∃ k, X = τ.rGap C.S C.T k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff C.hS X).1 hX
  have hc : C.S.cut.face p.1 = C.S.cut.cornerFace (C.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = C.S.face i := by
    by_contra hno
    push_neg at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := SixData.sah_anchor C.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff C.hS hi).1 hc)
  have hcx : C.S.cut.face (M.α (C.S.inC (i + 1))) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC C.hS (i + 1) 0, C.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface C.S p' = τ.sface C.S p := by
    refine Prod.ext hp'f ?_
    show C.S.cut.face p'.1 = C.S.cut.face p.1
    rw [hc, hp'1, hcx]
  have hqR : τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) =
      τ.rGap C.S C.T ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hq : τ.InStripD C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    obtain ⟨r, hr, hr'⟩ := (inStrip_iff C.hS _).1 (C.hR ((i : ℕ) : ℤ))
    rw [← hqR] at hr'
    exact hr.cylReach (sr_cylReach_of_sface_eq C.hS hr')
  have hqi : M.face (M.σ (C.S.outC i)) = C.S.face i := rfl
  have hqc : C.S.cut.face (M.σ (C.S.outC i)) = C.S.cut.cornerFace (C.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face C.hS i, VFCurve.cut_cornerFace_inC C.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := SixData.sah_anchor C.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff C.hS hqi).1 hqc)
  have hqsf : τ.sface C.S q' =
      τ.sface C.S (M.σ (C.S.outC i), τ.sPos C.S ((i : ℕ) : ℤ) + C.T) := by
    refine Prod.ext hq'f ?_
    show C.S.cut.face q'.1 = C.S.cut.face (M.σ (C.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (C.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]
lemma face_shift {X Y : τ.SFace C.S} (hX : τ.InStrip C.S X) (hY : τ.InStrip C.S Y)
    (h : X.2 = Y.2) (hin : X.2 ≠ C.S.hIn) (hout : X.2 ≠ C.S.hOut) :
    ∃ t : ℤ, Y = τ.sshift C.S (t • τ.curveCls C.S) X :=
  inStrip_sface_eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hX hY h hin hout
lemma vert_shift {u v : D × ℤ × ℤ} (hu : τ.InStripD C.S u) (hv : τ.InStripD C.S v)
    (h : C.S.cut.vert u.1 = C.S.cut.vert v.1) :
    ∃ t : ℤ, SameSV C.S (u.1, u.2 + t • τ.curveCls C.S) v := by
  have hw : SameSV C.S v (u.1, v.2) := sameSV_of_cut_vert rfl h.symm
  have hw' : τ.InStripD C.S (u.1, v.2) := hv.cylReach (cylReach_of_sameSV hw)
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ C.hS C.hA.balanced C.hB C.hAB C.hT hu hw' rfl
  refine ⟨t, ?_⟩
  have e : (u.1, u.2 + t • τ.curveCls C.S) = (u.1, v.2) := Prod.ext rfl ht.symm
  rw [e]
  exact hw.symm
end BlueCtx
end GNW.CMap.TorusCoords
end

-- === MOD 220: GNW.TorusFiveBlueArcStrip ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace BlueCtx
variable {τ : M.TorusCoords} (C : BlueCtx τ)
public def Cand (lo hi : ℤ) (m : ℕ) : Prop :=
  ∃ (Z : ℕ → τ.SFace C.S) (V : ℕ → D × ℤ × ℤ) (c : ℤ), τ.InStrip C.S (Z 0) ∧
    (∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) ∧
    (∀ k ≤ m + 1, C.ψ (Z k).1 = c + k) ∧ (Z 0).2 = C.S.hIn ∧ (Z (m + 1)).2 = C.S.hOut ∧
    lo ≤ c ∧ c + m + 1 ≤ hi
public structure BStrip where
  m : ℕ
  Z : ℕ → τ.SFace C.S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  inStrip0 : τ.InStrip C.S (Z 0)
  atL : ∀ k ≤ m, τ.AtV C.S (Z k) (V k)
  atR : ∀ k ≤ m, τ.AtV C.S (Z (k + 1)) (V k)
  up : ∀ k ≤ m + 1, C.ψ (Z k).1 = c + k
  hm : m + 1 ≤ C.n
  start : (Z 0).2 = C.S.hIn
  stop : (Z (m + 1)).2 = C.S.hOut
  hole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut
  rcopy0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0
  lcopym : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m
lemma inStrip_chain {m : ℕ} {Z : ℕ → τ.SFace C.S} {V : ℕ → D × ℤ × ℤ}
    (h0 : τ.InStrip C.S (Z 0))
    (hat : ∀ k ≤ m, τ.AtV C.S (Z k) (V k) ∧ τ.AtV C.S (Z (k + 1)) (V k)) :
    ∀ k ≤ m + 1, τ.InStrip C.S (Z k) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨h1, h2⟩ := hat k (by omega)
    exact AtV.inStrip C.hS (AtV.inStripD C.hS (ih (by omega)) h1) h2
theorem exists_bStrip {lo hi : ℤ} (hlh : hi - lo ≤ C.n) {m0 : ℕ} (h0 : C.Cand lo hi m0) :
    ∃ B : C.BStrip, lo ≤ B.c ∧ B.c + B.m + 1 ≤ hi := by
  classical
  have hex : ∃ m, C.Cand lo hi m := ⟨m0, h0⟩
  obtain ⟨Z, V, c, hZ0, hat, hψ, hst, hsp, hlo, hhi⟩ := Nat.find_spec hex
  have hmin : ∀ m', m' < Nat.find hex → ¬ C.Cand lo hi m' := fun m' h => Nat.find_min hex h
  generalize Nat.find hex = m at hat hψ hsp hhi hmin
  have hstrip := C.inStrip_chain hZ0 hat
  have hhole : ∀ k, 1 ≤ k → k ≤ m → (Z k).2 ≠ C.S.hIn ∧ (Z k).2 ≠ C.S.hOut := by
    intro k hk1 hkm
    constructor
    · intro hin
      refine hmin (m - k) (by omega) ⟨fun j => Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · show τ.InStrip C.S (Z (0 + k))
        rw [zero_add]; exact hstrip k (by omega)
      · intro j hj
        have h := hat (j + k) (by omega)
        show τ.AtV C.S (Z (j + k)) (V (j + k)) ∧ τ.AtV C.S (Z (j + 1 + k)) (V (j + k))
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
      · intro j hj
        show C.ψ (Z (j + k)).1 = c + k + j
        rw [hψ (j + k) (by omega)]
        push_cast; ring
      · show (Z (0 + k)).2 = C.S.hIn
        rw [zero_add]; exact hin
      · show (Z (m - k + 1 + k)).2 = C.S.hOut
        rw [show m - k + 1 + k = m + 1 by omega]; exact hsp
      · omega
      · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
        rw [this]; linarith
    · intro hout
      refine hmin (k - 1) (by omega) ⟨Z, V, c, hZ0, fun j hj => hat j (by omega),
        fun j hj => hψ j (by omega), hst, ?_, hlo, ?_⟩
      · rw [show k - 1 + 1 = k by omega]; exact hout
      · have : ((k - 1 : ℕ) : ℤ) = k - 1 := by
          rw [Nat.cast_sub (by omega)]; rfl
        rw [this]
        have : (k : ℤ) ≤ m := by exact_mod_cast hkm
        linarith
  have hR0 : ∀ k ≤ m, ∀ i, M.vert (V k).1 = C.S.vertex i → (V k).1 ∉ C.S.sector i → k = 0 := by
    intro k hkm i hv hs
    by_contra hk0
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_inC hv hs
    have hat0 : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.rcopy_vals hv hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin (m - k) (by omega) ⟨fun j => if j = 0 then τ.ccf C.S (C.S.inC i, (V k).2)
      else Z (j + k), fun j => V (j + k), c + k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [if_pos rfl]
      exact AtV.inStrip C.hS hDk hat0
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, zero_add, if_neg (show (1 : ℕ) ≠ 0 by omega)]
        refine ⟨hat0, ?_⟩
        rw [add_comm]; exact (hat k hkm).2
      · rw [if_neg (show j ≠ 0 by omega), if_neg (show j + 1 ≠ 0 by omega)]
        have h := hat (j + k) (by omega)
        rw [show j + 1 + k = j + k + 1 by omega]
        exact h
    · intro j hj
      dsimp only
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · rw [if_pos rfl, hval, hψ k (by omega)]; push_cast; ring
      · rw [if_neg (show j ≠ 0 by omega), hψ (j + k) (by omega)]; push_cast; ring
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_inC_snd _ i
    · dsimp only
      rw [if_neg (show m - k + 1 ≠ 0 by omega), show m - k + 1 + k = m + 1 by omega]
      exact hsp
    · omega
    · have : ((m - k : ℕ) : ℤ) = m - k := Nat.cast_sub hkm
      rw [this]; linarith
  have hLm : ∀ k ≤ m, ∀ i, (V k).1 ∈ C.S.sector i → k = m := by
    intro k hkm i hs
    by_contra hkm'
    have hDk : τ.InStripD C.S (V k) := AtV.inStripD C.hS (hstrip k (by omega)) (hat k hkm).1
    have hsv := C.sameSV_outC hs
    have hat1 : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (V k).2)) (V k) := (atV_ccf _).congr hsv.symm
    have hval := (C.lcopy_vals hs (hat k hkm).1 (hat k hkm).2
      (by rw [hψ k (by omega), hψ (k + 1) (by omega)]; push_cast; ring)).2
    refine hmin k (by omega) ⟨fun j => if j = k + 1 then τ.ccf C.S (C.S.outC i, (V k).2)
      else Z j, V, c, ?_, ?_, ?_, ?_, ?_, hlo, ?_⟩
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hZ0
    · intro j hj
      dsimp only
      rw [if_neg (show j ≠ k + 1 by omega)]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [if_neg (show j + 1 ≠ k + 1 by omega)]
        exact hat j (by omega)
      · obtain rfl : j = k := by omega
        rw [if_pos rfl]
        exact ⟨(hat j hkm).1, hat1⟩
    · intro j hj
      dsimp only
      by_cases hjk : j = k + 1
      · subst hjk
        rw [if_pos rfl, hval, hψ (k + 1) (by omega)]
      · rw [if_neg hjk]
        exact hψ j (by omega)
    · dsimp only
      rw [if_neg (show (0 : ℕ) ≠ k + 1 by omega)]
      exact hst
    · dsimp only
      rw [if_pos rfl]
      exact C.ccf_outC_snd _ i
    · have : (k : ℤ) < m := by exact_mod_cast (show k < m by omega)
      linarith
  have hmn : m + 1 ≤ C.n := by
    have : ((m + 1 : ℕ) : ℤ) ≤ C.n := by push_cast; linarith
    exact_mod_cast this
  exact ⟨⟨m, Z, V, c, hZ0, fun k hk => (hat k hk).1, fun k hk => (hat k hk).2, hψ, hmn, hst, hsp,
    hhole, hR0, hLm⟩, hlo, hhi⟩
lemma walk_ψ_lip {X Y : τ.SFace C.S} (p : (τ.stripGraph C.S).Walk X Y) :
    ∀ d i, i + d ≤ p.length → |C.ψ (p.getVert (i + d)).1 - C.ψ (p.getVert i).1| ≤ d := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := C.ψ_adj (p.adj_getVert_succ (i := i + d) (by omega))
    rw [show i + (d + 1) = i + d + 1 by omega]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem cand_of_walk {u v : ℤ} (huv : v < u)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : C.Cand v u (p.length - 1) := by
  classical
  set ℓ := p.length with hℓ
  have hlip := C.walk_ψ_lip p
  have hψ0 : C.ψ (p.getVert 0).1 = u := by rw [p.getVert_zero, C.hψL]
  have hψℓ : C.ψ (p.getVert ℓ).1 = v := by
    rw [hℓ, p.getVert_length, C.ψ_rGap]; ring
  have hℓpos : 1 ≤ ℓ := by
    by_contra h0
    have h0' : ℓ = 0 := by omega
    rw [h0'] at hψℓ
    rw [hψ0] at hψℓ
    omega
  have hval : ∀ k ≤ ℓ, C.ψ (p.getVert (ℓ - k)).1 = v + k := by
    intro k hk
    have h1 := hlip (ℓ - k) 0 (by omega)
    have h2 := hlip k (ℓ - k) (by omega)
    rw [zero_add, hψ0] at h1
    rw [show ℓ - k + k = ℓ by omega, hψℓ] at h2
    rw [abs_le] at h1 h2
    have hc : ((ℓ - k : ℕ) : ℤ) = ℓ - k := Nat.cast_sub hk
    rw [hc] at h1
    apply le_antisymm <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hV : ∀ k, ∃ w : D × ℤ × ℤ, k < ℓ →
      τ.AtV C.S (p.getVert (ℓ - k)) w ∧ τ.AtV C.S (p.getVert (ℓ - (k + 1))) w := by
    intro k
    by_cases hk : k < ℓ
    · have hadj := p.adj_getVert_succ (i := ℓ - (k + 1)) (by omega)
      rw [show ℓ - (k + 1) + 1 = ℓ - k by omega] at hadj
      obtain ⟨w, h1, h2⟩ := exists_atV_of_adj hadj
      exact ⟨w, fun _ => ⟨h2, h1⟩⟩
    · exact ⟨τ.sBase C.S, fun h => absurd h hk⟩
  choose V hV using hV
  refine ⟨fun k => p.getVert (ℓ - k), V, v, ?_, fun k hk => hV k (by omega), ?_, ?_, ?_, le_rfl, ?_⟩
  · show τ.InStrip C.S (p.getVert (ℓ - 0))
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact C.hR _
  · intro k hk
    exact hval k (by omega)
  · show (p.getVert (ℓ - 0)).2 = C.S.hIn
    rw [Nat.sub_zero, hℓ, p.getVert_length]
    exact rGap_snd C.hS _ _
  · show (p.getVert (ℓ - (ℓ - 1 + 1))).2 = C.S.hOut
    rw [show ℓ - (ℓ - 1 + 1) = 0 by omega, p.getVert_zero]
    exact lGap_snd C.hS _
  · have : ((ℓ - 1 : ℕ) : ℤ) = ℓ - 1 := by rw [Nat.cast_sub hℓpos]; rfl
    rw [this]; linarith
end BlueCtx
end GNW.CMap.TorusCoords
end

-- === MOD 221: GNW.TorusFiveBlueArcProj ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace BlueCtx
variable {τ : M.TorusCoords} {C : BlueCtx τ}
lemma eq_of_eq_add_mul {a b t N : ℤ} (hN : 0 < N) (h : a = b + t * N) (hab : |a - b| < N) :
    a = b := by
  rw [abs_lt] at hab
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have : t * N ≤ -N := by nlinarith
    linarith
  · subst ht; simpa using h
  · have : N ≤ t * N := by nlinarith
    linarith
lemma hIn_ne_hOut (C : BlueCtx τ) : C.S.hIn ≠ C.S.hOut :=
  VFCurve.cut_cornerFace_inC_ne_outC C.hS 0 0
namespace BStrip
variable (B : C.BStrip)
lemma inStrip : ∀ k ≤ B.m + 1, τ.InStrip C.S (B.Z k) :=
  C.inStrip_chain B.inStrip0 fun k hk => ⟨B.atL k hk, B.atR k hk⟩
lemma inStripD {k : ℕ} (hk : k ≤ B.m) : τ.InStripD C.S (B.V k) :=
  AtV.inStripD C.hS (B.inStrip k (by omega)) (B.atL k hk)
lemma up_succ {k : ℕ} (hk : k ≤ B.m) : C.ψ (B.Z (k + 1)).1 = C.ψ (B.Z k).1 + 1 := by
  rw [B.up k (by omega), B.up (k + 1) (by omega)]; push_cast; ring
lemma face_inj {k k' : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ B.m) (hk1' : 1 ≤ k') (hk' : k' ≤ B.m)
    (h : (B.Z k).2 = (B.Z k').2) : k = k' := by
  obtain ⟨t, ht⟩ := C.face_shift (B.inStrip k (by omega)) (B.inStrip k' (by omega)) h
    (B.hole k hk1 hk).1 (B.hole k hk1 hk).2
  have e := congrArg (fun X : τ.SFace C.S => C.ψ X.1) ht
  simp only [C.ψ_sshift, B.up k (by omega), B.up k' (by omega)] at e
  have hm := B.hm
  have : (k' : ℤ) = k := by
    refine eq_of_eq_add_mul (N := (C.n : ℤ) + 1) (t := t) (by positivity) (by linarith) ?_
    rw [abs_lt]; constructor <;> omega
  exact_mod_cast this.symm
lemma vert_inj {k k' : ℕ} (hk : k ≤ B.m) (hk' : k' ≤ B.m)
    (h : C.S.cut.vert (B.V k).1 = C.S.cut.vert (B.V k').1) : k = k' := by
  obtain ⟨t, ht⟩ := C.vert_shift (B.inStripD hk) (B.inStripD hk') h
  have h1 : τ.AtV C.S (τ.sshift C.S (t • τ.curveCls C.S) (B.Z k)) (B.V k') :=
    ((B.atL k hk).translate _).congr ht
  have h2 : τ.AtV C.S (τ.sshift C.S (t • τ.curveCls C.S) (B.Z (k + 1))) (B.V k') :=
    ((B.atR k hk).translate _).congr ht
  have e2 := C.ψ_atV h2 (B.atL k' hk')
  have e3 := C.ψ_atV h1 (B.atR k' hk')
  rw [C.ψ_sshift, B.up (k + 1) (by omega), B.up k' (by omega)] at e2
  rw [C.ψ_sshift, B.up k (by omega), B.up (k' + 1) (by omega)] at e3
  rw [abs_le] at e2 e3
  push_cast at e2 e3
  have hm := B.hm
  have : (k' : ℤ) = k := by
    refine eq_of_eq_add_mul (N := (C.n : ℤ) + 1) (t := t) (by positivity)
      (by linarith [e2.2, e3.1]) ?_
    rw [abs_lt]; constructor <;> omega
  exact_mod_cast this.symm
public def RC (k : ℕ) (i : Fin (C.n + 1)) : Prop :=
  M.vert (B.V k).1 = C.S.vertex i ∧ (B.V k).1 ∉ C.S.sector i
public def PSpec (k : ℕ) (P : D × ℤ × ℤ) : Prop :=
  SameSV C.S (B.V k) P ∧ ((∃ i, B.RC k i ∧ P.1 = C.S.inC i) ∨
    ((∀ i, ¬ B.RC k i) ∧ (∀ j, P.1 ≠ C.S.inC j ∧ P.1 ≠ C.S.outC j) ∧ τ.scf C.S P = B.Z k))
public def OSpec (k : ℕ) (O : D × ℤ × ℤ) : Prop :=
  SameSV C.S (B.V k) O ∧ ((∃ i, (B.V k).1 ∈ C.S.sector i ∧ O.1 = C.S.outC i) ∨
    ((∀ i, (B.V k).1 ∉ C.S.sector i) ∧ (∀ j, O.1 ≠ C.S.inC j ∧ O.1 ≠ C.S.outC j) ∧
      τ.ccf C.S O = B.Z (k + 1)))
lemma exists_P {k : ℕ} (hk : k ≤ B.m) : ∃ P, B.PSpec k P := by
  by_cases h : ∃ i, B.RC k i
  · obtain ⟨i, hi⟩ := h
    exact ⟨(C.S.inC i, (B.V k).2), C.sameSV_inC hi.1 hi.2, Or.inl ⟨i, hi, rfl⟩⟩
  · have hn : ∀ i, ¬ B.RC k i := fun i hi => h ⟨i, hi⟩
    have hnc0 : ∀ q : D × ℤ × ℤ, SameSV C.S (B.V k) q → C.S.cut.cornerFace q.1 = (B.Z k).2 →
        ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j := by
      intro q hq hc j
      refine ⟨fun hj => hn j (C.inC_corner hq hj), fun hj => ?_⟩
      rw [hj, VFCurve.cut_cornerFace_outC C.hS j 0] at hc
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact C.hIn_ne_hOut (B.start.symm.trans hc.symm)
      · exact (B.hole k hk0 hk).2 hc.symm
    obtain ⟨q, hq, hnc, hscf, -⟩ := C.exists_noncut (B.atL k hk) hnc0
    exact ⟨q, hq, Or.inr ⟨hn, hnc, hscf⟩⟩
lemma exists_O {k : ℕ} (hk : k ≤ B.m) : ∃ O, B.OSpec k O := by
  by_cases h : ∃ i, (B.V k).1 ∈ C.S.sector i
  · obtain ⟨i, hi⟩ := h
    exact ⟨(C.S.outC i, (B.V k).2), C.sameSV_outC hi, Or.inl ⟨i, hi, rfl⟩⟩
  · have hn : ∀ i, (B.V k).1 ∉ C.S.sector i := fun i hi => h ⟨i, hi⟩
    have hnc0 : ∀ q : D × ℤ × ℤ, SameSV C.S (B.V k) q →
        C.S.cut.cornerFace q.1 = (B.Z (k + 1)).2 → ∀ j, q.1 ≠ C.S.inC j ∧ q.1 ≠ C.S.outC j := by
      intro q hq hc j
      refine ⟨fun hj => ?_, fun hj => hn j (C.outC_corner hq hj)⟩
      rw [hj, VFCurve.cut_cornerFace_inC C.hS j 0] at hc
      rcases Nat.lt_or_ge k B.m with hkm | hkm
      · exact (B.hole (k + 1) (by omega) (by omega)).1 hc.symm
      · have hkm' : k = B.m := by omega
        rw [hkm'] at hc
        exact C.hIn_ne_hOut (hc.trans B.stop)
    obtain ⟨q, hq, hnc, -, hccf⟩ := C.exists_noncut (B.atR k hk) hnc0
    exact ⟨q, hq, Or.inr ⟨hn, hnc, hccf⟩⟩
lemma exists_PO : ∃ P O : ℕ → D × ℤ × ℤ, ∀ k ≤ B.m, B.PSpec k (P k) ∧ B.OSpec k (O k) := by
  have h : ∀ k, ∃ PO : (D × ℤ × ℤ) × (D × ℤ × ℤ), k ≤ B.m → B.PSpec k PO.1 ∧ B.OSpec k PO.2 := by
    intro k
    by_cases hk : k ≤ B.m
    · obtain ⟨P, hP⟩ := B.exists_P hk
      obtain ⟨O, hO⟩ := B.exists_O hk
      exact ⟨(P, O), fun _ => ⟨hP, hO⟩⟩
    · exact ⟨(B.V 0, B.V 0), fun h => absurd h hk⟩
  choose PO hPO using h
  exact ⟨fun k => (PO k).1, fun k => (PO k).2, fun k hk => hPO k hk⟩
lemma not_rc_of_mem {k : ℕ} {i i' : Fin (C.n + 1)} (hi : B.RC k i)
    (hi' : (B.V k).1 ∈ C.S.sector i') : False := by
  have hv : C.S.vertex i' = C.S.vertex i := (VFCurve.mem_sector_vert hi').symm.trans hi.1
  have hii : i' = i := C.hS.1 hv
  exact hi.2 (hii ▸ hi')
open Classical in
lemma sector_sum {k : ℕ} (hk : k ≤ B.m) {P O : D × ℤ × ℤ} (hP : B.PSpec k P)
    (hO : B.OSpec k O) :
    ∑ d ∈ C.S.cut.sectorOf P.1 O.1, M.flow C.A d = if ∃ i, B.RC k i then 0 else 1 := by
  obtain ⟨hPv, hP'⟩ := hP
  obtain ⟨hOv, hO'⟩ := hO
  set z := (B.V k).2 with hz
  have hPz : P = (P.1, z) := Prod.ext rfl hPv.1.symm
  have hOz : O = (O.1, z) := Prod.ext rfl hOv.1.symm
  have hψZ := B.up_succ hk
  let G : D → ℤ := fun c => C.ψ (τ.cover.cornerFace (c, z))
  have hG : ∀ c, G (M.σ c) = G c + M.flow C.A (M.σ c) := fun c => C.hψ.rot (c, z)
  have hPO : M.vert P.1 = M.vert O.1 := hPv.vert.symm.trans hOv.vert
  rcases hP' with ⟨i, hi, hPi⟩ | ⟨hnR, hPnc, hPs⟩
  ·
    rw [if_pos ⟨i, hi⟩]
    rcases hO' with ⟨i', hi', -⟩ | ⟨-, -, hOc⟩
    · exact (B.not_rc_of_mem hi hi').elim
    have hOv' : M.vert O.1 = C.S.vertex i ∧ O.1 ∉ C.S.sector i :=
      C.inC_corner (hOv.symm.trans (C.sameSV_inC hi.1 hi.2)) rfl
    rw [hPi, VFCurve.cut_sectorOf_inC_left C.hS i hOv'.1 hOv'.2,
      M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 ((VFCurve.vert_outC C.S i).trans hOv'.1.symm))]
    show C.ψ (τ.cover.cornerFace (O.1, z)) - C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = 0
    have e1 : τ.cover.cornerFace (O.1, z) = (B.Z (k + 1)).1 := by
      rw [← hOc, ccf_fst, ← hOz]
    have e2 : C.ψ (τ.cover.cornerFace (C.S.outC i, z)) = C.ψ (B.Z (k + 1)).1 := by
      rw [← C.scf_inC_fst]
      exact (C.rcopy_vals hi.1 hi.2 (B.atL k hk) (B.atR k hk) hψZ).1
    rw [e1, e2]; ring
  ·
    rw [if_neg (by rintro ⟨i, hi⟩; exact hnR i hi)]
    have hPfst : τ.cover.cornerFace (P.1, z) = (B.Z k).1 := by
      rw [← hPs, scf_eq_ccf hPnc, ccf_fst, ← hPz]
    rcases hO' with ⟨i, hi, hOi⟩ | ⟨hnL, -, hOc⟩
    ·
      have hPsec : P.1 ∈ C.S.sector i :=
        C.outC_corner (u := P) (q := (C.S.outC i, z)) (hPv.symm.trans (C.sameSV_outC hi)) rfl
      have hPv' : M.vert P.1 = M.vert (C.S.outC i) :=
        (VFCurve.mem_sector_vert hPsec).trans (VFCurve.vert_outC C.S i).symm
      rw [hOi, VFCurve.cut_sectorOf_outC_right C.hS i hPsec (hPnc i).2,
        M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 hPv')]
      show C.ψ (τ.cover.cornerFace (C.S.outC i, z)) - C.ψ (τ.cover.cornerFace (P.1, z)) = 1
      have e : τ.cover.cornerFace (C.S.outC i, z) = (τ.ccf C.S (C.S.outC i, z)).1 :=
        (ccf_fst _).symm
      rw [hPfst, e, (C.lcopy_vals hi (B.atL k hk) (B.atR k hk) hψZ).2, hψZ]; ring
    ·
      have hnS : ∀ i, M.vert P.1 ≠ C.S.vertex i := by
        intro i hi
        have hvi : M.vert (B.V k).1 = C.S.vertex i := hPv.vert.trans hi
        by_cases hs : (B.V k).1 ∈ C.S.sector i
        · exact hnL i hs
        · exact hnR i ⟨hvi, hs⟩
      rw [VFCurve.cut_sectorOf_of_not hnS hPO,
        M.sum_sectorOf_eq (Q := G) hG ((M.vert_eq_iff _ _).1 hPO)]
      show C.ψ (τ.cover.cornerFace (O.1, z)) - C.ψ (τ.cover.cornerFace (P.1, z)) = 1
      have hOfst : τ.cover.cornerFace (O.1, z) = (B.Z (k + 1)).1 := by
        rw [← hOc, ccf_fst, ← hOz]
      rw [hPfst, hOfst, hψZ]; ring
variable {B} {P O : ℕ → D × ℤ × ℤ} (hPO : ∀ k ≤ B.m, B.PSpec k (P k) ∧ B.OSpec k (O k))
include hPO
lemma P_rc {k : ℕ} (hk : k ≤ B.m) {i : Fin (C.n + 1)} (hi : B.RC k i) : (P k).1 = C.S.inC i := by
  rcases (hPO k hk).1.2 with ⟨i', hi', hPi'⟩ | ⟨hnR, -, -⟩
  · have : i' = i := C.hS.1 (hi'.1.symm.trans hi.1)
    rw [hPi', this]
  · exact (hnR i hi).elim
lemma O_lc {k : ℕ} (hk : k ≤ B.m) {i : Fin (C.n + 1)} (hi : (B.V k).1 ∈ C.S.sector i) :
    (O k).1 = C.S.outC i := by
  rcases (hPO k hk).2.2 with ⟨i', hi', hOi'⟩ | ⟨hnL, -, -⟩
  · have : i' = i := C.hS.1 ((VFCurve.mem_sector_vert hi').symm.trans (VFCurve.mem_sector_vert hi))
    rw [hOi', this]
  · exact (hnL i hi).elim
lemma P_cf {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) : C.S.cut.cornerFace (P k).1 = (B.Z k).2 := by
  rcases (hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, -, hPs⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · rw [← hPs, scf_snd]
lemma P0_cf : C.S.cut.cornerFace (P 0).1 = C.S.hIn := by
  rcases (hPO 0 (Nat.zero_le _)).1.2 with ⟨i, -, hPi⟩ | ⟨-, -, hPs⟩
  · rw [hPi]; exact VFCurve.cut_cornerFace_inC C.hS i 0
  · rw [← B.start, ← hPs, scf_snd]
lemma O_cf {k : ℕ} (hk : k < B.m) : C.S.cut.cornerFace (O k).1 = (B.Z (k + 1)).2 := by
  rcases (hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, -, hOc⟩
  · have := B.lcopym k hk.le i hi
    omega
  · rw [← hOc, ccf_snd]
lemma Om_cf : C.S.cut.cornerFace (O B.m).1 = C.S.hOut := by
  rcases (hPO B.m le_rfl).2.2 with ⟨i, -, hOi⟩ | ⟨-, -, hOc⟩
  · rw [hOi]; exact VFCurve.cut_cornerFace_outC C.hS i 0
  · rw [← B.stop, ← hOc, ccf_snd]
lemma PO_ne {k : ℕ} (hk : k ≤ B.m) : (P k).1 ≠ (O k).1 := by
  obtain ⟨⟨hPv, hP'⟩, ⟨hOv, hO'⟩⟩ := hPO k hk
  rcases hP' with ⟨i, -, hPi⟩ | ⟨-, hPnc, hPs⟩
  · rcases hO' with ⟨i', -, hOi'⟩ | ⟨-, hOnc, -⟩
    · rw [hPi, hOi']; exact VFCurve.inC_ne_outC C.hS i i'
    · rw [hPi]; exact fun h => (hOnc i).1 h.symm
  · rcases hO' with ⟨i', -, hOi'⟩ | ⟨-, -, hOc⟩
    · rw [hOi']; exact (hPnc i').2
    · intro h
      have hPO : P k = O k := Prod.ext h (hPv.1.symm.trans hOv.1)
      have e : B.Z k = B.Z (k + 1) := by
        rw [← hPs, scf_eq_ccf hPnc, hPO, hOc]
      have := B.up_succ hk
      rw [← e] at this
      omega
lemma same_vertex {k : ℕ} (hk : k ≤ B.m) : C.S.cut.σ.SameCycle (P k).1 (O k).1 :=
  (hPO k hk).1.1.2.symm.trans (hPO k hk).2.1.2
public noncomputable def arc : C.S.cut.VFArc C.S.hIn C.S.hOut B.m where
  inC k := (P k).1
  outC k := (O k).1
  same_vertex k := same_vertex hPO k.is_le
  ne k := PO_ne hPO k.is_le
  start := by
    show C.S.cut.cornerFace (P ((0 : Fin (B.m + 1)) : ℕ)).1 = C.S.hIn
    rw [Fin.val_zero]; exact P0_cf hPO
  stop := by
    show C.S.cut.cornerFace (O ((Fin.last B.m) : ℕ)).1 = C.S.hOut
    rw [Fin.val_last]; exact Om_cf hPO
  same_face i := by
    show C.S.cut.cornerFace (O (i.castSucc : ℕ)).1 = C.S.cut.cornerFace (P (i.succ : ℕ)).1
    rw [Fin.coe_castSucc, Fin.val_succ, O_cf hPO i.isLt, P_cf hPO (by omega) (by omega)]
lemma arc_inC (k : Fin (B.m + 1)) : (arc hPO).inC k = (P k).1 := rfl
lemma arc_outC (k : Fin (B.m + 1)) : (arc hPO).outC k = (O k).1 := rfl
lemma arc_vertex (k : Fin (B.m + 1)) : (arc hPO).vertex k = C.S.cut.vert (B.V k).1 :=
  ((hPO k k.is_le).1.1.cut_vert).symm
lemma arc_innerFace (k : Fin B.m) : (arc hPO).innerFace k = (B.Z (k + 1)).2 := by
  show C.S.cut.cornerFace (O (k.castSucc : ℕ)).1 = _
  rw [Fin.coe_castSucc, O_cf hPO k.isLt]
lemma arc_simple : (arc hPO).IsSimple := by
  refine ⟨fun k k' h => ?_, fun i j h => ?_, fun i => ⟨?_, ?_⟩, C.hIn_ne_hOut⟩
  · rw [arc_vertex, arc_vertex] at h
    exact Fin.ext (B.vert_inj k.is_le k'.is_le h)
  · rw [arc_innerFace, arc_innerFace] at h
    have := B.face_inj (by omega) (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega) h
    exact Fin.ext (by omega)
  · rw [arc_innerFace]; exact (B.hole _ (by omega) (by have := i.isLt; omega)).1
  · rw [arc_innerFace]; exact (B.hole _ (by omega) (by have := i.isLt; omega)).2
public noncomputable def cylArc : CylArc C.S where
  m := B.m
  bL := C.S.hIn
  bR := C.S.hOut
  arc := arc hPO
  simple := arc_simple hPO
  holes := Or.inr ⟨rfl, rfl⟩
  inner k hk0 hkm i hi := by
    rw [arc_inC] at hi
    have hv : M.vert (B.V k).1 = C.S.vertex i := (hPO k k.is_le).1.1.vert.trans hi
    by_cases hs : (B.V k).1 ∈ C.S.sector i
    · have := B.lcopym k k.is_le i hs
      omega
    · have := B.rcopy0 k k.is_le i hv hs
      omega
  start i hi := by
    have hP0 : (arc hPO).inC 0 = (P 0).1 := by rw [arc_inC, Fin.val_zero]
    rw [hP0] at hi ⊢
    have hv : M.vert (B.V 0).1 = C.S.vertex i := (hPO 0 (Nat.zero_le _)).1.1.vert.trans hi
    by_cases hs : (B.V 0).1 ∈ C.S.sector i
    · have hm0 : 0 = B.m := B.lcopym 0 (Nat.zero_le _) i hs
      refine Or.inr (Or.inr ⟨hm0.symm, Or.inr ?_⟩)
      rw [arc_outC, Fin.val_last, ← hm0]
      exact O_lc hPO (Nat.zero_le _) hs
    · exact Or.inl (P_rc hPO (Nat.zero_le _) ⟨hv, hs⟩)
  stop i hi := by
    have hOm : (arc hPO).outC (Fin.last B.m) = (O B.m).1 := by rw [arc_outC, Fin.val_last]
    rw [hOm] at hi ⊢
    have hv : M.vert (B.V B.m).1 = C.S.vertex i := (hPO B.m le_rfl).2.1.vert.trans hi
    by_cases hs : (B.V B.m).1 ∈ C.S.sector i
    · exact Or.inr (Or.inl (O_lc hPO le_rfl hs))
    · have hm0 : B.m = 0 := B.rcopy0 B.m le_rfl i hv hs
      refine Or.inr (Or.inr ⟨hm0, Or.inl ?_⟩)
      rw [arc_inC, Fin.val_zero]
      have hv0 : B.RC 0 i := by rw [hm0] at hv hs; exact ⟨hv, hs⟩
      exact P_rc hPO (Nat.zero_le _) hv0
lemma cylArc_sector (k : Fin ((cylArc hPO).m + 1)) :
    (cylArc hPO).sector k = C.S.cut.sectorOf (P k).1 (O k).1 := rfl
open Classical in
theorem cylArc_apos : (cylArc hPO).APos C.A := by
  have key : ∀ k : Fin (B.m + 1),
      (∀ d ∈ C.S.cut.sectorOf (P k).1 (O k).1, M.vert d = M.vert (P k).1) ∧
      ∑ d ∈ C.S.cut.sectorOf (P k).1 (O k).1, M.flow C.A d =
        if ∃ i, B.RC k i then 0 else 1 := fun k =>
    ⟨fun d hd => VFCurve.vert_eq_of_cut_vert_eq (C.S.cut.vert_of_mem_sectorOf hd),
      B.sector_sum k.is_le (hPO k k.is_le).1 (hPO k k.is_le).2⟩
  have hRA : ∀ (k : Fin (B.m + 1)) (i : Fin (C.n + 1)), B.RC k i → ∀ d ∈ C.A,
      C.S.cut.vert d = C.S.cut.vert (P k).1 → False := by
    intro k i hi d hd hdv
    rw [P_rc hPO k.is_le hi] at hdv
    obtain ⟨hdv', hds⟩ := (VFCurve.cut_vert_eq_inC_iff C.hS i d).1 hdv
    exact hds ((tight_local C.hτ C.hA C.S C.hSA i).2.1 d hd hdv')
  refine ⟨fun k d hd hdv => ?_, fun k e he hev => ?_, fun k hk => ?_⟩
  ·
    change C.S.cut.vert d = C.S.cut.vert (P k).1 at hdv
    rw [cylArc_sector]
    obtain ⟨hK, hsum⟩ := key k
    by_cases hR : ∃ i, B.RC k i
    · obtain ⟨i, hi⟩ := hR
      exact (hRA k i hi d hd hdv).elim
    · rw [if_neg hR] at hsum
      exact (C.hA.of_flow_sum_one hK hsum).1 d hd (VFCurve.vert_eq_of_cut_vert_eq hdv)
  ·
    change C.S.cut.vert (M.α e) = C.S.cut.vert (P k).1 at hev
    rw [cylArc_sector]
    obtain ⟨hK, hsum⟩ := key k
    by_cases hR : ∃ i, B.RC k i
    · obtain ⟨i, hi⟩ := hR
      rw [if_pos ⟨i, hi⟩] at hsum
      refine of_flow_sum_zero (fun d hd hdA => ?_) hsum e he
      exact hRA k i hi d hdA (C.S.cut.vert_of_mem_sectorOf hd)
    · rw [if_neg hR] at hsum
      exact (C.hA.of_flow_sum_one hK hsum).2 e he (VFCurve.vert_eq_of_cut_vert_eq hev)
  ·
    change ∀ i, M.vert (P k).1 ≠ C.S.vertex i at hk
    obtain ⟨-, hsum⟩ := key k
    have hR : ¬ ∃ i, B.RC k i := by
      rintro ⟨i, hi⟩
      exact hk i ((hPO k k.is_le).1.1.vert.symm.trans hi.1)
    rw [if_neg hR, flow_sum_eq_card_sub] at hsum
    obtain ⟨d, hd⟩ : ((C.S.cut.sectorOf (P k).1 (O k).1).filter (· ∈ C.A)).Nonempty := by
      rw [← Finset.card_pos]; omega
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.2, C.S.cut.vert_of_mem_sectorOf hd.1⟩
end BStrip
end BlueCtx
end GNW.CMap.TorusCoords
end

-- === MOD 222: GNW.TorusFiveBlueArc ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public structure BlueArc {τ : M.TorusCoords} (A : Finset D) (ψ : τ.cover.Face → ℤ) (T : ℤ × ℤ) {n : ℕ}
    (S : M.VFCurve n) (u v : ℤ) where
  CA : CylArc S
  Z : ℕ → τ.SFace S
  V : ℕ → D × ℤ × ℤ
  c : ℤ
  v0 : ℤ
  u0 : ℤ
  apos : CA.APos A
  bL : CA.bL = S.hIn
  bR : CA.bR = S.hOut
  v_le_c : v ≤ c
  c_le_v0 : c ≤ v0
  v0_le_u0 : v0 ≤ u0
  u0_le : u0 ≤ c + CA.m + 1
  le_u : c + CA.m + 1 ≤ u
  a0_eq : (CA.a0 : ℤ) = u0 - v0
  inStrip : ∀ k ≤ CA.m + 1, τ.InStrip S (Z k)
  ψZ : ∀ k ≤ CA.m + 1, ψ (Z k).1 = c + k
  Z0 : Z 0 = τ.rGap S T (c - det (τ.cls A) T)
  Zm : Z (CA.m + 1) = τ.lGap S (c + CA.m + 1)
  atL : ∀ k ≤ CA.m, τ.AtV S (Z k) (V k)
  atR : ∀ k ≤ CA.m, τ.AtV S (Z (k + 1)) (V k)
  inC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.inC k, (V k).2)
  outC_sv : ∀ k : Fin (CA.m + 1), SameSV S (V k) (CA.arc.outC k, (V k).2)
  inC_scf : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → τ.scf S (CA.arc.inC k, (V k).2) = Z k
  outC_ccf : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m →
    τ.ccf S (CA.arc.outC k, (V k).2) = Z ((k : ℕ) + 1)
  start : (v0 = c + 1 ∧ (CA.arc.inC 0, (V 0).2) = (S.inC (sIdx n (v0 - det (τ.cls A) T)),
      τ.sPos S (v0 - det (τ.cls A) T) + T)) ∨
    (v0 = c ∧ τ.scf S (CA.arc.inC 0, (V 0).2) = Z 0)
  stop : (u0 = c + CA.m ∧ (CA.arc.outC (Fin.last CA.m), (V CA.m).2) =
      (S.outC (sIdx n (u0 + 1)), τ.sPos S (u0 + 1))) ∨
    (u0 = c + CA.m + 1 ∧ τ.ccf S (CA.arc.outC (Fin.last CA.m), (V CA.m).2) = Z (CA.m + 1))
  pL : M.cornerFace (CA.arc.inC 0) = S.face (sIdx n (c - det (τ.cls A) T))
  pR : M.cornerFace (CA.arc.outC (Fin.last CA.m)) = S.face (sIdx n (c + CA.m + 1))
  inC_nc : ∀ k : Fin (CA.m + 1), 0 < (k : ℕ) → ∀ i, CA.arc.inC k ≠ S.inC i ∧ CA.arc.inC k ≠ S.outC i
  outC_nc : ∀ k : Fin (CA.m + 1), (k : ℕ) < CA.m → ∀ i,
    CA.arc.outC k ≠ S.inC i ∧ CA.arc.outC k ≠ S.outC i
  start_nc : v0 = c → ∀ i, CA.arc.inC 0 ≠ S.inC i ∧ CA.arc.inC 0 ≠ S.outC i
  stop_nc : u0 = c + CA.m + 1 → ∀ i,
    CA.arc.outC (Fin.last CA.m) ≠ S.inC i ∧ CA.arc.outC (Fin.last CA.m) ≠ S.outC i
namespace BlueCtx
variable {τ : M.TorusCoords} (C : BlueCtx τ)
lemma rGap_eq_ccf (k : ℤ) : τ.rGap C.S C.T k =
    τ.ccf C.S (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift C.T (M.σ (C.S.inC (sIdx C.n (k + 1))), τ.sPos C.S (k + 1))) =
      τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (k + 1)), τ.sPos C.S (k + 1) + C.T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd C.hS]
    exact (VFCurve.cut_cornerFace_inC C.hS 0 _).trans (C.S.cut.cornerFace_eq _)
lemma lGap_eq_ccf (k : ℤ) : τ.lGap C.S k = τ.ccf C.S (C.S.outC (sIdx C.n k), τ.sPos C.S k) := rfl
lemma ccf_inC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.inC i, z) = τ.ccf C.S (C.S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.inC i, z)) = τ.cover.face (τ.cover.α (C.S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := C.hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩
lemma ccf_outC_inj {i i' : Fin (C.n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf C.S (C.S.outC i, z) = τ.ccf C.S (C.S.outC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (C.S.outC i, z)) =
      τ.cover.face (τ.cover.α (C.S.outC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hii : i = i' := C.hS.2 hf
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩
namespace BStrip
variable {C} (B : C.BStrip)
lemma Z0_eq : B.Z 0 = τ.rGap C.S C.T (B.c - det (τ.cls C.A) C.T) := by
  obtain ⟨j, hj⟩ := C.rGap_of_hIn (B.inStrip 0 (by omega)) B.start
  have h := B.up 0 (by omega)
  rw [hj, C.ψ_rGap] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith
lemma Zm_eq : B.Z (B.m + 1) = τ.lGap C.S (B.c + B.m + 1) := by
  obtain ⟨j, hj⟩ := C.lGap_of_hOut (B.inStrip (B.m + 1) le_rfl) B.stop
  have h := B.up (B.m + 1) le_rfl
  rw [hj, C.hψL] at h
  rw [hj]
  congr 1
  push_cast at h
  linarith
public noncomputable def P (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_P hk) else B.V 0
public noncomputable def O (k : ℕ) : D × ℤ × ℤ :=
  if hk : k ≤ B.m then Classical.choose (B.exists_O hk) else B.V 0
lemma hPO : ∀ k ≤ B.m, B.PSpec k (B.P k) ∧ B.OSpec k (B.O k) := by
  intro k hk
  refine ⟨?_, ?_⟩
  · unfold P; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_P hk)
  · unfold O; rw [dif_pos hk]; exact Classical.choose_spec (B.exists_O hk)
public noncomputable def toCylArc : CylArc C.S := cylArc B.hPO
lemma P_eq {k : ℕ} (hk : k ≤ B.m) : B.P k = ((B.P k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).1.1.1.symm
lemma O_eq {k : ℕ} (hk : k ≤ B.m) : B.O k = ((B.O k).1, (B.V k).2) :=
  Prod.ext rfl (B.hPO k hk).2.1.1.symm
lemma P_scf {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) : τ.scf C.S ((B.P k).1, (B.V k).2) = B.Z k := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, -, hPs⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · rw [← B.P_eq hk]; exact hPs
lemma O_ccf {k : ℕ} (hk : k < B.m) :
    τ.ccf C.S ((B.O k).1, (B.V k).2) = B.Z (k + 1) := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, -, hOc⟩
  · have := B.lcopym k hk.le i hi
    omega
  · rw [← B.O_eq hk.le]; exact hOc
open Classical in
public noncomputable def v0 : ℤ := B.c + if ∃ i, B.RC 0 i then 1 else 0
open Classical in
public noncomputable def u0 : ℤ := B.c + B.m + 1 - if ∃ i, (B.V B.m).1 ∈ C.S.sector i then 1 else 0
lemma one_le_m (h0 : ∃ i, B.RC 0 i) (hm : ∃ i, (B.V B.m).1 ∈ C.S.sector i) : 1 ≤ B.m := by
  by_contra h
  have hm0 : B.m = 0 := by omega
  obtain ⟨i, hi⟩ := h0
  obtain ⟨i', hi'⟩ := hm
  rw [hm0] at hi'
  exact B.not_rc_of_mem hi hi'
lemma c_le_v0 : B.c ≤ B.v0 := by
  unfold v0; split_ifs <;> omega
lemma v0_le_u0 : B.v0 ≤ B.u0 := by
  unfold v0 u0
  split_ifs with h0 hm hm
  · have := B.one_le_m ‹_› ‹_›
    omega
  all_goals omega
lemma u0_le : B.u0 ≤ B.c + B.m + 1 := by
  unfold u0; split_ifs <;> omega
lemma start_eq :
    (B.v0 = B.c + 1 ∧ ((B.P 0).1, (B.V 0).2) = (C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)),
      τ.sPos C.S (B.v0 - det (τ.cls C.A) C.T) + C.T)) ∨
    (B.v0 = B.c ∧ τ.scf C.S ((B.P 0).1, (B.V 0).2) = B.Z 0) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, hPi⟩ | ⟨hnR, -, hPs⟩
  · left
    have hv0 : B.v0 = B.c + 1 := by
      unfold v0; rw [if_pos ⟨i, hi⟩]
    refine ⟨hv0, ?_⟩
    have hsv := C.sameSV_inC hi.1 hi.2
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.inC i, (B.V 0).2)) (B.V 0) := (atV_ccf _).congr hsv.symm
    have hψ := (C.rcopy_vals hi.1 hi.2 (B.atL 0 (Nat.zero_le _)) (B.atR 0 (Nat.zero_le _))
      (B.up_succ (Nat.zero_le _))).2
    obtain ⟨j, hj⟩ := C.rGap_of_hIn (AtV.inStrip C.hS (B.inStripD (Nat.zero_le _)) hat)
      (C.ccf_inC_snd _ i)
    have hj' : j = B.c - det (τ.cls C.A) C.T := by
      rw [hj, C.ψ_rGap, B.up 0 (by omega)] at hψ
      push_cast at hψ
      linarith
    rw [C.rGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_inC_inj hj
    rw [hPi, h1, h2, hj', hv0, show B.c + 1 - det (τ.cls C.A) C.T =
      B.c - det (τ.cls C.A) C.T + 1 by ring]
  · right
    have hv0 : B.v0 = B.c := by
      unfold v0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnR i hi)]; ring
    refine ⟨hv0, ?_⟩
    rw [← B.P_eq (Nat.zero_le _)]; exact hPs
lemma stop_eq :
    (B.u0 = B.c + B.m ∧ ((B.O B.m).1, (B.V B.m).2) =
      (C.S.outC (sIdx C.n (B.u0 + 1)), τ.sPos C.S (B.u0 + 1))) ∨
    (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O B.m).1, (B.V B.m).2) = B.Z (B.m + 1)) := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, hOi⟩ | ⟨hnL, -, hOc⟩
  · left
    have hu0 : B.u0 = B.c + B.m := by
      unfold u0; rw [if_pos ⟨i, hi⟩]; ring
    refine ⟨hu0, ?_⟩
    have hsv := C.sameSV_outC hi
    have hat : τ.AtV C.S (τ.ccf C.S (C.S.outC i, (B.V B.m).2)) (B.V B.m) :=
      (atV_ccf _).congr hsv.symm
    have hψ := (C.lcopy_vals hi (B.atL B.m le_rfl) (B.atR B.m le_rfl) (B.up_succ le_rfl)).2
    obtain ⟨j, hj⟩ := C.lGap_of_hOut (AtV.inStrip C.hS (B.inStripD le_rfl) hat)
      (C.ccf_outC_snd _ i)
    have hj' : j = B.c + B.m + 1 := by
      rw [hj, C.hψL, B.up (B.m + 1) le_rfl] at hψ
      push_cast at hψ
      linarith
    rw [C.lGap_eq_ccf] at hj
    obtain ⟨h1, h2⟩ := C.ccf_outC_inj hj
    rw [hOi, h1, h2, hj', hu0]
  · right
    have hu0 : B.u0 = B.c + B.m + 1 := by
      unfold u0; rw [if_neg (by rintro ⟨i, hi⟩; exact hnL i hi)]; ring
    refine ⟨hu0, ?_⟩
    rw [← B.O_eq le_rfl]; exact hOc
lemma a0_eq : (B.toCylArc.a0 : ℤ) = B.u0 - B.v0 := by
  classical
  set F := Finset.univ.filter fun k : Fin (B.m + 1) => ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hF
  set G := Finset.univ.filter fun k : Fin (B.m + 1) => ¬ ∀ i, M.vert (B.P k).1 ≠ C.S.vertex i
    with hG
  have hsum : F.card + G.card = B.m + 1 := by
    rw [hF, hG, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have ha0 : B.toCylArc.a0 = F.card := rfl
  have h0G : (∃ i, B.RC 0 i) → (0 : Fin (B.m + 1)) ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, not_forall,
      not_not]
    exact ⟨i, (B.hPO 0 (Nat.zero_le _)).1.1.vert.symm.trans hi.1⟩
  have hmG : (∃ i, (B.V B.m).1 ∈ C.S.sector i) → Fin.last B.m ∈ G := by
    rintro ⟨i, hi⟩
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, not_forall,
      not_not]
    exact ⟨i, (B.hPO B.m le_rfl).1.1.vert.symm.trans (VFCurve.mem_sector_vert hi)⟩
  have hGsub : ∀ k ∈ G, ((k : ℕ) = 0 ∧ ∃ i, B.RC 0 i) ∨
      ((k : ℕ) = B.m ∧ ∃ i, (B.V B.m).1 ∈ C.S.sector i) := by
    intro k hk
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hk
    obtain ⟨i, hi⟩ := hk
    have hv : M.vert (B.V k).1 = C.S.vertex i := (B.hPO k k.is_le).1.1.vert.trans hi
    by_cases hs : (B.V k).1 ∈ C.S.sector i
    · have hkm := B.lcopym k k.is_le i hs
      refine Or.inr ⟨hkm, i, ?_⟩
      rw [← hkm]; exact hs
    · have hk0 := B.rcopy0 k k.is_le i hv hs
      refine Or.inl ⟨hk0, i, ?_⟩
      rw [← hk0]; exact ⟨hv, hs⟩
  have hne : B.m ≠ 0 → (0 : Fin (B.m + 1)) ≠ Fin.last B.m := by
    intro hm0 h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  rw [ha0]
  unfold v0 u0
  split_ifs with hm h0 h0
  · have h1 := B.one_le_m h0 hm
    have hsub : ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) ⊆ G := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0G h0
      · exact hmG hm
    have hsub' : G ⊆ ({0, Fin.last B.m} : Finset (Fin (B.m + 1))) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨hxm, -⟩
      · exact Or.inl (Fin.ext (by rw [hx0, Fin.val_zero]))
      · exact Or.inr (Fin.ext (by rw [hxm, Fin.val_last]))
    have h2 : G.card = 2 := by
      rw [Finset.Subset.antisymm hsub' hsub, Finset.card_pair (hne (by omega))]
    omega
  · have hsub' : G ⊆ {Fin.last B.m} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨hxm, -⟩
      · exact absurd h0' h0
      · exact Fin.ext (by rw [hxm, Fin.val_last])
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨_, hmG hm⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hsub' : G ⊆ {0} := by
      intro x hx
      rw [Finset.mem_singleton]
      rcases hGsub x hx with ⟨hx0, -⟩ | ⟨-, hm'⟩
      · exact Fin.ext (by rw [hx0, Fin.val_zero])
      · exact absurd hm' hm
    have h1 : 1 ≤ G.card := Finset.card_pos.2 ⟨0, h0G h0⟩
    have h2 := Finset.card_le_card hsub'
    rw [Finset.card_singleton] at h2
    omega
  · have hG0 : G = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases hGsub x hx with ⟨-, h0'⟩ | ⟨-, hm'⟩
      · exact h0 h0'
      · exact hm hm'
    rw [hG0, Finset.card_empty] at hsum
    omega
lemma a0_le : (B.toCylArc.a0 : ℤ) ≤ B.u0 - B.v0 := B.a0_eq.le
lemma pL_eq : M.cornerFace (B.P 0).1 = C.S.face (sIdx C.n (B.c - det (τ.cls C.A) C.T)) := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, hPs⟩
  · rcases B.start_eq with ⟨hv0, he⟩ | ⟨hv0, -⟩
    · have h1 : (B.P 0).1 = C.S.inC (sIdx C.n (B.v0 - det (τ.cls C.A) C.T)) :=
        congrArg Prod.fst he
      rw [h1, M.cornerFace_eq, VFCurve.face_α_inC, hv0,
        show B.c + 1 - det (τ.cls C.A) C.T = B.c - det (τ.cls C.A) C.T + 1 by ring, sIdx_succ,
        add_sub_cancel_right]
    · unfold v0 at hv0
      rw [if_pos ⟨i, hi⟩] at hv0
      omega
  · have h : τ.cover.face (M.σ (B.P 0).1, (B.P 0).2) =
        τ.cover.face (τ.cover.α (C.S.inC (sIdx C.n (B.c - det (τ.cls C.A) C.T + 1)),
          τ.sPos C.S (B.c - det (τ.cls C.A) C.T + 1) + C.T)) := by
      have := congrArg Prod.fst (hPs.trans (B.Z0_eq.trans (C.rGap_eq_ccf _)))
      rw [scf_fst, VFCurve.cut_σ_of_ne hPnc] at this
      exact this
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_inC, sIdx_succ, add_sub_cancel_right] at hf
    exact hf
lemma pR_eq : M.cornerFace (B.O B.m).1 = C.S.face (sIdx C.n (B.c + B.m + 1)) := by
  rcases B.stop_eq with ⟨hu0, he⟩ | ⟨-, he⟩
  · have h1 : (B.O B.m).1 = C.S.outC (sIdx C.n (B.u0 + 1)) := congrArg Prod.fst he
    rw [h1, hu0]
    rfl
  · have h : τ.cover.face (τ.cover.α ((B.O B.m).1, (B.V B.m).2)) =
        τ.cover.face (τ.cover.α (C.S.outC (sIdx C.n (B.c + B.m + 1)),
          τ.sPos C.S (B.c + B.m + 1))) :=
      congrArg Prod.fst (he.trans (B.Zm_eq.trans (C.lGap_eq_ccf _)))
    have hf := strip_cover_face_proj h
    simp only [cover_α_apply] at hf
    rw [VFCurve.face_α_outC] at hf
    rw [M.cornerFace_eq]
    exact hf
lemma P_nc {k : ℕ} (hk : k ≤ B.m) (hk1 : 1 ≤ k) :
    ∀ i, (B.P k).1 ≠ C.S.inC i ∧ (B.P k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · have := B.rcopy0 k hk i hi.1 hi.2
    omega
  · exact hPnc
lemma P0_nc (hv : B.v0 = B.c) : ∀ i, (B.P 0).1 ≠ C.S.inC i ∧ (B.P 0).1 ≠ C.S.outC i := by
  rcases (B.hPO 0 (Nat.zero_le _)).1.2 with ⟨i, hi, -⟩ | ⟨-, hPnc, -⟩
  · unfold v0 at hv
    rw [if_pos ⟨i, hi⟩] at hv
    omega
  · exact hPnc
lemma O_nc {k : ℕ} (hk : k < B.m) : ∀ i, (B.O k).1 ≠ C.S.inC i ∧ (B.O k).1 ≠ C.S.outC i := by
  rcases (B.hPO k hk.le).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · have := B.lcopym k hk.le i hi
    omega
  · exact hOnc
lemma Om_nc (hu : B.u0 = B.c + B.m + 1) :
    ∀ i, (B.O B.m).1 ≠ C.S.inC i ∧ (B.O B.m).1 ≠ C.S.outC i := by
  rcases (B.hPO B.m le_rfl).2.2 with ⟨i, hi, -⟩ | ⟨-, hOnc, -⟩
  · unfold u0 at hu
    rw [if_pos ⟨i, hi⟩] at hu
    omega
  · exact hOnc
public noncomputable def toBlueArc {u v : ℤ} (hv : v ≤ B.c) (hu : B.c + B.m + 1 ≤ u) :
    BlueArc C.A C.ψ C.T C.S u v where
  CA := B.toCylArc
  Z := B.Z
  V := B.V
  c := B.c
  v0 := B.v0
  u0 := B.u0
  apos := cylArc_apos B.hPO
  bL := rfl
  bR := rfl
  v_le_c := hv
  c_le_v0 := B.c_le_v0
  v0_le_u0 := B.v0_le_u0
  u0_le := B.u0_le
  le_u := hu
  a0_eq := B.a0_eq
  inStrip := B.inStrip
  ψZ := B.up
  Z0 := B.Z0_eq
  Zm := B.Zm_eq
  atL := B.atL
  atR := B.atR
  inC_sv k := (B.P_eq k.is_le).symm ▸ (B.hPO k k.is_le).1.1
  outC_sv k := (B.O_eq k.is_le).symm ▸ (B.hPO k k.is_le).2.1
  inC_scf k hk := B.P_scf k.is_le hk
  outC_ccf k hk := B.O_ccf hk
  start := by
    show (B.v0 = B.c + 1 ∧ ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1, (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) =
      _) ∨ (B.v0 = B.c ∧ τ.scf C.S ((B.P ((0 : Fin (B.m + 1)) : ℕ)).1,
        (B.V ((0 : Fin (B.m + 1)) : ℕ)).2) = B.Z ((0 : Fin (B.m + 1)) : ℕ))
    rw [Fin.val_zero]
    exact B.start_eq
  stop := by
    show (B.u0 = B.c + B.m ∧ ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) = _) ∨
      (B.u0 = B.c + B.m + 1 ∧ τ.ccf C.S ((B.O ((Fin.last B.m) : ℕ)).1, (B.V B.m).2) =
        B.Z (B.m + 1))
    rw [Fin.val_last]
    exact B.stop_eq
  pL := by
    show M.cornerFace (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 = _
    rw [Fin.val_zero]
    exact B.pL_eq
  pR := by
    show M.cornerFace (B.O ((Fin.last B.m) : ℕ)).1 = _
    rw [Fin.val_last]
    exact B.pR_eq
  inC_nc k hk := B.P_nc k.is_le hk
  outC_nc k hk := B.O_nc hk
  start_nc h := by
    show ∀ i, (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.inC i ∧
      (B.P ((0 : Fin (B.m + 1)) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_zero]
    exact B.P0_nc h
  stop_nc h := by
    show ∀ i, (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.inC i ∧
      (B.O ((Fin.last B.m) : ℕ)).1 ≠ C.S.outC i
    rw [Fin.val_last]
    exact B.Om_nc h
end BStrip
theorem nonempty_blueArc {u v : ℤ} (huv : v < u) (hlen : u - v ≤ C.n)
    (p : (τ.stripGraph C.S).Walk (τ.lGap C.S u) (τ.rGap C.S C.T (v - det (τ.cls C.A) C.T)))
    (hp : (p.length : ℤ) ≤ u - v) : Nonempty (BlueArc C.A C.ψ C.T C.S u v) := by
  obtain ⟨B, hv, hu⟩ := C.exists_bStrip hlen (C.cand_of_walk huv p hp)
  exact ⟨B.toBlueArc hv hu⟩
end BlueCtx
lemma inStrip_rGap_all {τ : M.TorusCoords} {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    {T : ℤ × ℤ} {k0 : ℤ} (h0 : τ.InStrip S (τ.rGap S T k0)) (k : ℤ) :
    τ.InStrip S (τ.rGap S T k) := by
  have key : ∀ d : ℤ, τ.InStrip S (τ.rGap S T (k0 + d)) := by
    intro d
    induction d using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      rw [← add_assoc]
      exact SimpleGraph.Reachable.trans ih (rGap_reach_succ hS T _)
    | pred i ih =>
      have h := rGap_reach_succ (τ := τ) hS T (k0 + (-(i : ℤ) - 1))
      rw [show k0 + (-(i : ℤ) - 1) + 1 = k0 + -(i : ℤ) by ring] at h
      exact SimpleGraph.Reachable.trans ih h.symm
  simpa using key (k - k0)
theorem exists_blueArc {τ : M.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.Balanced B)
    (hAB : det (τ.cls A) (τ.cls B) ≠ 0)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {T : ℤ × ℤ} (hT : det T (τ.curveCls S) = 1)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight A ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n + 1)
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc A ψ T S u v) := by
  have hR : ∀ k, τ.InStrip S (τ.rGap S T k) :=
    inStrip_rGap_all hS (SimpleGraph.Reachable.trans (inStrip_lGap hS u) p.reachable)
  let C : BlueCtx τ := ⟨hτ, hZ, n, S, hS, A, hA, hSA, B, hB, hAB, T, hT, hR, ψ, hψ, hψL⟩
  exact C.nonempty_blueArc huv (show u - v ≤ (n : ℤ) by omega) p hp
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma det_A_B_ne : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd, sub_sub_cancel]
  rw [hB, det_sub_right, det_self, ← F.hSA]
  push_cast
  omega
theorem exists_blueArc {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0) (hS0 : S0.IsSimple)
    (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.IsHeight F.A ψ) (hψL : ∀ k, ψ (τ.lGap S0 k).1 = k)
    {u v : ℤ} (huv : v < u) (hlen : u - v < n0 + 1)
    (p : (τ.stripGraph S0).Walk (τ.lGap S0 u) (τ.rGap S0 F.T (v - det (τ.cls F.A) F.T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    Nonempty (BlueArc F.A ψ F.T S0 u v) :=
  TorusCoords.exists_blueArc F.hτ F.hZ F.hA F.hB.balanced F.det_A_B_ne S0 hS0
    (by rw [hS0Γ]; exact hS0N) (by rw [hS0Γ]; exact F.hTΓ) hψ hψL huv hlen p hp
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 223: GNW.TorusFiveBlueArcAlign ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma bal_mod {N e i : ℕ} (he : e ≤ N) (hi : i < N) :
    (e + (i + N - e) % N) % N = i ∧ (e + (i + N - e) % N + 1) % N = (i + 1) % N := by
  constructor
  · rw [Nat.add_mod_mod, show e + (i + N - e) = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [show e + (i + N - e) % N + 1 = (e + 1) + (i + N - e) % N by ring, Nat.add_mod_mod,
      show e + 1 + (i + N - e) = (i + 1) + N by omega, Nat.add_mod_right]
lemma bal_natCast_ne_zero {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) : (t : Fin (n + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
  omega
variable {n : ℕ} {S : M.VFCurve n}
lemma bal_sface_snd {x : D} {z z' : ℤ × ℤ} (h : τ.sface S (x, z) = τ.sface S (x, z')) : z = z' :=
  congrArg Prod.snd (sr_eq_of_cover_face_eq (congrArg Prod.fst h) rfl)
lemma bal_lGap_eq (hS : S.IsSimple) (k : ℤ) :
    τ.lGap S k = τ.sface S (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  refine Prod.ext (lGap_fst_eq k) ?_
  rw [lGap_snd hS]
  show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
  rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
  exact VFCurve.cut_cornerFace_outC hS _ _
lemma bal_rGap_eq_ccf (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : τ.rGap S T k =
    τ.ccf S (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T) := by
  refine Prod.ext ?_ ?_
  · rw [rGap_fst, lGap_fst_eq]
    show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
      τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  · rw [rGap_snd hS]
    exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)
lemma bal_ccf_inC_inj (hS : S.IsSimple) {i i' : Fin (n + 1)} {z z' : ℤ × ℤ}
    (h : τ.ccf S (S.inC i, z) = τ.ccf S (S.inC i', z')) : i = i' ∧ z = z' := by
  have h1 : τ.cover.face (τ.cover.α (S.inC i, z)) = τ.cover.face (τ.cover.α (S.inC i', z')) :=
    congrArg Prod.fst h
  have hf := strip_cover_face_proj h1
  simp only [cover_α_apply] at hf
  rw [VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hii : i = i' := by
    have := hS.2 hf
    simpa using this
  subst hii
  have h2 := congrArg τ.cover.α (sr_eq_of_cover_face_eq h1 rfl)
  rw [τ.cover.α_α, τ.cover.α_α] at h2
  exact ⟨rfl, congrArg Prod.snd h2⟩
lemma bal_lGap_inv (hS : S.IsSimple) {x : Fin (n + 1)} {z : ℤ × ℤ} {k : ℤ}
    (h : τ.lGap S k = τ.sface S (M.σ (S.inC x), z)) :
    x = sIdx n (k + 1) ∧ z = τ.sPos S (k + 1) := by
  rw [bal_lGap_eq hS] at h
  have h1 : τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) =
      τ.cover.face (M.σ (S.inC x), z) := congrArg Prod.fst h
  have hf : M.cornerFace (S.inC (sIdx n (k + 1))) = M.cornerFace (S.inC x) :=
    strip_cover_face_proj h1
  rw [M.cornerFace_eq, M.cornerFace_eq, VFCurve.face_α_inC, VFCurve.face_α_inC] at hf
  have hx : sIdx n (k + 1) = x := by
    have := hS.2 hf
    simpa using this
  subst hx
  exact ⟨rfl, (bal_sface_snd h).symm⟩
namespace BlueArc
variable {A : Finset D} {ψ : τ.cover.Face → ℤ} {T : ℤ × ℤ} {u v : ℤ} (BA : BlueArc A ψ T S u v)
lemma oL_eq (hS : S.IsSimple) : BA.CA.oL = false :=
  BA.CA.oL_eq_of_bL hS (o := false) BA.bL
lemma eS_eq : (BA.CA.eS : ℤ) = BA.v0 - BA.c := by
  rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
  · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) := congrArg Prod.fst he
    rw [BA.CA.eS_eq_one_of ⟨_, Or.inl h1⟩, hv]
    push_cast; ring
  · have h0 : BA.CA.eS = 0 := by
      unfold CylArc.eS
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.start_nc hv i).1 hi
      · exact (BA.start_nc hv i).2 hi
    rw [h0, hv]; simp
lemma eE_eq : (BA.CA.eE : ℤ) = BA.c + BA.CA.m + 1 - BA.u0 := by
  rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
  · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
      congrArg Prod.fst he
    rw [BA.CA.eE_eq_one_of ⟨_, Or.inr h1⟩, hu]
    push_cast; ring
  · have h0 : BA.CA.eE = 0 := by
      unfold CylArc.eE
      rw [if_neg]
      rintro ⟨i, hi | hi⟩
      · exact (BA.stop_nc hu i).1 hi
      · exact (BA.stop_nc hu i).2 hi
    rw [h0, hu]; ring
lemma pR_eq' (hS : S.IsSimple) : BA.CA.pR = sIdx n (BA.c + BA.CA.m + 1) :=
  (hS.2 ((BA.CA.cornerFace_outC_last hS).symm.trans BA.pR))
lemma pL_eq' (hS : S.IsSimple) : BA.CA.pL = sIdx n (BA.c - det (τ.cls A) T) :=
  (hS.2 ((BA.CA.cornerFace_inC_zero hS).symm.trans BA.pL))
lemma outC_ne_arc (hS : S.IsSimple) {x : Fin (n + 1)}
    (hx : BA.u0 = BA.c + BA.CA.m → x ≠ sIdx n (BA.c + BA.CA.m + 1)) :
    ∀ k, S.outC x ≠ BA.CA.arc.inC k ∧ S.outC x ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨-, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h1.symm.trans h.symm)
      · exact (BA.start_nc hv x).2 h.symm
    · exact (BA.inC_nc k hk x).2 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk x).2 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨hu, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        apply hx hu
        have := VFCurve.outC_injective hS (h.trans h1)
        rw [this, hu]
      · exact (BA.stop_nc hu x).2 h.symm
lemma inC_ne_arc (hS : S.IsSimple) {y : Fin (n + 1)}
    (hy : BA.v0 = BA.c + 1 → y ≠ sIdx n (BA.v0 - det (τ.cls A) T)) :
    ∀ k, S.inC y ≠ BA.CA.arc.inC k ∧ S.inC y ≠ BA.CA.arc.outC k := by
  intro k
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      rcases BA.start with ⟨hv, he⟩ | ⟨hv, -⟩
      · have h1 : BA.CA.arc.inC 0 = S.inC (sIdx n (BA.v0 - det (τ.cls A) T)) :=
          congrArg Prod.fst he
        exact hy hv (VFCurve.inC_injective hS (h.trans h1))
      · exact (BA.start_nc hv y).1 h.symm
    · exact (BA.inC_nc k hk y).1 h.symm
  · intro h
    rcases Nat.lt_or_ge (k : ℕ) BA.CA.m with hk | hk
    · exact (BA.outC_nc k hk y).1 h.symm
    · have hk' : k = Fin.last BA.CA.m := Fin.ext (by have := k.isLt; simp; omega)
      subst hk'
      rcases BA.stop with ⟨-, he⟩ | ⟨hu, -⟩
      · have h1 : BA.CA.arc.outC (Fin.last BA.CA.m) = S.outC (sIdx n (BA.u0 + 1)) :=
          congrArg Prod.fst he
        exact VFCurve.inC_ne_outC hS _ _ (h.trans h1)
      · exact (BA.stop_nc hu y).1 h.symm
lemma eS_le_N : BA.CA.eS ≤ BA.CA.N := by
  have := BA.CA.eS_le; have := BA.CA.two_le_N; omega
lemma pt_σ (L : BA.CA.DPos τ) (x : D) :
    L.pt (BA.CA.disc.σ x) = (BA.CA.disc.σ x, (L.pt x).2) :=
  Prod.ext rfl (L.pt_of_vert (BA.CA.disc.vert_σ x))
variable (CD : CylDisc BA.CA)
include CD
public noncomputable def tix (s : ℕ) : Fin (CD.m' + 1) :=
  ⟨(s + BA.CA.N - BA.CA.eS) % BA.CA.N, by
    rw [CD.hN]; exact Nat.mod_lt _ (by have := BA.CA.two_le_N; omega)⟩
lemma tix_val (s : ℕ) : (BA.tix CD s : ℕ) = (s + BA.CA.N - BA.CA.eS) % BA.CA.N := rfl
lemma c_tix (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) : CD.c (-BA.tix CD s) = BA.CA.w s := by
  rw [CD.c_eq]
  show BA.CA.w ((BA.CA.r0 + (BA.tix CD s : ℕ)) % BA.CA.N) = _
  rw [BA.tix_val, BA.CA.r0_false (BA.oL_eq hS), (bal_mod (BA.eS_le_N) hs).1]
lemma c_tix_succ (hS : S.IsSimple) {s : ℕ} (hs : s < BA.CA.N) :
    CD.c (-(BA.tix CD s + 1)) = BA.CA.w ((s + 1) % BA.CA.N) := by
  rw [CD.c_eq]
  have hv : ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ) =
      ((s + BA.CA.N - BA.CA.eS) % BA.CA.N + 1) % BA.CA.N := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, BA.tix_val, CD.hN]
  show BA.CA.w ((BA.CA.r0 + ((BA.tix CD s + 1 : Fin (CD.m' + 1)) : ℕ)) % BA.CA.N) = _
  rw [hv, BA.CA.r0_false (BA.oL_eq hS), Nat.add_mod_mod, ← add_assoc,
    (bal_mod (BA.eS_le_N) hs).2]
lemma gap_rel (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) =
      τ.sface S (L.pt (BA.CA.disc.σ (BA.CA.w ((s + 1) % BA.CA.N)))) := by
  have h := CD.faceLift_gap' L hS hMs hZ (BA.tix CD s)
  have h2 := CD.faceLift_gap L hS hMs hZ (BA.tix CD s)
  rw [h, ← neg_add', BA.c_tix CD hS hs, BA.c_tix_succ CD hS hs] at h2
  exact h2
lemma gap_lift (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    {s : ℕ} (hs : s < BA.CA.N) :
    CD.faceLift L hS ((CD.K hMs hZ).gap (BA.tix CD s)) =
      τ.sface S (τ.cover.α (L.pt (BA.CA.w s))) := by
  rw [CD.faceLift_gap' L hS hMs hZ, BA.c_tix CD hS hs]
lemma arc_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2)) :
    ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2) := by
  have hN := BA.CA.arith
  intro k
  induction k using Fin.induction with
  | zero => simpa using h0
  | succ i ih =>
    have hi := i.isLt
    have hs : (i : ℕ) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [Nat.mod_eq_of_lt (by omega), BA.CA.w_outC_fin (k := i.castSucc) (by simp),
      BA.CA.w_outC_fin (k := i.succ) (by simp), ih, BA.pt_σ,
      VFArc.cut_σ_outC BA.CA.simple] at hrel
    have e1 : τ.sface S (τ.cover.α (BA.CA.arc.outC i.castSucc, (BA.V (i.castSucc : ℕ)).2)) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.outC_ccf i.castSucc (by rw [Fin.coe_castSucc]; exact hi)
      rw [Fin.coe_castSucc] at this
      exact this
    have e2 : τ.sface S (S.cut.σ (BA.CA.arc.inC i.succ), (BA.V (i.succ : ℕ)).2) =
        BA.Z ((i : ℕ) + 1) := by
      have := BA.inC_scf i.succ (by simp)
      rw [Fin.val_succ] at this
      rw [Fin.val_succ]
      exact this
    have hz := bal_sface_snd ((e2.trans e1.symm).trans hrel)
    exact Prod.ext rfl hz.symm
lemma p_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ d : ℕ, d ≤ BA.CA.lenR → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.m + d)))) =
      τ.lGap S (BA.c + BA.CA.m + d + 1) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.add_zero, BA.CA.w_outC_fin (k := Fin.last BA.CA.m) (by simp), hL, Fin.val_last]
    rcases BA.stop with ⟨hu, he⟩ | ⟨-, he⟩
    · rw [he]
      show τ.lGap S (BA.u0 + 1) = _
      rw [hu]; push_cast; ring_nf
    · rw [show τ.sface S (τ.cover.α (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2)) =
        τ.ccf S (BA.CA.arc.outC (Fin.last BA.CA.m), (BA.V BA.CA.m).2) from rfl, he, BA.Zm]
      push_cast; ring_nf
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hs : BA.CA.m + d < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [ih', Nat.mod_eq_of_lt (by omega)] at hrel
    set t := BA.CA.m + BA.CA.lenR - (BA.CA.m + d + 1) + BA.CA.eE with ht
    have hw : BA.CA.w (BA.CA.m + d + 1) = S.outC (BA.CA.pR - (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeR (by omega) (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.outC_ne_arc hS (x := BA.CA.pR - (t : Fin (n + 1))) (by
      intro hu hx
      have heE : BA.CA.eE = 1 := by have := BA.eE_eq; rw [hu] at this; omega
      rw [BA.pR_eq' hS] at hx
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 := sub_eq_self.1 hx
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        M.σ (S.inC (BA.CA.pR - (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) =
        S.cut.σ (S.outC (BA.CA.pR - (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_outC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    obtain ⟨hx, hz⟩ := bal_lGap_inv hS hrel
    rw [show BA.CA.m + (d + 1) = BA.CA.m + d + 1 by omega, hw]
    show τ.sface S (τ.cover.α (S.outC (BA.CA.pR - (t : Fin (n + 1))),
      (L.pt (S.outC (BA.CA.pR - (t : Fin (n + 1))))).2)) = _
    rw [hz, hx, show BA.c + ↑BA.CA.m + ↑(d + 1) + 1 = BA.c + ↑BA.CA.m + ↑d + 1 + 1 by
      push_cast; ring]
    rfl
lemma q_chain (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (L : BA.CA.DPos τ)
    (hL : ∀ k : Fin (BA.CA.m + 1), L.pt (BA.CA.arc.outC k) = (BA.CA.arc.outC k, (BA.V k).2)) :
    ∀ j : ℕ, j ≤ n → τ.sface S (τ.cover.α (L.pt (BA.CA.w (BA.CA.N - 1 - j)))) =
      τ.rGap S T (BA.v0 + j - det (τ.cls A) T) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hoL := BA.oL_eq hS
  have heS := BA.eS_eq
  intro j
  induction j with
  | zero =>
    intro _
    have hs : BA.CA.N - 1 - 0 < BA.CA.N := by omega
    rw [BA.gap_rel CD hS hMs hZ L hs, show (BA.CA.N - 1 - 0 + 1) % BA.CA.N = 0 by
      rw [show BA.CA.N - 1 - 0 + 1 = BA.CA.N by omega, Nat.mod_self],
      BA.CA.w_outC_fin (k := 0) (by simp), BA.pt_σ, VFArc.cut_σ_outC BA.CA.simple, hL 0,
      Fin.val_zero]
    show τ.scf S (BA.CA.arc.inC 0, (BA.V 0).2) = _
    rcases BA.start with ⟨hv, he⟩ | ⟨hv, he⟩
    · rw [he]
      show τ.sface S (S.cut.σ (S.inC _), _) = _
      rw [VFCurve.cut_σ_inC hS, show BA.v0 + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.v0 - det (τ.cls A) T by push_cast; ring]
      rfl
    · rw [he, BA.Z0, hv, show BA.c + ((0 : ℕ) : ℤ) - det (τ.cls A) T =
        BA.c - det (τ.cls A) T by push_cast; ring]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs : BA.CA.N - 1 - (j + 1) < BA.CA.N := by omega
    have hrel := BA.gap_rel CD hS hMs hZ L hs
    rw [show (BA.CA.N - 1 - (j + 1) + 1) % BA.CA.N = BA.CA.N - 1 - j by
      rw [Nat.mod_eq_of_lt (by omega)]; omega] at hrel
    set t := BA.CA.N - 1 - (BA.CA.N - 1 - j) + BA.CA.eS with ht
    have hw : BA.CA.w (BA.CA.N - 1 - j) = S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))) := by
      rw [BA.CA.w_holeL (by omega) ht.symm, hoL]
      rfl
    have hnc := BA.inC_ne_arc hS (y := BA.CA.pL + 1 + (t : Fin (n + 1))) (by
      intro hv hy
      have heS1' : BA.CA.eS = 1 := by rw [hv] at heS; omega
      rw [BA.pL_eq' hS, hv, show BA.c + 1 - det (τ.cls A) T = BA.c - det (τ.cls A) T + 1 by ring,
        sIdx_succ] at hy
      have h0 : ((t : ℕ) : Fin (n + 1)) = 0 :=
        add_left_cancel (a := sIdx n (BA.c - det (τ.cls A) T) + 1) (by rw [add_zero]; exact hy)
      exact bal_natCast_ne_zero (n := n) (t := t) (by omega) (by omega) h0)
    have hσ : BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        M.σ (S.outC (BA.CA.pL + 1 + (t : Fin (n + 1)))) := by
      rw [show BA.CA.disc.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) =
        S.cut.σ (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1)))) from
        VFArc.cut_σ_of_ne (A := BA.CA.arc) hnc, VFCurve.cut_σ_inC hS]
    rw [hw, BA.pt_σ, hσ] at hrel
    rw [hw] at ih'
    have ih'' : τ.ccf S (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))),
        (L.pt (S.inC (BA.CA.pL + 1 + (t : Fin (n + 1))))).2) =
        τ.ccf S (S.inC (sIdx n (BA.v0 + j - det (τ.cls A) T + 1)),
          τ.sPos S (BA.v0 + j - det (τ.cls A) T + 1) + T) := by
      rw [← bal_rGap_eq_ccf hS]; exact ih'
    obtain ⟨hy, hz⟩ := bal_ccf_inC_inj hS ih''
    rw [hrel, hz, hy, show BA.v0 + ((j + 1 : ℕ) : ℤ) - det (τ.cls A) T =
      BA.v0 + j - det (τ.cls A) T + 1 by push_cast; ring]
    rfl
theorem Kk_eq (hS : S.IsSimple) : (CD.Kk : ℤ) = n + 1 + (BA.u0 - BA.v0) := by
  rw [CD.Kk_eq hS]
  push_cast
  rw [BA.a0_eq]
theorem align (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) :
    ∃ L : BA.CA.DPos τ,
      (∀ (i : ℕ) (hi : i - 1 < (CD.K hMs hZ).n), CD.Kk < n + 1 + i → i ≤ n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = τ.lGap S (BA.v0 + i)) ∧
      (∀ (j : ℕ) (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), j < n + 1 →
        CD.faceLift L hS ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          τ.rGap S T (BA.v0 + j - det (τ.cls A) T)) := by
  obtain ⟨hN, hLS, hRE, heS1, heE1, hKkA⟩ := BA.CA.arith
  have hNeq := BA.CA.N_eq
  have hm1 := CylDisc.fo_eS_eE hS BA.CA
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hNm := CD.hN
  have heS := BA.eS_eq
  obtain ⟨L0⟩ := BA.CA.exists_dPos CD hZ τ
  set L := L0.shift ((BA.V 0).2 - L0.P (BA.CA.disc.vert (BA.CA.arc.outC 0))) with hLdef
  have h0 : L.pt (BA.CA.arc.outC 0) = (BA.CA.arc.outC 0, (BA.V 0).2) := by
    rw [hLdef, CylArc.DPos.shift_pt]
    congr 1
    abel
  have hL := BA.arc_chain CD hS hMs hZ L h0
  refine ⟨L, fun i hi hlo hhi => ?_, fun j hj hjN => ?_⟩
  · have hiK : i - 1 < CD.m' + 1 := hi
    have hi1 : 1 ≤ i := by omega
    have hidx : (⟨i - 1, hi⟩ : Fin ((CD.K hMs hZ).n)) = BA.tix CD (BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m)) := by
      apply Fin.ext
      show i - 1 = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.m + (BA.CA.eS + i - 1 - BA.CA.m) + BA.CA.N - BA.CA.eS =
        (i - 1) + BA.CA.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega),
      BA.p_chain CD hS hMs hZ L hL _ (by omega)]
    congr 1
    have : ((BA.CA.eS + i - 1 - BA.CA.m : ℕ) : ℤ) = BA.CA.eS + i - 1 - BA.CA.m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    linarith
  · have hidx : (⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩ : Fin ((CD.K hMs hZ).n)) =
        BA.tix CD (BA.CA.N - 1 - j) := by
      apply Fin.ext
      show 2 * CD.Kk + CD.e1 - 1 - j = (BA.tix CD _ : ℕ)
      rw [BA.tix_val, show BA.CA.N - 1 - j + BA.CA.N - BA.CA.eS =
        (BA.CA.N - 1 - j - BA.CA.eS) + BA.CA.N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hidx, BA.gap_lift CD hS hMs hZ L (by omega), BA.q_chain CD hS hMs hZ L hL j (by omega)]
theorem hdist (hS : S.IsSimple) (hMs : M.IsSimple) (hZ : S.cut.IsSphere) {s e : ℕ}
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < e →
      ∀ p : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i)) (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)),
        (j : ℤ) - i + 2 ≤ p.length) :
    ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
        ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
  obtain ⟨L, hp, hq⟩ := BA.align CD hS hMs hZ
  intro i j hi hj hsi hij hje
  obtain ⟨w, hw⟩ := CD.exists_strip_walk_faceDist L hS hMs hZ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
    ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
  have h1 := hred i j hsi hij hje
    (w.copy (hp i hi (by omega) (by omega)) (hq j hj (by omega)))
  rw [SimpleGraph.Walk.length_copy] at h1
  have h2 : (w.length : ℤ) ≤ ((CD.K hMs hZ).faceDist ((CD.K hMs hZ).gap ⟨i - 1, hi⟩)
      ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) : ℤ) := by exact_mod_cast hw
  linarith
end BlueArc
end GNW.CMap.TorusCoords
end

-- === MOD 224: GNW.TorusFiveRedBlueFact1 ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
section Height
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
theorem exists_height_norm (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    {S : M.VFCurve n} (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) :
    ∃ ψ : τ.cover.Face → ℤ, τ.IsHeight A ψ ∧ ∀ k, ψ (τ.lGap S k).1 = k := by
  obtain ⟨h, hrot, hsh⟩ := exists_height hτ A hA.balanced
  have hH : τ.IsHeight A h := ⟨hrot, hsh⟩
  have hpos : PosCross S A := fun i => sixa_sum_sector_flow_of_tight hτ hA S hSA i
  have hL : ∀ k : ℤ, h (τ.lGap S k).1 = h (τ.lGap S 0).1 + k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [hH.lGap_succ hS hpos, ih]; ring
    | pred i ih =>
      have h1 := hH.lGap_succ hS hpos (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at h1
      linarith
  refine ⟨fun F => h F + -h (τ.lGap S 0).1, hH.add_const _, fun k => ?_⟩
  show h (τ.lGap S k).1 + -h (τ.lGap S 0).1 = k
  rw [hL k]; ring
end Height
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem fact1_general (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (hH : ¬ G.IsHamiltonian) (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus)
    {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood) (hZ : τ.ZeroClassBd)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) :
    τ.Fact1 A T S k := by
  classical
  intro x a' b' hblue hxa hbx
  obtain ⟨hab, hlen, p, hp⟩ := hblue
  have hMs := ρ.toCMap_isSimple
  have hZc : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  have hAB : det (τ.cls A) (τ.cls B) ≠ 0 := by
    have hB' : τ.cls B = τ.cls A - τ.curveCls S := by rw [← hd, sub_sub_cancel]
    rw [hB', det_sub_right, det_self, ← hSA]
    push_cast
    omega
  have hkN : (k : ℤ) ≤ n + 1 := by
    have h1 : ((n + 1 : ℕ) : ℤ) = (k : ℤ) * det a (τ.curveCls S) := by
      rw [hSA, cls_eq_card_smul hA hcyc, hk]
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    push_cast at h1
    have hk0 : (2 : ℤ) ≤ k := by exact_mod_cast hk2
    have hpos : 0 < det a (τ.curveCls S) := by
      by_contra hc
      push_neg at hc
      nlinarith
    nlinarith
  obtain ⟨ψ, hψ, hψL⟩ := exists_height_norm hτ hA hS hSA
  obtain ⟨BA⟩ := exists_blueArc hτ hZ hA hB.balanced hAB S hS hSA hTΓ hψ hψL
    (u := b') (v := a' - 1) (by omega) (by omega) p (by omega)
  obtain ⟨CD⟩ := BA.CA.exists_cylDisc hS
  have hKk := BA.Kk_eq CD hS
  have h1 := BA.v_le_c
  have h2 := BA.c_le_v0
  have h3 := BA.v0_le_u0
  have h4' := BA.u0_le
  have h5 := BA.le_u
  by_contra hno
  push_neg at hno
  apply hH
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = x + (n + 1) - BA.v0 :=
    ⟨(x + (n + 1) - BA.v0).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hred : ∀ i j : ℕ, s ≤ i → i ≤ j → j < s + k - 1 →
      ∀ q : (τ.stripGraph S).Walk (τ.lGap S (BA.v0 + i))
        (τ.rGap S T (BA.v0 + j - det (τ.cls A) T)), (j : ℤ) - i + 2 ≤ q.length := by
    intro i j hsi hij hje q
    by_contra hlt
    push_neg at hlt
    have hj' : (j : ℤ) ≤ s + k - 2 := by
      have : j + 1 ≤ s + k - 1 := hje
      omega
    have hR : τ.IsRedG A T S (BA.v0 + i) (BA.v0 + j) := by
      refine ⟨by push_cast; omega, by push_cast; omega, q, by push_cast; omega⟩
    refine hno _ _ hR ⟨-1, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA BA.CA BA.apos CD hZc
    (s := s) (e := s + k - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (BA.hdist CD hS hMs hZc (by omega) (by omega) hred)
end GNW.CMap.TorusCoords
end

-- === MOD 225: GNW.TorusFiveRedBlueMain ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace FiveData
variable {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem redBlue_main (hH : ¬ G.IsHamiltonian) {n0 : ℕ} (S0 : ρ.toCMap.VFCurve n0)
    (hS0 : S0.IsSimple) (hS0N : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls F.S))
    (hS0Γ : τ.curveCls S0 = τ.curveCls F.S) :
    (∀ x : ℤ, ∃ u v, F.IsRed S0 u v ∧ x ≤ u ∧ v ≤ x + ((F.k : ℤ) - 1) - 1) ∧
    (∀ y : ℤ, ∃ a b, F.IsBlue S0 a b ∧ y ≤ a ∧ b ≤ y + ((F.ℓ : ℤ) - 1) - 1) := by
  have hSN : ((n0 + 1 : ℕ) : ℤ) = det (τ.cls F.A) (τ.curveCls S0) := by rw [hS0Γ]; exact hS0N
  have hSB0 : det (τ.cls F.B) (τ.curveCls S0) = det (τ.cls F.A) (τ.curveCls S0) := by
    rw [hS0Γ]; exact F.hSB
  have hd0 : τ.cls F.A - τ.cls F.B = τ.curveCls S0 := by rw [hS0Γ]; exact F.hd
  have hT0 : det F.T (τ.curveCls S0) = 1 := by rw [hS0Γ]; exact F.hTΓ
  have h1 := fact1_general F.h4 F.hnp hH ρ F.hT F.hτ F.hZ F.hA F.hB F.hcA F.hk F.hk2 S0 hS0 hSN
    hSB0 hd0 hT0
  obtain ⟨hT', hτ', hZ', hB', hA', hcyc', hk', hSr, hSA', hSB', hd', hTΓ'⟩ :=
    F.mirror_hyps S0 hS0 hS0N hS0Γ
  have h1' := fact1_general F.h4 F.hnp hH ρ.reverse hT' (τ := τ.mirror) hτ' hZ' hB' hA' hcyc' hk'
    F.hℓ2 S0.reverse hSr hSA' hSB' hd' hTΓ'
  refine F.redBlue_of_facts S0 hS0N ?_ (F.fact2_of_mirror S0 hS0 hS0Γ h1')
    (F.red0 hH S0 hS0 hS0N hS0Γ)
  intro x a b hb hx hb'
  obtain ⟨u, v, hr, hin⟩ := h1 x a b ((F.isBlue_iff S0 a b).1 hb) hx hb'
  exact ⟨u, v, (F.isRed_iff S0 u v).2 hr, hin⟩
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 226: GNW.TorusFiveShortMain ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
namespace TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (St : τ.TightSetup)
lemma fs_reach_row {g h : St.Gap} (hgh : Relation.ReflTransGen St.gArc g h) :
    ∀ t, St.gRow h ≤ t → t ≤ St.gRow g → ∃ g', Relation.ReflTransGen St.gArc g g' ∧
      Relation.ReflTransGen St.gArc g' h ∧ St.gRow g' = t := by
  induction hgh using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro t h1 h2
    exact ⟨h, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, by omega⟩
  | head hab hbc ih =>
    rename_i a b
    intro t h1 h2
    by_cases ht : t ≤ St.gRow b
    · obtain ⟨g', h3, h4, h5⟩ := ih t h1 ht
      exact ⟨g', h3.head hab, h4, h5⟩
    · have := (St.gArc_row hab).2
      exact ⟨a, Relation.ReflTransGen.refl, hbc.head hab, by omega⟩
end TightSetup
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma fs_sep {R : Set F.coverRowGraph.X} (hR : F.coverRowGraph.IsSep R) :
    F.setup.FsSep F.T R :=
  ⟨hR.closed, hR.periodic, hR.shiftT, hR.strictT, hR.row_in, hR.row_out⟩
lemma fs_det_AB : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd]; abel
  rw [hB, det_sub_right, det_self, zero_sub, neg_ne_zero]
  have := F.N_pos
  omega
lemma fs_cross (F : FiveData ρ τ) : ∀ (m : ℕ) (S' : ρ.toCMap.VFCurve m) (c : G.Dart → ℤ), ρ.toCMap.BalancedN c →
    τ.pairN c = 0 → S'.crossingN (ρ.toCMap.flowN c) = 0 := by
  intro m S' c hc h0
  rw [crossingN_balancedN (S := S') F.hτ F.hZ F.hA.balanced F.hB.balanced F.fs_det_AB hc, h0,
    det_zero_left]
lemma fs_hne : τ.cls F.B ≠ τ.cls F.A := by
  intro h
  have h1 := F.hd
  rw [h, sub_self] at h1
  have := F.N_pos
  rw [← h1, det_zero_right] at this
  exact lt_irrefl 0 this
lemma fs_hσ : 0 ≤ det (τ.cls F.A) F.T := by
  have := F.hσk; have := F.hk2; omega
lemma fs_β : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.A) (τ.curveCls F.S - F.T) := by
  rw [det_sub_right]; exact F.hβ'
theorem fs_shortT (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : (F.ℓ : ℤ) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h) :
    F.coverRowGraph.add h (-F.coverRowGraph.T) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  have hl0 : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (F.setup.gRow h + F.ℓ)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a, b, ⟨hab, -, p, hp⟩, ha, hb⟩ := hblue (F.setup.gRow h + 1)
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hl' : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨Br, hBu, hBv⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b) (v := a - 1) (by omega) (by omega) p (le_trans hp (le_of_eq (by ring)))
  have hres := Br.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross
    ((hRight g').2 hg') (by rw [hBu, hg'row]; omega) (by rw [hBv, hg'row]; omega) hg'h
    (by rw [hBu]; omega) (by rw [hBv]; omega)
  exact (hRight _).1 hres
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 227: GNW.TorusFiveShortJunction ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
lemma fsMem_sector_iff' (i : Fin (n + 1)) (d : D) :
    d ∈ S.sector i ↔ ∃ s, 1 ≤ s ∧ (M.σ ^ s) (S.inC i) = d ∧
      ∀ s', 1 ≤ s' → s' < s → (M.σ ^ s') (S.inC i) ≠ S.outC i := by
  rw [S.fsMem_sector_iff]
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨s, h1, h3, fun s' h1' h2' => S.sectorLen_min i (by omega) (by omega)⟩
  · rintro ⟨s, h1, h3, hmin⟩
    refine ⟨s, h1, ?_, h3⟩
    by_contra h
    push_neg at h
    exact hmin _ (S.sectorLen_pos i) h (S.pow_sectorLen i)
end VFCurve
lemma fs_sector_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} {i₁ : Fin (n₁ + 1)}
    {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂) (hout : S₁.outC i₁ = S₂.outC i₂) :
    S₁.sector i₁ = S₂.sector i₂ := by
  ext d
  rw [S₁.fsMem_sector_iff', S₂.fsMem_sector_iff', hin, hout]
lemma fs_mu_eq {n₁ n₂ : ℕ} {S₁ : M.VFCurve n₁} {S₂ : M.VFCurve n₂} (h₁ : S₁.IsSimple)
    (h₂ : S₂.IsSimple) {i₁ : Fin (n₁ + 1)} {i₂ : Fin (n₂ + 1)} (hin : S₁.inC i₁ = S₂.inC i₂)
    (hout : S₁.outC i₁ = S₂.outC i₂) {d : D} (hd : M.vert d = S₁.vertex i₁) :
    S₁.fsMu d = S₂.fsMu d := by
  have hd' : M.vert d = S₂.vertex i₂ := by
    rw [hd]; show M.vert (S₁.inC i₁) = M.vert (S₂.inC i₂); rw [hin]
  rw [S₁.fsMu_of_vert h₁ hd, S₂.fsMu_of_vert h₂ hd', fs_sector_eq hin hout]
namespace TorusCoords.TightSetup
variable {τ : M.TorusCoords} {St : τ.TightSetup}
public noncomputable def fsRowR (St : τ.TightSetup) (g : St.Gap) (m : ℕ) : List D :=
  (St.fsRowL g m).reverse.map M.α
lemma fsRowR_isVWalk (g : St.Gap) (m : ℕ) :
    M.IsVWalk (M.vert g.1.1) (St.fsRowR g m) (M.vert ((St.gNext ^ m) g).1.1) :=
  (St.fsRowL_isVWalk g m).reverse
lemma fsRowR_cls (g : St.Gap) (m : ℕ) :
    ((St.fsRowR g m).map τ.ω).sum = ((St.gNext ^ m) g).1.2 - g.1.2 := by
  unfold fsRowR
  rw [fsSum_rev_α _ τ.ω τ.ω_α, St.fsRowL_cls]
  abel
lemma fsRowR_cr {n : ℕ} (S : M.VFCurve n) (g : St.Gap) (m : ℕ) :
    S.fsCr (St.fsRowR g m) = ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 := by
  unfold fsRowR
  rw [S.fsCr_reverse, St.fsRowL_cr, neg_neg]
namespace FsLift
variable {n : ℕ} {S : M.VFCurve n}
public def shift (Λ : St.FsLift S) (w : ℤ × ℤ) : St.FsLift S where
  idx r := Λ.idx (r - det (τ.cls St.A) w)
  pos r := Λ.pos (r - det (τ.cls St.A) w) + w
  o r := Λ.o (r - det (τ.cls St.A) w)
  o_mem r := Λ.o_mem _
  o_vert r := Λ.o_vert _
  idx_succ r := by
    show Λ.idx (r + 1 - det (τ.cls St.A) w) = Λ.idx (r - det (τ.cls St.A) w) + 1
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.idx_succ]
  pos_succ r := by
    show Λ.pos (r + 1 - det (τ.cls St.A) w) + w =
      Λ.pos (r - det (τ.cls St.A) w) + w + τ.segDisp S (Λ.idx (r - det (τ.cls St.A) w))
    rw [show r + 1 - det (τ.cls St.A) w = (r - det (τ.cls St.A) w) + 1 by ring, Λ.pos_succ]
    abel
  row r := by
    show St.lev (Λ.o (r - det (τ.cls St.A) w)) (Λ.pos (r - det (τ.cls St.A) w) + w) = r
    rw [St.lev_shift, Λ.row]
    ring
lemma gNext_pow_gAdd (x : St.Gap) (w : ℤ × ℤ) (j : ℕ) :
    (St.gNext ^ j) (St.gAdd x w) = St.gAdd ((St.gNext ^ j) x) w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ih, St.gNext_add]
lemma shift_sep (Λ : St.FsLift S) (w : ℤ × ℤ) (r : ℤ) :
    (Λ.shift w).sep r = St.gAdd (Λ.sep (r - det (τ.cls St.A) w)) w := rfl
lemma right_shift (Λ : St.FsLift S) (w : ℤ × ℤ) (x : St.Gap) :
    (Λ.shift w).Right x ↔ Λ.Right (St.gAdd x (-w)) := by
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow]
    conv_rhs => rw [← hm]
    rw [shift_sep, gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hrow] at hm
    rw [shift_sep, gNext_pow_gAdd, hm, St.gAdd_add, neg_add_cancel, St.gAdd_zero]
end FsLift
section Junction
variable {na nb nc : ℕ} {Sa : M.VFCurve na} {Sb : M.VFCurve nb} {Sc : M.VFCurve nc}
private lemma fs_pow_eq_ne {g : St.Gap} {a b : ℤ} (h : (St.gNext ^ a) g = (St.gNext ^ b) g)
    (hab : a ≠ b) : False := by
  have : (St.gNext ^ (a - b)) g = g := by
    rw [show a - b = -b + a by ring, zpow_add, Perm.mul_apply, h, ← Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Perm.one_apply]
  exact St.gNext_pow_ne g (a - b) (sub_ne_zero.2 hab) this
theorem FsLift.junction (Λa : St.FsLift Sa) (Λb : St.FsLift Sb) (Λc : St.FsLift Sc)
    (hSa : Sa.IsSimple) (hSb : Sb.IsSimple) (hSc : Sc.IsSimple)
    (hta : St.FsTransverse Sa) (htb : St.FsTransverse Sb) (htc : St.FsTransverse Sc)
    (hcross : ∀ (m : ℕ) (S' : M.VFCurve m) (c : D → ℤ), M.BalancedN c → τ.pairN c = 0 →
      S'.crossingN (M.flowN c) = 0)
    (t : ℤ)
    (hac : Λa.sep t = Λc.sep t) (hac1 : Sa.inC (Λa.idx t) = Sc.inC (Λc.idx t))
    (hac2 : Sa.outC (Λa.idx t) = Sc.outC (Λc.idx t))
    (hbc : Λb.sep (t + 1) = Λc.sep (t + 1)) (hbc1 : Sb.inC (Λb.idx (t + 1)) = Sc.inC (Λc.idx (t + 1)))
    (hbc2 : Sb.outC (Λb.idx (t + 1)) = Sc.outC (Λc.idx (t + 1)))
    {g h : St.Gap} (hg : Λa.Right g) (hgr : St.gRow g = t + 1) (hhr : St.gRow h = t)
    (hgh : St.gArc g h) : Λb.Right h := by
  by_contra hcon
  have hha : Λa.Right h := Λa.right_closed hSa hta (hcross _ _) hg hgh
  have hgb : ¬ Λb.Right g := fun h' => hcon (Λb.right_closed hSb htb (hcross _ _) h' hgh)
  obtain ⟨m, hm⟩ := hg
  rw [hgr] at hm
  obtain ⟨m₂, hm₂⟩ := hha
  rw [hhr, hac] at hm₂
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  ·
    dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have he : h.1.1 = M.rowNext St.A g.1.1 := St.hA.eq_rowNext hgA hhA (h2.trans h1.symm)
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_zero]
    have hh : h = St.gNext g := Subtype.ext (Prod.ext he hz)
    rw [hh, St.gRow_next] at hhr
    omega
  dsimp only at hsrc htgt hpos
  obtain ⟨hgA, h1⟩ := vIn_spec hsrc
  obtain ⟨hhA, h2⟩ := vOut_spec htgt
  have hz : h.1.2 = g.1.2 + τ.ω g.1.1 + τ.ω e := by
    rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_assoc]
  obtain ⟨k', hk'⟩ := St.gSame_row (Λb.sep t) h (by rw [Λb.sep_row, hhr])
  have hk'neg : k' < 0 := by
    by_contra h0
    apply hcon
    refine ⟨k'.toNat, ?_⟩
    rw [hhr, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k' by omega)]
    exact hk'
  set m' := (-k').toNat with hm'def
  have hm'1 : 1 ≤ m' := by omega
  have hm' : (St.gNext ^ m') h = Λb.sep t := by
    rw [← hk', ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, hm'def,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k' by omega), neg_add_cancel, zpow_zero, Perm.one_apply]
  obtain ⟨k₃, hk₃⟩ := St.gSame_row g (Λc.sep (t + 1)) (by rw [Λc.sep_row, hgr])
  have hk₃pos : 1 ≤ k₃ := by
    by_contra h0
    apply hgb
    refine ⟨(-k₃).toNat, ?_⟩
    rw [hgr, hbc, ← hk₃, ← Perm.mul_apply, ← zpow_natCast,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k₃ by omega), ← zpow_add, neg_add_cancel, zpow_zero,
      Perm.one_apply]
  set m₃ := k₃.toNat with hm₃def
  have hm₃ : (St.gNext ^ m₃) g = Λc.sep (t + 1) := by
    rw [← hk₃, hm₃def, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k₃ by omega)]
  have hm₃1 : 1 ≤ m₃ := by omega
  have hP : M.IsVWalk (M.vert g.1.1) [g.1.1, e] (M.vert h.1.1) := ⟨rfl, h1.symm, h2.symm⟩
  have hPc : ([g.1.1, e].map τ.ω).sum = h.1.2 - g.1.2 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hz]
    abel
  have hgN : (St.gNext g).1.1 = M.rowNext St.A g.1.1 := rfl
  have hvgN : M.vert (St.gNext g).1.1 = M.vert e := by
    rw [hgN, St.hA.vert_rowNext hgA, h1]
  have hve : M.vert (M.α e) = M.vert h.1.1 := h2.symm
  have hcrP : ∀ {k : ℕ} (S : M.VFCurve k), S.fsCr [g.1.1, e] = S.fsCpt g.1.1 + S.fsCpt e := by
    intro k S
    rw [VFCurve.fsCr_cons, VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  obtain ⟨La, hLa, hLac, hLacr⟩ := Λa.exists_link hSa (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lb, hLb, hLbc, hLbcr⟩ := Λb.exists_link hSb (r := t + 1) (r' := t) (by omega) (by omega)
  obtain ⟨Lc, hLc, hLcc, hLccr⟩ := Λc.exists_link hSc (r := t + 1) (r' := t) (by omega) (by omega)
  have hva : ∀ r, M.vert (Λa.sep r).1.1 = Sa.vertex (Λa.idx r) := fun r => Λa.o_vert r
  have hvb : ∀ r, M.vert (Λb.sep r).1.1 = Sb.vertex (Λb.idx r) := fun r => Λb.o_vert r
  have hvc : ∀ r, M.vert (Λc.sep r).1.1 = Sc.vertex (Λc.idx r) := fun r => Λc.o_vert r
  have hsep_pos : ∀ {k : ℕ} {S : M.VFCurve k} (Λ : St.FsLift S) (r : ℤ), (Λ.sep r).1.2 = Λ.pos r :=
    fun _ _ => rfl
  have hgNpos : (St.gNext g).1.2 = g.1.2 + τ.ω g.1.1 := rfl
  have hsum2 : ∀ (L₁ L₂ L₃ : List D), ((L₁ ++ L₂ ++ L₃).map τ.ω).sum =
      (L₁.map τ.ω).sum + (L₂.map τ.ω).sum + (L₃.map τ.ω).sum := by
    intro L₁ L₂ L₃; simp only [List.map_append, List.sum_append]
  have hcr3 : ∀ {k : ℕ} (S : M.VFCurve k) (L₁ L₂ L₃ : List D),
      S.fsCr (L₁ ++ L₂ ++ L₃) = S.fsCr L₁ + S.fsCr L₂ + S.fsCr L₃ := by
    intro k S L₁ L₂ L₃; simp only [VFCurve.fsCr_append]
  have hcr1 : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCr [d] = S.fsCpt d := by
    intro k S d; rw [VFCurve.fsCr_cons, VFCurve.fsCr_nil, add_zero]
  have compA : h = Λa.sep t → Sa.fsCpt g.1.1 + Sa.fsCpt e =
      -∑ j ∈ Finset.range m, Sa.fsCpt ((St.gNext ^ j) (Λa.sep (t + 1))).1.1 := by
    intro hht
    have hw := St.fsRowL_isVWalk (Λa.sep (t + 1)) m
    rw [hm, hva] at hw
    have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowL (Λa.sep (t + 1)) m ++ La) (M.vert h.1.1) := by
      have := hw.append hLa
      rw [hht, hva]; exact this
    have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowL (Λa.sep (t + 1)) m ++ La).map τ.ω).sum := by
      rw [hPc, List.map_append, List.sum_append, St.fsRowL_cls, hm, hLac, hht, hsep_pos,
        hsep_pos]
      abel
    have := Sa.fsCr_eq_of_walks τ (hcross _ Sa) hP hw2 hcl
    rw [hcrP, VFCurve.fsCr_append, St.fsRowL_cr, hLacr, add_zero] at this
    exact this
  have hce : ∀ {k : ℕ} (S : M.VFCurve k) (d : D), S.fsCpt d = S.fsMu d - S.fsMu (M.α d) :=
    fun _ _ => rfl
  rcases (show m₃ = 1 ∨ 2 ≤ m₃ by omega) with h3 | h3
  ·
    have hgN1 : St.gNext g = Λc.sep (t + 1) := by rw [← hm₃, h3, pow_one]
    have hpb : Λb.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, hbc, ← hgN1]; rfl
    have hpc : Λc.pos (t + 1) = g.1.2 + τ.ω g.1.1 := by
      rw [← hsep_pos, ← hgN1]; rfl
    have hve2 : M.vert e = Sb.vertex (Λb.idx (t + 1)) := by
      rw [← hvgN, hgN1, ← hbc, hvb]
    have hw1 : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sb.vertex (Λb.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve2]⟩
    have hwb := St.fsRowL_isVWalk h m'
    rw [hm', hvb] at hwb
    have hPb : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lb ++ St.fsRowL h m') (M.vert h.1.1) :=
      (hw1.append hLb).append hwb
    have hclb : ([g.1.1, e].map τ.ω).sum = (([g.1.1] ++ Lb ++ St.fsRowL h m').map τ.ω).sum := by
      rw [hPc, hsum2, hLbc, St.fsRowL_cls, hm', hsep_pos, hpb]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have eb := Sb.fsCr_eq_of_walks τ (hcross _ Sb) hP hPb hclb
    rw [hcrP, hcr3, hcr1, hLbcr, St.fsRowL_cr] at eb
    have hb1 := htb.cpt_le_sum h hm'1
    have hb2 := htb.mu_le hhA hve
    have hb3 := htb.cpt_eq hhA
    have hb4 := Sb.fsMu_nonneg e
    have hb5 := hce Sb e
    have hmub : Sb.fsMu e = 0 := by linarith
    have hmuc : Sc.fsMu e = 0 := by
      rw [← fs_mu_eq hSb hSc hbc1 hbc2 hve2]; exact hmub
    have hve3 : M.vert e = Sc.vertex (Λc.idx (t + 1)) := by rw [← hvgN, hgN1, hvc]
    have hw1c : M.IsVWalk (M.vert g.1.1) [g.1.1] (Sc.vertex (Λc.idx (t + 1))) :=
      ⟨rfl, by show M.head g.1.1 = _; rw [h1, hve3]⟩
    have hwc := fsRowR_isVWalk (Λc.sep t) m₂
    rw [hm₂, hvc] at hwc
    have hPc' : M.IsVWalk (M.vert g.1.1) ([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂)
        (M.vert h.1.1) := (hw1c.append hLc).append hwc
    have hclc : ([g.1.1, e].map τ.ω).sum =
        (([g.1.1] ++ Lc ++ St.fsRowR (Λc.sep t) m₂).map τ.ω).sum := by
      rw [hPc, hsum2, hLcc, fsRowR_cls, hm₂, hsep_pos, hpc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel
    have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hPc' hclc
    rw [hcrP, hcr3, hcr1, hLccr, fsRowR_cr] at ec
    have hc1 := htc.sum_cpt_nonneg (Λc.sep t) m₂
    have hc2 := Sc.fsMu_nonneg (M.α e)
    have hc5 := hce Sc e
    have hmuαc : Sc.fsMu (M.α e) = 0 := by linarith
    have hm₂0 : m₂ = 0 := by
      by_contra h0
      have h6 := htc.cpt_le_sum (Λc.sep t) (m := m₂) (by omega)
      have h7 := htc.one_le_cpt (Λc.o_mem t) (Λc.o_vert t)
      have h8 : Sc.fsCpt (Λc.sep t).1.1 = Sc.fsCpt (Λc.o t) := rfl
      linarith
    have hht : h = Λc.sep t := by rw [← hm₂, hm₂0, pow_zero, Perm.one_apply]
    have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
    have hmuαa : Sa.fsMu (M.α e) = 0 := by
      rw [fs_mu_eq hSa hSc hac1 hac2 hvα]; exact hmuαc
    have ea := compA (hht.trans hac.symm)
    have ha1 := hta.cpt_nonneg hgA
    have ha2 := Sa.fsMu_nonneg e
    have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
    have ha4 := hce Sa e
    have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
    have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
      have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
      rw [h0] at ea
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
      linarith
    · have := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
      linarith
  · rcases Nat.eq_zero_or_pos m₂ with h20 | h20
    ·
      have hht : h = Λc.sep t := by rw [← hm₂, h20, pow_zero, Perm.one_apply]
      have ea := compA (hht.trans hac.symm)
      have hvα : M.vert (M.α e) = Sa.vertex (Λa.idx t) := by rw [hve, hht, ← hac, hva]
      have hmuα : Sa.fsMu (M.α e) = Sc.fsMu (M.α e) := fs_mu_eq hSa hSc hac1 hac2 hvα
      have ha2 := Sa.fsMu_nonneg e
      have ha3 := hta.sum_cpt_nonneg (Λa.sep (t + 1)) m
      have ha4 := hce Sa e
      have ha5 := hta.one_le_cpt (Λa.o_mem (t + 1)) (Λa.o_vert (t + 1))
      have ha6 : Sa.fsCpt (Λa.sep (t + 1)).1.1 = Sa.fsCpt (Λa.o (t + 1)) := rfl
      have ha7 := hta.cpt_nonneg hgA
      have hge : 1 ≤ Sa.fsMu (M.α e) := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · have hg0 : g = Λa.sep (t + 1) := by rw [← hm, h0, pow_zero, Perm.one_apply]
          have e1 : Sa.fsCpt g.1.1 = Sa.fsCpt (Λa.o (t + 1)) := by rw [hg0]; rfl
          rw [h0] at ea
          simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at ea
          linarith
        · have h4 := hta.cpt_le_sum (Λa.sep (t + 1)) (m := m) h0
          linarith
      have hw := fsRowR_isVWalk g m₃
      rw [hm₃, hvc] at hw
      have hw2 : M.IsVWalk (M.vert g.1.1) (St.fsRowR g m₃ ++ Lc) (M.vert h.1.1) := by
        have := hw.append hLc
        rw [hht, hvc]; exact this
      have hcl : ([g.1.1, e].map τ.ω).sum = ((St.fsRowR g m₃ ++ Lc).map τ.ω).sum := by
        rw [hPc, List.map_append, List.sum_append, fsRowR_cls, hm₃, hLcc, hht, hsep_pos,
          hsep_pos]
        abel
      have ec := Sc.fsCr_eq_of_walks τ (hcross _ Sc) hP hw2 hcl
      rw [hcrP, VFCurve.fsCr_append, fsRowR_cr, hLccr, add_zero] at ec
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range m₃ := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]; omega
      have h01 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun j => Sc.fsCpt ((St.gNext ^ j) g).1.1)
        (fun j _ _ => htc.cpt_nonneg ((St.gNext ^ j) g).2)
      rw [Finset.sum_pair (by norm_num)] at h01
      simp only [pow_zero, Perm.one_apply, pow_one] at h01
      have hc3 := htc.cpt_eq (St.gNext g).2
      have hc4 := htc.mu_le (St.gNext g).2 (d := e) hvgN.symm
      have hc5 := hce Sc e
      linarith
    ·
      have hsymrow : St.gRow (St.gNext.symm h) = St.gRow h := by
        have := St.gRow_next (St.gNext.symm h)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      have hRs : Λc.Right (St.gNext.symm h) := by
        refine ⟨m₂ - 1, ?_⟩
        rw [hsymrow, hhr]
        apply St.gNext.injective
        rw [Equiv.apply_symm_apply, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h20, hm₂]
      have hsrc' : M.vIn St.A (M.vert (M.α e)) = Sum.inl (M.rowPrev St.A h.1.1) := by
        rw [hve, St.hA.vIn_vert hhA]
      have harc' : St.gArc (St.gNext.symm h) (St.gNext g) := by
        refine ⟨⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩,
          Or.inr ⟨M.α e, rfl⟩, hsrc', ?_, ?_⟩
        · show M.vOut St.A (M.head (M.α e)) = Sum.inl (M.rowNext St.A g.1.1)
          have e1 : M.head (M.α e) = M.vert (M.rowNext St.A g.1.1) := by
            rw [St.hA.vert_rowNext hgA, h1]; simp [head]
          rw [e1, St.hA.vOut_vert (St.hA.rowNext_mem hgA)]
        · show g.1.2 + τ.ω g.1.1 = (h.1.2 - τ.ω (M.rowPrev St.A h.1.1)) +
            M.arcCls τ.ω ⟨M.vIn St.A (M.vert (M.α e)), some (M.α e), M.vOut St.A (M.head (M.α e))⟩
          simp only [arcCls, hsrc', nodeVolt, labVolt, τ.ω_α]
          rw [hz]
          abel
      obtain ⟨m₄, hm₄⟩ := Λc.right_closed hSc htc (hcross _ _) hRs harc'
      rw [St.gRow_next, hgr, ← zpow_natCast] at hm₄
      have e2 : (St.gNext ^ ((1 : ℤ) - m₃)) (Λc.sep (t + 1)) = St.gNext g := by
        rw [← hm₃, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, sub_add_cancel, zpow_one]
      exact fs_pow_eq_ne (hm₄.trans e2.symm) (by omega)
end Junction
end TorusCoords.TightSetup
end GNW.CMap
end

-- === MOD 228: GNW.TorusFiveShortTwo ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
namespace TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  {St : τ.TightSetup}
lemma fs_reach_add {x y : St.Gap} (h : Relation.ReflTransGen St.gArc x y) (w : ℤ × ℤ) :
    Relation.ReflTransGen St.gArc (St.gAdd x w) (St.gAdd y w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (St.gArc_add _ _ w hbc)
namespace FsLift
variable {n : ℕ} {S : M.VFCurve n}
lemma right_reach (Λ : St.FsLift S) (hS : S.IsSimple) (htr : St.FsTransverse S)
    (hcross : ∀ c : D → ℤ, M.BalancedN c → τ.pairN c = 0 → S.crossingN (M.flowN c) = 0)
    {x y : St.Gap} (hx : Λ.Right x) (h : Relation.ReflTransGen St.gArc x y) : Λ.Right y := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact Λ.right_closed hS htr hcross ih hbc
lemma right_of_sep_eq {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    {x : St.Gap} (hx : Λ₂.Right x) (hsep : Λ₂.sep (St.gRow x) = Λ.sep (St.gRow x)) : Λ.Right x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← hsep]; exact hk⟩
lemma right_of_sep_shift {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    (w : ℤ × ℤ) {x : St.Gap} (hx : Λ₂.Right x)
    (hsep : Λ₂.sep (St.gRow x) = St.gAdd (Λ.sep (St.gRow x - det (τ.cls St.A) w)) w) :
    Λ.Right (St.gAdd x (-w)) := by
  obtain ⟨k, hk⟩ := hx
  rw [hsep] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  rw [gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]
end FsLift
end TightSetup
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem fs_short2T (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : 2 * ((F.ℓ : ℤ) - 1) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h - 1) :
    F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hcrossS := F.fs_cross n S
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  set j := F.setup.gRow h with hj
  have hl0 : 2 * ((F.ℓ : ℤ) - 1) ≤ F.setup.gRow g - j - 1 := hl
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hl2 : (2 : ℤ) ≤ F.ℓ := by exact_mod_cast F.hℓ2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hσ : 0 ≤ det (τ.cls F.setup.A) F.T := F.fs_hσ
  set σ := det (τ.cls F.setup.A) F.T with hσdef
  set β := det (τ.cls F.setup.A) (F.setup.Y - F.T) with hβdef
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (j + 2 * F.ℓ - 1)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  have hg'Λ : Λ.Right g' := (hRight g').2 hg'
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a₁, b₁, ⟨hab₁, -, p₁, hp₁⟩, ha₁, hb₁⟩ := hblue (j + F.ℓ)
  obtain ⟨a₂, b₂, ⟨hab₂, -, p₂, hp₂⟩, ha₂, hb₂⟩ := hblue (j + 1 - σ)
  obtain ⟨Br₁, hBu₁, hBv₁⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₁) (v := a₁ - 1) (by omega) (by omega) p₁ (le_trans hp₁ (le_of_eq (by ring)))
  obtain ⟨Br₂, hBu₂, hBv₂⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₂) (v := a₂ - 1) (by omega) (by omega) p₂ (le_trans hp₂ (le_of_eq (by ring)))
  have hrowT : ∀ x : F.setup.Gap, F.setup.gRow (F.setup.gAdd x (-F.T)) = F.setup.gRow x - σ := by
    intro x; rw [F.setup.gRow_add, det_neg_right]; ring
  have hfin : Λ.Right (F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T)) →
      F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
    intro hx
    have e : F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) =
        F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T) := by
      apply Subtype.ext
      show (h.1.1, h.1.2 + -(2 • F.T)) = (h.1.1, h.1.2 + -F.T + -F.T)
      rw [two_smul, neg_add, add_assoc]
    rw [e]
    exact (hRight _).1 hx
  rcases (show b₂ + σ + 1 ≤ a₁ - 1 ∨ b₂ + σ = a₁ - 1 by omega) with hna | hadj
  ·
    obtain ⟨g₁, hg'g₁, hg₁h, hg₁row⟩ := F.setup.fs_reach_row hg'h (a₁ - 1) (by omega)
      (by omega)
    have h1 := Br₁.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross hg'Λ
      (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega) hg'g₁
      (by rw [hBu₁, hg₁row]; omega) (by rw [hBv₁, hg₁row])
    obtain ⟨g₂, hg₁g₂, hg₂h, hg₂row⟩ := F.setup.fs_reach_row hg₁h (b₂ + σ + 1) (by omega)
      (by omega)
    have h2 : Λ.Right (F.setup.gAdd g₂ (-F.T)) :=
      Λ.right_reach hSs htr hcrossS h1 (TightSetup.fs_reach_add hg₁g₂ _)
    have h3 := Br₂.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross h2
      (by rw [hBu₂, hrowT g₂, hg₂row]; omega) (by rw [hBv₂, hrowT g₂, hg₂row]; omega)
      (TightSetup.fs_reach_add hg₂h _) (by rw [hBu₂, hrowT h]; omega)
      (by rw [hBv₂, hrowT h]; omega)
    exact hfin h3
  ·
    set t := a₁ - 1 with ht
    obtain ⟨m₁, S₁, Λ₁, hS₁, htr₁, hsame₁, hshift₁, -, hcT₁⟩ :=
      Br₁.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    obtain ⟨m₂, S₂, Λ₂', hS₂, htr₂, hsame₂, hshift₂, hcS₂, -⟩ :=
      Br₂.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    have hac : Λ₁.sep t = (Λ.shift F.T).sep t := by
      rw [hshift₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])]; rfl
    have hac' := hcT₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])
    have hbc : (Λ₂'.shift F.T).sep (t + 1) = (Λ.shift F.T).sep (t + 1) := by
      show F.setup.gAdd (Λ₂'.sep (t + 1 - σ)) F.T = F.setup.gAdd (Λ.sep (t + 1 - σ)) F.T
      rw [hsame₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)]
    have hbc' := hcS₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)
    have hP : ∀ x, Relation.ReflTransGen F.setup.gArc g' x →
        Λ₁.Right x ∧ (F.setup.gRow x ≤ t → (Λ₂'.shift F.T).Right x) := by
      intro x hx
      induction hx with
      | refl =>
        refine ⟨TightSetup.FsLift.right_of_sep_eq Λ Λ₁ hg'Λ ?_, fun h' => by omega⟩
        rw [hsame₁ _ (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega)]
      | @tail x y _ hxy ih =>
        refine ⟨Λ₁.right_closed hS₁ htr₁ (F.fs_cross m₁ S₁) ih.1 hxy, fun hy => ?_⟩
        by_cases hxr : F.setup.gRow x ≤ t
        · exact (Λ₂'.shift F.T).right_closed hS₂ htr₂ (F.fs_cross m₂ S₂) (ih.2 hxr) hxy
        · have hr := F.setup.gArc_row hxy
          exact TightSetup.FsLift.junction Λ₁ (Λ₂'.shift F.T) (Λ.shift F.T) hS₁ hS₂ hSs htr₁ htr₂ htr F.fs_cross t hac
            hac'.1 hac'.2 hbc hbc'.1 hbc'.2 ih.1 (by omega) (by omega) hxy
    have hh₂' : (Λ₂'.shift F.T).Right h := (hP h hg'h).2 (by omega)
    have hh₂ := (TightSetup.FsLift.right_shift Λ₂' F.T h).1 hh₂'
    refine hfin (TightSetup.FsLift.right_of_sep_shift Λ₂' Λ F.T hh₂ ?_)
    rw [hrowT h]
    exact hshift₂ (j - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)
theorem shortArc (hH : ¬ G.IsHamiltonian) : F.coverRowGraph.ShortArc :=
  fun _ hR _ _ hg hgh => ⟨fun hl => F.fs_shortT hH hR hg hgh hl,
    fun hl => F.fs_short2T hH hR hg hgh hl⟩
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 229: GNW.DiscLinkOfDigraph ===
section
open Classical
namespace GNW
namespace DLinkDg
variable {V : Type*}
public noncomputable def nx (R : V → V → Prop) (v : V) : V :=
  if h : ∃ w, R v w then h.choose else v
lemma nx_spec {R : V → V → Prop} {v : V} (h : ∃ w, R v w) : R v (nx R v) := by
  unfold nx; rw [dif_pos h]; exact h.choose_spec
public noncomputable def it (R : V → V → Prop) (a : V) (k : ℕ) : V := (nx R)^[k] a
lemma it_zero (R : V → V → Prop) (a : V) : it R a 0 = a := rfl
lemma it_succ (R : V → V → Prop) (a : V) (k : ℕ) : it R a (k + 1) = nx R (it R a k) :=
  Function.iterate_succ_apply' _ _ _
lemma it_eq {R : V → V → Prop} (hin : ∀ {u v w}, R u w → R v w → u = v)
    {a b : V} (ha : ∀ u, ¬ R u a) (hb : ∀ u, ¬ R u b) {ma mb : ℕ}
    (hla : ∀ j < ma, ∃ w, R (it R a j) w) (hlb : ∀ j < mb, ∃ w, R (it R b j) w) :
    ∀ j k, j ≤ ma → k ≤ mb → it R a j = it R b k → a = b ∧ j = k := by
  intro j
  induction j with
  | zero =>
    intro k _ hk h
    cases k with
    | zero => exact ⟨h, rfl⟩
    | succ k =>
      have hr := nx_spec (hlb k (by omega))
      rw [← it_succ, ← h, it_zero] at hr
      exact absurd hr (ha _)
  | succ j ih =>
    intro k hj hk h
    cases k with
    | zero =>
      have hr := nx_spec (hla j (by omega))
      rw [← it_succ, h, it_zero] at hr
      exact absurd hr (hb _)
    | succ k =>
      have hra := nx_spec (hla j (by omega))
      have hrb := nx_spec (hlb k (by omega))
      rw [← it_succ] at hra hrb
      rw [h] at hra
      obtain ⟨hab, hjk⟩ := ih k (by omega) (by omega) (hin hra hrb)
      exact ⟨hab, by omega⟩
lemma it_mem {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v) {a : V}
    (ha : a ∈ G.verts) : ∀ k, (∀ j < k, ∃ w, R (it R a j) w) → it R a k ∈ G.verts
  | 0, _ => ha
  | k + 1, h => by
    rw [it_succ]; exact G.adj_mem' (hadj (nx_spec (h k (by omega))))
lemma it_stop {G : PGraph V} {R : V → V → Prop} (hadj : ∀ {u v}, R u v → G.adj u v)
    (hin : ∀ {u v w}, R u w → R v w → u = v) {a : V} (ha : a ∈ G.verts) (ha0 : ∀ u, ¬ R u a) :
    ∃ m, ¬ ∃ w, R (it R a m) w := by
  by_contra hcon
  push_neg at hcon
  have hinj : Set.InjOn (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ) := by
    intro j _ k _ h
    exact (it_eq (R := R) hin ha0 ha0 (ma := max j k) (mb := max j k) (fun i _ => hcon i)
      (fun i _ => hcon i) j k (le_max_left _ _) (le_max_right _ _) h).2
  have hmaps : Set.MapsTo (it R a) ((Finset.range (G.verts.card + 1) : Finset ℕ) : Set ℕ)
      (G.verts : Set V) := fun k _ => it_mem hadj ha k (fun i _ => hcon i)
  have := Finset.card_le_card_of_injOn (it R a) hmaps hinj
  rw [Finset.card_range] at this
  omega
public noncomputable def walk (R : V → V → Prop) (a : V) (m : ℕ) : List V :=
  (List.range (m + 1)).map (it R a)
lemma walk_head? (R : V → V → Prop) (a : V) (m : ℕ) : (walk R a m).head? = some a := by
  rw [walk, List.range_succ_eq_map, List.map_cons, List.head?_cons, it_zero]
lemma walk_getLast? (R : V → V → Prop) (a : V) (m : ℕ) :
    (walk R a m).getLast? = some (it R a m) := by
  simp [walk, List.range_succ]
lemma walk_chain {R : V → V → Prop} {a : V} {m : ℕ} (hl : ∀ j < m, ∃ w, R (it R a j) w) :
    (walk R a m).IsChain R := by
  rw [walk, List.isChain_map]
  refine (List.isChain_range_succ _ _).2 fun j hj => ?_
  show R (it R a j) (it R a (j + 1))
  rw [it_succ]
  exact nx_spec (hl j hj)
lemma walk_nodup {R : V → V → Prop} {a : V} {m : ℕ}
    (hinj : ∀ j k, j ≤ m → k ≤ m → it R a j = it R a k → j = k) : (walk R a m).Nodup := by
  rw [walk]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj k hk h
  rw [List.mem_range] at hj hk
  exact hinj j k (by omega) (by omega) h
lemma mem_walk {R : V → V → Prop} {a : V} {m : ℕ} {x : V} :
    x ∈ walk R a m ↔ ∃ k ≤ m, it R a k = x := by
  rw [walk, List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by rw [List.mem_range]; omega, rfl⟩
lemma getLast?_of_noOut {R : V → V → Prop} {x : V} (hno : ∀ w, ¬ R x w) :
    ∀ l : List V, l.IsChain R → x ∈ l → l.getLast? = some x := by
  intro l
  induction l with
  | nil => intro _ hx; simp at hx
  | cons a r ih =>
    intro hc hx
    cases r with
    | nil => rw [List.mem_singleton.1 hx]; simp
    | cons b r =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd hc.1 (hno b)
      · exact ih hc.2 hx'
lemma mem_of_transGen {R : V → V → Prop} (hout : ∀ {u v w}, R u v → R u w → v = w) :
    ∀ (l : List V) (a : V), (a :: l).IsChain R → (∀ e ∈ (a :: l).getLast?, ∀ w, ¬ R e w) →
      ∀ y, Relation.TransGen R a y → y ∈ l := by
  intro l
  induction l with
  | nil =>
    intro a _ hlast y hy
    obtain ⟨z, haz, -⟩ := Relation.TransGen.head'_iff.1 hy
    exact absurd haz (hlast a (by simp) z)
  | cons b r ih =>
    intro a hc hlast y hy
    rw [List.isChain_cons_cons] at hc
    obtain ⟨z, haz, hzy⟩ := Relation.TransGen.head'_iff.1 hy
    have hzb : z = b := hout haz hc.1
    subst hzb
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hzy with rfl | h
    · exact List.mem_cons.2 (Or.inl rfl)
    · refine List.mem_cons.2 (Or.inr (ih z hc.2 ?_ y h))
      intro e he
      exact hlast e (by rwa [List.getLast?_cons_cons])
end DLinkDg
namespace PDisc
variable {V : Type*} {n : ℕ}
open DLinkDg
theorem exists_linkage_of_digraph (D : PDisc V n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w) :
    ∃ (Q : Pairing n) (L : D.Linkage Q),
      (∀ i, (∃ w, R (D.t i) w) → (L.path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i))) ∧
      (∀ i, (∃ u, R u (D.t i)) → (L.path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w) ∧
      (∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i) := by
  have tmem : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have tne : ∀ i, D.t i ≠ D.ω := fun i => (D.Γ.adj_ne (D.t_adj i)).symm
  have src_in : ∀ i, (∃ w, R (D.t i) w) → ∀ u, ¬ R u (D.t i) :=
    fun i h u hu => hend i ⟨u, hu⟩ _ h.choose_spec
  have snk_out : ∀ i, (∃ u, R u (D.t i)) → ¬ ∃ w, R (D.t i) w :=
    fun i h ⟨w, hw⟩ => hend i h w hw
  have endpt : ∀ v, (∃ u, R u v) → (¬ ∃ w, R v w) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).1 h1)
  have startpt : ∀ v, (∃ w, R v w) → (¬ ∃ u, R u v) → ∃ j, D.t j = v := by
    intro v h1 h2
    by_contra h
    push_neg at h
    exact h2 ((hbal v h).2 h1)
  have hM : ∀ i, ∃ m, (∃ w, R (D.t i) w) →
      (∀ j < m, ∃ w, R (it R (D.t i) j) w) ∧ ¬ ∃ w, R (it R (D.t i) m) w := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · have hs := it_stop (R := R) hadj hin (tmem i) (src_in i h)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M hM using hM
  have hMpos : ∀ i, (∃ w, R (D.t i) w) → 0 < M i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M i) with h0 | h0
    · exfalso
      have := (hM i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hMin : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (it R (D.t i) (M i)) := by
    intro i h
    refine ⟨it R (D.t i) (M i - 1), ?_⟩
    have hpos := hMpos i h
    have := nx_spec ((hM i h).1 (M i - 1) (by omega))
    rwa [← it_succ, Nat.sub_add_cancel hpos] at this
  have hE : ∀ i, ∃ j, (∃ w, R (D.t i) w) → D.t j = it R (D.t i) (M i) := by
    intro i
    by_cases h : ∃ w, R (D.t i) w
    · obtain ⟨j, hj⟩ := endpt _ (hMin i h) (hM i h).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose E hE using hE
  have E_snk : ∀ i, (∃ w, R (D.t i) w) → ∃ u, R u (D.t (E i)) := by
    intro i h; rw [hE i h]; exact hMin i h
  have E_inj : ∀ i i', (∃ w, R (D.t i) w) → (∃ w, R (D.t i') w) → E i = E i' → i = i' := by
    intro i i' h h' he
    have heq : it R (D.t i) (M i) = it R (D.t i') (M i') := by rw [← hE i h, ← hE i' h', he]
    exact D.t_inj (it_eq (R := R) hin (src_in i h) (src_in i' h') (hM i h).1 (hM i' h').1 _ _
      le_rfl le_rfl
      heq).1
  have hadj' : ∀ {u v}, flip R u v → D.Γ.adj u v := fun h => D.Γ.adj_symm (hadj h)
  have hin' : ∀ {u v w}, flip R u w → flip R v w → u = v := fun h1 h2 => hout h1 h2
  have hM' : ∀ i, ∃ m, (∃ u, R u (D.t i)) →
      (∀ j < m, ∃ w, flip R (it (flip R) (D.t i) j) w) ∧
        ¬ ∃ w, flip R (it (flip R) (D.t i) m) w := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hs := it_stop (R := flip R) hadj' hin' (tmem i) (fun u hu => hend i h u hu)
      exact ⟨Nat.find hs, fun _ => ⟨fun j hj => not_not.1 (Nat.find_min hs hj), Nat.find_spec hs⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M' hM' using hM'
  have hM'pos : ∀ i, (∃ u, R u (D.t i)) → 0 < M' i := by
    intro i h
    rcases Nat.eq_zero_or_pos (M' i) with h0 | h0
    · exfalso
      have := (hM' i h).2
      rw [h0, it_zero] at this
      exact this h
    · exact h0
  have hM'out : ∀ i, (∃ u, R u (D.t i)) → ∃ w, R (it (flip R) (D.t i) (M' i)) w := by
    intro i h
    have hpos := hM'pos i h
    refine ⟨it (flip R) (D.t i) (M' i - 1), ?_⟩
    have := nx_spec ((hM' i h).1 (M' i - 1) (by omega))
    rw [← it_succ, Nat.sub_add_cancel hpos] at this
    exact this
  have hS : ∀ i, ∃ s, (∃ u, R u (D.t i)) → D.t s = it (flip R) (D.t i) (M' i) := by
    intro i
    by_cases h : ∃ u, R u (D.t i)
    · have hno : ¬ ∃ u, R u (it (flip R) (D.t i) (M' i)) := (hM' i h).2
      obtain ⟨s, hs⟩ := startpt _ (hM'out i h) hno
      exact ⟨s, fun _ => hs⟩
    · exact ⟨i, fun h' => absurd h' h⟩
  choose S hS using hS
  have S_src : ∀ j, (∃ u, R u (D.t j)) → ∃ w, R (D.t (S j)) w := by
    intro j h; rw [hS j h]; exact hM'out j h
  have hback : ∀ j, (∃ u, R u (D.t j)) → ∀ k, k ≤ M' j →
      it R (D.t (S j)) k = it (flip R) (D.t j) (M' j - k) := by
    intro j h k
    induction k with
    | zero => intro _; rw [it_zero, Nat.sub_zero]; exact hS j h
    | succ k ih =>
      intro hk
      rw [it_succ, ih (by omega)]
      have hr := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at hr
      have hr' : R (it (flip R) (D.t j) (M' j - k)) (it (flip R) (D.t j) (M' j - (k + 1))) := hr
      exact hout (nx_spec ⟨_, hr'⟩) hr'
  have S_E : ∀ j, (∃ u, R u (D.t j)) → E (S j) = j := by
    intro j h
    have hsrc := S_src j h
    have hlive : ∀ k < M' j, ∃ w, R (it R (D.t (S j)) k) w := by
      intro k hk
      rw [hback j h k hk.le]
      have := nx_spec ((hM' j h).1 (M' j - (k + 1)) (by omega))
      rw [← it_succ, show M' j - (k + 1) + 1 = M' j - k by omega] at this
      exact ⟨it (flip R) (D.t j) (M' j - (k + 1)), this⟩
    have hstopj : ¬ ∃ w, R (it R (D.t (S j)) (M' j)) w := by
      rw [hback j h _ le_rfl, Nat.sub_self, it_zero]; exact snk_out j h
    have hMeq : M (S j) = M' j := by
      rcases lt_trichotomy (M (S j)) (M' j) with hlt | heq | hgt
      · exact absurd (hlive _ hlt) (hM (S j) hsrc).2
      · exact heq
      · exact absurd ((hM (S j) hsrc).1 _ hgt) hstopj
    apply D.t_inj
    rw [hE (S j) hsrc, hMeq, hback j h _ le_rfl, Nat.sub_self, it_zero]
  have ES : ∀ i, (∃ w, R (D.t i) w) → S (E i) = i := by
    intro i h
    have hs := E_snk i h
    exact E_inj _ _ (S_src _ hs) h (S_E _ hs)
  obtain ⟨πQ, hπs, hπk, hπo⟩ : ∃ f : Fin n → Fin n, (∀ i, (∃ w, R (D.t i) w) → f i = E i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) → f i = S i) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → f i = i) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then E i else if (∃ u, R u (D.t i)) then S i else i,
      ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have hinv : ∀ i, πQ (πQ i) = i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hπs i h1]
      have hs := E_snk i h1
      rw [hπk _ (snk_out _ hs) hs, ES i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hπs _ (S_src i h2), S_E i h2]
      · rw [hπo i h1 h2, hπo i h1 h2]
  obtain ⟨Q, hQ⟩ : ∃ Q : Pairing n, ∀ i, Q.π i = πQ i := ⟨⟨πQ, hinv⟩, fun _ => rfl⟩
  obtain ⟨path, hps, hpk, hpo⟩ : ∃ p : Fin n → List V,
      (∀ i, (∃ w, R (D.t i) w) → p i = walk R (D.t i) (M i)) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (∃ u, R u (D.t i)) →
        p i = (walk R (D.t (S i)) (M (S i))).reverse) ∧
      (∀ i, (¬ ∃ w, R (D.t i) w) → (¬ ∃ u, R u (D.t i)) → p i = [D.t i]) := by
    refine ⟨fun i => if (∃ w, R (D.t i) w) then walk R (D.t i) (M i) else
      if (∃ u, R u (D.t i)) then (walk R (D.t (S i)) (M (S i))).reverse else [D.t i], ?_, ?_, ?_⟩
    · intro i h; simp [h]
    · intro i h1 h2; simp [h1, h2]
    · intro i h1 h2; simp [h1, h2]
  have W_path : ∀ s, (∃ w, R (D.t s) w) →
      D.Γ.IsPathFT (walk R (D.t s) (M s)) (D.t s) (D.t (E s)) := by
    intro s h
    have hl := (hM s h).1
    refine ⟨⟨?_, ?_, ?_, ?_⟩, walk_head? _ _ _, ?_⟩
    · intro he
      have := walk_head? R (D.t s) (M s)
      rw [he] at this
      simp at this
    · exact (walk_chain hl).imp fun _ _ h => hadj h
    · exact walk_nodup fun j k hj hk he =>
        (it_eq (R := R) hin (src_in s h) (src_in s h) hl hl j k hj hk he).2
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_walk.1 hx
      exact it_mem (R := R) hadj (tmem s) k (fun j hj => hl j (by omega))
    · rw [walk_getLast?, hE s h]
  have W_avoid : ∀ s, (∃ w, R (D.t s) w) → D.ω ∉ walk R (D.t s) (M s) := by
    intro s h hω'
    obtain ⟨k, hk, hkx⟩ := mem_walk.1 hω'
    cases k with
    | zero => rw [it_zero] at hkx; exact tne s hkx
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, hkx] at this
      exact hω _ this
  have W_meet : ∀ s s', (∃ w, R (D.t s) w) → (∃ w, R (D.t s') w) → ∀ k k', k ≤ M s → k' ≤ M s' →
      it R (D.t s) k = it R (D.t s') k' → s = s' := fun s s' h h' k k' hk hk' he =>
    D.t_inj (it_eq (R := R) hin (src_in s h) (src_in s' h') (hM s h).1 (hM s' h').1 k k' hk hk' he).1
  have W_iso : ∀ s j, (∃ w, R (D.t s) w) → (¬ ∃ w, R (D.t j) w) → (¬ ∃ u, R u (D.t j)) →
      ∀ k ≤ M s, it R (D.t s) k ≠ D.t j := by
    intro s j h hj1 hj2 k hk he
    cases k with
    | zero =>
      rw [it_zero] at he
      obtain rfl := D.t_inj he
      exact hj1 h
    | succ k =>
      have := nx_spec ((hM s h).1 k (by omega))
      rw [← it_succ, he] at this
      exact hj2 ⟨_, this⟩
  have hmem : ∀ i x, x ∈ path i →
      (∃ s, (∃ w, R (D.t s) w) ∧ (s = i ∨ s = πQ i) ∧ ∃ k ≤ M s, it R (D.t s) k = x) ∨
      ((¬ ∃ w, R (D.t i) w) ∧ (¬ ∃ u, R u (D.t i)) ∧ x = D.t i) := by
    intro i x hx
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1] at hx
      exact Or.inl ⟨i, h1, Or.inl rfl, mem_walk.1 hx⟩
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse] at hx
        exact Or.inl ⟨S i, S_src i h2, Or.inr (hπk i h1 h2).symm, mem_walk.1 hx⟩
      · rw [hpo i h1 h2, List.mem_singleton] at hx
        exact Or.inr ⟨h1, h2, hx⟩
  have f1 : ∀ i, D.Γ.IsPathFT (path i) (D.t i) (D.t (Q.π i)) := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1, hπs i h1]; exact W_path i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, hπk i h1 h2]
        have := (W_path (S i) (S_src i h2)).reverse
        rwa [S_E i h2] at this
      · rw [hpo i h1 h2, hπo i h1 h2]
        exact PGraph.isPathFT_singleton (tmem i)
  have f2 : ∀ i, path (Q.π i) = (path i).reverse := by
    intro i
    rw [hQ]
    by_cases h1 : ∃ w, R (D.t i) w
    · have hs := E_snk i h1
      rw [hπs i h1, hpk _ (snk_out _ hs) hs, ES i h1, hps i h1]
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hπk i h1 h2, hps _ (S_src i h2), hpk i h1 h2, List.reverse_reverse]
      · rw [hπo i h1 h2, hpo i h1 h2, List.reverse_singleton]
  have f3 : ∀ i, D.ω ∉ path i := by
    intro i
    by_cases h1 : ∃ w, R (D.t i) w
    · rw [hps i h1]; exact W_avoid i h1
    · by_cases h2 : ∃ u, R u (D.t i)
      · rw [hpk i h1 h2, List.mem_reverse]; exact W_avoid _ (S_src i h2)
      · rw [hpo i h1 h2, List.mem_singleton]; exact (tne i).symm
  have f4 : ∀ i j, j ≠ i → j ≠ Q.π i → List.Disjoint (path i) (path j) := by
    intro i j hji hjπ
    rw [hQ] at hjπ
    intro x hxi hxj
    rcases hmem i x hxi with ⟨s, hs, hsi, k, hk, hkx⟩ | ⟨hi1, hi2, hxi'⟩ <;>
      rcases hmem j x hxj with ⟨s', hs', hsj, k', hk', hkx'⟩ | ⟨hj1, hj2, hxj'⟩
    · have hss := W_meet s s' hs hs' k k' hk hk' (hkx.trans hkx'.symm)
      rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj
      · exact hji (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = i := hsj.symm.trans (hss.symm.trans hsi)
        apply hjπ
        rw [← e, hinv]
      · exact hjπ (hsj.symm.trans (hss.symm.trans hsi))
      · have e : πQ j = πQ i := hsj.symm.trans (hss.symm.trans hsi)
        apply hji
        have e2 := congrArg πQ e
        rwa [hinv, hinv] at e2
    · exact W_iso s j hs hj1 hj2 k hk (hkx.trans hxj')
    · exact W_iso s' i hs' hi1 hi2 k' hk' (hkx'.trans hxi')
    · exact hji (D.t_inj (hxj'.symm.trans hxi'))
  have c1 : ∀ i, (∃ w, R (D.t i) w) → (path i).IsChain R ∧ ∃ u, R u (D.t (Q.π i)) := by
    intro i h1
    rw [hQ, hps i h1, hπs i h1]
    exact ⟨walk_chain (hM i h1).1, E_snk i h1⟩
  have c2 : ∀ i, (∃ u, R u (D.t i)) → (path i).reverse.IsChain R ∧ ∃ w, R (D.t (Q.π i)) w := by
    intro i h2
    have h1 : ¬ ∃ w, R (D.t i) w := snk_out i h2
    rw [hQ, hpk i h1 h2, hπk i h1 h2, List.reverse_reverse]
    exact ⟨walk_chain (hM _ (S_src i h2)).1, S_src i h2⟩
  have c3 : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → Q.π i = i := by
    intro i h1 h2
    rw [hQ]
    exact hπo i (fun ⟨w, hw⟩ => h1 w hw) (fun ⟨u, hu⟩ => h2 u hu)
  exact ⟨Q, ⟨path, f1, f2, f3, f4⟩, c1, c2, c3⟩
public def _milestoneProp_7 : Prop := ∀ {V : Type} {n : ℕ} (D : PDisc V n) (P : Pairing n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    (hpair : ∀ i, (∃ w, R (D.t i) w) → Relation.TransGen R (D.t i) (D.t (P.π i)))
    (hfix : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → P.π i = i), ∃ L : D.Linkage P, ∀ i, (L.path i).IsChain R ∨ (L.path i).reverse.IsChain R
end PDisc
end GNW
end

-- === MOD 230: GNW.TorusFiveDiscWFlip ===
section
namespace GNW.FiveFlip
variable {V : Type*}
public def flipR (E : V → V → Prop) (u v : ℕ → V) (t : ℕ) (a b : V) : Prop :=
  (E a b ∧ ∀ j < t, a ≠ u j) ∨ ∃ j < t, a = u (j + 1) ∧ b = v j ∧ u (j + 1) ≠ v j
variable {E : V → V → Prop} {u v : ℕ → V} {t : ℕ}
  (hout : ∀ a b c, E a b → E a c → b = c)
  (hin : ∀ a b c, E a c → E b c → a = b)
  (hE : ∀ j ≤ t, E (u j) (v j))
  (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
include hin hE hu in
lemma v_inj {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (h : v i = v j) : i = j :=
  hu i hi j hj (hin _ _ _ (hE i hi) (h ▸ hE j hj))
include hout hin hE hu in
lemma flip_in_iff (c : V) :
    (∃ x, flipR E u v t x c) ↔ (∃ x, E x c) ∧ ¬ ∃ j < t, c = v j ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨x, ⟨hxc, hx⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨x, hxc⟩, ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact hx j hj (hin _ _ _ hxc (hE j hj.le))
    · refine ⟨⟨u j, hE j hj.le⟩, ?_⟩
      rintro ⟨j', hj', he, hl⟩
      have := v_inj hin hE hu hj.le hj'.le he
      subst this
      exact hne hl
  · rintro ⟨⟨x, hxc⟩, hnl⟩
    by_cases hx : ∀ j < t, x ≠ u j
    · exact ⟨x, Or.inl ⟨hxc, hx⟩⟩
    · push_neg at hx
      obtain ⟨j, hj, rfl⟩ := hx
      have hc : c = v j := hout _ _ _ hxc (hE j hj.le)
      subst hc
      exact ⟨u (j + 1), Or.inr ⟨j, hj, rfl, rfl, fun h => hnl ⟨j, hj, rfl, h⟩⟩⟩
include hE hu in
lemma flip_out_iff (ht : 1 ≤ t) (a : V) :
    (∃ w, flipR E u v t a w) ↔
      (∃ w, E a w) ∧ a ≠ u 0 ∧ ¬ ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
  constructor
  · rintro ⟨w, ⟨haw, ha⟩ | ⟨j, hj, rfl, rfl, hne⟩⟩
    · refine ⟨⟨w, haw⟩, ha 0 (by omega), ?_⟩
      rintro ⟨j, hj, rfl, -⟩
      exact ha (j + 1) hj rfl
    · refine ⟨⟨v (j + 1), hE (j + 1) (by omega)⟩, fun h => ?_, ?_⟩
      · have := hu (j + 1) (by omega) 0 (by omega) h
        omega
      · rintro ⟨j', hj', he, hl⟩
        have := hu (j + 1) (by omega) (j' + 1) (by omega) he
        have hjj : j = j' := by omega
        subst hjj
        exact hne hl
  · rintro ⟨⟨w, haw⟩, ha0, hnl⟩
    by_cases ha : ∀ j < t, a ≠ u j
    · exact ⟨w, Or.inl ⟨haw, ha⟩⟩
    · push_neg at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have hi0 : i ≠ 0 := fun h => ha0 (by rw [h])
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact ⟨v j, Or.inr ⟨j, by omega, rfl, rfl, fun h => hnl ⟨j, hi, rfl, h⟩⟩⟩
include hout hin hE hu in
lemma flip_in_unique {a b c : V} (ha : flipR E u v t a c) (hb : flipR E u v t b c) : a = b := by
  rcases ha with ⟨hac, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hb with ⟨hbc, hb⟩ | ⟨j', hj', rfl, hc, -⟩
  · exact hin _ _ _ hac hbc
  · exact absurd (hin _ _ _ hac (hc ▸ hE j' hj'.le)) (ha j' hj')
  · exact absurd (hin _ _ _ hbc (hE j hj.le)) (hb j hj)
  · rw [v_inj hin hE hu hj.le hj'.le hc]
include hout hE hu in
lemma flip_out_unique {a b c : V} (hb : flipR E u v t a b) (hc : flipR E u v t a c) :
    b = c ∨ (a = u t ∧ ((b = v t ∧ c = v (t - 1)) ∨ (b = v (t - 1) ∧ c = v t))) := by
  rcases hb with ⟨hab, ha⟩ | ⟨j, hj, rfl, rfl, -⟩ <;>
    rcases hc with ⟨hac, ha'⟩ | ⟨j', hj', he, rfl, -⟩
  · exact Or.inl (hout _ _ _ hab hac)
  · have ht : j' + 1 = t := by
      by_contra hne
      exact ha (j' + 1) (by omega) he
    subst ht
    exact Or.inr ⟨he, Or.inl ⟨hout _ _ _ hab (he ▸ hE (j' + 1) le_rfl), by simp⟩⟩
  · have ht : j + 1 = t := by
      by_contra hne
      exact ha' (j + 1) (by omega) rfl
    subst ht
    exact Or.inr ⟨rfl, Or.inr ⟨by simp, hout _ _ _ hac (hE (j + 1) le_rfl)⟩⟩
  · have := hu (j + 1) (by omega) (j' + 1) (by omega) he
    have hjj : j = j' := by omega
    subst hjj
    exact Or.inl rfl
include hout hin hE hu in
lemma flip_bal (ht : 1 ≤ t) {a : V} (ha0 : a ≠ u 0) (hat : a ≠ u t)
    (hbal : (∃ x, E x a) ↔ ∃ w, E a w) :
    (∃ x, flipR E u v t x a) ↔ ∃ w, flipR E u v t a w := by
  rw [flip_in_iff hout hin hE hu, flip_out_iff hE hu ht, hbal]
  have hL : (∃ j < t, a = v j ∧ u (j + 1) = v j) ↔
      ∃ j, j + 1 < t ∧ a = u (j + 1) ∧ u (j + 1) = v j := by
    constructor
    · rintro ⟨j, hj, rfl, hl⟩
      refine ⟨j, ?_, hl.symm, hl⟩
      by_contra h
      have : j + 1 = t := by omega
      subst this
      exact hat hl.symm
    · rintro ⟨j, hj, rfl, hl⟩
      exact ⟨j, by omega, hl, hl⟩
  rw [hL]
  tauto
include hout hin hE hu in
lemma flip_end (ht : 1 ≤ t) {c : V} (hend : (∃ x, E x c) → ∀ w, ¬ E c w)
    (hc : ∃ x, flipR E u v t x c) (w : V) : ¬ flipR E u v t c w := by
  intro hcw
  have h1 := ((flip_in_iff hout hin hE hu c).1 hc).1
  have h2 := ((flip_out_iff hE hu ht c).1 ⟨w, hcw⟩).1
  obtain ⟨w', hw'⟩ := h2
  exact hend h1 w' hw'
include hout hin hE hu in
lemma flip_u0 (ht : 1 ≤ t) (hx : ∀ x, ¬ E x (u 0)) :
    (∀ w, ¬ flipR E u v t (u 0) w) ∧ ∀ x, ¬ flipR E u v t x (u 0) := by
  refine ⟨fun w hw => ((flip_out_iff hE hu ht (u 0)).1 ⟨w, hw⟩).2.1 rfl, fun x hx' => ?_⟩
  obtain ⟨⟨y, hy⟩, -⟩ := (flip_in_iff hout hin hE hu (u 0)).1 ⟨x, hx'⟩
  exact hx y hy
include hout hin hE hu in
lemma flip_ut (ht : 1 ≤ t) (hy : ∀ x, ¬ E x (u t)) :
    (∀ x, ¬ flipR E u v t x (u t)) ∧ flipR E u v t (u t) (v t) ∧
      flipR E u v t (u t) (v (t - 1)) ∧ v t ≠ v (t - 1) ∧
      ∀ w, flipR E u v t (u t) w → w = v t ∨ w = v (t - 1) := by
  have hne_u : ∀ j < t, u t ≠ u j := fun j hj h => by
    have := hu t le_rfl j hj.le h
    omega
  have hloop : u (t - 1 + 1) ≠ v (t - 1) := by
    rw [show t - 1 + 1 = t by omega]
    intro h
    exact hy (u (t - 1)) (h ▸ hE (t - 1) (by omega))
  have h1 : flipR E u v t (u t) (v t) := Or.inl ⟨hE t le_rfl, hne_u⟩
  have h2 : flipR E u v t (u t) (v (t - 1)) :=
    Or.inr ⟨t - 1, by omega, by rw [show t - 1 + 1 = t by omega], rfl, hloop⟩
  refine ⟨fun x hx => ?_, h1, h2, fun h => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨y, hy'⟩, -⟩ := (flip_in_iff hout hin hE hu (u t)).1 ⟨x, hx⟩
    exact hy y hy'
  · have := v_inj hin hE hu le_rfl (by omega) h
    omega
  · rcases flip_out_unique hout hE hu hw h1 with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact Or.inl h
    · rcases flip_out_unique hout hE hu hw h2 with h' | ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩
      · exact Or.inr h'
      · exact Or.inl h'
      · exact Or.inr h'
    · exact Or.inr h
end GNW.FiveFlip
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := GNW.PDisc._milestoneProp_7

def H2 : Prop := GNW.PDisc._milestoneProp_7 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
