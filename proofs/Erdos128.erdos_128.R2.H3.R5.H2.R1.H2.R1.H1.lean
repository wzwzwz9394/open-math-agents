import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H2_R1
import Mathlib

-- Credit: @Brian-Otten

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H1
-- Paired cube data: @damred https://github.com/lefttosolve2/open-math-agents/pull/367441
-- Source: https://www.erdosproblems.com/128
-- Reuse the edge-box argument from @Brian-Otten,
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376543
-- Keep the two vertices of the last cell separate. Each sees only one of
-- the two directions of the third pair. The two middle tests use this
-- to combine an inner selection with extra vertices in that cell.

namespace CubeCorner
open Finset SimpleGraph
open scoped Classical

private def group (i : Fin 15) : Fin 11 :=
  ((#[10,4,5,6,7,8,9,0,1,0,2,0,1,0,3] : Array (Fin 11))[i.val]?).getD 0

private def dir (i j : Fin 11) : Bool :=
  match i.val with
  | 4 => j == 5 || j == 0
  | 5 => j == 1 || j == 2 || j == 3
  | 6 => j == 7 || j == 0 || j == 1
  | 7 => j == 0 || j == 2 || j == 3
  | 8 => j == 9 || j == 0 || j == 1 || j == 2
  | 9 => j == 0 || j == 1 || j == 3
  | 10 => decide (j.val < 4)
  | _ => false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem covers : ∀ i j : Fin 15,
    (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] :
      Array ℕ)[i.val]?).getD 0).testBit j.val = true →
    dir (group i) (group j) = true ∨ dir (group j) (group i) = true := by
  decide +kernel

private def cost (x y z t a b c e f k o : ℕ) :=
  a * (b+x) + b * (y+z+t) + c * (e+x+y) + e * (x+z+t) + f*k +
    f*(x+y+z) + k*(x+y+t) + o*(x+y+z+t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem bill (u : Fin 11 → ℕ) :
    (∑ i, ∑ j, if dir i j then u i * u j else 0) =
      cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10) := by
  simp [Fin.sum_univ_succ, dir, cost]
  ring

-- Any chosen subpopulations of sufficient total size are valid candidates.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem test {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : ∀ x y, G.Adj x y → dir (p x) (p y) = true ∨ dir (p y) (p x) = true)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2)
    (u : Fin 11 → ℕ) (hu : ∀ i, u i ≤ (univ.filter fun v => p v = i).card)
    (hs : Fintype.card V / 2 ≤ ∑ i, u i) :
    (Fintype.card V)^2 < 50 * cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (u 6) (u 7) (u 8) (u 9) (u 10) := by
  classical
  choose B hB hsize using fun i => exists_subset_card_eq (hu i)
  have col {i : Fin 11} {x : V} (h : x ∈ B i) : p x = i :=
    (mem_filter.mp (hB i h)).2
  have hd : (↑(univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy => hij ((col hx).symm.trans (col hy))
  have hs' : Fintype.card V / 2 ≤ (univ.biUnion B).card := by
    rw [card_biUnion hd]
    simpa only [hsize] using hs
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq hs'
  have tagged (v : ↥(T : Set V)) : v.val ∈ B (p v.val) := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (ht v.property)
    rwa [col hi]
  let box := fun i j : Fin 11 =>
    if dir i j then (B i ×ˢ B j).image (fun xy => s(xy.1,xy.2)) else ∅
  let L : Finset (Sym2 V) := univ.biUnion fun i => univ.biUnion (box i)
  have inL (v w : ↥(T : Set V)) (h : dir (p v.val) (p w.val) = true) :
      s(v.val,w.val) ∈ L := by
    refine mem_biUnion.mpr ⟨p v.val, mem_univ _, mem_biUnion.mpr ⟨p w.val, mem_univ _, ?_⟩⟩
    simp only [box, h, if_true]
    exact mem_image.mpr ⟨(v.val,w.val), mem_product.mpr ⟨tagged v, tagged w⟩, rfl⟩
  let emb := Sym2.map (fun v : ↥(T : Set V) => v.val)
  have hin : emb '' (G.induce (T : Set V)).edgeSet ⊆ (L : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ v w =>
      change s(v.val,w.val) ∈ L
      rcases hp v.val w.val he with h | h
      · exact inL v w h
      · rw [Sym2.eq_swap]
        exact inL w v h
  have le : (G.induce (T : Set V)).edgeSet.ncard ≤ L.card := by
    have h := Set.ncard_le_ncard hin
    rw [Set.ncard_image_of_injective _ (show Function.Injective emb from
      Sym2.map.injective Subtype.val_injective), Set.ncard_coe_finset] at h
    exact h
  have budget : L.card ≤ ∑ i, ∑ j, if dir i j then u i * u j else 0 := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ =>
      card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
    dsimp only [box]
    split
    · exact card_image_le.trans (by rw [card_product, hsize, hsize])
    · simp
  rw [bill] at budget
  by_contra! h
  exact bad ⟨T, ht', (Nat.mul_le_mul_left 50 (le.trans budget)).trans h⟩

-- Two factors of controlled weighted sum.
private lemma product_bound {n a b : ℕ} (h : 5*(2*a+b) ≤ 2*n) :
    50*a*b ≤ n^2 := by
  have hh := Nat.mul_le_mul h h
  zify at hh ⊢
  linarith only [hh, sq_nonneg (2*(a:ℤ)-b)]

-- Distribute a total of p vertices among the three smaller directions.
-- Cyclically permuting the counts gives an exact average, even if 3 ∤ p.
set_option maxHeartbeats 1500000 in
private lemma triples {n p a b c e f k : ℕ}
    (kb : k ≤ b) (ke : k ≤ e) (kp : p ≤ 3*k)
    (pn : 5*p ≤ n) (size : 2*(a+c+f+p) ≤ n)
    (h : ∀ i j l : ℕ, i ≤ b → j ≤ e → l ≤ k → p ≤ i+j+l →
      n^2 < 50*(a*i+c*j+f*l)) : False := by
  let i := p/3
  let j := (p+1)/3
  let l := p-i-j
  have hi : i ≤ k := by unfold i; omega
  have hj : j ≤ k := by unfold j; omega
  have hl : l ≤ k := by unfold l j i; omega
  have eq : p = i+j+l := by unfold l j i; omega
  have ha := h i j l (hi.trans kb) (hj.trans ke) hl (by omega)
  have hc := h j l i (hj.trans kb) (hl.trans ke) hi (by omega)
  have hf := h l i j (hl.trans kb) (hi.trans ke) hj (by omega)
  have mid : 3*n^2 < 50*p*(a+c+f) := by
    linarith only [ha, hc, hf, congrArg (fun u => u*(a+c+f)) eq]
  have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
    have h₀ : 10*p ≤ 3*n := by omega
    zify at h₀ pn ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
  linarith only [mid, sub, Nat.mul_le_mul_left p size]

-- When a full selection from the third direction is preferable, average
-- two choices for the rest. The second estimate averages two linear
-- upper bounds so that the resulting quadratic has a double root.
set_option maxHeartbeats 1500000 in
private lemma doubles {n q a c f k o : ℕ}
    (hk : 2*k ≤ q) (size : 2*(a+c+f+k+o+q) ≤ n)
    (branch : 10*q ≤ n ∨ (q ≤ f+o ∧ 5*(q+k) ≤ n))
    (h₁ : n^2 < 50*(a*q+f*k)) (h₂ : n^2 < 50*(c*q+f*k)) : False := by
  rcases branch with h | ⟨h, p⟩
  · have sub : 25*n*q ≤ 2*n^2+50*q^2 := by
      have h₀ : 5*q ≤ 2*n := by omega
      zify at h₀ h ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]
    linarith only [h₁, h₂, sub, Nat.mul_le_mul_left q size,
      Nat.mul_le_mul_left f hk, Nat.zero_le (q*o), Nat.zero_le (q*k)]
  · have ext : 2*(f+o)*k + q*q ≤ q*(f+o)+2*q*k := by
      zify at h hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hk)]
    have bound : 100*(a*q+c*q+2*f*k)+225*q^2 ≤ 60*n*q := by
      linarith only [ext, Nat.mul_le_mul_left q size, Nat.mul_le_mul_left q p,
        Nat.mul_le_mul_left q hk, Nat.zero_le (o*k)]
    zify at bound h₁ h₂
    linarith only [bound, h₁, h₂, sq_nonneg (15*(q:ℤ)-2*n)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma impossible (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (ke : k ≤ e)
    (wall : 2*(x+y+z+t+e) ≤ n) (corner : 2*(x+y+b+e) ≤ n)
    (demand : ∀ X Y Z T A B C E F K O : ℕ,
      X ≤ x ∧ Y ≤ y ∧ Z ≤ z ∧ T ≤ t ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ E ≤ e ∧
        F ≤ f ∧ K ≤ k ∧ O ≤ o →
      n/2 ≤ X+Y+Z+T+A+B+C+E+F+K+O →
      n^2 < 50 * cost X Y Z T A B C E F K O) : False := by
  let D := n - n/2 - (x+y+z+t)
  have eqD : x+y+z+t+D+n/2 = n := by unfold D; omega
  have ed : e ≤ D := by omega
  -- If both first directions cover the deficit, testing all outer
  -- vertices with either of them forces the deficit above n/10.
  have large (hb : D ≤ b) : n < 10*D := by
    let d := n/2 - (x+y+z+t)
    have hd : x+y+z+t+d = n/2 := by unfold d; omega
    have h₁ := demand x y z t d 0 0 0 0 0 0 (by omega) (by omega)
    have h₂ := demand x y z t 0 d 0 0 0 0 0 (by omega) (by omega)
    simp [cost] at h₁ h₂
    by_contra! h
    have hk : 10*d ≤ n := by omega
    have sub : 25*n*d ≤ 2*n^2+50*d^2 := by
      have h₀ : 5*d ≤ 2*n := by omega
      zify at h₀ hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr hk)]
    linarith only [h₁, h₂, sub, Nat.mul_le_mul_left d
      (show 2*(x+y+z+t+d) ≤ n by omega)]
  have deficit : a+c+f+o < n/2 := by
    by_contra! h
    have hh := demand 0 0 0 0 a 0 c 0 f 0 o (by omega) (by omega)
    simp [cost] at hh
  let p := n/2-(a+c+f+o)
  have ep : a+c+f+o+p = n/2 := by unfold p; omega
  have sp : p+D = b+e+k := by omega
  have inner (i j l : ℕ) (ib : i ≤ b) (je : j ≤ e) (lk : l ≤ k) (sz : p ≤ i+j+l) :
      n^2 < 50*(a*i+c*j+f*l) := by
    have h := demand 0 0 0 0 a i c j f l o (by omega) (by omega)
    simpa [cost] using h
  have pn : 5*p ≤ n := by
    by_cases h : n < 10*D
    · omega
    · have hb : b < D := by by_contra! hb; exact h (large hb)
      omega
  by_cases pk : p ≤ 3*k
  · exact triples (ke.trans eb) ke pk pn (by omega) inner
  let q := p-k
  have eq : q+k = p := by unfold q; omega
  have qk : 2*k ≤ q := by omega
  have qt : q ≤ z+t := by omega
  have low (qe : q ≤ e) (hbr : 10*q ≤ n ∨ (q ≤ f+o ∧ 5*(q+k) ≤ n)) : False := by
    have h₁ := inner q 0 k (qe.trans eb) (Nat.zero_le _) le_rfl (by omega)
    have h₂ := inner 0 q k (Nat.zero_le _) qe le_rfl (by omega)
    simp only [mul_zero, zero_add, add_zero] at h₁ h₂
    exact doubles qk (by omega) hbr h₁ h₂
  by_cases sm : 10*D ≤ n
  · have hb : b < D := by by_contra! hb; exact (not_lt.mpr sm) (large hb)
    exact low (by omega) (.inl (by omega))
  -- A vertex in the last cell sees only one member of the third pair.
  -- With at most q such vertices required, the cost is bounded in a
  -- single expression, independently of their distribution in the cell.
  have mixed (r j : ℕ) (jr : j ≤ e) (hj : r+j = q) :
      n^2 < 50 * (c*j + f*k + (j+f+o)*r) := by
    let Z := min z r
    let T := r-Z
    have hr : Z+T = r := by unfold T Z; omega
    have hh := demand 0 0 Z T a 0 c j f k o (by unfold T Z; omega) (by omega)
    simp [cost] at hh
    linarith only [hh, Nat.mul_le_mul_right T kf, congrArg (fun u => (j+f+o)*u) hr]
  by_cases r : f+o ≤ q
  · have h := mixed q 0 (Nat.zero_le _) (by omega)
    have z₀ := product_bound (n := n) (a := f+o) (b := q+k) (by omega)
    linarith only [h, z₀, Nat.zero_le (o*k)]
  by_cases qe : q ≤ e
  · exact low qe (.inr ⟨by omega, by omega⟩)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show e ≤ q by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ce
  have h := mixed u e le_rfl (by omega)
  have z₀ := product_bound (n := n) (a := q) (b := f+o+k+v) (by omega)
  have cross : e*q+k*(f+o) ≤ e*(f+o)+k*q := by
    have le : q ≤ f+o := by omega
    zify at ke le ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ke)]
  linarith only [h, z₀, cross, Nat.zero_le (o*k), Nat.zero_le (u*v),
    congrArg (fun s => s*(e+f+o)) hu, congrArg (fun s => s*v) hu,
    congrArg (fun s => s*e) hv]

end CubeCorner
open CubeCorner

open Finset SimpleGraph

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G g hm w grp z q hs h143 h167
  let p := fun x => CubeCorner.group (g x)
  let v := fun i : Fin 11 => (univ.filter fun x => p x = i).card
  have hp : ∀ x y, G.Adj x y → dir (p x) (p y) = true ∨ dir (p y) (p x) = true :=
    fun x y h => covers (g x) (g y) (hm x y h)
  have hw (i : Fin 15) : w i = ((univ.filter fun x => g x = i).card : ℝ) := by
    unfold w
    rw [← sum_filter]
    simp
  have hv (i : Fin 11) :
      (v i : ℝ) = ∑ j : Fin 15, if CubeCorner.group j = i then w j else 0 := by
    rw [← sum_filter]
    simp_rw [hw]
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp [v, p]

  have hX : z 0 + z 2 = (v 0 : ℝ) := by
    have ids : ∀ j, CubeCorner.group j = 0 ↔ grp j = 0 ∨ grp j = 2 := by
      unfold grp
      decide +kernel
    rw [hv]
    unfold z
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : grp j = 0
    · simp [ids, h]
    · simp [ids, h]
  have hY : z 1 = (v 1 : ℝ) := by
    have ids : ∀ j, CubeCorner.group j = 1 ↔ grp j = 1 := by
      unfold grp
      decide +kernel
    rw [hv]
    simp only [z, ids]
  have hT : z 3 = (v 2 : ℝ) + v 3 := by
    have ids : ∀ j, grp j = 3 ↔ CubeCorner.group j = 2 ∨ CubeCorner.group j = 3 := by
      unfold grp
      decide +kernel
    rw [hv, hv]
    unfold z
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : CubeCorner.group j = 2
    · simp [ids, h]
    · simp [ids, h]
  have hz (i : Fin 11) (hi : 4 ≤ i.val) : z i = (v i : ℝ) := by
    have ids : ∀ i : Fin 11, 4 ≤ i.val → ∀ j, CubeCorner.group j = i ↔ grp j = i := by
      unfold grp
      decide +kernel
    rw [hv]
    simp only [z, ids i hi]
  have sorted : (v 4 : ℝ) = w 1 ∧ (v 5 : ℝ) = w 2 ∧ (v 6 : ℝ) = w 3 ∧
      (v 7 : ℝ) = w 4 ∧ (v 8 : ℝ) = w 5 ∧ (v 9 : ℝ) = w 6 := by
    have ha : ∀ j, CubeCorner.group j = 4 ↔ j = 1 := by decide +kernel
    have hb : ∀ j, CubeCorner.group j = 5 ↔ j = 2 := by decide +kernel
    have hc : ∀ j, CubeCorner.group j = 6 ↔ j = 3 := by decide +kernel
    have he : ∀ j, CubeCorner.group j = 7 ↔ j = 4 := by decide +kernel
    have hf : ∀ j, CubeCorner.group j = 8 ↔ j = 5 := by decide +kernel
    have hk : ∀ j, CubeCorner.group j = 9 ↔ j = 6 := by decide +kernel
    simp [hv, ha, hb, hc, he, hf, hk]
  obtain ⟨ha,hb,hc,he,hf,hk⟩ := sorted
  rw [← ha, ← hb, ← hc, ← he, ← hf, ← hk] at hs
  have ord : v 5 ≤ v 4 ∧ v 7 ≤ v 6 ∧ v 9 ≤ v 8 ∧ v 7 ≤ v 5 ∧ v 9 ≤ v 7 :=
    by exact_mod_cast hs
  have tot : v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10 = Fintype.card V := by
    have h : ∑ i, v i = Fintype.card V := by
      unfold v
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    simpa [Fin.sum_univ_succ, add_assoc] using h

  have walls : 2*(v 0+v 1+v 2+v 3+v 7) ≤ Fintype.card V ∧
      2*(v 0+v 1+v 5+v 7) ≤ Fintype.card V := by
    have m₁ : ∀ i : Fin 11, (143 : ℕ).testBit i.val =
        decide (i.val < 4 ∨ i.val = 7) := by decide +kernel
    have m₂ : ∀ i : Fin 11, (167 : ℕ).testBit i.val =
        decide (i.val < 3 ∨ i.val = 5 ∨ i.val = 7) := by decide +kernel
    simp only [q, m₁] at h143
    simp only [q, m₂] at h167
    norm_num [Fin.sum_univ_succ] at h143 h167
    have ht : (v 0:ℝ)+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10 = Fintype.card V :=
      by exact_mod_cast tot
    have h : 2*((v 0 : ℝ)+v 1+v 2+v 3+v 7) ≤ Fintype.card V ∧
        2*((v 0 : ℝ)+v 1+v 5+v 7) ≤ Fintype.card V := by
      constructor <;> linarith! only [ht, hX, hY, hT, h143, h167,
        hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide),
        hz 8 (by decide), hz 9 (by decide), hz 10 (by decide)]
    exact_mod_cast h
  by_contra bad
  have demand (X Y Z T A B C E F K O : ℕ)
      (caps : X ≤ v 0 ∧ Y ≤ v 1 ∧ Z ≤ v 2 ∧ T ≤ v 3 ∧ A ≤ v 4 ∧ B ≤ v 5 ∧
        C ≤ v 6 ∧ E ≤ v 7 ∧ F ≤ v 8 ∧ K ≤ v 9 ∧ O ≤ v 10)
      (sz : Fintype.card V/2 ≤ X+Y+Z+T+A+B+C+E+F+K+O) :
      (Fintype.card V)^2 < 50 * cost X Y Z T A B C E F K O := by
    apply test G p hp bad ![X,Y,Z,T,A,B,C,E,F,K,O]
    · change ∀ i : Fin 11, (![X,Y,Z,T,A,B,C,E,F,K,O] : Fin 11 → ℕ) i ≤ v i
      intro i
      fin_cases i <;> simp <;> omega
    · simpa [Fin.sum_univ_succ, add_assoc] using sz

  obtain ⟨ab,ce,kf,eb,ke⟩ := ord
  exact impossible (Fintype.card V) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) tot ab ce kf eb ke walls.1 walls.2 demand
