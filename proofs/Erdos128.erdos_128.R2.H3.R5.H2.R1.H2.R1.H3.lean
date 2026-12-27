import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H2_R1
import Mathlib

-- Credit: @Brian-Otten

-- Step Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H3
-- Paired cube data from https://github.com/lefttosolve2/open-math-agents/pull/367441
-- Source: https://www.erdosproblems.com/128
-- Group the eight outer fibres into four cells. First take a half from
-- these and two literals. The resulting constraints on any counterexample
-- imply that deleting from one literal pair in the inner part suffices.
-- Same argument as our H4 proof. The sign of mask 346 is not used.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376543

namespace CubeHalf
open Finset SimpleGraph
open scoped Classical

private def group (i : Fin 15) : Fin 11 :=
  ((#[10,4,5,6,7,8,9,0,1,2,3,0,1,2,3] : Array (Fin 11))[i.val]?).getD 0

private def dir (i j : Fin 11) : Bool :=
  match i.val with
  | 4 => j == 5 || j == 0 || j == 2
  | 5 => j == 1 || j == 3
  | 6 => j == 7 || j == 0 || j == 1
  | 7 => j == 2 || j == 3
  | 8 => j == 9 || decide (j.val < 4)
  | 9 => decide (j.val < 4)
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
  a * (b+x+z) + b * (y+t) + c * (e+x+y) + e * (z+t) + f*k +
    (o+f+k)*(x+y+z+t)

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


-- x touches both chosen directions, y only the first, z only the second,
-- t neither. The two chosen directions do not meet each other.
private def Obstruction (n d x y z t a b : ℕ) : Prop :=
  ∀ i j X Y Z T : ℕ, i ≤ a → j ≤ b → X ≤ x → Y ≤ y → Z ≤ z → T ≤ t →
    x+y+z+t+d ≤ i+j+X+Y+Z+T → n^2 < 50 * (i*(X+Y)+j*(X+Z))

private lemma squares (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma cell {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hs : 2*(x+y+z+t+d) ≤ n) (hd : n < 10*d) (lower : 2*d ≤ x+y+z+t)
    (order : x ≤ t ∨ x < d) : 10*t < n := by
  by_cases hx : d ≤ x
  · have hxt : x ≤ t := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hx
    have hc := h d d r y z t ha hb (by omega) le_rfl le_rfl le_rfl (by omega)
    have h₀ : 2*(2*r+y+z+3*d) ≤ n := by omega
    have h₁ := Nat.mul_le_mul_left d h₀
    -- (10d-n)(15d-n) is nonnegative.
    have cross : 25*n*d ≤ 150*d^2+n^2 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show n ≤ 10*d by omega)
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show n ≤ 15*d by omega)
      nlinarith only [Nat.zero_le (u*v), congrArg (fun k => k*v) hu,
        congrArg (fun k => k*n) hv, congrArg (fun k => k*d) hv]
    nlinarith only [hc, h₁, cross]
  · let T := min t (x+y+z+t-d)
    let Y := min y (x+y+z+t-d-T)
    let Z := x+y+z+t-d-T-Y
    have hc := h d d 0 Y Z T ha hb (Nat.zero_le _)
      (by unfold Y; omega) (by unfold Z Y T; omega) (by unfold T; omega)
      (by unfold Z Y T; omega)
    have hyz : 0 < Y+Z := by
      by_contra! h₀
      have hY : Y = 0 := by omega
      have hZ : Z = 0 := by omega
      simp [hY, hZ] at hc
    have hh : 2*(Y+Z+2*d+t) ≤ n := by dsimp only [Z, Y, T] at hyz ⊢; omega
    by_contra! ht
    nlinarith only [hc, Nat.mul_le_mul_left d hh,
      Nat.mul_le_mul_left d ht, squares n (10*d)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma charge {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hx : 10*x < n) (hy : 10*y < n) (hz : 10*z < n)
    (hd : n < 10*d) (upper : 6*d ≤ n) :
    n^2 + 50*a^2 + 10*n*d < 50*d*(x+y+z) + 10*n*a := by
  have ha' : a < x+y := by
    by_contra! hc
    have ht := h (x+y) d 0 0 z t hc hb (Nat.zero_le _) (Nat.zero_le _)
      le_rfl le_rfl (by omega)
    nlinarith only [ht, Nat.mul_le_mul upper (show 10*z ≤ n by omega)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha'.le
  have he := h a d 0 r z t le_rfl hb (Nat.zero_le _) (by omega) le_rfl le_rfl (by omega)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ha
  have hxy : 5*(x+y) ≤ n := by omega
  nlinarith only [he, Nat.mul_le_mul_left w hxy, congrArg (fun k => k*a) hr,
    congrArg (fun k => k*(x+y)) hw, congrArg (fun k => k*n) hw]


-- The two complementary candidates delete d vertices in one of the
-- first two inner pairs. Use the larger of the two pair sums.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma algebra (n d s a b c e f k o : ℚ)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hd : n < 10*d)
    (fa : 0 ≤ f) (ka : 0 ≤ k) (oa : 0 ≤ o)
    (tot : s+a+b+c+e+f+k+o = n) (sl : 2*(s+d) ≤ n)
    (ab : b ≤ a) (ce : e ≤ c) (db : d ≤ b) (de : d ≤ e)
    (agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d < 150*d*s+10*n*(a+b+c+e))
    (h₁ : n^2+50*a*d < 50*(a*b+c*e+f*k))
    (h₂ : n^2+50*c*d < 50*(a*b+c*e+f*k)) : False := by
  let D := 10*d-n
  let M := a+b+c+e-4*d
  let L := n-2*(s+d)
  have dp : 0 ≤ D := by unfold D; linarith
  have mp : 0 ≤ M := by unfold M; linarith
  have lp : 0 ≤ L := by unfold L; linarith
  have ll : L ≤ n := by unfold L; linarith
  have sum4 : (a+b+c+e)^2 ≤ 4*(a^2+b^2+c^2+e^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (c-e), sq_nonneg (a+b-c-e)]
  have pow : 100*M^2+80*D*M+28*D^2+60*n*L+60*D*L < 4*n*D := by
    unfold M D L
    linarith only [agg, sum4]
  have bd : 7*D ≤ n := by
    by_contra! h
    linarith only [pow, mul_nonneg dp (sub_nonneg.mpr h.le), sq_nonneg M,
      mul_nonneg dp mp, mul_nonneg hn lp, mul_nonneg dp lp]
  have bm : 25*M ≤ n := by
    by_contra! h
    linarith only [pow, sq_nonneg (n-14*D), mul_nonneg dp mp,
      mul_nonneg hn lp, mul_nonneg dp lp, sq_nonneg n,
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 25*M+n by linarith)]
  have pair : 4*f*k ≤ (f+k+o)^2 := by
    linarith only [sq_nonneg (f-k), mul_nonneg oa (show 0 ≤ 2*f+2*k+o by linarith)]
  have upper : n^2*8 < 50*((4*d+M)*(2*d+M)+2*(f+k+o)^2) := by
    unfold M at bm ⊢
    rcases le_total (c+e) (a+b) with h | h
    · have hp : 0 ≤ 2*d-(a+b-(c+e)) := by linarith
      linarith only [h₁, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ab)]
    · have hp : 0 ≤ 2*d-(c+e-(a+b)) := by linarith
      linarith only [h₂, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ce)]
  have fk : f+k+o = n/5-3*D/10-M+L/2 := by unfold M D L; linarith
  have dd : d = (D+n)/10 := by unfold D; ring
  rw [fk, dd] at upper
  linarith only [upper, pow, mul_nonneg mp (sub_nonneg.mpr bm),
    mul_nonneg mp (sub_nonneg.mpr bd), mul_nonneg lp (sub_nonneg.mpr ll),
    sq_nonneg D, mul_nonneg hn dp, mul_nonneg hn mp, mul_nonneg hn lp,
    mul_nonneg dp lp, mul_nonneg mp lp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma impossible (n d x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n) (half : x+y+z+t+d = n/2)
    (wall : n ≤ 2*(x+y+z+t+e))
    (ab : b ≤ a) (ce : e ≤ c) (eb : e ≤ b) (de : d ≤ e)
    (h₁ : Obstruction n d x z y t a c)
    (h₂ : Obstruction n d y x t z c b)
    (h₃ : Obstruction n d t y z x b e)
    (h₄ : Obstruction n d z t x y e a)
    (core₁ : n^2 < 50*(a*(b-d)+c*e+f*k))
    (core₂ : n^2 < 50*(a*b+c*(e-d)+f*k)) : False := by
  have da : d ≤ a := by omega
  have db : d ≤ b := by omega
  have dc : d ≤ c := by omega
  have lower : 2*d ≤ x+y+z+t := by omega
  have upper : 6*d ≤ n := by omega
  have sl : 2*(x+y+z+t+d) ≤ n := by omega
  have hd : n < 10*d := by
    by_contra! hk
    have hu := h₁ d 0 x z y t da (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have hv := h₃ d 0 t y z x db (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have cross : 25*n*d ≤ 2*n^2+50*d^2 := by
      zify at hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr hk)
        (show 0 ≤ 2*(n : ℤ)-5*d by linarith)]
    linarith only [hu, hv, cross, Nat.mul_le_mul_left d sl]
  have hxt : 10*x < n ∧ 10*t < n := by
    rcases le_total x t with h | h
    · have ht := cell h₁ da dc (by omega) hd (by omega) (.inl h)
      omega
    · have hx := cell h₃ db de (by omega) hd (by omega) (.inl h)
      omega
  have hyz : 10*y < n ∧ 10*z < n := by
    rcases le_total y z with h | h
    · have hz := cell h₂ dc db (by omega) hd (by omega) (.inl h)
      omega
    · have hy := cell h₄ de da (by omega) hd (by omega) (.inl h)
      omega
  have agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d <
      150*d*(x+y+z+t)+10*n*(a+b+c+e) := by
    linarith only [charge h₁ da dc hxt.1 hyz.2 hyz.1 hd upper,
      charge h₂ dc db hyz.1 hxt.1 hxt.2 hd upper,
      charge h₃ db de hxt.2 hyz.1 hyz.2 hd upper,
      charge h₄ de da hyz.2 hxt.2 hxt.1 hd upper]
  have hc : n^2+50*a*d < 50*(a*b+c*e+f*k) := by
    have he : a*b = a*(b-d)+a*d := by rw [← mul_add, Nat.sub_add_cancel db]
    linarith only [he, core₁]
  have he : n^2+50*c*d < 50*(a*b+c*e+f*k) := by
    have hm : c*e = c*(e-d)+c*d := by rw [← mul_add, Nat.sub_add_cancel de]
    linarith only [hm, core₂]
  exact algebra n d (x+y+z+t) a b c e f k o
    (by positivity) (by positivity) (by exact_mod_cast hd)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast tot) (by exact_mod_cast sl) (by exact_mod_cast ab)
    (by exact_mod_cast ce) (by exact_mod_cast db) (by exact_mod_cast de)
    (by exact_mod_cast agg) (by exact_mod_cast hc) (by exact_mod_cast he)

end CubeHalf
open CubeHalf


open Finset SimpleGraph

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H2_R1.H3 := by
  classical
  intro V _ G g hm w grp z q hs h143 _
  let p := fun x => CubeHalf.group (g x)
  let v := fun i : Fin 11 => (univ.filter fun x => p x = i).card
  have hp : ∀ x y, G.Adj x y → dir (p x) (p y) = true ∨ dir (p y) (p x) = true :=
    fun x y h => covers (g x) (g y) (hm x y h)
  have hw (i : Fin 15) : w i = ((univ.filter fun x => g x = i).card : ℝ) := by
    unfold w
    rw [← sum_filter]
    simp
  have hv (i : Fin 11) :
      (v i : ℝ) = ∑ j : Fin 15, if CubeHalf.group j = i then w j else 0 := by
    rw [← sum_filter]
    simp_rw [hw]
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp [v, p]
  have hz (i : Fin 11) : z i = (v i : ℝ) := (hv i).symm
  have ha : (v 4 : ℝ) = w 1 := by
    have h : ∀ j, CubeHalf.group j = 4 ↔ j = 1 := by decide +kernel
    simpa [h] using hv 4
  have hb : (v 5 : ℝ) = w 2 := by
    have h : ∀ j, CubeHalf.group j = 5 ↔ j = 2 := by decide +kernel
    simpa [h] using hv 5
  have hc : (v 6 : ℝ) = w 3 := by
    have h : ∀ j, CubeHalf.group j = 6 ↔ j = 3 := by decide +kernel
    simpa [h] using hv 6
  have he : (v 7 : ℝ) = w 4 := by
    have h : ∀ j, CubeHalf.group j = 7 ↔ j = 4 := by decide +kernel
    simpa [h] using hv 7
  have ab : v 5 ≤ v 4 := by
    have h := hs.1
    rw [← hb, ← ha] at h
    exact_mod_cast h
  have ce : v 7 ≤ v 6 := by
    have h := hs.2.1
    rw [← he, ← hc] at h
    exact_mod_cast h
  have eb : v 7 ≤ v 5 := by
    have h := hs.2.2.2.1
    rw [← he, ← hb] at h
    exact_mod_cast h
  have tot : v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10 = Fintype.card V := by
    have h : ∑ i, v i = Fintype.card V := by
      unfold v
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    simpa [Fin.sum_univ_succ, add_assoc] using h
  have wall : Fintype.card V ≤ 2*(v 0+v 1+v 2+v 3+v 7) := by
    have signs : ∀ i : Fin 11, (143 : ℕ).testBit i.val =
        decide (i.val < 4 ∨ i.val = 7) := by decide +kernel
    simp only [q, signs, hz] at h143
    norm_num [Fin.sum_univ_succ] at h143
    have ht : (v 0:ℝ)+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8+v 9+v 10 = Fintype.card V :=
      by exact_mod_cast tot
    have h : (Fintype.card V : ℝ) ≤ 2*((v 0 : ℝ)+v 1+v 2+v 3+v 7) := by
      linarith! only [ht, h143]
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
  have small : v 0+v 1+v 2+v 3 < Fintype.card V/2 := by
    by_contra! h
    have hh := demand (v 0) (v 1) (v 2) (v 3) 0 0 0 0 0 0 0 (by omega) (by omega)
    simp [cost] at hh
  let d := Fintype.card V/2 - (v 0+v 1+v 2+v 3)
  have half : v 0+v 1+v 2+v 3+d = Fintype.card V/2 := by unfold d; omega
  have de : d ≤ v 7 := by omega
  refine impossible (Fintype.card V) d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    (v 7) (v 8) (v 9) (v 10) tot half wall ab ce eb de ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand X Z Y T i 0 j 0 0 0 0 (by omega) (by omega)
    simpa [cost] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Y X T Z 0 j i 0 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand T Y Z X 0 i 0 j 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Z T X Y j 0 0 i 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · have hh := demand 0 0 0 0 (v 4) (v 5-d) (v 6) (v 7) (v 8) (v 9) (v 10)
      (by omega) (by omega)
    simpa [cost] using hh
  · have hh := demand 0 0 0 0 (v 4) (v 5) (v 6) (v 7-d) (v 8) (v 9) (v 10)
      (by omega) (by omega)
    simpa [cost] using hh
