import OMAStatements.S_oeis_a084617

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A084617
-- Source: https://www.packomania.com/csq/txt/csq181.txt
-- Source: https://leria-info.univ-angers.fr/~jinkao.hao/papers/LaietalJOC2023.pdf

/-!
# Integer witnesses and vertical chains for unit discs in a square

All sixteen lower bounds are proved below. In increasing order of height,
quantize only the horizontal coordinates. A long chain of forced vertical
gaps then certifies that the word of horizontal cells cannot occur.
-/
namespace OMA.R_oeis_a084617_R2
open OMA.S_oeis_a084617 Finset

private lemma squareDiff (u v : ℕ) :
    (↑(u - v + (v - u)) : ℝ)^2 = ((u : ℝ) - v)^2 := by
  rcases le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

/-- An integer grid of mesh 1/d, translated by the radius on both axes. -/
private lemma integerPacking {α : Type} {n d k : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (s : Finset α) (x y : α → ℕ) (hc : s.card = k)
    (box : ∀ p ∈ s, x p ≤ d * (n-1) ∧ y p ≤ d * (n-1))
    (sep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      d^2 ≤ (x p - x q + (x q - x p))^2 + (y p - y q + (y q - y p))^2) :
    ∃ S : Finset (ℝ × ℝ), S.card = k ∧ IsPacking n S := by
  let f (p : α) : ℝ × ℝ := ((x p : ℝ) / d + 1/2, (y p : ℝ) / d + 1/2)
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hbox (v : ℕ) (hv : v ≤ d * (n-1)) :
      (1 : ℝ)/2 ≤ (v : ℝ)/d + 1/2 ∧ (v : ℝ)/d + 1/2 ≤ (n : ℝ) - 1/2 := by
    have he : (v : ℝ) / d ≤ (n : ℝ) - 1 := by
      rw [div_le_iff₀ hD, mul_comm, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn]
      exact_mod_cast hv
    constructor
    · exact le_add_of_nonneg_left (by positivity)
    linarith
  have hsep (p : α) (hp : p ∈ s) (q : α) (hq : q ∈ s) (hpq : p ≠ q) :
      (1 : ℝ) ≤ ((f p).1 - (f q).1)^2 + ((f p).2 - (f q).2)^2 := by
    have h : (d : ℝ)^2 ≤
        (↑(x p - x q + (x q - x p)) : ℝ)^2 + (↑(y p - y q + (y q - y p)) : ℝ)^2 := by
      exact_mod_cast sep p hp q hq hpq
    rw [squareDiff, squareDiff] at h
    simp only [f, add_sub_add_right_eq_sub, ← sub_div, div_pow, ← add_div]
    exact (one_le_div (by positivity)).mpr h
  refine ⟨s.image f, ?_, ?_, ?_⟩
  · rw [← hc, card_image_iff]
    intro p hp q hq he
    by_contra h
    have bad := hsep p hp q hq h
    rw [he] at bad
    norm_num at bad
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨h₁, h₂⟩ := box p hp
    exact ⟨(hbox _ h₁).1, (hbox _ h₁).2, hbox _ h₂⟩
  intro a ha b hb h
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
  exact hsep p hp q hq (fun e => h (congrArg f e))

/-- Use r gaps of height 26/30, alternating full rows with rows shifted
by half a diameter. The remaining gaps have height one. -/
private lemma rows (n t r : ℕ) (hn : 1 ≤ n)
    (fit : 26*r + 30*(t-1-r) ≤ 30*(n-1))
    (total : (∑ j ∈ range t, (n - (if j ≤ r then j%2 else 0))) = data.getD (n-1) 0) :
    ∃ S : Finset (ℝ × ℝ), S.card = data.getD (n-1) 0 ∧ IsPacking n S := by
  let shift (j : ℕ) := if j ≤ r then j%2 else 0
  let P := (range t).sigma (fun j => range (n - shift j))
  let x (p : Σ _ : ℕ, ℕ) := 30*p.2 + 15*shift p.1
  let y (p : Σ _ : ℕ, ℕ) := 26*min p.1 r + 30*(p.1-r)
  refine integerPacking hn (by decide : 0 < 30) P x y ?_ ?_ ?_
  · simpa only [P, card_sigma, card_range] using total
  · rintro ⟨i,a⟩ h
    simp only [P, mem_sigma, mem_range] at h
    have hs : shift i ≤ 1 := by unfold shift; split <;> omega
    dsimp only [x,y]
    omega
  rintro ⟨i,a⟩ _ ⟨j,b⟩ _ hnq
  dsimp only [x,y]
  have hx : i ≠ j ∨ a ≠ b := by
    by_contra! h
    exact hnq (by rw [h.1,h.2])
  have steps :
      30 ≤ (30*a+15*shift i) - (30*b+15*shift j) + ((30*b+15*shift j) - (30*a+15*shift i)) ∨
      30 ≤ (26*min i r + 30*(i-r)) - (26*min j r + 30*(j-r)) +
        ((26*min j r + 30*(j-r)) - (26*min i r + 30*(i-r))) ∨
      15 ≤ (30*a+15*shift i) - (30*b+15*shift j) + ((30*b+15*shift j) - (30*a+15*shift i)) ∧
      26 ≤ (26*min i r + 30*(i-r)) - (26*min j r + 30*(j-r)) +
        ((26*min j r + 30*(j-r)) - (26*min i r + 30*(i-r))) := by
    unfold shift
    split_ifs <;> omega
  rcases steps with hu | hv | ⟨hu,hv⟩
  · exact (Nat.pow_le_pow_left hu 2).trans (Nat.le_add_right _ _)
  · exact (Nat.pow_le_pow_left hv 2).trans (Nat.le_add_left _ _)
  exact (show 30^2 ≤ 15^2+26^2 by decide).trans
    (Nat.add_le_add (Nat.pow_le_pow_left hu 2) (Nat.pow_le_pow_left hv 2))

/- At n=13, rounding the rescaled Packomania coordinates to a mesh
of 1/428 gives integer data, independently verified for all 16290 pairs. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
private lemma thirteen : ∃ S : Finset (ℝ × ℝ), S.card = data.getD (13-1) 0 ∧ IsPacking 13 S := by
  let l : List (ℕ × ℕ) := [
    (0,0), (0,428), (0,857), (0,1285), (0,1714), (0,2142),
    (0,2989), (0,3417), (0,3846), (0,4274), (0,4703), (0,5131),
    (66,2566), (371,214), (371,643), (371,1071), (371,1500), (371,1928),
    (428,2994), (428,3422), (428,3851), (428,4279), (428,4708), (428,5136),
    (487,2486), (742,0), (742,428), (742,857), (742,1285), (742,1714),
    (742,2142), (799,2780), (799,3208), (799,3636), (799,4065), (799,4493),
    (799,4922), (1055,2435), (1113,214), (1113,643), (1113,1071), (1113,1500),
    (1113,1928), (1170,2994), (1170,3422), (1170,3851), (1170,4279), (1170,4708),
    (1170,5136), (1426,2221), (1426,2650), (1484,0), (1484,428), (1484,857),
    (1484,1285), (1484,1714), (1542,3208), (1542,3636), (1542,4065), (1542,4493),
    (1542,4922), (1797,2007), (1797,2435), (1797,2864), (1855,214), (1855,643),
    (1855,1071), (1855,1500), (1913,3422), (1913,3851), (1913,4279), (1913,4708),
    (1913,5136), (2168,1793), (2168,2221), (2168,2650), (2168,3078), (2226,0),
    (2226,428), (2226,857), (2226,1285), (2284,3636), (2284,4065), (2284,4493),
    (2284,4922), (2539,1578), (2539,2007), (2539,2435), (2539,2864), (2539,3292),
    (2597,214), (2597,643), (2597,1071), (2655,3851), (2655,4279), (2655,4708),
    (2655,5136), (2910,1364), (2910,1793), (2910,2221), (2910,2650), (2910,3078),
    (2910,3506), (2968,0), (2968,428), (2968,857), (3026,4065), (3026,4493),
    (3026,4922), (3281,1150), (3281,1578), (3281,2007), (3281,2435), (3281,2864),
    (3281,3292), (3281,3721), (3339,214), (3339,643), (3397,4279), (3397,4708),
    (3397,5136), (3652,936), (3652,1364), (3652,1793), (3652,2221), (3652,2650),
    (3652,3078), (3652,3506), (3652,3935), (3710,0), (3710,428), (3768,4493),
    (3768,4922), (4023,722), (4023,1150), (4023,1578), (4023,2007), (4023,2435),
    (4023,2864), (4023,3292), (4023,3721), (4023,4149), (4081,214), (4139,4708),
    (4139,5136), (4394,507), (4394,936), (4394,1364), (4394,1793), (4394,2221),
    (4394,2650), (4394,3078), (4394,3506), (4394,3935), (4394,4363), (4452,0),
    (4510,4922), (4765,293), (4765,722), (4765,1150), (4765,1578), (4765,2007),
    (4765,2435), (4765,2864), (4765,3292), (4765,3721), (4765,4149), (4765,4578),
    (4881,5136), (5136,0), (5136,507), (5136,936), (5136,1364), (5136,1793),
    (5136,2221), (5136,2650), (5136,3078), (5136,3506), (5136,3935), (5136,4363),
    (5136,4792)]
  let R := fun p q : ℕ × ℕ =>
    428^2 ≤ (p.1 - q.1 + (q.1 - p.1))^2 + (p.2 - q.2 + (q.2 - p.2))^2
  have h : l.Pairwise R := by unfold l R; decide +kernel
  have : Std.Symm R := by
    constructor
    intro p q hp
    unfold R at *
    rw [add_comm (q.1 - p.1), add_comm (q.2-p.2)]
    exact hp
  have hn : l.Nodup := h.imp (by
    intro p q hp he
    subst q
    simp [R] at hp)
  have hh : l.all (fun p => decide (p.1 ≤ 5136) && decide (p.2 ≤ 5136)) = true := by unfold l; decide +kernel
  refine integerPacking (by decide : 1 ≤ 13) (by decide : 0 < 428)
    l.toFinset Prod.fst Prod.snd ?_ ?_ ?_
  · rw [List.toFinset_card_of_nodup hn]
    unfold l
    decide +kernel
  · intro p hp
    simpa using List.all_eq_true.mp hh p (List.mem_toFinset.mp hp)
  intro p hp q hq hne
  exact h.forall (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) hne

set_option maxHeartbeats 5000000 in
lemma lower (n : ℕ) (hn : 1 ≤ n) (h16 : n ≤ 16) :
    ∃ S : Finset (ℝ × ℝ), S.card = data.getD (n-1) 0 ∧ IsPacking n S := by
  interval_cases n
  · exact rows 1 1 0 (by decide) (by decide) (by decide +kernel)
  · exact rows 2 2 0 (by decide) (by decide) (by decide +kernel)
  · exact rows 3 3 0 (by decide) (by decide) (by decide +kernel)
  · exact rows 4 4 0 (by decide) (by decide) (by decide +kernel)
  · exact rows 5 5 0 (by decide) (by decide) (by decide +kernel)
  · exact rows 6 6 0 (by decide) (by decide) (by decide +kernel)
  · exact rows 7 7 0 (by decide) (by decide) (by decide +kernel)
  · exact rows 8 9 8 (by decide) (by decide) (by decide +kernel)
  · exact rows 9 10 8 (by decide) (by decide) (by decide +kernel)
  · exact rows 10 11 8 (by decide) (by decide) (by decide +kernel)
  · exact rows 11 12 8 (by decide) (by decide) (by decide +kernel)
  · exact rows 12 13 8 (by decide) (by decide) (by decide +kernel)
  · exact thirteen
  · exact rows 14 16 15 (by decide) (by decide) (by decide +kernel)
  · exact rows 15 17 15 (by decide) (by decide) (by decide +kernel)
  · exact rows 16 18 15 (by decide) (by decide) (by decide +kernel)

/-- Half-open columns of width 1/M, applied to coordinates scaled by M. -/
private lemma rounding (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u-v)^2 < (↑(⌊u⌋₊ - ⌊v⌋₊ + (⌊v⌋₊ - ⌊u⌋₊)) + (1 : ℝ))^2 := by
  have hp := Nat.floor_le hu
  have hq := Nat.floor_le hv
  have hp' := Nat.lt_floor_add_one u
  have hq' := Nat.lt_floor_add_one v
  rcases le_total ⌊u⌋₊ ⌊v⌋₊ with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    have hh : (⌊u⌋₊ : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast h
    apply sq_lt_sq.mpr
    rw [abs_of_pos (by linarith : 0 < (⌊v⌋₊ : ℝ) - ⌊u⌋₊ + 1), abs_lt]
    constructor <;> linarith
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  have hh : (⌊v⌋₊ : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h
  apply sq_lt_sq.mpr
  rw [abs_of_pos (by linarith : 0 < (⌊u⌋₊ : ℝ) - ⌊v⌋₊ + 1), abs_lt]
  constructor <;> linarith

/-- A coarse grid is enough to prove optimality for sides 1, 2 and 3. -/
private lemma tiny (n : ℕ) (hn : 1 ≤ n) (h3 : n ≤ 3)
    (S : Finset (ℝ × ℝ)) (hS : IsPacking n S) : S.card ≤ data.getD (n-1) 0 := by
  let f (x : ℝ) := (x-1/2) * (10/7)
  have bd (x : ℝ) (l : 1/2 ≤ x) (u : x ≤ (n : ℝ) - 1/2) :
      0 ≤ f x ∧ ⌊f x⌋₊ < n := by
    have h : (n : ℝ) ≤ 3 := by exact_mod_cast h3
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h0 : 0 ≤ f x := by unfold f; linarith
    refine ⟨h0, ?_⟩
    have h' : (⌊f x⌋₊ : ℝ) < n := (Nat.floor_le h0).trans_lt (by unfold f; linarith)
    exact_mod_cast h'
  have box (p : ↥S) := hS.1 p p.property
  let g : ↥S → Fin n × Fin n := fun p =>
    (⟨⌊f p.val.1⌋₊, (bd _ (box p).1 (box p).2.1).2⟩,
     ⟨⌊f p.val.2⌋₊, (bd _ (box p).2.2.1 (box p).2.2.2).2⟩)
  have inj : Function.Injective g := by
    intro p q he
    have hx := congrArg (fun z : Fin n × Fin n => z.1.val) he
    have hy := congrArg (fun z : Fin n × Fin n => z.2.val) he
    have hu := rounding _ _ (bd _ (box p).1 (box p).2.1).1 (bd _ (box q).1 (box q).2.1).1
    have hv := rounding _ _ (bd _ (box p).2.2.1 (box p).2.2.2).1 (bd _ (box q).2.2.1 (box q).2.2.2).1
    dsimp only [g] at hx hy
    simp only [hx, hy, Nat.sub_self, add_zero, Nat.cast_zero, zero_add, one_pow] at hu hv
    apply Subtype.ext
    by_contra he'
    have h := hS.2 _ p.property _ q.property he'
    unfold f at hu hv
    linarith
  have htab : data.getD (n-1) 0 = n*n := by interval_cases n <;> decide
  rw [htab]
  simpa using Fintype.card_le_of_injective g inj

/-- Sorting the centres by height makes every forced vertical gap point
forward. Each nonzero label has an earlier source, so its geometric height
strictly exceeds the label. The top label cannot fit in the square. -/
private lemma cap (n K : ℕ) (hn : 1 < n)
    (cert : ∃ M : ℕ, 0 < M ∧
    ∀ x : Fin (K+1) → Fin (M*(n-1)+1),
    ∃ w : Fin (K+1) → Fin (M*(n-1)+1),
      (∃ i, (w i).val = M*(n-1)) ∧
      ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
        ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
        ((w i).val - (w j).val)^2 ≤ M^2)
    (S : Finset (ℝ × ℝ)) (hS : IsPacking n S) : S.card ≤ K := by
  obtain ⟨M,hM,C⟩ := cert
  by_contra! h
  obtain ⟨U,hU,hk⟩ := exists_subset_card_eq (show K+1 ≤ S.card from h)
  let e := (Finset.equivFinOfCardEq hk).symm
  let σ := Tuple.sort (fun i => (e i).val.2)
  let p (i : Fin (K+1)) := (e (σ i)).val
  have mem (i) : p i ∈ S := hU (e (σ i)).property
  have inj : Function.Injective p :=
    Subtype.val_injective.comp (e.injective.comp σ.injective)
  let X (i) := (M:ℝ) * ((p i).1 - 1/2)
  let Y (i) := (M:ℝ) * ((p i).2 - 1/2)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have bd (i) : (0 ≤ X i ∧ X i ≤ (↑(M*(n-1)) : ℝ)) ∧
      (0 ≤ Y i ∧ Y i ≤ (↑(M*(n-1)) : ℝ)) := by
    obtain ⟨a,b,c,d⟩ := hS.1 _ (mem i)
    dsimp only [X,Y]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact ⟨⟨mul_nonneg hm.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hm.le⟩,
      ⟨mul_nonneg hm.le (by linarith), mul_le_mul_of_nonneg_left (by linarith) hm.le⟩⟩
  let x (i) : Fin (M*(n-1)+1) := ⟨⌊X i⌋₊, Nat.lt_succ_of_le (by
    have a := (Nat.floor_le (bd i).1.1).trans (bd i).1.2
    exact_mod_cast a)⟩
  obtain ⟨w,⟨t,ht⟩,step⟩ := C x
  have claim (i) : 0 < (w i).val → ((w i).val : ℝ) < Y i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      obtain ⟨j,hj,hw,gap⟩ := step i hi
      have prev : ((w j).val : ℝ) ≤ Y j := by
        by_cases a : 0 < (w j).val
        · exact (ih j hj a).le
        rw [show (w j).val = 0 by omega, Nat.cast_zero]
        exact (bd j).2.1
      have v : (p j).2 ≤ (p i).2 :=
        Tuple.monotone_sort (fun i => (e i).val.2) hj.le
      have vy : Y j ≤ Y i := mul_le_mul_of_nonneg_left (sub_le_sub_right v _) hm.le
      have dist : (M:ℝ)^2 ≤ (X i-X j)^2 + (Y i-Y j)^2 := by
        have g := hS.2 _ (mem i) _ (mem j) (inj.ne hj.ne')
        dsimp only [X,Y]
        linear_combination (M:ℝ)^2 * g
      have hx := rounding (X i) (X j) (bd i).1.1 (bd j).1.1
      have hgap : (↑((x i).val - (x j).val + ((x j).val - (x i).val)) + (1 : ℝ))^2 +
          (↑((w i).val - (w j).val) : ℝ)^2 ≤ (M : ℝ)^2 := by
        exact_mod_cast gap
      rw [Nat.cast_sub hw.le] at hgap
      dsimp only [x] at hgap
      have hy : ((w i).val - ((w j).val:ℝ))^2 < (Y i - Y j)^2 := by linarith
      have hlt := sq_lt_sq.mp hy
      rw [abs_of_nonneg (sub_nonneg.mpr vy)] at hlt
      linarith [le_abs_self ((w i).val - ((w j).val:ℝ))]
  have top := claim t (by rw [ht]; exact Nat.mul_pos hM (Nat.sub_pos_of_lt hn))
  rw [ht] at top
  exact (bd t).2.2.not_gt top

/-- A column certificate for side lengths 4 through 7. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 7 →
    let K := data.getD (n-1) 0
    ∃ M : ℕ, 0 < M ∧
      ∀ x : Fin (K+1) → Fin (M*(n-1)+1),
      ∃ w : Fin (K+1) → Fin (M*(n-1)+1),
        (∃ i, (w i).val = M*(n-1)) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2

/-- A column certificate for side lengths 8 through 12. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 12 →
    let K := data.getD (n-1) 0
    ∃ M : ℕ, 0 < M ∧
      ∀ x : Fin (K+1) → Fin (M*(n-1)+1),
      ∃ w : Fin (K+1) → Fin (M*(n-1)+1),
        (∃ i, (w i).val = M*(n-1)) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2

/-- A column certificate for side lengths 13 through 16. -/
def H3 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 16 →
    let K := data.getD (n-1) 0
    ∃ M : ℕ, 0 < M ∧
      ∀ x : Fin (K+1) → Fin (M*(n-1)+1),
      ∃ w : Fin (K+1) → Fin (M*(n-1)+1),
        (∃ i, (w i).val = M*(n-1)) ∧
        ∀ i, 0 < (w i).val → ∃ j, j < i ∧ (w j).val < (w i).val ∧
          ((x i).val - (x j).val + ((x j).val - (x i).val) + 1)^2 +
          ((w i).val - (w j).val)^2 ≤ M^2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a084617.main := by
  intro h₁ h₂ h₃ n hn h16
  obtain ⟨T,hT,hP⟩ := lower n hn h16
  let A := {k : ℕ | ∃ S : Finset (ℝ × ℝ), S.card = k ∧ IsPacking n S}
  let K := data.getD (n-1) 0
  have hm : K ∈ A := ⟨T,hT,hP⟩
  have hu : ∀ k ∈ A, k ≤ K := by
    rintro k ⟨S,rfl,hS⟩
    by_cases h : n ≤ 3
    · exact tiny n hn h S hS
    refine cap n K (by omega) ?_ S hS
    by_cases h7 : n ≤ 7
    · exact h₁ n (by omega) h7
    by_cases h12 : n ≤ 12
    · exact h₂ n (by omega) h12
    exact h₃ n (by omega) h16
  change sSup A = K
  exact le_antisymm (csSup_le ⟨_,hm⟩ hu) (le_csSup ⟨_,hu⟩ hm)

end OMA.R_oeis_a084617_R2
