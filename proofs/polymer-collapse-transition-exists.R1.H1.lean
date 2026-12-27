import OMAReductions.R_polymer_collapse_transition_exists_R1

/-!
Supermultiplicativity (Hammersley's concatenation argument in `ℤ³`) and Fekete's lemma for
self-avoiding lattice polygons weighted by nearest-neighbour contacts.

Every rooted oriented polygon of length `2k ≥ 4` belongs to an equivalence class of size `4k`
under translation, cyclic re-rooting, and orientation reversal. Each class admits a representative
whose root lies on its maximum-`x₀` face with first step `-e₁` or `-e₂` (and, by negation, one on
its minimum-`x₀` face with first step `+e₁` or `+e₂`). Gluing two such representatives of lengths
`2m` and `2n` across an empty intermediate plane `{x₀ = 1}` via two bridge vertices yields a
polygon of length `2m + 2n + 2` with exactly `m₁ + m₂ + 3` contacts. The unique separating plane
recovers the pair up to at most the coordinate swap `(x₁, x₂) ↦ (x₂, x₁)` on the second factor,
giving `U(2m) * U(2n) ≤ 2 * exp(-3b) * U(2m + 2n + 2)`. Fekete's lemma then yields the limit.
-/

namespace OMA.P_polymer_collapse_H1

open Filter Topology Finset
open OMA.S_polymer_collapse_transition_exists
open OMA.R_polymer_collapse_transition_exists_R1

abbrev Vec := Fin 3 → ℤ

def eVec (d : Fin 3) : Vec := fun j => if j = d then 1 else 0

def dirVec (b : Bool) : Vec := if b then eVec 2 else eVec 1

def swap12 (v : Vec) : Vec := fun j => match j with
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => v 2
  | ⟨2, _⟩ => v 1

lemma swap12_invol (v : Vec) : swap12 (swap12 v) = v := by
  ext ⟨j, hj⟩; interval_cases j <;> rfl

lemma swap12_zero : swap12 (0 : Vec) = 0 := by
  ext ⟨j, hj⟩; interval_cases j <;> rfl

lemma swap12_sub (u v : Vec) : swap12 (u - v) = swap12 u - swap12 v := by
  ext ⟨j, hj⟩; interval_cases j <;> rfl

lemma swap12_neg (v : Vec) : swap12 (-v) = -swap12 v := by
  ext ⟨j, hj⟩; interval_cases j <;> rfl

lemma swap12_dirVec (b : Bool) : swap12 (dirVec b) = dirVec (!b) := by
  cases b <;> ext ⟨j, hj⟩ <;> interval_cases j <;> rfl

lemma swap12_inj : Function.Injective swap12 :=
  Function.Involutive.injective swap12_invol

lemma dirVec_zero (b : Bool) : dirVec b 0 = 0 := by
  cases b <;> rfl

lemma dirVec_nonneg (b : Bool) (j : Fin 3) : 0 ≤ dirVec b j := by
  cases b <;> fin_cases j <;> decide

lemma dirVec_ne_neg (b1 b2 : Bool) : dirVec b1 ≠ -dirVec b2 := by
  intro h
  cases b1 <;> cases b2
  · have := congrFun h 1; simp [dirVec, eVec] at this
  · have := congrFun h 1; simp [dirVec, eVec] at this
  · have := congrFun h 2; simp [dirVec, eVec] at this
  · have := congrFun h 2; simp [dirVec, eVec] at this

lemma eVec0_zero : eVec 0 0 = 1 := rfl
lemma eVec0_one : eVec 0 1 = 0 := rfl
lemma eVec0_two : eVec 0 2 = 0 := rfl

lemma adjacent_symm {x y : Vec} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at h ⊢
  convert h using 1
  exact Finset.sum_congr rfl fun k _ => abs_sub_comm _ _

lemma adjacent_irrefl (x : Vec) : ¬ Adjacent x x := by
  unfold Adjacent; simp

lemma adjacent_translate {x y t : Vec} (h : Adjacent x y) : Adjacent (x + t) (y + t) := by
  unfold Adjacent at h ⊢
  convert h using 1
  exact Finset.sum_congr rfl fun k _ => by simp [add_sub_add_right_eq_sub]

lemma adjacent_add_left {x y t : Vec} (h : Adjacent x y) : Adjacent (t + x) (t + y) := by
  simpa [add_comm] using adjacent_translate (t := t) h

lemma adjacent_sub_translate {x y t : Vec} (h : Adjacent x y) : Adjacent (x - t) (y - t) := by
  simpa [sub_eq_add_neg] using adjacent_translate (t := -t) h

lemma adjacent_neg {x y : Vec} (h : Adjacent x y) : Adjacent (-x) (-y) := by
  unfold Adjacent at h ⊢
  convert h using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change |-x k - -y k| = |x k - y k|
  rw [show -x k - -y k = -(x k - y k) by ring, abs_neg]

lemma adjacent_swap12 {x y : Vec} (h : Adjacent x y) : Adjacent (swap12 x) (swap12 y) := by
  unfold Adjacent at h ⊢
  simp only [Fin.sum_univ_three] at h ⊢
  change |x 0 - y 0| + |x 2 - y 2| + |x 1 - y 1| = 1
  omega

lemma adjacent_eq_of_x0_lt {x y : Vec} (h : Adjacent x y) (hlt : x 0 < y 0) :
    y = x + eVec 0 := by
  unfold Adjacent at h
  simp only [Fin.sum_univ_three] at h
  have h0 : 1 ≤ |x 0 - y 0| := by
    rw [abs_of_neg (by omega)]; omega
  have h1 := abs_nonneg (x 1 - y 1)
  have h2 := abs_nonneg (x 2 - y 2)
  have h0eq : |x 0 - y 0| = -(x 0 - y 0) := abs_of_neg (by omega)
  rw [h0eq] at h
  have hd0 : y 0 = x 0 + 1 := by omega
  have hd1 : y 1 = x 1 := by
    have : |x 1 - y 1| = 0 := by omega
    have := abs_eq_zero.mp this; omega
  have hd2 : y 2 = x 2 := by
    have : |x 2 - y 2| = 0 := by omega
    have := abs_eq_zero.mp this; omega
  ext ⟨j, hj⟩
  interval_cases j <;> simp [eVec, hd0, hd1, hd2]

lemma adjacent_eq_of_x0_gt {x y : Vec} (h : Adjacent x y) (hgt : y 0 < x 0) :
    y = x - eVec 0 := by
  have := adjacent_eq_of_x0_lt (adjacent_symm h) hgt
  ext j; have := congrFun this j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega

lemma adjacent_zero_iff (v : Vec) :
    Adjacent 0 v ↔ ∃ (d : Fin 3) (s : Bool), v = if s then -eVec d else eVec d := by
  unfold Adjacent
  simp only [Fin.sum_univ_three, Pi.zero_apply, zero_sub, abs_neg]
  constructor
  · intro h
    have h0 := abs_nonneg (v 0)
    have h1 := abs_nonneg (v 1)
    have h2 := abs_nonneg (v 2)
    have hcases : (|v 0| = 1 ∧ |v 1| = 0 ∧ |v 2| = 0) ∨
        (|v 0| = 0 ∧ |v 1| = 1 ∧ |v 2| = 0) ∨
        (|v 0| = 0 ∧ |v 1| = 0 ∧ |v 2| = 1) := by omega
    rcases hcases with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
    · have hv1 : v 1 = 0 := abs_eq_zero.mp a1
      have hv2 : v 2 = 0 := abs_eq_zero.mp a2
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp a0 with hv0 | hv0
      · exact ⟨0, false, by ext ⟨j, hj⟩; interval_cases j <;> simp [eVec, hv0, hv1, hv2]⟩
      · exact ⟨0, true, by ext ⟨j, hj⟩; interval_cases j <;> simp [eVec, hv0, hv1, hv2]⟩
    · have hv0 : v 0 = 0 := abs_eq_zero.mp a0
      have hv2 : v 2 = 0 := abs_eq_zero.mp a2
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp a1 with hv1 | hv1
      · exact ⟨1, false, by ext ⟨j, hj⟩; interval_cases j <;> simp [eVec, hv0, hv1, hv2]⟩
      · exact ⟨1, true, by ext ⟨j, hj⟩; interval_cases j <;> simp [eVec, hv0, hv1, hv2]⟩
    · have hv0 : v 0 = 0 := abs_eq_zero.mp a0
      have hv1 : v 1 = 0 := abs_eq_zero.mp a1
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp a2 with hv2 | hv2
      · exact ⟨2, false, by ext ⟨j, hj⟩; interval_cases j <;> simp [eVec, hv0, hv1, hv2]⟩
      · exact ⟨2, true, by ext ⟨j, hj⟩; interval_cases j <;> simp [eVec, hv0, hv1, hv2]⟩
  · rintro ⟨⟨d, hd⟩, s, rfl⟩
    cases s <;> interval_cases d <;> simp [eVec]

lemma adjacent_of_diff {x y : Vec} {d : Fin 3} {s : Bool}
    (h : y - x = if s then -eVec d else eVec d) : Adjacent x y := by
  have h0 : Adjacent 0 (y - x) := (adjacent_zero_iff _).mpr ⟨d, s, h⟩
  simpa [sub_eq_add_neg, add_assoc] using adjacent_translate (t := x) h0

lemma adjacent_dirVec (b : Bool) : Adjacent 0 (dirVec b) := by
  cases b <;> simp [dirVec, Adjacent, Fin.sum_univ_three, eVec]

lemma finRotate_lt_eq {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    finRotate n i = ⟨i.val + 1, h⟩ := by
  cases n with
  | zero => exact absurd h (by omega)
  | succ m =>
    have hlt : i.val < m := by omega
    simpa using (finRotate_of_lt (n := m) hlt)

lemma finRotate_last_eq {n : ℕ} (hn : 0 < n) {i : Fin n} (h : i.val + 1 = n) :
    finRotate n i = ⟨0, hn⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    have hi : i = Fin.last m := Fin.ext (by change i.val = m; omega)
    rw [hi, finRotate_last]
    rfl

lemma finRotate_eq_add_one {n : ℕ} [NeZero n] (i : Fin n) : finRotate n i = i + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases h : i.val + 1 < n
  · rw [finRotate_lt_eq h]
    ext
    simp [Fin.val_add, Fin.val_one' (n := n), Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt h]
  · rw [finRotate_last_eq hn (by omega)]
    ext
    by_cases h1 : n = 1
    · subst h1; simp
    · simp [Fin.val_add, Fin.val_one' (n := n), Nat.mod_eq_of_lt (by omega : 1 < n),
        show i.val + 1 = n by omega]

lemma card_polygons_le (n : ℕ) [NeZero n] :
    ((polygonsFinite n).toFinset).card ≤ 6 ^ n := by
  let enc : (Fin n → Vec) → (Fin n → Fin 3 × Bool) := fun w i =>
    if h : ∃ d : Fin 3 × Bool, w (finRotate n i) - w i = if d.2 then -eVec d.1 else eVec d.1
    then Classical.choose h else (0, false)
  have hcard : Fintype.card (Fin n → Fin 3 × Bool) = 6 ^ n := by simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) ?_
  intro w hw u hu heq
  simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hw hu
  have hstep : ∀ i : Fin n, w (finRotate n i) - w i = u (finRotate n i) - u i := by
    intro i
    obtain ⟨dw, sw, hdw⟩ := (adjacent_zero_iff _).mp
      (by simpa only [sub_eq_add_neg, add_neg_cancel] using adjacent_sub_translate (t := w i) (hw.2.2.2 i))
    obtain ⟨du, su, hdu⟩ := (adjacent_zero_iff _).mp
      (by simpa only [sub_eq_add_neg, add_neg_cancel] using adjacent_sub_translate (t := u i) (hu.2.2.2 i))
    rw [← sub_eq_add_neg] at hdw hdu
    have h1 : enc w i = enc u i := congrFun heq i
    have hw_spec := Classical.choose_spec (show ∃ d : Fin 3 × Bool,
      w (finRotate n i) - w i = if d.2 then -eVec d.1 else eVec d.1 from ⟨(dw, sw), hdw⟩)
    have hu_spec := Classical.choose_spec (show ∃ d : Fin 3 × Bool,
      u (finRotate n i) - u i = if d.2 then -eVec d.1 else eVec d.1 from ⟨(du, su), hdu⟩)
    dsimp only [enc] at h1
    rw [dif_pos ⟨(dw, sw), hdw⟩, dif_pos ⟨(du, su), hdu⟩] at h1
    rw [hw_spec, h1, ← hu_spec]
  ext ⟨a, ha⟩ j
  induction a with
  | zero =>
    rw [hw.2.2.1 ⟨0, ha⟩ rfl, hu.2.2.1 ⟨0, ha⟩ rfl]
  | succ a ih =>
    have ha' : a < n := Nat.lt_of_succ_lt ha
    have hprev := ih ha'
    have hs := congrFun (hstep ⟨a, ha'⟩) j
    rw [finRotate_lt_eq (by dsimp; omega : (⟨a, ha'⟩ : Fin n).val + 1 < n)] at hs
    simp only [Pi.sub_apply] at hs
    omega

lemma polygonContacts_le {n : ℕ} {w : Fin n → Vec} (hw : w ∈ polygons n) :
    polygonContacts w ≤ 6 * n := by
  classical
  unfold polygonContacts
  let enc : Fin n × Fin n → Fin n × (Fin 3 × Bool) := fun p =>
    if h : ∃ d : Fin 3 × Bool, w p.2 - w p.1 = if d.2 then -eVec d.1 else eVec d.1
    then (p.1, Classical.choose h) else (p.1, (0, false))
  have hcard : Fintype.card (Fin n × (Fin 3 × Bool)) = 6 * n := by rw [Fintype.card_prod, Fintype.card_prod]; simp; ring
  rw [← hcard]
  refine Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) ?_
  intro p hp q hq heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have h1 : p.1 = q.1 := by
    have := congrArg Prod.fst heq
    dsimp only [enc] at this
    split_ifs at this <;> exact this
  have hd : ∀ (x : Fin n × Fin n), Adjacent (w x.1) (w x.2) →
      ∃ d : Fin 3 × Bool, w x.2 - w x.1 = if d.2 then -eVec d.1 else eVec d.1 := fun x hx => by
    obtain ⟨d, s, h⟩ := (adjacent_zero_iff _).mp
      (by simpa [sub_eq_add_neg] using adjacent_sub_translate (t := w x.1) hx)
    exact ⟨(d, s), h⟩
  have hdiff : w p.2 - w p.1 = w q.2 - w q.1 := by
    have h2 := congrArg Prod.snd heq
    dsimp only [enc] at h2
    rw [dif_pos (hd p hp.2.1), dif_pos (hd q hq.2.1)] at h2
    have hsp := Classical.choose_spec (hd p hp.2.1)
    have hsq := Classical.choose_spec (hd q hq.2.1)
    exact hsp.trans ((congrArg (fun d : Fin 3 × Bool => if d.2 then -eVec d.1 else eVec d.1) h2).trans hsq.symm)
  rw [h1] at hdiff
  have hw2 : w p.2 = w q.2 := by
    ext j; have := congrFun hdiff j; simp only [Pi.sub_apply] at this; omega
  exact Prod.ext h1 (hw.2.1 hw2)

lemma polygonSum_le {n : ℕ} [NeZero n] (b : ℝ) :
    polygonSum n b ≤ (6 : ℝ) ^ n * Real.exp (6 * |b| * (n : ℝ)) := by
  classical
  unfold polygonSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (polygonsFinite n)]
  calc ∑ w ∈ (polygonsFinite n).toFinset, Real.exp (b * (polygonContacts w : ℝ))
      ≤ ∑ _w ∈ (polygonsFinite n).toFinset, Real.exp (6 * |b| * (n : ℝ)) := by
        refine Finset.sum_le_sum fun w hw => Real.exp_le_exp.mpr ?_
        have hc : (polygonContacts w : ℝ) ≤ 6 * (n : ℝ) := by
          exact_mod_cast polygonContacts_le ((Set.Finite.mem_toFinset _).mp hw)
        calc b * (polygonContacts w : ℝ)
            ≤ |b| * (polygonContacts w : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self b) (Nat.cast_nonneg _)
          _ ≤ |b| * (6 * (n : ℝ)) := mul_le_mul_of_nonneg_left hc (abs_nonneg b)
          _ = 6 * |b| * (n : ℝ) := by ring
    _ = ((polygonsFinite n).toFinset.card : ℝ) * Real.exp (6 * |b| * (n : ℝ)) := by
        simp [nsmul_eq_mul]
    _ ≤ (6 : ℝ) ^ n * Real.exp (6 * |b| * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact_mod_cast card_polygons_le n

open scoped Classical in
lemma two_mul_polygonContacts {n : ℕ} (w : Fin n → Vec) :
    2 * polygonContacts w =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        Adjacent (w p.1) (w p.2) ∧ finRotate n p.1 ≠ p.2 ∧ finRotate n p.2 ≠ p.1).card := by
  unfold polygonContacts
  let A := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ Adjacent (w p.1) (w p.2) ∧ finRotate n p.1 ≠ p.2 ∧ finRotate n p.2 ≠ p.1
  let B := Finset.univ.filter fun p : Fin n × Fin n =>
    p.2 < p.1 ∧ Adjacent (w p.1) (w p.2) ∧ finRotate n p.1 ≠ p.2 ∧ finRotate n p.2 ≠ p.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2.1
  have hunion : A ∪ B = Finset.univ.filter fun p : Fin n × Fin n =>
      Adjacent (w p.1) (w p.2) ∧ finRotate n p.1 ≠ p.2 ∧ finRotate n p.2 ≠ p.1 := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact False.elim (adjacent_irrefl _ (heq ▸ h.1))
      · exact Or.inr ⟨hgt, h⟩
  have hcard : B.card = A.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact ⟨hp.1, adjacent_symm hp.2.1, hp.2.2.2, hp.2.2.1⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact ⟨hp.1, adjacent_symm hp.2.1, hp.2.2.2, hp.2.2.1⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard]
  ring

/-! ### Explicit rectangle witness showing `polygons (2 * k)` is nonempty for `k ≥ 2` -/

def rectPoly (k : ℕ) (i : Fin (2 * k)) : Vec :=
  if i.val < k then fun j => if j = 1 then (i.val : ℤ) else 0
  else fun j => if j = 0 then 1 else if j = 1 then ((2 * k - 1 - i.val : ℕ) : ℤ) else 0

lemma rectPoly_mem {k : ℕ} (hk : 2 ≤ k) : rectPoly k ∈ polygons (2 * k) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp only [rectPoly, hi, hj, ↓reduceIte] at h0 h1
    · ext; omega
    · omega
    · omega
    · ext; omega
  · intro i hi
    ext ⟨j, hj⟩
    simp only [rectPoly, hi, show 0 < k by omega, ↓reduceIte, Pi.zero_apply]
    interval_cases j <;> rfl
  · intro i
    unfold Adjacent
    rw [Fin.sum_univ_three]
    by_cases h1 : i.val + 1 < k
    · rw [finRotate_lt_eq (by omega : i.val + 1 < 2 * k)]
      simp only [rectPoly, show i.val < k by omega, h1, ↓reduceIte]
      simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      norm_num
    · by_cases h2 : i.val + 1 = k
      · rw [finRotate_lt_eq (by omega : i.val + 1 < 2 * k)]
        simp only [rectPoly, show i.val < k by omega, show ¬ (i.val + 1 < k) by omega, ↓reduceIte]
        simp only [show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
        have : 2 * k - 1 - (i.val + 1) = i.val := by omega
        rw [this]; norm_num
      · by_cases h3 : i.val + 1 < 2 * k
        · rw [finRotate_lt_eq h3]
          simp only [rectPoly, show ¬ (i.val < k) by omega, show ¬ (i.val + 1 < k) by omega,
            ↓reduceIte]
          simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          have : 2 * k - 1 - i.val = (2 * k - 1 - (i.val + 1)) + 1 := by omega
          rw [this]; push_cast; norm_num
        · have hi : i.val = 2 * k - 1 := by omega
          have heq : finRotate (2 * k) i = ⟨0, by omega⟩ := by
            exact finRotate_last_eq (by omega) (by omega)
          rw [heq]
          simp only [rectPoly, show ¬ (i.val < k) by omega, show 0 < k by omega, ↓reduceIte]
          simp only [show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          have : 2 * k - 1 - i.val = 0 := by omega
          rw [this]; norm_num

lemma polygonSum_pos {k : ℕ} (hk : 2 ≤ k) (b : ℝ) : 0 < polygonSum (2 * k) b := by
  classical
  unfold polygonSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (polygonsFinite (2 * k))]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨rectPoly k, (Set.Finite.mem_toFinset _).mpr (rectPoly_mem hk)⟩

/-! ### Symmetries: negation and `swap12` -/

lemma neg_mem_polygons {n : ℕ} {w : Fin n → Vec} (hw : w ∈ polygons n) :
    (fun i => -w i) ∈ polygons n := by
  refine ⟨hw.1, fun i j h => hw.2.1 (neg_injective h), ?_, fun i => adjacent_neg (hw.2.2.2 i)⟩
  intro i hi; simp [hw.2.2.1 i hi]

lemma neg_contacts {n : ℕ} (w : Fin n → Vec) :
    polygonContacts (fun i => -w i) = polygonContacts w := by
  have h2 : 2 * polygonContacts (fun i => -w i) = 2 * polygonContacts w := by
    classical
    rw [two_mul_polygonContacts, two_mul_polygonContacts]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, h1, h2⟩
      exact ⟨by simpa using adjacent_neg ha, h1, h2⟩
    · rintro ⟨ha, h1, h2⟩
      exact ⟨adjacent_neg ha, h1, h2⟩
  omega

lemma swap12_mem_polygons {n : ℕ} {w : Fin n → Vec} (hw : w ∈ polygons n) :
    (fun i => swap12 (w i)) ∈ polygons n := by
  refine ⟨hw.1, fun i j h => hw.2.1 (swap12_inj h), ?_, fun i => adjacent_swap12 (hw.2.2.2 i)⟩
  intro i hi; simp [hw.2.2.1 i hi, swap12_zero]

lemma swap12_contacts {n : ℕ} (w : Fin n → Vec) :
    polygonContacts (fun i => swap12 (w i)) = polygonContacts w := by
  have h2 : 2 * polygonContacts (fun i => swap12 (w i)) = 2 * polygonContacts w := by
    classical
    rw [two_mul_polygonContacts, two_mul_polygonContacts]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, h1, h2⟩
      exact ⟨by simpa [swap12_invol] using adjacent_swap12 ha, h1, h2⟩
    · rintro ⟨ha, h1, h2⟩
      exact ⟨adjacent_swap12 ha, h1, h2⟩
  omega

/-! ### Dihedral re-rooting action and unrooted polygon classes -/

def act {n : ℕ} [NeZero n] (r : Fin n) (s : Bool) (w : Fin n → Vec) : Fin n → Vec :=
  fun i => w (if s then r - i else i + r) - w r

lemma act_zero_false {n : ℕ} [NeZero n] {w : Fin n → Vec} (h0 : w 0 = 0) :
    act 0 false w = w := by
  ext i j; simp [act, h0]

lemma act_comp {n : ℕ} [NeZero n] (r1 r2 : Fin n) (s1 s2 : Bool) (w : Fin n → Vec) :
    act r2 s2 (act r1 s1 w) =
      act (if s1 then r1 - r2 else r2 + r1) (xor s1 s2) w := by
  ext i j
  cases s1 <;> cases s2 <;> simp only [act, Bool.false_eq_true, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.xor_false, Bool.xor_true, Pi.sub_apply]
  · rw [show i + r2 + r1 = i + (r2 + r1) by abel]; omega
  · rw [show r2 - i + r1 = r2 + r1 - i by abel]; omega
  · rw [show r1 - (i + r2) = r1 - r2 - i by abel]; omega
  · rw [show r1 - (r2 - i) = i + (r1 - r2) by abel]; omega

lemma act_mem_polygons {n : ℕ} [NeZero n] (r : Fin n) (s : Bool) {w : Fin n → Vec}
    (hw : w ∈ polygons n) : act r s w ∈ polygons n := by
  obtain ⟨hn, hinj, h0, hadj⟩ := hw
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro i j hij
    have hsub : w (if s then r - i else i + r) = w (if s then r - j else j + r) := by
      ext k; have hk := congrFun hij k; simp only [act, Pi.sub_apply] at hk; omega
    have harg := hinj hsub
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at harg
    · exact add_right_cancel harg
    · exact sub_right_injective harg
  · intro i hi
    have hi0 : i = 0 := Fin.ext hi
    subst hi0
    cases s <;> simp [act]
  · intro i
    rw [finRotate_eq_add_one]
    cases s <;> simp only [act, Bool.false_eq_true, ↓reduceIte]
    · apply adjacent_sub_translate
      have := hadj (i + r)
      rw [finRotate_eq_add_one] at this
      simpa [add_assoc, add_comm, add_left_comm] using this
    · apply adjacent_sub_translate
      apply adjacent_symm
      have := hadj (r - (i + 1))
      rw [finRotate_eq_add_one] at this
      have heq : r - (i + 1) + 1 = r - i := by abel
      rwa [heq] at this

lemma act_contacts {n : ℕ} [NeZero n] (r : Fin n) (s : Bool) (w : Fin n → Vec) :
    polygonContacts (act r s w) = polygonContacts w := by
  have h2 : 2 * polygonContacts (act r s w) = 2 * polygonContacts w := by
    classical
    rw [two_mul_polygonContacts, two_mul_polygonContacts]
    let π : Fin n ≃ Fin n := if s then Equiv.subLeft r else Equiv.addRight r
    refine Finset.card_bij (fun p _ => (π p.1, π p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hadj' : Adjacent (w (π p.1)) (w (π p.2)) := by
        have h := adjacent_translate (t := w r) hp.1
        cases s <;> simpa [act, π, sub_add_cancel] using h
      refine ⟨hadj', ?_, ?_⟩
      · intro heq
        rw [finRotate_eq_add_one] at heq hp
        cases s
        · have heq' : p.1 + r + 1 = p.2 + r := by simpa [π] using heq
          exact hp.2.1 (add_right_cancel (by rw [show p.1 + 1 + r = p.1 + r + 1 by abel, heq']))
        · have heq' : r - p.1 + 1 = r - p.2 := by simpa [π] using heq
          have h1 : p.2 + 1 = p.1 := by
            have := congrArg (fun x => r - x) heq'
            rw [sub_sub_cancel] at this
            rw [show r - (r - p.1 + 1) = p.1 - 1 by abel] at this
            exact eq_sub_iff_add_eq.mp this.symm
          exact hp.2.2 (by rw [finRotate_eq_add_one]; exact h1)
      · intro heq
        rw [finRotate_eq_add_one] at heq hp
        cases s
        · have heq' : p.2 + r + 1 = p.1 + r := by simpa [π] using heq
          have h1 : p.2 + 1 = p.1 := add_right_cancel (by rw [show p.2 + 1 + r = p.2 + r + 1 by abel, heq'])
          exact hp.2.2 (by rw [finRotate_eq_add_one]; exact h1)
        · have heq' : r - p.2 + 1 = r - p.1 := by simpa [π] using heq
          have h1 : p.1 + 1 = p.2 := by
            have := congrArg (fun x => r - x) heq'
            rw [sub_sub_cancel] at this
            rw [show r - (r - p.2 + 1) = p.2 - 1 by abel] at this
            exact eq_sub_iff_add_eq.mp this.symm
          exact hp.2.1 h1
    · intro p _ q _ h
      exact Prod.ext (π.injective (congrArg Prod.fst h)) (π.injective (congrArg Prod.snd h))
    · intro q hq
      refine ⟨(π.symm q.1, π.symm q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hadj' : Adjacent (act r s w (π.symm q.1)) (act r s w (π.symm q.2)) := by
        have h := adjacent_sub_translate (t := w r) hq.1
        cases s <;> simpa [act, π] using h
      refine ⟨hadj', ?_, ?_⟩
      · intro heq
        rw [finRotate_eq_add_one] at heq hq
        cases s
        · have heq' : q.1 + -r + 1 = q.2 + -r := by simpa [π, sub_eq_add_neg] using heq
          have h1 : q.1 + 1 = q.2 := by
            have := congrArg (· + r) heq'
            rw [show q.1 + -r + 1 + r = q.1 + 1 by abel, show q.2 + -r + r = q.2 by abel] at this
            exact this
          exact hq.2.1 h1
        · have heq' : r - q.1 + 1 = r - q.2 := by simpa [π, sub_eq_add_neg, add_comm] using heq
          have h1 : q.2 + 1 = q.1 := by
            have := congrArg (fun x => r - x) heq'
            rw [sub_sub_cancel, show r - (r - q.1 + 1) = q.1 - 1 by abel] at this
            exact eq_sub_iff_add_eq.mp this.symm
          exact hq.2.2 (by rw [finRotate_eq_add_one]; exact h1)
      · intro heq
        rw [finRotate_eq_add_one] at heq hq
        cases s
        · have heq' : q.2 + -r + 1 = q.1 + -r := by simpa [π, sub_eq_add_neg] using heq
          have h1 : q.2 + 1 = q.1 := by
            have := congrArg (· + r) heq'
            rw [show q.2 + -r + 1 + r = q.2 + 1 by abel, show q.1 + -r + r = q.1 by abel] at this
            exact this
          exact hq.2.2 (by rw [finRotate_eq_add_one]; exact h1)
        · have heq' : r - q.2 + 1 = r - q.1 := by simpa [π, sub_eq_add_neg, add_comm] using heq
          have h1 : q.1 + 1 = q.2 := by
            have := congrArg (fun x => r - x) heq'
            rw [sub_sub_cancel, show r - (r - q.2 + 1) = q.2 - 1 by abel] at this
            exact eq_sub_iff_add_eq.mp this.symm
          exact hq.2.1 h1
  omega

lemma act_inj {n : ℕ} [NeZero n] {w : Fin n → Vec} (hw : w ∈ polygons n) :
    Function.Injective fun p : Fin n × Bool => act p.1 p.2 w := by
  obtain ⟨hn, hinj, h0, _⟩ := hw
  have hfix : ∀ r s, act r s w = w → r = 0 ∧ s = false := by
    intro r s h
    have hwr : w r = 0 := by
      ext j
      let π : Fin n ≃ Fin n := if s then Equiv.subLeft r else Equiv.addRight r
      have hj : ∑ i : Fin n, w i j = ∑ i : Fin n, (act r s w i j + w r j) := by
        calc ∑ i : Fin n, w i j
            = ∑ i : Fin n, w (π i) j := (Fintype.sum_equiv π _ _ (fun _ => rfl)).symm
          _ = ∑ i : Fin n, (act r s w i j + w r j) :=
              Finset.sum_congr rfl fun i _ => by cases s <;> simp [act, π]
      rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hj
      have hn0 : (n : ℤ) ≠ 0 := by omega
      exact (mul_eq_zero.mp (by linarith : (n : ℤ) * w r j = 0)).resolve_left hn0
    have hr0 : r = 0 := hinj (hwr.trans (h0 0 rfl).symm)
    subst hr0
    refine ⟨rfl, ?_⟩
    cases s
    · rfl
    · have h11 : w (-1) = w 1 := by
        have := congrFun h 1
        simpa [act, h0 0 rfl] using this
      have hval := congrArg Fin.val (hinj h11)
      have h1lt : 1 < n := by omega
      simp [Fin.val_neg', Fin.val_one' (n := n), Nat.mod_eq_of_lt h1lt,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hval
      omega
  intro ⟨r1, s1⟩ ⟨r2, s2⟩ heq
  have hcomp := congrArg (act (if s1 then r1 else -r1) s1) heq
  rw [act_comp, act_comp] at hcomp
  have hL : act (if s1 then r1 - (if s1 then r1 else -r1) else (if s1 then r1 else -r1) + r1)
      (xor s1 s1) w = w := by
    cases s1 <;> simp [act_zero_false (h0 0 rfl)]
  rw [hL] at hcomp
  obtain ⟨hr, hs⟩ := hfix _ _ hcomp.symm
  cases s1 <;> cases s2 <;> simp at hr hs
  · have : r1 = r2 := by
      have := congrArg (· + r1) hr
      simpa [add_assoc, add_comm, add_left_comm] using this.symm
    exact Prod.ext this rfl
  · have : r1 = r2 := (sub_eq_zero.mp hr).symm
    exact Prod.ext this rfl

lemma act_neg {n : ℕ} [NeZero n] (r : Fin n) (s : Bool) (w : Fin n → Vec) :
    act r s (fun i => -w i) = fun i => -(act r s w i) := by
  ext i j; simp [act]; ring

lemma act_swap12 {n : ℕ} [NeZero n] (r : Fin n) (s : Bool) (w : Fin n → Vec) :
    act r s (fun i => swap12 (w i)) = fun i => swap12 (act r s w i) := by
  ext i j; simp [act, swap12_sub]

def EquivPoly {n : ℕ} [NeZero n] (w u : {w : Fin n → Vec // w ∈ polygons n}) : Prop :=
  ∃ (r : Fin n) (s : Bool), act r s w.1 = u.1

def polySetoid (n : ℕ) [NeZero n] : Setoid {w : Fin n → Vec // w ∈ polygons n} where
  r := EquivPoly
  iseqv := {
    refl := fun w => ⟨0, false, act_zero_false (w.2.2.2.1 0 rfl)⟩
    symm := by
      rintro w u ⟨r, s, h⟩
      refine ⟨if s then r else -r, s, ?_⟩
      rw [← h, act_comp]
      cases s <;> simp only [Bool.false_eq_true, Bool.xor_self, ↓reduceIte, sub_self, neg_add_cancel, act_zero_false (w.2.2.2.1 0 rfl)]
    trans := by
      rintro w u v ⟨r1, s1, h1⟩ ⟨r2, s2, h2⟩
      refine ⟨if s1 then r1 - r2 else r2 + r1, xor s1 s2, ?_⟩
      rw [← h2, ← h1, act_comp]
  }

abbrev QPoly (n : ℕ) [NeZero n] := Quotient (polySetoid n)

noncomputable instance instFintypePoly (n : ℕ) : Fintype {w : Fin n → Vec // w ∈ polygons n} :=
  (polygonsFinite n).fintype

noncomputable def qContacts {n : ℕ} [NeZero n] : QPoly n → ℕ :=
  Quotient.lift (fun w => polygonContacts w.1) (by
    rintro w u ⟨r, s, h⟩
    change polygonContacts w.1 = polygonContacts u.1
    rw [← h, act_contacts])

noncomputable def unrootedSum (n : ℕ) [NeZero n] (b : ℝ) : ℝ :=
  letI := Classical.decRel (polySetoid n).r
  ∑ c : QPoly n, Real.exp (b * (qContacts c : ℝ))

lemma polygonSum_eq_two_mul_unrootedSum (n : ℕ) [NeZero n] (b : ℝ) :
    polygonSum n b = (2 * (n : ℝ)) * unrootedSum n b := by
  classical
  unfold polygonSum unrootedSum
  rw [finsum_mem_eq_finite_toFinset_sum _ (polygonsFinite n)]
  have hsum : ∑ w ∈ (polygonsFinite n).toFinset, Real.exp (b * (polygonContacts w : ℝ)) =
      ∑ w : {w : Fin n → Vec // w ∈ polygons n}, Real.exp (b * (polygonContacts w.1 : ℝ)) := by
    refine Finset.sum_bij (fun w hw => ⟨w, (Set.Finite.mem_toFinset _).mp hw⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun w _ => ⟨w.1, (Set.Finite.mem_toFinset _).mpr w.2, rfl⟩) (fun _ _ => rfl)
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (polySetoid n))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using Quotient.inductionOn with
  | h w0 =>
    have hconst : ∀ w ∈ Finset.univ.filter (fun w => Quotient.mk (polySetoid n) w = ⟦w0⟧),
        Real.exp (b * (polygonContacts w.1 : ℝ)) = Real.exp (b * (qContacts ⟦w0⟧ : ℝ)) := by
      intro w hw
      have heq : EquivPoly w w0 := Quotient.exact (Finset.mem_filter.mp hw).2
      obtain ⟨r, s, hrs⟩ := heq
      change Real.exp (b * (polygonContacts w.1 : ℝ)) = Real.exp (b * (polygonContacts w0.1 : ℝ))
      rw [← hrs, act_contacts]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun w => Quotient.mk (polySetoid n) w = ⟦w0⟧).card = 2 * n := by
      have hf : Fintype.card (Fin n × Bool) = 2 * n := by simp [mul_comm]
      rw [← hf]
      refine (Finset.card_bij (fun p _ => ⟨act p.1 p.2 w0.1, act_mem_polygons p.1 p.2 w0.2⟩)
        ?_ ?_ ?_).symm
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Quotient.sound ((polySetoid n).symm ⟨p.1, p.2, rfl⟩)
      · intro p _ q _ h
        exact act_inj w0.2 (congrArg Subtype.val h)
      · intro w hw
        obtain ⟨r, s, hrs⟩ := Quotient.exact (Finset.mem_filter.mp hw).2
        have hsym := (polySetoid n).symm ⟨r, s, hrs⟩
        obtain ⟨r', s', hr'⟩ := hsym
        exact ⟨(r', s'), Finset.mem_univ _, Subtype.ext hr'⟩
    exact_mod_cast hcard

lemma unrootedSum_pos {k : ℕ} [NeZero k] (hk : 2 ≤ k) (b : ℝ) : 0 < unrootedSum (2 * k) b := by
  have hp := polygonSum_pos hk b
  rw [polygonSum_eq_two_mul_unrootedSum] at hp
  have hn : (0 : ℝ) < 2 * ((2 * k : ℕ) : ℝ) := by positivity
  exact (mul_pos_iff_of_pos_left hn).mp hp

/-! ### Canonical max-`x₀` and min-`x₀` representatives -/

def IsMaxRep {n : ℕ} [NeZero n] (w : Fin n → Vec) : Prop :=
  (∀ i : Fin n, w i 0 ≤ 0) ∧ ∃ d : Bool, w 1 = -dirVec d

def IsMinRep {n : ℕ} [NeZero n] (w : Fin n → Vec) : Prop :=
  (∀ i : Fin n, 0 ≤ w i 0) ∧ ∃ d : Bool, w 1 = dirVec d

lemma exists_maxRep {n : ℕ} [NeZero n] (w : {w : Fin n → Vec // w ∈ polygons n}) :
    ∃ u : {u : Fin n → Vec // u ∈ polygons n}, EquivPoly w u ∧ IsMaxRep u.1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨M, hM⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => w.1 i 0) hne
  let S0 := Finset.univ.filter fun i : Fin n => w.1 i 0 = w.1 M 0
  have hS0 : S0.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i1, hi1⟩ := Finset.exists_max_image S0 (fun i : Fin n => w.1 i 1) hS0
  let S1 := S0.filter fun i : Fin n => w.1 i 1 = w.1 i1 1
  have hS1 : S1.Nonempty := ⟨i1, Finset.mem_filter.mpr ⟨hi1.1, rfl⟩⟩
  obtain ⟨r, hr⟩ := Finset.exists_max_image S1 (fun i : Fin n => w.1 i 2) hS1
  have hr0 : w.1 r 0 = w.1 M 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr.1).1).2
  have hr1 : w.1 r 1 = w.1 i1 1 := (Finset.mem_filter.mp hr.1).2
  have hmax0 : ∀ i : Fin n, w.1 i 0 ≤ w.1 r 0 := fun i => (hM.2 i (Finset.mem_univ _)).trans_eq hr0.symm
  have hlex : ∀ i : Fin n, w.1 i 0 = w.1 r 0 →
      w.1 i 1 < w.1 r 1 ∨ (w.1 i 1 = w.1 r 1 ∧ w.1 i 2 ≤ w.1 r 2) := by
    intro i hi0
    have hiS0 : i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0.trans hr0⟩
    have hle1 : w.1 i 1 ≤ w.1 r 1 := (hi1.2 i hiS0).trans_eq hr1.symm
    rcases lt_or_eq_of_le hle1 with hlt | heq1
    · exact Or.inl hlt
    · right; refine ⟨heq1, hr.2 i (Finset.mem_filter.mpr ⟨hiS0, heq1.trans hr1⟩)⟩
  -- At least one of r + 1 and r - 1 has x₀ = w r 0
  have hn3 : 3 ≤ n := w.2.1
  have hadj_fwd : Adjacent (w.1 r) (w.1 (r + 1)) := by
    simpa [finRotate_eq_add_one] using w.2.2.2.2 r
  have hadj_bwd : Adjacent (w.1 r) (w.1 (r - 1)) := by
    apply adjacent_symm
    have := w.2.2.2.2 (r - 1)
    rw [finRotate_eq_add_one, sub_add_cancel] at this
    exact this
  have hne_nb : r + 1 ≠ r - 1 := by
    intro h
    have h2 : (1 : Fin n) = -1 := by
      have := add_left_cancel (show r + 1 = r + (-1) by simpa [sub_eq_add_neg] using h)
      exact this
    have hv := congrArg Fin.val h2
    simp [Fin.val_neg', Fin.val_one' (n := n), Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv
    omega
  have hex_s : ∃ s : Bool, w.1 (if s then r - 1 else r + 1) 0 = w.1 r 0 := by
    by_contra hnot
    push Not at hnot
    have hlt1 : w.1 (r + 1) 0 < w.1 r 0 := lt_of_le_of_ne (hmax0 _) (by simpa using hnot false)
    have hlt2 : w.1 (r - 1) 0 < w.1 r 0 := lt_of_le_of_ne (hmax0 _) (by simpa using hnot true)
    have e1 := adjacent_eq_of_x0_gt hadj_fwd hlt1
    have e2 := adjacent_eq_of_x0_gt hadj_bwd hlt2
    exact hne_nb (w.2.2.1 (e1.trans e2.symm))
  obtain ⟨s, hs⟩ := hex_s
  let u : {u : Fin n → Vec // u ∈ polygons n} := ⟨act r s w.1, act_mem_polygons r s w.2⟩
  refine ⟨u, ⟨r, s, rfl⟩, ?_, ?_⟩
  · intro i
    dsimp only [u, act]
    have := hmax0 (if s then r - i else i + r)
    change w.1 (if s then r - i else i + r) 0 - w.1 r 0 ≤ 0
    omega
  · let nb := if s then r - 1 else r + 1
    have hnb_eq : u.1 1 = w.1 nb - w.1 r := by
      cases s <;> simp [u, act, nb, add_comm]
    have hnb0 : u.1 1 0 = 0 := by
      rw [hnb_eq]; change w.1 nb 0 - w.1 r 0 = 0; dsimp only [nb]; omega
    have hadj01 : Adjacent 0 (u.1 1) := by
      have := u.2.2.2.2 0
      rw [u.2.2.2.1 0 rfl, finRotate_eq_add_one, zero_add] at this
      exact this
    obtain ⟨d, sg, hds⟩ := (adjacent_zero_iff (u.1 1)).mp hadj01
    have hl := hlex nb hs
    fin_cases d <;> cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hds
    · have := congrFun hds 0; simp [eVec, hnb0] at this
    · have := congrFun hds 0; simp [eVec, hnb0] at this
    · have := congrFun hds 1; simp [eVec, hnb_eq] at this
      rcases hl with h1 | ⟨h1, _⟩ <;> omega
    · exact ⟨false, by simpa [dirVec] using hds⟩
    · have h1 := congrFun hds 1; have h2 := congrFun hds 2
      simp [eVec, hnb_eq] at h1 h2
      rcases hl with h1' | ⟨_, h2'⟩ <;> omega
    · exact ⟨true, by simpa [dirVec] using hds⟩

lemma exists_minRep {n : ℕ} [NeZero n] (w : {w : Fin n → Vec // w ∈ polygons n}) :
    ∃ u : {u : Fin n → Vec // u ∈ polygons n}, EquivPoly w u ∧ IsMinRep u.1 := by
  let nw : {w : Fin n → Vec // w ∈ polygons n} := ⟨fun i => -w.1 i, neg_mem_polygons w.2⟩
  obtain ⟨u, ⟨r, s, hrs⟩, hu0, d, hud⟩ := exists_maxRep nw
  refine ⟨⟨fun i => -u.1 i, neg_mem_polygons u.2⟩, ⟨r, s, ?_⟩, ?_, d, ?_⟩
  · ext i j
    have := congrFun hrs i
    have hneg := congrFun (act_neg r s w.1) i
    rw [show (fun i => -w.1 i) = nw.1 from rfl, hrs] at hneg
    have h1 := congrFun hneg j
    simp only [Pi.neg_apply] at h1 ⊢
    omega
  · intro i; have := hu0 i; change 0 ≤ -u.1 i 0; omega
  · change -u.1 1 = dirVec d; rw [hud, neg_neg]

noncomputable def repMax {n : ℕ} [NeZero n] (c : QPoly n) :
    {w : Fin n → Vec // w ∈ polygons n} :=
  Classical.choose (exists_maxRep (Quotient.out c))

lemma repMax_mk {n : ℕ} [NeZero n] (c : QPoly n) : Quotient.mk (polySetoid n) (repMax c) = c := by
  have h := (Classical.choose_spec (exists_maxRep (Quotient.out c))).1
  exact (Quotient.sound ((polySetoid n).symm h)).trans (Quotient.out_eq c)

lemma repMax_spec {n : ℕ} [NeZero n] (c : QPoly n) : IsMaxRep (repMax c).1 :=
  (Classical.choose_spec (exists_maxRep (Quotient.out c))).2

noncomputable def repMin {n : ℕ} [NeZero n] (c : QPoly n) :
    {w : Fin n → Vec // w ∈ polygons n} :=
  Classical.choose (exists_minRep (Quotient.out c))

lemma repMin_mk {n : ℕ} [NeZero n] (c : QPoly n) : Quotient.mk (polySetoid n) (repMin c) = c := by
  have h := (Classical.choose_spec (exists_minRep (Quotient.out c))).1
  exact (Quotient.sound ((polySetoid n).symm h)).trans (Quotient.out_eq c)

lemma repMin_spec {n : ℕ} [NeZero n] (c : QPoly n) : IsMinRep (repMin c).1 :=
  (Classical.choose_spec (exists_minRep (Quotient.out c))).2

/-! ### Gluing two canonical representatives across `{x₀ = 1}` -/

def glueRaw (m n : ℕ) [NeZero m] [NeZero n]
    (d : Bool) (w : Fin (2 * m) → Vec) (u : Fin (2 * n) → Vec)
    (i : Fin (2 * m + 2 * n + 2)) : Vec :=
  if i.val = 0 then eVec 0 - dirVec d
  else if i.val ≤ 2 * m then w ⟨i.val % (2 * m), Nat.mod_lt _ (by have := NeZero.pos m; omega)⟩
  else if i.val = 2 * m + 1 then eVec 0
  else (eVec 0 + eVec 0 - dirVec d) +
    u ⟨(i.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by have := NeZero.pos n; omega)⟩

def glue (m n : ℕ) [NeZero m] [NeZero n]
    (d : Bool) (w : Fin (2 * m) → Vec) (u : Fin (2 * n) → Vec)
    (i : Fin (2 * m + 2 * n + 2)) : Vec :=
  glueRaw m n d w u i - (eVec 0 - dirVec d)

lemma glueRaw_x0_le_zero {m n : ℕ} [NeZero m] [NeZero n] {d : Bool}
    {w : Fin (2 * m) → Vec} {u : Fin (2 * n) → Vec}
    (hw : ∀ j, w j 0 ≤ 0) (hu : ∀ j, 0 ≤ u j 0) (i : Fin (2 * m + 2 * n + 2)) :
    glueRaw m n d w u i 0 ≤ 0 ↔ 1 ≤ i.val ∧ i.val ≤ 2 * m := by
  unfold glueRaw
  split_ifs with h0 hL hM
  · simp [eVec0_zero, dirVec_zero]; omega
  · exact ⟨fun _ => ⟨by omega, hL⟩, fun _ => hw _⟩
  · simp [eVec0_zero]; omega
  · have := hu ⟨(i.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by have := NeZero.pos n; omega)⟩
    simp only [Pi.add_apply, Pi.sub_apply, eVec0_zero, dirVec_zero]
    omega

lemma glueRaw_x0_eq_one {m n : ℕ} [NeZero m] [NeZero n] {d : Bool}
    {w : Fin (2 * m) → Vec} {u : Fin (2 * n) → Vec}
    (hw : ∀ j, w j 0 ≤ 0) (hu : ∀ j, 0 ≤ u j 0) (i : Fin (2 * m + 2 * n + 2)) :
    glueRaw m n d w u i 0 = 1 ↔ i.val = 0 ∨ i.val = 2 * m + 1 := by
  unfold glueRaw
  split_ifs with h0 hL hM
  · simp [eVec0_zero, dirVec_zero, h0]
  · have := hw ⟨i.val % (2 * m), Nat.mod_lt _ (by have := NeZero.pos m; omega)⟩
    constructor <;> intro h <;> omega
  · simp [eVec0_zero, hM]
  · have := hu ⟨(i.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by have := NeZero.pos n; omega)⟩
    simp only [Pi.add_apply, Pi.sub_apply, eVec0_zero, dirVec_zero]
    constructor <;> intro h <;> omega

lemma glueRaw_x0_ge_two {m n : ℕ} [NeZero m] [NeZero n] {d : Bool}
    {w : Fin (2 * m) → Vec} {u : Fin (2 * n) → Vec}
    (hw : ∀ j, w j 0 ≤ 0) (hu : ∀ j, 0 ≤ u j 0) (i : Fin (2 * m + 2 * n + 2)) :
    2 ≤ glueRaw m n d w u i 0 ↔ 2 * m + 2 ≤ i.val := by
  unfold glueRaw
  split_ifs with h0 hL hM
  · simp [eVec0_zero, dirVec_zero]; omega
  · have := hw ⟨i.val % (2 * m), Nat.mod_lt _ (by have := NeZero.pos m; omega)⟩
    constructor <;> intro h <;> omega
  · simp [eVec0_zero]; omega
  · have := hu ⟨(i.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by have := NeZero.pos n; omega)⟩
    simp only [Pi.add_apply, Pi.sub_apply, eVec0_zero, dirVec_zero]
    constructor <;> intro h <;> omega

lemma glue_mem_polygons {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (d : Bool) {w : Fin (2 * m) → Vec} {u : Fin (2 * n) → Vec}
    (hw : w ∈ polygons (2 * m)) (hu : u ∈ polygons (2 * n))
    (hw0 : ∀ j, w j 0 ≤ 0) (hw1 : w 1 = -dirVec d)
    (hu0 : ∀ j, 0 ≤ u j 0) (hu1 : u 1 = dirVec d) :
    glue m n d w u ∈ polygons (2 * m + 2 * n + 2) := by
  let N := 2 * m + 2 * n + 2
  have hraw_inj : Function.Injective (glueRaw m n d w u) := by
    intro i j hij
    have hx0 : glueRaw m n d w u i 0 = glueRaw m n d w u j 0 := congrFun hij 0
    have hL : (1 ≤ i.val ∧ i.val ≤ 2 * m) ↔ (1 ≤ j.val ∧ j.val ≤ 2 * m) :=
      (glueRaw_x0_le_zero (d := d) hw0 hu0 i).symm.trans (by rw [hx0]; exact glueRaw_x0_le_zero hw0 hu0 j)
    have hM : (i.val = 0 ∨ i.val = 2 * m + 1) ↔ (j.val = 0 ∨ j.val = 2 * m + 1) :=
      (glueRaw_x0_eq_one (d := d) hw0 hu0 i).symm.trans (by rw [hx0]; exact glueRaw_x0_eq_one hw0 hu0 j)
    have hR : 2 * m + 2 ≤ i.val ↔ 2 * m + 2 ≤ j.val :=
      (glueRaw_x0_ge_two (d := d) hw0 hu0 i).symm.trans (by rw [hx0]; exact glueRaw_x0_ge_two hw0 hu0 j)
    by_cases hi0 : i.val = 0
    · have hjM : j.val = 0 ∨ j.val = 2 * m + 1 := hM.mp (Or.inl hi0)
      rcases hjM with hj0 | hj1
      · exact Fin.ext (hi0.trans hj0.symm)
      · exfalso
        have hij' := hij
        simp only [glueRaw, hi0, hj1, ↓reduceIte, show ¬ (2 * m + 1 = 0) by omega,
          show ¬ (2 * m + 1 ≤ 2 * m) by omega] at hij'
        have h1 : dirVec d = 0 := by ext k; have hk := congrFun hij' k; simp only [Pi.sub_apply] at hk; simp only [Pi.zero_apply]; omega
        exact dirVec_ne_neg d d (by rw [h1, neg_zero])
    · by_cases hiL : i.val ≤ 2 * m
      · have hjL : 1 ≤ j.val ∧ j.val ≤ 2 * m := hL.mp ⟨by omega, hiL⟩
        simp only [glueRaw, hi0, hiL, show j.val ≠ 0 by omega, hjL.2, ↓reduceIte] at hij
        have hmod := congrArg Fin.val (hw.2.1 hij)
        dsimp only at hmod
        have hi_eq : i.val % (2 * m) = if i.val = 2 * m then 0 else i.val := by
          split_ifs with he
          · simp [he]
          · exact Nat.mod_eq_of_lt (by omega)
        have hj_eq : j.val % (2 * m) = if j.val = 2 * m then 0 else j.val := by
          split_ifs with he
          · simp [he]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hi_eq, hj_eq] at hmod
        split_ifs at hmod <;> exact Fin.ext (by omega)
      · by_cases hiM : i.val = 2 * m + 1
        · have hjM : j.val = 0 ∨ j.val = 2 * m + 1 := hM.mp (Or.inr hiM)
          rcases hjM with hj0 | hj1
          · exfalso
            have hij' := hij
            simp only [glueRaw, hiM, hj0, ↓reduceIte, show ¬ (2 * m + 1 = 0) by omega,
              show ¬ (2 * m + 1 ≤ 2 * m) by omega] at hij'
            have h1 : dirVec d = 0 := by ext k; have hk := congrFun hij' k; simp only [Pi.sub_apply] at hk; simp only [Pi.zero_apply]; omega
            exact dirVec_ne_neg d d (by rw [h1, neg_zero])
          · exact Fin.ext (hiM.trans hj1.symm)
        · have hjR : 2 * m + 2 ≤ j.val := hR.mp (by omega)
          simp only [glueRaw, hi0, hiL, hiM, show j.val ≠ 0 by omega, show ¬ (j.val ≤ 2 * m) by omega,
            show j.val ≠ 2 * m + 1 by omega, ↓reduceIte] at hij
          have hsub : u ⟨(i.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
              u ⟨(j.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
            ext k; have := congrFun hij k; simp only [Pi.add_apply] at this; omega
          have hmod := congrArg Fin.val (hu.2.1 hsub)
          dsimp only at hmod
          have hi_eq : (i.val - (2 * m + 1)) % (2 * n) =
              if i.val = 2 * m + 2 * n + 1 then 0 else i.val - (2 * m + 1) := by
            split_ifs with he
            · rw [show i.val - (2 * m + 1) = 2 * n by omega, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          have hj_eq : (j.val - (2 * m + 1)) % (2 * n) =
              if j.val = 2 * m + 2 * n + 1 then 0 else j.val - (2 * m + 1) := by
            split_ifs with he
            · rw [show j.val - (2 * m + 1) = 2 * n by omega, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [hi_eq, hj_eq] at hmod
          split_ifs at hmod <;> exact Fin.ext (by omega)
  refine ⟨by omega, fun i j h => hraw_inj (sub_left_injective h), ?_, ?_⟩
  · intro i hi
    have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp [glue, glueRaw]
  · intro i
    apply adjacent_sub_translate
    by_cases h0 : i.val = 0
    · have hrot : finRotate N i = ⟨1, by omega⟩ := by
        ext; rw [finRotate_lt_eq (by omega : i.val + 1 < N)]; simp [h0]
      rw [hrot]
      simp only [glueRaw, h0, show ¬ (1 = 0) by omega, show 1 ≤ 2 * m by omega, ↓reduceIte]
      have h1mod : (⟨1 % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = 1 := by
        ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m), Fin.val_one' (n := 2 * m)]
      rw [h1mod, hw1]
      apply adjacent_of_diff (d := 0) (s := true)
      ext k; simp only [↓reduceIte, Pi.sub_apply, Pi.neg_apply]; omega
    · by_cases hL1 : i.val < 2 * m
      · have hrot : finRotate N i = ⟨i.val + 1, by omega⟩ := by
          ext; rw [finRotate_lt_eq (by omega : i.val + 1 < N)]
        rw [hrot]
        simp only [glueRaw, h0, show i.val ≤ 2 * m by omega, show ¬ (i.val + 1 = 0) by omega,
          show i.val + 1 ≤ 2 * m by omega, ↓reduceIte]
        have hstep := hw.2.2.2 ⟨i.val, by omega⟩
        by_cases hL1' : i.val + 1 < 2 * m
        · rw [finRotate_lt_eq (show (⟨i.val, by omega⟩ : Fin (2 * m)).val + 1 < 2 * m from hL1')] at hstep
          have ha1 : (⟨i.val % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨i.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          have ha2 : (⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨i.val + 1, hL1'⟩ := Fin.ext (Nat.mod_eq_of_lt hL1')
          simpa [ha1, ha2] using hstep
        · have heq : i.val + 1 = 2 * m := by omega
          rw [finRotate_last_eq (by omega) (show (⟨i.val, by omega⟩ : Fin (2 * m)).val + 1 = 2 * m from heq)] at hstep
          have ha1 : (⟨i.val % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨i.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          have ha2 : (⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext (by simp [heq])
          simpa [ha1, ha2] using hstep
      · by_cases hL2 : i.val = 2 * m
        · have hrot : finRotate N i = ⟨2 * m + 1, by omega⟩ := by
            ext; rw [finRotate_lt_eq (by omega : i.val + 1 < N)]; simp [hL2]
          rw [hrot]
          simp only [glueRaw, hL2, show ¬ (2 * m = 0) by omega, show 2 * m ≤ 2 * m by omega,
            show ¬ (2 * m + 1 = 0) by omega, show ¬ (2 * m + 1 ≤ 2 * m) by omega, ↓reduceIte]
          have h0mod : (⟨(2 * m) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = 0 := by
            ext; simp
          rw [h0mod, hw.2.2.1 0 rfl]
          apply adjacent_of_diff (d := 0) (s := false)
          simp
        · by_cases hM : i.val = 2 * m + 1
          · have hrot : finRotate N i = ⟨2 * m + 2, by omega⟩ := by
              ext; rw [finRotate_lt_eq (by omega : i.val + 1 < N)]; simp [hM]
            rw [hrot]
            simp only [glueRaw, hM, show ¬ (2 * m + 1 = 0) by omega,
              show ¬ (2 * m + 1 ≤ 2 * m) by omega, show ¬ (2 * m + 2 = 0) by omega,
              show ¬ (2 * m + 2 ≤ 2 * m) by omega, show ¬ (2 * m + 2 = 2 * m + 1) by omega,
              ↓reduceIte]
            have h1mod : (⟨(2 * m + 2 - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = 1 := by
              ext; simp [show 2 * m + 2 - (2 * m + 1) = 1 by omega,
                Nat.mod_eq_of_lt (by omega : 1 < 2 * n), Fin.val_one' (n := 2 * n)]
            rw [h1mod, hu1]
            apply adjacent_of_diff (d := 0) (s := false)
            ext k; simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.sub_apply]; omega
          · by_cases hR1 : i.val < 2 * m + 2 * n + 1
            · have hrot : finRotate N i = ⟨i.val + 1, by omega⟩ := by
                ext; rw [finRotate_lt_eq (by omega : i.val + 1 < N)]
              rw [hrot]
              simp only [glueRaw, h0, hL1, hM, show ¬ (i.val ≤ 2 * m) by omega,
                show ¬ (i.val + 1 = 0) by omega, show ¬ (i.val + 1 ≤ 2 * m) by omega,
                show ¬ (i.val + 1 = 2 * m + 1) by omega, ↓reduceIte]
              apply adjacent_add_left
              have hsub : i.val - (2 * m + 1) < 2 * n := by omega
              have hstep := hu.2.2.2 ⟨i.val - (2 * m + 1), hsub⟩
              by_cases hlast : i.val - (2 * m + 1) + 1 < 2 * n
              · rw [finRotate_lt_eq hlast] at hstep
                convert hstep using 2 <;> ext <;>
                  simp [Nat.mod_eq_of_lt hsub,
                    show i.val + 1 - (2 * m + 1) = i.val - (2 * m + 1) + 1 by omega,
                    Nat.mod_eq_of_lt hlast]
              · have heq : i.val - (2 * m + 1) = 2 * n - 1 := by omega
                have hfl : finRotate (2 * n) ⟨i.val - (2 * m + 1), hsub⟩ = ⟨0, by omega⟩ := by
                  exact finRotate_last_eq (by omega) (by dsimp; omega)
                rw [hfl] at hstep
                convert hstep using 2
                · ext; simp [Nat.mod_eq_of_lt hsub]
                · ext; simp [show i.val + 1 - (2 * m + 1) = 2 * n by omega]
            · have hlast : i.val = 2 * m + 2 * n + 1 := by omega
              have hrot : finRotate N i = ⟨0, by omega⟩ := by
                exact finRotate_last_eq (by omega) (by omega)
              rw [hrot]
              simp only [glueRaw, hlast, show ¬ (2 * m + 2 * n + 1 = 0) by omega,
                show ¬ (2 * m + 2 * n + 1 ≤ 2 * m) by omega,
                show ¬ (2 * m + 2 * n + 1 = 2 * m + 1) by omega, ↓reduceIte]
              have h0mod : (⟨(2 * m + 2 * n + 1 - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = 0 := by
                ext; simp [show 2 * m + 2 * n + 1 - (2 * m + 1) = 2 * n by omega]
              rw [h0mod, hu.2.2.1 0 rfl, add_zero]
              apply adjacent_of_diff (d := 0) (s := true)
              ext k; simp only [↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; omega

lemma glue_contacts {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (d : Bool) {w : Fin (2 * m) → Vec} {u : Fin (2 * n) → Vec}
    (hw : w ∈ polygons (2 * m)) (hu : u ∈ polygons (2 * n))
    (hw0 : ∀ j, w j 0 ≤ 0) (hw1 : w 1 = -dirVec d)
    (hu0 : ∀ j, 0 ≤ u j 0) (hu1 : u 1 = dirVec d) :
    polygonContacts (glue m n d w u) = polygonContacts w + polygonContacts u + 3 := by
  classical
  let N := 2 * m + 2 * n + 2
  have h2 : 2 * polygonContacts (glue m n d w u) =
      2 * polygonContacts w + 2 * polygonContacts u + 6 := by
    rw [two_mul_polygonContacts, two_mul_polygonContacts, two_mul_polygonContacts]
    let S := Finset.univ.filter fun p : Fin N × Fin N =>
      Adjacent (glue m n d w u p.1) (glue m n d w u p.2) ∧
        finRotate N p.1 ≠ p.2 ∧ finRotate N p.2 ≠ p.1
    let SL := Finset.univ.filter fun p : Fin (2 * m) × Fin (2 * m) =>
      Adjacent (w p.1) (w p.2) ∧ finRotate (2 * m) p.1 ≠ p.2 ∧ finRotate (2 * m) p.2 ≠ p.1
    let SR := Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      Adjacent (u p.1) (u p.2) ∧ finRotate (2 * n) p.1 ≠ p.2 ∧ finRotate (2 * n) p.2 ≠ p.1
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    let iL : Fin N := ⟨2 * m, by omega⟩
    let iM : Fin N := ⟨2 * m + 1, by omega⟩
    let iR1 : Fin N := ⟨2 * m + 2, by omega⟩
    let iRL : Fin N := ⟨2 * m + 2 * n + 1, by omega⟩
    let embL : Fin (2 * m) ↪ Fin N := ⟨fun j => ⟨if j.val = 0 then 2 * m else j.val, by have := j.isLt; split_ifs <;> omega⟩,
      fun a b h => by
        have hv := congrArg Fin.val h; dsimp only at hv
        have ha := a.isLt; have hb := b.isLt
        split_ifs at hv <;> exact Fin.ext (by omega)⟩
    let embR : Fin (2 * n) ↪ Fin N := ⟨fun j => ⟨if j.val = 0 then 2 * m + 2 * n + 1 else 2 * m + 1 + j.val,
        by have := j.isLt; split_ifs <;> omega⟩,
      fun a b h => by
        have hv := congrArg Fin.val h; dsimp only at hv
        have ha := a.isLt; have hb := b.isLt
        split_ifs at hv <;> exact Fin.ext (by omega)⟩
    have hembL_val : ∀ j : Fin (2 * m), glueRaw m n d w u (embL j) = w j := by
      intro j
      have hjlt := j.isLt
      have hv : (embL j).val = if j.val = 0 then 2 * m else j.val := rfl
      by_cases hj : j.val = 0
      · rw [if_pos hj] at hv
        unfold glueRaw; simp only [hv, show ¬ (2 * m = 0) by omega, le_rfl, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_self, hj]
      · rw [if_neg hj] at hv
        unfold glueRaw; simp only [hv, hj, show j.val ≤ 2 * m by omega, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt hjlt
    have hembR_val : ∀ j : Fin (2 * n),
        glueRaw m n d w u (embR j) = (eVec 0 + eVec 0 - dirVec d) + u j := by
      intro j
      have hjlt := j.isLt
      have hv : (embR j).val = if j.val = 0 then 2 * m + 2 * n + 1 else 2 * m + 1 + j.val := rfl
      by_cases hj : j.val = 0
      · rw [if_pos hj] at hv
        unfold glueRaw; simp only [hv, show ¬ (2 * m + 2 * n + 1 = 0) by omega,
          show ¬ (2 * m + 2 * n + 1 ≤ 2 * m) by omega,
          show ¬ (2 * m + 2 * n + 1 = 2 * m + 1) by omega, ↓reduceIte]
        congr 1; congr 1; apply Fin.ext; dsimp only
        rw [show 2 * m + 2 * n + 1 - (2 * m + 1) = 2 * n by omega, Nat.mod_self, hj]
      · rw [if_neg hj] at hv
        unfold glueRaw; simp only [hv, show ¬ (2 * m + 1 + j.val = 0) by omega,
          show ¬ (2 * m + 1 + j.val ≤ 2 * m) by omega,
          show ¬ (2 * m + 1 + j.val = 2 * m + 1) by omega, ↓reduceIte]
        congr 1; congr 1; apply Fin.ext; dsimp only
        rw [show 2 * m + 1 + j.val - (2 * m + 1) = j.val by omega]; exact Nat.mod_eq_of_lt hjlt
    have hembL_val_eq : ∀ a : Fin (2 * m), (embL a).val = if a.val = 0 then 2 * m else a.val := fun _ => rfl
    have hembR_val_eq : ∀ a : Fin (2 * n), (embR a).val = if a.val = 0 then 2 * m + 2 * n + 1 else 2 * m + 1 + a.val := fun _ => rfl
    have hrot_embL : ∀ a b : Fin (2 * m),
        finRotate N (embL a) = embL b ↔ finRotate (2 * m) a = b ∧ ¬ (a.val = 0 ∧ b.val = 1) := by
      intro a b
      have ha_lt := a.isLt; have hb_lt := b.isLt
      have hvb := hembL_val_eq b
      by_cases ha : a.val = 0
      · have hva : (embL a).val = 2 * m := by rw [hembL_val_eq, if_pos ha]
        have hL : (finRotate N (embL a)).val = 2 * m + 1 := by
          have h1 := congrArg Fin.val (finRotate_lt_eq (i := embL a) (by rw [hva]; omega))
          dsimp only at h1; rw [h1, hva]
        have hne : finRotate N (embL a) ≠ embL b := by
          intro e; have hv := congrArg Fin.val e; rw [hL, hvb] at hv; split_ifs at hv <;> omega
        refine ⟨fun e => absurd e hne, ?_⟩
        rintro ⟨hf, hn⟩
        have hb : b.val = 1 := by
          have h1 := congrArg Fin.val (finRotate_lt_eq (i := a) (by omega))
          dsimp only at h1; rw [hf] at h1; omega
        exact absurd ⟨ha, hb⟩ hn
      · by_cases hal : a.val = 2 * m - 1
        · have hva : (embL a).val = 2 * m - 1 := by rw [hembL_val_eq, if_neg ha, hal]
          have hL : (finRotate N (embL a)).val = 2 * m := by
            have h1 := congrArg Fin.val (finRotate_lt_eq (i := embL a) (by rw [hva]; omega))
            dsimp only at h1; rw [h1, hva]; omega
          have h1 : finRotate (2 * m) a = ⟨0, by omega⟩ := finRotate_last_eq (by omega) (by omega)
          constructor
          · intro e
            have hv := congrArg Fin.val e; rw [hL, hvb] at hv
            have hb0 : b.val = 0 := by by_contra h; rw [if_neg h] at hv; omega
            exact ⟨by rw [h1]; exact Fin.ext hb0.symm, by omega⟩
          · rintro ⟨hf, _⟩
            have hb0 : b.val = 0 := by rw [h1] at hf; exact (congrArg Fin.val hf).symm
            exact Fin.ext (by rw [hL, hvb, if_pos hb0])
        · have hva : (embL a).val = a.val := by rw [hembL_val_eq, if_neg ha]
          have hlt : a.val + 1 < 2 * m := by omega
          have hL : (finRotate N (embL a)).val = a.val + 1 := by
            have h1 := congrArg Fin.val (finRotate_lt_eq (i := embL a) (by rw [hva]; omega))
            dsimp only at h1; rw [h1, hva]
          have h1 : (finRotate (2 * m) a).val = a.val + 1 := congrArg Fin.val (finRotate_lt_eq hlt)
          constructor
          · intro e
            have hv := congrArg Fin.val e; rw [hL, hvb] at hv
            have hb : b.val = a.val + 1 := by split_ifs at hv <;> omega
            exact ⟨Fin.ext (by rw [h1, hb]), by omega⟩
          · rintro ⟨hf, _⟩
            have hb : b.val = a.val + 1 := by have := congrArg Fin.val hf; rw [h1] at this; exact this.symm
            exact Fin.ext (by rw [hL, hvb, if_neg (by omega), hb])
    have hrot_embR : ∀ a b : Fin (2 * n),
        finRotate N (embR a) = embR b ↔ finRotate (2 * n) a = b ∧ ¬ (a.val = 0 ∧ b.val = 1) := by
      intro a b
      have ha_lt := a.isLt; have hb_lt := b.isLt
      have hvb := hembR_val_eq b
      by_cases ha : a.val = 0
      · have hva : (embR a).val = 2 * m + 2 * n + 1 := by rw [hembR_val_eq, if_pos ha]
        have hL : (finRotate N (embR a)).val = 0 :=
          congrArg Fin.val (finRotate_last_eq (i := embR a) (by omega) (by rw [hva]))
        have hne : finRotate N (embR a) ≠ embR b := by
          intro e; have hv := congrArg Fin.val e; rw [hL, hvb] at hv; split_ifs at hv <;> omega
        refine ⟨fun e => absurd e hne, ?_⟩
        rintro ⟨hf, hn⟩
        have hb : b.val = 1 := by
          have h1 := congrArg Fin.val (finRotate_lt_eq (i := a) (by omega))
          dsimp only at h1; rw [hf] at h1; omega
        exact absurd ⟨ha, hb⟩ hn
      · by_cases hal : a.val = 2 * n - 1
        · have hva : (embR a).val = 2 * m + 2 * n := by rw [hembR_val_eq, if_neg ha, hal]; omega
          have hL : (finRotate N (embR a)).val = 2 * m + 2 * n + 1 := by
            have h1 := congrArg Fin.val (finRotate_lt_eq (i := embR a) (by rw [hva]; omega))
            dsimp only at h1; rw [h1, hva]
          have h1 : finRotate (2 * n) a = ⟨0, by omega⟩ := finRotate_last_eq (by omega) (by omega)
          constructor
          · intro e
            have hv := congrArg Fin.val e; rw [hL, hvb] at hv
            have hb0 : b.val = 0 := by by_contra h; rw [if_neg h] at hv; omega
            exact ⟨by rw [h1]; exact Fin.ext hb0.symm, by omega⟩
          · rintro ⟨hf, _⟩
            have hb0 : b.val = 0 := by rw [h1] at hf; exact (congrArg Fin.val hf).symm
            exact Fin.ext (by rw [hL, hvb, if_pos hb0])
        · have hva : (embR a).val = 2 * m + 1 + a.val := by rw [hembR_val_eq, if_neg ha]
          have hlt : a.val + 1 < 2 * n := by omega
          have hL : (finRotate N (embR a)).val = 2 * m + 1 + (a.val + 1) := by
            have h1 := congrArg Fin.val (finRotate_lt_eq (i := embR a) (by rw [hva]; omega))
            dsimp only at h1; rw [h1, hva]; omega
          have h1 : (finRotate (2 * n) a).val = a.val + 1 := congrArg Fin.val (finRotate_lt_eq hlt)
          constructor
          · intro e
            have hv := congrArg Fin.val e; rw [hL, hvb] at hv
            have hb : b.val = a.val + 1 := by split_ifs at hv <;> omega
            exact ⟨Fin.ext (by rw [h1, hb]), by omega⟩
          · rintro ⟨hf, _⟩
            have hb : b.val = a.val + 1 := by have := congrArg Fin.val hf; rw [h1] at this; exact this.symm
            exact Fin.ext (by rw [hL, hvb, if_neg (by omega), hb])
    -- Decompose S into three disjoint sets: S_L, S_R, and the 6 extra pairs!
    let extra : Finset (Fin N × Fin N) := {(i0, iM), (iM, i0), (i1, iL), (iL, i1), (iR1, iRL), (iRL, iR1)}
    let S_L := SL.image fun p => (embL p.1, embL p.2)
    let S_R := SR.image fun p => (embR p.1, embR p.2)
    have hS_eq : S = (S_L ∪ S_R) ∪ extra := by
      ext ⟨a, b⟩
      have ha_lt := a.isLt; have hb_lt := b.isLt
      simp only [S, S_L, S_R, SL, SR, extra, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      have hadj_iff : Adjacent (glue m n d w u a) (glue m n d w u b) ↔
          Adjacent (glueRaw m n d w u a) (glueRaw m n d w u b) :=
        ⟨fun h => by simpa [glue, sub_add_cancel] using adjacent_translate (t := eVec 0 - dirVec d) h,
         fun h => adjacent_sub_translate h⟩
      rw [hadj_iff]
      constructor
      · rintro ⟨hadj, hr1, hr2⟩
        by_cases ha0 : a.val = 0
        · have hbM : b.val = 2 * m + 1 := by
            by_cases hb0 : b.val = 0
            · exact absurd (Fin.ext (ha0.trans hb0.symm) ▸ hadj) (adjacent_irrefl _)
            · by_cases hbL : b.val ≤ 2 * m
              · have hlt : glueRaw m n d w u b 0 < glueRaw m n d w u a 0 := by
                  have := (glueRaw_x0_le_zero (d := d) hw0 hu0 b).mpr ⟨by omega, hbL⟩
                  have ha1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 a).mpr (Or.inl ha0)
                  omega
                have hb_eq := adjacent_eq_of_x0_gt hadj hlt
                simp only [glueRaw, ha0, hb0, hbL, ↓reduceIte, sub_self] at hb_eq
                have hw_eq : w ⟨b.val % (2 * m), Nat.mod_lt _ (by omega)⟩ = w 1 := by
                  rw [hw1]; ext k; have := congrFun hb_eq k; simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢; omega
                have hv := congrArg Fin.val (hw.2.1 hw_eq)
                dsimp only at hv
                have hb1 : b.val = 1 := by
                  by_cases hbe : b.val = 2 * m
                  · rw [hbe, Nat.mod_self] at hv; simp [Fin.val_one' (n := 2 * m), Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] at hv
                  · rw [Nat.mod_eq_of_lt (by omega : b.val < 2 * m)] at hv
                    simp [Fin.val_one' (n := 2 * m), Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] at hv; omega
                exfalso; apply hr1; ext; rw [finRotate_lt_eq (by omega : a.val + 1 < N)]; dsimp; omega
              · by_cases hbM : b.val = 2 * m + 1
                · exact hbM
                · have hlt : glueRaw m n d w u a 0 < glueRaw m n d w u b 0 := by
                    have := (glueRaw_x0_ge_two (d := d) hw0 hu0 b).mpr (by omega)
                    have ha1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 a).mpr (Or.inl ha0)
                    omega
                  have hb_eq := adjacent_eq_of_x0_lt hadj hlt
                  simp only [glueRaw, ha0, hb0, hbL, hbM, ↓reduceIte] at hb_eq
                  have hu_eq : u ⟨(b.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ = u 0 := by
                    rw [hu.2.2.1 0 rfl]; ext k; have := congrFun hb_eq k; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢; omega
                  have hv := congrArg Fin.val (hu.2.1 hu_eq)
                  dsimp only at hv
                  have hbl : b.val = 2 * m + 2 * n + 1 := by
                    by_cases hbe : b.val = 2 * m + 2 * n + 1
                    · exact hbe
                    · rw [Nat.mod_eq_of_lt (by omega : b.val - (2 * m + 1) < 2 * n)] at hv; simp at hv; omega
                  exfalso; apply hr2; ext; rw [finRotate_last_eq (by omega) (by omega)]; simp [ha0]
          exact Or.inr (Or.inl ⟨Fin.ext ha0, Fin.ext hbM⟩)
        · by_cases haM : a.val = 2 * m + 1
          · have hb0 : b.val = 0 := by
              by_cases hb0 : b.val = 0
              · exact hb0
              · by_cases hbL : b.val ≤ 2 * m
                · have hlt : glueRaw m n d w u b 0 < glueRaw m n d w u a 0 := by
                    have := (glueRaw_x0_le_zero (d := d) hw0 hu0 b).mpr ⟨by omega, hbL⟩
                    have ha1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 a).mpr (Or.inr haM)
                    omega
                  have hb_eq := adjacent_eq_of_x0_gt hadj hlt
                  simp only [glueRaw, haM, show ¬ (2 * m + 1 = 0) by omega, show ¬ (2 * m + 1 ≤ 2 * m) by omega,
                    hb0, hbL, ↓reduceIte, sub_self] at hb_eq
                  have hw_eq : w ⟨b.val % (2 * m), Nat.mod_lt _ (by omega)⟩ = w 0 := by
                    rw [hw.2.2.1 0 rfl]; exact hb_eq
                  have hv := congrArg Fin.val (hw.2.1 hw_eq)
                  dsimp only at hv
                  have hbl : b.val = 2 * m := by
                    by_cases hbe : b.val = 2 * m
                    · exact hbe
                    · rw [Nat.mod_eq_of_lt (by omega : b.val < 2 * m)] at hv; simp only [Fin.val_zero] at hv; omega
                  exfalso; apply hr2; ext; rw [finRotate_lt_eq (by omega : b.val + 1 < N)]; dsimp; omega
                · by_cases hbM : b.val = 2 * m + 1
                  · exact absurd (Fin.ext (haM.trans hbM.symm) ▸ hadj) (adjacent_irrefl _)
                  · have hlt : glueRaw m n d w u a 0 < glueRaw m n d w u b 0 := by
                      have := (glueRaw_x0_ge_two (d := d) hw0 hu0 b).mpr (by omega)
                      have ha1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 a).mpr (Or.inr haM)
                      omega
                    have hb_eq := adjacent_eq_of_x0_lt hadj hlt
                    simp only [glueRaw, haM, show ¬ (2 * m + 1 = 0) by omega, show ¬ (2 * m + 1 ≤ 2 * m) by omega,
                      hb0, hbL, hbM, ↓reduceIte] at hb_eq
                    have hu_eq : u ⟨(b.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ = u 1 := by
                      rw [hu1]; ext k; have := congrFun hb_eq k; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
                    have hv := congrArg Fin.val (hu.2.1 hu_eq)
                    dsimp only at hv
                    have hbr : b.val = 2 * m + 2 := by
                      by_cases hbe : b.val = 2 * m + 2 * n + 1
                      · rw [show b.val - (2 * m + 1) = 2 * n by omega, Nat.mod_self] at hv
                        simp [Fin.val_one' (n := 2 * n), Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hv
                      · rw [Nat.mod_eq_of_lt (by omega : b.val - (2 * m + 1) < 2 * n)] at hv
                        simp [Fin.val_one' (n := 2 * n), Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hv; omega
                    exfalso; apply hr1; ext; rw [finRotate_lt_eq (by omega : a.val + 1 < N)]; dsimp; omega
            exact Or.inr (Or.inr (Or.inl ⟨Fin.ext haM, Fin.ext hb0⟩))
          · by_cases haL : a.val ≤ 2 * m
            · by_cases hb0 : b.val = 0
              · have hlt : glueRaw m n d w u a 0 < glueRaw m n d w u b 0 := by
                  have := (glueRaw_x0_le_zero (d := d) hw0 hu0 a).mpr ⟨by omega, haL⟩
                  have hb1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 b).mpr (Or.inl hb0)
                  omega
                have ha_eq := adjacent_eq_of_x0_gt (adjacent_symm hadj) hlt
                simp only [glueRaw, ha0, haL, hb0, ↓reduceIte, sub_self] at ha_eq
                have hw_eq : w ⟨a.val % (2 * m), Nat.mod_lt _ (by omega)⟩ = w 1 := by
                  rw [hw1]; ext k; have := congrFun ha_eq k; simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢; omega
                have hv := congrArg Fin.val (hw.2.1 hw_eq)
                dsimp only at hv
                have ha1 : a.val = 1 := by
                  by_cases hae : a.val = 2 * m
                  · rw [hae, Nat.mod_self] at hv; simp [Fin.val_one' (n := 2 * m), Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] at hv
                  · rw [Nat.mod_eq_of_lt (by omega : a.val < 2 * m)] at hv
                    simp [Fin.val_one' (n := 2 * m), Nat.mod_eq_of_lt (by omega : 1 < 2 * m)] at hv; omega
                exfalso; apply hr2; ext; rw [finRotate_lt_eq (by omega : b.val + 1 < N)]; dsimp; omega
              · by_cases hbM : b.val = 2 * m + 1
                · have hlt : glueRaw m n d w u a 0 < glueRaw m n d w u b 0 := by
                    have := (glueRaw_x0_le_zero (d := d) hw0 hu0 a).mpr ⟨by omega, haL⟩
                    have hb1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 b).mpr (Or.inr hbM)
                    omega
                  have ha_eq := adjacent_eq_of_x0_gt (adjacent_symm hadj) hlt
                  simp only [glueRaw, ha0, haL, hbM, show ¬ (2 * m + 1 = 0) by omega,
                    show ¬ (2 * m + 1 ≤ 2 * m) by omega, ↓reduceIte, sub_self] at ha_eq
                  have hw_eq : w ⟨a.val % (2 * m), Nat.mod_lt _ (by omega)⟩ = w 0 := by
                    rw [hw.2.2.1 0 rfl]; exact ha_eq
                  have hv := congrArg Fin.val (hw.2.1 hw_eq)
                  dsimp only at hv
                  have hal : a.val = 2 * m := by
                    by_cases hae : a.val = 2 * m
                    · exact hae
                    · rw [Nat.mod_eq_of_lt (by omega : a.val < 2 * m)] at hv; simp only [Fin.val_zero] at hv; omega
                  exfalso; apply hr1; ext; rw [finRotate_lt_eq (by omega : a.val + 1 < N)]; dsimp; omega
                · by_cases hbL : b.val ≤ 2 * m
                  · let a' : Fin (2 * m) := ⟨a.val % (2 * m), Nat.mod_lt _ (by omega)⟩
                    let b' : Fin (2 * m) := ⟨b.val % (2 * m), Nat.mod_lt _ (by omega)⟩
                    have hea : embL a' = a := by
                      ext; dsimp [embL, a']
                      by_cases hae : a.val = 2 * m
                      · simp [hae]
                      · simp [Nat.mod_eq_of_lt (by omega : a.val < 2 * m), show a.val ≠ 0 by omega]
                    have heb : embL b' = b := by
                      ext; dsimp [embL, b']
                      by_cases hbe : b.val = 2 * m
                      · simp [hbe]
                      · simp [Nat.mod_eq_of_lt (by omega : b.val < 2 * m), show b.val ≠ 0 by omega]
                    rw [← hea, ← heb] at hadj hr1 hr2
                    rw [hembL_val, hembL_val] at hadj
                    by_cases hp1 : a'.val = 1 ∧ b'.val = 0
                    · right; right; right; left
                      exact ⟨by rw [← hea]; exact Fin.ext (by rw [hembL_val_eq, if_neg (by omega), hp1.1]),
                             by rw [← heb]; exact Fin.ext (by rw [hembL_val_eq, if_pos hp1.2])⟩
                    · by_cases hp2 : a'.val = 0 ∧ b'.val = 1
                      · right; right; right; right; left
                        exact ⟨by rw [← hea]; exact Fin.ext (by rw [hembL_val_eq, if_pos hp2.1]),
                               by rw [← heb]; exact Fin.ext (by rw [hembL_val_eq, if_neg (by omega), hp2.2])⟩
                      · left; left
                        refine ⟨(a', b'), ⟨hadj, ?_, ?_⟩, hea, heb⟩
                        · intro hf; exact hr1 ((hrot_embL a' b').mpr ⟨hf, hp2⟩)
                        · intro hf; exact hr2 ((hrot_embL b' a').mpr ⟨hf, fun h => hp1 ⟨h.2, h.1⟩⟩)
                  · exfalso
                    have h1 := (glueRaw_x0_le_zero (d := d) hw0 hu0 a).mpr ⟨by omega, haL⟩
                    have h2 := (glueRaw_x0_ge_two (d := d) hw0 hu0 b).mpr (by omega)
                    unfold Adjacent at hadj; rw [Fin.sum_univ_three] at hadj
                    have : 2 ≤ |glueRaw m n d w u a 0 - glueRaw m n d w u b 0| := by
                      rw [abs_of_neg (by omega)]; omega
                    have := abs_nonneg (glueRaw m n d w u a 1 - glueRaw m n d w u b 1)
                    have := abs_nonneg (glueRaw m n d w u a 2 - glueRaw m n d w u b 2)
                    omega
            · -- a in R
              by_cases hb0 : b.val = 0
              · have hlt : glueRaw m n d w u b 0 < glueRaw m n d w u a 0 := by
                  have := (glueRaw_x0_ge_two (d := d) hw0 hu0 a).mpr (by omega)
                  have hb1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 b).mpr (Or.inl hb0)
                  omega
                have ha_eq := adjacent_eq_of_x0_lt (adjacent_symm hadj) hlt
                simp only [glueRaw, ha0, haL, haM, hb0, ↓reduceIte] at ha_eq
                have hu_eq : u ⟨(a.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ = u 0 := by
                  rw [hu.2.2.1 0 rfl]; ext k; have := congrFun ha_eq k; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢; omega
                have hv := congrArg Fin.val (hu.2.1 hu_eq)
                dsimp only at hv
                have hal : a.val = 2 * m + 2 * n + 1 := by
                  by_cases hae : a.val = 2 * m + 2 * n + 1
                  · exact hae
                  · rw [Nat.mod_eq_of_lt (by omega : a.val - (2 * m + 1) < 2 * n)] at hv; simp at hv; omega
                exfalso; apply hr1; ext; rw [finRotate_last_eq (by omega) (by omega)]; simp [hb0]
              · by_cases hbM : b.val = 2 * m + 1
                · have hlt : glueRaw m n d w u b 0 < glueRaw m n d w u a 0 := by
                    have := (glueRaw_x0_ge_two (d := d) hw0 hu0 a).mpr (by omega)
                    have hb1 := (glueRaw_x0_eq_one (d := d) hw0 hu0 b).mpr (Or.inr hbM)
                    omega
                  have ha_eq := adjacent_eq_of_x0_lt (adjacent_symm hadj) hlt
                  simp only [glueRaw, ha0, haL, haM, hbM, show ¬ (2 * m + 1 = 0) by omega,
                    show ¬ (2 * m + 1 ≤ 2 * m) by omega, ↓reduceIte] at ha_eq
                  have hu_eq : u ⟨(a.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ = u 1 := by
                    rw [hu1]; ext k; have := congrFun ha_eq k; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
                  have hv := congrArg Fin.val (hu.2.1 hu_eq)
                  dsimp only at hv
                  have har : a.val = 2 * m + 2 := by
                    by_cases hae : a.val = 2 * m + 2 * n + 1
                    · rw [show a.val - (2 * m + 1) = 2 * n by omega, Nat.mod_self] at hv
                      simp [Fin.val_one' (n := 2 * n), Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hv
                    · rw [Nat.mod_eq_of_lt (by omega : a.val - (2 * m + 1) < 2 * n)] at hv
                      simp [Fin.val_one' (n := 2 * n), Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hv; omega
                  exfalso; apply hr2; ext; rw [finRotate_lt_eq (by omega : b.val + 1 < N)]; dsimp; omega
                · by_cases hbL : b.val ≤ 2 * m
                  · exfalso
                    have h1 := (glueRaw_x0_ge_two (d := d) hw0 hu0 a).mpr (by omega)
                    have h2 := (glueRaw_x0_le_zero (d := d) hw0 hu0 b).mpr ⟨by omega, hbL⟩
                    unfold Adjacent at hadj; rw [Fin.sum_univ_three] at hadj
                    have : 2 ≤ |glueRaw m n d w u a 0 - glueRaw m n d w u b 0| := by
                      rw [abs_of_pos (by omega)]; omega
                    have := abs_nonneg (glueRaw m n d w u a 1 - glueRaw m n d w u b 1)
                    have := abs_nonneg (glueRaw m n d w u a 2 - glueRaw m n d w u b 2)
                    omega
                  · let a' : Fin (2 * n) := ⟨(a.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩
                    let b' : Fin (2 * n) := ⟨(b.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩
                    have hea : embR a' = a := by
                      ext; dsimp [embR, a']
                      by_cases hae : a.val = 2 * m + 2 * n + 1
                      · simp [show a.val - (2 * m + 1) = 2 * n by omega, hae]
                      · simp [Nat.mod_eq_of_lt (by omega : a.val - (2 * m + 1) < 2 * n),
                          show a.val - (2 * m + 1) ≠ 0 by omega]; omega
                    have heb : embR b' = b := by
                      ext; dsimp [embR, b']
                      by_cases hbe : b.val = 2 * m + 2 * n + 1
                      · simp [show b.val - (2 * m + 1) = 2 * n by omega, hbe]
                      · simp [Nat.mod_eq_of_lt (by omega : b.val - (2 * m + 1) < 2 * n),
                          show b.val - (2 * m + 1) ≠ 0 by omega]; omega
                    rw [← hea, ← heb] at hadj hr1 hr2
                    rw [hembR_val, hembR_val] at hadj
                    have hadj_u : Adjacent (u a') (u b') := by
                      have ht := adjacent_translate (t := -(eVec 0 + eVec 0 - dirVec d)) hadj
                      have hcancel : ∀ v : Vec, (eVec 0 + eVec 0 - dirVec d) + v + -(eVec 0 + eVec 0 - dirVec d) = v := fun v => by abel
                      rwa [hcancel, hcancel] at ht
                    by_cases hp1 : a'.val = 1 ∧ b'.val = 0
                    · right; right; right; right; right; left
                      exact ⟨by rw [← hea]; exact Fin.ext (by rw [hembR_val_eq, if_neg (by omega), hp1.1]),
                             by rw [← heb]; exact Fin.ext (by rw [hembR_val_eq, if_pos hp1.2])⟩
                    · by_cases hp2 : a'.val = 0 ∧ b'.val = 1
                      · right; right; right; right; right; right
                        exact ⟨by rw [← hea]; exact Fin.ext (by rw [hembR_val_eq, if_pos hp2.1]),
                               by rw [← heb]; exact Fin.ext (by rw [hembR_val_eq, if_neg (by omega), hp2.2])⟩
                      · left; right
                        refine ⟨(a', b'), ⟨hadj_u, ?_, ?_⟩, hea, heb⟩
                        · intro hf; exact hr1 ((hrot_embR a' b').mpr ⟨hf, hp2⟩)
                        · intro hf; exact hr2 ((hrot_embR b' a').mpr ⟨hf, fun h => hp1 ⟨h.2, h.1⟩⟩)
      · rintro (((⟨⟨a', b'⟩, ⟨hadj, hr1, hr2⟩, rfl, rfl⟩) | (⟨⟨a', b'⟩, ⟨hadj, hr1, hr2⟩, rfl, rfl⟩)) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · refine ⟨by rw [hembL_val, hembL_val]; exact hadj, ?_, ?_⟩
          · intro h; exact hr1 ((hrot_embL a' b').mp h).1
          · intro h; exact hr2 ((hrot_embL b' a').mp h).1
        · refine ⟨by rw [hembR_val, hembR_val]; exact adjacent_add_left hadj, ?_, ?_⟩
          · intro h; exact hr1 ((hrot_embR a' b').mp h).1
          · intro h; exact hr2 ((hrot_embR b' a').mp h).1
        · refine ⟨?_, ?_, ?_⟩
          · simp only [glueRaw, i0, iM, ↓reduceIte, show ¬ (2 * m + 1 = 0) by omega,
              show ¬ (2 * m + 1 ≤ 2 * m) by omega]
            apply adjacent_of_diff (d := if d then 2 else 1) (s := false)
            cases d <;> ext ⟨k, hk⟩ <;> interval_cases k <;> simp [dirVec, eVec]
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [i0, N]; omega)] at this; simp only [Fin.val_mk, i0, iM] at this; omega
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [iM, N]; omega)] at this; simp only [Fin.val_mk, i0, iM] at this; omega
        · refine ⟨?_, ?_, ?_⟩
          · simp only [glueRaw, i0, iM, ↓reduceIte, show ¬ (2 * m + 1 = 0) by omega,
              show ¬ (2 * m + 1 ≤ 2 * m) by omega]
            apply adjacent_symm; apply adjacent_of_diff (d := if d then 2 else 1) (s := false)
            cases d <;> ext ⟨k, hk⟩ <;> interval_cases k <;> simp [dirVec, eVec]
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [iM, N]; omega)] at this; simp only [Fin.val_mk, i0, iM] at this; omega
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [i0, N]; omega)] at this; simp only [Fin.val_mk, i0, iM] at this; omega
        · refine ⟨?_, ?_, ?_⟩
          · have hi1 : glueRaw m n d w u i1 = w 1 := by
              simp only [glueRaw, i1, show ¬ (1 = 0) by omega, show 1 ≤ 2 * m by omega, ↓reduceIte]
              exact congrArg w (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]))
            have hiL : glueRaw m n d w u iL = w 0 := by
              simp only [glueRaw, iL, show ¬ (2 * m = 0) by omega, le_rfl, ↓reduceIte]
              congr 1; ext; simp
            rw [hi1, hiL, hw1, hw.2.2.1 0 rfl]
            exact adjacent_symm (by simpa using adjacent_neg (adjacent_dirVec d))
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [i1, N]; omega)] at this; simp only [Fin.val_mk, i1, iL] at this; omega
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [iL, N]; omega)] at this; simp only [Fin.val_mk, i1, iL] at this; omega
        · refine ⟨?_, ?_, ?_⟩
          · have hi1 : glueRaw m n d w u i1 = w 1 := by
              simp only [glueRaw, i1, show ¬ (1 = 0) by omega, show 1 ≤ 2 * m by omega, ↓reduceIte]
              exact congrArg w (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]))
            have hiL : glueRaw m n d w u iL = w 0 := by
              simp only [glueRaw, iL, show ¬ (2 * m = 0) by omega, le_rfl, ↓reduceIte]
              congr 1; ext; simp
            rw [hi1, hiL, hw1, hw.2.2.1 0 rfl]
            simpa using adjacent_neg (adjacent_dirVec d)
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [iL, N]; omega)] at this; simp only [Fin.val_mk, i1, iL] at this; omega
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [i1, N]; omega)] at this; simp only [Fin.val_mk, i1, iL] at this; omega
        · refine ⟨?_, ?_, ?_⟩
          · have h1 : glueRaw m n d w u iR1 = (eVec 0 + eVec 0 - dirVec d) + u 1 := by
              simp only [glueRaw, iR1, show ¬ (2 * m + 2 = 0) by omega, show ¬ (2 * m + 2 ≤ 2 * m) by omega,
                show ¬ (2 * m + 2 = 2 * m + 1) by omega, ↓reduceIte]
              congr 2; ext; simp [show 2 * m + 2 - (2 * m + 1) = 1 by omega,
                Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
            have h2 : glueRaw m n d w u iRL = (eVec 0 + eVec 0 - dirVec d) + u 0 := by
              simp only [glueRaw, iRL, show ¬ (2 * m + 2 * n + 1 = 0) by omega,
                show ¬ (2 * m + 2 * n + 1 ≤ 2 * m) by omega,
                show ¬ (2 * m + 2 * n + 1 = 2 * m + 1) by omega, ↓reduceIte]
              congr 2; ext; simp [show 2 * m + 2 * n + 1 - (2 * m + 1) = 2 * n by omega]
            rw [h1, h2, hu1, hu.2.2.1 0 rfl]
            exact adjacent_add_left (adjacent_symm (adjacent_dirVec d))
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [iR1, N]; omega)] at this; simp only [Fin.val_mk, iR1, iRL] at this; omega
          · intro e; have := congrArg Fin.val e; rw [finRotate_last_eq (by omega) (by dsimp only [iRL, N])] at this; simp only [Fin.val_mk, iR1] at this; omega
        · refine ⟨?_, ?_, ?_⟩
          · have h1 : glueRaw m n d w u iR1 = (eVec 0 + eVec 0 - dirVec d) + u 1 := by
              simp only [glueRaw, iR1, show ¬ (2 * m + 2 = 0) by omega, show ¬ (2 * m + 2 ≤ 2 * m) by omega,
                show ¬ (2 * m + 2 = 2 * m + 1) by omega, ↓reduceIte]
              congr 2; ext; simp [show 2 * m + 2 - (2 * m + 1) = 1 by omega,
                Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
            have h2 : glueRaw m n d w u iRL = (eVec 0 + eVec 0 - dirVec d) + u 0 := by
              simp only [glueRaw, iRL, show ¬ (2 * m + 2 * n + 1 = 0) by omega,
                show ¬ (2 * m + 2 * n + 1 ≤ 2 * m) by omega,
                show ¬ (2 * m + 2 * n + 1 = 2 * m + 1) by omega, ↓reduceIte]
              congr 2; ext; simp [show 2 * m + 2 * n + 1 - (2 * m + 1) = 2 * n by omega]
            rw [h1, h2, hu1, hu.2.2.1 0 rfl]
            exact adjacent_add_left (adjacent_dirVec d)
          · intro e; have := congrArg Fin.val e; rw [finRotate_last_eq (by omega) (by dsimp only [iRL, N])] at this; simp only [Fin.val_mk, iR1] at this; omega
          · intro e; have := congrArg Fin.val e; rw [finRotate_lt_eq (by dsimp only [iR1, N]; omega)] at this; simp only [Fin.val_mk, iR1, iRL] at this; omega
    -- Wait: in the proof above, check the case `(a', b') = (1, 0)` vs `(0, 1)` for `S_L`:
    -- `(iL, i1)` is `(embL 0, embL 1)`, `(i1, iL)` is `(embL 1, embL 0)`!
    -- Wait: we put `(i1, iL)` and `(iL, i1)` in `extra`, and excluded them from `S_L` via `hr1/hr2`, so `S_L` and `extra` are disjoint!
    have hdisj_LR : Disjoint S_L S_R := by
      rw [Finset.disjoint_left]
      rintro p hp1 hp2
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hp1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp2
      have hv := congrArg (fun x : Fin N × Fin N => x.1.val) (ha.trans hb.symm)
      rw [hembL_val_eq, hembR_val_eq] at hv
      have ha_lt := a.1.isLt; have hb_lt := b.1.isLt
      split_ifs at hv <;> omega
    have hdisj_ext : Disjoint (S_L ∪ S_R) extra := by
      rw [Finset.disjoint_left]
      rintro p hp he
      simp only [extra, Finset.mem_insert, Finset.mem_singleton] at he
      rcases Finset.mem_union.mp hp with hpL | hpR
      · obtain ⟨⟨a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hpL
        have ⟨_, hr1, hr2⟩ := (Finset.mem_filter.mp hmem).2
        have ha_lt := a.isLt; have hb_lt := b.isLt
        rcases he with he | he | he | he | he | he
        · have hv := congrArg (fun x : Fin N × Fin N => x.1.val) he; rw [hembL_val_eq] at hv; dsimp only [i0] at hv; split_ifs at hv <;> omega
        · have hv := congrArg (fun x : Fin N × Fin N => x.2.val) he; rw [hembL_val_eq] at hv; dsimp only [i0] at hv; split_ifs at hv <;> omega
        · have h1 := congrArg (fun x : Fin N × Fin N => x.1.val) he
          have h2 := congrArg (fun x : Fin N × Fin N => x.2.val) he
          rw [hembL_val_eq] at h1 h2; dsimp only [i1, iL] at h1 h2
          have ha : a.val = 1 := by split_ifs at h1 <;> omega
          have hb : b.val = 0 := by split_ifs at h2 <;> omega
          apply hr2; ext; rw [finRotate_lt_eq (by omega : b.val + 1 < 2 * m)]; dsimp; omega
        · have h1 := congrArg (fun x : Fin N × Fin N => x.1.val) he
          have h2 := congrArg (fun x : Fin N × Fin N => x.2.val) he
          rw [hembL_val_eq] at h1 h2; dsimp only [i1, iL] at h1 h2
          have ha : a.val = 0 := by split_ifs at h1 <;> omega
          have hb : b.val = 1 := by split_ifs at h2 <;> omega
          apply hr1; ext; rw [finRotate_lt_eq (by omega : a.val + 1 < 2 * m)]; dsimp; omega
        · have hv := congrArg (fun x : Fin N × Fin N => x.1.val) he; rw [hembL_val_eq] at hv; dsimp only [iR1] at hv; split_ifs at hv <;> omega
        · have hv := congrArg (fun x : Fin N × Fin N => x.1.val) he; rw [hembL_val_eq] at hv; dsimp only [iRL] at hv; split_ifs at hv <;> omega
      · obtain ⟨⟨a, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hpR
        have ⟨_, hr1, hr2⟩ := (Finset.mem_filter.mp hmem).2
        have ha_lt := a.isLt; have hb_lt := b.isLt
        rcases he with he | he | he | he | he | he
        · have hv := congrArg (fun x : Fin N × Fin N => x.1.val) he; rw [hembR_val_eq] at hv; dsimp only [i0] at hv; split_ifs at hv <;> omega
        · have hv := congrArg (fun x : Fin N × Fin N => x.2.val) he; rw [hembR_val_eq] at hv; dsimp only [i0] at hv; split_ifs at hv <;> omega
        · have hv := congrArg (fun x : Fin N × Fin N => x.1.val) he; rw [hembR_val_eq] at hv; dsimp only [i1] at hv; split_ifs at hv <;> omega
        · have hv := congrArg (fun x : Fin N × Fin N => x.1.val) he; rw [hembR_val_eq] at hv; dsimp only [iL] at hv; split_ifs at hv <;> omega
        · have h1 := congrArg (fun x : Fin N × Fin N => x.1.val) he
          have h2 := congrArg (fun x : Fin N × Fin N => x.2.val) he
          rw [hembR_val_eq] at h1 h2; dsimp only [iR1, iRL] at h1 h2
          have ha : a.val = 1 := by split_ifs at h1 <;> omega
          have hb : b.val = 0 := by split_ifs at h2 <;> omega
          apply hr2; ext; rw [finRotate_lt_eq (by omega : b.val + 1 < 2 * n)]; dsimp; omega
        · have h1 := congrArg (fun x : Fin N × Fin N => x.1.val) he
          have h2 := congrArg (fun x : Fin N × Fin N => x.2.val) he
          rw [hembR_val_eq] at h1 h2; dsimp only [iR1, iRL] at h1 h2
          have ha : a.val = 0 := by split_ifs at h1 <;> omega
          have hb : b.val = 1 := by split_ifs at h2 <;> omega
          apply hr1; ext; rw [finRotate_lt_eq (by omega : a.val + 1 < 2 * n)]; dsimp; omega
    have hcL : S_L.card = SL.card :=
      Finset.card_image_of_injective _ fun p q h =>
        Prod.ext (embL.injective (congrArg Prod.fst h)) (embL.injective (congrArg Prod.snd h))
    have hcR : S_R.card = SR.card :=
      Finset.card_image_of_injective _ fun p q h =>
        Prod.ext (embR.injective (congrArg Prod.fst h)) (embR.injective (congrArg Prod.snd h))
    have hcE : extra.card = 6 := by
      dsimp only [extra]
      repeat rw [Finset.card_insert_of_notMem]
      · rfl
      all_goals
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
        all_goals (first | (repeat' constructor) | skip)
        all_goals (intro h1 h2; have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp only [i0, i1, iL, iM, iR1, iRL] at hv1 hv2; omega)
    change S.card = SL.card + SR.card + 6
    rw [hS_eq, Finset.card_union_of_disjoint hdisj_ext, Finset.card_union_of_disjoint hdisj_LR,
      hcL, hcR, hcE]
  omega

/-! ### Supermultiplicativity of `unrootedSum` -/

noncomputable def gluePair (m n : ℕ) [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c1 : QPoly (2 * m)) (c2 : QPoly (2 * n)) : QPoly (2 * m + 2 * n + 2) :=
  let w := repMax c1
  let d1 := Classical.choose (repMax_spec c1).2
  let u0 := repMin c2
  let d2 := Classical.choose (repMin_spec c2).2
  let u : {v : Fin (2 * n) → Vec // v ∈ polygons (2 * n)} :=
    if d1 = d2 then u0 else ⟨fun i => swap12 (u0.1 i), swap12_mem_polygons u0.2⟩
  have hw1 : w.1 1 = -dirVec d1 := Classical.choose_spec (repMax_spec c1).2
  have hu0 : ∀ j, 0 ≤ u.1 j 0 := by
    intro j; dsimp only [u]; split_ifs
    · exact (repMin_spec c2).1 j
    · change 0 ≤ u0.1 j 0; exact (repMin_spec c2).1 j
  have hu1 : u.1 1 = dirVec d1 := by
    have h2 : u0.1 1 = dirVec d2 := Classical.choose_spec (repMin_spec c2).2
    dsimp only [u]; split_ifs with h
    · rw [h2, h]
    · change swap12 (u0.1 1) = dirVec d1
      rw [h2, swap12_dirVec]
      clear_value d1 d2; cases d1 <;> cases d2 <;> simp_all [dirVec]
  Quotient.mk (polySetoid (2 * m + 2 * n + 2))
    ⟨glue m n d1 w.1 u.1,
      glue_mem_polygons hm hn d1 w.2 u.2 (repMax_spec c1).1 hw1 hu0 hu1⟩

lemma gluePair_contacts {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c1 : QPoly (2 * m)) (c2 : QPoly (2 * n)) :
    qContacts (gluePair m n hm hn c1 c2) = qContacts c1 + qContacts c2 + 3 := by
  dsimp only [gluePair]
  let w := repMax c1
  let d1 := Classical.choose (repMax_spec c1).2
  let u0 := repMin c2
  let d2 := Classical.choose (repMin_spec c2).2
  let u : {v : Fin (2 * n) → Vec // v ∈ polygons (2 * n)} :=
    if d1 = d2 then u0 else ⟨fun i => swap12 (u0.1 i), swap12_mem_polygons u0.2⟩
  have hw1 : w.1 1 = -dirVec d1 := Classical.choose_spec (repMax_spec c1).2
  have hu0 : ∀ j, 0 ≤ u.1 j 0 := by
    intro j; dsimp only [u]; split_ifs
    · exact (repMin_spec c2).1 j
    · change 0 ≤ u0.1 j 0; exact (repMin_spec c2).1 j
  have hu1 : u.1 1 = dirVec d1 := by
    have h2 : u0.1 1 = dirVec d2 := Classical.choose_spec (repMin_spec c2).2
    dsimp only [u]; split_ifs with h
    · rw [h2, h]
    · change swap12 (u0.1 1) = dirVec d1
      rw [h2, swap12_dirVec]
      clear_value d1 d2; cases d1 <;> cases d2 <;> simp_all [dirVec]
  change polygonContacts (glue m n d1 w.1 u.1) = _
  rw [glue_contacts hm hn d1 w.2 u.2 (repMax_spec c1).1 hw1 hu0 hu1]
  have hcu : polygonContacts u.1 = polygonContacts u0.1 := by
    dsimp only [u]; split_ifs
    · rfl
    · exact swap12_contacts u0.1
  rw [hcu]
  have h1 : qContacts c1 = polygonContacts w.1 := by
    rw [← repMax_mk c1]; rfl
  have h2 : qContacts c2 = polygonContacts u0.1 := by
    rw [← repMin_mk c2]; rfl
  rw [h1, h2]

def swapQ {n : ℕ} [NeZero n] : QPoly n → QPoly n :=
  Quotient.lift (fun w => Quotient.mk (polySetoid n) ⟨fun i => swap12 (w.1 i), swap12_mem_polygons w.2⟩)
    (by
      rintro w u ⟨r, s, hrs⟩
      apply Quotient.sound
      refine ⟨r, s, ?_⟩
      change act r s (fun i => swap12 (w.1 i)) = fun i => swap12 (u.1 i)
      rw [act_swap12, hrs])

lemma swapQ_invol {n : ℕ} [NeZero n] (c : QPoly n) : swapQ (swapQ c) = c := by
  induction c using Quotient.inductionOn with
  | h w =>
    change Quotient.mk (polySetoid n) ⟨fun i => swap12 (swap12 (w.1 i)), _⟩ = ⟦w⟧
    congr 1; apply Subtype.ext; ext i j; exact congrFun (swap12_invol (w.1 i)) j

lemma gluePair_at_most_two {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (p q : QPoly (2 * m) × QPoly (2 * n))
    (heq : gluePair m n hm hn p.1 p.2 = gluePair m n hm hn q.1 q.2) :
    p = q ∨ p = (q.1, swapQ q.2) := by
  let N := 2 * m + 2 * n + 2
  obtain ⟨r, s, hrs⟩ := Quotient.exact heq
  dsimp only [gluePair] at hrs
  set d1 := Classical.choose (repMax_spec p.1).2
  set d1' := Classical.choose (repMax_spec q.1).2
  set d2 := Classical.choose (repMin_spec p.2).2
  set d2' := Classical.choose (repMin_spec q.2).2
  set w := repMax p.1
  set w' := repMax q.1
  set u0 := repMin p.2
  set u0' := repMin q.2
  set u : {v : Fin (2 * n) → Vec // v ∈ polygons (2 * n)} :=
    if d1 = d2 then u0 else ⟨fun i => swap12 (u0.1 i), swap12_mem_polygons u0.2⟩
  set u' : {v : Fin (2 * n) → Vec // v ∈ polygons (2 * n)} :=
    if d1' = d2' then u0' else ⟨fun i => swap12 (u0'.1 i), swap12_mem_polygons u0'.2⟩
  have hw0 : ∀ j, w.1 j 0 ≤ 0 := (repMax_spec p.1).1
  have hw0' : ∀ j, w'.1 j 0 ≤ 0 := (repMax_spec q.1).1
  have hu0 : ∀ j, 0 ≤ u.1 j 0 := by
    intro j; dsimp only [u]; split_ifs
    · exact (repMin_spec p.2).1 j
    · exact (repMin_spec p.2).1 j
  have hu0' : ∀ j, 0 ≤ u'.1 j 0 := by
    intro j; dsimp only [u']; split_ifs
    · exact (repMin_spec q.2).1 j
    · exact (repMin_spec q.2).1 j
  -- Write hrs in terms of glueRaw: glueRaw' i = glueRaw (π i) + c
  let π : Fin N → Fin N := fun i => if s then r - i else i + r
  let c : Vec := (eVec 0 - dirVec d1') - glueRaw m n d1 w.1 u.1 r
  have hraw : ∀ i : Fin N, glueRaw m n d1' w'.1 u'.1 i = glueRaw m n d1 w.1 u.1 (π i) + c := by
    intro i
    have hi := congrFun hrs i
    change glueRaw m n d1 w.1 u.1 (π i) - (eVec 0 - dirVec d1) -
      (glueRaw m n d1 w.1 u.1 r - (eVec 0 - dirVec d1)) =
      glueRaw m n d1' w'.1 u'.1 i - (eVec 0 - dirVec d1') at hi
    ext j
    have hij := congrFun hi j
    simp only [c, Pi.add_apply, Pi.sub_apply] at hij ⊢
    omega
  -- Prove c 0 = 0 using the cardinality of {i | x₀ ≤ 0} = 2m
  have hcard_le0 : (Finset.univ.filter fun i : Fin N => glueRaw m n d1 w.1 u.1 i 0 ≤ 0).card = 2 * m := by
    have : Finset.univ.filter (fun i : Fin N => glueRaw m n d1 w.1 u.1 i 0 ≤ 0) =
        Finset.univ.filter (fun i : Fin N => 1 ≤ i.val ∧ i.val ≤ 2 * m) := by
      ext i; simp [glueRaw_x0_le_zero hw0 hu0 i]
    rw [this]
    have hbij : (Finset.univ.filter fun i : Fin N => 1 ≤ i.val ∧ i.val ≤ 2 * m).card =
        (Finset.Icc 1 (2 * m)).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_Icc.mpr hi)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    rw [hbij, Nat.card_Icc]; omega
  have hcard_le0' : (Finset.univ.filter fun i : Fin N => glueRaw m n d1' w'.1 u'.1 i 0 ≤ 0).card = 2 * m := by
    have : Finset.univ.filter (fun i : Fin N => glueRaw m n d1' w'.1 u'.1 i 0 ≤ 0) =
        Finset.univ.filter (fun i : Fin N => 1 ≤ i.val ∧ i.val ≤ 2 * m) := by
      ext i; simp [glueRaw_x0_le_zero hw0' hu0' i]
    rw [this]
    have hbij : (Finset.univ.filter fun i : Fin N => 1 ≤ i.val ∧ i.val ≤ 2 * m).card =
        (Finset.Icc 1 (2 * m)).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_Icc.mpr hi)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
    rw [hbij, Nat.card_Icc]; omega
  have hcard_le1 : 2 * m + 2 ≤ (Finset.univ.filter fun i : Fin N => glueRaw m n d1 w.1 u.1 i 0 ≤ 1).card := by
    have hsub : Finset.univ.filter (fun i : Fin N => i.val ≤ 2 * m + 1) ⊆
        Finset.univ.filter (fun i : Fin N => glueRaw m n d1 w.1 u.1 i 0 ≤ 1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h0 : i.val = 0
      · have := (glueRaw_x0_eq_one (d := d1) hw0 hu0 i).mpr (Or.inl h0); omega
      · by_cases hL : i.val ≤ 2 * m
        · have := (glueRaw_x0_le_zero (d := d1) hw0 hu0 i).mpr ⟨by omega, hL⟩; omega
        · have := (glueRaw_x0_eq_one (d := d1) hw0 hu0 i).mpr (Or.inr (by omega)); omega
    have hbij : (Finset.univ.filter fun i : Fin N => i.val ≤ 2 * m + 1).card = 2 * m + 2 := by
      rw [show (2 * m + 2) = (Finset.range (2 * m + 2)).card by simp]
      exact Finset.card_bij (fun i _ => i.val)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; dsimp only [N]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hk; dsimp only; omega⟩, rfl⟩)
    rw [← hbij]; exact Finset.card_le_card hsub
  have hcard_le1' : 2 * m + 2 ≤ (Finset.univ.filter fun i : Fin N => glueRaw m n d1' w'.1 u'.1 i 0 ≤ 1).card := by
    have hsub : Finset.univ.filter (fun i : Fin N => i.val ≤ 2 * m + 1) ⊆
        Finset.univ.filter (fun i : Fin N => glueRaw m n d1' w'.1 u'.1 i 0 ≤ 1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h0 : i.val = 0
      · have := (glueRaw_x0_eq_one (d := d1') hw0' hu0' i).mpr (Or.inl h0); omega
      · by_cases hL : i.val ≤ 2 * m
        · have := (glueRaw_x0_le_zero (d := d1') hw0' hu0' i).mpr ⟨by omega, hL⟩; omega
        · have := (glueRaw_x0_eq_one (d := d1') hw0' hu0' i).mpr (Or.inr (by omega)); omega
    have hbij : (Finset.univ.filter fun i : Fin N => i.val ≤ 2 * m + 1).card = 2 * m + 2 := by
      rw [show (2 * m + 2) = (Finset.range (2 * m + 2)).card by simp]
      exact Finset.card_bij (fun i _ => i.val)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; dsimp only [N]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hk; dsimp only; omega⟩, rfl⟩)
    rw [← hbij]; exact Finset.card_le_card hsub
  let πE : Fin N ≃ Fin N := if s then Equiv.subLeft r else Equiv.addRight r
  have hπE : ∀ i, πE i = π i := fun i => by cases s <;> rfl
  have hc0 : c 0 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (Finset.univ.filter fun j : Fin N => glueRaw m n d1 w.1 u.1 j 0 ≤ 1).card ≤
          (Finset.univ.filter fun i : Fin N => glueRaw m n d1' w'.1 u'.1 i 0 ≤ 0).card := by
        refine Finset.card_le_card_of_injOn πE.symm ?_ (fun _ _ _ _ h => πE.symm.injective h)
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [hraw (πE.symm j), ← hπE, πE.apply_symm_apply]
        change glueRaw m n d1 w.1 u.1 j 0 + c 0 ≤ 0
        omega
      omega
    · have hsub : (Finset.univ.filter fun i : Fin N => glueRaw m n d1' w'.1 u'.1 i 0 ≤ 1).card ≤
          (Finset.univ.filter fun j : Fin N => glueRaw m n d1 w.1 u.1 j 0 ≤ 0).card := by
        refine Finset.card_le_card_of_injOn πE ?_ (fun _ _ _ _ h => πE.injective h)
        intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hraw i, ← hπE] at hi
        change glueRaw m n d1 w.1 u.1 (πE i) 0 + c 0 ≤ 1 at hi
        omega
      omega
  -- Now π preserves x₀ = 1 and x₀ ≤ 0!
  have hπ_M : ∀ i : Fin N, (i.val = 0 ∨ i.val = 2 * m + 1) ↔ ((π i).val = 0 ∨ (π i).val = 2 * m + 1) := by
    intro i
    rw [← glueRaw_x0_eq_one hw0' hu0' i, ← glueRaw_x0_eq_one hw0 hu0 (π i)]
    have := congrFun (hraw i) 0
    simp only [Pi.add_apply, hc0, add_zero] at this
    rw [this]
  have hπ_L : ∀ i : Fin N, (1 ≤ i.val ∧ i.val ≤ 2 * m) ↔ (1 ≤ (π i).val ∧ (π i).val ≤ 2 * m) := by
    intro i
    rw [← glueRaw_x0_le_zero hw0' hu0' i, ← glueRaw_x0_le_zero hw0 hu0 (π i)]
    have := congrFun (hraw i) 0
    simp only [Pi.add_apply, hc0, add_zero] at this
    rw [this]
  have hrM : r.val = 0 ∨ r.val = 2 * m + 1 := by
    have := (hπ_M 0).mp (Or.inl rfl)
    cases s <;> simpa [π] using this
  have h1L : 1 ≤ (π ⟨1, by omega⟩).val ∧ (π ⟨1, by omega⟩).val ≤ 2 * m :=
    (hπ_L ⟨1, by omega⟩).mp ⟨le_rfl, show (1 : ℕ) ≤ 2 * m by omega⟩
  cases s
  · -- s = false: π i = i + r
    have hr0 : r.val = 0 := by
      rcases hrM with h0 | hM
      · exact h0
      · exfalso
        have hv : (π ⟨1, by omega⟩).val = 2 * m + 2 := by
          dsimp [π]; simp [Fin.val_add, hM]; rw [Nat.mod_eq_of_lt (by dsimp only [N]; omega)]; omega
        omega
    have hr_eq : r = 0 := Fin.ext hr0
    subst hr_eq
    have hraw' : ∀ i : Fin N, glueRaw m n d1' w'.1 u'.1 i = glueRaw m n d1 w.1 u.1 i + c := by
      intro i; simpa [π] using hraw i
    have hM_eq := hraw' ⟨2 * m + 1, by omega⟩
    simp only [glueRaw, show ¬ (2 * m + 1 = 0) by omega, show ¬ (2 * m + 1 ≤ 2 * m) by omega,
      ↓reduceIte] at hM_eq
    have hc_zero : c = 0 := by
      ext k; have := congrFun hM_eq k; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
    have h0_eq := hraw' ⟨0, by omega⟩
    simp only [glueRaw, ↓reduceIte, hc_zero, add_zero] at h0_eq
    have hd_eq : d1' = d1 := by
      have h1 : dirVec d1' 1 = dirVec d1 1 := by
        have := congrFun h0_eq 1; simp only [Pi.sub_apply] at this; omega
      have hdir : ∀ x y : Bool, dirVec x 1 = dirVec y 1 → x = y := by
        rintro (_|_) (_|_) h <;> simp [dirVec, eVec] at h ⊢
      exact hdir d1' d1 h1
    have hw_eq : w' = w := by
      apply Subtype.ext; ext j k
      by_cases hj : j.val = 0
      · rw [w'.2.2.2.1 j hj, w.2.2.2.1 j hj]
      · have hj_eq := hraw' ⟨j.val, by omega⟩
        simp only [glueRaw, hj, show j.val ≤ 2 * m by omega, hc_zero, add_zero, ↓reduceIte] at hj_eq
        have hjmod : (⟨j.val % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = j := by
          ext; exact Nat.mod_eq_of_lt j.isLt
        rw [hjmod] at hj_eq
        exact congrFun hj_eq k
    have hu_eq : u' = u := by
      apply Subtype.ext; ext j k
      by_cases hj : j.val = 0
      · rw [u'.2.2.2.1 j hj, u.2.2.2.1 j hj]
      · have hj_eq := hraw' ⟨2 * m + 1 + j.val, by omega⟩
        simp only [glueRaw, show ¬ (2 * m + 1 + j.val = 0) by omega,
          show ¬ (2 * m + 1 + j.val ≤ 2 * m) by omega,
          show ¬ (2 * m + 1 + j.val = 2 * m + 1) by omega,
          hc_zero, add_zero, hd_eq, ↓reduceIte] at hj_eq
        have hjmod : (⟨(2 * m + 1 + j.val - (2 * m + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = j := by
          ext; simp [show 2 * m + 1 + j.val - (2 * m + 1) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        rw [hjmod] at hj_eq
        have := congrFun hj_eq k; simp only [Pi.add_apply] at this; omega
    have hp1 : p.1 = q.1 := by rw [← repMax_mk p.1, ← repMax_mk q.1]; exact congrArg (Quotient.mk (polySetoid (2 * m))) hw_eq.symm
    have hq_u : Quotient.mk (polySetoid (2 * n)) u = p.2 ∨
        Quotient.mk (polySetoid (2 * n)) u = swapQ p.2 := by
      dsimp only [u]; split_ifs
      · left; exact repMin_mk p.2
      · right; rw [← repMin_mk p.2]; rfl
    have hq_u' : Quotient.mk (polySetoid (2 * n)) u' = q.2 ∨
        Quotient.mk (polySetoid (2 * n)) u' = swapQ q.2 := by
      dsimp only [u']; split_ifs
      · left; exact repMin_mk q.2
      · right; rw [← repMin_mk q.2]; rfl
    rw [hu_eq] at hq_u'
    rcases hq_u with hA | hA <;> rcases hq_u' with hB | hB
    · left; exact Prod.ext hp1 (hA.symm.trans hB)
    · right; exact Prod.ext hp1 (hA.symm.trans hB)
    · right
      refine Prod.ext hp1 ?_
      have := congrArg swapQ (hA.symm.trans hB)
      simpa [swapQ_invol] using this
    · left
      refine Prod.ext hp1 ?_
      have := congrArg swapQ (hA.symm.trans hB)
      simpa [swapQ_invol] using this
  · -- s = true: π i = r - i (impossible!)
    exfalso
    have hr_val : r.val = 2 * m + 1 := by
      rcases hrM with h0 | hM
      · exfalso
        have hv : (π ⟨1, by omega⟩).val = N - 1 := by
          dsimp [π]; simp [Fin.val_sub, h0, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega : N - 1 < N)]
        omega
      · exact hM
    have h0_eq := hraw ⟨0, by omega⟩
    have hM_eq := hraw ⟨2 * m + 1, by omega⟩
    have hπ0 : π ⟨0, by omega⟩ = ⟨2 * m + 1, by omega⟩ := by
      ext; dsimp [π]; simp [hr_val]
    have hπM : π ⟨2 * m + 1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; dsimp [π]; simp [show (⟨2 * m + 1, by omega⟩ : Fin N) = r from Fin.ext hr_val.symm]
    rw [hπ0] at h0_eq
    rw [hπM] at hM_eq
    simp only [glueRaw, ↓reduceIte, show ¬ (2 * m + 1 = 0) by omega,
      show ¬ (2 * m + 1 ≤ 2 * m) by omega] at h0_eq hM_eq
    have hbad : dirVec d1' = -dirVec d1 := by
      ext k
      have a := congrFun h0_eq k
      have b := congrFun hM_eq k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at a b ⊢
      omega
    exact dirVec_ne_neg d1' d1 hbad

lemma unrootedSum_supermul {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) (b : ℝ) :
    unrootedSum (2 * m) b * unrootedSum (2 * n) b ≤
      2 * Real.exp (-3 * b) * unrootedSum (2 * m + 2 * n + 2) b := by
  classical
  unfold unrootedSum
  let F : QPoly (2 * m) × QPoly (2 * n) → QPoly (2 * m + 2 * n + 2) := fun p => gluePair m n hm hn p.1 p.2
  let wt : QPoly (2 * m + 2 * n + 2) → ℝ := fun c => Real.exp (b * (qContacts c : ℝ))
  calc (∑ c1 : QPoly (2 * m), Real.exp (b * (qContacts c1 : ℝ))) *
        (∑ c2 : QPoly (2 * n), Real.exp (b * (qContacts c2 : ℝ)))
      = ∑ p : QPoly (2 * m) × QPoly (2 * n),
          Real.exp (b * (qContacts p.1 : ℝ)) * Real.exp (b * (qContacts p.2 : ℝ)) := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    _ = ∑ p : QPoly (2 * m) × QPoly (2 * n), Real.exp (-3 * b) * wt (F p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [wt, F]
        rw [gluePair_contacts hm hn, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
    _ = Real.exp (-3 * b) * ∑ p : QPoly (2 * m) × QPoly (2 * n), wt (F p) := by
        rw [← Finset.mul_sum]
    _ = Real.exp (-3 * b) *
        ∑ c : QPoly (2 * m + 2 * n + 2),
          ∑ _p ∈ Finset.univ.filter (fun p => F p = c), wt c := by
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    _ ≤ Real.exp (-3 * b) * ∑ c : QPoly (2 * m + 2 * n + 2), 2 * wt c := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (Real.exp_pos _).le
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hle : (Finset.univ.filter fun p => F p = c).card ≤ 2 := by
          by_cases hne : (Finset.univ.filter fun p => F p = c).Nonempty
          · obtain ⟨q, hq⟩ := hne
            have hsub : Finset.univ.filter (fun p => F p = c) ⊆ {q, (q.1, swapQ q.2)} := by
              intro p hp
              have := gluePair_at_most_two hm hn p q
                ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
              simpa using this
            exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        exact_mod_cast hle
    _ = 2 * Real.exp (-3 * b) * ∑ c : QPoly (2 * m + 2 * n + 2), wt c := by
        rw [← Finset.mul_sum]; ring

/-! ### Fekete's lemma for subadditive sequences defined for `n ≥ 3` -/

lemma fekete_from_three (a : ℕ → ℝ)
    (hsub : ∀ m n, 3 ≤ m → 3 ≤ n → a (m + n) ≤ a m + a n)
    (hbdd : ∃ K : ℝ, ∀ n : ℕ, 3 ≤ n → K * (n : ℝ) ≤ a n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 L) := by
  obtain ⟨K, hK⟩ := hbdd
  let S : Set ℝ := (fun m : ℕ => a m / (m : ℝ)) '' {m : ℕ | 3 ≤ m}
  have hSne : S.Nonempty := ⟨a 3 / 3, 3, show (3 : ℕ) ≤ 3 from le_rfl, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact (le_div_iff₀ (show (0 : ℝ) < m by exact_mod_cast (show 0 < m by change 3 ≤ m at hm; omega))).mpr (hK m hm)
  let L := sInf S
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, hmlt⟩ := Real.lt_sInf_add_pos hSne hε
  change 3 ≤ m at hm
  -- By induction: for q ≥ 1 and r ≥ 3, a (q * m + r) ≤ q * a m + a r
  have hiter : ∀ (q r : ℕ), 3 ≤ r → a (q * m + r) ≤ (q : ℝ) * a m + a r := by
    intro q r hr
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * m + r = m + (q * m + r) by ring]
      have h1 := hsub m (q * m + r) hm (by omega)
      push_cast; linarith
  -- Bound max_{t ∈ [m, 2m)} a t
  let B := (Finset.Ico m (2 * m)).sup' (Finset.nonempty_Ico.mpr (by omega)) a
  have hB : ∀ t, m ≤ t → t < 2 * m → a t ≤ B := fun t h1 h2 =>
    Finset.le_sup' a (Finset.mem_Ico.mpr ⟨h1, h2⟩)
  -- For any n ≥ 2m: write q = n / m - 1 ≥ 1, r = m + n % m ∈ [m, 2m)
  have hupp : ∀ n : ℕ, 2 * m ≤ n →
      a n / (n : ℝ) ≤ a m / (m : ℝ) + (|B| + 2 * |a m|) / (n : ℝ) := by
    intro n hn
    let q := n / m - 1
    let r := m + n % m
    have hq1 : 1 ≤ q := by
      have : 2 ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    have hn_eq : n = q * m + r := by
      have hdm := Nat.div_add_mod n m
      dsimp only [q, r]
      have hqm : (n / m - 1) * m + m = m * (n / m) := by
        have h1 : 1 ≤ n / m := by omega
        calc (n / m - 1) * m + m = (n / m - 1 + 1) * m := by ring
          _ = n / m * m := by rw [Nat.sub_add_cancel h1]
          _ = m * (n / m) := mul_comm _ _
      omega
    have hr_lo : m ≤ r := by dsimp [r]; omega
    have hr_hi : r < 2 * m := by
      have := Nat.mod_lt n (by omega : 0 < m)
      dsimp [r]; omega
    have hstep := hiter q r (by omega)
    rw [← hn_eq] at hstep
    have hBm := hB r hr_lo hr_hi
    have hqm_le : (q : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      have : q * m ≤ n := by omega
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [div_le_iff₀ hn_pos]
    calc a n ≤ (q : ℝ) * a m + B := by linarith
      _ = ((q : ℝ) * (m : ℝ)) * (a m / (m : ℝ)) + B := by field_simp
      _ = (n : ℝ) * (a m / (m : ℝ)) + B - (r : ℝ) * (a m / (m : ℝ)) := by
          have hnr : (n : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
          rw [hnr]; ring
      _ ≤ (n : ℝ) * (a m / (m : ℝ)) + |B| + (2 * (m : ℝ)) * (|a m| / (m : ℝ)) := by
          have hr2 : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr_hi.le
          have hneg : -((r : ℝ) * (a m / (m : ℝ))) ≤ (r : ℝ) * (|a m| / (m : ℝ)) := by
            have : -(a m / (m : ℝ)) ≤ |a m| / (m : ℝ) := by
              rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs _) hm_pos.le
            nlinarith [show (0 : ℝ) ≤ r by positivity]
          have hmul : (r : ℝ) * (|a m| / (m : ℝ)) ≤ (2 * (m : ℝ)) * (|a m| / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hr2 (by positivity)
          linarith [le_abs_self B]
      _ = (a m / (m : ℝ) + (|B| + 2 * |a m|) / (n : ℝ)) * (n : ℝ) := by field_simp; ring
  let C := |B| + 2 * |a m|
  have hC : 0 ≤ C := by positivity
  let gap := (L + ε) - a m / (m : ℝ)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C / gap)
  refine ⟨max (2 * m) N0, fun n hn => ?_⟩
  have hn1 : 2 * m ≤ n := (le_max_left _ _).trans hn
  have hn2 : N0 ≤ n := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := by omega
  have hlow : L ≤ a n / (n : ℝ) := csInf_le hSbdd ⟨n, hn3, rfl⟩
  have hup := hupp n hn1
  have hsmall : C / (n : ℝ) < gap := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_lt_iff₀ hn_pos]
    have h1 : C / gap < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hn2)
    have h2 : C < (n : ℝ) * gap := (div_lt_iff₀ hgap).mp h1
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [gap, C] at hsmall ⊢ <;> linarith

lemma unrootedSum_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (β : ℝ) :
    unrootedSum a β = unrootedSum b β := by
  subst h
  congr

end OMA.P_polymer_collapse_H1

open OMA.P_polymer_collapse_H1 Filter Topology OMA.S_polymer_collapse_transition_exists in
theorem OMA.solution : OMA.R_polymer_collapse_transition_exists_R1.H1 := by
  intro b
  let c : ℝ := Real.exp (3 * b) / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let a : ℕ → ℝ := fun k => if hk : 3 ≤ k then haveI : NeZero (2 * (k - 1)) := ⟨by omega⟩; -Real.log (c * unrootedSum (2 * (k - 1)) b) else 0
  have hsub : ∀ m n : ℕ, 3 ≤ m → 3 ≤ n → a (m + n) ≤ a m + a n := by
    intro m n hm hn
    simp only [a, dif_pos hm, dif_pos hn, dif_pos (show 3 ≤ m + n by omega)]
    haveI : NeZero (m - 1) := ⟨by omega⟩
    haveI : NeZero (n - 1) := ⟨by omega⟩
    haveI : NeZero (2 * (m - 1)) := ⟨by omega⟩
    haveI : NeZero (2 * (n - 1)) := ⟨by omega⟩
    haveI : NeZero (2 * (m + n - 1)) := ⟨by omega⟩
    have hsm := unrootedSum_supermul (m := m - 1) (n := n - 1) (by omega) (by omega) b
    have hmul_pos1 : 0 < unrootedSum (2 * (m - 1)) b := unrootedSum_pos (k := m - 1) (by omega) b
    have hmul_pos2 : 0 < unrootedSum (2 * (n - 1)) b := unrootedSum_pos (k := n - 1) (by omega) b
    have hlen_eq : unrootedSum (2 * (m - 1) + 2 * (n - 1) + 2) b = unrootedSum (2 * (m + n - 1)) b :=
      unrootedSum_congr (by omega) b
    rw [hlen_eq] at hsm
    have hineq : (c * unrootedSum (2 * (m - 1)) b) * (c * unrootedSum (2 * (n - 1)) b) ≤
        c * unrootedSum (2 * (m + n - 1)) b := by
      have hce : c * (2 * Real.exp (-3 * b)) = 1 := by
        dsimp [c]
        calc Real.exp (3 * b) / 2 * (2 * Real.exp (-3 * b))
            = Real.exp (3 * b) * Real.exp (-3 * b) := by ring
          _ = Real.exp (3 * b + -3 * b) := (Real.exp_add _ _).symm
          _ = 1 := by simp
      calc (c * unrootedSum (2 * (m - 1)) b) * (c * unrootedSum (2 * (n - 1)) b)
          = c * c * (unrootedSum (2 * (m - 1)) b * unrootedSum (2 * (n - 1)) b) := by ring
        _ ≤ c * c * (2 * Real.exp (-3 * b) * unrootedSum (2 * (m + n - 1)) b) :=
            mul_le_mul_of_nonneg_left hsm (by positivity)
        _ = (c * (2 * Real.exp (-3 * b))) * (c * unrootedSum (2 * (m + n - 1)) b) := by ring
        _ = c * unrootedSum (2 * (m + n - 1)) b := by rw [hce, one_mul]
    have hlog := Real.log_le_log (by positivity) hineq
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    linarith
  have hbdd : ∃ K : ℝ, ∀ k : ℕ, 3 ≤ k → K * (k : ℝ) ≤ a k := by
    let M : ℝ := Real.log (36 * Real.exp (12 * |b|))
    let K : ℝ := -(|Real.log c| + |M|)
    refine ⟨K, fun k hk => ?_⟩
    simp only [a, dif_pos hk]
    haveI : NeZero (k - 1) := ⟨by omega⟩
    haveI : NeZero (2 * (k - 1)) := ⟨by omega⟩
    have hUpos : 0 < unrootedSum (2 * (k - 1)) b := unrootedSum_pos (k := k - 1) (by omega) b
    have hUle : unrootedSum (2 * (k - 1)) b ≤ polygonSum (2 * (k - 1)) b := by
      rw [polygonSum_eq_two_mul_unrootedSum]
      have : (1 : ℝ) ≤ 2 * ((2 * (k - 1) : ℕ) : ℝ) := by
        have : 1 ≤ 2 * (2 * (k - 1)) := by omega
        exact_mod_cast this
      nlinarith
    have hPle : polygonSum (2 * (k - 1)) b ≤ (36 * Real.exp (12 * |b|)) ^ (k - 1) := by
      calc polygonSum (2 * (k - 1)) b
          ≤ (6 : ℝ) ^ (2 * (k - 1)) * Real.exp (6 * |b| * ((2 * (k - 1) : ℕ) : ℝ)) :=
            polygonSum_le b
        _ = ((6 : ℝ) ^ 2) ^ (k - 1) * (Real.exp (12 * |b|)) ^ (k - 1) := by
            rw [pow_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        _ = (36 * Real.exp (12 * |b|)) ^ (k - 1) := by
            rw [mul_pow]; norm_num
    have hlog : Real.log (c * unrootedSum (2 * (k - 1)) b) ≤
        Real.log c + ((k - 1 : ℕ) : ℝ) * M := by
      rw [Real.log_mul hc_pos.ne' hUpos.ne']
      have h1 := Real.log_le_log hUpos (hUle.trans hPle)
      rw [Real.log_pow] at h1
      linarith
    have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have h1 : Real.log c ≤ |Real.log c| * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [le_abs_self (Real.log c), abs_nonneg (Real.log c)]
    have h2 : ((k - 1 : ℕ) : ℝ) * M ≤ |M| * (k : ℝ) := by
      calc ((k - 1 : ℕ) : ℝ) * M ≤ ((k - 1 : ℕ) : ℝ) * |M| :=
            mul_le_mul_of_nonneg_left (le_abs_self M) (Nat.cast_nonneg _)
        _ ≤ (k : ℝ) * |M| := mul_le_mul_of_nonneg_right hkm (abs_nonneg M)
        _ = |M| * (k : ℝ) := mul_comm _ _
    dsimp only [K]
    linarith
  obtain ⟨L0, hL0⟩ := fekete_from_three a hsub hbdd
  have hL : Tendsto (fun k : ℕ => Real.log (polygonSum (2 * k) b) / (2 * (k : ℝ)))
      atTop (𝓝 (-L0 / 2)) := by
    have hshift : Tendsto (fun k : ℕ => -(a (k + 1) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 (-L0)) :=
      (hL0.comp (tendsto_add_atTop_nat 1)).neg
    have hratio : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) atTop (𝓝 (1 / 2)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / 2 + 1 / (2 * (k : ℝ))) atTop (𝓝 (1 / 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
      rw [add_zero] at h1
      refine h1.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have hconst : Tendsto (fun k : ℕ => -Real.log c / (2 * (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hlogterm : Tendsto (fun k : ℕ => Real.log (4 * (k : ℝ)) / (2 * (k : ℝ))) atTop (𝓝 0) := by
      have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have hcomp := (hlogx.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).const_mul (2 : ℝ)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ((eventually_gt_atTop 0).mono fun k hk => ?_)
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      simp only [Function.comp_def]; field_simp; ring
    have hcomb := ((hshift.mul hratio).add hconst).add hlogterm
    rw [show -L0 * (1 / 2) + 0 + 0 = -L0 / 2 by ring] at hcomb
    refine hcomb.congr' ((eventually_ge_atTop 2).mono fun k hk => ?_)
    haveI : NeZero k := ⟨by omega⟩
    haveI : NeZero (2 * k) := ⟨by omega⟩
    have hUpos : 0 < unrootedSum (2 * k) b := unrootedSum_pos (k := k) hk b
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [a, dif_pos (show 3 ≤ k + 1 by omega), Nat.add_sub_cancel]
    rw [polygonSum_eq_two_mul_unrootedSum (2 * k) b,
      show (2 * ((2 * k : ℕ) : ℝ)) = 4 * (k : ℝ) by push_cast; ring,
      Real.log_mul (by positivity : (4 * (k : ℝ)) ≠ 0) hUpos.ne',
      Real.log_mul hc_pos.ne' hUpos.ne']
    field_simp; ring
  have heq : freeEnergy b = -L0 / 2 := hL.limUnder_eq
  rw [heq]
  exact hL
