import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3

open Finset
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3

namespace OMA.P_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3_H2

lemma cot_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    0 < Real.cot x := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩)
    (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos]))

lemma cot_le_cot_of_le {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < Real.pi / 2) :
    Real.cot y ≤ Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcy : 0 ≤ Real.cos y := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy1⟩).le
  have hcos : Real.cos y ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith [Real.pi_pos]) hxy
  have hsin : Real.sin x ≤ Real.sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy1.le hxy
  exact (div_le_div_of_nonneg_left hcy hsx hsin).trans (div_le_div_of_nonneg_right hcos hsx.le)

lemma cot_le_one_div {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    Real.cot x ≤ 1 / x := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩
  have htan : x ≤ Real.sin x / Real.cos x := by
    rw [← Real.tan_eq_sin_div_cos]
    exact (Real.lt_tan hx0 hx1).le
  have hmul : x * Real.cos x ≤ Real.sin x := (le_div_iff₀ hc).mp htan
  rw [Real.cot_eq_cos_div_sin, div_le_iff₀ hs]
  have hdiv : Real.cos x ≤ Real.sin x / x := (le_div_iff₀ hx0).mpr (by rwa [mul_comm] at hmul)
  have heq : Real.sin x / x = 1 / x * Real.sin x := by ring
  linarith

lemma cot_upper_bound {p u : ℕ} (hu : u ∈ Ico 1 p) :
    Real.cot (Real.pi * u / (2 * p)) ≤ 2 * (p : ℝ) / (3 * (u : ℝ)) := by
  obtain ⟨hx0, hx1⟩ := angle_bounds hu
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (Finset.mem_Ico.mp hu).1
  have h2 : 1 / (Real.pi * u / (2 * p)) ≤ 2 * (p : ℝ) / (3 * (u : ℝ)) := by
    rw [one_div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hu0.le)
  exact (cot_le_one_div hx0 hx1).trans h2

def rowTerm (c : ℤ) (n k : ℕ) : ℝ :=
  let s := (c * (2 * (k : ℤ) + 1) % (n : ℤ)).toNat
  ((if n ≤ 2 * s then 1 else 0) - (s % 2 : ℕ) : ℝ)

lemma rowTerm_bounds (c : ℤ) (n k : ℕ) :
    -1 ≤ rowTerm c n k ∧ rowTerm c n k ≤ 1 := by
  unfold rowTerm
  dsimp only
  set s := (c * (2 * (k : ℤ) + 1) % (n : ℤ)).toNat
  have hm : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hm with h | h <;> (rw [h]; split_ifs <;> constructor <;> norm_num)

lemma rowTerm_add_period (c : ℤ) (n k : ℕ) :
    rowTerm c n (k + n) = rowTerm c n k := by
  unfold rowTerm
  dsimp only
  have hmod : c * (2 * ((k + n : ℕ) : ℤ) + 1) % (n : ℤ) =
      c * (2 * (k : ℤ) + 1) % (n : ℤ) := by
    have heq : c * (2 * ((k + n : ℕ) : ℤ) + 1) =
        c * (2 * (k : ℤ) + 1) + (n : ℤ) * (2 * c) := by push_cast; ring
    rw [heq, Int.add_mul_emod_self_left]
  rw [hmod]

lemma sum_rowTerm_range (c : ℤ) {n : ℕ} (hn : Odd n) :
    ∑ j ∈ range n, rowTerm c n j = 0 := by
  have hcast : ((∑ j ∈ range n,
      let s := (c * (2 * (j : ℤ) + 1) % (n : ℤ)).toNat
      ((if n ≤ 2 * s then 1 else 0) - (s % 2 : ℕ) : ℤ) : ℤ) : ℝ) = 0 := by
    rw [centered_row c hn]; simp
  rw [Int.cast_sum] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rowTerm
  dsimp only
  split_ifs <;> push_cast <;> rfl

lemma sum_rowTerm_shift (c : ℤ) {n : ℕ} (hn : Odd n) (q : ℕ) :
    ∑ j ∈ range n, rowTerm c n (q + j) = 0 := by
  induction q with
  | zero => simpa using sum_rowTerm_range c hn
  | succ q ih =>
    have h1 := Finset.sum_range_succ (fun j => rowTerm c n (q + j)) n
    have h2 := Finset.sum_range_succ' (fun j => rowTerm c n (q + j)) n
    have hper : rowTerm c n (q + n) = rowTerm c n (q + 0) := by
      simpa using rowTerm_add_period c n q
    have heq : ∑ j ∈ range n, rowTerm c n (q + 1 + j) =
        ∑ j ∈ range n, rowTerm c n (q + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    linarith

lemma sum_rowTerm_mul_period (c : ℤ) {n : ℕ} (hn : Odd n) (q k : ℕ) :
    ∑ j ∈ range (n * k), rowTerm c n (q + j) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    have htail : ∑ j ∈ range n, rowTerm c n (q + (n * k + j)) = 0 := by
      simpa [Nat.add_assoc] using sum_rowTerm_shift c hn (q + n * k)
    linarith

lemma partial_sum_rowTerm_ge (c : ℤ) {n : ℕ} (hn : Odd n) (q t : ℕ) :
    -(n : ℝ) / 2 ≤ ∑ j ∈ range t, rowTerm c n (q + j) := by
  have hn0 : 0 < n := by obtain ⟨m, rfl⟩ := hn; omega
  rw [← Nat.div_add_mod t n, Finset.sum_range_add, sum_rowTerm_mul_period c hn q (t / n), zero_add]
  set r := t % n
  have hr : r < n := Nat.mod_lt t hn0
  have hshift : ∑ x ∈ range r, rowTerm c n (q + (n * (t / n) + x)) =
      ∑ x ∈ range r, rowTerm c n (q + n * (t / n) + x) :=
    Finset.sum_congr rfl fun x _ => by congr 1; omega
  rw [hshift]
  set q' := q + n * (t / n)
  by_cases hhalf : 2 * r ≤ n
  · have hlow : ∑ _x ∈ range r, (-1 : ℝ) ≤ ∑ x ∈ range r, rowTerm c n (q' + x) :=
      Finset.sum_le_sum fun x _ => (rowTerm_bounds c n (q' + x)).1
    have hconst : ∑ _x ∈ range r, (-1 : ℝ) = -(r : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hr_real : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhalf
    linarith
  · have hsplit : ∑ x ∈ range (r + (n - r)), rowTerm c n (q' + x) =
        (∑ x ∈ range r, rowTerm c n (q' + x)) +
          ∑ x ∈ range (n - r), rowTerm c n (q' + (r + x)) :=
      Finset.sum_range_add (fun x => rowTerm c n (q' + x)) r (n - r)
    rw [show r + (n - r) = n by omega, sum_rowTerm_shift c hn q'] at hsplit
    have hup : ∑ x ∈ range (n - r), rowTerm c n (q' + (r + x)) ≤
        ∑ _x ∈ range (n - r), (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => (rowTerm_bounds c n (q' + (r + x))).2
    have hconst : ∑ _x ∈ range (n - r), (1 : ℝ) = ((n - r : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hnr_real : 2 * ((n - r : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 2 * (n - r) ≤ n by omega)
    linarith

lemma abel_sum_eq (f w : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 1), f j * w j =
      (∑ j ∈ range (m + 1), f j) * w m +
        ∑ j ∈ range m, (∑ i ∈ range (j + 1), f i) * (w j - w (j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun j => f j * w j) (m + 1), ih,
      Finset.sum_range_succ (fun j => (∑ i ∈ range (j + 1), f i) * (w j - w (j + 1))) m,
      Finset.sum_range_succ f (m + 1)]
    ring

lemma telescope_weights (w : ℕ → ℝ) (m : ℕ) :
    w m + ∑ j ∈ range m, (w j - w (j + 1)) = w 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ (fun j => w j - w (j + 1)) m]; linarith

lemma abel_sum_ge (f w : ℕ → ℝ) (B : ℝ) (m : ℕ)
    (hS : ∀ k ≤ m, B ≤ ∑ i ∈ range (k + 1), f i)
    (hw0 : 0 ≤ w m) (hdec : ∀ j < m, w (j + 1) ≤ w j) :
    B * w 0 ≤ ∑ j ∈ range (m + 1), f j * w j := by
  rw [abel_sum_eq]
  have h1 : B * w m ≤ (∑ j ∈ range (m + 1), f j) * w m :=
    mul_le_mul_of_nonneg_right (hS m le_rfl) hw0
  have h2 : ∑ j ∈ range m, B * (w j - w (j + 1)) ≤
      ∑ j ∈ range m, (∑ i ∈ range (j + 1), f i) * (w j - w (j + 1)) :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (hS j (Finset.mem_range.mp hj).le)
        (sub_nonneg.mpr (hdec j (Finset.mem_range.mp hj)))
  have h3 : B * w m + ∑ j ∈ range m, B * (w j - w (j + 1)) = B * w 0 := by
    rw [← Finset.mul_sum, ← mul_add, telescope_weights]
  linarith

theorem solution_proof : OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3.H2 := by
  intro p hp hp2 n hn
  dsimp only
  let K (u : ℕ) : ℝ := Real.cot (Real.pi * u / (2 * p))
  let D (u : ℕ) : ℝ :=
    let s := ((-Nat.gcdA p n * u) % (n : ℤ)).toNat
    if u < 7 * n then 0 else ((if n ≤ 2 * s then 1 else 0) - (s % 2 : ℕ) : ℝ)
  change 0 ≤ 25 * (∑ u ∈ (Ico 1 p).filter Odd, D u * K n * K u) + (p : ℝ) * (p / n : ℕ)
  obtain ⟨hn_ico, hno⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn1, hnp⟩ := Finset.mem_Ico.mp hn_ico
  have hpm : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2.ne')
  have hnm : n % 2 = 1 := Nat.odd_iff.mp hno
  by_cases hcut : p ≤ 7 * n
  · have hsum0 : ∑ u ∈ (Ico 1 p).filter Odd, D u * K n * K u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hup : u < p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
      have hDu : D u = 0 := by dsimp only [D]; rw [if_pos (by omega)]
      rw [hDu, zero_mul, zero_mul]
    rw [hsum0]; positivity
  have h7np : 7 * n < p := by omega
  set L := (p - 7 * n) / 2
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  have hL_eq : 7 * n + 2 * L = p := by dsimp [L]; omega
  set m := L - 1
  have hm_eq : m + 1 = L := by dsimp [m]; omega
  set q := (7 * n - 1) / 2
  have hq_eq : 2 * q + 1 = 7 * n := by dsimp [q]; omega
  have hsub : (Ico (7 * n) p).filter Odd ⊆ (Ico 1 p).filter Odd := by
    intro u hu
    obtain ⟨hu_ico, huo⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_Ico.mp hu_ico
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hu2⟩, huo⟩
  have hrestrict : ∑ u ∈ (Ico (7 * n) p).filter Odd, D u * K n * K u =
      ∑ u ∈ (Ico 1 p).filter Odd, D u * K n * K u := by
    refine Finset.sum_subset hsub fun u hu hnot => ?_
    have hlt : u < 7 * n := by
      obtain ⟨hu_ico, huo⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hu2⟩ := Finset.mem_Ico.mp hu_ico
      by_contra hge
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hu2⟩, huo⟩)
    have hDu : D u = 0 := by dsimp only [D]; rw [if_pos hlt]
    rw [hDu, zero_mul, zero_mul]
  have hbij : ∑ u ∈ (Ico (7 * n) p).filter Odd, D u * K n * K u =
      K n * ∑ j ∈ range (m + 1),
        rowTerm (-Nat.gcdA p n) n (q + j) * K (7 * n + 2 * j) := by
    rw [Finset.mul_sum]; symm
    refine Finset.sum_bij' (fun j _ => 7 * n + 2 * j) (fun u _ => (u - 7 * n) / 2)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.odd_iff]; omega
    · intro u hu
      obtain ⟨hu_ico, huo⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_Ico.mp hu_ico
      have hum : u % 2 = 1 := Nat.odd_iff.mp huo
      exact Finset.mem_range.mpr (by omega)
    · intro j _; omega
    · intro u hu
      obtain ⟨hu_ico, huo⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, _⟩ := Finset.mem_Ico.mp hu_ico
      have hum : u % 2 = 1 := Nat.odd_iff.mp huo
      omega
    · intro j _
      have hcast : ((7 * n + 2 * j : ℕ) : ℤ) = 2 * ((q + j : ℕ) : ℤ) + 1 := by
        rw [show 7 * n + 2 * j = 2 * (q + j) + 1 by omega]; push_cast; ring
      have hDval : D (7 * n + 2 * j) = rowTerm (-Nat.gcdA p n) n (q + j) := by
        dsimp only [D]; rw [if_neg (by omega)]; unfold rowTerm; dsimp only; rw [hcast]
      rw [hDval]; ring
  have habel : -(n : ℝ) / 2 * K (7 * n) ≤
      ∑ j ∈ range (m + 1), rowTerm (-Nat.gcdA p n) n (q + j) * K (7 * n + 2 * j) := by
    have hraw := abel_sum_ge
      (fun j => rowTerm (-Nat.gcdA p n) n (q + j)) (fun j => K (7 * n + 2 * j))
      (-(n : ℝ) / 2) m
      (fun k _ => partial_sum_rowTerm_ge (-Nat.gcdA p n) hno q (k + 1))
      (by
        obtain ⟨hx0, hx1⟩ := angle_bounds (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
          7 * n + 2 * m ∈ Ico 1 p)
        exact (cot_pos_of_mem_Ioo hx0 hx1).le)
      (by
        intro j hj
        obtain ⟨hx0, _⟩ := angle_bounds (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
          7 * n + 2 * j ∈ Ico 1 p)
        obtain ⟨_, hy1⟩ := angle_bounds (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
          7 * n + 2 * (j + 1) ∈ Ico 1 p)
        have hle : Real.pi * (7 * n + 2 * j : ℕ) / (2 * (p : ℝ)) ≤
            Real.pi * (7 * n + 2 * (j + 1) : ℕ) / (2 * (p : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (by exact_mod_cast (show 7 * n + 2 * j ≤ 7 * n + 2 * (j + 1) by omega))
              Real.pi_pos.le)
            (by positivity)
        exact cot_le_cot_of_le hx0 hle hy1)
    simpa using hraw
  have h7n_ico : 7 * n ∈ Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, h7np⟩
  have hKn_pos : 0 < K n := by
    obtain ⟨hx0, hx1⟩ := angle_bounds hn_ico; exact cot_pos_of_mem_Ioo hx0 hx1
  have hK7_pos : 0 < K (7 * n) := by
    obtain ⟨hx0, hx1⟩ := angle_bounds h7n_ico; exact cot_pos_of_mem_Ioo hx0 hx1
  have hsum_lb : -((n : ℝ) / 2 * (K (7 * n) * K n)) ≤
      ∑ u ∈ (Ico 1 p).filter Odd, D u * K n * K u := by
    rw [← hrestrict, hbij]
    calc
      -((n : ℝ) / 2 * (K (7 * n) * K n)) = K n * (-(n : ℝ) / 2 * K (7 * n)) := by ring
      _ ≤ K n * ∑ j ∈ range (m + 1),
          rowTerm (-Nat.gcdA p n) n (q + j) * K (7 * n + 2 * j) :=
        mul_le_mul_of_nonneg_left habel hKn_pos.le
  have hn_pos_real : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hKn_mul : K n * (3 * (n : ℝ)) ≤ 2 * (p : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))).mp (cot_upper_bound hn_ico)
  have hK7_ub : K (7 * n) ≤ 2 * (p : ℝ) / (21 * (n : ℝ)) := by
    have h := cot_upper_bound h7n_ico
    rwa [show (3 : ℝ) * ((7 * n : ℕ) : ℝ) = 21 * (n : ℝ) by push_cast; ring] at h
  have hK7_mul : K (7 * n) * (21 * (n : ℝ)) ≤ 2 * (p : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 21 * (n : ℝ))).mp hK7_ub
  have hprod_mul : (K n * (3 * (n : ℝ))) * (K (7 * n) * (21 * (n : ℝ))) ≤
      (2 * (p : ℝ)) * (2 * (p : ℝ)) :=
    (mul_le_mul_of_nonneg_right hKn_mul (by positivity)).trans
      (mul_le_mul_of_nonneg_left hK7_mul (by positivity))
  have hdiv : n * (p / n) + p % n = p := Nat.div_add_mod p n
  have hmod : p % n < n := Nat.mod_lt p (by omega)
  have h7n_le : n * 7 ≤ n * (p / n) :=
    Nat.mul_le_mul_left n ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have h7p : 7 * p ≤ 8 * (n * (p / n)) := by omega
  have h7p_real : 7 * (p : ℝ) ≤ 8 * (n : ℝ) * ((p / n : ℕ) : ℝ) := by
    have h' : ((7 * p : ℕ) : ℝ) ≤ ((8 * (n * (p / n)) : ℕ) : ℝ) := by exact_mod_cast h7p
    push_cast at h'; simpa [mul_assoc] using h'
  have hp2_le : 7 * ((p : ℝ) * (p : ℝ)) ≤
      8 * (n : ℝ) * ((p : ℝ) * ((p / n : ℕ) : ℝ)) := by
    calc
      7 * ((p : ℝ) * (p : ℝ)) = (p : ℝ) * (7 * (p : ℝ)) := by ring
      _ ≤ (p : ℝ) * (8 * (n : ℝ) * ((p / n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h7p_real (by positivity)
      _ = 8 * (n : ℝ) * ((p : ℝ) * ((p / n : ℕ) : ℝ)) := by ring
  have hprod_simp : 63 * ((n : ℝ) * (n : ℝ) * (K (7 * n) * K n)) ≤
      4 * ((p : ℝ) * (p : ℝ)) := by
    have hl : (K n * (3 * (n : ℝ))) * (K (7 * n) * (21 * (n : ℝ))) =
        63 * ((n : ℝ) * (n : ℝ) * (K (7 * n) * K n)) := by ring
    have hr : (2 * (p : ℝ)) * (2 * (p : ℝ)) = 4 * ((p : ℝ) * (p : ℝ)) := by ring
    linarith
  have hX_nonneg : 0 ≤ (n : ℝ) * (n : ℝ) * (K (7 * n) * K n) := by positivity
  have h400 : (32 * (n : ℝ)) * (25 * ((n : ℝ) / 2 * (K (7 * n) * K n))) ≤
      (32 * (n : ℝ)) * ((p : ℝ) * ((p / n : ℕ) : ℝ)) := by
    have hl : (32 * (n : ℝ)) * (25 * ((n : ℝ) / 2 * (K (7 * n) * K n))) =
        400 * ((n : ℝ) * (n : ℝ) * (K (7 * n) * K n)) := by ring
    have hr : (32 * (n : ℝ)) * ((p : ℝ) * ((p / n : ℕ) : ℝ)) =
        4 * (8 * (n : ℝ) * ((p : ℝ) * ((p / n : ℕ) : ℝ))) := by ring
    linarith
  have hmain : 25 * ((n : ℝ) / 2 * (K (7 * n) * K n)) ≤
      (p : ℝ) * ((p / n : ℕ) : ℝ) :=
    le_of_mul_le_mul_left h400 (by positivity : (0 : ℝ) < 32 * (n : ℝ))
  linarith

end OMA.P_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3_H2

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3.H2 :=
  OMA.P_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3_H2.solution_proof
