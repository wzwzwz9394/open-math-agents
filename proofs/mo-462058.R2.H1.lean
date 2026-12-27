import OMAReductions.R_mo_462058_R2

/-!
# Identifying a singleton by first moments on the quarter-plane

Source: GSofer, https://mathoverflow.net/questions/462058
Formalization by Brean0. The argument uses the Gram identity in the
reduction by a458312 (#362018). See also domotorp's squared-binomial
observation and Timothy Chow's suggestion to study individual layers.

For a point (a,b) at distance d, let P count walks back to the origin.
The first two nonzero coefficients of its contribution to the total
reading are P(d)^2 and 2 P(d) P(d+2). At a fixed d the binomial P(d)
strictly increases towards the diagonal up to reflection, whereas

  P(d+2) / P(d) = (d+1)(d+2)(d+4) / ((a+2)(b+2))

strictly decreases. A sum matching the singleton at the leading
coefficient therefore overshoots the next one unless one contributor
is the singleton or its reflection. Positivity excludes all others.

The argument works on every finite ball. No finiteness or antichain
assumption on the competing configuration is needed.
-/

section
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/-- The number of walks of length `n` from `v` back to the corner. -/
def gridP : ℕ → Vertex → ℚ
  | 0, v => if v=(0,0) then 1 else 0
  | n+1, v => ((neighbors v).map (gridP n)).sum

/-- A walk reaches the corner only from within its length, with matching parity. -/
lemma gridP_far (n : ℕ) (v : Vertex) (h : n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2) :
    gridP n v = 0 := by
  induction n generalizing v with
  | zero => rw [gridP, if_neg]; rintro rfl; simp at h
  | succ n ih =>
    rw [gridP]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    exact ih u (by have := near hu; omega)

lemma gridP_nonneg (n : ℕ) (v : Vertex) : 0 ≤ gridP n v := by
  induction n generalizing v with
  | zero => rw [gridP]; positivity
  | succ n ih =>
    rw [gridP]
    exact List.sum_nonneg fun x hx => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx; exact ih u

/-- The reflection exchanging the axes preserves the counts. -/
lemma gridP_swap (n a b : ℕ) : gridP n (b,a) = gridP n (a,b) := by
  induction n generalizing a b with
  | zero => simp [gridP, and_comm]
  | succ n ih =>
    simp only [gridP, neighbors]
    split_ifs <;> simp [ih] <;> ring

/-- A shortest return interleaves two lists of steps towards the axes. -/
lemma geoCount (n a b : ℕ) (e : a+b=n) : gridP n (a,b) = n.choose a := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp [gridP]
  | succ n ih =>
    rw [gridP]
    have h₁ := gridP_far n (a+1,b) (.inl (by dsimp; omega))
    have h₂ := gridP_far n (a,b+1) (.inl (by dsimp; omega))
    rcases a with _|a <;> rcases b with _|b
    · omega
    · simp [neighbors, h₁, h₂, ih 0 b (by omega)]
    · obtain rfl : a = n := by omega
      simp [neighbors, h₁, h₂, ih _ 0 rfl]
    · simp [neighbors, h₁, h₂, ih a (b+1) (by omega), ih (a+1) b (by omega),
        Nat.choose_succ_succ]

lemma gridP_pos (v : Vertex) : 0 < gridP (v.1+v.2) v := by
  obtain ⟨a,b⟩ := v
  rw [geoCount _ a b rfl]
  exact Nat.cast_pos.2 (Nat.choose_pos (by omega))

/-- With two extra steps there is one step away from an axis. The two
summands distinguish which coordinate receives the extra pair. -/
lemma nextCount (n a b : ℕ) (e : a+b=n) :
    gridP (n+2) (a,b) = ((a:ℚ)+1)*(n+2).choose b + ((b:ℚ)+1)*(n+2).choose a := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    norm_num [gridP, neighbors]
  | succ n ih =>
    rw [gridP]
    have h₁ : gridP (n+2) (a+1,b) = (n+2).choose b :=
      (gridP_swap _ b (a+1)).trans (geoCount _ _ _ (by omega))
    have h₂ : gridP (n+2) (a,b+1) = (n+2).choose a := geoCount _ _ _ (by omega)
    rcases a with _|a <;> rcases b with _|b
    · omega
    · simp [neighbors, h₁, h₂, ih 0 b (by omega)]
      rw [Nat.choose_succ_succ' (n+2) b]
      push_cast
      ring
    · simp [neighbors, h₁, h₂, ih a 0 (by omega)]
      rw [Nat.choose_succ_succ' (n+2) a]
      push_cast
      ring
    · simp [neighbors, h₁, h₂, ih a (b+1) (by omega), ih (a+1) b (by omega)]
      rw [Nat.choose_succ_succ (n+2) b, Nat.choose_succ_succ (n+2) a]
      push_cast
      ring

lemma grid_choose_lt {n i j : ℕ} (hij : i < j) (hj : 2 * j ≤ n) :
    n.choose i < n.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have rise : n.choose j < n.choose (j + 1) := by
      suffices n.choose j * (j + 1) < n.choose (j + 1) * (j + 1) from
        Nat.lt_of_mul_lt_mul_right this
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    rcases (show i ≤ j by omega).eq_or_lt with rfl | lt
    · exact rise
    · exact (ih lt (by omega)).trans rise

lemma grid_choose_min (a b : ℕ) :
    (a + b).choose a = (a + b).choose (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.choose_symm_add]

lemma grid_choose_shift (n a b : ℕ) (hn : n = a + b) :
    ((a : ℚ) + 1) * ((n + 2).choose b : ℚ) * (a + 2) =
      (n.choose b : ℚ) * (n + 1) * (n + 2) := by
  have e := Nat.choose_mul_succ_eq n b
  have f := Nat.choose_mul_succ_eq (n + 1) b
  rw [show n + 1 - b = a + 1 by omega] at e
  rw [show n + 1 + 1 - b = a + 2 by omega] at f
  have shift : (a + 1) * (n + 2).choose b * (a + 2) = n.choose b * (n + 1) * (n + 2) := by
    rw [e, mul_right_comm ((n + 1).choose b) (a + 1), f]
    ring
  exact_mod_cast shift

lemma grid_ratio (a b : ℕ) :
    ((a : ℚ) + 1) * ((a + b + 2).choose b : ℚ) +
      ((b : ℚ) + 1) * ((a + b + 2).choose a : ℚ) =
    ((a + b).choose a : ℚ) * (((a : ℚ) + b + 1) * (a + b + 2) * (a + b + 4)) /
      ((a + 2) * (b + 2)) := by
  have e := grid_choose_shift (a + b) a b rfl
  have f := grid_choose_shift (a + b) b a (by omega)
  rw [← Nat.choose_symm_add] at e
  push_cast at e f
  apply (eq_div_iff (by positivity)).mpr
  linear_combination (b + 2) * e + (a + 2) * f

lemma ratio_compare (u v : ℕ × ℕ) (hs : u.1 + u.2 = v.1 + v.2)
    (hc : gridP (u.1+u.2) u ≤ gridP (v.1+v.2) v) :
    u = v ∨ u = (v.2, v.1) ∨
      gridP (u.1+u.2) u * gridP (v.1+v.2+2) v < gridP (v.1+v.2) v * gridP (u.1+u.2+2) u := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  dsimp only at *
  rw [geoCount _ a b rfl, geoCount _ c d rfl, nextCount _ a b rfl, nextCount _ c d rfl]
  rw [geoCount _ a b rfl, geoCount _ c d rfl, Nat.cast_le, grid_choose_min,
    grid_choose_min c d, ← hs] at hc
  have hle : min a b ≤ min c d := by
    by_contra! h
    exact hc.not_gt (grid_choose_lt h (by omega))
  rcases hle.eq_or_lt with he | h
  · simp only [Prod.mk.injEq]
    omega
  right
  right
  have s : (a : ℚ) + b = (c : ℚ) + d := by exact_mod_cast hs
  have lt : ((a : ℚ) + 2) * (b + 2) < (c + 2) * (d + 2) := by
    rcases le_total a b with hab | hab
    · have ac : (a : ℚ) < c := by exact_mod_cast (show a < c by omega)
      have ad : (a : ℚ) < d := by exact_mod_cast (show a < d by omega)
      nlinarith [mul_pos (sub_pos.mpr ac) (sub_pos.mpr ad)]
    · have bc : (b : ℚ) < c := by exact_mod_cast (show b < c by omega)
      have bd : (b : ℚ) < d := by exact_mod_cast (show b < d by omega)
      nlinarith [mul_pos (sub_pos.mpr bc) (sub_pos.mpr bd)]
  have u0 := Nat.choose_pos (show a ≤ a + b by omega)
  have v0 := Nat.choose_pos (show c ≤ c + d by omega)
  rw [grid_ratio, grid_ratio, s, ← mul_div_assoc, ← mul_div_assoc, mul_left_comm
    (((a + b).choose a : ℚ)) (((c + d).choose c : ℚ))]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) lt

lemma conv_zero (n : ℕ) (v : Vertex) (h : n < v.1 + v.2) :
    (∑ j ∈ range (2 * n + 1), gridP j v * gridP (2 * n - j) v) = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hj : j < v.1 + v.2
  · rw [gridP_far j v (.inl hj), zero_mul]
  · rw [gridP_far (2 * n - j) v (.inl (by omega)), mul_zero]

lemma conv_diag (v : Vertex) :
    (∑ j ∈ range (2 * (v.1 + v.2) + 1), gridP j v * gridP (2 * (v.1 + v.2) - j) v) =
      gridP (v.1 + v.2) v ^ 2 := by
  let a := v.1 + v.2
  change (∑ j ∈ range (2 * a + 1), gridP j v * gridP (2 * a - j) v) = gridP a v ^ 2
  rw [sum_eq_single_of_mem a (mem_range.mpr (by omega) : a ∈ range (2 * a + 1))]
  · rw [show 2 * a - a = a by omega, pow_two]
  · intro j hj hne
    rw [mem_range] at hj
    by_cases h : j < a
    · rw [gridP_far j v (.inl h), zero_mul]
    · rw [gridP_far (2 * a - j) v (.inl (by omega)), mul_zero]

lemma conv_next (v : Vertex) :
    (∑ j ∈ range (2 * (v.1 + v.2 + 1) + 1),
      gridP j v * gridP (2 * (v.1 + v.2 + 1) - j) v) =
      2 * gridP (v.1 + v.2) v * gridP (v.1 + v.2 + 2) v := by
  let a := v.1 + v.2
  let f : ℕ → ℚ := fun j => gridP j v * gridP (2 * (a + 1) - j) v
  have sub : ({a, a + 2} : Finset ℕ) ⊆ range (2 * (a + 1) + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    omega
  have hsum : ∑ j ∈ ({a, a + 2} : Finset ℕ), f j =
      ∑ j ∈ range (2 * (a + 1) + 1), f j := by
    apply sum_subset sub
    intro j hj hnot
    simp only [mem_insert, mem_singleton] at hnot
    rw [mem_range] at hj
    dsimp [f]
    by_cases h : j < a ∨ j % 2 ≠ a % 2
    · rw [gridP_far j v h, zero_mul]
    · rw [gridP_far (2 * (a + 1) - j) v (.inl (by omega)), mul_zero]
  change (∑ j ∈ range (2 * (a + 1) + 1), f j) = 2 * gridP a v * gridP (a + 2) v
  rw [← hsum, sum_insert (by simp : a ∉ ({a + 2} : Finset ℕ)), sum_singleton]
  dsimp [f]
  rw [show 2 * (a + 1) - a = a + 2 by omega, show 2 * (a + 1) - (a + 2) = a by omega]
  ring

/- A finite sum of nonnegative spectra cannot imitate a single spectrum
if the second-to-first ratio is strictly larger at any other possible
leading point of sufficiently small amplitude. -/
theorem identify (C : ℕ → Vertex → ℚ)
    (pos : ∀ (n : ℕ) (v : Vertex), 0 ≤ C n v)
    (early : ∀ (n : ℕ) (v : Vertex), n < v.1+v.2 → C n v = 0)
    (start : ∀ v : Vertex, 0 < C (v.1+v.2) v)
    (symm : ∀ (n : ℕ) (v : Vertex), C n (v.2,v.1) = C n v)
    (S : Finset Vertex) (p : Vertex) (R : ℕ) (hR : p.1+p.2+1 ≤ R)
    (hS : ∀ v ∈ S, v.1+v.2 ≤ R)
    (same : ∀ n ≤ R, ∑ v ∈ S, C n v = C n p)
    (cmp : ∀ v : Vertex, v.1+v.2 = p.1+p.2 →
      C (p.1+p.2) v ≤ C (p.1+p.2) p →
      v = p ∨ v = (p.2,p.1) ∨
        C (p.1+p.2+1) p * C (p.1+p.2) v < C (p.1+p.2+1) v * C (p.1+p.2) p) :
    (p ∈ S → S = {p}) ∧ (p ∉ S → S = {(p.2,p.1)}) := by
  let d := p.1+p.2
  have base : 0 < C d p := start p
  have le (n : ℕ) (hn : n ≤ R) {v : Vertex} (hv : v ∈ S) : C n v ≤ C n p := by
    rw [← same n hn]
    exact single_le_sum (fun w _ => pos n w) hv
  have only (u : Vertex) (hu : u ∈ S) (e : ∀ n, C n u = C n p) : S = {u} := by
    ext v
    rw [mem_singleton]
    refine ⟨fun hv => ?_,fun h => h.symm ▸ hu⟩
    by_contra hne
    let n := v.1+v.2
    have hsum : C n v ≤ ∑ w ∈ S.erase u, C n w :=
      single_le_sum (fun w _ => pos n w) (mem_erase.mpr ⟨hne,hv⟩)
    have h := sum_erase_add _ (C n) hu
    rw [same n (hS _ hv),e] at h
    exact (start v).not_ge (show C n v ≤ 0 by linarith)
  refine ⟨fun hp => only p hp fun _ => rfl, fun hp => ?_⟩
  by_cases hq : (p.2,p.1) ∈ S
  · exact only _ hq fun n => symm n p
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ S, C d u ≠ 0 := by
    by_contra! h
    exact base.ne' ((same d (by omega)).symm.trans (sum_eq_zero h))
  have strict (v : Vertex) (hv : v ∈ S) (hh : C d v ≠ 0) :
      C (d+1) p * C d v < C (d+1) v * C d p := by
    have equal : v.1+v.2 = p.1+p.2 := by
      rcases lt_trichotomy (v.1+v.2) d with h|h|h
      · have hl := le (v.1+v.2) (hS v hv) hv
        rw [early _ p h] at hl
        exact ((start v).not_ge hl).elim
      · exact h
      · exact (hh (early d v h)).elim
    exact ((cmp v equal (le d (by omega) hv)).resolve_left fun e => hp (e ▸ hv)).resolve_left
      fun e => hq (e ▸ hv)
  have hsum : (∑ v ∈ S, C (d+1) p * C d v) <
      ∑ v ∈ S, C (d+1) v * C d p := by
    apply sum_lt_sum _ ⟨u,hu,strict u hu hu'⟩
    intro v hv
    by_cases h : C d v = 0
    · rw [h,mul_zero]
      exact mul_nonneg (pos _ _) base.le
    exact (strict v hv h).le
  rw [← mul_sum, ← sum_mul, same d (by omega), same (d+1) (by omega)] at hsum
  exact (lt_irrefl _ hsum).elim

/- The coefficient of a marked vertex is independent of the coloring.
Specialize a458312's Gram identity (#362018) to the first moment. -/
theorem moments (f : Vertex → Bool) (S : Finset Vertex)
    (R : ℕ) (mem : ∀ v : Vertex, v ∈ S ↔ v.1+v.2 ≤ R ∧ f v = true)
    (n : ℕ) (hn : n ≤ R) :
    (∑ v ∈ S, ∑ j ∈ range (2*n+1), gridP j v * gridP (2*n-j) v) =
    ((walkSums f (2*n) (0,0)).map (fun a => (a.choose 1 : ℚ))).sum := by
  obtain ⟨V,W,obs,hz,hs,h₀,hm⟩ := counts f
  have hw (j : ℕ) : ∀ v, W j 0 v = gridP j v := by
    induction j with
    | zero => simp [hz, gridP]
    | succ j ih => intro v; rw [hs, funext fun v => (h₀ j v).trans (ih v), gridP]
  have h := gram hz hs h₀ hm (2*n) 0 0 (Iic ((2*n,2*n) : Vertex) ∪ S)
    fun _ h => mem_union_left _ (inside h)
  rw [obs] at h
  simp only [hw,← sum_filter] at h
  rw [← h, sum_comm (s := range (2*n+1))]
  apply sum_subset
  · intro v hv
    exact mem_filter.mpr ⟨mem_union_right _ hv, ((mem v).mp hv).2⟩
  · intro v hv hnot
    have hh : n < v.1+v.2 := by
      by_contra! he
      exact hnot ((mem _).mpr ⟨he.trans hn,(mem_filter.mp hv).2⟩)
    exact conv_zero n v hh

theorem comparePoint (C : ℕ → Vertex → ℚ)
    (diag : ∀ v : Vertex, C (v.1+v.2) v = gridP (v.1+v.2) v ^ 2)
    (nxt : ∀ v : Vertex, C (v.1+v.2+1) v = 2 * gridP (v.1+v.2) v * gridP (v.1+v.2+2) v)
    (p v : Vertex) (h : v.1+v.2 = p.1+p.2)
    (le : C (p.1+p.2) v ≤ C (p.1+p.2) p) :
    v = p ∨ v = (p.2,p.1) ∨
      C (p.1+p.2+1) p * C (p.1+p.2) v < C (p.1+p.2+1) v * C (p.1+p.2) p := by
  have hd := diag v
  have hn := nxt v
  rw [h] at hd hn
  rw [hd, diag] at le
  have hv : 0 < gridP (p.1+p.2) v := h ▸ gridP_pos v
  have hp := gridP_pos p
  have hw : gridP (v.1+v.2) v ≤ gridP (p.1+p.2) p := by
    rw [h]
    nlinarith
  refine (ratio_compare v p h hw).imp_right (Or.imp_right fun lt => ?_)
  rw [h] at lt
  rw [nxt p, hd, hn, diag p]
  linear_combination 2 * gridP (p.1+p.2) p * gridP (p.1+p.2) v * lt

/-- A single occupied vertex is determined up to reflection by just the
first moments. The competing coloring may even have infinite support. -/
theorem OMA.solution : OMA.R_mo_462058_R2.H1 := by
  intro f g p one _ _ equal
  let C := fun n v => ∑ j ∈ range (2*n+1), gridP j v * gridP (2*n-j) v
  have cp (n : ℕ) (v : Vertex) : 0 ≤ C n v :=
    sum_nonneg (fun _ _ => mul_nonneg (gridP_nonneg _ _) (gridP_nonneg _ _))
  have cb (v : Vertex) : 0 < C (v.1+v.2) v := by
    unfold C
    rw [conv_diag]
    exact pow_pos (gridP_pos v) _
  have cm (n : ℕ) (v : Vertex) : C n (v.2,v.1) = C n v := by
    unfold C
    exact sum_congr rfl fun j _ => congrArg₂ (· * ·)
      (gridP_swap j v.1 v.2) (gridP_swap (2*n-j) v.1 v.2)
  let S (R : ℕ) := (Iic ((R,R) : Vertex)).filter fun v => v.1+v.2 ≤ R ∧ g v
  have mem (R : ℕ) (v : Vertex) : v ∈ S R ↔ v.1+v.2 ≤ R ∧ g v = true := by
    unfold S
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨inside h.1,h⟩⟩
  have cut (R : ℕ) (hR : p.1+p.2+1 ≤ R) :
      (p ∈ S R → S R = {p}) ∧ (p ∉ S R → S R = {(p.2,p.1)}) := by
    have same : ∀ n ≤ R, ∑ v ∈ S R, C n v = C n p := by
      intro n hn
      have hf := moments f {p} R (fun v => by
        rw [one,mem_singleton]
        exact ⟨fun h => ⟨by rw [h];omega,h⟩,And.right⟩) n hn
      rw [sum_singleton, equal] at hf
      exact (moments g (S R) R (mem R) n hn).trans hf.symm
    exact identify C cp conv_zero cb cm (S R) p R hR
      (fun v h => ((mem R v).mp h).1) same
      (comparePoint C conv_diag conv_next p)
  by_cases h : g p = true
  · left
    funext v
    have hv := mem (v.1+v.2+(p.1+p.2+1)) v
    rw [(cut (v.1+v.2+(p.1+p.2+1)) (Nat.le_add_left _ _)).1 ((mem _ p).2 ⟨by omega, h⟩),
      mem_singleton, and_iff_right (Nat.le_add_right _ _)] at hv
    exact Bool.eq_iff_iff.2 ((one v).trans hv)
  right
  intro v
  have hv := mem (v.2+v.1+(p.1+p.2+1)) (v.2,v.1)
  rw [(cut _ (Nat.le_add_left _ _)).2 fun hp => h ((mem _ p).1 hp).2, mem_singleton,
    and_iff_right (Nat.le_add_right _ _)] at hv
  exact Bool.eq_iff_iff.2 ((one v).trans (Prod.swap_inj.symm.trans hv))

end
