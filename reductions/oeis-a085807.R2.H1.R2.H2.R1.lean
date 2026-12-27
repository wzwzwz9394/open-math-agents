import OMAReductions.R_oeis_a085807_R2_H1_R2

/-!
-- Credit: @qtyan0721, assisted by OpenAI Codex (GPT-6).
The owner chose A085807. Codex developed and formalized this argument.
Use the same normalization as CentredBand. Three distinct marked rows
average to twice a one-column moment. Summing unordered triples in that
column gives one third of the sum of cubes. The exact identity for the
cubic term needs no positivity, symmetry or Toeplitz assumption.
-/
namespace OMA.R_oeis_a085807_R2_H1_R2_H2_R1
open Finset OMA.S_oeis_a085807

variable {n : ℕ}

set_option maxHeartbeats 850000 in
lemma average (u v w : Fin n → ℝ) (hu : ∑ j, u j = 0) (hv : ∑ j, v j = 0)
    (hw : ∑ j, w j = 0) (i j k : Fin n) (ji : j < i) (kj : k < j) :
    (n:ℝ) * (n-1:ℝ) * (n-2:ℝ) *
      (∑ p : Equiv.Perm (Fin n), u (p i) * v (p j) * w (p k)) =
    2*(n.factorial:ℝ) * ∑ a, u a * v a * w a := by
  have h (l : Fin n) (hl : l ∈ (univ.erase i).erase j) :
      (∑ p : Equiv.Perm (Fin n), u (p i) * v (p j) * w (p k)) =
      ∑ p : Equiv.Perm (Fin n), u (p i) * v (p j) * w (p l) := by
    have hi : Equiv.swap k l i = i :=
      Equiv.swap_apply_of_ne_of_ne (lt_trans kj ji).ne' (mem_erase.mp (mem_erase.mp hl).2).1.symm
    have hj : Equiv.swap k l j = j :=
      Equiv.swap_apply_of_ne_of_ne kj.ne' (mem_erase.mp hl).1.symm
    simpa [Equiv.Perm.mul_apply, hi, hj] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap k l))
        (fun p : Equiv.Perm (Fin n) => u (p i) * v (p j) * w (p k))).symm
  have mem : j ∈ univ.erase i := mem_erase.mpr ⟨ji.ne,mem_univ _⟩
  have size : (#((univ.erase i).erase j) : ℝ) = n-2 := by
    rw [card_erase_of_mem mem,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    ring
  have avg : (n-2:ℝ) * (∑ p : Equiv.Perm (Fin n), u (p i) * v (p j) * w (p k)) =
      -(∑ p : Equiv.Perm (Fin n), u (p i) * w (p i) * v (p j)) -
        ∑ p : Equiv.Perm (Fin n), v (p j) * w (p j) * u (p i) := by
    rw [←size,←nsmul_eq_mul,←sum_const,sum_congr rfl h,sum_comm,←sum_neg_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [←mul_sum,sum_erase_eq_sub mem,sum_erase_eq_sub (mem_univ _),Equiv.sum_comp,hw]
    ring
  have a := CentredBand.twoMarks (fun l => u l * w l) v hv i j ji.ne
  have b := CentredBand.twoMarks (fun l => v l * w l) u hu j i ji.ne'
  simp only [show ∀ l, u l * w l * v l = u l * v l * w l from fun _ => by ring] at a
  simp only [show ∀ l, v l * w l * u l = u l * v l * w l from fun _ => by ring] at b
  rw [mul_assoc ((n:ℝ)*(n-1)),avg]
  linarith only [a,b]

lemma running (u : Fin n → ℝ) (s : Finset (Fin n)) :
    (∑ i ∈ s, (((∑ j ∈ s with j < i, u j)+u i)^3 - (∑ j ∈ s with j < i, u j)^3))
      = (∑ i ∈ s, u i)^3 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have out : a ∉ s := fun m => (ha a m).false
    have top : {j ∈ insert a s | j < a} = s := by
      ext j
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne,fun h => ⟨Or.inr h,ha j h⟩⟩
    rw [sum_insert out,sum_insert out,top]
    have tail : (∑ i ∈ s, (((∑ j ∈ insert a s with j < i, u j)+u i)^3 -
        (∑ j ∈ insert a s with j < i, u j)^3)) = (∑ i ∈ s, u i)^3 := by
      refine Eq.trans ?_ ih
      refine sum_congr rfl fun i hi => ?_
      have e : {j ∈ insert a s | j < i} = {j ∈ s | j < i} := by
        ext j
        simp only [mem_filter,mem_insert]
        exact ⟨fun h => ⟨h.1.resolve_left (lt_trans h.2 (ha i hi)).ne,h.2⟩,
          fun h => ⟨Or.inr h.1,h.2⟩⟩
      rw [e]
    rw [tail]
    ring

lemma newton (u : Fin n → ℝ) (hu : ∑ i,u i = 0) :
    3 * (∑ i, ∑ j with j < i, ∑ k with k < j, u i * u j * u k) = ∑ i, u i ^ 3 := by
  have p := running u univ
  rw [hu,zero_pow (by decide : 3 ≠ 0)] at p
  have e : (∑ i, ∑ j with j < i, ∑ k with k < j, u i * u j * u k) =
      ∑ j, (∑ i with j < i, u i) * u j * (∑ k with k < j, u k) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp only [mul_sum,mul_ite,mul_zero]
    · simp
  rw [e]
  have z (j : Fin n) : (∑ i with j < i, u i) = -((∑ i with i < j, u i)+u j) := by
    have h : (∑ i with j < i, u i) + (∑ i with i < j, u i) =
        ∑ i ∈ univ.erase j, u i := by
      rw [sum_filter,sum_filter,←sum_add_distrib,sum_erase_eq_sub (mem_univ _)]
      have single : (∑ i : Fin n, if i=j then u i else 0) = u j := by simp
      rw [←single,←sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij,hij.ne,hij.not_gt]
      · subst i; simp
      · simp [hij,hij.ne',hij.not_gt]
    rw [sum_erase_eq_sub (mem_univ _),hu] at h
    linarith only [h]
  rw [mul_sum,←sub_zero (∑ i,u i^3),←p,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [z i]
  ring

set_option maxHeartbeats 1450000 in
theorem cubic (X : Fin n → Fin n → ℝ)
    (hr : ∀ i, ∑ j, X i j = 0) (hc : ∀ j, ∑ i, X i j = 0) :
    3 * ((n:ℝ) * (n-1:ℝ) * (n-2:ℝ)) *
      (∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        X i (p i) * X j (p j) * X k (p k)) =
    2 * (n.factorial:ℝ) * ∑ i, ∑ a, X i a ^ 3 := by
  let L := (n:ℝ) * (n-1:ℝ) * (n-2:ℝ)
  have e :
      L * (∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        X i (p i) * X j (p j) * X k (p k)) =
      2 * (n.factorial:ℝ) * ∑ i, ∑ j with j < i, ∑ k with k < j,
        ∑ a, X i a * X j a * X k a := by
    rw [sum_comm,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm,mul_sum,mul_sum]
    exact sum_congr rfl fun k hk => average (X i) (X j) (X k) (hr i) (hr j) (hr k)
      i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
  have d : (∑ i, ∑ j with j < i, ∑ k with k < j, ∑ a, X i a * X j a * X k a) =
      ∑ a, ∑ i, ∑ j with j < i, ∑ k with k < j, X i a * X j a * X k a := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [mul_assoc,e,d,mul_left_comm 3]
  congr 1
  rw [mul_sum,sum_comm (s:=univ) (t:=univ) (f:=fun i a => X i a ^ 3)]
  exact sum_congr rfl fun a _ => newton (fun i => X i a) (hc a)

/-- Cubic comparison using only scalar powers of the entries. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2 ≤ 2 →
    ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let Y := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ) - 1
    let C := fun Z : Fin n → Fin n → ℝ =>
      2*(n.factorial:ℝ) * (∑ i, ∑ j, Z i j ^ 3) / (3 * ((n:ℝ)*(n-1:ℝ)*(n-2:ℝ)))
    let q := (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) →
    (∏ i, y i)^2 * C X ≤ (∏ i, x i)^2 * (C Y + n.factorial * (1/5*(q/(2+2*q))))

/-- Comparison from degree four on. Each subtracted product has zero constant term after subtraction. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2 ≤ 2 →
    ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    let X := fun i j => x i * x j * (toeplitzMatrix n id i j : ℝ) - 1
    let Y := fun i j => y i * y j * (toeplitzMatrix n f i j : ℝ) - 1
    let W := fun Z : Fin n → Fin n → ℝ =>
      ∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        Z i (p i) * Z j (p j) * Z k (p k) * ((∏ l with l < k, (1 + Z l (p l))) - 1)
    let q := (∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2) / (n : ℝ)^2
    (∀ i, ∑ j, X i j = 0) → (∀ j, ∑ i, X i j = 0) →
    (∀ i, ∑ j, Y i j = 0) → (∀ j, ∑ i, Y i j = 0) →
    (∏ i, y i)^2 * W X ≤ (∏ i, x i)^2 * (W Y + n.factorial * (4/5*(q/(2+2*q))))


set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H1_R2.H2 := by
  intro c w n f hn hz hf hq x y hx hy X Y T q xr xc yr yc
  let C := fun Z : Fin n → Fin n → ℝ =>
      2*(n.factorial:ℝ) * (∑ i, ∑ j, Z i j ^ 3) / (3 * ((n:ℝ)*(n-1:ℝ)*(n-2:ℝ)))
  let W := fun Z : Fin n → Fin n → ℝ =>
      ∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        Z i (p i) * Z j (p j) * Z k (p k) * ((∏ l with l < k, (1 + Z l (p l))) - 1)

  have cc : (∏ i, y i)^2 * C X ≤ (∏ i, x i)^2 * (C Y + n.factorial * (1/5*(q/(2+2*q)))) :=
    c n f hn hz hf hq x y hx hy xr xc yr yc
  have ww : (∏ i, y i)^2 * W X ≤ (∏ i, x i)^2 * (W Y + n.factorial * (4/5*(q/(2+2*q)))) :=
    w n f hn hz hf hq x y hx hy xr xc yr yc
  have nn : 6 < (n:ℝ) := by exact_mod_cast hn
  have decomp (Z : Fin n → Fin n → ℝ) (r : ∀ i, ∑ j, Z i j = 0) (b : ∀ j, ∑ i, Z i j = 0) :
      T Z = C Z + W Z := by
    have h : C Z = (∑ p : Equiv.Perm (Fin n), ∑ i, ∑ j with j < i, ∑ k with k < j,
        Z i (p i) * Z j (p j) * Z k (p k)) := by
      have pp : 0 < 3 * ((n:ℝ)*(n-1:ℝ)*(n-2:ℝ)) :=
        mul_pos (by norm_num) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      dsimp only [C]
      apply (div_eq_iff pp.ne').mpr
      rw [mul_comm _ (3 * ((n:ℝ)*(n-1:ℝ)*(n-2:ℝ)))]
      exact (cubic Z r b).symm
    rw [h]
    dsimp only [T,W]
    simp only [mul_sub,mul_one,sum_sub_distrib]
    ring
  rw [decomp X xr xc,decomp Y yr yc]
  linarith only [cc,ww]

end OMA.R_oeis_a085807_R2_H1_R2_H2_R1
