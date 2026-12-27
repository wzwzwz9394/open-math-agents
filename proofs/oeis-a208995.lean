import OMAStatements.S_oeis_a208995
import Mathlib

-- Credit: @ceejcake
open OMA.S_oeis_a208995 Finset
abbrev V (n) := {f : Fin 4 → ℤ // isValid n f}
theorem B (n) : 4 * a n = Nat.card (V n) + 2 * (n/2) + 3 := by
  letI := rotAction n
  have : Finite (V n) := (Set.finite_Icc (fun _ => -n : Fin 4 → ℤ) (fun _ => n)).subset fun f h => ⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩
  letI := Fintype.ofFinite (V n)
  classical
  have := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Multiplicative (Fin 4)) (V n)
  rw [a, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp at this
  change ∑ x : Fin 4, #{f : V n | (⟨fun i => f.1 (i + x), _⟩ : V n) = f} = _ at this
  rw [Fin.sum_univ_four] at this
  simp [Subtype.ext_iff, funext_iff, Fin.forall_fin_succ] at this
  have o (x : ℤ) (h : -n ≤ 2 * x ∧ 2 * x ≤ n) : isValid n ![x, -x, x, -x] := by
    simp [isValid, Fin.forall_fin_succ]
    omega
  have p : #{f : V n | f.1 1 = f.1 0 ∧ f.1 2 = f.1 1 ∧ f.1 3 = f.1 2 ∧ f.1 0 = f.1 3} = 1 := card_eq_one.2 ⟨⟨_, o 0 (by simp)⟩, by
    ext f
    have := f.2.2.1
    simp [Subtype.ext_iff, funext_iff, Fin.forall_fin_succ]
    grind⟩
  have q : #{f : V n | f.1 3 = f.1 0 ∧ f.1 0 = f.1 1 ∧ f.1 1 = f.1 2 ∧ f.1 2 = f.1 3} = 1 := by
    rw [← p]
    congr
    grind
  have r : #{f : V n | f.1 2 = f.1 0 ∧ f.1 3 = f.1 1 ∧ f.1 0 = f.1 2 ∧ f.1 1 = f.1 3} = #(Icc (-(n/2:ℤ)) (n/2)) := by
    refine card_bij (fun f _ => f.1 0) (fun f h => ?_) (fun f _ g _ _ => ?_) fun x h => ⟨⟨_, o x ?_⟩, ?_⟩
    · have := f.2.2
      have := f.2.2.2 0
      simp at *
      grind
    · have := f.2.2.1
      have := g.2.2.1
      ext i
      fin_cases i <;> simp at * <;> grind
    · simp at h
      grind
    · simp
  simp at r
  rw [p, q, r] at this
  change 4 * Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (Fin 4)) (V n))) = _
  omega
def φ (m p i j : ℤ) : Fin 4 → ℤ := let X := i - m; let Y := 2*j + (i+p)%2 - m; let a := (X+Y+p)/2; ![a, X-a, p-a, Y-a]
theorem C (n : ℕ) : Nat.card (V n) = ∑ p ∈ Icc (-n:ℤ) n, ∑ i ∈ range (2*(n-p.natAbs)+1), (n - p.natAbs + 1 - (i+p.natAbs)%2) := by
  let H := (Icc (-n:ℤ) n).sigma fun p => (range (2*(n-p.natAbs)+1)).sigma fun i => range (n - p.natAbs + 1 - (i+p.natAbs)%2)
  rw [Nat.subtype_card (H.image fun ⟨p, i, j⟩ => φ (n-p.natAbs) p i j) fun f => ?_, card_image_of_injOn]
  · simp [H, card_sigma]
  · rintro ⟨p, i, j⟩ h ⟨p', i', j'⟩ h' e
    simp [-Nat.cast_natAbs, H, φ, funext_iff, Fin.forall_fin_succ] at *
    obtain ⟨rfl, rfl, rfl⟩ : p = p' ∧ i = i' ∧ j = j' := by omega
    simp
  · simp only [mem_image, H]
    constructor
    · rintro ⟨⟨p, i, j⟩, h, rfl⟩
      simp [-Nat.cast_natAbs, φ, isValid, Fin.forall_fin_succ] at *
      omega
    · intro h
      simp [isValid, Fin.forall_fin_succ] at h
      refine ⟨⟨f 0 + f 2, (f 0 + f 1 + (n-(f 0+f 2).natAbs)).toNat, ((f 0 + f 3 + (n-(f 0+f 2).natAbs))/2).toNat⟩, ?_, ?_⟩
      · simp [-Nat.cast_natAbs]
        omega
      · ext i
        fin_cases i <;> simp [-Nat.cast_natAbs, φ]
        all_goals omega
theorem I (M q k : ℕ) (h : 0 < M) : ∑ i ∈ range (2*k+1), (M - (i+q)%2) + k + q%2 = (2*k+1)*M := by
  induction k with
  | zero => simp; omega
  | succ k ih => rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, sum_range_succ, sum_range_succ]; grind
theorem J (G : ℕ → ℕ) (n : ℕ) : ∑ p ∈ Icc (-n:ℤ) n, G p.natAbs + G 0 = 2 * ∑ p ∈ range (n+1), G p := by
  have := sum_Icc_of_even_eq_range (f := fun p : ℤ => (G p.natAbs : ℤ)) (by intro; simp) n
  zify
  simp at *
  grind
theorem T (n) : 3 * Nat.card (V n) + n%2*3 = 4*n^3+6*n^2+5*n+3 := by
  rw [C]
  have := J (fun p => ∑ i ∈ range (2*(n-p)+1), (n - p + 1 - (i+p)%2)) n
  have a := sum_congr rfl fun p (_ : p ∈ range (n+1)) => I (n - p + 1) p (n - p) (by simp)
  have b : ∑ p ∈ range (n+1), (2*(n-p)+1)*(n-p+1) = ∑ p ∈ range (n+1), (2*p+1)*(p+1) := sum_flip fun p => (2*p+1)*(p+1)
  have c : ∑ p ∈ range (n+1), (n-p) = ∑ p ∈ range (n+1), p := sum_flip fun p => p
  have d : 6 * (∑ p ∈ range (n+1), (2*p+1)*(p+1)) = 6 * ∑ p ∈ range (n+1), p + 4*n^3+12*n^2+14*n+6 ∧ 2 * ∑ p ∈ range (n+1), p%2 = n + n%2 := by
    clear this a b c
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ _ (n+1), sum_range_succ _ (n+1)]; grind
  have e := I (n+1) 0 n (by simp)
  simp [sum_add_distrib] at *
  grind
theorem OMA.solution : type_of% @OMA.S_oeis_a208995.main := by
  constructor <;> intro n _ h <;> have := T n <;> have := B n <;> grind
