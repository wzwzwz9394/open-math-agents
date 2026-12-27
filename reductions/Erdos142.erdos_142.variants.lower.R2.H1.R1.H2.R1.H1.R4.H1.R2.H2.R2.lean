import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R2
import Mathlib

/-!
# A finite system of inequalities for relative patch lifting

Parent statement by @mucoucah, PR #57754. Source for the polynomial patches
and lifting argument: OpenAI, Quasipolynomial Bounds for Arithmetic Progressions
(2026), §2.4, Proposition D.7 and Theorem I.15, openai/math at
3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
We keep the precise discount, complexity and rank conventions of the parent.

H1, proved here as trace_iff, eliminates the ambient bump from an arbitrary
finite signed score test. Triangular rounding gives residuals of absolute
value at most 1/2. At most this lift can contribute to the periodization
because the support has radius 1/4. This works also at ties and rank zero.

For fixed polynomials and rounded lifts the score threshold is equivalent
to feasibility of a finite linear system. The only pair constraints go
from positive to negative coefficients. Boundary caps are needed only on
the positive side. In the reverse direction extend by the maximum of zero
and the downward cones from positive samples. This can improve individual
signed terms while preserving the Lipschitz constant and the support box.

H2 applies this test on the input box and on every output slice, including
those in the absolute premise. The full formalization of this finite lifting
rule remains to be done. Theorem equivalence proves both directions.
-/
open Finset Real MvPolynomial
open scoped BigOperators NNReal
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R2_H2_R2


lemma round_lift {d : ℕ} (p : (Fin d → ℤ) → Fin d → ℝ)
    (tri : ∀ b c i, (∀ j : Fin d, j < i → b j = c j) → p b i = p c i) :
    ∃ b : Fin d → ℤ, ∀ i, |(b i:ℝ) - p b i| ≤ 1/2 := by
  have aux (k : ℕ) (le : k ≤ d) :
      ∃ b : Fin d → ℤ, ∀ i : Fin d, i.val < k → |(b i:ℝ) - p b i| ≤ 1/2 := by
    induction k with
    | zero => exact ⟨0,fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨b,h⟩ := ih (by omega)
      let i : Fin d := ⟨k,le⟩
      let c := Function.update b i (round (p b i))
      have same (j : Fin d) (lt : j < i) : c j = b j :=
        Function.update_of_ne lt.ne _ _
      refine ⟨c,fun j hj => ?_⟩
      have ji : j ≤ i := Nat.le_of_lt_succ hj
      rw [tri c b j (fun v hv => same v (lt_of_lt_of_le hv ji))]
      rcases ji.eq_or_lt with rfl|lt
      · unfold c
        rw [Function.update_self,abs_sub_comm]
        exact abs_sub_round _
      · rw [same j lt]
        exact h j lt
  obtain ⟨b,h⟩ := aux d le_rfl
  exact ⟨b,fun i => h i i.isLt⟩

lemma single_lift {d : ℕ} (p : (Fin d → ℤ) → Fin d → ℝ)
    (tri : ∀ b c i, (∀ j : Fin d, j < i → b j = c j) → p b i = p c i)
    (b : Fin d → ℤ) (rounding : ∀ i, |(b i:ℝ) - p b i| ≤ 1/2)
    (φ : (Fin d → ℝ) → ℝ)
    (supp : ∀ z, φ z ≠ 0 → ∀ i, |z i| ≤ 1/4) :
    (∑' c : Fin d → ℤ, φ fun i => (c i:ℝ) - p c i) = φ (fun i => (b i:ℝ) - p b i) := by
  apply tsum_eq_single b
  intro c ne
  by_contra nz
  have small := supp _ nz
  apply ne
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have l := abs_le.mp (small i)
    rw [tri c b i ih] at l
    have r := abs_le.mp (rounding i)
    have A : (c i:ℝ) < (b i:ℝ)+1 := by linarith
    have B : (b i:ℝ) < (c i:ℝ)+1 := by linarith
    norm_cast at A B
    omega

lemma boundary {d : ℕ} {L : ℝ≥0} {φ : (Fin d → ℝ) → ℝ}
    (supp : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) (lip : LipschitzWith L φ)
    (x : Fin d → ℝ) (i : Fin d) : φ x ≤ (L:ℝ)*max 0 (1/4-|x i|) := by
  by_cases z : φ x = 0
  · rw [z]; positivity
  have box := supp x z i
  rw [max_eq_right (by linarith : (0:ℝ) ≤ 1/4-|x i|)]
  apply le_of_forall_pos_le_add
  intro ε e
  let t := ε / ((L:ℝ)+1)
  have pt : 0 < t := by unfold t; positivity
  have et : ((L:ℝ)+1)*t = ε := mul_div_cancel₀ _ (by positivity)
  let y := Function.update x i (if 0 ≤ x i then 1/4+t else -(1/4+t))
  have zy : φ y = 0 := by
    by_contra h
    have hi := supp y h i
    unfold y at hi
    rw [Function.update_self] at hi
    split at hi <;> have := abs_le.mp hi <;> linarith
  have distxy : dist x y ≤ 1/4-|x i|+t := by
    apply (dist_pi_le_iff (by linarith : (0:ℝ) ≤ 1/4-|x i|+t)).mpr
    intro j
    by_cases eq : j = i
    · subst j
      unfold y
      rw [Function.update_self,Real.dist_eq]
      split
      next h => rw [abs_of_nonneg h] at box ⊢; apply abs_le.mpr; constructor <;> linarith
      next h => rw [abs_of_neg (lt_of_not_ge h)] at box ⊢; apply abs_le.mpr; constructor <;> linarith
    · unfold y
      rw [Function.update_of_ne eq,dist_self]
      linarith
  have bound := lip.dist_le_mul_of_le distxy
  rw [Real.dist_eq,zy,sub_zero] at bound
  linarith [le_abs_self (φ x)]

lemma extend {d : ℕ} {α : Type} (S : Finset α) (z : α → Fin d → ℝ)
    (v c : α → ℝ) (L : ℝ≥0)
    (rangeV : ∀ a ∈ S, 0 ≤ v a ∧ v a ≤ 1)
    (cap : ∀ a ∈ S, 0 < c a → ∀ i, v a ≤ (L:ℝ)*max 0 (1/4-|z a i|))
    (pair : ∀ a ∈ S, 0 < c a → ∀ b ∈ S, c b < 0 → v a - v b ≤ (L:ℝ)*dist (z a) (z b)) :
    ∃ φ : (Fin d → ℝ) → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ ∧
      ∀ a ∈ S, c a * v a ≤ c a * φ (z a) := by
  classical
  have aux (T : Finset α) (sub : T ⊆ S.filter (fun a => 0 < c a)) :
      ∃ φ : (Fin d → ℝ) → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧ LipschitzWith L φ ∧
        (∀ a ∈ S, c a < 0 → φ (z a) ≤ v a) ∧ ∀ a ∈ T, v a ≤ φ (z a) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0,fun _ => by simp,fun _ h => False.elim (h rfl),
        LipschitzWith.of_dist_le_mul ?_,fun a ha _ => (rangeV a ha).1,by simp⟩
      intro x y
      rw [dist_self]
      positivity
    | @insert a T _ ih =>
      obtain ⟨φ,r,s,l,u,b⟩ := ih (fun i hi => sub (mem_insert_of_mem hi))
      obtain ⟨ha,pa⟩ := mem_filter.mp (sub (mem_insert_self a T))
      let g := fun x => v a - (L:ℝ)*dist (z a) x
      have lip : LipschitzWith L g := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq]
        unfold g
        apply abs_le.mpr
        have h := mul_le_mul_of_nonneg_left (dist_triangle (z a) x y) L.coe_nonneg
        have j := mul_le_mul_of_nonneg_left (dist_triangle (z a) y x) L.coe_nonneg
        rw [dist_comm y x] at j
        constructor <;> linarith
      refine ⟨fun x => max (φ x) (g x),?_,?_,by simpa using l.max lip,?_,?_⟩
      · intro x
        exact ⟨(r x).1.trans (le_max_left _ _),max_le (r x).2
          ((sub_le_self _ (by positivity)).trans (rangeV a ha).2)⟩
      · intro x h i
        by_contra! lt
        have f0 : φ x = 0 := by
          by_contra nz
          exact lt.not_ge (s x nz i)
        have bd : max 0 (1/4-|z a i|) ≤ dist (z a) x := by
          apply max_le dist_nonneg
          have q := dist_le_pi_dist (z a) x i
          rw [Real.dist_eq] at q
          have t := abs_sub_abs_le_abs_sub (x i) (z a i)
          rw [abs_sub_comm] at t
          linarith
        have small := (cap a ha pa i).trans (mul_le_mul_of_nonneg_left bd L.coe_nonneg)
        exact h (by change max (φ x) (g x) = 0; rw [f0]; exact max_eq_left (sub_nonpos.mpr small))
      · intro i hi neg
        exact max_le (u i hi neg) (by unfold g; linarith [pair a ha pa i hi neg])
      · intro i hi
        rcases mem_insert.mp hi with rfl|h
        · exact le_max_of_le_right (by simp [g])
        exact le_max_of_le_left (b i h)
  obtain ⟨φ,r,s,l,u,b⟩ := aux _ Subset.rfl
  refine ⟨φ,r,s,l,?_⟩
  intro a h
  rcases lt_trichotomy (c a) 0 with neg|zero|pos
  · exact mul_le_mul_of_nonpos_left (u a h neg) neg.le
  · simp [zero]
  · exact mul_le_mul_of_nonneg_left (b a (mem_filter.mpr ⟨h,pos⟩)) pos.le

def H1 : Prop :=
  ∀ (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (L : ℝ≥0)
    (α : Type) (S : Finset α) (t : α → Fin m → ℝ) (c : α → ℝ) (e : ℝ),
    (∃ φ : (Fin d → ℝ) → ℝ,
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧
      e ≤ 𝔼 a ∈ S, c a * ∑' b : Fin d → ℤ,
        φ fun i => b i - aeval (Sum.elim (t a) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) ↔
    ∃ (b : α → Fin d → ℤ) (v : α → ℝ),
      let z := fun a (i : Fin d) => (b a i:ℝ) - aeval (Sum.elim (t a)
        fun j => (b a (j.castLE i.2.le) : ℝ)) (P i)
      (∀ a ∈ S, ∀ i, |z a i| ≤ 1/2) ∧
      (∀ a ∈ S, 0 ≤ v a ∧ v a ≤ 1) ∧
      (∀ a ∈ S, 0 < c a → ∀ i, v a ≤ (L:ℝ)*max 0 (1/4-|z a i|)) ∧
      (∀ a ∈ S, 0 < c a → ∀ a' ∈ S, c a' < 0 → v a - v a' ≤ (L:ℝ)*dist (z a) (z a')) ∧
      e ≤ 𝔼 a ∈ S, c a * v a

theorem trace_iff : H1 := by
  intro m d P L α S t c e
  let p := fun (a : α) (b : Fin d → ℤ) (i : Fin d) =>
    aeval (Sum.elim (t a) fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  have tri (a : α) (b h : Fin d → ℤ) (i : Fin d) (eq : ∀ j : Fin d, j < i → b j = h j) :
      p a b i = p a h i := by
    have e' : (fun j : Fin i => (b (j.castLE i.2.le) : ℝ)) =
        (fun j : Fin i => (h (j.castLE i.2.le) : ℝ)) := by
      funext j
      rw [eq _ j.isLt]
    unfold p
    rw [e']
  constructor
  · rintro ⟨φ,r,s,l,w⟩
    choose b hb using fun a => round_lift (p a) (tri a)
    let z := fun (a : α) (i : Fin d) => (b a i : ℝ) - p a (b a) i
    refine ⟨b,fun a => φ (z a),fun a _ => hb a,fun a _ => r (z a),
      fun a _ _ => boundary s l (z a),?_,?_⟩
    · intro a _ _ a' _ _
      have h := l.dist_le_mul (z a) (z a')
      rw [Real.dist_eq] at h
      exact (le_abs_self _).trans h
    · apply w.trans
      apply le_of_eq
      apply Finset.expect_congr rfl
      intro a _
      exact congrArg (fun x => c a * x) (single_lift (p a) (tri a) (b a) (hb a) φ s)
  · rintro ⟨b,v,hb,r,cap,pair,w⟩
    let z := fun (a : α) (i : Fin d) => (b a i : ℝ) - p a (b a) i
    obtain ⟨φ,rφ,s,l,ev⟩ := extend S z v c L r cap pair
    refine ⟨φ,rφ,s,l,w.trans ?_⟩
    apply Finset.expect_le_expect
    intro a ha
    exact (ev a ha).trans_eq (congrArg (fun x => c a * x)
      (single_lift (p a) (tri a) (b a) (hb a ha) φ s).symm)

def H2 : Prop :=
  ∀ k:ℕ, 4 ≤ k → ∃ n > 0, ∀ τ:ℝ, 0 < τ → τ ≤ 1 / 2 → ∃ E:ℕ, 2 ≤ E ∧
  let B := fun (m:ℕ) (N:Fin m→ℕ) => Fintype.piFinset fun i => Ico (0:ℤ) (N i)
  let T := fun m d:ℕ => (i:Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let Q := fun (m d:ℕ) (P:T m d) (L:ℝ≥0) (α:Type) (S:Finset α)
      (t:α → Fin m→ℝ) (c:α→ℝ) (e:ℝ) =>
    ∃ (b:α → Fin d→ℤ) (v:α→ℝ),
      let z := fun a (i:Fin d) => (b a i:ℝ)-aeval (Sum.elim (t a)
        fun j => (b a (j.castLE i.2.le):ℝ)) (P i)
      (∀ a∈S, ∀ i, |z a i| ≤ 1/2) ∧
      (∀ a∈S, 0 ≤ v a ∧ v a ≤ 1) ∧
      (∀ a∈S, 0 < c a → ∀ i, v a ≤ (L:ℝ)*max 0 (1/4-|z a i|)) ∧
      (∀ a∈S, 0 < c a → ∀ a'∈S, c a' < 0 → v a-v a' ≤ (L:ℝ)*dist (z a) (z a')) ∧
      e ≤ 𝔼 a∈S, c a*v a
  let G := fun (m d:ℕ) (w:Fin d→ℕ) (P:T m d) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧ Monotone w ∧
    (∀ i, P i∈restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i})
  let F := fun (m:ℕ) (N:Fin m→ℕ) (f:(Fin m→ℤ)→ℝ) => (∀ x∈B m N, f x∈Set.Icc 0 1) ∧
    ∀ u v:Fin m→ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i+j*v i ∧ u i+j*v i < N i)) ∨ f (u+(j:ℤ) • v) = 0
  let S := fun (m:ℕ) (N:Fin m→ℕ) (f:(Fin m→ℤ)→ℝ) (Λ:ℝ) (D:ℕ) (c:ℝ) =>
    ∃ q > 0, ∃ (u l:Fin m→ℕ) (d:ℕ) (w:Fin d→ℕ) (P:T m d) (L:ℝ≥0),
      (∀ i j, j < l i → u i+q*j < N i) ∧ (∀ i, exp (-c)*N i ≤ l i) ∧ G m d w P ∧ d ≤ D ∧
      d+log (1+L) ≤ c ∧
      Q m d P L ((i:Fin m) → Fin (l i)) univ (fun x i => ((x i:ℕ):ℝ))
        (fun x => f (fun i => ((u i+q*(x i:ℕ):ℕ):ℤ))-Λ) (exp (-c))
  ∀ (p a Λ:ℝ) (D:ℕ), 2 ≤ p → exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
  (∀ N:Fin n→ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2^(n+1)*N j) →
    (∀ i, exp p ≤ N i) → ∀ f, F n N f → a ≤ 𝔼 x∈B n N, f x → S n N f Λ D p) →
  ∀ m:ℕ, 0 < m → (m:ℝ) ≤ p → ∀ N:Fin m→ℕ, (∀ i, exp ((p+2)^E) ≤ N i) → ∀ f, F m N f →
  ∀ d w P (L:ℝ≥0), G m d w P → d+log (1+L) ≤ p →
  Q m d P L (Fin m→ℤ) (B m N) (fun x i => (x i:ℝ)) (fun x => f x-a) (exp (-p)) →
  S m N f ((1-τ)^(k-1)*Λ) (D+(k-2)*d) ((p+2)^E)

lemma slice_iff (tr : H1) (k m : ℕ) (N : Fin m → ℕ)
    (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) :
  let T := fun m d : ℕ => (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ
  let V := fun (m d : ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (t : Fin m → ℝ) =>
    ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)
  let G := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ
  let Q := fun (m d : ℕ) (P : T m d) (L : ℝ≥0) (α : Type) (S : Finset α)
      (t : α → Fin m → ℝ) (c : α → ℝ) (e : ℝ) =>
    ∃ (b : α → Fin d → ℤ) (v : α → ℝ),
      let z := fun a (i : Fin d) => (b a i:ℝ) - aeval (Sum.elim (t a)
        fun j => (b a (j.castLE i.2.le) : ℝ)) (P i)
      (∀ a ∈ S, ∀ i, |z a i| ≤ 1/2) ∧
      (∀ a ∈ S, 0 ≤ v a ∧ v a ≤ 1) ∧
      (∀ a ∈ S, 0 < c a → ∀ i, v a ≤ (L:ℝ)*max 0 (1/4-|z a i|)) ∧
      (∀ a ∈ S, 0 < c a → ∀ a' ∈ S, c a' < 0 → v a - v a' ≤ (L:ℝ)*dist (z a) (z a')) ∧
      e ≤ 𝔼 a ∈ S, c a * v a
  let G' := fun (m d : ℕ) (w : Fin d → ℕ) (P : T m d) =>
    (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i})
  let S := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) =>
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ G m d w P φ L ∧ d ≤ D ∧
      d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
        (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * V m d P φ fun i => ((x i : ℕ) : ℝ)
  let S' := fun (m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) =>
    ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : T m d) (L : ℝ≥0),
      (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ G' m d w P ∧ d ≤ D ∧
      d + log (1 + L) ≤ c ∧
      Q m d P L ((i : Fin m) → Fin (l i)) univ (fun x i => ((x i : ℕ) : ℝ))
        (fun x => f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) (exp (-c))
  S m N f Λ D c ↔ S' m N f Λ D c := by
  intro T V G Q G' S S'
  constructor
  · rintro ⟨q,hq,u,l,d,w,P,φ,L,inside,large,patch,rank,cost,score⟩
    obtain ⟨wt,mono,poly,r,s,lip⟩ := patch
    refine ⟨q,hq,u,l,d,w,P,L,inside,large,⟨wt,mono,poly⟩,rank,cost,?_⟩
    exact (tr m d P L ((i : Fin m) → Fin (l i)) univ (fun x i => ((x i : ℕ) : ℝ))
      (fun x => f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) (exp (-c))).mp
        ⟨φ,r,s,lip,score⟩
  · rintro ⟨q,hq,u,l,d,w,P,L,inside,large,⟨wt,mono,poly⟩,rank,cost,score⟩
    obtain ⟨φ,r,s,lip,h⟩ := (tr m d P L ((i : Fin m) → Fin (l i)) univ
      (fun x i => ((x i : ℕ) : ℝ))
      (fun x => f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) (exp (-c))).mpr score
    exact ⟨q,hq,u,l,d,w,P,φ,L,inside,large,⟨wt,mono,poly,r,s,lip⟩,rank,cost,h⟩

theorem transfer (tr : H1) : H2 ↔ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R2.H2 := by
  constructor
  · intro lift k hk
    obtain ⟨n,hn,stage⟩ := lift k hk
    refine ⟨n,hn,?_⟩
    intro τ ht hτ
    obtain ⟨E,hE,rule⟩ := stage τ ht hτ
    refine ⟨E,hE,?_⟩
    intro B T V G F S p a Λ D hp lo hi cap absRule m hm mp N hN f hf d w P φ L patch cost score
    obtain ⟨wt,mono,poly,r,s,lip⟩ := patch
    have obs := (tr m d P L (Fin m → ℤ) (B m N) (fun x i => (x i : ℝ))
      (fun x => f x - a) (exp (-p))).mp ⟨φ,r,s,lip,score⟩
    apply (slice_iff tr k m N f _ _ _).mpr
    refine rule p a Λ D hp lo hi cap ?_ m hm mp N hN f hf d w P L
      ⟨wt,mono,poly⟩ cost obs
    intro M prime inj side big g hg avg
    exact (slice_iff tr k n M g Λ D p).mp (absRule M prime inj side big g hg avg)
  · intro lift k hk
    obtain ⟨n,hn,stage⟩ := lift k hk
    refine ⟨n,hn,?_⟩
    intro τ ht hτ
    obtain ⟨E,hE,rule⟩ := stage τ ht hτ
    refine ⟨E,hE,?_⟩
    intro B T Q G F S p a Λ D hp lo hi cap absRule m hm mp N hN f hf d w P L patch cost score
    obtain ⟨wt,mono,poly⟩ := patch
    obtain ⟨φ,r,s,lip,avg⟩ := (tr m d P L (Fin m → ℤ) (B m N) (fun x i => (x i : ℝ))
      (fun x => f x - a) (exp (-p))).mpr score
    apply (slice_iff tr k m N f _ _ _).mp
    refine rule p a Λ D hp lo hi cap ?_ m hm mp N hN f hf d w P φ L
      ⟨wt,mono,poly,r,s,lip⟩ cost avg
    intro M prime inj side big g hg mean
    exact (slice_iff tr k n M g Λ D p).mpr (absRule M prime inj side big g hg mean)

theorem equivalence : H2 ↔ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R2.H2 := transfer trace_iff

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R2.H2 := fun tr => (transfer tr).mp


end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R2_H2_R2
