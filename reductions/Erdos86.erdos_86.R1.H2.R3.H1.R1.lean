import OMAReductions.R_Erdos86_erdos_86_R1_H2_R3
import Mathlib

/-!
# Sampling cube directions with replacement

The local variables record the edges in a rooted cube obtained by drawing
directions independently. Repeated directions are allowed. This makes
reflection positivity exact, even when the two flags have a common face.
A square in directions i,j forces the two draws to agree. At the origin
the cost is bounded by the edge marginal divided by the ambient dimension.

H1 is the reflection inequality for product samples, proved below.
H2 is the remaining finite moment bound. It uses at most eight sampled
directions, with translation and permutation invariance, the square budget
and positive semidefinite tests for flags. The functional need not be
normalized. No numerical certificate for H2 is asserted here.
-/

namespace OMA.R_Erdos86_erdos_86_R1_H2_R3_H1_R1

open SimpleGraph Finset
open scoped Classical

/-- The two copies of the observable share only fixed coordinates. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 0 < n → ∀ (s : Set (Fin k)) (σ : Equiv.Perm (Fin k)),
    Function.Involutive σ → (∀ i ∈ s, σ i ∈ s → σ i = i) →
    ∀ g : (Fin k → Fin n) → ℝ, (∀ a b, Set.EqOn a b s → g a = g b) →
      0 ≤ ∑ a, g a * g (a ∘ σ)

/-- Finite local optimization. A test on s sees the face with all
coordinates outside s fixed at zero, including only its own edges. -/
def H2 : Prop :=
  ∃ k : ℕ, 4 ≤ k ∧ k ≤ 8 ∧
  let F := (Fin k → ZMod 2) → Fin k → Prop
  let u (i : Fin k) : Fin k → ZMod 2 := Pi.single i (1 : ZMod 2)
  let edge (i : Fin k) := fun f : F => if f 0 i then (1 : ℝ) else 0
  let perm (σ : Equiv.Perm (Fin k)) (f : F) : F := fun x i => f (x ∘ σ.symm) (σ i)
  ∀ L : (F → ℝ) →ₗ[ℝ] ℝ, 0 < L 1 →
    (∀ g : F → ℝ, (∀ f : F, (∀ x i, f x i ↔ f (x + u i) i) → 0 ≤ g f) → 0 ≤ L g) →
    (∀ (g : F → ℝ) (y : Fin k → ZMod 2), L (fun f => g (fun x i => f (x+y) i)) = L g) →
    (∀ (g : F → ℝ) (σ : Equiv.Perm (Fin k)), L (g ∘ perm σ) = L g) →
    (∀ i j : Fin k, i ≠ j → 2000000 * L (fun f =>
      if f 0 i ∧ f 0 j ∧ f (u i) j ∧ f (u j) i then 1 else 0) ≤ L (edge j)) →
    (∀ (s : Set (Fin k)) (σ : Equiv.Perm (Fin k)), Function.Involutive σ →
      (∀ i ∈ s, σ i ∈ s → σ i = i) →
      ∀ g : F → ℝ, (∀ f h : F, (∀ x, (∀ j ∉ s, x j = 0) → ∀ i ∈ s, f x i ↔ h x i) →
        g f = g h) → 0 ≤ L (fun f => g f * g (perm σ f))) →
    ∀ i, L (edge i) < 592594 / 1000000 * L 1

theorem reflection : H1 := by
  intro k n hn s σ _ hs g hg
  let A := Fin k → Fin n
  let mix (a b : A) : A := fun i => if i ∈ s ∧ σ i ≠ i then b i else a i
  let swap (p : A × A) := (mix p.1 p.2, mix p.2 p.1)
  have inv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> simp only [swap, mix] <;> split <;> rfl
  let h (a : A) := ∑ b, g (mix a b)
  have avg (q : A → ℝ) (hq : ∀ a b, q (mix a b) = q a) :
      Fintype.card A * (∑ a, g a * q a) = ∑ a, h a * q a := by
    have e := Equiv.sum_comp (inv.toPerm swap) (fun p : A × A => g p.1 * q p.1)
    simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type, swap, hq,
      sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul] at e
    exact e.symm
  have fix (a b : A) (he : ∀ i, σ i = i → a i = b i) : h a = h b := by
    apply sum_congr rfl
    intro c _
    apply hg
    intro i hi
    by_cases e : σ i = i
    · simp [mix, e, he i e]
    · simp [mix, hi, e]
  have e₁ := avg (fun a => g (a ∘ σ)) (by
    intro a b
    apply hg
    intro i hi
    have e : ¬ (σ i ∈ s ∧ σ (σ i) ≠ σ i) := fun t =>
      t.2 (congrArg σ (hs i hi t.1))
    simp only [Function.comp_apply, mix, if_neg e])
  have e₂ := avg h (by
    intro a b
    apply fix
    intro i hi
    simp [mix, hi])
  have e₃ : (∑ a, h a * g (a ∘ σ)) = ∑ a, g a * h a := by
    apply Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n)))
    intro a
    change h a * g (a ∘ σ) = g (a ∘ σ) * h (a ∘ σ)
    rw [mul_comm, fix a (a ∘ σ) (fun i hi => by simp [hi])]
  have hp : 0 < (Fintype.card A : ℝ) := by simp [A]; positivity
  apply nonneg_of_mul_nonneg_right _ hp
  rw [e₁, e₃]
  apply nonneg_of_mul_nonneg_right _ hp
  rw [e₂]
  exact sum_nonneg fun a _ => mul_self_nonneg _

/-- Averaging over one coordinate in a product sample. -/
lemma marginal {k n : ℕ} (i : Fin k) (f : (Fin k → Fin n) → ℝ) :
    (n : ℝ) * ∑ a, f a = ∑ a, ∑ t, f (Function.update a i t) := by
  let e := Equiv.piSplitAt i (fun _ => Fin n)
  rw [← Equiv.sum_comp e.symm f,
    ← Equiv.sum_comp e.symm (fun a => ∑ t, f (Function.update a i t)),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have upd (b : Fin n) (c : {j : Fin k // j ≠ i} → Fin n) (t : Fin n) :
      Function.update (e.symm (b,c)) i t = e.symm (t,c) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, Equiv.piSplitAt_symm_apply, h]
  simp only [upd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]

lemma shifts (k n : ℕ) :
    ∃ V : (Fin k → Fin n) → (Fin n → Bool) → (Fin k → ZMod 2) → (Fin n → Bool),
    (∀ a v, V a v 0 = v) ∧
    (∀ a v i, V a v (Pi.single i 1) = Function.update v (a i) (!v (a i))) ∧
    (∀ a v x y, V a (V a v y) x = V a v (x + y)) ∧
    (∀ a x, Function.Involutive (fun v => V a v x)) ∧
    (∀ a v x (σ : Equiv.Perm (Fin k)), V (a ∘ σ) v x = V a v (x ∘ σ.symm)) ∧
    (∀ a b v x (s : Set (Fin k)), Set.EqOn a b s →
      (∀ j ∉ s, x j = 0) → V a v x = V b v x) := by
  let D (a : Fin k → Fin n) (x : Fin k → ZMod 2) (j : Fin n) :=
    ∑ i, if a i = j then x i else 0
  let V (a : Fin k → Fin n) (v : Fin n → Bool) (x : Fin k → ZMod 2) :=
    fun j => v j ^^ decide (D a x j ≠ 0)
  have add (a v x y) : V a (V a v y) x = V a v (x + y) := by
    funext j
    have d : D a (x+y) j = D a x j + D a y j := by
      simp only [D, ← sum_add_distrib, Pi.add_apply]
      apply sum_congr rfl
      intro i _
      split <;> simp
    simp only [V, d]
    exact (show ∀ (b : Bool) (t u : ZMod 2),
      (b ^^ decide (u ≠ 0) ^^ decide (t ≠ 0)) = (b ^^ decide (t+u ≠ 0)) by decide) _ _ _
  refine ⟨V, ?_, ?_, add, ?_, ?_, ?_⟩
  · intro a v
    funext j
    simp [V, D]
  · intro a v i
    funext j
    have d : D a (Pi.single i 1) j = if a i = j then 1 else 0 := by
      unfold D
      rw [sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    by_cases h : j = a i
    · subst j
      simp [V, d]
    · simp [V, d, Ne.symm h, h]
  · intro a x v
    funext j
    simp [V]
  · intro a v x σ
    funext j
    have d : D (a ∘ σ) x j = D a (x ∘ σ.symm) j := by
      apply Fintype.sum_equiv σ
      intro i
      simp
    simp only [V, d]
  · intro a b v x s he hx
    funext j
    have d : D a x j = D b x j := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · rw [he hi]
      · simp [hx i hi]
    simp only [V, d]

lemma square {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hf : ¬ cycleGraph 4 ⊑ G)
    (v : Fin n → Bool) (i j : Fin n)
    (hi : G.Adj v (Function.update v i (!v i)))
    (hj : G.Adj v (Function.update v j (!v j)))
    (w : Fin n → Bool) (h : G.Adj (Function.update v i (!v i)) w)
    (h' : G.Adj (Function.update v j (!v j)) w)
    (hw : w = Function.update (Function.update v i (!v i)) j
      (!(Function.update v i (!v i) j))) : i = j := by
  by_contra hij
  let a := Function.update v i (!v i)
  let b := Function.update v j (!v j)
  have hab : a ≠ b := by
    intro e
    simpa [a, b, hij] using congrFun e i
  have hv : v ≠ w := by
    intro e
    have he := congrFun e i
    rw [hw] at he
    simp [hij] at he
  apply hf
  let f : Fin 4 → (Fin n → Bool) := ![v,a,w,b]
  have distinct : Function.Injective f := by
    have h₁ : v ≠ a := hi.ne
    have h₂ : v ≠ b := hj.ne
    have h₃ : a ≠ w := h.ne
    have h₄ : b ≠ w := h'.ne
    intro x y he
    fin_cases x <;> fin_cases y <;>
      simp [f,h₁,h₂,h₃,h₄,h₁.symm,h₂.symm,h₃.symm,h₄.symm,hv,hv.symm,hab,hab.symm] at he ⊢
  refine ⟨⟨⟨f, ?_⟩, distinct⟩⟩
  intro x y he
  fin_cases x <;> fin_cases y <;> first
    | exact hi | exact hj | exact h | exact h'
    | exact hi.symm | exact hj.symm | exact h.symm | exact h'.symm
    | exfalso; revert he; decide

lemma count_dirs {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (hG : G ≤ hypercube n) :
    (∑ v, ∑ i, if G.Adj v (Function.update v i (!v i)) then (1 : ℝ) else 0) =
      2 * (G.edgeSet.ncard : ℝ) := by
  have deg : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
    rw [sum_degrees_eq_twice_card_edges, edgeFinset_card, Set.ncard_eq_toFinset_card']
    simp
  have realdeg : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast deg
  rw [← realdeg]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_neighborFinset_eq_degree]
  congr 1
  apply card_bij (fun i _ => Function.update v i (!v i))
  · intro i hi
    exact (mem_neighborFinset ..).mpr (mem_filter.mp hi).2
  · intro i _ j _ he
    by_contra h
    have := congrFun he i
    simp [h] at this
  · intro w hw
    obtain ⟨i, hi⟩ := card_eq_one.mp (hypercube_adj.mp (hG ((mem_neighborFinset ..).mp hw)))
    have he : Function.update v i (!v i) = w := by
      funext j
      have hj : v j ≠ w j ↔ j = i := by
        simpa using congrArg (fun s : Finset (Fin n) => j ∈ s) hi
      by_cases h : j = i
      · subst j
        have hne := hj.mpr rfl
        rw [Function.update_self]
        cases hv : v i <;> cases hw' : w i <;> simp_all
      · rw [Function.update_of_ne h]
        exact not_ne_iff.mp (mt hj.mp h)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, he.symm ▸ (mem_neighborFinset ..).mp hw⟩, he⟩

lemma collision {k n : ℕ} (hn : 2000000 ≤ n) (i j : Fin k) (hij : i ≠ j)
    (p : (Fin k → Fin n) → Prop) (q : Fin n → Prop) [DecidablePred p]
    (h : ∀ a, p a → a i = a j ∧ q (a j)) :
    2000000 * (∑ a, if p a then (1 : ℝ) else 0) ≤
      ∑ a : Fin k → Fin n, if q (a j) then (1 : ℝ) else 0 := by
  refine le_trans (mul_le_mul_of_nonneg_right (show (2000000 : ℝ) ≤ n by exact_mod_cast hn)
    (sum_nonneg fun _ _ => by split <;> norm_num)) ?_
  rw [marginal i]
  apply sum_le_sum
  intro a _
  calc
    _ ≤ ∑ t, if t = a j then (if q (a j) then (1 : ℝ) else 0) else 0 := by
      apply sum_le_sum
      intro t _
      split_ifs with hp ht hq <;> try norm_num
      all_goals
        have hh := h _ hp
        simp [Ne.symm hij] at hh
        tauto
    _ = _ := by simp

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1_H2_R3.H1 := by
  intro reflTest localBound n hn G hG hf
  obtain ⟨k, hk, _, cert⟩ := localBound
  obtain ⟨V, zero, step, add, inv, perm, face⟩ := shifts k n
  let A := Fin k → Fin n
  let B := Fin n → Bool
  let X := Fin k → ZMod 2
  let F := X → Fin k → Prop
  let u (i : Fin k) : Fin k → ZMod 2 := Pi.single i (1 : ZMod 2)
  let P (v : B) (a : A) : F := fun x i => G.Adj (V a v x) (V a v (x + u i))
  let L : (F → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑ v, ∑ a, g (P v a)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  have evalL (g : F → ℝ) : L g = ∑ v, ∑ a, g (P v a) := rfl
  have hn0 : 0 < n := by omega
  have ha : 0 < (Fintype.card A : ℝ) := by simp [A]; positivity
  have one : L 1 = 2^n * (Fintype.card A : ℝ) := by
    rw [evalL]
    simp [B]
  have origin (v a i) : P v a 0 i ↔ G.Adj v (Function.update v (a i) (!v (a i))) := by
    simp only [P, zero, zero_add, u, step]
  have relabel (v a) (σ : Equiv.Perm (Fin k)) :
      (fun x i => P v a (x ∘ σ.symm) (σ i)) = P v (a ∘ σ) := by
    funext x i
    have e : (x + u i) ∘ σ.symm = (x ∘ σ.symm) + u (σ i) := by
      funext j
      simp [u, Pi.single_apply, Equiv.symm_apply_eq]
    simp only [P, perm, e]
  let i₀ : Fin k := ⟨0, by omega⟩
  have bound : L (fun f => if f 0 i₀ then 1 else 0) < 592594 / 1000000 * L 1 := by
    refine cert L (by rw [one]; positivity) ?_ ?_ ?_ ?_ ?_ i₀
    · intro g hg
      rw [evalL]
      refine sum_nonneg fun v _ => sum_nonneg fun a _ => hg _ ?_
      intro x i
      have twice : x + u i + u i = x := by
        rw [add_assoc]
        have e : u i + u i = 0 := by
          funext j
          exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
        rw [e, add_zero]
      change P v a x i ↔ P v a (x + u i) i
      simp only [P, twice]
      exact G.adj_comm _ _
    · intro g y
      rw [evalL, evalL, sum_comm, sum_comm (f := fun v a => g (P v a))]
      refine sum_congr rfl fun a _ => ?_
      apply Fintype.sum_equiv ((inv a y).toPerm _)
      intro v
      apply congrArg g
      funext x i
      simp only [Function.Involutive.coe_toPerm, P, add, add_right_comm x y (u i)]
    · intro g σ
      rw [evalL, evalL]
      refine sum_congr rfl fun v _ => ?_
      apply Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n)))
      intro a
      exact congrArg g (relabel v a σ)
    · intro i j hij
      rw [evalL, evalL, mul_sum]
      refine sum_le_sum fun v _ => ?_
      simp_rw [origin]
      refine collision hn i j hij (fun a => G.Adj v (Function.update v (a i) (!v (a i))) ∧
        G.Adj v (Function.update v (a j) (!v (a j))) ∧ P v a (u i) j ∧ P v a (u j) i)
        (fun t => G.Adj v (Function.update v t (!v t))) ?_
      rintro a ⟨hi, hj, h, h'⟩
      change G.Adj (V a v (u i)) (V a v (u i + u j)) at h
      change G.Adj (V a v (u j)) (V a v (u j + u i)) at h'
      rw [add_comm (u j) (u i)] at h'
      rw [show V a v (u i) = _ from step a v i] at h
      rw [show V a v (u j) = _ from step a v j] at h'
      refine ⟨square G hf v _ _ hi hj _ h h' ?_, hj⟩
      rw [add_comm (u i) (u j), ← add]
      simp only [u, step]
    · intro s σ hσ hs g hg
      rw [evalL]
      refine sum_nonneg fun v _ => ?_
      simp_rw [relabel]
      apply reflTest k n hn0 s σ hσ hs (fun a => g (P v a))
      intro a b he
      apply hg
      intro x hx i hi
      have hx' : ∀ j ∉ s, (x + u i) j = 0 := by
        intro j hj
        have e : j ≠ i := fun e => hj (e.symm ▸ hi)
        simp [hx j hj, u, e]
      simp only [P, face a b v x s he hx, face a b v _ s he hx']
  have mass : (n : ℝ) * L (fun f => if f 0 i₀ then 1 else 0) =
      (Fintype.card A : ℝ) * (2 * G.edgeSet.ncard) := by
    rw [evalL, ← count_dirs G hG, mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [marginal i₀]
    simp only [origin, Function.update_self, sum_const, card_univ, nsmul_eq_mul, A]
  have h := mul_lt_mul_of_pos_left bound (show 0 < (n : ℝ) by positivity)
  rw [mass, one, show (2 : ℝ)^n = 2^(n-1) * 2 by
    rw [← pow_succ, Nat.sub_add_cancel hn0]] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (Fintype.card A : ℝ) * 2 by positivity)
  linarith only [h]

end OMA.R_Erdos86_erdos_86_R1_H2_R3_H1_R1
