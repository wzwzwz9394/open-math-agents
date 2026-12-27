-- Credit: @longvvy
import OMAReductions.R_mo_344168_R1_H2_R1

/-!
# Elementary dilation

Use the Steinberg relations to control conjugation by one elementary factor.
Induction on the local factorization then gives an elementary lift of the
difference after dilation. A second dilation removes the localization kernel.
The base point is an indeterminate throughout these two steps.
-/

open OMA.S_mo_344168
open Matrix.GeneralLinearGroup renaming map → glMap
open Polynomial

namespace SuslinDilation

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {a b i j k : Fin n}

private def tr (h : i ≠ j) (u : R) : InvertibleMatrices R n :=
  ⟨Matrix.transvection i j u, Matrix.transvection i j (-u),
    by rw [Matrix.transvection_mul_transvection_same i j h, add_neg_cancel,
      Matrix.transvection_zero],
    by rw [Matrix.transvection_mul_transvection_same i j h, neg_add_cancel,
      Matrix.transvection_zero]⟩

private lemma tr_inv (h : i ≠ j) (u : R) : (tr h u)⁻¹ = tr h (-u) :=
  Units.ext rfl

private lemma tr_sub (h : i ≠ j) (u v : R) :
    tr h u * (tr h v)⁻¹ = tr h (u - v) := by
  apply Units.ext
  exact (Matrix.transvection_mul_transvection_same i j h u (-v)).trans
    (congrArg (Matrix.transvection i j) (sub_eq_add_neg u v).symm)

private lemma tr_map (f : R →+* S) (h : i ≠ j) (u : R) :
    glMap f (tr h u) = tr h (f u) := by
  apply Units.ext
  change f.mapMatrix (1 + Matrix.single i j u) = 1 + Matrix.single i j (f u)
  rw [map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_single]

private lemma tr_mem (h : i ≠ j) (u : R) : tr h u ∈ elementary R n :=
  Subgroup.subset_closure ⟨i, j, h, u, rfl⟩

private lemma elem_induction {P : InvertibleMatrices R n → Prop} (one : P 1)
    (step : ∀ {i j : Fin n} (h : i ≠ j) (u : R) (g), P g → P (tr h u * g))
    {g : InvertibleMatrices R n} (hg : g ∈ elementary R n) : P g := by
  unfold elementary at hg
  refine Subgroup.closure_induction_left (p := fun x _ => P x) one ?_ ?_ hg
  · rintro x ⟨i, j, hij, u, hx⟩ y _ hy
    rw [show x = tr hij u from Units.ext hx]
    exact step hij u y hy
  · rintro x ⟨i, j, hij, u, hx⟩ y _ hy
    rw [show x = tr hij u from Units.ext hx, tr_inv]
    exact step hij (-u) y hy

private lemma map_elem (f : R →+* S) {g : InvertibleMatrices R n}
    (hg : g ∈ elementary R n) : glMap f g ∈ elementary S n := by
  refine elem_induction (P := fun x => glMap f x ∈ elementary S n) ?_ ?_ hg
  · rw [map_one]
    exact Subgroup.one_mem _
  · intro i j h u g ih
    rw [map_mul, tr_map]
    exact Subgroup.mul_mem _ (tr_mem _ _) ih

private lemma tr_comm (hab : a ≠ b) (hij : i ≠ j) (hbi : b ≠ i) (hja : j ≠ a)
    (u v : R) : tr hab u * tr hij v = tr hij v * tr hab u := by
  apply Units.ext
  change Matrix.transvection a b u * Matrix.transvection i j v =
    Matrix.transvection i j v * Matrix.transvection a b u
  simp [Matrix.transvection, add_mul, mul_add, hbi, hja, add_comm, add_left_comm]

private lemma steinberg (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u v : R) :
    tr hij u * tr hjk v = tr hik (u * v) * tr hjk v * tr hij u := by
  apply Units.ext
  change Matrix.transvection i j u * Matrix.transvection j k v =
    Matrix.transvection i k (u * v) * Matrix.transvection j k v * Matrix.transvection i j u
  simp [Matrix.transvection, add_mul, mul_add, hjk.symm, hik.symm, add_comm,
    add_left_comm, add_assoc]

private lemma tr_commutator (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u v : R) :
    tr hik (u * v) = tr hij u * tr hjk v * (tr hij u)⁻¹ * (tr hjk v)⁻¹ := by
  rw [steinberg hij hjk hik, mul_inv_cancel_right, mul_inv_cancel_right]

private lemma third_index (hn : 3 ≤ n) (hij : i ≠ j) : ∃ k, i ≠ k ∧ k ≠ j := by
  have h : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]
    exact hn
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, Ne.symm hk.1, hk.2⟩

private lemma map_eval (f : R →+* S) (g : InvertibleMatrices R[X] n) (x : R) :
    glMap (evalRingHom (f x)) (glMap (mapRingHom f) g) =
      glMap f (glMap (evalRingHom x) g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change ((g.val i j).map f).eval (f x) = f ((g.val i j).eval x)
  rw [eval_map, eval₂_at_apply]

/-- The subgroup contains all elementary matrices with parameters in the image of dR. -/
private def Contains (f : R →+* S) (H : Subgroup (InvertibleMatrices S n)) (d : R) : Prop :=
  ∀ {i j : Fin n} (h : i ≠ j) (v : R), tr h (f (d * v)) ∈ H

private lemma nonopposite {f : R →+* S} {H : Subgroup (InvertibleMatrices S n)}
    {d c r : R} (hH : Contains f H d) (hab : a ≠ b) (u : S) (hu : u * f c = f r)
    (hij : i ≠ j) (hne : b ≠ i ∨ a ≠ j) (v : R) :
    tr hab u * tr hij (f (d * c * v)) * (tr hab u)⁻¹ ∈ H := by
  have hw : tr hij (f (d * c * v)) ∈ H := by
    rw [mul_assoc]
    exact hH hij _
  have huw : u * f (d * c * v) = f (d * (r * v)) := by
    rw [mul_comm d c, mul_assoc c, map_mul, ← mul_assoc, hu, ← map_mul]
    rw [mul_left_comm]
  by_cases hbi : b = i
  · subst i
    have haj := hne.resolve_left (not_not.mpr rfl)
    rw [steinberg hab hij haj, mul_inv_cancel_right, huw]
    exact H.mul_mem (hH haj _) hw
  by_cases haj : a = j
  · subst j
    have hib := Ne.symm hbi
    have he : tr hab u * tr hij (f (d * c * v)) * (tr hab u)⁻¹ =
        (tr hib (f (d * c * v) * u))⁻¹ * tr hij (f (d * c * v)) := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← steinberg hij hab hib,
        mul_inv_cancel_right]
    rw [he, mul_comm _ u, huw]
    exact H.mul_mem (H.inv_mem (hH hib _)) hw
  rw [tr_comm hab hij hbi (Ne.symm haj), mul_inv_cancel_right]
  exact hw

section Localization

variable (D : Submonoid R) [Algebra R S] [IsLocalization D S]

/-- Conjugation by one transvection takes a sufficiently deep level into H.
For the opposite pair, split the parameter into two factors before conjugating. -/
private lemma conj_level (hn : 3 ≤ n) {H : Subgroup (InvertibleMatrices S n)}
    (d : D) (hH : Contains (algebraMap R S) H d) (hab : a ≠ b) (u : S) :
    ∃ e : D, Contains (algebraMap R S)
      (H.comap (MulAut.conj (tr hab u)).toMonoidHom) e := by
  obtain ⟨⟨r, c⟩, hu⟩ := IsLocalization.surj D u
  change u * algebraMap R S (c : R) = algebraMap R S r at hu
  let t := d * c
  let K := H.comap (MulAut.conj (tr hab u)).toMonoidHom
  have good : ∀ {i j : Fin n} (h : i ≠ j), b ≠ i ∨ a ≠ j → ∀ v : R,
      tr h (algebraMap R S ((t : R) * v)) ∈ K := by
    intro i j h hne v
    exact nonopposite hH hab u hu h hne v
  refine ⟨t * t, ?_⟩
  intro i j hij v
  rw [Submonoid.coe_mul, mul_assoc]
  by_cases hne : b ≠ i ∨ a ≠ j
  · exact good hij hne _
  push Not at hne
  obtain ⟨rfl, rfl⟩ := hne
  obtain ⟨k, hbk, hka⟩ := third_index hn hij
  have h₁ : tr hbk (algebraMap R S (t : R)) ∈ K := by
    simpa only [mul_one] using good hbk (.inr hka.symm) 1
  have h₂ := good hka (.inl hbk) v
  rw [map_mul, tr_commutator hbk hka hij]
  exact K.mul_mem (K.mul_mem (K.mul_mem h₁ h₂) (K.inv_mem h₁)) (K.inv_mem h₂)

/-- A single denominator for the polynomial works for every increment. -/
private lemma small_diff (p : S[X]) (x : R) (d : D) :
    ∃ e : D, ∀ y : R, ∃ v : R,
      p.eval (algebraMap R S (x + e * y)) - p.eval (algebraMap R S x) =
        algebraMap R S (d * v) := by
  let := Polynomial.algebra R S
  let := Polynomial.isLocalization D S
  obtain ⟨⟨q, ⟨z, hz⟩⟩, hq⟩ := IsLocalization.surj (D.map C) p
  obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp hz
  change p * (C c).map (algebraMap R S) = q.map (algebraMap R S) at hq
  rw [map_C] at hq
  have he (t : R) : p.eval (algebraMap R S t) * algebraMap R S c =
      algebraMap R S (q.eval t) := by
    have h := congrArg (eval (algebraMap R S t)) hq
    rwa [eval_mul, eval_C, eval_map, eval₂_at_apply] at h
  refine ⟨d * ⟨c, hc⟩, fun y => ?_⟩
  obtain ⟨v, hv⟩ := sub_dvd_eval_sub (x + d.val * c * y) x q
  rw [add_sub_cancel_left] at hv
  refine ⟨y * v, ?_⟩
  apply (IsLocalization.map_units S (⟨c, hc⟩ : D)).mul_right_cancel
  change (p.eval (algebraMap R S (x + d.val * c * y)) - p.eval (algebraMap R S x)) *
      algebraMap R S c = algebraMap R S (d.val * (y * v)) * algebraMap R S c
  rw [sub_mul, he, he, ← map_sub, hv, ← map_mul]
  congr 1
  ring

private def Small (x : R) (g : InvertibleMatrices S[X] n) : Prop :=
  ∀ (H : Subgroup (InvertibleMatrices S n)) (d : D), Contains (algebraMap R S) H d →
    ∃ e : D, ∀ y : R,
      glMap (evalRingHom (algebraMap R S (x + e * y))) g *
        (glMap (evalRingHom (algebraMap R S x)) g)⁻¹ ∈ H

/-- In the product rule for the difference, the tail is conjugated by the first
factor evaluated at the base point. Pass the corresponding subgroup to the tail. -/
private lemma small_step (hn : 3 ≤ n) (x : R) (h : i ≠ j) (p : S[X])
    (g : InvertibleMatrices S[X] n) (hg : Small D x g) : Small D x (tr h p * g) := by
  intro H d hd
  let u := p.eval (algebraMap R S x)
  obtain ⟨c, hc⟩ := conj_level D hn d hd h u
  obtain ⟨e, he⟩ := hg _ c hc
  obtain ⟨b, hb⟩ := small_diff D p x d
  refine ⟨b * e, fun y => ?_⟩
  let z := algebraMap R S (x + (b * e : D).val * y)
  obtain ⟨v, hv⟩ := hb (e.val * y)
  have h₁ : tr h (p.eval z) * (tr h u)⁻¹ ∈ H := by
    unfold z u
    rw [tr_sub, Submonoid.coe_mul, mul_assoc, hv]
    exact hd h v
  have h₂ : tr h u * (glMap (evalRingHom z) g *
      (glMap (evalRingHom (algebraMap R S x)) g)⁻¹) * (tr h u)⁻¹ ∈ H := by
    unfold z
    rw [Submonoid.coe_mul, mul_comm b.val, mul_assoc e.val]
    exact he (b.val * y)
  rw [map_mul, map_mul, tr_map, tr_map, mul_inv_rev]
  have hh := H.mul_mem h₁ h₂
  simpa only [mul_assoc, inv_mul_cancel_left, coe_evalRingHom] using hh

private lemma small_elem (hn : 3 ≤ n) (x : R) {g : InvertibleMatrices S[X] n}
    (hg : g ∈ elementary S[X] n) : Small D x g := by
  refine elem_induction (P := Small D x) ?_ (fun h p g ih => small_step D hn x h p g ih) hg
  intro H d _
  refine ⟨d, fun y => ?_⟩
  rw [map_one, map_one, inv_one, mul_one]
  exact H.one_mem

private lemma lift_diff (hn : 3 ≤ n) (x : R) (g : InvertibleMatrices R[X] n)
    (hg : glMap (mapRingHom (algebraMap R S)) g ∈ elementary S[X] n) :
    ∃ d : D, ∀ y : R, ∃ b ∈ elementary R n,
      glMap (algebraMap R S) b = glMap (algebraMap R S)
        (glMap (evalRingHom (x + d * y)) g * (glMap (evalRingHom x) g)⁻¹) := by
  let H := (elementary R n).map (glMap (algebraMap R S))
  have hH : Contains (algebraMap R S) H (1 : D) := by
    intro i j h v
    rw [Submonoid.coe_one, one_mul]
    exact Subgroup.mem_map.mpr ⟨tr h v, tr_mem h v, tr_map _ _ _⟩
  obtain ⟨d, hd⟩ := small_elem D hn x hg H 1 hH
  refine ⟨d, fun y => ?_⟩
  have h := hd y
  rw [map_eval, map_eval, ← map_inv, ← map_mul] at h
  exact Subgroup.mem_map.mp h

/-- One element of D witnesses the equality of every entry. -/
private lemma common_factor {g b : InvertibleMatrices R n}
    (h : glMap (algebraMap R S) b = glMap (algebraMap R S) g) :
    ∃ t : D, ∀ i j, t.val * (b.val i j - g.val i j) = 0 := by
  have he (p : Fin n × Fin n) : ∃ t : D, t.val * (b.val p.1 p.2 - g.val p.1 p.2) = 0 := by
    have hp := (Matrix.GeneralLinearGroup.ext_iff _ _).mp h p.1 p.2
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists D S).mp hp
    exact ⟨t, by rw [mul_sub, ht, sub_self]⟩
  choose c hc using he
  refine ⟨∏ p, c p, fun i j => ?_⟩
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ (i, j))
  rw [hu, Submonoid.coe_mul, mul_comm _ u.val, mul_assoc]
  exact mul_eq_zero_of_right _ (hc (i, j))

end Localization

private lemma eval_stable {p : R[X]} {t : R} (h : C t * p = 0) (y : R) :
    p.eval (t * y) = p.eval 0 := by
  have hd : C t * p.divX = 0 := by rw [← divX_C_mul, h, divX_zero]
  have he := congrArg (eval (t * y)) hd
  rw [eval_C_mul, eval_zero] at he
  rw [← X_mul_divX_add p, eval_add, eval_add, eval_mul, eval_mul, eval_X, eval_X,
    eval_C, eval_C, mul_assoc, mul_left_comm t y, he, mul_zero, zero_mul]

private lemma matrix_stable {g : InvertibleMatrices R[X] n} {t : R}
    (h : ∀ i j, C t * (g.val i j - (1 : InvertibleMatrices R[X] n).val i j) = 0)
    (y : R) :
    glMap (evalRingHom (t * y)) g = glMap (evalRingHom 0) g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have h₁ (z : R) : eval z ((1 : InvertibleMatrices R[X] n).val i j) =
      (1 : InvertibleMatrices R n).val i j := by
    change (glMap (evalRingHom z) (1 : InvertibleMatrices R[X] n)).val i j = _
    rw [map_one]
  have he := eval_stable (h i j) y
  rw [eval_sub, eval_sub, h₁, h₁, sub_left_inj] at he
  exact he

private lemma gl_comp {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S)
    (a : InvertibleMatrices R n) : glMap g (glMap f a) = glMap (g.comp f) a :=
  rfl

/-- Adjoin a new indeterminate to the coefficient rings of the path. -/
private lemma extend (f : R →+* S) (g : InvertibleMatrices R[X] n)
    (hg : glMap (mapRingHom f) g ∈ elementary S[X] n) :
    glMap (mapRingHom (mapRingHom f)) (glMap (mapRingHom C) g) ∈
      elementary S[X][X] n := by
  have hc : (mapRingHom f).comp C = C.comp f := by
    apply RingHom.ext
    intro r
    exact map_C f
  have h := map_elem (mapRingHom (C : S →+* S[X])) hg
  rw [gl_comp, mapRingHom_comp] at h
  rw [gl_comp, mapRingHom_comp, hc]
  exact h

private lemma eval_path (g : InvertibleMatrices R[X] n) (p : R[X]) (z : R) :
    glMap (evalRingHom z) (glMap (evalRingHom p) (glMap (mapRingHom C) g)) =
      glMap (evalRingHom (p.eval z)) g := by
  rw [gl_comp, gl_comp]
  refine congrArg (fun f : R[X] →+* R => glMap f g) ?_
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, coe_mapRingHom, map_C, coe_evalRingHom, eval_C]
  · simp only [RingHom.comp_apply, coe_mapRingHom, map_X, coe_evalRingHom, eval_X]

/-- Work over R[Y] before specializing the increment. The quotient of the
desired matrix by its elementary lift becomes 1 after localization. Multiplying
Y by one more denominator makes this quotient equal to its value at 0. -/
private lemma dilation (D : Submonoid R) [Algebra R S] [IsLocalization D S]
    (hn : 3 ≤ n) (g : InvertibleMatrices R[X] n)
    (hg : glMap (mapRingHom (algebraMap R S)) g ∈ elementary S[X] n) (x : R) :
    ∃ d : D, ∀ y : R, glMap (evalRingHom (x + d * y)) g *
      (glMap (evalRingHom x) g)⁻¹ ∈ elementary R n := by
  let := Polynomial.algebra R S
  let := Polynomial.isLocalization D S
  let G := glMap (mapRingHom (C : R →+* R[X])) g
  have hG : glMap (mapRingHom (algebraMap R[X] S[X])) G ∈ elementary S[X][X] n :=
    extend _ g hg
  obtain ⟨d, hd⟩ := lift_diff (D.map C) hn (C x) G hG
  obtain ⟨b, hb, he⟩ := hd X
  obtain ⟨s, hs, hsd⟩ := Submonoid.mem_map.mp d.property
  rw [← hsd] at he
  let P := glMap (evalRingHom (C x + C s * X)) G * (glMap (evalRingHom (C x)) G)⁻¹
  have hk : glMap (algebraMap R[X] S[X]) (P * b⁻¹) =
      glMap (algebraMap R[X] S[X]) 1 := by
    rw [map_mul, map_inv, he, map_one]
    exact mul_inv_cancel _
  obtain ⟨c, hc⟩ := common_factor (D.map C) hk
  obtain ⟨t, ht, htc⟩ := Submonoid.mem_map.mp c.property
  rw [← htc] at hc
  have hP (z : R) : glMap (evalRingHom z) P =
      glMap (evalRingHom (x + s * z)) g * (glMap (evalRingHom x) g)⁻¹ := by
    unfold P G
    rw [map_mul, map_inv, eval_path, eval_path, eval_add, eval_C, eval_C_mul, eval_X]
  refine ⟨⟨s * t, D.mul_mem hs ht⟩, fun y => ?_⟩
  have h := matrix_stable hc y
  rw [map_mul _ P b⁻¹, map_mul _ P b⁻¹, map_inv _ b, map_inv _ b, hP, hP,
    mul_zero, add_zero, mul_inv_cancel, one_mul, mul_inv_eq_iff_eq_mul] at h
  change glMap (evalRingHom (x + s * t * y)) g * (glMap (evalRingHom x) g)⁻¹ ∈ _
  rw [mul_assoc s, h]
  exact (elementary R n).mul_mem ((elementary R n).inv_mem (map_elem _ hb)) (map_elem _ hb)

/-- Use an indeterminate for the base point to choose a denominator independent of x. -/
private lemma uniform (D : Submonoid R) [Algebra R S] [IsLocalization D S]
    (hn : 3 ≤ n) (g : InvertibleMatrices R[X] n)
    (hg : glMap (mapRingHom (algebraMap R S)) g ∈ elementary S[X] n) :
    ∃ s : D, ∀ x y : R, glMap (evalRingHom (x + s * y)) g *
      (glMap (evalRingHom x) g)⁻¹ ∈ elementary R n := by
  let := Polynomial.algebra R S
  let := Polynomial.isLocalization D S
  have hG : glMap (mapRingHom (algebraMap R[X] S[X])) (glMap (mapRingHom C) g) ∈
      elementary S[X][X] n := extend _ g hg
  obtain ⟨d, hd⟩ := dilation (D.map C) hn _ hG X
  obtain ⟨s, hs, hsd⟩ := Submonoid.mem_map.mp d.property
  refine ⟨⟨s, hs⟩, fun x y => ?_⟩
  have h := map_elem (evalRingHom x) (hd (C y))
  rw [← hsd, map_mul, map_inv, eval_path, eval_path, eval_add, eval_X,
    eval_C_mul, eval_C] at h
  exact h

end SuslinDilation

theorem OMA.solution : OMA.R_mo_344168_R1_H2_R1.H2 := by
  intro A _ n hn α M _ hα
  obtain ⟨s, hs⟩ := SuslinDilation.uniform M.primeCompl hn α hα
  exact ⟨s.val, s.property, hs⟩
