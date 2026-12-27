import OMAStatements.S_arxiv_1809_07191
import Mathlib

open OMA.S_arxiv_1809_07191

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G h1
  let M : Subring ℚ :=
    { carrier := {q | ∀ x ∈ G, q * x ∈ G}
      mul_mem' := fun {a b} ha hb x hx => by
        rw [mul_assoc]; exact ha _ (hb x hx)
      one_mem' := fun x hx => by rwa [one_mul]
      add_mem' := fun {a b} ha hb x hx => by
        rw [add_mul]; exact G.add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x _ => by rw [zero_mul]; exact G.zero_mem
      neg_mem' := fun {a} ha x hx => by
        rw [neg_mul]; exact G.neg_mem (ha x hx) }
  have hle : Subring.closure (invertedPrimes G) ≤ M := by
    rw [Subring.closure_le]
    rintro r ⟨p, _, rfl, h⟩
    intro x hx
    have := h x hx 1
    rw [pow_one, div_eq_inv_mul] at this
    exact this
  have hinv : ∀ b : ℕ, b ≠ 0 → (b : ℚ)⁻¹ ∈ M →
      (b : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) := by
    intro b
    induction b using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one =>
      intro _ _
      rw [Nat.cast_one, inv_one]
      exact one_mem _
    | prime_mul p a hp ih =>
      intro h0 hM
      have ha : a ≠ 0 := right_ne_zero_of_mul h0
      have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have e1 : (p : ℚ)⁻¹ = (a : ℚ) * ((p * a : ℕ) : ℚ)⁻¹ := by
        push_cast; field_simp
      have e2 : (a : ℚ)⁻¹ = (p : ℚ) * ((p * a : ℕ) : ℚ)⁻¹ := by
        push_cast; field_simp
      have hpM : (p : ℚ)⁻¹ ∈ M := by
        rw [e1]; exact mul_mem (natCast_mem M a) hM
      have haM : (a : ℚ)⁻¹ ∈ M := by
        rw [e2]; exact mul_mem (natCast_mem M p) hM
      have hpC : (p : ℚ)⁻¹ ∈ Subring.closure (invertedPrimes G) := by
        apply Subring.subset_closure
        refine ⟨p, hp, rfl, fun x hx n => ?_⟩
        have := pow_mem hpM n x hx
        rw [inv_pow, ← div_eq_inv_mul] at this
        exact this
      rw [Nat.cast_mul, mul_inv]
      exact mul_mem hpC (ih ha haM)
  have hge : M ≤ Subring.closure (invertedPrimes G) := by
    intro q hq
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hqd : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hco : IsCoprime q.num (q.den : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
    obtain ⟨u, v, huv⟩ := hco
    have huv' : (u : ℚ) * (q.num : ℚ) + (v : ℚ) * (q.den : ℚ) = 1 := by
      exact_mod_cast huv
    have e : (q.den : ℚ)⁻¹ = (u : ℚ) * q + (v : ℚ) := by
      apply inv_eq_of_mul_eq_one_left
      rw [add_mul, mul_assoc, hqd]
      exact huv'
    have hdM : (q.den : ℚ)⁻¹ ∈ M := by
      rw [e]
      exact add_mem (mul_mem (intCast_mem M u) hq) (intCast_mem M v)
    have hdC := hinv q.den q.den_nz hdM
    have eq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by
      rw [← hqd, mul_assoc, mul_inv_cancel₀ hd, mul_one]
    rw [eq]
    exact mul_mem (intCast_mem _ _) hdC
  have heq : Subring.closure (invertedPrimes G) = M := le_antisymm hle hge
  rw [heq]
  let φ : M →+* AddMonoid.End G :=
    { toFun := fun q =>
        ({ toFun := fun x => ⟨q.1 * x.1, q.2 x.1 x.2⟩
           map_zero' := Subtype.ext (mul_zero _)
           map_add' := fun x y => Subtype.ext (mul_add _ _ _) } : G →+ G)
      map_one' := AddMonoidHom.ext fun x => Subtype.ext (one_mul _)
      map_mul' := fun a b => AddMonoidHom.ext fun x => Subtype.ext (mul_assoc _ _ _)
      map_zero' := AddMonoidHom.ext fun x => Subtype.ext (zero_mul _)
      map_add' := fun a b => AddMonoidHom.ext fun x => Subtype.ext (add_mul _ _ _) }
  refine ⟨RingEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · intro a b hab
    have := congrArg (fun f : AddMonoid.End G => ((f : G →+ G) ⟨1, h1⟩ : ℚ)) hab
    change a.1 * 1 = b.1 * 1 at this
    rw [mul_one, mul_one] at this
    exact Subtype.ext this
  · intro f
    let g : G →+ G := f
    let one : G := ⟨1, h1⟩
    have key : ∀ x : G, (g x : ℚ) = (g one : ℚ) * (x : ℚ) := by
      intro x
      have hx : (x : ℚ) * ((x : ℚ).den : ℚ) = ((x : ℚ).num : ℚ) :=
        Rat.mul_den_eq_num _
      have h : (x : ℚ).den • x = (x : ℚ).num • one := by
        apply Subtype.ext
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, nsmul_eq_mul, zsmul_eq_mul]
        change ((x : ℚ).den : ℚ) * (x : ℚ) = ((x : ℚ).num : ℚ) * 1
        rw [mul_one, mul_comm]
        exact hx
      have h' := congrArg (fun y => (g y : ℚ)) h
      simp only [map_nsmul, map_zsmul, AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul,
        nsmul_eq_mul, zsmul_eq_mul] at h'
      have hd : ((x : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x : ℚ).den_nz
      apply mul_left_cancel₀ hd
      rw [h', ← hx]
      ring
    have hm : (g one : ℚ) ∈ M := by
      intro x hx
      have := key ⟨x, hx⟩
      change (g ⟨x, hx⟩ : ℚ) = (g one : ℚ) * x at this
      rw [← this]
      exact (g ⟨x, hx⟩).2
    refine ⟨⟨(g one : ℚ), hm⟩, ?_⟩
    exact AddMonoidHom.ext fun x => Subtype.ext (key x).symm
