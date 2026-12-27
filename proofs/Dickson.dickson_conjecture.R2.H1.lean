import OMAReductions.R_Dickson_dickson_conjecture_R2

-- Proof of step Dickson.dickson_conjecture.R2.H1:
-- Canonical positive-ℕ linear-form shift for finite families of degree-1 Bunyakovsky-Schinzel
-- polynomials, preserving coprimality and modular admissibility modulo every prime.

open Polynomial

private lemma eval_linear_of_degree_one {f : ℤ[X]} (hdeg : f.degree = 1) (x : ℤ) :
    f.eval x = f.coeff 1 * x + f.coeff 0 := by
  have hnat : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hf : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hnat.le
  conv_lhs => rw [hf]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

private lemma coeff_one_pos_of_degree_one {f : ℤ[X]} (hdeg : f.degree = 1)
    (hlc : 0 < f.leadingCoeff) : 0 < f.coeff 1 := by
  have hnat : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have h1 : f.coeff 1 = f.leadingCoeff := by
    rw [← hnat, Polynomial.coeff_natDegree]
  rw [h1]
  exact hlc

private lemma neg_abs_le_self_int (a : ℤ) : -|a| ≤ a := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_neg h]
    linarith

theorem OMA.solution : OMA.R_Dickson_dickson_conjecture_R2.H1 := by
  intro fs hfs hfs' K
  let N₀ : ℕ := fs.sup (fun f => (f.coeff 0).natAbs + 1)
  let N : ℕ := max K N₀
  let toPair : ℤ[X] → ℕ × ℕ := fun f => ((f.coeff 1).toNat, (f.eval (N : ℤ)).toNat)
  let S : Finset (ℕ × ℕ) := fs.image toPair
  have ha_pos : ∀ f ∈ fs, 0 < f.coeff 1 := fun f hf =>
    coeff_one_pos_of_degree_one (hfs f hf).1 (hfs f hf).2.2.2
  have ha_cast : ∀ f ∈ fs, ((toPair f).1 : ℤ) = f.coeff 1 := fun f hf =>
    Int.toNat_of_nonneg (by have := ha_pos f hf; omega)
  have hb_pos : ∀ f ∈ fs, 1 ≤ f.eval (N : ℤ) := by
    intro f hf
    have hleN : (f.coeff 0).natAbs + 1 ≤ N :=
      le_trans (Finset.le_sup (f := fun g : ℤ[X] => (g.coeff 0).natAbs + 1) hf)
        (le_max_right K N₀)
    have hlin : f.eval (N : ℤ) = f.coeff 1 * (N : ℤ) + f.coeff 0 :=
      eval_linear_of_degree_one (hfs f hf).1 (N : ℤ)
    have h0le : -((f.coeff 0).natAbs : ℤ) ≤ f.coeff 0 := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le_self_int (f.coeff 0)
    have h1le : (1 : ℤ) ≤ f.coeff 1 := by
      have := ha_pos f hf
      omega
    have hN_ge : ((f.coeff 0).natAbs : ℤ) + 1 ≤ (N : ℤ) := by omega
    nlinarith
  have hb_cast : ∀ f ∈ fs, ((toPair f).2 : ℤ) = f.eval (N : ℤ) := fun f hf =>
    Int.toNat_of_nonneg (by have := hb_pos f hf; omega)
  have heval_shift : ∀ f ∈ fs, ∀ m : ℕ,
      f.eval ((m + N : ℕ) : ℤ) = (((toPair f).1 * m + (toPair f).2 : ℕ) : ℤ) := by
    intro f hf m
    rw [eval_linear_of_degree_one (hfs f hf).1 ((m + N : ℕ) : ℤ)]
    have hNlin := eval_linear_of_degree_one (hfs f hf).1 (N : ℤ)
    push_cast
    rw [ha_cast f hf, hb_cast f hf, hNlin]
    ring
  refine ⟨N, S, le_max_left K N₀, ?_, ?_, ?_⟩
  · intro ab hab
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hab
    have h1 : 1 ≤ (toPair f).1 := by
      have := ha_pos f hf
      have := ha_cast f hf
      omega
    have h2 : 1 ≤ (toPair f).2 := by
      have := hb_pos f hf
      have := hb_cast f hf
      omega
    have hcop : Nat.Coprime (toPair f).1 (toPair f).2 := by
      apply Nat.coprime_of_dvd
      intro q hq hqa hqb
      obtain ⟨n, hn⟩ := hfs' q hq
      have hfn : ¬ (q : ℤ) ∣ f.eval (n : ℤ) := hn f hf
      have hqa' : (q : ℤ) ∣ ((toPair f).1 : ℤ) := Int.natCast_dvd_natCast.mpr hqa
      have hqb' : (q : ℤ) ∣ ((toPair f).2 : ℤ) := Int.natCast_dvd_natCast.mpr hqb
      have hrewrite : f.eval (n : ℤ) =
          ((toPair f).1 : ℤ) * ((n : ℤ) - (N : ℤ)) + ((toPair f).2 : ℤ) := by
        rw [eval_linear_of_degree_one (hfs f hf).1 (n : ℤ), ha_cast f hf, hb_cast f hf,
          eval_linear_of_degree_one (hfs f hf).1 (N : ℤ)]
        ring
      apply hfn
      rw [hrewrite]
      exact dvd_add (dvd_mul_of_dvd_left hqa' ((n : ℤ) - (N : ℤ))) hqb'
    exact ⟨h1, h2, hcop⟩
  · intro p hp
    obtain ⟨n, hn⟩ := hfs' p hp
    let m : ℕ := p * N + n - N
    have hmN : m + N = p * N + n := by
      have hle : N ≤ p * N := Nat.le_mul_of_pos_left N hp.pos
      omega
    refine ⟨m, fun ab hab hdvd => ?_⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hab
    have hdvd_z : (p : ℤ) ∣ f.eval ((m + N : ℕ) : ℤ) := by
      rw [heval_shift f hf m]
      exact Int.natCast_dvd_natCast.mpr hdvd
    have hsub : (p : ℤ) ∣ f.eval ((m + N : ℕ) : ℤ) - f.eval (n : ℤ) := by
      have h1 := Polynomial.sub_dvd_eval_sub ((m + N : ℕ) : ℤ) (n : ℤ) f
      have hcast : ((m + N : ℕ) : ℤ) = ((p * N + n : ℕ) : ℤ) :=
        congrArg (fun k : ℕ => (k : ℤ)) hmN
      have h2 : ((m + N : ℕ) : ℤ) - (n : ℤ) = (p : ℤ) * (N : ℤ) := by
        push_cast at hcast ⊢
        linarith
      rw [h2] at h1
      exact dvd_trans (dvd_mul_right (p : ℤ) (N : ℤ)) h1
    have hfn_eq :
        f.eval (n : ℤ) =
          f.eval ((m + N : ℕ) : ℤ) - (f.eval ((m + N : ℕ) : ℤ) - f.eval (n : ℤ)) := by
      ring
    apply hn f hf
    rw [hfn_eq]
    exact dvd_sub hdvd_z hsub
  · intro m hm f hf
    have hmem : toPair f ∈ S := Finset.mem_image_of_mem toPair hf
    have hprime : ((toPair f).1 * m + (toPair f).2).Prime := hm (toPair f) hmem
    rw [heval_shift f hf m, Int.natAbs_natCast]
    exact hprime
