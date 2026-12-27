import OMAReductions.R_Hadamard_HadamardConjecture_R2

/-! Reduction of odd Hadamard multiplication to ternary sequences and four-by-four circulant arrays.
The product and the projective Paley construction follow Egan et al., arXiv:2610.27175v2, §4.
Credit: @para1lel. -/

section
/-! Seberry–Yamada multiplication with circulant blocks over finite abelian groups. -/

open Matrix
open scoped BigOperators Kronecker

namespace HadProductCanonical

/-- A row Gram certificate on any indexing type gives the pinned column convention. -/
private theorem toHadamard {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hn : Fintype.card ι = n) (H : Matrix ι ι ℝ)
    (sign : ∀ u v, H u v = 1 ∨ H u v = -1) (gram : H * Hᵀ = (n : ℝ) • 1) :
    ∃ M, Hadamard.IsHadamard' (n := n) M := by
  classical
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨(H.submatrix e e)ᵀ, fun i j => ?_, ?_⟩
  · rcases sign (e j) (e i) with h | h <;> simp [Matrix.transpose_apply, Matrix.submatrix_apply, h]
  · rw [Matrix.transpose_transpose, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, gram]
    ext i j
    by_cases h : i = j <;> simp [Matrix.natCast_apply, e.injective.eq_iff, h]


section BlockProduct

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A Hadamard block array supplies orthogonality of its block rows. -/
private theorem block_row_gram (B : Fin 4 → Fin 4 → Matrix κ κ ℝ) (c : ℝ)
    (h : let H : Matrix (Fin 4 × κ) (Fin 4 × κ) ℝ := fun x y => B x.1 y.1 x.2 y.2
      H * Hᵀ = c • 1) (i k : Fin 4) :
    ∑ j, B i j * (B k j)ᵀ = if i = k then c • 1 else 0 := by
  classical
  ext x y
  let H : Matrix (Fin 4 × κ) (Fin 4 × κ) ℝ := of fun u v => B u.1 v.1 u.2 v.2
  change H * Hᵀ = c • 1 at h
  have hxy := congrArg (fun M : Matrix (Fin 4 × κ) (Fin 4 × κ) ℝ => M (i, x) (k, y)) h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, H, Matrix.of_apply]
    at hxy
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hxy]
  by_cases hik : i = k <;> simp [hik, Matrix.smul_apply, Matrix.one_apply]

/-- The total Gram identity for the Seberry–Yamada product. Only the block row
orthogonality of `B` and the total Gram of `T` enter this identity. -/
private theorem productBlocks_gram (T : Fin 4 → Matrix ι ι ℝ) (B : Fin 4 → Fin 4 → Matrix κ κ ℝ)
    (a c : ℝ) (hT : ∑ i, T i * (T i)ᵀ = a • 1)
    (hB : ∀ i k, ∑ j, B i j * (B k j)ᵀ = if i = k then c • 1 else 0) :
    ∑ j, (∑ i, T i ⊗ₖ B i j) * (∑ i, T i ⊗ₖ B i j)ᵀ = (a * c) • 1 := by
  classical
  have sum_kronecker (A : Matrix ι ι ℝ) (F : Fin 4 → Matrix κ κ ℝ) :
      ∑ j, A ⊗ₖ F j = A ⊗ₖ (∑ j, F j) := by
    simp only [Fin.sum_univ_four, Matrix.kronecker_add]
  have kronecker_sum (F : Fin 4 → Matrix ι ι ℝ) (B' : Matrix κ κ ℝ) :
      ∑ i, F i ⊗ₖ B' = (∑ i, F i) ⊗ₖ B' := by
    simp only [Fin.sum_univ_four, Matrix.add_kronecker]
  have diag (i : Fin 4) :
      (∑ k, (T i * (T k)ᵀ) ⊗ₖ (∑ j, B i j * (B k j)ᵀ)) =
        (T i * (T i)ᵀ) ⊗ₖ (c • (1 : Matrix κ κ ℝ)) := by
    simp only [hB]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · simp
  calc
    (∑ j, (∑ i, T i ⊗ₖ B i j) * (∑ i, T i ⊗ₖ B i j)ᵀ) =
        ∑ i, ∑ k, ∑ j, (T i * (T k)ᵀ) ⊗ₖ (B i j * (B k j)ᵀ) := by
      simp only [Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum,
        ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
      let F (j i k : Fin 4) := (T i * (T k)ᵀ) ⊗ₖ (B i j * (B k j)ᵀ)
      change (∑ j, ∑ k, ∑ i, F j i k) = ∑ i, ∑ k, ∑ j, F j i k
      calc
        _ = ∑ j, ∑ i, ∑ k, F j i k := Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, F j i k := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = (a * c) • 1 := by
      simp_rw [sum_kronecker, diag]
      rw [kronecker_sum, hT, Matrix.smul_kronecker, Matrix.kronecker_smul,
        Matrix.one_kronecker_one, smul_smul]

end BlockProduct

/-- Disjoint signed supports of the `T`-matrices select exactly one signed entry. -/
private theorem productBlocks_sign {ι κ : Type*}
    (T : Fin 4 → Matrix ι ι ℝ) (B : Fin 4 → Fin 4 → Matrix κ κ ℝ)
    (hT : ∀ x y, ∃ i, (T i x y = 1 ∨ T i x y = -1) ∧ ∀ k ≠ i, T k x y = 0)
    (hB : ∀ i j x y, B i j x y = 1 ∨ B i j x y = -1) :
    ∀ j x y, (∑ i, T i ⊗ₖ B i j) x y = 1 ∨ (∑ i, T i ⊗ₖ B i j) x y = -1 := by
  classical
  rintro j ⟨u, x⟩ ⟨v, y⟩
  obtain ⟨i, hi, hz⟩ := hT u v
  simp only [Matrix.sum_apply, Matrix.kronecker_apply]
  rw [Finset.sum_eq_single i]
  · rcases hi with h | h <;> rcases hB i j x y with g | g <;> norm_num [h, g]
  · intro k _ hki
    simp [hz k hki]
  · simp

section GoethalsSeidel

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The Goethals–Seidel array over a finite abelian group. -/
private theorem goethalsSeidel (f : Fin 4 → G → ℝ)
    (sign : ∀ j x, f j x = 1 ∨ f j x = -1)
    (gram : ∑ j, circulant (f j) * (circulant (f j))ᵀ =
      (4 * (Fintype.card G : ℝ)) • 1) :
    ∃ H : Matrix (Fin 4 × G) (Fin 4 × G) ℝ,
      (∀ x y, H x y = 1 ∨ H x y = -1) ∧
      H * Hᵀ = (4 * (Fintype.card G : ℝ)) • 1 := by
  let corr (f g : G → ℝ) (s : G) : ℝ :=
    ∑ z, f z * g (z + s)

  let conv (f g : G → ℝ) (s : G) : ℝ :=
    ∑ z, f z * g (s - z)

  have sum_same (f g : G → ℝ) (u v : G) :
      ∑ z, f (z + u) * g (z + v) = corr f g (v - u) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun z => ?_
    simp only [Equiv.coe_addRight]
    congr 2
    abel

  have sum_both_neg (f g : G → ℝ) (u v : G) :
      ∑ z, f (-z + u) * g (-z + v) = corr f g (v - u) := by
    rw [← sum_same f g u v]
    exact Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl

  have sum_right_neg (f g : G → ℝ) (u v : G) :
      ∑ z, f (z + u) * g (-z + v) = conv f g (u + v) := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun z => ?_
    simp only [Equiv.coe_addRight]
    congr 2
    abel

  have sum_left_neg (f g : G → ℝ) (u v : G) :
      ∑ z, f (-z + u) * g (z + v) = conv f g (u + v) := by
    refine (Fintype.sum_equiv (Equiv.neg G) _ _ (fun z => ?_)).trans (sum_right_neg f g u v)
    simp only [Equiv.neg_apply, neg_neg]

  have corr_swap (f g : G → ℝ) (s : G) : corr g f s = corr f g (-s) := by
    dsimp only [corr]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun z => ?_
    simp only [Equiv.coe_addRight, add_neg_cancel_right, mul_comm]

  have conv_comm (f g : G → ℝ) (s : G) : conv g f s = conv f g s := by
    dsimp only [conv]
    refine Fintype.sum_equiv (Equiv.subLeft s) _ _ fun z => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

  have corr_gram (f : G → ℝ) (s : G) :
      (circulant f * (circulant f)ᵀ) 0 s = corr f f s := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply, sub_eq_add_neg,
      zero_add]
    exact Fintype.sum_equiv (Equiv.neg G) _ _ fun z => by
      simp only [Equiv.neg_apply, add_comm]

  -- The entrywise Goethals–Seidel argument follows `OMAHad.gs_isHad` in the first-cases proof.
  let gsEntry (a b c d : G → ℝ) : Fin 4 → Fin 4 → G → G → ℝ :=
    ![![fun x z => a (z + -x), fun x z => b (-z + -x), fun x z => c (-z + -x), fun x z => d (-z + -x)],
      ![fun x z => -b (-z + -x), fun x z => a (z + -x), fun x z => d (z + x), fun x z => -c (z + x)],
      ![fun x z => -c (-z + -x), fun x z => -d (z + x), fun x z => a (z + -x), fun x z => b (z + x)],
      ![fun x z => -d (-z + -x), fun x z => c (z + x), fun x z => -b (z + x), fun x z => a (z + -x)]]
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℝ := of fun p q => gsEntry a b c d p.1 q.1 p.2 q.2
  refine ⟨H, ?_, ?_⟩
  · have hneg {x : ℝ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by
      rcases h with rfl | rfl <;> norm_num
    rintro ⟨i, x⟩ ⟨k, z⟩
    fin_cases i <;> fin_cases k <;>
      simp only [H, Matrix.of_apply, gsEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;>
      first | exact sign _ _ | exact hneg (sign _ _)
  · have tot (s : G) : corr a a s + corr b b s + corr c c s + corr d d s =
        if s = 0 then 4 * (Fintype.card G : ℝ) else 0 := by
      have h := congrArg (fun M : Matrix G G ℝ => M 0 s) gram
      simpa only [Matrix.sum_apply, Fin.sum_univ_four, corr_gram, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, eq_comm (a := (0 : G)) (b := s), mul_ite, mul_one, mul_zero,
        a, b, c, d] using h
    ext ⟨i, x⟩ ⟨k, y⟩
    have key (v : G → ℝ) : corr v v (y + -1 • x) = corr v v (-1 • y + x) := by
      rw [corr_swap v v (y + -1 • x)]
      congr 1
      abel
    have hxy : (-1 • y + x = 0) ↔ x = y := by
      rw [neg_one_zsmul, neg_add_eq_sub, sub_eq_zero]
    have ht := tot (-1 • y + x)
    rw [if_congr hxy rfl rfl] at ht
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, H, Matrix.of_apply]
    fin_cases i <;> fin_cases k <;>
      simp only [gsEntry, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, sum_same, sum_both_neg,
        sum_right_neg, sum_left_neg, sub_eq_add_neg] <;>
      (try simp only [corr_swap b a, corr_swap c a, corr_swap d a, corr_swap c b,
         corr_swap d b, corr_swap d c, conv_comm b a, conv_comm c a, conv_comm d a,
         conv_comm c b, conv_comm d b, conv_comm d c]) <;> abel_nf
    all_goals first
      | (norm_num [Fin.ext_iff]; done)
      | (simp only [key, true_and]
         simpa only [smul_eq_mul, mul_ite, mul_zero, mul_one, add_assoc, add_comm,
           add_left_comm] using ht)

end GoethalsSeidel

/-- Seberry–Yamada multiplication as stated in Egan et al., §4, for blocks
circulant over finite abelian groups. For cyclic groups the hypotheses are
exactly a covered T-matrix family and a Hadamard matrix of circulant blocks. -/
theorem circulant_product {G K : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (T : Fin 4 → G → ℝ) (B : Fin 4 → Fin 4 → K → ℝ)
    (hT : ∀ x, ∃ i, (T i x = 1 ∨ T i x = -1) ∧ ∀ k ≠ i, T k x = 0)
    (gT : ∑ i, circulant (T i) * (circulant (T i))ᵀ = (Fintype.card G : ℝ) • 1)
    (hB : ∀ i j x, B i j x = 1 ∨ B i j x = -1)
    (gB : let H : Matrix (Fin 4 × K) (Fin 4 × K) ℝ := fun x y => B x.1 y.1 (x.2 - y.2)
      H * Hᵀ = (4 * (Fintype.card K : ℝ)) • 1) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (Fintype.card G * Fintype.card K)) M := by
  let f (j : Fin 4) (x : G × K) := ∑ i, T i x.1 * B i j x.2
  have hf (j : Fin 4) : circulant (f j) =
      ∑ i, circulant (T i) ⊗ₖ circulant (B i j) := by
    ext x y
    simp [f, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hsign (j : Fin 4) (x : G × K) : f j x = 1 ∨ f j x = -1 := by
    have h := productBlocks_sign (fun i => circulant (T i)) (fun i k => circulant (B i k))
      (fun x y => hT (x - y)) (fun i j x y => hB i j (x - y)) j x 0
    simpa [← hf] using h
  have hgram : ∑ j, circulant (f j) * (circulant (f j))ᵀ =
      (4 * (Fintype.card (G × K) : ℝ)) • 1 := by
    have h := productBlocks_gram (fun i => circulant (T i)) (fun i k => circulant (B i k))
      (Fintype.card G) (4 * (Fintype.card K : ℝ)) gT (block_row_gram _ _ gB)
    simpa only [hf, Fintype.card_prod, Nat.cast_mul, mul_left_comm] using h
  obtain ⟨H, Hsign, Hgram⟩ := goethalsSeidel f hsign hgram
  refine toHadamard (by simp) H Hsign ?_
  simpa [Fintype.card_prod, Nat.cast_mul, mul_assoc] using Hgram

end HadProductCanonical
end

section
/-! T-sequences of lengths 3, 5, and 7. -/

namespace TernaryCanonical

open Matrix
open scoped BigOperators

theorem seeds {a : ℕ} [NeZero a] (ha : a = 3 ∨ a = 5 ∨ a = 7) :
    ∃ T : Fin 4 → Fin a → ℝ,
      (∀ x, ∃ i, (T i x = 1 ∨ T i x = -1) ∧ ∀ k ≠ i, T k x = 0) ∧
      ∑ i, circulant (T i) * (circulant (T i))ᵀ = (Fintype.card (Fin a) : ℝ) • 1 := by
  let col {n : ℕ} (s : Fin n → Fin 4 × ℤ) (i : Fin 4) (x : Fin n) : ℤ :=
    if (s x).1 = i then (s x).2 else 0
  let s3 : Fin 3 → Fin 4 × ℤ := ![(0, 1), (1, 1), (2, 1)]
  let s5 : Fin 5 → Fin 4 × ℤ := ![(0, 1), (0, 1), (1, 1), (1, -1), (2, 1)]
  let s7 : Fin 7 → Fin 4 × ℤ := ![(0, 1), (0, 1), (0, -1), (1, 1), (2, 1), (0, 1), (3, 1)]
  have lift {n : ℕ} (s : Fin n → Fin 4 × ℤ) (sign : ∀ x, (s x).2 = 1 ∨ (s x).2 = -1)
      (gram : ∀ x y : Fin n, (∑ i, (circulant (col s i) * (circulant (col s i))ᵀ) x y) =
        ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) x y) :
      ∃ T : Fin 4 → Fin n → ℝ,
        (∀ x, ∃ i, (T i x = 1 ∨ T i x = -1) ∧ ∀ k ≠ i, T k x = 0) ∧
        ∑ i, circulant (T i) * (circulant (T i))ᵀ = (Fintype.card (Fin n) : ℝ) • 1 := by
    let T (i : Fin 4) (x : Fin n) : ℝ := col s i x
    refine ⟨T, ?_, ?_⟩
    · intro x
      refine ⟨(s x).1, ?_, ?_⟩
      · rcases sign x with h | h <;> simp [T, col, h]
      · intro k hk
        simp [T, col, Ne.symm hk]
    · have h : ∑ i, circulant (col s i) * (circulant (col s i))ᵀ = (n : ℤ) • 1 := by
        ext x y
        simpa only [Matrix.sum_apply] using gram x y
      let cast : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℝ :=
        (Int.castRingHom ℝ).mapMatrix
      have hc (i : Fin 4) : cast (circulant (col s i)) = circulant (T i) := rfl
      have ht (A : Matrix (Fin n) (Fin n) ℤ) : cast Aᵀ = (cast A)ᵀ := rfl
      simpa only [map_sum, map_mul, ht, hc, map_zsmul, map_one,
        ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, Fintype.card_fin] using congrArg cast h
  rcases ha with rfl | rfl | rfl
  · apply lift s3 <;> clear lift <;> decide +revert
  · apply lift s5 <;> clear lift <;> decide +revert
  · apply lift s7 <;> clear lift <;> decide +revert

end TernaryCanonical
end

section
/-! The projective Paley construction in four cyclic orbits, with an integer Gram identity. -/

/-- A generator of `Kˣ` supplies four representatives whose translates under an element of
order `b` run through the projective line. -/
private theorem PaleyCanonical.exists_four_orbits (F K : Type*) [Field F] [Field K] [Finite F] [Finite K] [Algebra F K]
    {b : ℕ} (hdim : Module.finrank F K = 2)
    (hcard : Nat.card F + 1 = 4 * b) (hcop : b.Coprime (Nat.card F - 1)) :
    ∃ (u : K) (v : Fin 4 → ZMod b → K) (hv : ∀ i h, v i h ≠ 0),
      orderOf u = b ∧ u ^ b = 1 ∧ (∀ i h, v i (h + 1) = u * v i h) ∧
      Function.Bijective (fun p : Fin 4 × ZMod b =>
        Projectivization.mk F (v p.1 p.2) (hv p.1 p.2)) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  let r := Nat.card F - 1
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hr : 0 < r := Nat.sub_pos_of_lt hq
  have hb : 0 < b := by omega
  let : NeZero b := ⟨hb.ne'⟩
  have hK : Nat.card K = Nat.card F ^ 2 := by
    simpa only [Fintype.card_eq_nat_card, hdim] using
      (Module.card_eq_pow_finrank (K := F) (V := K))
  have hcardK : Nat.card K - 1 = r * (4 * b) := by
    rw [hK, ← hcard]
    dsimp [r]
    rw [Nat.sub_mul, one_mul, pow_two, Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hgOrder : orderOf g = r * (4 * b) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcardK]
  let u := g ^ (4 * r)
  have huOrder : orderOf u = b := by
    have hp : 0 < 4 * r := Nat.mul_pos (by decide) hr
    have hg' : orderOf g = b * (4 * r) := by rw [hgOrder]; ac_rfl
    have hdiv : 4 * r ∣ orderOf g := hg'.symm ▸ dvd_mul_left _ _
    dsimp [u]
    rw [orderOf_pow_of_dvd hp.ne' hdiv, hg', Nat.mul_div_cancel _ hp]
  have hub : u ^ b = 1 := huOrder ▸ pow_orderOf_eq_one u
  let v : Fin 4 → ZMod b → K := fun i h => (g : K) ^ i.val * (u : K) ^ h.val
  have hv (i : Fin 4) (h : ZMod b) : v i h ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ g.ne_zero) (pow_ne_zero _ u.ne_zero)
  refine ⟨(u : K), v, hv, (orderOf_units.trans huOrder), ?_, ?_, ?_⟩
  · exact congrArg (fun z : Kˣ => (z : K)) hub
  · intro i h
    have hval : (h + 1).val = (h.val + 1) % b := by
      rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    have hpow : (u : K) ^ (h + 1).val = (u : K) ^ h.val * (u : K) := by
      rw [hval, ← pow_succ]
      have hmod := pow_mod_orderOf u (h.val + 1)
      rw [huOrder] at hmod
      exact congrArg (fun z : Kˣ => (z : K)) hmod
    change (g : K) ^ i.val * (u : K) ^ (h + 1).val =
      (u : K) * ((g : K) ^ i.val * (u : K) ^ h.val)
    rw [hpow]
    ac_rfl
  · apply (Nat.bijective_iff_injective_and_card _).2
    refine ⟨?_, ?_⟩
    · rintro ⟨i, h⟩ ⟨j, k⟩ hij
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 hij
      have hcPow : (c : F) ^ r = 1 := by
        simpa only [r, Fintype.card_eq_nat_card] using
          FiniteField.pow_card_sub_one_eq_one (c : F) c.ne_zero
      have hcPowK : algebraMap F K (c : F) ^ r = 1 := by
        rw [← map_pow, hcPow, map_one]
      simp only [Units.smul_def, Algebra.smul_def] at hc
      have hvPow := congrArg (fun x : K => x ^ r) hc
      simp only [mul_pow, hcPowK, one_mul] at hvPow
      have hvExp (i : Fin 4) (h : ZMod b) :
          v i h = (g : K) ^ (i.val + 4 * (r * h.val)) := by
        simp only [v, u, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add, mul_assoc]
      rw [hvExp, hvExp, ← pow_mul, ← pow_mul] at hvPow
      have hgPow : g ^ ((j.val + 4 * (r * k.val)) * r) =
          g ^ ((i.val + 4 * (r * h.val)) * r) := Units.ext hvPow
      have hmod := pow_eq_pow_iff_modEq.mp hgPow
      rw [hgOrder, mul_comm r] at hmod
      have hmod := hmod.mul_right_cancel' hr.ne'
      have hijVal : j.val = i.val := by
        have hmod4 := hmod.of_mul_right b
        have hj := j.isLt
        have hi := i.isLt
        change (j.val + 4 * (r * k.val)) % 4 = (i.val + 4 * (r * h.val)) % 4 at hmod4
        omega
      have hji : j = i := Fin.ext hijVal
      subst j
      have hmod' := hmod.add_left_cancel' i.val
      have hmodB := Nat.ModEq.cancel_left_of_coprime hcop (hmod'.mul_left_cancel' (by decide))
      change k.val % b = h.val % b at hmodB
      rw [Nat.mod_eq_of_lt (ZMod.val_lt k), Nat.mod_eq_of_lt (ZMod.val_lt h)] at hmodB
      exact Prod.ext rfl (ZMod.val_injective b hmodB.symm)
    · rw [Nat.card_prod, Nat.card_fin, ← Fintype.card_eq_nat_card, ZMod.card,
        Projectivization.card_of_finrank_two F K hdim, hcard]

/-- The odd block size is coprime to the number of nonzero scalars. -/
theorem PaleyCanonical.coprime_card_sub_one_of_odd (F : Type*) [Field F] [Finite F]
    {b : ℕ} (hcard : Nat.card F + 1 = 4 * b)
    (hb : Odd b) : b.Coprime (Nat.card F - 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hd : b.gcd (Nat.card F - 1) ∣ Nat.card F + 1 := by
    rw [hcard]
    exact (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
  have hd₂ : b.gcd (Nat.card F - 1) ∣ 2 := by
    have hsub := Nat.dvd_sub hd (Nat.gcd_dvd_right b (Nat.card F - 1))
    have heq : Nat.card F + 1 - (Nat.card F - 1) = 2 := by omega
    rwa [heq] at hsub
  exact Nat.eq_one_of_dvd_coprimes hb.coprime_two_right (Nat.gcd_dvd_left _ _) hd₂

/-- Every nonzero vector has unique orbit coordinates and a unique nonzero base-field scalar. -/
private theorem PaleyCanonical.exists_four_orbits_with_scalars (F K : Type*) [Field F] [Field K] [Finite F] [Finite K] [Algebra F K]
    {b : ℕ} (hdim : Module.finrank F K = 2)
    (hcard : Nat.card F + 1 = 4 * b) (hcop : b.Coprime (Nat.card F - 1)) :
    ∃ (u : K) (v : Fin 4 → ZMod b → K) (_hv : ∀ i h, v i h ≠ 0),
      orderOf u = b ∧ u ^ b = 1 ∧ (∀ i h, v i (h + 1) = u * v i h) ∧
      ∃ e : ((Fin 4 × ZMod b) × Fˣ) ≃ {x : K // x ≠ 0},
        ∀ p, (e p : K) = p.2 • v p.1.1 p.1.2 := by
  classical
  obtain ⟨u, v, hv, horder, hpow, hshift, hbij⟩ := PaleyCanonical.exists_four_orbits F K hdim hcard hcop
  let f : ((Fin 4 × ZMod b) × Fˣ) → {x : K // x ≠ 0} :=
    fun p => ⟨p.2 • v p.1.1 p.1.2, by
      rw [Units.smul_def, Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero (algebraMap F K)).2 p.2.ne_zero) (hv p.1.1 p.1.2)⟩
  have hline (p : (Fin 4 × ZMod b) × Fˣ) :
      Projectivization.mk F (f p : K) (f p).property =
        Projectivization.mk F (v p.1.1 p.1.2) (hv p.1.1 p.1.2) :=
    (Projectivization.mk_eq_mk_iff F _ _ _ _).2 ⟨p.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, c⟩ ⟨q, d⟩ heq
      have hpq : p = q := hbij.injective <|
        (hline (p, c)).symm.trans ((congrArg (Projectivization.mk' F) heq).trans (hline (q, d)))
      subst q
      refine Prod.ext rfl (Units.ext ((algebraMap F K).injective ?_))
      have hcd := congrArg Subtype.val heq
      change c • v p.1 p.2 = d • v p.1 p.2 at hcd
      simp only [Units.smul_def, Algebra.smul_def] at hcd
      exact mul_right_cancel₀ (hv p.1 p.2) hcd
    · intro x
      obtain ⟨p, hp⟩ := hbij.surjective (Projectivization.mk' F x)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 hp.symm
      exact ⟨(p, c), Subtype.ext hc⟩
  exact ⟨u, v, hv, horder, hpow, hshift, Equiv.ofBijective f hf, fun _ => rfl⟩

/-- The signed area in the coordinates of an ordered basis of the quadratic extension. -/
private theorem PaleyCanonical.area_formula {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) (v w : K) :
    e.det ![v, w] = e.repr v 0 * e.repr w 1 - e.repr v 1 * e.repr w 0 := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, mul_comm]

private theorem PaleyCanonical.area_self {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) (v : K) : e.det ![v, v] = 0 := by
  simp [PaleyCanonical.area_formula, mul_comm]

private theorem PaleyCanonical.area_swap {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) (v w : K) :
    e.det ![w, v] = -e.det ![v, w] := by
  simp only [PaleyCanonical.area_formula]
  ring

private theorem PaleyCanonical.area_smul_right {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) (a : F) (v w : K) :
    e.det ![v, (a • w)] = a * e.det ![v, w] := by
  simp only [PaleyCanonical.area_formula, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

private theorem PaleyCanonical.area_sub_right {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) (v w z : K) :
    e.det ![v, (w - z)] = e.det ![v, w] - e.det ![v, z] := by
  simp only [PaleyCanonical.area_formula, map_sub, Finsupp.sub_apply]
  ring

private theorem PaleyCanonical.area_mul {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) (u v w : K) :
    e.det ![(u * v), (u * w)] = LinearMap.det (Algebra.lmul F K u) * e.det ![v, w] := by
  have hpair : ![u * v, u * w] = (Algebra.lmul F K u) ∘ ![v, w] := by
    funext i
    fin_cases i <;> rfl
  rw [hpair, e.det_comp]

private theorem PaleyCanonical.det_lmul_eq_one_of_pow_eq_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype F] {u : K} {b : ℕ} (hu0 : u ≠ 0)
    (hu : u ^ b = 1) (hcop : b.Coprime (Fintype.card F - 1)) :
    LinearMap.det (Algebra.lmul F K u) = 1 := by
  let d : K →* F := LinearMap.det.comp (Algebra.lmul F K).toMonoidHom
  change d u = 1
  have hd : d u ^ b = 1 := by rw [← map_pow, hu, map_one]
  have hd0 : d u ≠ 0 := by
    have h : d u * d u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
    intro hd0
    simp [hd0] at h
  have hfield : d u ^ (Fintype.card F - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one (d u) hd0
  have horder : orderOf (d u) ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd) (orderOf_dvd_of_pow_eq_one hfield)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp horder)

private theorem PaleyCanonical.area_mul_of_ne_zero_of_pow_eq_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype F] (e : Module.Basis (Fin 2) F K)
    {u : K} {b : ℕ} (hu0 : u ≠ 0) (hu : u ^ b = 1)
    (hcop : b.Coprime (Fintype.card F - 1)) (v w : K) :
    e.det ![(u * v), (u * w)] = e.det ![v, w] := by
  rw [PaleyCanonical.area_mul, PaleyCanonical.det_lmul_eq_one_of_pow_eq_one hu0 hu hcop, one_mul]

private theorem PaleyCanonical.area_mul_of_pow_eq_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype F] (e : Module.Basis (Fin 2) F K)
    {u : K} {b : ℕ} (hb : b ≠ 0) (hu : u ^ b = 1)
    (hcop : b.Coprime (Fintype.card F - 1)) (v w : K) :
    e.det ![(u * v), (u * w)] = e.det ![v, w] := by
  apply PaleyCanonical.area_mul_of_ne_zero_of_pow_eq_one e _ hu hcop
  intro hu0
  simp [hu0, zero_pow hb] at hu

private theorem PaleyCanonical.area_eq_zero_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) {v w : K} (hv : v ≠ 0) :
    e.det ![v, w] = 0 ↔ ∃ a : F, w = a • v := by
  constructor
  · intro h
    rw [PaleyCanonical.area_formula] at h
    have hcross := sub_eq_zero.mp h
    by_cases h0 : e.repr v 0 = 0
    · have h1 : e.repr v 1 ≠ 0 := by
        intro h1
        apply hv
        apply e.repr.injective
        ext i
        fin_cases i <;> simp [h0, h1]
      have hw0 : e.repr w 0 = 0 := (mul_eq_zero.mp (by simpa [h0] using hcross.symm)).resolve_left h1
      refine ⟨e.repr w 1 / e.repr v 1, e.repr.injective ?_⟩
      ext i
      fin_cases i
      · simp [h0, hw0]
      · simp [h1]
    · refine ⟨e.repr w 0 / e.repr v 0, e.repr.injective ?_⟩
      ext i
      fin_cases i
      · simp [h0]
      · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        simpa [mul_comm] using hcross
  · rintro ⟨a, rfl⟩
    rw [PaleyCanonical.area_smul_right, PaleyCanonical.area_self, mul_zero]

/-- Two independent first arguments give a coordinate system via their areas with `z`. -/
private theorem PaleyCanonical.area_pair_bijective {F K : Type*} [Field F] [Field K] [Algebra F K]
    (e : Module.Basis (Fin 2) F K) {v w : K} (h : e.det ![v, w] ≠ 0) :
    Function.Bijective (fun z => (e.det ![v, z], e.det ![w, z])) := by
  let f : K ≃ F × F := {
    toFun z := (e.det ![v, z], e.det ![w, z])
    invFun p := (e.det ![v, w])⁻¹ • (p.1 • w - p.2 • v)
    left_inv z := by
      apply e.repr.injective
      ext i
      simp only [map_smul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
      have hc : ∀ j : Fin 2, e.det ![v, z] * e.repr w j - e.det ![w, z] * e.repr v j =
          e.det ![v, w] * e.repr z j := by
        rw [Fin.forall_fin_two]
        constructor <;> simp only [PaleyCanonical.area_formula] <;> ring
      rw [hc i, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
    right_inv p := by
      apply Prod.ext
      · change e.det ![v, (e.det ![v, w])⁻¹ • (p.1 • w - p.2 • v)] = p.1
        simp only [PaleyCanonical.area_smul_right, PaleyCanonical.area_sub_right,
          PaleyCanonical.area_self, mul_zero, sub_zero]
        rw [mul_comm p.1, inv_mul_cancel_left₀ h]
      · change e.det ![w, (e.det ![v, w])⁻¹ • (p.1 • w - p.2 • v)] = p.2
        simp only [PaleyCanonical.area_smul_right, PaleyCanonical.area_sub_right,
          PaleyCanonical.area_self, mul_zero, zero_sub, PaleyCanonical.area_swap e v w, mul_neg,
          neg_neg]
        rw [mul_comm p.2, inv_mul_cancel_left₀ h]
  }
  exact f.bijective

/-- Off the diagonal the two determinant coordinates parameterize the full affine plane.
Quotienting nonzero vectors by scalars divides the sum by the nonzero number of units. -/
private theorem PaleyCanonical.off_diagonal {F V I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]
    (hF : ringChar F ≠ 2) (v : I → V)
    (e : (I × Fˣ) ≃ {x : V // x ≠ 0}) (he : ∀ p, (e p : V) = (p.2 : F) • v p.1)
    (L M : V →ₗ[F] F) (hLM : Function.Bijective (fun z => (L z, M z))) :
    ∑ i, quadraticChar F (L (v i)) * quadraticChar F (M (v i)) = 0 := by
  classical
  let f := fun z : V => quadraticChar F (L z) * quadraticChar F (M z)
  have hall : ∑ z, f z = 0 := by
    rw [Fintype.sum_equiv (Equiv.ofBijective _ hLM) f
      (fun y : F × F => quadraticChar F y.1 * quadraticChar F y.2) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, quadraticChar_sum_zero hF, mul_zero, Finset.sum_const_zero]
  have hscale (p : I × Fˣ) : f (e p : V) = f (v p.1) := by
    simp only [f, he, map_smul, smul_eq_mul, map_mul]
    have hc := quadraticChar_sq_one (F := F) p.2.ne_zero
    linear_combination (quadraticChar F (L (v p.1)) * quadraticChar F (M (v p.1))) * hc
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : V)] at hall
  have hz : f 0 = 0 := by simp [f]
  rw [hz, zero_add, ← e.sum_comp, Fintype.sum_prod_type] at hall
  simp_rw [show ∀ i c, f ((e (i,c) : {x : V // x ≠ 0}) : V) = f (v i) from fun i c => hscale (i,c)] at hall
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hall
  exact (mul_eq_zero.mp hall).resolve_left (by positivity)

/-- The skew conference matrix plus the identity is Hadamard over the integers. -/
private theorem PaleyCanonical.hadamard {F V I : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] [Fintype I] [DecidableEq I]
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (v : I → V) (e : (I × Fˣ) ≃ {x : V // x ≠ 0})
    (he : ∀ p, (e p : V) = (p.2 : F) • v p.1) (L : I → V →ₗ[F] F)
    (self : ∀ i, L i (v i) = 0) (apart : ∀ i j, i ≠ j → L i (v j) ≠ 0)
    (antisym : ∀ i j, L j (v i) = - L i (v j))
    (pair : ∀ i j, i ≠ j → Function.Bijective (fun z => (L i z, L j z))) :
    let H : Matrix I I ℤ := Matrix.of fun i j => if i = j then 1 else quadraticChar F (L i (v j))
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Matrix.transpose H = (Fintype.card I : Matrix I I ℤ) := by
  classical
  let C : Matrix I I ℤ := fun i j => quadraticChar F (L i (v j))
  have hc (i : I) : C i i = 0 := by simp [C, self]
  have hsign (i j : I) (h : i ≠ j) : C i j = 1 ∨ C i j = -1 := quadraticChar_dichotomy (apart i j h)
  have ht : Matrix.transpose C = -C := by
    ext i j
    change quadraticChar F (L j (v i)) = - quadraticChar F (L i (v j))
    rw [antisym i j, ← neg_one_mul (L i (v j)), map_mul, hneg, neg_one_mul]
  have hg : C * Matrix.transpose C = (Fintype.card I : Matrix I I ℤ) - 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases h : i = j
    · subst j
      have hrow (k : I) : C i k * Matrix.transpose C k i = 1 - (if k = i then 1 else 0) := by
        by_cases hk : k = i
        · simp [hk, hc]
        · rcases hsign i k (Ne.symm hk) with hh | hh <;> simp [Matrix.transpose_apply, hh, hk]
      simp_rw [hrow]
      simp [Finset.sum_sub_distrib, Matrix.natCast_apply]
    · simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.natCast_apply, Matrix.one_apply, if_neg h, sub_zero]
      exact
        (PaleyCanonical.off_diagonal hF v e he (L i) (L j) (pair i j h))
  dsimp only
  have heq : (Matrix.of fun i j => if i = j then (1 : ℤ) else quadraticChar F (L i (v j))) = C + 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h, C, self]
  constructor
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · exact Or.inl rfl
    · exact hsign i j h
  · rw [heq, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      hg, ht, Matrix.one_mul, Matrix.mul_one]
    abel

/-- The Paley matrix on four projective orbits is invariant under a simultaneous cyclic shift. -/
theorem PaleyCanonical.exists_shift (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K] [DecidableEq F] {b : ℕ} [NeZero b] (hdim : Module.finrank F K = 2)
    (hcard : Nat.card F + 1 = 4 * b) (hcop : b.Coprime (Nat.card F - 1))
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) :
    ∃ H : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℤ,
      (∀ p q, H p q = 1 ∨ H p q = -1) ∧
      H * Matrix.transpose H = (Fintype.card (Fin 4 × ZMod b) : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℤ) ∧
      ∀ i j x y, H (i, x + 1) (j, y + 1) = H (i, x) (j, y) := by
  classical
  obtain ⟨u, v, hv, _, hu, hshift, reps, hreps⟩ :=
    PaleyCanonical.exists_four_orbits_with_scalars F K hdim hcard hcop
  let e := Module.finBasisOfFinrankEq F K hdim
  let area (v w : K) := e.det ![v, w]
  let I := Fin 4 × ZMod b
  let r : I → K := fun p => v p.1 p.2
  have hr (p : I) : r p ≠ 0 := hv p.1 p.2
  have hscale (p : I × Fˣ) : (reps p : K) = (p.2 : F) • r p.1 := by
    simpa only [Units.smul_def] using hreps p
  let L (p : I) : K →ₗ[F] F :=
    { toFun := area (r p)
      map_add' := fun x y => by
        simp only [area, PaleyCanonical.area_formula, map_add, Finsupp.add_apply]
        ring
      map_smul' := fun a z => by
        simpa only [RingHom.id_apply, smul_eq_mul] using PaleyCanonical.area_smul_right e a (r p) z }
  have hne (p q : I) (hpq : p ≠ q) : area (r p) (r q) ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := (PaleyCanonical.area_eq_zero_iff e (hr p)).1 hz
    have ha0 : a ≠ 0 := by
      intro h
      exact hr q (by simpa [h] using ha)
    let c : Fˣ := Units.mk0 a ha0
    have heq : reps (q, 1) = reps (p, c) := by
      apply Subtype.ext
      simpa only [hscale, Units.val_one, one_smul, c, Units.val_mk0] using ha
    exact hpq (congrArg Prod.fst (reps.injective heq)).symm
  let H : Matrix I I ℤ := Matrix.of fun p q => if p = q then 1 else quadraticChar F (L p (r q))
  have hh : (∀ p q, H p q = 1 ∨ H p q = -1) ∧ H * Matrix.transpose H = (Fintype.card I : Matrix I I ℤ) :=
    PaleyCanonical.hadamard hF hneg r reps hscale L (fun p => PaleyCanonical.area_self e (r p)) hne
      (fun p q => PaleyCanonical.area_swap e (r p) (r q)) (fun p q hpq => PaleyCanonical.area_pair_bijective e (hne p q hpq))
  refine ⟨H, hh.1, hh.2, ?_⟩
  intro i j x y
  have hdiag : ((i, x + 1) : I) = (j, y + 1) ↔ (i, x) = (j, y) := by
    simp only [Prod.mk.injEq, add_right_cancel_iff]
  have harea : area (v i (x + 1)) (v j (y + 1)) = area (v i x) (v j y) := by
    rw [hshift, hshift]
    exact PaleyCanonical.area_mul_of_pow_eq_one e (NeZero.ne b) hu
      (by simpa only [Fintype.card_eq_nat_card] using hcop) (v i x) (v j y)
  change (if ((i, x + 1) : I) = (j, y + 1) then 1
      else quadraticChar F (area (v i (x + 1)) (v j (y + 1)))) =
    if ((i, x) : I) = (j, y) then 1 else quadraticChar F (area (v i x) (v j y))
  simp only [hdiag, harea]
end

section
namespace PaleyBlockCast
open Matrix

theorem develop {b : ℕ} [NeZero b] (H : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℤ)
    (hsign : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (Fintype.card (Fin 4 × ZMod b) : Matrix _ _ ℤ))
    (hshift : ∀ i j x y, H (i,x+1) (j,y+1) = H (i,x) (j,y)) :
    ∃ B : Fin 4 → Fin 4 → ZMod b → ℝ, (∀ i j z, B i j z = 1 ∨ B i j z = -1) ∧
      let M : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℝ := fun x y => B x.1 y.1 (x.2 - y.2)
      M * Mᵀ = (4 * (b : ℝ)) • 1 := by
  classical
  have trans (i j : Fin 4) (x y : ZMod b) (m : ℕ) :
      H (i, x + (m : ZMod b)) (j, y + (m : ZMod b)) = H (i,x) (j,y) := by
    induction m with
    | zero => simp
    | succ m ih => simpa only [Nat.cast_succ, ← add_assoc] using
        (hshift i j (x + (m : ZMod b)) (y + (m : ZMod b))).trans ih
  have diff (i j : Fin 4) (x y : ZMod b) : H (i,x-y) (j,0) = H (i,x) (j,y) := by
    simpa [sub_eq_add_neg] using trans i j x y (-y).val
  refine ⟨fun i j z => (H (i,z) (j,0) : ℝ), ?_, ?_⟩
  · intro i j z
    rcases hsign (i,z) (j,0) with h | h <;> simp [h]
  · let M : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℝ := H.map (Int.castRingHom ℝ)
    have heq : (Matrix.of fun (x y : Fin 4 × ZMod b) => (H (x.1, x.2-y.2) (y.1,0) : ℝ)) = M := by
      ext x y
      simp [M, diff]
    refine (congrArg (fun A : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℝ => A * Aᵀ) heq).trans ?_
    let φ : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℤ →+* Matrix _ _ ℝ := (Int.castRingHom ℝ).mapMatrix
    have hg : M * Mᵀ = (Fintype.card (Fin 4 × ZMod b) : Matrix _ _ ℝ) := by
      change φ H * φ Hᵀ = _
      simpa only [map_mul, map_natCast] using congrArg φ hgram
    rw [hg, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ext i j
    by_cases h : i = j <;> simp [Matrix.natCast_apply, h]

end PaleyBlockCast
end

section
/-! Prime-power Paley arrays and three infinite Hadamard families. -/

namespace PaleyPrimePowers
open Matrix

theorem blocks {b : ℕ} [NeZero b] (hb : Odd b) (hq : IsPrimePow (4 * b - 1)) :
    ∃ B : Fin 4 → Fin 4 → ZMod b → ℝ, (∀ i j z, B i j z = 1 ∨ B i j z = -1) ∧
      let M : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℝ := fun x y => B x.1 y.1 (x.2 - y.2)
      M * Mᵀ = (4 * (b : ℝ)) • 1 := by
  classical
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff _).1 hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r
  let K := FiniteField.Extension F p 2
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype K := Fintype.ofFinite K
  have hb0 := NeZero.ne b
  have hc : Nat.card F + 1 = 4 * b := by
    rw [GaloisField.card p r hr.ne', hpr]; omega
  have hc' : Fintype.card F % 4 = 3 := by rw [Fintype.card_eq_nat_card]; omega
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_iff_char_two.mp h
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_three_mod_four hc']
  obtain ⟨H, hs, hg, ht⟩ := PaleyCanonical.exists_shift F K
    (FiniteField.finrank_extension F p 2) hc (PaleyCanonical.coprime_card_sub_one_of_odd F hc hb) hF hneg
  exact PaleyBlockCast.develop H hs hg ht

/-- The three T-sequences and the projective Paley array give the three infinite families of §4. -/
theorem seed_orders {a b : ℕ} [NeZero a] [NeZero b] (ha : a = 3 ∨ a = 5 ∨ a = 7)
    (hb : Odd b) (hq : IsPrimePow (4 * b - 1)) : ∃ M, Hadamard.IsHadamard' (n := 4 * (a * b)) M := by
  obtain ⟨T, ts, tg⟩ := TernaryCanonical.seeds ha
  obtain ⟨B, bs, bg⟩ := blocks hb hq
  have h := HadProductCanonical.circulant_product T B ts tg bs (by simpa only [ZMod.card] using bg)
  rw [Fintype.card_fin, ZMod.card] at h
  exact h

end PaleyPrimePowers
end

/-! Two structure-existence questions left by Seberry–Yamada multiplication. -/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H1_R2
open Matrix

/-- Produce four disjoint ternary circulants at the odd input orders outside the certified seeds. -/
def H1 : Prop :=
  ∀ (a : ℕ) [NeZero a], Odd a → 1 < a → a ≠ 3 → a ≠ 5 → a ≠ 7 →
    (∃ M, Hadamard.IsHadamard' (n := 4 * a) M) →
    ∃ T : Fin 4 → Fin a → ℝ,
      (∀ x, ∃ i, (T i x = 1 ∨ T i x = -1) ∧ ∀ k ≠ i, T k x = 0) ∧
      ∑ i, circulant (T i) * (circulant (T i))ᵀ = (Fintype.card (Fin a) : ℝ) • 1

/-- Produce a four-by-four array of circulant blocks outside the Paley prime-power family. -/
def H2 : Prop :=
  ∀ (b : ℕ) [NeZero b], Odd b → 1 < b → ¬ IsPrimePow (4 * b - 1) →
    (∃ M, Hadamard.IsHadamard' (n := 4 * b) M) →
    ∃ B : Fin 4 → Fin 4 → ZMod b → ℝ, (∀ i j x, B i j x = 1 ∨ B i j x = -1) ∧
      let N : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℝ := fun x y => B x.1 y.1 (x.2 - y.2)
      N * Nᵀ = (4 * (b : ℝ)) • 1

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2.H1 := by
  intro tmat blocks a b oa ob ha hb
  by_cases h1 : a = 1
  · subst a
    rw [one_mul]
    exact hb
  by_cases h2 : b = 1
  · subst b
    rw [mul_one]
    exact ha
  have a0 : a ≠ 0 := by obtain ⟨u, hu⟩ := oa; omega
  have b0 : b ≠ 0 := by obtain ⟨u, hu⟩ := ob; omega
  let _ : NeZero a := ⟨a0⟩
  let _ : NeZero b := ⟨b0⟩
  obtain ⟨T, ts, tg⟩ : ∃ T : Fin 4 → Fin a → ℝ,
      (∀ x, ∃ i, (T i x = 1 ∨ T i x = -1) ∧ ∀ k ≠ i, T k x = 0) ∧
      ∑ i, circulant (T i) * (circulant (T i))ᵀ = (Fintype.card (Fin a) : ℝ) • 1 := by
    by_cases small : a = 3 ∨ a = 5 ∨ a = 7
    · exact TernaryCanonical.seeds small
    · push Not at small
      exact tmat a oa (by omega) small.1 small.2.1 small.2.2 ha
  obtain ⟨B, bs, bg⟩ : ∃ B : Fin 4 → Fin 4 → ZMod b → ℝ,
      (∀ i j x, B i j x = 1 ∨ B i j x = -1) ∧
      let N : Matrix (Fin 4 × ZMod b) (Fin 4 × ZMod b) ℝ := fun x y => B x.1 y.1 (x.2 - y.2)
      N * Nᵀ = (4 * (b : ℝ)) • 1 := by
    by_cases q : IsPrimePow (4 * b - 1)
    · exact PaleyPrimePowers.blocks ob q
    · exact blocks b ob (by omega) q hb
  have prod := HadProductCanonical.circulant_product T B ts tg bs (by simpa only [ZMod.card] using bg)
  rw [Fintype.card_fin, ZMod.card] at prod
  exact prod

end OMA.R_Hadamard_HadamardConjecture_R2_H1_R2
