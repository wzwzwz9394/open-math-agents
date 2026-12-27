import OMAStatements.S_mo_191982

/-!
# Disproof of MO 191982: Infinite-dimensional GKM Lie algebras without finite-codim subalgebras

We refute the universal statement that every infinite-dimensional nondegenerate generalized
Kac-Moody (Borcherds) Lie algebra contains a proper subalgebra of finite codimension.

Counterexample: the rank-2 symmetric Borcherds matrix `A₀ = [[-2, -1], [-1, -2]]` (`det A₀ = 3`).
1. **Weisfeiler–Razmyslov identity**: any Lie algebra `L` over `ℝ` with a Lie subalgebra `L₀` of
   finite codimension `d` satisfies `altBracket ((d + 1)^2) x y ∈ coreIdeal L₀`, where
   `coreIdeal L₀ = ⋂ k, L_k` is a Lie ideal contained in `L₀`. Thus any simple Lie algebra with
   a proper subalgebra of codimension `d` satisfies `altBracket ((d + 1)^2) = 0` identically.
2. **Simplicity of `GKMAlgebra A₀`**: via simultaneous `ad(h_0), ad(h_1)` weight spaces and the
   elementary triangular decomposition `n₋ + h + n₊ = ⊤`, `gkmRadical A₀ ⊓ cartanSubspace A₀ = ⊥`
   and every nonzero ideal of `GKMAlgebra A₀` meets `h`, hence equals `⊤`.
3. **Verma module & forest-bijection positive-definite Shapovalov form**: we construct an explicit
   representation `ρ : TildeGKM A₀ → End(T)` on `T = List (Fin 2) →₀ ℝ` (highest weight `(-1, -1)`)
   and prove `k! * B(u, v) = ∑ F, w(F) N(u, F) N(v, F)` over labeled colored parent maps on `Fin k`,
   yielding strict positive definiteness of `B` on every homogeneous degree `T_k`.
4. **Nonvanishing of `altBracket M` in `GKMAlgebra A₀`**: for every `M ≥ 1`, evaluating `ρ` on
   `altBracket M (fun r => (ad e_0)^[r+1] e_1) e_1` applied to `1 ∈ T` produces coefficient `±1`
   on the word `0^M 1 0^{M-1} 1 … 0^1 1 1`. Positive definiteness of `B` lowers this to a nonzero
   Cartan element, proving the alternating bracket lies outside `gkmRadical A₀` (hence is nonzero
   in `GKMAlgebra A₀`). This simultaneously proves `GKMAlgebra A₀` is infinite-dimensional and
   has no proper subalgebra of finite codimension.
-/

namespace Mo191982

open OMA.S_mo_191982

/-! ### Part 1: Iterated adjoint brackets and the Weisfeiler–Razmyslov identity -/

section Weisfeiler

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private def iterAd : {M : ℕ} → (Fin M → L) → L → L
  | 0, _, y => y
  | _ + 1, x, y => ⁅x 0, iterAd (fun i => x i.succ) y⁆

omit [LieAlgebra ℝ L] in
private lemma iterAd_update_add : ∀ {M : ℕ} (x : Fin M → L) (i : Fin M) (a b y : L),
    iterAd (Function.update x i (a + b)) y =
      iterAd (Function.update x i a) y + iterAd (Function.update x i b) y
  | 0, _, i, _, _, _ => Fin.elim0 i
  | _ + 1, x, i, a, b, y => by
    refine Fin.cases ?_ ?_ i
    · simp only [iterAd, Function.update_self, add_lie]
      have hfun : ∀ c : L, (fun j : Fin _ => Function.update x 0 c j.succ) =
          (fun j => x j.succ) := fun c =>
        funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [hfun, hfun, hfun]
    · intro j
      have h0 : (0 : Fin (_ + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [iterAd, Function.update_of_ne h0]
      have hupd : ∀ c : L, (fun k => Function.update x j.succ c k.succ) =
          Function.update (fun k => x k.succ) j c := by
        intro c; funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_injective _ |>.ne hk)]
      rw [hupd, hupd, hupd, iterAd_update_add, lie_add]

private lemma iterAd_update_smul : ∀ {M : ℕ} (x : Fin M → L) (i : Fin M) (r : ℝ) (a y : L),
    iterAd (Function.update x i (r • a)) y = r • iterAd (Function.update x i a) y
  | 0, _, i, _, _, _ => Fin.elim0 i
  | _ + 1, x, i, r, a, y => by
    refine Fin.cases ?_ ?_ i
    · simp only [iterAd, Function.update_self, smul_lie]
      have hfun : (fun j : Fin _ => Function.update x 0 (r • a) j.succ) =
          (fun j : Fin _ => Function.update x 0 a j.succ) := by
        funext j; simp
      rw [hfun]
    · intro j
      have h0 : (0 : Fin (_ + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [iterAd, Function.update_of_ne h0]
      have hupd : ∀ c : L, (fun k => Function.update x j.succ c k.succ) =
          Function.update (fun k => x k.succ) j c := by
        intro c; funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_injective _ |>.ne hk)]
      rw [hupd, hupd, iterAd_update_smul, lie_smul]

private lemma iterAd_update_zero : ∀ {M : ℕ} (x : Fin M → L) (i : Fin M) (y : L),
    iterAd (Function.update x i 0) y = 0 := by
  intro M x i y
  have h := iterAd_update_smul x i (0 : ℝ) 0 y
  simpa using h

omit [LieAlgebra ℝ L] in
private lemma lie_iterAd : ∀ {M : ℕ} (z : L) (x : Fin M → L) (y : L),
    ⁅z, iterAd x y⁆ =
      (∑ i : Fin M, iterAd (Function.update x i ⁅z, x i⁆) y) + iterAd x ⁅z, y⁆
  | 0, z, _, y => by simp [iterAd]
  | _ + 1, z, x, y => by
    have h0 : iterAd (Function.update x 0 ⁅z, x 0⁆) y =
        ⁅⁅z, x 0⁆, iterAd (fun i => x i.succ) y⁆ := by
      simp only [iterAd, Function.update_self]
      have hfun : (fun j : Fin _ => Function.update x 0 ⁅z, x 0⁆ j.succ) =
          (fun j => x j.succ) := funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [hfun]
    have hsucc : ∀ j : Fin _,
        iterAd (Function.update x j.succ ⁅z, x j.succ⁆) y =
        ⁅x 0, iterAd (Function.update (fun i => x i.succ) j ⁅z, x j.succ⁆) y⁆ := by
      intro j
      simp only [iterAd, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have hfun : (fun k : Fin _ => Function.update x j.succ ⁅z, x j.succ⁆ k.succ) =
          Function.update (fun i => x i.succ) j ⁅z, x j.succ⁆ := by
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_injective _ |>.ne hk)]
      rw [hfun]
    rw [iterAd, leibniz_lie, lie_iterAd z (fun i => x i.succ) y, Fin.sum_univ_succ,
      h0, lie_add, lie_sum]
    simp_rw [hsucc]
    abel

private lemma iterAd_map {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']
    (f : L →ₗ⁅ℝ⁆ L') : ∀ {M : ℕ} (x : Fin M → L) (y : L),
    f (iterAd x y) = iterAd (fun i => f (x i)) (f y)
  | 0, _, y => rfl
  | _ + 1, x, y => by rw [iterAd, iterAd, LieHom.map_lie, iterAd_map f]

private noncomputable def altBracket {M : ℕ} (x : Fin M → L) (y : L) : L :=
  ∑ σ : Equiv.Perm (Fin M), (Equiv.Perm.sign σ : ℝ) • iterAd (fun i => x (σ i)) y

private lemma altBracket_map {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']
    (f : L →ₗ⁅ℝ⁆ L') {M : ℕ} (x : Fin M → L) (y : L) :
    f (altBracket x y) = altBracket (fun i => f (x i)) (f y) := by
  simp only [altBracket, map_sum, map_smul, iterAd_map]

private lemma altBracket_eq_zero_of_eq {M : ℕ} {x : Fin M → L} {i j : Fin M}
    (hij : i ≠ j) (hx : x i = x j) (y : L) : altBracket x y = 0 := by
  let τ : Equiv.Perm (Fin M) := Equiv.swap i j
  have hsign : (Equiv.Perm.sign τ : ℝ) = -1 := by
    simp [τ, Equiv.Perm.sign_swap hij]
  have hneg : altBracket x y = -altBracket x y := by
    unfold altBracket
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    have hfun : (fun k => x ((τ * σ) k)) = (fun k => x (σ k)) := by
      funext k
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ]
      by_cases h1 : σ k = i
      · rw [h1, Equiv.swap_apply_left, hx]
      · by_cases h2 : σ k = j
        · rw [h2, Equiv.swap_apply_right, hx]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp only [Equiv.coe_mulLeft]
    rw [hfun, map_mul, Units.val_mul, Int.cast_mul, hsign, neg_one_mul, neg_smul]
  have h2 : (2 : ℝ) • altBracket x y = 0 := by
    rw [two_smul]
    nth_rw 1 [hneg]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma altBracket_update_add {M : ℕ} (x : Fin M → L) (i : Fin M) (a b y : L) :
    altBracket (Function.update x i (a + b)) y =
      altBracket (Function.update x i a) y + altBracket (Function.update x i b) y := by
  unfold altBracket
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hupd : ∀ c : L, (fun k => Function.update x i c (σ k)) =
      Function.update (fun k => x (σ k)) (σ.symm i) c := by
    intro c; funext k
    by_cases hk : k = σ.symm i
    · subst hk; simp
    · have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [Function.update_of_ne hk, Function.update_of_ne hne]
  rw [hupd, hupd, hupd, iterAd_update_add, smul_add]

private lemma altBracket_update_smul {M : ℕ} (x : Fin M → L) (i : Fin M) (r : ℝ) (a y : L) :
    altBracket (Function.update x i (r • a)) y = r • altBracket (Function.update x i a) y := by
  unfold altBracket
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hupd : ∀ c : L, (fun k => Function.update x i c (σ k)) =
      Function.update (fun k => x (σ k)) (σ.symm i) c := by
    intro c; funext k
    by_cases hk : k = σ.symm i
    · subst hk; simp
    · have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [Function.update_of_ne hk, Function.update_of_ne hne]
  rw [hupd, hupd, iterAd_update_smul, smul_comm]

private lemma altBracket_update_zero {M : ℕ} (x : Fin M → L) (i : Fin M) (y : L) :
    altBracket (Function.update x i 0) y = 0 := by
  have h := altBracket_update_smul x i (0 : ℝ) 0 y
  simpa using h

private lemma altBracket_update_sum {M : ℕ} {ι : Type*} (s : Finset ι) (x : Fin M → L)
    (i : Fin M) (f : ι → L) (y : L) :
    altBracket (Function.update x i (∑ a ∈ s, f a)) y =
      ∑ a ∈ s, altBracket (Function.update x i (f a)) y := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [altBracket_update_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, altBracket_update_add, ih, Finset.sum_insert ha]

private lemma lie_altBracket {M : ℕ} (z : L) (x : Fin M → L) (y : L) :
    ⁅z, altBracket x y⁆ =
      (∑ i : Fin M, altBracket (Function.update x i ⁅z, x i⁆) y) + altBracket x ⁅z, y⁆ := by
  unfold altBracket
  rw [lie_sum]
  simp_rw [lie_smul, lie_iterAd, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hreindex : ∀ σ : Equiv.Perm (Fin M),
      ∑ i : Fin M, (Equiv.Perm.sign σ : ℝ) •
        iterAd (Function.update (fun k => x (σ k)) i ⁅z, x (σ i)⁆) y =
      ∑ j : Fin M, (Equiv.Perm.sign σ : ℝ) •
        iterAd (fun k => Function.update x j ⁅z, x j⁆ (σ k)) y := by
    intro σ
    rw [← Equiv.sum_comp σ.symm]
    apply Finset.sum_congr rfl
    intro j _
    congr 1; congr 1; funext k
    by_cases hk : k = σ.symm j
    · subst hk; simp
    · have hne : σ k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
      simp [Function.update_of_ne hk, Function.update_of_ne hne]
  rw [Finset.sum_comm]
  simp_rw [hreindex]
  rw [Finset.sum_comm]

private def filtNat (L₀ : LieSubalgebra ℝ L) : ℕ → Submodule ℝ L
  | 0 => L₀.toSubmodule
  | k + 1 =>
    { carrier := {x | x ∈ filtNat L₀ k ∧ ∀ y : L, ⁅y, x⁆ ∈ filtNat L₀ k}
      add_mem' := fun hx hy => ⟨(filtNat L₀ k).add_mem hx.1 hy.1, fun z => by
        rw [lie_add]; exact (filtNat L₀ k).add_mem (hx.2 z) (hy.2 z)⟩
      zero_mem' := ⟨(filtNat L₀ k).zero_mem, fun z => by
        rw [lie_zero]; exact (filtNat L₀ k).zero_mem⟩
      smul_mem' := fun r _ hx => ⟨(filtNat L₀ k).smul_mem r hx.1, fun z => by
        rw [lie_smul]; exact (filtNat L₀ k).smul_mem r (hx.2 z)⟩ }

private def filt (L₀ : LieSubalgebra ℝ L) : ℤ → Submodule ℝ L
  | Int.ofNat k => filtNat L₀ k
  | Int.negSucc _ => ⊤

private lemma filtNat_succ_le (L₀ : LieSubalgebra ℝ L) (k : ℕ) :
    filtNat L₀ (k + 1) ≤ filtNat L₀ k := fun _ hx => hx.1

private lemma filtNat_anti (L₀ : LieSubalgebra ℝ L) {a b : ℕ} (h : a ≤ b) :
    filtNat L₀ b ≤ filtNat L₀ a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (filtNat_succ_le L₀ _) ih

private lemma filt_anti (L₀ : LieSubalgebra ℝ L) {a b : ℤ} (h : a ≤ b) :
    filt L₀ b ≤ filt L₀ a := by
  cases a with
  | negSucc n => exact le_top
  | ofNat n =>
    cases b with
    | negSucc m =>
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h
      omega
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast] at h
      exact filtNat_anti L₀ (by omega)

private lemma lie_mem_filtNat (L₀ : LieSubalgebra ℝ L) :
    ∀ (s : ℕ) (a b : ℕ), a + b = s → ∀ {x y : L},
      x ∈ filtNat L₀ a → y ∈ filtNat L₀ b → ⁅x, y⁆ ∈ filtNat L₀ s := by
  intro s
  induction s with
  | zero =>
    intro a b hab x y hx hy
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact L₀.lie_mem hx hy
  | succ s ih =>
    intro a b hab x y hx hy
    have h0 : ⁅x, y⁆ ∈ filtNat L₀ s := by
      rcases a with _ | a
      · have hb : b = s + 1 := by omega
        subst hb
        exact ih 0 s (by omega) hx hy.1
      · exact ih a b (by omega) hx.1 hy
    refine ⟨h0, fun z => ?_⟩
    rw [leibniz_lie]
    have h1 : ⁅⁅z, x⁆, y⁆ ∈ filtNat L₀ s := by
      rcases a with _ | a
      · have hb : b = s + 1 := by omega
        subst hb
        exact hy.2 ⁅z, x⁆
      · exact ih a b (by omega) (hx.2 z) hy
    have h2 : ⁅x, ⁅z, y⁆⁆ ∈ filtNat L₀ s := by
      rcases b with _ | b
      · have ha : a = s + 1 := by omega
        subst ha
        rw [← lie_skew]
        exact (filtNat L₀ s).neg_mem (hx.2 ⁅z, y⁆)
      · exact ih a b (by omega) hx (hy.2 z)
    exact (filtNat L₀ s).add_mem h1 h2

private lemma lie_mem_filt (L₀ : LieSubalgebra ℝ L) (a b : ℤ) {x y : L}
    (hx : x ∈ filt L₀ a) (hy : y ∈ filt L₀ b) : ⁅x, y⁆ ∈ filt L₀ (a + b) := by
  by_cases hab : a + b < 0
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, a + b = Int.negSucc k :=
      ⟨(-(a + b) - 1).toNat, by omega⟩
    rw [hk]; trivial
  · have hnn : 0 ≤ a + b := not_lt.mp hab
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        change ⁅x, y⁆ ∈ filtNat L₀ (m + n)
        exact lie_mem_filtNat L₀ (m + n) m n rfl hx hy
      | negSucc n =>
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hnn
        have hm : 1 ≤ m := by omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hstep : ⁅x, y⁆ ∈ filtNat L₀ m' := by
          rw [← lie_skew]
          exact (filtNat L₀ m').neg_mem (hx.2 y)
        have hle : Int.ofNat (m' + 1) + Int.negSucc n ≤ Int.ofNat m' := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        exact filt_anti L₀ hle hstep
    | negSucc m =>
      cases b with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hnn
        have hn : 1 ≤ n := by omega
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hstep : ⁅x, y⁆ ∈ filtNat L₀ n' := hy.2 x
        have hle : Int.negSucc m + Int.ofNat (n' + 1) ≤ Int.ofNat n' := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        exact filt_anti L₀ hle hstep
      | negSucc n =>
        simp only [Int.negSucc_eq] at hnn
        omega

private lemma iterAd_mem_filt (L₀ : LieSubalgebra ℝ L) :
    ∀ {M : ℕ} (x : Fin M → L) (deg : Fin M → ℤ) (y : L) (dy : ℤ),
      (∀ i, x i ∈ filt L₀ (deg i)) → y ∈ filt L₀ dy →
      iterAd x y ∈ filt L₀ ((∑ i : Fin M, deg i) + dy) := by
  intro M
  induction M with
  | zero =>
    intro _ _ y dy _ hy
    rw [iterAd, Fin.sum_univ_zero, zero_add]
    exact hy
  | succ M ih =>
    intro x deg y dy hx hy
    rw [iterAd, Fin.sum_univ_succ]
    have htail := ih (fun i => x i.succ) (fun i => deg i.succ) y dy (fun i => hx i.succ) hy
    have h := lie_mem_filt L₀ (deg 0) _ (hx 0) htail
    have heq : deg 0 + ((∑ i : Fin M, deg i.succ) + dy) =
        (deg 0 + ∑ i : Fin M, deg i.succ) + dy := by
      ring
    rwa [heq] at h

private def coreIdeal (L₀ : LieSubalgebra ℝ L) : LieIdeal ℝ L where
  carrier := ⋂ k : ℕ, (filtNat L₀ k : Set L)
  add_mem' := fun hx hy => Set.mem_iInter.mpr fun k =>
    (filtNat L₀ k).add_mem (Set.mem_iInter.mp hx k) (Set.mem_iInter.mp hy k)
  zero_mem' := Set.mem_iInter.mpr fun k => (filtNat L₀ k).zero_mem
  smul_mem' := fun r _ hx => Set.mem_iInter.mpr fun k =>
    (filtNat L₀ k).smul_mem r (Set.mem_iInter.mp hx k)
  lie_mem := fun {z _} hx => Set.mem_iInter.mpr fun k =>
    (Set.mem_iInter.mp hx (k + 1)).2 z

private lemma coreIdeal_le (L₀ : LieSubalgebra ℝ L) :
    (coreIdeal L₀).toSubmodule ≤ L₀.toSubmodule := fun _ hx => Set.mem_iInter.mp hx 0

private lemma altBracket_mem_coreIdeal_of_mem_L0 {M : ℕ} (L₀ : LieSubalgebra ℝ L)
    (h0 : ∀ (x : Fin M → L) (y : L), altBracket x y ∈ L₀.toSubmodule)
    (x : Fin M → L) (y : L) : altBracket x y ∈ coreIdeal L₀ := by
  have hk : ∀ k : ℕ, ∀ (x : Fin M → L) (y : L), altBracket x y ∈ filtNat L₀ k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro x y
      refine ⟨ih x y, fun z => ?_⟩
      rw [lie_altBracket]
      exact (filtNat L₀ k).add_mem
        ((filtNat L₀ k).sum_mem fun i _ => ih _ _) (ih _ _)
  exact Set.mem_iInter.mpr fun k => hk k x y

private noncomputable def submoduleFinBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] :
    Module.Basis (Fin (Module.finrank ℝ S)) ℝ S :=
  Module.finBasis ℝ S

private lemma altBracket_mem_L0_of_finiteCodim (L₀ : LieSubalgebra ℝ L)
    [FiniteDimensional ℝ (L ⧸ L₀.toSubmodule)]
    (x : Fin ((Module.finrank ℝ (L ⧸ L₀.toSubmodule) + 1) ^ 2) → L) (y : L) :
    altBracket x y ∈ L₀.toSubmodule := by
  classical
  let d : ℕ := Module.finrank ℝ (L ⧸ L₀.toSubmodule)
  let M : ℕ := (d + 1) ^ 2
  let Q := L ⧸ L₀.toSubmodule
  let bQ : Module.Basis (Fin d) ℝ Q := Module.finBasis ℝ Q
  have ha_ex : ∀ i : Fin d, ∃ a : L, Submodule.Quotient.mk a = bQ i :=
    fun i => Submodule.Quotient.mk_surjective _ (bQ i)
  let a : Fin d → L := fun i => Classical.choose (ha_ex i)
  have ha_spec : ∀ i : Fin d, Submodule.Quotient.mk (a i) = bQ i :=
    fun i => Classical.choose_spec (ha_ex i)
  -- Linear map L₀ → End(Q) with kernel = filtNat L₀ 1
  let adQ : L₀.toSubmodule →ₗ[ℝ] (Q →ₗ[ℝ] Q) :=
    { toFun := fun v => Submodule.liftQ L₀.toSubmodule
        ((L₀.toSubmodule.mkQ).comp (LieAlgebra.ad ℝ L v.1)) (by
          intro z hz
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            LieAlgebra.ad_apply]
          rw [Submodule.Quotient.mk_eq_zero]
          exact L₀.lie_mem v.2 hz)
      map_add' := fun v w => by
        ext q; simp
      map_smul' := fun r v => by
        ext q; simp }
  have hker_adQ : ∀ v : L₀.toSubmodule, v ∈ LinearMap.ker adQ → v.1 ∈ filtNat L₀ 1 := by
    intro v hv
    refine ⟨v.2, fun z => ?_⟩
    have hz : adQ v (Submodule.Quotient.mk z) = 0 := by
      rw [LinearMap.mem_ker.mp hv]; rfl
    dsimp only [adQ, LinearMap.coe_mk, AddHom.coe_mk] at hz
    rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      LieAlgebra.ad_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [← lie_skew]
    exact L₀.toSubmodule.neg_mem hz
  have : FiniteDimensional ℝ (LinearMap.range adQ) := inferInstance
  let s : ℕ := Module.finrank ℝ (LinearMap.range adQ)
  have hs_le : s ≤ d ^ 2 := by
    have h1 : s ≤ Module.finrank ℝ (Q →ₗ[ℝ] Q) := Submodule.finrank_le (LinearMap.range adQ)
    have h2 : Module.finrank ℝ (Q →ₗ[ℝ] Q) = d * d := Module.finrank_linearMap ℝ ℝ Q Q
    rw [h2, ← sq] at h1
    exact h1
  let bR : Module.Basis (Fin s) ℝ (LinearMap.range adQ) := submoduleFinBasis (LinearMap.range adQ)
  have hb_ex : ∀ j : Fin s, ∃ v : L₀.toSubmodule, adQ v = (bR j).1 := fun j => (bR j).2
  let b : Fin s → L₀.toSubmodule := fun j => Classical.choose (hb_ex j)
  have hb_spec : ∀ j : Fin s, adQ (b j) = (bR j).1 := fun j => Classical.choose_spec (hb_ex j)
  -- Decomposition of any vector in L into span(a) + span(b) + filtNat L₀ 1
  have hdecomp : ∀ v : L, ∃ (α : Fin d → ℝ) (β : Fin s → ℝ) (u : L),
      u ∈ filtNat L₀ 1 ∧
      v = (∑ i : Fin d, α i • a i) + (∑ j : Fin s, β j • (b j).1) + u := by
    intro v
    let α : Fin d → ℝ := fun i => bQ.repr (Submodule.Quotient.mk v) i
    let z : L := v - ∑ i : Fin d, α i • a i
    have hz : z ∈ L₀.toSubmodule := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change L₀.toSubmodule.mkQ (v - ∑ i : Fin d, α i • a i) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, Submodule.mkQ_apply, ha_spec]
      rw [bQ.sum_repr (Submodule.Quotient.mk v), sub_self]
    let z' : L₀.toSubmodule := ⟨z, hz⟩
    let r_z : LinearMap.range adQ := ⟨adQ z', LinearMap.mem_range_self adQ z'⟩
    let β : Fin s → ℝ := fun j => bR.repr r_z j
    let u' : L₀.toSubmodule := z' - ∑ j : Fin s, β j • b j
    have hu' : u' ∈ LinearMap.ker adQ := by
      rw [LinearMap.mem_ker, map_sub, map_sum]
      simp_rw [map_smul, hb_spec]
      have hsum : (∑ j : Fin s, β j • (bR j).1) = r_z.1 := by
        have := congrArg Subtype.val (bR.sum_repr r_z)
        simpa only [Submodule.coe_sum, SetLike.val_smul, β] using this
      rw [hsum, sub_self]
    refine ⟨α, β, u'.1, hker_adQ u' hu', ?_⟩
    have hu_eq : u'.1 = z - ∑ j : Fin s, β j • (b j).1 := by
      simp [u', z']
    rw [hu_eq]
    dsimp [z]
    abel
  -- Core case: every slot is tagged as an a_i, a b_j, or an element of filtNat L₀ 1
  let Tag := Fin d ⊕ Fin s ⊕ {u : L // u ∈ filtNat L₀ 1}
  let valOf : Tag → L
    | Sum.inl i => a i
    | Sum.inr (Sum.inl j) => (b j).1
    | Sum.inr (Sum.inr u) => u.1
  let degOf : Tag → ℤ
    | Sum.inl _ => -1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 1
  have hmem_deg : ∀ t : Tag, valOf t ∈ filt L₀ (degOf t) := by
    rintro (i | j | u)
    · trivial
    · exact (b j).2
    · exact u.2
  have hcore : ∀ w : Fin M → Tag, altBracket (fun k => valOf (w k)) y ∈ L₀.toSubmodule := by
    intro w
    by_cases hdupA : ∃ k₁ k₂ : Fin M, k₁ ≠ k₂ ∧ ∃ i : Fin d, w k₁ = Sum.inl i ∧ w k₂ = Sum.inl i
    · obtain ⟨k₁, k₂, hne, i, h1, h2⟩ := hdupA
      rw [altBracket_eq_zero_of_eq hne (by simp [h1, h2]) y]
      exact L₀.toSubmodule.zero_mem
    by_cases hdupB : ∃ k₁ k₂ : Fin M, k₁ ≠ k₂ ∧ ∃ j : Fin s,
        w k₁ = Sum.inr (Sum.inl j) ∧ w k₂ = Sum.inr (Sum.inl j)
    · obtain ⟨k₁, k₂, hne, j, h1, h2⟩ := hdupB
      rw [altBracket_eq_zero_of_eq hne (by simp [h1, h2]) y]
      exact L₀.toSubmodule.zero_mem
    let SA : Finset (Fin M) := Finset.univ.filter (fun k => (w k).isLeft)
    let SB : Finset (Fin M) := Finset.univ.filter (fun k => match w k with
      | Sum.inr (Sum.inl _) => true | _ => false)
    let SC : Finset (Fin M) := Finset.univ.filter (fun k => match w k with
      | Sum.inr (Sum.inr _) => true | _ => false)
    have hSA_card : SA.card ≤ d := by
      by_cases hd0 : d = 0
      · have hSA_empty : SA = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          cases h1 : w k with
          | inr _ => simp [h1] at hk
          | inl i => exact absurd i.isLt (by omega)
        simp [hSA_empty, hd0]
      · have hcard : SA.card ≤ (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_le_card_of_injOn (fun k => match w k with
            | Sum.inl i => i | _ => ⟨0, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, SA, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          cases h1 : w k₁ with
          | inr _ => simp [h1] at hk₁
          | inl i₁ =>
            cases h2 : w k₂ with
            | inr _ => simp [h2] at hk₂
            | inl i₂ =>
              simp only [h1, h2] at heq
              subst heq
              by_contra hne
              exact hdupA ⟨k₁, k₂, hne, i₁, h1, h2⟩
        simpa using hcard
    have hSB_card : SB.card ≤ s := by
      by_cases hs0 : s = 0
      · have hSB_empty : SB = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          cases h1 : w k with
          | inl _ => simp [h1] at hk
          | inr r =>
            cases r with
            | inl j => exact absurd j.isLt (by omega)
            | inr _ => simp [h1] at hk
        simp [hSB_empty, hs0]
      · have hcard : SB.card ≤ (Finset.univ : Finset (Fin s)).card := by
          refine Finset.card_le_card_of_injOn (fun k => match w k with
            | Sum.inr (Sum.inl j) => j | _ => ⟨0, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          cases h1 : w k₁ with
          | inl _ => simp [h1] at hk₁
          | inr r₁ =>
            cases r₁ with
            | inr _ => simp [h1] at hk₁
            | inl j₁ =>
              cases h2 : w k₂ with
              | inl _ => simp [h2] at hk₂
              | inr r₂ =>
                cases r₂ with
                | inr _ => simp [h2] at hk₂
                | inl j₂ =>
                  simp only [h1, h2] at heq
                  subst heq
                  by_contra hne
                  exact hdupB ⟨k₁, k₂, hne, j₁, h1, h2⟩
        simpa using hcard
    have hpart : SA.card + SB.card + SC.card = M := by
      have h1 : Disjoint SA SB := Finset.disjoint_filter.mpr fun k _ h1 h2 => by
        cases h : w k <;> simp [h] at h1 h2
      have h2 : Disjoint (SA ∪ SB) SC := Finset.disjoint_left.mpr fun k hk hkc => by
        simp only [Finset.mem_union, SA, SB, SC, Finset.mem_filter,
          Finset.mem_univ, true_and] at hk hkc
        cases h : w k with
        | inl _ => simp [h] at hkc
        | inr r => cases r <;> simp [h] at hk hkc
      have hunion : SA ∪ SB ∪ SC = Finset.univ := by
        ext k; simp only [Finset.mem_union, SA, SB, SC, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        cases h : w k with
        | inl _ => left; left; simp
        | inr r => cases r <;> simp
      rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hunion]
      simp
    have hdeg_sum : (∑ k : Fin M, degOf (w k)) = (SC.card : ℤ) - (SA.card : ℤ) := by
      have h1 : Disjoint SA SB := Finset.disjoint_filter.mpr fun k _ h1 h2 => by
        cases h : w k <;> simp [h] at h1 h2
      have h2 : Disjoint (SA ∪ SB) SC := Finset.disjoint_left.mpr fun k hk hkc => by
        simp only [Finset.mem_union, SA, SB, SC, Finset.mem_filter,
          Finset.mem_univ, true_and] at hk hkc
        cases h : w k with
        | inl _ => simp [h] at hkc
        | inr r => cases r <;> simp [h] at hk hkc
      have hunion : SA ∪ SB ∪ SC = Finset.univ := by
        ext k; simp only [Finset.mem_union, SA, SB, SC, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        cases h : w k with
        | inl _ => left; left; simp
        | inr r => cases r <;> simp
      rw [← hunion, Finset.sum_union h2, Finset.sum_union h1]
      have hA : ∑ k ∈ SA, degOf (w k) = -(SA.card : ℤ) := by
        have : ∀ k ∈ SA, degOf (w k) = -1 := fun k hk => by
          simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          cases h : w k <;> simp [h, degOf] at hk ⊢
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
      have hB : ∑ k ∈ SB, degOf (w k) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        cases h : w k with
        | inl _ => simp [h] at hk
        | inr r => cases r <;> simp [h, degOf] at hk ⊢
      have hC : ∑ k ∈ SC, degOf (w k) = (SC.card : ℤ) := by
        have : ∀ k ∈ SC, degOf (w k) = 1 := fun k hk => by
          simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          cases h : w k with
          | inl _ => simp [h] at hk
          | inr r => cases r <;> simp [h, degOf] at hk ⊢
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hA, hB, hC]; ring
    have hdeg_ge : (0 : ℤ) ≤ (∑ k : Fin M, degOf (w k)) + (-1) := by
      rw [hdeg_sum]
      have hM : M = d ^ 2 + 2 * d + 1 := by dsimp [M]; ring
      omega
    unfold altBracket
    apply L₀.toSubmodule.sum_mem
    intro σ _
    apply L₀.toSubmodule.smul_mem
    have hmem := iterAd_mem_filt L₀ (fun k => valOf (w (σ k))) (fun k => degOf (w (σ k)))
      y (-1) (fun k => hmem_deg (w (σ k))) trivial
    have hperm : (∑ k : Fin M, degOf (w (σ k))) = ∑ k : Fin M, degOf (w k) :=
      Equiv.sum_comp σ (fun k => degOf (w k))
    rw [hperm] at hmem
    exact filt_anti L₀ hdeg_ge hmem
  -- Clean downward induction on `r = M - m` (number of slots not yet tagged)
  have hdown : ∀ r : ℕ, ∀ z : Fin M → L,
      (∀ k : Fin M, r ≤ k.val → ∃ t : Tag, z k = valOf t) →
      altBracket z y ∈ L₀.toSubmodule := by
    intro r
    induction r with
    | zero =>
      intro z hz
      let w : Fin M → Tag := fun k => Classical.choose (hz k (Nat.zero_le _))
      have hw : z = fun k => valOf (w k) :=
        funext fun k => Classical.choose_spec (hz k (Nat.zero_le _))
      rw [hw]
      exact hcore w
    | succ r ih =>
      intro z hz
      by_cases hr : r < M
      · let idx : Fin M := ⟨r, hr⟩
        obtain ⟨α, β, u, hu, hzu⟩ := hdecomp (z idx)
        have hupd_eq : Function.update z idx (z idx) = z := Function.update_eq_self idx z
        rw [← hupd_eq, hzu, altBracket_update_add, altBracket_update_add,
          altBracket_update_sum, altBracket_update_sum]
        have hstep : ∀ t : Tag,
            altBracket (Function.update z idx (valOf t)) y ∈ L₀.toSubmodule := by
          intro t
          apply ih
          intro k hk
          by_cases hki : k = idx
          · subst hki; exact ⟨t, by simp⟩
          · have hk' : r + 1 ≤ k.val := by
              have : k.val ≠ r := fun h => hki (Fin.ext h)
              omega
            rw [Function.update_of_ne hki]
            exact hz k hk'
        apply L₀.toSubmodule.add_mem
        · apply L₀.toSubmodule.add_mem
          · apply L₀.toSubmodule.sum_mem
            intro i _
            rw [altBracket_update_smul]
            exact L₀.toSubmodule.smul_mem _ (hstep (Sum.inl i))
          · apply L₀.toSubmodule.sum_mem
            intro j _
            rw [altBracket_update_smul]
            exact L₀.toSubmodule.smul_mem _ (hstep (Sum.inr (Sum.inl j)))
        · exact hstep (Sum.inr (Sum.inr ⟨u, hu⟩))
      · apply ih
        intro k hk
        exact hz k (by omega)
  exact hdown M x (fun k hk => by omega)

private lemma altBracket_eq_zero_of_core_eq_bot (L₀ : LieSubalgebra ℝ L)
    [FiniteDimensional ℝ (L ⧸ L₀.toSubmodule)]
    (hcore : coreIdeal L₀ = ⊥)
    (x : Fin ((Module.finrank ℝ (L ⧸ L₀.toSubmodule) + 1) ^ 2) → L) (y : L) :
    altBracket x y = 0 := by
  have hmem := altBracket_mem_coreIdeal_of_mem_L0 L₀
    (altBracket_mem_L0_of_finiteCodim L₀) x y
  rw [hcore] at hmem
  exact hmem

end Weisfeiler

/-! ### Part 2: Counterexample matrix `A₀ = [[-2, -1], [-1, -2]]` and simplicity of `GKMAlgebra` -/

private def bMat (i j : Fin 2) : ℝ := if i = j then 2 else 1

private def A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => -bMat i j)

private lemma A₀_isBorcherds : IsBorcherdsMatrix A₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [A₀, bMat]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A₀, bMat]
  · intro i j hi; fin_cases i <;> simp [A₀, bMat] at hi <;> linarith

private lemma A₀_det_ne_zero : A₀.det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [A₀, bMat]
  norm_num

private noncomputable def eTilde (i : Fin 2) : TildeGKM A₀ :=
  LieSubmodule.Quotient.mk (eFree i)

private noncomputable def fTilde (i : Fin 2) : TildeGKM A₀ :=
  LieSubmodule.Quotient.mk (fFree i)

private noncomputable def hTilde₀ (i : Fin 2) : TildeGKM A₀ :=
  hTilde A₀ i

private lemma tilde_mk_eq_zero {x : FreeLieAlgebra ℝ (GKMGen (Fin 2))} :
    (LieSubmodule.Quotient.mk x : TildeGKM A₀) = 0 ↔ x ∈ tildeIdeal A₀ :=
  LieSubmodule.Quotient.mk_eq_zero (tildeIdeal A₀)

private lemma tilde_rel_hh (i j : Fin 2) : ⁅hTilde₀ i, hTilde₀ j⁆ = 0 := by
  change (LieSubmodule.Quotient.mk ⁅hFree i, hFree j⁆ : TildeGKM A₀) = 0
  rw [tilde_mk_eq_zero]
  exact LieSubmodule.subset_lieSpan (Or.inl ⟨i, j, rfl⟩)

private lemma tilde_rel_he (i j : Fin 2) : ⁅hTilde₀ i, eTilde j⁆ = A₀ i j • eTilde j := by
  have h : (LieSubmodule.Quotient.mk (⁅hFree i, eFree j⁆ - A₀ i j • eFree j) :
      TildeGKM A₀) = 0 := by
    rw [tilde_mk_eq_zero]
    exact LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨i, j, rfl⟩))
  exact sub_eq_zero.mp h

private lemma tilde_rel_hf (i j : Fin 2) : ⁅hTilde₀ i, fTilde j⁆ = -A₀ i j • fTilde j := by
  have h : (LieSubmodule.Quotient.mk (⁅hFree i, fFree j⁆ + A₀ i j • fFree j) :
      TildeGKM A₀) = 0 := by
    rw [tilde_mk_eq_zero]
    exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩)))
  have h2 : ⁅hTilde₀ i, fTilde j⁆ + A₀ i j • fTilde j = 0 := h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h2

private lemma tilde_rel_ef (i j : Fin 2) :
    ⁅eTilde i, fTilde j⁆ = if i = j then hTilde₀ i else 0 := by
  have h : (LieSubmodule.Quotient.mk
      (⁅eFree i, fFree j⁆ - if i = j then hFree i else 0) : TildeGKM A₀) = 0 := by
    rw [tilde_mk_eq_zero]
    exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩)))
  have h2 : ⁅eTilde i, fTilde j⁆ - (if i = j then hTilde₀ i else 0) = 0 := by
    by_cases hij : i = j <;> simp [hij, eTilde, fTilde, hTilde₀, hTilde] at h ⊢ <;> exact h
  exact sub_eq_zero.mp h2

private lemma tilde_rel_fe (i j : Fin 2) :
    ⁅fTilde i, eTilde j⁆ = if i = j then -hTilde₀ i else 0 := by
  rw [← lie_skew, tilde_rel_ef]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji]

private noncomputable def tildeQuotHom :
    FreeLieAlgebra ℝ (GKMGen (Fin 2)) →ₗ⁅ℝ⁆ TildeGKM A₀ where
  toFun := LieSubmodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} => rfl

private lemma tildeQuotHom_apply (x : FreeLieAlgebra ℝ (GKMGen (Fin 2))) :
    tildeQuotHom x = LieSubmodule.Quotient.mk x := rfl

private lemma tilde_gen_span :
    LieSubalgebra.lieSpan ℝ (TildeGKM A₀)
      ({eTilde 0, eTilde 1, fTilde 0, fTilde 1, hTilde₀ 0, hTilde₀ 1} : Set (TildeGKM A₀)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  let S : LieSubalgebra ℝ (TildeGKM A₀) :=
    LieSubalgebra.lieSpan ℝ (TildeGKM A₀)
      {eTilde 0, eTilde 1, fTilde 0, fTilde 1, hTilde₀ 0, hTilde₀ 1}
  let P : LieSubalgebra ℝ (FreeLieAlgebra ℝ (GKMGen (Fin 2))) := S.comap tildeQuotHom
  suffices hP : P = ⊤ by
    have : y ∈ P := hP.symm ▸ trivial
    exact this
  have hgen : ∀ g : GKMGen (Fin 2), FreeLieAlgebra.of ℝ g ∈ P := by
    rintro (i | i | i) <;> fin_cases i <;>
      exact LieSubalgebra.subset_lieSpan (by
        change tildeQuotHom _ ∈ _
        simp [tildeQuotHom_apply, eTilde, fTilde, hTilde₀, hTilde, eFree, fFree, hFree])
  have hspan : LieSubalgebra.lieSpan ℝ (FreeLieAlgebra ℝ (GKMGen (Fin 2)))
      (Set.range (FreeLieAlgebra.of ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let Q := LieSubalgebra.lieSpan ℝ (FreeLieAlgebra ℝ (GKMGen (Fin 2)))
      (Set.range (FreeLieAlgebra.of ℝ))
    have hcomp : Q.incl.comp (FreeLieAlgebra.lift ℝ (fun g =>
        (⟨FreeLieAlgebra.of ℝ g, LieSubalgebra.subset_lieSpan ⟨g, rfl⟩⟩ : Q))) = LieHom.id := by
      apply FreeLieAlgebra.hom_ext
      intro g
      simp
    have hmem : z = Q.incl (FreeLieAlgebra.lift ℝ (fun g =>
        (⟨FreeLieAlgebra.of ℝ g, LieSubalgebra.subset_lieSpan ⟨g, rfl⟩⟩ : Q)) z) := by
      have := congrArg (fun φ : _ →ₗ⁅ℝ⁆ _ => φ z) hcomp
      simpa using this.symm
    rw [hmem]
    exact (FreeLieAlgebra.lift ℝ (fun g =>
      (⟨FreeLieAlgebra.of ℝ g, LieSubalgebra.subset_lieSpan ⟨g, rfl⟩⟩ : Q)) z).2
  rw [eq_top_iff, ← hspan, LieSubalgebra.lieSpan_le]
  rintro _ ⟨g, rfl⟩
  exact hgen g

-- Simultaneous weight spaces of ad(h₀) and ad(h₁) on TildeGKM A₀
private def wtVal (i : Fin 2) (w : ℤ × ℤ) : ℝ :=
  A₀ i 0 * (w.1 : ℝ) + A₀ i 1 * (w.2 : ℝ)

private lemma wtVal_add (i : Fin 2) (w₁ w₂ : ℤ × ℤ) :
    wtVal i (w₁ + w₂) = wtVal i w₁ + wtVal i w₂ := by
  simp only [wtVal, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

private lemma wtVal_inj {w₁ w₂ : ℤ × ℤ} (h0 : wtVal 0 w₁ = wtVal 0 w₂)
    (h1 : wtVal 1 w₁ = wtVal 1 w₂) : w₁ = w₂ := by
  simp only [wtVal, A₀, Matrix.of_apply, bMat] at h0 h1
  norm_num at h0 h1
  have ha : (w₁.1 : ℝ) = (w₂.1 : ℝ) := by linarith
  have hb : (w₁.2 : ℝ) = (w₂.2 : ℝ) := by linarith
  exact Prod.ext (Int.cast_injective ha) (Int.cast_injective hb)

private noncomputable def wtSpace (w : ℤ × ℤ) : Submodule ℝ (TildeGKM A₀) where
  carrier := {x | ∀ i : Fin 2, ⁅hTilde₀ i, x⁆ = wtVal i w • x}
  add_mem' := fun hx hy i => by rw [lie_add, hx i, hy i, smul_add]
  zero_mem' := fun i => by rw [lie_zero, smul_zero]
  smul_mem' := fun r _ hx i => by rw [lie_smul, hx i, smul_comm]

private lemma lie_mem_wtSpace {w₁ w₂ : ℤ × ℤ} {x y : TildeGKM A₀}
    (hx : x ∈ wtSpace w₁) (hy : y ∈ wtSpace w₂) : ⁅x, y⁆ ∈ wtSpace (w₁ + w₂) := by
  intro i
  rw [leibniz_lie, hx i, hy i, smul_lie, lie_smul, ← add_smul, wtVal_add]

private lemma eTilde_mem_wtSpace (i : Fin 2) :
    eTilde i ∈ wtSpace (if i = 0 then (1, 0) else (0, 1)) := by
  intro j
  rw [tilde_rel_he]
  fin_cases i <;> simp [wtVal]

private lemma fTilde_mem_wtSpace (i : Fin 2) :
    fTilde i ∈ wtSpace (if i = 0 then (-1, 0) else (0, -1)) := by
  intro j
  rw [tilde_rel_hf]
  fin_cases i <;> simp [wtVal]

private lemma hTilde_mem_wtSpace (i : Fin 2) : hTilde₀ i ∈ wtSpace (0, 0) := by
  intro j
  rw [tilde_rel_hh]
  simp [wtVal]

private lemma wtSpace_component_mem_ideal (J : LieIdeal ℝ (TildeGKM A₀))
    {s : Finset (ℤ × ℤ)} {f : ℤ × ℤ → TildeGKM A₀}
    (hf : ∀ w ∈ s, f w ∈ wtSpace w) (hsum : ∑ w ∈ s, f w ∈ J) :
    ∀ w₀ ∈ s, f w₀ ∈ J := by
  classical
  induction hcard : s.card generalizing s f with
  | zero =>
    intro w₀ hw₀
    have := Finset.card_eq_zero.mp hcard
    simp [this] at hw₀
  | succ n ih =>
    intro w₀ hw₀
    by_cases hs : s.erase w₀ = ∅
    · have heq : s = {w₀} := by
        ext w; constructor
        · intro hw
          simp only [Finset.mem_singleton]
          by_contra hne
          have : w ∈ s.erase w₀ := Finset.mem_erase.mpr ⟨hne, hw⟩
          simp [hs] at this
        · intro hw; rw [Finset.mem_singleton.mp hw]; exact hw₀
      rw [heq, Finset.sum_singleton] at hsum
      exact hsum
    · obtain ⟨w₁, hw₁⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hw₁_ne : w₁ ≠ w₀ := (Finset.mem_erase.mp hw₁).1
      have hw₁_s : w₁ ∈ s := (Finset.mem_erase.mp hw₁).2
      have hdiff : ∃ i : Fin 2, wtVal i w₁ ≠ wtVal i w₀ := by
        by_contra h
        push Not at h
        exact hw₁_ne (wtVal_inj (h 0) (h 1))
      obtain ⟨i, hi⟩ := hdiff
      let s' : Finset (ℤ × ℤ) := s.erase w₁
      let f' : ℤ × ℤ → TildeGKM A₀ := fun w => (wtVal i w - wtVal i w₁) • f w
      have hf' : ∀ w ∈ s', f' w ∈ wtSpace w := fun w hw =>
        (wtSpace w).smul_mem _ (hf w (Finset.mem_of_mem_erase hw))
      have hsum' : ∑ w ∈ s', f' w ∈ J := by
        have hmem : ⁅hTilde₀ i, ∑ w ∈ s, f w⁆ - wtVal i w₁ • (∑ w ∈ s, f w) ∈ J :=
          J.sub_mem (J.lie_mem hsum) (J.smul_mem _ hsum)
        have heq : ⁅hTilde₀ i, ∑ w ∈ s, f w⁆ - wtVal i w₁ • (∑ w ∈ s, f w) = ∑ w ∈ s', f' w := by
          rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          have hterm : ∀ w ∈ s, ⁅hTilde₀ i, f w⁆ - wtVal i w₁ • f w = f' w := by
            intro w hw
            rw [hf w hw i, ← sub_smul]
          rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase s f' hw₁_s]
          simp [f', s']
        rwa [heq] at hmem
      have hcard' : s'.card = n := by
        rw [Finset.card_erase_of_mem hw₁_s, hcard]; omega
      have hw₀' : w₀ ∈ s' := Finset.mem_erase.mpr ⟨hw₁_ne.symm, hw₀⟩
      have hscaled : f' w₀ ∈ J := ih hf' hsum' hcard' w₀ hw₀'
      have hne0 : wtVal i w₀ - wtVal i w₁ ≠ 0 := sub_ne_zero.mpr hi.symm
      have hinv := J.smul_mem (wtVal i w₀ - wtVal i w₁)⁻¹ hscaled
      simpa [f', smul_smul, inv_mul_cancel₀ hne0] using hinv

private lemma wtSpace_sum_eq_zero {s : Finset (ℤ × ℤ)} {f : ℤ × ℤ → TildeGKM A₀}
    (hf : ∀ w ∈ s, f w ∈ wtSpace w) (hsum : ∑ w ∈ s, f w = 0) :
    ∀ w₀ ∈ s, f w₀ = 0 := fun w₀ hw₀ =>
  wtSpace_component_mem_ideal ⊥ hf (by rwa [LieSubmodule.mem_bot]) w₀ hw₀

-- Triangular decomposition: nMinus + h + nPlus = ⊤
private noncomputable def nPlus : LieSubalgebra ℝ (TildeGKM A₀) :=
  LieSubalgebra.lieSpan ℝ (TildeGKM A₀) {eTilde 0, eTilde 1}

private noncomputable def nMinus : LieSubalgebra ℝ (TildeGKM A₀) :=
  LieSubalgebra.lieSpan ℝ (TildeGKM A₀) {fTilde 0, fTilde 1}

private noncomputable def posWtSub : Submodule ℝ (TildeGKM A₀) :=
  ⨆ (w : {w : ℤ × ℤ // 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ (0 < w.1 ∨ 0 < w.2)}), wtSpace w.1

private noncomputable def negWtSub : Submodule ℝ (TildeGKM A₀) :=
  ⨆ (w : {w : ℤ × ℤ // w.1 ≤ 0 ∧ w.2 ≤ 0 ∧ (w.1 < 0 ∨ w.2 < 0)}), wtSpace w.1

private lemma nPlus_le_posWtSub : nPlus.toSubmodule ≤ posWtSub := by
  have hlie : ∀ x y : TildeGKM A₀, x ∈ posWtSub → y ∈ posWtSub → ⁅x, y⁆ ∈ posWtSub := by
    intro x y hx hy
    refine Submodule.iSup_induction'
      (p := fun w : {w : ℤ × ℤ // 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ (0 < w.1 ∨ 0 < w.2)} => wtSpace w.1)
      (motive := fun x _ => ⁅x, y⁆ ∈ posWtSub) ?_ ?_ ?_ hx
    · intro w₁ a ha
      refine Submodule.iSup_induction'
        (p := fun w : {w : ℤ × ℤ // 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ (0 < w.1 ∨ 0 < w.2)} => wtSpace w.1)
        (motive := fun y _ => ⁅a, y⁆ ∈ posWtSub) ?_ ?_ ?_ hy
      · intro w₂ b hb
        have hw : 0 ≤ (w₁.1 + w₂.1).1 ∧ 0 ≤ (w₁.1 + w₂.1).2 ∧
            (0 < (w₁.1 + w₂.1).1 ∨ 0 < (w₁.1 + w₂.1).2) := by
          rcases w₁.2 with ⟨h1a, h1b, h1c⟩
          rcases w₂.2 with ⟨h2a, h2b, _⟩
          exact ⟨by dsimp; omega, by dsimp; omega,
            by rcases h1c with h | h <;> [left; right] <;> dsimp <;> omega⟩
        exact Submodule.mem_iSup_of_mem ⟨w₁.1 + w₂.1, hw⟩ (lie_mem_wtSpace ha hb)
      · rw [lie_zero]; exact posWtSub.zero_mem
      · intro b₁ b₂ _ _ h1 h2; rw [lie_add]; exact posWtSub.add_mem h1 h2
    · rw [zero_lie]; exact posWtSub.zero_mem
    · intro a₁ a₂ _ _ h1 h2; rw [add_lie]; exact posWtSub.add_mem h1 h2
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { toSubmodule := posWtSub
      lie_mem' := fun hx hy => hlie _ _ hx hy }
  have hle : nPlus ≤ P := by
    rw [nPlus, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl)
    · exact Submodule.mem_iSup_of_mem ⟨(1, 0), by omega⟩ (eTilde_mem_wtSpace 0)
    · exact Submodule.mem_iSup_of_mem ⟨(0, 1), by omega⟩ (eTilde_mem_wtSpace 1)
  exact hle

private lemma nMinus_le_negWtSub : nMinus.toSubmodule ≤ negWtSub := by
  have hlie : ∀ x y : TildeGKM A₀, x ∈ negWtSub → y ∈ negWtSub → ⁅x, y⁆ ∈ negWtSub := by
    intro x y hx hy
    refine Submodule.iSup_induction'
      (p := fun w : {w : ℤ × ℤ // w.1 ≤ 0 ∧ w.2 ≤ 0 ∧ (w.1 < 0 ∨ w.2 < 0)} => wtSpace w.1)
      (motive := fun x _ => ⁅x, y⁆ ∈ negWtSub) ?_ ?_ ?_ hx
    · intro w₁ a ha
      refine Submodule.iSup_induction'
        (p := fun w : {w : ℤ × ℤ // w.1 ≤ 0 ∧ w.2 ≤ 0 ∧ (w.1 < 0 ∨ w.2 < 0)} => wtSpace w.1)
        (motive := fun y _ => ⁅a, y⁆ ∈ negWtSub) ?_ ?_ ?_ hy
      · intro w₂ b hb
        have hw : (w₁.1 + w₂.1).1 ≤ 0 ∧ (w₁.1 + w₂.1).2 ≤ 0 ∧
            ((w₁.1 + w₂.1).1 < 0 ∨ (w₁.1 + w₂.1).2 < 0) := by
          rcases w₁.2 with ⟨h1a, h1b, h1c⟩
          rcases w₂.2 with ⟨h2a, h2b, _⟩
          exact ⟨by dsimp; omega, by dsimp; omega,
            by rcases h1c with h | h <;> [left; right] <;> dsimp <;> omega⟩
        exact Submodule.mem_iSup_of_mem ⟨w₁.1 + w₂.1, hw⟩ (lie_mem_wtSpace ha hb)
      · rw [lie_zero]; exact negWtSub.zero_mem
      · intro b₁ b₂ _ _ h1 h2; rw [lie_add]; exact negWtSub.add_mem h1 h2
    · rw [zero_lie]; exact negWtSub.zero_mem
    · intro a₁ a₂ _ _ h1 h2; rw [add_lie]; exact negWtSub.add_mem h1 h2
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { toSubmodule := negWtSub
      lie_mem' := fun hx hy => hlie _ _ hx hy }
  have hle : nMinus ≤ P := by
    rw [nMinus, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl)
    · exact Submodule.mem_iSup_of_mem ⟨(-1, 0), by omega⟩ (fTilde_mem_wtSpace 0)
    · exact Submodule.mem_iSup_of_mem ⟨(0, -1), by omega⟩ (fTilde_mem_wtSpace 1)
  exact hle

private lemma lie_h_nPlus (i : Fin 2) {x : TildeGKM A₀} (hx : x ∈ nPlus) :
    ⁅hTilde₀ i, x⁆ ∈ nPlus := by
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { carrier := {x | x ∈ nPlus ∧ ⁅hTilde₀ i, x⁆ ∈ nPlus}
      add_mem' := fun ha hb =>
        ⟨nPlus.add_mem ha.1 hb.1, by rw [lie_add]; exact nPlus.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨nPlus.zero_mem, by rw [lie_zero]; exact nPlus.zero_mem⟩
      smul_mem' := fun r _ ha =>
        ⟨nPlus.smul_mem r ha.1, by rw [lie_smul]; exact nPlus.smul_mem r ha.2⟩
      lie_mem' := fun ha hb => ⟨nPlus.lie_mem ha.1 hb.1, by
        rw [leibniz_lie]; exact nPlus.add_mem (nPlus.lie_mem ha.2 hb.1) (nPlus.lie_mem ha.1 hb.2)⟩ }
  have hle : nPlus ≤ P := by
    rw [nPlus, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl)
    · exact ⟨LieSubalgebra.subset_lieSpan (by simp), by
        rw [tilde_rel_he]; exact nPlus.smul_mem _ (LieSubalgebra.subset_lieSpan (by simp))⟩
    · exact ⟨LieSubalgebra.subset_lieSpan (by simp), by
        rw [tilde_rel_he]; exact nPlus.smul_mem _ (LieSubalgebra.subset_lieSpan (by simp))⟩
  exact (hle hx).2

private lemma lie_h_nMinus (i : Fin 2) {x : TildeGKM A₀} (hx : x ∈ nMinus) :
    ⁅hTilde₀ i, x⁆ ∈ nMinus := by
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { carrier := {x | x ∈ nMinus ∧ ⁅hTilde₀ i, x⁆ ∈ nMinus}
      add_mem' := fun ha hb =>
        ⟨nMinus.add_mem ha.1 hb.1, by rw [lie_add]; exact nMinus.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨nMinus.zero_mem, by rw [lie_zero]; exact nMinus.zero_mem⟩
      smul_mem' := fun r _ ha =>
        ⟨nMinus.smul_mem r ha.1, by rw [lie_smul]; exact nMinus.smul_mem r ha.2⟩
      lie_mem' := fun ha hb => ⟨nMinus.lie_mem ha.1 hb.1, by
        rw [leibniz_lie]
        exact nMinus.add_mem (nMinus.lie_mem ha.2 hb.1) (nMinus.lie_mem ha.1 hb.2)⟩ }
  have hle : nMinus ≤ P := by
    rw [nMinus, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl)
    · exact ⟨LieSubalgebra.subset_lieSpan (by simp), by
        rw [tilde_rel_hf]; exact nMinus.smul_mem _ (LieSubalgebra.subset_lieSpan (by simp))⟩
    · exact ⟨LieSubalgebra.subset_lieSpan (by simp), by
        rw [tilde_rel_hf]; exact nMinus.smul_mem _ (LieSubalgebra.subset_lieSpan (by simp))⟩
  exact (hle hx).2

private lemma lie_cartan_nPlus {h x : TildeGKM A₀}
    (hh : h ∈ cartanSubspace A₀) (hx : x ∈ nPlus) : ⁅h, x⁆ ∈ nPlus := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩; exact lie_h_nPlus i hx
  · rw [zero_lie]; exact nPlus.zero_mem
  · intro a b _ _ ha hb; rw [add_lie]; exact nPlus.add_mem ha hb
  · intro r a _ ha; rw [smul_lie]; exact nPlus.smul_mem r ha

private lemma lie_cartan_nMinus {h x : TildeGKM A₀}
    (hh : h ∈ cartanSubspace A₀) (hx : x ∈ nMinus) : ⁅h, x⁆ ∈ nMinus := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩; exact lie_h_nMinus i hx
  · rw [zero_lie]; exact nMinus.zero_mem
  · intro a b _ _ ha hb; rw [add_lie]; exact nMinus.add_mem ha hb
  · intro r a _ ha; rw [smul_lie]; exact nMinus.smul_mem r ha

private lemma lie_cartan_cartan {h₁ h₂ : TildeGKM A₀}
    (hh₁ : h₁ ∈ cartanSubspace A₀) (hh₂ : h₂ ∈ cartanSubspace A₀) : ⁅h₁, h₂⁆ = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh₁
  · rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh₂
    · rintro _ ⟨j, rfl⟩; exact tilde_rel_hh i j
    · rw [lie_zero]
    · intro a b _ _ ha hb; rw [lie_add, ha, hb, add_zero]
    · intro r a _ ha; rw [lie_smul, ha, smul_zero]
  · rw [zero_lie]
  · intro a b _ _ ha hb; rw [add_lie, ha, hb, add_zero]
  · intro r a _ ha; rw [smul_lie, ha, smul_zero]

private lemma lie_f_nPlus (i : Fin 2) {x : TildeGKM A₀} (hx : x ∈ nPlus) :
    ⁅fTilde i, x⁆ ∈ cartanSubspace A₀ ⊔ nPlus.toSubmodule := by
  let S := cartanSubspace A₀ ⊔ nPlus.toSubmodule
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { carrier := {x | x ∈ nPlus ∧ ⁅fTilde i, x⁆ ∈ S}
      add_mem' := fun ha hb => ⟨nPlus.add_mem ha.1 hb.1, by rw [lie_add]; exact S.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨nPlus.zero_mem, by rw [lie_zero]; exact S.zero_mem⟩
      smul_mem' := fun r _ ha => ⟨nPlus.smul_mem r ha.1, by rw [lie_smul]; exact S.smul_mem r ha.2⟩
      lie_mem' := fun {a b} ha hb => ⟨nPlus.lie_mem ha.1 hb.1, by
        rw [leibniz_lie]
        have hS_lie : ∀ u ∈ S, ∀ v ∈ nPlus, ⁅u, v⁆ ∈ nPlus := by
          intro u hu v hv
          obtain ⟨h, hh, p, hp, rfl⟩ := Submodule.mem_sup.mp hu
          rw [add_lie]
          exact nPlus.add_mem (lie_cartan_nPlus hh hv) (nPlus.lie_mem hp hv)
        have h1 : ⁅⁅fTilde i, a⁆, b⁆ ∈ S := Submodule.mem_sup_right (hS_lie _ ha.2 _ hb.1)
        have h2 : ⁅a, ⁅fTilde i, b⁆⁆ ∈ S := by
          rw [← lie_skew]
          exact S.neg_mem (Submodule.mem_sup_right (hS_lie _ hb.2 _ ha.1))
        exact S.add_mem h1 h2⟩ }
  have hle : nPlus ≤ P := by
    rw [nPlus, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl)
    · refine ⟨LieSubalgebra.subset_lieSpan (by simp), ?_⟩
      rw [tilde_rel_fe]
      by_cases hi : i = 0
      · subst hi; simp only [ite_true]
        exact Submodule.mem_sup_left ((cartanSubspace A₀).neg_mem
          (Submodule.subset_span ⟨0, rfl⟩))
      · simp [hi]
    · refine ⟨LieSubalgebra.subset_lieSpan (by simp), ?_⟩
      rw [tilde_rel_fe]
      by_cases hi : i = 1
      · subst hi; simp only [ite_true]
        exact Submodule.mem_sup_left ((cartanSubspace A₀).neg_mem
          (Submodule.subset_span ⟨1, rfl⟩))
      · simp [hi]
  exact (hle hx).2

private lemma lie_nMinus_nPlus {y x : TildeGKM A₀} (hy : y ∈ nMinus) (hx : x ∈ nPlus) :
    ⁅y, x⁆ ∈ nMinus.toSubmodule ⊔ cartanSubspace A₀ ⊔ nPlus.toSubmodule := by
  let S := nMinus.toSubmodule ⊔ cartanSubspace A₀ ⊔ nPlus.toSubmodule
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { carrier := {y | y ∈ nMinus ∧ ∀ x ∈ nPlus, ⁅y, x⁆ ∈ S}
      add_mem' := fun ha hb => ⟨nMinus.add_mem ha.1 hb.1, fun x hx => by
        rw [add_lie]; exact S.add_mem (ha.2 x hx) (hb.2 x hx)⟩
      zero_mem' := ⟨nMinus.zero_mem, fun _ _ => by rw [zero_lie]; exact S.zero_mem⟩
      smul_mem' := fun r _ ha => ⟨nMinus.smul_mem r ha.1, fun x hx => by
        rw [smul_lie]; exact S.smul_mem r (ha.2 x hx)⟩
      lie_mem' := fun {a b} ha hb => ⟨nMinus.lie_mem ha.1 hb.1, fun x hx => by
        rw [← lie_skew, leibniz_lie]
        -- Directly expand ⁅a, ⁅b, x⁆⁆ and ⁅b, ⁅a, x⁆⁆ using ha.2 and hb.2!
        have haux : ∀ (u : TildeGKM A₀), u ∈ nMinus → (∀ p ∈ nPlus, ⁅u, p⁆ ∈ S) →
            ∀ z ∈ S, ⁅u, z⁆ ∈ S := by
          intro u hu huP z hz
          obtain ⟨mn_h, hmn_h, p, hp, rfl⟩ := Submodule.mem_sup.mp hz
          obtain ⟨m, hm, h, hh, rfl⟩ := Submodule.mem_sup.mp hmn_h
          rw [lie_add, lie_add]
          have h1 : ⁅u, m⁆ ∈ S :=
            Submodule.mem_sup_left (Submodule.mem_sup_left (nMinus.lie_mem hu hm))
          have h2 : ⁅u, h⁆ ∈ S := by
            rw [← lie_skew]
            exact S.neg_mem
              (Submodule.mem_sup_left (Submodule.mem_sup_left (lie_cartan_nMinus hh hu)))
          exact S.add_mem (S.add_mem h1 h2) (huP p hp)
        have h1 : ⁅⁅x, a⁆, b⁆ ∈ S := by
          have hxa : ⁅x, a⁆ ∈ S := by rw [← lie_skew]; exact S.neg_mem (ha.2 x hx)
          rw [← lie_skew]; exact S.neg_mem (haux b hb.1 hb.2 _ hxa)
        have h2 : ⁅a, ⁅x, b⁆⁆ ∈ S := by
          have hxb : ⁅x, b⁆ ∈ S := by rw [← lie_skew]; exact S.neg_mem (hb.2 x hx)
          exact haux a ha.1 ha.2 _ hxb
        exact S.neg_mem (S.add_mem h1 h2)⟩ }
  have hle : nMinus ≤ P := by
    rw [nMinus, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl)
    · exact ⟨LieSubalgebra.subset_lieSpan (by simp), fun x hx => by
        obtain ⟨h, hh, p, hp, heq⟩ := Submodule.mem_sup.mp (lie_f_nPlus 0 hx)
        rw [← heq]
        exact S.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right hh))
          (Submodule.mem_sup_right hp)⟩
    · exact ⟨LieSubalgebra.subset_lieSpan (by simp), fun x hx => by
        obtain ⟨h, hh, p, hp, heq⟩ := Submodule.mem_sup.mp (lie_f_nPlus 1 hx)
        rw [← heq]
        exact S.add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right hh))
          (Submodule.mem_sup_right hp)⟩
  exact (hle hy).2 x hx

private lemma triangular_decomp :
    nMinus.toSubmodule ⊔ cartanSubspace A₀ ⊔ nPlus.toSubmodule = ⊤ := by
  let S := nMinus.toSubmodule ⊔ cartanSubspace A₀ ⊔ nPlus.toSubmodule
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { toSubmodule := S
      lie_mem' := by
        intro x y hx hy
        obtain ⟨mh₁, hmh₁, p₁, hp₁, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨m₁, hm₁, h₁, hh₁, rfl⟩ := Submodule.mem_sup.mp hmh₁
        obtain ⟨mh₂, hmh₂, p₂, hp₂, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨m₂, hm₂, h₂, hh₂, rfl⟩ := Submodule.mem_sup.mp hmh₂
        have inM : ∀ u ∈ nMinus, u ∈ S := fun u hu =>
          Submodule.mem_sup_left (Submodule.mem_sup_left hu)
        have inP : ∀ u ∈ nPlus, u ∈ S := fun u hu => Submodule.mem_sup_right hu
        simp only [add_lie, lie_add]
        refine S.add_mem (S.add_mem ?_ ?_) ?_
        · refine S.add_mem (S.add_mem ?_ ?_) ?_
          · exact inM _ (nMinus.lie_mem hm₁ hm₂)
          · exact inM _ (lie_cartan_nMinus hh₁ hm₂)
          · rw [← lie_skew]; exact S.neg_mem (lie_nMinus_nPlus hm₂ hp₁)
        · refine S.add_mem (S.add_mem ?_ ?_) ?_
          · rw [← lie_skew]; exact S.neg_mem (inM _ (lie_cartan_nMinus hh₂ hm₁))
          · rw [lie_cartan_cartan hh₁ hh₂]; exact S.zero_mem
          · rw [← lie_skew]; exact S.neg_mem (inP _ (lie_cartan_nPlus hh₂ hp₁))
        · refine S.add_mem (S.add_mem ?_ ?_) ?_
          · exact lie_nMinus_nPlus hm₁ hp₂
          · exact inP _ (lie_cartan_nPlus hh₁ hp₂)
          · exact inP _ (nPlus.lie_mem hp₁ hp₂) }
  have htop : P = ⊤ := by
    rw [eq_top_iff, ← tilde_gen_span, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Submodule.mem_sup_right (LieSubalgebra.subset_lieSpan (by simp))
    · exact Submodule.mem_sup_right (LieSubalgebra.subset_lieSpan (by simp))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (LieSubalgebra.subset_lieSpan (by simp)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (LieSubalgebra.subset_lieSpan (by simp)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨0, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨1, rfl⟩))
  exact congrArg LieSubalgebra.toSubmodule htop

private lemma wtSpace_zero_eq_cartan : wtSpace (0, 0) = cartanSubspace A₀ := by
  apply le_antisymm
  · intro x hx
    have htop : x ∈ nMinus.toSubmodule ⊔ cartanSubspace A₀ ⊔ nPlus.toSubmodule := by
      rw [triangular_decomp]; trivial
    obtain ⟨mh, hmh, p, hp, rfl⟩ := Submodule.mem_sup.mp htop
    obtain ⟨m, hm, h, hh, rfl⟩ := Submodule.mem_sup.mp hmh
    have hm' : m ∈ negWtSub := nMinus_le_negWtSub hm
    have hp' : p ∈ posWtSub := nPlus_le_posWtSub hp
    have hh' : h ∈ wtSpace (0, 0) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨i, rfl⟩; exact hTilde_mem_wtSpace i
      · exact (wtSpace (0, 0)).zero_mem
      · intro a b _ _ ha hb; exact (wtSpace (0, 0)).add_mem ha hb
      · intro r a _ ha; exact (wtSpace (0, 0)).smul_mem r ha
    -- Write m and p as finite sums of nonzero weight vectors; m + p ∈ wtSpace (0, 0) gives 0
    have hmp : m + p ∈ wtSpace (0, 0) := by
      have : m + p = (m + h + p) - h := by abel
      rw [this]; exact (wtSpace (0, 0)).sub_mem hx hh'
    have hdecomp_sub : ∀ (P : ℤ × ℤ → Prop) (z : TildeGKM A₀),
        z ∈ ⨆ (w : {w : ℤ × ℤ // P w}), wtSpace w.1 →
        ∃ (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → TildeGKM A₀),
          (∀ w ∈ s, P w ∧ f w ∈ wtSpace w) ∧ z = ∑ w ∈ s, f w := by
      intro P z hz
      classical
      refine Submodule.iSup_induction' (p := fun w : {w : ℤ × ℤ // P w} => wtSpace w.1)
        ?_ ?_ ?_ hz
      · intro w a ha
        exact ⟨{w.1}, fun _ => a, fun u hu => by
          rw [Finset.mem_singleton.mp hu]; exact ⟨w.2, ha⟩, by simp⟩
      · exact ⟨∅, fun _ => 0, by simp, by simp⟩
      · rintro a b _ _ ⟨s₁, f₁, h1, rfl⟩ ⟨s₂, f₂, h2, rfl⟩
        refine ⟨s₁ ∪ s₂, fun w => (if w ∈ s₁ then f₁ w else 0) + (if w ∈ s₂ then f₂ w else 0),
          ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · refine ⟨(h1 w hw1).1, (wtSpace w).add_mem (by simp [hw1, (h1 w hw1).2]) ?_⟩
            by_cases hw2 : w ∈ s₂
            · simp [hw2, (h2 w hw2).2]
            · simp [hw2]
          · refine ⟨(h2 w hw2).1, (wtSpace w).add_mem ?_ (by simp [hw2, (h2 w hw2).2])⟩
            by_cases hw1 : w ∈ s₁
            · simp [hw1, (h1 w hw1).2]
            · simp [hw1]
        · rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter]
            have : (s₁ ∪ s₂).filter (fun w => w ∈ s₁) = s₁ := by ext w; simp
            rw [this]
          · rw [← Finset.sum_filter]
            have : (s₁ ∪ s₂).filter (fun w => w ∈ s₂) = s₂ := by ext w; simp
            rw [this]
    obtain ⟨sM, fM, hfM, rfl⟩ := hdecomp_sub _ m hm'
    obtain ⟨sP, fP, hfP, rfl⟩ := hdecomp_sub _ p hp'
    classical
    let sAll : Finset (ℤ × ℤ) := insert (0, 0) (sM ∪ sP)
    let fAll : ℤ × ℤ → TildeGKM A₀ := fun w =>
      if w = (0, 0) then -(∑ u ∈ sM, fM u + ∑ u ∈ sP, fP u)
      else (if w ∈ sM then fM w else 0) + (if w ∈ sP then fP w else 0)
    have h0M : (0, 0) ∉ sM := fun h => by
      have := (hfM (0, 0) h).1; omega
    have h0P : (0, 0) ∉ sP := fun h => by
      have := (hfP (0, 0) h).1; omega
    have h0MP : (0, 0) ∉ sM ∪ sP := by simp [h0M, h0P]
    have hfAll : ∀ w ∈ sAll, fAll w ∈ wtSpace w := by
      intro w hw
      by_cases h0 : w = (0, 0)
      · subst h0; simp only [fAll, ite_true]; exact (wtSpace (0, 0)).neg_mem hmp
      · simp only [fAll, if_neg h0]
        apply (wtSpace w).add_mem
        · by_cases h1 : w ∈ sM
          · simp [h1, (hfM w h1).2]
          · simp [h1]
        · by_cases h2 : w ∈ sP
          · simp [h2, (hfP w h2).2]
          · simp [h2]
    have hsum0 : ∑ w ∈ sAll, fAll w = 0 := by
      rw [Finset.sum_insert h0MP]
      have hrest : ∑ w ∈ sM ∪ sP, fAll w = ∑ u ∈ sM, fM u + ∑ u ∈ sP, fP u := by
        have hcongr : ∀ w ∈ sM ∪ sP, fAll w =
            (if w ∈ sM then fM w else 0) + (if w ∈ sP then fP w else 0) := fun w hw => by
          have hne : w ≠ (0, 0) := fun h => h0MP (h ▸ hw)
          simp [fAll, hne]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          have : (sM ∪ sP).filter (fun w => w ∈ sM) = sM := by ext w; simp
          rw [this]
        · rw [← Finset.sum_filter]
          have : (sM ∪ sP).filter (fun w => w ∈ sP) = sP := by ext w; simp
          rw [this]
      simp only [fAll, ite_true, hrest, neg_add_cancel]
    have hz0 := wtSpace_sum_eq_zero hfAll hsum0 (0, 0) (Finset.mem_insert_self _ _)
    simp only [fAll, ite_true, neg_eq_zero] at hz0
    have heq : (∑ u ∈ sM, fM u) + h + (∑ u ∈ sP, fP u) = h := by
      calc (∑ u ∈ sM, fM u) + h + (∑ u ∈ sP, fP u)
          = (∑ u ∈ sM, fM u + ∑ u ∈ sP, fP u) + h := by abel
        _ = 0 + h := by rw [hz0]
        _ = h := zero_add h
    rw [heq]
    exact hh
  · rw [cartanSubspace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hTilde_mem_wtSpace i

private lemma gkmRadical_inf_cartan :
    (gkmRadical A₀).toSubmodule ⊓ cartanSubspace A₀ = ⊥ := by
  let nonZeroWt : Submodule ℝ (TildeGKM A₀) :=
    ⨆ (w : {w : ℤ × ℤ // w ≠ (0, 0)}), wtSpace w.1
  have hle_nz : ∀ J : LieIdeal ℝ (TildeGKM A₀),
      J.toSubmodule ⊓ cartanSubspace A₀ = ⊥ → J.toSubmodule ≤ nonZeroWt := by
    intro J hJ x hx
    -- Write x = m + h + p ∈ negWtSub + wtSpace (0,0) + posWtSub
    have htop : x ∈ nMinus.toSubmodule ⊔ cartanSubspace A₀ ⊔ nPlus.toSubmodule := by
      rw [triangular_decomp]; trivial
    obtain ⟨mh, hmh, p, hp, rfl⟩ := Submodule.mem_sup.mp htop
    obtain ⟨m, hm, h, hh, rfl⟩ := Submodule.mem_sup.mp hmh
    have hm' : m ∈ negWtSub := nMinus_le_negWtSub hm
    have hp' : p ∈ posWtSub := nPlus_le_posWtSub hp
    have hh' : h ∈ wtSpace (0, 0) := by rw [wtSpace_zero_eq_cartan]; exact hh
    -- Extract finite weight sum for m and p
    have hdecomp_sub : ∀ (P : ℤ × ℤ → Prop) (z : TildeGKM A₀),
        z ∈ ⨆ (w : {w : ℤ × ℤ // P w}), wtSpace w.1 →
        ∃ (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → TildeGKM A₀),
          (∀ w ∈ s, P w ∧ f w ∈ wtSpace w) ∧ z = ∑ w ∈ s, f w := by
      intro P z hz
      classical
      refine Submodule.iSup_induction' (p := fun w : {w : ℤ × ℤ // P w} => wtSpace w.1)
        ?_ ?_ ?_ hz
      · intro w a ha
        exact ⟨{w.1}, fun _ => a, fun u hu => by
          rw [Finset.mem_singleton.mp hu]; exact ⟨w.2, ha⟩, by simp⟩
      · exact ⟨∅, fun _ => 0, by simp, by simp⟩
      · rintro a b _ _ ⟨s₁, f₁, h1, rfl⟩ ⟨s₂, f₂, h2, rfl⟩
        refine ⟨s₁ ∪ s₂, fun w => (if w ∈ s₁ then f₁ w else 0) + (if w ∈ s₂ then f₂ w else 0),
          ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · refine ⟨(h1 w hw1).1, (wtSpace w).add_mem (by simp [hw1, (h1 w hw1).2]) ?_⟩
            by_cases hw2 : w ∈ s₂ <;> simp [hw2, h2]
          · refine ⟨(h2 w hw2).1, (wtSpace w).add_mem ?_ (by simp [hw2, (h2 w hw2).2])⟩
            by_cases hw1 : w ∈ s₁ <;> simp [hw1, h1]
        · rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter]
            have : (s₁ ∪ s₂).filter (fun w => w ∈ s₁) = s₁ := by ext w; simp
            rw [this]
          · rw [← Finset.sum_filter]
            have : (s₁ ∪ s₂).filter (fun w => w ∈ s₂) = s₂ := by ext w; simp
            rw [this]
    obtain ⟨sM, fM, hfM, rfl⟩ := hdecomp_sub _ m hm'
    obtain ⟨sP, fP, hfP, rfl⟩ := hdecomp_sub _ p hp'
    classical
    have h0M : (0, 0) ∉ sM := fun h0 => by have := (hfM (0, 0) h0).1; omega
    have h0P : (0, 0) ∉ sP := fun h0 => by have := (hfP (0, 0) h0).1; omega
    have h0MP : (0, 0) ∉ sM ∪ sP := by simp [h0M, h0P]
    let sAll : Finset (ℤ × ℤ) := insert (0, 0) (sM ∪ sP)
    let fAll : ℤ × ℤ → TildeGKM A₀ := fun w =>
      if w = (0, 0) then h else (if w ∈ sM then fM w else 0) + (if w ∈ sP then fP w else 0)
    have hfAll : ∀ w ∈ sAll, fAll w ∈ wtSpace w := by
      intro w hw
      by_cases h0 : w = (0, 0)
      · subst h0; simpa [fAll] using hh'
      · simp only [fAll, if_neg h0]
        apply (wtSpace w).add_mem
        · by_cases h1 : w ∈ sM <;> simp [h1, hfM]
        · by_cases h2 : w ∈ sP <;> simp [h2, hfP]
    have hsum_eq : ∑ w ∈ sAll, fAll w = (∑ u ∈ sM, fM u) + h + (∑ u ∈ sP, fP u) := by
      rw [Finset.sum_insert h0MP]
      have hrest : ∑ w ∈ sM ∪ sP, fAll w = ∑ u ∈ sM, fM u + ∑ u ∈ sP, fP u := by
        have hcongr : ∀ w ∈ sM ∪ sP, fAll w =
            (if w ∈ sM then fM w else 0) + (if w ∈ sP then fP w else 0) := fun w hw => by
          have hne : w ≠ (0, 0) := fun h => h0MP (h ▸ hw)
          simp [fAll, hne]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          have : (sM ∪ sP).filter (fun w => w ∈ sM) = sM := by ext w; simp
          rw [this]
        · rw [← Finset.sum_filter]
          have : (sM ∪ sP).filter (fun w => w ∈ sP) = sP := by ext w; simp
          rw [this]
      simp only [fAll, ite_true, hrest]
      abel
    have hh_memJ : h ∈ J := by
      have := wtSpace_component_mem_ideal J hfAll (by rwa [hsum_eq]) (0, 0)
        (Finset.mem_insert_self _ _)
      simpa [fAll] using this
    have hh0 : h = 0 := by
      have : h ∈ J.toSubmodule ⊓ cartanSubspace A₀ := ⟨hh_memJ, hh⟩
      rwa [hJ, Submodule.mem_bot] at this
    rw [hh0, add_zero]
    refine nonZeroWt.add_mem ?_ ?_
    · apply nonZeroWt.sum_mem
      intro w hw
      have hne : w ≠ (0, 0) := fun h => h0M (h ▸ hw)
      exact Submodule.mem_iSup_of_mem ⟨w, hne⟩ (hfM w hw).2
    · apply nonZeroWt.sum_mem
      intro w hw
      have hne : w ≠ (0, 0) := fun h => h0P (h ▸ hw)
      exact Submodule.mem_iSup_of_mem ⟨w, hne⟩ (hfP w hw).2
  have hrad_le : (gkmRadical A₀).toSubmodule ≤ nonZeroWt := by
    rw [gkmRadical]
    have : ∀ J ∈ {J : LieIdeal ℝ (TildeGKM A₀) | J.toSubmodule ⊓ cartanSubspace A₀ = ⊥},
        J.toSubmodule ≤ nonZeroWt := fun J hJ => hle_nz J hJ
    -- Pull sSup of LieIdeals to sSup of Submodules
    have hsup : (sSup {J : LieIdeal ℝ (TildeGKM A₀) |
        J.toSubmodule ⊓ cartanSubspace A₀ = ⊥}).toSubmodule ≤ nonZeroWt := by
      rw [LieSubmodule.sSup_toSubmodule]
      rw [sSup_le_iff]
      rintro _ ⟨J, hJ, rfl⟩
      exact hle_nz J hJ
    exact hsup
  rw [eq_bot_iff]
  intro x ⟨hx_rad, hx_h⟩
  have hx_nz : x ∈ nonZeroWt := hrad_le hx_rad
  have hx_0 : x ∈ wtSpace (0, 0) := by rw [wtSpace_zero_eq_cartan]; exact hx_h
  have hdecomp : ∃ (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → TildeGKM A₀),
      (∀ w ∈ s, w ≠ (0, 0) ∧ f w ∈ wtSpace w) ∧ x = ∑ w ∈ s, f w := by
    classical
    refine Submodule.iSup_induction' (p := fun w : {w : ℤ × ℤ // w ≠ (0, 0)} => wtSpace w.1)
      ?_ ?_ ?_ hx_nz
    · intro w a ha
      exact ⟨{w.1}, fun _ => a, fun u hu => by
        rw [Finset.mem_singleton.mp hu]; exact ⟨w.2, ha⟩, by simp⟩
    · exact ⟨∅, fun _ => 0, by simp, by simp⟩
    · rintro a b _ _ ⟨s₁, f₁, h1, rfl⟩ ⟨s₂, f₂, h2, rfl⟩
      refine ⟨s₁ ∪ s₂, fun w => (if w ∈ s₁ then f₁ w else 0) + (if w ∈ s₂ then f₂ w else 0), ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_union.mp hw with hw1 | hw2
        · refine ⟨(h1 w hw1).1, (wtSpace w).add_mem (by simp [hw1, (h1 w hw1).2]) ?_⟩
          by_cases hw2 : w ∈ s₂ <;> simp [hw2, h2]
        · refine ⟨(h2 w hw2).1, (wtSpace w).add_mem ?_ (by simp [hw2, (h2 w hw2).2])⟩
          by_cases hw1 : w ∈ s₁ <;> simp [hw1, h1]
      · rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_filter]
          have : (s₁ ∪ s₂).filter (fun w => w ∈ s₁) = s₁ := by ext w; simp
          rw [this]
        · rw [← Finset.sum_filter]
          have : (s₁ ∪ s₂).filter (fun w => w ∈ s₂) = s₂ := by ext w; simp
          rw [this]
  obtain ⟨s, f, hf, hxs⟩ := hdecomp
  classical
  have h0s : (0, 0) ∉ s := fun h => (hf (0, 0) h).1 rfl
  let s' := insert (0, 0) s
  let f' : ℤ × ℤ → TildeGKM A₀ := fun w => if w = (0, 0) then -x else f w
  have hf' : ∀ w ∈ s', f' w ∈ wtSpace w := by
    intro w hw
    by_cases h0 : w = (0, 0)
    · subst h0; simp only [f', ite_true]; exact (wtSpace (0, 0)).neg_mem hx_0
    · simp only [f', if_neg h0]
      exact (hf w (by rcases Finset.mem_insert.mp hw with rfl | h; exact (h0 rfl).elim; exact h)).2
  have hsum0 : ∑ w ∈ s', f' w = 0 := by
    rw [Finset.sum_insert h0s]
    have hcongr : ∑ w ∈ s, f' w = ∑ w ∈ s, f w :=
      Finset.sum_congr rfl fun w hw => by simp [f', (hf w hw).1]
    simp only [f', ite_true, hcongr, ← hxs, neg_add_cancel]
  have hnegx := wtSpace_sum_eq_zero hf' hsum0 (0, 0) (Finset.mem_insert_self _ _)
  simp only [f', ite_true, neg_eq_zero] at hnegx
  exact hnegx

private noncomputable def gkmQuotHom : TildeGKM A₀ →ₗ⁅ℝ⁆ GKMAlgebra A₀ where
  toFun := LieSubmodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} => rfl

private lemma gkm_mk_eq_zero {x : TildeGKM A₀} :
    gkmQuotHom x = 0 ↔ x ∈ gkmRadical A₀ :=
  LieSubmodule.Quotient.mk_eq_zero (gkmRadical A₀)

private lemma gkmAlgebra_isSimple (K : LieIdeal ℝ (GKMAlgebra A₀)) (hK : K ≠ ⊥) : K = ⊤ := by
  let J : LieIdeal ℝ (TildeGKM A₀) := K.comap gkmQuotHom
  have hrad_le_J : gkmRadical A₀ ≤ J := by
    intro x hx
    change gkmQuotHom x ∈ K
    have : gkmQuotHom x = 0 := gkm_mk_eq_zero.mpr hx
    rw [this]; exact K.zero_mem
  have hJ_ne_rad : J ≠ gkmRadical A₀ := by
    intro heq
    apply hK
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    have hxJ : x ∈ J := hy
    rw [heq] at hxJ
    exact gkm_mk_eq_zero.mpr hxJ
  have hJh_ne_bot : J.toSubmodule ⊓ cartanSubspace A₀ ≠ ⊥ := by
    intro hbot
    have hJ_le_rad : J ≤ gkmRadical A₀ := le_sSup hbot
    exact hJ_ne_rad (le_antisymm hJ_le_rad hrad_le_J)
  obtain ⟨h, ⟨hhJ, hhh⟩, hh_ne⟩ : ∃ h ∈ J.toSubmodule ⊓ cartanSubspace A₀, h ≠ 0 := by
    by_contra h
    push Not at h
    apply hJh_ne_bot
    rw [eq_bot_iff]
    exact fun x hx => h x hx
  -- Express h = c₀ h₀ + c₁ h₁
  have hspan_eq : cartanSubspace A₀ =
      Submodule.span ℝ ({hTilde₀ 0, hTilde₀ 1} : Set (TildeGKM A₀)) := by
    unfold cartanSubspace
    congr 1; ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, hTilde₀]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  change h ∈ cartanSubspace A₀ at hhh
  rw [hspan_eq, Submodule.mem_span_pair] at hhh
  obtain ⟨c₀, c₁, rfl⟩ := hhh
  have he0 : (-2 * c₀ - c₁) • eTilde 0 ∈ J := by
    have hmem : ⁅c₀ • hTilde₀ 0 + c₁ • hTilde₀ 1, eTilde 0⁆ ∈ J := by
      rw [← lie_skew]; exact J.neg_mem (J.lie_mem hhJ)
    rw [add_lie, smul_lie, smul_lie, tilde_rel_he, tilde_rel_he,
      smul_smul, smul_smul, ← add_smul] at hmem
    convert hmem using 2
    simp [A₀, bMat]; ring
  have he1 : (-c₀ - 2 * c₁) • eTilde 1 ∈ J := by
    have hmem : ⁅c₀ • hTilde₀ 0 + c₁ • hTilde₀ 1, eTilde 1⁆ ∈ J := by
      rw [← lie_skew]; exact J.neg_mem (J.lie_mem hhJ)
    rw [add_lie, smul_lie, smul_lie, tilde_rel_he, tilde_rel_he,
      smul_smul, smul_smul, ← add_smul] at hmem
    convert hmem using 2
    simp [A₀, bMat]; ring
  have hcoef : (-2 * c₀ - c₁ ≠ 0) ∨ (-c₀ - 2 * c₁ ≠ 0) := by
    by_contra h
    push Not at h
    have hc0 : c₀ = 0 := by linarith
    have hc1 : c₁ = 0 := by linarith
    exact hh_ne (by simp [hc0, hc1])
  have h_one_e : eTilde 0 ∈ J ∨ eTilde 1 ∈ J := by
    rcases hcoef with h0 | h1
    · left
      have h := J.smul_mem (-2 * c₀ - c₁)⁻¹ he0
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul] at h
      exact h
    · right
      have h := J.smul_mem (-c₀ - 2 * c₁)⁻¹ he1
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul] at h
      exact h
  have h_all_gen : ∀ g ∈ ({eTilde 0, eTilde 1, fTilde 0, fTilde 1, hTilde₀ 0, hTilde₀ 1} :
      Set (TildeGKM A₀)), g ∈ J := by
    have h_from_h : ∀ i : Fin 2, hTilde₀ i ∈ J →
        eTilde 0 ∈ J ∧ eTilde 1 ∈ J ∧ fTilde 0 ∈ J ∧ fTilde 1 ∈ J ∧
        hTilde₀ 0 ∈ J ∧ hTilde₀ 1 ∈ J := by
      intro i hi
      have he : ∀ j : Fin 2, eTilde j ∈ J := fun j => by
        have hm : ⁅hTilde₀ i, eTilde j⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hi)
        rw [tilde_rel_he] at hm
        have hne : A₀ i j ≠ 0 := by fin_cases i <;> fin_cases j <;> norm_num [A₀, bMat]
        have h := J.smul_mem (A₀ i j)⁻¹ hm
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact h
      have hf : ∀ j : Fin 2, fTilde j ∈ J := fun j => by
        have hm : ⁅hTilde₀ i, fTilde j⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hi)
        rw [tilde_rel_hf] at hm
        have hne : -A₀ i j ≠ 0 := by fin_cases i <;> fin_cases j <;> norm_num [A₀, bMat]
        have h := J.smul_mem (-A₀ i j)⁻¹ hm
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact h
      have hh_all : ∀ j : Fin 2, hTilde₀ j ∈ J := fun j => by
        have hm : ⁅eTilde j, fTilde j⁆ ∈ J := J.lie_mem (hf j)
        simpa [tilde_rel_ef] using hm
      exact ⟨he 0, he 1, hf 0, hf 1, hh_all 0, hh_all 1⟩
    have hall : eTilde 0 ∈ J ∧ eTilde 1 ∈ J ∧ fTilde 0 ∈ J ∧ fTilde 1 ∈ J ∧
        hTilde₀ 0 ∈ J ∧ hTilde₀ 1 ∈ J := by
      rcases h_one_e with h0 | h1
      · have hh0 : hTilde₀ 0 ∈ J := by
          have := J.lie_mem h0 (x := fTilde 0)
          rw [tilde_rel_fe] at this
          simpa using J.neg_mem this
        exact h_from_h 0 hh0
      · have hh1 : hTilde₀ 1 ∈ J := by
          have := J.lie_mem h1 (x := fTilde 1)
          rw [tilde_rel_fe] at this
          simpa using J.neg_mem this
        exact h_from_h 1 hh1
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2.1
    · exact hall.2.2.2.2.1
    · exact hall.2.2.2.2.2
  have hJ_top : J = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let Lsub : LieSubalgebra ℝ (TildeGKM A₀) :=
      { toSubmodule := J.toSubmodule
        lie_mem' := fun _ hb => J.lie_mem hb }
    have hle : LieSubalgebra.lieSpan ℝ (TildeGKM A₀)
        {eTilde 0, eTilde 1, fTilde 0, fTilde 1, hTilde₀ 0, hTilde₀ 1} ≤ Lsub := by
      rw [LieSubalgebra.lieSpan_le]; exact h_all_gen
    rw [tilde_gen_span] at hle
    exact hle trivial
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  have : x ∈ J := hJ_top.symm ▸ trivial
  exact this

/-! ### Part 3: Verma module on `T = List (Fin 2) →₀ ℝ` and positive-definite Shapovalov form -/

private abbrev Word := List (Fin 2)
private abbrev TMod := Word →₀ ℝ

private def dCoeff (i : Fin 2) (w : Word) : ℝ :=
  1 + (w.map (bMat i)).sum

private lemma dCoeff_cons (i j : Fin 2) (w : Word) :
    dCoeff i (j :: w) = bMat i j + dCoeff i w := by
  simp [dCoeff]; ring

private noncomputable def eOp (i : Fin 2) : TMod →ₗ[ℝ] TMod :=
  Finsupp.lmapDomain ℝ ℝ (fun w => i :: w)

private lemma eOp_single (i : Fin 2) (w : Word) (r : ℝ) :
    eOp i (Finsupp.single w r) = Finsupp.single (i :: w) r := by
  simp [eOp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private noncomputable def hOp (i : Fin 2) : TMod →ₗ[ℝ] TMod :=
  Finsupp.linearCombination ℝ (fun w : Word => Finsupp.single w (-dCoeff i w))

private lemma hOp_single (i : Fin 2) (w : Word) (r : ℝ) :
    hOp i (Finsupp.single w r) = Finsupp.single w (-(dCoeff i w) * r) := by
  simp [hOp, Finsupp.linearCombination_single, Finsupp.smul_single, mul_comm]

private noncomputable def fWord (i : Fin 2) : Word → TMod
  | [] => 0
  | j :: w => eOp j (fWord i w) + if i = j then Finsupp.single w (dCoeff i w) else 0

private noncomputable def fOp (i : Fin 2) : TMod →ₗ[ℝ] TMod :=
  Finsupp.linearCombination ℝ (fWord i)

private lemma fOp_single (i : Fin 2) (w : Word) (r : ℝ) :
    fOp i (Finsupp.single w r) = r • fWord i w := by
  simp [fOp, Finsupp.linearCombination_single]

private lemma hOp_fWord (i j : Fin 2) : ∀ w : Word,
    hOp i (fWord j w) - fOp j (hOp i (Finsupp.single w 1)) =
      (-A₀ i j) • fWord j w
  | [] => by simp [fWord, hOp_single, fOp_single]
  | k :: w => by
    have ih := hOp_fWord i j w
    simp only [hOp_single, fOp_single, mul_one, neg_smul, sub_neg_eq_add] at ih ⊢
    simp only [fWord, map_add, smul_add]
    have h_he : ∀ x : TMod, hOp i (eOp k x) = eOp k (hOp i x) - bMat i k • eOp k x := by
      intro x
      refine Finsupp.induction_linear x (by simp) (fun a b ha hb => by simp [ha, hb]; abel) ?_
      intro u r
      rw [eOp_single, hOp_single, hOp_single, eOp_single, dCoeff_cons, Finsupp.smul_single,
        ← Finsupp.single_sub]
      congr 1; ring
    rw [h_he, dCoeff_cons]
    have h2 : eOp k (hOp i (fWord j w)) - bMat i k • eOp k (fWord j w) +
        (bMat i k + dCoeff i w) • eOp k (fWord j w) =
        eOp k (hOp i (fWord j w) + dCoeff i w • fWord j w) := by
      rw [map_add, map_smul, add_smul]; abel
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      have h3 : hOp i (Finsupp.single w (dCoeff j w)) +
          (bMat i j + dCoeff i w) • Finsupp.single w (dCoeff j w) =
          -(A₀ i j • Finsupp.single w (dCoeff j w)) := by
        simp only [hOp_single, Finsupp.smul_single, ← Finsupp.single_add,
          ← Finsupp.single_neg, A₀, Matrix.of_apply]
        congr 1; ring
      calc eOp j (hOp i (fWord j w)) - bMat i j • eOp j (fWord j w) +
            hOp i (Finsupp.single w (dCoeff j w)) +
            ((bMat i j + dCoeff i w) • eOp j (fWord j w) +
              (bMat i j + dCoeff i w) • Finsupp.single w (dCoeff j w))
          = (eOp j (hOp i (fWord j w)) - bMat i j • eOp j (fWord j w) +
              (bMat i j + dCoeff i w) • eOp j (fWord j w)) +
            (hOp i (Finsupp.single w (dCoeff j w)) +
              (bMat i j + dCoeff i w) • Finsupp.single w (dCoeff j w)) := by abel
        _ = eOp j (hOp i (fWord j w) + dCoeff i w • fWord j w) +
            -(A₀ i j • Finsupp.single w (dCoeff j w)) := by rw [h2, h3]
        _ = eOp j (-(A₀ i j • fWord j w)) +
            -(A₀ i j • Finsupp.single w (dCoeff j w)) := by rw [ih]
        _ = -(A₀ i j • eOp j (fWord j w) +
            A₀ i j • Finsupp.single w (dCoeff j w)) := by rw [map_neg, map_smul]; abel
    · simp only [hjk, ite_false, map_zero, add_zero, smul_zero]
      rw [h2, ih, map_neg, map_smul]

noncomputable local instance : LieRing (Module.End ℝ TMod) := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℝ (Module.End ℝ TMod) := LieAlgebra.ofAssociativeAlgebra

private noncomputable def vermaFreeHom :
    FreeLieAlgebra ℝ (GKMGen (Fin 2)) →ₗ⁅ℝ⁆ Module.End ℝ TMod :=
  FreeLieAlgebra.lift ℝ fun g => match g with
    | Sum.inl i => eOp i
    | Sum.inr (Sum.inl i) => fOp i
    | Sum.inr (Sum.inr i) => hOp i

private lemma vermaFreeHom_tildeIdeal : tildeIdeal A₀ ≤ vermaFreeHom.ker := by
  rw [tildeIdeal, LieSubmodule.lieSpan_le]
  intro x hx
  change vermaFreeHom x = 0
  have ext_single : ∀ (P : Module.End ℝ TMod),
      (∀ w : Word, P (Finsupp.single w 1) = 0) → P = 0 := by
    intro P hP
    exact Finsupp.lhom_ext' fun w => LinearMap.ext_ring (hP w)
  rcases hx with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · apply ext_single; intro w
    simp only [LieHom.map_lie, vermaFreeHom, hFree, FreeLieAlgebra.lift_of_apply, Ring.lie_def,
      LinearMap.sub_apply, Module.End.mul_apply, hOp_single, mul_one]
    rw [← Finsupp.single_sub]
    have : -(dCoeff i w) * -(dCoeff j w) - -(dCoeff j w) * -(dCoeff i w) = 0 := by ring
    rw [this, Finsupp.single_zero]
  · apply ext_single; intro w
    simp only [map_sub, LieHom.map_lie, map_smul, vermaFreeHom, hFree, eFree,
      FreeLieAlgebra.lift_of_apply, Ring.lie_def, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, eOp_single, hOp_single, dCoeff_cons, Finsupp.smul_single,
      smul_eq_mul, mul_one, A₀, Matrix.of_apply]
    rw [← Finsupp.single_sub, ← Finsupp.single_sub]
    have : -(bMat i j + dCoeff i w) - -dCoeff i w - -bMat i j = 0 := by ring
    rw [this, Finsupp.single_zero]
  · apply ext_single; intro w
    simp only [map_add, LieHom.map_lie, map_smul, vermaFreeHom, hFree, fFree,
      FreeLieAlgebra.lift_of_apply, Ring.lie_def, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.mul_apply, fOp_single, one_smul]
    have h := hOp_fWord i j w
    rw [h, neg_smul, neg_add_cancel]
  · apply ext_single; intro w
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, map_sub, LieHom.map_lie, vermaFreeHom, eFree, fFree, hFree,
        FreeLieAlgebra.lift_of_apply, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
        eOp_single, fOp_single, one_smul, fWord, hOp_single, mul_one]
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finsupp.single_neg, sub_self]
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ite_false, sub_zero, LieHom.map_lie, vermaFreeHom, eFree, fFree,
        FreeLieAlgebra.lift_of_apply, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
        eOp_single, fOp_single, one_smul, fWord, add_zero, sub_self]

private noncomputable def vermaHom : TildeGKM A₀ →ₗ⁅ℝ⁆ Module.End ℝ TMod where
  toFun := fun x => Quotient.liftOn' x vermaFreeHom (fun a b hab => by
    have hmk : (LieSubmodule.Quotient.mk a : TildeGKM A₀) = LieSubmodule.Quotient.mk b :=
      Quotient.sound hab
    have h0 : (LieSubmodule.Quotient.mk (a - b) : TildeGKM A₀) = 0 := sub_eq_zero.mpr hmk
    have hmem : a - b ∈ tildeIdeal A₀ := tilde_mk_eq_zero.mp h0
    have hv0 : vermaFreeHom (a - b) = 0 := vermaFreeHom_tildeIdeal hmem
    rw [map_sub, sub_eq_zero] at hv0
    exact hv0)
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    exact map_add vermaFreeHom a b
  map_smul' r x := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact map_smul vermaFreeHom r a
  map_lie' := fun {x y} => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    exact LieHom.map_lie vermaFreeHom a b

private lemma vermaHom_e (i : Fin 2) : vermaHom (eTilde i) = eOp i := by
  change vermaFreeHom (eFree i) = eOp i
  simp [vermaFreeHom, eFree]

private lemma vermaHom_f (i : Fin 2) : vermaHom (fTilde i) = fOp i := by
  change vermaFreeHom (fFree i) = fOp i
  simp [vermaFreeHom, fFree]

private lemma vermaHom_h (i : Fin 2) : vermaHom (hTilde₀ i) = hOp i := by
  change vermaFreeHom (hFree i) = hOp i
  simp [vermaFreeHom, hFree]

-- Shapovalov form on TMod
private noncomputable def shap : Word → TMod →ₗ[ℝ] ℝ
  | [] => Finsupp.lapply []
  | i :: u => (shap u).comp (fOp i)

private noncomputable def shapBilin (x y : TMod) : ℝ :=
  x.sum (fun u r => r * shap u y)

private lemma shapBilin_eOp (i : Fin 2) (x y : TMod) :
    shapBilin (eOp i x) y = shapBilin x (fOp i y) := by
  refine Finsupp.induction_linear x (by simp [shapBilin]) ?_ ?_
  · intro a b ha hb
    simp only [map_add, shapBilin] at ha hb ⊢
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), ha, hb]
  · intro u r
    simp only [eOp_single, shapBilin]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [shap]

-- Explicit expansion of fWord a (List.ofFn v)
private lemma fWord_ofFn (a : Fin 2) : ∀ {k : ℕ} (v : Fin (k + 1) → Fin 2),
    fWord a (List.ofFn v) =
      ∑ p : Fin (k + 1), if a = v p then
        Finsupp.single (List.ofFn (v ∘ p.succAbove))
          (1 + ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) => p < q), bMat a (v q))
      else 0
  | 0, v => by
    simp only [List.ofFn_succ, List.ofFn_zero, fWord, map_zero, zero_add,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, dCoeff, List.map_nil, List.sum_nil]
    have hfilt : Finset.univ.filter (fun q : Fin 1 => (0 : Fin 1) < q) = ∅ := by
      ext q; simp [Fin.eq_zero q]
    rw [hfilt, Finset.sum_empty, add_zero]
    rfl
  | k + 1, v => by
    rw [List.ofFn_succ, fWord, fWord_ofFn a (fun i => v i.succ), map_sum, add_comm]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · by_cases h : a = v 0
      · simp only [h, ite_true]
        congr 1
        unfold dCoeff
        congr 1
        rw [List.map_ofFn, List.sum_ofFn]
        symm
        refine Finset.sum_bij (fun (q : Fin (k + 2)) hq => q.pred (by
          have hlt : (0 : Fin (k + 2)) < q := (Finset.mem_filter.mp hq).2
          exact ne_of_gt hlt)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro q₁ hq₁ q₂ hq₂ heq
          have h1 : q₁ ≠ 0 := ne_of_gt (Finset.mem_filter.mp hq₁).2
          have h2 : q₂ ≠ 0 := ne_of_gt (Finset.mem_filter.mp hq₂).2
          rw [← Fin.succ_pred q₁ h1, ← Fin.succ_pred q₂ h2, heq]
        · intro i _
          exact ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos i⟩,
            Fin.pred_succ i⟩
        · intro q hq
          have h1 : q ≠ 0 := ne_of_gt (Finset.mem_filter.mp hq).2
          simp [Function.comp, Fin.succ_pred q h1]
      · simp [h]
    · apply Finset.sum_congr rfl
      intro p _
      by_cases h : a = v p.succ
      · simp only [h, ite_true, eOp_single]
        congr 1
        · rw [List.ofFn_succ]; simp [Function.comp]; rfl
        · congr 1
          refine Finset.sum_bij (fun (q : Fin (k + 1)) _ => q.succ) ?_ ?_ ?_ ?_
          · intro q hq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hq).2⟩
          · intro _ _ _ _ heq; exact Fin.succ_injective _ heq
          · intro q hq
            have hlt : p.succ < q := (Finset.mem_filter.mp hq).2
            have hne : q ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos p) hlt)
            refine ⟨q.pred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred q hne⟩
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred q hne]; exact hlt
          · intro _ _; rfl
      · simp [h]

-- Order-preserving decomposition of Perm (Fin (k + 1)) into (p, σ') via p.succAbove
private noncomputable def mkPerm {k : ℕ} (p : Fin (k + 1)) (σ' : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.cases p (fun i => p.succAbove (σ' i)))
    (Finite.injective_iff_bijective.mp fun a b hab => by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cases_zero, Fin.cases_succ] at hab
          exact (p.succAbove_ne (σ' j) hab.symm).elim
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ] at hab
          exact (p.succAbove_ne (σ' i) hab).elim
        | succ j =>
          simp only [Fin.cases_succ] at hab
          exact congrArg Fin.succ (σ'.injective (p.succAbove_right_injective hab)))

private noncomputable def decompPerm {k : ℕ} :
    Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (fun x => mkPerm x.1 x.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨p₁, σ₁⟩ ⟨p₂, σ₂⟩ h => by
      have hp : p₁ = p₂ := by
        have h0 := congrArg (fun σ : Equiv.Perm (Fin (k + 1)) => σ 0) h
        simpa [mkPerm] using h0
      subst hp
      have hσ : σ₁ = σ₂ := by
        ext i
        have hi := congrArg (fun σ : Equiv.Perm (Fin (k + 1)) => σ i.succ) h
        simp only [mkPerm, Equiv.ofBijective_apply, Fin.cases_succ] at hi
        exact congrArg Fin.val (p₁.succAbove_right_injective hi)
      exact Prod.ext rfl hσ,
      by simp [Fintype.card_perm, Nat.factorial_succ]⟩)

-- Permutation formula for shap (List.ofFn u) (single (List.ofFn v) 1)
private lemma shap_perm_formula : ∀ {k : ℕ} (u v : Fin k → Fin 2),
    shap (List.ofFn u) (Finsupp.single (List.ofFn v) 1) =
      ∑ σ : Equiv.Perm (Fin k),
        if ∀ r, u r = v (σ r) then
          ∏ r : Fin k,
            (1 + ∑ s ∈ Finset.univ.filter (fun s : Fin k => r < s ∧ σ r < σ s),
              bMat (u r) (u s))
        else 0
  | 0, u, v => by
    simp [shap, Finsupp.lapply_apply, List.ofFn_zero]
  | k + 1, u, v => by
    rw [List.ofFn_succ, shap, LinearMap.comp_apply, fOp_single, one_smul, fWord_ofFn, map_sum]
    rw [← Equiv.sum_comp decompPerm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : u 0 = v p
    · simp only [hp, ite_true]
      have hsc : shap (List.ofFn (fun i => u i.succ))
          (Finsupp.single (List.ofFn (v ∘ p.succAbove))
            (1 + ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) => p < q), bMat (v p) (v q))) =
          (1 + ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) => p < q), bMat (v p) (v q)) *
            shap (List.ofFn (fun i => u i.succ))
              (Finsupp.single (List.ofFn (v ∘ p.succAbove)) 1) := by
        have hsm : Finsupp.single (List.ofFn (v ∘ p.succAbove))
            (1 + ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) => p < q), bMat (v p) (v q)) =
            (1 + ∑ q ∈ Finset.univ.filter (fun q : Fin (k + 1) => p < q), bMat (v p) (v q)) •
              Finsupp.single (List.ofFn (v ∘ p.succAbove)) 1 := by
          simp [Finsupp.smul_single]
        rw [hsm, map_smul, smul_eq_mul]
      rw [hsc, shap_perm_formula (fun i => u i.succ) (v ∘ p.succAbove), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ' _
      let σ : Equiv.Perm (Fin (k + 1)) := decompPerm (p, σ')
      have hσ0 : σ 0 = p := by simp [σ, decompPerm, mkPerm]
      have hσs : ∀ i : Fin k, σ i.succ = p.succAbove (σ' i) := by
        intro i; simp [σ, decompPerm, mkPerm]
      have hiff : (∀ r : Fin (k + 1), u r = v (σ r)) ↔
          (∀ i : Fin k, u i.succ = v (p.succAbove (σ' i))) := by
        constructor
        · intro h i; have := h i.succ; rwa [hσs] at this
        · intro h r
          refine Fin.cases ?_ ?_ r
          · rwa [hσ0]
          · intro i; rw [hσs]; exact h i
      by_cases hmatch : ∀ i : Fin k, u i.succ = v (p.succAbove (σ' i))
      · have hmatch' : ∀ r : Fin (k + 1), u r = v (σ r) := hiff.mpr hmatch
        simp only [Function.comp_apply]
        rw [if_pos hmatch, if_pos hmatch', Fin.prod_univ_succ]
        congr 1
        · congr 1
          refine Finset.sum_bij (fun (q : Fin (k + 1)) _ => σ.symm q) ?_ ?_ ?_ ?_
          · intro q hq
            have hlt : p < q := (Finset.mem_filter.mp hq).2
            have hne0 : σ.symm q ≠ 0 := fun h => by
              have : q = σ 0 := by rw [← h, Equiv.apply_symm_apply]
              rw [hσ0] at this; exact (ne_of_gt hlt) this
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.pos_of_ne_zero hne0, by rw [hσ0, Equiv.apply_symm_apply]; exact hlt⟩
          · intro _ _ _ _ heq; exact σ.symm.injective heq
          · intro s hs
            have hlt : σ 0 < σ s := (Finset.mem_filter.mp hs).2.2
            exact ⟨σ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ0 ▸ hlt⟩,
              Equiv.symm_apply_apply σ s⟩
          · intro q _
            rw [← hp, hmatch' (σ.symm q), Equiv.apply_symm_apply]
        · apply Finset.prod_congr rfl
          intro i _
          congr 1
          refine Finset.sum_bij (fun (s : Fin k) _ => s.succ) ?_ ?_ ?_ ?_
          · intro s hs
            have h1 := (Finset.mem_filter.mp hs).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr h1.1, ?_⟩
            rw [hσs, hσs]
            exact Fin.succAbove_lt_succAbove_iff.mpr h1.2
          · intro _ _ _ _ heq; exact Fin.succ_injective _ heq
          · intro s hs
            have h1 := (Finset.mem_filter.mp hs).2
            have hne0 : s ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) h1.1)
            refine ⟨s.pred hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
              Fin.succ_pred s hne0⟩
            · rw [← Fin.succ_lt_succ_iff, Fin.succ_pred s hne0]; exact h1.1
            · rw [← Fin.succAbove_lt_succAbove_iff (p := p), ← hσs, ← hσs, Fin.succ_pred s hne0]
              exact h1.2
          · intro _ _; rfl
      · have hmatch' : ¬ ∀ r : Fin (k + 1), u r = v (σ r) := fun h => hmatch (hiff.mp h)
        simp only [Function.comp_apply]
        rw [if_neg hmatch, if_neg hmatch', mul_zero]
    · simp only [hp, ite_false, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro σ' _
      have hne : ¬ ∀ r : Fin (k + 1), u r = v (decompPerm (p, σ') r) := by
        intro h
        have := h 0
        have h0 : decompPerm (p, σ') 0 = p := by simp [decompPerm, mkPerm]
        rw [h0] at this
        exact hp this
      rw [if_neg hne]

-- Forest bijection: k! * shap u v = ∑ F, forestWt F * forestCnt u F * forestCnt v F
private def edgeWt {k : ℕ} (col : Fin k → Fin 2) (x : Fin k) : Option (Fin k) → ℝ
  | none => 1
  | some y => bMat (col x) (col y)

private def forestWt {k : ℕ} (F : (Fin k → Fin 2) × (Fin k → Option (Fin k))) : ℝ :=
  ∏ x : Fin k, edgeWt F.1 x (F.2 x)

private def forestCnt {k : ℕ} (u : Fin k → Fin 2)
    (F : (Fin k → Fin 2) × (Fin k → Option (Fin k))) : ℕ :=
  (Finset.univ.filter (fun τ : Equiv.Perm (Fin k) =>
    (∀ x, F.1 x = u (τ x)) ∧ ∀ x y, F.2 x = some y → τ x < τ y)).card

private lemma forest_bijection {k : ℕ} (u v : Fin k → Fin 2) :
    (k.factorial : ℝ) * shap (List.ofFn u) (Finsupp.single (List.ofFn v) 1) =
      ∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
        forestWt F * (forestCnt u F : ℝ) * (forestCnt v F : ℝ) := by
  classical
  rw [shap_perm_formula]
  -- Expand each product over parent maps p : Fin k → Option (Fin k)
  have hprod_exp : ∀ σ : Equiv.Perm (Fin k),
      (∏ r : Fin k, (1 + ∑ s ∈ Finset.univ.filter (fun s : Fin k => r < s ∧ σ r < σ s),
        bMat (u r) (u s))) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → Option (Fin k) =>
          ∀ r s, p r = some s → r < s ∧ σ r < σ s),
        ∏ r : Fin k, edgeWt u r (p r) := by
    intro σ
    have hfactor : ∀ r : Fin k,
        (1 + ∑ s ∈ Finset.univ.filter (fun s : Fin k => r < s ∧ σ r < σ s), bMat (u r) (u s)) =
        ∑ o : {o : Option (Fin k) // o ∈ (Finset.univ : Finset (Option (Fin k))).filter
          (fun o => match o with | none => True | some s => r < s ∧ σ r < σ s)},
          edgeWt u r o.1 := by
      intro r
      rw [Finset.sum_coe_sort]
      have hnone : (none : Option (Fin k)) ∈ (Finset.univ : Finset (Option (Fin k))).filter
          (fun o => match o with | none => True | some s => r < s ∧ σ r < σ s) := by simp
      rw [← Finset.add_sum_erase _ _ hnone]
      simp only [edgeWt]
      congr 1
      refine Finset.sum_bij (fun s _ => some s) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨Option.some_ne_none s, Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
      · intro _ _ _ _ h; exact Option.some.inj h
      · intro o ho
        rw [Finset.mem_erase, Finset.mem_filter] at ho
        cases o with
        | none => exact (ho.1 rfl).elim
        | some s => exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho.2.2⟩, rfl⟩
      · intro _ _; rfl
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    -- Convert sum over pi of subtypes to sum over filtered functions
    let Tset := Finset.univ.filter (fun p : Fin k → Option (Fin k) =>
      ∀ r s, p r = some s → r < s ∧ σ r < σ s)
    refine Finset.sum_bij (fun f _ r => (f r).1) ?_ ?_ ?_ ?_
    · intro f _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun r s hrs => ?_⟩
      have hmem := (Finset.mem_filter.mp (f r).2).2
      dsimp only at hrs
      rw [hrs] at hmem; exact hmem
    · intro f₁ _ f₂ _ heq
      funext r; exact Subtype.ext (congrFun heq r)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      refine ⟨fun r => ⟨p r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Finset.mem_univ _, rfl⟩
      cases h : p r with
      | none => trivial
      | some s => exact hp' r s h
    · intro _ _; rfl
  -- Rewrite LHS as sum over triples (τ₁, σ, p)
  have hfac_eq : (k.factorial : ℝ) = ∑ _ : Equiv.Perm (Fin k), (1 : ℝ) := by
    simp [Fintype.card_perm]
  rw [hfac_eq, Finset.sum_mul]
  simp_rw [one_mul, hprod_exp]
  -- Rewrite RHS by expanding forestCnt u F * forestCnt v F into sum over (τ₁, τ₂)
  have hRHS : (∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
        forestWt F * (forestCnt u F : ℝ) * (forestCnt v F : ℝ)) =
      ∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
        ∑ τ₁ : Equiv.Perm (Fin k), ∑ τ₂ : Equiv.Perm (Fin k),
          if (∀ x, F.1 x = u (τ₁ x)) ∧ (∀ x y, F.2 x = some y → τ₁ x < τ₁ y) ∧
             (∀ x, F.1 x = v (τ₂ x)) ∧ (∀ x y, F.2 x = some y → τ₂ x < τ₂ y)
          then forestWt F else 0 := by
    apply Finset.sum_congr rfl
    intro F _
    unfold forestCnt
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Finset.mul_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ₁ _
    apply Finset.sum_congr rfl
    intro τ₂ _
    by_cases h1 : (∀ x, F.1 x = u (τ₁ x)) ∧ ∀ x y, F.2 x = some y → τ₁ x < τ₁ y
    · by_cases h2 : (∀ x, F.1 x = v (τ₂ x)) ∧ ∀ x y, F.2 x = some y → τ₂ x < τ₂ y
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩, mul_one, mul_one]
      · have h12 : ¬ ((∀ x, F.1 x = u (τ₁ x)) ∧ (∀ x y, F.2 x = some y → τ₁ x < τ₁ y) ∧
            (∀ x, F.1 x = v (τ₂ x)) ∧ (∀ x y, F.2 x = some y → τ₂ x < τ₂ y)) :=
          fun h => h2 ⟨h.2.2.1, h.2.2.2⟩
        rw [if_pos h1, if_neg h2, if_neg h12, mul_one, mul_zero]
    · have h12 : ¬ ((∀ x, F.1 x = u (τ₁ x)) ∧ (∀ x y, F.2 x = some y → τ₁ x < τ₁ y) ∧
          (∀ x, F.1 x = v (τ₂ x)) ∧ (∀ x y, F.2 x = some y → τ₂ x < τ₂ y)) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      rw [if_neg h1, if_neg h12, mul_zero, zero_mul]
  rw [hRHS]
  -- Flatten both sides to sums over concrete sigma/product types with an explicit bijection!
  -- LHS: sum over (τ₁, σ, p) where (∀ r, u r = v (σ r)) ∧ (∀ r s, p r = some s → r < s ∧ σ r < σ s)
  -- RHS: sum over ((col, par), τ₁, τ₂) where col = u ∘ τ₁ = v ∘ τ₂ ∧ par preserves τ₁ and τ₂
  have hLHS_flat :
      (∑ τ₁ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
        if ∀ r, u r = v (σ r) then
          ∑ p ∈ Finset.univ.filter (fun p : Fin k → Option (Fin k) =>
              ∀ r s, p r = some s → r < s ∧ σ r < σ s),
            ∏ r : Fin k, edgeWt u r (p r)
        else 0) =
      ∑ x : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) × (Fin k → Option (Fin k)),
        if (∀ r, u r = v (x.2.1 r)) ∧
           (∀ r s, x.2.2 r = some s → r < s ∧ x.2.1 r < x.2.1 s)
        then ∏ r : Fin k, edgeWt u r (x.2.2 r) else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro τ₁ _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro σ _
    by_cases h : ∀ r, u r = v (σ r)
    · rw [if_pos h, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p _
      by_cases hp : ∀ r s, p r = some s → r < s ∧ σ r < σ s
      · rw [if_pos hp, if_pos ⟨h, hp⟩]
      · rw [if_neg hp, if_neg (fun hh => hp hh.2)]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero; intro p _
      rw [if_neg (fun hh => h hh.1)]
  have hRHS_flat :
      (∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
        ∑ τ₁ : Equiv.Perm (Fin k), ∑ τ₂ : Equiv.Perm (Fin k),
          if (∀ x, F.1 x = u (τ₁ x)) ∧ (∀ x y, F.2 x = some y → τ₁ x < τ₁ y) ∧
             (∀ x, F.1 x = v (τ₂ x)) ∧ (∀ x y, F.2 x = some y → τ₂ x < τ₂ y)
          then forestWt F else 0) =
      ∑ y : ((Fin k → Fin 2) × (Fin k → Option (Fin k))) ×
            Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        if (∀ x, y.1.1 x = u (y.2.1 x)) ∧ (∀ x z, y.1.2 x = some z → y.2.1 x < y.2.1 z) ∧
           (∀ x, y.1.1 x = v (y.2.2 x)) ∧ (∀ x z, y.1.2 x = some z → y.2.2 x < y.2.2 z)
        then forestWt y.1 else 0 := by
    symm
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro F _
    rw [Fintype.sum_prod_type]
  rw [hLHS_flat, hRHS_flat, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun x _ => ((fun i => u (x.1 i), fun i => (x.2.2 (x.1 i)).map x.1.symm),
      x.1, x.2.1 * x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨huv, hp⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl, ?_, ?_, ?_⟩
    · intro i j hij
      cases h : x.2.2 (x.1 i) with
      | none => simp [h] at hij
      | some s =>
        simp only [h, Option.map_some, Option.some.injEq] at hij
        subst hij
        simpa using (hp (x.1 i) s h).1
    · intro i; simp [huv]
    · intro i j hij
      cases h : x.2.2 (x.1 i) with
      | none => simp [h] at hij
      | some s =>
        simp only [h, Option.map_some, Option.some.injEq] at hij
        subst hij
        simpa using (hp (x.1 i) s h).2
  · intro x₁ _ x₂ _ heq
    have hτ : x₁.1 = x₂.1 := congrArg (fun z => z.2.1) heq
    have hσ : x₁.2.1 = x₂.2.1 := by
      have h := congrArg (fun z => z.2.2) heq
      dsimp at h; rw [hτ] at h; exact mul_right_cancel h
    have hp : x₁.2.2 = x₂.2.2 := by
      have h := congrArg (fun z => z.1.2) heq
      dsimp at h; rw [hτ] at h
      funext r
      have hr := congrFun h (x₂.1.symm r)
      simp only [Equiv.apply_symm_apply] at hr
      have := congrArg (Option.map x₂.1) hr
      simpa [Option.map_map] using this
    exact Prod.ext hτ (Prod.ext hσ hp)
  · intro y hy
    obtain ⟨hcol_u, hpar_u, hcol_v, hpar_v⟩ := (Finset.mem_filter.mp hy).2
    let τ₁ := y.2.1
    let σ := y.2.2 * τ₁.symm
    let p : Fin k → Option (Fin k) := fun r => (y.1.2 (τ₁.symm r)).map τ₁
    refine ⟨(τ₁, σ, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro r
      have h1 := hcol_u (τ₁.symm r)
      have h2 := hcol_v (τ₁.symm r)
      simp only [σ, τ₁, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
      rw [← h1, h2]
    · intro r s hrs
      cases h : y.1.2 (τ₁.symm r) with
      | none => simp [p, h] at hrs
      | some z =>
        simp only [p, h, Option.map_some, Option.some.injEq] at hrs
        subst hrs
        constructor
        · have := hpar_u (τ₁.symm r) z h; simpa [τ₁] using this
        · have := hpar_v (τ₁.symm r) z h; simpa [σ, τ₁] using this
    · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl ?_)
      · funext i; exact (hcol_u i).symm
      · funext i; simp [p, Option.map_map]
      · ext i; simp [σ, τ₁]
  · intro x _
    unfold forestWt
    rw [← Equiv.prod_comp x.1 (fun r => edgeWt u r (x.2.2 r))]
    apply Finset.prod_congr rfl
    intro i _
    cases h : x.2.2 (x.1 i) with
    | none => simp [edgeWt, h]
    | some s => simp [edgeWt, h]

private lemma shapBilin_pos_of_len {k : ℕ} {x : TMod} (hx : x ≠ 0)
    (hlen : ∀ w ∈ x.support, w.length = k) : 0 < shapBilin x x := by
  classical
  -- Express shapBilin x x via words of length k (Fin k → Fin 2)
  let c : (Fin k → Fin 2) → ℝ := fun u => x (List.ofFn u)
  have hx_eq : x = ∑ u : Fin k → Fin 2, Finsupp.single (List.ofFn u) (c u) := by
    ext w
    rw [Finsupp.finsetSum_apply]
    by_cases hw : w ∈ x.support
    · have hwl : w.length = k := hlen w hw
      let u₀ : Fin k → Fin 2 := fun i => w.get ⟨i.val, by omega⟩
      have hu₀ : List.ofFn u₀ = w := by
        apply List.ext_getElem (by simp [hwl])
        intro n h1 h2; simp [u₀]
      rw [Finset.sum_eq_single u₀]
      · simp [c, hu₀]
      · intro u _ hne
        rw [Finsupp.single_apply, if_neg]
        intro heq; apply hne
        have : List.ofFn u = List.ofFn u₀ := heq.trans hu₀.symm
        exact List.ofFn_injective this
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hxw : x w = 0 := Finsupp.notMem_support_iff.mp hw
      rw [hxw]
      symm
      apply Finset.sum_eq_zero
      intro u _
      rw [Finsupp.single_apply]
      split_ifs with heq
      · simp [c, heq, hxw]
      · rfl
  have hB_eq : shapBilin x x =
      ∑ u : Fin k → Fin 2, ∑ v : Fin k → Fin 2,
        c u * c v * shap (List.ofFn u) (Finsupp.single (List.ofFn v) 1) := by
    conv_lhs => rw [hx_eq]
    unfold shapBilin
    have hsum_single : ∀ (f : (Fin k → Fin 2) → ℝ) (y : TMod),
        (∑ u : Fin k → Fin 2, Finsupp.single (List.ofFn u) (f u)).sum (fun w r => r * shap w y) =
        ∑ u : Fin k → Fin 2, f u * shap (List.ofFn u) y := by
      intro f y
      have : ∀ (S : Finset (Fin k → Fin 2)),
          (∑ u ∈ S, Finsupp.single (List.ofFn u) (f u)).sum (fun w r => r * shap w y) =
          ∑ u ∈ S, f u * shap (List.ofFn u) y := by
        intro S
        refine Finset.induction_on S (by simp) ?_
        intro a S ha ih
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => zero_mul _)
          (fun _ _ _ => add_mul _ _ _), Finsupp.sum_single_index (zero_mul _), ih,
          Finset.sum_insert ha]
      exact this Finset.univ
    rw [hsum_single]
    apply Finset.sum_congr rfl; intro u _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    have hsm : Finsupp.single (List.ofFn v) (c v) = c v • Finsupp.single (List.ofFn v) 1 := by
      simp [Finsupp.smul_single]
    rw [hsm, map_smul, smul_eq_mul]; ring
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  suffices hpos : 0 < (k.factorial : ℝ) * shapBilin x x from
    pos_of_mul_pos_right hpos hfac_pos.le
  rw [hB_eq, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hrewrite :
      (∑ u : Fin k → Fin 2, ∑ v : Fin k → Fin 2,
        (k.factorial : ℝ) * (c u * c v * shap (List.ofFn u) (Finsupp.single (List.ofFn v) 1))) =
      ∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
        forestWt F * (∑ u : Fin k → Fin 2, c u * (forestCnt u F : ℝ)) ^ 2 := by
    have h1 : ∀ u v : Fin k → Fin 2,
        (k.factorial : ℝ) * (c u * c v * shap (List.ofFn u) (Finsupp.single (List.ofFn v) 1)) =
        ∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
          forestWt F * (c u * (forestCnt u F : ℝ)) * (c v * (forestCnt v F : ℝ)) := by
      intro u v
      have hfb := forest_bijection u v
      calc (k.factorial : ℝ) * (c u * c v * shap (List.ofFn u) (Finsupp.single (List.ofFn v) 1))
          = c u * c v *
              ((k.factorial : ℝ) * shap (List.ofFn u) (Finsupp.single (List.ofFn v) 1)) := by
            ring
        _ = c u * c v * ∑ F, forestWt F * (forestCnt u F : ℝ) * (forestCnt v F : ℝ) := by rw [hfb]
        _ = ∑ F, forestWt F * (c u * (forestCnt u F : ℝ)) * (c v * (forestCnt v F : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro F _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : ∀ u : Fin k → Fin 2,
        (∑ v : Fin k → Fin 2, ∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
          forestWt F * (c u * (forestCnt u F : ℝ)) * (c v * (forestCnt v F : ℝ))) =
        ∑ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)), ∑ v : Fin k → Fin 2,
          forestWt F * (c u * (forestCnt u F : ℝ)) * (c v * (forestCnt v F : ℝ)) :=
      fun _ => Finset.sum_comm
    rw [Finset.sum_comm]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro F _
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    ring
  rw [hrewrite]
  have hwt_pos : ∀ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)), 0 < forestWt F := by
    intro F
    apply Finset.prod_pos
    intro i _
    cases h : F.2 i with
    | none => simp [edgeWt]
    | some j =>
      simp only [edgeWt, bMat]
      split_ifs <;> norm_num
  have hterm_nn : ∀ F : (Fin k → Fin 2) × (Fin k → Option (Fin k)),
      0 ≤ forestWt F * (∑ u : Fin k → Fin 2, c u * (forestCnt u F : ℝ)) ^ 2 :=
    fun F => mul_nonneg (hwt_pos F).le (sq_nonneg _)
  -- Find a word u₀ with c u₀ ≠ 0 and evaluate at the chain forest F₀
  have hex : ∃ u₀ : Fin k → Fin 2, c u₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    rw [hx_eq]
    apply Finset.sum_eq_zero; intro u _; simp [h u]
  obtain ⟨u₀, hu₀⟩ := hex
  let chainPar : Fin k → Option (Fin k) := fun i =>
    if h : i.val + 1 < k then some ⟨i.val + 1, h⟩ else none
  let F₀ : (Fin k → Fin 2) × (Fin k → Option (Fin k)) := (u₀, chainPar)
  have hchain_cnt : ∀ u : Fin k → Fin 2, forestCnt u F₀ = if u = u₀ then 1 else 0 := by
    intro u
    unfold forestCnt
    have hmono : ∀ τ : Equiv.Perm (Fin k),
        (∀ x y, chainPar x = some y → τ x < τ y) ↔ τ = 1 := by
      intro τ
      constructor
      · intro hlt
        have hstrict : StrictMono τ := by
          intro a b hab
          have hind : ∀ d : ℕ, ∀ i : Fin k, (h : i.val + d < k) →
              τ i ≤ τ ⟨i.val + d, h⟩ := by
            intro d
            induction d with
            | zero => intro i _; exact le_rfl
            | succ d ih =>
              intro i h
              have h1 : i.val + d < k := by omega
              have hstep : τ ⟨i.val + d, h1⟩ < τ ⟨i.val + d + 1, h⟩ :=
                hlt ⟨i.val + d, h1⟩ ⟨i.val + d + 1, h⟩ (by
                  dsimp only [chainPar]; exact dif_pos h)
              exact le_trans (ih i h1) hstep.le
          have hgap : a.val + (b.val - a.val) < k := by omega
          have h1 : a.val + 1 < k := by omega
          have hstep : τ a < τ ⟨a.val + 1, h1⟩ :=
            hlt a ⟨a.val + 1, h1⟩ (by simp [chainPar, h1])
          have hrest : τ ⟨a.val + 1, h1⟩ ≤ τ b := by
            have h2 : (a.val + 1) + (b.val - (a.val + 1)) < k := by omega
            have := hind (b.val - (a.val + 1)) ⟨a.val + 1, h1⟩ h2
            have heq : (⟨(a.val + 1) + (b.val - (a.val + 1)), h2⟩ : Fin k) = b :=
              Fin.ext (by dsimp; omega)
            rwa [heq] at this
          exact lt_of_lt_of_le hstep hrest
        exact Equiv.Perm.ext (fun i => by
          -- Any strictly monotone bijection Fin k → Fin k is the identity
          have hbij := τ.bijective
          have horder : ∀ n : ℕ, (hn : n < k) → (τ ⟨n, hn⟩).val = n := by
            intro n
            induction n using Nat.strong_induction_on with
            | h n ih =>
              intro hn
              have hge : n ≤ (τ ⟨n, hn⟩).val := by
                rcases n with _ | n
                · exact Nat.zero_le _
                · have hlt' := hstrict (show (⟨n, by omega⟩ : Fin k) < ⟨n + 1, hn⟩ from
                    Nat.lt_succ_self n)
                  have hprev := ih n (Nat.lt_succ_self n) (by omega)
                  omega
              have hle : (τ ⟨n, hn⟩).val ≤ n := by
                by_contra hgt
                have hgt' : n < (τ ⟨n, hn⟩).val := not_le.mp hgt
                let j := τ.symm ⟨n, hn⟩
                have hj : τ j = ⟨n, hn⟩ := Equiv.apply_symm_apply τ _
                have hj_lt : j.val < n := by
                  by_contra hge'
                  have hle' : (⟨n, hn⟩ : Fin k) ≤ j := not_lt.mp hge'
                  have := hstrict.monotone hle'
                  rw [hj] at this
                  exact not_lt.mpr this hgt'
                have hprev := ih j.val hj_lt j.isLt
                have : (τ j).val = j.val := by simpa using hprev
                rw [hj] at this; dsimp at this; omega
              exact le_antisymm hle hge
          exact Fin.ext (horder i.val i.isLt))
      · intro h; subst h
        intro x y hxy
        simp only [chainPar] at hxy
        split_ifs at hxy with hx
        · cases hxy; exact Nat.lt_succ_self x.val
    by_cases hu : u = u₀
    · subst u
      have hset : Finset.univ.filter (fun τ : Equiv.Perm (Fin k) =>
          (∀ x, u₀ x = u₀ (τ x)) ∧ ∀ x y, chainPar x = some y → τ x < τ y) = {1} := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact (hmono τ).mp h.2
        · intro h; subst h; exact ⟨fun _ => rfl, (hmono 1).mpr rfl⟩
      simp [F₀, hset]
    · have hset : Finset.univ.filter (fun τ : Equiv.Perm (Fin k) =>
          (∀ x, u₀ x = u (τ x)) ∧ ∀ x y, chainPar x = some y → τ x < τ y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        have h1 := (hmono τ).mp hτ.2
        subst h1
        exact hu (funext fun x => (hτ.1 x).symm)
      simp [F₀, hu, hset]
  have hF₀_pos : 0 < forestWt F₀ * (∑ u : Fin k → Fin 2, c u * (forestCnt u F₀ : ℝ)) ^ 2 := by
    have hsum : (∑ u : Fin k → Fin 2, c u * (forestCnt u F₀ : ℝ)) = c u₀ := by
      simp [hchain_cnt]
    rw [hsum]
    exact mul_pos (hwt_pos F₀) (sq_pos_of_ne_zero hu₀)
  exact lt_of_lt_of_le hF₀_pos
    (Finset.single_le_sum (fun F _ => hterm_nn F) (Finset.mem_univ F₀))

private lemma fOp_len {k : ℕ} (i : Fin 2) {x : TMod}
    (hlen : ∀ w ∈ x.support, w.length = k + 1) :
    ∀ w ∈ (fOp i x).support, w.length = k := by
  have hfw : ∀ (u : Word) (w : Word), w ∈ (fWord i u).support → w.length + 1 = u.length := by
    intro u
    induction u with
    | nil => simp [fWord]
    | cons j u ih =>
      intro w hw
      simp only [fWord] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
      · have he : ∃ v ∈ (fWord i u).support, w = j :: v := by
          unfold eOp at h1
          rw [Finsupp.lmapDomain_apply] at h1
          have := Finsupp.mapDomain_support h1
          rcases Finset.mem_image.mp this with ⟨v, hv, rfl⟩
          exact ⟨v, hv, rfl⟩
        obtain ⟨v, hv, rfl⟩ := he
        have := ih v hv
        simp; omega
      · by_cases hij : i = j
        · simp only [hij, ite_true] at h2
          have := Finsupp.support_single_subset h2
          rw [Finset.mem_singleton.mp this]; simp
        · simp [hij] at h2
  intro w hw
  have hsup : (fOp i x).support ⊆ x.support.biUnion (fun u => (fWord i u).support) := by
    intro v hv
    by_contra hnot
    have hzero : (fOp i x) v = 0 := by
      unfold fOp
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finsupp.smul_apply, smul_eq_mul]
      have : v ∉ (fWord i u).support := fun h => hnot (Finset.mem_biUnion.mpr ⟨u, hu, h⟩)
      rw [Finsupp.notMem_support_iff.mp this, mul_zero]
    exact Finsupp.mem_support_iff.mp hv hzero
  obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (hsup hw)
  have h1 := hfw u w hwu
  have h2 := hlen u hu
  omega

private noncomputable def iterFOp : Word → TMod → TMod
  | [], x => x
  | i :: l, x => fOp i (iterFOp l x)

private lemma exists_fOp_to_one : ∀ (k : ℕ) (x : TMod), x ≠ 0 →
    (∀ w ∈ x.support, w.length = k) →
    ∃ (l : Word) (c : ℝ), l.length = k ∧ c ≠ 0 ∧ iterFOp l x = Finsupp.single [] c
  | 0, x, hx, hlen => by
    refine ⟨[], x [], rfl, ?_, ?_⟩
    · intro h0
      apply hx; ext w
      by_cases hw : w ∈ x.support
      · have := List.eq_nil_of_length_eq_zero (hlen w hw); subst this; exact h0
      · exact Finsupp.notMem_support_iff.mp hw
    · ext w
      by_cases hw : w = []
      · subst hw; simp [iterFOp]
      · simp only [iterFOp, Finsupp.single_apply, if_neg (Ne.symm hw)]
        by_contra hne
        have := List.eq_nil_of_length_eq_zero (hlen w (Finsupp.mem_support_iff.mpr hne))
        exact hw this
  | k + 1, x, hx, hlen => by
    -- Split x = eOp 0 x₀ + eOp 1 x₁
    let x₀ : TMod := x.sum (fun w r => match w with | 0 :: u => Finsupp.single u r | _ => 0)
    let x₁ : TMod := x.sum (fun w r => match w with | 1 :: u => Finsupp.single u r | _ => 0)
    have hx_split : x = eOp 0 x₀ + eOp 1 x₁ := by
      have hterm : ∀ w ∈ x.support,
          Finsupp.single w (x w) =
            eOp 0 (match w with | 0 :: u => Finsupp.single u (x w) | _ => 0) +
            eOp 1 (match w with | 1 :: u => Finsupp.single u (x w) | _ => 0) := by
        intro w hw
        cases w with
        | nil => have := hlen [] hw; simp at this
        | cons j u =>
          fin_cases j <;> simp [eOp_single]
      conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      dsimp [x₀, x₁]; rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    have hpos : 0 < shapBilin x x := shapBilin_pos_of_len hx hlen
    have hB_split : shapBilin x x = shapBilin x₀ (fOp 0 x) + shapBilin x₁ (fOp 1 x) := by
      nth_rw 1 [hx_split]
      unfold shapBilin
      rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      exact congrArg₂ (· + ·) (shapBilin_eOp 0 x₀ x) (shapBilin_eOp 1 x₁ x)
    have hne : fOp 0 x ≠ 0 ∨ fOp 1 x ≠ 0 := by
      by_contra h; push Not at h
      have hz0 : ∀ z : TMod, shapBilin z 0 = 0 := fun z => by
        unfold shapBilin; simp
      rw [h.1, h.2, hz0, hz0, add_zero] at hB_split
      linarith
    rcases hne with h0 | h1
    · obtain ⟨l, c, hl, hc, heq⟩ := exists_fOp_to_one k (fOp 0 x) h0 (fOp_len 0 hlen)
      refine ⟨l ++ [0], c, by simp [hl], hc, ?_⟩
      have happ : ∀ (l₁ : Word) (z : TMod), iterFOp (l₁ ++ [0]) z = iterFOp l₁ (fOp 0 z) := by
        intro l₁; induction l₁ with
        | nil => intro z; rfl
        | cons a l₁ ih => intro z; simp [iterFOp, ih]
      rw [happ, heq]
    · obtain ⟨l, c, hl, hc, heq⟩ := exists_fOp_to_one k (fOp 1 x) h1 (fOp_len 1 hlen)
      refine ⟨l ++ [1], c, by simp [hl], hc, ?_⟩
      have happ : ∀ (l₁ : Word) (z : TMod), iterFOp (l₁ ++ [1]) z = iterFOp l₁ (fOp 1 z) := by
        intro l₁; induction l₁ with
        | nil => intro z; rfl
        | cons a l₁ ih => intro z; simp [iterFOp, ih]
      rw [happ, heq]

/-! ### Part 4: Associative word algebra on `TMod` and nonvanishing of `altBracket M` -/

private noncomputable def mulT (x y : TMod) : TMod :=
  x.sum (fun u a => y.sum (fun v b => Finsupp.single (u ++ v) (a * b)))

private lemma mulT_single (u v : Word) (a b : ℝ) :
    mulT (Finsupp.single u a) (Finsupp.single v b) = Finsupp.single (u ++ v) (a * b) := by
  simp [mulT]

private lemma mulT_add_left (x₁ x₂ y : TMod) : mulT (x₁ + x₂) y = mulT x₁ y + mulT x₂ y := by
  unfold mulT
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
    rw [← Finsupp.sum_add]; congr 1; ext v b; rw [add_mul, Finsupp.single_add])]

private lemma mulT_add_right (x y₁ y₂ : TMod) : mulT x (y₁ + y₂) = mulT x y₁ + mulT x y₂ := by
  unfold mulT
  have : ∀ u a, (y₁ + y₂).sum (fun v b => Finsupp.single (u ++ v) (a * b)) =
      y₁.sum (fun v b => Finsupp.single (u ++ v) (a * b)) +
      y₂.sum (fun v b => Finsupp.single (u ++ v) (a * b)) := fun u a =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, Finsupp.single_add])
  simp_rw [this, Finsupp.sum_add]

private lemma mulT_smul_left (r : ℝ) (x y : TMod) : mulT (r • x) y = r • mulT x y := by
  unfold mulT
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  apply Finsupp.sum_congr; intro u _
  rw [Finsupp.smul_sum]
  apply Finsupp.sum_congr; intro v _
  rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma mulT_smul_right (r : ℝ) (x y : TMod) : mulT x (r • y) = r • mulT x y := by
  unfold mulT
  rw [Finsupp.smul_sum]
  apply Finsupp.sum_congr; intro u _
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  apply Finsupp.sum_congr; intro v _
  rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul]; congr 1; ring

private lemma mulT_zero_left (y : TMod) : mulT 0 y = 0 := by simp [mulT]
private lemma mulT_zero_right (x : TMod) : mulT x 0 = 0 := by simp [mulT]

private lemma mulT_assoc (x y z : TMod) : mulT (mulT x y) z = mulT x (mulT y z) := by
  refine Finsupp.induction_linear x (by simp [mulT_zero_left])
    (fun a b ha hb => by simp [mulT_add_left, ha, hb]) ?_
  intro u a
  refine Finsupp.induction_linear y (by simp [mulT_zero_left, mulT_zero_right])
    (fun b c hb hc => by simp [mulT_add_left, mulT_add_right, hb, hc]) ?_
  intro v b
  refine Finsupp.induction_linear z (by simp [mulT_zero_right])
    (fun c d hc hd => by simp [mulT_add_right, hc, hd]) ?_
  intro w c
  simp only [mulT_single, List.append_assoc, mul_assoc]

private lemma mulT_one_right (x : TMod) : mulT x (Finsupp.single [] 1) = x := by
  refine Finsupp.induction_linear x (by simp [mulT_zero_left])
    (fun a b ha hb => by simp [mulT_add_left, ha, hb]) ?_
  intro u a; simp [mulT_single]

private lemma eOp_eq_mulT (i : Fin 2) (y : TMod) : eOp i y = mulT (Finsupp.single [i] 1) y := by
  refine Finsupp.induction_linear y (by simp [mulT_zero_right])
    (fun a b ha hb => by simp [mulT_add_right, ha, hb]) ?_
  intro v b; simp [eOp_single, mulT_single]

private noncomputable def commT (x y : TMod) : TMod := mulT x y - mulT y x

private lemma vermaHom_nPlus_mulT {x : TildeGKM A₀} (hx : x ∈ nPlus) :
    ∀ y : TMod, vermaHom x y = mulT (vermaHom x (Finsupp.single [] 1)) y := by
  let P : LieSubalgebra ℝ (TildeGKM A₀) :=
    { carrier := {x | ∀ y : TMod, vermaHom x y = mulT (vermaHom x (Finsupp.single [] 1)) y}
      add_mem' := fun ha hb y => by simp [ha y, hb y, mulT_add_left]
      zero_mem' := fun y => by simp [mulT_zero_left]
      smul_mem' := fun r _ ha y => by simp [ha y, mulT_smul_left]
      lie_mem' := fun {a b} ha hb y => by
        simp only [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply]
        have hsub : ∀ p q r : TMod, mulT (p - q) r = mulT p r - mulT q r := fun p q r => by
          rw [sub_eq_add_neg, mulT_add_left, ← neg_one_smul ℝ q, mulT_smul_left, neg_one_smul,
            ← sub_eq_add_neg]
        rw [ha (vermaHom b y), hb y, hb (vermaHom a y), ha y,
          ha (vermaHom b (Finsupp.single [] 1)), hb (vermaHom a (Finsupp.single [] 1)),
          hsub, mulT_assoc, mulT_assoc] }
  have hle : nPlus ≤ P := by
    rw [nPlus, LieSubalgebra.lieSpan_le]
    rintro _ (rfl | rfl) y <;> simp [vermaHom_e, eOp_eq_mulT, mulT_one_right]
  exact hle hx

private lemma vermaHom_lie_nPlus {a b : TildeGKM A₀} (ha : a ∈ nPlus) (hb : b ∈ nPlus) :
    vermaHom ⁅a, b⁆ (Finsupp.single [] 1) =
      commT (vermaHom a (Finsupp.single [] 1)) (vermaHom b (Finsupp.single [] 1)) := by
  simp only [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, commT]
  rw [vermaHom_nPlus_mulT ha (vermaHom b (Finsupp.single [] 1)),
    vermaHom_nPlus_mulT hb (vermaHom a (Finsupp.single [] 1))]

private noncomputable def uElem : ℕ → TildeGKM A₀
  | 0 => eTilde 1
  | r + 1 => ⁅eTilde 0, uElem r⁆

private lemma uElem_mem_nPlus : ∀ r : ℕ, uElem r ∈ nPlus
  | 0 => LieSubalgebra.subset_lieSpan (by simp [uElem])
  | r + 1 => nPlus.lie_mem (LieSubalgebra.subset_lieSpan (by simp)) (uElem_mem_nPlus r)

private lemma uElem_mem_wtSpace : ∀ r : ℕ, uElem r ∈ wtSpace (r, 1)
  | 0 => by change eTilde 1 ∈ wtSpace (0, 1); exact eTilde_mem_wtSpace 1
  | r + 1 => by
    change ⁅eTilde 0, uElem r⁆ ∈ wtSpace (((r + 1 : ℕ) : ℤ), 1)
    have h := lie_mem_wtSpace (eTilde_mem_wtSpace 0) (uElem_mem_wtSpace r)
    convert h using 2
    exact Prod.ext (by dsimp; push_cast; ring) (by norm_num)

private noncomputable def uT : ℕ → TMod
  | 0 => Finsupp.single [1] 1
  | r + 1 => commT (Finsupp.single [0] 1) (uT r)

private lemma vermaHom_uElem : ∀ r : ℕ, vermaHom (uElem r) (Finsupp.single [] 1) = uT r
  | 0 => by simp [uElem, uT, vermaHom_e, eOp_single]
  | r + 1 => by
    rw [uElem, vermaHom_lie_nPlus (LieSubalgebra.subset_lieSpan (by simp)) (uElem_mem_nPlus r),
      vermaHom_uElem r]
    simp [uT, vermaHom_e, eOp_single]

private lemma uT_support : ∀ (r : ℕ) (w : Word), w ∈ (uT r).support →
    ∃ j ≤ r, w = List.replicate (r - j) 0 ++ [1] ++ List.replicate j 0
  | 0, w, hw => by
    simp only [uT] at hw
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    exact ⟨0, le_rfl, by simpa using this⟩
  | r + 1, w, hw => by
    simp only [uT, commT, sub_eq_add_neg] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
    · -- w ∈ (mulT (single [0] 1) (uT r)).support
      have hsup : ∃ v ∈ (uT r).support, w = 0 :: v := by
        by_contra hnot
        have hz : mulT (Finsupp.single [0] 1) (uT r) w = 0 := by
          rw [mulT, Finsupp.sum_single_index (by simp), Finsupp.sum, Finsupp.finsetSum_apply]
          apply Finset.sum_eq_zero; intro v hv
          rw [Finsupp.single_apply, if_neg]
          intro heq; exact hnot ⟨v, hv, heq.symm⟩
        exact Finsupp.mem_support_iff.mp h1 hz
      obtain ⟨v, hv, rfl⟩ := hsup
      obtain ⟨j, hj, rfl⟩ := uT_support r v hv
      refine ⟨j, by omega, ?_⟩
      have : r + 1 - j = (r - j) + 1 := by omega
      rw [this, List.replicate_succ]; simp
    · rw [Finsupp.support_neg] at h2
      have hsup : ∃ v ∈ (uT r).support, w = v ++ [0] := by
        by_contra hnot
        have hz : mulT (uT r) (Finsupp.single [0] 1) w = 0 := by
          rw [mulT, Finsupp.sum, Finsupp.finsetSum_apply]
          apply Finset.sum_eq_zero; intro v hv
          rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply, if_neg]
          intro heq; exact hnot ⟨v, hv, heq.symm⟩
        exact Finsupp.mem_support_iff.mp h2 hz
      obtain ⟨v, hv, rfl⟩ := hsup
      obtain ⟨j, hj, rfl⟩ := uT_support r v hv
      refine ⟨j + 1, by omega, ?_⟩
      have : r + 1 - (j + 1) = r - j := by omega
      rw [this, List.replicate_succ']; simp [List.append_assoc]

private lemma uT_coeff_top : ∀ r : ℕ, (uT r) (List.replicate r 0 ++ [1]) = 1
  | 0 => by simp [uT]
  | r + 1 => by
    simp only [uT, commT, Finsupp.sub_apply]
    have hL : mulT (Finsupp.single [0] 1) (uT r) (List.replicate (r + 1) 0 ++ [1]) = 1 := by
      rw [mulT, Finsupp.sum_single_index (by simp), Finsupp.sum, Finsupp.finsetSum_apply]
      have hmem : List.replicate r 0 ++ [1] ∈ (uT r).support :=
        Finsupp.mem_support_iff.mpr (by rw [uT_coeff_top r]; norm_num)
      rw [Finset.sum_eq_single (List.replicate r 0 ++ [1])]
      · simp [List.replicate_succ, uT_coeff_top r]
      · intro v _ hne
        rw [Finsupp.single_apply, if_neg]
        intro heq
        apply hne
        have : (0 :: v : Word) = 0 :: (List.replicate r 0 ++ [1]) := by
          simpa [List.replicate_succ] using heq
        exact (List.cons.inj this).2
      · intro h; exact (h hmem).elim
    have hR : mulT (uT r) (Finsupp.single [0] 1) (List.replicate (r + 1) 0 ++ [1]) = 0 := by
      rw [mulT, Finsupp.sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero; intro v _
      rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply, if_neg]
      intro heq
      have := congrArg List.getLast? heq
      simp at this
    rw [hL, hR, sub_zero]

private noncomputable def iterCommT : {M : ℕ} → (Fin M → TMod) → TMod → TMod
  | 0, _, y => y
  | _ + 1, x, y => commT (x 0) (iterCommT (fun i => x i.succ) y)

private lemma mulT_apply (x y : TMod) (w : Word) :
    mulT x y w = ∑ u ∈ x.support, ∑ v ∈ y.support, if u ++ v = w then x u * y v else 0 := by
  unfold mulT
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl; intro u _
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl; intro v _
  rw [Finsupp.single_apply]

private def targetBlock (m : ℕ) : Word :=
  (List.range m).reverse.flatMap (fun r => List.replicate (r + 1) 0 ++ [1])

private lemma targetBlock_succ (m : ℕ) :
    targetBlock (m + 1) = List.replicate (m + 1) 0 ++ [1] ++ targetBlock m := by
  simp [targetBlock, List.range_succ, List.append_assoc]

private lemma mulT_uT_right_zero_of_ends_11 {r : ℕ} (hr : 1 ≤ r) (z : TMod) (w : Word)
    (hw : ∃ p, w = p ++ [1, 1]) :
    mulT z (uT r) w = 0 := by
  rw [mulT_apply]
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro v hv
  split_ifs with heq
  · obtain ⟨j, hj, rfl⟩ := uT_support r v hv
    obtain ⟨p, hp⟩ := hw
    rw [hp] at heq
    by_cases hj0 : j = 0
    · subst hj0
      have hlen : 1 ≤ r - 0 := by omega
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - 0 ≠ 0)
      rw [hr', List.replicate_succ'] at heq
      -- heq says u ++ (replicate r' 0 ++ [0]) ++ [1] ++ [] = p ++ [1, 1]
      have hrev := congrArg List.reverse heq
      simp [List.append_assoc] at hrev
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [List.replicate_succ'] at heq
      have hrev := congrArg List.reverse heq
      simp [List.append_assoc] at hrev
  · rfl

private lemma iterCommT_uT_coeff : ∀ {M : ℕ} (f : Fin M → ℕ),
    (∀ i, 1 ≤ f i ∧ f i ≤ M) → Function.Injective f →
    iterCommT (fun i => uT (f i)) (Finsupp.single [1] 1) (targetBlock M ++ [1]) =
      if ∀ i : Fin M, f i = M - i.val then 1 else 0
  | 0, f, _, _ => by
    simp [iterCommT, targetBlock]
  | M + 1, f, hf, hinj => by
    simp only [iterCommT, commT, Finsupp.sub_apply]
    have hR : mulT (iterCommT (fun i => uT (f i.succ)) (Finsupp.single [1] 1))
        (uT (f 0)) (targetBlock (M + 1) ++ [1]) = 0 := by
      apply mulT_uT_right_zero_of_ends_11 (hf 0).1
      -- targetBlock (M + 1) ++ [1] ends in [1, 1]!
      have hend : ∀ m : ℕ, ∃ p, targetBlock (m + 1) = p ++ [1] := by
        intro m
        induction m with
        | zero => exact ⟨[0], by simp [targetBlock]⟩
        | succ m ih =>
          obtain ⟨p, hp⟩ := ih
          exact ⟨List.replicate (m + 2) 0 ++ [1] ++ p, by
            rw [targetBlock_succ, hp]; simp only [List.append_assoc]⟩
      obtain ⟨p, hp⟩ := hend M
      exact ⟨p, by rw [hp, List.append_assoc]; rfl⟩
    rw [hR, sub_zero, mulT_apply]
    -- Every u ∈ (uT (f 0)).support is replicate (f 0 - j) 0 ++ [1] ++ replicate j 0
    -- Matching against targetBlock (M + 1) ++ [1] = replicate (M + 1) 0 ++ [1] ++ targetBlock M
    -- ++ [1] forces f 0 - j = M + 1, hence f 0 = M + 1 and j = 0!
    have hlead : ∀ (a b : ℕ) (t₁ t₂ : Word),
        List.replicate a 0 ++ ([1] ++ t₁) = List.replicate b 0 ++ ([1] ++ t₂) →
        a = b ∧ t₁ = t₂ := by
      intro a
      induction a with
      | zero =>
        intro b t₁ t₂ h
        cases b with
        | zero => simpa using h
        | succ b => simp [List.replicate_succ] at h
      | succ a ih =>
        intro b t₁ t₂ h
        cases b with
        | zero => simp [List.replicate_succ] at h
        | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
          obtain ⟨hab, ht⟩ := ih b t₁ t₂ h.2
          exact ⟨congrArg Nat.succ hab, ht⟩
    by_cases hf0 : f 0 = M + 1
    · have htail_le : ∀ i : Fin M, 1 ≤ f i.succ ∧ f i.succ ≤ M := by
        intro i
        have hne : f i.succ ≠ M + 1 := fun h =>
          Fin.succ_ne_zero i (hinj (h.trans hf0.symm))
        have hle := (hf i.succ).2
        exact ⟨(hf i.succ).1, by omega⟩
      have htail_inj : Function.Injective (fun i : Fin M => f i.succ) :=
        fun a b h => Fin.succ_injective _ (hinj h)
      have hih := iterCommT_uT_coeff (fun i : Fin M => f i.succ) htail_le htail_inj
      have hiff : (∀ i : Fin (M + 1), f i = M + 1 - i.val) ↔
          (∀ i : Fin M, f i.succ = M - i.val) := by
        constructor
        · intro h i; have := h i.succ; dsimp at this; omega
        · intro h i
          refine Fin.cases ?_ ?_ i
          · simp [hf0]
          · intro j; have := h j; dsimp; omega
      have htop_u : List.replicate (M + 1) 0 ++ [1] ∈ (uT (f 0)).support := by
        rw [hf0]; exact Finsupp.mem_support_iff.mpr (by rw [uT_coeff_top]; norm_num)
      rw [Finset.sum_eq_single (List.replicate (M + 1) 0 ++ [1])]
      · rw [hf0, uT_coeff_top]
        have hv_eq : ∀ v : Word,
            (List.replicate (M + 1) 0 ++ [1] ++ v = targetBlock (M + 1) ++ [1]) ↔
            (v = targetBlock M ++ [1]) := by
          intro v
          rw [targetBlock_succ, List.append_assoc (List.replicate (M + 1) 0 ++ [1]),
            List.append_right_inj]
        by_cases hmem : targetBlock M ++ [1] ∈
            (iterCommT (fun i => uT (f i.succ)) (Finsupp.single [1] 1)).support
        · rw [Finset.sum_eq_single (targetBlock M ++ [1])]
          · simp only [hv_eq, ite_true, one_mul, hih, hiff]
          · intro v _ hne; rw [if_neg ((hv_eq v).not.mpr hne)]
          · intro h; exact (h hmem).elim
        · have hz : iterCommT (fun i => uT (f i.succ)) (Finsupp.single [1] 1)
              (targetBlock M ++ [1]) = 0 := Finsupp.notMem_support_iff.mp hmem
          have hsum0 : (∑ v ∈ (iterCommT (fun i => uT (f i.succ))
              (Finsupp.single [1] 1)).support,
              if List.replicate (M + 1) 0 ++ [1] ++ v = targetBlock (M + 1) ++ [1]
              then 1 * iterCommT (fun i => uT (f i.succ)) (Finsupp.single [1] 1) v else 0) = 0 := by
            apply Finset.sum_eq_zero; intro v hv
            rw [if_neg]; intro heq
            exact hmem ((hv_eq v).mp heq ▸ hv)
          rw [hsum0]
          calc (0 : ℝ) = iterCommT (fun i => uT (f i.succ)) (Finsupp.single [1] 1)
                (targetBlock M ++ [1]) := hz.symm
            _ = if ∀ i : Fin (M + 1), f i = M + 1 - i.val then 1 else 0 := by
              simp only [hih, hiff]
      · intro u hu hne
        apply Finset.sum_eq_zero; intro v _
        rw [if_neg]; intro heq
        obtain ⟨j, hj, rfl⟩ := uT_support (f 0) u hu
        simp only [targetBlock_succ, List.append_assoc] at heq
        obtain ⟨hsub, _⟩ := hlead (f 0 - j) (M + 1) _ _ heq
        have hj0 : j = 0 := by omega
        subst hj0; rw [hf0] at hne; simp at hne
      · intro h; exact (h htop_u).elim
    · have hnot : ¬ ∀ i : Fin (M + 1), f i = M + 1 - i.val := fun h => hf0 (by simpa using h 0)
      simp only [hnot, ite_false]
      apply Finset.sum_eq_zero; intro u hu
      apply Finset.sum_eq_zero; intro v _
      rw [if_neg]; intro heq
      obtain ⟨j, hj, rfl⟩ := uT_support (f 0) u hu
      simp only [targetBlock_succ, List.append_assoc] at heq
      obtain ⟨hsub, _⟩ := hlead (f 0 - j) (M + 1) _ _ heq
      have := (hf 0).2
      omega

private lemma iterAd_mem_nPlus : ∀ {M : ℕ} (x : Fin M → TildeGKM A₀) (y : TildeGKM A₀),
    (∀ i, x i ∈ nPlus) → y ∈ nPlus → iterAd x y ∈ nPlus
  | 0, _, _, _, hy => hy
  | _ + 1, x, y, hx, hy => nPlus.lie_mem (hx 0) (iterAd_mem_nPlus (fun i => x i.succ) y
      (fun i => hx i.succ) hy)

private lemma vermaHom_iterAd_nPlus' : ∀ {M : ℕ} (x : Fin M → TildeGKM A₀) (y : TildeGKM A₀),
    (∀ i, x i ∈ nPlus) → y ∈ nPlus →
    vermaHom (iterAd x y) (Finsupp.single [] 1) =
      iterCommT (fun i => vermaHom (x i) (Finsupp.single [] 1))
        (vermaHom y (Finsupp.single [] 1))
  | 0, _, _, _, _ => rfl
  | _ + 1, x, y, hx, hy => by
    rw [iterAd, vermaHom_lie_nPlus (hx 0) (iterAd_mem_nPlus _ _ (fun i => hx i.succ) hy),
      vermaHom_iterAd_nPlus' (fun i => x i.succ) y (fun i => hx i.succ) hy]
    rfl

private lemma altBracket_uElem_not_mem_radical (M : ℕ) :
    altBracket (fun i : Fin M => uElem (i.val + 1)) (eTilde 1) ∉ gkmRadical A₀ := by
  let z : TildeGKM A₀ := altBracket (fun i : Fin M => uElem (i.val + 1)) (eTilde 1)
  -- Step 1: z ∈ wtSpace W for a single positive weight W = (M*(M+1)/2, M+1)
  have hz_wt : z ∈ wtSpace (∑ i : Fin M, ((i.val + 1 : ℤ), (1 : ℤ)) + (0, 1)) := by
    unfold z altBracket
    apply (wtSpace _).sum_mem
    intro σ _
    apply (wtSpace _).smul_mem
    have hiter : ∀ {n : ℕ} (x : Fin n → TildeGKM A₀) (w : Fin n → ℤ × ℤ) (y : TildeGKM A₀)
        (wy : ℤ × ℤ), (∀ i, x i ∈ wtSpace (w i)) → y ∈ wtSpace wy →
        iterAd x y ∈ wtSpace ((∑ i : Fin n, w i) + wy) := by
      intro n
      induction n with
      | zero => intro _ _ y wy _ hy; simpa [iterAd] using hy
      | succ n ih =>
        intro x w y wy hx hy
        simp only [iterAd, Fin.sum_univ_succ]
        have h := lie_mem_wtSpace (hx 0)
          (ih (fun i : Fin n => x i.succ) (fun i : Fin n => w i.succ) y wy
            (fun i => hx i.succ) hy)
        have heq : w 0 + ((∑ i : Fin n, w i.succ) + wy) = (w 0 + ∑ i : Fin n, w i.succ) + wy := by
          ext <;> dsimp <;> ring
        rwa [heq] at h
    have hmem := hiter (fun i => uElem ((σ i).val + 1))
      (fun i => (((σ i).val + 1 : ℤ), (1 : ℤ))) (eTilde 1) (0, 1)
      (fun i => by simpa using uElem_mem_wtSpace ((σ i).val + 1))
      (by simpa using eTilde_mem_wtSpace 1)
    have hperm : (∑ i : Fin M, (((σ i).val + 1 : ℤ), (1 : ℤ))) =
        ∑ i : Fin M, ((i.val + 1 : ℤ), (1 : ℤ)) :=
      Equiv.sum_comp σ (fun i : Fin M => ((i.val + 1 : ℤ), (1 : ℤ)))
    rwa [hperm] at hmem
  -- Step 2: compute vermaHom z (single [] 1) and show its coefficient at targetBlock M ++ [1] is ±1
  let vz : TMod := vermaHom z (Finsupp.single [] 1)
  have hvz_coeff : vz (targetBlock M ++ [1]) ≠ 0 := by
    dsimp [vz, z]
    rw [altBracket_map vermaHom]
    unfold altBracket
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin M),
        iterAd (fun i => vermaHom (uElem ((σ i).val + 1))) (vermaHom (eTilde 1))
          (Finsupp.single [] 1) =
        iterCommT (fun i => uT ((σ i).val + 1)) (Finsupp.single [1] 1) := by
      intro σ
      rw [← iterAd_map vermaHom, vermaHom_iterAd_nPlus' _ _
        (fun i => uElem_mem_nPlus _) (LieSubalgebra.subset_lieSpan (by simp))]
      congr 1
      · funext i; exact vermaHom_uElem _
      · simp [vermaHom_e, eOp_single]
    simp_rw [hterm]
    have hcoeff : ∀ σ : Equiv.Perm (Fin M),
        iterCommT (fun i => uT ((σ i).val + 1)) (Finsupp.single [1] 1)
          (targetBlock M ++ [1]) =
        if ∀ i : Fin M, (σ i).val + 1 = M - i.val then 1 else 0 := by
      intro σ
      exact iterCommT_uT_coeff (fun i => (σ i).val + 1)
        (fun i => ⟨by omega, by omega⟩)
        (fun a b h => σ.injective (Fin.ext (by dsimp at h; omega)))
    simp_rw [hcoeff]
    -- Unique permutation revPerm sending i ↦ M - 1 - i
    let revPerm : Equiv.Perm (Fin M) :=
      { toFun := fun i => ⟨M - 1 - i.val, by omega⟩
        invFun := fun i => ⟨M - 1 - i.val, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun i => Fin.ext (by dsimp; omega) }
    have huniq : ∀ σ : Equiv.Perm (Fin M),
        (∀ i : Fin M, (σ i).val + 1 = M - i.val) ↔ σ = revPerm := by
      intro σ
      constructor
      · intro h; ext i; have := h i; dsimp [revPerm]; omega
      · intro h; subst h; intro i; dsimp [revPerm]; omega
    simp_rw [huniq]
    rw [Finset.sum_eq_single revPerm]
    · simp only [ite_true, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign revPerm) with h | h <;> simp [h]
    · intro σ _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hvz_ne : vz ≠ 0 := fun h => hvz_coeff (by rw [h]; rfl)
  -- Step 3: every word in vz.support has the same length k = (∑ i, (i+1) + 1) + 1
  have hvz_len : ∀ w ∈ vz.support,
      w.length = (∑ i : Fin M, (i.val + 1 + 1)) + 1 := by
    have hlen_uT : ∀ (r : ℕ) (w : Word), w ∈ (uT r).support → w.length = r + 1 := by
      intro r w hw
      obtain ⟨j, hj, rfl⟩ := uT_support r w hw
      simp; omega
    have hlen_mul : ∀ (a b : TMod) (ka kb : ℕ),
        (∀ w ∈ a.support, w.length = ka) → (∀ w ∈ b.support, w.length = kb) →
        ∀ w ∈ (mulT a b).support, w.length = ka + kb := by
      intro a b ka kb ha hb w hw
      by_contra hne
      have hz : mulT a b w = 0 := by
        rw [mulT_apply]
        apply Finset.sum_eq_zero; intro u hu
        apply Finset.sum_eq_zero; intro v hv
        rw [if_neg]; intro heq
        exact hne (by rw [← heq, List.length_append, ha u hu, hb v hv])
      exact Finsupp.mem_support_iff.mp hw hz
    have hlen_comm : ∀ (a b : TMod) (ka kb : ℕ),
        (∀ w ∈ a.support, w.length = ka) → (∀ w ∈ b.support, w.length = kb) →
        ∀ w ∈ (commT a b).support, w.length = ka + kb := by
      intro a b ka kb ha hb w hw
      simp only [commT, sub_eq_add_neg] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
      · exact hlen_mul a b ka kb ha hb w h1
      · rw [Finsupp.support_neg] at h2
        rw [add_comm]; exact hlen_mul b a kb ka hb ha w h2
    have hlen_iter : ∀ {n : ℕ} (f : Fin n → TMod) (kf : Fin n → ℕ) (y : TMod) (ky : ℕ),
        (∀ i, ∀ w ∈ (f i).support, w.length = kf i) →
        (∀ w ∈ y.support, w.length = ky) →
        ∀ w ∈ (iterCommT f y).support, w.length = (∑ i : Fin n, kf i) + ky := by
      intro n
      induction n with
      | zero => intro _ _ y ky _ hy w hw; simpa [iterCommT] using hy w hw
      | succ n ih =>
        intro f kf y ky hf hy w hw
        simp only [iterCommT, Fin.sum_univ_succ] at hw ⊢
        have := hlen_comm (f 0) (iterCommT (fun i => f i.succ) y) (kf 0)
          ((∑ i, kf i.succ) + ky) (hf 0) (ih _ _ _ _ (fun i => hf i.succ) hy) w hw
        omega
    -- Apply to vz = ∑ σ, sign σ • iterCommT ...
    dsimp [vz, z]
    rw [altBracket_map vermaHom]
    unfold altBracket
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    intro w hw
    by_contra hne
    have h0 : (∑ σ : Equiv.Perm (Fin M), (Equiv.Perm.sign σ : ℝ) •
        iterAd (fun i => vermaHom (uElem ((σ i).val + 1))) (vermaHom (eTilde 1))
          (Finsupp.single [] 1)) w = 0 := by
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero; intro σ _
      rw [Finsupp.smul_apply, smul_eq_mul]
      have hterm : iterAd (fun i => vermaHom (uElem ((σ i).val + 1))) (vermaHom (eTilde 1))
          (Finsupp.single [] 1) =
          iterCommT (fun i => uT ((σ i).val + 1)) (Finsupp.single [1] 1) := by
        rw [← iterAd_map vermaHom, vermaHom_iterAd_nPlus' _ _
          (fun i => uElem_mem_nPlus _) (LieSubalgebra.subset_lieSpan (by simp))]
        congr 1
        · funext i; exact vermaHom_uElem _
        · simp [vermaHom_e, eOp_single]
      rw [hterm]
      have hnot : w ∉ (iterCommT (fun i => uT ((σ i).val + 1)) (Finsupp.single [1] 1)).support := by
        intro hmem
        have hl := hlen_iter (fun i => uT ((σ i).val + 1)) (fun i => (σ i).val + 1 + 1)
          (Finsupp.single [1] 1) 1 (fun i => hlen_uT _)
          (fun v hv => by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv)]; rfl)
          w hmem
        have hperm : (∑ i : Fin M, ((σ i).val + 1 + 1)) = ∑ i : Fin M, (i.val + 1 + 1) :=
          Equiv.sum_comp σ (fun i : Fin M => i.val + 1 + 1)
        exact hne (by rwa [hperm] at hl)
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    exact Finsupp.mem_support_iff.mp hw h0
  -- Step 4: lower vz to a nonzero multiple of single [] 1 via iterFOp
  obtain ⟨l, c, hl_len, hc_ne, hl_eq⟩ :=
    exists_fOp_to_one ((∑ i : Fin M, (i.val + 1 + 1)) + 1) vz hvz_ne hvz_len
  -- Lift iterFOp l to iterated brackets ad(f_i) on z in TildeGKM A₀
  let iterAdF : Word → TildeGKM A₀ → TildeGKM A₀ := fun l x =>
    l.foldr (fun i acc => ⁅fTilde i, acc⁆) x
  have hverma_iterAdF : ∀ (l : Word) (x : TildeGKM A₀),
      vermaHom (iterAdF l x) (Finsupp.single [] 1) =
        iterFOp l (vermaHom x (Finsupp.single [] 1)) := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons i l ih =>
      intro x
      simp only [iterAdF, List.foldr_cons, LieHom.map_lie, vermaHom_f, Ring.lie_def,
        LinearMap.sub_apply, Module.End.mul_apply, fOp_single, fWord, smul_zero,
        map_zero, sub_zero, iterFOp]
      rw [ih]
  let z' : TildeGKM A₀ := iterAdF l z
  have hz'_ne : z' ≠ 0 := by
    intro h0
    have h0' : iterAdF l z = 0 := h0
    have h1 := hverma_iterAdF l z
    rw [h0', map_zero, LinearMap.zero_apply] at h1
    have h2 : (Finsupp.single ([] : Word) c) [] = 0 := by
      have := congrArg (fun t : TMod => t []) (h1.trans hl_eq)
      simpa using this.symm
    simp at h2
    exact hc_ne h2
  -- Show z' ∈ wtSpace (0, 0) = cartanSubspace A₀ using its hOp eigenvalues on single [] 1!
  -- Even cleaner: compute weight of z' directly from weight of z and l.count 0, l.count 1!
  have hiterAdF_wt : ∀ (l : Word) {x : TildeGKM A₀} {w : ℤ × ℤ},
      x ∈ wtSpace w →
      iterAdF l x ∈ wtSpace (w.1 - (l.count 0 : ℤ), w.2 - (l.count 1 : ℤ)) := by
    intro l
    induction l with
    | nil => intro x w hx; simpa [iterAdF] using hx
    | cons i l ih =>
      intro x w hx
      change ⁅fTilde i, iterAdF l x⁆ ∈ wtSpace _
      have h := lie_mem_wtSpace (fTilde_mem_wtSpace i) (ih hx)
      fin_cases i
      · convert h using 2; exact Prod.ext (by simp; ring) (by simp)
      · convert h using 2; exact Prod.ext (by simp) (by simp; ring)
  have hz'_wt : z' ∈ wtSpace
      ((∑ i : Fin M, ((i.val + 1 : ℤ), (1 : ℤ)) + (0, 1)).1 - (l.count 0 : ℤ),
       (∑ i : Fin M, ((i.val + 1 : ℤ), (1 : ℤ)) + (0, 1)).2 - (l.count 1 : ℤ)) :=
    hiterAdF_wt l hz_wt
  -- Compute weight of z' = (0, 0) via vermaHom (hTilde₀ i) on vermaHom z' (single [] 1)
  have hz'_wt0 : z' ∈ wtSpace (0, 0) := by
    let W' := ((∑ i : Fin M, ((i.val + 1 : ℤ), (1 : ℤ)) + (0, 1)).1 - (l.count 0 : ℤ),
      (∑ i : Fin M, ((i.val + 1 : ℤ), (1 : ℤ)) + (0, 1)).2 - (l.count 1 : ℤ))
    have hz'_W' : z' ∈ wtSpace W' := hz'_wt
    have hW'_zero : W' = (0, 0) := by
      apply wtVal_inj
      · have h0 := hz'_W' 0
        have hap := congrArg (fun t : TildeGKM A₀ => vermaHom t (Finsupp.single [] 1) []) h0
        simp only [LieHom.map_lie, vermaHom_h, Ring.lie_def, LinearMap.sub_apply,
          Module.End.mul_apply, map_smul, LinearMap.smul_apply, Finsupp.smul_apply,
          smul_eq_mul] at hap
        rw [hverma_iterAdF l z, hl_eq, hOp_single, hOp_single, mul_one,
          Finsupp.single_eq_same] at hap
        have hsc : Finsupp.single ([] : Word) (-dCoeff 0 []) =
            (-dCoeff 0 []) • Finsupp.single [] 1 := by simp [Finsupp.smul_single]
        rw [hsc, map_smul, hverma_iterAdF l z, hl_eq, Finsupp.sub_apply, Finsupp.smul_apply,
          smul_eq_mul, Finsupp.single_eq_same, Finsupp.single_eq_same] at hap
        have hzero : wtVal 0 W' * c = 0 := by linarith
        have := (mul_eq_zero.mp hzero).resolve_right hc_ne
        simpa [wtVal] using this
      · have h1 := hz'_W' 1
        have hap := congrArg (fun t : TildeGKM A₀ => vermaHom t (Finsupp.single [] 1) []) h1
        simp only [LieHom.map_lie, vermaHom_h, Ring.lie_def, LinearMap.sub_apply,
          Module.End.mul_apply, map_smul, LinearMap.smul_apply, Finsupp.smul_apply,
          smul_eq_mul] at hap
        rw [hverma_iterAdF l z, hl_eq, hOp_single, hOp_single, mul_one,
          Finsupp.single_eq_same] at hap
        have hsc : Finsupp.single ([] : Word) (-dCoeff 1 []) =
            (-dCoeff 1 []) • Finsupp.single [] 1 := by simp [Finsupp.smul_single]
        rw [hsc, map_smul, hverma_iterAdF l z, hl_eq, Finsupp.sub_apply, Finsupp.smul_apply,
          smul_eq_mul, Finsupp.single_eq_same, Finsupp.single_eq_same] at hap
        have hzero : wtVal 1 W' * c = 0 := by linarith
        have := (mul_eq_zero.mp hzero).resolve_right hc_ne
        simpa [wtVal] using this
    rwa [hW'_zero] at hz'_W'
  -- Conclude z ∉ gkmRadical A₀
  intro hz_rad
  have hrad_iter : ∀ (l₁ : Word) (u : TildeGKM A₀),
      u ∈ gkmRadical A₀ → iterAdF l₁ u ∈ gkmRadical A₀ := by
    intro l₁
    induction l₁ with
    | nil => intro u hu; exact hu
    | cons i l₁ ih => intro u hu; exact (gkmRadical A₀).lie_mem (ih u hu)
  have hz'_rad : z' ∈ gkmRadical A₀ := hrad_iter l z hz_rad
  have hz'_h : z' ∈ cartanSubspace A₀ := by rwa [← wtSpace_zero_eq_cartan]
  have hz'_bot : z' ∈ (gkmRadical A₀).toSubmodule ⊓ cartanSubspace A₀ := ⟨hz'_rad, hz'_h⟩
  rw [gkmRadical_inf_cartan, Submodule.mem_bot] at hz'_bot
  exact hz'_ne hz'_bot

private lemma altBracket_nonzero_in_GKM (M : ℕ) :
    ∃ (x : Fin M → GKMAlgebra A₀) (y : GKMAlgebra A₀), altBracket x y ≠ 0 := by
  refine ⟨fun i => gkmQuotHom (uElem (i.val + 1)), gkmQuotHom (eTilde 1), ?_⟩
  rw [← altBracket_map gkmQuotHom]
  intro h0
  exact altBracket_uElem_not_mem_radical M (gkm_mk_eq_zero.mp h0)

private lemma gkmAlgebra_not_finiteDimensional : ¬ FiniteDimensional ℝ (GKMAlgebra A₀) := by
  intro hfin
  have : FiniteDimensional ℝ (GKMAlgebra A₀ ⧸ (⊥ : LieSubalgebra ℝ (GKMAlgebra A₀)).toSubmodule) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hcore : coreIdeal (⊥ : LieSubalgebra ℝ (GKMAlgebra A₀)) = ⊥ := by
    rw [eq_bot_iff]; exact coreIdeal_le ⊥
  let d := Module.finrank ℝ (GKMAlgebra A₀ ⧸ (⊥ : LieSubalgebra ℝ (GKMAlgebra A₀)).toSubmodule)
  obtain ⟨x, y, hne⟩ := altBracket_nonzero_in_GKM ((d + 1) ^ 2)
  exact hne (altBracket_eq_zero_of_core_eq_bot (⊥ : LieSubalgebra ℝ (GKMAlgebra A₀)) hcore x y)

private lemma gkmAlgebra_no_finiteCodim_subalgebra :
    ¬ ∃ L : LieSubalgebra ℝ (GKMAlgebra A₀),
        L ≠ ⊤ ∧ FiniteDimensional ℝ (GKMAlgebra A₀ ⧸ L.toSubmodule) := by
  rintro ⟨L₀, hL₀_ne, hL₀_fin⟩
  have := hL₀_fin
  have hcore : coreIdeal L₀ = ⊥ := by
    by_contra hne
    have htop := gkmAlgebra_isSimple (coreIdeal L₀) hne
    have hL₀_top : L₀ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact coreIdeal_le L₀ (htop.symm ▸ trivial)
    exact hL₀_ne hL₀_top
  let d := Module.finrank ℝ (GKMAlgebra A₀ ⧸ L₀.toSubmodule)
  obtain ⟨x, y, hne⟩ := altBracket_nonzero_in_GKM ((d + 1) ^ 2)
  exact hne (altBracket_eq_zero_of_core_eq_bot L₀ hcore x y)

end Mo191982

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191982.main) := by
  intro h
  exact Mo191982.gkmAlgebra_no_finiteCodim_subalgebra
    (h (Fin 2) Mo191982.A₀ Mo191982.A₀_isBorcherds Mo191982.A₀_det_ne_zero
      Mo191982.gkmAlgebra_not_finiteDimensional)
