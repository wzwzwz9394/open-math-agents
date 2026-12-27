import FormalConjectures.GreensOpenProblems.«33»
import Mathlib

/-
# Proof of Ben Green's Open Problem 33

We prove that for every `ε > 0`, there are infinitely many `q : ℕ+` admitting a subset
`A : Finset (ZMod q)` with `A + A = Finset.univ` and `|A.card / √q - √2| < ε`.

The proof has four self-contained parts:
1. Elementary prime clusters via Chebyshev's central binomial bound.
2. Sparse-difference, almost-unique-sum families `A₀, …, A_{t-1} ⊆ ZMod Q` of size `R ~ √Q`.
3. A first-moment translation argument producing a matching/unique-common-residue graph
   covering all but `o(Q)` residues of `ZMod Q` with exact multiplicity `g = t(t-1)/2`.
4. Simultaneous nonsingular integer lifting matrices, thickened CRT boxes, and a shared
   long-digit repair covering the exceptional residues modulo `Q * P`.
-/

open Filter BigOperators
open scoped Pointwise

namespace Green33Proof

/- Section 1: Pairwise-Coprime CRT and Elementary Prime Clusters -/

/-- Ring equivalence `ZMod (∏ j, m j) ≃+* ∀ j, ZMod (m j)` for pairwise coprime moduli. -/
noncomputable def zmodProdEquiv :
    ∀ {k : ℕ} (m : Fin k → ℕ),
      Pairwise (fun i j => (m i).Coprime (m j)) →
      ZMod (∏ j, m j) ≃+* (∀ j : Fin k, ZMod (m j))
  | 0, m, _ =>
    { toFun := fun _ j => Fin.elim0 j
      invFun := fun _ => 0
      left_inv := fun x => by
        have : Subsingleton (ZMod (∏ j : Fin 0, m j)) := by
          simp only [Finset.univ_eq_empty, Finset.prod_empty]
          infer_instance
        exact Subsingleton.elim _ _
      right_inv := fun f => funext fun j => Fin.elim0 j
      map_mul' := fun _ _ => funext fun j => Fin.elim0 j
      map_add' := fun _ _ => funext fun j => Fin.elim0 j }
  | k + 1, m, hcop => by
    have hcop0 : (m 0).Coprime (∏ j : Fin k, m j.succ) :=
      Nat.Coprime.prod_right fun j _ => hcop (Fin.succ_ne_zero j).symm
    have hcopTail : Pairwise (fun i j : Fin k => (m i.succ).Coprime (m j.succ)) :=
      fun i j hij => hcop (fun h => hij (Fin.succ_injective _ h))
    let e1 : ZMod (∏ j : Fin (k + 1), m j) ≃+* ZMod (m 0 * ∏ j : Fin k, m j.succ) :=
      ZMod.ringEquivCongr (Fin.prod_univ_succ m)
    let e2 := ZMod.chineseRemainder hcop0
    let eTail := zmodProdEquiv (fun j : Fin k => m j.succ) hcopTail
    let eProd : ZMod (m 0) × ZMod (∏ j : Fin k, m j.succ) ≃+*
        ZMod (m 0) × (∀ j : Fin k, ZMod (m j.succ)) :=
      RingEquiv.prodCongr (RingEquiv.refl _) eTail
    let eCons : ZMod (m 0) × (∀ j : Fin k, ZMod (m j.succ)) ≃+* (∀ j : Fin (k + 1), ZMod (m j)) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun j => f j.succ)
        left_inv := fun ⟨a, f⟩ => by ext <;> simp
        right_inv := fun f => by ext j; refine Fin.cases ?_ ?_ j <;> simp
        map_mul' := fun ⟨a, f⟩ ⟨b, g⟩ => by ext j; refine Fin.cases ?_ ?_ j <;> simp
        map_add' := fun ⟨a, f⟩ ⟨b, g⟩ => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    exact e1.trans (e2.trans (eProd.trans eCons))

lemma zmodProdEquiv_natCast {k : ℕ} (m : Fin k → ℕ)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j))) (n : ℕ) (j : Fin k) :
    zmodProdEquiv m hcop (n : ZMod (∏ i, m i)) j = (n : ZMod (m j)) := by
  have h := map_natCast (zmodProdEquiv m hcop) n
  exact congr_fun h j

lemma zmodProdEquiv_intCast {k : ℕ} (m : Fin k → ℕ)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j))) (z : ℤ) (j : Fin k) :
    zmodProdEquiv m hcop (z : ZMod (∏ i, m i)) j = (z : ZMod (m j)) := by
  have h := map_intCast (zmodProdEquiv m hcop) z
  exact congr_fun h j

private def primeCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).card

private lemma choose_central_lower (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← Nat.sum_range_choose]
  calc ∑ m ∈ Finset.range (2 * n + 1), (2 * n).choose m
      ≤ ∑ _m ∈ Finset.range (2 * n + 1), (2 * n).choose n := by
        refine Finset.sum_le_sum fun m _ => ?_
        simpa [Nat.mul_div_right n (by omega : 0 < 2)] using Nat.choose_le_middle m (2 * n)
    _ = (2 * n + 1) * (2 * n).choose n := by simp

private lemma choose_central_upper (n : ℕ) (hn : 1 ≤ n) :
    Nat.choose (2 * n) n ≤ (2 * n) ^ primeCount (2 * n) := by
  set c := (2 * n).choose n
  have hc : c ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hsub : c.primeFactors ⊆ (Finset.Icc 1 (2 * n)).filter Nat.Prime := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
    have hfac_pos : 1 ≤ c.factorization p := by
      have hne : c.factorization p ≠ 0 :=
        (Nat.Prime.dvd_iff_one_le_factorization hp_prime hc).mp hp_dvd |> Nat.ne_of_gt
      omega
    have hple : p ≤ 2 * n := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ c.factorization p := Nat.pow_le_pow_right hp_prime.pos hfac_pos
        _ ≤ 2 * n := Nat.pow_factorization_choose_le (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hple⟩, hp_prime⟩
  calc c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hc).symm
    _ ≤ ∏ _p ∈ c.primeFactors, (2 * n) := by
        refine Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ c.primeFactors.card := by simp
    _ ≤ (2 * n) ^ primeCount (2 * n) :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

private lemma cube_lt_two_pow : ∀ m : ℕ, 10 ≤ m → m ^ 3 < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 100 ≤ k * k := by nlinarith
    have h1 : (k + 1) ^ 3 < 2 * k ^ 3 := by nlinarith
    have h2 : 2 * k ^ 3 < 2 * 2 ^ k := by omega
    simpa [pow_succ'] using lt_trans h1 h2

/-- Elementary prime cluster lemma: for any `D, M, H₀` with `M ≥ 1`, there exist `H ≥ H₀`
and `D` strictly increasing primes in `[H, H + H / M]`. -/
lemma exists_prime_cluster (D M H₀ : ℕ) (hM : 1 ≤ M) :
    ∃ (H : ℕ) (p : Fin D → ℕ),
      H₀ ≤ H ∧
      StrictMono p ∧
      (∀ j, (p j).Prime ∧ H ≤ p j ∧ p j ≤ H + H / M) := by
  have hex : ∃ H ≥ H₀, D ≤ ((Finset.Icc H (H + H / M)).filter Nat.Prime).card := by
    by_contra hno
    push Not at hno
    set H₁ : ℕ := max H₀ (2 * M + 2)
    have hH₁_H₀ : H₀ ≤ H₁ := le_max_left _ _
    have hH₁_M : 2 * M + 2 ≤ H₁ := le_max_right _ _
    let seq : ℕ → ℕ := Nat.rec H₁ (fun _ a => a + a / M)
    have hseq_ge : ∀ k, H₁ ≤ seq k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_trans ih (Nat.le_add_right _ _)
    have hseq_mono : Monotone seq := by
      refine monotone_nat_of_le_succ fun k => Nat.le_add_right _ _
    have hseq_step : ∀ k i, seq k + i * (seq k / M) ≤ seq (k + i) := by
      intro k i
      induction i with
      | zero => simp
      | succ i ih =>
        have hle : seq k ≤ seq (k + i) := hseq_mono (Nat.le_add_right k i)
        have hdiv : seq k / M ≤ seq (k + i) / M := Nat.div_le_div_right hle
        change seq k + (i + 1) * (seq k / M) ≤ seq (k + i) + seq (k + i) / M
        rw [add_mul, one_mul, ← add_assoc]
        omega
    have hseq_dbl : ∀ k, 2 * seq k ≤ seq (k + 2 * M) := by
      intro k
      have h1 := hseq_step k (2 * M)
      have hge : 2 * M ≤ seq k := by have := hseq_ge k; omega
      have hdm : M * (seq k / M) + seq k % M = seq k := Nat.div_add_mod (seq k) M
      have hmod : seq k % M < M := Nat.mod_lt (seq k) (by omega)
      have h2 : seq k ≤ 2 * M * (seq k / M) := by nlinarith
      omega
    have hseq_exp : ∀ m, 2 ^ m * H₁ ≤ seq (2 * M * m) := by
      intro m
      induction m with
      | zero => simp [seq]
      | succ m ih =>
        have h1 := hseq_dbl (2 * M * m)
        have heq : 2 * M * (m + 1) = 2 * M * m + 2 * M := by ring
        rw [heq, pow_succ']
        nlinarith
    have hseq_upper : ∀ k, seq k ≤ 2 ^ k * H₁ := by
      intro k
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        change seq k + seq k / M ≤ 2 ^ (k + 1) * H₁
        have hdiv : seq k / M ≤ seq k := Nat.div_le_self _ _
        have h2pow : 2 ^ (k + 1) * H₁ = 2 * (2 ^ k * H₁) := by rw [pow_succ']; ring
        omega
    have hpc : ∀ k, primeCount (seq k) ≤ H₁ + k * D := by
      intro k
      induction k with
      | zero =>
        change ((Finset.Icc 1 H₁).filter Nat.Prime).card ≤ H₁ + 0 * D
        calc ((Finset.Icc 1 H₁).filter Nat.Prime).card
            ≤ (Finset.Icc 1 H₁).card := Finset.card_filter_le _ _
          _ = H₁ := by simp
          _ = H₁ + 0 * D := by simp
      | succ k ih =>
        have hsub : (Finset.Icc (1 : ℕ) (seq (k + 1))).filter Nat.Prime ⊆
            (Finset.Icc (1 : ℕ) (seq k)).filter Nat.Prime ∪
            (Finset.Icc (seq k) (seq k + seq k / M)).filter Nat.Prime := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hI, hp⟩
          rcases Finset.mem_Icc.mp hI with ⟨hx1, hx2⟩
          change x ≤ seq k + seq k / M at hx2
          rcases le_or_gt x (seq k) with hle | hgt
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hle⟩, hp⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_of_lt hgt, hx2⟩, hp⟩)
        have hlt := hno (seq k) (le_trans hH₁_H₀ (hseq_ge k))
        have hcard : primeCount (seq (k + 1)) ≤ primeCount (seq k) + D := by
          calc primeCount (seq (k + 1))
              ≤ ((Finset.Icc 1 (seq k)).filter Nat.Prime ∪
                  (Finset.Icc (seq k) (seq k + seq k / M)).filter Nat.Prime).card :=
                Finset.card_le_card hsub
            _ ≤ primeCount (seq k) + ((Finset.Icc (seq k) (seq k + seq k / M)).filter Nat.Prime).card :=
                Finset.card_union_le _ _
            _ ≤ primeCount (seq k) + D := by omega
        calc primeCount (seq (k + 1)) ≤ H₁ + k * D + D := by omega
          _ = H₁ + (k + 1) * D := by ring
    set c : ℕ := H₁ + 1
    have hHc : H₁ + 1 ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
    have hpoly : ∀ k, seq k - 1 ≤ (c + k) * (H₁ + k * D + 1) := by
      intro k
      set n := seq k / 2
      have hsk : 4 ≤ seq k := by have := hseq_ge k; omega
      have hn : 1 ≤ n := by omega
      have h2n_le : 2 * n ≤ seq k := by omega
      have h2n_ge : seq k - 1 ≤ 2 * n := by omega
      have hpc_le : primeCount (2 * n) ≤ H₁ + k * D := by
        refine le_trans ?_ (hpc k)
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h2n_le))
      have h1 : 2 ^ (seq k - 1) ≤ (seq k + 1) ^ (H₁ + k * D + 1) := by
        calc 2 ^ (seq k - 1)
            ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) h2n_ge
          _ = 4 ^ n := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          _ ≤ (2 * n + 1) * (2 * n).choose n := choose_central_lower n
          _ ≤ (2 * n + 1) * (2 * n) ^ primeCount (2 * n) :=
              Nat.mul_le_mul_left _ (choose_central_upper n hn)
          _ ≤ (seq k + 1) * (seq k + 1) ^ (H₁ + k * D) := by
              refine Nat.mul_le_mul (by omega) ?_
              exact le_trans (Nat.pow_le_pow_left (by omega) _)
                (Nat.pow_le_pow_right (by omega) hpc_le)
          _ = (seq k + 1) ^ (H₁ + k * D + 1) := by rw [pow_succ']
      have h2 : seq k + 1 ≤ 2 ^ (c + k) := by
        calc seq k + 1 ≤ 2 ^ k * H₁ + 1 := by have := hseq_upper k; omega
          _ ≤ 2 ^ k * (H₁ + 1) := by
              have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              nlinarith
          _ ≤ 2 ^ k * 2 ^ c := Nat.mul_le_mul_left _ hHc
          _ = 2 ^ (c + k) := by rw [← pow_add, add_comm]
      have h3 : 2 ^ (seq k - 1) ≤ 2 ^ ((c + k) * (H₁ + k * D + 1)) := by
        calc 2 ^ (seq k - 1)
            ≤ (seq k + 1) ^ (H₁ + k * D + 1) := h1
          _ ≤ (2 ^ (c + k)) ^ (H₁ + k * D + 1) := Nat.pow_le_pow_left h2 _
          _ = 2 ^ ((c + k) * (H₁ + k * D + 1)) := by rw [← pow_mul]
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h3
    set B : ℕ := (c + 2 * M) * (H₁ + 2 * M * D + 1) + 2
    set m : ℕ := max 10 (B + 1)
    have hm10 : 10 ≤ m := le_max_left _ _
    have hmB : B + 1 ≤ m := le_max_right _ _
    have hpow_le : 2 ^ m ≤ B * m ^ 2 := by
      have he := hseq_exp m
      have hp := hpoly (2 * M * m)
      have hm1 : 1 ≤ m := by omega
      have hA : c + 2 * M * m ≤ (c + 2 * M) * m := by nlinarith
      have hC : H₁ + 2 * M * m * D + 1 ≤ (H₁ + 2 * M * D + 1) * m := by nlinarith
      have hprod : (c + 2 * M * m) * (H₁ + 2 * M * m * D + 1) ≤
          (c + 2 * M) * (H₁ + 2 * M * D + 1) * m ^ 2 := by
        have := Nat.mul_le_mul hA hC
        nlinarith
      have h1 : 2 ^ m ≤ seq (2 * M * m) := by nlinarith
      have h2 : seq (2 * M * m) ≤ (c + 2 * M * m) * (H₁ + 2 * M * m * D + 1) + 1 := by omega
      have h3 : (1 : ℕ) ≤ 2 * m ^ 2 := by nlinarith
      dsimp only [B]
      nlinarith
    have hcube := cube_lt_two_pow m hm10
    have hBm : B * m ^ 2 < m ^ 3 := by nlinarith
    omega
  rcases hex with ⟨H, hH₀, hcard⟩
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin D ↪o ℕ := S.orderEmbOfFin hScard
  refine ⟨H, fun j => e j, hH₀, e.strictMono, fun j => ?_⟩
  have hmem : e j ∈ (Finset.Icc H (H + H / M)).filter Nat.Prime :=
    hSsub (Finset.orderEmbOfFin_mem S hScard j)
  rcases Finset.mem_filter.mp hmem with ⟨hI, hp⟩
  rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
  exact ⟨hp, h1, h2⟩

/- Section 2: Good Coefficients and Mixed-Radix Arithmetic -/

/-- For any `t`, there exist distinct positive integers `a₀, …, a_{t-1}` such that
`(a i - a l) ∣ a l` in `ℤ` for all `i ≠ l`. -/
lemma exists_good_coeffs : ∀ t : ℕ,
    ∃ a : Fin t → ℕ,
      (∀ i, 0 < a i) ∧
      Function.Injective a ∧
      (∀ i l, i ≠ l → ((a i : ℤ) - (a l : ℤ)) ∣ (a l : ℤ))
  | 0 => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | t + 1 => by
    obtain ⟨a, hpos, hinj, hdvd⟩ := exists_good_coeffs t
    let b : Fin (t + 1) → ℕ := Fin.cons 0 a
    have hbinj : Function.Injective b := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        simp only [b, Fin.cons_zero, Fin.cons_succ] at hij
        exact absurd hij.symm (Nat.ne_of_gt (hpos j'))
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · simp only [b, Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij (Nat.ne_of_gt (hpos i'))
        · simp only [b, Fin.cons_succ] at hij
          exact congrArg Fin.succ (hinj hij)
    have hbdvd : ∀ i l : Fin (t + 1), i ≠ l → ((b i : ℤ) - (b l : ℤ)) ∣ (b l : ℤ) := by
      intro i l
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => absurd rfl h) (fun l' _ => ?_) l
        simp [b]
      · refine Fin.cases (fun _ => ?_) (fun l' h => ?_) l
        · simp [b]
        · exact hdvd i' l' (fun heq => h (congrArg Fin.succ heq))
    let pairs := (Finset.univ : Finset (Fin (t + 1) × Fin (t + 1))).filter (fun p => p.1 ≠ p.2)
    let M : ℕ := ∏ p ∈ pairs, Int.natAbs ((b p.1 : ℤ) - (b p.2 : ℤ))
    have hMpos : 0 < M := by
      refine Finset.prod_pos fun p hp => ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hsub : (b p.1 : ℤ) - (b p.2 : ℤ) ≠ 0 := by
        intro h
        exact hne (hbinj (Int.ofNat.inj (sub_eq_zero.mp h)))
      exact Int.natAbs_pos.mpr hsub
    refine ⟨fun i => b i + M, fun i => Nat.add_pos_right _ hMpos, ?_, ?_⟩
    · intro i j hij
      exact hbinj (Nat.add_right_cancel hij)
    · intro i l hil
      have hsub : ((b i + M : ℕ) : ℤ) - ((b l + M : ℕ) : ℤ) = (b i : ℤ) - (b l : ℤ) := by
        push_cast; ring
      rw [hsub]
      push_cast
      refine dvd_add (hbdvd i l hil) ?_
      have hmem : (i, l) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩
      have hd1 : Int.natAbs ((b i : ℤ) - (b l : ℤ)) ∣ M := Finset.dvd_prod_of_mem _ hmem
      have hd2 : ((Int.natAbs ((b i : ℤ) - (b l : ℤ)) : ℕ) : ℤ) ∣ (M : ℤ) :=
        Int.ofNat_dvd.mpr hd1
      exact Int.natAbs_dvd.mp hd2

section MixedRadix

variable {D : ℕ} (r : Fin D → ℕ)

/-- Product of `r j` over `j < k`. -/
def prefixProd (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin D => j.val < k), r j

lemma prefixProd_zero : prefixProd r 0 = 1 := by
  simp [prefixProd]

lemma prefixProd_succ {k : ℕ} (hk : k < D) :
    prefixProd r (k + 1) = prefixProd r k * r ⟨k, hk⟩ := by
  unfold prefixProd
  have hset : Finset.univ.filter (fun j : Fin D => j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin D => j.val < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin D) ∉ Finset.univ.filter (fun j : Fin D => j.val < k) := by
    simp
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

lemma prefixProd_eq_prod : prefixProd r D = ∏ j : Fin D, r j := by
  unfold prefixProd
  congr 1
  ext j
  simp

/-- Partial mixed-radix value using digits `< k`. -/
def mixedPrefix (k : ℕ) (x : ∀ j : Fin D, Fin (r j)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin D => j.val < k), (x j).val * prefixProd r j.val

/-- Full mixed-radix value `X(x) = ∑ j, x_j * ∏_{a < j} r_a`. -/
def mixedVal (x : ∀ j : Fin D, Fin (r j)) : ℕ :=
  ∑ j : Fin D, (x j).val * prefixProd r j.val

lemma mixedPrefix_zero (x : ∀ j : Fin D, Fin (r j)) : mixedPrefix r 0 x = 0 := by
  simp [mixedPrefix]

lemma mixedPrefix_succ {k : ℕ} (hk : k < D) (x : ∀ j : Fin D, Fin (r j)) :
    mixedPrefix r (k + 1) x = mixedPrefix r k x + (x ⟨k, hk⟩).val * prefixProd r k := by
  unfold mixedPrefix
  have hset : Finset.univ.filter (fun j : Fin D => j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin D => j.val < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin D) ∉ Finset.univ.filter (fun j : Fin D => j.val < k) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

lemma mixedPrefix_eq_mixedVal (x : ∀ j : Fin D, Fin (r j)) :
    mixedPrefix r D x = mixedVal r x := by
  unfold mixedPrefix mixedVal
  congr 1
  ext j
  simp

lemma mixedPrefix_lt (k : ℕ) (hk : k ≤ D) (x : ∀ j : Fin D, Fin (r j)) :
    mixedPrefix r k x < prefixProd r k := by
  induction k with
  | zero => simp [mixedPrefix_zero, prefixProd_zero]
  | succ k ih =>
    have hk' : k < D := by omega
    rw [mixedPrefix_succ r hk', prefixProd_succ r hk']
    have h1 := ih (by omega)
    have h2 : (x ⟨k, hk'⟩).val + 1 ≤ r ⟨k, hk'⟩ := (x ⟨k, hk'⟩).isLt
    have h3 : mixedPrefix r k x + (x ⟨k, hk'⟩).val * prefixProd r k <
        ((x ⟨k, hk'⟩).val + 1) * prefixProd r k := by
      rw [add_mul, one_mul, add_comm]
      exact Nat.add_lt_add_left h1 _
    exact lt_of_lt_of_le h3 (by rw [mul_comm]; exact Nat.mul_le_mul_left _ h2)

lemma mixedVal_lt (x : ∀ j : Fin D, Fin (r j)) :
    mixedVal r x < ∏ j : Fin D, r j := by
  rw [← mixedPrefix_eq_mixedVal, ← prefixProd_eq_prod]
  exact mixedPrefix_lt r D le_rfl x

lemma mixedPrefix_injective :
    ∀ k (_hk : k ≤ D) (x y : ∀ j : Fin D, Fin (r j)),
      mixedPrefix r k x = mixedPrefix r k y →
      ∀ j : Fin D, j.val < k → x j = y j := by
  intro k
  induction k with
  | zero => intro _ _ _ _ j hj; omega
  | succ k ih =>
    intro hk x y heq j hj
    have hk' : k < D := by omega
    rw [mixedPrefix_succ r hk', mixedPrefix_succ r hk'] at heq
    have hxlt := mixedPrefix_lt r k (by omega) x
    have hylt := mixedPrefix_lt r k (by omega) y
    have hPpos : 0 < prefixProd r k := Nat.zero_lt_of_lt hxlt
    have hdiv : (x ⟨k, hk'⟩).val = (y ⟨k, hk'⟩).val := by
      have h1 := congrArg (· / prefixProd r k) heq
      rw [Nat.add_mul_div_right _ _ hPpos, Nat.add_mul_div_right _ _ hPpos,
        Nat.div_eq_of_lt hxlt, Nat.div_eq_of_lt hylt, zero_add, zero_add] at h1
      exact h1
    have hrem : mixedPrefix r k x = mixedPrefix r k y := by
      rw [hdiv] at heq; omega
    by_cases hjk : j.val < k
    · exact ih (by omega) x y hrem j hjk
    · have hjEq : j = ⟨k, hk'⟩ := Fin.ext (by dsimp only; omega)
      subst hjEq
      exact Fin.ext hdiv

lemma mixedVal_injective : Function.Injective (mixedVal r) := by
  intro x y h
  rw [← mixedPrefix_eq_mixedVal, ← mixedPrefix_eq_mixedVal] at h
  funext j
  exact mixedPrefix_injective r D le_rfl x y h j j.isLt

/-- Mixed-radix addition carry into position `k`. -/
def mrCarry (x y : ∀ j : Fin D, Fin (r j)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if h : k < D then
      ((x ⟨k, h⟩).val + (y ⟨k, h⟩).val + mrCarry x y k) / r ⟨k, h⟩
    else 0

/-- Mixed-radix sum digit at position `j`. -/
def mrDigit (hr : ∀ j, 0 < r j) (x y : ∀ j : Fin D, Fin (r j)) (j : Fin D) : Fin (r j) :=
  ⟨((x j).val + (y j).val + mrCarry r x y j.val) % r j, Nat.mod_lt _ (hr j)⟩

lemma mrCarry_le_one (x y : ∀ j : Fin D, Fin (r j)) : ∀ k, mrCarry r x y k ≤ 1 := by
  intro k
  induction k with
  | zero => simp [mrCarry]
  | succ k ih =>
    unfold mrCarry
    split_ifs with h
    · have hx := (x ⟨k, h⟩).isLt
      have hy := (y ⟨k, h⟩).isLt
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    · omega

lemma mrCarry_eq (hr : ∀ j, 0 < r j) (x y : ∀ j : Fin D, Fin (r j)) (j : Fin D) :
    (x j).val + (y j).val + mrCarry r x y j.val =
      (mrDigit r hr x y j).val + r j * mrCarry r x y (j.val + 1) := by
  have h := Nat.mod_add_div ((x j).val + (y j).val + mrCarry r x y j.val) (r j)
  have hc : mrCarry r x y (j.val + 1) =
      ((x j).val + (y j).val + mrCarry r x y j.val) / r j := by
    simp [mrCarry, j.isLt]
  rw [hc]
  simpa [mrDigit] using h.symm

lemma mixedPrefix_add (hr : ∀ j, 0 < r j) (x y : ∀ j : Fin D, Fin (r j)) :
    ∀ k ≤ D, mixedPrefix r k x + mixedPrefix r k y =
      mixedPrefix r k (mrDigit r hr x y) + mrCarry r x y k * prefixProd r k := by
  intro k
  induction k with
  | zero => intro _; simp [mixedPrefix_zero, mrCarry]
  | succ k ih =>
    intro hk
    have hk' : k < D := by omega
    rw [mixedPrefix_succ r hk', mixedPrefix_succ r hk', mixedPrefix_succ r hk',
      prefixProd_succ r hk']
    have hih := ih (by omega)
    have hstep := mrCarry_eq r hr x y ⟨k, hk'⟩
    have hstep' : ((x ⟨k, hk'⟩).val + (y ⟨k, hk'⟩).val + mrCarry r x y k) * prefixProd r k =
        ((mrDigit r hr x y ⟨k, hk'⟩).val + r ⟨k, hk'⟩ * mrCarry r x y (k + 1)) * prefixProd r k :=
      congrArg (· * prefixProd r k) hstep
    linarith

lemma mrDigit_eq_of_zmod_eq (hr : ∀ j, 0 < r j)
    (x y x' y' : ∀ j : Fin D, Fin (r j))
    (h : ((mixedVal r x + mixedVal r y : ℕ) : ZMod (∏ j, r j)) =
      ((mixedVal r x' + mixedVal r y' : ℕ) : ZMod (∏ j, r j))) :
    mrDigit r hr x y = mrDigit r hr x' y' := by
  set R := ∏ j : Fin D, r j
  have h1 : mixedVal r x + mixedVal r y = mixedVal r (mrDigit r hr x y) + mrCarry r x y D * R := by
    simpa [mixedPrefix_eq_mixedVal, prefixProd_eq_prod] using mixedPrefix_add r hr x y D le_rfl
  have h2 : mixedVal r x' + mixedVal r y' =
      mixedVal r (mrDigit r hr x' y') + mrCarry r x' y' D * R := by
    simpa [mixedPrefix_eq_mixedVal, prefixProd_eq_prod] using mixedPrefix_add r hr x' y' D le_rfl
  have hmod : (mixedVal r x + mixedVal r y) % R = (mixedVal r x' + mixedVal r y') % R := by
    rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at h
  rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (mixedVal_lt r _), Nat.mod_eq_of_lt (mixedVal_lt r _)] at hmod
  exact mixedVal_injective r hmod

end MixedRadix

/- Section 3: Sparse Difference Sets in `ZMod Q` -/

section SparseSets

/-- Ordered pairs `(i, l)` with `i < l` in `Fin t`. -/
abbrev PIdx (t : ℕ) := { q : Fin t × Fin t // q.1 < q.2 }

lemma two_mul_card_PIdx (t : ℕ) : 2 * Fintype.card (PIdx t) = t * (t - 1) := by
  let S₁ : Finset (Fin t × Fin t) := Finset.univ.filter fun q => q.1 < q.2
  let S₂ : Finset (Fin t × Fin t) := Finset.univ.filter fun q => q.2 < q.1
  let Sne : Finset (Fin t × Fin t) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hcard1 : Fintype.card (PIdx t) = S₁.card := by
    rw [Fintype.card_subtype]
  have hcard2 : S₂.card = S₁.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq; simp [S₁, S₂] at hq ⊢; exact hq
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩; simp [S₁, S₂] at hq ⊢; exact hq
  have hunion : S₁ ∪ S₂ = Sne := by
    ext ⟨a, b⟩
    simp only [S₁, S₂, Sne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hne_card : Sne.card + t = t * t := by
    let Sdiag : Finset (Fin t × Fin t) := Finset.univ.filter fun q => q.1 = q.2
    have hdu : Sne ∪ Sdiag = Finset.univ := by
      ext ⟨a, b⟩; simp [Sne, Sdiag, em']
    have hdd : Disjoint Sne Sdiag := by
      rw [Finset.disjoint_left]; intro q h1 h2; simp [Sne, Sdiag] at h1 h2; exact h1 h2
    have hdcard : Sdiag.card = t := by
      have : Sdiag = Finset.univ.image (fun i : Fin t => (i, i)) := by
        ext ⟨a, b⟩; simp [Sdiag, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      simp
    have := Finset.card_union_of_disjoint hdd
    rw [hdu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdcard] at this
    omega
  have htot : S₁.card + S₂.card = Sne.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hts : t * (t - 1) + t = t * t := by
    cases t with
    | zero => simp
    | succ k => simp [Nat.mul_succ, add_comm]
  omega

lemma card_ord_labels (t : ℕ) (q : PIdx t) :
    Fintype.card { v : Fin t // v ≠ q.1.1 ∧ v ≠ q.1.2 } = t - 2 := by
  rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (fun v : Fin t => v ≠ q.1.1 ∧ v ≠ q.1.2) =
      (Finset.univ : Finset (Fin t)) \ {q.1.1, q.1.2} := by
    ext v; simp [not_or]
  rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair (ne_of_lt q.2)]

/-- Data bundle for the sparse-difference construction with parameters `t ≥ 4, u ≥ 1`. -/
structure SparseCfg where
  t : ℕ
  ht : 4 ≤ t
  u : ℕ
  hu : 1 ≤ u
  a : Fin t → ℕ
  ha_pos : ∀ i, 0 < a i
  ha_inj : Function.Injective a
  ha_dvd : ∀ i l, i ≠ l → ((a i : ℤ) - (a l : ℤ)) ∣ (a l : ℤ)
  H : ℕ
  Δ : ℕ
  hH : max (Finset.univ.sup a) 10 < H
  hΔ_lt : Δ < H
  hL_bound : 4 * (Finset.univ.sup a + 2) * (1 + Δ) + 1 < H
  p : Fin (Fintype.card (PIdx t) * u * (2 * (t - 2))) → ℕ
  hp_mono : StrictMono p
  hp_prime : ∀ j, (p j).Prime
  hp_ge : ∀ j, H ≤ p j
  hp_le : ∀ j, p j ≤ H + Δ

namespace SparseCfg

variable (cfg : SparseCfg)

abbrev kBlk : ℕ := 2 * (cfg.t - 2)
abbrev nPairs : ℕ := Fintype.card (PIdx cfg.t)
abbrev nBlks : ℕ := cfg.nPairs * cfg.u
abbrev D₀ : ℕ := cfg.nBlks * cfg.kBlk

lemma kBlk_pos : 0 < cfg.kBlk := by have := cfg.ht; unfold kBlk; omega
lemma kBlk_ge_four : 4 ≤ cfg.kBlk := by have := cfg.ht; unfold kBlk; omega

def r (j : Fin cfg.D₀) : ℕ := cfg.p j - 1

lemma r_pos (j : Fin cfg.D₀) : 0 < cfg.r j := by
  have := cfg.hp_ge j; have := cfg.hH; unfold r; omega

lemma r_ge (j : Fin cfg.D₀) : cfg.H - 1 ≤ cfg.r j := by
  have := cfg.hp_ge j; unfold r; omega

lemma p_sub_r_le (j₁ j₂ : Fin cfg.D₀) :
    Int.natAbs ((cfg.p j₁ : ℤ) - (cfg.r j₂ : ℤ)) ≤ 1 + cfg.Δ := by
  have h1 := cfg.hp_ge j₁; have h2 := cfg.hp_le j₁
  have h3 := cfg.hp_ge j₂; have h4 := cfg.hp_le j₂
  have hH := cfg.hH
  unfold r
  omega

def R : ℕ := ∏ j : Fin cfg.D₀, cfg.r j
def Q : ℕ := cfg.R * ∏ j : Fin cfg.D₀, cfg.p j

lemma R_pos : 0 < cfg.R := Finset.prod_pos fun j _ => cfg.r_pos j
lemma Q_pos : 0 < cfg.Q :=
  Nat.mul_pos cfg.R_pos (Finset.prod_pos fun j _ => (cfg.hp_prime j).pos)

lemma R_sq_lt_Q : cfg.R ^ 2 < cfg.Q := by
  have hDpos : 0 < cfg.D₀ := by
    have hpair : 0 < cfg.nPairs := by
      have h := two_mul_card_PIdx cfg.t
      have ht := cfg.ht
      have ht1 : 3 ≤ cfg.t - 1 := by omega
      have hmul : 12 ≤ cfg.t * (cfg.t - 1) := by nlinarith
      unfold nPairs; omega
    have hu := cfg.hu; have hk := cfg.kBlk_pos
    unfold D₀ nBlks; positivity
  unfold Q R
  rw [sq]
  refine Nat.mul_lt_mul_of_pos_left ?_ (Finset.prod_pos fun j _ => cfg.r_pos j)
  refine Finset.prod_lt_prod (fun j _ => cfg.r_pos j)
    (fun j _ => by unfold r; have := (cfg.hp_prime j).pos; omega) ?_
  refine ⟨⟨0, hDpos⟩, Finset.mem_univ _, by unfold r; have := (cfg.hp_prime ⟨0, hDpos⟩).pos; omega⟩

lemma p_pairwise_coprime : Pairwise (fun i j : Fin cfg.D₀ => (cfg.p i).Coprime (cfg.p j)) := by
  intro i j hij
  exact (Nat.coprime_primes (cfg.hp_prime i) (cfg.hp_prime j)).mpr
    (fun h => hij (cfg.hp_mono.injective h))

lemma R_coprime_p (i : Fin cfg.D₀) : cfg.R.Coprime (cfg.p i) := by
  refine Nat.Coprime.prod_left fun j _ => ?_
  rw [Nat.coprime_comm, (cfg.hp_prime i).coprime_iff_not_dvd]
  intro hdvd
  have hpi_ge := cfg.hp_ge i
  have hpj_le := cfg.hp_le j
  have hΔ := cfg.hΔ_lt
  have hH := cfg.hH
  have hr_pos : 0 < cfg.r j := cfg.r_pos j
  have hr_lt : cfg.r j < 2 * cfg.p i := by unfold r; omega
  rcases hdvd with ⟨k, hk⟩
  have hk_eq : k = 1 := by nlinarith
  rw [hk_eq, mul_one] at hk
  have hpi_odd : cfg.p i % 2 = 1 := by
    have hne2 : cfg.p i ≠ 2 := by omega
    rcases (cfg.hp_prime i).eq_two_or_odd with h2 | hodd
    · exact absurd h2 hne2
    · exact hodd
  have hpj_odd : cfg.p j % 2 = 1 := by
    have hne2 : cfg.p j ≠ 2 := by have := cfg.hp_ge j; omega
    rcases (cfg.hp_prime j).eq_two_or_odd with h2 | hodd
    · exact absurd h2 hne2
    · exact hodd
  unfold r at hk
  omega

lemma R_coprime_prod_p : cfg.R.Coprime (∏ j : Fin cfg.D₀, cfg.p j) :=
  Nat.Coprime.prod_right fun j _ => cfg.R_coprime_p j

/-- CRT ring isomorphism `ZMod Q ≃+* ZMod R × (∀ j, ZMod (p j))`. -/
noncomputable def crtQ : ZMod cfg.Q ≃+* ZMod cfg.R × (∀ j : Fin cfg.D₀, ZMod (cfg.p j)) :=
  (ZMod.chineseRemainder cfg.R_coprime_prod_p).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (zmodProdEquiv cfg.p cfg.p_pairwise_coprime))

/-- Primitive root modulo `p j`. -/
noncomputable def primRoot (j : Fin cfg.D₀) : (ZMod (cfg.p j))ˣ :=
  haveI : Fact (cfg.p j).Prime := ⟨cfg.hp_prime j⟩
  Classical.choose (IsCyclic.exists_generator (α := (ZMod (cfg.p j))ˣ))

lemma orderOf_primRoot (j : Fin cfg.D₀) : orderOf (cfg.primRoot j) = cfg.r j := by
  have : Fact (cfg.p j).Prime := ⟨cfg.hp_prime j⟩
  have hgen := Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod (cfg.p j))ˣ))
  have hord := orderOf_eq_card_of_forall_mem_zpowers hgen
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (cfg.hp_prime j)] at hord
  exact hord

lemma primRoot_pow_injective (j : Fin cfg.D₀) :
    Function.Injective (fun x : Fin (cfg.r j) => ((cfg.primRoot j ^ x.val : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j))) := by
  intro x y h
  have hu : cfg.primRoot j ^ x.val = cfg.primRoot j ^ y.val := Units.ext h
  have hord := cfg.orderOf_primRoot j
  have hm := pow_eq_pow_iff_modEq.mp hu
  rw [hord] at hm
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hm)

lemma primRoot_pow_ne_zero (j : Fin cfg.D₀) (k : ℕ) :
    ((cfg.primRoot j ^ k : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j)) ≠ 0 := by
  have : Fact (cfg.p j).Prime := ⟨cfg.hp_prime j⟩
  exact Units.ne_zero _

/-- Block index `0 .. nBlks - 1` of position `j`. -/
def blkOf (j : Fin cfg.D₀) : Fin cfg.nBlks :=
  ⟨j.val / cfg.kBlk, (Nat.div_lt_iff_lt_mul cfg.kBlk_pos).mpr j.isLt⟩

/-- Offset `0 .. kBlk - 1` inside its block. -/
def offOf (j : Fin cfg.D₀) : Fin cfg.kBlk :=
  ⟨j.val % cfg.kBlk, Nat.mod_lt _ cfg.kBlk_pos⟩

/-- Position at block `B` and offset `c`. -/
def posOf (B : Fin cfg.nBlks) (c : Fin cfg.kBlk) : Fin cfg.D₀ :=
  ⟨B.val * cfg.kBlk + c.val, by
    have hB : B.val + 1 ≤ cfg.nBlks := B.isLt
    have hc : c.val < cfg.kBlk := c.isLt
    have hmul : (B.val + 1) * cfg.kBlk ≤ cfg.nBlks * cfg.kBlk :=
      Nat.mul_le_mul_right _ hB
    rw [add_mul, one_mul] at hmul
    unfold D₀
    omega⟩

lemma posOf_blkOf_offOf (j : Fin cfg.D₀) : cfg.posOf (cfg.blkOf j) (cfg.offOf j) = j := by
  ext
  simp [posOf, blkOf, offOf, mul_comm, Nat.div_add_mod]

lemma blkOf_posOf (B : Fin cfg.nBlks) (c : Fin cfg.kBlk) : cfg.blkOf (cfg.posOf B c) = B := by
  ext
  simp only [posOf, blkOf]
  rw [mul_comm B.val cfg.kBlk, Nat.mul_add_div cfg.kBlk_pos, Nat.div_eq_of_lt c.isLt, add_zero]

lemma offOf_posOf (B : Fin cfg.nBlks) (c : Fin cfg.kBlk) : cfg.offOf (cfg.posOf B c) = c := by
  ext
  simp [posOf, offOf, Nat.mod_eq_of_lt c.isLt]

/-- Cyclic predecessor inside the same block. -/
def predPos (j : Fin cfg.D₀) : Fin cfg.D₀ :=
  cfg.posOf (cfg.blkOf j) ⟨((cfg.offOf j).val + cfg.kBlk - 1) % cfg.kBlk, Nat.mod_lt _ cfg.kBlk_pos⟩

/-- Cyclic successor inside the same block. -/
def succPos (j : Fin cfg.D₀) : Fin cfg.D₀ :=
  cfg.posOf (cfg.blkOf j) ⟨((cfg.offOf j).val + 1) % cfg.kBlk, Nat.mod_lt _ cfg.kBlk_pos⟩

lemma predPos_succPos (j : Fin cfg.D₀) : cfg.predPos (cfg.succPos j) = j := by
  have hk := cfg.kBlk_pos
  have hc := (cfg.offOf j).isLt
  conv_rhs => rw [← cfg.posOf_blkOf_offOf j]
  simp only [predPos, succPos, blkOf_posOf, offOf_posOf]
  congr 1
  ext
  simp only
  by_cases h : (cfg.offOf j).val + 1 < cfg.kBlk
  · rw [Nat.mod_eq_of_lt h, show (cfg.offOf j).val + 1 + cfg.kBlk - 1 = (cfg.offOf j).val + cfg.kBlk by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have heq : (cfg.offOf j).val + 1 = cfg.kBlk := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Ordered label pair owning block `B`. -/
noncomputable def pairOf (B : Fin cfg.nBlks) : PIdx cfg.t :=
  (Fintype.equivFin (PIdx cfg.t)).symm
    ⟨B.val / cfg.u, (Nat.div_lt_iff_lt_mul cfg.hu).mpr B.isLt⟩

/-- Index `0 .. t - 3` of an ordinary label `v` in a block owned by `q`. -/
noncomputable def ordIdx (q : PIdx cfg.t) (v : Fin cfg.t)
    (hv : v ≠ q.1.1 ∧ v ≠ q.1.2) : Fin (cfg.t - 2) :=
  (Fintype.equivFinOfCardEq (card_ord_labels cfg.t q)) ⟨v, hv⟩

/-- Coefficient `b_{v, j}` for an ordinary label `v` at position `j`. -/
noncomputable def ordCoeff (v : Fin cfg.t) (j : Fin cfg.D₀) : ℕ :=
  let q := cfg.pairOf (cfg.blkOf j)
  if hv : v ≠ q.1.1 ∧ v ≠ q.1.2 then
    let idx := (cfg.ordIdx q v hv).val
    if (cfg.offOf j).val = 2 * idx ∨ (cfg.offOf j).val = 2 * idx + 1 then 0 else cfg.a v
  else 0

lemma ordCoeff_ne_and_dvd {v w : Fin cfg.t} {j : Fin cfg.D₀} (hvw : v ≠ w)
    (hv : v ≠ (cfg.pairOf (cfg.blkOf j)).1.1 ∧ v ≠ (cfg.pairOf (cfg.blkOf j)).1.2)
    (hw : w ≠ (cfg.pairOf (cfg.blkOf j)).1.1 ∧ w ≠ (cfg.pairOf (cfg.blkOf j)).1.2) :
    cfg.ordCoeff v j ≠ cfg.ordCoeff w j ∧
    ((cfg.ordCoeff v j : ℤ) - (cfg.ordCoeff w j : ℤ)) ∣ (cfg.ordCoeff w j : ℤ) := by
  set q := cfg.pairOf (cfg.blkOf j)
  have hidx_ne : (cfg.ordIdx (cfg.pairOf (cfg.blkOf j)) v hv).val ≠
      (cfg.ordIdx (cfg.pairOf (cfg.blkOf j)) w hw).val := by
    intro h
    have heq := (Fintype.equivFinOfCardEq (card_ord_labels cfg.t q)).injective (Fin.ext h)
    exact hvw (congrArg Subtype.val heq)
  dsimp only [ordCoeff]
  rw [dif_pos hv, dif_pos hw]
  split_ifs with h1 h2
  · omega
  · refine ⟨(Nat.ne_of_gt (cfg.ha_pos w)).symm, ⟨-1, by ring⟩⟩
  · refine ⟨Nat.ne_of_gt (cfg.ha_pos v), ⟨0, by ring⟩⟩
  · exact ⟨fun h => hvw (cfg.ha_inj h), cfg.ha_dvd v w hvw⟩

lemma ordCoeff_le_K (v : Fin cfg.t) (j : Fin cfg.D₀) :
    cfg.ordCoeff v j ≤ Finset.univ.sup cfg.a := by
  dsimp only [ordCoeff]
  split_ifs
  · exact Nat.zero_le _
  · exact Finset.le_sup (Finset.mem_univ v)
  · exact Nat.zero_le _

/-- Digit tuple space `∏_j Fin (r j)`. -/
abbrev Digit := ∀ j : Fin cfg.D₀, Fin (cfg.r j)

/-- Prime-coordinate map `F_{v, j}(x) ∈ ZMod (p j)`. -/
noncomputable def F (v : Fin cfg.t) (j : Fin cfg.D₀) (x : cfg.Digit) : ZMod (cfg.p j) :=
  let q := cfg.pairOf (cfg.blkOf j)
  if v = q.1.1 then
    ((cfg.primRoot j ^ (x j).val : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j))
  else if v = q.1.2 then
    -(((cfg.primRoot j ^ (cfg.r j - 1 - (x j).val) : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j)))
  else
    (cfg.ordCoeff v j : ZMod (cfg.p j)) * ((x (cfg.predPos j)).val : ZMod (cfg.p j))

/-- Point map `pt v : Digit → ZMod Q`. -/
noncomputable def pt (v : Fin cfg.t) (x : cfg.Digit) : ZMod cfg.Q :=
  cfg.crtQ.symm ((mixedVal cfg.r x : ZMod cfg.R), fun j => cfg.F v j x)

lemma pt_injective (v : Fin cfg.t) : Function.Injective (cfg.pt v) := by
  intro x y h
  have h1 := congrArg (fun z => (cfg.crtQ z).1) h
  simp only [pt, RingEquiv.apply_symm_apply] at h1
  unfold R at h1
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
    Nat.mod_eq_of_lt (mixedVal_lt cfg.r x), Nat.mod_eq_of_lt (mixedVal_lt cfg.r y)] at h1
  exact mixedVal_injective cfg.r h1

/-- The set `A_v ⊆ ZMod Q` of size `R`. -/
noncomputable def setA (v : Fin cfg.t) : Finset (ZMod cfg.Q) :=
  Finset.univ.image (cfg.pt v)

lemma card_setA (v : Fin cfg.t) : (cfg.setA v).card = cfg.R := by
  rw [setA, Finset.card_image_of_injective _ (cfg.pt_injective v), Finset.card_univ,
    Fintype.card_pi]
  simp [R]

/-- Margin `L = (K + 2) * (1 + Δ)` excluded at both ends for ordinary-ordinary positions. -/
def marginL : ℕ := (Finset.univ.sup cfg.a + 2) * (1 + cfg.Δ)

lemma four_marginL_lt_r (j : Fin cfg.D₀) : 4 * cfg.marginL < cfg.r j := by
  have h1 := cfg.hL_bound
  have h2 := cfg.r_ge j
  have hH := cfg.hH
  have hmul : 4 * cfg.marginL = 4 * (Finset.univ.sup cfg.a + 2) * (1 + cfg.Δ) := by
    unfold marginL; ring
  omega

/-- Position-wise good condition for a pair `(x, y)` of labels `v ≠ w`. -/
noncomputable def GoodAt (v w : Fin cfg.t) (j : Fin cfg.D₀) (x y : cfg.Digit) : Prop :=
  let q := cfg.pairOf (cfg.blkOf j)
  if (v = q.1.1 ∧ w = q.1.2) ∨ (v = q.1.2 ∧ w = q.1.1) then
    ((x j).val + (y j).val) % cfg.r j ≠ cfg.r j - 1
  else if v = q.1.1 ∨ v = q.1.2 then
    -- v special, w ordinary
    if hw : w ≠ q.1.1 ∧ w ≠ q.1.2 then
      (cfg.offOf j).val = 2 * (cfg.ordIdx q w hw).val → (y j).val ≠ cfg.r j - 1
    else True
  else if w = q.1.1 ∨ w = q.1.2 then
    -- w special, v ordinary
    if hv : v ≠ q.1.1 ∧ v ≠ q.1.2 then
      (cfg.offOf j).val = 2 * (cfg.ordIdx q v hv).val → (x j).val ≠ cfg.r j - 1
    else True
  else
    -- both ordinary
    cfg.marginL ≤ (x j).val ∧ (x j).val + cfg.marginL < cfg.r j ∧
    cfg.marginL ≤ (y j).val ∧ (y j).val + cfg.marginL < cfg.r j

noncomputable def GoodPair (v w : Fin cfg.t) (x y : cfg.Digit) : Prop :=
  ∀ j : Fin cfg.D₀, cfg.GoodAt v w j x y

/- Decoding a single block given equal incoming carries -/

private lemma decode_pos_both_special {v w : Fin cfg.t} {j : Fin cfg.D₀}
    {x y x' y' : cfg.Digit}
    (hspec : (v = (cfg.pairOf (cfg.blkOf j)).1.1 ∧ w = (cfg.pairOf (cfg.blkOf j)).1.2) ∨
             (v = (cfg.pairOf (cfg.blkOf j)).1.2 ∧ w = (cfg.pairOf (cfg.blkOf j)).1.1))
    (hgood : cfg.GoodAt v w j x y)
    (hF : cfg.F v j x + cfg.F w j y = cfg.F v j x' + cfg.F w j y')
    (hdig : mrDigit cfg.r cfg.r_pos x y j = mrDigit cfg.r cfg.r_pos x' y' j)
    (hcin : mrCarry cfg.r x y j.val = mrCarry cfg.r x' y' j.val) :
    x j = x' j ∧ y j = y' j ∧ mrCarry cfg.r x y (j.val + 1) = mrCarry cfg.r x' y' (j.val + 1) := by
  -- Helper for the canonical orientation (i = q.1.1, l = q.1.2)
  have hcanon : ∀ (a b a' b' : cfg.Digit),
      ((a j).val + (b j).val) % cfg.r j ≠ cfg.r j - 1 →
      ((cfg.primRoot j ^ (a j).val : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j)) +
        -(((cfg.primRoot j ^ (cfg.r j - 1 - (b j).val) : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j))) =
      ((cfg.primRoot j ^ (a' j).val : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j)) +
        -(((cfg.primRoot j ^ (cfg.r j - 1 - (b' j).val) : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j))) →
      (a j).val + (b j).val + mrCarry cfg.r a b j.val =
        (mrDigit cfg.r cfg.r_pos a b j).val + cfg.r j * mrCarry cfg.r a b (j.val + 1) →
      (a' j).val + (b' j).val + mrCarry cfg.r a' b' j.val =
        (mrDigit cfg.r cfg.r_pos a' b' j).val + cfg.r j * mrCarry cfg.r a' b' (j.val + 1) →
      mrDigit cfg.r cfg.r_pos a b j = mrDigit cfg.r cfg.r_pos a' b' j →
      mrCarry cfg.r a b j.val = mrCarry cfg.r a' b' j.val →
      a j = a' j ∧ b j = b' j ∧ mrCarry cfg.r a b (j.val + 1) = mrCarry cfg.r a' b' (j.val + 1) := by
    intro a b a' b' hne hsum heq1 heq2 hdg hci
    have : Fact (cfg.p j).Prime := ⟨cfg.hp_prime j⟩
    have hr := cfg.r_pos j
    have hord := cfg.orderOf_primRoot j
    set s := ((a j).val + (b j).val) % cfg.r j
    have hs_lt : s < cfg.r j := Nat.mod_lt _ hr
    have hmod_ab : (a j).val + (b j).val ≡ (a' j).val + (b' j).val [MOD cfg.r j] := by
      have hsub : (a j).val + (b j).val + mrCarry cfg.r a b j.val ≡
          (a' j).val + (b' j).val + mrCarry cfg.r a' b' j.val [MOD cfg.r j] := by
        rw [heq1, heq2, hdg]
        simp [Nat.ModEq, Nat.add_mul_mod_self_left]
      rw [hci] at hsub
      exact Nat.ModEq.add_right_cancel' _ hsub
    have hs_eq : ((a' j).val + (b' j).val) % cfg.r j = s := hmod_ab.symm
    have hpow_id : ∀ (u v : Fin (cfg.r j)), (u.val + v.val) % cfg.r j = s →
        cfg.primRoot j ^ (cfg.r j - 1 - v.val) =
        cfg.primRoot j ^ u.val * cfg.primRoot j ^ (cfg.r j - 1 - s) := by
      intro u v huv
      rw [← pow_add, pow_eq_pow_iff_modEq, hord]
      have h1 : cfg.r j - 1 - v.val + v.val + s ≡
          u.val + (cfg.r j - 1 - s) + v.val + s [MOD cfg.r j] := by
        have hlv : cfg.r j - 1 - v.val + v.val = cfg.r j - 1 := by omega
        have hls : cfg.r j - 1 - s + s = cfg.r j - 1 := by omega
        rw [hlv]
        have hstep : u.val + (cfg.r j - 1 - s) + v.val + s = (u.val + v.val) + (cfg.r j - 1) := by
          omega
        rw [hstep, add_comm (cfg.r j - 1) s]
        exact Nat.ModEq.add_right (cfg.r j - 1)
          (by rw [Nat.ModEq, Nat.mod_eq_of_lt hs_lt, huv])
      exact Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ h1)
    have hL := hpow_id (a j) (b j) rfl
    have hR := hpow_id (a' j) (b' j) hs_eq
    rw [hL, hR] at hsum
    simp only [Units.val_mul] at hsum
    have hfac : ((cfg.primRoot j ^ (a j).val : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j)) *
        (1 - ((cfg.primRoot j ^ (cfg.r j - 1 - s) : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j))) =
      ((cfg.primRoot j ^ (a' j).val : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j)) *
        (1 - ((cfg.primRoot j ^ (cfg.r j - 1 - s) : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j))) := by
      linear_combination hsum
    have hnz : (1 : ZMod (cfg.p j)) -
        ((cfg.primRoot j ^ (cfg.r j - 1 - s) : (ZMod (cfg.p j))ˣ) : ZMod (cfg.p j)) ≠ 0 := by
      intro hz
      have h1 : cfg.primRoot j ^ (cfg.r j - 1 - s) = cfg.primRoot j ^ 0 := by
        apply Units.ext
        simpa using (sub_eq_zero.mp hz).symm
      have hm := pow_eq_pow_iff_modEq.mp h1
      rw [hord, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hm
      omega
    have ha_eq_u := mul_right_cancel₀ hnz hfac
    have ha_eq : a j = a' j := cfg.primRoot_pow_injective j ha_eq_u
    have hb_mod : (b j).val % cfg.r j = (b' j).val % cfg.r j := by
      rw [ha_eq] at hmod_ab
      exact Nat.ModEq.add_left_cancel' _ hmod_ab
    have hb_eq : b j = b' j := Fin.ext (by
      rwa [Nat.mod_eq_of_lt (b j).isLt, Nat.mod_eq_of_lt (b' j).isLt] at hb_mod)
    have hcout : mrCarry cfg.r a b (j.val + 1) = mrCarry cfg.r a' b' (j.val + 1) := by
      rw [ha_eq, hb_eq, hci, hdg] at heq1
      have : cfg.r j * mrCarry cfg.r a b (j.val + 1) = cfg.r j * mrCarry cfg.r a' b' (j.val + 1) := by
        omega
      exact Nat.eq_of_mul_eq_mul_left hr this
    exact ⟨ha_eq, hb_eq, hcout⟩
  rcases hspec with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · have hqne : (cfg.pairOf (cfg.blkOf j)).1.2 ≠ (cfg.pairOf (cfg.blkOf j)).1.1 :=
      ne_of_gt (cfg.pairOf (cfg.blkOf j)).2
    have hg : ((x j).val + (y j).val) % cfg.r j ≠ cfg.r j - 1 := by
      unfold GoodAt at hgood
      simp only [hv, hw, true_and, true_or, ite_true] at hgood
      exact hgood
    have hF' := hF
    unfold F at hF'
    simp only [hv, hw, ite_true, hqne, ite_false] at hF'
    exact hcanon x y x' y' hg hF' (mrCarry_eq cfg.r cfg.r_pos x y j)
      (mrCarry_eq cfg.r cfg.r_pos x' y' j) hdig hcin
  · have hqne : (cfg.pairOf (cfg.blkOf j)).1.2 ≠ (cfg.pairOf (cfg.blkOf j)).1.1 :=
      ne_of_gt (cfg.pairOf (cfg.blkOf j)).2
    have hg : ((y j).val + (x j).val) % cfg.r j ≠ cfg.r j - 1 := by
      unfold GoodAt at hgood
      simp only [hv, hw, true_and, or_true, ite_true] at hgood
      rwa [add_comm]
    have hF' : cfg.F w j y + cfg.F v j x = cfg.F w j y' + cfg.F v j x' := by
      rw [add_comm (cfg.F w j y), add_comm (cfg.F w j y')]; exact hF
    unfold F at hF'
    simp only [hv, hw, ite_true, hqne, ite_false] at hF'
    -- Note mrCarry and mrDigit are symmetric in x and y
    have hsym_c : ∀ k, mrCarry cfg.r y x k = mrCarry cfg.r x y k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp only [mrCarry, ih, add_comm]
    have hsym_c' : ∀ k, mrCarry cfg.r y' x' k = mrCarry cfg.r x' y' k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp only [mrCarry, ih, add_comm]
    have hsym_d : mrDigit cfg.r cfg.r_pos y x j = mrDigit cfg.r cfg.r_pos x y j := by
      ext; simp [mrDigit, hsym_c, add_comm]
    have hsym_d' : mrDigit cfg.r cfg.r_pos y' x' j = mrDigit cfg.r cfg.r_pos x' y' j := by
      ext; simp [mrDigit, hsym_c', add_comm]
    obtain ⟨hy, hx, hc⟩ := hcanon y x y' x' hg hF' (mrCarry_eq cfg.r cfg.r_pos y x j)
      (mrCarry_eq cfg.r cfg.r_pos y' x' j) (by rw [hsym_d, hsym_d', hdig])
      (by rw [hsym_c, hsym_c', hcin])
    exact ⟨hx, hy, by rwa [hsym_c, hsym_c'] at hc⟩

/-- Injectivity of the special prime-coordinate map at a position `j`. -/
private lemma special_F_injective {v : Fin cfg.t} {j : Fin cfg.D₀}
    (hv : v = (cfg.pairOf (cfg.blkOf j)).1.1 ∨ v = (cfg.pairOf (cfg.blkOf j)).1.2)
    {x x' : cfg.Digit} (h : cfg.F v j x = cfg.F v j x') : x j = x' j := by
  unfold F at h
  rcases hv with h1 | h2
  · simp only [h1, ite_true] at h
    exact cfg.primRoot_pow_injective j h
  · have hne : (cfg.pairOf (cfg.blkOf j)).1.2 ≠ (cfg.pairOf (cfg.blkOf j)).1.1 :=
      ne_of_gt (cfg.pairOf (cfg.blkOf j)).2
    simp only [h2, hne, ite_false, ite_true] at h
    have hneg := neg_inj.mp h
    let a : Fin (cfg.r j) := ⟨cfg.r j - 1 - (x j).val, by have := cfg.r_pos j; omega⟩
    let b : Fin (cfg.r j) := ⟨cfg.r j - 1 - (x' j).val, by have := cfg.r_pos j; omega⟩
    have hab : a = b := cfg.primRoot_pow_injective j hneg
    have hval := congrArg Fin.val hab
    simp only [a, b] at hval
    exact Fin.ext (by have := (x j).isLt; have := (x' j).isLt; omega)

/-- Recovering `y j` and `carry (j + 1)` from `x j`, `carry j`, and `mrDigit j`. -/
private lemma recover_other_and_carry {j : Fin cfg.D₀} {x y x' y' : cfg.Digit}
    (hx : x j = x' j)
    (hdig : mrDigit cfg.r cfg.r_pos x y j = mrDigit cfg.r cfg.r_pos x' y' j)
    (hcin : mrCarry cfg.r x y j.val = mrCarry cfg.r x' y' j.val) :
    y j = y' j ∧ mrCarry cfg.r x y (j.val + 1) = mrCarry cfg.r x' y' (j.val + 1) := by
  have heq1 := mrCarry_eq cfg.r cfg.r_pos x y j
  have heq2 := mrCarry_eq cfg.r cfg.r_pos x' y' j
  have hmod : (y j).val % cfg.r j = (y' j).val % cfg.r j := by
    have h1 : (x j).val + (y j).val + mrCarry cfg.r x y j.val ≡
        (x' j).val + (y' j).val + mrCarry cfg.r x' y' j.val [MOD cfg.r j] := by
      rw [heq1, heq2, hdig]
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    rw [hx, hcin] at h1
    exact Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ h1)
  have hy : y j = y' j := Fin.ext (by
    rwa [Nat.mod_eq_of_lt (y j).isLt, Nat.mod_eq_of_lt (y' j).isLt] at hmod)
  have hcout : mrCarry cfg.r x y (j.val + 1) = mrCarry cfg.r x' y' (j.val + 1) := by
    rw [hx, hy, hcin, hdig] at heq1
    have : cfg.r j * mrCarry cfg.r x y (j.val + 1) = cfg.r j * mrCarry cfg.r x' y' (j.val + 1) := by
      omega
    exact Nat.eq_of_mul_eq_mul_left (cfg.r_pos j) this
  exact ⟨hy, hcout⟩

/-- Decoding a single block when `v` is special and `w` is ordinary. -/
private lemma decode_block_one_special {v w : Fin cfg.t} (B : Fin cfg.nBlks)
    {x y x' y' : cfg.Digit}
    (hv : v = (cfg.pairOf B).1.1 ∨ v = (cfg.pairOf B).1.2)
    (hw : w ≠ (cfg.pairOf B).1.1 ∧ w ≠ (cfg.pairOf B).1.2)
    (hgood : cfg.GoodPair v w x y)
    (hgood' : cfg.GoodPair v w x' y')
    (hF : ∀ j : Fin cfg.D₀, cfg.F v j x + cfg.F w j y = cfg.F v j x' + cfg.F w j y')
    (hdig : mrDigit cfg.r cfg.r_pos x y = mrDigit cfg.r cfg.r_pos x' y')
    (hcin : mrCarry cfg.r x y (B.val * cfg.kBlk) = mrCarry cfg.r x' y' (B.val * cfg.kBlk)) :
    (∀ c : Fin cfg.kBlk, x (cfg.posOf B c) = x' (cfg.posOf B c) ∧
      y (cfg.posOf B c) = y' (cfg.posOf B c)) ∧
    mrCarry cfg.r x y ((B.val + 1) * cfg.kBlk) = mrCarry cfg.r x' y' ((B.val + 1) * cfg.kBlk) := by
  set q := cfg.pairOf B
  set a₀ : ℕ := 2 * (cfg.ordIdx q w hw).val
  have ha₀_lt : a₀ + 1 < cfg.kBlk := by
    have := (cfg.ordIdx q w hw).isLt; unfold kBlk; omega
  have hF_ord : ∀ (c : Fin cfg.kBlk) (z : cfg.Digit),
      cfg.F w (cfg.posOf B c) z =
        (cfg.ordCoeff w (cfg.posOf B c) : ZMod (cfg.p (cfg.posOf B c))) *
          ((z (cfg.predPos (cfg.posOf B c))).val : ZMod (cfg.p (cfg.posOf B c))) := by
    intro c z
    dsimp only [F]
    rw [cfg.blkOf_posOf]
    simp [q, hw.1, hw.2]
  have hcoeff0 : ∀ c : Fin cfg.kBlk, (c.val = a₀ ∨ c.val = a₀ + 1) →
      cfg.ordCoeff w (cfg.posOf B c) = 0 := by
    intro c hc
    dsimp only [ordCoeff]
    rw [cfg.blkOf_posOf, cfg.offOf_posOf]
    dsimp only [q] at hw
    simp [hw, hc, a₀, q]
  -- Step 1: recover x at a₀ and a₀ + 1
  have hx_a0 : x (cfg.posOf B ⟨a₀, by omega⟩) = x' (cfg.posOf B ⟨a₀, by omega⟩) := by
    have h1 := hF (cfg.posOf B ⟨a₀, by omega⟩)
    rw [hF_ord, hF_ord, hcoeff0 ⟨a₀, by omega⟩ (Or.inl rfl)] at h1
    simp only [Nat.cast_zero, zero_mul, add_zero] at h1
    exact cfg.special_F_injective (by rwa [cfg.blkOf_posOf]) h1
  have hx_a1 : x (cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩) = x' (cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩) := by
    have h1 := hF (cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩)
    rw [hF_ord, hF_ord, hcoeff0 ⟨a₀ + 1, ha₀_lt⟩ (Or.inr rfl)] at h1
    simp only [Nat.cast_zero, zero_mul, add_zero] at h1
    exact cfg.special_F_injective (by rwa [cfg.blkOf_posOf]) h1
  -- Step 2: recover carry into a₀ + 1 using y_{a₀} ≠ r - 1
  have hy_ne : ∀ z₁ z₂ : cfg.Digit, cfg.GoodPair v w z₁ z₂ →
      (z₂ (cfg.posOf B ⟨a₀, by omega⟩)).val ≠ cfg.r (cfg.posOf B ⟨a₀, by omega⟩) - 1 := by
    intro z₁ z₂ hg
    have hga := hg (cfg.posOf B ⟨a₀, by omega⟩)
    dsimp only [GoodAt] at hga
    rw [cfg.blkOf_posOf, cfg.offOf_posOf] at hga
    have hnotboth : ¬ ((v = (cfg.pairOf B).1.1 ∧ w = (cfg.pairOf B).1.2) ∨
        (v = (cfg.pairOf B).1.2 ∧ w = (cfg.pairOf B).1.1)) := by
      dsimp only [q] at hw; rcases hw with ⟨hw1, hw2⟩; tauto
    have hv' : v = (cfg.pairOf B).1.1 ∨ v = (cfg.pairOf B).1.2 := hv
    have hw' : w ≠ (cfg.pairOf B).1.1 ∧ w ≠ (cfg.pairOf B).1.2 := hw
    simp only [hv', hw', and_false, or_self, ite_false, ite_true] at hga
    rw [dif_pos hw'] at hga
    exact hga rfl
  have hcarry_a1 : mrCarry cfg.r x y ((cfg.posOf B ⟨a₀, by omega⟩).val + 1) =
      mrCarry cfg.r x' y' ((cfg.posOf B ⟨a₀, by omega⟩).val + 1) := by
    set ja := cfg.posOf B ⟨a₀, by omega⟩
    have h1 := mrCarry_eq cfg.r cfg.r_pos x y ja
    have h2 := mrCarry_eq cfg.r cfg.r_pos x' y' ja
    have hc1 := mrCarry_le_one cfg.r x y ja.val
    have hc2 := mrCarry_le_one cfg.r x' y' ja.val
    have hc1' := mrCarry_le_one cfg.r x y (ja.val + 1)
    have hc2' := mrCarry_le_one cfg.r x' y' (ja.val + 1)
    have hy1 : (y ja).val < cfg.r ja - 1 := by
      have := (y ja).isLt; have := hy_ne x y hgood; omega
    have hy2 : (y' ja).val < cfg.r ja - 1 := by
      have := (y' ja).isLt; have := hy_ne x' y' hgood'; omega
    have hdg : (mrDigit cfg.r cfg.r_pos x y ja).val = (mrDigit cfg.r cfg.r_pos x' y' ja).val :=
      congrArg (fun f => (f ja).val) hdig
    have hxval : (x ja).val = (x' ja).val := congrArg Fin.val hx_a0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1' with h | h <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc2' with h' | h'
    · rw [h, h']
    · rw [h] at h1; rw [h'] at h2; omega
    · rw [h] at h1; rw [h'] at h2; omega
    · rw [h, h']
  -- Helper: single forward step at offset c when y_{pred} and carry_in are known
  have hstep_fwd : ∀ (c : Fin cfg.kBlk),
      y (cfg.predPos (cfg.posOf B c)) = y' (cfg.predPos (cfg.posOf B c)) →
      mrCarry cfg.r x y (cfg.posOf B c).val = mrCarry cfg.r x' y' (cfg.posOf B c).val →
      x (cfg.posOf B c) = x' (cfg.posOf B c) ∧
      y (cfg.posOf B c) = y' (cfg.posOf B c) ∧
      mrCarry cfg.r x y ((cfg.posOf B c).val + 1) = mrCarry cfg.r x' y' ((cfg.posOf B c).val + 1) := by
    intro c hyp hci
    have h1 := hF (cfg.posOf B c)
    rw [hF_ord, hF_ord, hyp] at h1
    have hFx : cfg.F v (cfg.posOf B c) x = cfg.F v (cfg.posOf B c) x' := add_right_cancel h1
    have hx : x (cfg.posOf B c) = x' (cfg.posOf B c) :=
      cfg.special_F_injective (by rwa [cfg.blkOf_posOf]) hFx
    obtain ⟨hy, hco⟩ := cfg.recover_other_and_carry hx (congr_fun hdig _) hci
    exact ⟨hx, hy, hco⟩
  -- Step 3: recover y and carry_out at a₀ + 1
  have h_a1 : y (cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩) = y' (cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩) ∧
      mrCarry cfg.r x y ((cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩).val + 1) =
        mrCarry cfg.r x' y' ((cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩).val + 1) := by
    have hci : mrCarry cfg.r x y (cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩).val =
        mrCarry cfg.r x' y' (cfg.posOf B ⟨a₀ + 1, ha₀_lt⟩).val := by
      simpa [posOf, add_assoc] using hcarry_a1
    exact cfg.recover_other_and_carry hx_a1 (congr_fun hdig _) hci
  -- Step 4: walk forward from a₀ + 1 to kBlk - 1
  have htail : ∀ k : ℕ, a₀ + 1 ≤ k → (hk : k < cfg.kBlk) →
      x (cfg.posOf B ⟨k, hk⟩) = x' (cfg.posOf B ⟨k, hk⟩) ∧
      y (cfg.posOf B ⟨k, hk⟩) = y' (cfg.posOf B ⟨k, hk⟩) ∧
      mrCarry cfg.r x y ((cfg.posOf B ⟨k, hk⟩).val + 1) =
        mrCarry cfg.r x' y' ((cfg.posOf B ⟨k, hk⟩).val + 1) := by
    intro k hge hk
    induction k, hge using Nat.le_induction with
    | base => exact ⟨hx_a1, h_a1.1, h_a1.2⟩
    | succ m hm ih =>
      obtain ⟨_, hym, hcm⟩ := ih (by omega)
      have hpred : cfg.predPos (cfg.posOf B ⟨m + 1, hk⟩) = cfg.posOf B ⟨m, by omega⟩ := by
        simp only [predPos, blkOf_posOf, offOf_posOf]
        congr 1; ext; simp only
        have : (m + 1 + cfg.kBlk - 1) % cfg.kBlk = m := by
          rw [show m + 1 + cfg.kBlk - 1 = m + cfg.kBlk by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        exact this
      have hci : mrCarry cfg.r x y (cfg.posOf B ⟨m + 1, hk⟩).val =
          mrCarry cfg.r x' y' (cfg.posOf B ⟨m + 1, hk⟩).val := by
        simpa [posOf, add_assoc] using hcm
      exact hstep_fwd ⟨m + 1, hk⟩ (by rwa [hpred]) hci
  -- Extract y_last and outgoing carry
  have hlast := htail (cfg.kBlk - 1) (by omega) (by have := cfg.kBlk_pos; omega)
  have hcout : mrCarry cfg.r x y ((B.val + 1) * cfg.kBlk) =
      mrCarry cfg.r x' y' ((B.val + 1) * cfg.kBlk) := by
    have heq : (cfg.posOf B ⟨cfg.kBlk - 1, by have := cfg.kBlk_pos; omega⟩).val + 1 =
        (B.val + 1) * cfg.kBlk := by
      simp only [posOf]; rw [add_mul, one_mul]; have := cfg.kBlk_pos; omega
    rw [← heq]; exact hlast.2.2
  -- Step 5: walk forward from 0 to a₀ - 1
  have hhead : ∀ (k : ℕ) (hk : k ≤ a₀),
      (∀ (m : ℕ) (hm : m < k), x (cfg.posOf B ⟨m, by omega⟩) = x' (cfg.posOf B ⟨m, by omega⟩) ∧
        y (cfg.posOf B ⟨m, by omega⟩) = y' (cfg.posOf B ⟨m, by omega⟩)) ∧
      mrCarry cfg.r x y (B.val * cfg.kBlk + k) = mrCarry cfg.r x' y' (B.val * cfg.kBlk + k) := by
    intro k hle
    induction k with
    | zero => exact ⟨fun m hm => by omega, by simpa using hcin⟩
    | succ m ih =>
      obtain ⟨ihm, hcm⟩ := ih (by omega)
      have hpred_eq : y (cfg.predPos (cfg.posOf B ⟨m, by omega⟩)) =
          y' (cfg.predPos (cfg.posOf B ⟨m, by omega⟩)) := by
        cases m with
        | zero =>
          have hpr : cfg.predPos (cfg.posOf B ⟨0, cfg.kBlk_pos⟩) =
              cfg.posOf B ⟨cfg.kBlk - 1, by have := cfg.kBlk_pos; omega⟩ := by
            simp only [predPos, blkOf_posOf, offOf_posOf]
            congr 1; ext; simp [Nat.mod_eq_of_lt (by have := cfg.kBlk_pos; omega : cfg.kBlk - 1 < cfg.kBlk)]
          rw [hpr]; exact hlast.2.1
        | succ m' =>
          have hpr : cfg.predPos (cfg.posOf B ⟨m' + 1, by omega⟩) = cfg.posOf B ⟨m', by omega⟩ := by
            simp only [predPos, blkOf_posOf, offOf_posOf]
            congr 1; ext; simp only
            rw [show m' + 1 + cfg.kBlk - 1 = m' + cfg.kBlk by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hpr]; exact (ihm m' (Nat.lt_succ_self m')).2
      have hstep := hstep_fwd ⟨m, by omega⟩ hpred_eq hcm
      refine ⟨fun r hr => ?_, by simpa [posOf, add_assoc] using hstep.2.2⟩
      by_cases hrm : r < m
      · exact ihm r hrm
      · have hreq : r = m := by omega
        subst hreq
        exact ⟨hstep.1, hstep.2.1⟩
  obtain ⟨hhead_xy, hcarry_a0⟩ := hhead a₀ le_rfl
  -- Step 6: recover y at a₀
  have hy_a0 : y (cfg.posOf B ⟨a₀, by omega⟩) = y' (cfg.posOf B ⟨a₀, by omega⟩) :=
    (cfg.recover_other_and_carry hx_a0 (congr_fun hdig _) hcarry_a0).1
  refine ⟨fun c => ?_, hcout⟩
  by_cases hc1 : c.val < a₀
  · exact hhead_xy c.val hc1
  · by_cases hc2 : c.val = a₀
    · have : c = ⟨a₀, by omega⟩ := Fin.ext hc2
      rw [this]; exact ⟨hx_a0, hy_a0⟩
    · have ht := htail c.val (by omega) c.isLt
      exact ⟨ht.1, ht.2.1⟩

set_option maxHeartbeats 800000 in
/-- Decoding a single position when both `v` and `w` are ordinary. -/
private lemma decode_pos_both_ordinary {v w : Fin cfg.t} {j : Fin cfg.D₀} (hvw : v ≠ w)
    {x y x' y' : cfg.Digit}
    (hv : v ≠ (cfg.pairOf (cfg.blkOf j)).1.1 ∧ v ≠ (cfg.pairOf (cfg.blkOf j)).1.2)
    (hw : w ≠ (cfg.pairOf (cfg.blkOf j)).1.1 ∧ w ≠ (cfg.pairOf (cfg.blkOf j)).1.2)
    (hgood : cfg.GoodAt v w j x y)
    (hgood' : cfg.GoodAt v w j x' y')
    (hFsucc : cfg.F v (cfg.succPos j) x + cfg.F w (cfg.succPos j) y =
              cfg.F v (cfg.succPos j) x' + cfg.F w (cfg.succPos j) y')
    (hdig : mrDigit cfg.r cfg.r_pos x y j = mrDigit cfg.r cfg.r_pos x' y' j)
    (hcin : mrCarry cfg.r x y j.val = mrCarry cfg.r x' y' j.val) :
    x j = x' j ∧ y j = y' j ∧ mrCarry cfg.r x y (j.val + 1) = mrCarry cfg.r x' y' (j.val + 1) := by
  have hblk_s : cfg.blkOf (cfg.succPos j) = cfg.blkOf j := by
    simp [succPos, blkOf_posOf]
  have hv_s : v ≠ (cfg.pairOf (cfg.blkOf (cfg.succPos j))).1.1 ∧
      v ≠ (cfg.pairOf (cfg.blkOf (cfg.succPos j))).1.2 := by rwa [hblk_s]
  have hw_s : w ≠ (cfg.pairOf (cfg.blkOf (cfg.succPos j))).1.1 ∧
      w ≠ (cfg.pairOf (cfg.blkOf (cfg.succPos j))).1.2 := by rwa [hblk_s]
  set p := cfg.p (cfg.succPos j)
  set r := cfg.r j
  set A : ℕ := cfg.ordCoeff v (cfg.succPos j)
  set B : ℕ := cfg.ordCoeff w (cfg.succPos j)
  obtain ⟨hAB_ne, hAB_dvd⟩ := cfg.ordCoeff_ne_and_dvd hvw hv_s hw_s
  obtain ⟨qAB, hqAB⟩ := hAB_dvd
  -- Unpack F at succPos j
  have hF_eq : ((A : ℤ) * (x j).val + (B : ℤ) * (y j).val : ZMod p) =
      ((A : ℤ) * (x' j).val + (B : ℤ) * (y' j).val : ZMod p) := by
    dsimp only [F] at hFsucc
    simp only [hv_s.1, hv_s.2, hw_s.1, hw_s.2, ite_false] at hFsucc
    rw [cfg.predPos_succPos] at hFsucc
    simpa [A, B, p] using hFsucc
  set dv : ℤ := (x j).val - (x' j).val
  set dw : ℤ := (y j).val - (y' j).val
  set dh : ℤ := (mrCarry cfg.r x y (j.val + 1) : ℤ) - (mrCarry cfg.r x' y' (j.val + 1) : ℤ)
  have hdh_abs : dh = -1 ∨ dh = 0 ∨ dh = 1 := by
    have h1 := mrCarry_le_one cfg.r x y (j.val + 1)
    have h2 := mrCarry_le_one cfg.r x' y' (j.val + 1)
    omega
  have hsum_vw : dv + dw = dh * (r : ℤ) := by
    have e1 := mrCarry_eq cfg.r cfg.r_pos x y j
    have e2 := mrCarry_eq cfg.r cfg.r_pos x' y' j
    have hd : (mrDigit cfg.r cfg.r_pos x y j).val = (mrDigit cfg.r cfg.r_pos x' y' j).val :=
      congrArg Fin.val hdig
    have e1z : ((x j).val : ℤ) + (y j).val + mrCarry cfg.r x y j.val =
        (mrDigit cfg.r cfg.r_pos x y j).val + (r : ℤ) * mrCarry cfg.r x y (j.val + 1) := by
      exact_mod_cast e1
    have e2z : ((x' j).val : ℤ) + (y' j).val + mrCarry cfg.r x' y' j.val =
        (mrDigit cfg.r cfg.r_pos x' y' j).val + (r : ℤ) * mrCarry cfg.r x' y' (j.val + 1) := by
      exact_mod_cast e2
    have hcz : (mrCarry cfg.r x y j.val : ℤ) = (mrCarry cfg.r x' y' j.val : ℤ) := by
      exact_mod_cast hcin
    have hdz : ((mrDigit cfg.r cfg.r_pos x y j).val : ℤ) =
        ((mrDigit cfg.r cfg.r_pos x' y' j).val : ℤ) := by exact_mod_cast hd
    dsimp only [dv, dw, dh]; linarith
  have hAp : (p : ℤ) ∣ (A : ℤ) * dv + (B : ℤ) * dw := by
    have hsub : (((A : ℤ) * dv + (B : ℤ) * dw : ℤ) : ZMod p) = 0 := by
      have : ((A : ℤ) * dv + (B : ℤ) * dw : ℤ) =
          ((A : ℤ) * (x j).val + (B : ℤ) * (y j).val) -
          ((A : ℤ) * (x' j).val + (B : ℤ) * (y' j).val) := by dsimp only [dv, dw]; ring
      rw [this, Int.cast_sub]
      exact sub_eq_zero.mpr (by push_cast at hF_eq ⊢; exact hF_eq)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
  have hAB_mul : (p : ℤ) ∣ ((A : ℤ) - (B : ℤ)) * (dv + qAB * dh * ((r : ℤ) - (p : ℤ))) := by
    have hid : ((A : ℤ) - (B : ℤ)) * (dv + qAB * dh * ((r : ℤ) - (p : ℤ))) =
        ((A : ℤ) * dv + (B : ℤ) * dw) - (B : ℤ) * dh * (p : ℤ) := by
      have hdw : dw = dh * (r : ℤ) - dv := by linarith
      rw [hdw]
      have hB' : (B : ℤ) = ((A : ℤ) - (B : ℤ)) * qAB := hqAB
      calc ((A : ℤ) - (B : ℤ)) * (dv + qAB * dh * ((r : ℤ) - (p : ℤ)))
          = ((A : ℤ) - (B : ℤ)) * dv + (((A : ℤ) - (B : ℤ)) * qAB) * dh * ((r : ℤ) - (p : ℤ)) := by ring
        _ = ((A : ℤ) - (B : ℤ)) * dv + (B : ℤ) * dh * ((r : ℤ) - (p : ℤ)) := by rw [← hB']
        _ = (A : ℤ) * dv + (B : ℤ) * (dh * (r : ℤ) - dv) - (B : ℤ) * dh * (p : ℤ) := by ring
    rw [hid]
    exact dvd_sub hAp ⟨(B : ℤ) * dh, by ring⟩
  have hp_not_dvd : ¬ ((p : ℤ) ∣ (A : ℤ) - (B : ℤ)) := by
    intro hd
    have hK := cfg.hH
    have hA_le : A ≤ Finset.univ.sup cfg.a := cfg.ordCoeff_le_K v (cfg.succPos j)
    have hB_le : B ≤ Finset.univ.sup cfg.a := cfg.ordCoeff_le_K w (cfg.succPos j)
    have hp_ge : cfg.H ≤ p := cfg.hp_ge (cfg.succPos j)
    have hna : p ∣ Int.natAbs ((A : ℤ) - (B : ℤ)) := Int.ofNat_dvd_left.mp hd
    have hpos : 0 < Int.natAbs ((A : ℤ) - (B : ℤ)) := Int.natAbs_pos.mpr (by omega)
    have hle := Nat.le_of_dvd hpos hna
    omega
  have hp_dvd_v : (p : ℤ) ∣ dv + qAB * dh * ((r : ℤ) - (p : ℤ)) := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (cfg.hp_prime (cfg.succPos j))
    rcases hprime.dvd_or_dvd hAB_mul with h1 | h2
    · exact absurd h1 hp_not_dvd
    · exact h2
  -- Extract bounds from GoodAt
  have extract_good : ∀ (z₁ z₂ : cfg.Digit), cfg.GoodAt v w j z₁ z₂ →
      cfg.marginL ≤ (z₁ j).val ∧ (z₁ j).val + cfg.marginL < r ∧
      cfg.marginL ≤ (z₂ j).val ∧ (z₂ j).val + cfg.marginL < r := by
    intro z₁ z₂ hg
    unfold GoodAt at hg
    have h1 : ¬ ((v = (cfg.pairOf (cfg.blkOf j)).1.1 ∧ w = (cfg.pairOf (cfg.blkOf j)).1.2) ∨
        (v = (cfg.pairOf (cfg.blkOf j)).1.2 ∧ w = (cfg.pairOf (cfg.blkOf j)).1.1)) := by
      rcases hv with ⟨h1, h2⟩; tauto
    have h2 : ¬ (v = (cfg.pairOf (cfg.blkOf j)).1.1 ∨ v = (cfg.pairOf (cfg.blkOf j)).1.2) := by
      rcases hv with ⟨h1, h2⟩; tauto
    have h3 : ¬ (w = (cfg.pairOf (cfg.blkOf j)).1.1 ∨ w = (cfg.pairOf (cfg.blkOf j)).1.2) := by
      rcases hw with ⟨h1, h2⟩; tauto
    simp only [h1, h2, h3, ite_false] at hg
    exact hg
  obtain ⟨hxL, hxR, hyL, hyR⟩ := extract_good x y hgood
  obtain ⟨hx'L, hx'R, hy'L, hy'R⟩ := extract_good x' y' hgood'
  have hdv_bound : Int.natAbs dv < r - 2 * cfg.marginL := by omega
  have hdw_bound : Int.natAbs dw < r - 2 * cfg.marginL := by omega
  -- Bound |qAB * dh * (r - p)| < marginL
  have hqAB_bound : Int.natAbs qAB ≤ Finset.univ.sup cfg.a := by
    have hB_le := cfg.ordCoeff_le_K w (cfg.succPos j)
    have hmul : Int.natAbs ((A : ℤ) - (B : ℤ)) * Int.natAbs qAB = B := by
      have := congrArg Int.natAbs hqAB
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this.symm
    have hge1 : 1 ≤ Int.natAbs ((A : ℤ) - (B : ℤ)) := Int.natAbs_pos.mpr (by omega)
    nlinarith only [hB_le, hmul, hge1]
  have hrp_bound : Int.natAbs ((r : ℤ) - (p : ℤ)) ≤ 1 + cfg.Δ := by
    have h := cfg.p_sub_r_le (cfg.succPos j) j
    have heq : ((r : ℤ) - (p : ℤ)) = -((p : ℤ) - (r : ℤ)) := by ring
    rw [heq, Int.natAbs_neg]
    exact h
  set v₀ : ℤ := -qAB * dh * ((r : ℤ) - (p : ℤ))
  have hv₀_bound : Int.natAbs v₀ < cfg.marginL := by
    have hdh_le : Int.natAbs dh ≤ 1 := by rcases hdh_abs with h | h | h <;> simp [h]
    have h1 : Int.natAbs v₀ = Int.natAbs qAB * Int.natAbs dh * Int.natAbs ((r : ℤ) - (p : ℤ)) := by
      dsimp only [v₀]; rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg]
    have h2 : Int.natAbs v₀ ≤ Finset.univ.sup cfg.a * (1 + cfg.Δ) := by
      rw [h1]
      calc Int.natAbs qAB * Int.natAbs dh * Int.natAbs ((r : ℤ) - (p : ℤ))
          ≤ Finset.univ.sup cfg.a * 1 * (1 + cfg.Δ) :=
            Nat.mul_le_mul (Nat.mul_le_mul hqAB_bound hdh_le) hrp_bound
        _ = Finset.univ.sup cfg.a * (1 + cfg.Δ) := by ring
    unfold marginL
    nlinarith only [h2]
  -- From p | (dv - v₀), deduce dv = v₀
  rcases hp_dvd_v with ⟨m, hm⟩
  have hdv_eq : dv = v₀ + (p : ℤ) * m := by dsimp only [v₀]; linarith only [hm]
  have hm_zero : m = 0 := by
    by_contra hm0
    have hm1 : 1 ≤ Int.natAbs m := Int.natAbs_pos.mpr hm0
    have hpm : p ≤ Int.natAbs ((p : ℤ) * m) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right p hm1
    have h4L := cfg.four_marginL_lt_r j
    have hpr : Int.natAbs ((r : ℤ) - (p : ℤ)) < cfg.marginL := by
      unfold marginL; nlinarith only [hrp_bound]
    -- |dv| ≥ p - |v₀| > r - 2*marginL, contradicting hdv_bound
    have htri : Int.natAbs ((p : ℤ) * m) ≤ Int.natAbs dv + Int.natAbs v₀ := by
      have : (p : ℤ) * m = dv + (-v₀) := by linarith only [hdv_eq]
      rw [this]
      calc Int.natAbs (dv + -v₀) ≤ Int.natAbs dv + Int.natAbs (-v₀) := Int.natAbs_add_le _ _
        _ = Int.natAbs dv + Int.natAbs v₀ := by rw [Int.natAbs_neg]
    omega
  rw [hm_zero, mul_zero, add_zero] at hdv_eq
  -- Now |dv| = |v₀| < marginL, so dh must be 0
  have hdh_zero : dh = 0 := by
    rcases hdh_abs with h | h | h
    · have hdw_eq : dw = -(r : ℤ) - v₀ := by rw [h, hdv_eq] at hsum_vw; linarith only [hsum_vw]
      have h4L := cfg.four_marginL_lt_r j
      omega
    · exact h
    · have hdw_eq : dw = (r : ℤ) - v₀ := by rw [h, hdv_eq] at hsum_vw; linarith only [hsum_vw]
      have h4L := cfg.four_marginL_lt_r j
      omega
  have hv0_zero : v₀ = 0 := by dsimp only [v₀]; rw [hdh_zero]; ring
  have hdv0 : dv = 0 := by rw [hdv_eq, hv0_zero]
  have hdw0 : dw = 0 := by rw [hdv0, hdh_zero] at hsum_vw; linarith only [hsum_vw]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), by omega⟩

set_option maxHeartbeats 800000 in
/-- Sum decoder theorem: for `v ≠ w`, the sum map `(x, y) ↦ pt v x + pt w y` is injective
on `GoodPair v w`. -/
theorem sum_injective_on_good {v w : Fin cfg.t} (hvw : v ≠ w)
    {x y x' y' : cfg.Digit}
    (hg : cfg.GoodPair v w x y) (hg' : cfg.GoodPair v w x' y')
    (hsum : cfg.pt v x + cfg.pt w y = cfg.pt v x' + cfg.pt w y') :
    x = x' ∧ y = y' := by
  have hR : ((mixedVal cfg.r x + mixedVal cfg.r y : ℕ) : ZMod cfg.R) =
      ((mixedVal cfg.r x' + mixedVal cfg.r y' : ℕ) : ZMod cfg.R) := by
    have h1 := congrArg (fun z => (cfg.crtQ z).1) hsum
    simp only [map_add, pt, RingEquiv.apply_symm_apply, Prod.fst_add] at h1
    rw [Nat.cast_add, Nat.cast_add]
    exact h1
  have hF : ∀ j : Fin cfg.D₀, cfg.F v j x + cfg.F w j y = cfg.F v j x' + cfg.F w j y' := by
    intro j
    have h1 := congrArg (fun z => (cfg.crtQ z).2 j) hsum
    simp only [map_add, pt, RingEquiv.apply_symm_apply, Prod.snd_add, Pi.add_apply] at h1
    exact h1
  have hdig : mrDigit cfg.r cfg.r_pos x y = mrDigit cfg.r cfg.r_pos x' y' :=
    mrDigit_eq_of_zmod_eq cfg.r cfg.r_pos x y x' y' hR
  -- Induction over block index 0 .. nBlks
  have hblk_ind : ∀ b : ℕ, b ≤ cfg.nBlks →
      (∀ B : Fin cfg.nBlks, B.val < b → ∀ c : Fin cfg.kBlk,
        x (cfg.posOf B c) = x' (cfg.posOf B c) ∧ y (cfg.posOf B c) = y' (cfg.posOf B c)) ∧
      mrCarry cfg.r x y (b * cfg.kBlk) = mrCarry cfg.r x' y' (b * cfg.kBlk) := by
    intro b hb
    induction b with
    | zero => exact ⟨fun B hB => by omega, by simp [mrCarry]⟩
    | succ b ih =>
      obtain ⟨ih_xy, ih_c⟩ := ih (by omega)
      let B : Fin cfg.nBlks := ⟨b, by omega⟩
      set q := cfg.pairOf B
      have hB_res :
          (∀ c : Fin cfg.kBlk, x (cfg.posOf B c) = x' (cfg.posOf B c) ∧
            y (cfg.posOf B c) = y' (cfg.posOf B c)) ∧
          mrCarry cfg.r x y ((b + 1) * cfg.kBlk) = mrCarry cfg.r x' y' ((b + 1) * cfg.kBlk) := by
        by_cases hboth : (v = q.1.1 ∧ w = q.1.2) ∨ (v = q.1.2 ∧ w = q.1.1)
        · -- Walk through c = 0 .. kBlk - 1
          have hc_ind : ∀ m : ℕ, m ≤ cfg.kBlk →
              (∀ c : Fin cfg.kBlk, c.val < m → x (cfg.posOf B c) = x' (cfg.posOf B c) ∧
                y (cfg.posOf B c) = y' (cfg.posOf B c)) ∧
              mrCarry cfg.r x y (b * cfg.kBlk + m) = mrCarry cfg.r x' y' (b * cfg.kBlk + m) := by
            intro m hm
            induction m with
            | zero => exact ⟨fun c hc => by omega, by simpa using ih_c⟩
            | succ m ihm =>
              obtain ⟨ih1, ih2⟩ := ihm (by omega)
              let c₀ : Fin cfg.kBlk := ⟨m, by omega⟩
              have hspec' : (v = (cfg.pairOf (cfg.blkOf (cfg.posOf B c₀))).1.1 ∧
                  w = (cfg.pairOf (cfg.blkOf (cfg.posOf B c₀))).1.2) ∨
                  (v = (cfg.pairOf (cfg.blkOf (cfg.posOf B c₀))).1.2 ∧
                  w = (cfg.pairOf (cfg.blkOf (cfg.posOf B c₀))).1.1) := by
                rwa [cfg.blkOf_posOf]
              obtain ⟨hx, hy, hco⟩ := cfg.decode_pos_both_special hspec' (hg _) (hF _)
                (congr_fun hdig _) (by simpa [posOf, B, c₀] using ih2)
              refine ⟨fun c hc => ?_, by simpa [posOf, B, c₀, add_assoc] using hco⟩
              by_cases hlt : c.val < m
              · exact ih1 c hlt
              · have heq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
                rw [heq]; exact ⟨hx, hy⟩
          obtain ⟨h1, h2⟩ := hc_ind cfg.kBlk le_rfl
          exact ⟨fun c => h1 c c.isLt, by simpa [add_mul, one_mul] using h2⟩
        · by_cases hv_sp : v = q.1.1 ∨ v = q.1.2
          · have hw_ord : w ≠ q.1.1 ∧ w ≠ q.1.2 := by
              rcases hv_sp with h | h
              · exact ⟨fun h' => hvw (h.trans h'.symm), fun h' => hboth (Or.inl ⟨h, h'⟩)⟩
              · exact ⟨fun h' => hboth (Or.inr ⟨h, h'⟩), fun h' => hvw (h.trans h'.symm)⟩
            exact cfg.decode_block_one_special B hv_sp hw_ord hg hg' hF hdig ih_c
          · by_cases hw_sp : w = q.1.1 ∨ w = q.1.2
            · have hv_ord : v ≠ q.1.1 ∧ v ≠ q.1.2 := by
                tauto
              have hsym_c : ∀ k, mrCarry cfg.r y x k = mrCarry cfg.r x y k := by
                intro k; induction k with | zero => rfl | succ k ih => simp only [mrCarry, ih, add_comm]
              have hsym_c' : ∀ k, mrCarry cfg.r y' x' k = mrCarry cfg.r x' y' k := by
                intro k; induction k with | zero => rfl | succ k ih => simp only [mrCarry, ih, add_comm]
              have hsym_d : mrDigit cfg.r cfg.r_pos y x = mrDigit cfg.r cfg.r_pos y' x' := by
                funext j; ext
                have h1 : (mrDigit cfg.r cfg.r_pos y x j).val = (mrDigit cfg.r cfg.r_pos x y j).val := by
                  simp [mrDigit, hsym_c, add_comm]
                have h2 : (mrDigit cfg.r cfg.r_pos y' x' j).val = (mrDigit cfg.r cfg.r_pos x' y' j).val := by
                  simp [mrDigit, hsym_c', add_comm]
                rw [h1, h2, hdig]
              have hsym_g : ∀ z₁ z₂, cfg.GoodPair v w z₁ z₂ → cfg.GoodPair w v z₂ z₁ := by
                intro z₁ z₂ h j
                have hj := h j
                dsimp only [GoodAt] at hj ⊢
                set qj := cfg.pairOf (cfg.blkOf j)
                by_cases h1 : (v = qj.1.1 ∧ w = qj.1.2) ∨ (v = qj.1.2 ∧ w = qj.1.1)
                · have h1' : (w = qj.1.1 ∧ v = qj.1.2) ∨ (w = qj.1.2 ∧ v = qj.1.1) := by
                    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inr ⟨b, a⟩; exact Or.inl ⟨b, a⟩]
                  rw [if_pos h1] at hj; rw [if_pos h1']
                  rwa [add_comm]
                · have h1' : ¬ ((w = qj.1.1 ∧ v = qj.1.2) ∨ (w = qj.1.2 ∧ v = qj.1.1)) := by
                    rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact h1 (by tauto)
                  rw [if_neg h1] at hj; rw [if_neg h1']
                  by_cases h2 : v = qj.1.1 ∨ v = qj.1.2
                  · have h3 : ¬ (w = qj.1.1 ∨ w = qj.1.2) := by
                      rintro (hw1 | hw2)
                      · rcases h2 with hv1 | hv2
                        · exact hvw (hv1.trans hw1.symm)
                        · exact h1 (Or.inr ⟨hv2, hw1⟩)
                      · rcases h2 with hv1 | hv2
                        · exact h1 (Or.inl ⟨hv1, hw2⟩)
                        · exact hvw (hv2.trans hw2.symm)
                    rw [if_pos h2] at hj; rw [if_neg h3, if_pos h2]
                    exact hj
                  · by_cases h3 : w = qj.1.1 ∨ w = qj.1.2
                    · rw [if_neg h2, if_pos h3] at hj; rw [if_pos h3]
                      exact hj
                    · rw [if_neg h2, if_neg h3] at hj; rw [if_neg h3, if_neg h2]
                      exact ⟨hj.2.2.1, hj.2.2.2, hj.1, hj.2.1⟩
              obtain ⟨hxy, hco⟩ := cfg.decode_block_one_special B hw_sp hv_ord
                (hsym_g x y hg) (hsym_g x' y' hg')
                (fun j => by rw [add_comm (cfg.F w j y), add_comm (cfg.F w j y')]; exact hF j)
                hsym_d (by rw [hsym_c, hsym_c']; exact ih_c)
              exact ⟨fun c => ⟨(hxy c).2, (hxy c).1⟩, by rwa [hsym_c, hsym_c'] at hco⟩
            · -- Both ordinary
              have hv_ord : v ≠ q.1.1 ∧ v ≠ q.1.2 := by tauto
              have hw_ord : w ≠ q.1.1 ∧ w ≠ q.1.2 := by tauto
              have hc_ind : ∀ m : ℕ, m ≤ cfg.kBlk →
                  (∀ c : Fin cfg.kBlk, c.val < m → x (cfg.posOf B c) = x' (cfg.posOf B c) ∧
                    y (cfg.posOf B c) = y' (cfg.posOf B c)) ∧
                  mrCarry cfg.r x y (b * cfg.kBlk + m) = mrCarry cfg.r x' y' (b * cfg.kBlk + m) := by
                intro m hm
                induction m with
                | zero => exact ⟨fun c hc => by omega, by simpa using ih_c⟩
                | succ m ihm =>
                  obtain ⟨ih1, ih2⟩ := ihm (by omega)
                  let c₀ : Fin cfg.kBlk := ⟨m, by omega⟩
                  obtain ⟨hx, hy, hco⟩ := cfg.decode_pos_both_ordinary hvw
                    (by rwa [cfg.blkOf_posOf]) (by rwa [cfg.blkOf_posOf])
                    (hg (cfg.posOf B c₀)) (hg' (cfg.posOf B c₀))
                    (hF (cfg.succPos (cfg.posOf B c₀)))
                    (congr_fun hdig (cfg.posOf B c₀))
                    (by simpa [posOf, B, c₀] using ih2)
                  refine ⟨fun c hc => ?_, by simpa [posOf, B, c₀, add_assoc] using hco⟩
                  by_cases hlt : c.val < m
                  · exact ih1 c hlt
                  · have heq : c = c₀ := Fin.ext (by dsimp only [c₀]; omega)
                    rw [heq]; exact ⟨hx, hy⟩
              obtain ⟨h1, h2⟩ := hc_ind cfg.kBlk le_rfl
              exact ⟨fun c => h1 c c.isLt, by simpa [add_mul, one_mul] using h2⟩
      refine ⟨fun B' hB' c => ?_, hB_res.2⟩
      by_cases hlt : B'.val < b
      · exact ih_xy B' hlt c
      · have heq : B' = B := Fin.ext (by dsimp only [B]; omega)
        rw [heq]; exact hB_res.1 c
  obtain ⟨hall, _⟩ := hblk_ind cfg.nBlks le_rfl
  constructor <;> funext j
  · have := hall (cfg.blkOf j) (cfg.blkOf j).isLt (cfg.offOf j)
    rw [cfg.posOf_blkOf_offOf] at this; exact this.1
  · have := hall (cfg.blkOf j) (cfg.blkOf j).isLt (cfg.offOf j)
    rw [cfg.posOf_blkOf_offOf] at this; exact this.2

/- Counting bad pairs, unique sums, `R^2 / Q`, and difference-set bounds -/

lemma H_mul_Q_sub_R_sq_le : cfg.H * (cfg.Q - cfg.R ^ 2) ≤ cfg.D₀ * cfg.Q := by
  have hprod_aux : ∀ (s : Finset (Fin cfg.D₀)),
      cfg.H * (∏ j ∈ s, cfg.p j - ∏ j ∈ s, cfg.r j) ≤ s.card * ∏ j ∈ s, cfg.p j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      set P := ∏ j ∈ s, cfg.p j
      set P' := ∏ j ∈ s, cfg.r j
      have hP'le : P' ≤ P := Finset.prod_le_prod' fun j _ => by unfold r; omega
      have hpa : 1 ≤ cfg.p a := (cfg.hp_prime a).one_le
      have hHpa : cfg.H ≤ cfg.p a := cfg.hp_ge a
      have hra : cfg.r a = cfg.p a - 1 := rfl
      have hdiff : cfg.p a * P - cfg.r a * P' = cfg.p a * (P - P') + P' := by
        have h1 : cfg.r a * P' + P' = cfg.p a * P' := by
          rw [hra]; zify [hpa]; ring
        have h2 : cfg.p a * P' ≤ cfg.p a * P := Nat.mul_le_mul_left _ hP'le
        have h3 : cfg.p a * (P - P') = cfg.p a * P - cfg.p a * P' := Nat.mul_sub_left_distrib ..
        omega
      rw [hdiff, mul_add]
      have h1 : cfg.H * (cfg.p a * (P - P')) ≤ cfg.p a * (s.card * P) := by
        calc cfg.H * (cfg.p a * (P - P'))
            = cfg.p a * (cfg.H * (P - P')) := by ring
          _ ≤ cfg.p a * (s.card * P) := Nat.mul_le_mul_left _ ih
      have h2 : cfg.H * P' ≤ cfg.p a * P := Nat.mul_le_mul hHpa hP'le
      have h3 : cfg.p a * (s.card * P) + cfg.p a * P = (s.card + 1) * (cfg.p a * P) := by ring
      omega
  have h0 := hprod_aux Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h0
  have hmul : cfg.H * (cfg.Q - cfg.R ^ 2) =
      cfg.R * (cfg.H * (∏ j : Fin cfg.D₀, cfg.p j - ∏ j : Fin cfg.D₀, cfg.r j)) := by
    unfold Q R
    rw [sq, ← Nat.mul_sub_left_distrib]
    ring
  rw [hmul]
  calc cfg.R * (cfg.H * (∏ j : Fin cfg.D₀, cfg.p j - ∏ j : Fin cfg.D₀, cfg.r j))
      ≤ cfg.R * (cfg.D₀ * ∏ j : Fin cfg.D₀, cfg.p j) := Nat.mul_le_mul_left _ h0
    _ = cfg.D₀ * cfg.Q := by unfold Q; ring

/-- Local bad-pair predicate at position `j`, depending only on `(x j, y j)`. -/
noncomputable def BadLocal (v w : Fin cfg.t) (j : Fin cfg.D₀) (a b : Fin (cfg.r j)) : Prop :=
  let q := cfg.pairOf (cfg.blkOf j)
  if (v = q.1.1 ∧ w = q.1.2) ∨ (v = q.1.2 ∧ w = q.1.1) then
    (a.val + b.val) % cfg.r j = cfg.r j - 1
  else if v = q.1.1 ∨ v = q.1.2 then
    if hw : w ≠ q.1.1 ∧ w ≠ q.1.2 then
      (cfg.offOf j).val = 2 * (cfg.ordIdx q w hw).val ∧ b.val = cfg.r j - 1
    else False
  else if w = q.1.1 ∨ w = q.1.2 then
    if hv : v ≠ q.1.1 ∧ v ≠ q.1.2 then
      (cfg.offOf j).val = 2 * (cfg.ordIdx q v hv).val ∧ a.val = cfg.r j - 1
    else False
  else
    a.val < cfg.marginL ∨ cfg.r j ≤ a.val + cfg.marginL ∨
    b.val < cfg.marginL ∨ cfg.r j ≤ b.val + cfg.marginL

lemma not_goodAt_iff_badLocal (v w : Fin cfg.t) (j : Fin cfg.D₀) (x y : cfg.Digit) :
    ¬ cfg.GoodAt v w j x y ↔ cfg.BadLocal v w j (x j) (y j) := by
  dsimp only [GoodAt, BadLocal]
  split_ifs
  · simp
  · simp
  · simp
  · simp
  · simp
  · push Not; omega

lemma card_badLocal_le (v w : Fin cfg.t) (j : Fin cfg.D₀) :
    letI := Classical.decPred (fun ab : Fin (cfg.r j) × Fin (cfg.r j) => cfg.BadLocal v w j ab.1 ab.2)
    (Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) => cfg.BadLocal v w j ab.1 ab.2).card ≤
      4 * cfg.marginL * cfg.r j := by
  classical
  have hLpos : 1 ≤ cfg.marginL := by unfold marginL; nlinarith
  have hrpos : 0 < cfg.r j := cfg.r_pos j
  set S := Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) => cfg.BadLocal v w j ab.1 ab.2
  have hcard_one_per_a : ∀ (f : Fin (cfg.r j) → Fin (cfg.r j)),
      (Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) => ab.2 = f ab.1).card ≤ cfg.r j := by
    intro f
    have hsub : (Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) => ab.2 = f ab.1) ⊆
        Finset.univ.image (fun a : Fin (cfg.r j) => (a, f a)) := by
      intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Prod.ext rfl h.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  dsimp only [S, BadLocal]
  split_ifs with h1 h2 h3 h4 h5
  · -- both special: b uniquely determined by a
    let f : Fin (cfg.r j) → Fin (cfg.r j) := fun a =>
      ⟨(cfg.r j - 1 + cfg.r j - a.val) % cfg.r j, Nat.mod_lt _ hrpos⟩
    have hsub : (Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) =>
        (ab.1.val + ab.2.val) % cfg.r j = cfg.r j - 1) ⊆
        Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) => ab.2 = f ab.1 := by
      intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      ext
      dsimp only [f]
      have ha := a.isLt; have hb := b.isLt
      by_cases hab : a.val + b.val < cfg.r j
      · rw [Nat.mod_eq_of_lt hab] at h
        have : cfg.r j - 1 + cfg.r j - a.val = b.val + cfg.r j := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      · have hlt : a.val + b.val - cfg.r j < cfg.r j := by omega
        have hmod : (a.val + b.val) % cfg.r j = a.val + b.val - cfg.r j := by
          have hadd : a.val + b.val = (a.val + b.val - cfg.r j) + cfg.r j := by omega
          conv_lhs => rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hmod] at h
        have : cfg.r j - 1 + cfg.r j - a.val = b.val := by omega
        rw [this, Nat.mod_eq_of_lt hb]
    exact (Finset.card_le_card hsub).trans ((hcard_one_per_a f).trans (by nlinarith))
  · -- v special, w ordinary (hw)
    let c₀ : Fin (cfg.r j) := ⟨cfg.r j - 1, by omega⟩
    have hsub : (Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) =>
        (cfg.offOf j).val = 2 * (cfg.ordIdx (cfg.pairOf (cfg.blkOf j)) w h3).val ∧
          ab.2.val = cfg.r j - 1) ⊆
        Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) => ab.2 = c₀ := by
      intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact Fin.ext h.2
    exact (Finset.card_le_card hsub).trans ((hcard_one_per_a (fun _ => c₀)).trans (by nlinarith))
  · simp
  · -- w special, v ordinary (hv)
    let c₀ : Fin (cfg.r j) := ⟨cfg.r j - 1, by omega⟩
    have hsub : (Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) =>
        (cfg.offOf j).val = 2 * (cfg.ordIdx (cfg.pairOf (cfg.blkOf j)) v h5).val ∧
          ab.1.val = cfg.r j - 1) ⊆
        Finset.univ.image (fun b : Fin (cfg.r j) => (c₀, b)) := by
      intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, Prod.ext (Fin.ext h.2).symm rfl⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp; nlinarith))
  · simp
  · -- both ordinary: union of 4 strips of width marginL
    let A1 : Finset (Fin (cfg.r j)) := Finset.univ.filter fun a => a.val < cfg.marginL
    let A2 : Finset (Fin (cfg.r j)) := Finset.univ.filter fun a => cfg.r j ≤ a.val + cfg.marginL
    have hA1 : A1.card ≤ cfg.marginL := by
      have hinj : Function.Injective (fun a : Fin (cfg.r j) => a.val) := Fin.val_injective
      have hsub : A1.image Fin.val ⊆ Finset.range cfg.marginL := by
        intro n hn; rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      rw [← Finset.card_image_of_injective A1 hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hA2 : A2.card ≤ cfg.marginL := by
      have hsub : A2.image (fun a : Fin (cfg.r j) => cfg.r j - 1 - a.val) ⊆
          Finset.range cfg.marginL := by
        intro n hn; rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
        have h := (Finset.mem_filter.mp ha).2
        have hlt := a.isLt
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun a : Fin (cfg.r j) => cfg.r j - 1 - a.val) A2 := by
        intro a _ b _ h
        dsimp only at h
        exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    let U := (A1 ×ˢ (Finset.univ : Finset (Fin (cfg.r j)))) ∪
        (A2 ×ˢ (Finset.univ : Finset (Fin (cfg.r j)))) ∪
        ((Finset.univ : Finset (Fin (cfg.r j))) ×ˢ A1) ∪
        ((Finset.univ : Finset (Fin (cfg.r j))) ×ˢ A2)
    have hsub : (Finset.univ.filter fun ab : Fin (cfg.r j) × Fin (cfg.r j) =>
        ab.1.val < cfg.marginL ∨ cfg.r j ≤ ab.1.val + cfg.marginL ∨
        ab.2.val < cfg.marginL ∨ cfg.r j ≤ ab.2.val + cfg.marginL) ⊆ U := by
      intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp only [U, A1, A2, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have hU : U.card ≤ 4 * cfg.marginL * cfg.r j := by
      let Uf : Finset (Fin (cfg.r j)) := Finset.univ
      have hUf : Uf.card = cfg.r j := by simp [Uf]
      have h1 := Finset.card_union_le ((A1 ×ˢ Uf) ∪ (A2 ×ˢ Uf) ∪ (Uf ×ˢ A1)) (Uf ×ˢ A2)
      have h2 := Finset.card_union_le ((A1 ×ˢ Uf) ∪ (A2 ×ˢ Uf)) (Uf ×ˢ A1)
      have h3 := Finset.card_union_le (A1 ×ˢ Uf) (A2 ×ˢ Uf)
      simp only [Finset.card_product, hUf] at h1 h2 h3
      change ((A1 ×ˢ Uf) ∪ (A2 ×ˢ Uf) ∪ (Uf ×ˢ A1) ∪ (Uf ×ˢ A2)).card ≤ _
      nlinarith
    exact (Finset.card_le_card hsub).trans hU

/-- Unique-sum pairs in `Digit × Digit` for labels `v` and `w`. -/
noncomputable def uniqPairs (v w : Fin cfg.t) : Finset (cfg.Digit × cfg.Digit) := by
  classical
  exact Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
    ∀ x' y' : cfg.Digit, cfg.pt v xy.1 + cfg.pt w xy.2 = cfg.pt v x' + cfg.pt w y' →
      xy.1 = x' ∧ xy.2 = y'

/-- Lower bound on unique-sum pairs for `v ≠ w`. -/
lemma uniqPairs_card_lower {v w : Fin cfg.t} (hvw : v ≠ w) :
    (cfg.H - 1) * (cfg.R ^ 2 - (cfg.uniqPairs v w).card) ≤
      8 * cfg.D₀ * cfg.marginL * cfg.R ^ 2 := by
  classical
  set Bad : Finset (cfg.Digit × cfg.Digit) :=
    Finset.univ.filter fun xy => ¬ cfg.GoodPair v w xy.1 xy.2
  have hBad_j : ∀ j : Fin cfg.D₀,
      (cfg.H - 1) * (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
        ¬ cfg.GoodAt v w j xy.1 xy.2).card ≤ 4 * cfg.marginL * cfg.R ^ 2 := by
    intro j
    let Rest := ∀ i : { i : Fin cfg.D₀ // i ≠ j }, Fin (cfg.r i)
    let eDig : cfg.Digit ≃ Fin (cfg.r j) × Rest :=
      { toFun := fun x => (x j, fun i => x i.1)
        invFun := fun p i => if h : i = j then h ▸ p.1 else p.2 ⟨i, h⟩
        left_inv := fun x => by
          funext i
          by_cases h : i = j
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨a, f⟩ => by
          ext
          · simp
          · rename_i i; simp [i.2] }
    have hcard_rest : cfg.r j * Fintype.card Rest = cfg.R := by
      have h1 : Fintype.card cfg.Digit = Fintype.card (Fin (cfg.r j) × Rest) :=
        Fintype.card_congr eDig
      rw [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin] at h1
      simpa [R] using h1.symm
    let ePair : (cfg.Digit × cfg.Digit) ≃ (Fin (cfg.r j) × Fin (cfg.r j)) × (Rest × Rest) :=
      (Equiv.prodCongr eDig eDig).trans (Equiv.prodProdProdComm _ _ _ _)
    let BadLoc : Finset (Fin (cfg.r j) × Fin (cfg.r j)) :=
      Finset.univ.filter fun ab => cfg.BadLocal v w j ab.1 ab.2
    have hcard_eq : (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
        ¬ cfg.GoodAt v w j xy.1 xy.2).card = BadLoc.card * (Fintype.card Rest) ^ 2 := by
      have hbij : (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
          ¬ cfg.GoodAt v w j xy.1 xy.2).card = (BadLoc ×ˢ (Finset.univ : Finset (Rest × Rest))).card := by
        refine Finset.card_bij (fun xy _ => ePair xy) ?_ ?_ ?_
        · intro xy hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
          rw [cfg.not_goodAt_iff_badLocal] at hxy
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, Finset.mem_univ _⟩
        · intro a _ b _ h; exact ePair.injective h
        · intro z hz
          refine ⟨ePair.symm z, ?_, ePair.apply_symm_apply z⟩
          have hz1 : z.1 ∈ BadLoc := (Finset.mem_product.mp hz).1
          have hbl : cfg.BadLocal v w j z.1.1 z.1.2 := (Finset.mem_filter.mp hz1).2
          have heq1 : (ePair.symm z).1 j = z.1.1 := by
            have := congrArg (fun t => t.1.1) (ePair.apply_symm_apply z)
            simp [ePair, eDig] at this ⊢
          have heq2 : (ePair.symm z).2 j = z.1.2 := by
            have := congrArg (fun t => t.1.2) (ePair.apply_symm_apply z)
            simp [ePair, eDig] at this ⊢
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cfg.not_goodAt_iff_badLocal _ _ _ _ _).mpr (by rwa [heq1, heq2])⟩
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, sq]
    have hloc := cfg.card_badLocal_le v w j
    have hrpos := cfg.r_pos j
    have hmul : cfg.r j ^ 2 * (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
        ¬ cfg.GoodAt v w j xy.1 xy.2).card ≤ 4 * cfg.marginL * cfg.r j * cfg.R ^ 2 := by
      rw [hcard_eq]
      calc cfg.r j ^ 2 * (BadLoc.card * Fintype.card Rest ^ 2)
          = BadLoc.card * (cfg.r j * Fintype.card Rest) ^ 2 := by ring
        _ = BadLoc.card * cfg.R ^ 2 := by rw [hcard_rest]
        _ ≤ (4 * cfg.marginL * cfg.r j) * cfg.R ^ 2 := Nat.mul_le_mul_right _ hloc
    have hr1 : cfg.r j * (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
        ¬ cfg.GoodAt v w j xy.1 xy.2).card ≤ 4 * cfg.marginL * cfg.R ^ 2 := by
      refine Nat.le_of_mul_le_mul_left ?_ hrpos
      calc cfg.r j * (cfg.r j * (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
              ¬ cfg.GoodAt v w j xy.1 xy.2).card)
          = cfg.r j ^ 2 * (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
              ¬ cfg.GoodAt v w j xy.1 xy.2).card := by ring
        _ ≤ 4 * cfg.marginL * cfg.r j * cfg.R ^ 2 := hmul
        _ = cfg.r j * (4 * cfg.marginL * cfg.R ^ 2) := by ring
    exact le_trans (Nat.mul_le_mul_right _ (cfg.r_ge j)) hr1
  have hBad_tot : (cfg.H - 1) * Bad.card ≤ 4 * cfg.D₀ * cfg.marginL * cfg.R ^ 2 := by
    have hsub : Bad ⊆ Finset.univ.biUnion (fun j : Fin cfg.D₀ =>
        Finset.univ.filter fun xy : cfg.Digit × cfg.Digit => ¬ cfg.GoodAt v w j xy.1 xy.2) := by
      intro xy hxy
      have hng : ¬ cfg.GoodPair v w xy.1 xy.2 := (Finset.mem_filter.mp hxy).2
      unfold GoodPair at hng
      push Not at hng
      rcases hng with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    calc (cfg.H - 1) * Bad.card
        ≤ (cfg.H - 1) * (Finset.univ.biUnion (fun j : Fin cfg.D₀ =>
            Finset.univ.filter fun xy : cfg.Digit × cfg.Digit => ¬ cfg.GoodAt v w j xy.1 xy.2)).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ (cfg.H - 1) * ∑ j : Fin cfg.D₀, (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
            ¬ cfg.GoodAt v w j xy.1 xy.2).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ j : Fin cfg.D₀, (cfg.H - 1) * (Finset.univ.filter fun xy : cfg.Digit × cfg.Digit =>
            ¬ cfg.GoodAt v w j xy.1 xy.2).card := Finset.mul_sum ..
      _ ≤ ∑ _j : Fin cfg.D₀, (4 * cfg.marginL * cfg.R ^ 2) := Finset.sum_le_sum fun j _ => hBad_j j
      _ = 4 * cfg.D₀ * cfg.marginL * cfg.R ^ 2 := by simp; ring
  -- Discard good pairs colliding with bad pairs
  let Good : Finset (cfg.Digit × cfg.Digit) := Finset.univ.filter fun xy => cfg.GoodPair v w xy.1 xy.2
  let Hit : Finset (cfg.Digit × cfg.Digit) := Good.filter fun xy =>
    ∃ xy' ∈ Bad, cfg.pt v xy.1 + cfg.pt w xy.2 = cfg.pt v xy'.1 + cfg.pt w xy'.2
  have hGood_sub : Good \ Hit ⊆ cfg.uniqPairs v w := by
    intro xy hxy
    rcases Finset.mem_sdiff.mp hxy with ⟨hG, hNH⟩
    have hgp : cfg.GoodPair v w xy.1 xy.2 := (Finset.mem_filter.mp hG).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x' y' hsum => ?_⟩
    by_cases hgp' : cfg.GoodPair v w x' y'
    · exact cfg.sum_injective_on_good hvw hgp hgp' hsum
    · exfalso
      apply hNH
      exact Finset.mem_filter.mpr ⟨hG, ⟨(x', y'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp'⟩, hsum⟩⟩
  have hHit_le : Hit.card ≤ Bad.card := by
    let f : cfg.Digit × cfg.Digit → ZMod cfg.Q := fun xy => cfg.pt v xy.1 + cfg.pt w xy.2
    have hinj : Set.InjOn f Hit := by
      intro a ha b hb hab
      have hga : cfg.GoodPair v w a.1 a.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hgb : cfg.GoodPair v w b.1 b.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      obtain ⟨h1, h2⟩ := cfg.sum_injective_on_good hvw hga hgb hab
      exact Prod.ext h1 h2
    have himg : Hit.image f ⊆ Bad.image f := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨xy, hxy, rfl⟩
      rcases (Finset.mem_filter.mp hxy).2 with ⟨xy', hxy', hsum⟩
      exact Finset.mem_image.mpr ⟨xy', hxy', hsum.symm⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  have htot : Good.card + Bad.card = cfg.R ^ 2 := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]; intro xy h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Good ∪ Bad = Finset.univ := by
      ext xy; simp [Good, Bad, em]
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_pi] at h1
    simpa [R, sq] using h1.symm
  have hsdiff : Good.card ≤ (Good \ Hit).card + Hit.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Good : Hit ⊆ Good)
    change (Good \ Hit).card + Hit.card = Good.card at h1
    omega
  have hU_le : cfg.R ^ 2 - (cfg.uniqPairs v w).card ≤ 2 * Bad.card := by
    have hcard_le : (Good \ Hit).card ≤ (cfg.uniqPairs v w).card := Finset.card_le_card hGood_sub
    omega
  calc (cfg.H - 1) * (cfg.R ^ 2 - (cfg.uniqPairs v w).card)
      ≤ (cfg.H - 1) * (2 * Bad.card) := Nat.mul_le_mul_left _ hU_le
    _ = 2 * ((cfg.H - 1) * Bad.card) := by ring
    _ ≤ 2 * (4 * cfg.D₀ * cfg.marginL * cfg.R ^ 2) := Nat.mul_le_mul_left _ hBad_tot
    _ = 8 * cfg.D₀ * cfg.marginL * cfg.R ^ 2 := by ring

/-- Difference-set bound on the diagonal: `H * |A_v - A_v| ≤ Q`. -/
lemma diff_diag_card_bound (v : Fin cfg.t) :
    cfg.H * (cfg.setA v - cfg.setA v).card ≤ cfg.Q := by
  classical
  -- Pick two distinct labels != v
  have hcard_er : 2 ≤ (Finset.univ.erase v : Finset (Fin cfg.t)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have := cfg.ht; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_er
  obtain ⟨u₁, u₂, hu12, hSeq⟩ := Finset.card_eq_two.mp hScard
  have hu1_ne : u₁ ≠ v := (Finset.mem_erase.mp (hSsub (by rw [hSeq]; simp))).1
  have hu2_ne : u₂ ≠ v := (Finset.mem_erase.mp (hSsub (by rw [hSeq]; simp))).1
  let q : PIdx cfg.t :=
    if h : u₁ < u₂ then ⟨(u₁, u₂), h⟩ else ⟨(u₂, u₁), lt_of_le_of_ne (le_of_not_gt h) hu12.symm⟩
  have hv_ord : v ≠ q.1.1 ∧ v ≠ q.1.2 := by
    dsimp only [q]
    split_ifs
    · exact ⟨Ne.symm hu1_ne, Ne.symm hu2_ne⟩
    · exact ⟨Ne.symm hu2_ne, Ne.symm hu1_ne⟩
  let B : Fin cfg.nBlks := ⟨(Fintype.equivFin (PIdx cfg.t) q).val * cfg.u, by
    have h1 := (Fintype.equivFin (PIdx cfg.t) q).isLt
    have h2 := cfg.hu
    have hmul : ((Fintype.equivFin (PIdx cfg.t) q).val + 1) * cfg.u ≤ cfg.nPairs * cfg.u :=
      Nat.mul_le_mul_right _ h1
    rw [add_mul, one_mul] at hmul
    unfold nBlks; omega⟩
  have hpairB : cfg.pairOf B = q := by
    unfold pairOf
    have hdiv : B.val / cfg.u = (Fintype.equivFin (PIdx cfg.t) q).val := by
      dsimp only [B]; exact Nat.mul_div_cancel _ cfg.hu
    simp [hdiv]
  let c₀ : Fin cfg.kBlk := ⟨2 * (cfg.ordIdx q v hv_ord).val, by
    have := (cfg.ordIdx q v hv_ord).isLt; unfold kBlk; omega⟩
  let j₀ : Fin cfg.D₀ := cfg.posOf B c₀
  have hF0 : ∀ x : cfg.Digit, cfg.F v j₀ x = 0 := by
    intro x
    dsimp only [F]
    rw [cfg.blkOf_posOf, hpairB]
    simp only [hv_ord.1, hv_ord.2, ite_false]
    have hc0 : cfg.ordCoeff v j₀ = 0 := by
      dsimp only [ordCoeff]
      rw [cfg.blkOf_posOf, cfg.offOf_posOf, hpairB]
      simp [hv_ord, c₀]
    simp [hc0]
  have hdiff0 : ∀ z ∈ cfg.setA v - cfg.setA v, (cfg.crtQ z).2 j₀ = 0 := by
    intro z hz
    rcases Finset.mem_sub.mp hz with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
    simp only [map_sub, pt, RingEquiv.apply_symm_apply, Prod.snd_sub, Pi.sub_apply, hF0, sub_self]
  have : NeZero cfg.R := ⟨Nat.ne_of_gt cfg.R_pos⟩
  have : ∀ j : Fin cfg.D₀, NeZero (cfg.p j) := fun j => ⟨Nat.ne_of_gt (cfg.hp_prime j).pos⟩
  have : NeZero cfg.Q := ⟨Nat.ne_of_gt cfg.Q_pos⟩
  let Target := ZMod cfg.R × (∀ j : { j : Fin cfg.D₀ // j ≠ j₀ }, ZMod (cfg.p j))
  let proj : ZMod cfg.Q → Target := fun z => ((cfg.crtQ z).1, fun j => (cfg.crtQ z).2 j.1)
  have hinj : Set.InjOn proj (↑(cfg.setA v - cfg.setA v) : Set (ZMod cfg.Q)) := by
    intro z₁ hz₁ z₂ hz₂ h
    apply cfg.crtQ.injective
    have h1 : (cfg.crtQ z₁).1 = (cfg.crtQ z₂).1 := congrArg (fun p : Target => p.1) h
    refine Prod.ext h1 (funext fun j => ?_)
    by_cases hj : j = j₀
    · subst hj; rw [hdiff0 z₁ hz₁, hdiff0 z₂ hz₂]
    · exact congr_fun (congrArg Prod.snd h) ⟨j, hj⟩
  have hcard_le : (cfg.setA v - cfg.setA v).card ≤ Fintype.card Target := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  have hcard_tgt : cfg.p j₀ * Fintype.card Target = cfg.Q := by
    have h1 : Fintype.card Target = cfg.R * ∏ j : { j : Fin cfg.D₀ // j ≠ j₀ }, cfg.p j := by
      simp [Target, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [h1]
    have hprod : cfg.p j₀ * ∏ j : { j : Fin cfg.D₀ // j ≠ j₀ }, cfg.p j = ∏ j : Fin cfg.D₀, cfg.p j := by
      have h2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin cfg.D₀)) cfg.p (Finset.mem_univ j₀)
      rw [← h2]
      congr 1
      refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    unfold Q
    calc cfg.p j₀ * (cfg.R * ∏ j : { j : Fin cfg.D₀ // j ≠ j₀ }, cfg.p j)
        = cfg.R * (cfg.p j₀ * ∏ j : { j : Fin cfg.D₀ // j ≠ j₀ }, cfg.p j) := by ring
      _ = cfg.R * ∏ j : Fin cfg.D₀, cfg.p j := by rw [hprod]
  calc cfg.H * (cfg.setA v - cfg.setA v).card
      ≤ cfg.p j₀ * Fintype.card Target := Nat.mul_le_mul (cfg.hp_ge j₀) hcard_le
    _ = cfg.Q := hcard_tgt

lemma card_upper_tri (m : ℕ) :
    2 * Fintype.card { ab : Fin m × Fin m // ab.1 ≤ ab.2 } = m * (m + 1) := by
  let S₁ : Finset (Fin m × Fin m) := Finset.univ.filter fun ab => ab.1 ≤ ab.2
  let S₂ : Finset (Fin m × Fin m) := Finset.univ.filter fun ab => ab.2 ≤ ab.1
  let Sdiag : Finset (Fin m × Fin m) := Finset.univ.filter fun ab => ab.1 = ab.2
  have h1 : Fintype.card { ab : Fin m × Fin m // ab.1 ≤ ab.2 } = S₁.card := Fintype.card_subtype _
  have h2 : S₂.card = S₁.card := by
    refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab; simp [S₁, S₂] at hab ⊢; exact hab
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ab hab; exact ⟨(ab.2, ab.1), by simp [S₁, S₂] at hab ⊢; exact hab, rfl⟩
  have hu : S₁ ∪ S₂ = Finset.univ := by
    ext ⟨a, b⟩; simp [S₁, S₂, le_total]
  have hi : S₁ ∩ S₂ = Sdiag := by
    ext ⟨a, b⟩; simp [S₁, S₂, Sdiag, le_antisymm_iff]
  have hd : Sdiag.card = m := by
    have : Sdiag = Finset.univ.image (fun a : Fin m => (a, a)) := by
      ext ⟨a, b⟩; simp [Sdiag, eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp
  have hinc := Finset.card_union_add_card_inter S₁ S₂
  rw [hu, hi, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hd] at hinc
  nlinarith

set_option maxHeartbeats 800000 in
/-- Off-diagonal difference-set bound: `2^(u * kBlk) * |A_v - A_w| ≤ Q` for `v ≠ w`. -/
lemma diff_offdiag_card_bound {v w : Fin cfg.t} (hvw : v ≠ w) :
    2 ^ (cfg.u * cfg.kBlk) * (cfg.setA v - cfg.setA w).card ≤ cfg.Q := by
  classical
  -- Reduce to v < w
  suffices hlt : ∀ v' w' : Fin cfg.t, v' < w' →
      2 ^ (cfg.u * cfg.kBlk) * (cfg.setA v' - cfg.setA w').card ≤ cfg.Q by
    rcases lt_or_gt_of_ne hvw with h | h
    · exact hlt v w h
    · have hneg : (cfg.setA v - cfg.setA w).card = (cfg.setA w - cfg.setA v).card := by
        refine Finset.card_bij (fun z _ => -z) ?_ ?_ ?_
        · intro z hz
          rcases Finset.mem_sub.mp hz with ⟨a, ha, b, hb, rfl⟩
          exact Finset.mem_sub.mpr ⟨b, hb, a, ha, by ring⟩
        · intro a _ b _ h; exact neg_inj.mp h
        · intro z hz
          rcases Finset.mem_sub.mp hz with ⟨b, hb, a, ha, rfl⟩
          exact ⟨a - b, Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩, by ring⟩
      rw [hneg]
      exact hlt w v h
  intro v' w' hvw'
  let q : PIdx cfg.t := ⟨(v', w'), hvw'⟩
  let Priv : Finset (Fin cfg.D₀) := Finset.univ.filter fun j => cfg.pairOf (cfg.blkOf j) = q
  have hPriv_card : Priv.card = cfg.u * cfg.kBlk := by
    let idx := (Fintype.equivFin (PIdx cfg.t) q).val
    have hidx : idx < cfg.nPairs := (Fintype.equivFin (PIdx cfg.t) q).isLt
    let mkPos : Fin cfg.u × Fin cfg.kBlk → Fin cfg.D₀ := fun ac =>
      cfg.posOf ⟨idx * cfg.u + ac.1.val, by
        have hmul : (idx + 1) * cfg.u ≤ cfg.nPairs * cfg.u := Nat.mul_le_mul_right _ hidx
        rw [add_mul, one_mul] at hmul; unfold nBlks; omega⟩ ac.2
    have hbij : Priv.card = (Finset.univ : Finset (Fin cfg.u × Fin cfg.kBlk)).card := by
      symm
      refine Finset.card_bij (fun ac _ => mkPos ac) ?_ ?_ ?_
      · intro ⟨a, c⟩ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [mkPos]
        rw [cfg.blkOf_posOf]
        unfold pairOf
        have hdiv : (idx * cfg.u + a.val) / cfg.u = idx := by
          rw [mul_comm, Nat.mul_add_div cfg.hu, Nat.div_eq_of_lt a.isLt, add_zero]
        simp [hdiv, idx]
      · intro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ h
        have hB : (cfg.blkOf (mkPos (a₁, c₁))).val = (cfg.blkOf (mkPos (a₂, c₂))).val :=
          congrArg (fun j => (cfg.blkOf j).val) h
        have hC : cfg.offOf (mkPos (a₁, c₁)) = cfg.offOf (mkPos (a₂, c₂)) :=
          congrArg cfg.offOf h
        dsimp only [mkPos] at hB hC
        rw [cfg.blkOf_posOf, cfg.blkOf_posOf] at hB
        rw [cfg.offOf_posOf, cfg.offOf_posOf] at hC
        change idx * cfg.u + a₁.val = idx * cfg.u + a₂.val at hB
        exact Prod.ext (Fin.ext (Nat.add_left_cancel hB)) hC
      · intro j hj
        have hpq : cfg.pairOf (cfg.blkOf j) = q := (Finset.mem_filter.mp hj).2
        have hdiv : (cfg.blkOf j).val / cfg.u = idx := by
          unfold pairOf at hpq
          have h1 := congrArg (Fintype.equivFin (PIdx cfg.t)) hpq
          simp only [Equiv.apply_symm_apply] at h1
          exact congrArg Fin.val h1
        refine ⟨(⟨(cfg.blkOf j).val % cfg.u, Nat.mod_lt _ cfg.hu⟩, cfg.offOf j), Finset.mem_univ _, ?_⟩
        dsimp only [mkPos]
        conv_rhs => rw [← cfg.posOf_blkOf_offOf j]
        congr 1
        ext
        simp only
        have hdm := Nat.div_add_mod (cfg.blkOf j).val cfg.u
        rw [hdiv, mul_comm] at hdm
        exact hdm
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- Quotient space split into Priv and non-Priv coordinates (no dependent Type-if)
  let QPriv := ∀ j : { j : Fin cfg.D₀ // j ∈ Priv },
    { ab : Fin (cfg.r j.1) × Fin (cfg.r j.1) // ab.1 ≤ ab.2 }
  let QRest := ∀ j : { j : Fin cfg.D₀ // j ∉ Priv },
    Fin (cfg.r j.1) × Fin (cfg.r j.1)
  let revFin : ∀ j : Fin cfg.D₀, Fin (cfg.r j) → Fin (cfg.r j) := fun j y =>
    ⟨cfg.r j - 1 - y.val, by have := cfg.r_pos j; omega⟩
  let Φ : cfg.Digit × cfg.Digit → QPriv × QRest := fun ⟨x, y⟩ =>
    (fun j =>
      let a := x j.1
      let b := revFin j.1 (y j.1)
      if h : a ≤ b then ⟨(a, b), h⟩ else ⟨(b, a), le_of_not_ge h⟩,
     fun j => (x j.1, y j.1))
  have hfactor : ∀ p₁ p₂ : cfg.Digit × cfg.Digit, Φ p₁ = Φ p₂ →
      cfg.pt v' p₁.1 - cfg.pt w' p₁.2 = cfg.pt v' p₂.1 - cfg.pt w' p₂.2 := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hΦ
    apply cfg.crtQ.injective
    have hΦ1 : (Φ (x₁, y₁)).1 = (Φ (x₂, y₂)).1 := congrArg Prod.fst hΦ
    have hΦ2 : (Φ (x₁, y₁)).2 = (Φ (x₂, y₂)).2 := congrArg Prod.snd hΦ
    have hcoord_priv : ∀ j, j ∈ Priv →
        ((x₁ j = x₂ j ∧ y₁ j = y₂ j) ∨ (x₁ j = revFin j (y₂ j) ∧ revFin j (y₁ j) = x₂ j)) := by
      intro j hj
      have hj' := congr_fun hΦ1 ⟨j, hj⟩
      dsimp only [Φ] at hj'
      by_cases h1 : x₁ j ≤ revFin j (y₁ j) <;> by_cases h2 : x₂ j ≤ revFin j (y₂ j)
      · rw [dif_pos h1, dif_pos h2] at hj'
        have hpair : (x₁ j, revFin j (y₁ j)) = (x₂ j, revFin j (y₂ j)) := congrArg Subtype.val hj'
        have hx : x₁ j = x₂ j := (Prod.mk.inj hpair).1
        have hyr : revFin j (y₁ j) = revFin j (y₂ j) := (Prod.mk.inj hpair).2
        have hy : y₁ j = y₂ j := Fin.ext (by
          have := congrArg Fin.val hyr; dsimp only [revFin] at this
          have := (y₁ j).isLt; have := (y₂ j).isLt; omega)
        exact Or.inl ⟨hx, hy⟩
      · rw [dif_pos h1, dif_neg h2] at hj'
        have hpair : (x₁ j, revFin j (y₁ j)) = (revFin j (y₂ j), x₂ j) := congrArg Subtype.val hj'
        exact Or.inr ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
      · rw [dif_neg h1, dif_pos h2] at hj'
        have hpair : (revFin j (y₁ j), x₁ j) = (x₂ j, revFin j (y₂ j)) := congrArg Subtype.val hj'
        exact Or.inr ⟨(Prod.mk.inj hpair).2, (Prod.mk.inj hpair).1⟩
      · rw [dif_neg h1, dif_neg h2] at hj'
        have hpair : (revFin j (y₁ j), x₁ j) = (revFin j (y₂ j), x₂ j) := congrArg Subtype.val hj'
        have hyr : revFin j (y₁ j) = revFin j (y₂ j) := (Prod.mk.inj hpair).1
        have hx : x₁ j = x₂ j := (Prod.mk.inj hpair).2
        have hy : y₁ j = y₂ j := Fin.ext (by
          have := congrArg Fin.val hyr; dsimp only [revFin] at this
          have := (y₁ j).isLt; have := (y₂ j).isLt; omega)
        exact Or.inl ⟨hx, hy⟩
    have hcoord_nonpriv : ∀ j, j ∉ Priv → x₁ j = x₂ j ∧ y₁ j = y₂ j := by
      intro j hj
      have hj' : (x₁ j, y₁ j) = (x₂ j, y₂ j) := congr_fun hΦ2 ⟨j, hj⟩
      exact ⟨(Prod.mk.inj hj').1, (Prod.mk.inj hj').2⟩
    apply Prod.ext
    · -- ZMod R coordinate
      simp only [map_sub, pt, RingEquiv.apply_symm_apply, Prod.fst_sub]
      suffices hz : ((mixedVal cfg.r x₁ : ℤ) - (mixedVal cfg.r y₁ : ℤ)) =
          ((mixedVal cfg.r x₂ : ℤ) - (mixedVal cfg.r y₂ : ℤ)) by
        have hcast := congrArg (Int.cast : ℤ → ZMod cfg.R) hz
        simpa using hcast
      unfold mixedVal
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ((x₁ j).val : ℤ) - (y₁ j).val = ((x₂ j).val : ℤ) - (y₂ j).val := by
        by_cases hj : j ∈ Priv
        · rcases hcoord_priv j hj with ⟨hx, hy⟩ | ⟨h1, h2⟩
          · rw [hx, hy]
          · have h1v := congrArg Fin.val h1
            have h2v := congrArg Fin.val h2
            dsimp only [revFin] at h1v h2v
            have := (y₁ j).isLt; have := (y₂ j).isLt; omega
        · obtain ⟨hx, hy⟩ := hcoord_nonpriv j hj
          rw [hx, hy]
      nlinarith
    · -- Prime coordinates
      funext j
      simp only [map_sub, pt, RingEquiv.apply_symm_apply, Prod.snd_sub, Pi.sub_apply]
      by_cases hj : j ∈ Priv
      · have hpq : cfg.pairOf (cfg.blkOf j) = q := (Finset.mem_filter.mp hj).2
        have hne : w' ≠ v' := ne_of_gt hvw'
        dsimp only [F]
        rw [hpq]
        simp only [q, ite_true, hne, ite_false, sub_neg_eq_add]
        rcases hcoord_priv j hj with ⟨hx, hy⟩ | ⟨h1, h2⟩
        · rw [hx, hy]
        · have h1v := congrArg Fin.val h1
          have h2v := congrArg Fin.val h2
          dsimp only [revFin] at h1v h2v
          rw [h1v, h2v, add_comm]
      · have hpred_not : cfg.predPos j ∉ Priv := by
          intro hp
          apply hj
          have hblk : cfg.blkOf (cfg.predPos j) = cfg.blkOf j := by simp [predPos, cfg.blkOf_posOf]
          have h1 := (Finset.mem_filter.mp hp).2
          rw [hblk] at h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        obtain ⟨hx, hy⟩ := hcoord_nonpriv j hj
        obtain ⟨hxp, hyp⟩ := hcoord_nonpriv (cfg.predPos j) hpred_not
        have hFx : cfg.F v' j x₁ = cfg.F v' j x₂ := by
          dsimp only [F]; split_ifs <;> simp [hx, hxp]
        have hFy : cfg.F w' j y₁ = cfg.F w' j y₂ := by
          dsimp only [F]; split_ifs <;> simp [hy, hyp]
        rw [hFx, hFy]
  -- Bound |setA v' - setA w'| ≤ Fintype.card (QPriv × QRest) via direct injection
  have hsub_img : (cfg.setA v' - cfg.setA w').card ≤ Fintype.card (QPriv × QRest) := by
    have hex_rep : ∀ z : { z : ZMod cfg.Q // z ∈ cfg.setA v' - cfg.setA w' },
        ∃ p : cfg.Digit × cfg.Digit, cfg.pt v' p.1 - cfg.pt w' p.2 = z.1 := by
      intro ⟨z, hz⟩
      rcases Finset.mem_sub.mp hz with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
      exact ⟨(x, y), rfl⟩
    let injMap : { z : ZMod cfg.Q // z ∈ cfg.setA v' - cfg.setA w' } → QPriv × QRest :=
      fun z => Φ (Classical.choose (hex_rep z))
    have hinj : Function.Injective injMap := by
      intro z₁ z₂ h
      apply Subtype.ext
      rw [← Classical.choose_spec (hex_rep z₁), ← Classical.choose_spec (hex_rep z₂)]
      exact hfactor _ _ h
    have hle := Fintype.card_le_of_injective injMap hinj
    rwa [Fintype.card_coe] at hle
  -- Compute 2^(u * kBlk) * Fintype.card (QPriv × QRest) ≤ Q
  have hcard_priv : 2 ^ (cfg.u * cfg.kBlk) * Fintype.card QPriv = ∏ j ∈ Priv, (cfg.r j * cfg.p j) := by
    rw [← hPriv_card, show Fintype.card QPriv =
      ∏ j : { j : Fin cfg.D₀ // j ∈ Priv }, Fintype.card { ab : Fin (cfg.r j.1) × Fin (cfg.r j.1) // ab.1 ≤ ab.2 } from
      Fintype.card_pi]
    have h2 : 2 ^ Priv.card = ∏ _j : { j : Fin cfg.D₀ // j ∈ Priv }, 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [h2, ← Finset.prod_mul_distrib]
    trans ∏ j : { j : Fin cfg.D₀ // j ∈ Priv }, (cfg.r j.1 * cfg.p j.1)
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [card_upper_tri (cfg.r j.1)]
      have hrp : cfg.r j.1 + 1 = cfg.p j.1 := by unfold r; have := (cfg.hp_prime j.1).one_le; omega
      rw [hrp]
    · exact Finset.prod_coe_sort Priv (fun j => cfg.r j * cfg.p j)
  have hcard_rest : Fintype.card QRest ≤ ∏ j ∈ Privᶜ, (cfg.r j * cfg.p j) := by
    rw [show Fintype.card QRest =
      ∏ j : { j : Fin cfg.D₀ // j ∉ Priv }, (cfg.r j.1 * cfg.r j.1) by
      simp [QRest, Fintype.card_pi, Fintype.card_prod]]
    trans ∏ j : { j : Fin cfg.D₀ // j ∉ Priv }, (cfg.r j.1 * cfg.p j.1)
    · refine Finset.prod_le_prod' fun j _ => Nat.mul_le_mul_left _ (by unfold r; omega)
    · refine le_of_eq (Finset.prod_bij (fun (j : { j : Fin cfg.D₀ // j ∉ Priv }) _ => j.1) ?_ ?_ ?_ ?_)
      · intro j _; exact Finset.mem_compl.mpr j.2
      · intro a _ b _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, Finset.mem_compl.mp hj⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
  calc 2 ^ (cfg.u * cfg.kBlk) * (cfg.setA v' - cfg.setA w').card
      ≤ 2 ^ (cfg.u * cfg.kBlk) * Fintype.card (QPriv × QRest) := Nat.mul_le_mul_left _ hsub_img
    _ = (2 ^ (cfg.u * cfg.kBlk) * Fintype.card QPriv) * Fintype.card QRest := by
        rw [Fintype.card_prod]; ring
    _ ≤ (∏ j ∈ Priv, (cfg.r j * cfg.p j)) * (∏ j ∈ Privᶜ, (cfg.r j * cfg.p j)) := by
        rw [hcard_priv]; exact Nat.mul_le_mul_left _ hcard_rest
    _ = ∏ j : Fin cfg.D₀, (cfg.r j * cfg.p j) := Finset.prod_mul_prod_compl Priv _
    _ = cfg.Q := by rw [Finset.prod_mul_distrib]; rfl

end SparseCfg

end SparseSets

/- Section 4: First-Moment Translation and Good Matching Graph -/

section PackingGraph

/-- A finite simple directed-edge graph on `V` with marks in `ZMod Q` satisfying the
three hypotheses needed for cyclic lifting. -/
structure GoodGraph (Q : ℕ) where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  g : ℕ
  hg_pos : 0 < g
  mark : V → ZMod Q
  E : Finset (V × V)
  Sgood : Finset (ZMod Q)
  hE_ne : ∀ e ∈ E, e.1 ≠ e.2
  hE_in_Sgood : ∀ e ∈ E, mark e.1 + mark e.2 ∈ Sgood
  hmult : ∀ s ∈ Sgood, (E.filter fun e => mark e.1 + mark e.2 = s).card = g
  hmatch : ∀ e₁ ∈ E, ∀ e₂ ∈ E, mark e₁.1 + mark e₁.2 = mark e₂.1 + mark e₂.2 →
    (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) → e₁ = e₂
  hunique_common : ∀ e ∈ E, ∀ e₁ ∈ E, ∀ e₂ ∈ E,
    mark e₁.1 + mark e₁.2 = mark e₂.1 + mark e₂.2 →
    (e.1 = e₁.1 ∨ e.1 = e₁.2) →
    (e.2 = e₂.1 ∨ e.2 = e₂.2) →
    mark e₁.1 + mark e₁.2 = mark e.1 + mark e.2

instance instFintypeGoodGraphV {Q : ℕ} (G : GoodGraph Q) : Fintype G.V := G.fintypeV
instance instDecidableEqGoodGraphV {Q : ℕ} (G : GoodGraph Q) : DecidableEq G.V := G.decEqV

/-- Counting translations `b : Fin t → ZMod Q` where a linear form with a unit-coefficient
variable falls in a subset `S ⊆ ZMod Q`. -/
private lemma card_linear_form_mem {t Q : ℕ} [NeZero Q]
    (idx : Fin t) (c : Fin t → ZMod Q) (hc : c idx = 1) (S : Finset (ZMod Q))
    [DecidablePred fun b : Fin t → ZMod Q => (∑ k : Fin t, c k * b k) ∈ S] :
    (Finset.univ.filter fun b : Fin t → ZMod Q => (∑ k : Fin t, c k * b k) ∈ S).card =
      S.card * Q ^ (t - 1) := by
  let Rest := ∀ k : { k : Fin t // k ≠ idx }, ZMod Q
  let e : (Fin t → ZMod Q) ≃ ZMod Q × Rest :=
    { toFun := fun b => (b idx, fun k => b k.1)
      invFun := fun p k => if h : k = idx then p.1 else p.2 ⟨k, h⟩
      left_inv := fun b => by
        funext k
        by_cases h : k = idx
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, f⟩ => by
        refine Prod.ext (by simp) (funext fun k => by simp [k.2]) }
  let restSum : Rest → ZMod Q := fun f => ∑ k : { k : Fin t // k ≠ idx }, c k.1 * f k
  have hsum_split : ∀ b : Fin t → ZMod Q,
      ∑ k : Fin t, c k * b k = b idx + restSum (e b).2 := by
    intro b
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) (fun k => c k * b k) (Finset.mem_univ idx)
    rw [← h1, hc, one_mul]
    congr 1
    dsimp only [restSum, e]
    refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro k _; exact ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩
    · intro _ _; rfl
  have hbij : (Finset.univ.filter fun b : Fin t → ZMod Q => (∑ k : Fin t, c k * b k) ∈ S).card =
      (S ×ˢ (Finset.univ : Finset Rest)).card := by
    refine Finset.card_bij (fun b _ => (∑ k : Fin t, c k * b k, (e b).2)) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hb).2, Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h
      have hs : ∑ k : Fin t, c k * b₁ k = ∑ k : Fin t, c k * b₂ k := (Prod.mk.inj h).1
      have hr : (e b₁).2 = (e b₂).2 := (Prod.mk.inj h).2
      rw [hsum_split, hsum_split, hr] at hs
      have hidx_eq : b₁ idx = b₂ idx := add_right_cancel hs
      exact e.injective (Prod.ext hidx_eq hr)
    · intro ⟨s, f⟩ hsf
      have hs : s ∈ S := (Finset.mem_product.mp hsf).1
      let b : Fin t → ZMod Q := e.symm (s - restSum f, f)
      have heb : e b = (s - restSum f, f) := e.apply_symm_apply _
      have hb_sum : ∑ k : Fin t, c k * b k = s := by
        rw [hsum_split, heb]
        have hb0 : b idx = (e b).1 := rfl
        rw [hb0, heb]; ring
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb_sum]⟩, ?_⟩
      exact Prod.ext hb_sum (show (e b).2 = f from congrArg Prod.snd heb)
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ]
  congr 2
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun k : Fin t => k ≠ idx) = Finset.univ.erase idx := by
    ext k; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 800000 in
/-- Build a `GoodGraph cfg.Q` with `g = nPairs` and `|V| = t * R` whose exceptional residue
count `k = Q - |Sgood|` satisfies the explicit quantitative bound. -/
lemma build_good_graph (cfg : SparseCfg) :
    ∃ G : GoodGraph cfg.Q,
      G.g = cfg.nPairs ∧
      Fintype.card G.V = cfg.t * cfg.R ∧
      (cfg.Q - G.Sgood.card : ℝ) ≤
        (cfg.nPairs : ℝ) * (cfg.D₀ : ℝ) / (cfg.H : ℝ) * (cfg.Q : ℝ) +
        (cfg.nPairs : ℝ) * (8 * (cfg.D₀ : ℝ) * (cfg.marginL : ℝ) / ((cfg.H : ℝ) - 1)) * (cfg.Q : ℝ) +
        (cfg.nPairs : ℝ) * ((cfg.t : ℝ) ^ 2) *
          (max (1 / (cfg.H : ℝ)) (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk))) * (cfg.Q : ℝ) := by
  classical
  have : NeZero cfg.Q := ⟨Nat.ne_of_gt cfg.Q_pos⟩
  let V := Fin cfg.t × cfg.Digit
  let E₀ : Finset (V × V) := Finset.univ.filter fun e : V × V =>
    e.1.1 < e.2.1 ∧ (e.1.2, e.2.2) ∈ cfg.uniqPairs e.1.1 e.2.1
  let isBad (b : Fin cfg.t → ZMod cfg.Q) (e : V × V) : Prop :=
    ∃ (i' l' : Fin cfg.t),
      i' ≠ e.2.1 ∧ l' ≠ e.1.1 ∧ (i', l') ≠ (e.1.1, e.2.1) ∧
      (b e.1.1 - b e.2.1) - (b i' - b l') ∈
        (cfg.setA i' - cfg.setA l').image (· - (cfg.pt e.1.1 e.1.2 - cfg.pt e.2.1 e.2.2))
  -- Upper bound on max |A_i' - A_l'|
  let Dmax : ℕ := Finset.univ.sup fun p : Fin cfg.t × Fin cfg.t => (cfg.setA p.1 - cfg.setA p.2).card
  -- For a fixed edge e ∈ E₀, count how many b satisfy isBad b e
  have hbad_edge : ∀ e ∈ E₀,
      (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q => isBad b e).card ≤
        cfg.t ^ 2 * Dmax * cfg.Q ^ (cfg.t - 1) := by
    intro e he
    have hilt : e.1.1 < e.2.1 := (Finset.mem_filter.mp he).2.1
    have hine : e.1.1 ≠ e.2.1 := ne_of_lt hilt
    let Ipairs : Finset (Fin cfg.t × Fin cfg.t) := Finset.univ.filter fun p =>
      p.1 ≠ e.2.1 ∧ p.2 ≠ e.1.1 ∧ p ≠ (e.1.1, e.2.1)
    have hsub : (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q => isBad b e) ⊆
        Ipairs.biUnion fun p => Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q =>
          (b e.1.1 - b e.2.1) - (b p.1 - b p.2) ∈
            (cfg.setA p.1 - cfg.setA p.2).image (· - (cfg.pt e.1.1 e.1.2 - cfg.pt e.2.1 e.2.2)) := by
      intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨i', l', h1, h2, h3, h4⟩
      exact Finset.mem_biUnion.mpr ⟨(i', l'),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩⟩
    have hpair_bound : ∀ p ∈ Ipairs,
        (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q =>
          (b e.1.1 - b e.2.1) - (b p.1 - b p.2) ∈
            (cfg.setA p.1 - cfg.setA p.2).image (· - (cfg.pt e.1.1 e.1.2 - cfg.pt e.2.1 e.2.2))).card ≤
        Dmax * cfg.Q ^ (cfg.t - 1) := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1_ne, hp2_ne, hp_ne⟩
      let S := (cfg.setA p.1 - cfg.setA p.2).image (· - (cfg.pt e.1.1 e.1.2 - cfg.pt e.2.1 e.2.2))
      have hScard : S.card ≤ Dmax := by
        exact Finset.card_image_le.trans (Finset.le_sup (f := fun q : Fin cfg.t × Fin cfg.t =>
          (cfg.setA q.1 - cfg.setA q.2).card) (Finset.mem_univ p))
      let c : Fin cfg.t → ZMod cfg.Q := fun k =>
        (if k = e.1.1 then 1 else 0) - (if k = e.2.1 then 1 else 0) -
        (if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0)
      have hlin : ∀ b : Fin cfg.t → ZMod cfg.Q,
          (b e.1.1 - b e.2.1) - (b p.1 - b p.2) = ∑ k : Fin cfg.t, c k * b k := by
        intro b
        simp only [c, add_mul, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hidx : ∃ idx : Fin cfg.t, c idx = 1 := by
        by_cases hpi : p.1 = e.1.1
        · have hpl : p.2 ≠ e.2.1 := fun h => hp_ne (Prod.ext hpi h)
          refine ⟨p.2, ?_⟩
          dsimp only [c]
          simp [hp2_ne, hpl, hpi]
        · refine ⟨e.1.1, ?_⟩
          dsimp only [c]
          simp [hine, Ne.symm hpi, Ne.symm hp2_ne]
      rcases hidx with ⟨idx, hci⟩
      have heq_f : (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q =>
          (b e.1.1 - b e.2.1) - (b p.1 - b p.2) ∈ S) =
          Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q => (∑ k : Fin cfg.t, c k * b k) ∈ S := by
        ext b; simp [hlin b]
      rw [heq_f, card_linear_form_mem idx c hci S]
      exact Nat.mul_le_mul_right _ hScard
    calc (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q => isBad b e).card
        ≤ (Ipairs.biUnion fun p => Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q =>
            (b e.1.1 - b e.2.1) - (b p.1 - b p.2) ∈
              (cfg.setA p.1 - cfg.setA p.2).image (· - (cfg.pt e.1.1 e.1.2 - cfg.pt e.2.1 e.2.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Ipairs, (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q =>
            (b e.1.1 - b e.2.1) - (b p.1 - b p.2) ∈
              (cfg.setA p.1 - cfg.setA p.2).image (· - (cfg.pt e.1.1 e.1.2 - cfg.pt e.2.1 e.2.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Ipairs, (Dmax * cfg.Q ^ (cfg.t - 1)) := Finset.sum_le_sum hpair_bound
      _ = Ipairs.card * (Dmax * cfg.Q ^ (cfg.t - 1)) := by simp
      _ ≤ cfg.t ^ 2 * (Dmax * cfg.Q ^ (cfg.t - 1)) := by
          refine Nat.mul_le_mul_right _ ?_
          calc Ipairs.card ≤ (Finset.univ : Finset (Fin cfg.t × Fin cfg.t)).card := Finset.card_le_univ _
            _ = cfg.t ^ 2 := by simp [sq]
      _ = cfg.t ^ 2 * Dmax * cfg.Q ^ (cfg.t - 1) := by ring
  -- Double counting over b : Fin t → ZMod Q
  have hsum_le : ∑ b : Fin cfg.t → ZMod cfg.Q, (E₀.filter fun e => isBad b e).card ≤
      E₀.card * cfg.t ^ 2 * Dmax * cfg.Q ^ (cfg.t - 1) := by
    have hswap : ∑ b : Fin cfg.t → ZMod cfg.Q, (E₀.filter fun e => isBad b e).card =
        ∑ e ∈ E₀, (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q => isBad b e).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ e ∈ E₀, (Finset.univ.filter fun b : Fin cfg.t → ZMod cfg.Q => isBad b e).card
        ≤ ∑ _e ∈ E₀, (cfg.t ^ 2 * Dmax * cfg.Q ^ (cfg.t - 1)) := Finset.sum_le_sum hbad_edge
      _ = E₀.card * cfg.t ^ 2 * Dmax * cfg.Q ^ (cfg.t - 1) := by simp; ring
  -- Pigeonhole: pick b minimizing |bad edges|
  have hex_b : ∃ b : Fin cfg.t → ZMod cfg.Q,
      cfg.Q * (E₀.filter fun e => isBad b e).card ≤ E₀.card * cfg.t ^ 2 * Dmax := by
    by_contra hno
    push Not at hno
    have hsum_gt : ∑ _b : Fin cfg.t → ZMod cfg.Q, (E₀.card * cfg.t ^ 2 * Dmax) <
        ∑ b : Fin cfg.t → ZMod cfg.Q, (cfg.Q * (E₀.filter fun e => isBad b e).card) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hno b
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_pi] at hsum_gt
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_gt
    have hQpow : cfg.Q ^ cfg.t = cfg.Q * cfg.Q ^ (cfg.t - 1) := by
      have ht := cfg.ht
      conv_lhs => rw [show cfg.t = (cfg.t - 1) + 1 by omega, pow_succ']
    rw [hQpow, ← Finset.mul_sum] at hsum_gt
    have hmul := Nat.mul_le_mul_left cfg.Q hsum_le
    have hring : E₀.card * cfg.t ^ 2 * (cfg.Q * cfg.Q ^ (cfg.t - 1) * Dmax) =
        cfg.Q * (E₀.card * cfg.t ^ 2 * Dmax * cfg.Q ^ (cfg.t - 1)) := by ring
    omega
  obtain ⟨b, hb_bad⟩ := hex_b
  let mark : V → ZMod cfg.Q := fun v => cfg.pt v.1 v.2 + b v.1
  let E₁ : Finset (V × V) := E₀.filter fun e => ¬ isBad b e
  -- Multiplicity ≤ nPairs for every residue s
  have hmult_le : ∀ s : ZMod cfg.Q, (E₁.filter fun e => mark e.1 + mark e.2 = s).card ≤ cfg.nPairs := by
    intro s
    let f : V × V → PIdx cfg.t := fun e =>
      if h : e.1.1 < e.2.1 then ⟨(e.1.1, e.2.1), h⟩ else
        ⟨(⟨0, by have := cfg.ht; omega⟩, ⟨1, by have := cfg.ht; omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩
    have hinj : Set.InjOn f (E₁.filter fun e => mark e.1 + mark e.2 = s) := by
      intro e₁ he₁ e₂ he₂ hf
      have he₁' := Finset.mem_filter.mp he₁
      have he₂' := Finset.mem_filter.mp he₂
      have he₁0 := (Finset.mem_filter.mp he₁'.1).1
      have he₂0 := (Finset.mem_filter.mp he₂'.1).1
      rcases (Finset.mem_filter.mp he₁0).2 with ⟨hlt1, hu1⟩
      rcases (Finset.mem_filter.mp he₂0).2 with ⟨hlt2, hu2⟩
      dsimp only [f] at hf
      simp only [hlt1, hlt2, dite_true] at hf
      have hlab : (e₁.1.1, e₁.2.1) = (e₂.1.1, e₂.2.1) := congrArg Subtype.val hf
      have h1 : e₁.1.1 = e₂.1.1 := (Prod.mk.inj hlab).1
      have h2 : e₁.2.1 = e₂.2.1 := (Prod.mk.inj hlab).2
      have hsum : mark e₁.1 + mark e₁.2 = mark e₂.1 + mark e₂.2 := he₁'.2.trans he₂'.2.symm
      dsimp only [mark] at hsum
      rw [h1, h2] at hsum
      have hpt : cfg.pt e₂.1.1 e₁.1.2 + cfg.pt e₂.2.1 e₁.2.2 =
          cfg.pt e₂.1.1 e₂.1.2 + cfg.pt e₂.2.1 e₂.2.2 := by
        linear_combination hsum
      have hu1' : (e₁.1.2, e₁.2.2) ∈ cfg.uniqPairs e₂.1.1 e₂.2.1 := by rwa [← h1, ← h2]
      obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hu1').2 e₂.1.2 e₂.2.2 hpt
      exact Prod.ext (Prod.ext h1 hx) (Prod.ext h2 hy)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  let Sgood : Finset (ZMod cfg.Q) :=
    Finset.univ.filter fun s => (E₁.filter fun e => mark e.1 + mark e.2 = s).card = cfg.nPairs
  let E : Finset (V × V) := E₁.filter fun e => mark e.1 + mark e.2 ∈ Sgood
  -- Helper: key consequence of ¬ isBad b e
  have hkey : ∀ e ∈ E₁, ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁,
      mark e₁.1 + mark e₁.2 = mark e₂.1 + mark e₂.2 →
      (e.1 = e₁.1 ∨ e.1 = e₁.2) →
      (e.2 = e₂.1 ∨ e.2 = e₂.2) →
      mark e₁.1 + mark e₁.2 = mark e.1 + mark e.2 := by
    intro e he e₁ he₁ e₂ he₂ hsame hv1 hw2
    have he0 := (Finset.mem_filter.mp he).1
    have hnb := (Finset.mem_filter.mp he).2
    have he₁0 := (Finset.mem_filter.mp he₁).1
    have he₂0 := (Finset.mem_filter.mp he₂).1
    rcases (Finset.mem_filter.mp he0).2 with ⟨hilt, _⟩
    -- Extract the other endpoint z' of e₁ (adjacent to e.1) and v' of e₂ (adjacent to e.2)
    have hz'_ex : ∃ z' : V, z'.1 ≠ e.1.1 ∧ mark e₁.1 + mark e₁.2 = mark e.1 + mark z' ∧
        (z'.1 = e.2.1 → (e.1.2, z'.2) ∈ cfg.uniqPairs e.1.1 e.2.1) := by
      rcases hv1 with h | h
      · refine ⟨e₁.2, ?_, by rw [h], ?_⟩
        · have := (Finset.mem_filter.mp he₁0).2.1; rw [h]; exact ne_of_gt this
        · intro hz; have hu := (Finset.mem_filter.mp he₁0).2.2; rw [h, ← hz]; exact hu
      · refine ⟨e₁.1, ?_, by rw [h, add_comm], ?_⟩
        · have := (Finset.mem_filter.mp he₁0).2.1; rw [h]; exact ne_of_lt this
        · intro hz; have hlt1 := (Finset.mem_filter.mp he₁0).2.1
          have he1 : e.1.1 = e₁.2.1 := congrArg Prod.fst h
          rw [← he1, hz] at hlt1; exact absurd (lt_trans hilt hlt1) (lt_irrefl _)
    have hv'_ex : ∃ v' : V, v'.1 ≠ e.2.1 ∧ mark e₂.1 + mark e₂.2 = mark v' + mark e.2 := by
      rcases hw2 with h | h
      · refine ⟨e₂.2, ?_, by rw [h, add_comm]⟩
        have := (Finset.mem_filter.mp he₂0).2.1; rw [h]; exact ne_of_gt this
      · refine ⟨e₂.1, ?_, by rw [h]⟩
        have := (Finset.mem_filter.mp he₂0).2.1; rw [h]; exact ne_of_lt this
    rcases hz'_ex with ⟨z', hz'ne, hsum1, hz'u⟩
    rcases hv'_ex with ⟨v', hv'ne, hsum2⟩
    have hmeq : mark e.1 + mark z' = mark v' + mark e.2 := by rw [← hsum1, ← hsum2, hsame]
    by_cases hlab : (v'.1, z'.1) = (e.1.1, e.2.1)
    · have h1 : v'.1 = e.1.1 := (Prod.mk.inj hlab).1
      have h2 : z'.1 = e.2.1 := (Prod.mk.inj hlab).2
      have hu := hz'u h2
      have hpt : cfg.pt e.1.1 e.1.2 + cfg.pt e.2.1 z'.2 =
          cfg.pt e.1.1 v'.2 + cfg.pt e.2.1 e.2.2 := by
        dsimp only [mark] at hmeq
        rw [h1, h2] at hmeq
        linear_combination hmeq
      obtain ⟨_, hy⟩ := (Finset.mem_filter.mp hu).2 v'.2 e.2.2 hpt
      have hz'eq : z' = e.2 := Prod.ext h2 hy
      rw [hsum1, hz'eq]
    · exfalso
      apply hnb
      refine ⟨v'.1, z'.1, hv'ne, hz'ne, hlab, ?_⟩
      refine Finset.mem_image.mpr ⟨cfg.pt v'.1 v'.2 - cfg.pt z'.1 z'.2,
        Finset.mem_sub.mpr ⟨cfg.pt v'.1 v'.2, Finset.mem_image.mpr ⟨v'.2, Finset.mem_univ _, rfl⟩,
          cfg.pt z'.1 z'.2, Finset.mem_image.mpr ⟨z'.2, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
      dsimp only [mark] at hmeq
      linear_combination -hmeq
  -- Matching property
  have hmatch : ∀ e₁ ∈ E, ∀ e₂ ∈ E, mark e₁.1 + mark e₁.2 = mark e₂.1 + mark e₂.2 →
      (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hsum hsh
    have he₁1 := (Finset.mem_filter.mp he₁).1
    have he₂1 := (Finset.mem_filter.mp he₂).1
    have he₁0 := (Finset.mem_filter.mp he₁1).1
    have he₂0 := (Finset.mem_filter.mp he₂1).1
    have hnb1 := (Finset.mem_filter.mp he₁1).2
    have hlt1 := (Finset.mem_filter.mp he₁0).2.1
    have hlt2 := (Finset.mem_filter.mp he₂0).2.1
    rcases hsh with h | h | h | h
    · -- e₁.1 = e₂.1 => mark e₁.2 = mark e₂.2
      have hm2 : mark e₁.2 = mark e₂.2 := by rw [h] at hsum; exact add_left_cancel hsum
      by_cases hlab : e₁.2.1 = e₂.2.1
      · dsimp only [mark] at hm2; rw [hlab] at hm2
        have hx := cfg.pt_injective e₂.2.1 (add_right_cancel hm2)
        exact Prod.ext h (Prod.ext hlab hx)
      · exfalso; apply hnb1
        refine ⟨e₁.1.1, e₂.2.1, ne_of_lt hlt1, ?_, fun heq => hlab (congrArg Prod.snd heq).symm, ?_⟩
        · rw [h]; exact ne_of_gt hlt2
        · refine Finset.mem_image.mpr ⟨cfg.pt e₁.1.1 e₁.1.2 - cfg.pt e₂.2.1 e₂.2.2,
            Finset.mem_sub.mpr ⟨_, Finset.mem_image.mpr ⟨e₁.1.2, Finset.mem_univ _, rfl⟩,
              _, Finset.mem_image.mpr ⟨e₂.2.2, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
          dsimp only [mark] at hm2; linear_combination hm2
    · -- e₁.1 = e₂.2 => mark e₁.2 = mark e₂.1, and e₂.1.1 < e₂.2.1 = e₁.1.1 < e₁.2.1
      have hm : mark e₁.2 = mark e₂.1 := by rw [h, add_comm (mark e₂.1)] at hsum; exact add_left_cancel hsum
      exfalso; apply hnb1
      have h12 : e₁.1.1 = e₂.2.1 := congrArg Prod.fst h
      have hne_l : e₂.1.1 ≠ e₁.2.1 := ne_of_lt (lt_trans (by rwa [← h12] at hlt2) hlt1)
      refine ⟨e₁.1.1, e₂.1.1, ne_of_lt hlt1, ?_, fun heq => hne_l (Prod.mk.inj heq).2, ?_⟩
      · rw [h]; exact ne_of_lt hlt2
      · refine Finset.mem_image.mpr ⟨cfg.pt e₁.1.1 e₁.1.2 - cfg.pt e₂.1.1 e₂.1.2,
          Finset.mem_sub.mpr ⟨_, Finset.mem_image.mpr ⟨e₁.1.2, Finset.mem_univ _, rfl⟩,
            _, Finset.mem_image.mpr ⟨e₂.1.2, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
        dsimp only [mark] at hm; linear_combination hm
    · -- e₁.2 = e₂.1 => mark e₁.1 = mark e₂.2, and e₁.1.1 < e₁.2.1 = e₂.1.1 < e₂.2.1
      have hm : mark e₁.1 = mark e₂.2 := by rw [h, add_comm (mark e₁.1)] at hsum; exact add_left_cancel hsum
      exfalso; apply hnb1
      have h12 : e₁.2.1 = e₂.1.1 := congrArg Prod.fst h
      have hne_i : e₂.2.1 ≠ e₁.1.1 := ne_of_gt (lt_trans hlt1 (by rwa [h12]))
      refine ⟨e₂.2.1, e₁.2.1, ?_, ne_of_gt hlt1, fun heq => hne_i (Prod.mk.inj heq).1, ?_⟩
      · rw [h]; exact ne_of_gt hlt2
      · refine Finset.mem_image.mpr ⟨cfg.pt e₂.2.1 e₂.2.2 - cfg.pt e₁.2.1 e₁.2.2,
          Finset.mem_sub.mpr ⟨_, Finset.mem_image.mpr ⟨e₂.2.2, Finset.mem_univ _, rfl⟩,
            _, Finset.mem_image.mpr ⟨e₁.2.2, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
        dsimp only [mark] at hm; linear_combination -hm
    · -- e₁.2 = e₂.2 => mark e₁.1 = mark e₂.1
      have hm1 : mark e₁.1 = mark e₂.1 := by rw [h] at hsum; exact add_right_cancel hsum
      by_cases hlab : e₁.1.1 = e₂.1.1
      · dsimp only [mark] at hm1; rw [hlab] at hm1
        have hx := cfg.pt_injective e₂.1.1 (add_right_cancel hm1)
        exact Prod.ext (Prod.ext hlab hx) h
      · exfalso; apply hnb1
        refine ⟨e₂.1.1, e₁.2.1, ?_, ne_of_gt hlt1, fun heq => hlab (Prod.mk.inj heq).1.symm, ?_⟩
        · rw [h]; exact ne_of_lt hlt2
        · refine Finset.mem_image.mpr ⟨cfg.pt e₂.1.1 e₂.1.2 - cfg.pt e₁.2.1 e₁.2.2,
            Finset.mem_sub.mpr ⟨_, Finset.mem_image.mpr ⟨e₂.1.2, Finset.mem_univ _, rfl⟩,
              _, Finset.mem_image.mpr ⟨e₁.2.2, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
          dsimp only [mark] at hm1; linear_combination -hm1
  -- Assemble the GoodGraph
  let G : GoodGraph cfg.Q :=
    { V := V
      g := cfg.nPairs
      hg_pos := by
        have h := two_mul_card_PIdx cfg.t
        have ht := cfg.ht
        have ht1 : 3 ≤ cfg.t - 1 := by omega
        have : 12 ≤ cfg.t * (cfg.t - 1) := by nlinarith
        unfold SparseCfg.nPairs; omega
      mark := mark
      E := E
      Sgood := Sgood
      hE_ne := fun e he => by
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2.1
        intro h; exact ne_of_lt hlt (congrArg Prod.fst h)
      hE_in_Sgood := fun e he => (Finset.mem_filter.mp he).2
      hmult := fun s hs => by
        have heq : (E.filter fun e => mark e.1 + mark e.2 = s) =
            (E₁.filter fun e => mark e.1 + mark e.2 = s) := by
          ext e; simp only [E, Finset.mem_filter]; constructor
          · rintro ⟨⟨he1, _⟩, h⟩; exact ⟨he1, h⟩
          · rintro ⟨he1, h⟩; exact ⟨⟨he1, by rwa [h]⟩, h⟩
        rw [heq]
        exact (Finset.mem_filter.mp hs).2
      hmatch := hmatch
      hunique_common := fun e he e₁ he₁ e₂ he₂ hsame hv1 hw2 =>
        hkey e (Finset.mem_filter.mp he).1 e₁ (Finset.mem_filter.mp he₁).1
          e₂ (Finset.mem_filter.mp he₂).1 hsame hv1 hw2 }
  refine ⟨G, rfl, ?_, ?_⟩
  · simp [G, V, Fintype.card_prod, Fintype.card_pi, SparseCfg.R]
  · -- Quantitative bound on Q - Sgood.card
    -- Step 1: Q - Sgood.card ≤ nPairs * Q - E₁.card
    have hSbad_le : cfg.Q - Sgood.card ≤ cfg.nPairs * cfg.Q - E₁.card := by
      let Sbad := Finset.univ \ Sgood
      have hcard_Sbad : Sbad.card = cfg.Q - Sgood.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
      have hsum_E1 : ∑ s : ZMod cfg.Q, (E₁.filter fun e => mark e.1 + mark e.2 = s).card = E₁.card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := fun e => mark e.1 + mark e.2)
          (s := E₁) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
      have hsum_def : Sbad.card ≤
          ∑ s : ZMod cfg.Q, (cfg.nPairs - (E₁.filter fun e => mark e.1 + mark e.2 = s).card) := by
        calc Sbad.card = ∑ _s ∈ Sbad, 1 := by simp
          _ ≤ ∑ s ∈ Sbad, (cfg.nPairs - (E₁.filter fun e => mark e.1 + mark e.2 = s).card) := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hnot : s ∉ Sgood := (Finset.mem_sdiff.mp hs).2
              have hne : (E₁.filter fun e => mark e.1 + mark e.2 = s).card ≠ cfg.nPairs := by
                intro heq; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
              have hle := hmult_le s
              omega
          _ ≤ ∑ s : ZMod cfg.Q, (cfg.nPairs - (E₁.filter fun e => mark e.1 + mark e.2 = s).card) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hsum_nat : (∑ s : ZMod cfg.Q, (cfg.nPairs - (E₁.filter fun e => mark e.1 + mark e.2 = s).card)) +
          E₁.card = cfg.nPairs * cfg.Q := by
        rw [← hsum_E1, ← Finset.sum_add_distrib]
        have : ∀ s : ZMod cfg.Q,
            (cfg.nPairs - (E₁.filter fun e => mark e.1 + mark e.2 = s).card) +
              (E₁.filter fun e => mark e.1 + mark e.2 = s).card = cfg.nPairs := fun s =>
          Nat.sub_add_cancel (hmult_le s)
        simp [this, ZMod.card, mul_comm]
      omega
    -- Step 2: E₀.card = ∑ q : PIdx t, (uniqPairs q.1.1 q.1.2).card
    have hE₀_card : E₀.card = ∑ q : PIdx cfg.t, (cfg.uniqPairs q.1.1 q.1.2).card := by
      have h1 : E₀.card = ∑ q : PIdx cfg.t,
          (E₀.filter fun e => ∃ h : e.1.1 < e.2.1, (⟨(e.1.1, e.2.1), h⟩ : PIdx cfg.t) = q).card := by
        let proj : V × V → Option (PIdx cfg.t) := fun e =>
          if h : e.1.1 < e.2.1 then some ⟨(e.1.1, e.2.1), h⟩ else none
        have := Finset.card_eq_sum_card_fiberwise (f := fun e : V × V =>
          if h : e.1.1 < e.2.1 then (⟨(e.1.1, e.2.1), h⟩ : PIdx cfg.t) else
            ⟨(⟨0, by have := cfg.ht; omega⟩, ⟨1, by have := cfg.ht; omega⟩), Fin.mk_lt_mk.mpr (by omega)⟩)
          (s := E₀) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [this]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1; ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨he, hq⟩
          have hlt := (Finset.mem_filter.mp he).2.1
          simp only [hlt, dite_true] at hq
          exact ⟨he, hlt, hq⟩
        · rintro ⟨he, hlt, hq⟩
          exact ⟨he, by simp [hlt, hq]⟩
      rw [h1]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.card_bij (fun e _ => (e.1.2, e.2.2)) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he0, hlt, hq⟩
        have hu := (Finset.mem_filter.mp he0).2.2
        have h1 : e.1.1 = q.1.1 := congrArg (fun p => p.1.1) hq
        have h2 : e.2.1 = q.1.2 := congrArg (fun p => p.1.2) hq
        rwa [← h1, ← h2]
      · intro e₁ he₁ e₂ he₂ h
        rcases Finset.mem_filter.mp he₁ with ⟨_, _, hq1⟩
        rcases Finset.mem_filter.mp he₂ with ⟨_, _, hq2⟩
        have hq := hq1.trans hq2.symm
        exact Prod.ext (Prod.ext (congrArg (fun p => p.1.1) hq) (Prod.mk.inj h).1)
          (Prod.ext (congrArg (fun p => p.1.2) hq) (Prod.mk.inj h).2)
      · intro xy hxy
        refine ⟨((q.1.1, xy.1), (q.1.2, xy.2)), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, hxy⟩, q.2, rfl⟩
    have hE₀_le : E₀.card ≤ cfg.nPairs * cfg.R ^ 2 := by
      rw [hE₀_card]
      calc ∑ q : PIdx cfg.t, (cfg.uniqPairs q.1.1 q.1.2).card
          ≤ ∑ _q : PIdx cfg.t, cfg.R ^ 2 := by
            refine Finset.sum_le_sum fun q _ => ?_
            calc (cfg.uniqPairs q.1.1 q.1.2).card ≤ Fintype.card (cfg.Digit × cfg.Digit) :=
                  Finset.card_le_univ _
              _ = cfg.R ^ 2 := by simp [Fintype.card_prod, Fintype.card_pi, SparseCfg.R, sq]
        _ = cfg.nPairs * cfg.R ^ 2 := by simp [SparseCfg.nPairs]
    -- Step 3: Split nPairs * Q - E₁.card ≤ nPairs * (Q - R^2) + (nPairs * R^2 - E₀.card) + |Bad_b|
    have hE1_add : E₁.card + (E₀.filter fun e => isBad b e).card = E₀.card := by
      have hdisj : Disjoint E₁ (E₀.filter fun e => isBad b e) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : E₁ ∪ (E₀.filter fun e => isBad b e) = E₀ := by
        ext e; simp only [E₁, Finset.mem_union, Finset.mem_filter]; tauto
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion] at this; exact this.symm
    have hQ_pos : (0 : ℝ) < (cfg.Q : ℝ) := by exact_mod_cast cfg.Q_pos
    have hH_pos : (0 : ℝ) < (cfg.H : ℝ) := by
      have := cfg.hH; exact_mod_cast (by omega : 0 < cfg.H)
    have hH1_pos : (0 : ℝ) < (cfg.H : ℝ) - 1 := by
      have := cfg.hH
      have h2 : (1 : ℝ) < (cfg.H : ℝ) := by exact_mod_cast (by omega : 1 < cfg.H)
      linarith
    have hRsq_le_Q : (cfg.R : ℝ) ^ 2 ≤ (cfg.Q : ℝ) := by
      exact_mod_cast le_of_lt cfg.R_sq_lt_Q
    -- Piece 1: nPairs * (Q - R^2)
    have hp1 : ((cfg.nPairs * (cfg.Q - cfg.R ^ 2) : ℕ) : ℝ) ≤
        (cfg.nPairs : ℝ) * (cfg.D₀ : ℝ) / (cfg.H : ℝ) * (cfg.Q : ℝ) := by
      have h1 := cfg.H_mul_Q_sub_R_sq_le
      have h1r : (cfg.H : ℝ) * ((cfg.Q - cfg.R ^ 2 : ℕ) : ℝ) ≤ (cfg.D₀ : ℝ) * (cfg.Q : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_mul]
      have hdiv : ((cfg.Q - cfg.R ^ 2 : ℕ) : ℝ) ≤ (cfg.D₀ : ℝ) / (cfg.H : ℝ) * (cfg.Q : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hH_pos]; linarith
      calc (cfg.nPairs : ℝ) * ((cfg.Q - cfg.R ^ 2 : ℕ) : ℝ)
          ≤ (cfg.nPairs : ℝ) * ((cfg.D₀ : ℝ) / (cfg.H : ℝ) * (cfg.Q : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = (cfg.nPairs : ℝ) * (cfg.D₀ : ℝ) / (cfg.H : ℝ) * (cfg.Q : ℝ) := by ring
    -- Piece 2: nPairs * R^2 - E₀.card
    have hp2 : ((cfg.nPairs * cfg.R ^ 2 - E₀.card : ℕ) : ℝ) ≤
        (cfg.nPairs : ℝ) * (8 * (cfg.D₀ : ℝ) * (cfg.marginL : ℝ) / ((cfg.H : ℝ) - 1)) * (cfg.Q : ℝ) := by
      have hsum_diff : (cfg.H - 1) * (cfg.nPairs * cfg.R ^ 2 - E₀.card) ≤
          cfg.nPairs * (8 * cfg.D₀ * cfg.marginL * cfg.R ^ 2) := by
        have hsub : cfg.nPairs * cfg.R ^ 2 - E₀.card =
            ∑ q : PIdx cfg.t, (cfg.R ^ 2 - (cfg.uniqPairs q.1.1 q.1.2).card) := by
          have hadd : (∑ q : PIdx cfg.t, (cfg.R ^ 2 - (cfg.uniqPairs q.1.1 q.1.2).card)) + E₀.card =
              cfg.nPairs * cfg.R ^ 2 := by
            rw [hE₀_card, ← Finset.sum_add_distrib]
            have hle : ∀ q : PIdx cfg.t, (cfg.uniqPairs q.1.1 q.1.2).card ≤ cfg.R ^ 2 := fun q => by
              calc (cfg.uniqPairs q.1.1 q.1.2).card ≤ Fintype.card (cfg.Digit × cfg.Digit) :=
                    Finset.card_le_univ _
                _ = cfg.R ^ 2 := by simp [Fintype.card_prod, Fintype.card_pi, SparseCfg.R, sq]
            simp [Nat.sub_add_cancel (hle _), SparseCfg.nPairs]
          omega
        rw [hsub, Finset.mul_sum]
        calc ∑ q : PIdx cfg.t, (cfg.H - 1) * (cfg.R ^ 2 - (cfg.uniqPairs q.1.1 q.1.2).card)
            ≤ ∑ _q : PIdx cfg.t, (8 * cfg.D₀ * cfg.marginL * cfg.R ^ 2) :=
              Finset.sum_le_sum fun q _ => cfg.uniqPairs_card_lower (ne_of_lt q.2)
          _ = cfg.nPairs * (8 * cfg.D₀ * cfg.marginL * cfg.R ^ 2) := by simp [SparseCfg.nPairs]
      have h1r : ((cfg.H : ℝ) - 1) * ((cfg.nPairs * cfg.R ^ 2 - E₀.card : ℕ) : ℝ) ≤
          (cfg.nPairs : ℝ) * (8 * (cfg.D₀ : ℝ) * (cfg.marginL : ℝ) * (cfg.R : ℝ) ^ 2) := by
        have hH1 : ((cfg.H - 1 : ℕ) : ℝ) = (cfg.H : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := cfg.hH; omega)]; simp
        rw [← hH1]
        exact_mod_cast hsum_diff
      have h2r : ((cfg.H : ℝ) - 1) * ((cfg.nPairs * cfg.R ^ 2 - E₀.card : ℕ) : ℝ) ≤
          (cfg.nPairs : ℝ) * (8 * (cfg.D₀ : ℝ) * (cfg.marginL : ℝ) * (cfg.Q : ℝ)) := by
        refine le_trans h1r ?_
        have hnn : (0 : ℝ) ≤ (cfg.nPairs : ℝ) * (8 * (cfg.D₀ : ℝ) * (cfg.marginL : ℝ)) := by positivity
        nlinarith
      rw [show (cfg.nPairs : ℝ) * (8 * (cfg.D₀ : ℝ) * (cfg.marginL : ℝ) / ((cfg.H : ℝ) - 1)) * (cfg.Q : ℝ) =
          ((cfg.nPairs : ℝ) * (8 * (cfg.D₀ : ℝ) * (cfg.marginL : ℝ) * (cfg.Q : ℝ))) / ((cfg.H : ℝ) - 1) by ring,
        le_div_iff₀ hH1_pos]
      linarith
    -- Piece 3: |Bad_b|
    have hp3 : (((E₀.filter fun e => isBad b e).card : ℕ) : ℝ) ≤
        (cfg.nPairs : ℝ) * ((cfg.t : ℝ) ^ 2) *
          (max (1 / (cfg.H : ℝ)) (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk))) * (cfg.Q : ℝ) := by
      have hDmax : (Dmax : ℝ) ≤
          max (1 / (cfg.H : ℝ)) (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk)) * (cfg.Q : ℝ) := by
        have hle_all : ∀ p : Fin cfg.t × Fin cfg.t,
            ((cfg.setA p.1 - cfg.setA p.2).card : ℝ) ≤
              max (1 / (cfg.H : ℝ)) (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk)) * (cfg.Q : ℝ) := by
          intro ⟨i, l⟩
          by_cases hil : i = l
          · subst hil
            have h1 : (cfg.H : ℝ) * ((cfg.setA i - cfg.setA i).card : ℝ) ≤ (cfg.Q : ℝ) := by
              exact_mod_cast cfg.diff_diag_card_bound i
            have h2 : ((cfg.setA i - cfg.setA i).card : ℝ) ≤ (1 / (cfg.H : ℝ)) * (cfg.Q : ℝ) := by
              rw [one_div_mul_eq_div, le_div_iff₀ hH_pos]; linarith
            exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hQ_pos))
          · have h1 : (2 : ℝ) ^ (cfg.u * cfg.kBlk) * ((cfg.setA i - cfg.setA l).card : ℝ) ≤ (cfg.Q : ℝ) := by
              exact_mod_cast cfg.diff_offdiag_card_bound hil
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (cfg.u * cfg.kBlk) := by positivity
            have h2 : ((cfg.setA i - cfg.setA l).card : ℝ) ≤
                (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk)) * (cfg.Q : ℝ) := by
              rw [one_div_mul_eq_div, le_div_iff₀ h2pos]; linarith
            exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hQ_pos))
        -- Dmax is the Finset.sup over nonempty univ
        have hne : (Finset.univ : Finset (Fin cfg.t × Fin cfg.t)).Nonempty :=
          ⟨(⟨0, by have := cfg.ht; omega⟩, ⟨0, by have := cfg.ht; omega⟩), Finset.mem_univ _⟩
        obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          (fun p : Fin cfg.t × Fin cfg.t => (cfg.setA p.1 - cfg.setA p.2).card)
        change ((Finset.univ.sup fun p : Fin cfg.t × Fin cfg.t => (cfg.setA p.1 - cfg.setA p.2).card : ℕ) : ℝ) ≤ _
        rw [hp₀]
        exact hle_all p₀
      have hb_r : (cfg.Q : ℝ) * ((E₀.filter fun e => isBad b e).card : ℝ) ≤
          (E₀.card : ℝ) * (cfg.t : ℝ) ^ 2 * (Dmax : ℝ) := by exact_mod_cast hb_bad
      have hE₀_r : (E₀.card : ℝ) ≤ (cfg.nPairs : ℝ) * (cfg.Q : ℝ) := by
        have h1 : (E₀.card : ℝ) ≤ (cfg.nPairs : ℝ) * (cfg.R : ℝ) ^ 2 := by exact_mod_cast hE₀_le
        have hnn : (0 : ℝ) ≤ (cfg.nPairs : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h3 : (cfg.Q : ℝ) * ((E₀.filter fun e => isBad b e).card : ℝ) ≤
          (cfg.Q : ℝ) * ((cfg.nPairs : ℝ) * (cfg.t : ℝ) ^ 2 *
            max (1 / (cfg.H : ℝ)) (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk)) * (cfg.Q : ℝ)) := by
        have hnn1 : (0 : ℝ) ≤ (cfg.t : ℝ) ^ 2 := by positivity
        have hnn2 : (0 : ℝ) ≤ (Dmax : ℝ) := Nat.cast_nonneg _
        have hnn3 : (0 : ℝ) ≤ (cfg.nPairs : ℝ) * (cfg.Q : ℝ) * (cfg.t : ℝ) ^ 2 := by positivity
        calc (cfg.Q : ℝ) * ((E₀.filter fun e => isBad b e).card : ℝ)
            ≤ (E₀.card : ℝ) * (cfg.t : ℝ) ^ 2 * (Dmax : ℝ) := hb_r
          _ ≤ ((cfg.nPairs : ℝ) * (cfg.Q : ℝ)) * (cfg.t : ℝ) ^ 2 * (Dmax : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE₀_r hnn1) hnn2
          _ ≤ ((cfg.nPairs : ℝ) * (cfg.Q : ℝ)) * (cfg.t : ℝ) ^ 2 *
              (max (1 / (cfg.H : ℝ)) (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk)) * (cfg.Q : ℝ)) :=
              mul_le_mul_of_nonneg_left hDmax hnn3
          _ = (cfg.Q : ℝ) * ((cfg.nPairs : ℝ) * (cfg.t : ℝ) ^ 2 *
              max (1 / (cfg.H : ℝ)) (1 / (2 : ℝ) ^ (cfg.u * cfg.kBlk)) * (cfg.Q : ℝ)) := by ring
      exact le_of_mul_le_mul_left h3 hQ_pos
    -- Combine pieces 1, 2, 3
    have hsplit : cfg.Q - Sgood.card ≤
        cfg.nPairs * (cfg.Q - cfg.R ^ 2) + (cfg.nPairs * cfg.R ^ 2 - E₀.card) +
          (E₀.filter fun e => isBad b e).card := by
      have hRQ : cfg.R ^ 2 ≤ cfg.Q := le_of_lt cfg.R_sq_lt_Q
      have hmul : cfg.nPairs * cfg.R ^ 2 + cfg.nPairs * (cfg.Q - cfg.R ^ 2) = cfg.nPairs * cfg.Q := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hRQ]
      omega
    have hSgood_le : Sgood.card ≤ cfg.Q := by
      calc Sgood.card ≤ (Finset.univ : Finset (ZMod cfg.Q)).card := Finset.card_le_univ _
        _ = cfg.Q := ZMod.card cfg.Q
    have hcast_lhs : (cfg.Q : ℝ) - (Sgood.card : ℝ) = ((cfg.Q - Sgood.card : ℕ) : ℝ) :=
      (Nat.cast_sub hSgood_le).symm
    change (cfg.Q : ℝ) - (Sgood.card : ℝ) ≤ _
    rw [hcast_lhs]
    have hsplit_r : ((cfg.Q - Sgood.card : ℕ) : ℝ) ≤
        ((cfg.nPairs * (cfg.Q - cfg.R ^ 2) : ℕ) : ℝ) +
        ((cfg.nPairs * cfg.R ^ 2 - E₀.card : ℕ) : ℝ) +
        (((E₀.filter fun e => isBad b e).card : ℕ) : ℝ) := by exact_mod_cast hsplit
    linarith

end PackingGraph

/- Section 5: Multivariate Polynomial Nonvanishing, Lifting Matrices, Thickened CRT Boxes -/

section LiftingAlgebra

/-- Any nonzero multivariate polynomial over `ℤ` has a nonvanishing integer evaluation. -/
lemma mvpoly_exists_eval_ne_zero : ∀ {N : ℕ} (P : MvPolynomial (Fin N) ℤ),
    P ≠ 0 → ∃ x : Fin N → ℤ, MvPolynomial.eval x P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, fun hev => hP ?_⟩
    have hconst : ∀ Q : MvPolynomial (Fin 0) ℤ, Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
      | mul_X _ i _ => exact Fin.elim0 i
    rw [hconst P, hev, map_zero]
  | N + 1, P, hP => by
    let q : Polynomial (MvPolynomial (Fin N) ℤ) := MvPolynomial.finSuccEquiv ℤ N P
    have hq : q ≠ 0 := by
      intro hz; apply hP
      exact (MvPolynomial.finSuccEquiv ℤ N).injective (by simpa [q] using hz)
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    obtain ⟨y, hy⟩ := mvpoly_exists_eval_ne_zero q.leadingCoeff hlc
    let r : Polynomial ℤ := q.map (MvPolynomial.eval y)
    have hr : r ≠ 0 := by
      intro hz
      have hcoeff := congrArg (fun f : Polynomial ℤ => f.coeff q.natDegree) hz
      simp only [r, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hcoeff
      exact hy hcoeff
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset r.roots.toFinset
    have hrx : r.eval x ≠ 0 := by
      intro hz
      apply hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hr]
      exact hz
    have heval_eq : ∀ Q : MvPolynomial (Fin (N + 1)) ℤ,
        ((MvPolynomial.finSuccEquiv ℤ N Q).map (MvPolynomial.eval y)).eval x =
          MvPolynomial.eval (Fin.cons x y) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h1 h2 => simp [map_add, Polynomial.eval_add, h1, h2]
      | mul_X p i hp =>
        rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
        congr 1
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [MvPolynomial.finSuccEquiv_X_zero]
        · simp [MvPolynomial.finSuccEquiv_X_succ]
    exact ⟨Fin.cons x y, by rw [← heval_eq P]; exact hrx⟩

/-- Assemble the `2b × 2b` square matrix `[U e.1 | U e.2]` with row `j₀` deleted. -/
def edgeMatrix {V R : Type*} {b : ℕ} (U : V → Matrix (Fin (2 * b + 1)) (Fin b) R)
    (e : V × V) (j₀ : Fin (2 * b + 1)) : Matrix (Fin (2 * b)) (Fin (2 * b)) R :=
  fun i c =>
    if hc : c.val < b then
      U e.1 (j₀.succAbove i) ⟨c.val, hc⟩
    else
      U e.2 (j₀.succAbove i) ⟨c.val - b, by omega⟩

lemma edgeMatrix_map {V R S : Type*} {b : ℕ} (f : R → S)
    (U : V → Matrix (Fin (2 * b + 1)) (Fin b) R) (e : V × V) (j₀ : Fin (2 * b + 1)) :
    (edgeMatrix U e j₀).map f = edgeMatrix (fun v => (U v).map f) e j₀ := by
  ext i c
  dsimp only [Matrix.map_apply, edgeMatrix]
  split_ifs <;> rfl

set_option maxHeartbeats 800000 in
/-- Simultaneous nonsingular integer matrices for a `GoodGraph Q`. -/
lemma exists_lifting_matrices {Q : ℕ} (G : GoodGraph Q) :
    let b := max G.Sgood.card (Fintype.card G.V) + 1
    let d := 2 * b + 1
    ∃ (ρ : G.Sgood ↪ Fin d) (U : G.V → Matrix (Fin d) (Fin b) ℤ),
      (∀ e ∈ G.E, ∀ hs : G.mark e.1 + G.mark e.2 ∈ G.Sgood,
        (∀ c : Fin b, U e.1 (ρ ⟨_, hs⟩) c = 0) ∧
        (∀ c : Fin b, U e.2 (ρ ⟨_, hs⟩) c = 0)) ∧
      (∀ e ∈ G.E, ∀ hs : G.mark e.1 + G.mark e.2 ∈ G.Sgood,
        (edgeMatrix U e (ρ ⟨_, hs⟩)).det ≠ 0) := by
  classical
  set b := max G.Sgood.card (Fintype.card G.V) + 1
  set d := 2 * b + 1
  have hS_le : G.Sgood.card ≤ d := by
    have : G.Sgood.card ≤ max G.Sgood.card (Fintype.card G.V) := le_max_left _ _
    omega
  have hV_le : Fintype.card G.V ≤ b := by
    have : Fintype.card G.V ≤ max G.Sgood.card (Fintype.card G.V) := le_max_right _ _
    omega
  let ρ : G.Sgood ↪ Fin d :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.Sgood)).toEmbedding.trans (Fin.castLEEmb hS_le)
  let rowInc (v : G.V) (j : Fin d) : Prop :=
    ∃ e ∈ G.E, (e.1 = v ∨ e.2 = v) ∧ ∃ hs : G.mark e.1 + G.mark e.2 ∈ G.Sgood, ρ ⟨_, hs⟩ = j
  let Idx := G.V × Fin d × Fin b
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let Upoly : G.V → Matrix (Fin d) (Fin b) (MvPolynomial (Fin (Fintype.card Idx)) ℤ) :=
    fun v j c => if rowInc v j then 0 else MvPolynomial.X (eIdx (v, j, c))
  -- Show det (edgeMatrix Upoly e j₀) ≠ 0 for every edge e ∈ G.E
  have hdet_ne : ∀ e ∈ G.E, ∀ hs : G.mark e.1 + G.mark e.2 ∈ G.Sgood,
      (edgeMatrix Upoly e (ρ ⟨_, hs⟩)).det ≠ 0 := by
    intro e he hs
    set j₀ := ρ ⟨_, hs⟩
    let Rv : Finset (Fin (2 * b)) := Finset.univ.filter fun i => rowInc e.2 (j₀.succAbove i)
    let Rw : Finset (Fin (2 * b)) := Finset.univ.filter fun i => rowInc e.1 (j₀.succAbove i)
    have hdisj : Disjoint Rv Rw := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨e₂, he₂, hw2, hs₂, hj₂⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨e₁, he₁, hv1, hs₁, hj₁⟩
      have hsame_s : G.mark e₁.1 + G.mark e₁.2 = G.mark e₂.1 + G.mark e₂.2 := by
        have hsub : (⟨G.mark e₁.1 + G.mark e₁.2, hs₁⟩ : G.Sgood) =
            ⟨G.mark e₂.1 + G.mark e₂.2, hs₂⟩ := ρ.injective (hj₁.trans hj₂.symm)
        exact congrArg Subtype.val hsub
      have heq_e := G.hunique_common e he e₁ he₁ e₂ he₂ hsame_s
        (hv1.imp Eq.symm Eq.symm) (hw2.imp Eq.symm Eq.symm)
      have hj_eq : j₀.succAbove i = j₀ := by
        rw [← hj₁]
        exact congrArg ρ (Subtype.ext heq_e)
      exact Fin.succAbove_ne j₀ i hj_eq
    have hcard_inc : ∀ u : G.V,
        (Finset.univ.filter fun i : Fin (2 * b) => rowInc u (j₀.succAbove i)).card ≤ b := by
      intro u
      let f : { i : Fin (2 * b) // rowInc u (j₀.succAbove i) } → G.V := fun ⟨i, hi⟩ =>
        let e' := Classical.choose hi
        if e'.1 = u then e'.2 else e'.1
      have hinj : Function.Injective f := by
        intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hf
        set e₁ := Classical.choose hi₁
        set e₂ := Classical.choose hi₂
        rcases Classical.choose_spec hi₁ with ⟨he₁, hu₁, hs₁, hj₁⟩
        rcases Classical.choose_spec hi₂ with ⟨he₂, hu₂, hs₂, hj₂⟩
        have hm1 : G.mark e₁.1 + G.mark e₁.2 = G.mark u + G.mark (f ⟨i₁, hi₁⟩) := by
          change G.mark e₁.1 + G.mark e₁.2 = G.mark u + G.mark (if e₁.1 = u then e₁.2 else e₁.1)
          rcases hu₁ with h | h
          · rw [if_pos h, h]
          · by_cases h1 : e₁.1 = u
            · rw [if_pos h1, h1]
            · rw [if_neg h1, h, add_comm]
        have hm2 : G.mark e₂.1 + G.mark e₂.2 = G.mark u + G.mark (f ⟨i₂, hi₂⟩) := by
          change G.mark e₂.1 + G.mark e₂.2 = G.mark u + G.mark (if e₂.1 = u then e₂.2 else e₂.1)
          rcases hu₂ with h | h
          · rw [if_pos h, h]
          · by_cases h2 : e₂.1 = u
            · rw [if_pos h2, h2]
            · rw [if_neg h2, h, add_comm]
        have hmeq : G.mark e₁.1 + G.mark e₁.2 = G.mark e₂.1 + G.mark e₂.2 := by
          rw [hm1, hm2, hf]
        have hj_eq : j₀.succAbove i₁ = j₀.succAbove i₂ := by
          rw [← hj₁, ← hj₂]
          exact congrArg ρ (Subtype.ext hmeq)
        exact Subtype.ext (Fin.succAbove_right_injective hj_eq)
      have hle : Fintype.card { i : Fin (2 * b) // rowInc u (j₀.succAbove i) } ≤ Fintype.card G.V :=
        Fintype.card_le_of_injective f hinj
      rw [Fintype.card_subtype] at hle
      exact hle.trans hV_le
    have hRv_le : Rv.card ≤ b := hcard_inc e.2
    have hRw_le : Rw.card ≤ b := hcard_inc e.1
    have hcompl_card : b - Rv.card ≤ (Rv ∪ Rw)ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj]
      omega
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hcompl_card
    have hRvS'_disj : Disjoint Rv S' := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hnot := Finset.mem_compl.mp (hS'sub h2)
      exact hnot (Finset.mem_union_left _ h1)
    let Arows : Finset (Fin (2 * b)) := Rv ∪ S'
    have hA_card : Arows.card = b := by
      rw [Finset.card_union_of_disjoint hRvS'_disj, hS'card]; omega
    have hAc_card : Arowsᶜ.card = b := by
      rw [Finset.card_compl, Fintype.card_fin, hA_card]; omega
    have hA_not_v : ∀ i ∈ Arows, ¬ rowInc e.1 (j₀.succAbove i) := by
      intro i hi hinc
      have hiRw : i ∈ Rw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact Finset.disjoint_left.mp hdisj h1 hiRw
      · exact (Finset.mem_compl.mp (hS'sub h2)) (Finset.mem_union_right _ hiRw)
    have hAc_not_w : ∀ i ∈ Arowsᶜ, ¬ rowInc e.2 (j₀.succAbove i) := by
      intro i hi hinc
      have hiRv : i ∈ Rv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
      exact (Finset.mem_compl.mp hi) (Finset.mem_union_left _ hiRv)
    -- Build permutation σ sending Arows bijectively to [0, b) and Arowsᶜ to [b, 2b)
    let eA : ↥Arows ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])
    let eAc : ↥(Arowsᶜ) ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAc_card])
    let toCol : Fin (2 * b) → Fin (2 * b) := fun i =>
      if hi : i ∈ Arows then ⟨(eA ⟨i, hi⟩).val, by have := (eA ⟨i, hi⟩).isLt; omega⟩
      else ⟨b + (eAc ⟨i, Finset.mem_compl.mpr hi⟩).val,
        by have := (eAc ⟨i, Finset.mem_compl.mpr hi⟩).isLt; omega⟩
    have htoCol_inj : Function.Injective toCol := by
      intro i₁ i₂ h
      dsimp only [toCol] at h
      by_cases h1 : i₁ ∈ Arows <;> by_cases h2 : i₂ ∈ Arows
      · rw [dif_pos h1, dif_pos h2] at h
        have hv : (eA ⟨i₁, h1⟩).val = (eA ⟨i₂, h2⟩).val := congrArg (fun x : Fin (2 * b) => x.val) h
        exact congrArg Subtype.val (eA.injective (Fin.ext hv))
      · rw [dif_pos h1, dif_neg h2] at h
        have hv : (eA ⟨i₁, h1⟩).val = b + (eAc ⟨i₂, Finset.mem_compl.mpr h2⟩).val :=
          congrArg (fun x : Fin (2 * b) => x.val) h
        have hlt := (eA ⟨i₁, h1⟩).isLt
        omega
      · rw [dif_neg h1, dif_pos h2] at h
        have hv : b + (eAc ⟨i₁, Finset.mem_compl.mpr h1⟩).val = (eA ⟨i₂, h2⟩).val :=
          congrArg (fun x : Fin (2 * b) => x.val) h
        have hlt := (eA ⟨i₂, h2⟩).isLt
        omega
      · rw [dif_neg h1, dif_neg h2] at h
        have hv : b + (eAc ⟨i₁, Finset.mem_compl.mpr h1⟩).val =
            b + (eAc ⟨i₂, Finset.mem_compl.mpr h2⟩).val := congrArg (fun x : Fin (2 * b) => x.val) h
        exact congrArg Subtype.val (eAc.injective (Fin.ext (Nat.add_left_cancel hv)))
    let σ : Equiv.Perm (Fin (2 * b)) := Equiv.ofBijective toCol (Finite.injective_iff_bijective.mp htoCol_inj)
    -- Define 0/1 specialization making edgeMatrix Upoly e j₀ a permutation matrix
    let specIdx : Idx → ℤ := fun p =>
      if p.1 = e.1 ∧ ∃ i : Fin (2 * b), i ∈ Arows ∧ j₀.succAbove i = p.2.1 ∧ (σ i).val = p.2.2.val then 1
      else if p.1 = e.2 ∧ ∃ i : Fin (2 * b), i ∉ Arows ∧ j₀.succAbove i = p.2.1 ∧ (σ i).val = b + p.2.2.val then 1
      else 0
    let spec : Fin (Fintype.card Idx) → ℤ := fun k => specIdx (eIdx.symm k)
    have heval_mat : (edgeMatrix Upoly e j₀).map (MvPolynomial.eval spec) =
        (1 : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ).submatrix σ id := by
      ext i c
      rw [edgeMatrix_map]
      dsimp only [edgeMatrix, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have hne_e : e.1 ≠ e.2 := G.hE_ne e he
      by_cases hc : c.val < b
      · rw [dif_pos hc]
        by_cases hi : i ∈ Arows
        · have hni : ¬ rowInc e.1 (j₀.succAbove i) := hA_not_v i hi
          dsimp only [Upoly]
          rw [if_neg hni, MvPolynomial.eval_X]
          dsimp only [spec, specIdx]
          rw [Equiv.symm_apply_apply]
          by_cases hsc : σ i = c
          · have hex : ∃ i' : Fin (2 * b), i' ∈ Arows ∧ j₀.succAbove i' = j₀.succAbove i ∧
                (σ i').val = c.val := ⟨i, hi, rfl, congrArg Fin.val hsc⟩
            rw [if_pos ⟨rfl, hex⟩, if_pos hsc]
          · have hnex : ¬ ∃ i' : Fin (2 * b), i' ∈ Arows ∧ j₀.succAbove i' = j₀.succAbove i ∧
                (σ i').val = c.val := by
              rintro ⟨i', _, hji, hval⟩
              have hi' : i' = i := Fin.succAbove_right_injective hji
              subst hi'
              exact hsc (Fin.ext hval)
            rw [if_neg (fun h => hnex h.2), if_neg (fun h => hne_e h.1), if_neg hsc]
        · have hσi : b ≤ (σ i).val := by
            change b ≤ (toCol i).val; dsimp only [toCol]; rw [dif_neg hi]; exact Nat.le_add_right b _
          have hsc : σ i ≠ c := fun h => by have := congrArg Fin.val h; omega
          rw [if_neg hsc]
          dsimp only [Upoly]
          split_ifs with hri
          · exact map_zero _
          · rw [MvPolynomial.eval_X]
            dsimp only [spec, specIdx]
            rw [Equiv.symm_apply_apply]
            have hnex : ¬ ∃ i' : Fin (2 * b), i' ∈ Arows ∧ j₀.succAbove i' = j₀.succAbove i ∧
                (σ i').val = c.val := by
              rintro ⟨i', hi'A, hji, _⟩
              exact hi (Fin.succAbove_right_injective hji ▸ hi'A)
            rw [if_neg (fun h => hnex h.2), if_neg (fun h => hne_e h.1)]
      · rw [dif_neg hc]
        by_cases hi : i ∈ Arows
        · have hσi : (σ i).val < b := by
            change (toCol i).val < b; dsimp only [toCol]; rw [dif_pos hi]; exact (eA ⟨i, hi⟩).isLt
          have hsc : σ i ≠ c := fun h => by have := congrArg Fin.val h; omega
          rw [if_neg hsc]
          dsimp only [Upoly]
          split_ifs with hri
          · exact map_zero _
          · rw [MvPolynomial.eval_X]
            dsimp only [spec, specIdx]
            rw [Equiv.symm_apply_apply]
            have hnex : ¬ ∃ i' : Fin (2 * b), i' ∉ Arows ∧ j₀.succAbove i' = j₀.succAbove i ∧
                (σ i').val = b + (c.val - b) := by
              rintro ⟨i', hi'nA, hji, _⟩
              exact hi'nA (Fin.succAbove_right_injective hji ▸ hi)
            rw [if_neg (fun h => hne_e.symm h.1), if_neg (fun h => hnex h.2)]
        · have hni : ¬ rowInc e.2 (j₀.succAbove i) := hAc_not_w i (Finset.mem_compl.mpr hi)
          dsimp only [Upoly]
          rw [if_neg hni, MvPolynomial.eval_X]
          dsimp only [spec, specIdx]
          rw [Equiv.symm_apply_apply]
          have hbc : b + (c.val - b) = c.val := by omega
          by_cases hsc : σ i = c
          · have hex : ∃ i' : Fin (2 * b), i' ∉ Arows ∧ j₀.succAbove i' = j₀.succAbove i ∧
                (σ i').val = b + (c.val - b) := ⟨i, hi, rfl, by rw [hbc]; exact congrArg Fin.val hsc⟩
            rw [if_neg (fun h => hne_e.symm h.1), if_pos ⟨rfl, hex⟩, if_pos hsc]
          · have hnex : ¬ ∃ i' : Fin (2 * b), i' ∉ Arows ∧ j₀.succAbove i' = j₀.succAbove i ∧
                (σ i').val = b + (c.val - b) := by
              rintro ⟨i', _, hji, hval⟩
              have hi' : i' = i := Fin.succAbove_right_injective hji
              subst hi'
              rw [hbc] at hval
              exact hsc (Fin.ext hval)
            rw [if_neg (fun h => hne_e.symm h.1), if_neg (fun h => hnex h.2), if_neg hsc]
    intro hdet0
    have h1 : MvPolynomial.eval spec (edgeMatrix Upoly e j₀).det = 0 := by rw [hdet0, map_zero]
    rw [RingHom.map_det] at h1
    change ((edgeMatrix Upoly e j₀).map (MvPolynomial.eval spec)).det = 0 at h1
    rw [heval_mat, Matrix.det_permute, Matrix.det_one, mul_one] at h1
    have hunit : IsUnit ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := Units.isUnit _
    exact hunit.ne_zero h1
  -- Multiply all edge determinants and evaluate at an integer point
  let Pall : MvPolynomial (Fin (Fintype.card Idx)) ℤ :=
    ∏ e : G.E, (edgeMatrix Upoly e.1 (ρ ⟨_, G.hE_in_Sgood e.1 e.2⟩)).det
  have hPall : Pall ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun e _ => hdet_ne e.1 e.2 (G.hE_in_Sgood e.1 e.2)
  obtain ⟨x, hx⟩ := mvpoly_exists_eval_ne_zero Pall hPall
  let U : G.V → Matrix (Fin d) (Fin b) ℤ := fun v => (Upoly v).map (MvPolynomial.eval x)
  refine ⟨ρ, U, ?_, ?_⟩
  · intro e he hs
    constructor <;> intro c
    · have hinc : rowInc e.1 (ρ ⟨_, hs⟩) := ⟨e, he, Or.inl rfl, hs, rfl⟩
      change MvPolynomial.eval x (Upoly e.1 (ρ ⟨_, hs⟩) c) = 0
      dsimp only [Upoly]
      rw [if_pos hinc, map_zero]
    · have hinc : rowInc e.2 (ρ ⟨_, hs⟩) := ⟨e, he, Or.inr rfl, hs, rfl⟩
      change MvPolynomial.eval x (Upoly e.2 (ρ ⟨_, hs⟩) c) = 0
      dsimp only [Upoly]
      rw [if_pos hinc, map_zero]
  · intro e he hs
    have hne_factor : MvPolynomial.eval x (edgeMatrix Upoly e (ρ ⟨_, hs⟩)).det ≠ 0 := by
      intro hz
      apply hx
      dsimp only [Pall]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨e, he⟩ : G.E)) hz
    have heq : (edgeMatrix U e (ρ ⟨_, hs⟩)).det =
        MvPolynomial.eval x (edgeMatrix Upoly e (ρ ⟨_, hs⟩)).det := by
      rw [RingHom.map_det]
      change (edgeMatrix U e (ρ ⟨_, hs⟩)).det =
        ((edgeMatrix Upoly e (ρ ⟨_, hs⟩)).map (MvPolynomial.eval x)).det
      rw [edgeMatrix_map]
    rw [heq]
    exact hne_factor

/-- Pairwise coprimality of the shifted arithmetic progression moduli `m j = 1 + (T + j) * D`. -/
lemma shifted_moduli_coprime {d : ℕ} (D T : ℕ) (hD_fact : d.factorial ∣ D) :
    Pairwise fun i j : Fin d => (1 + T * D + i.val * D).Coprime (1 + T * D + j.val * D) := by
  intro i j hij
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hqi : q ∣ 1 + T * D + i.val * D := hq_dvd.trans (Nat.gcd_dvd_left _ _)
  have hqj : q ∣ 1 + T * D + j.val * D := hq_dvd.trans (Nat.gcd_dvd_right _ _)
  have hq_D : q ∣ D := by
    have hdiff : ∃ k : ℕ, 0 < k ∧ k < d ∧ q ∣ k * D := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
        have heq : 1 + T * D + j.val * D = (1 + T * D + i.val * D) + (j.val - i.val) * D := by
          have : i.val * D + (j.val - i.val) * D = j.val * D := by
            rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hlt)]
          omega
        rw [heq] at hqj
        exact (Nat.dvd_add_right hqi).mp hqj
      · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
        have heq : 1 + T * D + i.val * D = (1 + T * D + j.val * D) + (i.val - j.val) * D := by
          have : j.val * D + (i.val - j.val) * D = i.val * D := by
            rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hlt)]
          omega
        rw [heq] at hqi
        exact (Nat.dvd_add_right hqj).mp hqi
    rcases hdiff with ⟨k, hk_pos, hk_lt, hq_kD⟩
    rcases hq_prime.dvd_mul.mp hq_kD with hqk | hqD
    · exact hqk.trans ((Nat.dvd_factorial hk_pos (le_of_lt hk_lt)).trans hD_fact)
    · exact hqD
  have hq_mul : q ∣ (T + i.val) * D := dvd_mul_of_dvd_right hq_D _
  have hqi' : q ∣ 1 + (T + i.val) * D := by
    simpa [add_mul, add_assoc] using hqi
  have hq1 : q ∣ 1 := (Nat.dvd_add_left hq_mul).mp hqi'
  exact hq_prime.not_dvd_one hq1

set_option maxHeartbeats 800000 in
/-- Thickened CRT box surjectivity: for `p = 1 + T * D > C`, every residue tuple
`z : ∀ i, ZMod (m' i)` is hit by `W * u` with `u ∈ [-C, p + C]^(2b)`. -/
lemma thickened_box_surjective {b : ℕ} (W : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ)
    (_hdet : W.det ≠ 0) (j₀ : Fin (2 * b + 1)) (D T : ℕ)
    (hD_fact : (2 * b + 1).factorial ∣ D) (hD_det : W.det ∣ (D : ℤ)) :
    let d := 2 * b + 1
    let p := 1 + T * D
    let m : Fin d → ℕ := fun j => p + j.val * D
    let m' : Fin (2 * b) → ℕ := fun i => m (j₀.succAbove i)
    let J : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
      ((D : ℤ) / W.det) • (W.adjugate * Matrix.diagonal (fun i => ((j₀.succAbove i).val : ℤ)) * W)
    let C := Finset.univ.sup fun i : Fin (2 * b) => ∑ k : Fin (2 * b), Int.natAbs (J i k)
    C < p →
    ∀ z : (∀ i : Fin (2 * b), ZMod (m' i)),
      ∃ u : Fin (2 * b) → ℤ,
        (∀ i, -(C : ℤ) ≤ u i ∧ u i ≤ (p : ℤ) + (C : ℤ)) ∧
        (∀ i, ((W.mulVec u i : ℤ) : ZMod (m' i)) = z i) := by
  intro d p m m' J C hCp z
  -- Step 1: Fundamental lattice identity W * (p • 1 + J) = diag(m') * W
  have hlat : W * ((p : ℤ) • (1 : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ) + J) =
      Matrix.diagonal (fun i => (m' i : ℤ)) * W := by
    have hD_eq : ((D : ℤ) / W.det) * W.det = (D : ℤ) := by
      rw [mul_comm]; exact Int.mul_ediv_cancel' hD_det
    have hWJ : W * J = Matrix.diagonal (fun i => ((j₀.succAbove i).val : ℤ) * (D : ℤ)) * W := by
      dsimp only [J]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul, hD_eq]
      ext i k
      simp only [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
      ring
    have hpW : (p : ℤ) • W = Matrix.diagonal (fun _ : Fin (2 * b) => (p : ℤ)) * W := by
      ext i k; simp [Matrix.diagonal_mul]
    rw [mul_add, Matrix.mul_smul, Matrix.mul_one, hWJ, hpW, ← add_mul]
    congr 1
    ext i k
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, m', m, p]
      push_cast; ring
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hik, add_zero]
  -- Step 2: Find some integer vector u₀ with W * u₀ ≡ z (mod m')
  have hm'_cop : Pairwise fun i₁ i₂ : Fin (2 * b) => (m' i₁).Coprime (m' i₂) := by
    intro i₁ i₂ hne
    exact shifted_moduli_coprime D T hD_fact (fun h => hne (Fin.succAbove_right_injective h))
  have hdet_unit : ∀ i : Fin (2 * b), IsUnit ((W.det : ℤ) : ZMod (m' i)) := by
    intro i
    have hD_cop : D.Coprime (m' i) := by
      have heq : m' i = 1 + (T + (j₀.succAbove i).val) * D := by
        dsimp only [m', m, p]; ring
      rw [heq, Nat.coprime_comm]
      exact (Nat.coprime_add_mul_right_left 1 D (T + (j₀.succAbove i).val)).mpr (Nat.coprime_one_left D)
    have habs_dvd : Int.natAbs W.det ∣ D := Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hD_det)
    have habs_cop : (Int.natAbs W.det).Coprime (m' i) := hD_cop.coprime_dvd_left habs_dvd
    have hu_nat : IsUnit ((Int.natAbs W.det : ℕ) : ZMod (m' i)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr habs_cop
    rcases Int.natAbs_eq W.det with hpos | hneg
    · rw [hpos, Int.cast_natCast]; exact hu_nat
    · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact hu_nat.neg
  have hex_u0 : ∃ u₀ : Fin (2 * b) → ℤ, ∀ i : Fin (2 * b), ((W.mulVec u₀ i : ℤ) : ZMod (m' i)) = z i := by
    let eM := zmodProdEquiv m' hm'_cop
    let v : ∀ i : Fin (2 * b), Fin (2 * b) → ZMod (m' i) := fun i =>
      let invD : ZMod (m' i) := ((hdet_unit i).unit⁻¹ : (ZMod (m' i))ˣ)
      invD • (W.adjugate.map (Int.castRingHom (ZMod (m' i)))).mulVec (fun _ => z i)
    have hv_sol : ∀ i : Fin (2 * b),
        ((W.map (Int.castRingHom (ZMod (m' i)))).mulVec (v i)) i = z i := by
      intro i
      dsimp only [v]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_adjugate]
      have hmap : ((W.det • (1 : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ)).map
          (Int.castRingHom (ZMod (m' i)))) = ((W.det : ℤ) : ZMod (m' i)) • 1 := by
        ext r s
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        by_cases hrs : r = s
        · subst hrs; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hrs]
      rw [hmap, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hinv : (((hdet_unit i).unit⁻¹ : (ZMod (m' i))ˣ) : ZMod (m' i)) *
          ((W.det : ℤ) : ZMod (m' i)) = 1 := by
        calc (((hdet_unit i).unit⁻¹ : (ZMod (m' i))ˣ) : ZMod (m' i)) *
              ((W.det : ℤ) : ZMod (m' i))
            = (((hdet_unit i).unit⁻¹ : (ZMod (m' i))ˣ) : ZMod (m' i)) *
              (((hdet_unit i).unit : (ZMod (m' i))ˣ) : ZMod (m' i)) :=
              congrArg _ (hdet_unit i).unit_spec.symm
          _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hinv, one_mul]
    let u₀ : Fin (2 * b) → ℤ := fun k => ((eM.symm (fun i => v i k)).val : ℤ)
    refine ⟨u₀, fun i => ?_⟩
    have hu₀_cast : ∀ k : Fin (2 * b), (u₀ k : ZMod (m' i)) = v i k := by
      intro k
      dsimp only [u₀]
      rw [Int.cast_natCast, ← zmodProdEquiv_natCast m' hm'_cop _ i]
      have hprod_pos : 0 < ∏ j : Fin (2 * b), m' j :=
        Finset.prod_pos fun j _ => by dsimp only [m', m, p]; omega
      have : NeZero (∏ j : Fin (2 * b), m' j) := ⟨Nat.ne_of_gt hprod_pos⟩
      rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
    have hmv : ((W.mulVec u₀ i : ℤ) : ZMod (m' i)) =
        ((W.map (Int.castRingHom (ZMod (m' i)))).mulVec (v i)) i := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply,
        Int.coe_castRingHom, hu₀_cast]
    rw [hmv, hv_sol i]
  obtain ⟨u₀, hu₀⟩ := hex_u0
  -- Step 3: Invertibility of M_R = p • 1 + J over ℝ by strict diagonal dominance (C < p)
  let M_R : Matrix (Fin (2 * b)) (Fin (2 * b)) ℝ :=
    ((p : ℤ) • (1 : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ) + J).map (Int.cast : ℤ → ℝ)
  have hM_inj : Function.Injective M_R.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hex_nz : ∃ i : Fin (2 * b), x i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hne_univ : (Finset.univ : Finset (Fin (2 * b))).Nonempty := by
      rcases hex_nz with ⟨i, _⟩; exact ⟨i, Finset.mem_univ i⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) hne_univ
    have hpos_x : 0 < |x i₀| := by
      rcases hex_nz with ⟨i, hi⟩
      exact lt_of_lt_of_le (abs_pos.mpr hi) (hi₀_max i (Finset.mem_univ i))
    have hrow0 : M_R.mulVec x i₀ = 0 := congr_fun hx i₀
    have hrow_eq : (p : ℝ) * x i₀ = -(∑ k : Fin (2 * b), (J i₀ k : ℝ) * x k) := by
      have h1 : M_R.mulVec x i₀ = (p : ℝ) * x i₀ + ∑ k : Fin (2 * b), (J i₀ k : ℝ) * x k := by
        simp only [M_R, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
          Int.cast_natCast, add_mul, Finset.sum_add_distrib]
        congr 1
        simp [mul_ite]
      linarith
    have hbound : (p : ℝ) * |x i₀| ≤ (C : ℝ) * |x i₀| := by
      have h1 : (p : ℝ) * |x i₀| = |(p : ℝ) * x i₀| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
      rw [h1, hrow_eq, abs_neg]
      calc |∑ k : Fin (2 * b), (J i₀ k : ℝ) * x k|
          ≤ ∑ k : Fin (2 * b), |(J i₀ k : ℝ) * x k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin (2 * b), ((Int.natAbs (J i₀ k) : ℕ) : ℝ) * |x k| := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        _ ≤ ∑ k : Fin (2 * b), ((Int.natAbs (J i₀ k) : ℕ) : ℝ) * |x i₀| := by
            refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hi₀_max k (Finset.mem_univ k)) (Nat.cast_nonneg _)
        _ = ((∑ k : Fin (2 * b), Int.natAbs (J i₀ k) : ℕ) : ℝ) * |x i₀| := by
            rw [← Finset.sum_mul, Nat.cast_sum]
        _ ≤ (C : ℝ) * |x i₀| := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hpos_x)
            exact_mod_cast Finset.le_sup (f := fun i : Fin (2 * b) =>
              ∑ k : Fin (2 * b), Int.natAbs (J i k)) (Finset.mem_univ i₀)
    have hCp_r : (C : ℝ) < (p : ℝ) := by exact_mod_cast hCp
    nlinarith
  have hM_surj : Function.Surjective M_R.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hM_inj
  obtain ⟨y, hy⟩ := hM_surj (fun i => (u₀ i : ℝ))
  -- Step 4: Reduce u₀ modulo the lattice (p • 1 + J) ℤ^(2b) using floor(y)
  let q₀ : Fin (2 * b) → ℤ := fun i => ⌊y i⌋
  let r : Fin (2 * b) → ℝ := fun i => y i - (q₀ i : ℝ)
  let u : Fin (2 * b) → ℤ := u₀ - ((p : ℤ) • (1 : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ) + J).mulVec q₀
  refine ⟨u, ?_, ?_⟩
  · -- Coordinate bounds -C ≤ u i ≤ p + C
    intro i
    have hr0 : ∀ k, 0 ≤ r k := fun k => sub_nonneg.mpr (Int.floor_le (y k))
    have hr1 : ∀ k, r k < 1 := fun k => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y k))
    have hu_r : (u i : ℝ) = (p : ℝ) * r i + ∑ k : Fin (2 * b), (J i k : ℝ) * r k := by
      have h1 : (u i : ℝ) = (u₀ i : ℝ) - M_R.mulVec (fun k => (q₀ k : ℝ)) i := by
        simp only [u, Pi.sub_apply, Int.cast_sub, M_R, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Int.cast_sum, Int.cast_mul]
      have h2 : (u₀ i : ℝ) = M_R.mulVec y i := (congr_fun hy i).symm
      rw [h1, h2]
      have h3 : M_R.mulVec y i - M_R.mulVec (fun k => (q₀ k : ℝ)) i = M_R.mulVec r i := by
        simp only [Matrix.mulVec, dotProduct, r, mul_sub, Finset.sum_sub_distrib]
      rw [h3]
      simp only [M_R, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, add_mul, Finset.sum_add_distrib]
      congr 1
      simp [mul_ite]
    have hJ_abs : |∑ k : Fin (2 * b), (J i k : ℝ) * r k| ≤ (C : ℝ) := by
      calc |∑ k : Fin (2 * b), (J i k : ℝ) * r k|
          ≤ ∑ k : Fin (2 * b), |(J i k : ℝ) * r k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (2 * b), ((Int.natAbs (J i k) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, abs_of_nonneg (hr0 k)]
            exact mul_le_of_le_one_right (Nat.cast_nonneg _) (le_of_lt (hr1 k))
        _ = ((∑ k : Fin (2 * b), Int.natAbs (J i k) : ℕ) : ℝ) := (Nat.cast_sum ..).symm
        _ ≤ (C : ℝ) := by
            exact_mod_cast Finset.le_sup (f := fun i' : Fin (2 * b) =>
              ∑ k : Fin (2 * b), Int.natAbs (J i' k)) (Finset.mem_univ i)
    obtain ⟨hJ_lo, hJ_hi⟩ := abs_le.mp hJ_abs
    have hp_lo : (0 : ℝ) ≤ (p : ℝ) * r i := mul_nonneg (Nat.cast_nonneg p) (hr0 i)
    have hp_hi : (p : ℝ) * r i ≤ (p : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg p) (le_of_lt (hr1 i))
    have hlo_r : (-(C : ℤ) : ℝ) ≤ (u i : ℝ) := by push_cast; linarith
    have hhi_r : (u i : ℝ) ≤ ((p : ℤ) + (C : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩
  · -- Congruence W * u ≡ z (mod m')
    intro i
    have hWu : W.mulVec u i = W.mulVec u₀ i - (m' i : ℤ) * W.mulVec q₀ i := by
      dsimp only [u]
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, hlat,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    rw [hWu, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
    exact hu₀ i

end LiftingAlgebra

/- Section 6: Cyclic Lifting, Shared Long-Digit Repair, and Proof of Green 33 -/

section FinalAssembly

/-- Arithmetic bound for the shared long-digit repair set size `L + k * (P / L + 1)`
with `L = Nat.sqrt (k * P) + 1`. -/
private lemma repair_card_real_bound (k P : ℕ) (hk : 0 < k) (hP : 0 < P) :
    let L := Nat.sqrt (k * P) + 1
    ((L + k * (P / L + 1) : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) * (P : ℝ)) + (k : ℝ) + 1 := by
  intro L
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hcast : ((L + k * (P / L + 1) : ℕ) : ℝ) =
      (L : ℝ) + (k : ℝ) * ((P / L : ℕ) : ℝ) + (k : ℝ) := by push_cast; ring
  rw [hcast]
  have hL_le : (L : ℝ) ≤ Real.sqrt ((k : ℝ) * (P : ℝ)) + 1 := by
    have hsq : ((Nat.sqrt (k * P) : ℕ) : ℝ) ≤ Real.sqrt ((k : ℝ) * (P : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le (k * P)
    have hL_r : (L : ℝ) = ((Nat.sqrt (k * P) : ℕ) : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    linarith only [hsq, hL_r]
  have hL_ge : Real.sqrt ((k : ℝ) * (P : ℝ)) < (L : ℝ) := by
    rw [Real.sqrt_lt' hLpos, sq]
    exact_mod_cast Nat.lt_succ_sqrt (k * P)
  have hdiv_le : (k : ℝ) * ((P / L : ℕ) : ℝ) ≤ Real.sqrt ((k : ℝ) * (P : ℝ)) := by
    have hmul_le : (L : ℝ) * ((P / L : ℕ) : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast Nat.mul_div_le P L
    have hmul_k : (L : ℝ) * ((k : ℝ) * ((P / L : ℕ) : ℝ)) ≤ (k : ℝ) * (P : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hmul_le (Nat.cast_nonneg (α := ℝ) k)
      linarith only [h1]
    have hsq_pos : 0 < Real.sqrt ((k : ℝ) * (P : ℝ)) := by
      refine Real.sqrt_pos.mpr ?_
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hP_r : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
      positivity
    have hsq_eq : Real.sqrt ((k : ℝ) * (P : ℝ)) * Real.sqrt ((k : ℝ) * (P : ℝ)) = (k : ℝ) * (P : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hnn : (0 : ℝ) ≤ (k : ℝ) * ((P / L : ℕ) : ℝ) := by positivity
    nlinarith only [hmul_k, hL_ge, hsq_pos, hsq_eq, hnn]
  linarith only [hL_le, hdiv_le]

set_option maxHeartbeats 800000 in
/-- Given `GoodGraph Q`, construct lifting parameters `b, D, C` such that for every `T ≥ 1`
with `p = 1 + T * D > C`, there is a cyclic additive basis `A ⊆ ZMod (Q * P)` of controlled size. -/
lemma cyclic_lift_and_repair {Q : ℕ} (hQ : 0 < Q) (G : GoodGraph Q) :
    ∃ (b D C : ℕ),
      0 < D ∧
      ∀ T : ℕ, 1 ≤ T → C < 1 + T * D →
        let d := 2 * b + 1
        let p := 1 + T * D
        let P := ∏ j : Fin d, (p + j.val * D)
        0 < P ∧ p ^ d ≤ P ∧
        ∃ A : Finset (ZMod (Q * P)),
          (∀ z : ZMod (Q * P), z ∈ A + A) ∧
          (A.card : ℝ) ≤
            (Fintype.card G.V : ℝ) *
              ((Nat.sqrt ((p + (d - 1) * D) / G.g) + 2 : ℕ) : ℝ) *
              ((p + 2 * C + 1 : ℕ) : ℝ) ^ b +
            2 * Real.sqrt (((Q - G.Sgood.card : ℕ) : ℝ) * (P : ℝ)) +
            ((Q - G.Sgood.card : ℕ) : ℝ) + 1 := by
  classical
  have : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  let b := max G.Sgood.card (Fintype.card G.V) + 1
  let d := 2 * b + 1
  obtain ⟨ρ, U, hU_zero, hU_det⟩ := exists_lifting_matrices G
  change ∀ e ∈ G.E, ∀ hs : G.mark e.1 + G.mark e.2 ∈ G.Sgood,
    (∀ c : Fin b, U e.1 (ρ ⟨_, hs⟩) c = 0) ∧ (∀ c : Fin b, U e.2 (ρ ⟨_, hs⟩) c = 0) at hU_zero
  change ∀ e ∈ G.E, ∀ hs : G.mark e.1 + G.mark e.2 ∈ G.Sgood,
    (edgeMatrix U e (ρ ⟨_, hs⟩)).det ≠ 0 at hU_det
  let D : ℕ := Q * d.factorial * ∏ e : G.E, Int.natAbs (edgeMatrix U e.1 (ρ ⟨_, G.hE_in_Sgood e.1 e.2⟩)).det
  have hD_pos : 0 < D := by
    refine Nat.mul_pos (Nat.mul_pos hQ (Nat.factorial_pos d)) ?_
    refine Finset.prod_pos fun e _ => Int.natAbs_pos.mpr (hU_det e.1 e.2 (G.hE_in_Sgood e.1 e.2))
  have hD_Q : Q ∣ D := ⟨d.factorial * ∏ e : G.E, Int.natAbs (edgeMatrix U e.1 (ρ ⟨_, G.hE_in_Sgood e.1 e.2⟩)).det, by dsimp only [D]; ring⟩
  have hD_fact : d.factorial ∣ D := ⟨Q * ∏ e : G.E, Int.natAbs (edgeMatrix U e.1 (ρ ⟨_, G.hE_in_Sgood e.1 e.2⟩)).det, by dsimp only [D]; ring⟩
  have hD_det : ∀ e : G.E,
      (edgeMatrix U e.1 (ρ ⟨_, G.hE_in_Sgood e.1 e.2⟩)).det ∣ (D : ℤ) := by
    intro e
    have h1 : Int.natAbs (edgeMatrix U e.1 (ρ ⟨_, G.hE_in_Sgood e.1 e.2⟩)).det ∣ D := by
      dsimp only [D]
      exact (Finset.dvd_prod_of_mem
        (fun e' : G.E => Int.natAbs (edgeMatrix U e'.1 (ρ ⟨_, G.hE_in_Sgood e'.1 e'.2⟩)).det)
        (Finset.mem_univ e)).trans (dvd_mul_left _ _)
    exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr h1)
  -- Uniform thickening constant C over all edges e ∈ G.E
  let Jof : G.E → Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ := fun e =>
    let j₀ := ρ ⟨_, G.hE_in_Sgood e.1 e.2⟩
    let W := edgeMatrix U e.1 j₀
    ((D : ℤ) / W.det) • (W.adjugate * Matrix.diagonal (fun i => ((j₀.succAbove i).val : ℤ)) * W)
  let C_edge : G.E → ℕ := fun e =>
    Finset.univ.sup fun i : Fin (2 * b) => ∑ k : Fin (2 * b), Int.natAbs (Jof e i k)
  let C : ℕ := Finset.univ.sup C_edge
  refine ⟨b, D, C, hD_pos, fun T _hT hCp => ?_⟩
  set p := 1 + T * D
  let m : Fin d → ℕ := fun j => p + j.val * D
  set P := ∏ j : Fin d, m j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => by dsimp only [m, p]; omega
  have hP_ge : p ^ d ≤ P := by
    calc p ^ d = ∏ _j : Fin d, p := by simp
      _ ≤ ∏ j : Fin d, m j := Finset.prod_le_prod' fun j _ => by dsimp only [m]; omega
  have hm_cop : Pairwise fun i j : Fin d => (m i).Coprime (m j) :=
    shifted_moduli_coprime D T hD_fact
  have hQP_cop : Q.Coprime P := by
    refine Nat.Coprime.prod_right fun j _ => ?_
    have hD_cop : D.Coprime (m j) := by
      have heq : m j = 1 + (T + j.val) * D := by dsimp only [m, p]; ring
      rw [heq, Nat.coprime_comm]
      exact (Nat.coprime_add_mul_right_left 1 D (T + j.val)).mpr (Nat.coprime_one_left D)
    exact hD_cop.coprime_dvd_left hD_Q
  refine ⟨hP_pos, hP_ge, ?_⟩
  have : NeZero P := ⟨Nat.ne_of_gt hP_pos⟩
  have : NeZero (Q * P) := ⟨Nat.ne_of_gt (Nat.mul_pos hQ hP_pos)⟩
  let eQP : ZMod (Q * P) ≃+* ZMod Q × ZMod P := ZMod.chineseRemainder hQP_cop
  let eP : ZMod P ≃+* (∀ j : Fin d, ZMod (m j)) := zmodProdEquiv m hm_cop
  let eAll : ZMod (Q * P) ≃+* ZMod Q × (∀ j : Fin d, ZMod (m j)) :=
    eQP.trans (RingEquiv.prodCongr (RingEquiv.refl _) eP)
  -- Slot digit bound H
  set H : ℕ := Nat.sqrt ((p + (d - 1) * D) / G.g) + 2
  have hH_pos : 0 < H := by omega
  have hm_lt_gH2 : ∀ j : Fin d, m j < G.g * H ^ 2 := by
    intro j
    have hj : m j ≤ p + (d - 1) * D :=
      Nat.add_le_add_left (Nat.mul_le_mul_right D (by have := j.isLt; omega)) p
    set q₀ := (p + (d - 1) * D) / G.g
    set s₀ := Nat.sqrt q₀
    have hlt1 : q₀ < (s₀ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt q₀
    have hdm : G.g * q₀ + (p + (d - 1) * D) % G.g = p + (d - 1) * D := Nat.div_add_mod _ _
    have hmod : (p + (d - 1) * D) % G.g < G.g := Nat.mod_lt _ G.hg_pos
    have hsq : (s₀ + 1) ^ 2 + 1 ≤ (s₀ + 2) ^ 2 := by ring_nf; omega
    have h1 : p + (d - 1) * D < G.g * (q₀ + 1) := by
      rw [mul_add, mul_one]; omega
    have h2 : q₀ + 1 ≤ (s₀ + 1) ^ 2 := hlt1
    have h3 : G.g * (q₀ + 1) ≤ G.g * (s₀ + 2) ^ 2 :=
      Nat.mul_le_mul_left G.g (le_trans h2 (le_trans (Nat.le_add_right _ 1) hsq))
    have hH_eq : H = s₀ + 2 := rfl
    rw [hH_eq]
    exact lt_of_le_of_lt hj (lt_of_lt_of_le h1 h3)
  -- Assign each good residue's g edges bijectively to Fin G.g
  let edgeSlot : ∀ (s : G.Sgood), Fin G.g ≃ { e : G.V × G.V // e ∈ G.E.filter fun e => G.mark e.1 + G.mark e.2 = s.1 } :=
    fun s => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, G.hmult s.1 s.2])).symm
  -- Offset function O v r j : ℤ
  let O : G.V → Fin H → Fin d → ℤ := fun v r j =>
    if h : ∃ (s : G.Sgood) (l : Fin G.g), ρ s = j ∧ (edgeSlot s l).1.1 = v then
      (r.val : ℤ)
    else if h2 : ∃ (s : G.Sgood) (l : Fin G.g), ρ s = j ∧ (edgeSlot s l).1.2 = v then
      let s := Classical.choose h2
      let l := Classical.choose (Classical.choose_spec h2)
      ((l.val * H ^ 2 + H * r.val : ℕ) : ℤ)
    else 0
  have hO_left : ∀ (s : G.Sgood) (l : Fin G.g) (r : Fin H),
      O (edgeSlot s l).1.1 r (ρ s) = (r.val : ℤ) := by
    intro s l r
    dsimp only [O]
    rw [dif_pos ⟨s, l, rfl, rfl⟩]
  have hO_right : ∀ (s : G.Sgood) (l : Fin G.g) (r : Fin H),
      O (edgeSlot s l).1.2 r (ρ s) = ((l.val * H ^ 2 + H * r.val : ℕ) : ℤ) := by
    intro s l r
    set e := (edgeSlot s l).1
    have he_mem : e ∈ G.E := (Finset.mem_filter.mp (edgeSlot s l).2).1
    have he_sum : G.mark e.1 + G.mark e.2 = s.1 := (Finset.mem_filter.mp (edgeSlot s l).2).2
    have hnot1 : ¬ ∃ (s' : G.Sgood) (l' : Fin G.g), ρ s' = ρ s ∧ (edgeSlot s' l').1.1 = e.2 := by
      rintro ⟨s', l', hρ, heq⟩
      have hs' : s' = s := ρ.injective hρ
      subst hs'
      set e' := (edgeSlot s' l').1
      have he'_mem : e' ∈ G.E := (Finset.mem_filter.mp (edgeSlot s' l').2).1
      have he'_sum : G.mark e'.1 + G.mark e'.2 = s'.1 := (Finset.mem_filter.mp (edgeSlot s' l').2).2
      have hsame := G.hmatch e he_mem e' he'_mem (he_sum.trans he'_sum.symm) (Or.inr (Or.inr (Or.inl heq.symm)))
      exact G.hE_ne e he_mem ((congrArg Prod.fst hsame).trans heq)
    have hex2 : ∃ (s' : G.Sgood) (l' : Fin G.g), ρ s' = ρ s ∧ (edgeSlot s' l').1.2 = e.2 :=
      ⟨s, l, rfl, rfl⟩
    dsimp only [O]
    rw [dif_neg hnot1, dif_pos hex2]
    set s' := Classical.choose hex2
    set l' := Classical.choose (Classical.choose_spec hex2)
    obtain ⟨hρ, heq⟩ := Classical.choose_spec (Classical.choose_spec hex2)
    have hs' : s' = s := ρ.injective hρ
    have hl' : l' = l := by
      set e' := (edgeSlot s' l').1
      have he'_mem : e' ∈ G.E := (Finset.mem_filter.mp (edgeSlot s' l').2).1
      have he'_sum : G.mark e'.1 + G.mark e'.2 = s.1 :=
        (Finset.mem_filter.mp (edgeSlot s' l').2).2.trans (congrArg Subtype.val hs')
      have hsame : e' = e := G.hmatch e' he'_mem e he_mem (he'_sum.trans he_sum.symm) (Or.inr (Or.inr (Or.inr heq)))
      have hslot_eq : (edgeSlot s l').1 = (edgeSlot s l).1 := by
        calc (edgeSlot s l').1 = (edgeSlot s' l').1 := by rw [hs']
          _ = e := hsame
          _ = (edgeSlot s l).1 := rfl
      exact (edgeSlot s).injective (Subtype.ext hslot_eq)
    rw [hl']
  -- Build A_main in ZMod Q × (∀ j, ZMod (m j))
  let Box : Finset ℤ := Finset.Icc (-(C : ℤ)) ((p : ℤ) + (C : ℤ))
  have hBox_card : Box.card = p + 2 * C + 1 := by
    rw [Int.card_Icc]; omega
  let BoxVec : Finset (Fin b → ℤ) := Fintype.piFinset fun _ => Box
  have hBoxVec_card : BoxVec.card = (p + 2 * C + 1) ^ b := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hBox_card]
  let mkMain : (G.V × Fin H × (Fin b → ℤ)) → ZMod Q × (∀ j : Fin d, ZMod (m j)) :=
    fun ⟨v, r, X⟩ => (G.mark v, fun j => (((U v).mulVec X j + O v r j : ℤ) : ZMod (m j)))
  let Amain_prod : Finset (ZMod Q × (∀ j : Fin d, ZMod (m j))) :=
    ((Finset.univ : Finset G.V) ×ˢ ((Finset.univ : Finset (Fin H)) ×ˢ BoxVec)).image mkMain
  have hAmain_card : Amain_prod.card ≤ Fintype.card G.V * H * (p + 2 * C + 1) ^ b := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, hBoxVec_card]
    rw [mul_assoc]
  -- Coverage of every (s, y) with s ∈ G.Sgood by Amain_prod + Amain_prod
  have hmain_cov : ∀ (s : ZMod Q) (y : ∀ j : Fin d, ZMod (m j)), s ∈ G.Sgood →
      (s, y) ∈ Amain_prod + Amain_prod := by
    intro s y hs
    let s' : G.Sgood := ⟨s, hs⟩
    let j₀ : Fin d := ρ s'
    have hm0_pos : 0 < m j₀ := by dsimp only [m, p]; omega
    have : NeZero (m j₀) := ⟨Nat.ne_of_gt hm0_pos⟩
    set y₀ : ℕ := (y j₀).val
    have hy₀_lt : y₀ < G.g * H ^ 2 := lt_trans (ZMod.val_lt (y j₀)) (hm_lt_gH2 j₀)
    have hH2_pos : 0 < H ^ 2 := by positivity
    let l : Fin G.g := ⟨y₀ / H ^ 2, (Nat.div_lt_iff_lt_mul hH2_pos).mpr hy₀_lt⟩
    let rw_d : Fin H := ⟨(y₀ % H ^ 2) / H, (Nat.div_lt_iff_lt_mul hH_pos).mpr (by
      simpa [sq] using Nat.mod_lt y₀ hH2_pos)⟩
    let rv_d : Fin H := ⟨y₀ % H, Nat.mod_lt y₀ hH_pos⟩
    have hy₀_decomp : l.val * H ^ 2 + H * rw_d.val + rv_d.val = y₀ := by
      dsimp only [l, rw_d, rv_d]
      have h1 : H * ((y₀ % H ^ 2) / H) + (y₀ % H ^ 2) % H = y₀ % H ^ 2 := Nat.div_add_mod _ H
      have hmodH : (y₀ % H ^ 2) % H = y₀ % H := by
        rw [sq]; exact Nat.mod_mul_left_mod y₀ H H
      have h2 : H ^ 2 * (y₀ / H ^ 2) + y₀ % H ^ 2 = y₀ := Nat.div_add_mod y₀ (H ^ 2)
      linarith
    set eSub := edgeSlot s' l
    set e := eSub.1
    have he_mem : e ∈ G.E := (Finset.mem_filter.mp eSub.2).1
    have he_sum : G.mark e.1 + G.mark e.2 = s := (Finset.mem_filter.mp eSub.2).2
    let eG : G.E := ⟨e, he_mem⟩
    have hj₀_eq : ρ ⟨G.mark e.1 + G.mark e.2, G.hE_in_Sgood e he_mem⟩ = j₀ :=
      congrArg ρ (Subtype.ext he_sum)
    let W := edgeMatrix U e j₀
    have hW_det : W.det ≠ 0 := by
      have := hU_det e he_mem (G.hE_in_Sgood e he_mem)
      rwa [hj₀_eq] at this
    have hW_dvd : W.det ∣ (D : ℤ) := by
      have := hD_det eG
      rwa [hj₀_eq] at this
    have hCe_le : C_edge eG ≤ C := Finset.le_sup (Finset.mem_univ eG)
    have hCe_eq : Finset.univ.sup (fun i : Fin (2 * b) => ∑ k : Fin (2 * b), Int.natAbs
        ((((D : ℤ) / W.det) • (W.adjugate * Matrix.diagonal (fun i => ((j₀.succAbove i).val : ℤ)) * W)) i k)) =
        C_edge eG := by
      dsimp only [C_edge, Jof, eG, W]
      rw [hj₀_eq]
    have hCe_lt : Finset.univ.sup (fun i : Fin (2 * b) => ∑ k : Fin (2 * b), Int.natAbs
        ((((D : ℤ) / W.det) • (W.adjugate * Matrix.diagonal (fun i => ((j₀.succAbove i).val : ℤ)) * W)) i k)) < p :=
      lt_of_le_of_lt (hCe_eq.le.trans hCe_le) hCp
    let zTgt : ∀ i : Fin (2 * b), ZMod (m (j₀.succAbove i)) := fun i =>
      y (j₀.succAbove i) - ((O e.1 rv_d (j₀.succAbove i) + O e.2 rw_d (j₀.succAbove i) : ℤ) :
        ZMod (m (j₀.succAbove i)))
    obtain ⟨u, hu_box, hu_cong⟩ := thickened_box_surjective W hW_det j₀ D T hD_fact hW_dvd hCe_lt zTgt
    let Xv : Fin b → ℤ := fun c => u ⟨c.val, by omega⟩
    let Xw : Fin b → ℤ := fun c => u ⟨b + c.val, by omega⟩
    have hXv_mem : Xv ∈ BoxVec := by
      refine Fintype.mem_piFinset.mpr fun c => Finset.mem_Icc.mpr ?_
      have hb1 := hu_box ⟨c.val, by omega⟩
      have hle : (C_edge eG : ℤ) ≤ (C : ℤ) := by exact_mod_cast hCe_le
      rw [hCe_eq] at hb1
      exact ⟨by linarith, by linarith⟩
    have hXw_mem : Xw ∈ BoxVec := by
      refine Fintype.mem_piFinset.mpr fun c => Finset.mem_Icc.mpr ?_
      have hb1 := hu_box ⟨b + c.val, by omega⟩
      have hle : (C_edge eG : ℤ) ≤ (C : ℤ) := by exact_mod_cast hCe_le
      rw [hCe_eq] at hb1
      exact ⟨by linarith, by linarith⟩
    have hW_split : ∀ i : Fin (2 * b),
        W.mulVec u i = (U e.1).mulVec Xv (j₀.succAbove i) + (U e.2).mulVec Xw (j₀.succAbove i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, W, edgeMatrix, Xv, Xw]
      have hsplit : ∑ k : Fin (2 * b),
          (if hk : k.val < b then U e.1 (j₀.succAbove i) ⟨k.val, hk⟩
           else U e.2 (j₀.succAbove i) ⟨k.val - b, by omega⟩) * u k =
          (∑ c : Fin b, U e.1 (j₀.succAbove i) c * u ⟨c.val, by omega⟩) +
          (∑ c : Fin b, U e.2 (j₀.succAbove i) c * u ⟨b + c.val, by omega⟩) := by
        let S1 : Finset (Fin (2 * b)) := Finset.univ.filter fun k => k.val < b
        let S2 : Finset (Fin (2 * b)) := Finset.univ.filter fun k => ¬ k.val < b
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro k h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hun : S1 ∪ S2 = Finset.univ := by
          ext k; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, iff_true]
          exact lt_or_ge k.val b
        rw [← hun, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ c _ h; exact Fin.ext (congrArg (fun x : Fin b => x.val) h)
          · intro c _; exact ⟨⟨c.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩, rfl⟩
          · intro k hk; simp [(Finset.mem_filter.mp hk).2]
        · refine Finset.sum_bij (fun k hk => ⟨k.val - b, by have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha c hc h
            have ha' := (Finset.mem_filter.mp ha).2
            have hc' := (Finset.mem_filter.mp hc).2
            have hv : a.val - b = c.val - b := congrArg (fun x : Fin b => x.val) h
            exact Fin.ext (by omega)
          · intro c _
            refine ⟨⟨b + c.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            ext; simp
          · intro k hk
            have hk' := (Finset.mem_filter.mp hk).2
            rw [dif_neg hk']
            congr 2; ext; exact (Nat.add_sub_of_le (le_of_not_gt hk')).symm
      exact hsplit
    refine Finset.mem_add.mpr ⟨mkMain (e.1, rv_d, Xv),
      Finset.mem_image.mpr ⟨(e.1, rv_d, Xv), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hXv_mem⟩⟩, rfl⟩,
      mkMain (e.2, rw_d, Xw),
      Finset.mem_image.mpr ⟨(e.2, rw_d, Xw), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hXw_mem⟩⟩, rfl⟩, ?_⟩
    refine Prod.ext he_sum (funext fun j => ?_)
    dsimp only [mkMain, Prod.snd_add, Pi.add_apply]
    by_cases hj : j = j₀
    · subst hj
      have hU1 : (U e.1).mulVec Xv j₀ = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        have h0 := (hU_zero e he_mem (G.hE_in_Sgood e he_mem)).1
        rw [hj₀_eq] at h0
        simp [h0]
      have hU2 : (U e.2).mulVec Xw j₀ = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        have h0 := (hU_zero e he_mem (G.hE_in_Sgood e he_mem)).2
        rw [hj₀_eq] at h0
        simp [h0]
      rw [hU1, hU2, zero_add, zero_add, hO_left s' l rv_d, hO_right s' l rw_d]
      rw [← Int.cast_add, ← Nat.cast_add, add_comm rv_d.val, hy₀_decomp, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      have hc := hu_cong i
      rw [hW_split i] at hc
      dsimp only [zTgt] at hc
      have h1 : (((U e.1).mulVec Xv (j₀.succAbove i) + O e.1 rv_d (j₀.succAbove i) : ℤ) :
            ZMod (m (j₀.succAbove i))) +
          (((U e.2).mulVec Xw (j₀.succAbove i) + O e.2 rw_d (j₀.succAbove i) : ℤ) :
            ZMod (m (j₀.succAbove i))) =
          (((U e.1).mulVec Xv (j₀.succAbove i) + (U e.2).mulVec Xw (j₀.succAbove i) : ℤ) :
            ZMod (m (j₀.succAbove i))) +
          ((O e.1 rv_d (j₀.succAbove i) + O e.2 rw_d (j₀.succAbove i) : ℤ) :
            ZMod (m (j₀.succAbove i))) := by
        push_cast; ring
      rw [h1, hc, sub_add_cancel]
  -- Build A_repair in ZMod Q × ZMod P using shared long-digit trick
  let Sbad : Finset (ZMod Q) := Finset.univ \ G.Sgood
  have hSbad_card : Sbad.card = Q - G.Sgood.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  set k := Q - G.Sgood.card
  let Arep_QP : Finset (ZMod Q × ZMod P) :=
    if hk : k = 0 then ∅
    else
      let L := Nat.sqrt (k * P) + 1
      let B₁ : Finset (ZMod Q × ZMod P) := (Finset.range L).image fun r : ℕ => ((0 : ZMod Q), (r : ZMod P))
      let B₂ : Finset (ZMod Q × ZMod P) :=
        (Sbad ×ˢ Finset.range (P / L + 1)).image fun sq : ZMod Q × ℕ => (sq.1, ((sq.2 * L : ℕ) : ZMod P))
      B₁ ∪ B₂
  have hrep_cov : ∀ (s : ZMod Q) (y : ZMod P), s ∉ G.Sgood → (s, y) ∈ Arep_QP + Arep_QP := by
    intro s y hns
    have hs_bad : s ∈ Sbad := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hns⟩
    have hk0 : k ≠ 0 := by
      intro h0
      have : Sbad.card = 0 := hSbad_card.trans h0
      exact Finset.notMem_empty s (Finset.card_eq_zero.mp this ▸ hs_bad)
    dsimp only [Arep_QP]
    rw [dif_neg hk0]
    set L := Nat.sqrt (k * P) + 1
    have hLpos : 0 < L := by omega
    let r : ℕ := y.val % L
    let q : ℕ := y.val / L
    have hr_lt : r < L := Nat.mod_lt y.val hLpos
    have hq_le : q ≤ P / L := Nat.div_le_div_right (le_of_lt (ZMod.val_lt y))
    let B₁ : Finset (ZMod Q × ZMod P) := (Finset.range L).image fun r : ℕ => ((0 : ZMod Q), (r : ZMod P))
    let B₂ : Finset (ZMod Q × ZMod P) :=
      (Sbad ×ˢ Finset.range (P / L + 1)).image fun sq : ZMod Q × ℕ => (sq.1, ((sq.2 * L : ℕ) : ZMod P))
    change (s, y) ∈ (B₁ ∪ B₂) + (B₁ ∪ B₂)
    have h1 : ((0 : ZMod Q), (r : ZMod P)) ∈ B₁ ∪ B₂ :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, rfl⟩)
    have h2 : (s, ((q * L : ℕ) : ZMod P)) ∈ B₁ ∪ B₂ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, q),
        Finset.mem_product.mpr ⟨hs_bad, Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le)⟩, rfl⟩)
    refine Finset.mem_add.mpr ⟨((0 : ZMod Q), (r : ZMod P)), h1, (s, ((q * L : ℕ) : ZMod P)), h2, ?_⟩
    refine Prod.ext (zero_add s) ?_
    change (r : ZMod P) + ((q * L : ℕ) : ZMod P) = y
    rw [← Nat.cast_add, add_comm r, mul_comm q L, Nat.div_add_mod, ZMod.natCast_zmod_val]
  have hrep_card : (Arep_QP.card : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) * (P : ℝ)) + (k : ℝ) + 1 := by
    dsimp only [Arep_QP]
    split_ifs with hk0
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · set L := Nat.sqrt (k * P) + 1
      have h1 : ((Finset.range L).image (fun r : ℕ => ((0 : ZMod Q), (r : ZMod P))) ∪
          (Sbad ×ˢ Finset.range (P / L + 1)).image (fun sq : ZMod Q × ℕ => (sq.1, ((sq.2 * L : ℕ) : ZMod P)))).card ≤
          L + k * (P / L + 1) := by
        refine (Finset.card_union_le _ _).trans ?_
        refine Nat.add_le_add (Finset.card_image_le.trans (by simp)) ?_
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, hSbad_card, Finset.card_range]
      have h1r : (((Finset.range L).image (fun r : ℕ => ((0 : ZMod Q), (r : ZMod P))) ∪
          (Sbad ×ˢ Finset.range (P / L + 1)).image (fun sq : ZMod Q × ℕ => (sq.1, ((sq.2 * L : ℕ) : ZMod P)))).card : ℝ) ≤
          ((L + k * (P / L + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      exact h1r.trans (repair_card_real_bound k P (Nat.pos_of_ne_zero hk0) hP_pos)
  -- Transport Amain_prod and Arep_QP into ZMod (Q * P) and take their union
  let A : Finset (ZMod (Q * P)) := Amain_prod.image eAll.symm ∪ Arep_QP.image eQP.symm
  refine ⟨A, ?_, ?_⟩
  · intro z
    by_cases hs : (eQP z).1 ∈ G.Sgood
    · have hmem := hmain_cov (eAll z).1 (eAll z).2 (by simpa [eAll] using hs)
      rcases Finset.mem_add.mp hmem with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
      refine Finset.mem_add.mpr ⟨eAll.symm u₁,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u₁, hu₁, rfl⟩),
        eAll.symm u₂,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩), ?_⟩
      rw [← map_add, hsum, RingEquiv.symm_apply_apply]
    · have hmem := hrep_cov (eQP z).1 (eQP z).2 hs
      rcases Finset.mem_add.mp hmem with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
      refine Finset.mem_add.mpr ⟨eQP.symm u₁,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₁, hu₁, rfl⟩),
        eQP.symm u₂,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩), ?_⟩
      rw [← map_add, hsum, RingEquiv.symm_apply_apply]
  · have hcard : A.card ≤ Amain_prod.card + Arep_QP.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hcard_r : (A.card : ℝ) ≤ (Amain_prod.card : ℝ) + (Arep_QP.card : ℝ) := by exact_mod_cast hcard
    have hAm_r : (Amain_prod.card : ℝ) ≤
        (Fintype.card G.V : ℝ) * (H : ℝ) * ((p + 2 * C + 1 : ℕ) : ℝ) ^ b := by
      exact_mod_cast hAmain_card
    linarith only [hcard_r, hAm_r, hrep_card]

/-- Unordered-pair lower bound: if `A + A = univ` in `ZMod q`, then `2 * q ≤ |A| * (|A| + 1)`. -/
lemma two_mul_le_card_mul_succ {q : ℕ+} (A : Finset (ZMod q)) (hA : A + A = Finset.univ) :
    2 * (q : ℕ) ≤ A.card * (A.card + 1) := by
  classical
  let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let U := { ab : Fin A.card × Fin A.card // ab.1 ≤ ab.2 }
  let sumFn : U → ZMod q := fun ab => (eA.symm ab.1.1).1 + (eA.symm ab.1.2).1
  have hsurj : Function.Surjective sumFn := by
    intro z
    have hz : z ∈ A + A := by rw [hA]; exact Finset.mem_univ z
    rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
    let i := eA ⟨a, ha⟩
    let j := eA ⟨b, hb⟩
    rcases le_total i j with hij | hji
    · refine ⟨⟨(i, j), hij⟩, ?_⟩
      change (eA.symm i).1 + (eA.symm j).1 = a + b
      dsimp only [i, j]
      rw [eA.symm_apply_apply, eA.symm_apply_apply]
    · refine ⟨⟨(j, i), hji⟩, ?_⟩
      change (eA.symm j).1 + (eA.symm i).1 = a + b
      dsimp only [i, j]
      rw [eA.symm_apply_apply, eA.symm_apply_apply, add_comm]
  have hle : (q : ℕ) ≤ Fintype.card U := by
    have := Fintype.card_le_of_surjective sumFn hsurj
    simpa [ZMod.card] using this
  dsimp only [U] at hle
  have htri := SparseCfg.card_upper_tri A.card
  omega

/-- Elementary real limit helper: for fixed `b, C, D, g > 0` and `δ > 0`, as `T → ∞` the
normalized factor `(H / √(p / g)) * ((p + 2*C + 1) / p)^b` gets below `1 + δ`. -/
lemma exists_large_T_factor (b D C g : ℕ) (hD : 0 < D) (hg : 0 < g)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      let d := 2 * b + 1
      let p := 1 + T * D
      C < p ∧
      ((Nat.sqrt ((p + (d - 1) * D) / g) + 2 : ℕ) : ℝ) * ((p + 2 * C + 1 : ℕ) : ℝ) ^ b ≤
        (1 + δ) * Real.sqrt ((p : ℝ) / (g : ℝ)) * (p : ℝ) ^ b := by
  -- Use (1 + x)^b ≤ 1 + (3^b) * x for 0 ≤ x ≤ 1
  have hpow_lin : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → (1 + x) ^ n ≤ 1 + (3 : ℝ) ^ n * x := by
    intro n x hx0 hx1
    induction n with
    | zero => simp; linarith only [hx0]
    | succ k ih =>
      have h3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ, pow_succ]
      have h1 : x ≤ (3 : ℝ) ^ k * x := by nlinarith only [h3k, hx0]
      have h2 : (3 : ℝ) ^ k * x * x ≤ (3 : ℝ) ^ k * x :=
        mul_le_of_le_one_right (by positivity) hx1
      calc (1 + x) ^ k * (1 + x)
          ≤ (1 + (3 : ℝ) ^ k * x) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith only [hx0])
        _ = 1 + (3 : ℝ) ^ k * x + x + (3 : ℝ) ^ k * x * x := by ring
        _ ≤ 1 + (3 : ℝ) ^ k * x + (3 : ℝ) ^ k * x + (3 : ℝ) ^ k * x := by linarith only [h1, h2]
        _ = 1 + (3 : ℝ) ^ k * 3 * x := by ring
  set δ' := min (1 : ℝ) (δ / 3)
  have hδ'_pos : 0 < δ' := lt_min zero_lt_one (by linarith only [hδ])
  have hδ'_le1 : δ' ≤ 1 := min_le_left _ _
  have hδ'_le : δ' ≤ δ / 3 := min_le_right _ _
  -- Pick p₀ large enough for all three asymptotic error terms
  set M₁ : ℝ := ((2 * C + 1 : ℕ) : ℝ) * (3 : ℝ) ^ b / δ'
  set M₂ : ℝ := (2 * b * D : ℝ) / δ'
  set M₃ : ℝ := 16 * (g : ℝ) / (δ' ^ 2)
  set P₀ : ℕ := max (C + 1) (max (2 * C + 2) (Nat.ceil (max M₁ (max M₂ M₃)) + 1))
  refine ⟨P₀, fun T hT => ?_⟩
  set d := 2 * b + 1
  set p := 1 + T * D
  have hp_ge : P₀ ≤ p := by
    have : P₀ ≤ T := hT
    have : T ≤ T * D := Nat.le_mul_of_pos_right T hD
    omega
  have hCp : C < p := by
    have : C + 1 ≤ P₀ := le_max_left _ _
    omega
  refine ⟨hCp, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  -- Bound 1: ((p + 2*C + 1) / p)^b ≤ 1 + δ'
  have hpart1 : ((p + 2 * C + 1 : ℕ) : ℝ) ^ b ≤ (1 + δ') * (p : ℝ) ^ b := by
    set x : ℝ := ((2 * C + 1 : ℕ) : ℝ) / (p : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [div_le_one hp_pos]
      have h2C : 2 * C + 1 ≤ P₀ := le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact_mod_cast h2C.trans hp_ge
    have hM1_le : M₁ < (p : ℝ) := by
      have hceil : Nat.ceil (max M₁ (max M₂ M₃)) + 1 ≤ P₀ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : M₁ ≤ (Nat.ceil (max M₁ (max M₂ M₃)) : ℝ) :=
        (le_max_left _ _).trans (Nat.le_ceil _)
      have h2 : (Nat.ceil (max M₁ (max M₂ M₃)) : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast hceil.trans hp_ge
      linarith only [h1, h2]
    have hx_bound : (3 : ℝ) ^ b * x ≤ δ' := by
      dsimp only [x, M₁] at hM1_le ⊢
      have h1 : ((2 * C + 1 : ℕ) : ℝ) * (3 : ℝ) ^ b < (p : ℝ) * δ' :=
        (div_lt_iff₀ hδ'_pos).mp hM1_le
      rw [mul_div_assoc', div_le_iff₀ hp_pos]
      linarith only [h1]
    have hbase : ((p + 2 * C + 1 : ℕ) : ℝ) = (p : ℝ) * (1 + x) := by
      dsimp only [x]
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hp_pos)]
      push_cast; ring
    rw [hbase, mul_pow, mul_comm ((p : ℝ) ^ b)]
    exact mul_le_mul_of_nonneg_right ((hpow_lin b x hx0 hx1).trans (by linarith only [hx_bound])) (by positivity)
  -- Bound 2: √((p + 2*b*D) / g) + 2 ≤ (1 + δ') * √(p / g)
  have hpart2 : ((Nat.sqrt ((p + (d - 1) * D) / g) + 2 : ℕ) : ℝ) ≤
      (1 + δ') * Real.sqrt ((p : ℝ) / (g : ℝ)) := by
    have hsq_le : ((Nat.sqrt ((p + (d - 1) * D) / g) : ℕ) : ℝ) ≤
        Real.sqrt (((p + (d - 1) * D : ℕ) : ℝ) / (g : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
      have h1 : (Nat.sqrt ((p + (d - 1) * D) / g)) ^ 2 ≤ (p + (d - 1) * D) / g := by
        rw [sq]; exact Nat.sqrt_le _
      have h2 : g * (Nat.sqrt ((p + (d - 1) * D) / g)) ^ 2 ≤ p + (d - 1) * D :=
        (Nat.mul_le_mul_left g h1).trans (Nat.mul_div_le _ _)
      rw [le_div_iff₀ hg_pos, mul_comm]
      exact_mod_cast h2
    have hM2_le : M₂ < (p : ℝ) := by
      have hceil : Nat.ceil (max M₁ (max M₂ M₃)) + 1 ≤ P₀ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : M₂ ≤ (Nat.ceil (max M₁ (max M₂ M₃)) : ℝ) :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans (Nat.le_ceil _)
      have h2 : (Nat.ceil (max M₁ (max M₂ M₃)) : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast hceil.trans hp_ge
      linarith only [h1, h2]
    have hM3_le : M₃ < (p : ℝ) := by
      have hceil : Nat.ceil (max M₁ (max M₂ M₃)) + 1 ≤ P₀ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h1 : M₃ ≤ (Nat.ceil (max M₁ (max M₂ M₃)) : ℝ) :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans (Nat.le_ceil _)
      have h2 : (Nat.ceil (max M₁ (max M₂ M₃)) : ℝ) + 1 ≤ (p : ℝ) := by
        exact_mod_cast hceil.trans hp_ge
      linarith only [h1, h2]
    have hratio : Real.sqrt (((p + (d - 1) * D : ℕ) : ℝ) / (g : ℝ)) ≤
        (1 + δ' / 2) * Real.sqrt ((p : ℝ) / (g : ℝ)) := by
      have h1 : ((p + (d - 1) * D : ℕ) : ℝ) ≤ (1 + δ' / 2) ^ 2 * (p : ℝ) := by
        have hd1 : d - 1 = 2 * b := by dsimp only [d]; omega
        rw [hd1]
        have hM2' : (2 * b * D : ℝ) < (p : ℝ) * δ' :=
          (div_lt_iff₀ hδ'_pos).mp hM2_le
        have hsq_nn : (0 : ℝ) ≤ (δ' / 2) ^ 2 * (p : ℝ) := by positivity
        have hexp : (1 + δ' / 2) ^ 2 * (p : ℝ) = (p : ℝ) + (p : ℝ) * δ' + (δ' / 2) ^ 2 * (p : ℝ) := by ring
        rw [hexp]
        push_cast
        linarith only [hM2', hsq_nn]
      have h2 : ((p + (d - 1) * D : ℕ) : ℝ) / (g : ℝ) ≤ (1 + δ' / 2) ^ 2 * ((p : ℝ) / (g : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (le_of_lt hg_pos)
      calc Real.sqrt (((p + (d - 1) * D : ℕ) : ℝ) / (g : ℝ))
          ≤ Real.sqrt ((1 + δ' / 2) ^ 2 * ((p : ℝ) / (g : ℝ))) := Real.sqrt_le_sqrt h2
        _ = (1 + δ' / 2) * Real.sqrt ((p : ℝ) / (g : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith only [hδ'_pos])]
    have h2_le : (2 : ℝ) ≤ (δ' / 2) * Real.sqrt ((p : ℝ) / (g : ℝ)) := by
      have hM3' : 16 * (g : ℝ) < (p : ℝ) * δ' ^ 2 :=
        (div_lt_iff₀ (by positivity)).mp hM3_le
      have hsq : (4 : ℝ) / (δ' / 2) ^ 2 < (p : ℝ) / (g : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hg_pos]
        have hq4 : (p : ℝ) * (δ' / 2) ^ 2 = (p : ℝ) * δ' ^ 2 / 4 := by ring
        linarith only [hM3', hq4]
      have hrt : (2 : ℝ) / (δ' / 2) ≤ Real.sqrt ((p : ℝ) / (g : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have : ((2 : ℝ) / (δ' / 2)) ^ 2 = 4 / (δ' / 2) ^ 2 := by ring
        rw [this]; exact le_of_lt hsq
      rw [div_le_iff₀ (by linarith only [hδ'_pos]), mul_comm] at hrt
      exact hrt
    have hcast : ((Nat.sqrt ((p + (d - 1) * D) / g) + 2 : ℕ) : ℝ) =
        ((Nat.sqrt ((p + (d - 1) * D) / g) : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hadd : (1 + δ') * Real.sqrt ((p : ℝ) / (g : ℝ)) =
        (1 + δ' / 2) * Real.sqrt ((p : ℝ) / (g : ℝ)) + (δ' / 2) * Real.sqrt ((p : ℝ) / (g : ℝ)) := by ring
    rw [hadd]
    linarith only [hsq_le, hratio, h2_le]
  have hprod_le : (1 + δ') * (1 + δ') ≤ 1 + δ := by nlinarith only [hδ'_pos, hδ'_le1, hδ'_le]
  calc ((Nat.sqrt ((p + (d - 1) * D) / g) + 2 : ℕ) : ℝ) * ((p + 2 * C + 1 : ℕ) : ℝ) ^ b
      ≤ ((1 + δ') * Real.sqrt ((p : ℝ) / (g : ℝ))) * ((1 + δ') * (p : ℝ) ^ b) :=
        mul_le_mul hpart2 hpart1 (by positivity) (by positivity)
    _ = ((1 + δ') * (1 + δ')) * (Real.sqrt ((p : ℝ) / (g : ℝ)) * (p : ℝ) ^ b) := by ring
    _ ≤ (1 + δ) * (Real.sqrt ((p : ℝ) / (g : ℝ)) * (p : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = (1 + δ) * Real.sqrt ((p : ℝ) / (g : ℝ)) * (p : ℝ) ^ b := by ring

set_option maxHeartbeats 800000 in
/-- Main theorem of Ben Green's Open Problem 33. -/
theorem green_33_proof :
    ∀ ε : ℝ, 0 < ε →
      ∃ᶠ q : ℕ+ in Filter.atTop,
        ∃ A : Finset (ZMod q),
          A + A = Finset.univ ∧
          |((A.card : ℝ) / Real.sqrt q - Real.sqrt 2)| < ε := by
  intro ε hε
  rw [Filter.frequently_atTop]
  intro q₀
  -- Step 1: Choose t ≥ 4 so √(2t/(t-1)) < √2 + ε/4
  set t : ℕ := max 4 (Nat.ceil (8 / ε) + 2)
  have ht4 : 4 ≤ t := le_max_left _ _
  have ht_gap : Real.sqrt (2 * (t : ℝ) / ((t : ℝ) - 1)) < Real.sqrt 2 + ε / 4 := by
    have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
      linarith only [this]
    have ht1_ne : (t : ℝ) - 1 ≠ 0 := ne_of_gt ht1
    have hgt : 8 / ε < (t : ℝ) - 1 := by
      have h1 : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 / ε) : ℝ) + 2 ≤ (t : ℝ) := by
        exact_mod_cast le_max_right 4 (Nat.ceil (8 / ε) + 2)
      linarith only [h1, h2]
    have h2div : 2 / ((t : ℝ) - 1) < ε / 4 := by
      rw [div_lt_iff₀ ht1]
      have hmul : 8 < ((t : ℝ) - 1) * ε := (div_lt_iff₀ hε).mp hgt
      linarith only [hmul]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [Real.sqrt_lt' (by positivity)]
    have hfrac : 2 * (t : ℝ) / ((t : ℝ) - 1) = 2 + 2 / ((t : ℝ) - 1) := by
      field_simp; ring
    rw [hfrac]
    have hsq : (Real.sqrt 2 + ε / 4) ^ 2 = 2 + (Real.sqrt 2) * (ε / 2) + (ε / 4) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hexp : (Real.sqrt 2 + ε / 4) ^ 2 = Real.sqrt 2 ^ 2 + (Real.sqrt 2) * (ε / 2) + (ε / 4) ^ 2 := by ring
      rw [hexp, hs2]
    have hpos1 : ε / 4 < (Real.sqrt 2) * (ε / 2) := by nlinarith only [hsq2, hε]
    have hpos2 : (0 : ℝ) ≤ (ε / 4) ^ 2 := by positivity
    linarith only [h2div, hsq, hpos1, hpos2]
  -- Step 2: Choose η > 0 so 2 * √η ≤ ε / 4
  set η : ℝ := min (1 / 4) ((ε / 8) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_sqrt : 2 * Real.sqrt η ≤ ε / 4 := by
    have h1 : Real.sqrt η ≤ ε / 8 := by
      rw [Real.sqrt_le_left (by linarith only [hε])]
      exact min_le_right _ _
    linarith only [h1]
  -- Step 3: Good coefficients a₀, …, a_{t-1}
  obtain ⟨a, ha_pos, ha_inj, ha_dvd⟩ := exists_good_coeffs t
  set K : ℕ := Finset.univ.sup a
  set g : ℕ := Fintype.card (PIdx t)
  have hg_eq : 2 * g = t * (t - 1) := two_mul_card_PIdx t
  have hg_pos : 0 < g := by
    have : 3 ≤ t - 1 := by omega
    have : 12 ≤ t * (t - 1) := by nlinarith only [ht4, this]
    omega
  set kBlk : ℕ := 2 * (t - 2)
  have hkBlk_pos : 0 < kBlk := by omega
  -- Step 4: Choose u ≥ 1 so g * t^2 / 2^(u * kBlk) < η / 3
  set u : ℕ := max 1 (Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) + 1)
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu_bound : (g : ℝ) * (t : ℝ) ^ 2 * (1 / (2 : ℝ) ^ (u * kBlk)) < η / 3 := by
    have h2pow : ((u : ℕ) : ℝ) < (2 : ℝ) ^ (u * kBlk) := by
      have h1 : u < 2 ^ u := Nat.lt_two_pow_self
      have h2 : 2 ^ u ≤ 2 ^ (u * kBlk) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right u hkBlk_pos)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hu_gt : 3 * (g : ℝ) * (t : ℝ) ^ 2 / η < (u : ℝ) := by
      have h1 : 3 * (g : ℝ) * (t : ℝ) ^ 2 / η ≤ (Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) : ℝ) := Nat.le_ceil _
      have h2_nat : Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) + 1 ≤ u := le_max_right 1 _
      have h2 : (Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) : ℝ) + 1 ≤ (u : ℝ) := by
        exact_mod_cast h2_nat
      linarith only [h1, h2]
    have hpow_gt : 3 * (g : ℝ) * (t : ℝ) ^ 2 / η < (2 : ℝ) ^ (u * kBlk) := lt_trans hu_gt h2pow
    rw [div_lt_iff₀ hη_pos] at hpow_gt
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith only [hpow_gt]
  set D₀ : ℕ := g * u * kBlk
  -- Step 5: Choose M ≥ 2 and H₀ large enough
  set M : ℕ := max 2 (max (8 * (K + 2) + 1) (Nat.ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η) + 1))
  have hM1 : 1 ≤ M := le_trans (by omega) (le_max_left _ _)
  have hM2 : 2 ≤ M := le_max_left _ _
  set H₀ : ℕ := max (max K 10 + 1) (max (max M (16 * (K + 2) + 2))
    (max (Nat.ceil (3 * (g : ℝ) * (D₀ : ℝ) / η) + 1)
      (max (Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) + 1)
        (Nat.ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η) + 1))))
  -- Step 6: Invoke Prime Cluster Lemma
  obtain ⟨H, p_pr, hH_ge, hp_mono, hp_props⟩ := exists_prime_cluster D₀ M H₀ hM1
  set Δ := H / M
  have hH_gt : max K 10 < H := by
    have : max K 10 + 1 ≤ H₀ := le_max_left _ _
    omega
  have hH_M : M ≤ H := by
    have : M ≤ H₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    omega
  have hΔ_lt : Δ < H := Nat.div_lt_self (by omega) hM2
  have hL_bound : 4 * (K + 2) * (1 + Δ) + 1 < H := by
    have hM_big : 8 * (K + 2) + 1 ≤ M :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hH_big : 16 * (K + 2) + 2 ≤ H := by
      have : 16 * (K + 2) + 2 ≤ H₀ :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      omega
    have hΔ_mul : M * Δ ≤ H := Nat.mul_div_le H M
    have h1 : 8 * (K + 2) * Δ ≤ H := by nlinarith only [hM_big, hΔ_mul]
    have h2 : 8 * (K + 2) + 2 < H := by omega
    have hexp : 2 * (4 * (K + 2) * (1 + Δ) + 1) = 8 * (K + 2) * Δ + (8 * (K + 2) + 2) := by ring
    omega
  let cfg : SparseCfg :=
    { t := t
      ht := ht4
      u := u
      hu := hu1
      a := a
      ha_pos := ha_pos
      ha_inj := ha_inj
      ha_dvd := ha_dvd
      H := H
      Δ := Δ
      hH := hH_gt
      hΔ_lt := hΔ_lt
      hL_bound := hL_bound
      p := p_pr
      hp_mono := hp_mono
      hp_prime := fun j => (hp_props j).1
      hp_ge := fun j => (hp_props j).2.1
      hp_le := fun j => (hp_props j).2.2 }
  -- Step 7: Build GoodGraph cfg.Q with k < η * Q
  obtain ⟨G, hGg, hGV, hk_bound⟩ := build_good_graph cfg
  have hk_lt_ηQ : ((cfg.Q - G.Sgood.card : ℕ) : ℝ) < η * (cfg.Q : ℝ) := by
    have hSgood_le : G.Sgood.card ≤ cfg.Q := by
      have : NeZero cfg.Q := ⟨Nat.ne_of_gt cfg.Q_pos⟩
      calc G.Sgood.card ≤ (Finset.univ : Finset (ZMod cfg.Q)).card := Finset.card_le_univ _
        _ = cfg.Q := ZMod.card cfg.Q
    have hcast_eq : ((cfg.Q - G.Sgood.card : ℕ) : ℝ) = (cfg.Q : ℝ) - (G.Sgood.card : ℝ) :=
      Nat.cast_sub hSgood_le
    rw [hcast_eq]
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hQ_pos : (0 : ℝ) < (cfg.Q : ℝ) := by exact_mod_cast cfg.Q_pos
    have h1 : (g : ℝ) * (D₀ : ℝ) / (H : ℝ) < η / 3 := by
      have hceil : Nat.ceil (3 * (g : ℝ) * (D₀ : ℝ) / η) + 1 ≤ H := by
        have : Nat.ceil (3 * (g : ℝ) * (D₀ : ℝ) / η) + 1 ≤ H₀ :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        omega
      have hlt : 3 * (g : ℝ) * (D₀ : ℝ) / η < (H : ℝ) := by
        have ha1 : 3 * (g : ℝ) * (D₀ : ℝ) / η ≤ (Nat.ceil (3 * (g : ℝ) * (D₀ : ℝ) / η) : ℝ) := Nat.le_ceil _
        have ha2 : (Nat.ceil (3 * (g : ℝ) * (D₀ : ℝ) / η) : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hceil
        linarith only [ha1, ha2]
      rw [div_lt_iff₀ hη_pos] at hlt
      rw [div_lt_iff₀ hH_pos]; linarith only [hlt]
    have h2 : (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1)) < η / 3 := by
      have hH_half : (H : ℝ) / 2 ≤ (H : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 2 ≤ H)
        linarith only [this]
      have hH1_pos : (0 : ℝ) < (H : ℝ) - 1 := by linarith only [hH_pos, hH_half]
      have hΔ_r : (Δ : ℝ) ≤ (H : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le H M : Δ * M ≤ H)
      have hL_r : (cfg.marginL : ℝ) ≤ ((K + 2 : ℕ) : ℝ) * (1 + (H : ℝ) / (M : ℝ)) := by
        have h1 : (cfg.marginL : ℝ) = ((K + 2 : ℕ) : ℝ) * (1 + (Δ : ℝ)) := by
          change (((K + 2) * (1 + Δ) : ℕ) : ℝ) = _; push_cast; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (by linarith only [hΔ_r]) (Nat.cast_nonneg _)
      have hfrac_le : (1 + (H : ℝ) / (M : ℝ)) / ((H : ℝ) - 1) ≤ 2 / (H : ℝ) + 2 / (M : ℝ) := by
        rw [div_le_iff₀ hH1_pos]
        have hH_ne : (H : ℝ) ≠ 0 := ne_of_gt hH_pos
        have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
        have h1 : (2 / (H : ℝ) + 2 / (M : ℝ)) * ((H : ℝ) / 2) = 1 + (H : ℝ) / (M : ℝ) := by
          field_simp
        have hnn : (0 : ℝ) ≤ 2 / (H : ℝ) + 2 / (M : ℝ) := by positivity
        nlinarith only [h1, hH_half, hnn]
      have htermH : (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) * (2 / (H : ℝ)) < η / 6 := by
        have hceil : Nat.ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η) + 1 ≤ H := by
          have : Nat.ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η) + 1 ≤ H₀ :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          omega
        have hlt : 96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η < (H : ℝ) := by
          have ha1 := Nat.le_ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η)
          have ha2 : (Nat.ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η) : ℝ) + 1 ≤ (H : ℝ) := by
            exact_mod_cast hceil
          linarith only [ha1, ha2]
        rw [div_lt_iff₀ hη_pos] at hlt
        rw [mul_div_assoc', div_lt_iff₀ hH_pos]
        have hnorm : (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) * 2 * 6 =
            96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) := by ring
        linarith only [hlt, hnorm]
      have htermM : (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) * (2 / (M : ℝ)) < η / 6 := by
        have hceil : Nat.ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η) + 1 ≤ M :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have hlt : 96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η < (M : ℝ) := by
          have ha1 := Nat.le_ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η)
          have ha2 : (Nat.ceil (96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) / η) : ℝ) + 1 ≤ (M : ℝ) := by
            exact_mod_cast hceil
          linarith only [ha1, ha2]
        rw [div_lt_iff₀ hη_pos] at hlt
        rw [mul_div_assoc', div_lt_iff₀ hM_pos]
        have hnorm : (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) * 2 * 6 =
            96 * (g : ℝ) * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ) := by ring
        linarith only [hlt, hnorm]
      have hcombine : (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1)) ≤
          (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) * (2 / (H : ℝ) + 2 / (M : ℝ)) := by
        have hnn1 : (0 : ℝ) ≤ (g : ℝ) * (8 * (D₀ : ℝ)) := by positivity
        have hnn2 : (0 : ℝ) ≤ (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) := by positivity
        calc (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1))
            = (g : ℝ) * (8 * (D₀ : ℝ)) * ((cfg.marginL : ℝ) / ((H : ℝ) - 1)) := by ring
          _ ≤ (g : ℝ) * (8 * (D₀ : ℝ)) * (((K + 2 : ℕ) : ℝ) * (1 + (H : ℝ) / (M : ℝ)) / ((H : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_r (le_of_lt hH1_pos)) hnn1
          _ = (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) * ((1 + (H : ℝ) / (M : ℝ)) / ((H : ℝ) - 1)) := by ring
          _ ≤ (g : ℝ) * (8 * (D₀ : ℝ) * ((K + 2 : ℕ) : ℝ)) * (2 / (H : ℝ) + 2 / (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hfrac_le hnn2
      rw [mul_add] at hcombine
      linarith only [hcombine, htermH, htermM]
    have h3 : (g : ℝ) * (t : ℝ) ^ 2 * max (1 / (H : ℝ)) (1 / (2 : ℝ) ^ (u * kBlk)) < η / 3 := by
      have hH_t : (g : ℝ) * (t : ℝ) ^ 2 * (1 / (H : ℝ)) < η / 3 := by
        have hceil : Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) + 1 ≤ H := by
          have : Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) + 1 ≤ H₀ :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          omega
        have hlt : 3 * (g : ℝ) * (t : ℝ) ^ 2 / η < (H : ℝ) := by
          have ha1 := Nat.le_ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η)
          have ha2 : (Nat.ceil (3 * (g : ℝ) * (t : ℝ) ^ 2 / η) : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hceil
          linarith only [ha1, ha2]
        rw [div_lt_iff₀ hη_pos] at hlt
        rw [mul_one_div, div_lt_iff₀ hH_pos]; linarith only [hlt]
      rcases le_total (1 / (H : ℝ)) (1 / (2 : ℝ) ^ (u * kBlk)) with hle | hle
      · rw [max_eq_right hle]; exact hu_bound
      · rw [max_eq_left hle]; exact hH_t
    have hsum : (g : ℝ) * (D₀ : ℝ) / (H : ℝ) +
        (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1)) +
        (g : ℝ) * (t : ℝ) ^ 2 * max (1 / (H : ℝ)) (1 / (2 : ℝ) ^ (u * kBlk)) < η := by
      linarith only [h1, h2, h3]
    have hk_bound' : (cfg.Q : ℝ) - (G.Sgood.card : ℝ) ≤
        ((g : ℝ) * (D₀ : ℝ) / (H : ℝ) +
          (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1)) +
          (g : ℝ) * (t : ℝ) ^ 2 * max (1 / (H : ℝ)) (1 / (2 : ℝ) ^ (u * kBlk))) * (cfg.Q : ℝ) := by
      have h1' : (cfg.Q : ℝ) - (G.Sgood.card : ℝ) ≤
          (g : ℝ) * (D₀ : ℝ) / (H : ℝ) * (cfg.Q : ℝ) +
          (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1)) * (cfg.Q : ℝ) +
          (g : ℝ) * ((t : ℝ) ^ 2) *
            (max (1 / (H : ℝ)) (1 / (2 : ℝ) ^ (u * kBlk))) * (cfg.Q : ℝ) := hk_bound
      have hr : ((g : ℝ) * (D₀ : ℝ) / (H : ℝ) +
          (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1)) +
          (g : ℝ) * (t : ℝ) ^ 2 * max (1 / (H : ℝ)) (1 / (2 : ℝ) ^ (u * kBlk))) * (cfg.Q : ℝ) =
          (g : ℝ) * (D₀ : ℝ) / (H : ℝ) * (cfg.Q : ℝ) +
          (g : ℝ) * (8 * (D₀ : ℝ) * (cfg.marginL : ℝ) / ((H : ℝ) - 1)) * (cfg.Q : ℝ) +
          (g : ℝ) * ((t : ℝ) ^ 2) *
            (max (1 / (H : ℝ)) (1 / (2 : ℝ) ^ (u * kBlk))) * (cfg.Q : ℝ) := by ring
      rw [hr]; exact h1'
    exact lt_of_le_of_lt hk_bound' (mul_lt_mul_of_pos_right hsum hQ_pos)
  -- Step 8: Invoke cyclic lifting & repair
  obtain ⟨b, D, C, hD_pos, hlift⟩ := cyclic_lift_and_repair cfg.Q_pos G
  set δ := ε / (4 * (Real.sqrt 2 + ε / 4))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨T₀, hT₀⟩ := exists_large_T_factor b D C G.g hD_pos G.hg_pos δ hδ_pos
  -- Choose T large enough so Q * P ≥ q₀, 1 / √(Q*P) < ε, (k + 1) / √(Q*P) < ε / 4
  set k := cfg.Q - G.Sgood.card
  set T₁ : ℕ := max 1 (max T₀ (max (q₀ : ℕ)
    (max (Nat.ceil (1 / ε ^ 2) + 1) (Nat.ceil ((4 * ((k : ℝ) + 1) / ε) ^ 2) + 1))))
  have hT₁_1 : 1 ≤ T₁ := le_max_left _ _
  have hT₁_0 : T₀ ≤ T₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨hCp, hfac⟩ := hT₀ T₁ hT₁_0
  set d := 2 * b + 1
  set p := 1 + T₁ * D
  set P := ∏ j : Fin d, (p + j.val * D)
  obtain ⟨hP_pos, hP_ge, A₀, hA_forall, hA_card₀⟩ := hlift T₁ hT₁_1 hCp
  let q : ℕ+ := ⟨cfg.Q * P, Nat.mul_pos cfg.Q_pos hP_pos⟩
  let A : Finset (ZMod q) := A₀
  have hA_cov : A + A = Finset.univ := Finset.eq_univ_of_forall hA_forall
  have hA_card : (A.card : ℝ) ≤
      (Fintype.card G.V : ℝ) *
        ((Nat.sqrt ((p + (d - 1) * D) / G.g) + 2 : ℕ) : ℝ) *
        ((p + 2 * C + 1 : ℕ) : ℝ) ^ b +
      2 * Real.sqrt ((k : ℝ) * (P : ℝ)) +
      (k : ℝ) + 1 := hA_card₀
  have hP_ge_p : p ≤ P := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)
      _ ≤ P := hP_ge
  have hp_ge_T₁ : T₁ ≤ p := by
    have : T₁ ≤ T₁ * D := Nat.le_mul_of_pos_right T₁ hD_pos
    dsimp only [p]; omega
  have hq_ge_T₁ : T₁ ≤ (q : ℕ) := by
    have : P ≤ cfg.Q * P := Nat.le_mul_of_pos_left P cfg.Q_pos
    exact le_trans hp_ge_T₁ (le_trans hP_ge_p this)
  have hq_ge_q₀ : q₀ ≤ q := by
    change (q₀ : ℕ) ≤ (q : ℕ)
    exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_ge_T₁
  refine ⟨q, hq_ge_q₀, A, hA_cov, ?_⟩
  -- Step 9: Verify |A.card / √q - √2| < ε
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast q.pos
  have hsqrt_q_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hQ_pos : (0 : ℝ) < (cfg.Q : ℝ) := by exact_mod_cast cfg.Q_pos
  have hP_r_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [abs_lt]
  constructor
  · -- Lower bound: √2 - ε < A.card / √q
    have hlow := two_mul_le_card_mul_succ A hA_cov
    have hlow_r : 2 * (q : ℝ) ≤ (A.card : ℝ) * ((A.card : ℝ) + 1) := by exact_mod_cast hlow
    have hsq : Real.sqrt (2 * (q : ℝ)) ≤ (A.card : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hlow_r, Nat.cast_nonneg (α := ℝ) A.card]
    have hdiv : Real.sqrt 2 - 1 / Real.sqrt (q : ℝ) ≤ (A.card : ℝ) / Real.sqrt (q : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)] at hsq
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hsqrt_q_pos]
      exact hsq
    have h1_lt : 1 / Real.sqrt (q : ℝ) < ε := by
      rw [div_lt_iff₀ hsqrt_q_pos, ← div_lt_iff₀' hε, Real.lt_sqrt (by positivity)]
      have hceil : Nat.ceil (1 / ε ^ 2) + 1 ≤ (q : ℕ) :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hq_ge_T₁
      have ha1 : 1 / ε ^ 2 ≤ (Nat.ceil (1 / ε ^ 2) : ℝ) := Nat.le_ceil _
      have ha2 : (Nat.ceil (1 / ε ^ 2) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hceil
      have hsqe : (1 / ε) ^ 2 = 1 / ε ^ 2 := by ring
      linarith only [ha1, ha2, hsqe]
    linarith only [hdiv, h1_lt]
  · -- Upper bound: A.card / √q < √2 + ε
    have hsqrt_q_eq : Real.sqrt (q : ℝ) = Real.sqrt (cfg.Q : ℝ) * Real.sqrt (P : ℝ) := by
      have hqeq : (q : ℝ) = (cfg.Q : ℝ) * (P : ℝ) := by
        change (((cfg.Q * P : ℕ) : ℝ)) = (cfg.Q : ℝ) * (P : ℝ)
        exact Nat.cast_mul _ _
      rw [hqeq, Real.sqrt_mul (le_of_lt hQ_pos)]
    have hsqrt_P_ge : Real.sqrt (p : ℝ) * (p : ℝ) ^ b ≤ Real.sqrt (P : ℝ) := by
      have h1 : (p : ℝ) ^ d ≤ (P : ℝ) := by exact_mod_cast hP_ge
      have h2 : (Real.sqrt (p : ℝ) * (p : ℝ) ^ b) ^ 2 = (p : ℝ) ^ d := by
        dsimp only [d]
        rw [mul_pow, Real.sq_sqrt (le_of_lt hp_r_pos), ← pow_mul, pow_succ', mul_comm 2 b]
      rw [Real.le_sqrt (by positivity) (le_of_lt hP_r_pos), h2]
      exact h1
    -- Term 1: main term / √(Q * P) < √2 + ε / 2
    have hterm1 : (Fintype.card G.V : ℝ) *
        ((Nat.sqrt ((p + (d - 1) * D) / G.g) + 2 : ℕ) : ℝ) *
        ((p + 2 * C + 1 : ℕ) : ℝ) ^ b / Real.sqrt (q : ℝ) < Real.sqrt 2 + ε / 2 := by
      have hV_le : (Fintype.card G.V : ℝ) ≤ (t : ℝ) * Real.sqrt (cfg.Q : ℝ) := by
        rw [hGV, Nat.cast_mul]
        have hR_le : (cfg.R : ℝ) ≤ Real.sqrt (cfg.Q : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (le_of_lt hQ_pos)]
          exact_mod_cast le_of_lt cfg.R_sq_lt_Q
        exact mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg _)
      have ht_g : (t : ℝ) / Real.sqrt (G.g : ℝ) = Real.sqrt (2 * (t : ℝ) / ((t : ℝ) - 1)) := by
        have hg_r : (G.g : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
          have h1 : 2 * G.g = t * (t - 1) := by rw [hGg]; exact hg_eq
          have h1r : 2 * (G.g : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
            have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ t)]; simp
            rw [← ht1]; exact_mod_cast h1
          linarith only [h1r]
        have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
          have : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
          linarith only [this]
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        have ht1_ne : (t : ℝ) - 1 ≠ 0 := ne_of_gt ht1_pos
        have hg_ne : (t : ℝ) * ((t : ℝ) - 1) / 2 ≠ 0 := ne_of_gt (by positivity)
        calc (t : ℝ) / Real.sqrt (G.g : ℝ)
            = Real.sqrt ((t : ℝ) ^ 2) / Real.sqrt (G.g : ℝ) := by rw [Real.sqrt_sq (le_of_lt ht_pos)]
          _ = Real.sqrt ((t : ℝ) ^ 2 / (G.g : ℝ)) := (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (2 * (t : ℝ) / ((t : ℝ) - 1)) := by
              rw [hg_r]; congr 1
              rw [div_eq_div_iff hg_ne ht1_ne]; ring
      have hnum_le : (Fintype.card G.V : ℝ) *
          ((Nat.sqrt ((p + (d - 1) * D) / G.g) + 2 : ℕ) : ℝ) *
          ((p + 2 * C + 1 : ℕ) : ℝ) ^ b ≤
          (1 + δ) * ((t : ℝ) / Real.sqrt (G.g : ℝ)) * Real.sqrt (q : ℝ) := by
        rw [mul_assoc, hsqrt_q_eq]
        calc (Fintype.card G.V : ℝ) *
              (((Nat.sqrt ((p + (d - 1) * D) / G.g) + 2 : ℕ) : ℝ) *
                ((p + 2 * C + 1 : ℕ) : ℝ) ^ b)
            ≤ ((t : ℝ) * Real.sqrt (cfg.Q : ℝ)) *
              ((1 + δ) * Real.sqrt ((p : ℝ) / (G.g : ℝ)) * (p : ℝ) ^ b) :=
              mul_le_mul hV_le hfac (by positivity) (by positivity)
          _ = (1 + δ) * ((t : ℝ) / Real.sqrt (G.g : ℝ)) *
              (Real.sqrt (cfg.Q : ℝ) * (Real.sqrt (p : ℝ) * (p : ℝ) ^ b)) := by
              rw [Real.sqrt_div (le_of_lt hp_r_pos)]; ring
          _ ≤ (1 + δ) * ((t : ℝ) / Real.sqrt (G.g : ℝ)) *
              (Real.sqrt (cfg.Q : ℝ) * Real.sqrt (P : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsqrt_P_ge (Real.sqrt_nonneg _)) (by positivity)
      have hdiv_le : (Fintype.card G.V : ℝ) *
          ((Nat.sqrt ((p + (d - 1) * D) / G.g) + 2 : ℕ) : ℝ) *
          ((p + 2 * C + 1 : ℕ) : ℝ) ^ b / Real.sqrt (q : ℝ) ≤
          (1 + δ) * Real.sqrt (2 * (t : ℝ) / ((t : ℝ) - 1)) := by
        rw [div_le_iff₀ hsqrt_q_pos, ← ht_g]; exact hnum_le
      have hprod_lt : (1 + δ) * Real.sqrt (2 * (t : ℝ) / ((t : ℝ) - 1)) < Real.sqrt 2 + ε / 2 := by
        have h1 : (1 + δ) * Real.sqrt (2 * (t : ℝ) / ((t : ℝ) - 1)) <
            (1 + δ) * (Real.sqrt 2 + ε / 4) :=
          mul_lt_mul_of_pos_left ht_gap (by linarith only [hδ_pos])
        have h2 : δ * (Real.sqrt 2 + ε / 4) = ε / 4 := by
          dsimp only [δ]
          have hpos : (0 : ℝ) < Real.sqrt 2 + ε / 4 := by positivity
          have hne : Real.sqrt 2 + ε / 4 ≠ 0 := ne_of_gt hpos
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hne]
        have hrhs : (1 + δ) * (Real.sqrt 2 + ε / 4) = Real.sqrt 2 + ε / 2 := by
          rw [add_mul, one_mul, h2]; ring
        rw [hrhs] at h1
        exact h1
      exact lt_of_le_of_lt hdiv_le hprod_lt
    -- Term 2: 2 * √(k * P) / √(Q * P) ≤ ε / 4
    have hterm2 : 2 * Real.sqrt ((k : ℝ) * (P : ℝ)) / Real.sqrt (q : ℝ) ≤ ε / 4 := by
      rw [hsqrt_q_eq, Real.sqrt_mul (Nat.cast_nonneg k)]
      have h1 : 2 * (Real.sqrt (k : ℝ) * Real.sqrt (P : ℝ)) / (Real.sqrt (cfg.Q : ℝ) * Real.sqrt (P : ℝ)) =
          2 * Real.sqrt ((k : ℝ) / (cfg.Q : ℝ)) := by
        rw [Real.sqrt_div (Nat.cast_nonneg k)]
        have hsp : Real.sqrt (P : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hP_r_pos)
        have hsqQ : Real.sqrt (cfg.Q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hQ_pos)
        field_simp
      rw [h1]
      have hkQ : (k : ℝ) / (cfg.Q : ℝ) ≤ η := by
        rw [div_le_iff₀ hQ_pos]; exact le_of_lt hk_lt_ηQ
      exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkQ) (by norm_num)) hη_sqrt
    -- Term 3: (k + 1) / √(Q * P) < ε / 4
    have hterm3 : ((k : ℝ) + 1) / Real.sqrt (q : ℝ) < ε / 4 := by
      rw [div_lt_iff₀ hsqrt_q_pos]
      have hceil : Nat.ceil ((4 * ((k : ℝ) + 1) / ε) ^ 2) + 1 ≤ (q : ℕ) :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hq_ge_T₁
      have ha1 : (4 * ((k : ℝ) + 1) / ε) ^ 2 ≤ (Nat.ceil ((4 * ((k : ℝ) + 1) / ε) ^ 2) : ℝ) :=
        Nat.le_ceil _
      have ha2 : (Nat.ceil ((4 * ((k : ℝ) + 1) / ε) ^ 2) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hceil
      have hlt_rt : 4 * ((k : ℝ) + 1) / ε < Real.sqrt (q : ℝ) := by
        rw [Real.lt_sqrt (by positivity)]; linarith only [ha1, ha2]
      have hmul := (div_lt_iff₀ hε).mp hlt_rt
      linarith only [hmul]
    have hA_div : (A.card : ℝ) / Real.sqrt (q : ℝ) ≤
        (Fintype.card G.V : ℝ) *
          ((Nat.sqrt ((p + (d - 1) * D) / G.g) + 2 : ℕ) : ℝ) *
          ((p + 2 * C + 1 : ℕ) : ℝ) ^ b / Real.sqrt (q : ℝ) +
        2 * Real.sqrt ((k : ℝ) * (P : ℝ)) / Real.sqrt (q : ℝ) +
        ((k : ℝ) + 1) / Real.sqrt (q : ℝ) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hA_card]) (le_of_lt hsqrt_q_pos)
    linarith only [hA_div, hterm1, hterm2, hterm3]

end FinalAssembly

end Green33Proof

theorem OMA.solution : type_of% @Green33.green_33 := Green33Proof.green_33_proof
