import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1
import Mathlib

/-
# At most two nonisomorphic finite nonabelian simple groups of each order s ≤ 300

For any finite nonabelian simple group `S` of order `s ≤ 300`:
1. Basic Sylow constraints, Burnside's cyclic-Sylow normal `p`-complement theorem for `p = minFac s`
   (`IsCyclic.isComplement'`), and faithful left-coset embedding `S ↪ A_{[S : N_S(P)]}` reduce
   `s ≤ 300` to twelve candidate orders:
   `{56, 60, 120, 132, 144, 168, 180, 240, 252, 264, 280, 288}`.
2. Elementary Sylow counting, Sylow intersections, Burnside transfer (`ker_transferSylow_isComplement'`),
   simplicity of `A_6`, the `11`-cycle inversion sign obstruction in `A_11`, and the `8`-point
   coset action for `288` rule out all ten non-simple orders.
3. For `s = 60`, `S` has an index-`5` subgroup, giving `S ≃* alternatingGroup (Fin 5)`.
4. For `s = 168`, `S` has an index-`7` subgroup, embedding `S ↪ alternatingGroup (Fin 7)`.
   Conjugating `N_S(P_7)` to `⟨(0 1 2 3 4 5 6), (1 2 4)(3 6 5)⟩` and choosing an involution
   `t ∈ S`, checking the `105` even involutions on `Fin 7` forces `t` to preserve one of the two
   Fano planes `F0`, `F1` (otherwise `t * s7^k * s3` has order `5 ∤ 168`), hence `S ≃* FanoG0`
   or `S ≃* FanoG1`.
Thus every `s ≤ 300` admits at most `2` isomorphism classes of finite nonabelian simple groups.
-/

namespace Erdos1160SimpleGroupsLe300

open Subgroup Equiv CategoryTheory Erdos1160

-- ============================================================================
-- Section 1: Core finite simple group lemmas
-- ============================================================================

private lemma action_injective_of_ne_top {S : Type*} [Group S] [IsSimpleGroup S]
    {M : Subgroup S} (hM : M ≠ ⊤) :
    Function.Injective (MulAction.toPermHom S (S ⧸ M)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hnorm : (MulAction.toPermHom S (S ⧸ M)).ker.Normal := MonoidHom.normal_ker _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · exact hbot
  · exfalso
    apply hM
    rw [eq_top_iff]
    intro g _
    have hg : g ∈ (MulAction.toPermHom S (S ⧸ M)).ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hg
    have h1 : (MulAction.toPermHom S (S ⧸ M) g) (QuotientGroup.mk (1 : S) : S ⧸ M) =
        (QuotientGroup.mk (1 : S) : S ⧸ M) := by
      rw [hg]; rfl
    change (QuotientGroup.mk (g * 1 : S) : S ⧸ M) = QuotientGroup.mk (1 : S) at h1
    rw [mul_one, QuotientGroup.eq] at h1
    simpa using M.inv_mem h1

private lemma two_lt_card_of_nonabelian {S : Type*} [Group S] [Finite S]
    (hnc : ¬ IsMulCommutative S) : 2 < Nat.card S := by
  by_contra hle
  push Not at hle
  have hpos : 0 < Nat.card S := Nat.card_pos
  interval_cases h : Nat.card S
  · have : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hnc ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hc : IsCyclic S := isCyclic_of_prime_card h
    exact hnc inferInstance

private lemma card_alternatingGroup_fin (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, Equiv.Perm.sign_swap ?_⟩
      intro heq
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
      exact absurd h01 (by decide)
  have heq : alternatingGroup (Fin n) = Equiv.Perm.sign.ker := rfl
  have hidx : (alternatingGroup (Fin n)).index = 2 := by
    rw [Subgroup.index_eq_card, heq]
    have hq : Nat.card (Perm (Fin n) ⧸ (Equiv.Perm.sign : Perm (Fin n) →* ℤˣ).ker) = Nat.card ℤˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    rw [hq, Nat.card_eq_fintype_card]
    decide
  have hmul := (alternatingGroup (Fin n)).card_mul_index
  have hperm : Nat.card (Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hidx, hperm] at hmul
  linarith

private lemma embed_alternatingGroup_of_index {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {M : Subgroup S} {k : ℕ} (hidx : M.index = k) (hk : 2 ≤ k) :
    ∃ ψ : S →* alternatingGroup (Fin k), Function.Injective ψ := by
  have hMne : M ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx; omega
  have hinj := action_injective_of_ne_top hMne
  have hqcard : Nat.card (S ⧸ M) = k := by rw [← Subgroup.index_eq_card, hidx]
  let _ : Fintype (S ⧸ M) := Fintype.ofFinite (S ⧸ M)
  obtain ⟨e⟩ : Nonempty (S ⧸ M ≃ Fin k) :=
    Fintype.card_eq.mp (by rw [← Nat.card_eq_fintype_card, hqcard, Fintype.card_fin])
  let congrHom : Perm (S ⧸ M) →* Perm (Fin k) :=
    { toFun := e.permCongr
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp }
  let ψ : S →* Perm (Fin k) := congrHom.comp (MulAction.toPermHom S (S ⧸ M))
  have hψinj : Function.Injective ψ := e.permCongr.injective.comp hinj
  have hsign : ∀ s : S, Equiv.Perm.sign (ψ s) = 1 := by
    let f : S →* ℤˣ := Equiv.Perm.sign.comp ψ
    have hnorm : f.ker.Normal := MonoidHom.normal_ker f
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
    · exfalso
      have hfinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hbot
      have hle : Nat.card S ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective f hfinj
      have hz2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      have hgt := two_lt_card_of_nonabelian hnc
      omega
    · intro s
      have hs : s ∈ f.ker := by rw [htop]; trivial
      exact MonoidHom.mem_ker.mp hs
  refine ⟨ψ.codRestrict (alternatingGroup (Fin k))
    (fun s => Equiv.Perm.mem_alternatingGroup.mpr (hsign s)), ?_⟩
  intro a b hab
  exact hψinj (congrArg Subtype.val hab)

private lemma card_range_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : Nat.card f.range = Nat.card G :=
  Nat.card_congr
    (Equiv.ofBijective (fun g : G => (⟨f g, ⟨g, rfl⟩⟩ : f.range))
      ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩).symm

private lemma two_mul_card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {M : Subgroup S} (hM : M ≠ ⊤) :
    2 * Nat.card S ∣ M.index.factorial := by
  have hk : 2 ≤ M.index := by
    have hpos : 0 < M.index := by
      have hm := M.card_mul_index
      have hS : 0 < Nat.card S := Nat.card_pos
      have hMpos : 0 < Nat.card M := Nat.card_pos
      nlinarith
    have hne1 : M.index ≠ 1 := fun h1 => hM (Subgroup.index_eq_one.mp h1)
    omega
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc rfl hk
  have hdvd : Nat.card S ∣ Nat.card (alternatingGroup (Fin M.index)) := by
    have hrange : Nat.card ψ.range = Nat.card S :=
      card_range_of_injective ψ hψinj
    rw [← hrange]
    exact Subgroup.card_subgroup_dvd_card _
  rw [← card_alternatingGroup_fin M.index hk]
  exact mul_dvd_mul_left 2 hdvd

private lemma not_prime_power_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p k : ℕ} (hp : p.Prime) : Nat.card S ≠ p ^ k := by
  intro hcard
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p S := IsPGroup.of_card hcard
  have hgt2 := two_lt_card_of_nonabelian hnc
  have : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hzc : Nontrivial (Subgroup.center S) := hpg.center_nontrivial
  have hz_ne : Subgroup.center S ≠ ⊥ := by
    intro hbot
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hzc
    rw [hbot, Subgroup.mem_bot] at ha hb
    exact hab (Subtype.ext (ha.trans hb.symm))
  have hz_norm : (Subgroup.center S).Normal := inferInstance
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hz_norm with hbot | htop
  · exact hz_ne hbot
  · apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center S := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm

private lemma one_lt_card_sylow_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card S) :
    1 < Nat.card (Sylow p S) := by
  by_contra hle
  push Not at hle
  have : Subsingleton (Sylow p S) := Finite.card_le_one_iff_subsingleton.mp hle
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hnorm : (P : Subgroup S).Normal := P.normal_of_subsingleton
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · have hPcard := P.card_eq_multiplicity
    rw [hbot, Subgroup.card_bot] at hPcard
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization Nat.card_pos.ne' |>.mp hdvd
    have hpow : p ≤ p ^ (Nat.card S).factorization p :=
      Nat.le_self_pow (by omega) p
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  · have hPcard := P.card_eq_multiplicity
    rw [htop, Subgroup.card_top] at hPcard
    exact not_prime_power_of_simple hnc Fact.out hPcard

private lemma not_normalizer_le_centralizer_of_simple {S : Type*} [Group S] [Finite S]
    [IsSimpleGroup S] (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime]
    (hdvd : p ∣ Nat.card S) (P : Sylow p S) :
    ¬ (Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)) := by
  intro hle
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hle
  have hnorm : (MonoidHom.transferSylow P hle).ker.Normal := MonoidHom.normal_ker _
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm with hbot | htop
  · have hPtop : (P : Subgroup S) = ⊤ := by
      rw [hbot] at hcomp
      exact Subgroup.isComplement'_bot_left.mp hcomp
    have hPcard := P.card_eq_multiplicity
    rw [hPtop, Subgroup.card_top] at hPcard
    exact not_prime_power_of_simple hnc Fact.out hPcard
  · have hPbot : (P : Subgroup S) = ⊥ := by
      rw [htop] at hcomp
      exact Subgroup.isComplement'_top_left.mp hcomp
    have hPcard := P.card_eq_multiplicity
    rw [hPbot, Subgroup.card_bot] at hPcard
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (Fact.out : p.Prime).dvd_iff_one_le_factorization Nat.card_pos.ne' |>.mp hdvd
    have hpow : p ≤ p ^ (Nat.card S).factorization p := Nat.le_self_pow (by omega) p
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega

private lemma minFac_sq_dvd_card_of_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : ((Nat.card S).minFac) ^ 2 ∣ Nat.card S := by
  have hgt2 := two_lt_card_of_nonabelian hnc
  set p := (Nat.card S).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd (Nat.card S)
  by_contra hnsq
  have hfac1 : (Nat.card S).factorization p = 1 := by
    have hge : 1 ≤ (Nat.card S).factorization p :=
      (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hp_dvd
    have hlt : ¬ 2 ≤ (Nat.card S).factorization p := fun h2 =>
      hnsq ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2)
    omega
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hPcard : Nat.card P = p := by rw [P.card_eq_multiplicity, hfac1, pow_one]
  have hcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  exact not_normalizer_le_centralizer_of_simple hnc hp_dvd P
    (hcyc.normalizer_le_centralizer hp_def.symm)

private lemma sylow_count_spec {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card S) :
    let n := Nat.card (Sylow p S)
    1 < n ∧ n ∣ (Nat.card S / p ^ (Nat.card S).factorization p) ∧
    n % p = 1 ∧ 2 * Nat.card S ∣ n.factorial := by
  dsimp only
  have hgt1 := one_lt_card_sylow_of_simple hnc hdvd
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hmod : Nat.card (Sylow p S) % p = 1 := by
    have hm := card_sylow_modEq_one p S
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at hm
    exact hm
  have hidx_dvd : Nat.card (Sylow p S) ∣ (Nat.card S / p ^ (Nat.card S).factorization p) := by
    have h1 := Sylow.card_dvd_index P
    have h2 := (P : Subgroup S).card_mul_index
    rw [P.card_eq_multiplicity] at h2
    have hpow_pos : 0 < p ^ (Nat.card S).factorization p :=
      pow_pos (Fact.out : p.Prime).pos _
    have hidx_eq : (P : Subgroup S).index = Nat.card S / p ^ (Nat.card S).factorization p := by
      have hmul := Nat.mul_div_cancel_left (P : Subgroup S).index hpow_pos
      rw [h2] at hmul
      exact hmul.symm
    rwa [hidx_eq] at h1
  have hfac_dvd : 2 * Nat.card S ∣ (Nat.card (Sylow p S)).factorial := by
    have heq : Nat.card (Sylow p S) = (Subgroup.normalizer (P : Set S)).index :=
      Sylow.card_eq_index_normalizer P
    have hne : Subgroup.normalizer (P : Set S) ≠ ⊤ := by
      intro htop
      rw [htop, Subgroup.index_top] at heq
      omega
    rw [heq]
    exact two_mul_card_dvd_index_factorial hnc hne
  exact ⟨hgt1, hidx_dvd, hmod, hfac_dvd⟩

-- ============================================================================
-- Section 2: Computable arithmetic sieve for s ≤ 300
-- ============================================================================

private def powValAux (fuel n p : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | k + 1 =>
    if p ≤ 1 ∨ n = 0 then 0
    else if n % p = 0 then 1 + powValAux k (n / p) p else 0

private def powVal (n p : ℕ) : ℕ := powValAux 10 n p

private lemma powValAux_eq_factorization :
    ∀ (fuel n p : ℕ), p.Prime → n ≠ 0 → n.factorization p ≤ fuel →
      powValAux fuel n p = n.factorization p
  | 0, n, p, hp, hn, hle => by
    simp only [powValAux]
    omega
  | k + 1, n, p, hp, hn, hle => by
    simp only [powValAux]
    have hcond : ¬ (p ≤ 1 ∨ n = 0) := by have := hp.two_le; omega
    rw [if_neg hcond]
    by_cases hd : n % p = 0
    · rw [if_pos hd]
      have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hdiv_ne : n / p ≠ 0 := by
        intro h0; have := Nat.eq_mul_of_div_eq_left hpdvd h0; omega
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      have hfac_eq : n.factorization p = 1 + (n / p).factorization p := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hp.ne_zero hdiv_ne, Finsupp.add_apply, hp.factorization_self]
      rw [hfac_eq, powValAux_eq_factorization k (n / p) p hp hdiv_ne (by omega)]
    · rw [if_neg hd]
      have hndvd : ¬ p ∣ n := fun h => hd (Nat.mod_eq_zero_of_dvd h)
      exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm

private lemma pow_powVal_eq_factorization (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hle : n ≤ 300) :
    powVal n p = n.factorization p := by
  apply powValAux_eq_factorization 10 n p hp hn
  by_contra hgt
  push Not at hgt
  have h11 : 11 ≤ n.factorization p := by omega
  have hdvd : p ^ 11 ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr h11
  have hle1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have h2 : 2 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp.two_le 11
  have h2048 : 2 ^ 11 = 2048 := by decide
  omega

private lemma factorization_eq_of_powVal {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hle : n ≤ 300)
    (hk : powVal n p = k) : n.factorization p = k :=
  (pow_powVal_eq_factorization n p hp hn hle).symm.trans hk

private def factMod (c d : ℕ) : ℕ :=
  match c with
  | 0 => 1 % d
  | k + 1 => ((k + 1) * factMod k d) % d

private lemma factMod_eq (c d : ℕ) : factMod c d = c.factorial % d := by
  induction c with
  | zero => rfl
  | succ k ih =>
    simp only [factMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

private def primeOk (n p : ℕ) : Bool :=
  let m := n / p ^ powVal n p
  (List.range (m + 1)).any fun c =>
    (1 < c) && (m % c == 0) && (c % p == 1) && (factMod c (2 * n) == 0)

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def isCandOrder (n : ℕ) : Bool :=
  (4 ≤ n) &&
  (n % (n.minFac * n.minFac) == 0) &&
  (n != n.minFac ^ powVal n n.minFac) &&
  smallPrimes.all fun p =>
    if n % p == 0 then primeOk n p else true

private def allowedOrders : List ℕ :=
  [56, 60, 120, 132, 144, 168, 180, 240, 252, 264, 280, 288]

private lemma candOrders_le_300 :
    ∀ n : Fin 301, isCandOrder n.val = true → n.val ∈ allowedOrders := by
  decide +kernel

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma simple_card_mem_allowed {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hle : Nat.card S ≤ 300) :
    Nat.card S ∈ allowedOrders := by
  have hgt2 := two_lt_card_of_nonabelian hnc
  have hge4 : 4 ≤ Nat.card S := by
    by_contra hlt
    have h3 : Nat.card S = 3 := by omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hc : IsCyclic S := isCyclic_of_prime_card h3
    exact hnc inferInstance
  have hcand : isCandOrder (Nat.card S) = true := by
    unfold isCandOrder
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, List.all_eq_true]
    refine ⟨⟨⟨hge4, ?_⟩, ?_⟩, ?_⟩
    · have hsq := minFac_sq_dvd_card_of_simple hnc
      rw [sq] at hsq
      exact Nat.mod_eq_zero_of_dvd hsq
    · exact not_prime_power_of_simple hnc (Nat.minFac_prime (by omega))
    · intro p hp_mem
      have hprime : p.Prime := smallPrimes_prime p hp_mem
      split_ifs with hpdvd0
      · have hpdvd : p ∣ Nat.card S := Nat.dvd_of_mod_eq_zero hpdvd0
        have : Fact p.Prime := ⟨hprime⟩
        obtain ⟨hgt1, hmdvd, hmod, hfac⟩ := sylow_count_spec hnc hpdvd
        unfold primeOk
        rw [List.any_eq_true]
        rw [pow_powVal_eq_factorization (Nat.card S) p hprime Nat.card_pos.ne' hle]
        refine ⟨Nat.card (Sylow p S), ?_, ?_⟩
        · rw [List.mem_range]
          have hmpos : 0 < Nat.card S / p ^ (Nat.card S).factorization p :=
            Nat.div_pos (Nat.le_of_dvd Nat.card_pos (Nat.ordProj_dvd _ _)) (pow_pos hprime.pos _)
          have hcle := Nat.le_of_dvd hmpos hmdvd
          omega
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨hgt1, Nat.mod_eq_zero_of_dvd hmdvd⟩, hmod⟩, by
            rw [factMod_eq]; exact Nat.mod_eq_zero_of_dvd hfac⟩
      · rfl
  exact candOrders_le_300 ⟨Nat.card S, by omega⟩ hcand

private lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have hle := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h.le)
  by_contra hge
  exact h.ne (Subgroup.eq_of_le_of_card_ge h.le (by omega))

-- ============================================================================
-- Section 3: Reusable counting & Sylow intersection lemmas
-- ============================================================================

private lemma card_sUnion_sylow_disjoint {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p q : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = q)
    (hdisj : ∀ P Q : Sylow p G, P ≠ Q → (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card =
      Nat.card (Sylow p G) * (q - 1) := by
  classical
  rw [Finset.card_biUnion]
  · have hsum : (∑ P : Sylow p G,
        (@Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card) =
        ∑ _P : Sylow p G, (q - 1) := by
      apply Finset.sum_congr rfl
      intro P _
      let sP : Finset G := @Finset.filter G (fun g => g ∈ (P : Subgroup G)) (Classical.decPred _) Finset.univ
      have hP : sP.card = q := by
        have := hcard P
        rw [Nat.card_eq_fintype_card] at this
        simpa [sP, Fintype.card_subtype] using this
      have h1 : (1 : G) ∈ sP := by simp [sP]
      have hsplit : @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ =
          sP.erase 1 := by
        ext g; simp [sP, and_comm]
      rw [hsplit, Finset.card_erase_of_mem h1, hP]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  · intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP hgQ
    have hmem : g ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := ⟨hgP.1, hgQ.1⟩
    rw [hdisj P Q hPQ, Subgroup.mem_bot] at hmem
    exact hgP.2 hmem

private lemma sylow_prime_disjoint {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p)
    (P Q : Sylow p G) (hPQ : P ≠ Q) : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
  by_contra hne
  let I : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
  have hd : Nat.card I ∣ p := by
    rw [← hcard P]; exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime Fact.out).mp hd with h1 | hp
  · exact hne ((Subgroup.card_eq_one).mp h1)
  · have hPeq : I = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp, hcard P])
    have hQeq : I = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hp, hcard Q])
    apply hPQ
    ext x
    have heq : (P : Subgroup G) = (Q : Subgroup G) := hPeq.symm.trans hQeq
    simp [heq]

private lemma card_sUnion_sylow_prime {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (hcard : ∀ P : Sylow p G, Nat.card P = p) :
    (Finset.univ.biUnion fun P : Sylow p G =>
      @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ).card =
      Nat.card (Sylow p G) * (p - 1) :=
  card_sUnion_sylow_disjoint hcard (sylow_prime_disjoint hcard)

private lemma sylow_card_of_pow {G : Type*} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime]
    (h1 : p ^ k ∣ Nat.card G) (h2 : ¬ p ^ (k + 1) ∣ Nat.card G) (P : Sylow p G) :
    Nat.card P = p ^ k := by
  have hp : p.Prime := Fact.out
  have hge : k ≤ (Nat.card G).factorization p :=
    (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp h1
  have hlt : ¬ k + 1 ≤ (Nat.card G).factorization p := fun h =>
    h2 ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
  have heq : (Nat.card G).factorization p = k := by omega
  rw [P.card_eq_multiplicity, heq]

private lemma card_subgroupOf_eq {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_sup_ge_of_inf {G : Type*} [Group G] [Finite G] (A B : Subgroup G) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊔ B : Subgroup G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let f : A × B → G := fun x => x.1.1 * x.2.1
  have hfib : ∀ y ∈ Finset.image f Finset.univ,
      (Finset.univ.filter fun x : A × B => f x = y).card ≤ Nat.card (A ⊓ B : Subgroup G) := by
    intro y hy
    obtain ⟨⟨a0, b0⟩, _, rfl⟩ := Finset.mem_image.mp hy
    let g : {x : A × B // f x = a0.1 * b0.1} → (A ⊓ B : Subgroup G) := fun x =>
      ⟨a0.1⁻¹ * x.1.1.1, by
        have hrel : a0.1⁻¹ * x.1.1.1 = b0.1 * x.1.2.1⁻¹ := by
          have hx : x.1.1.1 * x.1.2.1 = a0.1 * b0.1 := x.2
          calc a0.1⁻¹ * x.1.1.1 = a0.1⁻¹ * (x.1.1.1 * x.1.2.1) * x.1.2.1⁻¹ := by group
            _ = a0.1⁻¹ * (a0.1 * b0.1) * x.1.2.1⁻¹ := by rw [hx]
            _ = b0.1 * x.1.2.1⁻¹ := by group
        refine ⟨A.mul_mem (A.inv_mem a0.2) x.1.1.2, ?_⟩
        rw [hrel]
        exact B.mul_mem b0.2 (B.inv_mem x.1.2.2)⟩
    have hginj : Function.Injective g := by
      intro ⟨⟨a1, b1⟩, h1⟩ ⟨⟨a2, b2⟩, h2⟩ heq
      have ha : a1.1 = a2.1 := by
        have := congrArg Subtype.val heq
        dsimp only [g] at this
        exact mul_left_cancel this
      have hb : b1.1 = b2.1 := by
        dsimp only [f] at h1 h2
        have hmul : a1.1 * b1.1 = a1.1 * b2.1 := by rw [h1, ← h2, ha]
        exact mul_left_cancel hmul
      exact Subtype.ext (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
    have hcard_le := Fintype.card_le_of_injective g hginj
    rw [Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hcard_le
    exact hcard_le
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (A × B))) (t := Finset.image f Finset.univ) (f := f)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have h1 : Nat.card A * Nat.card B ≤
      Nat.card (A ⊓ B : Subgroup G) * (Finset.image f Finset.univ).card := by
    have hle : (Finset.univ : Finset (A × B)).card ≤
        ∑ _y ∈ Finset.image f Finset.univ, Nat.card (A ⊓ B : Subgroup G) := by
      rw [hsum]
      exact Finset.sum_le_sum hfib
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
    linarith
  have hsub : (Finset.image f Finset.univ).card ≤ Nat.card (A ⊔ B : Subgroup G) := by
    have hmem : ∀ y ∈ Finset.image f Finset.univ,
        y ∈ (Finset.univ.filter fun g : G => g ∈ (A ⊔ B : Subgroup G)) := by
      intro y hy
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha : A ≤ A ⊔ B := le_sup_left
      have hb : B ≤ A ⊔ B := le_sup_right
      exact (A ⊔ B).mul_mem (ha a.2) (hb b.2)
    calc (Finset.image f Finset.univ).card
        ≤ (Finset.univ.filter fun g : G => g ∈ (A ⊔ B : Subgroup G)).card :=
          Finset.card_le_card hmem
      _ = Nat.card (A ⊔ B : Subgroup G) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h1.trans (Nat.mul_le_mul_left _ hsub)

private lemma sylow_p2_inter_normalizer {S : Type*} [Group S] [Finite S]
    {p : ℕ} [Fact p.Prime] {P Q : Sylow p S} (hPQ : P ≠ Q)
    (hPcard : Nat.card P = p ^ 2) (hQcard : Nat.card Q = p ^ 2)
    (hne : (P : Subgroup S) ⊓ (Q : Subgroup S) ≠ ⊥) :
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    Nat.card I = p ∧ p ^ 2 ∣ Nat.card (Subgroup.normalizer (I : Set S)) ∧
    p ^ 3 ≤ Nat.card (Subgroup.normalizer (I : Set S)) ∧
    (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) ∧
    (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
  dsimp only
  let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
  have hI_card : Nat.card I = p := by
    have hd : Nat.card I ∣ p ^ 2 := by rw [← hPcard]; exact Subgroup.card_dvd_of_le inf_le_left
    rcases (Nat.dvd_prime_pow Fact.out).mp hd with ⟨k, hk, hcardI⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exfalso; rw [pow_zero] at hcardI; exact hne ((Subgroup.card_eq_one).mp hcardI)
    · exact hcardI.trans (pow_one p)
    · exfalso
      have hPeq : I = (P : Subgroup S) :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcardI, hPcard])
      have hQeq : I = (Q : Subgroup S) :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcardI, hQcard])
      apply hPQ
      ext x
      have heq : (P : Subgroup S) = (Q : Subgroup S) := hPeq.symm.trans hQeq
      simp [heq]
  have hPcomm : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hPcard
  have hQcomm : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQcard
  have hPleN : (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hcomm : ∀ z ∈ (P : Subgroup S), x * z = z * x := fun z hz =>
      congrArg Subtype.val (hPcomm.is_comm.comm ⟨x, hx⟩ ⟨z, hz⟩)
    constructor
    · intro hy
      have : x * y * x⁻¹ = y := by rw [hcomm y hy.1]; group
      rwa [this]
    · intro hy
      have hmemP : y ∈ (P : Subgroup S) := by
        have h1 : x * y * x⁻¹ ∈ (P : Subgroup S) := hy.1
        have h2 := (P : Subgroup S).mul_mem ((P : Subgroup S).mul_mem ((P : Subgroup S).inv_mem hx) h1) hx
        simpa [mul_assoc] using h2
      have : x * y * x⁻¹ = y := by rw [hcomm y hmemP]; group
      rwa [this] at hy
  have hQleN : (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hcomm : ∀ z ∈ (Q : Subgroup S), x * z = z * x := fun z hz =>
      congrArg Subtype.val (hQcomm.is_comm.comm ⟨x, hx⟩ ⟨z, hz⟩)
    constructor
    · intro hy
      have : x * y * x⁻¹ = y := by rw [hcomm y hy.2]; group
      rwa [this]
    · intro hy
      have hmemQ : y ∈ (Q : Subgroup S) := by
        have h1 : x * y * x⁻¹ ∈ (Q : Subgroup S) := hy.2
        have h2 := (Q : Subgroup S).mul_mem ((Q : Subgroup S).mul_mem ((Q : Subgroup S).inv_mem hx) h1) hx
        simpa [mul_assoc] using h2
      have : x * y * x⁻¹ = y := by rw [hcomm y hmemQ]; group
      rwa [this] at hy
  let H : Subgroup S := (P : Subgroup S) ⊔ (Q : Subgroup S)
  have hsup_le : H ≤ Subgroup.normalizer (I : Set S) := sup_le hPleN hQleN
  have hge := card_sup_ge_of_inf (P : Subgroup S) (Q : Subgroup S)
  change Nat.card (P : Subgroup S) * Nat.card (Q : Subgroup S) ≤ Nat.card I * Nat.card H at hge
  rw [hPcard, hQcard, hI_card] at hge
  have hNge : p ^ 3 ≤ Nat.card (Subgroup.normalizer (I : Set S)) := by
    have hsup_le_N : Nat.card H ≤ Nat.card (Subgroup.normalizer (I : Set S)) :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hsup_le)
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have h3 : p * p ^ 3 = p ^ 2 * p ^ 2 := by ring
    nlinarith
  have hdvd : p ^ 2 ∣ Nat.card (Subgroup.normalizer (I : Set S)) := by
    rw [← hPcard]; exact Subgroup.card_dvd_of_le hPleN
  exact ⟨hI_card, hdvd, hNge, hPleN, hQleN⟩

private lemma disjoint_p_q_elements {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hpcard : ∀ P : Sylow p G, Nat.card P = p ^ a)
    (hqcard : ∀ Q : Sylow q G, Nat.card Q = q ^ b) :
    Disjoint
      (Finset.univ.biUnion fun P : Sylow p G =>
        @Finset.filter G (fun g => g ∈ (P : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ)
      (Finset.univ.biUnion fun Q : Sylow q G =>
        @Finset.filter G (fun g => g ∈ (Q : Subgroup G) ∧ g ≠ 1) (Classical.decPred _) Finset.univ) := by
  classical
  rw [Finset.disjoint_left]
  intro g hgp hgq
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hgp hgq
  obtain ⟨P, hP, hne⟩ := hgp
  obtain ⟨Q, hQ, _⟩ := hgq
  have hdp : orderOf g ∣ p ^ a := by
    have := orderOf_dvd_natCard (⟨g, hP⟩ : (P : Subgroup G))
    rwa [Subgroup.orderOf_mk, hpcard P] at this
  have hdq : orderOf g ∣ q ^ b := by
    have := orderOf_dvd_natCard (⟨g, hQ⟩ : (Q : Subgroup G))
    rwa [Subgroup.orderOf_mk, hqcard Q] at this
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes Fact.out Fact.out).mpr hpq).pow a b
  have ho1 : orderOf g = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdp hdq)
  exact hne (orderOf_eq_one_iff.mp ho1)

-- ============================================================================
-- Section 4: Eliminating the 10 non-simple candidate orders
-- ============================================================================

private lemma no_simple_56 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 56) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨h7gt, h7dvd, h7mod, _⟩ := sylow_count_spec (p := 7) hnc (by rw [hcard]; decide)
  have h7card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa using sylow_card_of_pow (p := 7) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 3) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h7eq : Nat.card (Sylow 7 S) = 8 := by
    have hfac7 : (Nat.card S).factorization 7 = 1 := by
      rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
    rw [hfac7, hcard] at h7dvd
    have hle := Nat.le_of_dvd (by decide) h7dvd
    interval_cases h : Nat.card (Sylow 7 S) <;> simp_all
  let S7 : Finset S := Finset.univ.biUnion fun P : Sylow 7 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc7 : S7.card = 48 := by rw [card_sUnion_sylow_prime h7card, h7eq]
  have h2gt := one_lt_card_sylow_of_simple (p := 2) hnc (by rw [hcard]; decide)
  have h2nontriv : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp h2gt
  obtain ⟨P, Q, hPQ⟩ := h2nontriv
  have hne : ∃ g : S, g ∈ (Q : Subgroup S) ∧ g ∉ (P : Subgroup S) := by
    by_contra h
    push Not at h
    have hQleP : (Q : Subgroup S) ≤ (P : Subgroup S) := h
    have heq : (Q : Subgroup S) = (P : Subgroup S) :=
      Subgroup.eq_of_le_of_card_ge hQleP (by rw [h2card P, h2card Q])
    exact hPQ (Sylow.ext (by ext x; simp [heq]))
  obtain ⟨g0, hg0Q, hg0nP⟩ := hne
  let sP : Finset S := Finset.univ.filter fun g => g ∈ (P : Subgroup S)
  let sP' : Finset S := insert g0 sP
  have hcP : sP.card = 8 := by
    have := h2card P; rw [Nat.card_eq_fintype_card] at this
    simpa [sP, Fintype.card_subtype] using this
  have hcP' : sP'.card = 9 := by
    rw [Finset.card_insert_of_notMem (by simp [sP, hg0nP]), hcP]
  have hdisj : Disjoint S7 sP' := by
    rw [Finset.disjoint_left]
    intro g hg7 hgP
    simp only [S7, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg7
    obtain ⟨R, hR, hne1⟩ := hg7
    have hd7 : orderOf g ∣ 7 := by
      have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
      rwa [Subgroup.orderOf_mk, h7card R] at this
    have hd8 : orderOf g ∣ 8 := by
      rcases Finset.mem_insert.mp hgP with rfl | hgP'
      · have := orderOf_dvd_natCard (⟨g, hg0Q⟩ : (Q : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card Q] at this
      · simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and] at hgP'
        have := orderOf_dvd_natCard (⟨g, hgP'⟩ : (P : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card P] at this
    have ho1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd7 hd8)
    exact hne1 (orderOf_eq_one_iff.mp ho1)
  have hle : (S7 ∪ sP').card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hc7, hcP', ← Nat.card_eq_fintype_card, hcard] at hle
  omega

private lemma no_simple_120 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 120) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨h5gt, h5dvd, h5mod, _⟩ := sylow_count_spec (p := 5) hnc (by rw [hcard]; decide)
  have hfac5 : (Nat.card S).factorization 5 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac5, hcard] at h5dvd
  have h5eq : Nat.card (Sylow 5 S) = 6 := by
    have hle := Nat.le_of_dvd (by decide) h5dvd
    interval_cases h : Nat.card (Sylow 5 S) <;> simp_all
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 S))
  have hidx6 : (Subgroup.normalizer (P : Set S)).index = 6 := by
    rw [← Sylow.card_eq_index_normalizer P, h5eq]
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc hidx6 (by decide)
  have hA6card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    have := card_alternatingGroup_fin 6 (by decide); change 2 * Nat.card (alternatingGroup (Fin 6)) = 720 at this; omega
  have hA6simp : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
  have hA6nc : ¬ IsMulCommutative (alternatingGroup (Fin 6)) := by
    intro hc
    let a : alternatingGroup (Fin 6) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let b : alternatingGroup (Fin 6) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hab : (a * b).val = (b * a).val := congrArg Subtype.val (hc.is_comm.comm a b)
    exact absurd hab (by decide)
  have hrcard : Nat.card ψ.range = 120 := by
    rw [card_range_of_injective ψ hψinj, hcard]
  have hridx : ψ.range.index = 3 := by
    have hm := ψ.range.card_mul_index
    rw [hrcard, hA6card] at hm; omega
  have hrne : ψ.range ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hridx; omega
  have hdvd := two_mul_card_dvd_index_factorial hA6nc hrne
  rw [hA6card, hridx] at hdvd
  exact absurd hdvd (by decide)

private lemma no_simple_132 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 132) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h11card : ∀ P : Sylow 11 S, Nat.card P = 11 := fun P => by
    simpa using sylow_card_of_pow (p := 11) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h3card : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h11gt, h11dvd, h11mod, _⟩ := sylow_count_spec (p := 11) hnc (by rw [hcard]; decide)
  have hfac11 : (Nat.card S).factorization 11 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac11, hcard] at h11dvd
  have h11eq : Nat.card (Sylow 11 S) = 12 := by
    have hle := Nat.le_of_dvd (by decide) h11dvd
    interval_cases h : Nat.card (Sylow 11 S) <;> simp_all
  obtain ⟨h3gt, h3dvd, h3mod, h3fac⟩ := sylow_count_spec (p := 3) hnc (by rw [hcard]; decide)
  have hfac3 : (Nat.card S).factorization 3 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac3, hcard] at h3dvd
  rw [hcard] at h3fac
  have h3eq : Nat.card (Sylow 3 S) = 22 := by
    have hle := Nat.le_of_dvd (by decide) h3dvd
    have hc : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 22 := by
      interval_cases h : Nat.card (Sylow 3 S) <;> omega
    rcases hc with h4 | h22
    · rw [h4] at h3fac; exact absurd h3fac (by decide)
    · exact h22
  let S11 : Finset S := Finset.univ.biUnion fun P : Sylow 11 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  let S3 : Finset S := Finset.univ.biUnion fun P : Sylow 3 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc11 : S11.card = 120 := by rw [card_sUnion_sylow_prime h11card, h11eq]
  have hc3 : S3.card = 44 := by rw [card_sUnion_sylow_prime h3card, h3eq]
  have hdisj := disjoint_p_q_elements (p := 11) (q := 3) (a := 1) (b := 1) (by decide)
    (fun P => by rw [h11card P]; rfl) (fun Q => by rw [h3card Q]; rfl)
  have hle : (S11 ∪ S3).card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hc11, hc3, ← Nat.card_eq_fintype_card, hcard] at hle
  omega

private lemma no_simple_144 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 144) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h3card : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 2) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 16 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 4) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h3gt, h3dvd, h3mod, h3fac⟩ := sylow_count_spec (p := 3) hnc (by rw [hcard]; decide)
  have hfac3 : (Nat.card S).factorization 3 = 2 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac3, hcard] at h3dvd
  rw [hcard] at h3fac
  have h3eq : Nat.card (Sylow 3 S) = 16 := by
    have hle := Nat.le_of_dvd (by decide) h3dvd
    have hc : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 16 := by
      interval_cases h : Nat.card (Sylow 3 S) <;> omega
    rcases hc with h4 | h16
    · rw [h4] at h3fac; exact absurd h3fac (by decide)
    · exact h16
  have hdisj3 : ∀ P Q : Sylow 3 S, P ≠ Q → (P : Subgroup S) ⊓ (Q : Subgroup S) = ⊥ := by
    intro P Q hPQ
    by_contra hne
    obtain ⟨hIcard, h9dvd, h27le, _, _⟩ := sylow_p2_inter_normalizer hPQ (h3card P) (h3card Q) hne
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    let N := Subgroup.normalizer (I : Set S)
    have hNdvd : Nat.card N ∣ 144 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
    have hNne : N ≠ ⊤ := by
      intro htop
      have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
      · exact hne hbot
      · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
    have hNfac := two_mul_card_dvd_index_factorial hnc hNne
    have hmul := N.card_mul_index
    rw [hcard] at hmul hNfac
    have hle : Nat.card N ≤ 144 := Nat.le_of_dvd (by decide) hNdvd
    have hNlt : Nat.card N < 144 := by
      by_contra hge
      have heq : Nat.card N = 144 := by omega
      rw [heq] at hmul
      exact hNne (Subgroup.index_eq_one.mp (by omega))
    have hidx_cases : N.index = 2 ∨ N.index = 4 := by
      have : Nat.card N = 36 ∨ Nat.card N = 72 := by
        obtain ⟨d, hd⟩ := h9dvd
        rw [hd] at hNdvd h27le hNlt
        have hd_dvd : d ∣ 16 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 16 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 4 ∨ d = 8 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
      rcases this with h | h <;> (rw [h] at hmul; omega)
    rcases hidx_cases with h | h <;> (rw [h] at hNfac; exact absurd hNfac (by decide))
  let S3 : Finset S := Finset.univ.biUnion fun P : Sylow 3 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc3 : S3.card = 128 := by rw [card_sUnion_sylow_disjoint h3card hdisj3, h3eq]
  have h2gt := one_lt_card_sylow_of_simple (p := 2) hnc (by rw [hcard]; decide)
  obtain ⟨P, Q, hPQ⟩ := Finite.one_lt_card_iff_nontrivial.mp h2gt
  have hne : ∃ g : S, g ∈ (Q : Subgroup S) ∧ g ∉ (P : Subgroup S) := by
    by_contra h; push Not at h
    exact hPQ (Sylow.ext (by
      have heq := Subgroup.eq_of_le_of_card_ge h (by rw [h2card P, h2card Q])
      ext x; simp [heq]))
  obtain ⟨g0, hg0Q, hg0nP⟩ := hne
  let sP : Finset S := Finset.univ.filter fun g => g ∈ (P : Subgroup S)
  let sP' : Finset S := insert g0 sP
  have hcP' : sP'.card = 17 := by
    have hcP : sP.card = 16 := by
      have := h2card P; rw [Nat.card_eq_fintype_card] at this
      simpa [sP, Fintype.card_subtype] using this
    rw [Finset.card_insert_of_notMem (by simp [sP, hg0nP]), hcP]
  have hdisj : Disjoint S3 sP' := by
    rw [Finset.disjoint_left]
    intro g hg3 hgP
    simp only [S3, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg3
    obtain ⟨R, hR, hne1⟩ := hg3
    have hd9 : orderOf g ∣ 9 := by
      have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
      rwa [Subgroup.orderOf_mk, h3card R] at this
    have hd16 : orderOf g ∣ 16 := by
      rcases Finset.mem_insert.mp hgP with rfl | hgP'
      · have := orderOf_dvd_natCard (⟨g, hg0Q⟩ : (Q : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card Q] at this
      · simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and] at hgP'
        have := orderOf_dvd_natCard (⟨g, hgP'⟩ : (P : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card P] at this
    have ho1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd9 hd16)
    exact hne1 (orderOf_eq_one_iff.mp ho1)
  have hle : (S3 ∪ sP').card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hc3, hcP', ← Nat.card_eq_fintype_card, hcard] at hle
  omega

private lemma no_simple_180 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 180) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h5card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P => by
    simpa using sylow_card_of_pow (p := 5) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h3card : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 2) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h5gt, h5dvd, h5mod, _⟩ := sylow_count_spec (p := 5) hnc (by rw [hcard]; decide)
  have hfac5 : (Nat.card S).factorization 5 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac5, hcard] at h5dvd
  have h5cases : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 36 := by
    have hle := Nat.le_of_dvd (by decide) h5dvd
    interval_cases h : Nat.card (Sylow 5 S) <;> simp_all
  rcases h5cases with h5eq6 | h5eq36
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 S))
    have hidx6 : (Subgroup.normalizer (P : Set S)).index = 6 := by
      rw [← Sylow.card_eq_index_normalizer P, h5eq6]
    obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc hidx6 (by decide)
    have hA6card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      have := card_alternatingGroup_fin 6 (by decide); change 2 * Nat.card (alternatingGroup (Fin 6)) = 720 at this; omega
    have hA6simp : IsSimpleGroup (alternatingGroup (Fin 6)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; decide)
    have hrcard : Nat.card ψ.range = 180 := by
      rw [card_range_of_injective ψ hψinj, hcard]
    have hridx : ψ.range.index = 2 := by
      have hm := ψ.range.card_mul_index
      rw [hrcard, hA6card] at hm; omega
    have hrnorm : ψ.range.Normal := Subgroup.normal_of_index_eq_two hridx
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hrnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hrcard; omega
    · rw [htop, Subgroup.index_top] at hridx; omega
  · obtain ⟨h3gt, h3dvd, h3mod, h3fac⟩ := sylow_count_spec (p := 3) hnc (by rw [hcard]; decide)
    have hfac3 : (Nat.card S).factorization 3 = 2 := by
      rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
    rw [hfac3, hcard] at h3dvd
    rw [hcard] at h3fac
    have h3eq : Nat.card (Sylow 3 S) = 10 := by
      have hle := Nat.le_of_dvd (by decide) h3dvd
      have hc : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 10 := by
        interval_cases h : Nat.card (Sylow 3 S) <;> omega
      rcases hc with h4 | h10
      · rw [h4] at h3fac; exact absurd h3fac (by decide)
      · exact h10
    have hdisj3 : ∀ P Q : Sylow 3 S, P ≠ Q → (P : Subgroup S) ⊓ (Q : Subgroup S) = ⊥ := by
      intro P Q hPQ
      by_contra hne
      obtain ⟨hIcard, h9dvd, h27le, _, _⟩ := sylow_p2_inter_normalizer hPQ (h3card P) (h3card Q) hne
      let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
      let N := Subgroup.normalizer (I : Set S)
      have hNdvd : Nat.card N ∣ 180 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
      have hNne : N ≠ ⊤ := by
        intro htop
        have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
        · exact hne hbot
        · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
      have hNfac := two_mul_card_dvd_index_factorial hnc hNne
      have hmul := N.card_mul_index
      rw [hcard] at hmul hNfac
      have hle : Nat.card N ≤ 180 := Nat.le_of_dvd (by decide) hNdvd
      have hNlt : Nat.card N < 180 := by
        by_contra hge
        have heq : Nat.card N = 180 := by omega
        rw [heq] at hmul
        exact hNne (Subgroup.index_eq_one.mp (by omega))
      have hNcases : Nat.card N = 36 ∨ Nat.card N = 45 ∨ Nat.card N = 90 := by
        obtain ⟨d, hd⟩ := h9dvd
        rw [hd] at hNdvd h27le hNlt
        have hd_dvd : d ∣ 20 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 20 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 4 ∨ d = 5 ∨ d = 10 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl | rfl <;> (rw [hd]; decide)
      rcases hNcases with h36 | h45 | h90
      · rw [h36] at hmul; rw [(by omega : N.index = 5)] at hNfac; exact absurd hNfac (by decide)
      · rw [h45] at hmul; rw [(by omega : N.index = 4)] at hNfac; exact absurd hNfac (by decide)
      · rw [h90] at hmul; rw [(by omega : N.index = 2)] at hNfac; exact absurd hNfac (by decide)
    let S5 : Finset S := Finset.univ.biUnion fun P : Sylow 5 S =>
      @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
    let S3 : Finset S := Finset.univ.biUnion fun P : Sylow 3 S =>
      @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
    have hc5 : S5.card = 144 := by rw [card_sUnion_sylow_prime h5card, h5eq36]
    have hc3 : S3.card = 80 := by rw [card_sUnion_sylow_disjoint h3card hdisj3, h3eq]
    have hdisj := disjoint_p_q_elements (p := 5) (q := 3) (a := 1) (b := 2) (by decide)
      (fun P => by rw [h5card P]; rfl) (fun Q => by rw [h3card Q]; rfl)
    have hle : (S5 ∪ S3).card ≤ Fintype.card S := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hc5, hc3, ← Nat.card_eq_fintype_card, hcard] at hle
    omega

private lemma isMulCommutative_of_card_15 {N : Type*} [Group N] [Finite N]
    (hcard : Nat.card N = 15) : IsMulCommutative N := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h5card : ∀ P : Sylow 5 N, Nat.card P = 5 := fun P => by
    simpa using sylow_card_of_pow (p := 5) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h3card : ∀ P : Sylow 3 N, Nat.card P = 3 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have hn5 : Nat.card (Sylow 5 N) = 1 := by
    have hm := card_sylow_modEq_one 5 N
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 N))
    have hd := Sylow.card_dvd_index P
    have hidx : (P : Subgroup N).index = 3 := by
      have := (P : Subgroup N).card_mul_index; rw [h5card P, hcard] at this; omega
    rw [hidx] at hd
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.card (Sylow 5 N) := Nat.card_pos
    interval_cases h : Nat.card (Sylow 5 N) <;> simp_all [Nat.ModEq]
  have hn3 : Nat.card (Sylow 3 N) = 1 := by
    have hm := card_sylow_modEq_one 3 N
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 N))
    have hd := Sylow.card_dvd_index P
    have hidx : (P : Subgroup N).index = 5 := by
      have := (P : Subgroup N).card_mul_index; rw [h3card P, hcard] at this; omega
    rw [hidx] at hd
    have hle := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
    interval_cases h : Nat.card (Sylow 3 N) <;> simp_all [Nat.ModEq]
  have : Subsingleton (Sylow 5 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have : Subsingleton (Sylow 3 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 N))
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 N))
  have h5n : (P5 : Subgroup N).Normal := P5.normal_of_subsingleton
  have h3n : (P3 : Subgroup N).Normal := P3.normal_of_subsingleton
  have hinf : (P5 : Subgroup N) ⊓ (P3 : Subgroup N) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g ⟨hg5, hg3⟩
    have hd5 : orderOf g ∣ 5 := by
      have := orderOf_dvd_natCard (⟨g, hg5⟩ : (P5 : Subgroup N))
      rwa [Subgroup.orderOf_mk, h5card P5] at this
    have hd3 : orderOf g ∣ 3 := by
      have := orderOf_dvd_natCard (⟨g, hg3⟩ : (P3 : Subgroup N))
      rwa [Subgroup.orderOf_mk, h3card P3] at this
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd5 hd3))
  have hcomm53 : ∀ a ∈ (P5 : Subgroup N), ∀ b ∈ (P3 : Subgroup N), a * b = b * a := by
    intro a ha b hb
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ (P5 : Subgroup N) := by
      have := h5n.conj_mem a⁻¹ ((P5 : Subgroup N).inv_mem ha) b
      have h2 := (P5 : Subgroup N).mul_mem ha (by simpa [mul_assoc] using this)
      simpa [mul_assoc] using h2
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ (P3 : Subgroup N) := by
      have := h3n.conj_mem b hb a
      exact (P3 : Subgroup N).mul_mem this ((P3 : Subgroup N).inv_mem hb)
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ (P5 : Subgroup N) ⊓ (P3 : Subgroup N) := ⟨h1, h2⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [hmem]
      _ = b * a := one_mul _
  have hsup : (P5 : Subgroup N) ⊔ (P3 : Subgroup N) = ⊤ := by
    let H : Subgroup N := (P5 : Subgroup N) ⊔ (P3 : Subgroup N)
    have hge := card_sup_ge_of_inf (P5 : Subgroup N) (P3 : Subgroup N)
    change Nat.card (P5 : Subgroup N) * Nat.card (P3 : Subgroup N) ≤
      Nat.card ((P5 : Subgroup N) ⊓ (P3 : Subgroup N) : Subgroup N) * Nat.card H at hge
    rw [h5card P5, h3card P3, hinf, Subgroup.card_bot] at hge
    exact Subgroup.eq_top_of_card_eq H (by
      have hle : Nat.card H ≤ Nat.card N :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
      omega)
  have h5c : IsMulCommutative P5 := by
    have : IsCyclic P5 := isCyclic_of_prime_card (h5card P5); infer_instance
  have h3c : IsMulCommutative P3 := by
    have : IsCyclic P3 := isCyclic_of_prime_card (h3card P3); infer_instance
  have hdecomp : ∀ x : N, ∃ a ∈ (P5 : Subgroup N), ∃ b ∈ (P3 : Subgroup N), x = a * b := by
    let K : Subgroup N :=
      { carrier := {x : N | ∃ a ∈ (P5 : Subgroup N), ∃ b ∈ (P3 : Subgroup N), x = a * b}
        one_mem' := ⟨1, (P5 : Subgroup N).one_mem, 1, (P3 : Subgroup N).one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
          refine ⟨a1 * a2, (P5 : Subgroup N).mul_mem ha1 ha2, b1 * b2, (P3 : Subgroup N).mul_mem hb1 hb2, ?_⟩
          rw [mul_assoc, ← mul_assoc b1 a2 b2, ← hcomm53 a2 ha2 b1 hb1, mul_assoc, mul_assoc]
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨a⁻¹, (P5 : Subgroup N).inv_mem ha, b⁻¹, (P3 : Subgroup N).inv_mem hb, ?_⟩
          rw [mul_inv_rev, hcomm53 a⁻¹ ((P5 : Subgroup N).inv_mem ha) b⁻¹ ((P3 : Subgroup N).inv_mem hb)] }
    have htop : ⊤ ≤ K := by
      rw [← hsup]
      exact sup_le
        (fun a ha => ⟨a, ha, 1, (P3 : Subgroup N).one_mem, (mul_one a).symm⟩)
        (fun b hb => ⟨1, (P5 : Subgroup N).one_mem, b, hb, (one_mul b).symm⟩)
    intro x; exact htop trivial
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hdecomp x
  obtain ⟨a2, ha2, b2, hb2, rfl⟩ := hdecomp y
  have ha : a1 * a2 = a2 * a1 := congrArg Subtype.val (h5c.is_comm.comm ⟨a1, ha1⟩ ⟨a2, ha2⟩)
  have hb : b1 * b2 = b2 * b1 := congrArg Subtype.val (h3c.is_comm.comm ⟨b1, hb1⟩ ⟨b2, hb2⟩)
  calc (a1 * b1) * (a2 * b2)
      = a1 * (b1 * a2) * b2 := by group
    _ = a1 * (a2 * b1) * b2 := by rw [← hcomm53 a2 ha2 b1 hb1]
    _ = (a1 * a2) * (b1 * b2) := by group
    _ = (a2 * a1) * (b2 * b1) := by rw [ha, hb]
    _ = a2 * (a1 * b2) * b1 := by group
    _ = a2 * (b2 * a1) * b1 := by rw [hcomm53 a1 ha1 b2 hb2]
    _ = (a2 * b2) * (a1 * b1) := by group

private lemma no_simple_240 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 240) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨h5gt, h5dvd, h5mod, h5fac⟩ := sylow_count_spec (p := 5) hnc (by rw [hcard]; decide)
  have hfac5 : (Nat.card S).factorization 5 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac5, hcard] at h5dvd
  rw [hcard] at h5fac
  have h5eq : Nat.card (Sylow 5 S) = 16 := by
    have hle := Nat.le_of_dvd (by decide) h5dvd
    have hc : Nat.card (Sylow 5 S) = 6 ∨ Nat.card (Sylow 5 S) = 16 := by
      interval_cases h : Nat.card (Sylow 5 S) <;> omega
    rcases hc with h6 | h16
    · rw [h6] at h5fac; exact absurd h5fac (by decide)
    · exact h16
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 S))
  let N := Subgroup.normalizer (P : Set S)
  have hNcard : Nat.card N = 15 := by
    have hm := N.card_mul_index
    rw [← Sylow.card_eq_index_normalizer P, h5eq, hcard] at hm
    omega
  have hNcomm : IsMulCommutative N := isMulCommutative_of_card_15 hNcard
  apply not_normalizer_le_centralizer_of_simple hnc (by rw [hcard]; decide) P
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have hyN : y ∈ N := Subgroup.le_normalizer hy
  exact (congrArg Subtype.val (hNcomm.is_comm.comm ⟨y, hyN⟩ ⟨x, hx⟩))

private lemma no_simple_252 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 252) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h7card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa using sylow_card_of_pow (p := 7) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h3card : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 2) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h7gt, h7dvd, h7mod, _⟩ := sylow_count_spec (p := 7) hnc (by rw [hcard]; decide)
  have hfac7 : (Nat.card S).factorization 7 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac7, hcard] at h7dvd
  have h7eq : Nat.card (Sylow 7 S) = 36 := by
    have hle := Nat.le_of_dvd (by decide) h7dvd
    interval_cases h : Nat.card (Sylow 7 S) <;> simp_all
  obtain ⟨h3gt, h3dvd, h3mod, h3fac⟩ := sylow_count_spec (p := 3) hnc (by rw [hcard]; decide)
  have hfac3 : (Nat.card S).factorization 3 = 2 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac3, hcard] at h3dvd
  rw [hcard] at h3fac
  have h3ge7 : 7 ≤ Nat.card (Sylow 3 S) := by
    have hle := Nat.le_of_dvd (by decide) h3dvd
    have hc : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 7 ∨ Nat.card (Sylow 3 S) = 28 := by
      interval_cases h : Nat.card (Sylow 3 S) <;> omega
    rcases hc with h4 | h7 | h28
    · rw [h4] at h3fac; exact absurd h3fac (by decide)
    · omega
    · omega
  let S7 : Finset S := Finset.univ.biUnion fun P : Sylow 7 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc7 : S7.card = 216 := by rw [card_sUnion_sylow_prime h7card, h7eq]
  by_cases hdisj3 : ∀ P Q : Sylow 3 S, P ≠ Q → (P : Subgroup S) ⊓ (Q : Subgroup S) = ⊥
  · let S3 : Finset S := Finset.univ.biUnion fun P : Sylow 3 S =>
      @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
    have hc3 : S3.card = Nat.card (Sylow 3 S) * 8 := card_sUnion_sylow_disjoint h3card hdisj3
    have hdisj := disjoint_p_q_elements (p := 7) (q := 3) (a := 1) (b := 2) (by decide)
      (fun P => by rw [h7card P]; rfl) (fun Q => by rw [h3card Q]; rfl)
    have hle : (S7 ∪ S3).card ≤ Fintype.card S := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hc7, hc3, ← Nat.card_eq_fintype_card, hcard] at hle
    omega
  · push Not at hdisj3
    obtain ⟨P, Q, hPQ, hne⟩ := hdisj3
    obtain ⟨hIcard, h9dvd, h27le, _, _⟩ := sylow_p2_inter_normalizer hPQ (h3card P) (h3card Q) hne
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    let N := Subgroup.normalizer (I : Set S)
    have hNdvd : Nat.card N ∣ 252 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
    have hNne : N ≠ ⊤ := by
      intro htop
      have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
      · exact hne hbot
      · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
    have hNfac := two_mul_card_dvd_index_factorial hnc hNne
    have hmul := N.card_mul_index
    rw [hcard] at hmul hNfac
    have hle : Nat.card N ≤ 252 := Nat.le_of_dvd (by decide) hNdvd
    have hNlt : Nat.card N < 252 := by
      by_contra hge
      have heq : Nat.card N = 252 := by omega
      rw [heq] at hmul
      exact hNne (Subgroup.index_eq_one.mp (by omega))
    have hN36 : Nat.card N = 36 := by
      have hcases : Nat.card N = 36 ∨ Nat.card N = 63 ∨ Nat.card N = 126 := by
        obtain ⟨d, hd⟩ := h9dvd
        rw [hd] at hNdvd h27le hNlt
        have hd_dvd : d ∣ 28 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 28 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 4 ∨ d = 7 ∨ d = 14 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl | rfl <;> (rw [hd]; decide)
      rcases hcases with h | h | h
      · exact h
      · rw [h] at hmul; have hidx : N.index = 4 := by omega
        rw [hidx] at hNfac; exact absurd hNfac (by decide)
      · rw [h] at hmul; have hidx : N.index = 2 := by omega
        rw [hidx] at hNfac; exact absurd hNfac (by decide)
    -- N has 36 elements and 7 ∤ 36, so N = S \ S7 is invariant under all conjugations!
    have hN_eq_compl : ∀ x : S, x ∈ N ↔ x ∉ S7 := by
      let sN : Finset S := Finset.univ.filter fun g => g ∈ N
      have hsN_card : sN.card = 36 := by
        have := hN36; rw [Nat.card_eq_fintype_card] at this
        simpa [sN, Fintype.card_subtype] using this
      have hsN_sub : sN ⊆ S7ᶜ := by
        intro g hg
        simp only [sN, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [Finset.mem_compl]
        intro hg7
        simp only [S7, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg7
        obtain ⟨R, hR, hne1⟩ := hg7
        have hd7 : orderOf g ∣ 7 := by
          have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
          rwa [Subgroup.orderOf_mk, h7card R] at this
        have hd36 : orderOf g ∣ 36 := by
          have := orderOf_dvd_natCard (⟨g, hg⟩ : N)
          rwa [Subgroup.orderOf_mk, hN36] at this
        have ho1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd7 hd36)
        exact hne1 (orderOf_eq_one_iff.mp ho1)
      have hsN_eq : sN = S7ᶜ := Finset.eq_of_subset_of_card_le hsN_sub (by
        rw [Finset.card_compl, ← Nat.card_eq_fintype_card, hcard, hc7, hsN_card])
      intro x
      have hx := Finset.ext_iff.mp hsN_eq x
      simpa [sN] using hx
    have hNnorm : N.Normal := by
      refine ⟨fun x hx g => ?_⟩
      rw [hN_eq_compl]
      intro hg7
      simp only [S7, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg7
      obtain ⟨R, hR, hne1⟩ := hg7
      have hd7 : orderOf (g * x * g⁻¹) ∣ 7 := by
        have := orderOf_dvd_natCard (⟨g * x * g⁻¹, hR⟩ : (R : Subgroup S))
        rwa [Subgroup.orderOf_mk, h7card R] at this
      have hconj_ord : orderOf (g * x * g⁻¹) = orderOf x :=
        orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
      have hd36 : orderOf x ∣ 36 := by
        have := orderOf_dvd_natCard (⟨x, hx⟩ : N)
        rwa [Subgroup.orderOf_mk, hN36] at this
      rw [hconj_ord] at hd7
      have ho1 : orderOf x = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd7 hd36)
      have hx1 : x = 1 := orderOf_eq_one_iff.mp ho1
      rw [hx1] at hne1
      exact hne1 (by group)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hNnorm with hbot | htop
    · rw [hbot, Subgroup.card_bot] at hN36; omega
    · exact hNne htop

-- 11-cycle inversion sign obstruction in A_11 (used for order 264).
private lemma sign_inv_eleven_cycle {x t : Perm (Fin 11)} (hx : orderOf x = 11)
    (ht : orderOf t = 2) (hconj : t * x * t⁻¹ = x⁻¹) :
    Equiv.Perm.sign t = -1 := by
  have hx11 : x ^ 11 = 1 := by have h := pow_orderOf_eq_one x; rwa [hx] at h
  have ht2 : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have htin : t⁻¹ = t := by
    have : t * t = 1 := by simpa [sq] using ht2
    exact (eq_inv_of_mul_eq_one_left this).symm
  -- x is an 11-cycle, so {x^k 0 | k : Fin 11} = Fin 11.
  have horb_inj : Function.Injective (fun k : Fin 11 => (x ^ k.val) 0) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hdiff : ∃ d : ℕ, 0 < d ∧ d < 11 ∧ (x ^ d) 0 = 0 := by
      by_cases hlt : a.val < b.val
      · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
        have h1 : (x ^ a.val) ((x ^ (b.val - a.val)) 0) = (x ^ b.val) 0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [← hab] at h1
        exact (x ^ a.val).injective h1
      · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
        have h1 : (x ^ b.val) ((x ^ (a.val - b.val)) 0) = (x ^ a.val) 0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hab] at h1
        exact (x ^ b.val).injective h1
    obtain ⟨d, hd0, hd11, hfix⟩ := hdiff
    have hex_u : ∃ u : ℕ, (d * u) % 11 = 1 := by
      interval_cases d
      · exact ⟨1, by decide⟩
      · exact ⟨6, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨9, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨8, by decide⟩
      · exact ⟨7, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨10, by decide⟩
    obtain ⟨u, huv⟩ := hex_u
    have hxfix : x 0 = 0 := by
      have hpow_fix : ∀ m : ℕ, (x ^ (d * m)) 0 = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
      have h1 : (x ^ (d * u)) 0 = 0 := hpow_fix u
      have hmod : d * u = 11 * (d * u / 11) + 1 := by
        have := Nat.div_add_mod (d * u) 11
        omega
      rw [hmod, pow_add, pow_mul, hx11, one_pow, one_mul, pow_one] at h1
      exact h1
    have hne1 : x ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hx; omega
    let x' : Perm {i : Fin 11 // i ≠ 0} :=
      { toFun := fun i => ⟨x i.1, fun h => i.2 (x.injective (h.trans hxfix.symm))⟩
        invFun := fun i => ⟨x⁻¹ i.1, fun h => i.2 (by
          have := congrArg x h; simpa [hxfix] using this)⟩
        left_inv := fun i => Subtype.ext (x.symm_apply_apply i.1)
        right_inv := fun i => Subtype.ext (x.apply_symm_apply i.1) }
    have hord' : orderOf x' = 11 := by
      have hpow : ∀ k : ℕ, ∀ i : {j : Fin 11 // j ≠ 0}, ((x' ^ k) i).1 = (x ^ k) i.1 := fun k => by
        induction k with
        | zero => intro i; rfl
        | succ k ih =>
          intro i
          change ((x' ^ k * x') i).1 = (x ^ k * x) i.1
          simp only [Equiv.Perm.mul_apply]
          exact ih (x' i)
      have h11' : x' ^ 11 = 1 := by
        refine Equiv.ext fun i => ?_
        apply Subtype.ext
        rw [hpow 11 i, hx11]; rfl
      have hne1' : x' ≠ 1 := by
        intro h1
        apply hne1
        refine Equiv.ext fun i => ?_
        by_cases hi : i = 0
        · simp [hi, hxfix]
        · exact congrArg (fun f : Perm {j : Fin 11 // j ≠ 0} => (f ⟨i, hi⟩).1) h1
      have hdvd := orderOf_dvd_of_pow_eq_one h11'
      rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hdvd with h1 | h11
      · exact absurd (orderOf_eq_one_iff.mp h1) hne1'
      · exact h11
    have hdvd10 : 11 ∣ Nat.card (Perm {i : Fin 11 // i ≠ 0}) := by
      have h := orderOf_dvd_natCard x'
      rwa [hord'] at h
    have hc10 : Nat.card (Perm {i : Fin 11 // i ≠ 0}) = Nat.factorial 10 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      have : Fintype.card {i : Fin 11 // i ≠ 0} = 10 := by decide
      rw [this]
    rw [hc10] at hdvd10
    exact absurd hdvd10 (by decide)
  let e : Perm (Fin 11) := Equiv.ofBijective (fun k : Fin 11 => (x ^ k.val) 0)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨horb_inj, rfl⟩)
  let t' : Perm (Fin 11) := e⁻¹ * t * e
  have hsign_eq : Equiv.Perm.sign t' = Equiv.Perm.sign t := by
    simp [t', map_mul, mul_comm, mul_left_comm]
  rw [← hsign_eq]
  let c : Fin 11 := e.symm (t 0)
  have ht'_eq : ∀ k : Fin 11, t' k = c - k := by
    intro k
    apply e.injective
    have he_apply : ∀ j : Fin 11, e j = (x ^ j.val) 0 := fun _ => rfl
    have ht_apply : e (t' k) = t (e k) := by
      simp [t', Equiv.Perm.mul_apply]
    rw [ht_apply, he_apply, he_apply]
    have hpow_conj : t * x ^ k.val * t⁻¹ = (x⁻¹) ^ k.val := by
      rw [← hconj, conj_pow]
    have h0 : t ((x ^ k.val) 0) = ((x⁻¹) ^ k.val) (t 0) := by
      have := congrArg (fun f : Perm (Fin 11) => f (t 0)) hpow_conj
      have htin0 : t⁻¹ (t 0) = 0 := by simp
      simpa [Equiv.Perm.mul_apply, htin0] using this
    rw [h0]
    have ht0 : t 0 = (x ^ c.val) 0 := by
      have := e.apply_symm_apply (t 0)
      simpa [c, he_apply] using this.symm
    rw [ht0, ← Equiv.Perm.mul_apply]
    have hpow_eq : (x⁻¹) ^ k.val * x ^ c.val = x ^ (c - k).val := by
      have h1 : x ^ k.val * x ^ (c - k).val = x ^ c.val := by
        rw [← pow_add]
        have hmod : (k.val + (c - k).val) % 11 = c.val := by
          have := Fin.val_add k (c - k)
          simpa using this.symm
        have hdiv : k.val + (c - k).val = 11 * ((k.val + (c - k).val) / 11) + c.val := by
          have := Nat.div_add_mod (k.val + (c - k).val) 11
          omega
        rw [hdiv, pow_add, pow_mul, hx11, one_pow, one_mul]
      rw [inv_pow]
      calc (x ^ k.val)⁻¹ * x ^ c.val = (x ^ k.val)⁻¹ * (x ^ k.val * x ^ (c - k).val) := by rw [h1]
        _ = x ^ (c - k).val := by group
    rw [hpow_eq]
  have hall : ∀ a : Fin 11, Equiv.Perm.sign
      (Equiv.ofBijective (fun k : Fin 11 => a - k)
        ⟨fun i j h => by simpa using h, fun y => ⟨a - y, by simp⟩⟩) = -1 := by
    decide
  have hteq : t' = Equiv.ofBijective (fun k : Fin 11 => c - k)
      ⟨fun i j h => by simpa using h, fun y => ⟨c - y, by simp⟩⟩ :=
    Equiv.ext fun k => ht'_eq k
  rw [hteq]
  exact hall c

-- Any nonabelian group P of order 8 has a unique central involution z and at least 2 elements of order 4.
private lemma order8_nonabelian_structure {P : Type*} [Group P] [Fintype P] [DecidableEq P]
    (hcard : Nat.card P = 8) (hnc : ¬ IsMulCommutative P) :
    (∃ z : P, z ∈ Subgroup.center P ∧ orderOf z = 2 ∧
      (∀ w : P, w ∈ Subgroup.center P → w ≠ 1 → w = z)) ∧
    2 ≤ (Finset.univ.filter fun g : P => orderOf g = 4).card := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpg : IsPGroup 2 P := IsPGroup.of_card (p := 2) (n := 3) (by rw [hcard]; rfl)
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hzc : Nontrivial (Subgroup.center P) := hpg.center_nontrivial
  have hZcard : Nat.card (Subgroup.center P) = 2 := by
    have hd : Nat.card (Subgroup.center P) ∣ 8 := by
      rw [← hcard]; exact Subgroup.card_subgroup_dvd_card _
    have hgt1 : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card_iff_nontrivial.mpr hzc
    have hne8 : Nat.card (Subgroup.center P) ≠ 8 := by
      intro h8
      have htop := Subgroup.eq_top_of_card_eq (Subgroup.center P) (by rw [h8, hcard])
      apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have ha : a ∈ Subgroup.center P := by rw [htop]; trivial
      exact (Subgroup.mem_center_iff.mp ha b).symm
    have hne4 : Nat.card (Subgroup.center P) ≠ 4 := by
      intro h4
      have hqcard : Nat.card (P ⧸ Subgroup.center P) = 2 := by
        have hm := (Subgroup.center P).card_mul_index
        rw [h4, hcard, Subgroup.index_eq_card] at hm; omega
      have hqcyc : IsCyclic (P ⧸ Subgroup.center P) := isCyclic_of_prime_card hqcard
      -- G / Z(G) cyclic implies G commutative!
      obtain ⟨q, hq⟩ := hqcyc
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      obtain ⟨m, hm⟩ := hq (QuotientGroup.mk a)
      obtain ⟨n, hn⟩ := hq (QuotientGroup.mk b)
      have ha : ∃ za ∈ Subgroup.center P, a = g ^ m * za := by
        have h1 : (QuotientGroup.mk (g ^ m) : P ⧸ Subgroup.center P) = QuotientGroup.mk a := by
          simpa [map_zpow] using hm
        rw [QuotientGroup.eq] at h1
        refine ⟨(g ^ m)⁻¹ * a, h1, by group⟩
      have hb : ∃ zb ∈ Subgroup.center P, b = g ^ n * zb := by
        have h1 : (QuotientGroup.mk (g ^ n) : P ⧸ Subgroup.center P) = QuotientGroup.mk b := by
          simpa [map_zpow] using hn
        rw [QuotientGroup.eq] at h1
        refine ⟨(g ^ n)⁻¹ * b, h1, by group⟩
      obtain ⟨za, hza, rfl⟩ := ha
      obtain ⟨zb, hzb, rfl⟩ := hb
      have c1 := Subgroup.mem_center_iff.mp hza
      have c2 := Subgroup.mem_center_iff.mp hzb
      have c3 : g ^ m * g ^ n = g ^ n * g ^ m := by rw [← zpow_add, ← zpow_add, add_comm]
      calc (g ^ m * za) * (g ^ n * zb)
          = g ^ m * (za * g ^ n) * zb := by group
        _ = g ^ m * (g ^ n * za) * zb := by rw [← c1 (g ^ n)]
        _ = (g ^ m * g ^ n) * (za * zb) := by group
        _ = (g ^ n * g ^ m) * (zb * za) := by rw [c3, c1 zb]
        _ = g ^ n * (g ^ m * zb) * za := by group
        _ = g ^ n * (zb * g ^ m) * za := by rw [c2 (g ^ m)]
        _ = (g ^ n * zb) * (g ^ m * za) := by group
    have hle : Nat.card (Subgroup.center P) ≤ 8 := Nat.le_of_dvd (by decide) hd
    interval_cases h : Nat.card (Subgroup.center P) <;> omega
  constructor
  · obtain ⟨⟨z, hz⟩, ⟨w, hw⟩, hzw⟩ := hzc
    have huniq : ∀ x ∈ Subgroup.center P, x ≠ 1 → ∀ y ∈ Subgroup.center P, y ≠ 1 → x = y := by
      intro x hx hx1 y hy hy1
      by_contra hxy
      have hcard3 : 3 ≤ Nat.card (Subgroup.center P) := by
        have h1 : (1 : Subgroup.center P) ≠ ⟨x, hx⟩ := fun h => hx1 (congrArg Subtype.val h).symm
        have h2 : (1 : Subgroup.center P) ≠ ⟨y, hy⟩ := fun h => hy1 (congrArg Subtype.val h).symm
        have h3 : (⟨x, hx⟩ : Subgroup.center P) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
        let s : Finset (Subgroup.center P) := {1, ⟨x, hx⟩, ⟨y, hy⟩}
        have hs : s.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h3]
          · simp [h1, h2]
        have hle := Finset.card_le_univ s
        rw [← Nat.card_eq_fintype_card] at hle
        omega
      omega
    have hex : ∃ z0 ∈ Subgroup.center P, z0 ≠ 1 := by
      by_cases hz1 : z = 1
      · refine ⟨w, hw, fun hw1 => hzw (Subtype.ext (hz1.trans hw1.symm))⟩
      · exact ⟨z, hz, hz1⟩
    obtain ⟨z0, hz0, hz01⟩ := hex
    have hordz0 : orderOf z0 = 2 := by
      have hd : orderOf z0 ∣ 2 := by
        have := orderOf_dvd_natCard (⟨z0, hz0⟩ : Subgroup.center P)
        rwa [Subgroup.orderOf_mk, hZcard] at this
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hz01
      · exact h2
    exact ⟨z0, hz0, hordz0, fun u hu hu1 => huniq u hu hu1 z0 hz0 hz01⟩
  · -- Show ∃ a : P with orderOf a = 4; then a and a⁻¹ are distinct elements of order 4.
    have hex4 : ∃ a : P, orderOf a = 4 := by
      by_contra hno4
      push Not at hno4
      have hsq1 : ∀ g : P, g * g = 1 := by
        intro g
        have hd : orderOf g ∣ 8 := by rw [← hcard]; exact orderOf_dvd_natCard g
        have hne8 : orderOf g ≠ 8 := by
          intro h8
          apply hnc
          have hcyc : IsCyclic P := isCyclic_of_orderOf_eq_card g (by rw [h8, hcard])
          infer_instance
        have hne4 := hno4 g
        have hle : orderOf g ≤ 8 := Nat.le_of_dvd (by decide) hd
        have hpos : 0 < orderOf g := orderOf_pos g
        have hord : orderOf g = 1 ∨ orderOf g = 2 := by
          interval_cases h : orderOf g <;> omega
        rcases hord with h1 | h2
        · have hg1 := orderOf_eq_one_iff.mp h1; simp [hg1]
        · have := pow_orderOf_eq_one g; rwa [h2, sq] at this
      apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have h1 := hsq1 (a * b)
      have ha := hsq1 a
      have hb := hsq1 b
      calc a * b = a * 1 * b := by simp
        _ = a * ((a * b) * (a * b)) * b := by rw [h1]
        _ = (a * a) * (b * a) * (b * b) := by group
        _ = 1 * (b * a) * 1 := by rw [ha, hb]
        _ = b * a := by simp
    obtain ⟨a, ha4⟩ := hex4
    have hane : a ≠ a⁻¹ := by
      intro h
      have h2 : a ^ 2 = 1 := by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel a
      have hd := orderOf_dvd_of_pow_eq_one h2
      rw [ha4] at hd; omega
    have ha_inv4 : orderOf a⁻¹ = 4 := by rwa [orderOf_inv]
    have hsub : ({a, a⁻¹} : Finset P) ⊆ Finset.univ.filter fun g : P => orderOf g = 4 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({a, a⁻¹} : Finset P).card := by rw [Finset.card_pair hane]
      _ ≤ (Finset.univ.filter fun g : P => orderOf g = 4).card := Finset.card_le_card hsub

set_option maxHeartbeats 600000 in
private lemma no_simple_264 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 264) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h11card : ∀ P : Sylow 11 S, Nat.card P = 11 := fun P => by
    simpa using sylow_card_of_pow (p := 11) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h3card : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 3) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h11gt, h11dvd, h11mod, _⟩ := sylow_count_spec (p := 11) hnc (by rw [hcard]; decide)
  have hfac11 : (Nat.card S).factorization 11 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac11, hcard] at h11dvd
  have h11eq : Nat.card (Sylow 11 S) = 12 := by
    have hle := Nat.le_of_dvd (by decide) h11dvd
    interval_cases h : Nat.card (Sylow 11 S) <;> simp_all
  -- First prove: S has NO subgroup of index 11 (by 11-cycle inversion sign obstruction in A_11!).
  have hno11 : ∀ M : Subgroup S, M.index ≠ 11 := by
    intro M hidx11
    obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc hidx11 (by decide)
    obtain ⟨P11⟩ := (inferInstance : Nonempty (Sylow 11 S))
    let N11 := Subgroup.normalizer (P11 : Set S)
    have hN11card : Nat.card N11 = 22 := by
      have hm := N11.card_mul_index
      rw [← Sylow.card_eq_index_normalizer P11, h11eq, hcard] at hm; omega
    -- Pick x ∈ P11 of order 11, and t ∈ N11 of order 2.
    have hex_x : ∃ x ∈ (P11 : Subgroup S), x ≠ 1 := by
      by_contra h; push Not at h
      have hbot := (Subgroup.eq_bot_iff_forall _).mpr h
      have := h11card P11; rw [hbot, Subgroup.card_bot] at this; omega
    obtain ⟨x, hxP, hx1⟩ := hex_x
    have hxord : orderOf x = 11 := by
      have hd : orderOf x ∣ 11 := by
        have := orderOf_dvd_natCard (⟨x, hxP⟩ : (P11 : Subgroup S))
        rwa [Subgroup.orderOf_mk, h11card P11] at this
      rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with h1 | h11
      · exact absurd (orderOf_eq_one_iff.mp h1) hx1
      · exact h11
    have h2dvdN11 : 2 ∣ Fintype.card N11 := by
      rw [← Nat.card_eq_fintype_card, hN11card]; decide
    obtain ⟨⟨t, htN⟩, htord⟩ := exists_prime_orderOf_dvd_card 2 h2dvdN11
    have htordS : orderOf t = 2 := by rwa [Subgroup.orderOf_mk] at htord
    -- Show t x t⁻¹ ≠ x (otherwise N11 = ⟨P11, t⟩ ≤ C_S(P11), contradicting Burnside transfer!).
    have ht_not_comm : t * x * t⁻¹ ≠ x := by
      intro hcomm
      apply not_normalizer_le_centralizer_of_simple (p := 11) hnc (by rw [hcard]; decide) P11
      have hP11eq : Subgroup.closure ({x} : Set S) = (P11 : Subgroup S) := by
        have hle := (Subgroup.closure_le (P11 : Subgroup S)).mpr (Set.singleton_subset_iff.mpr hxP)
        have hd := Subgroup.card_dvd_of_le hle
        rw [h11card P11] at hd
        rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with h1 | h11
        · exfalso
          have hbot := Subgroup.card_eq_one.mp h1
          have : x ∈ (⊥ : Subgroup S) := hbot ▸ Subgroup.subset_closure (by simp)
          exact hx1 (Subgroup.mem_bot.mp this)
        · exact Subgroup.eq_of_le_of_card_ge hle (by rw [h11, h11card P11])
      have htx : x * t = t * x := by
        calc x * t = (t * x * t⁻¹) * t := by rw [hcomm]
          _ = t * x := by group
      have ht_cent : t ∈ Subgroup.centralizer ((P11 : Subgroup S) : Set S) := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [← hP11eq] at hy
        refine Subgroup.closure_induction (fun z hz => ?_) (by simp)
          (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
          (fun a _ ha => by
            calc a⁻¹ * t = a⁻¹ * (t * a) * a⁻¹ := by group
              _ = a⁻¹ * (a * t) * a⁻¹ := by rw [ha]
              _ = t * a⁻¹ := by group) hy
        rw [Set.mem_singleton_iff] at hz; subst hz; exact htx
      have hP_cent : (P11 : Subgroup S) ≤ Subgroup.centralizer ((P11 : Subgroup S) : Set S) := by
        have : IsCyclic P11 := isCyclic_of_prime_card (h11card P11)
        have hc : IsMulCommutative P11 := inferInstance
        intro a ha; rw [Subgroup.mem_centralizer_iff]; intro b hb
        exact congrArg Subtype.val (hc.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
      have hNC_le : N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) ≤ N11 := inf_le_left
      have h11dvdC : 11 ∣ Nat.card (N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) : Subgroup S) := by
        have h := Subgroup.card_dvd_of_le (le_inf (Subgroup.le_normalizer : (P11 : Subgroup S) ≤ N11) hP_cent)
        rwa [h11card P11] at h
      have h2dvdC : 2 ∣ Nat.card (N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) : Subgroup S) := by
        have hmem : t ∈ N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) := ⟨htN, ht_cent⟩
        have := orderOf_dvd_natCard (⟨t, hmem⟩ : (N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) : Subgroup S))
        rwa [Subgroup.orderOf_mk, htordS] at this
      have h22dvdC : 22 ∣ Nat.card (N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) : Subgroup S) :=
        (by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd h2dvdC h11dvdC
      have hCeqN : (N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) : Subgroup S) = N11 :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hN11card]; exact Nat.le_of_dvd Nat.card_pos h22dvdC)
      intro g hg
      have hg' : g ∈ (N11 ⊓ Subgroup.centralizer ((P11 : Subgroup S) : Set S) : Subgroup S) := hCeqN.symm ▸ hg
      exact hg'.2
    -- Since t ∈ N11, t x t⁻¹ ∈ P11 = ⟨x⟩, so t x t⁻¹ = x^k with k^2 ≡ 1 mod 11 and k ≠ 1, hence k = 10, i.e., x⁻¹!
    have hconj : t * x * t⁻¹ = x⁻¹ := by
      have hmem : t * x * t⁻¹ ∈ (P11 : Subgroup S) :=
        (Subgroup.mem_normalizer_iff.mp htN x).mp hxP
      have hP11eq : Subgroup.closure ({x} : Set S) = (P11 : Subgroup S) := by
        have hle := (Subgroup.closure_le (P11 : Subgroup S)).mpr (Set.singleton_subset_iff.mpr hxP)
        have hd := Subgroup.card_dvd_of_le hle; rw [h11card P11] at hd
        rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with h1 | h11
        · exfalso; have hbot := Subgroup.card_eq_one.mp h1
          exact hx1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure (by simp)))
        · exact Subgroup.eq_of_le_of_card_ge hle (by rw [h11, h11card P11])
      rw [← hP11eq, Subgroup.mem_closure_singleton] at hmem
      obtain ⟨k, hk⟩ := hmem
      have ht2 : t * t = 1 := by
        have h := pow_orderOf_eq_one t
        rw [htordS, sq] at h
        exact h
      have htin : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
      have hsq : x ^ (k * k) = x := by
        rw [zpow_mul, hk]
        have hcz : (t * x * t⁻¹) ^ k = t * x ^ k * t⁻¹ := by
          simp
        rw [hcz, hk, htin]
        calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
          _ = 1 * x * 1 := by rw [ht2]
          _ = x := by simp
      have hmod : (k * k) % 11 = 1 := by
        have h1 : x ^ (k * k - 1) = 1 := by rw [zpow_sub, zpow_one, hsq, mul_inv_cancel]
        have hd : (11 : ℤ) ∣ k * k - 1 := by
          have := orderOf_dvd_iff_zpow_eq_one.mpr h1
          rwa [hxord] at this
        omega
      have hkmod : k % 11 = 1 ∨ k % 11 = 10 := by
        have h0 : 0 ≤ k % 11 := Int.emod_nonneg k (by decide)
        have h11 : k % 11 < 11 := Int.emod_lt_of_pos k (by decide)
        have h2 : ((k % 11) * (k % 11)) % 11 = 1 := by
          rw [← Int.mul_emod, hmod]
        interval_cases hm : k % 11 <;> omega
      have hx11z : x ^ (11 : ℤ) = 1 := by
        rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) by rfl, zpow_natCast]
        have h := pow_orderOf_eq_one x; rwa [hxord] at h
      rcases hkmod with h1 | h10
      · exfalso; apply ht_not_comm
        rw [← hk]
        have hdiv : k = 11 * (k / 11) + 1 := by linarith [Int.mul_ediv_add_emod k 11]
        rw [hdiv, zpow_add, zpow_mul, zpow_one, hx11z, one_zpow, one_mul]
      · rw [← hk]
        have hdiv : k = 11 * (k / 11 + 1) - 1 := by linarith [Int.mul_ediv_add_emod k 11]
        rw [hdiv, zpow_sub, zpow_mul, zpow_one, hx11z, one_zpow, one_mul]
    -- Map x and t into A_11 via ψ; sign_inv_eleven_cycle says sign (ψ t) = -1, contradicting ψ t ∈ A_11!
    have hψx_ord : orderOf (ψ x).val = 11 := by
      have h1 : orderOf (ψ x).val = orderOf (ψ x) :=
        orderOf_injective (alternatingGroup (Fin 11)).subtype Subtype.val_injective (ψ x)
      rw [h1, orderOf_injective ψ hψinj x, hxord]
    have hψt_ord : orderOf (ψ t).val = 2 := by
      have h1 : orderOf (ψ t).val = orderOf (ψ t) :=
        orderOf_injective (alternatingGroup (Fin 11)).subtype Subtype.val_injective (ψ t)
      rw [h1, orderOf_injective ψ hψinj t, htordS]
    have hψconj : (ψ t).val * (ψ x).val * (ψ t).val⁻¹ = (ψ x).val⁻¹ := by
      have := congrArg (fun g => (ψ g).val) hconj
      simpa [map_mul, map_inv] using this
    have hsign_neg := sign_inv_eleven_cycle hψx_ord hψt_ord hψconj
    have hsign_pos := Equiv.Perm.mem_alternatingGroup.mp (ψ t).prop
    rw [hsign_pos] at hsign_neg
    exact absurd hsign_neg (by decide)
  -- Now count elements of order 11 (120) + order 3 (44) + unique central involutions (33) + order 4 (66) + 1 > 264!
  obtain ⟨h3gt, h3dvd, h3mod, h3fac⟩ := sylow_count_spec (p := 3) hnc (by rw [hcard]; decide)
  have hfac3 : (Nat.card S).factorization 3 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac3, hcard] at h3dvd; rw [hcard] at h3fac
  have h3cases : Nat.card (Sylow 3 S) = 22 ∨ Nat.card (Sylow 3 S) = 88 := by
    have hle := Nat.le_of_dvd (by decide) h3dvd
    have hc : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 22 ∨ Nat.card (Sylow 3 S) = 88 := by
      interval_cases h : Nat.card (Sylow 3 S) <;> omega
    rcases hc with h4 | h22 | h88
    · rw [h4] at h3fac; exact absurd h3fac (by decide)
    · exact Or.inl h22
    · exact Or.inr h88
  let S11 : Finset S := Finset.univ.biUnion fun P : Sylow 11 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  let S3 : Finset S := Finset.univ.biUnion fun P : Sylow 3 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc11 : S11.card = 120 := by rw [card_sUnion_sylow_prime h11card, h11eq]
  have hdisj113 := disjoint_p_q_elements (p := 11) (q := 3) (a := 1) (b := 1) (by decide)
    (fun P => by rw [h11card P]; rfl) (fun Q => by rw [h3card Q]; rfl)
  have h3eq : Nat.card (Sylow 3 S) = 22 := by
    rcases h3cases with h22 | h88
    · exact h22
    · exfalso
      have hc3 : S3.card = 176 := by rw [card_sUnion_sylow_prime h3card, h88]
      have hle : (S11 ∪ S3).card ≤ Fintype.card S := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj113, hc11, hc3, ← Nat.card_eq_fintype_card, hcard] at hle
      omega
  have hc3 : S3.card = 44 := by rw [card_sUnion_sylow_prime h3card, h3eq]
  -- Now n_2 ∈ {11, 33}, and hno11 kills 11, so n_2 = 33!
  obtain ⟨h2gt, h2dvd, h2mod, h2fac⟩ := sylow_count_spec (p := 2) hnc (by rw [hcard]; decide)
  have hfac2 : (Nat.card S).factorization 2 = 3 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac2, hcard] at h2dvd; rw [hcard] at h2fac
  have h2eq : Nat.card (Sylow 2 S) = 33 := by
    have hle := Nat.le_of_dvd (by decide) h2dvd
    have hcases : Nat.card (Sylow 2 S) = 11 ∨ Nat.card (Sylow 2 S) = 33 := by
      have hc : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 11 ∨ Nat.card (Sylow 2 S) = 33 := by
        interval_cases h : Nat.card (Sylow 2 S) <;> omega
      rcases hc with h3 | h11 | h33
      · rw [h3] at h2fac; exact absurd h2fac (by decide)
      · exact Or.inl h11
      · exact Or.inr h33
    rcases hcases with h11 | h33
    · exfalso
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 S))
      exact hno11 (Subgroup.normalizer (P : Set S))
        (by rw [← Sylow.card_eq_index_normalizer P, h11])
    · exact h33
  -- Every two distinct Sylow 2-subgroups intersect in order ≤ 2 (else index 11 or 3!).
  have hdisj2 : ∀ P Q : Sylow 2 S, P ≠ Q → Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ≤ 2 := by
    intro P Q hPQ
    by_contra hgt2
    push Not at hgt2
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    have hd : Nat.card I ∣ 8 := by rw [← h2card P]; exact Subgroup.card_dvd_of_le inf_le_left
    have hI4 : Nat.card I = 4 := by
      have hle := Nat.le_of_dvd (by decide) hd
      have hne8 : Nat.card I ≠ 8 := by
        intro h8
        have hPeq := Subgroup.eq_of_le_of_card_ge (H := I) (K := (P : Subgroup S)) inf_le_left (by rw [h8, h2card P])
        have hQeq := Subgroup.eq_of_le_of_card_ge (H := I) (K := (Q : Subgroup S)) inf_le_right (by rw [h8, h2card Q])
        exact hPQ (Sylow.ext (by ext x; have := hPeq.symm.trans hQeq; simp [this]))
      interval_cases h : Nat.card I <;> omega
    -- Index 2 in both P and Q, so P, Q ≤ N_S(I) → |N_S(I)| ≥ 16 and 8 ∣ |N_S(I)| ∣ 264 → |N_S(I)| ∈ {24, 88}!
    have hPle : (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
      have hidx : (I.subgroupOf (P : Subgroup S)).index = 2 := by
        have hcardI : Nat.card (I.subgroupOf (P : Subgroup S)) = Nat.card I :=
          card_subgroupOf_eq inf_le_left
        have hm := (I.subgroupOf (P : Subgroup S)).card_mul_index
        rw [hcardI, hI4, h2card P] at hm; omega
      have hnorm := Subgroup.normal_of_index_eq_two hidx
      intro x hx; rw [Subgroup.mem_normalizer_iff]; intro y
      constructor
      · intro hy; exact hnorm.conj_mem ⟨y, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ hy ⟨x, hx⟩
      · intro hy
        have h1 := hnorm.conj_mem ⟨x * y * x⁻¹, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ hy (⟨x, hx⟩ : (P : Subgroup S))⁻¹
        have hval : (((⟨x, hx⟩ : (P : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (P : Subgroup S))⁻¹)⁻¹ : (P : Subgroup S)) : S) = y := by
          simp [mul_assoc]
        have h1' : (((⟨x, hx⟩ : (P : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (P : Subgroup S))⁻¹)⁻¹ : (P : Subgroup S)) : S) ∈ I := h1
        rwa [hval] at h1' 
    have hQle : (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
      have hidx : (I.subgroupOf (Q : Subgroup S)).index = 2 := by
        have hcardI : Nat.card (I.subgroupOf (Q : Subgroup S)) = Nat.card I :=
          card_subgroupOf_eq inf_le_right
        have hm := (I.subgroupOf (Q : Subgroup S)).card_mul_index
        rw [hcardI, hI4, h2card Q] at hm; omega
      have hnorm := Subgroup.normal_of_index_eq_two hidx
      intro x hx; rw [Subgroup.mem_normalizer_iff]; intro y
      constructor
      · intro hy; exact hnorm.conj_mem ⟨y, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ hy ⟨x, hx⟩
      · intro hy
        have h1 := hnorm.conj_mem ⟨x * y * x⁻¹, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ hy (⟨x, hx⟩ : (Q : Subgroup S))⁻¹
        have hval : (((⟨x, hx⟩ : (Q : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (Q : Subgroup S))⁻¹)⁻¹ : (Q : Subgroup S)) : S) = y := by
          simp [mul_assoc]
        have h1' : (((⟨x, hx⟩ : (Q : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (Q : Subgroup S))⁻¹)⁻¹ : (Q : Subgroup S)) : S) ∈ I := h1
        rwa [hval] at h1' 
    let N := Subgroup.normalizer (I : Set S)
    let Hsup : Subgroup S := (P : Subgroup S) ⊔ (Q : Subgroup S)
    have hge := card_sup_ge_of_inf (P : Subgroup S) (Q : Subgroup S)
    change Nat.card (P : Subgroup S) * Nat.card (Q : Subgroup S) ≤ Nat.card I * Nat.card Hsup at hge
    rw [h2card P, h2card Q, hI4] at hge
    have hNge : 16 ≤ Nat.card N := by
      have hle : Nat.card Hsup ≤ Nat.card N :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (sup_le hPle hQle))
      omega
    have h8dvd : 8 ∣ Nat.card N := by rw [← h2card P]; exact Subgroup.card_dvd_of_le hPle
    have hNdvd : Nat.card N ∣ 264 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
    have hNne : N ≠ ⊤ := by
      intro htop
      have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
      · rw [hbot, Subgroup.card_bot] at hI4; omega
      · rw [hItop, Subgroup.card_top, hcard] at hI4; omega
    have hNlt : Nat.card N < 264 := by
      by_contra hge'; have heq : Nat.card N = 264 := by
        have := Nat.le_of_dvd (by decide) hNdvd; omega
      exact hNne (Subgroup.eq_top_of_card_eq N (by rw [heq, hcard]))
    have hNcases : Nat.card N = 24 ∨ Nat.card N = 88 := by
      obtain ⟨d, hd⟩ := h8dvd
      rw [hd] at hNdvd hNge hNlt
      have hd_dvd : d ∣ 33 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
      have hd_cases : d = 3 ∨ d = 11 := by
        obtain ⟨r, hr⟩ := hd_dvd
        have hr_cases : r = 3 ∨ r = 11 := by
          have hr_le : r ≤ 16 := by nlinarith
          have hr_ge : 2 ≤ r := by nlinarith
          interval_cases r <;> omega
        rcases hr_cases with rfl | rfl <;> omega
      rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
    have hm := N.card_mul_index; rw [hcard] at hm
    rcases hNcases with h24 | h88
    · rw [h24] at hm; exact hno11 N (by omega)
    · rw [h88] at hm
      have hfac := two_mul_card_dvd_index_factorial hnc hNne
      rw [hcard, (by omega : N.index = 3)] at hfac
      exact absurd hfac (by decide)
  -- Now finish 264: every P : Sylow 2 S is nonabelian, has unique central involution z P with C_S(z P) = P,
  -- and ≥ 2 elements of order 4; all 33*1 + 33*2 = 99 elements are distinct & outside S11 ∪ S3 ∪ {1},
  -- plus ≥ 1 extra element of P_0 gives 120 + 44 + 1 + 99 + 1 = 265 > 264!
  have hPnc : ∀ P : Sylow 2 S, ¬ IsMulCommutative P := by
    intro P hc
    apply not_normalizer_le_centralizer_of_simple (p := 2) hnc (by rw [hcard]; decide) P
    have hNcard : Nat.card (Subgroup.normalizer (P : Set S)) = 8 := by
      have hm := (Subgroup.normalizer (P : Set S)).card_mul_index
      rw [← Sylow.card_eq_index_normalizer P, h2eq, hcard] at hm; omega
    have hNeq : Subgroup.normalizer (P : Set S) = (P : Subgroup S) :=
      (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by
        change Nat.card (Subgroup.normalizer (P : Set S)) ≤ Nat.card (P : Subgroup S)
        rw [h2card P, hNcard])).symm
    rw [hNeq]
    intro x hx; rw [Subgroup.mem_centralizer_iff]; intro y hy
    exact congrArg Subtype.val (hc.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  -- For each P, pick its unique central involution z P, and show C_S(z P) = P (so z P is injective in P!).
  have hCz_eq : ∀ (P : Sylow 2 S) (z : S), z ∈ (P : Subgroup S) → z ≠ 1 →
      (∀ x ∈ (P : Subgroup S), x * z = z * x) →
      Subgroup.centralizer ({z} : Set S) = (P : Subgroup S) := by
    intro P z hzP hz1 hcomm
    let C := Subgroup.centralizer ({z} : Set S)
    have hPleC : (P : Subgroup S) ≤ C := by
      intro x hx; rw [Subgroup.mem_centralizer_iff]; intro y hy
      rw [Set.mem_singleton_iff] at hy; subst hy; exact (hcomm x hx).symm
    have h8dvd : 8 ∣ Nat.card C := by rw [← h2card P]; exact Subgroup.card_dvd_of_le hPleC
    have hCdvd : Nat.card C ∣ 264 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card C
    have hCne : C ≠ ⊤ := by
      intro htop
      have hzC : z ∈ Subgroup.center S := by
        rw [Subgroup.mem_center_iff]; intro g
        have hg : g ∈ C := by rw [htop]; trivial
        exact (Subgroup.mem_centralizer_iff.mp hg z rfl).symm
      have hZne : Subgroup.center S ≠ ⊥ := fun hbot => hz1 (Subgroup.mem_bot.mp (hbot ▸ hzC))
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (inferInstance : (Subgroup.center S).Normal) with hbot | hZtop
      · exact hZne hbot
      · apply hnc; refine ⟨⟨fun a b => ?_⟩⟩
        have ha : a ∈ Subgroup.center S := by rw [hZtop]; trivial
        exact (Subgroup.mem_center_iff.mp ha b).symm
    have hClt : Nat.card C < 264 := by
      by_contra hge'; have heq : Nat.card C = 264 := by
        have := Nat.le_of_dvd (by decide) hCdvd; omega
      exact hCne (Subgroup.eq_top_of_card_eq C (by rw [heq, hcard]))
    have hC8 : Nat.card C = 8 := by
      have hcases : Nat.card C = 8 ∨ Nat.card C = 24 ∨ Nat.card C = 88 := by
        obtain ⟨d, hd⟩ := h8dvd
        rw [hd] at hCdvd hClt
        have hd_dvd : d ∣ 33 := by obtain ⟨r, hr⟩ := hCdvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 33 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 1 ∨ d = 3 ∨ d = 11 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl | rfl <;> (rw [hd]; decide)
      have hm := C.card_mul_index; rw [hcard] at hm
      rcases hcases with h8 | h24 | h88
      · exact h8
      · rw [h24] at hm; exact absurd (by omega : C.index = 11) (hno11 C)
      · rw [h88] at hm
        exfalso
        have hfac := two_mul_card_dvd_index_factorial hnc hCne
        rw [hcard, (by omega : C.index = 3)] at hfac
        exact absurd hfac (by decide)
    exact (Subgroup.eq_of_le_of_card_ge hPleC (by rw [h2card P, hC8])).symm
  -- Count elements in ⋃_{P : Sylow 2 S} {g ∈ P | orderOf g = 4 ∨ g = z P}:
  let ord4Set (P : Sylow 2 S) : Finset S :=
    Finset.univ.filter fun g : S => g ∈ (P : Subgroup S) ∧ orderOf g = 4
  let zOf (P : Sylow 2 S) : S :=
    ((order8_nonabelian_structure (h2card P) (hPnc P)).1.choose : P).1
  have hzOf_mem : ∀ P : Sylow 2 S, zOf P ∈ (P : Subgroup S) := fun P =>
    ((order8_nonabelian_structure (h2card P) (hPnc P)).1.choose : P).2
  have hzOf_ord : ∀ P : Sylow 2 S, orderOf (zOf P) = 2 := fun P => by
    have h := (order8_nonabelian_structure (h2card P) (hPnc P)).1.choose_spec.2.1
    simpa [zOf, Subgroup.orderOf_mk] using h
  have hzOf_cent : ∀ P : Sylow 2 S, ∀ x ∈ (P : Subgroup S), x * zOf P = zOf P * x := fun P x hx => by
    have h := (order8_nonabelian_structure (h2card P) (hPnc P)).1.choose_spec.1
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp h ⟨x, hx⟩)
  let piece (P : Sylow 2 S) : Finset S := insert (zOf P) (ord4Set P)
  have hpiece_card : ∀ P : Sylow 2 S, 3 ≤ (piece P).card := by
    intro P
    have hnot : zOf P ∉ ord4Set P := by
      simp [ord4Set, hzOf_ord P]
    rw [Finset.card_insert_of_notMem hnot]
    have h2le : 2 ≤ (ord4Set P).card := by
      have h := (order8_nonabelian_structure (h2card P) (hPnc P)).2
      let f : {x : P // orderOf x = 4} → {g : S // g ∈ ord4Set P} := fun x =>
        ⟨x.1.1, by simp [ord4Set, ← Subgroup.orderOf_mk x.1.1 x.1.2, x.2]⟩
      have hfinj : Function.Injective f := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun u => u.1) hab))
      have hle := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_subtype] at hle
      have : (Finset.univ.filter fun g : S => g ∈ ord4Set P).card = (ord4Set P).card := by
        congr 1; ext g; simp
      rw [this] at hle
      exact h.trans hle
    omega
  have hpiece_disj : ∀ P Q : Sylow 2 S, P ≠ Q → Disjoint (piece P) (piece Q) := by
    intro P Q hPQ
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    have hne1 : g ≠ 1 := by
      rcases Finset.mem_insert.mp hgP with rfl | h4
      · intro h1; have := hzOf_ord P; rw [h1, orderOf_one] at this; omega
      · simp only [ord4Set, Finset.mem_filter, Finset.mem_univ, true_and] at h4
        intro h1; rw [h1, orderOf_one] at h4; omega
    have hgPmem : g ∈ (P : Subgroup S) := by
      rcases Finset.mem_insert.mp hgP with rfl | h4
      · exact hzOf_mem P
      · exact (Finset.mem_filter.mp h4).2.1
    have hgQmem : g ∈ (Q : Subgroup S) := by
      rcases Finset.mem_insert.mp hgQ with rfl | h4
      · exact hzOf_mem Q
      · exact (Finset.mem_filter.mp h4).2.1
    -- If g has order 4, then ⟨g⟩ ≤ P ∩ Q has order 4 > 2, contradicting hdisj2!
    rcases Finset.mem_insert.mp hgP with rfl | h4P
    · -- g = zOf P, and also g ∈ Q. In fact g cannot have order 4, so g = zOf Q!
      rcases Finset.mem_insert.mp hgQ with hzeq | h4Q
      · have hCP := hCz_eq P (zOf P) (hzOf_mem P) hne1 (hzOf_cent P)
        have hCQ := hCz_eq Q (zOf Q) (hzOf_mem Q) (by rwa [← hzeq]) (hzOf_cent Q)
        rw [← hzeq] at hCQ
        exact hPQ (Sylow.ext (by ext x; have := hCP.symm.trans hCQ; simp [this]))
      · have := (Finset.mem_filter.mp h4Q).2.2
        have := hzOf_ord P; omega
    · have hord4 : orderOf g = 4 := (Finset.mem_filter.mp h4P).2.2
      have hd4 : 4 ∣ Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) := by
        let J : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
        have h := orderOf_dvd_natCard (⟨g, ⟨hgPmem, hgQmem⟩⟩ : J)
        have ho : orderOf (⟨g, ⟨hgPmem, hgQmem⟩⟩ : J) = orderOf g := Subgroup.orderOf_mk (H := J) g _
        rw [ho, hord4] at h
        exact h
      have hle4 := Nat.le_of_dvd Nat.card_pos hd4
      have := hdisj2 P Q hPQ; omega
  let S2 : Finset S := Finset.univ.biUnion piece
  have hS2_card : 99 ≤ S2.card := by
    rw [Finset.card_biUnion (fun P _ Q _ hPQ => hpiece_disj P Q hPQ)]
    have hsum : ∑ _P : Sylow 2 S, 3 ≤ ∑ P : Sylow 2 S, (piece P).card :=
      Finset.sum_le_sum fun P _ => hpiece_card P
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, h2eq] at hsum
    omega
  -- Show S2 has at least 100 elements (or ∃ extra non-identity element of some P₀ not in S2)!
  -- Because for any P₀ : Sylow 2 S, |P₀| = 8, so either |ord4Set P₀| ≥ 3 (then |piece P₀| ≥ 4 → |S2| ≥ 100)
  -- or |ord4Set P₀| = 2, so ∃ y ∈ P₀ with y ≠ 1 ∧ y ≠ zOf P₀ ∧ orderOf y ≠ 4 (orderOf y = 2), and y ∉ S2!
  obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 2 S))
  have hex_extra : 100 ≤ (S2 ∪ (Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) ∧ g ≠ 1)).card := by
    by_cases h4ge3 : 3 ≤ (ord4Set P0).card
    · have hp4 : 4 ≤ (piece P0).card := by
        rw [Finset.card_insert_of_notMem (by simp [ord4Set, hzOf_ord P0])]; omega
      have hS2_100 : 100 ≤ S2.card := by
        rw [Finset.card_biUnion (fun P _ Q _ hPQ => hpiece_disj P Q hPQ)]
        have hsplit := Finset.add_sum_erase Finset.univ (fun P : Sylow 2 S => (piece P).card) (Finset.mem_univ P0)
        have hrest : (Finset.univ.erase P0).card * 3 ≤ ∑ P ∈ Finset.univ.erase P0, (piece P).card := by
          calc (Finset.univ.erase P0).card * 3 = ∑ _P ∈ Finset.univ.erase P0, 3 := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ P ∈ Finset.univ.erase P0, (piece P).card :=
                Finset.sum_le_sum fun P _ => hpiece_card P
        have hc_erase : (Finset.univ.erase P0).card = 32 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ P0), Finset.card_univ,
            ← Nat.card_eq_fintype_card, h2eq]
        omega
      exact hS2_100.trans (Finset.card_le_card Finset.subset_union_left)
    · -- |ord4Set P0| ≤ 2, so |piece P0| ≤ 3, while |P0 \ {1}| = 7, so ∃ y ∈ P0 \ {1} with y ∉ piece P0!
      have hp_le3 : (piece P0).card ≤ 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ord4Set, hzOf_ord P0])]; omega
      let sP0 : Finset S := Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) ∧ g ≠ 1
      have hsP0_card : sP0.card = 7 := by
        have h1 : (1 : S) ∈ Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) := by simp
        have hsplit : sP0 = (Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S)).erase 1 := by
          ext g; simp [sP0, and_comm]
        rw [hsplit, Finset.card_erase_of_mem h1]
        have := h2card P0; rw [Nat.card_eq_fintype_card] at this
        simpa [Fintype.card_subtype] using this
      have hex_y : ∃ y ∈ sP0, y ∉ piece P0 := by
        by_contra h
        push Not at h
        have := Finset.card_le_card h
        omega
      obtain ⟨y, hyP0, hynPiece⟩ := hex_y
      -- Show y ∉ S2!
      have hynS2 : y ∉ S2 := by
        intro hyS2
        simp only [S2, Finset.mem_biUnion, Finset.mem_univ, true_and] at hyS2
        obtain ⟨Q, hyQ⟩ := hyS2
        have hQP0 : Q ≠ P0 := fun h => hynPiece (h ▸ hyQ)
        have hyP0mem : y ∈ (P0 : Subgroup S) := (Finset.mem_filter.mp hyP0).2.1
        have hy1 : y ≠ 1 := (Finset.mem_filter.mp hyP0).2.2
        rcases Finset.mem_insert.mp hyQ with rfl | h4Q
        · -- y = zOf Q ∈ P0, so C_S(zOf Q) = Q, wait: in P0 of order 8, |C_{P0}(y)| ≥ 4!
          have hCy_ge4 : 4 ≤ Nat.card ((P0 : Subgroup S) ⊓ Subgroup.centralizer ({zOf Q} : Set S) : Subgroup S) := by
            -- Z(P0) and ⟨zOf Q⟩ are distinct order-2 subgroups of P0 centralizing zOf Q!
            have hne_z : zOf P0 ≠ zOf Q := fun h => hynPiece (h ▸ Finset.mem_insert_self _ _)
            let s4 : Finset S := {1, zOf P0, zOf Q, zOf P0 * zOf Q}
            have h1a : (1 : S) ≠ zOf P0 := fun h => by have := hzOf_ord P0; rw [← h, orderOf_one] at this; omega
            have h1b : (1 : S) ≠ zOf Q := fun h => hy1 h.symm
            have h1c : (1 : S) ≠ zOf P0 * zOf Q := by
              intro h
              have hinv : zOf Q = (zOf P0)⁻¹ := eq_inv_of_mul_eq_one_right h.symm
              have hsq : zOf P0 * zOf P0 = 1 := by have h := pow_orderOf_eq_one (zOf P0); rw [hzOf_ord P0, sq] at h; exact h
              have heq : zOf P0 = (zOf P0)⁻¹ := eq_inv_of_mul_eq_one_right hsq
              exact hne_z (heq.trans hinv.symm)
            have hac : zOf P0 ≠ zOf P0 * zOf Q := fun h =>
              h1b ((mul_left_cancel (a := zOf P0) (by simpa using h)))
            have hbc : zOf Q ≠ zOf P0 * zOf Q := fun h =>
              h1a ((mul_right_cancel (b := zOf Q) (by simpa using h)))
            have hs4_card : s4.card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hbc]
              · simp [hne_z, hac]
              · simp [h1a, h1b, h1c]
            have hsub : s4 ⊆ Finset.univ.filter fun g : S =>
                g ∈ ((P0 : Subgroup S) ⊓ Subgroup.centralizer ({zOf Q} : Set S) : Subgroup S) := by
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hcomm_pq : zOf P0 * zOf Q = zOf Q * zOf P0 := (hzOf_cent P0 (zOf Q) hyP0mem).symm
              simp only [s4, Finset.mem_insert, Finset.mem_singleton] at hg
              rcases hg with rfl | rfl | rfl | rfl
              · exact Subgroup.one_mem _
              · exact ⟨hzOf_mem P0, Subgroup.mem_centralizer_iff.mpr fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; exact hcomm_pq.symm⟩
              · exact ⟨hyP0mem, Subgroup.mem_centralizer_iff.mpr fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; rfl⟩
              · exact ⟨(P0 : Subgroup S).mul_mem (hzOf_mem P0) hyP0mem,
                  Subgroup.mem_centralizer_iff.mpr fun u hu => by
                    rw [Set.mem_singleton_iff] at hu; subst hu
                    calc zOf Q * (zOf P0 * zOf Q) = (zOf Q * zOf P0) * zOf Q := by group
                      _ = (zOf P0 * zOf Q) * zOf Q := by rw [← hcomm_pq]⟩
            have hle := Finset.card_le_card hsub
            rw [hs4_card] at hle
            simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hle
          have hCQ := hCz_eq Q (zOf Q) (hzOf_mem Q) hy1 (hzOf_cent Q)
          rw [hCQ] at hCy_ge4
          have := hdisj2 P0 Q hQP0.symm
          omega
        · have hord4 : orderOf y = 4 := (Finset.mem_filter.mp h4Q).2.2
          exact hynPiece (Finset.mem_insert_of_mem (by simp [ord4Set, hyP0mem, hord4]))
      have hsub : insert y S2 ⊆ S2 ∪ sP0 := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hgS2
        · exact Finset.mem_union_right _ hyP0
        · exact Finset.mem_union_left _ hgS2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hynS2] at hle
      change 100 ≤ (S2 ∪ sP0).card; omega
  -- Now S11, S3, S2 ∪ sP0, and {1} are pairwise disjoint! 120 + 44 + 100 + 1 = 265 > 264!
  let S2' := S2 ∪ (Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) ∧ g ≠ 1)
  have hS2'_ord : ∀ g ∈ S2', g ≠ 1 ∧ orderOf g ∣ 8 := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg2 | hgP0
    · simp only [S2, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg2
      obtain ⟨P, hgP⟩ := hg2
      rcases Finset.mem_insert.mp hgP with rfl | h4
      · refine ⟨fun h1 => by have := hzOf_ord P; rw [h1, orderOf_one] at this; omega, ?_⟩
        rw [hzOf_ord P]; decide
      · simp only [ord4Set, Finset.mem_filter, Finset.mem_univ, true_and] at h4
        refine ⟨fun h1 => by rw [h1, orderOf_one] at h4; omega, ?_⟩
        rw [h4.2]; decide
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP0
      refine ⟨hgP0.2, ?_⟩
      have := orderOf_dvd_natCard (⟨g, hgP0.1⟩ : (P0 : Subgroup S))
      rwa [Subgroup.orderOf_mk, h2card P0] at this
  have hdisj_113_2 : Disjoint (S11 ∪ S3) S2' := by
    rw [Finset.disjoint_left]
    intro g hg113 hg2
    obtain ⟨hne1, hd8⟩ := hS2'_ord g hg2
    rcases Finset.mem_union.mp hg113 with hg11 | hg3
    · simp only [S11, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg11
      obtain ⟨R, hR, _⟩ := hg11
      have hd11 : orderOf g ∣ 11 := by
        have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
        rwa [Subgroup.orderOf_mk, h11card R] at this
      exact hne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd11 hd8)))
    · simp only [S3, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg3
      obtain ⟨R, hR, _⟩ := hg3
      have hd3 : orderOf g ∣ 3 := by
        have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
        rwa [Subgroup.orderOf_mk, h3card R] at this
      exact hne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd3 hd8)))
  have h1_not : (1 : S) ∉ (S11 ∪ S3) ∪ S2' := by
    intro h1
    rcases Finset.mem_union.mp h1 with h113 | h2
    · rcases Finset.mem_union.mp h113 with h11 | h3
      · simp [S11] at h11
      · simp [S3] at h3
    · exact (hS2'_ord 1 h2).1 rfl
  have hle : (insert (1 : S) ((S11 ∪ S3) ∪ S2')).card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem h1_not, Finset.card_union_of_disjoint hdisj_113_2,
    Finset.card_union_of_disjoint hdisj113, hc11, hc3, ← Nat.card_eq_fintype_card, hcard] at hle
  change 100 ≤ S2'.card at hex_extra
  omega

private lemma no_simple_280 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 280) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h5card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P => by
    simpa using sylow_card_of_pow (p := 5) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h7card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa using sylow_card_of_pow (p := 7) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 3) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h5gt, h5dvd, h5mod, _⟩ := sylow_count_spec (p := 5) hnc (by rw [hcard]; decide)
  have hfac5 : (Nat.card S).factorization 5 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac5, hcard] at h5dvd
  have h5eq : Nat.card (Sylow 5 S) = 56 := by
    have hle := Nat.le_of_dvd (by decide) h5dvd
    interval_cases h : Nat.card (Sylow 5 S) <;> omega
  obtain ⟨h7gt, h7dvd, h7mod, _⟩ := sylow_count_spec (p := 7) hnc (by rw [hcard]; decide)
  have hfac7 : (Nat.card S).factorization 7 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac7, hcard] at h7dvd
  have h7eq : Nat.card (Sylow 7 S) = 8 := by
    have hle := Nat.le_of_dvd (by decide) h7dvd
    interval_cases h : Nat.card (Sylow 7 S) <;> omega
  let S5 : Finset S := Finset.univ.biUnion fun P : Sylow 5 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  let S7 : Finset S := Finset.univ.biUnion fun P : Sylow 7 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc5 : S5.card = 224 := by rw [card_sUnion_sylow_prime h5card, h5eq]
  have hc7 : S7.card = 48 := by rw [card_sUnion_sylow_prime h7card, h7eq]
  have hdisj57 := disjoint_p_q_elements (p := 5) (q := 7) (a := 1) (b := 1) (by decide)
    (fun P => by rw [h5card P]; rfl) (fun Q => by rw [h7card Q]; rfl)
  have h2gt := one_lt_card_sylow_of_simple (p := 2) hnc (by rw [hcard]; decide)
  obtain ⟨P, Q, hPQ⟩ := Finite.one_lt_card_iff_nontrivial.mp h2gt
  have hne : ∃ g : S, g ∈ (Q : Subgroup S) ∧ g ∉ (P : Subgroup S) := by
    by_contra h; push Not at h
    exact hPQ (Sylow.ext (by
      have heq := Subgroup.eq_of_le_of_card_ge h (by rw [h2card P, h2card Q])
      ext x; simp [heq]))
  obtain ⟨g0, hg0Q, hg0nP⟩ := hne
  let sP : Finset S := Finset.univ.filter fun g => g ∈ (P : Subgroup S)
  let sP' : Finset S := insert g0 sP
  have hcP' : sP'.card = 9 := by
    have hcP : sP.card = 8 := by
      have := h2card P; rw [Nat.card_eq_fintype_card] at this
      simpa [sP, Fintype.card_subtype] using this
    rw [Finset.card_insert_of_notMem (by simp [sP, hg0nP]), hcP]
  have hdisj : Disjoint (S5 ∪ S7) sP' := by
    rw [Finset.disjoint_left]
    intro g hg57 hgP
    have hd8 : orderOf g ∣ 8 := by
      rcases Finset.mem_insert.mp hgP with rfl | hgP'
      · have := orderOf_dvd_natCard (⟨g, hg0Q⟩ : (Q : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card Q] at this
      · simp only [sP, Finset.mem_filter, Finset.mem_univ, true_and] at hgP'
        have := orderOf_dvd_natCard (⟨g, hgP'⟩ : (P : Subgroup S))
        rwa [Subgroup.orderOf_mk, h2card P] at this
    rcases Finset.mem_union.mp hg57 with hg5 | hg7
    · simp only [S5, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg5
      obtain ⟨R, hR, hne1⟩ := hg5
      have hd5 : orderOf g ∣ 5 := by
        have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
        rwa [Subgroup.orderOf_mk, h5card R] at this
      exact hne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd5 hd8)))
    · simp only [S7, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg7
      obtain ⟨R, hR, hne1⟩ := hg7
      have hd7 : orderOf g ∣ 7 := by
        have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
        rwa [Subgroup.orderOf_mk, h7card R] at this
      exact hne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd7 hd8)))
  have hle : ((S5 ∪ S7) ∪ sP').card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj57,
    hc5, hc7, hcP', ← Nat.card_eq_fintype_card, hcard] at hle
  omega

-- Inclusion-exclusion lower bound for a list of finsets with uniform size a and pairwise intersections ≤ b.
private lemma card_union_list_ge {α : Type*} [DecidableEq α] :
    ∀ (L : List (Finset α)) (a b : ℕ),
      (∀ s ∈ L, a ≤ s.card) →
      (∀ i j : Fin L.length, i ≠ j → (L[i] ∩ L[j]).card ≤ b) →
      L.length * a ≤ (L.foldr (· ∪ ·) ∅).card + (L.length * (L.length - 1) / 2) * b
  | [], _, _, _, _ => by simp
  | s :: L, a, b, ha, hb => by
    have hL_a : ∀ t ∈ L, a ≤ t.card := fun t ht => ha t (List.mem_cons_of_mem s ht)
    have hL_b : ∀ i j : Fin L.length, i ≠ j → (L[i] ∩ L[j]).card ≤ b := fun i j hij =>
      hb i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    have ih := card_union_list_ge L a b hL_a hL_b
    let U := L.foldr (· ∪ ·) ∅
    have hs_inter : (s ∩ U).card ≤ L.length * b := by
      have hsub : s ∩ U ⊆ (List.finRange L.length).foldr (fun i acc => (s ∩ L[i]) ∪ acc) ∅ := by
        intro x hx
        rw [Finset.mem_inter] at hx
        have hmemL : ∃ i : Fin L.length, x ∈ L[i] := by
          clear ih hL_a hL_b ha hb
          induction L with
          | nil => simp [U] at hx
          | cons t ts ihL =>
            simp only [U, List.foldr_cons, Finset.mem_union] at hx
            rcases hx.2 with hxt | hxts
            · exact ⟨⟨0, by simp⟩, hxt⟩
            · obtain ⟨i, hi⟩ := ihL ⟨hx.1, hxts⟩
              exact ⟨i.succ, hi⟩
        obtain ⟨i, hi⟩ := hmemL
        have hfold : ∀ (l : List (Fin L.length)), i ∈ l →
            x ∈ l.foldr (fun j acc => (s ∩ L[j]) ∪ acc) ∅ := by
          intro l hil
          induction l with
          | nil => simp at hil
          | cons j js ih' =>
            simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hil with rfl | hmem
            · exact Or.inl (Finset.mem_inter.mpr ⟨hx.1, hi⟩)
            · exact Or.inr (ih' hmem)
        exact hfold _ (List.mem_finRange i)
      have hfold_le : ∀ (l : List (Fin L.length)),
          (l.foldr (fun j acc => (s ∩ L[j]) ∪ acc) ∅).card ≤ l.length * b := by
        intro l
        induction l with
        | nil => simp
        | cons j js ih' =>
          simp only [List.foldr_cons, List.length_cons]
          have hj : (s ∩ L[j]).card ≤ b :=
            hb ⟨0, by simp⟩ j.succ (by intro h; have := congrArg Fin.val h; simp at this)
          calc ((s ∩ L[j]) ∪ js.foldr (fun j acc => (s ∩ L[j]) ∪ acc) ∅).card
              ≤ (s ∩ L[j]).card + (js.foldr (fun j acc => (s ∩ L[j]) ∪ acc) ∅).card :=
                Finset.card_union_le _ _
            _ ≤ b + js.length * b := Nat.add_le_add hj ih'
            _ = (js.length + 1) * b := by ring
      calc (s ∩ U).card
          ≤ ((List.finRange L.length).foldr (fun i acc => (s ∩ L[i]) ∪ acc) ∅).card :=
            Finset.card_le_card hsub
        _ ≤ (List.finRange L.length).length * b := hfold_le _
        _ = L.length * b := by rw [List.length_finRange]
    have hcard_u : (s ∪ U).card + (s ∩ U).card = s.card + U.card := Finset.card_union_add_card_inter s U
    have hsa : a ≤ s.card := ha s (List.mem_cons_self)
    have htri : (L.length + 1) * L.length / 2 = L.length * (L.length - 1) / 2 + L.length := by
      cases hn : L.length with
      | zero => simp
      | succ k =>
        change (k + 1 + 1) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1)
        have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
        rw [h1, Nat.add_mul_div_right _ _ (by decide)]
    simp only [List.length_cons, List.foldr_cons, Nat.add_sub_cancel]
    rw [htri, add_mul]
    nlinarith

set_option maxHeartbeats 600000 in
private lemma no_simple_288 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 288) : False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 32 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 5) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h3card : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 2) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h2gt, h2dvd, h2mod, h2fac⟩ := sylow_count_spec (p := 2) hnc (by rw [hcard]; decide)
  have hfac2 : (Nat.card S).factorization 2 = 5 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac2, hcard] at h2dvd; rw [hcard] at h2fac
  have h2eq : Nat.card (Sylow 2 S) = 9 := by
    have hle := Nat.le_of_dvd (by decide) h2dvd
    have hc : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 9 := by
      interval_cases h : Nat.card (Sylow 2 S) <;> omega
    rcases hc with h3 | h9
    · rw [h3] at h2fac; exact absurd h2fac (by decide)
    · exact h9
  obtain ⟨h3gt, h3dvd, h3mod, h3fac⟩ := sylow_count_spec (p := 3) hnc (by rw [hcard]; decide)
  have hfac3 : (Nat.card S).factorization 3 = 2 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac3, hcard] at h3dvd; rw [hcard] at h3fac
  have h3eq : Nat.card (Sylow 3 S) = 16 := by
    have hle := Nat.le_of_dvd (by decide) h3dvd
    have hc : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 16 := by
      interval_cases h : Nat.card (Sylow 3 S) <;> omega
    rcases hc with h4 | h16
    · rw [h4] at h3fac; exact absurd h3fac (by decide)
    · exact h16
  -- Step 1: Every two distinct Sylow 2-subgroups intersect in order ≤ 4!
  have hdisj2 : ∀ P Q : Sylow 2 S, P ≠ Q → Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ≤ 4 := by
    -- Pick a maximal intersection M = P ∩ Q of two distinct Sylow 2-subgroups of card ≥ 8.
    by_contra h
    push Not at h
    have hex_max : ∃ k : ℕ, 8 ≤ k ∧ k < 32 ∧
        (∃ P Q : Sylow 2 S, P ≠ Q ∧ Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) = k) ∧
        (∀ P Q : Sylow 2 S, P ≠ Q → Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ≤ k) := by
      by_cases h16 : ∃ P Q : Sylow 2 S, P ≠ Q ∧ Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) = 16
      · refine ⟨16, by decide, by decide, h16, fun P Q hPQ => ?_⟩
        have hd : Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ∣ 32 := by
          rw [← h2card P]; exact Subgroup.card_dvd_of_le inf_le_left
        have hne32 : Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ≠ 32 := by
          intro h32
          have hP := Subgroup.eq_of_le_of_card_ge (H := (P : Subgroup S) ⊓ (Q : Subgroup S))
            inf_le_left (by rw [h32, h2card P])
          have hQ := Subgroup.eq_of_le_of_card_ge (H := (P : Subgroup S) ⊓ (Q : Subgroup S))
            inf_le_right (by rw [h32, h2card Q])
          exact hPQ (Sylow.ext (by ext x; have := hP.symm.trans hQ; simp [this]))
        have hle := Nat.le_of_dvd (by decide) hd
        interval_cases h0 : Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) <;> omega
      · push Not at h16
        obtain ⟨P, Q, hPQ, hgt4⟩ := h
        have h8 : Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) = 8 := by
          have hd : Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ∣ 32 := by
            rw [← h2card P]; exact Subgroup.card_dvd_of_le inf_le_left
          have hne32 : Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ≠ 32 := by
            intro h32
            have hP := Subgroup.eq_of_le_of_card_ge (H := (P : Subgroup S) ⊓ (Q : Subgroup S))
              inf_le_left (by rw [h32, h2card P])
            have hQ := Subgroup.eq_of_le_of_card_ge (H := (P : Subgroup S) ⊓ (Q : Subgroup S))
              inf_le_right (by rw [h32, h2card Q])
            exact hPQ (Sylow.ext (by ext x; have := hP.symm.trans hQ; simp [this]))
          have hne16 := h16 P Q hPQ
          have hle := Nat.le_of_dvd (by decide) hd
          interval_cases h0 : Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) <;> omega
        refine ⟨8, by decide, by decide, ⟨P, Q, hPQ, h8⟩, fun A B hAB => ?_⟩
        have hd : Nat.card ((A : Subgroup S) ⊓ (B : Subgroup S) : Subgroup S) ∣ 32 := by
          rw [← h2card A]; exact Subgroup.card_dvd_of_le inf_le_left
        have hne32 : Nat.card ((A : Subgroup S) ⊓ (B : Subgroup S) : Subgroup S) ≠ 32 := by
          intro h32
          have hA := Subgroup.eq_of_le_of_card_ge (H := (A : Subgroup S) ⊓ (B : Subgroup S))
            inf_le_left (by rw [h32, h2card A])
          have hB := Subgroup.eq_of_le_of_card_ge (H := (A : Subgroup S) ⊓ (B : Subgroup S))
            inf_le_right (by rw [h32, h2card B])
          exact hAB (Sylow.ext (by ext x; have := hA.symm.trans hB; simp [this]))
        have hne16 := h16 A B hAB
        have hle := Nat.le_of_dvd (by decide) hd
        interval_cases h0 : Nat.card ((A : Subgroup S) ⊓ (B : Subgroup S) : Subgroup S) <;> omega
    obtain ⟨k, hk8, hk32, ⟨P, Q, hPQ, hIcard⟩, hmax⟩ := hex_max
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    let N := Subgroup.normalizer (I : Set S)
    -- In a p-group (nilpotent!), any proper subgroup H < P satisfies H < N_P(H)!
    have hNP_gt : k < Nat.card ((P : Subgroup S) ⊓ N : Subgroup S) := by
      have hPnil : Group.IsNilpotent P :=
        (IsPGroup.of_card (p := 2) (n := 5) (by rw [h2card P]; rfl)).isNilpotent
      have hcond := Group.normalizerCondition_of_isNilpotent (G := P)
      let IP : Subgroup P := I.subgroupOf (P : Subgroup S)
      have hIP_card : Nat.card IP = k := by
        rw [card_subgroupOf_eq inf_le_left, hIcard]
      have hIP_lt : IP < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        rw [htop, Subgroup.card_top, h2card P] at hIP_card; omega
      have hlt := hcond IP hIP_lt
      have hcard_lt : Nat.card IP < Nat.card (Subgroup.normalizer (IP : Set P)) :=
        card_lt_of_lt hlt
      have hle_PN : Nat.card (Subgroup.normalizer (IP : Set P)) ≤ Nat.card ((P : Subgroup S) ⊓ N : Subgroup S) := by
        let f : Subgroup.normalizer (IP : Set P) → ((P : Subgroup S) ⊓ N : Subgroup S) := fun x =>
          ⟨x.1.1, x.1.2, by
            change x.1.1 ∈ Subgroup.normalizer (I : Set S)
            rw [Subgroup.mem_normalizer_iff]
            intro y
            have hx := Subgroup.mem_normalizer_iff.mp x.2
            constructor
            · intro hy
              exact (hx ⟨y, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩).mp hy
            · intro hy
              have hyP : y ∈ (P : Subgroup S) := by
                have h1 : x.1.1 * y * x.1.1⁻¹ ∈ (P : Subgroup S) := (inf_le_left : I ≤ (P : Subgroup S)) hy
                have h2 := (P : Subgroup S).mul_mem ((P : Subgroup S).mul_mem ((P : Subgroup S).inv_mem x.1.2) h1) x.1.2
                simpa [mul_assoc] using h2
              exact (hx ⟨y, hyP⟩).mpr hy⟩
        have hfinj : Function.Injective f := fun a b hab =>
          Subtype.ext (Subtype.ext (congrArg (fun u => u.1) hab))
        exact Nat.card_le_card_of_injective f hfinj
      omega
    have hNQ_gt : k < Nat.card ((Q : Subgroup S) ⊓ N : Subgroup S) := by
      have hQnil : Group.IsNilpotent Q :=
        (IsPGroup.of_card (p := 2) (n := 5) (by rw [h2card Q]; rfl)).isNilpotent
      have hcond := Group.normalizerCondition_of_isNilpotent (G := Q)
      let IQ : Subgroup Q := I.subgroupOf (Q : Subgroup S)
      have hIQ_card : Nat.card IQ = k := by
        rw [card_subgroupOf_eq inf_le_right, hIcard]
      have hIQ_lt : IQ < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop; rw [htop, Subgroup.card_top, h2card Q] at hIQ_card; omega
      have hcard_lt : Nat.card IQ < Nat.card (Subgroup.normalizer (IQ : Set Q)) :=
        card_lt_of_lt (hcond IQ hIQ_lt)
      have hle_QN : Nat.card (Subgroup.normalizer (IQ : Set Q)) ≤ Nat.card ((Q : Subgroup S) ⊓ N : Subgroup S) := by
        let f : Subgroup.normalizer (IQ : Set Q) → ((Q : Subgroup S) ⊓ N : Subgroup S) := fun x =>
          ⟨x.1.1, x.1.2, by
            change x.1.1 ∈ Subgroup.normalizer (I : Set S)
            rw [Subgroup.mem_normalizer_iff]; intro y
            have hx := Subgroup.mem_normalizer_iff.mp x.2
            constructor
            · intro hy; exact (hx ⟨y, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩).mp hy
            · intro hy
              have hyQ : y ∈ (Q : Subgroup S) := by
                have h1 : x.1.1 * y * x.1.1⁻¹ ∈ (Q : Subgroup S) := (inf_le_right : I ≤ (Q : Subgroup S)) hy
                have h2 := (Q : Subgroup S).mul_mem ((Q : Subgroup S).mul_mem ((Q : Subgroup S).inv_mem x.1.2) h1) x.1.2
                simpa [mul_assoc] using h2
              exact (hx ⟨y, hyQ⟩).mpr hy⟩
        exact Nat.card_le_card_of_injective f fun a b hab =>
          Subtype.ext (Subtype.ext (congrArg (fun u => u.1) hab))
      omega
    -- Neither P ⊓ N nor Q ⊓ N can lie in a common Sylow 2-subgroup R of S (contradicts maximality of k!).
    -- Hence N is NOT a 2-group, and 2*k ∣ |N| ∣ 288, so 16 ∣ |N| and 3 ∣ |N| → |N| ∈ {48, 96, 144} → index ≤ 6!
    have h16dvd : 16 ∣ Nat.card N := by
      have hd1 : Nat.card ((P : Subgroup S) ⊓ N : Subgroup S) ∣ 32 := by
        rw [← h2card P]; exact Subgroup.card_dvd_of_le inf_le_left
      have hd2 : Nat.card ((P : Subgroup S) ⊓ N : Subgroup S) ∣ Nat.card N :=
        Subgroup.card_dvd_of_le inf_le_right
      have hge16 : 16 ∣ Nat.card ((P : Subgroup S) ⊓ N : Subgroup S) := by
        have hle := Nat.le_of_dvd (by decide) hd1
        interval_cases h0 : Nat.card ((P : Subgroup S) ⊓ N : Subgroup S) <;> omega
      exact hge16.trans hd2
    have hnot2grp : ¬ Nat.card N ∣ 32 := by
      intro hd32
      have hNpg : IsPGroup 2 N := by
        have hd25 : Nat.card N ∣ 2 ^ 5 := hd32
        rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd25 with ⟨r, _, hr⟩
        exact IsPGroup.of_card hr
      obtain ⟨R, hNleR⟩ := hNpg.exists_le_sylow
      have hPleR : (P : Subgroup S) ⊓ N ≤ (P : Subgroup S) ⊓ (R : Subgroup S) :=
        le_inf inf_le_left (inf_le_right.trans hNleR)
      have hQleR : (Q : Subgroup S) ⊓ N ≤ (Q : Subgroup S) ⊓ (R : Subgroup S) :=
        le_inf inf_le_left (inf_le_right.trans hNleR)
      by_cases hPR : P = R
      · have hQR : Q ≠ R := fun h => hPQ (hPR.trans h.symm)
        have hle := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hQleR)
        have := hmax Q R hQR; omega
      · have hle := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hPleR)
        have := hmax P R hPR; omega
    have hNdvd : Nat.card N ∣ 288 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
    have hNne : N ≠ ⊤ := by
      intro htop
      have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
      · change Nat.card I = k at hIcard; rw [hbot, Subgroup.card_bot] at hIcard; omega
      · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
    have hNlt : Nat.card N < 288 := by
      by_contra hge'; have heq : Nat.card N = 288 := by
        have := Nat.le_of_dvd (by decide) hNdvd; omega
      exact hNne (Subgroup.eq_top_of_card_eq N (by rw [heq, hcard]))
    have hNcases : Nat.card N = 48 ∨ Nat.card N = 96 ∨ Nat.card N = 144 := by
      obtain ⟨d, hd⟩ := h16dvd
      rw [hd] at hNdvd hNlt hnot2grp
      have hd_dvd : d ∣ 18 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
      have hd_le : d ≤ 18 := Nat.le_of_dvd (by decide) hd_dvd
      have hd_cases : d = 3 ∨ d = 6 ∨ d = 9 := by interval_cases d <;> omega
      rcases hd_cases with rfl | rfl | rfl <;> (rw [hd]; decide)
    have hNfac := two_mul_card_dvd_index_factorial hnc hNne
    have hm := N.card_mul_index; rw [hcard] at hm hNfac
    rcases hNcases with h48 | h96 | h144
    · rw [h48] at hm; rw [(by omega : N.index = 6)] at hNfac; exact absurd hNfac (by decide)
    · rw [h96] at hm; rw [(by omega : N.index = 3)] at hNfac; exact absurd hNfac (by decide)
    · rw [h144] at hm; rw [(by omega : N.index = 2)] at hNfac; exact absurd hNfac (by decide)
  -- Step 2: Check whether Sylow 3-subgroups are pairwise disjoint; if so, 164 + 128 + 1 = 293 > 288!
  by_cases hdisj3 : ∀ P Q : Sylow 3 S, P ≠ Q → (P : Subgroup S) ⊓ (Q : Subgroup S) = ⊥
  · -- Take 8 distinct Sylow 2-subgroups out of the 9!
    have hcard_list : (Finset.univ : Finset (Sylow 2 S)).toList.length = 9 := by
      rw [Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card, h2eq]
    let L0 : List (Sylow 2 S) := (Finset.univ : Finset (Sylow 2 S)).toList.take 8
    have hL0_len : L0.length = 8 := by simp [L0, hcard_list]
    have hL0_nd : L0.Nodup := (Finset.nodup_toList _).sublist (List.take_sublist 8 _)
    let f2 (P : Sylow 2 S) : Finset S :=
      Finset.univ.filter fun g : S => g ∈ (P : Subgroup S) ∧ g ≠ 1
    let L : List (Finset S) := L0.map f2
    have hL_len : L.length = 8 := by simp [L, hL0_len]
    have hLa : ∀ s ∈ L, 31 ≤ s.card := by
      intro s hs
      obtain ⟨P, _, rfl⟩ := List.mem_map.mp hs
      have h1 : (1 : S) ∈ Finset.univ.filter fun g : S => g ∈ (P : Subgroup S) := by simp
      have hsplit : f2 P = (Finset.univ.filter fun g : S => g ∈ (P : Subgroup S)).erase 1 := by
        ext g; simp [f2, and_comm]
      rw [hsplit, Finset.card_erase_of_mem h1]
      have := h2card P; rw [Nat.card_eq_fintype_card] at this
      have hc : (Finset.univ.filter fun g : S => g ∈ (P : Subgroup S)).card = 32 := by
        simpa [Fintype.card_subtype] using this
      omega
    have hLb : ∀ i j : Fin L.length, i ≠ j → (L[i] ∩ L[j]).card ≤ 3 := by
      intro i j hij
      have hi : i.val < L0.length := by simpa [L] using i.isLt
      have hj : j.val < L0.length := by simpa [L] using j.isLt
      have hnePQ : L0[i.val] ≠ L0[j.val] := fun heq =>
        hij (Fin.ext ((List.Nodup.getElem_inj_iff hL0_nd).mp heq))
      have hsub : L[i] ∩ L[j] ⊆ (Finset.univ.filter fun g : S =>
          g ∈ ((L0[i.val] : Subgroup S) ⊓ (L0[j.val] : Subgroup S) : Subgroup S)).erase 1 := by
        intro g hg
        obtain ⟨hg1, hg2⟩ := Finset.mem_inter.mp hg
        have hLi : L[i] = f2 L0[i.val] := List.getElem_map ..
        have hLj : L[j] = f2 L0[j.val] := List.getElem_map ..
        rw [hLi] at hg1; rw [hLj] at hg2
        simp only [f2, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
        exact Finset.mem_erase.mpr ⟨hg1.2, by simp [hg1.1, hg2.1]⟩
      have h1 : (1 : S) ∈ Finset.univ.filter fun g : S =>
          g ∈ ((L0[i.val] : Subgroup S) ⊓ (L0[j.val] : Subgroup S) : Subgroup S) := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h1] at hle
      have hcard_inf : (Finset.univ.filter fun g : S =>
          g ∈ ((L0[i.val] : Subgroup S) ⊓ (L0[j.val] : Subgroup S) : Subgroup S)).card ≤ 4 := by
        have := hdisj2 L0[i.val] L0[j.val] hnePQ
        simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using this
      omega
    have hS2_ge := card_union_list_ge L 31 3 hLa hLb
    rw [hL_len] at hS2_ge
    let S2 := L.foldr (· ∪ ·) ∅
    have hS2_164 : 164 ≤ S2.card := by
      change 8 * 31 ≤ S2.card + (8 * (8 - 1) / 2) * 3 at hS2_ge
      omega
    let S3 : Finset S := Finset.univ.biUnion fun P : Sylow 3 S =>
      @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
    have hc3 : S3.card = 128 := by rw [card_sUnion_sylow_disjoint h3card hdisj3, h3eq]
    have hS2_sub : S2 ⊆ Finset.univ.biUnion fun P : Sylow 2 S =>
        @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ := by
      intro g hg
      have hmemList : ∀ M : List (Finset S), g ∈ M.foldr (· ∪ ·) ∅ → ∃ s ∈ M, g ∈ s := fun M => by
        induction M with
        | nil => intro h; simp at h
        | cons t ts ih =>
          intro h
          simp only [List.foldr_cons, Finset.mem_union] at h
          rcases h with hgt | hgts
          · exact ⟨t, List.mem_cons_self, hgt⟩
          · obtain ⟨u, hu, hgu⟩ := ih hgts
            exact ⟨u, List.mem_cons_of_mem t hu, hgu⟩
      obtain ⟨s, hs, hgs⟩ := hmemList L hg
      obtain ⟨P, _, rfl⟩ := List.mem_map.mp hs
      have hgs' : g ∈ @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ := by
        simpa [f2] using hgs
      exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ P, hgs'⟩
    have hdisj23 : Disjoint S2 S3 :=
      Disjoint.mono_left hS2_sub (disjoint_p_q_elements (p := 2) (q := 3) (a := 5) (b := 2) (by decide)
        (fun P => by rw [h2card P]; rfl) (fun Q => by rw [h3card Q]; rfl))
    have hle : (S2 ∪ S3).card ≤ Fintype.card S := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj23, ← Nat.card_eq_fintype_card, hcard] at hle
    omega
  · -- Step 3: ∃ P ≠ Q : Sylow 3 S with I = P ∩ Q of order 3 → |N_S(I)| = 36 (index 8)!
    push Not at hdisj3
    obtain ⟨P, Q, hPQ, hne⟩ := hdisj3
    obtain ⟨hIcard, h9dvd, h27le, hPleN, hQleN⟩ := sylow_p2_inter_normalizer hPQ (h3card P) (h3card Q) hne
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    let N := Subgroup.normalizer (I : Set S)
    have hNdvd : Nat.card N ∣ 288 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
    have hNne : N ≠ ⊤ := by
      intro htop
      have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
      · exact hne hbot
      · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
    have hNlt : Nat.card N < 288 := by
      by_contra hge'; have heq : Nat.card N = 288 := by
        have := Nat.le_of_dvd (by decide) hNdvd; omega
      exact hNne (Subgroup.eq_top_of_card_eq N (by rw [heq, hcard]))
    have hN36 : Nat.card N = 36 := by
      have hcases : Nat.card N = 36 ∨ Nat.card N = 72 ∨ Nat.card N = 144 := by
        obtain ⟨d, hd⟩ := h9dvd
        rw [hd] at hNdvd h27le hNlt
        have hd_dvd : d ∣ 32 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 32 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 4 ∨ d = 8 ∨ d = 16 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl | rfl <;> (rw [hd]; decide)
      have hNfac := two_mul_card_dvd_index_factorial hnc hNne
      have hm := N.card_mul_index; rw [hcard] at hm hNfac
      rcases hcases with h36 | h72 | h144
      · exact h36
      · rw [h72] at hm; rw [(by omega : N.index = 4)] at hNfac; exact absurd hNfac (by decide)
      · rw [h144] at hm; rw [(by omega : N.index = 2)] at hNfac; exact absurd hNfac (by decide)
    have hNidx : N.index = 8 := by
      have hm := N.card_mul_index; rw [hN36, hcard] at hm; omega
    -- S acts faithfully on X = S ⧸ N (card 8) with point stabilizer of x0 = mk 1 equal to N!
    let X := S ⧸ N
    have hXcard : Nat.card X = 8 := by rw [← Subgroup.index_eq_card, hNidx]
    let _ : Fintype X := Fintype.ofFinite X
    have hXfin : Fintype.card X = 8 := by rw [← Nat.card_eq_fintype_card, hXcard]
    let x0 : X := QuotientGroup.mk 1
    have hstab_x0 : MulAction.stabilizer S x0 = N := by
      ext g
      change (QuotientGroup.mk (g * 1 : S) : X) = QuotientGroup.mk 1 ↔ g ∈ N
      rw [mul_one, QuotientGroup.eq]
      exact ⟨fun h => by simpa using N.inv_mem h, fun h => by simpa using N.inv_mem h⟩
    have hinj := action_injective_of_ne_top hNne
    -- P (order 9) acts on X (card 8), fixing x0. Count fixed points of P on X: ≡ 8 ≡ 2 (mod 3), so ≥ 2!
    -- Specifically, every P-orbit has size 1, 3, or 9; since |X| = 8 < 9, sizes are 1 or 3;
    -- sum of orbit sizes = 8 ≡ 2 (mod 3), so there are at least 2 orbits of size 1, i.e., ∃ x1 ≠ x0 fixed by P!
    have hex_x1 : ∃ x1 : X, x1 ≠ x0 ∧ ∀ g ∈ (P : Subgroup S), g • x1 = x1 := by
      let fixP : Finset X := Finset.univ.filter fun x : X => ∀ g ∈ (P : Subgroup S), g • x = x
      have hx0_fix : x0 ∈ fixP := by
        simp only [fixP, Finset.mem_filter, Finset.mem_univ, true_and]
        intro g hg
        have hg' : g ∈ MulAction.stabilizer S x0 := hstab_x0.symm ▸ hPleN hg
        exact hg'
      have hmod3 : fixP.card % 3 = 2 := by
        let _ : MulAction P X := MulAction.compHom X (P : Subgroup S).subtype
        have hPpg : IsPGroup 3 P := IsPGroup.of_card (p := 3) (n := 2) (by rw [h3card P]; rfl)
        have hcong := hPpg.card_modEq_card_fixedPoints X
        have hfix_eq : Nat.card (MulAction.fixedPoints P X) = fixP.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1; ext x
          simp only [fixP, Finset.mem_filter, Finset.mem_univ, true_and,
            MulAction.mem_fixedPoints, Subtype.forall]
          rfl
        rw [hXcard, hfix_eq] at hcong
        simpa [Nat.ModEq] using hcong.symm
      have hge2 : 2 ≤ fixP.card := by omega
      have hne_sing : fixP ≠ {x0} := fun h => by rw [h, Finset.card_singleton] at hge2; omega
      obtain ⟨x1, hx1, hx1ne⟩ : ∃ x1 ∈ fixP, x1 ≠ x0 := by
        by_contra h; push Not at h
        apply hne_sing; ext y; simp only [Finset.mem_singleton]
        exact ⟨h y, fun hy => hy ▸ hx0_fix⟩
      exact ⟨x1, hx1ne, (Finset.mem_filter.mp hx1).2⟩
    obtain ⟨x1, hx1_ne, hx1_fix⟩ := hex_x1
    -- Let O = N-orbit of x1 in X. Since P ≤ Stab_N(x1), |O| divides [N : P] = 4, so |O| ∈ {1, 2, 4}!
    let _ : MulAction N X := MulAction.compHom X N.subtype
    let O : Finset X := Finset.univ.filter fun x : X => x ∈ MulAction.orbit N x1
    have hO_card : O.card = 1 ∨ O.card = 2 ∨ O.card = 4 := by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N x1
      have hNf : Fintype.card N = 36 := by rw [← Nat.card_eq_fintype_card, hN36]
      rw [hNf] at hmul
      have hP_le_stab : 9 ∣ Fintype.card (MulAction.stabilizer N x1) := by
        have hsub : (P : Subgroup S).subgroupOf N ≤ MulAction.stabilizer N x1 := fun g hg => hx1_fix g.1 hg
        have hcardP : Nat.card ((P : Subgroup S).subgroupOf N) = 9 := by
          rw [card_subgroupOf_eq hPleN, h3card P]
        rw [← Nat.card_eq_fintype_card, ← hcardP]
        exact Subgroup.card_dvd_of_le hsub
      have hOeq : O.card = Fintype.card (MulAction.orbit N x1) := by
        rw [Fintype.card_subtype]
      rw [← hOeq] at hmul
      obtain ⟨r, hr⟩ := hP_le_stab
      rw [hr] at hmul
      have hd4 : O.card ∣ 4 := ⟨r, by nlinarith⟩
      have hpos : 0 < O.card := Finset.card_pos.mpr ⟨x1, by simp [O, MulAction.mem_orbit_self]⟩
      have hle4 := Nat.le_of_dvd (by decide) hd4
      obtain ⟨q, hq⟩ := hd4
      have hlist : O.card = 1 ∨ O.card = 2 ∨ O.card = 3 ∨ O.card = 4 := by omega
      rcases hlist with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [h] at hq; exfalso; omega
      · exact Or.inr (Or.inr h)
    -- Helper: stabilizer of any x = g • x0 has card 36.
    have hstab_card : ∀ x : X, Nat.card (MulAction.stabilizer S x) = 36 := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have heq : MulAction.stabilizer S (QuotientGroup.mk g : X) =
          Subgroup.map (MulAut.conj g).toMonoidHom N := by
        ext h
        change (QuotientGroup.mk (h * g : S) : X) = QuotientGroup.mk g ↔ _
        rw [QuotientGroup.eq]
        constructor
        · intro hh
          refine ⟨g⁻¹ * h * g, ?_, by change g * (g⁻¹ * h * g) * g⁻¹ = h; group⟩
          have := N.inv_mem hh; simpa [mul_assoc] using this
        · rintro ⟨n, hn, rfl⟩
          change (g * n * g⁻¹ * g)⁻¹ * g ∈ N
          have : (g * n * g⁻¹ * g)⁻¹ * g = n⁻¹ := by group
          rw [this]; exact N.inv_mem hn
      have eConj : N ≃ Subgroup.map (MulAut.conj g).toMonoidHom N :=
        { toFun := fun n => ⟨g * n.1 * g⁻¹, ⟨n.1, n.2, rfl⟩⟩
          invFun := fun y => ⟨g⁻¹ * y.1 * g, by
            rcases y.2 with ⟨n, hn, hy⟩
            have hy' : g * n * g⁻¹ = y.1 := hy
            have : g⁻¹ * y.1 * g = n := by rw [← hy']; group
            rwa [this]⟩
          left_inv := fun n => Subtype.ext (by group)
          right_inv := fun y => Subtype.ext (by group) }
      rw [heq, ← Nat.card_congr eConj, hN36]
    rcases hO_card with hO1 | hO2 | hO4
    · -- Case |O| = 1: N ≤ Stab_S(x1) → Stab_S(x1) = N → N < N_S(N) < S → index 4 or 2 → contradiction!
      have hNle : N ≤ MulAction.stabilizer S x1 := by
        intro g hg
        have hmem : g • x1 ∈ O := by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨g, hg⟩, rfl⟩
        have hx1mem : x1 ∈ O := by simp [O, MulAction.mem_orbit_self]
        have hsing : O = {x1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx1mem, fun y hy => by
          have : O.card ≤ 1 := by omega
          exact Finset.card_le_one.mp this y hy x1 hx1mem⟩
        rw [hsing, Finset.mem_singleton] at hmem
        exact hmem
      have hStab_eq : MulAction.stabilizer S x1 = N :=
        (Subgroup.eq_of_le_of_card_ge hNle (by rw [hN36, hstab_card x1])).symm
      -- Now let H = {g ∈ S | g • x0 ∈ {y | Stab_S(y) = N}} = N_S(N)!
      -- Wait: if x1 = g1 • x0 with g1 ∉ N, then g1 N g1⁻¹ = Stab_S(x1) = N, so g1 ∈ N_S(N) \ N!
      -- Thus N < N_S(N) < S → |N_S(N)| ∈ {72, 144} → index 4 or 2 → CONTRADICTION!!
      obtain ⟨g1, hg1⟩ := QuotientGroup.mk_surjective x1
      have hg1_notN : g1 ∉ N := by
        intro hmem
        apply hx1_ne
        rw [← hg1]; change (QuotientGroup.mk g1 : X) = QuotientGroup.mk 1
        rw [QuotientGroup.eq]; simpa using N.inv_mem hmem
      have hg1_norm : g1 ∈ Subgroup.normalizer (N : Set S) := by
        rw [Subgroup.mem_normalizer_iff]
        intro n
        have hstab_g1 : ∀ h : S, h ∈ MulAction.stabilizer S x1 ↔ g1⁻¹ * h * g1 ∈ N := by
          intro h
          rw [← hg1]
          change (QuotientGroup.mk (h * g1 : S) : X) = QuotientGroup.mk g1 ↔ g1⁻¹ * h * g1 ∈ N
          rw [QuotientGroup.eq]
          constructor
          · intro hh; have := N.inv_mem hh; simpa [mul_assoc] using this
          · intro hh; have := N.inv_mem hh; simpa [mul_assoc] using this
        have := hstab_g1 (g1 * n * g1⁻¹)
        rw [hStab_eq] at this
        simpa [mul_assoc] using this.symm
      let M := Subgroup.normalizer (N : Set S)
      have hMgt : 36 < Nat.card M := by
        have hlt : N < M := lt_of_le_of_ne Subgroup.le_normalizer fun h => hg1_notN (h ▸ hg1_norm)
        rw [← hN36]; exact card_lt_of_lt hlt
      have hMne : M ≠ ⊤ := by
        intro htop
        have hNnorm : N.Normal := Subgroup.normalizer_eq_top_iff.mp htop
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hNnorm with hbot | hNtop
        · rw [hbot, Subgroup.card_bot] at hN36; omega
        · exact hNne hNtop
      have hMdvd : Nat.card M ∣ 288 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card M
      have h36dvd : 36 ∣ Nat.card M := by rw [← hN36]; exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
      have hMlt : Nat.card M < 288 := by
        by_contra hge'; exact hMne (Subgroup.eq_top_of_card_eq M (by
          have := Nat.le_of_dvd (by decide) hMdvd; omega))
      have hMcases : Nat.card M = 72 ∨ Nat.card M = 144 := by
        obtain ⟨d, hd⟩ := h36dvd
        rw [hd] at hMdvd hMgt hMlt
        have hd_dvd : d ∣ 8 := by obtain ⟨r, hr⟩ := hMdvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 8 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 2 ∨ d = 4 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
      have hMfac := two_mul_card_dvd_index_factorial hnc hMne
      have hm := M.card_mul_index; rw [hcard] at hm hMfac
      rcases hMcases with h72 | h144
      · rw [h72] at hm; rw [(by omega : M.index = 4)] at hMfac; exact absurd hMfac (by decide)
      · rw [h144] at hm; rw [(by omega : M.index = 2)] at hMfac; exact absurd hMfac (by decide)
    · -- Case |O| = 2: H = N ∩ Stab_S(x1) has order 18, index 2 in N → H ⊴ N;
      -- P is the unique Sylow 3-subgroup of H (card 18), so P ⊴ N, contradicting Q ≤ N with Q ≠ P!
      let H : Subgroup S := N ⊓ MulAction.stabilizer S x1
      have hHcard : Nat.card H = 18 := by
        have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N x1
        have hOeq : O.card = Fintype.card (MulAction.orbit N x1) := by rw [Fintype.card_subtype]
        have hNf : Fintype.card N = 36 := by rw [← Nat.card_eq_fintype_card, hN36]
        rw [← hOeq, hO2, hNf] at hmul
        have hstab_eq : Nat.card (MulAction.stabilizer N x1) = Nat.card H :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [← Nat.card_eq_fintype_card, hstab_eq] at hmul
        omega
      have hH_le_N : H ≤ N := inf_le_left
      have hHN_idx : (H.subgroupOf N).index = 2 := by
        have hc : Nat.card (H.subgroupOf N) = 18 := by
          rw [card_subgroupOf_eq inf_le_left, hHcard]
        have hm := (H.subgroupOf N).card_mul_index
        rw [hc, hN36] at hm; omega
      have hHN_norm : (H.subgroupOf N).Normal := Subgroup.normal_of_index_eq_two hHN_idx
      have hPleH : (P : Subgroup S) ≤ H := le_inf hPleN (fun g hg => hx1_fix g hg)
      have hPnormN : ∀ g ∈ N, ∀ x ∈ (P : Subgroup S), g * x * g⁻¹ ∈ (P : Subgroup S) := by
        intro g hg
        have hn3H : Nat.card (Sylow 3 H) = 1 := by
          have hm := card_sylow_modEq_one 3 H
          obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 3 H))
          have hd := Sylow.card_dvd_index R
          have hR : Nat.card R = 9 := by
            simpa using sylow_card_of_pow (p := 3) (k := 2) (by rw [hHcard]; decide) (by rw [hHcard]; decide) R
          have hidx : (R : Subgroup H).index = 2 := by
            have := (R : Subgroup H).card_mul_index; rw [hR, hHcard] at this; omega
          rw [hidx] at hd
          have hle := Nat.le_of_dvd (by decide) hd
          have hpos : 0 < Nat.card (Sylow 3 H) := Nat.card_pos
          have hm' : Nat.card (Sylow 3 H) % 3 = 1 := by simpa [Nat.ModEq] using hm
          interval_cases hn : Nat.card (Sylow 3 H) <;> omega
        have : Subsingleton (Sylow 3 H) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        let PH : Sylow 3 H := Sylow.ofCard ((P : Subgroup S).subgroupOf H) (by
          have e : (P : Subgroup S).subgroupOf H ≃ P :=
            { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hPleH x.2⟩, x.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          rw [Nat.card_congr e, h3card P, hHcard,
            factorization_eq_of_powVal (k := 2) (by decide) (by decide) (by decide) (by decide)]; decide)
        let gPg : Subgroup S := Subgroup.map (MulAut.conj g).toMonoidHom (P : Subgroup S)
        have hgPg_leH : gPg ≤ H := by
          rintro _ ⟨x, hx, rfl⟩
          exact hHN_norm.conj_mem ⟨x, hPleN hx⟩ (hPleH hx) ⟨g, hg⟩
        let gPgH : Sylow 3 H := Sylow.ofCard (gPg.subgroupOf H) (by
          have e1 : gPg.subgroupOf H ≃ gPg :=
            { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hgPg_leH x.2⟩, x.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have e2 : P ≃ gPg :=
            { toFun := fun x => ⟨g * x.1 * g⁻¹, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y => ⟨g⁻¹ * y.1 * g, by
                rcases y.2 with ⟨x, hx, heq⟩
                have : g⁻¹ * y.1 * g = x := by rw [← heq]; simp [MulAut.conj_apply]; group
                rwa [this]⟩
              left_inv := fun x => Subtype.ext (by group)
              right_inv := fun y => Subtype.ext (by group) }
          rw [Nat.card_congr e1, ← Nat.card_congr e2, h3card P, hHcard,
            factorization_eq_of_powVal (k := 2) (by decide) (by decide) (by decide) (by decide)]; decide)
        have heq := Subsingleton.elim gPgH PH
        intro x hx
        have hmem : (⟨g * x * g⁻¹, hgPg_leH ⟨x, hx, rfl⟩⟩ : H) ∈ (gPgH : Subgroup H) := ⟨x, hx, rfl⟩
        rw [heq] at hmem
        exact hmem
      -- So P is normal in N, hence the UNIQUE Sylow 3-subgroup of N, contradicting Q ≤ N with Q ≠ P!
      have hPN : (P : Subgroup S).subgroupOf N |>.Normal := ⟨fun x hx g => hPnormN g.1 g.2 x.1 hx⟩
      let PN : Sylow 3 N := Sylow.ofCard ((P : Subgroup S).subgroupOf N) (by
        have e : (P : Subgroup S).subgroupOf N ≃ P :=
          { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hPleN x.2⟩, x.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e, h3card P, hN36,
          factorization_eq_of_powVal (k := 2) (by decide) (by decide) (by decide) (by decide)]; decide)
      let QN : Sylow 3 N := Sylow.ofCard ((Q : Subgroup S).subgroupOf N) (by
        have e : (Q : Subgroup S).subgroupOf N ≃ Q :=
          { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hQleN x.2⟩, x.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e, h3card Q, hN36,
          factorization_eq_of_powVal (k := 2) (by decide) (by decide) (by decide) (by decide)]; decide)
      have hnorm_top : Subgroup.normalizer (PN : Set N) = ⊤ :=
        Subgroup.normalizer_eq_top_iff.mpr hPN
      have hcard1 : Nat.card (Sylow 3 N) = 1 := by
        rw [Sylow.card_eq_index_normalizer PN, hnorm_top, Subgroup.index_top]
      have : Subsingleton (Sylow 3 N) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hPQ_N : PN = QN := Subsingleton.elim PN QN
      apply hPQ
      ext x
      constructor
      · intro hxP
        have h1 : (⟨x, hPleN hxP⟩ : N) ∈ (PN : Subgroup N) := hxP
        rw [hPQ_N] at h1; exact h1
      · intro hxQ
        have h2 : (⟨x, hQleN hxQ⟩ : N) ∈ (QN : Subgroup N) := hxQ
        rw [← hPQ_N] at h2; exact h2
    · -- Case |O| = 4: Let C = Oᶜ (|C| = 4, x0 ∈ C), K = pointwise fixer of C in N.
      -- |N : K| ∣ 3! = 6, so 6 ∣ |K|, and K embeds in A_4 (|K| ∣ 12) → |K| ∈ {6, 12};
      -- in fact K acts transitively on O (since K ∩ Stab(x1) ≤ P ∩ K has order ≤ 3, so every K-orbit on O has size ≥ |K|/3 ≥ 2,
      -- and if |K| = 12 size ≥ 4 → transitive! Wait: what if |K| = 6? Could |K| = 6? No, A_4 has NO subgroup of order 6!).
      -- Once K (order 12) acts transitively on O, for every c ∈ C, K ≤ Stab_S(c), so O is the UNIQUE size-4 orbit of Stab_S(c);
      -- thus {g ∈ S | g • C = C} has index 2 in S → NORMAL → CONTRADICTION!
      have hN_fix_x0 : ∀ g ∈ N, g • x0 = x0 := fun g hg =>
        (hstab_x0.symm ▸ hg : g ∈ MulAction.stabilizer S x0)
      let C : Finset X := Oᶜ
      have hx0_notO : x0 ∉ O := by
        intro hmem
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨⟨g, hg⟩, hgx⟩ := hmem
        have hgx' : g • x1 = x0 := hgx
        have : g⁻¹ • x0 = x1 := by rw [← hgx', inv_smul_smul]
        have hfix : g⁻¹ • x0 = x0 := hN_fix_x0 g⁻¹ (N.inv_mem hg)
        exact hx1_ne (this.symm.trans hfix)
      have hx0_C : x0 ∈ C := Finset.mem_compl.mpr hx0_notO
      have hC_card : C.card = 4 := by rw [Finset.card_compl, hXfin, hO4]
      let C3 : Finset X := C.erase x0
      have hC3_card : C3.card = 3 := by rw [Finset.card_erase_of_mem hx0_C, hC_card]
      -- N stabilizes O, hence stabilizes C and C3!
      have hN_C : ∀ g ∈ N, ∀ c ∈ C, g • c ∈ C := by
        intro g hg c hc
        rw [Finset.mem_compl] at hc ⊢
        intro hgc
        apply hc
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hgc ⊢
        obtain ⟨⟨h, hh⟩, hEq⟩ := hgc
        have hEq' : h • x1 = g • c := hEq
        refine ⟨⟨g⁻¹ * h, N.mul_mem (N.inv_mem hg) hh⟩, ?_⟩
        change (g⁻¹ * h) • x1 = c
        rw [mul_smul, hEq', inv_smul_smul]
      have hN_C3 : ∀ g ∈ N, ∀ c ∈ C3, g • c ∈ C3 := by
        intro g hg c hc
        obtain ⟨hne, hcC⟩ := Finset.mem_erase.mp hc
        refine Finset.mem_erase.mpr ⟨fun heq => hne ?_, hN_C g hg c hcC⟩
        have hfix : g • x0 = x0 := hN_fix_x0 g hg
        exact MulAction.injective g (heq.trans hfix.symm)
      -- Action of N on C3 gives homomorphism φ : N →* Perm C3; let K = φ.ker (≤ N ≤ S).
      let φ : N →* Perm {c : X // c ∈ C3} :=
        { toFun := fun g =>
            { toFun := fun c => ⟨g.1 • c.1, hN_C3 g.1 g.2 c.1 c.2⟩
              invFun := fun c => ⟨g.1⁻¹ • c.1, hN_C3 g.1⁻¹ (N.inv_mem g.2) c.1 c.2⟩
              left_inv := fun c => Subtype.ext (inv_smul_smul g.1 c.1)
              right_inv := fun c => Subtype.ext (smul_inv_smul g.1 c.1) }
          map_one' := by ext c; simp
          map_mul' := fun a b => by ext c; simp [mul_smul] }
      let K : Subgroup S := Subgroup.map N.subtype φ.ker
      have hK_le_N : K ≤ N := by rintro _ ⟨g, _, rfl⟩; exact g.2
      have hK_fixC : ∀ g ∈ K, ∀ c ∈ C, g • c = c := by
        rintro _ ⟨g, hgker, rfl⟩ c hc
        by_cases hcx : c = x0
        · subst hcx; exact hN_fix_x0 g.1 g.2
        · have hc3 : c ∈ C3 := Finset.mem_erase.mpr ⟨hcx, hc⟩
          have := congrArg (fun f : Perm {u : X // u ∈ C3} => (f ⟨c, hc3⟩).1) (MonoidHom.mem_ker.mp hgker)
          exact this
      have h6_dvd_K : 6 ∣ Nat.card K := by
        have eK : φ.ker ≃ K :=
          { toFun := fun g => ⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩
            invFun := fun y => ⟨⟨y.1, hK_le_N y.2⟩, by
              rcases y.2 with ⟨g, hg, heq⟩
              have hge : g = ⟨y.1, hK_le_N y.2⟩ := Subtype.ext heq
              rwa [← hge]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hKcard : Nat.card K = Nat.card φ.ker := (Nat.card_congr eK).symm
        have hidx_dvd : φ.ker.index ∣ 6 := by
          have hq : Nat.card (N ⧸ φ.ker) = Nat.card φ.range :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          rw [Subgroup.index_eq_card, hq]
          have hd := Subgroup.card_subgroup_dvd_card φ.range
          have hp6 : Nat.card (Perm {c : X // c ∈ C3}) = 6 := by
            rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype]
            have : (Finset.univ.filter fun c : X => c ∈ C3).card = 3 := by
              simpa using hC3_card
            rw [this]; decide
          rwa [hp6] at hd
        have hm := φ.ker.card_mul_index
        rw [hN36, ← hKcard] at hm
        obtain ⟨r, hr⟩ := hidx_dvd
        refine ⟨r, ?_⟩
        nlinarith
      -- K fixes all of C and stabilizes O (size 4), so K embeds in Perm O; moreover S ↪ A_8 so K embeds in A_4 (card 12)!
      have hK_O : ∀ g ∈ K, ∀ y ∈ O, g • y ∈ O := by
        intro g hg y hy
        by_contra hnot
        have hyC : g • y ∈ C := Finset.mem_compl.mpr hnot
        have hfix := hK_fixC g⁻¹ (K.inv_mem hg) (g • y) hyC
        rw [inv_smul_smul] at hfix
        exact (Finset.mem_compl.mp hyC) (hfix ▸ hy)
      let ψK : K →* Perm {y : X // y ∈ O} :=
        { toFun := fun g =>
            { toFun := fun y => ⟨g.1 • y.1, hK_O g.1 g.2 y.1 y.2⟩
              invFun := fun y => ⟨g.1⁻¹ • y.1, hK_O g.1⁻¹ (K.inv_mem g.2) y.1 y.2⟩
              left_inv := fun y => Subtype.ext (inv_smul_smul g.1 y.1)
              right_inv := fun y => Subtype.ext (smul_inv_smul g.1 y.1) }
          map_one' := by ext y; simp
          map_mul' := fun a b => by ext y; simp [mul_smul] }
      have hψK_inj : Function.Injective ψK := by
        intro a b hab
        apply Subtype.ext
        apply hinj
        ext x
        by_cases hx : x ∈ O
        · exact congrArg (fun f : Perm {y : X // y ∈ O} => (f ⟨x, hx⟩).1) hab
        · have hxC : x ∈ C := Finset.mem_compl.mpr hx
          exact (hK_fixC a.1 a.2 x hxC).trans (hK_fixC b.1 b.2 x hxC).symm
      -- Every element of S induces an even permutation on X; since K fixes C pointwise, ψK lands in A(O) (card 12)!
      have hK_sign : ∀ g : K, Equiv.Perm.sign (ψK g) = 1 := by
        intro g
        -- Sign of (MulAction.toPermHom S X g.1) on X equals sign of ψK g on O (since g fixes C = Oᶜ)!
        have hS_even : Equiv.Perm.sign (MulAction.toPermHom S X g.1) = 1 := by
          let f : S →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom S X)
          rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker f) with hbot | htop
          · exfalso
            have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hbot)
            have hz2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
            omega
          · have hgker : g.1 ∈ f.ker := by rw [htop]; trivial
            exact MonoidHom.mem_ker.mp hgker
        -- Restricting a permutation of X that fixes Oᶜ to O preserves sign via Perm.ofSubtype!
        have heq_sub : Equiv.Perm.ofSubtype (ψK g) = MulAction.toPermHom S X g.1 := by
          ext x
          by_cases hx : x ∈ O
          · exact Equiv.Perm.ofSubtype_apply_of_mem (ψK g) hx
          · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (ψK g) hx]
            exact (hK_fixC g.1 g.2 x (Finset.mem_compl.mpr hx)).symm
        rw [← Equiv.Perm.sign_ofSubtype (ψK g), heq_sub, hS_even]
      -- So K embeds into alternatingGroup {y : X // y ∈ O} (card 12), which has NO subgroup of order 6!
      obtain ⟨eO⟩ : Nonempty ({y : X // y ∈ O} ≃ Fin 4) :=
        Fintype.card_eq.mp (by rw [Fintype.card_subtype, Fintype.card_fin]; simpa using hO4)
      let ψ4 : K →* alternatingGroup (Fin 4) :=
        { toFun := fun g => ⟨eO.permCongr (ψK g), Equiv.Perm.mem_alternatingGroup.mpr (by
            rw [Equiv.Perm.sign_permCongr]; exact hK_sign g)⟩
          map_one' := Subtype.ext (by ext i; simp)
          map_mul' := fun a b => Subtype.ext (by ext i; simp) }
      have hψ4_inj : Function.Injective ψ4 := fun a b hab =>
        hψK_inj (eO.permCongr.injective (congrArg Subtype.val hab))
      have hK_dvd12 : Nat.card K ∣ 12 := by
        have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
          have := card_alternatingGroup_fin 4 (by decide); change 2 * Nat.card (alternatingGroup (Fin 4)) = 24 at this; omega
        rw [← hA4, ← card_range_of_injective ψ4 hψ4_inj]
        exact Subgroup.card_subgroup_dvd_card ψ4.range
      have hK_ne6 : Nat.card K ≠ 6 := by
        intro hK6
        -- A_4 has no subgroup of order 6 (an index-2 subgroup would be normal, containing all 8 3-cycles since 3 ∤ 2!).
        have hA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
          have := card_alternatingGroup_fin 4 (by decide); change 2 * Nat.card (alternatingGroup (Fin 4)) = 24 at this; omega
        have hidx2 : ψ4.range.index = 2 := by
          have hm := ψ4.range.card_mul_index
          have hr : Nat.card ψ4.range = 6 := by
            rw [card_range_of_injective ψ4 hψ4_inj, hK6]
          rw [hr, hA4] at hm; omega
        have hnorm := Subgroup.normal_of_index_eq_two hidx2
        -- Every 3-cycle in A_4 squares to its inverse, so lies in any index-2 normal subgroup!
        have h3mem : ∀ σ : alternatingGroup (Fin 4), σ ^ 3 = 1 → σ ∈ ψ4.range := by
          intro σ hσ3
          let q : alternatingGroup (Fin 4) ⧸ ψ4.range := QuotientGroup.mk' ψ4.range σ
          have hq3 : q ^ 3 = 1 := by
            change (QuotientGroup.mk' ψ4.range σ) ^ 3 = 1
            rw [← map_pow, hσ3, map_one]
          have hq2 : q ^ 2 = 1 := by
            have := pow_card_eq_one (x := q)
            rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx2] at this
            exact this
          have hq1 : q = 1 := by
            calc q = q ^ 3 * (q ^ 2)⁻¹ := by group
              _ = 1 * 1⁻¹ := by rw [hq3, hq2]
              _ = 1 := by simp
          exact (QuotientGroup.eq_one_iff σ).mp hq1
        -- Yet A_4 has 9 elements satisfying σ^3 = 1 (1 + 8 three-cycles) > 6!
        let s3 : Finset (alternatingGroup (Fin 4)) := Finset.univ.filter fun σ => σ ^ 3 = 1
        have hs3_card : 9 ≤ s3.card := by
          -- Count 9 explicit elements of Perm (Fin 4) with sign = 1 and σ^3 = 1
          have h9 : (Finset.univ.filter fun τ : Perm (Fin 4) => Equiv.Perm.sign τ = 1 ∧ τ ^ 3 = 1).card = 9 := by
            decide
          let f : {τ : Perm (Fin 4) // Equiv.Perm.sign τ = 1 ∧ τ ^ 3 = 1} →
              {σ : alternatingGroup (Fin 4) // σ ∈ s3} := fun τ =>
            ⟨⟨τ.1, Equiv.Perm.mem_alternatingGroup.mpr τ.2.1⟩, by
              simp only [s3, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Subtype.ext τ.2.2⟩
          have hfinj : Function.Injective f := fun a b hab =>
            Subtype.ext (congrArg (fun u => u.1.1) hab)
          have hle := Fintype.card_le_of_injective f hfinj
          simp only [Fintype.card_subtype] at hle
          have h1 : (Finset.univ.filter fun σ : alternatingGroup (Fin 4) => σ ∈ s3).card = s3.card := by
            simp
          rw [h9, h1] at hle; exact hle
        have hsub : s3 ⊆ Finset.univ.filter fun σ : alternatingGroup (Fin 4) => σ ∈ ψ4.range := by
          intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact h3mem σ (Finset.mem_filter.mp hσ).2
        have hle := Finset.card_le_card hsub
        have hr : (Finset.univ.filter fun σ : alternatingGroup (Fin 4) => σ ∈ ψ4.range).card = 6 := by
          have : Nat.card ψ4.range = 6 := by
            rw [card_range_of_injective ψ4 hψ4_inj, hK6]
          simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using this
        omega
      have hK12 : Nat.card K = 12 := by
        have hle := Nat.le_of_dvd (by decide) hK_dvd12
        interval_cases h0 : Nat.card K <;> omega
      -- Therefore ψ4 is BIJECTIVE onto A_4, hence K acts TRANSITIVELY on O!
      have hψ4_surj : Function.Surjective ψ4 := by
        have hA4 : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
          have := card_alternatingGroup_fin 4 (by decide); change 2 * Nat.card (alternatingGroup (Fin 4)) = 24 at this; rw [Nat.card_eq_fintype_card] at this; omega
        exact ((Fintype.bijective_iff_injective_and_card ψ4).mpr
          ⟨hψ4_inj, by rw [← Nat.card_eq_fintype_card, hK12, hA4]⟩).2
      have hK_trans_O : ∀ y ∈ O, ∀ z ∈ O, ∃ g ∈ K, g • y = z := by
        intro y hy z hz
        -- A_4 acts transitively on Fin 4!
        have hA4_trans : ∀ i j : Fin 4, ∃ σ : alternatingGroup (Fin 4), σ.val i = j := by
          intro i j
          fin_cases i <;> fin_cases j
          all_goals
            first
            | exact ⟨1, by decide⟩
            | exact ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, by decide⟩
            | exact ⟨⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, by decide⟩
            | exact ⟨⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, by decide⟩
        obtain ⟨σ, hσ⟩ := hA4_trans (eO ⟨y, hy⟩) (eO ⟨z, hz⟩)
        obtain ⟨⟨g, hg⟩, hψg⟩ := hψ4_surj σ
        refine ⟨g, hg, ?_⟩
        have h1 : (eO.permCongr (ψK ⟨g, hg⟩)) (eO ⟨y, hy⟩) = eO ⟨z, hz⟩ := by
          have := congrArg (fun u : alternatingGroup (Fin 4) => u.val (eO ⟨y, hy⟩)) hψg
          simpa [ψ4, hσ] using this
        have h2 : ψK ⟨g, hg⟩ ⟨y, hy⟩ = ⟨z, hz⟩ := by
          apply eO.injective
          simpa [Equiv.permCongr_apply] using h1
        exact congrArg Subtype.val h2
      -- Now define the setwise stabilizer H_C = {g ∈ S | ∀ c ∈ C, g • c ∈ C}!
      let HC : Subgroup S :=
        { carrier := {g : S | ∀ c ∈ C, g • c ∈ C}
          one_mem' := fun c hc => by simpa using hc
          mul_mem' := fun {a b} ha hb c hc => by rw [mul_smul]; exact ha _ (hb c hc)
          inv_mem' := fun {a} ha c hc => by
            -- a maps C bijectively to C since C is finite and a • is injective!
            have hbij : Finset.image (fun x : X => a • x) C = C :=
              Finset.eq_of_subset_of_card_le
                (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ha x hx)
                (by rw [Finset.card_image_of_injective C (MulAction.injective a)])
            rw [← hbij] at hc
            obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp hc
            have : a⁻¹ • c = x := by rw [← hax, inv_smul_smul]
            rwa [this] }
      -- Show: for every c ∈ C, any g ∈ S with g • x0 = c lies in HC!
      have hHC_contains_C : ∀ c ∈ C, ∀ g : S, g • x0 = c → g ∈ HC := by
        intro c hc g hgx0
        -- g • O is an orbit of Stab_S(c) = g N g⁻¹ of size 4; meanwhile K ≤ Stab_S(c) acts transitively on O (size 4)!
        -- Show g • O = O!
        have hK_le_stabc : K ≤ MulAction.stabilizer S c := fun k hk => hK_fixC k hk c hc
        -- Suppose for contradiction ∃ y ∈ O with g⁻¹ • y ∉ O; actually simpler:
        -- Since g⁻¹ K g ≤ N and g⁻¹ • O is a single (g⁻¹ K g)-orbit of size 4, and g⁻¹ • O ⊆ X \ {x0}:
        -- The N-orbits on X are {x0} (size 1), O (size 4), and subsets of C3 (size ≤ 3)!
        -- Any N-orbit containing an element of g⁻¹ • O has size ≥ |g⁻¹ • O| = 4!
        -- Wait: g⁻¹ • O is an orbit of g⁻¹ K g ≤ N, so it's contained in a SINGLE N-orbit, which must have size ≥ 4!
        -- The ONLY N-orbit of size ≥ 4 is O itself!! Thus g⁻¹ • O = O, hence g • O = O, hence g • C = C!!
        have hg_inv_O : ∀ y ∈ O, g⁻¹ • y ∈ O := by
          intro y hy
          -- Pick y0 = y; the N-orbit of g⁻¹ • y contains g⁻¹ • O (size 4)!
          have hsub : Finset.image (fun z : X => g⁻¹ • z) O ⊆
              Finset.univ.filter fun w : X => w ∈ MulAction.orbit N (g⁻¹ • y) := by
            intro w hw
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
            obtain ⟨k, hk, hky⟩ := hK_trans_O y hy z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hgk : g⁻¹ * k * g ∈ N := by
              rw [← hstab_x0]
              change (g⁻¹ * k * g) • x0 = x0
              rw [mul_smul, mul_smul, hgx0, hK_fixC k hk c hc, ← hgx0, inv_smul_smul]
            refine ⟨⟨g⁻¹ * k * g, hgk⟩, ?_⟩
            change (g⁻¹ * k * g) • (g⁻¹ • y) = g⁻¹ • z
            rw [mul_smul, mul_smul, smul_inv_smul, hky]
          have hcard_ge4 : 4 ≤ (Finset.univ.filter fun w : X => w ∈ MulAction.orbit N (g⁻¹ • y)).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective O (MulAction.injective g⁻¹), hO4] at this
            exact this
          -- Could g⁻¹ • y ∈ C? If so, since N stabilizes C and fixes x0, its N-orbit is ⊆ C3 (size 3) or {x0} (size 1)!
          by_contra hnotO
          have hgyC : g⁻¹ • y ∈ C := Finset.mem_compl.mpr hnotO
          by_cases hgy0 : g⁻¹ • y = x0
          · have hsub1 : (Finset.univ.filter fun w : X => w ∈ MulAction.orbit N (g⁻¹ • y)) ⊆ {x0} := by
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              obtain ⟨⟨n, hn⟩, rfl⟩ := hw
              rw [Finset.mem_singleton, hgy0]
              exact hN_fix_x0 n hn
            have := Finset.card_le_card hsub1
            rw [Finset.card_singleton] at this; omega
          · have hgyC3 : g⁻¹ • y ∈ C3 := Finset.mem_erase.mpr ⟨hgy0, hgyC⟩
            have hsub3 : (Finset.univ.filter fun w : X => w ∈ MulAction.orbit N (g⁻¹ • y)) ⊆ C3 := by
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              obtain ⟨⟨n, hn⟩, rfl⟩ := hw
              exact hN_C3 n hn _ hgyC3
            have := Finset.card_le_card hsub3
            rw [hC3_card] at this; omega
        -- Since g⁻¹ maps O into O (finite!), g maps O into O, hence g maps C = Oᶜ into C!
        have hg_O : ∀ y ∈ O, g • y ∈ O := by
          have hbij : Finset.image (fun y : X => g⁻¹ • y) O = O :=
            Finset.eq_of_subset_of_card_le
              (fun w hw => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw; exact hg_inv_O y hy)
              (by rw [Finset.card_image_of_injective O (MulAction.injective g⁻¹)])
          intro y hy
          rw [← hbij] at hy
          obtain ⟨z, hz, hgz⟩ := Finset.mem_image.mp hy
          have : g • y = z := by rw [← hgz, smul_inv_smul]
          rwa [this]
        intro u hu
        rw [Finset.mem_compl] at hu ⊢
        intro hgu
        exact hu (by simpa using hg_inv_O (g • u) hgu)
      -- Now HC contains N strictly (since C has 4 elements > 1) and HC ≠ ⊤ (since O is nonempty)!
      have hN_le_HC : N ≤ HC := fun g hg => hN_C g hg
      have hHC_gt_N : 36 < Nat.card HC := by
        obtain ⟨c1, hc1⟩ : ∃ c1 ∈ C3, True := by
          obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by omega : 0 < C3.card)
          exact ⟨c1, hc1, trivial⟩
        obtain ⟨g1, hg1⟩ := QuotientGroup.mk_surjective c1
        have hg1_x0 : g1 • x0 = c1 := by
          change QuotientGroup.mk (g1 * 1 : S) = c1; rw [mul_one]; exact hg1
        have hg1_HC : g1 ∈ HC := hHC_contains_C c1 (Finset.mem_erase.mp hc1.1).2 g1 hg1_x0
        have hg1_notN : g1 ∉ N := fun hmem =>
          (Finset.mem_erase.mp hc1.1).1 (hg1_x0.symm.trans (hN_fix_x0 g1 hmem))
        have hlt : N < HC := lt_of_le_of_ne hN_le_HC fun h => hg1_notN (h ▸ hg1_HC)
        rw [← hN36]; exact card_lt_of_lt hlt
      have hHC_ne_top : HC ≠ ⊤ := by
        intro htop
        obtain ⟨g1, hg1⟩ := QuotientGroup.mk_surjective x1
        have hg1_HC : g1 ∈ HC := by rw [htop]; trivial
        have h1 : g1 • x0 ∈ C := hg1_HC x0 hx0_C
        have h2 : g1 • x0 = x1 := by change QuotientGroup.mk (g1 * 1 : S) = x1; rw [mul_one]; exact hg1
        rw [h2] at h1
        exact (Finset.mem_compl.mp h1) (by simp [O, MulAction.mem_orbit_self])
      have hHC_dvd : Nat.card HC ∣ 288 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card HC
      have h36dvd : 36 ∣ Nat.card HC := by rw [← hN36]; exact Subgroup.card_dvd_of_le hN_le_HC
      have hHC_lt : Nat.card HC < 288 := by
        by_contra hge'; exact hHC_ne_top (Subgroup.eq_top_of_card_eq HC (by
          have := Nat.le_of_dvd (by decide) hHC_dvd; omega))
      have hHC_cases : Nat.card HC = 72 ∨ Nat.card HC = 144 := by
        obtain ⟨d, hd⟩ := h36dvd
        rw [hd] at hHC_dvd hHC_gt_N hHC_lt
        have hd_dvd : d ∣ 8 := by obtain ⟨r, hr⟩ := hHC_dvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 8 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 2 ∨ d = 4 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
      have hHC_fac := two_mul_card_dvd_index_factorial hnc hHC_ne_top
      have hm := HC.card_mul_index; rw [hcard] at hm hHC_fac
      rcases hHC_cases with h72 | h144
      · rw [h72] at hm; rw [(by omega : HC.index = 4)] at hHC_fac; exact absurd hHC_fac (by decide)
      · rw [h144] at hm; rw [(by omega : HC.index = 2)] at hHC_fac; exact absurd hHC_fac (by decide)

-- ============================================================================
-- Section 5: Order 60 (unique isomorphism class A_5)
-- ============================================================================

private lemma iso_A5_of_card_60 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 60) :
    Nonempty (S ≃* alternatingGroup (Fin 5)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 4 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 2) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h5card : ∀ P : Sylow 5 S, Nat.card P = 5 := fun P => by
    simpa using sylow_card_of_pow (p := 5) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have hex5 : ∃ M : Subgroup S, M.index = 5 := by
    obtain ⟨h2gt, h2dvd, h2mod, h2fac⟩ := sylow_count_spec (p := 2) hnc (by rw [hcard]; decide)
    have hfac2 : (Nat.card S).factorization 2 = 2 := by
      rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
    rw [hfac2, hcard] at h2dvd; rw [hcard] at h2fac
    have h2cases : Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
      have hle := Nat.le_of_dvd (by decide) h2dvd
      have hc : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 5 ∨ Nat.card (Sylow 2 S) = 15 := by
        interval_cases h : Nat.card (Sylow 2 S) <;> omega
      rcases hc with h3 | h5 | h15
      · rw [h3] at h2fac; exact absurd h2fac (by decide)
      · exact Or.inl h5
      · exact Or.inr h15
    rcases h2cases with h5 | h15
    · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 S))
      exact ⟨Subgroup.normalizer (P : Set S),
        by rw [← Sylow.card_eq_index_normalizer P, h5]⟩
    · by_cases hdisj2 : ∀ P Q : Sylow 2 S, P ≠ Q → (P : Subgroup S) ⊓ (Q : Subgroup S) = ⊥
      · exfalso
        obtain ⟨h5gt, h5dvd, h5mod, _⟩ := sylow_count_spec (p := 5) hnc (by rw [hcard]; decide)
        have hfac5 : (Nat.card S).factorization 5 = 1 := by
          rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
        rw [hfac5, hcard] at h5dvd
        have h5eq : Nat.card (Sylow 5 S) = 6 := by
          have hle := Nat.le_of_dvd (by decide) h5dvd
          interval_cases h : Nat.card (Sylow 5 S) <;> simp_all
        let S2 : Finset S := Finset.univ.biUnion fun P : Sylow 2 S =>
          @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        let S5 : Finset S := Finset.univ.biUnion fun P : Sylow 5 S =>
          @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
        have hc2 : S2.card = 45 := by rw [card_sUnion_sylow_disjoint h2card hdisj2, h15]
        have hc5 : S5.card = 24 := by rw [card_sUnion_sylow_prime h5card, h5eq]
        have hdisj := disjoint_p_q_elements (p := 2) (q := 5) (a := 2) (b := 1) (by decide)
          (fun P => by rw [h2card P]; rfl) (fun Q => by rw [h5card Q]; rfl)
        have hle : (S2 ∪ S5).card ≤ Fintype.card S := Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, hc2, hc5, ← Nat.card_eq_fintype_card, hcard] at hle
        omega
      · push Not at hdisj2
        obtain ⟨P, Q, hPQ, hne⟩ := hdisj2
        obtain ⟨hIcard, h4dvd, h8le, _, _⟩ := sylow_p2_inter_normalizer hPQ (h2card P) (h2card Q) hne
        let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
        let N := Subgroup.normalizer (I : Set S)
        have hNdvd : Nat.card N ∣ 60 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
        have hNne : N ≠ ⊤ := by
          intro htop
          have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
          rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
          · exact hne hbot
          · change Nat.card I = _ at hIcard; rw [hItop, Subgroup.card_top, hcard] at hIcard; omega
        have hNlt : Nat.card N < 60 := by
          by_contra hge'; exact hNne (Subgroup.eq_top_of_card_eq N (by
            have := Nat.le_of_dvd (by decide) hNdvd; omega))
        have hle60 : Nat.card N ≤ 60 := Nat.le_of_dvd (by decide) hNdvd
        have hNcases : Nat.card N = 12 ∨ Nat.card N = 20 := by
          obtain ⟨d, hd⟩ := h4dvd
          rw [hd] at hNdvd h8le hNlt
          have hd_dvd : d ∣ 15 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
          have hd_le : d ≤ 15 := Nat.le_of_dvd (by decide) hd_dvd
          have hd_cases : d = 3 ∨ d = 5 := by interval_cases d <;> omega
          rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
        have hNfac := two_mul_card_dvd_index_factorial hnc hNne
        have hm := N.card_mul_index; rw [hcard] at hm hNfac
        rcases hNcases with h12 | h20
        · rw [h12] at hm; exact ⟨N, by omega⟩
        · exfalso; rw [h20] at hm; rw [(by omega : N.index = 3)] at hNfac; exact absurd hNfac (by decide)
  obtain ⟨M, hidx5⟩ := hex5
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc hidx5 (by decide)
  have hA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have := card_alternatingGroup_fin 5 (by decide); change 2 * Nat.card (alternatingGroup (Fin 5)) = 120 at this; omega
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hA5]⟩
  exact ⟨MulEquiv.ofBijective ψ hbij⟩

-- ============================================================================
-- Section 6: Order 168 (at most two subgroups FanoG0, FanoG1 of A_7)
-- ============================================================================

-- Unique 3rd point on the line through a ≠ b in Fano plane F0 ({k, k+1, k+3} mod 7).
private def third0 (a b : Fin 7) : Fin 7 :=
  match (b - a).val with
  | 1 => a + 3
  | 2 => a + 6
  | 3 => a + 1
  | 4 => a + 5
  | 5 => a + 4
  | _ => a + 2

-- Unique 3rd point on the line through a ≠ b in Fano plane F1 ({k, k+2, k+3} mod 7 = -F0).
private def third1 (a b : Fin 7) : Fin 7 := -third0 (-a) (-b)

private def isFano0 (σ : Perm (Fin 7)) : Bool :=
  (List.finRange 7).all fun a =>
    (List.finRange 7).all fun b =>
      if a == b then true else σ (third0 a b) == third0 (σ a) (σ b)

private def isFano1 (σ : Perm (Fin 7)) : Bool :=
  (List.finRange 7).all fun a =>
    (List.finRange 7).all fun b =>
      if a == b then true else σ (third1 a b) == third1 (σ a) (σ b)

private lemma isFano0_iff (σ : Perm (Fin 7)) :
    isFano0 σ = true ↔ ∀ a b : Fin 7, a ≠ b → σ (third0 a b) = third0 (σ a) (σ b) := by
  unfold isFano0
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h a b hab
    have h1 := h a b
    simp [hab] at h1
    exact h1
  · intro h a b
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, h a b hab]

private lemma isFano1_iff (σ : Perm (Fin 7)) :
    isFano1 σ = true ↔ ∀ a b : Fin 7, a ≠ b → σ (third1 a b) = third1 (σ a) (σ b) := by
  unfold isFano1
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h a b hab
    have h1 := h a b
    simp [hab] at h1
    exact h1
  · intro h a b
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, h a b hab]

private def FanoG0 : Subgroup (Perm (Fin 7)) where
  carrier := {σ | isFano0 σ = true}
  one_mem' := (isFano0_iff 1).mpr fun _ _ _ => rfl
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, isFano0_iff] at ha hb ⊢
    intro x y hxy
    simp only [Equiv.Perm.mul_apply]
    rw [hb x y hxy, ha (b x) (b y) (fun h => hxy (b.injective h))]
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, isFano0_iff] at ha ⊢
    intro x y hxy
    apply a.injective
    have h1 := ha (a⁻¹ x) (a⁻¹ y) (fun h => hxy (a⁻¹.injective h))
    have hax : a (a⁻¹ x) = x := a.apply_symm_apply x
    have hay : a (a⁻¹ y) = y := a.apply_symm_apply y
    have haz : a (a⁻¹ (third0 x y)) = third0 x y := a.apply_symm_apply (third0 x y)
    rw [hax, hay] at h1
    rw [haz, h1]

private def FanoG1 : Subgroup (Perm (Fin 7)) where
  carrier := {σ | isFano1 σ = true}
  one_mem' := (isFano1_iff 1).mpr fun _ _ _ => rfl
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, isFano1_iff] at ha hb ⊢
    intro x y hxy
    simp only [Equiv.Perm.mul_apply]
    rw [hb x y hxy, ha (b x) (b y) (fun h => hxy (b.injective h))]
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, isFano1_iff] at ha ⊢
    intro x y hxy
    apply a.injective
    have h1 := ha (a⁻¹ x) (a⁻¹ y) (fun h => hxy (a⁻¹.injective h))
    have hax : a (a⁻¹ x) = x := a.apply_symm_apply x
    have hay : a (a⁻¹ y) = y := a.apply_symm_apply y
    have haz : a (a⁻¹ (third1 x y)) = third1 x y := a.apply_symm_apply (third1 x y)
    rw [hax, hay] at h1
    rw [haz, h1]

private def isGoodTriple0 (p : Fin 7 × Fin 7 × Fin 7) : Bool :=
  (p.1 != p.2.1) && (p.1 != p.2.2) && (p.2.1 != p.2.2) && (p.2.2 != third0 p.1 p.2.1)

private def isGoodTriple1 (p : Fin 7 × Fin 7 × Fin 7) : Bool :=
  (p.1 != p.2.1) && (p.1 != p.2.2) && (p.2.1 != p.2.2) && (p.2.2 != third1 p.1 p.2.1)

private lemma third0_distinct : ∀ a b : Fin 7, a ≠ b → third0 a b ≠ a ∧ third0 a b ≠ b := by decide
private lemma third1_distinct : ∀ a b : Fin 7, a ≠ b → third1 a b ≠ a ∧ third1 a b ≠ b := by decide

private lemma card_goodTriple_0 :
    (Finset.univ.filter fun p : Fin 7 × Fin 7 × Fin 7 => isGoodTriple0 p = true).card = 168 := by
  let S : Finset (Fin 7 × Fin 7 × Fin 7) :=
    Finset.univ.biUnion fun a : Fin 7 =>
      (Finset.univ.erase a).biUnion fun b : Fin 7 =>
        (((Finset.univ.erase a).erase b).erase (third0 a b)).image fun c => (a, b, c)
  have hEq : (Finset.univ.filter fun p : Fin 7 × Fin 7 × Fin 7 => isGoodTriple0 p = true) = S := by
    ext ⟨a, b, c⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, isGoodTriple0, Bool.and_eq_true, bne_iff_ne, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hab, hac⟩, hbc⟩, hct⟩
      exact ⟨a, b, ⟨hab.symm, trivial⟩, c, ⟨hct, hbc.symm, hac.symm, trivial⟩, rfl, rfl, rfl⟩
    · rintro ⟨a', b', ⟨hba, _⟩, c', ⟨hct, hcb, hca, _⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨hba.symm, hca.symm⟩, hcb.symm⟩, hct⟩
  rw [hEq, Finset.card_biUnion]
  · have hsum1 : ∀ a : Fin 7,
        ((Finset.univ.erase a).biUnion fun b : Fin 7 =>
          (((Finset.univ.erase a).erase b).erase (third0 a b)).image fun c => (a, b, c)).card = 24 := by
      intro a
      rw [Finset.card_biUnion]
      · have hsum2 : ∀ b ∈ Finset.univ.erase a,
            ((((Finset.univ.erase a).erase b).erase (third0 a b)).image fun c => (a, b, c)).card = 4 := by
          intro b hb
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
          obtain ⟨ht1, ht2⟩ := third0_distinct a b hba.symm
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl hsum2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        decide
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg (fun u => u.2.1) h2).symm
    rw [Finset.sum_congr rfl (fun a _ => hsum1 a), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1'
    obtain ⟨_, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2'
    exact hne (congrArg Prod.fst h2).symm

private lemma card_goodTriple_1 :
    (Finset.univ.filter fun p : Fin 7 × Fin 7 × Fin 7 => isGoodTriple1 p = true).card = 168 := by
  let S : Finset (Fin 7 × Fin 7 × Fin 7) :=
    Finset.univ.biUnion fun a : Fin 7 =>
      (Finset.univ.erase a).biUnion fun b : Fin 7 =>
        (((Finset.univ.erase a).erase b).erase (third1 a b)).image fun c => (a, b, c)
  have hEq : (Finset.univ.filter fun p : Fin 7 × Fin 7 × Fin 7 => isGoodTriple1 p = true) = S := by
    ext ⟨a, b, c⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, isGoodTriple1, Bool.and_eq_true, bne_iff_ne, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hab, hac⟩, hbc⟩, hct⟩
      exact ⟨a, b, ⟨hab.symm, trivial⟩, c, ⟨hct, hbc.symm, hac.symm, trivial⟩, rfl, rfl, rfl⟩
    · rintro ⟨a', b', ⟨hba, _⟩, c', ⟨hct, hcb, hca, _⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨hba.symm, hca.symm⟩, hcb.symm⟩, hct⟩
  rw [hEq, Finset.card_biUnion]
  · have hsum1 : ∀ a : Fin 7,
        ((Finset.univ.erase a).biUnion fun b : Fin 7 =>
          (((Finset.univ.erase a).erase b).erase (third1 a b)).image fun c => (a, b, c)).card = 24 := by
      intro a
      rw [Finset.card_biUnion]
      · have hsum2 : ∀ b ∈ Finset.univ.erase a,
            ((((Finset.univ.erase a).erase b).erase (third1 a b)).image fun c => (a, b, c)).card = 4 := by
          intro b hb
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
          obtain ⟨ht1, ht2⟩ := third1_distinct a b hba.symm
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl hsum2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        decide
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg (fun u => u.2.1) h2).symm
    rw [Finset.sum_congr rfl (fun a _ => hsum1 a), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1'
    obtain ⟨_, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2'
    exact hne (congrArg Prod.fst h2).symm

private lemma card_FanoG0_le : Nat.card FanoG0 ≤ 168 := by
  classical
  let f : FanoG0 → {p : Fin 7 × Fin 7 × Fin 7 // isGoodTriple0 p = true} := fun σ =>
    ⟨(σ.1 0, σ.1 1, σ.1 2), by
      have hpres := (isFano0_iff σ.1).mp σ.2
      simp only [isGoodTriple0, Bool.and_eq_true, bne_iff_ne]
      refine ⟨⟨⟨fun h => absurd (σ.1.injective h) (by decide),
                fun h => absurd (σ.1.injective h) (by decide)⟩,
                fun h => absurd (σ.1.injective h) (by decide)⟩, ?_⟩
      intro h
      rw [← hpres 0 1 (by decide)] at h
      exact absurd (σ.1.injective h) (by decide)⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have h0 : a.1 0 = b.1 0 := congrArg (fun u => u.1.1) hab
    have h1 : a.1 1 = b.1 1 := congrArg (fun u => u.1.2.1) hab
    have h2 : a.1 2 = b.1 2 := congrArg (fun u => u.1.2.2) hab
    have ha := (isFano0_iff a.1).mp a.2
    have hb := (isFano0_iff b.1).mp b.2
    have h3 : a.1 3 = b.1 3 := by
      change a.1 (third0 0 1) = b.1 (third0 0 1)
      rw [ha 0 1 (by decide), hb 0 1 (by decide), h0, h1]
    have h4 : a.1 4 = b.1 4 := by
      change a.1 (third0 1 2) = b.1 (third0 1 2)
      rw [ha 1 2 (by decide), hb 1 2 (by decide), h1, h2]
    have h5 : a.1 5 = b.1 5 := by
      change a.1 (third0 2 3) = b.1 (third0 2 3)
      rw [ha 2 3 (by decide), hb 2 3 (by decide), h2, h3]
    have h6 : a.1 6 = b.1 6 := by
      change a.1 (third0 3 4) = b.1 (third0 3 4)
      rw [ha 3 4 (by decide), hb 3 4 (by decide), h3, h4]
    apply Subtype.ext
    refine Equiv.ext fun x => ?_
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hle := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_eq_fintype_card (α := {p : Fin 7 × Fin 7 × Fin 7 // isGoodTriple0 p = true}),
    Fintype.card_subtype, card_goodTriple_0] at hle
  exact hle

private lemma card_FanoG1_le : Nat.card FanoG1 ≤ 168 := by
  classical
  let f : FanoG1 → {p : Fin 7 × Fin 7 × Fin 7 // isGoodTriple1 p = true} := fun σ =>
    ⟨(σ.1 0, σ.1 1, σ.1 2), by
      have hpres := (isFano1_iff σ.1).mp σ.2
      simp only [isGoodTriple1, Bool.and_eq_true, bne_iff_ne]
      refine ⟨⟨⟨fun h => absurd (σ.1.injective h) (by decide),
                fun h => absurd (σ.1.injective h) (by decide)⟩,
                fun h => absurd (σ.1.injective h) (by decide)⟩, ?_⟩
      intro h
      rw [← hpres 0 1 (by decide)] at h
      exact absurd (σ.1.injective h) (by decide)⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have h0 : a.1 0 = b.1 0 := congrArg (fun u => u.1.1) hab
    have h1 : a.1 1 = b.1 1 := congrArg (fun u => u.1.2.1) hab
    have h2 : a.1 2 = b.1 2 := congrArg (fun u => u.1.2.2) hab
    have ha := (isFano1_iff a.1).mp a.2
    have hb := (isFano1_iff b.1).mp b.2
    have h3 : a.1 3 = b.1 3 := by
      change a.1 (third1 0 2) = b.1 (third1 0 2)
      rw [ha 0 2 (by decide), hb 0 2 (by decide), h0, h2]
    have h4 : a.1 4 = b.1 4 := by
      change a.1 (third1 1 3) = b.1 (third1 1 3)
      rw [ha 1 3 (by decide), hb 1 3 (by decide), h1, h3]
    have h5 : a.1 5 = b.1 5 := by
      change a.1 (third1 2 4) = b.1 (third1 2 4)
      rw [ha 2 4 (by decide), hb 2 4 (by decide), h2, h4]
    have h6 : a.1 6 = b.1 6 := by
      change a.1 (third1 3 5) = b.1 (third1 3 5)
      rw [ha 3 5 (by decide), hb 3 5 (by decide), h3, h5]
    apply Subtype.ext
    refine Equiv.ext fun x => ?_
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hle := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_eq_fintype_card (α := {p : Fin 7 × Fin 7 × Fin 7 // isGoodTriple1 p = true}),
    Fintype.card_subtype, card_goodTriple_1] at hle
  exact hle

private def s7 : Perm (Fin 7) := Equiv.addRight (1 : Fin 7)

private def s3 : Perm (Fin 7) :=
  { toFun := fun x => 2 * x
    invFun := fun x => 4 * x
    left_inv := fun x => by fin_cases x <;> decide
    right_inv := fun x => by fin_cases x <;> decide }

private lemma s7_mem_FanoG0 : s7 ∈ FanoG0 := (isFano0_iff s7).mpr (by decide)
private lemma s3_mem_FanoG0 : s3 ∈ FanoG0 := (isFano0_iff s3).mpr (by decide)
private lemma s7_mem_FanoG1 : s7 ∈ FanoG1 := (isFano1_iff s7).mpr (by decide)
private lemma s3_mem_FanoG1 : s3 ∈ FanoG1 := (isFano1_iff s3).mpr (by decide)

-- All 105 even involutions on Fin 7 either preserve F0, preserve F1, or give an order-5 element with s7^k * s3!
private lemma even_invol_fin7_fano_or_ord5 :
    ∀ a b c d : Fin 7, a < b → a < c → c < d → b ≠ c → b ≠ d →
      let t : Perm (Fin 7) := Equiv.swap a b * Equiv.swap c d
      isFano0 t = true ∨
      isFano1 t = true ∨
      ∃ k : Fin 7, (t * s7 ^ k.val * s3) ^ 5 = 1 ∧ t * s7 ^ k.val * s3 ≠ 1 := by
  decide +kernel

-- Every even involution t on Fin 7 is a product of two disjoint transpositions (a b)(c d)!
private lemma even_invol_fin7_decomp (t : Perm (Fin 7)) (ht2 : t ^ 2 = 1) (ht1 : t ≠ 1)
    (hsign : Equiv.Perm.sign t = 1) :
    ∃ a b c d : Fin 7, a < b ∧ a < c ∧ c < d ∧ b ≠ c ∧ b ≠ d ∧
      t = Equiv.swap a b * Equiv.swap c d := by
  have ht_inv : ∀ x : Fin 7, t (t x) = x := fun x => by
    have : (t * t) x = (1 : Perm (Fin 7)) x := congrArg (fun f : Perm (Fin 7) => f x) (by simpa [sq] using ht2)
    simpa [Equiv.Perm.mul_apply] using this
  let moved : Finset (Fin 7) := Finset.univ.filter fun x => t x ≠ x
  have hmoved_ne : moved.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply ht1
    refine Equiv.ext fun x => ?_
    by_contra hne
    simp only [Equiv.Perm.one_apply] at hne
    have : x ∈ moved := by simp [moved, hne]
    rw [hempty] at this; exact Finset.notMem_empty _ this
  let a : Fin 7 := moved.min' hmoved_ne
  have ha_mem : a ∈ moved := Finset.min'_mem moved hmoved_ne
  have ha_ne : t a ≠ a := (Finset.mem_filter.mp ha_mem).2
  let b : Fin 7 := t a
  have hb_mem : b ∈ moved := by
    simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact ha_ne (by rw [ht_inv a] at h; exact h.symm)
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le moved b hb_mem) ha_ne.symm
  let moved2 : Finset (Fin 7) := (moved.erase a).erase b
  have hmoved2_ne : moved2.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htsw : t = Equiv.swap a b := by
      refine Equiv.ext fun x => ?_
      by_cases hxa : x = a
      · subst hxa; simp [b]
      · by_cases hxb : x = b
        · subst hxb; simp [b, ht_inv a]
        · have hnot : x ∉ moved := by
            intro hm
            have : x ∈ moved2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hm⟩⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          have hfix : t x = x := by
            by_contra hne; exact hnot (by simp [moved, hne])
          rw [hfix, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    rw [htsw, Equiv.Perm.sign_swap hab.ne] at hsign
    exact absurd hsign (by decide)
  let c : Fin 7 := moved2.min' hmoved2_ne
  have hc_mem2 : c ∈ moved2 := Finset.min'_mem moved2 hmoved2_ne
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem2).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem2).2).1
  have hc_mem : c ∈ moved := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem2).2).2
  have hc_ne : t c ≠ c := (Finset.mem_filter.mp hc_mem).2
  have hac : a < c := lt_of_le_of_ne (Finset.min'_le moved c hc_mem) hca.symm
  let d : Fin 7 := t c
  have hda : d ≠ a := fun h => hcb (by have := congrArg t h; rwa [ht_inv c] at this)
  have hdb : d ≠ b := fun h => hca (by have := congrArg t h; rwa [ht_inv c, ht_inv a] at this)
  have hd_mem : d ∈ moved := by
    simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; exact hc_ne (by rw [ht_inv c] at h; exact h.symm)
  have hd_mem2 : d ∈ moved2 := Finset.mem_erase.mpr ⟨hdb, Finset.mem_erase.mpr ⟨hda, hd_mem⟩⟩
  have hcd : c < d := lt_of_le_of_ne (Finset.min'_le moved2 d hd_mem2) hc_ne.symm
  let moved3 : Finset (Fin 7) := (moved2.erase c).erase d
  have hmoved3_empty : moved3 = ∅ := by
    by_contra hne
    obtain ⟨e, he3⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hed : e ≠ d := (Finset.mem_erase.mp he3).1
    have hec : e ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp he3).2).1
    have he2 : e ∈ moved2 := (Finset.mem_erase.mp (Finset.mem_erase.mp he3).2).2
    have heb : e ≠ b := (Finset.mem_erase.mp he2).1
    have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp he2).2).1
    have he_ne : t e ≠ e := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he2).2).2).2
    let f : Fin 7 := t e
    have hfa : f ≠ a := fun h => heb (by have := congrArg t h; rwa [ht_inv e] at this)
    have hfb : f ≠ b := fun h => hea (by have := congrArg t h; rwa [ht_inv e, ht_inv a] at this)
    have hfc : f ≠ c := fun h => hed (by have := congrArg t h; rwa [ht_inv e] at this)
    have hfd : f ≠ d := fun h => hec (by have := congrArg t h; rwa [ht_inv e, ht_inv c] at this)
    have htsw3 : t = Equiv.swap a b * Equiv.swap c d * Equiv.swap e f := by
      refine Equiv.ext fun x => ?_
      by_cases hxa : x = a
      · subst hxa
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hea.symm hfa.symm,
          Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm, Equiv.swap_apply_left, b]
      · by_cases hxb : x = b
        · subst hxb
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne heb.symm hfb.symm,
            Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm, Equiv.swap_apply_right, b, ht_inv a]
        · by_cases hxc : x = c
          · subst hxc
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hec.symm hfc.symm,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hda hdb, d]
          · by_cases hxd : x = d
            · subst hxd
              simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hed.symm hfd.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb, d, ht_inv c]
            · by_cases hxe : x = e
              · subst hxe
                simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hfc hfd, Equiv.swap_apply_of_ne_of_ne hfa hfb, f]
              · by_cases hxf : x = f
                · subst hxf
                  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne hec hed, Equiv.swap_apply_of_ne_of_ne hea heb, f, ht_inv e]
                · have htx : t x = x := by
                    have htx_ne : t x ≠ a ∧ t x ≠ b ∧ t x ≠ c ∧ t x ≠ d ∧ t x ≠ e ∧ t x ≠ f := by
                      refine ⟨fun h => hxb (by have := congrArg t h; rwa [ht_inv x] at this),
                              fun h => hxa (by have := congrArg t h; rwa [ht_inv x, ht_inv a] at this),
                              fun h => hxd (by have := congrArg t h; rwa [ht_inv x] at this),
                              fun h => hxc (by have := congrArg t h; rwa [ht_inv x, ht_inv c] at this),
                              fun h => hxf (by have := congrArg t h; rwa [ht_inv x] at this),
                              fun h => hxe (by have := congrArg t h; rwa [ht_inv x, ht_inv e] at this)⟩
                    let S6 : Finset (Fin 7) := {a, b, c, d, e, f}
                    have hS6_card : S6.card = 6 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                        Finset.card_insert_of_notMem, Finset.card_singleton]
                      · simp only [Finset.mem_singleton]; exact he_ne.symm
                      · simp [hed.symm, hfd.symm]
                      · simp [hcd.ne, hec.symm, hfc.symm]
                      · simp [hcb.symm, hdb.symm, heb.symm, hfb.symm]
                      · simp [hab.ne, hca.symm, hda.symm, hea.symm, hfa.symm]
                    have hcompl : S6ᶜ.card = 1 := by
                      rw [Finset.card_compl, Fintype.card_fin, hS6_card]
                    have hx_in : x ∈ S6ᶜ := by simp [S6, hxa, hxb, hxc, hxd, hxe, hxf]
                    have htx_in : t x ∈ S6ᶜ := by simp [S6, htx_ne.1, htx_ne.2.1, htx_ne.2.2.1, htx_ne.2.2.2.1, htx_ne.2.2.2.2.1, htx_ne.2.2.2.2.2]
                    exact Finset.card_le_one.mp (by omega : S6ᶜ.card ≤ 1) (t x) htx_in x hx_in
                  rw [htx, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_of_ne_of_ne hxe hxf,
                    Equiv.swap_apply_of_ne_of_ne hxc hxd,
                    Equiv.swap_apply_of_ne_of_ne hxa hxb]
    rw [htsw3, map_mul, map_mul, Equiv.Perm.sign_swap hab.ne, Equiv.Perm.sign_swap hcd.ne,
      Equiv.Perm.sign_swap he_ne.symm] at hsign
    exact absurd hsign (by decide)
  refine ⟨a, b, c, d, hab, hac, hcd, hcb.symm, hdb.symm, ?_⟩
  refine Equiv.ext fun x => ?_
  by_cases hxa : x = a
  · subst hxa
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca.symm hda.symm,
      Equiv.swap_apply_left, b]
  · by_cases hxb : x = b
    · subst hxb
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm,
        Equiv.swap_apply_right, b, ht_inv a]
    · by_cases hxc : x = c
      · subst hxc
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hda hdb, d]
      · by_cases hxd : x = d
        · subst hxd
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hca hcb, d, ht_inv c]
        · have hfix : t x = x := by
            by_contra hne
            have : x ∈ moved3 := Finset.mem_erase.mpr ⟨hxd, Finset.mem_erase.mpr ⟨hxc,
              Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, by simp [moved, hne]⟩⟩⟩⟩
            rw [hmoved3_empty] at this; exact Finset.notMem_empty _ this
          rw [hfix, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxc hxd,
            Equiv.swap_apply_of_ne_of_ne hxa hxb]

-- Every simple group of order 168 has an index-7 subgroup (exact same counting as 264!).
private lemma exists_index_seven_of_card_168 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 168) :
    ∃ M : Subgroup S, M.index = 7 := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  by_contra hno7
  push Not at hno7
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h7card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa using sylow_card_of_pow (p := 7) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h3card : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P => by
    simpa using sylow_card_of_pow (p := 3) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  have h2card : ∀ P : Sylow 2 S, Nat.card P = 8 := fun P => by
    simpa using sylow_card_of_pow (p := 2) (k := 3) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h7gt, h7dvd, h7mod, _⟩ := sylow_count_spec (p := 7) hnc (by rw [hcard]; decide)
  have hfac7 : (Nat.card S).factorization 7 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac7, hcard] at h7dvd
  have h7eq : Nat.card (Sylow 7 S) = 8 := by
    have hle := Nat.le_of_dvd (by decide) h7dvd
    interval_cases h : Nat.card (Sylow 7 S) <;> omega
  obtain ⟨h3gt, h3dvd, h3mod, h3fac⟩ := sylow_count_spec (p := 3) hnc (by rw [hcard]; decide)
  have hfac3 : (Nat.card S).factorization 3 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac3, hcard] at h3dvd; rw [hcard] at h3fac
  have h3eq : Nat.card (Sylow 3 S) = 28 := by
    have hle := Nat.le_of_dvd (by decide) h3dvd
    have hcases : Nat.card (Sylow 3 S) = 7 ∨ Nat.card (Sylow 3 S) = 28 := by
      have hc : Nat.card (Sylow 3 S) = 4 ∨ Nat.card (Sylow 3 S) = 7 ∨ Nat.card (Sylow 3 S) = 28 := by
        interval_cases h : Nat.card (Sylow 3 S) <;> omega
      rcases hc with h4 | h7 | h28
      · rw [h4] at h3fac; exact absurd h3fac (by decide)
      · exact Or.inl h7
      · exact Or.inr h28
    rcases hcases with h7 | h28
    · exfalso; obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 S))
      exact hno7 (Subgroup.normalizer (P : Set S))
        (by rw [← Sylow.card_eq_index_normalizer P, h7])
    · exact h28
  obtain ⟨h2gt, h2dvd, h2mod, h2fac⟩ := sylow_count_spec (p := 2) hnc (by rw [hcard]; decide)
  have hfac2 : (Nat.card S).factorization 2 = 3 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac2, hcard] at h2dvd; rw [hcard] at h2fac
  have h2eq : Nat.card (Sylow 2 S) = 21 := by
    have hle := Nat.le_of_dvd (by decide) h2dvd
    have hcases : Nat.card (Sylow 2 S) = 7 ∨ Nat.card (Sylow 2 S) = 21 := by
      have hc : Nat.card (Sylow 2 S) = 3 ∨ Nat.card (Sylow 2 S) = 7 ∨ Nat.card (Sylow 2 S) = 21 := by
        interval_cases h : Nat.card (Sylow 2 S) <;> omega
      rcases hc with h3 | h7 | h21
      · rw [h3] at h2fac; exact absurd h2fac (by decide)
      · exact Or.inl h7
      · exact Or.inr h21
    rcases hcases with h7 | h21
    · exfalso; obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 S))
      exact hno7 (Subgroup.normalizer (P : Set S))
        (by rw [← Sylow.card_eq_index_normalizer P, h7])
    · exact h21
  have hdisj2 : ∀ P Q : Sylow 2 S, P ≠ Q → Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) ≤ 2 := by
    intro P Q hPQ
    by_contra hgt2; push Not at hgt2
    let I : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
    have hd : Nat.card I ∣ 8 := by rw [← h2card P]; exact Subgroup.card_dvd_of_le inf_le_left
    have hI4 : Nat.card I = 4 := by
      have hle := Nat.le_of_dvd (by decide) hd
      have hne8 : Nat.card I ≠ 8 := by
        intro h8
        have hPeq := Subgroup.eq_of_le_of_card_ge (H := I) (K := (P : Subgroup S)) inf_le_left (by rw [h8, h2card P])
        have hQeq := Subgroup.eq_of_le_of_card_ge (H := I) (K := (Q : Subgroup S)) inf_le_right (by rw [h8, h2card Q])
        exact hPQ (Sylow.ext (by ext x; have := hPeq.symm.trans hQeq; simp [this]))
      interval_cases h : Nat.card I <;> omega
    have hPle : (P : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
      have hidx : (I.subgroupOf (P : Subgroup S)).index = 2 := by
        have hcardI : Nat.card (I.subgroupOf (P : Subgroup S)) = Nat.card I :=
          card_subgroupOf_eq inf_le_left
        have hm := (I.subgroupOf (P : Subgroup S)).card_mul_index
        rw [hcardI, hI4, h2card P] at hm; omega
      have hnorm := Subgroup.normal_of_index_eq_two hidx
      intro x hx; rw [Subgroup.mem_normalizer_iff]; intro y
      constructor
      · intro hy; exact hnorm.conj_mem ⟨y, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ hy ⟨x, hx⟩
      · intro hy
        have h1 := hnorm.conj_mem ⟨x * y * x⁻¹, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ hy (⟨x, hx⟩ : (P : Subgroup S))⁻¹
        have hval : (((⟨x, hx⟩ : (P : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (P : Subgroup S))⁻¹)⁻¹ : (P : Subgroup S)) : S) = y := by
          simp [mul_assoc]
        have h1' : (((⟨x, hx⟩ : (P : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_left : I ≤ (P : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (P : Subgroup S))⁻¹)⁻¹ : (P : Subgroup S)) : S) ∈ I := h1
        rwa [hval] at h1' 
    have hQle : (Q : Subgroup S) ≤ Subgroup.normalizer (I : Set S) := by
      have hidx : (I.subgroupOf (Q : Subgroup S)).index = 2 := by
        have hcardI : Nat.card (I.subgroupOf (Q : Subgroup S)) = Nat.card I :=
          card_subgroupOf_eq inf_le_right
        have hm := (I.subgroupOf (Q : Subgroup S)).card_mul_index
        rw [hcardI, hI4, h2card Q] at hm; omega
      have hnorm := Subgroup.normal_of_index_eq_two hidx
      intro x hx; rw [Subgroup.mem_normalizer_iff]; intro y
      constructor
      · intro hy; exact hnorm.conj_mem ⟨y, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ hy ⟨x, hx⟩
      · intro hy
        have h1 := hnorm.conj_mem ⟨x * y * x⁻¹, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ hy (⟨x, hx⟩ : (Q : Subgroup S))⁻¹
        have hval : (((⟨x, hx⟩ : (Q : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (Q : Subgroup S))⁻¹)⁻¹ : (Q : Subgroup S)) : S) = y := by
          simp [mul_assoc]
        have h1' : (((⟨x, hx⟩ : (Q : Subgroup S))⁻¹ * ⟨x * y * x⁻¹, (inf_le_right : I ≤ (Q : Subgroup S)) hy⟩ * ((⟨x, hx⟩ : (Q : Subgroup S))⁻¹)⁻¹ : (Q : Subgroup S)) : S) ∈ I := h1
        rwa [hval] at h1' 
    let N := Subgroup.normalizer (I : Set S)
    let Hsup : Subgroup S := (P : Subgroup S) ⊔ (Q : Subgroup S)
    have hge := card_sup_ge_of_inf (P : Subgroup S) (Q : Subgroup S)
    change Nat.card (P : Subgroup S) * Nat.card (Q : Subgroup S) ≤ Nat.card I * Nat.card Hsup at hge
    rw [h2card P, h2card Q, hI4] at hge
    have hNge : 16 ≤ Nat.card N := by
      have hle : Nat.card Hsup ≤ Nat.card N :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (sup_le hPle hQle))
      omega
    have h8dvd : 8 ∣ Nat.card N := by rw [← h2card P]; exact Subgroup.card_dvd_of_le hPle
    have hNdvd : Nat.card N ∣ 168 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
    have hNne : N ≠ ⊤ := by
      intro htop
      have hInorm : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hInorm with hbot | hItop
      · rw [hbot, Subgroup.card_bot] at hI4; omega
      · rw [hItop, Subgroup.card_top, hcard] at hI4; omega
    have hNlt : Nat.card N < 168 := by
      by_contra hge'; exact hNne (Subgroup.eq_top_of_card_eq N (by
        have := Nat.le_of_dvd (by decide) hNdvd; omega))
    have hNcases : Nat.card N = 24 ∨ Nat.card N = 56 := by
      obtain ⟨d, hd⟩ := h8dvd
      rw [hd] at hNdvd hNge hNlt
      have hd_dvd : d ∣ 21 := by obtain ⟨r, hr⟩ := hNdvd; exact ⟨r, by nlinarith⟩
      have hd_le : d ≤ 21 := Nat.le_of_dvd (by decide) hd_dvd
      have hd_cases : d = 3 ∨ d = 7 := by interval_cases d <;> omega
      rcases hd_cases with rfl | rfl <;> (rw [hd]; decide)
    have hm := N.card_mul_index; rw [hcard] at hm
    rcases hNcases with h24 | h56
    · rw [h24] at hm; exact hno7 N (by omega)
    · rw [h56] at hm
      have hfac := two_mul_card_dvd_index_factorial hnc hNne
      rw [hcard, (by omega : N.index = 3)] at hfac; exact absurd hfac (by decide)
  have hPnc : ∀ P : Sylow 2 S, ¬ IsMulCommutative P := by
    intro P hc
    apply not_normalizer_le_centralizer_of_simple (p := 2) hnc (by rw [hcard]; decide) P
    have hNcard : Nat.card (Subgroup.normalizer (P : Set S)) = 8 := by
      have hm := (Subgroup.normalizer (P : Set S)).card_mul_index
      rw [← Sylow.card_eq_index_normalizer P, h2eq, hcard] at hm; omega
    have hNeq : Subgroup.normalizer (P : Set S) = (P : Subgroup S) :=
      (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by
        change Nat.card (Subgroup.normalizer (P : Set S)) ≤ Nat.card (P : Subgroup S)
        rw [h2card P, hNcard])).symm
    rw [hNeq]
    intro x hx; rw [Subgroup.mem_centralizer_iff]; intro y hy
    exact congrArg Subtype.val (hc.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hCz_eq : ∀ (P : Sylow 2 S) (z : S), z ∈ (P : Subgroup S) → z ≠ 1 →
      (∀ x ∈ (P : Subgroup S), x * z = z * x) →
      Subgroup.centralizer ({z} : Set S) = (P : Subgroup S) := by
    intro P z hzP hz1 hcomm
    let C := Subgroup.centralizer ({z} : Set S)
    have hPleC : (P : Subgroup S) ≤ C := by
      intro x hx; rw [Subgroup.mem_centralizer_iff]; intro y hy
      rw [Set.mem_singleton_iff] at hy; subst hy; exact (hcomm x hx).symm
    have h8dvd : 8 ∣ Nat.card C := by rw [← h2card P]; exact Subgroup.card_dvd_of_le hPleC
    have hCdvd : Nat.card C ∣ 168 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card C
    have hCne : C ≠ ⊤ := by
      intro htop
      have hzC : z ∈ Subgroup.center S := by
        rw [Subgroup.mem_center_iff]; intro g
        have hg : g ∈ C := by rw [htop]; trivial
        exact (Subgroup.mem_centralizer_iff.mp hg z rfl).symm
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (inferInstance : (Subgroup.center S).Normal) with hbot | hZtop
      · exact hz1 (Subgroup.mem_bot.mp (hbot ▸ hzC))
      · apply hnc; refine ⟨⟨fun a b => ?_⟩⟩
        have ha : a ∈ Subgroup.center S := by rw [hZtop]; trivial
        exact (Subgroup.mem_center_iff.mp ha b).symm
    have hClt : Nat.card C < 168 := by
      by_contra hge'; exact hCne (Subgroup.eq_top_of_card_eq C (by
        have := Nat.le_of_dvd (by decide) hCdvd; omega))
    have hC8 : Nat.card C = 8 := by
      have hcases : Nat.card C = 8 ∨ Nat.card C = 24 ∨ Nat.card C = 56 := by
        obtain ⟨d, hd⟩ := h8dvd
        rw [hd] at hCdvd hClt
        have hd_dvd : d ∣ 21 := by obtain ⟨r, hr⟩ := hCdvd; exact ⟨r, by nlinarith⟩
        have hd_le : d ≤ 21 := Nat.le_of_dvd (by decide) hd_dvd
        have hd_cases : d = 1 ∨ d = 3 ∨ d = 7 := by interval_cases d <;> omega
        rcases hd_cases with rfl | rfl | rfl <;> (rw [hd]; decide)
      have hm := C.card_mul_index; rw [hcard] at hm
      rcases hcases with h8 | h24 | h56
      · exact h8
      · rw [h24] at hm; exact absurd (by omega : C.index = 7) (hno7 C)
      · rw [h56] at hm
        exfalso
        have hfac := two_mul_card_dvd_index_factorial hnc hCne
        rw [hcard, (by omega : C.index = 3)] at hfac; exact absurd hfac (by decide)
    exact (Subgroup.eq_of_le_of_card_ge hPleC (by rw [h2card P, hC8])).symm
  let ord4Set (P : Sylow 2 S) : Finset S :=
    Finset.univ.filter fun g : S => g ∈ (P : Subgroup S) ∧ orderOf g = 4
  let zOf (P : Sylow 2 S) : S :=
    ((order8_nonabelian_structure (h2card P) (hPnc P)).1.choose : P).1
  have hzOf_mem : ∀ P : Sylow 2 S, zOf P ∈ (P : Subgroup S) := fun P =>
    ((order8_nonabelian_structure (h2card P) (hPnc P)).1.choose : P).2
  have hzOf_ord : ∀ P : Sylow 2 S, orderOf (zOf P) = 2 := fun P => by
    have h := (order8_nonabelian_structure (h2card P) (hPnc P)).1.choose_spec.2.1
    simpa [zOf, Subgroup.orderOf_mk] using h
  have hzOf_cent : ∀ P : Sylow 2 S, ∀ x ∈ (P : Subgroup S), x * zOf P = zOf P * x := fun P x hx => by
    have h := (order8_nonabelian_structure (h2card P) (hPnc P)).1.choose_spec.1
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp h ⟨x, hx⟩)
  let piece (P : Sylow 2 S) : Finset S := insert (zOf P) (ord4Set P)
  have hpiece_card : ∀ P : Sylow 2 S, 3 ≤ (piece P).card := by
    intro P
    rw [Finset.card_insert_of_notMem (by simp [ord4Set, hzOf_ord P])]
    have h2le : 2 ≤ (ord4Set P).card := by
      have h := (order8_nonabelian_structure (h2card P) (hPnc P)).2
      let f : {x : P // orderOf x = 4} → {g : S // g ∈ ord4Set P} := fun x =>
        ⟨x.1.1, by simp [ord4Set, ← Subgroup.orderOf_mk x.1.1 x.1.2, x.2]⟩
      have hfinj : Function.Injective f := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun u => u.1) hab))
      have hle := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_subtype] at hle
      have : (Finset.univ.filter fun g : S => g ∈ ord4Set P).card = (ord4Set P).card := by
        congr 1; ext g; simp
      rw [this] at hle
      exact h.trans hle
    omega
  have hpiece_disj : ∀ P Q : Sylow 2 S, P ≠ Q → Disjoint (piece P) (piece Q) := by
    intro P Q hPQ
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    have hne1 : g ≠ 1 := by
      rcases Finset.mem_insert.mp hgP with rfl | h4
      · intro h1; have := hzOf_ord P; rw [h1, orderOf_one] at this; omega
      · simp only [ord4Set, Finset.mem_filter, Finset.mem_univ, true_and] at h4
        intro h1; rw [h1, orderOf_one] at h4; omega
    have hgPmem : g ∈ (P : Subgroup S) := by
      rcases Finset.mem_insert.mp hgP with rfl | h4
      · exact hzOf_mem P
      · exact (Finset.mem_filter.mp h4).2.1
    have hgQmem : g ∈ (Q : Subgroup S) := by
      rcases Finset.mem_insert.mp hgQ with rfl | h4
      · exact hzOf_mem Q
      · exact (Finset.mem_filter.mp h4).2.1
    rcases Finset.mem_insert.mp hgP with rfl | h4P
    · rcases Finset.mem_insert.mp hgQ with hzeq | h4Q
      · have hCP := hCz_eq P (zOf P) (hzOf_mem P) hne1 (hzOf_cent P)
        have hCQ := hCz_eq Q (zOf Q) (hzOf_mem Q) (by rwa [← hzeq]) (hzOf_cent Q)
        rw [← hzeq] at hCQ
        exact hPQ (Sylow.ext (by ext x; have := hCP.symm.trans hCQ; simp [this]))
      · have := (Finset.mem_filter.mp h4Q).2.2; have := hzOf_ord P; omega
    · have hord4 : orderOf g = 4 := (Finset.mem_filter.mp h4P).2.2
      have hd4 : 4 ∣ Nat.card ((P : Subgroup S) ⊓ (Q : Subgroup S) : Subgroup S) := by
        let J : Subgroup S := (P : Subgroup S) ⊓ (Q : Subgroup S)
        have h := orderOf_dvd_natCard (⟨g, ⟨hgPmem, hgQmem⟩⟩ : J)
        have ho : orderOf (⟨g, ⟨hgPmem, hgQmem⟩⟩ : J) = orderOf g := Subgroup.orderOf_mk (H := J) g _
        rw [ho, hord4] at h
        exact h
      have hle4 := Nat.le_of_dvd Nat.card_pos hd4
      have := hdisj2 P Q hPQ; omega
  let S2 : Finset S := Finset.univ.biUnion piece
  have hS2_card : 63 ≤ S2.card := by
    rw [Finset.card_biUnion (fun P _ Q _ hPQ => hpiece_disj P Q hPQ)]
    have hsum : ∑ _P : Sylow 2 S, 3 ≤ ∑ P : Sylow 2 S, (piece P).card :=
      Finset.sum_le_sum fun P _ => hpiece_card P
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, h2eq] at hsum
    omega
  obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 2 S))
  have hex_extra : 64 ≤ (S2 ∪ (Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) ∧ g ≠ 1)).card := by
    by_cases h4ge3 : 3 ≤ (ord4Set P0).card
    · have hp4 : 4 ≤ (piece P0).card := by
        rw [Finset.card_insert_of_notMem (by simp [ord4Set, hzOf_ord P0])]; omega
      have hS2_64 : 64 ≤ S2.card := by
        rw [Finset.card_biUnion (fun P _ Q _ hPQ => hpiece_disj P Q hPQ)]
        have hsplit := Finset.add_sum_erase Finset.univ (fun P : Sylow 2 S => (piece P).card) (Finset.mem_univ P0)
        have hrest : (Finset.univ.erase P0).card * 3 ≤ ∑ P ∈ Finset.univ.erase P0, (piece P).card := by
          calc (Finset.univ.erase P0).card * 3 = ∑ _P ∈ Finset.univ.erase P0, 3 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ P ∈ Finset.univ.erase P0, (piece P).card := Finset.sum_le_sum fun P _ => hpiece_card P
        have hc_erase : (Finset.univ.erase P0).card = 20 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ P0), Finset.card_univ, ← Nat.card_eq_fintype_card, h2eq]
        omega
      exact hS2_64.trans (Finset.card_le_card Finset.subset_union_left)
    · have hp_le3 : (piece P0).card ≤ 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ord4Set, hzOf_ord P0])]; omega
      let sP0 : Finset S := Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) ∧ g ≠ 1
      have hsP0_card : sP0.card = 7 := by
        have h1 : (1 : S) ∈ Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) := by simp
        have hsplit : sP0 = (Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S)).erase 1 := by
          ext g; simp [sP0, and_comm]
        rw [hsplit, Finset.card_erase_of_mem h1]
        have := h2card P0; rw [Nat.card_eq_fintype_card] at this
        simpa [Fintype.card_subtype] using this
      obtain ⟨y, hyP0, hynPiece⟩ : ∃ y ∈ sP0, y ∉ piece P0 := by
        by_contra h; push Not at h; have := Finset.card_le_card h; omega
      have hynS2 : y ∉ S2 := by
        intro hyS2
        simp only [S2, Finset.mem_biUnion, Finset.mem_univ, true_and] at hyS2
        obtain ⟨Q, hyQ⟩ := hyS2
        have hQP0 : Q ≠ P0 := fun h => hynPiece (h ▸ hyQ)
        have hyP0mem : y ∈ (P0 : Subgroup S) := (Finset.mem_filter.mp hyP0).2.1
        have hy1 : y ≠ 1 := (Finset.mem_filter.mp hyP0).2.2
        rcases Finset.mem_insert.mp hyQ with rfl | h4Q
        · have hCy_ge4 : 4 ≤ Nat.card ((P0 : Subgroup S) ⊓ Subgroup.centralizer ({zOf Q} : Set S) : Subgroup S) := by
            have hne_z : zOf P0 ≠ zOf Q := fun h => hynPiece (h ▸ Finset.mem_insert_self _ _)
            let s4 : Finset S := {1, zOf P0, zOf Q, zOf P0 * zOf Q}
            have h1a : (1 : S) ≠ zOf P0 := fun h => by have := hzOf_ord P0; rw [← h, orderOf_one] at this; omega
            have h1b : (1 : S) ≠ zOf Q := fun h => hy1 h.symm
            have h1c : (1 : S) ≠ zOf P0 * zOf Q := by
              intro h
              have hinv : zOf Q = (zOf P0)⁻¹ := eq_inv_of_mul_eq_one_right h.symm
              have hsq : zOf P0 * zOf P0 = 1 := by have h := pow_orderOf_eq_one (zOf P0); rw [hzOf_ord P0, sq] at h; exact h
              exact hne_z ((eq_inv_of_mul_eq_one_right hsq).trans hinv.symm)
            have hac : zOf P0 ≠ zOf P0 * zOf Q := fun h => h1b (mul_left_cancel (a := zOf P0) (by simpa using h))
            have hbc : zOf Q ≠ zOf P0 * zOf Q := fun h => h1a (mul_right_cancel (b := zOf Q) (by simpa using h))
            have hs4_card : s4.card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hbc]
              · simp [hne_z, hac]
              · simp [h1a, h1b, h1c]
            have hsub : s4 ⊆ Finset.univ.filter fun g : S =>
                g ∈ ((P0 : Subgroup S) ⊓ Subgroup.centralizer ({zOf Q} : Set S) : Subgroup S) := by
              intro g hg
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hcomm_pq : zOf P0 * zOf Q = zOf Q * zOf P0 := (hzOf_cent P0 (zOf Q) hyP0mem).symm
              simp only [s4, Finset.mem_insert, Finset.mem_singleton] at hg
              rcases hg with rfl | rfl | rfl | rfl
              · exact Subgroup.one_mem _
              · exact ⟨hzOf_mem P0, Subgroup.mem_centralizer_iff.mpr fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; exact hcomm_pq.symm⟩
              · exact ⟨hyP0mem, Subgroup.mem_centralizer_iff.mpr fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; rfl⟩
              · exact ⟨(P0 : Subgroup S).mul_mem (hzOf_mem P0) hyP0mem,
                  Subgroup.mem_centralizer_iff.mpr fun u hu => by
                    rw [Set.mem_singleton_iff] at hu; subst hu
                    calc zOf Q * (zOf P0 * zOf Q) = (zOf Q * zOf P0) * zOf Q := by group
                      _ = (zOf P0 * zOf Q) * zOf Q := by rw [← hcomm_pq]⟩
            have hle := Finset.card_le_card hsub; rw [hs4_card] at hle
            simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hle
          have hCQ := hCz_eq Q (zOf Q) (hzOf_mem Q) hy1 (hzOf_cent Q)
          rw [hCQ] at hCy_ge4; have := hdisj2 P0 Q hQP0.symm; omega
        · exact hynPiece (Finset.mem_insert_of_mem (by simp [ord4Set, hyP0mem, (Finset.mem_filter.mp h4Q).2.2]))
      have hsub : insert y S2 ⊆ S2 ∪ sP0 := fun g hg => by
        rcases Finset.mem_insert.mp hg with rfl | hgS2
        · exact Finset.mem_union_right _ hyP0
        · exact Finset.mem_union_left _ hgS2
      have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hynS2] at hle
      change 64 ≤ (S2 ∪ sP0).card; omega
  let S7 : Finset S := Finset.univ.biUnion fun P : Sylow 7 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  let S3 : Finset S := Finset.univ.biUnion fun P : Sylow 3 S =>
    @Finset.filter S (fun g => g ∈ (P : Subgroup S) ∧ g ≠ 1) (Classical.decPred _) Finset.univ
  have hc7 : S7.card = 48 := by rw [card_sUnion_sylow_prime h7card, h7eq]
  have hc3 : S3.card = 56 := by rw [card_sUnion_sylow_prime h3card, h3eq]
  have hdisj73 := disjoint_p_q_elements (p := 7) (q := 3) (a := 1) (b := 1) (by decide)
    (fun P => by rw [h7card P]; rfl) (fun Q => by rw [h3card Q]; rfl)
  let S2' := S2 ∪ (Finset.univ.filter fun g : S => g ∈ (P0 : Subgroup S) ∧ g ≠ 1)
  have hS2'_ord : ∀ g ∈ S2', g ≠ 1 ∧ orderOf g ∣ 8 := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg2 | hgP0
    · simp only [S2, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg2
      obtain ⟨P, hgP⟩ := hg2
      rcases Finset.mem_insert.mp hgP with rfl | h4
      · refine ⟨fun h1 => by have := hzOf_ord P; rw [h1, orderOf_one] at this; omega, by rw [hzOf_ord P]; decide⟩
      · simp only [ord4Set, Finset.mem_filter, Finset.mem_univ, true_and] at h4
        refine ⟨fun h1 => by rw [h1, orderOf_one] at h4; omega, by rw [h4.2]; decide⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgP0
      refine ⟨hgP0.2, ?_⟩
      have := orderOf_dvd_natCard (⟨g, hgP0.1⟩ : (P0 : Subgroup S))
      rwa [Subgroup.orderOf_mk, h2card P0] at this
  have hdisj_73_2 : Disjoint (S7 ∪ S3) S2' := by
    rw [Finset.disjoint_left]
    intro g hg73 hg2
    obtain ⟨hne1, hd8⟩ := hS2'_ord g hg2
    rcases Finset.mem_union.mp hg73 with hg7 | hg3
    · simp only [S7, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg7
      obtain ⟨R, hR, _⟩ := hg7
      have hd7 : orderOf g ∣ 7 := by
        have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
        rwa [Subgroup.orderOf_mk, h7card R] at this
      exact hne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd7 hd8)))
    · simp only [S3, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and] at hg3
      obtain ⟨R, hR, _⟩ := hg3
      have hd3 : orderOf g ∣ 3 := by
        have := orderOf_dvd_natCard (⟨g, hR⟩ : (R : Subgroup S))
        rwa [Subgroup.orderOf_mk, h3card R] at this
      exact hne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd hd3 hd8)))
  have h1_not : (1 : S) ∉ (S7 ∪ S3) ∪ S2' := by
    intro h1
    rcases Finset.mem_union.mp h1 with h73 | h2
    · rcases Finset.mem_union.mp h73 with h7 | h3
      · simp [S7] at h7
      · simp [S3] at h3
    · exact (hS2'_ord 1 h2).1 rfl
  have hle : (insert (1 : S) ((S7 ∪ S3) ∪ S2')).card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem h1_not, Finset.card_union_of_disjoint hdisj_73_2,
    Finset.card_union_of_disjoint hdisj73, hc7, hc3, ← Nat.card_eq_fintype_card, hcard] at hle
  change 64 ≤ S2'.card at hex_extra
  omega

private lemma iso_Fano_of_card_168 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 168) :
    Nonempty (S ≃* FanoG0) ∨ Nonempty (S ≃* FanoG1) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨M, hidx7⟩ := exists_index_seven_of_card_168 hnc hcard
  obtain ⟨ψ, hψinj⟩ := embed_alternatingGroup_of_index hnc hidx7 (by decide)
  -- Work inside G = ψ.range ≤ alternatingGroup (Fin 7) ≤ Perm (Fin 7) (still simple of order 168!).
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h7card : ∀ P : Sylow 7 S, Nat.card P = 7 := fun P => by
    simpa using sylow_card_of_pow (p := 7) (k := 1) (by rw [hcard]; decide) (by rw [hcard]; decide) P
  obtain ⟨h7gt, h7dvd, h7mod, _⟩ := sylow_count_spec (p := 7) hnc (by rw [hcard]; decide)
  have hfac7 : (Nat.card S).factorization 7 = 1 := by
    rw [hcard]; exact factorization_eq_of_powVal (by decide) (by decide) (by decide) (by decide)
  rw [hfac7, hcard] at h7dvd
  have h7eq : Nat.card (Sylow 7 S) = 8 := by
    have hle := Nat.le_of_dvd (by decide) h7dvd
    interval_cases h : Nat.card (Sylow 7 S) <;> omega
  obtain ⟨P7⟩ := (inferInstance : Nonempty (Sylow 7 S))
  let N7 := Subgroup.normalizer (P7 : Set S)
  have hN7card : Nat.card N7 = 21 := by
    have hm := N7.card_mul_index
    rw [← Sylow.card_eq_index_normalizer P7, h7eq, hcard] at hm; omega
  -- Pick x ∈ P7 of order 7, and y ∈ N7 of order 3 with y * x * y⁻¹ = x^2 (replace y by y⁻¹ if y x y⁻¹ = x^4!).
  obtain ⟨x, hxP, hx1⟩ : ∃ x ∈ (P7 : Subgroup S), x ≠ 1 := by
    by_contra h; push Not at h
    have := h7card P7; rw [(Subgroup.eq_bot_iff_forall _).mpr h, Subgroup.card_bot] at this; omega
  have hxord : orderOf x = 7 := by
    have hd : orderOf x ∣ 7 := by
      have := orderOf_dvd_natCard (⟨x, hxP⟩ : (P7 : Subgroup S))
      rwa [Subgroup.orderOf_mk, h7card P7] at this
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h1 | h7
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact h7
  have h3dvdN7 : 3 ∣ Fintype.card N7 := by rw [← Nat.card_eq_fintype_card, hN7card]; decide
  obtain ⟨⟨y0, hy0N⟩, hy0ord⟩ := exists_prime_orderOf_dvd_card 3 h3dvdN7
  have hy0ordS : orderOf y0 = 3 := by rwa [Subgroup.orderOf_mk] at hy0ord
  have hP7eq : Subgroup.closure ({x} : Set S) = (P7 : Subgroup S) := by
    have hle := (Subgroup.closure_le (P7 : Subgroup S)).mpr (Set.singleton_subset_iff.mpr hxP)
    have hd := Subgroup.card_dvd_of_le hle; rw [h7card P7] at hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with h1 | h7
    · exfalso; have hbot := Subgroup.card_eq_one.mp h1
      exact hx1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure (by simp)))
    · exact Subgroup.eq_of_le_of_card_ge hle (by rw [h7, h7card P7])
  -- y0 * x * y0⁻¹ = x^k with k^3 ≡ 1 mod 7 and k ≠ 1 (by Burnside transfer!), so k ∈ {2, 4}!
  have hy0_not_comm : y0 * x * y0⁻¹ ≠ x := by
    intro hcomm
    apply not_normalizer_le_centralizer_of_simple (p := 7) hnc (by rw [hcard]; decide) P7
    have hyx : x * y0 = y0 * x := by calc x * y0 = (y0 * x * y0⁻¹) * y0 := by rw [hcomm]
      _ = y0 * x := by group
    have hy_cent : y0 ∈ Subgroup.centralizer ((P7 : Subgroup S) : Set S) := by
      rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [← hP7eq] at hz
      refine Subgroup.closure_induction (fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; exact hyx)
        (by simp) (fun a b _ _ ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
        (fun a _ ha => by calc a⁻¹ * y0 = a⁻¹ * (y0 * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * y0) * a⁻¹ := by rw [ha]
          _ = y0 * a⁻¹ := by group) hz
    have hP_cent : (P7 : Subgroup S) ≤ Subgroup.centralizer ((P7 : Subgroup S) : Set S) := by
      have : IsCyclic P7 := isCyclic_of_prime_card (h7card P7)
      have hc : IsMulCommutative P7 := inferInstance
      intro a ha; rw [Subgroup.mem_centralizer_iff]; intro b hb
      exact congrArg Subtype.val (hc.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
    have h7dvdC : 7 ∣ Nat.card (N7 ⊓ Subgroup.centralizer ((P7 : Subgroup S) : Set S) : Subgroup S) := by
      have h := Subgroup.card_dvd_of_le (le_inf (Subgroup.le_normalizer : (P7 : Subgroup S) ≤ N7) hP_cent)
      rwa [h7card P7] at h
    have h3dvdC : 3 ∣ Nat.card (N7 ⊓ Subgroup.centralizer ((P7 : Subgroup S) : Set S) : Subgroup S) := by
      let J : Subgroup S := N7 ⊓ Subgroup.centralizer ((P7 : Subgroup S) : Set S)
      have h := orderOf_dvd_natCard (⟨y0, ⟨hy0N, hy_cent⟩⟩ : J)
      have ho : orderOf (⟨y0, ⟨hy0N, hy_cent⟩⟩ : J) = orderOf y0 := Subgroup.orderOf_mk (H := J) y0 _
      rw [ho, hy0ordS] at h; exact h
    have h21dvdC : 21 ∣ Nat.card (N7 ⊓ Subgroup.centralizer ((P7 : Subgroup S) : Set S) : Subgroup S) :=
      (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3dvdC h7dvdC
    have hCeq := Subgroup.eq_of_le_of_card_ge (H := N7 ⊓ Subgroup.centralizer ((P7 : Subgroup S) : Set S))
      inf_le_left (by rw [hN7card]; exact Nat.le_of_dvd Nat.card_pos h21dvdC)
    intro g hg
    have hg' : g ∈ (N7 ⊓ Subgroup.centralizer ((P7 : Subgroup S) : Set S) : Subgroup S) := hCeq.symm ▸ hg
    exact hg'.2
  have hex_y : ∃ y : S, orderOf y = 3 ∧ y * x * y⁻¹ = x ^ 2 := by
    have hmem : y0 * x * y0⁻¹ ∈ (P7 : Subgroup S) := (Subgroup.mem_normalizer_iff.mp hy0N x).mp hxP
    rw [← hP7eq, Subgroup.mem_closure_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hy0_3 : y0 ^ 3 = 1 := by have h := pow_orderOf_eq_one y0; rwa [hy0ordS] at h
    have hcube : x ^ (k * k * k) = x := by
      have h1 : y0 ^ 3 * x * (y0 ^ 3)⁻¹ = x ^ (k * k * k) := by
        have hstep1 : y0 * x * y0⁻¹ = x ^ k := hk.symm
        have hstep2 : y0 ^ 2 * x * (y0 ^ 2)⁻¹ = x ^ (k * k) := by
          have hcz : y0 * x ^ k * y0⁻¹ = (y0 * x * y0⁻¹) ^ k := by
            simp
          calc y0 ^ 2 * x * (y0 ^ 2)⁻¹ = y0 * (y0 * x * y0⁻¹) * y0⁻¹ := by
                rw [sq, mul_inv_rev]; group
            _ = y0 * x ^ k * y0⁻¹ := by rw [hstep1]
            _ = (y0 * x * y0⁻¹) ^ k := hcz
            _ = (x ^ k) ^ k := by rw [hstep1]
            _ = x ^ (k * k) := (zpow_mul x k k).symm
        have hcz2 : y0 * x ^ (k * k) * y0⁻¹ = (y0 * x * y0⁻¹) ^ (k * k) := by
          simp
        calc y0 ^ 3 * x * (y0 ^ 3)⁻¹ = y0 * (y0 ^ 2 * x * (y0 ^ 2)⁻¹) * y0⁻¹ := by group
          _ = y0 * x ^ (k * k) * y0⁻¹ := by rw [hstep2]
          _ = (y0 * x * y0⁻¹) ^ (k * k) := hcz2
          _ = (x ^ k) ^ (k * k) := by rw [hstep1]
          _ = x ^ (k * k * k) := by rw [← zpow_mul]; ring_nf
      rw [hy0_3] at h1; simpa using h1.symm
    have hmod : (k * k * k) % 7 = 1 := by
      have h1 : x ^ (k * k * k - 1) = 1 := by rw [zpow_sub, zpow_one, hcube, mul_inv_cancel]
      have hd : (7 : ℤ) ∣ k * k * k - 1 := by
        have := orderOf_dvd_iff_zpow_eq_one.mpr h1; rwa [hxord] at this
      omega
    have hkmod : k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 4 := by
      have h0 : 0 ≤ k % 7 := Int.emod_nonneg k (by decide)
      have h7 : k % 7 < 7 := Int.emod_lt_of_pos k (by decide)
      have h3 : ((k % 7) * (k % 7) * (k % 7)) % 7 = 1 := by
        have ha : (k * k * k) % 7 = ((k % 7) * (k % 7) * (k % 7)) % 7 := by
          calc (k * k * k) % 7 = ((k * k) % 7 * (k % 7)) % 7 := Int.mul_emod (k * k) k 7
            _ = (((k % 7) * (k % 7)) % 7 * (k % 7)) % 7 := by rw [Int.mul_emod k k 7]
            _ = (((k % 7) * (k % 7)) % 7 * ((k % 7) % 7)) % 7 := by rw [Int.emod_emod]
            _ = ((k % 7) * (k % 7) * (k % 7)) % 7 := (Int.mul_emod ((k % 7) * (k % 7)) (k % 7) 7).symm
        omega
      interval_cases hm : k % 7 <;> omega
    have hx7 : x ^ (7 : ℤ) = 1 := by
      rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl, zpow_natCast]
      have h := pow_orderOf_eq_one x; rwa [hxord] at h
    have hx_pow : ∀ r : ℤ, k % 7 = r → x ^ k = x ^ r := by
      intro r hr
      have hdiv : k = 7 * (k / 7) + r := by linarith [Int.mul_ediv_add_emod k 7]
      rw [hdiv, zpow_add, zpow_mul, hx7, one_zpow, one_mul]
    rcases hkmod with h1 | h2 | h4
    · exfalso; apply hy0_not_comm
      rw [← hk, hx_pow 1 h1, zpow_one]
    · refine ⟨y0, hy0ordS, ?_⟩
      rw [← hk, hx_pow 2 h2]
      exact zpow_natCast x 2
    · refine ⟨y0⁻¹, by rwa [orderOf_inv], ?_⟩
      have h4' : y0 * x * y0⁻¹ = x ^ (4 : ℕ) := by
        rw [← hk, hx_pow 4 h4]; exact zpow_natCast x 4
      have hsq : y0 * (y0 * x * y0⁻¹) * y0⁻¹ = x ^ (16 : ℕ) := by
        rw [h4', ← conj_pow, h4', ← pow_mul]
      have h16 : x ^ (16 : ℕ) = x ^ 2 := by
        have : (16 : ℕ) = 7 * 2 + 2 := rfl
        have hx7n : x ^ (7 : ℕ) = 1 := by have h := pow_orderOf_eq_one x; rwa [hxord] at h
        rw [this, pow_add, pow_mul, hx7n, one_pow, one_mul]
      have hy0inv : y0⁻¹ = y0 * y0 := by
        have : y0 * (y0 * y0) = 1 := by simpa [pow_succ, mul_assoc] using hy0_3
        exact (eq_inv_of_mul_eq_one_right this).symm
      rw [← h16, ← hsq]
      have hy2 : y0 = y0⁻¹ * y0⁻¹ := by
        have : y0 * y0 * y0 = 1 := by simpa [pow_succ, mul_assoc] using hy0_3
        calc y0 = y0 * (y0 * y0 * y0)⁻¹ := by rw [this, inv_one, mul_one]
          _ = y0⁻¹ * y0⁻¹ := by group
      calc y0⁻¹ * x * (y0⁻¹)⁻¹ = y0 * y0 * x * y0 := by rw [inv_inv, hy0inv]
        _ = y0 * y0 * x * (y0⁻¹ * y0⁻¹) := by rw [← hy2]
        _ = y0 * (y0 * x * y0⁻¹) * y0⁻¹ := by group
  obtain ⟨y, hyord, hyx⟩ := hex_y
  -- Map x, y into Perm (Fin 7) via ψ: ψ x is a 7-cycle, ψ y fixes a unique point p0 ∈ Fin 7!
  let px : Perm (Fin 7) := (ψ x).val
  let py : Perm (Fin 7) := (ψ y).val
  have hpx_ord : orderOf px = 7 := by
    have h1 := orderOf_injective (alternatingGroup (Fin 7)).subtype Subtype.val_injective (ψ x)
    change orderOf px = orderOf (ψ x) at h1
    rw [h1, orderOf_injective ψ hψinj x, hxord]
  have hpy_ord : orderOf py = 3 := by
    have h1 := orderOf_injective (alternatingGroup (Fin 7)).subtype Subtype.val_injective (ψ y)
    change orderOf py = orderOf (ψ y) at h1
    rw [h1, orderOf_injective ψ hψinj y, hyord]
  have hpy_px : py * px * py⁻¹ = px ^ 2 := by
    have := congrArg (fun g => (ψ g).val) hyx
    simpa [px, py, map_mul, map_inv, map_pow] using this
  -- Since py^3 = 1 on Fin 7 (7 ≡ 1 mod 3), py has a fixed point p0!
  have hex_p0 : ∃ p0 : Fin 7, py p0 = p0 := by
    by_contra hnofix; push Not at hnofix
    let H : Subgroup (Perm (Fin 7)) := Subgroup.zpowers py
    have hHcard : Nat.card H = 3 := by rw [Nat.card_zpowers, hpy_ord]
    have hHpg : IsPGroup 3 H := IsPGroup.of_card (p := 3) (n := 1) (by rw [hHcard]; rfl)
    have hcong := hHpg.card_modEq_card_fixedPoints (Fin 7)
    have hfix0 : Nat.card (MulAction.fixedPoints H (Fin 7)) = 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨p, hp⟩ => hnofix p ?_⟩
      exact hp ⟨py, Subgroup.mem_zpowers py⟩
    have hfin7 : Nat.card (Fin 7) = 7 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hfin7, hfix0] at hcong
    exact absurd hcong (by decide)
  obtain ⟨p0, hp0⟩ := hex_p0
  -- Show k ↦ (px^k) p0 is a bijection Fin 7 ≃ Fin 7 (since orderOf px = 7)!
  have horb_inj : Function.Injective (fun k : Fin 7 => (px ^ k.val) p0) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hdiff : ∃ d : ℕ, 0 < d ∧ d < 7 ∧ (px ^ d) p0 = p0 := by
      by_cases hlt : a.val < b.val
      · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
        have h1 : (px ^ a.val) ((px ^ (b.val - a.val)) p0) = (px ^ b.val) p0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [← hab] at h1; exact (px ^ a.val).injective h1
      · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
        have h1 : (px ^ b.val) ((px ^ (a.val - b.val)) p0) = (px ^ a.val) p0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hab] at h1; exact (px ^ b.val).injective h1
    obtain ⟨d, hd0, hd7, hfix⟩ := hdiff
    have hpx7 : px ^ 7 = 1 := by have h := pow_orderOf_eq_one px; rwa [hpx_ord] at h
    have hex_u : ∃ u : ℕ, (d * u) % 7 = 1 := by
      interval_cases d
      · exact ⟨1, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨6, by decide⟩
    obtain ⟨u, huv⟩ := hex_u
    have hpx_fix : px p0 = p0 := by
      have hpow_fix : ∀ m : ℕ, (px ^ (d * m)) p0 = p0 := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
      have h1 := hpow_fix u
      have hmod : d * u = 7 * (d * u / 7) + 1 := by have := Nat.div_add_mod (d * u) 7; omega
      rw [hmod, pow_add, pow_mul, hpx7, one_pow, one_mul, pow_one] at h1; exact h1
    let px' : Perm {i : Fin 7 // i ≠ p0} :=
      { toFun := fun i => ⟨px i.1, fun h => i.2 (px.injective (h.trans hpx_fix.symm))⟩
        invFun := fun i => ⟨px⁻¹ i.1, fun h => i.2 (by have := congrArg px h; simpa [hpx_fix] using this)⟩
        left_inv := fun i => Subtype.ext (px.symm_apply_apply i.1)
        right_inv := fun i => Subtype.ext (px.apply_symm_apply i.1) }
    have hpx'7 : px' ^ 7 = 1 := by
      have hpow : ∀ k : ℕ, ∀ i : {j : Fin 7 // j ≠ p0}, ((px' ^ k) i).1 = (px ^ k) i.1 := fun k => by
        induction k with
        | zero => intro i; rfl
        | succ k ih =>
          intro i
          change ((px' ^ k * px') i).1 = (px ^ k * px) i.1
          simp only [Equiv.Perm.mul_apply]
          exact ih (px' i)
      refine Equiv.ext fun i => Subtype.ext ?_
      rw [hpow 7 i, hpx7]; rfl
    have hpx'ne1 : px' ≠ 1 := by
      intro h1
      have : px = 1 := by
        refine Equiv.ext fun i => ?_
        by_cases hi : i = p0
        · simp [hi, hpx_fix]
        · exact congrArg (fun f : Perm {j : Fin 7 // j ≠ p0} => (f ⟨i, hi⟩).1) h1
      rw [this, orderOf_one] at hpx_ord; omega
    have hord' : orderOf px' = 7 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one hpx'7) with h1 | h7
      · exact absurd (orderOf_eq_one_iff.mp h1) hpx'ne1
      · exact h7
    have hdvd : 7 ∣ Nat.card (Perm {i : Fin 7 // i ≠ p0}) := by
      have h := orderOf_dvd_natCard px'; rwa [hord'] at h
    have hc6 : Nat.card (Perm {i : Fin 7 // i ≠ p0}) = Nat.factorial 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      have : Fintype.card {i : Fin 7 // i ≠ p0} = 6 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [this]
    rw [hc6] at hdvd; exact absurd hdvd (by decide)
  let e : Fin 7 ≃ Fin 7 := Equiv.ofBijective (fun k : Fin 7 => (px ^ k.val) p0)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨horb_inj, rfl⟩)
  let φ : S →* Perm (Fin 7) :=
    { toFun := fun g => e.symm.permCongr (ψ g).val
      map_one' := by ext k; simp
      map_mul' := fun a b => by ext k; simp }
  have hφ_inj : Function.Injective φ := fun a b hab =>
    hψinj (Subtype.ext (e.symm.permCongr.injective hab))
  have hφ_even : ∀ g : S, Equiv.Perm.sign (φ g) = 1 := fun g => by
    change Equiv.Perm.sign (e.symm.permCongr (ψ g).val) = 1
    rw [Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.mem_alternatingGroup.mp (ψ g).prop
  have hφx : φ x = s7 := by
    refine Equiv.ext fun k => ?_
    apply e.injective
    have he : ∀ j : Fin 7, e j = (px ^ j.val) p0 := fun _ => rfl
    change e (e.symm (px (e k))) = e (k + 1)
    rw [e.apply_symm_apply, he, he, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hpx7 : px ^ 7 = 1 := by have h := pow_orderOf_eq_one px; rwa [hpx_ord] at h
    have hmod : k.val + 1 = 7 * ((k.val + 1) / 7) + (k + 1).val := by
      have h1 : (k + 1).val = (k.val + 1) % 7 := by
        change (k.val + (1 : Fin 7).val) % 7 = _; rfl
      rw [h1]; exact (Nat.div_add_mod (k.val + 1) 7).symm
    rw [hmod, pow_add, pow_mul, hpx7, one_pow, one_mul]
  have hφy : φ y = s3 := by
    refine Equiv.ext fun k => ?_
    apply e.injective
    have he : ∀ j : Fin 7, e j = (px ^ j.val) p0 := fun _ => rfl
    change e (e.symm (py (e k))) = e (2 * k)
    rw [e.apply_symm_apply, he, he]
    have hconj_pow : py * px ^ k.val * py⁻¹ = (px ^ 2) ^ k.val := by
      rw [← hpy_px, conj_pow]
    have h1 : py ((px ^ k.val) p0) = ((px ^ 2) ^ k.val) (py p0) := by
      have := congrArg (fun f : Perm (Fin 7) => f (py p0)) hconj_pow
      simpa [Equiv.Perm.mul_apply] using this
    rw [h1, hp0, ← pow_mul]
    have hpx7 : px ^ 7 = 1 := by have h := pow_orderOf_eq_one px; rwa [hpx_ord] at h
    have hmod : 2 * k.val = 7 * ((2 * k.val) / 7) + (2 * k).val := by
      have h2 : (2 * k).val = (2 * k.val) % 7 := by
        change ((2 : Fin 7).val * k.val) % 7 = _; rfl
      rw [h2]; exact (Nat.div_add_mod (2 * k.val) 7).symm
    rw [hmod, pow_add, pow_mul, hpx7, one_pow, one_mul]
  have h2dvdS : 2 ∣ Fintype.card S := by rw [← Nat.card_eq_fintype_card, hcard]; decide
  obtain ⟨t0, ht0ord⟩ := exists_prime_orderOf_dvd_card 2 h2dvdS
  let t : Perm (Fin 7) := φ t0
  have ht_ord : orderOf t = 2 := by rw [orderOf_injective φ hφ_inj t0, ht0ord]
  have ht2 : t ^ 2 = 1 := by have h := pow_orderOf_eq_one t; rwa [ht_ord] at h
  have ht1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ht_ord; omega
  obtain ⟨a, b, c, d, hab, hac, hcd, hbc, hbd, ht_eq⟩ := even_invol_fin7_decomp t ht2 ht1 (hφ_even t0)
  have hgen : Subgroup.closure ({s7, s3, t} : Set (Perm (Fin 7))) = φ.range := by
    let H := Subgroup.closure ({s7, s3, t} : Set (Perm (Fin 7)))
    have hHle : H ≤ φ.range := (Subgroup.closure_le φ.range).mpr (by
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨x, hφx⟩
      · exact ⟨y, hφy⟩
      · exact ⟨t0, rfl⟩)
    have hrcard : Nat.card φ.range = 168 := by
      rw [card_range_of_injective φ hφ_inj, hcard]
    have h7dvdH : 7 ∣ Nat.card H := by
      have hs7H : s7 ∈ H := Subgroup.subset_closure (by simp)
      have := orderOf_dvd_natCard (⟨s7, hs7H⟩ : H)
      rw [Subgroup.orderOf_mk, ← hφx, orderOf_injective φ hφ_inj x, hxord] at this
      exact this
    have h3dvdH : 3 ∣ Nat.card H := by
      have hs3H : s3 ∈ H := Subgroup.subset_closure (by simp)
      have := orderOf_dvd_natCard (⟨s3, hs3H⟩ : H)
      rw [Subgroup.orderOf_mk, ← hφy, orderOf_injective φ hφ_inj y, hyord] at this
      exact this
    have h2dvdH : 2 ∣ Nat.card H := by
      have htH : t ∈ H := Subgroup.subset_closure (by simp)
      have := orderOf_dvd_natCard (⟨t, htH⟩ : H)
      rwa [Subgroup.orderOf_mk, ht_ord] at this
    have h42dvdH : 42 ∣ Nat.card H := by
      have h21 : 21 ∣ Nat.card H := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3dvdH h7dvdH
      exact (by decide : Nat.Coprime 2 21).mul_dvd_of_dvd_of_dvd h2dvdH h21
    have hHdvd168 : Nat.card H ∣ 168 := by rw [← hrcard]; exact Subgroup.card_dvd_of_le hHle
    let HS : Subgroup S := Subgroup.comap φ H
    have hHS_card : Nat.card HS = Nat.card H := by
      have eHS : HS ≃ H :=
        { toFun := fun g => ⟨φ g.1, g.2⟩
          invFun := fun g =>
            let hmem := hHle g.2
            ⟨hmem.choose, by simp [HS, hmem.choose_spec, g.2]⟩
          left_inv := fun g => Subtype.ext (hφ_inj (hHle g.2).choose_spec)
          right_inv := fun g => Subtype.ext (hHle g.2).choose_spec }
      exact Nat.card_congr eHS
    have hHS_top : HS = ⊤ := by
      by_contra hne
      have hfac := two_mul_card_dvd_index_factorial hnc hne
      have hm := HS.card_mul_index
      rw [hcard] at hm hfac
      rw [hHS_card] at hm
      have hHle168 := Nat.le_of_dvd (by decide) hHdvd168
      have hidx_le4 : HS.index ≤ 4 := by
        have : 42 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos h42dvdH
        nlinarith
      interval_cases hi : HS.index <;> exact absurd hfac (by decide)
    have hH168 : Nat.card H = 168 := by rw [← hHS_card, hHS_top, Subgroup.card_top, hcard]
    exact Subgroup.eq_of_le_of_card_ge hHle (by rw [hH168, hrcard])
  -- Now apply even_invol_fin7_fano_or_ord5!
  rcases even_invol_fin7_fano_or_ord5 a b c d hab hac hcd hbc hbd with hF0 | hF1 | ⟨k, hk5, hkne1⟩
  · -- t ∈ FanoG0 → φ.range ≤ FanoG0 → φ.range = FanoG0 → S ≃* FanoG0!
    have hle : φ.range ≤ FanoG0 := by
      rw [← hgen]
      refine (Subgroup.closure_le FanoG0).mpr ?_
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact s7_mem_FanoG0
      · exact s3_mem_FanoG0
      · rw [ht_eq]; exact hF0
    have hrcard : Nat.card φ.range = 168 := by
      rw [card_range_of_injective φ hφ_inj, hcard]
    have heq : φ.range = FanoG0 :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hrcard]; exact card_FanoG0_le)
    left
    let ψ0 : S →* FanoG0 := φ.codRestrict FanoG0 (fun s => hle ⟨s, rfl⟩)
    have hψ0_inj : Function.Injective ψ0 := fun a b hab => hφ_inj (congrArg Subtype.val hab)
    have hψ0_surj : Function.Surjective ψ0 := by
      intro ⟨g, hg⟩
      rw [← heq] at hg
      obtain ⟨s, hs⟩ := hg
      exact ⟨s, Subtype.ext hs⟩
    exact ⟨MulEquiv.ofBijective ψ0 ⟨hψ0_inj, hψ0_surj⟩⟩
  · have hle : φ.range ≤ FanoG1 := by
      rw [← hgen]
      refine (Subgroup.closure_le FanoG1).mpr ?_
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact s7_mem_FanoG1
      · exact s3_mem_FanoG1
      · rw [ht_eq]; exact hF1
    have hrcard : Nat.card φ.range = 168 := by
      rw [card_range_of_injective φ hφ_inj, hcard]
    have heq : φ.range = FanoG1 :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hrcard]; exact card_FanoG1_le)
    right
    let ψ1 : S →* FanoG1 := φ.codRestrict FanoG1 (fun s => hle ⟨s, rfl⟩)
    have hψ1_inj : Function.Injective ψ1 := fun a b hab => hφ_inj (congrArg Subtype.val hab)
    have hψ1_surj : Function.Surjective ψ1 := by
      intro ⟨g, hg⟩
      rw [← heq] at hg
      obtain ⟨s, hs⟩ := hg
      exact ⟨s, Subtype.ext hs⟩
    exact ⟨MulEquiv.ofBijective ψ1 ⟨hψ1_inj, hψ1_surj⟩⟩
  · -- Order-5 element w = t * s7^k * s3 ∈ φ.range contradicts 5 ∤ 168!
    exfalso
    rw [← ht_eq] at hk5 hkne1
    let w : Perm (Fin 7) := t * s7 ^ k.val * s3
    have hw_mem : w ∈ φ.range := by
      rw [← hgen]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.subset_closure (by simp))
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) k.val))
        (Subgroup.subset_closure (by simp))
    have hword : orderOf w = 5 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one hk5) with h1 | h5
      · exact absurd (orderOf_eq_one_iff.mp h1) hkne1
      · exact h5
    have h5dvd : 5 ∣ Nat.card φ.range := by
      have := orderOf_dvd_natCard (⟨w, hw_mem⟩ : φ.range)
      rwa [Subgroup.orderOf_mk, hword] at this
    have hrcard : Nat.card φ.range = 168 := by
      rw [card_range_of_injective φ hφ_inj, hcard]
    rw [hrcard] at h5dvd
    exact absurd h5dvd (by decide)

-- ============================================================================
-- Section 7: Combining all orders ≤ 300 and bridging to FiniteGrp.{0} quotient
-- ============================================================================

private lemma simple_card_60_or_168 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hle : Nat.card S ≤ 300) :
    Nat.card S = 60 ∨ Nat.card S = 168 := by
  have hmem := simple_card_mem_allowed hnc hle
  simp only [allowedOrders, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd h (no_simple_56 hnc)
  · exact Or.inl h
  · exact absurd h (no_simple_120 hnc)
  · exact absurd h (no_simple_132 hnc)
  · exact absurd h (no_simple_144 hnc)
  · exact Or.inr h
  · exact absurd h (no_simple_180 hnc)
  · exact absurd h (no_simple_240 hnc)
  · exact absurd h (no_simple_252 hnc)
  · exact absurd h (no_simple_264 hnc)
  · exact absurd h (no_simple_280 hnc)
  · exact absurd h (no_simple_288 hnc)

private lemma finiteGrp_quot_eq_of_mulEquiv {A B : FiniteGrp.{0}} (e : A ≃* B) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) A =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) B := by
  apply Quotient.sound
  refine ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
            inv := FiniteGrp.ofHom e.symm.toMonoidHom
            hom_inv_id := by ext x; exact e.symm_apply_apply x
            inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

theorem solution_impl :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1.H1 := by
  intro s hs
  let T := {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  change Nat.card T ≤ 2
  by_cases hs60 : s = 60
  · subst hs60
    have hsub : Subsingleton T := by
      refine ⟨fun z1 z2 => ?_⟩
      have h1_spec := z1.val.property.choose_spec
      have h2_spec := z2.val.property.choose_spec
      have : IsSimpleGroup z1.val.property.choose := z1.property.1
      have : IsSimpleGroup z2.val.property.choose := z2.property.1
      obtain ⟨e1⟩ := iso_A5_of_card_60 z1.property.2 h1_spec.1
      obtain ⟨e2⟩ := iso_A5_of_card_60 z2.property.2 h2_spec.1
      have hq : z1.val.val = z2.val.val := by
        rw [← h1_spec.2, ← h2_spec.2]
        exact finiteGrp_quot_eq_of_mulEquiv (e1.trans e2.symm)
      exact Subtype.ext (Subtype.ext hq)
    have hle1 : Nat.card T ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  · by_cases hs168 : s = 168
    · subst hs168
      classical
      let f : T → Bool := fun z =>
        if Nonempty (z.val.property.choose ≃* FanoG0) then true else false
      have hfinj : Function.Injective f := by
        intro z1 z2 hfeq
        have h1_spec := z1.val.property.choose_spec
        have h2_spec := z2.val.property.choose_spec
        have : IsSimpleGroup z1.val.property.choose := z1.property.1
        have : IsSimpleGroup z2.val.property.choose := z2.property.1
        have h1_or := iso_Fano_of_card_168 z1.property.2 h1_spec.1
        have h2_or := iso_Fano_of_card_168 z2.property.2 h2_spec.1
        by_cases h10 : Nonempty (z1.val.property.choose ≃* FanoG0)
        · have h20 : Nonempty (z2.val.property.choose ≃* FanoG0) := by
            by_contra hnot
            simp [f, h10, hnot] at hfeq
          obtain ⟨e1⟩ := h10
          obtain ⟨e2⟩ := h20
          have hq : z1.val.val = z2.val.val := by
            rw [← h1_spec.2, ← h2_spec.2]
            exact finiteGrp_quot_eq_of_mulEquiv (e1.trans e2.symm)
          exact Subtype.ext (Subtype.ext hq)
        · have h20 : ¬ Nonempty (z2.val.property.choose ≃* FanoG0) := by
            intro h20'
            simp [f, h10, h20'] at hfeq
          obtain ⟨e1⟩ := h1_or.resolve_left h10
          obtain ⟨e2⟩ := h2_or.resolve_left h20
          have hq : z1.val.val = z2.val.val := by
            rw [← h1_spec.2, ← h2_spec.2]
            exact finiteGrp_quot_eq_of_mulEquiv (e1.trans e2.symm)
          exact Subtype.ext (Subtype.ext hq)
      have hle := Nat.card_le_card_of_injective f hfinj
      have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
      omega
    · have hempty : IsEmpty T := by
        refine ⟨fun z => ?_⟩
        have hspec := z.val.property.choose_spec
        have : IsSimpleGroup z.val.property.choose := z.property.1
        rcases simple_card_60_or_168 z.property.2 (by rw [hspec.1]; exact hs) with h60 | h168
        · exact hs60 (hspec.1.symm.trans h60)
        · exact hs168 (hspec.1.symm.trans h168)
      have h0 : Nat.card T = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
      omega

end Erdos1160SimpleGroupsLe300

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1.H1 :=
  Erdos1160SimpleGroupsLe300.solution_impl
