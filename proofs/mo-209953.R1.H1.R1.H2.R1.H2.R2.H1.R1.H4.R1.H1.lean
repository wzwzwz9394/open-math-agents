import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1
import Mathlib
open Subgroup MulAction
namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1
open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1 (perm_injective not_comm index_ge sylow_data)
abbrev A5 := alternatingGroup (Fin 5)
abbrev A6 := alternatingGroup (Fin 6)
open Finset (univ mem_compl)
open Function (Injective Surjective Bijective)
open Nat (factorization_eq_zero_of_not_dvd card_eq_one_iff_unique mul_le_mul_right strong_induction_on)
open QuotientGroup (mk' ker_mk' mk'_surjective)
open MulAut (conj conj_apply)
open Finset (mem_filter mem_univ mem_erase mem_insert mem_singleton mem_image mem_sdiff mem_inter mem_union mem_biUnion mem_product mem_insert_self mem_insert_of_mem mem_singleton_self card_erase_of_mem card_insert_of_notMem card_sdiff card_biUnion card_image_of_injective card_le_card card_bij card_pair card_singleton card_univ card_union_of_disjoint card_le_univ card_eq_one card_eq_two card_product card_filter_add_card_filter_not card_sdiff_add_card_eq_card eq_of_subset_of_card_le eq_univ_of_card disjoint_left subset_univ union_subset union_comm pair_comm inter_univ inter_eq_left erase_subset insert_erase sum_congr sum_const sum_comm sum_boole not_subset nonempty_iff_ne_empty)
open Equiv.Perm (mem_alternatingGroup sign_swap sign_permCongr)
open Equiv (Perm swap swap_apply_left swap_apply_right swap_apply_of_ne_of_ne swap_inv permCongr_apply)
open Nat (card_eq_fintype_card card_congr card_le_card_of_injective card_perm dvd_prime le_of_dvd eq_one_of_dvd_coprimes card_zpowers)
open Fintype (card_coe equivFinOfCardEq)
open MonoidHom (mem_ker ker_eq_bot_iff range_eq_map)
open MulEquiv (coe_toMonoidHom subgroupCongr)
section Stage1
variable {G : Type*} [Group G] [Finite G]
theorem unique_sylow3_of_card_15 {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 15) :
   Nat.card (Sylow 3 A) = 1 := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have h1 := card_sylow_modEq_one 3 A; let P : Sylow 3 A := default
 have hP : Nat.card (P : Subgroup A) = 3 := by
   rw [P.card_eq_multiplicity, hA]
   have : (15 : ℕ).factorization 3 = 1 := by
     rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp
   rw [this, pow_one]
 have hm := (normalizer (P : Set A)).card_mul_index
 have h3d : 3 ∣ Nat.card (normalizer (P : Set A)) := by
   have := card_dvd_of_le (show (P : Subgroup A) ≤ normalizer (P : Set A) from le_normalizer); rwa [hP] at this
 rw [hA] at hm
 have h5 : Nat.card (Sylow 3 A) ∣ 5 := by
   rw [P.card_eq_index_normalizer]; obtain ⟨k, hk⟩ := h3d; rw [hk] at hm
   exact ⟨k, by linarith⟩
 have hle : Nat.card (Sylow 3 A) ≤ 5 := le_of_dvd (by norm_num) h5; have hpos : 0 < Nat.card (Sylow 3 A) := Nat.card_pos; have hmod : Nat.card (Sylow 3 A) % 3 = 1 := h1; interval_cases n : Nat.card (Sylow 3 A) <;> simp_all
theorem unique_sylow5_of_card_15 {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 15) :
   Nat.card (Sylow 5 A) = 1 := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have h1 := card_sylow_modEq_one 5 A; let P : Sylow 5 A := default
 have hP : Nat.card (P : Subgroup A) = 5 := by
   rw [P.card_eq_multiplicity, hA]
   have : (15 : ℕ).factorization 5 = 1 := by
     rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp
   rw [this, pow_one]
 have hm := (normalizer (P : Set A)).card_mul_index
 have h5d : 5 ∣ Nat.card (normalizer (P : Set A)) := by
   have := card_dvd_of_le (show (P : Subgroup A) ≤ normalizer (P : Set A) from le_normalizer); rwa [hP] at this
 rw [hA] at hm
 have h3 : Nat.card (Sylow 5 A) ∣ 3 := by
   rw [P.card_eq_index_normalizer]; obtain ⟨k, hk⟩ := h5d; rw [hk] at hm
   exact ⟨k, by linarith⟩
 have hle : Nat.card (Sylow 5 A) ≤ 3 := le_of_dvd (by norm_num) h3; have hpos : 0 < Nat.card (Sylow 5 A) := Nat.card_pos; have hmod : Nat.card (Sylow 5 A) % 5 = 1 := h1; interval_cases n : Nat.card (Sylow 5 A) <;> simp_all
theorem unique_sylow7_of_card_21 {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 21) :
   Nat.card (Sylow 7 A) = 1 := by
 have : Fact (Nat.Prime 7) := ⟨by norm_num⟩; have h1 := card_sylow_modEq_one 7 A; let P : Sylow 7 A := default
 have hP : Nat.card (P : Subgroup A) = 7 := by
   rw [P.card_eq_multiplicity, hA]
   have : (21 : ℕ).factorization 7 = 1 := by
     rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp
   rw [this, pow_one]
 have hm := (normalizer (P : Set A)).card_mul_index
 have h7d : 7 ∣ Nat.card (normalizer (P : Set A)) := by
   have := card_dvd_of_le (show (P : Subgroup A) ≤ normalizer (P : Set A) from le_normalizer); rwa [hP] at this
 rw [hA] at hm
 have h3 : Nat.card (Sylow 7 A) ∣ 3 := by
   rw [P.card_eq_index_normalizer]; obtain ⟨k, hk⟩ := h7d; rw [hk] at hm
   exact ⟨k, by linarith⟩
 have hle : Nat.card (Sylow 7 A) ≤ 3 := le_of_dvd (by norm_num) h3; have hpos : 0 < Nat.card (Sylow 7 A) := Nat.card_pos; have hmod : Nat.card (Sylow 7 A) % 7 = 1 := h1; interval_cases n : Nat.card (Sylow 7 A) <;> simp_all
omit [Finite G] in
theorem centralizer_zpowers_eq (x : G) :
   centralizer ((zpowers x : Subgroup G) : Set G) = centralizer {x} := by
 ext g
 rw [Subgroup.mem_centralizer_singleton_iff, mem_centralizer_iff]; constructor
 · intro h; exact (h x (mem_zpowers x)).symm
 · rintro h y ⟨k, rfl⟩
   exact ((show Commute g x from h).zpow_right k).symm
theorem norm_s_card [IsSimpleGroup G] (hG : Nat.card G = 20160) (s : G)
   (hs : orderOf s = 5) (hcs : Nat.card (centralizer {s}) = 15) :
   Nat.card (normalizer (zpowers s : Set G)) = 60 ∧ (normalizer (zpowers s : Set G)).index = 336 := by
 have hnc := not_comm hG; obtain ⟨e, he, he1, hn, hce, -⟩ := sylow_data hnc (by norm_num) s hs (by rw [hG]; norm_num); rw [hcs] at hce; have hmul := (normalizer (zpowers s : Set G)).card_mul_index; rw [← hce, hG] at hmul; have he4 : e ≤ 4 := le_of_dvd (by norm_num) he; interval_cases e
 · norm_num at he
 · exact absurd rfl he1
 · have hidx : (normalizer (zpowers s : Set G)).index = 672 := by omega
   rw [hidx] at hn; norm_num at hn
 · norm_num at he
 · exact ⟨by linarith, by omega⟩
theorem exists_elem_order4 (s : G) (hs : orderOf s = 5)
   (hcs : Nat.card (centralizer {s}) = 15)
   (hns : Nat.card (normalizer (zpowers s : Set G)) = 60) :
   ∃ a ∈ normalizer (zpowers s : Set G), orderOf a = 4 := by
 let N := normalizer (zpowers s : Set G); let f : N →* MulAut (zpowers s) := (zpowers s).normalizerMonoidHom
 have hker : Nat.card f.ker = 15 := by
   have h1 : f.ker = (centralizer {s}).subgroupOf N := by
     rw [normalizerMonoidHom_ker, centralizer_zpowers_eq]
   have hle : centralizer {s} ≤ N := by
     rw [← centralizer_zpowers_eq]; exact centralizer_le_normalizer _
   rw [h1]; exact (card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hcs
 have hrange : Nat.card f.range = 4 := by
   have hq := card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv; have hm := f.ker.card_mul_index; rw [hker, hns] at hm; change f.ker.index = Nat.card f.range at hq; omega
 have haut : Nat.card (MulAut (zpowers s)) = 4 := by
   have hcyc : IsCyclic (zpowers s) := inferInstance; rw [IsCyclic.card_mulAut, card_zpowers, hs, Nat.totient_prime (by norm_num)]
 have htop : f.range = ⊤ := eq_top_of_card_eq _ (by rw [hrange, haut])
 have hpow5 : ∀ x : zpowers s, x ^ 5 = 1 := fun x => by
   have hd : orderOf x ∣ 5 := by
     have := orderOf_dvd_natCard x; rwa [card_zpowers, hs] at this
   exact orderOf_dvd_iff_pow_eq_one.mp hd
 have hcomm : ∀ x y : zpowers s, x * y = y * x := fun x y => by
   apply Subtype.ext
   obtain ⟨i, hi⟩ := x.property; obtain ⟨j, hj⟩ := y.property; change (x : G) * (y : G) = (y : G) * (x : G); rw [← hi, ← hj]; exact (Commute.refl s).zpow_zpow i j
 let ψ : MulAut (zpowers s) :=
   { toFun := fun x => x ^ 2
     invFun := fun x => x ^ 3
     left_inv := fun x => by
       dsimp only
       rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, hpow5 x, one_mul, pow_one]
     right_inv := fun x => by
       dsimp only
       rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_add, hpow5 x, one_mul, pow_one]
     map_mul' := fun x y => by
       calc (x * y) ^ 2 = x * y * (x * y) := sq _
         _ = x * (y * x) * y := by group
         _ = x * (x * y) * y := by rw [hcomm y x]
         _ = x ^ 2 * y ^ 2 := by rw [sq, sq]; group }
 have hψ4 : orderOf ψ = 4 := by
   have h1 : ψ ^ 4 = 1 := by
     apply MulEquiv.ext; intro x
     change ψ (ψ (ψ (ψ x))) = x; change (((x ^ 2) ^ 2) ^ 2) ^ 2 = x
     rw [← pow_mul, ← pow_mul, ← pow_mul, show 2 * 2 * 2 * 2 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, hpow5 x, one_pow, one_mul, pow_one]
   have h2 : ψ ^ 2 ≠ 1 := by
     intro h; let sx : zpowers s := ⟨s, mem_zpowers s⟩; have hx := congrArg (fun u : zpowers s => (u : G)) (MulEquiv.congr_fun h sx); change ((s ^ 2) ^ 2) = s at hx; rw [← pow_mul] at hx
     have h3 : s ^ 3 = 1 := by
       have := congrArg (· * s⁻¹) hx; simpa [pow_succ, mul_assoc] using this
     have hd : orderOf s ∣ 3 := orderOf_dvd_of_pow_eq_one h3; rw [hs] at hd; norm_num at hd
   have hd : orderOf ψ ∣ 4 := orderOf_dvd_of_pow_eq_one h1; have hle : orderOf ψ ≤ 4 := le_of_dvd (by norm_num) hd
   have hpos : 0 < orderOf ψ :=
     orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, h1⟩)
   interval_cases o : orderOf ψ
   · exact absurd (by rw [show ψ ^ 2 = (ψ ^ 1) ^ 2 by group, ← o, pow_orderOf_eq_one, one_pow]) h2
   · exact absurd (o ▸ pow_orderOf_eq_one ψ) h2
   · omega
   · rfl
 obtain ⟨a₀, ha₀⟩ : ∃ a₀ : N, f a₀ = ψ := by
   have : ψ ∈ f.range := htop ▸ mem_top ψ; exact this
 have hd4 : 4 ∣ orderOf a₀ := by
   rw [← hψ4, ← ha₀]; exact orderOf_map_dvd f a₀
 have hd60 : orderOf a₀ ∣ 60 := hns ▸ orderOf_dvd_natCard a₀; obtain ⟨d, hd⟩ := hd4
 have hd15 : d ∣ 15 := by
   obtain ⟨k, hk⟩ := hd60; rw [hd] at hk
   exact ⟨k, by linarith⟩
 have hord : orderOf (a₀ ^ 15) = 4 := by
   rw [orderOf_pow, hd]
   have hcop : Nat.Coprime 4 15 := by norm_num
   have hgcd : (4 * d).gcd 15 = d := by
     rw [Nat.Coprime.gcd_mul_left_cancel d hcop, Nat.gcd_eq_left hd15]
   rw [hgcd]; exact Nat.mul_div_cancel 4 (Nat.pos_of_dvd_of_pos hd15 (by norm_num))
 refine ⟨(a₀ ^ 15 : N), (a₀ ^ 15 : N).property, ?_⟩
 rw [orderOf_coe, hord]
theorem exists_t (s : G) (hcs : Nat.card (centralizer {s}) = 15) :
   ∃ t : G, orderOf t = 3 ∧ t ∈ centralizer {s} ∧ normalizer (zpowers s : Set G) ≤ normalizer (zpowers t : Set G) := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {s}) 3 (by rw [hcs]; norm_num)
 have ht3 : orderOf (t : G) = 3 := by rwa [orderOf_coe]
 have hu : Nat.card (Sylow 3 (centralizer {s})) = 1 := unique_sylow3_of_card_15 hcs
 have hfac : (15 : ℕ).factorization 3 = 1 := by
   rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp
 let P3 : Sylow 3 (centralizer {s}) :=
   Sylow.ofCard (zpowers t) (by rw [card_zpowers, ht, hcs, hfac, pow_one])
 have hP3n : (P3 : Subgroup (centralizer {s})).Normal := by
   have : Subsingleton (Sylow 3 (centralizer {s})) :=
     (card_eq_one_iff_unique.mp hu).1
   exact P3.normal_of_subsingleton
 have hP3c : (P3 : Subgroup (centralizer {s})).Characteristic :=
   P3.characteristic_of_normal hP3n
 refine ⟨(t : G), ht3, t.property, ?_⟩
 intro g hg; rw [mem_normalizer_iff]
 have hconjC : ∀ g' ∈ normalizer (zpowers s : Set G), ∀ c ∈ centralizer {s}, g' * c * g'⁻¹ ∈ centralizer {s} := by
   intro g' hg' c hc; rw [← centralizer_zpowers_eq] at hc ⊢; rw [mem_centralizer_iff] at hc ⊢; intro x hx
   have hx' : g'⁻¹ * x * g' ∈ zpowers s := by
     have := (mem_normalizer_iff.mp (inv_mem hg') x).mp hx; simpa using this
   have h1 := hc (g'⁻¹ * x * g') hx'
   calc x * (g' * c * g'⁻¹) = g' * ((g'⁻¹ * x * g') * c) * g'⁻¹ := by group
     _ = g' * (c * (g'⁻¹ * x * g')) * g'⁻¹ := by rw [h1]
     _ = g' * c * g'⁻¹ * x := by group
 let φ : MulAut (centralizer {s}) :=
   { toFun := fun c => ⟨g * c * g⁻¹, hconjC g hg c c.property⟩
     invFun := fun c => ⟨g⁻¹ * c * g, by
       simpa using hconjC g⁻¹ (inv_mem hg) c c.property⟩
     left_inv := fun c => Subtype.ext (by group)
     right_inv := fun c => Subtype.ext (by group)
     map_mul' := fun a b => Subtype.ext (by push_cast; group) }
 have hfix2 : ∀ x : centralizer {s}, φ x ∈ (P3 : Subgroup (centralizer {s})) ↔ x ∈ (P3 : Subgroup (centralizer {s})) := fun x =>
   Subgroup.ext_iff.mp (hP3c.fixed φ) x
 intro h
 have hmem : ∀ x : G, x ∈ zpowers (t : G) ↔ ∃ y : centralizer {s}, (y : G) = x ∧ y ∈ (P3 : Subgroup (centralizer {s})) := by
   intro x; constructor
   · rintro ⟨k, rfl⟩
     exact ⟨t ^ k, by push_cast; rfl, ⟨k, rfl⟩⟩
   · rintro ⟨y, rfl, ⟨k, rfl⟩⟩
     exact ⟨k, by push_cast; rfl⟩
 rw [hmem, hmem]; constructor
 · rintro ⟨y, rfl, hy⟩
   refine ⟨φ y, rfl, (hfix2 y).mpr hy⟩
 · rintro ⟨y, hy1, hy2⟩
   refine ⟨φ.symm y, ?_, (hfix2 (φ.symm y)).mp (by simpa using hy2)⟩
   change g⁻¹ * (y : G) * g = h; rw [hy1]; group
theorem not_card_105_21_15 {K : Type*} [Group K] [Finite K] (hK : Nat.card K = 105)
   [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)]
   (h5 : 21 ≤ Nat.card (Sylow 5 K)) (h7 : Nat.card (Sylow 7 K) = 15) : False := by
 classical
 have := Fintype.ofFinite K; have := Fintype.ofFinite (Sylow 5 K); have := Fintype.ofFinite (Sylow 7 K)
 have hKcard : Fintype.card K = 105 := by rw [← card_eq_fintype_card, hK]
 have hS5 : ∀ P : Sylow 5 K, Nat.card (P : Subgroup K) = 5 := fun P => by
   rw [P.card_eq_multiplicity, hK]
   have : (105 : ℕ).factorization 5 = 1 := by
     rw [show (105 : ℕ) = 3 * 5 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp
   rw [this, pow_one]
 have hS7 : ∀ P : Sylow 7 K, Nat.card (P : Subgroup K) = 7 := fun P => by
   rw [P.card_eq_multiplicity, hK]
   have : (105 : ℕ).factorization 7 = 1 := by
     rw [show (105 : ℕ) = 3 * 5 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp
   rw [this, pow_one]
 let A5 : Finset K := univ.filter (fun x : K => orderOf x = 5); let A7 : Finset K := univ.filter (fun x : K => orderOf x = 7)
 have hdisj : Disjoint A5 A7 := by
   rw [disjoint_left]; intro x hx5 hx7; simp only [A5, A7, mem_filter, mem_univ, true_and] at hx5 hx7; omega
 have hc5 : 21 * 4 ≤ A5.card := by
   let f : Sylow 5 K → Finset K := fun P =>
     univ.filter (fun x : K => x ∈ (P : Subgroup K) ∧ x ≠ 1)
   have hdisjP : Set.PairwiseDisjoint (univ : Finset (Sylow 5 K)) f := by
     intro P _ Q _ hPQ; rw [Function.onFun, disjoint_left]; intro x hxP hxQ; simp only [f, mem_filter, mem_univ, true_and] at hxP hxQ; apply hPQ
     apply Sylow.ext
     have hle1 : zpowers x ≤ P := zpowers_le.mpr hxP.1; have hle2 : zpowers x ≤ Q := zpowers_le.mpr hxQ.1
     have hxord : orderOf x = 5 := by
       have hd : orderOf x ∣ 5 :=
         hS5 P ▸ (orderOf_coe (⟨x, hxP.1⟩ : P) ▸ orderOf_dvd_natCard _)
       rcases (dvd_prime (by norm_num)).mp hd with h1 | h1
       · exact absurd (orderOf_eq_one_iff.mp h1) hxP.2
       · exact h1
     have heq1 : zpowers x = P :=
       eq_of_le_of_card_ge hle1 (by rw [card_zpowers, hxord, hS5 P])
     have heq2 : zpowers x = Q :=
       eq_of_le_of_card_ge hle2 (by rw [card_zpowers, hxord, hS5 Q])
     exact heq1.symm.trans heq2
   have hsub : univ.biUnion f ⊆ A5 := by
     intro x hx; rw [mem_biUnion] at hx; obtain ⟨P, -, hxP⟩ := hx; simp only [f, mem_filter, mem_univ, true_and] at hxP; simp only [A5, mem_filter, mem_univ, true_and]
     have hd : orderOf x ∣ 5 :=
       hS5 P ▸ (orderOf_coe (⟨x, hxP.1⟩ : P) ▸ orderOf_dvd_natCard _)
     rcases (dvd_prime (by norm_num)).mp hd with h1 | h1
     · exact absurd (orderOf_eq_one_iff.mp h1) hxP.2
     · exact h1
   have hcard_f : ∀ P : Sylow 5 K, (f P).card = 4 := fun P => by
     have h1 : (univ.filter (fun x : K => x ∈ (P : Subgroup K))).card = 5 := by
       rw [← Fintype.card_subtype, ← card_eq_fintype_card]; exact hS5 P
     have h2 : f P = (univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1 := by
       ext x; simp [f, and_comm]
     rw [h2, card_erase_of_mem (by simp [one_mem]), h1]
   have hbu := card_biUnion hdisjP
   calc 21 * 4 ≤ Fintype.card (Sylow 5 K) * 4 := by
         rw [← card_eq_fintype_card]; exact mul_le_mul_right 4 h5
     _ = ∑ _P : Sylow 5 K, 4 := by simp
     _ = ∑ P : Sylow 5 K, (f P).card := by congr 1; ext P; exact (hcard_f P).symm
     _ = (univ.biUnion f).card := hbu.symm
     _ ≤ A5.card := card_le_card hsub
 have hc7 : 15 * 6 ≤ A7.card := by
   let f : Sylow 7 K → Finset K := fun P =>
     univ.filter (fun x : K => x ∈ (P : Subgroup K) ∧ x ≠ 1)
   have hdisjP : Set.PairwiseDisjoint (univ : Finset (Sylow 7 K)) f := by
     intro P _ Q _ hPQ; rw [Function.onFun, disjoint_left]; intro x hxP hxQ; simp only [f, mem_filter, mem_univ, true_and] at hxP hxQ; apply hPQ
     apply Sylow.ext
     have hle1 : zpowers x ≤ P := zpowers_le.mpr hxP.1; have hle2 : zpowers x ≤ Q := zpowers_le.mpr hxQ.1
     have hxord : orderOf x = 7 := by
       have hd : orderOf x ∣ 7 :=
         hS7 P ▸ (orderOf_coe (⟨x, hxP.1⟩ : P) ▸ orderOf_dvd_natCard _)
       rcases (dvd_prime (by norm_num)).mp hd with h1 | h1
       · exact absurd (orderOf_eq_one_iff.mp h1) hxP.2
       · exact h1
     have heq1 : zpowers x = P :=
       eq_of_le_of_card_ge hle1 (by rw [card_zpowers, hxord, hS7 P])
     have heq2 : zpowers x = Q :=
       eq_of_le_of_card_ge hle2 (by rw [card_zpowers, hxord, hS7 Q])
     exact heq1.symm.trans heq2
   have hsub : univ.biUnion f ⊆ A7 := by
     intro x hx; rw [mem_biUnion] at hx; obtain ⟨P, -, hxP⟩ := hx; simp only [f, mem_filter, mem_univ, true_and] at hxP; simp only [A7, mem_filter, mem_univ, true_and]
     have hd : orderOf x ∣ 7 :=
       hS7 P ▸ (orderOf_coe (⟨x, hxP.1⟩ : P) ▸ orderOf_dvd_natCard _)
     rcases (dvd_prime (by norm_num)).mp hd with h1 | h1
     · exact absurd (orderOf_eq_one_iff.mp h1) hxP.2
     · exact h1
   have hcard_f : ∀ P : Sylow 7 K, (f P).card = 6 := fun P => by
     have h1 : (univ.filter (fun x : K => x ∈ (P : Subgroup K))).card = 7 := by
       rw [← Fintype.card_subtype, ← card_eq_fintype_card]; exact hS7 P
     have h2 : f P = (univ.filter (fun x : K => x ∈ (P : Subgroup K))).erase 1 := by
       ext x; simp [f, and_comm]
     rw [h2, card_erase_of_mem (by simp [one_mem]), h1]
   have hbu := card_biUnion hdisjP
   calc 15 * 6 = Fintype.card (Sylow 7 K) * 6 := by
         rw [← card_eq_fintype_card, h7]
     _ = ∑ _P : Sylow 7 K, 6 := by simp
     _ = ∑ P : Sylow 7 K, (f P).card := by congr 1; ext P; exact (hcard_f P).symm
     _ = (univ.biUnion f).card := hbu.symm
     _ ≤ A7.card := card_le_card hsub
 have hle : A5.card + A7.card ≤ Fintype.card K := by
   rw [← card_union_of_disjoint hdisj]; exact card_le_univ _
 omega
theorem norm_t_card [IsSimpleGroup G] (hG : Nat.card G = 20160) (s t : G)
   (hs : orderOf s = 5) (hcs : Nat.card (centralizer {s}) = 15) (ht : orderOf t = 3)
   (hle : normalizer (zpowers s : Set G) ≤ normalizer (zpowers t : Set G)) :
   Nat.card (normalizer (zpowers t : Set G)) = 360 ∧ (normalizer (zpowers t : Set G)).index = 56 := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have : Fact (Nat.Prime 7) := ⟨by norm_num⟩; obtain ⟨hns60, hns336⟩ := norm_s_card hG s hs hcs; let N := normalizer (zpowers t : Set G)
 have hNt : N ≠ ⊤ := by
   intro h; have hn : (zpowers t).Normal := Subgroup.normalizer_eq_top_iff.mp h
   have hct : Nat.card (zpowers t) = 3 := by rw [card_zpowers, ht]
   rcases hn.eq_bot_or_eq_top with hb | ht2
   · rw [hb, Subgroup.card_bot] at hct; omega
   · rw [ht2, card_top, hG] at hct; omega
 have hN8 : 8 ≤ N.index := index_ge hG N hNt; have hN336 : N.index ∣ 336 := hns336 ▸ Subgroup.index_dvd_of_le hle
 have h9 : 3 ^ (1 + 1) ∣ Nat.card N :=
   Sylow.prime_pow_dvd_card_normalizer (by rw [hG]; norm_num)
     (by rw [card_zpowers, ht, pow_one])
 have hmul : Nat.card N * N.index = 20160 := by
   have := N.card_mul_index; rwa [hG] at this
 have hN112 : N.index ∣ 112 := by
   obtain ⟨k, hk⟩ := h9; rw [hk] at hmul
   have hmul' : 9 * (k * N.index) = 9 * 2240 := by
     have : 3 ^ (1 + 1) = 9 := by norm_num
     rw [this] at hmul; linarith
   have h2 : k * N.index = 2240 := Nat.eq_of_mul_eq_mul_left (by norm_num) hmul'
   have hnot3 : ¬ 3 ∣ N.index := by
     intro h3; have : 3 ∣ 2240 := h2 ▸ h3.mul_left k; norm_num at this
   have hcop : Nat.Coprime N.index 3 :=
     (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot3 |>.symm
   exact hcop.dvd_of_dvd_mul_left (show N.index ∣ 3 * 112 from hN336)
 have hmod5 : N.index % 5 = 1 := by
   have hri := Subgroup.relIndex_mul_index hle; rw [hns336] at hri; have hsN : s ∈ N := hle (le_normalizer (mem_zpowers s))
   have hN5 : (Nat.card N).factorization 5 = 1 := by
     have hd1 : 5 ∣ Nat.card N := by
       have := orderOf_dvd_natCard (⟨s, hsN⟩ : N); rwa [← orderOf_coe, hs] at this
     have hd2 : ¬ 5 ^ 2 ∣ Nat.card N := fun h => by
       have : 5 ^ 2 ∣ 20160 := hG ▸ h.trans (card_subgroup_dvd_card N); norm_num at this
     have h1 := (Nat.Prime.dvd_iff_one_le_factorization (p := 5) (by norm_num)
       Nat.card_pos.ne').mp hd1
     have h2 := mt (Nat.Prime.pow_dvd_iff_le_factorization (p := 5) (k := 2) (by norm_num)
       Nat.card_pos.ne').mpr hd2
     omega
   let P5N : Sylow 5 N := Sylow.ofCard ((zpowers s).subgroupOf N) (by
     rw [card_congr (subgroupOfEquivOfLe (zpowers_le.mpr hsN)).toEquiv, card_zpowers, hs, hN5, pow_one])
   have hnormN : normalizer (P5N : Set N) = (normalizer (zpowers s : Set G)).subgroupOf N := by
     ext ⟨g, hg⟩
     simp only [mem_normalizer_iff, mem_subgroupOf]; constructor
     · intro h x
       constructor
       · intro hx
         exact (h ⟨x, hle (le_normalizer hx)⟩).mp hx
       · intro hx
         have hx' : g * x * g⁻¹ ∈ N := hle (le_normalizer hx)
         have hxN : x ∈ N := by
           have := mul_mem (mul_mem (inv_mem hg) hx') hg; simpa [mul_assoc] using this
         exact (h ⟨x, hxN⟩).mpr hx
     · intro h ⟨x, hx⟩
       exact h x
   have hn5N : (normalizer (zpowers s : Set G)).relIndex N % 5 = 1 := by
     have h1 := card_sylow_modEq_one 5 N; rw [P5N.card_eq_index_normalizer, hnormN] at h1; exact h1
   have h336 : ((normalizer (zpowers s : Set G)).relIndex N * N.index) % 5 = 1 := by
     rw [show (normalizer (zpowers s : Set G)).relIndex N * N.index = 336 from hri]
   rw [Nat.mul_mod, hn5N, one_mul, Nat.mod_mod] at h336; exact h336
 have h16_or_56 : N.index = 16 ∨ N.index = 56 := by
   have key : ∀ d ∈ Nat.divisors 112, 8 ≤ d → d % 5 = 1 → d = 16 ∨ d = 56 := by decide +kernel
   exact key N.index (Nat.mem_divisors.mpr ⟨hN112, by norm_num⟩) hN8 hmod5
 rcases h16_or_56 with h16 | h56
 · exfalso
   have hN1260 : Nat.card N = 1260 := by rw [h16] at hmul; omega
   let T : Subgroup N := (zpowers t).subgroupOf N
   have hTnorm : T.Normal := by
     constructor
     intro ⟨x, hx⟩ hxT ⟨g, hg⟩; exact (mem_normalizer_iff.mp hg x).mp hxT
   have hT3 : Nat.card T = 3 := by
     rw [card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv, card_zpowers, ht]
   let Q := N ⧸ T
   have hQ420 : Nat.card Q = 420 := by
     have h1 := T.card_mul_index; rw [hT3, hN1260] at h1; change T.index = 420; omega
   obtain ⟨a, haN, ha4⟩ := exists_elem_order4 s hs hcs hns60; let a' : N := ⟨a, hle haN⟩
   have ha'4 : orderOf a' = 4 := by rwa [← orderOf_coe]
   let aq : Q := mk' T a'
   have haq4 : orderOf aq = 4 := by
     have hd : orderOf aq ∣ 4 := ha'4 ▸ orderOf_map_dvd (mk' T) a'
     have h2 : aq ^ 2 ≠ 1 := by
       intro h; have hmem : a' ^ 2 ∈ T := (QuotientGroup.eq_one_iff _).mp (by simpa [aq] using h)
       have hord1 : orderOf (a' ^ 2) = 2 := by rw [orderOf_pow, ha'4]; norm_num
       have hord2 : orderOf (a' ^ 2) ∣ 3 := by
         have := orderOf_dvd_natCard (⟨a' ^ 2, hmem⟩ : T); rwa [← orderOf_coe, hT3] at this
       rw [hord1] at hord2; norm_num at hord2
     have hle4 : orderOf aq ≤ 4 := le_of_dvd (by norm_num) hd; have hpos : 0 < orderOf aq := orderOf_pos aq; interval_cases o : orderOf aq
     · exact absurd (by rw [show aq ^ 2 = (aq ^ 1) ^ 2 by group, ← o, pow_orderOf_eq_one, one_pow]) h2
     · exact absurd (o ▸ pow_orderOf_eq_one aq) h2
     · omega
     · rfl
   have hQ2fac : (Nat.card Q).factorization 2 = 2 := by
     rw [hQ420]
     rw [show (420 : ℕ) = 2 ^ 2 * 105 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 105)]
   let P2 : Sylow 2 Q := Sylow.ofCard (zpowers aq) (by rw [card_zpowers, haq4, hQ2fac]; norm_num); have hP2cyc : IsCyclic P2 := show IsCyclic (zpowers aq) from inferInstance; have hmin : (Nat.card Q).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (by rw [hQ420]; norm_num); have hcomp := IsCyclic.isComplement' hmin hP2cyc; let K : Subgroup Q := (MonoidHom.transferSylow P2 (hP2cyc.normalizer_le_centralizer hmin)).ker; have hKnorm : K.Normal := inferInstance
   have hK105 : Nat.card K = 105 := by
     have hm := hcomp.card_mul_card
     have hP2c : Nat.card (P2 : Subgroup Q) = 4 := by
       change Nat.card (zpowers aq) = 4; rw [card_zpowers, haq4]
     change Nat.card K * Nat.card (P2 : Subgroup Q) = Nat.card Q at hm; rw [hP2c, hQ420] at hm; omega
   have hN5fac : (Nat.card N).factorization 5 = 1 := by
     rw [hN1260]
     rw [show (1260 : ℕ) = 5 * 252 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 252)]
   have hK5fac : (Nat.card K).factorization 5 = 1 := by
     rw [hK105]
     rw [show (105 : ℕ) = 5 * 21 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 21)]
   have hsN : s ∈ N := hle (le_normalizer (mem_zpowers s))
   let P5N : Sylow 5 N := Sylow.ofCard ((zpowers s).subgroupOf N) (by
     rw [card_congr (subgroupOfEquivOfLe (zpowers_le.mpr hsN)).toEquiv, card_zpowers, hs, hN5fac, pow_one])
   have hn5N21 : Nat.card (Sylow 5 N) = 21 := by
     rw [P5N.card_eq_index_normalizer]
     have hnormN : normalizer (P5N : Set N) = (normalizer (zpowers s : Set G)).subgroupOf N := by
       ext ⟨g, hg⟩
       simp only [mem_normalizer_iff, mem_subgroupOf]; constructor
       · intro h x
         constructor
         · intro hx; exact (h ⟨x, hle (le_normalizer hx)⟩).mp hx
         · intro hx
           have hx' : g * x * g⁻¹ ∈ N := hle (le_normalizer hx)
           have hxN : x ∈ N := by
             have := mul_mem (mul_mem (inv_mem hg) hx') hg; simpa [mul_assoc] using this
           exact (h ⟨x, hxN⟩).mpr hx
       · intro h ⟨x, hx⟩; exact h x
     rw [hnormN]
     have hcard60 : Nat.card ((normalizer (zpowers s : Set G)).subgroupOf N) = 60 :=
       (card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hns60
     have hm := ((normalizer (zpowers s : Set G)).subgroupOf N).card_mul_index; rw [hcard60, hN1260] at hm; omega
   have hK5ge21 : 21 ≤ Nat.card (Sylow 5 K) := by
     have hmap_card : ∀ R : Sylow 5 N, Nat.card ((R : Subgroup N).map (mk' T)) = 5 := by
       intro R
       have hR5 : Nat.card (R : Subgroup N) = 5 := by rw [R.card_eq_multiplicity, hN5fac, pow_one]
       have hdisj : (R : Subgroup N) ⊓ T = ⊥ := by
         apply Subgroup.eq_bot_of_card_eq
         have d1 : Nat.card (((R : Subgroup N) ⊓ T : Subgroup N)) ∣ 5 := by
           have := card_dvd_of_le (show (R : Subgroup N) ⊓ T ≤ R from inf_le_left); rwa [hR5] at this
         have d2 : Nat.card (((R : Subgroup N) ⊓ T : Subgroup N)) ∣ 3 := by
           have := card_dvd_of_le (show (R : Subgroup N) ⊓ T ≤ T from inf_le_right); rwa [hT3] at this
         exact eq_one_of_dvd_coprimes (by norm_num) d1 d2
       let gR : (R : Subgroup N) →* Q := (mk' T).comp (R : Subgroup N).subtype
       have hinj : Injective gR := by
         rw [← ker_eq_bot_iff, eq_bot_iff]; intro ⟨x, hx⟩ hkx; simp only [gR, mem_ker, MonoidHom.comp_apply, coe_subtype, QuotientGroup.mk'_apply] at hkx; have hmem : x ∈ (R : Subgroup N) ⊓ T := ⟨hx, (QuotientGroup.eq_one_iff x).mp hkx⟩; rw [hdisj, mem_bot] at hmem; exact Subtype.ext hmem
       have h1 : ((R : Subgroup N).map (mk' T)) = gR.range := by
         ext y
         simp only [mem_map, MonoidHom.mem_range, gR, MonoidHom.comp_apply, coe_subtype]; constructor
         · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
         · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
       rw [h1, ← card_congr (MonoidHom.ofInjective hinj).toEquiv, hR5]
     have hmap_le_K : ∀ R : Sylow 5 N, (R : Subgroup N).map (mk' T) ≤ K := by
       rintro R _ ⟨x, hx, rfl⟩
       have hR5 : Nat.card (R : Subgroup N) = 5 := by rw [R.card_eq_multiplicity, hN5fac, pow_one]
       have hx5 : orderOf (mk' T x) ∣ 5 := by
         have : orderOf x ∣ 5 :=
           hR5 ▸ (orderOf_coe (⟨x, hx⟩ : R) ▸ orderOf_dvd_natCard _)
         exact (orderOf_map_dvd _ _).trans this
       have hq4 : Nat.card (Q ⧸ K) = 4 := by
         have hm := K.card_mul_index; rw [hK105, hQ420] at hm; change K.index = 4; omega
       have h1 : orderOf (mk' K (mk' T x)) ∣ 5 :=
         (orderOf_map_dvd _ _).trans hx5
       have h2 : orderOf (mk' K (mk' T x)) ∣ 4 :=
         hq4 ▸ orderOf_dvd_natCard _
       have h3 := eq_one_of_dvd_coprimes (by norm_num) h1 h2; exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp h3)
     let φ : Sylow 5 N → Sylow 5 K := fun R =>
       Sylow.ofCard (((R : Subgroup N).map (mk' T)).subgroupOf K) (by
         rw [card_congr (subgroupOfEquivOfLe (hmap_le_K R)).toEquiv, hmap_card R, hK5fac, pow_one])
     have hφ_inj : Injective φ := by
       intro R₁ R₂ h
       have heq : (R₁ : Subgroup N).map (mk' T) = (R₂ : Subgroup N).map (mk' T) := by
         have h1 : ((R₁ : Subgroup N).map (mk' T)).subgroupOf K = ((R₂ : Subgroup N).map (mk' T)).subgroupOf K :=
           congrArg (fun P : Sylow 5 K => (P : Subgroup K)) h
         ext y
         constructor
         · intro hy
           have hyK := hmap_le_K R₁ hy
           have : (⟨y, hyK⟩ : K) ∈ ((R₂ : Subgroup N).map (mk' T)).subgroupOf K :=
             h1 ▸ hy
           exact this
         · intro hy
           have hyK := hmap_le_K R₂ hy
           have : (⟨y, hyK⟩ : K) ∈ ((R₁ : Subgroup N).map (mk' T)).subgroupOf K :=
             h1.symm ▸ hy
           exact this
       let L : Subgroup N := ((R₁ : Subgroup N).map (mk' T)).comap (mk' T)
       have hL15 : Nat.card L = 15 := by
         have hTleL : T ≤ L := fun x hx => by
           change mk' T x ∈ (R₁ : Subgroup N).map (mk' T); rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact one_mem _
         let TL : Subgroup L := T.subgroupOf L; have hTLnorm : TL.Normal := Subgroup.normal_subgroupOf
         let fL : L →* (R₁ : Subgroup N).map (mk' T) :=
           ((mk' T).comp L.subtype).codRestrict _ (fun ⟨_, hx⟩ => hx)
         let ψ : L ⧸ TL →* (R₁ : Subgroup N).map (mk' T) :=
           QuotientGroup.lift TL fL
             (fun ⟨x, _⟩ hx => Subtype.ext (by
               change mk' T x = 1
               rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hx))
         have hψ_bij : Bijective ψ := by
           constructor
           · intro a b hab
             induction a using QuotientGroup.induction_on with | H a =>
             induction b using QuotientGroup.induction_on with | H b =>
             apply QuotientGroup.eq.mpr
             have : mk' T (a.1⁻¹ * b.1) = 1 := by
               rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val hab
             rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this; exact this
           · rintro ⟨_, x, hx, rfl⟩
             exact ⟨QuotientGroup.mk ⟨x, ⟨x, hx, rfl⟩⟩, rfl⟩
         have hq5 : Nat.card (L ⧸ TL) = 5 :=
           (card_congr (Equiv.ofBijective ψ hψ_bij)).trans (hmap_card R₁)
         have hTL3 : Nat.card TL = 3 :=
           (card_congr (subgroupOfEquivOfLe hTleL).toEquiv).trans hT3
         have hm := TL.card_mul_index; change Nat.card TL * Nat.card (L ⧸ TL) = Nat.card L at hm; rw [hTL3, hq5] at hm; omega
       have hR1L : (R₁ : Subgroup N) ≤ L := fun x hx => ⟨x, hx, rfl⟩
       have hR2L : (R₂ : Subgroup N) ≤ L := fun x hx => by
         change mk' T x ∈ (R₁ : Subgroup N).map (mk' T); rw [heq]; exact ⟨x, hx, rfl⟩
       have hu5 := unique_sylow5_of_card_15 hL15
       have hL5fac : (Nat.card L).factorization 5 = 1 := by
         rw [hL15]
         rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
         simp
       let S1 : Sylow 5 L := Sylow.ofCard ((R₁ : Subgroup N).subgroupOf L) (by
         rw [card_congr (subgroupOfEquivOfLe hR1L).toEquiv, R₁.card_eq_multiplicity, hN5fac, hL5fac])
       let S2 : Sylow 5 L := Sylow.ofCard ((R₂ : Subgroup N).subgroupOf L) (by
         rw [card_congr (subgroupOfEquivOfLe hR2L).toEquiv, R₂.card_eq_multiplicity, hN5fac, hL5fac])
       have hS12 : S1 = S2 := (card_eq_one_iff_unique.mp hu5).1.elim S1 S2; apply Sylow.ext
       ext x
       constructor
       · intro hx
         have : (⟨x, hR1L hx⟩ : L) ∈ (S2 : Subgroup L) := hS12 ▸ hx; exact this
       · intro hx
         have : (⟨x, hR2L hx⟩ : L) ∈ (S1 : Subgroup L) := hS12.symm ▸ hx; exact this
     rw [← hn5N21]; exact card_le_card_of_injective φ hφ_inj
   have hK7fac : (Nat.card K).factorization 7 = 1 := by
     rw [hK105]
     rw [show (105 : ℕ) = 7 * 15 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 15)]
   have hn7_15 : Nat.card (Sylow 7 K) ∣ 15 := by
     let R7 : Sylow 7 K := default
     have hR7c : Nat.card (R7 : Subgroup K) = 7 := by rw [R7.card_eq_multiplicity, hK7fac, pow_one]
     have hm := (normalizer (R7 : Set K)).card_mul_index
     have h7d : 7 ∣ Nat.card (normalizer (R7 : Set K)) := by
       have := card_dvd_of_le (show (R7 : Subgroup K) ≤ normalizer (R7 : Set K) from le_normalizer); rwa [hR7c] at this
     rw [hK105] at hm; rw [R7.card_eq_index_normalizer]; obtain ⟨k, hk⟩ := h7d; rw [hk] at hm
     exact ⟨k, by linarith⟩
   have hn7_mod : Nat.card (Sylow 7 K) % 7 = 1 := card_sylow_modEq_one 7 K
   have hn7_cases : Nat.card (Sylow 7 K) = 1 ∨ Nat.card (Sylow 7 K) = 15 := by
     have hle15 : Nat.card (Sylow 7 K) ≤ 15 := le_of_dvd (by norm_num) hn7_15; have hpos : 0 < Nat.card (Sylow 7 K) := Nat.card_pos; interval_cases n : Nat.card (Sylow 7 K) <;> simp_all
   rcases hn7_cases with hn7_1 | hn7_15_eq
   · let R7 : Sylow 7 K := default
     have hR7n : (R7 : Subgroup K).Normal := by
       have : Subsingleton (Sylow 7 K) := (card_eq_one_iff_unique.mp hn7_1).1; exact R7.normal_of_subsingleton
     have hR7c : (R7 : Subgroup K).Characteristic := R7.characteristic_of_normal hR7n; have hR7Qnorm : ((R7 : Subgroup K).map K.subtype).Normal := inferInstance; let L : Subgroup N := ((R7 : Subgroup K).map K.subtype).comap (mk' T); have hLnorm : L.Normal := inferInstance
     have hR7card : Nat.card ((R7 : Subgroup K).map K.subtype) = 7 := by
       rw [card_congr (((R7 : Subgroup K).equivMapOfInjective _ K.subtype_injective).toEquiv.symm), R7.card_eq_multiplicity, hK7fac, pow_one]
     have hL21 : Nat.card L = 21 := by
       have hTleL : T ≤ L := fun x hx => by
         change mk' T x ∈ (R7 : Subgroup K).map K.subtype; rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact one_mem _
       let TL : Subgroup L := T.subgroupOf L; have hTLnorm : TL.Normal := Subgroup.normal_subgroupOf
       let fL : L →* (R7 : Subgroup K).map K.subtype :=
         ((mk' T).comp L.subtype).codRestrict _ (fun ⟨_, hx⟩ => hx)
       let ψ : L ⧸ TL →* (R7 : Subgroup K).map K.subtype :=
         QuotientGroup.lift TL fL
           (fun ⟨x, _⟩ hx => Subtype.ext (by
             change mk' T x = 1
             rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hx))
       have hψ_bij : Bijective ψ := by
         constructor
         · intro a b hab
           induction a using QuotientGroup.induction_on with | H a =>
           induction b using QuotientGroup.induction_on with | H b =>
           apply QuotientGroup.eq.mpr
           have : mk' T (a.1⁻¹ * b.1) = 1 := by
             rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val hab
           rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this; exact this
         · rintro ⟨q, hq⟩
           obtain ⟨x, rfl⟩ := mk'_surjective T q; exact ⟨QuotientGroup.mk ⟨x, hq⟩, rfl⟩
       have hq7 : Nat.card (L ⧸ TL) = 7 :=
         (card_congr (Equiv.ofBijective ψ hψ_bij)).trans hR7card
       have hTL3 : Nat.card TL = 3 :=
         (card_congr (subgroupOfEquivOfLe hTleL).toEquiv).trans hT3
       have hm := TL.card_mul_index; change Nat.card TL * Nat.card (L ⧸ TL) = Nat.card L at hm; rw [hTL3, hq7] at hm; omega
     have hu7 := unique_sylow7_of_card_21 hL21; let P7 : Sylow 7 L := default
     have hP7n : (P7 : Subgroup L).Normal := by
       have : Subsingleton (Sylow 7 L) := (card_eq_one_iff_unique.mp hu7).1; exact P7.normal_of_subsingleton
     have hP7c : (P7 : Subgroup L).Characteristic := P7.characteristic_of_normal hP7n; have hP7Nnorm : ((P7 : Subgroup L).map L.subtype).Normal := inferInstance; let P7N : Subgroup N := (P7 : Subgroup L).map L.subtype
     have hP7Ncard : Nat.card P7N = 7 := by
       have hL7fac : (Nat.card L).factorization 7 = 1 := by
         rw [hL21]
         rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num), Nat.Prime.factorization (by norm_num)]
         simp
       rw [card_congr (((P7 : Subgroup L).equivMapOfInjective _ L.subtype_injective).toEquiv.symm), P7.card_eq_multiplicity, hL7fac, pow_one]
     have hP7cyc : IsCyclic P7N := isCyclic_of_prime_card hP7Ncard; let sN : N := ⟨s, hsN⟩
     have hsN5 : orderOf sN = 5 := by rw [← orderOf_coe]; exact hs
     have hsNnorm : sN ∈ normalizer (P7N : Set N) :=
       Subgroup.normalizer_eq_top_iff.mpr hP7Nnorm ▸ mem_top sN
     let sN' : normalizer (P7N : Set N) := ⟨sN, hsNnorm⟩
     have h1 : orderOf (P7N.normalizerMonoidHom sN') ∣ 5 := by
       have : orderOf sN' = 5 := by rw [← orderOf_coe]; exact hsN5
       rw [← this]; exact orderOf_map_dvd _ _
     have h2 : orderOf (P7N.normalizerMonoidHom sN') ∣ 6 := by
       have := orderOf_dvd_natCard (P7N.normalizerMonoidHom sN'); rwa [IsCyclic.card_mulAut, hP7Ncard, Nat.totient_prime (by norm_num)] at this
     have h3 : P7N.normalizerMonoidHom sN' = 1 :=
       orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) h1 h2)
     have h4 : sN' ∈ P7N.normalizerMonoidHom.ker := h3; rw [normalizerMonoidHom_ker, mem_subgroupOf] at h4; obtain ⟨y, hy7⟩ := exists_prime_orderOf_dvd_card' (G := P7N) 7 (by rw [hP7Ncard])
     have hcomm : Commute (y.1 : G) s := by
       have hc := mem_centralizer_iff.mp h4 y.1 y.property; exact congrArg Subtype.val hc
     have hyG7 : orderOf (y.1 : G) = 7 := by
       rw [orderOf_coe, orderOf_coe]; exact hy7
     have h7dvd : 7 ∣ Nat.card (centralizer {s}) := by
       have := orderOf_dvd_natCard (⟨(y.1 : G), Subgroup.mem_centralizer_singleton_iff.mpr hcomm⟩ :
         centralizer {s})
       rwa [← orderOf_coe, hyG7] at this
     rw [hcs] at h7dvd; norm_num at h7dvd
   · exact not_card_105_21_15 hK105 hK5ge21 hn7_15_eq
 · exact ⟨by change Nat.card N = 360; rw [h56] at hmul; omega, h56⟩
end Stage1
section Stage2
variable {G : Type*} [Group G] [Finite G]
theorem card_closure_2_5_3_le_60 {H : Type*} [Group H] [Finite H] (a c : H)
   (ha : a ^ 2 = 1) (hc : c ^ 5 = 1) (hac : (a * c) ^ 3 = 1) :
   Nat.card (Subgroup.closure ({a, c} : Set H)) ≤ 60 := by
 classical
 have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
 have hc_inv : c⁻¹ = c ^ 4 := inv_eq_of_mul_eq_one_right (by
   rw [show c * c ^ 4 = c ^ 5 by group]; exact hc)
 have h1 : a * c * a = c ^ 4 * a * c ^ 4 := by
   have h0 : a * c * a * c * a * c = 1 := by
     calc a * c * a * c * a * c = (a * c) ^ 3 := by simp [pow_succ, mul_assoc]
       _ = 1 := hac
   calc a * c * a = (a * c * a * c * a * c) * c⁻¹ * a⁻¹ * c⁻¹ := by group
     _ = 1 * c⁻¹ * a⁻¹ * c⁻¹ := by rw [h0]
     _ = c ^ 4 * a * c ^ 4 := by rw [one_mul, ha_inv, hc_inv]
 have h2 : a * c ^ 4 * a = c * a * c := by
   have := congrArg (fun x => x⁻¹) h1; simp only [mul_inv_rev, ha_inv] at this
   have hc4_inv : (c ^ 4)⁻¹ = c := inv_eq_of_mul_eq_one_right (by
     rw [show c ^ 4 * c = c ^ 5 by rw [← pow_succ]]; exact hc)
   rw [hc_inv, hc4_inv] at this; simpa [mul_assoc] using this
 have hc_mul : ∀ m n : ℕ, c ^ m * c ^ n = c ^ ((m + n) % 5) := fun m n => by
   rw [← pow_add]; conv_lhs => rw [← Nat.div_add_mod (m + n) 5]
   rw [pow_add, pow_mul, hc, one_pow, one_mul]
 let w : Fin 12 → H := fun i =>
   match i with
   | 0 => 1
   | 1 => a
   | 2 => c * a
   | 3 => c ^ 2 * a
   | 4 => c ^ 3 * a
   | 5 => c ^ 4 * a
   | 6 => a * c ^ 2 * a
   | 7 => a * c ^ 3 * a
   | 8 => c ^ 2 * a * c ^ 2 * a
   | 9 => c ^ 3 * a * c ^ 2 * a
   | 10 => c ^ 4 * a * c ^ 2 * a
   | 11 => a * c ^ 3 * a * c ^ 2 * a
 have hr6 : c * (a * c ^ 2 * a) = (a * c ^ 3 * a) * c ^ 4 := by
   calc c * (a * c ^ 2 * a) = (c * a * c) * (c * a) := by simp [pow_succ, mul_assoc]
     _ = (a * c ^ 4 * a) * (c * a) := by rw [← h2]
     _ = a * c ^ 4 * (a * c * a) := by group
     _ = a * c ^ 4 * (c ^ 4 * a * c ^ 4) := by rw [h1]
     _ = a * (c ^ 4 * c ^ 4) * a * c ^ 4 := by group
     _ = a * c ^ 3 * a * c ^ 4 := by rw [hc_mul]
 have hr7 : c * (a * c ^ 3 * a) = (c ^ 2 * a * c ^ 2 * a) * c := by
   have hback : (c ^ 2 * a * c ^ 2 * a) * c = c * (a * c ^ 3 * a) := by
     calc (c ^ 2 * a * c ^ 2 * a) * c = c ^ 2 * a * c * (c * a * c) := by simp [pow_succ, mul_assoc]
       _ = c ^ 2 * a * c * (a * c ^ 4 * a) := by rw [← h2]
       _ = c ^ 2 * (a * c * a) * c ^ 4 * a := by group
       _ = c ^ 2 * (c ^ 4 * a * c ^ 4) * c ^ 4 * a := by rw [h1]
       _ = (c ^ 2 * c ^ 4) * a * (c ^ 4 * c ^ 4) * a := by group
       _ = c * (a * c ^ 3 * a) := by rw [hc_mul, hc_mul]; norm_num; group
   exact hback.symm
 have hr8a : a * (c ^ 2 * a * c ^ 2 * a) = (c ^ 4 * a * c ^ 2 * a) * c ^ 4 := by
   have hmul_c : a * (c ^ 2 * a * c ^ 2 * a) * c = c ^ 4 * a * c ^ 2 * a := by
     calc a * (c ^ 2 * a * c ^ 2 * a) * c = a * ((c ^ 2 * a * c ^ 2 * a) * c) := by group
       _ = a * (c * (a * c ^ 3 * a)) := by rw [← hr7]
       _ = (a * c * a) * c ^ 3 * a := by group
       _ = (c ^ 4 * a * c ^ 4) * c ^ 3 * a := by rw [h1]
       _ = c ^ 4 * a * (c ^ 4 * c ^ 3) * a := by group
       _ = c ^ 4 * a * c ^ 2 * a := by rw [hc_mul]
   calc a * (c ^ 2 * a * c ^ 2 * a) = (a * (c ^ 2 * a * c ^ 2 * a) * c) * c⁻¹ := by group
     _ = (c ^ 4 * a * c ^ 2 * a) * c ^ 4 := by rw [hmul_c, hc_inv]
 have hr10a : a * (c ^ 4 * a * c ^ 2 * a) = (c ^ 2 * a * c ^ 2 * a) * c := by
   have hcc : c ^ 4 * c = 1 := by rw [← pow_succ, hc]
   calc a * (c ^ 4 * a * c ^ 2 * a) = a * (c ^ 4 * a * c ^ 2 * a) * (c ^ 4 * c) := by rw [hcc, mul_one]
     _ = a * ((c ^ 4 * a * c ^ 2 * a) * c ^ 4) * c := by group
     _ = a * (a * (c ^ 2 * a * c ^ 2 * a)) * c := by rw [← hr8a]
     _ = (a ^ 2) * (c ^ 2 * a * c ^ 2 * a) * c := by simp [pow_succ, mul_assoc]
     _ = (c ^ 2 * a * c ^ 2 * a) * c := by rw [ha, one_mul]
 have hr11c : c * (a * c ^ 3 * a * c ^ 2 * a) = (a * c ^ 3 * a * c ^ 2 * a) * c ^ 4 := by
   calc c * (a * c ^ 3 * a * c ^ 2 * a) = (c * a * c) * c ^ 2 * a * c ^ 2 * a := by simp [pow_succ, mul_assoc]
     _ = (a * c ^ 4 * a) * c ^ 2 * a * c ^ 2 * a := by rw [← h2]
     _ = a * c ^ 4 * (a * (c ^ 2 * a * c ^ 2 * a)) := by group
     _ = a * c ^ 4 * ((c ^ 4 * a * c ^ 2 * a) * c ^ 4) := by rw [hr8a]
     _ = a * (c ^ 4 * c ^ 4) * a * c ^ 2 * a * c ^ 4 := by group
     _ = (a * c ^ 3 * a * c ^ 2 * a) * c ^ 4 := by rw [hc_mul]
 have ha_act : ∀ i : Fin 12, ∃ j : Fin 12, ∃ k : Fin 5, a * w i = w j * c ^ k.1 := by
   intro i; fin_cases i
   · exact ⟨1, 0, by simp [w]⟩
   · exact ⟨0, 0, by simp [w]; rw [← sq, ha]⟩
   · exact ⟨5, 4, by simp [w]; exact (mul_assoc a c a).symm.trans h1⟩
   · exact ⟨6, 0, by simp [w]; group⟩
   · exact ⟨7, 0, by simp [w]; group⟩
   · exact ⟨2, 1, by simp [w]; exact (mul_assoc a (c ^ 4) a).symm.trans h2⟩
   · exact ⟨3, 0, by simp [w]; calc a * (a * c ^ 2 * a) = a ^ 2 * c ^ 2 * a := by simp [pow_succ, mul_assoc]
       _ = c ^ 2 * a := by rw [ha, one_mul]⟩
   · exact ⟨4, 0, by simp [w]; calc a * (a * c ^ 3 * a) = a ^ 2 * c ^ 3 * a := by simp [pow_succ, mul_assoc]
       _ = c ^ 3 * a := by rw [ha, one_mul]⟩
   · exact ⟨10, 4, by simp [w]; exact hr8a⟩
   · exact ⟨11, 0, by simp [w]; group⟩
   · exact ⟨8, 1, by simp [w]; exact hr10a⟩
   · exact ⟨9, 0, by simp [w]; calc a * (a * c ^ 3 * a * c ^ 2 * a) = a ^ 2 * c ^ 3 * a * c ^ 2 * a := by simp [pow_succ, mul_assoc]
       _ = c ^ 3 * a * c ^ 2 * a := by rw [ha, one_mul]⟩
 have hc_act : ∀ i : Fin 12, ∃ j : Fin 12, ∃ k : Fin 5, c * w i = w j * c ^ k.1 := by
   intro i; fin_cases i
   · exact ⟨0, 1, by simp [w]⟩
   · exact ⟨2, 0, by simp [w]⟩
   · exact ⟨3, 0, by simp [w]; simp [pow_succ, mul_assoc]⟩
   · exact ⟨4, 0, by simp [w]; simp [pow_succ, mul_assoc]⟩
   · exact ⟨5, 0, by simp [w]; simp [pow_succ, mul_assoc]⟩
   · exact ⟨1, 0, by simp [w]; calc c * (c ^ 4 * a) = c ^ 5 * a := by simp [pow_succ, mul_assoc]
       _ = a := by rw [hc, one_mul]⟩
   · exact ⟨7, 4, by simp [w]; exact hr6⟩
   · exact ⟨8, 1, by simp [w]; exact hr7⟩
   · exact ⟨9, 0, by simp [w]; simp [pow_succ, mul_assoc]⟩
   · exact ⟨10, 0, by simp [w]; simp [pow_succ, mul_assoc]⟩
   · exact ⟨6, 0, by simp [w]; calc c * (c ^ 4 * a * c ^ 2 * a) = c ^ 5 * a * c ^ 2 * a := by simp [pow_succ, mul_assoc]
       _ = a * c ^ 2 * a := by rw [hc, one_mul]⟩
   · exact ⟨11, 4, by simp [w]; exact hr11c⟩
 let φ : Fin 12 × Fin 5 → H := fun p => w p.1 * c ^ p.2.1; let S0 : Set H := Set.range φ
 have hS0_a : ∀ x ∈ S0, a * x ∈ S0 := by
   rintro _ ⟨⟨i, m⟩, rfl⟩; obtain ⟨j, k, hjk⟩ := ha_act i; refine ⟨⟨j, ⟨(k.1 + m.1) % 5, Nat.mod_lt _ (by norm_num)⟩⟩, ?_⟩
   dsimp only [φ]
   calc w j * c ^ ((k.1 + m.1) % 5) = w j * (c ^ k.1 * c ^ m.1) := by rw [hc_mul]
     _ = (w j * c ^ k.1) * c ^ m.1 := by group
     _ = a * (w i * c ^ m.1) := by rw [← hjk]; group
 have hS0_c : ∀ x ∈ S0, c * x ∈ S0 := by
   rintro _ ⟨⟨i, m⟩, rfl⟩; obtain ⟨j, k, hjk⟩ := hc_act i; refine ⟨⟨j, ⟨(k.1 + m.1) % 5, Nat.mod_lt _ (by norm_num)⟩⟩, ?_⟩
   dsimp only [φ]
   calc w j * c ^ ((k.1 + m.1) % 5) = w j * (c ^ k.1 * c ^ m.1) := by rw [hc_mul]
     _ = (w j * c ^ k.1) * c ^ m.1 := by group
     _ = c * (w i * c ^ m.1) := by rw [← hjk]; group
 have hS0_one : (1 : H) ∈ S0 := ⟨⟨0, 0⟩, by simp [φ, w]⟩
 let K := Subgroup.closure ({a, c} : Set H)
 have hpres : ∀ g ∈ K, ∀ x ∈ S0, g * x ∈ S0 := by
   intro g hg; refine closure_induction (p := fun g _ => ∀ x ∈ S0, g * x ∈ S0) ?_ ?_ ?_ ?_ hg
   · rintro y (rfl | rfl)
     · exact hS0_a
     · exact hS0_c
   · intro x hx; simpa using hx
   · intro x y _ _ hx hy z hz
     rw [mul_assoc]; exact hx _ (hy _ hz)
   · intro x _ hx z hz
     have hord : 0 < orderOf x := orderOf_pos x
     have hpow : ∀ n : ℕ, ∀ y ∈ S0, x ^ n * y ∈ S0 := by
       intro n
       induction n with
       | zero => intro y hy; simpa using hy
       | succ n ih => intro y hy; rw [pow_succ', mul_assoc]; exact hx _ (ih _ hy)
     have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
       apply inv_eq_of_mul_eq_one_right
       rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
     rw [hinv]; exact hpow (orderOf x - 1) z hz
 have hsub : (K : Set H) ⊆ S0 := fun g hg => by
   have := hpres g hg 1 hS0_one; rwa [mul_one] at this
 have hle : Nat.card K ≤ Nat.card S0 := card_le_card_of_injective
   (fun x : K => (⟨x.1, hsub x.2⟩ : S0)) (fun x y h => Subtype.ext (Subtype.mk.inj h))
 have hS0_le : Nat.card S0 ≤ 60 := by
   have h1 : Nat.card S0 ≤ Nat.card (Fin 12 × Fin 5) :=
     Nat.card_le_card_of_surjective (Set.rangeFactorization φ) Set.rangeFactorization_surjective
   have h2 : Nat.card (Fin 12 × Fin 5) = 60 := by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
   omega
 exact hle.trans hS0_le
theorem perm6_order4_fix_sign :
   ∀ σ : Perm (Fin 6), σ ^ 4 = 1 → σ ^ 2 ≠ 1 → (∃ x : Fin 6, σ x = x) → Perm.sign σ = -1 := by
 decide +kernel
theorem normal_map_subtype_of_char {A : Type*} [Group A] (L : Subgroup A) (hLn : L.Normal)
   (P : Subgroup L) (hPc : P.Characteristic) : (P.map L.subtype).Normal := by
 constructor
 rintro _ ⟨x, hx, rfl⟩ g
 let φ : MulAut L :=
   { toFun := fun y => ⟨g * y.1 * g⁻¹, hLn.conj_mem y.1 y.2 g⟩
     invFun := fun y => ⟨g⁻¹ * y.1 * g, by simpa using hLn.conj_mem y.1 y.2 g⁻¹⟩
     left_inv := fun y => Subtype.ext (by group)
     right_inv := fun y => Subtype.ext (by group)
     map_mul' := fun a b => Subtype.ext (by push_cast; group) }
 exact ⟨φ x, (Subgroup.ext_iff.mp (hPc.fixed φ) x).mpr hx, rfl⟩
theorem exists_char_sylow_of_card_12 {L : Type*} [Group L] [Finite L] (h12 : Nat.card L = 12) :
   ∃ P : Subgroup L, P.Characteristic ∧ (Nat.card P = 3 ∨ Nat.card P = 4) := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
 have hL3fac : (Nat.card L).factorization 3 = 1 := by
   rw [h12, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
 have hL2fac : (Nat.card L).factorization 2 = 2 := by
   rw [h12, show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
 let P3 : Sylow 3 L := default
 have hP3c : Nat.card (P3 : Subgroup L) = 3 := by rw [P3.card_eq_multiplicity, hL3fac, pow_one]
 have hn3_4 : Nat.card (Sylow 3 L) ∣ 4 := by
   have hm := (normalizer (P3 : Set L)).card_mul_index
   have h3d : 3 ∣ Nat.card (normalizer (P3 : Set L)) := by
     have := card_dvd_of_le (show (P3 : Subgroup L) ≤ normalizer (P3 : Set L) from le_normalizer); rwa [hP3c] at this
   rw [h12] at hm; rw [P3.card_eq_index_normalizer]
   obtain ⟨k, hk⟩ := h3d; rw [hk] at hm; exact ⟨k, by linarith⟩
 have hn3_cases : Nat.card (Sylow 3 L) = 1 ∨ Nat.card (Sylow 3 L) = 4 := by
   have hmod : Nat.card (Sylow 3 L) % 3 = 1 := card_sylow_modEq_one 3 L; have hle := le_of_dvd (by norm_num) hn3_4; have hpos : 0 < Nat.card (Sylow 3 L) := Nat.card_pos; omega
 rcases hn3_cases with hn3_1 | hn3_4_eq
 · have hP3n : (P3 : Subgroup L).Normal := by
     have : Subsingleton (Sylow 3 L) := (card_eq_one_iff_unique.mp hn3_1).1; exact P3.normal_of_subsingleton
   exact ⟨P3, P3.characteristic_of_normal hP3n, Or.inl hP3c⟩
 · classical
   have := Fintype.ofFinite L; have := Fintype.ofFinite (Sylow 3 L)
   have hLcard : Fintype.card L = 12 := by rw [← card_eq_fintype_card, h12]
   let A3 : Finset L := univ.filter (fun y : L => orderOf y = 3)
   have hc3 : 8 ≤ A3.card := by
     let f : Sylow 3 L → Finset L := fun P => univ.filter (fun y : L => y ∈ (P : Subgroup L) ∧ y ≠ 1)
     have hS3 : ∀ P : Sylow 3 L, Nat.card (P : Subgroup L) = 3 := fun P => by rw [P.card_eq_multiplicity, hL3fac, pow_one]
     have hdp : Set.PairwiseDisjoint (univ : Finset (Sylow 3 L)) f := by
       intro P _ Q _ hPQ; rw [Function.onFun, disjoint_left]; intro y hyP hyQ; simp only [f, mem_filter, mem_univ, true_and] at hyP hyQ; apply hPQ; apply Sylow.ext
       have hyo : orderOf y = 3 := by
         have hd : orderOf y ∣ 3 := hS3 P ▸ (orderOf_coe (⟨y, hyP.1⟩ : P) ▸ orderOf_dvd_natCard _)
         rcases (dvd_prime (by norm_num)).mp hd with h | h
         · exact absurd (orderOf_eq_one_iff.mp h) hyP.2
         · exact h
       exact (eq_of_le_of_card_ge (zpowers_le.mpr hyP.1) (by rw [card_zpowers, hyo, hS3 P])).symm.trans
         (eq_of_le_of_card_ge (zpowers_le.mpr hyQ.1) (by rw [card_zpowers, hyo, hS3 Q]))
     have hsub : univ.biUnion f ⊆ A3 := by
       intro y hy; rw [mem_biUnion] at hy; obtain ⟨P, -, hyP⟩ := hy; simp only [f, mem_filter, mem_univ, true_and] at hyP; simp only [A3, mem_filter, mem_univ, true_and]; have hd : orderOf y ∣ 3 := hS3 P ▸ (orderOf_coe (⟨y, hyP.1⟩ : P) ▸ orderOf_dvd_natCard _)
       rcases (dvd_prime (by norm_num)).mp hd with h | h
       · exact absurd (orderOf_eq_one_iff.mp h) hyP.2
       · exact h
     have hcf : ∀ P : Sylow 3 L, (f P).card = 2 := fun P => by
       have h1 : (univ.filter (fun y : L => y ∈ (P : Subgroup L))).card = 3 := by
         rw [← Fintype.card_subtype, ← card_eq_fintype_card]; exact hS3 P
       have h2 : f P = (univ.filter (fun y : L => y ∈ (P : Subgroup L))).erase 1 := by ext y; simp [f, and_comm]
       rw [h2, card_erase_of_mem (by simp [one_mem]), h1]
     calc 8 = Fintype.card (Sylow 3 L) * 2 := by rw [← card_eq_fintype_card, hn3_4_eq]
       _ = ∑ _P : Sylow 3 L, 2 := by simp
       _ = ∑ P : Sylow 3 L, (f P).card := by congr 1; ext P; exact (hcf P).symm
       _ = (univ.biUnion f).card := (card_biUnion hdp).symm
       _ ≤ A3.card := card_le_card hsub
   let P2 : Sylow 2 L := default
   have hP2c : Nat.card (P2 : Subgroup L) = 4 := by rw [P2.card_eq_multiplicity, hL2fac]; norm_num
   have hn2_1 : Nat.card (Sylow 2 L) = 1 := by
     rw [card_eq_one_iff_unique]; refine ⟨⟨fun Q₁ Q₂ => ?_⟩, inferInstance⟩
     have hsubQ : ∀ Q : Sylow 2 L, univ.filter (fun y : L => y ∈ (Q : Subgroup L)) ⊆ A3ᶜ := by
       intro Q y hy; simp only [mem_filter, mem_univ, true_and] at hy; simp only [A3, mem_compl, mem_filter, mem_univ, true_and]; intro ho3
       have hQ4 : Nat.card (Q : Subgroup L) = 4 := by rw [Q.card_eq_multiplicity, hL2fac]; norm_num
       have hd : orderOf y ∣ 4 := hQ4 ▸ (orderOf_coe (⟨y, hy⟩ : Q) ▸ orderOf_dvd_natCard _); rw [ho3] at hd; norm_num at hd
     have hA3c : A3ᶜ.card ≤ 4 := by
       have := Finset.card_add_card_compl A3; omega
     have heqQ : ∀ Q : Sylow 2 L, univ.filter (fun y : L => y ∈ (Q : Subgroup L)) = A3ᶜ := by
       intro Q; apply eq_of_subset_of_card_le (hsubQ Q)
       have hQ4 : (univ.filter (fun y : L => y ∈ (Q : Subgroup L))).card = 4 := by
         rw [← Fintype.card_subtype, ← card_eq_fintype_card, Q.card_eq_multiplicity, hL2fac]; norm_num
       omega
     apply Sylow.ext; ext y
     have h1 := Finset.ext_iff.mp ((heqQ Q₁).trans (heqQ Q₂).symm) y; simpa using h1
   have hP2n : (P2 : Subgroup L).Normal := by
     have : Subsingleton (Sylow 2 L) := (card_eq_one_iff_unique.mp hn2_1).1; exact P2.normal_of_subsingleton
   exact ⟨P2, P2.characteristic_of_normal hP2n, Or.inr hP2c⟩
theorem simple_of_card_60 {M : Type*} [Group M] [Finite M] (hM : Nat.card M = 60)
   (x : M) (hx : orderOf x = 5) (hcx : Nat.card (centralizer {x}) = 5)
   (hn5 : Nat.card (Sylow 5 M) = 6) : IsSimpleGroup M := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have hM5fac : (Nat.card M).factorization 5 = 1 := by
   rw [hM, show (60 : ℕ) = 5 * 12 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 12)]
 have hnot_cent_p : ∀ p : ℕ, p.Prime → p ≠ 5 → ∀ L : Subgroup M, L.Normal → Nat.card L = p → False := by
   intro p hp hp5 L hLn hLp; have : Fact p.Prime := ⟨hp⟩; have hcyc : IsCyclic L := isCyclic_of_prime_card hLp; have htot : Nat.totient p = p - 1 := Nat.totient_prime hp; have hp_dvd : p ∣ 60 := hM ▸ hLp ▸ card_subgroup_dvd_card L; have hp_le : p ≤ 60 := le_of_dvd (by norm_num) hp_dvd
   have hcop : Nat.Coprime 5 (p - 1) := by
     have : p = 2 ∨ p = 3 := by
       interval_cases p <;> (try norm_num at hp) <;> simp_all
     rcases this with rfl | rfl <;> norm_num
   have hxN : x ∈ normalizer (L : Set M) :=
     Subgroup.normalizer_eq_top_iff.mpr hLn ▸ mem_top x
   let x' : normalizer (L : Set M) := ⟨x, hxN⟩
   have h1 : orderOf (L.normalizerMonoidHom x') ∣ 5 := by
     have : orderOf x' = 5 := by rw [← orderOf_coe]; exact hx
     rw [← this]; exact orderOf_map_dvd _ _
   have h2 : orderOf (L.normalizerMonoidHom x') ∣ p - 1 := by
     have := orderOf_dvd_natCard (L.normalizerMonoidHom x'); rwa [IsCyclic.card_mulAut, hLp, htot] at this
   have h3 : L.normalizerMonoidHom x' = 1 :=
     orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes hcop h1 h2)
   have h4 : x' ∈ L.normalizerMonoidHom.ker := h3; rw [normalizerMonoidHom_ker, mem_subgroupOf] at h4; obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := L) p (by rw [hLp]); have hc : Commute (y : M) x := mem_centralizer_iff.mp h4 y.1 y.2
   have hyM : orderOf (y : M) = p := by rwa [orderOf_coe]
   have hd : p ∣ 5 := by
     have := orderOf_dvd_natCard (⟨(y : M), Subgroup.mem_centralizer_singleton_iff.mpr hc⟩ :
       centralizer {x})
     rwa [← orderOf_coe, hyM, hcx] at this
   have := (dvd_prime (by norm_num)).mp hd
   rcases this with h | h
   · exact hp.ne_one h
   · exact hp5 h
 have hnot_card_4 : ∀ L : Subgroup M, L.Normal → Nat.card L = 4 → False := by
   intro L hLn hL4; have hpg : IsPGroup 5 (zpowers x) := IsPGroup.of_card (n := 1) (by rw [card_zpowers, hx, pow_one])
   let _act : MulAction (zpowers x) L :=
     { smul := fun g y => ⟨g.1 * y.1 * g.1⁻¹, hLn.conj_mem y.1 y.2 g.1⟩
       one_smul := fun y => Subtype.ext (by change (1 : M) * y.1 * (1 : M)⁻¹ = y.1; group)
       mul_smul := fun g₁ g₂ y => Subtype.ext (by
         change (g₁.1 * g₂.1) * y.1 * (g₁.1 * g₂.1)⁻¹ = g₁.1 * (g₂.1 * y.1 * g₂.1⁻¹) * g₁.1⁻¹
         group) }
   have hmod := hpg.card_modEq_card_fixedPoints L; rw [hL4] at hmod
   have hle : Nat.card (fixedPoints (zpowers x) L) ≤ 4 :=
     hL4 ▸ card_le_card_of_injective Subtype.val Subtype.val_injective
   have h1mem : (1 : L) ∈ fixedPoints (zpowers x) L := fun g => Subtype.ext (by
     change g.1 * (1 : M) * g.1⁻¹ = 1; group)
   have hpos : 0 < Nat.card (fixedPoints (zpowers x) L) := by
     have : Nonempty (fixedPoints (zpowers x) L) := ⟨⟨1, h1mem⟩⟩; exact Nat.card_pos
   have hfc4 : Nat.card (fixedPoints (zpowers x) L) = 4 := by
     have : 4 % 5 = Nat.card (fixedPoints (zpowers x) L) % 5 := hmod; omega
   have hnt : Nontrivial (fixedPoints (zpowers x) L) :=
     Finite.one_lt_card_iff_nontrivial.mp (by omega)
   obtain ⟨⟨y, hyfix⟩, hne⟩ := exists_ne (⟨1, h1mem⟩ : fixedPoints (zpowers x) L); have hyne : y ≠ 1 := fun h => hne (Subtype.ext h)
   have hcomm : Commute (y : M) x := by
     have h1 := congrArg Subtype.val (hyfix ⟨x, mem_zpowers x⟩); change x * (y : M) * x⁻¹ = (y : M) at h1
     calc (y : M) * x = (x * (y : M) * x⁻¹) * x := by rw [h1]
       _ = x * (y : M) := by group
   have hd1 : orderOf (y : M) ∣ 4 := by
     have := orderOf_dvd_natCard y; rwa [← orderOf_coe, hL4] at this
   have hd2 : orderOf (y : M) ∣ 5 := by
     have := orderOf_dvd_natCard (⟨(y : M), Subgroup.mem_centralizer_singleton_iff.mpr hcomm⟩ :
       centralizer {x})
     rwa [← orderOf_coe, hcx] at this
   have h1 := eq_one_of_dvd_coprimes (by norm_num) hd1 hd2; exact hyne (Subtype.ext (orderOf_eq_one_iff.mp h1))
 have : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (by omega); refine ⟨fun L hLn => ?_⟩
 by_contra! hne
 obtain ⟨hbot, htop⟩ := hne; have hLdvd : Nat.card L ∣ 60 := hM ▸ card_subgroup_dvd_card L
 have hLgt1 : 1 < Nat.card L := by
   have h1 : Nat.card L ≠ 1 := fun h => hbot (Subgroup.eq_bot_of_card_eq L h); have hpos : 0 < Nat.card L := Nat.card_pos; omega
 have hLlt60 : Nat.card L < 60 := by
   have h1 : Nat.card L ≠ 60 := fun h => htop (eq_top_of_card_eq L (by rw [h, hM])); have hle : Nat.card L ≤ 60 := le_of_dvd (by norm_num) hLdvd; omega
 by_cases h5L : 5 ∣ Nat.card L
 ·
   have hL5fac : (Nat.card L).factorization 5 = 1 := by
     have h1 := (Nat.Prime.dvd_iff_one_le_factorization (p := 5) (by norm_num)
       Nat.card_pos.ne').mp h5L
     have h2 : ¬ 5 ^ 2 ∣ Nat.card L := fun h => by
       have := h.trans hLdvd; norm_num at this
     have h3 := mt (Nat.Prime.pow_dvd_iff_le_factorization (p := 5) (k := 2) (by norm_num)
       Nat.card_pos.ne').mpr h2
     omega
   have hP_le_L : ∀ P : Sylow 5 M, (P : Subgroup M) ≤ L := by
     obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := L) 5 h5L
     have hy5 : orderOf (y : M) = 5 := by rwa [orderOf_coe]
     let P0 : Sylow 5 M := Sylow.ofCard (zpowers (y : M))
       (by rw [card_zpowers, hy5, hM5fac, pow_one])
     have hP0L : (P0 : Subgroup M) ≤ L := zpowers_le.mpr y.2; intro P; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq M P0 P; rintro _ ⟨a, ha, rfl⟩; exact hLn.conj_mem a (hP0L ha) g
   have hn5L : Nat.card (Sylow 5 L) = 6 := by
     rw [← hn5]; apply card_congr
     refine Equiv.ofBijective (fun P : Sylow 5 L => Sylow.ofCard ((P : Subgroup L).map L.subtype) (by
       rw [card_congr (((P : Subgroup L).equivMapOfInjective _ L.subtype_injective).toEquiv.symm), P.card_eq_multiplicity, hL5fac, hM5fac])) ⟨?_, ?_⟩
     · intro P Q h
       apply Sylow.ext
       have h1 : (P : Subgroup L).map L.subtype = (Q : Subgroup L).map L.subtype :=
         congrArg (fun R : Sylow 5 M => (R : Subgroup M)) h
       exact Subgroup.map_injective L.subtype_injective h1
     · intro P
       refine ⟨Sylow.ofCard ((P : Subgroup M).subgroupOf L) (by
         rw [card_congr (subgroupOfEquivOfLe (hP_le_L P)).toEquiv, P.card_eq_multiplicity, hM5fac, hL5fac]), ?_⟩
       apply Sylow.ext
       exact map_subgroupOf_eq_of_le (hP_le_L P)
   have h6dvd : 6 ∣ Nat.card L := by
     rw [← hn5L]; exact (default : Sylow 5 L).card_dvd_index.trans (Subgroup.index_dvd_card _)
   have hL30 : Nat.card L = 30 := by
     have h30 : 30 ∣ Nat.card L := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h5L h6dvd; have hle := le_of_dvd Nat.card_pos h30; omega
   have hL3fac : (Nat.card L).factorization 3 = 1 := by
     rw [hL30, show (30 : ℕ) = 3 * 10 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 10)]
   have hn3_10 : Nat.card (Sylow 3 L) ∣ 10 := by
     let P3 : Sylow 3 L := default
     have hP3c : Nat.card (P3 : Subgroup L) = 3 := by rw [P3.card_eq_multiplicity, hL3fac, pow_one]
     have hm := (normalizer (P3 : Set L)).card_mul_index
     have h3d : 3 ∣ Nat.card (normalizer (P3 : Set L)) := by
       have := card_dvd_of_le (show (P3 : Subgroup L) ≤ normalizer (P3 : Set L) from le_normalizer); rwa [hP3c] at this
     rw [hL30] at hm; rw [P3.card_eq_index_normalizer]
     obtain ⟨k, hk⟩ := h3d; rw [hk] at hm; exact ⟨k, by linarith⟩
   have hn3_mod : Nat.card (Sylow 3 L) % 3 = 1 := card_sylow_modEq_one 3 L
   have hn3_cases : Nat.card (Sylow 3 L) = 1 ∨ Nat.card (Sylow 3 L) = 10 := by
     have hle := le_of_dvd (by norm_num) hn3_10; have hpos : 0 < Nat.card (Sylow 3 L) := Nat.card_pos; interval_cases n : Nat.card (Sylow 3 L) <;> simp_all
   rcases hn3_cases with hn3_1 | hn3_10_eq
   · let P3 : Sylow 3 L := default
     have hP3n : (P3 : Subgroup L).Normal := by
       have : Subsingleton (Sylow 3 L) := (card_eq_one_iff_unique.mp hn3_1).1; exact P3.normal_of_subsingleton
     have hP3c : (P3 : Subgroup L).Characteristic := P3.characteristic_of_normal hP3n
     have hP3M : ((P3 : Subgroup L).map L.subtype).Normal :=
       normal_map_subtype_of_char L hLn P3 hP3c
     have hP3card : Nat.card ((P3 : Subgroup L).map L.subtype) = 3 := by
       rw [card_congr (((P3 : Subgroup L).equivMapOfInjective _ L.subtype_injective).toEquiv.symm), P3.card_eq_multiplicity, hL3fac, pow_one]
     exact hnot_cent_p 3 (by norm_num) (by norm_num) _ hP3M hP3card
   ·
     classical
     have := Fintype.ofFinite L; have := Fintype.ofFinite (Sylow 5 L); have := Fintype.ofFinite (Sylow 3 L)
     have hLcard : Fintype.card L = 30 := by rw [← card_eq_fintype_card, hL30]
     let A5 : Finset L := univ.filter (fun y : L => orderOf y = 5); let A3 : Finset L := univ.filter (fun y : L => orderOf y = 3)
     have hdisj : Disjoint A5 A3 := by
       rw [disjoint_left]; intro y h1 h2; simp only [A5, A3, mem_filter, mem_univ, true_and] at h1 h2; omega
     have hc5 : 6 * 4 ≤ A5.card := by
       let f : Sylow 5 L → Finset L := fun P => univ.filter (fun y : L => y ∈ (P : Subgroup L) ∧ y ≠ 1)
       have hS5 : ∀ P : Sylow 5 L, Nat.card (P : Subgroup L) = 5 := fun P => by rw [P.card_eq_multiplicity, hL5fac, pow_one]
       have hdp : Set.PairwiseDisjoint (univ : Finset (Sylow 5 L)) f := by
         intro P _ Q _ hPQ; rw [Function.onFun, disjoint_left]; intro y hyP hyQ; simp only [f, mem_filter, mem_univ, true_and] at hyP hyQ; apply hPQ; apply Sylow.ext
         have hyo : orderOf y = 5 := by
           have hd : orderOf y ∣ 5 := hS5 P ▸ (orderOf_coe (⟨y, hyP.1⟩ : P) ▸ orderOf_dvd_natCard _)
           rcases (dvd_prime (by norm_num)).mp hd with h | h
           · exact absurd (orderOf_eq_one_iff.mp h) hyP.2
           · exact h
         exact (eq_of_le_of_card_ge (zpowers_le.mpr hyP.1) (by rw [card_zpowers, hyo, hS5 P])).symm.trans
           (eq_of_le_of_card_ge (zpowers_le.mpr hyQ.1) (by rw [card_zpowers, hyo, hS5 Q]))
       have hsub : univ.biUnion f ⊆ A5 := by
         intro y hy; rw [mem_biUnion] at hy; obtain ⟨P, -, hyP⟩ := hy; simp only [f, mem_filter, mem_univ, true_and] at hyP; simp only [A5, mem_filter, mem_univ, true_and]; have hd : orderOf y ∣ 5 := hS5 P ▸ (orderOf_coe (⟨y, hyP.1⟩ : P) ▸ orderOf_dvd_natCard _)
         rcases (dvd_prime (by norm_num)).mp hd with h | h
         · exact absurd (orderOf_eq_one_iff.mp h) hyP.2
         · exact h
       have hcf : ∀ P : Sylow 5 L, (f P).card = 4 := fun P => by
         have h1 : (univ.filter (fun y : L => y ∈ (P : Subgroup L))).card = 5 := by
           rw [← Fintype.card_subtype, ← card_eq_fintype_card]; exact hS5 P
         have h2 : f P = (univ.filter (fun y : L => y ∈ (P : Subgroup L))).erase 1 := by ext y; simp [f, and_comm]
         rw [h2, card_erase_of_mem (by simp [one_mem]), h1]
       calc 6 * 4 = Fintype.card (Sylow 5 L) * 4 := by rw [← card_eq_fintype_card, hn5L]
         _ = ∑ _P : Sylow 5 L, 4 := by simp
         _ = ∑ P : Sylow 5 L, (f P).card := by congr 1; ext P; exact (hcf P).symm
         _ = (univ.biUnion f).card := (card_biUnion hdp).symm
         _ ≤ A5.card := card_le_card hsub
     have hc3 : 10 * 2 ≤ A3.card := by
       let f : Sylow 3 L → Finset L := fun P => univ.filter (fun y : L => y ∈ (P : Subgroup L) ∧ y ≠ 1)
       have hS3 : ∀ P : Sylow 3 L, Nat.card (P : Subgroup L) = 3 := fun P => by rw [P.card_eq_multiplicity, hL3fac, pow_one]
       have hdp : Set.PairwiseDisjoint (univ : Finset (Sylow 3 L)) f := by
         intro P _ Q _ hPQ; rw [Function.onFun, disjoint_left]; intro y hyP hyQ; simp only [f, mem_filter, mem_univ, true_and] at hyP hyQ; apply hPQ; apply Sylow.ext
         have hyo : orderOf y = 3 := by
           have hd : orderOf y ∣ 3 := hS3 P ▸ (orderOf_coe (⟨y, hyP.1⟩ : P) ▸ orderOf_dvd_natCard _)
           rcases (dvd_prime (by norm_num)).mp hd with h | h
           · exact absurd (orderOf_eq_one_iff.mp h) hyP.2
           · exact h
         exact (eq_of_le_of_card_ge (zpowers_le.mpr hyP.1) (by rw [card_zpowers, hyo, hS3 P])).symm.trans
           (eq_of_le_of_card_ge (zpowers_le.mpr hyQ.1) (by rw [card_zpowers, hyo, hS3 Q]))
       have hsub : univ.biUnion f ⊆ A3 := by
         intro y hy; rw [mem_biUnion] at hy; obtain ⟨P, -, hyP⟩ := hy; simp only [f, mem_filter, mem_univ, true_and] at hyP; simp only [A3, mem_filter, mem_univ, true_and]; have hd : orderOf y ∣ 3 := hS3 P ▸ (orderOf_coe (⟨y, hyP.1⟩ : P) ▸ orderOf_dvd_natCard _)
         rcases (dvd_prime (by norm_num)).mp hd with h | h
         · exact absurd (orderOf_eq_one_iff.mp h) hyP.2
         · exact h
       have hcf : ∀ P : Sylow 3 L, (f P).card = 2 := fun P => by
         have h1 : (univ.filter (fun y : L => y ∈ (P : Subgroup L))).card = 3 := by
           rw [← Fintype.card_subtype, ← card_eq_fintype_card]; exact hS3 P
         have h2 : f P = (univ.filter (fun y : L => y ∈ (P : Subgroup L))).erase 1 := by ext y; simp [f, and_comm]
         rw [h2, card_erase_of_mem (by simp [one_mem]), h1]
       calc 10 * 2 = Fintype.card (Sylow 3 L) * 2 := by rw [← card_eq_fintype_card, hn3_10_eq]
         _ = ∑ _P : Sylow 3 L, 2 := by simp
         _ = ∑ P : Sylow 3 L, (f P).card := by congr 1; ext P; exact (hcf P).symm
         _ = (univ.biUnion f).card := (card_biUnion hdp).symm
         _ ≤ A3.card := card_le_card hsub
     have hle : A5.card + A3.card ≤ Fintype.card L := by
       rw [← card_union_of_disjoint hdisj]; exact card_le_univ _
     omega
 ·
   have hL12 : Nat.card L ∣ 12 := by
     have hcop : Nat.Coprime (Nat.card L) 5 :=
       (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5L |>.symm
     exact hcop.dvd_of_dvd_mul_left (show Nat.card L ∣ 5 * 12 from hLdvd)
   have hL_cases : Nat.card L = 2 ∨ Nat.card L = 3 ∨ Nat.card L = 4 ∨ Nat.card L = 6 ∨ Nat.card L = 12 := by
     have key : ∀ n ≤ 12, 1 < n → n ∣ 12 → n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 12 := by decide
     exact key _ (le_of_dvd (by norm_num) hL12) hLgt1 hL12
   rcases hL_cases with h2 | h3 | h4 | h6 | h12
   · exact hnot_cent_p 2 (by norm_num) (by norm_num) L hLn h2
   · exact hnot_cent_p 3 (by norm_num) (by norm_num) L hLn h3
   · exact hnot_card_4 L hLn h4
   ·
     have hL3fac : (Nat.card L).factorization 3 = 1 := by
       rw [h6, show (6 : ℕ) = 3 * 2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
       simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
     let P3 : Sylow 3 L := default
     have hP3c : Nat.card (P3 : Subgroup L) = 3 := by rw [P3.card_eq_multiplicity, hL3fac, pow_one]
     have hn3_2 : Nat.card (Sylow 3 L) ∣ 2 := by
       have hm := (normalizer (P3 : Set L)).card_mul_index
       have h3d : 3 ∣ Nat.card (normalizer (P3 : Set L)) := by
         have := card_dvd_of_le (show (P3 : Subgroup L) ≤ normalizer (P3 : Set L) from le_normalizer); rwa [hP3c] at this
       rw [h6] at hm; rw [P3.card_eq_index_normalizer]
       obtain ⟨k, hk⟩ := h3d; rw [hk] at hm; exact ⟨k, by linarith⟩
     have hn3_1 : Nat.card (Sylow 3 L) = 1 := by
       have hmod : Nat.card (Sylow 3 L) % 3 = 1 := card_sylow_modEq_one 3 L; have hle := le_of_dvd (by norm_num) hn3_2; have hpos : 0 < Nat.card (Sylow 3 L) := Nat.card_pos; omega
     have hP3n : (P3 : Subgroup L).Normal := by
       have : Subsingleton (Sylow 3 L) := (card_eq_one_iff_unique.mp hn3_1).1; exact P3.normal_of_subsingleton
     have hP3ch : (P3 : Subgroup L).Characteristic := P3.characteristic_of_normal hP3n
     have hP3M : ((P3 : Subgroup L).map L.subtype).Normal :=
       normal_map_subtype_of_char L hLn P3 hP3ch
     have hP3card : Nat.card ((P3 : Subgroup L).map L.subtype) = 3 := by
       rw [card_congr (((P3 : Subgroup L).equivMapOfInjective _ L.subtype_injective).toEquiv.symm), hP3c]
     exact hnot_cent_p 3 (by norm_num) (by norm_num) _ hP3M hP3card
   · obtain ⟨P, hPc, hPcard⟩ := exists_char_sylow_of_card_12 h12
     have hPM : (P.map L.subtype).Normal := normal_map_subtype_of_char L hLn P hPc
     have hcard : Nat.card (P.map L.subtype) = Nat.card P :=
       card_congr ((P.equivMapOfInjective _ L.subtype_injective).toEquiv.symm)
     rcases hPcard with h3 | h4
     · exact hnot_cent_p 3 (by norm_num) (by norm_num) _ hPM (hcard.trans h3)
     · exact hnot_card_4 _ hPM (hcard.trans h4)
theorem card_units_int : Nat.card ℤˣ = 2 := by
 have e : ℤˣ ≃ Bool :=
   { toFun := fun u => u == 1
     invFun := fun b => if b then 1 else -1
     left_inv := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
     right_inv := fun b => by cases b <;> decide }
 rw [card_congr e, card_eq_fintype_card, Fintype.card_bool]
theorem isMulCommutative_of_card_prime_sq {H : Type*} [Group H] [Finite H] {p : ℕ}
   [Fact p.Prime] (hH : Nat.card H = p ^ 2) : IsMulCommutative H := by
 have hp : p.Prime := Fact.out; have hpg : IsPGroup p H := IsPGroup.of_card hH
 have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by
   rw [hH]; exact one_lt_pow₀ hp.one_lt (by norm_num))
 have hz_nt : Nontrivial (center H) := hpg.center_nontrivial; have hz_gt1 : 1 < Nat.card (center H) := Finite.one_lt_card_iff_nontrivial.mpr hz_nt; have hz_dvd : Nat.card (center H) ∣ p ^ 2 := hH ▸ card_subgroup_dvd_card (center H)
 rcases (Nat.dvd_prime_pow hp).mp hz_dvd with ⟨k, hk2, hk⟩
 have hkq : k = 1 ∨ k = 2 := by
   have : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; omega
   omega
 rcases hkq with rfl | rfl
 ·
   have hq_card : Nat.card (H ⧸ center H) = p := by
     have hm := (center H).card_mul_index; change Nat.card (center H) * Nat.card (H ⧸ center H) = Nat.card H at hm; rw [hk, pow_one, hH, sq] at hm; exact Nat.eq_of_mul_eq_mul_left hp.pos hm
   have hcyc : IsCyclic (H ⧸ center H) := isCyclic_of_prime_card hq_card
   exact MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
     (mk' (center H)) (by rw [ker_mk'])
 ·
   have htop : center H = ⊤ := eq_top_of_card_eq _ (by rw [hk, hH]); exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (htop ▸ mem_top b) a⟩⟩
theorem sylow2_card_five_of_simple_60 {M : Type*} [Group M] [Finite M] [IsSimpleGroup M]
   (hM : Nat.card M = 60) : Nat.card (Sylow 2 M) = 5 := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
 have hM2fac : (Nat.card M).factorization 2 = 2 := by
   rw [hM, show (60 : ℕ) = 2 ^ 2 * 15 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 15)]
 let P2M : Sylow 2 M := default
 have hP2c : Nat.card (P2M : Subgroup M) = 4 := by rw [P2M.card_eq_multiplicity, hM2fac]; norm_num
 have hn2_15 : Nat.card (Sylow 2 M) ∣ 15 := by
   have hm := (normalizer (P2M : Set M)).card_mul_index
   have h4d : 4 ∣ Nat.card (normalizer (P2M : Set M)) := by
     have := card_dvd_of_le (show (P2M : Subgroup M) ≤ normalizer (P2M : Set M) from le_normalizer); rwa [hP2c] at this
   rw [hM] at hm; rw [P2M.card_eq_index_normalizer]
   obtain ⟨k, hk⟩ := h4d; rw [hk] at hm; exact ⟨k, by linarith⟩
 have hn2_cases : Nat.card (Sylow 2 M) = 1 ∨ Nat.card (Sylow 2 M) = 3 ∨ Nat.card (Sylow 2 M) = 5 ∨ Nat.card (Sylow 2 M) = 15 := by
   have key : ∀ n ≤ 15, 0 < n → n ∣ 15 → n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by decide
   exact key _ (le_of_dvd (by norm_num) hn2_15) Nat.card_pos hn2_15
 rcases hn2_cases with h1 | h3 | h5 | h15
 · exfalso
   have hP2n : (P2M : Subgroup M).Normal := by
     have : Subsingleton (Sylow 2 M) := (card_eq_one_iff_unique.mp h1).1; exact P2M.normal_of_subsingleton
   rcases hP2n.eq_bot_or_eq_top with hb | ht2
   · rw [hb, Subgroup.card_bot] at hP2c; omega
   · rw [ht2, card_top, hM] at hP2c; omega
 · exfalso
   have hnt : normalizer (P2M : Set M) ≠ ⊤ := by
     intro h; have hi := P2M.card_eq_index_normalizer; rw [h, Subgroup.index_top] at hi; omega
   have hle := card_le_card_of_injective _ (perm_injective (normalizer (P2M : Set M)) hnt); rw [card_perm, hM] at hle
   have hidx : Nat.card (M ⧸ normalizer (P2M : Set M)) = 3 := by
     change (normalizer (P2M : Set M)).index = 3; rwa [← P2M.card_eq_index_normalizer]
   rw [hidx] at hle; norm_num at hle
 · exact h5
 · exfalso
   have hnorm4 : Nat.card (normalizer (P2M : Set M)) = 4 := by
     have hm := (normalizer (P2M : Set M)).card_mul_index; rw [← P2M.card_eq_index_normalizer, h15, hM] at hm; omega
   have hnorm_eq : normalizer (P2M : Set M) = (P2M : Subgroup M) :=
     (eq_of_le_of_card_ge
       (show (P2M : Subgroup M) ≤ normalizer (P2M : Set M) from le_normalizer)
       (by rw [hnorm4, hP2c])).symm
   have hP2_comm : IsMulCommutative (P2M : Subgroup M) :=
     isMulCommutative_of_card_prime_sq (p := 2) (by rw [hP2c]; norm_num)
   have hNC : normalizer (P2M : Set M) ≤ centralizer (P2M : Set M) := by
     rw [hnorm_eq]; intro a ha b hb; exact congrArg Subtype.val (hP2_comm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
   have hc := MonoidHom.ker_transferSylow_isComplement' P2M hNC
   rcases (inferInstance : (MonoidHom.transferSylow P2M hNC).ker.Normal).eq_bot_or_eq_top
     with hb | ht2
   · rw [hb, Subgroup.isComplement'_bot_left] at hc
     rw [hc, card_top, hM] at hP2c; omega
   · rw [ht2, Subgroup.isComplement'_top_left] at hc
     rw [hc, Subgroup.card_bot] at hP2c; omega
theorem iso_S5_of_card_120 {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = 120)
   (M : Subgroup Q) [hMnorm : M.Normal] [IsSimpleGroup M] (hM : Nat.card M = 60)
   (sq : Q) (_hsq : orderOf sq = 5) (hCsq : Nat.card (centralizer {sq}) = 5) :
   Nonempty (Q ≃* Perm (Fin 5)) := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have hn2M5 : Nat.card (Sylow 2 M) = 5 := sylow2_card_five_of_simple_60 hM
 let conjAut : Q →* MulAut M :=
   { toFun := fun q =>
       { toFun := fun m => ⟨q * m.1 * q⁻¹, hMnorm.conj_mem m.1 m.2 q⟩
         invFun := fun m => ⟨q⁻¹ * m.1 * q, by
           simpa using hMnorm.conj_mem m.1 m.2 q⁻¹⟩
         left_inv := fun m => Subtype.ext (by group)
         right_inv := fun m => Subtype.ext (by group)
         map_mul' := fun a b => Subtype.ext (by push_cast; group) }
     map_one' := by ext ⟨m, _⟩; simp
     map_mul' := fun q₁ q₂ => by ext ⟨m, _⟩; change q₁ * q₂ * m * (q₁ * q₂)⁻¹ = q₁ * (q₂ * m * q₂⁻¹) * q₁⁻¹; group }
 let conjSylow : Q → Sylow 2 M → Sylow 2 M := fun q P =>
   Sylow.ofCard ((P : Subgroup M).map (conjAut q).toMonoidHom) (by
     rw [card_congr (((P : Subgroup M).equivMapOfInjective _ (conjAut q).injective).toEquiv.symm), P.card_eq_multiplicity])
 have hconj_one : ∀ P : Sylow 2 M, conjSylow 1 P = P := fun P => by
   apply Sylow.ext; ext m
   simp [conjSylow, conjAut, mem_map]
 have hconj_mul : ∀ q₁ q₂ : Q, ∀ P : Sylow 2 M, conjSylow (q₁ * q₂) P = conjSylow q₁ (conjSylow q₂ P) :=
   fun q₁ q₂ P => by
     apply Sylow.ext; ext m
     simp only [conjSylow, Sylow.coe_ofCard, mem_map, coe_toMonoidHom, map_mul, MulAut.mul_apply]; constructor
     · rintro ⟨a, ha, rfl⟩; exact ⟨conjAut q₂ a, ⟨a, ha, rfl⟩, rfl⟩
     · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
 let ψ : Q →* Perm (Sylow 2 M) :=
   { toFun := fun q =>
       { toFun := conjSylow q
         invFun := conjSylow q⁻¹
         left_inv := fun P => by rw [← hconj_mul, inv_mul_cancel, hconj_one]
         right_inv := fun P => by rw [← hconj_mul, mul_inv_cancel, hconj_one] }
     map_one' := Equiv.ext hconj_one
     map_mul' := fun q₁ q₂ => Equiv.ext (hconj_mul q₁ q₂) }
 have hψ_inj : Injective ψ := by
   rw [← ker_eq_bot_iff]
   have hinf : (ψ.ker ⊓ M : Subgroup Q) = ⊥ := by
     let L : Subgroup M := ψ.ker.subgroupOf M; have hLn : L.Normal := Subgroup.normal_subgroupOf
     rcases hLn.eq_bot_or_eq_top with hb | ht2
     · rw [eq_bot_iff]
       intro q ⟨hq1, hq2⟩; have : (⟨q, hq2⟩ : M) ∈ L := hq1; rw [hb, mem_bot] at this; exact mem_bot.mpr (congrArg Subtype.val this)
     · exfalso
       have hsub : Subsingleton (Sylow 2 M) := ⟨fun P₁ P₂ => by
         obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq M P₁ P₂
         have hm : (m : Q) ∈ ψ.ker := by
           have : m ∈ L := ht2 ▸ mem_top m; exact this
         have hact : conjSylow (m : Q) P₁ = P₁ := DFunLike.congr_fun (mem_ker.mp hm) P₁
         have heq : conjSylow (m : Q) P₁ = m • P₁ := by
           apply Sylow.ext; ext x
           simp only [conjSylow, Sylow.coe_ofCard, mem_map, coe_toMonoidHom]; constructor
           · rintro ⟨a, ha, rfl⟩
             exact ⟨a, ha, rfl⟩
           · rintro ⟨a, ha, rfl⟩
             exact ⟨a, ha, rfl⟩
         exact (heq.symm.trans hact).symm⟩
       have := card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩; omega
   have hker_le2 : Nat.card ψ.ker ∣ 2 := by
     let fK : ψ.ker →* Q ⧸ M := (mk' M).comp ψ.ker.subtype
     have hfK_inj : Injective fK := by
       rw [← ker_eq_bot_iff, eq_bot_iff]; intro ⟨q, hq⟩ hkq; simp only [fK, mem_ker, MonoidHom.comp_apply, coe_subtype, QuotientGroup.mk'_apply] at hkq; have hmem : q ∈ ψ.ker ⊓ M := ⟨hq, (QuotientGroup.eq_one_iff q).mp hkq⟩; rw [hinf, mem_bot] at hmem; exact mem_bot.mpr (Subtype.ext hmem)
     have hd := Subgroup.card_dvd_of_injective fK hfK_inj
     have hQM2 : Nat.card (Q ⧸ M) = 2 := by
       have hm := M.card_mul_index; rw [hM, hQ] at hm; change M.index = 2; omega
     rwa [hQM2] at hd
   rcases (dvd_prime (by norm_num)).mp hker_le2 with h1 | h2
   · exact Subgroup.eq_bot_of_card_eq _ h1
   · exfalso
     obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := ψ.ker) 2 (by rw [h2])
     have hz2 : orderOf (z : Q) = 2 := by rwa [orderOf_coe]
     have hcomm : Commute (z : Q) sq := by
       have hkn : ψ.ker.Normal := inferInstance; have hconj : sq * (z : Q) * sq⁻¹ ∈ ψ.ker := hkn.conj_mem z.1 z.2 sq
       have hne1 : sq * (z : Q) * sq⁻¹ ≠ 1 := by
         intro h
         have : (z : Q) = 1 := by
           calc (z : Q) = sq⁻¹ * (sq * (z : Q) * sq⁻¹) * sq := by group
             _ = 1 := by rw [h]; group
         rw [this, orderOf_one] at hz2; omega
       have heq : (⟨sq * (z : Q) * sq⁻¹, hconj⟩ : ψ.ker) = z := by
         have htop : zpowers z = ⊤ := eq_top_of_card_eq _ (by rw [card_zpowers, hz, h2])
         obtain ⟨k, hk⟩ := (htop ▸ mem_top (⟨sq * (z : Q) * sq⁻¹, hconj⟩ : ψ.ker) :
           _ ∈ zpowers z)
         dsimp only at hk
         have hz2' : z ^ (2 : ℤ) = 1 := by exact_mod_cast (hz ▸ pow_orderOf_eq_one z)
         have hmod : z ^ (k % 2) = z ^ k := by
           have hk_eq : k = 2 * (k / 2) + k % 2 := by omega
           conv_rhs => rw [hk_eq]
           rw [zpow_add, zpow_mul, hz2', one_zpow, one_mul]
         rw [← hk, ← hmod]
         have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
         rcases hcases with h0 | h1'
         · exfalso
           rw [h0, zpow_zero] at hmod; exact hne1 (congrArg Subtype.val (hk.symm.trans hmod.symm))
         · rw [h1', zpow_one]
       have hval := congrArg Subtype.val heq; change sq * (z : Q) * sq⁻¹ = (z : Q) at hval
       calc (z : Q) * sq = (sq * (z : Q) * sq⁻¹) * sq := by rw [hval]
         _ = sq * (z : Q) := by group
     have hd : 2 ∣ 5 := by
       have := orderOf_dvd_natCard (⟨(z : Q), Subgroup.mem_centralizer_singleton_iff.mpr hcomm⟩ :
         centralizer {sq})
       rwa [← orderOf_coe, hz2, hCsq] at this
     norm_num at hd
 have e5 : Sylow 2 M ≃ Fin 5 := Finite.equivFinOfCardEq hn2M5; let ψ5 : Q →* Perm (Fin 5) := e5.permCongrHom.toMonoidHom.comp ψ; have hψ5_inj : Injective ψ5 := e5.permCongrHom.injective.comp hψ_inj
 have hψ5_bij : Bijective ψ5 :=
   (Nat.bijective_iff_injective_and_card ψ5).mpr ⟨hψ5_inj, by
     rw [hQ, card_perm, Nat.card_fin]; decide⟩
 exact ⟨MulEquiv.ofBijective ψ5 hψ5_bij⟩
theorem eq_of_normal_sylow {A : Type*} [Group A] [Finite A] {p : ℕ} [Fact p.Prime]
   (P Q : Sylow p A) (hPn : (P : Subgroup A).Normal) : Q = P := by
 obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq A P Q; apply Sylow.ext; ext x
 constructor
 · rintro ⟨a, ha, rfl⟩; exact hPn.conj_mem a ha g
 · intro hx
   refine ⟨g⁻¹ * x * g, show g⁻¹ * x * g ∈ (P : Subgroup A) from by
     simpa using hPn.conj_mem x hx g⁻¹, ?_⟩
   change g * (g⁻¹ * x * g) * g⁻¹ = x; group
theorem quot_N_iso_S5 [IsSimpleGroup G] (hG : Nat.card G = 20160) (s t : G)
   (hs : orderOf s = 5) (hcs : Nat.card (centralizer {s}) = 15) (ht : orderOf t = 3)
   (htc : t ∈ centralizer {s})
   (hle : normalizer (zpowers s : Set G) ≤ normalizer (zpowers t : Set G))
   (hN360 : Nat.card (normalizer (zpowers t : Set G)) = 360) :
   let N := normalizer (zpowers t : Set G); let T : Subgroup N := (zpowers t).subgroupOf N; haveI : T.Normal := ⟨fun ⟨x, _⟩ hx ⟨_, hg⟩ => (mem_normalizer_iff.mp hg x).mp hx⟩
   Nonempty ((N ⧸ T) ≃* Perm (Fin 5)) := by
 intro N T; classical
 have := Fintype.ofFinite (Sylow 5 N); have hTnorm : T.Normal := inferInstance; have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; obtain ⟨hns60, _⟩ := norm_s_card hG s hs hcs
 have hT3 : Nat.card T = 3 := by
   rw [card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv, card_zpowers, ht]
 let Q := N ⧸ T
 have hQ120 : Nat.card Q = 120 := by
   have hm := T.card_mul_index; rw [hT3, hN360] at hm; change T.index = 120; omega
 have hN5fac : (Nat.card N).factorization 5 = 1 := by
   rw [hN360, show (360 : ℕ) = 5 * 72 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 72)]
 have hsN : s ∈ N := hle (le_normalizer (mem_zpowers s))
 let P5N : Sylow 5 N := Sylow.ofCard ((zpowers s).subgroupOf N) (by
   rw [card_congr (subgroupOfEquivOfLe (zpowers_le.mpr hsN)).toEquiv, card_zpowers, hs, hN5fac, pow_one])
 have hnormN : normalizer (P5N : Set N) = (normalizer (zpowers s : Set G)).subgroupOf N := by
   ext ⟨g, hg⟩
   simp only [mem_normalizer_iff, mem_subgroupOf]; constructor
   · intro h x
     constructor
     · intro hx; exact (h ⟨x, hle (le_normalizer hx)⟩).mp hx
     · intro hx
       have hx' : g * x * g⁻¹ ∈ N := hle (le_normalizer hx)
       have hxN : x ∈ N := by
         have := mul_mem (mul_mem (inv_mem hg) hx') hg; simpa [mul_assoc] using this
       exact (h ⟨x, hxN⟩).mpr hx
   · intro h ⟨x, hx⟩; exact h x
 have hnorm60 : Nat.card (normalizer (P5N : Set N)) = 60 := by
   rw [hnormN]; exact (card_congr (subgroupOfEquivOfLe hle).toEquiv).trans hns60
 have hn5N6 : Nat.card (Sylow 5 N) = 6 := by
   rw [P5N.card_eq_index_normalizer]; have hm := (normalizer (P5N : Set N)).card_mul_index; rw [hnorm60, hN360] at hm; omega
 let act := MulAction.toPermHom N (Sylow 5 N)
 have hT_le_ker : T ≤ act.ker := by
   intro g hg; rw [mem_ker]; ext1 P
   obtain ⟨u, rfl⟩ := MulAction.exists_smul_eq N P5N P
   have hg' : u⁻¹ * g * u ∈ T := by simpa using hTnorm.conj_mem g hg u⁻¹
   have hfixP5 : ∀ x ∈ T, x • P5N = P5N := by
     intro x hx; rw [Sylow.smul_eq_iff_mem_normalizer, hnormN, mem_subgroupOf]; have hxC : (x : G) ∈ centralizer {s} := (zpowers_le.mpr htc) hx; exact centralizer_le_normalizer _ (centralizer_zpowers_eq s ▸ hxC)
   calc g • (u • P5N) = u • ((u⁻¹ * g * u) • P5N) := by rw [smul_smul, smul_smul]; group
     _ = u • P5N := by rw [hfixP5 _ hg']
 have hker_eq_T : act.ker = T := by
   have hker_le_norm : act.ker ≤ normalizer (P5N : Set N) := by
     intro g hg; rw [← Sylow.smul_eq_iff_mem_normalizer]; exact DFunLike.congr_fun (mem_ker.mp hg) P5N
   have h5fac60 : (Nat.card (normalizer (P5N : Set N))).factorization 5 = 1 := by
     rw [hnorm60, show (60 : ℕ) = 5 * 12 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 12)]
   have hP5_norm : (P5N : Subgroup N) ≤ normalizer (P5N : Set N) := le_normalizer
   have hP5n_in : ((P5N : Subgroup N).subgroupOf (normalizer (P5N : Set N))).Normal :=
     Subgroup.normal_in_normalizer
   let S1 : Sylow 5 (normalizer (P5N : Set N)) :=
     Sylow.ofCard ((P5N : Subgroup N).subgroupOf _) (by
       rw [card_congr (subgroupOfEquivOfLe hP5_norm).toEquiv, P5N.card_eq_multiplicity, hN5fac, h5fac60])
   have hnot5 : ¬ 5 ∣ Nat.card act.ker := by
     intro h5
     have hP5_le_ker : (P5N : Subgroup N) ≤ act.ker := by
       obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := act.ker) 5 h5; have hyN : y.1 ∈ normalizer (P5N : Set N) := hker_le_norm y.2
       let S2 : Sylow 5 (normalizer (P5N : Set N)) :=
         Sylow.ofCard ((zpowers y.1).subgroupOf _) (by
           rw [card_congr (subgroupOfEquivOfLe (zpowers_le.mpr hyN)).toEquiv, card_zpowers, orderOf_coe, hy, h5fac60, pow_one])
       have hS21 : S2 = S1 := eq_of_normal_sylow S1 S2 hP5n_in; intro z hz; have : (⟨z, hP5_norm hz⟩ : normalizer (P5N : Set N)) ∈ (S2 : Subgroup _) := hS21.symm ▸ hz; exact zpowers_le.mpr y.2 this
     have hkn : act.ker.Normal := inferInstance
     have hsub : Subsingleton (Sylow 5 N) := ⟨fun P₁ P₂ => by
       obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N P5N P₁; obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq N P5N P₂
       have heq_P5 : ∀ u : N, u • P5N = P5N := fun u => by
         have hu_le : ((u • P5N : Sylow 5 N) : Subgroup N) ≤ normalizer (P5N : Set N) := by
           rintro _ ⟨a, ha, rfl⟩; exact hker_le_norm (hkn.conj_mem a (hP5_le_ker ha) u)
         let S2 : Sylow 5 (normalizer (P5N : Set N)) :=
           Sylow.ofCard (((u • P5N : Sylow 5 N) : Subgroup N).subgroupOf _) (by
             rw [card_congr (subgroupOfEquivOfLe hu_le).toEquiv, (u • P5N).card_eq_multiplicity, hN5fac, h5fac60])
         have hS21 : S2 = S1 := eq_of_normal_sylow S1 S2 hP5n_in; apply Sylow.ext; ext z
         constructor
         · intro hz
           have : (⟨z, hu_le hz⟩ : normalizer (P5N : Set N)) ∈ (S1 : Subgroup _) := hS21 ▸ hz; exact this
         · intro hz
           have : (⟨z, hP5_norm hz⟩ : normalizer (P5N : Set N)) ∈ (S2 : Subgroup _) := hS21.symm ▸ hz; exact this
       rw [heq_P5 g, heq_P5 h]⟩
     have := card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩; omega
   have hdisj : act.ker ⊓ (P5N : Subgroup N) = ⊥ := by
     apply Subgroup.eq_bot_of_card_eq
     have hP5c : Nat.card (P5N : Subgroup N) = 5 := by rw [P5N.card_eq_multiplicity, hN5fac, pow_one]
     have d1 : Nat.card ((act.ker ⊓ (P5N : Subgroup N) : Subgroup N)) ∣ 5 := by
       have := card_dvd_of_le (show act.ker ⊓ (P5N : Subgroup N) ≤ P5N from inf_le_right); rwa [hP5c] at this
     have d2 : Nat.card ((act.ker ⊓ (P5N : Subgroup N) : Subgroup N)) ∣ Nat.card act.ker :=
       card_dvd_of_le inf_le_left
     rcases (dvd_prime (by norm_num)).mp d1 with h | h
     · exact h
     · exact absurd (by rwa [h] at d2) hnot5
   have hkn : act.ker.Normal := inferInstance
   have hker_le_C : act.ker ≤ (centralizer {s}).subgroupOf N := by
     intro g hg; have hsP : (⟨s, hsN⟩ : N) ∈ (P5N : Subgroup N) := mem_zpowers s
     have hcomm1 : g * ⟨s, hsN⟩ * g⁻¹ * ⟨s, hsN⟩⁻¹ ∈ act.ker ⊓ (P5N : Subgroup N) := by
       refine ⟨?_, ?_⟩
       · have h1 : g * (⟨s, hsN⟩ * g⁻¹ * ⟨s, hsN⟩⁻¹) ∈ act.ker :=
           mul_mem hg (hkn.conj_mem g⁻¹ (inv_mem hg) ⟨s, hsN⟩)
         simpa [mul_assoc] using h1
       · have hconjP : g * ⟨s, hsN⟩ * g⁻¹ ∈ (P5N : Subgroup N) :=
           (mem_normalizer_iff.mp (hker_le_norm hg) ⟨s, hsN⟩).mp hsP
         exact (P5N : Subgroup N).mul_mem hconjP ((P5N : Subgroup N).inv_mem hsP)
     rw [hdisj, mem_bot] at hcomm1; have hval := congrArg Subtype.val hcomm1; change (g : G) * s * (g : G)⁻¹ * s⁻¹ = 1 at hval; apply Subgroup.mem_centralizer_singleton_iff.mpr
     calc (g : G) * s = ((g : G) * s * (g : G)⁻¹ * s⁻¹) * s * (g : G) := by group
       _ = s * (g : G) := by rw [hval]; group
   symm
   apply eq_of_le_of_card_ge hT_le_ker
   have hC15 : Nat.card ((centralizer {s}).subgroupOf N) = 15 := by
     have hleC : centralizer {s} ≤ N :=
       (centralizer_zpowers_eq s ▸ centralizer_le_normalizer _).trans hle
     exact (card_congr (subgroupOfEquivOfLe hleC).toEquiv).trans hcs
   have hd15 : Nat.card act.ker ∣ 15 := hC15 ▸ card_dvd_of_le hker_le_C
   have hd3 : Nat.card act.ker ∣ 3 := by
     have hcop : Nat.Coprime (Nat.card act.ker) 5 :=
       (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot5 |>.symm
     exact hcop.dvd_of_dvd_mul_left (show Nat.card act.ker ∣ 5 * 3 from by simpa using hd15)
   rw [hT3]; exact le_of_dvd (by norm_num) hd3
 let φ : Q →* Perm (Sylow 5 N) := QuotientGroup.lift T act (fun g hg => hT_le_ker hg)
 have hφ_inj : Injective φ := by
   rw [← ker_eq_bot_iff, eq_bot_iff]; intro q hq
   induction q using QuotientGroup.induction_on with | H g =>
   have hg : g ∈ act.ker := hq; rw [hker_eq_T] at hg; exact mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)
 let sgn : Q →* ℤˣ := Perm.sign.comp φ
 have hsgn_surj : ∃ q : Q, sgn q = -1 := by
   obtain ⟨a, haN, ha4⟩ := exists_elem_order4 s hs hcs hns60; let a' : N := ⟨a, hle haN⟩; let aq : Q := mk' T a'; refine ⟨aq, ?_⟩
   have haq4 : orderOf aq = 4 := by
     have ha'4 : orderOf a' = 4 := by rwa [← orderOf_coe]
     have hd : orderOf aq ∣ 4 := ha'4 ▸ orderOf_map_dvd (mk' T) a'
     have h2 : aq ^ 2 ≠ 1 := by
       intro h; have hmem : a' ^ 2 ∈ T := (QuotientGroup.eq_one_iff _).mp (by simpa [aq] using h)
       have hord1 : orderOf (a' ^ 2) = 2 := by rw [orderOf_pow, ha'4]; norm_num
       have hord2 : orderOf (a' ^ 2) ∣ 3 := by
         have := orderOf_dvd_natCard (⟨a' ^ 2, hmem⟩ : T); rwa [← orderOf_coe, hT3] at this
       rw [hord1] at hord2; norm_num at hord2
     have hle4 := le_of_dvd (by norm_num) hd; have hpos : 0 < orderOf aq := orderOf_pos aq; interval_cases o : orderOf aq
     · exact absurd (by rw [show aq ^ 2 = (aq ^ 1) ^ 2 by group, ← o, pow_orderOf_eq_one, one_pow]) h2
     · exact absurd (o ▸ pow_orderOf_eq_one aq) h2
     · omega
     · rfl
   have e6 : Sylow 5 N ≃ Fin 6 := Finite.equivFinOfCardEq hn5N6; let σ : Perm (Fin 6) := e6.permCongrHom (φ aq)
   have hσ4 : σ ^ 4 = 1 := by
     rw [← map_pow, ← map_pow, ← haq4, pow_orderOf_eq_one, map_one, map_one]
   have hσ2 : σ ^ 2 ≠ 1 := by
     intro h
     have h1 : φ (aq ^ 2) = 1 := by
       apply e6.permCongrHom.injective
       rw [map_one, map_pow, map_pow]; exact h
     have h2 : aq ^ 2 = 1 := hφ_inj (h1.trans (map_one φ).symm); have hd : orderOf aq ∣ 2 := orderOf_dvd_of_pow_eq_one h2; rw [haq4] at hd; norm_num at hd
   have hfix : ∃ x : Fin 6, σ x = x := by
     refine ⟨e6 P5N, ?_⟩
     change e6 ((φ aq) (e6.symm (e6 P5N))) = e6 P5N; rw [e6.symm_apply_apply]; congr 1
     change a' • P5N = P5N; rw [Sylow.smul_eq_iff_mem_normalizer, hnormN]; exact haN
   have hsgnσ := perm6_order4_fix_sign σ hσ4 hσ2 hfix; change Perm.sign (φ aq) = -1; rwa [← sign_permCongr e6 (φ aq)]
 let M : Subgroup Q := sgn.ker; have hMnorm : M.Normal := inferInstance
 have hM60 : Nat.card M = 60 := by
   have hsurj : Surjective sgn := by
     intro u
     rcases Int.units_eq_one_or u with rfl | rfl
     · exact ⟨1, map_one sgn⟩
     · exact hsgn_surj
   have hrange : sgn.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj; have hq := card_congr (QuotientGroup.quotientKerEquivRange sgn).toEquiv; rw [hrange, card_top, card_units_int] at hq; have hm := M.card_mul_index; change Nat.card M * Nat.card (Q ⧸ M) = Nat.card Q at hm; rw [hq, hQ120] at hm; omega
 let sq : Q := mk' T ⟨s, hsN⟩
 have hsq5 : orderOf sq = 5 := by
   have hsN5 : orderOf (⟨s, hsN⟩ : N) = 5 := by rw [← orderOf_coe]; exact hs
   have hd : orderOf sq ∣ 5 := hsN5 ▸ orderOf_map_dvd (mk' T) ⟨s, hsN⟩
   rcases (dvd_prime (by norm_num)).mp hd with h1 | h1
   · exfalso
     have hmem : (⟨s, hsN⟩ : N) ∈ T := (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp h1)
     have hd3 : orderOf s ∣ 3 := by
       have := orderOf_dvd_natCard (⟨⟨s, hsN⟩, hmem⟩ : T); rwa [← orderOf_coe, ← orderOf_coe, hT3] at this
     rw [hs] at hd3; norm_num at hd3
   · exact h1
 have hsqM : sq ∈ M := by
   have h1 : orderOf (sgn sq) ∣ 5 := hsq5 ▸ orderOf_map_dvd sgn sq
   have h2 : orderOf (sgn sq) ∣ 2 := by
     have := orderOf_dvd_natCard (sgn sq); rwa [card_units_int] at this
   exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) h1 h2)
 have hCsq5 : Nat.card (centralizer {sq}) = 5 := by
   have hleC : centralizer {s} ≤ N :=
     (centralizer_zpowers_eq s ▸ centralizer_le_normalizer _).trans hle
   have hmap_eq : centralizer {sq} = ((centralizer {s}).subgroupOf N).map (mk' T) := by
     ext q
     induction q using QuotientGroup.induction_on with | H g =>
     simp only [Subgroup.mem_centralizer_singleton_iff, mem_map, mem_subgroupOf]; constructor
     · intro hcomm
       have h1 : mk' T (g * ⟨s, hsN⟩ * g⁻¹ * ⟨s, hsN⟩⁻¹) = 1 := by
         rw [map_mul, map_mul, map_mul, map_inv, map_inv]; change QuotientGroup.mk g * sq * (QuotientGroup.mk g)⁻¹ * sq⁻¹ = 1; rw [hcomm]; group
       have hmemT : g * ⟨s, hsN⟩ * g⁻¹ * ⟨s, hsN⟩⁻¹ ∈ T := (QuotientGroup.eq_one_iff _).mp h1; obtain ⟨k, hk⟩ := hmemT; have hval : (g : G) * s * (g : G)⁻¹ * s⁻¹ = t ^ k := hk.symm
       have hgsg : (g : G) * s * (g : G)⁻¹ = t ^ k * s := by
         calc (g : G) * s * (g : G)⁻¹ = ((g : G) * s * (g : G)⁻¹ * s⁻¹) * s := by group
           _ = t ^ k * s := by rw [hval]
       have hctk : Commute (t ^ k) s :=
         (show Commute t s from Subgroup.mem_centralizer_singleton_iff.mp htc).zpow_left k
       have h5 : (t ^ k * s) ^ 5 = 1 := by
         rw [← hgsg, conj_pow, ← hs, pow_orderOf_eq_one]; group
       rw [hctk.mul_pow, ← hs, pow_orderOf_eq_one, mul_one, hs] at h5
       have h3 : (t ^ k) ^ 3 = 1 := by
         rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht, pow_orderOf_eq_one, one_zpow]
       have htk1 : t ^ k = 1 := by
         have d1 : orderOf (t ^ k) ∣ 5 := orderOf_dvd_of_pow_eq_one h5; have d2 : orderOf (t ^ k) ∣ 3 := orderOf_dvd_of_pow_eq_one h3; exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) d1 d2)
       rw [htk1, one_mul] at hgsg; refine ⟨g, ?_, rfl⟩
       calc (g : G) * s = ((g : G) * s * (g : G)⁻¹) * (g : G) := by group
         _ = s * (g : G) := by rw [hgsg]
     · rintro ⟨g', hg', hqeq⟩
       rw [← hqeq]; change mk' T g' * sq = sq * mk' T g'; rw [← map_mul, ← map_mul]; congr 1; apply Subtype.ext
       exact hg'
   rw [hmap_eq]; let CN := (centralizer {s}).subgroupOf N
   have hCN15 : Nat.card CN = 15 :=
     (card_congr (subgroupOfEquivOfLe hleC).toEquiv).trans hcs
   have hTleCN : T ≤ CN := fun x hx => (zpowers_le.mpr htc) hx; let TCN : Subgroup CN := T.subgroupOf CN; have hTCNnorm : TCN.Normal := Subgroup.normal_subgroupOf
   let fC : CN →* CN.map (mk' T) :=
     ((mk' T).comp CN.subtype).codRestrict _ (fun ⟨x, hx⟩ => ⟨x, hx, rfl⟩)
   let ψC : CN ⧸ TCN →* CN.map (mk' T) :=
     QuotientGroup.lift TCN fC (fun ⟨x, _⟩ hx => Subtype.ext (by
       change mk' T x = 1; rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hx))
   have hψC_bij : Bijective ψC := by
     constructor
     · intro a b hab
       induction a using QuotientGroup.induction_on with | H a =>
       induction b using QuotientGroup.induction_on with | H b =>
       apply QuotientGroup.eq.mpr
       have : mk' T (a.1⁻¹ * b.1) = 1 := by
         rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val hab
       exact (QuotientGroup.eq_one_iff (a.1⁻¹ * b.1)).mp this
     · rintro ⟨_, x, hx, rfl⟩; exact ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩
   have hTCN3 : Nat.card TCN = 3 :=
     (card_congr (subgroupOfEquivOfLe hTleCN).toEquiv).trans hT3
   have hm := TCN.card_mul_index; change Nat.card TCN * Nat.card (CN ⧸ TCN) = Nat.card CN at hm; rw [card_congr (Equiv.ofBijective ψC hψC_bij), hTCN3, hCN15] at hm; change Nat.card (CN.map (mk' T)) = 5; omega
 let sqM : M := ⟨sq, hsqM⟩
 have hsqM5 : orderOf sqM = 5 := by rw [← orderOf_coe]; exact hsq5
 have hCsqM5 : Nat.card (centralizer {sqM}) = 5 := by
   have hleM : centralizer {sq} ≤ M := by
     have h5 : zpowers sq = centralizer {sq} :=
       eq_of_le_of_card_ge (zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
         (by rw [card_zpowers, hsq5, hCsq5])
     rw [← h5]; exact zpowers_le.mpr hsqM
   have heq : centralizer {sqM} = (centralizer {sq}).subgroupOf M := by
     ext ⟨x, hx⟩
     simp only [Subgroup.mem_centralizer_singleton_iff, mem_subgroupOf, Subtype.ext_iff]; rfl
   rw [heq]; exact (card_congr (subgroupOfEquivOfLe hleM).toEquiv).trans hCsq5
 have hM5fac : (Nat.card M).factorization 5 = 1 := by
   rw [hM60, show (60 : ℕ) = 5 * 12 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 12)]
 have hn5M6 : Nat.card (Sylow 5 M) = 6 := by
   let P5M : Sylow 5 M := Sylow.ofCard (zpowers sqM) (by rw [card_zpowers, hsqM5, hM5fac, pow_one])
   have hleC : centralizer {sqM} ≤ normalizer (P5M : Set M) := by
     rw [← centralizer_zpowers_eq sqM]; exact centralizer_le_normalizer _
   have hri_dvd : (centralizer {sqM}).relIndex (normalizer (P5M : Set M)) ∣ 4 := by
     have key := Subgroup.card_dvd_of_injective _
       (QuotientGroup.kerLift_injective (zpowers sqM).normalizerMonoidHom)
     rw [normalizerMonoidHom_ker, ← index, ← relIndex, centralizer_zpowers_eq, IsCyclic.card_mulAut, card_zpowers, hsqM5, Nat.totient_prime (by norm_num)] at key; exact key
   have hmul1 := Subgroup.relIndex_mul_relIndex ⊥ (centralizer {sqM}) (normalizer (P5M : Set M)) bot_le hleC; rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hCsqM5] at hmul1; have hmul2 := (normalizer (P5M : Set M)).card_mul_index; rw [← hmul1, hM60, ← P5M.card_eq_index_normalizer] at hmul2; have hmod : Nat.card (Sylow 5 M) % 5 = 1 := card_sylow_modEq_one 5 M; generalize (centralizer {sqM}).relIndex (normalizer (P5M : Set M)) = e at *; have he4 := le_of_dvd (by norm_num) hri_dvd
   have key : ∀ e ≤ 4, e ∣ 4 → ∀ n, 5 * e * n = 60 → n % 5 = 1 → n = 6 := by
     intro e he4 hed n hmn hmod; interval_cases e <;> (try norm_num at hed) <;> omega
   exact key e he4 hri_dvd _ hmul2 hmod
 have : IsSimpleGroup M := simple_of_card_60 hM60 sqM hsqM5 hCsqM5 hn5M6; exact iso_S5_of_card_120 hQ120 M hM60 sq hsq5 hCsq5
theorem card_mulAut_C3_sq {P : Type*} [Group P] [Finite P] (hP9 : Nat.card P = 9)
   (hcomm : IsMulCommutative P) (hexp : ∀ x : P, x ^ 3 = 1) :
   Nat.card (MulAut P) = 48 := by
 classical
 have := Fintype.ofFinite P
 have hPcard : Fintype.card P = 9 := by rw [← card_eq_fintype_card, hP9]
 have hord3 : ∀ x : P, x ≠ 1 → orderOf x = 3 := fun x hx => by
   have hd : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one (hexp x)
   rcases (dvd_prime (by norm_num)).mp hd with h1 | h3
   · exact absurd (orderOf_eq_one_iff.mp h1) hx
   · exact h3
 have hpow3 : ∀ x : P, ∀ n : ℕ, x ^ n = x ^ (n % 3) := fun x n => by
   conv_lhs => rw [← Nat.div_add_mod n 3]
   rw [pow_add, pow_mul, hexp x, one_pow, one_mul]
 have hnt : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega); obtain ⟨a, ha1⟩ := exists_ne (1 : P)
 have hza3 : Nat.card (zpowers a) = 3 := by rw [card_zpowers, hord3 a ha1]
 have hb_ex : ∃ b : P, b ∉ zpowers a := by
   by_contra! hall
   have htop : zpowers a = ⊤ := eq_top_iff.mpr (fun x _ => hall x); rw [htop, card_top, hP9] at hza3; omega
 obtain ⟨b, hb⟩ := hb_ex
 have hrep_inj : ∀ u v : P, u ≠ 1 → v ∉ zpowers u → Injective (fun p : Fin 3 × Fin 3 => u ^ p.1.1 * v ^ p.2.1) := by
   intro u v hu hv ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq; dsimp only at heq
   have hmem_z : ∀ k : ℕ, u ^ k ∈ zpowers u := fun k => ⟨(k : ℤ), by simp⟩
   have hj : j₁ = j₂ := by
     by_contra hne
     have hv_pow : v ^ (j₁.1 + (3 - j₂.1)) ∈ zpowers u := by
       have h1 : v ^ j₁.1 * (v ^ j₂.1)⁻¹ = u ^ i₂.1 * (u ^ i₁.1)⁻¹ := by
         calc v ^ j₁.1 * (v ^ j₂.1)⁻¹
             = (u ^ i₁.1)⁻¹ * (u ^ i₁.1 * v ^ j₁.1) * (v ^ j₂.1)⁻¹ := by group
           _ = (u ^ i₁.1)⁻¹ * (u ^ i₂.1 * v ^ j₂.1) * (v ^ j₂.1)⁻¹ := by rw [heq]
           _ = (u ^ i₁.1)⁻¹ * u ^ i₂.1 := by group
           _ = u ^ i₂.1 * (u ^ i₁.1)⁻¹ := hcomm.is_comm.comm _ _
       have h2 : (v ^ j₂.1)⁻¹ = v ^ (3 - j₂.1) := by
         apply inv_eq_of_mul_eq_one_right
         rw [← pow_add, Nat.add_sub_cancel' (le_of_lt j₂.2), hexp v]
       rw [pow_add, ← h2, h1]; exact mul_mem (hmem_z i₂.1) (inv_mem (hmem_z i₁.1))
     have hm_ne : (j₁.1 + (3 - j₂.1)) % 3 ≠ 0 := by omega
     rw [hpow3 v] at hv_pow
     have hm12 : (j₁.1 + (3 - j₂.1)) % 3 = 1 ∨ (j₁.1 + (3 - j₂.1)) % 3 = 2 := by omega
     rcases hm12 with hm1 | hm2
     · rw [hm1, pow_one] at hv_pow; exact hv hv_pow
     · rw [hm2] at hv_pow
       have hv_sq : (v ^ 2) ^ 2 ∈ zpowers u := pow_mem hv_pow 2; rw [← pow_mul, hpow3 v] at hv_sq; norm_num at hv_sq; exact hv hv_sq
   subst hj; have hi_eq : u ^ i₁.1 = u ^ i₂.1 := mul_right_cancel heq
   have hi : i₁ = i₂ := by
     by_contra hne
     have hu_pow : u ^ (i₁.1 + (3 - i₂.1)) = 1 := by
       have h2 : (u ^ i₂.1)⁻¹ = u ^ (3 - i₂.1) := by
         apply inv_eq_of_mul_eq_one_right
         rw [← pow_add, Nat.add_sub_cancel' (le_of_lt i₂.2), hexp u]
       rw [pow_add, ← h2, hi_eq, mul_inv_cancel]
     have hd : orderOf u ∣ i₁.1 + (3 - i₂.1) := orderOf_dvd_of_pow_eq_one hu_pow; rw [hord3 u hu] at hd; omega
   exact Prod.ext hi rfl
 have hrep_bij : ∀ u v : P, u ≠ 1 → v ∉ zpowers u → Bijective (fun p : Fin 3 × Fin 3 => u ^ p.1.1 * v ^ p.2.1) := fun u v hu hv =>
   (Nat.bijective_iff_injective_and_card _).mpr ⟨hrep_inj u v hu hv, by
     rw [Nat.card_prod, Nat.card_fin, hP9]⟩
 let e_ab : Fin 3 × Fin 3 ≃ P := Equiv.ofBijective _ (hrep_bij a b ha1 hb); let Basis := { p : P × P // p.1 ≠ 1 ∧ p.2 ∉ zpowers p.1 }
 let toBasis : MulAut P → Basis := fun φ =>
   ⟨(φ a, φ b), fun h => ha1 (φ.injective (h.trans (map_one φ).symm)), fun ⟨k, hk⟩ => hb ⟨k, φ.injective (by rw [map_zpow]; exact hk)⟩⟩
 have hbij : Bijective toBasis := by
   constructor
   · intro φ₁ φ₂ h
     have ha_eq : φ₁ a = φ₂ a := congrArg (fun p : Basis => p.1.1) h; have hb_eq : φ₁ b = φ₂ b := congrArg (fun p : Basis => p.1.2) h; apply MulEquiv.ext; intro x
     obtain ⟨⟨i, j⟩, rfl⟩ := e_ab.surjective x; change φ₁ (a ^ i.1 * b ^ j.1) = φ₂ (a ^ i.1 * b ^ j.1); rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ha_eq, hb_eq]
   · rintro ⟨⟨u, v⟩, hu, hv⟩
     let e_uv : Fin 3 × Fin 3 ≃ P := Equiv.ofBijective _ (hrep_bij u v hu hv); let f : P ≃ P := e_ab.symm.trans e_uv
     have hf_ab : ∀ i j : Fin 3, f (a ^ i.1 * b ^ j.1) = u ^ i.1 * v ^ j.1 := fun i j => by
       change e_uv (e_ab.symm (e_ab (i, j))) = u ^ i.1 * v ^ j.1; rw [e_ab.symm_apply_apply]; rfl
     have hf_mul : ∀ x y : P, f (x * y) = f x * f y := fun x y => by
       obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e_ab.surjective x; obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e_ab.surjective y
       have hxy : e_ab (i₁, j₁) * e_ab (i₂, j₂) = a ^ ((i₁.1 + i₂.1) % 3) * b ^ ((j₁.1 + j₂.1) % 3) := by
         change (a ^ i₁.1 * b ^ j₁.1) * (a ^ i₂.1 * b ^ j₂.1) = _
         calc (a ^ i₁.1 * b ^ j₁.1) * (a ^ i₂.1 * b ^ j₂.1)
             = a ^ i₁.1 * (b ^ j₁.1 * a ^ i₂.1) * b ^ j₂.1 := by group
           _ = a ^ i₁.1 * (a ^ i₂.1 * b ^ j₁.1) * b ^ j₂.1 := by rw [hcomm.is_comm.comm (b ^ j₁.1)]
           _ = (a ^ i₁.1 * a ^ i₂.1) * (b ^ j₁.1 * b ^ j₂.1) := by group
           _ = a ^ (i₁.1 + i₂.1) * b ^ (j₁.1 + j₂.1) := by rw [pow_add, pow_add]
           _ = a ^ ((i₁.1 + i₂.1) % 3) * b ^ ((j₁.1 + j₂.1) % 3) := by rw [← hpow3 a, ← hpow3 b]
       rw [hxy]
       have h1 := hf_ab ⟨(i₁.1 + i₂.1) % 3, Nat.mod_lt _ (by norm_num)⟩
         ⟨(j₁.1 + j₂.1) % 3, Nat.mod_lt _ (by norm_num)⟩
       have h2 : f (e_ab (i₁, j₁)) = u ^ i₁.1 * v ^ j₁.1 := hf_ab i₁ j₁; have h3 : f (e_ab (i₂, j₂)) = u ^ i₂.1 * v ^ j₂.1 := hf_ab i₂ j₂; rw [h1, h2, h3]; dsimp only
       calc u ^ ((i₁.1 + i₂.1) % 3) * v ^ ((j₁.1 + j₂.1) % 3)
           = u ^ (i₁.1 + i₂.1) * v ^ (j₁.1 + j₂.1) := by rw [← hpow3 u, ← hpow3 v]
         _ = (u ^ i₁.1 * u ^ i₂.1) * (v ^ j₁.1 * v ^ j₂.1) := by rw [pow_add, pow_add]
         _ = u ^ i₁.1 * (u ^ i₂.1 * v ^ j₁.1) * v ^ j₂.1 := by group
         _ = u ^ i₁.1 * (v ^ j₁.1 * u ^ i₂.1) * v ^ j₂.1 := by rw [hcomm.is_comm.comm (u ^ i₂.1)]
         _ = (u ^ i₁.1 * v ^ j₁.1) * (u ^ i₂.1 * v ^ j₂.1) := by group
     let φ : MulAut P := { f with map_mul' := hf_mul }; refine ⟨φ, Subtype.ext (Prod.ext ?_ ?_)⟩
     · change f a = u; have h1 := hf_ab 1 0; simpa using h1
     · change f b = v; have h1 := hf_ab 0 1; simpa using h1
 rw [card_congr (Equiv.ofBijective toBasis hbij)]; rw [card_eq_fintype_card, Fintype.card_subtype]
 have hfilt : (univ.filter (fun p : P × P => p.1 ≠ 1 ∧ p.2 ∉ zpowers p.1)).card = ∑ u ∈ univ.erase (1 : P), (univ.filter (fun v : P => v ∉ zpowers u)).card := by
   rw [← Finset.card_sigma]; apply card_bij (fun p _ => ⟨p.1, p.2⟩)
   · intro p hp
     simp only [mem_filter, mem_univ, true_and] at hp; simp [Finset.mem_sigma, hp.1, hp.2]
   · intro p₁ _ p₂ _ h
     exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
   · rintro ⟨u, v⟩ h
     simp only [Finset.mem_sigma, mem_erase, mem_univ, and_true, mem_filter, true_and] at h
     exact ⟨(u, v), by simp [h.1, h.2], rfl⟩
 rw [hfilt]
 have hterm : ∀ u ∈ univ.erase (1 : P), (univ.filter (fun v : P => v ∉ zpowers u)).card = 6 := by
   intro u hu; have hu1 : u ≠ 1 := (mem_erase.mp hu).1
   have hzu3 : (univ.filter (fun v : P => v ∈ zpowers u)).card = 3 := by
     rw [← Fintype.card_subtype, ← card_eq_fintype_card, card_zpowers, hord3 u hu1]
   have hsum := card_filter_add_card_filter_not (s := (univ : Finset P))
     (p := fun v : P => v ∈ zpowers u)
   rw [card_univ, hPcard, hzu3] at hsum; omega
 rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ 1), card_univ, hPcard]; norm_num
theorem inv_mem_of_card_16_mulAut {P : Type*} [Group P] [Finite P] (hP9 : Nat.card P = 9)
   (hcomm : IsMulCommutative P) (hexp : ∀ x : P, x ^ 3 = 1)
   (H : Subgroup (MulAut P)) (hH16 : Nat.card H = 16) :
   ∃ φ ∈ H, ∀ x : P, φ x = x⁻¹ := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have haut48 : Nat.card (MulAut P) = 48 := card_mulAut_C3_sq hP9 hcomm hexp
 let invAut : MulAut P :=
   { toFun := fun x => x⁻¹
     invFun := fun x => x⁻¹
     left_inv := inv_inv
     right_inv := inv_inv
     map_mul' := fun x y => by rw [mul_inv_rev, hcomm.is_comm.comm] }
 have hinv_ne : invAut ≠ 1 := by
   intro h; have hnt : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega); obtain ⟨a, ha1⟩ := exists_ne (1 : P); have ha_inv : a⁻¹ = a := MulEquiv.congr_fun h a
   have ha2 : a ^ 2 = 1 := by
     calc a ^ 2 = a * a := sq a
       _ = a⁻¹ * a := by rw [ha_inv]
       _ = 1 := inv_mul_cancel a
   have hd1 : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one ha2; have hd2 : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one (hexp a); exact ha1 (orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) hd1 hd2))
 have hinv_sq : invAut ^ 2 = 1 := by
   apply MulEquiv.ext; intro x; change (x⁻¹)⁻¹ = x; exact inv_inv x
 have hinv_ord : orderOf invAut = 2 := by
   have hd : orderOf invAut ∣ 2 := orderOf_dvd_of_pow_eq_one hinv_sq
   rcases (dvd_prime (by norm_num)).mp hd with h1 | h2
   · exact absurd (orderOf_eq_one_iff.mp h1) hinv_ne
   · exact h2
 have hinv_norm : (zpowers invAut).Normal := by
   constructor
   rintro _ ⟨k, rfl⟩ g
   have hcomm_g : g * invAut = invAut * g := by
     apply MulEquiv.ext; intro x; change g (x⁻¹) = (g x)⁻¹; exact map_inv g x
   have h1 : g * invAut ^ k * g⁻¹ = invAut ^ k := by
     calc g * invAut ^ k * g⁻¹ = (invAut ^ k * g) * g⁻¹ := by rw [(Commute.zpow_right hcomm_g k).eq]
       _ = invAut ^ k := by group
   rw [h1]; exact ⟨k, rfl⟩
 have hpg : IsPGroup 2 (zpowers invAut) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, hinv_ord, pow_one])
 obtain ⟨S2, hS2⟩ := hpg.exists_le_sylow
 have h48fac : (Nat.card (MulAut P)).factorization 2 = 4 := by
   rw [haut48, show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
 let HS : Sylow 2 (MulAut P) := Sylow.ofCard H (by rw [hH16, h48fac]; norm_num); obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (MulAut P) S2 HS
 have hinv_H : invAut ∈ H := by
   have hmem1 : g⁻¹ * invAut * g ∈ zpowers invAut := by
     simpa using hinv_norm.conj_mem invAut (mem_zpowers invAut) g⁻¹
   have hmem2 : g⁻¹ * invAut * g ∈ (S2 : Subgroup (MulAut P)) := hS2 hmem1
   have hmem3 : invAut ∈ (g • S2 : Sylow 2 (MulAut P)) := by
     refine ⟨g⁻¹ * invAut * g, hmem2, ?_⟩
     change g * (g⁻¹ * invAut * g) * g⁻¹ = invAut; group
   rw [hg] at hmem3; exact hmem3
 exact ⟨invAut, hinv_H, fun _ => rfl⟩
theorem burnside_fusion_subgroup {A : Type*} [Group A] [Finite A] {p : ℕ} [Fact p.Prime]
   (P : Sylow p A) (hPcomm : IsMulCommutative P)
   (H₁ H₂ : Subgroup A) (hH₁ : H₁ ≤ P) (hH₂ : H₂ ≤ P)
   (g : A) (hg : H₁.map (conj g).toMonoidHom = H₂) :
   ∃ n ∈ normalizer (P : Set A), H₁.map (conj n).toMonoidHom = H₂ := by
 let C := centralizer (H₂ : Set A)
 have hPC : (P : Subgroup A) ≤ C := fun x hx y hy =>
   congrArg Subtype.val (hPcomm.is_comm.comm ⟨y, hH₂ hy⟩ ⟨x, hx⟩)
 have hgPC : ((g • P : Sylow p A) : Subgroup A) ≤ C := by
   rintro _ ⟨x, hx, rfl⟩ y hy
   have hy' : g⁻¹ * y * g ∈ H₁ := by
     rw [← hg] at hy; obtain ⟨z, hz, hzy⟩ := hy
     have : z = g⁻¹ * y * g := by
       change g * z * g⁻¹ = y at hzy
       calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
         _ = g⁻¹ * y * g := by rw [hzy]
     rwa [← this]
   have hc : (g⁻¹ * y * g) * x = x * (g⁻¹ * y * g) :=
     congrArg Subtype.val (hPcomm.is_comm.comm ⟨g⁻¹ * y * g, hH₁ hy'⟩ ⟨x, hx⟩)
   change y * (g * x * g⁻¹) = (g * x * g⁻¹) * y
   calc y * (g * x * g⁻¹) = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by group
     _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [hc]
     _ = (g * x * g⁻¹) * y := by group
 have hCfac : (Nat.card C).factorization p = (Nat.card A).factorization p := by
   apply le_antisymm
   · exact Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne'
       |>.mpr (card_subgroup_dvd_card C) p
   · have hd : Nat.card (P : Subgroup A) ∣ Nat.card C := card_dvd_of_le hPC
     rw [P.card_eq_multiplicity] at hd; exact ((Fact.out : p.Prime).pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd
 let S1 : Sylow p C := Sylow.ofCard ((P : Subgroup A).subgroupOf C) (by
   rw [card_congr (subgroupOfEquivOfLe hPC).toEquiv, P.card_eq_multiplicity, hCfac])
 let S2 : Sylow p C := Sylow.ofCard (((g • P : Sylow p A) : Subgroup A).subgroupOf C) (by
   rw [card_congr (subgroupOfEquivOfLe hgPC).toEquiv, (g • P).card_eq_multiplicity, hCfac])
 obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C S2 S1
 have hcg_norm : (c : A) * g ∈ normalizer (P : Set A) := by
   rw [← Sylow.smul_eq_iff_mem_normalizer]; apply Sylow.ext; ext x
   have h1 : ∀ y : C, y ∈ (S1 : Subgroup C) ↔ y ∈ ((c • S2 : Sylow p C) : Subgroup C) := by
     rw [hc]; intro _; rfl
   constructor
   · rintro ⟨a, ha, rfl⟩
     have ha2 : (⟨g * a * g⁻¹, hgPC ⟨a, ha, rfl⟩⟩ : C) ∈ (S2 : Subgroup C) := ⟨a, ha, rfl⟩
     have ha3 : c * ⟨g * a * g⁻¹, hgPC ⟨a, ha, rfl⟩⟩ * c⁻¹ ∈ ((c • S2 : Sylow p C) : Subgroup C) :=
       ⟨_, ha2, rfl⟩
     have ha4 := (h1 _).mpr ha3; change ((c : A) * (g * a * g⁻¹) * (c : A)⁻¹) ∈ (P : Subgroup A) at ha4; simpa [mul_assoc] using ha4
   · intro hx
     have hx1 : (⟨x, hPC hx⟩ : C) ∈ ((c • S2 : Sylow p C) : Subgroup C) := (h1 ⟨x, hPC hx⟩).mp hx; obtain ⟨y, hy2, hxy⟩ := hx1; obtain ⟨a, ha, hay⟩ := hy2; refine ⟨a, ha, ?_⟩
     have hxy' := congrArg Subtype.val hxy; change (c : A) * (y : A) * (c : A)⁻¹ = x at hxy'; change g * a * g⁻¹ = (y : A) at hay; change ((c : A) * g) * a * ((c : A) * g)⁻¹ = x; rw [← hxy', ← hay]; group
 refine ⟨(c : A) * g, hcg_norm, ?_⟩
 ext y
 rw [← hg]; simp only [mem_map, coe_toMonoidHom, conj_apply]
 have hcomm_c : ∀ z ∈ H₁, (c : A) * (g * z * g⁻¹) * (c : A)⁻¹ = g * z * g⁻¹ := by
   intro z hz; have hgz : g * z * g⁻¹ ∈ H₂ := hg ▸ ⟨z, hz, rfl⟩
   have hc_eq : (g * z * g⁻¹) * (c : A) = (c : A) * (g * z * g⁻¹) :=
     mem_centralizer_iff.mp c.2 (g * z * g⁻¹) hgz
   calc (c : A) * (g * z * g⁻¹) * (c : A)⁻¹ = ((g * z * g⁻¹) * (c : A)) * (c : A)⁻¹ := by rw [← hc_eq]
     _ = g * z * g⁻¹ := by group
 constructor
 · rintro ⟨z, hz, rfl⟩
   refine ⟨z, hz, ?_⟩
   calc g * z * g⁻¹ = (c : A) * (g * z * g⁻¹) * (c : A)⁻¹ := (hcomm_c z hz).symm
     _ = (c : A) * g * z * ((c : A) * g)⁻¹ := by group
 · rintro ⟨z, hz, rfl⟩
   refine ⟨z, hz, ?_⟩
   calc (c : A) * g * z * ((c : A) * g)⁻¹ = (c : A) * (g * z * g⁻¹) * (c : A)⁻¹ := by group
     _ = g * z * g⁻¹ := hcomm_c z hz
theorem perm5_order3_facts :
   ∀ x : Perm (Fin 5), x ≠ 1 → x ^ 3 = 1 → (univ.filter (fun g : Perm (Fin 5) => g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹)).card = 12 ∧ (univ.filter (fun g : Perm (Fin 5) => g * x = x * g)).card = 6 ∧ (univ.filter (fun g : A5 => g.1 * x = x * g.1)).card = 3 ∧ (∃ w : A5, w.1 ^ 2 = 1 ∧ w.1 * x * w.1⁻¹ = x⁻¹) := by
 decide +kernel
theorem alt5_gen_2_5_3 :
   ∃ a c : A5, a ^ 2 = 1 ∧ c ^ 5 = 1 ∧ (a * c) ^ 3 = 1 ∧ a ≠ 1 ∧ c ≠ 1 ∧ a * c ≠ 1 := by
 decide +kernel
theorem cent_card_order5 (hG : Nat.card G = 20160) (s x : G) (hs : orderOf s = 5)
   (hx : orderOf x = 5) (hcs : Nat.card (centralizer {s}) = 15) :
   Nat.card (centralizer {x}) = 15 := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have h5fac : (Nat.card G).factorization 5 = 1 := by
   rw [hG, show (20160 : ℕ) = 5 * 4032 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 4032)]
 let Ps : Sylow 5 G := Sylow.ofCard (zpowers s) (by rw [card_zpowers, hs, h5fac, pow_one]); let Px : Sylow 5 G := Sylow.ofCard (zpowers x) (by rw [card_zpowers, hx, h5fac, pow_one]); obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Ps Px
 have h1 : g * s * g⁻¹ ∈ zpowers x := by
   have : g * s * g⁻¹ ∈ ((g • Ps : Sylow 5 G) : Subgroup G) := ⟨s, mem_zpowers s, rfl⟩; rw [hg] at this; exact this
 have h2 : zpowers (g * s * g⁻¹) = zpowers x := by
   apply eq_of_le_of_card_ge (zpowers_le.mpr h1)
   rw [card_zpowers, card_zpowers, hx, show g * s * g⁻¹ = conj g s from rfl, MulEquiv.orderOf_eq, hs]
 have h3 : centralizer {x} = (centralizer {s}).map (conj g).toMonoidHom := by
   rw [← centralizer_zpowers_eq x, ← h2, ← centralizer_zpowers_eq s]; ext u
   simp only [mem_centralizer_iff, mem_map, coe_toMonoidHom, conj_apply]; constructor
   · intro hu
     refine ⟨g⁻¹ * u * g, ?_, by group⟩
     intro y hy; obtain ⟨k, rfl⟩ := hy; have hcomm := hu ((g * s * g⁻¹) ^ k) ⟨k, rfl⟩; have hpow : (g * s * g⁻¹) ^ k = g * s ^ k * g⁻¹ := conj_zpow; rw [hpow] at hcomm
     calc s ^ k * (g⁻¹ * u * g) = g⁻¹ * ((g * s ^ k * g⁻¹) * u) * g := by group
       _ = g⁻¹ * (u * (g * s ^ k * g⁻¹)) * g := by rw [hcomm]
       _ = g⁻¹ * u * g * s ^ k := by group
   · rintro ⟨v, hv, rfl⟩ y hy
     obtain ⟨k, rfl⟩ := hy; have hcomm := hv (s ^ k) ⟨k, rfl⟩; have hpow : (g * s * g⁻¹) ^ k = g * s ^ k * g⁻¹ := conj_zpow; dsimp only; rw [hpow]
     calc g * s ^ k * g⁻¹ * (g * v * g⁻¹) = g * (s ^ k * v) * g⁻¹ := by group
       _ = g * (v * s ^ k) * g⁻¹ := by rw [hcomm]
       _ = g * v * g⁻¹ * (g * s ^ k * g⁻¹) := by group
 rw [h3, card_congr (((centralizer {s}).equivMapOfInjective _ (conj g).injective).toEquiv.symm), hcs]
theorem card_alternatingGroup_5 : Nat.card (A5) = 60 := by
 rw [card_eq_fintype_card]; decide
theorem card_comap_of_surj {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
   (π : A →* B) (hπ : Surjective π) (H : Subgroup B) :
   Nat.card (H.comap π) = Nat.card π.ker * Nat.card H := by
 have hkle : π.ker ≤ H.comap π := fun x hx => by
   change π x ∈ H; rw [mem_ker.mp hx]; exact one_mem H
 let K : Subgroup (H.comap π) := π.ker.subgroupOf (H.comap π); have hKnorm : K.Normal := Subgroup.normal_subgroupOf; let fH : H.comap π →* H := (π.comp (H.comap π).subtype).codRestrict H (fun ⟨_, hx⟩ => hx)
 let ψH : (H.comap π) ⧸ K →* H := QuotientGroup.lift K fH (fun ⟨x, _⟩ hx => Subtype.ext (by
   change π x = 1; exact mem_ker.mp hx))
 have hψH_bij : Bijective ψH := by
   constructor
   · intro a b hab
     induction a using QuotientGroup.induction_on with | H a =>
     induction b using QuotientGroup.induction_on with | H b =>
     apply QuotientGroup.eq.mpr
     change a.1⁻¹ * b.1 ∈ π.ker; rw [mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val hab
   · rintro ⟨y, hy⟩
     obtain ⟨x, rfl⟩ := hπ y; exact ⟨QuotientGroup.mk ⟨x, hy⟩, rfl⟩
 have hKc : Nat.card K = Nat.card π.ker :=
   card_congr (subgroupOfEquivOfLe hkle).toEquiv
 have hm := K.card_mul_index; change Nat.card K * Nat.card ((H.comap π) ⧸ K) = Nat.card (H.comap π) at hm; rw [card_congr (Equiv.ofBijective ψH hψH_bij), hKc] at hm; exact hm.symm
theorem comap_A5_le_of_index_dvd_two {N : Type*} [Group N] [Finite N]
   (π : N →* Perm (Fin 5)) (hπ : Surjective π) (hker3 : Nat.card π.ker = 3)
   (CN : Subgroup N) (hCN_idx : CN.index ∣ 2) (hkle : π.ker ≤ CN) :
   (A5).comap π ≤ CN := by
 let Mtilde : Subgroup N := (A5).comap π
 have hMt180 : Nat.card Mtilde = 180 := by
   rw [card_comap_of_surj π hπ, hker3, card_alternatingGroup_5]
 have hindex_le : (CN ⊓ Mtilde).relIndex Mtilde ∣ 2 := by
   rcases (dvd_prime (by norm_num)).mp hCN_idx with h1 | h2
   · have htop : CN = ⊤ := Subgroup.index_eq_one.mp h1
     rw [htop, top_inf_eq, Subgroup.relIndex_self]; exact one_dvd 2
   · have hCN_norm : CN.Normal := normal_of_index_eq_two h2
     let f : Mtilde →* N ⧸ CN := (mk' CN).comp Mtilde.subtype
     have hker : f.ker = (CN ⊓ Mtilde).subgroupOf Mtilde := by
       ext ⟨x, hx⟩
       simp only [f, mem_ker, MonoidHom.comp_apply, coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_subgroupOf, mem_inf, hx, and_true]
     have hd := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective f); rw [hker] at hd; change (CN ⊓ Mtilde).relIndex Mtilde ∣ Nat.card (N ⧸ CN) at hd; change (CN ⊓ Mtilde).relIndex Mtilde ∣ CN.index at hd; exact h2 ▸ hd
 have hcard_inf : Nat.card (CN ⊓ Mtilde : Subgroup N) = 90 ∨ Nat.card (CN ⊓ Mtilde : Subgroup N) = 180 := by
   have hm := Subgroup.relIndex_mul_relIndex ⊥ (CN ⊓ Mtilde) Mtilde bot_le inf_le_right; rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hMt180] at hm
   rcases (dvd_prime (by norm_num)).mp hindex_le with h1 | h2
   · right; rw [h1, mul_one] at hm; exact hm
   · left; rw [h2] at hm; omega
 let A_sub : Subgroup (A5) :=
   ((CN ⊓ Mtilde).map π).subgroupOf (A5)
 have hmap_le : (CN ⊓ Mtilde).map π ≤ A5 := by
   rintro _ ⟨x, ⟨_, hxM⟩, rfl⟩; exact hxM
 have hcomap_eq : ((CN ⊓ Mtilde).map π).comap π = CN ⊓ Mtilde := by
   ext x; simp only [Subgroup.mem_comap, mem_map]
   constructor
   · rintro ⟨y, hy, hxy⟩
     have hdiff : x * y⁻¹ ∈ π.ker := by
       rw [mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
     have hdiff_in : x * y⁻¹ ∈ CN ⊓ Mtilde := ⟨hkle hdiff, by
       change π (x * y⁻¹) ∈ A5
       rw [mem_ker.mp hdiff]; exact one_mem _⟩
     have := mul_mem hdiff_in hy; simpa [mul_assoc] using this
   · intro hx; exact ⟨x, hx, rfl⟩
 have hA_card : 3 * Nat.card A_sub = Nat.card (CN ⊓ Mtilde : Subgroup N) := by
   rw [card_congr (subgroupOfEquivOfLe hmap_le).toEquiv, ← hker3, ← card_comap_of_surj π hπ, hcomap_eq]
 have hA_top : A_sub = ⊤ := by
   rcases hcard_inf with h90 | h180
   · exfalso
     have h30 : Nat.card A_sub = 30 := by omega
     have hidx2 : A_sub.index = 2 := by
       have hm := A_sub.card_mul_index; rw [h30, card_alternatingGroup_5] at hm; omega
     have hAnorm : A_sub.Normal := normal_of_index_eq_two hidx2
     have : IsSimpleGroup (A5) :=
       alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
     rcases hAnorm.eq_bot_or_eq_top with hb | ht2
     · rw [hb, Subgroup.card_bot] at h30; omega
     · rw [ht2, card_top, card_alternatingGroup_5] at h30; omega
   · exact eq_top_of_card_eq _ (by rw [card_alternatingGroup_5]; omega)
 have h180 : Nat.card (CN ⊓ Mtilde : Subgroup N) = 180 := by
   rw [← hA_card, hA_top, card_top, card_alternatingGroup_5]
 have heq : CN ⊓ Mtilde = Mtilde :=
   eq_of_le_of_card_ge inf_le_right (by rw [h180, hMt180])
 exact inf_eq_right.mp heq
theorem orbit_P3_of_card_72 (t t' w : G) (ht : orderOf t = 3)
   (P3 : Sylow 3 G) (hP39 : Nat.card (P3 : Subgroup G) = 9)
   (hP3_comm : IsMulCommutative P3) (hP3_exp : ∀ x ∈ (P3 : Subgroup G), x ^ 3 = 1)
   (ht_le : zpowers t ≤ (P3 : Subgroup G)) (ht'_P3 : t' ∈ (P3 : Subgroup G))
   (ht'_not : t' ∉ zpowers t)
   (hw_C : w ∈ centralizer {t}) (hw_inv : w * t' * w⁻¹ = t'⁻¹)
   (hw_norm_P3 : w ∈ normalizer (P3 : Set G))
   (hNNP3 : Nat.card (normalizer (P3 : Set G) ⊓ normalizer (zpowers t : Set G) : Subgroup G) = 36)
   (hNP72 : Nat.card (normalizer (P3 : Set G)) = 72) :
   (∀ n ∈ normalizer (P3 : Set G), (zpowers t).map (conj n).toMonoidHom = zpowers t ∨ (zpowers t).map (conj n).toMonoidHom = zpowers t') ∧ (∃ n ∈ normalizer (P3 : Set G), (zpowers t).map (conj n).toMonoidHom = zpowers t') := by
 let N := normalizer (zpowers t : Set G)
 have hnot_norm : ¬ normalizer (P3 : Set G) ≤ N := by
   intro hle2; have h1 : normalizer (P3 : Set G) ⊓ N = normalizer (P3 : Set G) := inf_eq_left.mpr hle2; rw [h1, hNP72] at hNNP3; omega
 obtain ⟨n₀, hn₀_P3, hn₀_notN⟩ : ∃ n₀ ∈ normalizer (P3 : Set G), n₀ ∉ N := by
   by_contra! h; exact hnot_norm h
 let Z : Subgroup G := (zpowers t).map (conj n₀).toMonoidHom
 have hZ_ne : Z ≠ zpowers t := by
   intro h; apply hn₀_notN; rw [mem_normalizer_iff]; intro x; have h1 := Subgroup.ext_iff.mp h (n₀ * x * n₀⁻¹); simp only [Z, mem_map, coe_toMonoidHom, conj_apply] at h1; constructor
   · intro hx; exact h1.mp ⟨x, hx, rfl⟩
   · intro hx
     obtain ⟨y, hy, hyx⟩ := h1.mpr hx
     have : y = x := by
       calc y = n₀⁻¹ * (n₀ * y * n₀⁻¹) * n₀ := by group
         _ = n₀⁻¹ * (n₀ * x * n₀⁻¹) * n₀ := by rw [hyx]
         _ = x := by group
     rwa [← this]
 have hcoset : ∀ n ∈ normalizer (P3 : Set G), n ∈ N ∨ n₀⁻¹ * n ∈ N := by
   let H := (normalizer (P3 : Set G) ⊓ N).subgroupOf (normalizer (P3 : Set G))
   have hH36 : Nat.card H = 36 :=
     (card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv).trans hNNP3
   have hHidx2 : H.index = 2 := by
     have hm := H.card_mul_index; rw [hH36, hNP72] at hm; omega
   have hHn : H.Normal := normal_of_index_eq_two hHidx2; intro n hn
   by_cases hnN : n ∈ N
   · exact Or.inl hnN
   · right
     have hq2 : Nat.card (normalizer (P3 : Set G) ⧸ H) = 2 := hHidx2; let q1 : normalizer (P3 : Set G) ⧸ H := QuotientGroup.mk ⟨n₀, hn₀_P3⟩; let q2 : normalizer (P3 : Set G) ⧸ H := QuotientGroup.mk ⟨n, hn⟩; have hq1_ne : q1 ≠ 1 := fun h => hn₀_notN ((QuotientGroup.eq_one_iff _).mp h).2; have hq2_ne : q2 ≠ 1 := fun h => hnN ((QuotientGroup.eq_one_iff _).mp h).2
     have hqeq : q1 = q2 := by
       have hord1 : orderOf q1 = 2 := by
         have hd : orderOf q1 ∣ 2 := hq2 ▸ orderOf_dvd_natCard q1
         rcases (dvd_prime (by norm_num)).mp hd with h1 | h2
         · exact absurd (orderOf_eq_one_iff.mp h1) hq1_ne
         · exact h2
       have htop : zpowers q1 = ⊤ := eq_top_of_card_eq _ (by rw [card_zpowers, hord1, hq2]); obtain ⟨k, hk⟩ := (htop ▸ mem_top q2 : q2 ∈ zpowers q1); dsimp only at hk
       have hq1_2 : q1 ^ (2 : ℤ) = 1 := by exact_mod_cast (hord1 ▸ pow_orderOf_eq_one q1)
       have hmod : q1 ^ (k % 2) = q1 ^ k := by
         have hk_eq : k = 2 * (k / 2) + k % 2 := by omega
         conv_rhs => rw [hk_eq]
         rw [zpow_add, zpow_mul, hq1_2, one_zpow, one_mul]
       rw [← hk, ← hmod]
       have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
       rcases hcases with h0 | h1'
       · exfalso; rw [h0, zpow_zero] at hmod; exact hq2_ne (hk.symm.trans hmod.symm)
       · rw [h1', zpow_one]
     exact (QuotientGroup.eq.mp hqeq).2
 have hall : ∀ n ∈ normalizer (P3 : Set G), (zpowers t).map (conj n).toMonoidHom = zpowers t ∨ (zpowers t).map (conj n).toMonoidHom = Z := by
   intro n hn
   rcases hcoset n hn with hnN | hnn0
   · left
     ext x; simp only [mem_map, coe_toMonoidHom, conj_apply]
     constructor
     · rintro ⟨y, hy, rfl⟩; exact (mem_normalizer_iff.mp hnN y).mp hy
     · intro hx
       have hy : n⁻¹ * x * n ∈ zpowers t := by
         simpa using (mem_normalizer_iff.mp (inv_mem hnN) x).mp hx
       exact ⟨n⁻¹ * x * n, hy, by group⟩
   · right
     ext x; simp only [Z, mem_map, coe_toMonoidHom, conj_apply]
     constructor
     · rintro ⟨y, hy, rfl⟩
       exact ⟨(n₀⁻¹ * n) * y * (n₀⁻¹ * n)⁻¹, (mem_normalizer_iff.mp hnn0 y).mp hy, by group⟩
     · rintro ⟨y, hy, rfl⟩
       have hy' : (n₀⁻¹ * n)⁻¹ * y * (n₀⁻¹ * n) ∈ zpowers t := by
         simpa using (mem_normalizer_iff.mp (inv_mem hnn0) y).mp hy
       exact ⟨(n₀⁻¹ * n)⁻¹ * y * (n₀⁻¹ * n), hy', by group⟩
 have hwN : w ∈ N := centralizer_le_normalizer _ (centralizer_zpowers_eq t ▸ hw_C)
 have hw_fix_Z : Z.map (conj w).toMonoidHom = Z := by
   have h1 : Z.map (conj w).toMonoidHom = (zpowers t).map (conj (w * n₀)).toMonoidHom := by
     ext x; simp only [Z, mem_map, coe_toMonoidHom, conj_apply]
     constructor
     · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩
     · rintro ⟨y, hy, rfl⟩; exact ⟨n₀ * y * n₀⁻¹, ⟨y, hy, rfl⟩, by group⟩
   rw [h1]
   rcases hall (w * n₀) (mul_mem hw_norm_P3 hn₀_P3) with h_eq_t | h_eq_Z
   · exfalso
     have hwn0_N : w * n₀ ∈ N := by
       rw [mem_normalizer_iff]; intro x; have hx1 := Subgroup.ext_iff.mp h_eq_t (w * n₀ * x * (w * n₀)⁻¹); simp only [mem_map, coe_toMonoidHom, conj_apply] at hx1; constructor
       · intro hx; exact hx1.mp ⟨x, hx, rfl⟩
       · intro hx
         obtain ⟨y, hy, hyx⟩ := hx1.mpr hx
         have : y = x := by
           calc y = (w * n₀)⁻¹ * (w * n₀ * y * (w * n₀)⁻¹) * (w * n₀) := by group
             _ = (w * n₀)⁻¹ * (w * n₀ * x * (w * n₀)⁻¹) * (w * n₀) := by rw [hyx]
             _ = x := by group
         rwa [← this]
     have hn0_N : n₀ ∈ N := by
       have := mul_mem (inv_mem hwN) hwn0_N; simpa [mul_assoc] using this
     exact absurd hn0_N hn₀_notN
   · exact h_eq_Z
 have hZ_eq_t' : Z = zpowers t' := by
   have ht'3 : t' ^ 3 = 1 := hP3_exp t' ht'_P3
   have ht'ord : orderOf t' = 3 := by
     have hd : orderOf t' ∣ 3 := orderOf_dvd_of_pow_eq_one ht'3
     rcases (dvd_prime (by norm_num)).mp hd with h1 | h3
     · exact absurd (orderOf_eq_one_iff.mp h1 ▸ one_mem (zpowers t)) ht'_not
     · exact h3
   have hZ_le_P3 : Z ≤ (P3 : Subgroup G) := by
     rintro _ ⟨y, hy, rfl⟩; exact (mem_normalizer_iff.mp hn₀_P3 y).mp (ht_le hy)
   have hZ_card : Nat.card Z = 3 := by
     rw [card_congr (((zpowers t).equivMapOfInjective _ (conj n₀).injective).toEquiv.symm), card_zpowers, ht]
   obtain ⟨z, hz_Z, hz_not_T⟩ : ∃ z ∈ Z, z ∉ zpowers t := by
     by_contra! hall2
     exact hZ_ne (eq_of_le_of_card_ge hall2 (by rw [hZ_card, card_zpowers, ht]))
   have hcomm_tt' : Commute t t' :=
     congrArg Subtype.val (hP3_comm.is_comm.comm ⟨t, ht_le (mem_zpowers t)⟩ ⟨t', ht'_P3⟩)
   have hrep : ∃ i j : Fin 3, z = t ^ i.1 * t' ^ j.1 := by
     let f : Fin 3 × Fin 3 → P3 := fun p =>
       ⟨t ^ p.1.1 * t' ^ p.2.1, mul_mem (pow_mem (ht_le (mem_zpowers t)) _) (pow_mem ht'_P3 _)⟩
     have hfinj : Injective f := by
       rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; have hv : t ^ i₁.1 * t' ^ j₁.1 = t ^ i₂.1 * t' ^ j₂.1 := congrArg Subtype.val h
       have hj : j₁ = j₂ := by
         by_contra hne
         have h1 : t' ^ (j₁.1 + (3 - j₂.1)) ∈ zpowers t := by
           have hinv2 : (t' ^ j₂.1)⁻¹ = t' ^ (3 - j₂.1) := by
             apply inv_eq_of_mul_eq_one_right
             rw [← pow_add, Nat.add_sub_cancel' (le_of_lt j₂.2), ht'3]
           have heq : t' ^ j₁.1 * (t' ^ j₂.1)⁻¹ = (t ^ i₁.1)⁻¹ * t ^ i₂.1 := by
             calc t' ^ j₁.1 * (t' ^ j₂.1)⁻¹ = (t ^ i₁.1)⁻¹ * (t ^ i₁.1 * t' ^ j₁.1) * (t' ^ j₂.1)⁻¹ := by group
               _ = (t ^ i₁.1)⁻¹ * (t ^ i₂.1 * t' ^ j₂.1) * (t' ^ j₂.1)⁻¹ := by rw [hv]
               _ = (t ^ i₁.1)⁻¹ * t ^ i₂.1 := by group
           rw [pow_add, ← hinv2, heq]; exact mul_mem (inv_mem (pow_mem (mem_zpowers t) _)) (pow_mem (mem_zpowers t) _)
         have hpow3 : ∀ n : ℕ, t' ^ n = t' ^ (n % 3) := fun n => by
           conv_lhs => rw [← Nat.div_add_mod n 3]
           rw [pow_add, pow_mul, ht'3, one_pow, one_mul]
         rw [hpow3] at h1
         have hm : (j₁.1 + (3 - j₂.1)) % 3 = 1 ∨ (j₁.1 + (3 - j₂.1)) % 3 = 2 := by omega
         rcases hm with hm1 | hm2
         · rw [hm1, pow_one] at h1; exact ht'_not h1
         · rw [hm2] at h1
           have hsq : (t' ^ 2) ^ 2 ∈ zpowers t := pow_mem h1 2; rw [← pow_mul, hpow3] at hsq; norm_num at hsq; exact ht'_not hsq
       subst hj; have hi_eq : t ^ i₁.1 = t ^ i₂.1 := mul_right_cancel hv
       have hi : i₁ = i₂ := by
         by_contra hne
         have ht3' : t ^ 3 = 1 := ht ▸ pow_orderOf_eq_one t
         have hinv2 : (t ^ i₂.1)⁻¹ = t ^ (3 - i₂.1) := by
           apply inv_eq_of_mul_eq_one_right
           rw [← pow_add, Nat.add_sub_cancel' (le_of_lt i₂.2), ht3']
         have hp : t ^ (i₁.1 + (3 - i₂.1)) = 1 := by rw [pow_add, ← hinv2, hi_eq, mul_inv_cancel]
         have hd : orderOf t ∣ i₁.1 + (3 - i₂.1) := orderOf_dvd_of_pow_eq_one hp; rw [ht] at hd; omega
       exact Prod.ext hi rfl
     have hfbij : Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
       rw [Nat.card_prod, Nat.card_fin]; exact hP39.symm⟩
     obtain ⟨⟨i, j⟩, hij⟩ := hfbij.2 ⟨z, hZ_le_P3 hz_Z⟩; exact ⟨i, j, (congrArg Subtype.val hij).symm⟩
   obtain ⟨i, j, rfl⟩ := hrep
   have hw_t : w * t * w⁻¹ = t := by
     have hc : w * t = t * w := Subgroup.mem_centralizer_singleton_iff.mp hw_C
     calc w * t * w⁻¹ = t * w * w⁻¹ := by rw [hc]
       _ = t := by group
   have hw_z : w * (t ^ i.1 * t' ^ j.1) * w⁻¹ = t ^ i.1 * (t' ^ j.1)⁻¹ := by
     calc w * (t ^ i.1 * t' ^ j.1) * w⁻¹
         = (w * t ^ i.1 * w⁻¹) * (w * t' ^ j.1 * w⁻¹) := by group
       _ = (w * t * w⁻¹) ^ i.1 * (w * t' * w⁻¹) ^ j.1 := by rw [conj_pow, conj_pow]
       _ = t ^ i.1 * (t' ^ j.1)⁻¹ := by rw [hw_t, hw_inv, inv_pow]
   have hwz_in_Z : t ^ i.1 * (t' ^ j.1)⁻¹ ∈ Z := by
     rw [← hw_z, ← hw_fix_Z]; exact ⟨_, hz_Z, rfl⟩
   have ht2i_Z : t ^ (2 * i.1) ∈ Z := by
     have h1 : (t ^ i.1 * t' ^ j.1) * (t ^ i.1 * (t' ^ j.1)⁻¹) ∈ Z := mul_mem hz_Z hwz_in_Z
     have h2 : (t ^ i.1 * t' ^ j.1) * (t ^ i.1 * (t' ^ j.1)⁻¹) = t ^ (2 * i.1) := by
       calc (t ^ i.1 * t' ^ j.1) * (t ^ i.1 * (t' ^ j.1)⁻¹)
           = t ^ i.1 * (t' ^ j.1 * t ^ i.1) * (t' ^ j.1)⁻¹ := by group
         _ = t ^ i.1 * (t ^ i.1 * t' ^ j.1) * (t' ^ j.1)⁻¹ := by rw [(hcomm_tt'.pow_pow i.1 j.1).eq]
         _ = t ^ i.1 * t ^ i.1 := by group
         _ = t ^ (2 * i.1) := by rw [← pow_add, two_mul]
     rwa [← h2]
   have hi0 : i.1 = 0 := by
     by_contra hne
     have ht_Z : t ∈ Z := by
       have ht3' : t ^ 3 = 1 := ht ▸ pow_orderOf_eq_one t
       have hi_cases : i.1 = 1 ∨ i.1 = 2 := by omega
       rcases hi_cases with h1 | h2
       · rw [h1] at ht2i_Z
         have : (t ^ 2) ^ 2 ∈ Z := pow_mem ht2i_Z 2
         rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, ht3', one_mul, pow_one] at this
         exact this
       · rw [h2, show 2 * 2 = 3 + 1 by norm_num, pow_add, ht3', one_mul, pow_one] at ht2i_Z
         exact ht2i_Z
     exact hZ_ne (eq_of_le_of_card_ge (zpowers_le.mpr ht_Z)
       (by rw [hZ_card, card_zpowers, ht])).symm
   rw [hi0, pow_zero, one_mul] at hz_Z hz_not_T
   have hj0 : j.1 ≠ 0 := by
     intro h0; rw [h0, pow_zero] at hz_not_T; exact hz_not_T (one_mem _)
   have ht'_Z : t' ∈ Z := by
     have hj_cases : j.1 = 1 ∨ j.1 = 2 := by omega
     rcases hj_cases with h1 | h2
     · simpa [h1] using hz_Z
     · rw [h2] at hz_Z
       have : (t' ^ 2) ^ 2 ∈ Z := pow_mem hz_Z 2
       rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, ht'3, one_mul, pow_one] at this
       exact this
   exact (eq_of_le_of_card_ge (zpowers_le.mpr ht'_Z)
     (by rw [hZ_card, card_zpowers, ht'ord])).symm
 exact ⟨fun n hn => hZ_eq_t' ▸ hall n hn, ⟨n₀, hn₀_P3, hZ_eq_t'⟩⟩
theorem card_norm_P3_inf_N (t : G) (P3 : Sylow 3 G)
   (hP3_le : (P3 : Subgroup G) ≤ normalizer (zpowers t : Set G))
   (ht_le : zpowers t ≤ (P3 : Subgroup G))
   (hP39 : Nat.card (P3 : Subgroup G) = 9)
   (π : normalizer (zpowers t : Set G) →* Perm (Fin 5))
   (hπ : Surjective π)
   (hπ_ker : π.ker = (zpowers t).subgroupOf (normalizer (zpowers t : Set G)))
   (hker3 : Nat.card π.ker = 3) :
   Nat.card (normalizer (P3 : Set G) ⊓ normalizer (zpowers t : Set G) : Subgroup G) = 36 := by
 let N := normalizer (zpowers t : Set G); let T : Subgroup N := (zpowers t).subgroupOf N; let P3N : Subgroup N := (P3 : Subgroup G).subgroupOf N; have hP3N9 : Nat.card P3N = 9 := (card_congr (subgroupOfEquivOfLe hP3_le).toEquiv).trans hP39; have hT_le_P3N : T ≤ P3N := fun x hx => ht_le hx
 have hcomap : (P3N.map π).comap π = P3N := by
   ext x; simp only [Subgroup.mem_comap, mem_map]
   constructor
   · rintro ⟨y, hy, hxy⟩
     have hdiff : x * y⁻¹ ∈ T := by
       change x * y⁻¹ ∈ (zpowers t).subgroupOf (normalizer (zpowers t : Set G)); rw [← hπ_ker, mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
     have := mul_mem (hT_le_P3N hdiff) hy; simpa [mul_assoc] using this
   · intro hx; exact ⟨x, hx, rfl⟩
 have hπP3_card : Nat.card (P3N.map π) = 3 := by
   have h1 := card_comap_of_surj π hπ (P3N.map π); rw [hcomap, hP3N9, hker3] at h1; omega
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨x3, hx3_ord⟩ := exists_prime_orderOf_dvd_card' (G := P3N.map π) 3 (by rw [hπP3_card])
 have hx3_ne : (x3 : Perm (Fin 5)) ≠ 1 := fun h => by
   have : orderOf (x3 : Perm (Fin 5)) = 1 := h ▸ orderOf_one; rw [orderOf_coe, hx3_ord] at this; omega
 have hx3_3 : (x3 : Perm (Fin 5)) ^ 3 = 1 := by
   have : orderOf (x3 : Perm (Fin 5)) = 3 := by rw [orderOf_coe, hx3_ord]
   exact this ▸ pow_orderOf_eq_one _
 have hx3_gen : zpowers (x3 : Perm (Fin 5)) = P3N.map π :=
   eq_of_le_of_card_ge (zpowers_le.mpr x3.2)
     (by rw [card_zpowers, orderOf_coe, hx3_ord, hπP3_card])
 obtain ⟨hnorm12, -, -, -⟩ := perm5_order3_facts x3.1 hx3_ne hx3_3
 have hnorm_eq : (normalizer (P3 : Set G) ⊓ N).subgroupOf N = (normalizer ((P3N.map π : Subgroup (Perm (Fin 5))) : Set (Perm (Fin 5)))).comap π := by
   ext g
   simp only [mem_subgroupOf, mem_inf, mem_normalizer_iff, Subgroup.mem_comap]; constructor
   · rintro ⟨hg, _⟩ y
     obtain ⟨x, rfl⟩ := hπ y; rw [← map_inv, ← map_mul, ← map_mul]; change x ∈ (P3N.map π).comap π ↔ g * x * g⁻¹ ∈ (P3N.map π).comap π; rw [hcomap]; exact hg (x : G)
   · intro hg
     refine ⟨fun x => ?_, g.2⟩
     constructor
     · intro hx
       have hxN : x ∈ N := hP3_le hx; have h1 : π ⟨x, hxN⟩ ∈ P3N.map π := ⟨⟨x, hxN⟩, hx, rfl⟩
       have h2 : g * ⟨x, hxN⟩ * g⁻¹ ∈ (P3N.map π).comap π := by
         change π (g * ⟨x, hxN⟩ * g⁻¹) ∈ P3N.map π; rw [map_mul, map_mul, map_inv]; exact (hg (π ⟨x, hxN⟩)).mp h1
       rw [hcomap] at h2; exact h2
     · intro hx
       have hxN : (g : G) * x * (g : G)⁻¹ ∈ N := hP3_le hx
       have hxN' : x ∈ N := by
         have := mul_mem (mul_mem (inv_mem g.2) hxN) g.2; simpa [mul_assoc] using this
       have h1 : π (g * ⟨x, hxN'⟩ * g⁻¹) ∈ P3N.map π := ⟨g * ⟨x, hxN'⟩ * g⁻¹, hx, rfl⟩; rw [map_mul, map_mul, map_inv] at h1; have h2 : (⟨x, hxN'⟩ : N) ∈ (P3N.map π).comap π := (hg (π ⟨x, hxN'⟩)).mpr h1; rw [hcomap] at h2; exact h2
 have hnorm12' : Nat.card (normalizer ((P3N.map π : Subgroup (Perm (Fin 5))) :
     Set (Perm (Fin 5)))) = 12 := by
   classical
   have := Fintype.ofFinite (normalizer ((P3N.map π : Subgroup (Perm (Fin 5))) :
     Set (Perm (Fin 5))))
   rw [card_eq_fintype_card, Fintype.card_subtype]
   have heq_f : (univ.filter (fun g : Perm (Fin 5) =>
       g ∈ normalizer ((P3N.map π : Subgroup (Perm (Fin 5))) : Set (Perm (Fin 5))))) = univ.filter (fun g : Perm (Fin 5) =>
         g * x3.1 * g⁻¹ = x3.1 ∨ g * x3.1 * g⁻¹ = x3.1⁻¹) := by
     ext g
     simp only [mem_filter, mem_univ, true_and, mem_normalizer_iff, ← hx3_gen]; constructor
     · intro hg
       have h1 : g * x3.1 * g⁻¹ ∈ zpowers x3.1 := (hg x3.1).mp (mem_zpowers x3.1); obtain ⟨k, hk⟩ := h1; dsimp only at hk
       have h3z : x3.1 ^ (3 : ℤ) = 1 := by exact_mod_cast hx3_3
       have hpow : x3.1 ^ (k % 3) = x3.1 ^ k := by
         have hk_eq : k = 3 * (k / 3) + k % 3 := by omega
         conv_rhs => rw [hk_eq]
         rw [zpow_add, zpow_mul, h3z, one_zpow, one_mul]
       rw [← hpow] at hk
       have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
       rcases hcases with h0 | h1' | h2'
       · exfalso
         rw [h0, zpow_zero] at hk
         exact hx3_ne (by calc x3.1 = g⁻¹ * (g * x3.1 * g⁻¹) * g := by group
           _ = 1 := by rw [← hk]; group)
       · left; rw [h1', zpow_one] at hk; exact hk.symm
       · right; rw [h2'] at hk; rw [← hk]
         apply eq_inv_of_mul_eq_one_left
         rw [show x3.1 ^ (2 : ℤ) * x3.1 = x3.1 ^ (3 : ℤ) by group]; exact h3z
     · intro h y
       have hconj : ∀ u : Perm (Fin 5), u ∈ zpowers x3.1 → g * u * g⁻¹ ∈ zpowers x3.1 := by
         rintro _ ⟨k, rfl⟩; dsimp only; rw [← conj_zpow]
         rcases h with h1 | h2
         · rw [h1]; exact ⟨k, rfl⟩
         · rw [h2, inv_zpow]; exact inv_mem ⟨k, rfl⟩
       constructor
       · exact hconj y
       · intro hy
         have hinv : g⁻¹ * x3.1 * g = x3.1 ∨ g⁻¹ * x3.1 * g = x3.1⁻¹ := by
           rcases h with h1 | h2
           · left; calc g⁻¹ * x3.1 * g = g⁻¹ * (g * x3.1 * g⁻¹) * g := by rw [h1]
               _ = x3.1 := by group
           · right; calc g⁻¹ * x3.1 * g = g⁻¹ * (g * x3.1 * g⁻¹)⁻¹ * g := by rw [h2, inv_inv]
               _ = x3.1⁻¹ := by group
         obtain ⟨k, hk⟩ := hy; dsimp only at hk
         have hmem : g⁻¹ * (g * y * g⁻¹) * g ∈ zpowers x3.1 := by
           rw [← hk]
           have hconj2 : g⁻¹ * x3.1 ^ k * g = (g⁻¹ * x3.1 * g) ^ k := by
             have := (conj_zpow (a := g⁻¹) (b := x3.1) (i := k)).symm; simpa using this
           rw [hconj2]
           rcases hinv with h1 | h2
           · rw [h1]; exact ⟨k, rfl⟩
           · rw [h2, inv_zpow]; exact inv_mem ⟨k, rfl⟩
         have hy_eq : g⁻¹ * (g * y * g⁻¹) * g = y := by group
         rwa [hy_eq] at hmem
   rw [heq_f, hnorm12]
 rw [← card_congr (subgroupOfEquivOfLe (show normalizer (P3 : Set G) ⊓ N ≤ N from inf_le_right)).toEquiv, hnorm_eq, card_comap_of_surj π hπ, hker3, hnorm12']
theorem norm_P3_card_72_or_288 [IsSimpleGroup G] (hG : Nat.card G = 20160) (s t : G)
   (hs : orderOf s = 5) (hcs : Nat.card (centralizer {s}) = 15)
   (hN360 : Nat.card (normalizer (zpowers t : Set G)) = 360)
   (P3 : Sylow 3 G) (hP39 : Nat.card (P3 : Subgroup G) = 9)
   (hP3_comm : IsMulCommutative P3) (hP3_exp : ∀ x ∈ (P3 : Subgroup G), x ^ 3 = 1)
   (ht_le : zpowers t ≤ (P3 : Subgroup G))
   (hNNP3 : Nat.card (normalizer (P3 : Set G) ⊓ normalizer (zpowers t : Set G) : Subgroup G) = 36) :
   Nat.card (normalizer (P3 : Set G)) = 72 ∨ Nat.card (normalizer (P3 : Set G)) = 288 := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
 have haut48 : Nat.card (MulAut P3) = 48 :=
   card_mulAut_C3_sq hP39 hP3_comm (fun x => Subtype.ext (hP3_exp x.1 x.2))
 have hCleN : centralizer {t} ≤ normalizer (zpowers t : Set G) := by
   rw [← centralizer_zpowers_eq]; exact centralizer_le_normalizer _
 have hNP3_ne : normalizer (P3 : Set G) ≠ ⊤ := by
   intro h; have hn : (P3 : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp h
   rcases hn.eq_bot_or_eq_top with hb | ht2
   · rw [hb, Subgroup.card_bot] at hP39; omega
   · rw [ht2, card_top, hG] at hP39; omega
 have hidx8 : 8 ≤ (normalizer (P3 : Set G)).index := index_ge hG _ hNP3_ne
 have h36dvd : 36 ∣ Nat.card (normalizer (P3 : Set G)) := by
   rw [← hNNP3]; exact card_dvd_of_le inf_le_left
 have hmul := (normalizer (P3 : Set G)).card_mul_index; rw [hG] at hmul
 have hn3_mod : (normalizer (P3 : Set G)).index % 3 = 1 := by
   have := card_sylow_modEq_one 3 G; rw [P3.card_eq_index_normalizer] at this; exact this
 have hnot5 : ¬ 5 ∣ Nat.card (normalizer (P3 : Set G)) := by
   intro h5; obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (P3 : Set G)) 5 h5; have h1 : orderOf ((P3 : Subgroup G).normalizerMonoidHom y) ∣ 5 := hy ▸ orderOf_map_dvd _ y; have h2 : orderOf ((P3 : Subgroup G).normalizerMonoidHom y) ∣ 48 := haut48 ▸ orderOf_dvd_natCard _
   have h4 : y ∈ (P3 : Subgroup G).normalizerMonoidHom.ker :=
     orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) h1 h2)
   rw [normalizerMonoidHom_ker, mem_subgroupOf] at h4
   have hP3le : (P3 : Subgroup G) ≤ centralizer {(y : G)} := fun z hz =>
     Subgroup.mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp h4 z hz)
   have hcy15 : Nat.card (centralizer {(y : G)}) = 15 :=
     cent_card_order5 hG s y hs (by rwa [orderOf_coe]) hcs
   have h9dvd : 9 ∣ 15 := by
     have := card_dvd_of_le hP3le; rw [hcy15, hP39] at this; exact this
   norm_num at h9dvd
 have hnot7 : ¬ 7 ∣ Nat.card (normalizer (P3 : Set G)) := by
   intro h7; obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (P3 : Set G)) 7 h7; have h1 : orderOf ((P3 : Subgroup G).normalizerMonoidHom y) ∣ 7 := hy ▸ orderOf_map_dvd _ y; have h2 : orderOf ((P3 : Subgroup G).normalizerMonoidHom y) ∣ 48 := haut48 ▸ orderOf_dvd_natCard _
   have h4 : y ∈ (P3 : Subgroup G).normalizerMonoidHom.ker :=
     orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) h1 h2)
   rw [normalizerMonoidHom_ker, mem_subgroupOf] at h4
   have hyC : (y : G) ∈ centralizer {t} :=
     Subgroup.mem_centralizer_singleton_iff.mpr
       ((mem_centralizer_iff.mp h4 t (ht_le (mem_zpowers t))).symm)
   have h7N : 7 ∣ 360 := by
     have := orderOf_dvd_natCard (⟨(y : G), hCleN hyC⟩ : normalizer (zpowers t : Set G))
     rw [← orderOf_coe, show orderOf (y : G) = 7 from by rw [orderOf_coe]; exact hy, hN360] at this
     exact this
   norm_num at h7N
 obtain ⟨m, hm⟩ := h36dvd; rw [hm] at hmul
 have hmn : m * (normalizer (P3 : Set G)).index = 560 :=
   Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 36) (by linarith)
 have hm5 : ¬ 5 ∣ m := fun h => hnot5 (hm ▸ h.mul_left 36); have hm7 : ¬ 7 ∣ m := fun h => hnot7 (hm ▸ h.mul_left 36)
 have hm_dvd16 : m ∣ 16 := by
   have hm560 : m ∣ 560 := ⟨_, hmn.symm⟩
   have hcop : Nat.Coprime m 35 := Nat.Coprime.mul_right
     ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm5 |>.symm)
     ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm7 |>.symm)
   exact hcop.dvd_of_dvd_mul_left (show m ∣ 35 * 16 from hm560)
 have hm_cases : m = 2 ∨ m = 8 := by
   have key : ∀ m ≤ 16, m ∣ 16 → (560 / m) % 3 = 1 → 8 ≤ 560 / m → m = 2 ∨ m = 8 := by decide
   have hdiv : 560 / m = (normalizer (P3 : Set G)).index := by
     rw [← hmn]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hm_dvd16 (by norm_num))
   exact key m (le_of_dvd (by norm_num) hm_dvd16) hm_dvd16 (hdiv ▸ hn3_mod) (hdiv ▸ hidx8)
 rcases hm_cases with rfl | rfl
 · left; omega
 · right; omega
theorem cent_t_card_180_and_P3 [IsSimpleGroup G] (hG : Nat.card G = 20160) (s t : G)
   (hs : orderOf s = 5) (hcs : Nat.card (centralizer {s}) = 15) (ht : orderOf t = 3)
   (htc : t ∈ centralizer {s})
   (hle : normalizer (zpowers s : Set G) ≤ normalizer (zpowers t : Set G))
   (hN360 : Nat.card (normalizer (zpowers t : Set G)) = 360) :
   Nat.card (centralizer {t}) = 180 ∧ ∃ (P3 : Sylow 3 G) (t' w : G), zpowers t ≤ (P3 : Subgroup G) ∧ (P3 : Subgroup G) ≤ centralizer {t} ∧ IsMulCommutative P3 ∧ (∀ x ∈ (P3 : Subgroup G), x ^ 3 = 1) ∧ t' ∈ (P3 : Subgroup G) ∧ t' ∉ zpowers t ∧ w ∈ centralizer {t} ∧ w * t' * w⁻¹ = t'⁻¹ ∧ (∀ n ∈ normalizer (P3 : Set G), (zpowers t).map (conj n).toMonoidHom = zpowers t ∨ (zpowers t).map (conj n).toMonoidHom = zpowers t') ∧ (∃ n ∈ normalizer (P3 : Set G), (zpowers t).map (conj n).toMonoidHom = zpowers t') := by
 let N := normalizer (zpowers t : Set G); let T : Subgroup N := (zpowers t).subgroupOf N; have hTnorm : T.Normal := ⟨fun ⟨x, _⟩ hx ⟨_, hg⟩ => (mem_normalizer_iff.mp hg x).mp hx⟩; have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨eN⟩ := quot_N_iso_S5 hG s t hs hcs ht htc hle hN360; let π : N →* Perm (Fin 5) := eN.toMonoidHom.comp (mk' T); have hπ : Surjective π := eN.surjective.comp (mk'_surjective T)
 have hπ_ker : π.ker = T := by
   ext x
   change eN (mk' T x) = 1 ↔ x ∈ T; rw [map_eq_one_iff eN eN.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
 have hT3 : Nat.card T = 3 := by
   rw [card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv, card_zpowers, ht]
 have hker3 : Nat.card π.ker = 3 := hπ_ker ▸ hT3; let Mtilde : Subgroup N := (A5).comap π
 have hMt180 : Nat.card Mtilde = 180 := by
   rw [card_comap_of_surj π hπ, hker3, card_alternatingGroup_5]
 have hCleN : centralizer {t} ≤ N := by
   rw [← centralizer_zpowers_eq]; exact centralizer_le_normalizer _
 let CN : Subgroup N := (centralizer {t}).subgroupOf N
 have hCN_card : Nat.card CN = Nat.card (centralizer {t}) :=
   card_congr (subgroupOfEquivOfLe hCleN).toEquiv
 have hCN_idx : CN.index ∣ 2 := by
   have key := Subgroup.card_dvd_of_injective _
     (QuotientGroup.kerLift_injective (zpowers t).normalizerMonoidHom)
   rw [normalizerMonoidHom_ker, centralizer_zpowers_eq, IsCyclic.card_mulAut, card_zpowers, ht, Nat.totient_prime (by norm_num)] at key; exact key
 have hT_le_CN : T ≤ CN := fun x hx =>
   (zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) hx
 have hMt_le_CN : Mtilde ≤ CN :=
   comap_A5_le_of_index_dvd_two π hπ hker3 CN hCN_idx (hπ_ker ▸ hT_le_CN)
 have hG3fac : (Nat.card G).factorization 3 = 2 := by
   rw [hG, show (20160 : ℕ) = 3 ^ 2 * 2240 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2240)]
 have hMt3fac : (Nat.card Mtilde).factorization 3 = 2 := by
   rw [hMt180, show (180 : ℕ) = 3 ^ 2 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 let P3Mt : Sylow 3 Mtilde := default
 have hP3Mt9 : Nat.card (P3Mt : Subgroup Mtilde) = 9 := by rw [P3Mt.card_eq_multiplicity, hMt3fac]; norm_num
 let P3N : Subgroup N := (P3Mt : Subgroup Mtilde).map Mtilde.subtype
 have hP3N9 : Nat.card P3N = 9 :=
   (card_congr (((P3Mt : Subgroup Mtilde).equivMapOfInjective _ Mtilde.subtype_injective).toEquiv.symm)).trans hP3Mt9
 let P3G : Subgroup G := P3N.map N.subtype
 have hP3G9 : Nat.card P3G = 9 :=
   (card_congr ((P3N.equivMapOfInjective _ N.subtype_injective).toEquiv.symm)).trans hP3N9
 let P3 : Sylow 3 G := Sylow.ofCard P3G (by rw [hP3G9, hG3fac]; norm_num)
 have hP3_comm : IsMulCommutative P3 :=
   isMulCommutative_of_card_prime_sq (p := 3) (by change Nat.card P3G = 3 ^ 2; rw [hP3G9]; norm_num)
 have hP3_le_C : (P3 : Subgroup G) ≤ centralizer {t} := by
   rintro _ ⟨x, ⟨y, _, rfl⟩, rfl⟩; exact hMt_le_CN y.2
 have ht_le_P3 : zpowers t ≤ (P3 : Subgroup G) := by
   have hTleMt : T ≤ Mtilde := fun x hx => by
     change π x ∈ A5; rw [← hπ_ker] at hx; rw [mem_ker.mp hx]; exact one_mem _
   let TMt : Subgroup Mtilde := T.subgroupOf Mtilde
   have hTMt_pg : IsPGroup 3 TMt := IsPGroup.of_card (n := 1) (by
     rw [card_congr (subgroupOfEquivOfLe hTleMt).toEquiv, hT3, pow_one])
   have hTMt_norm : TMt.Normal := Subgroup.normal_subgroupOf; obtain ⟨Q3, hQ3⟩ := hTMt_pg.exists_le_sylow; obtain ⟨u, hu⟩ := MulAction.exists_smul_eq Mtilde Q3 P3Mt
   have hTMt_le : TMt ≤ P3Mt := by
     intro x hx
     have h1 : u⁻¹ * x * u ∈ TMt := by simpa using hTMt_norm.conj_mem x hx u⁻¹
     have h2 : x ∈ (u • Q3 : Sylow 3 Mtilde) := ⟨u⁻¹ * x * u, hQ3 h1, by
       change u * (u⁻¹ * x * u) * u⁻¹ = x; group⟩
     rwa [hu] at h2
   rintro _ ⟨k, rfl⟩; have htN : t ^ k ∈ N := le_normalizer ⟨k, rfl⟩; have htT : (⟨t ^ k, htN⟩ : N) ∈ T := ⟨k, rfl⟩; exact ⟨⟨t ^ k, htN⟩, ⟨⟨⟨t ^ k, htN⟩, hTleMt htT⟩, hTMt_le htT, rfl⟩, rfl⟩
 have hT_le_P3N : T ≤ P3N := by
   intro x hx; obtain ⟨y, hy, hyx⟩ := ht_le_P3 hx; rwa [Subtype.ext hyx] at hy
 have hcomap_P3N : (P3N.map π).comap π = P3N := by
   ext x; simp only [Subgroup.mem_comap, mem_map]
   constructor
   · rintro ⟨y, hy, hxy⟩
     have hdiff : x * y⁻¹ ∈ T := by
       rw [← hπ_ker, mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
     have := mul_mem (hT_le_P3N hdiff) hy; simpa [mul_assoc] using this
   · intro hx; exact ⟨x, hx, rfl⟩
 have hπP3_card : Nat.card (P3N.map π) = 3 := by
   have h1 := card_comap_of_surj π hπ (P3N.map π); rw [hcomap_P3N, hP3N9, hker3] at h1; omega
 obtain ⟨x3, hx3_ord⟩ := exists_prime_orderOf_dvd_card' (G := P3N.map π) 3 (by rw [hπP3_card])
 have hx3_ne : (x3 : Perm (Fin 5)) ≠ 1 := fun h => by
   have : orderOf (x3 : Perm (Fin 5)) = 1 := h ▸ orderOf_one; rw [orderOf_coe, hx3_ord] at this; omega
 have hx3_3 : (x3 : Perm (Fin 5)) ^ 3 = 1 := by
   have : orderOf (x3 : Perm (Fin 5)) = 3 := by rw [orderOf_coe, hx3_ord]
   exact this ▸ pow_orderOf_eq_one _
 have hx3_gen : zpowers (x3 : Perm (Fin 5)) = P3N.map π :=
   eq_of_le_of_card_ge (zpowers_le.mpr x3.2)
     (by rw [card_zpowers, orderOf_coe, hx3_ord, hπP3_card])
 obtain ⟨_, hcent6, hcentA3, w5, hw5_sq, hw5_inv⟩ := perm5_order3_facts x3.1 hx3_ne hx3_3; obtain ⟨wN, hwN_π⟩ := hπ w5.1
 have hwN_Mt : wN ∈ Mtilde := by change π wN ∈ A5; rw [hwN_π]; exact w5.2
 have hw_C : (wN : G) ∈ centralizer {t} := hMt_le_CN hwN_Mt
 have hwN_norm_P3N : wN ∈ normalizer (P3N : Set N) := by
   rw [mem_normalizer_iff]; intro x; rw [← hcomap_P3N, Subgroup.mem_comap, Subgroup.mem_comap, map_mul, map_mul, map_inv, hwN_π, ← hx3_gen]; constructor
   · rintro ⟨k, hk⟩
     dsimp only at hk
     have h1 : w5.1 * π x * w5.1⁻¹ = (x3.1) ^ (-k) := by
       rw [← hk, ← conj_zpow, hw5_inv, inv_zpow, zpow_neg]
     exact ⟨-k, h1.symm⟩
   · rintro ⟨k, hk⟩
     dsimp only at hk; have hw5_inv' : w5.1⁻¹ = w5.1 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hw5_sq)
     have h1 : π x = w5.1 * (w5.1 * π x * w5.1⁻¹) * w5.1⁻¹ := by
       calc π x = w5.1⁻¹ * (w5.1 * π x * w5.1⁻¹) * w5.1 := by group
         _ = w5.1 * (w5.1 * π x * w5.1⁻¹) * w5.1⁻¹ := by rw [hw5_inv']
     rw [h1, ← hk, ← conj_zpow, hw5_inv, inv_zpow]; exact inv_mem ⟨k, rfl⟩
 have hw_norm_P3G : (wN : G) ∈ normalizer (P3 : Set G) := by
   intro x; constructor
   · rintro ⟨u, hu, rfl⟩
     exact ⟨wN * u * wN⁻¹, (mem_normalizer_iff.mp hwN_norm_P3N u).mp hu, rfl⟩
   · rintro ⟨u, hu, hux⟩
     have h1 : wN⁻¹ * u * wN ∈ P3N := by
       simpa using (mem_normalizer_iff.mp (inv_mem hwN_norm_P3N) u).mp hu
     refine ⟨wN⁻¹ * u * wN, h1, ?_⟩
     change (wN : G)⁻¹ * (u : G) * (wN : G) = x; change (u : G) = (wN : G) * x * (wN : G)⁻¹ at hux; rw [hux]; group
 obtain ⟨x0, hx0_P3N, hx0_π⟩ : ∃ x0 ∈ P3N, π x0 = x3.1 := x3.2; let t' : G := (x0 : G) * ((wN : G) * (x0 : G) * (wN : G)⁻¹)⁻¹
 have ht'_P3 : t' ∈ (P3 : Subgroup G) := by
   have h1 : wN * x0 * wN⁻¹ ∈ P3N := (mem_normalizer_iff.mp hwN_norm_P3N x0).mp hx0_P3N; exact ⟨x0 * (wN * x0 * wN⁻¹)⁻¹, mul_mem hx0_P3N (inv_mem h1), rfl⟩
 have ht'_not_T : t' ∉ zpowers t := by
   intro h; have hN : x0 * (wN * x0 * wN⁻¹)⁻¹ ∈ T := h; rw [← hπ_ker, mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, hwN_π, hx0_π, hw5_inv, inv_inv] at hN
   have hsq : x3.1 ^ 2 = 1 := by simpa [sq] using hN
   have hd1 : orderOf x3.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
   have hord3 : orderOf x3.1 = 3 := by rw [orderOf_coe, hx3_ord]
   rw [hord3] at hd1; norm_num at hd1
 have hw_inv_t' : (wN : G) * t' * (wN : G)⁻¹ = t'⁻¹ := by
   have hw2_T : wN ^ 2 ∈ T := by rw [← hπ_ker, mem_ker, map_pow, hwN_π, hw5_sq]
   have hw2_comm : Commute ((wN : G) ^ 2) (x0 : G) := by
     have hx0_C : (x0 : G) ∈ centralizer {t} := hP3_le_C ⟨x0, hx0_P3N, rfl⟩
     have hw2_z : (wN : G) ^ 2 ∈ zpowers t := by
       have h1 : ((wN ^ 2 : N) : G) ∈ zpowers t := hw2_T; rwa [Subgroup.coe_pow] at h1
     obtain ⟨k, hk⟩ := hw2_z; rw [← hk]; exact (show Commute t (x0 : G) from (Subgroup.mem_centralizer_singleton_iff.mp hx0_C).symm).zpow_left k
   have hconj2 : (wN : G) * ((wN : G) * (x0 : G) * (wN : G)⁻¹) * (wN : G)⁻¹ = (x0 : G) := by
     calc (wN : G) * ((wN : G) * (x0 : G) * (wN : G)⁻¹) * (wN : G)⁻¹
         = (wN : G) ^ 2 * (x0 : G) * ((wN : G) ^ 2)⁻¹ := by simp [sq, mul_assoc]
       _ = (x0 : G) * (wN : G) ^ 2 * ((wN : G) ^ 2)⁻¹ := by rw [hw2_comm.eq]
       _ = (x0 : G) := by group
   dsimp only [t']
   calc (wN : G) * ((x0 : G) * ((wN : G) * (x0 : G) * (wN : G)⁻¹)⁻¹) * (wN : G)⁻¹
       = ((wN : G) * (x0 : G) * (wN : G)⁻¹) * ((wN : G) * ((wN : G) * (x0 : G) * (wN : G)⁻¹) * (wN : G)⁻¹)⁻¹ := by group
     _ = ((wN : G) * (x0 : G) * (wN : G)⁻¹) * (x0 : G)⁻¹ := by rw [hconj2]
     _ = ((x0 : G) * ((wN : G) * (x0 : G) * (wN : G)⁻¹)⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
 have ht'3 : t' ^ 3 = 1 := by
   have ht'3_T : (x0 * (wN * x0 * wN⁻¹)⁻¹) ^ 3 ∈ T := by
     rw [← hπ_ker, mem_ker, map_pow, map_mul, map_inv, map_mul, map_mul, map_inv, hwN_π, hx0_π, hw5_inv, inv_inv, ← pow_two, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hx3_3, one_pow]
   have ht'3_z : t' ^ 3 ∈ zpowers t := by
     have h1 : (((x0 * (wN * x0 * wN⁻¹)⁻¹) ^ 3 : N) : G) ∈ zpowers t := ht'3_T; simpa [t', Subgroup.coe_pow, coe_mul, coe_inv] using h1
   have hfix : (wN : G) * t' ^ 3 * (wN : G)⁻¹ = t' ^ 3 := by
     obtain ⟨k, hk⟩ := ht'3_z
     have hc : Commute (wN : G) (t' ^ 3) := by
       rw [← hk]; exact (show Commute (wN : G) t from Subgroup.mem_centralizer_singleton_iff.mp hw_C).zpow_right k
     calc (wN : G) * t' ^ 3 * (wN : G)⁻¹ = t' ^ 3 * (wN : G) * (wN : G)⁻¹ := by rw [hc.eq]
       _ = t' ^ 3 := by group
   have hinv : (wN : G) * t' ^ 3 * (wN : G)⁻¹ = (t' ^ 3)⁻¹ := by
     rw [← conj_pow, hw_inv_t', inv_pow]
   have hsq : (t' ^ 3) ^ 2 = 1 := by
     rw [sq]; conv_rhs => rw [← mul_inv_cancel (t' ^ 3)]
     congr 1; exact hfix.symm.trans hinv
   have hd1 : orderOf (t' ^ 3) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
   have hd2 : orderOf (t' ^ 3) ∣ 3 := by
     have := orderOf_dvd_natCard (⟨t' ^ 3, ht'3_z⟩ : zpowers t); rwa [← orderOf_coe, card_zpowers, ht] at this
   exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) hd1 hd2)
 have hP3_exp : ∀ x ∈ (P3 : Subgroup G), x ^ 3 = 1 := by
   have ht'ord : orderOf t' = 3 := by
     have hd : orderOf t' ∣ 3 := orderOf_dvd_of_pow_eq_one ht'3
     rcases (dvd_prime (by norm_num)).mp hd with h1 | h3
     · exact absurd (orderOf_eq_one_iff.mp h1 ▸ one_mem (zpowers t)) ht'_not_T
     · exact h3
   have hdisj : zpowers t ⊓ zpowers t' = ⊥ := by
     apply Subgroup.eq_bot_of_card_eq
     have d1 : Nat.card ((zpowers t ⊓ zpowers t' : Subgroup G)) ∣ 3 := by
       have := card_dvd_of_le (show zpowers t ⊓ zpowers t' ≤ zpowers t from inf_le_left); rwa [card_zpowers, ht] at this
     rcases (dvd_prime (by norm_num)).mp d1 with h1 | h3
     · exact h1
     · exfalso
       have heq : zpowers t ⊓ zpowers t' = zpowers t' :=
         eq_of_le_of_card_ge inf_le_right (by rw [h3, card_zpowers, ht'ord])
       have hmem : t' ∈ zpowers t ⊓ zpowers t' := heq.symm ▸ mem_zpowers t'; exact ht'_not_T hmem.1
   let f : zpowers t × zpowers t' → P3 := fun p =>
     ⟨p.1.1 * p.2.1, mul_mem (ht_le_P3 p.1.2) (zpowers_le.mpr ht'_P3 p.2.2)⟩
   have hfinj : Injective f := by
     rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; have hv : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val h
     have hmem : a₂.1⁻¹ * a₁.1 ∈ zpowers t ⊓ zpowers t' := by
       refine ⟨(zpowers t).mul_mem ((zpowers t).inv_mem a₂.2) a₁.2, ?_⟩
       have : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
         calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
           _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hv]
           _ = b₂.1 * b₁.1⁻¹ := by group
       rw [this]; exact (zpowers t').mul_mem b₂.2 ((zpowers t').inv_mem b₁.2)
     rw [hdisj, mem_bot] at hmem; have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm; rw [ha] at hv; exact Prod.ext ha (Subtype.ext (mul_left_cancel hv))
   have hfbij : Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
     rw [Nat.card_prod, card_zpowers, card_zpowers, ht, ht'ord]; exact hP3G9.symm⟩
   intro x hx; obtain ⟨⟨⟨a, ⟨i, rfl⟩⟩, ⟨b, ⟨j, rfl⟩⟩⟩, hfab⟩ := hfbij.2 ⟨x, hx⟩; have hxeq : x = t ^ i * t' ^ j := (congrArg Subtype.val hfab).symm
   have hcomm_ab : Commute (t ^ i) (t' ^ j) := congrArg Subtype.val
     (hP3_comm.is_comm.comm ⟨t ^ i, ht_le_P3 ⟨i, rfl⟩⟩ ⟨t' ^ j, zpowers_le.mpr ht'_P3 ⟨j, rfl⟩⟩)
   rw [hxeq, hcomm_ab.mul_pow]
   have ht3i : (t ^ i) ^ 3 = 1 := by
     rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht, pow_orderOf_eq_one, one_zpow]
   have ht'3j : (t' ^ j) ^ 3 = 1 := by
     rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht'3, one_zpow]
   rw [ht3i, ht'3j, one_mul]
 have hNNP3 : Nat.card (normalizer (P3 : Set G) ⊓ N : Subgroup G) = 36 :=
   card_norm_P3_inf_N t P3 (hP3_le_C.trans hCleN) ht_le_P3 hP3G9 π hπ hπ_ker hker3
 have hNP3_cases : Nat.card (normalizer (P3 : Set G)) = 72 ∨ Nat.card (normalizer (P3 : Set G)) = 288 :=
   norm_P3_card_72_or_288 hG s t hs hcs hN360 P3 hP3G9 hP3_comm hP3_exp ht_le_P3 hNNP3
 have hCN_ne_top : CN ≠ ⊤ := by
   intro hCN_top
   have hCGt_eq_N : centralizer {t} = N :=
     eq_of_le_of_card_ge hCleN (by rw [← hCN_card, hCN_top, card_top])
   rcases hNP3_cases with hNP72 | hNP288
   · obtain ⟨_, n, hn_P3, hn_map⟩ :=
       orbit_P3_of_card_72 t t' (wN : G) ht P3 hP3G9 hP3_comm hP3_exp ht_le_P3 ht'_P3 ht'_not_T
         hw_C hw_inv_t' hw_norm_P3G hNNP3 hNP72
     have hn_t_in : n * t * n⁻¹ ∈ zpowers t' := hn_map ▸ ⟨t, mem_zpowers t, rfl⟩
     have hw_inv_nt : (wN : G) * (n * t * n⁻¹) * (wN : G)⁻¹ = (n * t * n⁻¹)⁻¹ := by
       obtain ⟨k, hk⟩ := hn_t_in; dsimp only at hk; rw [← hk, ← conj_zpow, hw_inv_t', inv_zpow]
     have hconj_t : (n⁻¹ * (wN : G) * n) * t * (n⁻¹ * (wN : G) * n)⁻¹ = t⁻¹ := by
       calc (n⁻¹ * (wN : G) * n) * t * (n⁻¹ * (wN : G) * n)⁻¹
           = n⁻¹ * ((wN : G) * (n * t * n⁻¹) * (wN : G)⁻¹) * n := by group
         _ = n⁻¹ * (n * t * n⁻¹)⁻¹ * n := by rw [hw_inv_nt]
         _ = t⁻¹ := by group
     have hmem_N : n⁻¹ * (wN : G) * n ∈ N := by
       rw [mem_normalizer_iff]; intro x; constructor
       · rintro ⟨k, rfl⟩; dsimp only; rw [← conj_zpow, hconj_t, inv_zpow]; exact inv_mem ⟨k, rfl⟩
       · rintro ⟨k, hk⟩; dsimp only at hk
         have hconj_inv : (n⁻¹ * (wN : G) * n)⁻¹ * t * (n⁻¹ * (wN : G) * n) = t⁻¹ := by
           calc (n⁻¹ * (wN : G) * n)⁻¹ * t * (n⁻¹ * (wN : G) * n)
               = (n⁻¹ * (wN : G) * n)⁻¹ * ((n⁻¹ * (wN : G) * n) * t * (n⁻¹ * (wN : G) * n)⁻¹)⁻¹ * (n⁻¹ * (wN : G) * n) := by rw [hconj_t, inv_inv]
             _ = t⁻¹ := by group
         have h1 : x = (n⁻¹ * (wN : G) * n)⁻¹ * t ^ k * (n⁻¹ * (wN : G) * n) := by rw [hk]; group
         have h2 : (n⁻¹ * (wN : G) * n)⁻¹ * t ^ k * (n⁻¹ * (wN : G) * n) = ((n⁻¹ * (wN : G) * n)⁻¹ * t * (n⁻¹ * (wN : G) * n)) ^ k := by
           have := (conj_zpow (a := (n⁻¹ * (wN : G) * n)⁻¹) (b := t) (i := k)).symm; simpa using this
         rw [h1, h2, hconj_inv, inv_zpow]; exact inv_mem ⟨k, rfl⟩
     have hcomm : (n⁻¹ * (wN : G) * n) * t = t * (n⁻¹ * (wN : G) * n) := by
       have hmem_C : n⁻¹ * (wN : G) * n ∈ centralizer {t} := hCGt_eq_N.symm ▸ hmem_N; exact Subgroup.mem_centralizer_singleton_iff.mp hmem_C
     have ht_eq_inv : t = t⁻¹ := by
       calc t = (n⁻¹ * (wN : G) * n) * t * (n⁻¹ * (wN : G) * n)⁻¹ := by rw [hcomm]; group
         _ = t⁻¹ := hconj_t
     have ht2 : t ^ 2 = 1 := by
       calc t ^ 2 = t * t := sq t
         _ = t⁻¹ * t := congrArg (· * t) ht_eq_inv
         _ = 1 := inv_mul_cancel t
     have hd : orderOf t ∣ 2 := orderOf_dvd_of_pow_eq_one ht2; rw [ht] at hd; norm_num at hd
   · have hCP3_dvd18 : Nat.card (centralizer (P3 : Set G)) ∣ 18 := by
       have hCP3_le_N : centralizer (P3 : Set G) ≤ N := fun g hg =>
         hCGt_eq_N ▸ Subgroup.mem_centralizer_singleton_iff.mpr
           ((mem_centralizer_iff.mp hg t (ht_le_P3 (mem_zpowers t))).symm)
       have hle_comap : (centralizer (P3 : Set G)).subgroupOf N ≤ (centralizer {x3.1}).comap π := by
         intro g hg; change π g ∈ centralizer {x3.1}; rw [Subgroup.mem_centralizer_singleton_iff]; have hc := mem_centralizer_iff.mp hg (x0 : G) ⟨x0, hx0_P3N, rfl⟩; have hcN : x0 * g = g * x0 := Subtype.ext hc; rw [← hx0_π, ← map_mul, ← map_mul, hcN]
       have h6 : Nat.card (centralizer {x3.1}) = 6 := by
         classical
         have := Fintype.ofFinite (centralizer {x3.1}); rw [card_eq_fintype_card, Fintype.card_subtype]; simpa [Subgroup.mem_centralizer_singleton_iff] using hcent6
       have hd := card_dvd_of_le hle_comap; rw [card_congr (subgroupOfEquivOfLe hCP3_le_N).toEquiv, card_comap_of_surj π hπ, hker3, h6] at hd; exact hd
     have h9dvd : 9 ∣ Nat.card (centralizer (P3 : Set G)) := by
       have hle : (P3 : Subgroup G) ≤ centralizer (P3 : Set G) := fun a ha b hb =>
         congrArg Subtype.val (hP3_comm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
       have := card_dvd_of_le hle; rwa [show Nat.card (P3 : Subgroup G) = 9 from hP3G9] at this
     have hCP3_cases : Nat.card (centralizer (P3 : Set G)) = 9 ∨ Nat.card (centralizer (P3 : Set G)) = 18 := by
       obtain ⟨k, hk⟩ := h9dvd; rw [hk] at hCP3_dvd18; have hk2 : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9) hCP3_dvd18
       rcases (dvd_prime (by norm_num)).mp hk2 with rfl | rfl <;> [left; right] <;> omega
     let fP3 := (P3 : Subgroup G).normalizerMonoidHom
     have hf_ker : Nat.card fP3.ker = Nat.card (centralizer (P3 : Set G)) := by
       rw [normalizerMonoidHom_ker]; exact card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer _)).toEquiv
     have hq := card_congr (QuotientGroup.quotientKerEquivRange fP3).toEquiv; have hm := fP3.ker.card_mul_index; change Nat.card fP3.ker * Nat.card (normalizer ((P3 : Subgroup G) : Set G) ⧸ fP3.ker) = Nat.card (normalizer ((P3 : Subgroup G) : Set G)) at hm; have hNP288' : Nat.card (normalizer ((P3 : Subgroup G) : Set G)) = 288 := hNP288; rw [hq, hf_ker, hNP288'] at hm
     rcases hCP3_cases with h9 | h18
     · have h32 : Nat.card fP3.range = 32 := by rw [h9] at hm; omega
       have haut48 : Nat.card (MulAut P3) = 48 :=
         card_mulAut_C3_sq hP3G9 hP3_comm (fun x => Subtype.ext (hP3_exp x.1 x.2))
       have h32dvd : 32 ∣ 48 := by rw [← h32, ← haut48]; exact card_subgroup_dvd_card fP3.range
       norm_num at h32dvd
     · have h16 : Nat.card fP3.range = 16 := by rw [h18] at hm; omega
       obtain ⟨φ, hφ_in, hφ_inv⟩ := inv_mem_of_card_16_mulAut
         (by change Nat.card P3G = 9; exact hP3G9) hP3_comm (fun x => Subtype.ext (hP3_exp x.1 x.2))
         fP3.range h16
       obtain ⟨g, hg⟩ := hφ_in
       have hgt_inv : (g : G) * t * (g : G)⁻¹ = t⁻¹ := by
         have h1 := congrArg Subtype.val (hφ_inv ⟨t, ht_le_P3 (mem_zpowers t)⟩); rw [← hg] at h1; exact h1
       have hgN : (g : G) ∈ N := by
         rw [mem_normalizer_iff]; intro x; constructor
         · rintro ⟨k, rfl⟩; dsimp only; rw [← conj_zpow, hgt_inv, inv_zpow]; exact inv_mem ⟨k, rfl⟩
         · rintro ⟨k, hk⟩; dsimp only at hk
           have hinv_g : (g : G)⁻¹ * t * (g : G) = t⁻¹ := by
             calc (g : G)⁻¹ * t * (g : G) = (g : G)⁻¹ * ((g : G) * t * (g : G)⁻¹)⁻¹ * (g : G) := by rw [hgt_inv, inv_inv]
               _ = t⁻¹ := by group
           have hx : x = (g : G)⁻¹ * t ^ k * (g : G) := by rw [hk]; group
           have h2 : (g : G)⁻¹ * t ^ k * (g : G) = ((g : G)⁻¹ * t * (g : G)) ^ k := by
             have := (conj_zpow (a := (g : G)⁻¹) (b := t) (i := k)).symm; simpa using this
           rw [hx, h2, hinv_g, inv_zpow]; exact inv_mem ⟨k, rfl⟩
       have hcomm : (g : G) * t = t * (g : G) := Subgroup.mem_centralizer_singleton_iff.mp (hCGt_eq_N ▸ hgN)
       have ht_eq_inv : t = t⁻¹ := by
         calc t = (g : G) * t * (g : G)⁻¹ := by rw [hcomm]; group
           _ = t⁻¹ := hgt_inv
       have ht2 : t ^ 2 = 1 := by
         calc t ^ 2 = t * t := sq t
           _ = t⁻¹ * t := congrArg (· * t) ht_eq_inv
           _ = 1 := inv_mul_cancel t
       have hd : orderOf t ∣ 2 := orderOf_dvd_of_pow_eq_one ht2; rw [ht] at hd; norm_num at hd
 have hCN_eq_Mt : CN = Mtilde := by
   have h180 : Nat.card CN = 180 := by
     have hm := CN.card_mul_index; rw [hN360] at hm
     rcases (dvd_prime (by norm_num)).mp hCN_idx with h1 | h2
     · exfalso; rw [h1, mul_one] at hm
       exact hCN_ne_top (eq_top_of_card_eq _ (by rw [hm, hN360]))
     · rw [h2] at hm; omega
   exact (eq_of_le_of_card_ge hMt_le_CN (by rw [h180, hMt180])).symm
 have hC180 : Nat.card (centralizer {t}) = 180 := by rw [← hCN_card, hCN_eq_Mt, hMt180]
 have hNP3_72 : Nat.card (normalizer (P3 : Set G)) = 72 := by
   rcases hNP3_cases with h72 | h288
   · exact h72
   · exfalso
     have hCP3_le_C : centralizer (P3 : Set G) ≤ centralizer {t} := fun g hg =>
       Subgroup.mem_centralizer_singleton_iff.mpr
         ((mem_centralizer_iff.mp hg t (ht_le_P3 (mem_zpowers t))).symm)
     have hle_Mt : (centralizer (P3 : Set G)).subgroupOf N ≤ Mtilde := by
       rw [← hCN_eq_Mt]; exact fun g hg => hCP3_le_C hg
     have hle_comap : (centralizer (P3 : Set G)).subgroupOf N ≤ (centralizer {x3.1} ⊓ A5).comap π := by
       intro g hg; refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, hle_Mt hg⟩
       have hc := mem_centralizer_iff.mp hg (x0 : G) ⟨x0, hx0_P3N, rfl⟩; have hcN : x0 * g = g * x0 := Subtype.ext hc; rw [← hx0_π, ← map_mul, ← map_mul, hcN]
     have h3 : Nat.card ((centralizer {x3.1} ⊓ A5 : Subgroup (Perm (Fin 5)))) = 3 := by
       have e : (centralizer {x3.1} ⊓ A5 : Subgroup (Perm (Fin 5))) ≃
           {g : A5 // g.1 * x3.1 = x3.1 * g.1} :=
         { toFun := fun g => ⟨⟨g.1, g.2.2⟩, Subgroup.mem_centralizer_singleton_iff.mp g.2.1⟩
           invFun := fun g => ⟨g.1.1, Subgroup.mem_centralizer_singleton_iff.mpr g.2, g.1.2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl }
       rw [card_congr e, card_eq_fintype_card, Fintype.card_subtype]; exact hcentA3
     have hCP3_9 : Nat.card (centralizer (P3 : Set G)) = 9 := by
       have hle9 : Nat.card (centralizer (P3 : Set G)) ≤ 9 := by
         have h2 := le_of_dvd Nat.card_pos (card_dvd_of_le hle_comap); rw [card_comap_of_surj π hπ, hker3, h3, card_congr (subgroupOfEquivOfLe (hCP3_le_C.trans hCleN)).toEquiv] at h2; exact h2
       have hge9 : 9 ≤ Nat.card (centralizer (P3 : Set G)) := by
         have hle : (P3 : Subgroup G) ≤ centralizer (P3 : Set G) := fun a ha b hb =>
           congrArg Subtype.val (hP3_comm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
         have := le_of_dvd Nat.card_pos (card_dvd_of_le hle); rwa [show Nat.card (P3 : Subgroup G) = 9 from hP3G9] at this
       omega
     let fP3 := (P3 : Subgroup G).normalizerMonoidHom
     have hf_ker : Nat.card fP3.ker = 9 := by
       rw [normalizerMonoidHom_ker]; exact (card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer _)).toEquiv).trans hCP3_9
     have hf_range : Nat.card fP3.range = 32 := by
       have hq := card_congr (QuotientGroup.quotientKerEquivRange fP3).toEquiv; have hm := fP3.ker.card_mul_index; change Nat.card fP3.ker * Nat.card (normalizer ((P3 : Subgroup G) : Set G) ⧸ fP3.ker) = Nat.card (normalizer ((P3 : Subgroup G) : Set G)) at hm; have h288' : Nat.card (normalizer ((P3 : Subgroup G) : Set G)) = 288 := h288; rw [hq, hf_ker, h288'] at hm; omega
     have haut48 : Nat.card (MulAut P3) = 48 :=
       card_mulAut_C3_sq hP3G9 hP3_comm (fun x => Subtype.ext (hP3_exp x.1 x.2))
     have h32dvd : 32 ∣ 48 := by rw [← hf_range, ← haut48]; exact card_subgroup_dvd_card fP3.range
     norm_num at h32dvd
 obtain ⟨horb1, horb2⟩ :=
   orbit_P3_of_card_72 t t' (wN : G) ht P3 hP3G9 hP3_comm hP3_exp ht_le_P3 ht'_P3 ht'_not_T
     hw_C hw_inv_t' hw_norm_P3G hNNP3 hNP3_72
 exact ⟨hC180, P3, t', (wN : G), ht_le_P3, hP3_le_C, hP3_comm, hP3_exp, ht'_P3, ht'_not_T, hw_C, hw_inv_t', horb1, horb2⟩
theorem cent_t_split [IsSimpleGroup G] (hG : Nat.card G = 20160) (s t : G)
   (hs : orderOf s = 5) (hcs : Nat.card (centralizer {s}) = 15) (ht : orderOf t = 3)
   (htc : t ∈ centralizer {s})
   (hle : normalizer (zpowers s : Set G) ≤ normalizer (zpowers t : Set G))
   (hN360 : Nat.card (normalizer (zpowers t : Set G)) = 360) :
   Nat.card (centralizer {t}) = 180 ∧ ∃ K : Subgroup G, K ≤ centralizer {t} ∧ Nat.card K = 60 ∧ Nonempty (K ≃* A5) ∧ K ⊓ zpowers t = ⊥ ∧ (∀ K' : Subgroup G, K' ≤ centralizer {t} → Nat.card K' = 60 → K' = K) ∧ (∀ P : Sylow 3 K, ∃ g : G, (zpowers t).map (conj g).toMonoidHom = (P : Subgroup K).map K.subtype) ∧ (∀ X : Subgroup G, (∃ g : G, (zpowers t).map (conj g).toMonoidHom = X) → X ≤ centralizer {t} → X = zpowers t ∨ ∃ P : Sylow 3 K, (P : Subgroup K).map K.subtype = X) := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; obtain ⟨hC180, P3, t', w, ht_le_P3, hP3_le_C, hP3_comm, hP3_exp, ht'_P3, ht'_not_T, hw_C, hw_inv_t', horb1, horb2⟩ := cent_t_card_180_and_P3 hG s t hs hcs ht htc hle hN360; let N := normalizer (zpowers t : Set G); let T : Subgroup N := (zpowers t).subgroupOf N; have hTnorm : T.Normal := ⟨fun ⟨x, _⟩ hx ⟨_, hg⟩ => (mem_normalizer_iff.mp hg x).mp hx⟩; obtain ⟨eN⟩ := quot_N_iso_S5 hG s t hs hcs ht htc hle hN360; let π : N →* Perm (Fin 5) := eN.toMonoidHom.comp (mk' T); have hπ : Surjective π := eN.surjective.comp (mk'_surjective T)
 have hπ_ker : π.ker = T := by
   ext x
   change eN (mk' T x) = 1 ↔ x ∈ T; rw [map_eq_one_iff eN eN.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
 have hT3 : Nat.card T = 3 := by
   rw [card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv, card_zpowers, ht]
 have hker3 : Nat.card π.ker = 3 := hπ_ker ▸ hT3
 have hCleN : centralizer {t} ≤ N := by
   rw [← centralizer_zpowers_eq]; exact centralizer_le_normalizer _
 let CN : Subgroup N := (centralizer {t}).subgroupOf N
 have hCN180 : Nat.card CN = 180 :=
   (card_congr (subgroupOfEquivOfLe hCleN).toEquiv).trans hC180
 have hCN_idx : CN.index ∣ 2 := by
   have hm := CN.card_mul_index; rw [hCN180, hN360] at hm; exact ⟨1, by omega⟩
 have hT_le_CN : T ≤ CN := fun x hx =>
   (zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) hx
 have hCN_eq : CN = (A5).comap π := by
   have hle1 := comap_A5_le_of_index_dvd_two π hπ hker3 CN hCN_idx (hπ_ker ▸ hT_le_CN)
   have h180 : Nat.card ((A5).comap π) = 180 := by
     rw [card_comap_of_surj π hπ, hker3, card_alternatingGroup_5]
   exact (eq_of_le_of_card_ge hle1 (by rw [hCN180, h180])).symm
 let C := centralizer {t}
 let πC : C →* A5 :=
   (π.comp (inclusion hCleN)).codRestrict (A5)
     (fun x => by
       have hx : (⟨x.1, hCleN x.2⟩ : N) ∈ CN := x.2
       rw [hCN_eq] at hx; exact hx)
 have hπC_surj : Surjective πC := by
   rintro ⟨y, hy⟩; obtain ⟨x, hx⟩ := hπ y
   have hxCN : x ∈ CN := by rw [hCN_eq]; change π x ∈ A5; rw [hx]; exact hy
   exact ⟨⟨x.1, hxCN⟩, Subtype.ext hx⟩
 have hπC_ker : πC.ker = (zpowers t).subgroupOf C := by
   ext x
   rw [mem_ker, Subtype.ext_iff]; change π ⟨x.1, hCleN x.2⟩ = 1 ↔ x.1 ∈ zpowers t; rw [← mem_ker, hπ_ker]; rfl
 have hC3fac : (Nat.card C).factorization 3 = 2 := by
   rw [hC180, show (180 : ℕ) = 3 ^ 2 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 have hG3fac : (Nat.card G).factorization 3 = 2 := by
   rw [hG, show (20160 : ℕ) = 3 ^ 2 * 2240 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2240)]
 have hP39 : Nat.card (P3 : Subgroup G) = 9 := by rw [P3.card_eq_multiplicity, hG3fac]; norm_num
 let P3C : Sylow 3 C := Sylow.ofCard ((P3 : Subgroup G).subgroupOf C) (by
   rw [card_congr (subgroupOfEquivOfLe hP3_le_C).toEquiv, hP39, hC3fac]; norm_num)
 have hC_exp3 : ∀ x : C, x ^ 9 = 1 → x ^ 3 = 1 := by
   intro x hx9
   have hpg : IsPGroup 3 (zpowers x) := by
     have hd : orderOf x ∣ 3 ^ 2 := by rw [show (3 ^ 2 : ℕ) = 9 by norm_num]; exact orderOf_dvd_of_pow_eq_one hx9
     obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hd; exact IsPGroup.of_card (n := k) (by rw [card_zpowers, hk])
   obtain ⟨Q3, hQ3⟩ := hpg.exists_le_sylow; obtain ⟨u, hu⟩ := MulAction.exists_smul_eq C Q3 P3C
   have hux : u * x * u⁻¹ ∈ (P3C : Subgroup C) := by
     rw [← hu]; exact ⟨x, hQ3 (mem_zpowers x), rfl⟩
   have h3 : ((u * x * u⁻¹ : C) : G) ^ 3 = 1 := hP3_exp _ hux; have h3' : (u * x * u⁻¹) ^ 3 = 1 := Subtype.ext (by simpa using h3); rw [conj_pow] at h3'
   calc x ^ 3 = u⁻¹ * (u * x ^ 3 * u⁻¹) * u := by group
     _ = 1 := by rw [h3']; group
 obtain ⟨a5, c5, ha5_2, hc5_5, hac5_3, ha5_ne, hc5_ne, hac5_ne⟩ := alt5_gen_2_5_3; obtain ⟨a0, ha0⟩ := hπC_surj a5; obtain ⟨c0, hc0⟩ := hπC_surj c5; let aC : C := a0 ^ 3; let cC : C := c0 ^ 6
 have haC_π : πC aC = a5 := by
   dsimp only [aC]; rw [map_pow, ha0, show a5 ^ 3 = a5 ^ 2 * a5 by group, ha5_2, one_mul]
 have hcC_π : πC cC = c5 := by
   dsimp only [cC]; rw [map_pow, hc0, show c5 ^ 6 = c5 ^ 5 * c5 by group, hc5_5, one_mul]
 have hker_cube : ∀ y : C, πC y = 1 → y ^ 3 = 1 := by
   intro y hy; have hyT : y ∈ (zpowers t).subgroupOf C := hπC_ker ▸ hy; obtain ⟨k, hk⟩ := hyT; change t ^ k = (y : G) at hk; apply Subtype.ext
   change (y : G) ^ 3 = 1; rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht, pow_orderOf_eq_one, one_zpow]
 have haC_2 : aC ^ 2 = 1 := by
   have h1 : (a0 ^ 2) ^ 3 = 1 := hker_cube (a0 ^ 2) (by rw [map_pow, ha0, ha5_2]); dsimp only [aC]; rw [← pow_mul, mul_comm, pow_mul, h1]
 have hcC_5 : cC ^ 5 = 1 := by
   have h1 : (c0 ^ 5) ^ 3 = 1 := hker_cube (c0 ^ 5) (by rw [map_pow, hc0, hc5_5]); dsimp only [cC]
   rw [← pow_mul, show 6 * 5 = 5 * 3 * 2 by norm_num, pow_mul, pow_mul, h1, one_pow]
 have hacC_3 : (aC * cC) ^ 3 = 1 := by
   apply hC_exp3 (aC * cC)
   have h1 : ((aC * cC) ^ 3) ^ 3 = 1 := hker_cube ((aC * cC) ^ 3) (by rw [map_pow, map_mul, haC_π, hcC_π, hac5_3]); rwa [← pow_mul] at h1
 let KC : Subgroup C := Subgroup.closure ({aC, cC} : Set C); have hKC_le60 : Nat.card KC ≤ 60 := card_closure_2_5_3_le_60 aC cC haC_2 hcC_5 hacC_3
 have hA5_gen : Subgroup.closure ({a5, c5} : Set (A5)) = ⊤ := by
   let H := Subgroup.closure ({a5, c5} : Set (A5)); have haH : a5 ∈ H := subset_closure (by simp); have hcH : c5 ∈ H := subset_closure (by simp); have hacH : a5 * c5 ∈ H := mul_mem haH hcH
   have h2 : 2 ∣ Nat.card H := by
     have ho : orderOf a5 = 2 := by
       rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one ha5_2) with h1 | h2
       · exact absurd (orderOf_eq_one_iff.mp h1) ha5_ne
       · exact h2
     have := orderOf_dvd_natCard (⟨a5, haH⟩ : H); rwa [← orderOf_coe, ho] at this
   have h5 : 5 ∣ Nat.card H := by
     have ho : orderOf c5 = 5 := by
       rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hc5_5) with h1 | h5
       · exact absurd (orderOf_eq_one_iff.mp h1) hc5_ne
       · exact h5
     have := orderOf_dvd_natCard (⟨c5, hcH⟩ : H); rwa [← orderOf_coe, ho] at this
   have h3 : 3 ∣ Nat.card H := by
     have ho : orderOf (a5 * c5) = 3 := by
       rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hac5_3) with h1 | h3
       · exact absurd (orderOf_eq_one_iff.mp h1) hac5_ne
       · exact h3
     have := orderOf_dvd_natCard (⟨a5 * c5, hacH⟩ : H); rwa [← orderOf_coe, ho] at this
   have h30 : 30 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
     (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3) h5
   have hd60 : Nat.card H ∣ 60 := card_alternatingGroup_5 ▸ card_subgroup_dvd_card H
   have hcases : Nat.card H = 30 ∨ Nat.card H = 60 := by
     obtain ⟨k, hk⟩ := h30; rw [hk] at hd60; have hk2 : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 30) hd60
     rcases (dvd_prime (by norm_num)).mp hk2 with rfl | rfl <;> [left; right] <;> omega
   rcases hcases with h30' | h60'
   · exfalso
     have hidx2 : H.index = 2 := by have hm := H.card_mul_index; rw [h30', card_alternatingGroup_5] at hm; omega
     have hHn : H.Normal := normal_of_index_eq_two hidx2; have : IsSimpleGroup (A5) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
     rcases hHn.eq_bot_or_eq_top with hb | ht2
     · rw [hb, Subgroup.card_bot] at h30'; omega
     · rw [ht2, card_top, card_alternatingGroup_5] at h30'; omega
   · exact eq_top_of_card_eq _ (by rw [h60', card_alternatingGroup_5])
 have hπKC_surj : Surjective (πC.comp KC.subtype) := by
   intro y; have hy : y ∈ Subgroup.closure ({a5, c5} : Set (A5)) := hA5_gen ▸ mem_top y; refine closure_induction (p := fun y _ => ∃ x : KC, (πC.comp KC.subtype) x = y) ?_ ?_ ?_ ?_ hy
   · rintro z (rfl | rfl)
     · exact ⟨⟨aC, subset_closure (by simp)⟩, haC_π⟩
     · exact ⟨⟨cC, subset_closure (by simp)⟩, hcC_π⟩
   · exact ⟨1, map_one _⟩
   · rintro u v _ _ ⟨x, rfl⟩ ⟨z, rfl⟩; exact ⟨x * z, map_mul _ x z⟩
   · rintro u _ ⟨x, rfl⟩; exact ⟨x⁻¹, map_inv _ x⟩
 have hKC60 : Nat.card KC = 60 := by
   have hge : 60 ≤ Nat.card KC :=
     card_alternatingGroup_5 ▸ Nat.card_le_card_of_surjective _ hπKC_surj
   omega
 have hπKC_bij : Bijective (πC.comp KC.subtype) :=
   (Nat.bijective_iff_surjective_and_card _).mpr ⟨hπKC_surj, by rw [hKC60, card_alternatingGroup_5]⟩
 let K : Subgroup G := KC.map C.subtype; have hKleC : K ≤ C := map_subtype_le KC
 have hK60 : Nat.card K = 60 :=
   (card_congr ((KC.equivMapOfInjective _ C.subtype_injective).toEquiv.symm)).trans hKC60
 have hK_iso : Nonempty (K ≃* A5) :=
   ⟨((KC.equivMapOfInjective _ C.subtype_injective).symm).trans (MulEquiv.ofBijective _ hπKC_bij)⟩
 have hK_disj : K ⊓ zpowers t = ⊥ := by
   apply Subgroup.eq_bot_of_card_eq
   have hsub : (K ⊓ zpowers t).subgroupOf C = (πC.comp KC.subtype).ker.map KC.subtype := by
     ext x
     simp only [mem_subgroupOf, mem_inf, mem_map, mem_ker, MonoidHom.comp_apply, coe_subtype, K]; constructor
     · rintro ⟨⟨y, hy, hyx⟩, hxT⟩
       have hyx' : y = x := Subtype.ext hyx; subst hyx'; refine ⟨⟨y, hy⟩, ?_, rfl⟩
       change πC y = 1; rw [← mem_ker, hπC_ker]; exact hxT
     · rintro ⟨⟨y, hy⟩, hyk, rfl⟩
       have hyT : y ∈ πC.ker := hyk; rw [hπC_ker] at hyT; exact ⟨⟨y, hy, rfl⟩, hyT⟩
   have hker_bot : (πC.comp KC.subtype).ker = ⊥ := (ker_eq_bot_iff _).mpr hπKC_bij.1; have hle : K ⊓ zpowers t ≤ C := inf_le_left.trans hKleC; rw [← card_congr (subgroupOfEquivOfLe hle).toEquiv, hsub, hker_bot, Subgroup.map_bot, Subgroup.card_bot]
 have hKC_norm : KC.Normal := by
   constructor; intro x hx g
   have hg_rep : ∃ k ∈ KC, ∃ z ∈ (zpowers t).subgroupOf C, g = k * z := by
     have hdisjC : KC ⊓ (zpowers t).subgroupOf C = ⊥ := by
       rw [eq_bot_iff]; intro y ⟨hyK, hyT⟩; have : (y : G) ∈ K ⊓ zpowers t := ⟨⟨y, hyK, rfl⟩, hyT⟩; rw [hK_disj, mem_bot] at this; exact mem_bot.mpr (Subtype.ext this)
     let f : KC × (zpowers t).subgroupOf C → C := fun p => p.1.1 * p.2.1
     have hfinj : Injective f := by
       rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hv; dsimp only [f] at hv
       have hmem : a₂.1⁻¹ * a₁.1 ∈ KC ⊓ (zpowers t).subgroupOf C := by
         refine ⟨KC.mul_mem (KC.inv_mem a₂.2) a₁.2, ?_⟩
         have : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
           calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
             _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hv]
             _ = b₂.1 * b₁.1⁻¹ := by group
         rw [this]; exact ((zpowers t).subgroupOf C).mul_mem b₂.2 (((zpowers t).subgroupOf C).inv_mem b₁.2)
       rw [hdisjC, mem_bot] at hmem; have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm; rw [ha] at hv; exact Prod.ext ha (Subtype.ext (mul_left_cancel hv))
     have hT3C : Nat.card ((zpowers t).subgroupOf C) = 3 :=
       (card_congr (subgroupOfEquivOfLe (zpowers_le.mpr
         (Subgroup.mem_centralizer_singleton_iff.mpr rfl))).toEquiv).trans (by rw [card_zpowers, ht])
     have hfbij : Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
       rw [Nat.card_prod, hKC60, hT3C, hC180]⟩
     obtain ⟨⟨⟨k, hk⟩, ⟨z, hz⟩⟩, hkz⟩ := hfbij.2 g; exact ⟨k, hk, z, hz, hkz.symm⟩
   obtain ⟨k, hk, z, hz, rfl⟩ := hg_rep
   have hzx : z * x = x * z := by
     apply Subtype.ext
     obtain ⟨m, hm⟩ := hz; change t ^ m = (z : G) at hm; change (z : G) * (x : G) = (x : G) * (z : G); rw [← hm]; exact ((show Commute (x : G) t from Subgroup.mem_centralizer_singleton_iff.mp x.2).zpow_right m).symm
   have heq : (k * z) * x * (k * z)⁻¹ = k * x * k⁻¹ := by
     calc (k * z) * x * (k * z)⁻¹ = k * (z * x) * z⁻¹ * k⁻¹ := by group
       _ = k * (x * z) * z⁻¹ * k⁻¹ := by rw [hzx]
       _ = k * x * k⁻¹ := by group
   rw [heq]; exact mul_mem (mul_mem hk hx) (inv_mem hk)
 have hQ3_card : Nat.card (C ⧸ KC) = 3 := by
   have hm := KC.card_mul_index; change Nat.card KC * Nat.card (C ⧸ KC) = Nat.card C at hm; rw [hKC60, hC180] at hm; omega
 have hQ3_comm : IsMulCommutative (C ⧸ KC) := (isCyclic_of_prime_card hQ3_card).isMulCommutative
 have hK_uniq : ∀ K' : Subgroup G, K' ≤ C → Nat.card K' = 60 → K' = K := by
   intro K' hK'C hK'60; let K'C : Subgroup C := K'.subgroupOf C; have hK'C60 : Nat.card K'C = 60 := (card_congr (subgroupOfEquivOfLe hK'C).toEquiv).trans hK'60
   have hker_le : K'C ≤ KC := by
     have hdisj' : (πC.comp K'C.subtype).ker = ⊥ := by
       have hd3 : Nat.card (πC.comp K'C.subtype).ker ∣ 3 := by
         have hle1 : ((πC.comp K'C.subtype).ker.map K'C.subtype) ≤ (zpowers t).subgroupOf C := by
           rintro _ ⟨x, hx, rfl⟩; rw [← hπC_ker]; exact hx
         have hc1 : Nat.card ((πC.comp K'C.subtype).ker.map K'C.subtype) = Nat.card (πC.comp K'C.subtype).ker :=
           card_congr (((πC.comp K'C.subtype).ker.equivMapOfInjective _ K'C.subtype_injective).toEquiv.symm)
         have hT3C : Nat.card ((zpowers t).subgroupOf C) = 3 :=
           (card_congr (subgroupOfEquivOfLe (zpowers_le.mpr
             (Subgroup.mem_centralizer_singleton_iff.mpr rfl))).toEquiv).trans (by rw [card_zpowers, ht])
         rw [← hc1, ← hT3C]; exact card_dvd_of_le hle1
       rcases (dvd_prime (by norm_num)).mp hd3 with h1 | h3
       · exact Subgroup.eq_bot_of_card_eq _ h1
       · exfalso
         let f' := πC.comp K'C.subtype; have hq := card_congr (QuotientGroup.quotientKerEquivRange f').toEquiv; have hm := f'.ker.card_mul_index; change Nat.card f'.ker * Nat.card (K'C ⧸ f'.ker) = Nat.card K'C at hm; rw [hq, h3, hK'C60] at hm
         have h20 : Nat.card f'.range = 20 := by omega
         have hidx3 : f'.range.index = 3 := by
           have hm2 := f'.range.card_mul_index; rw [h20, card_alternatingGroup_5] at hm2; omega
         have hne : f'.range ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hidx3; omega
         have : IsSimpleGroup (A5) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]); have hle_perm := card_le_card_of_injective _ (perm_injective f'.range hne); rw [card_perm, card_alternatingGroup_5] at hle_perm; change 60 ≤ f'.range.index.factorial at hle_perm; rw [hidx3] at hle_perm; norm_num at hle_perm
     have hf'_inj : Injective (πC.comp K'C.subtype) := (ker_eq_bot_iff _).mp hdisj'
     have hf'_bij : Bijective (πC.comp K'C.subtype) :=
       (Nat.bijective_iff_injective_and_card _).mpr ⟨hf'_inj, by rw [hK'C60, card_alternatingGroup_5]⟩
     let eK' : K'C ≃* A5 := MulEquiv.ofBijective _ hf'_bij; have : IsSimpleGroup (A5) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
     let q' : A5 →* C ⧸ KC :=
       ((mk' KC).comp K'C.subtype).comp eK'.symm.toMonoidHom
     rcases (inferInstance : q'.ker.Normal).eq_bot_or_eq_top with hb | ht2
     · exfalso
       have hinj : Injective q' := (ker_eq_bot_iff _).mp hb; have hle := card_le_card_of_injective q' hinj; rw [card_alternatingGroup_5, hQ3_card] at hle; omega
     · intro x hx
       have h1 : q' (eK' ⟨x, hx⟩) = 1 := mem_ker.mp (ht2 ▸ mem_top (eK' ⟨x, hx⟩))
       have h2 : mk' KC x = 1 := by
         simpa [q', eK'.symm_apply_apply] using h1
       exact (QuotientGroup.eq_one_iff x).mp h2
   have hK'le : K' ≤ K := fun x hx => ⟨⟨x, hK'C hx⟩, hker_le hx, rfl⟩; exact eq_of_le_of_card_ge hK'le (by rw [hK'60, hK60])
 have ht'_K : t' ∈ K := by
   have ht'_C : t' ∈ C := hP3_le_C ht'_P3; let q : C →* C ⧸ KC := mk' KC; have ht'3 : t' ^ 3 = 1 := hP3_exp t' ht'_P3
   have hcomm_q : q ⟨w, hw_C⟩ * q ⟨t', ht'_C⟩ * (q ⟨w, hw_C⟩)⁻¹ = q ⟨t', ht'_C⟩ := by
     rw [hQ3_comm.is_comm.comm (q ⟨w, hw_C⟩)]; group
   have hinv_q : q ⟨w, hw_C⟩ * q ⟨t', ht'_C⟩ * (q ⟨w, hw_C⟩)⁻¹ = (q ⟨t', ht'_C⟩)⁻¹ := by
     rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]; congr 1; exact Subtype.ext hw_inv_t'
   have hsq : (q ⟨t', ht'_C⟩) ^ 2 = 1 := by
     calc (q ⟨t', ht'_C⟩) ^ 2 = q ⟨t', ht'_C⟩ * q ⟨t', ht'_C⟩ := sq _
       _ = (q ⟨t', ht'_C⟩)⁻¹ * q ⟨t', ht'_C⟩ := congrArg (· * _) (hcomm_q.symm.trans hinv_q)
       _ = 1 := inv_mul_cancel _
   have h3 : (q ⟨t', ht'_C⟩) ^ 3 = 1 := by
     rw [← map_pow]; convert map_one q; exact Subtype.ext ht'3
   have hq1 : q ⟨t', ht'_C⟩ = 1 := orderOf_eq_one_iff.mp
     (eq_one_of_dvd_coprimes (by norm_num) (orderOf_dvd_of_pow_eq_one hsq) (orderOf_dvd_of_pow_eq_one h3))
   exact ⟨⟨t', ht'_C⟩, (QuotientGroup.eq_one_iff _).mp hq1, rfl⟩
 have hK3fac : (Nat.card K).factorization 3 = 1 := by
   rw [hK60, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 have ht'ord : orderOf t' = 3 := by
   have hd : orderOf t' ∣ 3 := orderOf_dvd_of_pow_eq_one (hP3_exp t' ht'_P3)
   rcases (dvd_prime (by norm_num)).mp hd with h1 | h3
   · exact absurd (orderOf_eq_one_iff.mp h1 ▸ one_mem (zpowers t)) ht'_not_T
   · exact h3
 let Pt' : Sylow 3 K := Sylow.ofCard ((zpowers t').subgroupOf K) (by
   rw [card_congr (subgroupOfEquivOfLe (zpowers_le.mpr ht'_K)).toEquiv, card_zpowers, ht'ord, hK3fac, pow_one])
 have hPt'_map : (Pt' : Subgroup K).map K.subtype = zpowers t' :=
   map_subgroupOf_eq_of_le (zpowers_le.mpr ht'_K)
 have hSylowK_conj : ∀ P : Sylow 3 K, ∃ g : G, (zpowers t).map (conj g).toMonoidHom = (P : Subgroup K).map K.subtype := by
   intro P; obtain ⟨n, _, hn⟩ := horb2; obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Pt' P; refine ⟨(k : G) * n, ?_⟩
   rw [← hk]; ext x; simp only [mem_map, coe_toMonoidHom, conj_apply]
   constructor
   · rintro ⟨y, hy, rfl⟩
     have hny : n * y * n⁻¹ ∈ zpowers t' := hn ▸ ⟨y, hy, rfl⟩; have hnyK : (⟨n * y * n⁻¹, zpowers_le.mpr ht'_K hny⟩ : K) ∈ (Pt' : Subgroup K) := hny
     refine ⟨k * ⟨n * y * n⁻¹, zpowers_le.mpr ht'_K hny⟩ * k⁻¹, ⟨_, hnyK, rfl⟩, by change (k : G) * (n * y * n⁻¹) * (k : G)⁻¹ = (k : G) * n * y * ((k : G) * n)⁻¹; group⟩
   · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
     have hu' : (u : G) ∈ zpowers t' := hu; rw [← hn] at hu'; obtain ⟨y, hy, hyu⟩ := hu'; refine ⟨y, hy, ?_⟩
     change (k : G) * n * y * ((k : G) * n)⁻¹ = (k : G) * (u : G) * (k : G)⁻¹; change n * y * n⁻¹ = (u : G) at hyu; rw [← hyu]; group
 have hconj_in_C : ∀ X : Subgroup G, (∃ g : G, (zpowers t).map (conj g).toMonoidHom = X) → X ≤ C → X = zpowers t ∨ ∃ P : Sylow 3 K, (P : Subgroup K).map K.subtype = X := by
   rintro X ⟨g, rfl⟩ hXC
   have hX3 : Nat.card ((zpowers t).map (conj g).toMonoidHom) = 3 := by
     rw [card_congr (((zpowers t).equivMapOfInjective _ (conj g).injective).toEquiv.symm), card_zpowers, ht]
   let XC : Subgroup C := ((zpowers t).map (conj g).toMonoidHom).subgroupOf C
   have hXC_pg : IsPGroup 3 XC := IsPGroup.of_card (n := 1) (by
     rw [card_congr (subgroupOfEquivOfLe hXC).toEquiv, hX3, pow_one])
   obtain ⟨Q3, hQ3⟩ := hXC_pg.exists_le_sylow; obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C Q3 P3C; let X' : Subgroup G := ((zpowers t).map (conj g).toMonoidHom).map (conj (c : G)).toMonoidHom
   have hX'_le_P3 : X' ≤ (P3 : Subgroup G) := by
     rintro _ ⟨x, hx, rfl⟩; have hxQ : (⟨x, hXC hx⟩ : C) ∈ (Q3 : Subgroup C) := hQ3 hx
     have hcx : c * ⟨x, hXC hx⟩ * c⁻¹ ∈ (P3C : Subgroup C) := by
       rw [← hc]; exact ⟨⟨x, hXC hx⟩, hxQ, rfl⟩
     exact hcx
   have hX'_conj : (zpowers t).map (conj ((c : G) * g)).toMonoidHom = X' := by
     ext x; simp only [X', mem_map, coe_toMonoidHom, conj_apply]
     constructor
     · rintro ⟨y, hy, rfl⟩; exact ⟨g * y * g⁻¹, ⟨y, hy, rfl⟩, by group⟩
     · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩
   obtain ⟨n, hn_P3, hn_eq⟩ := burnside_fusion_subgroup P3 hP3_comm (zpowers t) X' ht_le_P3 hX'_le_P3
     ((c : G) * g) hX'_conj
   have hX'_cases := horb1 n hn_P3; rw [hn_eq] at hX'_cases
   rcases hX'_cases with h_eq_t | h_eq_t'
   · left
     ext x
     have hcx : (c : G) * x * (c : G)⁻¹ ∈ zpowers t ↔ x ∈ zpowers t := by
       constructor
       · intro h
         obtain ⟨k, hk⟩ := h
         have hc_comm : Commute (c : G) (t ^ k) :=
           (show Commute (c : G) t from Subgroup.mem_centralizer_singleton_iff.mp c.2).zpow_right k
         have hx_eq : x = t ^ k := by
           calc x = (c : G)⁻¹ * ((c : G) * x * (c : G)⁻¹) * (c : G) := by group
             _ = (c : G)⁻¹ * (t ^ k * (c : G)) := by rw [← hk]; group
             _ = (c : G)⁻¹ * ((c : G) * t ^ k) := by rw [← hc_comm.eq]
             _ = t ^ k := by group
         rw [hx_eq]; exact ⟨k, rfl⟩
       · rintro ⟨k, rfl⟩
         have hc_comm : Commute (c : G) (t ^ k) :=
           (show Commute (c : G) t from Subgroup.mem_centralizer_singleton_iff.mp c.2).zpow_right k
         rw [hc_comm.eq, mul_inv_cancel_right]; exact ⟨k, rfl⟩
     have hmem_iff : x ∈ (zpowers t).map (conj g).toMonoidHom ↔ (c : G) * x * (c : G)⁻¹ ∈ X' := by
       simp only [X', mem_map, coe_toMonoidHom, conj_apply]; constructor
       · intro hx; exact ⟨x, hx, rfl⟩
       · rintro ⟨y, hy, hyx⟩
         have : y = x := by
           calc y = (c : G)⁻¹ * ((c : G) * y * (c : G)⁻¹) * (c : G) := by group
             _ = (c : G)⁻¹ * ((c : G) * x * (c : G)⁻¹) * (c : G) := by rw [hyx]
             _ = x := by group
         rwa [← this]
     rw [hmem_iff, h_eq_t, hcx]
   · right
     have hX_le_K : (zpowers t).map (conj g).toMonoidHom ≤ K := by
       intro x hx; have hcx : (c : G) * x * (c : G)⁻¹ ∈ zpowers t' := h_eq_t' ▸ ⟨x, hx, rfl⟩; have hcxK : (c : G) * x * (c : G)⁻¹ ∈ K := zpowers_le.mpr ht'_K hcx; obtain ⟨y, hy, hyc⟩ := hcxK; have hy_eq : y = c * ⟨x, hXC hx⟩ * c⁻¹ := Subtype.ext hyc
       have hxKC : (⟨x, hXC hx⟩ : C) ∈ KC := by
         have := hKC_norm.conj_mem y hy c⁻¹; rw [hy_eq] at this; simpa [mul_assoc] using this
       exact ⟨⟨x, hXC hx⟩, hxKC, rfl⟩
     refine ⟨Sylow.ofCard (((zpowers t).map (conj g).toMonoidHom).subgroupOf K) (by
       rw [card_congr (subgroupOfEquivOfLe hX_le_K).toEquiv, hX3, hK3fac, pow_one]), ?_⟩
     exact map_subgroupOf_eq_of_le hX_le_K
 exact ⟨hC180, K, hKleC, hK60, hK_iso, hK_disj, hK_uniq, hSylowK_conj, hconj_in_C⟩
end Stage2
/-! ### Stage 3: Commuting Graph on the 56 Conjugates and Orbits of N_G(T0) -/
section Stage3_Alt5
lemma alt5_order3_not_commute :
   ∀ x y : A5, x ≠ 1 → x ^ 3 = 1 → y ≠ 1 → y ^ 3 = 1 → x * y = y * x → y = x ∨ y = x⁻¹ := by
 decide +kernel
lemma alt5_involution_cent_card :
   ∀ z : A5, z ≠ 1 → z ^ 2 = 1 → (univ.filter (fun g : A5 => g * z = z * g)).card = 4 := by
 decide +kernel
lemma alt5_order3_norm_card :
   ∀ x : A5, x ≠ 1 → x ^ 3 = 1 → (univ.filter (fun g : A5 =>
       g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹)).card = 6 := by
 decide +kernel
lemma alt5_exists_order3 :
   ∃ x : A5, x ≠ 1 ∧ x ^ 3 = 1 := by
 decide +kernel
lemma alt5_exists_order5 :
   ∃ x : A5, x ≠ 1 ∧ x ^ 5 = 1 := by
 decide +kernel
lemma alt5_card_sylow3 :
   Nat.card (Sylow 3 (A5)) = 10 := by
 classical
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨x, hxne, hx3⟩ := alt5_exists_order3
 have hxord : orderOf x = 3 := by
   rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hx3) with h1 | h3
   · exact absurd (orderOf_eq_one_iff.mp h1) hxne
   · exact h3
 have hfac : (Nat.card (A5)).factorization 3 = 1 := by
   rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 let P : Sylow 3 (A5) := Sylow.ofCard (zpowers x) (by
   rw [card_zpowers, hxord, hfac, pow_one])
 have hnorm_card : Nat.card (normalizer ((P : Subgroup (A5)) : Set (A5))) = 6 := by
   rw [card_eq_fintype_card]
   have hset : (univ.filter (fun g : A5 =>
       g ∈ normalizer ((P : Subgroup (A5)) : Set (A5)))) = univ.filter (fun g : A5 =>
         g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹) := by
     ext g
     simp only [mem_filter, mem_univ, true_and]; constructor
     · intro hg
       have hmem : g * x * g⁻¹ ∈ zpowers x := (hg x).mp (mem_zpowers x)
       have hne : g * x * g⁻¹ ≠ 1 := fun h => hxne (by
         calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
           _ = g⁻¹ * 1 * g := by rw [h]
           _ = 1 := by group)
       obtain ⟨k, hk⟩ := hmem; change x ^ k = g * x * g⁻¹ at hk
       have hmod : x ^ k = x ^ (k % 3) := by
         have := (zpow_mod_orderOf x k).symm; rwa [hxord] at this
       have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
       rcases hcases with h0 | h1 | h2
       · exfalso; apply hne; rw [← hk, hmod, h0, zpow_zero]
       · left; rw [← hk, hmod, h1, zpow_one]
       · right
         rw [← hk, hmod, h2, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
         calc x ^ 2 = x ^ 3 * x⁻¹ := by group
           _ = 1 * x⁻¹ := by rw [hx3]
           _ = x⁻¹ := one_mul _
     · intro hgx n
       constructor
       · rintro ⟨k, rfl⟩
         rw [← conj_zpow]
         rcases hgx with h1 | h2
         · rw [h1]; exact ⟨k, rfl⟩
         · rw [h2, inv_zpow]; exact inv_mem ⟨k, rfl⟩
       · intro hgn
         have hinv : g⁻¹ * x * g = x ∨ g⁻¹ * x * g = x⁻¹ := by
           rcases hgx with h1 | h2
           · left; calc g⁻¹ * x * g = g⁻¹ * (g * x * g⁻¹) * g := by rw [h1]
               _ = x := by group
           · right; calc g⁻¹ * x * g = g⁻¹ * (g * x * g⁻¹)⁻¹ * g := by rw [h2, inv_inv]
               _ = x⁻¹ := by group
         obtain ⟨k, hk⟩ := hgn; change x ^ k = g * n * g⁻¹ at hk
         have hn : n = (g⁻¹ * x * g) ^ k := by
           calc n = g⁻¹ * (g * n * g⁻¹) * g := by group
             _ = g⁻¹ * x ^ k * g := by rw [← hk]
             _ = (g⁻¹ * x * g) ^ k := (conj_zpow (a := g⁻¹) (b := x) (i := k)).symm
         rw [hn]
         rcases hinv with h1 | h2
         · rw [h1]; exact ⟨k, rfl⟩
         · rw [h2, inv_zpow]; exact inv_mem ⟨k, rfl⟩
   rw [Fintype.card_subtype, hset]; exact alt5_order3_norm_card x hxne hx3
 have hcard : Nat.card (Sylow 3 (A5)) = (normalizer ((P : Subgroup (A5)) : Set (A5))).index :=
   P.card_eq_index_normalizer
 have hm := (normalizer ((P : Subgroup (A5)) : Set (A5))).card_mul_index; rw [hnorm_card, card_alternatingGroup_5] at hm; rw [hcard]; omega
lemma alt5_proper_card_le_12 (H : Subgroup (A5)) (hH : H ≠ ⊤) :
   Nat.card H ≤ 12 := by
 have : IsSimpleGroup (A5) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]); have hle := card_le_card_of_injective _ (perm_injective H hH); rw [card_perm, card_alternatingGroup_5] at hle; change 60 ≤ H.index.factorial at hle
 have hidx5 : 5 ≤ H.index := by
   by_contra hlt; push Not at hlt
   have hfac : H.index.factorial ≤ 24 := by
     have : H.index ≤ 4 := by omega
     exact (Nat.factorial_le this).trans (by norm_num)
   omega
 have hm := H.card_mul_index; rw [card_alternatingGroup_5] at hm
 have hmul : Nat.card H * 5 ≤ 60 := by
   calc Nat.card H * 5 ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hidx5
     _ = 60 := hm
 omega
lemma alt5_proper_sylow3_card (H : Subgroup (A5)) (hH : H ≠ ⊤) :
   let n := Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H }
   (n = 0 ∨ n = 1 ∨ n = 4) ∧ (n = 4 ↔ Nat.card H = 12) ∧ (Nat.card H = 12 → Subgroup.center H = ⊥) := by
 classical
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have hle12 : Nat.card H ≤ 12 := alt5_proper_card_le_12 H hH; have hd60 : Nat.card H ∣ 60 := card_alternatingGroup_5 ▸ card_subgroup_dvd_card H
 have hcard_cases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 5 ∨ Nat.card H = 6 ∨ Nat.card H = 10 ∨ Nat.card H = 12 := by
   have hpos : 0 < Nat.card H := Nat.card_pos
   have : ∀ m : ℕ, m ≤ 12 → 0 < m → m ∣ 60 → m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 10 ∨ m = 12 := by
     intro m hm h0 hd; interval_cases m <;> omega
   exact this (Nat.card H) hle12 hpos hd60
 have hfacA5 : (Nat.card (A5)).factorization 3 = 1 := by
   rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 have hequiv_sylow : ∀ (h3 : 3 ∣ Nat.card H), Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = Nat.card (Sylow 3 H) := by
   intro h3
   have hfacH : (Nat.card H).factorization 3 = 1 := by
     have h9 : ¬ 9 ∣ Nat.card H := by
       intro h9; have := Nat.dvd_trans h9 hd60; norm_num at this
     have hge1 : 1 ≤ (Nat.card H).factorization 3 :=
       Nat.Prime.dvd_iff_one_le_factorization (by norm_num) (Nat.ne_of_gt Nat.card_pos) |>.mp h3
     have hlt2 : (Nat.card H).factorization 3 < 2 := by
       by_contra hge2; push Not at hge2
       have h9' : 3 ^ 2 ∣ Nat.card H :=
         (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (Nat.ne_of_gt Nat.card_pos)).mpr hge2
       exact h9 h9'
     omega
   refine card_congr
     { toFun := fun P => Sylow.ofCard ((P.1 : Subgroup _).subgroupOf H) (by
         rw [card_congr (subgroupOfEquivOfLe P.2).toEquiv, P.1.card_eq_multiplicity, hfacA5, hfacH])
       invFun := fun Q => ⟨Sylow.ofCard ((Q : Subgroup H).map H.subtype) (by
         rw [card_congr (((Q : Subgroup H).equivMapOfInjective _ H.subtype_injective).toEquiv.symm), Q.card_eq_multiplicity, hfacH, hfacA5]), map_subtype_le _⟩
       left_inv := fun P => Subtype.ext (Sylow.ext (by
         change ((P.1 : Subgroup _).subgroupOf H).map H.subtype = (P.1 : Subgroup _)
         exact map_subgroupOf_eq_of_le P.2))
       right_inv := fun Q => Sylow.ext (by
         change ((Q : Subgroup H).map H.subtype).subgroupOf H = (Q : Subgroup H)
         ext x; simp only [mem_subgroupOf, mem_map, coe_subtype, Subtype.coe_inj, exists_eq_right]) }
 have hcenter12 : Nat.card H = 12 → Subgroup.center H = ⊥ := by
   intro hH12; rw [eq_bot_iff]; intro z hz; rw [mem_bot]; by_contra hzne
   have hzdvd : orderOf z ∣ 12 := by
     have := orderOf_dvd_natCard z; rwa [hH12] at this
   have hzgt1 : 1 < orderOf z := by
     have hpos : 0 < orderOf z := orderOf_pos z; have hne1 : orderOf z ≠ 1 := fun h => hzne (orderOf_eq_one_iff.mp h); omega
   have hprime_dvd : 2 ∣ orderOf z ∨ 3 ∣ orderOf z := by
     have : ∀ m : ℕ, m ≤ 12 → 1 < m → m ∣ 12 → 2 ∣ m ∨ 3 ∣ m := by
       intro m hm h1 hd; interval_cases m <;> omega
     exact this (orderOf z) (le_of_dvd (by norm_num) hzdvd) hzgt1 hzdvd
   rcases hprime_dvd with ⟨k, hk⟩ | ⟨k, hk⟩
   · let u : H := z ^ k
     have hu_ord : orderOf u = 2 := by
       rw [orderOf_pow' z (by omega : k ≠ 0), hk, Nat.gcd_eq_right (dvd_mul_left k 2), Nat.mul_div_cancel _ (by omega)]
     have hu_ne : (u : A5) ≠ 1 := fun h => by
       have : u = 1 := Subtype.ext h; rw [this, orderOf_one] at hu_ord; omega
     have hu_sq : (u : A5) ^ 2 = 1 := by
       have : u ^ 2 = 1 := by rw [← hu_ord]; exact pow_orderOf_eq_one u
       exact_mod_cast congrArg Subtype.val this
     have hu_cent : u ∈ Subgroup.center H := pow_mem hz k
     have hsub : (univ.image (fun x : H => (x : A5))).card ≤ (univ.filter (fun g : A5 =>
           g * (u : A5) = (u : A5) * g)).card := by
       apply card_le_card
       intro g hg; simp only [mem_image, mem_univ, true_and] at hg; obtain ⟨x, rfl⟩ := hg; simp only [mem_filter, mem_univ, true_and]; have hcomm := Subgroup.mem_center_iff.mp hu_cent x; exact congrArg Subtype.val hcomm
     rw [card_image_of_injective _ Subtype.val_injective, card_univ, ← card_eq_fintype_card, hH12, alt5_involution_cent_card _ hu_ne hu_sq] at hsub; omega
   · let u : H := z ^ k
     have hu_ord : orderOf u = 3 := by
       rw [orderOf_pow' z (by omega : k ≠ 0), hk, Nat.gcd_eq_right (dvd_mul_left k 3), Nat.mul_div_cancel _ (by omega)]
     have hu_ne : (u : A5) ≠ 1 := fun h => by
       have : u = 1 := Subtype.ext h; rw [this, orderOf_one] at hu_ord; omega
     have hu_3 : (u : A5) ^ 3 = 1 := by
       have : u ^ 3 = 1 := by rw [← hu_ord]; exact pow_orderOf_eq_one u
       exact_mod_cast congrArg Subtype.val this
     have hu_cent : u ∈ Subgroup.center H := pow_mem hz k
     have hsub : (univ.image (fun x : H => (x : A5))).card ≤ (univ.filter (fun g : A5 =>
           g * (u : A5) = (u : A5) * g)).card := by
       apply card_le_card
       intro g hg; simp only [mem_image, mem_univ, true_and] at hg; obtain ⟨x, rfl⟩ := hg; simp only [mem_filter, mem_univ, true_and]; have hcomm := Subgroup.mem_center_iff.mp hu_cent x; exact congrArg Subtype.val hcomm
     have hcent3 := (perm5_order3_facts (u : A5).1
       (fun h => hu_ne (Subtype.ext h)) (by exact_mod_cast congrArg Subtype.val hu_3)).2.2.1
     rw [card_image_of_injective _ Subtype.val_injective, card_univ, ← card_eq_fintype_card, hH12] at hsub
     have hfilt_eq : (univ.filter (fun g : A5 =>
         g * (u : A5) = (u : A5) * g)) = univ.filter (fun g : A5 =>
           g.1 * (u : A5).1 = (u : A5).1 * g.1) := by
       ext g; simp [Subtype.ext_iff]
     rw [hfilt_eq, hcent3] at hsub; omega
 have h12_imp_4 : Nat.card H = 12 → Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 4 := by
   intro hH12; rw [hequiv_sylow (by rw [hH12]; norm_num)]
   have hd : Nat.card (Sylow 3 H) ∣ 4 := by
     have h1 := (default : Sylow 3 H).card_dvd_index; have hm := ((default : Sylow 3 H) : Subgroup H).card_mul_index
     have hfacH : (Nat.card H).factorization 3 = 1 := by
       rw [hH12, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
       simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
     rw [(default : Sylow 3 H).card_eq_multiplicity, hfacH, pow_one, hH12] at hm
     have hidx4 : ((default : Sylow 3 H) : Subgroup H).index = 4 := by omega
     rwa [hidx4] at h1
   have hmod : Nat.card (Sylow 3 H) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 H
   have hcases : Nat.card (Sylow 3 H) = 1 ∨ Nat.card (Sylow 3 H) = 4 := by
     have hle4 := le_of_dvd (by norm_num) hd; have hpos : 0 < Nat.card (Sylow 3 H) := Nat.card_pos
     have : ∀ m : ℕ, m ≤ 4 → 0 < m → m ∣ 4 → m % 3 = 1 → m = 1 ∨ m = 4 := by
       intro m hm h0 hd' hmo; interval_cases m <;> omega
     exact this _ hle4 hpos hd hmod
   rcases hcases with h1 | h4
   · exfalso
     let P : Sylow 3 H := default
     have hPnorm : (P : Subgroup H).Normal := by
       have : Subsingleton (Sylow 3 H) := (card_eq_one_iff_unique.mp h1).1; exact Sylow.normal_of_subsingleton P
     have hP3 : Nat.card (P : Subgroup H) = 3 := by
       have hfacH : (Nat.card H).factorization 3 = 1 := by
         rw [hH12, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
         simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
       rw [P.card_eq_multiplicity, hfacH, pow_one]
     obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card' (G := (P : Subgroup H)) 3 (by rw [hP3])
     have hxne : ((x : H) : A5) ≠ 1 := fun h => by
       have h1' : (x : H) = 1 := Subtype.ext h; have h2' : x = 1 := Subtype.ext h1'; rw [h2', orderOf_one] at hxord; omega
     have hx3 : ((x : H) : A5) ^ 3 = 1 := by
       have h1' : x ^ 3 = 1 := (congrArg (x ^ ·) hxord.symm).trans (pow_orderOf_eq_one x)
       have h2' : (x : H) ^ 3 = 1 := by exact_mod_cast congrArg Subtype.val h1'
       exact_mod_cast congrArg Subtype.val h2'
     have hPeq : (P : Subgroup H) = zpowers (x : H) :=
       (eq_of_le_of_card_ge (zpowers_le.mpr x.2)
         (by rw [card_zpowers, orderOf_coe, hxord, hP3])).symm
     let f : H →* MulAut (P : Subgroup H) :=
       { toFun := fun h =>
           { toFun := fun y => ⟨h * y * h⁻¹, hPnorm.conj_mem y.1 y.2 h⟩
             invFun := fun y => ⟨h⁻¹ * y * h, by simpa using hPnorm.conj_mem y.1 y.2 h⁻¹⟩
             left_inv := fun y => Subtype.ext (by group)
             right_inv := fun y => Subtype.ext (by group)
             map_mul' := fun a b => Subtype.ext (by
               change h * (a.1 * b.1) * h⁻¹ = (h * a.1 * h⁻¹) * (h * b.1 * h⁻¹); group) }
         map_one' := by apply MulEquiv.ext; intro y; apply Subtype.ext; simp
         map_mul' := fun a b => by apply MulEquiv.ext; intro y; apply Subtype.ext; simp [mul_assoc] }
     have hAutP2 : Nat.card (MulAut (P : Subgroup H)) ≤ 2 := by
       let eAut : MulAut (P : Subgroup H) ↪ { y : (P : Subgroup H) // y ≠ 1 } :=
         ⟨fun φ => ⟨φ x, fun h => by
           have := φ.injective (h.trans (map_one φ).symm)
           rw [this, orderOf_one] at hxord; omega⟩, fun φ₁ φ₂ h => by
           apply MulEquiv.ext; intro y
           have hy : (y : H) ∈ zpowers (x : H) := hPeq ▸ y.2; obtain ⟨k, hk⟩ := hy; have hy_eq : y = x ^ k := Subtype.ext (by simpa using hk.symm); have hφ : φ₁ x = φ₂ x := congrArg Subtype.val h
           rw [hy_eq, map_zpow, map_zpow, hφ]⟩
       have hle := card_le_card_of_injective _ eAut.injective
       have hne_card : Nat.card { y : (P : Subgroup H) // y ≠ 1 } = 2 := by
         rw [card_eq_fintype_card, Fintype.card_subtype_compl, show Fintype.card { y : (P : Subgroup H) // y = 1 } = 1 from Fintype.card_unique, ← card_eq_fintype_card, hP3]
       omega
     have hker_ge6 : 6 ≤ Nat.card f.ker := by
       have hm := f.ker.card_mul_index; rw [hH12] at hm
       have hidx : f.ker.index ≤ 2 := by
         have h1 : f.ker.index = Nat.card f.range :=
           (card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv)
         rw [h1]; exact (le_of_dvd Nat.card_pos (card_subgroup_dvd_card f.range)).trans hAutP2
       have hmul : Nat.card f.ker * 2 ≥ 12 := by
         calc 12 = Nat.card f.ker * f.ker.index := hm.symm
           _ ≤ Nat.card f.ker * 2 := Nat.mul_le_mul_left _ hidx
       omega
     have hsub : (univ.image (fun g : f.ker => ((g : H) : A5))).card ≤ (univ.filter (fun g : A5 =>
           g.1 * ((x : H) : A5).1 = ((x : H) : A5).1 * g.1)).card := by
       apply card_le_card
       intro g hg; simp only [mem_image, mem_univ, true_and] at hg; obtain ⟨u, rfl⟩ := hg; simp only [mem_filter, mem_univ, true_and]; have hu : f u.1 = 1 := u.2
       have hxfix : f u.1 x = x := by rw [hu]; rfl
       have hmul_eq : u.1 * (x : H) * u.1⁻¹ = (x : H) := congrArg Subtype.val hxfix
       have hcomm : u.1 * (x : H) = (x : H) * u.1 := by
         calc u.1 * (x : H) = (u.1 * (x : H) * u.1⁻¹) * u.1 := by group
           _ = (x : H) * u.1 := by rw [hmul_eq]
       exact congrArg (fun a : H => a.1.1) hcomm
     have hinj : Injective (fun g : f.ker => ((g : H) : A5)) :=
       Subtype.val_injective.comp Subtype.val_injective
     rw [card_image_of_injective _ hinj, card_univ, ← card_eq_fintype_card] at hsub
     have hcent3 := (perm5_order3_facts ((x : H) : A5).1
       (fun h => hxne (Subtype.ext h)) (by exact_mod_cast congrArg Subtype.val hx3)).2.2.1
     rw [hcent3] at hsub; omega
   · exact h4
 have hmain : (Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 0 ∨ Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 1 ∨ Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 4) ∧ (Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 4 ↔ Nat.card H = 12) := by
   have hnot3 : ¬ 3 ∣ Nat.card H → Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 0 := by
     intro hnd
     have : IsEmpty { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } :=
       ⟨fun P => hnd (by
         have hP3 : Nat.card (P.1 : Subgroup (A5)) = 3 := by
           rw [P.1.card_eq_multiplicity, hfacA5, pow_one]
         rw [← hP3]; exact card_dvd_of_le P.2)⟩
     rw [card_eq_fintype_card, Fintype.card_eq_zero]
   rcases hcard_cases with h | h | h | h | h | h | h | h
   · have h0 := hnot3 (by omega); exact ⟨Or.inl h0, by omega⟩
   · have h0 := hnot3 (by omega); exact ⟨Or.inl h0, by omega⟩
   · have h1 : Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 1 := by
       rw [hequiv_sylow (by omega)]; have hd := (default : Sylow 3 H).card_dvd_index; have hm := ((default : Sylow 3 H) : Subgroup H).card_mul_index
       have hfacH : (Nat.card H).factorization 3 = 1 := by
         rw [h, Nat.Prime.factorization (by norm_num)]; simp
       rw [(default : Sylow 3 H).card_eq_multiplicity, hfacH, pow_one, h] at hm
       have hidx : ((default : Sylow 3 H) : Subgroup H).index = 1 := by omega
       rw [hidx] at hd; exact Nat.eq_one_of_dvd_one hd
     exact ⟨Or.inr (Or.inl h1), by omega⟩
   · have h0 := hnot3 (by omega); exact ⟨Or.inl h0, by omega⟩
   · have h0 := hnot3 (by omega); exact ⟨Or.inl h0, by omega⟩
   · have h1 : Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 1 := by
       rw [hequiv_sylow (by omega)]; have hd := (default : Sylow 3 H).card_dvd_index; have hm := ((default : Sylow 3 H) : Subgroup H).card_mul_index
       have hfacH : (Nat.card H).factorization 3 = 1 := by
         rw [h, show (6 : ℕ) = 3 * 2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
         simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
       rw [(default : Sylow 3 H).card_eq_multiplicity, hfacH, pow_one, h] at hm
       have hidx : ((default : Sylow 3 H) : Subgroup H).index = 2 := by omega
       rw [hidx] at hd; have hmod := card_sylow_modEq_one 3 H
       rcases (dvd_prime (by norm_num)).mp hd with h1' | h2'
       · exact h1'
       · rw [h2'] at hmod; norm_num [Nat.ModEq] at hmod
     exact ⟨Or.inr (Or.inl h1), by omega⟩
   · have h0 := hnot3 (by omega); exact ⟨Or.inl h0, by omega⟩
   · have h4 := h12_imp_4 h; exact ⟨Or.inr (Or.inr h4), by omega⟩
 exact ⟨hmain.1, hmain.2, hcenter12⟩
noncomputable def sylowMap {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
   {p : ℕ} [Fact p.Prime] (e : A ≃* B) (P : Sylow p A) : Sylow p B :=
 Sylow.ofCard ((P : Subgroup A).map e.toMonoidHom) (by
   rw [card_congr (((P : Subgroup A).equivMapOfInjective _ e.injective).toEquiv.symm), P.card_eq_multiplicity, card_congr e.toEquiv])
noncomputable def sylowEquiv {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
   {p : ℕ} [Fact p.Prime] (e : A ≃* B) : Sylow p A ≃ Sylow p B where
 toFun := sylowMap e
 invFun := sylowMap e.symm
 left_inv P := Sylow.ext (by
   change ((P : Subgroup A).map e.toMonoidHom).map e.symm.toMonoidHom = (P : Subgroup A)
   ext x; simp)
 right_inv Q := Sylow.ext (by
   change ((Q : Subgroup B).map e.symm.toMonoidHom).map e.toMonoidHom = (Q : Subgroup B)
   ext x; simp)
end Stage3_Alt5
section Stage345
open scoped Classical
structure Ctx (G : Type*) [Group G] [Fintype G] [IsSimpleGroup G] where
 hG : Nat.card G = 20160
 s : G
 t : G
 hs : orderOf s = 5
 hcs : Nat.card (centralizer {s}) = 15
 ht : orderOf t = 3
 htc : t ∈ centralizer {s}
 hle : normalizer (zpowers s : Set G) ≤ normalizer (zpowers t : Set G)
 hN360 : Nat.card (normalizer (zpowers t : Set G)) = 360
 hC180 : Nat.card (centralizer {t}) = 180
 K0 : Subgroup G
 hK0_le : K0 ≤ centralizer {t}
 hK0_60 : Nat.card K0 = 60
 hK0_iso : Nonempty (K0 ≃* A5)
 hK0_disj : K0 ⊓ zpowers t = ⊥
 hK0_uniq : ∀ K' : Subgroup G, K' ≤ centralizer {t} → Nat.card K' = 60 → K' = K0
 hSylowK0_conj : ∀ P : Sylow 3 K0, ∃ g : G, (zpowers t).map (conj g).toMonoidHom = (P : Subgroup K0).map K0.subtype
 hconj_in_C0 : ∀ X : Subgroup G, (∃ g : G, (zpowers t).map (conj g).toMonoidHom = X) → X ≤ centralizer {t} → X = zpowers t ∨ ∃ P : Sylow 3 K0, (P : Subgroup K0).map K0.subtype = X
 eN0 : (normalizer (zpowers t : Set G) ⧸
   (zpowers t).subgroupOf (normalizer (zpowers t : Set G))) ≃* Perm (Fin 5)
lemma conj_map_one {G : Type*} [Group G] (H : Subgroup G) :
   H.map (conj (1 : G)).toMonoidHom = H := by
 ext x; simp
lemma conj_map_mul {G : Type*} [Group G] (g h : G) (H : Subgroup G) :
   (H.map (conj h).toMonoidHom).map (conj g).toMonoidHom = H.map (conj (g * h)).toMonoidHom := by
 ext x
 simp only [mem_map, coe_toMonoidHom, conj_apply]; constructor
 · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by group⟩
 · rintro ⟨y, hy, rfl⟩; exact ⟨h * y * h⁻¹, ⟨y, hy, rfl⟩, by group⟩
lemma conj_map_eq_self_iff {G : Type*} [Group G] (g : G) (H : Subgroup G) :
   H.map (conj g).toMonoidHom = H ↔ g ∈ normalizer (H : Set G) := by
 constructor
 · intro h n
   constructor
   · intro hn; rw [← h]; exact ⟨n, hn, rfl⟩
   · intro hgn; rw [← h] at hgn
     obtain ⟨y, hy, hyx⟩ := hgn; dsimp only [coe_toMonoidHom, conj_apply] at hyx
     have : y = n := by
       calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
         _ = g⁻¹ * (g * n * g⁻¹) * g := by rw [hyx]
         _ = n := by group
     rwa [← this]
 · intro hg
   ext x
   simp only [mem_map, coe_toMonoidHom, conj_apply]; constructor
   · rintro ⟨y, hy, rfl⟩; exact (hg y).mp hy
   · intro hx
     refine ⟨g⁻¹ * x * g, (hg (g⁻¹ * x * g)).mpr ?_, by group⟩
     have : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
     rwa [this]
lemma centralizer_zpowers_eq_singleton {G : Type*} [Group G] (x : G) :
   centralizer (zpowers x : Set G) = centralizer {x} := by
 ext g
 simp only [mem_centralizer_iff, SetLike.mem_coe, Set.mem_singleton_iff, forall_eq]; constructor
 · intro h; exact h x (mem_zpowers x)
 · rintro h _ ⟨k, rfl⟩
   exact (show Commute x g from h).zpow_left k
lemma centralizer_conj_map {G : Type*} [Group G] (g : G) (H : Subgroup G) :
   centralizer ((H.map (conj g).toMonoidHom : Subgroup G) : Set G) = (centralizer (H : Set G)).map (conj g).toMonoidHom := by
 ext x
 simp only [mem_centralizer_iff, SetLike.mem_coe, mem_map, coe_toMonoidHom, conj_apply]; constructor
 · intro hx
   refine ⟨g⁻¹ * x * g, ?_, by group⟩
   intro y hy; have h1 := hx (g * y * g⁻¹) ⟨y, hy, rfl⟩
   calc y * (g⁻¹ * x * g) = g⁻¹ * ((g * y * g⁻¹) * x) * g := by group
     _ = g⁻¹ * (x * (g * y * g⁻¹)) * g := by rw [h1]
     _ = (g⁻¹ * x * g) * y := by group
 · rintro ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
   calc (g * y * g⁻¹) * (g * z * g⁻¹) = g * (y * z) * g⁻¹ := by group
     _ = g * (z * y) * g⁻¹ := by rw [hz y hy]
     _ = (g * z * g⁻¹) * (g * y * g⁻¹) := by group
lemma normalizer_conj_map {G : Type*} [Group G] (g : G) (H : Subgroup G) :
   normalizer ((H.map (conj g).toMonoidHom : Subgroup G) : Set G) = (normalizer (H : Set G)).map (conj g).toMonoidHom := by
 ext x
 rw [← conj_map_eq_self_iff]; simp only [mem_map, coe_toMonoidHom, conj_apply]; constructor
 · intro hx
   refine ⟨g⁻¹ * x * g, ?_, by group⟩
   rw [← conj_map_eq_self_iff]
   have h1 : (H.map (conj (g⁻¹ * x * g)).toMonoidHom).map (conj g).toMonoidHom = H.map (conj g).toMonoidHom := by
     rw [conj_map_mul, show g * (g⁻¹ * x * g) = x * g by group, ← conj_map_mul, hx]
   ext y
   have := Subgroup.ext_iff.mp h1 (g * y * g⁻¹); simp only [mem_map, coe_toMonoidHom, conj_apply] at this; constructor
   · intro hy
     have ⟨z, hz, hzy⟩ := this.mp ⟨y, hy, rfl⟩
     have : z = y := by
       calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
         _ = g⁻¹ * (g * y * g⁻¹) * g := by rw [hzy]
         _ = y := by group
     rwa [← this]
   · intro hy
     have ⟨z, hz, hzy⟩ := this.mpr ⟨y, hy, rfl⟩
     have : z = y := by
       calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
         _ = g⁻¹ * (g * y * g⁻¹) * g := by rw [hzy]
         _ = y := by group
     rwa [← this]
 · rintro ⟨z, hz, rfl⟩
   rw [conj_map_mul, show (g * z * g⁻¹) * g = g * z by group, ← conj_map_mul, (conj_map_eq_self_iff z H).mpr hz]
lemma dvd_card_of_orbit_dvd {H α : Type*} [Group H] [Fintype H] [Fintype α]
   [MulAction H α] (S : Finset α) (d : ℕ)
   (hinv : ∀ h : H, ∀ x ∈ S, h • x ∈ S)
   (hd : ∀ x ∈ S, d ∣ (univ.filter (fun y => y ∈ orbit H x)).card) :
   d ∣ S.card := by
 classical
 induction hn : S.card using strong_induction_on generalizing S with
 | _ n ih =>
   by_cases hS : S = ∅
   · rw [← hn, hS]; simp
   · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hS
     let O : Finset α := univ.filter (fun y => y ∈ orbit H x)
     have hO_sub : O ⊆ S := by
       intro y hy; simp only [O, mem_filter, mem_univ, true_and, mem_orbit_iff] at hy; obtain ⟨h, rfl⟩ := hy; exact hinv h x hx
     have hxO : x ∈ O := by
       simp only [O, mem_filter, mem_univ, true_and]; exact MulAction.mem_orbit_self x
     have hO_pos : 0 < O.card := Finset.card_pos.mpr ⟨x, hxO⟩; have hS_split : (S \ O).card + O.card = S.card := card_sdiff_add_card_eq_card hO_sub
     have hlt : (S \ O).card < n := by omega
     have hinv' : ∀ h : H, ∀ y ∈ S \ O, h • y ∈ S \ O := by
       intro h y hy; rw [mem_sdiff] at hy ⊢; refine ⟨hinv h y hy.1, fun hmem => hy.2 ?_⟩
       simp only [O, mem_filter, mem_univ, true_and, mem_orbit_iff] at hmem ⊢; obtain ⟨k, hk⟩ := hmem; refine ⟨h⁻¹ * k, ?_⟩
       rw [mul_smul, hk, inv_smul_smul]
     have hd' : ∀ y ∈ S \ O, d ∣ (univ.filter (fun z => z ∈ orbit H y)).card :=
       fun y hy => hd y (mem_sdiff.mp hy).1
     have hd1 : d ∣ (S \ O).card := ih (S \ O).card hlt (S \ O) hinv' hd' rfl; have hd2 : d ∣ O.card := hd x hx; rw [← hn, ← hS_split]; exact dvd_add hd1 hd2
variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
abbrev Omega (ctx : Ctx G) : Type _ :=
 { X : Subgroup G // ∃ g : G, (zpowers ctx.t).map (conj g).toMonoidHom = X }
noncomputable instance instFintypeOmega (ctx : Ctx G) : Fintype (Omega ctx) :=
 Fintype.ofSurjective
   (fun g : G => (⟨(zpowers ctx.t).map (conj g).toMonoidHom, g, rfl⟩ : Omega ctx))
   (fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩)
def Ctx.T0 (ctx : Ctx G) : Omega ctx :=
 ⟨zpowers ctx.t, 1, conj_map_one _⟩
instance instMulActionOmega (ctx : Ctx G) : MulAction G (Omega ctx) where
 smul g X := ⟨X.1.map (conj g).toMonoidHom, by
   obtain ⟨h, hh⟩ := X.2
   exact ⟨g * h, by rw [← hh, conj_map_mul]⟩⟩
 one_smul X := Subtype.ext (conj_map_one X.1)
 mul_smul g h X := Subtype.ext (conj_map_mul g h X.1).symm
lemma Ctx.smul_val (ctx : Ctx G) (g : G) (X : Omega ctx) :
   (g • X).1 = X.1.map (conj g).toMonoidHom := rfl
lemma Ctx.smul_T0_surj (ctx : Ctx G) (X : Omega ctx) :
   ∃ g : G, g • ctx.T0 = X := by
 obtain ⟨g, hg⟩ := X.2; exact ⟨g, Subtype.ext hg⟩
lemma Ctx.stab_T0 (ctx : Ctx G) :
   stabilizer G ctx.T0 = normalizer (zpowers ctx.t : Set G) := by
 ext g
 change (g • ctx.T0) = ctx.T0 ↔ g ∈ normalizer (zpowers ctx.t : Set G); rw [Subtype.ext_iff]; exact conj_map_eq_self_iff g (zpowers ctx.t)
lemma Ctx.stab_eq_normalizer (ctx : Ctx G) (X : Omega ctx) :
   stabilizer G X = normalizer (X.1 : Set G) := by
 ext g
 change (g • X) = X ↔ g ∈ normalizer (X.1 : Set G); rw [Subtype.ext_iff]; exact conj_map_eq_self_iff g X.1
lemma Ctx.card_Omega (ctx : Ctx G) : Fintype.card (Omega ctx) = 56 := by
 rw [← card_eq_fintype_card]
 have horb : orbit G ctx.T0 = Set.univ := by
   ext X; simp only [Set.mem_univ, iff_true, mem_orbit_iff]
   exact ctx.smul_T0_surj X
 have h1 : Nat.card (Omega ctx) = Nat.card (G ⧸ stabilizer G ctx.T0) := by
   calc Nat.card (Omega ctx) = Nat.card (Set.univ : Set (Omega ctx)) := (card_congr (Equiv.Set.univ _)).symm
     _ = Nat.card (orbit G ctx.T0) := by rw [horb]
     _ = Nat.card (G ⧸ stabilizer G ctx.T0) :=
         card_congr (orbitEquivQuotientStabilizer G ctx.T0)
 rw [h1, ctx.stab_T0]; have hm := (normalizer (zpowers ctx.t : Set G)).card_mul_index; change Nat.card (normalizer (zpowers ctx.t : Set G)) * Nat.card (G ⧸ normalizer (zpowers ctx.t : Set G)) = Nat.card G at hm; rw [ctx.hN360, ctx.hG] at hm; omega
lemma Ctx.card_elem (ctx : Ctx G) (X : Omega ctx) : Nat.card X.1 = 3 := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; change Nat.card ((zpowers ctx.t).map (conj g).toMonoidHom) = 3; rw [card_congr (((zpowers ctx.t).equivMapOfInjective _ (conj g).injective).toEquiv.symm), card_zpowers, ctx.ht]
lemma Ctx.card_norm (ctx : Ctx G) (X : Omega ctx) :
   Nat.card (normalizer (X.1 : Set G)) = 360 := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; change Nat.card (normalizer (((zpowers ctx.t).map (conj g).toMonoidHom : Subgroup G) : Set G)) = 360
 rw [normalizer_conj_map, card_congr (((normalizer (zpowers ctx.t : Set G)).equivMapOfInjective _
     (conj g).injective).toEquiv.symm), ctx.hN360]
lemma Ctx.card_cent (ctx : Ctx G) (X : Omega ctx) :
   Nat.card (centralizer (X.1 : Set G)) = 180 := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; change Nat.card (centralizer (((zpowers ctx.t).map (conj g).toMonoidHom : Subgroup G) : Set G)) = 180
 rw [centralizer_conj_map, card_congr (((centralizer (zpowers ctx.t : Set G)).equivMapOfInjective _
     (conj g).injective).toEquiv.symm), centralizer_zpowers_eq_singleton, ctx.hC180]
lemma Ctx.K0_norm_by_N0 (ctx : Ctx G) (n : G) (hn : n ∈ normalizer (zpowers ctx.t : Set G)) :
   ctx.K0.map (conj n).toMonoidHom = ctx.K0 := by
 apply ctx.hK0_uniq
 · have hCnorm : centralizer (zpowers ctx.t : Set G) = (centralizer (zpowers ctx.t : Set G)).map (conj n).toMonoidHom := by
     rw [← centralizer_conj_map, (conj_map_eq_self_iff n (zpowers ctx.t)).mpr hn]
   rw [← centralizer_zpowers_eq_singleton, hCnorm]; exact map_mono (centralizer_zpowers_eq_singleton ctx.t ▸ ctx.hK0_le)
 · rw [card_congr ((ctx.K0.equivMapOfInjective _ (conj n).injective).toEquiv.symm), ctx.hK0_60]
noncomputable def Ctx.K (ctx : Ctx G) (X : Omega ctx) : Subgroup G :=
 ctx.K0.map (conj (Classical.choose X.2)).toMonoidHom
lemma Ctx.K_eq_of_conj (ctx : Ctx G) (g : G) (X : Omega ctx)
   (hg : (zpowers ctx.t).map (conj g).toMonoidHom = X.1) :
   ctx.K X = ctx.K0.map (conj g).toMonoidHom := by
 dsimp only [Ctx.K]; let h := Classical.choose X.2; have hh : (zpowers ctx.t).map (conj h).toMonoidHom = X.1 := Classical.choose_spec X.2
 have hgh : g⁻¹ * h ∈ normalizer (zpowers ctx.t : Set G) := by
   rw [← conj_map_eq_self_iff]; rw [← conj_map_mul, hh, ← hg, conj_map_mul, inv_mul_cancel, conj_map_one]
 have hKeq := ctx.K0_norm_by_N0 (g⁻¹ * h) hgh
 calc ctx.K0.map (conj h).toMonoidHom
     = ctx.K0.map (conj (g * (g⁻¹ * h))).toMonoidHom := by rw [mul_inv_cancel_left]
   _ = (ctx.K0.map (conj (g⁻¹ * h)).toMonoidHom).map (conj g).toMonoidHom :=
       (conj_map_mul g (g⁻¹ * h) ctx.K0).symm
   _ = ctx.K0.map (conj g).toMonoidHom := by rw [hKeq]
lemma Ctx.K_T0 (ctx : Ctx G) : ctx.K ctx.T0 = ctx.K0 := by
 rw [ctx.K_eq_of_conj 1 ctx.T0 (conj_map_one _), conj_map_one]
lemma Ctx.K_smul (ctx : Ctx G) (g : G) (X : Omega ctx) :
   ctx.K (g • X) = (ctx.K X).map (conj g).toMonoidHom := by
 obtain ⟨h, rfl⟩ := ctx.smul_T0_surj X
 have h1 : ctx.K (h • ctx.T0) = ctx.K0.map (conj h).toMonoidHom :=
   ctx.K_eq_of_conj h (h • ctx.T0) rfl
 have h2 : ctx.K (g • (h • ctx.T0)) = ctx.K0.map (conj (g * h)).toMonoidHom :=
   ctx.K_eq_of_conj (g * h) (g • (h • ctx.T0)) (by rw [← mul_smul]; rfl)
 rw [h1, h2, conj_map_mul]
lemma Ctx.K_le_cent (ctx : Ctx G) (X : Omega ctx) :
   ctx.K X ≤ centralizer (X.1 : Set G) := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; rw [ctx.K_smul, ctx.K_T0, ctx.smul_val, centralizer_conj_map]; exact map_mono (centralizer_zpowers_eq_singleton ctx.t ▸ ctx.hK0_le)
lemma Ctx.K_card (ctx : Ctx G) (X : Omega ctx) : Nat.card (ctx.K X) = 60 := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; rw [ctx.K_smul, ctx.K_T0, card_congr ((ctx.K0.equivMapOfInjective _ (conj g).injective).toEquiv.symm), ctx.hK0_60]
lemma Ctx.K_iso (ctx : Ctx G) (X : Omega ctx) :
   Nonempty (ctx.K X ≃* A5) := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; obtain ⟨e0⟩ := ctx.hK0_iso; rw [ctx.K_smul, ctx.K_T0]; exact ⟨((ctx.K0.equivMapOfInjective _ (conj g).injective).symm).trans e0⟩
lemma Ctx.K_disj (ctx : Ctx G) (X : Omega ctx) : ctx.K X ⊓ X.1 = ⊥ := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; rw [ctx.K_smul, ctx.K_T0, ctx.smul_val, eq_bot_iff]; rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩; dsimp only [coe_toMonoidHom, conj_apply] at hba
 have hab : b = a := by
   calc b = g⁻¹ * (g * b * g⁻¹) * g := by group
     _ = g⁻¹ * (g * a * g⁻¹) * g := by rw [hba]
     _ = a := by group
 have ha_bot : a ∈ ctx.K0 ⊓ zpowers ctx.t := ⟨ha, hab ▸ hb⟩; rw [ctx.hK0_disj, mem_bot] at ha_bot; simp [ha_bot]
lemma Ctx.cent_order5_card (ctx : Ctx G) (u : G) (hu : orderOf u = 5) :
   Nat.card (centralizer {u}) = 15 :=
 cent_card_order5 ctx.hG ctx.s u ctx.hs hu ctx.hcs
lemma Ctx.eq_of_le_cent_order5 (ctx : Ctx G) {u : G} (hu : orderOf u = 5)
   {X Y : Omega ctx} (hX : X.1 ≤ centralizer {u}) (hY : Y.1 ≤ centralizer {u}) : X = Y := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; let C : Subgroup G := centralizer {u}; have hC15 : Nat.card C = 15 := ctx.cent_order5_card u hu
 have h3fac : (Nat.card C).factorization 3 = 1 := by
   rw [hC15, show (15 : ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 5)]
 let PX : Sylow 3 C := Sylow.ofCard (X.1.subgroupOf C) (by
   rw [card_congr (subgroupOfEquivOfLe hX).toEquiv, ctx.card_elem X, h3fac, pow_one])
 let PY : Sylow 3 C := Sylow.ofCard (Y.1.subgroupOf C) (by
   rw [card_congr (subgroupOfEquivOfLe hY).toEquiv, ctx.card_elem Y, h3fac, pow_one])
 have hSyl1 : Nat.card (Sylow 3 C) = 1 := by
   have hd := PX.card_dvd_index; have hm := (PX : Subgroup C).card_mul_index; rw [PX.card_eq_multiplicity, h3fac, pow_one, hC15] at hm
   have hidx5 : (PX : Subgroup C).index = 5 := by omega
   rw [hidx5] at hd; have hmod := card_sylow_modEq_one 3 C
   rcases (dvd_prime (by norm_num)).mp hd with h1 | h5
   · exact h1
   · rw [h5] at hmod; norm_num [Nat.ModEq] at hmod
 have : Subsingleton (Sylow 3 C) := (card_eq_one_iff_unique.mp hSyl1).1; have hPeq : (PX : Subgroup C) = (PY : Subgroup C) := congrArg _ (Subsingleton.elim PX PY); apply Subtype.ext
 calc X.1 = (X.1.subgroupOf C).map C.subtype := (map_subgroupOf_eq_of_le hX).symm
   _ = (Y.1.subgroupOf C).map C.subtype := congrArg (Subgroup.map C.subtype) hPeq
   _ = Y.1 := map_subgroupOf_eq_of_le hY
lemma Ctx.K_ne_of_ne (ctx : Ctx G) {X Y : Omega ctx} (hne : X ≠ Y) :
   ctx.K X ≠ ctx.K Y := by
 intro heq; obtain ⟨e⟩ := ctx.K_iso X; obtain ⟨u5, hu5ne, hu5⟩ := alt5_exists_order5; let uK : ctx.K X := e.symm u5
 have huord : orderOf (uK : G) = 5 := by
   rw [orderOf_coe, ← e.orderOf_eq uK, e.apply_symm_apply]
   rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hu5) with h1 | h5
   · exact absurd (orderOf_eq_one_iff.mp h1) hu5ne
   · exact h5
 have hXle : X.1 ≤ centralizer {(uK : G)} := by
   intro a ha; rw [Subgroup.mem_centralizer_singleton_iff]; exact ctx.K_le_cent X uK.2 a ha
 have hYle : Y.1 ≤ centralizer {(uK : G)} := by
   intro a ha; rw [Subgroup.mem_centralizer_singleton_iff]; have huY : (uK : G) ∈ ctx.K Y := heq ▸ uK.2; exact ctx.K_le_cent Y huY a ha
 exact hne (ctx.eq_of_le_cent_order5 huord hXle hYle)
lemma Ctx.K_inf_lt (ctx : Ctx G) {X Y : Omega ctx} (hne : X ≠ Y) :
   (ctx.K X ⊓ ctx.K Y).subgroupOf (ctx.K X) ≠ ⊤ := by
 intro htop
 have hle : ctx.K X ≤ ctx.K Y := by
   intro x hx; have : (⟨x, hx⟩ : ctx.K X) ∈ (ctx.K X ⊓ ctx.K Y).subgroupOf (ctx.K X) := htop ▸ mem_top _; exact this.2
 have heq : ctx.K X = ctx.K Y :=
   eq_of_le_of_card_ge hle (by rw [ctx.K_card X, ctx.K_card Y])
 exact ctx.K_ne_of_ne hne heq
def Ctx.comm (ctx : Ctx G) (X Y : Omega ctx) : Prop :=
 X ≠ Y ∧ ∀ a ∈ X.1, ∀ b ∈ Y.1, a * b = b * a
lemma Ctx.comm_symm (ctx : Ctx G) {X Y : Omega ctx} :
   ctx.comm X Y ↔ ctx.comm Y X := by
 constructor <;> rintro ⟨hne, hc⟩ <;> exact ⟨hne.symm, fun a ha b hb => (hc b hb a ha).symm⟩
lemma Ctx.comm_irrefl (ctx : Ctx G) (X : Omega ctx) : ¬ ctx.comm X X :=
 fun h => h.1 rfl
lemma Ctx.comm_smul (ctx : Ctx G) (g : G) (X Y : Omega ctx) :
   ctx.comm (g • X) (g • Y) ↔ ctx.comm X Y := by
 constructor
 · rintro ⟨hne, hc⟩
   refine ⟨fun h => hne (by rw [h]), fun a ha b hb => ?_⟩
   have h1 := hc (g * a * g⁻¹) ⟨a, ha, rfl⟩ (g * b * g⁻¹) ⟨b, hb, rfl⟩
   calc a * b = g⁻¹ * ((g * a * g⁻¹) * (g * b * g⁻¹)) * g := by group
     _ = g⁻¹ * ((g * b * g⁻¹) * (g * a * g⁻¹)) * g := by rw [h1]
     _ = b * a := by group
 · rintro ⟨hne, hc⟩
   refine ⟨fun h => hne (MulAction.injective g h), ?_⟩
   rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
   calc (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
     _ = g * (b * a) * g⁻¹ := by rw [hc a ha b hb]
     _ = (g * b * g⁻¹) * (g * a * g⁻¹) := by group
lemma Ctx.comm_iff_sylow3 (ctx : Ctx G) (X Y : Omega ctx) :
   ctx.comm X Y ↔ ∃ P : Sylow 3 (ctx.K X), (P : Subgroup (ctx.K X)).map (ctx.K X).subtype = Y.1 := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨g, rfl⟩ := ctx.smul_T0_surj X; constructor
 · intro hcomm
   have hcomm0 : ctx.comm ctx.T0 (g⁻¹ • Y) := by
     have := (ctx.comm_smul g⁻¹ (g • ctx.T0) Y).mpr hcomm; rwa [inv_smul_smul] at this
   have hleC0 : (g⁻¹ • Y).1 ≤ centralizer {ctx.t} := by
     rw [← centralizer_zpowers_eq_singleton]; intro y hy a ha; exact hcomm0.2 a ha y hy
   rcases ctx.hconj_in_C0 (g⁻¹ • Y).1 (g⁻¹ • Y).2 hleC0 with heq | ⟨P0, hP0⟩
   · exact absurd (Subtype.ext heq.symm) hcomm0.1
   · have hKeq : ctx.K (g • ctx.T0) = ctx.K0.map (conj g).toMonoidHom := by
       rw [ctx.K_smul, ctx.K_T0]
     let eK : ctx.K0 ≃* ctx.K (g • ctx.T0) :=
       { toFun := fun u => ⟨g * u.1 * g⁻¹, hKeq.symm ▸ ⟨u.1, u.2, rfl⟩⟩
         invFun := fun v => ⟨g⁻¹ * v.1 * g, by
           have hv : (v : G) ∈ ctx.K0.map (conj g).toMonoidHom := hKeq ▸ v.2; obtain ⟨u, hu, huv⟩ := hv; dsimp only [coe_toMonoidHom, conj_apply] at huv
           have : g⁻¹ * v.1 * g = u := by rw [← huv]; group
           rwa [this]⟩
         left_inv := fun u => Subtype.ext (by group)
         right_inv := fun v => Subtype.ext (by group)
         map_mul' := fun a b => Subtype.ext (by
           change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
     let P : Sylow 3 (ctx.K (g • ctx.T0)) := sylowMap eK P0; refine ⟨P, ?_⟩
     have h1 : (P : Subgroup (ctx.K (g • ctx.T0))).map (ctx.K (g • ctx.T0)).subtype = ((P0 : Subgroup ctx.K0).map ctx.K0.subtype).map (conj g).toMonoidHom := by
       ext x
       change x ∈ ((P0 : Subgroup ctx.K0).map eK.toMonoidHom).map (ctx.K (g • ctx.T0)).subtype ↔ _; simp only [mem_map, coe_subtype, coe_toMonoidHom, conj_apply]; constructor
       · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
         exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
       · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
         exact ⟨eK u, ⟨u, hu, rfl⟩, rfl⟩
     rw [h1, hP0, ctx.smul_val, conj_map_mul, mul_inv_cancel, conj_map_one]
 · rintro ⟨P, hP⟩
   have hYleK : Y.1 ≤ ctx.K (g • ctx.T0) := hP ▸ map_subtype_le _; have hYleC : Y.1 ≤ centralizer ((g • ctx.T0).1 : Set G) := hYleK.trans (ctx.K_le_cent _); refine ⟨?_, fun a ha b hb => hYleC hb a ha⟩
   intro heq; have hdisj := ctx.K_disj (g • ctx.T0)
   have hle : (g • ctx.T0).1 ≤ ctx.K (g • ctx.T0) ⊓ (g • ctx.T0).1 :=
     le_inf (heq ▸ hYleK) le_rfl
   rw [hdisj] at hle
   have h1 : Nat.card (g • ctx.T0).1 ∣ 1 := by
     simpa [Subgroup.card_bot] using card_dvd_of_le hle
   have h1' : Nat.card (g • ctx.T0).1 = 1 := Nat.eq_one_of_dvd_one h1; have h3 := ctx.card_elem (g • ctx.T0); omega
lemma Ctx.sylow3_K_mem_Omega (ctx : Ctx G) (X : Omega ctx) (P : Sylow 3 (ctx.K X)) :
   ∃ g : G, (zpowers ctx.t).map (conj g).toMonoidHom = (P : Subgroup (ctx.K X)).map (ctx.K X).subtype := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨h, rfl⟩ := ctx.smul_T0_surj X
 have hKeq : ctx.K (h • ctx.T0) = ctx.K0.map (conj h).toMonoidHom := by
   rw [ctx.K_smul, ctx.K_T0]
 let eK : ctx.K0 ≃* ctx.K (h • ctx.T0) :=
   { toFun := fun u => ⟨h * u.1 * h⁻¹, hKeq.symm ▸ ⟨u.1, u.2, rfl⟩⟩
     invFun := fun v => ⟨h⁻¹ * v.1 * h, by
       have hv : (v : G) ∈ ctx.K0.map (conj h).toMonoidHom := hKeq ▸ v.2; obtain ⟨u, hu, huv⟩ := hv; dsimp only [coe_toMonoidHom, conj_apply] at huv
       have : h⁻¹ * v.1 * h = u := by rw [← huv]; group
       rwa [this]⟩
     left_inv := fun u => Subtype.ext (by group)
     right_inv := fun v => Subtype.ext (by group)
     map_mul' := fun a b => Subtype.ext (by
       change h * (a.1 * b.1) * h⁻¹ = (h * a.1 * h⁻¹) * (h * b.1 * h⁻¹); group) }
 let P0 : Sylow 3 ctx.K0 := sylowMap eK.symm P; obtain ⟨k, hk⟩ := ctx.hSylowK0_conj P0; refine ⟨h * k, ?_⟩
 rw [← conj_map_mul, hk]; ext x
 change x ∈ (((P : Subgroup _).map eK.symm.toMonoidHom).map ctx.K0.subtype).map (conj h).toMonoidHom ↔ _; simp only [mem_map, coe_subtype, coe_toMonoidHom, conj_apply]; constructor
 · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
   refine ⟨u, hu, ?_⟩
   change u.1 = h * (h⁻¹ * u.1 * h) * h⁻¹; group
 · rintro ⟨u, hu, rfl⟩
   refine ⟨(eK.symm u).1, ⟨eK.symm u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
   change h * (h⁻¹ * u.1 * h) * h⁻¹ = u.1; group
noncomputable def Ctx.Ncomm (ctx : Ctx G) (X : Omega ctx) : Finset (Omega ctx) :=
 univ.filter (ctx.comm X)
lemma Ctx.mem_Ncomm (ctx : Ctx G) (X Y : Omega ctx) :
   Y ∈ ctx.Ncomm X ↔ ctx.comm X Y := by
 simp [Ctx.Ncomm]
lemma Ctx.card_Ncomm (ctx : Ctx G) (X : Omega ctx) :
   (ctx.Ncomm X).card = 10 := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
 let f : Sylow 3 (ctx.K X) → { Y : Omega ctx // ctx.comm X Y } := fun P =>
   ⟨⟨(P : Subgroup (ctx.K X)).map (ctx.K X).subtype, ctx.sylow3_K_mem_Omega X P⟩, (ctx.comm_iff_sylow3 X _).mpr ⟨P, rfl⟩⟩
 have hfbij : Bijective f := by
   constructor
   · intro P₁ P₂ h
     have hmap : (P₁ : Subgroup (ctx.K X)).map (ctx.K X).subtype = (P₂ : Subgroup (ctx.K X)).map (ctx.K X).subtype :=
       congrArg (fun Z : { Y : Omega ctx // ctx.comm X Y } => Z.1.1) h
     exact Sylow.ext (Subgroup.map_injective (ctx.K X).subtype_injective hmap)
   · rintro ⟨Y, hY⟩
     obtain ⟨P, hP⟩ := (ctx.comm_iff_sylow3 X Y).mp hY; exact ⟨P, Subtype.ext (Subtype.ext hP)⟩
 obtain ⟨e⟩ := ctx.K_iso X
 have h1 : (ctx.Ncomm X).card = Nat.card { Y : Omega ctx // ctx.comm X Y } := by
   rw [card_eq_fintype_card, Ctx.Ncomm, Fintype.card_subtype]
 rw [h1, ← card_congr (Equiv.ofBijective f hfbij), card_congr (sylowEquiv e), alt5_card_sylow3]
lemma Ctx.no_comm_in_Ncomm (ctx : Ctx G) {X Y Z : Omega ctx}
   (hY : ctx.comm X Y) (hZ : ctx.comm X Z) : ¬ ctx.comm Y Z := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; intro hYZ; obtain ⟨PY, hPY⟩ := (ctx.comm_iff_sylow3 X Y).mp hY; obtain ⟨PZ, hPZ⟩ := (ctx.comm_iff_sylow3 X Z).mp hZ; obtain ⟨e⟩ := ctx.K_iso X
 have hY3 : Nat.card (PY : Subgroup (ctx.K X)) = 3 := by
   rw [← card_congr (((PY : Subgroup _).equivMapOfInjective _ (ctx.K X).subtype_injective).toEquiv.symm), hPY, ctx.card_elem Y]
 have hZ3 : Nat.card (PZ : Subgroup (ctx.K X)) = 3 := by
   rw [← card_congr (((PZ : Subgroup _).equivMapOfInjective _ (ctx.K X).subtype_injective).toEquiv.symm), hPZ, ctx.card_elem Z]
 obtain ⟨y, hyord⟩ := exists_prime_orderOf_dvd_card' (G := (PY : Subgroup (ctx.K X))) 3 (by rw [hY3]); obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card' (G := (PZ : Subgroup (ctx.K X))) 3 (by rw [hZ3]); have hy_memY : ((y : ctx.K X) : G) ∈ Y.1 := hPY ▸ ⟨y.1, y.2, rfl⟩; have hz_memZ : ((z : ctx.K X) : G) ∈ Z.1 := hPZ ▸ ⟨z.1, z.2, rfl⟩
 have hcommG : ((y : ctx.K X) : G) * ((z : ctx.K X) : G) = ((z : ctx.K X) : G) * ((y : ctx.K X) : G) :=
   hYZ.2 _ hy_memY _ hz_memZ
 have hcommK : (y : ctx.K X) * (z : ctx.K X) = (z : ctx.K X) * (y : ctx.K X) := Subtype.ext hcommG
 have hcomm5 : e y.1 * e z.1 = e z.1 * e y.1 := by rw [← map_mul, ← map_mul, hcommK]
 have hyne : e y.1 ≠ 1 := fun h => by
   have : y.1 = 1 := e.injective (h.trans (map_one e).symm); have : y = 1 := Subtype.ext this; rw [this, orderOf_one] at hyord; omega
 have hzne : e z.1 ≠ 1 := fun h => by
   have : z.1 = 1 := e.injective (h.trans (map_one e).symm); have : z = 1 := Subtype.ext this; rw [this, orderOf_one] at hzord; omega
 have hy3 : (e y.1) ^ 3 = 1 := by
   rw [← map_pow]; convert map_one e; have h1' : y ^ 3 = 1 := (congrArg (y ^ ·) hyord.symm).trans (pow_orderOf_eq_one y); exact_mod_cast congrArg Subtype.val h1'
 have hz3 : (e z.1) ^ 3 = 1 := by
   rw [← map_pow]; convert map_one e; have h1' : z ^ 3 = 1 := (congrArg (z ^ ·) hzord.symm).trans (pow_orderOf_eq_one z); exact_mod_cast congrArg Subtype.val h1'
 rcases alt5_order3_not_commute (e y.1) (e z.1) hyne hy3 hzne hz3 hcomm5 with heq | hinv
 · have hzy : z.1 = y.1 := e.injective heq
   have hPZ_le : (PZ : Subgroup (ctx.K X)) ≤ (PY : Subgroup (ctx.K X)) := by
     have hgen : (PZ : Subgroup (ctx.K X)) = zpowers z.1 :=
       (eq_of_le_of_card_ge (zpowers_le.mpr z.2)
         (by rw [card_zpowers, orderOf_coe, hzord, hZ3])).symm
     rw [hgen, hzy]; exact zpowers_le.mpr y.2
   have hPeq : (PZ : Subgroup (ctx.K X)) = (PY : Subgroup (ctx.K X)) :=
     eq_of_le_of_card_ge hPZ_le (by rw [hZ3, hY3])
   exact hYZ.1 (Subtype.ext (hPY.symm.trans (congrArg (Subgroup.map (ctx.K X).subtype) hPeq.symm |>.trans hPZ)))
 · have hzy : z.1 = y.1⁻¹ := e.injective (hinv.trans (map_inv e y.1).symm)
   have hPZ_le : (PZ : Subgroup (ctx.K X)) ≤ (PY : Subgroup (ctx.K X)) := by
     have hgen : (PZ : Subgroup (ctx.K X)) = zpowers z.1 :=
       (eq_of_le_of_card_ge (zpowers_le.mpr z.2)
         (by rw [card_zpowers, orderOf_coe, hzord, hZ3])).symm
     rw [hgen, hzy]; exact zpowers_le.mpr (inv_mem y.2)
   have hPeq : (PZ : Subgroup (ctx.K X)) = (PY : Subgroup (ctx.K X)) :=
     eq_of_le_of_card_ge hPZ_le (by rw [hZ3, hY3])
   exact hYZ.1 (Subtype.ext (hPY.symm.trans (congrArg (Subgroup.map (ctx.K X).subtype) hPeq.symm |>.trans hPZ)))
noncomputable def Ctx.commonCount (ctx : Ctx G) (X Y : Omega ctx) : ℕ :=
 (ctx.Ncomm X ∩ ctx.Ncomm Y).card
lemma Ctx.commonCount_symm (ctx : Ctx G) (X Y : Omega ctx) :
   ctx.commonCount X Y = ctx.commonCount Y X := by
 simp [Ctx.commonCount, Finset.inter_comm]
lemma Ctx.commonCount_smul (ctx : Ctx G) (g : G) (X Y : Omega ctx) :
   ctx.commonCount (g • X) (g • Y) = ctx.commonCount X Y := by
 dsimp only [Ctx.commonCount]; refine card_bij (fun Z _ => g⁻¹ • Z) ?_ ?_ ?_
 · intro Z hZ
   simp only [mem_inter, ctx.mem_Ncomm] at hZ ⊢
   exact ⟨by simpa [inv_smul_smul] using (ctx.comm_smul g⁻¹ (g • X) Z).mpr hZ.1,
          by simpa [inv_smul_smul] using (ctx.comm_smul g⁻¹ (g • Y) Z).mpr hZ.2⟩
 · intro Z₁ _ Z₂ _ h; exact MulAction.injective g⁻¹ h
 · intro Z hZ
   refine ⟨g • Z, ?_, inv_smul_smul g Z⟩
   simp only [mem_inter, ctx.mem_Ncomm] at hZ ⊢; exact ⟨(ctx.comm_smul g X Z).mpr hZ.1, (ctx.comm_smul g Y Z).mpr hZ.2⟩
lemma Ctx.commonCount_eq_sylow3_inf (ctx : Ctx G) {X Y : Omega ctx} :
   ctx.commonCount X Y = Nat.card { P : Sylow 3 (ctx.K X) // (P : Subgroup (ctx.K X)) ≤ (ctx.K X ⊓ ctx.K Y).subgroupOf (ctx.K X) } := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; dsimp only [Ctx.commonCount]; rw [← card_coe, ← card_eq_fintype_card]
 refine card_congr (Equiv.ofBijective
   (fun Z : ↥(ctx.Ncomm X ∩ ctx.Ncomm Y) =>
     let hZ := mem_inter.mp Z.2; let P : Sylow 3 (ctx.K X) := Classical.choose ((ctx.comm_iff_sylow3 X Z.1).mp ((ctx.mem_Ncomm X Z.1).mp hZ.1))
     have hP : (P : Subgroup (ctx.K X)).map (ctx.K X).subtype = Z.1.1 :=
       Classical.choose_spec ((ctx.comm_iff_sylow3 X Z.1).mp ((ctx.mem_Ncomm X Z.1).mp hZ.1))
     ⟨P, fun x hx => by
       have hxZ : (x : G) ∈ Z.1.1 := hP ▸ ⟨x, hx, rfl⟩; obtain ⟨QY, hQY⟩ := (ctx.comm_iff_sylow3 Y Z.1).mp ((ctx.mem_Ncomm Y Z.1).mp hZ.2); have hZleKY : Z.1.1 ≤ ctx.K Y := hQY ▸ map_subtype_le _
       exact ⟨x.2, hZleKY hxZ⟩⟩) ?_)
 constructor
 · intro Z₁ Z₂ h
   have hPeq := congrArg Subtype.val h
   have h1 := Classical.choose_spec ((ctx.comm_iff_sylow3 X Z₁.1).mp
     ((ctx.mem_Ncomm X Z₁.1).mp (mem_inter.mp Z₁.2).1))
   have h2 := Classical.choose_spec ((ctx.comm_iff_sylow3 X Z₂.1).mp
     ((ctx.mem_Ncomm X Z₂.1).mp (mem_inter.mp Z₂.2).1))
   apply Subtype.ext; apply Subtype.ext
   rw [← h1, ← h2]; exact congrArg (fun P : Sylow 3 (ctx.K X) => (P : Subgroup _).map (ctx.K X).subtype) hPeq
 · rintro ⟨P, hPle⟩
   let Z : Omega ctx := ⟨(P : Subgroup (ctx.K X)).map (ctx.K X).subtype, ctx.sylow3_K_mem_Omega X P⟩; have hXZ : ctx.comm X Z := (ctx.comm_iff_sylow3 X Z).mpr ⟨P, rfl⟩
   have hZleKY : Z.1 ≤ ctx.K Y := by
     rintro _ ⟨x, hx, rfl⟩; exact (hPle hx).2
   have hYZ : ctx.comm Y Z := by
     have hKY3fac : (Nat.card (ctx.K Y)).factorization 3 = 1 := by
       rw [ctx.K_card Y, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
       simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
     let QY : Sylow 3 (ctx.K Y) := Sylow.ofCard (Z.1.subgroupOf (ctx.K Y)) (by
       rw [card_congr (subgroupOfEquivOfLe hZleKY).toEquiv, ctx.card_elem Z, hKY3fac, pow_one])
     exact (ctx.comm_iff_sylow3 Y Z).mpr ⟨QY, map_subgroupOf_eq_of_le hZleKY⟩
   have hZmem : Z ∈ ctx.Ncomm X ∩ ctx.Ncomm Y :=
     mem_inter.mpr ⟨(ctx.mem_Ncomm X Z).mpr hXZ, (ctx.mem_Ncomm Y Z).mpr hYZ⟩
   refine ⟨⟨Z, hZmem⟩, Subtype.ext ?_⟩
   have hPspec := Classical.choose_spec ((ctx.comm_iff_sylow3 X Z).mp ((ctx.mem_Ncomm X Z).mp (mem_inter.mp hZmem).1)); exact Sylow.ext (Subgroup.map_injective (ctx.K X).subtype_injective hPspec)
lemma Ctx.commonCount_values (ctx : Ctx G) {X Y : Omega ctx} (hne : X ≠ Y) :
   (ctx.commonCount X Y = 0 ∨ ctx.commonCount X Y = 1 ∨ ctx.commonCount X Y = 4) ∧ (ctx.commonCount X Y = 4 ↔ Nat.card (ctx.K X ⊓ ctx.K Y : Subgroup G) = 12) ∧ (Nat.card (ctx.K X ⊓ ctx.K Y : Subgroup G) = 12 → Subgroup.center (ctx.K X ⊓ ctx.K Y : Subgroup G) = ⊥) := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨e⟩ := ctx.K_iso X; let Hsub : Subgroup (ctx.K X) := (ctx.K X ⊓ ctx.K Y).subgroupOf (ctx.K X); let H5 : Subgroup (A5) := Hsub.map e.toMonoidHom
 have hH5_ne : H5 ≠ ⊤ := by
   intro htop
   have hsub_top : Hsub = ⊤ := by
     rw [eq_top_iff]; intro x _; have hx : e x ∈ H5 := htop ▸ mem_top (e x); obtain ⟨y, hy, hyx⟩ := hx; rwa [e.injective hyx] at hy
   exact ctx.K_inf_lt hne hsub_top
 have hcard_H5 : Nat.card H5 = Nat.card (ctx.K X ⊓ ctx.K Y : Subgroup G) := by
   rw [card_congr ((Hsub.equivMapOfInjective _ e.injective).toEquiv.symm), card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv]
 have hn_eq : ctx.commonCount X Y = Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H5 } := by
   rw [ctx.commonCount_eq_sylow3_inf]
   refine card_congr
     { toFun := fun P => ⟨sylowMap e P.1, by
         rintro _ ⟨x, hx, rfl⟩; exact ⟨x, P.2 hx, rfl⟩⟩
       invFun := fun Q => ⟨sylowMap e.symm Q.1, by
         rintro _ ⟨x, hx, rfl⟩; have ⟨y, hy, hyx⟩ := Q.2 hx
         have h1 : e.symm x = y := by rw [← hyx]; exact e.symm_apply_apply y
         change e.symm x ∈ Hsub; rwa [h1]⟩
       left_inv := fun P => Subtype.ext (Sylow.ext (by
         change ((P.1 : Subgroup _).map e.toMonoidHom).map e.symm.toMonoidHom = (P.1 : Subgroup _); ext x
         simp only [mem_map, coe_toMonoidHom]
         exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [e.symm_apply_apply], fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩))
       right_inv := fun Q => Subtype.ext (Sylow.ext (by
         change ((Q.1 : Subgroup _).map e.symm.toMonoidHom).map e.toMonoidHom = (Q.1 : Subgroup _); ext x
         simp only [mem_map, coe_toMonoidHom]
         exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [e.apply_symm_apply], fun hx => ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩)) }
 have hprops := alt5_proper_sylow3_card H5 hH5_ne; rw [← hn_eq, hcard_H5] at hprops; refine ⟨hprops.1, hprops.2.1, fun h12 => ?_⟩
 have hcent5 : Subgroup.center H5 = ⊥ := hprops.2.2 h12
 let eInf : (ctx.K X ⊓ ctx.K Y : Subgroup G) ≃* H5 :=
   ((subgroupOfEquivOfLe (inf_le_left : ctx.K X ⊓ ctx.K Y ≤ ctx.K X)).symm).trans
     (Hsub.equivMapOfInjective e.toMonoidHom e.injective)
 rw [eq_bot_iff]; intro z hz; rw [mem_bot]
 have hez : eInf z ∈ Subgroup.center H5 := by
   rw [Subgroup.mem_center_iff]; intro y; have hcomm := Subgroup.mem_center_iff.mp hz (eInf.symm y); have := congrArg eInf hcomm; simpa [map_mul, eInf.apply_symm_apply] using this
 rw [hcent5, mem_bot] at hez; exact eInf.injective (hez.trans (map_one eInf).symm)
noncomputable def Ctx.rem45 (ctx : Ctx G) : Finset (Omega ctx) :=
 univ.filter (fun X => X ≠ ctx.T0 ∧ ¬ ctx.comm ctx.T0 X)
lemma Ctx.card_rem45 (ctx : Ctx G) : (ctx.rem45).card = 45 := by
 have hdisj : Disjoint ({ctx.T0} : Finset (Omega ctx)) (ctx.Ncomm ctx.T0) := by
   rw [Finset.disjoint_singleton_left, ctx.mem_Ncomm]; exact ctx.comm_irrefl ctx.T0
 have hunion : ctx.rem45 ∪ ({ctx.T0} ∪ ctx.Ncomm ctx.T0) = univ := by
   ext X
   simp only [mem_union, Ctx.rem45, mem_filter, mem_univ, true_and, mem_singleton, ctx.mem_Ncomm, iff_true]
   by_cases h1 : X = ctx.T0
   · exact Or.inr (Or.inl h1)
   · by_cases h2 : ctx.comm ctx.T0 X
     · exact Or.inr (Or.inr h2)
     · exact Or.inl ⟨h1, h2⟩
 have hdisj2 : Disjoint ctx.rem45 ({ctx.T0} ∪ ctx.Ncomm ctx.T0) := by
   rw [disjoint_left]; intro X hX hX2; simp only [Ctx.rem45, mem_filter, mem_univ, true_and] at hX; simp only [mem_union, mem_singleton, ctx.mem_Ncomm] at hX2
   rcases hX2 with rfl | hc
   · exact hX.1 rfl
   · exact hX.2 hc
 have hsum : ctx.rem45.card + (1 + (ctx.Ncomm ctx.T0).card) = Fintype.card (Omega ctx) := by
   calc ctx.rem45.card + (1 + (ctx.Ncomm ctx.T0).card)
       = ctx.rem45.card + ({ctx.T0} ∪ ctx.Ncomm ctx.T0).card := by
           rw [card_union_of_disjoint hdisj, card_singleton]
     _ = (ctx.rem45 ∪ ({ctx.T0} ∪ ctx.Ncomm ctx.T0)).card :=
           (card_union_of_disjoint hdisj2).symm
     _ = Fintype.card (Omega ctx) := by rw [hunion, card_univ]
 rw [ctx.card_Ncomm, ctx.card_Omega] at hsum; omega
lemma Ctx.sum_commonCount_rem45 (ctx : Ctx G) :
   ∑ X ∈ ctx.rem45, ctx.commonCount ctx.T0 X = 90 := by
 have h1 : ∑ X ∈ ctx.rem45, ctx.commonCount ctx.T0 X = ∑ X ∈ ctx.rem45, ∑ Z ∈ ctx.Ncomm ctx.T0, if ctx.comm X Z then 1 else 0 := by
   refine sum_congr rfl fun X _ => ?_
   dsimp only [Ctx.commonCount]; rw [sum_boole, Nat.cast_id]; congr 1; ext Z
   simp only [mem_inter, mem_filter, ctx.mem_Ncomm, ctx.comm_symm (X := X) (Y := Z)]
 rw [h1, sum_comm]
 have h2 : ∀ Z ∈ ctx.Ncomm ctx.T0, (∑ X ∈ ctx.rem45, if ctx.comm X Z then 1 else 0) = 9 := by
   intro Z hZ; rw [sum_boole, Nat.cast_id]
   have hfilt : ctx.rem45.filter (fun X => ctx.comm X Z) = (ctx.Ncomm Z).erase ctx.T0 := by
     ext X
     simp only [mem_filter, Ctx.rem45, mem_univ, true_and, mem_erase, ctx.mem_Ncomm]; constructor
     · rintro ⟨⟨hne, _⟩, hXZ⟩
       exact ⟨hne, (ctx.comm_symm).mp hXZ⟩
     · rintro ⟨hne, hZX⟩
       refine ⟨⟨hne, fun hTX => ?_⟩, (ctx.comm_symm).mp hZX⟩
       exact ctx.no_comm_in_Ncomm ((ctx.mem_Ncomm ctx.T0 Z).mp hZ) hTX hZX
   rw [hfilt, card_erase_of_mem ((ctx.mem_Ncomm Z ctx.T0).mpr
     ((ctx.comm_symm).mp ((ctx.mem_Ncomm ctx.T0 Z).mp hZ))), ctx.card_Ncomm]
 rw [sum_congr rfl h2, sum_const, smul_eq_mul, ctx.card_Ncomm]
lemma Ctx.rem45_stab_facts (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.rem45) :
   let N0 : Subgroup G := normalizer (zpowers ctx.t : Set G); let NX : Subgroup G := N0 ⊓ normalizer (X.1 : Set G)
   (NX ⊓ zpowers ctx.t = ⊥) ∧ (Nat.card NX = 8 ∨ Nat.card NX = 12 ∨ Nat.card NX = 24) ∧ (Nat.card NX = 24 → ctx.commonCount ctx.T0 X ≠ 1) := by
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; simp only [Ctx.rem45, mem_filter, mem_univ, true_and] at hX; let N0 : Subgroup G := normalizer (zpowers ctx.t : Set G); let NX : Subgroup G := N0 ⊓ normalizer (X.1 : Set G); let T : Subgroup N0 := (zpowers ctx.t).subgroupOf N0
 have hTnorm : T.Normal := by
   constructor; intro a ha g
   exact (g.2 a.1).mp ha
 let π : N0 →* Perm (Fin 5) := ctx.eN0.toMonoidHom.comp (mk' T)
 have hπ_ker : π.ker = T := by
   ext x
   change ctx.eN0 ((mk' T) x) = 1 ↔ x ∈ T; rw [map_eq_one_iff ctx.eN0 ctx.eN0.injective]; change x ∈ (mk' T).ker ↔ x ∈ T; rw [ker_mk']
 have hdisj : NX ⊓ zpowers ctx.t = ⊥ := by
   have hd3 : Nat.card (NX ⊓ zpowers ctx.t : Subgroup G) ∣ 3 := by
     rw [← ctx.ht, ← card_zpowers]; exact card_dvd_of_le inf_le_right
   rcases (dvd_prime (by norm_num)).mp hd3 with h1 | h3
   · exact Subgroup.eq_bot_of_card_eq _ h1
   · exfalso
     have hTle : zpowers ctx.t ≤ NX :=
       (eq_of_le_of_card_ge (inf_le_right : NX ⊓ zpowers ctx.t ≤ zpowers ctx.t)
         (by rw [h3, card_zpowers, ctx.ht])) ▸ inf_le_left
     have ht_normX : ctx.t ∈ normalizer (X.1 : Set G) := (hTle (mem_zpowers ctx.t)).2
     have hTX_disj : zpowers ctx.t ⊓ X.1 = ⊥ := by
       have hd : Nat.card (zpowers ctx.t ⊓ X.1 : Subgroup G) ∣ 3 := by
         rw [← ctx.ht, ← card_zpowers]; exact card_dvd_of_le inf_le_left
       rcases (dvd_prime (by norm_num)).mp hd with h1' | h3'
       · exact Subgroup.eq_bot_of_card_eq _ h1'
       · exfalso
         have h1e := eq_of_le_of_card_ge (inf_le_left : zpowers ctx.t ⊓ X.1 ≤ zpowers ctx.t)
           (by rw [h3', card_zpowers, ctx.ht])
         have h2e := eq_of_le_of_card_ge (inf_le_right : zpowers ctx.t ⊓ X.1 ≤ X.1)
           (by rw [h3', ctx.card_elem X])
         exact hX.1 (Subtype.ext (h2e.symm.trans h1e))
     let M : Subgroup G := zpowers ctx.t ⊔ X.1; have hTleM : zpowers ctx.t ≤ M := le_sup_left; have hXleM : X.1 ≤ M := le_sup_right
     have hM9 : Nat.card M = 9 := by
       let f : zpowers ctx.t × X.1 → M := fun p => ⟨p.1.1 * p.2.1, mul_mem (hTleM p.1.2) (hXleM p.2.2)⟩
       have hfinj : Injective f := by
         rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; have hv : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val h
         have hmem : a₂.1⁻¹ * a₁.1 ∈ zpowers ctx.t ⊓ X.1 := by
           refine ⟨(zpowers ctx.t).mul_mem ((zpowers ctx.t).inv_mem a₂.2) a₁.2, ?_⟩
           have : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
             calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
               _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hv]
               _ = b₂.1 * b₁.1⁻¹ := by group
           rw [this]; exact X.1.mul_mem b₂.2 (X.1.inv_mem b₁.2)
         rw [hTX_disj, mem_bot] at hmem; have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm; rw [ha] at hv; exact Prod.ext ha (Subtype.ext (mul_left_cancel hv))
       have hfsurj : Surjective f := by
         intro ⟨m, hm⟩
         have hset : (M : Set G) = { z : G | ∃ a ∈ zpowers ctx.t, ∃ b ∈ X.1, a * b = z } := by
           let H0 : Subgroup G :=
             { carrier := { z : G | ∃ a ∈ zpowers ctx.t, ∃ b ∈ X.1, a * b = z }
               one_mem' := ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩
               mul_mem' := by
                 rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
                 have hb1' : a₂⁻¹ * b₁ * a₂ ∈ X.1 := by
                   simpa using ((zpowers_le.mpr ht_normX (inv_mem ha₂)) b₁).mp hb₁
                 refine ⟨a₁ * a₂, mul_mem ha₁ ha₂, (a₂⁻¹ * b₁ * a₂) * b₂, mul_mem hb1' hb₂, by group⟩
               inv_mem' := by
                 rintro _ ⟨a, ha, b, hb, rfl⟩; have hb' : a * b⁻¹ * a⁻¹ ∈ X.1 := ((zpowers_le.mpr ht_normX ha) b⁻¹).mp (inv_mem hb)
                 exact ⟨a⁻¹, inv_mem ha, a * b⁻¹ * a⁻¹, hb', by group⟩ }
           have hMleH : M ≤ H0 := sup_le (fun a ha => ⟨a, ha, 1, one_mem _, mul_one a⟩)
             (fun b hb => ⟨1, one_mem _, b, hb, one_mul b⟩)
           have hHleM : H0 ≤ M := by
             rintro _ ⟨a, ha, b, hb, rfl⟩; exact mul_mem (hTleM ha) (hXleM hb)
           exact congrArg SetLike.coe (le_antisymm hMleH hHleM)
         have hm' : m ∈ ({ z : G | ∃ a ∈ zpowers ctx.t, ∃ b ∈ X.1, a * b = z } : Set G) := hset ▸ hm; obtain ⟨a, ha, b, hb, hab⟩ := hm'; exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
       rw [← card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩), Nat.card_prod, card_zpowers, ctx.ht, ctx.card_elem X]
     have hMcomm : IsMulCommutative M := isMulCommutative_of_card_prime_sq (p := 3) (by rw [hM9]; norm_num); apply hX.2
     refine ⟨hX.1.symm, fun a ha b hb => ?_⟩
     have := hMcomm.is_comm.comm ⟨a, hTleM ha⟩ ⟨b, hXleM hb⟩; exact congrArg Subtype.val this
 let NX0 : Subgroup N0 := NX.subgroupOf N0
 have hNX0_card : Nat.card NX0 = Nat.card NX :=
   card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
 have hπNX_inj : Injective (π.comp NX0.subtype) := by
   rw [← ker_eq_bot_iff, eq_bot_iff]; intro x hx; rw [mem_bot]; have hxT : (x : N0) ∈ T := hπ_ker ▸ hx; have hx_inf : ((x : N0) : G) ∈ NX ⊓ zpowers ctx.t := ⟨x.2, hxT⟩; rw [hdisj, mem_bot] at hx_inf; exact Subtype.ext (Subtype.ext hx_inf)
 have hd120 : Nat.card NX ∣ 120 := by
   have h1 := card_subgroup_dvd_card (π.comp NX0.subtype).range; rw [card_perm, Nat.card_fin] at h1
   have h2 : Nat.card (π.comp NX0.subtype).range = Nat.card NX := by
     rw [← hNX0_card]
     exact (card_congr (Equiv.ofBijective (π.comp NX0.subtype).rangeRestrict
       ⟨fun a b h => hπNX_inj (congrArg Subtype.val h), (π.comp NX0.subtype).rangeRestrict_surjective⟩)).symm
   rw [h2] at h1; rw [card_eq_fintype_card]; simpa [Nat.factorial] using h1
 have hnd5 : ¬ 5 ∣ Nat.card NX := by
   intro h5; obtain ⟨u, huord⟩ := exists_prime_orderOf_dvd_card' (G := NX) 5 h5
   have huordG : orderOf (u : G) = 5 := by rwa [orderOf_coe]
   have hcent_of_norm : ∀ Y : Omega ctx, (u : G) ∈ normalizer (Y.1 : Set G) → Y.1 ≤ centralizer {(u : G)} := by
     intro Y huY y hy; rw [Subgroup.mem_centralizer_singleton_iff]
     have hy3 : y ^ 3 = 1 := by
       have h1' : (⟨y, hy⟩ : Y.1) ^ 3 = 1 := by
         have := pow_card_eq_one (x := (⟨y, hy⟩ : Y.1)); rwa [← card_eq_fintype_card, ctx.card_elem Y] at this
       exact congrArg Subtype.val h1'
     have hconj : (u : G) * y * (u : G)⁻¹ = y ∨ (u : G) * y * (u : G)⁻¹ = y⁻¹ := by
       by_cases hy1 : y = 1
       · left; simp [hy1]
       · have hmem : (u : G) * y * (u : G)⁻¹ ∈ Y.1 := (huY y).mp hy
         have hyord : orderOf y = 3 := by
           rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hy3) with h1 | h3
           · exact absurd (orderOf_eq_one_iff.mp h1) hy1
           · exact h3
         have hYgen : Y.1 = zpowers y :=
           (eq_of_le_of_card_ge (zpowers_le.mpr hy)
             (by rw [card_zpowers, hyord, ctx.card_elem Y])).symm
         rw [hYgen] at hmem; obtain ⟨k, hk⟩ := hmem; change y ^ k = (u : G) * y * (u : G)⁻¹ at hk
         have hmod : y ^ k = y ^ (k % 3) := by have := (zpow_mod_orderOf y k).symm; rwa [hyord] at this
         have hne1 : (u : G) * y * (u : G)⁻¹ ≠ 1 := fun h => hy1 (by
           calc y = (u : G)⁻¹ * ((u : G) * y * (u : G)⁻¹) * (u : G) := by group
             _ = 1 := by rw [h]; group)
         have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
         rcases hcases with h0 | h1 | h2
         · exfalso; exact hne1 (by rw [← hk, hmod, h0, zpow_zero])
         · left; rw [← hk, hmod, h1, zpow_one]
         · right; rw [← hk, hmod, h2, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
           calc y ^ 2 = y ^ 3 * y⁻¹ := by group
             _ = y⁻¹ := by rw [hy3, one_mul]
     rcases hconj with h1 | h2
     · calc y * (u : G) = ((u : G) * y * (u : G)⁻¹) * (u : G) := by rw [h1]
         _ = (u : G) * y := by group
     ·
       have hconj5 : (u : G) ^ 5 * y * ((u : G) ^ 5)⁻¹ = y⁻¹ := by
         have h2a : (u : G) * y⁻¹ * (u : G)⁻¹ = y := by
           calc (u : G) * y⁻¹ * (u : G)⁻¹ = ((u : G) * y * (u : G)⁻¹)⁻¹ := by group
             _ = y := by rw [h2, inv_inv]
         have hstep : ∀ k : ℕ, (u : G) ^ (2 * k + 1) * y * ((u : G) ^ (2 * k + 1))⁻¹ = y⁻¹ := by
           intro k; induction k with
           | zero => simpa using h2
           | succ k ih =>
             have he : (u : G) ^ (2 * (k + 1) + 1) * y * ((u : G) ^ (2 * (k + 1) + 1))⁻¹ = (u : G) * ((u : G) * ((u : G) ^ (2 * k + 1) * y * ((u : G) ^ (2 * k + 1))⁻¹) * (u : G)⁻¹) * (u : G)⁻¹ := by
               rw [show 2 * (k + 1) + 1 = 1 + (1 + (2 * k + 1)) by omega, pow_add, pow_add, pow_one]; group
             rw [he, ih, h2a, h2]
         exact hstep 2
       have hu5 : (u : G) ^ 5 = 1 := huordG ▸ pow_orderOf_eq_one (u : G); rw [hu5, one_mul, inv_one, mul_one] at hconj5
       have hy2 : y ^ 2 = 1 := by
         calc y ^ 2 = y * y := sq y
           _ = y⁻¹ * y := congrArg (· * y) hconj5
           _ = 1 := inv_mul_cancel y
       have hy1 : y = 1 := orderOf_eq_one_iff.mp
         (eq_one_of_dvd_coprimes (by norm_num) (orderOf_dvd_of_pow_eq_one hy2) (orderOf_dvd_of_pow_eq_one hy3))
       rw [hy1, mul_one, one_mul]
   have hT0le : ctx.T0.1 ≤ centralizer {(u : G)} := hcent_of_norm ctx.T0 u.2.1; have hXle : X.1 ≤ centralizer {(u : G)} := hcent_of_norm X u.2.2; exact hX.1 (ctx.eq_of_le_cent_order5 huordG hT0le hXle).symm
 have hd24 : Nat.card NX ∣ 24 := by
   have hcop : Nat.Coprime (Nat.card NX) 5 := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd5 |>.symm; exact Nat.Coprime.dvd_of_dvd_mul_right hcop (show Nat.card NX ∣ 24 * 5 from hd120)
 have hge8 : 8 ≤ Nat.card NX := by
   let f : N0 ⧸ NX0 → Omega ctx := Quotient.lift (fun n : N0 => (n : G) • X) (by
     intro a b hab; have hmem : a⁻¹ * b ∈ NX0 := QuotientGroup.leftRel_apply.mp hab
     have hstab : ((a⁻¹ * b : N0) : G) • X = X := by
       rw [← mem_stabilizer_iff, ctx.stab_eq_normalizer]; exact hmem.2
     calc (a : G) • X = (a : G) • (((a⁻¹ * b : N0) : G) • X) := by rw [hstab]
       _ = ((a * (a⁻¹ * b) : N0) : G) • X := by rw [← mul_smul]; rfl
       _ = (b : G) • X := by congr 1; group)
   have hfinj : Injective f := by
     intro q₁ q₂ h
     induction q₁ using Quotient.inductionOn with
     | _ a =>
       induction q₂ using Quotient.inductionOn with
       | _ b =>
         apply Quotient.sound
         exact QuotientGroup.leftRel_apply.mpr (by
           have heq : (a : G) • X = (b : G) • X := h
           have hstab : ((a⁻¹ * b : N0) : G) • X = X := by
             calc ((a⁻¹ * b : N0) : G) • X = (a : G)⁻¹ • ((b : G) • X) := by rw [← mul_smul]; rfl
               _ = (a : G)⁻¹ • ((a : G) • X) := by rw [← heq]
               _ = X := inv_smul_smul (a : G) X
           rw [← mem_stabilizer_iff, ctx.stab_eq_normalizer] at hstab
           exact ⟨(a⁻¹ * b).2, hstab⟩)
   have himg : ∀ q : N0 ⧸ NX0, f q ∈ ctx.rem45 := by
     intro q
     induction q using Quotient.inductionOn with
     | _ a =>
       simp only [f, Ctx.rem45, mem_filter, mem_univ, true_and]
       have haT0 : (a : G) • ctx.T0 = ctx.T0 := by
         rw [← mem_stabilizer_iff, ctx.stab_T0]; exact a.2
       refine ⟨fun heq => hX.1 (MulAction.injective (a : G) (heq.trans haT0.symm)), fun hc => hX.2 ?_⟩
       rw [← haT0] at hc; exact (ctx.comm_smul (a : G) ctx.T0 X).mp hc
   have hle45 : Nat.card (N0 ⧸ NX0) ≤ 45 := by
     rw [← ctx.card_rem45, card_eq_fintype_card]
     have hle' : (univ.image f).card ≤ ctx.rem45.card :=
       card_le_card (fun y hy => by
         obtain ⟨q, _, rfl⟩ := mem_image.mp hy; exact himg q)
     rwa [card_image_of_injective _ hfinj, card_univ] at hle'
   have hm := NX0.card_mul_index; change Nat.card NX0 * Nat.card (N0 ⧸ NX0) = Nat.card N0 at hm; rw [hNX0_card, ctx.hN360] at hm
   have hmul : Nat.card NX * 45 ≥ 360 := by
     calc 360 = Nat.card NX * Nat.card (N0 ⧸ NX0) := hm.symm
       _ ≤ Nat.card NX * 45 := Nat.mul_le_mul_left _ hle45
   omega
 have hcard_cases : Nat.card NX = 8 ∨ Nat.card NX = 12 ∨ Nat.card NX = 24 := by
   have : ∀ m : ℕ, m ≤ 24 → 8 ≤ m → m ∣ 24 → m = 8 ∨ m = 12 ∨ m = 24 := by
     intro m hm h8 hd; interval_cases m <;> omega
   exact this (Nat.card NX) (le_of_dvd (by norm_num) hd24) hge8 hd24
 have h24_ne1 : Nat.card NX = 24 → ctx.commonCount ctx.T0 X ≠ 1 := by
   intro h24 h1; obtain ⟨Z, hZuniq⟩ := card_eq_one.mp h1
   have hZmem : Z ∈ ctx.Ncomm ctx.T0 ∩ ctx.Ncomm X := by rw [hZuniq]; simp
   have hcommTZ : ctx.comm ctx.T0 Z := (ctx.mem_Ncomm ctx.T0 Z).mp (mem_inter.mp hZmem).1
   have hZ_le_K0 : Z.1 ≤ ctx.K0 := by
     obtain ⟨P, hP⟩ := (ctx.comm_iff_sylow3 ctx.T0 Z).mp hcommTZ; rw [← ctx.K_T0]; exact hP ▸ map_subtype_le _
   have hZ_N0 : Z.1 ≤ N0 := by
     intro z hz n; have hcomm : ∀ a ∈ zpowers ctx.t, a * z = z * a := fun a ha => hcommTZ.2 a ha z hz; constructor
     · intro hn; rw [← hcomm n hn]; simpa using hn
     · intro hzn
       have h1' := hcomm (z * n * z⁻¹) hzn
       have : n = z * n * z⁻¹ := by
         calc n = z⁻¹ * ((z * n * z⁻¹) * z) := by group
           _ = z⁻¹ * (z * (z * n * z⁻¹)) := by rw [h1']
           _ = z * n * z⁻¹ := by group
       rwa [this]
   have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card' (G := Z.1) 3 (by rw [ctx.card_elem Z])
   have hz_ordG : orderOf (z : G) = 3 := by rwa [orderOf_coe]
   have hz_ne1 : (z : G) ≠ 1 := fun h => by rw [h, orderOf_one] at hz_ordG; omega
   have hz_3 : (z : G) ^ 3 = 1 := hz_ordG ▸ pow_orderOf_eq_one (z : G)
   have hZgen : Z.1 = zpowers (z : G) :=
     (eq_of_le_of_card_ge (zpowers_le.mpr z.2)
       (by rw [card_zpowers, hz_ordG, ctx.card_elem Z])).symm
   let zN : N0 := ⟨z.1, hZ_N0 z.2⟩; let z5 : Perm (Fin 5) := π zN
   have hz5_ne : z5 ≠ 1 := by
     intro h; have hzT : zN ∈ T := hπ_ker ▸ h; have hinf : (z : G) ∈ ctx.K0 ⊓ zpowers ctx.t := ⟨hZ_le_K0 z.2, hzT⟩; rw [ctx.hK0_disj, mem_bot] at hinf; exact hz_ne1 hinf
   have hz5_3 : z5 ^ 3 = 1 := by
     rw [← map_pow]; convert map_one π; exact Subtype.ext hz_3
   have hnorm5 : ∀ n : NX0, π n.1 * z5 * (π n.1)⁻¹ = z5 ∨ π n.1 * z5 * (π n.1)⁻¹ = z5⁻¹ := by
     intro n
     have hnT0 : (n.1 : G) • ctx.T0 = ctx.T0 := by
       rw [← mem_stabilizer_iff, ctx.stab_T0]; exact n.1.2
     have hnX : (n.1 : G) • X = X := by
       rw [← mem_stabilizer_iff, ctx.stab_eq_normalizer]; exact n.2.2
     have hnZ_mem : (n.1 : G) • Z ∈ ctx.Ncomm ctx.T0 ∩ ctx.Ncomm X := by
       rw [mem_inter, ctx.mem_Ncomm, ctx.mem_Ncomm]
       exact ⟨by rw [← hnT0]; exact (ctx.comm_smul (n.1 : G) ctx.T0 Z).mpr hcommTZ,
              by rw [← hnX]; exact (ctx.comm_smul (n.1 : G) X Z).mpr ((ctx.mem_Ncomm X Z).mp (mem_inter.mp hZmem).2)⟩
     rw [hZuniq, mem_singleton] at hnZ_mem
     have hn_normZ : (n.1 : G) ∈ normalizer (Z.1 : Set G) := by
       rw [← ctx.stab_eq_normalizer]; exact hnZ_mem
     have hconj_in : (n.1 : G) * (z : G) * (n.1 : G)⁻¹ ∈ zpowers (z : G) :=
       hZgen ▸ (hn_normZ z.1).mp z.2
     obtain ⟨k, hk⟩ := hconj_in; change (z : G) ^ k = (n.1 : G) * (z : G) * (n.1 : G)⁻¹ at hk
     have hmod : (z : G) ^ k = (z : G) ^ (k % 3) := by
       have := (zpow_mod_orderOf (z : G) k).symm; rwa [hz_ordG] at this
     have hne1 : (n.1 : G) * (z : G) * (n.1 : G)⁻¹ ≠ 1 := fun h => hz_ne1 (by
       calc (z : G) = (n.1 : G)⁻¹ * ((n.1 : G) * (z : G) * (n.1 : G)⁻¹) * (n.1 : G) := by group
         _ = 1 := by rw [h]; group)
     have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
     rcases hcases with h0 | h1' | h2'
     · exfalso; exact hne1 (by rw [← hk, hmod, h0, zpow_zero])
     · left
       have heqG : (n.1 : G) * (z : G) * (n.1 : G)⁻¹ = (z : G) := by rw [← hk, hmod, h1', zpow_one]
       rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg π (Subtype.ext heqG)
     · right
       have heqG : (n.1 : G) * (z : G) * (n.1 : G)⁻¹ = (z : G)⁻¹ := by
         rw [← hk, hmod, h2', show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
         calc (z : G) ^ 2 = (z : G) ^ 3 * (z : G)⁻¹ := by group
           _ = (z : G)⁻¹ := by rw [hz_3, one_mul]
       rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]; exact congrArg π (Subtype.ext heqG)
   have hle12 : (univ.image (fun n : NX0 => π n.1)).card ≤ (univ.filter (fun g : Perm (Fin 5) => g * z5 * g⁻¹ = z5 ∨ g * z5 * g⁻¹ = z5⁻¹)).card := by
     apply card_le_card
     intro g hg; obtain ⟨n, _, rfl⟩ := mem_image.mp hg; simp only [mem_filter, mem_univ, true_and]; exact hnorm5 n
   have hinj' : Injective (fun n : NX0 => π n.1) := hπNX_inj; rw [card_image_of_injective _ hinj', card_univ, ← card_eq_fintype_card, hNX0_card, h24, (perm5_order3_facts z5 hz5_ne hz5_3).1] at hle12; omega
 exact ⟨hdisj, hcard_cases, h24_ne1⟩
def Ctx.adj (ctx : Ctx G) (X Y : Omega ctx) : Prop :=
 X ≠ Y ∧ ctx.commonCount X Y = 4
lemma Ctx.adj_symm (ctx : Ctx G) {X Y : Omega ctx} :
   ctx.adj X Y ↔ ctx.adj Y X := by
 simp [Ctx.adj, eq_comm, ctx.commonCount_symm]
lemma Ctx.adj_smul (ctx : Ctx G) (g : G) (X Y : Omega ctx) :
   ctx.adj (g • X) (g • Y) ↔ ctx.adj X Y := by
 simp [Ctx.adj, MulAction.injective g |>.eq_iff, ctx.commonCount_smul]
noncomputable def Ctx.Nadj (ctx : Ctx G) (X : Omega ctx) : Finset (Omega ctx) :=
 univ.filter (ctx.adj X)
lemma Ctx.mem_Nadj (ctx : Ctx G) (X Y : Omega ctx) :
   Y ∈ ctx.Nadj X ↔ ctx.adj X Y := by
 simp [Ctx.Nadj]
lemma Ctx.adj_not_comm (ctx : Ctx G) {X Y : Omega ctx} (h : ctx.adj X Y) :
   ¬ ctx.comm X Y := by
 intro hc
 have h0 : ctx.commonCount X Y = 0 := by
   dsimp only [Ctx.commonCount]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro Z hZ; rw [mem_inter, ctx.mem_Ncomm, ctx.mem_Ncomm] at hZ; exact ctx.no_comm_in_Ncomm hc hZ.1 hZ.2
 have := h.2; omega
lemma Ctx.rem45_orbits (ctx : Ctx G) :
   (ctx.Nadj ctx.T0).card = 15 ∧ (∀ X ∈ ctx.Nadj ctx.T0, Nat.card (normalizer (zpowers ctx.t : Set G) ⊓ normalizer (X.1 : Set G) : Subgroup G) = 24) ∧ (∀ X ∈ ctx.Nadj ctx.T0, ∀ Y ∈ ctx.Nadj ctx.T0, ∃ n ∈ normalizer (zpowers ctx.t : Set G), n • X = Y) ∧ (∀ X ∈ ctx.rem45, ctx.commonCount ctx.T0 X = 4 ∨ ctx.commonCount ctx.T0 X = 1) := by
 let N0 : Subgroup G := normalizer (zpowers ctx.t : Set G); let : MulAction N0 (Omega ctx) := MulAction.compHom (Omega ctx) N0.subtype
 have hN0_T0 : ∀ n : N0, (n : G) • ctx.T0 = ctx.T0 := fun n => by
   rw [← mem_stabilizer_iff, ctx.stab_T0]; exact n.2
 have hN0_rem45 : ∀ n : N0, ∀ X ∈ ctx.rem45, n • X ∈ ctx.rem45 := by
   intro n X hX; simp only [Ctx.rem45, mem_filter, mem_univ, true_and] at hX ⊢; change (n : G) • X ≠ ctx.T0 ∧ ¬ ctx.comm ctx.T0 ((n : G) • X); refine ⟨fun h => hX.1 (MulAction.injective (n : G) (h.trans (hN0_T0 n).symm)), fun hc => hX.2 ?_⟩
   rw [← hN0_T0 n] at hc; exact (ctx.comm_smul (n : G) ctx.T0 X).mp hc
 have horb_card : ∀ X : Omega ctx, Nat.card (N0 ⊓ normalizer (X.1 : Set G) : Subgroup G) * (univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X)).card = 360 := by
   intro X
   have hstab : stabilizer N0 X = (N0 ⊓ normalizer (X.1 : Set G)).subgroupOf N0 := by
     ext n
     change (n : G) • X = X ↔ (n : G) ∈ N0 ⊓ normalizer (X.1 : Set G); rw [← mem_stabilizer_iff, ctx.stab_eq_normalizer]; exact ⟨fun h => ⟨n.2, h⟩, fun h => h.2⟩
   have horb_eq : (univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X)).card = Nat.card (N0 ⧸ stabilizer N0 X) := by
     rw [← Fintype.card_subtype, ← card_eq_fintype_card]; exact card_congr (orbitEquivQuotientStabilizer N0 X)
   have hstab_card : Nat.card (stabilizer N0 X) = Nat.card (N0 ⊓ normalizer (X.1 : Set G) : Subgroup G) := by
     rw [hstab]; exact card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
   have hm := (stabilizer N0 X).card_mul_index; change Nat.card (stabilizer N0 X) * Nat.card (N0 ⧸ stabilizer N0 X) = Nat.card N0 at hm; rw [hstab_card, ← horb_eq, ctx.hN360] at hm; exact hm
 let R4 : Finset (Omega ctx) := ctx.rem45.filter (fun X => ctx.commonCount ctx.T0 X = 4); let R1 : Finset (Omega ctx) := ctx.rem45.filter (fun X => ctx.commonCount ctx.T0 X = 1); let R0 : Finset (Omega ctx) := ctx.rem45.filter (fun X => ctx.commonCount ctx.T0 X = 0)
 have h15_orb : ∀ X ∈ ctx.rem45, 15 ∣ (univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X)).card := by
   intro X hX; have hc := horb_card X
   rcases (ctx.rem45_stab_facts hX).2.1 with h8 | h12 | h24
   · rw [h8] at hc; have : (univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X)).card = 45 := by omega
     rw [this]; norm_num
   · rw [h12] at hc; have : (univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X)).card = 30 := by omega
     rw [this]; norm_num
   · rw [h24] at hc; have : (univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X)).card = 15 := by omega
     rw [this]
 have hinv_c : ∀ k : ℕ, ∀ n : N0, ∀ X ∈ ctx.rem45.filter (fun Y => ctx.commonCount ctx.T0 Y = k), n • X ∈ ctx.rem45.filter (fun Y => ctx.commonCount ctx.T0 Y = k) := by
   intro k n X hX; rw [mem_filter] at hX ⊢; refine ⟨hN0_rem45 n X hX.1, ?_⟩
   change ctx.commonCount ctx.T0 ((n : G) • X) = k; rw [← hN0_T0 n, ctx.commonCount_smul]; exact hX.2
 have h15_R4 : 15 ∣ R4.card := dvd_card_of_orbit_dvd R4 15 (hinv_c 4) (fun X hX => h15_orb X (mem_filter.mp hX).1); have h15_R1 : 15 ∣ R1.card := dvd_card_of_orbit_dvd R1 15 (hinv_c 1) (fun X hX => h15_orb X (mem_filter.mp hX).1)
 have hR1_ge : R1.card = 0 ∨ 30 ≤ R1.card := by
   by_cases hne : R1.Nonempty
   · right
     obtain ⟨X, hX⟩ := hne; have hXrem : X ∈ ctx.rem45 := (mem_filter.mp hX).1; have hXc1 : ctx.commonCount ctx.T0 X = 1 := (mem_filter.mp hX).2
     have hO_sub : univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X) ⊆ R1 := by
       intro Y hY; simp only [mem_filter, mem_univ, true_and, mem_orbit_iff] at hY; obtain ⟨n, rfl⟩ := hY; exact hinv_c 1 n X hX
     have hle := card_le_card hO_sub; have hc := horb_card X
     have hne24 : Nat.card (N0 ⊓ normalizer (X.1 : Set G) : Subgroup G) ≠ 24 := fun h24 =>
       (ctx.rem45_stab_facts hXrem).2.2 h24 hXc1
     rcases (ctx.rem45_stab_facts hXrem).2.1 with h8 | h12 | h24
     · rw [h8] at hc; omega
     · rw [h12] at hc; omega
     · exact absurd h24 hne24
   · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
 have hsum_card : R4.card + R1.card + R0.card = 45 := by
   have hd41 : Disjoint R4 R1 := Finset.disjoint_filter.mpr (fun _ _ h4 h1 => by omega)
   have hd410 : Disjoint (R4 ∪ R1) R0 := by
     rw [disjoint_left]; intro X h1 h0; rw [mem_union] at h1; have h0' := (mem_filter.mp h0).2
     rcases h1 with h4 | h1'
     · have := (mem_filter.mp h4).2; omega
     · have := (mem_filter.mp h1').2; omega
   have hunion : R4 ∪ R1 ∪ R0 = ctx.rem45 := by
     ext X
     simp only [R4, R1, R0, mem_union, mem_filter]; constructor
     · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
     · intro hX
       have hne : ctx.T0 ≠ X := (mem_filter.mp hX).2.1.symm
       rcases (ctx.commonCount_values hne).1 with h0 | h1 | h4
       · exact Or.inr ⟨hX, h0⟩
       · exact Or.inl (Or.inr ⟨hX, h1⟩)
       · exact Or.inl (Or.inl ⟨hX, h4⟩)
   rw [← card_union_of_disjoint hd41, ← card_union_of_disjoint hd410, hunion, ctx.card_rem45]
 have hsum90 : 4 * R4.card + R1.card = 90 := by
   have hsplit : ∑ X ∈ ctx.rem45, ctx.commonCount ctx.T0 X = (∑ X ∈ R4, ctx.commonCount ctx.T0 X) + (∑ X ∈ R1, ctx.commonCount ctx.T0 X) + (∑ X ∈ R0, ctx.commonCount ctx.T0 X) := by
     have hd41 : Disjoint R4 R1 := Finset.disjoint_filter.mpr (fun _ _ h4 h1 => by omega)
     have hd410 : Disjoint (R4 ∪ R1) R0 := by
       rw [disjoint_left]; intro X h1 h0; rw [mem_union] at h1; have h0' := (mem_filter.mp h0).2
       rcases h1 with h4 | h1'
       · have := (mem_filter.mp h4).2; omega
       · have := (mem_filter.mp h1').2; omega
     have hunion : R4 ∪ R1 ∪ R0 = ctx.rem45 := by
       ext X
       simp only [R4, R1, R0, mem_union, mem_filter]; constructor
       · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
       · intro hX
         have hne : ctx.T0 ≠ X := (mem_filter.mp hX).2.1.symm
         rcases (ctx.commonCount_values hne).1 with h0 | h1 | h4
         · exact Or.inr ⟨hX, h0⟩
         · exact Or.inl (Or.inr ⟨hX, h1⟩)
         · exact Or.inl (Or.inl ⟨hX, h4⟩)
     rw [← hunion, Finset.sum_union hd410, Finset.sum_union hd41]
   have s4 : ∑ X ∈ R4, ctx.commonCount ctx.T0 X = 4 * R4.card := by
     rw [sum_congr rfl (fun X hX => (mem_filter.mp hX).2), sum_const, smul_eq_mul, mul_comm]
   have s1 : ∑ X ∈ R1, ctx.commonCount ctx.T0 X = R1.card := by
     rw [sum_congr rfl (fun X hX => (mem_filter.mp hX).2), sum_const, smul_eq_mul, mul_one]
   have s0 : ∑ X ∈ R0, ctx.commonCount ctx.T0 X = 0 := by
     rw [sum_congr rfl (fun X hX => (mem_filter.mp hX).2), Finset.sum_const_zero]
   rw [s4, s1, s0, add_zero] at hsplit; linarith [hsplit, ctx.sum_commonCount_rem45]
 have hcards : R4.card = 15 ∧ R1.card = 30 ∧ R0.card = 0 := by
   obtain ⟨a, ha⟩ := h15_R4; obtain ⟨b, hb⟩ := h15_R1; omega
 have hNadj_eq_R4 : ctx.Nadj ctx.T0 = R4 := by
   ext X
   simp only [R4, Ctx.Nadj, Ctx.adj, Ctx.rem45, mem_filter, mem_univ, true_and]; constructor
   · rintro ⟨hne, hc4⟩
     exact ⟨⟨hne.symm, ctx.adj_not_comm ⟨hne, hc4⟩⟩, hc4⟩
   · rintro ⟨⟨hne, _⟩, hc4⟩
     exact ⟨hne.symm, hc4⟩
 refine ⟨by rw [hNadj_eq_R4, hcards.1], ?_, ?_, ?_⟩
 · intro X hX
   rw [hNadj_eq_R4] at hX; have hXrem := (mem_filter.mp hX).1
   have hO_sub : univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X) ⊆ R4 := by
     intro Y hY; simp only [mem_filter, mem_univ, true_and, mem_orbit_iff] at hY; obtain ⟨n, rfl⟩ := hY; exact hinv_c 4 n X hX
   have hle15 : (univ.filter (fun Y : Omega ctx => Y ∈ orbit N0 X)).card ≤ 15 :=
     (card_le_card hO_sub).trans hcards.1.le
   have hc := horb_card X
   rcases (ctx.rem45_stab_facts hXrem).2.1 with h8 | h12 | h24
   · rw [h8] at hc; omega
   · rw [h12] at hc; omega
   · exact h24
 · intro X hX Y hY
   rw [hNadj_eq_R4] at hX hY
   have hO_sub : univ.filter (fun Z : Omega ctx => Z ∈ orbit N0 X) ⊆ R4 := by
     intro Z hZ; simp only [mem_filter, mem_univ, true_and, mem_orbit_iff] at hZ; obtain ⟨n, rfl⟩ := hZ; exact hinv_c 4 n X hX
   have hO_pos : 0 < (univ.filter (fun Z : Omega ctx => Z ∈ orbit N0 X)).card :=
     Finset.card_pos.mpr ⟨X, by simp [MulAction.mem_orbit_self]⟩
   have h15d := h15_orb X (mem_filter.mp hX).1
   have hle15 : (univ.filter (fun Z : Omega ctx => Z ∈ orbit N0 X)).card ≤ 15 :=
     (card_le_card hO_sub).trans hcards.1.le
   have hO15 : (univ.filter (fun Z : Omega ctx => Z ∈ orbit N0 X)).card = 15 := by
     obtain ⟨k, hk⟩ := h15d; omega
   have hOeq : univ.filter (fun Z : Omega ctx => Z ∈ orbit N0 X) = R4 :=
     eq_of_subset_of_card_le hO_sub (by rw [hO15, hcards.1])
   have hYin : Y ∈ univ.filter (fun Z : Omega ctx => Z ∈ orbit N0 X) := hOeq ▸ hY; simp only [mem_filter, mem_univ, true_and, mem_orbit_iff] at hYin; obtain ⟨n, hn⟩ := hYin; exact ⟨n.1, n.2, hn⟩
 · intro X hX
   have hne : ctx.T0 ≠ X := (mem_filter.mp hX).2.1.symm
   rcases (ctx.commonCount_values hne).1 with h0 | h1 | h4
   · exfalso
     have hmem : X ∈ R0 := mem_filter.mpr ⟨hX, h0⟩; have hpos : 0 < R0.card := Finset.card_pos.mpr ⟨X, hmem⟩; omega
   · exact Or.inr h1
   · exact Or.inl h4
end Stage345
/-! ### Stage 4: Quads, 28 Lines of Size 6, and Stabilizer S_6 -/
section Stage4_Alt5_Decide
lemma alt5_no_order4 :
   ∀ g : A5, g ^ 4 = 1 → g ^ 2 = 1 := by
 decide +kernel
lemma alt5_order3_fix_card :
   ∀ x : A5, x ≠ 1 → x ^ 3 = 1 → (univ.filter (fun i : Fin 5 => x.1 i = i)).card = 2 := by
 decide +kernel
lemma alt5_order3_same_fix_iff :
   ∀ x y : A5, x ≠ 1 → x ^ 3 = 1 → y ≠ 1 → y ^ 3 = 1 → ((∀ i : Fin 5, x.1 i = i ↔ y.1 i = i) ↔ (y = x ∨ y = x⁻¹)) := by
 decide +kernel
lemma alt5_exists_order3_fixing_pair :
   ∀ i j : Fin 5, i ≠ j → ∃ x : A5, x ≠ 1 ∧ x ^ 3 = 1 ∧ x.1 i = i ∧ x.1 j = j := by
 decide +kernel
lemma alt5_involution_unique_fix :
   ∀ z₁ z₂ : A5, z₁ ≠ 1 → z₁ ^ 2 = 1 → z₂ ≠ 1 → z₂ ^ 2 = 1 → z₁ ≠ z₂ → z₁ * z₂ = z₂ * z₁ → ∃ i : Fin 5, ∀ j : Fin 5, (z₁.1 j = j ∧ z₂.1 j = j) ↔ j = i := by
 decide +kernel
lemma alt5_point_stab_card :
   ∀ i : Fin 5, (univ.filter (fun g : A5 => g.1 i = i)).card = 12 := by
 decide +kernel
lemma perm5_point_stab_card :
   ∀ i : Fin 5, (univ.filter (fun g : Perm (Fin 5) => g i = i)).card = 24 := by
 decide +kernel
lemma alt5_point_stab_unique :
   ∀ i j : Fin 5, (∀ g : A5, g.1 i = i → g.1 j = j) → i = j := by
 decide +kernel
lemma perm5_odd_involution_fix_card :
   ∀ u : Perm (Fin 5), Perm.sign u = -1 → u ^ 2 = 1 → (univ.filter (fun i : Fin 5 => u i = i)).card = 3 := by
 decide +kernel
lemma perm5_swap_inverts_order3 :
   ∀ (a b : Fin 5) (y : A5), a ≠ b → y ≠ 1 → y ^ 3 = 1 → y.1 a ≠ a → y.1 b ≠ b → swap a b * y.1 * (swap a b)⁻¹ = y.1⁻¹ := by
 decide +kernel
lemma perm5_conj_alt5_mem :
   ∀ (σ : Perm (Fin 5)) (g : A5), Perm.sign (σ * g.1 * σ⁻¹) = 1 := by
 decide +kernel
lemma alt5_point_stab_aut_witness :
   ∀ i : Fin 5, ∃ x₁ x₂ : A5, x₁.1 i = i ∧ x₂.1 i = i ∧ x₁ ≠ 1 ∧ x₁ ^ 3 = 1 ∧ x₂ ≠ 1 ∧ x₂ ^ 3 = 1 ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₂⁻¹ ∧ (x₁ * x₂⁻¹) ≠ 1 ∧ (x₁ * x₂⁻¹) ^ 3 = 1 ∧ (x₁ * x₂) ^ 2 = 1 ∧ (x₁⁻¹ * x₂⁻¹) ^ 2 = 1 ∧ x₁⁻¹ * x₂ ≠ x₁ * x₂⁻¹ ∧ x₁⁻¹ * x₂ ≠ (x₁ * x₂⁻¹)⁻¹ := by
 let p₁ : Perm (Fin 5) := swap 1 2 * swap 2 3; let p₂ : Perm (Fin 5) := swap 2 3 * swap 3 4
 have hs1 : Perm.sign p₁ = 1 := by decide +kernel
 have hs2 : Perm.sign p₂ = 1 := by decide +kernel
 have hfix0 : p₁ 0 = 0 ∧ p₂ 0 = 0 := by decide +kernel
 have hord : p₁ ≠ 1 ∧ p₁ ^ 3 = 1 ∧ p₂ ≠ 1 ∧ p₂ ^ 3 = 1 := by decide +kernel
 have hdist : p₁ ≠ p₂ ∧ p₁ ≠ p₂⁻¹ ∧ (p₁ * p₂⁻¹) ≠ 1 ∧ (p₁ * p₂⁻¹) ^ 3 = 1 := by decide +kernel
 have hsq : (p₁ * p₂) ^ 2 = 1 ∧ (p₁⁻¹ * p₂⁻¹) ^ 2 = 1 := by decide +kernel
 have hneq : p₁⁻¹ * p₂ ≠ p₁ * p₂⁻¹ ∧ p₁⁻¹ * p₂ ≠ (p₁ * p₂⁻¹)⁻¹ := by decide +kernel
 let a₁ : A5 := ⟨p₁, mem_alternatingGroup.mpr hs1⟩; let a₂ : A5 := ⟨p₂, mem_alternatingGroup.mpr hs2⟩; intro i; let σ : Perm (Fin 5) := swap 0 i
 let c : A5 ≃* A5 :=
   { toFun := fun g => ⟨σ * g.1 * σ⁻¹, mem_alternatingGroup.mpr (perm5_conj_alt5_mem σ g)⟩
     invFun := fun g => ⟨σ⁻¹ * g.1 * σ, mem_alternatingGroup.mpr (perm5_conj_alt5_mem σ⁻¹ g)⟩
     left_inv := fun g => Subtype.ext (by change σ⁻¹ * (σ * g.1 * σ⁻¹) * σ = g.1; group)
     right_inv := fun g => Subtype.ext (by change σ * (σ⁻¹ * g.1 * σ) * σ⁻¹ = g.1; group)
     map_mul' := fun x y => Subtype.ext (by change σ * (x.1 * y.1) * σ⁻¹ = (σ * x.1 * σ⁻¹) * (σ * y.1 * σ⁻¹); group) }
 have hfix : ∀ g : A5, g.1 0 = 0 → (c g).1 i = i := fun g hg => by
   change (σ * g.1 * σ⁻¹) i = i; rw [Perm.mul_apply, Perm.mul_apply, show σ⁻¹ = σ from swap_inv 0 i, swap_apply_right, hg, swap_apply_left]
 refine ⟨c a₁, c a₂, hfix a₁ hfix0.1, hfix a₂ hfix0.2, fun h => hord.1 (congrArg Subtype.val (c.injective (h.trans (map_one c).symm))),
   by rw [← map_pow, show a₁ ^ 3 = 1 from Subtype.ext hord.2.1, map_one], fun h => hord.2.2.1 (congrArg Subtype.val (c.injective (h.trans (map_one c).symm))),
   by rw [← map_pow, show a₂ ^ 3 = 1 from Subtype.ext hord.2.2.2, map_one], fun h => hdist.1 (congrArg Subtype.val (c.injective h)), fun h => hdist.2.1 (congrArg Subtype.val (c.injective (show c a₁ = c a₂⁻¹ by rw [map_inv]; exact h))), fun h => hdist.2.2.1 (congrArg Subtype.val (c.injective (show c (a₁ * a₂⁻¹) = c 1 by
     rw [map_mul, map_inv, map_one]; exact h))),
   by rw [← map_inv, ← map_mul, ← map_pow, show (a₁ * a₂⁻¹) ^ 3 = 1 from Subtype.ext hdist.2.2.2, map_one],
   by rw [← map_mul, ← map_pow, show (a₁ * a₂) ^ 2 = 1 from Subtype.ext hsq.1, map_one],
   by rw [← map_inv, ← map_inv, ← map_mul, ← map_pow, show (a₁⁻¹ * a₂⁻¹) ^ 2 = 1 from Subtype.ext hsq.2, map_one], fun h => hneq.1 (congrArg Subtype.val (c.injective (show c (a₁⁻¹ * a₂) = c (a₁ * a₂⁻¹) by
     rw [map_mul, map_mul, map_inv, map_inv]; exact h))), fun h => hneq.2 (congrArg Subtype.val (c.injective (show c (a₁⁻¹ * a₂) = c (a₁ * a₂⁻¹)⁻¹ by
     simpa only [map_mul, map_inv] using h)))⟩
lemma alt6_card : Nat.card (A6) = 360 := by
 rw [card_eq_fintype_card]; decide +kernel
lemma alt6_point_stab_card_0 :
   (univ.filter (fun g : A6 => g.1 0 = 0)).card = 60 := by
 decide +kernel
lemma alt6_point_stab_odd_order_card_0 :
   (univ.filter (fun g : A6 => g.1 0 = 0 ∧ (g ^ 3 = 1 ∨ g ^ 5 = 1))).card = 45 := by
 decide +kernel
end Stage4_Alt5_Decide
section Stage45
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
lemma perm5_odd_involution_three_sylow3
   (u : Perm (Fin 5)) (hu_sign : Perm.sign u = -1) (hu_sq : u ^ 2 = 1)
   (x y z : A5)
   (hxne : x ≠ 1) (hx3 : x ^ 3 = 1)
   (hyne : y ≠ 1) (hy3 : y ^ 3 = 1)
   (hzne : z ≠ 1) (hz3 : z ^ 3 = 1)
   (hxy_ne : y ≠ x ∧ y ≠ x⁻¹)
   (hux : u * x.1 * u⁻¹ = x.1 ∨ u * x.1 * u⁻¹ = x.1⁻¹)
   (huy : u * y.1 * u⁻¹ = y.1 ∨ u * y.1 * u⁻¹ = y.1⁻¹)
   (huz : u * z.1 * u⁻¹ = z.1 ∨ u * z.1 * u⁻¹ = z.1⁻¹)
   (hxy_fix : ∃ i : Fin 5, x.1 i = i ∧ y.1 i = i)
   (hxz_fix : ∃ i : Fin 5, x.1 i = i ∧ z.1 i = i) :
   ∃ i : Fin 5, y.1 i = i ∧ z.1 i = i := by
 let Fx : Finset (Fin 5) := univ.filter (fun i => x.1 i = i); let Fy : Finset (Fin 5) := univ.filter (fun i => y.1 i = i); let Fz : Finset (Fin 5) := univ.filter (fun i => z.1 i = i); let Fu : Finset (Fin 5) := univ.filter (fun i => u i = i); let Mu : Finset (Fin 5) := univ.filter (fun i => u i ≠ i); have hFx2 : Fx.card = 2 := alt5_order3_fix_card x hxne hx3; have hFy2 : Fy.card = 2 := alt5_order3_fix_card y hyne hy3; have hFz2 : Fz.card = 2 := alt5_order3_fix_card z hzne hz3; have hFu3 : Fu.card = 3 := perm5_odd_involution_fix_card u hu_sign hu_sq
 have hMu2 : Mu.card = 2 := by
   have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5))) (p := fun i => u i = i); rw [card_univ, Fintype.card_fin] at hsum; change Fu.card + Mu.card = 5 at hsum; omega
 have hu_inv : ∀ i : Fin 5, u (u i) = i := fun i => by
   have : (u * u) i = (1 : Perm (Fin 5)) i := by rw [← sq, hu_sq]
   simpa [Perm.mul_apply] using this
 have hdichot : ∀ w : A5, w ≠ 1 → w ^ 3 = 1 → (u * w.1 * u⁻¹ = w.1 ∨ u * w.1 * u⁻¹ = w.1⁻¹) → (univ.filter (fun i : Fin 5 => w.1 i = i) = Mu ∨ univ.filter (fun i : Fin 5 => w.1 i = i) ⊆ Fu) := by
   intro w hwne hw3 huw; let Fw : Finset (Fin 5) := univ.filter (fun i => w.1 i = i); have hFw2 : Fw.card = 2 := alt5_order3_fix_card w hwne hw3
   have hpres : ∀ i ∈ Fw, u i ∈ Fw := by
     intro i hi; simp only [Fw, mem_filter, mem_univ, true_and] at hi ⊢
     have h1 : (u * w.1 * u⁻¹) (u i) = u i := by
       simp only [Perm.mul_apply]
       have : u⁻¹ (u i) = i := by simp
       rw [this, hi]
     rcases huw with hpos | hneg
     · rwa [hpos] at h1
     · rw [hneg] at h1
       have := congrArg w.1 h1; simpa using this.symm
   by_cases hsub : Fw ⊆ Fu
   · exact Or.inr hsub
   · left
     rw [not_subset] at hsub; obtain ⟨a, haFw, haNotFu⟩ := hsub
     have haMu : a ∈ Mu := by
       simp only [Fu, Mu, mem_filter, mem_univ, true_and] at haNotFu ⊢; exact haNotFu
     have huaFw : u a ∈ Fw := hpres a haFw
     have huaMu : u a ∈ Mu := by
       simp only [Mu, mem_filter, mem_univ, true_and] at haMu ⊢; intro h; exact haMu ((hu_inv a).symm.trans h).symm
     have hne : u a ≠ a := by
       simp only [Mu, mem_filter, mem_univ, true_and] at haMu; exact haMu
     have hpair_sub_Fw : ({a, u a} : Finset (Fin 5)) ⊆ Fw := by
       intro b hb; simp only [mem_insert, mem_singleton] at hb
       rcases hb with rfl | rfl <;> assumption
     have hpair_sub_Mu : ({a, u a} : Finset (Fin 5)) ⊆ Mu := by
       intro b hb; simp only [mem_insert, mem_singleton] at hb
       rcases hb with rfl | rfl <;> assumption
     have hpair2 : ({a, u a} : Finset (Fin 5)).card = 2 := card_pair hne.symm; have h1 := eq_of_subset_of_card_le hpair_sub_Fw (by omega); have h2 := eq_of_subset_of_card_le hpair_sub_Mu (by omega); exact h1.symm.trans h2
 have hFx_not_Mu : Fx ≠ Mu := by
   intro hFxMu
   rcases hdichot y hyne hy3 huy with hFyMu | hFyFu
   · have hsame : ∀ i : Fin 5, x.1 i = i ↔ y.1 i = i := fun i => by
       have := Finset.ext_iff.mp (hFxMu.trans hFyMu.symm) i; simpa [Fx, Fy] using this
     have := (alt5_order3_same_fix_iff x y hxne hx3 hyne hy3).mp hsame
     rcases this with h1 | h2
     · exact hxy_ne.1 h1
     · exact hxy_ne.2 h2
   · obtain ⟨i, hxi, hyi⟩ := hxy_fix
     have hiMu : i ∈ Mu := hFxMu ▸ mem_filter.mpr ⟨mem_univ i, hxi⟩; have hiFu : i ∈ Fu := hFyFu (mem_filter.mpr ⟨mem_univ i, hyi⟩); simp only [Mu, Fu, mem_filter, mem_univ, true_and] at hiMu hiFu; exact hiMu hiFu
 have hFx_Fu : Fx ⊆ Fu := (hdichot x hxne hx3 hux).resolve_left hFx_not_Mu
 have hFy_Fu : Fy ⊆ Fu := by
   rcases hdichot y hyne hy3 huy with hFyMu | hFyFu
   · exfalso
     obtain ⟨i, hxi, hyi⟩ := hxy_fix; have hiFu : i ∈ Fu := hFx_Fu (mem_filter.mpr ⟨mem_univ i, hxi⟩); have hiMu : i ∈ Mu := hFyMu ▸ mem_filter.mpr ⟨mem_univ i, hyi⟩; simp only [Mu, Fu, mem_filter, mem_univ, true_and] at hiMu hiFu; exact hiMu hiFu
   · exact hFyFu
 have hFz_Fu : Fz ⊆ Fu := by
   rcases hdichot z hzne hz3 huz with hFzMu | hFzFu
   · exfalso
     obtain ⟨i, hxi, hzi⟩ := hxz_fix; have hiFu : i ∈ Fu := hFx_Fu (mem_filter.mpr ⟨mem_univ i, hxi⟩); have hiMu : i ∈ Mu := hFzMu ▸ mem_filter.mpr ⟨mem_univ i, hzi⟩; simp only [Mu, Fu, mem_filter, mem_univ, true_and] at hiMu hiFu; exact hiMu hiFu
   · exact hFzFu
 have hunion_le : (Fy ∪ Fz).card ≤ 3 :=
   (card_le_card (union_subset hFy_Fu hFz_Fu)).trans hFu3.le
 have hinter_pos : 0 < (Fy ∩ Fz).card := by
   have := Finset.card_inter_add_card_union Fy Fz; omega
 obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter_pos; rw [mem_inter] at hi; exact ⟨i, (mem_filter.mp hi.1).2, (mem_filter.mp hi.2).2⟩
def alt5PointStab (i : Fin 5) : Subgroup (A5) where
 carrier := { g | g.1 i = i }
 one_mem' := rfl
 mul_mem' := fun {a b} ha hb => by
   change a.1 i = i at ha; change b.1 i = i at hb; change (a.1 * b.1) i = i; rw [Perm.mul_apply, hb, ha]
 inv_mem' := fun {a} ha => by
   change a.1 i = i at ha; change (a.1⁻¹ : Perm (Fin 5)) i = i; have := congrArg (fun x => (a.1⁻¹ : Perm (Fin 5)) x) ha; simpa using this.symm
lemma alt5PointStab_card (i : Fin 5) : Nat.card (alt5PointStab i) = 12 := by
 rw [card_eq_fintype_card, Fintype.card_subtype]
 have h : (univ.filter (fun x : A5 => x ∈ alt5PointStab i)) = univ.filter (fun g : A5 => g.1 i = i) := by
   ext x; simp only [mem_filter, mem_univ, true_and]; rfl
 rw [h]; exact alt5_point_stab_card i
lemma alt5_order12_normal_sylow2 (H : Subgroup (A5))
   (hH12 : Nat.card H = 12) (hH_ne : H ≠ ⊤) :
   ∀ V : Sylow 2 H, (V : Subgroup H).Normal := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; intro V
 have hH2fac : (Nat.card H).factorization 2 = 2 := by
   rw [hH12, show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
 have hV4 : Nat.card (V : Subgroup H) = 4 := by rw [V.card_eq_multiplicity, hH2fac]; norm_num
 have hd3 : Nat.card (Sylow 2 H) ∣ 3 := by
   have h1 := V.card_dvd_index; have hm := (V : Subgroup H).card_mul_index; rw [hV4, hH12] at hm
   have hidx3 : (V : Subgroup H).index = 3 := by omega
   rwa [hidx3] at h1
 rcases (dvd_prime (by norm_num)).mp hd3 with h1 | h3
 · have : Subsingleton (Sylow 2 H) := (card_eq_one_iff_unique.mp h1).1
   exact Sylow.normal_of_subsingleton V
 · exfalso
   have hne_pair : ∃ V' : Sylow 2 H, V' ≠ V := by
     by_contra h; push Not at h
     have : Subsingleton (Sylow 2 H) := ⟨fun a b => (h a).trans (h b).symm⟩
     have hle1 : Nat.card (Sylow 2 H) ≤ 1 := by
       rw [card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr this
     omega
   obtain ⟨V', hV'ne⟩ := hne_pair
   have hV'4 : Nat.card (V' : Subgroup H) = 4 := by rw [V'.card_eq_multiplicity, hH2fac]; norm_num
   have hnotle : ¬ (V' : Subgroup H) ≤ (V : Subgroup H) := fun hle =>
     hV'ne (Sylow.ext (eq_of_le_of_card_ge hle (by rw [hV'4, hV4])))
   have hnotle' : ∃ v : H, v ∈ (V' : Subgroup H) ∧ v ∉ (V : Subgroup H) := by
     by_contra h; push Not at h; exact hnotle h
   obtain ⟨v, hvV', hvNotV⟩ := hnotle'; let S2 : Finset H := univ.filter (fun x : H => x ^ 4 = 1)
   have hV_sub : (univ.filter (fun x : H => x ∈ (V : Subgroup H))) ⊆ S2 := by
     intro x hx; simp only [S2, mem_filter, mem_univ, true_and] at hx ⊢
     have h1' : (⟨x, hx⟩ : (V : Subgroup H)) ^ 4 = 1 := by
       have := pow_card_eq_one (x := (⟨x, hx⟩ : (V : Subgroup H))); rwa [← card_eq_fintype_card, hV4] at this
     exact congrArg Subtype.val h1'
   have hvS2 : v ∈ S2 := by
     simp only [S2, mem_filter, mem_univ, true_and]
     have h1' : (⟨v, hvV'⟩ : (V' : Subgroup H)) ^ 4 = 1 := by
       have := pow_card_eq_one (x := (⟨v, hvV'⟩ : (V' : Subgroup H))); rwa [← card_eq_fintype_card, hV'4] at this
     exact congrArg Subtype.val h1'
   have hS2_ge5 : 5 ≤ S2.card := by
     have hins : insert v (univ.filter (fun x : H => x ∈ (V : Subgroup H))) ⊆ S2 :=
       Finset.insert_subset hvS2 hV_sub
     have hnotmem : v ∉ univ.filter (fun x : H => x ∈ (V : Subgroup H)) := by
       simp [hvNotV]
     have hcard_ins : (insert v (univ.filter (fun x : H => x ∈ (V : Subgroup H)))).card = 5 := by
       rw [card_insert_of_notMem hnotmem, ← Fintype.card_subtype, ← card_eq_fintype_card, hV4]
     exact hcard_ins.ge.trans (card_le_card hins)
   have hH3fac : (Nat.card H).factorization 3 = 1 := by
     rw [hH12, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
   have hfacA5 : (Nat.card (A5)).factorization 3 = 1 := by
     rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
   have h4syl3 : Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ H } = 4 :=
     (alt5_proper_sylow3_card H hH_ne).2.1.mpr hH12
   have hSylH4 : Fintype.card (Sylow 3 H) = 4 := by
     rw [← card_eq_fintype_card, ← h4syl3]
     refine card_congr
       { toFun := fun Q => ⟨Sylow.ofCard ((Q : Subgroup H).map H.subtype) (by
           rw [card_congr (((Q : Subgroup H).equivMapOfInjective _ H.subtype_injective).toEquiv.symm), Q.card_eq_multiplicity, hH3fac, hfacA5]), map_subtype_le _⟩
         invFun := fun P => Sylow.ofCard ((P.1 : Subgroup _).subgroupOf H) (by
           rw [card_congr (subgroupOfEquivOfLe P.2).toEquiv, P.1.card_eq_multiplicity, hfacA5, hH3fac])
         left_inv := fun Q => Sylow.ext (by
           change ((Q : Subgroup H).map H.subtype).subgroupOf H = (Q : Subgroup H)
           ext x; simp only [mem_subgroupOf, mem_map, coe_subtype, Subtype.coe_inj, exists_eq_right])
         right_inv := fun P => Subtype.ext (Sylow.ext (by
           change ((P.1 : Subgroup _).subgroupOf H).map H.subtype = (P.1 : Subgroup _)
           exact map_subgroupOf_eq_of_le P.2)) }
   let S3 : Finset H := univ.filter (fun x : H => x ≠ 1 ∧ x ^ 3 = 1); let f : Sylow 3 H → Finset H := fun Q => univ.filter (fun x : H => x ≠ 1 ∧ x ∈ (Q : Subgroup H))
   have hdisj : Set.PairwiseDisjoint (univ : Finset (Sylow 3 H)) f := by
     intro Q₁ _ Q₂ _ hne; change Disjoint (f Q₁) (f Q₂); rw [disjoint_left]; intro x hx1 hx2; simp only [f, mem_filter, mem_univ, true_and] at hx1 hx2
     have hQ1_3 : Nat.card (Q₁ : Subgroup H) = 3 := by rw [Q₁.card_eq_multiplicity, hH3fac, pow_one]
     have hQ2_3 : Nat.card (Q₂ : Subgroup H) = 3 := by rw [Q₂.card_eq_multiplicity, hH3fac, pow_one]
     have hx_ord : orderOf x = 3 := by
       have hd := orderOf_dvd_natCard (⟨x, hx1.2⟩ : (Q₁ : Subgroup H)); rw [← orderOf_coe, hQ1_3] at hd
       rcases (dvd_prime (by norm_num)).mp hd with h1 | h3
       · exact absurd (orderOf_eq_one_iff.mp h1) hx1.1
       · exact h3
     have heq1 : zpowers x = (Q₁ : Subgroup H) :=
       eq_of_le_of_card_ge (zpowers_le.mpr hx1.2) (by rw [card_zpowers, hx_ord, hQ1_3])
     have heq2 : zpowers x = (Q₂ : Subgroup H) :=
       eq_of_le_of_card_ge (zpowers_le.mpr hx2.2) (by rw [card_zpowers, hx_ord, hQ2_3])
     exact hne (Sylow.ext (heq1.symm.trans heq2))
   have hcard_f : ∀ Q : Sylow 3 H, (f Q).card = 2 := by
     intro Q
     have hQ3 : Nat.card (Q : Subgroup H) = 3 := by rw [Q.card_eq_multiplicity, hH3fac, pow_one]
     have heq : f Q = (univ.filter (fun x : H => x ∈ (Q : Subgroup H))).erase 1 := by
       ext x; simp [f, mem_erase, and_comm]
     rw [heq, card_erase_of_mem (by simp), ← Fintype.card_subtype, ← card_eq_fintype_card, hQ3]
   have hsub : (univ : Finset (Sylow 3 H)).biUnion f ⊆ S3 := by
     intro x hx; rw [mem_biUnion] at hx; obtain ⟨Q, _, hxQ⟩ := hx; simp only [f, S3, mem_filter, mem_univ, true_and] at hxQ ⊢; refine ⟨hxQ.1, ?_⟩
     have hQ3 : Nat.card (Q : Subgroup H) = 3 := by rw [Q.card_eq_multiplicity, hH3fac, pow_one]
     have h1' : (⟨x, hxQ.2⟩ : (Q : Subgroup H)) ^ 3 = 1 := by
       have := pow_card_eq_one (x := (⟨x, hxQ.2⟩ : (Q : Subgroup H))); rwa [← card_eq_fintype_card, hQ3] at this
     exact congrArg Subtype.val h1'
   have hS3_ge8 : 8 ≤ S3.card := by
     have hbu : ((univ : Finset (Sylow 3 H)).biUnion f).card = 8 := by
       rw [card_biUnion hdisj, sum_congr rfl (fun Q _ => hcard_f Q), sum_const, smul_eq_mul, card_univ, hSylH4]
     exact hbu ▸ card_le_card hsub
   have hdisj23 : Disjoint S2 S3 := by
     rw [disjoint_left]; intro x hx2 hx3; simp only [S2, S3, mem_filter, mem_univ, true_and] at hx2 hx3
     have hx1 : x = 1 := orderOf_eq_one_iff.mp
       (eq_one_of_dvd_coprimes (by norm_num) (orderOf_dvd_of_pow_eq_one hx2) (orderOf_dvd_of_pow_eq_one hx3.2))
     exact hx3.1 hx1
   have hle12 : (S2 ∪ S3).card ≤ 12 := by
     rw [← hH12, card_eq_fintype_card]; exact card_le_univ _
   rw [card_union_of_disjoint hdisj23] at hle12; omega
lemma alt5_order12_eq_pointStab (H : Subgroup (A5))
   (hH12 : Nat.card H = 12) :
   ∃! i : Fin 5, H = alt5PointStab i := by
 have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
 have hH_ne : H ≠ ⊤ := fun h => by rw [h, card_top, card_alternatingGroup_5] at hH12; omega
 have hH2fac : (Nat.card H).factorization 2 = 2 := by
   rw [hH12, show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
 obtain ⟨V⟩ : Nonempty (Sylow 2 H) := ⟨default⟩
 have hV4 : Nat.card (V : Subgroup H) = 4 := by rw [V.card_eq_multiplicity, hH2fac]; norm_num
 have hVnorm : (V : Subgroup H).Normal := alt5_order12_normal_sylow2 H hH12 hH_ne V; have hVcomm : IsMulCommutative (V : Subgroup H) := isMulCommutative_of_card_prime_sq (p := 2) (by rw [hV4]; norm_num)
 have hVexp2 : ∀ z : (V : Subgroup H), (z.1 : A5) ^ 2 = 1 := by
   intro z; apply alt5_no_order4
   have h1' : z ^ 4 = 1 := by
     have := pow_card_eq_one (x := z); rwa [← card_eq_fintype_card, hV4] at this
   have h2' : z.1 ^ 4 = 1 := congrArg Subtype.val h1'; exact congrArg Subtype.val h2'
 have hVne_card : (univ.filter (fun z : (V : Subgroup H) => z ≠ 1)).card = 3 := by
   have heq : (univ.filter (fun z : (V : Subgroup H) => z ≠ 1)) = univ.erase 1 := by
     ext z; simp
   rw [heq, card_erase_of_mem (mem_univ _), card_univ, ← card_eq_fintype_card, hV4]
 obtain ⟨z₁, hz₁mem, z₂, hz₂mem, hz₁₂ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (univ.filter (fun z : (V : Subgroup H) => z ≠ 1)).card); simp only [mem_filter, mem_univ, true_and] at hz₁mem hz₂mem; have hz₁ne : (z₁.1 : A5) ≠ 1 := fun h => hz₁mem (Subtype.ext (Subtype.ext h)); have hz₂ne : (z₂.1 : A5) ≠ 1 := fun h => hz₂mem (Subtype.ext (Subtype.ext h))
 have hz₁₂ne5 : (z₁.1 : A5) ≠ (z₂.1 : A5) :=
   fun h => hz₁₂ne (Subtype.ext (Subtype.ext h))
 have hz₁₂comm : (z₁.1 : A5) * (z₂.1 : A5) = (z₂.1 : A5) * (z₁.1 : A5) := by
   have := hVcomm.is_comm.comm z₁ z₂; exact congrArg (fun a : (V : Subgroup H) => a.1.1) this
 have hVlist : ∀ z : (V : Subgroup H), z = 1 ∨ z = z₁ ∨ z = z₂ ∨ z = z₁ * z₂ := by
   have h4 : ({(1 : (V : Subgroup H)), z₁, z₂, z₁ * z₂} : Finset (V : Subgroup H)).card = 4 := by
     have hz3_ne1 : z₁ * z₂ ≠ 1 := fun h => hz₁₂ne (by
       have hsq : z₁ * z₁ = 1 := Subtype.ext (Subtype.ext (by
         change (z₁.1 : A5) * (z₁.1 : A5) = 1
         rw [← sq]; exact hVexp2 z₁))
       calc z₁ = z₁ * (z₁ * z₂) := by rw [h, mul_one]
         _ = (z₁ * z₁) * z₂ := by rw [mul_assoc]
         _ = z₂ := by rw [hsq, one_mul])
     have hz3_ne_z1 : z₁ * z₂ ≠ z₁ := fun h => hz₂mem (mul_left_cancel (h.trans (mul_one z₁).symm)); have hz3_ne_z2 : z₁ * z₂ ≠ z₂ := fun h => hz₁mem (mul_right_cancel (h.trans (one_mul z₂).symm)); rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
     · simp [hz3_ne_z2.symm]
     · simp [hz₁₂ne, hz3_ne_z1.symm]
     · simp [hz₁mem.symm, hz₂mem.symm, hz3_ne1.symm]
   have heq : ({(1 : (V : Subgroup H)), z₁, z₂, z₁ * z₂} : Finset (V : Subgroup H)) = univ :=
     eq_univ_of_card _ (by rw [h4, ← card_eq_fintype_card, hV4])
   intro z; have hz : z ∈ ({(1 : (V : Subgroup H)), z₁, z₂, z₁ * z₂} : Finset (V : Subgroup H)) := heq ▸ mem_univ z; simpa [mem_insert, mem_singleton] using hz
 obtain ⟨i, hi_uniq⟩ := alt5_involution_unique_fix z₁.1.1 z₂.1.1 hz₁ne (hVexp2 z₁) hz₂ne (hVexp2 z₂) hz₁₂ne5 hz₁₂comm
 have hfixV : ∀ v : (V : Subgroup H), v.1.1.1 i = i := by
   intro v; have h12 : z₁.1.1.1 i = i ∧ z₂.1.1.1 i = i := (hi_uniq i).mpr rfl
   rcases hVlist v with rfl | rfl | rfl | rfl
   · rfl
   · exact h12.1
   · exact h12.2
   · change (z₁.1.1.1 * z₂.1.1.1) i = i; rw [Perm.mul_apply, h12.2, h12.1]
 have hH_le : H ≤ alt5PointStab i := by
   intro g hg; change g.1 i = i; apply (hi_uniq (g.1 i)).mp
   let gH : H := ⟨g, hg⟩; constructor
   · have hconj : gH⁻¹ * z₁.1 * gH ∈ (V : Subgroup H) := by
       simpa using hVnorm.conj_mem z₁.1 z₁.2 gH⁻¹
     have hfix : (gH⁻¹ * z₁.1 * gH).1.1 i = i := hfixV ⟨gH⁻¹ * z₁.1 * gH, hconj⟩; have hfix' : ((g.1⁻¹ : Perm (Fin 5)) * z₁.1.1.1 * g.1) i = i := hfix; have := congrArg g.1 hfix'; simpa [Perm.mul_apply] using this
   · have hconj : gH⁻¹ * z₂.1 * gH ∈ (V : Subgroup H) := by
       simpa using hVnorm.conj_mem z₂.1 z₂.2 gH⁻¹
     have hfix : (gH⁻¹ * z₂.1 * gH).1.1 i = i := hfixV ⟨gH⁻¹ * z₂.1 * gH, hconj⟩; have hfix' : ((g.1⁻¹ : Perm (Fin 5)) * z₂.1.1.1 * g.1) i = i := hfix; have := congrArg g.1 hfix'; simpa [Perm.mul_apply] using this
 have hH_eq : H = alt5PointStab i := eq_of_le_of_card_ge hH_le (by rw [hH12, alt5PointStab_card i]); refine ⟨i, hH_eq, fun j hj => ?_⟩
 apply alt5_point_stab_unique j i
 intro g hgj; have : g ∈ alt5PointStab i := (hH_eq.symm.trans hj) ▸ hgj; exact this
lemma alt5_sylow3_sup_ne_top_iff (P Q : Sylow 3 (A5)) (hne : P ≠ Q) :
   ((P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) ≠ ⊤) ↔ ∃ i : Fin 5, (P : Subgroup _) ≤ alt5PointStab i ∧ (Q : Subgroup _) ≤ alt5PointStab i := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; constructor
 · intro hntop
   have hge2 : 2 ≤ Nat.card { R : Sylow 3 (A5) //
       (R : Subgroup _) ≤ (P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) } := by
     let p1 : { R : Sylow 3 (A5) //
         (R : Subgroup _) ≤ (P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) } := ⟨P, le_sup_left⟩
     let p2 : { R : Sylow 3 (A5) //
         (R : Subgroup _) ≤ (P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) } := ⟨Q, le_sup_right⟩
     have hne' : p1 ≠ p2 := fun h => hne (congrArg Subtype.val h); rw [card_eq_fintype_card]; exact (card_pair hne').symm.trans_le (card_le_univ {p1, p2})
   have hvals := alt5_proper_sylow3_card ((P : Subgroup (A5)) ⊔ (Q : Subgroup (A5))) hntop
   have h4 : Nat.card { R : Sylow 3 (A5) //
       (R : Subgroup _) ≤ (P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) } = 4 := by
     rcases hvals.1 with h0 | h1 | h4 <;> omega
   have h12 : Nat.card ((P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) : Subgroup _) = 12 := hvals.2.1.mp h4; obtain ⟨i, hi, _⟩ := alt5_order12_eq_pointStab ((P : Subgroup (A5)) ⊔ (Q : Subgroup (A5))) h12; exact ⟨i, hi ▸ le_sup_left, hi ▸ le_sup_right⟩
 · rintro ⟨i, hPi, hQi⟩ htop
   have hle : (⊤ : Subgroup (A5)) ≤ alt5PointStab i := htop ▸ sup_le hPi hQi
   have h60le12 : 60 ≤ 12 := by
     have hd := card_dvd_of_le hle; rw [card_top, card_alternatingGroup_5, alt5PointStab_card i] at hd; exact le_of_dvd (by norm_num) hd
   omega
lemma alt5_sylow3_sup_ne_top_count (P : Sylow 3 (A5)) :
   (univ.filter (fun Q : Sylow 3 (A5) =>
     Q ≠ P ∧ (P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) ≠ ⊤)).card = 6 := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
 have hfacA5 : (Nat.card (A5)).factorization 3 = 1 := by
   rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 have hP3 : Nat.card (P : Subgroup (A5)) = 3 := by rw [P.card_eq_multiplicity, hfacA5, pow_one]
 obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card' (G := (P : Subgroup (A5))) 3 (by rw [hP3])
 have hxne : (x : A5) ≠ 1 := fun h => by
   have : x = 1 := Subtype.ext h; rw [this, orderOf_one] at hxord; omega
 have hx3 : (x : A5) ^ 3 = 1 := by
   have h1' : x ^ 3 = 1 := (congrArg (x ^ ·) hxord.symm).trans (pow_orderOf_eq_one x); exact congrArg Subtype.val h1'
 have hPgen : (P : Subgroup _) = zpowers (x : A5) :=
   (eq_of_le_of_card_ge (zpowers_le.mpr x.2)
     (by rw [card_zpowers, orderOf_coe, hxord, hP3])).symm
 have hfix2 : (univ.filter (fun i : Fin 5 => (x : A5).1 i = i)).card = 2 :=
   alt5_order3_fix_card x.1 hxne hx3
 obtain ⟨i, j, hij, hfix_eq⟩ := card_eq_two.mp hfix2
 have hPi : (P : Subgroup _) ≤ alt5PointStab i := by
   rw [hPgen, zpowers_le]; change (x : A5).1 i = i
   have hi_in : i ∈ univ.filter (fun m : Fin 5 => (x : A5).1 m = m) :=
     hfix_eq.symm ▸ mem_insert_self i {j}
   exact (mem_filter.mp hi_in).2
 have hPj : (P : Subgroup _) ≤ alt5PointStab j := by
   rw [hPgen, zpowers_le]; change (x : A5).1 j = j
   have hj_in : j ∈ univ.filter (fun m : Fin 5 => (x : A5).1 m = m) :=
     hfix_eq.symm ▸ mem_insert_of_mem (mem_singleton_self j)
   exact (mem_filter.mp hj_in).2
 let Si : Finset (Sylow 3 (A5)) :=
   univ.filter (fun Q => Q ≠ P ∧ (Q : Subgroup _) ≤ alt5PointStab i)
 let Sj : Finset (Sylow 3 (A5)) :=
   univ.filter (fun Q => Q ≠ P ∧ (Q : Subgroup _) ≤ alt5PointStab j)
 have hSi3 : Si.card = 3 := by
   have h4 : (univ.filter (fun Q : Sylow 3 (A5) =>
       (Q : Subgroup _) ≤ alt5PointStab i)).card = 4 := by
     rw [← Fintype.card_subtype, ← card_eq_fintype_card]
     exact (alt5_proper_sylow3_card (alt5PointStab i) (fun h => by
       have := alt5PointStab_card i; rw [h, card_top, card_alternatingGroup_5] at this; omega)).2.1.mpr
       (alt5PointStab_card i)
   have heq : Si = (univ.filter (fun Q : Sylow 3 (A5) =>
       (Q : Subgroup _) ≤ alt5PointStab i)).erase P := by
     ext Q; simp [Si, mem_erase]
   rw [heq, card_erase_of_mem (by simp [hPi]), h4]
 have hSj3 : Sj.card = 3 := by
   have h4 : (univ.filter (fun Q : Sylow 3 (A5) =>
       (Q : Subgroup _) ≤ alt5PointStab j)).card = 4 := by
     rw [← Fintype.card_subtype, ← card_eq_fintype_card]
     exact (alt5_proper_sylow3_card (alt5PointStab j) (fun h => by
       have := alt5PointStab_card j; rw [h, card_top, card_alternatingGroup_5] at this; omega)).2.1.mpr
       (alt5PointStab_card j)
   have heq : Sj = (univ.filter (fun Q : Sylow 3 (A5) =>
       (Q : Subgroup _) ≤ alt5PointStab j)).erase P := by
     ext Q; simp [Sj, mem_erase]
   rw [heq, card_erase_of_mem (by simp [hPj]), h4]
 have hdisj : Disjoint Si Sj := by
   rw [disjoint_left]; intro Q hQi hQj; simp only [Si, Sj, mem_filter, mem_univ, true_and] at hQi hQj
   have hQ3 : Nat.card (Q : Subgroup (A5)) = 3 := by rw [Q.card_eq_multiplicity, hfacA5, pow_one]
   obtain ⟨y, hyord⟩ := exists_prime_orderOf_dvd_card' (G := (Q : Subgroup (A5))) 3 (by rw [hQ3])
   have hyne : (y : A5) ≠ 1 := fun h => by
     have : y = 1 := Subtype.ext h; rw [this, orderOf_one] at hyord; omega
   have hy3 : (y : A5) ^ 3 = 1 := by
     have h1' : y ^ 3 = 1 := (congrArg (y ^ ·) hyord.symm).trans (pow_orderOf_eq_one y); exact congrArg Subtype.val h1'
   have hQgen : (Q : Subgroup _) = zpowers (y : A5) :=
     (eq_of_le_of_card_ge (zpowers_le.mpr y.2)
       (by rw [card_zpowers, orderOf_coe, hyord, hQ3])).symm
   have hfixy_sub : ({i, j} : Finset (Fin 5)) ⊆ univ.filter (fun k : Fin 5 => y.1.1 k = k) := by
     intro k hk; simp only [mem_insert, mem_singleton] at hk; simp only [mem_filter, mem_univ, true_and]
     rcases hk with rfl | rfl
     · exact hQi.2 y.2
     · exact hQj.2 y.2
   have hfixy_eq : univ.filter (fun k : Fin 5 => y.1.1 k = k) = {i, j} :=
     (eq_of_subset_of_card_le hfixy_sub (by rw [alt5_order3_fix_card y.1 hyne hy3, card_pair hij])).symm
   have hsame : ∀ k : Fin 5, x.1.1 k = k ↔ y.1.1 k = k := fun k => by
     have := Finset.ext_iff.mp (hfix_eq.trans hfixy_eq.symm) k; simpa using this
   rcases (alt5_order3_same_fix_iff x.1 y.1 hxne hx3 hyne hy3).mp hsame with heq | hinv
   · exact hQi.1 (Sylow.ext (hQgen.trans (by rw [heq]; exact hPgen.symm)))
   · exact hQi.1 (Sylow.ext (hQgen.trans (by rw [hinv, zpowers_inv]; exact hPgen.symm)))
 have hunion : univ.filter (fun Q : Sylow 3 (A5) =>
     Q ≠ P ∧ (P : Subgroup (A5)) ⊔ (Q : Subgroup (A5)) ≠ ⊤) = Si ∪ Sj := by
   ext Q
   simp only [mem_filter, mem_univ, true_and, mem_union, Si, Sj]; constructor
   · rintro ⟨hne, hntop⟩
     obtain ⟨k, hPk, hQk⟩ := (alt5_sylow3_sup_ne_top_iff P Q hne.symm).mp hntop; have hkx : x.1.1 k = k := hPk x.2; have hkmem : k ∈ ({i, j} : Finset (Fin 5)) := hfix_eq ▸ mem_filter.mpr ⟨mem_univ k, hkx⟩; simp only [mem_insert, mem_singleton] at hkmem
     rcases hkmem with rfl | rfl
     · exact Or.inl ⟨hne, hQk⟩
     · exact Or.inr ⟨hne, hQk⟩
   · rintro (⟨hne, hQi⟩ | ⟨hne, hQj⟩)
     · exact ⟨hne, (alt5_sylow3_sup_ne_top_iff P Q hne.symm).mpr ⟨i, hPi, hQi⟩⟩
     · exact ⟨hne, (alt5_sylow3_sup_ne_top_iff P Q hne.symm).mpr ⟨j, hPj, hQj⟩⟩
 rw [hunion, card_union_of_disjoint hdisj, hSi3, hSj3]
lemma alt5_unique_partner
   (H₁ H₂ : Subgroup (A5)) (hH₁ : Nat.card H₁ = 12) (hH₂ : Nat.card H₂ = 12)
   (hHne : H₁ ≠ H₂) (P₀ P₁ : Sylow 3 (A5))
   (hP₀1 : (P₀ : Subgroup _) ≤ H₁) (hP₀2 : (P₀ : Subgroup _) ≤ H₂)
   (hP₁1 : (P₁ : Subgroup _) ≤ H₁) (hP₁ne : P₁ ≠ P₀) :
   ∃! P₂ : Sylow 3 (A5), (P₂ : Subgroup _) ≤ H₂ ∧ P₂ ≠ P₀ ∧ (P₁ : Subgroup (A5)) ⊔ (P₂ : Subgroup (A5)) ≠ ⊤ := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; obtain ⟨i, rfl, _⟩ := alt5_order12_eq_pointStab H₁ hH₁; obtain ⟨j, rfl, _⟩ := alt5_order12_eq_pointStab H₂ hH₂; have hij : i ≠ j := fun h => hHne (by rw [h])
 have hfacA5 : (Nat.card (A5)).factorization 3 = 1 := by
   rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 have hP0_3 : Nat.card (P₀ : Subgroup (A5)) = 3 := by rw [P₀.card_eq_multiplicity, hfacA5, pow_one]
 have hP1_3 : Nat.card (P₁ : Subgroup (A5)) = 3 := by rw [P₁.card_eq_multiplicity, hfacA5, pow_one]
 obtain ⟨x₀, hx₀ord⟩ := exists_prime_orderOf_dvd_card' (G := (P₀ : Subgroup (A5))) 3 (by rw [hP0_3]); obtain ⟨x₁, hx₁ord⟩ := exists_prime_orderOf_dvd_card' (G := (P₁ : Subgroup (A5))) 3 (by rw [hP1_3])
 have hx₀ne : (x₀ : A5) ≠ 1 := fun h => by
   have : x₀ = 1 := Subtype.ext h; rw [this, orderOf_one] at hx₀ord; omega
 have hx₀3 : (x₀ : A5) ^ 3 = 1 := by
   exact congrArg Subtype.val ((congrArg (x₀ ^ ·) hx₀ord.symm).trans (pow_orderOf_eq_one x₀))
 have hx₁ne : (x₁ : A5) ≠ 1 := fun h => by
   have : x₁ = 1 := Subtype.ext h; rw [this, orderOf_one] at hx₁ord; omega
 have hx₁3 : (x₁ : A5) ^ 3 = 1 := by
   exact congrArg Subtype.val ((congrArg (x₁ ^ ·) hx₁ord.symm).trans (pow_orderOf_eq_one x₁))
 have hP0gen : (P₀ : Subgroup _) = zpowers x₀.1 :=
   (eq_of_le_of_card_ge (zpowers_le.mpr x₀.2)
     (by rw [card_zpowers, orderOf_coe, hx₀ord, hP0_3])).symm
 have hP1gen : (P₁ : Subgroup _) = zpowers x₁.1 :=
   (eq_of_le_of_card_ge (zpowers_le.mpr x₁.2)
     (by rw [card_zpowers, orderOf_coe, hx₁ord, hP1_3])).symm
 have hfix0 : univ.filter (fun m : Fin 5 => x₀.1.1 m = m) = {i, j} := by
   have hsub : ({i, j} : Finset (Fin 5)) ⊆ univ.filter (fun m : Fin 5 => x₀.1.1 m = m) := by
     intro m hm; simp only [mem_insert, mem_singleton] at hm; simp only [mem_filter, mem_univ, true_and]
     rcases hm with rfl | rfl
     · exact hP₀1 x₀.2
     · exact hP₀2 x₀.2
   exact (eq_of_subset_of_card_le hsub (by rw [alt5_order3_fix_card x₀.1 hx₀ne hx₀3, card_pair hij])).symm
 have hfix1_2 := alt5_order3_fix_card x₁.1 hx₁ne hx₁3; have hi_fix1 : x₁.1.1 i = i := hP₁1 x₁.2
 have hother : ((univ.filter (fun m : Fin 5 => x₁.1.1 m = m)).erase i).card = 1 := by
   rw [card_erase_of_mem (by simp [hi_fix1]), hfix1_2]
 obtain ⟨k, hk_eq⟩ := card_eq_one.mp hother
 have hkmem : k ∈ (univ.filter (fun m : Fin 5 => x₁.1.1 m = m)).erase i :=
   hk_eq.symm ▸ mem_singleton_self k
 have hki : k ≠ i := (mem_erase.mp hkmem).1; have hk_fix1 : x₁.1.1 k = k := (mem_filter.mp (mem_erase.mp hkmem).2).2
 have hfix1 : univ.filter (fun m : Fin 5 => x₁.1.1 m = m) = {i, k} := by
   have hsub : ({i, k} : Finset (Fin 5)) ⊆ univ.filter (fun m : Fin 5 => x₁.1.1 m = m) := by
     intro m hm; simp only [mem_insert, mem_singleton] at hm; simp only [mem_filter, mem_univ, true_and]
     rcases hm with rfl | rfl <;> assumption
   exact (eq_of_subset_of_card_le hsub (by rw [hfix1_2, card_pair hki.symm])).symm
 have hkj : k ≠ j := by
   intro hkj_eq
   have hsame : ∀ m : Fin 5, x₀.1.1 m = m ↔ x₁.1.1 m = m := fun m => by
     have := Finset.ext_iff.mp (hfix0.trans (hkj_eq ▸ hfix1).symm) m; simpa using this
   rcases (alt5_order3_same_fix_iff x₀.1 x₁.1 hx₀ne hx₀3 hx₁ne hx₁3).mp hsame with heq | hinv
   · exact hP₁ne (Sylow.ext (hP1gen.trans (by rw [heq]; exact hP0gen.symm)))
   · exact hP₁ne (Sylow.ext (hP1gen.trans (by rw [hinv, zpowers_inv]; exact hP0gen.symm)))
 obtain ⟨x₂, hx₂ne, hx₂3, hx₂j, hx₂k⟩ := alt5_exists_order3_fixing_pair j k hkj.symm
 have hx₂ord : orderOf x₂ = 3 := by
   rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hx₂3) with h1 | h3
   · exact absurd (orderOf_eq_one_iff.mp h1) hx₂ne
   · exact h3
 let P₂ : Sylow 3 (A5) := Sylow.ofCard (zpowers x₂) (by
   rw [card_zpowers, hx₂ord, hfacA5, pow_one])
 have hfix2 : univ.filter (fun m : Fin 5 => x₂.1 m = m) = {j, k} := by
   have hsub : ({j, k} : Finset (Fin 5)) ⊆ univ.filter (fun m : Fin 5 => x₂.1 m = m) := by
     intro m hm; simp only [mem_insert, mem_singleton] at hm; simp only [mem_filter, mem_univ, true_and]
     rcases hm with rfl | rfl <;> assumption
   exact (eq_of_subset_of_card_le hsub (by rw [alt5_order3_fix_card x₂ hx₂ne hx₂3, card_pair hkj.symm])).symm
 have hP₂_le_j : (P₂ : Subgroup _) ≤ alt5PointStab j := zpowers_le.mpr hx₂j; have hP₂_le_k : (P₂ : Subgroup _) ≤ alt5PointStab k := zpowers_le.mpr hx₂k
 have hP₁_le_k : (P₁ : Subgroup _) ≤ alt5PointStab k := by rw [hP1gen, zpowers_le]; exact hk_fix1
 have hP₂ne0 : P₂ ≠ P₀ := by
   intro heq; have hx₂in0 : x₂ ∈ (P₀ : Subgroup _) := heq ▸ mem_zpowers x₂; have hi2 : x₂.1 i = i := hP₀1 hx₂in0; have : i ∈ ({j, k} : Finset (Fin 5)) := hfix2 ▸ mem_filter.mpr ⟨mem_univ i, hi2⟩; simp only [mem_insert, mem_singleton] at this
   rcases this with rfl | rfl
   · exact hij rfl
   · exact hki rfl
 have hP₁ne2 : P₁ ≠ P₂ := by
   intro heq; have hx₁in2 : x₁.1 ∈ (P₂ : Subgroup _) := heq ▸ x₁.2; have hj1 : x₁.1.1 j = j := hP₂_le_j hx₁in2; have : j ∈ ({i, k} : Finset (Fin 5)) := hfix1 ▸ mem_filter.mpr ⟨mem_univ j, hj1⟩; simp only [mem_insert, mem_singleton] at this
   rcases this with rfl | rfl
   · exact hij rfl
   · exact hkj rfl
 refine ⟨P₂, ⟨hP₂_le_j, hP₂ne0, (alt5_sylow3_sup_ne_top_iff P₁ P₂ hP₁ne2).mpr ⟨k, hP₁_le_k, hP₂_le_k⟩⟩, ?_⟩
 rintro Q ⟨hQj, hQne0, hQsup⟩
 have hQne1 : P₁ ≠ Q := by
   intro heq; have : (P₁ : Subgroup _) ≤ alt5PointStab j := heq ▸ hQj; have hj1 : x₁.1.1 j = j := this x₁.2; have : j ∈ ({i, k} : Finset (Fin 5)) := hfix1 ▸ mem_filter.mpr ⟨mem_univ j, hj1⟩; simp only [mem_insert, mem_singleton] at this
   rcases this with rfl | rfl
   · exact hij rfl
   · exact hkj rfl
 obtain ⟨m, hP₁m, hQm⟩ := (alt5_sylow3_sup_ne_top_iff P₁ Q hQne1).mp hQsup; have hm_in1 : m ∈ ({i, k} : Finset (Fin 5)) := hfix1 ▸ mem_filter.mpr ⟨mem_univ m, hP₁m x₁.2⟩; simp only [mem_insert, mem_singleton] at hm_in1
 have hQ3 : Nat.card (Q : Subgroup (A5)) = 3 := by rw [Q.card_eq_multiplicity, hfacA5, pow_one]
 obtain ⟨y, hyord⟩ := exists_prime_orderOf_dvd_card' (G := (Q : Subgroup (A5))) 3 (by rw [hQ3])
 have hyne : (y : A5) ≠ 1 := fun h => by
   have : y = 1 := Subtype.ext h; rw [this, orderOf_one] at hyord; omega
 have hy3 : (y : A5) ^ 3 = 1 := by
   exact congrArg Subtype.val ((congrArg (y ^ ·) hyord.symm).trans (pow_orderOf_eq_one y))
 have hQgen : (Q : Subgroup _) = zpowers y.1 :=
   (eq_of_le_of_card_ge (zpowers_le.mpr y.2)
     (by rw [card_zpowers, orderOf_coe, hyord, hQ3])).symm
 rcases hm_in1 with hmi | hmk
 · exfalso
   have hQi : (Q : Subgroup _) ≤ alt5PointStab i := hmi ▸ hQm
   have hsub : ({i, j} : Finset (Fin 5)) ⊆ univ.filter (fun r : Fin 5 => y.1.1 r = r) := by
     intro r hr; simp only [mem_insert, mem_singleton] at hr; simp only [mem_filter, mem_univ, true_and]
     rcases hr with rfl | rfl
     · exact hQi y.2
     · exact hQj y.2
   have hfixy := (eq_of_subset_of_card_le hsub (by rw [alt5_order3_fix_card y.1 hyne hy3, card_pair hij])).symm
   have hsame : ∀ r : Fin 5, x₀.1.1 r = r ↔ y.1.1 r = r := fun r => by
     have := Finset.ext_iff.mp (hfix0.trans hfixy.symm) r; simpa using this
   rcases (alt5_order3_same_fix_iff x₀.1 y.1 hx₀ne hx₀3 hyne hy3).mp hsame with heq | hinv
   · exact hQne0 (Sylow.ext (hQgen.trans (by rw [heq]; exact hP0gen.symm)))
   · exact hQne0 (Sylow.ext (hQgen.trans (by rw [hinv, zpowers_inv]; exact hP0gen.symm)))
 · have hQk : (Q : Subgroup _) ≤ alt5PointStab k := hmk ▸ hQm
   have hsub : ({j, k} : Finset (Fin 5)) ⊆ univ.filter (fun r : Fin 5 => y.1.1 r = r) := by
     intro r hr; simp only [mem_insert, mem_singleton] at hr; simp only [mem_filter, mem_univ, true_and]
     rcases hr with rfl | rfl
     · exact hQj y.2
     · exact hQk y.2
   have hfixy := (eq_of_subset_of_card_le hsub (by rw [alt5_order3_fix_card y.1 hyne hy3, card_pair hkj.symm])).symm
   have hsame : ∀ r : Fin 5, x₂.1 r = r ↔ y.1.1 r = r := fun r => by
     have := Finset.ext_iff.mp (hfix2.trans hfixy.symm) r; simpa using this
   rcases (alt5_order3_same_fix_iff x₂ y.1 hx₂ne hx₂3 hyne hy3).mp hsame with heq | hinv
   · exact Sylow.ext (hQgen.trans (by rw [heq]; rfl))
   · exact Sylow.ext (hQgen.trans (by rw [hinv, zpowers_inv]; rfl))
lemma Ctx.card_le_12_of_le_cent_disj_no5 (ctx : Ctx G) (Z : Omega ctx) (H : Subgroup G)
   (hHC : H ≤ centralizer (Z.1 : Set G)) (hdisj : H ⊓ Z.1 = ⊥) (hno5 : ¬ 5 ∣ Nat.card H) :
   Nat.card H ≤ 12 := by
 let C : Subgroup G := centralizer (Z.1 : Set G); let ZC : Subgroup C := Z.1.subgroupOf C
 have hZleC : Z.1 ≤ C := by
   intro a ha b hb; have hZ3 : Nat.card Z.1 = 3 := ctx.card_elem Z; have hZcomm : IsMulCommutative Z.1 := (isCyclic_of_prime_card hZ3).isMulCommutative; exact congrArg Subtype.val (hZcomm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
 have hZnorm : ZC.Normal := by
   constructor; intro a ha g
   have hcomm : g.1 * a.1 = a.1 * g.1 := (g.2 a.1 ha).symm; change g.1 * a.1 * g.1⁻¹ ∈ Z.1; rw [hcomm, mul_inv_cancel_right]; exact ha
 let fK : ctx.K Z →* C ⧸ ZC := (mk' ZC).comp (inclusion (ctx.K_le_cent Z))
 have hfK_inj : Injective fK := by
   rw [← ker_eq_bot_iff, eq_bot_iff]; intro x hx; rw [mem_bot]
   have hxZ : (⟨x.1, ctx.K_le_cent Z x.2⟩ : C) ∈ ZC := by
     have : (mk' ZC) ⟨x.1, ctx.K_le_cent Z x.2⟩ = 1 := hx; change (⟨x.1, ctx.K_le_cent Z x.2⟩ : C) ∈ (mk' ZC).ker at this; rwa [ker_mk'] at this
   have hinf : (x : G) ∈ ctx.K Z ⊓ Z.1 := ⟨x.2, hxZ⟩; rw [ctx.K_disj Z, mem_bot] at hinf; exact Subtype.ext hinf
 have hQ60 : Nat.card (C ⧸ ZC) = 60 := by
   have hZC3 : Nat.card ZC = 3 :=
     (card_congr (subgroupOfEquivOfLe hZleC).toEquiv).trans (ctx.card_elem Z)
   have hm := ZC.card_mul_index; change Nat.card ZC * Nat.card (C ⧸ ZC) = Nat.card C at hm; rw [hZC3, ctx.card_cent Z] at hm; omega
 let eQ : (C ⧸ ZC) ≃* ctx.K Z :=
   (MulEquiv.ofBijective fK ((Nat.bijective_iff_injective_and_card fK).mpr ⟨hfK_inj, by rw [ctx.K_card Z, hQ60]⟩)).symm
 obtain ⟨e5⟩ := ctx.K_iso Z
 let f : H →* A5 :=
   (e5.toMonoidHom.comp eQ.toMonoidHom).comp ((mk' ZC).comp (inclusion hHC))
 have hfinj : Injective f := by
   rw [← ker_eq_bot_iff, eq_bot_iff]; intro x hx; rw [mem_bot]
   have hxZ : (⟨x.1, hHC x.2⟩ : C) ∈ ZC := by
     have h1 : (mk' ZC) (inclusion hHC x) = 1 :=
       eQ.injective (e5.injective (by
         have : e5 (eQ ((mk' ZC) (inclusion hHC x))) = 1 := hx
         rwa [map_one, map_one]))
     change inclusion hHC x ∈ (mk' ZC).ker at h1; rw [ker_mk'] at h1; exact h1
   have hinf : (x : G) ∈ H ⊓ Z.1 := ⟨x.2, hxZ⟩; rw [hdisj, mem_bot] at hinf; exact Subtype.ext hinf
 have hcard_eq : Nat.card f.range = Nat.card H :=
   (card_congr (Equiv.ofBijective f.rangeRestrict
     ⟨fun a b h => hfinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)).symm
 have hne_top : f.range ≠ ⊤ := fun htop => hno5 (by
   rw [← hcard_eq, htop, card_top, card_alternatingGroup_5]; norm_num)
 rw [← hcard_eq]; exact alt5_proper_card_le_12 f.range hne_top
noncomputable def Ctx.Q' (ctx : Ctx G) (X Y : Omega ctx) : Finset (Omega ctx) :=
 univ.filter (fun W => W.1 ≤ X.1 ⊔ Y.1)
lemma Ctx.quad_facts (ctx : Ctx G) {X Y : Omega ctx} (h : ctx.adj X Y) :
   let A : Subgroup G := ctx.K X ⊓ ctx.K Y; let B : Subgroup G := X.1 ⊔ Y.1
   Nat.card A = 12 ∧ Subgroup.center A = ⊥ ∧ B = centralizer (A : Set G) ∧ Nat.card B = 12 ∧ Subgroup.center B = ⊥ ∧ centralizer (B : Set G) = A ∧ (ctx.Q' X Y).card = 4 ∧ X ∈ ctx.Q' X Y ∧ Y ∈ ctx.Q' X Y ∧ (∀ U ∈ ctx.Q' X Y, ∀ V ∈ ctx.Q' X Y, U ≠ V → ctx.adj U V ∧ U.1 ⊔ V.1 = B ∧ ctx.K U ⊓ ctx.K V = A ∧ ctx.Q' U V = ctx.Q' X Y ∧ ctx.Ncomm U ∩ ctx.Ncomm V = ctx.Ncomm X ∩ ctx.Ncomm Y) := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; let A : Subgroup G := ctx.K X ⊓ ctx.K Y; let B : Subgroup G := X.1 ⊔ Y.1; have hvals := ctx.commonCount_values h.1; have hA12 : Nat.card A = 12 := hvals.2.1.mp h.2; have hAcent : Subgroup.center A = ⊥ := hvals.2.2 hA12; obtain ⟨Z, hZmem⟩ := Finset.card_pos.mp (by rw [show (ctx.Ncomm X ∩ ctx.Ncomm Y).card = 4 from h.2]; norm_num); have hZX : ctx.comm Z X := ctx.comm_symm.mp ((ctx.mem_Ncomm X Z).mp (mem_inter.mp hZmem).1); have hZY : ctx.comm Z Y := ctx.comm_symm.mp ((ctx.mem_Ncomm Y Z).mp (mem_inter.mp hZmem).2); obtain ⟨PX, hPX⟩ := (ctx.comm_iff_sylow3 Z X).mp hZX; obtain ⟨PY, hPY⟩ := (ctx.comm_iff_sylow3 Z Y).mp hZY; have hXleKZ : X.1 ≤ ctx.K Z := hPX ▸ map_subtype_le _; have hYleKZ : Y.1 ≤ ctx.K Z := hPY ▸ map_subtype_le _; have hBleKZ : B ≤ ctx.K Z := sup_le hXleKZ hYleKZ
 have hBleCA : B ≤ centralizer (A : Set G) := by
   refine sup_le ?_ ?_
   · intro x hx a ha; exact (ctx.K_le_cent X ha.1 x hx).symm
   · intro y hy a ha; exact (ctx.K_le_cent Y ha.2 y hy).symm
 have hno5_CA : ¬ 5 ∣ Nat.card (centralizer (A : Set G)) := by
   intro h5; obtain ⟨u, huord⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (A : Set G)) 5 h5
   have huordG : orderOf (u : G) = 5 := by rwa [orderOf_coe]
   have hAleCu : A ≤ centralizer {(u : G)} := fun a ha =>
     Subgroup.mem_centralizer_singleton_iff.mpr (u.2 a ha)
   have h12dvd15 : 12 ∣ 15 := by
     have := card_dvd_of_le hAleCu; rwa [hA12, ctx.cent_order5_card (u : G) huordG] at this
   norm_num at h12dvd15
 have hZleA : Z.1 ≤ A := by
   obtain ⟨P1, hP1⟩ := (ctx.comm_iff_sylow3 X Z).mp (ctx.comm_symm.mp hZX); obtain ⟨P2, hP2⟩ := (ctx.comm_iff_sylow3 Y Z).mp (ctx.comm_symm.mp hZY); exact le_inf (hP1 ▸ map_subtype_le _) (hP2 ▸ map_subtype_le _)
 have hCA_le_CZ : centralizer (A : Set G) ≤ centralizer (Z.1 : Set G) :=
   Subgroup.centralizer_le hZleA
 have hCA_disj_Z : centralizer (A : Set G) ⊓ Z.1 = ⊥ := by
   rw [eq_bot_iff]; rintro z ⟨hzCA, hzZ⟩; have hzA : z ∈ A := hZleA hzZ
   have hzcent : (⟨z, hzA⟩ : A) ∈ Subgroup.center A := by
     rw [Subgroup.mem_center_iff]; intro a; exact Subtype.ext (hzCA a.1 a.2)
   rw [hAcent, mem_bot] at hzcent; exact mem_bot.mpr (congrArg Subtype.val hzcent)
 have hCA_le12 : Nat.card (centralizer (A : Set G)) ≤ 12 :=
   ctx.card_le_12_of_le_cent_disj_no5 Z (centralizer (A : Set G)) hCA_le_CZ hCA_disj_Z hno5_CA
 obtain ⟨eZ⟩ := ctx.K_iso Z; let B5 : Subgroup (A5) := (B.subgroupOf (ctx.K Z)).map eZ.toMonoidHom
 have hBcard_eq : Nat.card B5 = Nat.card B := by
   rw [card_congr (((B.subgroupOf (ctx.K Z)).equivMapOfInjective _ eZ.injective).toEquiv.symm), card_congr (subgroupOfEquivOfLe hBleKZ).toEquiv]
 have hB_le12 : Nat.card B ≤ 12 :=
   (le_of_dvd Nat.card_pos (card_dvd_of_le hBleCA)).trans hCA_le12
 have hB5_ne_top : B5 ≠ ⊤ := fun htop => by
   rw [htop, card_top, card_alternatingGroup_5] at hBcard_eq; omega
 have hPX_ne_PY : PX ≠ PY := fun heq => h.1 (Subtype.ext (hPX.symm.trans (by rw [heq]; exact hPY)))
 have hB5_ge2 : 2 ≤ Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ B5 } := by
   let p1 : { P : Sylow 3 (A5) // (P : Subgroup _) ≤ B5 } :=
     ⟨sylowMap eZ PX, by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (le_sup_left : X.1 ≤ B) (hPX ▸ ⟨x, hx, rfl⟩), rfl⟩⟩
   let p2 : { P : Sylow 3 (A5) // (P : Subgroup _) ≤ B5 } :=
     ⟨sylowMap eZ PY, by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (le_sup_right : Y.1 ≤ B) (hPY ▸ ⟨x, hx, rfl⟩), rfl⟩⟩
   have hne' : p1 ≠ p2 := fun heq => hPX_ne_PY ((sylowEquiv eZ).injective (congrArg Subtype.val heq)); rw [card_eq_fintype_card]; exact (card_pair hne').symm.trans_le (card_le_univ {p1, p2})
 have hB5_props := alt5_proper_sylow3_card B5 hB5_ne_top
 have hB5_n4 : Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ B5 } = 4 := by
   rcases hB5_props.1 with h0 | h1 | h4 <;> omega
 have hB12 : Nat.card B = 12 := hBcard_eq ▸ hB5_props.2.1.mp hB5_n4; have hBeqCA : B = centralizer (A : Set G) := eq_of_le_of_card_ge hBleCA (by omega)
 have hBcent : Subgroup.center B = ⊥ := by
   have hcent5 : Subgroup.center B5 = ⊥ := hB5_props.2.2 (hBcard_eq.trans hB12)
   let eB : B ≃* B5 :=
     ((subgroupOfEquivOfLe hBleKZ).symm).trans ((B.subgroupOf (ctx.K Z)).equivMapOfInjective _ eZ.injective)
   rw [eq_bot_iff]; intro z hz; rw [mem_bot]
   have hez : eB z ∈ Subgroup.center B5 := by
     rw [Subgroup.mem_center_iff]; intro y; have := congrArg eB (Subgroup.mem_center_iff.mp hz (eB.symm y)); simpa [map_mul, eB.apply_symm_apply] using this
   rw [hcent5, mem_bot] at hez; exact eB.injective (hez.trans (map_one eB).symm)
 have hCB_eq_A : centralizer (B : Set G) = A := by
   have hAleCB : A ≤ centralizer (B : Set G) := by
     intro a ha b hb; exact (hBeqCA ▸ hb) a ha |>.symm
   have hno5_CB : ¬ 5 ∣ Nat.card (centralizer (B : Set G)) := by
     intro h5; obtain ⟨u, huord⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (B : Set G)) 5 h5
     have huordG : orderOf (u : G) = 5 := by rwa [orderOf_coe]
     have hBleCu : B ≤ centralizer {(u : G)} := fun b hb =>
       Subgroup.mem_centralizer_singleton_iff.mpr (u.2 b hb)
     have h12dvd15 : 12 ∣ 15 := by
       have := card_dvd_of_le hBleCu; rwa [hB12, ctx.cent_order5_card (u : G) huordG] at this
     norm_num at h12dvd15
   have hCB_le_CX : centralizer (B : Set G) ≤ centralizer (X.1 : Set G) :=
     Subgroup.centralizer_le (le_sup_left : X.1 ≤ B)
   have hCB_disj_X : centralizer (B : Set G) ⊓ X.1 = ⊥ := by
     rw [eq_bot_iff]; rintro x ⟨hxCB, hxX⟩; have hxB : x ∈ B := (le_sup_left : X.1 ≤ B) hxX
     have hxcent : (⟨x, hxB⟩ : B) ∈ Subgroup.center B := by
       rw [Subgroup.mem_center_iff]; intro b; exact Subtype.ext (hxCB b.1 b.2)
     rw [hBcent, mem_bot] at hxcent; exact mem_bot.mpr (congrArg Subtype.val hxcent)
   have hCB_le12 := ctx.card_le_12_of_le_cent_disj_no5 X (centralizer (B : Set G)) hCB_le_CX hCB_disj_X hno5_CB; exact (eq_of_le_of_card_ge hAleCB (by omega)).symm
 have hQ'_card : (ctx.Q' X Y).card = 4 := by
   rw [← hB5_n4, Ctx.Q', ← Fintype.card_subtype, ← card_eq_fintype_card]
   have hKZ3fac : (Nat.card (ctx.K Z)).factorization 3 = 1 := by
     rw [ctx.K_card Z, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
   refine card_congr
     { toFun := fun W =>
         let PW : Sylow 3 (ctx.K Z) := Sylow.ofCard (W.1.1.subgroupOf (ctx.K Z)) (by
           rw [card_congr (subgroupOfEquivOfLe (W.2.trans hBleKZ)).toEquiv, ctx.card_elem W.1, hKZ3fac, pow_one])
         ⟨sylowMap eZ PW, by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, W.2 hx, rfl⟩⟩
       invFun := fun P =>
         let PK : Sylow 3 (ctx.K Z) := sylowMap eZ.symm P.1
         ⟨⟨(PK : Subgroup (ctx.K Z)).map (ctx.K Z).subtype, ctx.sylow3_K_mem_Omega Z PK⟩, by
           rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hyx⟩ := hx; obtain ⟨z, hz, hzy⟩ := P.2 hy
           have : x = z := by
             change eZ.symm y = x at hyx; change eZ z = y at hzy; rw [← hyx, ← hzy, eZ.symm_apply_apply]
           rwa [this]⟩
       left_inv := fun W => Subtype.ext (Subtype.ext (by
         ext x
         change (∃ u : ctx.K Z, (∃ y : A5, (∃ v : ctx.K Z, (v : G) ∈ W.1.1 ∧ eZ v = y) ∧ eZ.symm y = u) ∧ (u : G) = x) ↔ x ∈ W.1.1; constructor
         · rintro ⟨u, ⟨y, ⟨v, hv, rfl⟩, hyu⟩, rfl⟩
           rw [eZ.symm_apply_apply] at hyu; rwa [← hyu]
         · intro hx
           exact ⟨⟨x, hBleKZ (W.2 hx)⟩, ⟨eZ ⟨x, hBleKZ (W.2 hx)⟩, ⟨⟨x, hBleKZ (W.2 hx)⟩, hx, rfl⟩, eZ.symm_apply_apply _⟩, rfl⟩))
       right_inv := fun P => Subtype.ext (Sylow.ext (by
         ext y
         change (∃ u : ctx.K Z, (∃ w : ctx.K Z, (∃ v : A5, v ∈ (P.1 : Subgroup _) ∧ eZ.symm v = w) ∧ (w : G) = (u : G)) ∧ eZ u = y) ↔ y ∈ (P.1 : Subgroup _); constructor
         · rintro ⟨u, ⟨w, ⟨v, hv, rfl⟩, hwu⟩, rfl⟩
           have : u = eZ.symm v := Subtype.ext hwu.symm; rw [this, eZ.apply_symm_apply]; exact hv
         · intro hy
           exact ⟨eZ.symm y, ⟨eZ.symm y, ⟨y, hy, rfl⟩, rfl⟩, eZ.apply_symm_apply y⟩)) }
 have hXin : X ∈ ctx.Q' X Y := mem_filter.mpr ⟨mem_univ _, le_sup_left⟩; have hYin : Y ∈ ctx.Q' X Y := mem_filter.mpr ⟨mem_univ _, le_sup_right⟩
 have hpair : ∀ U ∈ ctx.Q' X Y, ∀ V ∈ ctx.Q' X Y, U ≠ V → ctx.adj U V ∧ U.1 ⊔ V.1 = B ∧ ctx.K U ⊓ ctx.K V = A ∧ ctx.Q' U V = ctx.Q' X Y ∧ ctx.Ncomm U ∩ ctx.Ncomm V = ctx.Ncomm X ∩ ctx.Ncomm Y := by
   intro U hU V hV hUVne; have hUleB : U.1 ≤ B := (mem_filter.mp hU).2; have hVleB : V.1 ≤ B := (mem_filter.mp hV).2; have hUVleB : U.1 ⊔ V.1 ≤ B := sup_le hUleB hVleB
   have hUVeqB : U.1 ⊔ V.1 = B := by
     let UV5 : Subgroup (A5) := ((U.1 ⊔ V.1).subgroupOf (ctx.K Z)).map eZ.toMonoidHom
     have hUV5_le : UV5 ≤ B5 := by
       rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hUVleB hx, rfl⟩
     have hUV5_ne : UV5 ≠ ⊤ := fun htop => hB5_ne_top (eq_top_iff.mpr (htop ▸ hUV5_le))
     have hKZ3fac : (Nat.card (ctx.K Z)).factorization 3 = 1 := by
       rw [ctx.K_card Z, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
       simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
     let PU : Sylow 3 (ctx.K Z) := Sylow.ofCard (U.1.subgroupOf (ctx.K Z)) (by
       rw [card_congr (subgroupOfEquivOfLe (hUleB.trans hBleKZ)).toEquiv, ctx.card_elem U, hKZ3fac, pow_one])
     let PV : Sylow 3 (ctx.K Z) := Sylow.ofCard (V.1.subgroupOf (ctx.K Z)) (by
       rw [card_congr (subgroupOfEquivOfLe (hVleB.trans hBleKZ)).toEquiv, ctx.card_elem V, hKZ3fac, pow_one])
     have hPU_ne_PV : PU ≠ PV := fun heq => hUVne (Subtype.ext (by
       have h1 : (PU : Subgroup (ctx.K Z)).map (ctx.K Z).subtype = U.1 :=
         map_subgroupOf_eq_of_le (hUleB.trans hBleKZ)
       have h2 : (PV : Subgroup (ctx.K Z)).map (ctx.K Z).subtype = V.1 :=
         map_subgroupOf_eq_of_le (hVleB.trans hBleKZ)
       rw [← h1, ← h2, heq]))
     have hge2 : 2 ≤ Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ UV5 } := by
       let p1 : { P : Sylow 3 (A5) // (P : Subgroup _) ≤ UV5 } :=
         ⟨sylowMap eZ PU, by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (le_sup_left : U.1 ≤ U.1 ⊔ V.1) hx, rfl⟩⟩
       let p2 : { P : Sylow 3 (A5) // (P : Subgroup _) ≤ UV5 } :=
         ⟨sylowMap eZ PV, by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (le_sup_right : V.1 ≤ U.1 ⊔ V.1) hx, rfl⟩⟩
       have hne' : p1 ≠ p2 := fun heq => hPU_ne_PV ((sylowEquiv eZ).injective (congrArg Subtype.val heq)); rw [card_eq_fintype_card]; exact (card_pair hne').symm.trans_le (card_le_univ {p1, p2})
     have hprops := alt5_proper_sylow3_card UV5 hUV5_ne
     have h4 : Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ UV5 } = 4 := by
       rcases hprops.1 with h0 | h1 | h4 <;> omega
     have hUV5_12 : Nat.card UV5 = 12 := hprops.2.1.mp h4
     have hUV_12 : Nat.card (U.1 ⊔ V.1 : Subgroup G) = 12 := by
       rw [← hUV5_12, card_congr ((((U.1 ⊔ V.1).subgroupOf (ctx.K Z)).equivMapOfInjective _ eZ.injective).toEquiv.symm), card_congr (subgroupOfEquivOfLe (hUVleB.trans hBleKZ)).toEquiv]
     exact eq_of_le_of_card_ge hUVleB (by rw [hUV_12, hB12])
   have hAB_disj : A ⊓ B = ⊥ := by
     rw [eq_bot_iff]; rintro x ⟨hxA, hxB⟩
     have hxcent : (⟨x, hxB⟩ : B) ∈ Subgroup.center B := by
       rw [Subgroup.mem_center_iff]; intro b; exact Subtype.ext (hBleCA b.2 x hxA).symm
     rw [hBcent, mem_bot] at hxcent; exact mem_bot.mpr (congrArg Subtype.val hxcent)
   have hUleCA : U.1 ≤ centralizer (A : Set G) := hBeqCA ▸ hUleB; have hVleCA : V.1 ≤ centralizer (A : Set G) := hBeqCA ▸ hVleB
   have hsub_comm : ctx.Ncomm X ∩ ctx.Ncomm Y ⊆ ctx.Ncomm U ∩ ctx.Ncomm V := by
     intro W hW; rw [mem_inter, ctx.mem_Ncomm, ctx.mem_Ncomm] at hW ⊢; obtain ⟨P1, hP1⟩ := (ctx.comm_iff_sylow3 X W).mp hW.1; obtain ⟨P2, hP2⟩ := (ctx.comm_iff_sylow3 Y W).mp hW.2; have hWleA : W.1 ≤ A := le_inf (hP1 ▸ map_subtype_le _) (hP2 ▸ map_subtype_le _)
     have hUW : ctx.comm U W := by
       refine ⟨fun heq => ?_, fun a ha b hb => (hUleCA ha b (hWleA hb)).symm⟩
       have hle : W.1 ≤ A ⊓ B := le_inf hWleA (heq ▸ hUleB); rw [hAB_disj] at hle
       have h1 : Nat.card W.1 ∣ 1 := by simpa [Subgroup.card_bot] using card_dvd_of_le hle
       have := Nat.eq_one_of_dvd_one h1; have := ctx.card_elem W; omega
     have hVW : ctx.comm V W := by
       refine ⟨fun heq => ?_, fun a ha b hb => (hVleCA ha b (hWleA hb)).symm⟩
       have hle : W.1 ≤ A ⊓ B := le_inf hWleA (heq ▸ hVleB); rw [hAB_disj] at hle
       have h1 : Nat.card W.1 ∣ 1 := by simpa [Subgroup.card_bot] using card_dvd_of_le hle
       have := Nat.eq_one_of_dvd_one h1; have := ctx.card_elem W; omega
     exact ⟨hUW, hVW⟩
   have hge4 : 4 ≤ ctx.commonCount U V := by
     have := card_le_card hsub_comm; rwa [show (ctx.Ncomm X ∩ ctx.Ncomm Y).card = 4 from h.2] at this
   have hc4 : ctx.commonCount U V = 4 := by
     rcases (ctx.commonCount_values hUVne).1 with h0 | h1 | h4 <;> omega
   have hNcomm_eq : ctx.Ncomm U ∩ ctx.Ncomm V = ctx.Ncomm X ∩ ctx.Ncomm Y :=
     (eq_of_subset_of_card_le hsub_comm (by rw [show (ctx.Ncomm X ∩ ctx.Ncomm Y).card = 4 from h.2]; exact hc4.le)).symm
   have hKUV12 : Nat.card (ctx.K U ⊓ ctx.K V : Subgroup G) = 12 := (ctx.commonCount_values hUVne).2.1.mp hc4
   have hKUV_le_A : ctx.K U ⊓ ctx.K V ≤ A := by
     rw [← hCB_eq_A, ← hUVeqB]; intro g ⟨hgU, hgV⟩ b hb
     have hB_le_Cg : U.1 ⊔ V.1 ≤ centralizer {g} := sup_le
       (fun u hu => Subgroup.mem_centralizer_singleton_iff.mpr (ctx.K_le_cent U hgU u hu))
       (fun v hv => Subgroup.mem_centralizer_singleton_iff.mpr (ctx.K_le_cent V hgV v hv))
     exact Subgroup.mem_centralizer_singleton_iff.mp (hB_le_Cg hb)
   have hKUV_eq_A : ctx.K U ⊓ ctx.K V = A := eq_of_le_of_card_ge hKUV_le_A (by rw [hKUV12, hA12])
   have hQ'_eq : ctx.Q' U V = ctx.Q' X Y := by simp [Ctx.Q', hUVeqB, B]
   exact ⟨⟨hUVne, hc4⟩, hUVeqB, hKUV_eq_A, hQ'_eq, hNcomm_eq⟩
 exact ⟨hA12, hAcent, hBeqCA, hB12, hBcent, hCB_eq_A, hQ'_card, hXin, hYin, hpair⟩
lemma Ctx.adj_iff_sup_ne_K (ctx : Ctx G) {Y U V : Omega ctx}
   (hU : ctx.comm Y U) (hV : ctx.comm Y V) (hne : U ≠ V) :
   ctx.adj U V ↔ U.1 ⊔ V.1 ≠ ctx.K Y := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; constructor
 · intro hadj htop
   have hB12 := (ctx.quad_facts hadj).2.2.2.1; rw [htop, ctx.K_card Y] at hB12; omega
 ·
   obtain ⟨g, hg⟩ := ctx.smul_T0_surj U; subst hg
   have hsum60 : ∑ Y' ∈ ctx.Ncomm ctx.T0, (ctx.Nadj ctx.T0 ∩ ctx.Ncomm Y').card = 60 := by
     have h1 : ∑ Y' ∈ ctx.Ncomm ctx.T0, (ctx.Nadj ctx.T0 ∩ ctx.Ncomm Y').card = ∑ Y' ∈ ctx.Ncomm ctx.T0, ∑ W ∈ ctx.Nadj ctx.T0, if ctx.comm Y' W then 1 else 0 := by
       refine sum_congr rfl fun Y' _ => ?_
       rw [sum_boole, Nat.cast_id]; congr 1; ext W; simp [mem_inter, ctx.mem_Ncomm]
     rw [h1, sum_comm]
     have h2 : ∀ W ∈ ctx.Nadj ctx.T0, (∑ Y' ∈ ctx.Ncomm ctx.T0, if ctx.comm Y' W then 1 else 0) = 4 := by
       intro W hW; rw [sum_boole, Nat.cast_id]
       have heq : (ctx.Ncomm ctx.T0).filter (fun Y' => ctx.comm Y' W) = ctx.Ncomm ctx.T0 ∩ ctx.Ncomm W := by
         ext Y'; simp [mem_inter, ctx.mem_Ncomm, ctx.comm_symm]
       rw [heq]; exact ((ctx.mem_Nadj ctx.T0 W).mp hW).2
     rw [sum_congr rfl h2, sum_const, smul_eq_mul, ctx.rem45_orbits.1]
   have hcount_eq : ∀ Y₁ ∈ ctx.Ncomm ctx.T0, ∀ Y₂ ∈ ctx.Ncomm ctx.T0, (ctx.Nadj ctx.T0 ∩ ctx.Ncomm Y₁).card = (ctx.Nadj ctx.T0 ∩ ctx.Ncomm Y₂).card := by
     intro Y₁ hY₁ Y₂ hY₂; obtain ⟨P₁, hP₁⟩ := (ctx.comm_iff_sylow3 ctx.T0 Y₁).mp ((ctx.mem_Ncomm ctx.T0 Y₁).mp hY₁); obtain ⟨P₂, hP₂⟩ := (ctx.comm_iff_sylow3 ctx.T0 Y₂).mp ((ctx.mem_Ncomm ctx.T0 Y₂).mp hY₂); obtain ⟨k, hk⟩ := MulAction.exists_smul_eq (ctx.K ctx.T0) P₁ P₂
     have hkT0 : (k : G) • ctx.T0 = ctx.T0 := by
       rw [← mem_stabilizer_iff, ctx.stab_T0, ← conj_map_eq_self_iff]; ext x; simp only [mem_map, coe_toMonoidHom, conj_apply]
       have hcomm : ∀ a ∈ ctx.T0.1, a * (k : G) = (k : G) * a := fun a ha => ctx.K_le_cent ctx.T0 k.2 a ha; constructor
       · rintro ⟨a, ha, rfl⟩; rw [← hcomm a ha]; simpa using ha
       · intro hx; exact ⟨x, hx, by rw [← hcomm x hx]; group⟩
     have hkY : (k : G) • Y₁ = Y₂ := by
       apply Subtype.ext
       rw [ctx.smul_val, ← hP₁, ← hP₂, ← hk]; ext x; simp only [mem_map, coe_subtype, coe_toMonoidHom, conj_apply]
       constructor
       · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
         exact ⟨k * u * k⁻¹, ⟨u, hu, rfl⟩, rfl⟩
       · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
         exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
     let kg : G := k.1; have hkgT0 : kg • ctx.T0 = ctx.T0 := hkT0; have hkgY : kg • Y₁ = Y₂ := hkY; refine card_bij (fun W _ => kg • W) ?_ ?_ ?_
     · intro W hW
       rw [mem_inter, ctx.mem_Nadj, ctx.mem_Ncomm] at hW ⊢
       exact ⟨by rw [← hkgT0]; exact (ctx.adj_smul kg ctx.T0 W).mpr hW.1,
              by rw [← hkgY]; exact (ctx.comm_smul kg Y₁ W).mpr hW.2⟩
     · intro W₁ _ W₂ _ h; exact MulAction.injective kg h
     · intro W hW
       refine ⟨kg⁻¹ • W, ?_, smul_inv_smul kg W⟩
       rw [mem_inter, ctx.mem_Nadj, ctx.mem_Ncomm] at hW ⊢
       have h1 : ctx.adj ctx.T0 (kg⁻¹ • W) :=
         (ctx.adj_smul kg ctx.T0 (kg⁻¹ • W)).mp (by rw [hkgT0, smul_inv_smul]; exact hW.1)
       have h2 : ctx.comm Y₁ (kg⁻¹ • W) :=
         (ctx.comm_smul kg Y₁ (kg⁻¹ • W)).mp (by rw [hkgY, smul_inv_smul]; exact hW.2)
       exact ⟨h1, h2⟩
   let Y0 : Omega ctx := g⁻¹ • Y; let V0 : Omega ctx := g⁻¹ • V
   have hY0mem : Y0 ∈ ctx.Ncomm ctx.T0 := (ctx.mem_Ncomm ctx.T0 Y0).mpr (ctx.comm_symm.mp (by
     have := (ctx.comm_smul g⁻¹ Y (g • ctx.T0)).mpr hU; rwa [inv_smul_smul] at this))
   have hcard6_0 : (ctx.Nadj ctx.T0 ∩ ctx.Ncomm Y0).card = 6 := by
     have hconst := sum_congr rfl (fun Y' hY' => hcount_eq Y' hY' Y0 hY0mem); rw [hconst, sum_const, smul_eq_mul, ctx.card_Ncomm] at hsum60; omega
   have hcard6 : (ctx.Nadj (g • ctx.T0) ∩ ctx.Ncomm Y).card = 6 := by
     rw [← hcard6_0]; refine card_bij (fun W _ => g⁻¹ • W) ?_ ?_ ?_
     · intro W hW
       rw [mem_inter, ctx.mem_Nadj, ctx.mem_Ncomm] at hW ⊢; exact ⟨by simpa [inv_smul_smul] using (ctx.adj_smul g⁻¹ (g • ctx.T0) W).mpr hW.1, (ctx.comm_smul g⁻¹ Y W).mpr hW.2⟩
     · intro W₁ _ W₂ _ h; exact MulAction.injective g⁻¹ h
     · intro W hW
       refine ⟨g • W, ?_, inv_smul_smul g W⟩
       rw [mem_inter, ctx.mem_Nadj, ctx.mem_Ncomm] at hW ⊢
       exact ⟨(ctx.adj_smul g ctx.T0 W).mpr hW.1, by simpa [Y0, smul_inv_smul] using (ctx.comm_smul g Y0 W).mpr hW.2⟩
   let A1 : Finset (Omega ctx) := ctx.Nadj (g • ctx.T0) ∩ ctx.Ncomm Y; let A2 : Finset (Omega ctx) := (ctx.Ncomm Y).filter (fun W => W ≠ g • ctx.T0 ∧ (g • ctx.T0).1 ⊔ W.1 ≠ ctx.K Y)
   have hsub : A1 ⊆ A2 := by
     intro W hW; rw [mem_inter, ctx.mem_Nadj, ctx.mem_Ncomm] at hW; refine mem_filter.mpr ⟨(ctx.mem_Ncomm Y W).mpr hW.2, hW.1.1.symm, fun htop => ?_⟩
     have hB12 := (ctx.quad_facts hW.1).2.2.2.1; rw [htop, ctx.K_card Y] at hB12; omega
   have hA2_6 : A2.card = 6 := by
     obtain ⟨eY⟩ := ctx.K_iso Y; obtain ⟨PU, hPU⟩ := (ctx.comm_iff_sylow3 Y (g • ctx.T0)).mp hU; let P5 : Sylow 3 (A5) := sylowMap eY PU; rw [← alt5_sylow3_sup_ne_top_count P5]
     refine card_bij (fun W hW =>
       sylowMap eY (Classical.choose ((ctx.comm_iff_sylow3 Y W).mp ((ctx.mem_Ncomm Y W).mp (mem_filter.mp hW).1)))) ?_ ?_ ?_
     · intro W hW
       have hW' := mem_filter.mp hW; let PW := Classical.choose ((ctx.comm_iff_sylow3 Y W).mp ((ctx.mem_Ncomm Y W).mp hW'.1))
       have hPW : (PW : Subgroup (ctx.K Y)).map (ctx.K Y).subtype = W.1 :=
         Classical.choose_spec ((ctx.comm_iff_sylow3 Y W).mp ((ctx.mem_Ncomm Y W).mp hW'.1))
       simp only [mem_filter, mem_univ, true_and]
       refine ⟨fun heq => hW'.2.1 (Subtype.ext (by
         have hPeq : PW = PU := (sylowEquiv eY).injective heq
         rw [← hPW, ← hPU, hPeq])), fun htop => hW'.2.2 ?_⟩
       apply eq_of_le_of_card_ge (sup_le (hPU ▸ map_subtype_le _) (hPW ▸ map_subtype_le _))
       have hsup_eq : ((PU : Subgroup (ctx.K Y)) ⊔ PW).map (ctx.K Y).subtype = (g • ctx.T0).1 ⊔ W.1 := by
         rw [Subgroup.map_sup, hPU, hPW]
       have htopK : (PU : Subgroup (ctx.K Y)) ⊔ PW = ⊤ := by
         rw [eq_top_iff]; intro x _; have hx : eY x ∈ (P5 : Subgroup _) ⊔ (sylowMap eY PW : Subgroup _) := htop ▸ mem_top (eY x); have hmap_sup : ((PU : Subgroup (ctx.K Y)) ⊔ PW).map eY.toMonoidHom = (P5 : Subgroup _) ⊔ (sylowMap eY PW : Subgroup _) := Subgroup.map_sup _ _ _; rw [← hmap_sup] at hx; obtain ⟨y, hy, hyx⟩ := hx; rwa [eY.injective hyx] at hy
       rw [← hsup_eq, htopK, ← range_eq_map, Subgroup.range_subtype]
     · intro W₁ hW₁ W₂ hW₂ heq
       have hPeq := (sylowEquiv eY).injective heq; have h1 := Classical.choose_spec ((ctx.comm_iff_sylow3 Y W₁).mp ((ctx.mem_Ncomm Y W₁).mp (mem_filter.mp hW₁).1)); have h2 := Classical.choose_spec ((ctx.comm_iff_sylow3 Y W₂).mp ((ctx.mem_Ncomm Y W₂).mp (mem_filter.mp hW₂).1)); exact Subtype.ext (h1.symm.trans (by rw [hPeq]; exact h2))
     · intro Q5 hQ5
       simp only [mem_filter, mem_univ, true_and] at hQ5; let QK : Sylow 3 (ctx.K Y) := sylowMap eY.symm Q5; let W : Omega ctx := ⟨(QK : Subgroup (ctx.K Y)).map (ctx.K Y).subtype, ctx.sylow3_K_mem_Omega Y QK⟩; have hYW : ctx.comm Y W := (ctx.comm_iff_sylow3 Y W).mpr ⟨QK, rfl⟩
       have hWne : W ≠ g • ctx.T0 := fun heq => hQ5.1 (by
         have h1 : (QK : Subgroup (ctx.K Y)).map (ctx.K Y).subtype = (PU : Subgroup (ctx.K Y)).map (ctx.K Y).subtype :=
           (congrArg Subtype.val heq).trans hPU.symm
         have h2 : QK = PU := Sylow.ext (Subgroup.map_injective (ctx.K Y).subtype_injective h1); have h3 : sylowMap eY QK = P5 := congrArg (sylowMap eY) h2
         exact ((sylowEquiv eY).apply_symm_apply Q5).symm.trans h3)
       have hWntop : (g • ctx.T0).1 ⊔ W.1 ≠ ctx.K Y := fun heq => hQ5.2 (by
         have hmap_sup : ((PU : Subgroup (ctx.K Y)) ⊔ QK).map (ctx.K Y).subtype = ctx.K Y := by
           rw [Subgroup.map_sup, hPU]; exact heq
         have htopK : (PU : Subgroup (ctx.K Y)) ⊔ QK = ⊤ := by
           apply Subgroup.map_injective (ctx.K Y).subtype_injective
           rw [hmap_sup, ← range_eq_map, Subgroup.range_subtype]
         have hmap_e : ((PU : Subgroup (ctx.K Y)) ⊔ QK).map eY.toMonoidHom = (P5 : Subgroup _) ⊔ (Q5 : Subgroup _) := by
           rw [Subgroup.map_sup]; congr 1
           change ((Q5 : Subgroup _).map eY.symm.toMonoidHom).map eY.toMonoidHom = (Q5 : Subgroup _); ext x; simp only [mem_map, coe_toMonoidHom]
           exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [eY.apply_symm_apply], fun hx => ⟨eY.symm x, ⟨x, hx, rfl⟩, eY.apply_symm_apply x⟩⟩
         rw [← hmap_e, htopK, ← range_eq_map, eq_top_iff]
         intro y _; exact ⟨eY.symm y, eY.apply_symm_apply y⟩)
       have hWmem : W ∈ A2 := mem_filter.mpr ⟨(ctx.mem_Ncomm Y W).mpr hYW, hWne, hWntop⟩; refine ⟨W, hWmem, ?_⟩
       have hspec := Classical.choose_spec ((ctx.comm_iff_sylow3 Y W).mp ((ctx.mem_Ncomm Y W).mp (mem_filter.mp hWmem).1))
       have hPeq : Classical.choose ((ctx.comm_iff_sylow3 Y W).mp ((ctx.mem_Ncomm Y W).mp (mem_filter.mp hWmem).1)) = QK :=
         Sylow.ext (Subgroup.map_injective (ctx.K Y).subtype_injective hspec)
       rw [hPeq]; exact (sylowEquiv eY).apply_symm_apply Q5
   have hAeq : A1 = A2 := eq_of_subset_of_card_le hsub (by rw [hcard6, hA2_6]); intro hntop; have hVinA2 : V ∈ A2 := mem_filter.mpr ⟨(ctx.mem_Ncomm Y V).mpr hV, hne.symm, hntop⟩; have hVinA1 : V ∈ A1 := hAeq.symm ▸ hVinA2; exact (ctx.mem_Nadj (g • ctx.T0) V).mp (mem_inter.mp hVinA1).1
lemma Ctx.adj_trans (ctx : Ctx G) {U₁ V₁ U₂ V₂ : Omega ctx}
   (h1 : ctx.adj U₁ V₁) (h2 : ctx.adj U₂ V₂) :
   ∃ g : G, g • U₁ = U₂ ∧ g • V₁ = V₂ := by
 obtain ⟨g₁, rfl⟩ := ctx.smul_T0_surj U₁; obtain ⟨g₂, rfl⟩ := ctx.smul_T0_surj U₂
 have hV1 : g₁⁻¹ • V₁ ∈ ctx.Nadj ctx.T0 := by
   rw [ctx.mem_Nadj]; simpa [inv_smul_smul] using (ctx.adj_smul g₁⁻¹ (g₁ • ctx.T0) V₁).mpr h1
 have hV2 : g₂⁻¹ • V₂ ∈ ctx.Nadj ctx.T0 := by
   rw [ctx.mem_Nadj]; simpa [inv_smul_smul] using (ctx.adj_smul g₂⁻¹ (g₂ • ctx.T0) V₂).mpr h2
 obtain ⟨n, hnN0, hnV⟩ := ctx.rem45_orbits.2.2.1 _ hV1 _ hV2; refine ⟨g₂ * n * g₁⁻¹, ?_, ?_⟩
 · have hnT0 : n • ctx.T0 = ctx.T0 := by rw [← mem_stabilizer_iff, ctx.stab_T0]; exact hnN0
   rw [mul_smul, mul_smul, inv_smul_smul, hnT0]
 · rw [mul_smul, mul_smul, hnV, smul_inv_smul]
lemma Ctx.K0_le_N0 (ctx : Ctx G) : ctx.K0 ≤ normalizer (zpowers ctx.t : Set G) := by
 intro k hk n
 have hcomm : ∀ a ∈ zpowers ctx.t, a * k = k * a := fun a ha =>
   (centralizer_zpowers_eq_singleton ctx.t ▸ ctx.hK0_le) hk a ha
 constructor
 · intro hn; rw [← hcomm n hn]; simpa using hn
 · intro hkn
   have h1 := hcomm (k * n * k⁻¹) hkn
   have : n = k * n * k⁻¹ := by
     calc n = k⁻¹ * ((k * n * k⁻¹) * k) := by group
       _ = k⁻¹ * (k * (k * n * k⁻¹)) := by rw [h1]
       _ = k * n * k⁻¹ := by group
   rwa [this]
instance Ctx.instNormalT0 (ctx : Ctx G) :
   ((zpowers ctx.t).subgroupOf (normalizer (zpowers ctx.t : Set G))).Normal where
 conj_mem a ha g := (g.2 a.1).mp ha
noncomputable def Ctx.pi0 (ctx : Ctx G) :
   normalizer (zpowers ctx.t : Set G) →* Perm (Fin 5) :=
 ctx.eN0.toMonoidHom.comp (mk' ((zpowers ctx.t).subgroupOf (normalizer (zpowers ctx.t : Set G))))
lemma Ctx.pi0_surj (ctx : Ctx G) : Surjective ctx.pi0 :=
 ctx.eN0.surjective.comp (mk'_surjective _)
lemma Ctx.pi0_ker (ctx : Ctx G) :
   ctx.pi0.ker = (zpowers ctx.t).subgroupOf (normalizer (zpowers ctx.t : Set G)) := by
 ext x
 change ctx.eN0 ((mk' _) x) = 1 ↔ x ∈ (zpowers ctx.t).subgroupOf _; rw [map_eq_one_iff ctx.eN0 ctx.eN0.injective]; change x ∈ (mk' _).ker ↔ _; rw [ker_mk']
lemma Ctx.pi0_K0_range (ctx : Ctx G) :
   (ctx.pi0.comp (inclusion ctx.K0_le_N0)).range = A5 := by
 let f : ctx.K0 →* Perm (Fin 5) := ctx.pi0.comp (inclusion ctx.K0_le_N0)
 have hfinj : Injective f := by
   rw [← ker_eq_bot_iff, eq_bot_iff]; intro x hx; rw [mem_bot]; have hxT : inclusion ctx.K0_le_N0 x ∈ ctx.pi0.ker := hx; rw [ctx.pi0_ker] at hxT; have hinf : (x : G) ∈ ctx.K0 ⊓ zpowers ctx.t := ⟨x.2, hxT⟩; rw [ctx.hK0_disj, mem_bot] at hinf; exact Subtype.ext hinf
 have hf60 : Nat.card f.range = 60 := by
   rw [← ctx.hK0_60]
   exact (card_congr (Equiv.ofBijective f.rangeRestrict
     ⟨fun a b h => hfinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩)).symm
 have hle : f.range ≤ A5 := by
   let H : Subgroup (A5) := (f.range ⊓ A5).subgroupOf (A5)
   have hH_card : Nat.card H = Nat.card (f.range ⊓ A5 : Subgroup (Perm (Fin 5))) :=
     card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv
   have hge30 : 30 ≤ Nat.card H := by
     rw [hH_card]
     have hidx : ((f.range ⊓ A5).subgroupOf f.range).index ≤ 2 := by
       let q : f.range →* ℤˣ := Perm.sign.comp f.range.subtype
       have hker : q.ker = (f.range ⊓ A5).subgroupOf f.range := by
         ext x
         change Perm.sign x.1 = 1 ↔ x.1 ∈ f.range ⊓ A5; rw [mem_inf, mem_alternatingGroup]; exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
       rw [← hker]; have h1 : q.ker.index = Nat.card q.range := card_congr (QuotientGroup.quotientKerEquivRange q).toEquiv; rw [h1]; have h2 : Nat.card ℤˣ = 2 := card_units_int; exact le_of_dvd (by omega) (h2 ▸ card_subgroup_dvd_card q.range)
     have hm := ((f.range ⊓ A5).subgroupOf f.range).card_mul_index; rw [card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv, hf60] at hm
     have hmul : Nat.card (f.range ⊓ A5 : Subgroup _) * 2 ≥ 60 := by
       calc 60 = Nat.card (f.range ⊓ A5 : Subgroup _) * ((f.range ⊓ A5).subgroupOf f.range).index := hm.symm
         _ ≤ Nat.card (f.range ⊓ A5 : Subgroup _) * 2 := Nat.mul_le_mul_left _ hidx
     omega
   have hHtop : H = ⊤ := by
     by_contra hne
     have := alt5_proper_card_le_12 H hne; omega
   have hinf60 : Nat.card (f.range ⊓ A5 : Subgroup _) = 60 := by
     rw [← hH_card, hHtop, card_top, card_alternatingGroup_5]
   have heq : (f.range ⊓ A5) = f.range :=
     eq_of_le_of_card_ge inf_le_left (by rw [hinf60, hf60])
   exact heq ▸ inf_le_right
 exact eq_of_le_of_card_ge hle (by rw [hf60, card_alternatingGroup_5])
noncomputable def Ctx.eK0_pi (ctx : Ctx G) : ctx.K0 ≃* A5 :=
 MulEquiv.ofBijective
   ((ctx.pi0.comp (inclusion ctx.K0_le_N0)).codRestrict (A5) (fun x =>
     ctx.pi0_K0_range ▸ ⟨x, rfl⟩))
   ((Nat.bijective_iff_injective_and_card _).mpr ⟨fun a b h => by
     have h1 : ctx.pi0 (inclusion ctx.K0_le_N0 a) = ctx.pi0 (inclusion ctx.K0_le_N0 b) :=
       congrArg Subtype.val h
     have hker : inclusion ctx.K0_le_N0 (a⁻¹ * b) ∈ ctx.pi0.ker := by
       rw [mem_ker, map_mul, map_inv, map_mul, map_inv, h1, inv_mul_cancel]
     rw [ctx.pi0_ker] at hker; have hinf : ((a⁻¹ * b : ctx.K0) : G) ∈ ctx.K0 ⊓ zpowers ctx.t := ⟨(a⁻¹ * b).2, hker⟩; rw [ctx.hK0_disj, mem_bot] at hinf
     exact inv_mul_eq_one.mp (Subtype.ext hinf),
     by rw [ctx.hK0_60, card_alternatingGroup_5]⟩)
lemma Ctx.eK0_pi_apply (ctx : Ctx G) (k : ctx.K0) :
   (ctx.eK0_pi k : Perm (Fin 5)) = ctx.pi0 ⟨k.1, ctx.K0_le_N0 k.2⟩ := rfl
lemma Ctx.K0_conj_mem (ctx : Ctx G) (n : normalizer (zpowers ctx.t : Set G)) (k : ctx.K0) :
   n.1 * k.1 * n.1⁻¹ ∈ ctx.K0 := by
 have h1 : n.1 * k.1 * n.1⁻¹ ∈ ctx.K0.map (conj n.1).toMonoidHom := ⟨k.1, k.2, rfl⟩; have h2 := ctx.K0_norm_by_N0 n.1 n.2; rwa [h2] at h1
lemma Ctx.eK0_pi_conj (ctx : Ctx G) (n : normalizer (zpowers ctx.t : Set G)) (k : ctx.K0) :
   (ctx.eK0_pi ⟨n.1 * k.1 * n.1⁻¹, ctx.K0_conj_mem n k⟩ : Perm (Fin 5)) = ctx.pi0 n * (ctx.eK0_pi k : Perm (Fin 5)) * (ctx.pi0 n)⁻¹ := by
 rw [ctx.eK0_pi_apply, ctx.eK0_pi_apply, ← map_inv, ← map_mul, ← map_mul]; congr 1
lemma Ctx.exists_unique_Phi (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) :
   ∃! i : Fin 5, ((ctx.K0 ⊓ ctx.K X).subgroupOf ctx.K0).map ctx.eK0_pi.toMonoidHom = alt5PointStab i := by
 apply alt5_order12_eq_pointStab
 have h1 : Nat.card (((ctx.K0 ⊓ ctx.K X).subgroupOf ctx.K0).map ctx.eK0_pi.toMonoidHom) = Nat.card ((ctx.K0 ⊓ ctx.K X).subgroupOf ctx.K0) :=
   card_congr ((((ctx.K0 ⊓ ctx.K X).subgroupOf ctx.K0).equivMapOfInjective
     ctx.eK0_pi.toMonoidHom ctx.eK0_pi.injective).toEquiv.symm)
 rw [h1, card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv, ← ctx.K_T0]; exact (ctx.quad_facts ((ctx.mem_Nadj ctx.T0 X).mp hX)).1
noncomputable def Ctx.Phi (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) : Fin 5 :=
 Classical.choose (ctx.exists_unique_Phi hX)
lemma Ctx.Phi_spec (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) :
   ((ctx.K0 ⊓ ctx.K X).subgroupOf ctx.K0).map ctx.eK0_pi.toMonoidHom = alt5PointStab (ctx.Phi hX) :=
 (Classical.choose_spec (ctx.exists_unique_Phi hX)).1
lemma Ctx.Phi_unique (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) {i : Fin 5}
   (hi : ((ctx.K0 ⊓ ctx.K X).subgroupOf ctx.K0).map ctx.eK0_pi.toMonoidHom = alt5PointStab i) :
   i = ctx.Phi hX :=
 (Classical.choose_spec (ctx.exists_unique_Phi hX)).2 i hi
lemma Ctx.N0_smul_Nadj (ctx : Ctx G) (n : normalizer (zpowers ctx.t : Set G))
   {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) :
   (n : G) • X ∈ ctx.Nadj ctx.T0 := by
 have hnT0 : (n : G) • ctx.T0 = ctx.T0 := by rw [← mem_stabilizer_iff, ctx.stab_T0]; exact n.2
 rw [ctx.mem_Nadj] at hX ⊢; rw [← hnT0]; exact (ctx.adj_smul (n : G) ctx.T0 X).mpr hX
lemma Ctx.Phi_smul (ctx : Ctx G) (n : normalizer (zpowers ctx.t : Set G))
   {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) :
   ctx.Phi (ctx.N0_smul_Nadj n hX) = ctx.pi0 n (ctx.Phi hX) := by
 symm
 apply ctx.Phi_unique (ctx.N0_smul_Nadj n hX)
 ext g
 constructor
 · rintro ⟨k, hk, rfl⟩
   have hk' : (k : G) ∈ ctx.K0 ⊓ ctx.K ((n : G) • X) := hk
   have hkn : n.1⁻¹ * k.1 * n.1 ∈ ctx.K0 ⊓ ctx.K X := by
     refine ⟨?_, ?_⟩
     · have := ctx.K0_conj_mem n⁻¹ k
       simpa using this
     · have h1 := hk'.2; rw [ctx.K_smul] at h1
       obtain ⟨u, hu, huk⟩ := h1; dsimp only [coe_toMonoidHom, conj_apply] at huk
       have : n.1⁻¹ * k.1 * n.1 = u := by rw [← huk]; group
       rwa [this]
   let k' : ctx.K0 := ⟨n.1⁻¹ * k.1 * n.1, hkn.1⟩
   have hk'_mem : ctx.eK0_pi k' ∈ alt5PointStab (ctx.Phi hX) :=
     ctx.Phi_spec hX ▸ ⟨k', hkn, rfl⟩
   have hconj : (ctx.eK0_pi k : Perm (Fin 5)) = ctx.pi0 n * (ctx.eK0_pi k' : Perm (Fin 5)) * (ctx.pi0 n)⁻¹ := by
     have hk_eq : k = ⟨n.1 * k'.1 * n.1⁻¹, ctx.K0_conj_mem n k'⟩ :=
       Subtype.ext (by change k.1 = n.1 * (n.1⁻¹ * k.1 * n.1) * n.1⁻¹; group)
     rw [hk_eq]; exact ctx.eK0_pi_conj n k'
   change (ctx.eK0_pi k : Perm (Fin 5)) (ctx.pi0 n (ctx.Phi hX)) = ctx.pi0 n (ctx.Phi hX); rw [hconj]; have hfix : (ctx.eK0_pi k' : Perm (Fin 5)) (ctx.Phi hX) = ctx.Phi hX := hk'_mem; simp only [Perm.mul_apply]
   have hinv : (ctx.pi0 n)⁻¹ (ctx.pi0 n (ctx.Phi hX)) = ctx.Phi hX := by simp
   rw [hinv, hfix]
 · intro hg
   change (g : Perm (Fin 5)) (ctx.pi0 n (ctx.Phi hX)) = ctx.pi0 n (ctx.Phi hX) at hg
   let g' : A5 := ⟨(ctx.pi0 n)⁻¹ * g.1 * ctx.pi0 n, by
     rw [mem_alternatingGroup]; have := perm5_conj_alt5_mem (ctx.pi0 n)⁻¹ g
     simpa using this⟩
   have hg'_fix : g' ∈ alt5PointStab (ctx.Phi hX) := by
     change ((ctx.pi0 n)⁻¹ * g.1 * ctx.pi0 n) (ctx.Phi hX) = ctx.Phi hX; simp only [Perm.mul_apply, hg]; simp
   have hg'_in := ctx.Phi_spec hX |>.symm ▸ hg'_fix; obtain ⟨k', hk', hk'g⟩ := hg'_in; let k : ctx.K0 := ⟨n.1 * k'.1 * n.1⁻¹, ctx.K0_conj_mem n k'⟩
   have hk_inf : k ∈ (ctx.K0 ⊓ ctx.K ((n : G) • X)).subgroupOf ctx.K0 :=
     ⟨k.2, by rw [ctx.K_smul]; exact ⟨k'.1, hk'.2, rfl⟩⟩
   refine ⟨k, hk_inf, Subtype.ext ?_⟩
   change (ctx.eK0_pi k : Perm (Fin 5)) = g.1; rw [ctx.eK0_pi_conj n k']
   have hval : (ctx.eK0_pi k' : Perm (Fin 5)) = (ctx.pi0 n)⁻¹ * g.1 * ctx.pi0 n :=
     congrArg Subtype.val hk'g
   rw [hval]; group
noncomputable def Ctx.fiber (ctx : Ctx G) (i : Fin 5) : Finset (Omega ctx) :=
 (ctx.Nadj ctx.T0).filter (fun X => ∃ hX : X ∈ ctx.Nadj ctx.T0, ctx.Phi hX = i)
lemma Ctx.fiber_card_3 (ctx : Ctx G) (i : Fin 5) : (ctx.fiber i).card = 3 := by
 have hbij : ∀ j : Fin 5, (ctx.fiber i).card = (ctx.fiber j).card := by
   intro j; obtain ⟨n, hn⟩ := ctx.pi0_surj (swap i j); refine card_bij (fun X _ => (n : G) • X) ?_ ?_ ?_
   · intro X hX
     rw [Ctx.fiber, mem_filter] at hX ⊢; obtain ⟨hXadj, _, hPhi⟩ := hX; refine ⟨ctx.N0_smul_Nadj n hXadj, ctx.N0_smul_Nadj n hXadj, ?_⟩
     rw [ctx.Phi_smul n hXadj, hPhi, hn, swap_apply_left]
   · intro X₁ _ X₂ _ h; exact MulAction.injective (n : G) h
   · intro Y hY
     rw [Ctx.fiber, mem_filter] at hY; obtain ⟨hYadj, _, hPhi⟩ := hY; refine ⟨(n⁻¹ : normalizer (zpowers ctx.t : Set G)).1 • Y, ?_, smul_inv_smul n.1 Y⟩
     rw [Ctx.fiber, mem_filter]; refine ⟨ctx.N0_smul_Nadj n⁻¹ hYadj, ctx.N0_smul_Nadj n⁻¹ hYadj, ?_⟩
     rw [ctx.Phi_smul n⁻¹ hYadj, hPhi, map_inv, hn, swap_inv, swap_apply_right]
 have hsum : ∑ j : Fin 5, (ctx.fiber j).card = 15 := by
   have hpart : (univ : Finset (Fin 5)).biUnion ctx.fiber = ctx.Nadj ctx.T0 := by
     ext X
     simp only [mem_biUnion, mem_univ, true_and, Ctx.fiber, mem_filter]; exact ⟨fun ⟨_, hX, _⟩ => hX, fun hX => ⟨ctx.Phi hX, hX, hX, rfl⟩⟩
   have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin 5)) ctx.fiber := by
     intro a _ b _ hab; change Disjoint (ctx.fiber a) (ctx.fiber b); rw [disjoint_left]; intro X ha hb; rw [Ctx.fiber, mem_filter] at ha hb; obtain ⟨_, hX1, h1⟩ := ha; obtain ⟨_, hX2, h2⟩ := hb; exact hab (h1.symm.trans h2)
   rw [← card_biUnion hdisj, hpart, ctx.rem45_orbits.1]
 have hconst : ∑ j : Fin 5, (ctx.fiber j).card = 5 * (ctx.fiber i).card := by
   rw [sum_congr rfl (fun j _ => (hbij j).symm), sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
 omega
lemma Ctx.fiber_eq_Q'_erase (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) :
   ctx.fiber (ctx.Phi hX) = (ctx.Q' ctx.T0 X).erase ctx.T0 := by
 have hq := ctx.quad_facts ((ctx.mem_Nadj ctx.T0 X).mp hX)
 have hsub : (ctx.Q' ctx.T0 X).erase ctx.T0 ⊆ ctx.fiber (ctx.Phi hX) := by
   intro Y hY; obtain ⟨hYne, hYin⟩ := mem_erase.mp hY; have hpair := hq.2.2.2.2.2.2.2.2.2 ctx.T0 hq.2.2.2.2.2.2.2.1 Y hYin hYne.symm; have hYadj : Y ∈ ctx.Nadj ctx.T0 := (ctx.mem_Nadj ctx.T0 Y).mpr hpair.1; rw [Ctx.fiber, mem_filter]; refine ⟨hYadj, hYadj, (ctx.Phi_unique hYadj ?_).symm⟩
   have hKeq : ctx.K0 ⊓ ctx.K Y = ctx.K0 ⊓ ctx.K X := by
     rw [← ctx.K_T0]; exact hpair.2.2.1
   rw [hKeq]; exact ctx.Phi_spec hX
 have hcard : ((ctx.Q' ctx.T0 X).erase ctx.T0).card = 3 := by
   rw [card_erase_of_mem hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.1]
 exact (eq_of_subset_of_card_le hsub (by rw [ctx.fiber_card_3, hcard])).symm
lemma Ctx.NX_pi0_eq_stab (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0)
   (σ : Perm (Fin 5)) (hσ : σ (ctx.Phi hX) = ctx.Phi hX) :
   ∃ n : normalizer (zpowers ctx.t : Set G), n.1 ∈ normalizer (zpowers ctx.t : Set G) ⊓ normalizer (X.1 : Set G) ∧ ctx.pi0 n = σ := by
 let N0 : Subgroup G := normalizer (zpowers ctx.t : Set G); let NX : Subgroup G := N0 ⊓ normalizer (X.1 : Set G); let NX0 : Subgroup N0 := NX.subgroupOf N0
 have hXrem : X ∈ ctx.rem45 := by
   have hadj := (ctx.mem_Nadj ctx.T0 X).mp hX; exact mem_filter.mpr ⟨mem_univ _, hadj.1.symm, ctx.adj_not_comm hadj⟩
 have hdisj : NX ⊓ zpowers ctx.t = ⊥ := (ctx.rem45_stab_facts hXrem).1; have hNX24 : Nat.card NX = 24 := ctx.rem45_orbits.2.1 X hX
 have hNX0_24 : Nat.card NX0 = 24 :=
   (card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv).trans hNX24
 have hinj : Injective (ctx.pi0.comp NX0.subtype) := by
   rw [← ker_eq_bot_iff, eq_bot_iff]; intro n hn; rw [mem_bot]; have hnT : n.1 ∈ ctx.pi0.ker := hn; rw [ctx.pi0_ker] at hnT; have hinf : (n.1 : G) ∈ NX ⊓ zpowers ctx.t := ⟨n.2, hnT⟩; rw [hdisj, mem_bot] at hinf; exact Subtype.ext (Subtype.ext hinf)
 let S_i : Finset (Perm (Fin 5)) := univ.filter (fun τ : Perm (Fin 5) => τ (ctx.Phi hX) = ctx.Phi hX)
 have hsub : univ.image (fun n : NX0 => ctx.pi0 n.1) ⊆ S_i := by
   intro τ hτ; obtain ⟨n, _, rfl⟩ := mem_image.mp hτ; simp only [S_i, mem_filter, mem_univ, true_and]
   have hnX : (n.1 : G) • X = X := by
     rw [← mem_stabilizer_iff, ctx.stab_eq_normalizer]; exact n.2.2
   have h1 := ctx.Phi_smul n.1 hX
   have h2 : ctx.Phi (ctx.N0_smul_Nadj n.1 hX) = ctx.Phi hX := by congr 1
   exact h1.symm.trans h2
 have himg24 : (univ.image (fun n : NX0 => ctx.pi0 n.1)).card = 24 := by
   rw [card_image_of_injective _ (show Injective (fun n : NX0 => ctx.pi0 n.1) from hinj), card_univ, ← card_eq_fintype_card, hNX0_24]
 have heq : univ.image (fun n : NX0 => ctx.pi0 n.1) = S_i :=
   eq_of_subset_of_card_le hsub (by rw [himg24, perm5_point_stab_card (ctx.Phi hX)])
 have hσ_Si : σ ∈ S_i := mem_filter.mpr ⟨mem_univ σ, hσ⟩; have hσin : σ ∈ univ.image (fun n : NX0 => ctx.pi0 n.1) := heq.symm ▸ hσ_Si; obtain ⟨n, _, hn⟩ := mem_image.mp hσin; exact ⟨n.1, n.2, hn⟩
noncomputable def Ctx.lineOf (ctx : Ctx G) (U V : Omega ctx) : Finset (Omega ctx) :=
 {U, V} ∪ ((ctx.Nadj U ∩ ctx.Nadj V) \ ctx.Q' U V)
lemma Ctx.lineOf_symm (ctx : Ctx G) (U V : Omega ctx) :
   ctx.lineOf U V = ctx.lineOf V U := by
 dsimp only [Ctx.lineOf]; have h1 : ({U, V} : Finset (Omega ctx)) = {V, U} := pair_comm U V; have h2 : ctx.Nadj U ∩ ctx.Nadj V = ctx.Nadj V ∩ ctx.Nadj U := Finset.inter_comm _ _
 have h3 : ctx.Q' U V = ctx.Q' V U := by simp [Ctx.Q', sup_comm]
 rw [h1, h2, h3]
lemma Ctx.Q'_smul (ctx : Ctx G) (g : G) (U V : Omega ctx) :
   (ctx.Q' U V).image (g • ·) = ctx.Q' (g • U) (g • V) := by
 ext W
 simp only [mem_image, Ctx.Q', mem_filter, mem_univ, true_and]; constructor
 · rintro ⟨Z, hZ, rfl⟩
   rw [ctx.smul_val, ctx.smul_val, ctx.smul_val, ← Subgroup.map_sup]; exact map_mono hZ
 · intro hW
   refine ⟨g⁻¹ • W, ?_, smul_inv_smul g W⟩
   have hmap : (U.1 ⊔ V.1).map (conj g).toMonoidHom = (g • U).1 ⊔ (g • V).1 :=
     Subgroup.map_sup _ _ _
   rw [ctx.smul_val]; rintro _ ⟨x, hx, rfl⟩; have hx' : x ∈ (U.1 ⊔ V.1).map (conj g).toMonoidHom := hmap ▸ hW hx; obtain ⟨y, hy, hyx⟩ := hx'; dsimp only [coe_toMonoidHom, conj_apply] at hyx
   have : g⁻¹ * x * g = y := by rw [← hyx]; group
   change g⁻¹ * x * (g⁻¹)⁻¹ ∈ U.1 ⊔ V.1; simpa [this] using hy
lemma Ctx.lineOf_smul (ctx : Ctx G) (g : G) (U V : Omega ctx) :
   (ctx.lineOf U V).image (g • ·) = ctx.lineOf (g • U) (g • V) := by
 ext W
 simp only [mem_image, Ctx.lineOf, mem_union, mem_insert, mem_singleton, mem_sdiff, mem_inter, ctx.mem_Nadj]; constructor
 · rintro ⟨Z, hZ, rfl⟩
   rcases hZ with (rfl | rfl) | ⟨⟨hUZ, hVZ⟩, hnotQ⟩
   · exact Or.inl (Or.inl rfl)
   · exact Or.inl (Or.inr rfl)
   · refine Or.inr ⟨⟨(ctx.adj_smul g U Z).mpr hUZ, (ctx.adj_smul g V Z).mpr hVZ⟩, fun hQ => hnotQ ?_⟩
     rw [← ctx.Q'_smul g U V, mem_image] at hQ; obtain ⟨Z', hZ', hZZ'⟩ := hQ; rwa [← MulAction.injective g hZZ']
 · intro hW
   refine ⟨g⁻¹ • W, ?_, smul_inv_smul g W⟩
   rcases hW with (rfl | rfl) | ⟨⟨hUW, hVW⟩, hnotQ⟩
   · exact Or.inl (Or.inl (inv_smul_smul g U))
   · exact Or.inl (Or.inr (inv_smul_smul g V))
   · refine Or.inr ⟨⟨by simpa [inv_smul_smul] using (ctx.adj_smul g⁻¹ (g • U) W).mpr hUW,
                     by simpa [inv_smul_smul] using (ctx.adj_smul g⁻¹ (g • V) W).mpr hVW⟩, fun hQ => hnotQ ?_⟩
     rw [← ctx.Q'_smul g U V, mem_image]; exact ⟨g⁻¹ • W, hQ, smul_inv_smul g W⟩
lemma Ctx.lineOf_T0_unique_in_fiber (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0)
   {j : Fin 5} (hj : j ≠ ctx.Phi hX) :
   ∃! Z : Omega ctx, Z ∈ ctx.fiber j ∧ ctx.adj X Z := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have hfib_ne : (ctx.fiber j).Nonempty := Finset.card_pos.mp (by rw [ctx.fiber_card_3 j]; norm_num); obtain ⟨Z₀, hZ₀⟩ := hfib_ne; have hZ₀_adj : Z₀ ∈ ctx.Nadj ctx.T0 := (mem_filter.mp hZ₀).1; have hZ₀_Phi : ctx.Phi hZ₀_adj = j := (mem_filter.mp hZ₀).2.choose_spec
 have hfib_eq : ctx.fiber j = (ctx.Q' ctx.T0 Z₀).erase ctx.T0 := by
   rw [← hZ₀_Phi]; exact ctx.fiber_eq_Q'_erase hZ₀_adj
 obtain ⟨y5, hy5ne, hy5_3, hy5_i0, hy5_j⟩ := alt5_exists_order3_fixing_pair (ctx.Phi hX) j hj.symm
 have hfacA5 : (Nat.card (A5)).factorization 3 = 1 := by
   rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 have hy5_ord : orderOf y5 = 3 := by
   rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hy5_3) with h1 | h3
   · exact absurd (orderOf_eq_one_iff.mp h1) hy5ne
   · exact h3
 let Py5 : Sylow 3 (A5) := Sylow.ofCard (zpowers y5) (by
   rw [card_zpowers, hy5_ord, hfacA5, pow_one])
 let PyK0 : Sylow 3 ctx.K0 := sylowMap ctx.eK0_pi.symm Py5; let Yj : Omega ctx := ⟨(PyK0 : Subgroup ctx.K0).map ctx.K0.subtype, ctx.hSylowK0_conj PyK0⟩
 have hYj_le_AX : Yj.1 ≤ ctx.K0 ⊓ ctx.K X := by
   rintro _ ⟨k, hk, rfl⟩; obtain ⟨u, hu, rfl⟩ := hk; have hu_stab : u ∈ alt5PointStab (ctx.Phi hX) := (zpowers_le.mpr hy5_i0) hu; have hu_in := ctx.Phi_spec hX |>.symm ▸ hu_stab; obtain ⟨k', hk', hk'u⟩ := hu_in
   have : ctx.eK0_pi.symm u = k' := by rw [← hk'u]; exact ctx.eK0_pi.symm_apply_apply k'
   change (ctx.eK0_pi.symm u : G) ∈ ctx.K0 ⊓ ctx.K X; rw [this]; exact hk'
 have hYj_le_AZ0 : Yj.1 ≤ ctx.K0 ⊓ ctx.K Z₀ := by
   rintro _ ⟨k, hk, rfl⟩; obtain ⟨u, hu, rfl⟩ := hk; have hu_stab : u ∈ alt5PointStab (ctx.Phi hZ₀_adj) := hZ₀_Phi.symm ▸ (zpowers_le.mpr hy5_j) hu; have hu_in := ctx.Phi_spec hZ₀_adj |>.symm ▸ hu_stab; obtain ⟨k', hk', hk'u⟩ := hu_in
   have : ctx.eK0_pi.symm u = k' := by rw [← hk'u]; exact ctx.eK0_pi.symm_apply_apply k'
   change (ctx.eK0_pi.symm u : G) ∈ ctx.K0 ⊓ ctx.K Z₀; rw [this]; exact hk'
 have hcomm_Yj_T0 : ctx.comm Yj ctx.T0 := ctx.comm_symm.mp ((ctx.comm_iff_sylow3 ctx.T0 Yj).mpr (by
   let eT0 : ctx.K0 ≃* ctx.K ctx.T0 := subgroupCongr ctx.K_T0.symm; refine ⟨sylowMap eT0 PyK0, ?_⟩
   ext x; simp only [mem_map, coe_subtype, sylowMap, Sylow.coe_ofCard, coe_toMonoidHom, eT0, subgroupCongr]
   exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
          by rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.1, ctx.K_T0.symm ▸ a.2⟩, ⟨a, ha, rfl⟩, rfl⟩⟩))
 have hcomm_Yj_X : ctx.comm Yj X := by
   have hK3fac : (Nat.card (ctx.K X)).factorization 3 = 1 := by
     rw [ctx.K_card X, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
   have hle : Yj.1 ≤ ctx.K X := hYj_le_AX.trans inf_le_right
   exact ctx.comm_symm.mp ((ctx.comm_iff_sylow3 X Yj).mpr
     ⟨Sylow.ofCard (Yj.1.subgroupOf (ctx.K X)) (by
       rw [card_congr (subgroupOfEquivOfLe hle).toEquiv, ctx.card_elem Yj, hK3fac, pow_one]), map_subgroupOf_eq_of_le hle⟩)
 have hcomm_Yj_Z0 : ctx.comm Yj Z₀ := by
   have hK3fac : (Nat.card (ctx.K Z₀)).factorization 3 = 1 := by
     rw [ctx.K_card Z₀, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
   have hle : Yj.1 ≤ ctx.K Z₀ := hYj_le_AZ0.trans inf_le_right
   exact ctx.comm_symm.mp ((ctx.comm_iff_sylow3 Z₀ Yj).mpr
     ⟨Sylow.ofCard (Yj.1.subgroupOf (ctx.K Z₀)) (by
       rw [card_congr (subgroupOfEquivOfLe hle).toEquiv, ctx.card_elem Yj, hK3fac, pow_one]), map_subgroupOf_eq_of_le hle⟩)
 obtain ⟨eY⟩ := ctx.K_iso Yj; obtain ⟨PT0, hPT0⟩ := (ctx.comm_iff_sylow3 Yj ctx.T0).mp hcomm_Yj_T0; obtain ⟨PX, hPX⟩ := (ctx.comm_iff_sylow3 Yj X).mp hcomm_Yj_X; obtain ⟨PZ0, hPZ0⟩ := (ctx.comm_iff_sylow3 Yj Z₀).mp hcomm_Yj_Z0; have hB1_le : ctx.T0.1 ⊔ X.1 ≤ ctx.K Yj := sup_le (hPT0 ▸ map_subtype_le _) (hPX ▸ map_subtype_le _); have hB2_le : ctx.T0.1 ⊔ Z₀.1 ≤ ctx.K Yj := sup_le (hPT0 ▸ map_subtype_le _) (hPZ0 ▸ map_subtype_le _); let H₁ : Subgroup (A5) := ((ctx.T0.1 ⊔ X.1).subgroupOf (ctx.K Yj)).map eY.toMonoidHom; let H₂ : Subgroup (A5) := ((ctx.T0.1 ⊔ Z₀.1).subgroupOf (ctx.K Yj)).map eY.toMonoidHom
 have hH1_12 : Nat.card H₁ = 12 := by
   rw [card_congr ((((ctx.T0.1 ⊔ X.1).subgroupOf (ctx.K Yj)).equivMapOfInjective _ eY.injective).toEquiv.symm), card_congr (subgroupOfEquivOfLe hB1_le).toEquiv]; exact (ctx.quad_facts ((ctx.mem_Nadj ctx.T0 X).mp hX)).2.2.2.1
 have hH2_12 : Nat.card H₂ = 12 := by
   rw [card_congr ((((ctx.T0.1 ⊔ Z₀.1).subgroupOf (ctx.K Yj)).equivMapOfInjective _ eY.injective).toEquiv.symm), card_congr (subgroupOfEquivOfLe hB2_le).toEquiv]; exact (ctx.quad_facts ((ctx.mem_Nadj ctx.T0 Z₀).mp hZ₀_adj)).2.2.2.1
 have hHne : H₁ ≠ H₂ := by
   intro heq
   have hBeq : ctx.T0.1 ⊔ X.1 = ctx.T0.1 ⊔ Z₀.1 := by
     have hsub_eq := Subgroup.map_injective eY.injective heq
     calc ctx.T0.1 ⊔ X.1 = ((ctx.T0.1 ⊔ X.1).subgroupOf (ctx.K Yj)).map (ctx.K Yj).subtype :=
           (map_subgroupOf_eq_of_le hB1_le).symm
       _ = ((ctx.T0.1 ⊔ Z₀.1).subgroupOf (ctx.K Yj)).map (ctx.K Yj).subtype := congrArg _ hsub_eq
       _ = ctx.T0.1 ⊔ Z₀.1 := map_subgroupOf_eq_of_le hB2_le
   have hZ0inQ : Z₀ ∈ ctx.Q' ctx.T0 X := mem_filter.mpr ⟨mem_univ _, hBeq.symm ▸ le_sup_right⟩
   have hZ0inFibX : Z₀ ∈ ctx.fiber (ctx.Phi hX) := by
     rw [ctx.fiber_eq_Q'_erase hX, mem_erase]; exact ⟨((ctx.mem_Nadj ctx.T0 Z₀).mp hZ₀_adj).1.symm, hZ0inQ⟩
   have hPhi_eq : ctx.Phi hZ₀_adj = ctx.Phi hX := (mem_filter.mp hZ0inFibX).2.choose_spec; exact hj (hZ₀_Phi.symm.trans hPhi_eq)
 let P₀ : Sylow 3 (A5) := sylowMap eY PT0; let P₁ : Sylow 3 (A5) := sylowMap eY PX
 have hP01 : (P₀ : Subgroup _) ≤ H₁ := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (le_sup_left : ctx.T0.1 ≤ _) (hPT0 ▸ ⟨x, hx, rfl⟩), rfl⟩
 have hP02 : (P₀ : Subgroup _) ≤ H₂ := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (le_sup_left : ctx.T0.1 ≤ _) (hPT0 ▸ ⟨x, hx, rfl⟩), rfl⟩
 have hP11 : (P₁ : Subgroup _) ≤ H₁ := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, (le_sup_right : X.1 ≤ _) (hPX ▸ ⟨x, hx, rfl⟩), rfl⟩
 have hP1ne : P₁ ≠ P₀ := fun h => ((ctx.mem_Nadj ctx.T0 X).mp hX).1 (Subtype.ext (by
   have hPeq := (sylowEquiv eY).injective h
   rw [← hPT0, ← hPX, hPeq]))
 obtain ⟨P₂, ⟨hP2_le, hP2_ne0, hP12_ntop⟩, hP2_uniq⟩ :=
   alt5_unique_partner H₁ H₂ hH1_12 hH2_12 hHne P₀ P₁ hP01 hP02 hP11 hP1ne
 let PK₂ : Sylow 3 (ctx.K Yj) := sylowMap eY.symm P₂; let Z : Omega ctx := ⟨(PK₂ : Subgroup (ctx.K Yj)).map (ctx.K Yj).subtype, ctx.sylow3_K_mem_Omega Yj PK₂⟩; have hYjZ : ctx.comm Yj Z := (ctx.comm_iff_sylow3 Yj Z).mpr ⟨PK₂, rfl⟩
 have hZleB2 : Z.1 ≤ ctx.T0.1 ⊔ Z₀.1 := by
   rintro _ ⟨x, ⟨y, hy, rfl⟩, rfl⟩; obtain ⟨u, hu, huy⟩ := hP2_le hy
   have : eY.symm y = u := by rw [← huy]; exact eY.symm_apply_apply u
   change (eY.symm y : G) ∈ ctx.T0.1 ⊔ Z₀.1; rw [this]; exact hu
 have hZneT0 : Z ≠ ctx.T0 := fun h => hP2_ne0 (by
   have h1 : (PK₂ : Subgroup (ctx.K Yj)).map (ctx.K Yj).subtype = (PT0 : Subgroup (ctx.K Yj)).map (ctx.K Yj).subtype :=
     (congrArg Subtype.val h).trans hPT0.symm
   have h2 : PK₂ = PT0 := Sylow.ext (Subgroup.map_injective (ctx.K Yj).subtype_injective h1)
   exact ((sylowEquiv eY).apply_symm_apply P₂).symm.trans (congrArg (sylowMap eY) h2))
 have hZfib : Z ∈ ctx.fiber j := by
   rw [hfib_eq, mem_erase]; exact ⟨hZneT0, mem_filter.mpr ⟨mem_univ _, hZleB2⟩⟩
 have hXneZ : X ≠ Z := fun h => hj (by
   have hZfibX : Z ∈ ctx.fiber (ctx.Phi hX) := by rw [← h]; exact mem_filter.mpr ⟨hX, hX, rfl⟩
   have h1 := (mem_filter.mp hZfib).2.choose_spec; have h2 := (mem_filter.mp hZfibX).2.choose_spec
   exact h1.symm.trans h2)
 have hXZ_ntop : X.1 ⊔ Z.1 ≠ ctx.K Yj := fun htop => hP12_ntop (by
   have hmap_sup : ((PX : Subgroup (ctx.K Yj)) ⊔ PK₂).map (ctx.K Yj).subtype = ctx.K Yj := by
     rw [Subgroup.map_sup, hPX]; exact htop
   have htopK : (PX : Subgroup (ctx.K Yj)) ⊔ PK₂ = ⊤ := by
     apply Subgroup.map_injective (ctx.K Yj).subtype_injective
     rw [hmap_sup, ← range_eq_map, Subgroup.range_subtype]
   have hmap_e : ((PX : Subgroup (ctx.K Yj)) ⊔ PK₂).map eY.toMonoidHom = (P₁ : Subgroup (A5)) ⊔ (P₂ : Subgroup (A5)) := by
     rw [Subgroup.map_sup]; congr 1; change ((P₂ : Subgroup _).map eY.symm.toMonoidHom).map eY.toMonoidHom = (P₂ : Subgroup _); ext a; simp only [mem_map, coe_toMonoidHom]
     exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rwa [eY.apply_symm_apply], fun ha => ⟨eY.symm a, ⟨a, ha, rfl⟩, eY.apply_symm_apply a⟩⟩
   rw [← hmap_e, htopK, ← range_eq_map, eq_top_iff]
   intro a _; exact ⟨eY.symm a, eY.apply_symm_apply a⟩)
 have hXZ_adj : ctx.adj X Z := (ctx.adj_iff_sup_ne_K hcomm_Yj_X hYjZ hXneZ).mpr hXZ_ntop; refine ⟨Z, ⟨hZfib, hXZ_adj⟩, ?_⟩
 rintro W ⟨hWfib, hXW⟩; rw [hfib_eq, mem_erase] at hWfib; have hWleB2 : W.1 ≤ ctx.T0.1 ⊔ Z₀.1 := (mem_filter.mp hWfib.2).2; have hWleKY : W.1 ≤ ctx.K Yj := hWleB2.trans hB2_le
 have hKY3fac : (Nat.card (ctx.K Yj)).factorization 3 = 1 := by
   rw [ctx.K_card Yj, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 let PWK : Sylow 3 (ctx.K Yj) := Sylow.ofCard (W.1.subgroupOf (ctx.K Yj)) (by
   rw [card_congr (subgroupOfEquivOfLe hWleKY).toEquiv, ctx.card_elem W, hKY3fac, pow_one])
 have hPWK_map : (PWK : Subgroup (ctx.K Yj)).map (ctx.K Yj).subtype = W.1 :=
   map_subgroupOf_eq_of_le hWleKY
 let PW5 : Sylow 3 (A5) := sylowMap eY PWK
 have hPW5_le : (PW5 : Subgroup _) ≤ H₂ := by
   rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hWleB2 hx, rfl⟩
 have hPW5_ne0 : PW5 ≠ P₀ := fun h => hWfib.1 (Subtype.ext (by
   have hPeq := (sylowEquiv eY).injective h
   rw [← hPWK_map, ← hPT0, hPeq]))
 have hPW5_ntop : (P₁ : Subgroup (A5)) ⊔ (PW5 : Subgroup (A5)) ≠ ⊤ := by
   intro htop; have hYjW : ctx.comm Yj W := (ctx.comm_iff_sylow3 Yj W).mpr ⟨PWK, hPWK_map⟩; have hXW_ntop := (ctx.adj_iff_sup_ne_K hcomm_Yj_X hYjW hXW.1).mp hXW; apply hXW_ntop
   have hmap_e : ((PX : Subgroup (ctx.K Yj)) ⊔ PWK).map eY.toMonoidHom = (P₁ : Subgroup (A5)) ⊔ (PW5 : Subgroup (A5)) :=
     Subgroup.map_sup _ _ _
   have htopK : (PX : Subgroup (ctx.K Yj)) ⊔ PWK = ⊤ := by
     rw [eq_top_iff]; intro x _
     have hx : eY x ∈ ((PX : Subgroup (ctx.K Yj)) ⊔ PWK).map eY.toMonoidHom := by rw [hmap_e, htop]; trivial
     obtain ⟨u, hu, hux⟩ := hx; rwa [eY.injective hux] at hu
   have hsup : ((PX : Subgroup (ctx.K Yj)) ⊔ PWK).map (ctx.K Yj).subtype = X.1 ⊔ W.1 := by
     rw [Subgroup.map_sup, hPX, hPWK_map]
   rw [← hsup, htopK, ← range_eq_map, Subgroup.range_subtype]
 have hPeq5 : PW5 = P₂ := hP2_uniq PW5 ⟨hPW5_le, hPW5_ne0, hPW5_ntop⟩
 have hPeqK : PWK = PK₂ := by
   have := congrArg (sylowMap eY.symm) hPeq5; simpa [PW5, PK₂, show sylowMap eY.symm (sylowMap eY PWK) = PWK from (sylowEquiv eY).symm_apply_apply PWK] using this
 exact Subtype.ext (hPWK_map.symm.trans (congrArg (fun P : Sylow 3 (ctx.K Yj) => (P : Subgroup _).map (ctx.K Yj).subtype) hPeqK))
lemma Ctx.lineOf_T0_card6 (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0) :
   (ctx.lineOf ctx.T0 X).card = 6 := by
 let S : Finset (Omega ctx) := (ctx.Nadj ctx.T0 ∩ ctx.Nadj X) \ ctx.Q' ctx.T0 X
 have hS4 : S.card = 4 := by
   let f : { j : Fin 5 // j ≠ ctx.Phi hX } → Omega ctx := fun j =>
     Classical.choose (ctx.lineOf_T0_unique_in_fiber hX j.2)
   have hf_mem : ∀ j : { j : Fin 5 // j ≠ ctx.Phi hX }, f j ∈ S := by
     intro j; have hspec := (Classical.choose_spec (ctx.lineOf_T0_unique_in_fiber hX j.2)).1; have hfib := hspec.1; have hZadj : f j ∈ ctx.Nadj ctx.T0 := (mem_filter.mp hfib).1; have hZPhi : ctx.Phi hZadj = j.1 := (mem_filter.mp hfib).2.choose_spec; rw [mem_sdiff, mem_inter]; refine ⟨⟨hZadj, (ctx.mem_Nadj X _).mpr hspec.2⟩, fun hQ => j.2 ?_⟩
     have hneT0 : f j ≠ ctx.T0 := ((ctx.mem_Nadj ctx.T0 (f j)).mp hZadj).1.symm
     have hinfibX : f j ∈ ctx.fiber (ctx.Phi hX) := by
       rw [ctx.fiber_eq_Q'_erase hX, mem_erase]; exact ⟨hneT0, hQ⟩
     have hZPhiX : ctx.Phi hZadj = ctx.Phi hX := (mem_filter.mp hinfibX).2.choose_spec; exact hZPhi.symm.trans hZPhiX
   have hf_inj : Injective f := by
     intro j₁ j₂ heq; have h1 : f j₁ ∈ ctx.fiber j₁.1 := (Classical.choose_spec (ctx.lineOf_T0_unique_in_fiber hX j₁.2)).1.1; have h2 : f j₂ ∈ ctx.fiber j₂.1 := (Classical.choose_spec (ctx.lineOf_T0_unique_in_fiber hX j₂.2)).1.1; rw [heq] at h1; have hP1 := (mem_filter.mp h1).2.choose_spec; have hP2 := (mem_filter.mp h2).2.choose_spec; exact Subtype.ext (hP1.symm.trans hP2)
   have hf_surj : ∀ Z ∈ S, ∃ j : { j : Fin 5 // j ≠ ctx.Phi hX }, f j = Z := by
     intro Z hZ; rw [mem_sdiff, mem_inter] at hZ; have hZadj : Z ∈ ctx.Nadj ctx.T0 := hZ.1.1
     have hZne : ctx.Phi hZadj ≠ ctx.Phi hX := fun heq => hZ.2 (by
       have h1 : Z ∈ ctx.fiber (ctx.Phi hX) := mem_filter.mpr ⟨hZadj, hZadj, heq⟩; rw [ctx.fiber_eq_Q'_erase hX, mem_erase] at h1
       exact h1.2)
     refine ⟨⟨ctx.Phi hZadj, hZne⟩, ?_⟩
     exact ((Classical.choose_spec (ctx.lineOf_T0_unique_in_fiber hX hZne)).2 Z
       ⟨mem_filter.mpr ⟨hZadj, hZadj, rfl⟩, (ctx.mem_Nadj X Z).mp hZ.1.2⟩).symm
   have hSeq : S = univ.image f := by
     ext Z; simp only [mem_image, mem_univ, true_and]
     exact ⟨hf_surj Z, by rintro ⟨j, rfl⟩; exact hf_mem j⟩
   rw [hSeq, card_image_of_injective _ hf_inj, card_univ, Fintype.card_subtype_compl, Fintype.card_fin, show Fintype.card { j : Fin 5 // j = ctx.Phi hX } = 1 from Fintype.card_unique]
 have hdisj : Disjoint ({ctx.T0, X} : Finset (Omega ctx)) S := by
   rw [disjoint_left]; intro Z h1 h2; have hq := ctx.quad_facts ((ctx.mem_Nadj ctx.T0 X).mp hX); simp only [mem_insert, mem_singleton] at h1
   rcases h1 with rfl | rfl
   · exact (mem_sdiff.mp h2).2 hq.2.2.2.2.2.2.2.1
   · exact (mem_sdiff.mp h2).2 hq.2.2.2.2.2.2.2.2.1
 dsimp only [Ctx.lineOf]; rw [card_union_of_disjoint hdisj, card_pair ((ctx.mem_Nadj ctx.T0 X).mp hX).1, hS4]
lemma Ctx.lineOf_T0_clique (ctx : Ctx G) {X : Omega ctx} (hX : X ∈ ctx.Nadj ctx.T0)
   {Z₁ Z₂ : Omega ctx}
   (hZ₁ : Z₁ ∈ (ctx.Nadj ctx.T0 ∩ ctx.Nadj X) \ ctx.Q' ctx.T0 X)
   (hZ₂ : Z₂ ∈ (ctx.Nadj ctx.T0 ∩ ctx.Nadj X) \ ctx.Q' ctx.T0 X)
   (hne : Z₁ ≠ Z₂) :
   ctx.adj Z₁ Z₂ := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have hZ₁_adj : Z₁ ∈ ctx.Nadj ctx.T0 := (mem_inter.mp (mem_sdiff.mp hZ₁).1).1; have hZ₂_adj : Z₂ ∈ ctx.Nadj ctx.T0 := (mem_inter.mp (mem_sdiff.mp hZ₂).1).1; have hXZ₁ : ctx.adj X Z₁ := (ctx.mem_Nadj X Z₁).mp (mem_inter.mp (mem_sdiff.mp hZ₁).1).2; have hXZ₂ : ctx.adj X Z₂ := (ctx.mem_Nadj X Z₂).mp (mem_inter.mp (mem_sdiff.mp hZ₂).1).2; let i₀ : Fin 5 := ctx.Phi hX; let j : Fin 5 := ctx.Phi hZ₁_adj; let k : Fin 5 := ctx.Phi hZ₂_adj
 have hji₀ : j ≠ i₀ := fun heq => (mem_sdiff.mp hZ₁).2 (by
   have h1 : Z₁ ∈ ctx.fiber i₀ := mem_filter.mpr ⟨hZ₁_adj, hZ₁_adj, heq⟩
   rw [ctx.fiber_eq_Q'_erase hX, mem_erase] at h1; exact h1.2)
 have hki₀ : k ≠ i₀ := fun heq => (mem_sdiff.mp hZ₂).2 (by
   have h1 : Z₂ ∈ ctx.fiber i₀ := mem_filter.mpr ⟨hZ₂_adj, hZ₂_adj, heq⟩
   rw [ctx.fiber_eq_Q'_erase hX, mem_erase] at h1; exact h1.2)
 have hjk : j ≠ k := fun heq => hne (by
   obtain ⟨W, _, hWuniq⟩ := ctx.lineOf_T0_unique_in_fiber hX hji₀; have h1 := hWuniq Z₁ ⟨mem_filter.mpr ⟨hZ₁_adj, hZ₁_adj, rfl⟩, hXZ₁⟩; have h2 := hWuniq Z₂ ⟨mem_filter.mpr ⟨hZ₂_adj, hZ₂_adj, heq.symm⟩, hXZ₂⟩
   exact h1.trans h2.symm)
 let rem : Finset (Fin 5) := univ \ {i₀, j, k}
 have hrem2 : rem.card = 2 := by
   have h3 : ({i₀, j, k} : Finset (Fin 5)).card = 3 := by
     rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
     · simp [hjk]
     · simp [hji₀.symm, hki₀.symm]
   rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, h3]
 obtain ⟨a, b, hab, hrem_eq⟩ := card_eq_two.mp hrem2
 have ha_ne : a ≠ i₀ ∧ a ≠ j ∧ a ≠ k := by
   have := mem_sdiff.mp (hrem_eq.symm ▸ mem_insert_self a {b}); simpa [mem_insert, mem_singleton] using this.2
 have hb_ne : b ≠ i₀ ∧ b ≠ j ∧ b ≠ k := by
   have := mem_sdiff.mp (hrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self b)); simpa [mem_insert, mem_singleton] using this.2
 let τ : Perm (Fin 5) := swap a b; have hτ_i0 : τ i₀ = i₀ := swap_apply_of_ne_of_ne ha_ne.1.symm hb_ne.1.symm; have hτ_j : τ j = j := swap_apply_of_ne_of_ne ha_ne.2.1.symm hb_ne.2.1.symm; have hτ_k : τ k = k := swap_apply_of_ne_of_ne ha_ne.2.2.symm hb_ne.2.2.symm; obtain ⟨uN, huNX, huπ⟩ := ctx.NX_pi0_eq_stab hX τ hτ_i0
 have hu_sq : uN.1 ^ 2 = 1 := by
   have hXrem : X ∈ ctx.rem45 := by
     have hadj := (ctx.mem_Nadj ctx.T0 X).mp hX; exact mem_filter.mpr ⟨mem_univ _, hadj.1.symm, ctx.adj_not_comm hadj⟩
   have hdisj := (ctx.rem45_stab_facts hXrem).1
   have hker : uN ^ 2 ∈ ctx.pi0.ker := by
     rw [mem_ker, map_pow, huπ, sq, Equiv.swap_mul_self]
   rw [ctx.pi0_ker] at hker
   have hinf : (uN ^ 2 : normalizer (zpowers ctx.t : Set G)).1 ∈
       (normalizer (zpowers ctx.t : Set G) ⊓ normalizer (X.1 : Set G)) ⊓ zpowers ctx.t :=
     ⟨pow_mem huNX 2, hker⟩
   rw [hdisj, mem_bot] at hinf; exact hinf
 have hu_T0 : uN.1 • ctx.T0 = ctx.T0 := by rw [← mem_stabilizer_iff, ctx.stab_T0]; exact uN.2
 have hu_X : uN.1 • X = X := by rw [← mem_stabilizer_iff, ctx.stab_eq_normalizer]; exact huNX.2
 have hu_Z1 : uN.1 • Z₁ = Z₁ := by
   obtain ⟨W, _, hWuniq⟩ := ctx.lineOf_T0_unique_in_fiber hX hji₀; have h1 := hWuniq Z₁ ⟨mem_filter.mpr ⟨hZ₁_adj, hZ₁_adj, rfl⟩, hXZ₁⟩
   have h2 : uN.1 • Z₁ = W := hWuniq (uN.1 • Z₁) ⟨by
     rw [Ctx.fiber, mem_filter]; refine ⟨ctx.N0_smul_Nadj uN hZ₁_adj, ctx.N0_smul_Nadj uN hZ₁_adj, ?_⟩
     rw [ctx.Phi_smul uN hZ₁_adj, huπ, hτ_j],
     by rw [← hu_X]; exact (ctx.adj_smul uN.1 X Z₁).mpr hXZ₁⟩
   exact h2.trans h1.symm
 have hu_Z2 : uN.1 • Z₂ = Z₂ := by
   obtain ⟨W, _, hWuniq⟩ := ctx.lineOf_T0_unique_in_fiber hX hki₀; have h1 := hWuniq Z₂ ⟨mem_filter.mpr ⟨hZ₂_adj, hZ₂_adj, rfl⟩, hXZ₂⟩
   have h2 : uN.1 • Z₂ = W := hWuniq (uN.1 • Z₂) ⟨by
     rw [Ctx.fiber, mem_filter]; refine ⟨ctx.N0_smul_Nadj uN hZ₂_adj, ctx.N0_smul_Nadj uN hZ₂_adj, ?_⟩
     rw [ctx.Phi_smul uN hZ₂_adj, huπ, hτ_k],
     by rw [← hu_X]; exact (ctx.adj_smul uN.1 X Z₂).mpr hXZ₂⟩
   exact h2.trans h1.symm
 obtain ⟨y5, hy5ne, hy5_3, hy5_j, hy5_k⟩ := alt5_exists_order3_fixing_pair j k hjk
 have hy5_ord : orderOf y5 = 3 := by
   rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hy5_3) with h1 | h3
   · exact absurd (orderOf_eq_one_iff.mp h1) hy5ne
   · exact h3
 have hfacA5 : (Nat.card (A5)).factorization 3 = 1 := by
   rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
 have hy5_fix : univ.filter (fun m : Fin 5 => y5.1 m = m) = {j, k} := by
   have hsub : ({j, k} : Finset (Fin 5)) ⊆ univ.filter (fun m : Fin 5 => y5.1 m = m) := by
     intro m hm; simp only [mem_insert, mem_singleton] at hm; simp only [mem_filter, mem_univ, true_and]
     rcases hm with rfl | rfl <;> assumption
   exact (eq_of_subset_of_card_le hsub (by rw [alt5_order3_fix_card y5 hy5ne hy5_3, card_pair hjk])).symm
 have hy5_na : y5.1 a ≠ a := fun h => by
   have : a ∈ ({j, k} : Finset (Fin 5)) := hy5_fix ▸ mem_filter.mpr ⟨mem_univ a, h⟩; simp only [mem_insert, mem_singleton] at this
   rcases this with rfl | rfl; exact ha_ne.2.1 rfl; exact ha_ne.2.2 rfl
 have hy5_nb : y5.1 b ≠ b := fun h => by
   have : b ∈ ({j, k} : Finset (Fin 5)) := hy5_fix ▸ mem_filter.mpr ⟨mem_univ b, h⟩; simp only [mem_insert, mem_singleton] at this
   rcases this with rfl | rfl; exact hb_ne.2.1 rfl; exact hb_ne.2.2 rfl
 have hτ_inv_y5 : τ * y5.1 * τ⁻¹ = y5.1⁻¹ := perm5_swap_inverts_order3 a b y5 hab hy5ne hy5_3 hy5_na hy5_nb; let yK0 : ctx.K0 := ctx.eK0_pi.symm y5
 have hyK0_conj : uN.1 * yK0.1 * uN.1⁻¹ = yK0.1⁻¹ := by
   have h1 : ctx.eK0_pi ⟨uN.1 * yK0.1 * uN.1⁻¹, ctx.K0_conj_mem uN yK0⟩ = ctx.eK0_pi yK0⁻¹ := by
     apply Subtype.ext
     rw [ctx.eK0_pi_conj uN yK0, huπ, map_inv]; change τ * (ctx.eK0_pi (ctx.eK0_pi.symm y5)).1 * τ⁻¹ = ((ctx.eK0_pi (ctx.eK0_pi.symm y5)).1)⁻¹; rw [ctx.eK0_pi.apply_symm_apply]; exact hτ_inv_y5
   exact congrArg Subtype.val (ctx.eK0_pi.injective h1)
 have hyK0_ne : yK0.1 ≠ 1 := fun h => hy5ne (by
   have : yK0 = 1 := Subtype.ext h; have := congrArg ctx.eK0_pi this
   rwa [ctx.eK0_pi.apply_symm_apply, map_one] at this)
 have hyK0_ord : orderOf yK0.1 = 3 := by
   rw [orderOf_coe, ← ctx.eK0_pi.orderOf_eq yK0, ctx.eK0_pi.apply_symm_apply]; exact hy5_ord
 let Py5 : Sylow 3 (A5) := Sylow.ofCard (zpowers y5) (by rw [card_zpowers, hy5_ord, hfacA5, pow_one]); let PyK0 : Sylow 3 ctx.K0 := sylowMap ctx.eK0_pi.symm Py5; let Yjk : Omega ctx := ⟨(PyK0 : Subgroup ctx.K0).map ctx.K0.subtype, ctx.hSylowK0_conj PyK0⟩
 have hYjk_eq_zpow : Yjk.1 = zpowers yK0.1 := by
   have hmem : yK0.1 ∈ Yjk.1 := ⟨yK0, ⟨y5, mem_zpowers y5, rfl⟩, rfl⟩
   exact (eq_of_le_of_card_ge (zpowers_le.mpr hmem)
     (by rw [card_zpowers, hyK0_ord, ctx.card_elem Yjk])).symm
 have hu_norm_Yjk : uN.1 ∈ normalizer (Yjk.1 : Set G) := by
   rw [hYjk_eq_zpow]; intro n; constructor
   · rintro ⟨m, rfl⟩; rw [← conj_zpow, hyK0_conj, inv_zpow]; exact inv_mem ⟨m, rfl⟩
   · rintro ⟨m, hm⟩
     have h1 : n = (uN.1⁻¹ * yK0.1 * uN.1) ^ m := by
       calc n = uN.1⁻¹ * (uN.1 * n * uN.1⁻¹) * uN.1 := by group
         _ = uN.1⁻¹ * yK0.1 ^ m * uN.1 := by rw [← hm]
         _ = (uN.1⁻¹ * yK0.1 * uN.1) ^ m := by
             have := (conj_zpow (a := uN.1⁻¹) (b := yK0.1) (i := m)).symm; simpa using this
     have hinv : uN.1⁻¹ * yK0.1 * uN.1 = yK0.1⁻¹ := by
       have hsq : uN.1⁻¹ = uN.1 := by
         calc uN.1⁻¹ = uN.1⁻¹ * (uN.1 ^ 2) := by rw [hu_sq, mul_one]
           _ = uN.1 := by rw [sq]; group
       simpa [hsq] using hyK0_conj
     rw [h1, hinv, inv_zpow]; exact inv_mem ⟨m, rfl⟩
 have hu_not_cent_Yjk : uN.1 ∉ centralizer (Yjk.1 : Set G) := by
   intro hcent; have hcomm : yK0.1 * uN.1 = uN.1 * yK0.1 := hcent yK0.1 (hYjk_eq_zpow ▸ mem_zpowers yK0.1)
   have heq_inv : yK0.1 = yK0.1⁻¹ := by
     calc yK0.1 = uN.1 * yK0.1 * uN.1⁻¹ := by rw [← hcomm]; group
       _ = yK0.1⁻¹ := hyK0_conj
   have h2 : yK0.1 ^ 2 = 1 := by
     calc yK0.1 ^ 2 = yK0.1 * yK0.1 := sq _
       _ = yK0.1⁻¹ * yK0.1 := congrArg (· * yK0.1) heq_inv
       _ = 1 := inv_mul_cancel _
   have hd : orderOf yK0.1 ∣ 2 := orderOf_dvd_of_pow_eq_one h2; rw [hyK0_ord] at hd; norm_num at hd
 have hYjk_comm_T0 : ctx.comm Yjk ctx.T0 := ctx.comm_symm.mp ((ctx.comm_iff_sylow3 ctx.T0 Yjk).mpr (by
   let eT0 : ctx.K0 ≃* ctx.K ctx.T0 := subgroupCongr ctx.K_T0.symm; refine ⟨sylowMap eT0 PyK0, ?_⟩
   ext x; simp only [mem_map, coe_subtype, sylowMap, Sylow.coe_ofCard, coe_toMonoidHom, eT0, subgroupCongr]
   exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
          by rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.1, ctx.K_T0.symm ▸ a.2⟩, ⟨a, ha, rfl⟩, rfl⟩⟩))
 have hYjk_comm_Z1 : ctx.comm Yjk Z₁ := by
   have hle : Yjk.1 ≤ ctx.K Z₁ := by
     rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩; have hv_stab : v ∈ alt5PointStab j := (zpowers_le.mpr hy5_j) hv; obtain ⟨w', hw', hw'v⟩ := (ctx.Phi_spec hZ₁_adj).symm ▸ hv_stab
     have : ctx.eK0_pi.symm v = w' := by rw [← hw'v]; exact ctx.eK0_pi.symm_apply_apply w'
     change (ctx.eK0_pi.symm v : G) ∈ ctx.K Z₁; rw [this]; exact hw'.2
   have hK3fac : (Nat.card (ctx.K Z₁)).factorization 3 = 1 := by
     rw [ctx.K_card Z₁, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
   exact ctx.comm_symm.mp ((ctx.comm_iff_sylow3 Z₁ Yjk).mpr
     ⟨Sylow.ofCard (Yjk.1.subgroupOf (ctx.K Z₁)) (by
       rw [card_congr (subgroupOfEquivOfLe hle).toEquiv, ctx.card_elem Yjk, hK3fac, pow_one]), map_subgroupOf_eq_of_le hle⟩)
 have hYjk_comm_Z2 : ctx.comm Yjk Z₂ := by
   have hle : Yjk.1 ≤ ctx.K Z₂ := by
     rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩; have hv_stab : v ∈ alt5PointStab k := (zpowers_le.mpr hy5_k) hv; obtain ⟨w', hw', hw'v⟩ := (ctx.Phi_spec hZ₂_adj).symm ▸ hv_stab
     have : ctx.eK0_pi.symm v = w' := by rw [← hw'v]; exact ctx.eK0_pi.symm_apply_apply w'
     change (ctx.eK0_pi.symm v : G) ∈ ctx.K Z₂; rw [this]; exact hw'.2
   have hK3fac : (Nat.card (ctx.K Z₂)).factorization 3 = 1 := by
     rw [ctx.K_card Z₂, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
   exact ctx.comm_symm.mp ((ctx.comm_iff_sylow3 Z₂ Yjk).mpr
     ⟨Sylow.ofCard (Yjk.1.subgroupOf (ctx.K Z₂)) (by
       rw [card_congr (subgroupOfEquivOfLe hle).toEquiv, ctx.card_elem Yjk, hK3fac, pow_one]), map_subgroupOf_eq_of_le hle⟩)
 obtain ⟨g₀, hg₀⟩ := ctx.smul_T0_surj Yjk; let u0 : G := g₀⁻¹ * uN.1 * g₀
 have hu0_N0 : u0 ∈ normalizer (zpowers ctx.t : Set G) := by
   have := hu_norm_Yjk; rw [← hg₀, ctx.smul_val, normalizer_conj_map] at this; obtain ⟨w, hw, hwu⟩ := this; dsimp only [coe_toMonoidHom, conj_apply] at hwu
   have : u0 = w := by dsimp only [u0]; rw [← hwu]; group
   rwa [this]
 have hu0_notC0 : u0 ∉ centralizer (zpowers ctx.t : Set G) := by
   intro hcent; apply hu_not_cent_Yjk; rw [← hg₀, ctx.smul_val, centralizer_conj_map]
   exact ⟨u0, hcent, by dsimp only [u0]; change g₀ * (g₀⁻¹ * uN.1 * g₀) * g₀⁻¹ = uN.1; group⟩
 let u5 : Perm (Fin 5) := ctx.pi0 ⟨u0, hu0_N0⟩
 have hu5_sq : u5 ^ 2 = 1 := by
   rw [← map_pow]; convert map_one ctx.pi0; apply Subtype.ext; change u0 ^ 2 = 1
   calc u0 ^ 2 = (g₀⁻¹ * uN.1 * g₀) * (g₀⁻¹ * uN.1 * g₀) := sq _
     _ = g₀⁻¹ * (uN.1 * uN.1) * g₀ := by group
     _ = g₀⁻¹ * uN.1 ^ 2 * g₀ := by rw [← sq]
     _ = 1 := by rw [hu_sq]; group
 have hu5_sign : Perm.sign u5 = -1 := by
   rcases Int.units_eq_one_or (Perm.sign u5) with h1 | hm1
   · exfalso
     have hu5_in : u5 ∈ (ctx.pi0.comp (inclusion ctx.K0_le_N0)).range := by
       rw [ctx.pi0_K0_range]; exact h1
     obtain ⟨k0, hk0⟩ := hu5_in; change ctx.pi0 (inclusion ctx.K0_le_N0 k0) = u5 at hk0
     have hker : ⟨u0, hu0_N0⟩ * (inclusion ctx.K0_le_N0 k0)⁻¹ ∈ ctx.pi0.ker := by
       rw [mem_ker, map_mul, map_inv, hk0]; exact mul_inv_cancel u5
     rw [ctx.pi0_ker] at hker
     have hu0_C : u0 ∈ centralizer (zpowers ctx.t : Set G) := by
       have h1' : u0 * k0.1⁻¹ ∈ centralizer (zpowers ctx.t : Set G) := by
         have : zpowers ctx.t ≤ centralizer (zpowers ctx.t : Set G) := by
           rw [centralizer_zpowers_eq_singleton]; exact zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
         exact this hker
       have h2' : k0.1 ∈ centralizer (zpowers ctx.t : Set G) :=
         centralizer_zpowers_eq_singleton ctx.t ▸ ctx.hK0_le k0.2
       have hmul := mul_mem h1' h2'; simpa [mul_assoc] using hmul
     exact hu0_notC0 hu0_C
   · exact hm1
 let W0 : Omega ctx := g₀⁻¹ • ctx.T0; let W1 : Omega ctx := g₀⁻¹ • Z₁; let W2 : Omega ctx := g₀⁻¹ • Z₂
 have hW0_c : ctx.comm ctx.T0 W0 := by
   have h1 := (ctx.comm_smul g₀⁻¹ Yjk ctx.T0).mpr hYjk_comm_T0; rwa [← hg₀, inv_smul_smul] at h1
 have hW1_c : ctx.comm ctx.T0 W1 := by
   have h1 := (ctx.comm_smul g₀⁻¹ Yjk Z₁).mpr hYjk_comm_Z1; rwa [← hg₀, inv_smul_smul] at h1
 have hW2_c : ctx.comm ctx.T0 W2 := by
   have h1 := (ctx.comm_smul g₀⁻¹ Yjk Z₂).mpr hYjk_comm_Z2; rwa [← hg₀, inv_smul_smul] at h1
 have hW0_adj_W1 : ctx.adj W0 W1 := (ctx.adj_smul g₀⁻¹ ctx.T0 Z₁).mpr ((ctx.mem_Nadj ctx.T0 Z₁).mp hZ₁_adj); have hW0_adj_W2 : ctx.adj W0 W2 := (ctx.adj_smul g₀⁻¹ ctx.T0 Z₂).mpr ((ctx.mem_Nadj ctx.T0 Z₂).mp hZ₂_adj); have hW0_ne_W1 : W0 ≠ W1 := hW0_adj_W1.1; have hW1_ne_W2 : W1 ≠ W2 := fun h => hne (MulAction.injective g₀⁻¹ h)
 have hget : ∀ W : Omega ctx, ctx.comm ctx.T0 W → u0 • W = W → ∃ (PW : Sylow 3 ctx.K0) (w : A5), (PW : Subgroup ctx.K0).map ctx.K0.subtype = W.1 ∧ w ≠ 1 ∧ w ^ 3 = 1 ∧ (sylowMap ctx.eK0_pi PW : Subgroup (A5)) = zpowers w ∧ (u5 * w.1 * u5⁻¹ = w.1 ∨ u5 * w.1 * u5⁻¹ = w.1⁻¹) := by
   intro W hWc huW; obtain ⟨PW', hPW'⟩ := (ctx.comm_iff_sylow3 ctx.T0 W).mp hWc; let eT0 : ctx.K ctx.T0 ≃* ctx.K0 := subgroupCongr ctx.K_T0; let PW : Sylow 3 ctx.K0 := sylowMap eT0 PW'
   have hPW : (PW : Subgroup ctx.K0).map ctx.K0.subtype = W.1 := by
     rw [← hPW']; ext x; simp only [PW, sylowMap, Sylow.coe_ofCard, mem_map, coe_subtype, coe_toMonoidHom, eT0, subgroupCongr]
     exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
            by rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.1, ctx.K_T0 ▸ a.2⟩, ⟨a, ha, rfl⟩, rfl⟩⟩
   let P5 := sylowMap ctx.eK0_pi PW
   have hP5_3 : Nat.card (P5 : Subgroup (A5)) = 3 := by
     rw [P5.card_eq_multiplicity, hfacA5, pow_one]
   obtain ⟨w, hword⟩ := exists_prime_orderOf_dvd_card' (G := (P5 : Subgroup (A5))) 3 (by rw [hP5_3])
   have hwne : w.1 ≠ 1 := fun h => by
     have : w = 1 := Subtype.ext h; rw [this, orderOf_one] at hword; omega
   have hw3 : w.1 ^ 3 = 1 := congrArg Subtype.val ((congrArg (w ^ ·) hword.symm).trans (pow_orderOf_eq_one w))
   have hP5_gen : (P5 : Subgroup (A5)) = zpowers w.1 :=
     (eq_of_le_of_card_ge (zpowers_le.mpr w.2)
       (by rw [card_zpowers, orderOf_coe, hword, hP5_3])).symm
   have hu_norm_w : u5 * w.1.1 * u5⁻¹ = w.1.1 ∨ u5 * w.1.1 * u5⁻¹ = w.1.1⁻¹ := by
     let wK : ctx.K0 := ctx.eK0_pi.symm w.1
     have hwK_in_PW : wK ∈ (PW : Subgroup ctx.K0) := by
       obtain ⟨a, ha, haw⟩ := w.2
       have : wK = a := by dsimp only [wK]; rw [← haw]; exact ctx.eK0_pi.symm_apply_apply a
       rwa [this]
     have hwK_in_W : wK.1 ∈ W.1 := hPW ▸ ⟨wK, hwK_in_PW, rfl⟩
     have hconj_in_W : u0 * wK.1 * u0⁻¹ ∈ W.1 := by
       rw [← huW, ctx.smul_val]; exact ⟨wK.1, hwK_in_W, rfl⟩
     let wK' : ctx.K0 := ⟨u0 * wK.1 * u0⁻¹, ctx.K0_conj_mem ⟨u0, hu0_N0⟩ wK⟩
     have hwK'_in_PW : wK' ∈ (PW : Subgroup ctx.K0) := by
       have h1 : wK'.1 ∈ (PW : Subgroup ctx.K0).map ctx.K0.subtype := hPW.symm ▸ hconj_in_W; obtain ⟨a, ha, haw⟩ := h1; exact Subtype.ext haw ▸ ha
     have hconj_in_P5 : ctx.eK0_pi wK' ∈ zpowers w.1 := hP5_gen ▸ ⟨wK', hwK'_in_PW, rfl⟩
     have hconj_eq : (ctx.eK0_pi wK' : Perm (Fin 5)) = u5 * w.1.1 * u5⁻¹ := by
       rw [ctx.eK0_pi_conj ⟨u0, hu0_N0⟩ wK]; simp [u5, wK]
     obtain ⟨m, hm⟩ := hconj_in_P5; change w.1 ^ m = ctx.eK0_pi wK' at hm
     have hword1 : orderOf w.1 = 3 := by rwa [orderOf_coe]
     have hmod : w.1 ^ m = w.1 ^ (m % 3) := by have := (zpow_mod_orderOf w.1 m).symm; rwa [hword1] at this
     have hne1 : ctx.eK0_pi wK' ≠ 1 := fun h => hwne (by
       have h1' : u5 * w.1.1 * u5⁻¹ = 1 := hconj_eq.symm.trans (congrArg Subtype.val h); apply Subtype.ext; change w.1.1 = 1
       calc w.1.1 = u5⁻¹ * (u5 * w.1.1 * u5⁻¹) * u5 := by group
         _ = 1 := by rw [h1']; group)
     have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
     rcases hcases with h0 | h1 | h2
     · exfalso; exact hne1 (by rw [← hm, hmod, h0, zpow_zero])
     · left; rw [← hconj_eq, ← hm, hmod, h1, zpow_one]
     · right
       have hsq : w.1 ^ (2 : ℤ) = w.1⁻¹ := by
         rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
         calc w.1 ^ 2 = w.1 ^ 3 * w.1⁻¹ := by group
           _ = w.1⁻¹ := by rw [hw3, one_mul]
       rw [← hconj_eq, ← hm, hmod, h2, hsq]; rfl
   exact ⟨PW, w.1, hPW, hwne, hw3, hP5_gen, hu_norm_w⟩
 have hu0_W0 : u0 • W0 = W0 := by
   dsimp only [u0, W0]; rw [mul_smul, mul_smul, smul_inv_smul, hu_T0]
 have hu0_W1 : u0 • W1 = W1 := by
   dsimp only [u0, W1]; rw [mul_smul, mul_smul, smul_inv_smul, hu_Z1]
 have hu0_W2 : u0 • W2 = W2 := by
   dsimp only [u0, W2]; rw [mul_smul, mul_smul, smul_inv_smul, hu_Z2]
 obtain ⟨P0, w0, hP0, hw0ne, hw0_3, hP0gen, huw0⟩ := hget W0 hW0_c hu0_W0; obtain ⟨P1, w1, hP1, hw1ne, hw1_3, hP1gen, huw1⟩ := hget W1 hW1_c hu0_W1; obtain ⟨P2, w2, hP2, hw2ne, hw2_3, hP2gen, huw2⟩ := hget W2 hW2_c hu0_W2
 have hw01_ne : w1 ≠ w0 ∧ w1 ≠ w0⁻¹ := by
   constructor <;> intro heq <;> apply hW0_ne_W1 <;> apply Subtype.ext
   · have h5 : sylowMap ctx.eK0_pi P1 = sylowMap ctx.eK0_pi P0 := Sylow.ext (hP1gen.trans (by rw [heq]; exact hP0gen.symm))
     have hK := (sylowEquiv ctx.eK0_pi).injective h5; rw [← hP0, ← hP1, hK]
   · have h5 : sylowMap ctx.eK0_pi P1 = sylowMap ctx.eK0_pi P0 := Sylow.ext (hP1gen.trans (by rw [heq, zpowers_inv]; exact hP0gen.symm))
     have hK := (sylowEquiv ctx.eK0_pi).injective h5; rw [← hP0, ← hP1, hK]
 have hsup_ntop : ∀ (PA PB : Sylow 3 ctx.K0) (WA WB : Omega ctx), (PA : Subgroup ctx.K0).map ctx.K0.subtype = WA.1 → (PB : Subgroup ctx.K0).map ctx.K0.subtype = WB.1 → ctx.comm ctx.T0 WA → ctx.comm ctx.T0 WB → ctx.adj WA WB → (sylowMap ctx.eK0_pi PA : Subgroup (A5)) ⊔ (sylowMap ctx.eK0_pi PB : Subgroup (A5)) ≠ ⊤ := by
   intro PA PB WA WB hPA hPB hWAc hWBc hadj htop; have hntop := (ctx.adj_iff_sup_ne_K hWAc hWBc hadj.1).mp hadj; apply hntop
   have hmap_e : ((PA : Subgroup ctx.K0) ⊔ PB).map ctx.eK0_pi.toMonoidHom = ⊤ := by
     rw [Subgroup.map_sup]; exact htop
   have htopK : (PA : Subgroup ctx.K0) ⊔ PB = ⊤ := by
     rw [eq_top_iff]; intro x _
     have hx : ctx.eK0_pi x ∈ ((PA : Subgroup ctx.K0) ⊔ PB).map ctx.eK0_pi.toMonoidHom := by rw [hmap_e]; trivial
     obtain ⟨y, hy, hyx⟩ := hx; rwa [ctx.eK0_pi.injective hyx] at hy
   have hsup : ((PA : Subgroup ctx.K0) ⊔ PB).map ctx.K0.subtype = WA.1 ⊔ WB.1 := by
     rw [Subgroup.map_sup, hPA, hPB]
   rw [ctx.K_T0, ← hsup, htopK, ← range_eq_map, Subgroup.range_subtype]
 have hP01_ne : sylowMap ctx.eK0_pi P0 ≠ sylowMap ctx.eK0_pi P1 := fun h => hW0_ne_W1 (Subtype.ext (by
   rw [← hP0, ← hP1, (sylowEquiv ctx.eK0_pi).injective h]))
 have hP02_ne : sylowMap ctx.eK0_pi P0 ≠ sylowMap ctx.eK0_pi P2 := fun h => hW0_adj_W2.1 (Subtype.ext (by
   rw [← hP0, ← hP2, (sylowEquiv ctx.eK0_pi).injective h]))
 have hP12_ne : sylowMap ctx.eK0_pi P1 ≠ sylowMap ctx.eK0_pi P2 := fun h => hW1_ne_W2 (Subtype.ext (by
   rw [← hP1, ← hP2, (sylowEquiv ctx.eK0_pi).injective h]))
 obtain ⟨m1, hm1_0, hm1_1⟩ := (alt5_sylow3_sup_ne_top_iff _ _ hP01_ne).mp (hsup_ntop P0 P1 W0 W1 hP0 hP1 hW0_c hW1_c hW0_adj_W1); obtain ⟨m2, hm2_0, hm2_2⟩ := (alt5_sylow3_sup_ne_top_iff _ _ hP02_ne).mp (hsup_ntop P0 P2 W0 W2 hP0 hP2 hW0_c hW2_c hW0_adj_W2)
 have h01_fix : ∃ m : Fin 5, w0.1 m = m ∧ w1.1 m = m :=
   ⟨m1, hm1_0 (hP0gen ▸ mem_zpowers w0), hm1_1 (hP1gen ▸ mem_zpowers w1)⟩
 have h02_fix : ∃ m : Fin 5, w0.1 m = m ∧ w2.1 m = m :=
   ⟨m2, hm2_0 (hP0gen ▸ mem_zpowers w0), hm2_2 (hP2gen ▸ mem_zpowers w2)⟩
 obtain ⟨m3, hm3_1, hm3_2⟩ :=
   perm5_odd_involution_three_sylow3 u5 hu5_sign hu5_sq w0 w1 w2 hw0ne hw0_3 hw1ne hw1_3 hw2ne hw2_3
     hw01_ne huw0 huw1 huw2 h01_fix h02_fix
 have hP12_ntop : (sylowMap ctx.eK0_pi P1 : Subgroup (A5)) ⊔ (sylowMap ctx.eK0_pi P2 : Subgroup (A5)) ≠ ⊤ :=
   (alt5_sylow3_sup_ne_top_iff _ _ hP12_ne).mpr ⟨m3, hP1gen ▸ zpowers_le.mpr hm3_1, hP2gen ▸ zpowers_le.mpr hm3_2⟩
 have hW12_ntop : W1.1 ⊔ W2.1 ≠ ctx.K ctx.T0 := fun htop => hP12_ntop (by
   rw [ctx.K_T0] at htop
   have hsup : ((P1 : Subgroup ctx.K0) ⊔ P2).map ctx.K0.subtype = ctx.K0 := by
     rw [Subgroup.map_sup, hP1, hP2]; exact htop
   have htopK : (P1 : Subgroup ctx.K0) ⊔ P2 = ⊤ := by
     apply Subgroup.map_injective ctx.K0.subtype_injective
     rw [hsup, ← range_eq_map, Subgroup.range_subtype]
   have hmap_e : ((P1 : Subgroup ctx.K0) ⊔ P2).map ctx.eK0_pi.toMonoidHom = (sylowMap ctx.eK0_pi P1 : Subgroup _) ⊔ (sylowMap ctx.eK0_pi P2 : Subgroup _) :=
     Subgroup.map_sup _ _ _
   rw [← hmap_e, htopK, ← range_eq_map, eq_top_iff]
   intro a _; exact ⟨ctx.eK0_pi.symm a, ctx.eK0_pi.apply_symm_apply a⟩)
 have hW12_adj : ctx.adj W1 W2 := (ctx.adj_iff_sup_ne_K hW1_c hW2_c hW1_ne_W2).mpr hW12_ntop; exact (ctx.adj_smul g₀⁻¹ Z₁ Z₂).mp hW12_adj
lemma Ctx.lineOf_card6 (ctx : Ctx G) {U V : Omega ctx} (h : ctx.adj U V) :
   (ctx.lineOf U V).card = 6 := by
 obtain ⟨X0, hX0⟩ := Finset.card_pos.mp (by rw [ctx.rem45_orbits.1]; norm_num); obtain ⟨g, rfl, rfl⟩ := ctx.adj_trans ((ctx.mem_Nadj ctx.T0 X0).mp hX0) h; rw [← ctx.lineOf_smul g ctx.T0 X0, card_image_of_injective _ (MulAction.injective g)]; exact ctx.lineOf_T0_card6 hX0
lemma Ctx.lineOf_same_left (ctx : Ctx G) {U V W : Omega ctx} (hUV : ctx.adj U V)
   (hW : W ∈ ctx.lineOf U V) (hWU : W ≠ U) :
   ctx.adj U W ∧ ctx.lineOf U W = ctx.lineOf U V := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj U
 have hV0 : g⁻¹ • V ∈ ctx.Nadj ctx.T0 := by
   rw [ctx.mem_Nadj]; simpa [inv_smul_smul] using (ctx.adj_smul g⁻¹ (g • ctx.T0) V).mpr hUV
 have hW0 : g⁻¹ • W ∈ ctx.lineOf ctx.T0 (g⁻¹ • V) := by
   have : W ∈ (ctx.lineOf ctx.T0 (g⁻¹ • V)).image (g • ·) := by
     rwa [ctx.lineOf_smul, smul_inv_smul]
   obtain ⟨Z, hZ, hZW⟩ := mem_image.mp this
   have : Z = g⁻¹ • W := by rw [← hZW, inv_smul_smul]
   rwa [← this]
 have hW0ne : g⁻¹ • W ≠ ctx.T0 := fun h => hWU (by rw [← smul_inv_smul g W, h])
 suffices hsuff : ctx.adj ctx.T0 (g⁻¹ • W) ∧ ctx.lineOf ctx.T0 (g⁻¹ • W) = ctx.lineOf ctx.T0 (g⁻¹ • V) by
   refine ⟨by simpa [smul_inv_smul] using (ctx.adj_smul g ctx.T0 (g⁻¹ • W)).mpr hsuff.1, ?_⟩
   calc ctx.lineOf (g • ctx.T0) W = (ctx.lineOf ctx.T0 (g⁻¹ • W)).image (g • ·) := by
           rw [ctx.lineOf_smul, smul_inv_smul]
     _ = (ctx.lineOf ctx.T0 (g⁻¹ • V)).image (g • ·) := by rw [hsuff.2]
     _ = ctx.lineOf (g • ctx.T0) V := by rw [ctx.lineOf_smul, smul_inv_smul]
 generalize hX_eq : g⁻¹ • V = X at hV0 hW0
 generalize hZ_eq : g⁻¹ • W = Z at hW0 hW0ne
 by_cases hZX : Z = X
 · subst hZX; exact ⟨(ctx.mem_Nadj ctx.T0 Z).mp hV0, rfl⟩
 · have hZ_in : Z ∈ (ctx.Nadj ctx.T0 ∩ ctx.Nadj X) \ ctx.Q' ctx.T0 X := by
     simp only [Ctx.lineOf, mem_union, mem_insert, mem_singleton] at hW0
     rcases hW0 with (rfl | rfl) | h
     · exact absurd rfl hW0ne
     · exact absurd rfl hZX
     · exact h
   have hZ_adj : Z ∈ ctx.Nadj ctx.T0 := (mem_inter.mp (mem_sdiff.mp hZ_in).1).1; refine ⟨(ctx.mem_Nadj ctx.T0 Z).mp hZ_adj, ?_⟩
   have hsub : ctx.lineOf ctx.T0 X ⊆ ctx.lineOf ctx.T0 Z := by
     intro Y hY; simp only [Ctx.lineOf, mem_union, mem_insert, mem_singleton] at hY ⊢
     rcases hY with (rfl | hYX) | hYin
     · exact Or.inl (Or.inl rfl)
     · rw [hYX]; right
       rw [mem_sdiff, mem_inter, ctx.mem_Nadj, ctx.mem_Nadj]; refine ⟨⟨(ctx.mem_Nadj ctx.T0 X).mp hV0, ctx.adj_symm.mp ((ctx.mem_Nadj X Z).mp (mem_inter.mp (mem_sdiff.mp hZ_in).1).2)⟩, fun hQ => (mem_sdiff.mp hZ_in).2 ?_⟩
       have hXfibZ : X ∈ ctx.fiber (ctx.Phi hZ_adj) := by
         rw [ctx.fiber_eq_Q'_erase hZ_adj, mem_erase]; exact ⟨((ctx.mem_Nadj ctx.T0 X).mp hV0).1.symm, hQ⟩
       have hPeq : ctx.Phi hV0 = ctx.Phi hZ_adj := (mem_filter.mp hXfibZ).2.choose_spec; have hZfibX : Z ∈ ctx.fiber (ctx.Phi hV0) := mem_filter.mpr ⟨hZ_adj, hZ_adj, hPeq.symm⟩; rw [ctx.fiber_eq_Q'_erase hV0, mem_erase] at hZfibX; exact hZfibX.2
     · by_cases hYZ : Y = Z
       · exact Or.inl (Or.inr hYZ)
       · right
         have hY_adj : Y ∈ ctx.Nadj ctx.T0 := (mem_inter.mp (mem_sdiff.mp hYin).1).1; rw [mem_sdiff, mem_inter, ctx.mem_Nadj, ctx.mem_Nadj]; refine ⟨⟨(ctx.mem_Nadj ctx.T0 Y).mp hY_adj, ctx.adj_symm.mp (ctx.lineOf_T0_clique hV0 hYin hZ_in hYZ)⟩, fun hQ => hYZ ?_⟩
         have hYfibZ : Y ∈ ctx.fiber (ctx.Phi hZ_adj) := by
           rw [ctx.fiber_eq_Q'_erase hZ_adj, mem_erase]; exact ⟨((ctx.mem_Nadj ctx.T0 Y).mp hY_adj).1.symm, hQ⟩
         have hPhiZ_ne : ctx.Phi hZ_adj ≠ ctx.Phi hV0 := fun heq => (mem_sdiff.mp hZ_in).2 (by
           have h1 : Z ∈ ctx.fiber (ctx.Phi hV0) := mem_filter.mpr ⟨hZ_adj, hZ_adj, heq⟩
           rw [ctx.fiber_eq_Q'_erase hV0, mem_erase] at h1; exact h1.2)
         obtain ⟨W', _, hW'uniq⟩ := ctx.lineOf_T0_unique_in_fiber hV0 hPhiZ_ne; have h1 := hW'uniq Y ⟨hYfibZ, (ctx.mem_Nadj X Y).mp (mem_inter.mp (mem_sdiff.mp hYin).1).2⟩; have h2 := hW'uniq Z ⟨mem_filter.mpr ⟨hZ_adj, hZ_adj, rfl⟩, (ctx.mem_Nadj X Z).mp (mem_inter.mp (mem_sdiff.mp hZ_in).1).2⟩; exact h1.trans h2.symm
   exact (eq_of_subset_of_card_le hsub (by rw [ctx.lineOf_T0_card6 hV0, ctx.lineOf_T0_card6 hZ_adj])).symm
lemma Ctx.lineOf_eq_of_mem (ctx : Ctx G) {A B U V : Omega ctx} (hAB : ctx.adj A B)
   (hU : U ∈ ctx.lineOf A B) (hV : V ∈ ctx.lineOf A B) (hUV : U ≠ V) :
   ctx.adj U V ∧ ctx.lineOf U V = ctx.lineOf A B := by
 by_cases hUA : U = A
 · subst hUA; exact ctx.lineOf_same_left hAB hV hUV.symm
 · obtain ⟨hAU, hlineAU⟩ := ctx.lineOf_same_left hAB hU hUA
   have hUA_adj : ctx.adj U A := ctx.adj_symm.mp hAU; have hlineUA : ctx.lineOf U A = ctx.lineOf A B := (ctx.lineOf_symm U A).trans hlineAU; have hV' : V ∈ ctx.lineOf U A := hlineUA.symm ▸ hV; obtain ⟨hUV_adj, hlineUV⟩ := ctx.lineOf_same_left hUA_adj hV' hUV.symm; exact ⟨hUV_adj, hlineUV.trans hlineUA⟩
abbrev Lines (ctx : Ctx G) : Type _ :=
 { L : Finset (Omega ctx) // ∃ U V : Omega ctx, ctx.adj U V ∧ L = ctx.lineOf U V }
noncomputable instance instFintypeLines (ctx : Ctx G) : Fintype (Lines ctx) :=
 Subtype.fintype _
noncomputable instance instMulActionLines (ctx : Ctx G) : MulAction G (Lines ctx) where
 smul g L := ⟨L.1.image (g • ·), by
   obtain ⟨U, V, hUV, hL⟩ := L.2
   exact ⟨g • U, g • V, (ctx.adj_smul g U V).mpr hUV, by rw [hL, ctx.lineOf_smul]⟩⟩
 one_smul L := Subtype.ext (by
   change L.1.image ((1 : G) • ·) = L.1
   ext X; simp only [mem_image, one_smul, exists_eq_right])
 mul_smul g h L := Subtype.ext (by
   change L.1.image ((g * h) • ·) = (L.1.image (h • ·)).image (g • ·); ext X; simp only [mem_image]
   constructor
   · rintro ⟨Y, hY, rfl⟩; exact ⟨h • Y, ⟨Y, hY, rfl⟩, (mul_smul g h Y).symm⟩
   · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩; exact ⟨Y, hY, mul_smul g h Y⟩)
lemma Ctx.line_card (ctx : Ctx G) (L : Lines ctx) : L.1.card = 6 := by
 obtain ⟨U, V, hUV, hL⟩ := L.2; rw [hL]; exact ctx.lineOf_card6 hUV
lemma Ctx.line_unique (ctx : Ctx G) {L₁ L₂ : Lines ctx} {U V : Omega ctx}
   (hU1 : U ∈ L₁.1) (hV1 : V ∈ L₁.1) (hU2 : U ∈ L₂.1) (hV2 : V ∈ L₂.1) (hne : U ≠ V) :
   L₁ = L₂ := by
 obtain ⟨A₁, B₁, h1, hL1⟩ := L₁.2; obtain ⟨A₂, B₂, h2, hL2⟩ := L₂.2; have heq1 := (ctx.lineOf_eq_of_mem h1 (hL1 ▸ hU1) (hL1 ▸ hV1) hne).2; have heq2 := (ctx.lineOf_eq_of_mem h2 (hL2 ▸ hU2) (hL2 ▸ hV2) hne).2; exact Subtype.ext (hL1.trans (heq1.symm.trans (heq2.trans hL2.symm)))
lemma Ctx.Lines_trans (ctx : Ctx G) (L₁ L₂ : Lines ctx) :
   ∃ g : G, g • L₁ = L₂ := by
 obtain ⟨U₁, V₁, h1, hL1⟩ := L₁.2; obtain ⟨U₂, V₂, h2, hL2⟩ := L₂.2; obtain ⟨g, hgU, hgV⟩ := ctx.adj_trans h1 h2; refine ⟨g, Subtype.ext ?_⟩
 change L₁.1.image (g • ·) = L₂.1; rw [hL1, hL2, ctx.lineOf_smul, hgU, hgV]
lemma Ctx.card_Lines (ctx : Ctx G) : Fintype.card (Lines ctx) = 28 := by
 let P : Finset (Omega ctx × Omega ctx) := univ.filter (fun p => ctx.adj p.1 p.2)
 have hP840 : P.card = 840 := by
   have h1 : P.card = ∑ U : Omega ctx, (ctx.Nadj U).card := by
     have hbi : P = (univ : Finset (Omega ctx)).biUnion (fun U => (ctx.Nadj U).image (fun V => (U, V))) := by
       ext ⟨U, V⟩
       simp only [P, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, ctx.mem_Nadj, Prod.mk.injEq]
       exact ⟨fun h => ⟨U, V, h, rfl, rfl⟩, by rintro ⟨U', V', h, rfl, rfl⟩; exact h⟩
     have hdisj : Set.PairwiseDisjoint (univ : Finset (Omega ctx))
         (fun U => (ctx.Nadj U).image (fun V => (U, V))) := by
       intro U₁ _ U₂ _ hne; change Disjoint _ _; rw [disjoint_left]; rintro ⟨a, b⟩ h1 h2; obtain ⟨_, _, h1'⟩ := mem_image.mp h1; obtain ⟨_, _, h2'⟩ := mem_image.mp h2; exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
     rw [hbi, card_biUnion hdisj]; refine sum_congr rfl fun U _ => ?_
     exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
   have h15 : ∀ U : Omega ctx, (ctx.Nadj U).card = 15 := by
     intro U; obtain ⟨g, rfl⟩ := ctx.smul_T0_surj U; rw [← ctx.rem45_orbits.1]; refine card_bij (fun V _ => g⁻¹ • V) ?_ ?_ ?_
     · intro V hV; rw [ctx.mem_Nadj] at hV ⊢; simpa [inv_smul_smul] using (ctx.adj_smul g⁻¹ (g • ctx.T0) V).mpr hV
     · intro V₁ _ V₂ _ h; exact MulAction.injective g⁻¹ h
     · intro V hV; refine ⟨g • V, ?_, inv_smul_smul g V⟩
       rw [ctx.mem_Nadj] at hV ⊢; exact (ctx.adj_smul g ctx.T0 V).mpr hV
   rw [h1, sum_congr rfl (fun U _ => h15 U), sum_const, smul_eq_mul, card_univ, ctx.card_Omega]
 have hP30 : P.card = 30 * Fintype.card (Lines ctx) := by
   let f : Lines ctx → Finset (Omega ctx × Omega ctx) := fun L =>
     (L.1 ×ˢ L.1).filter (fun p => p.1 ≠ p.2)
   have hbi : P = (univ : Finset (Lines ctx)).biUnion f := by
     ext ⟨U, V⟩
     simp only [P, f, mem_filter, mem_univ, true_and, mem_biUnion, mem_product]; constructor
     · intro hUV
       let L : Lines ctx := ⟨ctx.lineOf U V, U, V, hUV, rfl⟩; refine ⟨L, ⟨?_, ?_⟩, hUV.1⟩
       · simp [L, Ctx.lineOf]
       · simp [L, Ctx.lineOf]
     · rintro ⟨L, ⟨hU, hV⟩, hne⟩
       obtain ⟨A, B, hAB, hL⟩ := L.2; exact (ctx.lineOf_eq_of_mem hAB (hL ▸ hU) (hL ▸ hV) hne).1
   have hdisj : Set.PairwiseDisjoint (univ : Finset (Lines ctx)) f := by
     intro L₁ _ L₂ _ hne; change Disjoint (f L₁) (f L₂); rw [disjoint_left]; rintro ⟨U, V⟩ h1 h2; simp only [f, mem_filter, mem_product] at h1 h2; exact hne (ctx.line_unique h1.1.1 h1.1.2 h2.1.1 h2.1.2 h1.2)
   have hf30 : ∀ L : Lines ctx, (f L).card = 30 := by
     intro L
     have hdiag : (L.1 ×ˢ L.1).filter (fun p => p.1 = p.2) = L.1.image (fun x => (x, x)) := by
       ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
       exact ⟨by rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩, by rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩⟩
     have hsum := card_filter_add_card_filter_not (s := L.1 ×ˢ L.1) (p := fun p : Omega ctx × Omega ctx => p.1 = p.2); rw [hdiag, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_product, ctx.line_card L] at hsum; change 6 + (f L).card = 6 * 6 at hsum; omega
   rw [hbi, card_biUnion hdisj, sum_congr rfl (fun L _ => hf30 L), sum_const, smul_eq_mul, card_univ, mul_comm]
 omega
lemma Ctx.stab_line_iso_S6 (ctx : Ctx G) (L₀ : Lines ctx) :
   Nat.card (stabilizer G L₀) = 720 ∧ Bijective (fun g : stabilizer G L₀ =>
     ({ toFun := fun x => ⟨g.1 • x.1, by
           have hmem : g.1 • x.1 ∈ (g.1 • L₀).1 := mem_image.mpr ⟨x.1, x.2, rfl⟩; have hfix : g.1 • L₀ = L₀ := g.2
           rwa [hfix] at hmem⟩
        invFun := fun x => ⟨g.1⁻¹ • x.1, by
           have hmem : g.1⁻¹ • x.1 ∈ (g.1⁻¹ • L₀).1 := mem_image.mpr ⟨x.1, x.2, rfl⟩; have hfix : g.1⁻¹ • L₀ = L₀ := inv_mem g.2
           rwa [hfix] at hmem⟩
        left_inv := fun x => Subtype.ext (inv_smul_smul g.1 x.1)
        right_inv := fun x => Subtype.ext (smul_inv_smul g.1 x.1) } : Perm L₀.1)) := by
 have hstab720 : Nat.card (stabilizer G L₀) = 720 := by
   have horb : orbit G L₀ = Set.univ := by
     ext L; simp only [Set.mem_univ, iff_true, mem_orbit_iff]; exact ctx.Lines_trans L₀ L
   have hidx : (stabilizer G L₀).index = 28 := by
     change Nat.card (G ⧸ stabilizer G L₀) = 28; rw [← card_congr (orbitEquivQuotientStabilizer G L₀), horb, card_congr (Equiv.Set.univ _), card_eq_fintype_card, ctx.card_Lines]
   have hm := (stabilizer G L₀).card_mul_index; rw [hidx, ctx.hG] at hm; omega
 obtain ⟨X0, hX0⟩ := Finset.card_pos.mp (by rw [ctx.rem45_orbits.1]; norm_num); let L_std : Lines ctx := ⟨ctx.lineOf ctx.T0 X0, ctx.T0, X0, (ctx.mem_Nadj ctx.T0 X0).mp hX0, rfl⟩; obtain ⟨g₀, hg₀⟩ := ctx.Lines_trans L_std L₀
 have hfaithful_std : ∀ h : G, (∀ Z ∈ L_std.1, h • Z = Z) → h = 1 := by
   intro h hfix
   have hT0_in : ctx.T0 ∈ L_std.1 := by simp [L_std, Ctx.lineOf]
   have hX0_in : X0 ∈ L_std.1 := by simp [L_std, Ctx.lineOf]
   have hhT0 : h ∈ normalizer (zpowers ctx.t : Set G) := by
     rw [← ctx.stab_T0]; exact hfix ctx.T0 hT0_in
   have hhX0 : h ∈ normalizer (X0.1 : Set G) := by
     rw [← ctx.stab_eq_normalizer]; exact hfix X0 hX0_in
   have hpi_eq1 : ctx.pi0 ⟨h, hhT0⟩ = 1 := by
     apply Equiv.ext; intro j
     change ctx.pi0 ⟨h, hhT0⟩ j = j
     by_cases hj : j = ctx.Phi hX0
     · subst hj
       have h1 := ctx.Phi_smul ⟨h, hhT0⟩ hX0
       have h2 : ctx.Phi (ctx.N0_smul_Nadj ⟨h, hhT0⟩ hX0) = ctx.Phi hX0 := by
         congr 1; exact hfix X0 hX0_in
       exact h1.symm.trans h2
     · obtain ⟨Z, ⟨hZfib, hXZ⟩, _⟩ := ctx.lineOf_T0_unique_in_fiber hX0 hj
       have hZadj : Z ∈ ctx.Nadj ctx.T0 := (mem_filter.mp hZfib).1; have hZPhi : ctx.Phi hZadj = j := (mem_filter.mp hZfib).2.choose_spec
       have hZinL : Z ∈ L_std.1 := by
         dsimp only [L_std, Ctx.lineOf]; rw [mem_union]; right; rw [mem_sdiff, mem_inter]; refine ⟨⟨hZadj, (ctx.mem_Nadj X0 Z).mpr hXZ⟩, fun hQ => hj ?_⟩
         have hneT0 : Z ≠ ctx.T0 := ((ctx.mem_Nadj ctx.T0 Z).mp hZadj).1.symm
         have h1 : Z ∈ ctx.fiber (ctx.Phi hX0) := by
           rw [ctx.fiber_eq_Q'_erase hX0, mem_erase]; exact ⟨hneT0, hQ⟩
         exact hZPhi.symm.trans (mem_filter.mp h1).2.choose_spec
       have h1 := ctx.Phi_smul ⟨h, hhT0⟩ hZadj
       have h2 : ctx.Phi (ctx.N0_smul_Nadj ⟨h, hhT0⟩ hZadj) = ctx.Phi hZadj := by
         congr 1; exact hfix Z hZinL
       rw [← hZPhi]; exact h1.symm.trans h2
   have hX0rem : X0 ∈ ctx.rem45 := by
     have hadj := (ctx.mem_Nadj ctx.T0 X0).mp hX0; exact mem_filter.mpr ⟨mem_univ _, hadj.1.symm, ctx.adj_not_comm hadj⟩
   have hdisj := (ctx.rem45_stab_facts hX0rem).1; have hker : (⟨h, hhT0⟩ : normalizer (zpowers ctx.t : Set G)) ∈ ctx.pi0.ker := hpi_eq1; rw [ctx.pi0_ker] at hker
   have hinf : h ∈ (normalizer (zpowers ctx.t : Set G) ⊓ normalizer (X0.1 : Set G)) ⊓ zpowers ctx.t :=
     ⟨⟨hhT0, hhX0⟩, hker⟩
   rwa [hdisj, mem_bot] at hinf
 have hinj : Injective (fun g : stabilizer G L₀ =>
     ({ toFun := fun x => ⟨g.1 • x.1, by
           have hmem : g.1 • x.1 ∈ (g.1 • L₀).1 := mem_image.mpr ⟨x.1, x.2, rfl⟩; have hfix : g.1 • L₀ = L₀ := g.2
           rwa [hfix] at hmem⟩
        invFun := fun x => ⟨g.1⁻¹ • x.1, by
           have hmem : g.1⁻¹ • x.1 ∈ (g.1⁻¹ • L₀).1 := mem_image.mpr ⟨x.1, x.2, rfl⟩; have hfix : g.1⁻¹ • L₀ = L₀ := inv_mem g.2
           rwa [hfix] at hmem⟩
        left_inv := fun x => Subtype.ext (inv_smul_smul g.1 x.1)
        right_inv := fun x => Subtype.ext (smul_inv_smul g.1 x.1) } : Perm L₀.1)) := by
   intro g₁ g₂ heq
   have hfix0 : ∀ Z ∈ L₀.1, (g₂.1⁻¹ * g₁.1) • Z = Z := by
     intro Z hZ; have h1 : g₁.1 • Z = g₂.1 • Z := congrArg (fun σ : Perm L₀.1 => (σ ⟨Z, hZ⟩).1) heq; rw [mul_smul, h1, inv_smul_smul]
   have hfix_std : ∀ Z ∈ L_std.1, (g₀⁻¹ * (g₂.1⁻¹ * g₁.1) * g₀) • Z = Z := by
     intro Z hZ
     have hgZ : g₀ • Z ∈ L₀.1 := by rw [← hg₀]; exact mem_image.mpr ⟨Z, hZ, rfl⟩
     rw [mul_smul, mul_smul, hfix0 (g₀ • Z) hgZ, inv_smul_smul]
   have h1 : g₀⁻¹ * (g₂.1⁻¹ * g₁.1) * g₀ = 1 := hfaithful_std _ hfix_std
   have h2 : g₂.1⁻¹ * g₁.1 = 1 := by
     calc g₂.1⁻¹ * g₁.1 = g₀ * (g₀⁻¹ * (g₂.1⁻¹ * g₁.1) * g₀) * g₀⁻¹ := by group
       _ = 1 := by rw [h1]; group
   exact Subtype.ext (inv_mul_eq_one.mp h2).symm
 have hperm720 : Nat.card (Perm L₀.1) = 720 := by
   rw [card_perm, card_eq_fintype_card, card_coe, ctx.line_card L₀]; norm_num
 exact ⟨hstab720, (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [hstab720, hperm720]⟩⟩
/-! ### Stage 5: Adjacency of 28 Lines, 8 7-Cliques, and Index-8 Subgroup -/
lemma alt5PointStab_aut_fix_all_sylow3 (i : Fin 5) (φ : MulAut (alt5PointStab i))
   (hfix : ∀ P : Sylow 3 (alt5PointStab i), ∀ x ∈ (P : Subgroup (alt5PointStab i)), φ x ∈ (P : Subgroup (alt5PointStab i))) :
   φ = 1 := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
 have hfac : (Nat.card (alt5PointStab i)).factorization 3 = 1 := by
   rw [alt5PointStab_card i, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
 obtain ⟨x₁, x₂, hx₁i, hx₂i, hx₁ne, hx₁3, hx₂ne, hx₂3, hx₁₂ne, hx₁₂inv, hx₃ne, hx₃3, hsq1, hsq2, hne_x3, hne_x3inv⟩ := alt5_point_stab_aut_witness i; let y₁ : alt5PointStab i := ⟨x₁, hx₁i⟩; let y₂ : alt5PointStab i := ⟨x₂, hx₂i⟩; let y₃ : alt5PointStab i := y₁ * y₂⁻¹
 have hord3 : ∀ y : alt5PointStab i, y.1 ≠ 1 → y.1 ^ 3 = 1 → φ y = y ∨ φ y = y⁻¹ := by
   intro y hyne hy3
   have hyord : orderOf y = 3 := by
     have hy3' : y ^ 3 = 1 := Subtype.ext hy3
     rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hy3') with h1 | h3
     · exact absurd (congrArg Subtype.val (orderOf_eq_one_iff.mp h1)) hyne
     · exact h3
   let Py : Sylow 3 (alt5PointStab i) := Sylow.ofCard (zpowers y) (by rw [card_zpowers, hyord, hfac, pow_one]); have hmem : φ y ∈ zpowers y := hfix Py y (mem_zpowers y); obtain ⟨k, hk⟩ := hmem; change y ^ k = φ y at hk
   have hmod : y ^ k = y ^ (k % 3) := by have := (zpow_mod_orderOf y k).symm; rwa [hyord] at this
   have hφne : φ y ≠ 1 := fun h => hyne (congrArg Subtype.val (φ.injective (h.trans (map_one φ).symm)))
   have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
   rcases hcases with h0 | h1 | h2
   · exfalso; exact hφne (by rw [← hk, hmod, h0, zpow_zero])
   · left; rw [← hk, hmod, h1, zpow_one]
   · right; rw [← hk, hmod, h2, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
     have hy3' : y ^ 3 = 1 := Subtype.ext hy3
     calc y ^ 2 = y ^ 3 * y⁻¹ := by group
       _ = y⁻¹ := by rw [hy3', one_mul]
 have hφ1 := hord3 y₁ hx₁ne hx₁3; have hφ2 := hord3 y₂ hx₂ne hx₂3; have hφ3 := hord3 y₃ hx₃ne hx₃3
 have hnot_sq : ∀ w : A5, w ^ 2 = 1 → w ≠ x₁ * x₂⁻¹ ∧ w ≠ (x₁ * x₂⁻¹)⁻¹ := by
   intro w hw2; constructor <;> intro heq <;> apply hx₃ne
   · have h2 : (x₁ * x₂⁻¹) ^ 2 = 1 := heq ▸ hw2
     exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num)
       (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hx₃3))
   · have h2 : (x₁ * x₂⁻¹) ^ 2 = 1 := by
       have hinv : ((x₁ * x₂⁻¹) ^ 2)⁻¹ = 1 := by rw [← inv_pow]; exact heq ▸ hw2
       exact inv_eq_one.mp hinv
     exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num)
       (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hx₃3))
 have hfix12 : φ y₁ = y₁ ∧ φ y₂ = y₂ := by
   rcases hφ1 with h1 | h1 <;> rcases hφ2 with h2 | h2
   · exact ⟨h1, h2⟩
   · exfalso
     have h3v : (φ y₃).1 = x₁ * x₂ := by
       dsimp only [y₃]; rw [map_mul, map_inv, h1, h2, inv_inv]; rfl
     rcases hφ3 with h3 | h3
     · exact (hnot_sq (x₁ * x₂) hsq1).1 (h3v.symm.trans (congrArg Subtype.val h3))
     · exact (hnot_sq (x₁ * x₂) hsq1).2 (h3v.symm.trans (congrArg Subtype.val h3))
   · exfalso
     have h3v : (φ y₃).1 = x₁⁻¹ * x₂⁻¹ := by
       dsimp only [y₃]; rw [map_mul, map_inv, h1, h2]; rfl
     rcases hφ3 with h3 | h3
     · exact (hnot_sq (x₁⁻¹ * x₂⁻¹) hsq2).1 (h3v.symm.trans (congrArg Subtype.val h3))
     · exact (hnot_sq (x₁⁻¹ * x₂⁻¹) hsq2).2 (h3v.symm.trans (congrArg Subtype.val h3))
   · exfalso
     have h3v : (φ y₃).1 = x₁⁻¹ * x₂ := by
       dsimp only [y₃]; rw [map_mul, map_inv, h1, h2, inv_inv]; rfl
     rcases hφ3 with h3 | h3
     · exact hne_x3 (h3v.symm.trans (congrArg Subtype.val h3))
     · exact hne_x3inv (h3v.symm.trans (congrArg Subtype.val h3))
 have hgen : Subgroup.closure ({y₁, y₂} : Set (alt5PointStab i)) = ⊤ := by
   let M : Subgroup (A5) :=
     (Subgroup.closure ({y₁, y₂} : Set (alt5PointStab i))).map (alt5PointStab i).subtype
   have hMle : M ≤ alt5PointStab i := map_subtype_le _
   have hMne : M ≠ ⊤ := fun htop => by
     have hd := card_dvd_of_le (htop ▸ hMle); rw [card_top, card_alternatingGroup_5, alt5PointStab_card i] at hd; have := le_of_dvd (by norm_num) hd; omega
   have hfacA5 : (Nat.card (A5)).factorization 3 = 1 := by
     rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
     simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
   have hx1ord : orderOf x₁ = 3 := by
     rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hx₁3) with h1 | h3
     · exact absurd (orderOf_eq_one_iff.mp h1) hx₁ne
     · exact h3
   have hx2ord : orderOf x₂ = 3 := by
     rcases (dvd_prime (by norm_num)).mp (orderOf_dvd_of_pow_eq_one hx₂3) with h1 | h3
     · exact absurd (orderOf_eq_one_iff.mp h1) hx₂ne
     · exact h3
   let P1 : Sylow 3 (A5) := Sylow.ofCard (zpowers x₁) (by rw [card_zpowers, hx1ord, hfacA5, pow_one]); let P2 : Sylow 3 (A5) := Sylow.ofCard (zpowers x₂) (by rw [card_zpowers, hx2ord, hfacA5, pow_one])
   have hP12ne : P1 ≠ P2 := fun heq => by
     have hPeq : (P1 : Subgroup (A5)) = (P2 : Subgroup (A5)) := by
       rw [heq]
     have hx1in : x₁ ∈ zpowers x₂ := by
       change x₁ ∈ (P2 : Subgroup _); rw [← hPeq]; exact mem_zpowers x₁
     obtain ⟨k, hk⟩ := hx1in; change x₂ ^ k = x₁ at hk
     have hmod : x₂ ^ k = x₂ ^ (k % 3) := by have := (zpow_mod_orderOf x₂ k).symm; rwa [hx2ord] at this
     have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
     rcases hcases with h0 | h1 | h2
     · exact hx₁ne (by rw [← hk, hmod, h0, zpow_zero])
     · exact hx₁₂ne (by rw [← hk, hmod, h1, zpow_one])
     · exact hx₁₂inv (by
         rw [← hk, hmod, h2, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
         calc x₂ ^ 2 = x₂ ^ 3 * x₂⁻¹ := by group
           _ = x₂⁻¹ := by rw [hx₂3, one_mul])
   have hge2 : 2 ≤ Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ M } := by
     let q1 : { P : Sylow 3 (A5) // (P : Subgroup _) ≤ M } :=
       ⟨P1, zpowers_le.mpr ⟨y₁, subset_closure (by simp), rfl⟩⟩
     let q2 : { P : Sylow 3 (A5) // (P : Subgroup _) ≤ M } :=
       ⟨P2, zpowers_le.mpr ⟨y₂, subset_closure (by simp), rfl⟩⟩
     have hne' : q1 ≠ q2 := fun h => hP12ne (congrArg Subtype.val h); rw [card_eq_fintype_card]; exact (card_pair hne').symm.trans_le (card_le_univ {q1, q2})
   have hprops := alt5_proper_sylow3_card M hMne
   have h4 : Nat.card { P : Sylow 3 (A5) // (P : Subgroup _) ≤ M } = 4 := by
     rcases hprops.1 with h0 | h1 | h4 <;> omega
   have hM12 : Nat.card M = 12 := hprops.2.1.mp h4
   have hC12 : Nat.card (Subgroup.closure ({y₁, y₂} : Set (alt5PointStab i))) = 12 := by
     rw [← hM12]
     exact card_congr ((Subgroup.closure ({y₁, y₂} : Set (alt5PointStab i))).equivMapOfInjective _
       (alt5PointStab i).subtype_injective).toEquiv
   exact eq_top_of_card_eq _ (by rw [hC12, alt5PointStab_card i])
 apply MulEquiv.ext; intro y
 have hy : y ∈ Subgroup.closure ({y₁, y₂} : Set (alt5PointStab i)) := hgen ▸ mem_top y; refine closure_induction (p := fun y _ => φ y = y) ?_ ?_ ?_ ?_ hy
 · rintro z (rfl | rfl); exact hfix12.1; exact hfix12.2
 · exact map_one φ
 · intro a b _ _ ha hb; rw [map_mul, ha, hb]
 · intro a _ ha; rw [map_inv, ha]
lemma alt5PointStab_double_trans (i : Fin 5)
   (P₁ P₂ P₃ P₄ : Sylow 3 (alt5PointStab i))
   (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h14 : P₁ ≠ P₄)
   (h23 : P₂ ≠ P₃) (h24 : P₂ ≠ P₄) (h34 : P₃ ≠ P₄) :
   ∃ b : alt5PointStab i, b • P₁ = P₂ ∧ b • P₂ = P₁ ∧ b • P₃ = P₄ ∧ b • P₄ = P₃ := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
 have hfac : (Nat.card (alt5PointStab i)).factorization 3 = 1 := by
   rw [alt5PointStab_card i, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
   simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
 have hother_fix : ∀ P : Sylow 3 (alt5PointStab i), ∃ (x : alt5PointStab i) (j : Fin 5), (P : Subgroup (alt5PointStab i)) = zpowers x ∧ x.1 ≠ 1 ∧ x.1 ^ 3 = 1 ∧ j ≠ i ∧ univ.filter (fun m : Fin 5 => x.1.1 m = m) = {i, j} := by
   intro P
   have hP3 : Nat.card (P : Subgroup (alt5PointStab i)) = 3 := by rw [P.card_eq_multiplicity, hfac, pow_one]
   obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card' (G := (P : Subgroup (alt5PointStab i))) 3 (by rw [hP3])
   have hxne : x.1.1 ≠ 1 := fun h => by
     have : x = 1 := Subtype.ext (Subtype.ext h); rw [this, orderOf_one] at hxord; omega
   have hx3 : x.1.1 ^ 3 = 1 := by
     have h1' : x ^ 3 = 1 := (congrArg (x ^ ·) hxord.symm).trans (pow_orderOf_eq_one x); exact congrArg (fun a : (P : Subgroup (alt5PointStab i)) => a.1.1) h1'
   have hPgen : (P : Subgroup (alt5PointStab i)) = zpowers x.1 :=
     (eq_of_le_of_card_ge (zpowers_le.mpr x.2)
       (by rw [card_zpowers, orderOf_coe, hxord, hP3])).symm
   have hfix2 := alt5_order3_fix_card x.1.1 hxne hx3; have hi_fix : x.1.1.1 i = i := x.1.2
   have h1card : ((univ.filter (fun m : Fin 5 => x.1.1.1 m = m)).erase i).card = 1 := by
     rw [card_erase_of_mem (by simp [hi_fix]), hfix2]
   obtain ⟨j, hj_eq⟩ := card_eq_one.mp h1card
   have hjmem : j ∈ (univ.filter (fun m : Fin 5 => x.1.1.1 m = m)).erase i :=
     hj_eq.symm ▸ mem_singleton_self j
   have hji : j ≠ i := (mem_erase.mp hjmem).1; have hjfix : x.1.1.1 j = j := (mem_filter.mp (mem_erase.mp hjmem).2).2
   have hfix_eq : univ.filter (fun m : Fin 5 => x.1.1.1 m = m) = {i, j} := by
     have hsub : ({i, j} : Finset (Fin 5)) ⊆ univ.filter (fun m : Fin 5 => x.1.1.1 m = m) := by
       intro m hm; simp only [mem_insert, mem_singleton] at hm; simp only [mem_filter, mem_univ, true_and]
       rcases hm with rfl | rfl <;> assumption
     exact (eq_of_subset_of_card_le hsub (by rw [hfix2, card_pair hji.symm])).symm
   exact ⟨x.1, j, hPgen, hxne, hx3, hji, hfix_eq⟩
 obtain ⟨x₁, j₁, hP1, hx1ne, hx1_3, hj1i, hfix1⟩ := hother_fix P₁; obtain ⟨x₂, j₂, hP2, hx2ne, hx2_3, hj2i, hfix2⟩ := hother_fix P₂; obtain ⟨x₃, j₃, hP3, hx3ne, hx3_3, hj3i, hfix3⟩ := hother_fix P₃; obtain ⟨x₄, j₄, hP4, hx4ne, hx4_3, hj4i, hfix4⟩ := hother_fix P₄
 have hneq_j : ∀ {PA PB : Sylow 3 (alt5PointStab i)} {xA xB : alt5PointStab i} {jA jB : Fin 5}, PA ≠ PB → (PA : Subgroup _) = zpowers xA → (PB : Subgroup _) = zpowers xB → xA.1 ≠ 1 → xA.1 ^ 3 = 1 → xB.1 ≠ 1 → xB.1 ^ 3 = 1 → univ.filter (fun m : Fin 5 => xA.1.1 m = m) = {i, jA} → univ.filter (fun m : Fin 5 => xB.1.1 m = m) = {i, jB} → jA ≠ jB := by
   intro PA PB xA xB jA jB hne hPA hPB hAne hA3 hBne hB3 hFA hFB hj_eq; apply hne; subst hj_eq
   have hsame : ∀ m : Fin 5, xA.1.1 m = m ↔ xB.1.1 m = m := fun m => by
     have := Finset.ext_iff.mp (hFA.trans hFB.symm) m; simpa using this
   rcases (alt5_order3_same_fix_iff xA.1 xB.1 hAne hA3 hBne hB3).mp hsame with h1 | h2
   · exact Sylow.ext (by rw [hPA, hPB, show xB = xA from Subtype.ext h1])
   · exact Sylow.ext (by rw [hPA, hPB, show xB = xA⁻¹ from Subtype.ext h2, zpowers_inv])
 have hj12 : j₁ ≠ j₂ := hneq_j h12 hP1 hP2 hx1ne hx1_3 hx2ne hx2_3 hfix1 hfix2; have hj13 : j₁ ≠ j₃ := hneq_j h13 hP1 hP3 hx1ne hx1_3 hx3ne hx3_3 hfix1 hfix3; have hj14 : j₁ ≠ j₄ := hneq_j h14 hP1 hP4 hx1ne hx1_3 hx4ne hx4_3 hfix1 hfix4; have hj23 : j₂ ≠ j₃ := hneq_j h23 hP2 hP3 hx2ne hx2_3 hx3ne hx3_3 hfix2 hfix3; have hj24 : j₂ ≠ j₄ := hneq_j h24 hP2 hP4 hx2ne hx2_3 hx4ne hx4_3 hfix2 hfix4; have hj34 : j₃ ≠ j₄ := hneq_j h34 hP3 hP4 hx3ne hx3_3 hx4ne hx4_3 hfix3 hfix4; let σ : Perm (Fin 5) := swap j₁ j₂ * swap j₃ j₄
 have hσ_even : σ ∈ A5 := by
   rw [mem_alternatingGroup, map_mul, sign_swap hj12, sign_swap hj34]; norm_num
 have hσ_i : σ i = i := by
   dsimp only [σ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hj3i.symm hj4i.symm, swap_apply_of_ne_of_ne hj1i.symm hj2i.symm]
 let b : alt5PointStab i := ⟨⟨σ, hσ_even⟩, hσ_i⟩
 have hconj_eq : ∀ (PA PB : Sylow 3 (alt5PointStab i)) (xA xB : alt5PointStab i) (jA jB : Fin 5), (PA : Subgroup _) = zpowers xA → (PB : Subgroup _) = zpowers xB → xA.1 ≠ 1 → xA.1 ^ 3 = 1 → xB.1 ≠ 1 → xB.1 ^ 3 = 1 → jA ≠ i → jB ≠ i → univ.filter (fun m : Fin 5 => xA.1.1 m = m) = {i, jA} → univ.filter (fun m : Fin 5 => xB.1.1 m = m) = {i, jB} → σ jA = jB → b • PA = PB := by
   intro PA PB xA xB jA jB hPA hPB hAne hA3 hBne hB3 hjAi hjBi hFA hFB hσj; let y : alt5PointStab i := b * xA * b⁻¹
   have hyne : y.1 ≠ 1 := fun h => hAne (by
     have h1 : b.1 * xA.1 * b.1⁻¹ = 1 := h
     calc xA.1 = b.1⁻¹ * (b.1 * xA.1 * b.1⁻¹) * b.1 := by group
       _ = 1 := by rw [h1]; group)
   have hy3 : y.1 ^ 3 = 1 := by
     have h1 : (b.1 * xA.1 * b.1⁻¹) ^ 3 = b.1 * xA.1 ^ 3 * b.1⁻¹ := by rw [pow_three, pow_three]; group
     change (b.1 * xA.1 * b.1⁻¹) ^ 3 = 1; rw [h1, hA3]; group
   have hy_fix_i : y.1.1 i = i := y.2
   have hy_fix_jB : y.1.1 jB = jB := by
     change (σ * xA.1.1 * σ⁻¹) jB = jB
     have hjA_mem : jA ∈ univ.filter (fun m : Fin 5 => xA.1.1 m = m) := by
       rw [hFA]; exact mem_insert_of_mem (mem_singleton_self jA)
     have hjA_fix : xA.1.1 jA = jA := (mem_filter.mp hjA_mem).2
     have hinv : σ⁻¹ jB = jA := by rw [← hσj]; simp
     simp only [Perm.mul_apply, hinv, hjA_fix, hσj]
   have hFy : univ.filter (fun m : Fin 5 => y.1.1 m = m) = {i, jB} := by
     have hsub : ({i, jB} : Finset (Fin 5)) ⊆ univ.filter (fun m : Fin 5 => y.1.1 m = m) := by
       intro m hm; simp only [mem_insert, mem_singleton] at hm; simp only [mem_filter, mem_univ, true_and]
       rcases hm with rfl | rfl <;> assumption
     exact (eq_of_subset_of_card_le hsub (by rw [alt5_order3_fix_card y.1 hyne hy3, card_pair hjBi.symm])).symm
   have hsame : ∀ m : Fin 5, y.1.1 m = m ↔ xB.1.1 m = m := fun m => by
     have := Finset.ext_iff.mp (hFy.trans hFB.symm) m; simpa using this
   have hy_in_PB : y ∈ (PB : Subgroup (alt5PointStab i)) := by
     rw [hPB]
     rcases (alt5_order3_same_fix_iff y.1 xB.1 hyne hy3 hBne hB3).mp hsame with h1 | h2
     · rw [show y = xB from Subtype.ext h1.symm]; exact mem_zpowers xB
     · rw [show y = xB⁻¹ from Subtype.ext (by
         have := congrArg Inv.inv h2; simpa using this.symm)]; exact inv_mem (mem_zpowers xB)
   have hle : ((b • PA : Sylow 3 (alt5PointStab i)) : Subgroup (alt5PointStab i)) ≤ (PB : Subgroup (alt5PointStab i)) := by
     rintro _ ⟨a, ha, rfl⟩; rw [hPA] at ha; obtain ⟨k, rfl⟩ := ha; change b * xA ^ k * b⁻¹ ∈ (PB : Subgroup (alt5PointStab i)); rw [← conj_zpow]; exact zpow_mem hy_in_PB k
   have hcardA : Nat.card ((b • PA : Sylow 3 (alt5PointStab i)) : Subgroup (alt5PointStab i)) = 3 := by
     rw [(b • PA).card_eq_multiplicity, hfac, pow_one]
   have hcardB : Nat.card (PB : Subgroup (alt5PointStab i)) = 3 := by
     rw [PB.card_eq_multiplicity, hfac, pow_one]
   exact Sylow.ext (eq_of_le_of_card_ge hle (by rw [hcardA, hcardB]))
 refine ⟨b, hconj_eq P₁ P₂ x₁ x₂ j₁ j₂ hP1 hP2 hx1ne hx1_3 hx2ne hx2_3 hj1i hj2i hfix1 hfix2 (by
     dsimp only [σ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hj13 hj14, swap_apply_left]), hconj_eq P₂ P₁ x₂ x₁ j₂ j₁ hP2 hP1 hx2ne hx2_3 hx1ne hx1_3 hj2i hj1i hfix2 hfix1 (by
     dsimp only [σ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hj23 hj24, swap_apply_right]), hconj_eq P₃ P₄ x₃ x₄ j₃ j₄ hP3 hP4 hx3ne hx3_3 hx4ne hx4_3 hj3i hj4i hfix3 hfix4 (by
     dsimp only [σ]; rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hj14.symm hj24.symm]), hconj_eq P₄ P₃ x₄ x₃ j₄ j₃ hP4 hP3 hx4ne hx4_3 hx3ne hx3_3 hj4i hj3i hfix4 hfix3 (by
     dsimp only [σ]; rw [Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hj13.symm hj23.symm])⟩
lemma alt6_double_trans_outer_on_A4 {α : Type*} [Fintype α] [DecidableEq α]
   (hcard : Fintype.card α = 6) (a₁ a₂ : α) (hne : a₁ ≠ a₂) :
   ∃ τ : alternatingGroup α, τ.1 a₁ = a₂ ∧ τ.1 a₂ = a₁ ∧ ¬ ∃ a : alternatingGroup α, a.1 a₁ = a₁ ∧ a.1 a₂ = a₂ ∧ ∀ x : alternatingGroup α, x.1 a₁ = a₁ → x.1 a₂ = a₂ → τ * x * τ⁻¹ = a * x * a⁻¹ := by
 let rest : Finset α := univ \ {a₁, a₂}
 have hrest4 : rest.card = 4 := by
   rw [card_sdiff, inter_univ, card_univ, hcard, card_pair hne]
 obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < rest.card)
 obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (by
   rw [card_erase_of_mem hc₁, hrest4]; norm_num : 0 < (rest.erase c₁).card)
 obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp (by
   rw [card_erase_of_mem hc₂, card_erase_of_mem hc₁, hrest4]; norm_num : 0 < ((rest.erase c₁).erase c₂).card)
 obtain ⟨c₄, hc₄⟩ := Finset.card_pos.mp (by
   rw [card_erase_of_mem hc₃, card_erase_of_mem hc₂, card_erase_of_mem hc₁, hrest4]; norm_num :
     0 < (((rest.erase c₁).erase c₂).erase c₃).card)
 have hc21 : c₂ ≠ c₁ := (mem_erase.mp hc₂).1; have hc2r : c₂ ∈ rest := (mem_erase.mp hc₂).2; have hc32 : c₃ ≠ c₂ := (mem_erase.mp hc₃).1; have hc31 : c₃ ≠ c₁ := (mem_erase.mp (mem_erase.mp hc₃).2).1; have hc3r : c₃ ∈ rest := (mem_erase.mp (mem_erase.mp hc₃).2).2; have hc43 : c₄ ≠ c₃ := (mem_erase.mp hc₄).1; have hc42 : c₄ ≠ c₂ := (mem_erase.mp (mem_erase.mp hc₄).2).1; have hc41 : c₄ ≠ c₁ := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc₄).2).2).1; have hc4r : c₄ ∈ rest := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc₄).2).2).2
 have hnot12 : ∀ c ∈ rest, c ≠ a₁ ∧ c ≠ a₂ := fun c hc => by
   have := (mem_sdiff.mp hc).2; simpa [mem_insert, mem_singleton] using this
 have h1 := hnot12 c₁ hc₁; have h2 := hnot12 c₂ hc2r; have h3 := hnot12 c₃ hc3r; have h4 := hnot12 c₄ hc4r
 have hall : ∀ y : α, y = a₁ ∨ y = a₂ ∨ y = c₁ ∨ y = c₂ ∨ y = c₃ ∨ y = c₄ := by
   have hS6 : ({a₁, a₂, c₁, c₂, c₃, c₄} : Finset α).card = 6 := by
     rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
     · simp [hc43.symm]
     · simp [hc32.symm, hc42.symm]
     · simp [hc21.symm, hc31.symm, hc41.symm]
     · simp [h1.2.symm, h2.2.symm, h3.2.symm, h4.2.symm]
     · simp [hne, h1.1.symm, h2.1.symm, h3.1.symm, h4.1.symm]
   have heq := eq_univ_of_card ({a₁, a₂, c₁, c₂, c₃, c₄} : Finset α) (by rw [hS6, hcard]); intro y; have hy : y ∈ ({a₁, a₂, c₁, c₂, c₃, c₄} : Finset α) := heq ▸ mem_univ y; simpa [mem_insert, mem_singleton] using hy
 let τp : Perm α := swap a₁ a₂ * swap c₁ c₂
 have hτ_even : τp ∈ alternatingGroup α := by
   rw [mem_alternatingGroup, map_mul, sign_swap hne, sign_swap hc21.symm]; norm_num
 let τ : alternatingGroup α := ⟨τp, hτ_even⟩; refine ⟨τ, ?_, ?_, ?_⟩
 · change (swap a₁ a₂ * swap c₁ c₂) a₁ = a₂
   rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1.1.symm h2.1.symm, swap_apply_left]
 · change (swap a₁ a₂ * swap c₁ c₂) a₂ = a₁
   rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1.2.symm h2.2.symm, swap_apply_right]
 · rintro ⟨a, ha1, ha2, hconj⟩
   let ρ : Perm α := a.1⁻¹ * swap c₁ c₂
   have hρ_odd : Perm.sign ρ = -1 := by
     dsimp only [ρ]; rw [map_mul, map_inv, mem_alternatingGroup.mp a.2, inv_one, one_mul, sign_swap hc21.symm]
   have hρ1 : ρ a₁ = a₁ := by
     dsimp only [ρ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1.1.symm h2.1.symm]; have := congrArg (fun z => (a.1⁻¹ : Perm α) z) ha1; simpa using this.symm
   have hρ2 : ρ a₂ = a₂ := by
     dsimp only [ρ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1.2.symm h2.2.symm]; have := congrArg (fun z => (a.1⁻¹ : Perm α) z) ha2; simpa using this.symm
   have hρ_comm : ∀ x : alternatingGroup α, x.1 a₁ = a₁ → x.1 a₂ = a₂ → ρ * x.1 = x.1 * ρ := by
     intro x hx1 hx2
     have hsw_comm : swap a₁ a₂ * x.1 = x.1 * swap a₁ a₂ := by
       apply Equiv.ext; intro y
       rw [Perm.mul_apply, Perm.mul_apply]
       by_cases hy1 : y = a₁
       · subst hy1; rw [hx1, swap_apply_left, hx2]
       · by_cases hy2 : y = a₂
         · subst hy2; rw [hx2, swap_apply_right, hx1]
         · have hxy1 : x.1 y ≠ a₁ := fun h => hy1 (x.1.injective (h.trans hx1.symm))
           have hxy2 : x.1 y ≠ a₂ := fun h => hy2 (x.1.injective (h.trans hx2.symm)); rw [swap_apply_of_ne_of_ne hy1 hy2, swap_apply_of_ne_of_ne hxy1 hxy2]
     have hc := congrArg Subtype.val (hconj x hx1 hx2); change (swap a₁ a₂ * swap c₁ c₂) * x.1 * (swap a₁ a₂ * swap c₁ c₂)⁻¹ = a.1 * x.1 * a.1⁻¹ at hc
     have h1' : swap c₁ c₂ * x.1 * (swap c₁ c₂)⁻¹ = a.1 * x.1 * a.1⁻¹ := by
       calc swap c₁ c₂ * x.1 * (swap c₁ c₂)⁻¹
           = (swap a₁ a₂)⁻¹ * (swap a₁ a₂ * swap c₁ c₂ * x.1 * (swap a₁ a₂ * swap c₁ c₂)⁻¹) * swap a₁ a₂ := by
             rw [mul_inv_rev]; group
         _ = (swap a₁ a₂)⁻¹ * (a.1 * x.1 * a.1⁻¹) * swap a₁ a₂ := by rw [hc]
         _ = a.1 * x.1 * a.1⁻¹ := by
             have hsw_a : swap a₁ a₂ * a.1 = a.1 * swap a₁ a₂ := by
               apply Equiv.ext; intro y
               rw [Perm.mul_apply, Perm.mul_apply]
               by_cases hy1 : y = a₁
               · subst hy1; rw [ha1, swap_apply_left, ha2]
               · by_cases hy2 : y = a₂
                 · subst hy2; rw [ha2, swap_apply_right, ha1]
                 · have hay1 : a.1 y ≠ a₁ := fun h => hy1 (a.1.injective (h.trans ha1.symm))
                   have hay2 : a.1 y ≠ a₂ := fun h => hy2 (a.1.injective (h.trans ha2.symm)); rw [swap_apply_of_ne_of_ne hy1 hy2, swap_apply_of_ne_of_ne hay1 hay2]
             have hinv : (swap a₁ a₂)⁻¹ * a.1 = a.1 * (swap a₁ a₂)⁻¹ := by
               calc (swap a₁ a₂)⁻¹ * a.1 = (swap a₁ a₂)⁻¹ * (a.1 * swap a₁ a₂) * (swap a₁ a₂)⁻¹ := by group
                 _ = (swap a₁ a₂)⁻¹ * (swap a₁ a₂ * a.1) * (swap a₁ a₂)⁻¹ := by rw [hsw_a]
                 _ = a.1 * (swap a₁ a₂)⁻¹ := by group
             have hinv2 : a.1⁻¹ * swap a₁ a₂ = swap a₁ a₂ * a.1⁻¹ := by
               calc a.1⁻¹ * swap a₁ a₂ = a.1⁻¹ * (swap a₁ a₂ * a.1) * a.1⁻¹ := by group
                 _ = a.1⁻¹ * (a.1 * swap a₁ a₂) * a.1⁻¹ := by rw [hsw_a]
                 _ = swap a₁ a₂ * a.1⁻¹ := by group
             calc (swap a₁ a₂)⁻¹ * (a.1 * x.1 * a.1⁻¹) * swap a₁ a₂
                 = ((swap a₁ a₂)⁻¹ * a.1) * x.1 * (a.1⁻¹ * swap a₁ a₂) := by group
               _ = (a.1 * (swap a₁ a₂)⁻¹) * x.1 * (swap a₁ a₂ * a.1⁻¹) := by rw [hinv, hinv2]
               _ = a.1 * ((swap a₁ a₂)⁻¹ * (x.1 * swap a₁ a₂)) * a.1⁻¹ := by group
               _ = a.1 * ((swap a₁ a₂)⁻¹ * (swap a₁ a₂ * x.1)) * a.1⁻¹ := by rw [← hsw_comm]
               _ = a.1 * x.1 * a.1⁻¹ := by group
     dsimp only [ρ]
     calc a.1⁻¹ * swap c₁ c₂ * x.1
         = a.1⁻¹ * (swap c₁ c₂ * x.1 * (swap c₁ c₂)⁻¹) * swap c₁ c₂ := by group
       _ = a.1⁻¹ * (a.1 * x.1 * a.1⁻¹) * swap c₁ c₂ := by rw [h1']
       _ = x.1 * (a.1⁻¹ * swap c₁ c₂) := by group
   have hfix_other : ∀ p q r s : α, p ≠ a₁ → p ≠ a₂ → q ≠ a₁ → q ≠ a₂ → r ≠ a₁ → r ≠ a₂ → s ≠ a₁ → s ≠ a₂ → p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → (∀ y : α, y = a₁ ∨ y = a₂ ∨ y = p ∨ y = q ∨ y = r ∨ y = s) → ρ s = s := by
     intro p q r s hp1 hp2 hq1 hq2 hr1 hr2 hs1 hs2 hpq hpr hps hqr hqs hrs hcov; let cyc : Perm α := swap p q * swap q r
     have hcyc_even : cyc ∈ alternatingGroup α := by
       rw [mem_alternatingGroup, map_mul, sign_swap hpq, sign_swap hqr]; norm_num
     have hcyc_a1 : cyc a₁ = a₁ := by
       dsimp only [cyc]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hq1.symm hr1.symm, swap_apply_of_ne_of_ne hp1.symm hq1.symm]
     have hcyc_a2 : cyc a₂ = a₂ := by
       dsimp only [cyc]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hq2.symm hr2.symm, swap_apply_of_ne_of_ne hp2.symm hq2.symm]
     have hcyc_s : cyc s = s := by
       dsimp only [cyc]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hqs.symm hrs.symm, swap_apply_of_ne_of_ne hps.symm hqs.symm]
     have hcomm := hρ_comm ⟨cyc, hcyc_even⟩ hcyc_a1 hcyc_a2
     have hfix_ρs : cyc (ρ s) = ρ s := by
       have := congrArg (fun f : Perm α => f s) hcomm; simp only [Perm.mul_apply, hcyc_s] at this; exact this.symm
     rcases hcov (ρ s) with h | h | h | h | h | h
     · exact absurd (ρ.injective (h.trans hρ1.symm)) hs1
     · exact absurd (ρ.injective (h.trans hρ2.symm)) hs2
     · exfalso; rw [h] at hfix_ρs; dsimp only [cyc] at hfix_ρs
       rw [Perm.mul_apply, swap_apply_of_ne_of_ne hpq hpr, swap_apply_left] at hfix_ρs; exact hpq hfix_ρs.symm
     · exfalso; rw [h] at hfix_ρs; dsimp only [cyc] at hfix_ρs
       rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hpr.symm hqr.symm] at hfix_ρs; exact hqr hfix_ρs.symm
     · exfalso; rw [h] at hfix_ρs; dsimp only [cyc] at hfix_ρs
       rw [Perm.mul_apply, swap_apply_right, swap_apply_right] at hfix_ρs; exact hpr hfix_ρs
     · exact h
   have hρc4 : ρ c₄ = c₄ := hfix_other c₁ c₂ c₃ c₄ h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2
     hc21.symm hc31.symm hc41.symm hc32.symm hc42.symm hc43.symm hall
   have hρc3 : ρ c₃ = c₃ := hfix_other c₁ c₂ c₄ c₃ h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h3.1 h3.2
     hc21.symm hc41.symm hc31.symm hc42.symm hc32.symm hc43 (fun y => by rcases hall y with h|h|h|h|h|h <;> tauto)
   have hρc2 : ρ c₂ = c₂ := hfix_other c₁ c₃ c₄ c₂ h1.1 h1.2 h3.1 h3.2 h4.1 h4.2 h2.1 h2.2
     hc31.symm hc41.symm hc21.symm hc43.symm hc32 hc42 (fun y => by rcases hall y with h|h|h|h|h|h <;> tauto)
   have hρc1 : ρ c₁ = c₁ := hfix_other c₂ c₃ c₄ c₁ h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h1.1 h1.2
     hc32.symm hc42.symm hc21 hc43.symm hc31 hc41 (fun y => by rcases hall y with h|h|h|h|h|h <;> tauto)
   have hρeq1 : ρ = 1 := by
     apply Equiv.ext; intro y
     rcases hall y with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
   rw [hρeq1, map_one] at hρ_odd; exact absurd hρ_odd (by decide)
def Ctx.adjL (ctx : Ctx G) (L₁ L₂ : Lines ctx) : Prop :=
 L₁ ≠ L₂ ∧ ∃ U : Omega ctx, U ∈ L₁.1 ∧ U ∈ L₂.1
lemma Ctx.adjL_symm (ctx : Ctx G) {L₁ L₂ : Lines ctx} :
   ctx.adjL L₁ L₂ ↔ ctx.adjL L₂ L₁ := by
 constructor <;> rintro ⟨hne, U, h1, h2⟩ <;> exact ⟨hne.symm, U, h2, h1⟩
lemma Ctx.adjL_smul (ctx : Ctx G) (g : G) (L₁ L₂ : Lines ctx) :
   ctx.adjL (g • L₁) (g • L₂) ↔ ctx.adjL L₁ L₂ := by
 constructor
 · rintro ⟨hne, U, h1, h2⟩
   obtain ⟨U₁, hU₁, h1'⟩ := mem_image.mp h1; obtain ⟨U₂, hU₂, h2'⟩ := mem_image.mp h2; have hUeq : U₁ = U₂ := MulAction.injective g (h1'.trans h2'.symm); exact ⟨fun h => hne (by rw [h]), U₁, hU₁, hUeq ▸ hU₂⟩
 · rintro ⟨hne, U, h1, h2⟩
   exact ⟨fun h => hne (MulAction.injective g h), g • U, mem_image.mpr ⟨U, h1, rfl⟩, mem_image.mpr ⟨U, h2, rfl⟩⟩
noncomputable def Ctx.linesThrough (ctx : Ctx G) (U : Omega ctx) : Finset (Lines ctx) :=
 univ.filter (fun L : Lines ctx => U ∈ L.1)
lemma Ctx.card_linesThrough (ctx : Ctx G) (U : Omega ctx) :
   (ctx.linesThrough U).card = 3 := by
 have hNadj15 : (ctx.Nadj U).card = 15 := by
   obtain ⟨g, rfl⟩ := ctx.smul_T0_surj U; rw [← ctx.rem45_orbits.1]; refine card_bij (fun V _ => g⁻¹ • V) ?_ ?_ ?_
   · intro V hV; rw [ctx.mem_Nadj] at hV ⊢; simpa [inv_smul_smul] using (ctx.adj_smul g⁻¹ (g • ctx.T0) V).mpr hV
   · intro V₁ _ V₂ _ h; exact MulAction.injective g⁻¹ h
   · intro V hV; refine ⟨g • V, ?_, inv_smul_smul g V⟩
     rw [ctx.mem_Nadj] at hV ⊢; exact (ctx.adj_smul g ctx.T0 V).mpr hV
 have hpart : (ctx.linesThrough U).biUnion (fun L => L.1.erase U) = ctx.Nadj U := by
   ext V
   simp only [mem_biUnion, Ctx.linesThrough, mem_filter, mem_univ, true_and, mem_erase, ctx.mem_Nadj]; constructor
   · rintro ⟨L, hUL, hVne, hVL⟩
     obtain ⟨A, B, hAB, hL⟩ := L.2; exact (ctx.lineOf_eq_of_mem hAB (hL ▸ hUL) (hL ▸ hVL) hVne.symm).1
   · intro hUV
     let L : Lines ctx := ⟨ctx.lineOf U V, U, V, hUV, rfl⟩
     exact ⟨L, by simp [L, Ctx.lineOf], hUV.1.symm, by simp [L, Ctx.lineOf]⟩
 have hdisj : Set.PairwiseDisjoint (ctx.linesThrough U : Set (Lines ctx)) (fun L : Lines ctx => L.1.erase U) := by
   intro L₁ h1 L₂ h2 hne; change Disjoint (L₁.1.erase U) (L₂.1.erase U); rw [disjoint_left]; intro V hV1 hV2; rw [mem_erase] at hV1 hV2; exact hne (ctx.line_unique (mem_filter.mp h1).2 hV1.2 (mem_filter.mp h2).2 hV2.2 hV1.1.symm)
 have h5 : ∀ L ∈ ctx.linesThrough U, (L.1.erase U).card = 5 := fun L hL => by
   rw [card_erase_of_mem (mem_filter.mp hL).2, ctx.line_card L]
 have hsum : (ctx.linesThrough U).card * 5 = 15 := by
   rw [← hNadj15, ← hpart, card_biUnion hdisj, sum_congr rfl h5, sum_const, smul_eq_mul]
 omega
noncomputable def Ctx.NadjL (ctx : Ctx G) (L₀ : Lines ctx) : Finset (Lines ctx) :=
 univ.filter (ctx.adjL L₀)
lemma Ctx.card_NadjL (ctx : Ctx G) (L₀ : Lines ctx) :
   (ctx.NadjL L₀).card = 12 := by
 have hpart : L₀.1.biUnion (fun U => (ctx.linesThrough U).erase L₀) = ctx.NadjL L₀ := by
   ext L
   simp only [mem_biUnion, mem_erase, Ctx.linesThrough, Ctx.NadjL, Ctx.adjL, mem_filter, mem_univ, true_and]
   exact ⟨by rintro ⟨U, hU0, hne, hUL⟩; exact ⟨hne.symm, U, hU0, hUL⟩,
          by rintro ⟨hne, U, hU0, hUL⟩; exact ⟨U, hU0, hne.symm, hUL⟩⟩
 have hdisj : Set.PairwiseDisjoint L₀.1 (fun U => (ctx.linesThrough U).erase L₀) := by
   intro U₁ h1 U₂ h2 hne; change Disjoint _ _; rw [disjoint_left]; intro L hL1 hL2; rw [mem_erase, Ctx.linesThrough, mem_filter] at hL1 hL2; exact hL1.1 (ctx.line_unique hL1.2.2 hL2.2.2 h1 h2 hne)
 have h2 : ∀ U ∈ L₀.1, ((ctx.linesThrough U).erase L₀).card = 2 := fun U hU => by
   have hL0mem : L₀ ∈ ctx.linesThrough U := mem_filter.mpr ⟨mem_univ _, hU⟩; rw [card_erase_of_mem hL0mem, ctx.card_linesThrough U]
 rw [← hpart, card_biUnion hdisj, sum_congr rfl h2, sum_const, smul_eq_mul, ctx.line_card L₀]
lemma Ctx.K_uniq (ctx : Ctx G) (U : Omega ctx) (K' : Subgroup G)
   (hKle : K' ≤ centralizer (U.1 : Set G)) (hK60 : Nat.card K' = 60) :
   K' = ctx.K U := by
 obtain ⟨g, rfl⟩ := ctx.smul_T0_surj U; let K'0 : Subgroup G := K'.map (conj g⁻¹).toMonoidHom
 have hK'0_le : K'0 ≤ centralizer {ctx.t} := by
   rw [← centralizer_zpowers_eq_singleton]; have h1 := map_mono (f := (conj g⁻¹).toMonoidHom) hKle; rw [← centralizer_conj_map, ctx.smul_val, conj_map_mul, inv_mul_cancel, conj_map_one] at h1; exact h1
 have hK'0_60 : Nat.card K'0 = 60 := by
   rw [card_congr ((K'.equivMapOfInjective _ (conj g⁻¹).injective).toEquiv.symm), hK60]
 have heq0 : K'0 = ctx.K0 := ctx.hK0_uniq K'0 hK'0_le hK'0_60; rw [ctx.K_smul, ctx.K_T0, ← heq0]; dsimp only [K'0]; rw [conj_map_mul, mul_inv_cancel, conj_map_one]
noncomputable def Ctx.eL0 (ctx : Ctx G) (L₀ : Lines ctx) :
   stabilizer G L₀ ≃* Perm L₀.1 :=
 MulEquiv.ofBijective
   ({ toFun := fun g =>
       { toFun := fun x => ⟨g.1 • x.1, by
           have hmem : g.1 • x.1 ∈ (g.1 • L₀).1 := mem_image.mpr ⟨x.1, x.2, rfl⟩
           have hfix : g.1 • L₀ = L₀ := g.2; rwa [hfix] at hmem⟩
         invFun := fun x => ⟨g.1⁻¹ • x.1, by
           have hmem : g.1⁻¹ • x.1 ∈ (g.1⁻¹ • L₀).1 := mem_image.mpr ⟨x.1, x.2, rfl⟩
           have hfix : g.1⁻¹ • L₀ = L₀ := inv_mem g.2; rwa [hfix] at hmem⟩
         left_inv := fun x => Subtype.ext (inv_smul_smul g.1 x.1)
         right_inv := fun x => Subtype.ext (smul_inv_smul g.1 x.1) }
      map_one' := by apply Equiv.ext; intro x; apply Subtype.ext; exact one_smul G x.1
      map_mul' := fun a b => by apply Equiv.ext; intro x; apply Subtype.ext; exact mul_smul a.1 b.1 x.1 } :
     stabilizer G L₀ →* Perm L₀.1)
   (ctx.stab_line_iso_S6 L₀).2
lemma Ctx.eL0_apply (ctx : Ctx G) (L₀ : Lines ctx) (g : stabilizer G L₀) (x : L₀.1) :
   ((ctx.eL0 L₀ g) x).1 = g.1 • x.1 := rfl
noncomputable def Ctx.H' (ctx : Ctx G) (L₀ : Lines ctx) : Subgroup G :=
 ((alternatingGroup L₀.1).comap (ctx.eL0 L₀).toMonoidHom).map (stabilizer G L₀).subtype
lemma Ctx.H'_le_stab (ctx : Ctx G) (L₀ : Lines ctx) :
   ctx.H' L₀ ≤ stabilizer G L₀ := map_subtype_le _
noncomputable def Ctx.eH' (ctx : Ctx G) (L₀ : Lines ctx) :
   ctx.H' L₀ ≃* alternatingGroup L₀.1 :=
 { toFun := fun h => ⟨ctx.eL0 L₀ ⟨h.1, ctx.H'_le_stab L₀ h.2⟩, by
     obtain ⟨g, hg, hgh⟩ := h.2; have hgeq : g = ⟨h.1, ctx.H'_le_stab L₀ h.2⟩ := Subtype.ext hgh
     exact hgeq ▸ hg⟩
   invFun := fun σ => ⟨((ctx.eL0 L₀).symm σ.1).1, ⟨(ctx.eL0 L₀).symm σ.1, by
     change (ctx.eL0 L₀) ((ctx.eL0 L₀).symm σ.1) ∈ alternatingGroup L₀.1
     rw [(ctx.eL0 L₀).apply_symm_apply]; exact σ.2, rfl⟩⟩
   left_inv := fun h => by
     apply Subtype.ext
     exact congrArg (fun x : stabilizer G L₀ => x.1)
       ((ctx.eL0 L₀).symm_apply_apply ⟨h.1, ctx.H'_le_stab L₀ h.2⟩)
   right_inv := fun σ => Subtype.ext ((ctx.eL0 L₀).apply_symm_apply σ.1)
   map_mul' := fun a b => Subtype.ext (map_mul (ctx.eL0 L₀) ⟨a.1, ctx.H'_le_stab L₀ a.2⟩ ⟨b.1, ctx.H'_le_stab L₀ b.2⟩) }
lemma Ctx.eH'_apply (ctx : Ctx G) (L₀ : Lines ctx) (h : ctx.H' L₀) (x : L₀.1) :
   ((ctx.eH' L₀ h).1 x).1 = h.1 • x.1 := rfl
lemma Ctx.card_H' (ctx : Ctx G) (L₀ : Lines ctx) : Nat.card (ctx.H' L₀) = 360 := by
 have he6 : L₀.1 ≃ Fin 6 := equivFinOfCardEq (by rw [card_coe, ctx.line_card L₀])
 let eAlt : alternatingGroup L₀.1 ≃* A6 :=
   { toFun := fun σ => ⟨he6.permCongr σ.1, by
       rw [mem_alternatingGroup, sign_permCongr]
       exact mem_alternatingGroup.mp σ.2⟩
     invFun := fun τ => ⟨he6.symm.permCongr τ.1, by
       rw [mem_alternatingGroup, sign_permCongr]
       exact mem_alternatingGroup.mp τ.2⟩
     left_inv := fun σ => Subtype.ext (by ext x; simp [permCongr_apply])
     right_inv := fun τ => Subtype.ext (by ext x; simp [permCongr_apply])
     map_mul' := fun a b => Subtype.ext (by ext x; simp [permCongr_apply]) }
 rw [card_congr ((ctx.eH' L₀).trans eAlt).toEquiv, alt6_card]
lemma Ctx.K_eq_stab_H' (ctx : Ctx G) (L₀ : Lines ctx) {U : Omega ctx} (hU : U ∈ L₀.1) :
   ctx.K U = (stabilizer (ctx.H' L₀) U).map (ctx.H' L₀).subtype := by
 let _ : MulAction (ctx.H' L₀) (Omega ctx) := MulAction.compHom (Omega ctx) (ctx.H' L₀).subtype; let SU : Subgroup G := (stabilizer (ctx.H' L₀) U).map (ctx.H' L₀).subtype
 have hSU_le_N : SU ≤ normalizer (U.1 : Set G) := by
   rintro _ ⟨h, hh, rfl⟩; rw [← ctx.stab_eq_normalizer]; exact hh
 have he6 : L₀.1 ≃ Fin 6 := equivFinOfCardEq (by rw [card_coe, ctx.line_card L₀]); let e6' : L₀.1 ≃ Fin 6 := he6.trans (swap (he6 ⟨U, hU⟩) 0)
 have he6'_U : e6' ⟨U, hU⟩ = 0 := by simp [e6']
 let eAlt : alternatingGroup L₀.1 ≃* A6 :=
   { toFun := fun σ => ⟨e6'.permCongr σ.1, by
       rw [mem_alternatingGroup, sign_permCongr]
       exact mem_alternatingGroup.mp σ.2⟩
     invFun := fun τ => ⟨e6'.symm.permCongr τ.1, by
       rw [mem_alternatingGroup, sign_permCongr]
       exact mem_alternatingGroup.mp τ.2⟩
     left_inv := fun σ => Subtype.ext (by ext x; simp [permCongr_apply])
     right_inv := fun τ => Subtype.ext (by ext x; simp [permCongr_apply])
     map_mul' := fun a b => Subtype.ext (by ext x; simp [permCongr_apply]) }
 let eH6 : ctx.H' L₀ ≃* A6 := (ctx.eH' L₀).trans eAlt
 have hSU60 : Nat.card SU = 60 := by
   rw [card_congr (((stabilizer (ctx.H' L₀) U).equivMapOfInjective _ (ctx.H' L₀).subtype_injective).toEquiv.symm)]
   have hbij : Nat.card (stabilizer (ctx.H' L₀) U) = (univ.filter (fun g : A6 => g.1 0 = 0)).card := by
     rw [card_eq_fintype_card, Fintype.card_subtype]; refine card_bij (fun h _ => eH6 h) ?_ ?_ ?_
     · intro h hh
       simp only [mem_filter, mem_univ, true_and] at hh ⊢; have hfix : (ctx.eH' L₀ h).1 ⟨U, hU⟩ = ⟨U, hU⟩ := Subtype.ext hh; change e6' ((ctx.eH' L₀ h).1 (e6'.symm 0)) = 0
       have h0 : e6'.symm 0 = ⟨U, hU⟩ := by rw [← he6'_U]; exact e6'.symm_apply_apply _
       rw [h0, hfix, he6'_U]
     · intro a _ b _ h; exact eH6.injective h
     · intro g hg
       simp only [mem_filter, mem_univ, true_and] at hg; refine ⟨eH6.symm g, ?_, eH6.apply_symm_apply g⟩
       simp only [mem_filter, mem_univ, true_and]; change (eH6.symm g).1 • U = U; have h1 := ctx.eH'_apply L₀ (eH6.symm g) ⟨U, hU⟩; rw [← h1]
       have h2 : (ctx.eH' L₀ (eH6.symm g)) = eAlt.symm g := by
         change (ctx.eH' L₀ ((ctx.eH' L₀).symm (eAlt.symm g))) = eAlt.symm g; exact (ctx.eH' L₀).apply_symm_apply _
       rw [h2]; change (e6'.symm (g.1 (e6' ⟨U, hU⟩))).1 = U; rw [he6'_U, hg, ← he6'_U, e6'.symm_apply_apply]
   rw [hbij, alt6_point_stab_card_0]
 have hSU_le_C : SU ≤ centralizer (U.1 : Set G) := by
   have hCU_le_NU : centralizer (U.1 : Set G) ≤ normalizer (U.1 : Set G) :=
     centralizer_le_normalizer (U.1 : Set G)
   have hCU_norm : ((centralizer (U.1 : Set G)).subgroupOf (normalizer (U.1 : Set G))).Normal := by
     have hidx2 : ((centralizer (U.1 : Set G)).subgroupOf (normalizer (U.1 : Set G))).index = 2 := by
       have hm := ((centralizer (U.1 : Set G)).subgroupOf (normalizer (U.1 : Set G))).card_mul_index; rw [card_congr (subgroupOfEquivOfLe hCU_le_NU).toEquiv, ctx.card_cent U, ctx.card_norm U] at hm; omega
     exact normal_of_index_eq_two hidx2
   let M : Subgroup SU := (centralizer (U.1 : Set G)).subgroupOf SU
   let q : SU →* (normalizer (U.1 : Set G)) ⧸ ((centralizer (U.1 : Set G)).subgroupOf (normalizer (U.1 : Set G))) :=
     (mk' _).comp (inclusion hSU_le_N)
   have hQ2 : Nat.card ((normalizer (U.1 : Set G)) ⧸ ((centralizer (U.1 : Set G)).subgroupOf (normalizer (U.1 : Set G)))) = 2 := by
     have hm := ((centralizer (U.1 : Set G)).subgroupOf (normalizer (U.1 : Set G))).card_mul_index; change Nat.card _ * Nat.card _ = Nat.card _ at hm; rw [card_congr (subgroupOfEquivOfLe hCU_le_NU).toEquiv, ctx.card_cent U, ctx.card_norm U] at hm; omega
   have hker : q.ker = M := by
     ext x
     change (mk' _) (inclusion hSU_le_N x) = 1 ↔ x.1 ∈ centralizer (U.1 : Set G); change inclusion hSU_le_N x ∈ (mk' _).ker ↔ x.1 ∈ centralizer (U.1 : Set G); rw [ker_mk']; rfl
   have hodd_in_M : ∀ x : SU, (x ^ 3 = 1 ∨ x ^ 5 = 1) → x ∈ M := by
     intro x hx; rw [← hker, mem_ker]
     have hq2 : q x ^ 2 = 1 := by
       have := pow_card_eq_one (x := q x); rwa [← card_eq_fintype_card, hQ2] at this
     rcases hx with h3 | h5
     · have hq3 : q x ^ 3 = 1 := by rw [← map_pow, h3, map_one]
       exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num)
         (orderOf_dvd_of_pow_eq_one hq2) (orderOf_dvd_of_pow_eq_one hq3))
     · have hq5 : q x ^ 5 = 1 := by rw [← map_pow, h5, map_one]
       exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num)
         (orderOf_dvd_of_pow_eq_one hq2) (orderOf_dvd_of_pow_eq_one hq5))
   have hodd45 : (univ.filter (fun x : SU => x ^ 3 = 1 ∨ x ^ 5 = 1)).card = 45 := by
     rw [← alt6_point_stab_odd_order_card_0]; have hSU_le_H' : SU ≤ ctx.H' L₀ := map_subtype_le _; refine card_bij (fun x _ => eH6 ⟨x.1, hSU_le_H' x.2⟩) ?_ ?_ ?_
     · intro x hx
       simp only [mem_filter, mem_univ, true_and] at hx ⊢; obtain ⟨h, hh, hxh⟩ := x.2; have heq : (⟨x.1, hSU_le_H' x.2⟩ : ctx.H' L₀) = h := Subtype.ext hxh.symm; constructor
       · rw [heq]
         have hfix : (ctx.eH' L₀ h).1 ⟨U, hU⟩ = ⟨U, hU⟩ := Subtype.ext hh; change e6' ((ctx.eH' L₀ h).1 (e6'.symm 0)) = 0
         have h0 : e6'.symm 0 = ⟨U, hU⟩ := by rw [← he6'_U]; exact e6'.symm_apply_apply _
         rw [h0, hfix, he6'_U]
       · rcases hx with h3 | h5
         · left; rw [← map_pow]; convert map_one eH6; exact Subtype.ext (congrArg (fun y : SU => y.1) h3)
         · right; rw [← map_pow]; convert map_one eH6; exact Subtype.ext (congrArg (fun y : SU => y.1) h5)
     · intro a _ b _ hab
       exact Subtype.ext (congrArg (fun y : ctx.H' L₀ => y.1) (eH6.injective hab))
     · intro g hg
       simp only [mem_filter, mem_univ, true_and] at hg
       have hmemSU : (eH6.symm g).1 ∈ SU := ⟨eH6.symm g, by
         change (eH6.symm g).1 • U = U; rw [← ctx.eH'_apply L₀ (eH6.symm g) ⟨U, hU⟩]; have h2 : (ctx.eH' L₀ (eH6.symm g)) = eAlt.symm g := (ctx.eH' L₀).apply_symm_apply _; rw [h2]; change (e6'.symm (g.1 (e6' ⟨U, hU⟩))).1 = U
         rw [he6'_U, hg.1, ← he6'_U, e6'.symm_apply_apply], rfl⟩
       refine ⟨⟨(eH6.symm g).1, hmemSU⟩, ?_, ?_⟩
       · simp only [mem_filter, mem_univ, true_and]
         rcases hg.2 with h3 | h5
         · left; apply Subtype.ext
           have h1 : (eH6.symm g) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
           have h2 : ((eH6.symm g) ^ 3 : ctx.H' L₀).1 = 1 := congrArg Subtype.val h1; simpa using h2
         · right; apply Subtype.ext
           have h1 : (eH6.symm g) ^ 5 = 1 := by rw [← map_pow, h5, map_one]
           have h2 : ((eH6.symm g) ^ 5 : ctx.H' L₀).1 = 1 := congrArg Subtype.val h1; simpa using h2
       · exact eH6.apply_symm_apply g
   have hMge45 : 45 ≤ Nat.card M := by
     rw [card_eq_fintype_card, Fintype.card_subtype, ← hodd45]; exact card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ x, hodd_in_M x (mem_filter.mp hx).2⟩)
   have hMdvd60 : Nat.card M ∣ 60 := hSU60 ▸ card_subgroup_dvd_card M
   have hM60 : Nat.card M = 60 := by
     obtain ⟨k, hk⟩ := hMdvd60
     have hk_pos : 0 < k := by
       rcases eq_zero_or_pos k with rfl | hpos
       · simp at hk
       · exact hpos
     have hk_lt : k < 2 := by nlinarith
     have hk1 : k = 1 := by omega
     rw [hk1, mul_one] at hk; exact hk.symm
   have hMtop : M = ⊤ := eq_top_of_card_eq M (by rw [hM60, hSU60]); intro x hx
   have hm : (⟨x, hx⟩ : SU) ∈ M := by rw [hMtop]; trivial
   exact hm
 exact (ctx.K_uniq U SU hSU_le_C hSU60).symm
lemma Ctx.K_fixes_linesThrough (ctx : Ctx G) {U : Omega ctx} {k : G} (hk : k ∈ ctx.K U)
   {L : Lines ctx} (hUL : U ∈ L.1) : k • L = L := by
 have hkU : ∀ x : ctx.K U, x.1 • U = U := fun x => by
   rw [← mem_stabilizer_iff, ctx.stab_eq_normalizer]; exact centralizer_le_normalizer (U.1 : Set G) (ctx.K_le_cent U x.2)
 let φ : ctx.K U →* Perm (ctx.linesThrough U) :=
   { toFun := fun x =>
       { toFun := fun M => ⟨x.1 • M.1, mem_filter.mpr ⟨mem_univ _, by
           let g : G := x.1; let M0 : Lines ctx := M.1; have hgU : g • U = U := hkU x; have hUM0 : U ∈ M0.1 := (mem_filter.mp M.2).2; change U ∈ (g • M0).1
           rw [← hgU]; exact mem_image.mpr ⟨U, hUM0, rfl⟩⟩⟩
         invFun := fun M => ⟨x.1⁻¹ • M.1, mem_filter.mpr ⟨mem_univ _, by
           let g : G := x.1⁻¹; let M0 : Lines ctx := M.1
           have hgU : g • U = U := by
             calc x.1⁻¹ • U = x.1⁻¹ • (x.1 • U) := by rw [hkU x]
               _ = U := inv_smul_smul x.1 U
           have hUM0 : U ∈ M0.1 := (mem_filter.mp M.2).2; change U ∈ (g • M0).1
           rw [← hgU]; exact mem_image.mpr ⟨U, hUM0, rfl⟩⟩⟩
         left_inv := fun M => Subtype.ext (inv_smul_smul x.1 M.1)
         right_inv := fun M => Subtype.ext (smul_inv_smul x.1 M.1) }
     map_one' := by apply Equiv.ext; intro M; apply Subtype.ext; exact one_smul G M.1
     map_mul' := fun a b => by apply Equiv.ext; intro M; apply Subtype.ext; exact mul_smul a.1 b.1 M.1 }
 obtain ⟨e5⟩ := ctx.K_iso U; have : IsSimpleGroup (A5) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]); let ψ : A5 →* Perm (ctx.linesThrough U) := φ.comp e5.symm.toMonoidHom
 rcases (inferInstance : ψ.ker.Normal).eq_bot_or_eq_top with hbot | htop
 · exfalso
   have hinj : Injective ψ := (ker_eq_bot_iff _).mp hbot; have hle := card_le_card_of_injective ψ hinj; rw [card_alternatingGroup_5, card_perm, card_eq_fintype_card, card_coe, ctx.card_linesThrough U] at hle; norm_num at hle
 · have hker : φ ⟨k, hk⟩ = 1 := by
     have h1 : ψ (e5 ⟨k, hk⟩) = 1 := mem_ker.mp (htop ▸ mem_top _); simpa [ψ, e5.symm_apply_apply] using h1
   have hLmem : L ∈ ctx.linesThrough U := mem_filter.mpr ⟨mem_univ _, hUL⟩; have := congrArg (fun σ : Perm (ctx.linesThrough U) => (σ ⟨L, hLmem⟩).1) hker; exact this
lemma Ctx.H'_orbit_properties (ctx : Ctx G) (L₀ : Lines ctx) {U₀ : Omega ctx} (hU₀ : U₀ ∈ L₀.1)
   {L_start : Lines ctx} (hL_start : L_start ∈ (ctx.linesThrough U₀).erase L₀) :
   let 𝒞 : Finset (Lines ctx) := univ.filter (fun L : Lines ctx => ∃ h : ctx.H' L₀, h.1 • L_start = L)
   𝒞 ⊆ ctx.NadjL L₀ ∧ 𝒞.card = 6 ∧ (∀ U ∈ L₀.1, ∃! M : Lines ctx, M ∈ 𝒞 ∧ U ∈ M.1) ∧ (∀ M₁ ∈ 𝒞, ∀ M₂ ∈ 𝒞, M₁ ≠ M₂ → ctx.adjL M₁ M₂) := by
 have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; let 𝒞 : Finset (Lines ctx) := univ.filter (fun L : Lines ctx => ∃ h : ctx.H' L₀, h.1 • L_start = L); have hLs_ne : L_start ≠ L₀ := (mem_erase.mp hL_start).1; have hU0_Ls : U₀ ∈ L_start.1 := (mem_filter.mp (mem_erase.mp hL_start).2).2; have hH'_fix_L0 : ∀ h : ctx.H' L₀, h.1 • L₀ = L₀ := fun h => ctx.H'_le_stab L₀ h.2
 have hC_sub : 𝒞 ⊆ ctx.NadjL L₀ := by
   intro L hL; obtain ⟨h, rfl⟩ := (mem_filter.mp hL).2; rw [Ctx.NadjL, mem_filter]; refine ⟨mem_univ _, ?_⟩
   let hg : G := h.1; have hfixg : hg • L₀ = L₀ := hH'_fix_L0 h; change ctx.adjL L₀ (hg • L_start); rw [← hfixg, ctx.adjL_smul]; exact ⟨hLs_ne.symm, U₀, hU₀, hU0_Ls⟩
 have hH'_trans_L0 : ∀ U₁ ∈ L₀.1, ∀ U₂ ∈ L₀.1, ∃ h : ctx.H' L₀, h.1 • U₁ = U₂ := by
   intro U₁ h1 U₂ h2
   by_cases heq : U₁ = U₂
   · exact ⟨1, by rw [coe_one, one_smul, heq]⟩
   · have hrest : (L₀.1 \ {U₁, U₂}).card = 4 := by
       rw [card_sdiff, inter_eq_left.mpr (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption), ctx.line_card L₀, card_pair heq]
     obtain ⟨W, hW⟩ := Finset.card_pos.mp (by omega : 0 < (L₀.1 \ {U₁, U₂}).card); have hWL0 : W ∈ L₀.1 := (mem_sdiff.mp hW).1
     have hWne : W ≠ U₁ ∧ W ≠ U₂ := by
       have := (mem_sdiff.mp hW).2; simpa [mem_insert, mem_singleton] using this
     let p1 : L₀.1 := ⟨U₁, h1⟩; let p2 : L₀.1 := ⟨U₂, h2⟩; let p3 : L₀.1 := ⟨W, hWL0⟩; have hp12 : p1 ≠ p2 := fun h => heq (congrArg Subtype.val h); have hp23 : p2 ≠ p3 := fun h => hWne.2 (congrArg Subtype.val h).symm; have hp13 : p1 ≠ p3 := fun h => hWne.1 (congrArg Subtype.val h).symm; let σ : Perm L₀.1 := swap p1 p2 * swap p2 p3
     have hσ_even : σ ∈ alternatingGroup L₀.1 := by
       rw [mem_alternatingGroup, map_mul, sign_swap hp12, sign_swap hp23]; norm_num
     let h : ctx.H' L₀ := (ctx.eH' L₀).symm ⟨σ, hσ_even⟩; refine ⟨h, ?_⟩
     rw [← ctx.eH'_apply L₀ h p1, (ctx.eH' L₀).apply_symm_apply]; change (σ p1).1 = U₂; dsimp only [σ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hp12 hp13, swap_apply_left]
 have huniq : ∀ U ∈ L₀.1, ∃! M : Lines ctx, M ∈ 𝒞 ∧ U ∈ M.1 := by
   intro U hU; obtain ⟨h, hh⟩ := hH'_trans_L0 U₀ hU₀ U hU; refine ⟨h.1 • L_start, ⟨mem_filter.mpr ⟨mem_univ _, h, rfl⟩, hh ▸ mem_image.mpr ⟨U₀, hU0_Ls, rfl⟩⟩, ?_⟩
   rintro M ⟨hMC, hUM⟩; obtain ⟨h', rfl⟩ := (mem_filter.mp hMC).2
   have hh'U0_in_L0 : h'.1 • U₀ ∈ L₀.1 := by
     have : h'.1 • U₀ ∈ (h'.1 • L₀).1 := mem_image.mpr ⟨U₀, hU₀, rfl⟩; rwa [hH'_fix_L0 h'] at this
   have hh'U0_in_M : h'.1 • U₀ ∈ (h'.1 • L_start).1 := mem_image.mpr ⟨U₀, hU0_Ls, rfl⟩
   have hUeq : h'.1 • U₀ = U := by
     by_contra hne
     have heqL := ctx.line_unique hh'U0_in_M hUM hh'U0_in_L0 hU hne; exact hLs_ne (MulAction.injective h'.1 (heqL.trans (hH'_fix_L0 h').symm))
   have hstab : (h⁻¹ * h').1 ∈ ctx.K U₀ := by
     rw [ctx.K_eq_stab_H' L₀ hU₀]; refine ⟨h⁻¹ * h', ?_, rfl⟩
     change (h⁻¹ * h').1 • U₀ = U₀; change (h.1⁻¹ * h'.1) • U₀ = U₀; rw [mul_smul, hUeq, ← hh, inv_smul_smul]
   have hfix_Ls : (h⁻¹ * h').1 • L_start = L_start := ctx.K_fixes_linesThrough hstab hU0_Ls
   calc h'.1 • L_start = h.1 • ((h.1⁻¹ * h'.1) • L_start) := by rw [← mul_smul]; group
     _ = h.1 • L_start := by rw [show (h.1⁻¹ * h'.1) = (h⁻¹ * h').1 from rfl, hfix_Ls]
 have hC6 : 𝒞.card = 6 := by
   rw [← ctx.line_card L₀]; refine card_bij (fun M hM => Classical.choose ((mem_filter.mp (hC_sub hM)).2.2)) ?_ ?_ ?_
   · intro M hM
     exact (Classical.choose_spec ((mem_filter.mp (hC_sub hM)).2.2)).1
   · intro M₁ hM₁ M₂ hM₂ heq
     have h1 := Classical.choose_spec ((mem_filter.mp (hC_sub hM₁)).2.2); have h2 := Classical.choose_spec ((mem_filter.mp (hC_sub hM₂)).2.2); let U := Classical.choose ((mem_filter.mp (hC_sub hM₁)).2.2); have hUM1 : U ∈ M₁.1 := h1.2
     have hUM2 : U ∈ M₂.1 := by dsimp only [U]; rw [heq]; exact h2.2
     obtain ⟨W, _, hWuniq⟩ := huniq U h1.1; exact (hWuniq M₁ ⟨hM₁, hUM1⟩).trans (hWuniq M₂ ⟨hM₂, hUM2⟩).symm
   · intro U hU
     obtain ⟨M, ⟨hMC, hUM⟩, _⟩ := huniq U hU; refine ⟨M, hMC, ?_⟩
     have hspec := Classical.choose_spec ((mem_filter.mp (hC_sub hMC)).2.2); have hneL : M ≠ L₀ := (mem_filter.mp (hC_sub hMC)).2.1.symm; by_contra hne
     exact hneL (ctx.line_unique hspec.2 hUM hspec.1 hU hne)
 have hclique : ∀ M₁ ∈ 𝒞, ∀ M₂ ∈ 𝒞, M₁ ≠ M₂ → ctx.adjL M₁ M₂ := by
   intro M₁ hM₁ M₂ hM₂ hMne; obtain ⟨U₁, hU₁_L0, hU₁_M1⟩ := (mem_filter.mp (hC_sub hM₁)).2.2; obtain ⟨U₂, hU₂_L0, hU₂_M2⟩ := (mem_filter.mp (hC_sub hM₂)).2.2
   have hUne : U₁ ≠ U₂ := by
     intro heq; subst heq; obtain ⟨W, _, hWuniq⟩ := huniq U₁ hU₁_L0; exact hMne ((hWuniq M₁ ⟨hM₁, hU₁_M1⟩).trans (hWuniq M₂ ⟨hM₂, hU₂_M2⟩).symm)
   obtain ⟨A₀, B₀, hAB₀, hL₀eq⟩ := L₀.2; have hU12_adj : ctx.adj U₁ U₂ := (ctx.lineOf_eq_of_mem hAB₀ (hL₀eq ▸ hU₁_L0) (hL₀eq ▸ hU₂_L0) hUne).1
   have hL0_eq_line : L₀.1 = ctx.lineOf U₁ U₂ :=
     hL₀eq.trans (ctx.lineOf_eq_of_mem hAB₀ (hL₀eq ▸ hU₁_L0) (hL₀eq ▸ hU₂_L0) hUne).2.symm
   have hq := ctx.quad_facts hU12_adj; let Q := ctx.Q' U₁ U₂; have hQ4 : Q.card = 4 := hq.2.2.2.2.2.2.1; have hU1Q : U₁ ∈ Q := hq.2.2.2.2.2.2.2.1; have hU2Q : U₂ ∈ Q := hq.2.2.2.2.2.2.2.2.1
   have hremQ : ((Q.erase U₁).erase U₂).card = 2 := by
     rw [card_erase_of_mem (mem_erase.mpr ⟨hUne.symm, hU2Q⟩), card_erase_of_mem hU1Q, hQ4]
   obtain ⟨V₁, V₂, hV12ne, hremQ_eq⟩ := card_eq_two.mp hremQ
   have hV1in : V₁ ∈ Q ∧ V₁ ≠ U₁ ∧ V₁ ≠ U₂ := by
     have hm := hremQ_eq.symm ▸ mem_insert_self V₁ {V₂}; exact ⟨(mem_erase.mp (mem_erase.mp hm).2).2, (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
   have hV2in : V₂ ∈ Q ∧ V₂ ≠ U₁ ∧ V₂ ≠ U₂ := by
     have hm := hremQ_eq.symm ▸ mem_insert_of_mem (mem_singleton_self V₂); exact ⟨(mem_erase.mp (mem_erase.mp hm).2).2, (mem_erase.mp (mem_erase.mp hm).2).1, (mem_erase.mp hm).1⟩
   have hQ_list : ∀ W ∈ Q, W = U₁ ∨ W = U₂ ∨ W = V₁ ∨ W = V₂ := by
     intro W hW
     by_cases h1 : W = U₁; exact Or.inl h1
     by_cases h2 : W = U₂; exact Or.inr (Or.inl h2)
     have hm : W ∈ ({V₁, V₂} : Finset (Omega ctx)) :=
       hremQ_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hW⟩⟩
     simp only [mem_insert, mem_singleton] at hm; exact Or.inr (Or.inr hm)
   have hV_on_M1 : ∃ V V' : Omega ctx, ({V, V'} : Finset (Omega ctx)) = {V₁, V₂} ∧ V ∈ M₁.1 ∧ V ≠ V' ∧ V ∈ Q ∧ V' ∈ Q ∧ V ≠ U₁ ∧ V ≠ U₂ ∧ V' ≠ U₁ ∧ V' ≠ U₂ := by
     have hU1V1 : ctx.adj U₁ V₁ := (hq.2.2.2.2.2.2.2.2.2 U₁ hU1Q V₁ hV1in.1 hV1in.2.1.symm).1; have hU1V2 : ctx.adj U₁ V₂ := (hq.2.2.2.2.2.2.2.2.2 U₁ hU1Q V₂ hV2in.1 hV2in.2.1.symm).1; let LV1 : Lines ctx := ⟨ctx.lineOf U₁ V₁, U₁, V₁, hU1V1, rfl⟩; let LV2 : Lines ctx := ⟨ctx.lineOf U₁ V₂, U₁, V₂, hU1V2, rfl⟩
     have hLV1_ne_L0 : LV1 ≠ L₀ := fun heq => by
       have hmem : V₁ ∈ ctx.lineOf U₁ U₂ := by rw [← hL0_eq_line, ← heq]; simp [LV1, Ctx.lineOf]
       simp only [Ctx.lineOf, mem_union, mem_insert, mem_singleton, mem_sdiff] at hmem
       rcases hmem with (h | h) | ⟨_, hnotQ⟩
       · exact hV1in.2.1 h
       · exact hV1in.2.2 h
       · exact hnotQ hV1in.1
     have hLV2_ne_L0 : LV2 ≠ L₀ := fun heq => by
       have hmem : V₂ ∈ ctx.lineOf U₁ U₂ := by rw [← hL0_eq_line, ← heq]; simp [LV2, Ctx.lineOf]
       simp only [Ctx.lineOf, mem_union, mem_insert, mem_singleton, mem_sdiff] at hmem
       rcases hmem with (h | h) | ⟨_, hnotQ⟩
       · exact hV2in.2.1 h
       · exact hV2in.2.2 h
       · exact hnotQ hV2in.1
     have hLV12_ne : LV1 ≠ LV2 := fun heq => by
       have hmem : V₂ ∈ ctx.lineOf U₁ V₁ := by rw [show ctx.lineOf U₁ V₁ = LV1.1 from rfl, heq]; simp [LV2, Ctx.lineOf]
       simp only [Ctx.lineOf, mem_union, mem_insert, mem_singleton, mem_sdiff] at hmem
       rcases hmem with (h | h) | ⟨_, hnotQ⟩
       · exact hV2in.2.1 h
       · exact hV12ne h.symm
       · have hQeq := (hq.2.2.2.2.2.2.2.2.2 U₁ hU1Q V₁ hV1in.1 hV1in.2.1.symm).2.2.2.1
         exact hnotQ (hQeq.symm ▸ hV2in.1)
     have hsub2 : ({LV1, LV2} : Finset (Lines ctx)) ⊆ (ctx.linesThrough U₁).erase L₀ := by
       intro L hL; simp only [mem_insert, mem_singleton] at hL
       rcases hL with rfl | rfl
       · exact mem_erase.mpr ⟨hLV1_ne_L0, mem_filter.mpr ⟨mem_univ _, by simp [LV1, Ctx.lineOf]⟩⟩
       · exact mem_erase.mpr ⟨hLV2_ne_L0, mem_filter.mpr ⟨mem_univ _, by simp [LV2, Ctx.lineOf]⟩⟩
     have heq2 : ({LV1, LV2} : Finset (Lines ctx)) = (ctx.linesThrough U₁).erase L₀ :=
       eq_of_subset_of_card_le hsub2 (by
         have hL0mem : L₀ ∈ ctx.linesThrough U₁ := mem_filter.mpr ⟨mem_univ _, hU₁_L0⟩
         rw [card_pair hLV12_ne, card_erase_of_mem hL0mem, ctx.card_linesThrough U₁])
     have hM1_in : M₁ ∈ ({LV1, LV2} : Finset (Lines ctx)) := heq2.symm ▸ mem_erase.mpr
       ⟨(mem_filter.mp (hC_sub hM₁)).2.1.symm, mem_filter.mpr ⟨mem_univ _, hU₁_M1⟩⟩
     simp only [mem_insert, mem_singleton] at hM1_in
     rcases hM1_in with rfl | rfl
     · exact ⟨V₁, V₂, rfl, by simp [LV1, Ctx.lineOf], hV12ne, hV1in.1, hV2in.1, hV1in.2.1, hV1in.2.2, hV2in.2.1, hV2in.2.2⟩
     · exact ⟨V₂, V₁, pair_comm _ _, by simp [LV2, Ctx.lineOf], hV12ne.symm, hV2in.1, hV1in.1, hV2in.2.1, hV2in.2.2, hV1in.2.1, hV1in.2.2⟩
   obtain ⟨V, V', hVV'pair, hV_M1, hVV'ne, hVQ, hV'Q, hVU1, hVU2, hV'U1, hV'U2⟩ := hV_on_M1
   have hcard6 : Fintype.card L₀.1 = 6 := by rw [card_coe, ctx.line_card L₀]
   obtain ⟨τ, hτ1, hτ2, hτ_outer⟩ := alt6_double_trans_outer_on_A4 hcard6 ⟨U₁, hU₁_L0⟩ ⟨U₂, hU₂_L0⟩
     (fun h => hUne (congrArg Subtype.val h))
   let gH : ctx.H' L₀ := (ctx.eH' L₀).symm τ
   have hgU1 : gH.1 • U₁ = U₂ := by
     rw [← ctx.eH'_apply L₀ gH ⟨U₁, hU₁_L0⟩, (ctx.eH' L₀).apply_symm_apply]; exact congrArg Subtype.val hτ1
   have hgU2 : gH.1 • U₂ = U₁ := by
     rw [← ctx.eH'_apply L₀ gH ⟨U₂, hU₂_L0⟩, (ctx.eH' L₀).apply_symm_apply]; exact congrArg Subtype.val hτ2
   have hgM1 : gH.1 • M₁ = M₂ := by
     obtain ⟨h1, rfl⟩ := (mem_filter.mp hM₁).2
     have hmemC : gH.1 • (h1.1 • L_start) ∈ 𝒞 := mem_filter.mpr
       ⟨mem_univ _, gH * h1, by rw [coe_mul, mul_smul]⟩
     have hU2in : U₂ ∈ (gH.1 • (h1.1 • L_start)).1 := hgU1 ▸ mem_image.mpr ⟨U₁, hU₁_M1, rfl⟩; obtain ⟨W, _, hWuniq⟩ := huniq U₂ hU₂_L0; exact (hWuniq _ ⟨hmemC, hU2in⟩).trans (hWuniq M₂ ⟨hM₂, hU₂_M2⟩).symm
   have hgQ : gH.1 • V ∈ Q := by
     have h1 : gH.1 • V ∈ (ctx.Q' U₁ U₂).image (gH.1 • ·) := mem_image.mpr ⟨V, hVQ, rfl⟩; rw [ctx.Q'_smul, hgU1, hgU2] at h1; simpa [Q, Ctx.Q', sup_comm] using h1
   have hgV_cases : gH.1 • V = V ∨ gH.1 • V = V' := by
     have h1 : gH.1 • V ∈ ({V₁, V₂} : Finset (Omega ctx)) := by
       rcases hQ_list (gH.1 • V) hgQ with h | h | h | h
       · exact absurd (MulAction.injective gH.1 (h.trans hgU2.symm)) hVU2
       · exact absurd (MulAction.injective gH.1 (h.trans hgU1.symm)) hVU1
       · simp [h]
       · simp [h]
     rw [← hVV'pair, mem_insert, mem_singleton] at h1; exact h1
   rcases hgV_cases with hfixV | hswapV
   ·
     refine ⟨hMne, V, hV_M1, ?_⟩
     rw [← hgM1, ← hfixV]; exact mem_image.mpr ⟨V, hV_M1, rfl⟩
   ·
     exfalso
     have hgV' : gH.1 • V' = V := by
       have h1 : gH.1 • V' ∈ Q := by
         have h1' : gH.1 • V' ∈ (ctx.Q' U₁ U₂).image (gH.1 • ·) := mem_image.mpr ⟨V', hV'Q, rfl⟩; rw [ctx.Q'_smul, hgU1, hgU2] at h1'; simpa [Q, Ctx.Q', sup_comm] using h1'
       have h2 : gH.1 • V' ∈ ({V, V'} : Finset (Omega ctx)) := by
         rw [hVV'pair]
         rcases hQ_list (gH.1 • V') h1 with h | h | h | h
         · exact absurd (MulAction.injective gH.1 (h.trans hgU2.symm)) hV'U2
         · exact absurd (MulAction.injective gH.1 (h.trans hgU1.symm)) hV'U1
         · simp [h]
         · simp [h]
       simp only [mem_insert, mem_singleton] at h2
       rcases h2 with h | h
       · exact h
       · exfalso
         have hsq : gH.1 • (gH.1 • V) = V' := by rw [hswapV, h]
         exact hVV'ne (MulAction.injective gH.1 (hswapV.trans h.symm))
     obtain ⟨Z, hZmem⟩ := Finset.card_pos.mp (by rw [show (ctx.Ncomm U₁ ∩ ctx.Ncomm U₂).card = 4 from hU12_adj.2]; norm_num); have hZU1 : ctx.comm Z U₁ := ctx.comm_symm.mp ((ctx.mem_Ncomm U₁ Z).mp (mem_inter.mp hZmem).1); have hZU2 : ctx.comm Z U₂ := ctx.comm_symm.mp ((ctx.mem_Ncomm U₂ Z).mp (mem_inter.mp hZmem).2); obtain ⟨PU1, hPU1⟩ := (ctx.comm_iff_sylow3 Z U₁).mp hZU1; obtain ⟨PU2, hPU2⟩ := (ctx.comm_iff_sylow3 Z U₂).mp hZU2; let B : Subgroup G := U₁.1 ⊔ U₂.1; have hBleKZ : B ≤ ctx.K Z := sup_le (hPU1 ▸ map_subtype_le _) (hPU2 ▸ map_subtype_le _); obtain ⟨eZ⟩ := ctx.K_iso Z; let B5 : Subgroup (A5) := (B.subgroupOf (ctx.K Z)).map eZ.toMonoidHom
     have hB5_12 : Nat.card B5 = 12 := by
       rw [card_congr (((B.subgroupOf (ctx.K Z)).equivMapOfInjective _ eZ.injective).toEquiv.symm), card_congr (subgroupOfEquivOfLe hBleKZ).toEquiv]; exact hq.2.2.2.1
     obtain ⟨i5, hB5_eq, _⟩ := alt5_order12_eq_pointStab B5 hB5_12
     let eB : B ≃* alt5PointStab i5 :=
       (((subgroupOfEquivOfLe hBleKZ).symm).trans
         ((B.subgroupOf (ctx.K Z)).equivMapOfInjective _ eZ.injective)).trans
         (subgroupCongr hB5_eq)
     have hB3fac : (Nat.card B).factorization 3 = 1 := by
       rw [hq.2.2.2.1, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
       simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
     let mkSyl : ∀ W : Omega ctx, W ∈ Q → Sylow 3 B := fun W hW =>
       Sylow.ofCard (W.1.subgroupOf B) (by
         rw [card_congr (subgroupOfEquivOfLe (mem_filter.mp hW).2).toEquiv, ctx.card_elem W, hB3fac, pow_one])
     have hmk_inj : ∀ {W₁ W₂ : Omega ctx} (h1 : W₁ ∈ Q) (h2 : W₂ ∈ Q), sylowMap eB (mkSyl W₁ h1) = sylowMap eB (mkSyl W₂ h2) → W₁ = W₂ := by
       intro W₁ W₂ h1 h2 heq; have hPeq := (sylowEquiv eB).injective heq; apply Subtype.ext
       calc W₁.1 = (W₁.1.subgroupOf B).map B.subtype := (map_subgroupOf_eq_of_le (mem_filter.mp h1).2).symm
         _ = (W₂.1.subgroupOf B).map B.subtype := congrArg (Subgroup.map B.subtype) (congrArg (fun P : Sylow 3 B => (P : Subgroup B)) hPeq)
         _ = W₂.1 := map_subgroupOf_eq_of_le (mem_filter.mp h2).2
     obtain ⟨b5, hb1, hb2, hb3, hb4⟩ := alt5PointStab_double_trans i5
       (sylowMap eB (mkSyl U₁ hU1Q)) (sylowMap eB (mkSyl U₂ hU2Q))
       (sylowMap eB (mkSyl V hVQ)) (sylowMap eB (mkSyl V' hV'Q))
       (fun h => hUne (hmk_inj hU1Q hU2Q h))
       (fun h => hVU1 (hmk_inj hU1Q hVQ h).symm)
       (fun h => hV'U1 (hmk_inj hU1Q hV'Q h).symm)
       (fun h => hVU2 (hmk_inj hU2Q hVQ h).symm)
       (fun h => hV'U2 (hmk_inj hU2Q hV'Q h).symm)
       (fun h => hVV'ne (hmk_inj hVQ hV'Q h))
     let bB : B := eB.symm b5
     have hb_act : ∀ {W₁ W₂ : Omega ctx} (h1 : W₁ ∈ Q) (h2 : W₂ ∈ Q), b5 • sylowMap eB (mkSyl W₁ h1) = sylowMap eB (mkSyl W₂ h2) → bB.1 • W₁ = W₂ := by
       intro W₁ W₂ h1 h2 hact
       have hactB : bB • mkSyl W₁ h1 = mkSyl W₂ h2 := by
         apply (sylowEquiv eB).injective
         have hmap : sylowMap eB (bB • mkSyl W₁ h1) = b5 • sylowMap eB (mkSyl W₁ h1) := by
           apply Sylow.ext; ext y
           change (∃ x : B, (∃ u : B, u ∈ (mkSyl W₁ h1 : Subgroup B) ∧ bB * u * bB⁻¹ = x) ∧ eB x = y) ↔ ∃ v : alt5PointStab i5, (∃ u : B, u ∈ (mkSyl W₁ h1 : Subgroup B) ∧ eB u = v) ∧ b5 * v * b5⁻¹ = y; constructor
           · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
             exact ⟨eB u, ⟨u, hu, rfl⟩, by rw [map_mul, map_mul, map_inv, show eB bB = b5 from eB.apply_symm_apply b5]⟩
           · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
             exact ⟨bB * u * bB⁻¹, ⟨u, hu, rfl⟩, by rw [map_mul, map_mul, map_inv, show eB bB = b5 from eB.apply_symm_apply b5]⟩
         change sylowMap eB (bB • mkSyl W₁ h1) = sylowMap eB (mkSyl W₂ h2); rw [hmap, hact]
       apply Subtype.ext
       have hW1le : W₁.1 ≤ B := (mem_filter.mp h1).2; have hW2le : W₂.1 ≤ B := (mem_filter.mp h2).2; ext x
       simp only [ctx.smul_val, mem_map, coe_toMonoidHom, conj_apply]; constructor
       · rintro ⟨y, hy, rfl⟩
         have hmem : bB * ⟨y, hW1le hy⟩ * bB⁻¹ ∈ (mkSyl W₂ h2 : Subgroup B) :=
           hactB ▸ ⟨⟨y, hW1le hy⟩, hy, rfl⟩
         exact hmem
       · intro hx
         have hmem : ⟨x, hW2le hx⟩ ∈ ((bB • mkSyl W₁ h1 : Sylow 3 B) : Subgroup B) := hactB.symm ▸ hx; obtain ⟨u, hu, hux⟩ := hmem; exact ⟨u.1, hu, congrArg Subtype.val hux⟩
     let aG : G := bB.1⁻¹ * gH.1
     have ha_fix_Q : ∀ W ∈ Q, aG • W = W := by
       intro W hW; have hbU1 := hb_act hU1Q hU2Q hb1; have hbU2 := hb_act hU2Q hU1Q hb2; have hbV := hb_act hVQ hV'Q hb3; have hbV' := hb_act hV'Q hVQ hb4; dsimp only [aG]; rw [mul_smul]
       rcases hQ_list W hW with rfl | rfl | rfl | rfl
       · rw [hgU1, ← hbU1, inv_smul_smul]
       · rw [hgU2, ← hbU2, inv_smul_smul]
       · have hm : W ∈ ({V, V'} : Finset (Omega ctx)) := hVV'pair.symm ▸ mem_insert_self W {V₂}
         rcases mem_insert.mp hm with h1 | h2
         · rw [h1, hswapV, ← hbV, inv_smul_smul]
         · rw [mem_singleton.mp h2, hgV', ← hbV', inv_smul_smul]
       · have hm : W ∈ ({V, V'} : Finset (Omega ctx)) := hVV'pair.symm ▸ mem_insert_of_mem (mem_singleton_self W)
         rcases mem_insert.mp hm with h1 | h2
         · rw [h1, hswapV, ← hbV, inv_smul_smul]
         · rw [mem_singleton.mp h2, hgV', ← hbV', inv_smul_smul]
     have ha_norm_B : aG ∈ normalizer (B : Set G) := by
       rw [← conj_map_eq_self_iff]; dsimp only [B]; rw [Subgroup.map_sup]; change (aG • U₁).1 ⊔ (aG • U₂).1 = U₁.1 ⊔ U₂.1; rw [ha_fix_Q U₁ hU1Q, ha_fix_Q U₂ hU2Q]
     let φB : MulAut B :=
       { toFun := fun x => ⟨aG * x.1 * aG⁻¹, (ha_norm_B x.1).mp x.2⟩
         invFun := fun x => ⟨aG⁻¹ * x.1 * aG, by
           have := ((inv_mem ha_norm_B) x.1).mp x.2; simpa using this⟩
         left_inv := fun x => Subtype.ext (by group)
         right_inv := fun x => Subtype.ext (by group)
         map_mul' := fun x y => Subtype.ext (by change aG * (x.1 * y.1) * aG⁻¹ = (aG * x.1 * aG⁻¹) * (aG * y.1 * aG⁻¹); group) }
     let φ5 : MulAut (alt5PointStab i5) := (eB.symm.trans φB).trans eB
     have hφ5_fix : ∀ P : Sylow 3 (alt5PointStab i5), ∀ x ∈ (P : Subgroup (alt5PointStab i5)), φ5 x ∈ (P : Subgroup (alt5PointStab i5)) := by
       intro P x hx; let PB : Sylow 3 B := sylowMap eB.symm P
       let P5 : Sylow 3 (A5) := Sylow.ofCard ((P : Subgroup (alt5PointStab i5)).map (alt5PointStab i5).subtype) (by
         have hfac5 : (Nat.card (A5)).factorization 3 = 1 := by
           rw [card_alternatingGroup_5, show (60 : ℕ) = 3 * 20 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
           simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 20)]
         have hfac12 : (Nat.card (alt5PointStab i5)).factorization 3 = 1 := by
           rw [alt5PointStab_card i5, show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (by norm_num)]
           simp [factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
         rw [card_congr (((P : Subgroup _).equivMapOfInjective _ (alt5PointStab i5).subtype_injective).toEquiv.symm), P.card_eq_multiplicity, hfac12, hfac5])
       let PKZ : Sylow 3 (ctx.K Z) := sylowMap eZ.symm P5; let W : Omega ctx := ⟨(PKZ : Subgroup (ctx.K Z)).map (ctx.K Z).subtype, ctx.sylow3_K_mem_Omega Z PKZ⟩
       have heB_val : ∀ (v : alt5PointStab i5), ((eB.symm v : B) : G) = (eZ.symm v.1 : G) := by
         intro v
         have h1 : eZ ⟨((eB.symm v : B) : G), hBleKZ (eB.symm v).2⟩ = v.1 :=
           congrArg Subtype.val (eB.apply_symm_apply v)
         have h2 := congrArg eZ.symm h1; rw [eZ.symm_apply_apply] at h2; exact congrArg (fun x : ctx.K Z => x.1) h2
       have hW_eq_PB : W.1 = (PB : Subgroup B).map B.subtype := by
         ext y
         constructor
         · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
           exact ⟨eB.symm v, ⟨v, hv, rfl⟩, heB_val v⟩
         · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
           exact ⟨eZ.symm v.1, ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩, (heB_val v).symm⟩
       have hWQ : W ∈ Q := mem_filter.mpr ⟨mem_univ _, hW_eq_PB ▸ map_subtype_le _⟩; have ha_W : aG • W = W := ha_fix_Q W hWQ; have hxB : eB.symm x ∈ (PB : Subgroup B) := ⟨x, hx, rfl⟩; have hxW : (eB.symm x).1 ∈ W.1 := hW_eq_PB ▸ ⟨eB.symm x, hxB, rfl⟩
       have haxW : (φB (eB.symm x)).1 ∈ W.1 := by
         rw [← ha_W, ctx.smul_val]; exact ⟨(eB.symm x).1, hxW, rfl⟩
       rw [hW_eq_PB] at haxW; obtain ⟨u, hu, hux⟩ := haxW; have hueq : φB (eB.symm x) = u := Subtype.ext hux.symm; obtain ⟨v, hv, hvu⟩ := hu
       have hfin : φ5 x = v := by
         dsimp only [φ5]; change eB (φB (eB.symm x)) = v; rw [hueq, ← hvu]; exact eB.apply_symm_apply v
       rwa [hfin]
     have hφ5_1 : φ5 = 1 := alt5PointStab_aut_fix_all_sylow3 i5 φ5 hφ5_fix
     have ha_in_A : aG ∈ ctx.K U₁ ⊓ ctx.K U₂ := by
       rw [← hq.2.2.2.2.2.1]; intro b hb
       have h1 : φ5 (eB ⟨b, hb⟩) = eB ⟨b, hb⟩ := by rw [hφ5_1]; rfl
       have h2 : φB ⟨b, hb⟩ = ⟨b, hb⟩ := by
         have := congrArg eB.symm h1; simpa [φ5, eB.symm_apply_apply] using this
       have h3 : aG * b * aG⁻¹ = b := congrArg Subtype.val h2
       calc b * aG = (aG * b * aG⁻¹) * aG := by rw [h3]
         _ = aG * b := by group
     have ha_in_H' : aG ∈ ctx.H' L₀ := by
       have h1 : aG ∈ ctx.K U₁ := ha_in_A.1; rw [ctx.K_eq_stab_H' L₀ hU₁_L0] at h1; obtain ⟨h, _, hha⟩ := h1; exact hha ▸ h.2
     let aH : ctx.H' L₀ := ⟨aG, ha_in_H'⟩; have ha_U1 : (ctx.eH' L₀ aH).1 ⟨U₁, hU₁_L0⟩ = ⟨U₁, hU₁_L0⟩ := Subtype.ext (ha_fix_Q U₁ hU1Q); have ha_U2 : (ctx.eH' L₀ aH).1 ⟨U₂, hU₂_L0⟩ = ⟨U₂, hU₂_L0⟩ := Subtype.ext (ha_fix_Q U₂ hU2Q); apply hτ_outer
     refine ⟨ctx.eH' L₀ aH, ha_U1, ha_U2, fun x hx1 hx2 => ?_⟩
     let xH : ctx.H' L₀ := (ctx.eH' L₀).symm x
     have hx_in_A : xH.1 ∈ ctx.K U₁ ⊓ ctx.K U₂ := by
       constructor
       · rw [ctx.K_eq_stab_H' L₀ hU₁_L0]; refine ⟨xH, ?_, rfl⟩
         change xH.1 • U₁ = U₁; rw [← ctx.eH'_apply L₀ xH ⟨U₁, hU₁_L0⟩, (ctx.eH' L₀).apply_symm_apply]; exact congrArg Subtype.val hx1
       · rw [ctx.K_eq_stab_H' L₀ hU₂_L0]; refine ⟨xH, ?_, rfl⟩
         change xH.1 • U₂ = U₂; rw [← ctx.eH'_apply L₀ xH ⟨U₂, hU₂_L0⟩, (ctx.eH' L₀).apply_symm_apply]; exact congrArg Subtype.val hx2
     have hconjG : gH.1 * xH.1 * gH.1⁻¹ = aH.1 * xH.1 * aH.1⁻¹ := by
       have hg_eq : gH.1 = bB.1 * aG := by dsimp only [aG]; group
       have haxa_in_A : aG * xH.1 * aG⁻¹ ∈ ctx.K U₁ ⊓ ctx.K U₂ :=
         mul_mem (mul_mem ha_in_A hx_in_A) (inv_mem ha_in_A)
       have hbC : bB.1 ∈ centralizer ((ctx.K U₁ ⊓ ctx.K U₂ : Subgroup G) : Set G) := by
         rw [← hq.2.2.1]; exact bB.2
       have hb_comm : (aG * xH.1 * aG⁻¹) * bB.1 = bB.1 * (aG * xH.1 * aG⁻¹) :=
         hbC _ haxa_in_A
       change gH.1 * xH.1 * gH.1⁻¹ = aG * xH.1 * aG⁻¹; rw [hg_eq]
       calc bB.1 * aG * xH.1 * (bB.1 * aG)⁻¹
           = bB.1 * (aG * xH.1 * aG⁻¹) * bB.1⁻¹ := by group
         _ = (aG * xH.1 * aG⁻¹) * bB.1 * bB.1⁻¹ := by rw [← hb_comm]
         _ = aG * xH.1 * aG⁻¹ := by group
     have hconjH : gH * xH * gH⁻¹ = aH * xH * aH⁻¹ := Subtype.ext hconjG; have hmap := congrArg (ctx.eH' L₀) hconjH; simpa [gH, xH, map_mul, map_inv, (ctx.eH' L₀).apply_symm_apply] using hmap
 exact ⟨hC_sub, hC6, huniq, hclique⟩
def Ctx.isClique7 (ctx : Ctx G) (P : Finset (Lines ctx)) : Prop :=
 P.card = 7 ∧ ∀ L₁ ∈ P, ∀ L₂ ∈ P, L₁ ≠ L₂ → ctx.adjL L₁ L₂
abbrev Cliques7 (ctx : Ctx G) : Type _ :=
 { P : Finset (Lines ctx) // ctx.isClique7 P }
noncomputable instance instFintypeCliques7 (ctx : Ctx G) : Fintype (Cliques7 ctx) :=
 Subtype.fintype _
noncomputable instance instMulActionCliques7 (ctx : Ctx G) : MulAction G (Cliques7 ctx) where
 smul g P := ⟨P.1.image (g • ·), ⟨by
   rw [card_image_of_injective _ (MulAction.injective g)]; exact P.2.1, fun L₁ h1 L₂ h2 hne => by
     obtain ⟨M₁, hM₁, rfl⟩ := mem_image.mp h1; obtain ⟨M₂, hM₂, rfl⟩ := mem_image.mp h2
     exact (ctx.adjL_smul g M₁ M₂).mpr (P.2.2 M₁ hM₁ M₂ hM₂ (fun h => hne (by rw [h])))⟩⟩
 one_smul P := Subtype.ext (by
   change P.1.image ((1 : G) • ·) = P.1
   ext L; simp only [mem_image, one_smul, exists_eq_right])
 mul_smul g h P := Subtype.ext (by
   change P.1.image ((g * h) • ·) = (P.1.image (h • ·)).image (g • ·); ext L; simp only [mem_image]
   constructor
   · rintro ⟨M, hM, rfl⟩; exact ⟨h • M, ⟨M, hM, rfl⟩, (mul_smul g h M).symm⟩
   · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨M, hM, mul_smul g h M⟩)
lemma dvd_card_of_closed_blocks {α : Type*} [Fintype α] [DecidableEq α]
   (B : α → Finset α) (d : ℕ) (S : Finset α)
   (hself : ∀ x, x ∈ B x)
   (hcard : ∀ x, (B x).card = d)
   (hclosed : ∀ x y, y ∈ B x → B y = B x)
   (hS : ∀ x ∈ S, B x ⊆ S) :
   d ∣ S.card := by
 induction hn : S.card using strong_induction_on generalizing S with
 | _ n ih =>
   by_cases hE : S = ∅
   · rw [← hn, hE]; simp
   · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hE
     have hBx_sub : B x ⊆ S := hS x hx; have hpos : 0 < (B x).card := Finset.card_pos.mpr ⟨x, hself x⟩; have hsplit : (S \ B x).card + (B x).card = S.card := card_sdiff_add_card_eq_card hBx_sub
     have hlt : (S \ B x).card < n := by omega
     have hS' : ∀ y ∈ S \ B x, B y ⊆ S \ B x := by
       intro y hy z hz; rw [mem_sdiff] at hy ⊢; refine ⟨hS y hy.1 hz, fun hzB => hy.2 ?_⟩
       have h1 : B z = B x := hclosed x z hzB; have h2 : B z = B y := hclosed y z hz; rw [← h1, h2]; exact hself y
     have hd1 : d ∣ (S \ B x).card := ih (S \ B x).card hlt (S \ B x) hS' rfl; rw [← hn, ← hsplit, hcard x]; exact dvd_add hd1 dvd_rfl
lemma Ctx.cliques7_through_L0 (ctx : Ctx G) (L₀ : Lines ctx) :
   (univ.filter (fun P : Cliques7 ctx => L₀ ∈ P.1)).card = 2 := by
 obtain ⟨U₀, hU₀⟩ := Finset.card_pos.mp (by rw [ctx.line_card L₀]; norm_num)
 have h2lines : ((ctx.linesThrough U₀).erase L₀).card = 2 := by
   have hL0mem : L₀ ∈ ctx.linesThrough U₀ := mem_filter.mpr ⟨mem_univ _, hU₀⟩; rw [card_erase_of_mem hL0mem, ctx.card_linesThrough U₀]
 obtain ⟨L₁, L₂, hL12ne, hpair_eq⟩ := card_eq_two.mp h2lines; have hL1in : L₁ ∈ (ctx.linesThrough U₀).erase L₀ := hpair_eq.symm ▸ mem_insert_self L₁ {L₂}; have hL2in : L₂ ∈ (ctx.linesThrough U₀).erase L₀ := hpair_eq.symm ▸ mem_insert_of_mem (mem_singleton_self L₂); let C1 : Finset (Lines ctx) := univ.filter (fun L : Lines ctx => ∃ h : ctx.H' L₀, h.1 • L₁ = L); let C2 : Finset (Lines ctx) := univ.filter (fun L : Lines ctx => ∃ h : ctx.H' L₀, h.1 • L₂ = L); obtain ⟨hC1_sub, hC1_6, hC1_uniq, hC1_clq⟩ := ctx.H'_orbit_properties L₀ hU₀ hL1in; obtain ⟨hC2_sub, hC2_6, hC2_uniq, hC2_clq⟩ := ctx.H'_orbit_properties L₀ hU₀ hL2in; have hL1_in_C1 : L₁ ∈ C1 := mem_filter.mpr ⟨mem_univ _, 1, one_smul G L₁⟩; have hL2_in_C2 : L₂ ∈ C2 := mem_filter.mpr ⟨mem_univ _, 1, one_smul G L₂⟩
 have hdisj12 : Disjoint C1 C2 := by
   rw [disjoint_left]; intro M hM1 hM2; obtain ⟨h1, rfl⟩ := (mem_filter.mp hM1).2; obtain ⟨h2, hh2⟩ := (mem_filter.mp hM2).2
   have hL2_in_C1 : L₂ ∈ C1 := mem_filter.mpr ⟨mem_univ _, h2⁻¹ * h1, by
     rw [coe_mul, coe_inv, mul_smul, ← hh2, inv_smul_smul]⟩
   have hU0_L1 : U₀ ∈ L₁.1 := (mem_filter.mp (mem_erase.mp hL1in).2).2; have hU0_L2 : U₀ ∈ L₂.1 := (mem_filter.mp (mem_erase.mp hL2in).2).2; obtain ⟨W, _, hWuniq⟩ := hC1_uniq U₀ hU₀; exact hL12ne ((hWuniq L₁ ⟨hL1_in_C1, hU0_L1⟩).trans (hWuniq L₂ ⟨hL2_in_C1, hU0_L2⟩).symm)
 have hunion12 : C1 ∪ C2 = ctx.NadjL L₀ :=
   eq_of_subset_of_card_le (union_subset hC1_sub hC2_sub) (by
     rw [card_union_of_disjoint hdisj12, hC1_6, hC2_6, ctx.card_NadjL L₀])
 have hno_cross : ∀ M₁ ∈ C1, ∀ M₂ ∈ C2, ∀ U₁ ∈ L₀.1, ∀ U₂ ∈ L₀.1, U₁ ∈ M₁.1 → U₂ ∈ M₂.1 → U₁ ≠ U₂ → ¬ ctx.adjL M₁ M₂ := by
   intro M₁ hM₁ M₂ hM₂ U₁ hU₁_L0 U₂ hU₂_L0 hU₁_M1 hU₂_M2 hU12ne hadj12; let B : Lines ctx → Finset (Lines ctx) := fun L => insert L (ctx.NadjL L)
   have hside_sub : ∀ (CA CB : Finset (Lines ctx)) (LA LB MA MB : Lines ctx) (UA UB : Omega ctx), CA = univ.filter (fun L : Lines ctx => ∃ h : ctx.H' L₀, h.1 • LA = L) → CB = univ.filter (fun L : Lines ctx => ∃ h : ctx.H' L₀, h.1 • LB = L) → CA ⊆ ctx.NadjL L₀ → CB ⊆ ctx.NadjL L₀ → Disjoint CA CB → CA ∪ CB = ctx.NadjL L₀ → (∀ U ∈ L₀.1, ∃! M : Lines ctx, M ∈ CB ∧ U ∈ M.1) → (∀ X ∈ CA, ∀ Y ∈ CA, X ≠ Y → ctx.adjL X Y) → MA ∈ CA → MB ∈ CB → UA ∈ L₀.1 → UB ∈ L₀.1 → UA ∈ MA.1 → UB ∈ MB.1 → UA ≠ UB → ctx.adjL MA MB → ctx.NadjL MA ⊆ B L₀ := by
     intro CA CB LA LB MA MB UA UB hCA hCB hCA_sub hCB_sub hdisjAB hunionAB hCB_uniq hCA_clq
       hMA hMB hUA_L0 hUB_L0 hUA_MA hUB_MB hUAB hadjAB
     have hKUA_trans : ∀ U' ∈ L₀.1, U' ≠ UA → ∃ k : ctx.H' L₀, k.1 ∈ ctx.K UA ∧ k.1 • UB = U' := by
       intro U' hU'_L0 hU'ne
       by_cases hU'B : U' = UB
       · exact ⟨1, one_mem _, by rw [coe_one, one_smul, hU'B]⟩
       · have hrest : (L₀.1 \ {UA, UB, U'}).card = 3 := by
           have h3 : ({UA, UB, U'} : Finset (Omega ctx)).card = 3 := by
             rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
             · simp [Ne.symm hU'B]
             · simp [hUAB, hU'ne.symm]
           rw [card_sdiff, inter_eq_left.mpr (by
             intro x hx; simp only [mem_insert, mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption), ctx.line_card L₀, h3]
         obtain ⟨W, hW⟩ := Finset.card_pos.mp (by omega : 0 < (L₀.1 \ {UA, UB, U'}).card); have hWL0 : W ∈ L₀.1 := (mem_sdiff.mp hW).1
         have hWne : W ≠ UA ∧ W ≠ UB ∧ W ≠ U' := by
           have := (mem_sdiff.mp hW).2; simpa [mem_insert, mem_singleton] using this
         let p1 : L₀.1 := ⟨UA, hUA_L0⟩; let p2 : L₀.1 := ⟨UB, hUB_L0⟩; let p3 : L₀.1 := ⟨U', hU'_L0⟩; let p4 : L₀.1 := ⟨W, hWL0⟩; have hp23 : p2 ≠ p3 := fun h => hU'B (congrArg Subtype.val h).symm; have hp34 : p3 ≠ p4 := fun h => hWne.2.2 (congrArg Subtype.val h).symm; have hp12 : p1 ≠ p2 := fun h => hUAB (congrArg Subtype.val h); have hp13 : p1 ≠ p3 := fun h => hU'ne (congrArg Subtype.val h).symm; have hp14 : p1 ≠ p4 := fun h => hWne.1 (congrArg Subtype.val h).symm; have hp24 : p2 ≠ p4 := fun h => hWne.2.1 (congrArg Subtype.val h).symm; let σ : Perm L₀.1 := swap p2 p3 * swap p3 p4
         have hσ_even : σ ∈ alternatingGroup L₀.1 := by
           rw [mem_alternatingGroup, map_mul, sign_swap hp23, sign_swap hp34]; norm_num
         let k : ctx.H' L₀ := (ctx.eH' L₀).symm ⟨σ, hσ_even⟩; refine ⟨k, ?_, ?_⟩
         · rw [ctx.K_eq_stab_H' L₀ hUA_L0]; refine ⟨k, ?_, rfl⟩
           change k.1 • UA = UA; rw [← ctx.eH'_apply L₀ k p1, (ctx.eH' L₀).apply_symm_apply]; change (σ p1).1 = UA; dsimp only [σ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hp13 hp14, swap_apply_of_ne_of_ne hp12 hp13]
         · rw [← ctx.eH'_apply L₀ k p2, (ctx.eH' L₀).apply_symm_apply]
           change (σ p2).1 = U'; dsimp only [σ]; rw [Perm.mul_apply, swap_apply_of_ne_of_ne hp23 hp24, swap_apply_left]
     have hMA_all_CB : ∀ M ∈ CB, ctx.adjL MA M := by
       intro M hM; obtain ⟨U', hU'_L0, hU'_M⟩ := (mem_filter.mp (hCB_sub hM)).2.2
       by_cases hU'A : U' = UA
       · exact ⟨fun h => disjoint_left.mp hdisjAB hMA (h ▸ hM), UA, hUA_MA, hU'A ▸ hU'_M⟩
       · obtain ⟨k, hkK, hkUB⟩ := hKUA_trans U' hU'_L0 hU'A
         have hkMA : k.1 • MA = MA := ctx.K_fixes_linesThrough hkK hUA_MA
         have hkMB : k.1 • MB = M := by
           rw [hCB] at hMB; obtain ⟨h2, rfl⟩ := (mem_filter.mp hMB).2
           have hmemCB : k.1 • (h2.1 • LB) ∈ CB := by
             rw [hCB]; exact mem_filter.mpr ⟨mem_univ _, k * h2, by rw [coe_mul, mul_smul]⟩
           have hU'in : U' ∈ (k.1 • (h2.1 • LB)).1 := hkUB ▸ mem_image.mpr ⟨UB, hUB_MB, rfl⟩; obtain ⟨W, _, hWuniq⟩ := hCB_uniq U' hU'_L0; exact (hWuniq _ ⟨hmemCB, hU'in⟩).trans (hWuniq M ⟨hM, hU'_M⟩).symm
         rw [← hkMA, ← hkMB, ctx.adjL_smul]; exact hadjAB
     have hrev : (B L₀).erase MA ⊆ ctx.NadjL MA := by
       intro M hM; obtain ⟨hMne, hMin⟩ := mem_erase.mp hM; rw [Ctx.NadjL, mem_filter]; refine ⟨mem_univ _, ?_⟩; rw [mem_insert] at hMin
       rcases hMin with rfl | hMnadj
       · exact ctx.adjL_symm.mp (mem_filter.mp (hCA_sub hMA)).2
       · rw [← hunionAB, mem_union] at hMnadj
         rcases hMnadj with h1 | h2
         · exact hCA_clq MA hMA M h1 hMne.symm
         · exact hMA_all_CB M h2
     have hcard_er : ((B L₀).erase MA).card = 12 := by
       have hMAin : MA ∈ B L₀ := mem_insert_of_mem (hCA_sub hMA); have hL0not : L₀ ∉ ctx.NadjL L₀ := fun h => (mem_filter.mp h).2.1 rfl; rw [card_erase_of_mem hMAin, card_insert_of_notMem hL0not, ctx.card_NadjL L₀]
     have heq := eq_of_subset_of_card_le hrev (by rw [hcard_er, ctx.card_NadjL MA]); rw [← heq]; exact erase_subset MA (B L₀)
   have hM1_sub_BL0 : ctx.NadjL M₁ ⊆ B L₀ :=
     hside_sub C1 C2 L₁ L₂ M₁ M₂ U₁ U₂ rfl rfl hC1_sub hC2_sub hdisj12 hunion12 hC2_uniq hC1_clq
       hM₁ hM₂ hU₁_L0 hU₂_L0 hU₁_M1 hU₂_M2 hU12ne hadj12
   have hM2_sub_BL0 : ctx.NadjL M₂ ⊆ B L₀ :=
     hside_sub C2 C1 L₂ L₁ M₂ M₁ U₂ U₁ rfl rfl hC2_sub hC1_sub hdisj12.symm (by rw [union_comm]; exact hunion12)
       hC1_uniq hC2_clq hM₂ hM₁ hU₂_L0 hU₁_L0 hU₂_M2 hU₁_M1 hU12ne.symm (ctx.adjL_symm.mp hadj12)
   have hBL0_closed : ∀ M ∈ B L₀, B M = B L₀ := by
     have hH'_B : ∀ h : ctx.H' L₀, ∀ L ∈ B L₀, h.1 • L ∈ B L₀ := by
       intro h L hL; have hfix : h.1 • L₀ = L₀ := ctx.H'_le_stab L₀ h.2; rw [mem_insert] at hL ⊢
       rcases hL with rfl | hLn
       · exact Or.inl hfix
       · right; rw [Ctx.NadjL, mem_filter] at hLn ⊢
         refine ⟨mem_univ _, ?_⟩
         let hg : G := h.1; have hfixg : hg • L₀ = L₀ := hfix; change ctx.adjL L₀ (hg • L); rw [← hfixg, ctx.adjL_smul]; exact hLn.2
     have hC_closed : ∀ (L_s M₀ : Lines ctx), (∃ h : ctx.H' L₀, h.1 • L_s = M₀) → ctx.NadjL M₀ ⊆ B L₀ → ∀ M, (∃ h : ctx.H' L₀, h.1 • L_s = M) → ctx.NadjL M ⊆ B L₀ := by
       rintro L_s M₀ ⟨h1, rfl⟩ hsub M ⟨h2, rfl⟩ N hN; let h : ctx.H' L₀ := h2 * h1⁻¹
       have hN' : h.1⁻¹ • N ∈ ctx.NadjL (h1.1 • L_s) := by
         rw [Ctx.NadjL, mem_filter] at hN ⊢; refine ⟨mem_univ _, ?_⟩
         have heq : h.1 • (h1.1 • L_s) = h2.1 • L_s := by
           dsimp only [h]; rw [coe_mul, coe_inv, mul_smul, inv_smul_smul]
         have := (ctx.adjL_smul h.1⁻¹ (h2.1 • L_s) N).mpr hN.2; rwa [← heq, inv_smul_smul] at this
       have h1' := hH'_B h (h.1⁻¹ • N) (hsub hN'); rwa [smul_inv_smul] at h1'
     have hC1_closed : ∀ M ∈ C1, ctx.NadjL M ⊆ B L₀ := fun M hM =>
       hC_closed L₁ M₁ (mem_filter.mp hM₁).2 hM1_sub_BL0 M (mem_filter.mp hM).2
     have hC2_closed : ∀ M ∈ C2, ctx.NadjL M ⊆ B L₀ := fun M hM =>
       hC_closed L₂ M₂ (mem_filter.mp hM₂).2 hM2_sub_BL0 M (mem_filter.mp hM).2
     intro M hM
     have hBcard : ∀ L : Lines ctx, (B L).card = 13 := fun L => by
       rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.1 rfl), ctx.card_NadjL L]
     apply eq_of_subset_of_card_le _ (by rw [hBcard M, hBcard L₀])
     rw [mem_insert] at hM
     rcases hM with rfl | hMn
     · exact Finset.Subset.rfl
     · rw [← hunion12, mem_union] at hMn
       have hsub_nadj : ctx.NadjL M ⊆ B L₀ := by
         rcases hMn with h1 | h2
         · exact hC1_closed M h1
         · exact hC2_closed M h2
       exact Finset.insert_subset (mem_insert_of_mem (hunion12 ▸ mem_union.mpr hMn)) hsub_nadj
   have hB_smul : ∀ (g : G) (L : Lines ctx), (B L).image (g • ·) = B (g • L) := by
     intro g L; ext M; simp only [B, mem_image, mem_insert, Ctx.NadjL, mem_filter, mem_univ, true_and]; constructor
     · rintro ⟨N, rfl | hLN, rfl⟩
       · exact Or.inl rfl
       · exact Or.inr ((ctx.adjL_smul g L N).mpr hLN)
     · rintro (rfl | hgM)
       · exact ⟨L, Or.inl rfl, rfl⟩
       · exact ⟨g⁻¹ • M, Or.inr (by simpa [inv_smul_smul] using (ctx.adjL_smul g⁻¹ (g • L) M).mpr hgM), smul_inv_smul g M⟩
   have h13dvd28 : 13 ∣ (univ : Finset (Lines ctx)).card :=
     dvd_card_of_closed_blocks B 13 univ
       (fun L => mem_insert_self L _)
       (fun L => by rw [card_insert_of_notMem (fun h => (mem_filter.mp h).2.1 rfl), ctx.card_NadjL L])
       (fun L M hM => by
         obtain ⟨g, rfl⟩ := ctx.Lines_trans L₀ L
         have hM0 : g⁻¹ • M ∈ B L₀ := by
           rw [← hB_smul g L₀, mem_image] at hM; obtain ⟨N, hN, hNM⟩ := hM; rwa [← hNM, inv_smul_smul]
         calc B M = B (g • (g⁻¹ • M)) := by rw [smul_inv_smul]
           _ = (B (g⁻¹ • M)).image (g • ·) := (hB_smul g _).symm
           _ = (B L₀).image (g • ·) := by rw [hBL0_closed _ hM0]
           _ = B (g • L₀) := hB_smul g L₀)
       (fun _ _ => subset_univ _)
   rw [card_univ, ctx.card_Lines] at h13dvd28; norm_num at h13dvd28
 have hL0_not_C1 : L₀ ∉ C1 := fun h => (mem_filter.mp (hC1_sub h)).2.1 rfl; have hL0_not_C2 : L₀ ∉ C2 := fun h => (mem_filter.mp (hC2_sub h)).2.1 rfl
 let P₁ : Cliques7 ctx := ⟨insert L₀ C1, ⟨by rw [card_insert_of_notMem hL0_not_C1, hC1_6], fun A hA B hB hne => by
   rw [mem_insert] at hA hB
   rcases hA with rfl | hA <;> rcases hB with rfl | hB
   · exact absurd rfl hne
   · exact (mem_filter.mp (hC1_sub hB)).2
   · exact ctx.adjL_symm.mp (mem_filter.mp (hC1_sub hA)).2
   · exact hC1_clq A hA B hB hne⟩⟩
 let P₂ : Cliques7 ctx := ⟨insert L₀ C2, ⟨by rw [card_insert_of_notMem hL0_not_C2, hC2_6], fun A hA B hB hne => by
   rw [mem_insert] at hA hB
   rcases hA with rfl | hA <;> rcases hB with rfl | hB
   · exact absurd rfl hne
   · exact (mem_filter.mp (hC2_sub hB)).2
   · exact ctx.adjL_symm.mp (mem_filter.mp (hC2_sub hA)).2
   · exact hC2_clq A hA B hB hne⟩⟩
 have hP12ne : P₁ ≠ P₂ := fun heq => by
   have hL1inP2 : L₁ ∈ P₂.1 := (congrArg Subtype.val heq) ▸ mem_insert_of_mem hL1_in_C1; rw [mem_insert] at hL1inP2
   rcases hL1inP2 with h | h
   · exact (mem_erase.mp hL1in).1 h
   · exact disjoint_left.mp hdisj12 hL1_in_C1 h
 have hset_eq : univ.filter (fun P : Cliques7 ctx => L₀ ∈ P.1) = {P₁, P₂} := by
   ext P
   simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
   · intro hL0P
     have her6 : (P.1.erase L₀).card = 6 := by rw [card_erase_of_mem hL0P, P.2.1]
     have her_sub : P.1.erase L₀ ⊆ C1 ∪ C2 := by
       intro M hM; rw [hunion12, Ctx.NadjL, mem_filter]; exact ⟨mem_univ _, P.2.2 L₀ hL0P M (mem_erase.mp hM).2 (mem_erase.mp hM).1.symm⟩
     by_cases hsub1 : P.1.erase L₀ ⊆ C1
     · left; apply Subtype.ext
       have heq := eq_of_subset_of_card_le hsub1 (by rw [her6, hC1_6]); change P.1 = insert L₀ C1; rw [← heq, insert_erase hL0P]
     · by_cases hsub2 : P.1.erase L₀ ⊆ C2
       · right; apply Subtype.ext
         have heq := eq_of_subset_of_card_le hsub2 (by rw [her6, hC2_6]); change P.1 = insert L₀ C2; rw [← heq, insert_erase hL0P]
       · exfalso
         rw [not_subset] at hsub1 hsub2; obtain ⟨M₂, hM₂P, hM₂not1⟩ := hsub1; obtain ⟨M₁, hM₁P, hM₁not2⟩ := hsub2; have hM₁C1 : M₁ ∈ C1 := (mem_union.mp (her_sub hM₁P)).resolve_right hM₁not2; have hM₂C2 : M₂ ∈ C2 := (mem_union.mp (her_sub hM₂P)).resolve_left hM₂not1; have hM12ne : M₁ ≠ M₂ := fun h => hM₁not2 (h ▸ hM₂C2); obtain ⟨U₁, hU₁_L0, hU₁_M1⟩ := (mem_filter.mp (hC1_sub hM₁C1)).2.2; obtain ⟨U₂, hU₂_L0, hU₂_M2⟩ := (mem_filter.mp (hC2_sub hM₂C2)).2.2
         have hU12eq : U₁ = U₂ := by
           by_contra hne
           exact hno_cross M₁ hM₁C1 M₂ hM₂C2 U₁ hU₁_L0 U₂ hU₂_L0 hU₁_M1 hU₂_M2 hne
             (P.2.2 M₁ (mem_erase.mp hM₁P).2 M₂ (mem_erase.mp hM₂P).2 hM12ne)
         subst hU12eq
         have hcard4 : ((P.1.erase L₀).erase M₁ |>.erase M₂).card = 4 := by
           rw [card_erase_of_mem (mem_erase.mpr ⟨hM12ne.symm, hM₂P⟩), card_erase_of_mem hM₁P, her6]
         obtain ⟨M₃, hM₃⟩ := Finset.card_pos.mp (by omega : 0 < (((P.1.erase L₀).erase M₁).erase M₂).card); have hM₃ne2 : M₃ ≠ M₂ := (mem_erase.mp hM₃).1; have hM₃ne1 : M₃ ≠ M₁ := (mem_erase.mp (mem_erase.mp hM₃).2).1; have hM₃P : M₃ ∈ P.1.erase L₀ := (mem_erase.mp (mem_erase.mp hM₃).2).2
         rcases mem_union.mp (her_sub hM₃P) with hM₃C1 | hM₃C2
         · obtain ⟨U₃, hU₃_L0, hU₃_M3⟩ := (mem_filter.mp (hC1_sub hM₃C1)).2.2
           have hU3ne : U₃ ≠ U₁ := fun heq => by
             subst heq; obtain ⟨W, _, hWuniq⟩ := hC1_uniq U₃ hU₃_L0; exact hM₃ne1 ((hWuniq M₃ ⟨hM₃C1, hU₃_M3⟩).trans (hWuniq M₁ ⟨hM₁C1, hU₁_M1⟩).symm)
           exact hno_cross M₃ hM₃C1 M₂ hM₂C2 U₃ hU₃_L0 U₁ hU₁_L0 hU₃_M3 hU₂_M2 hU3ne
             (P.2.2 M₃ (mem_erase.mp hM₃P).2 M₂ (mem_erase.mp hM₂P).2 hM₃ne2)
         · obtain ⟨U₃, hU₃_L0, hU₃_M3⟩ := (mem_filter.mp (hC2_sub hM₃C2)).2.2
           have hU3ne : U₃ ≠ U₁ := fun heq => by
             subst heq; obtain ⟨W, _, hWuniq⟩ := hC2_uniq U₃ hU₃_L0; exact hM₃ne2 ((hWuniq M₃ ⟨hM₃C2, hU₃_M3⟩).trans (hWuniq M₂ ⟨hM₂C2, hU₂_M2⟩).symm)
           exact hno_cross M₁ hM₁C1 M₃ hM₃C2 U₁ hU₁_L0 U₃ hU₃_L0 hU₁_M1 hU₃_M3 hU3ne.symm
             (P.2.2 M₁ (mem_erase.mp hM₁P).2 M₃ (mem_erase.mp hM₃P).2 hM₃ne1.symm)
   · rintro (rfl | rfl)
     · exact mem_insert_self L₀ C1
     · exact mem_insert_self L₀ C2
 rw [hset_eq, card_pair hP12ne]
lemma Ctx.card_Cliques7 (ctx : Ctx G) : Fintype.card (Cliques7 ctx) = 8 := by
 have h1 : ∑ L : Lines ctx, (univ.filter (fun P : Cliques7 ctx => L ∈ P.1)).card = 56 := by
   rw [sum_congr rfl (fun L _ => ctx.cliques7_through_L0 L), sum_const, smul_eq_mul, card_univ, ctx.card_Lines]
 have h2 : ∑ L : Lines ctx, (univ.filter (fun P : Cliques7 ctx => L ∈ P.1)).card = ∑ P : Cliques7 ctx, P.1.card := by
   have hL : ∀ L : Lines ctx, (univ.filter (fun P : Cliques7 ctx => L ∈ P.1)).card = ∑ P : Cliques7 ctx, if L ∈ P.1 then 1 else 0 := fun L => by rw [sum_boole, Nat.cast_id]
   have hP : ∀ P : Cliques7 ctx, P.1.card = ∑ L : Lines ctx, if L ∈ P.1 then 1 else 0 := fun P => by
     rw [sum_boole, Nat.cast_id]; congr 1; ext L; simp
   rw [sum_congr rfl (fun L _ => hL L), sum_comm]; exact sum_congr rfl (fun P _ => (hP P).symm)
 have h3 : ∑ P : Cliques7 ctx, P.1.card = 7 * Fintype.card (Cliques7 ctx) := by
   rw [sum_congr rfl (fun P _ => P.2.1), sum_const, smul_eq_mul, card_univ, mul_comm]
 omega
lemma Ctx.exists_index_8 (ctx : Ctx G) : ∃ H : Subgroup G, H.index = 8 := by
 have h8 := ctx.card_Cliques7; obtain ⟨P₀⟩ : Nonempty (Cliques7 ctx) := Fintype.card_pos_iff.mp (by omega); let H : Subgroup G := stabilizer G P₀
 have hH_ne_top : H ≠ ⊤ := by
   intro htop; obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp (by rw [P₀.2.1]; norm_num)
   have hcompl_pos : 0 < (univ \ P₀.1).card := by
     rw [card_sdiff, inter_univ, card_univ, ctx.card_Lines, P₀.2.1]; norm_num
   obtain ⟨L', hL'⟩ := Finset.card_pos.mp hcompl_pos; have hL'not : L' ∉ P₀.1 := (mem_sdiff.mp hL').2; obtain ⟨g, hg⟩ := ctx.Lines_trans L₀ L'
   have hgfix : g • P₀ = P₀ := by change g ∈ H; rw [htop]; trivial
   have hL'in : L' ∈ P₀.1 := by
     rw [← hgfix]; exact mem_image.mpr ⟨L₀, hL₀, hg⟩
   exact hL'not hL'in
 have hle8 : H.index ≤ 8 := by
   change Nat.card (G ⧸ stabilizer G P₀) ≤ 8; rw [← card_congr (orbitEquivQuotientStabilizer G P₀), ← h8, ← card_eq_fintype_card]; exact card_le_card_of_injective Subtype.val Subtype.val_injective
 have hge8 : 8 ≤ H.index := index_ge ctx.hG H hH_ne_top; exact ⟨H, le_antisymm hle8 hge8⟩
end Stage45
end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1.H1 := by
  intro S _ _ _ hS s hs hcs
  let _ : Fintype S := Fintype.ofFinite S
  open OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1 in
  obtain ⟨t, ht, htc, hle⟩ := exists_t s hcs
  open OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1 in
  obtain ⟨hN360, _⟩ := norm_t_card hS s t hs hcs ht hle
  open OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1 in
  obtain ⟨eN0⟩ := quot_N_iso_S5 hS s t hs hcs ht htc hle hN360
  open OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1 in
  obtain ⟨hC180, K0, hK0_le, hK0_60, hK0_iso, hK0_disj, hK0_uniq, hSylowK0_conj, hconj_in_C0⟩ :=
    cent_t_split hS s t hs hcs ht htc hle hN360
  open OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H1 in
  let ctx : Ctx S :=
    { hG := hS
      s := s
      t := t
      hs := hs
      hcs := hcs
      ht := ht
      htc := htc
      hle := hle
      hN360 := hN360
      hC180 := hC180
      K0 := K0
      hK0_le := hK0_le
      hK0_60 := hK0_60
      hK0_iso := hK0_iso
      hK0_disj := hK0_disj
      hK0_uniq := hK0_uniq
      hSylowK0_conj := hSylowK0_conj
      hconj_in_C0 := hconj_in_C0
      eN0 := eN0 }
  exact ctx.exists_index_8
