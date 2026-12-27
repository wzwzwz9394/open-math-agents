import OMAStatements.S_higman_porc_conjecture

-- Credit: @alunik
-- Nilradical 的单文件证明来自 https://github.com/lefttosolve2/open-math-agents/pull/301871
-- 原始版本 81096c7f893ade8a30f75caaf5724a275aec9795，Apache-2.0。
-- 本版删去中间的猜想重述，在文末直接从 eventual_failure 推导上游声明的否定。
-- https://github.com/alunik/higman-porc/tree/v1.0

/-!
Higman's PORC conjecture on the number of groups of order pⁿ

The statement and the quotient of group laws are from @tushargupta-hy.
G. Higman, Enumerating p-groups II, https://doi.org/10.1112/plms/s3-10.1.566

Nilradical, 2026. A formula for the group counts would make a marked mass
rational on a progression. At all large primes this mass is positive if and
only if two is a cube. Splitting densities rule this out.

Several proofs adapt lemmas from Mathlib/GroupTheory (Apache 2.0).
Commutator/Basic.lean, copyright (c) 2021 Jordan Brown, Thomas Browning,
Patrick Lutz. Subgroup/Center.lean, copyright (c) 2020 Kexing Ying.
Index.lean, copyright (c) 2021 Thomas Browning. All rights reserved.

The degree argument and part of the denominator argument come from
https://github.com/alunik/higman. The estimates for the omitted groups draw on
the Sims method and Su and Xia, Proposition 3.5, https://arxiv.org/abs/2610.11092.

The splitting-density arguments adapt Chris Birkbeck’s AINTLIB
https://github.com/CBirkbeck/AINTLIB/tree/2931529d8d72c086f2b5f58c33d25352dc301b16/projects/Chebotarev
with a shorter proof ported to Lean 4.33.1, compared with revision
abff531704dcd2ab3c4b1b1a946240b4dacae8e5.
SPDX-License-Identifier: Apache-2.0
See LICENSE in the distribution for the full text.
-/

-- Abbreviations for the one-file proof. The statement below uses the usual notation.
open Nat renaming card→qD, card_congr→zG, card_le_card_of_injective→vD, card_eq_fintype_card→jG, card_prod→jS
open Nat renaming card_fun→vJ, card_fin→zK, mul_le_mul_right→kU, mul_le_mul_left→uZ, pow_le_pow_right→vL
open Nat renaming pow_le_pow_iff_right→kO, pow_right_injective→kE, card_zmod→vX, cast_add→uM, cast_sub→uN
open Nat renaming cast_mul→vF, card_pos→xJ, le_of_lt_succ→kG, eq_of_mul_eq_mul_right→wC, zero_le→uC
open Nat renaming lt_succ_of_le→uO, card_sigma→uR, add_sub_of_le→xV, Prime→TF, add_comm→ZP, add_le_add→kN
open Nat renaming add_le_add_right→kZ, add_right_cancel→xW, add_sub_cancel→yQ, add_sub_cancel_left→ZE
open Nat renaming card_le_card_of_surjective→xQ, card_of_isEmpty→cF, card_pi→wO, cast_choose_two→uD, cast_le→WU
open Nat renaming cast_nonneg→uK, cast_ofNat→cZ, cast_one→wY, cast_pow→yR, cast_prod→ZB, cast_smul_eq_nsmul→zV
open Nat renaming cast_sum→wZ, cast_zero→uI, choose_le_choose→xX, choose_one_right→wP, dvd_prime_pow→uY
open Nat renaming eq_of_mul_eq_mul_left→kT, exists_eq_add_of_le→ZF, le_add_right→xR, le_of_dvd→ZC, log→kB
open Nat renaming log_mono_right→TJ, log_pow→xL, mod_lt→ZQ, mul_add→WV, mul_comm→ZR, mul_le_mul→jO
open Nat renaming pow_le_pow_left→jJ, pow_lt_pow_iff_right→ZD, strong_induction_on→ZG, sub_add_cancel→zW
open Nat renaming sub_le→xS, sub_sub_self→ZH
open Subgroup renaming closure→uH, center→vK, mem_center_iff→qQ, subset_closure→uF, commutator_mem_commutator→uP
open Subgroup renaming card_eq_card_quotient_mul_card_subgroup→uE, zpowers→WR, mem_top→vV, closure_le→yG
open Subgroup renaming card_le_of_le→yU, card_map_of_injective→WM, card_top→TV, characteristic_iff_map_eq→cR
open Subgroup renaming closure_eq→cG, closure_mono→WI, closure_union→vY, comap_map_eq→wD, comap_map_eq_self→TM
open Subgroup renaming commutator_le→jF, commutator_le_self→wG, commutator_mono→xT, eq_bot_iff_card→cL
open Subgroup renaming eq_of_le_of_card_ge→uL, index_eq_card→WA, map_commutator→yL, map_iSup→TW
open Subgroup renaming map_le_iff_le_comap→WX, mem_centralizer_singleton_iff→jH, mem_iInf→TX, mem_map_equiv→xB
open Subgroup renaming mem_map_of_mem→ZI, mem_sup_left→WJ, mem_sup_of_normal_right→yB, one_mem→kL
open Subgroup renaming range_subtype→WB, mem_centralizer_singleton_iff→bY, mem_centralizer_iff→bZ
open Subgroup renaming mem_center_iff→fA, centralizer→fB
open Subtype renaming val_injective→uT, ext→qV, val→jD, ext_iff→kF
open Function renaming Injective→vN, Surjective→vA, Bijective→cP, comp_apply→xF
open QuotientGroup renaming mk'→kM, mk'_surjective→jV, eq_one_iff→yF, ker_mk'→cA, congr→yT, eq→WL
open QuotientGroup renaming quotientKerEquivOfSurjective→ZS
open LinearMap renaming ker→vG, range→vQ, ext→yO, mem_ker→vP, id→uS, congr_fun→xI, add_apply→TA
open LinearMap renaming dualMap_injective_of_surjective→xK, smul_apply→wL
open Set renaming range→zJ, rangeFactorization→xA, rangeFactorization_surjective→kR, range_comp→wQ
open Module renaming natCard_eq_pow_finrank→jK, finrank→vZ, finite_of_finite→modFin
open MonoidHom renaming mem_ker→zO, map_closure→cQ, fst→wM, eq_of_eqOn_dense→uW, inl→wA, inr→cJ, range_comp→wN
open MonoidHom renaming range_eq_map→vW, range_eq_top→jW, snd→WO
open Multiplicative renaming toAdd→uA, ofAdd→uU
open Additive renaming ofMul→wH
open Prod renaming ext→zI, fst→cK, mk→TU, snd→TL
open MulEquiv renaming prodCongr→zN, apply_symm_apply→TI, refl→cE, ext→kX, ofBijective→vH, subgroupCongr→uX
open Fintype renaming card→xH, ofFinite→zU, card_fin→wB, card_subtype→zZ, equivFin→kK, linearIndependent_iff→yM
open Fintype renaming mem_piFinset→wJ, one_lt_card→WZ, piFinset→WK, sum_eq_single→WH, sum_equiv→TR
open Fintype renaming sum_sum_type→kW
open Pi renaming single_eq_of_ne→yI, single→jP, mulSingle→mulAt, add_apply→yS, basisFun→yA, single_apply→xM
open Pi renaming smul_apply→WP, zero_apply→WQ
open Submodule renaming span→yH, subset_span→wI, eq_of_le_of_finrank_eq→yC, exists_le_ker_of_notMem→kS, map₂→xN
open Submodule renaming mem_comap→TB, mem_iInf→yV, mem_top→TY, orderIsoMapComap→TN
open ZMod renaming natCast_zmod_val→vR, card→ZJ, natCast_self→kC, pow_card_sub_one_eq_one→WY
open Submodule.Quotient renaming mk_eq_zero→wR, mk→cB
open Ideal renaming absNorm→yW, nonempty_primesOver→TO, span→yE
open IsPGroup renaming of_card→kD, iff_card→kA
open AddEquiv renaming toMultiplicative→uB
open Finset renaming induction_on→yK, sum_congr→vU, card_univ→kH, card_filter→TH, forall_mem_insert→cI
open Finset renaming mem_filter→TQ, mem_insert→cX, mem_insert_self→ZN, mem_univ→kV, prod_pow_eq_pow_sum→uV
open Finset renaming range→TC, sum_add_distrib→kJ, sum_const→wX, sum_le_sum→cY, univ→cS, sum_congr→bA
open Finset renaming mem_filter→bB, sum_add_distrib→bC, prod_mul_distrib→bD, sum_comm→bE, sum_filter→bF
open Finset renaming mul_sum→bG, prod_congr→bH, mem_univ→bI, sum_sub_distrib→bJ, sum_mul→bK, sum_eq_zero→bL
open Finset renaming sum_fiberwise_of_maps_to→bM, sum_eq_single_of_mem→bN, sum_le_sum→bO, mem_product→bP
open Finset renaming mem_image→bQ, card_filter_le→bR, single_le_sum→bS, prod_eq_zero→bT, prod_range_add→bU
open AddCommGroup renaming zmodModule→cN
open Int renaming natCast_nonneg→jZ, cast_mul→ZO
open DFunLike renaming congr_fun→vS
open Equiv renaming Perm→vC, apply_symm_apply→ZM, ofBijective→wF, piCongrRight→yN, piCurry→ZA
open Equiv renaming sigmaFiberEquiv→kQ, subtypeEquiv→cO, symm_apply_apply→kI
open AddMonoidHom renaming ext→uQ, mk'→vB
open AddSubgroup renaming toZModSubmodule→wE
open Fact renaming out→qU
open Fin renaming castLE→yD, cons→TG, cons_succ→yZ, cons_zero→WN, elim0→wV, ext→wW
open Matrix renaming GeneralLinearGroup→cD
open MulAction renaming orbitRel→yP
open MulAut renaming conj→cT, conjNormal→TT
open MvPolynomial renaming eval→kY
open NumberField renaming RingOfIntegers→TK
open Quotient renaming out_eq→WW
open Subspace renaming dual_finrank_eq→xU
open Sum renaming elim→wS
open _root_ renaming AddCommGroup→qW, AddSubgroup→TP, Additive→zQ, Commute→zC, DecidableEq→uG, Fact→qR, Field→vE
open _root_ renaming Filter→vO, Fin→qP, Finite→qI, FiniteDimensional→xZ, Finset→qH, Fintype→qK, Group→qN
open _root_ renaming Ideal→zR, Int→qY, IsGalois→wK, IsPGroup→jL, LinearOrder→zE, Module→qZ, MulAut→qJ
open _root_ renaming MulEquiv→jA, Multiplicative→qE, Nat→qF, Nonempty→zS, NumberField→jQ, Polynomial→zX, Rat→qL
open _root_ renaming Subgroup→qA, Submodule→qG, Subtype→WC, ZMod→qB, add_comm→xC, add_zero→jB, commutator→qM
open _root_ renaming congrArg→qC, congrFun→zB, div_eq_mul_inv→WD, eq_comm→ZT, if_neg→wT, if_pos→WE
open _root_ renaming inv_mul_cancel→jX, le_antisymm→jM, le_max_left→TZ, le_rfl→jT, le_trans→xY
open _root_ renaming lt_of_le_not_ge→cM, lt_of_not_ge→cC, map_add→vM, map_inv→jN, map_mul→qT, map_one→jE
open _root_ renaming map_pow→zD, map_smul→uJ, map_sub→yJ, map_zero→wU, mul_assoc→qS, mul_comm→zM
open _root_ renaming mul_div_assoc→WS, mul_div_cancel_left₀→cW, mul_inv_cancel→xD, mul_inv_cancel_left→zP
open _root_ renaming mul_inv_eq_iff_eq_mul→xO, mul_le_mul_of_nonneg_left→jU, mul_le_mul_of_nonneg_right→qO
open _root_ renaming mul_left_comm→WT, mul_nonneg→zL, mul_one→zT, mul_sub→WF, mul_zero→xP, one_div→ZU
open _root_ renaming one_mul→zY, one_pow→WG, pow_add→zF, pow_mul→jY, pow_ne_zero→cU, pow_nonneg→ZV, pow_one→ZW
open _root_ renaming pow_pos→TE, pow_succ→vI, pow_succ'→xG, pow_zero→kP, sub_eq_zero→jI, sub_self→yX
open _root_ renaming sub_zero→ZK, zero_add→yY, zero_lt_one→vT, zero_mul→xE, zero_smul→cV, LinearIndependent→fC
open _root_ renaming sq_nonneg→fD, map_commutatorElement→fE, commutatorElement_def→fF, zpow_natCast→fG
open _root_ renaming commutatorElement_mul_left_eq_conj_mul→fH, mul_inv_cancel_right→fI
open _root_ renaming commutatorElement_inv→fJ, zpow_add₀→fK, commutatorElement_eq_one_iff_mul_comm→fL
open _root_ renaming pow_le_pow_left₀→fM, mul_left_cancel→fN, smul_eq_mul→fO, nsmul_eq_mul→fP, sub_eq_add_neg→fQ
open _root_ renaming mul_le_mul→fR, tendsto_natCast_atTop_atTop→fS, CommGroup→fT, IsPrimitiveRoot→fU
open _root_ renaming mul_inv_rev→fV, inv_mul_cancel_right→fW, commutatorElement_eq_one_iff_commute→fX
open _root_ renaming sub_nonneg→fY, zpow_le_zpow_right₀→fZ, mul_ne_zero→ gA, isEmpty_or_nonempty→ gB
open _root_ renaming commutatorElement_mul_right_eq_mul_conj→ gC, mul_right_cancel₀→ gD, sub_eq_zero→ gE
open _root_ renaming lt_trans→ gF, mul_inv_eq_one→ gG, lt_of_lt_of_le→ gH, add_left_cancel→ gI
open _root_ renaming pow_le_pow_right₀→ gJ, frattini→GrF
open Filter renaming eventually_ge_atTop→bV, eventually_all_finset→bW, eventually_gt_atTop→bX

-- Group-theoretic preliminaries.
section
open scoped commutatorElement
open Subgroup
variable {G L:Type*} [qN G] [qN L]

lemma Subgroup.card_lt_of_lt [qI G] {H K:qA G} (h:H < K):
  qD H < qD K:=
 Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr h)

lemma Lr {f:G→* L} (hf:vA f):
  (qM G).map f= qM L:=by
 rw [map_commutator_eq,jW.mpr hf,commutator_def]

lemma Porc.Pn {f:G→* L} (hf:vA f) {z:G} (hz:z∈ center G):
  f z∈ center L:=by
 apply mem_center_iff.mpr
 intro y
 obtain ⟨x,rfl⟩:=hf y
 rw [← qT, ← qT,mem_center_iff.mp hz x]

lemma Subgroup.normal_of_le_center {H:qA G} (h:H≤ center G):H.Normal:=
 ⟨fun x hx y=>by simpa [mem_center_iff.mp (h hx) y]⟩

lemma Subgroup.relIndex_mul_card (H K:qA G):
  H.relIndex K*qD (H⊓K:)= qD K:=by
 simpa [zM] using relIndex_inf_mul_relIndex ⊥ H K

lemma Subgroup.card_ker_mul_card_range (f:G→* L):
  qD f.ker*qD f.range= qD G:=by
 rw [← index_ker,card_mul_index]

lemma Commute.F8 {a b:G} (h:zC a ⁅a,b⁆) (n:qF):
  ⁅a,b⁆ ^ n= ⁅a^n,b⁆ :=by
 induction n with
 | zero=>simp
 | succ n ih=>rw [vI,xG,commutatorElement_mul_left_eq_conj_mul,
   ← ih,(h.pow_right n).eq,mul_inv_cancel_right]

lemma Commute.JM {a b:G} (h:zC b ⁅a,b⁆) (n:qF):
  ⁅a,b⁆ ^ n= ⁅a,b^n⁆ :=by
 induction n with
 | zero=>simp
 | succ n ih=>rw [xG,xG,commutatorElement_mul_right_eq_mul_conj,
   ← ih,(h.pow_right n).right_comm,mul_inv_cancel_right]

lemma IsPGroup.maximalIndex {p:qF} [hp:qR p.Prime] [qI G]
  (hg:jL p G) {H:qA G} [H.Normal] (hm:IsCoatom H):
  H.index= p:=by
 have hd:p∣ H.index:=(hg.to_quotient H).card_eq_or_dvd.resolve_left
  (fun h=>hm.1 (index_eq_one.mp h))
 obtain ⟨d,h⟩:=(hg.to_subgroup H).exists_card_eq
 have hs:p^(d+1)∣ qD G:=by
  rw [vI, ← h, ← H.card_mul_index]
  exact Nat.mul_dvd_mul_left _ hd
 obtain ⟨K,hk,hle⟩:=Sylow.exists_subgroup_card_pow_succ hs h
 have ht:K= ⊤ :=hm.2 K (lt_of_le_of_ne hle (by
  rintro rfl
  rw [h] at hk
  exact ((ZD hp.out.one_lt).mpr (Nat.lt_succ_self d)).ne hk))
 rw [ht,card_top,vI, ← h, ← H.card_mul_index] at hk
 exact Nat.mul_left_cancel xJ hk

lemma Porc.L14 [Group.IsNilpotent G] {H:qA G} [H.Normal]
  (h:H≠ ⊥):H⊓center G≠ ⊥ :=by
 by_contra he
 have aux: ∀n,H⊓Subgroup.lowerCentralSeries ⊤ n= ⊥ → H= ⊥ :=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   apply ih
   rw [eq_bot_iff, ← he]
   refine le_inf inf_le_left (commutator_top_right_eq_bot_iff_le_center.mp ?_)
   rw [eq_bot_iff, ← hn,Subgroup.lowerCentralSeries_succ]
   exact le_inf ((commutator_mono inf_le_left jT).trans (commutator_le_left H ⊤))
    (commutator_mono inf_le_right jT)
 obtain ⟨k,hk⟩:=Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance:Group.IsNilpotent G)
 exact h (aux k (by rw [hk,inf_bot_eq]))

end

-- The stronger result rules out every rational function even on the primes congruent to 1.
namespace Porc
open OMA.S_higman_porc_conjecture

def EventualFailure:Prop :=
  ∃ n₀:ℕ, ∀ n ≥ n₀, ∀ M:ℕ,0 < M → ∀ P Q:Polynomial ℚ,Q ≠ 0 →
    ∀ B:ℕ, ∃ p:ℕ,B ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD M] ∧ Q.eval (p:ℚ) ≠ 0 ∧
      (groupCount (p^n):ℚ) ≠ P.eval (p:ℚ) / Q.eval (p:ℚ)
end Porc

abbrev Qp (p : Nat) := Fact p.Prime
noncomputable section
namespace Porc

section

-- Count group laws up to isomorphism on a fixed carrier.
namespace CM
open OMA.S_higman_porc_conjecture
variable{X Y:Type*}
def D7(G:qN X):X->X->X:= @Mul.mul X G.toMul
lemma Mv(X:Type*):vN (D7 (X:=X)):=λ_ _ h=>Group.ext h
instance L23(X:Type*)[qI X]:qI (qN X):=Finite.of_injective D7 (Mv X)
abbrev Ej(e:X≃Y)(G:qN X):qN Y:= @Equiv.group Y X e.symm G
lemma Jq(e:X≃Y)(G:qN X)(x y:Y):D7 (Ej e G) x y=e (D7 G (e.symm x) (e.symm y)):=rfl
scoped instance U24(X:Type*):MulAction (vC X) (qN X) where
 smul:=Ej
 one_smul _:=Group.ext rfl
 mul_smul _ _ _:=Group.ext rfl
abbrev Iso(G:qN X)(H:qN Y):=@jA X Y G.toMul H.toMul
lemma NB(σ:vC X)(G H:qN X):σ•G=H↔∀x y,σ (D7 G x y)=D7 H (σ x) (σ y):=by
 change Ej σ G=H↔_;constructor
 ·rintro rfl x y;rw[Jq,kI,kI]
 ·intro h;apply Mv;funext x y;rw[Jq,h,ZM,ZM]
def HZ(G:qN X)(H:qN Y)(f:Iso G H):Iso H G:=@MulEquiv.symm _ _ G.toMul H.toMul f
def PM{Z:Type*}(G:qN X)(H:qN Y)(K:qN Z)(f:Iso G H)(g:Iso H K):Iso G K:=@MulEquiv.trans _ _ _ G.toMul H.toMul K.toMul f g
def Ef(G:qN X)(H:qN Y)(f:Iso G H):X≃Y:=@MulEquiv.toEquiv _ _ G.toMul H.toMul f
def HF(G H:qN X)(σ:vC X)(h:σ•G=H):Iso G H:=@MulEquiv.mk X X G.toMul H.toMul σ ((NB σ G H).mp h)
lemma HB(G H:qN X)(f:Iso G H):(Ef G H f:vC X)•G=H:=(NB _ G H).mpr (@MulEquiv.map_mul' X X G.toMul H.toMul f)
lemma Mf(G H:qN X):yP (vC X) (qN X) G H↔zS (Iso G H):=by
 constructor
 ·rintro⟨σ,a⟩;exact⟨HZ H G (HF H G σ a)⟩
 ·rintro⟨f⟩;exact⟨Ef H G (HZ G H f),HB H G (HZ G H f)⟩
lemma Rl(m:qF):yP (vC (qP m)) (qN (qP m))=groupIso m:=Setoid.ext (λG H=>Mf G H)
def U14(e:X≃Y)(G:qN X):Iso G (Ej e G):=@MulEquiv.mk _ _ G.toMul (Ej e G).toMul e (by
  intro x y;change e (D7 G x y)=D7 (Ej e G) (e x) (e y);rw[Jq,kI,kI])
abbrev Ci(X:Type*):=Quotient (yP (vC X) (qN X))
lemma Q13(n:qF):qD (Ci (qP n))=groupCount n:=by unfold Ci;rw[Rl];rfl
abbrev Be(X:Type*):={z:vC X×qN X// z.1•z.2=z.2}
def So(X:Type*):Be X≃Ci X×vC X:=(Equiv.subtypeProdEquivSigmaSubtype (λ(σ:vC X) (G:qN X)=> σ•G=G)).trans (MulAction.sigmaFixedByEquivOrbitsProdGroup (vC X) (qN X))
def Ru(G:qN X):Iso G G≃MulAction.stabilizer (vC X) G where
 toFun f:=⟨Ef G G f,HB G G f⟩
 invFun σ:=HF G G σ.1 σ.2
 left_inv _:= @MulEquiv.toEquiv_injective _ _ G.toMul G.toMul _ _ rfl
 right_inv _:=rfl
scoped instance B24(X:Type*):MulAction (vC X) (Be X) where
 smul σ z:=⟨(σ*z.1.1*σ⁻¹,σ•z.1.2),by
  rw[mul_smul,inv_smul_smul,mul_smul,z.2]⟩
 one_smul z:=qV (zI rfl (one_smul (vC X) z.1.2))
 mul_smul _ _ _:=qV rfl
lemma H6(σ:vC X)(z j:Be X):σ•z=j↔σ•z.1.2=j.1.2∧σ*z.1.1=j.1.1*σ:=by rw[kF];erw[TU.injEq,xO];exact and_comm
abbrev D0(z j:Be X):={f:Iso z.1.2 j.1.2//(Ef z.1.2 j.1.2 f:vC X)*z.1.1=j.1.1*(Ef z.1.2 j.1.2 f:vC X)}
def HG(z j:Be X):D0 z j≃{σ:vC X// σ•z=j} where
 toFun f:=⟨Ef z.1.2 j.1.2 f.1,(H6 _ z j).mpr
  ⟨HB z.1.2 j.1.2 f.1,f.2⟩⟩
 invFun σ:=⟨HF z.1.2 j.1.2 σ.1 ((H6 _ z j).mp σ.2).1,
  ((H6 _ z j).mp σ.2).2⟩
 left_inv f:=by rfl
 right_inv _:=rfl
lemma N9(z j:Be X):yP (vC X) (Be X) z j↔zS (D0 j z):=by rw[(HG j z).nonempty_congr];exact(nonempty_subtype).symm
lemma H4[qI X](z:Be X):0<qD (D0 z z):=by rw[zG (HG z z)];change 0<qD (MulAction.stabilizer (vC X) z);exact xJ
abbrev CK(X:Type*):=Quotient (yP (vC X) (Be X))
lemma M8(X:Type*)[qI X][qK (CK X)]:(qD (Ci X):qL)= ∑o:CK X,(1:qL)/qD (D0 o.out o.out):=by
 apply gD (show(qD (vC X):qL)≠0 by exact_mod_cast xJ.ne')
 rw[←vF,←jS,←zG (So X),
  zG (MulAction.selfEquivSigmaOrbits (vC X) (Be X)),
  uR,wZ,Finset.sum_mul];refine vU rfl λo _=> ?_;rw[ZU,←div_eq_inv_mul];apply(eq_div_iff (by exact_mod_cast (H4 o.out).ne')).mpr
 rw[←vF,zG (HG o.out o.out),←jS];exact qC Nat.cast (zG (MulAction.orbitProdStabilizerEquivGroup (vC X) o.out))
end CM
end
section
section
open Filter Polynomial OMA.S_higman_porc_conjecture
def A8:vO qF where
 sets:={s|∃M:qF,0<M∧∃B:qF,∀p≥B,p.Prime->p≡1 [MOD M]->p∈s}
 univ_sets:=⟨1,by decide,0,λ_ _ _ _=>Set.mem_univ _⟩
 sets_of_superset:=by rintro s t ⟨M,a,B,h⟩ o;exact⟨M,a,B,λp k pp j=>o (h p k pp j)⟩
 inter_sets:=by
  rintro s t ⟨M,a,B,h⟩ ⟨N,b,C,g⟩;refine⟨M*N,Nat.mul_pos a b,max B C,?_⟩;intro p k pp j;exact⟨h p (xY (TZ _ _) k) pp (j.of_dvd (dvd_mul_right _ _)),
   g p (xY (le_max_right _ _) k) pp (j.of_dvd (dvd_mul_left _ _))⟩
lemma Bn{F:qF->Prop}:(∀ᶠ p in A8,F p)↔∃M:qF,0<M∧∃B:qF,∀p≥B,p.Prime->p≡1 [MOD M]->F p:=Iff.rfl
lemma Ak:A8<=atTop:=by
 intro s j;let⟨b,a⟩:=mem_atTop_sets.mp j;exact⟨1,by decide,b,λp h _ _=>a p h⟩
lemma Cr{Q:qL[X]}(j:Q≠0):∀ᶠ (p:qF) in A8,Q.eval (p:qL)≠0:=(fS.mono_left Ak).eventually (Q.eventually_atTop_not_isRoot j)

-- Admissibility asks for eventual rationality along a progression of primes.
def Adm(f:qF->qL):Prop:=∃P Q:qL[X],Q≠0∧f=ᶠ[A8] λp=>P.eval (p:qL)/Q.eval (p:qL)
abbrev Gj(n p:qF):qL:=groupCount (p^n)
def spec(r:RatFunc qL)(p:qF):qL:=RatFunc.eval (RingHom.id qL) (p:qL) r
lemma Mt(r:RatFunc qL):Adm (spec r):=⟨r.num,r.denom,RatFunc.denom_ne_zero r,EventuallyEq.rfl⟩
@[simp] lemma LA(p:qF):spec 0 p=0:=by simp[spec]
@[simp] lemma QI(p:qF):spec 1 p=1:=by simp[spec]
@[simp] lemma U22(p:qF):spec RatFunc.X p=p:=by simp[spec]
def AK(x:RatFunc qL)(f:qF->qL):Prop:=spec x=ᶠ[A8] f
namespace AK
variable{x y:RatFunc qL}{f g:qF->qL}
lemma one:AK 1 (λ_=>1):=Eventually.of_forall QI
lemma arg:AK RatFunc.X (λq=>q):=Eventually.of_forall U22
lemma add(h:AK x f)(k:AK y g):AK (x+y) (λp=>f p+g p):=by
 filter_upwards [h,k,Cr (RatFunc.denom_ne_zero x),
  Cr (RatFunc.denom_ne_zero y)] with p e l j o
 rw[←e,←l];exact RatFunc.eval_add (f:=RingHom.id qL) (a:=(p:qL)) j o
lemma mul(h:AK x f)(k:AK y g):AK (x*y) (λp=>f p*g p):=by
 filter_upwards [h,k,Cr (RatFunc.denom_ne_zero x),
  Cr (RatFunc.denom_ne_zero y)] with p e l j o
 rw[←e,←l];exact RatFunc.eval_mul (f:=RingHom.id qL) (a:=(p:qL)) j o
lemma neg(h:AK x f):AK (-x) (λp=> -f p):=by
 let k:AK (-x) (spec (-x)):=EventuallyEq.rfl;filter_upwards [show _=ᶠ[A8] _ from k.add h] with p e
 rw[neg_add_cancel,LA] at e;exact eq_neg_of_add_eq_zero_left e.symm
lemma inv(h:AK x f):AK x⁻¹ (λp=>(f p)⁻¹):=by
 by_cases j:x=0
 ·subst x;filter_upwards [h] with p e
  simp[←e]
 let k:AK x⁻¹ (spec x⁻¹):=EventuallyEq.rfl;filter_upwards [show _=ᶠ[A8] _ from k.mul h] with p e
 rw[inv_mul_cancel₀ j,QI] at e;exact eq_inv_of_mul_eq_one_left e.symm
lemma pow(h:AK x f)(n:qF):AK (x^n) (λp=>f p^n):=by
 induction n with
 |zero=>simpa using one
 |succ n j=>simpa only[vI] using j.mul h
lemma zpow(h:AK x f)(n:qY):AK (x^n) (λp=>f p^n):=by
 cases n with
 |ofNat n=>simpa using h.pow n
 |negSucc n=>simpa only[zpow_negSucc] using (h.pow (n+1)).inv
lemma sum{ι:Type*}(s:qH ι){X:ι->RatFunc qL}{F:ι->qF->qL}(h:∀i,AK (X i) (F i)):AK (∑i∈s,X i) (λp=> ∑i∈s,F i p):=by
 classical
 induction s using yK with
 |empty=>simpa using (show AK 0 (λ_=>0) from Eventually.of_forall LA)
 | @insert i s j k=>simpa only[Finset.sum_insert j] using (h i).add k
end AK
lemma AK.adm{x:RatFunc qL}{f:qF->qL}(h:AK x f):Adm f:=⟨x.num,x.denom,RatFunc.denom_ne_zero x,EventuallyEq.symm h⟩
namespace Adm
variable{f g:qF->qL}
lemma AW(j:Adm f):∃x,AK x f:=by
 obtain⟨P,Q,_,h⟩:=j
 let k(P:qL[X]):AK (algebraMap qL[X] (RatFunc qL) P) (λp=>P.eval (p:qL)):=by apply Eventually.of_forall;intro p;simp[spec]
 exact⟨_,EventuallyEq.trans ((k P).mul (k Q).inv) h.symm⟩
lemma congr (j:Adm f)(h:f=ᶠ[A8] g):Adm g:=by let⟨P,Q,a,j⟩:=j;exact⟨P,Q,a,h.symm.trans j⟩
lemma poly(P:qL[X]):Adm (λp=>P.eval (p:qL)):=⟨P,1,one_ne_zero,Eventually.of_forall λ_=>by simp⟩
lemma const(c:qL):Adm (λ_=>c):=by simpa using poly (C c)
lemma arg:Adm (λp=>(p:qL)):=by simpa using poly X
lemma add(j:Adm f)(k:Adm g):Adm (λp=>f p+g p):=by obtain⟨_,o⟩:=j.AW;obtain⟨_,q⟩:=k.AW;exact(o.add q).adm
lemma mul(j:Adm f)(k:Adm g):Adm (λp=>f p*g p):=by obtain⟨_,o⟩:=j.AW;obtain⟨_,q⟩:=k.AW;exact(o.mul q).adm
lemma neg(j:Adm f):Adm (λp=> -f p):=by simpa using (const (-1)).mul j
lemma sub(j:Adm f)(k:Adm g):Adm (λp=>f p-g p):=by simpa[fQ] using j.add k.neg
lemma inv(j:Adm f):Adm (λp=>(f p)⁻¹):=by obtain⟨_,k⟩:=j.AW;exact k.inv.adm
lemma div(j:Adm f)(k:Adm g):Adm (λp=>f p/g p):=j.mul k.inv
lemma pow(j:Adm f)(n:qF):Adm (λp=>(f p)^n):=by obtain⟨_,k⟩:=j.AW;exact(k.pow n).adm
lemma zpow(j:Adm f)(n:qY):Adm (λp=>(f p)^n):=by obtain⟨_,k⟩:=j.AW;exact(k.zpow n).adm
lemma sum{ι:Type*}(s:qH ι){F:ι->qF->qL}(h:∀i∈s,Adm (F i)):Adm (λp=> ∑i∈s,F i p):=by
 classical
 induction s using yK with
 |empty=>simpa using const 0
 | @insert a s j k=>
  simp at h;simpa[Finset.sum_insert j] using h.1.add (k h.2)
lemma prod{ι:Type*}(s:qH ι){F:ι->qF->qL}(h:∀i∈s,Adm (F i)):Adm (λp=> ∏i∈s,F i p):=by
 classical
 induction s using yK with
 |empty=>simpa using const 1
 | @insert a s j k=>
  simp at h;simpa[Finset.prod_insert j] using h.1.mul (k h.2)
end Adm
end
end
section
open Filter
open Finset in
lemma SY {ι:Type*}[uG ι] (x:ι->qF->qL) (g:∀i,Adm (x i)) (i:ι) (v:∀j,i≠j→ ∀ᶠ p in A8,x i p≠x j p) (s:qH ι) (e:i∉s) (w:ι->qF->qL) (h:∀d,Adm (λp=> ∑j∈insert i s,w j p*x j p^d)):Adm (w i):=by
 induction s using yK generalizing w with
 | empty=>simpa using h 0
 | @insert j s b ih=>
  rw[cX,not_or] at e
  have m:=ih e.2 (λk p=>w k p*(x k p-x j p)) (by
   intro d;apply((h (d+1)).sub ((h d).mul (g j))).congr;apply Eventually.of_forall;intro p;dsimp only
   rw[Finset.insert_comm,bK,←bJ,sum_insert (by simp[Ne.symm e.1,b])]
   rw[vI,←qS,yX,yY];apply vU rfl;intros;ring)
  apply(m.mul ((g i).sub (g j)).inv).congr
  filter_upwards [v j e.1] with p hp
  exact mul_inv_cancel_right₀ (sub_ne_zero.mpr hp) _
end
section
namespace BM
open Filter Polynomial Finset
abbrev BJ(n:qF):=qP (n+1)->qP (n+2)
variable{n:qF}
def poly(v:BJ n):qL[X]:=∑i,C ((v i).val:qL)*(X^(i.1+1)-1)
lemma A17(v:BJ n)(i:qP (n+1)):(poly v).coeff (i.1+1)=((v i).val:qL):=by
 rw[poly,finsetSum_coeff,sum_eq_single i]
 ·simp[coeff_one]
 ·intro j _ k;let h:i.1≠j.1:=by omega
  simp[coeff_X_pow,coeff_one,h]
 ·simp
def node(v:BJ n)(p:qF):qL:=(p:qL)-1+(poly v).eval (p:qL)
section
variable{β:Type*}
def Dn(n:qF)(t:qH β)(m:β->qF):BJ n:=λi=> ⟨min (t.filter λa=>m a=i.1+1).card (n+1),by omega⟩
lemma G5{t:qH β}{m:β->qF}(j: ∑a∈t,m a<=n+1)(i:qP (n+1)):(Dn n t m i).val=(t.filter λa=>m a=i.1+1).card:=by
 apply min_eq_left;refine xY ?_ j;rw[card_filter];apply bO;intro a _;split<;>omega
lemma Mr{t:qH β}{m:β->qF} (j: ∑a∈t,m a<=n+1) (v:BJ n):Dn n t m=v ↔∀i:qP (n+1),(t.filter λa=>m a=i.1+1).card=(v i).val:=by
 simp only [funext_iff,Fin.ext_iff,G5 j]
lemma U12{t:qH β}{m:β->qF}{p:qF} (k:t.card+1=p) (g: ∑a∈t,m a<=n+1):node (Dn n t m) p= ∑a∈t,(p:qL)^m a:=by
 have h:∀a∈t,m a∈range (n+1+1):=λa ha=>mem_range.mpr (uO ((bS (f:=m) (λ_ _=>uC _) ha).trans g))
 have d:(p:qL)-1= ∑_a∈t,(1:qL):=by simp[←k]
 rw[node,d,eq_comm,←sub_eq_iff_eq_add',←bJ,←sum_fiberwise_of_maps_to' (g:=m) h (λi=>(p:qL)^i-1),sum_range_succ']
 simp[poly,eval_finsetSum,G5 g,WF,←Fin.sum_univ_eq_sum_range]
end
section
variable{α β:qF->Type*}(s:∀p,qH (α p))(t:∀p,qH (β p))(m:∀p,α p->β p->qF)(w:∀p,α p->qL)
def mass(v:BJ n)(p:qF):qL:=∑i∈s p with Dn n (t p) (m p i)=v,w p i
def B0(js:qF)(p:qF):qL:=∑i∈s p,w p i*(∑a∈t p,(p:qL)^m p i a)^js
lemma Z12 (k:∀ᶠ p in A8,(t p).card+1=p) (b:∀ᶠ p in A8,∀i∈s p,∑a∈t p,m p i a<=n+1) (h:∀js:qF,Adm (B0 s t m w js)):∀v:BJ n,Adm (mass s t m w v):=by
 intro v
 refine SY node (λu=>(Adm.arg.sub (Adm.const 1)).add (Adm.poly (poly u))) v ?_ (univ.erase v) (notMem_erase _ _) (mass s t m w) ?_
 ·intro j hij
  let i:=v
  have c:poly i≠poly j:=by
   intro e;apply hij;funext a;apply wW;have h:=qC (λP:qL[X]=>P.coeff (a.val+1)) e;simp only [A17] at h;exact_mod_cast h
  filter_upwards [Cr (sub_ne_zero.mpr c)] with p hp
  exact λe=>hp (by rw[eval_sub,jI];exact gI e)
 rw[insert_erase (bI v)];intro d;apply(h d).congr
 filter_upwards [k,b] with p hp hn
 unfold B0;let g:=λi=>Dn n (t p) (m p i);rw[←sum_fiberwise (s p) g (λi=>w p i*(∑a∈t p,(p:qL)^m p i a)^d)];apply bA rfl;intro u _;rw[mass,bK];apply bA rfl
 intro i o;obtain⟨o,hu⟩:=bB.mp o;change Dn n (t p) (m p i)=u at hu;rw[←U12 hp (hn i o),hu]
def Bb(js:qF)(r p:qF):qL:=∑i∈s p,∑_a∈(t p).filter (λa=>m p i a=r),w p i*(∑a∈t p,(p:qL)^m p i a)^js
lemma PX(js:qF)(j:qF)(k:∀ᶠ p in A8,∀i∈s p,∑a∈t p,m p i a<=n+1)(h:∀r<n+2,Adm (Bb s t m w js r)):Adm (λp=> ∑i∈s p,w p i*((∑a∈t p,(p:qL)^(j*m p i a))*(∑a∈t p,(p:qL)^m p i a)^js)):=by
 apply(Adm.sum (range (n+2))
  (F:=λr p=>(p:qL)^(j*r)*Bb s t m w js r p)
  (λr v=>(Adm.arg.pow _).mul (h r (mem_range.mp v)))).congr;filter_upwards [k] with p u
 simp only[Bb,bG];rw[bE (s:=range (n+2))];apply bA rfl;intro i q;let b:∀a∈t p,m p i a∈range (n+2):=λa o=>
  mem_range.mpr (uO ((bS (λ_ _=>uC _) o).trans (u i q)));rw[WT (w p i),bK];exact(sum_fiberwise_of_maps_to' b (λr=>(p:qL)^(j*r)*
  (w p i*(∑a∈t p,(p:qL)^m p i a)^js)))
end
end BM
end
namespace Top
variable{G H:Type*}[qN G][qN H]
variable(p:qF)(g:qJ G)(a:(qB p)ˣ)
def Hq:Set G:={x|(∃u v:G,u*v*(v*u)⁻¹=x)∨(∃u:G,u^p=x)∨(∃u:G,g u*(u^(a:qB p).val)⁻¹=x)}
def K:qA G:=uH (Hq p g a)
def D:qA G:= ⨅b:(qB p)ˣ,K p g b
lemma CY{x:G}:x∈D p g↔∀b:(qB p)ˣ,x∈K p g b:=TX
lemma Cm:D p g<=K p g a:=iInf_le _ a
lemma FG(x y:G):x*y*(y*x)⁻¹∈K p g a:=uF (show _∈Hq p g a from Or.inl ⟨x,y,rfl⟩)
lemma L4(x:G):x^p∈K p g a:=uF (show _∈Hq p g a from Or.inr (Or.inl ⟨x,rfl⟩))
lemma KH(x:G):g x*(x^(a:qB p).val)⁻¹∈K p g a:=uF (show _∈Hq p g a from Or.inr (Or.inr ⟨x,rfl⟩))
instance N20:(K p g a).Normal where
 conj_mem x hx y:=by let h:=(K p g a).mul_mem (FG p g a y x) hx;simpa[fV,qS,jX,zT] using h
instance P24:(D p g).Normal:=Subgroup.normal_iInf_normal (λb=>N20 p g b)
def e:qF:=kB p (qD (G⧸K p g a))
def Z:qA G where
 carrier:={x|x∈vK G∧x^p=1∧g x=x^(a:qB p).val}
 one_mem':=⟨(vK G).one_mem,WG _,by rw[jE,WG]⟩
 mul_mem':=by
  rintro x y ⟨d,c,b⟩ ⟨f,i,h⟩;let e:zC x y:=qQ.mp f x;refine⟨(vK G).mul_mem d f,?_,?_⟩
  ·rw[e.mul_pow,c,i,zY]
  ·rw[qT,b,h,e.mul_pow]
 inv_mem':=by simp_all
lemma Aa{x:G}:x∈Z p g a↔x∈vK G∧x^p=1∧g x=x^(a:qB p).val:=Iff.rfl
def C:qA G:=Z p g a⊓D p g
lemma Fn{x:G}:x∈C p g a↔x∈Z p g a∧x∈D p g:=Iff.rfl
lemma Ca:Z p g a<=vK G:=λ_ j=>j.1
lemma CS:C p g a<=Z p g a:=inf_le_left
lemma Ew:C p g a<=D p g:=inf_le_right
instance Q24:(Z p g a).Normal:=Subgroup.normal_of_le_center (Ca p g a)
instance N24:(C p g a).Normal:=Subgroup.normal_of_le_center ((CS p g a).trans (Ca p g a))
lemma SI(x y:G⧸K p g a):x*y=y*x:=by
 obtain⟨u,rfl⟩:=jV (K p g a) x;obtain⟨v,rfl⟩:=jV (K p g a) y;let q:=kM (K p g a);let h:q (u*v*(v*u)⁻¹)=1:=
  (yF _).2 (FG p g a u v);rwa[qT,jN,qT,qT,gG] at h
lemma E2(x:G⧸K p g a):x^p=1:=by obtain⟨u,rfl⟩:=jV (K p g a) x;exact(yF _).2 (L4 p g a u)
lemma FA(x:G):kM (K p g a) (g x)=kM (K p g a) x^(a:qB p).val:=by
 let h:kM (K p g a) (g x*(x^(a:qB p).val)⁻¹)=1:=
  (yF _).2 (KH p g a x);rwa[qT,jN,zD,gG] at h
abbrev Dd:fT (G⧸K p g a):={ (inferInstance:Group (G⧸K p g a)) with mul_comm:=SI p g a }
structure B8(j:G->qB p):Prop where
 mul (x y:G):j (x*y)=j x+j y
 scalar (x:G):j (g x)=(a:qB p)*j x
variable{p g a}{χ:G->qB p}{x:G}
namespace B8
lemma one(h:B8 p g a χ):χ 1=0:=by
 let b:=h.mul 1 1;rw[zY] at b;exact gI (show χ 1+χ 1=χ 1+0 by rw[jB];exact b.symm)
lemma inv(h:B8 p g a χ)(x:G):χ x⁻¹= -χ x:=by apply eq_neg_of_add_eq_zero_left;rw[←h.mul,jX,h.one]
lemma pow(h:B8 p g a χ)(x:G)(n:qF):χ (x^n)=(n:qB p)*χ x:=by
 induction n with
 |zero=>rw[kP,h.one,uI,xE]
 |succ n j=>rw[vI,h.mul,j,Nat.cast_succ,add_mul,zY]
def hom(h:B8 p g a χ):G→*qE (qB p) where
 toFun x:=uU (χ x)
 map_one':=qC uU h.one
 map_mul' x y:=qC uU (h.mul x y)
lemma LG[Qp p](h:B8 p g a χ):K p g a<=h.hom.ker:=by
 apply(yG _).mpr;rintro _ (⟨x,y,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩)
 ·change χ (x*y*(y*x)⁻¹)=0;rw[h.mul,h.inv,h.mul,h.mul,xC (χ y),add_neg_cancel]
 ·change χ (x^p)=0;simp[h.pow]
 ·change χ (g x*(x^(a:qB p).val)⁻¹)=0;rw[h.mul,h.inv,h.pow,h.scalar,vR,add_neg_cancel]
lemma Df[Qp p](h:B8 p g a χ)(j:x∈K p g a):χ x=0:=h.LG j
end B8
variable(p g a)[Qp p]
lemma H19{V:Type*}[qW V][qZ (qB p) V]{x:V}(j:∀k:V→+ qB p,k x=0):x=0:=by apply(Module.forall_dual_apply_eq_zero_iff (qB p) x).mp;intro k;exact j k.toAddMonoidHom
def Hj:{χ:G->qB p// B8 p g a χ}≃(zQ (G⧸K p g a)→+ qB p) where
 toFun χ:=(QuotientGroup.lift _ χ.2.hom χ.2.LG).toAdditiveLeft
 invFun φ:=⟨λx=>φ (wH (kM (K p g a) x)),by
  constructor
  ·intro u v;simp
  ·intro u;rw[FA,ofMul_pow,map_nsmul,fP,vR]⟩
 left_inv χ:=qV rfl
 right_inv φ:=by apply uQ;intro u;obtain⟨x,rfl⟩:=wH.surjective u;obtain⟨y,rfl⟩:=jV (K p g a) x;rfl
lemma Da:x∈K p g a↔∀χ:G->qB p,B8 p g a χ->χ x=0:=by
 refine⟨λj _ h=>h.Df j,?_⟩;intro j;let _:=Dd p g a;let q:=kM (K p g a);suffices wH (q x)=0 from(yF _).mp this;let _:qZ (qB p) (zQ (G⧸K p g a)):=
  cN λy=>E2 p g a y.toMul;exact H19 p fun k=>j _ ((Hj p g a).symm k).2
lemma Q16{V:Type*}[qW V][qI V][qZ (qB p) V]:qD (V→+ qB p)=qD V∧qD V=p^kB p (qD V):=by
 classical
 constructor
 ·exact zG ((AddMonoidHom.toZModLinearMapEquiv p).toEquiv.trans
   (Module.Basis.ofVectorSpace (qB p) V).toDualEquiv.symm.toEquiv)
 ·let b:=jK (K:=qB p) (V:=V);rw[b,vX,xL (qU:p.Prime).one_lt]
lemma Ll[qI G]:qD {χ:G->qB p// B8 p g a χ}=qD (G⧸K p g a)∧qD (G⧸K p g a)=p^e p g a:=by
 let _:=Dd p g a;let _:qZ (qB p) (zQ (G⧸K p g a)):=
  cN λy=>E2 p g a y.toMul;rw[zG (Hj p g a)];exact Q16 p (V:=zQ (G⧸K p g a))
lemma De[qI G]:qD (G⧸K p g a)=p^e p g a:=(Ll p g a).2
lemma Hi[qI G]:qD {χ:G->qB p// B8 p g a χ}=p^e p g a:=(Ll p g a).1.trans (Ll p g a).2
variable{p g a}{g':qJ H}{f:G→*H}
lemma G3{b:(qB p)ˣ}(j:a≠b):Z p g a<=K p g b:=by
 intro x hx;rw[Da];intro χ h
 have c:=h.scalar x;rw[hx.2.2,h.pow,vR] at c;exact(mul_eq_mul_right_iff.mp c).resolve_left (λe=>j (Units.ext e))
variable(p)(a)
lemma Cy(j:∀u,f (g u)=g' (f u)):(K p g a).map f<=K p g' a:=by
 apply WX.mpr;intro x hx;apply(Da p g' a).mpr;intro χ h
 exact(Da p g a).mp hx (χ∘f) ⟨by simp[h.mul],by simp[j,h.scalar]⟩
lemma JI(j:vA f)(k:∀u,f (g u)=g' (f u)):(K p g a).map f=K p g' a:=by
 refine jM (Cy p a k) ((yG _).mpr ?_);rintro _ (⟨x,y,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩)
 ·obtain⟨u,rfl⟩:=j x;obtain⟨v,rfl⟩:=j y;exact⟨_,FG p g a u v,by rw[qT,qT,jN,qT]⟩
 ·obtain⟨u,rfl⟩:=j x;exact⟨_,L4 p g a u,zD f u p⟩
 ·obtain⟨u,rfl⟩:=j x;exact⟨_,KH p g a u,by rw[qT,jN,zD,k]⟩
lemma GV(j:∀u,f (g u)=g' (f u)):(D p g).map f<=D p g':=by rintro _ ⟨x,c,rfl⟩;exact(CY p g').mpr λb=>Cy p b j ⟨x,Cm p g b c,rfl⟩
omit [Qp p] in
lemma ED(j:vA f)(k:∀u,f (g u)=g' (f u)):(Z p g a).map f<=Z p g' a:=by
 rintro _ ⟨x,d,rfl⟩;let⟨e,b,c⟩:=(Aa p g a).mp d;apply(Aa p g' a).mpr;refine⟨Porc.Pn j e,?_,?_⟩
 ·rw[←zD,b,jE]
 ·rw[←k,c,zD]
lemma Q8(j:vA f)(k:∀u,f (g u)=g' (f u)):(C p g a).map f<=C p g' a:=by
 rintro _ ⟨x,b,rfl⟩;exact⟨ED p a j k ⟨x,CS p g a b,rfl⟩,
  GV p k ⟨x,Ew p g a b,rfl⟩⟩
variable{p a}
lemma F13(j:∀u,f (g u)=g' (f u)) (s:qH (qB p)ˣ) (k:a∉s) (d:f x=1):∃w:G,f w=1∧(∀b∈s,w∈K p g b) ∧∀χ:G->qB p,B8 p g a χ→χ w=χ x:=by
 classical
 induction s using yK with
 | empty=>exact⟨x,d,by simp,λ_ _=>rfl⟩
 | @insert b s _ ih=>
  rw[cX,not_or] at k;obtain⟨y,hy,hs,hya⟩:=ih k.2
  let w:=(g y*(y^(b:qB p).val)⁻¹)^(((a:qB p)-b)⁻¹).val
  have h{c}{χ:G->qB p}(d:B8 p g c χ):χ w=((a:qB p)-b)⁻¹*(((c:qB p)-b)*χ y):=by
   simp[w,d.pow,d.mul,d.inv,d.scalar,add_mul,fQ]
  refine⟨w,by simp[w,j,hy],?_,?_⟩
  ·intro c hc;apply(Da p g c).mpr;intro χ hχ;rw[h hχ]
   rcases cX.mp hc with rfl | hc
   ·rw[yX,xE,xP]
   ·rw[hχ.Df (hs c hc),xP,xP]
  ·intro χ hχ
   rw[h hχ,inv_mul_cancel_left₀ (sub_ne_zero.mpr λe=>k.1 (Units.ext e)),hya χ hχ]
lemma KT(j:∀u,f (g u)=g' (f u)){z:H}(u:(qB p)ˣ->G)(k:∀a,f (u a)=z)(s:qH (qB p)ˣ)(T:qA G){v:G}(h:v∈T)(c:f v=z)(d:∀a∈s,∀w:G,(∀b∈s.erase a,w∈K p g b)->w∈T):∃y∈T,f y=z∧∀b∈s,kM (K p g b) y=kM (K p g b) (u b):=by
 classical
 suffices ∀t:qH (qB p)ˣ,t⊆s->
   ∃y∈T,f y=z∧∀b∈t,kM (K p g b) y=kM (K p g b) (u b) from
  this s (Finset.Subset.refl _);intro t U
 induction t using yK with
 |empty=>exact⟨v,h,c,by simp⟩
 | @insert a t l B=>
  let⟨e,x⟩:=Finset.insert_subset_iff.mp U;let⟨y,Y,m,V⟩:=B x;let o:f (y⁻¹*u a)=1:=by rw[qT,jN,m,k,jX]
  let⟨w,X,r,n⟩:=F13 j (s.erase a) (Finset.notMem_erase _ _) o;refine⟨y*w,T.mul_mem Y (d a e w r),by rw[qT,m,X,zT],?_⟩
  intro b hb;rcases cX.mp hb with rfl|hb
  ·rw[←gG,←jN,←qT];apply(yF _).mpr;apply(Da _ _ _).mpr;intro N q;rw[q.mul,q.inv,q.mul,n N q,←q.mul,zP,add_neg_cancel]
  ·let i:kM (K p g b) w=1:=(yF _).mpr
    (r b (Finset.mem_erase.mpr ⟨λh=>l (h▸hb),x hb⟩));rw[qT,i,zT,V b hb]
lemma Gr(p:qF)[Qp p](j:vA f) (k:∀u,f (g u)=g' (f u)):(D p g).map f=D p g':=by
 classical
 apply jM (GV p k);intro z t
 let h:∀a,∃u∈K p g a,f u=z:=by
  intro a;apply Subgroup.mem_map.mp;rw[JI p a j k];exact Cm p g' a t
 choose u w o using h;obtain⟨y,_,v,q⟩:=KT k u o cS ⊤ (vV _) (o 1) (by simp)
 refine⟨y,(CY p g).mpr λb=> ?_,v⟩;exact(yF _).mp
  ((q b (kV b)).trans ((yF _).mpr (w b)))
def Jp(p:qF)(g:qJ G):G→* ((b:(qB p)ˣ)->G⧸K p g b):=MonoidHom.pi λb=>kM (K p g b)
lemma Lt:vA (Jp p g):=by
 classical
 intro z;choose u k using λb=>jV (K p g b) (z b);let j:∀v,(1:G→*G) (g v)=g ((1:G→*G) v):=by simp
 obtain⟨y,_,_,o⟩:=KT j (z:=1) u (λ_=>rfl) cS ⊤
  (vV 1) rfl (by simp)
 exact⟨y,funext λb=>(o b (kV b)).trans (k b)⟩
lemma Mi[qI G]:qD (G⧸D p g)=p^ ∑a,e p g a:=by
 have j:(Jp p g).ker=D p g:=by
  ext x;rw[zO,CY];exact⟨λc b=>(yF _).mp (zB c b),λc=>funext λb=>(yF _).mpr (c b)⟩
 rw[←j,zG (ZS (Jp p g) Lt).toEquiv,wO];simp[De,uV]
lemma Jd(a:(qB p)ˣ)(j:vA f)(k:∀u,f (g u)=g' (f u))(b:f.ker<=K p g a):e p g a=e p g' a:=by
 unfold e;rw[←WA,←WA,←Subgroup.index_comap_of_surjective _ j,
  ←JI p a j k,TM b]
lemma e_eq(a:(qB p)ˣ)(j:vA f)(k:∀u,f (g u)=g' (f u))(b:f.ker<=D p g):e p g a=e p g' a:=Jd a j k (b.trans (Cm p g a))
lemma K20(a:(qB p)ˣ)(j:vA f) (k:∀u,f (g u)=g' (f u)) (d:f.ker<=D p g):(C p g a).map f=C p g' a⊓(Z p g a).map f:=by
 apply jM
 ·exact le_inf (Q8 p a j k) (Subgroup.map_mono (CS p g a))
 rintro _ ⟨b,x,c,rfl⟩;refine⟨x,⟨c,?_⟩,rfl⟩;rw[←TM d,Gr p j k];exact Ew p g' a b
lemma HO(p:qF)(a:(qB p)ˣ)(u:G≃*H)(j:∀x,u (g x)=g' (u x)):(Z p g a).map u.toMonoidHom=Z p g' a:=by
 apply jM (ED p a (f:=u.toMonoidHom) u.surjective j);intro y c;refine xB.mpr ?_
 let b:∀x,u.symm (g' x)=g (u.symm x):=by intro x;apply u.injective;rw[u.apply_symm_apply,j,u.apply_symm_apply]
 exact ED p a (f:=u.symm.toMonoidHom) u.symm.surjective b ⟨y,c,rfl⟩
lemma T15(a:(qB p)ˣ)(u:G≃*H)(j:∀x,u (g x)=g' (u x)):(C p g a).map u.toMonoidHom=C p g' a:=by
 unfold C;rw[Subgroup.map_inf _ _ _ u.injective,HO p a u j,
  Gr p (f:=u.toMonoidHom) u.surjective j]
lemma X20(p:qF)[Qp p](g:qJ G)(a:(qB p)ˣ):(K p g a).map g.toMonoidHom=K p g a:=JI p a (f:=g.toMonoidHom) g.surjective (λ_=>rfl)
lemma Cg(p:qF)[Qp p](g:qJ G):(D p g).map g.toMonoidHom=D p g:=Gr p (f:=g.toMonoidHom) g.surjective (λ_=>rfl)
lemma QK(p:qF)(g:qJ G)(a:(qB p)ˣ):(Z p g a).map g.toMonoidHom=Z p g a:=HO p a g (λ_=>rfl)
variable{N:qA G}[N.Normal]
lemma PP(a:(qB p)ˣ)(j:N.map g.toMonoidHom=N)(k:N<=D p g):e p g a=e p (yT N N g j) a:=e_eq a (jV N) (λ_=>rfl) (by rw[cA];exact k)
open Subgroup in
lemma Nz(g:qJ G)(a:(qB p)ˣ)(t:qH (qB p)ˣ){y:G}(j:y∈ ⨆b∈insert a t,Z p g b):g y*(y^(a:qB p).val)⁻¹∈ ⨆b∈t,Z p g b:=by
 classical
 rw[Finset.iSup_insert] at j;obtain⟨v,hv,w,hw,rfl⟩:=mem_sup_of_normal_left.mp j;let W:= ⨆b∈t,Z p g b;let k:W.map g.toMonoidHom=W:=by simp only[W,TW,QK]
 let c:g w∈W:=k▸(show g w∈W.map g.toMonoidHom from⟨w,hw,rfl⟩);let h:=(Aa p g a).mp hv;let d:zC w v:=fA.mp h.1 w;rw[qT,←d.eq,d.mul_pow,h.2.2,
  ←fA.mp ((center G).pow_mem h.1 (a:qB p).val) (g w),fV,
  ←qS,fI];exact W.mul_mem c (W.inv_mem (W.pow_mem hw _))
lemma S8(s:qH (qB p)ˣ)(j:a∉s):Disjoint (Z p g a) (⨆b∈s,Z p g b):=by
 classical
 induction s using yK with
 |empty=>simp
 | @insert b s _ v=>
  rw[cX,not_or] at j;apply Subgroup.disjoint_def.mpr;intro x h q
  let k:g x∈Z p g a:=by rw[←QK p g a];exact⟨x,h,rfl⟩
  let e:=Subgroup.disjoint_def.mp (v j.2)
   ((Z p g a).mul_mem k ((Z p g a).inv_mem ((Z p g a).pow_mem h _)))
   (Nz g b s q);obtain⟨_,u,w⟩:=(Aa p g a).mp h;by_contra o;let c:=orderOf_eq_prime u o;apply j.1;apply Units.ext;apply ZMod.val_injective p;apply pow_injOn_Iio_orderOf (x:=x) _ _ (w.symm.trans (gG.mp e))
  ·rw[Set.mem_Iio,c];exact ZMod.val_lt _
  ·rw[Set.mem_Iio,c];exact ZMod.val_lt _
lemma N12(p:qF)[Qp p](g:qJ G):iSupIndep (C p g):=by
 classical
 suffices iSupIndep (Z p g) from this.mono λa=>CS p g a
 exact iSupIndep_def.mpr λa=>by simpa using S8 (g:=g) (a:=a) (cS.erase a) (Finset.notMem_erase a _)
lemma SH(p:qF)[Qp p](g:qJ G)(x:G):kM (D p g) ((g^(p-1)) x)=kM (D p g) x:=by
 rw[←gG,←jN,←qT];apply(yF _).mpr;apply(CY p g).mpr;intro b;apply(Da p g b).mpr;intro k j
 let h:∀n:qF,k ((g^n) x)=(b:qB p)^n*k x:=by
  intro n
  induction n with
  |zero=>rw[kP,kP,zY];rfl
  |succ n o=>
   rw[xG,xG (b:qB p)];erw[j.scalar,o,qS]
 rw[j.mul,j.inv,h,WY b.ne_zero,zY,add_neg_cancel]
end Top
section
open Finset
namespace AE
def Bm(q h c:qF):qL:=∏i∈range c,((q:qL)^h-(q:qL)^i)
def G (q n:qF):qL:=∏i∈range n,((q:qL)^n-(q:qL)^i)
def coeff (q h c:qF):qL:=Bm q h c/G q c
def mu(q n:qF):qL:=(-1:qL)^n*(q:qL)^(n.choose 2)
variable{q:qF}
lemma GW(j:2<=q):1<(q:qL):=by exact_mod_cast (show 1<q from j)
lemma DG(j:2<=q):(q:qL)≠0:=ne_of_gt (gF vT (GW j))
lemma M7(j:2<=q)(n:qF):(q:qL)^(n+1)-1≠0:=sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (GW j) (Nat.succ_ne_zero n)))
@[simp] lemma A24(q h:qF):Bm q h 0=1:=by simp[Bm]
lemma PU(q h c:qF):Bm q h (c+1)=Bm q h c*((q:qL)^h-(q:qL)^c):=by simp[Bm,prod_range_succ]
lemma Mp(q h c:qF):Bm q (h+1) (c+1)= ((q:qL)^(h+1)-1)*(q:qL)^c*Bm q h c:=by
 unfold Bm;rw[prod_range_succ',kP]
 simp only [vI,←sub_mul,bD,prod_const,card_range];ring
@[simp] lemma Qm(q:qF):G q 0=1:=by simp[G]
lemma LZ(q n:qF):G q (n+1)=((q:qL)^(n+1)-1)*(q:qL)^n*G q n:=Mp q n n
lemma DC(j:2<=q)(n:qF):G q n≠0:=by
 induction n with
 |zero=>simp
 |succ n k=>
  rw[LZ];exact gA (gA (M7 j n)
   (cU n (DG j))) k
@[simp] lemma Q21(q:qF):mu q 0=1:=by simp[mu]
lemma LS(q n:qF):mu q (n+1)= -(q:qL)^n*mu q n:=by unfold mu;rw[Nat.choose_succ_succ' n 1,wP,zF,vI];ring
@[simp] lemma coeff_zero(q h:qF):coeff q h 0=1:=by simp[coeff]
lemma JV(q:qF){h c:qF}(j:h<c):coeff q h c=0:=by
 let a:Bm q h c=0:=
  bT (mem_range.mpr j)
   (show(q:qL)^h-(q:qL)^h=0 from yX _);simp[coeff,a]
lemma Mj(j:2<=q)(h c:qF):coeff q (h+1) (c+1)=(q:qL)^(c+1)*coeff q h (c+1)+coeff q h c:=by let k:=DG j;let b:=M7 j c;let d:=DC j c;unfold coeff;rw[Mp,PU,LZ];field_simp;ring
lemma Sh(j:2<=q)(h c:qF):coeff q h c= ∑b∈range (c+1),(((q:qL)^h)^b/G q b)*(mu q (c-b)/G q (c-b))/(q:qL)^((c-b)*b):=by
 let x:=(q:qL)^h;let T (b u:qF):=x^b/G q b*(mu q u/G q u)/(q:qL)^(u*b)
 have v:=DG j
 induction c with
 | zero=>simp
 | succ n ih=>
  let F b:=T b (n+1-b)
  let A b:=((q:qL)^b-1)*(q:qL)^n*F b
  let B b:=((q:qL)^(n+1)-(q:qL)^b)*(q:qL)^n*F b
  apply mul_left_cancel₀ (gA (M7 j n) (cU n v))
  rw[bG]
  have S (b:qF):((q:qL)^(n+1)-1)*(q:qL)^n*F b=A b+B b:=by unfold A B;ring
  change _=∑b∈range (n+1+1),((q:qL)^(n+1)-1)*(q:qL)^n*F b
  simp_rw[S];rw[kJ,sum_range_succ' A,sum_range_succ B]
  have e:A 0=0:=by simp[A]
  have f:B (n+1)=0:=by simp[B]
  have m:=M7 j n;have g:=DC j n
  have r:((q:qL)^(n+1)-1)*(q:qL)^n*coeff q h (n+1)=coeff q h n*(x-(q:qL)^n):=by
   unfold coeff x;rw[PU,LZ];field_simp
  rw[e,f,jB,jB,r,ih,bK,←kJ]
  apply bA rfl;intro b hb;have i:=kG (mem_range.mp hb)
  let u:=n-b
  have d:=DC j b;have a:=DC j u;have o:=M7 j b;have p:=M7 j u
  change T b u*(x-(q:qL)^n)=A (b+1)+B b
  unfold A B F;rw[Nat.succ_sub_succ_eq_sub,show n+1-b=u+1 by omega]
  change T b u*(x-(q:qL)^n)=_ * T _ u+_ * T _ (u+1)
  unfold T
  rw[LZ,LZ,LS,show n=b+u from (xV i).symm,Nat.add_assoc b u 1,zF _ b u]
  simp only [zF,jY,vI] at o p ⊢
  field_simp
  ring
lemma Hk(j:2<=q)(h c e:qF):(q:qL)^(-((c:qY)*(e:qY)))*coeff q h c= ∑b∈range (c+1),((q:qL)^((b:qY)*((h:qY)-(e:qY)))/G q b) *
    (mu q (c-b)*(q:qL)^(-(((c-b:qF):qY)*((e:qY)+(b:qY))))/G q (c-b)):=by
 rw[Sh j,bG];apply bA rfl;intro b hb;have k:=kG (mem_range.mp hb);have d:=DG j
 have g:(q:qL)^(-((c:qY)*(e:qY)))*((q:qL)^h)^b/(q:qL)^((c-b)*b)=
   (q:qL)^((b:qY)*((h:qY)-(e:qY))) *
    (q:qL)^(-(((c-b:qF):qY)*((e:qY)+(b:qY)))):=by
  rw[←jY,←fG,←fG,←fK d,←zpow_sub₀ d,
   ←fK d]
  congr 1;rw[vF,vF,uN k];ring
 linear_combination mu q (c-b)/G q b/G q (c-b)*g
lemma S14(j:2<=q)(h:qF):(∑c∈range (h+1),mu q c*coeff q h c)=if h=0 then 1 else 0:=by
 cases h with
 |zero=>simp
 |succ h=>
  let F(c:qF):=(q:qL)^c*mu q c*coeff q h c
  let a:∀c:qF,mu q (c+1)*coeff q (h+1) (c+1)=F (c+1)-F c:=by intro c;unfold F;rw[Mj j,LS];ring
  rw[sum_range_succ'];simp_rw[a];rw[sum_range_sub];simp[F,JV q (Nat.lt_succ_self h)]
section
open Module
variable(K W:Type*)[vE K][qK K][qW W][qZ K W][qI W]
lemma Lu(j:2<=q)(h c:qF)(k:c<=h):((∏i:qP c,(q^h-q^i.1):qF):qL)=Bm q h c:=by
 rw[ZB,Bm,←Fin.prod_univ_eq_prod_range];apply bH rfl;intro i _;rw[uN (vL (by omega:0<q) (xY i.isLt.le k))]
 simp[yR]
lemma F21(n:qF):(qD (cD (qP n) K):qL)=G (xH K) n:=by rw[Matrix.card_GL_field];exact Lu WZ n n jT
lemma H2(c:qF):(qD {v:qP c->W// fC K v}:qL)=Bm (xH K) (vZ K W) c:=by
 by_cases a:c<=vZ K W
 ·rw[card_linearIndependent a];exact Lu WZ _ c a
 ·have:IsEmpty {v:qP c->W// fC K v}:=
   ⟨λv=>a (by simpa using v.2.fintype_card_le_finrank)⟩
  rw[cF,uI];exact(bT (mem_range.mpr (cC a))
   (show(xH K:qL)^(vZ K W)-(xH K:qL)^(vZ K W)=0
    from yX _)).symm
def SV(c:qF):(Σ U:{U:qG K W// vZ K U=c},{v:qP c->U.1// fC K v}) ≃ {v:qP c->W// fC K v}:=by
 let f:{v:qP c->W// fC K v}->{U:qG K W// vZ K U=c}:=
  λv=>⟨yH K (zJ v.1),by rw[finrank_span_eq_card v.2,wB]⟩
 refine (Equiv.sigmaCongrRight ?_).trans (kQ f)
 intro U
 let g:{v:qP c->U.1// fC K v}->{v:qP c->W// fC K v}:=
  λv=>⟨U.1.subtype∘v.1,v.2.map' _ U.1.ker_subtype⟩
 have h(v):f (g v)=U:=by
  apply qV;refine yC ?_ ((f (g v)).2.trans U.2.symm)
  apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;exact(v.1 i).2
 refine wF (λv=>⟨g v,h v⟩) ⟨λv w e=>qV (funext λi=>qV (zB (qC jD (qC jD e)) i)),?_⟩
 rintro ⟨v,rfl⟩
 let w:qP c->(f v).1:=λi=>⟨v.1 i,wI (Set.mem_range_self i)⟩
 exact⟨⟨w,LinearIndependent.of_comp (f v).1.subtype v.2⟩,rfl⟩
lemma H10(c:qF):(qD {U:qG K W // vZ K U=c}:qL)=coeff (xH K) (vZ K W) c:=by
 classical
 let:=zU {U:qG K W // vZ K U=c};rw[coeff,eq_div_iff (DC WZ _),←H2 K W c,
  ←zG (SV K W c),uR,wZ]
 let j(U:{U:qG K W // vZ K U=c}):
   (qD {v:qP c->U.1 // fC K v}:qL)=
    G (xH K) c:=by
  rw[H2,U.2];rfl
 simp_rw[j];simp
lemma L13[qK (qG K W)](f:qF->qL):(∑U:qG K W,f (vZ K U))= ∑c∈range (vZ K W+1),f c*coeff (xH K) (vZ K W) c:=by
 classical
 let a:∀U∈(univ:qH (qG K W)),
   vZ K U∈range (vZ K W+1):=
  λU _=>mem_range.mpr (uO U.finrank_le);rw[←sum_fiberwise_of_maps_to' (g:=λU:qG K W=>vZ K U) a f];apply bA rfl;intro c _;rw[←H10,jG,zZ,sum_const,
  fP,zM]
open scoped Classical in
lemma N19(A:qG K W)[qK {U:qG K W// U<=A}]:(∑U:{U:qG K W// U<=A},mu (xH K) (vZ K U.1))=if A=⊥ then 1 else 0:=by
 let:=zU (qG K A);rw[←Equiv.sum_comp (Submodule.MapSubtype.orderIso A).toEquiv];change (∑U:qG K A,mu (xH K) (vZ K (U.map A.subtype)))=_;simp_rw[Submodule.finrank_map_subtype_eq];rw[L13,S14 WZ];simp only[Submodule.finrank_eq_zero]
end
def CG(q:qF)(j:qY)(e b u:qF):qL:=((q:qL)^((b:qY)*j)/G q b)*(mu q u*(q:qL)^(-((u:qY)*((e:qY)+(b:qY))))/G q u)
lemma SA{ι:Type*}[qK ι][uG ι](j:2<=q)(h c e:ι->qF):(∏i,(q:qL)^(-((c i:qY)*(e i:qY)))*coeff q (h i) (c i))= ∑b:∀i,qP (c i+1),∏i,CG q ((h i:qY)-(e i:qY)) (e i) (b i).val (c i-(b i).val):=by
 rw[←Fintype.prod_sum (λ(i:ι) (b:qP (c i+1))=>
  CG q ((h i:qY)-(e i:qY)) (e i) b.1 (c i-b.1))];apply bH rfl;intro i _;rw[Fin.sum_univ_eq_sum_range
  (λb=>CG q ((h i:qY)-(e i:qY)) (e i) b (c i-b))];exact Hk j _ _ _
end AE
end
/-!
The discrete rounding argument in §5.  The sample may follow any filter and
need not contain an entire residue class.  The common denominator argument is
adapted from the earlier Higman formalization, Paper/RationalTail.lean.
-/
section
open Filter Polynomial
open scoped Topology
lemma Hd(R:qL[X]):∃(D:qY) (S:qY[X]),(D:qL)≠0∧∀q:qF,((S.eval (q:qY):qY):qL)=(D:qL)*R.eval (q:qL):=by
 let T:=IsLocalization.integerNormalization (nonZeroDivisors qY) R;let⟨b,hb,k⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors qY) R;refine⟨b,T,by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp hb,?_⟩
 intro q;let j:=eval_map_apply (p:=T) (algebraMap qY qL) (q:qY);rw[k,eval_smul,map_natCast,zsmul_eq_mul] at j;exact j.symm
lemma M11{f:qF->qL}(P Q:qL[X])(k:Q≠0)(v:∀ᶠ p in A8,∃z:qY,f p=(z:qL))(o:Tendsto (λp=>f p-P.eval (p:qL)/Q.eval (p:qL)) A8 (𝓝 0)):f=ᶠ[A8] λp=>(P/Q).eval (p:qL):=by
 let R:=P/Q
 let h:Tendsto (λp=>f p-R.eval (p:qL)) A8 (𝓝 0):=by
  let a:=(P % Q).div_tendsto_atTop_zero_of_degree_lt Q (degree_mod_lt P k);let h:=o.add (a.comp (fS.mono_left Ak));rw[jB] at h;apply h.congr';filter_upwards [Cr k] with p u
  let c:=qC (eval (p:qL)) (EuclideanDomain.mod_add_div P Q);rw[eval_add,eval_mul] at c;change _+(P % Q).eval (p:qL)/Q.eval (p:qL)=_;rw[eq_sub_of_add_eq c,sub_div,cW _ u,sub_add_sub_cancel]
 let⟨D,S,e,g⟩:=Hd R;let a:=h.const_mul (D:qL);rw[xP] at a
 filter_upwards [v,a.eventually
  (Ioo_mem_nhds (neg_lt_zero.mpr vT) vT)] with i w q
 let⟨z,j⟩:=w
 let b:(D:qL)*(f i-R.eval (i:qL))=
   (((D:qY)*z-S.eval (i:qY):qY):qL):=by rw[j,Int.cast_sub,ZO,g,WF]
 change (D:qL)*(f i-R.eval (i:qL))∈Set.Ioo (-1:qL) 1 at q;rw[b,Set.mem_Ioo] at q
 let d:(D:qY)*z-S.eval (i:qY)=0:=by norm_cast at q;omega
 rw[d,Int.cast_zero] at b;exact gE.mp ((mul_eq_zero.mp b).resolve_left e)
end
section
namespace EH
open Filter Polynomial
open scoped Topology
def Ql(D:qL[X])(f:qF->qL):Prop:=D≠0∧∀ᶠ (p:qF) in A8,∃z:qY,D.eval (p:qL)*f p=(z:qL)
def Bz(f:qF->qL):Prop:=∃D,Ql D f∧∃a,Adm a∧∀ᶠ q in A8, |f q| ≤a q
namespace Bz
variable{f g:qF->qL}
lemma NR(j:Adm f):Bz f:=by
 let b:=(Adm.const 1).add (j.pow 2);let⟨P,Q,a,h⟩:=j;let⟨d,S,c,e⟩:=Hd P;refine⟨C (d:qL)*Q,⟨gA (C_ne_zero.mpr c) a,?_⟩,
  _,b,Eventually.of_forall λp=> ?_⟩
 ·filter_upwards [h,Cr a] with p k o
  refine⟨S.eval (p:qY),?_⟩;rw[k,e,eval_mul,eval_C,qS,mul_div_cancel₀ _ o]
 ·nlinarith[fD (|f p| - 1),sq_abs (f p)]
lemma mul(v:Bz f)(o:Bz g):Bz (λp=>f p*g p):=by
 let⟨D,⟨e,v⟩,a,c,h⟩:=v;let⟨E,⟨i,o⟩,b,d,k⟩:=o;refine⟨D*E,⟨gA e i,?_⟩,_,c.mul d,?_⟩
 ·filter_upwards [v,o] with p ⟨z,l⟩ ⟨w,j⟩
  refine⟨z*w,?_⟩;rw[ZO,←l,←j,eval_mul,mul_mul_mul_comm]
 filter_upwards [h,k] with p q u
 rw[abs_mul];exact fR q u (abs_nonneg _) ((abs_nonneg _).trans q)
lemma add(v:Bz f)(t:Bz g):Bz (λp=>f p+g p):=by
 let⟨D,⟨m,v⟩,a,j,h⟩:=v;let⟨E,⟨n,t⟩,b,l,k⟩:=t;let⟨d,S,c,o⟩:=Hd D;let⟨e,T,i,q⟩:=Hd E;refine⟨C (d:qL)*C (e:qL)*D*E,
  ⟨gA (gA (gA (C_ne_zero.mpr c) (C_ne_zero.mpr i)) m) n,?_⟩,
  _,j.add l,?_⟩
 ·filter_upwards [v,t] with p ⟨z,s⟩ ⟨w,r⟩
  refine⟨d*T.eval (p:qY)*z+e*S.eval (p:qY)*w,?_⟩;simp only[Int.cast_add,ZO,o,q,←s,←r,eval_mul,eval_C];ring
 filter_upwards [h,k] with p u y
 exact(abs_add_le _ _).trans (add_le_add u y)
lemma linear_combination{ι:Type*}(s:qH ι){F R:ι->qF->qL}(j:∀i∈s,Bz (F i))(k:∀i∈s,Adm (R i)):Bz (λp=> ∑i∈s,F i p*R i p):=by
 classical
 induction s using yK with
 |empty=>simpa using NR (Adm.const 0)
 | @insert a s o q=>
  simp at j k;simpa[Finset.sum_insert o] using
   (j.1.mul (NR k.1)).add (q j.2 k.2)
end Bz
lemma U13{D:qL[X]}{f g:qF->qL}{m:qF}{K:qL}
  (j:Ql D f) (k:Adm g) (b:D.natDegree < m)
  (c: ∀ᶠ p in A8, |f p-g p| ≤ K/(p:qL)^m):Adm f:=by
 let⟨P,Q,u,k⟩:=k;refine⟨D*P/Q,D,j.1,?_⟩
 suffices h:(λp:qF=>D.eval (p:qL)*f p)=ᶠ[A8] λp=>(D*P/Q).eval (p:qL) by
  filter_upwards [h,Cr j.1] with p w q
  exact(eq_div_iff q).mpr ((zM _ _).trans w)
 apply M11 (D*P) Q u j.2
 let d:Tendsto (λp:qF=> |D.eval (p:qL)/(p:qL)^m| * K) A8 (𝓝 0):=by
  let h:D.degree <((X:qL[X])^m).degree:=
   degree_lt_degree (by rw[natDegree_X_pow];exact b)
  let e:=(D.div_tendsto_atTop_zero_of_degree_lt (X^m) h).comp
   (fS.mono_left Ak)
  simpa using e.abs.mul_const K
 rw[tendsto_zero_iff_abs_tendsto_zero]
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
  (Eventually.of_forall λ_=>abs_nonneg _) ?_
 filter_upwards [c,k] with p w o
 rw[xF,eval_mul,WS,←o,←WF,abs_mul,abs_div,abs_of_nonneg (show 0<=(p:qL)^m by positivity)]
 exact(jU w (abs_nonneg _)).trans_eq (by ring)
end EH
end

-- Reconstruct a group from generators, powers and commutators.
namespace Recon
open scoped commutatorElement
variable{G H:Type*}[qN G][qN H]
variable{d:qF}
section
lemma H3{s:Set G}{x:G}(j:∀y∈s,⁅x,y⁆∈uH s){z:G}(k:z∈uH s):x*z*x⁻¹∈uH s:=by
 let h:uH s≤
   (uH s).comap (cT x).toMonoidHom:=by apply(yG _).2;intro y o;change cT x y∈uH s;rw[conj_eq_commutatorElement_mul];exact(uH s).mul_mem (j y o) (uF o)
 exact h k
variable[qI G]
lemma B25{s:Set G}{x:G}{m:qF}(d:0 < m)
  (v:x^m∈uH s) (o: ∀y∈s, ⁅x,y⁆ ∈ uH s)
  {z:G} (r:z∈uH (insert x s)):
  ∃i < m,∃a∈uH s,x^i*a=z:=by
 let H:=uH s
 have n:H.map (cT x).toMonoidHom=H:=uL (WX.mpr λ_ k=>H3 o k) (WM (cT x).injective).ge
 have j:z∈Submonoid.closure (insert x s):=by rwa[←Subgroup.closure_toSubmonoid_of_finite]
 clear r
 induction j using Submonoid.closure_induction_right with
 | one=>exact⟨0,d,1,H.one_mem,by simp⟩
 | mul_right a _ g hg ih=>
  obtain⟨i,l,b,c,rfl⟩:=ih
  rcases hg with he | hg
  ·subst g
   obtain⟨y,e,rfl⟩:=(show b∈H.map (cT x).toMonoidHom by rwa[n])
   change ∃j < m,∃a∈H,x^j*a=x^i*(x*y*x⁻¹)*x
   rw[qS,fW,←qS,←vI]
   by_cases h:i+1 < m
   ·exact⟨i+1,h,_,e,rfl⟩
   rw[show i+1=m by omega]
   exact⟨0,d,_,H.mul_mem v e,by simp⟩
  ·exact⟨i,l,_,H.mul_mem c (uF hg),(qS ..).symm⟩
lemma RL{s:Set G}{x:G}{m:qF}(j:0 < m)
  (k:x^m∈uH s) (b: ∀y∈s, ⁅x,y⁆ ∈ uH s):
  qD (uH (insert x s))<=m*qD (uH s):=by
 let f:qP m×uH s->G:=λt=>x^t.1.1*t.2.1
 have h(z:uH (insert x s)):∃u,f u=z.val:=by
  obtain⟨i,l,a,e,g⟩:=B25 j k b z.2;exact⟨(⟨i,l⟩,⟨a,e⟩),g⟩
 choose u hu using h
 simpa using vD u (λa b e=>qV ((hu a).symm.trans ((qC f e).trans (hu b))))
end
def tail(w:qP d->G)(b:qF):qA G:=
 uH {z | ∃i,b<=i.1∧w i=z}
lemma Cf{w:qP d->G}{b:qF}{j:qP d}(k:b<=j.1):w j∈tail w b:=
 uF ⟨j,k,rfl⟩
lemma Cw{w:qP d->G}{b c:qF}(h:b<=c):tail w c<=tail w b:=by
 apply WI;rintro _ ⟨i,a,rfl⟩;exact⟨i,h.trans a,rfl⟩
lemma CE(x:qP d->G):tail x 0=uH (zJ x):=by
 unfold tail;simp[true_and];rfl
lemma GQ(x:qP (d+1)->G)(b:qF):tail x (b+1)=tail (λi:qP d=>x i.succ) b:=by simp[tail,Fin.exists_fin_succ]
lemma LB(x:qP (d+1)->G):tail x 0=uH (insert (x 0) (zJ (λi:qP d=>x i.succ))):=by
 rw[CE,Fin.range_fin_succ];rfl
def BG(K:qA G)(x:qP d->G)(i:qP d):qA G:=K⊔tail x (i.1+1)
lemma Cx(K:qA G)(x:qP d->G)(i:qP d):K<=BG K x i:=le_sup_left
lemma Ha(K:qA G)(x:qP (d+1)->G)(i:qP d):BG K x i.succ=BG K (λj=>x j.succ) i:=by simp[BG,GQ]
lemma FV(w:qP d->G)(i:qP d):BG ⊥ w i=tail w (i.1+1):=bot_sup_eq _
structure BL(K:qA G)(x:qP d->G)(m:qP d->qF):Prop where
 pos: ∀i,0 < m i
 power: ∀i,x i^m i∈BG K x i
 base: ∀i,∀y∈K, ⁅x i,y⁆ ∈ BG K x i
 comm: ∀i j,i < j→ ⁅x i,x j⁆ ∈ BG K x i
lemma BL.rest{m:qP (d+1)->qF}{x:qP (d+1)->G}
  {K:qA G} (h:BL K x m):
  BL K (λi:qP d=>x i.succ) (λi=>m i.succ):=⟨λi=>h.pos i.succ,
  λi=>Ha K x i ▸ h.power i.succ,
  λi z k=>Ha K x i ▸ h.base i.succ z k,
  λi j e=>Ha K x i ▸ h.comm i.succ j.succ (Nat.succ_lt_succ e)⟩
lemma BL.head{K:qA G}{x:qP (d+1)->G}{m:qP (d+1)->qF}
  (h:BL K x m):
  let s:=(K:Set G) ∪ zJ (λj:qP d=>x j.succ)
  x 0^m 0∈uH s ∧ ∀y∈s, ⁅x 0,y⁆ ∈ uH s:=by
 intro s
 have e:BG K x 0=uH s:=by simp[s,BG,GQ,CE,vY]
 rw[←e];refine⟨h.power 0,?_⟩
 rintro y (hy | ⟨j,rfl⟩)
 ·exact h.base 0 y hy
 exact h.comm 0 j.succ (Nat.succ_pos _)
lemma Kl[qI G]{K:qA G}{x:qP d->G}{m:qP d->qF}
  (h:BL K x m):
  qD (uH ((K:Set G) ∪ zJ x))≤
   (∏i,m i)*qD K:=by
 induction d with
 | zero=>simp
 | succ d j=>
  rw[Fin.range_fin_succ,Set.union_insert,Fin.prod_univ_succ,qS]
  exact(RL (h.pos 0) h.head.1 h.head.2).trans
   (uZ _ (j h.rest))
section
variable[qI G][qI H]
omit [qI H] in
lemma R0{P:qA G}(f:G→*H){b:qP d->H}(h:uH (zJ b)=⊤)(j:∀i,∃z∈P,f z=b i)(k:qD P<=qD H):cP (f.comp P.subtype):=by
 let c:vA (f.comp P.subtype):=by apply jW.mp;rw[wN,WB];apply top_unique;rw[←h];apply(yG _).2;rintro _ ⟨i,rfl⟩;exact j i
 exact c.bijective_of_nat_card_le k
lemma Gv{K:qA (G×H)}
  {x:qP d->G} {y:qP d->H} {m:qP d->qF}
  (j:uH (zJ x)= ⊤) (k:uH (zJ y)= ⊤)
  (h:BL K (λi=>(x i,y i)) m)
  (b:(∏i,m i)*qD K<=qD G)
  (c:(∏i,m i)*qD K<=qD H):
  ∃e:G ≃* H,(∀i,e (x i)=y i) ∧ ∀z∈K,e z.1=z.2:=by
 let v:qP d->G×H:=λi=>(x i,y i);let P:=uH ((K:Set (G×H)) ∪ zJ v)
 let g: ∀i,v i∈P:=λi=>uF
  (show v i∈(K:Set (G×H)) ∪ zJ v from Or.inr ⟨i,rfl⟩)
 let u:=vH _ (R0 (P:=P) (wM G H) j
  (λi=>⟨v i,g i,rfl⟩) ((Kl h).trans b))
 let w:=vH _ (R0 (P:=P) (WO G H) k
  (λi=>⟨v i,g i,rfl⟩) ((Kl h).trans c))
 let q(z:G×H) (o:z∈P):(u.symm.trans w) z.1=z.2:=
  qC w (u.symm_apply_apply ⟨z,o⟩)
 refine⟨_,λi=>q (v i) (g i),λz o=>q z ?_⟩;exact uF (show z∈(K:Set (G×H)) ∪ zJ v from Or.inl o)
end
section
abbrev B7(m:qP d->qF):=(i:qP d)->qP (m i)
variable{m:qP d->qF}
def word(x:qP d->G)(a:B7 m):G:=((List.finRange d).map (λi=>x i^(a i).val)).prod
lemma El(f:G→*H)(x:qP d->G)(a:B7 m):f (word x a)=word (λi=>f (x i)) a:=by simp[word,map_list_prod,List.map_map,Function.comp_def]
lemma Cu(x:qP d->G)(y:qP d->H)(a:B7 m):word (λi=>(x i,y i)) a=(word x a,word y a):=by
 apply zI
 ·exact El (wM G H) _ _
 ·exact El (WO G H) _ _
lemma Ke{D:qA G}{x:qP d->G}{a:B7 m}(h:∀i,(a i).val≠0->x i∈D):word x a∈D:=by
 apply D.list_prod_mem;intro z k;obtain⟨i,_,rfl⟩:=List.mem_map.mp k;by_cases j:(a i).val=0
 ·rw[j,kP];exact D.one_mem
 exact D.pow_mem (h i j) _
lemma Hz{D:qA G}{x:qP d->G}(h:∀i,x i∈D)(a:B7 m):word x a∈D:=Ke λi _=>h i
lemma Fz(K:qA G)(x:qP d->G){i:qP d}{a:B7 m} (k:∀j,j<=i->(a j).val=0):word x a∈BG K x i:=
 Ke λj h=>Subgroup.mem_sup_right (Cf (show i < j from cC (mt (k j) h)))
end
section
variable[qI G]
lemma MP{s:Set G}{C:G->Prop}(j:C 1)(k:∀x∈s,∀y,C y->C (x*y)){z:G}(b:z∈uH s):C z:=by
 have a:z∈Submonoid.closure s:=by rwa[←Subgroup.closure_toSubmonoid_of_finite]
 clear b
 induction a using Submonoid.closure_induction_left with
 |one=>exact j
 |mul_left x o y _ q=>exact k x o y q
lemma Rv{s:Set G}{D:qA G}(j:∀a∈s,∀z∈D,a*z*a⁻¹∈D){a:G}(k:a∈uH s):∀z∈D,a*z*a⁻¹∈D:=by
 apply MP (C:=λb=>∀z∈D,b*z*b⁻¹∈D) _ _ k
 ·intro z o;simpa using o
 ·intro x q y w z o;simpa[fV,qS] using j x q _ (w z o)
lemma Gt{s:Set G}{D:qA G}{b:G}(j:∀a∈s,∀z∈D,a*z*a⁻¹∈D)(k:∀a∈s,⁅a,b⁆∈D){a:G}(c:a∈uH s):⁅a,b⁆∈D:=by
 refine MP (C:=λu=>⁅u,b⁆∈D) ?_ ?_ c
 ·simp
 ·intro x o y q;rw[fH];exact D.mul_mem (j x o _ q) (k _ o)
lemma JQ{s:Set G}{D:qA G}(j:∀a∈s,∀z∈D,a*z*a⁻¹∈D)(k:∀a∈s,∀b∈s,⁅a,b⁆∈D):⁅uH s,uH s⁆≤D:=by apply jF.mpr;intro a o b q;refine Gt j ?_ o;intro x w;rw[←fJ,D.inv_mem_iff];exact Gt j (λy u=>k y u _ w) q
omit [qI G] in
lemma Ra{s:Set G}{x:G}(j:∀y∈s,⁅x,y⁆∈uH s){z:G}(k:z∈⁅uH s,uH s⁆):x*z*x⁻¹∈⁅uH s,uH s⁆:=by
 let f:=(cT x).toMonoidHom
 let b:(uH s).map f<=uH s:=by rintro _ ⟨a,e,rfl⟩;exact H3 j e
 let c:=ZI f k;rw[yL] at c;exact xT b b c
end
section
variable{m:qP d->qF}
lemma Pv{m:qP (d+1)->qF}(x:qP (d+1)->G)(a:B7 m):word x a=x 0^(a 0).val*word (m:=λi:qP d=>m i.succ) (λi=>x i.succ) (λi=>a i.succ):=by simp[word,←List.ofFn_eq_map,List.ofFn_succ,List.prod_cons]
variable[qI G]
lemma BL.ER{x:qP d->G}(h:BL ⊥ x m) {z:G} {b:qF} (c:z∈tail x b):∃a:B7 m,word x a=z ∧ ∀i:qP d,i.1 < b->(a i).val=0:=by
 induction d generalizing z b with
 | zero=>
  exact⟨λi=>wV i,by simp[tail] at c;simp[word,c],λi=>wV i⟩
 | succ d ih=>
  cases b with
  | zero=>
   rw[LB] at c;have o:=h.head.1;have n:=h.head.2;rw[vY,cG,bot_sup_eq] at o n
   obtain⟨k,hk,a,ha,hka⟩:=B25 (h.pos 0) o
    (λy hy=>n y (Or.inr hy)) c
   rw[←CE] at ha;obtain⟨v,hv,_⟩:=ih h.rest ha
   exact⟨TG (α:=λi=>qP (m i)) ⟨k,hk⟩ v,by simpa only [Pv,WN,yZ,hv] using hka,by simp⟩
  | succ b=>
   rw[GQ] at c;obtain⟨v,hv,ht⟩:=ih h.rest c;refine⟨TG (α:=λi=>qP (m i)) ⟨0,h.pos 0⟩ v,?_,?_⟩
   ·simp only [Pv,WN,yZ,kP,zY,hv]
   simpa[Fin.forall_fin_succ] using ht
lemma BL.E10{x:qP d->G}(h:BL ⊥ x m)
  (j:uH (zJ x)= ⊤):
  vA (word (m:=m) x):=by
 intro z
 obtain⟨a,b,_⟩:=h.ER (show z∈tail x 0 by rw[CE,j];trivial)
 exact⟨a,b⟩
end
section
variable{ι:Type*}
lemma NG(x y z:G):⁅x,y⁆*(y*⁅x,z⁆*y⁻¹)*⁅y,z⁆=(x*⁅y,z⁆*x⁻¹)*⁅x,z⁆*(z*⁅x,y⁆*z⁻¹):=by simp[fF,qS]
structure Bd(f:G→*H)(x:ι->H)(a:ι->qJ G)(c:ι->ι->G):Prop where
 inj:vN f
 act:∀i w,f (a i w)=x i*f w*(x i)⁻¹
 comm:∀i j,f (c i j)=⁅x i,x j⁆
def A22(a:ι->qJ G)(c:ι->ι->G):Prop:=∀i j k,c i j*a j (c i k)*c j k=a i (c j k)*c i k*a k (c i j)
variable{a b:ι->qJ G}{c c':ι->ι->G}{f:G→*H}{x:ι->H}
lemma Bd.Ld(h:Bd f x a c):A22 a c:=by intro i j k;apply h.inj;simp[qT,h.act,h.comm];exact NG _ _ _
lemma Bd.HX(h:Bd f x a c)(i j:ι)(z:G):a i (a j z)*c i j=c i j*a j (a i z):=by apply h.inj;simp[h.act,h.comm,fF,qS]
lemma Bd.MI{B:Type*}[qN B]{o:G→*B}{y:ι->B}(h:Bd f x a c)(k:Bd o y a c')(i j:ι):(c i j)⁻¹*c' i j∈vK G:=by
 rw[qQ];intro u;obtain⟨v,rfl⟩:=(a j).surjective u;obtain⟨w,rfl⟩:=(a i).surjective v;apply fN (a:=c i j);rw[←qS (c i j),←h.HX,qS (a i _),zP,
  qS (c i j)⁻¹,zP,k.HX]
end
section
variable{p:qF}
def Ay(p:qF)(W:qA G):qA G:=⁅(⊤ :qA G),W⁆ ⊔ uH ((λx:G=>x^p) '' (W:Set G))
lemma M5(W:qA G){f:G→*H}(j:vA f):(Ay p W).map f=Ay p (W.map f):=by
 rw[Ay,Ay,Subgroup.map_sup,yL,
  ←vW,jW.mpr j,cQ];simp[Set.image_image,zD]
lemma Gu{x y u v:G}(j:x*u⁻¹∈vK G)(k:y*v⁻¹∈vK G):⁅x,y⁆=⁅u,v⁆:=by
 let e(z t w:G)(h:z*t⁻¹∈vK G):⁅z,w⁆=⁅t,w⁆:=by
  let a:=z*t⁻¹;let i:a*t=z:=fW _ _;let g(x:G):zC a x:=(show zC x a from qQ.mp h x).symm;conv_lhs=>rw[←i];rw[fH,(g _).eq,fI,
   (g w).commutator_eq,zT]
 rw[e x u y j,←fJ y u,e y v u k,fJ]
lemma Rc(K:qA G){N:qA G}(j:N<=vK G):⁅K⊔N,K⊔N⁆=⁅K,K⁆:=by
 let _:=Subgroup.normal_of_le_center j;refine jM (jF.mpr ?_)
  (xT le_sup_left le_sup_left);intro x k y o;obtain⟨u,h,z,g,rfl⟩:=yB.mp k;obtain⟨v,i,t,e,rfl⟩:=yB.mp o
 rw[Gu (u:=u) (v:=v) (by rw[qQ.mp (j g) u,fI];exact j g)
  (by rw[qQ.mp (j e) v,fI];exact j e)]
 exact uP h i
lemma Nh[qI G][Qp p](j:jL p G){W:qA G}[W.Normal](k:W≠⊥):∃z∈W,z∈vK G∧orderOf z=p:=by
 let _:=j.isNilpotent;let b:=Porc.L14 k;let c:=
  (j.to_subgroup _).card_eq_or_dvd.resolve_left (mt (cL _).mpr b);let⟨z,o⟩:=exists_prime_orderOf_dvd_card' p c;exact⟨z.1,z.2.1,z.2.2,(Subgroup.orderOf_coe z).trans o⟩
lemma ML[qI G][V:Qp p](j:jL p G)(K:qA G)(k:qM G≤⁅K,K⁆ ⊔ Ay p (qM G)):⁅K,K⁆=qM G:=by
 induction l:qD G using ZG generalizing G with
 |_ n X=>
  refine jM (xT le_top le_top) ?_;by_cases b:qM G=⊥
  ·rw[b];exact bot_le
  obtain⟨z,_,u,y⟩:=Nh j b;let N:=WR z;let c:N<=vK G:=Subgroup.zpowers_le.mpr u;let _:=Subgroup.normal_of_le_center c;let d:qD N=p:=(Nat.card_zpowers z).trans y;let q:=kM N;let g:vA q:=jV _;let e:=Subgroup.map_mono (f:=q) k;rw[Subgroup.map_sup,yL,M5 _ g,
   Lr g] at e
  let o:qD (G⧸N)<n:=by rw[←l,N.card_eq_card_quotient_mul_card_subgroup,d];exact lt_mul_right xJ V.out.one_lt
  let i:⁅K.map q,K.map q⁆=qM (G⧸N):=
   X _ o (j.to_quotient N) (K.map q) e rfl
  let m:qM G≤⁅K,K⁆ ⊔ N:=by
   rw[←cA N,←wD,←WX,
    yL,Lr g,i]
  let r:∀x∈N,x^p=1:=by intro x U;let b:(⟨x,U⟩:N)^qD N=1:=pow_card_eq_one';rw[d] at b;exact qC jD b
  let _:(K⊔N:qA G).Normal:=Subgroup.Normal.of_commutator_le G
   (m.trans (sup_le_sup_right (wG K) N))
  let normal:(⁅K,K⁆:qA G).Normal:=by
   rw[←Rc K c];infer_instance
  refine k.trans (sup_le jT (sup_le (jF.mpr ?_) ((yG _).mpr ?_)))
  ·intro x _ w a;obtain⟨v,t,z,u,rfl⟩:=yB.mp (m a);let h:⁅x,z⁆=1:=fX.mpr
    (qQ.mp (c u) _);rw[gC,h,zT,fI];exact Subgroup.commutator_le_right ⊤ _ (uP (vV _) t)
  ·rintro _ ⟨w,a,rfl⟩;obtain⟨v,t,z,u,rfl⟩:=yB.mp (m a);let s:zC v z:=qQ.mp (c u) v;change (v*z)^p∈⁅K,K⁆;rw[s.mul_pow,r _ u,zT];exact(⁅K,K⁆:qA G).pow_mem t _
end
section
variable{p r:qF}{K W:qA G}{x:qP d->G}
lemma MH[qI G](K:qA G)[K.Normal](A:qA (G⧸K)):qD (A.comap (kM K))=qD A*qD K:=by
 apply kT
  (Nat.pos_of_ne_zero (A.comap (kM K)).index_ne_zero_of_finite);rw[Subgroup.index_mul_card,Subgroup.index_comap_of_surjective _ (jV K),
  ←qS,A.index_mul_card,←K.card_eq_card_quotient_mul_card_subgroup]
structure Av(p:qF)(W:qA G)(x:qP d->G):Prop where
 generate:tail x 0=W
 power:∀i,x i^p∈tail x (i.1+1)
 action:∀i,∀g:G,⁅g,x i⁆∈tail x (i.1+1)
lemma Av.FJ(h:Av p W x)(k:0 < p):
  BL ⊥ x (λ_=>p):=by
 refine⟨λ_=>k,λi=>by rw[FV];exact h.power i,
  by simp,λi j o=> ?_⟩
 rw[FV];exact Cw (Nat.succ_le_succ (le_of_lt o)) (h.action j (x i))
lemma Av.U21(h:Av p K x){z:G}(j:z^p∈K)(k:∀g:G,⁅g,z⁆∈K):Av p (K⊔WR z) (TG (α:=λ_=>G) z x):=by
 constructor
 ·rw[LB];simp[WN,yZ];rw[←Set.singleton_union,vY,←Subgroup.zpowers_eq_closure,
   ←CE,h.generate,sup_comm]
 ·simp[Fin.forall_fin_succ,GQ,h.generate,j,h.power]
 simp[Fin.forall_fin_succ,GQ,h.generate,k,h.action]
lemma Av.extend[qI G][hp:Qp p](j:jL p G) [K.Normal][W.Normal] (h:Av p K x) (k:K<=W) (c:qD W=p^r*qD K):∃y:qP (d+r)->G,Av p W y ∧∀b,tail y (b+r)=tail x b:=by
 induction r generalizing d K with
 | zero=>
  have e:K=W:=uL k (by simpa using c.le)
  exact⟨x,e ▸ h,λ_=>rfl⟩
 | succ r ih=>
  let q:=kM K
  have i:W.map q≠ ⊥ :=by
   rw[ne_eq,Subgroup.map_eq_bot_iff,cA]
   intro h
   exact (lt_mul_right xJ (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero r))).not_ge
    (by rw[zM,←c];exact yU h)
  obtain⟨_,⟨z,hz,rfl⟩,hc,hp⟩:=Nh (j.to_quotient K) i
  have m:K⊔WR z=(WR (q z)).comap q:=by rw[←MonoidHom.map_zpowers,wD,cA,sup_comm]
  have n:(K⊔WR z).Normal:=by
   rw[m];let _:=Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hc)
   infer_instance
  have o:Av p (K⊔WR z) (TG (α:=λ_=>G) z x):=by
   apply h.U21
   ·rw[←cA K,zO,zD]
    exact hp ▸ pow_orderOf_eq_one (q z)
   intro g;rw[←cA K,zO,fE,fL];exact qQ.mp hc (q g)
  obtain⟨y,hy,htail⟩:=ih o (sup_le k (Subgroup.zpowers_le.mpr hz))
   (by rw[m,MH,Nat.card_zpowers,hp,c,vI,qS])
  rw[show d+(r+1)=d+1+r by omega]
  refine⟨y,hy,λb=> ?_⟩
  rw[show b+(r+1)=b+1+r by omega,htail,GQ]
  simp only [yZ]
lemma JO[qI G][Qp p](j:jL p G)[W.Normal](k:qD W=p^d):∃x:qP d->G,Av p W x:=by
 let h:Av p ⊥ (wV:qP 0->G):=
  ⟨by simp[CE],λi=>wV i,λi=>wV i⟩
 let g:=h.extend (r:=d) j (W:=W) bot_le (by simp[k])
 rw[Nat.zero_add] at g;exact g.imp λ_ e=>e.1
lemma Av.FK[qI G](h:Av p W x)
  (b:0 < p) (c:qD W=p^d):
  ∃e:B7 (λ_:qP d=>p)≃W,∀a,(e a:G)=word x a:=by
 let k: ∀i,x i∈W:=λi=>h.generate ▸ Cf (uC i.1);let f:B7 (λ_:qP d=>p)->W:=λa=>⟨word x a,Hz k a⟩
 let j:vA f:=by
  intro z
  obtain⟨a,g,_⟩:=(h.FJ b).ER
   (show z.1∈tail x 0 by rw[h.generate];exact z.2)
  exact⟨a,qV g⟩
 refine⟨wF f (j.bijective_of_nat_card_le ?_),λ_=>rfl⟩;rw[B7,wO,c];simp
end
section
variable{r p:qF}
abbrev Bo(r:qF):=Σ j:qP r,qP j.1
lemma FB(r:qF):qD (Bo r)=r.choose 2:=by
 rw[Bo,uR];simp
 induction r with
 |zero=>simp
 |succ r j=>
  rw[Fin.sum_univ_castSucc,Nat.choose_succ_succ];simpa[Fin.val_castSucc,Fin.val_last,wP,xC] using
   qC (λn=>n+r) j
abbrev FR(p d r:qF):=(qP d->qP d->qP p)×(Bo r->qP d->qP p)
lemma Mz(p d r:qF):qD (FR p d r)=p^(d*d+d*r.choose 2):=by
 simp only[FR,jS,vJ,zK,FB,
  zF,jY]
structure B3(o:r<=d)(u:FR p d r)(x:qP d->G):Prop where
 power:∀i,x i^p=word (m:=λ_=>p) x (u.1 i)∧
  ∀j,j<=i->(u.1 i j).val=0
 comm:∀i j (e:i<j)(h:j.1<r),
  let a:=u.2 ⟨⟨j.1,h⟩,⟨i.1,e⟩⟩
  ⁅x i,x j⁆=word (m:=λ_=>p) x a∧∀k,k<=i->(a k).val=0
lemma BL.K0[qI G]{x:qP d->G} (h:BL ⊥ x (λ_=>p)) (k:r<=d):∃u:FR p d r,B3 k u x:=by
 let e (i:qP d) (g:G) (b:g∈BG ⊥ x i):
   ∃a:B7 (λ_:qP d=>p),g=word x a ∧ ∀j,j<=i->(a j).val=0:=by
  rw[FV] at b;let⟨a,b,f⟩:=h.ER b;exact⟨a,b.symm,λ_ w=>f _ (uO w)⟩
 choose a o using λi=>e i _ (h.power i)
 choose c q using λij:Bo r=>e _ _ (h.comm
  ⟨ij.2.1,gH (gF ij.2.isLt ij.1.isLt) k⟩
  ⟨ij.1.1,gH ij.1.isLt k⟩ ij.2.isLt)
 exact⟨(a,c),o,λi j e h=>q ⟨⟨j.1,h⟩,⟨i.1,e⟩⟩⟩
lemma B3.MW{x:qP d->G}{y:qP d->H} {u:FR p d r} {k:r<=d} (b:B3 k u x) (c:B3 k u y) (g:0 < p) (v:∀i j,i < j->r<=j.1→ ⁅x i,x j⁆ = 1) (o:∀i j,i < j->r<=j.1→ ⁅y i,y j⁆ = 1):
  BL ⊥ (λi=>(x i,y i)) (λ_=>p):=by
 refine⟨λ_=>g,?_,by simp,?_⟩
 ·intro i
  change (x i^p,y i^p)∈ _;rw[(b.power i).1,(c.power i).1,←Cu];exact Fz _ _ (b.power i).2
 intro i j e
 by_cases h:j.1 < r
 ·change (⁅x i,x j⁆,⁅y i,y j⁆)∈ _
  rw[(b.comm i j e h).1,(c.comm i j e h).1,←Cu];exact Fz _ _ (b.comm i j e h).2
 rw[show ⁅(x i,y i),(x j,y j)⁆ = 1 from
  zI (v i j e (le_of_not_gt h)) (o i j e (le_of_not_gt h))]
 exact(BG _ _ _).one_mem
abbrev Ht(p d:qF):=(qP d->qP p)->(qP d->qP p)->(qP d->qP p)
lemma SW{ι:Type*}(A:ι->Type*)[∀i,qN (A i)][∀i,qI (A i)] (W:∀i,qA (A i)) (x:∀i,qP d->A i) (M:ι->Ht p d) (v:r<=d) (s:0 < p) (w:∀i,Av p (W i) (x i)) (y:∀i,qD (W i)=p^d)
  (B:∀i j k,j < k->r<=k.1→ ⁅x i j,x i k⁆ = 1) (D:∀i a b,word (m:=λ_=>p) (x i) (M i a b)=
   word (m:=λ_=>p) (x i) a*word (m:=λ_=>p) (x i) b):
  qD (zJ M)<=p^(d*d+d*r.choose 2):=by
 choose u K using λi=>((w i).FJ s).K0 v
 let o:∀i j,u i=u j->M i=M j:=by
  intro i j g;let h:=(K i).MW (g.symm ▸ K j) s (B i) (B j);let z:=λk=>(x i k,x j k)
  let B(u:qP d->qP p):word (m:=λ_=>p) z u∈tail z 0:=
   Hz (λ_=>Cf (uC _)) u
  funext a b;obtain⟨c,l,_⟩:=h.ER ((tail z 0).mul_mem (B a) (B b));simp only [z,Cu,Prod.mk_mul_mk,TU.injEq] at l
  let eq(i:ι) (h:word (m:=λ_=>p) (x i) c=
    word (m:=λ_=>p) (x i) a*word (m:=λ_=>p) (x i) b):M i a b=c:=by
   let⟨e,g⟩:=(w i).FK s (y i);apply e.injective;apply qV;rw[g,g,D,h]
  exact(eq i l.1).trans (eq j l.2).symm
 choose t f using λz:zJ M=>z.2;let n:=λz:zJ M=>u (t z);rw[←Mz];apply vD n;exact λz V q=>qV ((f z).symm.trans ((o _ _ q).trans (f V)))
end
section
variable{p n w:qF}{a:qP d->qF}
lemma S1[qI G][IsMulCommutative G][hp:Qp p] (k:jL p G) (x:qP d->G):∃a:qP d->qF,BL ⊥ x (λi=>p^a i) ∧qD (tail x 0)=p^(∑i,a i):=by
 induction d with
 | zero=>
  exact⟨wV,by constructor<;>intro i<;>exact wV i,by simp[CE]⟩
 | succ d ih=>
  let v:=λi:qP d=>x i.succ;let K:=tail v 0;let q:=kM K;obtain⟨m,hm⟩:=(k.to_quotient K).exists_orderOf_eq_pow (q (x 0));obtain⟨b,hb,hcard⟩:=ih v
  refine⟨TG (α:=λ_=>qF) m b,⟨λ_=>TE hp.out.pos _,?_,?_,?_⟩,?_⟩
  ·rw[Fin.forall_fin_succ];refine⟨?_,λi=> ?_⟩
   ·rw[WN,FV,Fin.val_zero,GQ];change x 0^(p^m)∈K;rw[←cA K,zO,zD,←hm];exact pow_orderOf_eq_one _
   rw[yZ,Ha];exact hb.power i
  ·simp
  ·simp[fL.mpr (mul_comm' _ _)]
  ·have c:tail x 0=(WR (q (x 0))).comap q:=by
    rw[←MonoidHom.map_zpowers,wD,cA,
     LB,←Set.singleton_union,vY,←Subgroup.zpowers_eq_closure]
    exact qC (λU=>WR (x 0)⊔U) (CE v).symm
   rw[c,MH,Nat.card_zpowers,hm,Fin.sum_univ_succ];simp[WN,yZ,zF,K,hcard]
abbrev GJ(p w:qF)(a:qP d->qF):=(qP d->B7 (λi=>p^a i))×(qP d->qP w->qP p)
lemma G10(p w:qF)(a:qP d->qF):qD (GJ p w a)=p^(((∑i,a i)+w)*d):=by
 let h:qD (B7 (λi=>p^a i))=p^(∑i,a i):=by rw[B7,wO];simp[uV]
 rw[GJ,jS,vJ,h];simp[jY,zF,mul_pow]
abbrev Fg(n d w:qF):={v:qP d->qP (n+1) // (∑i,(v i).val)+w=n}
abbrev Dg(p n d w:qF):=Σ v:Fg n d w,GJ p w (λi=>(v.1 i).val)
lemma M3(p n d w:qF):qD (Dg p n d w)<=(n+1)^d*p^(n*d):=by
 classical
 have j:qD (Fg n d w)<=(n+1)^d:=by
  simpa[vJ,zK] using
   vD (λv:Fg n d w=>v.1) uT
 rw[Dg,uR]
 refine xY ?_ (kU _ j)
 rw[jG,←kH,←fO,←wX];exact cY λv _=>by rw[G10,v.2]
structure G0(c:GJ p w a)(x:qP d->G)(u:qP w->G):Prop where
 support:∀i j,j<=i->(c.1 i j).val=0
 power:∀i,x i^(p^a i)=
  word x (c.1 i)*word (m:=λ_=>p) u (c.2 i)
lemma G0.JB{x:qP d->G}{u:qP w->G}{y:qP d->H}{v:qP w->H} {c:GJ p w a} (h:G0 c x u) (k:G0 c y v) {D:qA (G×H)} (b:∀j,(u j,v j)∈D) (i:qP d):(x i,y i)^(p^a i)∈BG D (λj=>(x j,y j)) i:=by
 change (x i^(p^a i),y i^(p^a i))∈_
 rw[h.power,k.power,←Prod.mk_mul_mk,←Cu,←Cu]
 exact(BG _ _ _).mul_mem (Fz _ _ (h.support i)) (Cx _ _ _ (Hz b _))
lemma MA[qI G][f:Qp p]
  (c:jL p G) (r:qD G=p^n)
  {W:qA G} [W.Normal] (A:qM G<=W) (B:qD W=p^w)
  {x:qP d->G} (H:uH (zJ x)= ⊤)
  {u:qP w->G} (K:Av p W u):
  ∃t:Dg p n d w,G0 t.2 x u:=by
 let q:=kM W;let y:=q ∘ x
 let _:IsMulCommutative (G⧸W):=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr A
 let⟨b,h,g⟩:=S1 (c.to_quotient W) y
 let o:(∑i,b i)+w=n:=by
  apply kE f.out.two_le
  let L:tail y 0= ⊤ :=by
   rw[CE,show y=q ∘ x from rfl,wQ,←cQ,
    H,←vW]
   exact jW.mpr (jV W)
  rw[L,TV] at g;change p^((∑i,b i)+w)=p^n;rw[zF,←g,←B,←W.card_eq_card_quotient_mul_card_subgroup,r]
 let v:Fg n d w:=⟨λi=>⟨b i,by
  let N:b i≤ ∑j,b j:=
   Finset.single_le_sum (λ_ _=>uC _) (kV i)
  omega⟩,o⟩
 let⟨e,F⟩:=K.FK f.out.pos B
 let l (i:qP d): ∃a:B7 (λj=>p^b j),∃z:qP w->qP p,
   (∀j,j<=i->(a j).val=0) ∧
   x i^(p^b i)=word x a*word (m:=λ_=>p) u z:=by
  let k:=h.power i;rw[FV] at k;let⟨a,E,s⟩:=h.ER k
  let M:(word x a)⁻¹*x i^(p^b i)∈W:=by
   rw[←cA W,zO,qT,jN,El,zD];change (word y a)⁻¹*y i^(p^b i)=1;rw[E,jX]
  let⟨z,D⟩:=e.surjective ⟨_,M⟩;refine⟨a,z,λj V=>s j (uO V),?_⟩;rw[←F,D];exact(zP _ _).symm
 choose t z J C using l;exact⟨⟨v,(t,z)⟩,J,C⟩
end
section
variable{p n w r s b:qF}
abbrev GR(w b:qF):={t:Bo w// ¬t.1.1<b}
lemma SP(hb:b<=w):qD (GR w b)=w.choose 2-b.choose 2:=by
  let e:Bo b≃ {t:Bo w// t.1.1<b}:=
    { toFun:=λt=>⟨⟨⟨t.1.1,gH t.1.isLt hb⟩,t.2⟩,t.1.isLt⟩
      invFun:=λt=>⟨⟨t.val.1.1,t.2⟩,t.val.2⟩
      left_inv:=λ_=>rfl
      right_inv:=λ_=>rfl };rw[←FB,←FB,zG e,
    jG,jG,jG];exact Fintype.card_subtype_compl (λt:Bo w=>t.1.1<b)
abbrev FC(p n d w r s b:qF):=Dg p n d w×FR p w r× (Bo d->qP w->qP p)×(qP s->GR w b->qP p)
structure Ec(q:r<=w)(f:qP s->qP d)
  (t:FC p n d w r s b) (x:qP d->G) (u:qP w->G):Prop where
 outer:G0 t.1.2 x u
 inner:B3 q t.2.1 u
 central:∀i j,i < j->r<=j.1→ ⁅u i,u j⁆ = 1
 comm:∀i j (o:i < j), ⁅x i,x j⁆ =
  word (m:=λ_=>p) u (t.2.2.1 ⟨j,⟨i.1,o⟩⟩)
 action:∀i j,∃a:qP w->qP p, ⁅x (f i),u j⁆ = word (m:=λ_=>p) u a ∧
  (∀k:qP w,k.1 < max b (j.1+1)->(a k).val=0) ∧
  ∀k:qP w,∀hj:j < k,∀hk:¬k.1 < b,
   a k=t.2.2.2 i ⟨⟨k,⟨j.1,hj⟩⟩,hk⟩
lemma D25[qI G][hp:Qp p] (D:jL p G) (E:qD G=p^n) (H:qD (qM G)=p^w) {x:qP d->G} (J:uH (zJ x)= ⊤) {u:qP w->G} (K:Av p (qM G) u) (N:r<=w) (f:qP s->qP d) (O:∀i j,i < j->r<=j.1→ ⁅u i,u j⁆ = 1)
  (hb:∀i j, ⁅x (f i),u j⁆∈tail u b):∃t:FC p n d w r s b,Ec N f t x u:=by
 obtain⟨a,l⟩:=MA D E jT H J K;have h:=K.FJ hp.out.pos;obtain⟨v,C⟩:=h.K0 N
 choose c hc _ using λy z:G=>h.ER (show ⁅y,z⁆∈tail u 0 by rw[K.generate];exact uP (vV _) (vV _))
 let F:Bo d->qP w->qP p:=
  λij=>c (x ⟨ij.2.1,gF ij.2.isLt ij.1.isLt⟩) (x ij.1)
 have k (i:qP s) (j:qP w): ⁅x (f i),u j⁆∈tail u (max b (j.1+1)):=by
  cases max_choice b (j.1+1) with
  | inl e=>rw[e];exact hb _ _
  | inr e=>rw[e];exact K.action _ _
 choose A hA hAs using λi j=>h.ER (k i j)
 let B:qP s->GR w b->qP p:=
  λi t=>A i ⟨t.val.2.1,gF t.val.2.isLt t.val.1.isLt⟩ t.val.1
 refine⟨(a,v,F,B),l,C,O,λi j _=>(hc (x i) (x j)).symm,?_⟩;exact λi j=>⟨A i j,(hA i j).symm,hAs i j,λ_ _ _=>rfl⟩
end
section
variable{ι C:Type*}{p n w r s b:qF}
lemma M1[qI ι][qI C] (A:ι->Type*) [∀i,qN (A i)][∀i,qI (A i)] (x:∀i,qP d->A i) (g:∀i,qJ (A i)) (code:ι->C) (b:∀i,qD (A i)=p^n) (v:∀i,uH (zJ (x i))= ⊤) (o:∀i j,code i=code j→
   ∃e:A i≃*A j,∀k,e (x i k)=x j k) (m:∀i j,(∃e:A i≃*A j,∀z,e (g i z)=g j (e z))->i=j):qD ι<=qD C*p^(n*d):=by
 classical
 let _:=zU C
 have hfib(c:C):qD {i// code i=c}<=p^(n*d):=by
  cases gB {i// code i=c} with
  | inl h=>
   simp
  | inr h=>
   obtain⟨a⟩:=h;let I:={i// code i=c};choose e he using λi:I=>o i.1 a.val (i.2.trans a.2.symm);let tag:=λi:I=>λk=>e i (g i.1 (x i.1 k))
   have r:vN tag:=by
    intro i j hij;let u:=(e i).trans (e j).symm
    apply qV;apply m;refine⟨u,?_⟩
    suffices u.toMonoidHom.comp (g i.1).toMonoidHom=(g j.1).toMonoidHom.comp u.toMonoidHom from λz=>vS this z
    apply uW (v _);rintro _ ⟨k,rfl⟩
    change (e j).symm (tag i k)=g j.1 ((e j).symm (e i (x i.1 k)))
    rw[hij,he i,←he j];simp[tag]
   refine(vD tag r).trans_eq ?_;rw[vJ,b a.val,zK,jY]
 rw[zG (kQ code).symm,uR];refine(cY (λc _=>hfib c)).trans_eq ?_;rw[wX,kH,fO,jG]
end
section
variable{p n w s b:qF}
lemma SZ[qI G][qI H][hp:Qp p] {x:qP d->G} {y:qP d->H} {u:qP w->G} {v:qP w->H} {f:qP s->qP d} {t t':FC p n d w w s b} (c:qD G=p^n) (g:qD H=p^n) (o:qD (qM G)=p^w)
  (r:uH (zJ x)= ⊤) (B:uH (zJ y)= ⊤) (E:Av p (qM G) u) (J:qM G≤⁅uH (x '' zJ f),uH (x '' zJ f)⁆ ⊔ Ay p (qM G)) (h:Ec jT f t x u) (N:Ec jT f t' y v)
  (O:t.1=t'.1) (P:t.2.1.1=t'.2.1.1) (Q:t.2.2.1=t'.2.2.1) (R:∀i j, ⁅(x (f i),y (f i)),(u j,v j)⁆∈tail (λk=>(u k,v k)) j.1):∃e:G≃*H,(∀i,e (x i)=y i) ∧ ∀j,e (u j)=v j:=by
 let _:=(kD c).isNilpotent;let _:=(kD g).isNilpotent;let z:=λi=>(u i,v i);let X:=λi=>(x i,y i);let D:=tail z 0;have T:∀i,z i∈D:=λ_=>Cf (uC _)
 have U:∀i,z i^p∈tail z (i.1+1):=by
  intro i;change (u i^p,v i^p)∈ _;rw[(h.inner.power i).1,(N.inner.power i).1,←P,←Cu,←FV];exact Fz _ _ (h.inner.power i).2
 have V:∀i j,i < j→ ⁅X i,X j⁆∈D:=by
  intro i j hij;change (⁅x i,x j⁆, ⁅y i,y j⁆)∈D;rw[h.comm _ _ hij,N.comm _ _ hij,Q,←Cu];exact Hz T _
 have W:∀a∈X '' zJ f,∀j, ⁅a,z j⁆∈tail z j.1:=by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩;exact R i
 have Z:(tail z 0).map (wM G H)=qM G:=by
  rw[CE,cQ,←wQ];exact(CE u).symm.trans E.generate
 let S:=X '' zJ f
 have allX(i j:qP d): ⁅X i,X j⁆∈D:=by
  rcases lt_trichotomy i j with e|rfl|e
  ·exact V _ _ e
  ·simp
  rw[←fJ];exact D.inv_mem (V _ _ e)
 have cs:∀a∈S,∀b∈S, ⁅a,b⁆∈D:=by
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩;exact allX i j
 let F:=wM G H;have hproj:D.map F<=(⁅uH S,uH S⁆ :qA (G×H)).map F:=by
  unfold D S F;rw[Z,yL,cQ,Set.image_image];exact(ML (kD c) _ J).ge
 have hcard:qD (D.map F)=p^w:=(qC (λA:qA G=>qD A) Z).trans o
 let K:=F.ker⊓D
 have hnorm(i:qF):∀a∈S,∀b∈tail z i,a*b*a⁻¹∈tail z i:=by
  intro a e b T;refine H3 ?_ T;rintro _ ⟨j,hj,rfl⟩;exact Cw hj (W _ e j)
 have hder: ⁅uH S,uH S⁆ ≤ D:=JQ (hnorm 0) cs
 have hsize:p^w*qD K=qD D:=by
  rw[←hcard,←Subgroup.relIndex_ker];exact Subgroup.relIndex_mul_card _ _
 let L:= ⁅K,D⁆
 have hL:L<=K:=le_inf ((xT inf_le_left jT).trans (Subgroup.commutator_le_left _ _)) ((xT inf_le_right jT).trans (wG D))
 have hcL{v b:G×H} (hv:v∈D) (hb:b∈L):⁅v,b⁆∈L:=by
  rw[←fJ];exact L.inv_mem (uP (hL hb) hv)
 have htri:BL L z (λ_=>p):=by
  have htail(j:qP w):tail z (j.1+1)<=BG L z j:=le_sup_right
  refine⟨λ_=>hp.out.pos,λj=>htail j (U j),
   λj b hb=>Cx _ _ _ (hcL (T j) hb),?_⟩
  intro j k hjk;obtain⟨v,hv,he⟩:=hproj (ZI F (T j))
  have B:v⁻¹*z j∈K:=by
   refine⟨?_,D.mul_mem (D.inv_mem (hder hv)) (T j)⟩;change F _=1;rw[qT,jN,he,jX]
  have hcomm:⁅v⁻¹*z j,z k⁆∈L:=uP B (T k);have E:=L.mul_mem (hcL (hder hv) hcomm) hcomm;rw[←conj_eq_commutatorElement_mul] at E;rw[←zP v (z j),fH]
  exact(BG _ _ _).mul_mem (Cx _ _ _ E)
   (htail j (Cw (show j.1+1<=k.1 from hjk) (Gt (hnorm _) (λa e=>W a e k) (wG _ hv))))
 have hbound:=Kl htri
 rw[vY,cG,←CE,
  sup_eq_right.mpr (show L<=tail z 0 from hL.trans inf_le_right),Finset.prod_const,kH,wB,←hsize] at hbound
 have he:L=K:=uL hL
  (Nat.le_of_mul_le_mul_left hbound (TE hp.out.pos w))
 have hdesc(i:qF):K<=(⊤ :qA (G×H)).lowerCentralSeries i:=by
  induction i with
  | zero=>exact le_top
  | succ i ih=>exact he.ge.trans (xT ih le_top)
 have hb:=hdesc (Group.nilpotencyClass (G×H));rw[Subgroup.lowerCentralSeries_nilpotencyClass,le_bot_iff] at hb;rw[hb,Subgroup.card_bot,zT] at hsize
 have hD:qD (tail z 0)=p^w:=hsize.symm
 have hder:⁅uH S,uH S⁆ = D:=by
  apply uL hder;rw[←hsize,←hcard]
  exact(yU hproj).trans
   (xQ _ (F.subgroupMap_surjective _))
 let m:=λi=>p^(t.1.1.1 i).val
 have htotal:(∏i,m i)*qD (tail z 0)=p^n:=by
  dsimp only [m];rw[hD,uV,←zF,t.1.1.2]
 have houter:=N.outer;rw[←O] at houter
 have htri:BL D X m:=by
  refine⟨λ_=>TE hp.out.pos _,h.outer.JB houter T,?_,
   λi j e=>Cx _ _ _ (V i j e)⟩
  intro i a R;apply Cx;rw[fF];refine D.mul_mem ?_ (D.inv_mem R);rw[←hder] at R ⊢;apply Ra _ R;rintro _ ⟨j,_,rfl⟩;exact wG _ (hder.symm ▸ allX i j)
 obtain⟨e,hex,hez⟩:=Gv r B htri
  (htotal.trans c.symm).le (htotal.trans g.symm).le
 exact⟨e,hex,λi=>hez (z i) (T i)⟩
end
section
variable{p b w n s:qF}{W:qA G}
lemma Gx(p:qF)(W:qA G)[W.Normal]:Ay p W<=W:=by refine sup_le (Subgroup.commutator_le_right _ _) ((yG _).mpr ?_);rintro _ ⟨z,e,rfl⟩;exact W.pow_mem e _
lemma Lv(p:qF)(W:qA G)[W.Normal]:(Ay p W).Normal:=by
 constructor;intro z j g;let f:=(cT g).toMonoidHom;let h:vA f:=(cT g).surjective;let i:W.map f=W:=Subgroup.Normal.map_conj_eq W g;let e:=ZI f j;rwa[M5 _ h,i] at e
lemma MK[qI G][Qp p](j:jL p G){B:qA G}[B.Normal][W.Normal](k:B<=W)(hb:b<=w)(c:qD W=p^w)(d:qD B=p^(w-b)):∃x:qP w->G,Av p W x∧tail x b=B:=by
 let⟨v,g⟩:=JO j d;let h:qD W=p^b*qD B:=by rw[c,d,←zF,xV hb]
 let e:∃x:qP (w-b+b)->G,Av p W x∧tail x b=B:=by let⟨x,i,e⟩:=g.extend j k h;refine⟨x,i,?_⟩;simpa only[Nat.zero_add,g.generate] using e 0
 rwa[zW hb] at e
end
section
variable{w b p:qF}{m:qP w->qF}
lemma K4{x:qP w->G}{a:B7 m}(h:∀i,i.1<b->(a i).val=0):word x a∈tail x b:=Ke λi j=>Cf (le_of_not_gt (mt (h i) j))
end
end Recon
section

-- Control the denominators in the reconstruction.
namespace Denom
open Subgroup Module Finset
variable{p d s:qF}{G:Type*}[qN G]
abbrev Cc(G:Type*)[qN G](s:qF):={v:qP s->G// uH (zJ v)=⊤}
abbrev F18(G:Type*)[qN G](s:qF):MulAction (qJ G) (Cc G s) where
 smul g v:=⟨g∘v.1,by
  erw[wQ,←cQ g.toMonoidHom,
   v.2,←vW];exact jW.mpr g.surjective⟩
 one_smul _:=rfl
 mul_smul _ _ _:=rfl
lemma RG(G:Type*)[qN G][qI G](s:qF):qD (qJ G)∣qD (Cc G s):=by
 let _:=F18 G s;let _:qK (yP.Quotient (qJ G) (Cc G s)):=
  zU _;rw[zG (MulAction.selfEquivSigmaOrbits (qJ G) (Cc G s)),
  uR];apply Finset.dvd_sum;intro o _;let v:=o.out;let f:qJ G->MulAction.orbit (qJ G) v:=
  λg=>⟨g•v,g,rfl⟩;suffices cP f from(zG (wF f this)).dvd;constructor
 ·intro g h j
  let a:g.toMonoidHom=h.toMonoidHom:=by apply uW v.2;rintro _ ⟨i,rfl⟩;exact zB (qC jD (qC jD j)) i
  exact kX λx=>vS a x
 ·rintro⟨k,g,rfl⟩;exact⟨g,rfl⟩
section
variable[qI G]
lemma N4(v:qP s->G):uH (zJ v)=⊤ ↔uH (zJ (kM (GrF G)∘v))=⊤ :=by
 rw[wQ,←cQ];constructor
 ·intro h;rw[h,←vW];exact jW.mpr (jV _)
 ·intro h;apply frattini_nongenerating;rw[←cA (GrF G),←wD,h,Subgroup.comap_top]
def L19{α β:Type*}(P:α->Prop):{x:α×β// P x.1}≃{a:α// P a}×β where
 toFun x:=(⟨x.val.1,x.2⟩,x.val.2)
 invFun x:=⟨(x.1.1,x.2),x.1.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
def Sq(G:Type*)[qN G][qI G](s:qF):Cc G s≃Cc (G⧸GrF G) s×(qP s->GrF G):=by
 let e:=
  ((Equiv.refl (qP s)).arrowCongr
   (Subgroup.groupEquivQuotientProdSubgroup (s:=GrF G))).trans
    (Equiv.arrowProdEquivProdArrow _ _ _);refine(cO e ?_).trans
  (L19 (λv:qP s->G⧸GrF G=>uH (zJ v)=⊤));exact λv=>N4 v
variable[Qp p]
lemma Fo(j:jL p G)(x y:G):x^p∈GrF G∧x*y*(y*x)⁻¹∈GrF G:=by
 let _:=j.isNilpotent
 let k:∀H:qA G,IsCoatom H->x^p∈H∧x*y*(y*x)⁻¹∈H:=by
  intro H o;let _:H.Normal:=Group.normalizerCondition_of_isNilpotent.normal_of_coatom H o;let h:=
   H.index_eq_card.symm.trans (j.maximalIndex o);let _:=isCyclic_of_prime_card h;let _:=IsCyclic.commGroup (α:=G⧸H);constructor
  ·apply(yF _).mp;change kM H (x^p)=1;rw[zD,←h];exact pow_card_eq_one'
  ·apply(yF _).mp;change kM H (x*y*(y*x)⁻¹)=1;rw[qT,jN,qT,qT,gG];exact zM _ _
 simp only[GrF,Order.radical,TX,Set.mem_ofPred_eq];exact⟨λH o=>(k H o).1,λH o=>(k H o).2⟩
abbrev Dd(j:jL p G):fT (G⧸GrF G):={ (inferInstance:qN (G⧸GrF G)) with
  mul_comm:=by
   intro u v;obtain⟨x,rfl⟩:=jV (GrF G) u;obtain⟨y,rfl⟩:=jV (GrF G) v;let h:kM (GrF G) (x*y*(y*x)⁻¹)=1:=
    (yF _).mpr (Fo j x y).2;rwa[qT,jN,qT,qT,gG] at h }
lemma E2(j:jL p G)(x:G⧸GrF G):x^p=1:=by obtain⟨u,rfl⟩:=jV (GrF G) x;exact(yF _).mpr (Fo j u u).1
end
section
variable{V:Type*}[fT V][Qp p][qZ (qB p) (zQ V)]
lemma JW(p:qF)[Qp p][qZ (qB p) (zQ V)](v:qP s->V):uH (zJ v)=⊤ ↔yH (qB p) (zJ (wH∘v))=⊤ :=by
 let e:qA V ≃o qG (qB p) (zQ V):=
  Subgroup.toAddSubgroup.trans (wE p)
 let h:e (uH (zJ v))=yH (qB p) (zJ (wH∘v)):=by
  apply jM
  ·apply e.le_symm_apply.mp;apply(yG _).mpr;rintro _ ⟨i,rfl⟩;change wH (v i)∈yH (qB p) (zJ (wH∘v));exact wI (show wH (v i)∈zJ (wH∘v) from⟨i,rfl⟩)
  ·apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;change v i∈uH (zJ v);exact uF (show v i∈zJ v from⟨i,rfl⟩)
 rw[←h,←e.map_top,e.injective.eq_iff]
lemma R9[qI V](j:s=vZ (qB p) (zQ V)):(qD (Cc V s):qL)=AE.G p s:=by
 let k:Cc V s≃
   {v:qP s->zQ V// fC (qB p) v}:=by
  refine cO ((Equiv.refl (qP s)).arrowCongr wH) ?_;intro v;rw[JW p];let b:=
   (wB s).trans j;constructor
  ·exact λh=>linearIndependent_of_top_le_span_of_card_eq_finrank h.ge b
  ·exact λh=>Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card h).trans b)
 rw[zG k,AE.H2,ZJ,←j];rfl
end
def gl(p d:qF):qF:=∏i∈range d,(p^d-p^i)
lemma Gb(j:2<=p)(d:qF):(gl p d:qL)=AE.G p d:=by
 rw[gl,←Fin.prod_univ_eq_prod_range];exact AE.Lu j _ _ jT
lemma L21(j:2<=p)(d:qF):gl p (d+1)=(p^(d+1)-1)*p^d*gl p d:=by
 apply Nat.cast_injective (R:=qL)
 rw[Gb j,AE.LZ,vF,vF,
  uN (Nat.one_le_pow _ _ (by omega:0<p)),wY,
  yR,yR,Gb j]
lemma NP(j:2<=p)(s k:qF):gl p s*(p^k)^s∣gl p (s+k):=by
 induction k with
 |zero=>simp
 |succ k o=>
  rw[←Nat.add_assoc,L21 j,vI p k,mul_pow,←qS (gl p s)];rw[zM _ (gl p (s+k))];exact Nat.mul_dvd_mul o (dvd_mul_of_dvd_right (pow_dvd_pow p (xR s k)) _)
lemma N22(j:2<=p)(b:s<=d):gl p s∣gl p d:=by obtain⟨k,rfl⟩:=ZF b;exact dvd_trans (dvd_mul_right _ _) (NP j s k)
lemma R2(p d:qF):gl p d<=p^(d*d):=by
 calc
  _≤ ∏_∈range d,p^d:=Finset.prod_le_prod' (λ_ _=>xS _ _)
  _=_:=by rw[prod_const,card_range,jY]
lemma Lf(j:2<=p)(d:qF):0<gl p d:=by
 apply Nat.pos_of_ne_zero;exact λh=>AE.DC j d ((Gb j d).symm.trans (by rw[h,uI]))
variable[qI G][Qp p]
lemma MM(j:qD G=p^d):∃s k:qF,d=s+k∧qD (Cc G s)=gl p s*(p^k)^s:=by
 have c:=(qU:p.Prime);have a:=kD j;let _:=Dd a
 let _:qZ (qB p) (zQ (G⧸GrF G)):=
  cN (λu=>E2 a u.toMul)
 let s:=vZ (qB p) (zQ (G⧸GrF G))
 have f:qD (G⧸GrF G)=p^s:=by
  let _:qK (zQ (G⧸GrF G)):=zU _;have e:=Module.card_eq_pow_finrank (K:=qB p) (V:=zQ (G⧸GrF G));rw[ZJ] at e;exact(zG wH).trans (jG.trans e)
 obtain⟨k,b⟩:=kA.mp (a.to_subgroup (GrF G));refine⟨s,k,?_,?_⟩
 ·apply pow_right_injective₀ c.pos c.ne_one
  change p^d=p^(s+k);rw[←j,uE (GrF G),f,b,zF]
 ·rw[zG (Sq G s),jS,vJ,zK,b];congr 1
  apply Nat.cast_injective (R:=qL);rw[Gb c.two_le];exact R9 rfl
lemma Jh(j:qD G=p^d):qD (qJ G)∣gl p d:=by obtain⟨s,k,rfl,b⟩:=MM j;let a:=RG G s;rw[b] at a;exact a.trans (NP (qU:p.Prime).two_le s k)
lemma Z14(j:qD G=p^d):qD (qJ G)<=p^(d*d):=(ZC (Lf (qU:p.Prime).two_le d) (Jh j)).trans (R2 p d)
section
open CM
variable{X:Type*}[qI X]
omit [qI X] in
lemma RY(z:Be X):
  qD (D0 z z)∣qD (Iso z.1.2 z.1.2):=by
 rw[zG (HG z z),zG (Ru z.1.2)];change qD (MulAction.stabilizer (vC X) z)∣ _;apply Subgroup.card_dvd_of_le;intro g hg;exact((H6 g z z).mp hg).1
lemma Ro{n:qF}(j:qD X=p^n)(k:n<=d)(z:Be X):qD (D0 z z)∣gl p d:=by
 let _:qN X:=z.1.2;exact(RY z).trans
  ((Jh j).trans (N22 (qU:p.Prime).two_le k))
end
section
open CM Filter EH Polynomial OMA.S_higman_porc_conjecture
lemma Rp{Y:Type*}[qI Y](j:qD Y=p^d):qD (CK Y)<=qD (Ci Y)*gl p d:=by
 let _:qK (CK Y):=zU _
 let h:(qD (CK Y):qL)<=(qD (Ci Y):qL)*(gl p d:qL):=by
  rw[M8 Y,bK,jG,
   ←kH,Finset.card_eq_sum_ones,wZ];simp only[wY];apply bO;intro o _;let k:=Ro j jT o.out;let b:0<(qD (D0 o.out o.out):qL):=by exact_mod_cast H4 o.out
  rw[ZU,le_inv_mul_iff₀ b,zT];exact_mod_cast ZC (Lf (qU:p.Prime).two_le d) k
 exact_mod_cast h
end
section
open CM Recon OMA.S_higman_porc_conjecture
def Ah{X:Type*}(_:Ci X):=X
private instance {X:Type*}(o:Ci X):qN (Ah o):=o.out
private instance {X:Type*}[qI X](o:Ci X):qI (Ah o):=inferInstanceAs (qI X)
lemma Z16{X:Type*}[qI X](b:qD X=p^d):qD (Ci X)<=p^(d^3):=by
 let q(o:Ci X):qD (Ah o)=p^d:=b;let c:=(qU:p.Prime).pos
 choose x t using λo=>JO (kD (q o))
  (show qD (⊤ :qA (Ah o))=p^d by rw[card_top,q])
 choose u y using λo=>((t o).FJ c).K0 jT
 let gen(o:Ci X):uH (zJ (x o))= ⊤ :=by rw[←CE,(t o).generate]
 let g:vN u:=by
  intro i j r
  let h:=(y i).MW (r.symm ▸ y j) c
   (λ_ k _ w=>(not_le_of_gt k.isLt w).elim)
   (λ_ k _ w=>(not_le_of_gt k.isLt w).elim)
  obtain⟨e,_⟩:=Gv (gen i) (gen j) h
   (by simp[q]) (by simp[q])
  let v:=(Mf i.out j.out).mpr ⟨e⟩;exact(WW i).symm.trans ((Quotient.sound v).trans (WW j))
 let hb:=vD _ g;rw[Mz] at hb;refine hb.trans (vL c ?_);rw[←WV,xG,sq];apply uZ;rw[Nat.choose_two_right]
 cases d with
 | zero=>simp
 | succ n=>
  rw[Nat.succ_sub_one,Nat.mul_succ (n+1)];omega
lemma N8{Y:Type*}[qI Y](j:qD Y=p^d):qD (CK Y)<=p^(d^3+d*d):=by
 rw[zF];exact(Rp j).trans
  (jO (Z16 j) (R2 p d))
end
lemma JT{n:qF}(j:qD G=p^n)(g:n<=d):zS (Cc G d):=by
 obtain⟨s,k,rfl,e⟩:=MM j;let b:=(qU:p.Prime)
 let c:0<qD (Cc G s):=by rw[e];exact Nat.mul_pos (Lf b.two_le s) (TE (TE b.pos _) _)
 let⟨v⟩:=(Nat.card_pos_iff.mp c).1;let a:=(xR s k).trans g;let w:=Function.extend (yD a) v.1 (λ_=>(1:G));refine⟨⟨w,top_unique ?_⟩⟩;rw[←v.2];apply WI;rintro _ ⟨i,rfl⟩;exact⟨yD a i,(Fin.castLE_injective a).extend_apply v.1 _ i⟩
lemma Nv{H:Type*}[qN H][qI H](j:qD G=p^d):qD (G→*H)<=(qD H)^d:=by
 let⟨v⟩:=JT j jT;let f:(G→*H)->qP d->H:=λg=>g∘v.1
 let k:vN f:=by intro g h o;apply uW v.2;rintro _ ⟨i,rfl⟩;exact zB o i
 simpa[vJ,zK] using vD f k
lemma MQ(j:qD G=p^d):qD (qA G)<=p^(d*d):=by
 let f:(qP d->G)->qA G:=λv=>uH (zJ v)
 let e:vA f:=by
  intro H;let⟨n,b⟩:=kA.mp ((kD j).to_subgroup H);let a:=H.card_le_card_group;rw[b,j] at a;let c:=(kO (qU:p.Prime).one_lt).mp a;let⟨v⟩:=JT b c;refine⟨H.subtype∘v.1,?_⟩;unfold f;rw[wQ,←cQ,v.2,
   ←vW,WB]
 rw[jY];simpa only[vJ,zK,j] using xQ f e
end Denom
end
namespace Top
variable{G:Type*}[qN G]
variable(p:qF)[Qp p](g:qJ G)
lemma JJ{n m:qF}(h:qD G=p^n)(L:qA G)(j:∀ [qI G],qD (G⧸L)=p^m):m<=n∧qD L=p^(n-m):=by
 let k:=(qU:p.Prime);have:qI G:=Nat.finite_of_card_ne_zero (h▸cU n k.ne_zero)
 let b:m<=n:=by apply(kO k.one_lt).mp;rw[←j,←h];exact ZC xJ L.card_quotient_dvd_card
 refine⟨b,kT (TE k.pos m) ?_⟩;rw[←zF,xV b,←j,←uE,h]
lemma Fe{n:qF}(h:qD G=p^n):∑a:(qB p)ˣ,e p g a<=n:=(JJ p h (D p g) (fun [qI G]=>Mi)).1
lemma Ez{n:qF}(h:qD G=p^n):qD (D p g)=p^(n - ∑a:(qB p)ˣ,e p g a):=(JJ p h (D p g) (fun [qI G]=>Mi)).2
lemma e_le(a:(qB p)ˣ){n:qF}(h:qD G=p^n):e p g a<=n:=(JJ p h (K p g a) (fun [qI G]=>De p g a)).1
lemma Lc(a:(qB p)ˣ){n:qF}(h:qD G=p^n):qD (K p g a)=p^(n-e p g a):=(JJ p h (K p g a) (fun [qI G]=>De p g a)).2
lemma A11{V W:Type*}[qW V][qW W][qZ (qB p) V][qZ (qB p) W](f:V→+ W):∃t:W→+ V,(∀x:V,f (t (f x))=f x)∧∀x:W,t (f (t x))=t x:=by
 let u:=f.toZModLinearMap p;let⟨v,a⟩:=u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict;let⟨w,b⟩:=
  (vQ u).subtype.exists_leftInverse_of_injective (vQ u).ker_subtype;let h(x:V):w (u x)=u.rangeRestrict x:=xI b (u.rangeRestrict x);let k(x:vQ u):u.rangeRestrict (v x)=x:=xI a x;refine⟨(v.comp w).toAddMonoidHom,?_,?_⟩
 ·intro x;change u (v (w (u x)))=u x;rw[h];exact qC jD (k _)
 ·intro x;change v (w (u (v (w x))))=v (w x);rw[h,k]
lemma Qo(p:qF)(a:(qB p)ˣ)(x y:Z p g a):x*y=y*x:=qV (qQ.mp (Ca p g a y.2) x.val)
structure Bu(s:qH (qB p)ˣ) where
 projection:G→*G
 idem (x:G):projection (projection x)=projection x
 image (x:G):projection x∈ ⨆a∈s,Z p g a
 projection_eqv (x:G):projection (g x)=g (projection x)
 kill (x:G):(∀a∈s,x∈K p g a)->projection x=1
 projection_same (a:(qB p)ˣ):a∈s->∀ {x},x∈Z p g a->
  kM (K p g a) (projection x)=kM (K p g a) x
namespace Bu
variable{p g}{s:qH (qB p)ˣ}(R:Bu p g s)
lemma Gz(x:G):R.projection x∈vK G:=(show(⨆a∈s,Z p g a)<=vK G from iSup_le λa=>iSup_le λ_=>Ca p g a) (R.image x)
lemma KC(p:qF)[Qp p](g:qJ G)(s:qH (qB p)ˣ):zS (Bu p g s):=by
 classical
 induction s using yK with
 |empty=>
  exact⟨⟨1,λ_=>rfl,λ_=>kL _,by simp,λ_ _=>rfl,by simp⟩⟩
 | @insert a s w Y=>
  let⟨R⟩:=Y
  let _:fT (Z p g a):=
   { (inferInstance:Group (Z p g a)) with mul_comm:=Qo g p a }
  let _:=Dd p g a;let q:=kM (K p g a);let ι:=(Z p g a).subtype;let _:qZ (qB p) (zQ (Z p g a)):=
   cN λy=>qV (((Aa p g a).mp y.toMul.2).2.1);let _:qZ (qB p) (zQ (G⧸K p g a)):=
   cN λy=>E2 p g a y.toMul;let⟨u,U,X⟩:=A11 p (q.comp ι).toAdditive;let v:=MonoidHom.toAdditive.symm u;let t:=ι.comp (v.comp q);let m(x:G):t x∈Z p g a:=(v (q x)).2;let V(x:G):t (t x)=t x:=
   qC jD (qC Additive.toMul (X (wH (q x))))
  let f(x:G)(j:x∈K p g a):t x=1:=by let k:q x=1:=(yF _).mpr j;change ι (v (q x))=1;simp[k]
  let l(x:G):t (g x)=g (t x):=by let h:=((Aa p g a).mp (v (q x)).2).2.2;change ι (v (q (g x)))=g (v (q x)).val;let k:q (g x)=q x^(a:qB p).val:=FA p g a x;rw[k,zD,zD,h];rfl
  let r:G→*G:={
   toFun x:=t x*R.projection x
   map_one':=by rw[jE,jE,zY]
   map_mul' x y:=by
    rw[qT,qT];let d:zC (t y) (R.projection x):=qQ.mp (R.Gz x) (t y);exact d.mul_mul_mul_comm _ _ }
  let n(x:G):R.projection (t x)=1:=
   R.kill _ λb hb=>G3 (by rintro rfl;exact w hb) (m x)
  let i(x:G):t (R.projection x)=1:=
   f _ ((show(⨆b∈s,Z p g b)<=K p g a from iSup_le λb=>
    iSup_le λhb=>G3 (by rintro rfl;exact w hb)) (R.image x))
  refine⟨⟨r,?_,?_,?_,?_,?_⟩⟩
  ·intro x;change t (t x*R.projection x)*R.projection (t x*R.projection x)=_;rw[qT,qT,n,i,V,R.idem,zT,zY];rfl
  ·intro x;rw[Finset.iSup_insert];exact Subgroup.mul_mem_sup (m x) (R.image x)
  ·intro x;change t (g x)*R.projection (g x)=g (t x*R.projection x);rw[l,R.projection_eqv,qT]
  ·intro x j;change t x*R.projection x=1;rw[f x (j a (ZN _ _)),
    R.kill x (λb hb=>j b (Finset.mem_insert_of_mem hb)),zY]
  ·intro b hb x j;change kM (K p g b) (t x*R.projection x)=_;rw[qT];rcases cX.mp hb with rfl|hb
   ·let e:R.projection x=1:=
     R.kill x λc d=>G3 (by rintro rfl;exact w d) j
    rw[e,jE,zT];exact qC Additive.toMul (U (wH ⟨x,j⟩))
   ·let o:kM (K p g b) (t x)=1:=
     (yF _).mpr
      (G3 (by rintro rfl;exact w hb) (m x))
    rw[o,zY,R.projection_same b hb j]
abbrev core:qA G:=R.projection.ker
abbrev At:qA G:=R.projection.range
lemma Ek{x:G}:x∈R.core↔R.projection x=1:=zO
lemma HT{x:G}:x∈R.At↔R.projection x=x:=by
 constructor
 ·rintro⟨y,rfl⟩;exact R.idem y
 ·exact λh=>⟨x,h⟩
lemma Mu:R.At<=vK G:=by rintro _ ⟨y,rfl⟩;exact R.Gz _
lemma Qc(x:G)(j:∀a∈s,x∈K p g a):x∈R.core:=R.kill x j
lemma D18:D p g<=R.core:=λx j=> R.Qc x λa _=>Cm p g a j
lemma M16:R.core.map g.toMonoidHom=R.core:=by
 ext x;rw[xB,R.Ek,R.Ek,←g.injective.eq_iff,
  ←R.projection_eqv,g.apply_symm_apply,jE]
lemma P11:R.At.map g.toMonoidHom=R.At:=by
 ext x;rw[xB,R.HT,R.HT,←g.injective.eq_iff,
  ←R.projection_eqv,g.apply_symm_apply]
def BO:qJ R.core:=(g.subgroupMap R.core).trans (uX R.M16)
def DB:qJ R.At:=(g.subgroupMap R.At).trans (uX R.P11)
lemma B12(x:R.core):(R.BO x).val=g x.val:=rfl
lemma Sd(x:R.At):(R.DB x).val=g x.val:=rfl
def Cn:G→* R.core where
 toFun x:=⟨x*(R.projection x)⁻¹,by
  rw[R.Ek,qT,jN,R.idem,xD]⟩
 map_one':=qV (by change 1*(R.projection 1)⁻¹=1;simp)
 map_mul' x y:=by
  apply qV
  change x*y*(R.projection (x*y))⁻¹=
   x*(R.projection x)⁻¹*(y*(R.projection y)⁻¹)
  have h(z:G):zC z (R.projection x)⁻¹:=qQ.mp ((vK G).inv_mem (R.Gz x)) _
  rw[qT,fV,(h _).eq,(h _).mul_mul_mul_comm]
lemma HH(x:G):(R.Cn x).val=x*(R.projection x)⁻¹:=rfl
lemma KK(x:R.core):R.Cn x.val=x:=by apply qV;rw[R.HH,R.Ek.mp x.2,inv_one,zT]
lemma Hf(x:G):R.Cn (g x)=R.BO (R.Cn x):=by apply qV;rw[R.HH,R.B12,R.HH,qT,jN,R.projection_eqv]
lemma MY:vA R.Cn:=λx=>⟨x.val,R.KK x⟩
def G6:R.core×R.At≃*G where
 toFun v:=v.1.1*v.2.1
 invFun x:=(R.Cn x,R.projection.rangeRestrict x)
 left_inv v:=by
  have h:R.projection (v.1.1*v.2.1)=v.2.1:=by rw[qT,R.Ek.mp v.1.2,R.HT.mp v.2.2,zY]
  apply zI
  ·apply qV
   rw[R.HH,h,fI]
  ·exact qV h
 right_inv x:=by
  change x*(R.projection x)⁻¹*R.projection x=x;simp
 map_mul' x y:=(show zC y.1.1 x.2.1 from qQ.mp (R.Mu x.2.2) _).mul_mul_mul_comm _ _
lemma Mg(x:R.core×R.At):R.G6 (R.BO x.1,R.DB x.2)=g (R.G6 x):=(qT g x.1.1 x.2.1).symm
lemma Y13(x:R.core)(j:x∈vK R.core):x.val∈vK G:=by
 apply qQ.mpr;intro y;obtain⟨⟨u,v⟩,rfl⟩:=R.G6.surjective y
 exact((show zC u.1 x.val from qC jD (qQ.mp j u)).mul_left
  (show zC x.val v.1 from qQ.mp (R.Mu v.2) _).symm).eq
lemma K8(a:(qB p)ˣ)(j:a∈s):Z p R.BO a<=K p R.BO a:=by
 intro x w;let⟨k,q,o⟩:=(Aa p R.BO a).mp w;let h:=(Aa p g a).mpr
  ⟨R.Y13 x k,qC jD q,qC jD o⟩
 let b:x.val∈K p g a:=by let c:=R.projection_same a j h;rw[R.Ek.mp x.2,jE] at c;exact(yF _).mp c.symm
 exact Cy p a R.Hf ⟨x.val,b,R.KK x⟩
lemma PN(x:R.core):x∈D p R.BO↔x.val∈D p g:=by
 constructor
 ·exact λa=>GV p (f:=R.core.subtype) (g:=R.BO) (g':=g)
   (λ_=>rfl) ⟨x,a,rfl⟩
 ·exact λa=>GV p R.Hf ⟨x.val,a,R.KK x⟩
end Bu
lemma NF{H:Type*}[qN H](a:(qB p)ˣ){x:G}(j:x∈vK G) (b:x^p=1) (c:(g^(p-1)) x=x) (f:G→* H) (d:∀y (k:qF),f y=f x^k->f (g y)=f x^(k*(a:qB p).val)):
  ∃u∈Z p g a,(x∈D p g->u∈D p g)∧f u=f x:=by
 let A:=(a:qB p).val
 have aux(n:qF):∃y:G,y∈vK G∧y^p=1 ∧
   g y*x^(A^n)=(g^n) x*y^A∧(x∈D p g->y∈D p g) ∧
   ∃k:qF,f y=f x^k∧k*A=n*A^n:=by
  induction n with
  | zero=>
   refine⟨1,(vK G).one_mem,WG _,by simp,λ_=>kL _,0,by simp,by simp⟩
  | succ n ih=>
   obtain⟨y,hy,hyP,he,hd,k,hk,hk'⟩:=ih;let u:=g y*x^(A^n)
   have e:zC (g y) (x^(A^n)):=
    qQ.mp ((vK G).pow_mem j _) _
   refine⟨u,(vK G).mul_mem (Porc.Pn (f:=g.toMonoidHom) g.surjective hy)
    ((vK G).pow_mem j _),?_,?_,?_,k*A+A^n,?_,?_⟩
   ·rw[e.mul_pow,←zD,hyP,jE,zY,pow_right_comm,b,WG]
   ·have v:g u=g ((g^n) x)*(g y)^A:=by simp[show u=(g^n) x*y^A from he]
    rw[v,xG g,vI A,jY,qS];unfold u;rw[e.mul_pow];rfl
   ·intro o
    exact(D p g).mul_mem (by rw[←Cg p g];exact⟨y,hd o,rfl⟩)
     ((D p g).pow_mem o _)
   ·rw[qT,d y k hk,zD,zF]
   ·rw[hk',vI]
    ring
 obtain⟨u,v,hp',he,hd,k,hk,hk'⟩:=aux (p-1)
 have i:x^(A^(p-1))=x:=by
  by_cases h:x=1
  ·simp[h]
  rw[←pow_mod_orderOf,orderOf_eq_prime b h,←ZMod.val_natCast,yR,
   vR,WY a.ne_zero,
   ZMod.val_one'' (qU:p.Prime).ne_one,ZW]
 have m:u∈Z p g a:=by
  rw[i,c,qQ.mp j (g u)] at he;exact(Aa p g a).mpr ⟨v,hp',fN he⟩
 refine⟨(u^A)⁻¹,(Z p g a).inv_mem ((Z p g a).pow_mem m _),λo=>
  (D p g).inv_mem ((D p g).pow_mem (hd o) _),?_⟩
 rw[jN,zD,hk,←jY,hk',←zD,ZR,jY,i];apply inv_eq_iff_mul_eq_one.mpr;rw[←qT,←vI,zW (qU:p.Prime).pos,b,jE]
namespace Bu
variable{p g}{s:qH (qB p)ˣ}(R:Bu p g s)
lemma ST(a:(qB p)ˣ)(j:a∈s){x:G}(b:x∈vK G) (c:x^p=1) (d:(g^(p-1)) x=x):R.Cn x∈K p R.BO a:=by
 obtain⟨y,hy,_,hq⟩:=NF p g a b c d ((kM (K p R.BO a)).comp R.Cn) (by
  intro y k h;simp only [MonoidHom.comp_apply,R.Hf,FA] at h ⊢;rw[h,←jY])
 apply(yF _).mp
 exact hq.symm.trans ((yF _).mpr (R.K8 a j (ED p a R.MY R.Hf ⟨y,hy,rfl⟩)))
end Bu
namespace FM
open Subgroup
open scoped commutatorElement
variable{p}[qI G]{n r b:qF}
lemma Rm(N:qA G)[N.Normal](j:qD N=p^r):(fB (N:Set G)).index<=p^(r*r):=by
 let f:G→*qJ N:=TT
 let c:f.ker<=fB (N:Set G):=by
  intro x k;apply bZ.mpr;intro z d;let h:f x=1:=k;let a:x*z*x⁻¹=z:=
   qC (λu:qJ N=>(u ⟨z,d⟩).val) h;exact(mul_inv_eq_iff_eq_mul.mp a).symm
 apply(index_antitone c).trans;apply xY _ (Porc.Denom.Z14 j);exact vD _ (QuotientGroup.kerLift_injective f)
lemma S7(N:qA G)(j:∀x y:G,⁅x,y⁆∈N)(x:G):(fB {x}).index<=qD N:=by
 let h:commutatorSet G⊆(N:Set G):=by rintro _ ⟨a,b,rfl⟩;exact j a b
 exact(vD _ (Subgroup.quotientCentralizerEmbedding x).injective).trans
  (vD _ (Set.inclusion_injective h))
omit [qI G] in
lemma Qu(j:qD G=p^n) (k:∀x:G,(fB {x}).index<=p^r) (d:qA G->qF) (c:∀U,d U∣qD G) (S:qA G) (g:d S<=p^b) (step:∀U≤S,d U≠1→ ∃x:G,d (U⊓fB {x}) < d U):
  ∃U≤S,U.index<=S.index*p^(r*b)∧d U=1:=by
 induction b generalizing S with
 | zero=>
  grind only
 | succ b ih=>
  by_cases e:d S=1
  ·exact⟨S,jT,Nat.le_mul_of_pos_right _ (TE (qU:p.Prime).pos _),e⟩
  obtain⟨x,hx⟩:=step S jT e
  have a:=(qU:p.Prime);have l:d (S⊓fB {x})<=p^b:=by
   obtain⟨t,_,h⟩:=(uY a).mp (j ▸ c (S⊓fB {x}))
   rw[h] at hx ⊢;exact(kO a.one_lt).mpr (kG ((ZD a.one_lt).mp (hx.trans_le g)))
  obtain⟨U,hU,hi,he⟩:=ih _ l
   (λV h=>step V (h.trans inf_le_left))
  refine⟨U,hU.trans inf_le_left,hi.trans ?_,he⟩;rw[Nat.mul_succ,ZP,zF,←qS];exact kU _ (index_inf_le.trans (uZ _ (k x)))
variable{L:Type*}[qN L]{π:L→*G}
omit [qI G] in
lemma MZ(j:π.ker<=center L)(v x y:L)(k:zC (π x) (π v))(b:zC (π y) (π v)):⁅x,y⁆∈fB {v}:=by
 let a(w:L)(c:zC (π w) (π v)):⁅v,w⁆∈center L:=by apply j;rw[zO,fE];exact c.symm.commutator_eq
 apply bY.mpr;apply Commute.symm;change v*⁅x,y⁆=⁅x,y⁆*v;rw[←xO,conjugate_commutatorElement];exact Recon.Gu (a x k) (a y b)
omit [qI G] in
lemma NW{x y:G}(j:2<p)(k:zC x ⁅y,x⁆)(b:zC y ⁅y,x⁆)(h:⁅y,x⁆^p=1):(x*y)^p=x^p*y^p:=by
 suffices e:∀n:qF,(x*y)^n=⁅y,x⁆^(n.choose 2)*(x^n*y^n) by
  let⟨m,hm⟩:=(qU:p.Prime).dvd_choose_self (by decide:2≠0) j
  rw[e,hm,jY,h,WG,zY]
 intro n
 induction n with
 |zero=>simp
 |succ n ih=>
  let h:y^n*x=⁅y,x⁆^n*(x*y^n):=by rw[b.F8,fF];simp only[qS,inv_mul_cancel_left,jX,zT]
  rw[vI,ih,Nat.choose_succ_succ n 1,wP,
   ZP n,zF,vI x,vI y];simp only[qS];rw[←qS (y^n),h,qS (⁅y,x⁆^n),
   (k.pow_left n |>.pow_right n).left_comm];simp only[qS]
omit [qI G] in
lemma Lz(j:2<p)(N:qA G)(k:∀x y:G,⁅x,y⁆∈N)(b:∀x:G,x^p∈N){x y:G}(c:x∈fB (N:Set G))(d:y∈fB (N:Set G)):(x*y)^p=x^p*y^p:=by
 let g:zC x ⁅y,x⁆:=(bZ.mp c _ (k y x)).symm;let e:zC y ⁅y,x⁆:=(bZ.mp d _ (k y x)).symm
 let v:⁅y,x⁆^p=1:=by rw[e.F8];exact fL.mpr (bZ.mp c _ (b y))
 exact NW j g e v
def FT(j:2<p)(N:qA G)(k:∀x y:G,⁅x,y⁆∈N)(b:∀x:G,x^p∈N):qA G where
 carrier:={x|x∈fB (N:Set G)∧x^p=1∧(g^(p-1)) x=x}
 one_mem':=⟨kL _,WG _,jE _⟩
 mul_mem':=by
  rintro x y ⟨a,d,c⟩ ⟨e,h,f⟩;refine⟨Subgroup.mul_mem _ a e,?_,?_⟩
  ·rw[Lz j N k b a e,d,h,zY]
  ·rw[qT,c,f]
 inv_mem':=by simp_all
omit [qI G] in
lemma K11{V:Type*}[qI V](T H:qA G)(f:H->V)(j:∀x y:H,f x=f y->x.val⁻¹*y.val∈T):T.relIndex H<=qD V:=by
 choose u hu using (QuotientGroup.mk_surjective (s:=T.subgroupOf H));apply vD (λz=>f (u z));intro x y hxy;exact(hu x).symm.trans (((WL (s:=T.subgroupOf H) (a:=u x) (b:=u y)).mpr (j _ _ hxy)).trans (hu y))
lemma RA(j:qD G=p^n)(k:2 < p) (N:qA G) [N.Normal] (b:qD N=p^r) (c:∀x y:G, ⁅x,y⁆∈N) (d:∀x:G,x^p∈N) (o:∀x:G,(g^(p-1)) x*x⁻¹∈N) (i:vA π) (m:π.ker<=center L) (s:let T:=(FT g k N c d).comap π
      ∀z∈ ⁅T,T⁆,z∈center L→π z=1):
  ∃V:qA G,V.index<=p^(2*r*(r+1)^2) ∧
   ∀x∈V,x∈center G∧x^p=1∧(g^(p-1)) x=x:=by
 let S:=FT g k N c d;let B (U:qA G):= ⁅U.comap π,U.comap π⁆
 have t:(B S).map π<=N:=by
  rw[show B S=⁅S.comap π,S.comap π⁆ from rfl,yL];exact jF.mpr λx _ y _=>c x y
 have K(x:G):(fB {x}).index<=p^r:=
  (S7 N c x).trans b.le
 have hb:qD ((B S).map π)<=p^r:=
  (ZC xJ (card_dvd_of_le t)).trans b.le
 obtain⟨U,hU,hu,ha⟩:=Qu j K (λV=>qD ((B V).map π))
  (λV=>((B V).map π).card_subgroup_dvd_card) S hb (by
   intro V hV hn
   obtain⟨_,⟨z,hz,rfl⟩,hne⟩:=SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr (mt (cL _).mp hn))
   have u:z∉center L:=λt=>hne (mem_bot.mpr (s z (xT (comap_mono hV) (comap_mono hV) hz) t))
   obtain⟨v,hv⟩:=not_forall.mp (mt fA.mpr u);let W:=V⊓fB {π v}
   refine⟨π v,card_lt_of_lt (cM (map_mono (xT (comap_mono inf_le_left) (comap_mono inf_le_left))) ?_)⟩
   intro h;obtain⟨w,d,hwz⟩:=h (show π z∈(B V).map π from⟨z,hz,rfl⟩)
   have A:w⁻¹*z∈center L:=
    m (by rw[zO,qT,jN,hwz,jX])
   have D:B W<=fB {v}:=jF.mpr
    λx hx y hy=>MZ m v x y
     (bY.mp hx.2) (bY.mp hy.2)
   have E:zC v w:=(bY.mp (D d)).symm;have F:zC v (w⁻¹*z):=fA.mp A v
   exact hv (by simpa using (E.mul_right F).eq))
 have J:S.index<=p^(r*r+2*r):=by
  let H:=fB (N:Set G);let f:H->N×N:=λx=>(⟨_,d x.val⟩,⟨_,o x.val⟩)
  have K:S.relIndex H<=qD (N×N):=by
   apply K11 S H f;intro x y X
   simp only [f,TU.injEq,kF] at X;obtain⟨O,P⟩:=X
   refine⟨H.mul_mem (H.inv_mem x.2) y.2,?_,?_⟩
   ·rw[Lz k N c d (H.inv_mem x.2) y.2,
     inv_pow,O,jX]
   ·rw[qT,jN,inv_mul_eq_iff_eq_mul,←qS,P,
     fW]
  rw[jS,b] at K;have Q:S<=H:=λ_ hx=>hx.1;rw[←relIndex_mul_index Q];apply(jO K (Rm N b)).trans;rw[←zF,←zF,ZP (r+r),two_mul]
 have R:U.index<=p^((r*r+2*r)+r*r):=by
  rw[zF];exact hu.trans (kU _ J)
 have X:U<=fB (U:Set G):=by
  have c:=Subgroup.card_eq_one.mp ha;rw[map_commutator,map_comap_eq_self_of_surjective i] at c;intro x hx;apply bZ.mpr
  exact λy hy=>fL.mp
   (mem_bot.mp (c ▸ uP hy hx))
 obtain⟨V,hV,hv,D⟩:=Qu j K (λU=>(fB (U:Set G)).index)
  (λU=>(fB (U:Set G)).card_quotient_dvd_card) U
  ((index_antitone X).trans R) (by
   intro W _ hn
   obtain⟨x,hx⟩:=not_forall.mp (mt (Subgroup.eq_top_iff' _).mpr
    (mt index_eq_one.mpr hn))
   refine⟨x,index_strictAnti (cM (centralizer_le
    (show(↑(W⊓fB {x}:qA G):Set G)⊆W from λ_ h=>h.1)) ?_)⟩
   exact λh=>hx (h (bZ.mpr λy hy=>
    (show zC y x from bY.mp hy.2).eq)))
 refine⟨V,hv.trans ((kU _ R).trans_eq ?_),λx hx=>
  ⟨fA.mpr λy=>(bZ.mp
   (show y∈fB (V:Set G) by rw[index_eq_one.mp D];trivial) x hx).symm,
   (hU (hV hx)).2⟩⟩
 ring
omit [qI G] in
lemma Rj(j:2<p)(k:π.ker<=center L)(b:∀z∈π.ker,z^p=1){x y:L}(c:π x^p=1)(d:zC (π x) ⁅π x,π y⁆):⁅x,y⁆^p=1:=by
 let u:=cT y x;let g:⁅x,y⁆=x*u⁻¹:=by simp only[u,MulAut.conj_apply,fF,fV,inv_inv,qS]
 let e:x^p∈center L:=k (by rw[zO,zD,c])
 let v:u^p=x^p:=by rw[←zD,MulAut.conj_apply,fA.mp e,fI]
 let o:zC (π x) (π u⁻¹):=by let h:=d.eq;rw[←fE π,g,qT,qS (π x) (π u⁻¹)] at h;exact fN h
 let i:⁅u⁻¹,x⁆∈ π.ker:=by rw[zO,fE,o.symm.commutator_eq]
 let m:=k i;rw[g,NW j (fA.mp m x) (fA.mp m u⁻¹) (b _ i),
  inv_pow,v,xD]
omit [qI G] in
lemma Rz(j:2<p)(k:π.ker<=center L)(b:∀z∈π.ker,z^p=1)(S N:qA G)(g:∀x y:G,⁅x,y⁆∈N)(v:S<=fB (N:Set G))(o:∀x∈S,x^p=1):∀z∈⁅S.comap π,S.comap π⁆,z^p=1:=by
 let T:=S.comap π;let B:=⁅T,T⁆
 let d:B<=N.comap π:=by refine jF.mpr λx _ y _=> ?_;rw[mem_comap,fE];exact g _ _
 let e(z:L)(i:z∈B):B<=fB {z}:=by
  apply jF.mpr;exact λx a y c=>MZ k z x y
   (bZ.mp (v a) _ (d i)).symm
   (bZ.mp (v c) _ (d i)).symm
 intro z i;rw[Subgroup.commutator_def] at i
 induction i using Subgroup.closure_induction with
 |mem z i=>
  obtain⟨x,a,y,c,rfl⟩:=i;exact Rj j k b (o _ a)
   (bZ.mp (v a) _ (g _ _)).symm
 |one=>exact WG _
 |mul x y a c iu iv=>
  let f:zC x y:=bY.mp (e y c a);rw[f.mul_pow,iu,iv,zY]
 |inv x _ ix=>rw[inv_pow,ix,inv_one]
omit [qI G] in
lemma Ri(j:π.ker<=center L)(h:qJ L)(T:qA L)(k:∀x∈T,π (h x)=π x):∀z∈⁅T,T⁆,h z=z:=by
 let a(x:L)(b:x∈T):h x*x⁻¹∈center L:=
  j (by rw[zO,qT,k x b,jN,xD])
 suffices ⁅T,T⁆≤h.toMonoidHom.eqLocus (MonoidHom.id L) from λ_ hz=>this hz;apply jF.mpr;intro x b y hy;change h ⁅x,y⁆=⁅x,y⁆;rw[fE];exact Recon.Gu (a x b) (a y hy)
omit [qI G] in
lemma FU(s:qH (qB p)ˣ)(M H:qA G)
  (j: ∀x,(∀a∈s,x∈K p g a)->x∈M)
  (k:M<=H)
  (c: ∀a∈s,∀x:G,g x*(x^(a:qB p).val)⁻¹∈M->x∈H):
  H= ⊤ :=by
 classical
 apply(Subgroup.eq_top_iff' H).mpr
 intro x
 have d: ∀u,(1:G→* G) (g u)=g ((1:G→* G) u):=by simp
 obtain⟨y,hy,_,he⟩:=KT d (z:=1) (λ_=>x) (λ_=>rfl) s H
  H.one_mem rfl (by
   intro a ha z hv
   refine c a ha z (j _ ?_)
   intro b hb
   by_cases e:b=a
   ·subst b;exact KH _ _ _ _
   have i:=hv b (Finset.mem_erase.mpr ⟨e,hb⟩)
   exact(K p g b).mul_mem (by rw[←X20 p g b];exact⟨z,i,rfl⟩) ((K p g b).inv_mem ((K p g b).pow_mem i _)))
 have v:x*y⁻¹∈M:=j _ (λa ha=>(yF _).mp (by
  change kM (K p g a) (x*y⁻¹)=1;rw[qT,jN,he a ha,xD]))
 simpa using H.mul_mem (k v) hy
omit [qI G] in
lemma L5(x:G)(j:x^p=1)(n:qF):x^n=x^(n % p):=by
 by_cases a:x=1
 ·simp[a]
 rw[←pow_mod_orderOf x n,orderOf_eq_prime j a]
lemma V13(s Ω:qH (qB p)ˣ)(M:qA G)(j:∀x,(∀a∈s,x∈K p g a)->x∈M)(k:M<=center G)(d:∀x y:G,⁅x,y⁆∈M)(e:∀x:G,x^p=1)(hom:∀a∈s,∀b∈s,a*b∈Ω)(x y:G):⁅x,y⁆∈ ⨆c∈Ω,Z p g c:=by
 let W:= ⨆c∈Ω,Z p g c;let o:W.Normal:=normal_of_le_center
  (iSup_le λc=>iSup_le λ_=>Ca p g c);let U:={v:G|v∈M∨∃a∈s,g v*(v^(a:qB p).val)⁻¹∈M};let i:uH U=⊤ :=FU g s M _ j
  (λ_ h=>uF (Or.inl h:_∈U))
  (λa f v h=>uF (Or.inr ⟨a,f,h⟩:v∈U))
 let m:⁅uH U,uH U⁆≤W:=by
  refine Recon.JQ (λa _ z h=>o.conj_mem z h a) ?_;intro v l w q;rcases l with h|⟨a,f,l⟩
  ·rw[(show zC v w from(fA.mp (k h) w).symm).commutator_eq];exact W.one_mem
  rcases q with h|⟨b,hb,q⟩
  ·rw[(show zC v w from fA.mp (k h) v).commutator_eq];exact W.one_mem
  let n:=k (d v w);let r:zC v ⁅v,w⁆:=fA.mp n v;let t:zC w ⁅v,w⁆:=fA.mp n w
  let u:zC w ⁅v^(a:qB p).val,w⁆:=by rw[←r.F8];exact t.pow_right _
  let A:g ⁅v,w⁆=⁅v,w⁆^((a*b:(qB p)ˣ):qB p).val:=by
   rw[fE,Recon.Gu (k l) (k q),
    ←u.JM,←r.F8,
    ←jY,L5 _ (e _) ((a:qB p).val*(b:qB p).val),
    ←ZMod.val_natCast,vF,vR,vR,
    Units.val_mul]
  exact(le_iSup₂_of_le (a*b) (hom a f b hb) jT:Z p g (a*b)<=W)
   ((Aa _ _ _).mpr ⟨n,e _,A⟩)
 rw[i] at m;exact m (uP (mem_top _) (mem_top _))
omit [qI G] in
lemma Y18(u:qJ L)(j:∀x,π (u x)=g (π x))(S:qA G)(v:qJ S)(c:∀y:S,(v y).val=g y.val)(Ω:qH (qB p)ˣ)(d:∀a∈Ω,C p u a≤π.ker){x:L}(e:x∈center L)(o:x^p=1)(i:(u^(p-1)) x=x)(m:x∈D p u) (n:π x∈(⨆a∈Ω,Z p v a).map S.subtype):π x=1:=by
 classical
 induction Ω using yK generalizing x with
 |empty=>simpa using n
 | @insert a t _ ih=>
  let A:=(a:qB p).val;let w:=u x*(x^A)⁻¹;let W:=Z p (u^(p-1)) 1⊓D p u;let r:((1:(qB p)ˣ):qB p).val=1:=
   ZMod.val_one'' (qU:p.Prime).ne_one;let s:x∈W:=⟨⟨e,o,by rw[i,r,ZW]⟩,m⟩
  let huv(x:L):u ((u^(p-1)) x)=(u^(p-1)) (u x):=
   qC (λb:qJ L=>b x) ((Commute.refl u).pow_right (p-1)).eq;let z:u x∈W:=⟨ED p 1 (f:=u.toMonoidHom) u.surjective huv ⟨x,s.1,rfl⟩,
   Cg p u▸(show u x∈(D p u).map u.toMonoidHom from⟨x,m,rfl⟩)⟩;let⟨⟨B,hwp,hwf⟩,hwd⟩:w∈W:=W.mul_mem z (W.inv_mem (W.pow_mem s _));rw[r,ZW] at hwf;let⟨y,H,hyx⟩:=n
  let E:π w∈(⨆b∈t,Z p v b).map S.subtype:=by refine⟨_,Nz v a t H,?_⟩;change (v y).val*(y.val^A)⁻¹=π (u x*(x^A)⁻¹);change y.val=π x at hyx;rw[c,hyx,qT,j,jN,zD]
  let F:=ih (λb hb=>d b (Finset.mem_insert_of_mem hb)) B hwp hwf hwd E;rw[qT,j,jN,zD,gG] at F
  let⟨y,H,hD,heq⟩:=NF p u a e o i π (by
   intro y k h;rw[j,h,zD,F,←jY,ZR])
  exact heq.symm.trans (d a (ZN _ _) ⟨H,hD m⟩)
end FM
end Top
section
namespace AA
open Filter Finset CM
section
variable{G H:Type*}[qN G][qN H]
def AC(p:qF)(g:qJ G)(a:(qB p)ˣ):qF:=Top.e p g a+if a=1 then 1 else 0
lemma ES(p:qF)[Qp p](g:qJ G)(g':qJ H)(f:G≃*H)(j:∀x,f (g x)=g' (f x))(a:(qB p)ˣ):AC p g a=AC p g' a:=by
 let k:f.toMonoidHom.ker<=Top.D p g:=by intro x o;let h:=f.injective ((zO.mp o).trans f.map_one.symm);rw[h];exact kL _
 unfold AC;rw[Top.e_eq a (f:=f.toMonoidHom) f.surjective j k]
lemma R11(p:qF)[Qp p](g:qJ G){n:qF}(j:qD G=p^n):∑a,AC p g a<=n+1:=by
 simp only[AC,bC];let h:(∑a:(qB p)ˣ,if a=1 then 1 else 0:qF)=1:=by simp
 rw[h];exact kZ (Top.Fe p g j) 1
end
section
variable{X:Type*}
def AG(z:Be X): @qJ X z.1.2.toMul:=HF z.1.2 z.1.2 z.1.1 z.2
def KY(p:qF)(z:Be X)(a:(qB p)ˣ):qF:=@AC X z.1.2 p (AG z) a
abbrev A6(n p:qF):=CK (qP (p^n))
def B6(n p:qF):qH (A6 n p):=
 let _:qK (A6 n p):=zU _
 univ
@[simp] lemma V15{n p:qF} (o:A6 n p):o∈B6 n p:=by simp[B6]
def A1(p:qF):qH (qB p)ˣ:=
 if j:p.Prime then
  let _:Qp p:=⟨j⟩
  univ
 else ∅
lemma CB(p:qF)[Qp p]:A1 p=univ:=by rw[A1,dif_pos (qU:p.Prime)]
lemma KS(p:qF)[Qp p]:(A1 p).card+1=p:=by rw[CB,card_univ,ZMod.card_units,zW];exact(qU:p.Prime).one_le
def AX(n p:qF)(o:A6 n p):(qB p)ˣ->qF:=KY p o.out
lemma Gy(n p:qF)[Qp p](o:A6 n p):∑a∈A1 p,AX n p o a<=n+1:=by
 rw[CB];exact @R11 (qP (p^n)) o.out.1.2 p _ (AG o.out) n
  (zK _)
def AB(n p:qF)(o:A6 n p):qL:=1/qD (D0 o.out o.out)
lemma C18(n p:qF)(o:A6 n p):0<AB n p o:=div_pos one_pos (by exact_mod_cast H4 o.out)
lemma A18(n p:qF): ∑o∈B6 n p,AB n p o=Gj n p:=by
 let _:qK (A6 n p):=zU _;let h:=M8 (qP (p^n));rw[Q13] at h;exact h.symm
end
def B0(n:qF)(js:qF):qF->qL:=BM.B0 (B6 n) A1 (AX n) (AB n) js
def Bb(n:qF)(js:qF)(r:qF):qF->qL:=BM.Bb (B6 n) A1 (AX n) (AB n) js r
def mass{n:qF}(v:BM.BJ n):qF->qL:=BM.mass (B6 n) A1 (AX n) (AB n) v
def C3(n p:qF)(o:A6 n p)(js:qF):qL:=(∑a∈A1 p,(p:qL)^AX n p o a)^js
lemma M20(n p:qF)(js:qF):B0 n js p= ∑o∈B6 n p,AB n p o*C3 n p o js:=rfl
@[simp] lemma J24(n:qF):B0 n 0=Gj n:=by funext p;simp[B0,BM.B0,kP,zT];exact A18 n p
def Py:Prop:=∀js:qF,(∃ᶠ n in atTop,Adm (B0 n js))->∀n r,r<n+2->Adm (Bb n js r)
lemma JZ (init:∃ᶠ n in atTop,Adm (Gj n)) (step:Py):∀n,∀v:BM.BJ n,Adm (mass v):=by
 have j:∀ᶠ p in A8,(A1 p).card+1=p:=Bn.mpr ⟨1,one_pos,0,λp _ h _=> @KS p ⟨h⟩⟩
 have k(n):∀ᶠ p in A8,∀o∈B6 n p,∑a∈A1 p,AX n p o a<=n+1:=Bn.mpr ⟨1,one_pos,0,λp _ h _ o _=> @Gy n p ⟨h⟩ o⟩
 have b(js:qF):∀n,Adm (B0 n js):=by
  induction js with
  | zero=>
   intro n;apply((BM.PX _ _ _ _ 0 0 (k n) (step 0 (by simpa using init) n)).div (Adm.arg.sub (Adm.const 1))).congr
   filter_upwards [j,Ak (bX 1)] with p hp hgt
   apply(div_eq_iff (sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hgt)))).mpr
   simp[B0,BM.B0,show(p:qL)-1=((A1 p).card:qL) by simp[←hp],bK]
  | succ js ih=>
   intro n;unfold B0 BM.B0;simpa only [zY,xG] using BM.PX _ _ _ _ js 1 (k n) (step js (Frequently.of_forall ih) n)
 exact λn=>BM.Z12 _ _ _ _ j (k n) (λjs=>b js n)
end AA
end

-- Shift the order and isolate the contribution of a marked group.
namespace Shift
def B (x:qY):qY:=x*(x+1)/2
lemma EJ(x:qY):2*B x=x*(x+1):=by
 unfold B
 apply Int.mul_ediv_cancel'
 rcases (show 2∣x ∨ 2∣x+1 by omega) with h|h
 ·exact dvd_mul_of_dvd_left h _
 exact dvd_mul_of_dvd_right h _
def w (α β:qY):qY:=α+2*β
def ell(α β:qY):qY:=α - β
def H (a m:qY):qY:=2*m^3+(2*a-4)*m^2+(B a-4*a)*m-a^2
def L (a k:qY):qY:=3*B k-(4+a)*k
def c (a k:qY):qY:=k*B k-(3+a)*k^2+(B a+2*a)*k
def ET(D b α β:qY):qY:=b*B D-b^2-D^2+α*b+β*D
open Finset
def gain(i:qY)(A:qH qF):qY:=∑h∈A,(i-h-1)
def E4(a k:qY)(u v:qH qF):qY:=gain (k-a-1) u+gain (-k) v
def row(a α β k:qY)(u v:qH qF):qY:=L a k-w α β+2*u.card+v.card
def Cb(a α β k:qY)(u v:qH qF):qY:=c a k+ell α β*k+β*a+E4 a k u v
lemma Gf(a k:qY):2*L a k=3*k^2-(5+2*a)*k:=by
 unfold L;linear_combination 3*EJ k
lemma J9(a k:qY):2*c a k=k^3-(5+2*a)*k^2+(a^2+5*a)*k:=by
 unfold c;linear_combination k*EJ k+k*EJ a
lemma N2(a m k α β:qY):ET (2*m+a-k) (m+k) α β=H a m-(L a k-w α β)*m+c a k+ell α β*k+β*a:=by
 unfold ET H w ell;apply mul_left_cancel₀ (show(2:qY)≠0 by decide)
 linear_combination (m+k)*EJ (2*m+a-k)-m*EJ a+
  m*Gf a k-J9 a k
lemma K18{a j k:qY}(b:0<=a)(d:a<=2)(g:21<=k)(e:j<k):k^2<=c a k-c a j:=by
 let K:=k-1
 let v:=zL (show 0<=K-(5+2*a) by omega)
  (show 0<=K+(5+2*a) by omega)
 let h:0<=K^2+K*j+j^2-(5+2*a)*(K+j)+a^2+5*a:=by linarith only [v,fD (K+j-(5+2*a)),fD j,fD a,b]
 let o:=zL (show 0<=K-j by omega) h
 let i:=zL (show 0<=k-(13+4*a) by omega) (show 0<=k by omega)
 linarith only [J9 a k,J9 a j,o,i,b,fD a]
lemma S16{a j k:qY}(b:0<=a)(c:a<=2) (d:3<=k) (h:L a j<=L a k): -k<=j∧j<=k:=by
 have g:(j-k)*(3*(j+k)-(5+2*a))<=0:=by linarith only [Gf a j,Gf a k,h]
 have:=mul_nonpos_iff.mp g;omega
lemma J5(i:qY)(A:qH qF):2*gain i A<=(2*i-A.card-1)*A.card:=by
 suffices ∀d:qY,(∀x∈A,d<=x)->2*gain i A<=(2*(i-d)-A.card-1)*A.card from
  by simpa using this 0 (λx _=>jZ _)
 induction A using Finset.induction_on_min with
 |empty=>simp[gain]
 |insert x A o v=>
  intro d q;let j:x∉A:=λw=>lt_irrefl _ (o _ w);let k:=q x (mem_insert_self ..);let b:=v (x+1) (λz u=>by have:=o _ u;omega)
  unfold gain at*;rw[sum_insert j,card_insert_of_notMem j,uM,wY];linarith only [b,k,qO k (jZ A.card)]
lemma Sj{a j:qY}(k:0<=a)(u v:qH qF):2*E4 a j u v<=j^2:=by
 unfold E4;linarith only [J5 (j-a-1) u,J5 (-j) v,
  fD (j-u.card+v.card),zL (jZ u.card) (jZ v.card),
  zL k (jZ u.card),jZ u.card,jZ v.card]
lemma Kz{a k:qY}{u v:qH qF}(α β:qY)(j:0<=a)(c:a<=2):k^2<=2*(row a α β k u v+w α β)+11:=by
 let b:=zL (show 0<=9-(5+2*a) by omega)
  (show 0<=9+(5+2*a) by omega)
 unfold row;linarith only [b,Gf a k,fD (4*k-(5+2*a)),jZ u.card,jZ v.card]
abbrev Slot:=Σ _:qY,qH qF×qH qF
def AP(K k:qY):=(range (K+k).toNat).powerset ×ˢ (range (K-k).toNat).powerset
def BX(K:qY):=(Icc (-K) K).sigma (AP K)
def EP(K a α β s:qY):=(BX K).filter (λz=>row a α β z.1 z.2.1 z.2.2=s)
def AU(l s:qY):=2*(s-l)+2
lemma Np{a α β l s K k:qY}{u v:qH qF}(j:0<=a)(b:a<=2)(c:l≤ -w α β-5)(d:AU l s<=K)(g:row a α β k u v<=s):k∈Icc (-K) K:=by
 let e:=Kz (k:=k) (u:=u) (v:=v) α β j b;let o:k<=k^2+1:=by linarith only [fD (k-1),fD k]
 let i: -k<=k^2+1:=by linarith only [fD (k+1),fD k]
 unfold AU at d;rw[mem_Icc];omega
lemma Rk{a m D b:qY}(j:0<=a)(k:a<=2)(c:0<=m)(d: -1<=D)(hb:0<=b)(h:D+b<=3*m+a-1):ET D b 0 0<=2*m^3+(2*a-6)*m^2+7*m+2:=by
 let t:=3*m+a-1;let z:=D+b;let g:=zL (show 0<=3*D+15 by omega) (fD (D-2*b))
 let v:0<=z*((D-2*b)^2+15*(D-2*b)+57)+43:=by
  by_cases o:0<=z
  ·let i:0<=(D-2*b)^2+15*(D-2*b)+57:=by linarith only [fD (2*(D-2*b)+15)]
   exact add_nonneg (zL o i) (by decide)
  ·let n:D= -1:=by unfold z at o;omega
   let r:b=0:=by unfold z at o;omega
   unfold z;rw[n,r];decide
 let s:=zL (show 0<=t-z from fY.mpr h)
  (show 0<=3*(t+z-4)^2+(t-z)^2+9 by positivity)
 unfold t at s;unfold z at v s;unfold ET
 rcases(show a=0∨a=1∨a=2 by omega) with e|e|e <;>
  subst a<;>linarith only [g,v,s,c,qC (b*·) (EJ D)]
section
open RatFunc Finset
section
def phi(u:qF):RatFunc qL:=∏i∈range u,(1-X^(-((i:qY)+1)))
lemma Kp{x:RatFunc qL}(j:x≠0)(n:qF):intDegree (x^n)=n*intDegree x:=by
 induction n with
 |zero=>simp
 |succ n k=>
  rw[vI,intDegree_mul (cU _ j) j,k,Nat.cast_succ];ring
lemma G1(d:qY):intDegree ((X:RatFunc qL)^d)=d:=by
 cases d <;> simp[Kp X_ne_zero,intDegree_X,zpow_negSucc,intDegree_inv];omega
lemma Ky(i:qF):let x:=(X:RatFunc qL)^(-((i:qY)+1))
  1-x≠0∧intDegree (1-x)=0:=by
 intro x
 let j:intDegree x <0:=by
  rw[G1];omega
 let k:1-x≠0:=by
  intro h;rw[←gE.mp h,intDegree_one] at j;exact lt_irrefl _ j
 refine⟨k,?_⟩;let b:x≠0:=zpow_ne_zero _ X_ne_zero
 let c:=intDegree_add_le (x:=1) (y:= -x) (neg_ne_zero.mpr b)
  (by rwa[←fQ])
 let d:=intDegree_add_le (x:=1-x) (y:=x) b
  (by rw[sub_add_cancel];exact one_ne_zero)
 rw[←fQ,intDegree_one,intDegree_neg] at c;rw[sub_add_cancel,intDegree_one] at d;omega
lemma Ee(n:qF):phi n≠0∧intDegree (phi n)=0:=by
 induction n with
 |zero=>simp[phi]
 |succ n j=>
  rw[show phi (n+1)=phi n*(1-X^(-((n:qY)+1))) by simp[phi,prod_range_succ]]
  refine⟨gA j.1 (Ky n).1,?_⟩;rw[intDegree_mul j.1 (Ky n).1,j.2,(Ky n).2,jB]
def At(a:qY)(p:qY×qY)(z:Slot):RatFunc qL:=(-1:RatFunc qL)^(z.2.1.card+z.2.2.card)*X^Cb a p.1 p.2 z.1 z.2.1 z.2.2
lemma EU(a:qY)(p:qY×qY)(z:Slot):At a p z≠0∧intDegree (At a p z)=Cb a p.1 p.2 z.1 z.2.1 z.2.2:=by
 unfold At;let j:=cU (z.2.1.card+z.2.2.card) (neg_ne_zero.mpr (one_ne_zero:(1:RatFunc qL)≠0));refine⟨gA j (zpow_ne_zero _ X_ne_zero),?_⟩;rw[intDegree_mul j (zpow_ne_zero _ X_ne_zero),G1,
  Kp (neg_ne_zero.mpr one_ne_zero),intDegree_neg,intDegree_one];ring
def Ap(K a s:qY)(p:qY×qY):RatFunc qL:=∑z∈EP K a p.1 p.2 s,At a p z
abbrev Fr:=RatFunc qL
def Low(x:Fr)(d:qY):Prop:=x≠0->intDegree x<=d
namespace Low
variable{x y:Fr}{d e:qY}
lemma add(h:Low x d)(k:Low y d):Low (x+y) d:=by
 by_cases a:x=0
 ·simpa[a] using k
 by_cases b:y=0
 ·simpa[b] using h
 exact λu=>(intDegree_add_le b u).trans (max_le (h a) (k b))
lemma sum{ι:Type*}(s:qH ι){F:ι->Fr}(h:∀i∈s,Low (F i) d):Low (∑i∈s,F i) d:=by
 classical
 induction s using yK with
 |empty=>simp[Low]
 | @insert a s j o=>
  rw[sum_insert j];exact(h a (mem_insert_self ..)).add (o λi k=>h i (mem_insert_of_mem k))
end Low
lemma Q11{ι:Type*}(t:qH ι)(f:ι->RatFunc qL)
  (i:ι) (k:i∈t) (h:f i≠0)
  (hb: ∀j∈t,j≠i->intDegree (f j) < intDegree (f i)):
  ∑j∈t,f j≠0:=by
 classical
 intro b
 let c: ∑j∈t.erase i,f j= -f i:=
  eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ k).trans b)
 let g:=Low.sum (d:=intDegree (f i)-1) (t.erase i) (F:=f)
  (λj o _=>by
   have:=hb j (mem_erase.mp o).2 (mem_erase.mp o).1
   omega) (c.symm ▸ neg_ne_zero.mpr h)
 rw[c,intDegree_neg] at g
 omega
lemma X15{a:qY}(c:0<=a)(g:a<=2) (S:qH (qY×qY)) {l:qY} (e:∀j∈S,l≤ -w j.1 j.2-5) (o:S.Nonempty) (f:qY×qY->RatFunc qL) (m:∀p∈S,f p≠0):∃s:qY,l<=s ∧ ∑p∈S,f p*Ap (AU l s) a s p≠0:=by
 let d (t:qY×qY):=intDegree (f t);obtain⟨p,A,hmax⟩:=S.exists_max_image (λt=>toLex (w t.1 t.2,ell t.1 t.2)) o
 let bound:=λt:qY×qY=>max |ell t.1 t.2| |t.2*a+d t|
 obtain⟨b,_,hb⟩:=S.exists_max_image bound o
 have hb'(t) (n:t∈S):
   |ell t.1 t.2| ≤ bound b ∧ |t.2*a+d t| ≤ bound b:=
  max_le_iff.mp (hb t n)
 let M:=bound b;let k:=21+8*M;have r:0<=M:=xY (abs_nonneg _) (hb' p A).1
 have x:21<=k:=by unfold k;omega
 have y:8*M < k:=by unfold k;omega
 let s:=L a k-w p.1 p.2;let I:=λp:qY×qY=>EP (AU l s) a p.1 p.2 s;let F:=λt:(Σ _:qY×qY,Slot)=>f t.1*At a t.1 t.2
 refine⟨s,?_,?_⟩
 ·have h:=Kz (k:=k) (u:=∅) (v:=∅) p.1 p.2 c g;have:=e p A;have:=fD k;simp[row] at h;unfold s;omega
 let i:(Σ _:qY×qY,Slot):=⟨p,k,∅,∅⟩
 have z:i∈S.sigma I:=mem_sigma.mpr
  ⟨A,bB.mpr ⟨mem_sigma.mpr
   ⟨Np (u:=∅) (v:=∅) c g (e p A) jT (by simp[i,s,row]),
    by simp[i,AP]⟩,by simp[i,s,row]⟩⟩
 have B:F i≠0:=gA (m p A) (EU _ _ _).1
 have D: ∑p∈S,f p*Ap (AU l s) a s p= ∑t∈S.sigma I,F t:=by
  rw[sum_sigma]
  exact bA rfl (λp _=>by
   simp only [Ap,bG,I,F])
 rw[D];apply Q11 _ F i z B;rintro⟨t,⟨j,u,v⟩⟩ n hne;obtain⟨E,ht₂⟩:=mem_sigma.mp n;have G:=(bB.mp ht₂).2
 change intDegree (f t*At a t ⟨j,u,v⟩) < intDegree (f p*At a p ⟨k,∅,∅⟩)
 rw[intDegree_mul (m t E) (EU _ _ _).1,
   intDegree_mul (m p A) (EU _ _ _).1,
   (EU _ _ _).2,(EU _ _ _).2]
 have H:w t.1 t.2 < w p.1 p.2∨w t.1 t.2=w p.1 p.2∧ell t.1 t.2<=ell p.1 p.2:=
  Prod.Lex.le_iff.mp (hmax t E)
 change row a t.1 t.2 j u v=L a k-w p.1 p.2 at G;unfold row at G
 obtain⟨J,hj₂⟩:=S16 c g (by omega:3<=k)
  (by omega:L a j<=L a k)
 have K: -M<=p.2*a+intDegree (f p):=(abs_le.mp (hb' p A).2).1;have N:t.2*a+intDegree (f t)<=M:=(abs_le.mp (hb' t E).2).2
 have O:0 < k:=by omega
 change intDegree (f t)+Cb a t.1 t.2 j u v <
  intDegree (f p)+Cb a p.1 p.2 k ∅ ∅
 unfold Cb
 have P:E4 a k ∅ ∅ = 0:=by simp[E4,gain]
 rw[P]
 rcases lt_or_eq_of_le hj₂ with hj | rfl
 ·have Q:ell t.1 t.2*j<=M*k:=
   (le_abs_self _).trans (by
    rw[abs_mul]
    exact fR (hb' t E).1 (abs_le.mpr ⟨J,hj₂⟩) (abs_nonneg _) r)
  have R: -M*k<=ell p.1 p.2*k:=qO (abs_le.mp (hb' p A).1).1 O.le
  have T:4*M*(k+1) < k^2:=by
   linarith only [mul_lt_mul_of_pos_right y O,zL r (show 0<=k-1 by omega)]
  linarith only [K18 c g x hj,Sj (j:=j) c u v,zL (show 0<=k+j by omega) (fY.mpr hj₂),Q,R,T,K,N]
 ·have U:=(H.resolve_left (by omega)).2
  obtain⟨rfl,rfl⟩:u= ∅ ∧ v= ∅ :=by rw[←card_eq_zero,←card_eq_zero];omega
  have V:t≠p:=λh=>hne (by rw[h])
  have e:ell t.1 t.2+1<=ell p.1 p.2:=by
   by_contra! h
   apply V;simp only [card_empty,uI] at G;unfold w at G;unfold ell at h U
   exact zI (by omega) (by omega)
  rw[P];linarith only [K,N,y,r,qO e O.le]
end
end
end Shift
namespace AV
open Finset
section
abbrev B:=Shift.B
def Φ (q n:qF):qL:=∏i∈range n,(1-(q:qL)^(-((i:qY)+1)))
def P (q a:qF)(V:qL):qL:=∏i∈range a,(1-(q:qL)^((i:qY)-1)*V)
abbrev Cz{q:qF}:= @AE.GW q
abbrev q_ne{q:qF}:= @AE.DG q
lemma Φ_pos{q:qF}(j:2<=q)(n:qF):0< Φ q n:=by
 apply prod_pos;intro i _;exact sub_pos.mpr (zpow_lt_one_of_neg₀ (Cz j) (by omega))
lemma T19{q:qF}(j:2<=q){m a:qF}(h:m<a):P q a ((q:qL)^(-((m:qY)-1)))=0:=by apply bT (mem_range.mpr h);simp[←fK (q_ne j)]
lemma Y22{q:qF}(k:2<=q)(s a:qF):P q a ((q:qL)^(-(((s+a:qF):qY)-1)))/Φ q (s+a)=1/Φ q s:=by
 rw[div_eq_div_iff (Φ_pos k _).ne' (Φ_pos k _).ne',zY,zM];symm;unfold Φ P;rw[bU];congr 1;rw[←prod_range_reflect (λj=>1-(q:qL)^(-(((s+j:qF):qY)+1))) a];apply bH rfl;intro i o;simp only[mem_range] at o;rw[←fK (q_ne k)];congr 2;omega
lemma Kq{q:qF}(j:2<=q)(n:qF):(∏i∈range n,((q:qL)^n-(q:qL)^i))=(q:qL)^((n:qY)^2)*Φ q n:=by
 let k:(q:qL)^((n:qY)^2)= ∏_i∈range n,(q:qL)^n:=by rw[prod_const,card_range,sq,zpow_mul,fG,fG]
 rw[k];unfold Φ;rw[←prod_range_reflect (λi=>1-(q:qL)^(-((i:qY)+1))) n,←bD];apply bH rfl;intro i o;rw[WF,zT,←fG _ n,←fG _ i,←fK (q_ne j)];simp[mem_range] at o;congr 2;omega
lemma QO(v:qY)(s:qF):B (s+v)=B v+(s:qY)*(v+1)+(s.choose 2:qY):=by
 have h:2*(s.choose 2:qY)=(s:qY)*(s-1:qY):=by
  apply Int.cast_injective (α:=qL);push_cast;rw[uD];ring
 linarith only [h,Shift.EJ v,Shift.EJ (s+v)]
structure Row where
 r:qF
 t:qF
 z:qF
 δ:qF
 δ_le:δ<=1
 h₀:qF
 e₀:qF
 scalar:qL
 marks:qF×qF
def D (m:qF):qY:=(m:qY)-1
def AB(q m:qF)(l:qF×qF):qL:=((q:qL)^m+l.2)^l.1
def Hg(q:qF)(V:qL)(l:qF×qF):qL:=((q:qL)*V^(-1:qY)+l.2)^l.1
lemma R16{q:qF}(j:2<=q)(m:qF)(l:qF×qF):Hg q ((q:qL)^(-D m)) l=AB q m l:=by
 unfold Hg AB
 rw[←zpow_mul,neg_mul_neg,zT,zM (q:qL),←zpow_add_one₀ (q_ne j),
  show D m+1=(m:qY) by unfold D;omega,fG]
namespace Row
def a (p:Row):=p.t+p.δ
def τ (p:Row):=D p.a
def ρ (p:Row):=p.r+(1-p.δ)
def h (p:Row)(s:qF):=p.h₀+p.t*s+s.choose 2+2*p.δ*s
def e (p:Row)(s:qF):=p.e₀+p.δ*s
lemma LO(p:Row)(s:qF):D (s+p.a)=(s:qY)+p.τ:=by unfold τ D;omega
lemma Q6(p:Row)(s:qF):(p.h s:qY)-p.e s=B (D (s+p.a))+((p.h₀:qY)-p.e₀)-B p.τ:=by rw[LO,QO];unfold h e τ D a;push_cast;ring
def α (p:Row)(u:qF):qY:=(p.h₀:qY)-p.e₀-B p.τ-u
def γ (p:Row)(u:qF):qY:=(p.t:qY)+p.z-2*p.τ+(u:qY)*p.δ
def BE(p:Row)(u:qF):qY:=-B u-(u:qY)*p.e₀+(u:qY)*p.δ*p.τ-p.τ^2+p.τ*((p.t:qY)+p.z)
end Row
def CP(m b:qF):qY:=(b:qY)*B (D m)-(b:qY)^2-D m^2
def Dl(h e b u:qF):qY:=(b:qY)*((h:qY)-e)-(b:qY)^2-(u:qY)*((b:qY)+e)-B u
def Dm(p:Row)(s:qF):qY:= -(s:qY)^2-(s:qY)*((p.t:qY)+p.z)
lemma P10(p:Row)(s b u:qF):CP (s+p.a) b+p.BE u+(b:qY)*p.α u+(-D (s+p.a))*p.γ u=Dm p s+Dl (p.h s) (p.e s) b u:=by unfold CP Dl Dm Row.BE Row.α Row.γ;rw[p.Q6,p.LO];unfold Row.e;push_cast;ring
def Au(q m b:qF):qL:=(q:qL)^(CP m b)/(Φ q b*Φ q m)
def Ea(p:Row)(q u:qF)(X V:qL):qL:=p.scalar*(-1:qL)^u/Φ q u*(q:qL)^(p.BE u)*X^(p.α u)*V^(p.γ u)*P q p.a V*Hg q V p.marks
def GN(q h e b u:qF):qL:=(-1:qL)^u*(q:qL)^(Dl h e b u)/(Φ q b*Φ q u)
def CG(p:Row)(q s b u:qF):qL:=p.scalar*AB q (s+p.a) p.marks*((q:qL)^(Dm p s)/Φ q s)*GN q (p.h s) (p.e s) b u
lemma MJ{q:qF}(j:2<=q)(p:Row){m:qF}(k:m<p.a)(u:qF)(X:qL):Ea p q u X ((q:qL)^(-D m))=0:=by unfold Ea D;rw[T19 j k,xP,xE]
lemma NM{q:qF}(j:2<=q)(p:Row)(s b u:qF):Au q (s+p.a) b*Ea p q u ((q:qL)^b) ((q:qL)^(-D (s+p.a)))= CG p q s b u:=by
 unfold Au Ea;rw[R16 j,←fG (q:qL) b,←zpow_mul,←zpow_mul]
 have e:=qC ((q:qL)^·) (P10 p s b u)
 simp only [fK (q_ne j)] at e
 unfold D at e;unfold CG GN D
 linear_combination p.scalar*AB q (s+p.a) p.marks*(-1:qL)^u/(Φ q b*Φ q u)*(P q p.a ((q:qL)^(-(((s+p.a:qF):qY)-1)))/Φ q (s+p.a))*e+
 p.scalar*AB q (s+p.a) p.marks*(-1:qL)^u/(Φ q b*Φ q u)*(q:qL)^(Dm p s)*(q:qL)^(Dl (p.h s) (p.e s) b u)*Y22 j s p.a
lemma Y16(n:qF):(n.choose 2:qY)-(n:qY)^2= -B n:=by
 linarith only [QO 0 n,Shift.EJ n,show B 0=0 by rfl,show B ((n:qY)+0)=B n by simp]
lemma M12{q:qF}(j:2<=q)(h e b u:qF):((q:qL)^((b:qY)*((h:qY)-(e:qY)))/AE.G q b)*(AE.mu q u*(q:qL)^(-((u:qY)*((e:qY)+(b:qY))))/AE.G q u)=GN q h e b u:=by
 unfold AE.G AE.mu
 let k:Dl h e b u=
   (b:qY)*((h:qY)-e)-(b:qY)^2+((u.choose 2:qY)-(u:qY)^2)+
    -((u:qY)*((e:qY)+b)):=by rw[Y16];unfold Dl;ring
 unfold GN;rw[Kq j b,Kq j u,←fG (q:qL) (u.choose 2),k,
  fK (q_ne j),fK (q_ne j),zpow_sub₀ (q_ne j),zpow_sub₀ (q_ne j)];ring
lemma Rn{q:qF}(j:2<=q)(p:Row)(s:qF):(q:qL)^(-((s:qY)*((p.t:qY)+p.z)))/AE.G q s=(q:qL)^(Dm p s)/Φ q s:=by unfold AE.G;rw[Kq j,←div_div,←zpow_sub₀ (q_ne j)];unfold Dm;congr 2;ring
def Bb(p:Row)(q s c:qF):qL:=p.scalar*AB q (s+p.a) p.marks*((q:qL)^(-((s:qY)*((p.t:qY)+p.z)))/AE.G q s)*((q:qL)^(-((c:qY)*p.e s))*AE.coeff q (p.h s) c)
def DK(p:Row)(q R:qF)(X V:qL):qL:=if p.ρ<=R then Ea p q (R-p.ρ) X V else 0
def DT(p:Row)(q m N:qF):qL:=if p.a<=m∧p.ρ<=N then Bb p q (m-p.a) (N-p.ρ) else 0
lemma H15{q:qF}(j:2<=q)(p:Row)(m N:qF):DT p q m N= ∑b∈range (N+1),Au q m b*DK p q (N-b) ((q:qL)^b) ((q:qL)^(-D m)):=by
 unfold DT;split
 next h=>
  let⟨k,w⟩:=h;obtain⟨s,rfl⟩:=ZF k;rw[ZE,xC p.a s,Bb,AE.Hk j,bG,Rn j];trans∑b∈range (N-p.ρ+1),Au q (s+p.a) b*
   DK p q (N-b) ((q:qL)^b) ((q:qL)^(-D (s+p.a)))
  ·apply bA rfl;intro b hb;simp only[mem_range] at hb;unfold DK;rw[WE (show p.ρ<=N-b by omega),Nat.sub_right_comm,M12 j,NM j]
   rfl
  ·apply sum_subset (range_mono (by omega))
   intro b o hb;simp only[mem_range] at o hb;unfold DK;rw[wT (show ¬p.ρ<=N-b by omega),xP]
 next=>
  symm;apply bL;intro b _;unfold DK;split
  ·rw[MJ j p (by omega),xP]
  ·rw[xP]
variable{ι:Type*}
def C (I:qH ι)(rows:ι->Row)(q R:qF)(X V:qL):qL:=∑i∈I,DK (rows i) q R X V
lemma Pb{q:qF}(j:2<=q)(I:qH ι)(rows:ι->Row)(m N:qF):∑i∈I,DT (rows i) q m N= ∑R∈range (N+1),Au q m (N-R)*C I rows q R ((q:qL)^(N-R)) ((q:qL)^(-D m)):=by
 simp_rw[H15 j];rw[bE,←sum_range_reflect (λR=>Au q m (N-R)*
  C I rows q R ((q:qL)^(N-R)) ((q:qL)^(-D m))) (N+1)];apply bA rfl;intro b hb;simp[mem_range] at hb;simp[show N-(N-b)=b by omega,C,bG]
def Ti(m b:qF)(α β:qY)(q:qF):qL:=(q:qL)^(CP m b+α*b+β*D m)/(Φ q b*Φ q m)
def T (q M:qF)(α β:qY):qL:=∑b∈range (M+1),Ti (M-b) b α β q
lemma B15{q:qF}(j:2<=q)(m b:qF)(α β:qY)(c:qL):Au q m b*(c*((q:qL)^b)^α*((q:qL)^(-D m))^(-β))= c*Ti m b α β q:=by
 unfold Ti
 unfold Au
 rw[←fG (q:qL) b,←zpow_mul,←zpow_mul,
  fK (q_ne j),fK (q_ne j)]
 rw[show -D m* -β=β*D m by ring,zM (b:qY) α]
 ring
open Filter
lemma Φ_admissible(n:qF):Adm (λq=>Φ q n):=Adm.prod (range n) (F:=λi q=>1-(q:qL)^(-((i:qY)+1))) (λ_ _=>(Adm.const 1).sub (Adm.arg.zpow _))
lemma SD(m b:qF)(α β:qY):Adm (Ti m b α β):=
 (Adm.arg.zpow _).div ((Φ_admissible b).mul (Φ_admissible m))
lemma W21{q:qF}(j:2<=q)(I:qH ι)(rows:ι->Row)(n:qF):∑m∈range (n+2),∑i∈I,DT (rows i) q m (n+1-m)= ∑R∈range (n+2),∑b∈range (n+1-R+1),Au q (n+1-R-b) b*
    C I rows q R ((q:qL)^b) ((q:qL)^(-D (n+1-R-b))):=by
 simp_rw[Pb j]
 rw[sum_sigma',sum_sigma']
 refine sum_bij' (λu _=>⟨u.2,n+1-u.1-u.2⟩) (λu _=>⟨n+1-u.1-u.2,u.1⟩) ?_ ?_ ?_ ?_ ?_
 all_goals rintro⟨x,y⟩ h;simp only [mem_sigma,mem_range] at h ⊢
 all_goals simp[show n+1-y-(n+1-x-y)=x by omega,show n+1-(n+1-x-y)-x=y by omega]<;>omega
open EH
abbrev BJ:=qF×qF×qF×qY×qY×qY
def Db(p:Row)(u:qF):BJ:=(p.r+p.t,u,p.a,p.BE u,p.α u,p.γ u)
abbrev Atom:=Σ _:BJ,qH qF×qF
def Gq(js:qF)(s:BJ):=(range s.2.2.1).powerset ×ˢ range (js+1)
def col(z:Atom):qY×qY:=(z.1.2.2.2.2.1,(z.2.2:qY)-z.1.2.2.2.2.2-z.2.1.card)
def DU(js:qF)(z:Atom)(q:qF):qL:=match z with
 |⟨(_n,u,_,e,_,_α),A,k⟩=>
  (-1:qL)^u/Φ q u*(q:qL)^e*
   (∏i∈A,-((q:qL)^((i:qY)-1)))*(q:qL)^k*js.choose k
lemma SB(js:qF)(z:Atom):Adm (DU js z):=by
 let⟨⟨n,u,a,e,α,j⟩,A,k⟩:=z;exact((((((Adm.const ((-1:qL)^u)).div (Φ_admissible u)).mul
  (Adm.arg.zpow e)).mul (Adm.prod A (F:=λi q=> -((q:qL)^((i:qY)-1)))
   (λ_ _=>(Adm.arg.zpow _).neg))).mul (Adm.arg.pow k)).mul (Adm.const _))
lemma P15{p:Row}{q u js:qF}{X V:qL}(h:p.marks.1=js)(j:V≠0):let s:=Db p u
  Ea p q u X V=
   ∑z∈Gq js s,p.scalar*(p.marks.2:qL)^(js-z.2)*
    DU js ⟨s,z⟩ q*X^(col ⟨s,z⟩).1*V^(-(col ⟨s,z⟩).2):=by
 intro s
 let b:P q p.a V= ∑A∈(range p.a).powerset,(∏i∈A,-((q:qL)^((i:qY)-1)))*V^A.card:=by simp only [P,fQ,prod_one_add,←neg_mul,bD,prod_const]
 rw[Ea,Hg,b,h,add_pow,Gq,sum_product,bG (s:=(range p.a).powerset),bK];apply bA rfl;intro A _;rw[bG];apply bA rfl;intro k _
 simp only [DU,col,s,Db,mul_pow,neg_sub,
  zpow_sub₀ j,fG,zpow_neg_one,inv_pow]
 field_simp
def Row.LF(p:Row)(q:qF):Prop:=∃z:qY,AE.G q (p.r+p.t)*p.scalar=z
section
variable{L:Type*}[uG L]
def EX(q:qF)(A1:qH L)(a:L)(m:L->qF)(js:qF):=(js,∑x∈A1.erase a,q^m x)
lemma Mq(q:qF)(A1:qH L)(a:L)(m:L->qF)(js:qF)(j:a∈A1):AB q (m a) (EX q A1 a m js)=(∑x∈A1,(q:qL)^m x)^js:=by simp[AB,EX,add_sum_erase _ (λx=>(q:qL)^m x) j]
lemma S0(q:qF)(A1:qH L)(a:L)(m m':L->qF)(js:qF)(h:∀x∈A1,x≠a->m x=m' x):EX q A1 a m js=EX q A1 a m' js:=by unfold EX;congr 1;apply bA rfl;intro x j;rw[h _ (mem_of_mem_erase j) (ne_of_mem_erase j)]
end
def QH(K:qF):qH BJ:=(cS:qH (qP (K+1)×qP (K+1)×qP (K+1)×qP 2× qP (K+1)×qP (K+1)×qP (K+1))).image λ⟨r,t,z,δ,h,e,u⟩=> Db ⟨r.1,t.val,z.1,δ.1,kG δ.isLt,h.1,e.1,0,(0,0)⟩ u.1
lemma L7{p:Row}{u K:qF}(j:p.r<=K)(k:p.t<=K)(b:p.z<=K)(c:p.h₀<=K)(d:p.e₀<=K)(g:u<=K):Db p u∈QH K:=bQ.mpr ⟨(⟨p.r,uO j⟩,⟨p.t,uO k⟩,
   ⟨p.z,uO b⟩,⟨p.δ,uO p.δ_le⟩,
   ⟨p.h₀,uO c⟩,⟨p.e₀,uO d⟩,
   ⟨u,uO g⟩),bI _,rfl⟩
def HU(l:qF×qF)(js q K:qF):Prop:=l.1=js∧l.2<=q*q^K
lemma Fw{ι:Type*}{I:qH ι}{N:qF}(h:I.card<=N)(f:ι->qL){M:qL}(j:0<=M)(k:∀i∈I, |f i| ≤M):|∑i∈I,f i| ≤(N:qL)*M:=(abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul I _ _ k).trans
  (nsmul_le_nsmul_left j h))
lemma MO{L:Type*}[uG L]{q K:qF}(j:2<=q)(A1:qH L)(a:L)(m:L->qF)(js:qF)(k:A1.card<=q)(b:∀x∈A1,m x<=K):HU (EX q A1 a m js) js q K:=by
 refine⟨rfl,?_⟩
 exact(sum_le_card_nsmul _ _ (q^K) (λi o=>
  vL (by omega) (b _ (mem_of_mem_erase o)))).trans
   (kU _ (card_erase_le.trans k))
lemma Nr{q K:qF}(j:2<=q){l:qF×qF}{js:qF}(h:HU l js q K)(m:qF):|AB q m l| ≤(q:qL)^((m+K)*js+2*js):=by
 unfold AB;rw[h.1,abs_of_nonneg (by positivity),←Nat.add_mul,jY]
 apply fM (by positivity)
 let b:=vL (n:=q) (by omega) (show m<=m+K+1 by omega)
 let c:l.2<=q^(m+K+1):=h.2.trans (by rw[xG];exact uZ _ (vL (by omega) (by omega)))
 exact_mod_cast (show q^m+l.2<=q^(m+K+2) by rw[xG];exact(kN b c).trans (by rw[←two_mul];gcongr))
lemma P14{q K y aut:qF}(j:2<=q)(k:y.choose 2<=K)(b:1<=aut):|AE.mu q y/(aut:qL)| ≤(q:qL)^K:=by
 let a:(1:qL)<=aut:=by exact_mod_cast b
 unfold AE.mu
 rw[abs_div,abs_of_nonneg (show 0<=(aut:qL) by positivity),
  abs_mul,abs_pow,abs_neg,abs_one,WG,zY,abs_of_nonneg (by positivity)]
 exact(div_le_self (by positivity) a).trans (gJ (Cz j).le k)
structure Row.Ch(p:Row)(u q K:qF)(s:qH BJ)(js:qF):Prop where
 scalar_le: |p.scalar| ≤(q:qL)^K
 marks_le:HU p.marks js q K
 L7:Db p u∈s
structure Row.GD(p:Row)(q K:qF)(js:qF):Prop where
 integral:p.LF q
 scalar_le: |p.scalar| ≤(q:qL)^K
 marks_le:HU p.marks js q K
 t_le:p.t<=K
 z_le:p.z<=K
 h_le:p.h₀<=K
 e_le:p.e₀<=K
lemma Px(I:qH ι)(rows:ι->Row)(q R K:qF)(h:R<=K)(X V:qL):C (I.filter (λi=>(rows i).r<=K)) rows q R X V=C I rows q R X V:=by
 apply sum_subset (filter_subset _ _);intro i c k;let j:¬(rows i).r<=K:=λb=>k (bB.mpr ⟨c,b⟩);let a:¬(rows i).ρ<=R:=by unfold Row.ρ;omega
 simp[DK,a]
lemma Φ_inv_bound{q:qF}(j:2<=q)(n:qF):(Φ q n)⁻¹<=(q:qL)^n:=by
 rw[inv_le_iff_one_le_mul₀ (Φ_pos j n)];let h:1<(q:qL):=Cz j
 let k:∀i∈range n,1<=(1-(q:qL)^(-((i:qY)+1)))*q:=by
  intro i _
  let b:(q:qL)^(-((i:qY)+1))<=(q:qL)^(-1:qY):=
   fZ h.le (by omega)
  let c:=qO b (show(0:qL)<=q by positivity)
  rw[zpow_neg_one,inv_mul_cancel₀ (q_ne j)] at c;linarith[show(2:qL)<=q by exact_mod_cast j]
 simpa[Φ,bD,zM] using one_le_prod k
lemma Pw(v:qY):0<=B v:=by
 change 0<=Shift.B v;by_contra! h;linarith only [show Shift.B v≤ -1 by omega,Shift.EJ v,fD (2*v+1)]
def cost(K N:qF)(js:qF):qY:=((K:qY)+1)*((K:qY)+1+3*N)+K+(((N+K)*js+2*js:qF):qY)+3*N
lemma E12(K J a:qF)(js:qF)(t:qY):∀ᶠ M:qF in atTop,2*(M:qY)^3+(2*(a:qY)-6)*(M:qY)^2+7*M+2 +cost K (J+3*M+a+1) js+K<=Shift.H a M-t*M:=by
 let c₀:=2+cost K (J+a+1) js+K+(a:qY)^2;let c₁:qY:=7+9*((K:qY)+1)+3*js+9+t-(Shift.B a-4*a)
 filter_upwards [bV c₀.toNat,bV c₁.toNat,bV 1] with M h₀ h₁ hm
 have y:=qO (show c₁<=(M:qY) by omega) (jZ M)
 have v:=qO (show (1:qY)<=M by omega) (jZ M)
 have x:c₀<=(M:qY):=by omega
 dsimp only [c₁,c₀,cost,Shift.H] at y x ⊢;push_cast at y x ⊢;linarith only [y,v,x]
lemma Rq(K J a:qF)(j:a<=2)(js:qF)(t:qY):∀ᶠ M:qF in atTop,∀q:qF,2<=q→ ∀(I:qH ι) (rows:ι->Row),I.card<=q^K→ (∀i∈I,(rows i).GD q K js)→ let n:=J+3*M+a
  |(∑m∈range (n+2),∑i∈I,DT (rows i) q m (n+1-m)) -
   ∑R∈range (J+1),∑b∈range (n+1-R+1),Au q (n+1-R-b) b*
    C I rows q R ((q:qL)^b) ((q:qL)^(-D (n+1-R-b)))| ≤
   (((n+2:qF):qL))^2*(q:qL)^(Shift.H a M-t*M):=by
 filter_upwards [E12 K J a js t] with M hM
 intro q hq I rows hI hp n
 have k:J+1<=n+2:=by unfold n;omega
 rw[W21 hq,←sum_range_add_sum_Ico _ k,add_sub_cancel_left];have c:0 <(q:qL):=zero_lt_one.trans (Cz hq);rw[sq,qS]
 apply Fw (by rw[Nat.card_Ico];omega) _ (by positivity)
 intro R hR
 apply Fw (by rw[card_range];omega) _ (by positivity)
 intro b hb;obtain⟨d,h₂⟩:=mem_Ico.mp hR;have g:=kG (mem_range.mp hb)
 let N:=n+1
 generalize hm:n+1-R-b=m
 refine le_trans (b:=(q:qL)^(CP m b+cost K N js+K)) ?_ (fZ (Cz hq).le ?_)
 next=>
  unfold C;rw[bG,fK (q_ne hq),fG,zM _ ((q:qL)^K),←yR q K]
  refine Fw hI _ (by positivity) ?_
  intro i hi;let p:=rows i;have j:=hp i hi;unfold DK
  split
  next hρ=>
   rcases lt_or_ge m p.a with hl | hl
   ·rw[MJ hq p hl,xP,abs_zero];positivity
   obtain⟨s,rfl⟩:∃s,m=s+p.a:=⟨m-p.a,(zW hl).symm⟩
   rw[NM hq]
   let u:=R-p.ρ
   have v:s+p.a<=N:=by unfold N;omega
   have o: |AB q (s+p.a) p.marks| ≤ (q:qL)^((N+K)*js+2*js):=
    (Nr hq j.marks_le _).trans (gJ (Cz hq).le (kZ (kU _ (kZ v _)) _))
   have l: -1<=p.τ∧p.τ<=K:=by
    have:=p.δ_le;have:p.t<=K:=j.t_le;unfold Row.τ D Row.a;omega
   have hl{i:qF} (g:i<=N) {t:qY} (j:t<=(K:qY)+1):(i:qY)*t<=(N:qY)*(K+1):=
    (jU j (jZ i)).trans (qO (by omega) (by positivity))
   have x:=hl (i:=b) (by unfold N;omega) (show(p.h₀:qY)-p.e₀-B p.τ<=K+1 by have:=Pw p.τ;have:p.h₀<=K:=j.h_le;omega)
   have y:=hl (i:=s) (by omega) (show p.τ<=(K:qY)+1 by omega)
   have z:=zL (show 0<=(K:qY)+1-p.τ by omega) (show 0<=(K:qY)+1+p.τ by omega)
   refine le_trans (b:=(q:qL)^K*(q:qL)^((N+K)*js+2*js)*((q:qL)^(Dm p s)*(q:qL)^s)*
    (1*(q:qL)^(Dl (p.h s) (p.e s) b u)*((q:qL)^b*(q:qL)^u))) ?_ ?_
   ·simp only [CG,GN,abs_mul,abs_inv,abs_pow,abs_neg,abs_one,WG,abs_of_pos (Φ_pos hq _),abs_of_pos (zpow_pos c _),WD,mul_inv]
    have i:=Φ_pos hq s;have m:=Φ_pos hq b;have n:=Φ_pos hq u;gcongr
    all_goals first|exact j.scalar_le|exact Φ_inv_bound hq _
   simp only [zY,←fG (q:qL),←fK (q_ne hq)]
   apply fZ (Cz hq).le
   unfold Dm Dl CP cost;rw[p.Q6,p.LO];push_cast
   have r:(s:qY)+b+u<=3*N:=by unfold N u;omega
   linarith only [x,y,z,r,Pw u,show 0<=(u:qY)*((b:qY)+p.e s) by positivity,show 0<=(s:qY)*((p.t:qY)+p.z) by positivity]
  next=>rw[xP,abs_zero];positivity
 subst m
 have e:D (n+1-R-b)+b<=3*(M:qY)+a-1:=by
  unfold D n;unfold n at h₂ g;omega
 have v:=Shift.Rk (jZ a) (by omega)
  (jZ M) (show -1<=D (n+1-R-b) by unfold D;omega)
  (jZ b) e
 simp only [Shift.ET,xE,jB] at v;change CP (n+1-R-b) b<=_ at v;unfold N;unfold n at v ⊢;omega
end
end AV
section
namespace LP
open Shift
lemma Rx(S:qH (qY×qY)):∃l:qY,∀p∈S,l≤ -w p.1 p.2-5:=by
 let d(j:qY×qY):=(w j.1 j.2).toNat;refine⟨-((S.sup d:qF):qY)-5,λj k=> ?_⟩;have:=Finset.le_sup (f:=d) k;unfold d at*;omega
end LP
end
section
namespace KO
open Filter Shift
def Em(K a s:qY)(j:qY×qY):=spec (Ap K a s j)
lemma Hy(n:qF):AK (phi n) (λp=>AV.Φ p n):=by
 induction n with
 |zero=>simpa[phi,AV.Φ] using AK.one
 |succ n j=>
  simpa[phi,AV.Φ,Finset.prod_range_succ,fQ] using
   j.mul (AK.one.add (AK.arg.zpow (-((n:qY)+1))).neg)
def FE(K a s:qY)(S:qH (qY×qY))(W:qY×qY->qF->qL)(p:qF):qL:=∑j∈S,W j p*Em K a s j p
open Finset in
lemma RX{a:qY}(k:0<=a)(b:a<=2) (S:qH (qY×qY)) {l:qY} (d:∀j∈S,l≤ -w j.1 j.2-5) (W:qY×qY->qF->qL) (h:∀(t:qF) (K:qY),AU l (l+(t:qY))<=K->Adm (FE K a (l+(t:qY)) S W)):∀i∈S,Adm (W i):=by
 intro p m
 classical
 let e:=λt q:qY×qY=>if q=t then (1:Fr) else 0
 let V:=λs=> ∑q∈S,Ap (AU l s) a s q•e q
 have o:e p∈yH Fr (V '' Set.Ici l):=by
  by_contra hn
  obtain⟨f,hne,hker⟩:=kS hn;let U:=S.filter λq=>f (e q)≠0
  obtain⟨s,sl,hs⟩:=X15 k b U (λj hj=>d j (bB.mp hj).1) ⟨p,bB.mpr ⟨m,hne⟩⟩
   (λq=>f (e q)) (λ_ ht=>(bB.mp ht).2)
  have n:f (V s)=0:=vP.mp (hker (wI (show V s∈V '' Set.Ici l from⟨s,sl,rfl⟩)));simp[V,map_sum,uJ,fO] at n;apply hs
  trans∑q∈S,f (e q)*Ap (AU l s) a s q
  ·refine sum_subset (filter_subset _ _) ?_
   simp[U];grind
  simpa[zM] using n
 let A (v:qY×qY->Fr) (q:qF):=∑j∈S,W j q*spec (v j) q
 suffices Adm (A (e p)) by
  apply this.congr;refine Eventually.of_forall λq=> ?_
  simp[A,e,apply_ite (λx=>spec x q),m]
 generalize e p=v at o ⊢
 induction o using Submodule.span_induction with
 | zero=>simpa[A] using Adm.const 0
 | mem v hv=>
  obtain⟨s,hs,rfl⟩:=hv
  have hm:=h (s-l).toNat _ jT
  rw[show l+((s-l).toNat:qY)=s by have:l<=s:=hs;omega] at hm
  apply hm.congr;exact Eventually.of_forall λq=>vU rfl λj hj=>by simp[V,e,Finset.sum_apply,hj,Em]
 | add x y _ _ hx hy=>
  apply(hx.add hy).congr
  filter_upwards [(bW S).mpr (λj _=>show _=ᶠ[A8] _ from AK.add (x:=x j) (y:=y j) EventuallyEq.rfl EventuallyEq.rfl)] with q g
  unfold A;rw[←kJ]
  exact vU rfl λj hj=>by rw[yS,g j hj,mul_add]
 | smul c x _ hx=>
  apply((Mt c).mul hx).congr
  filter_upwards [(bW S).mpr (λj _=>show _=ᶠ[A8] _ from AK.mul (x:=c) (y:=x j) EventuallyEq.rfl EventuallyEq.rfl)] with q g
  unfold A;rw[Finset.mul_sum]
  exact vU rfl λj hj=>by rw[WP,fO,g j hj,WT]
end KO
end

-- Recover the coefficients using finite products.
namespace Euler
open Finset Filter
open scoped Topology
open Shift RatFunc
abbrev Φ:=AV.Φ
variable{p:qF}
private lemma one_lt(j:3<=p):1<(p:qL):=AE.GW (by omega)
private lemma pos(j:3<=p):0<(p:qL):=zero_lt_one.trans (one_lt j)
lemma Q5{x:Fr}{d:qY}{f:qF->qL}(h:Low x d)(k:AK x f):∀ᶠ p in A8, |f p| ≤(p:qL)^(d+1):=by
 by_cases j:x=0
 ·subst x;filter_upwards [k,Ak (bV 2)] with p e q
  rw[←e,LA,abs_zero];exact(zpow_pos (zero_lt_one.trans (AE.GW q)) _).le
 let y:=x*X^(-(d+1))
 let b:intDegree y<0:=by
  rw[show y=x*X^(-(d+1)) from rfl,intDegree_mul j (zpow_ne_zero _ X_ne_zero),
   G1];have:=h j;omega
 let c:y.num.degree<y.denom.degree:=by apply Polynomial.degree_lt_degree;change (y.num.natDegree:qY)-y.denom.natDegree<0 at b;omega
 let g:=(y.num.div_tendsto_atTop_zero_of_degree_lt y.denom c).comp
  (fS.mono_left Ak);let v:AK y (λp=>f p*(p:qL)^(-(d+1))):=k.mul (AK.arg.zpow _)
 filter_upwards [v,g.abs.eventually_lt_const (show|(0:qL)| <1 by simp),
  Ak (bV 2)] with p he hl q
 change|spec y p| <1 at hl;let o:=zpow_pos (zero_lt_one.trans (AE.GW q)) (d+1);rw[he,zpow_neg,←WD,abs_div,abs_of_pos o] at hl;exact((div_lt_one o).mp hl).le
section
lemma R5(j M:qY)(n:qF)(k:0<=M-j):phi ((M-j).toNat+n)/phi (M-j).toNat= ∑A∈(range n).powerset,(-1:Fr)^A.card*X^(gain j A-A.card*M):=by
 let h:=(Ee (M-j).toNat).1;unfold phi at*;rw[bU,cW _ h];simp only[fQ,prod_one_add];rw[←fQ M j];apply bA rfl;intro A q;clear q
 induction A using yK with
 |empty=>simp[gain]
 | @insert x A o w=>
  rw[prod_insert o,w,card_insert_of_notMem o,vI];simp only[gain,sum_insert o,uM,wY,Int.toNat_of_nonneg k];simp only[fQ,neg_add_rev,neg_neg];let b:(X:Fr)≠0:=X_ne_zero;simp only[fK b,zpow_neg,neg_mul,add_mul,zY];ring
def power(a m k α β:qY):qY:=ET (2*m+a-k) (m+k) α β-H a m
def F6(a α β S:qY):=3*(a^2+5*a)+6*ell α β+2*(S+1+w α β)
def loss(a α β S:qY):=(F6 a α β S^2+β*a).toNat
lemma Md{a m k α β S:qY}{u v:qH qF}(j:0<=a)(b:k<=3*m)(_c:0<=m)(d:S<row a α β k u v):-row a α β k u v*m+Cb a α β k u v≤(loss a α β S:qY)-(S+1)*m:=by
 let h:=zL (fY.mpr b)
  (show 0<=row a α β k u v-S-1 by omega)
 let g:F6 a α β S^2+β*a<=(loss a α β S:qY):=by unfold loss;omega
 let e:=fD (F6 a α β S);let o:=fD (F6 a α β S-k);unfold F6 at o g e;unfold row at h;unfold row Cb E4
 linarith only [h,g,o,J9 a k,qC (k*·) (Gf a k),
  J5 (k-a-1) u,J5 (-k) v,jZ u.card,jZ v.card,
  zL j (jZ u.card),zL j (fD k),fD (k-u.card),
  fD (4*k+3*v.card),fD (u.card:qY),fD k,e]
open KO
def Bv{F:Type*}[vE F](x:F)(v:qF->F)(N M:qF)(a m k α β:qY):=(v N*v M)*x^(power a m k α β)/(v (2*m+a-k+1).toNat*v (m+k).toNat)
def EO(a m:qY)(j:qY×qY)(z:Slot):=X^(-row a j.1 j.2 z.1 z.2.1 z.2.2*m)*At a j z
lemma N15{a m K k:qY}(b:0<=a)(c:K<=m)(d:0<=m) (g:k∈Icc (-K) K) (j:qY×qY):Bv X phi (2*m+a+K+1).toNat (m+K).toNat a m k j.1 j.2= ∑z∈AP K k,EO a m j ⟨k,z⟩:=by
 rw[mem_Icc] at g
 have e:=R5 (k-a-1) (2*m) (K+k).toNat (by omega)
 have o:=R5 (-k) m (K-k).toNat (by omega)
 rw[show 2*m-(k-a-1)=2*m+a-k+1 by omega,
   show(2*m+a-k+1).toNat+(K+k).toNat=(2*m+a+K+1).toNat by omega] at e
 rw[sub_neg_eq_add,show(m+k).toNat+(K-k).toNat=(m+K).toNat by omega] at o
 unfold Bv
 rw[mul_right_comm,zM _ (X^_),qS,WS,←div_mul_div_comm,e,o,
  bK,bG,AP,sum_product]
 apply bA rfl;intro u _;rw[bG,bG];apply bA rfl;intro v _
 have i: -row a j.1 j.2 k u v*m+Cb a j.1 j.2 k u v=
   power a m k j.1 j.2+(gain (k-a-1) u-u.card*(2*m))+(gain (-k) v-v.card*m):=by
  unfold row Cb E4 power;linarith only [N2 a m k j.1 j.2]
 simp only [EO,At,zF]
 have h:=qC ((X:Fr)^·) i
 simp only [fK (X_ne_zero:(X:Fr)≠0)] at h
 linear_combination (-1:Fr)^u.card*(-1)^v.card*h.symm
lemma SF(j:3<=p)(N M:qF){a m:qY}(c:0<=a)(g:3<=m) (α β:qY):(Φ p N*Φ p M)*(p:qL)^(-H a m)*AV.T p (3*m+a+1).toNat α β= ∑k∈Icc (-m) (2*m+a+1),Bv (p:qL) (Φ p) N M a m k α β:=by
 unfold AV.T AV.Ti;rw[bG];refine sum_bij (λb _=>(b:qY)-m) ?_ ?_ ?_ ?_
 ·intro b hb
  rw[mem_range] at hb;rw[mem_Icc];omega
 ·intro b hb d hd h
  omega
 ·intro k hk
  rw[mem_Icc] at hk
  exact⟨(m+k).toNat,mem_range.mpr (by omega),by omega⟩
 ·intro b hb
  rw[mem_range] at hb
  have e:AV.D ((3*m+a+1).toNat-b)=2*m+a-(b-m):=by
   unfold AV.D;omega
  have v:m+((b:qY)-m)=b:=by omega
  have o:(2*m+a-((b:qY)-m)+1).toNat=(3*m+a+1).toNat-b:=by omega
  unfold Bv power ET;rw[o,v,Int.toNat_natCast,←e,zpow_sub₀ (pos j).ne',zpow_neg];unfold AV.CP AV.B;ring
lemma Z11{a m S q K:qY} (b:0<=a) (c:a<=2) (d:3<=m) (j:qY×qY) (g:q≤ -w j.1 j.2-5) (e:AU q S<=K) (o:K<=m):let N:=(2*m+a+K+1).toNat
  let M:=(m+K).toNat
  ∀ᶠ p in A8, |(Φ p N*Φ p M)*(p:qL)^(-H a m)*AV.T p (3*m+a+1).toNat j.1 j.2 -
   ∑s∈Icc q S,(p:qL)^(-s*m)*Em K a s j p| ≤
   (p:qL)^((loss a j.1 j.2 S:qY)-(S+1)*m+1):=by
 intro N M;let I:=Icc (-m) (2*m+a+1);let J:=Icc (-K) K;let D:=(loss a j.1 j.2 S:qY)-(S+1)*m;let r (z:Slot):=row a j.1 j.2 z.1 z.2.1 z.2.2
 let F:=λk=>Bv X phi N M a m k j.1 j.2
 let h:Low ((∑k∈I,F k) - ∑s∈Icc q S,X^(-s*m)*Ap K a s j) D:=by
  let i:J⊆I:=by
   intro k G;simp only [I,J,mem_Icc] at G ⊢;omega
  rw[←sum_sdiff i,add_sub_assoc];apply Low.add
  ·refine Low.sum _ λk G=> ?_
   let⟨t,V⟩:=mem_sdiff.mp G;rw[mem_Icc] at t
   let x:S < row a j.1 j.2 k ∅ ∅ :=
    cC λh=>V (Np b c g e h)
   let y:=Md b (by omega:k<=3*m) (by omega:0<=m) x
   simp only [row,Cb,E4,gain,sum_empty,card_empty,uI] at y;intro _
   let f(n m:qF):phi n*phi m≠0∧intDegree (phi n*phi m)=0:=
    ⟨gA (Ee n).1 (Ee m).1,by
     rw[intDegree_mul (Ee n).1 (Ee m).1,(Ee n).2,(Ee m).2,jB]⟩
   let A:(X:Fr)^power a m k j.1 j.2≠0:=zpow_ne_zero _ X_ne_zero;unfold F Bv
   rw[intDegree_div (gA (f _ _).1 A) (f _ _).1,
    intDegree_mul (f _ _).1 A,(f _ _).2,(f _ _).2,G1]
   unfold D power;linarith only [y,N2 a m k j.1 j.2]
  let B:(∑k∈J,F k)= ∑z∈BX K,EO a m j z:=by
   rw[BX,sum_sigma]
   exact bA rfl λk G=>N15 b o (by omega) G j
  rw[B];simp only [Ap,EP,bF,bG,mul_ite,xP];rw[bE,←bJ];refine Low.sum _ λz A=> ?_
  let E:q<=r z:=by
   let h:=Kz (k:=z.1) (u:=z.2.1) (v:=z.2.2) j.1 j.2 b c;unfold r;have:=fD z.1;omega
  unfold r at E;simp only [sum_ite_eq,mem_Icc,E,true_and]
  split
  ·simp[Low,EO]
  next l=>
   rw[ZK];let G:=(mem_Icc.mp (mem_sigma.mp A).1).2;intro _;unfold EO
   rw[intDegree_mul (zpow_ne_zero _ X_ne_zero) (EU ..).1,
    G1,(EU ..).2]
   exact Md b (by omega) (by omega) (cC l)
 let O:AK (∑k∈I,Bv X phi N M a m k j.1 j.2)
   (λp=> ∑k∈I,Bv (p:qL) (Φ p) N M a m k j.1 j.2):=by
  apply AK.sum _ (F:=λk p=>Bv (p:qL) (Φ p) N M a m k j.1 j.2);intro k;simp only [Bv,WD]
  exact(((Hy _).mul (Hy _)).mul (AK.arg.zpow _)).mul ((Hy _).mul (Hy _)).inv
 let P:=AK.sum (Icc q S) (X:=λs=>X^(-s*m)*Ap K a s j)
  (F:=λs p=>(p:qL)^(-s*m)*Em K a s j p)
  λs=>(AK.arg.zpow _).mul
   (show AK (Ap K a s j) (Em K a s j) from EventuallyEq.rfl)
 rw[fQ] at h
 filter_upwards [Q5 h (O.add P.neg),Ak (bV 3)]
  with p B f
 rwa[SF f N M b d,fQ]
def Ml(a S:qY)(cols:qH (qY×qY))(d:qF):qY:=(d:qY)+(cols.sup λj=>loss a j.1 j.2 S:qF)+1
lemma Hk{a:qF}(k:a<=2)(cols:qH (qY×qY)) (W:qY×qY->qF->qL) {l:qY} (b:∀j∈cols,l≤ -w j.1 j.2-5) (c:∃d:qF,∀ᶠ (p:qF) in A8,∀j∈cols, |W j p| ≤ (p:qL)^d):
  ∀S B:qY,AU l S<=B→ ∃C:qY,∀ᶠ (m:qF) in atTop,∃N M:qF,∃K:qL,∀ᶠ (p:qF) in A8,|(∑j∈cols,W j p*AV.T p (3*m+a+1) j.1 j.2) *(AV.Φ p N*AV.Φ p M)*(p:qL)^(-H a m) -
     ∑s∈Icc l S,(p:qL)^(-s*m)*FE B a s cols W p| ≤K*(p:qL)^(C-(S+1)*m):=by
 let⟨d,c⟩:=c;intro S B u;refine⟨Ml a S cols d,?_⟩
 filter_upwards [bV 3,bV B.toNat] with m y v
 let N:=(2*(m:qY)+a+B+1).toNat;let M:=((m:qY)+B).toNat;refine⟨N,M,(cols.card:qL),?_⟩
 let g:=(bW cols).mpr λj o=>
  Z11 (jZ a) (by omega) (by omega:3<=(m:qY))
   j (b j o) u (by omega)
 rw[show(3*(m:qY)+a+1).toNat=3*m+a+1 by omega] at g
 filter_upwards [c,g,Ak (bV 3)] with p c g q
 let e:(∑s∈Icc l S,(p:qL)^(-s*m)*FE B a s cols W p)=
   ∑j∈cols,W j p*(∑s∈Icc l S,(p:qL)^(-s*m)*Em B a s j p):=by
  simp only [FE,bG];rw[bE];apply bA rfl;intro j _;exact bA rfl (λs _=>WT _ _ _)
 rw[e,bK,bK,←bJ]
 apply AV.Fw jT _ (by have:=pos q;positivity)
 intro j o;let g:=g j o
 rw[show W j p*AV.T p (3*m+a+1) j.1 j.2*(Φ p N*Φ p M) *
   (p:qL)^(-H a m)=W j p*((Φ p N*Φ p M)*(p:qL)^(-H a m) *
    AV.T p (3*m+a+1) j.1 j.2) by ring,←WF,abs_mul]
 refine(fR (c j o) g (abs_nonneg _) (ZV (pos q).le _)).trans ?_;rw[←fG (p:qL) d,←fK (pos q).ne'];apply fZ (one_lt q).le;unfold Ml
 have:=Finset.le_sup (f:=λi:qY×qY=>loss a i.1 i.2 S) o;omega
end
end Euler
section
namespace J1
open Filter Finset AV KO EH
lemma EI{P:qF->Prop}(h:∃ᶠ n in atTop,P n)(R:qF):∃a:qF,a<=2∧∃ᶠ m in atTop,P (R+3*m+a):=by
 by_contra q;let j:∀ᶠ m in atTop,∀a∈range 3,¬P (R+3*m+a):=
  (bW _).mpr λa o=>
   not_frequently.mp λw=>q ⟨a,kG (mem_range.mp o),w⟩;let⟨N,k⟩:=eventually_atTop.mp j;let⟨n,u,v⟩:=frequently_atTop.mp h (R+3*N);apply k ((n-R)/3) (by omega) ((n-R)%3) (mem_range.mpr (by omega))
 rwa[show R+3*((n-R)/3)+(n-R)%3=n by omega]
lemma N13(M:qF)(α β:qY):Adm (λp=>T p M α β):=by
 exact Adm.sum _ (F:=λb=>Ti (M-b) b α β) (λ_ _=>SD ..)
abbrev Ff:=qF->qH (qY×qY)
abbrev EV:=qF->qY×qY->qF->qL
def Lm(S:qH (qY×qY))(W:qY×qY->qF->qL)(M p:qF):qL:=∑j∈S,W j p*T p M j.1 j.2
def GB(S:Ff)(W:EV)(n R p:qF):qL:=∑i∈range R,Lm (S i) (W i) (n+1-i) p
lemma RQ(S:Ff)(W:EV)(n R:qF)(h:∀i<R,∀j∈S i,Adm (W i j)):Adm (GB S W n R):=by
 apply Adm.sum (range R) (F:=λi=>Lm (S i) (W i) (n+1-i));intro i k;apply Adm.sum (S i) (F:=λj p=>W i j p*T p (n+1-i) j.1 j.2);exact λj o=>(h i (mem_range.mp k) j o).mul (N13 _ _ _)
def Pg(b:qF->qF->qL)(S:Ff)(W:EV):Prop:=∀R a:qF,a<=2->∀d:qY,∀ᶠ m:qF in atTop,∃K:qL,∀ᶠ p in A8,|b (R+3*m+a) p-GB S W (R+3*m+a) (R+1) p| ≤ K*(p:qL)^(Shift.H a m-d*m)
lemma P22{S:qH (qY×qY)}{W:qY×qY->qF->qL}(h:∀j∈S,Bz (W j)):∃d:qF,∀ᶠ p in A8,∀j∈S, |W j p| ≤ (p:qL)^d:=by
 have k:∀j∈S,∃B:qF,∀ᶠ p in A8, |W j p| ≤ (p:qL)^B:=by
  intro j hj;obtain⟨_,_,_,ha,hb⟩:=h j hj;obtain⟨x,hx⟩:=ha.AW
  let n:=x.intDegree.toNat;refine⟨n+1,?_⟩
  filter_upwards [Euler.Q5 (x:=x) (d:=(n:qY)) (λ_=>by unfold n;omega) hx,hb] with p hp hp' 
  exact hp'.trans ((le_abs_self _).trans hp)
 choose! B hB using k;refine⟨S.sup B,?_⟩;apply(bW _).mpr;intro j hj
 filter_upwards [hB j hj,(bV 1).filter_mono Ak] with p hp hp1
 exact hp.trans (gJ (by exact_mod_cast hp1) (Finset.le_sup (f:=B) hj))
lemma T22{p:qF}(j:3<=p)(N M:qF){x y z K L:qL} {H U V:qY} (k:U<=V) (b: |x-y| ≤ K*(p:qL)^(H+U)) (c: |y*(Φ p N*Φ p M)*(p:qL)^(-H)-z| ≤ L*(p:qL)^V):
  |x*(Φ p N*Φ p M)*(p:qL)^(-H)-z| ≤ (|K|+L)*(p:qL)^V:=by
 have d:(1:qL)<=(p:qL):=by exact_mod_cast (by omega:1<=p)
 have g:0 <(p:qL):=by linarith
 have e:(Φ p N*Φ p M)<=1:=by
  have h (N:qF):Φ p N<=1:=prod_le_one
   (λi _=>fY.mpr (zpow_le_one_of_nonpos₀ d (by omega)))
   (λ_ _=>sub_le_self _ (zpow_pos g _).le)
  exact(mul_le_of_le_one_right (Φ_pos (by omega) N).le (h M)).trans (h N)
 rw[add_mul];refine(abs_sub_le _ (y*(Φ p N*Φ p M)*(p:qL)^(-H)) _).trans (add_le_add ?_ c)
 rw[←sub_mul,←sub_mul,abs_mul,abs_mul,abs_of_nonneg (zL (Φ_pos (by omega) N).le (Φ_pos (by omega) M).le),
  abs_of_pos (by positivity:0 <(p:qL)^(-H))]
 refine (qO ((mul_le_of_le_one_right (abs_nonneg _) e).trans
  (b.trans (qO (le_abs_self K) (by positivity)))) (by positivity:0<=(p:qL)^(-H))).trans ?_
 rw[qS,←fK g.ne',show H+U+ -H=U by omega]
 exact jU (fZ d k) (abs_nonneg K)
lemma LX{b:qF->qF->qL}{S:Ff}{W:EV} (hb:∃ᶠ n in atTop,Adm (b n)) (k:∀R,∀j∈S R,Bz (W R j)) (c:Pg b S W):∀R,∀j∈S R,Adm (W R j):=by
 intro R
 induction R using ZG with
 | h R ih=>
  let⟨a,f,hf⟩:=EI hb R;let⟨l,V⟩:=LP.Rx (S R)
  apply RX (a:=a) (by omega) (by omega) (S R) V (W R)
  intro i
  induction i using ZG with
  | h i ii=>
   intro B U;let t:=l+(i:qY)
   let d:l<=t:=by unfold t;omega
   let A:=λs=>FE B a s (S R) (W R)
   obtain⟨D,Y,_⟩:=Bz.linear_combination (S R) (R:=Em B a t)
    (k R) (λ_ _=>Mt _)
   let⟨C,X⟩:=Euler.Hk f _ _ V (P22 (k R)) t B U
   let⟨m,hm,hm',⟨N,M,L,hL⟩,K,P⟩:=
    (hf.and_eventually ((bV (D.natDegree+C.natAbs+1)).and
     (X.and (c R a f (t+2))))).exists
   let E:=((m:qY)-C).toNat;let n:=R+3*m+a;let G:=λp=>(b n p-GB S W n R p)*(Φ p N*Φ p M)*(p:qL)^(-Shift.H a m)
   let g:Adm G:=((hm.sub (RQ S W n R ih)).mul
    ((Φ_admissible N).mul (Φ_admissible M))).mul (Adm.arg.zpow _)
   let T:=λ(s:qY) (p:qF)=>(p:qL)^(-s*m)*A s p
   let e:Adm (λp=> ∑s∈Ico l t,T s p):=by
    apply Adm.sum _ (F:=T);intro s v;let⟨v,x⟩:=mem_Ico.mp v
    let h:=ii (s-l).toNat (by unfold t at x;omega) B (by unfold Shift.AU at*;omega)
    rw[show l+((s-l).toNat:qY)=s by omega] at h
    exact(Adm.arg.zpow _).mul h
   refine U13 (K:= |K|+L) Y ((Adm.arg.zpow (t*m)).mul (g.sub e))
    (show D.natDegree < E by unfold E;omega) ?_
   filter_upwards [hL,P,Ak (bV 3)] with p y q hp
   let o: -((t+2)*m)<=C-(t+1)*m:=by
    grind only
   unfold GB at q
   rw[sum_range_succ,show R+3*m+a+1-R=3*m+a+1 by omega,←sub_sub] at q
   let r:=T22 hp N M o q y
   let u:0 <(p:qL):=by exact_mod_cast (show 0 < p by omega)
   rw[sum_Icc_eq_sum_Ico_add _ d,←sub_sub] at r;let B:=G p - ∑s∈Ico l t,T s p
   let w:(p:qL)^(t*m)*(p:qL)^(-t*m)=1:=by rw[←fK u.ne',neg_mul,add_neg_cancel,zpow_zero]
   rw[abs_sub_comm,show(p:qL)^(t*m)*B-A t p=
    (p:qL)^(t*m)*(B-(p:qL)^(-t*m)*A t p) by
     conv_rhs=>rw[WF,←qS _ _ (A t p),w,zY],abs_mul,abs_of_pos (zpow_pos u _)]
   refine(jU r (zpow_pos u _).le).trans_eq ?_
   rw[WT,←fK u.ne',
    show t*m+(C-(t+1)*m)= -(E:qY) by
     rw[add_mul t 1,zY];unfold E;omega,
    zpow_neg,fG,WD]
end J1
end
section
namespace E3
open Filter Finset AV J1 EH
structure Du where
 ids:qF->qF->qH qF
 row:qF->qF->qF->Row
 shapes:qF->qH BJ
namespace Du
variable(d:Du)
def B2(R p:qF)(X V:qL):=C (d.ids R p) (d.row R p) p R X V
def GF(R M p:qF):qL:=∑b∈range (M+1),Au p (M-b) b*d.B2 R p ((p:qL)^b) ((p:qL)^(-D (M-b)))
def Ch(js:qF):Prop:=∀R,∃K:qF,∀ᶠ p in A8,(d.ids R p).card<=p^K∧∀i∈d.ids R p,(d.row R p i).ρ<=R->(d.row R p i).LF p∧(d.row R p i).Ch (R-(d.row R p i).ρ) p K (d.shapes R) js
def K5(js:qF):Prop:=∀n r,r<n+2->∀ᶠ p in A8,AA.Bb n js r p= ∑R∈range (n+1-r+1),Au p r (n+1-r-R)*d.B2 R p ((p:qL)^(n+1-r-R)) ((p:qL)^(-D r))
def Hs(js:qF):Prop:=∀J a:qF,a<=2->∀t:qY,∀ᶠ m:qF in atTop,∃K:qL,∀ᶠ p in A8,|AA.B0 (J+3*m+a) js p - ∑i∈range (J+1),d.GF i (J+3*m+a+1-i) p| ≤ K*(p:qL)^(Shift.H a m-t*m)
def support(js:qF):Ff:=λR=>((d.shapes R).sigma (Gq js)).image col
def Ki(js:qF)(W:EV):Prop:=
 ∀R,∀ᶠ p in A8,∀m b,Au p m b*d.B2 R p ((p:qL)^b) ((p:qL)^(-D m))=
  ∑j∈d.support js R,W R j p*Ti m b j.1 j.2 p
variable{d}{js:qF}{W:EV}
lemma L11(h:d.Ch js):∃W,d.Ki js W ∧ ∀R,∀j∈d.support js R,Bz (W R j):=by
 let J R q:=(d.ids R q).filter (λi=>(d.row R q i).ρ<=R);let t R q i:=Db (d.row R q i) (R-(d.row R q i).ρ);let L R k q:=(J R q).filter (λi=>t R q i=k)
 let z R m q i:=(d.row R q i).scalar*((d.row R q i).marks.2:qL)^m;let F R (u:Atom) q:=∑i∈L R u.1 q,z R (js-u.2.2) q i;let T R:=(d.shapes R).sigma (Gq js)
 let W R j q:=∑u∈(T R).filter (λu=>col u=j),F R u q*DU js u q;refine⟨W,?_,?_⟩
 ·intro R
  obtain⟨K,hh⟩:=h R
  filter_upwards [hh,(bV 2).filter_mono Ak] with q hq h2
  intro m b
  let X:=(q:qL)^b;let V:=(q:qL)^(-D m)
  have hv:V≠0:=zpow_ne_zero _ (q_ne h2)
  simp_rw[←B15 h2];rw[←bG];congr 1
  have c:∀i∈J R q,t R q i∈d.shapes R:=λi w=>
   (hq.2 _ (bB.mp w).1 (bB.mp w).2).2.L7
  have g:∀u∈T R,col u∈d.support js R:=λu hu=>mem_image_of_mem col hu
  have v:(∑j∈d.support js R,W R j q*X^j.1*V^(-j.2))=
    ∑u∈T R,F R u q*DU js u q*X^(col u).1*V^(-(col u).2):=by
   rw[←bM g];apply bA rfl;intro j _;unfold W;rw[bK,bK]
   exact bA rfl λu hu=>by rw[(bB.mp hu).2]
  unfold B2 C
  rw[v,←sum_filter_of_ne (p:=λi=>(d.row R q i).ρ<=R)
   (λi _ hn=>by by_contra e;exact hn (by simp[DK,e])),
   ←bM c,sum_sigma]
  apply bA rfl;intro k _;simp only [F,bK];rw[bE (s:=Gq js k)];apply bA rfl;intro i w;obtain⟨o,c⟩:=bB.mp w;rw[←c,DK,WE (bB.mp o).2]
  exact P15 (hq.2 _ (bB.mp o).1 (bB.mp o).2).2.marks_le.1 hv
 intro R j _;obtain⟨K,hh⟩:=h R;apply Bz.linear_combination _ (F:=F R) (R:=DU js) _ (λ_ _=>SB ..);intro u _;let k:=u.1;let m:=js-u.2.2;let E:=(K+1)*m
 let D:zX qL:=∏i∈range k.1,(Polynomial.X^k.1-Polynomial.X^i)
 have hd(q:qF):D.eval (q:qL)=AE.G q k.1:=by simp[D,AE.G,Polynomial.eval_prod]
 have n:D≠0:=λe=>AE.DC jT k.1 (by rw[←hd,e,Polynomial.eval_zero])
 refine⟨D,⟨n,?_⟩,_,(Adm.arg.pow K).mul ((Adm.arg.pow K).mul (Adm.arg.pow E)),?_⟩
 ·filter_upwards [hh,(bV 2).filter_mono Ak] with q hq h2
  have r:∀i∈L R k q,∃a:qY,AE.G q k.1*z R m q i=(a:qL):=by
   intro i w;obtain⟨o,c⟩:=bB.mp w;rw[←c];obtain⟨w,hr⟩:=bB.mp o;obtain⟨a,ha⟩:=(hq.2 i w hr).1;let b:=((d.row R q i).marks.2:qY)^m;refine⟨a*b,?_⟩
   simp only [z,t,Db,←qS,ha,b,ZO]
   push_cast;rfl
  choose! a ha using r;refine⟨∑i∈L R k q,a i,?_⟩;simp only [hd,F,bG,Int.cast_sum];exact bA rfl ha
 filter_upwards [hh,(bV 2).filter_mono Ak] with q hq h2
 refine(Fw (I:=L R k q) ((bR ..).trans ((bR ..).trans hq.1))
  _ (show 0<=(q:qL)^K*(q:qL)^E by positivity) ?_).trans_eq (by rw[yR])
 ·intro i w
  obtain⟨w,hr⟩:=bB.mp (bB.mp w).1;have c:=(hq.2 i w hr).2;unfold z;rw[abs_mul]
  apply fR c.scalar_le _ (abs_nonneg _) (by positivity)
  rw[abs_of_nonneg (by positivity),show E=(K+1)*m from rfl,jY,xG]
  exact_mod_cast jJ c.marks_le.2 m
lemma mark(h:d.Ch js)(j:d.Hs js)(k:d.K5 js) (hb:∃ᶠ n in atTop,Adm (AA.B0 n js)):∀n r,r < n+2->Adm (AA.Bb n js r):=by
 obtain⟨W,hw,hd⟩:=L11 h
 have v:Pg (λn=>AA.B0 n js) (d.support js) W:=by
  intro J a ha t
  filter_upwards [j J a ha t] with m hm
  obtain⟨K,hK⟩:=hm;refine⟨K,?_⟩
  filter_upwards [hK,(bW (range (J+1))).mpr (λi _=>hw i)] with p hp e
  convert hp using 5
  apply bA rfl;intro i hi;simp only [GF,Lm,T,bG,e i hi];rw[bE]
 have c:=J1.LX hb hd v;intro n r hr
 refine(Adm.sum (range (n+1-r+1)) (F:=λR p=>
  Au p r (n+1-r-R)*d.B2 R p ((p:qL)^(n+1-r-R)) ((p:qL)^(-D r))) ?_).congr (Filter.EventuallyEq.symm (k n r hr))
 intro R _
 apply(Adm.sum (d.support js R) (F:=λj p=>W R j p*Ti r (n+1-r-R) j.1 j.2 p)
  (λj hj=>(c R j hj).mul (SD ..))).congr
 filter_upwards [hw R] with p hp
 exact(hp ..).symm
end Du
def HJ:Prop:=∀js:qF,∃d:Du,d.Ch js∧d.K5 js∧d.Hs js
lemma L20(h:HJ):AA.Py:=by intro js;let⟨d,a,c,b⟩:=h js;exact Du.mark a b c
lemma SK(h:HJ)(j:∃ᶠ n in atTop,Adm (Gj n)):∀n,∀v:BM.BJ n,Adm (AA.mass v):=AA.JZ j (L20 h)
end E3
end

-- Cocycles and marked central extensions.
namespace A5
variable{G A:Type*}[qN G][qW A]
structure Pair(g:G≃*G)(a:A ≃+ A) where
 z:G->G->A
 t:G->A
 z_one_left:∀x,z 1 x=0
 z_one_right:∀x,z x 1=0
 cocycle:∀x y w,z x y+z (x*y) w=z y w+z x (y*w)
 t_one:t 1=0
 lift_eq:∀x y,z (g x) (g y)-a (z x y)=t (x*y)-t x-t y
def scalar{k:Type*}[CommRing k](a:kˣ):k ≃+ k:=(LinearEquiv.smulOfUnit (M:=k) a).toAddEquiv
@[simp] lemma EZ{k:Type*}[CommRing k](a:kˣ)(u:k):scalar a u=(a:k)*u:=rfl
abbrev Ai{k:Type*}[CommRing k](g:G≃*G)(a:kˣ):=Pair g (scalar a)
variable{g:G≃*G}{a:A ≃+ A}
namespace Pair
lemma ext{x y:Pair g a}(j:x.z=y.z)(k:x.t=y.t):x=y:=by cases x;cases y;simp_all
@[simp] lemma Q23(c:Pair g a)(x:G):c.z 1 x=0:=c.z_one_left x
@[simp] lemma N23(c:Pair g a)(x:G):c.z x 1=0:=c.z_one_right x
@[simp] lemma D24(c:Pair g a):c.t 1=0:=c.t_one
structure A2(c:Pair g a) where
 base:G
 fiber:A
lemma A2.ext{c:Pair g a}{x y:c.A2}(j:x.base=y.base)(k:x.fiber=y.fiber):x=y:=by cases x;cases y;simp_all
variable(c:Pair g a)
def Gi:c.A2≃G×A:=⟨λp=>(p.base,p.fiber),λp=>⟨p.1,p.2⟩,λ_=>rfl,λ_=>rfl⟩
instance [qI G][qI A]:qI c.A2:=Finite.of_equiv (G×A) c.Gi.symm
lemma Km:qD c.A2=qD G*qD A:=by simp[zG c.Gi]
instance:One c.A2:=⟨⟨1,0⟩⟩
instance:Mul c.A2:=⟨λp q=>⟨p.base*q.base,p.fiber+q.fiber+c.z p.base q.base⟩⟩
instance:Inv c.A2:=⟨λp=>⟨p.base⁻¹,-p.fiber-c.z p.base⁻¹ p.base⟩⟩
variable{c} in
@[simp] lemma LH(p q:c.A2):(p*q).base=p.base*q.base:=rfl
variable{c} in
@[simp] lemma Eh(p q:c.A2):(p*q).fiber=p.fiber+q.fiber+c.z p.base q.base:=rfl
@[simp] lemma L24:(1:c.A2).base=1:=rfl
@[simp] lemma Q18:(1:c.A2).fiber=0:=rfl
instance:qN c.A2 where
 one_mul p:=A2.ext (one_mul p.base) (by simp)
 mul_one p:=A2.ext (mul_one p.base) (by simp)
 inv_mul_cancel p:=A2.ext (inv_mul_cancel p.base)
  (show -p.fiber-c.z p.base⁻¹ p.base+p.fiber+c.z p.base⁻¹ p.base=0 by abel)
 mul_assoc p q r:=A2.ext (qS _ _ _) (by
  simp only [Eh,LH];rw[eq_sub_of_add_eq (c.cocycle _ _ _)];abel)
def proj:c.A2→* G where
 toFun p:=p.base
 map_one':=rfl
 map_mul' _ _:=rfl
def incl:qE A→* c.A2 where
 toFun u:=⟨1,u.toAdd⟩
 map_one':=rfl
 map_mul' u v:=by apply A2.ext<;>simp
@[simp] lemma C24(p:c.A2):c.proj p=p.base:=rfl
@[simp] lemma G24(u:qE A):(c.incl u).base=1:=rfl
@[simp] lemma Z23(u:qE A):(c.incl u).fiber=u.toAdd:=rfl
def seq:GroupExtension (qE A) c.A2 G where
 inl:=c.incl
 rightHom:=c.proj
 inl_injective:=λ_ _ h=>congrArg (λp:c.A2=>uU p.fiber) h
 range_inl_eq_ker_rightHom:=by
  ext p;constructor
  ·rintro⟨u,rfl⟩;rfl
  ·intro h;exact⟨uU p.fiber,A2.ext h.symm rfl⟩
 rightHom_surjective x:=⟨⟨x,0⟩,rfl⟩
lemma central(u:qE A)(p:c.A2):c.incl u*p=p*c.incl u:=by apply A2.ext<;>simp[xC]
def sec(x:G):c.A2:=⟨x,0⟩
@[simp] lemma M24(x:G):(c.sec x).base=x:=rfl
@[simp] lemma H24(x:G):(c.sec x).fiber=0:=rfl
@[simp] lemma V24:c.sec 1=1:=rfl
lemma E8(p:c.A2):c.sec p.base*c.incl (uU p.fiber)=p:=by apply A2.ext<;>simp
def lift:c.A2≃*c.A2 where
 toFun p:=⟨g p.base,a p.fiber+c.t p.base⟩
 invFun p:=⟨g.symm p.base,a.symm (p.fiber-c.t (g.symm p.base))⟩
 left_inv p:=A2.ext (g.symm_apply_apply _) (by dsimp;simp)
 right_inv p:=A2.ext (g.apply_symm_apply _) (by dsimp;simp)
 map_mul' p q:=A2.ext (qT g p.base q.base) (by
  dsimp;rw[vM,vM,sub_eq_iff_eq_add.mp (c.lift_eq p.base q.base)];abel)
@[simp] lemma H18(p:c.A2):(c.lift p).base=g p.base:=rfl
@[simp] lemma PQ(p:c.A2):(c.lift p).fiber=a p.fiber+c.t p.base:=rfl
lemma GO(u:A):c.lift (c.incl (.ofAdd u))=c.incl (.ofAdd (a u)):=by apply A2.ext<;>simp
end Pair
end A5
namespace A5.Pair
variable{G A:Type*}[qN G][qW A]
variable{g:G≃*G}{a:A ≃+ A}
variable(c d:Pair g a)
abbrev Iso:={ e:c.A2≃*d.A2//(∀p,(e p).base=p.base)∧(∀u:qE A,e (c.incl u)=d.incl u)∧(∀p,e (c.lift p)=d.lift (e p)) }
def EC(r:G->A):Prop:=r 1=0∧(∀x y,d.z x y=c.z x y+(r (x*y)-r x-r y))∧(∀x,d.t x=c.t x+(r (g x)-a (r x)))
variable{c d}
def S15(r:G->A)(j:EC c d r):Iso c d:=by
 let e:c.A2≃*d.A2:={
  toFun:=λp=>⟨p.base,p.fiber+r p.base⟩
  invFun:=λp=>⟨p.base,p.fiber-r p.base⟩
  left_inv:=λp=>A2.ext rfl (add_sub_cancel_right p.fiber _)
  right_inv:=λp=>A2.ext rfl (sub_add_cancel p.fiber _)
  map_mul':=λp q=>A2.ext rfl (by dsimp;rw[j.2.1];abel) }
 exact⟨e,λ_=>rfl,λu=>A2.ext rfl (by simp[e,j.1]),
  λp=>A2.ext rfl (by dsimp[e];rw[vM,j.2.2];abel)⟩
def Aq(e:Iso c d)(x:G):A:=(e.1 (c.sec x)).fiber
@[simp] lemma J19(e:Iso c d):Aq e 1=0:=by simp[Aq]
lemma L2(e:Iso c d)(p:c.A2):(e.1 p).fiber=p.fiber+Aq e p.base:=by
 conv_lhs=>rw[←c.E8 p,qT,e.2.2.1]
 simp[Aq,xC]
lemma N5(e:Iso c d):EC c d (Aq e):=by
 refine⟨J19 e,?_,?_⟩
 ·intro x y
  have h:=qC A2.fiber (qT e.1 (c.sec x) (c.sec y));rw[L2] at h;simp[e.2.1,Aq] at h
  rw[eq_sub_of_add_eq ((xC _ _).trans h.symm)];unfold Aq;abel
 ·intro x
  have h:=qC A2.fiber (e.2.2.2 (c.sec x));rw[L2] at h;simp[e.2.1,Aq] at h
  rw[eq_sub_of_add_eq ((xC _ _).trans h.symm)];unfold Aq;abel
def Fx(c d:Pair g a):Iso c d≃{ r:G->A// EC c d r }:=
 ⟨λe=>⟨Aq e,N5 e⟩,λr=>S15 r.1 r.2,
  λe=>qV (kX λp=>A2.ext (e.2.1 p).symm (L2 e p).symm),λ_r=>qV (funext λ_x=>yY _)⟩
end A5.Pair
namespace A5
variable{G A L:Type*}[qN G][qW A][qN L]
lemma P1(S:GroupExtension (qE A) L G) (g:G≃*G) (a:A ≃+ A) (b:L≃*L) (central:∀u v,S.inl u*v=v*S.inl u) (onKernel:∀u:A,b (S.inl (.ofAdd u))=S.inl (.ofAdd (a u)))
  (j:∀v,S.rightHom (b v)=g (S.rightHom v)):∃c:Pair g a,∃e:c.A2≃*L,(∀p,S.rightHom (e p)=p.base) ∧(∀u,e (c.incl u)=S.inl u) ∧(∀p,e (c.lift p)=b (e p)):=by
 let i:A->L:=λu=>S.inl (.ofAdd u)
 let s:G->L:=λx=>S.surjInvRightHom x*(S.surjInvRightHom 1)⁻¹;have s_one:s 1=1:=xD _
 have section_eq(x):S.rightHom (s x)=x:=by simp[s]
 let f:G->A->L:=λx u=>i u*s x
 have f_proj:∀x u,S.rightHom (f x u)=x:=by
  intro x u;rw[qT,S.rightHom_inl,section_eq,zY]
 have f_inj(x):vN (f x):=λu v h=>qC uA (S.inl_injective (mul_right_cancel h))
 have f_surj:∀x v,S.rightHom v=x→ ∃u,f x u=v:=by
  intro x v hv
  have h:v*(s x)⁻¹∈S.inl.range:=by
   rw[S.range_inl_eq_ker_rightHom,zO,qT,jN,
    section_eq,hv,xD]
  obtain⟨u,h⟩:=h;exact⟨u.toAdd,mul_inv_eq_iff_eq_mul.mp h.symm |>.symm⟩
 choose z k using λx y=>f_surj (x*y) (s x*s y) (by simp[section_eq])
 choose t d using λx=>f_surj (g x) (b (s x)) (by rw[j,section_eq])
 have f_zero(x):f x 0=s x:=by simp[f,i]
 have f_mul:∀x y u v,f x u*f y v=f (x*y) (u+v+z x y):=by
  intro x y u v
  specialize k x y
  simp only [f,i,ofAdd_add,qT,qS] at k ⊢
  rw[k,←qS (s x),←central,qS]
 have f_lift(x u):b (f x u)=f (g x) (a u+t x):=by
  specialize d x
  simp only [f,i,ofAdd_add,qT,qS,onKernel] at d ⊢;rw[d]
 let c:Pair g a:=⟨z,t,
  λx=>f_inj (1*x) (by rw[k,f_zero,s_one,zY,zY]),
  λx=>f_inj (x*1) (by rw[k,f_zero,s_one,zT,zT]),by
   intro x y w;have h:=qS (f x 0) (f y 0) (f w 0);simp only [f_mul,yY,jB,qS] at h;exact f_inj _ h,
  f_inj (g 1) (by rw[d,f_zero,s_one,jE,jE,s_one]),by
   intro x y;have h:=qT b (f x 0) (f y 0);simp only [f_mul,f_lift,wU,yY,qT] at h
   rw[eq_sub_of_add_eq ((xC _ _).trans (f_inj _ h))];abel⟩
 let F:c.A2→* L:={
  toFun p:=f p.base p.fiber
  map_one':=(f_zero 1).trans s_one
  map_mul' p q:=(f_mul p.base q.base p.fiber q.fiber).symm }
 have phi(u):F (c.incl u)=S.inl u:=by simp[F,f,i,s_one]
 let e:c.seq.Equiv S:=GroupExtension.Equiv.ofMonoidHom F
  (MonoidHom.ext phi) (MonoidHom.ext λp=>f_proj p.base p.fiber)
 exact⟨c,e.toMulEquiv,λp=>f_proj p.base p.fiber,phi,λp=>(f_lift p.base p.fiber).symm⟩
end A5
namespace A5.Pair
variable{G A:Type*}[qN G][qW A]
variable{g:G≃*G}{a:A ≃+ A}(c:Pair g a)
def Cv(x:G)(n:qF):A:=∑i∈TC n,c.z (x^i) x
lemma Li(x:G)(u:A)(n:qF):(⟨x,u⟩:c.A2)^n=⟨x^n,n•u+c.Cv x n⟩:=by
 induction n with
 | zero=>simp[Cv];rfl
 | succ n ih=>
  rw[vI,ih,vI,succ_nsmul];apply A2.ext
  ·rfl
  ·simp[ Cv,Finset.sum_range_succ];abel
lemma G8(x:G)(u:A):(∀p:c.A2,(⟨x,u⟩:c.A2)*p=p*⟨x,u⟩) ↔(∀y,x*y=y*x)∧(∀y,c.z x y=c.z y x):=by
 refine⟨λh=>⟨λy=>qC A2.base (h (c.sec y)),λy=>?_⟩,?_⟩
 ·simpa using qC A2.fiber (h (c.sec y))
 ·rintro⟨b,d⟩ p
  exact A2.ext (b _) (by simp[d p.base,xC])
variable{k:Type*}[vE k]{b:kˣ}
lemma MF(d:Ai g b)(x:G)(u:k)(n:qF) (j:g x=x^n):d.lift ⟨x,u⟩=(⟨x,u⟩:d.A2)^n ↔((b:k)-(n:k))*u=d.Cv x n-d.t x:=by
 rw[Li];change (Pair.A2.mk (g x) ((b:k)*u+d.t x):d.A2)=_↔_
 simp only [A2.mk.injEq,j,true_and,fP];constructor<;>intro h<;>linear_combination h
lemma S3(d:Ai g b)(x:G)(n:qF)(j:g x=x^n)(c:(b:k)≠(n:k)):∃! u:k,d.lift ⟨x,u⟩=(⟨x,u⟩:d.A2)^n:=by simp_rw[MF d x _ n j];exact(Equiv.mulLeft₀ _ (sub_ne_zero.mpr c)).bijective.existsUnique _
end A5.Pair
namespace A5
open LinearMap Module
section
variable(k G:Type*)[vE k][qN G]
def Bv:qG k (G->k):=vG (LinearMap.proj 1)
def Q20:qG k (G->G->k) where
 carrier:={z | (∀x,z 1 x=0)∧(∀x,z x 1=0) ∧
  ∀x y w,z x y+z (x*y) w=z y w+z x (y*w)}
 zero_mem':=⟨λ_=>rfl,λ_=>rfl,λ_ _ _=>rfl⟩
 add_mem':=by
  rintro z z' ⟨d,a,c⟩ ⟨g,e,f⟩
  simp[d,g,a,e]
  intro x y w;rw[add_add_add_comm,c,f,add_add_add_comm]
 smul_mem':=by
  rintro b z ⟨d,a,c⟩
  simp[←mul_add,d,a,c]
abbrev N:= ↥(Bv k G)
abbrev Z:= ↥(Q20 k G)
def Ac:N k G→ₗ[k] Z k G where
 toFun r:=⟨λx y=>r.1 (x*y)-r.1 x-r.1 y,by
  have h:r.1 1=0:=r.2
  refine⟨λx=>by simp[h],λx=>by simp[h],?_⟩
  intro x y w;dsimp only;rw[qS]
  abel⟩
 map_add' r s:=by
  ext;simp;abel
 map_smul' b r:=by ext;simp[WF]
abbrev E:=Z k G⧸vQ (Ac k G)
variable{k G}(g:G≃*G)(b:kˣ)
section
variable(k:Type*)[vE k]{G Q:Type*}[qN G][qN Q](π:G→*Q)
def B4:N k Q→ₗ[k] N k G where
 toFun r:=⟨λx=>r.1 (π x),by
  change r.1 (π 1)=0;rw[jE];exact r.2⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def BN:Z k Q→ₗ[k] Z k G where
 toFun z:=⟨λx y=>z.1 (π x) (π y),by
  refine⟨?_,?_,?_⟩<;>simp[z.2.1,z.2.2.1,z.2.2.2]⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
@[simp] lemma W10(z:Z k Q)(x y:G):(BN k π z).val x y=z.1 (π x) (π y):=rfl
lemma Fs(r:N k Q):BN k π (Ac k Q r)=Ac k G (B4 k π r):=by
 ext;simp[Ac,B4]
def DP:E k Q→ₗ[k] E k G:=(vQ (Ac k Q)).mapQ _ (BN k π) <| by rintro _ ⟨r,rfl⟩;exact⟨B4 k π r,(Fs k π r).symm⟩
end
def J6:Z k G→ₗ[k] Z k G:=BN k g.toMonoidHom
def Gc:N k G→ₗ[k] N k G:=
 B4 k g.toMonoidHom-(b:k)•uS
def DM:Z k G→ₗ[k] Z k G:=J6 g-(b:k)•uS
lemma D12(r:N k G):DM g b (Ac k G r)=Ac k G (Gc g b r):=by
 simp[DM,Gc,J6,Fs]
def pull(k:Type*)[vE k](g:G≃*G):E k G→ₗ[k] E k G:=DP k g.toMonoidHom
def AR:(Z k G×N k G)→ₗ[k] Z k G:=(DM g b).coprod (-(Ac k G))
def AS:= ↥(vG (AR g b))
instance:qW (AS g b):=by unfold AS;infer_instance
instance:qZ k (AS g b):=by unfold AS;infer_instance
instance [qI G]:Module.Finite k (AS g b):=by unfold AS;infer_instance
lemma E5(v:Z k G×N k G):v∈vG (AR g b)↔DM g b v.1=Ac k G v.2:=by change DM g b v.1+ -(Ac k G v.2)=0↔_;rw[←fQ,jI]
def CL:AS g b≃Ai g b where
 toFun v:=⟨_,_,v.1.1.2.1,v.1.1.2.2.1,v.1.1.2.2.2,v.1.2.2,
  λx y=>zB (zB (qC jD ((E5 g b v.1).mp v.2)) x) y⟩
 invFun c:=⟨(⟨c.z,c.z_one_left,c.z_one_right,c.cocycle⟩,⟨c.t,c.t_one⟩),
  (E5 g b _).mpr (qV (funext λx=>funext λy=>c.lift_eq x y))⟩
 left_inv _:=rfl
 right_inv _:=rfl
def AM:N k G→ₗ[k] AS g b:=((Ac k G).prod (Gc g b)).codRestrict _ (λr=> (E5 g b _).mpr (D12 g b r))
abbrev H:=AS g b⧸vQ (AM g b)
lemma Fu(r:N k G):r∈vG (AM g b)↔(∀x y,r.1 (x*y)=r.1 x+r.1 y)∧(∀x,r.1 (g x)=(b:k)*r.1 x):=by
 rw[vP];refine kF.trans (Prod.ext_iff.trans ((and_congr kF kF).trans ?_));change (λx y=>r.1 (x*y)-r.1 x-r.1 y)=(λ_ _=>0)∧
  (λx=>r.1 (g x)-(b:k)*r.1 x)=(λ_=>0)↔_;simp only[funext_iff,sub_eq_iff_eq_add,xC,yY]
lemma D8[qI G]:vZ k (H g b)=vZ k (vG (pull k g-(b:k)•uS)) +vZ k (vG (AM g b)):=by
 let f:=pull k g-(b:k)•uS;let Q:=(vQ (Ac k G)).mkQ;let R:=(vQ f).mkQ;have j:= (vQ (Ac k G)).mkQ_surjective
 have h:vG (R.comp Q)=vQ (AR g b):=by
  have d:Q.comp (DM g b)=f.comp Q:=rfl
  rw[ker_comp,show vG R=vQ f from Submodule.ker_mkQ _,
   ←range_comp_of_range_eq_top f (range_eq_top.mpr j),
   ←d,range_comp,Submodule.comap_map_eq,Submodule.ker_mkQ,
   AR,range_coprod,range_neg]
 have e:=(R.comp Q).finrank_range_add_finrank_ker;rw[range_eq_top.mpr (show vA (R.comp Q) from (vQ f).mkQ_surjective.comp j),finrank_top,h] at e
 have v:=f.finrank_range_add_finrank_ker;have o:=(vQ f).finrank_quotient_add_finrank;have i:=(AR g b).finrank_range_add_finrank_ker
 rw[Module.finrank_prod] at i;have m:=(AM g b).finrank_range_add_finrank_ker;have n:=(vQ (AM g b)).finrank_quotient_add_finrank
 change _+vZ k (AS g b)=_ at i;change vZ k (H g b)+_=vZ k (AS g b) at n;change _=vZ k (vG f)+_;omega
end
end A5
namespace A5
section
variable{k G:Type*}[vE k][qN G]{g:G≃*G}{b:kˣ}
def B5(c:Ai g b):H g b:=(vQ (AM g b)).mkQ ((CL g b).symm c)
lemma KU(c d:Ai g b)(r:N k G):AM g b r=(CL g b).symm d-(CL g b).symm c ↔Pair.EC c d r.1:=by
 erw[eq_sub_iff_add_eq,xC,ZT,kF,Prod.ext_iff,kF,kF]
 have h:r.1 1=0:=r.2
 simp only [Pair.EC,h,true_and,funext_iff];rfl
lemma F9(c d:Ai g b):B5 d=B5 c↔zS (Pair.Iso c d):=by
 erw[Submodule.Quotient.eq,(Pair.Fx c d).nonempty_congr];constructor
 ·rintro⟨r,j⟩;exact⟨⟨r.1,(KU c d r).mp j⟩⟩
 ·rintro⟨⟨r,j⟩⟩;exact⟨⟨r,j.1⟩,(KU c d ⟨r,j.1⟩).mpr j⟩
lemma EQ(g:G≃*G)(b:kˣ):vA (B5 (g:=g) (b:=b)):=by
 exact ((vQ (AM g b)).mkQ_surjective).comp (CL g b).symm.surjective
def P13(c:Ai g b):Pair.Iso c c ≃ ↥(vG (AM g b)):=by
 have h (r:N k G):r∈vG (AM g b)↔ Pair.EC c c r.1:=by rw[vP,←KU c c r,yX]
 exact(Pair.Fx c c).trans ⟨λr=>⟨⟨r.1,r.2.1⟩,(h ⟨r.1,r.2.1⟩).mpr r.2⟩,
  λr=>⟨r.1.val,(h r.1).mp r.2⟩,λ_=>rfl,λ_=>rfl⟩
end
end A5
namespace A5
section
open Module
variable{G:Type*}[qN G](p:qF)[Qp p](g:qJ G)(a b:(qB p)ˣ)
def MB:↥(vG (AM g a))≃{χ:G->qB p// Top.B8 p g a χ} where
 toFun r:=⟨_,(Fu g a _).mp r.2 |>.1,(Fu g a _).mp r.2 |>.2⟩
 invFun χ:=⟨⟨χ.1,χ.2.one⟩,(Fu g a _).mpr ⟨χ.2.mul,χ.2.scalar⟩⟩
 left_inv _:=rfl
 right_inv _:=rfl
lemma CH[qI G]:vZ (qB p) (vG (AM g a))=Top.e p g a:=by let h:=zG (MB p g a);rw[Top.Hi,jK (K:=qB p),vX] at h;exact kE (qU:p.Prime).one_lt h
lemma C11(c:Ai g a)(x:G)(k:x∈Top.Z p g b)(u:qB p):(⟨x,u⟩:c.A2)∈Top.Z p c.lift b ↔(∀y,c.z x y=c.z y x)∧c.Cv x p=0 ∧((a:qB p)-(b:qB p))*u=c.Cv x (b:qB p).val-c.t x:=by
 obtain⟨d,f,e⟩:=(Top.Aa p g b).mp k
 have j:p•u=0:=by rw[fP,kC,xE]
 rw[Top.Aa,Pair.MF c x u _ e,vR,Pair.Li,f,j,yY,qQ]
 simp_rw[eq_comm (a:=_ * _) (b:= (⟨x,u⟩:c.A2)*_)]
 rw[c.G8,and_iff_right (show ∀y,x*y=y*x from λy=>(qQ.mp d y).symm)]
 change _ ∧ (Pair.A2.mk 1 (c.Cv x p):c.A2)=⟨1,0⟩ ∧ _ ↔ _
 simp
end
end A5
namespace A5
section
variable{G A B:Type*}[qN G][qW A][qW B]{g:G≃*G}{a:A ≃+ A}{b:B ≃+ B}
def Pair.Hl(c:Pair g a)(l:A→+ B)(j:∀u,l (a u)=b (l u)):Pair g b where
 z x y:=l (c.z x y)
 t x:=l (c.t x)
 z_one_left x:=by simp
 z_one_right x:=by simp
 t_one:=by simp
 cocycle x y w:=by rw[←vM,←vM,c.cocycle]
 lift_eq x y:=by rw[←j,←map_sub,c.lift_eq,map_sub,map_sub]
lemma J10{k:Type*}[vE k]{w:kˣ}(d:Ai g w):B5 d=0 ↔ ∃r:G->k,r 1=0 ∧(∀x y,d.z x y=r (x*y)-r x-r y) ∧(∀x,d.t x=r (g x)-(w:k)*r x):=by
 let c:=CL g w 0;rw[show(0:H g w)=B5 c from rfl,F9,(Pair.Fx c d).nonempty_congr];simp[Pair.EC,show ∀x y,c.z x y=0 from λ_ _=>rfl,show ∀x,c.t x=0 from λ_=>rfl]
variable(p:qF)[Qp p](c:Pair g a)(w:(qB p)ˣ)
lemma P2(l:A→+ qB p)(j:∀u,l (a u)=scalar w (l u)):(∃χ:c.A2->qB p,Top.B8 p c.lift w χ ∧∀u:A,χ (c.incl (.ofAdd u))=l u)↔ B5 (c.Hl l j)=0:=by
 rw[J10];constructor
 ·rintro⟨χ,hχ,he⟩
  have hf(v:c.A2):χ v=χ (c.sec v.base)+l v.fiber:=by
   have h:=hχ.mul (c.sec v.base) (c.incl (.ofAdd v.fiber));rwa[c.E8,he] at h
  refine⟨λx=> -χ (c.sec x),by simp[hχ.one],?_,?_⟩
  ·intro x y
   have h:=hχ.mul (c.sec x) (c.sec y);rw[hf (c.sec x*c.sec y)] at h;simp at h
   dsimp[Pair.Hl];linear_combination h
  ·intro x
   have h:=hχ.scalar (c.sec x);rw[hf (c.lift (c.sec x))] at h;simp at h
   dsimp[Pair.Hl];rw[mul_neg];linear_combination h
 ·rintro⟨r,hr,hz,ht⟩
  dsimp[Pair.Hl] at hz ht;refine⟨λv=>l v.fiber-r v.base,⟨?_,?_⟩,?_⟩
  all_goals intros;simp[j,hz,ht,hr,WF]<;>abel
lemma F14:c.proj.ker<=Top.D p c.lift ↔∀(b:(qB p)ˣ) (l:A→+ qB p) (k:∀u,l (a u)=scalar b (l u)),B5 (c.Hl l k)=0->l=0:=by
 constructor
 ·intro i b l k h
  obtain⟨χ,d,e⟩:=(P2 p c b l k).mpr h;ext u;rw[←e]
  exact d.Df (Top.Cm p c.lift b
   (i (show c.incl (.ofAdd u)∈c.proj.ker from rfl)))
 ·intro h v hv
  apply(Top.CY p c.lift).mpr;intro b;apply(Top.Da p c.lift b).mpr;intro χ d
  let l:A→+ qB p:={
   toFun u:=χ (c.incl (.ofAdd u))
   map_zero':=d.one
   map_add' x y:=by rw[ofAdd_add,qT,d.mul] }
  have k(u:A):l (a u)=scalar b (l u):=(qC χ (c.GO u).symm).trans (d.scalar _)
  have f:=h b l k ((P2 p c b l k).mp ⟨χ,d,λ_=>rfl⟩)
  have e:χ v=l v.fiber:=qC χ (Pair.A2.ext hv rfl)
  rw[e,f];rfl
end
end A5
section
section
open Filter Polynomial OMA.S_higman_porc_conjecture
def GP(p:qF):qL:=qD {z:qB p// z^3=2}
lemma Jb{p:qF}(j:p.Prime):GP p≠0↔∃z:qB p,z^3=2:=by let:NeZero p:=⟨j.ne_zero⟩;unfold GP;rw[Nat.cast_ne_zero,←Nat.pos_iff_ne_zero,Nat.card_pos_iff];simp[nonempty_subtype];exact λ_ _=>inferInstance
lemma Z15{f:qF->qL}(zeros:∀M:qF,0<M->∀N:qF,∃p≥N,TF p∧p≡1 [MOD M]∧f p=0)(others:∀M:qF,0<M->∀N:qF,∃p≥N,TF p∧p≡1 [MOD M]∧f p≠0):¬Adm f:=by
 rintro⟨P,Q,t,y⟩;by_cases h:P=0
 ·let⟨M,q,B,j⟩:=Bn.mp y;let⟨p,u,pp,w,v⟩:=others M q B;exact v (by simp[j p u pp w,h])
 let⟨M,q,B,j⟩:=Bn.mp (y.and ((Cr h).and (Cr t)));let⟨p,u,pp,w,v⟩:=zeros M q B;let⟨j,k,o⟩:=j p u pp w;exact div_ne_zero k o (j.symm.trans v)

end
end
section

-- Cubic residues and splitting fields.
namespace PD
lemma Sy(q:qL):q^3≠2:=by
 intro h
 let j:padicValRat 2 2=1:=by simpa using padicValRat.self (p:=2) (by decide)
 let k:=qC (padicValRat 2) h;norm_num at k;omega
variable{L:Type}[vE L][jQ L][wK qL L]
lemma G12{α:L}(j:α^3=2):∃k:Gal(L/qL),k α≠α:=by
 by_contra! a;let⟨q,b⟩:=(IsGalois.mem_range_algebraMap_iff_fixed α).mpr a;apply Sy q;apply(algebraMap qL L).injective;rw[zD,b,j,map_ofNat]
end PD
open IntermediateField in
lemma MT(M:qF)(j:0 < M) :∃ (L:Type) (_:vE L) (_:jQ L) (_:wK qL L) (ζ α:L) (σ:Gal(L/qL)),fU ζ (3*M) ∧ α^3 = 2 ∧ σ ζ = ζ ∧ σ α≠ α ∧∀ τ:Gal(L/qL),τ ζ = ζ → τ α = α → τ = 1 := by
  have k:0 <3*M := by omega
  have:NeZero (3*M) :=⟨k.ne'⟩;obtain⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (3*M);let x := (2:ℝ)^((3:ℝ)⁻¹)
  have b:x^3 = 2 := Real.rpow_inv_natCast_pow (n := 3) (by norm_num) (by decide)
  have d:(x:ℂ)^3 = 2 := by exact_mod_cast b
  have g:IsIntegral qL (x:ℂ):=IsIntegral.of_pow (n:=3) (by decide) (by rw[d];simpa using isIntegral_natCast (R:=qL) (B:=ℂ) 2)
  have e:IsIntegral qL z := (hz.isIntegral k).tower_top;let L := adjoin qL ({z,(x:ℂ)}:Set ℂ);have:xZ qL L := finiteDimensional_adjoin_pair e g
  let ζ:L :=⟨z,subset_adjoin qL _ (by simp)⟩
  let r:L :=⟨x,subset_adjoin qL _ (by simp)⟩
  have v:fU ζ (3*M) :=
    IsPrimitiveRoot.of_map_of_injective (f := L.val) hz L.val.injective
  have o:r^3 = 2 := by
    apply L.val.injective;rwa[zD,map_ofNat]
  have:Normal qL L := by
    refine{ splits' :=λy => ?_ };erw[IntermediateField.minpoly_eq (S:=L) y];refine splits_of_mem_adjoin qL ℂ (S:={z,(x:ℂ)}) ?_ y.2;intro w hw
    simp at hw;rcases hw with hw|hw<;>subst w
    · refine⟨e,(Polynomial.X_pow_sub_one_splits v).of_dvd ?_ ?_⟩
      · simpa using Polynomial.X_pow_sub_C_ne_zero k (1:L)
      have h := Polynomial.map_dvd (algebraMap qL L)
        (minpoly.dvd qL z (p:=Polynomial.X^(3*M)-1) (by simp[hz.pow_eq_one]))
      erw[Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one] at h;exact h
    · refine⟨g,(X_pow_sub_C_splits_of_isPrimitiveRoot (v.pow k (ZR 3 M)) o).of_dvd
       (Polynomial.X_pow_sub_C_ne_zero (by decide) _) ?_⟩
      have h := Polynomial.map_dvd (algebraMap qL L)
        (minpoly.dvd qL (x:ℂ) (p:=Polynomial.X^3-Polynomial.C 2) (by simp[d]))
      erw[Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_ofNat] at h;exact h
  have:jQ L := NumberField.of_module_finite qL L;have:wK qL L :=⟨⟩;obtain⟨ρ,hρ⟩ := PD.G12 o;let c := (Complex.conjAe.restrictScalars qL).restrictNormal L
  have hc(y:L):(c y).val = (starRingEnd ℂ) y.val :=
    (Complex.conjAe.restrictScalars qL).restrictNormal_commutes L y
  have m:c r = r := qV ((hc r).trans (Complex.conj_ofReal _))
  refine⟨L,inferInstance,inferInstance,inferInstance,ζ,r,(ρ.trans c).trans (c.trans ρ).symm,v,o,?_,?_,?_⟩
  · rw[AlgEquiv.trans_apply,AlgEquiv.symm_apply_eq,AlgEquiv.trans_apply,AlgEquiv.trans_apply]
    rw[←v.autToPow_spec qL ρ,←v.autToPow_spec qL c,zD,zD,
      ←v.autToPow_spec qL ρ,←v.autToPow_spec qL c,←jY,←jY,ZR]
  · rw[AlgEquiv.trans_apply,Ne,AlgEquiv.symm_apply_eq,AlgEquiv.trans_apply,
      AlgEquiv.trans_apply,m]
    intro s;have t := Complex.conj_eq_iff_re.mp ((hc _).symm.trans (qC (λy:L => y.val) s));apply hρ;apply qV;change (ρ r).val = (x:ℂ);rw[←t]
    apply qC Complex.ofReal
    apply(Odd.pow_inj (by decide:Odd 3)).mp
    apply Complex.ofReal_injective;rw[Complex.ofReal_pow,t,b,Complex.ofReal_ofNat];change (L.val (ρ r))^3 = _;rw[←zD,←zD,o,map_ofNat,map_ofNat]
  · intro τ ht hu
    apply AlgEquiv.coe_toAlgHom_injective;apply adjoin_algHom_ext qL
    intro y hy;simp at hy;rcases hy with rfl|rfl;exact ht;exact hu
end
section
open NumberField
open scoped Pointwise
lemma Lw{p:qF}(j:3 < p) (F:Type*) [vE F][CharP F p]:(2:F)≠0:=by
 simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two (by omega:p≠2)
lemma RH{p:qF}[Qp p](j:3 < p) (k:p≡1 [MOD 3]) {F:Type*} [vE F][CharP F p] (x:F) (b:x^3=2):(∃z:qB p,z^3=2)↔ x^p=x:=by
 let f:=ZMod.castHom dvd_rfl F;constructor
 ·rintro⟨z,hz⟩
  have c:z≠0:=by rintro rfl;apply Lw j (qB p);simpa using hz.symm
  obtain⟨m,hm⟩:=(Nat.modEq_iff_dvd' (by omega:1<=p)).mp k.symm
  have g:(2:qB p)^m=1:=by
   rw[←hz,←jY,←hm];exact WY c
  have e:(2:F)^m=1:=by simpa only [zD,map_ofNat,jE] using qC f g
  rw[←zW (by omega:1<=p),vI,hm,jY,b,e,zY]
 ·intro d
  have o:=(Subfield.mem_bot_iff_pow_eq_self F p).mpr d;rw[←ZMod.fieldRange_castHom_eq_bot p] at o;obtain⟨z,hz⟩:∃z,f z=x:=o;refine⟨z,f.injective ?_⟩
  rw[zD,hz,b,map_ofNat]
lemma RI{p:qF}(j:3 < p) {R:Type*} [CommRing R][IsDomain R] {F:Type*} [vE F][CharP F p] (f:R→+* F) (x y:R) (k:x^3=2) (b:y^3=2) (c:f x=f y):x=y:=by
 have d:(x-y)*(x^2+x*y+y^2)=0:=by linear_combination k-b
 rcases mul_eq_zero.mp d with e|e
 ·exact gE.mp e
 have g:(3:F)≠0:=by simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_three (by omega:p≠3)
 have h:=qC f e;have l:=qC f b;simp[c] at h l
 rw[map_ofNat] at l;exfalso;apply gA g (Lw j F)
 linear_combination f y*h-3*l
lemma Pl{L:Type*}[vE L][jQ L]{p:qF}(P:zR (𝓞 L))[P.LiesOver (yE {(p:𝓞 qL)})]:qD (𝓞 qL⧸P.under (𝓞 qL))=p:=by
 rw[←Submodule.cardQuot_apply,←Ideal.absNorm_apply,←Ideal.over_def P (yE {(p:𝓞 qL)}),
  Ideal.absNorm_span_natCast,TK.rank,Module.finrank_self,ZW]
lemma Lx{L:Type*}[vE L][jQ L][wK qL L] (α:L) (j:α^3=2) (σ:Gal(L/qL)) (p:qF) [Qp p] (k:3 < p) (c:p≡1 [MOD 3]) (P:zR (𝓞 L)) [P.IsPrime][P.LiesOver (yE {(p:𝓞 qL)})] (d:IsArithFrobAt (𝓞 qL) σ P):
  (∃z:qB p,z^3=2)↔σ α=α:=by
 have g:(p:𝓞 L)∈P:=by
  simpa only [map_natCast] using
   (Ideal.mem_of_liesOver P (yE {(p:𝓞 qL)}) (p:𝓞 qL)).mp
    (Ideal.mem_span_singleton_self _)
 have e:P≠ ⊥ :=by rintro rfl;simpa using (show p≠0 from by omega) (by simpa using g)
 have:P.IsMaximal:=(inferInstance:P.IsPrime).isMaximal e;let:vE (𝓞 L⧸P):=Ideal.Quotient.field P;let f:=Ideal.Quotient.mk P
 have:CharP (𝓞 L⧸P) p:=by
  apply(CharP.charP_iff_prime_eq_zero (qU:p.Prime)).mpr;exact Ideal.Quotient.eq_zero_iff_mem.mpr g
 have v:IsIntegral qY α:=IsIntegral.of_pow (n:=3) (by decide) (by rw[j];simpa using isIntegral_natCast (R:=qY) (B:=L) 2)
 let a:𝓞 L:=⟨α,v⟩;let b:𝓞 L:=σ•a
 have o:a^3=2:=by
  apply TK.ext;change algebraMap (𝓞 L) L (a^3)=algebraMap (𝓞 L) L 2;rwa[zD,map_ofNat]
 have hb:b^3=2:=by
  change (MulSemiringAction.toAlgHom (𝓞 qL) (𝓞 L) σ a)^3=2;rw[←zD,o,map_ofNat]
 have i:f b=f a^p:=by
  have h:=d.mk_apply a;rwa[Pl (p:=p) P] at h
 have m:f a^3=2:=by rw[←zD,o,map_ofNat]
 rw[RH k c (f a) m,←i];change f b=f a↔(b:L)=(a:L);rw[TK.eq_iff];exact⟨RI k f b a hb o,qC f⟩
end
section

-- Splitting densities. This part adapts the AINTLIB arguments credited above.
namespace Kf
open Filter Topology NumberField
variable(L:Type)[vE L][jQ L]
abbrev PI:={I:zR (𝓞 L) // I.IsPrime∧I≠⊥}
def Z (s:ℝ):=(dedekindZeta L s).re
lemma pole:Tendsto (λs:ℝ↦(s-1)*Z L s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue L)):=by
 refine((Complex.continuous_re.tendsto _).comp
  (tendsto_sub_one_mul_dedekindZeta_nhdsGT L)).congr λs ↦ ?_;rw[xF,show((s:ℂ)-1)=((s-1:ℝ):ℂ) by simp,Complex.re_ofReal_mul]
 rfl
lemma zsum{s:ℝ}(j:1 < s)(k:0 < Z L s):
  HasSum (λI:zR (𝓞 L)↦(yW I:ℝ)^(-s)) (Z L s):=by
 classical
 let f (I:zR (𝓞 L)):=(yW I:ℝ)^(-s)
 let e:=kQ (yW (S:=𝓞 L))
 have (n:qF):qI {I:zR (𝓞 L) // yW I=n}:=
  (Ideal.finite_setOfPred_absNorm_eq (S:=𝓞 L) n).to_subtype
 let g (n:qF):=∑' I:{I:zR (𝓞 L) // yW I=n},f I.1
 have a:(∑' n,g n)=Z L s:=by
  suffices (↑(∑' n,g n):ℂ)=dedekindZeta L s by
   rw[Z,←this,Complex.ofReal_re]
  rw[Complex.ofReal_tsum]
  refine tsum_congr λn ↦ ?_
  simp only [g,f,show ∀I:{I:zR (𝓞 L) // yW I=n},yW I.1=n from λI=>I.2,tsum_const,fP,LSeries.term]
  split_ifs with h
  ·subst n
   simp[Real.zero_rpow (show -s≠0 by linarith)]
  ·push_cast [Complex.ofReal_cpow (show(0:ℝ)<=n by positivity)]
   rw[Complex.cpow_neg,WD]
 have sm:Summable g:=by
  by_contra h
  exact k.ne' (a.symm.trans (tsum_eq_zero_of_not_summable h))
 have h:Summable (λI↦f (e I)):=
  (summable_sigma_of_nonneg (λ_↦by unfold f;positivity)).mpr
   ⟨λ_↦Summable.of_finite,sm⟩
 have b:(∑' n,g n)= ∑' I,f I:=h.tsum_sigma.symm.trans (e.tsum_eq f)
 rw[←a,b]
 exact((e.summable_iff (f:=f)).mp h).hasSum
def W (n:qF)(s:ℝ):= -Real.log (1-(n:ℝ)^(-s))
lemma n1(I:PI L):1<(yW I.1:ℝ):=by
 exact_mod_cast (Nat.two_le_iff _).2
  ⟨mt Ideal.absNorm_eq_zero_iff.mp I.2.2,mt Ideal.absNorm_eq_one_iff.mp I.2.1.ne_top⟩
lemma Gs{s t:ℝ}(j:0<s)(k:s<=t)(I:PI L):0<=W (yW I.1) t∧W (yW I.1) t<=W (yW I.1) s:=by
 let h:=n1 L I;let b:=sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg h (neg_neg_of_pos j));let a:=sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le h.le (neg_le_neg k)) 1
 exact⟨neg_nonneg.mpr (Real.log_nonpos (b.le.trans a)
  (sub_le_self _ (by positivity))),neg_le_neg (Real.log_le_log b a)⟩
lemma R1{s:ℝ}(v:1 < s)(u:0 < Z L s):
  HasSum (λI:PI L↦W (yW I.1) s) (Real.log (Z L s)):=by
 classical
 let d (I:zR (𝓞 L)):=(yW I:ℝ)^(-s)
 let ok(S:qH (PI L)) (I:zR (𝓞 L)):=∀P∈S,¬P.1∣I
 let F (S:qH (PI L)) (I:zR (𝓞 L)):=if ok S I then d I else 0
 have b:HasSum d (Z L s):=zsum L v u
 have bd(S:qH (PI L)) (I:zR (𝓞 L)):‖F S I‖ ≤ ‖d I‖ :=by
  unfold F
  split<;>simp
 have sm(S):Summable (F S):=b.summable.norm.of_norm_bounded (bd S)
 have g (S:qH (PI L)): ∑' I,F S I=(∏P∈S,(1-d P.1))*Z L s:=by
  induction S using yK with
  | empty=>simpa[F,ok] using b.tsum_eq
  | @insert p S u ih=>
   let m:=λI:zR (𝓞 L)↦p.1*I
   have i:vN m:=λ_ _↦mul_left_cancel₀ p.2.2
   have k:Function.support (λI↦F S I-F (insert p S) I)⊆zJ m:=by
    intro I h
    by_contra q
    have c:¬p.1∣I:=λ⟨x,t⟩↦q ⟨x,t.symm⟩
    exact h (by simp only [F,ok,cI,c,not_false_eq_true,true_and,yX])
   have f:(∑' I,F S I)-(∑' I,F (insert p S) I)=d p.1 * ∑' I,F S I:=by
    rw[← (sm S).tsum_sub (sm _),←i.tsum_eq k,←tsum_mul_left]
    refine tsum_congr λI ↦ ?_
    have a:ok S (m I)↔ok S I:=by
     unfold ok;refine forall_congr' λQ=>forall_congr' λz=> ?_
     have e:¬Q.1∣p.1:=λh=>u ((qV ((p.2.1.isMaximal p.2.2).eq_of_le Q.2.1.ne_top
      (Ideal.dvd_iff_le.mp h)):p=Q).symm ▸ z)
     simp[m,(Ideal.prime_of_isPrime Q.2.2 Q.2.1).dvd_mul,e]
    have c: ¬ok (insert p S) (m I):=
     λh↦h p (ZN _ _) (dvd_mul_right _ _)
    simp[F,c,a,mul_ite,show d (m I)=d p.1*d I by
     unfold m d;rw[qT,vF,Real.mul_rpow (by positivity) (by positivity)]]
   rw[Finset.prod_insert u,qS,←ih]
   linear_combination -f
 have r:Tendsto (λS ↦ ∑' I,F S I) atTop (𝓝 (1:ℝ)):=by
  have n: ∑' I:zR (𝓞 L),(if I= ⊤ then (1:ℝ) else 0)=1:=by simp
  rw[←n]
  refine tendsto_tsum_of_dominated_convergence b.summable.norm ?_ (Eventually.of_forall bd)
  intro I
  refine tendsto_const_nhds.congr' ?_
  by_cases a:I= ⊤
  ·subst I
   exact Eventually.of_forall λS↦by
    have h:ok S ⊤ :=λP _ hd↦P.2.1.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hd))
    simp[F,h,d]
  by_cases o:I= ⊥
  ·subst I
   exact Eventually.of_forall λS↦by simp[F,d,Real.zero_rpow (show -s≠0 by linarith)]
  obtain⟨P,u,e⟩:=Ideal.exists_le_maximal I a
  let p:PI L:=⟨P,u.isPrime,ne_bot_of_le_ne_bot o e⟩
  filter_upwards [bV ({p}:qH (PI L))] with S hS
  have h: ¬ok S I:=λh↦h p (hS (Finset.mem_singleton_self _)) (Ideal.dvd_iff_le.mpr e)
  simp[a,F,h]
 have l (p:PI L):0 <1-d p.1:=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (n1 L p) (by linarith))
 have h:=(r.div_const (Z L s)).log (by positivity)
 rw[ZU,Real.log_inv] at h
 simpa only [HasSum,g,mul_div_cancel_right₀ _ u.ne',Real.log_prod (λp _↦(l p).ne'),W,Finset.sum_neg_distrib,neg_neg,d] using! h.neg
lemma JK:∀ᶠ s:ℝ in 𝓝[>] 1,1<s∧0<Z L s:=by
 filter_upwards [self_mem_nhdsWithin,(pole L).eventually
  (lt_mem_nhds (dedekindZeta_residue_pos L))] with s a h
 exact⟨a,pos_of_mul_pos_right h (fY.mpr (le_of_lt a))⟩
def D (s:ℝ):=Real.log (1/(s-1))
lemma dtop:Tendsto D (𝓝[>] 1) atTop:=by
 refine Real.tendsto_log_atTop.comp ?_
 simpa[ZU] using! (show Tendsto (λs:ℝ↦s-1) (𝓝[>] 1) (𝓝[>] 0) by simp[Tendsto]).inv_tendsto_nhdsGT_zero
lemma logr:Tendsto (λs=>Real.log (Z L s)/D s) (𝓝[>] 1) (𝓝 1):=by
 let h:=((pole L).log (dedekindZeta_residue_pos L).ne').div_atTop dtop;let j:=h.add_const 1;rw[yY] at j;refine j.congr' ?_;filter_upwards [JK L,dtop.eventually_gt_atTop 0] with s k o
 simp[Real.log_mul (sub_pos.mpr k.1).ne' k.2.ne'];rw[div_add_one o.ne'];simp[D,ZU,Real.log_inv,xC]
end Kf
end
/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
section
open NumberField
open scoped Pointwise
end
section
section
open Kf NumberField Filter Topology
open Set (univ mem_univ)
def EF(K L:Type)[vE K][jQ K][vE L][jQ L][Algebra K L][wK K L]:Set (zR (𝓞 K)):={I|I.IsPrime∧I≠⊥ ∧I.inertiaDegIn (𝓞 L)=1}
variable(L:Type)[vE L][jQ L][wK qL L]
lemma GZ(s:ℝ)(j:1<s)(k:0<Z L s):∃f:PI qL->ℝ,HasSum f (Real.log (Z L s))∧∀I:PI qL,∃n:qF,n<=vZ qL L∧(I.1∈EF qL L->I.1.ramificationIdxIn (𝓞 L)=1->n=vZ qL L)∧f I=n*W (yW I.1) ((I.1.inertiaDegIn (𝓞 L):ℝ)*s):=by
 let g:PI L->PI qL:=λP=>by haveI:=P.2.1;exact⟨P.1.under (𝓞 qL),inferInstance,Ideal.IsIntegral.comap_ne_bot (𝓞 qL) P.2.2⟩
 refine⟨_,(R1 L j k).tsum_fiberwise g,?_⟩;intro I;have:=I.2.1;let X:=(g ⁻¹' {I}:Set (PI L))
 let b:qD X*(I.1.ramificationIdxIn (𝓞 L)*I.1.inertiaDegIn (𝓞 L))=vZ qL L:=by
  let c:=Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I.1 (𝓞 L) Gal(L/qL);rw[IsGalois.card_aut_eq_finrank,←Nat.card_coe_set_eq] at c;refine Eq.trans ?_ c;congr 1;refine zG ⟨λx↦⟨x.1.1,x.1.2.1,?_⟩,
   λy↦⟨⟨y.1,y.2.1,?_⟩,?_⟩,λ_=>rfl,λ_=>rfl⟩
  ·exact⟨(qC jD (show g x.1=I from x.2)).symm⟩
  ·have:=y.2.2;exact Ideal.ne_bot_of_liesOver_of_ne_bot I.2.2 y.1
  ·exact qV y.2.2.over.symm
 let d:0<vZ qL L:=Module.finrank_pos;rw[←b] at d;let h:=mul_ne_zero_iff.mp d.ne';refine⟨qD X,(Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h.2)).trans_eq b,?_,?_⟩
 ·intro e c;rwa[c,e.2.2,zY,zT] at b
 have:qI X:=Nat.finite_of_card_ne_zero h.1;rw[←fP,←tsum_const];refine tsum_congr λP ↦ ?_;let Q:=P.1.1;have:Q.IsPrime:=P.1.2.1;have:Q.LiesOver I.1:=⟨(qC jD (show g P.1=I from P.2)).symm⟩;have:I.1.IsMaximal:=I.2.1.isMaximal I.2.2;have:Q.IsMaximal:=(inferInstance:Q.IsPrime).isMaximal P.1.2.2;let v:=Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver Q I.1 I.2.1 I.2.2;rw[Ideal.inertiaDeg'_eq_inertiaDeg,
  ←Ideal.inertiaDegIn_eq_inertiaDeg I.1 Q Gal(L/qL)] at v;change W (yW Q) s=_;unfold W;rw[v,yR,←Real.rpow_natCast,←Real.rpow_mul (by positivity),mul_neg]
private lemma Pr(E:Type)[vE E][jQ E][wK qL E]
  (S:Set (zR (𝓞 qL))) (k:qF) (j:k < vZ qL L)
  (b: ∀I∈S,I∈EF qL L∧I.ramificationIdxIn (𝓞 L)=1∧vZ qL E<=k):
  (EF qL E \ S).Infinite:=by
 classical
 intro c
 let B:Set (PI qL):=jD ⁻¹' (EF qL E \ S)
 have hb:B.Finite:=c.preimage uT.injOn
 obtain⟨t,⟨d,htz⟩,ht2⟩:=((JK qL).and (eventually_lt_nhds (show(1:ℝ) <2 by norm_num)
  |>.filter_mono nhdsWithin_le_nhds)).exists
 let w (s:ℝ) (I:PI qL):=W (yW I.1) s
 let a:=B.indicator (w 1)
 have e:Summable a:=summable_of_hasFiniteSupport (hb.subset (Set.support_indicator_subset ..))
 let m:ℝ:=vZ qL L
 let n:ℝ:=vZ qL E
 let R (I:PI qL):=m*n*(a I+w t I)
 have v:Summable R:=(e.add (R1 qL d htz).summable).mul_left _
 have h:(m:ℝ)<=k:=by
  have o:=(logr E).const_mul m
  have y:=((logr L).const_mul (k:ℝ)).add
   (tendsto_const_nhds (x:=∑' I,R I) |>.div_atTop dtop)
  rw[zT] at o
  rw[zT,jB] at y
  refine le_of_tendsto_of_tendsto o y ?_
  filter_upwards [JK L,JK E,dtop.eventually_gt_atTop 0] with s hl o hp
  obtain⟨f,hf,hf'⟩:=GZ E s o.1 o.2
  obtain⟨g,hg,hg'⟩:=GZ L s hl.1 hl.2
  simp only [←WS,←add_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine hasSum_le (λI=>?_) (hf.mul_left _) ((hg.mul_left _).add v.hasSum)
  obtain⟨r,hr,hr',hfr⟩:=hf' I
  obtain⟨u,Q,hu',hgu⟩:=hg' I
  have:=I.2.1
  have h1(F:Type) [vE F][jQ F][wK qL F]:
    (1:ℝ)<=I.1.inertiaDegIn (𝓞 F):=
   by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.inertiaDegIn_ne_zero Gal(F/qL))
  have hs(F:Type) [vE F][jQ F][wK qL F]:=
   Gs qL vT (o.1.le.trans (le_mul_of_one_le_left (zero_lt_one.trans o.1).le (h1 F))) I
  have z:0<=a I:=Set.indicator_nonneg (λi _↦(Gs qL vT jT i).1) I
  have A:0<=w t I:=(Gs qL vT d.le I).1
  have D:0<=m:=uK _
  have G:0<=n:=uK _
  have H:0<=g I:=hgu ▸ zL (uK _) (hs L).1
  by_cases J:I.1∈EF qL E∧I.1∈S
  ·obtain⟨K,hram,j⟩:=b _ J.2
   apply le_add_of_le_of_nonneg _ (show 0<=R I by unfold R;positivity)
   rw[hfr,hgu,J.1.2.2,K.2.2,hu' K hram,wY,zY,←qS,←qS]
   refine qO ?_ (Gs qL vT o.1.le I).1
   rw[zM m]
   exact qO (by exact_mod_cast hr.trans j) D
  apply le_add_of_nonneg_of_le (by positivity)
  rw[hfr]
  unfold R
  rw[qS]
  refine jU (fR (by unfold n;exact_mod_cast hr) ?_ (hs E).1 G) D
  by_cases N:I∈B
  ·exact(hs E).2.trans (le_add_of_le_of_nonneg
    (by simp[a,w,N]) A)
  have O:(2:ℝ)<=I.1.inertiaDegIn (𝓞 E):=by
   have P:I.1.inertiaDegIn (𝓞 E)≠1:=by
    intro h
    have Q:I.1∈EF qL E:=⟨I.2.1,I.2.2,h⟩
    exact N ⟨Q,λm=>J ⟨Q,m⟩⟩
   exact_mod_cast (Nat.two_le_iff _).mpr ⟨Ideal.inertiaDegIn_ne_zero Gal(E/qL),P⟩
  exact le_add_of_nonneg_of_le z (Gs qL (zero_lt_one.trans d) (by nlinarith[o.1]) I).2
 exact j.not_ge (by unfold m at h;exact_mod_cast h)
end
end
section
/-!
Rational primes in a fixed Frobenius class with a prescribed cyclotomic congruence.
The rational ideal argument adapts Chris Birkbeck's private lemmas in
`CebotarevDensity.Main` (Apache 2.0). The action on roots of unity is taken
directly from mathlib, since the ambient Galois extension need not be cyclotomic.
-/
open NumberField Kf
open scoped Pointwise
section
lemma ME(I:zR (𝓞 qL))(j:I.IsPrime)(k:I≠⊥):∃p:qF,p.Prime∧I=yE {(p:𝓞 qL)}:=by
 let e:=Rat.ringOfIntegersEquiv;let b:(I.map e).IsPrime:=Ideal.map_isPrime_of_equiv e;let c:Ideal.comap e (I.map e)=I:=Ideal.comap_map_of_bijective e e.bijective;rcases Ideal.isPrime_int_iff.mp b with h|⟨p,o,h⟩
 ·exact(k (by rw[←c,h,Ideal.comap_bot_of_injective e e.injective])).elim
 refine⟨p,o,?_⟩;rw[←c,h,←Ideal.map_symm e,Ideal.map_span,Set.image_singleton,map_natCast]
variable{L:Type}[vE L][jQ L][wK qL L]
lemma KM(I:zR (𝓞 qL))[I.IsPrime](j:I≠ ⊥) (P:zR (𝓞 L)) [P.IsPrime] (k:P.LiesOver I):(I.inertiaDegIn (𝓞 L)=1↔ IsArithFrobAt (𝓞 qL) (1:Gal(L/qL)) P) ∧
  ((∀σ:Gal(L/qL),IsArithFrobAt (𝓞 qL) σ P→σ=1)→ I.ramificationIdxIn (𝓞 L)=1∧I.inertiaDegIn (𝓞 L)=1):=by
 have:=k;have b:=Ideal.ne_bot_of_liesOver_of_ne_bot j P;have c:P.under (𝓞 qL)≠ ⊥ :=Ideal.IsIntegral.comap_ne_bot (𝓞 qL) b
 have:P.IsMaximal:=(inferInstance:P.IsPrime).isMaximal b;have:(P.under (𝓞 qL)).IsMaximal:=(inferInstance:(P.under (𝓞 qL)).IsPrime).isMaximal c
 have:qI (𝓞 L⧸P):=Ideal.finiteQuotientOfFreeOfNeBot P b;have:qI (𝓞 qL⧸P.under (𝓞 qL)):=Ideal.finiteQuotientOfFreeOfNeBot _ c
 let:qK (𝓞 qL⧸P.under (𝓞 qL)):=zU _;let:vE (𝓞 qL⧸P.under (𝓞 qL)):=Ideal.Quotient.field _;let:vE (𝓞 L⧸P):=Ideal.Quotient.field _
 suffices d:I.inertiaDegIn (𝓞 L)=1↔ IsArithFrobAt (𝓞 qL) (1:Gal(L/qL)) P by
  refine⟨d,λhf=> ?_⟩;have h:=IsArithFrobAt.arithFrobAt (𝓞 qL) Gal(L/qL) P;rw[hf _ h] at h;refine⟨?_,d.mpr h⟩
  have:Algebra.IsSeparable (𝓞 qL⧸P.under (𝓞 qL)) (𝓞 L⧸P):=IsGalois.to_isSeparable
  rw[k.over,←Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(L/qL)) _ P,
   ←cL]
  apply eq_bot_iff.mpr;intro σ hσ;apply hf;intro x
  have g:=h x
  change (1:Gal(L/qL))•x-_∈P at g;rw[one_smul] at g
  exact sub_add_sub_cancel _ x _ ▸ P.add_mem (hσ x) g
 rw[Ideal.inertiaDegIn_eq_inertiaDeg I P Gal(L/qL),
  ←Ideal.inertiaDeg'_eq_inertiaDeg (P.under (𝓞 qL)) P,Ideal.inertiaDeg'_algebraMap,
  ←FiniteField.orderOf_frobeniusAlgHom,orderOf_eq_one_iff]
 rw[DFunLike.ext_iff,(Ideal.Quotient.mk_surjective (I:=P)).forall]
 change _↔∀x:𝓞 L,(1:Gal(L/qL))•x-x^qD (𝓞 qL⧸P.under (𝓞 qL))∈P
 simp only [FiniteField.coe_frobeniusAlgHom,←jG,AlgHom.one_apply,one_smul,←Ideal.Quotient.eq,zD,eq_comm]
lemma Jl (M:qF)(j:0<M)(q:L)(k:fU q M)(σ:Gal(L/qL))(p:qF)(b:M<p)(P:zR (𝓞 L))(c:P.LiesOver (yE {(p:𝓞 qL)}))(d:IsArithFrobAt (𝓞 qL) σ P):σ q=q↔p≡1 [MOD M]:=by
 have:NeZero M:=⟨j.ne'⟩
 let g:(M:𝓞 L)∉P:=by
  intro e;let v:(M:𝓞 qL)∈yE {(p:𝓞 qL)}:=by rwa[c.over,Ideal.mem_under,map_natCast]
  let o:=map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.mp v);let i:p∣M:=Int.natCast_dvd_natCast.mp (by simpa only[map_natCast] using o)
  exact b.not_ge (ZC j i)
 have:=c;let m:=d.apply_of_pow_eq_one k.toInteger_isPrimitiveRoot.pow_eq_one g;rw[Pl (p:=p) P] at m;let n:=qC (algebraMap (𝓞 L) L) m;rw[zD] at n;change σ q=q^p at n;let r:q^p=q^1↔p≡1 [MOD M]:=
  k.eq_orderOf▸(k.isOfFinOrder j.ne').pow_eq_pow_iff_modEq;simpa only[ZW,n] using r
lemma Spl {n:qF}{ζ:L} (j:0<n) (h:fU ζ n) (N:qF){S:Set (zR (𝓞 qL))}
 (k:(EF qL L \ S).Infinite):∃p>max n N,p.Prime∧p≡1 [MOD n]∧
  let I:=yE {(p:𝓞 qL)}
  I.IsPrime∧I≠ ⊥∧I∉S∧∃P:zR (𝓞 L),P.IsPrime∧P.LiesOver I∧IsArithFrobAt (𝓞 qL) (1:Gal(L/qL)) P:=by
 obtain⟨I,⟨⟨e,c,f⟩,a⟩,b⟩:=k.exists_notMem_finite
   ((Set.finite_Iic (max n N)).image (λp:qF=>yE {(p:𝓞 qL)}))
 obtain⟨p,m,rfl⟩:=ME I e c;have v:max n N<p:=cC λw=>b ⟨p,w,rfl⟩;have:=e
 obtain⟨⟨P,d,o⟩⟩:=TO (S:=𝓞 L) (yE {(p:𝓞 qL)})
 have:=d;have g:=(KM _ c P o).1.mp f
 exact⟨p,v,m,(Jl n j ζ h 1 p (by omega) P o g).mp rfl,e,c,a,P,d,o,g⟩
open IntermediateField in
lemma MS:(∀M:qF,0 < M→ ∀N:qF,∃p≥N,TF p∧p≡1 [MOD M]∧GP p=0) ∧(∀M:qF,0 < M→ ∀N:qF,∃p≥N,TF p∧p≡1 [MOD M]∧GP p≠0):=by
 constructor
 ·intro M hM N
  obtain⟨L,hl,hn,hg,ζ,α,σ,hζ,hα,hs,w,hgen⟩:=MT M hM
  have:NeZero (3*M):=⟨by omega⟩
  let E:=adjoin qL ({ζ}:Set L)
  have j:ζ∈E:=subset_adjoin qL _ (by simp)
  have k:vZ qL E < vZ qL L:=by
   by_contra! q
   have c:E= ⊤ :=eq_of_le_of_finrank_le le_top (finrank_top'.le.trans q)
   have d:∀x∈E,σ•x=x:=(forall_mem_adjoin_smul_eq_self_iff qL σ).mpr (by simpa)
   exact w (d α (by rw[c];trivial))
  have:IsCyclotomicExtension {3*M} qL E:=hζ.intermediateField_adjoin_isCyclotomicExtension qL;have:=IsCyclotomicExtension.isGalois {3*M} qL E
  have g:fU (⟨ζ,j⟩:E) (3*M):=IsPrimitiveRoot.of_map_of_injective
   (f:=E.val) hζ E.val.injective
  obtain⟨p,v,m,i,e,c,hn,_⟩:=Spl (by omega) g N (Pr L E
   {I | I∈EF qL L∧I.ramificationIdxIn (𝓞 L)=1} _
   k (λI h↦⟨h.1,h.2,jT⟩))
  have:=e
  refine⟨p,by omega,m,i.of_dvd (dvd_mul_left _ _),?_⟩
  by_contra hr
  obtain⟨⟨P,hP,ho⟩⟩:=TO
   (S:=𝓞 L) (yE {(p:𝓞 qL)})
  have:=hP;have:=ho
  have H:∀σ:Gal(L/qL),IsArithFrobAt (𝓞 qL) σ P→σ=1:=by
   intro σ hf';have:Qp p:=⟨m⟩
   exact hgen σ ((Jl (3*M) (by omega) ζ hζ σ p (by omega) P ho hf').mpr i)
    ((Lx α hα σ p (by omega) (i.of_dvd (dvd_mul_right _ _)) P hf').mp
     ((Jb m).mp hr))
  obtain⟨r,h2⟩:=(KM _ c P ho).2 H;exact hn ⟨⟨e,c,h2⟩,r⟩
 ·intro M hM N
  obtain⟨L,hl,hn,hg,ζ,α,_,hζ,hα,_⟩:=MT M hM
  obtain⟨p,u,m,w,_,_,_,P,hP,ho,o⟩:=Spl (by omega) hζ N (Pr L L ∅ 0 Module.finrank_pos (by simp))
  have:=hP
  let:Qp p:=⟨m⟩;have:=ho
  exact⟨p,by omega,m,w.of_dvd (dvd_mul_left _ _),
   (Jb m).mpr
    ((Lx α hα 1 p (by omega) (w.of_dvd (dvd_mul_right _ _)) P o).mpr rfl)⟩
end
end
section

-- Incidences, weights and the measurements used to recover a marked mass.
namespace Incid
open Module Matrix
abbrev V3(K:Type*):=qP 3->K
abbrev V (K:Type*)[vE K]:=Dual K (V3 K)
abbrev FP(K:Type*)[vE K](r:qF):={W:qG K (V K) // vZ K W=r}
abbrev Lb(K:Type*)[vE K]:=(qP 15->FP K 1)×(qP 15->FP K 2)
variable{K:Type*}[vE K]
lemma Pm{f:Dual K (V K)}(h:f≠0):vZ K (vG f)=2:=by let a:=Dual.finrank_ker_add_one_of_ne_zero h;simp[V,V3,xU] at a;omega
lemma PY{u:V K}(h:u≠0)(f:Dual K (V K)):vZ K (yH K {u}⊓vG f:qG K (V K))=1↔f u=0:=by
 let a:=finrank_span_singleton (K:=K) h;let b:yH K {u}⊓vG f<=yH K {u}:=inf_le_left;let c:yH K {u}<=vG f↔f u=0:=by rw[Submodule.span_singleton_le_iff_mem,vP]
 rw[←c,←inf_eq_left];exact⟨λe=>yC b (e.trans a.symm),λe=>by rw[e];exact a⟩
lemma M17(P:FP K 1):∃u:V K,u≠0∧P.1=yH K {u}:=by
 let⟨u,b,h⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (show P.1≠⊥ by intro a;have:=P.2;rw[a] at this;simp at this)
 exact⟨u,h,(yC (by rw[Submodule.span_singleton_le_iff_mem];exact b)
  ((finrank_span_singleton (K:=K) h).trans P.2.symm)).symm⟩
lemma A19(P:FP K 2):∃f:Dual K (V K),P.1=vG f:=by
 let c:P.1≠⊤ :=by intro h;have:=P.2;rw[h,finrank_top,xU] at this;simp[V3] at this
 let⟨u,d⟩:=SetLike.exists_of_lt (lt_top_iff_ne_top.mpr c);let⟨f,b,a⟩:=kS d.2
 exact⟨f,yC a (P.2.trans
  (Pm (show f≠0 by rintro rfl;exact b rfl)).symm)⟩
abbrev T15:=qP 15
abbrev Mv(r:T15->T15->Prop)(j a b i k:T15):Prop:=
 ¬r a j∧r b j∧r i j∧r k j∧¬r i 2∧¬r k 2
structure AH(r:T15->T15->Prop):Prop where
 axes:¬r 0 0∧r 0 1∧r 0 2∧r 1 0∧¬r 1 1∧r 1 2∧r 2 0∧r 2 1∧¬r 2 2∧¬r 3 0∧¬r 3 1
 a:Mv r 3 0 1 4 3
 b:Mv r 3 0 1 7 3
 c:Mv r 4 1 0 5 3
 d:Mv r 5 1 2 6 3
 e:Mv r 5 1 2 9 3
 f:Mv r 5 1 2 11 3
 g:Mv r 7 0 1 8 6
 h:Mv r 8 1 0 7 6
 i:Mv r 9 1 2 8 7
 j:Mv r 9 1 2 10 7
 k:Mv r 10 1 0 9 8
 l:Mv r 11 0 1 10 9
 m:Mv r 12 1 0 11 10
 sum:¬r 0 6∧r 4 6∧r 5 6∧r 11 6∧r 4 1∧r 5 0
abbrev Pz(K:Type*)[vE K]:={x:Lb K// AH (λi j=> vZ K ((x.1 i).val⊓(x.2 j).val:qG K (V K))=1)}
lemma B23(P:qP 15->V K)(L:qP 15->Dual K (V K)) (h:AH (λi j↦L j (P i)=0)):∃z:K,z^3=2:=by
 obtain⟨g,h01,h02,h10,hb,h12,h20,h21,E,o,v⟩:=h.axes
 have f3:=h.a.2.2.2.2.2;let p:=λi↦(L 2 (P i))⁻¹•P i
 have zz{i:qP 15} (m:L 2 (P i)≠0):L 2 (p i)=1:=by simp[p,m]
 have n:L 0 (p 3)≠0:=by simp[p,o,f3]
 have r:L 1 (p 3)≠0:=by simp[p,v,f3]
 let X:=(L 0 (p 3))⁻¹•L 0;let Y:=(L 1 (p 3))⁻¹•L 1;let A:=(X (P 0))⁻¹•P 0;let B:=(Y (P 1))⁻¹•P 1;let C:=p 2
 have ax:X (P 0)≠0:=by simp[X,n,g]
 have by':Y (P 1)≠0:=by simp[Y,r,hb]
 let e:V K→ₗ[K] V3 K:=LinearMap.pi ![X,Y,L 2]
 have rep(x y z:K):e (x•A+y•B+z•C)= ![x,y,z]:=by
  funext i
  fin_cases i<;>simp[e,A,B,C,X,Y,p,h10,h01,h02,h12,h20,h21,E]<;>field_simp[g,hb,f3,o,v]
 have inj:vN e:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  (show vZ K (V K)=vZ K (V3 K) from xU) (f:=e)).mpr (by
   intro q;refine⟨_,(rep (q 0) (q 1) (q 2)).trans ?_⟩
   funext i;fin_cases i<;>rfl)
 let x i:=X (p i);let y i:=Y (p i)
 have x3:x 3=1:=by simp[x,X,n]
 have y3:y 3=1:=by simp[y,Y,r]
 have rel{i j:qP 15} (m:L 2 (P i)≠0) (w:L j (P i)=0):
   x i*L j A+y i*L j B+L j C=0:=by
  have eq:p i=x i•A+y i•B+(1:K)•C:=by
   apply inj;rw[rep];funext k
   fin_cases k<;>first | rfl | exact zz m
  have D:L j (p i)=0:=by simp[p,w]
  simpa using (qC (L j) eq).symm.trans D
 let R:=λi j↦L j (P i)=0
 have X'{j i k:T15}:Mv R j 0 1 i k→x i=x k:=by
  rintro⟨a,w,s,t,u,v⟩;dsimp[R] at a w
  apply gD (show L j A≠0 by simp[A,ax,a]);simpa[B,w] using (rel u s).trans (rel v t).symm
 have Y'{j i k:T15}:Mv R j 1 0 i k→y i=y k:=by
  rintro⟨a,w,s,t,u,v⟩;dsimp[R] at a w
  apply gD (show L j B≠0 by simp[B,by',a]);simpa[A,w] using (rel u s).trans (rel v t).symm
 have S{j i k:T15}:Mv R j 1 2 i k→x k=1→y i=x i*y k:=by
  rintro⟨a,w,s,t,u,v⟩ z;dsimp[R] at a w
  apply gD (show L j B≠0 by simp[B,by',a])
  have c:L j C=0:=by simp[C,p,w]
  linear_combination rel u s-x i*(rel v t)+x i*L j A*z+(x i-1)*c
 have x7:=(X' h.b).trans x3
 have cube:y 11=x 6^3:=by
  have u:=S h.e x3;rw[y3,zT] at u
  rw[Y' h.m,S h.j x7,X' h.l,←u,Y' h.k,S h.i x7,X' h.g,Y' h.h,S h.d x3,y3];ring
 obtain⟨a,b,c,d,e,f⟩:=h.sum
 have y4:y 4=0:=by simp[y,Y,p,e]
 have x5:x 5=0:=by simp[x,X,p,f]
 have b:=rel h.a.2.2.2.2.1 b;have c:=rel h.c.2.2.2.2.1 c;have d:=rel h.f.2.2.2.2.1 d
 rw[X' h.a,x3,y4,zY,xE,jB] at b;rw[x5,Y' h.c,y3,zY,xE,yY] at c
 have t:=S h.f x3;rw[y3,zT,cube] at t;rw[←t,cube] at d
 have a':L 6 A≠0:=by simp[A,ax,a]
 have E:2*x 6^3=1:=by
  apply gD a'
  linear_combination d+(x 6^3-1)*b-x 6^3*c
 exact⟨(x 6)⁻¹,by rw[inv_pow];exact inv_eq_of_mul_eq_one_left E⟩
set_option maxHeartbeats 1200000 in
lemma LW(t:K)(k:2*t^3=1):zS (Pz K):=by
 let a:V3 K:= ![1,0,0];let b:V3 K:= ![0,1,0];let c:V3 K:= ![0,0,1]
 let u:qP 15->V3 K:= ![a,b,c,![1,1,1],![1,0,1],![0,1,1],![t,t,1],
  ![1,t,1],![t,t^2,1],![t^2,t^2,1],![t^2,t^3,1],![t^3,t^3,1],a,a,a]
 let v:qP 15->V3 K:= ![a,b,c,![1,0,-1],![0,1,-1],![1,-1,0],![1,1,-1],
  ![1,0,-t],![0,1,-t],![-t,1,0],![0,1,-t^2],![1,0,-t^2],![0,1,-t^3],a,a]
 let P i:=dotProductEquiv K (qP 3) (u i);let L j:=evalEquiv K (V3 K) (v j)
 have hp(i):P i≠0:=by
  rw[map_ne_zero_iff _ (LinearEquiv.injective _)]
  fin_cases i<;>simp[u,a,b,c,funext_iff,Fin.forall_fin_succ]
 have hl(j):L j≠0:=by
  rw[map_ne_zero_iff _ (Module.evalEquiv K (V3 K)).injective]
  fin_cases j<;>simp[v,a,b,c,funext_iff,Fin.forall_fin_succ]
 refine⟨⟨(λi↦⟨_,finrank_span_singleton (hp i)⟩,λj↦⟨_,Pm (hl j)⟩),?_⟩⟩
 simp_rw[PY (hp _)]
 change AH (λi j↦u i ⬝ᵥ v j=0)
 constructor<;>simp[Mv,a,b,c,u,v,←two_mul]<;>ring_nf
 linear_combination k
lemma S5(k:(2:K)≠0):zS (Pz K)↔∃t:K,t^3=2:=by
 constructor
 ·rintro⟨⟨⟨p,l⟩,h⟩⟩;choose P o ep using λi=>M17 (p i);choose L el using λi=>A19 (l i);apply B23 P L;convert! h using 1;funext i j;apply propext;rw[ep i,el j,PY (o i)]
 ·rintro⟨t,a⟩;exact LW t⁻¹ (by rw[inv_pow,a,mul_inv_cancel₀ k])
end Incid
end
namespace Cj
variable{ι G:Type*}[fT G]
abbrev Slot(ι:Type*):={ w:Multiset ι// w.card<=3 }
instance E24[qI ι]:qI (Slot ι):=by
 classical
 let _:=zU ι;let f:Slot ι->ι->qP 4:=λw i=>
  ⟨w.1.count i,uO ((Multiset.count_le_card i w.1).trans w.2)⟩;refine Finite.of_injective f ?_;intro x y h;exact qV (Multiset.ext.mpr (λi=>qC Fin.val (zB h i)))
def base:Slot ι:=⟨0,by simp⟩
def Ad(i:ι):Slot ι:=⟨{i},by simp⟩
def pair(i j:ι):Slot ι:=⟨{i}+{j},by simp⟩
def Aw(L:Slot ι->G):Prop:=∀p q r s:Slot ι,L p*L q=L r*L s↔p.1+q.1=r.1+s.1
lemma Aw.injective{L:Slot ι->G}(h:Aw L):vN L:=λp q j=>qV (add_right_cancel ((h p base q base).mp (by rw[j])))
variable{L:Slot ι->G}
def Lo(L:Slot ι->G)(u i j:ι):=L (Ad u)*L (pair i j)
lemma Aw.QD(h:Aw L)(u i j:ι):Lo L u i j=L (Ad u)*L (Ad i)*L (Ad j)/L base:=by
 apply eq_div_iff_mul_eq'.mpr;let e:=(h (pair i j) base (Ad i) (Ad j)).mpr (by simp[pair,base,Ad])
 rw[Lo,qS,e,qS]
lemma RE(f:ι->qF)(j:vN f) (k:∀i,(f i).Prime):vN (λw:Multiset ι=>(w.map f).prod):=by
 have h(w:Multiset ι):UniqueFactorizationMonoid.normalizedFactors (w.map f).prod=w.map f:=by
  apply Nat.factors_multiset_prod_of_irreducible;intro x hx
  obtain⟨i,_,rfl⟩:=Multiset.mem_map.mp hx;exact k i
 intro w t e;apply Multiset.map_injective j;rw[←h,←h t];exact qC _ e
lemma R6(ι:Type*)[qI ι]:
  ∃B:qF,∀p:qF,B < p->p.Prime→
   ∃L:Slot ι->(qB p)ˣ,Aw L∧L base=1:=by
 classical
 let _:=zU ι
 let g:ι ↪ Nat.Primes:=
  ((kK ι).toEmbedding.trans Fin.valEmbedding).trans
   (Infinite.natEmbedding Nat.Primes)
 let f:ι->qF:=λi=>(g i).val
 have m:vN f:=Nat.Primes.coe_nat_injective.comp g.injective
 have c: ∀i,(f i).Prime:=λi=>(g i).2
 let P:Slot ι×Slot ι->qF:=λs=>((s.1.1+s.2.1).map f).prod
 obtain⟨B,l⟩:=(Set.finite_range P).bddAbove
 refine⟨B,?_⟩
 intro p hbp o
 let _:Qp p:=⟨o⟩
 have d (s t:Slot ι):P (s,t) < p:=(l ⟨(s,t),rfl⟩).trans_lt hbp
 let r (s:Slot ι):=(s.1.map f).prod
 have nz(s:Slot ι):(r s:qB p)≠0:=by
  have q:r s < p:=by simpa[r,P,base] using d s base
  exact λe=>Multiset.prod_ne_zero (by simp[Multiset.mem_map,λi=>(c i).ne_zero])
   (Nat.eq_zero_of_dvd_of_lt (by exact (CharP.cast_eq_zero_iff (qB p) p _).mp e) q)
 let v:Slot ι->(qB p)ˣ:=λi=>Units.mk0 (r i:qB p) (nz i)
 have j (s t:Slot ι):(v s*v t).val.val=P (s,t):=by
  change ((r s:qB p)*(r t:qB p)).val=_
  rw[←vF,show r s*r t=P (s,t) by simp[r,P],ZMod.val_natCast_of_lt (d s t)]
 refine⟨v,?_,Units.ext (by change (r base:qB p)=1;simp[r,base])⟩
 intro s t a b
 rw[←Units.val_inj,← (ZMod.val_injective p).eq_iff,j,j]
 exact⟨λe↦RE f m c e,λe↦by simp only [P,e]⟩
end Cj
section
abbrev Dk:=Option (qP 15 ⊕ qP 15)
end
section
open Finset Function
namespace D1
variable{S C Ω:Type*}
def HL(j:S->C)(σ:S->Ω):Prop:=∀x y,j x=j y↔σ x=σ y
lemma SN{π:S->C}{σ:S→Ω} (j:Surjective π) (k:Surjective σ):HL π σ→ ∃e:C≃Ω,∀x,e (π x)=σ x:=by
 intro h
 refine⟨⟨σ∘surjInv j,π∘surjInv k,?_,?_⟩,λx=>(h _ _).mp (surjInv_eq j _)⟩
 ·intro x;exact ((h _ _).mpr (surjInv_eq k _)).trans (surjInv_eq j x)
 ·intro x;exact ((h _ _).mp (surjInv_eq j _)).trans (surjInv_eq k x)
section
variable[qK C][qK Ω]
lemma N21{q:S->C}{σ:S->Ω}(k:Surjective q)(d:Surjective σ){R:qF}{v:C->qF}(g:Injective v)(e:∀c,R<v c){b j:Ω->qF}(o:∀x,b (σ x)=v (q x))(m:(∑a,b a)+(∑a,j a)<=R+ ∑c,v c):HL q σ:=by
 classical
 let f:C->Ω:=λc=>σ (surjInv k c);let w(c:C):b (f c)=v c:=by simp only[f,o,surjInv_eq]
 let n:Injective f:=λi j h=>g (by rw[←w,←w,h])
 let r:Surjective f:=by
  intro a;by_contra p;let s:a∉univ.image f:=by simpa only[bQ,bI,true_and] using p
  let t:=sum_le_sum_of_subset (f:=b) (subset_univ (insert a (univ.image f)));rw[sum_insert s,sum_image n.injOn] at t;simp only[w] at t;obtain⟨x,rfl⟩:=d a;rw[o] at t;have:=e (q x);omega
 let l(x:S):f (q x)=σ x:=by
  let⟨c,u⟩:=r (σ x);let h:c=q x:=g (by rw[←w,u,o])
  exact h▸u
 exact λx y=>by rw[←l x,←l y,n.eq_iff]
section
open scoped Classical
def Gg(C:Type*)[qK C](R:qF):qH (C->qF):=(WK (λ_:C=>range (R+1))).filter λj=>(∑c,j c)<=R
@[simp] lemma KX{R:qF}{j:C->qF}:j∈Gg C R↔(∑c,j c)<=R:=by
 rw[Gg,bB];refine⟨And.right,λh=>⟨wJ.mpr ?_,h⟩⟩;intro c;let k:=bS (λd _=>uC (j d)) (bI c);exact mem_range.mpr (by omega)
end
end
end D1
namespace B1
variable{κ ι:Type*}[qK ι][qK κ]
lemma V12(R:qF){P:MvPolynomial κ qL}(k:P≠0):
  ∃m:κ->qF,vN m∧(∀i,R < m i) ∧
   kY (λi=>(m i:qL)) P≠0:=by
 classical
 let a (i:κ) (n:qF):=Nat.pair (kK κ i).val (n+R+1)
 have he{i j:κ} {n m:qF} (h:a i n=a j m):i=j∧n=m:=by
  simpa[a,Nat.pair_eq_pair,Fin.val_inj] using h
 by_contra! h
 apply k
 refine MvPolynomial.funext_set (λi:κ=>zJ (λn=>(a i n:qL)))
  (λi=>Set.infinite_range_of_injective λn m e=>(he (Nat.cast_injective e)).2) ?_
 intro x hx
 choose n hn using (λi=>Set.mem_pi.mp hx i (Set.mem_univ i))
 rw[show x=λi=>(a i (n i):qL) from funext λi=>(hn i).symm,wU]
 exact h (λi=>a i (n i)) (λ_ _ e=>(he e).1)
  (λi=>gH (by omega:R < n i+R+1) (Nat.right_le_pair _ _))
lemma SG(R:qF)(P:ι->MvPolynomial κ qL)(k:Injective P):
  ∃m:κ->qF,vN m∧(∀i,R < m i) ∧
   Injective (λj=>kY (λi=>(m i:qL)) (P j)):=by
 classical
 let s:=(univ:qH (ι×ι)).filter λu=>u.1≠u.2
 let D:=∏u∈s,(P u.1-P u.2)
 have c:D≠0:=prod_ne_zero_iff.mpr (λu hu=>
  sub_ne_zero.mpr (k.ne (bB.mp hu).2))
 obtain⟨m,d,e,h⟩:=V12 R c
 unfold D at h;rw[map_prod] at h
 exact⟨m,d,e,λi j u=>by_contra λb=>prod_ne_zero_iff.mp h (i,j) (bB.mpr ⟨bI _,b⟩) (by rw[yJ];exact gE.mpr u)⟩
end B1
section
open Filter Matrix
variable{ι:Type*}[qK ι][uG ι]
lemma My(A:qF->Matrix ι ι qL)(k:∀i j,Adm (λp=>A p i j)):Adm (λp=>(A p).det):=by simp[Matrix.det_apply'];apply Adm.sum;intro σ _;apply Adm.mul (Adm.const _);apply Adm.prod;exact λi _=>k _ _
lemma J11(A:qF->Matrix ι ι qL)(w:qF→ι->qL) (c:∀i j,Adm (λp=>A p i j)) (d:∀ᶠ p in A8,(A p).det≠0) (hb:∀i,Adm (λp=> ∑j,A p i j*w p j)):∀i,Adm (λp=>w p i):=by
 intro i;let b:=λp=>(A p) *ᵥ (w p);let B:=λp=>(A p).updateCol i (b p)
 have g:∀j k,Adm (λp=>B p j k):=by
  intro j k;unfold B;simp only [Matrix.updateCol_apply];split
  ·exact hb j
  ·exact c j k
 apply((My B g).div (My A c)).congr
 filter_upwards [d] with p hp
 rw[←Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,
  Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
  WP,fO,cW _ hp]
end
section
namespace B1
open Finset Function Filter
section
variable{κ ι:Type*}[qK ι][qK κ]
lemma B10(R:qF)(e:ι->(κ->qF)->qY)
  (r:Injective e) (s: ∀i,e i 0=0)
  (P:ι->MvPolynomial κ qL)
  (t: ∀i m,kY (λa=>(m a:qL)) (P i)=(e i m:qL)):
  ∃v:ι→κ->qF,(∀i a,R < v i a)∧(∀i,vN (v i)) ∧
   Injective (fun σ:vC ι=> ∑i,e (σ i) (v i)):=by
 classical
 let F:vC ι->MvPolynomial (ι×κ) qL:=fun σ=>
  ∑i,MvPolynomial.rename (λa=>(i,a)) (P (σ i))
 have b (σ:vC ι) (v:ι→κ->qF):
   kY (λz=>(v z.1 z.2:qL)) (F σ)=
   (↑(∑i,e (σ i) (v i)):qL):=by
  simp only [F,map_sum,MvPolynomial.eval_rename,comp_def,t,Int.cast_sum]
 have l:Injective F:=by
  intro σ τ h;ext i;apply r;funext m;let v:ι→κ->qF:=λj=>if j=i then m else 0
  have d:=qC (kY (λz:ι×κ=>(v z.1 z.2:qL))) h
  rw[b,b] at d
  simpa[v,apply_ite (e _),s] using d
 obtain⟨w,k,o,f⟩:=SG R F l;let v:ι→κ->qF:=λi a=>w (i,a);refine⟨v,λi a=>o (i,a),λ_ _ _ h=>(TU.inj (k h)).2,?_⟩;intro σ τ h;apply f
 exact (b σ v).trans (by dsimp at h;rw[h];exact (b τ v).symm)
end
section
open Topology
variable{ι:Type*}[qK ι]
lemma Su[zS ι](n:ι->qY)(k:Injective n) (c:ι->qL)(b:∀i,c i≠0):∀ᶠ (p:qF) in A8, ∑i,c i*(p:qL)^n i≠0:=by
 classical
 obtain⟨i,_,q⟩:=exists_max_image univ n univ_nonempty
 let h(j:ι):Tendsto (λp:qF=>c j*(p:qL)^(n j-n i)) atTop
   (𝓝 (if i=j then c j else 0)):=by
  by_cases e:i=j
  ·subst j;simp
  rw[wT e];let d:=tendsto_zpow_atTop_zero (𝕜:=qL)
   (sub_neg.mpr ((q j (bI _)).lt_of_ne (k.ne (Ne.symm e))));simpa[comp_def] using (d.comp (fS (R:=qL))).const_mul (c j)
 let d:=tendsto_finsetSum univ (λj _=>h j);simp only[sum_ite_eq,bI,ite_true] at d
 filter_upwards [(d.eventually_ne (b i)).filter_mono Ak,
  (bX 0).filter_mono Ak] with p w o
 let g:(p:qL)≠0:=by exact_mod_cast o.ne'
 intro v;apply w;simp only[zpow_sub₀ g,←WS,←sum_div,v,zero_div]
lemma Hp(n:ι->qY){p:qL}(j:p≠0):∏i,p^n i=p^ ∑i,n i:=by
 classical
 induction (univ:qH ι) using yK with
 | empty=>simp
 | @insert i s hi ih=>rw[prod_insert hi,sum_insert hi,ih,fK j]
lemma prime:∀ᶠ p in A8,TF p:=Bn.mpr ⟨1,one_pos,0,λ_ _ g _=>g⟩
lemma G15[uG ι](e:ι→ι->qY) (k:Injective (fun σ:vC ι=> ∑i,e i (σ i))):∀ᶠ (p:qF) in A8,(Matrix.of λi j=>(p:qL)^e i j).det≠0:=by
 have h:=Su _ k
  (fun σ=>((vC.sign σ:qY):qL))
  (fun σ=>by exact_mod_cast (vC.sign σ).ne_zero)
 filter_upwards [h,(bX 0).filter_mono Ak] with p hsum hp
 have b:(p:qL)≠0:=by exact_mod_cast hp.ne'
 rw[←Matrix.det_transpose,Matrix.det_apply'];simp[Matrix.transpose_apply,Matrix.of_apply,Hp _ b];exact hsum
open scoped Classical in
lemma Ms{C D:Type*}[qK C](R B₀:qF) (T:∀_B p:qF,∀ [Qp p],Type*) (S:∀B p:qF,∀ [Qp p],qH (T B p)) (tag:∀B p:qF,∀ [Qp p],T B p->D) (w:∀B p:qF,∀ [Qp p],T B p->qL) (Θ:qH D) (e:D->(C->qF)->qY)
  (k:vN (λi:Θ=>e i.1)) (g:∀i,e i 0=0) (Q:D->MvPolynomial C qL) (o:∀i m,kY (λa=>(m a:qL)) (Q i)=(e i m:qL)) (P:D->Prop) (G:qF->D->qL) (n:∀i,Adm λp=>G p i)
  (hb:∀B,∀ᶠ p in A8,∀ [Qp p],∀t∈S B p,tag B p t∈Θ) (h:∀v:C->qF,(∀i,R < v i)->vN v→ ∀ᶠ B in atTop,Adm λp=>if r:p.Prime then let _:Qp p:=⟨r⟩
    ∑t∈S B p,w B p t*(p:qL)^e (tag B p t) v else 0):
  ∃B≥B₀,Adm λp=>if r:p.Prime then
   let _:Qp p:=⟨r⟩
   ∑t∈S B p with P (tag B p t),w B p t*G p (tag B p t) else 0:=by
 classical
 let f (u:Θ):=e u.1
 obtain⟨v,d,c,b⟩:=B10 R f k (λu=>g u.1)
  (λu=>Q u.1) (λu=>o u.1)
 obtain⟨B,hB,hv⟩:=((bV B₀).and
  (eventually_all.mpr λi=>h _ (d i) (c i))).exists
 let A:qF->Matrix Θ Θ qL:=λp=>Matrix.of λi j=>(p:qL)^f j (v i)
 let W (p:qF) (u:Θ):=if r:p.Prime then
   let _:Qp p:=⟨r⟩
   ∑t∈S B p with tag B p t=u.1,w B p t else 0
 have s:∀ᶠ p in A8,∀ [Qp p],∀F:D->qL,
   (∑t∈S B p,w B p t*F (tag B p t))= ∑u:Θ,W p u*F u.1:=by
  filter_upwards [hb B] with p htp r F
  rw[←bM htp,←sum_attach Θ];refine bA rfl λu _=> ?_;simp only [W,dif_pos r.out,bK]
  exact bA rfl λt ht=>by rw[(bB.mp ht).2]
 have x:∀u,Adm (λp=>W p u):=by
  refine J11 A W (λ_ _=>Adm.arg.zpow _)
   (G15 (λi j=>f j (v i)) b) ?_
  intro i;apply(hv i).congr
  filter_upwards [prime,s] with p r h
  let _:Qp p:=⟨r⟩
  simpa only [A,Matrix.of_apply,zM,dif_pos r] using
   h (λu=>(p:qL)^e u (v i))
 refine⟨B,hB,(Adm.sum (univ.filter λu:Θ=>P u.1) (λu _=>(x u).mul (n u.1))).congr ?_⟩
 filter_upwards [prime,s] with p r h
 let _:Qp p:=⟨r⟩
 simpa only [bF,mul_ite,xP,dif_pos r] using
  (h (λu=>if P u then G p u else 0)).symm
end
end B1
end
section
namespace Meas
open Filter AA Cj
open scoped Classical
abbrev I:=Slot Dk
abbrev EL:=I×I
abbrev DS:=qP 15 ⊕ qP 15
instance BX:qK I:=zU _
instance K24:zE I:=LinearOrder.lift' (kK I) (kK I).injective
def mon(s:EL):=s.1.1+s.2.1
abbrev Af:=zJ mon
def π:EL->Af:=xA mon
lemma onto:vA π:=kR
def x:I:=Ad none
def y (i:DS):I:=Ad (some i)
def Ev:qP 3 ⊕ DS->I:=wS (λ_=>x) y
def mult(j:I):qF:=qD {i// Ev i=j}+if j=base then 1 else 0
def DW(i:DS):=π (x,y i)
def cube(i j:DS):=π (x,pair (some i) (some j))
abbrev QF:DS->qF:=wS (λ_=>1) (λ_=>2)
def Dc(u:Af->qY):Prop:=(∀i,u (DW i)+QF i=3)∧(∀i,u (cube i i)=QF i)∧Incid.AH (λi j=>u (cube (.inl i) (.inr j))=1)
structure Item(p:qF) where
 r:qP 46
 obj:A6 (r.1+33) p
 A1:I->(qB p)ˣ
def DF{p:qF}(z:Item p):Prop:=vN z.A1∧(∀i,AX _ p z.obj (z.A1 i)=mult i)∧(∀a,a∉zJ z.A1->AX _ p z.obj a=0)
def C4{p:qF}(z:Item p)(s:EL):=z.A1 s.1*z.A1 s.2
def Bg(p:qF)[Qp p]{G:Type}[qN G](g:qJ G)(a:(qB p)ˣ):qY:=vZ (qB p) (vG (A5.pull (qB p) g-(a:qB p)•uS))
def B9(p:qF)(z:Item p)(i:Af):qY:=if j:p.Prime then @Bg p ⟨j⟩ _ z.obj.out.1.2 (AG z.obj.out) (C4 z (Function.surjInv onto i)) else 0
lemma Ge{p:qF}(z:Item p)(h:Aw z.A1)(i j:EL)(e:π i=π j):C4 z i=C4 z j:=(h i.1 i.2 j.1 j.2).mpr (qC jD e)
end Meas
end
section
namespace B1
open Finset Function Filter
section
variable{κ:Type*}[qK κ][zE κ]
def AL(P:κ->κ->qF)(l:κ->qY)(m:κ->qF):qY:=∑i,((∑j,(if i<j then (P i j:qY) else 0)*(m j:qY))*(m i:qY)+(P i i:qY)*((m i).choose 2:qY)+l i*(m i:qY))
lemma Mn(P:κ->κ->qF)(l:κ->qY)(i:κ)(n:qF):AL P l (jP i n)=(P i i:qY)*(n.choose 2:qY)+l i*(n:qY):=by
 unfold AL;rw[bN i (bI i)]
 ·simp[xM,apply_ite Nat.cast,mul_ite]
 ·intro j _ k;simp[xM,k]
lemma NK(P:κ->κ->qF)(l:κ->qY)(i j:κ)(h:i<j):AL P l (jP i 1+jP j 1)=(P i j:qY)+(l i+l j):=by
 let v:κ->qF:=jP i 1+jP j 1;let b(f:κ->qY):(∑a,f a*(v a:qY))=f i+f j:=by simp[v,xM,apply_ite Nat.cast,mul_add,mul_ite,bC]
 let c(a:κ):(v a).choose 2=0:=by
  apply Nat.choose_eq_zero_of_lt;simp only[v,yS,xM];split_ifs<;>simp_all
 change AL P l v=_;simp only[AL,c,uI,xP,jB];rw[bC,b,b,b,b];simp[h,h.not_gt]
lemma Ry{P Q:κ→κ->qF}{l k:κ->qY} (g:∀i j,P i j=P j i) (e:∀i j,Q i j=Q j i) (h:AL P l=AL Q k):P=Q∧l=k:=by
 have b(i):l i=k i:=by simpa[Mn] using zB h (jP i 1)
 have a(i j)(d:i<j):P i j=Q i j:=by
  have c:=zB h (jP i 1+jP j 1);rw[NK P l i j d,NK Q k i j d,b i,b j] at c;omega
 refine⟨?_,funext b⟩;funext i j
 rcases lt_trichotomy i j with d|rfl|d
 ·exact a _ _ d
 ·simpa[Mn,b] using zB h (jP i 2)
 ·rw[g,e,a j i d]
open MvPolynomial in
def KD(P:κ->κ->qF)(l:κ->qY):MvPolynomial κ qL:=∑i,((∑j,C (if i<j then (P i j:qL) else 0)*X j)*X i+C (P i i:qL)*(X i*(X i-1)*C (1/2))+C (l i:qL)*X i)
lemma S9(P:κ→κ->qF)(l:κ->qY)(m:κ->qF):kY (λa=>(m a:qL)) (KD P l)=(AL P l m:qL):=by
 simp[KD,AL,apply_ite Int.cast,uD]
 apply bA rfl;intro i _;ring
abbrev JA(κ:Type*):=(κ->κ->qF)×(κ->qY)
variable{T:qF->Type*}(A:∀p,qH (T p))(tag:∀p,T p->JA κ)(w:∀p,T p->qL)
open scoped Classical
def Kt(P:κ->κ->qF)(m:κ->qF)(p:qF):qL:=(∑i∈A p with (tag p i).1=P,
  w p i*(p:qL)^AL (tag p i).1 (tag p i).2 m)/
   ∏j,AE.G p (m j)
set_option maxHeartbeats 850000 in
lemma RW (hb:∃B:qF,∀ᶠ p in A8,∀t∈A p,(∀i j,(tag p t).1 i j=(tag p t).1 j i) ∧(∀i j,(tag p t).1 i j<=B)∧(∀i,((tag p t).2 i).natAbs<=B)) (h:∀m:κ->qF,(∀a,0 < m a)->vN m→
   Adm (λp=> ∑i∈A p,w p i*(p:qL)^AL (tag p i).1 (tag p i).2 m)) (P:κ→κ->qF) (m:κ->qF):Adm (Kt A tag w P m):=by
 obtain⟨B,hB⟩:=hb
 let S:=(Icc (α:=JA κ) (0,λ_=> -(B:qY)) (λ_ _=>B,λ_=>B)).filter λt=> ∀i j,t.1 i j=t.1 j i
 have k:∀t∈S,∀i j,t.1 i j=t.1 j i:=λ_ ht=>(bB.mp ht).2
 have b:∀ᶠ p in A8,∀t∈A p,tag p t∈S:=by
  filter_upwards [hB] with p g t ht
  obtain⟨c,hmat,hlin⟩:=g t ht
  refine bB.mpr ⟨mem_Icc.mpr ⟨⟨λ_ _=>uC _,?_⟩,hmat,?_⟩,c⟩<;>intro i<;>dsimp<;>have:=hlin i<;>omega
 have d:vN (λt:S=>AL t.val.1 t.val.2):=by
  intro i j hij;obtain⟨g,hq⟩:=Ry (k _ i.2) (k _ j.2) hij;exact qV (zI g hq)
 obtain⟨_,_,hc⟩:=Ms 0 0 (λ_ p _=>T p) (λ_ p _=>A p)
  (λ_ p _=>tag p) (λ_ p _=>w p) S (λt=>AL t.1 t.2) d
  (by simp[AL]) (λt=>KD t.1 t.2) (λ_=>S9 _ _)
  (λt=>t.1=P) (λp t=>(p:qL)^AL t.1 t.2 m) (λ_=>Adm.arg.zpow _)
  (λ_=>b.mono λp g _=>g)
  (λv hv hvi=>Eventually.of_forall λ_=>(h v hv hvi).congr
   (prime.mono λp g=>(by simp only [dif_pos g])))
 apply Adm.div _ (Adm.prod univ λj _=>Adm.prod (range (m j))
  λi _=>(Adm.arg.pow (m j)).sub (Adm.arg.pow i))
 exact hc.congr (prime.mono λp g=>by simp only [dif_pos g];congr 2)
end
end B1
end
section
namespace BI
open Finset Filter AA
variable{κ β:Type}
def EG(m:κ->qF)(M:β->qF)(l:κ->β):Prop:=vN l∧(∀i,M (l i)=m i)∧∀a∉zJ l,M a=0
def DX[qK κ](n:qF)(m:κ->qF)(p:qF)(o:A6 n p):qH (κ->(qB p)ˣ):=by
 classical
 exact if a:p.Prime then
  let _:Qp p:=⟨a⟩
  univ.filter (EG m (AX n p o))
 else ∅
lemma FI[qK κ]{n:qF}{m:κ->qF}{p:qF}[Qp p]
  {o:A6 n p} {l:κ->(qB p)ˣ}:
  l∈DX n m p o↔ EG m (AX n p o) l:=by
 classical
 simp[DX,dif_pos (qU:p.Prime),bB,bI,EG]
lemma Na[qK κ]{n:qF}{m:κ->qF}{p:qF}[Qp p]{o:A6 n p}{l:κ->(qB p)ˣ}(j:l∈DX n m p o):∑i,m i= ∑a∈A1 p,AX n p o a:=by
 let h:=FI.mp j;rw[CB];refine Eq.trans ?_ (sum_subset (subset_univ (univ.image l)) λa _ k=>
  h.2.2 a λ⟨i,q⟩=>k (bQ.mpr ⟨i,bI _,q⟩));rw[sum_image h.1.injOn];exact bA rfl λi _=>(h.2.1 i).symm
def mass[qK κ](n:qF)(m:κ->qF)(p:qF):qL:=∑o∈B6 n p,∑_l∈DX n m p o,AB n p o
section
variable[qK κ]{n:qF}(m:κ->qF) (hm:∀i,0 < m i) (hi:vN m) (hs:∑i,m i<=n+1)
include hm hi hs in
lemma Kk (c:∀n,∀v:BM.BJ n,Adm (AA.mass v)):Adm (mass n m):=by
 classical
 let v:=BM.Dn n univ m;apply(c n v).congr;refine Bn.mpr ⟨1,one_pos,0,?_⟩;intro p _ d _;let _:Qp p:=⟨d⟩;rw[AA.mass,BM.mass,bF,mass,CB]
 refine bA rfl λo _=> ?_;let M:=AX n p o
 have hb:∑a,M a<=n+1:=by simpa[CB] using Gy n p o
 have hcard(l:κ->(qB p)ˣ) (g:l∈DX n m p o):BM.Dn n univ M=v:=by
  obtain⟨r,hf,hz⟩:=FI.mp g;refine(BM.Mr hb v).mpr λi=> ?_;rw[show(v i).val=_ from BM.G5 hs i];symm
  refine card_bij (λj _=>l j)
   (λj hj=>bB.mpr ⟨bI _,(hf j).trans (bB.mp hj).2⟩)
   (λ_ _ _ _ h=>r h) ?_
  intro a ha;have s:M a=i.1+1:=(bB.mp ha).2
  have w:a∈zJ l:=by_contra λh=>by have x:M a=0:=hz a h;omega
  obtain⟨j,rfl⟩:=w;exact⟨j,bB.mpr ⟨bI _,(hf j).symm.trans s⟩,rfl⟩
 by_cases h:BM.Dn n univ M=v
 ·rw[WE h]
  have H (k:qF) (y:0<k) (z:k<=n+1):
    (univ.filter λa=>M a=k).card=(univ.filter λi=>m i=k).card:=by
   let i:qP (n+1):=⟨k-1,by omega⟩
   have A:=((BM.Mr hb v).mp h i).trans (BM.G5 hs i);rwa[show i.1+1=k from zW y] at A
  have hx(i:κ):∃a,∀b,M b=m i↔ b=a:=by
   have B:=H _ (hm i) ((bS (f:=m) (λ_ _=>uC _) (bI i)).trans hs)
   rw[show(univ.filter λj=>m j=m i)={i} by ext;simp[hi.eq_iff],card_singleton] at B
   obtain⟨a,e⟩:=card_eq_one.mp B
   exact⟨a,λb=>by simpa using (qC (b∈ ·) e).to_iff⟩
  choose l g using hx;have f (i):M (l i)=m i:=(g i _).mpr rfl
  have w:DX n m p o={l}:=by
   ext t;rw[FI,mem_singleton];refine⟨λs=>funext λi=>(g i _).mp (s.2.1 i),?_⟩;rintro rfl
   refine⟨λi j h=>hi (by rw[←f,←f,h]),f,?_⟩
   intro a ha;apply Nat.eq_zero_of_not_pos;intro h;have u:=H (M a) h ((bS (f:=M) (λ_ _=>uC _) (bI a)).trans hb)
   have D:(univ.filter λi=>m i=M a).Nonempty:=card_pos.mp (by rw[←u];exact card_pos.mpr ⟨a,by simp⟩)
   obtain⟨i,d⟩:=D
   exact ha ⟨i,((g i a).mp (bB.mp d).2.symm).symm⟩
  rw[w,sum_singleton]
 rw[wT h,ZT];exact bL λl g=>(h (hcard l g)).elim
end
end BI
end
section
namespace L0
open Finset Filter B1
def GU{κ:Type}[qK κ][zE κ] (_r:qF) (_P:κ→κ->qF) (_m:κ->qF) (f:qF->qL):Prop:=
 (∀n,∀v:BM.BJ n,Adm (AA.mass v))→Adm f
lemma Kk (k:∀n,∀v:BM.BJ n,Adm (AA.mass v)) {κ:Type} [qK κ][zE κ] {r:qF} {P:κ→κ->qF} {m:κ->qF} {f:qF->qL} (h:GU (κ:=κ) r P m f):Adm f:=by
 exact h k
section
open AE
def Dr(p m h z:qF):qL:=if h<=m then 1/(G p (m-h)*(p:qL)^((m-h)*z)) else 0
lemma W20{p:qF}(j:2<=p)(h s:qF):G p (h+s)=((p:qL)^((h+s)*h)*∏a∈range h,(1-(p:qL)^((a:qY)-((h+s:qF):qY))))*((p:qL)^(h*s)*G p s):=by
 let k:=DG j;let o(n u:qF):(p:qL)^(n*u)= ∏_a∈range u,(p:qL)^n:=by rw[prod_const,card_range,jY]
 unfold G;rw[bU];congr 1
 ·rw[o (h+s) h,←bD];refine bH rfl λa q=> ?_;rw[WF,zT,zpow_sub₀ k,fG,fG];simp[mul_div_cancel₀ _ (cU _ k)]
 ·rw[o h s,←bD];refine bH rfl λa q=> ?_;simp[WF,zF]
lemma S2{p:qF}(j:2<=p)(m h z:qF):Dr p m h z*G p m=(p:qL)^((h:qY)*z-(h:qY)^2+(2*(h:qY)-z)*m)*∏a∈range h,(1-(p:qL)^((a:qY)-(m:qY))):=by
 by_cases k:h<=m
 ·obtain⟨s,rfl⟩:=ZF k;rw[Dr,WE k,ZE,W20 j h s]
  let b:(h:qY)*z-(h:qY)^2+(2*(h:qY)-z)*((h+s:qF):qY)=
    (((h+s)*h:qF):qY)+((h*s:qF):qY)-((s*z:qF):qY):=by push_cast;ring
  let c:=DG j;let d:=DC j s;rw[b,zpow_sub₀ c,fK c,fG,fG,fG];field_simp
 ·let g:(∏a∈range h,(1-(p:qL)^((a:qY)-(m:qY))))=0:=
   bT (mem_range.mpr (not_le.mp k)) (by simp)
  rw[Dr,wT k,xE,g,xP]
end
structure Core(κ:Type) where
 P:κ->κ->qF
 linear:κ->qY
 height:κ->qF
 shear:κ->qF
 AB:qL
namespace Core
variable{κ:Type}
def Ch(c:Core κ)(B:qF):Prop:=(∀i j,c.P i j=c.P j i)∧(∀i j,c.P i j<=B)∧(∀i,(c.linear i).natAbs<=B)∧(∀i,c.height i<=B)∧(∀i,c.shear i<=B)
def Aq(c:Core κ)(i:κ):qY:=2*(c.height i:qY)-c.shear i
def BE(c:Core κ)(i:κ):qY:=(c.height i:qY)*c.shear i-(c.height i:qY)^2
abbrev Ex(κ:Type):=Σ _:κ,qF
variable[qK κ]
def Er(R:Core κ):qH (Ex κ):=univ.sigma (λi=>range (R.height i))
lemma R13{R:Core κ}{B:qF}(h:R.Ch B):R.Er.card<=xH κ*B:=by
 rw[Er,card_sigma];simpa using (bO (s:=univ) (f:=R.height) (g:=λ_=>B)
  (λi _=>h.2.2.2.1 i))
variable[zE κ]
def B2(c:Core κ)(m:κ->qF)(p:qF):qL:=c.AB*(p:qL)^AL c.P c.linear m*∏i,Dr p (m i) (c.height i) (c.shear i)
omit [qK κ] in
def loss(s:qH (Ex κ))(i:κ):qY:=∑a∈s,if i=a.1 then 1 else 0
def tag(R:Core κ)(s:qH (Ex κ)):JA κ:=(R.P,λi=>R.linear i+R.Aq i-loss s i)
def coeff (R:Core κ)(p:qF)(s:qH (Ex κ)):qL:=R.AB*(p:qL)^(∑i,R.BE i)* ∏a∈s,(-(p:qL)^a.2)
lemma Q19{R:Core κ}{B:qF}(hb:R.Ch B){s:qH (Ex κ)}(k:s∈R.Er.powerset):(∀i j,(R.tag s).1 i j=(R.tag s).1 j i)∧(∀i j,(R.tag s).1 i j<=4*B+xH κ*B)∧∀i,((R.tag s).2 i).natAbs<=4*B+xH κ*B:=by
 refine⟨hb.1,λi j=>(hb.2.1 i j).trans (by omega),?_⟩
 intro i;let b:=hb.2.2.1 i;let c:=((bR s (λa=>i=a.1)).trans
  (card_le_card (mem_powerset.mp k))).trans (R13 hb);have:=hb.2.2.2.1 i;have:=hb.2.2.2.2 i;simp only[tag,Aq,loss,sum_boole];omega
omit [qK κ][zE κ] in
lemma E11(s:qH (Ex κ))(m:κ->qF){p:qF}(j:(p:qL)≠0):(∏a∈s,(-(p:qL)^((a.2:qY)-(m a.1:qY))))=(∏a∈s,(-(p:qL)^a.2))/(p:qL)^(∑a∈s,(m a.1:qY)):=by rw[←wZ,fG,←prod_pow_eq_pow_sum,←prod_div_distrib];simp[zpow_sub₀ j,neg_div]
lemma Qr(c:Core κ)(m:κ->qF){p:qF}(j:2<=p):c.B2 m p*(∏i,AE.G p (m i))= ∑s∈c.Er.powerset,c.coeff p s*(p:qL)^AL (c.tag s).1 (c.tag s).2 m:=by
 let k:=AE.DG j
 let b:(∏i,Dr p (m i) (c.height i) (c.shear i))*
   (∏i,AE.G p (m i))=
    (p:qL)^(∑i,(c.BE i+c.Aq i*(m i:qY)))*
    ∏a∈c.Er,(1+(-(p:qL)^((a.2:qY)-(m a.1:qY)))):=by
  rw[←bD,←B1.Hp _ k,Er,prod_sigma,←bD];exact bH rfl λi _=>by simpa only[fQ,BE,Aq] using S2 j (m i) (c.height i) (c.shear i)
 unfold B2;rw[qS,b,prod_one_add,bG,bG];refine bA rfl λs _=> ?_
 let g:AL c.P c.linear m+(∑i,(c.BE i+c.Aq i*(m i:qY))) -
   (∑a∈s,(m a.1:qY))=(∑i,c.BE i)+AL (c.tag s).1 (c.tag s).2 m:=by
  let h:(∑i,loss s i*(m i:qY))= ∑a∈s,(m a.1:qY):=by simp only[loss,bK];rw[bE];simp[ite_mul]
  simp only[tag,AL,sub_mul,add_mul,bC,bJ,h];ring
 rw[E11 s m k,coeff];let e:=qC (λd:qY=>(p:qL)^d) g;simp only[zpow_sub₀ k,fK k] at e;linear_combination c.AB*(∏a∈s,(-(p:qL)^a.2))*e
end Core
section
open scoped Classical
variable{κ:Type}[qK κ][zE κ]{T:qF->Type}(I:∀p,qH (T p))(C:∀p,T p->Core κ)
abbrev A7(T κ:Type):=Σ _:T,qH (Core.Ex κ)
def EP(p:qF):qH (A7 (T p) κ):=(I p).sigma λt=>(C p t).Er.powerset
def tag(p:qF)(z:A7 (T p) κ):JA κ:=(C p z.1).tag z.2
def coeff (p:qF)(z:A7 (T p) κ):qL:=(C p z.1).coeff p z.2
lemma GU.P20{r:qF}{P:κ→κ->qF}{m:κ->qF}{f:qF->qL} (hb:∃B:qF,∀ᶠ p in A8,∀t∈I p,(C p t).Ch B) (h:∀d:κ->qF,(∀i,0 < d i)→ BI.mass (r+(∑i,d i)-1) d=ᶠ[A8] λp=> ∑t∈I p,(C p t).B2 d p)
  (j:(λp=> ∑t∈I p with (C p t).P=P,(C p t).B2 m p) =ᶠ[A8] f):GU r P m f:=by
 intro k
 refine(RW (EP I C) (tag C) (coeff C) ?_ ?_ P m).congr ?_
 ·obtain⟨B,hB⟩:=hb
  refine⟨4*B+xH κ*B,?_⟩
  filter_upwards [hB] with p hp z hz
  obtain⟨k,hs⟩:=mem_sigma.mp hz;exact Core.Q19 (hp z.1 k) hs
 ·intro d hd hi
  apply((BI.Kk (n:=r+(∑i,d i)-1) d hd hi (by omega) k).mul
   (Adm.prod univ λi _=>Adm.prod (range (d i)) λj _=>(Adm.arg.pow (d i)).sub (Adm.arg.pow j))).congr
  filter_upwards [h d hd,(bV 2).filter_mono Ak] with p he hp
  unfold EP;rw[he,bK,sum_sigma];exact bA rfl λt _=>Core.Qr (C p t) d hp
 ·refine EventuallyEq.trans ?_ j
  filter_upwards [(bV 2).filter_mono Ak] with p hp
  have b:(∏i,AE.G p (m i))≠0:=
   prod_ne_zero_iff.mpr (λi _=>AE.DC hp _)
  unfold Kt EP;rw[div_eq_iff b,bK,bF,bF,sum_sigma];refine bA rfl λt _=> ?_
  by_cases k:(C p t).P=P
  ·simp only [tag,Core.tag,k,ite_true]
   simpa only [coeff,Core.tag,k] using (Core.Qr (C p t) m hp).symm
  ·simp[tag,Core.tag,k]
end
end L0
end
section
section
open Filter Meas
def LM(v:Meas.Af->qF)(i j:Meas.I):qF:=v (Meas.π (i,j))
lemma RN(rows:E3.HJ)(j:(∀n,∀v:BM.BJ n,Adm (AA.mass v))->False):EventualFailure:=by
 let h:¬ ∃ᶠ n in atTop,Adm (Gj n):=λt=>j (E3.SK rows t);let⟨b,hb⟩:=eventually_atTop.mp (not_frequently.mp h);refine⟨b,?_⟩;intro n j M u P Q w B;by_contra! y;apply hb n j;refine⟨P,Q,w,?_⟩
 filter_upwards [Cr w,show ∀ᶠ (p:qF) in A8,
   B<=p∧TF p∧p≡1 [MOD M] from
   Bn.mpr ⟨M,u,B,λ_ k o q=>⟨k,o,q⟩⟩] with p hq hp
 exact y p hp.1 hp.2.1 hp.2.2 hq
end
end
section

-- Count marked extensions with the prescribed data.
namespace AY
open Finset Module AE
open scoped Classical
variable{ι:Type*}(k:Type*)[vE k]
abbrev DQ(H:ι->Type*)[∀i,qW (H i)][∀i,qZ k (H i)](c:ι->qF):=∀i, {x:qP (c i)->H i// fC k x}
abbrev FQ(Q:Type*)(c:ι->qF):=Q×(∀i,cD (qP (c i)) k)
abbrev D4(S:ι->Type*)(c:ι->qF):=∀i,qP (c i)->S i
section
variable{H V:ι->Type*}[∀i,qW (H i)][∀i,qZ k (H i)][∀i,qW (V i)][∀i,qZ k (V i)]{c:ι->qF}
def Sz(U:∀i,qG k (H i)):{x:DQ k H c// ∀i j,(x i).val j∈U i}≃DQ k (λi=> ↥(U i)) c where
 toFun x i:=⟨λj=>⟨(x.val i).val j,x.2 i j⟩,LinearIndependent.of_comp (U i).subtype (x.val i).2⟩
 invFun x:=
  ⟨λi=>⟨(U i).subtype∘(x i).val,
   (x i).2.map' (U i).subtype (LinearMap.ker_eq_bot.mpr (U i).subtype_injective)⟩,
   λi j=>((x i).val j).2⟩
 left_inv _:=rfl
 right_inv _:=rfl
abbrev Lk(A:DQ k H c->∀i,qG k (V i)):={x:DQ k H c// ∀i,A x i=⊥}
variable[qK k][qK ι][uG ι][∀i,qI (H i)][∀i,qI (V i)][∀i,qK (qG k (V i))]
lemma L18(A:∀i,qG k (V i)):(∑Y:∀i,qG k (V i),if ∀i,Y i<=A i then∏i,mu (xH k) (vZ k (Y i)) else 0)=if ∀i,A i=⊥ then 1 else 0:=by
 let f(i:ι)(U:qG k (V i)):=if U<=A i then mu (xH k) (vZ k U) else 0
 let h(i:ι):(∑U,f i U)=if A i=⊥ then 1 else 0:=by
  unfold f;rw[←bF,sum_subtype (p:=λU=>U<=A i) _ (λ_=>by simp)]
  exact N19 k _ (A i)
 let j:=Fintype.prod_sum f;simp_rw[h] at j;simp only[f,Fintype.prod_ite_zero,prod_const_one] at j;exact j.symm
omit [uG ι] in
lemma N1(Q:Type*)(c:ι->qF):(qD (FQ k Q c):qL)=(qD Q:qL)* ∏i,G (xH k) (c i):=by
 rw[jS,wO,vF,ZB];exact qC (_* ·) (bH rfl (λi _=>F21 k (c i)))
omit [vE k][uG ι] in
lemma KZ(S:ι->Type*)(c e:ι->qF)(j:∀i,qD (S i)=xH k^e i):(qD (D4 S c):qL)= ∏i,(xH k:qL)^(c i*e i):=by rw[wO,ZB];refine bH rfl λi _=> ?_;rw[vJ,zK,j,←jY,yR,ZR]
lemma Bv(Q:Type*)(S:ι->Type*)(e:ι->qF) (b:∀i,qD (S i)=xH k^e i) (A:DQ k H c→ ∀i,qG k (V i)) (U:(∀i,qG k (V i))→ ∀i,qG k (H i)) (d:∀(x:DQ k H c) Y,(∀i,Y i<=A x i) ↔∀i j,(x i).val j∈U Y i):
  ((qD (Lk k A):qL)/qD (FQ k Q c))/qD (D4 S c)= ((1:qL)/qD Q) * ∑Y:∀i,qG k (V i),∏i,mu (xH k) (vZ k (Y i)) *(xH k:qL)^(-((c i:qY)*(e i:qY))) *coeff (xH k) (vZ k (U Y i)) (c i):=by
 let:=zU (DQ k H c)
 rw[N1 k Q,KZ k S c e b,jG,zZ,TH,wZ]
 simp only [apply_ite Nat.cast,wY,uI]
 simp_rw[←L18 k]
 rw[bE,sum_div,sum_div,bG];refine bA rfl λY _=> ?_
 have g:(qD {x:DQ k H c// ∀i,Y i<=A x i}:qL)=
   ∏i,Bm (xH k) (vZ k (U Y i)) (c i):=by
  rw[zG ((cO (Equiv.refl _) (λx=>d x Y)).trans
   (Sz k (U Y))),wO,ZB]
  exact bH rfl (λi _=>H2 k (U Y i) (c i))
 rw[jG,zZ] at g
 rw[←bF,Finset.sum_const,fP,g]
 simp only [coeff,zpow_neg,←vF,fG,bD,prod_div_distrib,prod_inv_distrib];ring
end
section
open A5
variable{G:Type*}[qN G](p:qF)[Qp p](g:qJ G)(a b:(qB p)ˣ)
def AF:=zQ ↥(Top.C p g b)
instance:qW (AF p g b):=let _:fT ↥(Top.C p g b):={ (inferInstance:qN ↥(Top.C p g b)) with
   mul_comm:=λx y=>qV
    (qQ.mp (Top.Ca p g b (Top.CS p g b y.2)) x) }
 inferInstanceAs (qW (zQ ↥(Top.C p g b)))
instance:qZ (qB p) (AF p g b):=cN (λx=>qV ((Top.Aa p g b).mp (Top.CS p g b x.toMul.2)).2.1)
instance [qI G]:qI (AF p g b):=inferInstanceAs (qI (zQ ↥(Top.C p g b)))
variable{p g a b}
def elt(y:AF p g b):G:=y.toMul.1
lemma Ep(y:AF p g b):elt y∈Top.C p g b:=y.toMul.2
def Jv(u:H g a):Ai g a:=(EQ g a u).choose
def image(u:H g a)(b:(qB p)ˣ):qG (qB p) (AF p g b):=
 let d:=Jv u;let L:=(Top.Z p d.lift b).map d.proj
 wE p ({
  carrier:={y | elt y∈L}
  zero_mem':=L.one_mem
  add_mem':=λj k=>L.mul_mem j k
  neg_mem':=λj=>L.inv_mem j
 }:TP (AF p g b))
lemma bQ(d:Ai g a)(y:AF p g b):y∈image (B5 d) b↔ elt y∈(Top.Z p d.lift b).map d.proj:=by
 obtain⟨e⟩:=(F9 d (Jv (B5 d))).mp (EQ g a _).choose_spec
 change elt y∈(Top.Z p (Jv (B5 d)).lift b).map (Jv (B5 d)).proj ↔ _
 rw[←Top.HO p b (g:=d.lift) (g':=(Jv (B5 d)).lift) e.1 e.2.2.2,
  Subgroup.map_map,show (Jv (B5 d)).proj.comp e.1.toMonoidHom=d.proj from MonoidHom.ext e.2.1]
variable(g a)
def zAt{k:Type*}[vE k](g:qJ G)(a:kˣ)(x y:G):AS g a→ₗ[k] k where
 toFun m:=m.1.1.1 x y
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def tAt{k:Type*}[vE k](g:qJ G)(a:kˣ)(x:G):AS g a→ₗ[k] k where
 toFun m:=m.1.2.1 x
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def LU(x:G)(n:qF):AS g a→ₗ[qB p] qB p:=∑i∈range n,zAt g a (x^i) x
def Ks(y:AF p g b):qG (qB p) (AS g a×qB p):=
 let f:=LinearMap.fst (qB p) (AS g a) (qB p);let l:=LinearMap.snd (qB p) (AS g a) (qB p);let x:=elt y
 (⨅z:G,vG ((zAt g a x z-zAt g a z x).comp f)) ⊓
 (vG ((LU g a x p).comp f)⊓vG (((a:qB p)-b.1)•l -
  (LU g a x (b:qB p).val-tAt g a x).comp f))
def PZ(y:AF p g b):qG (qB p) (H g a):=(Ks g a y).map (((vQ (AM g a)).mkQ).comp (LinearMap.fst _ _ _))
variable{g a}
lemma N7(y:AF p g b)(u:H g a):u∈PZ g a y↔y∈image u b:=by
 let o(m:AS g a):(∃v,(m,v)∈Ks g a y)↔
   y∈image (B5 (CL g a m)) b:=by
  let d:=CL g a m
  let h:elt y∈(Top.Z p d.lift b).map d.proj↔
    ∃v,(⟨elt y,v⟩:d.A2)∈Top.Z p d.lift b:=by
   constructor
   ·rintro⟨⟨z,v⟩,q,k⟩;exact⟨v,k▸q⟩
   ·exact λ⟨v,j⟩=>⟨⟨_,v⟩,j,rfl⟩
  rw[bQ,h];simp only[C11 p g a b d (elt y) (Top.CS p g b (Ep y)),
   Ks,Submodule.mem_inf,yV,vP,LinearMap.comp_apply,
   LinearMap.sub_apply,jI,wL,LU,LinearMap.sum_apply];rfl
 constructor
 ·rintro⟨⟨m,v⟩,h,rfl⟩;exact(o m).mp ⟨v,h⟩
 obtain⟨m,rfl⟩:=(vQ (AM g a)).mkQ_surjective u;intro h;let⟨v,j⟩:=(o m).mpr h;exact⟨(m,v),j,rfl⟩
end
section
open A5
variable{G:Type*}[qN G]{p:qF}[Qp p](g:qJ G)(w:ι->(qB p)ˣ)(c:ι->qF)
abbrev Data:=DQ (qB p) (λi=>H g (w i)) c
def D5(x:Data g w c)(i:ι):qG (qB p) (AF p g (w i)):=⨅j, ⨅l,image ((x j).val l) (w i)
def BR(Y:∀i,qG (qB p) (AF p g (w i)))(j:ι):qG (qB p) (H g (w j)):=⨅i, ⨅y:Y i,PZ g (w j) y.val
lemma Sa(x:Data g w c)(Y:∀i,qG (qB p) (AF p g (w i))):(∀i,Y i<=D5 g w c x i) ↔ ∀j l,(x j).val l∈BR g w Y j:=by
 simp only [BR,yV,N7,D5,SetLike.le_def]
 exact⟨λh j l i y=>h i y.2 j l,λh i y d j l=>h j l i ⟨y,d⟩⟩
abbrev DY(i:ι):= ↥(vG (AM g (w i)))
lemma G16[qI G](i:ι):qD (DY g w i)=xH (qB p)^Top.e p g (w i):=by
 rw[jK (K:=qB p),CH,
  jG]
abbrev AZ:= ↥(Subgroup.centralizer ({g}:Set (qJ G)))
abbrev Dj:=Lk (qB p) (D5 g w c)
variable[qI G][qK ι][uG ι]
instance X23(a:(qB p)ˣ):qI (H g a):=by let _:qI (AS g a):=inferInstanceAs (qI ↥(vG (AR g a)));exact Finite.of_surjective _ (vQ (AM g a)).mkQ_surjective
instance F24(a:(qB p)ˣ):qK (qG (qB p) (AF p g a)):=zU _
lemma E17:((qD (Dj g w c):qL)/qD (FQ (qB p) (AZ g) c))/qD (D4 (DY g w) c)=((1:qL)/qD (AZ g))*∑Y:∀i,qG (qB p) (AF p g (w i)),∏i,mu p (vZ (qB p) (Y i))*(p:qL)^(-((c i:qY)*(Top.e p g (w i):qY)))*coeff p (vZ (qB p) (BR g w Y i)) (c i):=by
 simpa[ZJ] using
  Bv (qB p) (AZ g) (DY g w) (λi=>Top.e p g (w i))
   (G16 g w) (D5 g w c) (BR g w) (Sa g w c)
end
end AY
end
section
namespace B1
open Finset Filter Function
open scoped Classical
variable{C:Type}[qK C]
def linear(u:C->qY)(m:C->qF):=∑i,(m i:qY)*u i
end B1
end
section

-- Recover the kernel and account for automorphisms of an extension.
namespace A5
variable{G ι k:Type*}[qN G][vE k]{g:qJ G}{b:ι->kˣ}
def AJ(b:ι->kˣ):(ι->k) ≃+ (ι->k):=AddEquiv.piCongrRight λi=>scalar (b i)
@[simp] lemma R23(b:ι->kˣ)(v:ι->k)(i:ι):AJ b v i=(b i:k)*v i:=rfl
lemma Ji[uG ι](b:ι->kˣ)(i:ι):AJ b (jP i 1)=(b i:k)•(jP i 1:ι->k):=by
 funext j;by_cases h:j=i
 ·subst j;rfl
 ·simp[yI h]
abbrev CN(g:qJ G)(b:ι->kˣ):=Pair g (AJ b)
def BZ(c:CN g b)(i:ι):Ai g (b i):=c.Hl (vB (λv=>v i) (λ_ _=>rfl)) (λ_=>rfl)
def DA(c:CN g b):(i:ι)->H g (b i):=λi=>B5 (BZ c i)
def PS(g:qJ G)(b:ι->kˣ)(f:∀i,Ai g (b i)):CN g b:={
  z:=λx y i=>(f i).z x y
  t:=λx i=>(f i).t x
  z_one_left:=λx=>funext λi=>(f i).z_one_left x
  z_one_right:=λx=>funext λi=>(f i).z_one_right x
  t_one:=funext λi=>(f i).t_one
  cocycle:=λx y w=>funext λi=>(f i).cocycle x y w
  lift_eq:=λx y=>funext λi=>(f i).lift_eq x y }
def RM(c d:CN g b):{r:G->ι->k// Pair.EC c d r}≃((i:ι)->{r:G->k// Pair.EC (BZ c i) (BZ d i) r}) where
 toFun r i:=⟨λx=>r.1 x i,zB r.2.1 i,
  λx y=>zB (r.2.2.1 x y) i,
  λx=>zB (r.2.2.2 x) i⟩
 invFun r:=⟨λx i=>(r i).val x,funext λi=>(r i).2.1,
  λx y=>funext λi=>(r i).2.2.1 x y,
  λx=>funext λi=>(r i).2.2.2 x⟩
 left_inv _:=rfl
 right_inv _:=rfl
def JX(c d:CN g b):Pair.Iso c d≃((i:ι)->Pair.Iso (BZ c i) (BZ d i)):=(Pair.Fx c d).trans <| (RM c d).trans <| yN λ_=>(Pair.Fx _ _).symm
lemma M0(c d:CN g b):DA d=DA c↔ zS (Pair.Iso c d):=by
 rw[(JX c d).nonempty_congr]
 exact⟨λh=>⟨λi=>Classical.choice ((F9 _ _).mp (zB h i))⟩,λ⟨e⟩=>funext λi=>(F9 _ _).mpr ⟨e i⟩⟩
def Fb(c:CN g b)(i:ι):c.A2→*(BZ c i).A2 where
 toFun v:=⟨v.base,v.fiber i⟩
 map_one':=rfl
 map_mul' _ _:=rfl
lemma Jg(c:CN g b){v w:c.A2}(j:c.proj v=c.proj w)(h:∀i,Fb c i v=Fb c i w):v=w:=Pair.A2.ext j (funext λi=>qC Pair.A2.fiber (h i))
section
variable{p:qF}[Qp p]{b:ι->(qB p)ˣ}
lemma V14(c:CN g b)(a:(qB p)ˣ) (j:c.proj.ker<=Top.D p c.lift):(Top.C p c.lift a).map c.proj=Top.C p g a⊓ ⨅i,(Top.Z p (BZ c i).lift a).map (BZ c i).proj:=by
 rw[Top.K20 a (f:=c.proj) (g':=g) c.seq.rightHom_surjective (λ_=>rfl) j];ext x;rw[Subgroup.mem_inf,Subgroup.mem_inf,TX]
 refine and_congr_right λhx=> ?_
 constructor
 ·rintro⟨v,j,rfl⟩ i
  exact⟨Fb c i v,Top.ED p a (f:=Fb c i) (λv=>⟨⟨v.base,λ_=>v.fiber⟩,rfl⟩) (λ_=>rfl) ⟨v,j,rfl⟩,rfl⟩
 ·intro u
  choose w hw e using λi=>Subgroup.mem_map.mp (u i)
  let v:c.A2:=⟨x,λi=>(w i).fiber⟩
  have h i:=(Top.Aa _ _ _).mp (show Fb c i v∈Top.Z p (BZ c i).lift a from (show Fb c i v=w i from Pair.A2.ext (e i).symm rfl).symm ▸ hw i)
  have k:c.proj v∈Top.Z p g a:=Top.CS p g a hx
  obtain⟨d,hxp,hxa⟩:=(Top.Aa p g a).mp k
  refine⟨v,(Top.Aa _ _ _).mpr ⟨qQ.mpr ?_,?_,?_⟩,rfl⟩
  ·intro w
   apply Jg c
   ·rw[qT,qT,qQ.mp d]
   ·intro i
    rw[qT,qT,qQ.mp (h i).1]
  ·apply Jg c
   ·rw[zD,jE,hxp]
   ·intro i
    rw[zD,jE,(h i).2.1]
  ·apply Jg c
   ·rw[zD]
    exact hxa
   ·intro i
    rw[zD];exact(h i).2.2
end
section
open AY
variable{p:qF}[Qp p]{Ω:Type*}{w:Ω->(qB p)ˣ}{m:Ω->qF}
def AD(w:Ω->(qB p)ˣ)(m:Ω->qF):(Σ j,qP (m j))->(qB p)ˣ:=λi=>w i.1
abbrev Cs(g:qJ G)(w:Ω->(qB p)ˣ)(m:Ω->qF):=CN g (AD w m)
open scoped Classical
abbrev Cq(p:qF)(m:Ω->qF):=(Σ j,qP (m j))->qB p
abbrev DI(p:qF)(m:Ω->qF)(i:Ω):=qP (m i)->qB p
def part(i:Ω)(v:Cq p m):DI p m i:=λt=>v ⟨i,t⟩
def put(i:Ω)(x:DI p m i):Cq p m:=λz=>jP (M:=DI p m) i x z.1 z.2
lemma EE(i:Ω)(x:DI p m i):part i (put i x)=x:=by funext t;simp[part,put,Pi.single_eq_same]
lemma NL(c:Cs g w m)(i:Ω)(u:qP (m i)->qB p):c.incl (.ofAdd (put (m:=m) i u))∈Top.Z p c.lift (w i):=by
 let v:=put (m:=m) i u;rw[Top.Aa];refine⟨qQ.mpr (λz=>(c.central _ z).symm),?_,?_⟩
 ·let b:p•v=0:=by funext t;simp[fP]
  rw[←zD,←ofAdd_nsmul,b,ofAdd_zero,jE]
 ·let b:AJ (AD w m) v=(w i:qB p).val•v:=by
   funext ⟨j,k⟩;by_cases d:j=i
   ·subst j;simp[AD,fP]
   ·simp[AD,v,put,yI d]
  rw[c.GO,←zD,←ofAdd_nsmul,b]
def PK(k:vN w)(m:Ω->qF)(j:Ω):qP (m j)≃{i// AD w m i=w j}:=wF (λt=>⟨⟨j,t⟩,rfl⟩) ⟨ λ_ _ h=>sigma_mk_injective (β:=λj:Ω=>qP (m j)) (i:=j) (qC jD h),by
   rintro⟨⟨o,t⟩,h⟩;obtain rfl:o=j:=k h;exact⟨t,rfl⟩⟩
def Eo(j:Ω)(r:qP (m j)->qB p):Cq p m→+ qB p:=
 vB (λu=>∑t,r t*part j u t) (by simp[part,mul_add,kJ])
lemma Nc(w:Ω->(qB p)ˣ)(j:Ω)(r:qP (m j)->qB p)(u:Cq p m):Eo j r (AJ (AD w m) u)=scalar (w j) (Eo j r u):=by change∑t,r t*((w j:qB p)*part j u t)=(w j:qB p)*∑t,r t*part j u t;rw[Finset.mul_sum];exact vU rfl λ_ _=>WT _ _ _
lemma NE(c:Cs g w m)(j:Ω)(r:qP (m j)->qB p):B5 (c.Hl (Eo j r) (Nc w j r))= ∑t,r t•DA c ⟨j,t⟩:=by
 trans (vQ (AM g (w j))).mkQ (∑t,r t•(CL g (w j)).symm (BZ c ⟨j,t⟩));swap
 ·rw[map_sum];exact vU rfl λ_ _=>uJ _ _ _
 apply qC (vQ (AM g (w j))).mkQ;refine qV (zI (qV ?_) (qV ?_))
 ·funext x y;change (∑t,r t*c.z x y ⟨j,t⟩)=
   AY.zAt g (w j) x y (∑t,r t•(CL g (w j)).symm (BZ c ⟨j,t⟩));rw[map_sum];exact vU rfl λ_ _=>by rw[uJ,fO];rfl
 ·funext x;change (∑t,r t*c.t x ⟨j,t⟩)=
   AY.tAt g (w j) x (∑t,r t•(CL g (w j)).symm (BZ c ⟨j,t⟩));rw[map_sum];exact vU rfl λ_ _=>by rw[uJ,fO];rfl
variable[qK Ω]
lemma Nt(k:vN w)(l:Cq p m→+ qB p)(a:(qB p)ˣ) (b:∀u,l (AJ (AD w m) u)=scalar a (l u)) (c:l≠0):∃(j:Ω) (r:qP (m j)->qB p),w j=a∧Eo j r=l:=by
 let e (i:Σ j,qP (m j)):Cq p m:=jP i 1
 have hz(i) (h:l (e i)≠0):w i.1=a:=by
  have d:=b (jP i 1);rw[Ji,ZMod.map_smul,fO,EZ] at d;exact Units.ext (gD h d)
 have he(u):l u= ∑i,l (e i)*u i:=by
  conv_lhs=>rw[pi_eq_sum_univ' u,map_sum]
  exact vU rfl λ_ _=>by rw[ZMod.map_smul,fO,zM]
 obtain⟨i,d⟩:∃i,l (e i)≠0:=by
  by_contra! h
  exact c (uQ λu=>by rw[he];simp[h])
 obtain rfl:=(hz i d).symm;refine⟨i.1,λt=>l (e ⟨i.1,t⟩),rfl,uQ λu=> ?_⟩;rw[he]
 rw[Fintype.sum_sigma,WH i.1]
 ·rfl
 ·intro j h;apply Finset.sum_eq_zero;intro t _
  exact mul_eq_zero_of_left (by by_contra a;exact h (k (hz _ a))) _
def X10(c:Cs g w m):Pair.Iso c c≃D4 (DY g w) m:=(JX c c).trans <| (yN λi=>P13 (BZ c i)).trans <| ZA (λj (_:qP (m j))=>DY g w j)
lemma MG(k:vN w)(c:Cs g w m):c.proj.ker<=Top.D p c.lift↔∀j:Ω,fC (qB p) (M:=H g (w j)) (λt:qP (m j)=>(DA c ⟨j,t⟩:H g (w j))):=by
  rw[F14];constructor
  ·intro h j;apply yM.mpr;intro r e i;let b:=h _ (Eo j r) (Nc w j r) ((NE c j r).trans e);let d:=vS b (put j (jP i 1));change∑t,r t*part j (put j (jP i 1)) t=0 at d;simpa[EE,xM] using d
  ·intro h a l q b;by_contra o;obtain⟨j,r,rfl,rfl⟩:=Nt k l a q o;rw[NE] at b;let e:=yM.mp (h j) r b
   exact o (uQ λu=>by
    change∑t,r t*part j u t=0;simp[e])
def DE(k:vN w)(c:Cs g w m)(b:c.proj.ker<=Top.D p c.lift):Data g w m:=λj=>⟨λt=>DA c ⟨j,t⟩,(MG k c).mp b j⟩
lemma RT(b:vN w)(c:Cs g w m) (d:c.proj.ker<=Top.D p c.lift):c.proj.ker= ⨆j,Top.C p c.lift (w j) ↔∀j,D5 g w m (DE b c d) j= ⊥ :=by
 have R8(j:Ω):D5 g w m (DE b c d) j=⊥ ↔ Top.C p c.lift (w j)<=c.proj.ker:=by
  have h(y:AF p g (w j)):y∈D5 g w m (DE b c d) j ↔elt y∈(Top.C p c.lift (w j)).map c.proj:=by
   rw[V14 c (w j) d,Subgroup.mem_inf,TX];simp[D5,yV,DE,DA]
   exact⟨λh=>⟨Ep y,λi=>
     (bQ (BZ c i) y).mp (h i.1 i.2)⟩,
    λh i t=>(bQ (BZ c ⟨i,t⟩) y).mpr (h.2 ⟨i,t⟩)⟩
  rw[eq_bot_iff];constructor
  ·intro H v hv
   exact qC (elt (p:=p) (g:=g) (b:=w j)) (id (H ((h (wH ⟨c.proj v,Top.Q8 p (w j) (f:=c.proj) c.seq.rightHom_surjective (λ_=>rfl) ⟨v,hv,rfl⟩⟩)).mpr ⟨v,hv,rfl⟩)))
  ·intro H y d;obtain⟨v,hv,he⟩:=(h y).mp d;exact Additive.toMul.injective (qV (he.symm.trans (H hv)))
 simp only [R8,←iSup_le_iff]
 refine⟨Eq.ge,λh=>jM ?_ h⟩
 intro v hv
 have o:v.fiber= ∑i,put i (part i v.fiber):=by
  funext ⟨j,t⟩;rw[Finset.sum_apply,WH j]
  ·simp[put,part]
  ·intro k hne
   simp[put,yI hne.symm]
 rw[show v=c.incl (.ofAdd v.fiber) from Pair.A2.ext hv rfl,o,ofAdd_sum];let M:= ⨆j,Top.C p c.lift (w j)
 exact(M.comap c.incl).prod_mem λi _=>
  le_iSup (λj=>Top.C p c.lift (w j)) i ⟨NL c i _,d rfl⟩
end
end A5
end
section
namespace AI
open A5
open scoped Classical
variable{G L B A:Type*}[qN G][qN L][qN B][qW A] {g:qJ G} {b:qJ L} {h:qJ B} {a:AddAut A}
abbrev A3(g:qJ G)(b:qJ L):=
 {e:G≃*L// ∀x,e (g x)=b (e x)}
def A3.refl(g:qJ G):A3 g g:=⟨cE _,λ_=>rfl⟩
def A3.trans(e:A3 g b)(f:A3 b h):A3 g h:=
 ⟨e.1.trans f.1,λx=>(qC f.1 (e.2 x)).trans (f.2 _)⟩
def A3.symm(e:A3 g b):A3 b g:=
 ⟨e.1.symm,λx=>e.1.injective (by
  rw[e.1.apply_symm_apply,e.2,e.1.apply_symm_apply])⟩
abbrev DD{A:Type*}[qW A](a:AddAut A):=
 A3 (uB a) (uB a)
variable{Ω:Type*}{p:qF}[Qp p]{w:Ω->(qB p)ˣ}{m:Ω->qF}
def S6(w:Ω->(qB p)ˣ) (f:∀i,DI p m i ≃ₗ[qB p] DI p m i):DD (AJ (AD w m)):=by
 let c:=ZA (λi (_:qP (m i))=>qB p)
 let e:AddAut (Cq p m):={
  toEquiv:=c.trans ((yN λi=>(f i).toEquiv).trans c.symm)
  map_add':=λu v=>funext λz=>
   zB (vM (f z.1) (part z.1 u) (part z.1 v)) z.2
 }
 exact⟨uB e,λv=>qC uU (funext λz=>zB (uJ (f z.1) (w z.1:qB p) (part z.1 v.toAdd)) z.2)⟩
variable[qK Ω]
private def cut(e:DD (AJ (AD w m)))(i:Ω) (x:DI p m i):DI p m i:=part i ((uB.symm e.1) (put i x))
lemma GM(k:vN w) (e:DD (AJ (AD w m))) (i:Ω) (v:Cq p m):cut e i (part i v)=part i ((uB.symm e.1) v):=by
 funext t
 let l:=(Pi.evalAddMonoidHom _ ⟨i,t⟩).comp (uB.symm e.1).toAddMonoidHom
 have hl(x:Cq p m):l (AJ (AD w m) x)=scalar (w i) (l x):=
  zB (qC uA (e.2 (uU x))) ⟨i,t⟩
 change l (put i (part i v))=l v
 by_cases b:l=0
 ·simp[b]
 obtain⟨j,r,hj,rfl'⟩:=Nt k l (w i) hl b;obtain rfl:=k hj;rw[←rfl'];change∑t,r t*part j (put j (part j v)) t= ∑t,r t*part j v t;rw[EE]
def Z19(j:vN w) (e:DD (AJ (AD w m))) (i:Ω):DI p m i ≃ₗ[qB p] DI p m i where
 toFun:=cut e i
 invFun:=cut e.symm i
 left_inv x:=by
  erw[GM j];exact(qC (part i) ((uB.symm e.1).symm_apply_apply _)).trans (EE _ _)
 right_inv x:=by erw[GM j,AddEquiv.apply_symm_apply,EE]
 map_add' x y:=by
  have h:=GM j e i (put i x+put i y);change cut e i (part i (put i x)+part i (put i y))=_ at h;rw[EE,EE,vM] at h;exact h
 map_smul' r x:=by
  have h:=GM j e i (r•put i x);change cut e i (r•part i (put i x))=_ at h;rw[EE,ZMod.map_smul] at h;exact h
def Ss(j:vN w)(m:Ω->qF):DD (AJ (AD w m))≃(∀i,(qP (m i)->qB p) ≃ₗ[qB p] (qP (m i)->qB p)) where
 toFun:=Z19 j
 invFun:=S6 w
 left_inv e:=by
  exact qV (kX λv=>qC uU (funext λz=>zB (GM j e z.1 v.toAdd) z.2))
 right_inv f:=by
  funext i;apply LinearEquiv.ext;intro x;change f i (part i (put i x))=f i x;rw[EE]
def N6(j:vN w)(m:Ω->qF):DD (AJ (AD w m))≃(∀i,cD (qP (m i)) (qB p)):=(Ss j m).trans <| yN λi=> (cD.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv (qB p) (qP (m i)->qB p))).symm.toEquiv
end AI
end
section
open scoped Classical
namespace AI
open A5 AY
variable{G A:Type*}[qN G][qW A]{g:qJ G}{a:AddAut A}
abbrev Ends(g:qJ G)(a:AddAut A):=AZ g×DD a
lemma NH(q:AZ g)(x:G):q.1 (g x)=g (q.1 x):=vS (jH.mp q.2) x
section
variable{B D L G H:Type*}[qN B][qN D][qN L][qN G][qN H]
lemma LK(q:L→*G)(h:G≃*H):(h.toMonoidHom.comp q).ker=q.ker:=by simp_all
def Kn(S:GroupExtension B L G)(k:D≃*B)(h:G≃*H):GroupExtension D L H where
 inl:=S.inl.comp k.toMonoidHom
 rightHom:=h.toMonoidHom.comp S.rightHom
 inl_injective:=S.inl_injective.comp k.injective
 rightHom_surjective:=h.surjective.comp S.rightHom_surjective
 range_inl_eq_ker_rightHom:=by
  rw[LK,←S.range_inl_eq_ker_rightHom,wN,
   jW.mpr (show vA k.toMonoidHom from k.surjective),
   ←vW]
end
section
variable{ι:Type*}{p:qF}[Qp p]{w:ι->(qB p)ˣ}
abbrev E7(g:qJ G)(w:ι->(qB p)ˣ)(m:ι->qF):=Ends g (AJ (AD w m))
end
end AI
end
section
open scoped Classical
namespace AI
open A5 AY
variable{G L B A:Type*}[qN G][qN L][qN B][qW A]{g:qJ G}{b:qJ L}{h:qJ B}{a:AddAut A}
def E0(g:qJ G):AZ g≃A3 g g where
 toFun e:=⟨e.1,NH e⟩
 invFun e:=⟨e.1,jH.mpr (kX e.2)⟩
 left_inv _:=rfl
 right_inv _:=rfl
def A3.move(e:A3 g b)(h:qJ B):A3 g h≃A3 b h where
 toFun f:=e.symm.trans f
 invFun f:=e.trans f
 left_inv f:=qV (MulEquiv.ext λx=>
  qC f.1 (e.1.symm_apply_apply x))
 right_inv f:=qV (MulEquiv.ext λx=>
  qC f.1 (e.1.apply_symm_apply x))
def A3.conj(e:A3 g b):A3 g g≃A3 b b:=
 ((e.move g).trans ⟨A3.symm,A3.symm,λ_=>rfl,λ_=>rfl⟩).trans (e.move b)
def LI{V:Type*}[qN V](f:V→*L)(j:vN f):V≃*f.range:=vH f.rangeRestrict ⟨λ_ _ h=>j (qC jD h),f.rangeRestrict_surjective⟩
lemma Qy{V W:Type*}[qN V][qN W]{f:V→*L}{t:W→*L}(j:vN f)(k:vN t)(b:f.range=t.range):∃e:V≃*W,∀x,t (e x)=f x:=⟨((LI f j).trans (uX b)).trans (LI t k).symm,λ_=>qC jD ((LI t k).apply_symm_apply _)⟩
lemma Qt{q:L→*G}{t:L→*B}(j:vA q)(k:vA t)(c:q.ker=t.ker)(d:∀x,q (b x)=g (q x))(hb:∀x,t (b x)=h (t x)):∃e:A3 g h,∀x,e.1 (q x)=t x:=by
 let u:=QuotientGroup.liftEquiv q.ker j rfl;let v:=QuotientGroup.liftEquiv q.ker k c;let i:=u.symm.trans v
 let o(x:L):i (q x)=t x:=by change v (u.symm (u (kM _ x)))=_;rw[u.symm_apply_apply];rfl
 refine⟨⟨i,?_⟩,o⟩;intro y;obtain⟨x,rfl⟩:=j y;rw[←d,o,o,hb]
variable{ι:Type*}{p:qF}[Qp p]{w:ι->(qB p)ˣ}{m:ι->qF}
def Bf(g:qJ G)(w:ι->(qB p)ˣ)(m:ι->qF)(b:qJ L):Prop:=∃S:GroupExtension (qE ((Σ i,qP (m i))->qB p)) L G,S.rightHom.ker=(⨆i,Top.C p b (w i))∧(∀u,b (S.inl (.ofAdd u))=S.inl (.ofAdd (AJ (AD w m) u)))∧∀x,S.rightHom (b x)=g (S.rightHom x)
lemma Bf.e_eq(j:Bf g w m b)(a:(qB p)ˣ):Top.e p b a=Top.e p g a:=by
 obtain⟨S,c,_,d⟩:=j;exact Top.e_eq a S.rightHom_surjective d
  (c.le.trans (iSup_le λi=>Top.Ew p b (w i)))
def KL(c:Pair g a)(e:c.A2≃*L):GroupExtension (qE A) L G where
 inl:=e.toMonoidHom.comp c.incl
 rightHom:=c.proj.comp e.symm.toMonoidHom
 inl_injective:=e.injective.comp c.seq.inl_injective
 rightHom_surjective:=c.seq.rightHom_surjective.comp e.symm.surjective
 range_inl_eq_ker_rightHom:=by rw[wN,show c.incl.range=c.proj.ker from c.seq.range_inl_eq_ker_rightHom];ext z;rw[xB];rfl
lemma Mw(c:Pair g a)(e:c.A2≃*L):(KL c e).rightHom.ker=c.proj.ker.map e.toMonoidHom:=by ext z;rw[xB];rfl
end AI
end
section
open scoped Classical
namespace CD
open A5 AY AI
variable{p:qF}[Qp p]{G L:Type*}[qN G][qN L]{ι:Type*}[qK ι]{g:qJ G}{w:ι->(qB p)ˣ}[hw:qR (vN w)]{y:ι->qF}{h:qJ L}{S:qA L}
def AW(x:Data g w y):Cs g w y:=
 PS _ _ λi=>Jv ((x i.1).1 i.2)
omit [qK ι] hw in
lemma HP(x:Data g w y):DA (AW x)=(λi=>(x i.1).1 i.2:∀i,H g (AD w y i)):=funext λi=>(EQ g _ ((x i.1).1 i.2)).choose_spec
omit hw in
lemma Kv(x:Data g w y):qD (AW x).A2=qD G*p^(∑i,y i):=by simp[Pair.Km]
lemma K2(x:Data g w y)(e:A3 (AW x).lift h):(∀i,D5 g w y x i= ⊥) ↔(AW x).proj.ker.map e.1.toMonoidHom= ⨆i,Top.C p h (w i):=by
 have f:(AW x).proj.ker<=Top.D p (AW x).lift:=by rw[MG hw.out,HP];exact λi=>(x i).2
 have j:=RT hw.out (AW x) f
 rw[show DE hw.out (AW x) f=x from funext λi=>qV (funext λt=>zB (HP x) ⟨i,t⟩)] at j
 have k:(⨆i,Top.C p (AW x).lift (w i)).map e.1.toMonoidHom= ⨆i,Top.C p h (w i):=by
  rw[TW];exact qC iSup (funext λi=>Top.T15 (w i) e.1 e.2)
 rw[←j,←k,(Subgroup.map_injective e.1.injective).eq_iff]
section
variable{A:Type*}[qW A]{a:AddAut A}{c:Pair g a}{r:Ends g a}{T:GroupExtension (qE A) L G}
private def Fits(T:GroupExtension (qE A) L G) (c:Pair g a) (e:A3 c.lift h) (r:Ends g a):Prop:=
 (∀x,T.rightHom (e.1 x)=r.1.1 x.base) ∧
  ∀u,e.1 (c.incl u)=T.inl (r.2.1 u)
private abbrev Fm(T:GroupExtension (qE A) L G)(h:qJ L)(c:Pair g a)(r:Ends g a):={e:A3 c.lift h// Fits T c e r}
lemma N18(e:A3 c.lift h)(j:c.proj.ker.map e.1.toMonoidHom=T.rightHom.ker) (b:∀u,h (T.inl (.ofAdd u))=T.inl (.ofAdd (a u))) (d:∀x,T.rightHom (h x)=g (T.rightHom x)):
  ∃! r:Ends g a,Fits T c e r:=by
 let S:=KL c e.1;have v:S.rightHom.ker=T.rightHom.ker:=(Mw _ _).trans j
 obtain⟨q,hq⟩:=Qt S.rightHom_surjective T.rightHom_surjective v
  (λx=>qC c.proj (e.symm.2 x)) d
 have o(x):T.rightHom (e.1 x)=q.1 x.base:=by
  rw[←hq];change q.1 (c.proj (e.1.symm (e.1 x)))=_;rw[e.1.symm_apply_apply];rfl
 obtain⟨k,j⟩:=Qy S.inl_injective T.inl_injective
  (by rw[S.range_inl_eq_ker_rightHom,T.range_inl_eq_ker_rightHom,v])
 have w (u):h (S.inl (uU u))=S.inl (uU (a u)):=
  (e.2 _).symm.trans (qC e.1 (c.GO _))
 refine⟨((E0 g).symm q,⟨k,λu=>T.inl_injective ((j _).trans ((w _).symm.trans ((qC h (j _).symm).trans (b _))))⟩),
  ⟨o,λu=>(j u).symm⟩,λr hr=>zI ?_ ?_⟩
 ·exact qV (kX λx=>(hr.1 (c.sec x)).symm.trans (o _))
 ·exact qV (kX λx=>T.inl_injective ((hr.2 x).symm.trans (j _).symm))
def QV{t:Pair g a}(u:Fm T h c r)(v:Fm T h t r):Pair.Iso c t:=by
 refine⟨(u.1.trans v.1.symm).val,?_,?_,(u.1.trans v.1.symm).2⟩
 ·intro x;apply r.1.1.injective;rw[←v.2.1,←u.2.1];exact qC T.rightHom (v.1.val.apply_symm_apply _)
 ·intro x;exact(v.1.val.symm_apply_eq).mpr ((u.2.2 x).trans (v.2.2 x).symm)
def C15(u:Fm T h c r):Fm T h c r≃Pair.Iso c c where
 toFun v:=QV v u
 invFun v:=⟨A3.trans (g:=c.lift) (b:=c.lift) ⟨v.1,v.2.2.2⟩ u.1,⟨
  λx=>(u.2.1 (v.1 x)).trans (qC r.1.1 (v.2.1 x)),
  λx=>(qC u.1.val (v.2.2.1 x)).trans (u.2.2 x)⟩⟩
 left_inv _v:=qV (qV (MulEquiv.ext λ_=>u.1.val.apply_symm_apply _))
 right_inv _v:=qV (MulEquiv.ext λ_=>u.1.val.symm_apply_apply _)
end
lemma QE{K:qA L}(S:GroupExtension (qE ((Σ i,qP (y i))->qB p)) L G)(j:S.rightHom.ker=K) (k:K<=vK L) (b:K<=Top.D p h) (d:∀u,h (S.inl (.ofAdd u))=S.inl (.ofAdd (AJ (AD w y) u)))
  (o:∀x,S.rightHom (h x)=g (S.rightHom x)):∃(x:Data g w y) (e:A3 (AW x).lift h),(∀u,S.rightHom (e.1 u)=u.base) ∧ ∀v,e.1 ((AW x).incl v)=S.inl v:=by
 have m:=S.range_inl_eq_ker_rightHom.le.trans (j.le.trans k)
 obtain⟨c,u,hu,hi',ha⟩:=A5.P1 S g (AJ (AD w y)) h
  (λt v=>(qQ.mp (m ⟨t,rfl⟩) v).symm)
  d o
 let U:A3 c.lift h:=⟨u,ha⟩
 have n:c.proj.ker<=Top.D p c.lift:=by
  intro t ht
  have r:u t∈K:=by rwa[←j,zO,hu]
  exact Top.GV p (f:=u.symm.toMonoidHom) (g:=h) (g':=c.lift)
   U.symm.2 ⟨u t,b r,u.symm_apply_apply t⟩
 let x:=DE hw.out c n
 obtain⟨a⟩:=(M0 (AW x) c).mp (HP x).symm
 let A:A3 (AW x).lift c.lift:=⟨a.val,a.2.2.2⟩
 exact⟨x,A.trans U,λt=>(hu _).trans (a.2.1 t),
  λv=>(qC u (a.2.2.1 v)).trans (hi' v)⟩
lemma W16[qI G][qI L](j:Bf g w y h):qD (Σ x:Dj g w y,A3 (AW x.val).lift h)= qD (E7 g w y)*qD (D4 (DY g w) y):=by
 obtain⟨T,hk,hi,ho⟩:=j;let _:=zU (E7 g w y);let _:=zU (Dj g w y);let F (x:Dj g w y) (r:E7 g w y):=Fm T h (AW x.val) r
 have count(x:Dj g w y):qD (A3 (AW x.val).lift h)=
   ∑r:E7 g w y,qD (F x r):=by
  let _:=zU (A3 (AW x.val).lift h);simp only [F,Fm,jG,zZ,TH];rw[Finset.sum_comm,←kH,Finset.card_eq_sum_ones];apply vU rfl;intro e _
  obtain⟨r,hr,hu⟩:=N18 e (((K2 _ e).mp x.2).trans hk.symm) hi ho;rw[WH r,WE hr];exact λs hs=>wT λt=>hs (hu s t)
 rw[uR];simp_rw[count];rw[Finset.sum_comm]
 trans∑_:E7 g w y,qD (D4 (DY g w) y)
 swap
 ·simp[jG]
 apply vU rfl;intro r _;let S:=Kn T r.2.1 r.1.1.symm;have k:S.rightHom.ker= ⨆i,Top.C p h (w i):=(LK _ _).trans hk
 have hs(u):h (S.inl (uU u))=S.inl (uU (AJ (AD w y) u)):=
  (hi _).trans (qC T.inl (r.2.2 (uU u)).symm)
 obtain⟨z,e,he,j⟩:=QE S k
  (iSup_le λi=>(Top.CS p h (w i)).trans (Top.Ca p h (w i)))
  (iSup_le λi=>Top.Ew p h (w i)) hs
  (λv=>(qC r.1.1.symm (ho v)).trans (NH r.1⁻¹ _))
 have b:(AW z).proj.ker.map e.1.toMonoidHom= ⨆i,Top.C p h (w i):=by
  ext t;obtain⟨t,rfl⟩:=e.1.surjective t;rw[xB,e.1.symm_apply_apply,←k,zO,zO,he];rfl
 let x:Dj g w y:=⟨z,(K2 _ e).mpr b⟩;let f:F x r:=⟨e,λv=>r.1.1.symm_apply_eq.mp (he v),j⟩;rw[WH x]
 ·exact zG ((C15 f).trans (X10 (AW z)))
 ·intro t ht
  have:IsEmpty (F t r):=by
   refine⟨λv=>ht (qV ?_)⟩
   have a:=(M0 _ _).mpr ⟨QV f v⟩
   rw[HP,HP] at a
   exact funext λi=>qV (funext λz=>zB a ⟨i,z⟩)
  simp
end CD
end
section
open scoped Classical
namespace AI
open A5 AY
variable{G L:Type*}[qN G][qN L]{g:qJ G}{b:qJ L}{ι:Type*}{p:qF}[Qp p]{w:ι->(qB p)ˣ}{m:ι->qF}
section
open CM AA
variable{X:Type*}
abbrev Bx(g:qJ G)(z:Be X):=@A3 G X _ z.1.2 g (AG z)
def HE(z j:Be X):@A3 X X z.1.2 j.1.2 (AG z) (AG j)≃D0 z j:=cO (Equiv.refl _) (λ_=> ⟨λh=>Equiv.ext h,λh x=>vS h x⟩)
def B11{z:Be X}(e:Bx g z):AZ g≃D0 z z:=(E0 g).trans ((@A3.conj G X _ z.1.2 g (AG z) e).trans (HE z z))
lemma H8{o j:CK X}(e:Bx g o.out)(f:Bx g j.out):o=j:=by
 let u:= @A3.symm G X _ o.out.1.2 g (AG o.out) e;let v:= @A3.trans X G X o.out.1.2 _ j.out.1.2
  (AG o.out) g (AG j.out) u f;let h:=(N9 j.out o.out).mpr ⟨HE _ _ v⟩;exact((WW j).symm.trans
  ((Quotient.sound h).trans (WW o))).symm
lemma FD[qI G](g:qJ G){N:qF}(j:qD G=N):∃o:CK (qP N),zS (Bx g o.out):=by
 let e:=Finite.equivFinOfCardEq j;let K:qN G:=inferInstance;let H:=CM.Ej e K;let E:=U14 e K;let σ:=PM H K H (HZ K H E) (PM K K H g E);let z:Be (qP N):=⟨(Ef H H σ,H),HB H H σ⟩
 let r:Bx g z:=⟨E,by
  intro x;change e (g x)=e (g (e.symm (e x)));rw[kI]⟩
 let o:CK (qP N):=Quotient.mk _ z;let⟨f⟩:=(N9 o.out z).mp (Quotient.exact (WW o));exact⟨o,⟨@A3.trans G (qP N) (qP N) _ z.1.2 o.out.1.2
  g (AG z) (AG o.out) r ((HE z o.out).symm f)⟩⟩
end
section
open Finset CM AA Module AE
variable{n:qF}
def Qb(g:qJ G)(w:ι->(qB p)ˣ)(m:ι->qF)(o:A6 n p):Prop:=
 let _:qN (qP (p^n)):=o.out.1.2
 Bf g w m (AG o.out)
def fiber(g:qJ G)(w:ι->(qB p)ˣ)(m:ι->qF)(n:qF):qH (A6 n p):=(B6 n p).filter (Qb g w m)
lemma Ct(o:A6 n p):o∈fiber g w m n↔Qb g w m o:=by simp[fiber]
lemma JP{o:A6 n p}(h:o∈fiber g w m n)(a:(qB p)ˣ):AX n p o a=AC p g a:=by
 let _:qN (qP (p^n)):=o.out.1.2;let j:=(Ct o).mp h;exact qC (· +if a=1 then 1 else 0) (j.e_eq a)
variable[qK ι][hw:qR (vN w)]
open CD
variable[qI G][uG ι]
variable(g w m)
lemma PR(j:qD G*p^(∑i,m i)=p^n):(∑o∈fiber g w m n,AB n p o)= ((1:qL)/qD (AZ g)) *∑Y:∀i,qG (qB p) (AF p g (w i)),∏i,mu p (vZ (qB p) (Y i)) *(p:qL)^(-((m i:qY)*(Top.e p g (w i):qY))) *
    coeff p (vZ (qB p) (BR g w Y i)) (m i):=by
 let h (o:A6 n p):=AG o.out
 let _:=zU (Dj g w m)
 have cover(x:Dj g w m):
   ∃! o:A6 n p,o∈fiber g w m n∧zS (Bx (AW x.val).lift o.out):=by
  have k:=(Kv x.val).trans j;obtain⟨o,⟨e⟩⟩:=FD (AW x.val).lift k;refine⟨o,⟨(Ct o).mpr ?_,⟨e⟩⟩,?_⟩
  ·let _:qN (qP (p^n)):=o.out.1.2
   refine⟨KL (AW x.val) e.1,
    (Mw _ _).trans ((K2 _ e).mp x.2),?_,
    λu=>qC (AW x.val).proj (e.symm.2 u)⟩
   intro u;change h o (e.1 ((AW x.val).incl (.ofAdd u)))=e.1 ((AW x.val).incl _);rw[←e.2,Pair.GO]
  ·rintro o' ⟨_,⟨f⟩⟩
   exact H8 f e
 have step(x:Dj g w m):(∑o∈fiber g w m n,AB n p o*qD (Bx (AW x.val).lift o.out))=1:=by
  obtain⟨i,⟨b,⟨e⟩⟩,hu⟩:=cover x;rw[bN i b]
  ·let _:qN (qP (p^n)):=i.out.1.2
   rw[AB,←zG ((E0 (h i)).trans (HE i.out i.out)),zG ((e.move _).trans (E0 _).symm)]
   exact div_mul_cancel₀ _ (by exact_mod_cast (xJ (α:=AZ (h i))).ne')
  ·intro j d hji
   have:IsEmpty (Bx (AW x.val).lift j.out):=⟨λf=>hji (hu j ⟨d,⟨f⟩⟩)⟩
   simp
 have k:(qD (Dj g w m):qL)=∑o∈fiber g w m n,AB n p o*qD (Σ x:Dj g w m,Bx (AW x.val).lift o.out):=by
  have (o:A6 n p) (x:Dj g w m):qI (Bx (AW x.val).lift o.out):=by
   let _:qN (qP (p^n)):=o.out.1.2
   exact inferInstanceAs (qI (A3 (AW x.val).lift (h o)))
  simp only [uR,wZ,bG];rw[bE];simp only [step];simp[jG]
 rw[←E17 g w m,k,sum_div,sum_div];refine bA rfl λo ho=> ?_
 let _:qN (qP (p^n)):=o.out.1.2;have b:Bf g w m (h o):=(Ct o).mp ho
 have f:qD (FQ (qB p) (AZ g) m)=qD (E7 g w m):=by rw[jS,jS,zG (N6 hw.out m)]
 rw[WS,WS];erw[W16 b,vF,←f,cW,div_self,zT] <;> exact_mod_cast (xJ (α:=_)).ne' 
end
end AI
end
section
namespace A4
open Finset AI AY A5
open scoped Classical
variable{G P:Type*}[qN G][fT P]
section
abbrev GS(g:qJ G)(h:qJ P):={b:G→*P// ∀x,b (g x)=h (b x)}
abbrev Fa(g:qJ G)(h:qJ P):={c:P→*G// (∀y,c (h y)=g (c y))∧∀y,c y∈vK G}
abbrev BC(g:qJ G)(h:qJ P):=(A3 g g×A3 h h)×(GS g h×Fa g h)
variable{g:qJ G}{h:qJ P}
def DJ(g:qJ G)(h:qJ P):Prop:=∀(b:GS g h)(c:Fa g h)(y:P),b.1 (c.1 y)=1
private def join(v:BC g h):G×P→* G×P:=
 ((v.1.1.1.toMonoidHom.noncommCoprod v.2.2.1 (λ_x y=>qQ.mp (v.2.2.2.2 y) _))).prod
  (v.2.1.1.coprod v.1.2.1.toMonoidHom)
lemma Y10[qI G][qI P](j:DJ g h)(v:BC g h):cP (join v):=by
 apply Finite.injective_iff_bijective.mp;apply(injective_iff_map_eq_one _).mpr;rintro⟨x,y⟩ o;let k:v.1.1.1 x*v.2.2.1 y=1:=qC cK o;let c:v.2.1.1 x*v.1.2.1 y=1:=qC TL o
 let b:GS g h:=
  ⟨v.2.1.1.comp v.1.1.symm.1.toMonoidHom,λz=>by simp only[MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,v.1.1.symm.2,v.2.1.2]⟩
 let hb:=qC b.1 k;rw[qT,j b _ _,zT,jE] at hb;simp[b,A3.symm] at hb;rw[hb,zY] at c;let d:=(map_eq_one_iff _ v.1.2.1.injective).mp c;rw[d,jE,zT] at k;exact zI ((map_eq_one_iff _ v.1.1.1.injective).mp k) d
def CF[qI G][qI P](j:DJ g h)(v:BC g h):A3 (zN g h) (zN g h):=
 ⟨vH (join v) (Y10 j v),λ_x=>zI
  ((congrArg₂ (· * ·) (v.1.1.2 _) (v.2.2.2.1 _)).trans (qT g _ _).symm)
  ((congrArg₂ (· * ·) (v.2.1.2 _) (v.1.2.2 _)).trans (qT h _ _).symm)⟩
section
variable{G H P Q:Type*}[qN G][qN H][fT P][fT Q]{g:qJ G}{h:qJ H}{k:qJ P}{l:qJ Q}
abbrev Iso(g:qJ G)(k:qJ P)(h:qJ H)(l:qJ Q):=A3 (zN g k) (zN h l)
def Es(e:Iso g k h l):G→*H:=(wM H Q).comp (e.1.toMonoidHom.comp (wA G P))
lemma Lh(e:Iso g k h l)(x:G):e.1 (g x,1)=zN h l (e.1 (x,1)):=by rw[←e.2];change e.1 (g x,1)=e.1 (g x,k 1);rw[jE]
lemma Qd(e:Iso g k h l)(y:P):e.1 (1,k y)=zN h l (e.1 (1,y)):=by rw[←e.2];change e.1 (1,k y)=e.1 (g 1,k y);rw[jE]
def Do(e:Iso g k h l):GS g l:=⟨(WO H Q).comp (e.1.toMonoidHom.comp (wA G P)),λx=>qC TL (Lh e x)⟩
def Fc(e:Iso g k h l):Fa h k:=⟨(wM H Q).comp (e.1.toMonoidHom.comp (cJ G P)),λy=>qC cK (Qd e y),by
   intro y;apply qQ.mpr;intro x;let⟨z,o⟩:=e.1.surjective (x,1);let j:z*(1,y)=(1,y)*z:=zI (by simp) (zM _ _)
   let b:=qC e.1 j;rw[qT,qT,o] at b;exact qC cK b⟩
lemma KR(j:A4.DJ g l)(e:Iso g k h l):vN (Es e):=by
 apply(injective_iff_map_eq_one _).mpr;intro x o;let b:e.1 (x,1)=(1,(Do e).val x):=zI o rfl
 let c:(Fc e.symm).val ((Do e).val x)=x:=by change (e.1.symm (1,(Do e).val x)).1=x;simp[←b]
 let hb:(Do e).val x=1:=
  (qC (Do e).val c).symm.trans (j _ _ _);rw[hb,jE] at c;exact c.symm
end
private abbrev Both(g:qJ G)(h:qJ P):=A3 (zN g h) (zN g h)
def Hx(u:Both g h):P→*P:=(WO G P).comp (u.1.toMonoidHom.comp (cJ G P))
lemma S4[qI P](j:DJ g h)(u:Both g h):cP (Hx u):=by
 apply Finite.injective_iff_bijective.mp;apply(injective_iff_map_eq_one _).mpr;intro y k;let h:u.1 (1,y)=((Fc u).val y,1):=zI rfl k;exact(qC TL ((u.1.symm_apply_apply _).symm.trans
  (qC u.1.symm h))).trans (j (Do u.symm) (Fc u) y)
def Qa[qI G][qI P](j:DJ g h)(u:Both g h):BC g h:=((⟨vH (Es u) (Finite.injective_iff_bijective.mp (KR j u)),λx=>qC cK (Lh u x)⟩,⟨vH (Hx u) (S4 j u),λy=>qC TL (Qd u y)⟩),Do u,Fc u)
def Y14[qI G][qI P](j:DJ g h):A3 (zN g h) (zN g h)≃BC g h where
 toFun:=Qa j
 invFun:=CF j
 left_inv u:=by
  refine qV (kX ?_);rintro⟨x,y⟩;symm
  conv_lhs=>rw[show (x,y)=(x,1)*(1,y) from by simp,qT]
  rfl
 right_inv v:=by
  apply zI<;>apply zI<;>apply qV
  all_goals ext z; simp[Qa,CF,Do,Fc,Es,Hx,join]

end
section
variable{p:qF}[Qp p]{ι:Type*}
abbrev BV(p:qF)(ι:Type*):=qE (ι->qB p)
abbrev action(b:ι->(qB p)ˣ):qJ (BV p ι):=uB (AJ b)
def z (p:qF)(g:qJ G)(a:(qB p)ˣ):qF:=kB p (qD (Top.Z p g a))
lemma Sl(p:qF)[Qp p](V:Type*)[qW V][qI V][qZ (qB p) V]:qD V=p^kB p (qD V):=by
 rw[jK (K:=qB p),vX,
  xL (qU:p.Prime).one_lt]
lemma H22[qI G](g:qJ G)(a:(qB p)ˣ):qD (Top.Z p g a)=p^z p g a:=by
 let _:fT (Top.Z p g a):=
  { (inferInstance:Group (Top.Z p g a)) with mul_comm:=Top.Qo g p a }
 let _:qZ (qB p) (zQ (Top.Z p g a)):=
  cN (λx=>show x.toMul^p=1 from
   qV ((Top.Aa p g a).mp x.toMul.2).2.1);exact Sl p (zQ (Top.Z p g a))
def NS(g:qJ G)(b:ι → (qB p)ˣ) :GS g (action b)≃(∀ i, {χ// Top.B8 p g (b i) χ}) where
 toFun v i :=⟨λx => (v.1 x).toAdd i,
    λx y => zB (qC uA (qT v.1 x y)) i,
    λx => zB (qC uA (v.2 x)) i⟩
 invFun χ:=⟨MonoidHom.mk' (λx=>uU λi=>(χ i).1 x)
  (λx y=>qC uU (funext λi=>(χ i).2.mul x y)),
  λx=>qC uU (funext λi=>(χ i).2.scalar x)⟩
 left_inv _:=rfl
 right_inv _:=rfl
def Ag(p:qF)(i:ι):BV p ι:= .ofAdd (jP i 1)
lemma Jc(b:ι->(qB p)ˣ)(i:ι):action b (Ag p i)=Ag p i^(b i:qB p).val:=by rw[Ag,←ofAdd_nsmul,←zV (qB p),vR];exact qC uU (Ji b i)
lemma NO(p:qF)[Qp p](i:ι):Ag p i^p=1:=by apply qC uU;funext j;simp[fP]
variable[qK ι]
lemma FU(S:qA (BV p ι))(j:∀i,Ag p i∈S) (v:BV p ι):v∈S:=by
 let k:v= ∏i,Ag p i^(v.toAdd i).val:=by
  change uU (v.toAdd)=_
  conv_lhs=>rw[pi_eq_sum_univ' v.toAdd,ofAdd_sum]
  apply bH rfl;intro i _
  rw[Ag,←ofAdd_nsmul,←zV (R:=qB p),
   vR]
 rw[k];exact S.prod_mem λi _=>S.pow_mem (j i) _
lemma HD(f t:BV p ι→*G)(j:∀i,f (Ag p i)=t (Ag p i)):f=t:=MonoidHom.ext λv=>FU (f.eqLocus t) j v
variable{g:qJ G}{b:ι->(qB p)ˣ}
def Gh(c:Fa g (action b))(i:ι):Top.Z p g (b i):=⟨c.1 (Ag p i),(Top.Aa p g (b i)).mpr ⟨c.2.2 _,by rw[←zD,NO,jE],by rw[←c.2.1,Jc,zD]⟩⟩
local instance P23:fT (vK G):={ (inferInstance:qN (vK G)) with
  mul_comm:=λx y=>qV (qQ.mp y.2 x.val) }
def HY(u:∀i,Top.Z p g (b i)):BV p ι→* vK G where
 toFun v:=∏i,(⟨(u i).val,Top.Ca p g (b i) (u i).2⟩:
  vK G)^(v.toAdd i).val
 map_one':=by simp
 map_mul' x y:=by
  rw[←bD];apply bH rfl;intro i _
  have a:(⟨(u i).val,Top.Ca p g (b i) (u i).2⟩:
    vK G)^p=1:=
   qV ((Top.Aa p g (b i)).mp (u i).2).2.1
  rw[toAdd_mul,yS,ZMod.val_add,←Top.FM.L5 _ a,zF]
lemma JU(u:∀i,Top.Z p g (b i))(i:ι):(HY u (Ag p i)).val=(u i).val:=by
 let _:qR (1<p):=⟨(qU:p.Prime).one_lt⟩;unfold HY;simp[MonoidHom.coe_mk,OneHom.coe_mk,Ag,toAdd_ofAdd];rw[Fintype.prod_eq_single i]
 ·simp[ZMod.val_one]
 ·intro j k;simp[yI k]
def D19(u:∀i,Top.Z p g (b i)):Fa g (action b):=by
 let f:=(vK G).subtype.comp (HY u);let c(i:ι):f (Ag p i)=(u i).val:=JU u i
 let a:f.comp (action b).toMonoidHom=g.toMonoidHom.comp f:=by apply HD;intro i;change f (action b (Ag p i))=g (f (Ag p i));rw[Jc,zD,c,((Top.Aa p g (b i)).mp (u i).2).2.2]
 exact⟨f,λv=>vS a v,λv=>(HY u v).2⟩
def G2(g:qJ G)(b:ι->(qB p)ˣ):Fa g (action b)≃(∀i,Top.Z p g (b i)) where
 toFun:=Gh
 invFun:=D19
 left_inv c:=qV (HD _ _ λi=>JU (Gh c) i)
 right_inv u:=funext λi=>qV (JU u i)
lemma via{L:Type*}[qN L](q:L→* G)(h:qJ L)(f:BV p ι→* G)
 (d:∀i,f (Ag p i)∈(Top.Z p h (b i)).map q):∃t:Fa h (action b),q.comp t.1=f:=by
 choose u j a using d
 exact⟨D19 (λi=>⟨u i,j i⟩),HD _ _ λi=>(qC q (JU (g:=h) (b:=b) (λi=>⟨u i,j i⟩) i)).trans (a i)⟩
lemma H1(k:∀i,Top.Z p g (b i)<=Top.K p g (b i)):DJ g (action b):=by
 intro f c y;apply FU (f.1.comp c.1).ker _ y;intro i;apply uA.injective;funext j
 have d:(Gh c i).val∈Top.K p g (b j):=by
  by_cases h:b i=b j
  ·rw[←h]
   exact k i (Gh c i).2
  ·exact Top.G3 h (Gh c i).2
 exact((NS g b f j).2.Df d)
end
section
variable{p:qF}[Qp p]{Ω:Type*}[qK Ω]{w:Ω->(qB p)ˣ}
abbrev By(g:qJ G)(w:Ω->(qB p)ˣ)(m:Ω->qF):=zN g (action (AD w m))
lemma Q1(g:qJ G)[qI G](j:vN w)(m:Ω->qF) (k:∀i,Top.Z p g (w i)<=Top.K p g (w i)):(qD (AZ (By g w m)):qL)= (qD (AZ g):qL) *∏i,AE.G p (m i)*(p:qL)^(m i*(Top.e p g (w i)+z p g (w i))):=by
 let e:=(E0 (By g w m)).trans <|
  (Y14 (H1 (b:=AD w m) (λi=>k i.1))).trans <|
   Equiv.prodCongr
    (Equiv.prodCongr (E0 g).symm
     (N6 j m))
    (Equiv.prodCongr
     ((NS g (AD w m)).trans <| (yN λi=>(MB p g (AD w m i)).symm).trans (ZA λi (_:qP (m i))=>DY g w i))
     ((G2 g (AD w m)).trans
      (ZA λi (_:qP (m i))=> ↥(Top.Z p g (w i)))))
 have hz(i:Ω):qD (Top.Z p g (w i))=xH (qB p)^z p g (w i):=by rw[ZJ,H22]
 erw[zG e,jS,vF,N1,jS,vF,
  KZ (qB p) (DY g w) m (λi=>Top.e p g (w i)) (G16 g w),
  KZ (qB p) (λi=> ↥(Top.Z p g (w i))) m (λi=>z p g (w i)) hz,
  ZJ,qS,←bD,←bD]
 simp[WV,zF]
end
section
variable{p:qF}[Qp p]{H:Type*}[qN H]
def LV{B C:Type*}[qN B][qN C]{g:qJ G}{h:qJ H}{b:qJ B}{c:qJ C}(u:A3 g h)(v:A3 b c):A3 (zN g b) (zN h c):=⟨zN u.1 v.1,λx=>zI (u.2 x.1) (v.2 x.2)⟩
lemma NA{g:qJ G}{h:qJ H}{a:(qB p)ˣ}(e:A3 g h)(j:Top.Z p g a<=Top.K p g a):Top.Z p h a<=Top.K p h a:=by
 rw[←Top.HO p _ e.1 e.2,
  ←Top.JI p _ (f:=e.1.toMonoidHom) e.1.surjective e.2];exact Subgroup.map_mono j
def reindex{ι κ:Type*}{b:ι → (qB p)ˣ}{b':κ → (qB p)ˣ} (d:ι ≃ κ) (k :∀ i,b' (d i) = b i):A3 (action b) (action b') :=
  ⟨{ toEquiv := uA.trans ((d.arrowCongr (Equiv.refl (qB p))).trans uU)
     map_mul' :=λ_ _ => rfl },
   λv => by
    apply uA.injective;funext j
    change (b (d.symm j):qB p)*v.toAdd (d.symm j) =
      (b' j:qB p)*v.toAdd (d.symm j)
    rw[←k,d.apply_symm_apply]⟩
def Qj(a:(qB p)ˣ)(s:qF):A3 (action (λ_:qP s=>a)) (action (AD (λ_:Unit=>a) (λ_=>s))):=reindex (ι:=qP s) (κ:=Σ _:Unit,qP s) ⟨λj=>⟨(),j⟩,λi=>i.2,λ_=>rfl,λ_=>rfl⟩ (λ_=>rfl)
lemma M13(g:qJ G)[qI G](a:(qB p)ˣ)(s:qF)
  (j:Top.Z p g a<=Top.K p g a):
  (1:qL)/qD (AZ (zN g (action (λ_:qP s=>a))))=
   ((1:qL)/qD (AZ g)) *
    ((p:qL)^(-((s:qY)*((Top.e p g a:qY)+z p g a)))/AE.G p s):=by
 let w:Unit->(qB p)ˣ:=λ_=>a;let m:Unit->qF:=λ_=>s;have k:vN w:=λ_ _ _=>Subsingleton.elim _ _;let u:=LV (A3.refl g) (Qj a s);rw[zG ((E0 _).trans (u.conj.trans (E0 _).symm))]
 change 1/(qD (AZ (By g w m)):qL)=_;rw[Q1 g k m (λ_=>j),Fintype.prod_unique];dsimp[w,m];rw[ZU,ZU,mul_inv,zpow_neg,←uM,←vF,fG,WD,mul_inv,zM (AE.G p s)⁻¹]
end
section
variable{p:qF}[Qp p]
def SE(V:Type*)[qW V][qZ (qB p) V][qI V]{n:qF}(h:qD V=p^n):V ≃+ (qP n->qB p):=by rw[jK (K:=qB p),vX] at h;exact(Module.finBasisOfFinrankEq (qB p) V (kE (qU:p.Prime).one_lt h)).equivFun.toAddEquiv
def Rt(g:qJ G)[qI G](a:(qB p)ˣ):(G⧸Top.K p g a)≃*BV p (qP (Top.e p g a)):=by
 let _:=Top.Dd p g a;let _:qZ (qB p) (zQ (G⧸Top.K p g a)):=
  cN (λx=>Top.E2 p g a x.toMul);exact AddEquiv.toMultiplicativeRight
  (SE (p:=p) (zQ (G⧸Top.K p g a)) (Top.De p g a))
variable{Ω:Type*}{w:Ω->(qB p)ˣ}
def Dh(g:qJ G)[qI G](k:vN w)(b:∀x:G,(∀i,x∈Top.K p g (w i))->x=1):A3 g (action (AD w (λi=>Top.e p g (w i)))):=by
 let m(i:Ω):=Top.e p g (w i);let q(i:Ω):=kM (Top.K p g (w i));let f(i:Ω):=Rt g (w i);let F:G→*BV p (Σ i,qP (m i)):=
  MonoidHom.mk' (λx=>uU (λj=>(f j.1 (q j.1 x)).toAdd j.2))
   (λx y=>qC uU (funext λj=>zB (qC uA
    (qT ((f j.1).toMonoidHom.comp (q j.1)) x y)) j.2))
 let c:vN F:=by
  apply(injective_iff_map_eq_one _).mpr;intro x u;apply b x;intro i;apply(yF _).mp;apply(map_eq_one_iff _ (f i).injective).mp;exact uA.injective (funext λt=>zB (qC uA u) ⟨i,t⟩)
 let d:vA F:=by
  intro y;let v(i:Ω):BV p (qP (m i)):= .ofAdd λt=>y.toAdd ⟨i,t⟩;choose r h using λi=>jV (Top.K p g (w i))
   ((f i).symm (v i));let t:=Function.extend w r (λ_=>1);let⟨x,u⟩:=Top.Lt (p:=p) (g:=g)
   (λa=>kM (Top.K p g a) (t a));refine⟨x,uA.injective (funext ?_)⟩;rintro⟨i,j⟩;let o:q i x=kM (Top.K p g (w i)) (t (w i)):=zB u (w i);rw[show t (w i)=r i from k.extend_apply _ _ i,h] at o;change (f i (q i x)).toAdd j=_;rw[o,TI];rfl
 refine⟨vH F ⟨c,d⟩,λx=> ?_⟩;apply uA.injective;funext j;change (f j.1 (q j.1 (g x))).toAdd j.2=
  (w j.1:qB p)*(f j.1 (q j.1 x)).toAdd j.2;let n:q j.1 (g x)=q j.1 x^(w j.1:qB p).val:=
  Top.FA p g (w j.1) x;simp[n]
variable{g:qJ G}{s:qH (qB p)ˣ}[qI G]
def Pc(R:Top.Bu p g s)(j:vN w)(k:∀a,a∈s↔a∈zJ w):A3 R.DB (action (AD w (λi=>Top.e p R.DB (w i)))):=by
 apply Dh R.DB j;intro x q
 let c:x.val∈R.core:=by
  apply R.Qc;intro a o;obtain⟨i,rfl⟩:=(k a).mp o;exact Top.Cy p (w i) (g:=R.DB) (g':=g) (f:=R.At.subtype)
   R.Sd ⟨x,q i,rfl⟩
 exact qV ((R.HT.mp x.2).symm.trans (R.Ek.mp c))
end
end A4
end
namespace A5
section
variable(k:Type*)[vE k]{G Q:Type*}[qN G][qN Q](π:G→*Q)
lemma KE(g:G≃*G)(h:Q≃*Q)(comm:∀x,π (g x)=h (π x))(x:E k Q):DP k π (pull k h x)=pull k g (DP k π x):=by
 obtain⟨z,rfl⟩:=(vQ (Ac k Q)).mkQ_surjective x;apply qC ((vQ (Ac k G)).mkQ)
  (show BN k π (J6 h z)=J6 g (BN k π z) from ?_);apply qV;funext x y;change z.1 (h (π x)) (h (π y))=z.1 (π (g x)) (π (g y));rw[comm,comm]
lemma MN(j:vA π):vN (BN k π):=by intro r s h;apply qV;funext q o;obtain⟨x,rfl⟩:=j q;obtain⟨y,rfl⟩:=j o;exact zB (zB (qC jD h) x) y
lemma Sn(j:vA π)(z:Z k G) (b:∀d∈π.ker,∀x,z.1 d x=0∧z.1 x d=0):∃w:Z k Q,BN k π w=z:=by
 obtain⟨s,hs⟩:=j.hasRightInverse;have hs(q):π (s q)=q:=hs _
 let w(x y:Q):=z.1 (s x) (s y)
 have he(x y:G):w (π x) (π y)=z.1 x y:=by
  have c:s (π x)*x⁻¹∈π.ker:=by simp[hs]
  have g:(s (π y))⁻¹*y∈π.ker:=by simp[hs]
  have e:=z.2.2.2 (s (π x)*x⁻¹) x (s (π y));rw[(b _ c _).1,(b _ c _).1,yY,jB,fW] at e
  have v:=z.2.2.2 x (s (π y)) ((s (π y))⁻¹*y);rw[(b _ g _).2,(b _ g _).2,yY,jB,zP] at v
  exact e.trans v
 refine⟨⟨w,?_⟩,qV (funext λx=>funext (he x))⟩
 refine⟨?_,?_,?_⟩ <;> simp only [implies_true,j.forall,←jE π,←qT π,he,z.2.1,z.2.2.1,z.2.2.2]
end
end A5
namespace A5
section
variable{k:Type*}[vE k]{G Q:Type*}[qN G][qN Q](π:G→*Q){g:G≃*G}{h:Q≃*Q}(comm:∀x,π (g x)=h (π x))(b:kˣ)
include comm in
lemma Jn(z:Z k Q):BN k π (DM h b z)=DM g b (BN k π z):=by
 apply qV;funext x y;exact qC (λu=>u-(b:k)*z.1 (π x) (π y))
  (congrArg₂ z.1 (comm x).symm (comm y).symm)
def C1(comm:∀x,π (g x)=h (π x)):AS h b→ₗ[k] AS g b where
 toFun v:=⟨(BN k π v.1.1,B4 k π v.1.2),(E5 g b _).mpr <| by erw[←Jn π comm,(E5 h b v.1).mp v.2,Fs]⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma RJ(j:vA π):vN (C1 π b comm):=by intro v w e;apply qV;refine zI (MN k π j (qC (λy:AS g b=>y.val.1) e)) ?_;apply qV;funext q;obtain⟨x,rfl⟩:=j q;exact qC (λy:AS g b=>y.val.2.1 x) e
lemma Jm(r:N k Q):C1 π b comm (AM h b r)=AM g b (B4 k π r):=
 qV (zI (Fs k π r) (qV (funext λx=>qC (λy=>r.1 y-(b:k)*r.1 (π x)) (comm x).symm)))
def Ce(comm:∀x,π (g x)=h (π x)):H h b→ₗ[k] H g b:=(vQ (AM h b)).mapQ _ (C1 π b comm) <| by rintro _ ⟨r,rfl⟩;exact⟨B4 k π r,(Jm π comm b r).symm⟩
lemma Ls(j:vA π)(z:Z k Q)(r:N k G) (b:B4 k π.ker.subtype r=0) (g:Ac k G r=BN k π z):∃s:N k Q,B4 k π s=r:=by
 obtain⟨s,hs⟩:=j.hasRightInverse;have hs(q):π (s q)=q:=hs _
 have e(x):r.1 (s (π x))=r.1 x:=by
  let d:=x⁻¹*s (π x)
  have a:d∈π.ker:=by simp[d,hs]
  have v:r.1 d=0:=qC (λu:N k π.ker=>u.1 ⟨_,a⟩) b
  have c:r.1 (x*d)-r.1 x-r.1 d=z.1 (π x) (π d):=qC (λu:Z k G=>u.1 x d) g
  rw[zO.mp a,z.2.2.1,v,ZK,show x*d=s (π x) from zP _ _] at c;exact gE.mp c
 exact⟨⟨λq=>r.1 (s q),by have h:=e 1;rw[jE] at h;exact h.trans r.2⟩,qV (funext e)⟩
def BB(comm:∀x,π (g x)=h (π x)):qJ π.ker:=(g.subgroupMap π.ker).trans (uX <| by
  ext x;erw[xB,zO,zO,←h.injective.eq_iff,←comm,g.apply_symm_apply,jE])
structure Kh(v:AS g b)(χ:N k π.ker):Prop where
 symm:∀(d:π.ker) (x:G),v.1.1.1 d x=v.1.1.1 x d
 mul:∀d e:π.ker,χ.1 (d*e)=χ.1 d+χ.1 e+v.1.1.1 d e
 equiv:∀d:π.ker,χ.1 (BB π comm d)=(b:k)*χ.1 d+v.1.2.1 d
lemma Mm(j:vA π)(c:π.ker<=vK G) (v:AS g b) (χ:N k π.ker) (o:Kh π comm b v χ):∃(w:AS h b) (r:N k G),B4 k π.ker.subtype r=χ ∧C1 π b comm w=v-AM g b r:=by
 let z:=v.1.1
 have sj:=j
 choose u hu using j;let s (q:Q):=(u 1)⁻¹*u q
 have hs(q:Q):π (s q)=q:=by simp[s,hu]
 let δ (x:G):π.ker:=⟨(s (π x))⁻¹*x,by
  rw[zO,qT,jN,hs,jX]⟩
 let r (x:G):=χ.1 (δ x)+z.1 (s (π x)) (δ x)
 have hd(d:π.ker):r d=χ.1 d:=by
  have c:s (π d)=1:=by simp[zO.mp d.2,s]
  have g:δ d=d:=by
   apply qV;change (s (π d))⁻¹*d.1=d.1;simp[c]
  unfold r;rw[g,c,z.2.1,jB]
 have hr'(x:G)(d:π.ker):r (x*d)=r x+χ.1 d+z.1 x d:=by
  have dπ:π (x*d)=π x:=by rw[qT,zO.mp d.2,zT]
  have g:δ (x*d)=δ x*d:=by
   apply qV;change (s (π (x*d)))⁻¹*(x*d)=((s (π x))⁻¹*x)*d;rw[dπ,qS]
  have i:s (π x)*(δ x).val=x:=zP _ _;have m:=z.2.2.2 (s (π x)) (δ x) d;rw[i] at m;unfold r
  rw[g,dπ,o.mul,Subgroup.coe_mul,add_assoc (χ.1 (δ x)+χ.1 d),←m]
  abel
 let t:N k G:=⟨r,(hd 1).trans χ.2⟩
 let V:=v-AM g b t
 have i:∀d∈π.ker,∀x,V.1.1.1 d x=0 ∧ V.1.1.1 x d=0:=by
  intro d hD x;let e:π.ker:=⟨d,hD⟩;have m:=qQ.mp (c hD) x
  change v.1.1.1 e x-(r (d*x)-r e-r x)=0 ∧
   v.1.1.1 x e-(r (x*e)-r x-r e)=0
  rw[←m,o.symm e x,hr' x e,hd e]
  constructor<;>abel
 have n:B4 k π.ker.subtype V.1.2=0:=by
  apply qV;funext e;change v.1.2.1 e-(r (BB π comm e)-(b:k)*r e)=0;rw[hd,hd,o.equiv];abel
 obtain⟨u,a⟩:=Sn k π sj V.1.1 i
 have f:DM g b V.1.1=Ac k G V.1.2:=(E5 g b _).mp V.2
 obtain⟨s,h⟩:=Ls π sj (DM h b u) V.1.2 n (by rw[Jn π comm,a,f])
 exact⟨⟨(u,s),(E5 _ _ _).mpr (MN k π sj (by rw[Jn π comm,Fs,a,h,f]))⟩,t,qV (funext hd),qV (zI a h)⟩
lemma RF(w:AS h b)(r:N k G) (j:AM g b r=C1 π b comm w):B4 k π.ker.subtype r∈vG (AM (BB π comm) b):=by
 rw[vP,←Jm π.ker.subtype (g:=BB π comm) (h:=g) (λ_=>rfl),j]
 apply qV;refine zI (qV ?_) (qV ?_)
 ·funext x y
  change w.1.1.1 (π x) (π y)=0;rw[zO.mp x.2,w.1.1.2.1]
 ·funext x
  change w.1.2.1 (π x)=0;rw[zO.mp x.2];exact w.1.2.2
lemma SM(s:N k Q):B4 k π.ker.subtype (B4 k π s)=0:=by apply qV;funext d;change s.1 (π d)=0;rw[zO.mp d.2];exact s.2
end
end A5
namespace A5
section
open Module
variable{G Q:Type*}[qN G][qN Q](π:G→*Q){g:G≃*G}{h:Q≃*Q}(comm:∀x,π (g x)=h (π x))(p:qF)[Qp p](a:(qB p)ˣ)
set_option maxHeartbeats 500000 in
lemma Pd(j:vA π):∃f:↥(vG (Ce π a comm))→ ↥(vG (AM (BB π comm) a)),vN f ∧∀x,∃(w:AS h a) (u:N (qB p) G),(cB w:H h a)=x.val∧AM g a u=C1 π a comm w ∧(f x).val=B4 (qB p) π.ker.subtype u:=by
 let X:=vG (Ce π a comm);let Y:=vG (AM (BB π comm) a);let R:=B4 (qB p) π.ker.subtype
 have lift(x:X):∃(w:AS h a) (u:N (qB p) G),
   (cB w:H h a)=x.val∧AM g a u=C1 π a comm w:=by
  obtain⟨w,hw⟩:=(vQ (AM h a)).mkQ_surjective x.val;have h:=vP.mp x.2;rw[←hw] at h;change (cB (C1 π a comm w):H g a)=0 at h;rw[wR] at h;obtain⟨u,hu⟩:=h
  exact⟨w,u,hw,hu⟩
 choose w u hw hu using lift;let f (x:X):Y:=⟨R (u x),RF π comm a _ _ (hu x)⟩
 have k:vN f:=by
  intro x y he
  have b:B4 (qB p) π.ker.subtype (u x-u y)=0:=by
   rw[yJ,jI];exact qC jD he
  have c:AM g a (u x-u y)=C1 π a comm (w x-w y):=by rw[yJ,hu,hu,yJ]
  obtain⟨v,he⟩:=Ls π j (w x-w y).val.1 _ b
   (qC (λt:AS g a=>t.val.1) c)
  apply qV;rw[←hw,←hw,Submodule.Quotient.eq]
  exact⟨v,RJ π comm a j (by rw[Jm,he,c])⟩
 exact⟨f,k,λx=>⟨w x,u x,hw x,hu x,rfl⟩⟩
lemma JR[qI G][qI Q](j:vA π) (k:π.ker<=vK G) (c:π.ker<=Top.K p g a):vZ (qB p) (vQ (Ce π a comm))+Top.e p (BB π comm) a= vZ (qB p) (vG (pull (qB p) h-(a:qB p)•uS)) +Top.e p g a:=by
 let X:=vG (Ce π a comm);let Y:=vG (AM (BB π comm) a);obtain⟨f,z,hf⟩:=Pd π comm p a j;choose w u hw hu hf using hf
 have o:vA f:=by
  rintro⟨χ,s⟩;obtain⟨i,hg⟩:=(Fu _ _ _).mp s
  obtain⟨b,t,ht,hb⟩:=Mm π comm a j k 0 χ
   ⟨λ_ _=>rfl,λd e=>(i d e).trans (jB _).symm,
    λd=>(hg d).trans (jB _).symm⟩
  have m:AM g a t=C1 π a comm (-b):=by
   simp_all
  let x:X:=⟨cB (-b),by
   change (cB (C1 π a comm (-b)):H g a)=0;rw[wR]
   exact⟨t,m⟩⟩
  have h:(cB (w x):H h a)=cB (-b):=hw x;rw[Submodule.Quotient.eq] at h;obtain⟨v,hv'⟩:=h
  have n:u x-t-B4 (qB p) π v∈vG (AM g a):=by rw[vP,yJ,yJ,hu,m,←yJ,←hv',Jm,yX]
  have y:B4 (qB p) π.ker.subtype (u x-t-B4 (qB p) π v)=0:=
   qV (funext λd=>(MB p g a ⟨_,n⟩).2.Df (c d.2))
  rw[yJ,SM,ZK,yJ,ht,jI] at y;exact⟨x,qV ((hf x).trans y)⟩
 have h:=zG (wF f ⟨z,o⟩);rw[jK (K:=qB p) (V:= ↥X),jK (K:=qB p) (V:= ↥Y),vX] at h;unfold X Y at h;rw[CH] at h
 rw[←kE (qU:p.Prime).one_lt h,
  LinearMap.finrank_range_add_finrank_ker,D8,CH,
  Top.Jd a j comm c]
end
end A5
section
namespace A9
open A5
variable{p:qF}[Qp p]
variable{D:Type*}[fT D]
def Kd(z:Z (qB p) D):Pair (cE D) (AddEquiv.refl (qB p)) where
 z:=z.1
 t:=λ_=>0
 z_one_left:=z.2.1
 z_one_right:=z.2.2.1
 cocycle:=z.2.2.2
 t_one:=rfl
 lift_eq x y:=by simp
def BH(z:Z (qB p) D)(x:D):qB p:=∑i∈TC p,z.1 (x^i) x
lemma Sw(a:qB p)(z:Z (qB p) D)(x:D):BH (a•z) x=a*BH z x:=by simp[BH,Finset.mul_sum]
lemma Rs(r:N (qB p) D)(x:D)(j:x^p=1):BH (Ac (qB p) D r) x=0:=by
 change (∑i∈TC p,(r.1 (x^i*x)-r.1 (x^i)-r.1 x))=0;simp only[←vI,Finset.sum_sub_distrib (g:=λ_=>r.1 x)];rw[Finset.sum_range_sub (λi=>r.1 (x^i)),j,kP,yX,
  wX,Finset.card_range,fP,kC,xE,ZK]
lemma P9(z:Z (qB p) D)(u:(Kd z).A2):(u^p).fiber=BH z u.base:=by let⟨a,b⟩:=u;rw[Pair.Li,fP,kC,xE,yY];rfl
def CV(x y:qB p):qF:=(x.val+y.val)/p
lemma GE(x y:qB p):p*CV x y+(x+y).val=x.val+y.val:=by rw[CV,ZMod.val_add];exact Nat.div_add_mod _ _
lemma X11(x y w:qB p):CV x y+CV (x+y) w=CV y w+CV x (y+w):=by apply kT (qU:p.Prime).pos;rw[WV,WV];let j:=GE x y;let a:=GE (x+y) w;let k:=GE y w;let b:=GE x (y+w);rw[add_assoc] at a;omega
lemma M19(x:qB p):∑i∈TC p,CV (i•x) x=x.val:=by
 let a(n:qF):
   p*(∑i∈TC n,CV (i•x) x)+(n•x).val=n*x.val:=by
  induction n with
  |zero=>simp
  |succ n k=>
   rw[Finset.sum_range_succ,WV,succ_nsmul,Nat.succ_mul];let j:=GE (n•x) x;omega
 let h:=a p;rw[fP,kC,xE,ZMod.val_zero,jB] at h;exact kT (qU:p.Prime).pos h
variable{V:Type*}[qW V][qZ (qB p) V]
def EY(j:V→ₗ[qB p] qB p):Z (qB p) (qE V):=⟨λx y=>(CV (j x.toAdd) (j y.toAdd):qB p),by
  refine⟨λx=> ?_,λx=> ?_,λx y w=> ?_⟩
  ·simp[CV,Nat.div_eq_of_lt (j x.toAdd).val_lt]
  ·simp[CV,Nat.div_eq_of_lt (j x.toAdd).val_lt]
  ·simp[toAdd_mul,vM,←uM,X11]⟩
lemma RK(j:V→ₗ[qB p] qB p)(x:qE V):BH (EY j) x=j x.toAdd:=by change (∑i∈TC p,(CV (j (x^i).toAdd) (j x.toAdd):qB p))=_;simp only[toAdd_pow,map_nsmul,←wZ,M19,vR]
lemma Ds{k:Type*}[vE k]{G:Type*}[qN G](z:Z k G)(d x y:G)(j:d*x=x*d)(g:d*y=y*d):z.1 d (x*y)-z.1 (x*y) d=(z.1 d x-z.1 x d)+(z.1 d y-z.1 y d):=by
 let a:=z.2.2.2 d x y;let b:=z.2.2.2 x y d;let c:=z.2.2.2 x d y;rw[j] at a;rw[g] at c;linear_combination -a-b+c
lemma QA{k G:Type*}[vE k][qN G](z:Z k G)(x y d:G)(j:x*d=d*x)(b:y*d=d*y):z.1 (x*y) d-z.1 d (x*y)=(z.1 x d-z.1 d x)+(z.1 y d-z.1 d y):=by linear_combination -Ds z d x y j.symm b.symm
lemma NY{k G:Type*}[vE k][qN G](r:N k G)(x y:G)(h:x*y=y*x):(Ac k G r).val x y-(Ac k G r).val y x=0:=by
 change (r.1 (x*y)-r.1 x-r.1 y)-(r.1 (y*x)-r.1 y-r.1 x)=0;rw[h];abel
def skew(z:Z (qB p) (qE V)):V→ₗ[qB p] V→ₗ[qB p] qB p:=(vB (λx:V=>(vB (λy:V=> z.1 (.ofAdd x) (.ofAdd y)-z.1 (.ofAdd y) (.ofAdd x)) (λy w=>Ds z (.ofAdd x) (.ofAdd y) (.ofAdd w) (zM ..) (zM ..))).toZModLinearMap p) (λx y=>yO λd=> QA z (.ofAdd x) (.ofAdd y) (.ofAdd d) (zM ..) (zM ..))).toZModLinearMap p
lemma He(z:Z (qB p) (qE V))(x y:V):skew z x y=z.1 (.ofAdd x) (.ofAdd y)-z.1 (.ofAdd y) (.ofAdd x):=rfl
lemma pow_eq_one(p:qF)[Qp p]{V:Type*}[qW V][qZ (qB p) V](x:qE V):x^p=1:=by apply uA.injective;rw[toAdd_pow,←zV (qB p),kC,cV,toAdd_one]
def C2(p:qF)[Qp p]{V:Type*}[qW V][qZ (qB p) V](g:qJ (qE V)):V→ₗ[qB p] V:=(uB.symm g).toAddMonoidHom.toZModLinearMap p
lemma T17(z:Z (qB p) (qE V))(x:V)(a:qB p):BH z (.ofAdd (a•x))=a*BH z (.ofAdd x):=by
 let c:=Kd z;let v:=c.sec (.ofAdd x);let j:=P9 z;let k:v^p=c.incl (.ofAdd (BH z (.ofAdd x))):=
  Pair.A2.ext ((zD c.proj v p).trans (pow_eq_one p _)) (j _)
 let hb:(v^a.val).base= .ofAdd (a•x):=by refine(zD c.proj v _).trans ?_;erw[←ofAdd_nsmul,←zV (qB p),vR]
 rw[←hb,←j,pow_right_comm,k,←zD,←ofAdd_nsmul,fP,vR];rfl
section
open Module
variable{ι:Type*}[zE ι](b:Basis ι (qB p) V)
abbrev BQ(ι:Type*)[zE ι]:={q:ι×ι// q.1<q.2}
def Ck:Z (qB p) (qE V)→ₗ[qB p] (BQ ι ⊕ ι->qB p) where
 toFun z:=wS (λq=>skew z (b q.1.1) (b q.1.2))
  (λi=>BH z (.ofAdd (b i)))
 map_add' z w:=by
  funext j;cases j<;>simp[He,BH,kJ];abel
 map_smul' a z:=by
  funext j;cases j<;>simp[He,Sw,WF]
open A4 in
lemma L15[qK ι]:vG (Ck b)=vQ (Ac (qB p) (qE V)):=by
 apply jM
 ·intro z hz
  rw[vP] at hz
  have k:skew z=0:=by
   have ht(i j:ι) (h:i < j):skew z (b i) (b j)=0:=
    zB hz (.inl ⟨(i,j),h⟩)
   apply b.ext;intro i;apply b.ext;intro j;change skew z (b i) (b j)=0
   rcases lt_trichotomy i j with h|rfl|h
   ·exact ht i j h
   ·simp[He]
   ·exact gE.mpr (gE.mp (ht j i h)).symm
  have he(x y:qE V):z.1 x y=z.1 y x:=
   gE.mp (xI (xI k x.toAdd) y.toAdd)
  let c:=Kd z;let t (i:ι):=c.sec (uU (b i))
  have ht(i):t i∈Top.Z p c.lift 1:=by
   rw[Top.Aa];have a:BH z (uU (b i))=0:=zB hz (.inr i)
   refine⟨qQ.mpr λu=>((c.G8 _ _).mpr
    ⟨zM _,he _⟩ u).symm,?_,?_⟩
   ·exact Pair.A2.ext ((zD c.proj _ _).trans (pow_eq_one p _)) ((P9 z _).trans a)
   ·let _:qR (1 < p):=⟨(qU:p.Prime).one_lt⟩
    rw[Units.val_one,ZMod.val_one,ZW];exact Pair.A2.ext rfl (jB _)
  let d:=uB b.equivFun.toAddEquiv
  obtain⟨F,g⟩:=via (b:=λ_:ι=>1) c.proj c.lift d.symm.toMonoidHom (λi=>⟨t i,ht i,d.eq_symm_apply.mpr (by
   change uU (b.equivFun (b i))=Ag p i;apply qC uU;funext j;simp[xM,ZT])⟩)
  let s:=F.val.comp d.toMonoidHom;have a (x):(s x).base=x:=(vS g (d x)).trans (d.symm_apply_apply x)
  refine⟨⟨λx=>(s x).fiber,by change (s 1).fiber=0;rw[jE];rfl⟩,?_⟩
  apply qV;funext x y;change (s (x*y)).fiber-(s x).fiber-(s y).fiber=c.z x y;rw[qT,Pair.Eh,a,a]
  abel
 
 ·rintro _ ⟨r,rfl⟩
  rw[vP];funext j
  rcases j with ⟨⟨i,j⟩,_⟩|i
  ·exact NY r (uU (b i)) (uU (b j)) (zM _ _)
  ·exact Rs r (.ofAdd (b i)) (pow_eq_one p _)
lemma B14:vA (Ck b):=by
 intro t;let m (i j:ι):qB p:=if h:i < j then t (.inl ⟨(i,j),h⟩) else 0;let B:=b.constr (qB p) (λi=>b.constr (qB p) (m i))
 have hB(i j:ι):B (b i) (b j)=m i j:=by simp[B]
 let z:Z (qB p) (qE V):=
  ⟨λx y=>B x.toAdd y.toAdd,by
   refine⟨by simp,by simp,?_⟩
   intro x y z;simp[toAdd_mul,vM,TA]
   abel⟩
 let τ:=b.constr (qB p) (λi=>t (.inr i));refine⟨z+EY τ,?_⟩;rw[vM];funext j
 rcases j with ⟨⟨i,j⟩,h⟩|i
 ·change i < j at h
  change B (b i) (b j)-B (b j) (b i)+skew (EY τ) (b i) (b j)=_;rw[hB,hB,He];simp[m,h,h.not_gt,EY,CV,xC]
 ·change BH z (.ofAdd (b i))+BH (EY τ) (.ofAdd (b i))=_
  have k:BH z (.ofAdd (b i))=0:=by
   refine Finset.sum_eq_zero λn _=> ?_;change B ((uU (b i))^n).toAdd (b i)=0;rw[toAdd_pow,toAdd_ofAdd,map_nsmul,wL,hB];simp[m]
  rw[k,RK];simp[τ]
def Dh[qK ι]:E (qB p) (qE V) ≃ₗ[qB p] (BQ ι ⊕ ι->qB p):=(Submodule.quotEquivOfEq _ _ (L15 b).symm).trans ((Ck b).quotKerEquivOfSurjective (B14 b))
def Ma(w:ι->(qB p)ˣ):BQ ι ⊕ ι->(qB p)ˣ| .inl q=>w q.1.1*w q.1.2| .inr i=>w i
lemma SR[qK ι](w:ι->(qB p)ˣ)(g:qJ (qE V)) (k:∀i,C2 p g (b i)=(w i:qB p)•b i) (u:E (qB p) (qE V)) (j:BQ ι ⊕ ι):Dh b (pull (qB p) g u) j= (Ma w j:qB p)*Dh b u j:=by
 obtain⟨z,rfl⟩:=(vQ (Ac (qB p) (qE V))).mkQ_surjective u
 rcases j with ⟨⟨i,j⟩,_⟩|i
 ·change skew z (C2 p g (b i)) (C2 p g (b j))=
   ((w i*w j:(qB p)ˣ):qB p)*skew z (b i) (b j)
  rw[k,k,uJ,uJ,wL,fO,fO,
   Units.val_mul,qS,WT]
 ·change BH (BN (qB p) g.toMonoidHom z) (.ofAdd (b i))=
   (w i:qB p)*BH z (.ofAdd (b i))
  rw[←T17,←k];simp[BH,W10,zD];rfl
def M9{I X:Type*}[qW X][qZ (qB p) X] (F:X→ₗ[qB p] X) (c:X ≃ₗ[qB p] (I->qB p)) (w:I->(qB p)ˣ) (h:∀x i,c (F x) i=(w i:qB p)*c x i) (a:(qB p)ˣ):↥(vG (F-(a:qB p)•uS)) ≃ₗ[qB p]
   ({i// w i=a}->qB p):=by
 refine LinearEquiv.ofBijective (LinearMap.pi λi=>((LinearMap.proj i.1).comp c.toLinearMap).comp (vG (F-(a:qB p)•uS)).subtype) ⟨?_,?_⟩
 ·apply(injective_iff_map_eq_zero _).mpr;intro x hx;apply qV;apply c.injective;funext i;rw[Submodule.coe_zero,wU,WQ]
  by_cases j:w i=a
  ·exact zB hx ⟨i,j⟩
  have k:F x.val=(a:qB p)•x.val:=gE.mp (vP.mp x.2)
  have b:=h x.val i;rw[k,uJ,WP,fO] at b
  by_contra hn;exact j (Units.ext (gD hn b.symm))
 ·intro t
  let v (i:I):=if j:w i=a then t ⟨i,j⟩ else 0
  have d:F (c.symm v)=(a:qB p)•c.symm v:=by
   apply c.injective;funext i;rw[h,uJ,WP,fO,c.apply_symm_apply]
   by_cases j:w i=a<;>simp[v,j]
  refine⟨⟨c.symm v,vP.mpr (gE.mpr d)⟩,?_⟩;funext i;change c (c.symm v) i.1=_;rw[c.apply_symm_apply];exact dif_pos i.2
variable[qK ι]
lemma Mc(_j:2 < p)(b:Basis ι (qB p) V)(w:ι->(qB p)ˣ) (g:qJ (qE V)) (k:∀i,C2 p g (b i)=(w i:qB p)•b i) (a:(qB p)ˣ):vZ (qB p) (vG (pull (qB p) g-(a:qB p)•uS))=
   qD {q:ι×ι// q.1 < q.2∧w q.1*w q.2=a}+qD {i// w i=a}:=by
 let e:=M9 (pull (qB p) g) (Dh b) (Ma w)
  (SR b w g k) a
 rw[e.finrank_eq,Module.finrank_pi,←jG,
  zG Equiv.subtypeSum,Nat.card_sum]
 exact qC (λn=>n+qD {i// w i=a}) (zG
  (Equiv.subtypeSubtypeEquivSubtypeInter (λq:ι×ι=>q.1 < q.2)
   (λq=>w q.1*w q.2=a)))
end
section
open Finset
variable{A I J:Type*}[CommMonoid A][uG A][qK I][zE I]
def M (w:I->A)(a:A)(m:I->qF):qF:=(∑i,∑j,if i<j∧w i*w j=a then m i*m j else 0)+∑i,if w i*w i=a then (m i).choose 2 else 0
def BF(w:I->A)(a:A)(m n:I->qF):qF:=∑i,∑j,if w i*w j=a then m i*n j else 0
def AJ(w:I->A)(a:A)(m:I->qF):qF:=∑i,if w i*w i=a then m i else 0
lemma Sf(n:qF):2*n.choose 2+n=n*n:=by
 have k:2*(n.choose 2:qL)+n=(n:qL)*n:=by rw[uD];ring
 exact_mod_cast k
lemma FH(w:I->A)(a:A)(m:I->qF):BF w a m m=2*M w a m+AJ w a m:=by
 let U(i j:I):=if i<j∧w i*w j=a then m i*m j else 0;let B(i:I):=if w i*w i=a then m i*m i else 0
 let f:BF w a m m=
   ∑i,∑j,(U i j+U j i+if j=i then B i else 0):=by
  apply bA rfl;intro i _;apply bA rfl;intro j _;rcases lt_trichotomy i j with c|rfl|d
  ·simp[U,c,c.not_gt,c.ne']
  ·simp[U,B]
  ·simp[U,d,d.not_gt,d.ne,zM (w j) (w i),zM (m j) (m i)]
 let g:(∑i,∑j,U j i)= ∑i,∑j,U i j:=bE
 let e: ∑i,B i=2*(∑i,if w i*w i=a then (m i).choose 2 else 0)
   +AJ w a m:=by
  rw[AJ,bG,←bC];apply bA rfl;intro i _;by_cases h:w i*w i=a<;>simp[h,B,Sf]
 rw[f];simp only[bC,g,sum_ite_eq',bI,ite_true,e];change _=2*((∑i,∑j,U i j)+_)+_;omega
omit [zE I] in
lemma HW(w:I->A)(a:A)(m n:I->qF):BF w a m n=BF w a n m:=by unfold BF;rw[bE];apply bA rfl;intro i _;apply bA rfl;intro j _;rw[zM (w j),zM (m j)]
omit [zE I] in
lemma H7(w:I->A)(a:A)(m n r:I->qF):BF w a m (n+r)=BF w a m n+BF w a m r:=by simp[BF,yS,mul_add,ite_add_ite,←bC]
lemma JF(w:I->A)(a:A)(m n:I->qF):M w a (m+n)=M w a m+M w a n+BF w a m n:=by
 have j:AJ w a (m+n)=AJ w a m+AJ w a n:=by simp[AJ,yS,←bC,ite_add_ite,jB]
 have h:=FH w a (m+n)
 rw[H7,HW _ _ (m+n) m,HW _ _ (m+n) n,H7,H7,FH,FH,HW _ _ n m,j] at h
 omega
variable[qK J]
def BD(f:J->I)(i:I):qF:=qD {j// f j=i}
omit [zE I] in
lemma GG[uG I](f:J->I)(v:I->qF):∑j,v (f j)= ∑i,BD f i*v i:=by rw[←sum_fiberwise' univ f v];simp[sum_const,fO,BD,jG,zZ]
lemma Ho[zE J](w:I->A)(a:A)(f:J->I):qD {q:J×J// q.1 < q.2∧w (f q.1)*w (f q.2)=a}= M w a (BD f):=by
 have h:=FH (w∘f) a (λ_=>1)
 have k:BF (w∘f) a (λ_=>1) (λ_=>1)=BF w a (BD f) (BD f):=by
  unfold BF;simp only [xF,zT];rw[GG f (λi=> ∑j,if w i*w (f j)=a then 1 else 0)];refine bA rfl λi _=> ?_;rw[GG f (λj=>if w i*w j=a then 1 else 0),bG];simp[mul_ite]
 rw[k,FH,AJ,AJ] at h;simp only [xF] at h;rw[GG f (λi=>if w i*w i=a then 1 else 0)] at h
 simp only [mul_ite,zT,xP] at h
 have e:M (w∘f) a (λ_=>1)=M w a (BD f):=by omega
 rw[←e,jG,zZ,card_filter,Fintype.sum_prod_type];simp[M]
def CW(w:I->A)(i:I):qF:=if w i=1 then 1 else 0
omit [zE I] in
lemma Ny(w:I->A)(k:vN w)(b:1∈zJ w)(a:A)(v:I->qF):BF w a v (CW w)= ∑i,if w i=a then v i else 0:=by
 let⟨e,c⟩:=b;apply bA rfl;intro i _;rw[sum_eq_single e]
 ·simp[c,CW]
 ·intro j _ hj;let d:w j≠1:=λh=>hj (k (h.trans c.symm));simp[CW,d]
 ·simp
lemma QR(w:I->A)(j:vN w)(k:1∈zJ w)(a:A):M w a (CW w)=0:=by
 have h:=FH w a (CW w);rw[Ny _ j k] at h
 have z:(∑i,if w i=a then CW w i else 0)=AJ w a (CW w):=bA rfl λi _=>by by_cases b:w i=1<;>simp[CW,b]
 omega
end
section
open Module
variable{I J:Type*}[qK I][zE I][qK J]
lemma Ed(b:Basis J (qB p) V)(w:J->(qB p)ˣ) (g:qJ (qE V)) (k:∀i,C2 p g (b i)=(w i:qB p)•b i) (a:(qB p)ˣ):Top.e p g a=qD {j// w j=a}:=by
 have:qI V:=Finite.of_injective b.equivFun b.equivFun.injective;let c:(V→ₗ[qB p] qB p) ≃ₗ[qB p] (J->qB p):=(b.constr (qB p)).symm
 have h (x:V→ₗ[qB p] qB p) (i:J):
   c ((C2 p g).dualMap x) i=(w i:qB p)*c x i:=by
  change x (C2 p g (b i))=(w i:qB p)*x (b i);rw[k,uJ,fO]
 have d:=zG ((show {χ:qE V->qB p// Top.B8 p g a χ} ≃ ↥(vG ((C2 p g).dualMap-(a:qB p)•uS)) from {
  toFun χ:=⟨(vB (λx:V=>χ.1 (uU x)) (λx y=>χ.2.mul (uU x) (uU y))).toZModLinearMap p,
   vP.mpr (gE.mpr (yO λx=>χ.2.scalar (uU x)))⟩
  invFun τ:=⟨λx=>τ.1 x.toAdd,λx y=>vM τ.1 x.toAdd y.toAdd,λx=>xI (gE.mp (vP.mp τ.2)) x.toAdd⟩
  left_inv _:=rfl
  right_inv _:=rfl }).trans (M9 _ c w h a).toEquiv)
 rw[Top.Hi,vJ,vX] at d;exact kE (qU:p.Prime).one_lt d
omit [qK I][zE I] in
lemma Q4(b:Basis J (qB p) V)(w:I->(qB p)ˣ) (k:vN w) (f:J->I) (g:qJ (qE V)) (c:∀j,C2 p g (b j)=(w (f j):qB p)•b j) (i:I):Top.e p g (w i)=BD f i:=by
 rw[Ed b (w∘f) g c];exact zG (Equiv.subtypeEquivRight λ_=>k.eq_iff)
lemma Jk(k:2 < p)(b:Basis J (qB p) V)(w:I->(qB p)ˣ) (c:vN w) (d:1∈zJ w) (f:J->I) (g:qJ (qE V)) (v:∀j,C2 p g (b j)=(w (f j):qB p)•b j) (a:(qB p)ˣ):
  vZ (qB p) (vG (pull (qB p) g-(a:qB p)•uS))= M w a (λi=>Top.e p g (w i)+if w i=1 then 1 else 0):=by
 let _:zE J:=LinearOrder.lift' (kK J) (kK J).injective;rw[Mc k b (w∘f) g v];simp only [xF]
 change _+qD {j// w (f j)=a}=M w a ((λi=>Top.e p g (w i))+CW w)
 rw[show (λi=>Top.e p g (w i))=BD f from funext (Q4 b w c f g v),JF,QR _ c d,jB,Ho,Ny _ c d];congr 1;rw[jG,zZ,Finset.card_filter]
 rw[GG f (λi=>if w i=a then 1 else 0)];simp[mul_ite]
lemma Z13{A:Type*}[fT A][uG A](w:I->A)(g:vN w)(f:J->I)(a:A)(e:A->qF)(v:∀b,b∉zJ w->e b=0):BF w a (λi=>e (w i)) (BD f)= ∑j,e (a/w (f j)):=by
 rw[GG f (λi=>e (a/w i)),BF,Finset.sum_comm];apply vU rfl;intro j _;by_cases h:a/w j∈zJ w
 ·let⟨i,c⟩:=h;rw[Finset.sum_eq_single i]
  ·rw[WE (eq_div_iff_mul_eq'.mp c),c,zM]
  ·intro k _ o;exact wT (λd=>o (g ((eq_div_iff_mul_eq'.mpr d).trans c.symm)))
  ·simp
 ·rw[v _ h,xP];apply Finset.sum_eq_zero;intro i _;exact wT (λc=>h ⟨i,eq_div_iff_mul_eq'.mpr c⟩)
end
end A9
end
section
namespace Al
open A5
variable{k A P:Type*}[vE k][qN A][qN P]
abbrev Ae(g:qJ A)(a:kˣ):=vG (pull k g-(a:k)•uS)
lemma K3(g:qJ A)(a:kˣ)(u:E k A):u∈Ae g a↔pull k g u=(a:k)•u:=by
 rw[Ae,vP,LinearMap.sub_apply,wL,
  LinearMap.id_apply,jI]
section
open Module
variable{p:qF}[Qp p]{V:Type*}[qW V][qZ (qB p) V]{ι:Type*}(b:Basis ι (qB p) V)
private abbrev M (V:Type*):=qE V
def row(z:Z (qB p) (A×M V))(x:A):V→ₗ[qB p] qB p:=(vB (λv:V=>z.1 (x,1) (1,uU v)-z.1 (1,uU v) (x,1)) (by
   intro u v
   simpa only [Prod.mk_mul_mk,zY] using!
    A9.Ds z (x,1) (1,uU u) (1,uU v) (by simp) (by simp))).toZModLinearMap p
def Q3(b:Basis ι (qB p) V):Z (qB p) (A×M V)→ₗ[qB p] (ι->zQ A→+ qB p) where
 toFun z i:=vB (λx=>row z x.toMul (b i)) (by
  intro x y
  simpa only [Prod.mk_mul_mk,zY] using!
   A9.QA z (x.toMul,1) (y.toMul,1) (1,uU (b i)) (by simp) (by simp))
 map_add' _ _:=funext λ_=>uQ λ_=>add_sub_add_comm _ _ _ _
 map_smul' a z:=funext λi=>uQ λx=>(smul_sub a (z.1 (x.toMul,1) (1,uU (b i))) (z.1 (1,uU (b i)) (x.toMul,1))).symm
def E8:Z (qB p) (A×M V)→ₗ[qB p] E (qB p) A×E (qB p) (M V)×(ι->zQ A→+ qB p):=(((vQ (Ac (qB p) A)).mkQ).comp (BN _ (wA A (M V)))).prod ((((vQ (Ac (qB p) (M V))).mkQ).comp (BN _ (cJ A (M V)))).prod (Q3 b))
lemma Q12(A:Type*)[qN A]:vG (E8 (A:=A) b)=vQ (Ac (qB p) (A×(M V))):=by
 apply jM
 ·intro z hz
  rw[vP] at hz
  have j:(cB (BN (qB p) (wA A (M V)) z):E (qB p) A)=0:=
   qC cK hz
  have k:(cB (BN (qB p) (cJ A (M V)) z):E (qB p) (M V))=0:=
   qC (λx=>x.2.1) hz
  rw[wR] at j k;obtain⟨r,hr⟩:=j;obtain⟨s,hs⟩:=k
  have c:Q3 b z=0:=qC (λx=>x.2.2) hz
  have hrow(x:A):row z x=0:=
   b.ext λi=>vS (zB c i) (wH x)
  refine⟨⟨λq=>r.1 q.1+s.1 q.2+z.1 (1,q.2) (q.1,1),?_⟩,qV ?_⟩
  ·change r.1 1+s.1 1+z.1 1 1=0
   simp[show r.1 1=0 from r.2,show s.1 1=0 from s.2,z.2.1]
  funext ⟨x,u⟩ ⟨y,v⟩
  have R:r.1 (x*y)-r.1 x-r.1 y=z.1 (x,1) (y,1):=qC (λt:Z (qB p) A=>t.1 x y) hr
  have S:s.1 (u*v)-s.1 u-s.1 v=z.1 (1,u) (1,v):=qC (λt:Z (qB p) (M V)=>t.1 u v) hs
  have E:z.1 (x,1) (1,v)-z.1 (1,v) (x,1)=0:=xI (hrow x) v.toAdd
  have a:=z.2.2.2 (1,u) (x,1) (y,v);have b:=z.2.2.2 (x,1) (1,v) (y,1);have c:=z.2.2.2 (1,u) (1,v) (x*y,1);have d:=z.2.2.2 (1,v) (x,1) (y,1)
  simp only [Prod.mk_mul_mk,zY,zT] at a b c d
  change r.1 (x*y)+s.1 (u*v)+z.1 (1,u*v) (x*y,1)-(r.1 x+s.1 u+z.1 (1,u) (x,1))-(r.1 y+s.1 v+z.1 (1,v) (y,1))=z.1 (x,u) (y,v)
  linear_combination R+S-a+b+c-d-E
 ·rintro _ ⟨r,rfl⟩
  rw[vP]
  refine zI ((wR _).mpr ⟨_,(Fs _ (wA A (M V)) r).symm⟩) (zI ((wR _).mpr ⟨_,(Fs _ (cJ A (M V)) r).symm⟩) ?_)
  exact funext λi=>uQ λq=>A9.NY r (q.toMul,1) (1,uU (b i)) (by simp)
lemma Rb(A:Type*)[qN A]:vA (E8 (A:=A) b):=by
 rintro⟨x,y,w⟩;obtain⟨z,rfl⟩:=(vQ (Ac (qB p) A)).mkQ_surjective x;obtain⟨t,rfl⟩:=(vQ (Ac (qB p) (M V))).mkQ_surjective y;let B(x:A):V→ₗ[qB p] qB p:=b.constr (qB p) (λi=>w i (wH x));let o(x:A)(i:ι):B x (b i)=w i (wH x):=by simp[B]
 let k(x y:A):B (x*y)=B x+B y:=by apply b.ext;intro i;rw[TA,o,o,o,ofMul_mul,vM]
 let j:B 1=0:=by simp[B];rfl
 let n:Z (qB p) (A×M V):=
  ⟨λq r=>z.1 q.1 r.1+t.val q.2 r.2+B q.1 r.2.toAdd,by
   refine⟨λq=> ?_,λq=> ?_,λq r s=> ?_⟩
   ·simp[z.2.1,t.2.1,j]
   ·simp[z.2.2.1,t.2.2.1]
   ·simp only[Prod.fst_mul,Prod.snd_mul,k,toAdd_mul,vM,TA];linear_combination z.2.2.2 q.1 r.1 s.1+t.2.2.2 q.2 r.2 s.2⟩
 refine⟨n,zI ?_ (zI ?_ ?_)⟩
 ·apply qC ((vQ (Ac (qB p) A)).mkQ);apply qV;funext x y;change z.1 x y+t.val 1 1+B x 0=z.1 x y;simp[t.2.1]
 ·apply qC ((vQ (Ac (qB p) (M V))).mkQ);apply qV;funext u v;change z.1 1 1+t.val u v+B 1 v.toAdd=t.val u v;simp[z.2.1,j]
 ·funext i;apply uQ;intro q;let x:=q.toMul;let u:=uU (b i);change (z.1 x 1+t.val 1 u+B x (b i)) -
   (z.1 1 x+t.val u 1+B 1 0)=w i (wH x);simp[z.2.1,t.2.1,z.2.2.1,t.2.2.1,o]
def equiv(A:Type*)[qN A]:E (qB p) (A×M V) ≃ₗ[qB p] E (qB p) A×E (qB p) (M V)×(ι->zQ A→+ qB p):=(Submodule.quotEquivOfEq _ _ (Q12 b A).symm).trans ((E8 b).quotKerEquivOfSurjective (Rb b A))
variable(w:ι->(qB p)ˣ)(g:qJ A)(h:qJ (M V)) (hh:∀i,A9.C2 p h (b i)=(w i:qB p)•b i) (a:(qB p)ˣ)
include hh in
lemma D17(u:E (qB p) (A×M V)):equiv b A (pull (qB p) (zN g h) u)= (pull (qB p) g (equiv b A u).1,pull (qB p) h (equiv b A u).2.1,
    λi=>(w i:qB p)•((equiv b A u).2.2 i).comp g.toMonoidHom.toAdditive):=by
 obtain⟨z,rfl⟩:=(vQ (Ac (qB p) (A×M V))).mkQ_surjective u;refine zI ?_ (zI ?_ ?_)
 ·exact KE _ (wA A _) g (zN g h) (λ_=>zI rfl (jE h).symm) (cB z)
 ·exact KE _ (cJ A _) h (zN g h) (λ_=>zI (jE g).symm rfl) (cB z)
 ·funext i
  apply uQ;intro q;let x:=q.toMul;let v:=uU (b i)
  change z.1 (g x,h 1) (g 1,h v)-z.1 (g 1,h v) (g x,h 1)=
   (w i:qB p)*row z (g x) (b i)
  rw[jE,jE];change row z (g x) (A9.C2 p h (b i))=_;rw[hh,uJ,fO]
lemma Pe(a w:kˣ)(x y:k):(w:k)*y=(a:k)*x↔y=((a/w:kˣ):k)*x:=by rw[Units.val_div_eq_div_val,div_mul_eq_mul_div,eq_div_iff (Units.ne_zero w),zM y]
def C17(j:∀i,A9.C2 p h (b i)= (w i:qB p)•b i):↥(Ae (zN g h) a) ≃ ↥(Ae g a) × ↥(Ae h a)×(∀i, {χ:A->qB p// Top.B8 p g (a/w i) χ}):=by
 refine(cO (equiv b A).toEquiv
  (q:=λv=>v.1∈Ae g a∧v.2.1∈Ae h a ∧
   ∀i x,v.2.2 i (wH (g x))=((a/w i:(qB p)ˣ):qB p)*v.2.2 i (wH x))
  ?_).trans ?_
 ·intro u
  change u∈Ae (zN g h) a↔(equiv b A u).1∈Ae g a∧ _
  rw[K3,← (equiv b A).injective.eq_iff,D17 b w g h j,uJ,
   K3,K3]
  simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd];refine and_congr_right λ_=>and_congr_right λ_=> ?_;rw[funext_iff];refine forall_congr' λi=> ?_
  exact⟨λhe x=>(Pe a (w i) _ _).mp (vS he (wH x)),
   λhe=>uQ λx=>(Pe a (w i) _ _).mpr (he x.toMul)⟩
 ·exact{
   toFun v:=(⟨v.1.1,v.2.1⟩,⟨v.1.2.1,v.2.2.1⟩,λi=>
    ⟨λx=>v.1.2.2 i (wH x),λx y=>vM (v.1.2.2 i) (wH x) (wH y),v.2.2.2 i⟩)
   invFun v:=⟨(v.1.1,v.2.1.1,λi=>vB
    (λx=>(v.2.2 i).val x.toMul) (λx y=>(v.2.2 i).2.mul x.toMul y.toMul)),
    v.1.2,v.2.1.2,λi=>(v.2.2 i).2.scalar⟩
   left_inv _:=rfl
   right_inv _:=rfl }
variable[qI A][qK ι]
include hh in
lemma finrank_prod:vZ (qB p) (Ae (zN g h) a)=vZ (qB p) (Ae g a)+(vZ (qB p) (Ae h a)+ ∑i,Top.e p g (a/w i)):=by
 have:qI V:=Finite.of_injective b.equivFun b.equivFun.injective;let j:=zG (C17 b w g h a hh);rw[jS,jS,wO] at j;simp_rw[Top.Hi] at j;rw[uV] at j;rw[jK (K:=qB p),vX,
  jK (K:=qB p),vX,
  jK (K:=qB p),vX,←zF,←zF] at j;exact kE (qU:p.Prime).one_lt j
end
section
open Module
variable{p:qF}[Qp p]{Ω:Type*}[qK Ω]
lemma CI(w:Ω->(qB p)ˣ)(i:Ω):
  A9.C2 p (uB (AJ w))
   (yA (qB p) Ω i)=(w i:qB p)•yA (qB p) Ω i:=by
 classical
 rw[Pi.basisFun_apply]
 exact Ji w i
lemma DN(w:Ω->(qB p)ˣ)(j:vN w)(m:Ω->qF)(i:Ω):Top.e p (uB (AJ (AD w m))) (w i)=m i:=by rw[A9.Ed (yA (qB p) _) _ _ (CI (AD w m))];exact(zG (PK j m i)).symm.trans (zK _)
lemma NJ(w:Ω->(qB p)ˣ)(m:Ω->qF)(a:(qB p)ˣ)(k:a∉zJ w):Top.e p (uB (AJ (AD w m))) a=0:=by rw[A9.Ed (yA (qB p) _) _ _ (CI (AD w m))];have:IsEmpty {j// AD w m j=a}:=⟨λj=>k ⟨j.1.1,j.2⟩⟩;exact Nat.card_eq_zero.mpr (.inl this)
variable[zE Ω][qI A]
lemma S10(k:2<p)(g:qJ A)(w:Ω->(qB p)ˣ)(d:vN w)(o:1∈zJ w)(n:∀c,c∉zJ w->Top.e p g c=0)(m:Ω->qF)(a:(qB p)ˣ):vZ (qB p) (Ae (zN g (uB (AJ (AD w m)))) a)=vZ (qB p) (Ae g a)+(A9.M w a (λi=>Top.e p g (w i)+m i+if w i=1 then 1 else 0) - A9.M w a (λi=>Top.e p g (w i)+if w i=1 then 1 else 0)):=by
 let f:=(Sigma.fst:(Σ i,qP (m i))->Ω);let b:=yA (qB p) (Σ i,qP (m i));let v:=uB (AJ (AD w m));rw[finrank_prod b (AD w m) g v (CI _) a];congr 1;rw[Ae,A9.Jk k b w d o f v (CI (AD w m))];let r:=A9.Z13 w d f a (Top.e p g) n
 let s:A9.BD f=m:=funext λi=>by rw[←A9.Q4 b w d f v (CI (AD w m)),DN w d]
 rw[s] at r;simp only[v,DN w d];let t i:=Top.e p g (w i);change A9.M w a (m+A9.CW w)+(∑j,Top.e p g (a/w (f j)))=
  A9.M w a (t+m+A9.CW w)-A9.M w a (t+A9.CW w);rw[←r,add_assoc t,A9.JF w a t,A9.JF w a t,
  A9.H7,A9.QR _ d o];unfold t;omega
end
section
open Module
variable{p:qF}[Qp p]
variable[qI A]
lemma T10(j:2 < p)(g:qJ A)(w:(qB p)ˣ)(s:qF):vZ (qB p) (Ae (zN g (uB (AJ (λ_:qP s=>w)))) (w*w))= vZ (qB p) (Ae g (w*w))+Top.e p g w*s+s.choose 2 +(if w=1 then s else 0):=by
 have k:qD {q:qP s×qP s// q.1 < q.2∧w*w=w*w}=s.choose 2:=by
  rw[A9.Ho (λ_:Unit=>w) (w*w) (λ_:qP s=>())];simp[A9.M,A9.BD,jG,zZ]
 rw[finrank_prod (yA (qB p) _) (λ_:qP s=>w) g _ (CI _) (w*w)];unfold Ae;rw[A9.Mc j (yA (qB p) _) (λ_:qP s=>w) _ (CI _),k,jG,zZ]
 by_cases e:w=1 <;>simp[e,mul_div_cancel_right,wX,kH,wB,fO,zM s,show w=w*w↔ w=1 by rw[ZT,mul_eq_left]]
 <;>omega
end
end Al
end
section
namespace AN
open AY A5
variable{p:qF}[Qp p]{G H:Type*}[qN G][qN H](g:qJ G)(h:qJ H)(a:(qB p)ˣ)(s:qF)(b:(qB p)ˣ)
lemma Qn:Top.K p (zN g h) b=(Top.K p g b).prod (Top.K p h b):=by
 ext x;rw[Subgroup.mem_prod];constructor
 ·intro j;exact⟨Top.Cy p b (f:=wM G H)
    (g:=zN g h) (g':=g) (λ_=>rfl) ⟨x,j,rfl⟩,
   Top.Cy p b (f:=WO G H)
    (g:=zN g h) (g':=h) (λ_=>rfl) ⟨x,j,rfl⟩⟩
 ·rintro⟨j,o⟩;let k:=
   Top.Cy p b (f:=wA G H) (g:=g) (g':=zN g h)
    (λt=>zI rfl (jE h).symm) ⟨x.1,j,rfl⟩;let c:=
   Top.Cy p b (f:=cJ G H) (g:=h) (g':=zN g h)
    (λt=>zI (jE g).symm rfl) ⟨x.2,o,rfl⟩;simpa using (Top.K p (zN g h) b).mul_mem k c
lemma Fl[qI G][qI H]:Top.e p (zN g h) b=Top.e p g b+Top.e p h b:=by
 apply kE (qU:p.Prime).one_lt;change p^Top.e p (zN g h) b=p^(Top.e p g b+Top.e p h b);rw[zF,←Top.De,←Top.De,←Top.De,
  Qn,zG (QuotientGroup.prodEquiv _ _),jS]
abbrev Go(p s:qF):=qE (qP s->qB p)
abbrev action:qJ (Go p s):=uB (AJ (λ_:qP s=>a))
abbrev mark:qJ (G×Go p s):=zN g (action a s)
lemma B20:Top.e p (action a s) b=if a=b then s else 0:=by
 rw[action,A9.Ed (yA (qB p) _) _ _
  (Al.CI (λ_:qP s=>a)),jG,zZ];by_cases h:a=b<;>simp[h]
lemma Gk[qI G]:Top.e p (mark g a s) b=Top.e p g b+if a=b then s else 0:=by rw[mark,Fl,B20]
section
variable{ι:Type*}(l:ι->(qB p)ˣ)(c:(qB p)ˣ)
lemma CY(x:G×A4.BV p ι):x∈Top.D p (zN g (A4.action l))↔x.1∈Top.D p g∧x.2=1:=by
 simp only[Top.CY,AN.Qn,Subgroup.mem_prod];constructor
 ·intro d;refine⟨λc=>(d c).1,uA.injective ?_⟩;funext i;exact(Top.Da p _ (l i)).mp (d (l i)).2 (λz=>z.toAdd i)
   ⟨λ_ _=>rfl,λ_=>rfl⟩
 ·rintro⟨d,e⟩ c;exact⟨d c,e.symm▸(Top.K p _ c).one_mem⟩
lemma Fn(x:G×A4.BV p ι):x∈Top.C p (zN g (A4.action l)) c↔ x.1∈Top.C p g c∧x.2=1:=by
 rcases x with ⟨x,v⟩;by_cases j:v=1
 ·subst v;simp[Top.Fn,CY,Top.Aa,qQ,Prod.ext_iff,Prod.forall,show zN g (A4.action l) (x,1)=(g x,1) from zI rfl (jE (A4.action l))]
 ·simp[Top.Fn,CY,j]
def Eg:AF p g c ≃ₗ[qB p] AF p (zN g (A4.action l)) c where
 __:=(vB (λy:AF p g c=>
  (wH ⟨(elt y,1),(Fn g l c _).mpr ⟨Ep y,rfl⟩⟩:AF p (zN g (A4.action l)) c))
  (λ_ _=>qC wH (qV (zI rfl (zY _).symm)))).toZModLinearMap p
 invFun y:=wH ⟨(elt y).1,((Fn g l c _).mp (Ep y)).1⟩
 left_inv _:=rfl
 right_inv y:=congrArg wH (qV
  (zI rfl ((Fn g l c _).mp (Ep y)).2.symm))
end
abbrev K6:=Eg g (λ_:qP s=>a) b
def Cp:qG (qB p) (AF p g b) ≃o qG (qB p) (AF p (mark g a s) b):=TN (K6 g a s b)
@[simp] lemma M23(Y:qG (qB p) (AF p g b))(y:AF p g b):K6 g a s b y∈Cp g a s b Y↔y∈Y:=by rw[Cp,Submodule.orderIsoMapComap_apply',TB];simp
@[simp] lemma Ly(Y:qG (qB p) (AF p g b)):vZ (qB p) (Cp g a s b Y)=vZ (qB p) Y:=((K6 g a s b).submoduleMap Y).finrank_eq.symm
end AN
end

-- Lifting criteria for the test configurations.
namespace Probe
section
open A5 Module A4 AI
variable{p:qF}[Qp p]{G Q:Type*}[qN G][qN Q]{g:qJ G}{h:qJ Q}{a:(qB p)ˣ}{ι:Type*}[qK ι](π:G→*Q)(comm:∀x,π (g x)=h (π x)){w:ι->(qB p)ˣ}(d:A3 (action w) (BB π comm))
lemma Jf(j:vA π)(k:π.ker<=vK G)(c:Ai g a) (b:∀i,(d.1 (Ag p i)).val∈(Top.Z p c.lift (w i)).map c.proj):B5 c∈vQ (Ce π a comm):=by
 obtain⟨t,eq⟩:=via (b:=w) c.proj c.lift (π.ker.subtype.comp d.1.toMonoidHom) b
 let σ:=t.val.comp d.1.symm.toMonoidHom
 have hσ(y):(σ y).base=y.1:=(vS eq (d.1.symm y)).trans (qC jD (d.1.apply_symm_apply _))
 have hgσ(y):σ (BB π comm y)=c.lift (σ y):=(qC t.val (d.symm.2 y)).trans (t.2.1 _)
 let χ:N (qB p) π.ker:=⟨λd=>(σ d).fiber,by change (σ 1).fiber=0;rw[jE,Pair.Q18]⟩
 have e:Kh π comm a ((CL g a).symm c) χ:=by
  refine⟨?_,?_,?_⟩
  ·intro d x
   have o:=hσ d;have i:=((c.G8 (σ d).base (σ d).fiber).mp (λx=>(qQ.mp (t.2.2 _) x).symm)).2 x;rwa[o] at i
  ·intro d e
   change (σ (d*e)).fiber=(σ d).fiber+(σ e).fiber+c.z d e;rw[qT,Pair.Eh,hσ,hσ]
  ·intro d
   change (σ (BB π comm d)).fiber=(a:qB p)*(σ d).fiber+c.t d;rw[hgσ,Pair.PQ,EZ,hσ]
 obtain⟨w,r,_,hw⟩:=Mm π comm a j k _ χ e
 refine⟨cB w,Eq.symm ?_⟩
 change (cB ((CL g a).symm c):H g a)=cB (C1 π a comm w)
 rw[Submodule.Quotient.eq,hw,sub_sub_cancel];exact⟨r,rfl⟩
end
end Probe
section
namespace Br
open A5 AY Module
variable{p:qF}[Qp p]{G Q:Type*}[qN G][qN Q]{ι:Type*}{g:qJ G}{b:(qB p)ˣ}
def single(U:qG (qB p) (AF p g b)):qE U→*G where
 toFun y:=elt y.toAdd.1
 map_one':=rfl
 map_mul' _ _:=rfl
lemma Sb(U:qG (qB p) (AF p g b)):vN (single U):=by intro y z j;apply uA.injective;exact qV (qC wH (qV j))
lemma HS(U:qG (qB p) (AF p g b)):(single U).range<=Top.C p g b:=by rintro _ ⟨y,rfl⟩;exact Ep y.toAdd.1
lemma KI(U:qG (qB p) (AF p g b))(y:qE U):single U y∈Top.Z p g b:=Top.CS p g b (Ep y.toAdd.1)
lemma NX(U:qG (qB p) (AF p g b))(y:qE U):g (single U y)=single U y^(b:qB p).val:=((Top.Aa p g b).mp (KI U y)).2.2
lemma G13(U:qG (qB p) (AF p g b))[qI G]:(single U).range.map g.toMonoidHom=(single U).range:=by
 apply uL
 ·rintro _ ⟨_,⟨y,rfl⟩,rfl⟩;refine⟨y^(b:qB p).val,?_⟩;exact(zD (single U) y _).trans (NX U y).symm
 ·exact(zG (g.subgroupMap (single U).range).toEquiv).le
variable(g:qJ G)(w:ι->(qB p)ˣ)(Y:∀i,qG (qB p) (AF p g (w i)))
def Az:qA G:= ⨆i,(single (Y i)).range
lemma Jo:Az g w Y<=vK G:=iSup_le λi=>(HS (Y i)).trans ((Top.CS p g (w i)).trans (Top.Ca p g (w i)))
lemma Kr:Az g w Y<=Top.D p g:=iSup_le λi=>(HS (Y i)).trans (Top.Ew p g (w i))
instance W23:(Az g w Y).Normal:=Subgroup.normal_of_le_center (Jo g w Y)
lemma Nj[qI G]:(Az g w Y).map g.toMonoidHom=Az g w Y:=by simp only[Az,TW,G13]
variable[qK ι]
omit [qK ι] in
lemma K16:Pairwise λi j=>∀x y,zC (single (Y i) x) (single (Y j) y):=λ_ j _ _ y=>qQ.mp (Top.Ca p g (w j) (KI _ y)) _
def CF:(∀i,qE (Y i))→*G:=MonoidHom.noncommPiCoprod (λi=>single (Y i)) (K16 g w Y)
lemma Js:(CF g w Y).range=Az g w Y:=MonoidHom.noncommPiCoprod_range _
lemma JY(j:vN w):vN (CF g w Y):=MonoidHom.injective_noncommPiCoprod_of_iSupIndep _ (((Top.N12 p g).comp j).mono λi=>HS (Y i)) (λi=> Sb (Y i))
variable(π:G→*Q)(hy:π.ker=Az g w Y)
def Dh(j:vN w)(k:π.ker=Az g w Y):(∀i,qE (Y i)) ≃* π.ker:=
 (AI.LI _ (JY g w Y j)).trans (uX ((Js g w Y).trans k.symm))
end Br
namespace CD
open A5 AY AI Br Multiplicative
variable{p:qF}[Qp p]{G L:Type*}[qN G][qN L]{ι:Type*}[qK ι]{g:qJ G}{w:ι->(qB p)ˣ}{y:ι->qF}{h:qJ L}(Y:∀i,qG (qB p) (AF p h (w i)))
lemma Sg(u:∀i,qE (Y i)):h (CF h w Y u)=CF h w Y (λi=>u i^(w i:qB p).val):=by simp only[CF,MonoidHom.noncommPiCoprod_apply];refine(Finset.map_noncommProd _ _ _ h).trans ?_;apply Finset.noncommProd_congr rfl;intro i _;rw[NX,zD]
variable[qI L]
def Gn(j:∀i,vZ (qB p) (Y i)=y i)(i:ι):(qP (y i)->qB p) ≃ₗ[qB p] Y i:=(Module.finBasisOfFinrankEq (qB p) (Y i) (j i)).equivFun.symm
def GC(k:∀i,vZ (qB p) (Y i)=y i):qE ((Σ i,qP (y i))->qB p)≃*(∀i,qE (Y i)) where
 toEquiv:=toAdd.trans <| (ZA (λi (_:qP (y i))=>qB p)).trans <|
  yN λi=>(Gn Y k i).toEquiv.trans ofAdd
 map_mul' u v:=by funext i;exact toAdd.injective (vM (Gn Y k i) (λj=>u.toAdd ⟨i,j⟩) (λj=>v.toAdd ⟨i,j⟩))
lemma KJ(k:∀i,vZ (qB p) (Y i)=y i) (u:(Σ i,qP (y i))->qB p):h (CF h w Y (GC Y k (ofAdd u)))= CF h w Y (GC Y k (ofAdd (AJ (AD w y) u))):=by
 rw[Sg];apply qC;funext i
 change ofAdd (Gn Y k i (λj=>u ⟨i,j⟩))^(w i:qB p).val=
  ofAdd (Gn Y k i (λj=>AJ (AD w y) u ⟨i,j⟩))
 rw[←ofAdd_nsmul,←map_nsmul];apply qC;apply qC;funext j;simp[fP,AD]
end CD
namespace Br
open A5 AY Module
variable{p:qF}[Qp p]{G Q:Type*}[qN G][qN Q]{ι:Type*}[qK ι](g:qJ G)(w:ι->(qB p)ˣ)(Y:∀i,qG (qB p) (AF p g (w i)))(π:G→*Q){h:qJ Q}(comm:∀x,π (g x)=h (π x))(hy:π.ker=Az g w Y)(hw:vN w)
open A4 CD
lemma V10{J:Type*}(i j:J)(h:j≠i):(Ag p i).toAdd j=0:=by classical exact yI (M:=λ_:J=>qB p) h 1
include comm hy hw in
lemma M4[qI G][qI Q](k:vA π)(j:ι):vZ (qB p) (BR g w Y j)+vZ (qB p) (Y j)= vZ (qB p) (vG (pull (qB p) h-(w j:qB p)•uS)) +Top.e p g (w j):=by
 classical
 let m:=hy.le.trans (Jo g w Y)
 let y i:=vZ (qB p) (Y i);let V:=Σ i,qP (y i);let l:=AD w y;let b:=action l;let f:=GC Y (y:=y) (λ_=>rfl);let e:=f.trans (Dh g w Y π hw hy)
 have ha(v):e (b v)=BB π comm (e v):=
  qV (KJ Y (y:=y) (λ_=>rfl) v.toAdd).symm
 have t:=AA.ES p b (BB π comm) e ha (w j)
 unfold AA.AC b action l at t;rw[Al.DN w hw] at t
 have p0:=JR π comm p (w j) k m (hy.le.trans ((Kr g w Y).trans (Top.Cm p g (w j))))
 rw[←p0,←xW t];refine qC (λU:qG (qB p) (H g (w j))=>vZ (qB p) U+y j) ?_
 apply jM
 ·intro u n;obtain⟨c,rfl⟩:=EQ g (w j) u;simp only [BR,yV,N7] at n
  refine Probe.Jf π comm (w:=l) ⟨e,ha⟩ k m c ?_;intro i;let a:=Ag p i
  have s:f a=mulAt i.1 (f a i.1):=by
   funext k
   by_cases h:k=i.1
   ·subst k;rw[Pi.mulSingle_eq_same]
   rw[Pi.mulSingle_eq_of_ne h]
   have z:(λt:qP (y k)=>a.toAdd ⟨k,t⟩)=0:=by
    funext t;have A:(⟨k,t⟩:V)≠i:=λr=>h (qC Sigma.fst r);exact V10 _ _ A
   change uU (CD.Gn Y (y:=y) (λ_=>rfl) k (λt:qP (y k)=>a.toAdd ⟨k,t⟩))=_;rw[z,wU,ofAdd_zero]
  have eq:(e a).val=single (Y i.1) (f a i.1):=by
   change CF g w Y (f a)=_;rw[s,CF,MonoidHom.noncommPiCoprod_mulSingle,Pi.mulSingle_eq_same]
  change (e a).val∈(Top.Z p c.lift (l i)).map c.proj;rw[eq];exact(bQ c _).mp (n i.1 (f a i.1).toAdd)
 ·rintro _ ⟨x,rfl⟩
  obtain⟨u,rfl⟩:=(vQ (AM h (w j))).mkQ_surjective x
  let c:=CL g (w j) (C1 π (w j) comm u)
  change B5 c∈_
  simp only [BR,yV,N7];intro i v
  let d:=single (Y i) (uU v)
  have b:π d=1:=zO.mp (hy.ge (le_iSup (λi=>(single (Y i)).range) i ⟨uU v,rfl⟩))
  refine(bQ c _).mpr ⟨⟨d,0⟩,(C11 p g _ _ c d (KI _ (uU v)) 0).mpr ?_,rfl⟩
  have hz(x y):c.z x y=u.1.1.1 (π x) (π y):=rfl
  have ht:c.t d=u.1.2.1 (π d):=rfl
  simp[Pair.Cv,hz,ht,b,u.1.1.2.1,u.1.1.2.2.1,show u.1.2.1 1=0 from u.1.2.2]
end Br
namespace Br
open A5 AY Module
variable{p:qF}[Qp p]{G:Type*}[qN G][qI G]{ι:Type*}[qK ι](g:qJ G)(w:ι->(qB p)ˣ)(Y:∀i,qG (qB p) (AF p g (w i)))
abbrev CJ:qJ (G⧸Az g w Y):=yT _ _ g (Nj g w Y)
lemma Fq(k:vN w)(j:ι):vZ (qB p) (BR g w Y j)+vZ (qB p) (Y j)=vZ (qB p) (vG (pull (qB p) (CJ g w Y) - (w j:qB p)•uS))+Top.e p g (w j):=M4 g w Y (kM (Az g w Y)) (h:=CJ g w Y) (λ_=>rfl) (cA _) k (jV _) j
lemma Rw(k:vN w)(j:ι):(vZ (qB p) (BR g w Y j):qY)-Top.e p g (w j)=(vZ (qB p) (vG (pull (qB p) (CJ g w Y) - (w j:qB p)•uS)):qY)-vZ (qB p) (Y j):=by let b:=Fq g w Y k j;omega
omit [qK ι] in
lemma Hc(a:(qB p)ˣ):Top.e p (CJ g w Y) a=Top.e p g a:=(Top.PP a (Nj g w Y) (Kr g w Y)).symm
lemma HV(j:vN w):qD (Az g w Y)=p^(∑i,vZ (qB p) (Y i)):=by
 erw[←Js,←zG (Equiv.ofInjective _ (JY g w Y j)),wO,←uV];apply Finset.prod_congr rfl;intro i _;rw[zG (uA:qE (Y i)≃Y i),
  jK (K:=qB p),vX]
end Br
end
section
namespace BY
open Finset Filter AE L0
open scoped Classical
structure BA(κ Ω:Type) where
 prod:κ->κ->Ω
 comm:∀i j,prod i j=prod j i
 unit:κ
 t:κ->qF
 z:κ->qF
 c:Ω->qF
 y:Ω->qF
 h₀:Ω->qF
 AB:qL
namespace BA
variable{κ Ω:Type}[qK κ][zE κ](D:BA κ Ω)
def CA(i:κ):Ω:=D.prod D.unit i
def δ (i:κ):qF:=if i=D.unit then 1 else 0
def height(i:κ):qF:=D.t i+D.δ i
def e (m:κ->qF)(a:Ω):qF:=∑i,if D.CA i=a then m i-D.δ i else 0
def M (m:κ->qF)(a:Ω):qF:=∑i,((∑j,if i<j∧D.prod i j=a then m j else 0)*m i+if D.prod i i=a then (m i).choose 2 else 0)
def H (m:κ->qF)(a:Ω):qF:=D.h₀ a+(D.M m a-D.M D.height a)+(D.e m a-D.e D.height a)
def θ₀(a:Ω):qY:=(D.h₀ a:qY)-D.e D.height a
def θ (m:κ->qF)(a:Ω):qY:=(D.H m a:qY)-D.e m a
lemma Y20{m:κ->qF}(h:D.height<=m)(a:Ω):D.θ m a=D.θ₀ a+D.M m a-D.M D.height a:=by
 have b:D.M D.height a<=D.M m a:=bO λi _=>kN
  (jO (bO λj _=>by split;exact h j;exact jT) (h i)) (by split;exact xX _ (h i);exact jT)
 have c:D.e D.height a<=D.e m a:=bO λi _=>by split;exact Nat.sub_le_sub_right (h i) _;exact jT
 unfold θ θ₀ H;omega
variable[qK Ω]
lemma P19(m:κ->qF)(b:Ω->qF):∑a,(b a:qY)*D.M m a=B1.AL (λi j=>b (D.prod i j)) 0 m:=by
 simp only[M,wZ,uM,vF,Nat.cast_ite,uI,
  B1.AL,WQ,xE,jB,bG];rw[bE];refine bA rfl λi _=> ?_;simp only[mul_add,bC,←qS,←bK];congr 1
 ·congr 1;simp only[bG];rw[bE];refine bA rfl λj _=> ?_;by_cases h:i<j<;>simp[h,mul_ite]
 ·simp[mul_ite]
lemma Y21{m:κ->qF}(h:D.height<=m)(u:Ω->qF):∑a,(u a:qY)*D.e m a= ∑i,(u (D.CA i):qY)*((m i:qY)-D.δ i):=by simp only[e,wZ,Nat.cast_ite,uI,bG];rw[bE];refine bA rfl λi _=> ?_;let j:=xY (Nat.le_add_left _ _) (h i);simp[mul_ite,uN j]
abbrev Bt:=∀a,qP (D.c a+1)
def u (b:D.Bt)(a:Ω):qF:=D.c a-(b a).val
def matrix(b:D.Bt)(i j:κ):qF:=(b (D.prod i j)).val
def linear(b:D.Bt)(i:κ):qY:= -(D.u b (D.CA i):qY)
def BE(b:D.Bt):qY:=(∑a,(((b a).val:qY)*(D.θ₀ a-D.M D.height a) - (D.u b a:qY)*(b a).val))+ ∑i,(D.u b (D.CA i):qY)*D.δ i
lemma Q15{m:κ->qF}(h:D.height<=m)(b:D.Bt):(∑a,(((b a).val:qY)*D.θ m a - (D.u b a:qY)*((D.e m a:qY)+(b a).val)))=D.BE b+B1.AL (D.matrix b) (D.linear b) m:=by
 let j:=D.P19 m (λa=>(b a).val);let k:=D.Y21 h (D.u b);simp[D.Y20 h,BE,mul_add,WF,bC,bJ];rw[j,k];simp[B1.AL,matrix,linear,xE,jB,neg_mul,
  WF,bJ,bC,sum_neg_distrib];ring
def Dz(m:κ->qF)(p:qF):qL:=D.AB* ∏i,Dr p (m i) (D.height i) (D.t i+D.z i)
def scalar(m:κ->qF)(p:qF):qL:=D.Dz m p* ∏a,mu p (D.y a)*(p:qL)^(-((D.c a:qY)*D.e m a))*AE.coeff p (D.H m a) (D.c a)
def split(m:κ->qF)(p:qF)(b:D.Bt):qL:=D.Dz m p* ∏a,mu p (D.y a)*CG p (D.θ m a) (D.e m a) (b a).val (D.u b a)
lemma G19{p:qF}(j:2<=p)(m:κ->qF):D.scalar m p= ∑b:D.Bt,D.split m p b:=by let k:=SA j (D.H m) D.c (D.e m);rw[bD] at k;simp only[scalar,split,bD,←bG,u,θ,Bt];rw[←k];ring
def DU(p:qF)(b:D.Bt)(a:Ω):qL:=mu p (D.y a)*mu p (D.u b a)/(G p (b a).val*G p (D.u b a))
def core(p:qF)(b:D.Bt):Core κ where
 P:=D.matrix b
 linear:=D.linear b
 height:=D.height
 shear:=λi=>D.t i+D.z i
 AB:=D.AB*(∏a,D.DU p b a)*(p:qL)^D.BE b
omit [qK Ω] in
lemma Ln{m:κ->qF}(h:¬D.height<=m)(p:qF):(∏j,Dr p (m j) (D.height j) (D.t j+D.z j))=0:=by
 let⟨i,k⟩:=not_forall.mp (show ¬ ∀i,D.height i<=m i from h);exact bT (bI i) (by simp[Dr,k])
lemma QJ{p:qF}(j:2<=p)(m:κ->qF)(b:D.Bt):D.split m p b=(D.core p b).B2 m p:=by
 let k:=DG j;by_cases h:D.height<=m
 ·let o(a:Ω):
    mu p (D.y a)*CG p (D.θ m a) (D.e m a) (b a).val (D.u b a)=
    D.DU p b a*(p:qL)^(((b a).val:qY)*D.θ m a -
     (D.u b a:qY)*((D.e m a:qY)+(b a).val)):=by rw[CG,DU,fQ,fK k];ring
  unfold split Dz;simp only[o,bD,B1.Hp _ k,D.Q15 h,
   fK k,Core.B2,core];ring
 ·simp[split,Dz,Core.B2,core,D.Ln h]
lemma X13{B:qF}(k:∀i,D.t i<=B)(d:∀i,D.z i<=B)(g:∀a,D.c a<=B)(p:qF)(b:D.Bt):(D.core p b).Ch (B+B+1):=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·intro i j;simp[core,matrix];rw[D.comm i j]
 ·intro i j;exact(kG (b (D.prod i j)).isLt).trans ((g _).trans (by omega))
 ·intro i;have:=g (D.CA i);simp[core,linear,u,Int.natAbs_neg,Int.natAbs_natCast];omega
 ·intro i;have:=k i;simp[core,height,δ];split<;>omega
 ·intro i;exact(kN (k i) (d i)).trans (by omega)
end BA
open AA
structure Base(κ:Type)(p B:qF) where
 prime:p.Prime
 n:qP (B+1)
 obj:A6 n.1 p
 A1:κ->(qB p)ˣ
 unit:κ
namespace Base
variable{κ:Type}{p B:qF}(A:Base κ p B)
def Ah:=qP (p^A.n.1)
instance V23:qN A.Ah:=A.obj.out.1.2
instance U23:qI A.Ah:=inferInstanceAs (qI (qP (p^A.n.1)))
def g:qJ A.Ah:=AG A.obj.out
lemma Ng:qD A.Ah=p^A.n.1:=zK _
instance [qI κ][Qp p]:qI (Base κ p B):=by
 let f:Base κ p B->(Σ n:qP (B+1),A6 n.1 p)×(κ->(qB p)ˣ)×κ:=
  λa=>(⟨a.n,a.obj⟩,a.A1,a.unit);apply Finite.of_injective f;rintro⟨_,n,o,l,i⟩ ⟨_,w,u,q,k⟩ j;grind only
def C4(ij:κ×κ):=A.A1 ij.1*A.A1 ij.2
abbrev Out:=zJ A.C4
def prod(i j:κ):A.Out:=xA A.C4 (i,j)
lemma comm(i j:κ):A.prod i j=A.prod j i:=qV (zM _ _)
abbrev R19(a:A.Out):=
 let _:Qp p:=⟨A.prime⟩
 qG (qB p) (AY.AF p A.g a.val)
abbrev AH:=∀a,A.R19 a
instance Y23[qI κ]:qI A.AH:=by
 let _:Qp p:=⟨A.prime⟩
 infer_instance
def top(i:κ):qF:=Top.e p A.g (A.A1 i)
def center(i:κ):qF:=kB p (qD (Top.Z p A.g (A.A1 i)))
def A25:qF:=kB p (qD (Top.D p A.g))
def J7:Prop:=∀i,Top.Z p A.g (A.A1 i)<=Top.K p A.g (A.A1 i)
def y (Y:A.AH)(a:A.Out):qF:=
 let _:Qp p:=⟨A.prime⟩
 vZ (qB p) (Y a)
def h₀(Y:A.AH)(a:A.Out):qF:=
 let _:Qp p:=⟨A.prime⟩
 vZ (qB p) (AY.BR A.g
  (λb:A.Out=>b.1) Y a)
def Bl(c:A.Out->qF)(Y:A.AH):BA κ A.Out where
 prod:=A.prod
 comm:=A.comm
 unit:=A.unit
 t:=A.top
 z:=A.center
 c:=c
 y:=A.y Y
 h₀:=A.h₀ Y
 AB:=AB _ p A.obj
def Am:Prop:=vN A.A1∧A.A1 A.unit=1∧(∀a∉zJ A.A1,AX _ p A.obj a=0)∧A.J7
end Base
section
variable{κ:Type}[qK κ][zE κ]{p r B:qF}
abbrev CZ(κ:Type)(p r B:qF):=Σ A:Base κ p B,A.Out->qP (r+1)
def c (x:CZ κ p r B)(a:x.1.Out):qF:=(x.2 a).val
def FZ(κ:Type)[qK κ](p r B:qF)[Qp p]:qH (CZ κ p r B):=
 let _:=zU (CZ κ p r B)
 univ.filter λx=>x.1.Am∧x.1.A25+(∑a,c x a)=r
abbrev A7(κ:Type)(p r B:qF):=
 Σ x:CZ κ p r B,x.1.AH
def row(z:A7 κ p r B):BA κ z.1.1.Out:=z.1.1.Bl (c z.1) z.2
def Fh(κ:Type)[qK κ](p r B:qF):qH (A7 κ p r B):=
 if j:p.Prime then
  let _:Qp p:=⟨j⟩
  (FZ κ p r B).sigma λ_=>univ
 else ∅
def AQ(r B:qF)(m:κ->qF)(p:qF):qL:=
 ∑z∈Fh κ p r B,(row z).scalar m p
def HR(r B:qF)(P:κ→κ->qF)(m:κ->qF)(p:qF):qL:=
 ∑z∈Fh κ p r B,
  ∑b:(row z).Bt with (row z).matrix b=P,(row z).split m p b
abbrev Jy(κ:Type)(p r B:qF):=Σ z:A7 κ p r B,(row z).Bt
def Ft(κ:Type)[qK κ](p r B:qF):qH (Jy κ p r B):=(Fh κ p r B).sigma λ_=>univ
def At(p r B:qF)(x:Jy κ p r B):Core κ:=(row x.1).core p x.2
lemma D10(x:Jy κ p r B):(At p r B x).Ch ((B+r)+(B+r)+1):=by
 let A:=x.1.1.1;let _:Qp p:=⟨A.prime⟩;let hb:A.n.1<=B+r:=(kG A.n.isLt).trans (xR _ _);refine BA.X13 _ ?_ ?_ (λa=>
  (kG (x.1.1.2 a).isLt).trans (Nat.le_add_left _ _)) _ _
 ·exact λi=>(Top.e_le p A.g (A.A1 i) A.Ng).trans hb
 ·intro i;let h:=vD (λx:Top.Z p A.g (A.A1 i)=>x.val) uT;rw[A.Ng] at h;let j:=TJ (b:=p) h;rw[xL A.prime.one_lt] at j;exact j.trans hb
lemma Z20(r B:qF)(m:κ->qF)(j:2<=p):AQ r B m p= ∑x∈Ft κ p r B,(At p r B x).B2 m p:=by
 simp only [AQ,Ft,sum_sigma,BA.G19 _ j,BA.QJ _ j,At]
 exact bA rfl λ_ _=>bA (by ext;simp) λ_ _=>rfl
lemma Jw(r B:qF)(P:κ→κ->qF)(m:κ->qF)(j:2<=p):HR r B P m p= ∑x∈Ft κ p r B with (At p r B x).P=P,(At p r B x).B2 m p:=by
 unfold HR Ft;rw[bF,sum_sigma];refine bA rfl λz _=> ?_;rw[bF];refine bA rfl λb _=> ?_;rw[BA.QJ _ j];rfl
lemma U20{r B:qF}{P:κ->κ->qF}{m:κ->qF}{f:qF->qL}(j:∀d:κ->qF,(∀i,0<d i)->BI.mass (r+(∑i,d i)-1) d=ᶠ[A8] AQ r B d)(k:HR r B P m=ᶠ[A8] f):GU r P m f:=by
 refine GU.P20 (λp=>Ft κ p r B)
  (λp=>At p r B) ?_ ?_ ?_
 ·exact⟨(B+r)+(B+r)+1,Eventually.of_forall λp x _=>D10 x⟩
 ·intro d q;apply(j d q).trans;filter_upwards [Ak (bV 2)] with p o
  exact Z20 r B d o
 ·refine EventuallyEq.trans ?_ k;filter_upwards [Ak (bV 2)] with p o
  exact(Jw r B P m o).symm
def Dv(r:qF)(m:κ->qF):qF:=r+2*r*(r+1)^2+ ∑i,m i
end
open Meas
def U11:Prop:=∀r B:qF,Dv r mult<=B->∀d:I->qF,(∀i,0<d i)->BI.mass (r+(∑i,d i)-1) d=ᶠ[A8] AQ r B d
open A5 AY
namespace BC
variable{p:qF}[Qp p]{G:Type}[qN G]{κ Ω:Type}(g:qJ G)(l:κ->(qB p)ˣ)(s:κ->qF)(a:(qB p)ˣ)
abbrev Go(p:qF)(s:κ->qF):=A4.BV p (Σ i,qP (s i))
abbrev AH(g:qJ G)(w:Ω->(qB p)ˣ):=∀i,qG (qB p) (AF p g (w i))
def Ei(w:Ω->(qB p)ˣ):AH g w≃AH (zN g (A4.action l)) w:=yN λi=> (TN (AN.Eg g l (w i))).toEquiv
abbrev E6(w:Ω->(qB p)ˣ):=Ei g (AD l s) w
@[simp] lemma Jr(w:Ω->(qB p)ˣ)(Y:AH g w)(i:Ω):vZ (qB p) (E6 g l s w Y i)=vZ (qB p) (Y i):=((AN.Eg g (AD l s) (w i)).submoduleMap (Y i)).finrank_eq.symm
end BC
namespace Base
variable{κ:Type}{p B:qF}(A:Base κ p B)
def h (i:κ):=AX _ p A.obj (A.A1 i)
def Bc(m:κ->qF):κ->qF:=m-A.h
lemma Fj(j:A.Am)(a:(qB p)ˣ)(k:a∉zJ A.A1):Top.e p A.g a=0:=Nat.eq_zero_of_add_eq_zero_right (j.2.2.1 a k)
variable[qK κ][zE κ]
omit [qK κ] in
lemma G4(j:A.Am)(c:A.Out->qF)(Y:A.AH):(A.Bl c Y).height=A.h:=by
 funext i
 let a:A.A1 i=1↔ i=A.unit:=by rw[←j.2.1,j.1.eq_iff]
 simp only [BA.height,Bl,BA.δ,h,AA.AX,KY,AC,a,top]
 exact qC (_ + ·) (ite_congr rfl (λ_=>rfl) (λ_=>rfl))
lemma QX(c:A.Out->qF)(Y:A.AH)(m:κ->qF)(a:A.Out):(A.Bl c Y).M m a=A9.M A.A1 a.val m:=by
 let b (i j:κ):(A.Bl c Y).prod i j=a↔ A.A1 i*A.A1 j=a.val:=
  kF
 simp only [BA.M,bC,bK,A9.M,b];congr 1;refine bA rfl λi _=>bA rfl λj _=> ?_
 split<;>simp[zM]
variable[Qp p]
abbrev AO(m:κ->qF):=A4.By A.g A.A1 (A.Bc m)
omit [zE κ] in
lemma Kw(j:A.Am)(m:κ->qF)(i:κ):Top.e p (A.AO m) (A.A1 i)=A.top i+A.Bc m i:=by
 rw[AO,A4.By,AN.Fl,A4.action,
  Al.DN A.A1 j.1];rfl
omit [zE κ] in
lemma Jt(j:A.Am)(m:κ->qF)(a:(qB p)ˣ)(k:a∉zJ A.A1):Top.e p (A.AO m) a=0:=by
 rw[AO,A4.By,AN.Fl,A4.action,
  Al.NJ _ _ _ k,A.Fj j _ k,jB]
lemma J4(j:A.Am)(c:A.Out->qF)(Y:A.AH) {m:κ->qF} (k:A.h<=m) (a:A.Out):(A.Bl c Y).e m a=Top.e p (A.AO m) a.val:=by
 let q(i:κ):(A.Bl c Y).CA i=a↔ A.A1 i=a.val:=by
  rw[kF];change A.A1 A.unit*A.A1 i=a.val↔ _;rw[j.2.1,zY]
 simp[BA.e,q]
 by_cases b:a.val∈zJ A.A1
 ·let⟨i,o⟩:=b
  rw[←o,A.Kw j];simp[j.1.eq_iff,sum_ite_eq',bI]
  let d:A.h i=A.top i+(A.Bl c Y).δ i:=
   zB (A.G4 j c Y).symm i
  let g:A.h i<=m i:=k i;simp[Bc,Pi.sub_apply];omega
 ·rw[A.Jt j _ _ b]
  exact bL λi _=>wT (λo=>b ⟨i,o⟩)
lemma NT(j:A.Am)(c:A.Out->qF)(Y:A.AH) {m:κ->qF} (k:A.h<=m):(A.Bl c Y).Dz m p=(1:qL)/qD (AZ (A.AO m)):=by
 let b:AI.Bx A.g A.obj.out:=⟨cE _,λ_=>rfl⟩
 rw[BA.Dz,A.G4 j,AO,
  A4.Q1 A.g j.1 _ j.2.2.2,zG (AI.B11 b),
  ZU,mul_inv,←prod_inv_distrib]
 simp only [Bl,Dr,AB,ZU,Bc,Pi.sub_apply,WE (k _)];rfl
end Base
namespace Base
variable{κ:Type}[qK κ]{p B:qF}[Qp p](A:Base κ p B)
lemma J23(j:A.Am):A.A1∈BI.DX _ A.h p A.obj:=BI.FI.mpr ⟨j.1,λ_=>rfl,j.2.2.1⟩
lemma HA(j:A.Am){m:κ->qF}(k:A.h<=m)(i:κ):AC p (A.AO m) (A.A1 i)=m i:=by let b:A.h i=A.top i+if A.A1 i=1 then 1 else 0:=rfl;let c:A.h i<=m i:=k i;rw[AC,Kw _ j,Bc,Pi.sub_apply];omega
lemma JS(j:A.Am)(m:κ->qF)(a:(qB p)ˣ)(k:a∉zJ A.A1):AC p (A.AO m) a=0:=by let b:a≠1:=λc=>k ⟨A.unit,j.2.1.trans c.symm⟩;rw[AC,A.Jt j _ a k,wT b,jB]
lemma B13(j:A.Am):A.n.1+1=A.A25+ ∑i,A.h i:=by
 let c:=BI.Na (A.J23 j);rw[CB] at c
 let k:(∑i,A.h i)=(∑a,Top.e p A.g a)+1:=by rw[c];change (∑a,AC p A.g a)=_;simp[AC,bC]
 let b:qD A.Ah=p^A.n.1:=zK _
 let d:A.A25=A.n.1 - ∑a,Top.e p A.g a:=by change kB p (qD (Top.D p A.g))=_;rw[Top.Ez p A.g b,xL A.prime.one_lt]
 have:=Top.Fe p A.g b;omega
omit [Qp p] in
lemma T16{m:κ->qF}(j:A.h<=m):(∑i,A.h i)+(∑i,A.Bc m i)= ∑i,m i:=by rw[←bC];exact bA rfl λi _=>xV (j i)
lemma P7(j:A.Am){m:κ->qF}(k:A.h<=m){r:qF}(c:A.Out->qF)(b:A.A25+(∑a,c a)=r):qD (A.Ah×BC.Go p (A.Bc m))*p^(∑a,c a)=p^(r+(∑i,m i)-1):=by
 let d:qD A.Ah=p^A.n.1:=zK _;rw[jS,d,zG uA,vJ,
  vX,uR];simp[←zF];congr 1;have:=A.B13 j;have:=A.T16 k;omega
end Base
namespace BC
open Br Module
variable{p:qF}[Qp p]{G:Type}[qN G]{κ Ω:Type}(g:qJ G)(l:κ->(qB p)ˣ)(s:κ->qF)(w:Ω->(qB p)ˣ)(Y:AH g w)
lemma SC:((kM (Az g w Y)).prodMap (MonoidHom.id (A4.BV p κ))).ker= Az (zN g (A4.action l)) w (Ei g l w Y):=by
 trans (Az g w Y).map (wA G (A4.BV p κ))
 ·ext x;rw[zO,Subgroup.mem_map]
  change (kM _ x.1,x.2)=(1,1)↔ ∃y∈Az g w Y,(y,1)=x
  simp [yF,Prod.ext_iff,eq_comm (a:=x.2)]
 simp only [Br.Az,TW];refine iSup_congr λi=> ?_
 let e:qE (Y i)≃*qE (Ei g l w Y i):=uB ((AN.Eg g l (w i)).submoduleMap (Y i)).toAddEquiv
 have h:(single (Ei g l w Y i)).comp e.toMonoidHom=(wA G (A4.BV p κ)).comp (single (Y i)):=rfl
 rw[←wN,←h,wN,jW.mpr (show vA e.toMonoidHom from e.surjective),←vW]
variable[qI G][qK κ][zE κ][qK Ω]
omit [zE κ] in
lemma P3(k:vN w)(j:Ω):vZ (qB p) (BR (zN g (A4.action l)) w (Ei g l w Y) j)+vZ (qB p) (Ei g l w Y j)=vZ (qB p) (Al.Ae (zN (CJ g w Y) (A4.action l)) (w j))+Top.e p (zN g (A4.action l)) (w j):=by
 refine M4 _ _ _ ((kM (Az g w Y)).prodMap (MonoidHom.id (A4.BV p κ))) (h:=zN (CJ g w Y) (A4.action l))
  (λ_=>rfl) (SC g l w Y) k ?_ j;intro x;let⟨y,hy⟩:=jV (Az g w Y) x.1;exact⟨(y,x.2),zI hy rfl⟩
end BC
namespace Base
variable{κ:Type}[qK κ][zE κ]{p B:qF}[Qp p](A:Base κ p B)
abbrev Ax:A.Out->(qB p)ˣ:=jD
lemma QW(j:2 < p)(k:A.Am)(c:A.Out->qF)(Y:A.AH) {m:κ->qF} (b:A.h<=m) (a:A.Out):(A.Bl c Y).H m a= vZ (qB p) (BR (A.AO m) A.Ax (BC.E6 A.g A.A1 (A.Bc m) A.Ax Y) a):=by
 let s:=A.Bc m;let l:=A.A1;let h:=Br.CJ A.g A.Ax Y
 have d:=BC.P3 A.g (AD l s) A.Ax Y uT a
 have o:∀a,Top.e p h a=Top.e p A.g a:=Br.Hc _ _ _
 have r:=Al.S10 j h l k.1 ⟨A.unit,k.2.1⟩ (λa ha=>(o a).trans (A.Fj k a ha)) s a.val
 have n:=Br.Fq A.g A.Ax Y uT a
 have v:(λi=>Top.e p A.g (l i)+s i+if l i=1 then 1 else 0)=m:=by
  simpa only [AC,AO,A4.By,AN.Fl,A4.action,Al.DN _ k.1] using funext (A.HA k b)
 have u:(A.Bl c Y).e A.h a=Top.e p A.g a.val:=by
  rw[A.J4 k c Y jT]
  by_cases t:a.val∈zJ A.A1
  ·obtain⟨i,hi⟩:=t;rw[←hi,A.Kw k];simp[Bc,top]
  ·rw[A.Jt k _ _ t,A.Fj k _ t]
 rw[BA.H,A.G4 k,A.QX,A.QX,A.J4 k c Y b,u]
 simp only [o,v] at r
 erw[BC.Jr,r] at d
 clear r u
 rw[show (A.Bl c Y).h₀ a=vZ (qB p) (BR A.g A.Ax Y a) from rfl,show A.h=(λi=>Top.e p A.g (l i)+if l i=1 then 1 else 0) from rfl]
 simp only [AO,A4.By,AN.Fl,Al.Ae,BC.E6,s,l,Ax,h,A4.action,add_tsub_cancel_left] at n d ⊢
 linarith only [n,d]
end Base
namespace Base
variable{κ:Type}[qK κ][zE κ]{p B:qF}[Qp p](A:Base κ p B)
def fiber(n:qF)(m:κ->qF)(c:A.Out->qF):qH (A6 n p):=AI.fiber (A.AO m) A.Ax c n
lemma Z17(j:2 < p)(k:A.Am){m:κ->qF}(b:A.h<=m) {r:qF} (c:A.Out->qF) (d:A.A25+(∑a,c a)=r):∑Y:A.AH,(A.Bl c Y).scalar m p= ∑o∈A.fiber (r+(∑i,m i)-1) m c,AB _ p o:=by
 have:qR (vN A.Ax):=⟨uT⟩;rw[fiber,AI.PR (A.AO m) A.Ax c (A.P7 k b c d),bG];apply TR (BC.E6 A.g A.A1 (A.Bc m) A.Ax);intro Y;rw[BA.scalar,A.NT k c Y b]
 refine qC (_* ·) (bH rfl λa _=> ?_)
 rw[A.QW j k c Y b,A.J4 k c Y b,BC.Jr];rfl
omit [zE κ] in
lemma MU(j:A.Am){m:κ->qF}(k:A.h<=m){n:qF}{c:A.Out->qF}{o:A6 n p}(b:o∈A.fiber n m c):A.A1∈BI.DX n m p o:=by
 let d:=
  funext λa=>AI.JP b a;rw[BI.FI,d];exact⟨j.1,A.HA j k,A.JS j m⟩
end Base
section
variable{κ:Type}[qK κ]{p r B:qF}[Qp p]
def mark(x:CZ κ p r B)(Y:x.1.AH):A7 κ p r B:=
 ⟨x,Y⟩
def DO(p r B:qF)[Qp p](m:κ->qF):qH (CZ κ p r B):=(FZ κ p r B).filter λx=>x.1.h<=m
@[simp] lemma NQ{x:CZ κ p r B}:x∈FZ κ p r B↔ x.1.Am∧x.1.A25+(∑a,c x a)=r:=by simp[FZ]
@[simp] lemma Eb{x:CZ κ p r B}{m:κ->qF}:x∈DO p r B m↔x.1.Am∧x.1.A25+(∑a,c x a)=r∧x.1.h<=m:=by simp[DO,and_assoc]
lemma PA(m:κ->qF)(F:A7 κ p r B->qL) (j:∀x∈FZ κ p r B,¬x.1.h<=m→ ∀Y,F (mark x Y)=0):(∑z∈Fh κ p r B,F z)= ∑x∈DO p r B m,∑Y:x.1.AH,F (mark x Y):=by
 rw[Fh,dif_pos (qU:p.Prime),sum_sigma,DO,bF];refine bA rfl λx k=> ?_
 split
 ·rfl
 ·exact bL λY _=>j x k ‹_› Y
def Pf(p r B:qF)[Qp p](m:κ->qF):Prop:=∀o:A6 (r+(∑i,m i)-1) p,∀l∈BI.DX _ m p o,∃! x:CZ κ p r B,x∈DO p r B m∧x.1.A1=l∧o∈x.1.fiber (r+(∑i,m i)-1) m (c x)
lemma K13(m:κ->qF)(h:Pf p r B m):(∑x∈DO p r B m,∑o∈x.1.fiber (r+(∑i,m i)-1) m (c x),AB _ p o)=BI.mass (r+(∑i,m i)-1) m p:=by
 unfold Base.fiber AI.fiber BI.mass;simp_rw[bF];rw[bE];refine bA rfl λo _=> ?_;rw[←bF];simp_rw[←AI.Ct];refine sum_bij (λx _=>x.1.A1) ?_ ?_ ?_ (λ_ _=>rfl)
 ·intro x j;let⟨j,q⟩:=bB.mp j;obtain⟨k,_,u⟩:=Eb.mp j;exact x.1.MU k u q
 ·intro x j y b w;let⟨j,q⟩:=bB.mp j;let⟨b,v⟩:=bB.mp b;obtain⟨k,_,u⟩:=Eb.mp j;exact(h o _ (x.1.MU k u q)).unique
   ⟨j,rfl,q⟩ ⟨b,w.symm,v⟩
 ·intro l t;obtain⟨x,⟨j,w,q⟩,_⟩:=h o l t;exact⟨x,bB.mpr ⟨j,q⟩,w⟩
variable[zE κ]
lemma Se(j:2 < p)(m:κ->qF)(h:Pf p r B m):AQ r B m p=BI.mass (r+(∑i,m i)-1) m p:=by
 rw[←K13 m h];refine(PA m _ ?_).trans ?_
 ·intro x hx hm Y
  change (x.1.Bl (c x) Y).scalar m p=0
  rw[BA.scalar,BA.Dz,BA.Ln _ (by rwa[x.1.G4 (NQ.mp hx).1]),xP,xE]
 ·refine bA rfl λx hx=> ?_
  obtain⟨k,hr,hm⟩:=Eb.mp hx;exact x.1.Z17 j k hm (c x) hr
end
end BY
end

-- Translate the incidence conditions into linear algebra.
namespace Probe
lemma Kb{p:qF}[Qp p]{G:Type*}[qN G]{T:Type*}[qW T][qZ (qB p) T]{f:T->G}(j:∀a b,f (a+b)=f a*f b)(v:T)(n:qF):f v^n=f ((n:qB p)•v):=by rw[zV];exact(map_nsmul (vB (λx=>wH (f x)) j) n v).symm
end Probe
section
namespace BK
open Incid Module
abbrev Af(K:Type*)(r:qF):=qP r->K
abbrev Onto(K:Type*)[vE K](r:qF):={f:V3 K→ₗ[K] Af K r// vA f}
variable{K:Type*}[vE K]
section
variable{r:qF}
def Cd(f:Onto K r):FP K r:=⟨vQ f.1.dualMap,by
  rw[LinearMap.finrank_range_of_inj (xK f.2),
   xU,finrank_fintype_fun_eq_card,wB]⟩
lemma QB(W:FP K r):∃f:Onto K r,Cd f=W:=by
 let _:Module.Free K ↥W.1:=Module.Free.of_divisionRing K ↥W.1
 let e:=
  LinearEquiv.ofFinrankEq (R:=K) (Dual K (Af K r)) ↥W.1 (by rw[xU,finrank_fintype_fun_eq_card,wB,W.2])
 let t:=W.1.subtype.comp e.toLinearMap;let f:=
  (evalEquiv K (Af K r)).symm.toLinearMap.comp (t.dualMap.comp (Dual.eval K (V3 K)))
 let j:f.dualMap=t:=by refine yO fun o=>yO λx=> ?_;exact apply_evalEquiv_symm_apply K _ o (t.dualMap (Dual.eval K _ x))
 let k:vA f:=by rw[←LinearMap.dualMap_injective_iff,j];exact W.1.injective_subtype.comp e.injective
 let b:Cd (⟨f,k⟩:Onto K r)=W:=by
  apply qV;change vQ f.dualMap=W.1;rw[j,show t=_ from rfl,LinearMap.range_comp_of_range_eq_top _ e.range,
   Submodule.range_subtype]
 exact⟨_,b⟩
end
abbrev A7:=qP 15 ⊕ qP 15
abbrev dim:A7->qF:=wS (λ_=>1) (λ_=>2)
abbrev Bq(K:Type*)[vE K](d:A7->qF):=∀i:A7,Onto K (d i)
def Gm(s:Bq K dim):Lb K:=(λi=>Cd (s (.inl i)),λj=>Cd (s (.inr j)))
lemma R15:vA (Gm (K:=K)):=by rintro⟨u,v⟩;choose f j using λi=>QB (u i);choose g k using λi=>QB (v i);exact⟨Sum.rec (motive:=λi:A7=>Onto K (dim i)) f g,zI (funext j) (funext k)⟩
abbrev L3(x:Lb K)(i j:qP 15):Prop:=vZ K ((x.1 i).val⊓(x.2 j).val:qG K (Dual K (V3 K)))=1
abbrev C22(K:Type*)[vE K]:={s:Bq K dim// AH (L3 (Gm s))}
open Cj
abbrev C9(K:Type*)[vE K]:={L:Slot Dk->Kˣ// Aw L∧L base=1}
def CR(L:C9 K):Kˣ:=L.val (Ad none)
def BT(L:C9 K)(i:A7):Kˣ:=L.val (Ad (some i))
section
variable{p:qF}[Qp p]
variable{d:A7->qF}
abbrev Bh(s:Bq (qB p) d)(i:A7):V3 (qB p)→ₗ[qB p] Af (qB p) (d i):=(s i).val
abbrev Hv:=qP 3 ⊕ A7
abbrev D9(d:A7->qF):=Σ i:A7,qP (d i)
def Bp(L:C9 (qB p)):Hv->(qB p)ˣ:=L.val∘Meas.Ev
def FF(d:A7->qF)(L:C9 (qB p))(i:D9 d):(qB p)ˣ:=CR L*BT L i.1
variable(L:C9 (qB p))
abbrev ω (i:A7):=CR L*BT L i
open A5
abbrev Q:=A4.BV p Hv
abbrev α:=A4.action (Bp L)
abbrev Qx(p:qF):=Dual (qB p) (V3 (qB p))
def xp(a:Q (p:=p)):V3 (qB p):=λj=>a.toAdd (.inl j)
def yp(a:Q (p:=p))(i:A7):=a.toAdd (.inr i)
def EO(i:A7)(j:Qx p):Ai (α L) (ω L i) where
 z a b:=yp b i*j (xp a)
 t _:=0
 z_one_left a:=by rw[show xp (1:Q (p:=p))=0 from rfl,map_zero,mul_zero]
 z_one_right a:=zero_mul _
 t_one:=rfl
 cocycle a b c:=by rw[show xp (a*b)=xp a+xp b from rfl,show yp (b*c) i=yp b i+yp c i from rfl,vM];ring
 lift_eq a b:=by
  rw[show xp (α L a)=(CR L:qB p)•xp a from rfl,
   show yp (α L b) i=(BT L i:qB p)*yp b i from rfl,uJ,fO,
   EZ,ω,Units.val_mul];ring
abbrev Bs(p:qF)(d:A7->qF):=∀i:A7,V3 (qB p)→ₗ[qB p] Af (qB p) (d i)
variable(β:Bs p d)
abbrev rep:CN (α L) (FF d L):=PS _ _ λi=> EO L i.1 ((LinearMap.proj i.2).comp (β i.1))
abbrev BW:=(rep L β).A2
abbrev diag:=(rep L β).lift
abbrev BS(s:Bq (qB p) d):=diag L (Bh s)
section
variable{L β}
def r (a:BW L β):=xp a.base
def y (a:BW L β):=yp a.base
def z (a:BW L β)(i:A7):Af (qB p) (d i):=λj=>a.fiber ⟨i,j⟩
lemma FX{a b:BW L β}(k:r a=r b)(c:y a=y b)(d:z a=z b):a=b:=by
 refine Pair.A2.ext (uA.injective (funext λi=> ?_))
  (funext λi=>zB (zB d i.1) i.2)
 cases i with
 |inl j=>exact zB k j
 |inr j=>exact zB c j
@[simp] lemma D23(a b:BW L β):r (a*b)=r a+r b:=rfl
@[simp] lemma E23(a b:BW L β)(i):y (a*b) i=y a i+y b i:=rfl
@[simp] lemma R3(a b:BW L β) (i):z (a*b) i=z a i+z b i+y b i•β i (r a):=rfl
@[simp] lemma W24:r (1:BW L β)=0:=rfl
@[simp] lemma X24(i):y (1:BW L β) i=0:=rfl
@[simp] lemma Y24(i):z (1:BW L β) i=0:=rfl
@[simp] lemma J22(a:BW L β):r (diag L β a)=(CR L:qB p)•r a:=rfl
@[simp] lemma K22(a:BW L β)(i):y (diag L β a) i=(BT L i:qB p)*y a i:=rfl
@[simp] lemma C25(a:BW L β) (i):z (diag L β a) i=(ω L i:qB p)•z a i:=by
 funext j;exact jB _
end
def CU(u:V3 (qB p)):BW L β:=⟨uU (wS u 0),0⟩
def Bi(u:A7->qB p):BW L β:=⟨uU (wS 0 u),0⟩
abbrev Bk(i:A7):=Bi L β (jP i 1)
def central(u:∀i:A7,Af (qB p) (d i)):BW L β:=(rep L β).incl (uU (λi=>u i.1 i.2))
abbrev Ao(i:A7)(t:Af (qB p) (d i)):=central L β (jP i t)
lemma A15(u v):central L β (u+v)=central L β u*central L β v:=qT (rep L β).incl (uU λi:D9 d=>u i.1 i.2) (uU λi:D9 d=>v i.1 i.2)
lemma E18(i:A7)(u v):Ao L β i (u+v)=Ao L β i u*Ao L β i v:=(qC (central L β) (Pi.single_add i u v)).trans (A15 _ _ _ _)
lemma EN(i t a):Ao L β i t*a=a*Ao L β i t:=(rep L β).central _ _
@[simp] lemma R24(t):r (CU L β t)=t∧y (CU L β t)=0∧z (CU L β t)=0:=⟨rfl,rfl,rfl⟩
@[simp] lemma S24(t):r (Bi L β t)=0∧y (Bi L β t)=t∧z (Bi L β t)=0:=⟨rfl,rfl,rfl⟩
@[simp] lemma T24(t):r (central L β t)=0∧y (central L β t)=0∧z (central L β t)=t:=⟨rfl,rfl,rfl⟩
lemma Ph(u v):CU L β (u+v)=CU L β u*CU L β v:=by
 apply FX<;>try funext i;all_goals simp
lemma Ku(u v):Bi L β (u+v)=Bi L β u*Bi L β v:=by
 apply FX<;>try funext i;all_goals simp
open scoped commutatorElement in
lemma HC(u:V3 (qB p))(i:A7):⁅CU L β u,Bk L β i⁆=Ao L β i (β i u):=by
 rw[fF,qS (_*_),←fV];apply(xO).mpr;apply FX
 ·simp[Bk,Ao]
 ·funext j;simp[Bk,Ao]
 ·funext j;by_cases h:j=i
  ·subst j;simp[Bk,Ao]
  ·simp[Bk,Ao,yI h]
lemma Kv(s:Bq (qB p) dim):qD (BW L (Bh s))=p^78:=by rw[Pair.Km,zG uA,vJ,vJ,vX,←zF];simp[D9,Hv,A7,dim,jG,Fintype.card_sigma,kW]
end
end BK
end
section
namespace C5
open Cj Meas AA
lemma NV{s:I}(j:mult s≠0):s.1.card<=1:=by
 by_contra h
 have:IsEmpty {i// Ev i=s}:=⟨by rintro⟨i|i,k⟩ <;> apply h<;>rw[←k]<;>simp[Ev,x,y,Ad]⟩
 let hb:s≠base:=λe=>h (by simp[e,base])
 exact j (by rw[mult,cF,wT hb])
lemma R22(i:BK.A7):mult (y i)=1:=by rw[mult,jG,zZ,TH,kW];simp[Ev,x,y,Ad,base,kF]
lemma QM: ∑i,mult i=34:=by unfold mult;rw[kJ,←uR,zG (kQ Ev)];simp[jG,DS]
variable{p:qF}[Qp p](z:Item p)
lemma Lp{G:Type}[qN G](g:qJ G){L:I->(qB p)ˣ}(j:vN L)(h:∀i,AC p g (L i)=mult i)(k:∀a,a∉zJ L->AC p g a=0):∑a,Top.e p g a=33:=by
 let b:∑a,AC p g a=34:=
  (Fintype.sum_of_injective L j mult (AC p g) k (λi=>(h i).symm)).symm.trans QM;simp only[AC,kJ,Finset.sum_ite_eq',kV,ite_true] at b;exact Nat.succ.inj b
lemma Db(j:DF z)(a:(qB p)ˣ)(h:AX _ p z.obj a≠0):∃s:I,z.A1 s=a∧s.1.card<=1:=by
 let⟨s,k⟩:a∈zJ z.A1:=by_contra λe=>h (j.2.2 a e);exact⟨s,k,NV (by rwa[←j.2.1,k])⟩
lemma W22(i:BK.A7):x≠y i:=by simp[x,y,Ad,kF]
lemma PB:vN y:=by intro i j h;simpa[y,Ad,kF] using h
omit [Qp p] in
lemma MD(k:Aw z.A1):vN (λi=>z.A1 x*z.A1 (y i)):=λ_i _j h=>PB (k.injective (fN h))
lemma B0(j:Aw z.A1)(w:I)(b:x≠w):A9.M z.A1 (z.A1 x*z.A1 w) mult=3*mult w:=by
 classical
 let g:qP 3->I:=λ_=>x;let k:Option DS->I:=λt=>t.elim base y;let e:=kK (Option DS);let _:zE (Option DS):=LinearOrder.lift' e e.injective
 let c:A9.BD g+A9.BD k=mult:=by
  funext a;simp only[yS,A9.BD,mult,jG,zZ,
   TH,kW,Fintype.sum_option];simp[g,k,Ev,ZT];omega
 let n(u v:Option DS):z.A1 (k u)*z.A1 (k v)≠z.A1 x*z.A1 w:=by
  intro h
  let d:none∈(k u).val+(k v).val:=by rw[(j _ _ _ _).mp h];simp[x,Ad]
  cases u<;>cases v<;>simp[k,y,base,Ad] at d
 let q(u:I):z.A1 x*z.A1 u=z.A1 x*z.A1 w↔u=w:=
  (mul_right_inj _).trans j.injective.eq_iff
 let r(s:I):A9.BD g s=if x=s then 3 else 0:=by
  rw[A9.BD,jG,zZ,TH];by_cases h:x=s<;>simp[g,h]
 rw[←c,A9.JF,←A9.Ho _ _ g,←A9.Ho _ _ k]
 let o:A9.BF z.A1 (z.A1 x*z.A1 w) (A9.BD g)
   (A9.BD k)=3*A9.BD k w:=by
  rw[A9.BF,WH x]
  ·simp[r,q]
  ·intro i m;simp[r,Ne.symm m]
 simp[o,g,n,q,b,r]
lemma FY(j:Aw z.A1)(i:BK.A7):A9.M z.A1 (z.A1 x*z.A1 (y i)) mult=3:=by rw[B0 z j _ (W22 i),R22,zT]
lemma JH(k:Aw z.A1)(i j:BK.A7):A9.M z.A1 (z.A1 x*z.A1 (pair (some i) (some j))) mult=0:=by
 let w:I:=pair (some i) (some j);let b:w.1.card=2:=by simp[w,pair]
 let c:x≠w:=λh=>by rw[←h] at b;simp[x,Ad] at b
 let d:mult w=0:=by
  by_contra h;have:=NV h;omega
 rw[B0 z k w c,d,xP]
end C5
end
section
namespace BK
open Filter CM AA Cj
open scoped Classical
variable{p:qF}[Qp p]
open Incid in
lemma F15{K:Type*}[vE K](j:(2:K)≠0):zS (C22 K)↔∃t:K,t^3=2:=by
 rw[←S5 j];constructor
 ·exact λ⟨s⟩=>⟨⟨Gm s.1,s.2⟩⟩
 ·rintro⟨x⟩;let⟨s,a⟩:=R15 x.val;exact⟨⟨s,by rw[a];exact x.2⟩⟩
open Meas (I)
variable(L:C9 (qB p))
lemma X14:vN (BT L):=L.2.1.injective.comp C5.PB
lemma Jj(b:(qB p)ˣ)(k:b≠CR L)(c:∀i,b≠BT L i):qD {j// Bp L j=b}=0:=by
 let _:IsEmpty {j// Bp L j=b}:=
  ⟨by rintro⟨i|i,h⟩;exact k h.symm;exact c i h.symm⟩
 exact cF
lemma LT(i:I):qD {j// Bp L j=L.val i}+(if L.val i=1 then 1 else 0)=Meas.mult i:=by
 simp only [Bp,Meas.mult,xF,L.2.1.injective.eq_iff,show L.val i=1↔ i=base by rw[←L.2.1.injective.eq_iff,L.2.2]]
lemma Nl(b:(qB p)ˣ)(h:b∉zJ L.val):qD {j// Bp L j=b}+(if b=1 then 1 else 0)=0:=by
 rw[Jj L _ (λe=>h ⟨Meas.x,e.symm⟩)
  (λj e=>h ⟨Meas.y j,e.symm⟩),wT (λe=>h ⟨base,L.2.2.trans e.symm⟩),yY]
variable{d:A7->qF}
abbrev C0(s:Bq (qB p) d):=(rep L (Bh s)).proj
lemma Kc(s:Bq (qB p) d):vA (C0 L s):=(rep L (Bh s)).seq.rightHom_surjective
lemma N3(s:Bq (qB p) d)(i:A7)(j:qP (d i)):(rep L (Bh s)).incl (A4.Ag p ⟨i,j⟩)=Ao L (Bh s) i (jP j 1):=by
 refine A5.Pair.A2.ext rfl ?_;funext ⟨k,l⟩;by_cases b:k=i
 ·subst k;simp[A4.Ag,Ao,central,xM]
 ·simp[A4.Ag,Ao,central,b]
lemma Qs(s:Bq (qB p) d)(U:qA (BW L (Bh s)))(h:∀i z,Ao L (Bh s) i z∈U):(C0 L s).ker<=U:=by
 let c:=rep L (Bh s);rw[show(C0 L s).ker=c.incl.range from c.seq.range_inl_eq_ker_rightHom.symm];rintro _ ⟨v,rfl⟩;refine A4.FU (U.comap c.incl) ?_ v;rintro⟨i,j⟩;rw[Subgroup.mem_comap];exact(N3 L s i j).symm▸h i _
lemma LC(s:Bq (qB p) d):(C0 L s).ker<=Top.D p (BS L s):=by
 apply Qs;intro i t;rw[Top.CY];intro a;let⟨r,j⟩:=(s i).2 t;let h:=HC L (Bh s) r i;rw[show Bh s i r=t from j,fF,qS (_*_),←fV] at h;rw[←h];exact Top.FG _ _ _ _ _
lemma QN(s:Bq (qB p) d)(a:(qB p)ˣ):Top.e p (BS L s) a=qD {j// Bp L j=a}:=by
 let h(u):C0 L s (BS L s u)=A4.action (Bp L) (C0 L s u):=rfl;exact(Top.e_eq a (f:=C0 L s) (Kc L s) h (LC L s)).trans
  (A9.Ed _ _ _ (Al.CI (Bp L)) a)
end BK
end
section
namespace Probe
open A5 BK Module Incid
open scoped commutatorElement
section
variable{p:qF}[Qp p]{d:A7->qF}(L:C9 (qB p))(β:Bs p d)(i j:A7)
def Ko:={f:(Af (qB p) (d i)→ₗ[qB p] qB p)×(Af (qB p) (d j)→ₗ[qB p] qB p) //(β i).dualMap f.1=(β j).dualMap f.2}
def Dt(f:Ko β i j)(a b:BW L β):qB p:=f.1.1 ((z a) i)*(y b) j+f.1.2 ((z a) j)*(y b) i+f.1.1 (β i (r a))*(y b) i*(y b) j
def F20(f:Ko β i j):Ai (diag L β) (ω L i*BT L j) where
 z:=Dt L β i j f
 t _:=0
 z_one_left _:=by simp[Dt]
 z_one_right _:=by simp[Dt]
 t_one:=rfl
 cocycle a b c:=by
  let k:f.1.1 (β i (r a))=f.1.2 (β j (r a)):=
   xI (show(β i).dualMap f.1.1=(β j).dualMap f.1.2 from f.2) (r a);simp only[Dt,D23,R3,E23,vM,uJ,fO,k];ring
 lift_eq a b:=by simp only[Dt,J22,C25,K22,uJ,fO,ω,Units.val_mul,EZ];ring
end
section
variable{G K:Type*}[qN G][vE K]{g:qJ G}{γ:Kˣ}(c:Ai g γ)
def skew(a b:G):K:=c.z a b-c.z b a
lemma Jz(u v:c.A2)(h:zC u.base v.base)(j:skew c u.base v.base=0):zC u v:=Pair.A2.ext h.eq
  (by rw[Pair.Eh,Pair.Eh,gE.mp j,xC u.fiber])
lemma Ds(a b d:G)(j:zC a d)(hb:zC b d):skew c (a*b) d=skew c a d+skew c b d:=
 A9.QA ⟨c.z,c.z_one_left,c.z_one_right,c.cocycle⟩ a b d j.eq hb.eq
lemma L16(a b:G)(h:zC a b):skew c (g a) (g b)=(γ:K)*skew c a b:=by
 let d:=c.lift_eq a b;let e:=c.lift_eq b a;rw[h.eq] at d;simp only[EZ] at d e;unfold skew;linear_combination d-e
lemma V20(a b:G)(h:zC a b)(n:qF):skew c (a^n) b=(n:K)*skew c a b:=by
 induction n with
 |zero=>simp[skew]
 |succ n j=>
  rw[vI,Ds c _ _ _ (h.pow_left n) h,j];push_cast;ring
lemma K19(a b t r s:G)(j:r*t=t*a)(k:s*t=t*b)(h:zC a b)(d:zC r s):skew c r s=skew c a b:=by
 let A:=c.cocycle r s t;let B:=c.cocycle s r t;let C:=c.cocycle r t b;let D:=c.cocycle s t a;let E:=c.cocycle t a b;let F:=c.cocycle t b a;rw[d.eq,k] at A;rw[j] at B C;rw[k] at D;rw[h.eq] at E;unfold skew;linear_combination A-B-C+D+E-F
lemma Pa(a b d:G)(j:zC d a)(hb:zC d b):skew c d (a*b)=skew c d a+skew c d b:=
 A9.Ds ⟨c.z,c.z_one_left,c.z_one_right,c.cocycle⟩ d a b j.eq hb.eq
end
section
open Cj
variable{p:qF}[Qp p](L:C9 (qB p))
structure L1(j:(qB p)ˣ)(P:A7->A7->Prop):Prop where
 noX:CR L≠j
 noY:∀k,BT L k≠j
 noZX:∀k,ω L k*CR L≠j
 onlyZY:∀k l,ω L k*BT L l=j->P k l
lemma GY(w:Meas.I)(j:0<w.1.card)(b:none∉w.1){P:A7->A7->Prop}(h:∀k l,({some k}:Multiset Dk)+{some l}=w.1->P k l):L1 L (CR L*L.val w) P:=by
 let mul(u v:Dk)(s:Meas.I)(e:L.val (Ad u)*L.val (Ad v)=L.val s):
   ({u}:Multiset Dk)+{v}=s.1:=by simpa[Ad,base] using (L.2.1 (Ad u) (Ad v) s base).mp (by rw[L.2.2,zT,e])
 let no(k:Dk):L.val (Ad k)≠CR L*L.val w:=by
  intro e
  let q:=qC Multiset.card ((L.2.1 (Ad k) base (Ad none) w).mp
   (by rw[L.2.2,zT];exact e))
  simp only[Ad,base,Multiset.card_add,Multiset.card_zero,Multiset.card_singleton] at q;omega
 refine⟨no _,λ_=>no _,?_,?_⟩
 ·intro k e;rw[ω,qS] at e;exact b (by rw[←mul (some k) none w (fN e)];simp)
 ·intro k l e;rw[ω,qS] at e;exact h k l (mul _ _ _ (fN e))
lemma FY(i:A7):L1 L (ω L i) (λ_ _=>False):=by
 apply GY L (Ad (some i)) (by simp[Ad]) (by simp[Ad])
 intro k l e;simpa[Ad] using qC Multiset.card e
lemma JH(i j:A7):L1 L (ω L i*BT L j) (λk l=>k=i∧l=j∨k=j∧l=i):=by
 have e:=L.2.1.QD none (some i) (some j);rw[L.2.2,div_one] at e;rw[show ω L i*BT L j=_ from e.symm]
 apply GY L (pair (some i) (some j)) (by simp[pair]) (by simp[pair])
 intro k l h
 have b:some k∈(pair (some i) (some j):Meas.I).val:=by rw[←h];simp
 simp[pair] at b;rcases b with rfl|rfl
 ·left;simpa using gI h
 ·right;rw[xC] at h;simpa using add_right_cancel h
end
section
variable{p:qF}[Qp p]{G:Type*}[qN G]{g:qJ G}{γ:(qB p)ˣ}(c:Ai g γ)
abbrev AL(u:(qB p)ˣ):qF:=(u:qB p).val
lemma HN{u:(qB p)ˣ}{a:G}(j:g a=a^AL u)(k:u≠γ):∃! t:c.A2,t.base=a∧c.lift t=t^AL u:=by
 let⟨v,q,h⟩:=c.S3 a (AL u) j (by
  rw[AL,vR];exact λe=>k (Units.ext e.symm))
 refine⟨⟨a,v⟩,⟨rfl,q⟩,?_⟩;rintro⟨b,w⟩ ⟨hb,o⟩;change b=a at hb;subst b;exact Pair.A2.ext rfl (h _ o)
end
lemma Hr{p:qF}[Qp p]{G:Type*}[qN G]{g:qJ G}{a b:(qB p)ˣ}(c:Ai g a){d:G}(j:d∈Top.Z p g b):Top.B8 p g (b⁻¹*a) (skew c d):=by
  let⟨h,q,o⟩:=(Top.Aa p g b).mp j;let k(x:G):zC d x:=(qQ.mp h x).symm;constructor
  ·exact λx y=>Pa c x y d (k x) (k y)
  ·intro x;let H:=L16 c d x (k x);rw[o,V20 c d (g x) (k _),vR] at H;rw[Units.val_mul,qS,←H,←qS,Units.inv_mul,zY]
lemma L9{p:qF}[Qp p]{G:Type*}[qN G]{g:qJ G}{o u v:(qB p)ˣ}(c:Ai g o){a b:G}(j:a∈Top.Z p g u)(hb:g b=b^AL v)(k:u*v≠o):skew c a b=0:=by
 let h:=Hr c j;let e:=h.scalar b;rw[hb,h.pow,AL,vR] at e;exact(mul_eq_mul_right_iff.mp e).resolve_left λt=>
  k (eq_inv_mul_iff_mul_eq.mp (Units.ext t))
section
variable{p:qF}[Qp p]{d:A7->qF}(L:C9 (qB p))(β:Bs p d){γ:(qB p)ˣ}(c:Ai (diag L β) γ)
lemma Qq(u:V3 (qB p)):diag L β (CU L β u)=CU L β u^AL (CR L):=by
 rw[Kb (p:=p) (Ph L β),AL,vR];apply FX<;>first|rfl|funext i;simp
lemma Le(k:A7)(b:qB p):diag L β (Bi L β (jP k b))=Bi L β (jP k b)^AL (BT L k):=by
 rw[Kb (p:=p) (Ku L β),AL,vR];apply FX
 ·simp
 ·funext l;by_cases j:l=k
  ·subst l;simp
  ·simp[yI j]
 ·funext l;simp
lemma Ga(i:A7)(t:Af (qB p) (d i)):Ao L β i t∈Top.Z p (diag L β) (ω L i):=by
 convert NL (w:=ω L) (m:=d) (rep L β) i t using 1;all_goals first|rfl|unfold Ao central put;congr!
lemma W15(a b:A7->qB p):zC (Bi L β a) (Bi L β b):=by rw[zC,SemiconjBy,←Ku,←Ku,xC]
def LQ(k l:A7):Af (qB p) (d k)→ₗ[qB p] qB p:=(vB (λz=>skew c (Ao L β k z) (Bk L β l)) (λu v=>by rw[E18,Ds c _ _ _ (EN L β _ _ _) (EN L β _ _ _)])).toZModLinearMap p
variable{i j:A7}
lemma NI(i j:A7):(β i).dualMap (LQ L β c i j)=(β j).dualMap (LQ L β c j i):=by
 refine yO λr=> ?_;let a:=Bk L β i;let b:=Bk L β j;let t:=CU L β r;let u:=Ao L β i (β i r);let v:=Ao L β j (β j r)
 let eq(k:A7):Ao L β k (β k r)*Bk L β k*t=t*Bk L β k:=by rw[←HC,fF];simp[t]
 let d:zC u b:=EN _ _ _ _ _;let hb:zC v a:=EN _ _ _ _ _;let g:zC u v:=EN _ _ _ _ _;let e:zC a b:=W15 _ _ _ _;let o:=K19 c a b t _ _ (eq i) (eq j) e
  ((g.mul_left hb.symm).mul_right (d.mul_left e));rw[Pa c _ _ _ (g.mul_left hb.symm) (d.mul_left e),
  Ds c _ _ _ g hb.symm,Ds c _ _ _ d e] at o
 let m:skew c u v=0:=by
  let n:u∈Top.Z p (diag L β) (ω L i):=
   Ga L β i (β i r);apply(Hr c n).Df;rw[show v=⁅t,b⁆ from(HC _ _ _ _).symm,fF,
   qS (_*_),←fV];exact Top.FG _ _ _ _ _
 change skew c u b=skew c v a;unfold skew at*;linear_combination o-m
end
end Probe
end
namespace BK
section
open Module A5 Probe AY Br
open scoped commutatorElement
variable{p:qF}[Qp p]{d:A7->qF}(L:C9 (qB p))(s:Bq (qB p) d)
abbrev Po(x):C0 L s (BS L s x)=α L (C0 L s x):=rfl
abbrev W (a:(qB p)ˣ):=vQ (Ce (C0 L s) a (Po L s))
lemma Nk:(C0 L s).ker<=vK _:=Qs L s _ λ_ _=>qQ.mpr λ_=>(EN _ _ _ _ _).symm
def Lg:AI.A3 (A4.action (FF d L)) (BB (C0 L s) (Po L s)):=by
 let f:=(rep L (Bh s)).incl;let e:A4.BV p (D9 d)≃*(C0 L s).ker:={
  toFun t:=⟨f t,rfl⟩
  invFun t:=uU t.val.fiber
  left_inv _:=rfl
  right_inv t:=qV (Pair.A2.ext (zO.mp t.2).symm rfl)
  map_mul' a b:=qV (qT f _ _) };exact⟨e,λt=>qV ((rep L (Bh s)).GO t).symm⟩
lemma Qg(j:2<p)(a:(qB p)ˣ):vZ (qB p) (vG (pull (qB p) (A4.action (Bp L)) - (a:qB p)•uS))=A9.M L.val a Meas.mult:=by
 refine(A9.Jk j (yA _ _) L.val L.2.1.injective ⟨_,L.2.2⟩ Meas.Ev _ (Al.CI (Bp L)) a).trans ?_
 apply qC (A9.M L.val a);funext i;rw[A9.Ed _ _ _ (Al.CI (Bp L))];exact LT L i
lemma R4(j:2<p)(a:(qB p)ˣ):vZ (qB p) (W L s a)+Top.e p (A4.action (FF d L)) a=A9.M L.val a Meas.mult+Top.e p (BS L s) a:=by
 let e:=Lg L s;let h:=xW (AA.ES p _ _ e.1 e.2 a);rw[h,←Qg L j];exact JR _ _ _ _ (Kc L s)
  (Nk L s) ((LC L s).trans (Top.Cm _ _ _))
lemma inW{a:(qB p)ˣ}(c:Ai (BS L s) a) {P:A7->A7->Prop}(h:L1 L a P)(v:∀i j z,P i j->skew c (Ao L (Bh s) i z) (Bk L (Bh s) j)=0):B5 c∈W L s a:=by
 apply Jf _ _ (Lg L s) (Kc L s) (Nk L s);rintro⟨i,j⟩;let t:Af (qB p) (d i):=jP j 1;rw[show((Lg L s).val (A4.Ag p ⟨i,j⟩)).val=_ from N3 L s i j]
 change Ao L (Bh s) i t∈(Top.Z p c.lift (ω L i)).map c.proj
 ·let β:=Bh s
  obtain⟨r,hr⟩:=(s i).2 t;rw[←show β i r=_ from hr];have o:=Hr c (Ga L β i (β i r));let d:=Ao L β i (β i r)
  have hs(t:BW L β):skew c d t=0:=by
   let F:=C0 L s;have m:F.ker<=o.hom.ker:=(LC L s).trans ((Top.Cm _ _ _).trans o.LG);change t∈o.hom.ker;rw[←TM m];refine A4.FU (o.hom.ker.map F) ?_ (F t)
   rintro(k|k)
   ·refine⟨CU L β (jP k 1),L9 c (Ga _ _ _ _) (Qq _ _ _) (h.noZX i),?_⟩
    apply uA.injective;funext a
    cases a<;>simp[F,C0,CU,A4.Ag,xM]
   ·refine⟨Bk L β k,by by_cases J:ω L i*BT L k=a;exact v i k _ (h.onlyZY _ _ J);exact L9 c (Ga _ _ _ _) (Le _ _ _ 1) J,?_⟩
    apply uA.injective;funext a
    cases a<;>simp[F,C0,Bk,Bi,A4.Ag,xM]
  obtain⟨U,hU0,w⟩:=(HN c (Qq L β r) h.noX).exists;obtain⟨T,hT0,hT⟩:=(HN c (Le L β i 1) (h.noY i)).exists;let B:= ⁅U,T⁆
  have n:B.base=d:=(fE c.proj U T).trans (by
   change ⁅U.base,T.base⁆=_;rw[hU0,hT0];exact HC _ _ _ _)
  have hc(x:c.A2):zC x B:=by
   apply Commute.symm;apply Jz c
   ·rw[n];exact EN _ _ _ _ _
   ·rw[n];exact hs _
  have u:B^p=1:=by
   have w:(U^p).base=1:=by
    change c.proj (U^p)=1
    rw[zD,show c.proj U=CU L β r from hU0,
     Kb (p:=p) (Ph L β),kC,cV]
    apply FX<;>try funext i
    all_goals simp
   rw[(hc U).F8]
   exact Commute.commutator_eq (Jz c _ _ (by rw[w];exact Commute.one_left _)
    (by rw[w];simp[skew]))
  refine⟨B,(Top.Aa _ _ _).mpr ⟨qQ.mpr (λx=>(hc x).eq),u,?_⟩,n⟩
  ·have y:zC U ⁅U,T^AL (BT L i)⁆ :=by
    rw[← (hc T).JM];exact(hc U).pow_right _
   rw[show B=⁅U,T⁆ from rfl,fE,w,hT,
    ←y.F8,← (hc T).JM,←jY]
   rw[ω,Units.val_mul,ZMod.val_mul,←Top.FM.L5 B u,zM (AL _)]
lemma Sx(b:2<p)(i:A7)(g:A9.M L.val (ω L i) Meas.mult=3):Meas.Bg p (BS L s) (ω L i)=((3-d i:qF):qY):=by
 have h:=Probe.FY L i
 have o:W L s (ω L i)=⊤ :=by
  apply top_unique;intro v _;obtain⟨c,rfl⟩:=EQ _ _ v
  exact inW L s c h (λ_ _ _ t=>t.elim)
 have m:=R4 L s b (ω L i);have n:vN (ω L):=λi j h=>X14 L (fN h)
 rw[o,finrank_top,D8,CH,g,
  show Top.e p (A4.action (FF d L)) (ω L i)=d i from
   Al.DN (ω L) n d i] at m
 unfold Meas.Bg;omega
lemma E15(d:2<p)(k l:A7) (o:A9.M L.val (ω L k*BT L l) Meas.mult=0):Meas.Bg p (BS L s) (ω L k*BT L l)= (vZ (qB p) ((Cd (s k)).val⊓(Cd (s l)).val:
    qG (qB p) (Dual (qB p) (Incid.V3 (qB p)))):qY):=by
 let β:=Bh s;let a:=ω L k*BT L l;let g:=BS L s;let M:=(Cd (s k)).val⊓(Cd (s l)).val;have h:=Probe.JH L k l
 have i:Top.e p (BS L s) a=0:=by
  rw[QN];exact Jj L _ h.noX.symm (λj=>(h.noY j).symm)
 have x:Meas.Bg p g a=(vZ (qB p) (H g a):qY):=by
  rw[D8,CH,i,jB];rfl
 let f (c:Ai g a):=LQ L β c;let e:=CL g a
 let T:AS g a→ₗ[qB p] Dual (qB p) (Incid.V3 (qB p)):={
  toFun v:=(β k).dualMap (f (e v) k l)
  map_add' v w:=yO λt=>add_sub_add_comm _ _ _ _
  map_smul' b v:=yO λt=>(smul_sub b _ _).symm }
 have y:vQ T=M:=by
  apply jM
  ·rintro _ ⟨v,rfl⟩
   exact⟨⟨f (e v) k l,rfl⟩,⟨_,(NI L β (e v) k l).symm⟩⟩
  ·rintro u ⟨⟨φ,hφ⟩,⟨ψ,hψ⟩⟩
   let F:Probe.Ko β k l:=⟨(φ,ψ),hφ.trans hψ.symm⟩;let c:Ai g a:=Probe.F20 L β k l F;let b:qB p:=if k=l then 2 else 1
   have hb:b≠0:=by
    unfold b
    split
    ·simpa using CharP.cast_ne_zero_of_ne_of_prime (qB p) Nat.prime_two (by omega:p≠2)
    ·exact one_ne_zero
   refine⟨b⁻¹•e.symm c,?_⟩
   have A:T (e.symm c)=b•u:=by
    rw[←hφ,←uJ];refine qC (β k).dualMap (yO λt=> ?_)
    change Dt L β k l F (Ao L β k t) (Bk L β l) -
     Dt L β k l F (Bk L β l) (Ao L β k t)=(b•φ) t
    by_cases B:k=l
    ·subst l
     have D:ψ=φ:=xK (s k).2 (hψ.trans hφ.symm);simp[b,Dt,Ao,Bk,F,D,two_smul]
    ·simp[b,Dt,Ao,Bk,F,B]
   simp_all
 have E:vG T=vQ (AM g a):=by
  apply jM
  ·intro v hv
   let c:=e v;have G:(β k).dualMap (f c k l)=0:=hv;have hb:=NI L β c k l;have J:f c k l=0:=xK (s k).2 (G.trans (wU _).symm)
   have K:f c l k=0:=xK (s l).2 (hb.symm.trans (G.trans (wU _).symm));have N:=R4 L s d a;change A9.M L.val a Meas.mult=0 at o;rw[o,i] at N
   have O:W L s a=⊥ :=Submodule.finrank_eq_zero.mp (by omega)
   apply(Submodule.Quotient.mk_eq_zero _).mp;change B5 c=0;apply O.le;apply inW L s c h
   rintro m n z (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
   ·exact xI J z
   ·exact xI K z
  ·rintro _ ⟨r,rfl⟩
   rw[vP];exact yO λt=>A9.NY r (Ao L β k (β k t)) (Bk L β l) (EN _ _ _ _ _)
 have Q:=T.finrank_range_add_finrank_ker;rw[y,E] at Q;rw[x]
 exact qC (λn:qF=>(n:qY))
  (xW ((vQ (AM g a)).finrank_quotient_add_finrank.trans Q.symm))
end
end BK
section
namespace A5
variable(k:Type*)[vE k]{G H:Type*}[qN G][qN H]
abbrev JG(e:G≃*H):=DP k e.toMonoidHom
lemma PJ(e:G≃*H)(v:E k H):JG k e.symm (JG k e v)=v:=by
 obtain⟨z,rfl⟩:=(vQ (Ac k H)).mkQ_surjective v;apply qC (vQ (Ac k H)).mkQ;apply qV;funext x y;simp
variable(g:qJ G)(h:qJ H)(e:G≃*H)(he:∀x,e (g x)=h (e x))
abbrev PF(g:qJ G)(a:k):=vG (pull k g-a•uS)
def P4(j:∀x,e (g x)=h (e x))(a:k):PF k h a ≃ₗ[k] PF k g a:=by
 let T:E k H ≃ₗ[k] E k G:={
  __:=JG k e
  invFun:=JG k e.symm
  left_inv:=PJ k e
  right_inv:=PJ k e.symm };apply T.ofSubmodules;ext x;obtain⟨v,rfl⟩:=T.surjective x;rw[Submodule.mem_map_equiv,T.symm_apply_apply];change pull k h v-a•v=0↔pull k g (DP k e.toMonoidHom v)-a•T v=0;rw[←KE k e.toMonoidHom g h j];change _↔T (pull k h v)-a•T v=0;rw[←uJ,←yJ,map_eq_zero_iff _ T.injective]
end A5
namespace Meas
open Cj
variable{p:qF}[Qp p]
lemma N0{G H:Type}[qN G][qN H](g:qJ G)(h:qJ H)(e:G≃*H)(j:∀x,e (g x)=h (e x))(a:(qB p)ˣ):Bg p g a=Bg p h a:=qC (λn:qF=>(n:qY)) (A5.P4 (qB p) g h e j a.val).finrank_eq.symm
lemma LD{z:Item p}(h:Aw z.A1)(s:EL):B9 p z (π s)= @Bg p _ _ z.obj.out.1.2 (AA.AG z.obj.out) (C4 z s):=by
 let j:=
  Ge z h _ _ (Function.surjInv_eq onto (π s));rw[B9,dif_pos (qU:p.Prime),j]
end Meas
namespace BK
open Cj Incid
open Meas (Item EL B9 π Bg x y Dc)
open Module
variable{p:qF}[Qp p]
variable{z:Item p}{h:Aw z.A1∧z.A1 base=1}{d:A7->qF}{s:Bq (qB p) d}
lemma Qi(e:AI.Bx (BS ⟨z.A1,h⟩ s) z.obj.out)(q:EL):B9 p z (π q)=Bg p (BS ⟨z.A1,h⟩ s) (z.A1 q.1*z.A1 q.2):=by
 rw[Meas.LD h.1 q];exact(@Meas.N0 p _ _ _ _ z.obj.out.1.2
  (BS ⟨z.A1,h⟩ s) (AA.AG z.obj.out) e.1 e.2 (Meas.C4 z q)).symm
lemma L6(e:AI.Bx (BS ⟨z.A1,h⟩ s) z.obj.out)(k:2<p)(i j:A7):B9 p z (Meas.cube i j)=(vZ (qB p) ((Cd (s i)).val⊓(Cd (s j)).val:qG (qB p) (Dual (qB p) (V3 (qB p)))):qY):=by
 let L:C9 (qB p):=⟨z.A1,h⟩;let b:=C5.JH z h.1 i j;let c:=h.1.QD none (some i) (some j);rw[h.2,div_one] at c;change z.A1 x*z.A1 (pair (some i) (some j))=ω L i*BT L j at c;rw[Meas.cube,Qi (z:=z) e,c];rw[c] at b;exact E15 L s k i j b
lemma Pu{s:Bq (qB p) dim}(e:AI.Bx (BS ⟨z.A1,h⟩ s) z.obj.out)(k:2<p):Dc (B9 p z)↔Incid.AH (L3 (Gm s)):=by
 let b:(λi j:qP 15=>B9 p z (Meas.cube (.inl i) (.inr j))=1)=
   L3 (Gm s):=by
  funext i j;rw[L6 (z:=z) e k];exact propext (by exact_mod_cast Iff.rfl)
 rw[Meas.Dc,b];refine⟨λq=>q.2.2,λq=>⟨λi=> ?_,λi=> ?_,q⟩⟩
 ·rw[Meas.DW,Qi (z:=z) e];let c:=Sx ⟨z.A1,h⟩ s k i (C5.FY z h.1 i);change Bg p _ (ω ⟨z.A1,h⟩ i)+(dim i:qY)=3;rw[c];cases i<;>rfl
 ·rw[L6 (z:=z) e k,inf_idem,(Cd (s i)).2]
lemma SX(C:qF)(f:qF->qL)(h:∀(p:qF)[Qp p], C<p→ 2<p→ (f p≠0↔zS (C22 (qB p)))):¬Adm f:=by
 have key(p:qF)(c:p.Prime)(b:C<p)(d:2<p):f p≠0↔ GP p≠0:=by
  let _:Qp p:=⟨c⟩
  rw[h p b d,Jb c,F15 (by simpa using CharP.cast_ne_zero_of_ne_of_prime (qB p) Nat.prime_two (by omega:p≠2))]
 apply Z15
 ·intro M g N;obtain⟨p,t,c,m,z⟩:=MS.1 M g (N+C+3)
  exact⟨p,by omega,c,m,by_contra λk=>(key p c (by omega) (by omega)).mp k z⟩
 intro M g N;obtain⟨p,t,c,m,z⟩:=MS.2 M g (N+C+3)
 exact⟨p,by omega,c,m,(key p c (by omega) (by omega)).mpr z⟩
end BK
end
section
namespace C6
open Finset Meas AA BY AI Br AY
open scoped Classical
variable{p B:qF}[Qp p]
abbrev AH(A:Base I p B):=BC.AH (A.AO mult) A.Ax
abbrev rank(A:Base I p B)(Y:AH A)(a:A.Out):=vZ (qB p) (Y a)
abbrev quot(A:Base I p B)(Y:AH A):=CJ (A.AO mult) A.Ax Y
def P5(A:Base I p B)(Y:AH A)(z:Item p):Prop:=A.A1=z.A1∧zS (Bx (quot A Y) z.obj.out)
variable(A:Base I p B)(hs:A.Am)(hm:A.h<=mult)
include hs hm in
lemma size:qD (A.Ah×BC.Go p (A.Bc mult))=p^(A.A25+33):=by
 let h:=A.P7 hs hm (r:=A.A25) (λ_=>0) (by simp)
 rw[C5.QM] at h;simpa using h
variable(Y:AH A)
include hs hm in
lemma Qh:(∑a,rank A Y a)<=A.A25:=by
 let j:=Kr (A.AO mult) A.Ax Y;let k:=yU j;rw[HV _ _ _ uT,Top.Ez p _ (size A hs hm),
  C5.Lp _ hs.1 (A.HA hs hm) (A.JS hs mult),yQ] at k;exact(kO (qU:p.Prime).one_lt).mp k
include hs hm in
lemma W12:qD (_⧸Az (A.AO mult) A.Ax Y)=p^(A.A25-(∑a,rank A Y a)+33):=by
 apply wC (xJ (α:= ↥(Az (A.AO mult) A.Ax Y)));rw[←uE,size A hs hm,
  HV _ _ _ uT,←zF];let h:=Qh A hs hm Y;change p^(A.A25+33)=p^(A.A25-(∑a,rank A Y a)+33+ ∑a,rank A Y a);congr 1;omega
include hs hm in
lemma G17(j:A.A25<=45):∃z:Item p,DF z∧P5 A Y z∧z.r.1+∑a,rank A Y a=A.A25:=by
 let r:qP 46:=⟨A.A25 - ∑a,rank A Y a,by omega⟩
 let⟨o,⟨e⟩⟩:=FD (quot A Y) (W12 A hs hm Y);let z:Item p:=⟨r,o,A.A1⟩;refine⟨z,?_,⟨rfl,⟨e⟩⟩,zW (Qh A hs hm Y)⟩
 ·let _:qN (qP (p^(r.1+33))):=z.obj.out.1.2
  let he(a:(qB p)ˣ):AX _ p z.obj a=AC p (A.AO mult) a:=by change AC p (AG z.obj.out) a=_;rw[←ES p (quot A Y) (AG z.obj.out) e.1 e.2 a];simp[AC,quot,Hc]
  exact⟨hs.1,λi=>(he _).trans (A.HA hs hm i),
   λa ha=>(he a).trans (A.JS hs mult a ha)⟩
end C6
end
section
namespace FS
open Finset BY AE AY
open scoped Classical
variable{κ:Type}[qK κ]{p r B:qF}
def F5(p B:qF)[Qp p](m:κ->qF):qH (Base κ p B):=
 let _:=zU (Base κ p B)
 univ.filter λA=>A.Am∧A.h<=m
@[simp] lemma Hm[Qp p] {A:Base κ p B} {m:κ->qF}:A∈F5 p B m↔ A.Am∧A.h<=m:=by simp[F5]
variable[Qp p]
def term(A:Base κ p B)(m:κ->qF)(Y:BC.AH (A.AO m) A.Ax)(b u:A.Out->qF):qL:=(1:qL)/qD (AZ (A.AO m))* ∏a,mu p (vZ (qB p) (Y a))*CG p ((vZ (qB p) (BR (A.AO m) A.Ax Y a):qY) - (Top.e p (A.AO m) a.val:qY)) (Top.e p (A.AO m) a.val) (b a) (u a)
section
def Gd(r:qF)(A:Base κ p B):qH (A.Out->qP (r+1)):=univ.filter λd=>A.A25+(∑a,(d a).val)=r
@[simp] lemma KV{A:Base κ p B}{d:A.Out->qP (r+1)}:d∈Gd r A↔A.A25+(∑a,(d a).val)=r:=by simp[Gd]
lemma L12(p r B:qF)[Qp p](m:κ->qF):DO p r B m=(F5 p B m).sigma (Gd r):=by
 ext x;simp[Eb,mem_sigma,Hm,KV,c];tauto
end
variable[zE κ]
lemma Jw(j:2 < p)(r B:qF)(P:κ→κ->qF)(m:κ->qF):BY.HR r B P m p=∑A∈F5 p B m,∑Y:BC.AH (A.AO m) A.Ax,
 ∑d∈Gd r A,∑b:∀a,qP ((d a).val+1) with (λi j=>(b (A.prod i j)).val)=P,term A m Y (λa=>(b a).val) (λa=>(d a).val-(b a).val):=by
 let F (z:A7 κ p r B):=
  ∑b:(row z).Bt with (row z).matrix b=P,(row z).split m p b
 have hz(x:CZ κ p r B) (k:x∈FZ κ p r B)
   (e:¬x.1.h<=m) (Y:x.1.AH):F (mark x Y)=0:=
  bL λb _=>by
   change (x.1.Bl (c x) Y).split m p b=0
   unfold BA.split;rw[BA.Dz,BA.Ln _ (by rwa[x.1.G4 (NQ.mp k).1]),xP,xE]
 change (∑z∈Fh κ p r B,F z)=_;rw[PA m F hz,L12,sum_sigma];refine bA rfl λA hA=> ?_;obtain⟨v,e⟩:=Hm.mp hA;change (∑d∈Gd r A,∑Y:A.AH,F (mark ⟨A,d⟩ Y))=_
 conv_lhs=>rw[bE]
 apply TR (BC.E6 A.g A.A1 (A.Bc m) A.Ax);intro Y;refine bA rfl λd _=> ?_;refine bA ?_ λb _=> ?_
 swap
 ·let t:=λa=>(d a).val
  change (A.Bl t Y).split m p b=_
  unfold BA.split;rw[A.NT v t Y e,term]
  refine qC (_* ·) (bH rfl λa _=> ?_)
  rw[BA.θ,A.QW j v t Y e,A.J4 v t Y e]
  exact congrArg₂ (· * ·) (qC (mu p) (BC.Jr A.g A.A1 (A.Bc m) A.Ax Y a).symm) rfl
 ext b
 simp only [bB,bI,true_and];exact⟨λhb=>bB.mpr ⟨bI _,hb⟩,λhb=>(bB.mp hb).2⟩
end FS
end
section
namespace BY
open Finset AI AA A4
open scoped Classical
variable{κ:Type}[qK κ]{p k B:qF}[Qp p]{G:Type}[qN G][qI G]
omit [qK κ][qI G] in
lemma A13{g:qJ G}{s:qH (qB p)ˣ} (R:Top.Bu p g s) (A:Base κ p B) (e:A3 R.BO A.g):A.A25=kB p (qD (Top.D p g)):=by
 have h:(Top.D p R.BO).map R.core.subtype=Top.D p g:=by
  rw[show Top.D p R.BO=(Top.D p g).comap R.core.subtype from SetLike.ext λy=>R.PN y,Subgroup.map_comap_eq,WB,inf_eq_right.mpr R.D18]
 change kB p (qD (Top.D p A.g))=_
 rw[←Top.Gr p (f:=e.1.toMonoidHom) e.1.surjective e.2,
  WM e.1.injective,←h,
  WM R.core.subtype_injective]
lemma G18{g:qJ G}(A:Base κ p B)(m:κ->qF)(j:BI.EG m (AC p g) A.A1)(k:A.A1 A.unit=1)(R:Top.Bu p g (univ.image A.A1))(e:A3 R.BO A.g):A.Am∧A.h<=m∧zS (A3 (A.AO m) g):=by
 let t:=λi=>Top.e p R.DB (A.A1 i)
 let v:A3 (By A.g A.A1 t) g:=
  (LV e.symm (Pc R j.1 (by intro a;simp)).symm).trans
   ⟨R.G6,R.Mg⟩
 let b:=ES p (By A.g A.A1 t) g v.1 v.2
 let o(a:(qB p)ˣ)(c:a∉zJ A.A1):AC p A.g a=0:=by
  let h:=(b a).trans (j.2.2 a c);rw[AC,By,AN.Fl,action,Al.NJ _ _ _ c,
   jB] at h;exact h
 let q(i:κ):A.h i+t i=m i:=by let h:=(b (A.A1 i)).trans (j.2.1 i);rw[AC,By,AN.Fl,action,Al.DN _ j.1] at h;change AC p A.g (A.A1 i)+t i=m i;rwa[AC,add_right_comm]
 let d:A.Bc m=t:=by funext i;rw[Base.Bc,Pi.sub_apply,←q,ZE]
 refine⟨⟨j.1,k,o,?_⟩,λi=> ?_,?_⟩
 ·exact λi=>NA e (R.K8 _ (mem_image_of_mem _ (bI i)))
 ·exact(xR (A.h i) (t i)).trans (q i).le
 ·rw[Base.AO,d];exact⟨v⟩
lemma P0(g:qJ G)(l:κ->(qB p)ˣ)(m:κ->qF)(j:qD G=p^k)(c:BI.EG m (AC p g) l)(R:Top.Bu p g (univ.image l))(o:qD R.core<=p^B):∃A:Base κ p B,A.Am∧A.A1=l∧A.h<=m∧zS (A3 (A.AO m) g)∧A.A25=kB p (qD (Top.D p g)):=by
 let n:1∈zJ l:=by
  by_contra h;let r:=c.2.2 1 h;simp[AC] at r
 let⟨i,q⟩:=n;let s:=R.core.card_subgroup_dvd_card;rw[j] at s;obtain⟨d,_,s⟩:=(uY (qU:p.Prime)).mp s;let t:=(kO (qU:p.Prime).one_lt).mp
  (s.symm.le.trans o);let⟨b,⟨e⟩⟩:=FD R.BO s;let A:Base κ p B:=⟨qU,⟨d,uO t⟩,b,l,i⟩;let v:=e;let⟨u,w,y⟩:=G18 A m c q R v;exact⟨A,u,rfl,w,y,A13 R A v⟩
end BY
end
section
namespace FO
open AI AA A4
open scoped Classical
section
variable{G H P Q:Type*}[qN G][qN H][fT P][fT Q]{g:qJ G}{h:qJ H}{k:qJ P}{l:qJ Q}
lemma Nu[qI H](j:A4.DJ g l) (b:A4.DJ h k)(e:A3 (zN g k) (zN h l)):zS (A3 g h):=by
 let c:=KR j e;let hb:=Finite.injective_iff_bijective.mp (c.comp (KR b e.symm))
 let d:vA (Es e):=by intro y;let⟨x,o⟩:=hb.2 y;exact⟨Es e.symm x,o⟩
 exact⟨⟨vH (Es e) ⟨c,d⟩,
  λx=>qC cK (Lh e x)⟩⟩
end
variable{p d n s d' s':qF}[Qp p]{a:(qB p)ˣ}{G H:Type*}[qN G][qN H]{g:qJ G}{h:qJ H}
lemma P16[qI G](R:Top.Bu p g {a}):∃t:qF,zS (A3 (action (λ_:qP t=>a)) R.DB):=by
 let w:Unit->(qB p)ˣ:=λ_=>a;let s:=Top.e p R.DB a;let m:Unit->qF:=λ_=>s;let c:vN w:=λ_ _ _=>Subsingleton.elim _ _
 let b:∀x,x∈({a}:qH _)↔x∈zJ w:=by intro x;simp[w,ZT]
 let u:=Qj a s;exact⟨s,⟨u.trans (Pc R c b).symm⟩⟩
lemma Nn(p d s:qF)[Qp p]:qD (qP (p^d)×A4.BV p (qP s))=p^(d+s):=by simp[zF]
end FO
end
section
namespace BY
open AI AA A5
variable{p:qF}[Qp p]
section
variable{G H L:Type*}[qN G][qN H][qN L]{g:qJ G}{h:qJ H}{l:qJ L}{ι ι':Type*}{w:ι->(qB p)ˣ}{w':ι'->(qB p)ˣ}{d:ι->qF}{d':ι'->qF}
lemma MC(u:Bf g w d l)(v:Bf h w' d' l)(j:(⨆i,Top.C p l (w i))= ⨆i,Top.C p l (w' i)):zS (A3 g h):=by
 obtain⟨S,y,_,o⟩:=u;obtain⟨T,t,_,q⟩:=v;let k:=y.trans (j.trans t.symm);obtain⟨e,_⟩:=Qt S.rightHom_surjective T.rightHom_surjective k o q;exact⟨e⟩
lemma MV[qI L][qK ι](j:vN w){t:ι->qF}(u:Bf g w d l)(v:Bf h w t l):d=t:=by
 obtain⟨S,q,o,_⟩:=u;obtain⟨T,y,hb,_⟩:=v;let k:S.inl.range=T.inl.range:=by rw[S.range_inl_eq_ker_rightHom,T.range_inl_eq_ker_rightHom,q,y]
 let⟨e,eq⟩:=Qy S.inl_injective T.inl_injective k;let a:=A4.action (AD w d);let b:=A4.action (AD w t)
 let comm(x):e (a x)=b (e x):=by apply T.inl_injective;rw[eq];exact(o x.toAdd).symm.trans ((qC l (eq x).symm).trans (hb (e x).toAdd))
 funext i;let H:=ES p a b e comm (w i);unfold AC a b A4.action at H;rw[Al.DN w j,Al.DN w j] at H;exact xW H
end
variable{κ:Type}{r n B:qF}{m m':κ->qF}{A A':Base κ p B}
lemma D21(j:A.A1=A'.A1)(c:A.unit=A'.unit)(e:A3 A.g A'.g):A=A':=by
 have a:A.n=A'.n:=by
  apply wW;apply kE (qU:p.Prime).one_lt;exact(zK _).symm.trans
   ((zG e.1.toEquiv).trans (zK _))
 cases A with
 |mk b k o l u=>
  cases A' with
  |mk w v q y t=>
   dsimp at a j c;subst v y t;let X:Base κ p B:=⟨b,k,o,l,u⟩;have id:Bx X.g o.out:=⟨cE X.Ah,λ_=>rfl⟩;have d:o=q:=H8 id e;subst q;rfl
variable[qK κ]
set_option maxHeartbeats 600000 in
lemma Base.SS(j:A.Am)(k:A'.Am) (b:A.A1=A'.A1)(e:A3 (A.AO m) (A'.AO m')):A=A':=by
 let c:A.unit=A'.unit:=j.1 (j.2.1.trans (by rw[b,k.2.1]))
 let hr{U T:Base κ p B}(h:U.Am)(d:U.A1=T.A1)(n:κ->qF):
   A4.DJ U.g (A4.action (AD T.A1 n)):=by rw[←d];exact A4.H1 (λi=>h.2.2.2 i.1)
 let v:=FO.Nu (hr (T:=A') j b (A'.Bc m')) (hr (T:=A) k b.symm (A.Bc m)) e;exact D21 b c (Classical.choice v)
omit [qK κ] in
lemma W18{L:Type*}[qN L](l:qJ L)(j:A.A1=A'.A1):(⨆i,Top.C p l (A.Ax i))= ⨆i,Top.C p l (A'.Ax i):=by unfold Base.Ax Base.Out Base.C4;rw[j]
lemma T11{x y:CZ κ p r B}{o:A6 n p} (k:x∈DO p r B m) (g:y∈DO p r B m) (i:x.1.A1=y.1.A1) (s:o∈x.1.fiber n m (c x)) (t:o∈y.1.fiber n m (c y)):x=y:=by
 let _:qN (qP (p^n)):=o.out.1.2;let l:=AG o.out
 have u:Bf (x.1.AO m) x.1.Ax (c x) l:=
  (Ct o).mp s
 have v:Bf (y.1.AO m) y.1.Ax (c y) l:=
  (Ct o).mp t
 obtain⟨e⟩:=MC u v (W18 l i);have f:=Base.SS (Eb.mp k).1 (Eb.mp g).1 i e
 rcases x with ⟨A,d⟩
 rcases y with ⟨a,b⟩
 change A=a at f;subst a
 have w:d=b:=funext λj=>
  wW (zB (MV uT u v) j)
 subst b;rfl
end BY
end
namespace Top.FM
open Subgroup
open scoped commutatorElement
variable{G L:Type*}[qN G][qN L][qI G]{p:qF}[Qp p]
variable(g:qJ G){π:L→*G}{n r:qF}
lemma R14(j:2<p)(N:qA G)(k:N.map g.toMonoidHom=N)(d:∀x y:G,⁅x,y⁆∈N)(e:∀x:G,x^p∈N):(FT g j N d e).map g.toMonoidHom=FT g j N d e:=by
 apply eq_of_le_of_card_ge _ (card_map_of_injective (f:=g.toMonoidHom) g.injective).ge;rintro _ ⟨x,a,rfl⟩;change g x∈FT g j N d e;refine⟨bZ.mpr ?_,by rw[←zD,a.2.1,jE],?_⟩
 ·intro y o;change y∈N at o;rw[←k] at o;obtain⟨z,c,rfl⟩:=o;change g z*g x=g x*g z;rw[←qT,←qT,bZ.mp a.1 z c]
 ·let h:(g^(p-1)) (g x)=g ((g^(p-1)) x):=
   qC (λb:qJ G=>b x) ((Commute.refl g).pow_left (p-1)).eq;rw[h,a.2.2]
omit [qI G] in
lemma KA(p:qF)(u:qJ L)(T:qA L):⁅T,T⁆≤D p u:=by apply jF.mpr;intro x _ y _;apply(CY p u).mpr;intro a;simpa[fV,qS,fF] using FG p u a x y
lemma Nf(j:qD G=p^n)(k:2<p)(u:qJ L)(c:vA π)(d:∀x,π (u x)=g (π x))(s Ω:qH (qB p)ˣ)(hom:∀a∈s,∀b∈s,a*b∈Ω)(e:π.ker= ⨆a∈Ω,C p u a)(N:qA G)[N.Normal] (o:qD N=p^r)(i:N.map g.toMonoidHom=N)(t:∀x,(∀a∈s,x∈K p g a)->x∈N)(R:Bu p g s):qD R.core<=p^(r+2*r*(r+1)^2):=by
 let⟨V,hi,hv⟩:∃V:qA G,V.index<=p^(2*r*(r+1)^2)∧
    ∀x∈V,x∈center G∧x^p=1∧(g^(p-1)) x=x:=by
  let w:D p g<=N:=λx F=>t x λa _=>Cm p g a F;let hw(x:G):x^p∈N:=t _ λa _=>L4 p g a x;let U(x y:G):⁅x,y⁆∈N:=w
   (KA p g ⊤ (uP (mem_top x) (mem_top y)))
  let hf(x:G):(g^(p-1)) x*x⁻¹∈N:=by apply w;apply(yF _).mp;change kM (D p g) ((g^(p-1)) x*x⁻¹)=1;rw[qT,jN,SH,xD]
  let A:π.ker<=Z p (cE L) 1:=by
   let _:qR (1<p):=⟨(qU:p.Prime).one_lt⟩;rw[e];refine iSup_le λa=>iSup_le λ_=> ?_;intro x F;let B:=(Aa p u a).mp (CS p u a F);exact⟨B.1,B.2.1,by simp[ZMod.val_one]⟩
  let E:π.ker<=center L:=λ_ F=>(A F).1;apply RA g j k N o U hw hf c E;let S:=FT g k N U hw;let T:=S.comap π;let v:=(g.subgroupMap S).trans (uX (R14 g k N i U hw));let M:=N.comap S.subtype
 
  let hM(x:S)(F:∀a∈s,x∈K p v a):x∈M:=by apply t x.val;exact λa O=>Cy p a (g:=v) (g':=g) (f:=S.subtype) (λ_=>rfl) ⟨x,F a O,rfl⟩
  let H:M<=center S:=by intro x F;apply fA.mpr;exact λy=>qV (bZ.mp y.2.1 x.val F).symm
  let q(x y:S):⁅x,y⁆∈M:=by rw[show M=N.comap S.subtype from rfl,mem_comap,fE];exact U _ _
  let l(x:S):x^p=1:=qV x.2.2.1;let W:= ⨆a∈Ω,Z p v a
  let J:⁅T,T⁆≤(W.map S.subtype).comap π:=by apply jF.mpr;intro x F y hy;let X:S:=⟨π x,F⟩;let Y:S:=⟨π y,hy⟩;rw[mem_comap,fE];exact⟨⁅X,Y⁆,V13 v s Ω M hM H q l hom X Y,fE S.subtype X Y⟩
 
  let he'(m:qF)(x:L):π ((u^m) x)=(g^m) (π x):=by
   induction m with
   |zero=>rw[kP,kP];rfl
   |succ m ih=>
    rw[xG,xG g];change π (u ((u^m) x))=g ((g^m) (π x));rw[d,ih]
  let ht(x:L)(F:x∈T):π ((u^(p-1)) x)=π x:=
   (he' _ _).trans ((show π x∈S from F).2.2)
  let hk'(a:(qB p)ˣ)(O:a∈Ω):C p u a≤π.ker:=by rw[e];exact le_iSup₂_of_le a O jT
  change ∀z∈⁅T,T⁆,z∈center L->π z=1;exact λz B hz'=>Y18 g u d S v (λ_=>rfl) Ω hk' hz'
   (Rz k E (λ_ h=>(A h).2.1) S N U
    (λ_ h=>h.1) (λ_ h=>h.2.1) z B)
   (Ri E _ T ht z B) (KA p u T B) (J B)
 let M:=N.comap R.core.subtype
 let P:V<=M.comap R.Cn:=by
  intro x F;let⟨B,hp',hf⟩:=hv x F;apply t (R.Cn x).val;exact λa O=>Cy p a (g:=R.BO) (g':=g) (f:=R.core.subtype)
   (λ_=>rfl) ⟨R.Cn x,R.ST a O B hp' hf,rfl⟩
 let Q:M.index<=p^(2*r*(r+1)^2):=by rw[←index_comap_of_surjective M R.MY];exact(index_antitone P).trans hi
 let U:qD M<=p^r:=by rw[←o,←card_map_of_injective (K:=M) R.core.subtype_injective];exact card_le_of_le (WX.mpr jT)
 rw[←M.card_mul_index,zF];exact jO U Q
end Top.FM
section
namespace BY
open AA AI AY A5 Module Finset
open scoped Classical
namespace GI
open Br CD
variable{p:qF}[Qp p]{G:Type}[qN G][qI G]{ι:Type}(g:qJ G)(w:ι->(qB p)ˣ)
abbrev F7(i:ι):qG (qB p) (AF p g (w i)):=⊤
def dims(i:ι):qF:=vZ (qB p) (AF p g (w i))
abbrev Au:=Az g w (F7 g w)
abbrev Dq:=CJ g w (F7 g w)
variable[qK ι]
lemma Bi(j:vN w):Bf (Dq g w) w (dims g w) g:=by
 have hy(i:ι):vZ (qB p) (F7 g w i)=dims g w i:=by rw[F7,dims,finrank_top]
 let Y:=F7 g w
 let S:GroupExtension (∀i,qE (Y i)) G (G⧸Au g w):=⟨CF g w Y,kM _,JY g w Y j,(Js g w Y).trans (cA _).symm,jV _⟩
 refine⟨Kn S (GC Y hy) (cE _),?_,KJ _ hy,λ_=>rfl⟩;change (kM (Au g w)).ker=_;rw[cA];refine qC iSup (funext λi=>jM (HS _) ?_);intro x hx
 exact⟨uU ⟨wH ⟨x,hx⟩,TY⟩,rfl⟩
lemma KP(j:vN w):qD (Au g w)=p^(∑i,dims g w i):=by simpa only[F7,dims,finrank_top] using HV g w (F7 g w) j
lemma X12{n:qF}(j:vN w) (b:qD G=p^n):∃k,qD (G⧸Au g w)=p^k ∧n=k+∑i,dims g w i:=by
 have d:=(qU:p.Prime)
 obtain⟨k,_,hk⟩:=(uY d).mp
  ((Au g w).card_quotient_dvd_card.trans b.dvd)
 have v:=(Au g w).card_eq_card_quotient_mul_card_subgroup;rw[b,hk,KP g w j,←zF] at v;exact⟨k,hk,kE d.one_lt v⟩
end GI
variable{p:qF}[Qp p]
lemma GZ{G Q H ι:Type}[qN G][qN Q][qN H]{g:qJ G}{q:qJ Q}{h:qJ H}{w:ι->(qB p)ˣ}{d:ι->qF}(j:Bf q w d g)(e:A3 h q):Bf h w d g:=by let⟨S,o,k,u⟩:=j;refine⟨Kn S (cE _) e.symm.1,(LK S.rightHom e.symm.1).trans o,k,λx=> ?_⟩;exact(qC e.symm.1 (u x)).trans (e.symm.2 _)
variable{κ:Type}[qK κ]{r n B:qF}
abbrev U19(l:κ->(qB p)ˣ):=zJ (λij:κ×κ=>l ij.1*l ij.2)
open GI
lemma M10(v:2 < p)(m d:κ->qF)(s:Dv r m<=B) (o:A6 (r+(∑i,d i)-1) p) (l:κ->(qB p)ˣ) (u:l∈BI.DX _ d p o):∃x:CZ κ p r B,x∈DO p r B d ∧x.1.A1=l∧o∈x.1.fiber (r+(∑i,d i)-1) d (c x):=by
 let n:=r+(∑i,d i)-1;let _:qN (qP (p^n)):=o.out.1.2;let g:=AG o.out;let w:U19 l->(qB p)ˣ:=jD;have y:vN w:=uT
 have z:n=r + ∑a,Top.e p g a:=by
  have E:=BI.Na u;rw[CB] at E;change (∑i,d i)= ∑a,AC p g a at E;simp[AC,bC] at E;unfold n;omega
 obtain⟨k,hk,htr⟩:=X12 g w y (zK _);let q:=Dq g w;have F:=Bi g w y;have E:=Top.Ez p q hk;let t:=k-∑a,Top.e p q a;have o':=Top.Fe p q hk;rw[funext F.e_eq] at z;have X:r+(∑a,Top.e p q a)=k+∑i,dims g w i:=z.symm.trans htr
 have G:BI.EG d (AC p q) l:=by
  have H:AC p g=AC p q:=funext λa=>by
   unfold AC;rw[F.e_eq a]
  rw[←H];exact BI.FI.mp u
 obtain⟨R⟩:=Top.Bu.KC p q (univ.image l)
 have J:qD R.core<=p^B:=by
  have N:t<=r:=by unfold t;omega
  refine xY (b:=p^(t+2*t*(t+1)^2)) ?_ ((kO (qU:p.Prime).one_lt).mpr ?_)
  swap
  ·refine xY ?_ s
   unfold Dv;apply xY _ (xR _ _);gcongr
  obtain⟨S,hker,_,H⟩:=F
  have hom:∀a∈univ.image l,∀b∈univ.image l,a*b∈univ.image w:=by
   intro a P b hb;obtain⟨i,_,rfl⟩:=bQ.mp P;obtain⟨j,_,rfl⟩:=bQ.mp hb;exact bQ.mpr ⟨⟨_,⟨(i,j),rfl⟩⟩,bI _,rfl⟩
  have ker:S.rightHom.ker= ⨆a∈univ.image w,Top.C p g a:=by
   rw[hker];apply jM
   ·exact iSup_le λi=>le_iSup₂_of_le (w i) (mem_image_of_mem _ (bI i)) jT
   ·refine iSup₂_le λa P=> ?_
    obtain⟨i,_,rfl⟩:=bQ.mp P;exact le_iSup (λj=>Top.C p g (w j)) i
  have hcover(x) (O:∀a∈univ.image l,x∈Top.K p q a):x∈Top.D p q:=by
   apply(Top.CY p q).mpr;intro a
   by_cases P:a∈zJ l
   ·exact O a (by simpa using P)
   have Q:=Nat.eq_zero_of_add_eq_zero_right (G.2.2 a P)
   have E:Top.K p q a= ⊤ :=by
    apply Subgroup.index_eq_one.mp;rw[WA,Top.De,Q,kP]
   rw[E];exact vV x
  exact Top.FM.Nf q hk v g S.rightHom_surjective H
   (univ.image l) (univ.image w) hom ker (Top.D p q) E (Top.Cg p q) hcover R
 obtain⟨A,U,P,hd,⟨e⟩,hr⟩:=P0 q l d hk G R J;subst l
 have T:A.A25+(∑i,dims g w i)=r:=by
  rw[hr,E,xL (qU:p.Prime).one_lt];omega
 have hle(i:A.Out):dims g w i<=r:=
  (bS (f:=dims g w) (λ_ _=>uC _) (bI i)).trans
   ((Nat.le_add_left _ _).trans T.le)
 exact⟨⟨A,λi=>⟨dims g w i,uO (hle i)⟩⟩,
  Eb.mpr ⟨U,T,hd⟩,rfl,(Ct o).mpr (GZ F e)⟩
end BY
end
section
namespace GH
open Finset Filter Meas AA BY AI
open scoped Classical
lemma C12:U11:=by
 intro r B k d u;let prime:=Bn.mpr ⟨1,one_pos,0,λ_ _ j _=>j⟩;filter_upwards [prime,Ak (bX 2)] with p j q
 let _:Qp p:=⟨j⟩;refine(Se q d ?_).symm;intro o l w;let⟨x,c,a,b⟩:=M10 q mult d k o l w;refine⟨x,⟨c,a,b⟩,?_⟩;rintro y ⟨g,e,f⟩;exact T11 g c (e.trans a.symm) f b
end GH
end
namespace GH
open Finset Meas AA BY AI FS
lemma H20{p B:qF}[Qp p]{z:Item p}(j:DF z)(k:78<=B):∃A:Base I p B,A∈F5 p B mult∧A.A1=z.A1∧A.A25=z.r.1∧zS (Bx (A.AO mult) z.obj.out):=by
 let _:qN (qP (p^(z.r.1+33))):=z.obj.out.1.2;let g:=AG z.obj.out;let b:BI.EG mult (AC p g) z.A1:=j;let⟨R⟩:=Top.Bu.KC p g (univ.image z.A1)
 let⟨A,c,q,o,e,w⟩:=P0 (B:=B) g z.A1 mult (zK _) b R
  ((vD R.core.subtype R.core.subtype_injective).trans
   ((zK _).le.trans ((kO (qU:p.Prime).one_lt).mpr (by omega))))
 refine⟨A,Hm.mpr ⟨c,o⟩,q,?_,e⟩;rw[w,Top.Ez p g (zK _),C5.Lp _ b.1 b.2.1 b.2.2,
  yQ,xL (qU:p.Prime).one_lt]
end GH
section
namespace Top
open A4 AI
variable{G ι:Type*}[qN G](p:qF)[Qp p](g:qJ G)(a:ι->(qB p)ˣ)[qK ι]
def Q2[qI G](h:D p g=⊥)(j:∀b,qD {i// a i=b}=e p g b):A3 g (action a):=by
 classical
 let t:=Dh g (w:=id) Function.injective_id λx k=>
  Subgroup.mem_bot.mp (h▸(CY p g).mpr k);let f:=(kQ a).symm.trans
  (Equiv.sigmaCongrRight λb=>Fintype.equivFinOfCardEq ((jG).symm.trans (j b)));exact t.trans (reindex (b:=a) (b':=A5.AD id (e p g)) f (λ_=>rfl)).symm
def Qw[qI G](j:∀b,qD {i// a i=b}=e p g b):A3 (yT _ _ g (Cg p g)) (action a):=by
 refine Q2 p _ a ?_ (λb=>(j b).trans (PP b (Cg p g) jT));rw[←Gr p (f:=kM (D p g)) (g:=g) (jV _) (λ_=>rfl)];apply bot_unique;rintro _ ⟨x,c,rfl⟩;exact(yF _).mpr c
lemma R10: ∑b,qD {i// a i=b}=xH ι:=by rw[←uR,zG (kQ a),jG]
variable{p}{I:Type*}
lemma Mb(w:I->(qB p)ˣ)(k:vN w)(c:I->qF)(i:I):qD {u:Σ j,qP (c j) // w u.1=w i}=c i:=(zG (A5.PK k c i)).symm.trans (zK _)
lemma Rf(w:I->(qB p)ˣ)(k:vN w)(d:∀b,b∉zJ w->e p g b=0)(b:(qB p)ˣ):qD {u:Σ i,qP (e p g (w i)) // w u.1=b}=e p g b:=by
 by_cases c:b∈zJ w
 ·obtain⟨i,rfl⟩:=c;exact Mb w k (λj=>e p g (w j)) i
 ·have:IsEmpty {u:Σ i,qP (e p g (w i)) // w u.1=b}:=
   ⟨λu=>c ⟨u.1.1,u.2⟩⟩;rw[cF,d b c]
lemma Fq[qK I][qI G][zE I](k:2<p)(g:qJ G)(w:I->(qB p)ˣ)(c:vN w)(d:1∈zJ w)(v:∀b,b∉zJ w->e p g b=0)(a:(qB p)ˣ):vZ (qB p) (vG (A5.pull (qB p) (yT _ _ g (Cg p g))-(a:qB p)•uS))=A9.M w a (λi=>e p g (w i)+if w i=1 then 1 else 0):=by
 classical
 let J:=Σ i,qP (e p g (w i));let z:=λj:J=>w j.1;let o:∀b,qD {j// z j=b}=e p g b:=Rf g w c v;let f:=Qw p g z o;refine(A5.P4 (qB p) _ _ f.1 f.2 (a:qB p)).finrank_eq.symm.trans ?_;refine(A9.Jk k (yA (qB p) J) w c d
  Sigma.fst _ (Al.CI z) a).trans ?_
 exact qC (A9.M w a) (funext λi=>
  qC (· +if w i=1 then 1 else 0) (Al.DN w c (λi=>e p g (w i)) i))
end Top
end
namespace PC
section
open A5 Probe AY Br Module Cj
variable{p:qF}[Qp p]{G:Type}[qN G]{D:qA G}
variable[qI G]{g:qJ G}{a b:(qB p)ˣ}
lemma T13(c:Ai g a)(d:G)(j:d∈Top.Z p g b)(k:b≠a)(v:Top.e p g (b⁻¹*a)=0):d∈(Top.Z p c.lift b).map c.proj:=by
 let⟨h,t,y⟩:=(Top.Aa p g b).mp j;let w(x:G):zC d x:=(qQ.mp h x).symm;let o:=Hr c j
 let f(x:G):skew c d x=0:=by apply o.Df;let i:=Top.De p g (b⁻¹*a);rw[v,kP] at i;rw[←WA,Subgroup.index_eq_one] at i;rw[i];exact vV _
 let⟨u,hb,q⟩:=(HN c y k).exists;refine⟨u,(Top.Aa _ _ _).mpr ⟨qQ.mpr λx=> ?_,?_,q⟩,hb⟩
 ·exact(Jz c u x (by rw[hb];exact w _) (by rw[hb,f])).symm.eq
 ·let m:g 1=1^AL b:=by simp
  let n:(u^p).base=1:=(zD c.proj u p).trans (by change u.base^p=1;rw[hb,t])
  let r:c.lift (u^p)=(u^p)^AL b:=by rw[zD,q,←jY,←jY,zM]
  exact(HN c m k).unique ⟨n,r⟩ ⟨rfl,by simp⟩
lemma Y15 (j:(kM (Top.D p g)).ker<=vK G){ι:Type*}[qK ι](w:ι->(qB p)ˣ)(d:AI.A3 (BB (kM (Top.D p g)) (g:=g) (h:=yT _ _ g (Top.Cg p g)) (λ_=>rfl)) (A4.action w)) (k:vZ (qB p) (vG (pull (qB p) (yT _ _ g (Top.Cg p g)) - (a:qB p)•uS))=0) (b:0<Meas.Bg p g a):∃i,0<AA.AC p g ((w i)⁻¹*a):=by
 classical
 by_contra! u;let q:=kM (Top.D p g);let h:=yT _ _ g (Top.Cg p g);let H(x):q (g x)=h (q x):=rfl;let D:=d.symm
 let o:vQ (Ce q a H)=⊤ :=by
  apply top_unique;intro v _;obtain⟨c,rfl⟩:=EQ _ _ v;apply Jf q H D (jV _) j;intro i;let z:=D.1 (A4.Ag p i);let m:BB q H z=z^(w i:qB p).val:=by rw[show z=D.1 _ from rfl,←D.2,A4.Jc,zD]
  let k:z^p=1:=by unfold z;rw[←zD,A4.NO,jE]
  exact T13 c z.1 ((Top.Aa p g (w i)).mpr
   ⟨j z.2,qC jD k,qC jD m⟩)
   (λe=>by have:=u i;simp[AA.AC,e] at this)
   (Nat.eq_zero_of_le_zero ((xR _ _).trans (u i)))
 let n:=JR q H p a (jV _) j ((cA _).le.trans (Top.Cm _ _ _));rw[o,finrank_top,D8,CH] at n;unfold Meas.Bg at b;change vZ (qB p) (vG (pull (qB p) h-(a:qB p)•uS))=0 at k;omega
end
end PC
namespace A5
section
open Module
variable(p:qF)[Qp p]{G Q:Type*}[qN G][qN Q](π:G→*Q)
variable{g:G≃*G}{h:Q≃*Q}(comm:∀x,π (g x)=h (π x))
variable{ι:Type*}[qK ι]
set_option maxHeartbeats 550000 in
lemma F17[qI G][qI Q](o:vA π)(m:π.ker<=Top.D p g) (μ:ι->(qB p)ˣ) (s:vN μ) (c:ι->qF) {n:qF} (A:qD π.ker=p^n) (J:n≤∑i,c i) (O:∀i,c i≤vZ (qB p) (vG (pull (qB p) h-(μ i:qB p)•uS)) -
   vZ (qB p) (vG (pull (qB p) g-(μ i:qB p)•uS))):n=(∑i,c i)∧π.ker<=vK G∧zS (AI.A3 (BB π comm) (A4.action (AD μ c))):=by
 classical
 let k:=BB π comm;let T (a:(qB p)ˣ):=Ce π a comm;let r (a:(qB p)ˣ):=vZ (qB p) (vG (T a));choose f hi hf using λa=>Pd π comm p a o
 let hl(i:ι):c i<=r (μ i):=by
  let H:=(T (μ i)).finrank_range_add_finrank_ker;let R:=(vQ (T (μ i))).finrank_le
  rw[D8,CH,←Top.Jd (μ i) o comm
   (m.trans (Top.Cm _ _ _))] at H
  rw[D8,CH] at R;have:=O i;unfold r;omega
 let hu(a:(qB p)ˣ):r a<=Top.e p k a:=by
  let H:=vD _ (hi a);rw[jK (K:=qB p),jK (K:=qB p) (V:=↥(vG (AM (BB π comm) a))),vX,CH] at H;exact(kO (qU:p.Prime).one_lt).mp H
 let hle(b:(qB p)ˣ):qD {j// AD μ c j=b}<=r b:=by
  by_cases hb:b∈zJ μ
  ·obtain⟨i,rfl⟩:=hb
   change qD {u:Σ j,qP (c j) // μ u.1=μ i}<=_;rw[Top.Mb μ s c i];exact hl i
  ·have:IsEmpty {j// AD μ c j=b}:=⟨λj=>hb ⟨j.1.1,j.2⟩⟩
   rw[cF];exact uC _
 let le(b):qD {j// AD μ c j=b}<=Top.e p k b:=(hle b).trans (hu b)
 let P:(∑b,qD {j// AD μ c j=b})=∑i,c i:=by
  rw[Top.R10,Fintype.card_sigma];simp
 let eq:=jM (cY (λb _=>le b))
  ((Top.Fe p k A).trans (J.trans_eq P.symm))
 let S:=λb=>(Finset.sum_eq_sum_iff_of_le (λb _=>le b)).mp eq b (kV b);let U:=jM J ((P.symm.trans eq).le.trans (Top.Fe p k A))
 let W:Top.D p k=⊥ :=by rw[cL,Top.Ez p k A,←eq,P,U,Nat.sub_self,kP]
 refine⟨U,?_,⟨Top.Q2 p k _ W S⟩⟩
 ·intro d hd
  apply qQ.mpr;intro x;let u:π.ker:=⟨d,hd⟩
  let v:π.ker:=⟨x*d*x⁻¹,by rw[zO,qT,qT,jN,
   zO.mp hd,zT,xD]⟩
  let X:x*u.1=v.1*x:=(fW _ _).symm
  let e:u*v⁻¹∈Top.D p k:=by
   rw[Top.CY];intro a
   let Y:r a=Top.e p k a:=
    jM (hu a) ((S a).symm.le.trans (hle a))
   let Z:vA (f a):=by
    apply((Nat.bijective_iff_injective_and_card (f a)).mpr ⟨hi a,?_⟩).2;rw[jK (K:=qB p),jK (K:=qB p) (V:=↥(vG (AM (BB π comm) a))),CH]
    exact qC (qD (qB p)^·) Y
   apply(Top.Da p _ _).mpr;intro χ hχ;let⟨i,hi'⟩:=Z ((MB p k a).symm ⟨χ,hχ⟩);obtain⟨w,t,_,P,ht'⟩:=hf a i;rw[hi'] at ht'
   let H (z:π.ker):χ z=t.val z:=qC (λl:N (qB p) π.ker=>l.1 z) ht'
   let B (y z:G):t.val (y*z)-t.val y-t.val z=w.1.1.1 (π y) (π z):=
    qC (λl:AS g a=>l.1.1.1 y z) P
   let E:=B x u;let F:=B v x;rw[zO.mp u.2,w.1.1.2.2.1,X] at E;rw[zO.mp v.2,w.1.1.2.1] at F;rw[hχ.mul,hχ.inv,H,H]
   linear_combination F-E
  rw[W,Subgroup.mem_bot,gG] at e;exact X.trans (qC (λt:π.ker=>t.val*x) e.symm)
end
end A5
section
namespace BK
open Module A5 Incid AI
variable{p:qF}[Qp p](L:C9 (qB p))
lemma U16(k:2<p)(i:A7)(c:A9.M L.val (ω L i) Meas.mult=3):vA (fun o=>B5 (EO L i o)):=by
 refine((Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩).2
 ·intro o q h;let⟨e⟩:=(F9 _ _).mp h;let H:=(Pair.N5 e).2.1;refine yO λx=> ?_;let a:Q (p:=p):=uU (wS x (λ_=>0));let b:Q (p:=p):=uU (wS (λ_=>0) (λ_=>1));let F:=H a b;let G:=H b a;let r:=Pair.Aq e;change 1*o x=1*q x+(r (a*b)-r a-r b) at F;change 0*o 0=0*q 0+(r (b*a)-r b-r a) at G;rw[zM b a] at G;linear_combination F-G
 ·let h:=Probe.FY L i
  let d:Top.e p (α L) (ω L i)=0:=by rw[α,A9.Ed _ _ _ (Al.CI (Bp L))];exact Jj L _ h.noX.symm (λj=>(h.noY j).symm)
  rw[jK (K:=qB p),jK (K:=qB p) (V:=H (α L) (ω L i)),
   D8,CH,d,jB,Qg L k,c,
   xU,finrank_fintype_fun_eq_card,wB]
abbrev beta{d:A7->qF}(f:D9 d->Qx p)(i:A7):V3 (qB p)→ₗ[qB p] Af (qB p) (d i):=LinearMap.pi λj=>f ⟨i,j⟩
end BK
end
section
namespace BK
open Cj AA Incid
open scoped Classical
variable{p:qF}[Qp p](L:C9 (qB p))
variable{d:A7->qF}{G:Type*}[qN G](g:qJ G)
open A5 AI Module
set_option maxHeartbeats 800000 in
lemma SJ (q:A3 (yT _ _ g (Top.Cg p g)) (α L)) (rD:A3 (BB (kM (Top.D p g)) (g:=g)
   (h:=yT _ _ g (Top.Cg p g)) (λ_=>rfl))
   (A4.action (FF d L)))
  (k:(kM (Top.D p g)).ker<=vK G) (o:2<p)
  (m:∀i,A9.M L.val (ω L i) Meas.mult=3):
  ∃s:Bq (qB p) d,
   zS (A3 (BS L s) g):=by
 let D:=Top.D p g;let π:=kM D
 let T:GroupExtension π.ker G (G⧸D):=⟨π.ker.subtype,π,π.ker.subtype_injective,WB _,jV _⟩
 let S:=Kn T rD.1.symm q.1
 obtain⟨c,e,_,hi,hg⟩:=A5.P1 S (α L) (AJ (FF d L)) g
  (λu v=>(qQ.mp (k (rD.1.symm u).2) v).symm)
  (λu=>qC jD (rD.symm.2 (uU u)).symm)
  (λx=>q.2 (π x))
 choose f hf using λi:D9 d=>
  U16 L o i.1 (m i.1) (DA c i)
 have H:DA c=DA (rep L (beta f)):=(funext hf).symm;obtain⟨j⟩:=(M0 _ _).mp H;let A:A3 (rep L (beta f)).lift c.lift:=⟨j.1,j.2.2.2⟩
 let E:=A.trans (show A3 c.lift g from⟨e,hg⟩)
 have hc(z):E.val (central L (beta f) z)∈π.ker:=by
  change e (j.1 (central L (beta f) z))∈π.ker;rw[central,j.2.2.1,hi];exact(rD.1.symm _).2
 have hb(i:A7):vA (beta f i):=by
  classical
  intro v;change v∈vQ (beta f i)
  by_contra hn
  obtain⟨φ,hφ,hk⟩:=kS hn
  have n:Top.B8 p (diag L (beta f)) (ω L i) (λa=>φ (z a i)):=by
   constructor
   ·intro a b;rw[R3,vM,uJ,vM,show φ (beta f i (r a))=0 from hk (LinearMap.mem_range_self _ _),smul_zero,jB]
   ·intro a;rw[C25,uJ];rfl
  have h:=n.Df (Top.Cm _ _ _ (Top.GV p (f:=E.1.symm.toMonoidHom) E.symm.2
   ⟨_,(cA D).le (hc (jP i v)),E.1.symm_apply_apply _⟩))
  exact hφ (by simpa using h)
 exact⟨λi=>⟨beta f i,hb i⟩,⟨E⟩⟩
end BK
end
section
namespace BK
open Cj
open Meas (Item DF B9 Dc)
open Module
set_option maxHeartbeats 1500000 in
lemma MX(p:qF)[Qp p](hp:2 < p)(z:Item p)(ht:DF z)(E:Aw z.A1)(J:Meas.Af->qF)(hJ:z.r.1+(∑a,J a)=45)(hv:Dc (λa=>B9 p z a-(J a:qY))):J=0∧zS (C22 (qB p)):=by
 let _:=z.obj.out.1.2;let g:=AA.AG z.obj.out;let D:=Top.D p g;let f:=kM D;let h:=yT D D g (Top.Cg p g)
 let δ (i:A7):=dim i-J (Meas.DW i)
 have c:qD f.ker=p^z.r.1:=by
  unfold f D;rw[cA,Top.Ez p g (zK _),C5.Lp g ht.1 ht.2.1 ht.2.2,yQ]
 have AQ:(∑i,dim i)=45:=by simp[A7,dim,kW]
 have d:z.r.1≤∑i,δ i:=by
  have v:vN Meas.DW:=λi j e=>C5.MD z E
   (Meas.Ge z E (Meas.x,Meas.y i) (Meas.x,Meas.y j) e)
  have a:=Finset.sum_le_sum_of_subset (f:=J) (Finset.subset_univ (cS.image Meas.DW));rw[Finset.sum_image v.injOn] at a
  have b:=cY (s:=cS) (λi _=>
   show dim i≤δ i+J (Meas.DW i) from by unfold δ;omega)
  rw[AQ,kJ] at b;have h:=b.trans (Nat.add_le_add_left a _);omega
 obtain⟨b,hb,_⟩:=C5.Db z ht 1 (by simp[AA.AX,AA.KY,AA.AC])
 have qdim(a:(qB p)ˣ):vZ (qB p)
   (vG (A5.pull (qB p) h-(a:qB p)•uS))=A9.M z.A1 a Meas.mult:=
  (Top.Fq hp g z.A1 ht.1 ⟨b,hb⟩
   (λa ha=>(Nat.add_eq_zero_iff.mp (ht.2.2 a ha)).1) a).trans (qC (A9.M z.A1 a) (funext ht.2.1))
 obtain⟨o,hs,⟨n⟩⟩:=A5.F17 p f (g:=g) (h:=h) (λ_=>rfl)
  (jV D) (cA D).le _ (C5.MD z E) δ c d (by
   intro i;rw[qdim,C5.FY z E];have v:B9 p z (Meas.DW i)-(J (Meas.DW i):qY)+dim i=3:=hv.1 i;rw[Meas.DW,Meas.LD E] at v
   change Meas.Bg p g (z.A1 Meas.x*z.A1 (Meas.y i)) -
    (J (Meas.DW i):qY)+dim i=3 at v
   unfold Meas.Bg at v;unfold δ
   omega)
 have v:z.A1 base=1:=by
  let i:A7:=.inl 0;let u:Dk:=some i
  have t:0<B9 p z (Meas.cube i i):=by
   have h:B9 p z (Meas.cube i i)-(J (Meas.cube i i):qY)=1:=hv.2.1 i;omega
  rw[Meas.cube,Meas.LD E] at t
  obtain⟨k,c⟩:=PC.Y15 (g:=g) (a:=Lo z.A1 none u u) hs
   (λl:D9 δ=>z.A1 Meas.x*z.A1 (Meas.y l.1)) n
   ((qdim _).trans (C5.JH z E i i)) t
  obtain⟨w,hw,hw'⟩:=C5.Db z ht _ c.ne'
  have e:z.A1 (Meas.y k.1)*z.A1 w=z.A1 (pair u u)*z.A1 b:=by
   apply fN (a:=z.A1 Meas.x);rw[hb,zT,←qS,hw,zP];rfl
  have m:=qC Multiset.card ((E _ _ _ _).mp e);simp only [pair,Meas.y,Ad,Multiset.card_add,Multiset.card_singleton] at m
  exact(qC z.A1 (show base=b from qV
   (Multiset.card_eq_zero.mp (by omega:b.1.card=0)).symm)).trans hb
 let L:C9 (qB p):=⟨z.A1,E,v⟩
 let q:=Top.Qw p g (Bp L) (by
  intro b
  by_cases hb:b∈zJ z.A1
  ·obtain⟨i,rfl⟩:=hb
   exact xW ((LT L i).trans (ht.2.1 i).symm)
  ·exact xW ((Nl L _ hb).trans (ht.2.2 _ hb).symm))
 obtain⟨s,⟨e⟩⟩:=SJ L g q n hs hp (C5.FY z E)
 have A:δ=dim:=by
  funext i;have B:B9 p z (Meas.cube i i)-(J (Meas.cube i i):qY)=dim i:=hv.2.1 i;rw[L6 (z:=z) (s:=s) (h:=⟨E,v⟩) e hp,inf_idem,(Cd (s i)).2] at B
  change (δ i:qY)-(J (Meas.cube i i):qY)=dim i at B
  exact jM (xS _ _) (by omega)
 rw[A,AQ] at o
 have F:J=0:=by
  funext j;have a:=Finset.single_le_sum (f:=J) (λ_ _=>uC _) (kV j);change J j=0;omega
 refine⟨F,?_⟩;subst J;simp only [WQ,uI,ZK] at hv
 revert s;rw[A];intro s e
 exact⟨⟨s,(Pu (z:=z) (h:=⟨E,v⟩) e hp).mp hv⟩⟩
end BK
end
section

-- The support of the marked mass detects whether 2 is a cube.
namespace Support
open A5 CM AI Module
local instance {X Y:Type}[qN X][qN Y][qI X][qI Y]:qI (X→*Y):=Finite.of_injective _ DFunLike.coe_injective
variable{p n:qF}[Qp p]{G:Type}[qN G][qI G]
abbrev J0(p n:qF)(G:Type)[qN G]:=
 Σ o:CK (qP (p^(n+1))),
  let _:=o.out.1.2
  (qE (qB p)→* qP (p^(n+1)))×(qP (p^(n+1))→* G)
variable{g:qJ G}{a:(qB p)ˣ}
def QP(d:J0 p n G)(u:H g a):Prop:=
 let _:=d.1.out.1.2
 ∃(c:Ai g a) (e:Bx c.lift d.1.out),
  B5 c=u∧(∀x,e.1 (c.incl x)=d.2.1 x)∧(∀t,d.2.2 (e.1 t)=t.base)
lemma A20(j:qD G=p^n):qD (H g a)<=qD (J0 p n G):=by
 let ex(u:H g a):∃d:J0 p n G,QP d u:=by
  obtain⟨c,rfl⟩:=EQ _ _ u
  let⟨o,⟨e⟩⟩:=FD c.lift (N:=p^(n+1)) (by rw[c.Km,j,vX,vI])
  let _:=o.out.1.2;let _:Mul (qP (p^(n+1))):=o.out.1.2.toMul
  refine⟨⟨o,e.1.toMonoidHom.comp c.incl,c.proj.comp e.1.symm.toMonoidHom⟩,
   c,e,rfl,λ_=>rfl,λt=> ?_⟩
  change c.proj (e.1.symm (e.1 t))=_;rw[e.1.symm_apply_apply];rfl
 choose d y using ex;apply vD d;intro u v m;let k:QP (d v) u:=m ▸ y u;let _:=(d v).1.out.1.2;let _:Mul (qP (p^(n+1))):=(d v).1.out.1.2.toMul
 let⟨c,e,r,h,q⟩:=k;let⟨b,f,hb,s,w⟩:=y v;rw[←r,←hb,ZT];apply(F9 _ _).mpr;refine⟨(e.trans f.symm).val,?_,?_,(e.trans f.symm).2⟩
 ·intro t
  change (f.1.symm (e.1 t)).base=t.base;rw[←w,f.1.apply_symm_apply,q]
 ·intro x
  change f.1.symm (e.1 (c.incl x))=_;apply f.1.injective;rw[f.1.apply_symm_apply,h,s]
def degree(n:qF):=(n+1)^3+(n+1)*(n+1)+((n+1)+n*(n+1))
lemma KQ:Monotone degree:=by intro m n h;unfold degree;gcongr
lemma KB(j:qD G=p^n)(g:qJ G)(a:(qB p)ˣ):Meas.Bg p g a∈Set.Icc (0:qY) (degree n):=by
 let k:qD (qP (p^(n+1)))=p^(n+1):=zK _
 let c:qD (qE (qB p))=p^1:=by simp
 let _:qK (CK (qP (p^(n+1)))):=zU _
 let h:qD (H g a)<=p^degree n:=by
  apply(A20 (g:=g) (a:=a) j).trans;unfold J0 degree;rw[uR];refine xY (b:=∑_:CK (qP (p^(n+1))),p^((n+1)+n*(n+1))) ?_ ?_
  ·apply cY
   intro o _;let _:=o.out.1.2;rw[jS];apply(jO (Denom.Nv c) (Denom.Nv k)).trans;rw[k,j,ZW,←jY,←zF]
  ·rw[wX,fO,kH,←jG,zF p (_+_*_)]
   exact kU _ (Denom.N8 k)
 rw[jK (K:=qB p),vX,D8] at h
 exact⟨jZ _,Int.ofNat_le.mpr ((xR _ _).trans
  ((kO (qU:p.Prime).one_lt).mp h))⟩
end Support
namespace Meas
open Support
lemma B18{p:qF}[Qp p](z:Item p)(i:Af):B9 p z i∈Set.Icc (0:qY) (degree 78):=by
 unfold B9;rw[dif_pos (qU:p.Prime)];let _:=z.obj.out.1.2;let a:z.r.1+33<=78:=by omega
 exact Set.Icc_subset_Icc jT (Int.ofNat_le.mpr (KQ a))
  (KB (zK _) _ _)
end Meas
end

-- Estimate the effect of omitting groups from the count.
namespace Tail
def peak(n:qL):qL:=2*n^3/27
def AP(d:qL):qL:=d*(d-1)/2
def CQ(n d w δ:qL):Prop:=n<=2*d∧ |2*w-d| ≤d/500000∧δ<=d/1000000
structure Size(n d w δ:qL):Prop where
 d0:0<=d
 w0:0<=w
 δ0:0≤δ
 AQ:d+w+δ=n
namespace Size
variable{n d w δ:qL}(h:Size n d w δ)
include h
lemma Bj:0<=n:=by linarith[h.d0,h.w0,h.δ0,h.AQ]
lemma d_le:d<=n:=by linarith[h.w0,h.δ0,h.AQ]
lemma w_le:w<=n:=by linarith[h.d0,h.δ0,h.AQ]
lemma QC:w*d^2/2+2*δ*n^2/27+(d-2*w)^2*(4*d+w)/54<=peak n:=by
 let j:=h.Bj;let k:=h.d0;let b:=h.w0;let c:=h.δ0;let a:0≤δ*(d+w)*(n+d+w):=by positivity
 unfold peak;linear_combination (2/27)*(n^2+n*(d+w)+(d+w)^2)*h.AQ+(2/27)*a
lemma Kx:w*d^2/2+2*δ*n^2/27<=peak n:=by
 let j:=h.d0;let k:=h.w0;let a:0<=(d-2*w)^2*(4*d+w)/54:=by positivity
 linarith only [h.QC,a]
lemma P8:w*AP d+2*δ*n^2/27<=peak n:=by unfold AP;linarith only [h.Kx,zL h.w0 h.d0]
omit h in
lemma LN(hb:CQ n d w δ):499*d/1000<=w∧w<=501*d/1000:=by
 let⟨a,b⟩:=abs_le.mp hb.2.1;constructor<;>linarith only [a,b]
end Size
lemma Size.R21{n d w δ:qL}(h:Size n d w δ)(j:¬CQ n d w δ):w*d^2/2+n^3/100000000000000<=peak n:=by
 let k:=h.Bj;let b:=ZV k 3;by_cases c:n/10000000≤δ
 ·linarith only [h.Kx,qO c (fD n),b]
 let g:n/1000000≤ |2*w-d| :=by
  by_contra! o;let⟨e,q⟩:=abs_lt.mp o;apply j;exact⟨by linarith[h.AQ],by linarith[h.AQ],by linarith[h.AQ]⟩
 let v:=fR (fM (by positivity) g 2)
  (show 9*n/10<=4*d+w by linarith[h.AQ,h.d0]) (by positivity) (fD _)
 rw[sq_abs] at v;linarith only [h.QC,zL h.δ0 (fD n),v,b]
def L8(d w s b:qL):qL:=(w-s)*AP d+s*(AP w-AP b) - (w-b)*(s^2/4)
def AU(A H:qL):qL:=1000*(A+H+10)
def DV(A H:qL):qL:=A+3*AU A H+H+12
def C8(A H:qL):qL:=20*DV A H
def AR(A H:qL):qL:=2*C8 A H+AU A H+64*DV A H
def EA(A H:qL):qL:=1000000000000000*(A+H+20)
structure EM(A H n:qL):Prop where
 A0:0<=A
 H0:0<=H
 large:EA A H<=n
namespace EM
variable{A H n:qL}(h:EM A H n)
include h
lemma one:1<=n:=by let a:=h.large;unfold EA at a;linarith only [a,h.A0,h.H0]
lemma gap:(A+H+20)*n^2<=n^3/1000000000000000:=by let a:=qO h.large (fD n);unfold EA at a;linarith only [a]
lemma PV:0<DV A H:=by unfold DV AU;linarith only [h.A0,h.H0]
lemma Hb{d w δ c:qL}(sc:Size n d w δ) (hb:CQ n d w δ) (j:n-d-AU A H<=c):n/5<=c∧n/2 < d-2*C8 A H∧4<=n:=by
 have a:=h.large;unfold EA at a;unfold C8 DV AU;unfold AU at j
 obtain⟨b,c⟩:=Size.LN hb
 refine⟨?_,?_,?_⟩ <;>linarith only [a,b,c,j,sc.AQ,sc.δ0,hb.2.2,h.A0,h.H0]
end EM
def Ba(A H n E:qL):Prop:=EM A H n->E+(A+1)*n^2<=peak n
namespace Ba
variable{A H n E d w δ s b u d₀ x t k:qL}
lemma QT(cost:E<=H*n^2):Ba A H n E:=by intro h;unfold peak;linarith only [cost,h.gap,ZV (zero_le_one.trans h.one) 3,fD n]
lemma sims(sc:Size n d w δ)(j:¬CQ n d w δ∨d<=200*s)(k:0<=s)(c:s<=d)(hb:0<=b)(g:b<=w)(e:s<=b)(cost:E<=L8 d w s b+n^3/100000000000000000+H*n^2):Ba A H n E:=by
 intro h;let v:=zL (fY.mpr (e.trans g)) sc.d0;let o:=zL k (fY.mpr g);unfold L8 AP at cost;rcases le_total w d with q|q
 ·let i:=zL k (fY.mpr (fM sc.w0 q 2));let m:=zL k (fD b);let r:=zL (fY.mpr g) (fD s)
  let t:w*d^2/2-s*b^2/2+n^3/100000000000000<=peak n:=by
   by_cases u:CQ n d w δ
   ·let x:=fM sc.Bj
     (show n<=400*s by linarith only [u.1,j.resolve_left (not_not.mpr u)]) 3
    linarith only [sc.Kx,zL sc.δ0 (fD n),x,
     jU (fM k e 2) k,ZV k 3]
   linarith only [sc.R21 u,m]
  linarith only [t,i,r,fD n,h.gap,v,o,cost,ZV sc.Bj 3]
 ·let y:=d-s;let z:=w-d;let B:0<=y:=fY.mpr c;let D:0<=z:=fY.mpr q
  let i:0<=(3*z-5*s)^2*(21*z+52*s)/27+(212*s^3+63*s^2*z)/27+
    12*y*(s-z)^2+36*s^2*y+24*s*y^2+8*y^3+36*y^2*z+30*y*z^2:=by positivity
  unfold y z at i;let r:=zL (show 0<=s*(2*b+s) by positivity) (fY.mpr e)
  let F:=fM (add_nonneg sc.d0 sc.w0)
   (show d+w<=n by linarith only [sc.AQ,sc.δ0]) 3
  let t:=h.gap;unfold peak;linarith only [i,r,F,fD n,t,v,o,cost,ZV sc.Bj 3]
lemma H23{t' m:qL}(sc:Size n d w δ)(hb:CQ n d w δ) (j:0<=u) (k:u<=w) (g:0<=m) (e:3*m<=2*u) (v:2*u<=3*m+3) (o:d-δ<=d₀) (i:0<=t') (r:100*t'<=d) (s:AU A H<=u+δ)
  (cost:E<=w*AP d+w*u^2/2+t'*w*u+d*t'*u+t'^2*u - m*AP (d₀-m)+H*n^2):Ba A H n E:=by
 intro h;have b:=sc.d0;have c:=(Size.LN hb).2
 have t:665*d/1000<=d₀-m:=by linarith only [o,hb.2.2,e,k,c,b]
 have x:0<=d₀-m+665*d/1000-1:=by
  have y:=h.large;unfold EA at y;linarith only [y,h.A0,h.H0,hb.1,t]
 have loss:665^2*d^2*u/3000000-n^2<=m*AP (d₀-m):=by
  have z:d*m<=n^2:=by
   rw[sq]
   exact fR sc.d_le (by linarith only [e,k,sc.w_le,sc.Bj]) g sc.Bj
  unfold AP
  linarith only [zL g (zL (fY.mpr t) x),
   qO v (fD d),
   fM b sc.d_le 2,z,fD n]
 unfold AU at s
 linarith only [cost,sc.P8,loss,
  qO (fM sc.Bj hb.1 2) j,
  qO s (fD n),
  zL sc.δ0 (fD n),zL (fD d) j,fD n,
  qO c (fD u),
  qO c (show 0<=t'*u by positivity),
  qO (k.trans c) (show 0<=d*u by positivity),
  qO r (show 0<=d*u by positivity),
  qO r (show 0<=t'*u by positivity)]
end Ba
def cap(A n:qF):qY:= ⌊peak (n:qL)-(A:qL)*n^2⌋
lemma W11{ι α:Type*}{A H n p:qF}(j:2<=p)
  (k:EA A H<=(n:qL)) (s:qH α) (I:qH ι)
  (family:ι->qH α) (b:I.card<=p^(n^2))
  (cover: ∀x∈s,∃i∈I,x∈family i)
  (c: ∀i∈I,∃E:qF,Ba A H n E∧(family i).card<=p^E):
  (s.card:qL)<=(p:qL)^cap A n:=by
 classical
 have d:s⊆I.biUnion family:=λx hx=>Finset.mem_biUnion.mpr (cover x hx)
 have g:s.card≤ ∑i∈I,(family i).card:=
  (Finset.card_le_card d).trans Finset.card_biUnion_le
 rcases I.eq_empty_or_nonempty with h|h
 ·simp[h] at g;rw[g,Finset.card_empty,uI];positivity
 obtain⟨i,hi,o⟩:=I.exists_max_image (λi=>(family i).card) h
 obtain⟨E,hr,he⟩:=c i hi
 have a:=g.trans (Finset.sum_le_card_nsmul I _ _ o)
 rw[fP] at a;have l:=a.trans (jO b he)
 rw[←zF] at l
 refine xY ?_ (fZ (AV.Cz j).le (show ((n^2+E:qF):qY)<=cap A n from ?_))
 ·rw[fG];exact_mod_cast l
 apply Int.le_floor.mpr;push_cast;linarith only [hr ⟨by positivity,by positivity,k⟩]
def AT:qF:=1000000000000000000000000000000000000000000
def FW(n d v:qL):qL:=(n-d)*AP v+(n-d)^2+d*v*(n-d)+d*(n-d)+v*AP d+n^2+n^2
namespace Ba
variable{A n E d w δ u d₀ x t k s b:qL}
lemma PW{c:qL}(j:EM A AT n)(h:Size n d w δ)(hb:CQ n d w δ)(k:n-d-AU A AT<=c)(b:c<=n-d):FW n d (n-d-c)+c*AP d<=(3*AU A AT+AT)*n^2+peak n:=by
 let g:=fY.mpr b;let e:=fY.mpr h.d_le;let v:=(show Size n d (n-d) 0 from⟨h.d0,e,jT,by ring⟩).P8
 let o:0<=c:=by linarith only [(j.Hb h hb k).1,j.one]
 let i:(n-d-c)/2+3<=3*AU A AT+AT:=by unfold AU AT at k ⊢;push_cast at k ⊢;linarith only [k,j.A0]
 unfold FW AP;unfold AP at v;linarith only [v,qO i (fD n),
  zL e (zL g o),zL g e,zL h.d0 h.Bj,
  zL g (fD d)]
lemma M14{c:qL}(j:EM A AT n)(h:Size n d w δ) (hb:CQ n d w δ) (k:n-d-AU A AT<=c) (b:c<=n-d) (cost:E<=FW n d (n-d-c) +c*(AP d-C8 A AT*(d-2*C8 A AT))):Ba A AT n E:=by
 intro _;have g:=PW j h hb k b;obtain⟨e,hd,hn⟩:=j.Hb h hb k
 have H:=fR e (show n/4<=d-2*C8 A AT by linarith) (by linarith) (by linarith)
 have K:=qO H j.PV.le;unfold C8 at cost K;unfold DV at cost K;linarith only [K,cost,g,fD n]
lemma E19{c e r l:qL}(j:EM A AT n)(h:Size n d w δ) (hb:CQ n d w δ) (k:n-d-AU A AT<=c) (b:c<=n-d) (g:d-2*C8 A AT<=e) (v:0<=l) (o:r<=2*C8 A AT+AU A AT+l) (i:e<=n/2∨AR A AT < r)
  (cost:E<=FW n d (n-d-c)+c*AP d-l*AP e):Ba A AT n E:=by
 intro _;have m:=PW j h hb k b;obtain⟨_,hd,hn⟩:=j.Hb h hb k
 have s:64*DV A AT<=l:=by
  unfold AR at i
  rcases i with h' | h' <;> linarith
 have H:=fR (hd.le.trans g) (show n/4<=e-1 by linarith) (by linarith) (by linarith)
 have K:=fR s (show n^2/64<=AP e by unfold AP;linarith only [H,fD n]) (by positivity) v
 unfold DV at K;linarith only [K,cost,m,fD n]
end Ba
def bound(A:qF):qF:=
 let R:=1000*(A+AT+10)
 104*(A+3*R+AT+12)+R
def Et(A:qF):qF:=1000000000000000*(A+AT+20)
lemma V16(A:qF):(bound A:qL)=AR A AT:=by
 unfold bound AR C8 DV AU;push_cast;ring
lemma K14(A:qF):(Et A:qL)=EA A AT:=by unfold Et EA;push_cast;rfl
lemma H5{A n:qF}(j:Et A<=n):EM A AT n:=by
 refine⟨by positivity,by positivity,?_⟩
 rw[←K14];exact_mod_cast j
end Tail
section
namespace PH
open Filter Finset J1 AV
variable{S:Ff}{W:EV}{b:qF->qF->qL}
lemma C14{A R:qF}(b:2*R+5<=9*A)(a:qF)(c d:qY):∀ᶠ m:qF in atTop,Tail.cap A (R+3*m+a)+c*((R:qY)+3*m+a+1)<=Shift.H a m-d*m:=by
 let u:qL:=R+(a:qL);let e:qL:=2*u^3/27-A*u^2+c*(u+1)+(a:qL)^2;let f:qL:=2*u^2/3-6*A*u+3*c-(Shift.B a:qL)+4*a+d;let j:∀ᶠ m:qF in atTop,f+ |e| ≤(m:qL):=
  fS.eventually (bV _);filter_upwards [j,bV 1] with m q o
 let i:(1:qL)<=m:=by exact_mod_cast o
 let h:f*m+e<=(m:qL)^2:=by
  let k:=qO q (show(0:qL)<=m by positivity)
  let l:=jU i (abs_nonneg e);linarith only [k,l,le_abs_self e]
 let n:=qO
  (show 2*(R:qL)+5<=9*A by exact_mod_cast b) (fD (m:qL))
 let g:(Tail.cap A (R+3*m+a):qL)≤
   Tail.peak ((R+3*m+a:qF):qL)-A*((R+3*m+a:qF):qL)^2:=Int.floor_le _;unfold Tail.peak at g;dsimp only [f,e,u] at h;apply(Int.cast_le (R:=qL)).mp;unfold Shift.H;push_cast at g ⊢;linarith only [h,n,g]
end PH
end
section
namespace CT
open Filter AV Finset
structure BP where
 ids:qF->qF->qH qF
 rows:qF->qF->Row
 bound:qF->qF
namespace BP
variable(f:BP)
def Dw(js:qF):Prop:=∀K,∀ᶠ p in A8,(f.ids K p).card<=p^(f.bound K)∧(∀i∈f.ids K p,(f.rows p i).GD p (f.bound K) js)∧(∀R≤K,f.ids R p=(f.ids K p).filter (λi=>(f.rows p i).r<=R))
def F3:E3.Du where
 ids:=f.ids
 row:=λ_=>f.rows
 shapes:=λR=>QH (max (f.bound R) R)
def Fk(n p K m:qF):qL:=∑i∈f.ids K p,DT (f.rows p i) p m (n+1-m)
def AQ(n p K:qF):qL:=∑m∈range (n+2),f.Fk n p K m
variable{f}{js:qF}
lemma E21(h:f.Dw js):(f.F3).Ch js:=by
 intro R;refine⟨f.bound R,?_⟩
 filter_upwards [h R] with p hp
 refine⟨hp.1,?_⟩;intro i hi hρ;have c:=hp.2.1 i hi;have j:=TZ (f.bound R) R;have b:=le_max_right (f.bound R) R
 exact⟨c.integral,c.scalar_le,c.marks_le,L7 ((xR _ _).trans (hρ.trans b)) (c.t_le.trans j) (c.z_le.trans j) (c.h_le.trans j) (c.e_le.trans j) ((xS _ _).trans b)⟩
end BP
end CT
end
section
namespace Ar
open Filter Finset AA
def d (n p:qF)(o:A6 n p)(a:(qB p)ˣ):qF:=@Top.e (qP (p^n)) o.out.1.2 p (AG o.out) a
def Di(n p:qF)(o:A6 n p)(a:(qB p)ˣ):qF:=kB p (qD (@Top.C (qP (p^n)) o.out.1.2 p (AG o.out) (a^2)))
def AR(n p:qF)(o:A6 n p)(a:(qB p)ˣ):qF:=n-d n p o a-Di n p o a
def En(n p K:qF)(o:A6 n p):qH (qB p)ˣ:=(A1 p).filter λa=>AR n p o a<=K
def Cl(n p K:qF):qH (A6 n p):=(B6 n p).filter λo=>∀a∈A1 p,K<AR n p o a
def AQ(n p K:qF)(js:qF):qL:=∑o∈B6 n p,∑_a∈En n p K o,AB n p o*C3 n p o js

-- The bound still needed on the number of omitted groups.
def GK:Prop:=∀A:qF,∃L:qF,∀K≥L,∀ᶠ n:qF in atTop,∀ᶠ p in A8,((Cl n p K).card:qL)<=(p:qL)^Tail.cap A n
variable{n p K:qF}
lemma Sv[Qp p]{o:A6 n p}:o∈Cl n p K ↔∀a,K < AR n p o a:=by simp[Cl,CB,bI]
open BY.GI
lemma QZ[Qp p](o:A6 n p)(a:(qB p)ˣ):let _:=o.out.1.2
  Di n p o a=dims (AG o.out) (λ_:Unit=>a^2) ():=by
 let _:qN (qP (p^n)):=o.out.1.2;change kB p (qD (AY.AF p (AG o.out) (a^2)))=_;rw[jK (K:=qB p),vX,xL (qU:p.Prime).one_lt];rfl
lemma QL[Qp p](o:A6 n p)(a:(qB p)ˣ):∑b∈A1 p,d n p o b+Di n p o a<=n:=by
 let _:=o.out.1.2;let g:=AG o.out;let w:=λ_:Unit=>a^2;have m:vN w:=λ_ _ _=>Subsingleton.elim _ _
 obtain⟨k,hk,s⟩:=X12 g w m (zK _)
 rw[Fintype.sum_unique] at s;change n=k+dims g w () at s;rw[CB,QZ];change (∑b,Top.e p g b)+dims g w ()<=n
 rw[funext (Bi g w m).e_eq];have:=Top.Fe p (Dq g w) hk;omega
lemma C13[Qp p](o:A6 n p) (j:Support.degree (2*K)+4*K < n):(En n p K o).card<=1:=by
 apply card_le_one.mpr;intro a v b hb
 by_contra hab
 have c:({a,b}:qH (qB p)ˣ)⊆A1 p:=by
  rw[CB];exact subset_univ _
 have e:=kZ (sum_le_sum_of_subset_of_nonneg (f:=d n p o) c
  (λ_ _ _=>uC _)) (Di n p o b)
 rw[sum_pair hab] at e;have e:=e.trans (QL o b);have v:=(bB.mp v).2;have hb:=(bB.mp hb).2;unfold AR at v hb;let _:qN (qP (p^n)):=o.out.1.2;let g:=AG o.out
 let w:=λ_:Unit=>a^2;have m:vN w:=λ_ _ _=>Subsingleton.elim _ _;let _:qR (vN w):=⟨m⟩
 have r:Di n p o a=dims g w ():=QZ o a;obtain⟨k,hk,s⟩:=X12 g w m (zK _);rw[Fintype.sum_unique] at s;change n=k+dims g w () at s
 have t:k<=2*K:=by omega
 obtain⟨T,ht,y,ho⟩:=Bi g w m
 obtain⟨x,_⟩:=CD.QE T ht
  (iSup_le λi=>(Top.CS p g (w i)).trans (Top.Ca p g (w i)))
  (iSup_le λi=>Top.Ew p g (w i)) y ho
 have u:=(x ()).2.fintype_card_le_finrank;rw[wB,A5.D8,A5.CH] at u;have y:=Int.ofNat_le.mp (Support.KB hk (Dq g w) (w ())).2
 have z:=kN (y.trans (Support.KQ t))
  ((Top.e_le p (Dq g w) (w ()) hk).trans t)
 have hb:=u.trans z;omega
def degree(js:qF):=2*js+2*js
lemma Nb[Qp p](o:A6 n p)(js:qF):0<=AB n p o*C3 n p o js∧AB n p o*C3 n p o js<=(p:qL)^((degree js:qY)*((n:qY)+1)):=by
 let j:0<=C3 n p o js:=by unfold C3;positivity
 refine⟨zL (C18 n p o).le j,?_⟩
 let k:AB n p o<=1:=by
  apply div_le_self zero_le_one;exact_mod_cast (show 1<=qD (CM.D0 o.out o.out) from
   CM.H4 o.out)
 let b:=(qU:p.Prime).two_le;let q(a)(c:a∈A1 p):AX n p o a<=n+1:=
  (bS (λ_ _=>uC _) c).trans (Gy n p o);let d:(1:(qB p)ˣ)∈A1 p:=by simp[CB]
 let h:=AV.Nr b (AV.MO b (A1 p) 1 _ js
  (by have:=KS p;omega) q) (AX n p o 1)
 rw[AV.Mq _ _ _ _ _ d] at h;rw[←Int.natCast_succ,←Int.natCast_mul,fG];refine(mul_le_of_le_one_left j k).trans ((le_abs_self _).trans (h.trans ?_));apply gJ (by exact_mod_cast (qU:p.Prime).one_le)
 unfold degree;nlinarith[kU js (q 1 d)]
set_option maxHeartbeats 500000 in
lemma J15(n p K:qF)[Qp p](j:Support.degree (2*K)+4*K < n)(js:qF):|B0 n js p-AQ n p K js| ≤((Cl n p K).card:qL)*(p:qL)^((degree js:qY)*((n:qY)+1)):=by
 rw[M20,AQ,←bJ];refine(abs_sum_le_sum_abs _ _).trans ?_
 trans∑o∈Cl n p K,AB n p o*C3 n p o js
 ·rw[Cl,bF];refine bO λo _=> ?_
  have k:(∀a∈A1 p,K < AR n p o a)↔ En n p K o= ∅ :=by simp[En,eq_empty_iff_forall_notMem]
  by_cases H:En n p K o= ∅
  ·simp[k,H,abs_of_nonneg (Nb o js).1]
  have b:=(C13 o j).antisymm (card_pos.mpr (nonempty_iff_ne_empty.mpr H));simp[k,H,sum_const,b]
 simpa only [fP] using sum_le_card_nsmul (Cl n p K)
  (λo=>AB n p o*C3 n p o js) _ (λo _=>(Nb o js).2)
lemma bound(h:GK)(A:qF)(js:qF):∃L:qF,∀K≥L,∃c:qY,∀ᶠ n:qF in atTop,∀ᶠ p in A8,|B0 n js p-AQ n p K js| ≤(p:qL)^(Tail.cap A n+c*((n:qY)+1)):=by
 let⟨L,u⟩:=h A;refine⟨L,λK w=>⟨degree js,?_⟩⟩;filter_upwards [u K w,bX (Support.degree (2*K)+4*K)] with n v q
 let j:=
  Bn.mpr ⟨1,one_pos,0,λ_ _ j _=>j⟩;filter_upwards [v,j] with p o k
 let _:Qp p:=⟨k⟩;let b:(0:qL)<p:=by exact_mod_cast k.pos
 refine(J15 n p K q js).trans ?_;rw[fK b.ne'];exact qO o (by positivity)
lemma K9[Qp p](o:A6 n p)(a:(qB p)ˣ):d n p o a+Di n p o a+AR n p o a=n:=by
 let h:=(kZ (bS (f:=d n p o) (λ_ _=>uC _)
  (show a∈A1 p by simp[CB])) _).trans (QL o a)
 unfold AR;omega
end Ar
end
section
namespace FL
open Finset AA AY
variable{p n N:qF}[Qp p]
lemma RU{G:Type*}[qN G][qI G](g:qJ G)(b:(qB p)ˣ)(k:qD G=p^n):qD (qG (qB p) (AF p g b))<=p^(n*n):=by
  let C:=Top.C p g b;let f:qG (qB p) (AF p g b)->qA C:=λY=>
    { carrier:= {x|wH x∈Y}
      one_mem':=Y.zero_mem
      mul_mem':=λa o=>Y.add_mem a o
      inv_mem':=λa=>Y.neg_mem a }
  let j:vN f:=by intro Y W h;ext x;change x.toMul∈f Y↔x.toMul∈f W;rw[h]
  let⟨d,i⟩:=kA.mp ((kD k).to_subgroup C);let e:=C.card_le_card_group;rw[i,k] at e;let c:=(kO (qU:p.Prime).one_lt).mp e;exact(vD f j).trans ((Denom.MQ i).trans
    (vL (qU:p.Prime).pos (jO c c)))
abbrev AH(o:A6 n p)(a:(qB p)ˣ):=
 let _:qN (qP (p^n)):=o.out.1.2
 qG (qB p) (AF p (AG o.out) (a^2))
def AL(N:qF):=N+((N^3+N*N)+(1+N*N))
end FL
end
section
namespace Bw
open Module Finset AA AY AI
open scoped Classical
variable{p:qF}[Qp p]{G:Type}[qN G][qI G]
abbrev DR(g:qJ G)(a:(qB p)ˣ):=qG (qB p) (AF p g (a^2))
def height(g:qJ G)(a:(qB p)ˣ)(Y:DR g a):qF:=vZ (qB p) (BR g (λ_:Unit=>a^2) (λ_=>Y) ())
def marks(g:qJ G)(a:(qB p)ˣ)(js:qF):=AV.EX p (A1 p) a (AC p g) js
def LR(g:qJ G)(a:(qB p)ˣ)(n c:qF):=fiber g (λ_:Unit=>a^2) (λ_=>c) n
end Bw
end
section
namespace EK
open Module AA AY AV
open scoped Classical
variable{p d N K:qF}[Qp p]{G:Type}[qN G][qI G]
variable(g:qJ G)(a:(qB p)ˣ)(Y:Bw.DR g a)(js:qF)
def scalar:qL:=AE.mu p (vZ (qB p) Y)/(qD (AZ g):qL)
def row:Row where
 r:=kB p (qD (Top.K p g a))
 t:=Top.e p g a
 z:=kB p (qD (Top.Z p g a))
 δ:=if a=1 then 1 else 0
 δ_le:=by split<;>decide
 h₀:=Bw.height g a Y
 e₀:=Top.e p g (a^2)
 scalar:=scalar g a Y
 marks:=Bw.marks g a js
omit [qI G] in
lemma r_eq(j:qD G=p^d):(row g a Y js).r=d-Top.e p g a:=by change kB p (qD (Top.K p g a))=_;rw[Top.Lc p g a j,xL (qU:p.Prime).one_lt]
omit [qI G] in
lemma Qf(j:qD G=p^d):(row g a Y js).r+(row g a Y js).t=d:=by rw[r_eq g a Y js j];exact zW (Top.e_le p g a j)
lemma integral(j:qD G=p^d):(row g a Y js).LF p:=by
 let k:=(qU:p.Prime).two_le;let c:=
  (Subgroup.centralizer ({g}:Set (qJ G))).card_subgroup_dvd_card;let⟨b,hb⟩:=c.trans (Denom.Jh j);let y:=vZ (qB p) Y;refine⟨(-1:qY)^y*(p:qY)^(y.choose 2)*b,?_⟩;rw[Qf g a Y js j,←Denom.Gb k,hb,vF];let h:(qD (AZ g):qL)≠0:=by exact_mod_cast (xJ (α:=AZ g)).ne'
 change (qD (AZ g):qL)*b*(AE.mu p y/qD (AZ g))=_;unfold AE.mu;push_cast;field_simp
lemma U18(j:qD G=p^d):Bw.height g a Y<=Support.degree d+d:=by
 refine(Submodule.finrank_le _).trans ?_;rw[A5.D8,A5.CH];exact kN (Int.ofNat_le.mp (Support.KB j g (a^2)).2)
  (Top.e_le p g _ j)
lemma L22(j:qD G=p^d):vZ (qB p) Y<=d:=by
 refine Y.finrank_le.trans ?_;apply(kO (qU:p.Prime).one_lt).mp;rw[←j];let b:=jK (K:=qB p) (V:=AF p g (a^2));rw[vX] at b;rw[←b];exact(Top.C p g (a^2)).card_le_card_group
def bound(N:qF):=Support.degree N+N+1+N.choose 2
lemma R17(j:qD G=p^d)(k:d<=N)(v:bound N<=K):(row g a Y js).GD p K js:=by
 let e:=(qU:p.Prime);unfold bound at v;let c:d<=K:=by omega
 refine⟨integral g a Y js j,?_,?_,(Top.e_le p g a j).trans c,?_,?_,
  (Top.e_le p g (a^2) j).trans c⟩
 ·exact P14 e.two_le
   ((xX 2 ((L22 g a Y j).trans k)).trans (by omega))
   (xJ (α:=AZ g))
 ·apply MO e.two_le (A1 p) a (AC p g) js
  ·have:=KS p;omega
  ·intro x _;have:=Top.e_le p g x j;unfold AC;split<;>omega
 ·let f:=TJ (b:=p) (Top.Z p g a).card_le_card_group;rw[j,xL e.one_lt] at f;exact f.trans c
 ·exact(U18 g a Y j).trans
   ((kN (Support.KQ k) k).trans (by omega))
end EK
end
section
namespace CT.BP
open Filter Finset AA
def Z24{p:qF}(a:(qB p)ˣ):qF:=if a=1 then 1 else 0
lemma KN{p:qF}(a:(qB p)ˣ):Z24 a<2:=by
 unfold Z24;split<;>decide
lemma Fv(n p:qF)(o:A6 n p)(a:(qB p)ˣ):AA.AX n p o a=Ar.d n p o a+Z24 a:=rfl
def fiber(n p r m:qF)(js:qF):qL:=
 ∑o∈B6 n p,
  ∑_a∈((A1 p).filter (λa=>AA.AX n p o a=m)).filter
   (λa=>Ar.AR n p o a=r),
   AB n p o*C3 n p o js
def GX(f:BP)(n p r m:qF):qL:=
 ∑i∈(f.ids r p).filter (λi=>(f.rows p i).r=r),
  AV.DT (f.rows p i) p m (n+1-m)
def Ey(f:BP)(js:qF):Prop:=
 ∀n r m:qF,m < n+2→ ∀ᶠ p in A8,
  fiber n p r m js=f.GX n p r m
variable{f:BP}{js:qF}
lemma Ps{α:Type*}(s:qH α)(r:α->qF)(w:α->qL)(K:qF):(∑x∈s.filter (λx=>r x<=K),w x)= ∑j∈range (K+1),∑x∈s.filter (λx=>r x=j),w x:=by
 simp_rw[bF];rw[bE];simp
def HQ(n p K m:qF)(js:qF):qL:=∑o∈B6 n p,∑_a∈((A1 p).filter (λa=>AA.AX n p o a=m)).filter (λa=>Ar.AR n p o a<=K),AB n p o*C3 n p o js
lemma Ey.QU(h:f.Ey js)(j:f.Dw js) (n K m:qF) (k:m < n+2):∀ᶠ p in A8,HQ n p K m js=f.Fk n p K m:=by
 filter_upwards [(bW (range (K+1))).mpr (λr _=>h n r m k),j K] with p hp hvp
 have h:=hvp.2.2;unfold Fk HQ
 conv_rhs=>rw[h K jT]
 simp_rw[Ps];rw[bE];refine bA rfl λr hr=>(hp r hr).trans ?_;rw[GX,h r (kG (mem_range.mp hr))]
 apply bA _ (λ_ _=>rfl);ext i;simp only [bB];grind
lemma Ey.V22(h:f.Ey js)(j:f.Dw js)(n K:qF):∀ᶠ p in A8,Ar.AQ n p K js=f.AQ n p K:=by
 let prime:∀ᶠ p in A8,TF p:=
  Bn.mpr ⟨1,one_pos,0,λ_ _ k _=>k⟩
 filter_upwards [prime,(bW (range (n+2))).mpr
  (λm q=>h.QU j n K m (mem_range.mp q))] with p k hall
 let _:Qp p:=⟨k⟩;trans∑m∈range (n+2),HQ n p K m js
 ·unfold HQ Ar.AQ;rw[bE (s:=range (n+2))];apply bA rfl;intro o _;let q(a)(b:a∈Ar.En n p K o):
    AX n p o a∈range (n+2):=
   mem_range.mpr (uO ((bS (f:=AX n p o) (λ_ _=>uC _)
    (bB.mp b).1).trans (Gy n p o)));rw[←bM q];refine bA rfl λm _=>bA ?_ λ_ _=>rfl;ext a;simp only[Ar.En,bB];grind
 ·exact bA rfl hall
end CT.BP
end
section
namespace E1
open Finset AA FL CT CT.BP AV
open scoped Classical
variable{p d r K:qF}[Qp p]
def CX(r:qF):=r+2*r*(r+1)^2
lemma N17:Monotone CX:=λ_a _b h=>kN h (jO (uZ 2 h)
  (jJ (kZ h 1) 2))
def D6(o:A6 d p)(a:(qB p)ˣ)(Y:AH o a)(js:qF):Row:=
 let _:qN (qP (p^d)):=o.out.1.2
 EK.row (AG o.out) a Y js
def J7(o:A6 d p)(a:(qB p)ˣ):Prop:=
 let _:qN (qP (p^d)):=o.out.1.2
 Top.Z p (AG o.out) a<=Top.K p (AG o.out) a
def AR(o:A6 d p)(a:(qB p)ˣ):qF:=
 let _:qN (qP (p^d)):=o.out.1.2
 kB p (qD (Top.K p (AG o.out) a))
def core(o:A6 d p)(a:(qB p)ˣ)(r:qF):Prop:=J7 o a∧AR o a=r
abbrev Data(p:qF)[Qp p]:=
 Σ d:qF,Σ o:A6 d p,Σ a:(qB p)ˣ,AH o a
def full(N p:qF)[Qp p]:qH (Data p):=
 (range (N+1)).sigma λd=>(B6 d p).sigma λo=>
  univ.sigma λa=>(univ:qH (AH o a))
lemma LJ(N:qF)(x:Data p):x∈full N p↔ x.1<=N:=by simp[full]
omit [Qp p] in
lemma Ka{α:Type*}{β:α->Type*}{x y:qF}(s:qH α)(t:∀i,qH (β i))(j:s.card<=p^x)(k:∀i∈s,(t i).card<=p^y):(s.sigma t).card<=p^(x+y):=by rw[card_sigma,zF];apply(bO (s:=s) (λi hi=>k i hi)).trans;rw[sum_const,fO];exact kU _ j
lemma S13(N p:qF)[Qp p]:(full N p).card<=p^(FL.AL N):=by
 let j:=(qU:p.Prime);apply Ka
 ·rw[card_range]
  exact(show N <2^N from Nat.lt_two_pow_self).trans_le (jJ j.two_le N)
 intro n h;let k:n<=N:=kG (mem_range.mp h);apply Ka
 ·let _:qK (A6 n p):=zU _
  unfold B6;rw[card_univ,←jG]
  exact(Denom.N8 (zK (p^n))).trans
   (vL j.pos (kN (jJ k 3)
    (jO k k)))
 intro o _;apply Ka
 ·rw[card_univ,ZMod.card_units,ZW]
  exact xS _ _
 intro a _;let _:qN (qP (p^n)):=o.out.1.2;rw[card_univ,←jG]
 exact(RU (AG o.out) (a^2) (zK (p^n))).trans
  (vL j.pos (jO k k))
def keep(K:qF)(x:Data p):Prop:=J7 x.2.1 x.2.2.1∧x.1<=CX (AR x.2.1 x.2.2.1)∧AR x.2.1 x.2.2.1<=K
def Eu(K p:qF)[Qp p]:=(full (CX K) p).filter (keep K)
lemma KW(K:qF)(x:Data p):x∈Eu K p↔keep K x:=by rw[Eu,bB,LJ];exact and_iff_right_of_imp λh=>h.2.1.trans (N17 h.2.2)
def code(p:qF)[Qp p]:Data p ↪ qF:=
 ⟨(Countable.exists_injective_nat (Data p)).choose,
  (Countable.exists_injective_nat (Data p)).choose_spec⟩
def B2(js:qF)(x:Data p):=D6 x.2.1 x.2.2.1 x.2.2.2 js
def Qz:Row:=⟨0,0,0,0,by decide,0,0,0,(0,0)⟩
def size(K:qF):=max (FL.AL (CX K)) (EK.bound (CX K))
def family(js:qF):BP where
 ids K p:=if j:p.Prime then
  let _:Qp p:=⟨j⟩
  (Eu K p).map (code p)
  else ∅
 rows p:=if j:p.Prime then
  let _:Qp p:=⟨j⟩
  Function.extend (code p) (B2 js) (λ_=>Qz)
  else λ_=>Qz
 bound:=size
lemma Gl(js:qF)(K p:qF)[Qp p]:(family js).ids K p=(Eu K p).map (code p):=by simp[family,dif_pos (qU:p.Prime)]
lemma LY(js:qF)(x:Data p):(family js).rows p (code p x)=B2 js x:=by simp[family,dif_pos (qU:p.Prime)];exact(code p).injective.extend_apply _ _ _
lemma L17(js:qF)(p:qF)[Qp p](j:r<=K):(family js).ids r p= ((family js).ids K p).filter (λi=>((family js).rows p i).r<=r):=by
 rw[Gl,Gl,filter_map];congr 1;ext x;rw[KW,bB,KW,xF,LY];exact⟨λh=>⟨⟨h.1,h.2.1,h.2.2.trans j⟩,h.2.2⟩,λh=>⟨h.1.1,h.1.2.1,h.2⟩⟩
lemma JL(js:qF):(family js).Dw js:=by
 intro K;refine Porc.Bn.mpr ⟨1,by decide,0,?_⟩
 intro p _ j _;let _:Qp p:=⟨j⟩;refine⟨?_,?_,λ_ w=>L17 js p w⟩
 ·rw[Gl,card_map];exact(Finset.card_filter_le _ _).trans ((S13 (CX K) p).trans
   (vL j.pos (TZ _ _)))
 intro i q;rw[Gl] at q;obtain⟨⟨d,o,a,Y⟩,u,rfl⟩:=mem_map.mp q;rw[LY];let k:=(LJ _ _).mp (bB.mp u).1;let _:qN (qP (p^d)):=o.out.1.2;exact EK.R17 (AG o.out) a Y js (zK (p^d)) k
  (le_max_right _ _)
lemma G23(js:qF)(r p:qF)[Qp p]:(Eu r p).filter (λx=>(B2 js x).r=r)= (full (CX r) p).filter (λx=> core x.2.1 x.2.2.1 r):=by
 ext x;rw[bB,KW,bB,LJ];constructor
 ·rintro⟨h,j⟩
  exact⟨j ▸ h.2.1,⟨h.1,j⟩⟩
 ·rintro⟨k,⟨h,j⟩⟩
  exact⟨⟨h,j.symm ▸ k,j.le⟩,j⟩
lemma D16(js:qF)(n p r m:qF)[Qp p]:(family js).GX n p r m= ∑d∈range (CX r+1),∑a∈A1 p,∑o∈(B6 d p).filter (λo=>core o a r),
     ∑Y:AH o a,DT (D6 o a Y js) p m (n+1-m):=by
 rw[GX,Gl,filter_map,sum_map,CB];simp only [Function.comp_def,LY];rw[G23];simp only [full,bF,sum_sigma];apply bA rfl;intro d _;rw[bE];apply bA rfl;intro a _
 apply bA rfl;intro o _
 by_cases c:core o a r<;>simp[c,B2]
end E1
end
section
namespace Bw
open Finset AA AI BY GI E1 A4
open CT.BP (Z24 Fv)
open scoped Classical
variable{p n r k c m d:qF}[Qp p]{a:(qB p)ˣ}{o:A6 n p}
abbrev one(a:(qB p)ˣ)(_:Unit):=a^2
lemma injective(a:(qB p)ˣ):vN (one a):=λ_ _ _=>Subsingleton.elim _ _
abbrev AO(a:(qB p)ˣ)(k:qF)(b:A6 d p):=
 let _:qN (qP (p^d)):=b.out.1.2
 AN.mark (AG b.out) a (k-d)
def F1(a:(qB p)ˣ)(k n c:qF)(b:A6 d p):=
 let _:qN (qP (p^d)):=b.out.1.2
 LR (AO a k b) a n c
lemma PO{b:A6 d p}(j:d<=k)(v:k=r+(m-Z24 a)) (i:Z24 a<=m) (s:o∈F1 a k n c b):E1.AR b a=r↔ AX _ p o a=m:=by
 let _:qN (qP (p^d)):=b.out.1.2;let g:=AG b.out
 let h:AX _ p o a=AC p (AN.mark g a (k-d)) a:=
  JP (g:=AN.mark g a (k-d)) (w:=one a) (m:=λ_=>c) s a
 rw[h,AC,AN.Gk,WE rfl];change kB p (qD (Top.K p g a))=r↔ Top.e p g a+(k-d)+Z24 a=m;rw[Top.Lc p g a (zK (p^d)),xL (qU:p.Prime).one_lt]
 have:=Top.e_le p g a (zK (p^d));omega
lemma Q7{G H:Type}[qN G][qN H]{g:qJ G}{h:qJ H}(e:A3 g h):qD G=qD H:=zG e.1.toEquiv
lemma C16(j:2 < p)(w:Z24 a<=m)(y:k=r+(m-Z24 a))(z:n=k+c) (h:AX _ p o a=m) (A:Ar.AR _ p o a=r):∃(d:qF) (b:A6 d p),d<=CX r∧d<=k∧core b a r ∧o∈F1 a k n c b:=by
 let _:qN (qP (p^n)):=o.out.1.2;let g:=AG o.out;let q:=Dq g (one a)
 have B:Ar.Di _ p o a=c:=by
  rw[Fv] at h;have:=Ar.K9 o a;omega
 have eq:dims g (one a)=λ_=>c:=
  funext λi=>by cases i;exact(Ar.QZ o a).symm.trans B
 have H:=Bi g _ (injective a);rw[eq] at H
 have D:qD (qP (p^n)⧸Au g (one a))=p^k:=by
  obtain⟨l,hl,f⟩:=X12 g (one a) (injective a) (zK _);rw[eq,Fintype.sum_unique] at f;exact (show l=k by omega) ▸ hl
 obtain⟨R⟩:=Top.Bu.KC p q {a}
 have F:qD R.core<=p^CX r:=by
  have G:qD (Top.K p q a)=p^r:=by
   rw[Top.Lc p q a D,←H.e_eq];change Top.e p g a+Z24 a=m at h;congr 1;omega
  obtain⟨S,hker,_,O⟩:=H;simp only [iSup_const,one,pow_two] at hker
  exact Top.FM.Nf q D j g S.rightHom_surjective O {a} {a*a} (by simp)
   (by simpa using hker) (Top.K p q a) G (Top.X20 p q a)
   (λx hx=>hx a (Finset.mem_singleton_self _)) R
 have J:=R.core.card_subgroup_dvd_card;rw[D] at J;obtain⟨d,hdk,J⟩:=(uY (qU:p.Prime)).mp J;obtain⟨b,⟨e⟩⟩:=FD R.BO J;let _:qN (qP (p^d)):=b.out.1.2
 let t:=AG b.out;obtain⟨s,⟨f⟩⟩:=FO.P16 R;let v:A3 (zN R.BO R.DB) q:=⟨R.G6,R.Mg⟩
 have u:A3 (AN.mark t a s) q:=
  (LV (A3.symm (g:=R.BO) (b:=t) e) f).trans v
 have N:=Q7 u;rw[FO.Nn,D] at N
 have O:s=k-d:=by have:=kE (qU:p.Prime).one_lt N;omega
 rw[O] at u
 have P:o∈F1 a k n c b:=
  (Ct o).mpr (BY.GZ H u)
 exact⟨d,b,(kO (qU:p.Prime).one_lt).mp (J.symm.le.trans F),hdk,
  ⟨NA (g:=R.BO) (h:=t) e (R.K8 _ (by simp)),
   (PO hdk y w P).mpr h⟩,P⟩
end Bw
end
section
namespace Bw
open Finset AA AI Ar
open CT.BP (Z24 Fv)
open scoped Classical
variable{n k c p r m δ:qF}[Qp p]
def Dx(n p r m:qF)(a:(qB p)ˣ)(js:qF):qL:=∑o∈(B6 n p).filter (λo=>AX n p o a=m∧AR n p o a=r),AB n p o*C3 n p o js
open BY GI E1 A4
lemma unique{d d':qF}{a:(qB p)ˣ}{b:A6 d p}{b':A6 d' p}{o:A6 n p} (hb:core b a r) (j:core b' a r) (h:o∈F1 a k n c b) (g:o∈F1 a k n c b'):(⟨d,b⟩:Σ d,A6 d p)=⟨d',b'⟩:=by
 have e:zS (@A3 (qP (p^d)) (qP (p^d')) b.out.1.2 b'.out.1.2
   (AG b.out) (AG b'.out)):=by
  let _:qN (qP (p^n)):=o.out.1.2;let _:qN (qP (p^d)):=b.out.1.2;let _:qN (qP (p^d')):=b'.out.1.2
  have u:Bf (AO a k b) (one a) (λ_=>c) (AG o.out):=
   (Ct o).mp h
  have v:Bf (AO a k b') (one a) (λ_=>c) (AG o.out):=
   (Ct o).mp g
  obtain⟨i⟩:=MC u v rfl
  exact FO.Nu (H1 (λ_=>hb.1))
   (H1 (λ_=>j.1)) i
 obtain⟨i⟩:=e
 have m:d=d':=by
  apply kE (qU:p.Prime).one_lt;simpa using (@Q7 _ _ b.out.1.2 b'.out.1.2 _ _ i)
 subst d';let _:qN (qP (p^d)):=b.out.1.2;exact Sigma.ext rfl (heq_of_eq (H8 (A3.refl (AG b.out)) i))
lemma G20(g:2 < p)(a:(qB p)ˣ)(js:qF) (e:Z24 a<=m) (v:k=r+(m-Z24 a)) (i:n=k+c):Dx n p r m a js= ∑d∈range (min k (CX r)+1),∑b∈(B6 d p).filter (λb=>core b a r),
    ∑o∈F1 a k n c b,AB n p o*C3 n p o js:=by
 let I:=(range (min k (CX r)+1)).sigma λd=>
  (B6 d p).filter (λb=>core b a r)
 let F (x:Σ d,A6 d p):=F1 a k n c x.2
 have s:(B6 n p).filter (λo=>AX _ p o a=m∧Ar.AR _ p o a=r)=
   I.biUnion F:=by
  ext o;simp only [I,F,bB,V15,true_and,mem_biUnion,mem_sigma,mem_range];constructor
  ·rintro⟨h,hr⟩
   obtain⟨d,b,hb,t,ht,ho⟩:=C16 g e v i h hr
   exact⟨⟨d,b⟩,⟨by dsimp;omega,ht⟩,ho⟩
  ·rintro⟨⟨d,b⟩,⟨t,hb⟩,ho⟩
   let _:qN (qP (p^d)):=b.out.1.2;let _:qN (qP (p^n)):=o.out.1.2
   have u:Bf (AO a k b) (one a) (λ_=>c) (AG o.out):=
    (Ct o).mp ho
   have w:Ar.Di _ p o a=c:=(QZ o a).trans
    (zB (MV (injective a) (Bi _ _ (injective a)) u) ())
   have j:=(PO (b:=b) (o:=o) (c:=c) (by dsimp at t;omega) v e ho).mp hb.2
   refine⟨j,?_⟩;rw[Fv] at j;have:=K9 o a;omega
 have t:Set.PairwiseDisjoint (I:Set _) F:=by
  exact λx hx y hy hne=>disjoint_left.mpr λo h h'=>hne (unique
   (bB.mp (mem_sigma.mp hx).2).2 (bB.mp (mem_sigma.mp hy).2).2 h h')
 rw[Dx,s,sum_biUnion t];unfold I;rw[sum_sigma]
lemma H17(a:(qB p)ˣ)(js:qF)(h:¬(Z24 a<=m∧r+(m-Z24 a)<=n)):Dx n p r m a js=0:=by apply bL;intro o j;let⟨b,k⟩:=(bB.mp j).2;rw[Fv] at b;have:=K9 o a;omega
lemma Y17(p:qF)(n r m:qF)(js:qF):CT.BP.fiber n p r m js= ∑a∈A1 p,Dx n p r m a js:=by
 unfold CT.BP.fiber Dx;simp only [bF];rw[bE];apply bA rfl;intro a _;apply bA rfl;intro o _
 by_cases d:AX n p o a=m<;>simp[d]
end Bw
end
section
namespace Bw
open Module AY A5
open scoped Classical
variable{p:qF}[Qp p]{G Q:Type}[qN G][qN Q]{g:qJ G}{h:qJ Q}{a:(qB p)ˣ}
variable[qI G][qI Q]
open Br AN
set_option maxHeartbeats 500000 in
lemma K1(j:2 < p)(g:qJ G)(a:(qB p)ˣ)(s:qF) (Y:DR g a):height (mark g a s) a (Cp g a s (a^2) Y)= height g a Y+Top.e p g a*s+s.choose 2+2*(if a=1 then 1 else 0)*s:=by
 let w:=λ_:Unit=>a^2;let U:=λ_:Unit=>Y;let Z:=λ_:Unit=>Cp g a s (a^2) Y;have k:vN w:=λ_ _ _=>Subsingleton.elim _ _;let h:=CJ g w U;have H:=Fq g w U k ()
 have R:=BY.BC.P3 g (λ_:qP s=>a) w U k ();rw[show BY.BC.Ei g (λ_:qP s=>a) w U=Z from rfl] at R
 change height g a Y+vZ (qB p) Y=vZ _ (Al.Ae h (a^2))+Top.e p g (a^2) at H
 change height (mark g a s) a _+vZ _ (Cp g a s (a^2) Y)=
  vZ _ (Al.Ae (mark h a s) (a^2))+Top.e p (mark g a s) (a^2) at R
 have b:Top.e p h a=Top.e p g a:=Hc g w U _
 have c:a=a^2↔ a=1:=by rw[sq,ZT,mul_eq_left]
 have v:=Al.T10 j h a s;rw[←sq] at v;rw[Ly,v,b,Gk,if_congr c rfl rfl] at R
 by_cases o:a=1
 ·rw[WE o] at R
  rw[WE o,zT];omega
 ·rw[wT o] at R
  rw[wT o,xP,xE];omega
end Bw
end
section
namespace EK
open AA AY AV Bw
open scoped Classical
variable{p:qF}[Qp p]{G:Type}[qN G][qI G]
open Finset AN AI
set_option maxHeartbeats 750000 in
lemma D13(j:2 < p)(g:qJ G)(a:(qB p)ˣ)(js s n c:qF) (k:Top.Z p g a<=Top.K p g a)
 (v:qD (G×AN.Go p s)*p^c=p^n):(∑o∈LR (mark g a s) a n c,AA.AB n p o*C3 n p o js)=∑Y:DR g a,AV.Bb (row g a Y js) p s c:=by
 let h:=mark g a s;let w:=one a;let m:=λ_:Unit=>c;have r:qR (vN w):=⟨Bw.injective a⟩
 have u:a∈A1 p:=by simp[CB]
 let F:=AV.AB p (AC p h a) (marks h a js)
 have f (o:A6 n p) (z:o∈LR h a n c):C3 n p o js=F:=by
  unfold C3 F marks;rw[show AX n p o=AC p h from funext (JP (g:=h) (w:=w) (m:=m) z),Mq _ _ _ _ _ u]
 have d:qD (G×AN.Go p s)*p^(∑i,m i)=p^n:=by simpa[m] using v
 rw[bA rfl (λo z=>qC (AA.AB n p o* ·) (f o z)),←bK]
 change (∑o∈fiber h w m n,AA.AB n p o)*F=_;rw[PR h w m d,bG,bK]
 symm;apply TR ((Cp g a s (a^2)).toEquiv.trans (Equiv.funUnique Unit (DR h a)).symm);intro Y
 simp only [Fintype.prod_unique]
 change AV.Bb (row g a Y js) p s c=1/(qD (AZ h):qL)*(AE.mu p (vZ (qB p) (Cp g a s (a^2) Y))*(p:qL)^(-((c:qY)*(Top.e p h (a^2):qY)))*AE.coeff p (height h a (Cp g a s (a^2) Y)) c)*F
 have l:marks h a js=marks g a js:=by
  apply S0;intro b _ z;rw[AC,Gk,wT (Ne.symm z),Nat.add_zero];rfl
 unfold F h;rw[l,AV.Bb,Ly,K1 j,AC,Gk,Gk,WE rfl,ZP (Top.e p g a),Nat.add_assoc,if_congr (show a=a^2↔a=1 by rw[sq,ZT,mul_eq_left]) rfl rfl,A4.M13 g a s k]
 simp only [row,Row.h,Row.a,Row.e,scalar,A4.z]
 split<;>simp only [one_mul,zero_mul]<;>ring_nf
end EK
end
section
namespace Bw
open Finset AA E1 AV
open CT.BP (Z24)
open scoped Classical
variable{p n k c d m r:qF}[Qp p]{a:(qB p)ˣ}{b:A6 d p}
def K7(a:(qB p)ˣ)(js:qF)(n m d:qF)(b:A6 d p):qL:=
 ∑Y:FL.AH b a,DT (D6 b a Y js) p m (n+1-m)
lemma QG(j:core b a r)(Y:FL.AH b a)(js:qF):(D6 b a Y js).r=r∧(D6 b a Y js).δ=Z24 a ∧(D6 b a Y js).r+(D6 b a Y js).t=d:=by
 let _:qN (qP (p^d)):=b.out.1.2;exact⟨j.2,rfl,EK.Qf (AG b.out) a Y js (zK _)⟩
lemma MR(j:core b a r)(js:qF) (k:m < n+2) (h:¬(Z24 a<=m∧r+(m-Z24 a)<=n∧d<=r+(m-Z24 a))):K7 a js n m d b=0:=by
 apply bL;intro Y _;let⟨c,o,q⟩:=QG j Y js;let g:=CT.BP.KN a;apply wT;unfold Row.a Row.ρ;omega
lemma Si(j:2 < p)(g:core b a r)(js:qF) (v:Z24 a<=m) (o:k=r+(m-Z24 a)) (i:n=k+c) (s:d<=k):K7 a js n m d b=∑o∈F1 a k n c b,AB n p o*C3 n p o js:=by
 let _:qN (qP (p^d)):=b.out.1.2;unfold F1 AO;rw[EK.D13 j _ _ _ _ _ _ g.1 (by rw[FO.Nn,xV s,←zF,i])];apply bA rfl;intro Y _;obtain⟨t,hδ,hd'⟩:=QG g Y js;have u:=CT.BP.KN a
 have e:(D6 b a Y js).a<=m:=by unfold Row.a;omega
 have f:(D6 b a Y js).ρ<=n+1-m:=by unfold Row.ρ;omega
 rw[DT,WE ⟨e,f⟩,
  show m-(D6 b a Y js).a=k-d by unfold Row.a;omega,
  show n+1-m-(D6 b a Y js).ρ=c by unfold Row.ρ;omega]
 rfl
lemma T18(j:2 < p)(a:(qB p)ˣ)(js:qF)(g:m < n+2)(r:qF):Dx n p r m a js= ∑d∈range (CX r+1),∑b∈(B6 d p).filter (λb=>core b a r),K7 a js n m d b:=by
 by_cases e:Z24 a<=m∧r+(m-Z24 a)<=n
 ·let k:=r+(m-Z24 a)
  let c:=n-k;have v:n=k+c:=(xV e.2).symm;rw[G20 j a js e.1 (show k=r+(m-Z24 a) from rfl) v];apply sum_congr_of_eq_on_inter
  ·simp_all
  ·intro d hd o
   simp only [mem_range,k] at hd o
   exact bL λb hb=>MR (bB.mp hb).2 js g (by omega)
  ·intro d hd _
   apply bA rfl;intro b hb;let _:qN (qP (p^d)):=b.out.1.2
   have o:d<=k:=by rw[mem_range] at hd;omega
   exact(Si j (bB.mp hb).2 js e.1 rfl v o).symm
 ·rw[H17 a js e]
  symm
  exact bL λd hd=>bL λb hb=>
   MR (bB.mp hb).2 js g (by omega)
lemma BD(js:qF):(E1.family js).Ey js:=by
 intro n r m hm
 refine Bn.mpr ⟨1,by decide,3,?_⟩
 intro p hp e _;have:Qp p:=⟨e⟩;rw[Y17,D16,bE];exact bA rfl (λa _=>T18 hp a js hm r)
end Bw
end
section
open Filter CT Finset AV
lemma M15(j:Ar.GK):E3.HJ:=by
 intro js;let f:=E1.family js;have h:=E1.JL js;have b:=Bw.BD js
 refine⟨f.F3,BP.E21 h,?_,?_⟩
 ·intro n r hr
  filter_upwards [b.QU h n (n+1) r hr,h (n+1),(bV 2).filter_mono Ak] with p hp hv hp2
  refine Eq.trans ?_ (hp.trans ?_)
  ·refine bA rfl λo _=>bA ?_ λ_ _=>rfl;ext a;simp only [bB];unfold Ar.AR;exact(and_iff_left (by omega)).symm
  rw[BP.Fk,Pb hp2];apply bA rfl;intro R hR
  have k:R<=n+1:=by simp[mem_range] at hR;omega
  unfold E3.Du.B2;simp[f,BP.F3,hv.2.2 R k,Px _ _ _ R R jT]
 intro J a ha t;obtain⟨L,hL⟩:=Ar.bound j (J+1) js;let K:=max L J;obtain⟨c,hc⟩:=hL K (TZ _ _)
 have k:Tendsto (λm:qF=>J+3*m+a) atTop atTop:=by
  apply tendsto_atTop.2;intro B;filter_upwards [bV B] with m hm;omega
 filter_upwards [k.eventually hc,PH.C14 (R:=J) (A:=J+1) (by omega) a c t,
  Rq (ι:=qF) (f.bound K) J a ha js t] with m hem hcap ht
 let n:=J+3*m+a
 refine⟨1+((n+2:qF):qL)^2,?_⟩
 filter_upwards [hem,b.V22 h n K,h K,(bV 2).filter_mono Ak] with p hp he hv hp2
 rw[he] at hp
 rw[add_mul,zY];refine(abs_sub_le _ (f.AQ n p K) _).trans (add_le_add (hp.trans (fZ (Cz hp2).le hcap)) ?_)
 convert ht p hp2 (f.ids K p) (f.rows p) hv.1 hv.2.1 using 3<;>try rfl
 apply bA rfl;intro R hR
 have hr:R<=K:=(kG (mem_range.mp hR)).trans (le_max_right _ _)
 simp[E3.Du.GF,E3.Du.B2,f,BP.F3,hv.2.2 R hr,Px _ _ _ R R jT]
end
section
namespace Q0
open Finset Filter Function Meas BY FS AY AE Cj
open scoped Classical
variable{p B:qF}[Qp p]
abbrev Row(B p:qF)[Qp p]:=Σ A:Base I p B,C6.AH A×(A.Out->qF)
abbrev CA(A:Base I p B)(s:EL):=A.prod s.1 s.2
abbrev D2(A:Base I p B)(c:Af):=CA A (surjInv onto c)
def rows(B p:qF)[Qp p]:qH (Row B p):=((F5 p B mult).filter λA=>Aw A.A1).sigma λA=> univ ×ˢ ((D1.Gg A.Out 45).filter λu=>A.A25+(∑a,u a)=45)
def coord(A:Base I p B)(Y:C6.AH A)(a:A.Out):qY:=(vZ (qB p) (BR (A.AO mult) A.Ax Y a):qY) - Top.e p (A.AO mult) a.val
def tag(B p:qF)[Qp p](t:Row B p)(i:Af):qY:=coord t.1 t.2.1 (D2 t.1 i)-t.2.2 (D2 t.1 i)
def wt(B p:qF)[Qp p](t:Row B p):qL:=term t.1 mult t.2.1 0 t.2.2
lemma Q9{A:Base I p B}{Y:C6.AH A}{u:A.Out->qF}:(⟨A,Y,u⟩:Row B p)∈rows B p↔(A∈F5 p B mult∧Aw A.A1)∧A.A25+(∑a,u a)=45:=by
 simp only[rows,mem_sigma,bP,bI,true_and,bB,D1.KX];exact⟨λh=>⟨h.1,h.2.2⟩,λh=>⟨h.1,by have:=h.2;omega,h.2⟩⟩
omit [Qp p] in
lemma Ge(A:Base I p B):D1.HL π (CA A)↔ Aw A.A1:=by
 simp[D1.HL,Aw,π,CA,Base.prod,xA,
  Subtype.mk.injEq,mon,Base.C4,Prod.forall,iff_comm]
omit [Qp p] in
lemma D7{A:Base I p B}(j:Aw A.A1):∃e:Af≃A.Out,(∀x,e (π x)=CA A x)∧∀i,e i=D2 A i:=by
 let⟨e,h⟩:=D1.SN onto (kR (f:=A.C4))
  ((Ge A).mpr j);change ∀x,e (π x)=CA A x at h;exact⟨e,h,λi=>by rw[D2,←h,surjInv_eq onto i]⟩
lemma Bv(j:2 < p)(A:Base I p B)(Y:C6.AH A) (v:Af->qF) (e:Af≃A.Out) (k:∀i,e i=D2 A i) (u:A.Out->qF):term A mult Y (v∘e.symm) u*(∏i,G p (v i))=
  wt B p ⟨A,Y,u⟩*(p:qL)^B1.linear (tag B p ⟨A,Y,u⟩) v:=by
 rw[wt,term,term,qS,qS,←e.prod_comp]
 conv_rhs=>rw[←e.prod_comp]
 rw[B1.linear,
  ←B1.Hp _ (DG j.le),←bD,←bD]
 refine qC (_* ·) (bH rfl λi _=> ?_)
 have b:=DG j.le;have c:=DC j.le (v i);unfold tag;dsimp only;rw[←k i]
 simp only [comp_apply,e.symm_apply_apply,coord,CG,Qm,
  WQ,uI,xE,zpow_zero,div_one,zY,jB,
  zpow_neg,zpow_sub₀ b,mul_add,WF,fK b]
 field_simp
 ring_nf
set_option maxHeartbeats 900000 in
lemma Q22(k:2 < p)(v:Af->qF)(c:vN v)(d:∀i,45 < v i):BY.HR (45+∑i,v i) B (LM v) mult p*(∏i,G p (v i))= ∑t∈rows B p,wt B p t*(p:qL)^B1.linear (tag B p t) v:=by
 unfold rows;rw[FS.Jw k,bK,sum_sigma,bF];refine bA rfl λA _=> ?_
 let r:=45+∑i,v i
 let S:=(Gd r A).sigma λd=>univ.filter (λb:∀a,qP ((d a).val+1)=>(λi j=>(b (A.prod i j)).val)=LM v)
 let X:=Σ d:A.Out->qP (r+1),∀a,qP ((d a).val+1)
 let B'(x:X)(a):=(x.2 a).val
 let U(x:X)(a):=(x.1 a).val-B' x a
 have H(x) (hx:x∈S):(∀i j,B' x (A.prod i j)=LM v i j)∧A.A25+(∑a,B' x a)+(∑a,U x a)=r:=by
  obtain⟨hd,hb⟩:=mem_sigma.mp hx
  refine⟨λi j=>zB (zB (bB.mp hb).2 i) j,?_⟩;rw[add_assoc,←bC];convert KV.mp hd using 2
  exact bA rfl λa _=>xV (kG (x.2 a).isLt)
 rw[bK]
 by_cases g:Aw A.A1
 ·rw[WE g,sum_product];obtain⟨e,he,hi⟩:=D7 g;refine bA rfl λY _=> ?_;rw[sum_sigma',bK];let b:=v∘e.symm
  have hb(i j):b (A.prod i j)=LM v i j:=by
   change v (e.symm (CA A (i,j)))=v _;rw[←he,e.symm_apply_apply]
  have o:(∑i,b i)=∑i,v i:=e.symm.sum_comp v
  have E(x)(hx:x∈S):B' x=b:=by
   funext a;obtain⟨t,rfl⟩:=kR (f:=A.C4) a;exact((H x hx).1 t.1 t.2).trans (hb t.1 t.2).symm
  refine sum_bij (λx _=>U x) ?_ ?_ ?_ ?_
  ·intro x hx;have h:=(H x hx).2;rw[E x hx,o] at h;unfold r at h;exact bB.mpr ⟨D1.KX.mpr (by omega),by omega⟩
  ·rintro⟨m,t⟩ ht ⟨n,u⟩ hu h
   have f:=(E _ ht).trans (E _ hu).symm
   have e:m=n:=by
    refine funext λa=>wW ?_;have e:=zB f a;have l:=zB h a;dsimp[B',U] at e l;have:=(t a).isLt;have:=(u a).isLt;omega
   subst n;rw[show t=u from funext λa=>wW (zB f a)]
  ·intro u hu
   have h:A.A25+(∑a,(b a+u a))=r:=by rw[bC,o];unfold r;have:=(bB.mp hu).2;omega
   let m:A.Out->qP (r+1):=λa=>⟨b a+u a,uO ((bS (f:=λa=>b a+u a) (λ_ _=>uC _) (bI a)).trans (by omega))⟩
   let t:∀a,qP ((m a).val+1):=λa=>⟨b a,uO (xR _ _)⟩
   exact⟨⟨m,t⟩,mem_sigma.mpr ⟨KV.mpr h,bB.mpr ⟨bI _,funext λi=>funext λj=>hb i j⟩⟩,by simp[U,B',m,t]⟩
  ·intro x hx;have F:=Bv k A Y v e hi (U x)
   change term A mult Y b _ * _=_ at F;rw[←E x hx] at F;exact F
 rw[wT g];refine bL λY _=> ?_;rw[sum_sigma',bK];refine bL λx hx=> ?_;obtain⟨h,h'⟩:=H x hx
 exact(g ((Ge A).mp (D1.N21 (σ:=CA A) onto (kR (f:=A.C4)) c d (b:=B' x) (j:=U x)
  (λi=>h i.1 i.2) (by unfold r at h';omega)))).elim
lemma Qv(A:Base I p B)(Y:C6.AH A)(u:A.Out->qF)(z:Item p) (j:C6.P5 A Y z):tag B p ⟨A,Y,u⟩=λi=>B9 p z i - ((C6.rank A Y (D2 A i)+u (D2 A i):qF):qY):=by
 let _:=z.obj.out.1.2;obtain⟨k,⟨e⟩⟩:=j;funext i;let a:=D2 A i
 have b:B9 p z i=Bg p (AA.AG z.obj.out) a.val:=by
  simp only [B9,dif_pos (qU:p.Prime)];simp only [xA,C4,a,Base.prod,Base.C4,k]
 have h:=Br.Rw (A.AO mult) A.Ax Y uT a;change coord A Y a-(u a:qY)=B9 p z i-((C6.rank A Y a+u a:qF):qY);rw[b,←Meas.N0 _ _ e.1 e.2,uM,←sub_sub]
 exact qC (· - (u a:qY)) h
lemma Pq{t:Row B p}(h:t∈rows B p):∃z:Item p,DF z∧Aw z.A1 ∧ ∃J:Af->qF,z.r.1+(∑i,J i)=45∧tag B p t=(λi=>B9 p z i-(J i:qY)) ∧(J=0->0 < wt B p t):=by
 obtain⟨A,Y,u⟩:=t;obtain⟨⟨j,he⟩,hr⟩:=Q9.mp h;obtain⟨k,hm⟩:=Hm.mp j
 obtain⟨z,hz,hl,hr'⟩:=C6.G17 A k hm Y (by omega)
 obtain⟨e,_,hi⟩:=D7 he
 refine⟨z,hz,hl.1 ▸ he,
  λi=>C6.rank A Y (D2 A i)+u (D2 A i),?_,Qv A Y u z hl,?_⟩
 ·simp only [←hi,bC,e.sum_comp]
  omega
 intro b
 have h0(a:A.Out):C6.rank A Y a=0∧u a=0:=by
  obtain⟨i,rfl⟩:=e.surjective a;rw[hi];exact Nat.add_eq_zero_iff.mp (zB b i)
 have hy(a:A.Out):vZ (qB p) (Y a)=0:=(h0 a).1;have hu(a:A.Out):u a=0:=(h0 a).2
 simp only [wt,term,hy,hu,CG,Q21,Qm,WQ,uI,
  xE,zpow_zero,div_one,neg_zero,prod_const_one,zT]
 exact div_pos one_pos (Nat.cast_pos.mpr xJ)
lemma LW(j:78<=B)(z:Item p)(k:DF z)(b:z.r.1=45)(c:Aw z.A1):∃t∈rows B p,tag B p t=B9 p z:=by
 let _:=z.obj.out.1.2;let⟨A,d,g,o,⟨e⟩⟩:=GH.H20 k j;let Y:C6.AH A:=⊥;refine⟨⟨A,Y,0⟩,Q9.mpr ⟨⟨d,g.symm▸c⟩,by simp[o,b]⟩,?_⟩
 let H:=Br.Az (A.AO mult) A.Ax Y
 let h:H=⊥ :=by rw[cL,Br.HV _ _ _ uT];simp[Y]
 let E:AI.A3 (A.AO mult) (C6.quot A Y):=
  ⟨vH (kM H)
   ⟨(MonoidHom.ker_eq_bot_iff _).mp ((cA H).trans h),jV H⟩,λ_=>rfl⟩;rw[Qv A Y 0 z ⟨g,⟨E.symm.trans e⟩⟩];simp[C6.rank,Y]
open BK (C22 Pu BS Kv C9 QN Bp LT Nl)
lemma A12(k:∀n,∀v:BM.BJ n,Adm (AA.mass v)):False:=by
 let Θ:=WK (λ_:Af=>Icc (-45:qY) (Support.degree 78))
 have hb(B p:qF) [Qp p] (_hp:2<p) (t:Row B p) (b:t∈rows B p):tag B p t∈Θ:=by
  obtain⟨z,_,_,J,hJ,hv,_⟩:=Pq b;rw[hv];refine wJ.mpr λi=>mem_Icc.mpr ?_;have h:=bS (f:=J) (λ_ _=>uC _) (bI i);obtain⟨c,hu⟩:=B18 z i;omega
 have h:∀v:Af->qF,(∀i,45 < v i)->vN v→ ∀ᶠ B in atTop,
   Adm λp=>if d:p.Prime then
    let _:Qp p:=⟨d⟩
    ∑t∈rows B p,wt B p t*(p:qL)^B1.linear (tag B p t) v else 0:=by
  intro v c hv;let r:=45+∑i,v i
  filter_upwards [bV (Dv r mult)] with B hB
  have g:=L0.Kk k (U20 (P:=LM v) (m:=mult)
   (GH.C12 r B hB) EventuallyEq.rfl)
  apply(g.mul (Adm.prod univ (λi _=>Adm.prod (range (v i))
   (λj _=>(Adm.arg.pow (v i)).sub (Adm.arg.pow j))))).congr
  refine Bn.mpr ⟨1,one_pos,3,?_⟩;intro p d pp _;let _:Qp p:=⟨pp⟩;simp only [dif_pos pp];exact Q22 d v hv c
 have e:vN (λu:Θ=>B1.linear u.1):=by
  intro x y h;apply qV;funext i;simpa[B1.linear,xM,ite_mul] using zB h (jP i 1)
 obtain⟨B,hB,hf⟩:=B1.Ms 45 78 Row rows tag wt Θ B1.linear e
  (by simp[B1.linear]) (λu=> ∑i,MvPolynomial.X i*MvPolynomial.C (u i:qL))
  (by intros;simp[B1.linear]) Dc (λ_ _=>1) (λ_=>Adm.const 1)
  (λB=>((bX 2).filter_mono Ak).mono λp d _=>hb B p d) h
 simp only [zT] at hf;obtain⟨C,hC⟩:=R6 Dk;refine BK.SX C _ ?_ hf;intro p pp b d;have c:p.Prime:=qU;simp only [dif_pos c]
 have good(t:Row B p) (u:t∈(rows B p).filter (λt=>Dc (tag B p t))):0 < wt B p t ∧zS (C22 (qB p)):=by
  obtain⟨o,hv⟩:=bB.mp u;obtain⟨z,hz,he,J,hJ,ha,w⟩:=Pq o;rw[ha] at hv;obtain⟨a,k⟩:=BK.MX p d z hz he J hJ hv;exact⟨w a,k⟩
 constructor
 ·intro A;obtain⟨t,u,_⟩:=exists_ne_zero_of_sum_ne_zero A;exact(good t u).2
 rintro⟨s⟩
 obtain⟨l,hl⟩:=hC p b c;let L:C9 (qB p):=⟨l,hl⟩;obtain⟨o,⟨e⟩⟩:=AI.FD (BS L s.1) (Kv L _);let z:Item p:=⟨45,o,l⟩
 have heq(a:(qB p)ˣ):AA.AX _ p z.obj a=qD {j// Bp L j=a}+(if a=1 then 1 else 0):=by
  rw[←QN L s.1];exact(@AA.ES _ _ _ z.obj.out.1.2 p _ (BS L s.1) (AA.AG z.obj.out) e.1 e.2 a).symm
 obtain⟨t,g,u⟩:=LW hB z ⟨hl.1.injective,λi=>(heq _).trans (LT L i),λa g=>(heq _).trans (Nl L a g)⟩ rfl hl.1
 exact(sum_pos (λi e=>(good i e).1) ⟨t,bB.mpr ⟨g,u.symm ▸ (Pu (z:=z) (h:=hl) (s:=s.1) e d).mpr s.2⟩⟩).ne'
end Q0
section

-- The arithmetic contradiction now needs only the bound Ar.GK.
lemma failure_of_tail(j:Ar.GK):EventualFailure:=RN (M15 j) Q0.A12
end
end

-- Prove the bound by encoding groups and counting the possible data.
namespace CycRk
variable{W Y:Type*}[qN W][qW Y]
lemma R12(p:qF)[Qp p][qZ (qB p) Y]{d:W->Y}(k:∀v w,d (v*w)=d v+d w){v:W}(o:v∈GrF W):d v=0:=by
 by_contra i;let h:d v∉(⊥ :qG (qB p) Y):=i;obtain⟨f,b,_⟩:=kS h;let q:W→*qE (qB p):=
  MonoidHom.mk' (λx=>uU (f (d x)))
   (λx y=>qC uU ((qC f (k x y)).trans (vM f _ _)))
 let m:qR (qD (qE (qB p))).Prime:=by simp_all
 let j:vA q:=by apply jW.mp;apply q.range.eq_bot_or_eq_top_of_prime_card.resolve_left;intro c;let a:q v∈q.range:=⟨v,rfl⟩;rw[c] at a;exact b (qC uA (show q v=1 from a))
 let e:IsCoatom (⊥ :qA (qE (qB p))):=
  ⟨bot_ne_top,λH u=>H.eq_bot_or_eq_top_of_prime_card.resolve_left u.ne'⟩;let g:q v=1:=frattini_le_coatom (Subgroup.isCoatom_comap_of_surjective j e) o;exact b (qC uA g)
end CycRk
section
namespace Pivot
open Recon Subgroup
open scoped Classical commutatorElement
variable{s b w d p n m:qF}{G H:Type*}[qN G][qN H]
private lemma rule(X:qP s->G)(v:qP b->G)(P Q:qP b->qP s)(k:∀l,v l=⁅X (P l),X (Q l)⁆)(d:∀i j,⁅X i,X j⁆∈closure (zJ v))(g:∀j l,j<=l->zC (X (P j)) (v l)∧zC (X (Q j)) (v l)):∀l i,zC (X i) (v l):=by
 let D:=closure (zJ v)
 let h(x:G)(o:∀l,zC x (v l))(z:G)(m:z∈D):zC x z:=by apply Commute.symm;apply bY.mp;refine(show D<=fB {x} from(yG _).mpr ?_) m;rintro _ ⟨l,rfl⟩;exact bY.mpr (o l).symm
 let w(j l:qP b)(n:j<=l):zC (v j) (v l):=by rw[k j,fF];let⟨a,c⟩:=g j l n;exact((a.mul_left c).mul_left a.inv_left).mul_left c.inv_left
 let q(x:G)(o:x∈D)(z:G)(m:z∈D):zC x z:=by
  apply h _ _ _ m;intro l;apply Commute.symm;apply h _ _ _ o;intro j;rcases le_total l j with n|n
  ·exact w l j n
  ·exact(w j l n).symm
 intro l
 induction l using WellFoundedLT.induction with
 |ind j f=>
  intro i
  let y(l):zC (X (P j)) (v l)∧zC (X (Q j)) (v l):=by grind only
  let e:=NG (X i) (X (P j)) (X (Q j));let r:=d i (P j);let t:=d i (Q j);let u:=d (P j) (Q j);rw[(h _ (λl=>(y l).1) _ t).eq,fI,
   (h _ (λl=>(y l).2) _ r).eq,fI,
   (q _ r _ t).eq,(q _ (D.mul_mem t r) _ u).eq,qS (_*_*_⁻¹)] at e;rw[k j];exact(mul_inv_eq_iff_eq_mul.mp (mul_right_cancel e.symm))
private lemma lift[qI G](X:qP s->G)(v:qP w->G) (P Q:qP b->qP s) (hb:b<=w) (k:∀l,v (l.castLE hb)= ⁅X (P l),X (Q l)⁆) (c:∀i j,⁅X i,X j⁆∈tail v 0) (d:∀i j,b<=j.1→ ⁅X i,v j⁆∈tail v b)
  (g:∀j l,j<=l→ ⁅X (P j),v (l.castLE hb)⁆∈tail v b ∧⁅X (Q j),v (l.castLE hb)⁆∈tail v b):∀i j,⁅X i,v j⁆∈tail v b:=by
 let S:=tail v b;let K:qA G:=Subgroup.normalizer S
 have hX(i):X i∈K:=by
  apply mem_normalizer_iff_map_conj_eq.mpr
  refine uL ?_ (WM (f:=(cT (X i)).toMonoidHom) (cT _).injective).ge
  rintro _ ⟨_,a,rfl⟩;apply H3 _ a
  rintro _ ⟨j,hj,rfl⟩;exact d i j hj
 have hV(j):v j∈K:=by
  by_cases h:j.1 < b
  ·rw[show v j=_ from k ⟨j.1,h⟩]
   exact wG _ (uP (hX _) (hX _))
  exact le_normalizer (Cf (not_lt.mp h))
 let N:=S.subgroupOf K
 let m:N.Normal:=by infer_instance
 let q:=kM N;let Y (i):=q ⟨X i,hX i⟩;let Z (j):=q ⟨v j,hV j⟩;let z:=Z∘yD hb
 have hZ(j):z j= ⁅Y (P j),Y (Q j)⁆ :=by exact qC q (qV (k j))
 have hQ(i j):zC (Y i) (Z j) ↔ ⁅X i,v j⁆∈S:=by
  rw[←fX];rw[←fE];exact yF _
 have hc'(i j):⁅Y i,Y j⁆∈uH (zJ z):=by
  let T:=(uH (zJ z)).comap q
  have h:tail v 0<=T.map K.subtype:=by
   rw[CE];apply(yG _).mpr;rintro _ ⟨l,rfl⟩;refine⟨⟨v l,hV l⟩,?_,rfl⟩;change Z l∈uH (zJ z)
   by_cases n:l.1 < b
   ·exact uF ⟨⟨l.1,n⟩,rfl⟩
   have r:Z l=1:=(yF _).mpr (show v l∈S from Cf (not_lt.mp n));rw[r];exact one_mem _
  obtain⟨t,ht,he⟩:=h (c i j);rw[←fE,←show t= ⁅(⟨X i,hX i⟩:K),⟨X j,hX j⟩⁆ from qV he];exact ht
 have e:=rule Y z P Q hZ hc' (λj l h=>
  ⟨(hQ _ _).mpr (g _ _ h).1,(hQ _ _).mpr (g _ _ h).2⟩)
 intro i j
 by_cases h:j.1 < b
 ·exact(hQ _ _).mp (e ⟨j.1,h⟩ i)
 exact d i j (not_lt.mp h)
lemma G9{L:Type*}[zS L][qI G][Qp p] (d:jL p G) (c:L->L->G) {C W:qA G} (v:∀i j,c i j∈W) (m:C<=W) (gen:∀K:qA G,C<=K->(∀y z,c y z∈K)->W<=K) (h:qD W<=p^b*qD C):
  ∃P Q:qP b->L,C⊔uH (zJ (λj=>c (P j) (Q j)))=W:=by
 induction b generalizing C with
 | zero=>
  refine⟨wV,wV,?_⟩;rw[kP,zY] at h;rw[uL m h];simp
 | succ b ih=>
  by_cases f:W<=C
  ·obtain⟨z⟩:= ‹zS L›
   refine⟨λ_=>z,λ_=>z,jM (sup_le m ((yG _).mpr ?_)) (f.trans le_sup_left)⟩;rintro _ ⟨j,rfl⟩;exact v _ _
  obtain⟨r,s,a⟩:=not_forall.mp (mt (gen C jT) f) |>.imp λ_ h=>not_forall.mp h
  let B:=C⊔uH {c r s}
  have lt:C < B:=lt_of_le_of_ne le_sup_left λe=>a
   (e.ge (show c r s∈B from mem_sup_right (uF (Set.mem_singleton _))))
  have o:p*qD C<=qD B:=by
   obtain⟨i,g⟩:=kA.mp (d.to_subgroup C);obtain⟨j,k⟩:=kA.mp (d.to_subgroup B);have e:=Subgroup.card_lt_of_lt lt;rw[g,k] at e;rw[g,k,←xG]
   exact vL (qU:p.Prime).pos ((ZD (qU:p.Prime).one_lt).mp e)
  rw[vI,qS] at h;have l:B<=W:=sup_le m ((yG _).mpr (Set.singleton_subset_iff.mpr (v _ _)))
  obtain⟨y,z,a⟩:=ih l (λK h=>gen K (lt.le.trans h)) (h.trans (uZ _ o))
  refine⟨TG r y,TG s z,?_⟩
  rw[Fin.range_fin_succ,←Set.singleton_union,vY,←sup_assoc]
  rw[←a];congr 3
def Gen(p:qF)(x:qP s->G):=∀K:qA G,Ay p (qM G)<=K->(∀i j,⁅x i,x j⁆∈K)->qM G<=K
lemma C21[qI G][Qp p](d:jL p G) (x:qP s->G) (hb:b<=w) (o:qD (qM G)=p^w) (m:qD (Ay p (qM G))=p^(w-b)) (gen:Gen p x):∃(u:qP w->G) (P Q:qP b->qP s),Av p (qM G) u ∧tail u b=Ay p (qM G) ∧
   ∀j,u (j.castLE hb)= ⁅x (P j),x (Q j)⁆ :=by
 let W:=qM G;let C:=Ay p W;let c:=λi j=> ⁅x i,x j⁆;have n:C<=W:=Gx _ _;have hc(i j):c i j∈W:=uP (vV _) (vV _)
 have hcomm(g:G) {z:G} (r:z∈W):⁅g,z⁆∈C:=
  mem_sup_left (uP (vV _) r)
 have H:qD W<=p^b*qD C:=by rw[o,m,←zF,xV hb]
 obtain⟨P,Q,hPQ⟩:∃P Q:qP b->qP s,C⊔uH (zJ λj=>c (P j) (Q j))=W:=by
  cases gB (qP s) with
  | inl h=>
   have t:C=W:=jM n (gen C jT λj=>isEmptyElim j)
   have e:qD C=qD W:=by rw[t]
   rw[m,o] at e;have:=kE (qU:p.Prime).one_lt e
   have y:b=0:=by omega
   subst b
   exact⟨wV,wV,by simp[t]⟩
  | inr h=>exact G9 d c hc n gen H
 let _:=Lv p W
 obtain⟨v,hv⟩:=JO d m
 have step{r:qF} (z:qP r->G) (a:∀i,z i∈W):
   ∃u:qP (w-b+r)->G,Av p (C⊔uH (zJ z)) u∧tail u r=C∧
   ∀h:r<=w-b+r,∀i:qP r,u (i.castLE h)=z i:=by
  induction r with
  | zero=>exact⟨v,by simpa using hv,hv.generate,λ_ i=>wV i⟩
  | succ r ih=>
   obtain⟨u,h,t,l⟩:=ih (λi=>z i.succ) (λ_=>a _)
   refine⟨TG (z 0) u,?_,?_,?_⟩
   ·rw[Fin.range_fin_succ,←Set.singleton_union,vY,←zpowers_eq_closure,sup_comm (WR _),←sup_assoc]
    exact h.U21 (WJ (mem_sup_right (uF ⟨_,a 0,rfl⟩))) (λg=>WJ (hcomm _ (a _)))
   ·rw[GQ];simpa using t
   intro h i;cases i using Fin.cases with
   | zero=>rfl
   | succ j=>exact l (by omega) j
 have T:=step (λj=>c (P j) (Q j)) (λ_=>hc _ _)
 rw[hPQ,zW hb] at T
 obtain⟨u,h,t,l⟩:=T
 exact⟨u,P,Q,h,t,l hb⟩
variable[Qp p]
private abbrev Gp(p s w b:qF):=qP s->GR w b->qP p
private abbrev Pack(p s w b m:qF):=Gp p s (w-m) (b-m)×(Bo (m+1)->qP (w-b)->qP p×qP p)
private def get(a:Gp p s w b)(i:qP s)(j k:qF):qP p:=if h:j<k∧k<w∧b<=k then a i ⟨⟨⟨k,h.2.1⟩,⟨j,h.1⟩⟩,not_lt.mpr h.2.2⟩ else ⟨0,(qU:p.Prime).pos⟩
private def take(c:m<=b)(P Q:qP b->qP s)(a:Gp p s w b):Pack p s w b m:=
 (λi z=>get a i (z.1.2.1+m) (z.1.1.1+m),
  λ⟨l,j⟩ k=>
  let f (i):=get a i (l.1-1) (k.1+b)
  (f (P ⟨j.1,by omega⟩),f (Q ⟨j.1,by omega⟩)))
def AB(s w b m:qF):=2*b+s*((w-m).choose 2-(b-m).choose 2)+2*(m+1).choose 2*(w-b)
omit [Qp p] in
lemma S20(hb:b<=w)(j:s<=p):qD ((qP b->qP s)×(qP b->qP s)×Pack p s w b m)<=p^AB s w b m:=by
 simp only[Pack,Gp,jS,vJ,zK,FB,
  SP (Nat.sub_le_sub_right hb m)];refine jO (jJ j _) (jO (jJ j _) jT) |>.trans ?_;simp only[←sq p,←zF,←jY];apply le_of_eq;unfold AB;ring
lemma S22{a o:Gp p s w b}{P Q:qP b->qP s}{c:m<=b} (e:take c P Q a=take c P Q o) (i:qP s) (j k:qP w) (d:j < k) (g:¬k.1 < b) (v:m<=j.1 ∨ ∃l:qP b,l.1<=j.1∧(i=P l∨i=Q l)):
  a i ⟨⟨k,⟨j.1,d⟩⟩,g⟩=o i ⟨⟨k,⟨j.1,d⟩⟩,g⟩:=by
 let good:j.1 < k.1∧k.1<w∧b<=k.1:=⟨d,k.isLt,not_lt.mp g⟩
 by_cases h:m<=j.1
 ·let z:GR (w-m) (b-m):=⟨⟨⟨k.1-m,by omega⟩,⟨j.1-m,by dsimp;omega⟩⟩,by dsimp;omega⟩
  let t:=zB (zB (qC cK e) i) z
  simp[take,z,zW h,zW (show m<=k.1 by omega)] at t
  simp[get,dif_pos good] at t;exact t
 let⟨l,q,v⟩:=v.resolve_left h
 let u:Bo (m+1):=⟨⟨j.1+1,by omega⟩,⟨l.1,by dsimp;omega⟩⟩
 let y:qP (w-b):=⟨k.1-b,by omega⟩
 let t:=zB (zB (qC TL e) u) y;simp[take,u,y,zW (not_lt.mp g),TU.injEq] at t;simp[get,dif_pos good] at t
 rcases v with rfl|rfl
 ·exact t.1
 ·exact t.2
def Base(x:qP d->G)(u:qP w->G)(f:qP s->qP d)(P Q:qP b->qP s)(hb:b<=w):=∀j:qP b,u (j.castLE hb)=⁅x (f (P j)),x (f (Q j))⁆
private lemma LX[qI G][qI H]
  {x:qP d->G} {y:qP d->H} {u:qP w->G} {v:qP w->H}
  {f:qP s->qP d} {t V:FC p n d w w s b}
  {P Q:qP b->qP s} {N:m<=b} {hb:b<=w}
  (h:Ec jT f t x u) (O:Ec jT f V y v)
  (R:Base x u f P Q hb) (S:Base y v f P Q hb)
  (ec:t.2.2.1=V.2.2.1) (e:take N P Q t.2.2.2=take N P Q V.2.2.2):
  ∀i j,⁅(x (f i),y (f i)),(u j,v j)⁆ ∈ tail (λk=>(u k,v k)) j.1:=by
 let X:=λi=>(x (f i),y (f i));let z:=λj=>(u j,v j)
 let g (i:qP s) (j:qP w)
   (T:m<=j.1 ∨ ∃l:qP b,l.1<=j.1∧(i=P l∨i=Q l)):
   ⁅X i,z j⁆ ∈ tail z (max b j.1):=by
  let⟨a,J,r,B⟩:=h.action i j;let⟨F,K,D,C⟩:=O.action i j
  let E:a=F:=by
   funext k
   by_cases o:k.1 < max b (j.1+1)
   ·exact wW ((r k o).trans (D k o).symm)
   let c:j < k:=by omega
   let q:¬k.1 < b:=by omega
   rw[B k c q,C k c q];exact S22 e i j k c q T
  change (⁅x (f i),u j⁆, ⁅y (f i),v j⁆)∈ _;rw[J,K,←E,←Cu]
  exact K4 (λk o=>r k (by omega))
 let A (i j:qP d) (U:i < j):(⁅x i,x j⁆, ⁅y i,y j⁆)∈tail z 0:=by
  rw[h.comm _ _ U,O.comm _ _ U,ec,←Cu];exact K4 (λ_ h=>False.elim (Nat.not_lt_zero _ h))
 let L (i j):⁅X i,X j⁆ ∈ tail z 0:=by
  rcases lt_trichotomy (f i) (f j) with U|U|U
  ·exact A _ _ U
  ·simp[X,U]
  rw[←fJ];exact(tail z 0).inv_mem (A _ _ U)
 let M:=lift X z P Q hb (λl=>zI (R l) (S l)) L
  (λi j c=>Cw (TZ _ _) (g i j (Or.inl (N.trans c))))
  (λj l c=>⟨Cw (TZ _ _) (g _ _ (Or.inr ⟨j,c,Or.inl rfl⟩)),
   Cw (TZ _ _) (g _ _ (Or.inr ⟨j,c,Or.inr rfl⟩))⟩)
 intro i j
 rcases le_total j.1 b with h|h
 ·exact Cw h (M i j)
 exact Cw (le_max_right _ _) (g i j (Or.inl (N.trans h)))
lemma count{ι:Type*}[qI ι](G:ι->Type*)[∀i,qN (G i)][∀i,qI (G i)]
  (g:∀i,qJ (G i)) (x:∀i,qP d->G i) (u:∀i,qP w->G i)
  (f:qP s->qP d) (t:ι->FC p n d w w s b) (P Q:ι->qP b->qP s)
  (c:∀i,qD (G i)=p^n) (v:∀i,qD (qM (G i))=p^w)
  (o:∀i,uH (zJ (x i))= ⊤) (y:∀i,Av p (qM (G i)) (u i))
  (A:∀i,Gen p (x i ∘ f))
  (B:∀i,Ec jT f (t i) (x i) (u i)) {hb:b<=w}
  (D:∀i,Base (x i) (u i) f (P i) (Q i) hb)
  (E: ∀i j,(∃e:G i ≃* G j,∀z,e (g i z)=g j (e z))->i=j)
  (F:n+1<=p) (H:s<=p) (S:Set (Bo d->qP w->qP p))
  (J:∀i,(t i).2.2.1∈S) {M:qF} (N:qD S<=p^M) (O:m<=b):
  qD ι<=p^(d+(n*d+w*w+n*d)+M+AB s w b m):=by
 let T:=Dg p n d w×(qP w->qP w->qP p)×S×
  (qP b->qP s)×(qP b->qP s)×Pack p s w b m
 let r (i:ι):T:=((t i).1,(t i).2.1.1,⟨_,J i⟩,P i,Q i,take O (P i) (Q i) (t i).2.2.2)
 let Y(i j:ι) (e:r i=r j):∃e:G i ≃* G j,∀k,e (x i k)=x j k:=by
  simp only [r,T,TU.injEq] at e;let⟨R,C,N,F,X,a⟩:=e;let U:=qC jD N;rw[F,X] at a;let h:=D i;rw[F,X] at h;let K:=uH (x i '' zJ f)
  let q(l):x i (f l)∈K:=uF ⟨_,⟨l,rfl⟩,rfl⟩
  let A:=A i (⁅K,K⁆ ⊔ Ay p (qM (G i))) le_sup_right
   (λr t=>mem_sup_left (uP (q r) (q t)))
  obtain⟨e,o,_⟩:=SZ (c i) (c j) (v i) (o i) (o j)
   (y i) A (B i) (B j) R C U (LX (B i) (B j) h (D j) U a)
  exact⟨e,o⟩
 let V:qD T<=((p^d*p^(n*d))*(p^(w*w)*(p^M*p^AB s w b m))):=by
  rw[jS,jS,jS]
  refine jO ((M3 _ _ _ _).trans
   (kU _ (jJ F d))) (jO ?_ (jO N (S20 hb H)))
  simp only [vJ,zK,jY,le_refl]
 refine(M1 G x g r c o Y E).trans ((kU _ V).trans_eq ?_);simp only [zF]
 ac_rfl
lemma same{W:Type*}[qN W]{u:qF}{C:qA W}{z:qP u->W} (k:C⊔uH (zJ z)= ⊤) {f g:qJ W} (b:∀x∈C,f x=g x) (c:∀j,f (z j)=g (z j)):f=g:=by
 have l:⊤<=(f.toMonoidHom.eqLocus g.toMonoidHom):=by
  rw[←k];exact sup_le (λx h=>b x h) ((yG _).mpr λ_ ⟨i,h⟩=>h ▸ c i)
 exact kX λx=>l (vV x)
end Pivot
end
namespace D3
variable{ι:Type*}[qI ι]
lemma E9[zS ι]{Y:Type*}[qI Y](f:ι->Y){b:qF}(hb:qD Y<=b):∃i:ι,qD ι<=b*qD {j// f j=f i}:=by
 let _:=zU ι;let g:=xA f;let _:=zU (zJ f);let N(y:zJ f):=qD {j// g j=y};obtain⟨y,_,q⟩:=Finset.exists_max_image cS N Finset.univ_nonempty;let⟨i,o⟩:=y.2
 let k:qD ι<=b*N y:=by rw[zG (kQ g).symm,uR];refine(cY q).trans ?_;rw[wX,kH,fO,←jG];exact kU _ ((vD jD uT).trans hb)
 refine⟨i,k.trans (uZ _ (vD (λj=>⟨j.1,(qC jD j.2).trans o.symm⟩) ?_))⟩;exact λ_ _ e=>qV (qC (λz:{j// f j=f i}=>z.1) e)
end D3
section
namespace C7
open Module Recon
open scoped commutatorElement
section
variable(p:qF)(G:Type*)[qN G]
private def star:qA (qM G):=(Ay p (qM G)).subgroupOf (qM G)
private instance:(star p G).Normal:=(Lv p (qM G)).subgroupOf _
def W:=zQ (qM G⧸star p G)
abbrev S21:fT (qM G⧸star p G):={ (inferInstance:qN (qM G⧸star p G)) with
  mul_comm:=by
   intro u v;obtain⟨x,rfl⟩:=jV (star p G) u;obtain⟨y,rfl⟩:=jV (star p G) v;apply fL.mp;rw[←fE];apply(yF _).mpr;exact(show ⁅(⊤ :qA G),qM G⁆≤Ay p (qM G)
    from le_sup_left) (uP (vV x.val) y.2) }
instance:qW (W p G):=
 let _:=S21 p G
 inferInstanceAs (qW (zQ (qM G⧸star p G)))
instance [qI G]:qI (W p G):=inferInstanceAs (qI (zQ (qM G⧸star p G)))
def π {G:Type*}[qN G]:qM G→* qE (W p G):=
 kM (star p G)
lemma π_surjective:vA (π p (G:=G)):=
 jV _
lemma π_eq_one{G:Type*}[qN G](x:qM G):π p x=1↔ x.val∈Ay p (qM G):=
 yF x
instance:qZ (qB p) (W p G):=cN (λx=>by
  change (uU x)^p=1;let⟨y,j⟩:=π_surjective p G (.ofAdd x);rw[←j,←zD,π_eq_one];exact(show uH ((λz:G=>z^p) '' (qM G:Set G))≤
   Ay p (qM G) from le_sup_right)
    (uF ⟨y.val,y.2,rfl⟩))
lemma G22[Qp p][qI G]:qD (qM G)=p^vZ (qB p) (W p G)*qD (Ay p (qM G)):=by
 let h:=jK (K:=qB p) (V:=W p G);rw[vX] at h;rw[←h,uE (star p G)]
 exact qC (qD (W p G)* ·)
  (zG (Subgroup.subgroupOfEquivOfLe (Gx p (qM G))).toEquiv)
end
variable{G:Type*}[qN G]{p:qF}[Qp p][qI G](hG:jL p G)
def V (_:jL p G):=zQ (G⧸GrF G)
instance:qW (V hG):=
 let _:=Denom.Dd hG
 inferInstanceAs (qW (zQ (G⧸GrF G)))
instance:qZ (qB p) (V hG):=
 cN (λx=>Denom.E2 hG x.toMul)
instance:qI (V hG):=inferInstanceAs (qI (zQ (G⧸GrF G)))
lemma F22:qD (G⧸GrF G)=p^vZ (qB p) (V hG):=by let h:=jK (K:=qB p) (V:=V hG);rwa[vX] at h
def q (x:G):V hG:=wH (kM (GrF G) x)
omit [Qp p][qI G] in
lemma KG:vA (q hG):=jV _
def QY{Y:Type*}[qW Y][qZ (qB p) Y](f:G->Y) (j:∀x y,f (x*y)=f x+f y):V hG→ₗ[qB p] Y:=
 let u:=
  MonoidHom.mk' (λx=>uU (f x))
   (λx y=>qC uU (j x y))
 let v:=QuotientGroup.lift (GrF G) u
  (λ_ k=>qC uU (CycRk.R12 p j k))
 (vB (λx:V hG=>(v x.toMul).toAdd)
  (λx y=>qC uA (qT v x.toMul y.toMul))).toZModLinearMap p
section
variable(p:qF){H:Type*}[qN H]
def DL(x y:H):qM H:=⟨⁅x,y⁆,uP (vV _) (vV _)⟩
private def raw(x y:H):W p H:=(π p (DL x y)).toAdd
lemma No(x y z:H):raw p (x*y) z=raw p x z+raw p y z:=by

 rw[xC]
 change π p (DL (x*y) z)=π p (DL y z)*π p (DL x z)
 rw[←xO,←jN,←qT,←gG,←jN,←qT,π_eq_one]
 change ⁅x*y,z⁆ * ⁅x,z⁆⁻¹ * ⁅y,z⁆⁻¹∈ _
 rw[fH,fI]
 exact WJ (uP (vV x) (DL y z).2)
lemma LL(x y:H):raw p x y= -raw p y x:=by
 let a:DL x y=(DL y x)⁻¹:=
  qV (fJ y x).symm;unfold raw;rw[a,jN];rfl
lemma Y12(x y z:H):raw p x (y*z)=raw p x y+raw p x z:=by rw[LL,No,LL p y x,LL p z x,←neg_add,neg_neg]
end
def β:V hG→ₗ[qB p] V hG→ₗ[qB p] W p G:=
 QY hG (λx=>QY hG (raw p x) (Y12 p x)) (by
  intro x y;apply yO;intro u;obtain⟨z,rfl⟩:=KG hG u
  exact No p x y z)
lemma β_q(x y:G):β hG (q hG x) (q hG y)=(π p (DL x y)).toAdd:=rfl
def Pt:qA (qE (W p G)) ≃o qG (qB p) (W p G):=
 let _:qZ (qB p) (zQ (qE (W p G))):=
  inferInstanceAs (qZ (qB p) (W p G))
 Subgroup.toAddSubgroup.trans (wE p)
lemma full:xN (β hG) ⊤ ⊤ = ⊤ :=by
 let U:=xN (β hG) ⊤ ⊤;let S:=((Pt (p:=p) (G:=G)).symm U).comap (π p)
 let g:qM G<=S.map (qM G).subtype:=by
  apply jF.mpr;intro x _ y _;refine⟨DL x y,?_,rfl⟩
  exact Submodule.apply_mem_map₂ (β hG)
   (TY (x:=q hG x)) (TY (x:=q hG y))
 apply eq_top_iff.mpr;intro z _;let⟨a,e⟩:=π_surjective p G (.ofAdd z);let⟨b,c,f⟩:=g a.2;let d:b=a:=qV f;change (π p b).toAdd∈U at c;rwa[d,e] at c
variable{s d:qF}
def lift(v:Basis (qP d) (qB p) (V hG))(i:qP d):G:=(KG hG (v i)).choose
lemma Lj(v:Basis (qP d) (qB p) (V hG))(i:qP d):q hG (lift hG v i)=v i:=(KG hG (v i)).choose_spec
lemma β_lift(v:Basis (qP d) (qB p) (V hG))(i j:qP d):β hG (v i) (v j)=(π p (DL (lift hG v i) (lift hG v j))).toAdd:=by rw[← β_q,Lj,Lj]
lemma K17(v:Basis (qP d) (qB p) (V hG)):uH (zJ (lift hG v))= ⊤ :=by
 let _:=Denom.Dd hG;let _:qZ (qB p) (zQ (G⧸GrF G)):=inferInstanceAs (qZ (qB p) (V hG));rw[Denom.N4,Denom.JW p];change yH (qB p) (zJ (q hG∘lift hG v))= ⊤
 rw[show q hG∘lift hG v=v from funext (Lj hG v),v.span_eq]
lemma hspan(k:s<=d)(v:Basis (qP d) (qB p) (V hG)) (b:yH (qB p) (zJ λij:qP s×qP s=> β hG (v (ij.1.castLE k)) (v (ij.2.castLE k)))= ⊤):Pivot.Gen p (lift hG v∘yD k):=by
 intro K o q;let D:=K.subgroupOf (qM G);let U:=Pt (D.map (π p))
 let c: ⊤ ≤ U:=by
  rw[←b];apply Submodule.span_le.mpr;rintro _ ⟨⟨j,i⟩,rfl⟩;dsimp only;rw[β_lift];exact⟨_,q j i,rfl⟩
 intro x u;let z:qM G:=⟨x,u⟩;let g:π p z∈D.map (π p):=c (TY (x:=(π p z).toAdd));let⟨y,g,w⟩:=g
 let e:(y⁻¹*z).val∈Ay p (qM G):=by rw[← π_eq_one,qT,jN,w,jX]
 simpa using K.mul_mem (show y.val∈K from g) (o e)
end C7
end
section
namespace Isotr
open Module Finset
variable{K V W:Type*}[vE K][qW V][qZ K V][qW W][qZ K W][xZ K V][xZ K W]{a k n:qF}
lemma K12(f:V→ₗ[K] W)(U:qG K W):vZ K (U.comap f)+vZ K (vQ f)≤vZ K V+vZ K U:=by
 let b:vG f<=U.comap f:=by intro x o;rw[TB,vP.mp o];exact U.zero_mem
 let c:=(f.domRestrict (U.comap f)).finrank_range_add_finrank_ker;rw[LinearMap.ker_domRestrict,(Submodule.comapSubtypeEquivOfLe b).finrank_eq] at c
 let d:vQ (f.domRestrict (U.comap f))<=U:=by rintro _ ⟨x,rfl⟩;exact x.2
 let j:=Submodule.finrank_mono d;let k:=f.finrank_range_add_finrank_ker;omega
def image(β:V→ₗ[K] V→ₗ[K] W)(U:qG K V):=xN β U U
def live(β:V→ₗ[K] V→ₗ[K] W)(U:qG K V):=∃x∈U,∃y,β x y∉image β U
open Classical in
def Dy(β:V→ₗ[K] V→ₗ[K] W)(U:qG K V):qF:=if live β U then 0 else 1
open Submodule in
set_option maxHeartbeats 1000000 in
lemma extend[qI K](β:V→ₗ[K] V→ₗ[K] W)(j:xN β ⊤ ⊤ =⊤){s:qF}(k:∀U:qG K V,vZ K U<s->image β U≠⊤)(T:qG K V):s+vZ K (image β T)<=vZ K T+vZ K W+1:=by
 classical
 have:qI V:=modFin K;let _:=zU (qG K V);let Bad(U:qG K V):=
  vZ K U+vZ K W+Dy β U<s+vZ K (image β U);by_contra! h
 have ne:(cS.filter Bad).Nonempty:=by
  refine⟨T,TQ.mpr ⟨kV _,?_⟩⟩;unfold Bad Dy;split<;>omega
 obtain⟨U,hU,max⟩:=Finset.exists_max_image _ (λU=>vZ K (U:qG K V)) ne;have bad:=(TQ.mp hU).2;unfold Bad at bad;let D:=image β U;have dn:D≠⊤ :=k U (by have:=D.finrank_le;unfold D at this;omega)
 let E(x:V):=U⊔yH K {x};let B(x:V):=image β (E x);have incl(x:V):D<=B x:=map₂_le_map₂ le_sup_left le_sup_left;have mem(x:V):x∈E x:=mem_sup_right (wI (Set.mem_singleton _))
 have next(x:V)(d:x∉U):vZ K (B x)+Dy β U<=vZ K D+Dy β (E x):=by
  have a:vZ K (E x)=vZ K U+1:=finrank_sup_span_singleton d
  have g:¬Bad (E x):=λh=>by have b:=max (E x) (TQ.mpr ⟨kV _,h⟩);change vZ K (E x)<=_ at b;omega
  unfold Bad at g;unfold B D;omega
 have miss(L:qG K W)(h:L≠⊤):∃x y,β x y∉L:=by
  by_contra! e;exact h (top_unique (j▸(map₂_le.mpr (λx _ y _=>e x y):
   xN β ⊤ ⊤ ≤L)))
 have act:live β U:=by
  by_contra e;obtain⟨x,y,hy⟩:=miss D dn;have a:=next x (λm=>e ⟨x,m,y,hy⟩);rw[show Dy β U=1 from wT e] at a;by_cases m:β x y∈B x
  ·have g:=finrank_lt_finrank_of_lt (cM (incl x) (λf=>hy (f m)));unfold Dy at a;split at a<;>omega
  have l:live β (E x):=⟨x,mem x,y,m⟩;rw[show Dy β (E x)=0 from WE l] at a;have:=finrank_mono (incl x);omega
 obtain⟨x,d,y,hy⟩:=act
 have step(z:V)(v:β x z∉D):
   (∀t∈E z,∀q,β t q∈B z)∧vZ K (B z)=vZ K D+1:=by
  have a:=next z (λh=>v (apply_mem_map₂ β d h));have g:=finrank_lt_finrank_of_lt (cM (incl z)
   (λf=>v (f (apply_mem_map₂ β (mem_sup_left d) (mem z)))));unfold Dy at a;split_ifs at a with h₁ o h₃<;>try omega
  unfold live at o;push Not at o;exact⟨o,by omega⟩
 obtain⟨l,b⟩:=step y hy
 have un:B y≠⊤ :=k _ (by
  have a:vZ K (E y)=vZ K U+1:=
   finrank_sup_span_singleton λh=>hy (apply_mem_map₂ β d h);have c:=(B y).finrank_le;change vZ K U+vZ K W+Dy β U<s+vZ K D at bad;omega)
 have f(z:V)(v:β x z∉D)(q:V):β z q∈B y:=by
  obtain⟨c,a⟩:=step z v;have r:D<B z⊓B y:=cM (le_inf (incl z) (incl y))
   (λe=>v (e ⟨c x (mem_sup_left d) z,l x (mem_sup_left d) z⟩))
  have eq:B z⊓B y=B z:=eq_of_le_of_finrank_le inf_le_left
   (by have:=finrank_lt_finrank_of_lt r;omega)
  exact(show B z<=B y from inf_eq_left.mp eq) (c z (mem z) q)
 obtain⟨z,q,v⟩:=miss _ un;apply v;by_cases a:β x z∈D
 ·have e:=f (y+z) (by rw[vM];exact λm=>hy (by simpa using D.sub_mem m a)) q
  rw[vM,TA] at e;simpa using (B y).sub_mem e (l y (mem y) q)
 exact f z a q
def Aj:qF:=1000000000000000000
def kept(n s:qF):=s-(n/100000000000000000+4)
def idx{d:qF}(i:qP d):qP Aj:=⟨i.1 % Aj,ZQ _ (by unfold Aj;omega)⟩
lemma E22[qI K](β:V→ₗ[K] V→ₗ[K] W)(k:xN β ⊤ ⊤ =⊤){s d b:qF}(c:∀U:qG K V,vZ K U<s->image β U≠⊤)(v:qP d->V)(o:d<=n)(hb:vZ K W=b):kept n s<=b∧∃D:qP Aj×qP Aj->qG K W,(∀i,vZ K (D i)<=b-kept n s)∧∀i j,β (v i) (v j)∈D (idx i,idx j):=by
 let q:=n/Aj+1;let f(i:qP Aj)(j:qP q):=if h:i.1+Aj*j.1<d then v ⟨_,h⟩ else 0;let U i:=yH K (zJ (f i))
 let y(i:qP d):v i∈U (idx i):=by
  let e:(idx i).val+Aj*(i.1/Aj)=i.1:=Nat.mod_add_div _ _;refine wI ⟨⟨i.1/Aj,by unfold q Aj;omega⟩,?_⟩
  let g:(idx i).val+Aj*(i.1/Aj)<d:=e.trans_lt i.isLt;exact(dif_pos g).trans (qC v (wW e))
 let P(i:qP Aj×qP Aj):=U i.1⊔U i.2;let h(i):vZ K (U i)<=q:=by simpa[Set.finrank,U] using finrank_range_le_card (R:=K) (f i)
 let w(i):vZ K (image β (P i))+kept n s<=b:=by
  let e:=extend β k c (P i);let a:vZ K (P i)<=q+q:=
   (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (kN (h _) (h _));let t:q+q+1<=n/100000000000000000+4:=by unfold q Aj;omega
  have:=(image β (P i)).finrank_le;unfold kept;omega
 let u:=w (⟨0,by unfold Aj;omega⟩,⟨0,by unfold Aj;omega⟩)
 exact⟨by omega,λi=>image β (P i),λi=>by dsimp only;have:=w i;omega,
  λi j=>Submodule.apply_mem_map₂ β (Submodule.mem_sup_left (y _))
   (Submodule.mem_sup_right (y _))⟩
lemma Ni(U:qG K V){d h:qF}(j:vZ K V=d)(k:h<=d)(u:Basis (qP h) K U):∃b:Basis (qP d) K V,∀i:qP h,b (i.castLE k)=(u i:V):=by
 let⟨T,o⟩:=U.exists_isCompl
 let c:h+vZ K T=d:=by let eq:=(Submodule.finrank_add_eq_of_isCompl o).trans j;rwa[finrank_eq_card_basis u,wB] at eq
 let e:=
  finSumFinEquiv.trans (finCongr c);let b:=(((u.prod (finBasis K T)).map (U.prodEquivOfIsCompl T o)).reindex e);refine⟨b,?_⟩
 let g:∀i:qP h,e.symm (i.castLE k)=Sum.inl i:=λi=>
  e.symm_apply_eq.mpr (by apply wW;rfl)
 intro i;simp[b,g,Submodule.coe_prodEquivOfIsCompl']
lemma Nm(U:qG K V){d:qF}(j:vZ K V=d)(k:vZ K U<=d):∃b:Basis (qP d) K V,yH K (zJ λi:qP (vZ K U)=>b (i.castLE k))=U:=by
 let⟨b,c⟩:=Ni U j k (finBasis K U);refine⟨b,?_⟩;let e:(λi:qP (vZ K U)=>b (i.castLE k))=
   jD∘(finBasis K U):=funext c;rw[e,wQ];exact(Submodule.span_val_image_eq_iff U _).mpr (finBasis K U).span_eq
omit [xZ K W] in
lemma T12(β:V→ₗ[K] V→ₗ[K] W)(k:xN β ⊤ ⊤ = ⊤) {d:qF} (c:vZ K V=d):∃(s:qF) (g:s<=d) (b:Basis (qP d) K V),yH K (zJ λij:qP s×qP s=> β (b (ij.1.castLE g)) (b (ij.2.castLE g)))= ⊤ ∧
   ∀U:qG K V,vZ K U < s->xN β U U≠ ⊤ :=by
 classical
 have h:∃t:qF,∃U:qG K V,vZ K U=t∧xN β U U= ⊤ :=
  ⟨_,⊤,rfl,k⟩
 obtain⟨U,hU,hβ⟩:=Nat.find_spec h;have g:=U.finrank_le.trans_eq c;obtain⟨b,hb⟩:=Nm U c g;refine⟨_,g,b,?_,?_⟩
 ·rw[←hb,Submodule.map₂_span_span] at hβ
  rw[←hβ];congr 1;ext w;simp only [Set.mem_range,Set.mem_image2,Prod.exists,exists_exists_eq_and]
 ·intro T hT he
  exact(Nat.find_min h (hT.trans_eq hU)) ⟨T,rfl,he⟩
end Isotr
end
namespace G7
def first{d:qF}(t:Recon.Bo d):qP d:=⟨t.2.1,gF t.2.isLt t.1.isLt⟩
end G7
section
namespace EW
open Module Recon Finset
open scoped Classical commutatorElement
variable{p n d w s b:qF}[Qp p]
def head(z:qP w->qP p):qP w->qB p:=λj=>((z j).val:qB p)
open Isotr
def low(p d w s:qF)[Qp p]:Set (Bo d->qP w->qP p):={c|∃D:qP Aj×qP Aj->qG (qB p) (qP w->qB p),(∀i,vZ (qB p) (D i)<=w-s)∧∀t,head (c t)∈D (idx (G7.first t),idx t.1)}
lemma X19(p d w s:qF)[Qp p]:qD (low p d w s)<=p^((w-s)*d.choose 2+w*w*(Aj*Aj)):=by
 rcases gB (low p d w s) with e|e
 ·simp
 let W:=qP w->qB p;let K:=qG (qB p) W;let H:=qE W;let k:qD H=p^w:=by rw[zG uA,vJ,vX,zK]
 let c:qD K<=p^(w*w):=by
  let f:K->qA H:=λU=>U.toAddSubgroup.toSubgroup
  let j:vN f:=by intro U V h;ext v;exact SetLike.ext_iff.mp h (uU v)
  exact(vD f j).trans (Denom.MQ k)
 choose D q h using λx:low p d w s=>x.2
 let⟨a,u⟩:=D3.E9 D (b:=p^(w*w*(Aj*Aj))) (by
  rw[vJ,jS,zK,jY _ (w*w)];exact jJ c (Aj*Aj))
 let I:={x// D x=D a};let B(t:Bo d):=D a (idx (G7.first t),idx t.1)
 let g(x:I)(t:Bo d):B t:=⟨head (x.val.val t),by
  let eq:=h x.val t;rw[x.2] at eq;exact eq⟩
 let inj:vN g:=by
  intro x y e;apply qV;apply qV;funext t i;let o:=zB (qC jD (zB e t)) i;change ((x.val.val t i).val:qB p)=((y.val.val t i).val:qB p) at o;apply wW;simpa only[ZMod.val_natCast,Nat.mod_eq_of_lt (x.val.val t i).isLt,
   Nat.mod_eq_of_lt (y.val.val t i).isLt] using qC ZMod.val o
 refine u.trans ((uZ _ (vD g inj)).trans ?_);rw[xC,zF,wO];apply uZ;refine(Finset.prod_le_prod' (λt _=>show qD (B t)<=p^(w-s) from ?_)).trans_eq ?_
 ·rw[jK (K:=qB p),vX];exact vL (qU:p.Prime).pos (q a _)
 rw[prod_const,kH,←jG,FB,jY]
variable{G:Type*}[qN G][qI G]{W:Type*}[qW W][qZ (qB p) W]
private lemma projection(o:qM G→*qE W)(j:vA o)(k:qD (qM G)=p^w){u:qP w->G}(b:Av p (qM G) u):∃F:(qP w->qB p)→ₗ[qB p] W,vA F∧∀(x:qM G)(a:qP w->qP p),x.val=word (m:=λ_=>p) u a->(o x).toAdd=F (head a):=by
 let v(i:qP w):qM G:=
  ⟨u i,b.generate▸Cf (uC i.1)⟩;let F:=(yA (qB p) (qP w)).constr (qB p)
  (λi=>(o (v i)).toAdd)
 let q(x:qM G)(a:qP w->qP p)
   (c:x.val=word (m:=λ_=>p) u a):(o x).toAdd=F (head a):=by
  let d:x=word (m:=λ_=>p) v a:=
   qV (c.trans (El (qM G).subtype v a).symm);rw[d,El,word,←Fin.prod_univ_def,toAdd_prod];simp[toAdd_pow,←zV (R:=qB p),F,
   Basis.constr_apply_fintype,Pi.basisFun_equivFun];rfl
 refine⟨F,?_,q⟩;intro y;let⟨x,c⟩:=j (.ofAdd y);let⟨e,t⟩:=b.FK (qU:p.Prime).pos k;obtain⟨a,rfl⟩:=e.surjective x;exact⟨head a,(q (e a) a (t a)).symm.trans (qC uA c)⟩
open Isotr
def Fits(G:Type*)[qN G](p n d w b s:qF)[Qp p](j:s<=d):Prop:=
 ∃(x:qP d->G) (u:qP w->G)
  (t:FC p n d w w s b),
  uH (zJ x)= ⊤ ∧ Av p (qM G) u ∧
  (∃(P Q:qP b->qP s) (hb:b<=w),Pivot.Base x u (yD j) P Q hb) ∧
  Pivot.Gen p (x ∘ yD j) ∧
  Ec jT (yD j) t x u ∧
  kept n s<=b∧t.2.2.1∈low p d w (kept n s)
lemma Eu(c:qD G=p^n) (o:qD (G⧸GrF G)=p^d) (m:qD (qM G)=p^w) (r:qD (Ay p (qM G))=p^(w-b)) (hb:b<=w) (y:d<=n):∃s a,Fits G p n d w b s a:=by
 let z:=kD c;let A:=(qU:p.Prime).one_lt
 let B:vZ (qB p) (C7.V z)=d:=
  kE A ((C7.F22 z).symm.trans o)
 let D:vZ (qB p) (C7.W p G)=b:=by
  let h:=C7.G22 p G;rw[m,r,←zF] at h;have:=kE A h;omega
 let⟨s,a,v,M,L⟩:=T12 (C7.β z) (C7.full z) B;let⟨h,U,C,Y⟩:=E22 (C7.β z) (C7.full z) L v y D;let x:=C7.lift z v;let E:=C7.K17 z v
 let H:=C7.hspan z a v M;let⟨u,P,Q,l,S,X⟩:=Pivot.C21 z (x∘yD a) hb m r H
 let N(g:G) (k:qP w):⁅g,u k⁆∈tail u b:=by
  rw[S]
  exact WJ (uP (vV g)
   (show u k∈qM G from l.generate ▸ Cf (uC _)))
 let⟨t,f⟩:=D25 (b:=b) z c m E l jT (yD a)
  (λ_ j _ R=>False.elim (not_le.mpr j.isLt R)) (λi j=>N _ _)
 let⟨F,K,q⟩:=projection (C7.π p) (C7.π_surjective p G) m l;refine⟨s,a,x,u,t,E,l,⟨P,Q,hb,X⟩,H,f,h,λi=>(U i).comap F,?_,?_⟩
 ·intro i
  let e:=K12 F (U i);rw[LinearMap.range_eq_top.mpr K,finrank_top,D,finrank_pi,wB] at e;have:=C i;dsimp only;omega
 rintro⟨j,i⟩;rw[TB];let eq:=Y (G7.first ⟨j,i⟩) j;rw[C7.β_lift z,q _ _ (f.comm _ _ i.isLt)] at eq;exact eq
end EW
end
namespace Kj
open Finset Recon Tail Pivot
open scoped commutatorElement
variable{n A d w b s p:qF}{δ:qL}
open Isotr EW
def AQ(n d w b s r:qF):qF:=1+(d+(n*d+w*w+n*d)+((w-r)*d.choose 2+w*w*(Aj*Aj))+AB s w b (r/2))
lemma R20(h:Size n d w δ)(j:1<=(n:qL)):1+((d:qL)+(n*d+w*w+n*d))<=5*(n:qL)^2:=by
 nlinarith only [h.d0,h.w0,h.d_le,h.w_le,j]
lemma B17(h:Size n d w δ) (j:s<=d) (hb:b<=w) (k:s<=b) (c:1<=(n:qL)):(AB s w b (s/2):qL)≤(s:qL)*(AP w-AP b)-((w:qL)-b)*(s^2/4)+10*(n:qL)^2:=by
 let m:=s/2
 have g:m<=b:=by omega
 have e:0<=(s:qL)-2*m:=fY.mpr (by exact_mod_cast (show 2*m<=s by omega))
 have v:(s:qL)-2*m<=5:=sub_le_iff_le_add.mpr (by exact_mod_cast (show s<=5+2*m by omega))
 have o:(w:qL)<=n:=h.w_le;have i:(s:qL)<=n:=(WU.mpr j).trans h.d_le
 have r:(b:qL)<=w:=by exact_mod_cast hb
 have t:((s:qL)-2*m)^2/4+m<=8*n:=by
  linarith only [fM (by linarith only [e]:0<=(s:qL)-2*m) v 2,
   c,i,e]
 have u:=fR (show(w:qL)-b<=n by linarith only [o,uK (α:=qL) b])
  t (by positivity) h.Bj
 change (AB s w b m:qL)<=_;unfold AB AP
 simp only [uM,vF,cZ,uN (xX 2 (Nat.sub_le_sub_right hb m)),
  uD,uN g,uN (g.trans hb),uN hb,wY]
 linarith only [u,qO c h.Bj,r,o]
private lemma cost(h:Size n d w δ)(j:1<=(n:qL)) (k:¬CQ n d w δ∨d<=200*(kept n s:qL)) (c:s<=d) (hb:b<=w) (g:kept n s<=b):Ba A AT n (AQ n d w b s (kept n s)):=by
 let r:=kept n s;have v:r<=s:=xS _ _;have o:=v.trans c;have i:=B17 h o hb g j
 have z:((s-r:qF):qL)<=n/100000000000000000+4:=by
  have t:100000000000000000*((s-r:qF):qL)<=n+400000000000000000:=by
   exact_mod_cast (show 100000000000000000*(s-r)<=n+400000000000000000 by unfold r kept;omega)
  linarith only [t]
 have B:((((w-r/2).choose 2-(b-r/2).choose 2):qF):qL)<=(n:qL)^2:=by
  refine xY (WU.mpr ((xS _ _).trans (xX _ (xS w (r/2))))) ?_;rw[uD];linarith only [fM h.w0 h.w_le 2,h.w0,fD (n:qL)]
 have D:=fR z B (by positivity) (by positivity)
 apply Ba.sims h k (uK r) (by exact_mod_cast o)
  (uK b) (by exact_mod_cast hb) (by exact_mod_cast g)
 change (AQ n d w b s r:qL)<=_;rw[AQ];unfold AB at i ⊢
 rw[uN v] at D
 simp only [uM,vF,wY,uN (show r<=w from g.trans hb),uD] at i ⊢
 unfold L8 AP AT Aj;unfold AP at i;push_cast
 linarith only [D,i,R20 h j,fD (n:qL),fM h.w0 h.w_le 2]
end Kj
section
namespace BU
open Module
variable{p n:qF}[Qp p]{G:Type*}[qN G]
variable{V C:Type*}[qW V][qW C][qZ (qB p) V][qZ (qB p) C]
lemma e_le[qI G][qI V](g:qJ G)(a:(qB p)ˣ) (π:G→* qE V) (P:V ≃ₗ[qB p] V) (j:vA π) (k:∀x,(π (g x)).toAdd=P (π x).toAdd):vZ (qB p) (vG (P.toLinearMap-(a:qB p)•uS))<=Top.e p g a:=by
 let T:=P.toLinearMap-(a:qB p)•uS;let U:=vQ T
 let q:=U.mkQ ∘ uA ∘ π
 have c:vA q:=U.mkQ_surjective.comp (uA.surjective.comp j)
 have d(x:G):q (g x)=(a:qB p)•q x:=by
  simp only [q,xF,k];rw[←uJ,←gE,←yJ];apply(wR _).mpr
  exact⟨(π x).toAdd,rfl⟩
 let f:(V⧸U→+qB p)→{χ:G->qB p// Top.B8 p g a χ}:=λr=>
  ⟨r∘q,λx y=>by simp[q],λx=>by rw[xF,d];exact uJ (r.toZModLinearMap p) _ _⟩
 let _:qI (V⧸U):=Finite.of_surjective _ c
 have h:=vD f (λr s e=>uQ λx=>by obtain⟨y,rfl⟩:=c x;exact zB (qC jD e) y)
 rw[(Top.Q16 p).1,jK (K:=qB p),vX,Top.Hi,kO (qU:p.Prime).one_lt] at h
 have i:=T.finrank_range_add_finrank_ker;have m:=U.finrank_quotient_add_finrank
 change vZ (qB p) (vG T)<=_
 unfold U at h m;omega
open AA CM
def An(p:qF)(G:Type*)[qN G]:qA G where
 carrier:={x|x∈qM G∧x∈vK G∧x^p=1}
 one_mem':=⟨kL _,kL _,WG _⟩
 mul_mem':=by
  rintro x y ⟨c,a,b⟩ ⟨g,d,f⟩;let e:zC x y:=qQ.mp d x
  exact⟨Subgroup.mul_mem _ c g,Subgroup.mul_mem _ a d,
   by rw[e.mul_pow,b,f,zY]⟩
 inv_mem':=by simp_all
omit [Qp p] in
lemma Co{x:G}:x∈An p G↔x∈qM G∧x∈vK G∧x^p=1:=Iff.rfl
instance (p:qF):(An p G).Normal:=Subgroup.normal_of_le_center λ_ h=>h.2.1
lemma Gw[qI G](j:jL p G):qM G<=GrF G:=by
 apply jF.mpr;intro x _ y _;simpa only[fF,fV,qS] using
  (Denom.Fo j x y).2
lemma JN[qI G](j:jL p G):An p G<=GrF G:=λ_ k=>Gw j (Co.mp k).1
abbrev Vec(p d:qF):=qP d->qB p
def H14{U:Type*}[qW U][qZ (qB p) U][qI U]{m:qF}(j:vZ (qB p) U=m):qE U≃*qE (Vec p m):=uB (finBasisOfFinrankEq (qB p) U j).equivFun.toAddEquiv
def Gi{H:Type*}[fT H][qI H]{m:qF}(j:∀x:H,x^p=1)(k:qD H=p^m):H≃*qE (Vec p m):=by
 let _:qZ (qB p) (zQ H):=cN (λu=>j u.toMul);let _:qK (zQ H):=zU _
 let b:vZ (qB p) (zQ H)=m:=by let h:=Module.card_eq_pow_finrank (K:=qB p) (V:=zQ H);rw[ZJ,←jG] at h;exact kE (qU:p.Prime).one_lt (h.symm.trans k)
 exact H14 (U:=zQ H) b
def B19(p:qF)[Qp p]{U:Type*}[qW U][qZ (qB p) U](g:qJ (qE U)):U ≃ₗ[qB p] U:=LinearEquiv.ofBijective ((vB (λx:U=>(g (.ofAdd x)).toAdd) (λx y=>qC uA (qT g (.ofAdd x) (.ofAdd y)))).toZModLinearMap p) (show cP g from g.bijective)
def Fd[qI G](h:jL p G)(g:qJ G):C7.V h≃ₗ[qB p] C7.V h:=
 B19 p (U:=C7.V h) (yT _ _ g (cR.mp frattini_characteristic g))
def pr[qI G](h:jL p G):G→* qE (C7.V h):=kM (GrF G)
lemma KF[qI G](h:jL p G)(g:qJ G)(x:G):(pr h (g x)).toAdd=Fd h g (pr h x).toAdd:=rfl
def Ae(g:qJ G)(a:(qB p)ˣ)(f:qE C→* G):qG (qB p) C:=
 let _:qZ (qB p) (zQ (qE C)):=inferInstanceAs (qZ (qB p) C)
 wE p ((Top.C p g (a^2)).comap f).toAddSubgroup
lemma K15[qI G][qI C](g:qJ G)(a:(qB p)ˣ) (f:qE C→* G) (k:vN f):vZ (qB p) (Ae g a f)<=kB p (qD (Top.C p g (a^2))):=by
 let j:Ae g a f->Top.C p g (a^2):=λv=>⟨_,v.2⟩;let c:vN j:=λ_ _ h=>qV (uU.injective (k (qC jD h)));let h:=TJ (b:=p) (vD j c)
 rwa[jK (K:=qB p),vX,xL (qU:p.Prime).one_lt] at h
end BU
end
section
namespace DH
open Module Submodule
variable{K V C:Type*}[vE K][qW V][qZ K V][qW C][qZ K C]
def AP{m:qF}(P:V ≃ₗ[K] V)(v:qP m->V):qP m ⊕ qP m->V:=wS v (P∘v)
section
variable{m:qF}(P:V ≃ₗ[K] V)
def Dp(v:qP m->V):=yH K (zJ (AP P v))
lemma NU(v:qP m->V)(i:qP m):(Dp P v).mkQ (v i)=0∧(Dp P v).mkQ (P (v i))=0:=⟨(wR _).mpr (wI (show v i∈zJ (AP P v) from⟨.inl i,rfl⟩)),(wR _).mpr (wI (show P (v i)∈zJ (AP P v) from⟨.inr i,rfl⟩))⟩
lemma Q17{v:qP m->V}(k:fC K (AP P v))(x:V)(d:fC K ![(Dp P v).mkQ x,(Dp P v).mkQ (P x)]):fC K (AP P (TG x v)):=by
 apply yM.mpr;intro c q i;let a:=c∘Sum.inl;let b:=c∘Sum.inr;rw[kW] at q;let w:qP (m+1)->V:=TG x v;change (∑i,a i•w i)+(∑i,b i•P (w i))=0 at q;unfold w at q;simp only[Fin.sum_univ_succ (n:=m),WN,yZ] at q;let g:=qC (Dp P v).mkQ q;simp only[wU,vM,map_sum,uJ,λi=>(NU P v i).1,
  λi=>(NU P v i).2,smul_zero,Finset.sum_const_zero,jB] at g;let⟨o,hb⟩:=LinearIndependent.pair_iff.mp d (a 0) (b 0) g;rw[o,hb,cV,cV,yY,yY] at q
 let e:=yM.mp k
  (wS (a∘Fin.succ) (b∘Fin.succ)) (by rw[kW];exact q)
 rcases i with i|i
 ·exact Fin.cases (motive:=λj=>a j=0) o (λj=>e (.inl j)) i
 ·exact Fin.cases (motive:=λj=>b j=0) hb (λj=>e (.inr j)) i
lemma FA{W:Type*}[qW W][qZ K W][xZ K W](q t:V→ₗ[K] W)(j:vA q)(k:2<=vZ K W)(h:∀x,¬fC K ![q x,t x]):∃a:K,∀x,t x=a•q x:=by
 let⟨s,Y⟩:=q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr j);let w(y:W):q (s y)=y:=xI Y y
 let c:∀y,¬fC K ![y,(t.comp s) y]:=by intro y;simpa[w,LinearMap.comp_apply] using h (s y)
 let⟨a,X⟩:=LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent c;let p(y:W):t (s y)=a•y:=xI X y
 let d:∀u,q u=0->t u=0:=by
  intro u B;by_contra l
  let g:(K ∙ t u)≠⊤ :=by intro e;let v:=finrank_span_singleton (K:=K) l;rw[e,finrank_top] at v;omega
  obtain⟨y,_,U⟩:=SetLike.exists_of_lt (lt_top_iff_ne_top.mpr g);let o:y≠0:=λr=>U (r.symm▸(K ∙ t u).zero_mem);let i:=h (s y+u);rw[vM,w,B,jB,vM,p,LinearIndependent.pair_iff' o] at i;push Not at i;let⟨b,hb⟩:=i;let m:(b-a)•y=t u:=by rw[sub_smul,hb,add_sub_cancel_left]
  let n:b-a≠0:=λf=>l (by rw[←m,f,cV])
  exact U (mem_span_singleton.mpr ⟨(b-a)⁻¹,by rw[←m,inv_smul_smul₀ n]⟩)
 refine⟨a,λx=> ?_⟩;let r:=d (x-s (q x)) (by rw[yJ,w,yX])
 rwa[yJ,p,jI] at r
lemma M18[xZ K V](m:qF)(j:2*m<=vZ K V):(∃v:qP m->V,fC K (AP P v))∨∃a:Kˣ,vZ K (vQ (P.toLinearMap-(a:K)•uS))<=2*m:=by
 induction m with
 |zero=>
  simp_all
 |succ m n=>
  rcases n (by omega) with ⟨v,q⟩|⟨a,o⟩
  ·by_cases h:∃x,fC K ![(Dp P v).mkQ x,
     (Dp P v).mkQ (P x)]
   ·let⟨x,t⟩:=h;exact Or.inl ⟨_,Q17 P q x t⟩
   right;let U:=Dp P v
   let k:vZ K U=2*m:=by unfold U Dp;rw[finrank_span_eq_card q,Fintype.card_sum,wB,two_mul]
   let b:2<=vZ K (V⧸U):=by have:=U.finrank_quotient_add_finrank;omega
   let⟨a,o⟩:=FA U.mkQ (U.mkQ.comp P.toLinearMap)
    U.mkQ_surjective b (not_exists.mp h)
   let c:a≠0:=by
    let _:Nontrivial (V⧸U):=Module.finrank_pos_iff.mp (by omega:0<vZ K (V⧸U))
    let⟨w,u⟩:=exists_ne (0:V⧸U);let⟨y,r⟩:=U.mkQ_surjective w;let d:U.mkQ (P (P.symm y))=a•U.mkQ (P.symm y):=o (P.symm y);intro g;rw[P.apply_symm_apply,r,g,cV] at d;exact u d
   refine⟨Units.mk0 a c,xY ?_ (show vZ K U<=2*(m+1) by omega)⟩
   apply Submodule.finrank_mono;rintro _ ⟨x,rfl⟩;apply(wR U).mp;change U.mkQ (P x-a•x)=0;rw[yJ,uJ,jI];exact o x
  ·exact Or.inr ⟨a,o.trans (by omega)⟩
end
open BU
def AR(P:V ≃ₗ[K] V)(a:K):qF:=vZ K (vQ (P.toLinearMap-a•uS))
abbrev BQ(ι:Type*)[zE ι]:={z:ι×ι// z.1<z.2}
section
variable{m d p:qF}[Qp p]
variable{U:Type*}[qW U][qZ (qB p) U][xZ (qB p) U](P:U ≃ₗ[qB p] U)
def Mode(a:qB p)(m:qF)(b:Basis (qP d) (qB p) U):Prop:=
 if a=0 then ∀i j:qP d,i.1 < m->j.1=i.1+m->P (b j)=b i
 else ∀i:qP d,i.1 < d-2*m->P (b i)=a•b i
lemma A23(c:vZ (qB p) U=d)(k:2*m<=d):
  ∃a b,Mode (d:=d) P a m b∧(a≠0->AR P a<=2*m):=by
 rcases M18 P m (k.trans_eq c.symm) with ⟨v,hv⟩ | ⟨a,ha⟩
 ·let e:qP (m+m)≃qP m ⊕ qP m:=finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  let u:=(AP P v) ∘ e;have g:fC (qB p) u:=hv.comp e e.injective
  have o:m+m<=d:=by omega
  obtain⟨b,hb⟩:=Isotr.Ni _ c o (Basis.span g);have he(i:qP (m+m)):b (i.castLE o)=u i:=(hb i).trans (Basis.coe_span_apply _ _)
  refine⟨0,b,?_,λh=>(h rfl).elim⟩;rw[Mode,WE rfl];intro i j hi hj;let l:qP m:=⟨i.1,hi⟩
  have hx(x:qP m ⊕ qP m):b ((finSumFinEquiv x).castLE o)=
    AP P v ((Equiv.sumComm _ _) x):=by simp[he,u,e]
  have n:i=(finSumFinEquiv (Sum.inl l)).castLE o:=rfl
  have r:j=(finSumFinEquiv (Sum.inr l)).castLE o:=wW (by
   change j.1=m+i.1
   omega)
  rw[n,r,hx,hx];rfl
 let U:=vG (P.toLinearMap-(a:qB p)•uS);obtain⟨b,hb⟩:=Isotr.Nm U c (U.finrank_le.trans_eq c);refine⟨a,b,?_,λ_=>ha⟩;rw[Mode,wT a.ne_zero];intro i hi
 have s:=(P.toLinearMap-(a:qB p)•uS).finrank_range_add_finrank_ker
 have g:i.1 < vZ (qB p) U:=by unfold U;omega
 have t:b i∈U:=hb ▸ wI ⟨⟨i.1,g⟩,rfl⟩;exact gE.mp (vP.mp t)
end
section
def Dv(A:qF):qF:=20*(A+3*(1000*(A+Tail.AT+10))+Tail.AT+12)
lemma HM(A:qF):(Dv A:qL)=Tail.C8 A Tail.AT:=by unfold Dv Tail.C8 Tail.DV Tail.AU;push_cast;rfl
lemma X16(d:qF):((d.choose 2):qL)=Tail.AP d:=uD qL d
def BX(n d c:qF):qF:=
 let v:=n-d-c
 (n-d)*v.choose 2+(n-d)^2+d*v*(n-d)+d*(n-d)+v*d.choose 2+n^2+n^2
lemma V17{n d c:qF}(h:d+c<=n):(BX n d c:qL)=Tail.FW n d ((n:qL)-d-c):=by
 dsimp[BX,Tail.FW]
 simp[vF,yR,uM,X16,
  uN (by omega:c<=n-d),uN (by omega:d<=n)]
end
end DH
end
section
namespace CO
open scoped commutatorElement
open Multiplicative Recon DH
variable{K V C:Type*}[vE K][qW V][qZ K V][qW C][qZ K C]
variable{E:Type*}[qN E]{D:qA E}{z:qE C→*E}
def EB(D:qA E)(z:qE C→*E)(e:E)(c:C):Prop:=∃u∈D,e=u*z (ofAdd c)
lemma Pk(j:∀c,z c∈vK E){e:E}{c:C}(h:EB D z e c):EB D z e⁻¹ (-c):=by
 obtain⟨u,a,rfl⟩:=h;refine⟨u⁻¹,D.inv_mem a,?_⟩;rw[fV,ofAdd_neg,jN,←qQ.mp
  ((vK E).inv_mem (j (ofAdd c))) u⁻¹]
lemma Nx(j:∀c,z c∈vK E){x y u:E}{c:C}(k:∀v∈D,x*v*x⁻¹∈D)(b:∀v∈D,y*v*y⁻¹∈D)(d:u∈D)(h:EB D z ⁅x,y⁆ c)(a:qF):EB D z ⁅x^a*u,y⁆ (a•c):=by
 induction a with
 |zero=>
  rw[kP,zY,cV,←fJ];exact⟨_,D.inv_mem (D.mul_mem (b _ d) (D.inv_mem d)),by rw[ofAdd_zero,jE,zT];rfl⟩
 |succ n f=>
  rw[xG,qS,fH,succ_nsmul];let⟨t,m,r⟩:=h;let⟨w,e,o⟩:=f;refine⟨_,D.mul_mem (k _ e) m,?_⟩;rw[r,o,ofAdd_add,qT];let q(a:E):zC (z (ofAdd (n•c))) a:=(qQ.mp (j _) a).symm;simp only[qS,(q _).left_comm]
lemma W13(j:∀c,z c∈vK E){x y u v:E}{c:C}(k:∀w∈D,x*w*x⁻¹∈D)(b:∀w∈D,y*w*y⁻¹∈D)(d:u∈D)(g:v∈D)(h:EB D z ⁅x,y⁆ c)(a:qF):EB D z ⁅x^a*u,y^a*v⁆ (a•a•c):=by
 let e:∀w∈D,x^a*u*w*(x^a*u)⁻¹∈D:=by
  induction a with
  |zero=>
   rw[kP,zY];exact λw q=>D.mul_mem (D.mul_mem d q) (D.inv_mem d)
  |succ n t=>
   intro w q;rw[xG,qS x (x^n) u,fV];simpa only[qS] using k _ (t w q)
 let o:=Pk j (Nx j k b d h a);rw[fJ] at o;let i:=Pk j (Nx j b e g o a);simpa only[fJ,smul_neg,neg_neg] using i
end CO
namespace CO
open scoped commutatorElement
open Multiplicative Recon DH
variable{p d m:qF}{C W G H:Type*}[qW C][qN W][qN G][qN H]
structure F4(C W:Type*)[qW C][qN W](p d:qF) where
 a:qB p
 incl:qE C→*W
 inj:vN incl
 action:qP d->qJ W
 EI:BQ (qP d)->W
 power:qP d->W
 mark:qP d->B7 (λ_:qP d=>p)
 BE:qP d->W
 Aq:qP d->W
 onW:W→*W
variable{F:F4 C W p d}{g:qJ G}{g':qJ H}{u v:BQ (qP d)->C}
structure B3(F:F4 C W p d)(m:qF)(g:qJ G)(u:BQ (qP d)->C) where
 x:qP d->G
 f:W→* G
 comm:qP d->qP d->W
 data:Bd f x F.action comm
 Ck:∀i j (h:i < j),comm i j=F.EI ⟨(i,j),h⟩*F.incl (ofAdd (u ⟨(i,j),h⟩))
 central:∀t,f (F.incl t)∈BU.An p G
 power:∀i,x i^p=f (F.power i)
 words:∀i,g (x i)=word x (F.mark i)*f (F.BE i)
 onW:∀w,g (f w)=f (F.onW w)
 pair:F.a=0→ ∀i j:qP d,i.1 < m->j.1=i.1+m->g (x j)=x i*f (F.Aq j)
 scalar:F.a≠0→ ∀i:qP d,i.1 < d-2*m->g (x i)=(x i)^F.a.val*f (F.Aq i)
 generates:uH (zJ x)= ⊤
 size:p^d*qD W=qD G
lemma B3.N14(R:B3 F m g u)(S:B3 F m g' v)(i:qP d):
  (g (R.x i),g' (S.x i))∈uH (zJ (λj=>(R.x j,S.x j)) ∪ ((R.f.prod S.f).range:Set (G×H))):=by
 rw[R.words,S.words,←Prod.mk_mul_mk,←Cu]
 apply Subgroup.mul_mem
 ·apply Hz;intro j;exact uF (Or.inl ⟨j,rfl⟩)
 exact uF (Or.inr ⟨F.BE i,rfl⟩)
variable[qI G][qI H]

lemma joint{x:qP d->G}{y:qP d->H}{f:W→* G}{r:W→* H}
 {A:qP d->qJ W}{a b:qP d->qP d->W}
 (h:Bd f x A a)(s:Bd r y A b)(c:∀i j,i<j->a i j=b i j)
 (o:uH (zJ x)= ⊤)(t:uH (zJ y)= ⊤){l:qP d->qF}
 (k:∀i,0<l i) (n:(∏i,l i)*qD W=qD G)(u:qD G=qD H)
 (v:∀i,(x i,y i)^l i∈BG (f.prod r).range (λi=>(x i,y i)) i):
 ∃e:G ≃* H,(∀i,e (x i)=y i)∧∀w,e (f w)=r w:=by
 let _:qI W:=Finite.of_injective _ h.inj
 let D:=(f.prod r).range
 have m:= (uZ (∏i,l i) (xQ _ (f.prod r).rangeRestrict_surjective)).trans_eq n
 have E:BL D (λi=>(x i,y i)) l:=by
  refine⟨k,v,?_,?_⟩
  ·rintro i _ ⟨w,rfl⟩
   exact Cx _ _ _ (D.mul_mem ⟨_,zI (h.act i w) (s.act i w)⟩ (D.inv_mem ⟨w,rfl⟩))
  intro i j g
  exact Cx _ _ _ ⟨a i j,zI (h.comm i j) (by rw[c i j g];exact s.comm i j)⟩
 obtain⟨e,b,d⟩:=Gv o t E m (m.trans_eq u)
 exact⟨e,b,λw=>d _ ⟨w,rfl⟩⟩
lemma B3.iso(k:0 < p)(R:B3 F m g u)(S:B3 F m g' u):
  ∃e:G ≃* H,∀t,e (g t)=g' (e t):=by
 obtain⟨e,c,hf⟩:=joint R.data S.data (λi j hij=>(R.Ck i j hij).trans (S.Ck i j hij).symm)
  R.generates S.generates (l:=λ_=>p) (λ_=>k)
  (by rw[Finset.prod_const,kH,wB,R.size]) (R.size.symm.trans S.size)
  (λi=>Cx _ _ _ ⟨F.power i,zI (R.power i).symm (S.power i).symm⟩)
 have o:e.toMonoidHom.comp g.toMonoidHom=g'.toMonoidHom.comp e.toMonoidHom:=by
  apply uW R.generates;rintro _ ⟨i,rfl⟩;change e (g (R.x i))=g' (e (R.x i));rw[c,R.words,S.words,qT,hf];have n:=El e.toMonoidHom R.x (F.mark i)
  simp only [MulEquiv.coe_toMonoidHom,c] at n;rw[n]
 exact⟨e,λz=>vS o z⟩
lemma B3.T20(R:B3 F m g u)(S:B3 F m g' v) (b:F.a=0) (c:∀z:BQ (qP d),¬(m<=z.1.1.1∧z.1.1.1 <2*m∧2*m<=z.1.2.1)→ u z=v z):u=v:=by
 let X (i):=(R.x i,S.x i);let D:=(R.f.prod S.f).range;let Y (i):=(g (R.x i),g' (S.x i))
 let K(i) (z) (o:z∈D):X i*z*(X i)⁻¹∈D:=by
  obtain⟨w,rfl⟩:=o;exact⟨F.action i w,zI (R.data.act i w) (S.data.act i w)⟩
 let V(i) (z) (o:z∈D):⁅X i,z⁆∈D:=D.mul_mem (K i _ o) (D.inv_mem o)
 let N(i j:qP d) (h:i < j) (n:i.1 < m):⁅X i,X j⁆∈D:=by
  let r:=c ⟨(i,j),h⟩ (λe=>n.not_ge e.1)
  let s:R.comm i j=S.comm i j:=by rw[R.Ck _ _ h,S.Ck _ _ h,r]
  exact⟨_,zI (R.data.comm i j) (by rw[s];exact S.data.comm i j)⟩
 funext z
 by_cases o:m<=z.1.1.1∧z.1.1.1 <2*m∧2*m<=z.1.2.1
 case neg=>exact c z o
 let⟨⟨j,k⟩,p⟩:=z;change m<=j.1∧j.1 <2*m∧2*m<=k.1 at o
 let i:qP d:=⟨j.1-m,by omega⟩
 let n:i.1 < m:=by dsimp[i];omega
 let t:j.1=i.1+m:=by dsimp[i];omega
 let Z:=(R.f.prod S.f) (F.Aq j);let A:Z∈D:=⟨_,rfl⟩;let B:Y j=X i*Z:=zI (R.pair b i j n t) (S.pair b i j n t)
 let h:⁅Y j,Y k⁆∈D:=by
  rw[←fJ,D.inv_mem_iff];refine Gt ?_ ?_ (R.N14 S k)
  ·rintro _ (⟨l,rfl⟩|q)
   ·exact K l
   ·exact λ_ h=>D.mul_mem (D.mul_mem q h) (D.inv_mem q)
  ·rintro y (⟨l,rfl⟩|q)
   ·rw[B,gC]
    let E:⁅X l,X i⁆∈D:=by
     rcases lt_trichotomy l i with h|rfl|h
     ·exact N l i h (by omega)
     ·simp
     ·rw[←fJ]
      exact D.inv_mem (N i l h n)
    simpa only [qS] using D.mul_mem E (K i _ (V l _ A))
   ·rw[←fJ,B,fH]
    exact D.inv_mem (D.mul_mem (K _ _ (by
     rw[fF]
     exact D.mul_mem (D.mul_mem (D.mul_mem A q) (D.inv_mem A)) (D.inv_mem q))) (V i _ q))
 let⟨w,U⟩:=h;let eR:R.f w= ⁅g (R.x j),g (R.x k)⁆ :=qC cK U;let eS:S.f w= ⁅g' (S.x j),g' (S.x k)⁆ :=qC TL U;rw[←fE,←R.data.comm,R.onW] at eR
 rw[←fE,←S.data.comm,S.onW] at eS;let eq:=(R.data.inj eR).symm.trans (S.data.inj eS)
 let G:R.comm j k=S.comm j k:=by
  apply R.data.inj;apply g.injective;rw[R.onW,R.onW,eq]
 rw[R.Ck _ _ p,S.Ck _ _ p] at G;exact ofAdd.injective (F.inj (fN G))
omit [qI G] [qI H] in
lemma B3.U17[Qp p][qZ (qB p) C] (R:B3 F m g u) (S:B3 F m g' v) (k:F.a≠0) (z:BQ (qP d)) (b:z.1.2.1 < d-2*m):F.onW (F.incl (ofAdd (v z-u z)))=F.incl (ofAdd (F.a^2•(v z-u z))):=by
 let⟨⟨i,j⟩,q⟩:=z;change j.1 < d-2*m at b;let c:=v ⟨(i,j),q⟩-u ⟨(i,j),q⟩;let X i:=(R.x i,S.x i);let D:=(R.f.prod S.f).range
 let Z:=(1:qE C→* G).prod (S.f.comp F.incl)
 let e:S.comm i j=R.comm i j*F.incl (ofAdd c):=by
  rw[S.Ck _ _ q,R.Ck _ _ q,qS,←qT,←ofAdd_add];simp[c]
 let h:EB D Z ⁅X i,X j⁆ c:=by
  refine⟨_,⟨R.comm i j,rfl⟩,zI ?_ ?_⟩
  ·exact(R.data.comm i j).symm.trans (zT _).symm
  ·change ⁅S.x i,S.x j⁆ = S.f (R.comm i j)*S.f (F.incl (ofAdd c))
   rw[←S.data.comm,e,qT]
 let U(t):Z t∈vK (G×H):=qQ.mpr λy=>
  zI ((zT y.1).trans (zY y.1).symm) (qQ.mp (S.central t).2.1 y.2)
 let o:∀i,∀u∈D,X i*u*(X i)⁻¹∈D:=by
  rintro i _ ⟨w,rfl⟩;exact⟨F.action i w,zI (R.data.act i w) (S.data.act i w)⟩
 let Y l:=(g (R.x l),g' (S.x l))
 let V(l:qP d) (n:l.1 < d-2*m):Y l=X l^F.a.val*(R.f.prod S.f) (F.Aq l):=
  zI (R.scalar k l n) (S.scalar k l n)
 let r:EB D Z ⁅Y i,Y j⁆ (F.a.val•F.a.val•c):=by
  rw[V i (gF q b),V j b];exact W13 U (o _) (o _) ⟨_,rfl⟩ ⟨_,rfl⟩ h F.a.val
 obtain⟨_,⟨w,rfl⟩,K⟩:=r;let s:=qC cK K;let A:=qC TL K;change ⁅g (R.x i),g (R.x j)⁆ = R.f w*1 at s
 change ⁅g' (S.x i),g' (S.x j)⁆ =
  S.f w*S.f (F.incl (ofAdd (F.a.val•F.a.val•c))) at A
 rw[←fE,←R.data.comm,R.onW,zT] at s;rw[←fE,←S.data.comm,e,qT,qT,S.onW,S.onW,R.data.inj s] at A;rw[sq,←smul_smul,←vR F.a,zV,zV];exact S.data.inj (fN A)
open BU Module
variable[Qp p][qZ (qB p) C][qI C]
lemma PL(d:qF):qD (BQ (qP d))=d.choose 2:=by rw[jG,zZ,Fintype.card_product_filter_lt,wB]
omit [Qp p] in
lemma slots{I C:Type*}[qI I][zS I][qI C]
 (Ap:I->BQ (qP d)->C) (inj:vN Ap)
 (P:BQ (qP d)->Prop) {w k m:qF} (v:qD C=p^w) (c:k<=qD (WC P))
 (T:Set C) (b:qD T<=p^(w-m)) (o:m<=w) (D:C->C->C) (l:∀x,vN (D x))
 (g:∀i j,(∀z,¬P z->Ap i z=Ap j z)→ ∀z,P z->D (Ap i z) (Ap j z)∈T):
 ∃e,qD I<=p^e∧e+m*k<=w*d.choose 2:=by
 classical
 let r (i:I) (z:{t // ¬P t}):=Ap i z.1
 obtain⟨i,hi⟩:=D3.E9 r (le_refl _)
 let J:={j // r j=r i}
 have h (j:J) (z) (v:¬P z):Ap i z=Ap j.1 z:=zB j.2.symm ⟨z,v⟩
 let f (j:J) (z:WC P):T:=⟨_,g i j.1 (h j) z.1 z.2⟩
 have hf:vN f:=by
  intro j k e;apply qV;apply inj;funext z
  by_cases v:P z
  ·exact l _ (qC jD (zB e ⟨z,v⟩))
  exact(h j z v).symm.trans (h k z v)
 have n:=hi.trans (uZ _ (vD f hf))
 rw[vJ,vJ,v] at n
 have t:=n.trans (uZ _ (jJ b _))
 rw[←jY,←jY,←zF] at t
 refine⟨_,t,(Nat.add_le_add_left (uZ _ c) _).trans_eq ?_⟩
 rw[add_assoc,←Nat.add_mul,zW o,←WV,jG,jG,Fintype.card_subtype_compl,zW (Fintype.card_subtype_le _)]
 rw[←jG,PL]
lemma F19(h:2*m<=d):m*(d-2*m)<=qD {z:BQ (qP d) // m<=z.1.1.1∧z.1.1.1<2*m∧2*m<=z.1.2.1}:=by
 rw[show m*(d-2*m)=qD (qP m×qP (d-2*m)) by rw[jS,zK,zK]]
 refine vD (λ⟨i,j⟩=>⟨⟨(⟨m+i.1,by omega⟩,⟨2*m+j.1,by omega⟩),
  by change m+i.1<2*m+j.1;omega⟩,by dsimp;omega⟩) ?_
 rintro⟨i,j⟩ ⟨k,l⟩ h;simpa[Fin.ext_iff] using h
lemma A21(d m:qF):(d-2*m).choose 2<=qD {z:BQ (qP d) // z.1.2.1<d-2*m}:=by
 rw[←Recon.FB];refine vD (λz=>⟨⟨((G7.first z).castLE (xS _ _),
  z.1.castLE (xS _ _)),z.2.isLt⟩,z.1.isLt⟩) ?_;rintro⟨i,j⟩ ⟨k,l⟩ h;have e:i=k:=wW (qC (λz=>z.1.val.2.1) h);subst k;exact qC (Sigma.mk i) (wW (qC (λz=>z.1.val.1.1) h))
end CO
end
section
namespace Hh
open BU CO
structure Good{p d c v:qF}[Qp p]{W:Type*}[qN W] (incl:qE (Vec p c)→*W)(T:qP (p^v)->W) (F:F4 (Vec p c) W p d):Prop where
 inclusion:F.incl=incl
 EI:∀j,F.EI j∈zJ T
 Dx:∀i u,F.action i (incl u)=incl u
end Hh
end
section
namespace HK
open BU Recon DH Multiplicative
open scoped commutatorElement
variable{p d c v:qF}[Qp p]{G:Type}[qN G][qI G]{W:Type*}[qN W]
def Y11(j:qD (An p G)=p^c):qE (Vec p c)≃*An p G:=by
 let _:fT (An p G):=
  { (inferInstance:qN (An p G)) with
   mul_comm:=λx y=>qV (Subgroup.mem_center_iff.mp
    (Co.mp y.2).2.1 x.val) }
 exact(Gi (p:=p) (H:=An p G) (λx=>qV (show(x.val)^p=1 from(Co.mp x.2).2.2)) j).symm
def DZ(e:W≃*GrF G):W→*G:=(GrF G).subtype.comp e.toMonoidHom
omit [qI G] in
lemma Hn(e:W≃*GrF G){x:G}(j:x∈GrF G):∃w,DZ e w=x:=⟨e.symm ⟨x,j⟩,qC jD (e.apply_symm_apply ⟨x,j⟩)⟩
private lemma words(e:W≃*GrF G) (h:jL p G) (x:qP d->G) (t:uH (zJ x)= ⊤) (y:G):
  ∃(a:B7 (λ_:qP d=>p)) (z:W),y=word x a*DZ e z:=by
 let q:=kM (GrF G)
 let _:=Denom.Dd h
 have b:BL ⊥ (q∘x) (λ_=>p):=by
  refine⟨λ_=>(qU:p.Prime).pos,λi=>?_,?_,?_⟩
  ·rw[Denom.E2 h];exact kL _
  all_goals intros;rw[fL.mpr (zM _ _)];exact kL _
 obtain⟨a,ha⟩:=b.E10 ((Denom.N4 x).mp t) (q y)
 obtain⟨z,hz⟩:=Hn e (show (word x a)⁻¹*y∈GrF G by
  apply(yF _).mp;change q _=1;rw[qT,jN,El];erw[ha,jX])
 exact⟨a,z,by rw[hz,zP]⟩
lemma B21(b:jL p G)(e:W≃*GrF G)(x:qP d->G):∃(a:qP d->qJ W) (k:qP d->qP d->W),Bd (DZ e) x a k:=by
 let a(i:qP d):=(e.trans (TT (H:=GrF G) (x i))).trans e.symm;let o(i j:qP d):⁅x i,x j⁆∈GrF G:=
  Gw b (uP (vV _) (vV _));choose k q using λi j=>Hn e (o i j);refine⟨a,k,uT.comp e.injective,?_,q⟩;intro i w;change (e (e.symm (TT (H:=GrF G) (x i) (e w))):G)=
  x i*(e w:G)*(x i)⁻¹;simp
lemma D14{m:qF}(o:2*m<=d)(i:jL p G)(g:qJ G) (e:W≃*GrF G) (q:qD (G⧸GrF G)=p^d) (incl:qE (Vec p c)→* W) (n:vN incl) (t:∀u,(e (incl u)).val∈An p G)
  (T:qP (p^v)->W) (y:∀w,∃j u,w=T j*incl u):∃F:CO.F4 (Vec p c) W p d,Hh.Good incl T F∧(∀a:(qB p)ˣ,F.a=a->d<=Top.e p g a+2*m) ∧
   ∃Ap,zS (CO.B3 F m g Ap):=by
 have D:vZ (qB p) (C7.V i)=d:=kE (qU:p.Prime).one_lt ((C7.F22 i).symm.trans q)
 obtain⟨r,b,hb,hP⟩:=A23 (Fd i g) D o
 let x:=C7.lift i b;have hgen:=C7.K17 i b
 obtain⟨a,k,hdata⟩:=B21 i e x
 let sh(j:qP d):=if r=0 then x ⟨j.1-m,by omega⟩ else x j^r.val
 have H(j)(h:(pr i (g (x j))).toAdd=(pr i (sh j)).toAdd):∃z,g (x j)=sh j*DZ e z:=by
  obtain⟨z,hz⟩:=Hn e (show (sh j)⁻¹*g (x j)∈GrF G by
   rw[←show (pr i).ker=GrF G from cA _,zO,qT,jN,toAdd.injective h,jX])
  exact⟨z,by rw[hz,zP]⟩
 choose! Aq hA using H
 have hx(j):(pr i (x j)).toAdd=b j:=C7.Lj i b j
 choose l u hu using λj:BQ (qP d)=>y (k j.1.1 j.1.2);choose pow hpow using λj=>Hn e (Denom.Fo i (x j) (x j)).1
 choose mark off hmark using λj=>words e i x hgen (g (x j))
 let h:=(g.subgroupMap (GrF G)).trans
  (uX (cR.mp frattini_characteristic g))
 let onW:=((e.trans h).trans e.symm).toMonoidHom
 have honW(w:W):g (DZ e w)=DZ e (onW w):=
  qC jD (e.apply_symm_apply (h (e w))).symm
 let F:CO.F4 (Vec p c) W p d:=
  ⟨r,incl,n,a,λj=>T (l j),pow,mark,off,Aq,onW⟩
 let Ap:BQ (qP d)->Vec p c:=λj=>(u j).toAdd
 have z:zS (CO.B3 F m g Ap):=by
  refine⟨⟨x,DZ e,k,hdata,λr s hrs=>hu ⟨(r,s),hrs⟩,?_,λj=>(hpow j).symm,
   hmark,honW,?_,?_,hgen,by rw[uE (GrF G),q,zG e.toEquiv]⟩⟩
  ·exact t
  ·intro h l j hl hj;change r=0 at h
   have w:sh j=x l:=by unfold sh;rw[WE h];congr 1;ext;dsimp;omega
   rw[←w];apply hA;rw[w,KF,hx,hx,show (Fd i g) (b j)=b l from (by rw[Mode,WE h] at hb;exact hb _ _ hl hj)]
  intro h j hj;change r≠0 at h
  have w:sh j=x j^r.val:=wT h
  change _=x j^r.val*DZ e (Aq j);rw[←w];apply hA
  rw[Mode,wT h] at hb;rw[w,KF,zD,toAdd_pow,hx,hb _ hj,←zV (qB p),vR]
 refine⟨F,⟨rfl,λj=>⟨l j,rfl⟩,?_⟩,?_,Ap,z⟩
 ·intro j u;apply hdata.inj;rw[hdata.act,qQ.mp (show DZ e (incl u)∈vK G from(t u).2.1),fI]
 intro a h
 have H:=e_le g a (pr i) (Fd i g) (jV (GrF G)) (KF i g)
 have hp:=((Fd i g).toLinearMap-(a:qB p)•uS).finrank_range_add_finrank_ker
 change r=_ at h;rw[h] at hP;have l:=hP a.ne_zero
 unfold AR at l;omega
end HK
end
section
namespace PE
open CO Recon DH BU Hh
open scoped Classical
variable{p t d c v:qF}[Qp p]{W:Type*}[qN W]{incl:qE (Vec p c)→*W}{T:qP (p^v)->W}
private abbrev Adm(d:qF)(incl:qE (Vec p c)→*W)(T:qP (p^v)->W):= {F// Good (d:=d) incl T F}
lemma card[qI W](k:1<=d+t)(b:qD W=p^t)(g:c<=t) (incl:qE (Vec p c)→* W) (e:vN incl) (T:qP (p^(t-c))->W):qI (Adm d incl T)∧qD (Adm d incl T)≤
   p^(d*(t-c)*t+d*t+(t-c)*d.choose 2+(d+t)^2+(d+t)^2):=by
 have v:qD incl.range=p^c:=by
  change qD (zJ incl)=_;rw[←zG (Equiv.ofInjective incl e),zG uA,Vec,vJ,zK,vX]
 obtain⟨x,_,hx⟩:=Pivot.G9 (W:=⊤) (C:=incl.range) (b:=t-c) (kD b)
  (λw _=>w) (λ_ _=>trivial) le_top (λK _ h w _=>h w w)
  (by rw[TV,b,v,←zF,zW g])
 obtain⟨z⟩:=Denom.JT b jT;choose r hr using λ(F:Adm d incl T) j=>F.2.EI j
 let code:=λF:Adm d incl T=>
  (F.val.Aq,F.val.a,λ(i:qP d) (j:qP (t-c))=>F.val.action i (x j),r F,F.val.power,
   F.val.mark,F.val.BE,λi=>F.val.onW (z.1 i))
 have v:vN code:=by
  intro F H h;simp only [code,TU.injEq] at h
  obtain⟨o,r₁,t,e,q,b,d,f⟩:=h
  have i:=F.2.inclusion.trans H.2.inclusion.symm
  have l:F.val.action=H.val.action:=by
   funext i;refine Pivot.same hx ?_ (λj=>zB (zB t i) j)
   rintro _ ⟨u,rfl⟩;rw[F.2.Dx,H.2.Dx]
  have n:F.val.EI=H.val.EI:=funext λj=>by rw[←hr F j,←hr H j,e]
  have s:F.val.onW=H.val.onW:=by apply uW z.2;rintro _ ⟨j,rfl⟩;exact zB f j
  apply qV;revert o r₁ q b d i l n s;cases F.val;cases H.1;simp only [F4.mk.injEq];tauto
 refine⟨Finite.of_injective code v,?_⟩;have m:=PL d;apply(vD code v).trans;simp only [jS,B7,vJ,zK,vX,m,b,←jY,←zF];rw[←xG,←zF];apply vL (qU:p.Prime).pos
 nlinarith[uC (d*t),jJ k 2]
end PE
end
section
open scoped Classical
namespace Kg
open BU
variable{p n d t c:qF}[Qp p]
lemma E20{W:Type*}[qN W][qI W](j:qD W=p^t)(b:c<=t)(incl:qE (Vec p c)→*W)(d:vN incl)(g:incl.range<=vK W):∃T:qP (p^(t-c))->W,∀w,∃k u,w=T k*incl u:=by
 let _:=Subgroup.normal_of_le_center g
 let v:qD incl.range=p^c:=by let e:qE (Vec p c)≃incl.range:=Equiv.ofInjective incl d;rw[←zG e,zG uA];simp[Vec]
 let o:qD (W⧸incl.range)=p^(t-c):=by
  apply wC (show 0<p^c from TE (qU:p.Prime).pos _);rw[←zF,zW b,←j,←v,
   ←incl.range.card_eq_card_quotient_mul_card_subgroup]
 let q:=kM incl.range;let e:=Finite.equivFinOfCardEq o;choose s y using jV incl.range;refine⟨λk=>s (e.symm k),λw=> ?_⟩;let i:q (s (e.symm (e (q w))))=q w:=
  (y _).trans (e.symm_apply_apply _);let⟨u,x⟩:=WL.mp i;exact⟨e (q w),u,(eq_inv_mul_iff_mul_eq.mp x).symm⟩
end Kg
end
section
namespace LE
open Recon BU
open scoped commutatorElement
variable{p t c:qF}[Qp p]
lemma laws{I:Type*}(G:I->Type*)[∀i,qN (G i)][∀i,qI (G i)] (W:∀i,qA (G i)) [∀i,(W i).Normal] (b:∀i,jL p (G i)) (d:∀i,An p (G i)<=W i) (g:∀i,qD (W i)=p^t) (v:∀i,qD (An p (G i))=p^c) (o:c<=t):
  ∃M:I->Ht p t,qD (zJ M)<=p^(t*t+t*(t-c).choose 2) ∧∀j i,M i=M j→ ∃e:W j≃*W i,∀z,z.1∈An p (G j)→(e z).val∈An p (G i):=by
 choose x hx hcut using λi=>MK (b i) (d i) (xS t c) (g i) (by rw[ZH o,v])
 have n:=(qU:p.Prime).pos;choose e he using λi=>(hx i).FK n (g i);let M:I->Ht p t:=λi a b=>(e i).symm (e i a*e i b)
 have hM(i:I) (a b:B7 (λ_:qP t=>p)):
   e i (M i a b)=e i a*e i b:=(e i).apply_symm_apply _

 refine⟨M,SW G W x M (xS _ _) n hx g ?_ ?_,?_⟩
 ·intro i j k _ hk
  have m:x i k∈An p (G i):=by rw[←hcut];exact Cf hk
  exact fX.mpr (qQ.mp m.2.1 _)
 ·intro i a b
  rw[←he i,←he i,←he i,hM];rfl
 intro j i hij
 let f:=(e j).symm.trans (e i)
 have hf(a):f (e j a)=e i a:=by simp[f]
 refine⟨⟨f,?_⟩,?_⟩
 ·intro a b;change f (a*b)=f a*f b;obtain⟨u,rfl⟩:=(e j).surjective a;obtain⟨v,rfl⟩:=(e j).surjective b;rw[←hM j,hf,hf,hf,←hij,hM]
 intro z h;rw[←hcut] at h
 obtain⟨a,b,c⟩:=((hx j).FJ n).ER h
 have r:e j a=z:=qV ((he j a).trans b)
 change (f z).val∈_
 rw[←r,hf,he,←hcut];exact K4 c
end LE
end
section
namespace GT
open Finset AA Recon Filter
open scoped Classical
variable{p n a K d w b u:qF}
def Ah(_o:A6 n p):=qP (p^n)
instance (o:A6 n p):qN (Ah o):=o.out.1.2
instance (o:A6 n p):qI (Ah o):=inferInstanceAs (qI (qP (p^n)))
def mark(o:A6 n p):qJ (Ah o):=AG o.out
def Fits(p d w b u:qF)(G:Type)[qN G]:Prop:=qD (G⧸GrF G)=p^d∧qD (qM G)=p^w∧qD (Ay p (qM G))=p^(w-b)∧qD (BU.An p G)=p^(w-u)
lemma GY(S:qH (A6 n p))(i j:S)(k:∃e:Ah i.1≃*Ah j.1,∀t,e (mark i.1 t)=mark j.1 (e t)):i=j:=by
 let⟨e,h⟩:=k;exact qV (AI.H8 (G:=Ah i.1) (g:=mark i.1)
  ⟨cE _,λ_=>rfl⟩ ⟨e,h⟩)
variable[Qp p]
lemma V21(G:Type)[qN G][qI G](y:qD G=p^n):∃d w b u:qF,d+w<=n∧b<=w∧u<=w∧Fits p d w b u G:=by
 let i:=(qU:p.Prime);let e(H:qA G):∃t≤n,qD H=p^t:=
  (uY i).mp (y▸H.card_subgroup_dvd_card);let⟨j,m,g⟩:=e (GrF G);obtain⟨w,_,f⟩:=e (qM G);obtain⟨c,_,k⟩:=e (BU.An p G);obtain⟨l,_,o⟩:=e (Ay p (qM G))
 let le{H K:qA G}{r s:qF}(z:qD H=p^r)
   (A:qD K=p^s)(h:H<=K):r<=s:=by apply(kO i.one_lt).mp;rw[←z,←A];exact vD _ (Subgroup.inclusion_injective h)
 let B:=le f g (BU.Gw (kD y));let v:=le o f (Gx _ _);let x:=le k f (λ_ h=>(BU.Co.mp h).1)
 let q:qD (G⧸GrF G)=p^(n-j):=by
  apply wC (xJ (α:= ↥(GrF G)));rw[←uE,y,g,←zF,
   zW m]
 exact⟨n-j,w,w-l,w-c,by omega,by omega,by omega,q,f,by rwa[ZH v],
  by rwa[ZH x]⟩
abbrev QS(a n p:qF)(S:qH (A6 n p)):=∃E:qF,Tail.Ba a Tail.AT n E∧qD S<=p^E
open BU DH CO Module in
set_option maxHeartbeats 1700000 in
lemma near(s:Tail.Et a<=n)(x:Tail.bound a<=K) (h:Tail.Size n d w (↑(n-d-w:qF))) (hb:Tail.CQ n d w (↑(n-d-w:qF))) (A:u<=w) (B:(u:qL) + ↑(n-d-w:qF)<=Tail.AU a Tail.AT)
    (S:qH (A6 n p)) [zS S] (D:S ⊆ Ar.Cl n p K) (E :∀ o∈S,Fits p d w b u (Ah o)):QS a n p S := by
  have H:(n:qL)-d-Tail.AU a Tail.AT<=(↑(w-u:qF):qL) := by
    rw[uN A];linarith only [h.AQ,B]
  let G :=λi:S => Ah i.1;let g :=λi:S => mark i.1;let t := n-d;let c := w-u
  have N:d+c<=n:=by
    have O:d+w<=n:=by exact_mod_cast (show (d:qL)+w<=n by linarith only [h.AQ,h.δ0])
    omega
  have V:c<=t := by omega
  have X:d+t = n := by omega
  have hnG(i:S):qD (G i) = p^n := zK _;have hG(i:S):jL p (G i) := kD (hnG i);have Q(i:S):qD (G i⧸GrF (G i)) = p^d := (E i.1 i.2).1
  have hC(i:S):qD (An p (G i)) = p^c := (E i.1 i.2).2.2.2
  have ht(i:S):qD (GrF (G i)) = p^t := by
    apply kT (TE (qU:p.Prime).pos d);rw[←zF,X,←hnG i,←Q i,←uE]
  obtain⟨M,hM,hm⟩ := LE.laws G (λi => GrF (G i)) hG
    (λi => JN (hG i)) ht hC V
  let m := xA M;obtain⟨j,hj⟩ := D3.E9 m hM;let I := {i// m i = m j};let _:zS I :=⟨⟨j,rfl⟩⟩;let W := GrF (G j);let k := HK.Y11 (hC j)
  let incl:=(Subgroup.inclusion (JN (hG j))).comp k.toMonoidHom
  have hinj:vN incl:=(Subgroup.inclusion_injective (JN (hG j))).comp k.injective
  have hcen:incl.range<=vK W:=by
   rintro _ ⟨u,rfl⟩;exact qQ.mpr λz=>qV (qQ.mp (k u).2.2.1 z.1)
  obtain⟨T,hT⟩:=Kg.E20 (ht j) V incl hinj hcen;let Y:={F// Hh.Good (d:=d) incl T F};let M:=Dv a
  have Z := Tail.H5 s
  have hc':(c:qL)<=n-(d:qL) := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show c+d<=n by omega)
  have hM:2*M<=d := by
    obtain⟨_,Q,hn'⟩ := Z.Hb h hb H;rw[←HM] at Q
    exact_mod_cast (show 2*(Dv a:qL)<=(d:qL) by linarith only [Q,hn'])
  have hn1:1<=d+t := by rw[X];exact_mod_cast Z.one
  obtain⟨_,hY⟩ := PE.card (d:=d) hn1 (ht j) V incl hinj T
  have hrep(i:I):∃z:Y,(∀a:(qB p)ˣ,z.1.a=a->d<=Top.e p (g i.1) a+2*M) ∧ ∃v,zS (B3 z.1 M (g i.1) v):=by
    obtain⟨e,he⟩:=hm j i.1 (qC jD i.2)
    obtain⟨F,good,hP,A⟩ :=
      HK.D14 hM (hG i.1) (g i.1) e (Q i.1) incl hinj
        (λv=>he _ (k v).2) T hT
    exact⟨⟨F,good⟩,hP,A⟩
  choose f hf' using hrep;obtain⟨l,hl⟩ := D3.E9 f hY;obtain⟨hP,_⟩ := hf' l;let J := {z// f z = f l}
  have hv(z:J) :∃ v,zS (B3 (f l).val M (g z.1.val) v) := by
    obtain⟨z,hz⟩ := z;change ∃ v,zS (B3 (f l).val M (g z.1) v);rw[←hz];obtain⟨_,he⟩ := hf' z;exact he
  choose v hv using hv;let _:zS J :=⟨⟨l,rfl⟩⟩;let F := (f l).val;let R :=λz:J => (hv z).some
  have inj:vN v:=λi j e=>qV (qV (GY S _ _ ((R i).iso (qU:p.Prime).pos (e.symm ▸ R j))))
  let hJ(P:BQ (qP d)->Prop)(U:qG (qB p) (Vec p c)) {k:qF} (t:k<=qD (WC P)):=
   slots v inj P (p:=p) (w:=c) (by simp[Vec]) t U
    (m:=c-vZ (qB p) U) (by
     rw[ZH (show vZ (qB p) U<=c by simpa[Vec] using U.finrank_le)]
     exact ((jK (K:=qB p) (V:=U)).trans (by rw[vX])).le)
    (xS _ _) (λx y=>y-x) (λ_ _ _ h=>sub_left_inj.mp h)
  have hcst:BX n d c = t*t+t*(t-c).choose 2+
      (d*(t-c)*t+d*t+(t-c)*d.choose 2+(d+t)^2+(d+t)^2) := by
    dsimp[BX];change t*(t-c).choose 2+t^2+d*(t-c)*t+d*t+(t-c)*d.choose 2+n^2+n^2 = _;rw[←X];ring
  have bound(e:qF) (hJ:qD J<=p^e):qD S<=p^(BX n d c+e) := by
    rw[hcst,zF,zF,qS];exact hj.trans (uZ _ (hl.trans (uZ _ hJ)))
  have hcost := V17 N
  by_cases ha:F.a=0
  · obtain⟨e,he,eq⟩ := hJ (λz => M<=z.1.1.1∧z.1.1.1 <2*M ∧
        2*M<=z.1.2.1) ⊥ (F19 hM) (λi j h z _ => by
          rw[(R i).T20 (R j) ha h,yX];exact Submodule.zero_mem _)
    rw[finrank_bot,Nat.sub_zero] at eq;refine⟨_,Tail.Ba.M14 Z h hb H hc' ?_,bound e he⟩;rw[uM,hcost];have O := (WU (α:=qL)).mpr eq
    simp only [uM,vF,uN hM,cZ,uD,M,HM] at O;unfold Tail.AP;linarith only [O]
  let z := R ⟨l,rfl⟩;let a' := Units.mk0 F.a ha;let f' := z.f.comp F.incl;let U := Ae (g l.1) a' f';let vq := c-vZ (qB p) U
  obtain⟨e,he,eq⟩ := hJ (λz => z.1.2.1 < d-2*M) U (A21 d M) (by
    intro i j _ y hy;let b := uU (v j y-v i y);have hz := Co.mp (z.central b);refine⟨⟨hz.2.1,hz.2.2,?_⟩,Top.FM.KA p (g l.1) ⊤ hz.1⟩
    change g l.1 (z.f (F.incl b)) = (f' b)^((a'^2:(qB p)ˣ):qB p).val;rw[z.onW,←zD]
    have hb:b^((a'^2:(qB p)ˣ):qB p).val = uU (F.a^2•(v j y-v i y)) := by
      apply uA.injective;rw[toAdd_pow,←zV (qB p),vR,Units.val_pow_eq_pow_val];rfl
    rw[hb]
    exact qC z.f ((R i).U17 (R j) ha y hy))
  let r := Ar.AR n p l.1.val a';have hbad:Tail.bound a < r := lt_of_le_of_lt x (Ar.Sv.mp (D l.1.2) _)
  have hdef:r<=n-d-c+2*M+vq := by
    have H:=K15 (g l.1) a' f' (z.data.inj.comp F.inj)
    have Q:=hP a' rfl;change n-Top.e p (g l.1) a'-kB p (qD (Top.C p (g l.1) (a'^2)))<=_;unfold vq U;omega
  refine⟨_,Tail.Ba.E19 (r:=r) Z h hb H hc' (le_refl _) (uK vq) ?_
    (Or.inr ?_) ?_,bound e he⟩
  · have O := (WU (α:=qL)).mpr hdef
    rw[uM,uM,vF,uN (by omega:c<=n-d),uN (by omega:d<=n),
      cZ,show(M:qL) = _ from HM a] at O
    linarith only [H,O]
  · rw[←Tail.V16]
    exact_mod_cast hbad
  · rw[uM,hcost]
    have O := (WU (α:=qL)).mpr eq
    rw[uM,vF,vF,uD,uD,
      uN hM,vF,cZ,show(M:qL) = _ from HM a] at O
    unfold Tail.AP;linarith only [O]
end GT
end
section
namespace HI
open Recon BU
open scoped commutatorElement
variable{G:Type*}[qN G]{p d w x u:qF}
def action(a:G):qJ (qM G):=TT (H:=qM G) a
def arr(a b:G):qM G:=⟨⁅a,b⁆,uP (vV a) (vV b)⟩
lemma data(a:qP d->G):Bd (qM G).subtype a (λi=>action (a i)) (λi j=>arr (a i) (a j)):=⟨uT,λ_ _=>rfl,λ_ _=>rfl⟩
end HI
end
section
namespace H9
open Subgroup
variable{d d₀:qF}
variable{W X:Type*}[qN W]
variable{A:qP d->qJ W}
open Recon
open scoped commutatorElement IsMulCommutative
variable{p n:qF}{H:Type*}[qN H]{f:W→*H}{x:qP d->H}{c:qP d->qP d->W}
def word(a:qJ W)(v:W):qF->W|0=>1|m+1=>a (word a v m)*v
lemma Qk(h:Bd f x A c)(i j:qP d){u:W}(k:f u=x i^p):word (A i) (c i j) p=u*(A j u)⁻¹:=by
 let o(m:qF):f (word (A i) (c i j) m)=⁅x i^m,x j⁆:=by
  induction m with
  |zero=>simp[word]
  |succ m q=>
   rw[word,qT,h.act,q,h.comm,xG,fH]
 apply h.inj;rw[o,qT,jN,h.act,k,fF];simp[qS]
variable[Qp p][qI W]{w m s:qF}
def BX(d w d₀ m:qF):=w*d.choose 2-m*(d₀-m).choose 2
open Finset
def J8(p:qF)(A:qP d->qJ W):Set W:={z | (∀i,A i z=z)∧z^p=1}
private lemma sel(k:qD W=p^w)(r:qF)(J:qH (qP d))(S:qA W) (h:qD S<=p^(w-m+r)) (v:qD (J8 p A)<=p^(w-m)):
 ∃K⊆J,J.card-r<=K.card∧∃T:Set W,qD T<=p^(w-m)∧∀z∈S,(∀i∉K,A i z=z)→((∀i,A i z=z)->z∈J8 p A)→z∈T:=by
 induction r generalizing J S with
 | zero=>exact⟨J,jT,by simp,S,h,λ_ t _ _=>t⟩
 | succ r ih=>
  by_cases b:∀i∈J,∀z∈S,A i z=z
  ·refine⟨J,jT,xS _ _,_,v,λz t f g=>g (λi=>?_)⟩
   by_cases o:i∈J
   ·exact b _ o _ t
   exact f _ o
  push Not at b
  obtain⟨i,hi,z,hz,e⟩:=b
  let U:=S⊓(A i).toMonoidHom.eqLocus (MonoidHom.id W)
  have a:qD U<p^(w-m+r+1):=(card_lt_of_lt (show U<S from cM inf_le_left (λg=>e (g hz).2))).trans_le h
  have c:qD U<=p^(w-m+r):=by
   obtain⟨j,hj⟩:=kA.mp ((show jL p W from by exact kD k).to_subgroup U)
   rw[hj] at a ⊢;exact vL (qU:p.Prime).pos (Nat.le_of_lt_succ ((ZD (qU:p.Prime).one_lt).mp a))
  obtain⟨K,u,y,T,t,f⟩:=ih (J.erase i) U c
  refine⟨K,u.trans (erase_subset _ _),by have:=card_erase_add_one hi;omega,T,t,λz a b=>f z ⟨a,b i (λh=>notMem_erase _ _ (u h))⟩ b⟩
omit [qI W] in
lemma S19(a:qJ W)(v z:W)(j:z∈center W)(k:a z=z)(m:qF):word a (v*z) m=word a v m*z^m:=by
 induction m with
 |zero=>simp[word]
 |succ m o=>
  let b:zC v z:=qQ.mp j v;rw[word,word,o,qT,zD,k,qS,(b.pow_right m).symm.left_comm,
   vI,qS]
lemma SQ[qI X](k:qD W=p^w)(c:d₀<=d) (g:m<=w) (v:qD (J8 p A)<=p^(w-m)) {B:X->Type*} [∀a,qN (B a)] (f:∀a,W→* B a) (y:∀a,qP d->B a) (arr:X->qP d->qP d->W) (o:vN arr)
  (h:∀a,Bd (f a) (y a) A (arr a)) (n:∀i:qP d,i.1 < d₀→ ∃u:W,∀a,f a u=y a i^p):qD X<=p^BX d w d₀ m:=by
 classical
 rcases gB X with hX | hX
 ·simp
 have l(a b:X) (r:∀i j,i < j->arr a i j=arr b i j) (i j):arr a i j=arr b i j:=by
  rcases lt_trichotomy i j with e|rfl|e
  ·exact r i j e
  ·apply(h a).inj
   have d(t:X):arr t i i=1:=(h t).inj (by rw[(h t).comm,commutatorElement_self,jE])
   rw[d,d]
  have d(t:X):arr t i j=(arr t j i)⁻¹:=(h t).inj (by rw[jN,(h t).comm,(h t).comm,fJ])
  rw[d,d,r _ _ e]
 let J:=univ.image (yD c)
 have r:J.card=d₀:=by unfold J;rw[card_image_of_injective _ (Fin.castLE_injective _),card_univ,wB]
 obtain⟨K,u,y,T,t,f'⟩:=sel k m J (center W) (by rw[zW g,←k];exact vD _ uT) v
 let P(z:DH.BQ (qP d)):=z.1.1∈K∧z.1.2∈K
 have b:(d₀-m).choose 2<=qD (WC P):=by
  rw[←r]
  refine(xX _ y).trans ?_
  rw[←Fintype.card_coe,←Fintype.card_product_filter_lt,←zZ,←jG]
  exact vD (λz:DH.BQ K=>⟨⟨(z.1.1.1,z.1.2.1),z.2⟩,z.1.1.2,z.1.2.2⟩)
   (λ_ _ e=>qV (zI (qV (qC (λz=>z.1.1.1) e)) (qV (qC (λz=>z.1.1.2) e))))
 have I:vN (λa:X=>λz:DH.BQ (qP d)=>arr a z.1.1 z.1.2):=λa b e=>o (funext λi=>funext (l a b (λi j h=>zB e ⟨(i,j),h⟩) i))
 suffices ∃e,qD X<=p^e∧e+m*(d₀-m).choose 2<=w*d.choose 2 by
  obtain⟨e,he,h⟩:=this
  exact he.trans (vL (qU:p.Prime).pos (by unfold BX;omega))
 refine CO.slots _ I P k b T t g (λx y=>x⁻¹*y) (λ_ _ _=>fN) ?_
 rintro a b e ⟨⟨j,l⟩,hjl⟩ ⟨hj,hl⟩
 obtain⟨i,_,he⟩:=bQ.mp (u hj)
 have q:j.1 < d₀:=by change i.castLE c=j at he;rw[←he];exact i.isLt
 let z:=(arr a j l)⁻¹*arr b j l
 have Z:arr a j l*z=arr b j l:=zP _ _
 have V: z∈center W:=(h a).MI (h b) j l
 refine f' z V ?_ ?_
 ·intro i hi
  have row(y) (hy:y∈K):arr a i y=arr b i y:=by
   rcases lt_trichotomy i y with f|rfl|f
   ·exact e ⟨(i,y),f⟩ (λg=>hi g.1)
   ·contradiction
   have d(t:X):arr t i y=(arr t y i)⁻¹:=(h t).inj (by rw[jN,(h t).comm,(h t).comm,fJ])
   rw[d,d,e ⟨(y,i),f⟩ (λg=>hi g.2)]
  have E:=(h b).Ld i j l
  rw[←row j hj,←row l hl,←Z,←qS,(h a).Ld,qT] at E
  simp only [qS,mul_right_inj] at E
  rw[←qS,qQ.mp V] at E
  exact mul_right_cancel E.symm
 intro x;refine⟨x,?_⟩;obtain⟨v,hv⟩:=n j q
 have E:=S19 (A j) (arr a j l) z V (x j) p
 rw[Z,Qk (h _) j l (hv _),Qk (h _) j l (hv _),ZT,mul_eq_left] at E
 exact E
omit [qI W] in
lemma S18(h:Bd f x A c)(j:closure (zJ x)= ⊤)(v:W)(a:∀i,A i v=v):f v∈center H:=by
 have e:closure (zJ x)<=fB ({f v}:Set H):=by
  apply(yG _).mpr;rintro _ ⟨i,rfl⟩;have b:=h.act i v;rw[a,ZT,xO] at b;exact bY.mpr b
 rw[j] at e;exact qQ.mpr λy=>bY.mp (e (vV y))
end H9
end
section
namespace PG
variable{p n d w:qF}[Qp p]{G:Type*}[qN G]
variable[qI G]
def J2(p:qF)(G:Type*)[qN G]:G→*G⧸qM G:=by
 let _:IsMulCommutative (G⧸qM G):=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr jT;let q:=kM (qM G)
 exact MonoidHom.mk' (λx=>q (x^p)) (λx y=>by
  rw[zD,qT,zD,zD];exact(show zC (q x) (q y) from mul_comm' (q x) (q y)).mul_pow p)
lemma A16(l:d+w<=n)(j:qD G=p^n)(k:qD (qM G)=p^w) (b:qD (G⧸GrF G)=p^d):qD (J2 p G).range<=p^(n-d-w):=by
 let f:=kM (qM G);have c:=kD j;have g:=BU.Gw c;have e:=Subgroup.relIndex_mul_card (qM G) (GrF G);rw[inf_eq_left.mpr g,k] at e
 have v:(qM G).relIndex (GrF G)=
   qD ((GrF G).map f):=by
  rw[←Subgroup.relIndex_ker,cA]
 rw[v] at e;refine(yU (show(J2 p G).range<=(GrF G).map f from ?_)).trans ?_
 ·rintro _ ⟨x,rfl⟩
  exact⟨x^p,(Denom.Fo c x x).1,rfl⟩
 apply le_of_mul_le_mul_left _ (TE (qU:p.Prime).pos d)
 apply le_of_mul_le_mul_right _ (TE (qU:p.Prime).pos w)
 rw[qS,e,←b,←uE,j,b,←zF,←zF,show d+(n-d-w)+w=n by omega]
lemma E14(l:d+w<=n)(j:qD G=p^n)(k:qD (qM G)=p^w) (c:qD (G⧸GrF G)=p^d):∃x:qP d->G,uH (zJ x)= ⊤ ∧∀i:qP d,i.1 < d-(n-d-w)->(x i)^p∈qM G:=by
 have g:=kD j;let K:=(J2 p G).ker;let C:=GrF G;let B:=C⊔K;obtain⟨t,ht⟩:=kA.mp (g.to_subgroup C);obtain⟨r,hr⟩:=kA.mp (g.to_subgroup B)
 have v:=(qU:p.Prime).one_lt
 have o:d+t=n:=by
  apply kE v;change p^(d+t)=p^n;rw[zF,←ht,←c,←uE,j]
 have s:t<=r:=(kO v).mp
  (ht.symm.trans_le ((yU (show C<=B from le_sup_left)).trans_eq hr))
 have u:r<=n:=(kO v).mp (hr.symm.trans_le ((vD B.subtype uT).trans_eq j))
 have A:n<=r+(n-d-w):=by
  have e:=jO (yU (show K<=B from le_sup_right))
   (A16 l j k c)
  unfold K at e;rw[Subgroup.card_ker_mul_card_range,j,hr,←zF] at e;exact(kO v).mp e
 let m:=r-t
 obtain⟨x,_,hx⟩:=Pivot.G9 (b:=m) (C:=C) (W:=B) g
  (λx _:K=>x.val) (λx _=>Subgroup.mem_sup_right x.2) le_sup_left
  (λ_ hc h=>sup_le hc λz hz=>h ⟨z,hz⟩ 1)
  (by rw[ht,hr,←zF,zW s])
 obtain⟨y,_,hy⟩:=Pivot.G9 (b:=d-m) (C:=B) (W:=⊤) g
  (λz _=>z) (λ_ _=>trivial) le_top (λ_ _ h z _=>h z z)
  (by rw[TV,j,hr,←zF,show d-m+r=n by omega])
 let z (i:qP d):=if h:i.1 < m then (x ⟨_,h⟩).val else y ⟨i.1-m,by omega⟩
 refine⟨z,frattini_nongenerating ?_,λi hi=> ?_⟩
 ·refine top_unique (hy.ge.trans (sup_le ?_ ?_))
  ·rw[←hx]
   refine sup_le le_sup_right ((yG _).mpr ?_);rintro _ ⟨i,rfl⟩
   exact WJ (uF ⟨i.castLE (by omega),by simp[z,i.isLt]⟩)
  ·apply(yG _).mpr
   rintro _ ⟨i,rfl⟩
   exact WJ (uF ⟨⟨m+i.1,by omega⟩,by simp[z]⟩)
 ·have D:i.1 < m:=by omega
  simp only [z,dif_pos D];exact (yF _).mp (x _).2
end PG
end
section
open scoped Classical
namespace D3
open Recon H9 BU
variable{p n d w u d₀ a:qF}[Qp p]{ι:Type*}[qI ι]{W:Type*}[qN W][qI W]
open HI
open scoped IsMulCommutative
omit [Qp p] in
lemma index{G:Type*}[qN G][qI G] (j:qD (An p G)=p^(w-u)) {x:qP d->G} (k:uH (zJ x)= ⊤):qD (J8 p (λi=>action (x i)))<=p^(w-u):=by
 rw[←j]
 exact vD (λv=>⟨v.1.1,v.1.2,S18 (data x) k _ v.2.1,qC jD v.2.2⟩)
  (λ_ _ h=>qV (qV (qC (λu:An p G=>u.1) h)))
lemma Z18(G:ι->Type*)[∀i,qN (G i)][∀i,qI (G i)] (g:∀i,qJ (G i)) (b:n+1 < p) (o:qD W=p^w) (m:∀i,qD (G i)=p^n) (s:∀i,qD (qM (G i))=p^w) (x:∀i,qP d->G i) (y:∀i,uH (zJ (x i))= ⊤) (E:d₀<=d)
  (F:∀i,∀k:qP d,k.1 < d₀->x i k^p∈qM (G i)) (A:qP d->qJ W) (H:u<=w) (J:qD (J8 p A)<=p^(w-u)) (K:∀i,∃e:W≃*qM (G i),∀k z,e (A k z)=action (x i k) (e z))
  (N:∀i j,(∃e:G i≃*G j,∀z,e (g i z)=g j (e z))->i=j):qD ι<=p^(d+n*d+w*d+BX d w d₀ (2*u/3)+n*d):=by
 choose e K using K;let f:=λi=>(qM (G i)).subtype.comp (e i).toMonoidHom;let c:=λi k l=>(e i).symm (arr (x i k) (x i l))
 have hf(i:ι):(f i).range=qM (G i):=by
  unfold f
  rw[wN,jW.mpr (e i).surjective,
   ←vW,WB]
 have ha(i):Bd (f i) (x i) A (c i):=by
  refine⟨uT.comp (e i).injective,λk z=>qC jD (K i k z),?_⟩;exact λk l=>qC jD ((e i).apply_symm_apply (arr (x i k) (x i l)))
 rcases gB ι with hi|hi
 ·simp
 let D:(qP w->qP p)≃W:=
  (Finite.equivFinOfCardEq (show qD (qP w->qP p)=p^w by simp)).trans
   (Finite.equivFinOfCardEq o).symm
 have pack(i):∃t:Dg p n d w,(∀l k,k<=l->(t.2.1 l k).val=0)∧
   ∀l,x i l^(p^(t.1.1 l).val)=word (x i) (t.2.1 l)*f i (D (t.2.2 l)):=by
  obtain⟨z,hz⟩:=JO (kD (m i)) (s i)
  obtain⟨t,h⟩:=MA (kD (m i)) (m i) jT (s i) (y i) hz
  obtain⟨r,hr⟩:=hz.FK (qU:p.Prime).pos (s i)
  refine⟨⟨t.1,t.2.1,λl=>D.symm ((e i).symm (r (t.2.2 l)))⟩,h.support,λl=>?_⟩
  rw[ZM,h.power,←hr];exact qC (λz:qM (G i)=>word (x i) (t.2.1 l)*z.1) (TI _ _).symm
 choose t hs ht using pack
 choose! v hv using λi (k:qP d) (h:k.1<d₀)=>show ∃z,f i z=x i k^p by
  change x i k^p∈(f i).range;rw[hf];exact F i k h
 obtain⟨j,hj⟩:=E9 v (show qD (qP d->W)<=p^(w*d) by rw[vJ,o,zK,jY])
 let I:={i// v i=v j};let c'(i:I):=c i.1;let C:=zJ c';let r (z:C):=z.2.choose;have hr(z:C):c (r z).val=z.1:=z.2.choose_spec
 have Q:qD C<=p^BX d w d₀ (2*u/3):=by
  apply SQ (A:=A) o E (by omega)
   (J.trans (vL (qU:p.Prime).pos (by omega)))
   (B:=λz:C=>G (r z).val) (λz=>f (r z).val)
   (λz=>x (r z).val) jD uT
  ·intro z
   rw[←hr z];exact ha _
  ·exact λk O=>⟨v j k,λz=>(qC (f (r z).val) (zB (r z).2.symm k)).trans (hv _ k O)⟩
 let code(i:I):Dg p n d w×C:=(t i.1,⟨_,i,rfl⟩)
 have same(i l:I) (h:code i=code l):∃e:G i.1≃*G l.1,∀k,e (x i.1 k)=x l.1 k:=by
  have R:t i.1=t l.1:=qC cK h;have S:c i.1=c l.1:=qC (λz=>z.2.1) h
  let z:=λk=>(x i.1 k,x l.1 k)
  let q:=t l.1
  have P(k):z k^(p^(q.1.1 k).val)∈BG ((f i.1).prod (f l.1)).range z k:=by
   have G:=ht i.1;rw[R] at G
   have r:z k^(p^(q.1.1 k).val)=word z (q.2.1 k)*((f i.1).prod (f l.1)) (D (q.2.2 k)):=by rw[Cu];exact zI (G k) (ht _ k)
   rw[r];exact(BG _ _ _).mul_mem (Fz _ _ (hs _ k)) (Cx _ _ _ ⟨_,rfl⟩)
  obtain⟨e,H,_⟩:=CO.joint (ha i.1) (ha l.1) (by rw[S];intros;rfl) (y _) (y _)
   (l:=λk=>p^(q.1.1 k).val) (λ_=>TE (qU:p.Prime).pos _) (by rw[uV,o,←zF,q.1.2,m])
   ((m _).trans (m _).symm) P
  exact⟨e,H⟩
 have h:=M1 (λi:I=>G i.1) (λi=>x i.1) (λi=>g i.1)
  code (λi=>m _) (λi=>y _) same (λi l e=>qV (N _ _ e))
 rw[jS] at h;refine hj.trans ((uZ _ h).trans ?_);have T:=(M3 p n d w).trans (kU _ (jJ b.le d));refine(uZ _ (kU _ (jO T Q))).trans ?_
 exact le_of_eq (by ring)
end D3
end
section
namespace Hu
open BU H9 Recon HI D3
open scoped Classical commutatorElement
variable{p n d w u a:qF}[Qp p]{ι W G:Type}[qN W][qN G]
variable{s:qF}
private def cost(d w u s:qF):=s*w*u+d*s*u+s^2*u
set_option maxHeartbeats 1200000 in
private lemma trans[qI W] (G:ι->Type) [∀i,qN (G i)][∀i,qI (G i)] (x:∀i,qP d->G i) (y:∀i,qP s->G i) (o:∀i,⁅uH (zJ (y i)),uH (zJ (y i))⁆ = qM (G i)) (C:qA W) [C.Normal] (n:C<=vK W) (A:qD W=p^w)
  (B:qD (W⧸C)=p^u) (e:∀i,W≃*qM (G i)) (D:∀i,∀z∈C,(e i z).val∈An p (G i)):∃(T:Type) (_:qI T) (r:ι->T),qD T<=p^cost d w u s ∧∀i j,r i=r j→ ∃E:qM (G i) ≃* qM (G j),
    ∀k z,E (action (x i k) z)=action (x j k) (E z):=by
 let V:=qP d ⊕ qP s;let v (i:ι):V->G i:=wS (x i) (y i);let a (i:ι) (k:V):=((e i).trans (action (v i k))).trans (e i).symm
 let f (i:ι):=(qM (G i)).subtype.comp (e i).toMonoidHom;let c (i:ι) (k l:V):=(e i).symm (arr (v i k) (v i l))
 have ha(i k z):e i (a i k z)=action (v i k) (e i z):=TI _ _
 have h (i):Bd (f i) (v i) (a i) (c i):=
  ⟨uT.comp (e i).injective,λk z=>qC jD (ha i k z),
   λk l=>qC jD (TI (e i) (arr (v i k) (v i l)))⟩
 have fix(i k z) (F:z∈C):a i k z=z:=by
  apply(h i).inj;rw[(h i).act,qQ.mp (show f i z∈vK (G i) from(D i z F).2.1),fI]
 obtain⟨t,_,ht⟩:=Pivot.G9 (W:=⊤) (C:=C) (b:=u) (kD A)
  (λw _=>w) (λ_ _=>trivial) le_top (λK _ h w _=>h w w)
  (by rw[TV,←B,←uE])
 let T:=(qP s->qP u->W)×(V->qP s->W⧸C);let r (i:ι):T:=(λk l=>a i (.inr k) (t l),λk l=>kM C (c i k (.inr l)))
 refine⟨T,inferInstance,r,?_,λi j E=>⟨(e i).symm.trans (e j),?_⟩⟩
 ·simp only [T,V,cost,jS,vJ,Nat.card_sum,zK,A,B,←zF,←jY]
  exact le_of_eq (qC (p^ ·) (by ring))
 have eq(k l):kM C (c i k (.inr l))=kM C (c j k (.inr l)):=
  zB (zB (qC TL E) k) l
 have same(k):a i (.inr k)=a j (.inr k):=Pivot.same ht
  (λz F=>(fix i _ z F).trans (fix j _ z F).symm)
  (λl=>zB (zB (qC cK E) k) l)
 have diff(k l):∃z∈C,c j k (.inr l)=c i k (.inr l)*z:=
  ⟨_,WL.mp (eq k l),(zP _ _).symm⟩
 intro b w;let k:V:= .inl b;let L:=(a i k).toMonoidHom.eqLocus (a j k).toMonoidHom
 have g:qM (G i)<=L.map (f i):=by
  rw[←o];apply JQ
  ·rintro _ ⟨l,rfl⟩ _ ⟨z,F,rfl⟩
   refine⟨_,?_,(h i).act (.inr l) z⟩;change a i k z=a j k z at F;change a i k (a i (.inr l) z)=a j k (a i (.inr l) z);obtain⟨t,ht,et⟩:=diff k l
   have H:=(h j).HX k (.inr l) z
   rw[←same,←F,et,←qS,qS (c i _ _),
    ←qQ.mp (n ht),←qS,← (h i).HX] at H
   exact(mul_right_cancel (mul_right_cancel H)).symm
  rintro _ ⟨l,rfl⟩ _ ⟨m,rfl⟩;refine⟨_,?_,(h i).comm (.inr l) (.inr m)⟩;obtain⟨z,F,ez⟩:=diff (.inr l) m;have H:=(h j).Ld k (.inr l) (.inr m)
  obtain⟨u,U,eu⟩:=diff k l;obtain⟨v,V,ev⟩:=diff k m
  have mov(x)(hx:x∈C)(y:W):zC x y:=(show zC y x from qQ.mp (n hx) y).symm
  rw[←same,←same,eu,ev,ez,qT,qT,qT,fix i _ _ U,fix i _ _ V,fix j _ _ F] at H
  simp only [qS,(mov _ U _).left_comm,(mov _ U z).eq] at H
  simp only [(mov _ V _).left_comm] at H
  simp only [(mov _ F _).left_comm] at H
  simp only [←qS,mul_left_inj] at H
  rw[(h i).Ld] at H;exact mul_right_cancel (mul_right_cancel H)
 obtain⟨z,F,ez⟩:=g w.2;have ew:e i z=w:=qV ez;change a i k z=a j k z at F;rw[←ew];change e j ((e i).symm (action (v i k) (e i z)))=action (v j k) _;rw[←ha]
 simp only [MulEquiv.trans_apply,MulEquiv.symm_apply_apply,F,ha]
variable[qI ι]
lemma R18{δ:qL}(j:Tail.Et a<=n)(h:Tail.Size n d w δ)(hb:Tail.CQ n d w δ)(k:u<=w)(b:Tail.AU a Tail.AT<=(u:qL)+δ){d₀:qF}(c:d₀<=d)(g:(d:qL)-δ<=d₀)(e:100*s<=d):Tail.Ba a Tail.AT n (↑(w*w+w*u.choose 2+(cost d w u s+(d+n*d+w*d+BX d w d₀ (2*u/3)+n*d)):qF)):=by
 let m:=2*u/3;let v:m<=u:=by unfold m;omega
 let o:(u:qL)<=w:=by exact_mod_cast k
 let i:m<=d₀:=by
  exact_mod_cast (show(m:qL)<=d₀ by linarith only [WU (α:=qL) |>.mpr v,o,hb.2.2,g,(Tail.Size.LN hb).2,h.d0])
 let r:=jO (v.trans k) (xX 2 ((xS d₀ m).trans c));let t:=qO h.d_le h.Bj;let x:=fR h.w_le h.d_le h.d0 h.Bj;let y:=fM h.w0 h.w_le 2;let z:=qO (Tail.H5 j).one h.Bj
 apply Tail.Ba.H23 h hb (uK _) o (uK m)
  (by exact_mod_cast (show 3*m<=2*u by unfold m;omega))
  (by exact_mod_cast (show 2*u<=3*m+3 by unfold m;omega)) g (uK s)
  (by exact_mod_cast e) b
 unfold m at i r;simp only[cost,BX,uM,vF,uN r,
  uD,uN i,Tail.AP];unfold Tail.AT;push_cast;linarith only [t,x,h.d_le,y,zL h.w0 (uK u),z,fD (n:qL)]
end Hu
end
section
namespace GT
open Finset AA Recon Filter
open scoped Classical
variable{p n a K d w b u:qF}
abbrev Key:=qF×qF×qF×qF×qF
def JL(n:qF)(i:Key):=
 let(s,d,w,b,u):=i
 s<=d∧d+w<=n∧b<=w∧u<=w
def keys(n:qF):qH Key:=
 let F:=range (n+1)
 (F ×ˢ F ×ˢ F ×ˢ F ×ˢ F).filter (JL n)
lemma X18(j:n+1 < p)(k:3<=n):(keys n).card<=p^(n^2):=by
 refine(bR _ _).trans ?_;simp[card_product,card_range]
 rw[show(n+1)*((n+1)*((n+1)*((n+1)*(n+1))))=(n+1)^5 by ring]
 exact(jJ j.le 5).trans (vL (by omega)
  (show 5<=n^2 from xY (by decide:5<=3^2) (jJ k 2)))
variable[Qp p]
def family(n p K:qF)[Qp p](i:Key):qH (A6 n p):=
 let(s,d,w,b,u):=i
 (Ar.Cl n p K).filter λo=>Fits p d w b u (Ah o) ∧
  ∃j:s<=d,EW.Fits (Ah o) p n d w b s j
lemma J21(o:A6 n p)(j:o∈Ar.Cl n p K):∃i∈keys n,o∈family n p K i:=by
 let⟨d,w,b,u,v,hb,y,h⟩:=V21 (p:=p) (n:=n) (Ah o) (zK _)
 let⟨s,k,q⟩:=EW.Eu (G:=Ah o) (p:=p) (n:=n) (zK _) h.1 h.2.1 h.2.2.1 hb (by omega)
 refine⟨(s,d,w,b,u),?_,bB.mpr ⟨j,h,k,q⟩⟩;simp[keys,bB,bP,mem_range,JL];omega
open BU H9 HI D3 Isotr
open scoped commutatorElement
set_option maxHeartbeats 1800000 in
lemma T21(c:10000<=n)(B:n+1 < p)(D:Tail.Et a<=n) (E:Tail.bound a<=K) (i:Key) (F:i∈keys n):QS a n p (family n p K i):=by
 rcases i with ⟨s,d,w,b,u⟩
 obtain⟨H,hdn,hb,hu⟩:s<=d∧d+w<=n∧b<=w∧u<=w:=(bB.mp F).2;let S:=family n p K (s,d,w,b,u);have N:∀o∈S,Fits p d w b u (Ah o):=λ_ R=>(bB.mp R).2.1
 have hsel(i:S):EW.Fits (Ah i.1) p n d w b s H:=
  (bB.mp i.2).2.2.choose_spec
 have h:Tail.Size n d w (↑(n-d-w:qF)):=by
  refine⟨by positivity,by positivity,by positivity,?_⟩
  exact_mod_cast (show d+w+(n-d-w)=n by omega)
 rcases gB ↥S with hι | hι
 ·exact⟨0,Tail.Ba.QT (by rw[uI];positivity),by simp⟩
 let G:=λi:S=>Ah i.1;let g:=λi:S=>mark i.1;have hG(i:S):qD (G i)=p^n:=zK _;have hw(i:S):qD (qM (G i))=p^w:=(N i.1 i.2).2.1;have O:=GY S
 unfold EW.Fits at hsel;choose z u' t hz hu' htail hspan ht hh hL using hsel
 by_cases R:¬Tail.CQ n d w (↑(n-d-w:qF))∨(d:qL)<=200*(kept n s:qL)
 ·choose P Q hb' hP using htail
  have U:=hh hι.some
  have V:=Pivot.count (hb:=hb) G g z u' (yD H) t P Q hG hw
   hz hu' hspan ht hP O B.le (by omega)
   _ hL (EW.X19 _ _ _ _) (show kept n s/2<=b by omega)
  refine⟨_,Kj.cost h (Tail.H5 D).one R H hb U,?_⟩;rw[Kj.AQ,zF,ZW];exact V.trans (Nat.le_mul_of_pos_left _ (qU:p.Prime).pos)
 push Not at R
 obtain⟨bal,hs⟩:=R
 have X:100*s<=d:=by
  have Y:n<=2*d:=by exact_mod_cast bal.1
  have Z:200*kept n s < d:=by exact_mod_cast hs
  unfold kept at Z;omega
 rcases le_total ((u:qL)+↑(n-d-w:qF)) (Tail.AU a Tail.AT) with hr|hrad
 ·exact near D E h bal hu hr S (filter_subset _ _) N
 have hC(i:S):qD (An p (G i))=p^(w-u):=(N i.1 i.2).2.2.2;let y (i:S):=z i∘yD H
 have hy(i:S):⁅uH (zJ (y i)),uH (zJ (y i))⁆ = qM (G i):=by
  have l (j):y i j∈uH (zJ (y i)):=uF ⟨j,rfl⟩
  exact ML (kD (hG i)) _ (hspan i _ le_sup_right
   (λj k=>WJ (uP (l j) (l k))))
 choose x hx hs using λi=>PG.E14 hdn (hG i) (hw i) (N i.1 i.2).1
 have hshort:(d:qL) - ↑(n-d-w:qF)≤ ↑(d-(n-d-w):qF):=by
  rw[sub_le_iff_le_add]
  exact_mod_cast (show d<=d-(n-d-w)+(n-d-w) by omega)
 obtain⟨M,hM,hE⟩:=LE.laws G (λi=>qM (G i)) (λi=>kD (hG i))
  (λ_ _ h=>(Co.mp h).1) hw hC (xS _ _)
 rw[ZH hu] at hM;let m:=xA M;obtain⟨j,hj⟩:=E9 m hM;let I:={i// m i=m j};let _:zS I:=⟨⟨j,rfl⟩⟩;let W:=qM (G j);let C:=(An p (G j)).subgroupOf W
 have hCW:An p (G j)<=W:=λ_ hz=>(Co.mp hz).1
 have V:C<=vK W:=λz hz=>qQ.mpr λv=>
  qV (qQ.mp (Co.mp hz).2.1 v.1)
 have hcard:qD C=p^(w-u):=
  (zG (Subgroup.subgroupOfEquivOfLe hCW).toEquiv).trans (hC j)
 let _:=Subgroup.normal_of_le_center V
 have hq:qD (↥W⧸C)=p^u:=by
  apply wC (xJ:0 < qD C);rw[←uE,hcard,←zF,xV hu];exact hw j
 choose e he using λi:I=>hE j i.1 (qC jD i.2)
 obtain⟨T,hT,r,hr,hr'⟩:=Hu.trans (λi:I=>G i.1) (λi=>x i.1)
  (λi=>y i.1) (λi=>hy i.1) C V (hw j)
  hq e he
 obtain⟨k,hk⟩:=E9 r hr;let J:={i// r i=r k};let t (i:J):=i.1.val;let l:=k.1;let A:=λb=>action (x l b)
 have N:=Z18 (λi:J=>G (t i)) (λi=>g (t i)) B (hw l)
  (λi=>hG (t i)) (λi=>hw (t i)) (λi=>x (t i)) (λi=>hx (t i))
  (xS d (n-d-w)) (λi=>hs (t i)) A hu (D3.index (hC l) (hx l))
  (λi=>hr' k i.1 i.2.symm)
  (λi j e=>qV (qV (O (t i) (t j) e)))
 refine⟨_,(Hu.R18 D h bal hu
  hrad (xS d (n-d-w)) hshort X),?_⟩
 rw[zF,zF p (Hu.cost _ _ _ _)];exact hj.trans (uZ _ (hk.trans (uZ _ N)))

-- Assemble the bounds for the separate families of groups.
lemma tail:Ar.GK:=by
 intro a;refine⟨Tail.bound a,?_⟩;intro K w;filter_upwards [bV (Tail.Et a),bV 10000] with n q o
 let prime:=
  Bn.mpr ⟨1,one_pos,0,λ_ _ j _=>j⟩;filter_upwards [prime,(bX (n+1)).filter_mono Ak] with p j k
 let _:Qp p:=⟨j⟩
 apply Tail.W11 j.two_le (Tail.H5 q).large
  (Ar.Cl n p K) (keys n) (family n p K) (X18 k (by omega)) J21
 intro i y;let⟨E,v,u⟩:=T21 o k q w i y;exact⟨E,v,by simpa only[jG,Fintype.card_coe] using u⟩
end GT
end
end

-- Apply the bound to prove eventual failure, then specialize to Higman’s conjecture.
theorem eventual_failure : EventualFailure := failure_of_tail GT.tail
end Porc
end

-- 在同余类 1 上取分母为 1。用 1 % M 作下标也涵盖 M = 1。
theorem OMA.disproof : ¬ (type_of% @OMA.S_higman_porc_conjecture.main) := by
  intro porc
  obtain ⟨n, failure⟩ := Porc.eventual_failure
  obtain ⟨M, hM, f, formula⟩ := porc n
  let r : Fin M := ⟨1 % M, Nat.mod_lt 1 hM⟩
  obtain ⟨p, _, hp, hmod, _, hne⟩ :=
    failure n le_rfl M hM (f r) 1 one_ne_zero 0
  have hr : (⟨p % M, Nat.mod_lt p hM⟩ : Fin M) = r := Fin.ext hmod
  apply hne
  rw [Polynomial.eval_one, div_one, ← hr]
  exact formula p hp
