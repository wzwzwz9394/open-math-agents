import OMAStatements.S_arxiv_2611_22414
import Mathlib
-- Credit: @MattGaiser
-- Gaussian QR moments, orthogonal spherical inversion by adjacent exchanges and a contour shift.
-- Portions adapted from lefttosolve2/open-math-agents under Apache-2.0:
-- #146789 hehz2020, #142127 perturbedmuffin, #222737 aleph-rho, #307075 Ciphore,
-- #298401 sknowledge1, #311176 granaria.
namespace OMA.aC
open OMA.S_arxiv_2611_22414
open Filter MeasureTheory Set Real ProbabilityTheory
open scoped Topology BigOperators NNReal
private def pairWeight_eq (z:ℂ):
   - z* Complex.tan (Real.pi* z)=
   (Complex.Gamma (z+1/2)/ Complex.Gamma z) *
   (Complex.Gamma (- z+1/2)/ Complex.Gamma (- z)):=by
 by_cases hz: z=0
 · simp [hz,Complex.Gamma_zero]
 have hnum:=Complex.Gamma_mul_Gamma_one_sub (z+1/2)
 rw [show (1:ℂ)-(z+1/2)= - z+1/2 by ring,
   show (Real.pi:ℂ)*(z+1/2)=(Real.pi:ℂ)* z+(Real.pi:ℂ)/2 by ring,
   Complex.sin_add_pi_div_two] at hnum
 have hrec:=Complex.Gamma_add_one (- z) (neg_ne_zero.mpr hz)
 have href:=Complex.Gamma_mul_Gamma_one_sub z
 rw [show (1:ℂ)- z= - z+1 by ring,hrec] at href
 have hden: Complex.Gamma z* Complex.Gamma (- z)=
     ((Real.pi:ℂ)/ Complex.sin (Real.pi* z))/(- z):=by
   apply (eq_div_iff (neg_ne_zero.mpr hz)).mpr
   calc _= Complex.Gamma z*(- z* Complex.Gamma (- z)):=by ring
        _=_:=href
 rw [div_mul_div_comm,hnum,hden,Complex.tan_eq_sin_div_cos]
 have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 by_cases hs: Complex.sin (Real.pi* z)=0
 · simp [hs]
 by_cases hc: Complex.cos (Real.pi* z)=0
 · simp [hc]
 field_simp [hc,hs,hpi,hz]
open Polynomial Matrix
def ladder_telescope (w:ℂ) (e:ℕ)
   (h:∀ l< e,Complex.Gamma (w+(l:ℂ)/2)≠0):
   let ab (z:ℂ):ℂ:= - z* Complex.tan (Real.pi* z)
   let a8 (z:ℂ):ℂ:=Complex.Gamma (z+1/2)/ Complex.Gamma z
   Complex.Gamma w*(∏ l∈ Finset.range e,ab (w+(l:ℂ)/2))=
   Complex.Gamma (w+(e:ℂ)/2)*∏ l∈ Finset.range e,a8 (-(w+(l:ℂ)/2)):=by
 let a8 (z:ℂ):ℂ:=Complex.Gamma (z+1/2)/ Complex.Gamma z
 let ab (z:ℂ):ℂ:= - z* Complex.tan (Real.pi* z)
 change Complex.Gamma w*(∏ l∈ Finset.range e,ab (w+(l:ℂ)/2))=
   Complex.Gamma (w+(e:ℂ)/2)*∏ l∈ Finset.range e,a8 (-(w+(l:ℂ)/2))
 have hpair (z:ℂ):ab z= a8 z* a8 (- z):=pairWeight_eq z
 induction e with
 | zero=>simp
 | succ e ih=>
   have hp:=h e (by omega)
   have hind:=ih (fun l hl=>h l (by omega))
   rw [Finset.prod_range_succ,Finset.prod_range_succ,← mul_assoc,hind,hpair]
   have shift: w+((e+1:ℕ):ℂ)/2= w+(e:ℂ)/2+1/2:=by push_cast;ring
   rw [shift]
   have hc: Complex.Gamma (w+(e:ℂ)/2)* a8 (w+(e:ℂ)/2)=
       Complex.Gamma (w+(e:ℂ)/2+1/2):=by
     unfold a8
     exact (mul_comm _ _).trans (div_mul_cancel₀ _ hp)
   rw [← hc]
   ac_rfl
def own_residue (e:ℕ):
   (∏ k∈ Finset.range e,
     Real.Gamma ((((e:ℝ)-(k:ℝ))/2)+1/2)/ Real.Gamma (((e:ℝ)-(k:ℝ))/2))=
     Real.Gamma (((e:ℝ)+1)/2)/ Real.Gamma (1/2):=by
 classical
 let F (v:ℕ):=Real.Gamma ((v:ℝ)/2)
 have hF {v:ℕ} (hv:0< v):F v≠0:=
   (Real.Gamma_pos_of_pos (by positivity)).ne'
 have hrev:
     (∏ k∈ Finset.range e,
       Real.Gamma ((((e:ℝ)-(k:ℝ))/2)+1/2)/ Real.Gamma (((e:ℝ)-(k:ℝ))/2))=
       ∏ j∈ Finset.range e,F (j+2)/ F (j+1):=by
   apply Finset.prod_bij (fun k _=>e-1- k)
   · intro k hk;have:=Finset.mem_range.mp hk;exact Finset.mem_range.mpr (by omega)
   · intro k hk l hl h;have:=Finset.mem_range.mp hk;have:=Finset.mem_range.mp hl;omega
   · intro j hj;have:=Finset.mem_range.mp hj
     exact ⟨e-1- j,Finset.mem_range.mpr (by omega),by omega⟩
   · intro k hk
     have hh:=Finset.mem_range.mp hk
     have hu: e-1- k+2=(e- k)+1:=by omega
     have hv: e-1- k+1= e- k:=by omega
     rw [hu,hv]
     simp only [F,Nat.cast_add,Nat.cast_one,Nat.cast_sub hh.le]
     congr 2;ring
 have htel (m:ℕ):(∏ j∈ Finset.range m,F (j+2)/ F (j+1))= F (m+1)/ F 1:=by
   induction m with
   | zero=>simp [hF (show 0<1 by decide)]
   | succ m ih=>
     rw [Finset.prod_range_succ,ih]
     have hp:=hF (show 0< m+1 by omega)
     field_simp [hp]
 rw [hrev,htel]
 simp [F]
def eO {b:ℂ} (hb: b≠0):
   Filter.Tendsto (fun u:ℂ=>u* Complex.Gamma (u* b)) (𝓝[≠] 0) (𝓝 b⁻¹):=by
 have hscale: Filter.Tendsto (fun u:ℂ=>u* b) (𝓝[≠] 0) (𝓝[≠] 0):=by
   apply tendsto_nhdsWithin_iff.mpr
   refine ⟨?_,eventually_of_mem self_mem_nhdsWithin (fun u hu=>?_)⟩
   · simpa using ((continuous_id.mul continuous_const).continuousAt (x:=(0:ℂ))).tendsto.mono_left
       nhdsWithin_le_nhds (f:=fun u:ℂ=>u* b)
   · exact mul_ne_zero hu hb
 have h:=(Complex.tendsto_self_mul_Gamma_nhds_zero.comp hscale).div_const b
 simp only [Function.comp_apply,one_div] at h
 apply h.congr'
 filter_upwards with u
 field_simp [hb]
def cS {ι κ: Type*} (dz: Finset ι) (regular: Finset κ)
   (cQ:ι→ℂ) (gap direction:κ→ℂ) (A:ℂ→ℂ)
   (hs:∀ i∈ dz,cQ i≠0)
   (hg:∀ j∈ regular,∀ k:ℕ,gap j≠-(k:ℂ)) (hA: ContinuousAt A 0):
   Filter.Tendsto (fun u:ℂ=>u^ dz.card *
     (A u*(∏ i∈ dz,Complex.Gamma (u* cQ i)) *
      ∏ j∈ regular,Complex.Gamma (gap j+ u* direction j)))
     (𝓝[≠] 0) (𝓝 (A 0*(∏ i∈ dz,(cQ i)⁻¹) *
      ∏ j∈ regular,Complex.Gamma (gap j))):=by
 have hsing:=tendsto_finsetProd dz (fun i hi=>eO (hs i hi))
 have hreg:=tendsto_finsetProd regular (f:=fun j (u:ℂ)=>Complex.Gamma (gap j+ u* direction j))
   (x:=𝓝[≠] 0) (a:=fun j=>Complex.Gamma (gap j)) (fun j hj=>by
     have ha: ContinuousAt (fun u:ℂ=>gap j+ u* direction j) 0:=by fun_prop
     have hc:=(Complex.continuousAt_Gamma (gap j) (hg j hj)).tendsto
     apply hc.comp
     simpa using ha.tendsto.mono_left nhdsWithin_le_nhds)
 apply (((hA.tendsto.mono_left nhdsWithin_le_nhds).mul hsing).mul hreg).congr'
 filter_upwards with u
 simp only [Finset.prod_mul_distrib,Finset.prod_const]
 ring
def e9 (e:ℕ):
   let a8 (z:ℂ):ℂ:=Complex.Gamma (z+1/2)/ Complex.Gamma z
   Tendsto (fun u:ℂ=>u*(Complex.Gamma u*∏ k∈ Finset.range e,
      a8 ((((e:ℝ)-(k:ℝ))/2:ℝ)- u))) (𝓝[≠] 0)
     (𝓝 ((Real.Gamma (((e:ℝ)+1)/2)/ Real.Gamma (1/2):ℝ):ℂ)):=by
 let a8 (z:ℂ):ℂ:=Complex.Gamma (z+1/2)/ Complex.Gamma z
 change Tendsto (fun u:ℂ=>u*(Complex.Gamma u*∏ k∈ Finset.range e,
      a8 ((((e:ℝ)-(k:ℝ))/2:ℝ)- u))) (𝓝[≠] 0)
     (𝓝 ((Real.Gamma (((e:ℝ)+1)/2)/ Real.Gamma (1/2):ℝ):ℂ))
 let g (k:ℕ):ℝ:=((e:ℝ)-(k:ℝ))/2
 have hgamma (x:ℝ) (hx:0< x):ContinuousAt Complex.Gamma (x:ℂ):=by
   apply Complex.continuousAt_Gamma
   intro m h
   have h':=congrArg Complex.re h
   simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at h'
   have hm:0≤(m:ℝ):=by positivity
   linarith
 have hr (k:ℕ) (hk: k∈ Finset.range e):
     Tendsto (fun u:ℂ=>a8 ((g k:ℂ)- u)) (𝓝[≠] 0)
       (𝓝 ((Real.Gamma (g k+1/2)/ Real.Gamma (g k):ℝ):ℂ)):=by
   have hk':(k:ℝ)<(e:ℝ):=by exact_mod_cast Finset.mem_range.mp hk
   have hp:0< g k:=by dsimp [g];linarith
   have hn:=(hgamma (g k+1/2) (by linarith)).tendsto
   have hd:=(hgamma (g k) hp).tendsto
   have ht: Tendsto (fun u:ℂ=>(g k:ℂ)- u) (𝓝[≠] 0) (𝓝 (g k:ℂ)):=by
     have hh: ContinuousAt (fun u:ℂ=>(g k:ℂ)- u) 0:=by fun_prop
     simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
   have hnum: Tendsto (fun u:ℂ=>Complex.Gamma ((g k:ℂ)- u+1/2)) (𝓝[≠] 0)
       (𝓝 (Complex.Gamma ((g k+1/2:ℝ):ℂ))):=
     hn.comp (by simpa using ht.add_const (1/2:ℂ))
   have hden:=hd.comp ht
   have hNZ:=Complex.Gamma_ne_zero_of_re_pos (s:=(g k:ℂ)) (by simpa using hp)
   have hh:=hnum.div hden hNZ
   rw [Complex.Gamma_ofReal,Complex.Gamma_ofReal] at hh
   rw [← Complex.ofReal_div] at hh
   apply hh.congr'
   filter_upwards with u
   simp only [a8,Function.comp_apply,Pi.div_apply]
 have H:=Complex.tendsto_self_mul_Gamma_nhds_zero.mul (tendsto_finsetProd (Finset.range e) hr)
 rw [← own_residue e]
 simpa only [g,mul_assoc,one_mul,Complex.ofReal_prod] using H
private def e7 (z:ℂ):
   ∀ᶠ u:ℂ in 𝓝[≠] 0,Complex.Gamma (u+ z)≠0:=by
 obtain ⟨M,hM⟩:=exists_nat_gt (1- z.re)
 have havoid (v:ℂ):∀ᶠ u:ℂ in 𝓝[≠] 0,u≠ v:=by
   by_cases hv: v=0
   · subst v;exact self_mem_nhdsWithin
   · exact eventually_ne_nhdsWithin (Ne.symm hv)
 have hsmall:∀ᶠ u:ℂ in 𝓝[≠] 0,-1< u.re:=by
   have hr: Tendsto Complex.re (𝓝[≠] 0) (𝓝 (0:ℝ)):=
     Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
   exact hr.eventually (lt_mem_nhds (by norm_num))
 have hfin:∀ᶠ u:ℂ in 𝓝[≠] 0,∀ k∈ Finset.range M,u≠-(k:ℂ)- z:=
   (eventually_all_finset _).mpr (fun k _=>havoid (-(k:ℂ)- z))
 filter_upwards [hsmall,hfin] with u hu havoid'
 refine Complex.Gamma_ne_zero (fun k hk=>?_)
 have hR:=congrArg Complex.re hk
 simp only [Complex.add_re,Complex.neg_re,Complex.natCast_re] at hR
 have hk':k< M:=by
   exact_mod_cast (show (k:ℝ)<(M:ℝ) by linarith)
 exact havoid' k (Finset.mem_range.mpr hk') ((eq_sub_iff_add_eq).mpr hk)
def dp (e:ℕ):
   let ab (z:ℂ):ℂ:= - z* Complex.tan (Real.pi* z)
   Tendsto (fun u:ℂ=>u*(Complex.Gamma (u-(e:ℂ)/2) *
     ∏ k∈ Finset.range e,ab (u-(e:ℂ)/2+(k:ℂ)/2))) (𝓝[≠] 0)
     (𝓝 ((Real.Gamma (((e:ℝ)+1)/2)/ Real.Gamma (1/2):ℝ):ℂ)):=by
 let ab (z:ℂ):ℂ:= - z* Complex.tan (Real.pi* z)
 change Tendsto (fun u:ℂ=>u*(Complex.Gamma (u-(e:ℂ)/2) *
     ∏ k∈ Finset.range e,ab (u-(e:ℂ)/2+(k:ℂ)/2))) (𝓝[≠] 0)
     (𝓝 ((Real.Gamma (((e:ℝ)+1)/2)/ Real.Gamma (1/2):ℝ):ℂ))
 have hall:∀ᶠ u:ℂ in 𝓝[≠] 0,∀ k∈ Finset.range e,
     Complex.Gamma (u+(-(e:ℂ)/2+(k:ℂ)/2))≠0:=
   (eventually_all_finset _).mpr (fun k _=>e7 _)
 apply (e9 e).congr'
 filter_upwards [hall] with u hu
 have hl:=ladder_telescope (u-(e:ℂ)/2) e (fun k hk=>by
   rw [show u-(e:ℂ)/2+(k:ℂ)/2= u+(-(e:ℂ)/2+(k:ℂ)/2) by ring]
   exact hu k (Finset.mem_range.mpr hk))
 dsimp only at hl
 rw [show u-(e:ℂ)/2+(e:ℂ)/2= u by ring] at hl
 have eB (k:ℕ): -(u-(e:ℂ)/2+(k:ℂ)/2)=((((e:ℝ)-(k:ℝ))/2:ℝ):ℂ)- u:=by
   push_cast;ring
 conv_rhs at hl=>simp only [eB]
 exact congrArg (fun v:ℂ=>u* v) hl.symm
section ShapePerturbation
open Complex Metric
open scoped Interval
def b1 {r C:ℝ} (hr:0< r) (F A:ℂ→ℂ)
   (hF: DiffContOnCl ℂ F (ball 0 r)) (hA: CircleIntegrable A 0 r)
   (he:∀ z∈ sphere (0:ℂ) r,‖F z- A z‖≤ C):
   ‖F 0- Real.circleAverage A 0 r‖≤ C:=by
 have hmean: Real.circleAverage F 0 r= F 0:=
   (show DiffContOnCl ℂ F (ball 0 |r|) by rwa [abs_of_pos hr]).circleAverage
 have hi: CircleIntegrable F 0 r:=
   (hF.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable hr.le
 rw [← hmean,← Real.circleAverage_sub hi hA,Real.circleAverage_def,norm_smul,
   Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
 have hb:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2* Real.pi)
   (f:=fun θ=>(F- A) (circleMap 0 r θ)) (C:=C) (fun θ _=>
     he _ (circleMap_mem_sphere _ hr.le _))
 rw [sub_zero,abs_of_pos Real.two_pi_pos] at hb
 calc _≤(2* Real.pi)⁻¹*(C*(2* Real.pi)):=mul_le_mul_of_nonneg_left hb (by positivity)
      _=_:=by field_simp
end ShapePerturbation
def H2: Prop:=
 ∀ (N n:ℕ) (_hN:1≤ N) (_hn:0< n) (ν e: Fin N→ℕ) (L:ℕ) (_he:∑ j,e j= n)
   (_hlo: levelsBelow ν L< n) (_hhi: n≤ levelsBelow ν (L+1))
   (_fill:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j),
   let C:=occupationCost n ν e
   let μ:=shellSize ν L
   let h:=n- levelsBelow ν L
   let m:=μ- h
   let D:=(Matrix.of (fun i j: Fin h=>if (j:ℕ)≤ m+(i:ℕ) then
     (((m+(i:ℕ)-(j:ℕ)).factorial:ℝ))⁻¹ else 0)).det
   let a:ℝ:=(C:ℝ)/2
   let Z:=∑ i,∑ j∈ Finset.univ.erase i,
     ((Finset.range (e j)).filter (fun l=>ν i+ e i=ν j+ l)).card
   let scalar:=∏ j,∏ k∈ Finset.range (e j),Real.Gamma (((ν j:ℝ)+(1+ k:ℕ))/2)
   let own:=∏ j,∏ k∈ Finset.range (e j),Real.Gamma (((e j:ℝ)-(k:ℝ))/2)
   let bR:=∏ i,∏ j∈ Finset.univ.erase i,
     ∏ l∈(Finset.range (e j)).filter (fun l=>ν i+ e i≠ν j+ l),
       Real.Gamma (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)
   let Q:=∏ j,∏ v∈ Finset.Icc 1 n,Real.Gamma (((ν j:ℝ)+ v)/2)
   let B (x:ℝ):ℝ:=
     let z (w: Fin n→ℝ) (i: Fin n):ℂ:=1/8+ Complex.I*(w i:ℂ)
     let integrand (w: Fin n→ℝ):ℂ:=
       (∏ i,(x:ℂ)^z w i* Complex.Gamma (1/2- z w i) *
         ∏ j,Complex.Gamma ((ν j:ℂ)/2+ z w i)) *
       ∏ i,∏ k∈ Finset.univ.filter (fun k: Fin n=>i< k),
         -(z w i- z w k)* Complex.tan ((Real.pi:ℂ)*(z w i- z w k))
     Real.Gamma (1/2)^n/((n.factorial:ℝ)* gammaSuperfactorial n) *
       x^(-((n:ℝ)*(n+1)/4)) /
       ((∏ j,∏ v∈ Finset.Icc 1 n,Real.Gamma (((ν j:ℝ)+ v)/2))*(2* Real.pi)^n) *
       (∫ w,integrand w).re
   Tendsto (fun x:ℝ=>x^ a/(Real.log x)^Z* B x) atTop
     (𝓝 (D*((scalar* own* bR)/(gammaSuperfactorial n* Q))))
end OMA.aC
section
open Complex renaming Gamma→𝒝,exp→ a0,abs_re_le_norm→ d2,natCast_re→ eW,differentiableAt_Gamma→𝒸,add_re→𝒼,div_ofNat_re→𝒾,ofReal_re→𝒿,norm_real→𝓀,cos→ dt,ofReal_ne_zero→𝓇,tan_eq_sin_div_cos→𝓊,ofReal_im→𝓌,sin→ d3,tan→ eh,re→ ei
open Finset renaming range→ al,univ→ am,mem_filter→𝒠,prod_congr→𝒡,mem_univ→ aY,prod_mul_distrib→ bP,mem_range→ bl,sum_congr→ bT,prod_le_prod→𝒭,mem_image→ cX,sum_add_distrib→ fc,mul_sum→ da,prod_const→ ef,mul_prod_erase→𝒵,mem_erase→ eg,mem_powersetCard→𝒷,mem_union→ eX,card_insert_of_notMem→𝒻,ne_of_mem_erase→𝒽,mem_powerset→𝓃,single_le_sum→𝓈,prod_pow_eq_pow_sum→𝓋,disjoint_filter→𝓎,card_univ→𝓐,prod_ne_zero_iff→𝓒
open Fintype renaming card_fin→𝓄
open Function renaming update→𝒺,update_self→𝓅,Injective→𝓉,update_of_ne→𝓑
open Int renaming le_sub_one_of_lt→𝓁
open Matrix renaming vandermonde→𝒣
open Nat renaming cast_nonneg→𝒨
open Real renaming Gamma→𝒤,log→𝒧,exp→ bq,sinh→ cy
namespace OMA.bc
open OMA.S_arxiv_2611_22414 OMA.aC
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology Interval
noncomputable def ab (z:ℂ):ℂ:=
 - z* eh ((Real.pi:ℂ)* z)
lemma b5 (z:ℂ):ab (- z)= ab z:=by
 unfold ab
 rw [mul_neg,Complex.tan_neg]
 ring
lemma d8: ab 0=0:=by
 simp [ab]
def bN {s:ℂ} (hs:0< s.re):
   ‖𝒝 s‖≤𝒤 s.re:=by
 rw [Complex.Gamma_eq_integral hs,Real.Gamma_eq_integral hs,Complex.GammaIntegral]
 refine (norm_integral_le_integral_norm _).trans_eq ?_
 refine setIntegral_congr_fun measurableSet_Ioi fun x hx=>?_
 have hx0:0< x:=hx
 rw [norm_mul,𝓀,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
 simp
def cI {σ M:ℝ} (h1:1≤σ) (hM:σ≤ M):
   𝒤 σ≤𝒤 1+𝒤 M:=by
 have hσpos:0<σ:=by linarith
 have hMpos:0< M:=by linarith
 rw [Real.Gamma_eq_integral hσpos,Real.Gamma_eq_integral (by norm_num:(0:ℝ)<1),Real.Gamma_eq_integral hMpos]
 have hint (s:ℝ) (hs:0< s):IntegrableOn (fun x:ℝ=>bq (- x)* x^(s-1)) (Ioi 0):=by
   have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=s-1) (b:=1)
     (by linarith) (by norm_num) (by norm_num)
   exact h.congr_fun (fun x _=>by simp [mul_comm]) measurableSet_Ioi
 have hint1:=hint 1 (by norm_num)
 have hintM:=hint M hMpos
 have hintσ:=hint σ hσpos
 rw [← integral_add hint1 hintM]
 refine setIntegral_mono_on hintσ (hint1.add hintM) measurableSet_Ioi fun x hx=>?_
 have hx0:0< x:=hx
 have hpow: x^(σ-1)≤ x^((1:ℝ)-1)+ x^(M-1):=by
   by_cases hx1: x≤1
   · have hle: x^(σ-1)≤1:=Real.rpow_le_one hx0.le hx1 (by linarith)
     have hnn:0≤ x^(M-1):= Real.rpow_nonneg hx0.le _
     simp only [sub_self,Real.rpow_zero]
     linarith
   · push Not at hx1
     have hle: x^(σ-1)≤ x^(M-1):= Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
     have hnn:0≤ x^((1:ℝ)-1):= Real.rpow_nonneg hx0.le _
     linarith
 have:=mul_le_mul_of_nonneg_left hpow (Real.exp_pos (- x)).le
 linarith
def c0 (s:ℂ) (K:ℕ) (hne:∀ m< K,s+(m:ℂ)≠0):
   𝒝 s*(∏ m∈ al K,(s+(m:ℂ)))=𝒝 (s+(K:ℂ)):=by
 induction K with
 | zero=>simp
 | succ K ih=>
   rw [Finset.prod_range_succ,← mul_assoc,ih (fun m hm=>hne m (by omega))]
   have hK: s+(K:ℂ)≠0:=hne K (by omega)
   rw [show s+((K+1:ℕ):ℂ)=(s+(K:ℂ))+1 by push_cast;ring,Complex.Gamma_add_one _ hK,mul_comm]
def a1 (σ₀ an:ℝ) (K:ℕ) (η:ℝ) (hη:0<η):
   ∃ C>0,∀ z:ℂ,σ₀≤ z.re→ z.re≤ an→
     (∀ m:ℕ,m< K+⌈max 0 (1-σ₀)⌉₊→η≤‖z+(m:ℂ)‖)→
     ‖𝒝 z‖≤ C/(1+|z.im|)^K:=by
 let shift:ℕ:=⌈max 0 (1-σ₀)⌉₊
 let N:ℕ:=K+ shift
 have eB:1-σ₀≤(shift:ℝ):=(le_max_right 0 (1-σ₀)).trans (Nat.le_ceil _)
 let M:ℝ:=max 1 (an+(N:ℝ))
 let Gmax:ℝ:=𝒤 1+𝒤 M
 have hGmax_pos:0< Gmax:=by
   have h1:0 < 𝒤 1:= Real.Gamma_pos_of_pos (by norm_num)
   have h2:0 < 𝒤 M:= Real.Gamma_pos_of_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
   linarith
 let c:ℝ:=min η 1/2
 have hc_pos:0< c:=by dsimp [c];positivity
 refine ⟨Gmax/ c^ N,by positivity,fun z hz0 hz1 c5=>?_⟩
 have hne:∀ m< N,z+(m:ℂ)≠0:=fun m hm=>by
   intro h0
   have:=c5 m hm
   rw [h0,norm_zero] at this
   linarith
 have hrec:=c0 z N hne
 have hre1:1≤(z+(N:ℂ)).re:=by
   simp only [𝒼,eW,N,Nat.cast_add]
   have hK0:(0:ℝ)≤(K:ℝ):=𝒨 K
   linarith
 have hreM:(z+(N:ℂ)).re≤ M:=by
   simp only [𝒼,eW]
   exact le_trans (by linarith) (le_max_right _ _)
 have hnum:‖𝒝 (z+(N:ℂ))‖≤ Gmax:=
   (bN (by linarith)).trans (cI hre1 hreM)
 have hfac:∀ m∈ al N,c*(1+|z.im|)≤‖z+(m:ℂ)‖:=by
   intro m hm
   have hm':m< N:=bl.mp hm
   have h1:η≤‖z+(m:ℂ)‖:=c5 m hm'
   have h2:|z.im|≤‖z+(m:ℂ)‖:=by
     have him:(z+(m:ℂ)).im= z.im:=by simp
     rw [← him]
     exact Complex.abs_im_le_norm _
   have hmin1: min η 1≤η:=min_le_left _ _
   have hmin2: min η 1≤1:=min_le_right _ _
   have hnn:0≤|z.im|:=abs_nonneg _
   dsimp [c]
   nlinarith
 have hprod_lb:(c*(1+|z.im|))^N≤‖∏ m∈ al N,(z+(m:ℂ))‖:=by
   rw [norm_prod]
   calc (c*(1+|z.im|))^N
       = ∏ _m∈ al N,(c*(1+|z.im|)):=by rw [ef,Finset.card_range]
     _≤∏ m∈ al N,‖z+(m:ℂ)‖:=𝒭 (fun _ _=>by positivity) hfac
 have hprod_pos:0 < ‖∏ m∈ al N,(z+(m:ℂ))‖ :=
   lt_of_lt_of_le (by positivity) hprod_lb
 have hnorm_eq:‖𝒝 z‖=‖𝒝 (z+(N:ℂ))‖/‖∏ m∈ al N,(z+(m:ℂ))‖:=by
   rw [← hrec,norm_mul,mul_div_cancel_right₀ _ hprod_pos.ne']
 rw [hnorm_eq]
 have hpow_le:(1+|z.im|)^K≤(1+|z.im|)^N:=
   pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (Nat.le_add_right K shift)
 have hdenom: c^ N*(1+|z.im|)^K≤‖∏ m∈ al N,(z+(m:ℂ))‖:=by
   calc c^ N*(1+|z.im|)^K
       ≤ c^ N*(1+|z.im|)^N:=mul_le_mul_of_nonneg_left hpow_le (by positivity)
     _=(c*(1+|z.im|))^N:=(mul_pow _ _ _).symm
     _≤_:=hprod_lb
 calc ‖𝒝 (z+(N:ℂ))‖/‖∏ m∈ al N,(z+(m:ℂ))‖
     ≤ Gmax/(c^ N*(1+|z.im|)^K):=
       div_le_div₀ hGmax_pos.le hnum (by positivity) hdenom
   _=(Gmax/ c^ N)/(1+|z.im|)^K:=by rw [div_div]
def cH (σ₀ an:ℝ) (K:ℕ):
   ∃ C>0,∀ z:ℂ,σ₀≤ z.re→ z.re≤ an→1≤|z.im| →
     ‖𝒝 z‖≤ C/(1+|z.im|)^K:=by
 obtain ⟨C,hC,hbound⟩:=a1 σ₀ an K 1 (by norm_num)
 refine ⟨C,hC,fun z hz0 hz1 him=>hbound z hz0 hz1 fun m _=>?_⟩
 have h2:|z.im|≤‖z+(m:ℂ)‖:=by
   have:(z+(m:ℂ)).im= z.im:=by simp
   rw [← this];exact Complex.abs_im_le_norm _
 linarith
def cr (z:ℂ):
   ‖d3 z‖^2= Real.sin z.re^2+ cy z.im^2:=by
 have hz: z=(z.re:ℂ)+(z.im:ℂ)* I:=(Complex.re_add_im z).symm
 conv_lhs=>rw [hz,Complex.sin_add_mul_I]
 rw [← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sinh,← Complex.ofReal_cosh,
   ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_apply]
 simp only [𝒼,𝒿,Complex.mul_re,Complex.I_re,mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,add_zero,Complex.add_im,Complex.mul_im,
   zero_add]
 have h1:= Real.sin_sq_add_cos_sq z.re
 have h2:= Real.cosh_sq z.im
 nlinarith
def cq (z:ℂ):
   ‖dt z‖^2= Real.cos z.re^2+ cy z.im^2:=by
 have hz: z=(z.re:ℂ)+(z.im:ℂ)* I:=(Complex.re_add_im z).symm
 conv_lhs=>rw [hz,Complex.cos_add_mul_I]
 rw [← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sinh,← Complex.ofReal_cosh,
   ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_apply]
 simp only [Complex.sub_re,𝒿,Complex.mul_re,Complex.I_re,mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,Complex.sub_im,Complex.mul_im,zero_sub]
 have h1:= Real.sin_sq_add_cos_sq z.re
 have h2:= Real.cosh_sq z.im
 nlinarith
def bz {z:ℂ} {c:ℝ} (hc:0< c) (hc1: c≤1)
   (hcos: c≤|Real.cos (Real.pi* z.re)|):
   ‖eh ((Real.pi:ℂ)* z)‖≤ c⁻¹:=by
 rw [𝓊,norm_div]
 have hre:((Real.pi:ℂ)* z).re= Real.pi* z.re:=by simp
 have him:((Real.pi:ℂ)* z).im= Real.pi* z.im:=by simp
 have hnum:‖d3 ((Real.pi:ℂ)* z)‖^2≤1+ cy (Real.pi* z.im)^2:=by
   rw [cr,hre,him]
   have:= Real.sin_sq_le_one (Real.pi* z.re)
   linarith
 have hden: c^2+ cy (Real.pi* z.im)^2≤‖dt ((Real.pi:ℂ)* z)‖^2:=by
   rw [cq,hre,him]
   have: c^2≤ Real.cos (Real.pi* z.re)^2:=by
     have hab:|Real.cos (Real.pi* z.re)|^2= Real.cos (Real.pi* z.re)^2:=sq_abs _
     nlinarith
   linarith
 have cL:0 < ‖dt ((Real.pi:ℂ)* z)‖:=by
   have:0 < ‖dt ((Real.pi:ℂ)* z)‖^2:=by nlinarith [sq_nonneg (cy (Real.pi* z.im))]
   exact lt_of_le_of_ne (norm_nonneg _) (fun h=>by rw [← h] at this;norm_num at this)
 rw [div_le_iff₀ cL]
 have hsq:‖d3 ((Real.pi:ℂ)* z)‖^2≤(c⁻¹*‖dt ((Real.pi:ℂ)* z)‖)^2:=by
   rw [mul_pow,inv_pow,inv_mul_eq_div]
   have hc2:0< c^2:=sq_pos_of_pos hc
   rw [le_div_iff₀ hc2]
   have hc2_le: c^2≤1:=by nlinarith
   have hsh:0≤ cy (Real.pi* z.im)^2:=sq_nonneg _
   nlinarith
 nlinarith [norm_nonneg (d3 ((Real.pi:ℂ)* z)),
   mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg (dt ((Real.pi:ℂ)* z)))]
def ci {z:ℂ} (him:1≤|z.im|):
   ‖eh ((Real.pi:ℂ)* z)‖≤2:=by
 rw [𝓊,norm_div]
 have hre:((Real.pi:ℂ)* z).re= Real.pi* z.re:=by simp
 have him':((Real.pi:ℂ)* z).im= Real.pi* z.im:=by simp
 have hsinh_ge:1≤|cy (Real.pi* z.im)|:=by
   have h2:2≤|Real.pi* z.im|:=by
     rw [abs_mul,abs_of_pos Real.pi_pos]
     have:= Real.two_le_pi
     nlinarith
   have hsinh_abs:∀ t:ℝ,2≤ t→1≤ cy t:=fun t ht=>by
     rw [Real.sinh_eq]
     have ha: t+1≤ bq t:= Real.add_one_le_exp t
     have hb: bq (- t)≤1:=Real.exp_le_one_iff.mpr (by linarith)
     linarith
   rcases le_or_gt 0 (Real.pi* z.im) with h | h
   · rw [abs_of_nonneg h] at h2
     have:=hsinh_abs _ h2
     rw [abs_of_nonneg (by linarith)];exact this
   · rw [abs_of_neg h] at h2
     have:=hsinh_abs _ h2
     rw [Real.sinh_neg] at this
     rw [abs_of_neg (by linarith)];linarith
 have hsinh_sq:1≤ cy (Real.pi* z.im)^2:=by
   have:=sq_le_sq.mpr (by rwa [abs_of_nonneg zero_le_one]:|1|≤|cy (Real.pi* z.im)|)
   simpa using this
 have hnum:‖d3 ((Real.pi:ℂ)* z)‖^2≤1+ cy (Real.pi* z.im)^2:=by
   rw [cr,hre,him'];linarith [Real.sin_sq_le_one (Real.pi* z.re)]
 have hden: cy (Real.pi* z.im)^2≤‖dt ((Real.pi:ℂ)* z)‖^2:=by
   rw [cq,hre,him'];linarith [sq_nonneg (Real.cos (Real.pi* z.re))]
 have cL:0 < ‖dt ((Real.pi:ℂ)* z)‖:=by
   have:0 < ‖dt ((Real.pi:ℂ)* z)‖^2:=by linarith
   exact lt_of_le_of_ne (norm_nonneg _) (fun h=>by rw [← h] at this;norm_num at this)
 rw [div_le_iff₀ cL]
 have hsq:‖d3 ((Real.pi:ℂ)* z)‖^2≤(2*‖dt ((Real.pi:ℂ)* z)‖)^2:=by
   nlinarith
 nlinarith [norm_nonneg (d3 ((Real.pi:ℂ)* z)),norm_nonneg (dt ((Real.pi:ℂ)* z))]
def aS {x η:ℝ} (hη:0<η) (hη4:η≤1/4)
   (c5:∀ k:ℤ,η≤|x-((k:ℝ)+1/2)|):
   2*η≤|Real.cos (Real.pi* x)|:=by
 let k:ℤ:=round x
 let t:ℝ:=x-(k:ℝ)
 have ht_abs:|t|≤1/2:=abs_sub_round x
 have hcos_eq:|Real.cos (Real.pi* x)|=|Real.cos (Real.pi* t)|:=by
   have hx: Real.pi* x= Real.pi* t+(k:ℝ)* Real.pi:=by dsimp [t];ring
   rw [hx,Real.cos_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
 rw [hcos_eq]
 have ht_le:|t|≤1/2-η:=by
   rw [abs_le] at ht_abs ⊢
   constructor
   · have h1:=c5 (k-1)
     have heq: x-(((k-1:ℤ):ℝ)+1/2)= t+1/2:=by push_cast;dsimp [t];ring
     rw [heq,abs_of_nonneg (by linarith)] at h1
     linarith
   · have h2:=c5 k
     have heq: x-((k:ℝ)+1/2)= t-1/2:=by dsimp [t];ring
     rw [heq,abs_of_nonpos (by linarith)] at h2
     linarith
 have hcos_sym: Real.cos (Real.pi* t)= Real.cos (Real.pi*|t|):=by
   rcases le_or_gt 0 t with h | h
   · rw [abs_of_nonneg h]
   · rw [abs_of_neg h,mul_neg,Real.cos_neg]
 rw [hcos_sym]
 let θ:ℝ:=Real.pi/2- Real.pi*|t|
 have hθ0:0≤θ:=by
   dsimp [θ];nlinarith [Real.pi_pos]
 have hθ1:θ≤ Real.pi/2:=by
   dsimp [θ];nlinarith [Real.pi_pos,abs_nonneg t]
 have hsin_eq: Real.cos (Real.pi*|t|)= Real.sin θ:=by
   dsimp [θ];rw [Real.sin_pi_div_two_sub]
 rw [hsin_eq,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]))]
 have hjordan:2/ Real.pi*θ≤ Real.sin θ:= Real.mul_le_sin hθ0 hθ1
 have hlb:2*η≤2/ Real.pi*θ:=by
   dsimp [θ]
   have hpi: Real.pi≠0:= Real.pi_ne_zero
   have heq:2/ Real.pi*(Real.pi/2- Real.pi*|t|)=1-2*|t|:=by
     field_simp [hpi]
   rw [heq];linarith
 linarith
def d1 (d b R:ℝ) (hd: d≠0):
   (∫ y:ℝ in (- R)..R,I/((d:ℂ)+((y- b:ℝ):ℂ)* I))=
     (((𝒧 (d^2+(R- b)^2) - 𝒧 (d^2+(- R- b)^2))/2:ℝ):ℂ) +
     (((Real.arctan ((R- b)/ d)- Real.arctan ((- R- b)/ d)):ℝ):ℂ)* I:=by
 let F:ℝ→ℂ:=fun y=>
   ((𝒧 (d^2+(y- b)^2)/2:ℝ):ℂ)+((Real.arctan ((y- b)/ d):ℝ):ℂ)* I
 have hderiv:∀ y∈ Set.uIcc (- R) R,HasDerivAt F (I/((d:ℂ)+((y- b:ℝ):ℂ)* I)) y:=by
   intro y _
   have cL:0< d^2+(y- b)^2:=by positivity
   have h1: HasDerivAt (fun t:ℝ=>𝒧 (d^2+(t- b)^2)/2)
       ((y- b)/(d^2+(y- b)^2)) y:=by
     have hsq: HasDerivAt (fun t:ℝ=>d^2+(t- b)^2) (2*(y- b)) y:=by
       have hsub: HasDerivAt (fun t:ℝ=>t- b) 1 y:=(hasDerivAt_id y).sub_const b
       simpa using (hsub.pow 2).const_add (d^2)
     have hlog:=hsq.log cL.ne'
     have hdiv:=hlog.div_const 2
     have heq:2*(y- b)/(d^2+(y- b)^2)/2=(y- b)/(d^2+(y- b)^2):=by ring
     rwa [heq] at hdiv
   have h2: HasDerivAt (fun t:ℝ=>Real.arctan ((t- b)/ d))
       (d/(d^2+(y- b)^2)) y:=by
     have hlin: HasDerivAt (fun t:ℝ=>(t- b)/ d) (1/ d) y:=
       ((hasDerivAt_id y).sub_const b).div_const d
     have harc:=(Real.hasDerivAt_arctan ((y- b)/ d)).comp y hlin
     have heq:1/(1+((y- b)/ d)^2)*(1/ d)= d/(d^2+(y- b)^2):=by
       have hd2: d^2≠0:=pow_ne_zero 2 hd
       have h1d:1+((y- b)/ d)^2=(d^2+(y- b)^2)/ d^2:=by
         field_simp [hd]
       rw [h1d];field_simp [hd,cL.ne']
     rwa [heq] at harc
   have h1C: HasDerivAt (fun t:ℝ=>((𝒧 (d^2+(t- b)^2)/2:ℝ):ℂ))
       (((y- b)/(d^2+(y- b)^2):ℝ):ℂ) y:=h1.ofReal_comp
   have h2C: HasDerivAt (fun t:ℝ=>((Real.arctan ((t- b)/ d):ℝ):ℂ)* I)
       (((d/(d^2+(y- b)^2):ℝ):ℂ)* I) y:=h2.ofReal_comp.mul_const I
   have hsum:=h1C.add h2C
   have hnz:(d:ℂ)+((y- b:ℝ):ℂ)* I≠0:=by
     intro h0
     have:=congrArg ei h0
     simp at this
     exact hd this
   have hdenC:((d^2+(y- b)^2:ℝ):ℂ)≠0:=by exact_mod_cast cL.ne'
   have hder_eq:(((y- b)/(d^2+(y- b)^2):ℝ):ℂ) +
       (((d/(d^2+(y- b)^2):ℝ):ℂ)* I)=
       I/((d:ℂ)+((y- b:ℝ):ℂ)* I):=by
     rw [eq_div_iff hnz]
     apply Complex.ext <;>
       simp only [Complex.mul_re,Complex.mul_im,𝒼,Complex.add_im,𝒿,𝓌,Complex.I_re,Complex.I_im,
         mul_zero,mul_one,add_zero,zero_add,sub_zero] <;>
       field_simp [cL.ne'] <;> ring
   rwa [hder_eq] at hsum
 have hcont: ContinuousOn (fun y:ℝ=>I/((d:ℂ)+((y- b:ℝ):ℂ)* I)) (Set.uIcc (- R) R):=by
   refine ContinuousOn.div continuousOn_const (by fun_prop) fun y _=>?_
   intro h0
   have:=congrArg ei h0
   simp at this
   exact hd this
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
 dsimp [F]
 push_cast
 ring
def c8 {an aj:ℝ} {p:ℂ} (h1: p.re< an) (h2: aj< p.re):
   Tendsto (fun R:ℝ=>
     I*(∫ y:ℝ in (- R)..R,(↑an+↑y* I- p)⁻¹) -
     I*(∫ y:ℝ in (- R)..R,(↑aj+↑y* I- p)⁻¹)) atTop (𝓝 (2*(Real.pi:ℂ)* I)):=by
 have hlog_lim (d b:ℝ) (hd: d≠0):
     Tendsto (fun R:ℝ=>𝒧 (d^2+(R- b)^2) - 𝒧 (d^2+(- R- b)^2))
       atTop (𝓝 0):=by
   have hrat: Tendsto (fun R:ℝ=>(d^2+(R- b)^2)/(d^2+(- R- b)^2)) atTop (𝓝 1):=by
     have h1':Tendsto (fun R:ℝ=>(d^2/ R^2+(1- b/ R)^2) /
         (d^2/ R^2+(-1- b/ R)^2)) atTop (𝓝 ((0+(1-0)^2)/(0+(-1-0)^2))):=by
       have hinv: Tendsto (fun R:ℝ=>b/ R) atTop (𝓝 0):=
         tendsto_const_nhds.div_atTop tendsto_id
       have hinv2: Tendsto (fun R:ℝ=>d^2/ R^2) atTop (𝓝 0):=
         tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num:2≠0))
       exact ((hinv2.add ((tendsto_const_nhds.sub hinv).pow 2)).div
         (hinv2.add ((tendsto_const_nhds.sub hinv).pow 2)) (by norm_num))
     have h1'':((0:ℝ)+(1-0)^2)/(0+(-1-0)^2)=1:=by norm_num
     rw [h1''] at h1'
     refine h1'.congr' ?_
     filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
     have hR2: R^2≠0:=by positivity
     have hden1: d^2+(- R- b)^2≠0:=by positivity
     have hden2: d^2/ R^2+(-1- b/ R)^2≠0:=by
       have: d^2/ R^2+(-1- b/ R)^2=(d^2+(- R- b)^2)/ R^2:=by
         field_simp [hR.ne',hR2]
       rw [this];positivity
     field_simp [hR.ne',hR2,hden1,hden2]
   have hlog:=(Real.continuousAt_log one_ne_zero).tendsto.comp hrat
   rw [Real.log_one] at hlog
   refine hlog.congr' ?_
   filter_upwards with R
   simp only [Function.comp_apply]
   rw [Real.log_div (by positivity) (by positivity)]
 have harctan_pos (d b:ℝ) (hd:0< d):
     Tendsto (fun R:ℝ=>Real.arctan ((R- b)/ d)- Real.arctan ((- R- b)/ d))
       atTop (𝓝 Real.pi):=by
   have hp: Tendsto (fun R:ℝ=>(R- b)/ d) atTop atTop:=
     (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hd
   have hm: Tendsto (fun R:ℝ=>(- R- b)/ d) atTop atBot:=by
     have: Tendsto (fun R:ℝ=>- R- b) atTop atBot:=
       tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
     exact this.atBot_div_const hd
   have h1':=(Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hp
   have h2':=(Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hm
   have hsub:=h1'.sub h2'
   have heq: Real.pi/2 - -(Real.pi/2)= Real.pi:=by ring
   rwa [heq] at hsub
 have harctan_neg (d b:ℝ) (hd: d<0):
     Tendsto (fun R:ℝ=>Real.arctan ((R- b)/ d)- Real.arctan ((- R- b)/ d))
       atTop (𝓝 (- Real.pi)):=by
   have hpos:=harctan_pos (- d) b (by linarith)
   have:=hpos.neg
   refine this.congr fun R=>?_
   rw [show (R- b)/(- d)= -((R- b)/ d) by ring,
     show (- R- b)/(- d)= -((- R- b)/ d) by ring,Real.arctan_neg,Real.arctan_neg]
   ring
 have hside (σ:ℝ) (hd:σ- p.re≠0):
     ∀ R:ℝ,I*(∫ y:ℝ in (- R)..R,(↑σ+↑y* I- p)⁻¹)=
       (((𝒧 ((σ- p.re)^2+(R- p.im)^2) - 𝒧 ((σ- p.re)^2+(- R- p.im)^2))/2:ℝ):ℂ) +
       (((Real.arctan ((R- p.im)/(σ- p.re))- Real.arctan ((- R- p.im)/(σ- p.re))):ℝ):ℂ)* I:=by
   intro R
   rw [← intervalIntegral.integral_const_mul]
   have hcongr:(fun y:ℝ=>I*(↑σ+↑y* I- p)⁻¹)=
       fun y:ℝ=>I/(((σ- p.re:ℝ):ℂ)+((y- p.im:ℝ):ℂ)* I):=by
     funext y
     rw [div_eq_mul_inv]
     congr 2
     apply Complex.ext <;> simp
   rw [hcongr,d1 (σ- p.re) p.im R hd]
 have hd1:0< an- p.re:=sub_pos.mpr h1
 have hd2: aj- p.re<0:=sub_neg.mpr h2
 have ht1: Tendsto (fun R:ℝ=>I*∫ y:ℝ in (- R)..R,(↑an+↑y* I- p)⁻¹)
     atTop (𝓝 ((Real.pi:ℂ)* I)):=by
   simp_rw [hside an hd1.ne']
   have ha:=(Complex.continuous_ofReal.tendsto 0).comp
     (by simpa using (hlog_lim (an- p.re) p.im hd1.ne').div_const 2)
   have hb:=((Complex.continuous_ofReal.tendsto Real.pi).comp (harctan_pos (an- p.re) p.im hd1)).mul_const I
   simpa using ha.add hb
 have ht2: Tendsto (fun R:ℝ=>I*∫ y:ℝ in (- R)..R,(↑aj+↑y* I- p)⁻¹)
     atTop (𝓝 (-(Real.pi:ℂ)* I)):=by
   simp_rw [hside aj hd2.ne]
   have ha:=(Complex.continuous_ofReal.tendsto 0).comp
     (by simpa using (hlog_lim (aj- p.re) p.im hd2.ne).div_const 2)
   have hb:=((Complex.continuous_ofReal.tendsto (- Real.pi)).comp (harctan_neg (aj- p.re) p.im hd2)).mul_const I
   simpa using ha.add hb
 have hsub:=ht1.sub ht2
 have heq:(Real.pi:ℂ)* I - -(Real.pi:ℂ)* I=2*(Real.pi:ℂ)* I:=by ring
 rwa [heq] at hsub
def cl (aj an:ℝ) (p:ℂ) (s:ℝ) (hs: s=1 ∨ s= -1):
   Tendsto (fun R:ℝ=>∫ x:ℝ in aj..an,((x:ℂ)+((s* R:ℝ):ℂ)* I- p)⁻¹) atTop (𝓝 0):=by
 have hlim: Tendsto (fun R:ℝ=>|an- aj| *(1/(R+-|p.im|))) atTop (𝓝 0):=by
   have h0: Tendsto (fun R:ℝ=>(1:ℝ)/(R+-|p.im|)) atTop (𝓝 0):=
     tendsto_const_nhds.div_atTop (tendsto_id.atTop_add (tendsto_const_nhds (x:= -|p.im|)))
   simpa using h0.const_mul |an- aj|
 refine squeeze_zero_norm' ?_ hlim
 filter_upwards [eventually_gt_atTop (|p.im|+1)] with R hR
 have hden:0< R - |p.im|:=by linarith
 have hbd:∀ x∈ Set.uIoc aj an,‖((x:ℂ)+((s* R:ℝ):ℂ)* I- p)⁻¹‖≤(R - |p.im|)⁻¹:=by
   intro x _
   rw [norm_inv]
   refine inv_anti₀ hden ?_
   have him:|((x:ℂ)+((s* R:ℝ):ℂ)* I- p).im|=|s* R- p.im|:=by simp
   calc R - |p.im|=|s* R| - |p.im|:=by
           rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith [abs_nonneg p.im]:0< R)]
     _≤|s* R- p.im|:=abs_sub_abs_le_abs_sub _ _
     _=|((x:ℂ)+((s* R:ℝ):ℂ)* I- p).im|:=him.symm
     _≤‖(x:ℂ)+((s* R:ℝ):ℂ)* I- p‖:= Complex.abs_im_le_norm _
 calc ‖∫ x:ℝ in aj..an,((x:ℂ)+((s* R:ℝ):ℂ)* I- p)⁻¹‖
     ≤ (R - |p.im|)⁻¹*|an- aj|:=intervalIntegral.norm_integral_le_of_norm_le_const hbd
   _=|an- aj| *(1/(R+-|p.im|)):=by rw [one_div];ring
private def lineInt {an aj:ℝ} (P: Finset ℂ) (f:ℂ→ℂ)
   (dx:∀ z:ℂ,aj≤ z.re→ z.re≤ an→ z∉ P→ DifferentiableAt ℂ f z)
   (htail:∃ C Y:ℝ,0≤ C ∧ 0≤ Y ∧ ∀ z:ℂ,aj≤ z.re→ z.re≤ an→ Y≤|z.im| →
     ‖f z‖≤ C/(1+|z.im|)^2):
   ∀ σ:ℝ,aj≤σ→σ≤ an→(∀ p∈ P,p.re≠σ)→
     Integrable (fun y:ℝ=>f ((σ:ℂ)+(y:ℂ)* I)) volume:=by
 intro σ hσ2 hσ1 hnoP
 have hcont: Continuous (fun y:ℝ=>f ((σ:ℂ)+(y:ℂ)* I)):=by
   rw [continuous_iff_continuousAt]
   intro y
   have hnotP:(σ:ℂ)+(y:ℂ)* I∉ P:=fun h=>hnoP _ h (by simp)
   have hdf:=(dx ((σ:ℂ)+(y:ℂ)* I) (by simp [hσ2]) (by simp [hσ1]) hnotP).continuousAt
   exact ContinuousAt.comp (f:=fun y:ℝ=>(σ:ℂ)+(y:ℂ)* I) hdf (by fun_prop)
 obtain ⟨C,Y,hC,hY,htail_bd⟩:=htail
 obtain ⟨M,hM⟩:=(isCompact_Icc (a:= - Y) (b:=Y)).exists_bound_of_continuousOn hcont.continuousOn
 let Kbd:ℝ:=max (max M 0*(1+ Y)^2) C
 have hKbd_nn:0≤ Kbd:=le_trans hC (le_max_right _ _)
 have hdom_int: Integrable (fun y:ℝ=>Kbd*(1+ y^2)⁻¹) volume:=
   (integrable_inv_one_add_sq).const_mul Kbd
 refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y=>?_)
 have hsq:1+ y^2≤(1+|y|)^2:=by
   have: y^2=|y|^2:=(sq_abs y).symm
   nlinarith [abs_nonneg y]
 have h1y_pos:0<1+ y^2:=by positivity
 by_cases hy: Y≤|y|
 · have h1:=htail_bd ((σ:ℂ)+(y:ℂ)* I) (by simp [hσ2]) (by simp [hσ1]) (by simp [hy])
   simp only [Complex.add_im,𝓌,Complex.mul_im,Complex.I_im,mul_one,Complex.I_re,mul_zero,add_zero,zero_add] at h1
   calc ‖f ((σ:ℂ)+(y:ℂ)* I)‖
       ≤ C/(1+|y|)^2:=h1
     _≤ Kbd/(1+|y|)^2:=div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
     _≤ Kbd/(1+ y^2):=div_le_div_of_nonneg_left hKbd_nn h1y_pos hsq
     _= Kbd*(1+ y^2)⁻¹:=div_eq_mul_inv _ _
 · push Not at hy
   have hy_mem: y∈ Set.Icc (- Y) Y:=abs_le.mp hy.le
   have h1:‖f ((σ:ℂ)+(y:ℂ)* I)‖≤ M:=hM y hy_mem
   have h2:1+ y^2≤(1+ Y)^2:=by
     have: y^2≤ Y^2:=sq_le_sq.mpr (by rw [abs_of_nonneg hY];exact hy.le)
     nlinarith
   have hMle: max M 0*(1+ Y)^2≤ Kbd:=le_max_left _ _
   rw [← div_eq_mul_inv,le_div_iff₀ h1y_pos]
   calc ‖f ((σ:ℂ)+(y:ℂ)* I)‖*(1+ y^2)
       ≤ max M 0*(1+ Y)^2:=
         mul_le_mul (le_trans h1 (le_max_left _ _)) h2 h1y_pos.le (le_max_right _ _)
     _≤ Kbd:=hMle
private def boundary {an aj:ℝ} (hσ: aj< an) (P: Finset ℂ)
   (hP:∀ p∈ P,aj< p.re ∧ p.re< an)
   (f:ℂ→ℂ) (res:ℂ→ℂ)
   (dx:∀ z:ℂ,aj≤ z.re→ z.re≤ an→ z∉ P→ DifferentiableAt ℂ f z)
   (hpole:∀ p∈ P,∃ h:ℂ→ℂ,DifferentiableAt ℂ h p ∧ h p= res p ∧
     ∀ᶠ z in 𝓝[≠] p,f z= h z/(z- p)) (Y:ℝ):
 let R₀:ℝ:=max (max Y 1) ((∑ p∈ P,|p.im|)+1)
   ∀ R:ℝ,R₀≤ R→
     I*(∫ y:ℝ in (- R)..R,f ((an:ℂ)+(y:ℂ)* I)) -
     I*(∫ y:ℝ in (- R)..R,f ((aj:ℂ)+(y:ℂ)* I))=
     (∑ p∈ P,res p*(I*(∫ y:ℝ in (- R)..R,((an:ℂ)+(y:ℂ)* I- p)⁻¹) -
       I*(∫ y:ℝ in (- R)..R,((aj:ℂ)+(y:ℂ)* I- p)⁻¹))) +
     ((∫ x:ℝ in aj..an,f ((x:ℂ)+(R:ℂ)* I)) -
      (∫ x:ℝ in aj..an,f ((x:ℂ)+((- R:ℝ):ℂ)* I))) -
     (∑ p∈ P,res p*((∫ x:ℝ in aj..an,((x:ℂ)+(R:ℂ)* I- p)⁻¹) -
       (∫ x:ℝ in aj..an,((x:ℂ)+((- R:ℝ):ℂ)* I- p)⁻¹))):=by
 classical
 intro R₀
 have hlim_p:∀ p∈ P,∃ L:ℂ,Tendsto (fun z=>f z - ∑ q∈ P,res q/(z- q)) (𝓝[≠] p) (𝓝 L):=by
   intro p hp
   obtain ⟨h,hh,hhp,heq⟩:=hpole p hp
   have hslope: Tendsto (fun z=>(h z- h p)/(z- p)) (𝓝[≠] p) (𝓝 (deriv h p)):=by
     have:=hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt
     refine this.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz=>?_)
     simp only [slope,vsub_eq_sub,smul_eq_mul,div_eq_inv_mul]
   have hrest: ContinuousAt (fun z=>∑ q∈ P.erase p,res q/(z- q)) p:=by
     change Tendsto (fun z=>∑ q∈ P.erase p,res q/(z- q)) (𝓝 p) (𝓝 (∑ q∈ P.erase p,res q/(p- q)))
     exact tendsto_finsetSum _ fun q hq=>
       (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
         (sub_ne_zero.mpr (𝒽 hq).symm)).tendsto
   refine ⟨deriv h p - ∑ q∈ P.erase p,res q/(p- q),?_⟩
   have hcomb:=hslope.sub (hrest.tendsto.mono_left nhdsWithin_le_nhds)
   refine hcomb.congr' ?_
   filter_upwards [heq,self_mem_nhdsWithin] with z hfz hz
   rw [← Finset.add_sum_erase _ _ hp,hfz,hhp]
   ring
 let g:ℂ→ℂ:=fun z=>
   if hz: z∈ P then (hlim_p z hz).choose else f z - ∑ q∈ P,res q/(z- q)
 have hg_off:∀ z∉ P,g z= f z - ∑ q∈ P,res q/(z- q):=fun z hz=>dif_neg hz
 have hg_cont:∀ z:ℂ,aj≤ z.re→ z.re≤ an→ ContinuousAt g z:=by
   intro z hz2 hz1
   by_cases hz: z∈ P
   · rw [continuousAt_iff_punctured_nhds]
     have hgz: g z=(hlim_p z hz).choose:=dif_pos hz
     rw [hgz]
     refine (hlim_p z hz).choose_spec.congr' ?_
     have hopen:((P: Set ℂ) \ {z})ᶜ∈𝓝 z:=
       (Set.Finite.isClosed ((P.finite_toSet).sdiff)).isOpen_compl.mem_nhds (by simp)
     filter_upwards [nhdsWithin_le_nhds hopen,self_mem_nhdsWithin] with w hw hne
     have hwP: w∉ P:=fun h=>hw ⟨h,hne⟩
     rw [hg_off w hwP]
   · have hf_cont: ContinuousAt f z:=(dx z hz2 hz1 hz).continuousAt
     have hsum_cont: ContinuousAt (fun w=>∑ q∈ P,res q/(w- q)) z:=by
       change Tendsto (fun w=>∑ q∈ P,res q/(w- q)) (𝓝 z) (𝓝 (∑ q∈ P,res q/(z- q)))
       exact tendsto_finsetSum _ fun q hq=>
         (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
           (sub_ne_zero.mpr (fun (h: z= q)=>hz (h ▸ hq)))).tendsto
     have hopen:(P: Set ℂ)ᶜ∈𝓝 z:=
       P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
     refine (hf_cont.sub hsum_cont).congr ?_
     filter_upwards [hopen] with w hw
     exact (hg_off w hw).symm
 have dc:∀ z:ℂ,aj≤ z.re→ z.re≤ an→ z∉ P→ DifferentiableAt ℂ g z:=by
   intro z hz2 hz1 hz
   have hsum_diff: DifferentiableAt ℂ (fun w=>∑ q∈ P,res q/(w- q)) z:=
     DifferentiableAt.fun_sum fun q hq=>
       (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _))
         (sub_ne_zero.mpr (fun h=>hz (h ▸ hq)))
   have hopen:(P: Set ℂ)ᶜ∈𝓝 z:=P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
   refine ((dx z hz2 hz1 hz).sub hsum_diff).congr_of_eventuallyEq ?_
   filter_upwards [hopen] with w hw
   exact hg_off w hw
 intro R hR
 have hR_pos:0< R:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1)
   ((le_max_right Y 1).trans ((le_max_left _ _).trans hR))
 have hR_p:∀ p∈ P,|p.im| < R:=fun p hp=>by
   have hle:|p.im|≤∑ q∈ P,|q.im|:=𝓈 (f:=fun q:ℂ=>|q.im|) (fun _ _=>abs_nonneg _) hp
   have:(∑ q∈ P,|q.im|)+1≤ R:=(le_max_right _ _).trans hR
   linarith
 let z0:ℂ:=(aj:ℂ)+((- R:ℝ):ℂ)* I
 let w0:ℂ:=(an:ℂ)+(R:ℂ)* I
 have hz0_re: z0.re= aj:=by simp [z0]
 have hz0_im: z0.im= - R:=by simp [z0]
 have hw0_re: w0.re= an:=by simp [w0]
 have hw0_im: w0.im= R:=by simp [w0]
 have hcg:= Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
   g z0 w0 (P: Set ℂ) P.countable_toSet
   (fun u hu=>(hg_cont u (by rw [hz0_re,hw0_re,Set.uIcc_of_le hσ.le] at hu;exact hu.1.1)
     (by rw [hz0_re,hw0_re,Set.uIcc_of_le hσ.le] at hu;exact hu.1.2)).continuousWithinAt)
   (fun u hu=>dc u
     (by rw [hz0_re,hw0_re,min_eq_left hσ.le] at hu;exact hu.1.1.1.le)
     (by rw [hz0_re,hw0_re,max_eq_right hσ.le] at hu;exact hu.1.1.2.le)
     hu.2)
 rw [hz0_re,hz0_im,hw0_re,hw0_im] at hcg
 simp only [smul_eq_mul] at hcg
 have hedge_v (σ:ℝ) (hσ2: aj≤σ) (hσ1:σ≤ an) (hnoP:∀ p∈ P,p.re≠σ):
     (∫ y:ℝ in (- R)..R,g ((σ:ℂ)+(y:ℂ)* I))=
     (∫ y:ℝ in (- R)..R,f ((σ:ℂ)+(y:ℂ)* I)) -
     ∑ p∈ P,res p*(∫ y:ℝ in (- R)..R,((σ:ℂ)+(y:ℂ)* I- p)⁻¹):=by
   have hcongr: EqOn (fun y:ℝ=>g ((σ:ℂ)+(y:ℂ)* I))
       (fun y:ℝ=>f ((σ:ℂ)+(y:ℂ)* I) - ∑ p∈ P,res p*((σ:ℂ)+(y:ℂ)* I- p)⁻¹)
       (Set.uIcc (- R) R):=by
     intro y _
     dsimp only
     have hnotP:(σ:ℂ)+(y:ℂ)* I∉ P:=fun h=>hnoP _ h (by simp)
     rw [hg_off _ hnotP]
     simp only [div_eq_mul_inv]
   rw [intervalIntegral.integral_congr hcongr]
   have hf_ii: IntervalIntegrable (fun y:ℝ=>f ((σ:ℂ)+(y:ℂ)* I)) volume (- R) R:=by
     refine (ContinuousOn.intervalIntegrable fun y _=>?_)
     have hnotP:(σ:ℂ)+(y:ℂ)* I∉ P:=fun h=>hnoP _ h (by simp)
     exact (ContinuousAt.comp (f:=fun y:ℝ=>(σ:ℂ)+(y:ℂ)* I)
       (dx _ (by simp [hσ2]) (by simp [hσ1]) hnotP).continuousAt (by fun_prop)).continuousWithinAt
   have hp_ii:∀ p∈ P,IntervalIntegrable (fun y:ℝ=>res p*((σ:ℂ)+(y:ℂ)* I- p)⁻¹) volume (- R) R:=by
     intro p hp
     refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
       (ContinuousOn.inv₀ (by fun_prop) fun y _ h0=>?_))
     have:=congrArg ei h0
     simp at this
     exact hnoP p hp (by linarith)
   have hsum_ii: IntervalIntegrable (fun y:ℝ=>∑ p∈ P,res p*((σ:ℂ)+(y:ℂ)* I- p)⁻¹) volume (- R) R:=by
     have h:=IntervalIntegrable.sum P hp_ii
     rwa [show (∑ p∈ P,fun y:ℝ=>res p*((σ:ℂ)+(y:ℂ)* I- p)⁻¹)=
         (fun y:ℝ=>∑ p∈ P,res p*((σ:ℂ)+(y:ℂ)* I- p)⁻¹) by funext y;simp] at h
   rw [intervalIntegral.integral_sub hf_ii hsum_ii,intervalIntegral.integral_finsetSum hp_ii]
   congr 1
   refine bT rfl fun p _=>intervalIntegral.integral_const_mul _ _
 have hedge_h (y0:ℝ) (hnoP:∀ p∈ P,p.im≠ y0):
     (∫ x:ℝ in aj..an,g ((x:ℂ)+(y0:ℂ)* I))=
     (∫ x:ℝ in aj..an,f ((x:ℂ)+(y0:ℂ)* I)) -
     ∑ p∈ P,res p*(∫ x:ℝ in aj..an,((x:ℂ)+(y0:ℂ)* I- p)⁻¹):=by
   have hcongr: EqOn (fun x:ℝ=>g ((x:ℂ)+(y0:ℂ)* I))
       (fun x:ℝ=>f ((x:ℂ)+(y0:ℂ)* I) - ∑ p∈ P,res p*((x:ℂ)+(y0:ℂ)* I- p)⁻¹)
       (Set.uIcc aj an):=by
     intro x _
     dsimp only
     have hnotP:(x:ℂ)+(y0:ℂ)* I∉ P:=fun h=>hnoP _ h (by simp)
     rw [hg_off _ hnotP]
     simp only [div_eq_mul_inv]
   rw [intervalIntegral.integral_congr hcongr]
   have hf_ii: IntervalIntegrable (fun x:ℝ=>f ((x:ℂ)+(y0:ℂ)* I)) volume aj an:=by
     refine ContinuousOn.intervalIntegrable fun x hx=>?_
     rw [Set.uIcc_of_le hσ.le] at hx
     have hnotP:(x:ℂ)+(y0:ℂ)* I∉ P:=fun h=>hnoP _ h (by simp)
     exact (ContinuousAt.comp (f:=fun x:ℝ=>(x:ℂ)+(y0:ℂ)* I)
       (dx _ (by simp [hx.1]) (by simp [hx.2]) hnotP).continuousAt (by fun_prop)).continuousWithinAt
   have hp_ii:∀ p∈ P,IntervalIntegrable (fun x:ℝ=>res p*((x:ℂ)+(y0:ℂ)* I- p)⁻¹) volume aj an:=by
     intro p hp
     refine ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
       (ContinuousOn.inv₀ (by fun_prop) fun x _ h0=>?_))
     have:=congrArg Complex.im h0
     simp at this
     exact hnoP p hp (by linarith)
   have hsum_ii: IntervalIntegrable (fun x:ℝ=>∑ p∈ P,res p*((x:ℂ)+(y0:ℂ)* I- p)⁻¹) volume aj an:=by
     have h:=IntervalIntegrable.sum P hp_ii
     rwa [show (∑ p∈ P,fun x:ℝ=>res p*((x:ℂ)+(y0:ℂ)* I- p)⁻¹)=
         (fun x:ℝ=>∑ p∈ P,res p*((x:ℂ)+(y0:ℂ)* I- p)⁻¹) by funext x;simp] at h
   rw [intervalIntegral.integral_sub hf_ii hsum_ii,intervalIntegral.integral_finsetSum hp_ii]
   congr 1
   refine bT rfl fun p _=>intervalIntegral.integral_const_mul _ _
 have hv1:=hedge_v an hσ.le le_rfl (fun p hp=>(hP p hp).2.ne)
 have hv2:=hedge_v aj le_rfl hσ.le (fun p hp=>(hP p hp).1.ne')
 have hh1:=hedge_h R (fun p hp=>by have:=(abs_lt.mp (hR_p p hp)).2;linarith)
 have hh2:=hedge_h (- R) (fun p hp=>by have:=(abs_lt.mp (hR_p p hp)).1;linarith)
 rw [hv1,hv2,hh1,hh2] at hcg
 have hcomm (σ:ℝ):(∑ i∈ P,I*(res i*∫ y:ℝ in (- R)..R,((σ:ℂ)+(y:ℂ)* I- i)⁻¹))=
     ∑ i∈ P,res i*(I*∫ y:ℝ in (- R)..R,((σ:ℂ)+(y:ℂ)* I- i)⁻¹):=bT rfl fun _ _=>by ring
 simp only [mul_sub,da,Finset.sum_sub_distrib] at hcg ⊢
 rw [hcomm an,hcomm aj] at hcg
 linear_combination hcg
def bO {an aj:ℝ} (hσ: aj< an) (P: Finset ℂ)
   (hP:∀ p∈ P,aj< p.re ∧ p.re< an)
   (f:ℂ→ℂ) (res:ℂ→ℂ)
   (dx:∀ z:ℂ,aj≤ z.re→ z.re≤ an→ z∉ P→ DifferentiableAt ℂ f z)
   (hpole:∀ p∈ P,∃ h:ℂ→ℂ,DifferentiableAt ℂ h p ∧ h p= res p ∧
     ∀ᶠ z in 𝓝[≠] p,f z= h z/(z- p))
   (htail:∃ C Y:ℝ,0≤ C ∧ 0≤ Y ∧ ∀ z:ℂ,aj≤ z.re→ z.re≤ an→ Y≤|z.im| →
     ‖f z‖≤ C/(1+|z.im|)^2):
   (2*(Real.pi:ℂ))⁻¹*(∫ y:ℝ,f (an+(y:ℂ)* I))=
     (∑ p∈ P,res p)+(2*(Real.pi:ℂ))⁻¹*(∫ y:ℝ,f (aj+(y:ℂ)* I)):=by
 classical
 have hf_int_line:=lineInt P f dx htail
 have hf_int1:=hf_int_line an hσ.le le_rfl (fun p hp=>(hP p hp).2.ne)
 have hf_int2:=hf_int_line aj le_rfl hσ.le (fun p hp=>(hP p hp).1.ne')
 obtain ⟨C,Y,hC,hY,htail_bd⟩:=htail
 let R₀:ℝ:=max (max Y 1) ((∑ p∈ P,|p.im|)+1)
 have hrect:=boundary hσ P hP f res dx hpole Y
 have hLHS: Tendsto (fun R:ℝ=>
     I*(∫ y:ℝ in (- R)..R,f ((an:ℂ)+(y:ℂ)* I)) -
     I*(∫ y:ℝ in (- R)..R,f ((aj:ℂ)+(y:ℂ)* I))) atTop
     (𝓝 (I*(∫ y:ℝ,f ((an:ℂ)+(y:ℂ)* I)) -
         I*(∫ y:ℝ,f ((aj:ℂ)+(y:ℂ)* I)))):=by
   have ht1:=(intervalIntegral_tendsto_integral hf_int1 tendsto_neg_atTop_atBot tendsto_id).const_mul I
   have ht2:=(intervalIntegral_tendsto_integral hf_int2 tendsto_neg_atTop_atBot tendsto_id).const_mul I
   exact ht1.sub ht2
 have hhoriz_f (s:ℝ) (hs: s=1 ∨ s= -1):
     Tendsto (fun R:ℝ=>∫ x:ℝ in aj..an,f ((x:ℂ)+((s* R:ℝ):ℂ)* I)) atTop (𝓝 0):=by
   have hpow2: Tendsto (fun R:ℝ=>(1+ R)^2) atTop atTop:=
     (tendsto_pow_atTop (by norm_num:2≠0)).comp (tendsto_const_nhds.add_atTop tendsto_id)
   have hlim: Tendsto (fun R:ℝ=>C/(1+ R)^2*|an- aj|) atTop (𝓝 0):=by
     simpa using (tendsto_const_nhds.div_atTop hpow2).mul_const |an- aj|
   refine squeeze_zero_norm' ?_ hlim
   filter_upwards [eventually_ge_atTop (max Y 0)] with R hR
   have hR0:0≤ R:=(le_max_right Y 0).trans hR
   have hRY: Y≤ R:=(le_max_left Y 0).trans hR
   have hsR:|s* R|= R:=by
     rcases hs with rfl | rfl <;> simp [abs_of_nonneg hR0]
   refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx=>?_
   rw [Set.uIoc_of_le hσ.le] at hx
   have hb:=htail_bd ((x:ℂ)+((s* R:ℝ):ℂ)* I) (by simp [hx.1.le]) (by simp [hx.2]) (by simp [hsR,hRY])
   simpa [hsR] using hb
 have hhf1: Tendsto (fun R:ℝ=>∫ x:ℝ in aj..an,f ((x:ℂ)+(R:ℂ)* I)) atTop (𝓝 0):=by
   simpa using hhoriz_f 1 (Or.inl rfl)
 have hhf2: Tendsto (fun R:ℝ=>∫ x:ℝ in aj..an,f ((x:ℂ)+((- R:ℝ):ℂ)* I)) atTop (𝓝 0):=by
   simpa using hhoriz_f (-1) (Or.inr rfl)
 have hhp1 (p:ℂ):Tendsto (fun R:ℝ=>∫ x:ℝ in aj..an,((x:ℂ)+(R:ℂ)* I- p)⁻¹) atTop (𝓝 0):=by
   simpa using cl aj an p 1 (Or.inl rfl)
 have hhp2 (p:ℂ):Tendsto (fun R:ℝ=>∫ x:ℝ in aj..an,((x:ℂ)+((- R:ℝ):ℂ)* I- p)⁻¹) atTop (𝓝 0):=by
   simpa using cl aj an p (-1) (Or.inr rfl)
 have hRHS: Tendsto (fun R:ℝ=>
     (∑ p∈ P,res p*(I*(∫ y:ℝ in (- R)..R,((an:ℂ)+(y:ℂ)* I- p)⁻¹) -
       I*(∫ y:ℝ in (- R)..R,((aj:ℂ)+(y:ℂ)* I- p)⁻¹))) +
     ((∫ x:ℝ in aj..an,f ((x:ℂ)+(R:ℂ)* I)) -
      (∫ x:ℝ in aj..an,f ((x:ℂ)+((- R:ℝ):ℂ)* I))) -
     (∑ p∈ P,res p*((∫ x:ℝ in aj..an,((x:ℂ)+(R:ℂ)* I- p)⁻¹) -
       (∫ x:ℝ in aj..an,((x:ℂ)+((- R:ℝ):ℂ)* I- p)⁻¹)))) atTop
     (𝓝 ((∑ p∈ P,res p*(2*(Real.pi:ℂ)* I))+(0-0)-(∑ p∈ P,res p*(0-0)))):=
   ((tendsto_finsetSum P fun p hp=>
     (c8 (hP p hp).2 (hP p hp).1).const_mul (res p)).add
     (hhf1.sub hhf2)).sub
     (tendsto_finsetSum P fun p _=>((hhp1 p).sub (hhp2 p)).const_mul (res p))
 have heq: I*(∫ y:ℝ,f ((an:ℂ)+(y:ℂ)* I)) -
     I*(∫ y:ℝ,f ((aj:ℂ)+(y:ℂ)* I))=
     (∑ p∈ P,res p)*(2*(Real.pi:ℂ)* I):=by
   have huniq:=tendsto_nhds_unique hLHS (hRHS.congr' (by
     filter_upwards [eventually_ge_atTop R₀] with R hR
     exact (hrect R hR).symm))
   simp only [sub_zero,add_zero,mul_zero,Finset.sum_const_zero] at huniq
   rw [huniq,Finset.sum_mul]
 have h2piI:2*(Real.pi:ℂ)* I≠0:=by
   refine mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
 have h2pi:(2*(Real.pi:ℂ))≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
 have hdiv:=congrArg (fun z:ℂ=>z/(2*(Real.pi:ℂ)* I)) heq
 rw [mul_div_cancel_right₀ _ h2piI] at hdiv
 have hdiv_lhs:(I*(∫ y:ℝ,f ((an:ℂ)+(y:ℂ)* I)) -
     I*(∫ y:ℝ,f ((aj:ℂ)+(y:ℂ)* I)))/(2*(Real.pi:ℂ)* I)=
     (2*(Real.pi:ℂ))⁻¹*(∫ y:ℝ,f ((an:ℂ)+(y:ℂ)* I)) -
     (2*(Real.pi:ℂ))⁻¹*(∫ y:ℝ,f ((aj:ℂ)+(y:ℂ)* I)):=by
   field_simp [h2pi,I_ne_zero]
 rw [hdiv_lhs] at hdiv
 linear_combination hdiv
end OMA.bc
namespace OMA.ad
open OMA.S_arxiv_2611_22414 OMA.aC
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology
noncomputable def ab (z:ℂ):ℂ:=
 - z* eh ((Real.pi:ℂ)* z)
lemma b5 (z:ℂ):ab (- z)= ab z:=by
 unfold ab;rw [mul_neg,Complex.tan_neg];ring
def cb (z:ℂ):
   ab z=
     (𝒝 (z+1/2)/𝒝 z) *
     (𝒝 (- z+1/2)/𝒝 (- z)):=by
 by_cases hz: z=0
 · simp [ab,hz,Complex.Gamma_zero]
 have hnum:= Complex.Gamma_mul_Gamma_one_sub (z+1/2)
 rw [show (1:ℂ)-(z+1/2)= - z+1/2 by ring,
   show (Real.pi:ℂ)*(z+1/2)=(Real.pi:ℂ)* z+(Real.pi:ℂ)/2 by ring,Complex.sin_add_pi_div_two] at hnum
 have hrec:= Complex.Gamma_add_one (- z) (neg_ne_zero.mpr hz)
 have href:= Complex.Gamma_mul_Gamma_one_sub z
 rw [show (1:ℂ)- z= - z+1 by ring,hrec] at href
 have hden:𝒝 z*𝒝 (- z)=
     ((Real.pi:ℂ)/ d3 ((Real.pi:ℂ)* z))/(- z):=by
   apply (eq_div_iff (neg_ne_zero.mpr hz)).mpr
   calc _=𝒝 z*(- z*𝒝 (- z)):=by ring
        _=_:=href
 unfold ab
 rw [div_mul_div_comm,hnum,hden,𝓊]
 have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 by_cases hs: d3 ((Real.pi:ℂ)* z)=0
 · simp [hs]
 by_cases hc: dt ((Real.pi:ℂ)* z)=0
 · simp [hc]
 field_simp [hc,hs,hpi,hz]
def aD (A: Finset ℕ):ℕ:=(A.filter (fun a=>a % 2=0)).card
def aM (A: Finset ℕ):ℕ:=(A.filter (fun a=>a % 2=1)).card
def bu (A: Finset ℕ):Prop:=
 aD A= aM A ∨ aD A= aM A+1
def bK (A: Finset ℕ):aD A+ aM A= A.card:=by
 unfold aD aM
 have c4: Disjoint (A.filter (fun a=>a % 2=0)) (A.filter (fun a=>a % 2=1)):=by
   rw [𝓎]
   intro a _ h0 h1;omega
 rw [← Finset.card_union_of_disjoint c4]
 congr 1
 ext a
 simp only [eX,𝒠]
 constructor
 · rintro (⟨ha,_⟩ | ⟨ha,_⟩) <;> exact ha
 · intro ha;rcases Nat.mod_two_eq_zero_or_one a with h | h <;> [left;right] <;> exact ⟨ha,h⟩
lemma cs: bu ∅:=Or.inl rfl
def ce {A: Finset ℕ} {b:ℕ} (hA: bu A) (hb: b∉ A)
   (hp: b % 2= A.card % 2):bu (insert b A):=by
 have hsum:=bK A
 rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
 · have hev: aD (insert b A)= aD A+1:=by
     unfold aD
     rw [Finset.filter_insert,if_pos hb0,𝒻 (by simp [hb])]
   have hodd: aM (insert b A)= aM A:=by
     unfold aM
     rw [Finset.filter_insert,if_neg (by omega)]
   rcases hA with h | h
   · right;omega
   · omega
 · have hev: aD (insert b A)= aD A:=by
     unfold aD
     rw [Finset.filter_insert,if_neg (by omega)]
   have hodd: aM (insert b A)= aM A+1:=by
     unfold aM
     rw [Finset.filter_insert,if_pos hb1,𝒻 (by simp [hb])]
   rcases hA with h | h
   · omega
   · left;omega
def de (e:ℕ):bu (al e):=by
 induction e with
 | zero=>exact cs
 | succ e ih=>
   rw [Finset.range_add_one]
   exact ce ih Finset.notMem_range_self (by simp)
noncomputable def g0 (t:ℂ):ℂ:=𝒝 (t+1/2)*𝒝 (- t+1/2) /
   (𝒝 (t+1)*𝒝 (- t+1))
def bd: DifferentiableAt ℂ g0 0:=by
 unfold g0
 have hg_pos (z:ℂ) (hz:0< z.re):DifferentiableAt ℂ 𝒝 z:=by
   apply 𝒸
   intro m hm
   have hre:=congrArg ei hm
   simp at hre
   linarith [𝒨 (α:=ℝ) m]
 have h1: DifferentiableAt ℂ (fun t:ℂ=>𝒝 (t+1/2)) 0:=
   (hg_pos ((0:ℂ)+1/2) (by norm_num)).comp (f:=fun t:ℂ=>t+1/2) (0:ℂ) (by fun_prop)
 have h2: DifferentiableAt ℂ (fun t:ℂ=>𝒝 (- t+1/2)) 0:=
   (hg_pos (-(0:ℂ)+1/2) (by norm_num)).comp (f:=fun t:ℂ=>- t+1/2) (0:ℂ) (by fun_prop)
 have h3: DifferentiableAt ℂ (fun t:ℂ=>𝒝 (t+1)) 0:=
   (hg_pos ((0:ℂ)+1) (by norm_num)).comp (f:=fun t:ℂ=>t+1) (0:ℂ) (by fun_prop)
 have h4: DifferentiableAt ℂ (fun t:ℂ=>𝒝 (- t+1)) 0:=
   (hg_pos (-(0:ℂ)+1) (by norm_num)).comp (f:=fun t:ℂ=>- t+1) (0:ℂ) (by fun_prop)
 have hden:𝒝 ((0:ℂ)+1)*𝒝 (-(0:ℂ)+1)≠0:=by
   simp [Complex.Gamma_one]
 exact (h1.mul h2).div (h3.mul h4) hden
def d4: g0 0≠0:=by
 unfold g0
 simp only [zero_add,neg_zero,Complex.Gamma_one,mul_one,div_one]
 have h:= Complex.Gamma_ne_zero_of_re_pos (s:=(1/2:ℂ)) (by norm_num)
 exact mul_ne_zero h h
def cD {t:ℂ} (ht: t≠0):
   eh ((Real.pi:ℂ)* t)= t* g0 t:=by
 have hp:=cb t
 unfold ab at hp
 have h1:𝒝 (t+1)= t*𝒝 t:= Complex.Gamma_add_one t ht
 have h2:𝒝 (- t+1)= - t*𝒝 (- t):= Complex.Gamma_add_one (- t) (neg_ne_zero.mpr ht)
 have hgt:𝒝 t=𝒝 (t+1)/ t:=eq_div_of_mul_eq ht (by rw [mul_comm,h1])
 have hgnt:𝒝 (- t)=𝒝 (- t+1)/(- t):=
   eq_div_of_mul_eq (neg_ne_zero.mpr ht) (by rw [mul_comm,h2])
 rw [hgt,hgnt] at hp
 unfold g0
 have hneg: - t≠0:=neg_ne_zero.mpr ht
 apply mul_left_cancel₀ hneg
 rw [hp]
 by_cases h10:𝒝 (t+1)=0
 · simp [h10]
 by_cases h20:𝒝 (- t+1)=0
 · simp [h20]
 field_simp [ht,hneg,h10,h20]
lemma tan_pi_add_int (t:ℂ) (k:ℤ):
   eh ((Real.pi:ℂ)*(t+(k:ℂ)))= eh ((Real.pi:ℂ)* t):=by
 rw [mul_add,mul_comm (Real.pi:ℂ) (k:ℂ),Complex.tan_add_int_mul_pi]
def dG (t:ℂ) (k:ℤ):
   eh ((Real.pi:ℂ)*(t+(k:ℂ)+1/2))= -(eh ((Real.pi:ℂ)* t))⁻¹:=by
 have heq:(Real.pi:ℂ)*(t+(k:ℂ)+1/2)=
     ((Real.pi:ℂ)* t+(Real.pi:ℂ)/2)+(k:ℂ)*(Real.pi:ℂ):=by ring
 rw [heq,Complex.tan_add_int_mul_pi,𝓊,𝓊,Complex.sin_add_pi_div_two,Complex.cos_add_pi_div_two,inv_div]
 ring
noncomputable def b0 (A: Finset ℕ) (w:ℂ):ℂ:=𝒝 w*∏ a∈ A,ab (w+(a:ℂ)/2)
def dJ (m:ℕ) (t:ℂ) (ht:∀ k< m,-(m:ℂ)+(k:ℂ)+ t≠0):
   𝒝 (-(m:ℂ)+ t)*(∏ k∈ al m,(-(m:ℂ)+(k:ℂ)+ t))=𝒝 t:=by
 have h:= Complex.Gamma_add_one
 have hprod:∀ K:ℕ,(∀ k< K,(-(m:ℂ)+ t)+(k:ℂ)≠0)→
     𝒝 (-(m:ℂ)+ t)*(∏ k∈ al K,((-(m:ℂ)+ t)+(k:ℂ)))=𝒝 ((-(m:ℂ)+ t)+(K:ℂ)):=by
   intro K
   induction K with
   | zero=>intro _;simp
   | succ K ih=>
     intro hne
     rw [Finset.prod_range_succ,← mul_assoc,ih (fun k hk=>hne k (by omega))]
     rw [show -(m:ℂ)+ t+((K+1:ℕ):ℂ)=(-(m:ℂ)+ t+(K:ℂ))+1 by push_cast;ring,Complex.Gamma_add_one _ (hne K (by omega)),mul_comm]
 have hm:=hprod m (fun k hk=>by convert ht k hk using 1;ring)
 rw [show -(m:ℂ)+ t+(m:ℂ)= t by ring] at hm
 convert hm using 2
 refine 𝒡 rfl fun k _=>by ring
private def localGamma (b:ℕ):
 let pG:ℕ:=if b % 2=0 then 1 else 0
   ∃ hG:ℂ→ℂ,DifferentiableAt ℂ hG 0 ∧
     ∀ᶠ t in 𝓝[≠] (0:ℂ),𝒝 (-(b:ℂ)/2+ t)= hG t/ t^ pG:=by
 classical
 intro pG
 by_cases hb0: b % 2=0
 · let m:ℕ:=b/2
   have hbm:(-(b:ℂ)/2)= -(m:ℂ):=by
     have: b=2* m:=by omega
     rw [this];push_cast;ring
   let hG:ℂ→ℂ:=fun t=>𝒝 (t+1)/(∏ k∈ al m,(-(m:ℂ)+(k:ℂ)+ t))
   have hden0:(∏ k∈ al m,(-(m:ℂ)+(k:ℂ)+(0:ℂ)))≠0:=by
     refine 𝓒.mpr fun k hk=>?_
     have hk':k< m:=bl.mp hk
     intro h0
     have hre:=congrArg ei h0
     simp at hre
     have:(k:ℝ)<(m:ℝ):=by exact_mod_cast hk'
     linarith
   have hdiffG: DifferentiableAt ℂ hG 0:=by
     unfold hG
     have hnum: DifferentiableAt ℂ (fun t:ℂ=>𝒝 (t+1)) 0:=by
       have hg1: DifferentiableAt ℂ 𝒝 ((0:ℂ)+1):=by
         apply 𝒸
         intro k hk;have:=congrArg ei hk;simp at this;linarith [𝒨 (α:=ℝ) k]
       exact hg1.comp (f:=fun t:ℂ=>t+1) (0:ℂ) (by fun_prop)
     have hden: DifferentiableAt ℂ (fun t:ℂ=>∏ k∈ al m,(-(m:ℂ)+(k:ℂ)+ t)) 0:=
       DifferentiableAt.fun_finsetProd fun k _=>by fun_prop
     exact hnum.div hden hden0
   refine ⟨hG,hdiffG,?_⟩
   have hsmall:∀ᶠ t:ℂ in 𝓝[≠] 0,‖t‖ < 1:=by
     have hb: Metric.ball (0:ℂ) 1∈𝓝[≠] (0:ℂ):=
       nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)
     exact Filter.mem_of_superset hb fun t ht=>by simpa [Metric.mem_ball,dist_zero_right] using ht
   filter_upwards [hsmall,self_mem_nhdsWithin] with t ht hne
   have hne_m:∀ k< m,-(m:ℂ)+(k:ℂ)+ t≠0:=fun k hk h0=>by
     have hre:=congrArg ei h0
     simp at hre
     have h1:|t.re|≤‖t‖:=d2 t
     have hlt:(k:ℝ)+1≤(m:ℝ):=by exact_mod_cast hk
     linarith [(abs_lt.mp (lt_of_le_of_lt h1 ht)).2]
   have hprod_ne:(∏ k∈ al m,(-(m:ℂ)+(k:ℂ)+ t))≠0:=
     𝓒.mpr fun k hk=>hne_m k (bl.mp hk)
   have hrec:=dJ m t hne_m
   have hg1:𝒝 (t+1)= t*𝒝 t:= Complex.Gamma_add_one t hne
   simp only [pG,if_pos hb0,pow_one,hbm,hG]
   rw [eq_div_iff hne,eq_div_iff hprod_ne]
   calc 𝒝 (-(m:ℂ)+ t)* t*(∏ k∈ al m,(-(m:ℂ)+(k:ℂ)+ t))
       = t*(𝒝 (-(m:ℂ)+ t)*(∏ k∈ al m,(-(m:ℂ)+(k:ℂ)+ t))):=by ring
     _= t*𝒝 t:=by rw [hrec]
     _=𝒝 (t+1):=hg1.symm
 · refine ⟨fun t=>𝒝 (-(b:ℂ)/2+ t),?_,?_⟩
   · have hne:∀ k:ℕ,-(b:ℂ)/2+(0:ℂ)≠-(k:ℂ):=fun k hk=>by
       have hre:=congrArg ei hk
       simp at hre
       have h2:(b:ℝ)=2*(k:ℝ):=by linarith
       have hnat: b=2* k:=by exact_mod_cast h2
       omega
     exact (𝒸 (-(b:ℂ)/2+(0:ℂ)) hne).comp
       (f:=fun t:ℂ=>-(b:ℂ)/2+ t) (0:ℂ) (by fun_prop)
   · filter_upwards with t
     simp [pG,if_neg hb0]
private def orderBound {A: Finset ℕ} (hA:bu A) (b:ℕ):
 let pG:ℕ:=if b % 2=0 then 1 else 0
 let A_eq:=A.filter (fun a=>a= b)
 let bm:=A.filter (fun a=>a≠ b ∧ a % 2= b % 2)
 let bU:=A.filter (fun a=>a % 2≠ b % 2)
 let numP:ℕ:=2* A_eq.card+ bm.card
 let denP:ℕ:=pG+ bU.card
 denP≤numP+1 ∧ (¬ (b∉ A ∧ b % 2= A.card % 2)→ denP≤numP):=by
 classical
 intro pG A_eq bm bU numP denP
 have hdisj1: Disjoint A_eq bm:=by rw [𝓎];intro a _ h1 h2;exact h2.1 h1
 have hsum:=bK A
 have co: A_eq.card= if b∈ A then 1 else 0:=by
   by_cases hbA: b∈ A
   · have: A_eq={b}:=by ext a;simp [A_eq];exact fun h=>h ▸ hbA
     simp [this,hbA]
   · have: A_eq=∅:=by ext a;simp [A_eq];exact fun h1 h2=>hbA (h2 ▸ h1)
     simp [this,hbA]
 have a9: A_eq.card+ bm.card= if b % 2=0 then aD A else aM A:=by
   rw [← Finset.card_union_of_disjoint hdisj1]
   by_cases hb0: b % 2=0
   · simp only [if_pos hb0,aD]
     congr 1;ext a;simp only [eX,𝒠,A_eq,bm]
     constructor
     · rintro (⟨ha,rfl⟩ | ⟨ha,_,hm⟩) <;> exact ⟨ha,by omega⟩
     · rintro ⟨ha,hm⟩;by_cases h: a= b;· exact Or.inl ⟨ha,h⟩
       exact Or.inr ⟨ha,h,by omega⟩
   · simp only [if_neg hb0,aM]
     congr 1;ext a;simp only [eX,𝒠,A_eq,bm]
     constructor
     · rintro (⟨ha,rfl⟩ | ⟨ha,_,hm⟩) <;> exact ⟨ha,by omega⟩
     · rintro ⟨ha,hm⟩;by_cases h: a= b;· exact Or.inl ⟨ha,h⟩
       exact Or.inr ⟨ha,h,by omega⟩
 have cY: bU.card= if b % 2=0 then aM A else aD A:=by
   by_cases hb0: b % 2=0
   · simp only [if_pos hb0,aM]
     congr 1;ext a;simp [bU];omega
   · simp only [if_neg hb0,aD]
     congr 1;ext a;simp [bU];omega
 constructor
 · dsimp only [numP,denP,pG]
   by_cases hb0: b % 2=0 <;> simp only [hb0,↓reduceIte] at a9 cY ⊢ <;>
     rcases hA with h | h <;> omega
 · intro hnot
   dsimp only [numP,denP,pG]
   by_cases hbA: b∈ A <;> by_cases hb0: b % 2=0
   · simp only [hbA,hb0,↓reduceIte] at co a9 cY ⊢
     rcases hA with h | h <;> omega
   · simp only [hbA,hb0,↓reduceIte] at co a9 cY ⊢
     rcases hA with h | h <;> omega
   · simp only [hbA,hb0,↓reduceIte] at co a9 cY ⊢
     have hne_mod: b % 2≠ A.card % 2:=fun hm=>hnot ⟨hbA,hm⟩
     rcases hA with h | h <;> omega
   · simp only [hbA,hb0,↓reduceIte] at co a9 cY ⊢
     have hne_mod: b % 2≠ A.card % 2:=fun hm=>hnot ⟨hbA,hm⟩
     rcases hA with h | h <;> omega
def a2 {A: Finset ℕ} (hA: bu A) (b:ℕ):
   ∃ h:ℂ→ℂ,DifferentiableAt ℂ h 0 ∧
     (¬ (b∉ A ∧ b % 2= A.card % 2)→ h 0=0) ∧
     ∀ᶠ t in 𝓝[≠] (0:ℂ),b0 A (-(b:ℂ)/2+ t)= h t/ t:=by
 classical
 let pG:ℕ:=if b % 2=0 then 1 else 0
 have hG_ex:=localGamma b
 obtain ⟨hG,hhG_diff,hhG_eq⟩:=hG_ex
 let A_eq:=A.filter (fun a=>a= b)
 let bm:=A.filter (fun a=>a≠ b ∧ a % 2= b % 2)
 let bU:=A.filter (fun a=>a % 2≠ b % 2)
 have hpart:∀ a∈ A,(a∈ A_eq ∨ a∈ bm ∨ a∈ bU):=by
   intro a ha
   by_cases h1: a= b
   · left;exact 𝒠.mpr ⟨ha,h1⟩
   · by_cases h2: a % 2= b % 2
     · right;left;exact 𝒠.mpr ⟨ha,h1,h2⟩
     · right;right;exact 𝒠.mpr ⟨ha,h2⟩
 have hdisj1: Disjoint A_eq bm:=by rw [𝓎];intro a _ h1 h2;exact h2.1 h1
 have hdisj2: Disjoint (A_eq∪bm) bU:=by
   rw [Finset.disjoint_left]
   intro a ha1 ha2
   simp only [eX,𝒠,A_eq,bm,bU] at ha1 ha2
   rcases ha1 with ⟨_,rfl⟩ | ⟨_,_,h⟩
   · exact ha2.2 rfl
   · exact ha2.2 h
 have hunion: A=(A_eq∪bm)∪bU:=by
   ext a
   simp only [eX,𝒠,A_eq,bm,bU]
   constructor
   · intro ha;by_cases h1: a= b;· exact Or.inl (Or.inl ⟨ha,h1⟩)
     by_cases h2: a % 2= b % 2;· exact Or.inl (Or.inr ⟨ha,h1,h2⟩)
     exact Or.inr ⟨ha,h2⟩
   · rintro ((⟨ha,_⟩ | ⟨ha,_⟩) | ⟨ha,_⟩) <;> exact ha
 let f_eq:ℂ→ℂ:=fun t=>- g0 t
 let et (a:ℕ):ℂ→ℂ:=fun t=>-(t+((a:ℂ)-(b:ℂ))/2)* g0 t
 let f_opp (a:ℕ):ℂ→ℂ:=fun t=>(t+((a:ℂ)-(b:ℂ))/2)/ g0 t
 have h_eq:∀ a∈ A_eq,∀ t:ℂ,t≠0→
     ab (-(b:ℂ)/2+ t+(a:ℂ)/2)= t^2* f_eq t:=by
   intro a ha t ht
   have hab: a= b:=(𝒠.mp ha).2
   rw [hab,show -(b:ℂ)/2+ t+(b:ℂ)/2= t by ring]
   unfold ab f_eq
   rw [cD ht];ring
 have h_same:∀ a∈ bm,∀ t:ℂ,t≠0→
     ab (-(b:ℂ)/2+ t+(a:ℂ)/2)= t* et a t:=by
   intro a ha t ht
   have hmod: a % 2= b % 2:=(𝒠.mp ha).2.2
   let k:ℤ:=((a:ℤ)-(b:ℤ))/2
   have hk:((a:ℂ)-(b:ℂ))/2=(k:ℂ):=by
     have h2:(a:ℤ)-(b:ℤ)=2* k:=by omega
     have h2C:(a:ℂ)-(b:ℂ)=2*(k:ℂ):=by exact_mod_cast h2
     rw [h2C];ring
   rw [show -(b:ℂ)/2+ t+(a:ℂ)/2= t+((a:ℂ)-(b:ℂ))/2 by ring]
   unfold ab et
   rw [hk,tan_pi_add_int t k,cD ht]
   ring
 have h_opp:∀ a∈ bU,∀ t:ℂ,t≠0→ g0 t≠0→
     ab (-(b:ℂ)/2+ t+(a:ℂ)/2)= f_opp a t/ t:=by
   intro a ha t ht hg0
   have hmod: a % 2≠ b % 2:=(𝒠.mp ha).2
   let k:ℤ:=((a:ℤ)-(b:ℤ)-1)/2
   have hk:((a:ℂ)-(b:ℂ))/2=(k:ℂ)+1/2:=by
     have h2:(a:ℤ)-(b:ℤ)=2* k+1:=by omega
     have h2C:(a:ℂ)-(b:ℂ)=2*(k:ℂ)+1:=by exact_mod_cast h2
     rw [h2C];ring
   rw [show -(b:ℂ)/2+ t+(a:ℂ)/2= t+((a:ℂ)-(b:ℂ))/2 by ring]
   unfold ab f_opp
   rw [hk,show t+((k:ℂ)+1/2)= t+(k:ℂ)+1/2 by ring,
     dG t k,cD ht]
   field_simp [ht,hg0]
 let numP:ℕ:=2* A_eq.card+ bm.card
 let denP:ℕ:=pG+ bU.card
 obtain ⟨hord,hord_strict⟩:=orderBound hA b
 let H:ℂ→ℂ:=fun t=>
   t^(numP+1- denP)*(hG t*(∏ _a∈ A_eq,f_eq t)*(∏ a∈ bm,et a t)*(∏ a∈ bU,f_opp a t))
 have hH_diff: DifferentiableAt ℂ H 0:=by
   have hd1: DifferentiableAt ℂ (fun t:ℂ=>t^(numP+1- denP)) 0:=differentiableAt_id.pow _
   have hd_eq: DifferentiableAt ℂ (fun t:ℂ=>∏ _a∈ A_eq,f_eq t) 0:=
     DifferentiableAt.fun_finsetProd fun _ _=>bd.neg
   have hd_same: DifferentiableAt ℂ (fun t:ℂ=>∏ a∈ bm,et a t) 0:=
     DifferentiableAt.fun_finsetProd fun a _=>
       ((differentiableAt_id.add (differentiableAt_const _)).neg).mul bd
   have hd_opp: DifferentiableAt ℂ (fun t:ℂ=>∏ a∈ bU,f_opp a t) 0:=
     DifferentiableAt.fun_finsetProd fun a _=>
       (differentiableAt_id.add (differentiableAt_const _)).div bd d4
   exact hd1.mul (((hhG_diff.mul hd_eq).mul hd_same).mul hd_opp)
 refine ⟨H,hH_diff,?_,?_⟩
 · intro hnot
   have hpos:0< numP+1- denP:=Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hord_strict hnot))
   dsimp [H]
   rw [zero_pow hpos.ne',zero_mul]
 · have hg0_nz:∀ᶠ t:ℂ in 𝓝[≠] 0,g0 t≠0:=
     nhdsWithin_le_nhds (bd.continuousAt.eventually_ne d4)
   filter_upwards [hhG_eq,hg0_nz,self_mem_nhdsWithin] with t htG htg0 htne
   unfold b0
   rw [htG,hunion,Finset.prod_union hdisj2,Finset.prod_union hdisj1]
   have hp1:(∏ a∈ A_eq,ab (-(b:ℂ)/2+ t+(a:ℂ)/2))=
       t^(2* A_eq.card)*(∏ _a∈ A_eq,f_eq t):=by
     rw [𝒡 rfl fun a ha=>h_eq a ha t htne,bP,ef,← pow_mul]
   have hp2:(∏ a∈ bm,ab (-(b:ℂ)/2+ t+(a:ℂ)/2))=
       t^ bm.card*(∏ a∈ bm,et a t):=by
     rw [𝒡 rfl fun a ha=>h_same a ha t htne,bP,ef]
   have hp3:(∏ a∈ bU,ab (-(b:ℂ)/2+ t+(a:ℂ)/2))=
       (∏ a∈ bU,f_opp a t)/ t^ bU.card:=by
     rw [𝒡 rfl fun a ha=>h_opp a ha t htne htg0,Finset.prod_div_distrib,ef]
   rw [hp1,hp2,hp3]
   dsimp only [H]
   have hpow_eq: t^(numP+1- denP)* t^ denP= t^ numP* t:=by
     rw [← pow_add,Nat.sub_add_cancel hord,pow_succ]
   have ht_den: t^ denP≠0:=pow_ne_zero _ htne
   have ht_pG: t^ pG≠0:=pow_ne_zero _ htne
   have ht_opp: t^ bU.card≠0:=pow_ne_zero _ htne
   have hpow_num: t^(2* A_eq.card)* t^ bm.card= t^ numP:=by
     dsimp [numP];rw [pow_add]
   have hpow_den: t^ pG* t^ bU.card= t^ denP:=by
     dsimp [denP];rw [pow_add]
   rw [eq_div_iff htne]
   calc hG t/ t^ pG*(t^(2* A_eq.card)*(∏ _a∈ A_eq,f_eq t) *
           (t^ bm.card*∏ a∈ bm,et a t)*((∏ a∈ bU,f_opp a t)/ t^ bU.card))* t
       = (hG t*(∏ _a∈ A_eq,f_eq t)*(∏ a∈ bm,et a t)*(∏ a∈ bU,f_opp a t)) *
           ((t^ numP* t)/ t^ denP):=by
         rw [← hpow_num,← hpow_den,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv];ring
     _=(hG t*(∏ _a∈ A_eq,f_eq t)*(∏ a∈ bm,et a t)*(∏ a∈ bU,f_opp a t)) *
           t^(numP+1- denP):=by
         rw [← hpow_eq,mul_div_cancel_right₀ _ ht_den]
     _=_:=by ring
noncomputable def cB (A: Finset ℕ) (b:ℕ):ℂ:=
 open Classical in
 if hA: bu A then (a2 hA b).choose 0 else 0
def eU {A: Finset ℕ} (hA: bu A) (b:ℕ):
   Tendsto (fun t:ℂ=>t* b0 A (-(b:ℂ)/2+ t)) (𝓝[≠] 0) (𝓝 (cB A b)):=by
 have hspec:=(a2 hA b).choose_spec
 have hval: cB A b=(a2 hA b).choose 0:=by
   unfold cB;exact dif_pos hA
 rw [hval]
 refine (hspec.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
 filter_upwards [hspec.2.2,self_mem_nhdsWithin] with t ht hne
 rw [ht,mul_div_cancel₀ _ hne]
def ladderRes_range (e:ℕ):
   cB (al e) e=
     ((𝒤 (((e:ℝ)+1)/2)/𝒤 (1/2):ℝ):ℂ):=by
 have h1:=eU (de e) e
 have h2:=dp e
 have heq:(fun t:ℂ=>t* b0 (al e) (-(e:ℂ)/2+ t))=
     (fun u:ℂ=>u*(𝒝 (u-(e:ℂ)/2) *
       ∏ k∈ al e,ab (u-(e:ℂ)/2+(k:ℂ)/2))):=by
   funext u
   unfold b0
   congr 2
   · congr 1;ring
   · refine 𝒡 rfl fun k _=>?_
     congr 1;ring
 rw [heq] at h1
 exact tendsto_nhds_unique h1 h2
def eu (w₀:ℂ) (e:ℕ) (hne:∀ k< e,𝒝 (w₀+(k:ℂ)/2)≠0):
   𝒝 w₀*(∏ k∈ al e,𝒝 (w₀+(k:ℂ)/2+1/2)/𝒝 (w₀+(k:ℂ)/2))=𝒝 (w₀+(e:ℂ)/2):=by
 induction e with
 | zero=>simp
 | succ e ih=>
   rw [Finset.prod_range_succ,← mul_assoc,ih (fun k hk=>hne k (by omega))]
   have eB: w₀+((e+1:ℕ):ℂ)/2= w₀+(e:ℂ)/2+1/2:=by push_cast;ring
   rw [eB,mul_div_cancel₀ _ (hne e (by omega))]
def dL {N:ℕ} (ν e: Fin N→ℕ) (δ: Fin N→ℂ)
   (hδ:∀ i j: Fin N,i≠ j→∀ m:ℤ,δ i-δ j≠(m:ℂ)/2):
   (∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ al (e j),𝒝 (((ν i:ℂ)-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j))) *
   (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
       ∏ k∈ al (e i),∏ l∈ al (e j),
         ab ((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j)))=
   ∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ al (e j),𝒝 ((((ν i+ e i:ℕ):ℂ)-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j)):=by
 classical
 let gr (z:ℂ):ℂ:=𝒝 (z+1/2)/𝒝 z
 have hsplit:
     (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
       ∏ k∈ al (e i),∏ l∈ al (e j),
         ab ((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j)))=
     ∏ i: Fin N,∏ j∈ am.erase i,
       ∏ l∈ al (e j),∏ k∈ al (e i),
         gr ((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j)):=by
   have h1:∀ i j: Fin N,
       (∏ k∈ al (e i),∏ l∈ al (e j),
         ab ((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j)))=
       (∏ l∈ al (e j),∏ k∈ al (e i),
         gr ((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j))) *
       (∏ k∈ al (e i),∏ l∈ al (e j),
         gr ((((ν j:ℂ)+(l:ℂ))-((ν i:ℂ)+(k:ℂ)))/2+(δ j-δ i))):=by
     intro i j
     simp_rw [cb]
     change (∏ k∈ al (e i),∏ l∈ al (e j),
         gr ((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j)) *
         gr (-((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j))))=_
     simp_rw [bP]
     congr 1
     · exact Finset.prod_comm
     · refine 𝒡 rfl fun k _=>𝒡 rfl fun l _=>?_
       congr 1;ring
   simp_rw [h1,bP]
   let F (i j: Fin N):ℂ:=
     ∏ l∈ al (e j),∏ k∈ al (e i),
       gr ((((ν i:ℂ)+(k:ℂ))-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j))
   change (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),F i j) *
       (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),F j i)=
       ∏ i: Fin N,∏ j∈ am.erase i,F i j
   have hswap:(∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),F j i)=
       ∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>j< i),F i j:=by
     simp_rw [Finset.prod_filter]
     exact Finset.prod_comm
   rw [hswap,← bP]
   refine 𝒡 rfl fun i _=>?_
   have c4: Disjoint (am.filter (fun j: Fin N=>i< j))
       (am.filter (fun j: Fin N=>j< i)):=by
     rw [𝓎];intro j _ h1 h2;exact lt_asymm h1 h2
   rw [← Finset.prod_union c4]
   congr 1;ext j
   simp only [eX,𝒠,aY,true_and,eg,and_true]
   constructor
   · rintro (h | h)
     · exact ne_of_gt h
     · exact ne_of_lt h
   · intro h
     rcases lt_or_gt_of_ne h with h1 | h1
     · exact Or.inr h1
     · exact Or.inl h1
 rw [hsplit,← bP]
 refine 𝒡 rfl fun i _=>?_
 rw [← bP]
 refine 𝒡 rfl fun j hj=>?_
 have hij: i≠ j:=(𝒽 hj).symm
 rw [← bP]
 refine 𝒡 rfl fun l _=>?_
 have htel:=eu
   (((ν i:ℂ)-((ν j:ℂ)+(l:ℂ)))/2+(δ i-δ j)) (e i) fun k _=>by
     apply Complex.Gamma_ne_zero
     intro m hm
     have heq:δ i-δ j=((-(2*(m:ℤ)+(ν i:ℤ)+(k:ℤ)-((ν j:ℤ)+(l:ℤ))):ℤ):ℂ)/2:=by
       push_cast;linear_combination hm
     exact hδ i j hij _ heq
 convert htel using 2
 · refine 𝒡 rfl fun k _=>?_
   dsimp [gr];congr 2 <;> ring
 · push_cast;ring
def cP {N n L:ℕ} {ν e₁ e₂: Fin N→ℕ}
   (he₁:∑ j,e₁ j= n) (he₂:∑ j,e₂ j= n)
   (hf₁:∀ j,L-ν j≤ e₁ j ∧ e₁ j≤ L+1-ν j)
   (hf₂:∀ j,L-ν j≤ e₂ j ∧ e₂ j≤ L+1-ν j):
   (∏ j,∏ k∈ al (e₁ j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)) *
   (∏ j,∏ k∈ al (e₁ j),𝒤 (((e₁ j:ℝ)-(k:ℝ))/2)) *
   (∏ i,∏ j∈ am.erase i,
     ∏ l∈(al (e₁ j)).filter (fun l=>ν i+ e₁ i≠ν j+ l),𝒤 (((ν i+ e₁ i:ℕ)-(ν j+ l:ℝ))/2))=
   (∏ j,∏ k∈ al (e₂ j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)) *
   (∏ j,∏ k∈ al (e₂ j),𝒤 (((e₂ j:ℝ)-(k:ℝ))/2)) *
   (∏ i,∏ j∈ am.erase i,
     ∏ l∈(al (e₂ j)).filter (fun l=>ν i+ e₂ i≠ν j+ l),𝒤 (((ν i+ e₂ i:ℕ)-(ν j+ l:ℝ))/2)):=by
 classical
 let occM (e: Fin N→ℕ):Multiset ℕ:=
   (am: Finset (Fin N)).val.bind fun j=>(al (e j)).val.map (fun l=>ν j+ l)
 let topM (e: Fin N→ℕ):Multiset ℕ:=
   (am: Finset (Fin N)).val.map fun i=>ν i+ e i
 have hcount_occ (e: Fin N→ℕ) (he:∑ j,e j= n)
     (hf:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j) (E:ℕ):
     Multiset.count E (occM e)=
       if E< L then (am.filter (fun j: Fin N=>ν j≤ E)).card
       else if E= L then n- levelsBelow ν L
       else 0:=by
   have h1:∀ j: Fin N,Multiset.count E ((al (e j)).val.map (fun l=>ν j+ l))=
       if ν j≤ E ∧ E<ν j+ e j then 1 else 0:=by
     intro j
     rw [Multiset.count_map]
     have hsub: Multiset.filter (fun l=>E=ν j+ l) (al (e j)).val=
         ((al (e j)).filter (fun l=>E=ν j+ l)).val:=rfl
     rw [hsub,Finset.card_val]
     by_cases hc:ν j≤ E ∧ E<ν j+ e j
     · have hset:(al (e j)).filter (fun l=>E=ν j+ l)={E-ν j}:=by
         ext l;simp only [𝒠,bl,Finset.mem_singleton];omega
       simp [hset,hc]
     · have hset:(al (e j)).filter (fun l=>E=ν j+ l)=∅:=by
         ext l;simp only [𝒠,bl,Finset.notMem_empty,iff_false];omega
       simp [hset,hc]
   have hbind: Multiset.count E (occM e)=
       ∑ j: Fin N,Multiset.count E ((al (e j)).val.map (fun l=>ν j+ l)):=by
     unfold occM
     rw [Multiset.count_bind]
     rfl
   rw [hbind]
   simp_rw [h1]
   by_cases hEL: E< L
   · rw [if_pos hEL]
     have hiff:∀ j: Fin N,(ν j≤ E ∧ E<ν j+ e j)↔ν j≤ E:=fun j=>by
       have:=hf j;omega
     simp_rw [hiff]
     simp [Finset.sum_boole]
   · rw [if_neg hEL]
     by_cases hEq: E= L
     · rw [hEq,if_pos rfl]
       have hsum:(∑ j: Fin N,e j)=(∑ j: Fin N,(L-ν j)) +
           ∑ j: Fin N,(if ν j≤ L ∧ L<ν j+ e j then 1 else 0):=by
         rw [← fc]
         refine bT rfl fun j _=>?_
         have:=hf j;split_ifs <;> omega
       rw [he] at hsum
       change n= levelsBelow ν L+_ at hsum
       omega
     · rw [if_neg hEq]
       refine Finset.sum_eq_zero fun j _=>?_
       have:=hf j;rw [if_neg (by omega)]
 have hocc_eq: occM e₁= occM e₂:=by
   rw [Multiset.ext]
   intro E
   rw [hcount_occ e₁ he₁ hf₁ E,hcount_occ e₂ he₂ hf₂ E]
 have hcount_top (e: Fin N→ℕ) (he:∑ j,e j= n)
     (hf:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j) (E:ℕ):
     Multiset.count E (topM e)=
       if E< L then 0
       else if E= L then shellSize ν L-(n- levelsBelow ν L)
       else if E= L+1 then (n- levelsBelow ν L)+(am.filter (fun j: Fin N=>ν j= L+1)).card
       else (am.filter (fun j: Fin N=>ν j= E)).card:=by
   have hmap: Multiset.count E (topM e)=(am.filter (fun i: Fin N=>ν i+ e i= E)).card:=by
     unfold topM
     rw [Multiset.count_map]
     have:(am.val.filter (fun i: Fin N=>E=ν i+ e i)).card=
         (am.filter (fun i: Fin N=>ν i+ e i= E)).card:=by
       congr 1;ext i;simp [eq_comm]
     exact this
   rw [hmap]
   have hfill_cnt:(am.filter (fun i: Fin N=>ν i≤ L ∧ ν i+ e i= L+1)).card= n- levelsBelow ν L:=by
     have hsum:(∑ i: Fin N,e i)=(∑ i: Fin N,(L-ν i)) +
         ∑ i: Fin N,(if ν i≤ L ∧ ν i+ e i= L+1 then 1 else 0):=by
       rw [← fc]
       refine bT rfl fun i _=>?_
       have:=hf i;split_ifs <;> omega
     rw [Finset.card_filter]
     rw [he] at hsum
     change n= levelsBelow ν L+_ at hsum
     omega
   by_cases hEL: E< L
   · rw [if_pos hEL]
     have: am.filter (fun i: Fin N=>ν i+ e i= E)=∅:=by
       ext i;simp;have:=hf i;omega
     simp [this]
   · rw [if_neg hEL]
     by_cases hEq: E= L
     · rw [hEq,if_pos rfl]
       have hpart:(am.filter (fun i: Fin N=>ν i≤ L)).card=
           (am.filter (fun i: Fin N=>ν i≤ L ∧ ν i+ e i= L)).card +
           (am.filter (fun i: Fin N=>ν i≤ L ∧ ν i+ e i= L+1)).card:=by
         rw [← Finset.card_union_of_disjoint (by rw [𝓎];intro i _ h1 h2;omega)]
         congr 1;ext i;simp only [eX,𝒠,aY,true_and]
         have:=hf i;omega
       have heq_set: am.filter (fun i: Fin N=>ν i+ e i= L)=
           am.filter (fun i: Fin N=>ν i≤ L ∧ ν i+ e i= L):=by
         ext i;simp;omega
       rw [heq_set];unfold shellSize;omega
     · rw [if_neg hEq]
       by_cases hEq1: E= L+1
       · rw [hEq1,if_pos rfl]
         have c4: Disjoint (am.filter (fun i: Fin N=>ν i≤ L ∧ ν i+ e i= L+1))
             (am.filter (fun i: Fin N=>ν i= L+1)):=by
           rw [𝓎];intro i _ h1 h2;omega
         have hun: am.filter (fun i: Fin N=>ν i+ e i= L+1)=
             am.filter (fun i: Fin N=>ν i≤ L ∧ ν i+ e i= L+1) ∪
             am.filter (fun i: Fin N=>ν i= L+1):=by
           ext i;simp only [eX,𝒠,aY,true_and]
           have:=hf i;omega
         rw [hun,Finset.card_union_of_disjoint c4,hfill_cnt]
       · rw [if_neg hEq1]
         congr 1;ext i;simp only [𝒠,aY,true_and]
         have:=hf i;omega
 have htop_eq: topM e₁= topM e₂:=by
   rw [Multiset.ext]
   intro E
   rw [hcount_top e₁ he₁ hf₁ E,hcount_top e₂ he₂ hf₂ E]
 have hscalar (e: Fin N→ℕ):
     (∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2))=
     ((occM e).map (fun E:ℕ=>𝒤 (((E:ℝ)+1)/2))).prod:=by
   unfold occM
   rw [Multiset.map_bind,Multiset.prod_bind]
   change (∏ j: Fin N,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2))=
     ∏ j: Fin N,(((al (e j)).val.map (fun l=>ν j+ l)).map
       (fun E:ℕ=>𝒤 (((E:ℝ)+1)/2))).prod
   refine 𝒡 rfl fun j _=>?_
   rw [Multiset.map_map]
   change (∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2))=
     ∏ k∈ al (e j),𝒤 ((((ν j+ k:ℕ):ℝ)+1)/2)
   refine 𝒡 rfl fun k _=>?_
   congr 2;push_cast;ring
 have hown_cross (e: Fin N→ℕ):
     (∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)) *
     (∏ i,∏ j∈ am.erase i,
       ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2))=
     ((topM e).map fun T:ℕ=>
       (((occM e).filter (fun E:ℕ=>T≠ E)).map (fun E:ℕ=>𝒤 (((T:ℝ)-(E:ℝ))/2))).prod).prod:=by
   have hown_rw:(∏ j: Fin N,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2))=
       ∏ i: Fin N,∏ l∈(al (e i)).filter (fun l=>ν i+ e i≠ν i+ l),𝒤 (((ν i+ e i:ℕ)-(ν i+ l:ℝ))/2):=by
     refine 𝒡 rfl fun i _=>?_
     have cp:(al (e i)).filter (fun l=>ν i+ e i≠ν i+ l)= al (e i):=by
       rw [Finset.filter_eq_self]
       intro l hl;have:=bl.mp hl;omega
     rw [cp]
     refine 𝒡 rfl fun l _=>?_
     congr 2;push_cast;ring
   rw [hown_rw,← bP]
   have hcomb:∀ i: Fin N,
       (∏ l∈(al (e i)).filter (fun l=>ν i+ e i≠ν i+ l),𝒤 (((ν i+ e i:ℕ)-(ν i+ l:ℝ))/2)) *
       (∏ j∈ am.erase i,
         ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2))=
       ∏ j: Fin N,∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2):=fun i=>𝒵 am
       (fun j=>∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)) (aY i)
   simp_rw [hcomb]
   unfold topM occM
   rw [Multiset.map_map]
   change (∏ i: Fin N,∏ j: Fin N,
       ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2))=
     ∏ i: Fin N,(((am.val.bind fun j=>(al (e j)).val.map fun l=>ν j+ l).filter
       (fun E:ℕ=>ν i+ e i≠ E)).map (fun E:ℕ=>𝒤 ((((ν i+ e i:ℕ):ℝ)-(E:ℝ))/2))).prod
   refine 𝒡 rfl fun i _=>?_
   rw [Multiset.filter_bind,Multiset.map_bind,Multiset.prod_bind]
   change (∏ j: Fin N,∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2))=
     ∏ j: Fin N,((((al (e j)).val.map fun l=>ν j+ l).filter
       (fun E:ℕ=>ν i+ e i≠ E)).map (fun E:ℕ=>𝒤 ((((ν i+ e i:ℕ):ℝ)-(E:ℝ))/2))).prod
   refine 𝒡 rfl fun j _=>?_
   rw [Multiset.filter_map,Multiset.map_map]
   change (∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2))=
     ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 ((((ν i+ e i:ℕ):ℝ)-((ν j+ l:ℕ):ℝ))/2)
   refine 𝒡 rfl fun l _=>?_
   congr 2;push_cast;ring
 rw [mul_assoc,mul_assoc,hscalar e₁,hscalar e₂,hown_cross e₁,hown_cross e₂,hocc_eq,htop_eq]
end OMA.ad
namespace OMA.bZ
open OMA.S_arxiv_2611_22414 OMA.aC
open OMA.bc
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology
abbrev aO:=OMA.ad.bu
noncomputable abbrev ai:=OMA.ad.b0
noncomputable abbrev aG:=OMA.ad.cB
def cw (n a b:ℕ):
   n.descFactorial a*(n- a).descFactorial b= n.descFactorial (a+ b):=by
 induction b with
 | zero=>simp
 | succ b ih=>
   rw [Nat.descFactorial_succ,← Nat.add_assoc,Nat.descFactorial_succ]
   have hsub: n- a- b= n-(a+ b):=by omega
   rw [hsub]
   calc n.descFactorial a*((n-(a+ b))*(n- a).descFactorial b)
       = (n-(a+ b))*(n.descFactorial a*(n- a).descFactorial b):=by ring
     _=(n-(a+ b))* n.descFactorial (a+ b):=by rw [ih]
def er (s t:ℕ) (ht:1≤ t):
   t* s.descFactorial (t-1)+ s.descFactorial t=(s+1).descFactorial t:=by
 obtain ⟨r,rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega: t≠0)
 simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
 rw [Nat.descFactorial_succ,Nat.succ_descFactorial_succ]
 by_cases hrs: r≤ s
 · have hadd:(r+1)+(s- r)= s+1:=by omega
   calc (r+1)* s.descFactorial r+(s- r)* s.descFactorial r
       = ((r+1)+(s- r))* s.descFactorial r:=by ring
     _=(s+1)* s.descFactorial r:=by rw [hadd]
 · have h0: s.descFactorial r=0:= Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
   simp [h0]
noncomputable def ah {N:ℕ} (ν: Fin N→ℕ) (δ: Fin N→ℂ) (j: Fin N) (l:ℕ):ℂ:=
 -((ν j:ℂ)+(l:ℂ))/2-δ j
def af {N:ℕ} (A: Fin N→ Finset ℕ):ℕ:=
 ∑ j: Fin N,(A j).card
def ay {N:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ):ℕ:=
 ∑ j: Fin N,∑ l∈ A j,(ν j+ l)
def aQ (S: Finset ℕ):Prop:=
 ∀ t:ℕ,aO (S.filter (· < t))
lemma dB: aQ ∅:=by
 intro t;simpa using OMA.ad.cs
def bf {S: Finset ℕ} (hS: aQ S):
   aO S:=by
 by_cases hne: S.Nonempty
 · let M:=S.max' hne+1
   have cp: S.filter (· < M)= S:= Finset.filter_true_of_mem fun a ha=>
     Nat.lt_succ_of_le (Finset.le_max' S a ha)
   simpa [cp] using hS M
 · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
   exact OMA.ad.cs
def ck (e:ℕ):aQ (al e):=by
 intro t
 have cp:(al e).filter (· < t)= al (min e t):=by
   ext x;simp [𝒠,bl]
 rw [cp]
 exact OMA.ad.de (min e t)
def dl {S: Finset ℕ} (hS: aQ S) {b:ℕ}
   (hlt:∀ a∈ S,a< b) (hmod: b % 2= S.card % 2):
   aQ (insert b S):=by
 intro t
 by_cases htb: t≤ b
 · have cp:(insert b S).filter (· < t)= S.filter (· < t):=by
     ext x;simp only [𝒠,Finset.mem_insert]
     constructor
     · rintro ⟨rfl | hx,hxt⟩
       · omega
       · exact ⟨hx,hxt⟩
     · rintro ⟨hx,hxt⟩;exact ⟨Or.inr hx,hxt⟩
   rw [cp]
   exact hS t
 · have cp:(insert b S).filter (· < t)= insert b S:=by
     refine Finset.filter_true_of_mem fun x hx=>?_
     rcases Finset.mem_insert.mp hx with rfl | hxS
     · omega
     · have:=hlt x hxS;omega
   rw [cp]
   have hbnot: b∉ S:=fun h=>lt_irrefl b (hlt b h)
   exact OMA.ad.ce (bf hS) hbnot hmod
def cW {S: Finset ℕ} (hS: aQ S) (b:ℕ):
   aQ (S.filter (· < b)):=by
 intro t
 have cp:(S.filter (· < b)).filter (· < t)= S.filter (· < min b t):=by
   ext x;simp [𝒠,and_assoc]
 rw [cp]
 exact hS (min b t)
def dS {S: Finset ℕ} {b:ℕ} (hb: b∉ S)
   (hS: aO S) (hins: aO (insert b S)):
   b % 2= S.card % 2:=by
 have hsumS: OMA.ad.aD S +
     OMA.ad.aM S= S.card:=by
   unfold OMA.ad.aD OMA.ad.aM
   have c4: Disjoint (S.filter (fun a=>a % 2=0)) (S.filter (fun a=>a % 2=1)):=by
     rw [𝓎];intro _ _ h1 h2;omega
   rw [← Finset.card_union_of_disjoint c4]
   congr 1;ext a;simp only [eX,𝒠]
   constructor
   · rintro (h | h) <;> exact h.1
   · intro ha;by_cases h0: a % 2=0;· exact Or.inl ⟨ha,h0⟩
     exact Or.inr ⟨ha,by omega⟩
 unfold aO OMA.ad.bu at hS hins
 by_cases hb0: b % 2=0
 · have hE: OMA.ad.aD (insert b S)=
       OMA.ad.aD S+1:=by
     unfold OMA.ad.aD
     rw [Finset.filter_insert,if_pos hb0,𝒻 (by simp [hb])]
   have hO: OMA.ad.aM (insert b S)=
       OMA.ad.aM S:=by
     unfold OMA.ad.aM
     rw [Finset.filter_insert,if_neg (by omega)]
   rw [hE,hO] at hins
   rcases hS with h | h <;> rcases hins with h' | h' <;> omega
 · have hb1: b % 2=1:=by omega
   have hE: OMA.ad.aD (insert b S)=
       OMA.ad.aD S:=by
     unfold OMA.ad.aD
     rw [Finset.filter_insert,if_neg hb0]
   have hO: OMA.ad.aM (insert b S)=
       OMA.ad.aM S+1:=by
     unfold OMA.ad.aM
     rw [Finset.filter_insert,if_pos hb1,𝒻 (by simp [hb])]
   rw [hE,hO] at hins
   rcases hS with h | h <;> rcases hins with h' | h' <;> omega
def av {N:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ) (k:ℕ):Finset (Fin N):=
 am.filter fun j=>ν j≤ k ∧ (k-ν j)∉ A j ∧ (k-ν j) % 2=(A j).card % 2
def ax {N:ℕ} (ν: Fin N→ℕ) (k:ℕ) (A: Fin N→ Finset ℕ) (j₀: Fin N):
   Fin N→ Finset ℕ:=𝒺 A j₀ (insert (k-ν j₀) (A j₀))
def au {N:ℕ} (ν: Fin N→ℕ) (k:ℕ) (A: Fin N→ Finset ℕ) (T: Finset (Fin N)):
   Fin N→ Finset ℕ:=
 fun j=>if j∈ T then insert (k-ν j) (A j) else A j
lemma addLevel_empty {N:ℕ} (ν: Fin N→ℕ) (k:ℕ) (A: Fin N→ Finset ℕ):
   au ν k A ∅= A:=by
 funext j;simp [au]
def addLevel_insert {N:ℕ} (ν: Fin N→ℕ) (k:ℕ) (A: Fin N→ Finset ℕ)
   (j₀: Fin N) (T: Finset (Fin N)):
   au ν k (ax ν k A j₀) T= au ν k A (insert j₀ T):=by
 funext j
 by_cases hj: j= j₀
 · subst hj
   by_cases hT: j∈ T <;> simp [au,ax,hT]
 · simp [au,ax,hj]
def el {N:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ) (k:ℕ) (j₀: Fin N):
   av ν (ax ν k A j₀) k=(av ν A k).erase j₀:=by
 ext j
 by_cases hj: j= j₀
 · subst hj
   simp only [eg,ne_eq,not_true_eq_false,false_and,iff_false]
   intro h
   have hnot:=(𝒠.mp h).2.2.1
   simp [ax] at hnot
 · unfold av ax
   simp only [eg,ne_eq,hj,not_false_eq_true,true_and,𝒠,aY]
   rw [𝓑 hj]
def cE {N:ℕ} (ν: Fin N→ℕ) (k:ℕ) (A: Fin N→ Finset ℕ)
   (T: Finset (Fin N)) (hnot:∀ j∈ T,(k-ν j)∉ A j):
   af (au ν k A T)= af A+ T.card:=by
 unfold af au
 have h1:∀ j: Fin N,(if j∈ T then insert (k-ν j) (A j) else A j).card=
     (A j).card+(if j∈ T then 1 else 0):=fun j=>by
   split_ifs with hj
   · exact 𝒻 (hnot j hj)
   · simp
 simp_rw [h1,fc]
 simp
noncomputable def aT {N:ℕ} (ν: Fin N→ℕ) (n K:ℕ):Finset (Fin N→ Finset ℕ):=
 open Classical in
 (Fintype.piFinset fun j: Fin N=>(al (K-ν j)).powerset).filter fun A=>
   (∀ j: Fin N,aQ (A j)) ∧ af A≤ n
def aJ {N:ℕ} (ν: Fin N→ℕ) (n K:ℕ) (A: Fin N→ Finset ℕ):
   A∈ aT ν n K ↔
     (∀ j: Fin N,A j⊆ al (K-ν j)) ∧
     (∀ j: Fin N,aQ (A j)) ∧
     af A≤ n:=by
 classical
 simp [aT,Fintype.mem_piFinset,𝓃]
def ReachStates_zero {N:ℕ} (ν: Fin N→ℕ) (n:ℕ):
   aT ν n 0={fun _=>∅}:=by
 ext A
 rw [aJ,Finset.mem_singleton]
 constructor
 · rintro ⟨hsub,_,_⟩
   funext j
   have h:=hsub j
   simp only [Nat.zero_sub,Finset.range_zero,Finset.subset_empty] at h
   exact h
 · rintro rfl
   refine ⟨fun j=>by simp,fun _=>dB,?_⟩
   simp [af]
noncomputable def br {N:ℕ} (A: Fin N→ Finset ℕ):ℂ:=
 ∏ j: Fin N,∏ l∈ A j,aG ((A j).filter (· < l)) l
noncomputable def ap {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ)
   (A: Fin N→ Finset ℕ):ℂ:=
 (∏ j: Fin N,∏ l∈ A j,(x:ℂ)^(ah ν δ j l)*𝒝 (1/2- ah ν δ j l)) *
 br A *
 (∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ A j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l)) *
 (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
   ∏ l₁∈ A i,∏ l₂∈ A j,ab (ah ν δ j l₂- ah ν δ i l₁))
end OMA.bZ
namespace OMA.bV
open OMA.S_arxiv_2611_22414 OMA.aC
open OMA.bc OMA.bZ
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology
def ac {N:ℕ} (j: Fin N):ℝ:=(j:ℕ)
noncomputable def aa {N:ℕ} (x:ℝ) (u:ℂ) (j: Fin N):ℂ:=
 (u/(𝒧 x:ℂ))*(ac j:ℂ)
def aZ {N:ℕ} {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
   {u:ℂ} (hu:‖u‖≤2) (j: Fin N):
   ‖aa x u j‖ < 1/32:=by
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hlog:64*((N:ℝ)+1) < 𝒧 x:=by
   rwa [Real.lt_log_iff_exp_lt (by linarith)]
 have a7:0 < 𝒧 x:=by linarith [𝒨 (α:=ℝ) N]
 have hj_lt:(j:ℝ)<(N:ℝ):=by exact_mod_cast j.isLt
 unfold aa ac
 rw [norm_mul,norm_div,𝓀,Real.norm_of_nonneg a7.le,𝓀,Real.norm_of_nonneg (𝒨 _)]
 rw [div_mul_eq_mul_div,div_lt_iff₀ a7]
 linarith only [hj_lt,hlog,mul_le_mul_of_nonneg_right hu (𝒨 (α:=ℝ) (j:ℕ))]
def bF {N:ℕ} {x:ℝ} (hx:1< x)
   {u:ℂ} (hu:‖u‖=1) {i j: Fin N} (hij: i≠ j):
   (𝒧 x)⁻¹≤‖aa x u i- aa x u j‖:=by
 have a7:0 < 𝒧 x:= Real.log_pos hx
 have dx: aa x u i- aa x u j=
     (u/(𝒧 x:ℂ))*(((ac i- ac j:ℝ):ℂ)):=by
   unfold aa;push_cast;ring
 rw [dx,norm_mul,norm_div,hu,𝓀,Real.norm_of_nonneg a7.le,𝓀,Real.norm_eq_abs,one_div]
 have hge1:(1:ℝ)≤|ac i- ac j|:=by
   unfold ac
   have hne:(i:ℕ)≠(j:ℕ):=fun h=>hij (Fin.ext h)
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have:((i:ℕ)+1:ℝ)≤(j:ℝ):=by exact_mod_cast hlt
     rw [abs_of_neg (by linarith)];linarith
   · have:((j:ℕ)+1:ℝ)≤(i:ℝ):=by exact_mod_cast hgt
     rw [abs_of_pos (by linarith)];linarith
 calc (𝒧 x)⁻¹=(𝒧 x)⁻¹*1:=(mul_one _).symm
   _≤(𝒧 x)⁻¹*|ac i- ac j| :=
       mul_le_mul_of_nonneg_left hge1 (inv_nonneg.mpr a7.le)
def bG {N:ℕ} {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
   {u:ℂ} (hu:‖u‖≤1) (i j: Fin N):
   ‖aa x u i- aa x u j‖ < 1/32:=by
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hlog:64*((N:ℝ)+1) < 𝒧 x:=by
   rwa [Real.lt_log_iff_exp_lt (by linarith)]
 have a7:0 < 𝒧 x:=by linarith [𝒨 (α:=ℝ) N]
 have dx: aa x u i- aa x u j=
     (u/(𝒧 x:ℂ))*(((ac i- ac j:ℝ):ℂ)):=by
   unfold aa;push_cast;ring
 rw [dx,norm_mul,norm_div,𝓀,Real.norm_of_nonneg a7.le,𝓀,Real.norm_eq_abs,div_mul_eq_mul_div,div_lt_iff₀ a7]
 have hi:(i:ℝ)<(N:ℝ):=by exact_mod_cast i.isLt
 have hj:(j:ℝ)<(N:ℝ):=by exact_mod_cast j.isLt
 have habs:|ac i- ac j|≤(N:ℝ):=by
   unfold ac;rw [abs_le]
   constructor <;> linarith [𝒨 (α:=ℝ) (i:ℕ),𝒨 (α:=ℝ) (j:ℕ)]
 have h1:‖u‖*|ac i- ac j|≤1*(N:ℝ):=
   mul_le_mul hu habs (abs_nonneg _) zero_le_one
 linarith
def norm_sin_pi_ge {z:ℂ} (hre:|z.re|≤1/2):
   2*‖z‖≤‖d3 ((Real.pi:ℂ)* z)‖:=by
 have hsq:=cr ((Real.pi:ℂ)* z)
 have hre':((Real.pi:ℂ)* z).re= Real.pi* z.re:=by simp
 have him':((Real.pi:ℂ)* z).im= Real.pi* z.im:=by simp
 rw [hre',him'] at hsq
 have hsin_re:2*|z.re|≤|Real.sin (Real.pi* z.re)|:=by
   have h0:0≤ Real.pi*|z.re|:=by positivity
   have h1: Real.pi*|z.re|≤ Real.pi/2:=by nlinarith [Real.pi_pos]
   have h2:= Real.mul_le_sin h0 h1
   have h3:2/ Real.pi*(Real.pi*|z.re|)=2*|z.re|:=by field_simp [Real.pi_ne_zero]
   rw [h3] at h2
   rcases le_or_gt 0 z.re with hz | hz
   · rw [abs_of_nonneg hz] at h2 ⊢
     exact h2.trans (le_abs_self _)
   · rw [abs_of_neg hz] at h2 ⊢
     rw [mul_neg Real.pi,Real.sin_neg] at h2
     rw [abs_of_nonpos (by linarith)]
     linarith
 have hsinh_im:2*|z.im|≤|cy (Real.pi* z.im)|:=by
   have hsinh_ge:∀ t:ℝ,0≤ t→ t≤ cy t:=fun t ht=>by
     rw [Real.sinh_eq]
     have h1:1+ t≤ bq t:=by linarith [Real.add_one_le_exp t]
     have h2: bq (- t)≤1- t/(1+ t):=by
       have hpos:0<1+ t:=by linarith
       have h3:1+ t≤ bq t:=h1
       rw [Real.exp_neg]
       have h4:(bq t)⁻¹≤(1+ t)⁻¹:=inv_anti₀ hpos h3
       have h5:(1+ t)⁻¹=1- t/(1+ t):=by field_simp [hpos.ne'];ring
       linarith
     have hexp2:1+ t+ t^2/2≤ bq t:=by
       have h:=Real.sum_le_exp_of_nonneg ht 3
       simp [Finset.sum_range_succ,Nat.factorial] at h
       linarith
     have hpos:0< bq t:= Real.exp_pos t
     rw [Real.exp_neg,le_div_iff₀ (by norm_num:(0:ℝ)<2)]
     have hmul:(bq t)⁻¹* bq t=1:=inv_mul_cancel₀ hpos.ne'
     have d6:(t*2)* bq t≤(bq t-(bq t)⁻¹)* bq t:=by
       rw [sub_mul,hmul]
       nlinarith [sq_nonneg t]
     exact le_of_mul_le_mul_right d6 hpos
   have hpi:2≤ Real.pi:= Real.two_le_pi
   rcases le_or_gt 0 z.im with hz | hz
   · rw [abs_of_nonneg hz]
     calc 2* z.im≤ Real.pi* z.im:=mul_le_mul_of_nonneg_right hpi hz
       _≤ cy (Real.pi* z.im):=hsinh_ge _ (by positivity)
       _≤|cy (Real.pi* z.im)|:=le_abs_self _
   · rw [abs_of_neg hz]
     have h1:2*(- z.im)≤ cy (Real.pi*(- z.im)):=by
       calc 2*(- z.im)≤ Real.pi*(- z.im):=mul_le_mul_of_nonneg_right hpi (neg_nonneg.mpr hz.le)
         _≤ cy (Real.pi*(- z.im)):=hsinh_ge _ (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hz.le))
     rw [mul_neg Real.pi,Real.sinh_neg] at h1
     rw [abs_of_nonpos (by linarith)]
     linarith
 have hsq_le:(2*‖z‖)^2≤‖d3 ((Real.pi:ℂ)* z)‖^2:=by
   rw [hsq,mul_pow,Complex.sq_norm,Complex.normSq_apply]
   have h1:(2*|z.re|)^2≤ Real.sin (Real.pi* z.re)^2:=by
     rw [← sq_abs (Real.sin _)];exact pow_le_pow_left₀ (by positivity) hsin_re 2
   have h2:(2*|z.im|)^2≤ cy (Real.pi* z.im)^2:=by
     rw [← sq_abs (cy _)];exact pow_le_pow_left₀ (by positivity) hsinh_im 2
   have hre_sq:|z.re|^2= z.re* z.re:=by rw [sq_abs,sq]
   have him_sq:|z.im|^2= z.im* z.im:=by rw [sq_abs,sq]
   nlinarith
 nlinarith [norm_nonneg z,norm_nonneg (d3 ((Real.pi:ℂ)* z))]
def gammaBound {N L:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ)
   (hA_sub:∀ j,A j⊆ al (L+1-ν j))
   {CG_top:ℝ} (hCG_top_pos:0<CG_top)
   (hCG_top:∀ σ:ℝ,1/4≤σ→σ≤(((∑ j: Fin N,ν j)+L+2:ℕ):ℝ)+((L+2:ℕ):ℝ)+2→𝒤 σ≤CG_top):
   ∀ {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
     {u:ℂ} (hu: u∈ Metric.sphere (0:ℂ) 1) (i j: Fin N) (hij: i≠ j) (l:ℕ) (hl: l∈ A j),
     ‖𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)‖ ≤
       (CG_top*4^ (L+2))*(𝒧 x)^(L+2):=by
 let Mν:ℕ:=(∑ j: Fin N,ν j)+ L+2
 let KG:ℕ:=L+2
 intro x hx u hu i j hij l hl
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hlog1:1 < 𝒧 x:=by
   have:64*((N:ℝ)+1) < 𝒧 x:=(Real.lt_log_iff_exp_lt (by linarith:0< x)).mpr hx
   linarith [𝒨 (α:=ℝ) N]
 have be:‖u‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hu
 let w:ℂ:=(ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l
 have hw_eq: w=(((ν i:ℤ)-((ν j:ℤ)+(l:ℤ)):ℤ):ℂ)/2 +
     (aa x u i- aa x u j):=by
   unfold w ah;push_cast;ring
 have hνl:ν j+ l≤ L:=by have:=bl.mp (hA_sub j hl);omega
 have hνi_le:(ν i:ℝ)≤ Mν:=by
   have:ν i≤∑ r: Fin N,ν r:=𝓈 (f:=fun r: Fin N=>ν r) (fun _ _=>Nat.zero_le _) (aY i)
   exact_mod_cast (show ν i≤ Mν by dsimp [Mν];omega)
 have eD:‖aa x u i- aa x u j‖ < 1/32:=
   bG hx be.le i j
 have hδ_ge:(𝒧 x)⁻¹≤‖aa x u i- aa x u j‖ :=
   bF hx1 be hij
 have hfac_ge:∀ r< KG,(4*𝒧 x)⁻¹≤‖w+(r:ℂ)‖:=fun r _=>by
   let q:ℤ:=(ν i:ℤ)-((ν j:ℤ)+(l:ℤ))+2*(r:ℤ)
   have hwr: w+(r:ℂ)=(q:ℂ)/2+(aa x u i- aa x u j):=by
     rw [hw_eq];dsimp [q];push_cast;ring
   rw [hwr]
   by_cases hq0: q=0
   · rw [hq0];simp only [Int.cast_zero,zero_div,zero_add]
     calc (4*𝒧 x)⁻¹≤(𝒧 x)⁻¹:=inv_anti₀ (by linarith) (by linarith)
       _≤‖aa x u i- aa x u j‖:=hδ_ge
   · have hq1:(1:ℝ)/2≤|(q:ℝ)/2|:=by
       have:(1:ℤ)≤|q|:= Int.one_le_abs hq0
       have h1:(1:ℝ)≤|(q:ℝ)|:=by exact_mod_cast this
       rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
       linarith
     have hre_ge:1/4≤|((q:ℂ)/2+(aa x u i- aa x u j)).re|:=by
       have hre':((q:ℂ)/2+(aa x u i- aa x u j)).re=
           (q:ℝ)/2+(aa x u i- aa x u j).re:=by simp
       rw [hre']
       have hδre:|(aa x u i- aa x u j).re| < 1/32:=
         lt_of_le_of_lt (d2 _) eD
       have htri:=abs_add_le ((q:ℝ)/2+(aa x u i- aa x u j).re)
         (-(aa x u i- aa x u j).re)
       simp only [add_neg_cancel_right,abs_neg] at htri
       linarith
     calc (4*𝒧 x)⁻¹≤(1/4:ℝ):=by
           rw [inv_le_comm₀ (by positivity) (by norm_num)];linarith
       _≤|((q:ℂ)/2+(aa x u i- aa x u j)).re|:=hre_ge
       _≤‖(q:ℂ)/2+(aa x u i- aa x u j)‖:=d2 _
 have hrec:=c0 w KG fun r hr=>by
   intro h0
   have h1:=hfac_ge r hr
   rw [h0,norm_zero] at h1
   have:(0:ℝ)<(4*𝒧 x)⁻¹:=by positivity
   linarith
 have hprod_ge:((4*𝒧 x)⁻¹)^KG≤‖∏ r∈ al KG,(w+(r:ℂ))‖:=by
   rw [norm_prod]
   calc ((4*𝒧 x)⁻¹)^KG=∏ _r∈ al KG,(4*𝒧 x)⁻¹:=by simp
     _≤∏ r∈ al KG,‖w+(r:ℂ)‖:=𝒭 (fun _ _=>by positivity) fun r hr=>hfac_ge r (bl.mp hr)
 have hre_top:1/4≤(w+(KG:ℂ)).re ∧ (w+(KG:ℂ)).re≤ Mν+ KG+2:=by
   have hre':(w+(KG:ℂ)).re=
       ((ν i:ℝ)-((ν j:ℝ)+(l:ℝ)))/2+((aa x u i).re-(aa x u j).re)+(KG:ℝ):=by
     rw [hw_eq];simp
   have hδre:|(aa x u i).re-(aa x u j).re| < 1/32:=by
     simpa only [Complex.sub_re] using lt_of_le_of_lt (d2 _) eD
   have hνl':(ν j:ℝ)+(l:ℝ)≤(L:ℝ):=by exact_mod_cast hνl
   rw [hre']
   constructor
   · dsimp [KG];rw [Nat.cast_add,Nat.cast_ofNat]
     linarith [(abs_lt.mp hδre).1,𝒨 (α:=ℝ) (ν i)]
   · linarith [(abs_lt.mp hδre).2,𝒨 (α:=ℝ) (ν j),𝒨 (α:=ℝ) l]
 have hnum:‖𝒝 (w+(KG:ℂ))‖≤ CG_top:=
   (bN (by linarith)).trans (hCG_top _ hre_top.1 hre_top.2)
 have hprod_pos:0 < ‖∏ r∈ al KG,(w+(r:ℂ))‖ :=
   lt_of_lt_of_le (by positivity) hprod_ge
 have hnorm_eq:‖𝒝 w‖=‖𝒝 (w+(KG:ℂ))‖/‖∏ r∈ al KG,(w+(r:ℂ))‖:=by
   rw [eq_div_iff hprod_pos.ne',← norm_mul,hrec]
 rw [hnorm_eq]
 calc ‖𝒝 (w+(KG:ℂ))‖/‖∏ r∈ al KG,(w+(r:ℂ))‖
     ≤ CG_top/((4*𝒧 x)⁻¹)^KG:=
       div_le_div₀ hCG_top_pos.le hnum (by positivity) hprod_ge
   _=(CG_top*4^ KG)*(𝒧 x)^KG:=by
       rw [inv_pow,div_inv_eq_mul,mul_pow];ring
def pairBound {N L:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ)
   (hA_sub:∀ j,A j⊆ al (L+1-ν j)):
   ∀ {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
     {u:ℂ} (hu: u∈ Metric.sphere (0:ℂ) 1) (i j: Fin N) (hij: i≠ j)
     (l₁:ℕ) (hl₁: l₁∈ A i) (l₂:ℕ) (hl₂: l₂∈ A j),
     ‖ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁)‖ ≤
       (((L:ℝ)+2)*bq (Real.pi*(1/32))*2)*𝒧 x:=by
 let Bpw:ℝ:=(L:ℝ)+2
 let Cpw:ℝ:=Bpw* bq (Real.pi*(1/32))*2
 intro x hx u hu i j hij l₁ hl₁ l₂ hl₂
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hlog1:1 < 𝒧 x:=by
   have:64*((N:ℝ)+1) < 𝒧 x:=(Real.lt_log_iff_exp_lt (by linarith:0< x)).mpr hx
   linarith [𝒨 (α:=ℝ) N]
 have be:‖u‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hu
 let w:ℂ:=ah ν (aa x u) j l₂- ah ν (aa x u) i l₁
 let q:ℤ:=((ν i:ℤ)+(l₁:ℤ))-((ν j:ℤ)+(l₂:ℤ))
 let ζ:ℂ:=aa x u i- aa x u j
 have hw_eq: w=(q:ℂ)/2+ζ:=by unfold w ah;dsimp [q,ζ];push_cast;ring
 have hζ_lt:‖ζ‖ < 1/32:=bG hx be.le i j
 have hζ_ge:(𝒧 x)⁻¹≤‖ζ‖:=bF hx1 be hij
 have h1:ν i+ l₁≤ L:=by have:=bl.mp (hA_sub i hl₁);omega
 have h2:ν j+ l₂≤ L:=by have:=bl.mp (hA_sub j hl₂);omega
 have hw_norm:‖w‖≤ Bpw:=by
   rw [hw_eq]
   have hq_le:|(q:ℝ)|≤(L:ℝ):=by
     dsimp [q];push_cast;rw [abs_le]
     have h1':(ν i:ℝ)+(l₁:ℝ)≤(L:ℝ):=by exact_mod_cast h1
     have h2':(ν j:ℝ)+(l₂:ℝ)≤(L:ℝ):=by exact_mod_cast h2
     constructor <;> linarith [𝒨 (α:=ℝ) (ν i),𝒨 (α:=ℝ) l₁,𝒨 (α:=ℝ) (ν j),𝒨 (α:=ℝ) l₂]
   calc ‖(q:ℂ)/2+ζ‖≤‖(q:ℂ)/2‖+‖ζ‖:=norm_add_le _ _
     _=|(q:ℝ)|/2+‖ζ‖:=by rw [norm_div,Complex.norm_intCast,Complex.norm_ofNat]
     _≤ Bpw:=by dsimp [Bpw];linarith
 have hsin_le:‖d3 ((Real.pi:ℂ)* w)‖≤ bq (Real.pi*(1/32)):=by
   have hsq:=cr ((Real.pi:ℂ)* w)
   have him:((Real.pi:ℂ)* w).im= Real.pi*ζ.im:=by rw [hw_eq];simp
   have hζim:|ζ.im|≤1/32:=(Complex.abs_im_le_norm ζ).trans hζ_lt.le
   have hsinh_le:|cy (Real.pi*ζ.im)|≤ cy (Real.pi*(1/32)):=by
     have habs:|Real.pi*ζ.im|≤ Real.pi*(1/32):=by
       rw [abs_mul,abs_of_pos Real.pi_pos];exact mul_le_mul_of_nonneg_left hζim Real.pi_pos.le
     rcases le_or_gt 0 (Real.pi*ζ.im) with h0 | h0
     · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0)]
       exact Real.sinh_le_sinh.mpr (by rwa [abs_of_nonneg h0] at habs)
     · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr h0.le),← Real.sinh_neg]
       exact Real.sinh_le_sinh.mpr (by rw [abs_of_neg h0] at habs;linarith)
   have hsq_le:‖d3 ((Real.pi:ℂ)* w)‖^2≤ bq (Real.pi*(1/32))^2:=by
     rw [hsq,him]
     have hsin1:= Real.sin_sq_le_one (((Real.pi:ℂ)* w).re)
     have hsh_sq: cy (Real.pi*ζ.im)^2≤ cy (Real.pi*(1/32))^2:=by
       rw [← sq_abs (cy (Real.pi*ζ.im))]
       exact pow_le_pow_left₀ (abs_nonneg _) hsinh_le 2
     have hch:1+ cy (Real.pi*(1/32))^2= Real.cosh (Real.pi*(1/32))^2:=by
       linarith [Real.cosh_sq (Real.pi*(1/32))]
     have hch_le: Real.cosh (Real.pi*(1/32))≤ bq (Real.pi*(1/32)):=by
       rw [Real.cosh_eq]
       have: bq (-(Real.pi*(1/32)))≤ bq (Real.pi*(1/32)):=
         Real.exp_le_exp.mpr (by linarith [Real.pi_pos])
       linarith
     have hch_sq: Real.cosh (Real.pi*(1/32))^2≤ bq (Real.pi*(1/32))^2:=
       pow_le_pow_left₀ (Real.cosh_pos _).le hch_le 2
     linarith
   exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq_le
 have hcos_ge:(2*𝒧 x)⁻¹≤‖dt ((Real.pi:ℂ)* w)‖:=by
   rcases Int.even_or_odd q with ⟨k,hq_eq⟩ | ⟨k,hq_eq⟩
   · have hre_w: w.re=(k:ℝ)+ζ.re:=by rw [hw_eq,hq_eq];simp
     have hζre:|ζ.re| < 1/32:=lt_of_le_of_lt (d2 _) hζ_lt
     have c5:∀ r:ℤ,(1/4:ℝ)≤|w.re-((r:ℝ)+1/2)|:=fun r=>by
       rw [hre_w]
       have hEq:(k:ℝ)+ζ.re-((r:ℝ)+1/2)=(((k- r:ℤ):ℝ)-1/2)+ζ.re:=by
         push_cast;ring
       rw [hEq]
       have htri:=abs_add_le ((((k- r:ℤ):ℝ)-1/2)+ζ.re) (-ζ.re)
       simp only [add_neg_cancel_right,abs_neg] at htri
       have hhalf:(1/2:ℝ)≤|((k- r:ℤ):ℝ)-1/2|:=by
         rcases le_or_gt (1:ℤ) (k- r) with hm | hm
         · have hm':(1:ℝ)≤((k- r:ℤ):ℝ):=by exact_mod_cast hm
           rw [abs_of_nonneg (by linarith)];linarith
         · have hm':((k- r:ℤ):ℝ)≤0:=by exact_mod_cast 𝓁 hm
           rw [abs_of_nonpos (by linarith)];linarith
       linarith
     have hcos_re:=aS (by norm_num:(0:ℝ)<1/4) le_rfl c5
     have hsq:=cq ((Real.pi:ℂ)* w)
     have hre_pi:((Real.pi:ℂ)* w).re= Real.pi* w.re:=by simp
     rw [hre_pi] at hsq
     have hge_half:(1/2:ℝ)≤‖dt ((Real.pi:ℂ)* w)‖:=by
       have:(1/2:ℝ)^2≤ Real.cos (Real.pi* w.re)^2:=by
         rw [← sq_abs (Real.cos _)]
         exact pow_le_pow_left₀ (by norm_num) (by linarith:(1/2:ℝ)≤|Real.cos (Real.pi* w.re)|) 2
       nlinarith only [this,hsq,sq_nonneg (cy ((Real.pi:ℂ)* w).im),norm_nonneg (dt ((Real.pi:ℂ)* w))]
     calc (2*𝒧 x)⁻¹≤(1/2:ℝ):=by
           rw [inv_le_comm₀ (by positivity) (by norm_num)];linarith
       _≤‖dt ((Real.pi:ℂ)* w)‖:=hge_half
   · have harg:(Real.pi:ℂ)* w=((Real.pi:ℂ)*ζ+(Real.pi:ℂ)/2)+(k:ℂ)*(Real.pi:ℂ):=by
       rw [hw_eq,hq_eq];push_cast;ring
     have hkpi:(k:ℂ)*(Real.pi:ℂ)=(((k:ℝ)* Real.pi:ℝ):ℂ):=by push_cast;rfl
     rw [harg,Complex.cos_add,hkpi,← Complex.ofReal_cos,← Complex.ofReal_sin,
       Real.sin_int_mul_pi,Complex.ofReal_zero,mul_zero,sub_zero,Complex.cos_add_pi_div_two,
       norm_mul,norm_neg,𝓀,Real.norm_eq_abs,Real.abs_cos_int_mul_pi,mul_one]
     have hζre:|ζ.re|≤1/2:=((d2 _).trans hζ_lt.le).trans (by norm_num)
     calc (2*𝒧 x)⁻¹≤2*(𝒧 x)⁻¹:=by
           rw [mul_inv,inv_eq_one_div];linarith only [inv_pos.mpr (by linarith:0 < 𝒧 x)]
       _≤2*‖ζ‖:=by gcongr
       _≤‖d3 ((Real.pi:ℂ)*ζ)‖:=norm_sin_pi_ge hζre
 unfold ab
 rw [𝓊,norm_mul,norm_neg,norm_div]
 calc ‖w‖*(‖d3 ((Real.pi:ℂ)* w)‖/‖dt ((Real.pi:ℂ)* w)‖)
     ≤ Bpw*(bq (Real.pi*(1/32))/(2*𝒧 x)⁻¹):=by
       gcongr
   _= Cpw*𝒧 x:=by
       dsimp [Cpw];rw [div_inv_eq_mul];ring
def diagonalBound {N L:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ)
   (hA_sub:∀ j,A j⊆ al (L+1-ν j))
   {CG_one:ℝ} (hCG_one:∀ σ:ℝ,1/4≤σ→σ≤(L:ℝ)+2→𝒤 σ≤CG_one)
   {x:ℝ} (hx:bq (64*((N:ℝ)+1))<x) (u:ℂ) (hu:u∈Metric.sphere (0:ℂ) 1):
   ‖∏ j: Fin N,∏ l∈ A j,(x:ℂ)^ah ν (aa x u) j l*𝒝 (1/2- ah ν (aa x u) j l)‖ ≤
     ((bq (N:ℝ)*CG_one)^af A)* x^(-(ay ν A:ℝ)/2):=by
 let C1:ℝ:=(bq (N:ℝ)* CG_one)^af A
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hx0:0< x:=by linarith
 have a7:0 < 𝒧 x:= Real.log_pos hx1
 have be:‖u‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hu
 rw [norm_prod]
 have hper:∀ (j: Fin N) (l:ℕ),l∈ A j→
     ‖(x:ℂ)^ah ν (aa x u) j l*𝒝 (1/2- ah ν (aa x u) j l)‖ ≤
     (bq (N:ℝ)* CG_one)* x^(-((ν j+ l:ℕ):ℝ)/2):=fun j l hl=>by
   rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
   have hre_p:(ah ν (aa x u) j l).re= -((ν j+ l:ℕ):ℝ)/2-(aa x u j).re:=by
     unfold ah;push_cast;simp
   have a5:(aa x u j).re= u.re/𝒧 x*(j:ℝ):=by
     unfold aa ac
     have:(u/(𝒧 x:ℂ))*(((j:ℕ):ℝ):ℂ)= u*(((j:ℝ)/𝒧 x:ℝ):ℂ):=by
       push_cast;ring
     rw [this,Complex.mul_re,𝒿,𝓌,mul_zero,sub_zero]
     ring
   have hx_pow: x^(ah ν (aa x u) j l).re≤ bq (N:ℝ)* x^(-((ν j+ l:ℕ):ℝ)/2):=by
     rw [hre_p,sub_eq_add_neg,Real.rpow_add hx0,mul_comm]
     refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
     rw [Real.rpow_def_of_pos hx0,Real.exp_le_exp,a5]
     have hcan:𝒧 x*-(u.re/𝒧 x*(j:ℝ))= - u.re*(j:ℝ):=by
       field_simp [a7.ne']
     rw [hcan]
     have hure:|u.re|≤1:=(d2 u).trans be.le
     have hjN:(j:ℝ)≤(N:ℝ):=by exact_mod_cast j.isLt.le
     linarith only [hjN,mul_le_mul_of_nonneg_right (abs_le.mp hure).1 (𝒨 (α:=ℝ) (j:ℕ))]
   have hG_le:‖𝒝 (1/2- ah ν (aa x u) j l)‖≤ CG_one:=by
     have hre_g:(1/2- ah ν (aa x u) j l).re=
         ((ν j+ l:ℕ):ℝ)/2+1/2+(aa x u j).re:=by
       rw [Complex.sub_re,hre_p];simp;ring
     have eD:|(aa x u j).re| < 1/32:=
       lt_of_le_of_lt (d2 _) (aZ hx (by linarith) j)
     have hνl:((ν j+ l:ℕ):ℝ)≤(L:ℝ):=by
       exact_mod_cast (show ν j+ l≤ L by have:=bl.mp (hA_sub j hl);omega)
     exact (bN (by rw [hre_g];linarith [(abs_lt.mp eD).1,𝒨 (α:=ℝ) (ν j+ l)])).trans
       (hCG_one _ (by rw [hre_g];linarith [(abs_lt.mp eD).1,𝒨 (α:=ℝ) (ν j+ l)])
         (by rw [hre_g];linarith [(abs_lt.mp eD).2]))
   calc x^(ah ν (aa x u) j l).re*‖𝒝 (1/2- ah ν (aa x u) j l)‖
       ≤ (bq (N:ℝ)* x^(-((ν j+ l:ℕ):ℝ)/2))* CG_one:=
         mul_le_mul hx_pow hG_le (norm_nonneg _) (by positivity)
     _=(bq (N:ℝ)* CG_one)* x^(-((ν j+ l:ℕ):ℝ)/2):=by ring
 calc (∏ j: Fin N,‖∏ l∈ A j,(x:ℂ)^ah ν (aa x u) j l*𝒝 (1/2- ah ν (aa x u) j l)‖)
     ≤ ∏ j: Fin N,∏ l∈ A j,((bq (N:ℝ)* CG_one)* x^(-((ν j+ l:ℕ):ℝ)/2)):=by
       refine 𝒭 (fun _ _=>norm_nonneg _) fun j _=>?_
       rw [norm_prod]
       exact 𝒭 (fun _ _=>norm_nonneg _) fun l hl=>hper j l hl
   _=(∏ j: Fin N,(bq (N:ℝ)* CG_one)^(A j).card) *
       (∏ j: Fin N,∏ l∈ A j,x^(-((ν j+ l:ℕ):ℝ)/2)):=by
       rw [𝒡 rfl fun j _=>by rw [bP,ef],bP]
   _= C1* x^(-(ay ν A:ℝ)/2):=by
       congr 1
       · simp [C1,af,𝓋]
       · simp_rw [← Real.rpow_sum_of_pos hx0]
         congr 1
         unfold ay
         push_cast
         simp_rw [neg_div,Finset.sum_div,Finset.sum_neg_distrib]
def eK {N L:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ)
   (hA_sub:∀ j,A j⊆ al (L+1-ν j)):
   ∃ (C:ℝ) (M:ℕ),0< C ∧ ∀ {x:ℝ},bq (64*((N:ℝ)+1))< x→
     ∀ u∈ Metric.sphere (0:ℂ) 1,
       ‖ap ν x (aa x u) A‖≤ C* x^(-(ay ν A:ℝ)/2)*(𝒧 x)^M:=by
 classical
 let Mν:ℕ:=(∑ j: Fin N,ν j)+ L+2
 let KG:ℕ:=L+2
 have hG_Icc:∀ M:ℝ,1≤ M→∃ C>0,∀ σ:ℝ,1/4≤σ→σ≤ M→𝒤 σ≤ C:=fun M hM=>by
   refine ⟨4*(𝒤 1+𝒤 (M+1)),?_,fun σ hσ1 hσ2=>?_⟩
   · have h1:= Real.Gamma_pos_of_pos (by norm_num:(0:ℝ)<1)
     have h2:= Real.Gamma_pos_of_pos (by linarith:(0:ℝ)< M+1)
     positivity
   · have hσpos:0<σ:=by linarith
     have hrec:𝒤 (σ+1)=σ*𝒤 σ:=Real.Gamma_add_one hσpos.ne'
     have hle:=cI (by linarith:1≤σ+1) (by linarith:σ+1≤ M+1)
     nlinarith [Real.Gamma_pos_of_pos hσpos]
 obtain ⟨CG_top,hCG_top_pos,hCG_top⟩:=hG_Icc ((Mν:ℝ)+(KG:ℝ)+2)
   (by linarith [𝒨 (α:=ℝ) Mν,𝒨 (α:=ℝ) KG])
 obtain ⟨CG_one,hCG_one_pos,hCG_one⟩:=hG_Icc ((L:ℝ)+2)
   (by linarith [𝒨 (α:=ℝ) L])
 have hG_cross_bd:∀ {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
     {u:ℂ} (hu: u∈ Metric.sphere (0:ℂ) 1) (i j: Fin N) (hij: i≠ j) (l:ℕ) (hl: l∈ A j),
     ‖𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)‖ ≤
       (CG_top*4^ KG)*(𝒧 x)^KG:=gammaBound ν A hA_sub hCG_top_pos hCG_top
 let Bpw:ℝ:=(L:ℝ)+2
 let Cpw:ℝ:=Bpw* bq (Real.pi*(1/32))*2
 have hpw_cross_bd:∀ {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
     {u:ℂ} (hu: u∈ Metric.sphere (0:ℂ) 1) (i j: Fin N) (hij: i≠ j)
     (l₁:ℕ) (hl₁: l₁∈ A i) (l₂:ℕ) (hl₂: l₂∈ A j),
     ‖ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁)‖ ≤
       Cpw*𝒧 x:=pairBound ν A hA_sub
 let M1:ℕ:=∑ i: Fin N,∑ j∈ am.erase i,(A j).card* KG
 let M2:ℕ:=∑ i: Fin N,∑ j∈ am.filter (fun j: Fin N=>i< j),(A i).card*(A j).card
 let C1:ℝ:=(bq (N:ℝ)* CG_one)^af A
 let C2:ℝ:=max ‖br A‖ 1
 let C3:ℝ:=∏ i: Fin N,∏ j∈ am.erase i,(CG_top*4^ KG)^(A j).card
 let C4:ℝ:=∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),Cpw^((A i).card*(A j).card)
 refine ⟨C1* C2* C3* C4,M1+ M2,by positivity,fun {x} hx u hu=>?_⟩
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have a7:0 < 𝒧 x:= Real.log_pos hx1
 unfold ap
 rw [norm_mul,norm_mul,norm_mul]
 have hB1:‖∏ j: Fin N,∏ l∈ A j,(x:ℂ)^ah ν (aa x u) j l*𝒝 (1/2- ah ν (aa x u) j l)‖ ≤
     C1* x^(-(ay ν A:ℝ)/2):=diagonalBound ν A hA_sub hCG_one hx u hu
 have hB2:‖br A‖≤ C2:=le_max_left _ _
 have hB3:‖∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ A j,𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)‖ ≤
     C3*(𝒧 x)^M1:=by
   rw [norm_prod]
   calc (∏ i: Fin N,‖∏ j∈ am.erase i,∏ l∈ A j,𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)‖)
       ≤ ∏ i: Fin N,∏ j∈ am.erase i,((CG_top*4^ KG)^(A j).card*((𝒧 x)^KG)^(A j).card):=by
         refine 𝒭 (fun _ _=>norm_nonneg _) fun i _=>?_
         rw [norm_prod]
         refine 𝒭 (fun _ _=>norm_nonneg _) fun j hj=>?_
         rw [norm_prod]
         have hij: i≠ j:=(𝒽 hj).symm
         calc (∏ l∈ A j,‖𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)‖)
             ≤ ∏ _l∈ A j,((CG_top*4^ KG)*(𝒧 x)^KG):=𝒭 (fun _ _=>norm_nonneg _) fun l hl=>hG_cross_bd hx hu i j hij l hl
           _=(CG_top*4^ KG)^(A j).card*((𝒧 x)^KG)^(A j).card:=by
               rw [bP,ef,ef]
     _= C3*(𝒧 x)^M1:=by
         rw [𝒡 rfl fun i _=>bP,bP]
         congr 1
         simp_rw [← pow_mul,mul_comm KG,𝓋];rfl
 have hB4:‖∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
       ∏ l₁∈ A i,∏ l₂∈ A j,ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁)‖ ≤
     C4*(𝒧 x)^M2:=by
   rw [norm_prod]
   calc (∏ i: Fin N,‖∏ j∈ am.filter (fun j: Fin N=>i< j),
           ∏ l₁∈ A i,∏ l₂∈ A j,ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁)‖)
       ≤ ∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
           (Cpw^((A i).card*(A j).card)*(𝒧 x)^((A i).card*(A j).card)):=by
         refine 𝒭 (fun _ _=>norm_nonneg _) fun i _=>?_
         rw [norm_prod]
         refine 𝒭 (fun _ _=>norm_nonneg _) fun j hj=>?_
         have hij: i≠ j:=ne_of_lt (𝒠.mp hj).2
         rw [norm_prod]
         calc (∏ l₁∈ A i,‖∏ l₂∈ A j,ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁)‖)
             ≤ ∏ _l₁∈ A i,∏ _l₂∈ A j,(Cpw*𝒧 x):=by
               refine 𝒭 (fun _ _=>norm_nonneg _) fun l₁ hl₁=>?_
               rw [norm_prod]
               exact 𝒭 (fun _ _=>norm_nonneg _) fun l₂ hl₂=>
                 hpw_cross_bd hx hu i j hij l₁ hl₁ l₂ hl₂
           _= Cpw^((A i).card*(A j).card)*(𝒧 x)^((A i).card*(A j).card):=by
               simp only [ef,← pow_mul,mul_pow,mul_comm (A j).card]
     _= C4*(𝒧 x)^M2:=by
         rw [𝒡 rfl fun i _=>bP,bP]
         congr 1
         simp_rw [𝓋];rfl
 calc ‖∏ j,∏ l∈ A j,_‖*‖br A‖*‖∏ i,∏ j∈ am.erase i,_‖ *
       ‖∏ i,∏ j∈ am.filter (fun j=>i< j),_‖
     ≤ (C1* x^(-(ay ν A:ℝ)/2))* C2*(C3*(𝒧 x)^M1)*(C4*(𝒧 x)^M2):=by
       gcongr
   _= C1* C2* C3* C4* x^(-(ay ν A:ℝ)/2)*(𝒧 x)^(M1+ M2):=by
       rw [pow_add];ring
end OMA.bV
namespace OMA.bZ
open OMA.S_arxiv_2611_22414 OMA.aC
open OMA.bc
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology
lemma pinWeight_empty {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ):
   ap ν x δ (fun _=>∅)=1:=by
 simp [ap,br]
noncomputable def ak {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ)
   (A: Fin N→ Finset ℕ) (m:ℕ) (z: Fin m→ℂ):ℂ:=
 (∏ a: Fin m,(x:ℂ)^(z a)*𝒝 (1/2- z a) *
     ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z a)) *
 (∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),
     ab (z a- z b))
noncomputable def ar {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ)
   (A: Fin N→ Finset ℕ) (m:ℕ) (σ: Fin m→ℝ):ℂ:=
 ((2*(Real.pi:ℂ))⁻¹^ m) *
   ∫ v: Fin m→ℝ,ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)
def mixedInt_zero {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ)
   (A: Fin N→ Finset ℕ) (σ: Fin 0→ℝ):
   ar ν x δ A 0 σ=1:=by
 unfold ar ak
 simp only [pow_zero,one_mul,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
 rw [MeasureTheory.volume_pi]
 have h1:= MeasureTheory.integral_fintype_prod_eq_pow (ι:=Fin 0) (μ:=(volume: Measure ℝ))
   (fun _:ℝ=>(1:ℂ))
 simpa using h1
def pinWeight_addOne {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ)
   (A: Fin N→ Finset ℕ) (k:ℕ) (j₀: Fin N)
   (hν:ν j₀≤ k) (hlt:∀ l∈ A j₀,ν j₀+ l< k):
   ap ν x δ (ax ν k A j₀)=
     ap ν x δ A *
       ((x:ℂ)^(ah ν δ j₀ (k-ν j₀))*𝒝 (1/2- ah ν δ j₀ (k-ν j₀)) *
         aG (A j₀) (k-ν j₀) *
         ∏ i∈ am.erase j₀,
           ai (A i) ((ν i:ℂ)/2+δ i+ ah ν δ j₀ (k-ν j₀))):=by
 classical
 let l₀:=k-ν j₀
 have hl₀_gt:∀ l∈ A j₀,l< l₀:=fun l hl=>by have:=hlt l hl;omega
 have dy: l₀∉ A j₀:=fun h=>lt_irrefl l₀ (hl₀_gt l₀ h)
 have hF1:(∏ j: Fin N,∏ l∈ ax ν k A j₀ j,
       (x:ℂ)^(ah ν δ j l)*𝒝 (1/2- ah ν δ j l))=
     (∏ j: Fin N,∏ l∈ A j,
       (x:ℂ)^(ah ν δ j l)*𝒝 (1/2- ah ν δ j l)) *
     ((x:ℂ)^(ah ν δ j₀ l₀)*𝒝 (1/2- ah ν δ j₀ l₀)):=by
   rw [← 𝒵 am _ (aY j₀)]
   rw [← 𝒵 am (fun j=>∏ l∈ A j,_) (aY j₀)]
   have hrest:(∏ j∈ am.erase j₀,∏ l∈ ax ν k A j₀ j,
         (x:ℂ)^(ah ν δ j l)*𝒝 (1/2- ah ν δ j l))=
       ∏ j∈ am.erase j₀,∏ l∈ A j,
         (x:ℂ)^(ah ν δ j l)*𝒝 (1/2- ah ν δ j l):=𝒡 rfl fun j hj=>by simp [ax,𝒽 hj]
   rw [hrest]
   simp only [ax,𝓅]
   rw [Finset.prod_insert dy]
   ring
 have hF2: br (ax ν k A j₀)= br A* aG (A j₀) l₀:=by
   unfold br
   rw [← 𝒵 am _ (aY j₀)]
   rw [← 𝒵 am (fun j=>∏ l∈ A j,_) (aY j₀)]
   have hrest:(∏ j∈ am.erase j₀,∏ l∈ ax ν k A j₀ j,
         aG ((ax ν k A j₀ j).filter (· < l)) l)=
       ∏ j∈ am.erase j₀,∏ l∈ A j,aG ((A j).filter (· < l)) l:=𝒡 rfl fun j hj=>by simp [ax,𝒽 hj]
   rw [hrest]
   simp only [ax,𝓅]
   rw [Finset.prod_insert dy]
   have hfilt0:(insert l₀ (A j₀)).filter (· < l₀)= A j₀:=by
     ext l;simp only [𝒠,Finset.mem_insert]
     constructor
     · rintro ⟨rfl | hl,hlt'⟩
       · omega
       · exact hl
     · intro hl;exact ⟨Or.inr hl,hl₀_gt l hl⟩
   have hfilt_old:(∏ l∈ A j₀,aG ((insert l₀ (A j₀)).filter (· < l)) l)=
       ∏ l∈ A j₀,aG ((A j₀).filter (· < l)) l:=by
     refine 𝒡 rfl fun l hl=>?_
     congr 1
     ext a;simp only [𝒠,Finset.mem_insert]
     have hll: l< l₀:=hl₀_gt l hl
     constructor
     · rintro ⟨rfl | ha,hlt'⟩
       · omega
       · exact ⟨ha,hlt'⟩
     · rintro ⟨ha,hlt'⟩;exact ⟨Or.inr ha,hlt'⟩
   rw [hfilt0,hfilt_old]
   ring
 have hF3:(∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ ax ν k A j₀ j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l))=
     (∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ A j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l)) *
     (∏ i∈ am.erase j₀,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)):=by
   rw [← 𝒵 am _ (aY j₀)]
   rw [← 𝒵 am
     (fun i=>∏ j∈ am.erase i,∏ l∈ A j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l)) (aY j₀)]
   have hj0_eq:(∏ j∈ am.erase j₀,∏ l∈ ax ν k A j₀ j,𝒝 ((ν j₀:ℂ)/2+δ j₀+ ah ν δ j l))=
       ∏ j∈ am.erase j₀,∏ l∈ A j,𝒝 ((ν j₀:ℂ)/2+δ j₀+ ah ν δ j l):=𝒡 rfl fun j hj=>by simp [ax,𝒽 hj]
   have hother:(∏ i∈ am.erase j₀,∏ j∈ am.erase i,∏ l∈ ax ν k A j₀ j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l))=
       (∏ i∈ am.erase j₀,∏ j∈ am.erase i,∏ l∈ A j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l)) *
       (∏ i∈ am.erase j₀,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)):=by
     rw [← bP]
     refine 𝒡 rfl fun i hi=>?_
     have hj0_mem: j₀∈ am.erase i:=
       eg.mpr ⟨(𝒽 hi).symm,aY _⟩
     rw [← 𝒵 _ _ hj0_mem]
     rw [← 𝒵 (am.erase i) (fun j=>∏ l∈ A j,_) hj0_mem]
     have hrest:(∏ j∈(am.erase i).erase j₀,∏ l∈ ax ν k A j₀ j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l))=
         ∏ j∈(am.erase i).erase j₀,∏ l∈ A j,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j l):=𝒡 rfl fun j hj=>by simp [ax,𝒽 hj]
     rw [hrest]
     simp only [ax,𝓅]
     rw [Finset.prod_insert dy]
     ring
   rw [hj0_eq,hother]
   ring
 have hF4:(∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
       ∏ l₁∈ ax ν k A j₀ i,∏ l₂∈ ax ν k A j₀ j,
         ab (ah ν δ j l₂- ah ν δ i l₁))=
     (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
       ∏ l₁∈ A i,∏ l₂∈ A j,ab (ah ν δ j l₂- ah ν δ i l₁)) *
     (∏ i∈ am.erase j₀,∏ l∈ A i,
       ab (((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)+(l:ℂ)/2)):=by
   have hsplit_pair:∀ i j: Fin N,i< j→
       (∏ l₁∈ ax ν k A j₀ i,∏ l₂∈ ax ν k A j₀ j,
         ab (ah ν δ j l₂- ah ν δ i l₁))=
       (∏ l₁∈ A i,∏ l₂∈ A j,ab (ah ν δ j l₂- ah ν δ i l₁)) *
       (if i= j₀ then ∏ l₂∈ A j,ab (((ν j:ℂ)/2+δ j+ ah ν δ j₀ l₀)+(l₂:ℂ)/2)
        else if j= j₀ then ∏ l₁∈ A i,ab (((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)+(l₁:ℂ)/2)
        else 1):=by
     intro i j hij
     by_cases hi: i= j₀
     · subst i
       have hne: j≠ j₀:=ne_of_gt hij
       simp only [↓reduceIte,ax,𝓅,𝓑 hne]
       rw [Finset.prod_insert dy,mul_comm]
       congr 1
       refine 𝒡 rfl fun l₂ _=>?_
       rw [← b5]
       congr 1;unfold ah;ring
     · by_cases hj: j= j₀
       · subst j
         simp only [hi,↓reduceIte,ax,𝓅,𝓑 hi]
         have h1:∀ l₁∈ A i,(∏ l₂∈ insert l₀ (A j₀),ab (ah ν δ j₀ l₂- ah ν δ i l₁))=
             (∏ l₂∈ A j₀,ab (ah ν δ j₀ l₂- ah ν δ i l₁)) *
             ab (ah ν δ j₀ l₀- ah ν δ i l₁):=fun l₁ _=>by
           rw [Finset.prod_insert dy,mul_comm]
         rw [𝒡 rfl h1,bP]
         congr 1
         refine 𝒡 rfl fun l₁ _=>?_
         congr 1;unfold ah;ring
       · simp [hi,hj,ax]
   have hrewrite:(∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
         ∏ l₁∈ ax ν k A j₀ i,∏ l₂∈ ax ν k A j₀ j,
           ab (ah ν δ j l₂- ah ν δ i l₁))=
       (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
         ∏ l₁∈ A i,∏ l₂∈ A j,ab (ah ν δ j l₂- ah ν δ i l₁)) *
       (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
         if i= j₀ then ∏ l₂∈ A j,ab (((ν j:ℂ)/2+δ j+ ah ν δ j₀ l₀)+(l₂:ℂ)/2)
         else if j= j₀ then ∏ l₁∈ A i,ab (((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)+(l₁:ℂ)/2)
         else 1):=by
     simp_rw [← bP]
     refine 𝒡 rfl fun i _=>𝒡 rfl fun j hj=>?_
     exact hsplit_pair i j (𝒠.mp hj).2
   rw [hrewrite]
   congr 1
   let g (i: Fin N):ℂ:=
     ∏ l∈ A i,ab (((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)+(l:ℂ)/2)
   have hsplit_er:(∏ i∈ am.erase j₀,g i)=
       (∏ j∈ am.filter (fun j: Fin N=>j₀< j),g j) *
       (∏ i∈ am.filter (fun i: Fin N=>i< j₀),g i):=by
     have c4: Disjoint (am.filter (fun j: Fin N=>j₀< j))
         (am.filter (fun i: Fin N=>i< j₀)):=by
       rw [𝓎];intro _ _ h1 h2;exact lt_asymm h1 h2
     rw [← Finset.prod_union c4]
     congr 1;ext i
     simp only [eg,aY,and_true,eX,𝒠,
       true_and]
     exact ⟨fun h=>(lt_or_gt_of_ne h).symm,fun h=>h.elim ne_of_gt ne_of_lt⟩
   rw [hsplit_er]
   rw [← 𝒵 am _ (aY j₀)]
   congr 1
   · refine 𝒡 rfl fun j _=>by simp [g]
   · have hinner:∀ i∈ am.erase j₀,
         (∏ j∈ am.filter (fun j: Fin N=>i< j),
           if i= j₀ then g j else if j= j₀ then g i else 1)=
         if i< j₀ then g i else 1:=by
       intro i hi
       have hne: i≠ j₀:=𝒽 hi
       simp only [hne,↓reduceIte]
       by_cases hlt':i< j₀
       · rw [if_pos hlt',Finset.prod_eq_single j₀]
         · simp
         · intro j _ hj;simp [hj]
         · intro hnot;exfalso;exact hnot (𝒠.mpr ⟨aY _,hlt'⟩)
       · rw [if_neg hlt']
         refine Finset.prod_eq_one fun j hj=>?_
         have hij: i< j:=(𝒠.mp hj).2
         have hne':j≠ j₀:=fun h=>hlt' (h ▸ hij)
         simp [hne']
     rw [𝒡 rfl hinner]
     rw [← Finset.prod_filter]
     congr 1;ext i
     simp only [𝒠,eg,aY,and_true,true_and]
     exact ⟨fun h=>h.2,fun h=>⟨ne_of_lt h,h⟩⟩
 unfold ap
 rw [hF1,hF2,hF3,hF4]
 have hP:(∏ i∈ am.erase j₀,
       ai (A i) ((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀))=
     (∏ i∈ am.erase j₀,𝒝 ((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)) *
     (∏ i∈ am.erase j₀,∏ l∈ A i,
       ab (((ν i:ℂ)/2+δ i+ ah ν δ j₀ l₀)+(l:ℂ)/2)):=by
   rw [← bP]
   rfl
 rw [hP]
 ring
def bC {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ)
   (A: Fin N→ Finset ℕ) (m:ℕ) (idx: Fin (m+1)) (z₀:ℂ) (aq: Fin m→ℂ):
   ak ν x δ A (m+1) (idx.insertNth z₀ aq)=
     ak ν x δ A m aq *
       ((x:ℂ)^z₀*𝒝 (1/2- z₀) *
         (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)) *
         (∏ a: Fin m,ab (z₀- aq a))):=by
 classical
 unfold ak
 let z: Fin (m+1)→ℂ:=idx.insertNth z₀ aq
 have h1:(∏ a: Fin (m+1),(x:ℂ)^(z a)*𝒝 (1/2- z a) *
       ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z a))=
     ((x:ℂ)^z₀*𝒝 (1/2- z₀) *
       ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)) *
     (∏ a: Fin m,(x:ℂ)^(aq a)*𝒝 (1/2- aq a) *
       ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ aq a)):=by
   rw [Fin.prod_univ_succAbove _ idx]
   simp [z]
 have h2:(∏ a: Fin (m+1),∏ b∈ am.filter (fun b: Fin (m+1)=>a< b),
       ab (z a- z b))=
     (∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),
       ab (aq a- aq b)) *
     (∏ a: Fin m,ab (z₀- aq a)):=by
   rw [Fin.prod_univ_succAbove _ idx]
   have hidx:(∏ b∈ am.filter (fun b: Fin (m+1)=>idx< b),ab (z idx- z b))=
       ∏ a∈ am.filter (fun a: Fin m=>idx< idx.succAbove a),
         ab (z₀- aq a):=by
     symm
     refine Finset.prod_bij (fun a _=>idx.succAbove a) ?_ ?_ ?_ ?_
     · intro a ha
       exact 𝒠.mpr ⟨aY _,(𝒠.mp ha).2⟩
     · intro a₁ _ a₂ _ heq;exact Fin.succAbove_right_injective heq
     · intro b hb
       have hlt: idx< b:=(𝒠.mp hb).2
       obtain ⟨a,rfl⟩:=Fin.exists_succAbove_eq (ne_of_gt hlt)
       exact ⟨a,𝒠.mpr ⟨aY _,hlt⟩,rfl⟩
     · intro a _;simp [z]
   have hother:(∏ a: Fin m,∏ b∈ am.filter (fun b: Fin (m+1)=>idx.succAbove a< b),
         ab (z (idx.succAbove a)- z b))=
       (∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),
         ab (aq a- aq b)) *
       (∏ a∈ am.filter (fun a: Fin m=>idx.succAbove a< idx),
         ab (z₀- aq a)):=by
     have hper:∀ a: Fin m,
         (∏ b∈ am.filter (fun b: Fin (m+1)=>idx.succAbove a< b),
           ab (z (idx.succAbove a)- z b))=
         (∏ b∈ am.filter (fun b: Fin m=>a< b),ab (aq a- aq b)) *
         (if idx.succAbove a< idx then ab (z₀- aq a) else 1):=by
       intro a
       by_cases hlt: idx.succAbove a< idx
       · rw [if_pos hlt]
         have hmem: idx∈ am.filter (fun b: Fin (m+1)=>idx.succAbove a< b):=
           𝒠.mpr ⟨aY _,hlt⟩
         rw [← 𝒵 _ _ hmem,mul_comm]
         congr 1
         · symm
           refine Finset.prod_bij (fun b' _=>idx.succAbove b') ?_ ?_ ?_ ?_
           · intro b' hb'
             exact eg.mpr ⟨Fin.succAbove_ne idx b',
               𝒠.mpr ⟨aY _,(Fin.succAbove_lt_succAbove_iff).mpr (𝒠.mp hb').2⟩⟩
           · intro b₁ _ b₂ _ heq;exact Fin.succAbove_right_injective heq
           · intro b hb
             rcases eg.mp hb with ⟨hne,hfb⟩
             obtain ⟨b',rfl⟩:=Fin.exists_succAbove_eq hne
             exact ⟨b',𝒠.mpr ⟨aY _,
               (Fin.succAbove_lt_succAbove_iff).mp (𝒠.mp hfb).2⟩,rfl⟩
           · intro b' _;simp [z]
         · simp only [z,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
           rw [← b5];congr 1;ring
       · rw [if_neg hlt,mul_one]
         symm
         refine Finset.prod_bij (fun b' _=>idx.succAbove b') ?_ ?_ ?_ ?_
         · intro b' hb'
           exact 𝒠.mpr ⟨aY _,
             (Fin.succAbove_lt_succAbove_iff).mpr (𝒠.mp hb').2⟩
         · intro b₁ _ b₂ _ heq;exact Fin.succAbove_right_injective heq
         · intro b hb
           have hlt':idx.succAbove a< b:=(𝒠.mp hb).2
           have hne: b≠ idx:=fun h=>hlt (h ▸ hlt')
           obtain ⟨b',rfl⟩:=Fin.exists_succAbove_eq hne
           exact ⟨b',𝒠.mpr ⟨aY _,
             (Fin.succAbove_lt_succAbove_iff).mp hlt'⟩,rfl⟩
         · intro b' _;simp [z]
     rw [𝒡 rfl fun a _=>hper a,bP,← Finset.prod_filter]
   have hcomb:(∏ a∈ am.filter (fun a: Fin m=>idx< idx.succAbove a),
         ab (z₀- aq a)) *
       (∏ a∈ am.filter (fun a: Fin m=>idx.succAbove a< idx),
         ab (z₀- aq a))=
       ∏ a: Fin m,ab (z₀- aq a):=by
     have c4: Disjoint (am.filter (fun a: Fin m=>idx< idx.succAbove a))
         (am.filter (fun a: Fin m=>idx.succAbove a< idx)):=by
       rw [𝓎];intro _ _ h1 h2;exact lt_asymm h1 h2
     rw [← Finset.prod_union c4]
     congr 1;ext a
     simp only [eX,𝒠,aY,true_and,iff_true]
     exact (lt_or_gt_of_ne (Fin.succAbove_ne idx a)).symm
   rw [hidx,hother]
   linear_combination (∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),
     ab (aq a- aq b))* hcomb
 rw [h1,h2]
 ring
def du {N:ℕ} (ν: Fin N→ℕ) (x:ℝ) (δ: Fin N→ℂ)
   (A: Fin N→ Finset ℕ) (k:ℕ) (j₀: Fin N) (hnot:(k-ν j₀)∉ A j₀)
   (m:ℕ) (aq: Fin m→ℂ):
   ak ν x δ A m aq *
       (∏ a: Fin m,ab (ah ν δ j₀ (k-ν j₀)- aq a))=
     ak ν x δ (ax ν k A j₀) m aq:=by
 classical
 unfold ak
 have h1:(∏ a: Fin m,(x:ℂ)^(aq a)*𝒝 (1/2- aq a) *
       ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ aq a)) *
     (∏ a: Fin m,ab (ah ν δ j₀ (k-ν j₀)- aq a))=
     ∏ a: Fin m,(x:ℂ)^(aq a)*𝒝 (1/2- aq a) *
       ∏ j: Fin N,ai (ax ν k A j₀ j) ((ν j:ℂ)/2+δ j+ aq a):=by
   rw [← bP]
   refine 𝒡 rfl fun a _=>?_
   rw [mul_assoc]
   congr 1
   rw [← 𝒵 am _ (aY j₀)]
   rw [← 𝒵 am
     (fun j=>ai (ax ν k A j₀ j) ((ν j:ℂ)/2+δ j+ aq a)) (aY j₀)]
   have hrest:(∏ j∈ am.erase j₀,
         ai (ax ν k A j₀ j) ((ν j:ℂ)/2+δ j+ aq a))=
       ∏ j∈ am.erase j₀,ai (A j) ((ν j:ℂ)/2+δ j+ aq a):=𝒡 rfl fun j hj=>by simp [ax,𝒽 hj]
   rw [hrest]
   have hj0: ai (ax ν k A j₀ j₀) ((ν j₀:ℂ)/2+δ j₀+ aq a)=
       ai (A j₀) ((ν j₀:ℂ)/2+δ j₀+ aq a) *
         ab (ah ν δ j₀ (k-ν j₀)- aq a):=by
     simp only [ax,𝓅,ai,
       OMA.ad.b0,Finset.prod_insert hnot]
     have hpw: OMA.ad.ab
         (((ν j₀:ℂ)/2+δ j₀+ aq a)+((k-ν j₀:ℕ):ℂ)/2)=
         ab (ah ν δ j₀ (k-ν j₀)- aq a):=by
       change ab (((ν j₀:ℂ)/2+δ j₀+ aq a)+((k-ν j₀:ℕ):ℂ)/2)=_
       rw [← b5]
       congr 1;unfold ah;ring
     rw [hpw];ring
   rw [hj0];ring
 calc (∏ a: Fin m,(x:ℂ)^(aq a)*𝒝 (1/2- aq a) *
         ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ aq a)) *
       (∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),
         ab (aq a- aq b)) *
       (∏ a: Fin m,ab (ah ν δ j₀ (k-ν j₀)- aq a))
     = ((∏ a: Fin m,(x:ℂ)^(aq a)*𝒝 (1/2- aq a) *
           ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ aq a)) *
         (∏ a: Fin m,ab (ah ν δ j₀ (k-ν j₀)- aq a))) *
       (∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),
         ab (aq a- aq b)):=by ring
   _=_:=by rw [h1]
def c6 {z:ℂ} {B η:ℝ} (hB:0≤ B) (hη:0<η) (hη1:η≤1/4)
   (hre:|z.re|≤ B) (c5:∀ r:ℤ,η≤|z.re-((r:ℝ)+1/2)|):
   ‖ab z‖≤(2*η)⁻¹*(B+1)*(1+|z.im|):=by
 have hcos:=aS hη hη1 c5
 have htan:=bz (by positivity:0<2*η) (by linarith) hcos
 have hz:‖z‖≤(B+1)*(1+|z.im|):=by
   have h1:= Complex.norm_le_abs_re_add_abs_im z
   nlinarith [abs_nonneg z.im]
 unfold ab
 rw [norm_mul,norm_neg]
 calc ‖z‖*‖eh ((Real.pi:ℂ)* z)‖
     ≤ ((B+1)*(1+|z.im|))*(2*η)⁻¹:=
       mul_le_mul hz htan (norm_nonneg _) (by positivity)
   _=(2*η)⁻¹*(B+1)*(1+|z.im|):=by ring
def di {z:ℂ} {B:ℝ} (hB:0≤ B) (hre:|z.re|≤ B)
   (him:1≤|z.im|):
   ‖ab z‖≤2*(B+1)*(1+|z.im|):=by
 have htan:=ci him
 have hz:‖z‖≤(B+1)*(1+|z.im|):=by
   have h1:= Complex.norm_le_abs_re_add_abs_im z
   nlinarith [abs_nonneg z.im]
 unfold ab
 rw [norm_mul,norm_neg]
 calc ‖z‖*‖eh ((Real.pi:ℂ)* z)‖
     ≤ ((B+1)*(1+|z.im|))*2:=mul_le_mul hz htan (norm_nonneg _) (by positivity)
   _=2*(B+1)*(1+|z.im|):=by ring
lemma dR (a b:ℝ):1+|a- b|≤(1+|a|)*(1+|b|):=by
 have h1:|a- b|≤|a|+|b|:=abs_sub a b
 nlinarith [abs_nonneg a,abs_nonneg b]
def ch {z w:ℂ} (hre:|z.re- w.re|≤1/4):
   ‖ab (z- w)‖≤4*(1+|z.im|)*(1+|w.im|):=by
 have c5:∀ r:ℤ,(1/4:ℝ)≤|(z- w).re-((r:ℝ)+1/2)|:=fun r=>by
   simp only [Complex.sub_re]
   rcases le_or_gt (0:ℤ) r with hr | hr
   · have hr':(0:ℝ)≤(r:ℝ):=by exact_mod_cast hr
     rw [abs_sub_comm,abs_of_nonneg (by linarith [(abs_le.mp hre).2])]
     linarith [(abs_le.mp hre).2]
   · have hr':(r:ℝ)≤-1:=by exact_mod_cast 𝓁 hr
     rw [abs_of_nonneg (by linarith [(abs_le.mp hre).1])]
     linarith [(abs_le.mp hre).1]
 have hcos:=aS (by norm_num:(0:ℝ)<1/4) le_rfl c5
 have htan:=bz (by norm_num:(0:ℝ)<2*(1/4)) (by norm_num) hcos
 have hnorm:‖z- w‖≤2*(1+|z.im|)*(1+|w.im|):=by
   have h1:= Complex.norm_le_abs_re_add_abs_im (z- w)
   simp only [Complex.sub_re,Complex.sub_im] at h1
   have h2:=dR z.im w.im
   nlinarith [abs_nonneg z.im,abs_nonneg w.im]
 unfold ab
 rw [norm_mul,norm_neg]
 calc ‖z- w‖*‖eh ((Real.pi:ℂ)*(z- w))‖
     ≤ (2*(1+|z.im|)*(1+|w.im|))*(2*(1/4:ℝ))⁻¹:=
       mul_le_mul hnorm htan (norm_nonneg _) (by positivity)
   _=4*(1+|z.im|)*(1+|w.im|):=by ring
def aA {z:ℂ} {η:ℝ} (hη:0<η) (hη1:η≤1/4)
   (c5:∀ r:ℤ,η≤|z.re-((r:ℝ)+1/2)|):
   DifferentiableAt ℂ ab z:=by
 have hcos:=aS hη hη1 c5
 have hcos_ne: dt ((Real.pi:ℂ)* z)≠0:=by
   intro h0
   have hsq:=cq ((Real.pi:ℂ)* z)
   rw [h0,norm_zero,zero_pow two_ne_zero] at hsq
   have hre:((Real.pi:ℂ)* z).re= Real.pi* z.re:=by simp
   rw [hre] at hsq
   have hpos:0< Real.cos (Real.pi* z.re)^2:=by
     have:(2*η)^2≤ Real.cos (Real.pi* z.re)^2:=by
       rw [← sq_abs (Real.cos (Real.pi* z.re))]
       exact pow_le_pow_left₀ (by positivity) hcos 2
     nlinarith [sq_pos_of_pos (by positivity:0<2*η)]
   nlinarith [sq_nonneg (cy ((Real.pi:ℂ)* z).im)]
 have htan: DifferentiableAt ℂ (fun w=>eh ((Real.pi:ℂ)* w)) z:=by
   have heq:(fun w=>eh ((Real.pi:ℂ)* w))=
       fun w=>d3 ((Real.pi:ℂ)* w)/ dt ((Real.pi:ℂ)* w):=by
     funext w;exact 𝓊 _
   rw [heq]
   exact (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)).differentiableAt.div
     (Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id)).differentiableAt
     hcos_ne
 unfold ab
 exact (differentiableAt_id.neg).mul htan
def bx {N:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ) (m:ℕ)
   (Mσ:ℝ) (hMσ:1≤ Mσ):
   ∃ C>0,∀ {x:ℝ},0< x→∀ (δ: Fin N→ℂ),(∀ j,‖δ j‖≤1/32)→
     ∀ (σ: Fin m→ℝ),
       (∀ a,- Mσ≤σ a ∧ σ a≤1/8)→
       (∀ a,∀ r:ℤ,(1/8:ℝ)≤|σ a-(r:ℝ)/2|)→
       (∀ a b,|σ a-σ b|≤1/4)→
       ∀ v: Fin m→ℝ,
         ‖ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)‖ ≤
           C*(∏ a: Fin m,x^(σ a))*(∏ a: Fin m,(1+(v a)^2)⁻¹):=by
 classical
 let K:ℕ:=af A+2* m+2
 obtain ⟨CG1,hCG1_pos,hCG1⟩:=a1 (3/8) (Mσ+1) K (3/8) (by norm_num)
 let Mν:ℝ:=(∑ j: Fin N,(ν j:ℝ))+1
 let MA:ℝ:=(∑ j: Fin N,∑ l∈ A j,(l:ℝ))+1
 obtain ⟨CG2,hCG2_pos,hCG2⟩ :=
   a1 (- Mσ-1) (Mν/2+1) 0 (3/32) (by norm_num)
 let Bpw:ℝ:=Mν/2+ Mσ+ MA/2+2
 let Cpw1:ℝ:=(2*(3/32:ℝ))⁻¹*(Bpw+1)*2
 let C1:ℝ:=CG1*(CG2*(max Cpw1 1)^(af A))^N*(4:ℝ)^m
 refine ⟨C1^ m,pow_pos (by positivity) m,fun {x} hx δ hδ σ cd hσ_dist hσ_diff v=>?_⟩
 let z: Fin m→ℂ:=fun a=>(σ a:ℂ)+(v a:ℂ)* I
 have hP_bd:∀ (a: Fin m) (j: Fin N),
     ‖ai (A j) ((ν j:ℂ)/2+δ j+ z a)‖ ≤
       CG2*(max Cpw1 1*(1+|v a|))^(A j).card:=by
   intro a j
   let w:=(ν j:ℂ)/2+δ j+ z a
   have a5:|(δ j).re|≤1/32:=(d2 (δ j)).trans (hδ j)
   have hδ_im:|(δ j).im|≤1/32:=(Complex.abs_im_le_norm (δ j)).trans (hδ j)
   have hν_le:(ν j:ℝ)≤ Mν:=by
     have:(ν j:ℝ)≤∑ i: Fin N,(ν i:ℝ):=𝓈 (f:=fun i: Fin N=>(ν i:ℝ)) (fun _ _=>by positivity) (aY j)
     linarith
   have hw_re: w.re=(ν j:ℝ)/2+(δ j).re+σ a:=by simp [w,z]
   have hw_im: w.im=(δ j).im+ v a:=by simp [w,z]
   have hG_bd:‖𝒝 w‖≤ CG2:=by
     have h1:=hCG2 w (by linarith [(cd a).1,(abs_le.mp a5).1,𝒨 (α:=ℝ) (ν j)])
       (by linarith [(cd a).2,(abs_le.mp a5).2]) fun r _=>?_
     · simpa using h1
     · have hdist_r:=hσ_dist a (-(ν j:ℤ)-2*(r:ℤ))
       have hre_val:(w+(r:ℂ)).re=(σ a-((-(ν j:ℤ)-2*(r:ℤ):ℤ):ℝ)/2)+(δ j).re:=by
         simp only [𝒼,eW,hw_re];push_cast;ring
       have habs:(3/32:ℝ)≤|(w+(r:ℂ)).re|:=by
         rw [hre_val]
         have htri:=abs_add_le ((σ a-((-(ν j:ℤ)-2*(r:ℤ):ℤ):ℝ)/2)+(δ j).re) (-(δ j).re)
         simp only [add_neg_cancel_right,abs_neg] at htri
         linarith
       exact habs.trans (d2 _)
   have hprod_bd:‖∏ l∈ A j,ab (w+(l:ℂ)/2)‖ ≤
       (max Cpw1 1*(1+|v a|))^(A j).card:=by
     calc ‖∏ l∈ A j,ab (w+(l:ℂ)/2)‖
         = ∏ l∈ A j,‖ab (w+(l:ℂ)/2)‖:=norm_prod _ _
       _≤∏ _l∈ A j,(max Cpw1 1*(1+|v a|)):=by
           refine 𝒭 (fun _ _=>norm_nonneg _) fun l hl=>?_
           have hl_le:(l:ℝ)≤ MA:=by
             have h1:(l:ℝ)≤∑ l'∈ A j,(l':ℝ):=𝓈 (f:=fun l':ℕ=>(l':ℝ)) (fun _ _=>by positivity) hl
             have h2:(∑ l'∈ A j,(l':ℝ))≤∑ i: Fin N,∑ l'∈ A i,(l':ℝ):=𝓈 (f:=fun i: Fin N=>∑ l'∈ A i,(l':ℝ))
                 (fun _ _=>Finset.sum_nonneg fun _ _=>by positivity) (aY j)
             linarith
           have hre_bd:|(w+(l:ℂ)/2).re|≤ Bpw:=by
             have hre':(w+(l:ℂ)/2).re=(ν j:ℝ)/2+(l:ℝ)/2+(δ j).re+σ a:=by
               simp [hw_re];ring
             dsimp only [Bpw]
             rw [hre',abs_le]
             constructor
             · linarith [(cd a).1,(abs_le.mp a5).1,𝒨 (α:=ℝ) (ν j),𝒨 (α:=ℝ) l]
             · linarith [(cd a).2,(abs_le.mp a5).2]
           have hdist_l:∀ r:ℤ,(3/32:ℝ)≤|(w+(l:ℂ)/2).re-((r:ℝ)+1/2)|:=fun r=>by
             have hd:=hσ_dist a (2* r+1-(ν j:ℤ)-(l:ℤ))
             have hre':(w+(l:ℂ)/2).re-((r:ℝ)+1/2)=
                 (σ a-((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ)/2)+(δ j).re:=by
               simp only [𝒼,𝒾,eW,hw_re]
               push_cast;ring
             rw [hre']
             have htri:=abs_add_le
               ((σ a-((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ)/2)+(δ j).re) (-(δ j).re)
             simp only [add_neg_cancel_right,abs_neg] at htri
             linarith
           have hpw:=c6 (by positivity:0≤ Bpw)
             (by norm_num:(0:ℝ)<3/32) (by norm_num) hre_bd hdist_l
           have him_le:1+|(w+(l:ℂ)/2).im|≤2*(1+|v a|):=by
             have him':(w+(l:ℂ)/2).im=(δ j).im+ v a:=by simp [hw_im]
             rw [him']
             have htri:=abs_add_le (δ j).im (v a)
             linarith [abs_nonneg (v a)]
           calc ‖ab (w+(l:ℂ)/2)‖
               ≤ (2*(3/32:ℝ))⁻¹*(Bpw+1)*(1+|(w+(l:ℂ)/2).im|):=hpw
             _≤(2*(3/32:ℝ))⁻¹*(Bpw+1)*(2*(1+|v a|)):=by gcongr
             _= Cpw1*(1+|v a|):=by dsimp [Cpw1];ring
             _≤ max Cpw1 1*(1+|v a|):=by gcongr;exact le_max_left _ _
       _=(max Cpw1 1*(1+|v a|))^(A j).card:=ef _
   change ‖𝒝 w*∏ l∈ A j,ab (w+(l:ℂ)/2)‖≤_
   rw [norm_mul]
   exact mul_le_mul hG_bd hprod_bd (norm_nonneg _) hCG2_pos.le
 have hallP_bd:∀ a: Fin m,
     ‖∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z a)‖ ≤
       (CG2*(max Cpw1 1)^(af A))^N*(1+|v a|)^(af A):=by
   intro a
   rw [norm_prod]
   calc (∏ j: Fin N,‖ai (A j) ((ν j:ℂ)/2+δ j+ z a)‖)
       ≤ ∏ j: Fin N,(CG2*(max Cpw1 1*(1+|v a|))^(A j).card):=𝒭 (fun _ _=>norm_nonneg _) fun j _=>hP_bd a j
     _=(∏ _j: Fin N,CG2) *
           ((∏ j: Fin N,(max Cpw1 1)^(A j).card)*(∏ j: Fin N,(1+|v a|)^(A j).card)):=by
         simp_rw [mul_pow,bP]
     _= CG2^ N*((max Cpw1 1)^af A*(1+|v a|)^af A):=by
         simp only [ef,𝓐,𝓄,𝓋,af]
     _≤(CG2*(max Cpw1 1)^af A)^N*(1+|v a|)^af A:=by
         rw [mul_pow]
         have h1:(max Cpw1 1)^af A≤((max Cpw1 1)^af A)^N:=by
           by_cases hN0: N=0
           · subst hN0
             have ht0: af A=0:=by simp [af]
             simp [ht0]
           · exact le_self_pow₀ (one_le_pow₀ (le_max_right _ _)) hN0
         have hCG2N:0≤ CG2^ N:=pow_nonneg hCG2_pos.le N
         have h1v:0≤(1+|v a|)^af A:=by positivity
         rw [← mul_assoc]
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCG2N) h1v
 have hG1_bd:∀ a: Fin m,‖𝒝 (1/2- z a)‖≤ CG1/(1+|v a|)^K:=by
   intro a
   have hre_a:(1/2- z a).re=1/2-σ a:=by simp [z]
   have him_a:|(1/2- z a).im|=|v a|:=by simp [z]
   have h1:=hCG1 (1/2- z a) (by linarith [(cd a).2]) (by linarith [(cd a).1]) fun r _=>by
     have hre_r:(1/2- z a+(r:ℂ)).re=1/2-σ a+(r:ℝ):=by simp [z]
     have hge:(3/8:ℝ)≤(1/2- z a+(r:ℂ)).re:=by
       linarith [(cd a).2,𝒨 (α:=ℝ) r]
     exact hge.trans (le_trans (le_abs_self _) (d2 _))
   rwa [him_a] at h1
 have hpair_bd:‖∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),
       ab (z a- z b)‖ ≤
     ∏ a: Fin m,((4:ℝ)^m*(1+|v a|)^(2* m)):=by
   rw [norm_prod]
   have h1:∀ a: Fin m,‖∏ b∈ am.filter (fun b: Fin m=>a< b),
         ab (z a- z b)‖ ≤
       ∏ b: Fin m,(4*(1+|v a|)*(1+|v b|)):=by
     intro a
     rw [norm_prod]
     calc (∏ b∈ am.filter (fun b: Fin m=>a< b),‖ab (z a- z b)‖)
         ≤ ∏ b∈ am.filter (fun b: Fin m=>a< b),(4*(1+|v a|)*(1+|v b|)):=by
           refine 𝒭 (fun _ _=>norm_nonneg _) fun b _=>?_
           have cM:|(z a).re-(z b).re|≤1/4:=by simpa [z] using hσ_diff a b
           simpa [z] using ch cM
       _≤∏ b: Fin m,(4*(1+|v a|)*(1+|v b|)):=by
           rw [Finset.prod_filter]
           refine 𝒭 (fun _ _=>by split_ifs <;> positivity) fun b _=>?_
           split_ifs
           · exact le_rfl
           · nlinarith only [abs_nonneg (v a),abs_nonneg (v b)]
   calc (∏ a: Fin m,‖∏ b∈ am.filter (fun b: Fin m=>a< b),ab (z a- z b)‖)
       ≤ ∏ a: Fin m,∏ b: Fin m,(4*(1+|v a|)*(1+|v b|)):=𝒭 (fun _ _=>norm_nonneg _) fun a _=>h1 a
     _=(∏ a: Fin m,(4:ℝ)^m)*(∏ a: Fin m,(1+|v a|)^m)*(∏ b: Fin m,(1+|v b|)^m):=by
         simp_rw [bP,ef,𝓐,𝓄]
         rw [Finset.prod_pow]
     _=∏ a: Fin m,((4:ℝ)^m*(1+|v a|)^(2* m)):=by
         simp_rw [← bP]
         refine 𝒡 rfl fun a _=>?_
         rw [two_mul,pow_add];ring
 unfold ak
 rw [norm_mul,norm_prod]
 have hone_bd:(∏ a: Fin m,‖(x:ℂ)^z a*𝒝 (1/2- z a) *
       ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z a)‖)≤
     ∏ a: Fin m,(x^(σ a)*(CG1/(1+|v a|)^K) *
       ((CG2*(max Cpw1 1)^af A)^N*(1+|v a|)^af A)):=by
   refine 𝒭 (fun _ _=>norm_nonneg _) fun a _=>?_
   rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
   have hre_za:(z a).re=σ a:=by simp [z]
   rw [hre_za]
   have hmul1: x^(σ a)*‖𝒝 (1/2- z a)‖≤ x^(σ a)*(CG1/(1+|v a|)^K):=
     mul_le_mul_of_nonneg_left (hG1_bd a) (Real.rpow_nonneg hx.le _)
   exact mul_le_mul hmul1 (hallP_bd a) (norm_nonneg _) (by positivity)
 calc (∏ a: Fin m,‖(x:ℂ)^z a*𝒝 (1/2- z a) *
         ∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z a)‖) *
       ‖∏ a: Fin m,∏ b∈ am.filter (fun b: Fin m=>a< b),ab (z a- z b)‖
     ≤ (∏ a: Fin m,(x^(σ a)*(CG1/(1+|v a|)^K) *
         ((CG2*(max Cpw1 1)^af A)^N*(1+|v a|)^af A))) *
       (∏ a: Fin m,((4:ℝ)^m*(1+|v a|)^(2* m))):=
       mul_le_mul hone_bd hpair_bd (norm_nonneg _) (Finset.prod_nonneg fun _ _=>by positivity)
   _=∏ a: Fin m,(C1* x^(σ a)*((1+|v a|)^(af A+2* m)/(1+|v a|)^K)):=by
       rw [← bP]
       refine 𝒡 rfl fun a _=>?_
       dsimp only [C1]
       rw [pow_add];ring
   _≤∏ a: Fin m,(C1* x^(σ a)*(1+(v a)^2)⁻¹):=by
       refine 𝒭 (fun _ _=>by positivity) fun a _=>?_
       have hpos1:0<1+|v a|:=by positivity
       have hpow_cancel:(1+|v a|)^(af A+2* m)/(1+|v a|)^K=
           ((1+|v a|)^2)⁻¹:=by
         have hK: K=(af A+2* m)+2:=rfl
         rw [hK,pow_add,pow_add]
         field_simp [hpos1.ne']
         rw [← pow_add]
       have hsq_le:1+(v a)^2≤(1+|v a|)^2:=by
         have:(v a)^2=|v a|^2:=(sq_abs (v a)).symm
         linarith only [this,abs_nonneg (v a)]
       have hinv:((1+|v a|)^2)⁻¹≤(1+(v a)^2)⁻¹:=
         inv_anti₀ (by positivity) hsq_le
       rw [hpow_cancel]
       exact mul_le_mul_of_nonneg_left hinv (by positivity)
   _= C1^ m*(∏ a: Fin m,x^(σ a))*(∏ a: Fin m,(1+(v a)^2)⁻¹):=by
       simp_rw [bP,ef,𝓐,𝓄]
def bs {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖≤1/32) (A: Fin N→ Finset ℕ) (m:ℕ)
   (σ: Fin m→ℝ)
   (hσ_hi:∀ a,σ a≤1/8)
   (hσ_dist:∀ a,∀ r:ℤ,(1/8:ℝ)≤|σ a-(r:ℝ)/2|)
   (hσ_diff:∀ a b,|σ a-σ b|≤1/4):
   Continuous (fun v: Fin m→ℝ=>ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)):=by
 have e0:∀ a: Fin m,Continuous (fun v: Fin m→ℝ=>(σ a:ℂ)+(v a:ℂ)* I):=fun a=>
   continuous_const.add ((Complex.continuous_ofReal.comp (continuous_apply a)).mul continuous_const)
 unfold ak
 refine Continuous.mul ?_ ?_
 · refine continuous_finsetProd _ fun a _=>?_
   refine (Continuous.mul ?_ ?_).mul ?_
   · have hx0:(x:ℂ)≠0:=𝓇.mpr hx.ne'
     exact Continuous.const_cpow (e0 a) (Or.inl hx0)
   · rw [continuous_iff_continuousAt]
     intro v
     have hG: ContinuousAt 𝒝 (1/2-((σ a:ℂ)+(v a:ℂ)* I)):=by
       refine Complex.continuousAt_Gamma _ fun r hr=>?_
       have hre:=congrArg ei hr
       simp only [Complex.sub_re,𝒾,Complex.one_re,𝒼,𝒿,Complex.mul_re,Complex.I_re,mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,add_zero,Complex.neg_re,eW] at hre
       linarith [hσ_hi a,𝒨 (α:=ℝ) r]
     exact hG.comp (f:=fun v: Fin m→ℝ=>1/2-((σ a:ℂ)+(v a:ℂ)* I))
       (continuous_const.sub (e0 a)).continuousAt
   · refine continuous_finsetProd _ fun j _=>?_
     have a5:|(δ j).re|≤1/32:=(d2 (δ j)).trans (hδ j)
     refine Continuous.mul ?_ ?_
     · rw [continuous_iff_continuousAt]
       intro v
       let w:ℂ:=(ν j:ℂ)/2+δ j+((σ a:ℂ)+(v a:ℂ)* I)
       have hG: ContinuousAt 𝒝 w:=by
         refine Complex.continuousAt_Gamma _ fun r hr=>?_
         have hre:=congrArg ei hr
         have c5:=hσ_dist a (-(ν j:ℤ)-2*(r:ℤ))
         have hre_w: w.re=(ν j:ℝ)/2+(δ j).re+σ a:=by simp [w]
         rw [hre_w] at hre
         simp only [Complex.neg_re,eW] at hre
         have hval:σ a-((-(ν j:ℤ)-2*(r:ℤ):ℤ):ℝ)/2= -(δ j).re:=by
           push_cast;linarith
         rw [hval,abs_neg] at c5
         linarith
       exact hG.comp (f:=fun v: Fin m→ℝ=>(ν j:ℂ)/2+δ j+((σ a:ℂ)+(v a:ℂ)* I))
         (continuous_const.add (e0 a)).continuousAt
     · refine continuous_finsetProd _ fun l _=>?_
       rw [continuous_iff_continuousAt]
       intro v
       let ζ:ℂ:=(ν j:ℂ)/2+δ j+((σ a:ℂ)+(v a:ℂ)* I)+(l:ℂ)/2
       have hdist_l:∀ r:ℤ,(3/32:ℝ)≤|ζ.re-((r:ℝ)+1/2)|:=fun r=>by
         have hd:=hσ_dist a (2* r+1-(ν j:ℤ)-(l:ℤ))
         have hre_ζ:ζ.re-((r:ℝ)+1/2)=
             (σ a-((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ)/2)+(δ j).re:=by
           simp only [ζ,𝒼,𝒾,eW,𝒿,Complex.mul_re,Complex.I_re,mul_zero,𝓌,Complex.I_im,mul_one,
             sub_zero,add_zero]
           push_cast;ring
         rw [hre_ζ]
         have htri:=abs_add_le
           ((σ a-((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ)/2)+(δ j).re) (-(δ j).re)
         simp only [add_neg_cancel_right,abs_neg] at htri
         linarith
       have dx:=aA (by norm_num:(0:ℝ)<3/32)
         (by norm_num) hdist_l
       exact dx.continuousAt.comp
         (f:=fun v: Fin m→ℝ=>(ν j:ℂ)/2+δ j+((σ a:ℂ)+(v a:ℂ)* I)+(l:ℂ)/2)
         ((continuous_const.add (e0 a)).add continuous_const).continuousAt
 · refine continuous_finsetProd _ fun a _=>continuous_finsetProd _ fun b _=>?_
   rw [continuous_iff_continuousAt]
   intro v
   let ζ:ℂ:=((σ a:ℂ)+(v a:ℂ)* I)-((σ b:ℂ)+(v b:ℂ)* I)
   have hdist_ab:∀ r:ℤ,(1/4:ℝ)≤|ζ.re-((r:ℝ)+1/2)|:=fun r=>by
     have hre:ζ.re=σ a-σ b:=by simp [ζ]
     rw [hre]
     have hle:=hσ_diff a b
     rcases le_or_gt (0:ℤ) r with hr | hr
     · have hr':(0:ℝ)≤(r:ℝ):=by exact_mod_cast hr
       rw [abs_sub_comm,abs_of_nonneg (by linarith [(abs_le.mp hle).2])]
       linarith [(abs_le.mp hle).2]
     · have hr':(r:ℝ)≤-1:=by exact_mod_cast 𝓁 hr
       rw [abs_of_nonneg (by linarith [(abs_le.mp hle).1])]
       linarith [(abs_le.mp hle).1]
   have dx:=aA (by norm_num:(0:ℝ)<1/4) le_rfl hdist_ab
   exact dx.continuousAt.comp
     (f:=fun v: Fin m→ℝ=>((σ a:ℂ)+(v a:ℂ)* I)-((σ b:ℂ)+(v b:ℂ)* I))
     ((e0 a).sub (e0 b)).continuousAt
def aH {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖≤1/32) (A: Fin N→ Finset ℕ) (m:ℕ)
   (σ: Fin m→ℝ)
   (hσ_hi:∀ a,σ a≤1/8)
   (hσ_dist:∀ a,∀ r:ℤ,(1/8:ℝ)≤|σ a-(r:ℝ)/2|)
   (hσ_diff:∀ a b,|σ a-σ b|≤1/4):
   Integrable (fun v: Fin m→ℝ=>ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)) volume:=by
 let Mσ:ℝ:=(∑ a: Fin m,|σ a|)+1
 obtain ⟨C,_,hbd⟩:=bx ν A m Mσ (by
   have:0≤∑ a: Fin m,|σ a|:= Finset.sum_nonneg fun _ _=>abs_nonneg _
   linarith)
 have cd:∀ a,- Mσ≤σ a ∧ σ a≤1/8:=fun a=>by
   have hle:|σ a|≤∑ b: Fin m,|σ b|:=𝓈 (f:=fun b: Fin m=>|σ b|) (fun _ _=>abs_nonneg _) (aY a)
   exact ⟨by linarith [(abs_le.mp hle).1],hσ_hi a⟩
 have hdom: Integrable (fun v: Fin m→ℝ=>
     (C*∏ a: Fin m,x^(σ a))*∏ a: Fin m,(1+(v a)^2)⁻¹) volume:=by
   refine Integrable.const_mul ?_ _
   rw [MeasureTheory.volume_pi]
   exact MeasureTheory.Integrable.fintype_prod fun _=>integrable_inv_one_add_sq
 refine hdom.mono' (bs ν hx δ hδ A m σ hσ_hi hσ_dist hσ_diff).aestronglyMeasurable
   (ae_of_all _ fun v=>hbd hx δ hδ σ cd hσ_dist hσ_diff v)
def e8 {N:ℕ} (ν: Fin N→ℕ) (A: Fin N→ Finset ℕ) (m:ℕ)
   (Mσ:ℝ) (hMσ:1≤ Mσ):
   ∃ C>0,∀ {x:ℝ},0< x→∀ (δ: Fin N→ℂ),(∀ j,‖δ j‖≤1/32)→
     ∀ (σ: Fin m→ℝ),
       (∀ a,- Mσ≤σ a ∧ σ a≤1/8)→
       (∀ a,∀ r:ℤ,(1/8:ℝ)≤|σ a-(r:ℝ)/2|)→
       (∀ a b,|σ a-σ b|≤1/4)→
       ‖ar ν x δ A m σ‖≤ C*∏ a: Fin m,x^(σ a):=by
 obtain ⟨C,hC,hbd⟩:=bx ν A m Mσ hMσ
 refine ⟨C*(2⁻¹:ℝ)^m,by positivity,fun {x} hx δ hδ σ cd hσ_dist hσ_diff=>?_⟩
 unfold ar
 rw [norm_mul,norm_pow,norm_inv,norm_mul,Complex.norm_ofNat,𝓀,Real.norm_of_nonneg Real.pi_pos.le]
 have hdom_int: Integrable (fun v: Fin m→ℝ=>
     (C*∏ a: Fin m,x^(σ a))*∏ a: Fin m,(1+(v a)^2)⁻¹) volume:=by
   refine Integrable.const_mul ?_ _
   rw [MeasureTheory.volume_pi]
   exact MeasureTheory.Integrable.fintype_prod fun _=>integrable_inv_one_add_sq
 have hint_le:‖∫ v: Fin m→ℝ,ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)‖ ≤
     C*(∏ a: Fin m,x^(σ a))* Real.pi^ m:=by
   calc ‖∫ v: Fin m→ℝ,ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)‖
       ≤ ∫ v: Fin m→ℝ,‖ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)‖ :=
         norm_integral_le_integral_norm _
     _≤∫ v: Fin m→ℝ,(C*∏ a: Fin m,x^(σ a))*∏ a: Fin m,(1+(v a)^2)⁻¹:=
         integral_mono (aH ν hx δ hδ A m σ (fun a=>(cd a).2) hσ_dist hσ_diff).norm
           hdom_int (fun v=>hbd hx δ hδ σ cd hσ_dist hσ_diff v)
     _=(C*∏ a: Fin m,x^(σ a))*∫ v: Fin m→ℝ,∏ a: Fin m,(1+(v a)^2)⁻¹:=
         integral_const_mul _ _
     _= C*(∏ a: Fin m,x^(σ a))* Real.pi^ m:=by
         rw [MeasureTheory.volume_pi,MeasureTheory.integral_fintype_prod_eq_pow (fun t:ℝ=>(1+ t^2)⁻¹),
           integral_univ_inv_one_add_sq,𝓄]
 calc ((2* Real.pi)⁻¹)^m *
       ‖∫ v: Fin m→ℝ,ak ν x δ A m (fun a=>(σ a:ℂ)+(v a:ℂ)* I)‖
     ≤ ((2* Real.pi)⁻¹)^m*(C*(∏ a: Fin m,x^(σ a))* Real.pi^ m):=
       mul_le_mul_of_nonneg_left hint_le (by positivity)
   _= C*(2⁻¹:ℝ)^m*∏ a: Fin m,x^(σ a):=by
       calc ((2* Real.pi)⁻¹)^m*(C*(∏ a: Fin m,x^(σ a))* Real.pi^ m)
           = C*(2⁻¹:ℝ)^m*(∏ a: Fin m,x^(σ a))*((Real.pi^ m)⁻¹* Real.pi^ m):=by
             rw [mul_inv,mul_pow,inv_pow];ring
         _= C*(2⁻¹:ℝ)^m*∏ a: Fin m,x^(σ a):=by
             rw [inv_mul_cancel₀ (pow_ne_zero m Real.pi_ne_zero),mul_one]
private def cj {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖≤1/32) (A: Fin N→ Finset ℕ) (m:ℕ)
   {aj an:ℝ} (hσ: aj< an) (hσ_hi: an≤1/8) (hwidth: an- aj≤1/4)
   (aq: Fin m→ℂ) (hrest_re:∀ a,aj≤(aq a).re ∧ (aq a).re≤ an):
   ∃ C Y:ℝ,0≤ C ∧ 0≤ Y ∧ ∀ z₀:ℂ,aj≤ z₀.re→ z₀.re≤ an→ Y≤|z₀.im| →
     ‖(x:ℂ)^z₀*𝒝 (1/2- z₀) *
       (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)) *
       (∏ a: Fin m,ab (z₀- aq a))‖≤ C/(1+|z₀.im|)^2:=by
 classical
 let K:ℕ:=af A+ m+2
 obtain ⟨CG1,hCG1_pos,hCG1⟩:=a1 (3/8) (1/2- aj+1) K (3/8) (by norm_num)
 let Mν:ℝ:=(∑ j: Fin N,(ν j:ℝ))+1
 let MA:ℝ:=(∑ j: Fin N,∑ l∈ A j,(l:ℝ))+1
 obtain ⟨CG2,hCG2_pos,hCG2⟩:=cH (aj-1) (Mν/2+1) 0
 let Bpw:ℝ:=Mν/2+|aj|+ MA/2+2
 let Cpw:ℝ:=2*(Bpw+1)*2
 let Mx:ℝ:=max (x^ an) (x^ aj)
 let Mrest:ℝ:=∏ a: Fin m,(4*(1+|(aq a).im|))
 let Ctot:ℝ:=Mx* CG1*(CG2*(max Cpw 1)^af A)^N* Mrest
 refine ⟨Ctot,2,by positivity,by norm_num,fun z₀ hz2 hz1 him=>?_⟩
 have hx_bd:‖(x:ℂ)^z₀‖≤ Mx:=by
   rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
   rcases le_or_gt 1 x with hx1 | hx1
   · exact (Real.rpow_le_rpow_of_exponent_le hx1 hz1).trans (le_max_left _ _)
   · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hz2).trans (le_max_right _ _)
 have hG1_bd:‖𝒝 (1/2- z₀)‖≤ CG1/(1+|z₀.im|)^K:=by
   have h1:=hCG1 (1/2- z₀) (by simp;linarith) (by simp;linarith) fun r _=>by
     have hre:(1/2- z₀+(r:ℂ)).re=1/2- z₀.re+(r:ℝ):=by simp
     have hge:(3/8:ℝ)≤(1/2- z₀+(r:ℂ)).re:=by
       linarith [𝒨 (α:=ℝ) r]
     exact hge.trans (le_trans (le_abs_self _) (d2 _))
   simpa using h1
 have hP_bd:‖∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)‖ ≤
     (CG2*(max Cpw 1)^af A)^N*(1+|z₀.im|)^af A:=by
   rw [norm_prod]
   have hper:∀ j: Fin N,‖ai (A j) ((ν j:ℂ)/2+δ j+ z₀)‖ ≤
       CG2*(max Cpw 1*(1+|z₀.im|))^(A j).card:=by
     intro j
     let w:=(ν j:ℂ)/2+δ j+ z₀
     have a5:|(δ j).re|≤1/32:=(d2 _).trans (hδ j)
     have hδ_im:|(δ j).im|≤1/32:=(Complex.abs_im_le_norm _).trans (hδ j)
     have hν_le:(ν j:ℝ)≤ Mν:=by
       have:(ν j:ℝ)≤∑ i: Fin N,(ν i:ℝ):=𝓈 (f:=fun i: Fin N=>(ν i:ℝ)) (fun _ _=>by positivity) (aY j)
       linarith
     have hw_re: w.re=(ν j:ℝ)/2+(δ j).re+ z₀.re:=by simp [w]
     have hw_im: w.im=(δ j).im+ z₀.im:=by simp [w]
     have hw_im_ge:1≤|w.im|:=by
       rw [hw_im]
       have htri:=abs_add_le (z₀.im+(δ j).im) (-(δ j).im)
       simp only [add_neg_cancel_right,abs_neg] at htri
       rw [add_comm (δ j).im z₀.im]
       linarith
     have hG:‖𝒝 w‖≤ CG2:=by
       simpa using hCG2 w (by linarith [(abs_le.mp a5).1,𝒨 (α:=ℝ) (ν j)])
         (by linarith [(abs_le.mp a5).2]) hw_im_ge
     have hpw:‖∏ l∈ A j,ab (w+(l:ℂ)/2)‖≤(max Cpw 1*(1+|z₀.im|))^(A j).card:=by
       rw [norm_prod]
       calc (∏ l∈ A j,‖ab (w+(l:ℂ)/2)‖)
           ≤ ∏ _l∈ A j,(max Cpw 1*(1+|z₀.im|)):=by
             refine 𝒭 (fun _ _=>norm_nonneg _) fun l hl=>?_
             have hl_le:(l:ℝ)≤ MA:=by
               have h1:(l:ℝ)≤∑ l'∈ A j,(l':ℝ):=𝓈 (f:=fun l':ℕ=>(l':ℝ)) (fun _ _=>by positivity) hl
               have h2:(∑ l'∈ A j,(l':ℝ))≤∑ i: Fin N,∑ l'∈ A i,(l':ℝ):=𝓈 (f:=fun i: Fin N=>∑ l'∈ A i,(l':ℝ))
                   (fun _ _=>Finset.sum_nonneg fun _ _=>by positivity) (aY j)
               linarith
             have hre_bd:|(w+(l:ℂ)/2).re|≤ Bpw:=by
               have hre':(w+(l:ℂ)/2).re=(ν j:ℝ)/2+(l:ℝ)/2+(δ j).re+ z₀.re:=by
                 simp [hw_re];ring
               dsimp only [Bpw]
               rw [hre',abs_le]
               constructor
               · linarith [(abs_le.mp a5).1,neg_abs_le aj,𝒨 (α:=ℝ) (ν j),𝒨 (α:=ℝ) l]
               · linarith [(abs_le.mp a5).2,abs_nonneg aj]
             have him_l:(w+(l:ℂ)/2).im= w.im:=by simp
             have h1:=di (by positivity:0≤ Bpw) hre_bd (by rwa [him_l])
             have him_le:1+|w.im|≤2*(1+|z₀.im|):=by
               rw [hw_im]
               have htri:=abs_add_le (δ j).im z₀.im
               linarith [abs_nonneg z₀.im]
             calc ‖ab (w+(l:ℂ)/2)‖
                 ≤ 2*(Bpw+1)*(1+|(w+(l:ℂ)/2).im|):=h1
               _≤2*(Bpw+1)*(2*(1+|z₀.im|)):=by rw [him_l];gcongr
               _= Cpw*(1+|z₀.im|):=by dsimp [Cpw];ring
               _≤ max Cpw 1*(1+|z₀.im|):=by gcongr;exact le_max_left _ _
         _=(max Cpw 1*(1+|z₀.im|))^(A j).card:=ef _
     change ‖𝒝 w*∏ l∈ A j,ab (w+(l:ℂ)/2)‖≤_
     rw [norm_mul]
     exact mul_le_mul hG hpw (norm_nonneg _) hCG2_pos.le
   calc (∏ j: Fin N,‖ai (A j) ((ν j:ℂ)/2+δ j+ z₀)‖)
       ≤ ∏ j: Fin N,(CG2*(max Cpw 1*(1+|z₀.im|))^(A j).card):=𝒭 (fun _ _=>norm_nonneg _) fun j _=>hper j
     _= CG2^ N*((max Cpw 1)^af A*(1+|z₀.im|)^af A):=by
         simp_rw [mul_pow,bP,ef,𝓐,𝓄,𝓋,af]
     _≤(CG2*(max Cpw 1)^af A)^N*(1+|z₀.im|)^af A:=by
         rw [mul_pow]
         have h1:(max Cpw 1)^af A≤((max Cpw 1)^af A)^N:=by
           by_cases hN0: N=0
           · subst hN0
             have ht0: af A=0:=by simp [af]
             rw [ht0];simp
           · exact le_self_pow₀ (one_le_pow₀ (le_max_right _ _)) hN0
         have hCG2N:0≤ CG2^ N:=pow_nonneg hCG2_pos.le N
         have h1v:0≤(1+|z₀.im|)^af A:=by positivity
         rw [← mul_assoc]
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCG2N) h1v
 have hrest_bd:‖∏ a: Fin m,ab (z₀- aq a)‖≤ Mrest*(1+|z₀.im|)^m:=by
   rw [norm_prod]
   calc (∏ a: Fin m,‖ab (z₀- aq a)‖)
       ≤ ∏ a: Fin m,(4*(1+|(aq a).im|)*(1+|z₀.im|)):=by
         refine 𝒭 (fun _ _=>norm_nonneg _) fun a _=>?_
         have hre_d:|z₀.re-(aq a).re|≤1/4:=by
           rw [abs_le];constructor <;> linarith [(hrest_re a).1,(hrest_re a).2]
         have h1:=ch hre_d
         linarith
     _= Mrest*(1+|z₀.im|)^m:=by
         rw [bP,ef,𝓐,𝓄]
 rw [norm_mul,norm_mul,norm_mul]
 have hpos1:0<1+|z₀.im|:=by positivity
 calc ‖(x:ℂ)^z₀‖*‖𝒝 (1/2- z₀)‖ *
       ‖∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)‖ *
       ‖∏ a: Fin m,ab (z₀- aq a)‖
     ≤ Mx*(CG1/(1+|z₀.im|)^K) *
       ((CG2*(max Cpw 1)^af A)^N*(1+|z₀.im|)^af A) *
       (Mrest*(1+|z₀.im|)^m):=by
         gcongr
   _= Ctot*((1+|z₀.im|)^(af A+ m)/(1+|z₀.im|)^K):=by
         dsimp only [Ctot];rw [pow_add];ring
   _= Ctot/(1+|z₀.im|)^2:=by
         have hK: K=(af A+ m)+2:=rfl
         rw [hK,pow_add,pow_add]
         field_simp [hpos1.ne']
         rw [mul_assoc,← pow_add]
private def ba {N:ℕ} (ν: Fin N→ℕ)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖ < 1/32) (A: Fin N→ Finset ℕ) (k:ℕ)
   (j: Fin N) (z:ℂ)
   (hz2: -(k:ℝ)/2-1/8≤ z.re) (hz1: z.re≤-(k:ℝ)/2+1/8)
   (hne: z≠-(k:ℂ)/2-δ j):
   DifferentiableAt ℂ (fun w=>ai (A j) ((ν j:ℂ)/2+δ j+ w)) z:=by
 have a5:|(δ j).re| < 1/32:=lt_of_le_of_lt (d2 _) (hδ j)
 unfold ai OMA.ad.b0
 refine DifferentiableAt.mul ?_ ?_
 · have hG: DifferentiableAt ℂ 𝒝 ((ν j:ℂ)/2+δ j+ z):=by
     refine 𝒸 _ fun r hr=>?_
     have hre:=congrArg ei hr
     simp only [𝒼,𝒾,eW,Complex.neg_re] at hre
     have h2r:ν j+2* r= k:=by
       have hlo: -((k:ℝ)+1) < -((ν j:ℝ)+2*(r:ℝ)):=by
         linarith [(abs_lt.mp a5).1,(abs_lt.mp a5).2]
       have hhi: -((ν j:ℝ)+2*(r:ℝ)) < -((k:ℝ)-1):=by
         linarith [(abs_lt.mp a5).1,(abs_lt.mp a5).2]
       have h1:(ν j+2* r:ℝ)<(k+1:ℝ):=by linarith
       have h2:(k:ℝ)<(ν j+2* r+1:ℝ):=by linarith
       have h1':ν j+2* r< k+1:=by exact_mod_cast h1
       have h2':k<ν j+2* r+1:=by exact_mod_cast h2
       omega
     have hz_eq: z= -(k:ℂ)/2-δ j:=by
       have cK:((ν j:ℂ)+2*(r:ℂ))=(k:ℂ):=by exact_mod_cast h2r
       linear_combination hr- cK/2
     exact hne hz_eq
   exact hG.comp (f:=fun w:ℂ=>(ν j:ℂ)/2+δ j+ w) z (by fun_prop)
 · refine DifferentiableAt.fun_finsetProd fun l hl=>?_
   have hcos_ne: dt ((Real.pi:ℂ)*((ν j:ℂ)/2+δ j+ z+(l:ℂ)/2))≠0:=by
     intro h0
     rw [Complex.cos_eq_zero_iff] at h0
     rcases h0 with ⟨r,hr⟩
     have hpi:(Real.pi:ℂ)≠0:=𝓇.mpr Real.pi_ne_zero
     have harg:(ν j:ℂ)/2+δ j+ z+(l:ℂ)/2=(r:ℂ)+1/2:=by
       apply mul_left_cancel₀ hpi
       linear_combination hr
     have hre:=congrArg ei harg
     simp only [𝒼,𝒾,eW,Complex.intCast_re,Complex.one_re] at hre
     have heq_int:(2* r+1:ℤ)-(ν j:ℤ)-(l:ℤ)= -(k:ℤ):=by
       have hlo:(-(k:ℝ)-1)<(2*(r:ℝ)+1-(ν j:ℝ)-(l:ℝ)):=by
         linarith [(abs_lt.mp a5).1,(abs_lt.mp a5).2]
       have hhi:(2*(r:ℝ)+1-(ν j:ℝ)-(l:ℝ))<(-(k:ℝ)+1):=by
         linarith [(abs_lt.mp a5).1,(abs_lt.mp a5).2]
       have h1:(-(k:ℤ)-1:ℤ)<2* r+1-(ν j:ℤ)-(l:ℤ):=by
         exact_mod_cast (by push_cast;linarith:((-(k:ℤ)-1:ℤ):ℝ) <
           ((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ))
       have h2:2* r+1-(ν j:ℤ)-(l:ℤ) < -(k:ℤ)+1:=by
         exact_mod_cast (by push_cast;linarith:((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ) <
           ((-(k:ℤ)+1:ℤ):ℝ))
       omega
     have hz_eq: z= -(k:ℂ)/2-δ j:=by
       have cK:((2*(r:ℂ)+1)-(ν j:ℂ)-(l:ℂ))= -(k:ℂ):=by
         exact_mod_cast heq_int
       linear_combination harg+ cK/2
     exact hne hz_eq
   have htan: DifferentiableAt ℂ (fun w=>eh ((Real.pi:ℂ)*((ν j:ℂ)/2+δ j+ w+(l:ℂ)/2))) z:=by
     have heq:(fun w=>eh ((Real.pi:ℂ)*((ν j:ℂ)/2+δ j+ w+(l:ℂ)/2)))=
         fun w=>d3 ((Real.pi:ℂ)*((ν j:ℂ)/2+δ j+ w+(l:ℂ)/2))/ dt ((Real.pi:ℂ)*((ν j:ℂ)/2+δ j+ w+(l:ℂ)/2)):=by
       funext w;exact 𝓊 _
     rw [heq]
     exact (Complex.differentiable_sin.comp (by fun_prop)).differentiableAt.div
       (Complex.differentiable_cos.comp (by fun_prop)).differentiableAt hcos_ne
   change DifferentiableAt ℂ (fun w=>-((ν j:ℂ)/2+δ j+ w+(l:ℂ)/2)* eh ((Real.pi:ℂ)*((ν j:ℂ)/2+δ j+ w+(l:ℂ)/2))) z
   exact ((differentiableAt_const _ |>.add differentiableAt_id |>.add (differentiableAt_const _)).neg).mul htan
private def unpackIntegral {N:ℕ} (ν:Fin N→ℕ) (x:ℝ) (δ:Fin N→ℂ)
   (A:Fin N→Finset ℕ) (m:ℕ) (idx:Fin (m+1)) (σ τ:Fin (m+1)→ℝ)
     (hτ_rest:∀ a,τ (idx.succAbove a)=σ (idx.succAbove a))
     (hint: Integrable (fun v: Fin (m+1)→ℝ=>
       ak ν x δ A (m+1) (fun a=>(τ a:ℂ)+(v a:ℂ)* I)) volume):
     ar ν x δ A (m+1) τ=
       ((2*(Real.pi:ℂ))⁻¹^ m)*∫ aw: Fin m→ℝ,
         ak ν x δ A m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I) *
         ((2*(Real.pi:ℂ))⁻¹*∫ y:ℝ,
           ((x:ℂ)^((τ idx:ℂ)+(y:ℂ)* I)*𝒝 (1/2-((τ idx:ℂ)+(y:ℂ)* I)) *
             (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+((τ idx:ℂ)+(y:ℂ)* I))) *
             (∏ a: Fin m,ab (((τ idx:ℂ)+(y:ℂ)* I) -
               ((σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I))))):=by
 have hmp:= MeasureTheory.volume_preserving_piFinSuccAbove (fun _: Fin (m+1)=>ℝ) idx
 unfold ar
 rw [← hmp.symm.integral_comp']
 have hint_p: Integrable (fun p:ℝ × (Fin m→ℝ)=>
     ak ν x δ A (m+1)
       (fun a=>(τ a:ℂ)+(((MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) idx).symm p a:ℝ):ℂ)* I))
     (volume.prod volume):=by
   have hvol:(volume: Measure (ℝ × (Fin m→ℝ)))= volume.prod volume:=rfl
   rw [← hvol]
   exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) idx).symm.measurableEmbedding).mpr hint
 rw [Measure.volume_eq_prod,MeasureTheory.integral_prod_symm _ hint_p]
 have hinner:∀ aw: Fin m→ℝ,
     (∫ y:ℝ,ak ν x δ A (m+1)
       (fun a=>(τ a:ℂ)+(((MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) idx).symm (y,aw) a:ℝ):ℂ)* I))=
     ak ν x δ A m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I) *
     (∫ y:ℝ,(x:ℂ)^((τ idx:ℂ)+(y:ℂ)* I)*𝒝 (1/2-((τ idx:ℂ)+(y:ℂ)* I)) *
       (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+((τ idx:ℂ)+(y:ℂ)* I))) *
       (∏ a: Fin m,ab (((τ idx:ℂ)+(y:ℂ)* I) -
         ((σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I)))):=by
   intro aw
   rw [← integral_const_mul]
   refine integral_congr_ae (ae_of_all _ fun y=>?_)
   dsimp only
   have hvec:(fun a: Fin (m+1)=>
       (τ a:ℂ)+(((MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) idx).symm (y,aw) a:ℝ):ℂ)* I)=
       idx.insertNth ((τ idx:ℂ)+(y:ℂ)* I)
         (fun a: Fin m=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I):=by
     funext a
     by_cases ha: a= idx
     · subst ha;simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
     · obtain ⟨b,rfl⟩:=Fin.exists_succAbove_eq ha
       simp [MeasurableEquiv.piFinSuccAbove_symm_apply,hτ_rest b]
   rw [hvec,bC]
 simp_rw [hinner]
 have hpull:∀ (g:(Fin m→ℝ)→ℂ) (h:(Fin m→ℝ)→ℂ),
     (∫ aw: Fin m→ℝ,g aw*((2*(Real.pi:ℂ))⁻¹* h aw))=
     (2*(Real.pi:ℂ))⁻¹*∫ aw: Fin m→ℝ,g aw* h aw:=fun g h=>by
   rw [← integral_const_mul]
   refine integral_congr_ae (ae_of_all _ fun aw=>by ring)
 rw [hpull,pow_succ]
 ring
private def singleShift {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖ < 1/32)
   (dP:∀ i j: Fin N,i≠ j→δ i≠δ j)
   (A: Fin N→ Finset ℕ) (k:ℕ)
   (d5:∀ j,aO (A j))
   (hA_le:∀ j,∀ l∈ A j,ν j+ l≤ k)
   (m:ℕ) (idx: Fin (m+1)) (σ: Fin (m+1)→ℝ)
   (hσ_rest:∀ a: Fin m,σ (idx.succAbove a)= -(k:ℝ)/2+1/8 ∨
     σ (idx.succAbove a)= -(k:ℝ)/2-1/8):
 let an:ℝ:= -(k:ℝ)/2+1/8
 let aj:ℝ:= -(k:ℝ)/2-1/8
 ∀ aw: Fin m→ℝ,
     let aq: Fin m→ℂ:=fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I
     let f:ℂ→ℂ:=fun z₀=>
       (x:ℂ)^z₀*𝒝 (1/2- z₀) *
         (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)) *
         (∏ a: Fin m,ab (z₀- aq a))
     (2*(Real.pi:ℂ))⁻¹*(∫ y:ℝ,f ((an:ℂ)+(y:ℂ)* I))=
       (∑ j∈ av ν A k,
         ((x:ℂ)^(ah ν δ j (k-ν j))*𝒝 (1/2- ah ν δ j (k-ν j)) *
           aG (A j) (k-ν j) *
           (∏ i∈ am.erase j,ai (A i) ((ν i:ℂ)/2+δ i+ ah ν δ j (k-ν j)))) *
         (∏ a: Fin m,ab (ah ν δ j (k-ν j)- aq a))) +
       (2*(Real.pi:ℂ))⁻¹*(∫ y:ℝ,f ((aj:ℂ)+(y:ℂ)* I)):=by
 classical
 intro an aj
 have hσ_lt: aj< an:=by dsimp [an,aj];linarith
 have eC:∀ j,‖δ j‖≤1/32:=fun j=>(hδ j).le
 intro aw
 dsimp only
 let aq: Fin m→ℂ:=fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I
 let f:ℂ→ℂ:=fun z₀=>
   (x:ℂ)^z₀*𝒝 (1/2- z₀) *
     (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)) *
     (∏ a: Fin m,ab (z₀- aq a))
 let e3: Finset (Fin N):=am.filter fun j=>ν j≤ k
 let p_of (j: Fin N):ℂ:= -(k:ℂ)/2-δ j
 have hp_inj:𝓉 p_of:=fun j₁ j₂ heq=>by
   by_contra hne
   exact dP j₁ j₂ hne (by linear_combination - heq)
 have hp_eq_pin:∀ j∈ e3,p_of j= ah ν δ j (k-ν j):=fun j hj=>by
   have hν:ν j≤ k:=(𝒠.mp hj).2
   unfold p_of ah
   have cK:((ν j:ℂ)+((k-ν j:ℕ):ℂ))=(k:ℂ):=by exact_mod_cast Nat.add_sub_of_le hν
   rw [cK]
 let P: Finset ℂ:=e3.image p_of
 let resJ (j: Fin N):ℂ:=
   ((x:ℂ)^(p_of j)*𝒝 (1/2- p_of j) *
     aG (A j) (k-ν j) *
     (∏ i∈ am.erase j,ai (A i) ((ν i:ℂ)/2+δ i+ p_of j))) *
   (∏ a: Fin m,ab (p_of j- aq a))
 let res (p:ℂ):ℂ:=
   if hp: p∈ P then resJ (cX.mp hp).choose else 0
 have hres_eq:∀ j∈ e3,res (p_of j)= resJ j:=fun j hj=>by
   have hmem: p_of j∈ P:= Finset.mem_image_of_mem p_of hj
   dsimp only [res]
   rw [dif_pos hmem]
   have hch:=(cX.mp hmem).choose_spec
   rw [hp_inj hch.2]
 have hP_re:∀ p∈ P,aj< p.re ∧ p.re< an:=by
   intro p hp
   rcases cX.mp hp with ⟨j,_,rfl⟩
   have a5:|(δ j).re| < 1/32:=lt_of_le_of_lt (d2 _) (hδ j)
   simp only [p_of,Complex.sub_re,𝒾,Complex.neg_re,eW,an,aj]
   constructor <;> linarith [(abs_lt.mp a5).1,(abs_lt.mp a5).2]
 have hdiff_rest:∀ (z₀:ℂ),aj≤ z₀.re→ z₀.re≤ an→
     DifferentiableAt ℂ (fun w=>(x:ℂ)^w*𝒝 (1/2- w) *
       ∏ a: Fin m,ab (w- aq a)) z₀:=by
   intro z₀ hz2 hz1
   refine (DifferentiableAt.mul ?_ ?_).mul ?_
   · exact DifferentiableAt.const_cpow differentiableAt_id (Or.inl (𝓇.mpr hx.ne'))
   · have hG: DifferentiableAt ℂ 𝒝 (1/2- z₀):=by
       refine 𝒸 _ fun r hr=>?_
       have hre:=congrArg ei hr
       simp only [Complex.sub_re,𝒾,Complex.one_re,Complex.neg_re,eW] at hre
       dsimp [an] at hz1
       linarith [𝒨 (α:=ℝ) k,𝒨 (α:=ℝ) r]
     exact hG.comp (f:=fun w:ℂ=>1/2- w) z₀ (by fun_prop)
   · refine DifferentiableAt.fun_finsetProd fun a _=>?_
     have hdist_a:∀ r:ℤ,(1/4:ℝ)≤|(z₀- aq a).re-((r:ℝ)+1/2)|:=fun r=>by
       have dN:|(z₀- aq a).re|≤1/4:=by
         simp only [Complex.sub_re,aq,𝒼,𝒿,Complex.mul_re,Complex.I_re,mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,add_zero]
         rcases hσ_rest a with ha | ha <;> rw [ha,abs_le] <;> dsimp [an,aj] at hz1 hz2 ⊢ <;>
           constructor <;> linarith
       rcases le_or_gt (0:ℤ) r with hr | hr
       · have hr':(0:ℝ)≤(r:ℝ):=by exact_mod_cast hr
         rw [abs_sub_comm,abs_of_nonneg (by linarith [(abs_le.mp dN).2])]
         linarith [(abs_le.mp dN).2]
       · have hr':(r:ℝ)≤-1:=by exact_mod_cast 𝓁 hr
         rw [abs_of_nonneg (by linarith [(abs_le.mp dN).1])]
         linarith [(abs_le.mp dN).1]
     exact (aA (by norm_num:(0:ℝ)<1/4) le_rfl hdist_a).comp
       (f:=fun w:ℂ=>w- aq a) z₀ (by fun_prop)
 have hdiff_f:∀ z₀:ℂ,aj≤ z₀.re→ z₀.re≤ an→ z₀∉ P→ DifferentiableAt ℂ f z₀:=by
   intro z₀ hz2 hz1 hznot
   have hP_diff: DifferentiableAt ℂ (fun w=>∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ w)) z₀:=by
     refine DifferentiableAt.fun_finsetProd fun j _=>?_
     by_cases hj:ν j≤ k
     · have hne: z₀≠ p_of j:=fun h=>hznot (h ▸ Finset.mem_image_of_mem p_of
         (𝒠.mpr ⟨aY _,hj⟩))
       exact ba ν δ hδ A k j z₀ hz2 hz1 hne
     ·
       have hAj_empty: A j=∅:=by
         by_contra hne
         obtain ⟨l,hl⟩:= Finset.nonempty_iff_ne_empty.mpr hne
         have:=hA_le j l hl;omega
       have hP_eq:(fun w=>ai (A j) ((ν j:ℂ)/2+δ j+ w))=
           fun w=>𝒝 ((ν j:ℂ)/2+δ j+ w):=by
         funext w;simp [ai,OMA.ad.b0,hAj_empty]
       rw [hP_eq]
       have hG: DifferentiableAt ℂ 𝒝 ((ν j:ℂ)/2+δ j+ z₀):=by
         refine 𝒸 _ fun r hr=>?_
         have hre:=congrArg ei hr
         simp only [𝒼,𝒾,eW,Complex.neg_re] at hre
         have a5:|(δ j).re| < 1/32:=lt_of_le_of_lt (d2 _) (hδ j)
         have hν_gt:(k:ℝ)+1≤(ν j:ℝ):=by exact_mod_cast (show k+1≤ν j by omega)
         dsimp [aj] at hz2
         linarith [(abs_lt.mp a5).1,𝒨 (α:=ℝ) r]
       exact hG.comp (f:=fun w:ℂ=>(ν j:ℂ)/2+δ j+ w) z₀ (by fun_prop)
   have hf_eq: f= fun w=>
       ((x:ℂ)^w*𝒝 (1/2- w)*∏ a: Fin m,ab (w- aq a)) *
       (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ w)):=by
     funext w;dsimp [f];ring
   rw [hf_eq]
   exact (hdiff_rest z₀ hz2 hz1).mul hP_diff
 have hpole:∀ p∈ P,∃ h:ℂ→ℂ,DifferentiableAt ℂ h p ∧ h p= res p ∧
     ∀ᶠ z₀ in 𝓝[≠] p,f z₀= h z₀/(z₀- p):=by
   intro p hp
   rcases cX.mp hp with ⟨j₀,hj₀,rfl⟩
   have hν0:ν j₀≤ k:=(𝒠.mp hj₀).2
   have hre_p:=hP_re (p_of j₀) hp
   let H0:=(OMA.ad.a2 (d5 j₀) (k-ν j₀)).choose
   have hH0_spec:=(OMA.ad.a2 (d5 j₀) (k-ν j₀)).choose_spec
   have hH0_val: H0 0= aG (A j₀) (k-ν j₀):=by
     unfold aG OMA.ad.cB
     rw [dif_pos (d5 j₀)]
   let restFun:ℂ→ℂ:=fun w=>
     ((x:ℂ)^w*𝒝 (1/2- w)*∏ a: Fin m,ab (w- aq a)) *
     (∏ i∈ am.erase j₀,ai (A i) ((ν i:ℂ)/2+δ i+ w))
   have hrest_diff: DifferentiableAt ℂ restFun (p_of j₀):=by
     refine (hdiff_rest (p_of j₀) hre_p.1.le hre_p.2.le).mul ?_
     refine DifferentiableAt.fun_finsetProd fun i hi=>?_
     have hne_i: p_of j₀≠ p_of i:=fun h=>(𝒽 hi) (hp_inj h).symm
     exact ba ν δ hδ A k i (p_of j₀) hre_p.1.le hre_p.2.le hne_i
   let hfun:ℂ→ℂ:=fun w=>H0 (w- p_of j₀)* restFun w
   refine ⟨hfun,?_,?_,?_⟩
   · have hH0_diff: DifferentiableAt ℂ H0 (p_of j₀- p_of j₀):=by
       rw [sub_self];exact hH0_spec.1
     have h1: DifferentiableAt ℂ (fun w=>H0 (w- p_of j₀)) (p_of j₀):=
       hH0_diff.comp (f:=fun w:ℂ=>w- p_of j₀) (p_of j₀) (by fun_prop)
     exact h1.mul hrest_diff
   · rw [hres_eq j₀ hj₀]
     dsimp only [hfun,restFun,resJ]
     rw [sub_self,hH0_val]
     ring
   · have eB: Tendsto (fun z₀:ℂ=>z₀- p_of j₀) (𝓝[≠] (p_of j₀)) (𝓝[≠] (0:ℂ)):=by
       rw [tendsto_nhdsWithin_iff]
       refine ⟨?_,eventually_of_mem self_mem_nhdsWithin fun z₀ hz₀=>sub_ne_zero.mpr hz₀⟩
       have hc: ContinuousAt (fun z₀:ℂ=>z₀- p_of j₀) (p_of j₀):=by fun_prop
       simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
     filter_upwards [eB.eventually hH0_spec.2.2] with z₀ hz₀
     have harg:(ν j₀:ℂ)/2+δ j₀+ z₀= -((k-ν j₀:ℕ):ℂ)/2+(z₀- p_of j₀):=by
       have cK:((ν j₀:ℂ)+((k-ν j₀:ℕ):ℂ))=(k:ℂ):=by
         exact_mod_cast Nat.add_sub_of_le hν0
       dsimp [p_of]
       linear_combination cK/2
     have hprod_split:(∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀))=
         ai (A j₀) ((ν j₀:ℂ)/2+δ j₀+ z₀) *
         ∏ i∈ am.erase j₀,ai (A i) ((ν i:ℂ)/2+δ i+ z₀):=
       (𝒵 am _ (aY j₀)).symm
     dsimp only [f,hfun,restFun]
     rw [hprod_split,harg]
     have hz₀':ai (A j₀) (-((k-ν j₀:ℕ):ℂ)/2+(z₀- p_of j₀))=
         H0 (z₀- p_of j₀)/(z₀- p_of j₀):=hz₀
     rw [hz₀']
     ring
 have htail:=cj ν hx δ eC A m hσ_lt (by dsimp [an];linarith [𝒨 (α:=ℝ) k])
   (by dsimp [an,aj];norm_num) aq fun a=>by
     rcases hσ_rest a with ha | ha <;> simp [aq,ha,an,aj] <;> linarith
 have hv:=bO hσ_lt P hP_re f res hdiff_f hpole htail
 rw [hv]
 congr 1
 rw [Finset.sum_image (fun j₁ _ j₂ _ h=>hp_inj h)]
 have hsum_eq:(∑ j∈ e3,res (p_of j))=∑ j∈ av ν A k,resJ j:=by
   have hsub: av ν A k⊆ e3:=fun j hj=>
     𝒠.mpr ⟨aY _,(𝒠.mp hj).2.1⟩
   rw [bT rfl fun j hj=>hres_eq j hj]
   symm
   refine Finset.sum_subset hsub fun j hj hnot=>?_
   have hν:ν j≤ k:=(𝒠.mp hj).2
   have hnot_act:¬ ((k-ν j)∉ A j ∧ (k-ν j) % 2=(A j).card % 2):=fun h=>
     hnot (𝒠.mpr ⟨aY _,hν,h⟩)
   have hres0: aG (A j) (k-ν j)=0:=by
     unfold aG OMA.ad.cB
     rw [dif_pos (d5 j)]
     exact (OMA.ad.a2 (d5 j) (k-ν j)).choose_spec.2.1 hnot_act
   simp [resJ,hres0]
 rw [hsum_eq]
 refine bT rfl fun j hj=>?_
 have hj_shell: j∈ e3:=𝒠.mpr ⟨aY _,(𝒠.mp hj).2.1⟩
 simp only [resJ,hp_eq_pin j hj_shell,aq]
def shiftOneVar_pole {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖ < 1/32)
   (dP:∀ i j: Fin N,i≠ j→δ i≠δ j)
   (A: Fin N→ Finset ℕ) (k:ℕ)
   (d5:∀ j,aO (A j))
   (hA_le:∀ j,∀ l∈ A j,ν j+ l≤ k)
   (m:ℕ) (idx: Fin (m+1)) (σ: Fin (m+1)→ℝ)
   (hσ_idx:σ idx= -(k:ℝ)/2+1/8)
   (hσ_rest:∀ a: Fin m,σ (idx.succAbove a)= -(k:ℝ)/2+1/8 ∨
     σ (idx.succAbove a)= -(k:ℝ)/2-1/8):
   ap ν x δ A* ar ν x δ A (m+1) σ=
     (∑ j∈ av ν A k,
       ap ν x δ (ax ν k A j) *
         ar ν x δ (ax ν k A j) m (σ ∘ idx.succAbove)) +
     ap ν x δ A *
       ar ν x δ A (m+1) (𝒺 σ idx (-(k:ℝ)/2-1/8)):=by
 classical
 let an:ℝ:= -(k:ℝ)/2+1/8
 let aj:ℝ:= -(k:ℝ)/2-1/8
 have hσ_lt: aj< an:=by dsimp [an,aj];linarith
 have eC:∀ j,‖δ j‖≤1/32:=fun j=>(hδ j).le
 have bD:∀ s:ℝ,(s= an ∨ s= aj)→
     s≤1/8 ∧ (∀ r:ℤ,(1/8:ℝ)≤|s-(r:ℝ)/2|):=by
   intro s hs
   refine ⟨?_,fun r=>?_⟩
   · rcases hs with rfl | rfl <;> dsimp [an,aj] <;> linarith [𝒨 (α:=ℝ) k]
   · rcases hs with rfl | rfl
     · dsimp [an]
       have hEq: -(k:ℝ)/2+1/8-(r:ℝ)/2=(((-(k:ℤ)- r:ℤ):ℝ)/2)+1/8:=by
         push_cast;ring
       rw [hEq]
       rcases le_or_gt (0:ℤ) (-(k:ℤ)- r) with hm | hm
       · have hm':(0:ℝ)≤((-(k:ℤ)- r:ℤ):ℝ):=by exact_mod_cast hm
         rw [abs_of_nonneg (by linarith)];linarith
       · have hm':((-(k:ℤ)- r:ℤ):ℝ)≤-1:=by exact_mod_cast 𝓁 hm
         rw [abs_of_nonpos (by linarith)];linarith
     · dsimp [aj]
       have hEq: -(k:ℝ)/2-1/8-(r:ℝ)/2=(((-(k:ℤ)- r:ℤ):ℝ)/2)-1/8:=by
         push_cast;ring
       rw [hEq]
       rcases le_or_gt (1:ℤ) (-(k:ℤ)- r) with hm | hm
       · have hm':(1:ℝ)≤((-(k:ℤ)- r:ℤ):ℝ):=by exact_mod_cast hm
         rw [abs_of_nonneg (by linarith)];linarith
       · have hm':((-(k:ℤ)- r:ℤ):ℝ)≤0:=by exact_mod_cast 𝓁 hm
         rw [abs_of_nonpos (by linarith)];linarith
 have cG:∀ b: Fin (m+1),σ b= an ∨ σ b= aj:=fun b=>by
   by_cases hb: b= idx
   · subst hb;exact Or.inl hσ_idx
   · obtain ⟨a,rfl⟩:=Fin.exists_succAbove_eq hb
     exact hσ_rest a
 have b4:∀ b: Fin (m+1),𝒺 σ idx aj b= an ∨ 𝒺 σ idx aj b= aj:=fun b=>by
   by_cases hb: b= idx
   · subst hb;simp
   · simp only [𝓑 hb];exact cG b
 have cM:∀ (τ: Fin (m+1)→ℝ),(∀ b,τ b= an ∨ τ b= aj)→∀ a b,|τ a-τ b|≤1/4:=by
   intro τ hτ a b
   rcases hτ a with h1 | h1 <;> rcases hτ b with h2 | h2 <;>
     simp only [h1,h2,an,aj] <;> ring_nf <;> norm_num
 have hint_σ: Integrable (fun v: Fin (m+1)→ℝ=>
     ak ν x δ A (m+1) (fun a=>(σ a:ℂ)+(v a:ℂ)* I)) volume:=
   aH ν hx δ eC A (m+1) σ
     (fun b=>(bD _ (cG b)).1)
     (fun b=>(bD _ (cG b)).2)
     (cM σ cG)
 have hint_upd: Integrable (fun v: Fin (m+1)→ℝ=>
     ak ν x δ A (m+1) (fun a=>(𝒺 σ idx aj a:ℂ)+(v a:ℂ)* I)) volume:=
   aH ν hx δ eC A (m+1) (𝒺 σ idx aj)
     (fun b=>(bD _ (b4 b)).1)
     (fun b=>(bD _ (b4 b)).2)
     (cM _ b4)
 have hmp:= MeasureTheory.volume_preserving_piFinSuccAbove (fun _: Fin (m+1)=>ℝ) idx
 have h1D:=singleShift ν hx δ hδ dP A k d5 hA_le m idx σ hσ_rest
 have hL:=unpackIntegral ν x δ A m idx σ σ (fun _=>rfl) hint_σ
 have hR:=unpackIntegral ν x δ A m idx σ (𝒺 σ idx aj)
   (fun a=>𝓑 (Fin.succAbove_ne idx a) aj σ) hint_upd
 rw [hσ_idx] at hL
 rw [𝓅] at hR
 have hint_branch:∀ j∈ av ν A k,
     Integrable (fun aw: Fin m→ℝ=>
       ak ν x δ (ax ν k A j) m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I)) volume:=by
   intro j _
   exact aH ν hx δ eC (ax ν k A j) m (σ ∘ idx.succAbove)
     (fun a=>(bD _ (hσ_rest a)).1)
     (fun a=>(bD _ (hσ_rest a)).2)
     (fun a b=>cM σ cG (idx.succAbove a) (idx.succAbove b))
 have hint_vrest_R: Integrable (fun aw: Fin m→ℝ=>
     ak ν x δ A m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I) *
     ((2*(Real.pi:ℂ))⁻¹*∫ y:ℝ,
       (x:ℂ)^((aj:ℂ)+(y:ℂ)* I)*𝒝 (1/2-((aj:ℂ)+(y:ℂ)* I)) *
       (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+((aj:ℂ)+(y:ℂ)* I))) *
       (∏ a: Fin m,ab (((aj:ℂ)+(y:ℂ)* I) -
         ((σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I))))) volume:=by
   have hint_p: Integrable (fun p:ℝ × (Fin m→ℝ)=>
       ak ν x δ A (m+1)
         (fun a=>(𝒺 σ idx aj a:ℂ) +
           (((MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) idx).symm p a:ℝ):ℂ)* I))
       (volume.prod volume):=by
     have hvol:(volume: Measure (ℝ × (Fin m→ℝ)))= volume.prod volume:=rfl
     rw [← hvol]
     exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) idx).symm.measurableEmbedding).mpr hint_upd
   have hint_outer:=hint_p.integral_prod_right.const_mul (2*(Real.pi:ℂ))⁻¹
   refine hint_outer.congr (ae_of_all _ fun aw=>?_)
   dsimp only
   rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
   refine integral_congr_ae (ae_of_all _ fun y=>?_)
   dsimp only
   have hvec:(fun a: Fin (m+1)=>
       (𝒺 σ idx aj a:ℂ) +
         (((MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) idx).symm (y,aw) a:ℝ):ℂ)* I)=
       idx.insertNth ((aj:ℂ)+(y:ℂ)* I)
         (fun a: Fin m=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I):=by
     funext a
     by_cases ha: a= idx
     · subst ha;simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
     · obtain ⟨b,rfl⟩:=Fin.exists_succAbove_eq ha
       simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
   rw [hvec,bC]
   ring
 let I_L:(Fin m→ℝ)→ℂ:=fun aw=>
   ak ν x δ A m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I) *
     ((2*(Real.pi:ℂ))⁻¹*∫ y:ℝ,
       (x:ℂ)^((an:ℂ)+(y:ℂ)* I)*𝒝 (1/2-((an:ℂ)+(y:ℂ)* I)) *
       (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+((an:ℂ)+(y:ℂ)* I))) *
       (∏ a: Fin m,ab (((an:ℂ)+(y:ℂ)* I) -
         ((σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I))))
 let I_R:(Fin m→ℝ)→ℂ:=fun aw=>
   ak ν x δ A m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I) *
     ((2*(Real.pi:ℂ))⁻¹*∫ y:ℝ,
       (x:ℂ)^((aj:ℂ)+(y:ℂ)* I)*𝒝 (1/2-((aj:ℂ)+(y:ℂ)* I)) *
       (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+((aj:ℂ)+(y:ℂ)* I))) *
       (∏ a: Fin m,ab (((aj:ℂ)+(y:ℂ)* I) -
         ((σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I))))
 have hL':ar ν x δ A (m+1) σ=((2*(Real.pi:ℂ))⁻¹^ m)*∫ aw: Fin m→ℝ,I_L aw:=hL
 have hR':ar ν x δ A (m+1) (𝒺 σ idx aj)=
     ((2*(Real.pi:ℂ))⁻¹^ m)*∫ aw: Fin m→ℝ,I_R aw:=hR
 rw [hL',hR']
 have hpw_int:∀ aw: Fin m→ℝ,
     ap ν x δ A* I_L aw=
     (∑ j∈ av ν A k,
       ap ν x δ (ax ν k A j) *
         ak ν x δ (ax ν k A j) m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I)) +
     ap ν x δ A* I_R aw:=by
   intro aw
   dsimp only [I_L,I_R]
   rw [h1D aw,mul_add,mul_add,da,da]
   congr 1
   refine bT rfl fun j hj=>?_
   have hν:ν j≤ k:=(𝒠.mp hj).2.1
   have hnot:(k-ν j)∉ A j:=(𝒠.mp hj).2.2.1
   have hAj_lt:∀ l∈ A j,ν j+ l< k:=fun l hl=>by
     have hle:=hA_le j l hl
     by_contra hge
     have heq: l= k-ν j:=by omega
     exact hnot (heq ▸ hl)
   rw [pinWeight_addOne ν x δ A k j hν hAj_lt,← du ν x δ A k j hnot]
   ring
 calc ap ν x δ A*(((2*(Real.pi:ℂ))⁻¹^ m)*∫ aw: Fin m→ℝ,I_L aw)
     = ((2*(Real.pi:ℂ))⁻¹^ m)*∫ aw: Fin m→ℝ,ap ν x δ A* I_L aw:=by
       rw [integral_const_mul];ring
   _=((2*(Real.pi:ℂ))⁻¹^ m)*∫ aw: Fin m→ℝ,
         ((∑ j∈ av ν A k,ap ν x δ (ax ν k A j) *
             ak ν x δ (ax ν k A j) m (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I)) +
          ap ν x δ A* I_R aw):=by
       congr 1;exact integral_congr_ae (ae_of_all _ hpw_int)
   _=((2*(Real.pi:ℂ))⁻¹^ m) *
         ((∑ j∈ av ν A k,ap ν x δ (ax ν k A j) *
             ∫ aw: Fin m→ℝ,ak ν x δ (ax ν k A j) m
               (fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I)) +
          ap ν x δ A*∫ aw: Fin m→ℝ,I_R aw):=by
       congr 1
       rw [integral_add
         (integrable_finsetSum _ fun j hj=>(hint_branch j hj).const_mul _)
         (hint_vrest_R.const_mul _)]
       rw [integral_finsetSum _ fun j hj=>(hint_branch j hj).const_mul _]
       simp_rw [integral_const_mul]
       rfl
   _=(∑ j∈ av ν A k,
         ap ν x δ (ax ν k A j) *
           ar ν x δ (ax ν k A j) m (σ ∘ idx.succAbove)) +
       ap ν x δ A*(((2*(Real.pi:ℂ))⁻¹^ m)*∫ aw: Fin m→ℝ,I_R aw):=by
       unfold ar
       rw [mul_add,da]
       congr 1
       · refine bT rfl fun j _=>by simp only [Function.comp_apply];ring
       · ring
def shiftOneVar_free {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖ < 1/32)
   (A: Fin N→ Finset ℕ) (k:ℕ)
   (m:ℕ) (idx: Fin (m+1)) (σ: Fin (m+1)→ℝ)
   (hσ_idx:σ idx= -(k:ℝ)/2-1/8)
   (hσ_rest:∀ a: Fin m,σ (idx.succAbove a)= -(k:ℝ)/2-1/8 ∨
     σ (idx.succAbove a)= -((k+1:ℕ):ℝ)/2+1/8):
   ar ν x δ A (m+1) σ=
     ar ν x δ A (m+1) (𝒺 σ idx (-((k+1:ℕ):ℝ)/2+1/8)):=by
 classical
 let an:ℝ:= -(k:ℝ)/2-1/8
 let aj:ℝ:= -((k+1:ℕ):ℝ)/2+1/8
 have hσ_eq: aj= -(k:ℝ)/2-3/8:=by dsimp [aj];push_cast;ring
 have hσ_lt: aj< an:=by rw [hσ_eq];dsimp [an];linarith
 have eC:∀ j,‖δ j‖≤1/32:=fun j=>(hδ j).le
 have bD:∀ s:ℝ,(s= an ∨ s= aj)→
     s≤1/8 ∧ (∀ r:ℤ,(1/8:ℝ)≤|s-(r:ℝ)/2|):=by
   intro s hs
   refine ⟨?_,fun r=>?_⟩
   · rcases hs with rfl | rfl
     · dsimp [an];linarith [𝒨 (α:=ℝ) k]
     · rw [hσ_eq];linarith [𝒨 (α:=ℝ) k]
   · rcases hs with rfl | rfl
     · dsimp [an]
       have hEq: -(k:ℝ)/2-1/8-(r:ℝ)/2=(((-(k:ℤ)- r:ℤ):ℝ)/2)-1/8:=by
         push_cast;ring
       rw [hEq]
       rcases le_or_gt (1:ℤ) (-(k:ℤ)- r) with hm | hm
       · have hm':(1:ℝ)≤((-(k:ℤ)- r:ℤ):ℝ):=by exact_mod_cast hm
         rw [abs_of_nonneg (by linarith)];linarith
       · have hm':((-(k:ℤ)- r:ℤ):ℝ)≤0:=by exact_mod_cast 𝓁 hm
         rw [abs_of_nonpos (by linarith)];linarith
     · dsimp [aj]
       have hEq: -((k+1:ℕ):ℝ)/2+1/8-(r:ℝ)/2=
           (((-((k+1:ℕ):ℤ)- r:ℤ):ℝ)/2)+1/8:=by
         push_cast;ring
       rw [hEq]
       rcases le_or_gt (0:ℤ) (-((k+1:ℕ):ℤ)- r) with hm | hm
       · have hm':(0:ℝ)≤((-((k+1:ℕ):ℤ)- r:ℤ):ℝ):=by exact_mod_cast hm
         rw [abs_of_nonneg (by linarith)];linarith
       · have hm':((-((k+1:ℕ):ℤ)- r:ℤ):ℝ)≤-1:=by exact_mod_cast 𝓁 hm
         rw [abs_of_nonpos (by linarith)];linarith
 have cG:∀ b: Fin (m+1),σ b= an ∨ σ b= aj:=fun b=>by
   by_cases hb: b= idx
   · subst hb;exact Or.inl hσ_idx
   · obtain ⟨a,rfl⟩:=Fin.exists_succAbove_eq hb;exact hσ_rest a
 have b4:∀ b: Fin (m+1),𝒺 σ idx aj b= an ∨ 𝒺 σ idx aj b= aj:=fun b=>by
   by_cases hb: b= idx
   · subst hb;simp
   · simp only [𝓑 hb];exact cG b
 have cM:∀ (τ: Fin (m+1)→ℝ),(∀ b,τ b= an ∨ τ b= aj)→∀ a b,|τ a-τ b|≤1/4:=by
   intro τ hτ a b
   rcases hτ a with h1 | h1 <;> rcases hτ b with h2 | h2 <;>
     simp [h1,h2,hσ_eq,an] <;> norm_num
 have hint_σ:=aH ν hx δ eC A (m+1) σ
   (fun b=>(bD _ (cG b)).1) (fun b=>(bD _ (cG b)).2) (cM σ cG)
 have hint_upd:=aH ν hx δ eC A (m+1) (𝒺 σ idx aj)
   (fun b=>(bD _ (b4 b)).1) (fun b=>(bD _ (b4 b)).2) (cM _ b4)
 have hL:=unpackIntegral ν x δ A m idx σ σ (fun _=>rfl) hint_σ
 have hR:=unpackIntegral ν x δ A m idx σ (𝒺 σ idx aj)
   (fun a=>𝓑 (Fin.succAbove_ne idx a) aj σ) hint_upd
 rw [hσ_idx] at hL
 rw [𝓅] at hR
 rw [hL,hR]
 congr 1
 refine integral_congr_ae (ae_of_all _ fun aw=>?_)
 dsimp only
 let aq: Fin m→ℂ:=fun a=>(σ (idx.succAbove a):ℂ)+(aw a:ℂ)* I
 let f:ℂ→ℂ:=fun z₀=>
   (x:ℂ)^z₀*𝒝 (1/2- z₀) *
     (∏ j: Fin N,ai (A j) ((ν j:ℂ)/2+δ j+ z₀)) *
     (∏ a: Fin m,ab (z₀- aq a))
 have hdiff_f:∀ z₀:ℂ,aj≤ z₀.re→ z₀.re≤ an→ z₀∉(∅:Finset ℂ)→ DifferentiableAt ℂ f z₀:=by
   intro z₀ hz2 hz1 _
   rw [hσ_eq] at hz2
   dsimp only [an] at hz1
   have hdist_z:∀ r:ℤ,(1/8:ℝ)≤|z₀.re-(r:ℝ)/2|:=fun r=>by
     have hEq: z₀.re-(r:ℝ)/2=(z₀.re+(k:ℝ)/2)+((-(k:ℤ)- r:ℤ):ℝ)/2:=by
       push_cast;ring
     rw [hEq]
     rcases le_or_gt (1:ℤ) (-(k:ℤ)- r) with hm | hm
     · have hm':(1:ℝ)≤((-(k:ℤ)- r:ℤ):ℝ):=by exact_mod_cast hm
       rw [abs_of_nonneg (by linarith)];linarith
     · have hm':((-(k:ℤ)- r:ℤ):ℝ)≤0:=by exact_mod_cast 𝓁 hm
       rw [abs_of_nonpos (by linarith)];linarith
   refine ((DifferentiableAt.mul ?_ ?_).mul ?_).mul ?_
   · exact DifferentiableAt.const_cpow differentiableAt_id (Or.inl (𝓇.mpr hx.ne'))
   · have hG: DifferentiableAt ℂ 𝒝 (1/2- z₀):=by
       refine 𝒸 _ fun r hr=>?_
       have hre:=congrArg ei hr
       simp only [Complex.sub_re,𝒾,Complex.one_re,Complex.neg_re,eW] at hre
       linarith [𝒨 (α:=ℝ) k,𝒨 (α:=ℝ) r]
     exact hG.comp (f:=fun w:ℂ=>1/2- w) z₀ (by fun_prop)
   · refine DifferentiableAt.fun_finsetProd fun j _=>?_
     have a5:|(δ j).re| < 1/32:=lt_of_le_of_lt (d2 _) (hδ j)
     refine DifferentiableAt.mul ?_ ?_
     · have hG: DifferentiableAt ℂ 𝒝 ((ν j:ℂ)/2+δ j+ z₀):=by
         refine 𝒸 _ fun r hr=>?_
         have hre:=congrArg ei hr
         simp only [𝒼,𝒾,eW,Complex.neg_re] at hre
         have hd:=hdist_z (-(ν j:ℤ)-2*(r:ℤ))
         have hval: z₀.re-((-(ν j:ℤ)-2*(r:ℤ):ℤ):ℝ)/2= -(δ j).re:=by
           push_cast;linarith
         rw [hval,abs_neg] at hd
         linarith
       exact hG.comp (f:=fun w:ℂ=>(ν j:ℂ)/2+δ j+ w) z₀ (by fun_prop)
     · refine DifferentiableAt.fun_finsetProd fun l _=>?_
       have hdist_l:∀ r:ℤ,(3/32:ℝ)≤|((ν j:ℂ)/2+δ j+ z₀+(l:ℂ)/2).re-((r:ℝ)+1/2)|:=fun r=>by
         have hd:=hdist_z (2* r+1-(ν j:ℤ)-(l:ℤ))
         have hre_l:((ν j:ℂ)/2+δ j+ z₀+(l:ℂ)/2).re-((r:ℝ)+1/2)=
             (z₀.re-((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ)/2)+(δ j).re:=by
           simp only [𝒼,𝒾,eW]
           push_cast;ring
         rw [hre_l]
         have htri:=abs_add_le
           ((z₀.re-((2* r+1-(ν j:ℤ)-(l:ℤ):ℤ):ℝ)/2)+(δ j).re) (-(δ j).re)
         simp only [add_neg_cancel_right,abs_neg] at htri
         linarith
       exact (aA (by norm_num:(0:ℝ)<3/32)
         (by norm_num) hdist_l).comp
         (f:=fun w:ℂ=>(ν j:ℂ)/2+δ j+ w+(l:ℂ)/2) z₀ (by fun_prop)
   · refine DifferentiableAt.fun_finsetProd fun a _=>?_
     have dN:|(z₀- aq a).re|≤1/4:=by
       simp only [Complex.sub_re,aq,𝒼,𝒿,Complex.mul_re,Complex.I_re,mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,add_zero]
       rcases hσ_rest a with ha | ha <;> rw [ha,abs_le]
       · constructor <;> linarith
       · push_cast;constructor <;> linarith
     have hdist_a:∀ r:ℤ,(1/4:ℝ)≤|(z₀- aq a).re-((r:ℝ)+1/2)|:=fun r=>by
       rcases le_or_gt (0:ℤ) r with hr | hr
       · have hr':(0:ℝ)≤(r:ℝ):=by exact_mod_cast hr
         rw [abs_sub_comm,abs_of_nonneg (by linarith [(abs_le.mp dN).2])]
         linarith [(abs_le.mp dN).2]
       · have hr':(r:ℝ)≤-1:=by exact_mod_cast 𝓁 hr
         rw [abs_of_nonneg (by linarith [(abs_le.mp dN).1])]
         linarith [(abs_le.mp dN).1]
     exact (aA (by norm_num:(0:ℝ)<1/4) le_rfl hdist_a).comp
       (f:=fun w:ℂ=>w- aq a) z₀ (by fun_prop)
 have htail:=cj ν hx δ eC A m hσ_lt
   (by dsimp [an];linarith [𝒨 (α:=ℝ) k])
   (by rw [hσ_eq];dsimp [an];norm_num) aq fun a=>by
     rcases hσ_rest a with ha | ha
     · simp only [aq,ha,𝒼,𝒿,Complex.mul_re,Complex.I_re,
         mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,add_zero,hσ_eq,an]
       constructor <;> linarith
     · simp only [aq,ha,𝒼,𝒿,Complex.mul_re,Complex.I_re,
         mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,add_zero,hσ_eq,an]
       push_cast;constructor <;> linarith
 have hv:=bO hσ_lt ∅ (by simp) f (fun _=>0) hdiff_f (by simp) htail
 simp only [Finset.sum_empty,zero_add] at hv
 exact congrArg (fun y=>ak ν x δ A m aq*y) hv
private def aP (an aj:ℝ) (m r:ℕ):Fin m→ℝ:=
 fun a=>if (a:ℕ)< r then aj else an
private lemma eQ (an aj:ℝ) (m:ℕ):
   aP an aj m 0= fun _=>an:=by
 funext a;simp [aP]
private lemma eP (an aj:ℝ) (m:ℕ):
   aP an aj m m= fun _=>aj:=by
 funext a;simp [aP,a.isLt]
private def dF (an aj:ℝ) (m r:ℕ) (hr: r< m):
   𝒺 (aP an aj m r) ⟨r,hr⟩ aj= aP an aj m (r+1):=by
 funext a
 by_cases ha: a=⟨r,hr⟩
 · subst ha;simp [aP]
 · rw [𝓑 ha]
   have hne:(a:ℕ)≠ r:=fun h=>ha (Fin.ext h)
   simp only [aP]
   split_ifs with h1 h2 <;> try rfl
   · omega
   · omega
private def dn (an aj:ℝ) (m r:ℕ) (hr: r< m+1):
   aP an aj (m+1) r ∘ (⟨r,hr⟩:Fin (m+1)).succAbove= aP an aj m r:=by
 funext a
 simp only [Function.comp_apply,aP,Fin.succAbove]
 by_cases h1: a.castSucc < ⟨r,hr⟩
 · have hlt:(a:ℕ)< r:=by simpa [Fin.lt_def] using h1
   simp [h1,hlt]
 · have hge: r≤(a:ℕ):=by simp [Fin.lt_def] at h1;exact h1
   have hnot1:¬ ((a:ℕ)+1< r):=by omega
   have hnot2:¬ ((a:ℕ)< r):=by omega
   simp [h1,hnot1,hnot2]
def levelShift {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖ < 1/32)
   (dP:∀ i j: Fin N,i≠ j→δ i≠δ j)
   (k:ℕ):
   ∀ (s:ℕ) (m r:ℕ) (_hs: m- r= s) (_hr: r≤ m)
     (A: Fin N→ Finset ℕ) (_hA_pv:∀ j,aO (A j))
     (_hA_le:∀ j,∀ l∈ A j,ν j+ l≤ k),
     ap ν x δ A* ar ν x δ A m (aP (-(k:ℝ)/2+1/8) (-(k:ℝ)/2-1/8) m r)=
       ∑ T∈(av ν A k).powerset.filter (fun T=>T.card≤ s),
         ((s.descFactorial T.card:ℕ):ℂ) *
           ap ν x δ (au ν k A T) *
           ar ν x δ (au ν k A T) (m- T.card) (fun _=>-(k:ℝ)/2-1/8):=by
 classical
 let an:ℝ:= -(k:ℝ)/2+1/8
 let aj:ℝ:= -(k:ℝ)/2-1/8
 intro s
 induction s with
 | zero=>
   intro m r hs hr A _ _
   have hrm: r= m:=by omega
   subst hrm
   rw [eP]
   have cp:(av ν A k).powerset.filter (fun T=>T.card≤0)={∅}:=by
     ext T
     simp only [𝒠,𝓃,Finset.mem_singleton,Nat.le_zero,Finset.card_eq_zero]
     exact ⟨fun h=>h.2,fun h=>⟨by simp [h],h⟩⟩
   rw [cp,Finset.sum_singleton,addLevel_empty]
   simp
 | succ s ih=>
   intro m r hs hr A d5 hA_le
   obtain ⟨m',rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega: m≠0)
   have hrm':r< m'+1:=by omega
   have d6:=shiftOneVar_pole ν hx δ hδ dP A k d5 hA_le m' ⟨r,hrm'⟩
     (aP an aj (m'+1) r)
     (by simp only [aP,lt_irrefl,↓reduceIte];rfl)
     (fun a=>by simp only [aP];split_ifs <;> [exact Or.inr rfl;exact Or.inl rfl])
   rw [dn,dF] at d6
   rw [d6]
   have hIH_unpin:=ih (m'+1) (r+1) (by omega) (by omega) A d5 hA_le
   have hIH_pin:∀ j∈ av ν A k,
       ap ν x δ (ax ν k A j)* ar ν x δ (ax ν k A j) m' (aP an aj m' r)=
       ∑ T'∈((av ν A k).erase j).powerset.filter (fun T'=>T'.card≤ s),
         ((s.descFactorial T'.card:ℕ):ℂ) *
           ap ν x δ (au ν k A (insert j T')) *
           ar ν x δ (au ν k A (insert j T')) (m'- T'.card) (fun _=>aj):=by
     intro j hj
     have hν:ν j≤ k:=(𝒠.mp hj).2.1
     have hnot:(k-ν j)∉ A j:=(𝒠.mp hj).2.2.1
     have hmod:(k-ν j) % 2=(A j).card % 2:=(𝒠.mp hj).2.2.2
     have hA1_pv:∀ i,aO (ax ν k A j i):=fun i=>by
       by_cases hi: i= j
       · subst hi;simp only [ax,𝓅]
         exact OMA.ad.ce (d5 i) hnot hmod
       · simp [ax,hi,d5 i]
     have hA1_le:∀ i,∀ l∈ ax ν k A j i,ν i+ l≤ k:=fun i l hl=>by
       by_cases hi: i= j
       · subst hi
         simp only [ax,𝓅,Finset.mem_insert] at hl
         rcases hl with rfl | hl'
         · omega
         · exact hA_le i l hl'
       · simp only [ax,𝓑 hi] at hl
         exact hA_le i l hl
     have h1:=ih m' r (by omega) (by omega) (ax ν k A j) hA1_pv hA1_le
     rw [el] at h1
     rw [h1]
     refine bT rfl fun T' _=>?_
     rw [addLevel_insert]
   rw [hIH_unpin,bT rfl hIH_pin]
   let term (T: Finset (Fin N)):ℂ:=
     ap ν x δ (au ν k A T) *
       ar ν x δ (au ν k A T) (m'+1- T.card) (fun _=>aj)
   let act:=av ν A k
   let S_all:=act.powerset.filter fun T=>T.card≤ s+1
   let S_old:=act.powerset.filter fun T=>T.card≤ s
   have hpin_comb:(∑ j∈ act,∑ T'∈(act.erase j).powerset.filter (fun T'=>T'.card≤ s),
         ((s.descFactorial T'.card:ℕ):ℂ) *
           ap ν x δ (au ν k A (insert j T')) *
           ar ν x δ (au ν k A (insert j T')) (m'- T'.card) (fun _=>aj))=
       ∑ T∈ S_all,((T.card* s.descFactorial (T.card-1):ℕ):ℂ)* term T:=by
     have co:∀ (j: Fin N) (T':Finset (Fin N)),T'∈(act.erase j).powerset→
         m'- T'.card= m'+1-(insert j T').card:=fun j T' hT'=>by
       have ff: j∉ T':=fun h=>(eg.mp (𝓃.mp hT' h)).1 rfl
       rw [𝒻 ff];omega
     have h1:(∑ j∈ act,∑ T'∈(act.erase j).powerset.filter (fun T'=>T'.card≤ s),
           ((s.descFactorial T'.card:ℕ):ℂ) *
             ap ν x δ (au ν k A (insert j T')) *
             ar ν x δ (au ν k A (insert j T')) (m'- T'.card) (fun _=>aj))=
         ∑ T∈ S_all,∑ j∈ T,((s.descFactorial (T.card-1):ℕ):ℂ)* term T:=by
       rw [Finset.sum_sigma',Finset.sum_sigma']
       refine Finset.sum_bij (fun p _=>⟨insert p.1 p.2,p.1⟩) ?_ ?_ ?_ ?_
       · rintro ⟨j,T'⟩ hp
         simp only [Finset.mem_sigma,S_all,𝒠,𝓃] at hp ⊢
         rcases hp with ⟨hj,hsub,hcard⟩
         have ff: j∉ T':=fun h=>(eg.mp (hsub h)).1 rfl
         refine ⟨⟨?_,?_⟩,Finset.mem_insert_self j T'⟩
         · intro i hi
           rcases Finset.mem_insert.mp hi with rfl | hi'
           · exact hj
           · exact (eg.mp (hsub hi')).2
         · rw [𝒻 ff];omega
       · rintro ⟨j₁,T₁⟩ hp₁ ⟨j₂,T₂⟩ hp₂ heq
         simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq
         rcases heq with ⟨hins,rfl⟩
         simp only [Finset.mem_sigma,𝒠,𝓃] at hp₁ hp₂
         have h1not: j₁∉ T₁:=fun h=>(eg.mp (hp₁.2.1 h)).1 rfl
         have h2not: j₁∉ T₂:=fun h=>(eg.mp (hp₂.2.1 h)).1 rfl
         have hTeq: T₁= T₂:=by
           have:=congrArg (fun U=>U.erase j₁) hins
           simpa [Finset.erase_insert h1not,Finset.erase_insert h2not] using this
         subst hTeq;rfl
       · rintro ⟨T,j⟩ hTj
         simp only [Finset.mem_sigma,𝒠,𝓃,S_all] at hTj
         rcases hTj with ⟨⟨ez,hTcard⟩,hjT⟩
         refine ⟨⟨j,T.erase j⟩,?_,?_⟩
         · simp only [Finset.mem_sigma,𝒠,𝓃]
           refine ⟨ez hjT,fun i hi=>?_,?_⟩
           · rcases eg.mp hi with ⟨hne,hiT⟩
             exact eg.mpr ⟨hne,ez hiT⟩
           · have:= Finset.card_erase_of_mem hjT;omega
         · simp [Finset.insert_erase hjT]
       · rintro ⟨j,T'⟩ hp
         simp only [Finset.mem_sigma,𝒠,𝓃] at hp
         have ff: j∉ T':=fun h=>(eg.mp (hp.2.1 h)).1 rfl
         have hcard':(insert j T').card-1= T'.card:=by
           rw [𝒻 ff];omega
         have hm_eq: m'- T'.card= m'+1-(insert j T').card:=by
           rw [𝒻 ff];omega
         dsimp only [term]
         rw [hcard',hm_eq,mul_assoc]
     rw [h1]
     refine bT rfl fun T _=>?_
     rw [Finset.sum_const,nsmul_eq_mul]
     push_cast;ring
   have hunpin_comb:(∑ T∈ S_old,((s.descFactorial T.card:ℕ):ℂ) *
         ap ν x δ (au ν k A T) *
         ar ν x δ (au ν k A T) (m'+1- T.card) (fun _=>aj))=
       ∑ T∈ S_all,((s.descFactorial T.card:ℕ):ℂ)* term T:=by
     have hsub: S_old⊆ S_all:=fun T hT=>by
       simp only [S_old,S_all,𝒠] at hT ⊢
       exact ⟨hT.1,by omega⟩
     have hrew:(∑ T∈ S_old,((s.descFactorial T.card:ℕ):ℂ) *
           ap ν x δ (au ν k A T) *
           ar ν x δ (au ν k A T) (m'+1- T.card) (fun _=>aj))=
         ∑ T∈ S_old,((s.descFactorial T.card:ℕ):ℂ)* term T:=bT rfl fun T _=>by dsimp [term];ring
     rw [hrew]
     refine Finset.sum_subset hsub fun T hT hnot=>?_
     simp only [S_old,S_all,𝒠] at hT hnot
     have hgt: s< T.card:=by
       by_contra hle;exact hnot ⟨hT.1,Nat.le_of_not_lt hle⟩
     have h0: s.descFactorial T.card=0:= Nat.descFactorial_eq_zero_iff_lt.mpr hgt
     simp [h0]
   rw [hpin_comb,hunpin_comb,← fc]
   refine bT rfl fun T _=>?_
   dsimp only [term,aj]
   by_cases hT0: T.card=0
   · simp only [hT0,zero_mul,Nat.cast_zero,zero_add,Nat.descFactorial_zero,Nat.cast_one,one_mul]
   · have hp:=er s T.card (by omega)
     have cK:((T.card* s.descFactorial (T.card-1):ℕ):ℂ) +
         ((s.descFactorial T.card:ℕ):ℂ)=(((s+1).descFactorial T.card:ℕ):ℂ):=by
       exact_mod_cast hp
     linear_combination (ap ν x δ (au ν k A T) *
       ar ν x δ (au ν k A T) (m'+1- T.card) (fun _=>aj))* cK
def poleFreeShift {N:ℕ} (ν: Fin N→ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖ < 1/32)
   (A: Fin N→ Finset ℕ) (k m:ℕ):
   ar ν x δ A m (fun _=>-(k:ℝ)/2-1/8)=
     ar ν x δ A m (fun _=>-((k+1:ℕ):ℝ)/2+1/8):=by
 let an:ℝ:= -(k:ℝ)/2-1/8
 let aj:ℝ:= -((k+1:ℕ):ℝ)/2+1/8
 have d6:∀ r≤ m,
     ar ν x δ A m (aP an aj m 0)= ar ν x δ A m (aP an aj m r):=by
   intro r hr
   induction r with
   | zero=>rfl
   | succ r ih=>
     rw [ih (by omega)]
     obtain ⟨m',hm'⟩:= Nat.exists_eq_succ_of_ne_zero (by omega: m≠0)
     subst hm'
     have h1:=shiftOneVar_free ν hx δ hδ A k m' ⟨r,hr⟩ (aP an aj (m'+1) r)
       (by simp only [aP,lt_irrefl,↓reduceIte];rfl)
       (fun a=>by simp only [aP];split_ifs <;> [exact Or.inr rfl;exact Or.inl rfl])
     rw [dF] at h1
     exact h1
 have hfin:=d6 m le_rfl
 rw [eQ,eP] at hfin
 exact hfin
def fullShift {N:ℕ} (ν: Fin N→ℕ) (n:ℕ) {x:ℝ} (hx:0< x)
   (δ: Fin N→ℂ) (hδ:∀ j,‖δ j‖ < 1/32)
   (dP:∀ i j: Fin N,i≠ j→δ i≠δ j):
   ∀ K:ℕ,
     ar ν x δ (fun _=>∅) n (fun _=>(1:ℝ)/8)=
       ∑ A∈ aT ν n (K+1),
         ((n.descFactorial (af A):ℕ):ℂ) *
           ap ν x δ A *
           ar ν x δ A (n- af A) (fun _=>-(K:ℝ)/2-1/8):=by
 classical
 have hstep_sum:∀ k:ℕ,
     (∑ A∈ aT ν n k,
       ((n.descFactorial (af A):ℕ):ℂ) *
         ap ν x δ A *
         ar ν x δ A (n- af A) (fun _=>-(k:ℝ)/2+1/8))=
     ∑ A'∈ aT ν n (k+1),
       ((n.descFactorial (af A'):ℕ):ℂ) *
         ap ν x δ A' *
         ar ν x δ A' (n- af A') (fun _=>-(k:ℝ)/2-1/8):=by
   intro k
   have hexpand:∀ A∈ aT ν n k,
       ((n.descFactorial (af A):ℕ):ℂ) *
         ap ν x δ A *
         ar ν x δ A (n- af A) (fun _=>-(k:ℝ)/2+1/8)=
       ∑ T∈(av ν A k).powerset.filter (fun T=>T.card≤ n- af A),
         ((n.descFactorial (af (au ν k A T)):ℕ):ℂ) *
           ap ν x δ (au ν k A T) *
           ar ν x δ (au ν k A T) (n- af (au ν k A T)) (fun _=>-(k:ℝ)/2-1/8):=by
     intro A hA
     rcases (aJ ν n k A).mp hA with ⟨hA_sub,hA_ppv,hA_card⟩
     have d5:∀ j,aO (A j):=fun j=>bf (hA_ppv j)
     have hA_le:∀ j,∀ l∈ A j,ν j+ l≤ k:=fun j l hl=>by
       have:=bl.mp (hA_sub j hl);omega
     have hls:=levelShift ν hx δ hδ dP k (n- af A) (n- af A) 0 (by omega)
       (Nat.zero_le _) A d5 hA_le
     rw [eQ] at hls
     calc ((n.descFactorial (af A):ℕ):ℂ)* ap ν x δ A *
           ar ν x δ A (n- af A) (fun _=>-(k:ℝ)/2+1/8)
         = ((n.descFactorial (af A):ℕ):ℂ) *
           (ap ν x δ A* ar ν x δ A (n- af A) (fun _=>-(k:ℝ)/2+1/8)):=by ring
       _=((n.descFactorial (af A):ℕ):ℂ) *
           ∑ T∈(av ν A k).powerset.filter (fun T=>T.card≤ n- af A),
             (((n- af A).descFactorial T.card:ℕ):ℂ) *
               ap ν x δ (au ν k A T) *
               ar ν x δ (au ν k A T) (n- af A- T.card) (fun _=>-(k:ℝ)/2-1/8):=by
           rw [hls]
       _=∑ T∈(av ν A k).powerset.filter (fun T=>T.card≤ n- af A),
             ((n.descFactorial (af (au ν k A T)):ℕ):ℂ) *
               ap ν x δ (au ν k A T) *
               ar ν x δ (au ν k A T) (n- af (au ν k A T)) (fun _=>-(k:ℝ)/2-1/8):=by
           rw [da]
           refine bT rfl fun T hT=>?_
           have ez: T⊆ av ν A k:=𝓃.mp (𝒠.mp hT).1
           have hnot:∀ j∈ T,(k-ν j)∉ A j:=fun j hj=>(𝒠.mp (ez hj)).2.2.1
           have htc:=cE ν k A T hnot
           rw [htc,Nat.sub_add_eq]
           have hdf:((n.descFactorial (af A):ℕ):ℂ) *
               (((n- af A).descFactorial T.card:ℕ):ℂ)=
               ((n.descFactorial (af A+ T.card):ℕ):ℂ):=by
             exact_mod_cast cw n (af A) T.card
           linear_combination (ap ν x δ (au ν k A T) *
             ar ν x δ (au ν k A T) (n- af A- T.card) (fun _=>-(k:ℝ)/2-1/8))* hdf
   rw [bT rfl hexpand,Finset.sum_sigma']
   refine Finset.sum_bij (fun p _=>au ν k p.1 p.2) ?_ ?_ ?_ (fun _ _=>rfl)
   · rintro ⟨A,T⟩ hp
     simp only [Finset.mem_sigma,𝒠,𝓃] at hp
     rcases hp with ⟨hA,ez,hTcard⟩
     rcases (aJ ν n k A).mp hA with ⟨hA_sub,hA_ppv,hA_card⟩
     have hnot:∀ j∈ T,(k-ν j)∉ A j:=fun j hj=>(𝒠.mp (ez hj)).2.2.1
     rw [aJ]
     refine ⟨fun j=>?_,fun j=>?_,?_⟩
     · intro l hl
       simp only [au] at hl
       split_ifs at hl with hj
       · have hν:ν j≤ k:=(𝒠.mp (ez hj)).2.1
         rcases Finset.mem_insert.mp hl with rfl | hl'
         · exact bl.mpr (by omega)
         · have:=bl.mp (hA_sub j hl');exact bl.mpr (by omega)
       · have:=bl.mp (hA_sub j hl);exact bl.mpr (by omega)
     · simp only [au]
       split_ifs with hj
       · have hact:=(𝒠.mp (ez hj)).2
         exact dl (hA_ppv j)
           (fun a ha=>by have:=bl.mp (hA_sub j ha);omega) hact.2.2
       · exact hA_ppv j
     · rw [cE ν k A T hnot];omega
   · rintro ⟨A₁,T₁⟩ hp₁ ⟨A₂,T₂⟩ hp₂ heq
     simp only [Finset.mem_sigma,𝒠,𝓃] at hp₁ hp₂
     rcases (aJ ν n k A₁).mp hp₁.1 with ⟨hsub₁,_,_⟩
     rcases (aJ ν n k A₂).mp hp₂.1 with ⟨hsub₂,_,_⟩
     have hA_eq: A₁= A₂:=by
       funext j;ext l
       have hj:=congrFun heq j
       have hmem:= Finset.ext_iff.mp hj l
       simp only [au] at hmem
       constructor
       · intro hl1
         have hlt1: l< k-ν j:=bl.mp (hsub₁ j hl1)
         have h1: l∈(if j∈ T₁ then insert (k-ν j) (A₁ j) else A₁ j):=by
           split_ifs <;> [exact Finset.mem_insert_of_mem hl1;exact hl1]
         have h2:=hmem.mp h1
         split_ifs at h2 with hj2
         · rcases Finset.mem_insert.mp h2 with rfl | hl2
           · omega
           · exact hl2
         · exact h2
       · intro hl2
         have hlt2: l< k-ν j:=bl.mp (hsub₂ j hl2)
         have h2: l∈(if j∈ T₂ then insert (k-ν j) (A₂ j) else A₂ j):=by
           split_ifs <;> [exact Finset.mem_insert_of_mem hl2;exact hl2]
         have h1:=hmem.mpr h2
         split_ifs at h1 with hj1
         · rcases Finset.mem_insert.mp h1 with rfl | hl1
           · omega
           · exact hl1
         · exact h1
     subst hA_eq
     have hT_eq: T₁= T₂:=by
       ext j
       have hj:=congrFun heq j
       have hmem:= Finset.ext_iff.mp hj (k-ν j)
       simp only [au] at hmem
       have hnotA:(k-ν j)∉ A₁ j:=fun h=>by
         have:=bl.mp (hsub₁ j h);omega
       by_cases h1: j∈ T₁ <;> by_cases h2: j∈ T₂ <;> simp [h1,h2,hnotA] at hmem ⊢
     subst hT_eq;rfl
   · intro A' hA'
     rcases (aJ ν n (k+1) A').mp hA' with ⟨hA'_sub,hA'_ppv,hA'_card⟩
     let A: Fin N→ Finset ℕ:=fun j=>(A' j).filter (· < k-ν j)
     let T: Finset (Fin N):=am.filter fun j=>ν j≤ k ∧ (k-ν j)∈ A' j
     have dO: au ν k A T= A':=by
       funext j;ext l
       simp only [au,T,A,𝒠,aY,true_and]
       by_cases hj:ν j≤ k ∧ (k-ν j)∈ A' j
       · rw [if_pos hj,Finset.mem_insert,𝒠]
         constructor
         · rintro (rfl | ⟨hl,_⟩)
           · exact hj.2
           · exact hl
         · intro hl
           have hlt':l< k+1-ν j:=bl.mp (hA'_sub j hl)
           by_cases heq: l= k-ν j
           · exact Or.inl heq
           · exact Or.inr ⟨hl,by omega⟩
       · rw [if_neg hj,𝒠]
         constructor
         · exact fun h=>h.1
         · intro hl
           have hlt':l< k+1-ν j:=bl.mp (hA'_sub j hl)
           refine ⟨hl,?_⟩
           by_contra hge
           have hν:ν j≤ k:=by omega
           have heq: l= k-ν j:=by omega
           exact hj ⟨hν,heq ▸ hl⟩
     have ez: T⊆ av ν A k:=by
       intro j hj
       rcases (𝒠.mp hj).2 with ⟨hν,hmem⟩
       simp only [av,𝒠,aY,true_and]
       have hnot:(k-ν j)∉ A j:=by simp [A]
       have hA'_eq: A' j= insert (k-ν j) (A j):=by
         have:=congrFun dO j
         simpa [au,hj] using this.symm
       have hAj_pv: aO (A j):=hA'_ppv j (k-ν j)
       have hA'j_pv: aO (insert (k-ν j) (A j)):=by
         rw [← hA'_eq];exact bf (hA'_ppv j)
       exact ⟨hν,hnot,dS hnot hAj_pv hA'j_pv⟩
     have hnot:∀ j∈ T,(k-ν j)∉ A j:=fun j hj=>(𝒠.mp (ez hj)).2.2.1
     have htc: af A+ T.card= af A':=by
       rw [← cE ν k A T hnot,dO]
     refine ⟨⟨A,T⟩,?_,dO⟩
     simp only [Finset.mem_sigma,𝒠,𝓃]
     refine ⟨?_,ez,by omega⟩
     rw [aJ]
     exact ⟨fun j l hl=>bl.mpr (𝒠.mp hl).2,
       fun j=>cW (hA'_ppv j) (k-ν j),by omega⟩
 intro K
 induction K with
 | zero=>
   have h0:=hstep_sum 0
   rw [ReachStates_zero,Finset.sum_singleton] at h0
   have htc0: af (fun _: Fin N=>(∅:Finset ℕ))=0:=by simp [af]
   rw [htc0,Nat.sub_zero,Nat.descFactorial_zero,Nat.cast_one,one_mul,pinWeight_empty,one_mul] at h0
   simpa using h0
 | succ K ih=>
   rw [ih,← hstep_sum (K+1)]
   refine bT rfl fun A _=>?_
   rw [poleFreeShift ν hx δ hδ A K (n- af A)]
end OMA.bZ
namespace OMA.bV
open OMA.S_arxiv_2611_22414 OMA.aC
open OMA.bc OMA.bZ
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology
def bX {N:ℕ} {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
   {u:ℂ} (hu:‖u‖=1) (i j: Fin N) (hij: i≠ j) (r:ℤ):
   aa x u i- aa x u j≠(r:ℂ)/2:=by
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 intro heq
 by_cases hr0: r=0
 · subst hr0
   have hge:=bF hx1 hu hij
   rw [heq] at hge
   simp only [Int.cast_zero,zero_div,norm_zero] at hge
   have a7:0 < 𝒧 x:= Real.log_pos hx1
   linarith [inv_pos.mpr a7]
 · have hlt:=bG hx hu.le i j
   rw [heq,norm_div,Complex.norm_intCast,Complex.norm_ofNat] at hlt
   have hr1:(1:ℝ)≤|(r:ℝ)|:=by
     have:(1:ℤ)≤|r|:= Int.one_le_abs hr0
     exact_mod_cast this
   linarith
def ec {N:ℕ} (ν: Fin N→ℕ) (n:ℕ) {x:ℝ}
   (hx: bq (64*((N:ℝ)+1))< x):
   DiffContOnCl ℂ (fun u:ℂ=>ar ν x (aa x u) (fun _=>∅) n (fun _=>(1:ℝ)/8))
     (Metric.ball 0 1):=by
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hx0:0< x:=by linarith
 let g (u:ℂ) (v: Fin n→ℝ):ℂ:=
   ak ν x (aa x u) (fun _=>∅) n (fun a=>(((1:ℝ)/8:ℝ):ℂ)+(v a:ℂ)* I)
 have eE:∀ a: Fin n,((1:ℝ)/8)≤1/8 ∧
     ∀ r:ℤ,(1/8:ℝ)≤|(1/8:ℝ)-(r:ℝ)/2|:=fun _=>by
   refine ⟨le_rfl,fun r=>?_⟩
   rcases le_or_gt (1:ℤ) r with hr | hr
   · have hr':(1:ℝ)≤(r:ℝ):=by exact_mod_cast hr
     rw [abs_of_nonpos (by linarith)];linarith
   · have hr':(r:ℝ)≤0:=by exact_mod_cast 𝓁 hr
     rw [abs_of_nonneg (by linarith)];linarith
 obtain ⟨C,hC,hbd⟩:=bx ν (fun _=>∅) n 1 le_rfl
 have hg_bd:∀ u∈ Metric.ball (0:ℂ) 2,∀ v: Fin n→ℝ,
     ‖g u v‖≤(C* x^((n:ℝ)/8))*∏ a: Fin n,(1+(v a)^2)⁻¹:=by
   intro u hu v
   have hu2:‖u‖≤2:=(by simpa [Metric.mem_ball,dist_zero_right] using hu:‖u‖ < 2).le
   have h1:=hbd hx0 (aa x u) (fun j=>(aZ hx hu2 j).le) (fun _=>1/8)
     (fun _=>⟨by norm_num,le_rfl⟩) (fun a=>(eE a).2) (fun _ _=>by norm_num) v
   have hprod_x:(∏ _a: Fin n,x^((1:ℝ)/8))= x^((n:ℝ)/8):=by
     rw [ef,𝓐,𝓄,← Real.rpow_mul_natCast hx0.le]
     congr 1;ring
   rw [hprod_x] at h1
   exact h1
 have dc:∀ v: Fin n→ℝ,DifferentiableOn ℂ (fun u=>g u v) (Metric.ball 0 2):=by
   intro v u hu
   have hu2:‖u‖≤2:=(by simpa [Metric.mem_ball,dist_zero_right] using hu:‖u‖ < 2).le
   refine DifferentiableAt.differentiableWithinAt ?_
   unfold g ak
   refine DifferentiableAt.mul ?_ (differentiableAt_const _)
   refine DifferentiableAt.fun_finsetProd fun a _=>DifferentiableAt.const_mul ?_ _
   refine DifferentiableAt.fun_finsetProd fun j _=>?_
   have hP_eq:(fun w:ℂ=>ai (∅:Finset ℕ) ((ν j:ℂ)/2+ aa x w j+((((1:ℝ)/8:ℝ):ℂ)+(v a:ℂ)* I)))=
       fun w:ℂ=>𝒝 ((ν j:ℂ)/2+ aa x w j+((((1:ℝ)/8:ℝ):ℂ)+(v a:ℂ)* I)):=by
     funext w;simp [ai,OMA.ad.b0]
   rw [hP_eq]
   have hG: DifferentiableAt ℂ 𝒝 ((ν j:ℂ)/2+ aa x u j+((((1:ℝ)/8:ℝ):ℂ)+(v a:ℂ)* I)):=by
     refine 𝒸 _ fun r hr=>?_
     have hre:=congrArg ei hr
     have a5:|(aa x u j).re| < 1/32:=
       lt_of_le_of_lt (d2 _) (aZ hx hu2 j)
     simp only [𝒼,𝒾,eW,𝒿,Complex.mul_re,Complex.I_re,mul_zero,𝓌,Complex.I_im,mul_one,sub_zero,add_zero,Complex.neg_re] at hre
     linarith [(abs_lt.mp a5).1,𝒨 (α:=ℝ) (ν j),𝒨 (α:=ℝ) r]
   exact hG.comp (f:=fun w:ℂ=>(ν j:ℂ)/2+ aa x w j+((((1:ℝ)/8:ℝ):ℂ)+(v a:ℂ)* I))
     u (by unfold aa;fun_prop)
 have hInt_diff: DifferentiableOn ℂ (fun u:ℂ=>∫ v: Fin n→ℝ,g u v) (Metric.ball 0 (3/2)):=by
   intro u₀ hu₀
   refine DifferentiableAt.differentiableWithinAt ?_
   have hu₀_norm:‖u₀‖ < 3/2:=by simpa [Metric.mem_ball,dist_zero_right] using hu₀
   let s: Set ℂ:=Metric.ball u₀ (1/4)
   have hs_mem: s∈𝓝 u₀:=Metric.ball_mem_nhds u₀ (by norm_num)
   have hs_sub:∀ u∈ s,Metric.closedBall u (1/4)⊆ Metric.ball (0:ℂ) 2:=by
     intro u hu ζ hζ
     rw [Metric.mem_ball,dist_zero_right]
     rw [Metric.mem_ball,dist_eq_norm] at hu
     rw [Metric.mem_closedBall,dist_eq_norm] at hζ
     calc ‖ζ‖=‖(ζ- u)+(u- u₀)+ u₀‖:=by congr 1;ring
       _≤‖ζ- u‖+‖u- u₀‖+‖u₀‖:=(norm_add_le _ _).trans (by gcongr;exact norm_add_le _ _)
       _<1/4+1/4+3/2:=by linarith
       _=2:=by norm_num
   have hmeas_g:∀ u∈ Metric.ball (0:ℂ) 2,AEStronglyMeasurable (g u) volume:=by
     intro u hu
     have hu2:‖u‖≤2:=(by simpa [Metric.mem_ball,dist_zero_right] using hu:‖u‖ < 2).le
     exact (bs ν hx0 (aa x u)
       (fun j=>(aZ hx hu2 j).le) (fun _=>∅) n (fun _=>(1:ℝ)/8)
       (fun a=>(eE a).1) (fun a=>(eE a).2) (fun _ _=>by norm_num)).aestronglyMeasurable
   have hmeas_ev:∀ᶠ u in 𝓝 u₀,AEStronglyMeasurable (g u) volume:=by
     filter_upwards [hs_mem] with u hu
     exact hmeas_g u (hs_sub u hu (Metric.mem_closedBall_self (by norm_num)))
   have hint_u₀: Integrable (g u₀) volume:=by
     exact aH ν hx0 (aa x u₀)
       (fun j=>(aZ hx (by linarith) j).le) (fun _=>∅) n (fun _=>(1:ℝ)/8)
       (fun a=>(eE a).1) (fun a=>(eE a).2) (fun _ _=>by norm_num)
   let F' (u:ℂ) (v: Fin n→ℝ):ℂ:=deriv (fun w=>g w v) u
   have hmeas_F':AEStronglyMeasurable (F' u₀) volume:=by
     let seq (k:ℕ) (v: Fin n→ℝ):ℂ:=
       (g (u₀+((k+5:ℕ):ℂ)⁻¹) v- g u₀ v)*((k+5:ℕ):ℂ)
     have hseq_meas:∀ k:ℕ,AEStronglyMeasurable (seq k) volume:=fun k=>by
       have hk_mem: u₀+((k+5:ℕ):ℂ)⁻¹∈ Metric.ball (0:ℂ) 2:=by
         rw [Metric.mem_ball,dist_zero_right]
         have hinv:‖(((k+5:ℕ):ℂ)⁻¹)‖≤1/5:=by
           rw [norm_inv,Complex.norm_natCast]
           have:(5:ℝ)≤(k+5:ℕ):=by exact_mod_cast (show 5≤ k+5 by omega)
           exact (inv_anti₀ (by norm_num) this).trans_eq (by norm_num)
         calc ‖u₀+((k+5:ℕ):ℂ)⁻¹‖≤‖u₀‖+‖(((k+5:ℕ):ℂ)⁻¹)‖:=norm_add_le _ _
           _<3/2+1/5:=by linarith
           _<2:=by norm_num
       exact ((hmeas_g _ hk_mem).sub (hmeas_g u₀ (by rw [Metric.mem_ball,dist_zero_right];linarith))).mul_const _
     refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (ae_of_all _ fun v=>?_)
     have hhd: HasDerivAt (fun w=>g w v) (F' u₀ v) u₀:=
       ((dc v).differentiableAt (Metric.isOpen_ball.mem_nhds (by
         rw [Metric.mem_ball,dist_zero_right];linarith))).hasDerivAt
     have hslope:=hasDerivAt_iff_tendsto_slope.mp hhd
     have htend: Tendsto (fun k:ℕ=>u₀+((k+5:ℕ):ℂ)⁻¹) atTop (𝓝[≠] u₀):=by
       rw [tendsto_nhdsWithin_iff]
       refine ⟨?_,Filter.Eventually.of_forall fun k=>?_⟩
       · have h0: Tendsto (fun k:ℕ=>(((k+5:ℕ):ℝ)⁻¹:ℂ)) atTop (𝓝 (0:ℂ)):=by
           have hr: Tendsto (fun k:ℕ=>((k+5:ℕ):ℝ)⁻¹) atTop (𝓝 (0:ℝ)):=
             tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 5))
           simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
         simpa using (tendsto_const_nhds (x:=u₀)).add (h0.congr fun k=>by push_cast;rfl)
       · simp only [Set.mem_compl_singleton_iff,ne_eq,add_eq_left,inv_eq_zero,Nat.cast_eq_zero];omega
     refine (hslope.comp htend).congr fun k=>?_
     simp only [Function.comp_apply,slope,vsub_eq_sub,add_sub_cancel_left,smul_eq_mul,inv_inv,seq]
     ring
   let bound (v: Fin n→ℝ):ℝ:=(4* C* x^((n:ℝ)/8))*∏ a: Fin n,(1+(v a)^2)⁻¹
   have hbound_int: Integrable bound volume:=by
     refine Integrable.const_mul ?_ _
     rw [MeasureTheory.volume_pi]
     exact MeasureTheory.Integrable.fintype_prod fun _=>integrable_inv_one_add_sq
   have hF'_le:∀ᵐ v ∂volume,∀ u∈ s,‖F' u v‖≤ bound v:=ae_of_all _ fun v u hu=>by
     have hdc: DiffContOnCl ℂ (fun w=>g w v) (Metric.ball u (1/4)):=by
       have hsub_cl:=hs_sub u hu
       refine ⟨(dc v).mono (Metric.ball_subset_closedBall.trans hsub_cl),
         (dc v).continuousOn.mono (by rw [closure_ball u (by norm_num)];exact hsub_cl)⟩
     have h1:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ)<1/4)
       hdc fun ζ hζ=>hg_bd ζ (hs_sub u hu (Metric.sphere_subset_closedBall hζ)) v
     calc ‖F' u v‖≤((C* x^((n:ℝ)/8))*∏ a: Fin n,(1+(v a)^2)⁻¹)/(1/4):=h1
       _= bound v:=by dsimp [bound];ring
   have hF'_deriv:∀ᵐ v ∂volume,∀ u∈ s,HasDerivAt (fun w=>g w v) (F' u v) u:=
     ae_of_all _ fun v u hu=>
       ((dc v).differentiableAt (Metric.isOpen_ball.mem_nhds
         (hs_sub u hu (Metric.mem_closedBall_self (by norm_num))))).hasDerivAt
   exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hmeas_ev hint_u₀ hmeas_F'
     hF'_le hbound_int hF'_deriv).2.differentiableAt
 have hsub: Metric.closedBall (0:ℂ) 1⊆ Metric.ball (0:ℂ) (3/2):=
   Metric.closedBall_subset_ball (by norm_num)
 have hM_diff: DifferentiableOn ℂ
     (fun u:ℂ=>ar ν x (aa x u) (fun _=>∅) n (fun _=>(1:ℝ)/8))
     (Metric.ball 0 (3/2)):=by
   unfold ar
   exact hInt_diff.const_mul _
 exact ⟨hM_diff.mono (Metric.ball_subset_closedBall.trans hsub),
   hM_diff.continuousOn.mono (by rw [closure_ball (0:ℂ) one_ne_zero];exact hsub)⟩
def bJ {N:ℕ} (ν: Fin N→ℕ) (L:ℕ) (S: Finset (Fin N)) (j: Fin N):ℕ:=
 if j∈ S then L+1-ν j else L-ν j
def az {N:ℕ} (ν: Fin N→ℕ) (L:ℕ) (S: Finset (Fin N)) (j: Fin N):Finset ℕ:=al (bJ ν L S j)
def levelsBelow_succ {N:ℕ} (ν: Fin N→ℕ) (L:ℕ):
   levelsBelow ν (L+1)= levelsBelow ν L+ shellSize ν L:=by
 unfold levelsBelow shellSize
 have hpart:∀ j: Fin N,L+1-ν j=(L-ν j)+(if ν j≤ L then 1 else 0):=fun j=>by
   split_ifs <;> omega
 simp_rw [hpart,fc]
 simp
def b6 {N n L:ℕ} {ν: Fin N→ℕ}
   (hlo: levelsBelow ν L< n) (_hhi: n≤ levelsBelow ν (L+1))
   {S: Finset (Fin N)}
   (hS: S∈(am.filter (fun j: Fin N=>ν j≤ L)).powersetCard (n- levelsBelow ν L)):
   (∑ j: Fin N,bJ ν L S j)= n ∧
   (∀ j: Fin N,L-ν j≤ bJ ν L S j ∧ bJ ν L S j≤ L+1-ν j) ∧
   az ν L S∈ aT ν n (L+1) ∧
   af (az ν L S)= n:=by
 rcases 𝒷.mp hS with ⟨hSsub,hScard⟩
 have hocc:∀ j: Fin N,bJ ν L S j=(L-ν j)+(if j∈ S then 1 else 0):=fun j=>by
   unfold bJ
   split_ifs with hj
   · have hν:ν j≤ L:=(𝒠.mp (hSsub hj)).2
     omega
   · omega
 have hsum:(∑ j: Fin N,bJ ν L S j)= n:=by
   simp_rw [hocc,fc]
   change levelsBelow ν L+(∑ j: Fin N,if j∈ S then 1 else 0)= n
   simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]
   omega
 have bt:∀ j: Fin N,L-ν j≤ bJ ν L S j ∧ bJ ν L S j≤ L+1-ν j:=fun j=>by
   unfold bJ;split_ifs <;> omega
 have htc: af (az ν L S)= n:=by
   unfold af az
   simpa only [Finset.card_range] using hsum
 have hmem: az ν L S∈ aT ν n (L+1):=by
   rw [aJ]
   refine ⟨fun j=>Finset.range_mono (bt j).2,fun j=>ck _,htc.le⟩
 exact ⟨hsum,bt,hmem,htc⟩
def bn {N n L:ℕ} {ν e: Fin N→ℕ}
   (he:∑ j,e j= n) (hlo: levelsBelow ν L< n) (_hhi: n≤ levelsBelow ν (L+1))
   (bt:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j)
   {A: Fin N→ Finset ℕ} (hA: A∈ aT ν n (L+1)):
   let Emin:ℕ:=∑ j,∑ l∈ al (e j),(ν j+ l)
   Emin≤ ay ν A+(n- af A)* L ∧
   (af A= n→ ay ν A= Emin→
     ∃ S∈(am.filter (fun j: Fin N=>ν j≤ L)).powersetCard (n- levelsBelow ν L),
       A= az ν L S):=by
 classical
 dsimp only
 rcases (aJ ν n (L+1) A).mp hA with ⟨hA_sub,_,hA_card⟩
 have hbalance:∀ B: Fin N→ Finset ℕ,(∀ j,B j⊆ al (L+1-ν j))→ af B≤ n→
     ay ν B+(n- af B)* L+(∑ j: Fin N,∑ l∈ B j,(L-(ν j+ l)))= n* L:=by
   intro B hB_sub hB_card
   have hsum1: ay ν B+(∑ j: Fin N,∑ l∈ B j,(L-(ν j+ l)))= af B* L:=by
     unfold ay af
     rw [← fc,Finset.sum_mul]
     refine bT rfl fun j _=>?_
     rw [← fc]
     have hconst:∀ l∈ B j,(ν j+ l)+(L-(ν j+ l))= L:=fun l hl=>by
       have:=bl.mp (hB_sub j hl);omega
     rw [bT rfl hconst,Finset.sum_const,smul_eq_mul]
   have h2: af B* L+(n- af B)* L= n* L:=by
     rw [← add_mul,Nat.add_sub_of_le hB_card]
   omega
 have hEmin_bal:(∑ j,∑ l∈ al (e j),(ν j+ l)) +
     (∑ j: Fin N,∑ l∈ al (L-ν j),(L-(ν j+ l)))= n* L:=by
   have hb:=hbalance (fun j=>al (e j)) (fun j=>Finset.range_mono (bt j).2)
     (by simp [af,he])
   have htc: af (fun j=>al (e j))= n:=by simp [af,he]
   rw [htc,Nat.sub_self,zero_mul,add_zero] at hb
   have hdrop:∀ j: Fin N,(∑ l∈ al (e j),(L-(ν j+ l)))=
       ∑ l∈ al (L-ν j),(L-(ν j+ l)):=fun j=>by
     symm
     refine Finset.sum_subset (Finset.range_mono (bt j).1) fun l hl hnot=>?_
     have h1:=bl.mp hl
     have h2:=(bt j).2
     rw [bl] at hnot
     omega
   simpa [ay,hdrop] using hb
 have hA_bal:=hbalance A hA_sub hA_card
 have hdef_le:∀ j: Fin N,(∑ l∈ A j,(L-(ν j+ l)))≤
     ∑ l∈ al (L-ν j),(L-(ν j+ l)):=fun j=>by
   have cp:(∑ l∈ A j,(L-(ν j+ l)))=
       ∑ l∈(A j).filter (· < L-ν j),(L-(ν j+ l)):=by
     symm
     refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot=>?_
     have h1:=bl.mp (hA_sub j hl)
     simp only [𝒠,hl,true_and] at hnot
     omega
   rw [cp]
   refine Finset.sum_le_sum_of_subset fun l hl=>bl.mpr (𝒠.mp hl).2
 have hsum_def_le:(∑ j: Fin N,∑ l∈ A j,(L-(ν j+ l)))≤
     ∑ j: Fin N,∑ l∈ al (L-ν j),(L-(ν j+ l)):= Finset.sum_le_sum fun j _=>hdef_le j
 refine ⟨by omega,fun co henergy_eq=>?_⟩
 have hsum_def_eq:(∑ j: Fin N,∑ l∈ A j,(L-(ν j+ l)))=
     ∑ j: Fin N,∑ l∈ al (L-ν j),(L-(ν j+ l)):=by
   rw [co,Nat.sub_self,zero_mul,add_zero,henergy_eq] at hA_bal
   omega
 have hper_eq:∀ j: Fin N,(∑ l∈ A j,(L-(ν j+ l)))=
     ∑ l∈ al (L-ν j),(L-(ν j+ l)):=fun j=>
   (Finset.sum_eq_sum_iff_of_le (fun i _=>hdef_le i)).mp hsum_def_eq j (aY j)
 have hbelow_sub:∀ j: Fin N,al (L-ν j)⊆ A j:=by
   intro j l hl
   by_contra hnot
   have hfilt_sub:(A j).filter (· < L-ν j)⊆(al (L-ν j)).erase l:=by
     intro a ha
     rcases 𝒠.mp ha with ⟨haA,halt⟩
     exact eg.mpr ⟨fun h=>hnot (h ▸ haA),bl.mpr halt⟩
   have hlt_l:0< L-(ν j+ l):=by have:=bl.mp hl;omega
   have h1:(∑ a∈ A j,(L-(ν j+ a)))≤∑ a∈(al (L-ν j)).erase l,(L-(ν j+ a)):=by
     have cp:(∑ a∈ A j,(L-(ν j+ a)))=
         ∑ a∈(A j).filter (· < L-ν j),(L-(ν j+ a)):=by
       symm
       refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnota=>?_
       have:=bl.mp (hA_sub j ha)
       simp only [𝒠,ha,true_and] at hnota
       omega
     rw [cp]
     exact Finset.sum_le_sum_of_subset hfilt_sub
   have h2:= Finset.add_sum_erase (al (L-ν j)) (fun a=>L-(ν j+ a)) hl
   have h3:=hper_eq j
   omega
 let S: Finset (Fin N):=am.filter fun j=>ν j≤ L ∧ (L-ν j)∈ A j
 have hA_eq: A= az ν L S:=by
   funext j;ext l
   simp only [az,bJ,S,𝒠,aY,true_and]
   by_cases hj:ν j≤ L ∧ (L-ν j)∈ A j
   · rw [if_pos hj,bl]
     constructor
     · intro hl;exact bl.mp (hA_sub j hl)
     · intro hlt
       by_cases heq: l= L-ν j
       · exact heq ▸ hj.2
       · exact hbelow_sub j (bl.mpr (by omega))
   · rw [if_neg hj,bl]
     constructor
     · intro hl
       have hlt:=bl.mp (hA_sub j hl)
       by_contra hge
       have hν:ν j≤ L:=by omega
       have heq: l= L-ν j:=by omega
       exact hj ⟨hν,heq ▸ hl⟩
     · intro hlt;exact hbelow_sub j (bl.mpr hlt)
 refine ⟨S,?_,hA_eq⟩
 rw [𝒷]
 refine ⟨fun j hj=>𝒠.mpr ⟨aY _,(𝒠.mp hj).2.1⟩,?_⟩
 have hsum_gs:(∑ j: Fin N,bJ ν L S j)= n:=by
   have:=co
   rw [hA_eq] at this
   simpa [af,az] using this
 have hocc:∀ j: Fin N,bJ ν L S j=(L-ν j)+(if j∈ S then 1 else 0):=fun j=>by
   unfold bJ;split_ifs with hj
   · have hν:ν j≤ L:=(𝒠.mp hj).2.1;omega
   · omega
 simp_rw [hocc,fc] at hsum_gs
 change levelsBelow ν L+(∑ j: Fin N,if j∈ S then 1 else 0)= n at hsum_gs
 simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id] at hsum_gs
 omega
def cm (M:ℕ):
   Tendsto (fun x:ℝ=>x^(-(1:ℝ)/8)*(𝒧 x)^M) atTop (𝓝 0):=by
 let r:ℝ:=1/(8*((M:ℝ)+1))
 have hr:0< r:=by positivity
 have h1: Tendsto (fun x:ℝ=>𝒧 x/ x^ r) atTop (𝓝 0):=
   (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
 have hpow: Tendsto (fun x:ℝ=>(𝒧 x/ x^ r)^M) atTop (𝓝 (0^ M)):=h1.pow M
 by_cases hM: M=0
 · subst hM
   simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<1/8)
 · rw [zero_pow hM] at hpow
   have hrem: Tendsto (fun x:ℝ=>x^(-(1:ℝ)/8+(M:ℝ)* r)) atTop (𝓝 0):=by
     have hneg:0<1/8-(M:ℝ)* r:=by
       dsimp [r];field_simp;linarith
     simpa [show -(1:ℝ)/8+(M:ℝ)* r= -(1/8-(M:ℝ)* r) by ring] using
       tendsto_rpow_neg_atTop hneg
   have hmul:=hrem.mul hpow
   rw [mul_zero] at hmul
   refine hmul.congr' ?_
   filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
   have hx0:0< x:=by linarith
   rw [div_pow,← Real.rpow_mul_natCast hx0.le,mul_comm r (M:ℝ)]
   have hpow_ne: x^((M:ℝ)* r)≠0:=(Real.rpow_pos_of_pos hx0 _).ne'
   have hadd: x^(-(1:ℝ)/8+(M:ℝ)* r)= x^(-(1:ℝ)/8)* x^((M:ℝ)* r):= Real.rpow_add hx0 _ _
   rw [hadd]
   field_simp [hpow_ne]
def zero_gap_count_H2 {N n L:ℕ} {ν e: Fin N→ℕ}
   (he:∑ j,e j= n) (bt:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j):
   (∑ i,∑ j∈ am.erase i,
     ((al (e j)).filter (fun l=>ν i+ e i=ν j+ l)).card)=
   (n- levelsBelow ν L)*(shellSize ν L-(n- levelsBelow ν L)):=by
 classical
 let b3 (j: Fin N):=ν j≤ L ∧ e j= L+1-ν j
 let empty (i: Fin N):=ν i≤ L ∧ e i= L-ν i
 let f (j: Fin N):ℕ:=if b3 j then 1 else 0
 let g (i: Fin N):ℕ:=if empty i then 1 else 0
 have occ (j: Fin N):e j=(L-ν j)+ f j:=by
   have:=bt j;dsimp [f,b3];split_ifs <;> omega
 have onShell (j: Fin N):f j+ g j= if ν j≤ L then 1 else 0:=by
   have:=bt j;dsimp [f,g,b3,empty];split_ifs <;> omega
 have hf:∑ j,f j= n- levelsBelow ν L:=by
   have hn:(∑ j,e j)= levelsBelow ν L+∑ j,f j:=by
     unfold levelsBelow;rw [← fc]
     exact bT rfl fun j _=>occ j
   omega
 have hg:∑ j,g j= shellSize ν L-(n- levelsBelow ν L):=by
   have hsum:(∑ j,f j)+(∑ j,g j)= shellSize ν L:=by
     rw [← fc];simp_rw [onShell];simp [shellSize]
   omega
 have diag (i: Fin N):g i* f i=0:=by dsimp [g,f,empty,b3];split_ifs <;> omega
 have dK (i j: Fin N) (l:ℕ) (hl: l< e j):
     ν i+ e i=ν j+ l↔ empty i ∧ b3 j ∧ l= L-ν j:=by
   have:=bt i;have:=bt j;dsimp [empty,b3];omega
 have perPair (i j: Fin N):
     ((al (e j)).filter (fun l=>ν i+ e i=ν j+ l)).card= g i* f j:=by
   by_cases hi: empty i <;> by_cases hj: b3 j
   · have hsite: L-ν j< e j:=by dsimp [b3] at hj;omega
     have hset:((al (e j)).filter (fun l=>ν i+ e i=ν j+ l))={L-ν j}:=by
       ext l;simp only [𝒠,bl,Finset.mem_singleton]
       exact ⟨fun ⟨hl,h⟩=>((dK i j l hl).mp h).2.2,
         fun h=>h ▸ ⟨hsite,(dK i j _ hsite).mpr ⟨hi,hj,rfl⟩⟩⟩
     simp [hset,f,g,hi,hj]
   all_goals
     have hset:((al (e j)).filter (fun l=>ν i+ e i=ν j+ l))=∅:=by
       refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl=>?_
       obtain ⟨hr,h⟩:=𝒠.mp hl
       obtain ⟨hi',hj',_⟩:=(dK i j l (bl.mp hr)).mp h
       contradiction
     simp [hset,f,g,hi,hj]
 simp_rw [perPair]
 have hr (i: Fin N):∑ j∈ am.erase i,g i* f j= g i*∑ j,f j:=by
   rw [da]
   simpa [diag i] using Finset.sum_erase_add (am: Finset (Fin N)) (fun j=>g i* f j) (aY i)
 simp_rw [hr]
 rw [← Finset.sum_mul,hf,hg,mul_comm]
def ey {N n L:ℕ} {ν: Fin N→ℕ}
   (hlo: levelsBelow ν L< n) (hhi: n≤ levelsBelow ν (L+1))
   {x:ℝ} (hx: bq (64*((N:ℝ)+1))< x)
   {u:ℂ} (hu: u∈ Metric.sphere (0:ℂ) 1)
   {S: Finset (Fin N)}
   (hS: S∈(am.filter (fun j: Fin N=>ν j≤ L)).powersetCard (n- levelsBelow ν L)):
   let aB: Finset (Fin N):=am.filter (fun j: Fin N=>ν j≤ L)
   let eS: Fin N→ℕ:=bJ ν L S
   let Emin:ℕ:=ay ν (az ν L S)
   let c₀:ℂ:=∑ j: Fin N,((L-ν j:ℕ):ℂ)*(ac j:ℂ)
   let uT:ℂ:=u/(𝒧 x:ℂ)
   let Z:ℕ:=(n- levelsBelow ν L)*(shellSize ν L-(n- levelsBelow ν L))
   ((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
     ((𝒤 (1/2)^n:ℝ):ℂ)* ap ν x (aa x u) (az ν L S)= a0 (- u* c₀)* a0 (- u*∑ j∈ S,(ac j:ℂ))* u^(-(Z:ℤ)) *
     (uT^ Z *
       ((∏ j: Fin N,∏ k∈ al (eS j),((𝒤 (((eS j:ℝ)-(k:ℝ))/2):ℝ):ℂ)) *
         (∏ p∈(aB \ S) ×ˢ S,𝒝 (uT*((ac p.1:ℂ)-(ac p.2:ℂ)))) *
         (∏ j: Fin N,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ)+ uT*(ac j:ℂ))) *
         (∏ i: Fin N,∏ j∈ am.erase i,
           ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ) +
               uT*((ac i:ℂ)-(ac j:ℂ)))))):=by
 classical
 dsimp only
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hx0:0< x:=by linarith
 have a7:0 < 𝒧 x:= Real.log_pos hx1
 have be:‖u‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hu
 have hu_ne: u≠0:=by intro h;rw [h,norm_zero] at be;norm_num at be
 have hlog_ne:(𝒧 x:ℂ)≠0:=𝓇.mpr a7.ne'
 obtain ⟨heS,hfillS,_,htcS⟩:=b6 hlo hhi hS
 rcases 𝒷.mp hS with ⟨hSsub,hScard⟩
 let aB: Finset (Fin N):=am.filter (fun j: Fin N=>ν j≤ L)
 let eS: Fin N→ℕ:=bJ ν L S
 let uT:ℂ:=u/(𝒧 x:ℂ)
 let Z:ℕ:=(n- levelsBelow ν L)*(shellSize ν L-(n- levelsBelow ν L))
 have hown:((𝒤 (1/2)^n:ℝ):ℂ)* br (az ν L S)=
     ∏ j: Fin N,∏ k∈ al (eS j),((𝒤 (((eS j:ℝ)-(k:ℝ))/2):ℝ):ℂ):=by
   unfold br az
   have hper:∀ j: Fin N,
       ((𝒤 (1/2)^(eS j):ℝ):ℂ) *
         (∏ l∈ al (eS j),aG ((al (eS j)).filter (· < l)) l)=
       ∏ k∈ al (eS j),((𝒤 (((eS j:ℝ)-(k:ℝ))/2):ℝ):ℂ):=by
     intro j
     have cp:∀ l∈ al (eS j),(al (eS j)).filter (· < l)= al l:=by
       intro l hl;ext a;simp only [𝒠,bl]
       have:=bl.mp hl;omega
     have hrew:(∏ l∈ al (eS j),aG ((al (eS j)).filter (· < l)) l)=
         ∏ l∈ al (eS j),((𝒤 (((l:ℝ)+1)/2)/𝒤 (1/2):ℝ):ℂ):=by
       refine 𝒡 rfl fun l hl=>?_
       rw [cp l hl]
       exact OMA.ad.ladderRes_range l
     rw [hrew]
     have hG12_ne:(𝒤 (1/2):ℂ)≠0:=
       𝓇.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
     calc ((𝒤 (1/2)^(eS j):ℝ):ℂ) *
           (∏ l∈ al (eS j),((𝒤 (((l:ℝ)+1)/2)/𝒤 (1/2):ℝ):ℂ))
         = (∏ _l∈ al (eS j),(𝒤 (1/2):ℂ)) *
           (∏ l∈ al (eS j),((𝒤 (((l:ℝ)+1)/2):ℂ)/(𝒤 (1/2):ℂ))):=by
           simp [Complex.ofReal_pow,Complex.ofReal_div]
       _=∏ l∈ al (eS j),((𝒤 (1/2):ℂ) *
             ((𝒤 (((l:ℝ)+1)/2):ℂ)/(𝒤 (1/2):ℂ))):=
           (bP).symm
       _=∏ l∈ al (eS j),(𝒤 (((l:ℝ)+1)/2):ℂ):=𝒡 rfl fun l _=>mul_div_cancel₀ _ hG12_ne
       _=∏ k∈ al (eS j),((𝒤 (((eS j:ℝ)-(k:ℝ))/2):ℝ):ℂ):=by
           rw [← Finset.prod_range_reflect (fun l=>(𝒤 (((l:ℝ)+1)/2):ℂ)) (eS j)]
           refine 𝒡 rfl fun k hk=>?_
           have hk':k< eS j:=bl.mp hk
           have hsub:((eS j-1- k:ℕ):ℝ)+1=(eS j:ℝ)-(k:ℝ):=by
             rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one];ring
           rw [hsub]
   have hpow_n:((𝒤 (1/2)^n:ℝ):ℂ)=∏ j: Fin N,((𝒤 (1/2)^(eS j):ℝ):ℂ):=by
     rw [← heS,← 𝓋];simp [Complex.ofReal_prod,Complex.ofReal_pow];rfl
   rw [hpow_n,← bP]
   exact 𝒡 rfl fun j _=>hper j
 have hexp:((x^((ay ν (az ν L S):ℝ)/2):ℝ):ℂ) *
     (∏ j: Fin N,∏ l∈ al (eS j),(x:ℂ)^ah ν (aa x u) j l)= a0 (- u*(∑ j: Fin N,((L-ν j:ℕ):ℂ)*(ac j:ℂ)))* a0 (- u*∑ j∈ S,(ac j:ℂ)):=by
   have hlogx: Complex.log (x:ℂ)=(𝒧 x:ℂ):=(Complex.ofReal_log hx0.le).symm
   have hcpow:∀ z:ℂ,(x:ℂ)^z= a0 ((𝒧 x:ℂ)* z):=fun z=>by
     rw [Complex.cpow_def_of_ne_zero (𝓇.mpr hx0.ne'),hlogx,mul_comm]
   have hE_cpow:((x^((ay ν (az ν L S):ℝ)/2):ℝ):ℂ)= a0 ((𝒧 x:ℂ)*(((ay ν (az ν L S):ℝ)/2:ℝ):ℂ)):=by
     rw [Real.rpow_def_of_pos hx0,Complex.ofReal_exp,Complex.ofReal_mul]
   rw [hE_cpow]
   simp_rw [hcpow,← Complex.exp_sum,← Complex.exp_add]
   congr 1
   have hpin_sum:(∑ j: Fin N,∑ l∈ al (eS j),(𝒧 x:ℂ)* ah ν (aa x u) j l)=
       -((𝒧 x:ℂ)*(((ay ν (az ν L S):ℝ)/2:ℝ):ℂ)) -
       u*(∑ j: Fin N,((eS j:ℕ):ℂ)*(ac j:ℂ)):=by
     have hper:∀ j: Fin N,
         (∑ l∈ al (eS j),(𝒧 x:ℂ)* ah ν (aa x u) j l)=
         -((𝒧 x:ℂ)*((∑ l∈ al (eS j),((ν j+ l:ℕ):ℂ))/2)) -
         u*(((eS j:ℕ):ℂ)*(ac j:ℂ)):=fun j=>by
       have h1:∀ l∈ al (eS j),
           (𝒧 x:ℂ)* ah ν (aa x u) j l=
           -((𝒧 x:ℂ)*(((ν j+ l:ℕ):ℂ)/2))- u*(ac j:ℂ):=fun l _=>by
         unfold ah aa
         push_cast
         field_simp [hlog_ne]
       rw [bT rfl h1,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
         nsmul_eq_mul,Finset.sum_neg_distrib,← da,← Finset.sum_div]
       ring
     simp_rw [hper,Finset.sum_sub_distrib,← da,Finset.sum_neg_distrib]
     unfold ay az
     push_cast
     rw [← da,← Finset.sum_div]
   rw [hpin_sum]
   have hocc_split:(∑ j: Fin N,((eS j:ℕ):ℂ)*(ac j:ℂ))=
       (∑ j: Fin N,((L-ν j:ℕ):ℂ)*(ac j:ℂ))+∑ j∈ S,(ac j:ℂ):=by
     have h1:∀ j: Fin N,((eS j:ℕ):ℂ)*(ac j:ℂ)=
         ((L-ν j:ℕ):ℂ)*(ac j:ℂ)+(if j∈ S then (ac j:ℂ) else 0):=fun j=>by
       dsimp [eS,bJ]
       split_ifs with hj
       · have hν:ν j≤ L:=(𝒠.mp (hSsub hj)).2
         have cK:((L+1-ν j:ℕ):ℂ)=((L-ν j:ℕ):ℂ)+1:=by
           exact_mod_cast (show L+1-ν j=(L-ν j)+1 by omega)
         rw [cK];ring
       · ring
     simp_rw [h1,fc,Finset.sum_ite_mem,Finset.univ_inter]
   rw [hocc_split]
   ring
 have hcross_tel:=OMA.ad.dL ν eS (aa x u)
   (fun i j hij r=>bX hx be i j hij r)
 have hcross_eq:
     (∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ al (eS j),𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)) *
     (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
         ∏ l₁∈ al (eS i),∏ l₂∈ al (eS j),
           ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁))=
     (∏ p∈(aB \ S) ×ˢ S,𝒝 (uT*((ac p.1:ℂ)-(ac p.2:ℂ)))) *
     (∏ i: Fin N,∏ j∈ am.erase i,
       ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ) +
           uT*((ac i:ℂ)-(ac j:ℂ)))):=by
   have hL_match:
       (∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ al (eS j),𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)) *
       (∏ i: Fin N,∏ j∈ am.filter (fun j: Fin N=>i< j),
           ∏ l₁∈ al (eS i),∏ l₂∈ al (eS j),
             ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁))=
       ∏ i: Fin N,∏ j∈ am.erase i,∏ l∈ al (eS j),𝒝 ((((ν i+ eS i:ℕ):ℂ)-((ν j:ℂ)+(l:ℂ)))/2 +
           (aa x u i- aa x u j)):=by
     convert hcross_tel using 2
     · refine 𝒡 rfl fun i _=>𝒡 rfl fun j _=>𝒡 rfl fun l _=>by congr 1;unfold ah;ring
     · refine 𝒡 rfl fun i _=>𝒡 rfl fun j _=>𝒡 rfl fun l₁ _=>𝒡 rfl fun l₂ _=>by
           change ab _= ab _
           congr 1;unfold ah;ring
   rw [hL_match]
   have hsplit_inner:∀ i: Fin N,∀ j∈ am.erase i,
       (∏ l∈ al (eS j),𝒝 ((((ν i+ eS i:ℕ):ℂ)-((ν j:ℂ)+(l:ℂ)))/2 +
           (aa x u i- aa x u j)))=
       (∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i=ν j+ l),𝒝 (uT*((ac i:ℂ)-(ac j:ℂ)))) *
       (∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ) +
           uT*((ac i:ℂ)-(ac j:ℂ)))):=by
     intro i j _
     rw [← Finset.prod_filter_mul_prod_filter_not (al (eS j)) (fun l=>ν i+ eS i=ν j+ l)]
     congr 1
     · refine 𝒡 rfl fun l hl=>?_
       have heq:ν i+ eS i=ν j+ l:=(𝒠.mp hl).2
       have cK:((ν i+ eS i:ℕ):ℂ)=(ν j:ℂ)+(l:ℂ):=by exact_mod_cast heq
       congr 1;rw [cK];unfold aa uT;ring
     · refine 𝒡 rfl fun l _=>?_
       congr 1;unfold aa uT;push_cast;ring
   simp_rw [𝒡 rfl fun i _=>𝒡 rfl fun j hj=>hsplit_inner i j hj,bP]
   congr 1
   have hchar:∀ i j: Fin N,
       (al (eS j)).filter (fun l=>ν i+ eS i=ν j+ l)=
         if i∈ aB \ S ∧ j∈ S then {L-ν j} else ∅:=by
     intro i j
     by_cases hcond: i∈ aB \ S ∧ j∈ S
     · rw [if_pos hcond]
       have hi_sh:ν i≤ L:=(𝒠.mp (Finset.mem_sdiff.mp hcond.1).1).2
       have hi_notS: i∉ S:=(Finset.mem_sdiff.mp hcond.1).2
       have hj_sh:ν j≤ L:=(𝒠.mp (hSsub hcond.2)).2
       have hei: eS i= L-ν i:=if_neg hi_notS
       have hej: eS j= L+1-ν j:=if_pos hcond.2
       ext l;simp only [𝒠,bl,Finset.mem_singleton]
       omega
     · rw [if_neg hcond]
       refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl=>?_
       rcases 𝒠.mp hl with ⟨hlr,heq⟩
       have hl':l< bJ ν L S j:=bl.mp hlr
       have heq':ν i+ bJ ν L S i=ν j+ l:=heq
       have h1:=hfillS i;have h2:=hfillS j
       have hi_sh:ν i≤ L:=by omega
       have hi_notS: i∉ S:=by
         intro hiS
         have: bJ ν L S i= L+1-ν i:=if_pos hiS
         omega
       have hj_S: j∈ S:=by
         by_contra ff
         have: bJ ν L S j= L-ν j:=if_neg ff
         omega
       exact hcond ⟨Finset.mem_sdiff.mpr ⟨𝒠.mpr ⟨aY _,hi_sh⟩,hi_notS⟩,hj_S⟩
   have hsing_eq:(∏ i: Fin N,∏ j∈ am.erase i,
         ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i=ν j+ l),𝒝 (uT*((ac i:ℂ)-(ac j:ℂ))))=
       ∏ i∈ aB \ S,∏ j∈ S,𝒝 (uT*((ac i:ℂ)-(ac j:ℂ))):=by
     have h1:∀ i: Fin N,
         (∏ j∈ am.erase i,
           ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i=ν j+ l),𝒝 (uT*((ac i:ℂ)-(ac j:ℂ))))=
         if i∈ aB \ S then ∏ j∈ S,𝒝 (uT*((ac i:ℂ)-(ac j:ℂ))) else 1:=by
       intro i
       by_cases hi: i∈ aB \ S
       · rw [if_pos hi]
         have hi_notS: i∉ S:=(Finset.mem_sdiff.mp hi).2
         have hsub_er: S⊆ am.erase i:=fun j hj=>
           eg.mpr ⟨fun h=>hi_notS (h ▸ hj),aY _⟩
         refine (Finset.prod_subset hsub_er ?_).symm.trans ?_
         · intro j _ ff;rw [hchar i j,if_neg (fun h=>ff h.2),Finset.prod_empty]
         · refine 𝒡 rfl fun j hj=>?_
           rw [hchar i j,if_pos ⟨hi,hj⟩,Finset.prod_singleton]
       · rw [if_neg hi]
         refine Finset.prod_eq_one fun j _=>?_
         rw [hchar i j,if_neg (fun h=>hi h.1),Finset.prod_empty]
     simp_rw [h1,Finset.prod_ite_mem,Finset.univ_inter]
   rw [hsing_eq,Finset.prod_product]
 have hscalar_eq:(∏ j: Fin N,∏ l∈ al (eS j),𝒝 (1/2- ah ν (aa x u) j l))=
     ∏ j: Fin N,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ)+ uT*(ac j:ℂ)):=by
   refine 𝒡 rfl fun j _=>𝒡 rfl fun l _=>?_
   congr 1;unfold ah aa uT;push_cast;ring
 have hlogZ:(((𝒧 x)^Z:ℝ):ℂ)⁻¹= u^(-(Z:ℤ))* uT^ Z:=by
   rw [_root_.zpow_neg,zpow_natCast]
   dsimp [uT]
   rw [div_pow,Complex.ofReal_pow]
   have huZ: u^ Z≠0:=pow_ne_zero Z hu_ne
   have hlogZ':(𝒧 x:ℂ)^Z≠0:=pow_ne_zero Z hlog_ne
   field_simp [huZ,hlogZ']
 unfold ap
 change ((x^((ay ν (az ν L S):ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
     ((𝒤 (1/2)^n:ℝ):ℂ)*_=_
 rw [Complex.ofReal_div,div_eq_mul_inv,hlogZ]
 have hsplit_one:(∏ j: Fin N,∏ l∈ az ν L S j,
       (x:ℂ)^ah ν (aa x u) j l*𝒝 (1/2- ah ν (aa x u) j l))=
     (∏ j: Fin N,∏ l∈ al (eS j),(x:ℂ)^ah ν (aa x u) j l) *
     (∏ j: Fin N,∏ l∈ al (eS j),𝒝 (1/2- ah ν (aa x u) j l)):=by
   simp_rw [az,bP];rfl
 rw [hsplit_one]
 calc (((x^((ay ν (az ν L S):ℝ)/2):ℝ):ℂ)*(u^(-(Z:ℤ))* uT^ Z)) *
       ((𝒤 (1/2)^n:ℝ):ℂ) *
       ((∏ j,∏ l∈ al (eS j),(x:ℂ)^ah ν (aa x u) j l) *
         (∏ j,∏ l∈ al (eS j),𝒝 (1/2- ah ν (aa x u) j l)) *
         br (az ν L S) *
         (∏ i,∏ j∈ am.erase i,∏ l∈ az ν L S j,𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)) *
         (∏ i,∏ j∈ am.filter (fun j=>i< j),
           ∏ l₁∈ az ν L S i,∏ l₂∈ az ν L S j,
             ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁)))
     = (((x^((ay ν (az ν L S):ℝ)/2):ℝ):ℂ) *
         (∏ j,∏ l∈ al (eS j),(x:ℂ)^ah ν (aa x u) j l)) *
       u^(-(Z:ℤ)) *
       (uT^ Z *
         (((𝒤 (1/2)^n:ℝ):ℂ)* br (az ν L S)) *
         (∏ j,∏ l∈ al (eS j),𝒝 (1/2- ah ν (aa x u) j l)) *
         ((∏ i,∏ j∈ am.erase i,∏ l∈ al (eS j),𝒝 ((ν i:ℂ)/2+ aa x u i+ ah ν (aa x u) j l)) *
          (∏ i,∏ j∈ am.filter (fun j=>i< j),
             ∏ l₁∈ al (eS i),∏ l₂∈ al (eS j),
               ab (ah ν (aa x u) j l₂- ah ν (aa x u) i l₁)))):=by
         dsimp [az];ring
   _=_:=by
         rw [hexp,hown,hscalar_eq,hcross_eq]
         ring
def ee {N n L:ℕ} {ν e: Fin N→ℕ}
   (he:∑ j,e j= n) (hlo: levelsBelow ν L< n) (hhi: n≤ levelsBelow ν (L+1))
   (bt:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j)
   {S: Finset (Fin N)}
   (hS: S∈(am.filter (fun j: Fin N=>ν j≤ L)).powersetCard (n- levelsBelow ν L)):
   let aB: Finset (Fin N):=am.filter (fun j: Fin N=>ν j≤ L)
   let Emin:ℕ:=∑ j,∑ l∈ al (e j),(ν j+ l)
   let c₀:ℂ:=∑ j: Fin N,((L-ν j:ℕ):ℂ)*(ac j:ℂ)
   let Z:ℕ:=(n- levelsBelow ν L)*(shellSize ν L-(n- levelsBelow ν L))
   let scalar:=∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)
   let own:=∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)
   let bR:=∏ i,∏ j∈ am.erase i,
     ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)
   ∀ ε>0,∀ᶠ x:ℝ in atTop,∀ u∈ Metric.sphere (0:ℂ) 1,
     ‖((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
         ((𝒤 (1/2)^n:ℝ):ℂ)* ap ν x (aa x u) (az ν L S) -
       ((scalar* own* bR:ℝ):ℂ)* a0 (- u* c₀)* u^(-(Z:ℤ)) *
         (a0 (- u*∑ j∈ S,(ac j:ℂ)) /
           ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))‖≤ε:=by
 classical
 dsimp only
 obtain ⟨heS,hfillS,hmemS,htcS⟩:=b6 hlo hhi hS
 rcases 𝒷.mp hS with ⟨hSsub,hScard⟩
 let aB: Finset (Fin N):=am.filter (fun j: Fin N=>ν j≤ L)
 let eS: Fin N→ℕ:=bJ ν L S
 let Emin:ℕ:=∑ j,∑ l∈ al (e j),(ν j+ l)
 let c₀:ℂ:=∑ j: Fin N,((L-ν j:ℕ):ℂ)*(ac j:ℂ)
 let Z:ℕ:=(n- levelsBelow ν L)*(shellSize ν L-(n- levelsBelow ν L))
 have hE_eq: ay ν (az ν L S)= Emin:=by
   have h1:=(bn he hlo hhi bt hmemS).1
   rw [htcS,Nat.sub_self,zero_mul,add_zero] at h1
   have he_mem:(fun j=>al (e j))∈ aT ν n (L+1):=by
     rw [aJ]
     exact ⟨fun j=>Finset.range_mono (bt j).2,fun j=>ck _,
       by simp [af,he]⟩
   have h2:=(bn heS hlo hhi hfillS he_mem).1
   have htc_e: af (fun j=>al (e j))= n:=by simp [af,he]
   rw [htc_e,Nat.sub_self,zero_mul,add_zero] at h2
   exact le_antisymm h2 h1
 let dz: Finset (Fin N × Fin N):=(aB \ S) ×ˢ S
 have hholes_card: dz.card= Z:=by
   rw [Finset.card_product,Finset.card_sdiff,Finset.inter_eq_left.mpr hSsub,hScard]
   change (shellSize ν L-(n- levelsBelow ν L))*(n- levelsBelow ν L)= Z
   dsimp [Z];ring
 let regCross: Finset (Fin N × Fin N × ℕ):=
   ((am: Finset (Fin N)).biUnion fun i=>
     (am.erase i).biUnion fun j=>
       ((al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l)).image fun l=>(i,j,l))
 let regular: Finset ((Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ)):=
   (am.biUnion fun j: Fin N=>(al (eS j)).image fun k=>Sum.inl (j,k)) ∪
   regCross.image Sum.inr
 let gapFun:(Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ)→ℂ
   | Sum.inl (j,k)=>((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ):ℂ)
   | Sum.inr (i,j,l)=>((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ):ℂ)
 let dirFun:(Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ)→ℂ
   | Sum.inl (j,_)=>(ac j:ℂ)
   | Sum.inr (i,j,_)=>(ac i:ℂ)-(ac j:ℂ)
 let eJ:ℂ:=∏ j: Fin N,∏ k∈ al (eS j),((𝒤 (((eS j:ℝ)-(k:ℝ))/2):ℝ):ℂ)
 have hslope_ne:∀ p∈ dz,((ac p.1:ℂ)-(ac p.2:ℂ))≠0:=by
   intro ⟨i,j⟩ hp
   rcases Finset.mem_product.mp hp with ⟨hi,hj⟩
   have hij: i≠ j:=fun h=>(Finset.mem_sdiff.mp hi).2 (h ▸ hj)
   intro h0
   have cK:(i:ℕ)=(j:ℕ):=by
     have:=sub_eq_zero.mp h0
     unfold ac at this
     exact_mod_cast this
   exact hij (Fin.ext cK)
 have hgap_pos:∀ q∈ regular,0<(gapFun q).re:=by
   intro q hq
   rcases eX.mp hq with h1 | h2
   · rcases Finset.mem_biUnion.mp h1 with ⟨j,_,hk⟩
     rcases cX.mp hk with ⟨k,_,rfl⟩
     simp only [gapFun,𝒿]
     positivity
   · rcases cX.mp h2 with ⟨⟨i,j,l⟩,hmem,rfl⟩
     rcases Finset.mem_biUnion.mp hmem with ⟨i',_,hmem2⟩
     rcases Finset.mem_biUnion.mp hmem2 with ⟨j',_,hmem3⟩
     rcases cX.mp hmem3 with ⟨l',hl',heq⟩
     rcases Prod.mk.inj heq with ⟨rfl,heq2⟩
     rcases Prod.mk.inj heq2 with ⟨rfl,rfl⟩
     rcases 𝒠.mp hl' with ⟨hlr,hne⟩
     have hl_lt: l'< bJ ν L S j':=bl.mp hlr
     have hne':ν i'+ bJ ν L S i'≠ν j'+ l':=hne
     have h1:=hfillS i';have h2:=hfillS j'
     have hlt:ν j'+ l'<ν i'+ bJ ν L S i':=by omega
     simp only [gapFun,𝒿]
     have cK:(ν j':ℝ)+(l':ℝ)<((ν i'+ eS i':ℕ):ℝ):=by exact_mod_cast hlt
     linarith
 have hgap_ne:∀ q∈ regular,∀ m:ℕ,gapFun q≠-(m:ℂ):=by
   intro q hq m hm
   have hre:=congrArg ei hm
   have hpos:=hgap_pos q hq
   simp only [Complex.neg_re,eW] at hre
   linarith [𝒨 (α:=ℝ) m]
 have hcoll:=cS dz regular
   (fun p=>(ac p.1:ℂ)-(ac p.2:ℂ)) gapFun dirFun (fun _=>eJ)
   hslope_ne hgap_ne continuousAt_const
 have hreg_prod:∀ uT:ℂ,
     (∏ q∈ regular,𝒝 (gapFun q+ uT* dirFun q))=
     (∏ j: Fin N,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ)+ uT*(ac j:ℂ))) *
     (∏ i: Fin N,∏ j∈ am.erase i,
       ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ) +
           uT*((ac i:ℂ)-(ac j:ℂ)))):=by
   intro uT
   have c4: Disjoint
       (am.biUnion fun j: Fin N=>(al (eS j)).image fun k=>(Sum.inl (j,k):(Fin N × ℕ) ⊕ (Fin N × Fin N × ℕ)))
       (regCross.image Sum.inr):=by
     rw [Finset.disjoint_left]
     intro x hx1 hx2
     rcases Finset.mem_biUnion.mp hx1 with ⟨j,_,hk⟩
     rcases cX.mp hk with ⟨k,_,rfl⟩
     rcases cX.mp hx2 with ⟨t,_,heq⟩
     exact Sum.inr_ne_inl heq
   rw [Finset.prod_union c4]
   congr 1
   · rw [Finset.prod_biUnion]
     · refine 𝒡 rfl fun j _=>?_
       rw [Finset.prod_image (fun k₁ _ k₂ _ h=>by simpa using h)]
     · intro j₁ _ j₂ _ hne
       change Disjoint _ _
       rw [Finset.disjoint_left]
       intro x hx1 hx2
       rcases cX.mp hx1 with ⟨k₁,_,rfl⟩
       rcases cX.mp hx2 with ⟨k₂,_,heq⟩
       exact hne (by simpa using heq: j₂= j₁ ∧ k₂= k₁).1.symm
   · rw [Finset.prod_image (fun _ _ _ _ h=>Sum.inr.inj h)]
     rw [Finset.prod_biUnion]
     · refine 𝒡 rfl fun i _=>?_
       rw [Finset.prod_biUnion]
       · refine 𝒡 rfl fun j _=>?_
         rw [Finset.prod_image (fun l₁ _ l₂ _ h=>by simpa using h)]
       · intro j₁ _ j₂ _ hne
         change Disjoint _ _
         rw [Finset.disjoint_left]
         intro x hx1 hx2
         rcases cX.mp hx1 with ⟨l₁,_,rfl⟩
         rcases cX.mp hx2 with ⟨l₂,_,heq⟩
         exact hne (by simpa using heq: j₂= j₁ ∧ l₂= l₁).1.symm
     · intro i₁ _ i₂ _ hne
       change Disjoint _ _
       rw [Finset.disjoint_left]
       intro x hx1 hx2
       rcases Finset.mem_biUnion.mp hx1 with ⟨j₁,_,h1⟩
       rcases cX.mp h1 with ⟨l₁,_,rfl⟩
       rcases Finset.mem_biUnion.mp hx2 with ⟨j₂,_,h2⟩
       rcases cX.mp h2 with ⟨l₂,_,heq⟩
       exact hne (by simpa using heq: i₂= i₁ ∧ j₂= j₁ ∧ l₂= l₁).1.symm
 have hlim_eq: eJ*(∏ p∈ dz,((ac p.1:ℂ)-(ac p.2:ℂ))⁻¹) *
       (∏ q∈ regular,𝒝 (gapFun q))=
     (((∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)) *
       (∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)) *
       (∏ i,∏ j∈ am.erase i,
         ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)):ℝ):ℂ) *
     (∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))⁻¹:=by
   have h0:=hreg_prod 0
   simp only [zero_mul,add_zero] at h0
   rw [h0]
   have hinv_prod:(∏ p∈ dz,((ac p.1:ℂ)-(ac p.2:ℂ))⁻¹)=
       (∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))⁻¹:=by
     rw [Finset.prod_inv_distrib,Finset.prod_product]
   rw [hinv_prod]
   have hconst_inv:=OMA.ad.cP heS he hfillS bt
   have hcast_eq:
       ((∏ j: Fin N,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ):ℂ)) *
         eJ *
         (∏ i: Fin N,∏ j∈ am.erase i,
           ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ):ℂ)))=
       (((∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)) *
         (∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)) *
         (∏ i,∏ j∈ am.erase i,
           ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)):ℝ):ℂ):=by
     simp_rw [Complex.Gamma_ofReal,eJ]
     rw [← hconst_inv]
     push_cast;rfl
   calc eJ*(∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))⁻¹ *
         ((∏ j,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ):ℂ)) *
          (∏ i,∏ j∈ am.erase i,
            ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ):ℂ)))
       = ((∏ j,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ):ℂ)) *
           eJ *
           (∏ i,∏ j∈ am.erase i,
             ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ):ℂ))) *
         (∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))⁻¹:=by ring
     _=_:=by rw [hcast_eq]
 intro ε hε
 let M_exp:ℝ:=bq (‖c₀‖+∑ j∈ S,|ac j|)
 have hM_pos:0< M_exp:= Real.exp_pos _
 rw [Metric.tendsto_nhdsWithin_nhds] at hcoll
 obtain ⟨η,hη,hcoll_bd⟩:=hcoll (ε/ M_exp) (div_pos hε hM_pos)
 filter_upwards [eventually_gt_atTop (max (bq (64*((N:ℝ)+1))) (bq η⁻¹))] with x hx
 have hx_big: bq (64*((N:ℝ)+1))< x:=lt_of_le_of_lt (le_max_left _ _) hx
 have hx_η: bq η⁻¹< x:=lt_of_le_of_lt (le_max_right _ _) hx
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx_big
 have a7:0 < 𝒧 x:= Real.log_pos hx1
 have hlog_gt:η⁻¹ < 𝒧 x:=(Real.lt_log_iff_exp_lt (by linarith:0< x)).mpr hx_η
 intro u hu
 have be:‖u‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hu
 have hrew:=ey hlo hhi hx_big hu hS
 rw [hE_eq] at hrew
 rw [hrew]
 let uT:ℂ:=u/(𝒧 x:ℂ)
 have huT_ne: uT≠0:=div_ne_zero (by intro h;rw [h,norm_zero] at be;norm_num at be)
   (𝓇.mpr a7.ne')
 have huT_dist: dist uT 0<η:=by
   rw [dist_zero_right,norm_div,be,𝓀,Real.norm_of_nonneg a7.le,one_div]
   exact (inv_lt_comm₀ a7 hη).mpr hlog_gt
 have hclose:=hcoll_bd huT_ne huT_dist
 rw [dist_eq_norm,hholes_card,hreg_prod uT,hlim_eq] at hclose
 have hexp_norm:‖a0 (- u* c₀)* a0 (- u*∑ j∈ S,(ac j:ℂ))* u^(-(Z:ℤ))‖≤ M_exp:=by
   rw [norm_mul,norm_mul,Complex.norm_zpow,be,one_zpow,mul_one,Complex.norm_exp,Complex.norm_exp,← Real.exp_add]
   refine Real.exp_le_exp.mpr ?_
   have h1:(- u* c₀).re≤‖c₀‖:=by
     calc (- u* c₀).re≤‖- u* c₀‖:= Complex.re_le_norm _
       _=‖c₀‖:=by rw [norm_mul,norm_neg,be,one_mul]
   have h2:(- u*∑ j∈ S,(ac j:ℂ)).re≤∑ j∈ S,|ac j|:=by
     calc (- u*∑ j∈ S,(ac j:ℂ)).re≤‖- u*∑ j∈ S,(ac j:ℂ)‖:= Complex.re_le_norm _
       _=‖∑ j∈ S,(ac j:ℂ)‖:=by rw [norm_mul,norm_neg,be,one_mul]
       _≤∑ j∈ S,‖(ac j:ℂ)‖:=norm_sum_le _ _
       _=∑ j∈ S,|ac j|:=by simp [𝓀]
   linarith
 have hfac: a0 (- u* c₀)* a0 (- u*∑ j∈ S,(ac j:ℂ))* u^(-(Z:ℤ)) *
       (uT^ Z *
         (eJ*(∏ p∈ dz,𝒝 (uT*((ac p.1:ℂ)-(ac p.2:ℂ)))) *
           (∏ j: Fin N,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ)+ uT*(ac j:ℂ))) *
           (∏ i: Fin N,∏ j∈ am.erase i,
             ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ) +
                 uT*((ac i:ℂ)-(ac j:ℂ)))))) -
     (((∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)) *
       (∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)) *
       (∏ i,∏ j∈ am.erase i,
         ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)):ℝ):ℂ)* a0 (- u* c₀)* u^(-(Z:ℤ)) *
       (a0 (- u*∑ j∈ S,(ac j:ℂ)) /
         ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))=
     (a0 (- u* c₀)* a0 (- u*∑ j∈ S,(ac j:ℂ))* u^(-(Z:ℤ))) *
     (uT^ Z *
         (eJ*(∏ p∈ dz,𝒝 (uT*((ac p.1:ℂ)-(ac p.2:ℂ)))) *
           ((∏ j: Fin N,∏ k∈ al (eS j),𝒝 ((((ν j:ℝ)+(1+ k:ℕ))/2:ℝ)+ uT*(ac j:ℂ))) *
            (∏ i: Fin N,∏ j∈ am.erase i,
               ∏ l∈(al (eS j)).filter (fun l=>ν i+ eS i≠ν j+ l),𝒝 ((((ν i+ eS i:ℕ)-(ν j+ l:ℝ))/2:ℝ) +
                   uT*((ac i:ℂ)-(ac j:ℂ)))))) -
       (((∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)) *
         (∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)) *
         (∏ i,∏ j∈ am.erase i,
           ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)):ℝ):ℂ) *
       (∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))⁻¹):=by
   rw [div_eq_mul_inv];ring
 rw [hfac,norm_mul]
 calc ‖a0 (- u* c₀)* a0 (- u*∑ j∈ S,(ac j:ℂ))* u^(-(Z:ℤ))‖ *
       ‖_‖
     ≤ M_exp*(ε/ M_exp):=mul_le_mul hexp_norm hclose.le (norm_nonneg _) hM_pos.le
   _=ε:=mul_div_cancel₀ ε hM_pos.ne'
def cx {N n L:ℕ} {ν e: Fin N→ℕ}
   (he:∑ j,e j= n) (hlo: levelsBelow ν L< n) (hhi: n≤ levelsBelow ν (L+1))
   (bt:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j)
   (Z:ℕ) (a3:ℝ)
   {A: Fin N→ Finset ℕ} (hA_reach: A∈ aT ν n (L+1))
   (hA_notGS:∀ S∈(am.filter (fun j: Fin N=>ν j≤ L)).powersetCard (n- levelsBelow ν L),
     A≠ az ν L S):
   let Emin:ℕ:=∑ j,∑ l∈ al (e j),(ν j+ l)
   ∀ η>0,∀ᶠ x:ℝ in atTop,∀ u∈ Metric.sphere (0:ℂ) 1,
     ‖((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
       ((𝒤 (1/2)^n/((n.factorial:ℝ)* a3):ℝ):ℂ) *
       (((n.descFactorial (af A):ℕ):ℂ) *
         ap ν x (aa x u) A *
         ar ν x (aa x u) A (n- af A) (fun _=>-(L:ℝ)/2-1/8))‖≤η:=by
 classical
 dsimp only
 intro η hη
 let Emin:ℕ:=∑ j,∑ l∈ al (e j),(ν j+ l)
 rcases (aJ ν n (L+1) A).mp hA_reach with ⟨hA_sub,_,hA_card⟩
 obtain ⟨hE_le,hE_uniq⟩:=bn he hlo hhi bt hA_reach
 have hexp_margin:(Emin:ℝ)/2-(ay ν A:ℝ)/2 +
     ((n- af A:ℕ):ℝ)*(-(L:ℝ)/2-1/8)≤-(1:ℝ)/8:=by
   have hE_le':(Emin:ℝ)≤(ay ν A:ℝ)+((n- af A:ℕ):ℝ)*(L:ℝ):=by
     exact_mod_cast hE_le
   by_cases hfull: af A= n
   · have hne_E: ay ν A≠ Emin:=fun heq=>by
       obtain ⟨S,hS,hAS⟩:=hE_uniq hfull heq
       exact hA_notGS S hS hAS
     have hgt: Emin+1≤ ay ν A:=by
       rw [hfull,Nat.sub_self,zero_mul,add_zero] at hE_le;omega
     have hgt':(Emin:ℝ)+1≤(ay ν A:ℝ):=by exact_mod_cast hgt
     rw [hfull,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
     linarith
   · have hpos_m:(1:ℝ)≤((n- af A:ℕ):ℝ):=by exact_mod_cast (show 1≤ n- af A by omega)
     linarith
 obtain ⟨Cpin,Mpin,hCpin_pos,hpin_bd⟩:=eK ν A hA_sub
 obtain ⟨Cmix,hCmix_pos,hmix_bd⟩:=e8 ν A (n- af A) ((L:ℝ)/2+1)
   (by linarith [𝒨 (α:=ℝ) L])
 let K_A:ℝ:=|𝒤 (1/2)^n/((n.factorial:ℝ)* a3)| *
   ((n.descFactorial (af A):ℕ):ℝ)* Cpin* Cmix
 have hKA_nn:0≤ K_A:=by positivity
 have htend0: Tendsto (fun x:ℝ=>K_A*(x^(-(1:ℝ)/8)*(𝒧 x)^Mpin)) atTop (𝓝 0):=by
   simpa using (cm Mpin).const_mul K_A
 filter_upwards [eventually_gt_atTop (bq (64*((N:ℝ)+1))),
   htend0.eventually (Metric.ball_mem_nhds 0 hη)] with x hx hsmall
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hx0:0< x:=by linarith
 have hlog1:1≤𝒧 x:=by
   have:64*((N:ℝ)+1) < 𝒧 x:=(Real.lt_log_iff_exp_lt hx0).mpr hx
   linarith [𝒨 (α:=ℝ) N]
 intro u hu
 have be:‖u‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hu
 have hpin:=hpin_bd hx u hu
 have hmix:=hmix_bd hx0 (aa x u) (fun j=>(aZ hx (by linarith) j).le)
   (fun _=>-(L:ℝ)/2-1/8)
   (fun _=>⟨by linarith,by linarith [𝒨 (α:=ℝ) L]⟩)
   (fun _ r=>by
     have hEq: -(L:ℝ)/2-1/8-(r:ℝ)/2=(((-(L:ℤ)- r:ℤ):ℝ)/2)-1/8:=by
       push_cast;ring
     rw [hEq]
     rcases le_or_gt (1:ℤ) (-(L:ℤ)- r) with hm | hm
     · have hm':(1:ℝ)≤((-(L:ℤ)- r:ℤ):ℝ):=by exact_mod_cast hm
       rw [abs_of_nonneg (by linarith)];linarith
     · have hm':((-(L:ℤ)- r:ℤ):ℝ)≤0:=by exact_mod_cast 𝓁 hm
       rw [abs_of_nonpos (by linarith)];linarith)
   (fun _ _=>by rw [sub_self,abs_zero];norm_num)
 have hmix_prod:(∏ _a: Fin (n- af A),x^(-(L:ℝ)/2-1/8))=
     x^(((n- af A:ℕ):ℝ)*(-(L:ℝ)/2-1/8)):=by
   rw [ef,𝓐,𝓄,← Real.rpow_mul_natCast hx0.le,mul_comm]
 rw [hmix_prod] at hmix
 have hlogZ_ge:(1:ℝ)≤(𝒧 x)^Z:=one_le_pow₀ hlog1
 rw [norm_mul,norm_mul,norm_mul,norm_mul,𝓀,𝓀,Complex.norm_natCast,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,
   ← mul_assoc,← mul_assoc]
 calc (x^((Emin:ℝ)/2)/(𝒧 x)^Z) *
       |𝒤 (1/2)^n/((n.factorial:ℝ)* a3)| *
       ((n.descFactorial (af A):ℕ):ℝ) *
       ‖ap ν x (aa x u) A‖ *
       ‖ar ν x (aa x u) A (n- af A) (fun _=>-(L:ℝ)/2-1/8)‖
     ≤ x^((Emin:ℝ)/2)*|𝒤 (1/2)^n/((n.factorial:ℝ)* a3)| *
       ((n.descFactorial (af A):ℕ):ℝ) *
       (Cpin* x^(-(ay ν A:ℝ)/2)*(𝒧 x)^Mpin) *
       (Cmix* x^(((n- af A:ℕ):ℝ)*(-(L:ℝ)/2-1/8))):=by
         have hdiv_le: x^((Emin:ℝ)/2)/(𝒧 x)^Z≤ x^((Emin:ℝ)/2):=
           div_le_self (Real.rpow_nonneg hx0.le _) hlogZ_ge
         gcongr
   _= K_A*(x^((Emin:ℝ)/2-(ay ν A:ℝ)/2 +
         ((n- af A:ℕ):ℝ)*(-(L:ℝ)/2-1/8))*(𝒧 x)^Mpin):=by
         dsimp only [K_A]
         have hpow1: x^((Emin:ℝ)/2)* x^(-(ay ν A:ℝ)/2) *
             x^(((n- af A:ℕ):ℝ)*(-(L:ℝ)/2-1/8))=
             x^((Emin:ℝ)/2-(ay ν A:ℝ)/2 +
               ((n- af A:ℕ):ℝ)*(-(L:ℝ)/2-1/8)):=by
           rw [← Real.rpow_add hx0,← Real.rpow_add hx0];congr 1;ring
         linear_combination K_A*(𝒧 x)^Mpin* hpow1
   _≤ K_A*(x^(-(1:ℝ)/8)*(𝒧 x)^Mpin):=by
         exact mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1.le hexp_margin) (by positivity))
           hKA_nn
   _≤η:=by
         rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hsmall
         exact hsmall.le
end OMA.bV
namespace OMA.bY
open scoped BigOperators Topology
open Filter Complex Metric Matrix
noncomputable def aV:ℕ→ℂ→ℂ→ℂ
 | 0,c,u=>a0 (- u* c)
 | k+1,c,u=>dslope (aV k c) 0 u
private def b9 (k:ℕ) (c:ℂ):Differentiable ℂ (aV k c):=by
 induction k with
 | zero=>
   change Differentiable ℂ (fun u=>a0 (- u* c))
   fun_prop
 | succ k ih=>
   change Differentiable ℂ (dslope (aV k c) 0)
   rw [← differentiableOn_univ] at ih ⊢
   exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr ih
private def dv (k:ℕ) (c u:ℂ):
   a0 (- u* c)=
     (∑ j∈ al k,aV j c 0* u^ j)+ u^ k* aV k c u:=by
 induction k with
 | zero=>simp [aV]
 | succ k ih=>
   have d6: u* aV (k+1) c u= aV k c u- aV k c 0:=by
     simpa [aV] using sub_smul_dslope (aV k c) 0 u
   rw [Finset.sum_range_succ,ih]
   have h1: u^(k+1)* aV (k+1) c u= u^ k*(u* aV (k+1) c u):=by ring
   rw [h1,d6]
   ring
private def summable_exp_term (c u:ℂ):
   Summable (fun n:ℕ=>(- u* c)^n/(n.factorial:ℂ)):=by
 refine Summable.of_norm ?_
 have h:= Real.summable_pow_div_factorial ‖- u* c‖
 exact h.congr fun n=>by simp [norm_pow]
private def e5 (k:ℕ) (c u:ℂ):
   a0 (- u* c)=
     (∑ j∈ al k,(- c)^j/(j.factorial:ℂ)* u^ j) +
     u^ k*∑' j:ℕ,(- c)^(k+ j)/((k+ j).factorial:ℂ)* u^ j:=by
 have hsum: Summable (fun n:ℕ=>(- c)^n/(n.factorial:ℂ)* u^ n):=by
   refine (summable_exp_term c u).congr fun n=>?_
   rw [show - u* c=(- c)* u by ring,mul_pow]
   ring
 have hexp: a0 (- u* c)=∑' n:ℕ,(- c)^n/(n.factorial:ℂ)* u^ n:=by
   rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
   refine tsum_congr fun n=>?_
   rw [show - u* c=(- c)* u by ring,mul_pow]
   ring
 rw [hexp,← hsum.sum_add_tsum_nat_add k]
 congr 1
 rw [← tsum_mul_left]
 refine tsum_congr fun j=>?_
 rw [pow_add]
 ring
private def tendsto_exp_tail (k:ℕ) (c:ℂ):
   Tendsto (fun u:ℂ=>∑' j:ℕ,(- c)^(k+ j)/((k+ j).factorial:ℂ)* u^ j)
     (𝓝 0) (𝓝 ((- c)^k/(k.factorial:ℂ))):=by
 have hsum_norm: Summable (fun j:ℕ=>‖c‖^(k+ j)/((k+ j).factorial:ℝ)):=by
   have h0:=(Real.summable_pow_div_factorial ‖c‖).comp_injective (add_right_injective k)
   simpa [Function.comp_def,add_comm] using h0
 have hsum_shift: Summable (fun j:ℕ=>‖c‖^(k+(j+1))/((k+(j+1)).factorial:ℝ)):=by
   have h0:=hsum_norm.comp_injective Nat.succ_injective
   simpa [Function.comp_def] using h0
 let B:ℝ:=∑' j:ℕ,‖c‖^(k+(j+1))/((k+(j+1)).factorial:ℝ)
 have hB:0≤ B:=tsum_nonneg fun j=>by positivity
 rw [Metric.tendsto_nhds]
 intro ε hε
 filter_upwards [Metric.ball_mem_nhds (0:ℂ) (lt_min zero_lt_one (div_pos hε (by positivity:0< B+1)))]
   with u hu
 rw [Metric.mem_ball,dist_zero_right] at hu
 have hu1:‖u‖≤1:=(lt_of_lt_of_le hu (min_le_left _ _)).le
 have hu2:‖u‖ < ε/(B+1):=lt_of_lt_of_le hu (min_le_right _ _)
 have hsum_u: Summable (fun j:ℕ=>(- c)^(k+ j)/((k+ j).factorial:ℂ)* u^ j):=by
   refine Summable.of_norm_bounded (g:=fun j=>‖c‖^(k+ j)/((k+ j).factorial:ℝ)) hsum_norm fun j=>?_
   simp only [norm_mul,norm_div,norm_pow,norm_neg,Complex.norm_natCast]
   calc ‖c‖^(k+ j)/((k+ j).factorial:ℝ)*‖u‖^j
       ≤ ‖c‖^(k+ j)/((k+ j).factorial:ℝ)*1:=by
         gcongr;exact pow_le_one₀ (norm_nonneg u) hu1
     _=‖c‖^(k+ j)/((k+ j).factorial:ℝ):=mul_one _
 have hsplit:=hsum_u.tsum_eq_zero_add
 rw [dist_eq_norm,hsplit]
 simp only [add_zero,pow_zero,mul_one,add_sub_cancel_left]
 have hsum_u1: Summable (fun j:ℕ=>(- c)^(k+(j+1))/((k+(j+1)).factorial:ℂ)* u^(j+1)):=
   hsum_u.comp_injective Nat.succ_injective
 have hnorm_le:‖∑' j:ℕ,(- c)^(k+(j+1))/((k+(j+1)).factorial:ℂ)* u^(j+1)‖≤‖u‖* B:=by
   calc ‖∑' j:ℕ,(- c)^(k+(j+1))/((k+(j+1)).factorial:ℂ)* u^(j+1)‖
       ≤ ∑' j:ℕ,‖(- c)^(k+(j+1))/((k+(j+1)).factorial:ℂ)* u^(j+1)‖ :=
         norm_tsum_le_tsum_norm hsum_u1.norm
     _≤∑' j:ℕ,‖u‖*(‖c‖^(k+(j+1))/((k+(j+1)).factorial:ℝ)):=by
         refine Summable.tsum_le_tsum (fun j=>?_) hsum_u1.norm (hsum_shift.mul_left ‖u‖)
         simp only [norm_mul,norm_div,norm_pow,norm_neg,Complex.norm_natCast,pow_succ]
         calc ‖c‖^(k+(j+1))/((k+(j+1)).factorial:ℝ)*(‖u‖^j*‖u‖)
             = ‖u‖*(‖c‖^(k+(j+1))/((k+(j+1)).factorial:ℝ)*‖u‖^j):=by ring
           _≤‖u‖*(‖c‖^(k+(j+1))/((k+(j+1)).factorial:ℝ)*1):=by
               gcongr;exact pow_le_one₀ (norm_nonneg u) hu1
           _=‖u‖*(‖c‖^(k+(j+1))/((k+(j+1)).factorial:ℝ)):=by ring
     _=‖u‖* B:=tsum_mul_left
 calc ‖∑' j:ℕ,(- c)^(k+(j+1))/((k+(j+1)).factorial:ℂ)* u^(j+1)‖
     ≤ ‖u‖* B:=hnorm_le
   _≤‖u‖*(B+1):=by gcongr;linarith
   _<(ε/(B+1))*(B+1):=by gcongr
   _=ε:=div_mul_cancel₀ ε (by positivity)
private def expRemAux_zero (k:ℕ) (c:ℂ):
   aV k c 0=(- c)^k/(k.factorial:ℂ):=by
 induction k using Nat.strong_induction_on with
 | h k ih=>
   have hcont: Tendsto (aV k c) (𝓝[≠] 0) (𝓝 (aV k c 0)):=
     (b9 k c).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
   have htail: Tendsto (fun u:ℂ=>∑' j:ℕ,(- c)^(k+ j)/((k+ j).factorial:ℂ)* u^ j)
       (𝓝[≠] 0) (𝓝 ((- c)^k/(k.factorial:ℂ))):=
     (tendsto_exp_tail k c).mono_left nhdsWithin_le_nhds
   have heq: aV k c=ᶠ[𝓝[≠] 0]
       (fun u:ℂ=>∑' j:ℕ,(- c)^(k+ j)/((k+ j).factorial:ℂ)* u^ j):=by
     filter_upwards [self_mem_nhdsWithin] with u hu
     have hne: u^ k≠0:=pow_ne_zero k hu
     have h1:=dv k c u
     have h2:=e5 k c u
     have hsum_eq:(∑ j∈ al k,aV j c 0* u^ j)=
         ∑ j∈ al k,(- c)^j/(j.factorial:ℂ)* u^ j:=bT rfl fun j hj=>by rw [ih j (bl.mp hj)]
     rw [hsum_eq] at h1
     exact mul_left_cancel₀ hne (by linear_combination h2- h1)
   exact tendsto_nhds_unique hcont (htail.congr' heq.symm)
def exp_taylor_rem (Z:ℕ) (c:ℂ):
   ∃ R:ℂ→ℂ,Differentiable ℂ R ∧
     ∀ u:ℂ,a0 (- u* c)=
       (∑ k∈ al (Z+1),(- c)^k/(k.factorial:ℂ)* u^ k) +
       u^(Z+1)* R u:=by
 refine ⟨aV (Z+1) c,b9 (Z+1) c,fun u=>?_⟩
 rw [dv (Z+1) c u]
 congr 1
 exact bT rfl fun k _=>by rw [expRemAux_zero k c]
private def c3 (S: Finset ℕ) (i: Fin S.card):
   (i:ℕ)≤(S.orderIsoOfFin rfl i:ℕ):=by
 rcases i with ⟨k,hk⟩
 induction k with
 | zero=>exact Nat.zero_le _
 | succ k ih=>
   have hlt:(S.orderIsoOfFin rfl ⟨k,by omega⟩:ℕ)<(S.orderIsoOfFin rfl ⟨k+1,hk⟩:ℕ):=
     (S.orderIsoOfFin rfl).strictMono (show (⟨k,by omega⟩:Fin S.card) < ⟨k+1,hk⟩ by
       simp [Fin.lt_def])
   have hk':k≤(S.orderIsoOfFin rfl ⟨k,by omega⟩:ℕ):=ih (by omega)
   change k+1≤_
   omega
private def e6 (S: Finset ℕ):
   (∑ k∈ al S.card,k)≤∑ x∈ S,x:=by
 let e: Fin S.card ≃o S:=S.orderIsoOfFin rfl
 have hS:(∑ x∈ S,x)=∑ i: Fin S.card,(e i:ℕ):=by
   rw [← Finset.sum_coe_sort S (fun x=>x)]
   exact (Fintype.sum_equiv e.toEquiv (fun i=>(e i:ℕ)) (fun x: S=>(x:ℕ)) (fun _=>rfl)).symm
 rw [hS,← Fin.sum_univ_eq_sum_range]
 exact Finset.sum_le_sum fun i _=>c3 S i
private def db (S: Finset ℕ)
   (hsum:(∑ x∈ S,x)=∑ k∈ al S.card,k):
   S= al S.card:=by
 let e: Fin S.card ≃o S:=S.orderIsoOfFin rfl
 have hS:(∑ x∈ S,x)=∑ i: Fin S.card,(e i:ℕ):=by
   rw [← Finset.sum_coe_sort S (fun x=>x)]
   exact (Fintype.sum_equiv e.toEquiv (fun i=>(e i:ℕ)) (fun x: S=>(x:ℕ)) (fun _=>rfl)).symm
 rw [hS,← Fin.sum_univ_eq_sum_range] at hsum
 have heq:∀ i: Fin S.card,(e i:ℕ)=(i:ℕ):=by
   intro i
   have:=(Finset.sum_eq_sum_iff_of_le (fun j _=>c3 S j)).mp hsum.symm i (aY i)
   exact this.symm
 ext x
 simp only [bl]
 constructor
 · intro hx
   let i:=e.symm ⟨x,hx⟩
   have hi:(e i:ℕ)= x:=congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
   rw [← hi,heq i]
   exact i.isLt
 · intro hx
   have hval:(e ⟨x,hx⟩:ℕ)= x:=heq ⟨x,hx⟩
   rw [← hval]
   exact (e ⟨x,hx⟩).2
private noncomputable def aF {m h:ℕ} (s: Fin (m+ h)→ℂ) (u:ℂ):
   Matrix (Fin (m+ h)) (Fin (m+ h)) ℂ:= Matrix.of fun r c=>
   if (c:ℕ)< m then s r^(c:ℕ)
   else s r^((c:ℕ)- m)* a0 (- u* s r)
noncomputable def bS {m h:ℕ} (s: Fin (m+ h)→ℂ) (u:ℂ):ℂ:=
 ∑ S∈(am: Finset (Fin (m+ h))).powersetCard h,a0 (- u*∑ j∈ S,s j) /
     ∏ i∈ Sᶜ,∏ j∈ S,(s i- s j)
noncomputable def aN (m h:ℕ):ℝ:=
 (Matrix.of fun i j: Fin h=>
   if (j:ℕ)≤ m+(i:ℕ) then (((m+(i:ℕ)-(j:ℕ)).factorial:ℝ))⁻¹ else 0).det
private noncomputable def aU {m h:ℕ} (S: Finset (Fin (m+ h))) (hS: S.card= h):
   Equiv.Perm (Fin (m+ h)):=by
 have hSc: Sᶜ.card= m:=by
   have:= Finset.card_compl S
   simp only [𝓄] at this
   omega
 let eOut: Fin m ≃o ↥(Sᶜ):=Sᶜ.orderIsoOfFin hSc
 let eIn: Fin h ≃o ↥S:=S.orderIsoOfFin hS
 let eSum: Fin m ⊕ Fin h ≃ Fin (m+ h):=finSumFinEquiv
 let ePart:(Fin m ⊕ Fin h) ≃ Fin (m+ h):=
   (Equiv.sumCongr eOut.toEquiv eIn.toEquiv).trans
     { toFun:=Sum.elim Subtype.val Subtype.val
       invFun:=fun x=>if hx: x∈ Sᶜ then Sum.inl ⟨x,hx⟩ else Sum.inr ⟨x,by simpa using hx⟩
       left_inv:=by
         rintro (⟨x,hx⟩ | ⟨x,hx⟩)
         · simp [hx]
         · have: x∉ Sᶜ:=by simpa using hx
           simp [this]
       right_inv:=by
         intro x;by_cases hx: x∈ Sᶜ <;> simp [hx]}
 exact eSum.symm.trans ePart
private def bQ {m h:ℕ} (S: Finset (Fin (m+ h))) (hS: S.card= h)
   (a: Fin m):
   aU S hS (finSumFinEquiv (Sum.inl a))=
     (Sᶜ.orderIsoOfFin (by have:= Finset.card_compl S;simp at this;omega) a: Fin (m+ h)):=by
 simp [aU]
private lemma bg {m h:ℕ} (S: Finset (Fin (m+ h))) (hS: S.card= h)
   (b: Fin h):
   aU S hS (finSumFinEquiv (Sum.inr b))=(S.orderIsoOfFin hS b: Fin (m+ h)):=by
 simp [aU]
private def aE {m h:ℕ} (bk: Equiv.Perm (Fin m)) (bb: Equiv.Perm (Fin h)):
   Equiv.Perm (Fin (m+ h)):=
 finSumFinEquiv.symm.trans ((Equiv.sumCongr bk bb).trans finSumFinEquiv)
private def em {m h:ℕ} (bk: Equiv.Perm (Fin m)) (bb: Equiv.Perm (Fin h)):
   Equiv.Perm.sign (aE bk bb)= Equiv.Perm.sign bk* Equiv.Perm.sign bb:=by
 unfold aE
 have h1:(finSumFinEquiv.symm.trans ((Equiv.sumCongr bk bb).trans finSumFinEquiv))=
     Equiv.permCongr finSumFinEquiv (Equiv.sumCongr bk bb):=by
   ext x;rfl
 rw [h1,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]
private lemma b8 {m h:ℕ} (bk: Equiv.Perm (Fin m)) (bb: Equiv.Perm (Fin h))
   (a: Fin m):
   aE bk bb (finSumFinEquiv (Sum.inl a))= finSumFinEquiv (Sum.inl (bk a)):=by
 simp [aE]
private lemma bw {m h:ℕ} (bk: Equiv.Perm (Fin m)) (bb: Equiv.Perm (Fin h))
   (b: Fin h):
   aE bk bb (finSumFinEquiv (Sum.inr b))= finSumFinEquiv (Sum.inr (bb b)):=by
 simp [aE]
private def ds {m h:ℕ} (s: Fin (m+ h)→ℂ)
   (S: Finset (Fin (m+ h))) (hS: S.card= h):
   have hSc: Sᶜ.card= m:=by have:= Finset.card_compl S;simp at this;omega
   ((Equiv.Perm.sign (aU S hS):ℤ):ℂ) *
     (𝒣 (fun a: Fin m=>s (Sᶜ.orderIsoOfFin hSc a))).det *
     (𝒣 (fun b: Fin h=>s (S.orderIsoOfFin hS b))).det *
     (∏ i∈ Sᶜ,∏ j∈ S,(s i- s j))=
   (-1:ℂ)^(h* m)*(𝒣 s).det:=by
 intro hSc
 let sh:=aU S hS
 let eOut:=Sᶜ.orderIsoOfFin hSc
 let eIn:=S.orderIsoOfFin hS
 have hsub:𝒣 (s ∘ sh)=(𝒣 s).submatrix sh id:=by
   ext i j;rfl
 have hdet1:(𝒣 (s ∘ sh)).det=
     ((Equiv.Perm.sign sh:ℤ):ℂ)*(𝒣 s).det:=by
   rw [hsub,Matrix.det_permute]
 have hprod:(𝒣 (s ∘ sh)).det=
     (𝒣 (fun a: Fin m=>s (eOut a))).det *
     (𝒣 (fun b: Fin h=>s (eIn b))).det *
     (∏ a: Fin m,∏ b: Fin h,(s (eIn b)- s (eOut a))):=by
   rw [Matrix.det_vandermonde,Matrix.det_vandermonde,Matrix.det_vandermonde]
   rw [← Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
   let embInl: Fin m ↪ Fin (m+ h):=
     ⟨fun a'=>finSumFinEquiv (Sum.inl a'),fun _ _ h'=>Sum.inl.inj (finSumFinEquiv.injective h')⟩
   let embInr: Fin h ↪ Fin (m+ h):=
     ⟨fun b=>finSumFinEquiv (Sum.inr b),fun _ _ h'=>Sum.inr.inj (finSumFinEquiv.injective h')⟩
   have hL:(∏ a: Fin m,∏ j∈ Finset.Ioi (finSumFinEquiv (Sum.inl a)),
         ((s ∘ sh) j-(s ∘ sh) (finSumFinEquiv (Sum.inl a))))=
       (∏ a: Fin m,∏ a'∈ Finset.Ioi a,(s (eOut a')- s (eOut a))) *
       (∏ a: Fin m,∏ b: Fin h,(s (eIn b)- s (eOut a))):=by
     rw [← bP]
     refine 𝒡 rfl fun a _=>?_
     have hsplit: Finset.Ioi (finSumFinEquiv (Sum.inl a))=
         (Finset.Ioi a).map embInl∪am.map embInr:=by
       ext x
       simp only [Finset.mem_Ioi,eX,Finset.mem_map,aY,true_and,
         embInl,embInr]
       obtain ⟨y,rfl⟩:=finSumFinEquiv.surjective x
       cases y with
       | inl a' =>
         constructor
         · intro hlt;left
           refine ⟨a',?_,rfl⟩
           change (a:ℕ)<(a':ℕ)
           simp only [Fin.lt_def,finSumFinEquiv_apply_left,Fin.val_castAdd] at hlt
           exact hlt
         · rintro (⟨a'',ha'',heq⟩ | ⟨b,heq⟩)
           · have h2: a''= a':=Sum.inl.inj (finSumFinEquiv.injective heq)
             subst h2
             simp only [Fin.lt_def,finSumFinEquiv_apply_left,Fin.val_castAdd]
             exact ha''
           · exfalso;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
       | inr b=>
         constructor
         · intro _;right;exact ⟨b,rfl⟩
         · intro _
           simp only [Fin.lt_def,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
             Fin.val_castAdd,Fin.val_natAdd]
           omega
     have c4: Disjoint ((Finset.Ioi a).map embInl) (am.map embInr):=by
       rw [Finset.disjoint_left]
       intro x hx1 hx2
       rcases Finset.mem_map.mp hx1 with ⟨a',_,rfl⟩
       rcases Finset.mem_map.mp hx2 with ⟨b,_,heq⟩
       exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
     rw [hsplit,Finset.prod_union c4,Finset.prod_map,Finset.prod_map]
     congr 1
     · refine 𝒡 rfl fun a' _=>?_
       change s (aU S hS (finSumFinEquiv (Sum.inl a'))) -
           s (aU S hS (finSumFinEquiv (Sum.inl a)))=_
       rw [bQ,bQ]
     · refine 𝒡 rfl fun b _=>?_
       change s (aU S hS (finSumFinEquiv (Sum.inr b))) -
           s (aU S hS (finSumFinEquiv (Sum.inl a)))=_
       rw [bg,bQ]
   have hR:(∏ b: Fin h,∏ j∈ Finset.Ioi (finSumFinEquiv (Sum.inr b)),
         ((s ∘ sh) j-(s ∘ sh) (finSumFinEquiv (Sum.inr b))))=
       ∏ b: Fin h,∏ b'∈ Finset.Ioi b,(s (eIn b')- s (eIn b)):=by
     refine 𝒡 rfl fun b _=>?_
     have hset: Finset.Ioi (finSumFinEquiv (Sum.inr b))=(Finset.Ioi b).map embInr:=by
       ext x
       simp only [Finset.mem_Ioi,Finset.mem_map,embInr]
       obtain ⟨y,rfl⟩:=finSumFinEquiv.surjective x
       cases y with
       | inl a' =>
         constructor
         · intro hlt
           simp only [Fin.lt_def,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
             Fin.val_castAdd,Fin.val_natAdd] at hlt
           omega
         · rintro ⟨b',_,heq⟩
           exfalso;exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
       | inr b' =>
         constructor
         · intro hlt
           refine ⟨b',?_,rfl⟩
           simp only [Fin.lt_def,finSumFinEquiv_apply_right,Fin.val_natAdd] at hlt ⊢
           omega
         · rintro ⟨b'',hb'',heq⟩
           have h2: b''= b':=Sum.inr.inj (finSumFinEquiv.injective heq)
           subst h2
           simp only [Fin.lt_def,finSumFinEquiv_apply_right,Fin.val_natAdd] at hb'' ⊢
           omega
     rw [hset,Finset.prod_map]
     refine 𝒡 rfl fun b' _=>?_
     change s (aU S hS (finSumFinEquiv (Sum.inr b'))) -
         s (aU S hS (finSumFinEquiv (Sum.inr b)))=_
     rw [bg,bg]
   rw [hL,hR]
   ring
 have hcross:(∏ a: Fin m,∏ b: Fin h,(s (eIn b)- s (eOut a)))=
     (-1:ℂ)^(h* m)*∏ i∈ Sᶜ,∏ j∈ S,(s i- s j):=by
   have hneg:(∏ a: Fin m,∏ b: Fin h,(s (eIn b)- s (eOut a)))=
       (-1:ℂ)^(h* m)*∏ a: Fin m,∏ b: Fin h,(s (eOut a)- s (eIn b)):=by
     have h1:∀ a: Fin m,(∏ b: Fin h,(s (eIn b)- s (eOut a)))=
         (-1:ℂ)^h*∏ b: Fin h,(s (eOut a)- s (eIn b)):=fun a=>by
       calc ∏ b: Fin h,(s (eIn b)- s (eOut a))
           = ∏ b: Fin h,((-1:ℂ)*(s (eOut a)- s (eIn b))):=𝒡 rfl fun b _=>by ring
         _=(∏ _b: Fin h,(-1:ℂ))*∏ b: Fin h,(s (eOut a)- s (eIn b)):=bP
         _=(-1:ℂ)^h*∏ b: Fin h,(s (eOut a)- s (eIn b)):=by simp
     simp_rw [h1,bP,ef,𝓐,𝓄,
       ← pow_mul]
   rw [hneg]
   congr 1
   rw [← Finset.prod_coe_sort Sᶜ (fun i=>∏ j∈ S,(s i- s j))]
   refine Fintype.prod_equiv eOut.toEquiv
     (fun a=>∏ b: Fin h,(s (eOut a)- s (eIn b)))
     (fun i:↥(Sᶜ)=>∏ j∈ S,(s (i: Fin (m+ h))- s j)) fun a=>?_
   change (∏ b: Fin h,(s (eOut a)- s (eIn b)))=∏ j∈ S,(s (eOut a)- s j)
   rw [← Finset.prod_coe_sort S (fun j=>s (eOut a)- s j)]
   exact Fintype.prod_equiv eIn.toEquiv (fun b=>s (eOut a)- s (eIn b))
     (fun j:↥S=>s (eOut a)- s (j: Fin (m+ h))) fun _=>rfl
 have hsq:(((Equiv.Perm.sign sh:ℤ):ℂ))*(((Equiv.Perm.sign sh:ℤ):ℂ))=1:=by
   rcases Int.units_eq_one_or (Equiv.Perm.sign sh) with h1 | h1 <;> simp [h1]
 have hneg_sq:((-1:ℂ)^(h* m))*((-1:ℂ)^(h* m))=1:=by
   rw [← mul_pow];norm_num
 rw [hcross] at hprod
 have hcomb:((Equiv.Perm.sign sh:ℤ):ℂ)*(𝒣 s).det=
     (𝒣 (fun a: Fin m=>s (eOut a))).det *
     (𝒣 (fun b: Fin h=>s (eIn b))).det *
     ((-1:ℂ)^(h* m)*∏ i∈ Sᶜ,∏ j∈ S,(s i- s j)):=hdet1.symm.trans hprod
 have d6:=congrArg (fun z:ℂ=>((Equiv.Perm.sign sh:ℤ):ℂ)*(-1:ℂ)^(h* m)* z) hcomb
 calc ((Equiv.Perm.sign sh:ℤ):ℂ) *
       (𝒣 (fun a: Fin m=>s (eOut a))).det *
       (𝒣 (fun b: Fin h=>s (eIn b))).det *
       (∏ i∈ Sᶜ,∏ j∈ S,(s i- s j))
     = ((Equiv.Perm.sign sh:ℤ):ℂ)*(-1:ℂ)^(h* m) *
         ((𝒣 (fun a: Fin m=>s (eOut a))).det *
         (𝒣 (fun b: Fin h=>s (eIn b))).det *
         ((-1:ℂ)^(h* m)*∏ i∈ Sᶜ,∏ j∈ S,(s i- s j))):=by
       linear_combination (-(((Equiv.Perm.sign sh:ℤ):ℂ) *
         (𝒣 (fun a: Fin m=>s (eOut a))).det *
         (𝒣 (fun b: Fin h=>s (eIn b))).det *
         ∏ i∈ Sᶜ,∏ j∈ S,(s i- s j)))* hneg_sq
   _=((Equiv.Perm.sign sh:ℤ):ℂ)*(-1:ℂ)^(h* m) *
         (((Equiv.Perm.sign sh:ℤ):ℂ)*(𝒣 s).det):=d6.symm
   _=(-1:ℂ)^(h* m)*(𝒣 s).det:=by
       linear_combination ((-1:ℂ)^(h* m)*(𝒣 s).det)* hsq
def b2 {m h:ℕ} (s: Fin (m+ h)→ℂ)
   (hs:𝓉 s) (u:ℂ):
   (aF s u).det=(-1:ℂ)^(h* m)*(𝒣 s).det* bS s u:=by
 classical
 let colHi: Finset (Fin (m+ h)):=am.map
   ⟨fun b: Fin h=>finSumFinEquiv (Sum.inr b),fun _ _ h'=>by
     have:=finSumFinEquiv.injective h';simpa using this⟩
 let toSub (σ: Equiv.Perm (Fin (m+ h))):Finset (Fin (m+ h)):=colHi.image σ
 have hmem:∀ σ: Equiv.Perm (Fin (m+ h)),
     toSub σ∈(am: Finset (Fin (m+ h))).powersetCard h:=by
   intro σ
   rw [𝒷]
   refine ⟨Finset.subset_univ _,?_⟩
   rw [Finset.card_image_of_injective _ σ.injective,Finset.card_map,𝓐,𝓄]
 rw [Matrix.det_apply']
 rw [← Finset.sum_fiberwise_of_maps_to (s:=am)
   (t:=(am: Finset (Fin (m+ h))).powersetCard h) (g:=toSub) (fun σ _=>hmem σ)]
 unfold bS
 rw [da]
 refine bT rfl fun S hSm=>?_
 have hS: S.card= h:=(𝒷.mp hSm).2
 have hSc: Sᶜ.card= m:=by have:= Finset.card_compl S;simp at this;omega
 let sh:=aU S hS
 let eOut:=Sᶜ.orderIsoOfFin hSc
 let eIn:=S.orderIsoOfFin hS
 have hbij:(∑ σ∈ am.filter (fun σ=>toSub σ= S),
       ((Equiv.Perm.sign σ:ℤ):ℂ)*∏ c: Fin (m+ h),aF s u (σ c) c)=
     ∑ p: Equiv.Perm (Fin m) × Equiv.Perm (Fin h),
       ((Equiv.Perm.sign (sh* aE p.1 p.2):ℤ):ℂ) *
         ∏ c: Fin (m+ h),aF s u ((sh* aE p.1 p.2) c) c:=by
   symm
   refine Finset.sum_bij (fun p _=>sh* aE p.1 p.2) ?_ ?_ ?_ (fun _ _=>rfl)
   · intro p _
     simp only [𝒠,aY,true_and]
     ext x
     simp only [toSub,colHi,cX,Finset.mem_map,aY,true_and,
       Equiv.Perm.coe_mul,Function.comp_apply]
     constructor
     · rintro ⟨_,⟨b,rfl⟩,rfl⟩
       change sh (aE p.1 p.2 (finSumFinEquiv (Sum.inr b)))∈ S
       rw [bw,bg];exact (eIn (p.2 b)).2
     · intro hx
       let b:=p.2.symm (eIn.symm ⟨x,hx⟩)
       refine ⟨finSumFinEquiv (Sum.inr b),⟨b,rfl⟩,?_⟩
       rw [bw,Equiv.apply_symm_apply,bg]
       exact congrArg Subtype.val (eIn.apply_symm_apply ⟨x,hx⟩)
   · intro p₁ _ p₂ _ heq
     have hbp: aE p₁.1 p₁.2= aE p₂.1 p₂.2:=mul_left_cancel heq
     refine Prod.ext (Equiv.ext fun a=>?_) (Equiv.ext fun b=>?_)
     · have h1:=congrArg (fun π=>π (finSumFinEquiv (Sum.inl a))) hbp
       rw [b8,b8] at h1
       exact Sum.inl.inj (finSumFinEquiv.injective h1)
     · have h2:=congrArg (fun π=>π (finSumFinEquiv (Sum.inr b))) hbp
       rw [bw,bw] at h2
       exact Sum.inr.inj (finSumFinEquiv.injective h2)
   · intro σ hσ
     simp only [𝒠,aY,true_and] at hσ
     let ρ:=sh⁻¹*σ
     have hρ_inr:∀ b: Fin h,∃ b':Fin h,ρ (finSumFinEquiv (Sum.inr b))= finSumFinEquiv (Sum.inr b'):=by
       intro b
       have hmemS:σ (finSumFinEquiv (Sum.inr b))∈ S:=by
         rw [← hσ]
         exact cX.mpr ⟨finSumFinEquiv (Sum.inr b),
           Finset.mem_map.mpr ⟨b,aY _,rfl⟩,rfl⟩
       refine ⟨eIn.symm ⟨σ (finSumFinEquiv (Sum.inr b)),hmemS⟩,?_⟩
       apply sh.injective
       have hsh_inv: sh (ρ (finSumFinEquiv (Sum.inr b)))=σ (finSumFinEquiv (Sum.inr b)):=by
         change (sh*(sh⁻¹*σ)) (finSumFinEquiv (Sum.inr b))=_
         rw [mul_inv_cancel_left]
       rw [hsh_inv,bg]
       exact (congrArg Subtype.val (eIn.apply_symm_apply ⟨σ (finSumFinEquiv (Sum.inr b)),hmemS⟩)).symm
     have hρ_inl:∀ a: Fin m,∃ a':Fin m,ρ (finSumFinEquiv (Sum.inl a))= finSumFinEquiv (Sum.inl a'):=by
       intro a
       have hnotS:σ (finSumFinEquiv (Sum.inl a))∉ S:=by
         rw [← hσ]
         intro hmem'
         rcases cX.mp hmem' with ⟨c,hc,heqc⟩
         rcases Finset.mem_map.mp hc with ⟨b,_,rfl⟩
         exact Sum.inr_ne_inl (finSumFinEquiv.injective (σ.injective heqc))
       have hmemSc:σ (finSumFinEquiv (Sum.inl a))∈ Sᶜ:= Finset.mem_compl.mpr hnotS
       refine ⟨eOut.symm ⟨σ (finSumFinEquiv (Sum.inl a)),hmemSc⟩,?_⟩
       apply sh.injective
       have hsh_inv: sh (ρ (finSumFinEquiv (Sum.inl a)))=σ (finSumFinEquiv (Sum.inl a)):=by
         change (sh*(sh⁻¹*σ)) (finSumFinEquiv (Sum.inl a))=_
         rw [mul_inv_cancel_left]
       rw [hsh_inv,bQ]
       exact (congrArg Subtype.val (eOut.apply_symm_apply ⟨σ (finSumFinEquiv (Sum.inl a)),hmemSc⟩)).symm
     let f₁: Fin m→ Fin m:=fun a=>(hρ_inl a).choose
     let f₂: Fin h→ Fin h:=fun b=>(hρ_inr b).choose
     have hf₁_spec:∀ a,ρ (finSumFinEquiv (Sum.inl a))= finSumFinEquiv (Sum.inl (f₁ a)):=
       fun a=>(hρ_inl a).choose_spec
     have hf₂_spec:∀ b,ρ (finSumFinEquiv (Sum.inr b))= finSumFinEquiv (Sum.inr (f₂ b)):=
       fun b=>(hρ_inr b).choose_spec
     have hf₁_inj:𝓉 f₁:=fun a₁ a₂ h12=>by
       have hρeq:ρ (finSumFinEquiv (Sum.inl a₁))=ρ (finSumFinEquiv (Sum.inl a₂)):=by
         rw [hf₁_spec a₁,hf₁_spec a₂,h12]
       exact Sum.inl.inj (finSumFinEquiv.injective (ρ.injective hρeq))
     have hf₂_inj:𝓉 f₂:=fun b₁ b₂ h12=>by
       have hρeq:ρ (finSumFinEquiv (Sum.inr b₁))=ρ (finSumFinEquiv (Sum.inr b₂)):=by
         rw [hf₂_spec b₁,hf₂_spec b₂,h12]
       exact Sum.inr.inj (finSumFinEquiv.injective (ρ.injective hρeq))
     let bk: Equiv.Perm (Fin m):=Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
     let bb: Equiv.Perm (Fin h):=Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂_inj)
     refine ⟨(bk,bb),aY _,?_⟩
     have hρ_eq: aE bk bb=ρ:=by
       ext c
       obtain ⟨y,rfl⟩:=finSumFinEquiv.surjective c
       cases y with
       | inl a=>rw [b8,hf₁_spec];rfl
       | inr b=>rw [bw,hf₂_spec];rfl
     rw [hρ_eq,mul_inv_cancel_left]
 rw [hbij]
 have hterm:∀ p: Equiv.Perm (Fin m) × Equiv.Perm (Fin h),
     ((Equiv.Perm.sign (sh* aE p.1 p.2):ℤ):ℂ) *
       ∏ c: Fin (m+ h),aF s u ((sh* aE p.1 p.2) c) c=
     (((Equiv.Perm.sign sh:ℤ):ℂ)* a0 (- u*∑ j∈ S,s j)) *
       (((Equiv.Perm.sign p.1:ℤ):ℂ)*∏ a: Fin m,s (eOut (p.1 a))^(a:ℕ)) *
       (((Equiv.Perm.sign p.2:ℤ):ℂ)*∏ b: Fin h,s (eIn (p.2 b))^(b:ℕ)):=by
   intro ⟨bk,bb⟩
   rw [map_mul,em]
   push_cast
   rw [← Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
   have hL:(∏ a: Fin m,aF s u ((sh* aE bk bb) (finSumFinEquiv (Sum.inl a)))
         (finSumFinEquiv (Sum.inl a)))=
       ∏ a: Fin m,s (eOut (bk a))^(a:ℕ):=by
     refine 𝒡 rfl fun a _=>?_
     have harg:(sh* aE bk bb) (finSumFinEquiv (Sum.inl a))=(eOut (bk a):Fin (m+ h)):=by
       change sh (aE bk bb (finSumFinEquiv (Sum.inl a)))=_
       rw [b8,bQ]
     rw [harg]
     simp [aF,finSumFinEquiv_apply_left,a.isLt]
   have hR:(∏ b: Fin h,aF s u ((sh* aE bk bb) (finSumFinEquiv (Sum.inr b)))
         (finSumFinEquiv (Sum.inr b)))= a0 (- u*∑ j∈ S,s j)*∏ b: Fin h,s (eIn (bb b))^(b:ℕ):=by
     have h1:(∏ b: Fin h,aF s u ((sh* aE bk bb) (finSumFinEquiv (Sum.inr b)))
           (finSumFinEquiv (Sum.inr b)))=
         ∏ b: Fin h,(s (eIn (bb b))^(b:ℕ)* a0 (- u* s (eIn (bb b)))):=by
       refine 𝒡 rfl fun b _=>?_
       have harg:(sh* aE bk bb) (finSumFinEquiv (Sum.inr b))=(eIn (bb b):Fin (m+ h)):=by
         change sh (aE bk bb (finSumFinEquiv (Sum.inr b)))=_
         rw [bw,bg]
       rw [harg]
       have bM:¬ (m+(b:ℕ)< m):=by omega
       simp [aF,finSumFinEquiv_apply_right,bM]
     rw [h1,bP,← Complex.exp_sum,mul_comm]
     congr 2
     rw [← da]
     congr 1
     rw [Equiv.sum_comp bb (fun b=>s (eIn b))]
     rw [← Finset.sum_coe_sort S (fun j=>s j)]
     exact Fintype.sum_equiv eIn.toEquiv (fun b=>s (eIn b))
       (fun j:↥S=>s (j: Fin (m+ h))) fun _=>rfl
   change ((Equiv.Perm.sign sh:ℤ):ℂ) *
       (((Equiv.Perm.sign bk:ℤ):ℂ)*((Equiv.Perm.sign bb:ℤ):ℂ)) *
       ((∏ a: Fin m,aF s u ((sh* aE bk bb) (finSumFinEquiv (Sum.inl a)))
           (finSumFinEquiv (Sum.inl a))) *
        (∏ b: Fin h,aF s u ((sh* aE bk bb) (finSumFinEquiv (Sum.inr b)))
           (finSumFinEquiv (Sum.inr b))))=_
   rw [hL,hR]
   ring
 simp_rw [hterm]
 rw [Fintype.sum_prod_type]
 have hfac:(∑ bk: Equiv.Perm (Fin m),∑ bb: Equiv.Perm (Fin h),
       (((Equiv.Perm.sign sh:ℤ):ℂ)* a0 (- u*∑ j∈ S,s j)) *
         (((Equiv.Perm.sign bk:ℤ):ℂ)*∏ a: Fin m,s (eOut (bk a))^(a:ℕ)) *
         (((Equiv.Perm.sign bb:ℤ):ℂ)*∏ b: Fin h,s (eIn (bb b))^(b:ℕ)))=
     ((Equiv.Perm.sign sh:ℤ):ℂ)* a0 (- u*∑ j∈ S,s j) *
       (𝒣 (fun a: Fin m=>s (eOut a))).det *
       (𝒣 (fun b: Fin h=>s (eIn b))).det:=by
   simp_rw [← da]
   rw [← Finset.sum_mul,← da]
   have hV1:(𝒣 (fun a: Fin m=>s (eOut a))).det=
       ∑ bk: Equiv.Perm (Fin m),((Equiv.Perm.sign bk:ℤ):ℂ)*∏ a: Fin m,s (eOut (bk a))^(a:ℕ):=by
     rw [Matrix.det_apply'];rfl
   have hV2:(𝒣 (fun b: Fin h=>s (eIn b))).det=
       ∑ bb: Equiv.Perm (Fin h),((Equiv.Perm.sign bb:ℤ):ℂ)*∏ b: Fin h,s (eIn (bb b))^(b:ℕ):=by
     rw [Matrix.det_apply'];rfl
   rw [hV1,hV2]
 rw [hfac]
 have hden:(∏ i∈ Sᶜ,∏ j∈ S,(s i- s j))≠0:=by
   refine 𝓒.mpr fun i hi=>𝓒.mpr fun j hj=>?_
   refine sub_ne_zero.mpr fun heq=>?_
   have hij:=hs heq
   subst hij
   exact (Finset.mem_compl.mp hi) hj
 have hvand:=ds s S hS
 rw [mul_div_assoc',eq_div_iff hden]
 calc ((Equiv.Perm.sign sh:ℤ):ℂ)* a0 (- u*∑ j∈ S,s j) *
       (𝒣 (fun a: Fin m=>s (eOut a))).det *
       (𝒣 (fun b: Fin h=>s (eIn b))).det *
       (∏ i∈ Sᶜ,∏ j∈ S,(s i- s j))
     = a0 (- u*∑ j∈ S,s j) *
       (((Equiv.Perm.sign sh:ℤ):ℂ) *
         (𝒣 (fun a: Fin m=>s (eOut a))).det *
         (𝒣 (fun b: Fin h=>s (eIn b))).det *
         (∏ i∈ Sᶜ,∏ j∈ S,(s i- s j))):=by ring
   _= a0 (- u*∑ j∈ S,s j)*((-1:ℂ)^(h* m)*(𝒣 s).det):=by
       rw [hvand]
   _=(-1:ℂ)^(h* m)*(𝒣 s).det* a0 (- u*∑ j∈ S,s j):=by ring
private def topTerm {m h:ℕ} (s: Fin (m+ h)→ℂ):
 let Z:ℕ:=h* m
 let deg (f: Fin h→ Fin (Z+2)):ℕ:=∑ j: Fin h,(f j:ℕ)
 let aX (f: Fin h→ Fin (Z+2)) (c: Fin (m+ h)):ℕ:=
   if hc:(c:ℕ)< m then (c:ℕ) else ((c:ℕ)- m)+(f ⟨(c:ℕ)- m,by omega⟩:ℕ)
 ∀ Af:(Fin h→ Fin (Z+2))→ℂ→Matrix (Fin (m+ h)) (Fin (m+ h)) ℂ,
 (∀ (f: Fin h→ Fin (Z+2)), deg f≤ Z → ∀ u:ℂ,
     (Af f u).det=
       ((-1:ℂ)^deg f*∏ j: Fin h,(((f j:ℕ).factorial:ℂ))⁻¹) *
       (Matrix.of fun r c: Fin (m+ h)=>s r^ aX f c).det) →
 ∀ u:ℂ,
     (∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z),(Af f u).det)=
     (-1:ℂ)^Z*(𝒣 s).det*(aN m h:ℂ):=by
 classical
 intro Z deg aX Af hAf_factor u
 have hexpCol_sum (f: Fin h→ Fin (Z+2)):
     (∑ c: Fin (m+ h),aX f c)=(∑ k∈ al m,k)+(∑ j∈ al h,j)+ deg f:=by
   rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
   have hL:(∑ a: Fin m,aX f (finSumFinEquiv (Sum.inl a)))=∑ k∈ al m,k:=by
     rw [← Fin.sum_univ_eq_sum_range]
     refine bT rfl fun a _=>?_
     simp [aX,finSumFinEquiv_apply_left,a.isLt]
   have hR:(∑ j: Fin h,aX f (finSumFinEquiv (Sum.inr j)))=
       (∑ j∈ al h,j)+ deg f:=by
     have h1:(∑ j: Fin h,aX f (finSumFinEquiv (Sum.inr j)))=
         ∑ j: Fin h,((j:ℕ)+(f j:ℕ)):=by
       refine bT rfl fun j _=>?_
       have bM:¬ (m+(j:ℕ)< m):=by omega
       simp only [aX,finSumFinEquiv_apply_right,Fin.val_natAdd,bM,↓reduceDIte,
         add_tsub_cancel_left,Fin.eta]
     rw [h1,fc,← Fin.sum_univ_eq_sum_range]
   rw [hL,hR]
   ring
 have hrange_sum:
     (∑ k∈ al (m+ h),k)=(∑ k∈ al m,k)+(∑ j∈ al h,j)+ Z:=by
   rw [Finset.sum_range_add,fc,Finset.sum_const,Finset.card_range,
     smul_eq_mul]
   dsimp [Z];ring
 have hdrop:(∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z),(Af f u).det)=
     ∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z ∧ 𝓉 (aX f)),
       (Af f u).det:=by
   symm
   refine Finset.sum_subset (fun f hf=>by
     simp only [𝒠,aY,true_and] at hf ⊢;exact hf.1) fun f hf hnot=>?_
   simp only [𝒠,aY,true_and,not_and] at hf hnot
   have hnotinj:=hnot hf
   rw [Function.not_injective_iff] at hnotinj
   rcases hnotinj with ⟨c₁,c₂,heq,hne⟩
   rw [hAf_factor f hf.le u,Matrix.det_zero_of_column_eq hne (fun r=>by simp [heq]),mul_zero]
 rw [hdrop]
 let cF (σ: Equiv.Perm (Fin h)):Prop:=∀ j: Fin h,(j:ℕ)≤ m+(σ j:ℕ)
 have hD_cast':(aN m h:ℂ)=
     ∑ σ∈ am.filter cF,
       ((Equiv.Perm.sign σ:ℤ):ℂ)*∏ j: Fin h,(((m+(σ j:ℕ)-(j:ℕ)).factorial:ℂ))⁻¹:=by
   unfold aN
   rw [Matrix.det_apply']
   push_cast
   have hterm_eq:∀ σ: Equiv.Perm (Fin h),
       ((Equiv.Perm.sign σ:ℤ):ℂ) *
         ∏ j: Fin h,(((if (j:ℕ)≤ m+(σ j:ℕ) then
           (((m+(σ j:ℕ)-(j:ℕ)).factorial:ℝ))⁻¹ else 0):ℝ):ℂ)=
       if cF σ then
         ((Equiv.Perm.sign σ:ℤ):ℂ)*∏ j: Fin h,(((m+(σ j:ℕ)-(j:ℕ)).factorial:ℂ))⁻¹
       else 0:=by
     intro σ
     by_cases hv: cF σ
     · rw [if_pos hv]
       congr 1
       refine 𝒡 rfl fun j _=>?_
       rw [if_pos (hv j)];push_cast;rfl
     · rw [if_neg hv]
       simp only [cF,not_forall] at hv
       rcases hv with ⟨j₀,hj₀⟩
       rw [Finset.prod_eq_zero (aY j₀) (by rw [if_neg hj₀];exact Complex.ofReal_zero),mul_zero]
   simp_rw [Matrix.of_apply,hterm_eq]
   rw [← Finset.sum_filter]
 rw [hD_cast',da]
 have hvalid_sum:∀ σ: Equiv.Perm (Fin h),cF σ→
     (∑ j: Fin h,(m+(σ j:ℕ)-(j:ℕ)))= Z:=by
   intro σ hv
   have h1:(∑ j: Fin h,(m+(σ j:ℕ)-(j:ℕ)))+(∑ j: Fin h,(j:ℕ))=
       ∑ j: Fin h,(m+(σ j:ℕ)):=by
     rw [← fc]
     exact bT rfl fun j _=>Nat.sub_add_cancel (hv j)
   have h2:(∑ j: Fin h,(m+(σ j:ℕ)))= h* m+∑ j: Fin h,(j:ℕ):=by
     rw [fc,Finset.sum_const,𝓐,𝓄,
       smul_eq_mul,Equiv.sum_comp σ (fun j: Fin h=>(j:ℕ))]
   dsimp [Z];omega
 have hvalid_lt:∀ σ: Equiv.Perm (Fin h),cF σ→∀ j: Fin h,
     m+(σ j:ℕ)-(j:ℕ)< Z+2:=by
   intro σ hv j
   have hle: m+(σ j:ℕ)-(j:ℕ)≤∑ k: Fin h,(m+(σ k:ℕ)-(k:ℕ)):=𝓈 (f:=fun k: Fin h=>m+(σ k:ℕ)-(k:ℕ))
       (fun _ _=>Nat.zero_le _) (aY j)
   rw [hvalid_sum σ hv] at hle
   omega
 have ha (σ:Equiv.Perm (Fin h)) (hv:cF σ) (c:Fin (m+h)):
     aX (fun j=>⟨m+(σ j:ℕ)-(j:ℕ),hvalid_lt σ hv j⟩) c=
     (aE (1:Equiv.Perm (Fin m)) σ c:ℕ):=by
   obtain ⟨y,rfl⟩:=finSumFinEquiv.surjective c
   cases y with
   | inl a=>rw [b8];simp [aX,finSumFinEquiv_apply_left,a.isLt]
   | inr j=>
     rw [bw]
     have bM:¬ (m+(j:ℕ)< m):=by omega
     simp only [aX,finSumFinEquiv_apply_right,Fin.val_natAdd,bM,↓reduceDIte,
       add_tsub_cancel_left,Fin.eta]
     exact Nat.add_sub_of_le (hv j)
 symm
 refine Finset.sum_bij
   (fun σ hσ=>fun j: Fin h=>⟨m+(σ j:ℕ)-(j:ℕ),hvalid_lt σ (𝒠.mp hσ).2 j⟩)
   ?_ ?_ ?_ ?_
 · intro σ hσ
   have hv:=(𝒠.mp hσ).2
   simp only [𝒠,aY,true_and]
   refine ⟨hvalid_sum σ hv,?_⟩
   intro c₁ c₂ heq
   rw [ha σ hv,ha σ hv] at heq
   exact (aE (1:Equiv.Perm (Fin m)) σ).injective (Fin.ext heq)
 · intro an hσ₁ aj hσ₂ heq
   have hv₁:=(𝒠.mp hσ₁).2
   have hv₂:=(𝒠.mp hσ₂).2
   ext j
   have hj:=congrArg (fun g=>(g j:ℕ)) heq
   dsimp only at hj
   have h1:=hv₁ j
   have h2:=hv₂ j
   omega
 · intro f hf
   simp only [𝒠,aY,true_and] at hf
   rcases hf with ⟨hdeg,hinj⟩
   let Img:=am.image (aX f)
   have hcard: Img.card= m+ h:=by
     rw [Finset.card_image_of_injective _ hinj,𝓐,𝓄]
   have hsum_img:(∑ x∈ Img,x)=∑ k∈ al Img.card,k:=by
     rw [hcard,Finset.sum_image (fun _ _ _ _ h'=>hinj h'),hexpCol_sum,hrange_sum,hdeg]
   have hImg: Img= al (m+ h):=by
     simpa [hcard] using db Img hsum_img
   have hlt_mh:∀ c: Fin (m+ h),aX f c< m+ h:=fun c=>by
     have: aX f c∈ Img:= Finset.mem_image_of_mem _ (aY c)
     rw [hImg,bl] at this
     exact this
   have hge_m:∀ j: Fin h,m≤(j:ℕ)+(f j:ℕ):=fun j=>by
     by_contra hlt
     push Not at hlt
     let a: Fin m:=⟨(j:ℕ)+(f j:ℕ),hlt⟩
     have heq: aX f (finSumFinEquiv (Sum.inl a))= aX f (finSumFinEquiv (Sum.inr j)):=by
       have bM:¬ (m+(j:ℕ)< m):=by omega
       simp [aX,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,a.isLt,bM,a]
     exact Sum.inl_ne_inr (finSumFinEquiv.injective (hinj heq))
   let gfun: Fin h→ Fin h:=fun j=>
     ⟨(j:ℕ)+(f j:ℕ)- m,by
       have h1:=hlt_mh (finSumFinEquiv (Sum.inr j))
       have bM:¬ (m+(j:ℕ)< m):=by omega
       simp only [aX,finSumFinEquiv_apply_right,Fin.val_natAdd,bM,↓reduceDIte,
         add_tsub_cancel_left,Fin.eta] at h1
       omega⟩
   have hg_inj:𝓉 gfun:=fun j₁ j₂ h12=>by
     have hval:=congrArg Fin.val h12
     dsimp only [gfun] at hval
     have h1:=hge_m j₁
     have h2:=hge_m j₂
     have heq: aX f (finSumFinEquiv (Sum.inr j₁))= aX f (finSumFinEquiv (Sum.inr j₂)):=by
       have hn1:¬ (m+(j₁:ℕ)< m):=by omega
       have hn2:¬ (m+(j₂:ℕ)< m):=by omega
       simp only [aX,finSumFinEquiv_apply_right,Fin.val_natAdd,hn1,hn2,↓reduceDIte,
         add_tsub_cancel_left,Fin.eta]
       omega
     simpa using finSumFinEquiv.injective (hinj heq)
   let σ: Equiv.Perm (Fin h):=Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
   have hv: cF σ:=fun j=>by
     change (j:ℕ)≤ m+((j:ℕ)+(f j:ℕ)- m)
     have:=hge_m j
     omega
   refine ⟨σ,𝒠.mpr ⟨aY _,hv⟩,?_⟩
   ext j
   change m+((j:ℕ)+(f j:ℕ)- m)-(j:ℕ)=(f j:ℕ)
   have:=hge_m j
   omega
 · intro σ hσ
   have hv:=(𝒠.mp hσ).2
   let fσ: Fin h→ Fin (Z+2):=fun j=>
     ⟨m+(σ j:ℕ)-(j:ℕ),hvalid_lt σ hv j⟩
   have hdeg_fσ: deg fσ= Z:=hvalid_sum σ hv
   rw [hAf_factor fσ hdeg_fσ.le u,hdeg_fσ]
   have hsub:(Matrix.of fun r c: Fin (m+ h)=>s r^ aX fσ c)=
       (𝒣 s).submatrix id (aE (1: Equiv.Perm (Fin m)) σ):=by
     ext r c
     simp only [Matrix.of_apply,Matrix.submatrix_apply,id_eq,Matrix.vandermonde_apply]
     exact congrArg (fun k:ℕ=>s r^k) (ha σ hv c)
   rw [hsub,Matrix.det_permute',em,map_one,one_mul]
   simp only [fσ]
   ring
def dM {m h:ℕ} (s: Fin (m+ h)→ℂ):
   ∃ g:ℂ→ℂ,Differentiable ℂ g ∧
     ∀ u:ℂ,(aF s u).det=
       (-1:ℂ)^(h* m)*(𝒣 s).det*(aN m h:ℂ)* u^(h* m) +
       u^(h* m+1)* g u:=by
 classical
 let Z:ℕ:=h* m
 have hrem:∀ r: Fin (m+ h),∃ R:ℂ→ℂ,Differentiable ℂ R ∧
     ∀ u:ℂ,a0 (- u* s r)=
       (∑ k∈ al (Z+1),(- s r)^k/(k.factorial:ℂ)* u^ k) +
       u^(Z+1)* R u:=fun r=>exp_taylor_rem Z (s r)
 let R: Fin (m+ h)→ℂ→ℂ:=fun r=>(hrem r).choose
 have hR_diff:∀ r,Differentiable ℂ (R r):=fun r=>(hrem r).choose_spec.1
 have hR_eq:∀ r u,a0 (- u* s r)=
     (∑ k∈ al (Z+1),(- s r)^k/(k.factorial:ℂ)* u^ k) +
     u^(Z+1)* R r u:=fun r u=>(hrem r).choose_spec.2 u
 let term (j: Fin h) (t: Fin (Z+2)) (u:ℂ) (r: Fin (m+ h)):ℂ:=
   if (t:ℕ)< Z+1 then
     ((-1:ℂ)^(t:ℕ)/((t:ℕ).factorial:ℂ))* s r^((j:ℕ)+(t:ℕ))
   else
     s r^(j:ℕ)* R r u
 have hcol_expand (j: Fin h) (u:ℂ) (r: Fin (m+ h)):
     s r^(j:ℕ)* a0 (- u* s r)=
       ∑ t: Fin (Z+2),u^(t:ℕ)* term j t u r:=by
   rw [Fin.sum_univ_castSucc]
   have hlast: u^((Fin.last (Z+1):Fin (Z+2)):ℕ)* term j (Fin.last (Z+1)) u r=
       s r^(j:ℕ)*(u^(Z+1)* R r u):=by
     simp only [term,Fin.val_last,lt_self_iff_false,↓reduceIte]
     ring
   rw [hlast,hR_eq r u,mul_add,da]
   congr 1
   rw [← Fin.sum_univ_eq_sum_range]
   refine bT rfl fun k _=>?_
   simp only [term,Fin.val_castSucc,k.isLt,↓reduceIte]
   rw [pow_add,show (- s r)^(k:ℕ)=(-1:ℂ)^(k:ℕ)* s r^(k:ℕ) by rw [← mul_pow];ring]
   ring
 let Af (f: Fin h→ Fin (Z+2)) (u:ℂ):Matrix (Fin (m+ h)) (Fin (m+ h)) ℂ:= Matrix.of fun r c=>
     if hc:(c:ℕ)< m then s r^(c:ℕ)
     else term ⟨(c:ℕ)- m,by omega⟩ (f ⟨(c:ℕ)- m,by omega⟩) u r
 have hAf_diff (f: Fin h→ Fin (Z+2)):Differentiable ℂ (fun u=>(Af f u).det):=by
   have h1:(fun u=>(Af f u).det)=
       fun u=>∑ σ: Equiv.Perm (Fin (m+ h)),
         ((Equiv.Perm.sign σ:ℤ):ℂ)*∏ c: Fin (m+ h),Af f u (σ c) c:=by
     funext u;exact Matrix.det_apply' _
   rw [h1]
   refine Differentiable.fun_sum fun σ _=>Differentiable.const_mul ?_ _
   refine Differentiable.fun_finsetProd fun c _=>?_
   dsimp only [Af,Matrix.of_apply,term]
   split_ifs with hc ht
   · exact differentiable_const _
   · exact differentiable_const _
   · exact (hR_diff (σ c)).const_mul _
 let deg (f: Fin h→ Fin (Z+2)):ℕ:=∑ j: Fin h,(f j:ℕ)
 have hdet_sum (u:ℂ):
     (aF s u).det=∑ f: Fin h→ Fin (Z+2),u^ deg f*(Af f u).det:=by
   rw [Matrix.det_apply']
   have hstep1:∀ σ: Equiv.Perm (Fin (m+ h)),
       ∏ c: Fin (m+ h),aF s u (σ c) c=
         ∑ f: Fin h→ Fin (Z+2),u^ deg f*∏ c: Fin (m+ h),Af f u (σ c) c:=by
     intro σ
     rw [← Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
     have hL:(∏ a: Fin m,aF s u (σ (finSumFinEquiv (Sum.inl a)))
           (finSumFinEquiv (Sum.inl a)))=
         ∏ a: Fin m,s (σ (finSumFinEquiv (Sum.inl a)))^(a:ℕ):=by
       refine 𝒡 rfl fun a _=>?_
       simp [aF,finSumFinEquiv_apply_left,a.isLt]
     have hR:(∏ j: Fin h,aF s u (σ (finSumFinEquiv (Sum.inr j)))
           (finSumFinEquiv (Sum.inr j)))=
         ∑ f: Fin h→ Fin (Z+2),
           u^ deg f*∏ j: Fin h,term j (f j) u (σ (finSumFinEquiv (Sum.inr j))):=by
       have h1:(∏ j: Fin h,aF s u (σ (finSumFinEquiv (Sum.inr j)))
             (finSumFinEquiv (Sum.inr j)))=
           ∏ j: Fin h,∑ t: Fin (Z+2),u^(t:ℕ)* term j t u (σ (finSumFinEquiv (Sum.inr j))):=by
         refine 𝒡 rfl fun j _=>?_
         have bM:¬ (m+(j:ℕ)< m):=by omega
         simp only [aF,Matrix.of_apply,finSumFinEquiv_apply_right,Fin.val_natAdd,
           bM,↓reduceIte,add_tsub_cancel_left]
         exact hcol_expand j u (σ (finSumFinEquiv (Sum.inr j)))
       rw [h1,Fintype.prod_sum]
       refine bT rfl fun f _=>?_
       rw [bP,𝓋]
     rw [hL,hR,da]
     refine bT rfl fun f _=>?_
     rw [← Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
     have hAfL:(∏ a: Fin m,Af f u (σ (finSumFinEquiv (Sum.inl a)))
           (finSumFinEquiv (Sum.inl a)))=
         ∏ a: Fin m,s (σ (finSumFinEquiv (Sum.inl a)))^(a:ℕ):=by
       refine 𝒡 rfl fun a _=>?_
       simp [Af,finSumFinEquiv_apply_left,a.isLt]
     have hAfR:(∏ j: Fin h,Af f u (σ (finSumFinEquiv (Sum.inr j)))
           (finSumFinEquiv (Sum.inr j)))=
         ∏ j: Fin h,term j (f j) u (σ (finSumFinEquiv (Sum.inr j))):=by
       refine 𝒡 rfl fun j _=>?_
       have bM:¬ (m+(j:ℕ)< m):=by omega
       simp only [Af,Matrix.of_apply,finSumFinEquiv_apply_right,Fin.val_natAdd,bM,
         ↓reduceDIte,add_tsub_cancel_left,Fin.eta]
     rw [hAfL,hAfR]
     ring
   simp_rw [hstep1,da]
   rw [Finset.sum_comm]
   refine bT rfl fun f _=>?_
   rw [Matrix.det_apply',da]
   refine bT rfl fun σ _=>by ring
 let aX (f: Fin h→ Fin (Z+2)) (c: Fin (m+ h)):ℕ:=
   if hc:(c:ℕ)< m then (c:ℕ) else ((c:ℕ)- m)+(f ⟨(c:ℕ)- m,by omega⟩:ℕ)
 have hexpCol_sum (f: Fin h→ Fin (Z+2)):
     (∑ c: Fin (m+ h),aX f c)=(∑ k∈ al m,k)+(∑ j∈ al h,j)+ deg f:=by
   rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
   have hL:(∑ a: Fin m,aX f (finSumFinEquiv (Sum.inl a)))=∑ k∈ al m,k:=by
     rw [← Fin.sum_univ_eq_sum_range]
     refine bT rfl fun a _=>?_
     simp [aX,finSumFinEquiv_apply_left,a.isLt]
   have hR:(∑ j: Fin h,aX f (finSumFinEquiv (Sum.inr j)))=
       (∑ j∈ al h,j)+ deg f:=by
     have h1:(∑ j: Fin h,aX f (finSumFinEquiv (Sum.inr j)))=
         ∑ j: Fin h,((j:ℕ)+(f j:ℕ)):=by
       refine bT rfl fun j _=>?_
       have bM:¬ (m+(j:ℕ)< m):=by omega
       simp only [aX,finSumFinEquiv_apply_right,Fin.val_natAdd,bM,↓reduceDIte,
         add_tsub_cancel_left,Fin.eta]
     rw [h1,fc,← Fin.sum_univ_eq_sum_range]
   rw [hL,hR]
   ring
 have hrange_sum:
     (∑ k∈ al (m+ h),k)=(∑ k∈ al m,k)+(∑ j∈ al h,j)+ Z:=by
   rw [Finset.sum_range_add,fc,Finset.sum_const,Finset.card_range,
     smul_eq_mul]
   dsimp [Z];ring
 have hAf_factor (f: Fin h→ Fin (Z+2)) (hf: deg f≤ Z) (u:ℂ):
     (Af f u).det=
       ((-1:ℂ)^deg f*∏ j: Fin h,(((f j:ℕ).factorial:ℂ))⁻¹) *
       (Matrix.of fun r c: Fin (m+ h)=>s r^ aX f c).det:=by
   have hfj_lt:∀ j: Fin h,(f j:ℕ)< Z+1:=fun j=>by
     have hle:(f j:ℕ)≤ deg f:=𝓈 (f:=fun j: Fin h=>(f j:ℕ)) (fun _ _=>Nat.zero_le _) (aY j)
     omega
   let v: Fin (m+ h)→ℂ:=fun c=>
     if hc:(c:ℕ)< m then 1
     else (-1:ℂ)^(f ⟨(c:ℕ)- m,by omega⟩:ℕ)/(((f ⟨(c:ℕ)- m,by omega⟩:ℕ).factorial:ℂ))
   have hmat: Af f u= Matrix.of fun r c=>v c*(Matrix.of fun r c=>s r^ aX f c) r c:=by
     ext r c
     simp only [Af,Matrix.of_apply,v,aX]
     split_ifs with hc
     · ring
     · simp only [term,hfj_lt ⟨(c:ℕ)- m,by omega⟩,↓reduceIte]
   rw [hmat,Matrix.det_mul_row v (Matrix.of fun r c=>s r^ aX f c)]
   congr 1
   rw [← Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
   have hL:(∏ a: Fin m,v (finSumFinEquiv (Sum.inl a)))=1:= Finset.prod_eq_one fun a _=>by simp [v,finSumFinEquiv_apply_left,a.isLt]
   have hR:(∏ j: Fin h,v (finSumFinEquiv (Sum.inr j)))=
       (-1:ℂ)^deg f*∏ j: Fin h,(((f j:ℕ).factorial:ℂ))⁻¹:=by
     have h1:(∏ j: Fin h,v (finSumFinEquiv (Sum.inr j)))=
         ∏ j: Fin h,((-1:ℂ)^(f j:ℕ)*(((f j:ℕ).factorial:ℂ))⁻¹):=by
       refine 𝒡 rfl fun j _=>?_
       have bM:¬ (m+(j:ℕ)< m):=by omega
       simp only [v,finSumFinEquiv_apply_right,Fin.val_natAdd,bM,↓reduceDIte,
         add_tsub_cancel_left,Fin.eta,div_eq_mul_inv]
     rw [h1,bP,𝓋]
   rw [hL,hR,one_mul]
 have hAf_zero_of_lt (f: Fin h→ Fin (Z+2)) (hf: deg f< Z) (u:ℂ):
     (Af f u).det=0:=by
   rw [hAf_factor f hf.le u]
   have hnotinj:¬ 𝓉 (aX f):=by
     intro hinj
     let Img:=am.image (aX f)
     have hcard: Img.card= m+ h:=by
       rw [Finset.card_image_of_injective _ hinj,𝓐,𝓄]
     have hsum_img:(∑ x∈ Img,x)=∑ c: Fin (m+ h),aX f c:= Finset.sum_image fun _ _ _ _ h'=>hinj h'
     have hge:=e6 Img
     rw [hcard,hsum_img,hexpCol_sum,hrange_sum] at hge
     omega
   rw [Function.not_injective_iff] at hnotinj
   rcases hnotinj with ⟨c₁,c₂,heq,hne⟩
   have hzero:(Matrix.of fun r c: Fin (m+ h)=>s r^ aX f c).det=0:= Matrix.det_zero_of_column_eq hne fun r=>by simp [heq]
   rw [hzero,mul_zero]
 have hsum_eqZ:=topTerm s Af hAf_factor
 let g (u:ℂ):ℂ:=
   ∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>Z+1≤ deg f),
     u^(deg f-(Z+1))*(Af f u).det
 refine ⟨g,?_,fun u=>?_⟩
 · refine Differentiable.fun_sum fun f _=>?_
   exact (differentiable_pow _).mul (hAf_diff f)
 · rw [hdet_sum u]
   have hpart:(am: Finset (Fin h→ Fin (Z+2)))=
       (am.filter (fun f=>deg f< Z)∪am.filter (fun f=>deg f= Z)) ∪
       am.filter (fun f=>Z+1≤ deg f):=by
     ext f;simp only [aY,eX,𝒠,true_and,true_iff]
     omega
   have hd1: Disjoint (am.filter (fun f: Fin h→ Fin (Z+2)=>deg f< Z))
       (am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z)):=by
     rw [𝓎];intro _ _ h1 h2;omega
   have hd2: Disjoint
       (am.filter (fun f: Fin h→ Fin (Z+2)=>deg f< Z) ∪
         am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z))
       (am.filter (fun f: Fin h→ Fin (Z+2)=>Z+1≤ deg f)):=by
     rw [Finset.disjoint_left]
     intro f hf1 hf2
     simp only [eX,𝒠,aY,true_and] at hf1 hf2
     omega
   rw [hpart,Finset.sum_union hd2,Finset.sum_union hd1]
   have hlt0:(∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f< Z),
       u^ deg f*(Af f u).det)=0:= Finset.sum_eq_zero fun f hf=>by
       rw [hAf_zero_of_lt f (𝒠.mp hf).2 u,mul_zero]
   have heqZ_term:(∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z),
       u^ deg f*(Af f u).det)=
       (-1:ℂ)^Z*(𝒣 s).det*(aN m h:ℂ)* u^ Z:=by
     calc (∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z),
             u^ deg f*(Af f u).det)
         = ∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z),
             u^ Z*(Af f u).det:=bT rfl fun f hf=>by rw [(𝒠.mp hf).2]
       _= u^ Z*∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>deg f= Z),(Af f u).det:=
           (da _ _ _).symm
       _=(-1:ℂ)^Z*(𝒣 s).det*(aN m h:ℂ)* u^ Z:=by
           rw [hsum_eqZ u];ring
   have hgt_term:(∑ f∈ am.filter (fun f: Fin h→ Fin (Z+2)=>Z+1≤ deg f),
       u^ deg f*(Af f u).det)= u^(Z+1)* g u:=by
     dsimp only [g]
     rw [da]
     refine bT rfl fun f hf=>?_
     have hge:=(𝒠.mp hf).2
     rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hge]
   rw [hlt0,zero_add,heqZ_term,hgt_term]
def cT {m h:ℕ} (s: Fin (m+ h)→ℂ)
   (hs:𝓉 s) (c₀:ℂ) {r:ℝ} (hr:0< r):
   Real.circleAverage
     (fun u:ℂ=>a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ))* bS s u) 0 r=
     (aN m h:ℂ):=by
 have hV_ne:(𝒣 s).det≠0:=by
   rw [Matrix.det_vandermonde]
   refine 𝓒.mpr fun i _=>𝓒.mpr fun j hj=>?_
   exact sub_ne_zero.mpr fun heq=>(ne_of_gt (Finset.mem_Ioi.mp hj)) (hs heq)
 have hsign_ne:(-1:ℂ)^(h* m)≠0:=pow_ne_zero _ (by norm_num)
 have hden_ne:(-1:ℂ)^(h* m)*(𝒣 s).det≠0:=mul_ne_zero hsign_ne hV_ne
 obtain ⟨g,dc,hg_eq⟩:=dM s
 let H:ℂ→ℂ:=fun u=>a0 (- u* c₀)*((aN m h:ℂ)+ u*(g u/((-1:ℂ)^(h* m)*(𝒣 s).det)))
 have hH_diff: Differentiable ℂ H:=by
   unfold H
   refine Differentiable.mul (by fun_prop) ?_
   exact (differentiable_const _).add (differentiable_id.mul (dc.div_const _))
 have hH_eq:∀ u:ℂ,u≠0→
     a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ))* bS s u= H u:=by
   intro u hu
   have h1:=b2 s hs u
   have h2:=hg_eq u
   have h3:(-1:ℂ)^(h* m)*(𝒣 s).det* bS s u=
       (-1:ℂ)^(h* m)*(𝒣 s).det*(aN m h:ℂ)* u^(h* m) +
       u^(h* m+1)* g u:=h1.symm.trans h2
   have h4: u^(-((h* m:ℕ):ℤ))* bS s u=
       (aN m h:ℂ)+ u*(g u/((-1:ℂ)^(h* m)*(𝒣 s).det)):=by
     rw [_root_.zpow_neg,zpow_natCast]
     have huZ: u^(h* m)≠0:=pow_ne_zero _ hu
     have d6:((-1:ℂ)^(h* m)*(𝒣 s).det* u^(h* m)) *
         ((u^(h* m))⁻¹* bS s u)=
         ((-1:ℂ)^(h* m)*(𝒣 s).det* u^(h* m)) *
         ((aN m h:ℂ)+ u*(g u/((-1:ℂ)^(h* m)*(𝒣 s).det))):=by
       calc ((-1:ℂ)^(h* m)*(𝒣 s).det* u^(h* m)) *
             ((u^(h* m))⁻¹* bS s u)
           = (-1:ℂ)^(h* m)*(𝒣 s).det* bS s u:=by
             field_simp [huZ]
         _=(-1:ℂ)^(h* m)*(𝒣 s).det*(aN m h:ℂ)* u^(h* m) +
             u^(h* m+1)* g u:=h3
         _=((-1:ℂ)^(h* m)*(𝒣 s).det* u^(h* m)) *
             ((aN m h:ℂ)+ u*(g u/((-1:ℂ)^(h* m)*(𝒣 s).det))):=by
             rw [pow_succ]
             field_simp [hden_ne]
     exact mul_left_cancel₀ (mul_ne_zero hden_ne huZ) d6
   dsimp only [H]
   rw [mul_assoc,h4]
 have havg_H: Real.circleAverage H 0 r= H 0:=by
   have hdc: DiffContOnCl ℂ H (Metric.ball 0 |r|):=hH_diff.diffContOnCl
   exact hdc.circleAverage
 have havg_eq: Real.circleAverage
     (fun u:ℂ=>a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ))* bS s u) 0 r= Real.circleAverage H 0 r:=by
   rw [Real.circleAverage_def,Real.circleAverage_def]
   congr 1
   refine intervalIntegral.integral_congr fun θ _=>?_
   apply hH_eq
   have hnorm:‖circleMap (0:ℂ) r θ‖= r:=by
     simpa [Metric.mem_sphere,dist_zero_right] using circleMap_mem_sphere (0:ℂ) hr.le θ
   intro h0
   rw [h0,norm_zero] at hnorm
   linarith
 rw [havg_eq,havg_H]
 simp [H]
def cA {α: Type*} [DecidableEq α]
   (aB: Finset α) (m h:ℕ) (hcard: aB.card= m+ h)
   (s:α→ℂ) (hs: Set.InjOn s (aB: Set α)) (c₀:ℂ) {r:ℝ} (hr:0< r):
   Real.circleAverage
     (fun u:ℂ=>a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ)) *
         ∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,s j) /
             ∏ i∈ aB \ S,∏ j∈ S,(s i- s j)) 0 r=
     (aN m h:ℂ):=by
 classical
 let e: Fin (m+ h) ≃ aB:=(aB.equivFinOfCardEq hcard).symm
 let s':Fin (m+ h)→ℂ:=fun k=>s (e k).1
 have hs':𝓉 s':=fun k₁ k₂ heq=>by
   have hsub:(e k₁:α)=(e k₂:α):=hs (e k₁).2 (e k₂).2 heq
   exact e.injective (Subtype.ext hsub)
 have hphi_eq:∀ u:ℂ,
     (∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,s j)/∏ i∈ aB \ S,∏ j∈ S,(s i- s j))=
     bS s' u:=by
   intro u
   unfold bS
   symm
   refine Finset.sum_bij (fun T _=>T.image (fun k=>(e k:α))) ?_ ?_ ?_ ?_
   · intro T hT
     rcases 𝒷.mp hT with ⟨_,hTcard⟩
     rw [𝒷]
     refine ⟨fun x hx=>?_,?_⟩
     · rcases cX.mp hx with ⟨k,_,rfl⟩
       exact (e k).2
     · rw [Finset.card_image_of_injective _ (fun k₁ k₂ heq=>e.injective (Subtype.ext heq)),hTcard]
   · intro T₁ _ T₂ _ heq
     ext k
     have eA:𝓉 (fun k: Fin (m+ h)=>(e k:α)):=
       fun k₁ k₂ h'=>e.injective (Subtype.ext h')
     have:= Finset.ext_iff.mp heq (e k:α)
     simpa [cX,eA.eq_iff] using this
   · intro S hS
     rcases 𝒷.mp hS with ⟨hSsub,hScard⟩
     let T: Finset (Fin (m+ h)):=am.filter (fun k=>(e k:α)∈ S)
     have himg: T.image (fun k=>(e k:α))= S:=by
       ext x
       simp only [cX,T,𝒠,aY,true_and]
       constructor
       · rintro ⟨k,hk,rfl⟩;exact hk
       · intro hx
         refine ⟨e.symm ⟨x,hSsub hx⟩,?_,?_⟩
         · simpa [e.apply_symm_apply] using hx
         · exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hSsub hx⟩)
     have hTcard: T.card= h:=by
       have eA:𝓉 (fun k: Fin (m+ h)=>(e k:α)):=
         fun k₁ k₂ h'=>e.injective (Subtype.ext h')
       rw [← Finset.card_image_of_injective T eA,himg,hScard]
     exact ⟨T,𝒷.mpr ⟨Finset.subset_univ _,hTcard⟩,himg⟩
   · intro T _
     have eA:𝓉 (fun k: Fin (m+ h)=>(e k:α)):=
       fun k₁ k₂ h'=>e.injective (Subtype.ext h')
     have hsum_eq:(∑ j∈ T.image (fun k=>(e k:α)),s j)=∑ k∈ T,s' k:= Finset.sum_image fun _ _ _ _ h'=>eA h'
     have hcompl_eq: aB \ T.image (fun k=>(e k:α))= Tᶜ.image (fun k=>(e k:α)):=by
       ext x
       simp only [Finset.mem_sdiff,cX,Finset.mem_compl]
       constructor
       · rintro ⟨hx,hnot⟩
         refine ⟨e.symm ⟨x,hx⟩,fun hmem=>hnot ⟨e.symm ⟨x,hx⟩,hmem,
           congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩,
           congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
       · rintro ⟨k,hk,rfl⟩
         refine ⟨(e k).2,fun ⟨k',hk',heq⟩=>hk ?_⟩
         rwa [eA heq] at hk'
     rw [hsum_eq,hcompl_eq,Finset.prod_image (fun _ _ _ _ h'=>eA h')]
     congr 1
     refine 𝒡 rfl fun k₁ _=>?_
     rw [Finset.prod_image (fun _ _ _ _ h'=>eA h')]
 simpa only [hphi_eq] using cT s' hs' c₀ hr
end OMA.bY
namespace OMA.bV
open OMA.S_arxiv_2611_22414 OMA.aC
open OMA.bc OMA.bY OMA.bZ
open Complex Real Filter MeasureTheory Set Metric
open scoped BigOperators Topology
private def uniformShell {N n L:ℕ} {ν e:Fin N→ℕ}
   (he:∑ j,e j= n) (hlo:levelsBelow ν L< n) (hhi:n≤ levelsBelow ν (L+1))
   (bt:∀ j,L-ν j≤ e j ∧ e j≤ L+1-ν j):
 let μ:=shellSize ν L
 let h:=n- levelsBelow ν L
 let m:=μ- h
 let Z:=∑ i,∑ j∈ am.erase i,
   ((al (e j)).filter (fun l=>ν i+ e i=ν j+ l)).card
 let scalar:=∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)
 let own:=∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)
 let bR:=∏ i,∏ j∈ am.erase i,
   ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)
 let Q:=∏ j,∏ v∈ Finset.Icc 1 n,𝒤 (((ν j:ℝ)+ v)/2)
 let Emin:ℕ:=∑ j,∑ l∈ al (e j),(ν j+ l)
 let aB: Finset (Fin N):=am.filter (fun j: Fin N=>ν j≤ L)
 let c₀:ℂ:=∑ j: Fin N,((L-ν j:ℕ):ℂ)*(ac j:ℂ)
 let ek:ℝ:=(scalar* own* bR)/(gammaSuperfactorial n* Q)
 let a3:ℝ:=gammaSuperfactorial n* Q
 let F (x:ℝ) (u:ℂ):ℂ:=
   ((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
   ((𝒤 (1/2)^n/((n.factorial:ℝ)* a3):ℝ):ℂ) *
   ar ν x (aa x u) (fun _=>∅) n (fun _=>(1:ℝ)/8)
 let Ainf (u:ℂ):ℂ:=
   (ek:ℂ) *
   (a0 (- u* c₀)* u^(-(Z:ℤ)) *
     ∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,(ac j:ℂ)) /
         ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))
 0<a3→∀ ε>0,∀ᶠ x:ℝ in atTop,∀ u∈ Metric.sphere (0:ℂ) 1,‖F x u- Ainf u‖≤ε:=by
 classical
 intro μ h m Z scalar own bR Q Emin aB c₀ ek a3 F Ainf cU
 have hZ_eq: Z= h* m:=zero_gap_count_H2 he bt
 intro ε hε
 let GS: Finset (Fin N→ Finset ℕ):=(aB.powersetCard h).image (az ν L)
 let fd: Finset (Fin N→ Finset ℕ):=(aT ν n (L+1)) \ GS
 have hGS_sub: GS⊆ aT ν n (L+1):=by
   intro A hA
   rcases cX.mp hA with ⟨S,hS,rfl⟩
   exact (b6 hlo hhi hS).2.2.1
 have hgs_inj: Set.InjOn (az ν L) (aB.powersetCard h: Set (Finset (Fin N))):=by
   intro S₁ hS₁ S₂ hS₂ heq
   rcases 𝒷.mp hS₁ with ⟨hsub₁,_⟩
   rcases 𝒷.mp hS₂ with ⟨hsub₂,_⟩
   ext j
   have hj:=congrArg Finset.card (congrFun heq j)
   simp only [az,Finset.card_range,bJ] at hj
   by_cases h1: j∈ S₁ <;> by_cases h2: j∈ S₂
   · exact ⟨fun _=>h2,fun _=>h1⟩
   · have hν:ν j≤ L:=(𝒠.mp (hsub₁ h1)).2
     simp only [h1,h2,↓reduceIte] at hj;omega
   · have hν:ν j≤ L:=(𝒠.mp (hsub₂ h2)).2
     simp only [h1,h2,↓reduceIte] at hj;omega
   · exact ⟨fun h=>absurd h h1,fun h=>absurd h h2⟩
 let η_gs:ℝ:=(ε/2)* a3/(((aB.powersetCard h).card:ℝ)+1)
 have hη_gs_pos:0<η_gs:=by positivity
 have hGS_ev:∀ᶠ x:ℝ in atTop,∀ S∈ aB.powersetCard h,∀ u∈ Metric.sphere (0:ℂ) 1,
     ‖((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
         ((𝒤 (1/2)^n:ℝ):ℂ)* ap ν x (aa x u) (az ν L S) -
       ((scalar* own* bR:ℝ):ℂ)* a0 (- u* c₀)* u^(-(Z:ℤ)) *
         (a0 (- u*∑ j∈ S,(ac j:ℂ)) /
           ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))‖≤η_gs:=by
   rw [eventually_all_finset]
   intro S hS
   simpa only [hZ_eq] using ee he hlo hhi bt hS η_gs hη_gs_pos
 let η_non:ℝ:=(ε/2)/((fd.card:ℝ)+1)
 have hη_non_pos:0<η_non:=by positivity
 have hNonGS_ev:∀ᶠ x:ℝ in atTop,∀ A∈ fd,∀ u∈ Metric.sphere (0:ℂ) 1,
     ‖((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
       ((𝒤 (1/2)^n/((n.factorial:ℝ)* a3):ℝ):ℂ) *
       (((n.descFactorial (af A):ℕ):ℂ) *
         ap ν x (aa x u) A *
         ar ν x (aa x u) A (n- af A) (fun _=>-(L:ℝ)/2-1/8))‖≤η_non:=by
   rw [eventually_all_finset]
   intro A hA
   have hA_reach: A∈ aT ν n (L+1):=(Finset.mem_sdiff.mp hA).1
   have hA_notGS:∀ S∈ aB.powersetCard h,A≠ az ν L S:=fun S hS hAS=>
     (Finset.mem_sdiff.mp hA).2 (cX.mpr ⟨S,hS,hAS.symm⟩)
   exact cx he hlo hhi bt Z a3 hA_reach hA_notGS η_non hη_non_pos
 filter_upwards [eventually_gt_atTop (bq (64*((N:ℝ)+1))),hGS_ev,hNonGS_ev]
   with x hx hGS_x hNonGS_x u hu
 have hx1:1< x:=lt_trans (by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by positivity)) hx
 have hx0:0< x:=by linarith
 have be:‖u‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using hu
 have eD:∀ j,‖aa x u j‖ < 1/32:=fun j=>aZ hx (by linarith) j
 have dP:∀ i j: Fin N,i≠ j→ aa x u i≠ aa x u j:=fun i j hij h0=>
   bX hx be i j hij 0 (by simpa [sub_eq_zero] using h0)
 have eB:=fullShift ν n hx0 (aa x u) eD dP L
 let pref:ℂ:=((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
   ((𝒤 (1/2)^n/((n.factorial:ℝ)* a3):ℝ):ℂ)
 have hF_split: F x u=
     (∑ S∈ aB.powersetCard h,
       ((a3:ℝ):ℂ)⁻¹ *
         (((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
           ((𝒤 (1/2)^n:ℝ):ℂ)* ap ν x (aa x u) (az ν L S))) +
     (∑ A∈ fd,
       pref*(((n.descFactorial (af A):ℕ):ℂ) *
         ap ν x (aa x u) A *
         ar ν x (aa x u) A (n- af A) (fun _=>-(L:ℝ)/2-1/8))):=by
   dsimp only [F,pref]
   rw [eB,da]
   rw [← Finset.sum_sdiff hGS_sub,add_comm]
   congr 1
   rw [Finset.sum_image hgs_inj]
   refine bT rfl fun S hS=>?_
   have htc:=(b6 hlo hhi hS).2.2.2
   rw [htc,Nat.descFactorial_self,Nat.sub_self,mixedInt_zero,mul_one]
   have hfac_ne:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
   have hden_ne:(a3:ℂ)≠0:=𝓇.mpr cU.ne'
   push_cast
   field_simp [hfac_ne,hden_ne]
 have hAinf_sum: Ainf u=
     ∑ S∈ aB.powersetCard h,
       ((a3:ℝ):ℂ)⁻¹ *
         (((scalar* own* bR:ℝ):ℂ)* a0 (- u* c₀)* u^(-(Z:ℤ)) *
           (a0 (- u*∑ j∈ S,(ac j:ℂ)) /
             ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))):=by
   dsimp only [Ainf,ek,a3]
   rw [da,da]
   refine bT rfl fun S _=>?_
   push_cast;ring
 rw [hF_split,hAinf_sum,add_sub_right_comm,← Finset.sum_sub_distrib]
 let es (S: Finset (Fin N)):ℂ:=
   ((a3:ℝ):ℂ)⁻¹ *
     (((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
         ((𝒤 (1/2)^n:ℝ):ℂ)* ap ν x (aa x u) (az ν L S) -
       ((scalar* own* bR:ℝ):ℂ)* a0 (- u* c₀)* u^(-(Z:ℤ)) *
         (a0 (- u*∑ j∈ S,(ac j:ℂ)) /
           ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ))))
 let dH (A: Fin N→ Finset ℕ):ℂ:=
   pref*(((n.descFactorial (af A):ℕ):ℂ) *
     ap ν x (aa x u) A *
     ar ν x (aa x u) A (n- af A) (fun _=>-(L:ℝ)/2-1/8))
 have hsum_diff:(∑ S∈ aB.powersetCard h,
     (((a3:ℝ):ℂ)⁻¹ *
         (((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
           ((𝒤 (1/2)^n:ℝ):ℂ)* ap ν x (aa x u) (az ν L S)) -
       ((a3:ℝ):ℂ)⁻¹ *
         (((scalar* own* bR:ℝ):ℂ)* a0 (- u* c₀)* u^(-(Z:ℤ)) *
           (a0 (- u*∑ j∈ S,(ac j:ℂ)) /
             ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ))))))=
     ∑ S∈ aB.powersetCard h,es S:=bT rfl fun S _=>by dsimp only [es];rw [mul_sub]
 rw [hsum_diff]
 have h1_le:‖∑ S∈ aB.powersetCard h,es S‖≤ε/2:=by
   calc ‖∑ S∈ aB.powersetCard h,es S‖
       ≤ ∑ S∈ aB.powersetCard h,‖es S‖:=norm_sum_le _ _
     _≤∑ _S∈ aB.powersetCard h,(a3⁻¹*η_gs):=by
         refine Finset.sum_le_sum fun S hS=>?_
         dsimp only [es]
         rw [norm_mul,norm_inv,𝓀,Real.norm_of_nonneg cU.le]
         exact mul_le_mul_of_nonneg_left (hGS_x S hS u hu) (inv_nonneg.mpr cU.le)
     _=((aB.powersetCard h).card:ℝ)*(a3⁻¹*η_gs):=by simp
     _≤ε/2:=by
         dsimp [η_gs]
         have hcan: a3⁻¹*((ε/2)* a3/(((aB.powersetCard h).card:ℝ)+1))=
             (ε/2)/(((aB.powersetCard h).card:ℝ)+1):=by
           field_simp [cU.ne']
         rw [hcan,mul_div_assoc',div_le_iff₀ (by positivity)]
         linarith only [hε]
 have h2_le:‖∑ A∈ fd,dH A‖≤ε/2:=by
   calc ‖∑ A∈ fd,dH A‖
       ≤ ∑ A∈ fd,‖dH A‖:=norm_sum_le _ _
     _≤∑ _A∈ fd,η_non:= Finset.sum_le_sum fun A hA=>hNonGS_x A hA u hu
     _=(fd.card:ℝ)*η_non:=by simp
     _≤ε/2:=by
         dsimp [η_non]
         rw [mul_div_assoc',div_le_iff₀ (by positivity)]
         linarith only [hε]
 calc ‖(∑ S∈ aB.powersetCard h,es S)+∑ A∈ fd,dH A‖
     ≤ ‖∑ S∈ aB.powersetCard h,es S‖+‖∑ A∈ fd,dH A‖:=norm_add_le _ _
   _≤ε/2+ε/2:=add_le_add h1_le h2_le
   _=ε:=add_halves ε
def H2_proof: OMA.aC.H2:=by
 classical
 intro N n hN hn ν e L he hlo hhi bt
 dsimp only
 let C:=occupationCost n ν e
 let μ:=shellSize ν L
 let h:=n- levelsBelow ν L
 let m:=μ- h
 let D:=aN m h
 let a:ℝ:=(C:ℝ)/2
 let Z:=∑ i,∑ j∈ am.erase i,
   ((al (e j)).filter (fun l=>ν i+ e i=ν j+ l)).card
 let scalar:=∏ j,∏ k∈ al (e j),𝒤 (((ν j:ℝ)+(1+ k:ℕ))/2)
 let own:=∏ j,∏ k∈ al (e j),𝒤 (((e j:ℝ)-(k:ℝ))/2)
 let bR:=∏ i,∏ j∈ am.erase i,
   ∏ l∈(al (e j)).filter (fun l=>ν i+ e i≠ν j+ l),𝒤 (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)
 let Q:=∏ j,∏ v∈ Finset.Icc 1 n,𝒤 (((ν j:ℝ)+ v)/2)
 let Emin:ℕ:=∑ j,∑ l∈ al (e j),(ν j+ l)
 let aB: Finset (Fin N):=am.filter (fun j: Fin N=>ν j≤ L)
 let c₀:ℂ:=∑ j: Fin N,((L-ν j:ℕ):ℂ)*(ac j:ℂ)
 have hZ_eq: Z= h* m:=zero_gap_count_H2 he bt
 have hh_le_μ: h≤μ:=by
   have hlev:=levelsBelow_succ ν L
   dsimp [h,μ];omega
 have hshell_card: aB.card= m+ h:=by
   change μ= m+ h;dsimp [m];omega
 have hsf_pos:0< gammaSuperfactorial n:=by
   unfold gammaSuperfactorial
   refine Finset.prod_pos fun t ht=>Real.Gamma_pos_of_pos ?_
   have:1≤ t:=(Finset.mem_Icc.mp ht).1
   positivity
 have hQ_pos:0< Q:=by
   refine Finset.prod_pos fun j _=>Finset.prod_pos fun v hv=>Real.Gamma_pos_of_pos ?_
   have:1≤ v:=(Finset.mem_Icc.mp hv).1
   positivity
 let ek:ℝ:=(scalar* own* bR)/(gammaSuperfactorial n* Q)
 let a3:ℝ:=gammaSuperfactorial n* Q
 have cU:0< a3:=mul_pos hsf_pos hQ_pos
 let F (x:ℝ) (u:ℂ):ℂ:=
   ((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
   ((𝒤 (1/2)^n/((n.factorial:ℝ)* a3):ℝ):ℂ) *
   ar ν x (aa x u) (fun _=>∅) n (fun _=>(1:ℝ)/8)
 let Ainf (u:ℂ):ℂ:=
   (ek:ℂ) *
   (a0 (- u* c₀)* u^(-(Z:ℤ)) *
     ∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,(ac j:ℂ)) /
         ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))
 have havg_Ainf: Real.circleAverage Ainf 0 1=((D* ek:ℝ):ℂ):=by
   have hs_inj: Set.InjOn (fun j: Fin N=>(ac j:ℂ)) (aB: Set (Fin N)):=by
     intro i _ j _ heq
     dsimp only [ac] at heq
     exact Fin.ext (by exact_mod_cast heq)
   have hgr:=cA aB m h hshell_card
     (fun j: Fin N=>(ac j:ℂ)) hs_inj c₀ zero_lt_one
   have hmul: Real.circleAverage (fun u:ℂ=>(ek:ℂ) *
       (a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ)) *
         ∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,(ac j:ℂ)) /
             ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))) 0 1=
       (ek:ℂ)* Real.circleAverage (fun u:ℂ=>a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ)) *
         ∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,(ac j:ℂ)) /
             ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ))) 0 1:=by
     simpa only [smul_eq_mul] using
       Real.circleAverage_fun_smul (a:=(ek:ℂ)) (c:=(0:ℂ)) (R:=(1:ℝ))
         (f:=fun u:ℂ=>a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ)) *
           ∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,(ac j:ℂ)) /
               ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ)))
   have hAinf_eq: Ainf= fun u=>(ek:ℂ) *
       (a0 (- u* c₀)* u^(-((h* m:ℕ):ℤ)) *
         ∑ S∈ aB.powersetCard h,a0 (- u*∑ j∈ S,(ac j:ℂ)) /
             ∏ i∈ aB \ S,∏ j∈ S,((ac i:ℂ)-(ac j:ℂ))):=by
     funext u;simp [Ainf,hZ_eq]
   rw [hAinf_eq,hmul,hgr]
   dsimp [D];push_cast;ring
 have hAinf_int: CircleIntegrable Ainf 0 1:=by
   have hcont: ContinuousOn Ainf (Metric.sphere 0 1):=by
     unfold Ainf
     refine ContinuousOn.mul continuousOn_const ?_
     refine ContinuousOn.mul ?_ ?_
     · refine ContinuousOn.mul (by fun_prop) ?_
       exact continuousOn_id.zpow₀ (-(Z:ℤ)) fun u hu=>Or.inl (by
         intro h0;simp only [id_eq] at h0
         rw [Metric.mem_sphere,dist_zero_right,h0,norm_zero] at hu;norm_num at hu)
     · refine continuousOn_finsetSum _ fun S _=>ContinuousOn.div (by fun_prop) continuousOn_const ?_
       intro _ _
       refine 𝓒.mpr fun i hi=>𝓒.mpr fun j hj=>?_
       have hij: i≠ j:=fun h'=>(Finset.mem_sdiff.mp hi).2 (h' ▸ hj)
       refine sub_ne_zero.mpr fun h0=>hij (Fin.ext ?_)
       unfold ac at h0;exact_mod_cast h0
   exact hcont.circleIntegrable zero_le_one
 have hF_unif:=uniformShell he hlo hhi bt cU
 have hF0_tendsto: Tendsto (fun x:ℝ=>F x 0) atTop (𝓝 ((D* ek:ℝ):ℂ)):=by
   rw [Metric.tendsto_nhds]
   intro ε hε
   filter_upwards [eventually_gt_atTop (bq (64*((N:ℝ)+1))),hF_unif (ε/2) (half_pos hε)]
     with x hx hbound
   rw [dist_eq_norm,← havg_Ainf]
   have hF_diff: DiffContOnCl ℂ (F x) (Metric.ball 0 1):=by
     have hM:=ec ν n hx
     exact ⟨hM.1.const_mul _,hM.2.const_mul _⟩
   have hcc:=b1 zero_lt_one (F x) Ainf hF_diff hAinf_int hbound
   linarith
 have hRe:=(Complex.continuous_re.continuousAt.tendsto.comp hF0_tendsto)
 simp only [𝒿] at hRe
 refine hRe.congr' ?_
 filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
 have hx0:0< x:=by linarith
 have ha_split:(a:ℝ)-(n:ℝ)*((n:ℝ)+1)/4=(Emin:ℝ)/2:=by
   have hdvd:2 ∣ n*(n+1):=Nat.even_mul_succ_self n |>.two_dvd
   have hC_eq:(C:ℝ)=((n:ℝ)*((n:ℝ)+1))/2+(Emin:ℝ):=by
     dsimp only [C,occupationCost,Emin]
     rw [Nat.cast_add,Nat.cast_div hdvd (by norm_num)]
     push_cast;rfl
   dsimp [a];rw [hC_eq];ring
 have hx_pow_eq: x^ a* x^(-((n:ℝ)*((n:ℝ)+1)/4))= x^((Emin:ℝ)/2):=by
   rw [← Real.rpow_add hx0,← sub_eq_add_neg,ha_split]
 have hM0_eq: ar ν x (aa x 0) (fun _=>∅) n (fun _=>(1:ℝ)/8)=
     (((2* Real.pi)^n:ℝ):ℂ)⁻¹ *
     ∫ w: Fin n→ℝ,
       (∏ i: Fin n,(x:ℂ)^((1/8:ℂ)+ I*(w i:ℂ))*𝒝 (1/2-((1/8:ℂ)+ I*(w i:ℂ))) *
           ∏ j: Fin N,𝒝 ((ν j:ℂ)/2+((1/8:ℂ)+ I*(w i:ℂ)))) *
       ∏ i: Fin n,∏ k∈ am.filter (fun k: Fin n=>i< k),
         -(((1/8:ℂ)+ I*(w i:ℂ))-((1/8:ℂ)+ I*(w k:ℂ)))* eh ((Real.pi:ℂ)*(((1/8:ℂ)+ I*(w i:ℂ))-((1/8:ℂ)+ I*(w k:ℂ)))):=by
   unfold ar
   have hpi:((2*(Real.pi:ℂ))⁻¹^ n)=(((2* Real.pi)^n:ℝ):ℂ)⁻¹:=by
     rw [inv_pow];push_cast;rfl
   rw [hpi]
   congr 1
   refine integral_congr_ae (ae_of_all _ fun w=>?_)
   unfold ak ai OMA.ad.b0 ab aa
   simp only [zero_div,zero_mul,add_zero,Finset.prod_empty,mul_one]
   congr 1
   · refine 𝒡 rfl fun i _=>?_
     rw [mul_comm (w i:ℂ) I];push_cast;rfl
   · refine 𝒡 rfl fun i _=>𝒡 rfl fun k _=>?_
     rw [mul_comm (w i:ℂ) I,mul_comm (w k:ℂ) I];push_cast;rfl
 change (F x 0).re=_
 dsimp only [F]
 have hreal_pref:
     ((x^((Emin:ℝ)/2)/(𝒧 x)^Z:ℝ):ℂ) *
       ((𝒤 (1/2)^n/((n.factorial:ℝ)* a3):ℝ):ℂ) *
       (((2* Real.pi)^n:ℝ):ℂ)⁻¹=
     (((x^ a/(𝒧 x)^Z *
       (𝒤 (1/2)^n/((n.factorial:ℝ)* gammaSuperfactorial n) *
         x^(-((n:ℝ)*((n:ℝ)+1)/4))/(Q*(2* Real.pi)^n))):ℝ):ℂ):=by
   rw [← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul]
   congr 1
   rw [← hx_pow_eq]
   dsimp [a3]
   ring
 rw [hM0_eq,← mul_assoc _ (((2* Real.pi)^n:ℝ):ℂ)⁻¹,hreal_pref,Complex.re_ofReal_mul,mul_assoc]
end OMA.bV
end
namespace OMA.aC
open OMA.S_arxiv_2611_22414
open Filter MeasureTheory Set Real ProbabilityTheory
open scoped Topology BigOperators NNReal
private def fg {a K c:ℝ} {q:ℕ} {J:ℝ→ℝ} (hc:0< c)
   (h: Tendsto (fun x:ℝ=>x^ a/(Real.log x)^q* J x) atTop (𝓝 K)):
   Tendsto (fun t:ℝ=>t^ a/(Real.log t)^q* J (c* t)) atTop (𝓝 (K/ c^ a)):=by
 have hct: Tendsto (fun t:ℝ=>c* t) atTop atTop:=tendsto_id.const_mul_atTop hc
 have hr: Tendsto (fun t:ℝ=>1+ Real.log c/ Real.log t) atTop (𝓝 1):=by
   have hz:=(tendsto_const_nhds (x:=Real.log c)).div_atTop Real.tendsto_log_atTop
   simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hz
 have hadj:=(((h.comp hct).mul (hr.pow q)).div_const (c^ a))
 simp only [one_pow,mul_one] at hadj
 apply hadj.congr'
 filter_upwards [eventually_gt_atTop (1:ℝ),hct.eventually (eventually_gt_atTop (1:ℝ))] with t ht hct'
 change ((c* t)^a/ Real.log (c* t)^q* J (c* t))*(1+ Real.log c/ Real.log t)^q/ c^ a=_
 have ht0:0< t:=by linarith
 have hlog: Real.log t≠0:=(Real.log_pos ht).ne'
 have hsum: Real.log c+ Real.log t≠0:=by
   rw [← Real.log_mul hc.ne' ht0.ne'];exact (Real.log_pos hct').ne'
 have hratio:1+ Real.log c/ Real.log t=(Real.log c+ Real.log t)/ Real.log t:=by
   field_simp;ring
 rw [hratio,Real.mul_rpow hc.le ht0.le,Real.log_mul hc.ne' ht0.ne',div_pow]
 field_simp [hsum,hlog,(Real.rpow_pos_of_pos hc a).ne']
namespace Taub
noncomputable section
private def weight (a:ℝ) (q:ℕ) (t:ℝ):=t^ a/(Real.log t)^q
private def c9 {a t:ℝ} (q:ℕ) (ht:1< t):0< weight a q t:=by
   exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Real.log_pos ht) _)
private def dilation {a A:ℝ} {q:ℕ} {Z:ℝ→ℝ}
     (h: Tendsto (fun t=>weight a q t* Z t) atTop (𝓝 A)) {c:ℝ} (hc:0< c):
     Tendsto (fun t=>weight a q t* Z (c* t)) atTop (𝓝 (A/ c^ a)):=by
   exact fg hc h
private def y (s:ℝ):=Real.exp (- s)
private def y_mem {s:ℝ} (hs:0≤ s):y s∈ Icc (0:ℝ) 1:=
   ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
private def y_pow (s:ℝ) (k:ℕ):y s* y s^ k= Real.exp (-((k+1:ℝ)* s)):=by
   dsimp only [y]
   rw [← Real.exp_nat_mul,← Real.exp_add]
   congr 1
   ring
private def bL {a:ℝ} (ha:0< a):
     IntegrableOn (fun s:ℝ=>s^(a-1)* y s) (Ioi 0):=by
   simpa [y] using (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=a-1) (b:=1)
     (by linarith) (by norm_num) (by norm_num))
private def gamma_moment {a:ℝ} (ha:0< a) (k:ℕ):
     (∫ s:ℝ in Ioi 0,(s^(a-1)* y s)* y s^ k)=
       Real.Gamma a/(k+1:ℝ)^a:=by
   simp_rw [mul_assoc,y_pow]
   rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity),
     Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]
   ring
private def integral_y_pow {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω)
     (X:Ω→ℝ) (t:ℝ) (k:ℕ):
     (∫ x,y (t* X x)* y (t* X x)^k ∂P)=
     ∫ x,Real.exp (-((k+1:ℝ)* t)* X x) ∂P:=by
   apply integral_congr_ae
   filter_upwards with x
   rw [y_pow]
   congr 1
   ring
private def tilted_moment {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω) (X:Ω→ℝ)
     {a A:ℝ} {q:ℕ}
     (hl: Tendsto (fun t=>weight a q t*∫ x,Real.exp (- t* X x) ∂P) atTop (𝓝 A))
     (k:ℕ):
     Tendsto (fun t=>weight a q t *
       ∫ x,Real.exp (-(t* X x))* Real.exp (-(t* X x))^k ∂P)
       atTop (𝓝 (A/(k+1:ℝ)^a)):=by
   change Tendsto (fun t=>weight a q t*∫ x,y (t* X x)* y (t* X x)^k ∂P) _ _
   simp_rw [integral_y_pow]
   exact dilation hl (c:=(k:ℝ)+1) (by positivity)
private def bj {B: Type} [MeasurableSpace B] {m: Measure B}
     {G Z: B→ℝ} (hG: Integrable G m) (hZ: Measurable Z)
     (hs:∀ᵐ x ∂m,Z x∈ Icc (0:ℝ) 1) {f:ℝ→ℝ} (hf: Continuous f):
     Integrable (fun x=>G x* f (Z x)) m:=by
   obtain ⟨u,_,hub⟩:=isCompact_Icc.exists_isMaxOn
     (nonempty_Icc.mpr (by norm_num:(0:ℝ)≤1)) hf.abs.continuousOn
   refine (hG.norm.const_mul |f u|).mono'
     (hG.aestronglyMeasurable.mul (hf.measurable.comp hZ).aestronglyMeasurable) ?_
   filter_upwards [hs] with x hx
   simp only [Real.norm_eq_abs,abs_mul]
   simpa [mul_comm] using mul_le_mul_of_nonneg_left (hub hx) (abs_nonneg (G x))
private def eV {B: Type} [MeasurableSpace B] {m: Measure B}
     {G Z: B→ℝ} (hG: Integrable G m) (hg:0≤ᵐ[m] G) (hZ: Measurable Z)
     (hs:∀ᵐ x ∂m,Z x∈ Icc (0:ℝ) 1) {f g:ℝ→ℝ} (hf: Continuous f)
     (hgc: Continuous g) {η:ℝ} (hfg:∀ z∈ Icc (0:ℝ) 1,|f z- g z|≤η):
     |(∫ x,G x* f (Z x) ∂m) - ∫ x,G x* g (Z x) ∂m|≤η*∫ x,G x ∂m:=by
   have hF:=bj hG hZ hs hf
   have hH:=bj hG hZ hs hgc
   rw [← integral_sub hF hH,← integral_const_mul]
   refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hF.sub hH).norm
     (hG.const_mul η) ?_)
   filter_upwards [hg,hs] with x hx hz
   change 0≤ G x at hx
   change |G x* f (Z x)- G x* g (Z x)|≤η* G x
   rw [← mul_sub,abs_mul,abs_of_nonneg hx]
   simpa [mul_comm] using mul_le_mul_of_nonneg_left (hfg _ hz) hx
private def cR {B: Type} [MeasurableSpace B] {m: Measure B}
     {G Z: B→ℝ} (hG: Integrable G m) (hZ: Measurable Z)
     (hs:∀ᵐ x ∂m,Z x∈ Icc (0:ℝ) 1) (p: Polynomial ℝ):
     (∫ x,G x* p.eval (Z x) ∂m)=
       ∑ k∈ Finset.range (p.natDegree+1),p.coeff k*∫ x,G x*(Z x)^k ∂m:=by
   have hi (k:ℕ):Integrable (fun x=>p.coeff k*(G x*(Z x)^k)) m:=(bj hG hZ hs
     (continuous_id.pow k: Continuous (fun z:ℝ=>z^ k))).const_mul (p.coeff k)
   have he (x: B):G x* p.eval (Z x)=
       ∑ k∈ Finset.range (p.natDegree+1),p.coeff k*(G x*(Z x)^k):=by
     rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
     exact Finset.sum_congr rfl fun _ _=>by ring
   simp_rw [he]
   rw [integral_finsetSum _ fun k _=>hi k]
   simp_rw [integral_const_mul]
private def y_meas: Measurable y:=Real.continuous_exp.measurable.comp measurable_neg
private def dW {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω) [IsFiniteMeasure P]
     {X:Ω→ℝ} (hX: Measurable X) (hn:∀ x,0≤ X x) {t:ℝ} (ht:0≤ t):
     Integrable (fun x=>y (t* X x)) P:=by
   refine (integrable_const (1:ℝ)).mono'
     ((y_meas.comp (hX.const_mul _)).aestronglyMeasurable) ?_
   filter_upwards with x
   have hx:=y_mem (mul_nonneg ht (hn x))
   simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
private def eH:
     ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),y s∈ Icc (0:ℝ) 1:=by
   filter_upwards [ae_restrict_mem (μ:=(volume: Measure ℝ)) measurableSet_Ioi] with s hs
   exact y_mem (le_of_lt hs)
private def ew (a:ℝ):
     0≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun s:ℝ=>s^(a-1)* y s):=by
   filter_upwards [ae_restrict_mem (μ:=(volume: Measure ℝ)) measurableSet_Ioi] with s hs
   exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
private def sample_y_lim {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω) (X:Ω→ℝ)
     {a A:ℝ} {q:ℕ}
     (hl: Tendsto (fun t=>weight a q t*∫ x,Real.exp (- t* X x) ∂P) atTop (𝓝 A)):
     Tendsto (fun t=>weight a q t*∫ x,y (t* X x) ∂P) atTop (𝓝 A):=by
   simpa [y,neg_mul] using hl
private def polynomial_limit {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω) [IsFiniteMeasure P]
     {X:Ω→ℝ} (hX: Measurable X) (hn:∀ x,0≤ X x)
     {a M:ℝ} (ha:0< a) {q:ℕ}
     (hl: Tendsto (fun t=>weight a q t*∫ x,Real.exp (- t* X x) ∂P)
       atTop (𝓝 (M* Real.Gamma a))) (p: Polynomial ℝ):
     Tendsto (fun t=>weight a q t*∫ x,y (t* X x)* p.eval (y (t* X x)) ∂P)
       atTop (𝓝 (M*∫ s in Ioi 0,(s^(a-1)* y s)* p.eval (y s))):=by
   rw [cR (bL ha) y_meas eH p,Finset.mul_sum]
   simp_rw [gamma_moment ha]
   have hm (k:ℕ):=(tilted_moment P X hl k).const_mul (p.coeff k)
   have H:=tendsto_finsetSum (Finset.range (p.natDegree+1)) fun k _=>hm k
   have hv:(∑ k∈ Finset.range (p.natDegree+1),p.coeff k*(M* Real.Gamma a/(k+1:ℝ)^a))=
       ∑ k∈ Finset.range (p.natDegree+1),M*(p.coeff k*(Real.Gamma a/(k+1:ℝ)^a)):=
     Finset.sum_congr rfl fun k _=>by ring
   rw [← hv]
   apply H.congr'
   filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
   rw [cR (Z:=fun x=>y (t* X x)) (dW P hX hn ht) (y_meas.comp (hX.const_mul _))
       (ae_of_all _ fun x=>y_mem (mul_nonneg ht (hn x))) p,Finset.mul_sum]
   exact Finset.sum_congr rfl fun k _=>by dsimp [y];ring
private def eb {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω) [IsFiniteMeasure P]
     {X:Ω→ℝ} (hX: Measurable X) (hn:∀ x,0≤ X x)
     {a M:ℝ} (ha:0< a) (hM:0≤ M) {q:ℕ}
     (hl: Tendsto (fun t=>weight a q t*∫ x,Real.exp (- t* X x) ∂P)
       atTop (𝓝 (M* Real.Gamma a))) {f:ℝ→ℝ} (hf: Continuous f):
     Tendsto (fun t=>weight a q t*∫ x,y (t* X x)* f (y (t* X x)) ∂P)
       atTop (𝓝 (M*∫ s in Ioi 0,(s^(a-1)* y s)* f (y s))):=by
   let A:=M* Real.Gamma a
   have hA:0≤ A:=mul_nonneg hM (Real.Gamma_pos_of_pos ha).le
   have mass:=sample_y_lim P X hl
   have small:=mass.eventually (gt_mem_nhds (show M* Real.Gamma a< A+1 by dsimp [A];linarith))
   refine Metric.tendsto_nhds.mpr fun ε hε=>?_
   let η:=ε/(4*(A+1))
   have hη:0<η:=div_pos hε (by positivity)
   have key:η*(A+1)=ε/4:=by dsimp [η];field_simp
   obtain ⟨p,hp⟩:=exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn η hη
   have hc: Continuous (fun z:ℝ=>p.eval z):=p.continuous
   have limErr:=eV (bL ha) (ew a) y_meas
     eH hc hf (fun z hz=>(hp z hz).le)
   have gammaMass:(∫ s:ℝ in Ioi 0,s^(a-1)* y s)= Real.Gamma a:=by
     simpa using gamma_moment ha 0
   rw [gammaMass] at limErr
   have realErr:|M*(∫ s in Ioi 0,(s^(a-1)* y s)* p.eval (y s)) -
       M*(∫ s in Ioi 0,(s^(a-1)* y s)* f (y s))|≤η* A:=by
     rw [← mul_sub,abs_mul,abs_of_nonneg hM]
     calc _≤ M*(η* Real.Gamma a):=mul_le_mul_of_nonneg_left limErr hM
          _=_:=by dsimp [A];ring
   have poly:=(Metric.tendsto_nhds.mp (polynomial_limit P hX hn ha hl p)) (ε/4) (by linarith)
   filter_upwards [small,poly,eventually_gt_atTop (1:ℝ)] with t ht1 ht2 ht
   rw [Real.dist_eq] at ht2 ⊢
   have ht0:0≤ t:=by linarith
   have e:=eV (dW P hX hn ht0)
     (ae_of_all _ fun x=>(y_mem (mul_nonneg ht0 (hn x))).1)
     (y_meas.comp (hX.const_mul _)) (ae_of_all _ fun x=>y_mem (mul_nonneg ht0 (hn x)))
     hc hf (fun z hz=>(hp z hz).le)
   have obsErr:|weight a q t*(∫ x,y (t* X x)* f (y (t* X x)) ∂P) -
       weight a q t*(∫ x,y (t* X x)* p.eval (y (t* X x)) ∂P)|≤η*(A+1):=by
     rw [← mul_sub,abs_mul,abs_of_nonneg (c9 q ht).le,abs_sub_comm]
     calc _≤ weight a q t*(η*∫ x,y (t* X x) ∂P):=
             mul_le_mul_of_nonneg_left e (c9 q ht).le
          _=η*(weight a q t*∫ x,y (t* X x) ∂P):=by ring
          _≤_:=mul_le_mul_of_nonneg_left ht1.le hη.le
   rw [key] at obsErr
   have e2:η* A≤ε/4:=by rw [← key];nlinarith
   rcases abs_le.mp obsErr with ⟨h1,h2⟩
   rcases abs_lt.mp ht2 with ⟨h3,h4⟩
   rcases abs_le.mp (realErr.trans e2) with ⟨h5,h6⟩
   exact abs_lt.mpr ⟨by linarith,by linarith⟩
private def aR:=Real.exp (-1)
private def ramp (n:ℕ) (b z:ℝ):=
   max 0 (min 1 (b+(n:ℝ)*(z- aR)))/ max z aR
private def ramp_cont (n:ℕ) (b:ℝ):Continuous (ramp n b):=by
   unfold ramp
   apply Continuous.div
   · fun_prop
   · fun_prop
   · exact fun z=>(lt_of_lt_of_le (Real.exp_pos _) (le_max_right z aR)).ne'
private def ramp_range (n:ℕ) (b z:ℝ):
     0≤ ramp n b z ∧ ramp n b z≤1/ aR:=by
   have hc:0< aR:=Real.exp_pos _
   have hd:=hc.trans_le (le_max_right z aR)
   refine ⟨div_nonneg (le_max_left ..) hd.le,?_⟩
   exact div_le_div₀ (by norm_num) (max_le (by norm_num) (min_le_left ..)) hc (le_max_right ..)
private def compare_ramp (n:ℕ) (s:ℝ):
     y s* ramp n 0 (y s)≤(if s≤1 then 1 else 0) ∧
     (if s≤1 then (1:ℝ) else 0)≤ y s* ramp n 1 (y s):=by
   have hy:0< y s:=Real.exp_pos _
   have hc:0< aR:=Real.exp_pos _
   by_cases hs: s≤1
   · have hc':aR≤ y s:=Real.exp_le_exp.mpr (by linarith)
     have hn:0≤(n:ℝ)*(y s- aR):=mul_nonneg (by positivity) (sub_nonneg.mpr hc')
     simp only [if_pos hs,ramp,max_eq_left hc',zero_add,min_eq_left (by linarith:(1:ℝ)≤1+ n*(y s- aR)),max_eq_right zero_le_one]
     constructor
     · calc
         _= max 0 (min 1 ((n:ℝ)*(y s- aR))):=by field_simp
         _≤1:=max_le zero_le_one (min_le_left _ _)
     · field_simp;exact le_rfl
   · have hc':y s< aR:=Real.exp_lt_exp.mpr (by linarith)
     have hn:(n:ℝ)*(y s- aR)≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc'.le)
     simp only [if_neg hs]
     constructor
     · simp [ramp,max_eq_left (show min 1 ((n:ℝ)*(y s- aR))≤0 from (min_le_right _ _).trans hn)]
     · exact mul_nonneg hy.le (ramp_range _ _ _).1
private def gamma_cut_value {a:ℝ} (ha:0< a):
     (∫ s:ℝ in Ioi 0,(if s≤1 then s^(a-1) else 0))=1/ a:=by
   have he:(fun s:ℝ=>if s≤1 then s^(a-1) else 0)=
       (Iic 1).indicator (fun s:ℝ=>s^(a-1)):=by
     funext s;simp [Set.indicator_apply]
   rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
     inter_comm,Ioi_inter_Iic,← intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
   rw [integral_rpow (Or.inl (by linarith))]
   have h: a-1+1= a:=by ring
   simp [h,Real.zero_rpow ha.ne']
private def gamma_ramp_limit {a:ℝ} (ha:0< a) (b:ℝ):
     Tendsto (fun n=>∫ s:ℝ in Ioi 0,(s^(a-1)* y s)* ramp n b (y s))
       atTop (𝓝 (1/ a)):=by
   rw [← gamma_cut_value ha]
   let m: Measure ℝ:=volume.restrict (Ioi (0:ℝ))
   have hG:=bL ha
   have hnn:=ew a
   have hc:0< aR:=Real.exp_pos _
   apply tendsto_integral_of_dominated_convergence (fun s:ℝ=>1/ aR*(s^(a-1)* y s))
   · intro n
     exact (bj hG y_meas eH (ramp_cont n b)).aestronglyMeasurable
   · exact hG.const_mul _
   · intro n
     filter_upwards [hnn] with s hs
     change 0≤ s^(a-1)* y s at hs
     rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hs,abs_of_nonneg (ramp_range _ _ _).1]
     simpa [mul_comm] using mul_le_mul_of_nonneg_left (ramp_range n b (y s)).2 hs
   · have hn1:∀ᵐ s ∂m,s≠1:=by
       exact ae_restrict_of_ae (volume.ae_ne (1:ℝ))
     filter_upwards [hn1] with s hs
     rcases lt_or_gt_of_ne hs with hlt | hgt
     · have hlt':aR< y s:=Real.exp_lt_exp.mpr (by linarith)
       have hn:=(tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr hlt')
       have ev:=hn.eventually (eventually_ge_atTop (1- b))
       apply tendsto_nhds_of_eventually_eq
       filter_upwards [ev] with n h
       have hk:1≤ b+(n:ℝ)*(y s- aR):=by linarith
       simp only [if_pos hlt.le,ramp,min_eq_left hk,max_eq_right zero_le_one,max_eq_left hlt'.le]
       field_simp [(Real.exp_pos (- s)).ne',show y s≠0 from (Real.exp_pos _).ne']
     · have hlt':y s< aR:=Real.exp_lt_exp.mpr (by linarith)
       have hn:=(tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (sub_pos.mpr hlt')
       have ev:=hn.eventually (eventually_ge_atTop b)
       apply tendsto_nhds_of_eventually_eq
       filter_upwards [ev] with n h
       have hk: b+(n:ℝ)*(y s- aR)≤0:=by nlinarith
       simp only [if_neg hgt.not_ge,ramp,max_eq_left ((min_le_right _ _).trans hk),zero_div,mul_zero]
private def eF {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω)
     [IsProbabilityMeasure P] {X:Ω→ℝ} (hX: Measurable X) (hn:∀ x,0≤ X x)
     {a K:ℝ} (ha:0< a) {q:ℕ}
     (hl: Tendsto (fun t=>weight a q t*∫ x,Real.exp (- t* X x) ∂P)
       atTop (𝓝 (Real.Gamma (a+1)* K))):
     Tendsto (fun t:ℝ=>weight a q t* P.real {x | t* X x≤1}) atTop (𝓝 K):=by
   let M:=a* K
   have hA:0≤ Real.Gamma (a+1)* K:=by
     apply ge_of_tendsto hl
     filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
     exact mul_nonneg (c9 _ ht).le (integral_nonneg fun _=>(Real.exp_pos _).le)
   have hK:0≤ K:=nonneg_of_mul_nonneg_right hA (Real.Gamma_pos_of_pos (by linarith))
   have hM:0≤ M:=mul_nonneg ha.le hK
   have hscale: Real.Gamma (a+1)* K= M* Real.Gamma a:=by
     rw [Real.Gamma_add_one ha.ne'];dsimp [M];ring
   rw [hscale] at hl
   have sm (n:ℕ) (b:ℝ):=eb P hX hn ha hM hl (ramp_cont n b)
   have lim (b:ℝ):Tendsto (fun n=>M*∫ s in Ioi 0,
       (s^(a-1)* y s)* ramp n b (y s)) atTop (𝓝 K):=by
     have h:=(gamma_ramp_limit ha b).const_mul M
     convert h using 2
     dsimp [M]
     field_simp
   have bracket (n:ℕ) {t:ℝ} (ht:1< t):
       weight a q t*(∫ x,y (t* X x)* ramp n 0 (y (t* X x)) ∂P)≤
         weight a q t* P.real {x | t* X x≤1} ∧
       weight a q t* P.real {x | t* X x≤1} ≤
         weight a q t*∫ x,y (t* X x)* ramp n 1 (y (t* X x)) ∂P:=by
     have ht0:0≤ t:=by linarith
     have smeas: MeasurableSet {x | t* X x≤1}:=measurableSet_le (hX.const_mul _) measurable_const
     have hi: Integrable (fun x=>if t* X x≤1 then (1:ℝ) else 0) P:=
       (integrable_const (1:ℝ)).indicator smeas
     have he: P.real {x | t* X x≤1}=∫ x,(if t* X x≤1 then (1:ℝ) else 0) ∂P:=by
       simpa [Set.indicator_apply] using (integral_indicator_const (μ:=P) (1:ℝ) smeas).symm
     have hr (b:ℝ):=bj (dW P hX hn ht0)
       (y_meas.comp (hX.const_mul _)) (ae_of_all _ fun x=>y_mem (mul_nonneg ht0 (hn x))) (ramp_cont n b)
     rw [he]
     exact ⟨mul_le_mul_of_nonneg_left (integral_mono (hr 0) hi fun x=>(compare_ramp n (t* X x)).1)
               (c9 _ ht).le,
            mul_le_mul_of_nonneg_left (integral_mono hi (hr 1) fun x=>(compare_ramp n (t* X x)).2)
               (c9 _ ht).le⟩
   apply tendsto_order.mpr
   constructor
   · intro b hb
     obtain ⟨n,hn'⟩:=((lim 0).eventually (lt_mem_nhds hb)).exists
     filter_upwards [(sm n 0).eventually (lt_mem_nhds hn'),eventually_gt_atTop (1:ℝ)] with t h ht
     exact h.trans_le (bracket n ht).1
   · intro b hb
     obtain ⟨n,hn'⟩:=((lim 1).eventually (gt_mem_nhds hb)).exists
     filter_upwards [(sm n 1).eventually (gt_mem_nhds hn'),eventually_gt_atTop (1:ℝ)] with t h ht
     exact lt_of_le_of_lt (bracket n ht).2 h
private def karamata {Ω: Type} [MeasurableSpace Ω] (P: Measure Ω)
   [IsProbabilityMeasure P] {X:Ω→ℝ} (hX: Measurable X) (hn:∀ x,0≤ X x)
   {a K:ℝ} (ha:0< a) {q:ℕ}
   (hl: Tendsto (fun t:ℝ=>t^ a/(Real.log t)^q *
     ∫ x,Real.exp (- t* X x) ∂P) atTop (𝓝 (Real.Gamma (a+1)* K))):
   Tendsto (fun ε:ℝ=>P.real {x | X x≤ε} /
     (ε^ a*(Real.log (1/ε))^q)) (𝓝[>] 0) (𝓝 K):=by
 have h:=(eF P hX hn ha hl).comp tendsto_inv_nhdsGT_zero
 apply h.congr'
 filter_upwards [self_mem_nhdsWithin] with ε hε
 change 0<ε at hε
 change weight a q ε⁻¹* P.real {x | ε⁻¹* X x≤1}=_
 have he:{x | ε⁻¹* X x≤1}={x | X x≤ε}:=by
   ext x
   change ε⁻¹* X x≤1↔_
   rw [← div_eq_inv_mul,div_le_iff₀ hε,one_mul]
   rfl
 dsimp only [weight]
 rw [he,Real.inv_rpow hε.le,one_div]
 ring
end
end Taub
private def cu {N:ℕ} (e: Fin N→ℕ) (F: Fin N→ℕ→ℕ)
   (i: Fin N) (b:ℕ):
   (∑ j,F j (Function.update e i b j))+ F i (e i)=
   (∑ j,F j (e j))+ F i b:=by
 classical
 have h₁:=Finset.sum_erase_add (Finset.univ: Finset (Fin N))
   (fun j=>F j (Function.update e i b j)) (Finset.mem_univ i)
 have h₂:=Finset.sum_erase_add (Finset.univ: Finset (Fin N))
   (fun j=>F j (e j)) (Finset.mem_univ i)
 have h₃:(∑ j∈ Finset.univ.erase i,F j (Function.update e i b j))=
     ∑ j∈ Finset.univ.erase i,F j (e j):=
   Finset.sum_congr rfl fun j hj=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
 simp only [Function.update_self] at h₁
 omega
private def bE {N n:ℕ} {ν e: Fin N→ℕ} (he:∑ j,e j= n)
   (hmin:∀ e':Fin N→ℕ,(∑ j,e' j)= n→ occupationCost n ν e≤ occupationCost n ν e')
   (i j: Fin N) {l:ℕ} (hl: l< e j):ν j+ l≤ν i+ e i:=by
 classical
 by_cases hij: i= j
 · subst j;omega
 let d:=Function.update e j (e j-1)
 let e':=Function.update d i (e i+1)
 have hdi: d i= e i:=Function.update_of_ne hij _ _
 have hdec:=cu e (fun _ x=>x) j (e j-1)
 have hinc:=cu d (fun _ x=>x) i (e i+1)
 change (∑ k,d k)+ e j=(∑ k,e k)+(e j-1) at hdec
 change (∑ k,e' k)+ d i=(∑ k,d k)+(e i+1) at hinc
 have hmass:(∑ k,e' k)= n:=by omega
 have hcmp:=hmin e' hmass
 let F (k: Fin N) (v:ℕ):ℕ:=∑ l∈ Finset.range v,(ν k+ l)
 have h1:=cu e F j (e j-1)
 have h2:=cu d F i (e i+1)
 change (∑ k,F k (d k))+ F j (e j)=(∑ k,F k (e k))+ F j (e j-1) at h1
 change (∑ k,F k (e' k))+ F i (d i)=(∑ k,F k (d k))+ F i (e i+1) at h2
 rw [hdi] at h2
 have hsucc (k: Fin N) (v:ℕ):F k (v+1)= F k v+(ν k+ v):=by
   dsimp only [F]
   exact Finset.sum_range_succ (fun l=>ν k+ l) v
 have hlast: e j-1+1= e j:=by omega
 have hj:=hsucc j (e j-1)
 rw [hlast] at hj
 rw [hsucc] at h2
 have hcost:(∑ k,F k (e k))≤∑ k,F k (e' k):=by
   simpa [occupationCost,F] using hcmp
 omega
private def cutoff_occupation {N n:ℕ} {ν e: Fin N→ℕ} (he:∑ j,e j= n)
   (hmin:∀ e':Fin N→ℕ,(∑ j,e' j)= n→ occupationCost n ν e≤ occupationCost n ν e')
   {L:ℕ} (hlo: levelsBelow ν L< n) (hhi: n≤ levelsBelow ν (L+1)) (j: Fin N):
   L-ν j≤ e j ∧ e j≤ L+1-ν j:=by
 classical
 constructor
 · by_contra! h
   have hall (i: Fin N):e i≤ L-ν i:=by
     by_contra! hi
     have hE:=bE he hmin j i hi
     omega
   have:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hall i)
   change (∑ i,e i)≤ levelsBelow ν L at this
   omega
 · by_contra! h
   have hall (i: Fin N):L+1-ν i≤ e i:=by
     by_contra! hi
     have hE:=bE he hmin i j h
     omega
   have hh:=Finset.sum_lt_sum (s:=Finset.univ) (fun i _=>hall i)
     ⟨j,Finset.mem_univ _,h⟩
   change levelsBelow ν (L+1)<(∑ i,e i) at hh
   omega
private def cV (d: Fin 2→ℕ) (x: MatrixEntry d→ℝ):
   squaredFrobenius x=∑ k: MatrixEntry d,x k^2:=by
 have h (i: Fin (d 1)) (k: Fin (d 0)):
     prefixProduct x 1 le_rfl i k= x ⟨0,(i,k)⟩:=by
   change (∑ z: Fin (d 0),x ⟨0,(i,z)⟩*(if z.val= k.val then 1 else 0))=_
   simp [mul_ite,Fin.val_inj]
 rw [Fintype.sum_sigma,Fin.sum_univ_one,Fintype.sum_prod_type]
 unfold squaredFrobenius
 simp_rw [h]
 rfl
private def fb (d: Fin 2→ℕ) (m: Fin 2)
   (hd:∀ i,0< d i) (hm:∀ i,d m≤ d i)
   (e: Fin 1→ℕ) (he:∑ j,e j= d m)
   (L:ℕ)
   (hL₁: levelsBelow (fun j: Fin 1 ↦ d (m.succAbove j)- d m) L< d m)
   (hL₂: d m≤ levelsBelow (fun j: Fin 1 ↦ d (m.succAbove j)- d m) (L+1)):
   let n:=d m
   let ν: Fin 1→ℕ:=fun j ↦ d (m.succAbove j)- n
   let C:=occupationCost n ν e
   let μ:=shellSize ν L
   let h:=n- levelsBelow ν L
   let q:=h*(μ- h)
   C= d 0* d 1 ∧ q=0 ∧
     shellVolume μ h* realParticleConstant n C ν e=
       (2:ℝ)^(-(d 0* d 1:ℕ)/2:ℝ) /
         Real.Gamma ((d 0* d 1:ℕ)/2+1:ℝ):=by
 classical
 let n:=d m
 let ν: Fin 1→ℕ:=fun j ↦ d (m.succAbove j)- n
 let C:=occupationCost n ν e
 let μ:=shellSize ν L
 let h:=n- levelsBelow ν L
 have hnp:0< n:=hd m
 have he0: e 0= n:=by simpa only [Fin.sum_univ_one] using he
 have hC₀: C= n*(n+ν 0):=by
   dsimp [C,occupationCost]
   rw [Fin.sum_univ_one,he0,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_range,nsmul_eq_mul,Finset.sum_range_id]
   have hn: n*(n+1)= n*(n-1)+2* n:=by
     obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hnp.ne'
     rw [hk,Nat.succ_sub_one]
     simp only [Nat.succ_eq_add_one]
     ring
   rw [hn,Nat.add_mul_div_left _ _ (by decide:0<2)]
   have hdvd:2 ∣ n*(n-1):=Nat.two_dvd_mul_sub_one n
   have hdiv:=Nat.div_mul_cancel hdvd
   have hh: n*(n-1)+ n= n* n:=by
     rw [← Nat.mul_succ]
     congr 1
     omega
   have hsum: n*(n-1)/2+ n*(n-1)/2= n*(n-1):=by omega
   calc
     _=(n*(n-1)/2+ n*(n-1)/2)+ n+ n*ν 0:=by
       change n*(n-1)/2+ n+(n*ν 0+ n*(n-1)/2)=_
       ac_rfl
     _= n* n+ n*ν 0:=by rw [hsum,hh]
     _=_:=by rw [Nat.mul_add]
 have hC: C= d 0* d 1:=by
   rw [hC₀]
   have hν: n+ν 0= d (m.succAbove 0):=Nat.add_sub_of_le (hm _)
   rw [hν]
   fin_cases m
   · rfl
   · exact Nat.mul_comm _ _
 have hl₁: L-ν 0< n:=by simpa [levelsBelow,ν,n,Fin.sum_univ_one] using hL₁
 have hl₂: n≤ L+1-ν 0:=by simpa [levelsBelow,ν,n,Fin.sum_univ_one] using hL₂
 have hνL:ν 0≤ L:=by omega
 have hμ:μ=1:=by
   simp [μ,shellSize,Subsingleton.eq_zero (α:=Fin 1),hνL]
 have hh: h=1:=by
   change n- levelsBelow ν L=1
   rw [levelsBelow,Fin.sum_univ_one]
   omega
 change C=_ ∧ h*(μ- h)=0 ∧
   shellVolume μ h* realParticleConstant n C ν e=_
 refine ⟨hC,by simp [hh,hμ],?_⟩
 have hGamma: gammaSuperfactorial n≠0:=by
   unfold gammaSuperfactorial
   refine Finset.prod_ne_zero_iff.2 fun t ht ↦ (Real.Gamma_pos_of_pos ?_).ne'
   have ht':1≤ t:=(Finset.mem_Icc.1 ht).1
   positivity
 rw [hh,hμ,hC]
 simp [shellVolume,realParticleConstant,he0,hGamma]
def gaussian_mgf_sq (t:ℝ) (ht: t<1/2):
   (∫ x:ℝ,Real.exp (t* x^2) ∂gaussianReal 0 1)= Real.sqrt (1-2* t)⁻¹:=by
 rw [integral_gaussianReal_eq_integral_smul (by norm_num:(1:ℝ≥0)≠0)]
 have hfun:(fun x:ℝ=>gaussianPDFReal 0 1 x•Real.exp (t* x^2))=
     fun x=>(Real.sqrt (2* Real.pi))⁻¹* Real.exp (-(1/2- t)* x^2):=by
   funext x
   simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,
     ← Real.exp_add]
   congr 2
   ring
 rw [hfun,integral_const_mul,integral_gaussian,← Real.sqrt_inv,← Real.sqrt_mul (by positivity)]
 congr 1
 field_simp [Real.pi_ne_zero,show 1/2- t≠0 by linarith,show 1-2* t≠0 by linarith]
private def dD (t:ℝ) (ht:0≤ t):
   (∫ x:ℝ,Real.exp (- t* x^2) ∂gaussianReal 0 1)=
     Real.sqrt (2* t+1)⁻¹:=by
 rw [gaussian_mgf_sq (-t) (by linarith),show 1-2*(-t)=2*t+1 by ring]
private def one_factor_laplace (d: Fin 2→ℕ) (t:ℝ) (ht:0≤ t):
   (∫ x,Real.exp (- t* squaredFrobenius (d:=d) x)
     ∂(Measure.pi (fun _: MatrixEntry d=>gaussianReal 0 1)))=
     Real.sqrt (2* t+1)⁻¹^(d 0* d 1):=by
 have hExp:(fun x ↦ Real.exp (- t* squaredFrobenius (d:=d) x))=
     fun x ↦ ∏ k: MatrixEntry d,Real.exp (- t* x k^2):=by
   funext x
   rw [cV,← Real.exp_sum,Finset.mul_sum]
 rw [hExp,integral_fintype_prod_eq_pow (ι:=MatrixEntry d) (μ:=gaussianReal 0 1)
   (fun x:ℝ ↦ Real.exp (- t* x^2)),dD t ht]
 have hcard: Fintype.card (MatrixEntry d)= d 0* d 1:=by
   simp [Fintype.card_sigma,Nat.mul_comm]
 rw [hcard]
private def dk (d: Fin 2→ℕ):
   let α:ℝ:=(d 0* d 1:ℕ)/2
   Tendsto (fun t:ℝ ↦ t^α*∫ x,Real.exp (- t* squaredFrobenius (d:=d) x)
     ∂(Measure.pi (fun _: MatrixEntry d=>gaussianReal 0 1)))
     atTop (𝓝 ((2:ℝ)^(-α))):=by
 let α:ℝ:=(d 0* d 1:ℕ)/2
 change Tendsto _ atTop (𝓝 ((2:ℝ)^(-α)))
 have hbase: Tendsto (fun t:ℝ ↦ 2+ t⁻¹) atTop (𝓝 2):=by
   simpa using (tendsto_const_nhds (x:=(2:ℝ))).add tendsto_inv_atTop_zero
 apply (hbase.rpow_const (p:= -α) (Or.inl (by norm_num))).congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 rw [one_factor_laplace d t ht.le]
 have heq:2+ t⁻¹=(2* t+1)/ t:=by field_simp
 rw [heq,Real.div_rpow (by linarith:0≤2* t+1) ht.le,
   Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity),
   ← Real.rpow_neg_eq_inv_rpow]
 have ha: -((1/2:ℝ)*(↑(d 0* d 1):ℝ))= -α:=by dsimp [α];ring
 rw [ha,Real.rpow_neg ht.le]
 field_simp [show t^α≠0 by positivity]
 rfl
private def cN (d: Fin 2→ℕ) (m: Fin 2)
   (hd:∀ i,0< d i) (hm:∀ i,d m≤ d i)
   (e: Fin 1→ℕ) (he:∑ j,e j= d m)
   (L:ℕ)
   (hL₁: levelsBelow (fun j: Fin 1 ↦ d (m.succAbove j)- d m) L< d m)
   (hL₂: d m≤ levelsBelow (fun j: Fin 1 ↦ d (m.succAbove j)- d m) (L+1)):
   let n:=d m
   let ν: Fin 1→ℕ:=fun j ↦ d (m.succAbove j)- n
   let C:=occupationCost n ν e
   let μ:=shellSize ν L
   let h:=n- levelsBelow ν L
   let q:=h*(μ- h)
   let α:ℝ:=(C:ℝ)/2
   Tendsto (fun t:ℝ ↦ t^α/(Real.log t)^q *
     ∫ x,Real.exp (- t* squaredFrobenius (d:=d) x)
       ∂(Measure.pi (fun _: MatrixEntry d=>gaussianReal 0 1)))
     atTop (𝓝 (Real.Gamma (α+1)*(shellVolume μ h* realParticleConstant n C ν e))):=by
 dsimp only
 obtain ⟨hC,hq,hconst⟩:=fb d m hd hm e he L hL₁ hL₂
 rw [hconst,hC,hq]
 have hGamma: Real.Gamma ((d 0* d 1:ℕ)/2+1:ℝ)≠0:=
   (Real.Gamma_pos_of_pos (by positivity)).ne'
 simp only [pow_zero,div_one]
 rw [← mul_div_assoc,mul_div_cancel_left₀ _ hGamma]
 simpa only [neg_div] using dk d
open Polynomial Matrix
private def dZ (h m:ℕ):
   (Matrix.of (fun i j: Fin h=>((m+(i:ℕ)).descFactorial (j:ℕ):ℝ))).det=
   ∏ i: Fin h,((i:ℕ).factorial:ℝ):=by
 classical
 let C: Matrix (Fin h) (Fin h) ℝ:=Matrix.of (fun k j=>(descPochhammer ℝ (j:ℕ)).coeff (k:ℕ))
 let V (v: Fin h→ℝ):Matrix (Fin h) (Fin h) ℝ:=
   Matrix.of (fun i j=>(descPochhammer ℝ (j:ℕ)).eval (v i))
 have hv (v: Fin h→ℝ):V v= Matrix.vandermonde v* C:=by
   ext i j
   change (descPochhammer ℝ (j:ℕ)).eval (v i)=∑ k: Fin h,v i^(k:ℕ)*(descPochhammer ℝ (j:ℕ)).coeff (k:ℕ)
   rw [Polynomial.eval_eq_sum_range' (n:=h) (by simp [descPochhammer_natDegree])]
   rw [Fin.sum_univ_eq_sum_range (fun k=>v i^ k*(descPochhammer ℝ (j:ℕ)).coeff k)]
   exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
 let B (t:ℕ):Matrix (Fin h) (Fin h) ℝ:=
   Matrix.of (fun i j=>((t+(i:ℕ)).descFactorial (j:ℕ):ℝ))
 have hb (t:ℕ):B t= V (fun i=>(i:ℝ)+ t):=by
   ext i j
   change ((t+(i:ℕ)).descFactorial (j:ℕ):ℝ)=(descPochhammer ℝ (j:ℕ)).eval ((i:ℝ)+ t)
   rw [show (i:ℝ)+ t=((t+(i:ℕ):ℕ):ℝ) by push_cast;ring,descPochhammer_eval_eq_descFactorial]
 have hd:(B m).det=(B 0).det:=by
   rw [hb m,hb 0,hv,hv,Matrix.det_mul,Matrix.det_mul]
   simp
 have tri:(B 0).IsLowerTriangular:=by
   intro i j hij
   change i< j at hij
   change ((0+(i:ℕ)).descFactorial (j:ℕ):ℝ)=0
   simp [Nat.descFactorial_of_lt hij]
 change (B m).det=_
 rw [hd,Matrix.det_of_isLowerTriangular _ tri]
 exact Finset.prod_congr rfl fun i _=>by simp [B,Nat.descFactorial_self]
private def dm (m h:ℕ):
   (Matrix.of (fun i j: Fin h=>if (j:ℕ)≤ m+(i:ℕ) then
     (((m+(i:ℕ)-(j:ℕ)).factorial:ℝ))⁻¹ else 0)).det=
   shellVolume (m+ h) h:=by
 classical
 let B: Matrix (Fin h) (Fin h) ℝ:=Matrix.of fun i j=>
   ((m+(i:ℕ)).descFactorial (j:ℕ):ℝ)
 have hmat:
     Matrix.of (fun i j: Fin h=>if (j:ℕ)≤ m+(i:ℕ) then
       (((m+(i:ℕ)-(j:ℕ)).factorial:ℝ))⁻¹ else 0)=
     Matrix.of (fun i j: Fin h=>(((m+(i:ℕ)).factorial:ℝ))⁻¹* B i j):=by
   ext i j
   simp only [Matrix.of_apply,B]
   split_ifs with hj
   · have H:=Nat.factorial_mul_descFactorial hj
     have HC:((m+(i:ℕ)-(j:ℕ)).factorial:ℝ) *
         ((m+(i:ℕ)).descFactorial (j:ℕ):ℝ)=((m+(i:ℕ)).factorial:ℝ):=by exact_mod_cast H
     have p1:((m+(i:ℕ)).factorial:ℝ)≠0:=by positivity
     have p2:((m+(i:ℕ)-(j:ℕ)).factorial:ℝ)≠0:=by positivity
     field_simp [p1,p2]
     linarith
   · simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hj)]
 rw [hmat,Matrix.det_mul_column]
 change _*(Matrix.of (fun i j: Fin h=>((m+(i:ℕ)).descFactorial (j:ℕ):ℝ))).det=_
 rw [dZ,Fin.prod_univ_eq_prod_range (fun i=>(((m+ i).factorial:ℝ))⁻¹),
   Fin.prod_univ_eq_prod_range (fun i=>(i.factorial:ℝ))]
 simp only [shellVolume,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
 have hrev:(∏ s∈ Finset.range h,((m+ h-1- s).factorial:ℝ))=
     ∏ s∈ Finset.range h,((m+ s).factorial:ℝ):=by
   rw [← Finset.prod_range_reflect (fun s=>((m+ s).factorial:ℝ)) h]
   apply Finset.prod_congr rfl
   intro s hs
   have hh:=Finset.mem_range.mp hs
   rw [show m+ h-1- s= m+(h-1- s) by omega]
 rw [hrev]
 ring
private def own_ladder (e:ℕ):
   (∏ k∈ Finset.range e,Real.Gamma (((e:ℝ)-(k:ℝ))/2))= gammaSuperfactorial e:=by
 classical
 unfold gammaSuperfactorial
 apply Finset.prod_bij (fun k _=>e- k)
 · intro k hk;have:=Finset.mem_range.mp hk;exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
 · intro k hk l hl h;have:=Finset.mem_range.mp hk;have:=Finset.mem_range.mp hl;omega
 · intro v hv;obtain ⟨hv1,hv2⟩:=Finset.mem_Icc.mp hv
   exact ⟨e- v,Finset.mem_range.mpr (by omega),by omega⟩
 · intro k hk;rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hk))]
private def dT {N n:ℕ} (ν e: Fin N→ℕ) (he:∑ i,e i= n) (C:ℕ):
   let scalar:=∏ j,∏ k∈ Finset.range (e j),Real.Gamma (((ν j:ℝ)+(1+ k:ℕ))/2)
   let own:=∏ j,∏ k∈ Finset.range (e j),Real.Gamma (((e j:ℝ)-(k:ℝ))/2)
   let bR:=∏ i,∏ j∈ Finset.univ.erase i,
     ∏ l∈(Finset.range (e j)).filter (fun l=>ν i+ e i≠ν j+ l),
       Real.Gamma (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)
   let Q:=∏ j,∏ v∈ Finset.Icc 1 n,Real.Gamma (((ν j:ℝ)+ v)/2)
   (2:ℝ)^(-(N:ℝ)*(C:ℝ)/2)/ Real.Gamma ((C:ℝ)/2+1) *
     ((scalar* own* bR)/(gammaSuperfactorial n* Q))= realParticleConstant n C ν e:=by
 classical
 dsimp only
 let F (j: Fin N) (v:ℕ):=Real.Gamma (((ν j:ℝ)+ v)/2)
 have hsplit (j: Fin N):(∏ v∈ Finset.Icc 1 n,F j v)=
     (∏ k∈ Finset.range (e j),F j (1+ k))*∏ v∈ Finset.Icc (e j+1) n,F j v:=by
   have hej: e j≤ n:=by
     rw [← he];exact Finset.single_le_sum (fun i _=>Nat.zero_le (e i)) (Finset.mem_univ j)
   have hcut:=(Finset.prod_Ico_consecutive (F j) (show 1≤ e j+1 by omega)
     (show e j+1≤ n+1 by omega)).symm
   rw [Finset.prod_Ico_eq_prod_range (F j) 1 (e j+1),Finset.Ico_add_one_right_eq_Icc,
     Finset.Ico_add_one_right_eq_Icc] at hcut
   simpa using hcut
 have hq:(∏ j,∏ v∈ Finset.Icc 1 n,F j v)=
     (∏ j,∏ k∈ Finset.range (e j),F j (1+ k))*∏ j,∏ v∈ Finset.Icc (e j+1) n,F j v:=by
   simp_rw [hsplit];exact Finset.prod_mul_distrib
 have hs:(∏ j,∏ k∈ Finset.range (e j),F j (1+ k))≠0:=by
   apply Finset.prod_ne_zero_iff.mpr;intro j _
   apply Finset.prod_ne_zero_iff.mpr;intro k _
   unfold F
   exact (Real.Gamma_pos_of_pos (by push_cast;positivity)).ne'
 dsimp only [F] at hq hs
 simp_rw [own_ladder]
 rw [hq]
 unfold realParticleConstant
 field_simp [hs]
end OMA.aC
namespace OMA.RealProduct.Pieri
open Finset Equiv
noncomputable section
variable {n:ℕ} [NeZero n] {a:ℂ}
abbrev Vec (n:ℕ):=Fin n→ℂ
def bi (k: Fin n) (z: Vec n):Vec n:=z ∘ k.cycleRange.symm
lemma front_zero (z: Vec n):bi 0 z= z:=by
 have h:(0: Fin n).cycleRange=1:=by
   ext l
   rcases eq_or_ne l 0 with rfl | hl
   · simp
   · rw [Fin.cycleRange_of_gt (Fin.pos_iff_ne_zero.mpr hl)]
     rfl
 rw [bi,h]
 rfl
lemma front_apply_zero (k: Fin n) (z: Vec n):bi k z 0= z k:=by
 have h: k.cycleRange.symm 0= k:=k.cycleRange.symm_apply_eq.mpr (Fin.cycleRange_self k).symm
 simp [bi,h]
lemma front_next (z: Vec n) {i j: Fin n} (h: j.val= i.val+1):
   bi i (z ∘ swap i j)= bi j z:=by
 have hs:∀ l,j.cycleRange l= i.cycleRange (swap i j l):=by
   intro l
   rcases lt_trichotomy l i with hl|hl|hl
   · rw [swap_apply_of_ne_of_ne hl.ne (by omega),Fin.cycleRange_of_lt hl,
       Fin.cycleRange_of_lt (show l< j by omega)]
   · subst l
     rw [swap_apply_left,Fin.cycleRange_of_gt (show i< j by omega)]
     apply Fin.ext
     rw [Fin.coe_cycleRange_of_le (show i≤ j by omega),if_neg (by omega),h]
   · rcases eq_or_ne l j with rfl|hne
     · rw [swap_apply_right,Fin.cycleRange_self,Fin.cycleRange_self]
     · rw [swap_apply_of_ne_of_ne hl.ne' hne,Fin.cycleRange_of_gt hl,
         Fin.cycleRange_of_gt (show j< l by omega)]
 funext l
 unfold bi
 simp only [Function.comp_apply]
 apply congrArg z
 apply j.cycleRange.injective
 rw [hs,swap_apply_self,apply_symm_apply,apply_symm_apply]
omit [NeZero n] in
lemma front_earlier (z: Vec n) {k i j: Fin n} (h: j.val= i.val+1) (hk: k< i):
   bi k (z ∘ swap i j)= bi k z ∘ swap i j:=by
 have hi:=Fin.cycleRange_of_gt hk
 have hj:=Fin.cycleRange_of_gt (show k< j by omega)
 funext l
 unfold bi
 simp only [Function.comp_apply]
 apply congrArg z
 apply k.cycleRange.injective
 rw [Function.Injective.map_swap k.cycleRange.injective,hi,hj,
   apply_symm_apply,apply_symm_apply]
def pre (n r:ℕ):Finset (Fin n):=univ.filter (fun i=>i.val< r)
omit [NeZero n] in
@[simp] lemma mem_pre (r:ℕ) (i: Fin n):i∈ pre n r↔ i.val< r:=by simp [pre]
omit [NeZero n] in
@[simp] lemma pre_zero: pre n 0=∅:=by ext;simp
omit [NeZero n] in
@[simp] lemma pre_full: pre n n= univ:=by ext;simp
omit [NeZero n] in
lemma pre_succ (i: Fin n):pre n (i.val+1)= insert i (pre n i.val):=by
 ext k
 simp only [mem_pre,mem_insert]
 omega
def P (a:ℂ) (z: Vec n) (r:ℕ) (k: Fin n):=
 ∏ l∈ pre n r,(1+ a/(z k- z l))
omit [NeZero n] in
lemma P_succ (a:ℂ) (z: Vec n) (i k: Fin n):
   P a z (i.val+1) k=(1+ a/(z k- z i))* P a z i.val k:=by
 rw [P,pre_succ,prod_insert (by simp),P]
omit [NeZero n] in
lemma P_swap (a:ℂ) (z: Vec n) {i j: Fin n} (h: j.val= i.val+1) (k: Fin n):
   P a (z ∘ swap i j) i.val k= P a z i.val (swap i j k):=by
 refine prod_congr rfl fun l hl=>?_
 rw [mem_pre] at hl
 simp only [Function.comp_apply,swap_apply_of_ne_of_ne (show l≠ i by omega) (show l≠ j by omega)]
structure Neighbor (a:ℂ) (T: Vec n→ Vec n):Prop where
 first:∀ z: Vec n,∀ i j: Fin n,j.val= i.val+1→ i≠0→
   T (z ∘ swap i j) 0= T z 0
 next:∀ z: Vec n,∀ i j: Fin n,j.val= i.val+1→
   (z i- z j)* T z j= a* T z i+(z i- z j- a)* T (z ∘ swap i j) i
variable {T: Vec n→ Vec n}
def base (T: Vec n→ Vec n) (z: Vec n) (k: Fin n):ℂ:=T (bi k z) 0
lemma rational (a w x y:ℂ) (hw: w≠ x) (hy: w≠ y):
   a*(a/(w- x))+(x- y- a)*(a/(w- y))=
     (x- y)*((1+ a/(w- x))*(a/(w- y))):=by
 field_simp [sub_ne_zero.mpr hw,sub_ne_zero.mpr hy]
 ring
lemma expansion (hT: Neighbor a T) (z: Vec n) (hz: Function.Injective z) (j: Fin n):
   T z j= P a z j.val j* base T z j +
     ∑ k∈ pre n j.val,P a z j.val k* base T z k*(a/(z k- z j)):=by
 induction j using WellFoundedLT.induction generalizing z with
 | ind j ih=>
   by_cases hj: j=0
   · simp [hj,P,base,front_zero]
   have hjv:0< j.val:=(Fin.pos_iff_ne_zero.mpr hj:0< j)
   let i: Fin n:=⟨j.val-1,by omega⟩
   have hij: j.val= i.val+1:=by dsimp [i];omega
   have lt: i< j:=by omega
   have hne:=sub_ne_zero.mpr (hz.ne lt.ne)
   apply mul_left_cancel₀ hne
   rw [hT.next z i j hij,ih i lt z hz,ih i lt _ (hz.comp (swap i j).injective),
     hij,pre_succ i,sum_insert (by simp),P_succ a z i j,P_succ a z i i,
     P_swap _ _ hij i,swap_apply_left]
   have hbi: base T (z ∘ swap i j) i= base T z j:=by
     rw [base,base,front_next _ hij]
   rw [hbi,sub_self,div_zero,add_zero,one_mul]
   have hs: a*(∑ k∈ pre n i.val,P a z i.val k* base T z k*(a/(z k- z i))) +
       (z i- z j- a)*(∑ k∈ pre n i.val,P a (z ∘ swap i j) i.val k *
         base T (z ∘ swap i j) k*(a/((z ∘ swap i j) k-(z ∘ swap i j) i)))=
       (z i- z j)*(∑ k∈ pre n i.val,P a z (i.val+1) k* base T z k*(a/(z k- z j))):=by
     rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
     refine sum_congr rfl fun k hk=>?_
     have hki: k< i:=(mem_pre _ _).mp hk
     have hkj:=hki.trans lt
     have hbk: base T (z ∘ swap i j) k= base T z k:=by
       rw [base,base,front_earlier _ hij hki,hT.first _ _ _ hij (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le k) hki))]
     rw [P_swap _ _ hij,hbk,P_succ]
     simp only [Function.comp_apply,swap_apply_of_ne_of_ne hki.ne hkj.ne,swap_apply_left]
     linear_combination (P a z i.val k* base T z k) *
       rational a (z k) (z i) (z j) (hz.ne hki.ne) (hz.ne hkj.ne)
   have ha:(z i- z j)*(a/(z i- z j))= a:=mul_div_cancel₀ _ hne
   have hb:(z i- z j)*(1+ a/(z j- z i))= z i- z j- a:=by
     rw [← neg_sub (z i),div_neg,mul_add,mul_neg,ha]
     ring
   linear_combination hs-(P a z i.val i* base T z i)* ha -
     (P a z i.val j* base T z j)* hb
lemma sums (hT: Neighbor a T) (z: Vec n) (hz: Function.Injective z) (r:ℕ) (hr: r≤ n):
   (∑ k∈ pre n r,T z k)=
     (∑ k∈ pre n r,P a z r k* base T z k) ∧
   (∑ k∈ pre n r,(z k-1/2+(r-1-(k.val:ℂ))* a)* T z k)=
     (∑ k∈ pre n r,(z k-1/2)*(P a z r k* base T z k)):=by
 induction r with
 | zero=>simp
 | succ r ih=>
   let i: Fin n:=⟨r,hr⟩
   have hi: i.val= r:=rfl
   obtain ⟨h₁,h₂⟩:=ih (by omega)
   have hp (k):P a z (r+1) k=(1+ a/(z k- z i))* P a z r k:=P_succ a z i k
   have hi':P a z (r+1) i= P a z r i:=by simp [hp]
   have ht: T z i= P a z r i* base T z i +
       ∑ k∈ pre n r,P a z r k* base T z k*(a/(z k- z i)):=expansion hT z hz i
   have hs: pre n (r+1)= insert i (pre n r):=pre_succ i
   have hni: i∉ pre n r:=by simp [hi]
   rw [hs,sum_insert hni,sum_insert hni,sum_insert hni,sum_insert hni,
     hi',ht,h₁,hi,Nat.cast_succ]
   constructor
   · rw [add_assoc,← sum_add_distrib]
     congr 1
     exact sum_congr rfl fun k _=>by rw [hp];ring
   · have he:(∑ k∈ pre n r,(z k-1/2+((r:ℂ)+1-1- k.val)* a)* T z k)=
         (∑ k∈ pre n r,(z k-1/2)*(P a z r k* base T z k)) +
           a*∑ k∈ pre n r,P a z r k* base T z k:=by
       rw [← h₁,← h₂,mul_sum,← sum_add_distrib]
       exact sum_congr rfl fun k _=>by ring
     rw [he,show (r:ℂ)+1-1- r=0 by ring,zero_mul,add_zero,mul_add,add_assoc,
       mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
     congr 1
     refine sum_congr rfl fun k hk=>?_
     have hne: z k- z i≠0:=sub_ne_zero.mpr (hz.ne (by rw [mem_pre] at hk;omega))
     rw [hp]
     field_simp
     ring
theorem input_sum (hT: Neighbor (1/2) T) (z: Vec n) (hz: Function.Injective z):
   (∑ k,T z k)=∑ k,P (1/2) z n k* T (bi k z) 0:=by
 simpa [base] using (sums hT z hz n le_rfl).1
theorem output_sum (hT: Neighbor (-1/2) T) (z: Vec n) (hz: Function.Injective z):
   (∑ k,(z k-((n:ℂ)- k.val)/2)* T z k)=
     ∑ k,(z k-1/2)*(P (-1/2) z n k* T (bi k z) 0):=by
 have h:=(sums hT z hz n le_rfl).2
 rw [pre_full] at h
 refine Eq.trans ?_ h
 exact sum_congr rfl fun k _=>by ring
end
end OMA.RealProduct.Pieri
namespace OMA.RealProduct.Mellin
open Complex MeasureTheory Finset
open OMA.bc
open scoped Topology
noncomputable section
def aK (a w:ℂ):ℂ:= -(w+ a)* Complex.tan ((Real.pi:ℂ)* w)
def regular (w:ℂ):ℂ:=
 let x:=(Real.pi:ℂ)*(w-1/2)
 Complex.cos x/((Real.pi:ℂ)* dslope Complex.sin 0 x)
lemma pi_ne:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
lemma regular_eq {w:ℂ} (hw: w≠1/2):regular w= aK (-1/2) w:=by
 let x:=(Real.pi:ℂ)*(w-1/2)
 have hx: x≠0:=mul_ne_zero pi_ne (sub_ne_zero.mpr hw)
 have he:(Real.pi:ℂ)* w= x+(Real.pi:ℂ)/2:=by unfold x;ring
 change Complex.cos x/((Real.pi:ℂ)* dslope Complex.sin 0 x)=_
 rw [dslope_of_ne _ hx,slope_def_field,sub_zero,Complex.sin_zero,sub_zero,
   aK,he,Complex.tan_eq_sin_div_cos,Complex.sin_add_pi_div_two,Complex.cos_add_pi_div_two]
 by_cases h: Complex.sin x=0
 · simp [h]
 field_simp [pi_ne]
 dsimp [x]
 ring
def dslope_ne {w:ℂ} (h₁:0≤ w.re) (h₂: w.re≤1):
   dslope Complex.sin 0 ((Real.pi:ℂ)*(w-1/2))≠0:=by
 by_cases hw: w=1/2
 · simp [hw,dslope_same,Complex.deriv_sin]
 have hx:=mul_ne_zero pi_ne (sub_ne_zero.mpr hw)
 rw [dslope_of_ne _ hx,slope_def_field,Complex.sin_zero,sub_zero,sub_zero]
 refine div_ne_zero ?_ hx
 rw [Ne,Complex.sin_eq_zero_iff]
 rintro ⟨k,hk⟩
 rw [mul_comm] at hk
 have h:=mul_right_cancel₀ pi_ne hk
 have hr:=congrArg Complex.re h
 simp at hr
 have hu: k<1:=by exact_mod_cast (show (k:ℝ)<1 by linarith)
 have hl: -1< k:=by exact_mod_cast (show -1<(k:ℝ) by linarith)
 have: k=0:=by omega
 rw [this,Int.cast_zero] at h
 exact hw (sub_eq_zero.mp h)
lemma regular_diff {w:ℂ} (h₁:0≤ w.re) (h₂: w.re≤1):
   DifferentiableAt ℂ regular w:=by
 have hd: Differentiable ℂ (dslope Complex.sin 0):=by
   rw [← differentiableOn_univ,Complex.differentiableOn_dslope Filter.univ_mem]
   exact Complex.differentiable_sin.differentiableOn
 have hx: DifferentiableAt ℂ (fun z:ℂ=>(Real.pi:ℂ)*(z-1/2)) w:=by fun_prop
 exact (Complex.differentiable_cos.differentiableAt.comp w hx).div
   ((differentiableAt_const _).mul (hd.differentiableAt.comp w hx))
   (mul_ne_zero pi_ne (dslope_ne h₁ h₂))
lemma regular_plus {w:ℂ} (hw: w.re=0):
   regular (w+1)= aK (1/2) w:=by
 have h: w+1≠1/2:=by
   intro he
   have:=congrArg Complex.re he
   simp [hw] at this
 rw [regular_eq h,aK,aK,mul_add,mul_one,Complex.tan_add_pi]
 ring
def regular_bound {z w:ℂ} (h₁:1/8≤ z.re) (h₂: z.re≤9/8) (hw: w.re=1/8)
   (him:1+|w.im|≤|z.im|):
   ‖regular (z- w)‖≤4*(1+|z.im|):=by
 have hi:1≤|(z- w).im|:=by rw [sub_im];linarith [abs_sub_abs_le_abs_sub z.im w.im]
 have h: z- w≠1/2:=by
   intro he
   rw [he] at hi
   norm_num at hi
 rw [regular_eq h,aK,norm_mul,norm_neg]
 have hn:‖z- w+-1/2‖≤2*(1+|z.im|):=by
   refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
   simp only [add_re,add_im,sub_re,sub_im,div_ofNat_re,div_ofNat_im,neg_re,neg_im,
     one_re,one_im,hw]
   have ha:|z.re-1/8+-1/2|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
   norm_num
   linarith [abs_sub z.im w.im]
 exact (mul_le_mul hn (ci hi) (norm_nonneg _) (by positivity)).trans
   (by linarith)
variable {ι: Type*}
def strip (s: Finset ι) (u:ι→ℂ) (c:ℝ) (z:ℂ):=
 Complex.Gamma (3/2- z)* Complex.exp ((c:ℂ)* z)*∏ j∈ s,regular (z- u j)
def strip_diff (s: Finset ι) (u:ι→ℂ) (c:ℝ) (hu:∀ i∈ s,(u i).re=1/8)
   (z:ℂ) (h₁:1/8≤ z.re) (h₂: z.re≤9/8):DifferentiableAt ℂ (strip s u c) z:=by
 have hg: DifferentiableAt ℂ Complex.Gamma (3/2- z):=by
   apply Complex.differentiableAt_Gamma
   intro m hm
   have hr:=congrArg Complex.re hm
   norm_num at hr
   linarith [(Nat.cast_nonneg (α:=ℝ) m)]
 apply DifferentiableAt.mul
 · exact (hg.comp z ((differentiableAt_const _).sub differentiableAt_id)).mul
     ((differentiableAt_id.const_mul (c:ℂ)).cexp)
 · suffices he: DifferentiableAt ℂ (∏ i∈ s,fun z:ℂ=>regular (z- u i)) z by
     rwa [show (∏ i∈ s,fun z:ℂ=>regular (z- u i))=(fun z=>∏ j∈ s,regular (z- u j)) from
       funext fun _=>Finset.prod_apply _ _ _] at he
   apply DifferentiableAt.finsetProd
   intro i hi
   have he:(z- u i).re= z.re-1/8:=by rw [sub_re,hu i hi]
   exact (regular_diff (w:=z- u i) (by linarith) (by linarith)).comp z
     (differentiableAt_id.sub_const _)
def strip_tail (s: Finset ι) (u:ι→ℂ) (c:ℝ) (hu:∀ i∈ s,(u i).re=1/8):
   ∃ C Y:ℝ,0≤ C ∧ 0≤ Y ∧ ∀ z:ℂ,1/8≤ z.re→ z.re≤9/8→ Y≤|z.im| →
     ‖strip s u c z‖≤ C/(1+|z.im|)^2:=by
 obtain ⟨C,hC,hb⟩:=a1 (3/8) (11/8) (s.card+2) (3/8) (by norm_num)
 refine ⟨C* Real.exp (2*|c|)*4^ s.card,1+∑ k∈ s,|(u k).im|,
   by positivity,by positivity,?_⟩
 intro z h₁ h₂ hy
 have hre:(3/2- z).re=3/2- z.re:=by norm_num
 have him:|(3/2- z).im|=|z.im|:=by norm_num
 have hg:‖Complex.Gamma (3/2- z)‖≤ C/(1+|z.im|)^(s.card+2):=by
   rw [← him]
   refine hb _ (by linarith) (by linarith) fun m _=>?_
   apply le_trans _ (Complex.re_le_norm _)
   rw [add_re,natCast_re]
   linarith [(Nat.cast_nonneg (α:=ℝ) m)]
 have he:‖Complex.exp ((c:ℂ)* z)‖≤ Real.exp (2*|c|):=by
   rw [Complex.norm_exp,Real.exp_le_exp,re_ofReal_mul,mul_comm]
   exact (mul_le_mul_of_nonneg_left (le_abs_self c) (by linarith:0≤ z.re)).trans
     (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c))
 have hp:‖∏ j∈ s,regular (z- u j)‖≤(4*(1+|z.im|))^s.card:=by
   rw [norm_prod,← prod_const]
   refine prod_le_prod (fun _ _=>norm_nonneg _) fun i hi=>
     regular_bound h₁ h₂ (hu i hi) (le_trans (add_le_add_right ?_ _) hy)
   exact single_le_sum (f:=fun k=>|(u k).im|) (fun _ _=>abs_nonneg _) hi
 rw [strip,norm_mul,norm_mul]
 refine (mul_le_mul (mul_le_mul hg he (norm_nonneg _) (by positivity)) hp
   (norm_nonneg _) (by positivity)).trans_eq ?_
 rw [pow_add,mul_pow]
 field_simp
def line (t:ℝ):ℂ:=1/8+ Complex.I*(t:ℂ)
@[simp] lemma line_re (t:ℝ):(line t).re=1/8:=by simp [line]
@[simp] lemma line_im (t:ℝ):(line t).im= t:=by simp [line]
def shift (s: Finset ι) (u:ι→ℂ) (c:ℝ) (hu:∀ i∈ s,(u i).re=1/8):
   (∫ t:ℝ,Complex.Gamma (1/2- line t)* Complex.exp ((c:ℂ)*(line t+1)) *
     ∏ j∈ s,aK (1/2) (line t- u j))=
   (∫ t:ℝ,(1/2- line t)* Complex.Gamma (1/2- line t)* Complex.exp ((c:ℂ)* line t) *
     ∏ j∈ s,aK (-1/2) (line t- u j)):=by
 have hh:=bO (an:=9/8) (aj:=1/8) (by norm_num) ∅ (by simp)
   (strip s u c) (fun _=>0) (fun z h₁ h₂ _=>strip_diff s u c hu z h₁ h₂)
   (by simp) (strip_tail s u c hu)
 rw [sum_empty,zero_add] at hh
 have h:=mul_left_cancel₀ (inv_ne_zero (mul_ne_zero (by norm_num) pi_ne)) hh
 refine Eq.trans ?_ (h.trans ?_)
 · refine integral_congr_ae (Filter.Eventually.of_forall fun t=>?_)
   have hl:((9/8:ℝ):ℂ)+(t:ℂ)* I= line t+1:=by unfold line;push_cast;ring
   dsimp only
   rw [hl,strip,show (3:ℂ)/2-(line t+1)=1/2- line t by ring]
   congr 1
   refine prod_congr rfl fun j hj=>?_
   rw [show line t+1- u j=(line t- u j)+1 by ring,regular_plus (by simp [hu j hj])]
 · refine integral_congr_ae (Filter.Eventually.of_forall fun t=>?_)
   have hl:((1/8:ℝ):ℂ)+(t:ℂ)* I= line t:=by unfold line;push_cast;ring
   have hne:1/2- line t≠0:=by
     intro he
     have:=congrArg Complex.re he
     norm_num at this
   dsimp only
   rw [hl,strip,show (3:ℂ)/2- line t=(1/2- line t)+1 by ring,Gamma_add_one _ hne]
   congr 1
   refine prod_congr rfl fun j hj=>regular_eq ?_
   intro he
   have:=congrArg Complex.re he
   norm_num [hu j hj] at this
variable {n:ℕ}
abbrev Z (n:ℕ):=Fin n→ℂ
abbrev Y (n:ℕ):=Fin n→ℝ
def ag (y: Y n):Z n:=fun i=>line (y i)
def d9 (s: Finset (Fin n)) (z: Z n):=
 ∏ i∈ s,∏ j∈ s with i< j,ab (z i- z j)
def W (z: Z n):=(∏ i,Complex.Gamma (1/2- z i))* d9 univ z
def ca (z: Z n) (k: Fin n):=
 (∏ i∈ univ.erase k,Complex.Gamma (1/2- z i))* d9 (univ.erase k) z
def edge (a:ℂ) (z: Z n) (k: Fin n):=
 ca z k* Complex.Gamma (1/2- z k) *
   (∏ j∈ univ.erase k,aK a (z k- z j))
def pairs_split (z: Z n) (k: Fin n):
   d9 univ z= d9 (univ.erase k) z*(∏ j∈ univ.erase k,ab (z k- z j)):=by
 let f (i j: Fin n):=if i< j then ab (z i- z j) else 1
 have h (s: Finset (Fin n)):d9 s z=∏ i∈ s,∏ j∈ s,f i j:=by
   simp only [d9,prod_filter,f]
 have hj (i: Fin n):(∏ j,f i j)=(∏ j∈ univ.erase k,f i j)* f i k:=
   (prod_erase_mul _ _ (mem_univ k)).symm
 rw [h,h,← prod_erase_mul _ _ (mem_univ k)]
 simp_rw [hj,prod_mul_distrib]
 have hkk: f k k=1:=by simp [f]
 rw [hkk,mul_one,mul_assoc,← prod_mul_distrib]
 congr 1
 refine prod_congr rfl fun i hi=>?_
 rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with hl|hl
 · simp only [f,if_pos hl,if_neg hl.not_gt,mul_one]
   rw [← neg_sub,b5]
 · simp [f,hl,hl.not_gt]
lemma W_split (z: Z n) (k: Fin n):
   W z= ca z k* Complex.Gamma (1/2- z k)*∏ j∈ univ.erase k,ab (z k- z j):=by
 rw [W,← prod_erase_mul _ _ (mem_univ k),pairs_split z k,ca]
 ring
lemma W_vanish {z: Z n} (hz:¬ Function.Injective z):W z=0:=by
 unfold Function.Injective at hz
 push Not at hz
 obtain ⟨i,j,he,hij⟩:=hz
 rw [W_split z i]
 apply mul_eq_zero_of_right
 exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩)
   (by rw [he,sub_self,d8])
lemma change_eq (a w:ℂ):
   ab w*(1+ a/ w)= aK a w:=by
 by_cases hw: w=0
 · simp [hw,d8,aK]
 rw [aK,ab]
 field_simp
lemma edge_eq (a:ℂ) (z: Z n) (k: Fin n):
   edge a z k= W z* Pieri.P a z n k:=by
 rw [W_split z k,Pieri.P,Pieri.pre_full,← prod_erase_mul _ (fun j=>1+ a/(z k- z j)) (mem_univ k),
   sub_self,div_zero,add_zero,mul_one,mul_assoc (_*_),← prod_mul_distrib]
 simp only [change_eq,edge]
lemma external_update (z: Z n) (k: Fin n) (x:ℂ):
   ca (Function.update z k x) k= ca z k:=by
 unfold ca d9
 congr 1
 · refine prod_congr rfl fun i hi=>?_
   rw [Function.update_of_ne (ne_of_mem_erase hi)]
 · refine prod_congr rfl fun i hi=>prod_congr rfl fun j hj=>?_
   rw [Function.update_of_ne (ne_of_mem_erase hi),
     Function.update_of_ne (ne_of_mem_erase (mem_filter.mp hj).1)]
lemma edge_update (a:ℂ) (z: Z n) (k: Fin n) (x:ℂ):
   edge a (Function.update z k x) k=
     ca z k* Complex.Gamma (1/2- x) *
       ∏ j∈ univ.erase k,aK a (x- z j):=by
 rw [edge,external_update,Function.update_self]
 congr 1
 refine prod_congr rfl fun j hj=>?_
 rw [Function.update_of_ne (ne_of_mem_erase hj)]
lemma fe (y: Y n) (k: Fin n) (t:ℝ):
   ag (Function.update y k t)= Function.update (ag y) k (line t):=by
 funext j
 by_cases h: j= k <;> simp [ag,h]
def shift_edge (y: Y n) (k: Fin n) (c:ℝ):
   (∫ t:ℝ,edge (1/2) (ag (Function.update y k t)) k *
     Complex.exp ((c:ℂ)*(line t+1)))=
   (∫ t:ℝ,(1/2- line t)* edge (-1/2) (ag (Function.update y k t)) k *
     Complex.exp ((c:ℂ)* line t)):=by
 have h:=congrArg (fun x=>ca (ag y) k* x)
   (shift (univ.erase k) (ag y) c (fun j _=>line_re _))
 rw [← integral_const_mul,← integral_const_mul] at h
 refine Eq.trans ?_ (h.trans ?_)
 all_goals
   apply integral_congr_ae
   filter_upwards with t
   rw [fe,edge_update]
   ring
def rho (y: Y n):=∏ i,(1+|y i|)
lemma rho_one (y: Y n):1≤ rho y:=
 one_le_prod (fun _ _=>by simp)
lemma rho_coord (y: Y n) (i: Fin n):1+|y i|≤ rho y:=by
 unfold rho
 rw [← mul_prod_erase _ _ (mem_univ i)]
 apply le_mul_of_one_le_right (by positivity)
 exact one_le_prod (fun _ _=>by simp)
def Tame (f: Y n→ℂ):Prop:=
 Continuous f ∧ ∃ C:ℝ,0≤ C ∧ ∃ m:ℕ,∀ y,‖f y‖≤ C* rho y^ m
lemma dX {f: Y n→ℂ} (hf: Continuous f) (C:ℝ) (h:∀ y,‖f y‖≤ C):
   Tame f:=by
 refine ⟨hf,|C|,abs_nonneg _,0,fun y=>?_⟩
 simpa using (h y).trans (le_abs_self _)
lemma cf (a:ℂ):Tame (fun _: Y n=>a):=
 dX continuous_const ‖a‖ fun _=>le_rfl
variable {f g: Y n→ℂ}
lemma Tame.mul (hf: Tame f) (hg: Tame g):Tame (fun y=>f y* g y):=by
 obtain ⟨hf,C,hC,m,hm⟩:=hf
 obtain ⟨hg,D,hD,r,hr⟩:=hg
 refine ⟨hf.mul hg,C* D,by positivity,m+ r,fun y=>?_⟩
 rw [norm_mul,pow_add,mul_mul_mul_comm]
 exact mul_le_mul (hm y) (hr y) (norm_nonneg _) ((norm_nonneg _).trans (hm y))
lemma Tame.sub (hf: Tame f) (hg: Tame g):Tame (fun y=>f y- g y):=by
 obtain ⟨hf,C,hC,m,hm⟩:=hf
 obtain ⟨hg,D,hD,r,hr⟩:=hg
 refine ⟨hf.sub hg,C+ D,by positivity,m+ r,fun y=>?_⟩
 rw [add_mul]
 exact (norm_sub_le _ _).trans (add_le_add
   ((hm y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (rho_one y) (by omega)) hC))
   ((hr y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (rho_one y) (by omega)) hD)))
lemma e4 (s: Finset ι) (F:ι→ Y n→ℂ) (hF:∀ i∈ s,Tame (F i)):
   Tame (fun y=>∏ i∈ s,F i y):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (cf (n:=n) 1)
 | @insert i s hi ih=>
   simp_rw [prod_insert hi]
   exact (hF i (mem_insert_self _ _)).mul (ih fun j hj=>hF j (mem_insert_of_mem hj))
lemma bH (i: Fin n):Tame (fun y=>ag y i):=by
 refine ⟨by unfold ag line;fun_prop,1,by norm_num,1,fun y=>?_⟩
 rw [one_mul,pow_one]
 refine (norm_le_abs_re_add_abs_im _).trans (le_trans ?_ (rho_coord y i))
 simp only [ag,line_re,line_im]
 gcongr
 norm_num
def eT (a:ℂ) (i j: Fin n):
   Tame (fun y=>aK a (ag y i- ag y j)):=by
 let u: Y n→ℂ:=fun y=>ag y i- ag y j
 have ht: Tame u:=(bH i).sub (bH j)
 have hu (y: Y n):(u y).re=0:=by simp [u,ag]
 have hc: Continuous (fun y=>Complex.tan ((Real.pi:ℂ)* u y)):=by
   simp only [Complex.tan_eq_sin_div_cos]
   have hv:=ht.1
   refine Continuous.div (by fun_prop) (by fun_prop) ?_
   intro y hy
   obtain ⟨k,hk⟩:=Complex.cos_eq_zero_iff.mp hy
   rw [mul_comm,mul_div_right_comm] at hk
   have h:=mul_right_cancel₀ pi_ne hk
   have:=congrArg Complex.re h
   simp [hu] at this
   have h₁: k<0:=by exact_mod_cast (show (k:ℝ)<0 by linarith)
   have h₂: -1< k:=by exact_mod_cast (show -1<(k:ℝ) by linarith)
   omega
 have hb:=dX hc 1 (fun y=>by
   simpa using bz (z:=u y) (by norm_num:(0:ℝ)<1) le_rfl
     (by simp [hu]))
 have hh:=((cf (- a)).sub ht).mul hb
 simpa only [aK,u,neg_add,sub_eq_add_neg,add_comm (- a)] using hh
lemma dY (s: Finset (Fin n)):Tame (fun y=>d9 s (ag y)):=by
 unfold d9
 refine e4 s (fun i y=>∏ j∈ s with i< j,ab (ag y i- ag y j)) ?_
 intro i _
 refine e4 _ (fun j y=>ab (ag y i- ag y j)) (fun j _=>?_)
 simpa only [aK,add_zero,ab] using eT 0 i j
def G (y: Y n):=∏ i,Complex.Gamma (1/2- ag y i)
lemma G_cont: Continuous (G (n:=n)):=by
 apply continuous_finsetProd
 intro i _
 apply continuous_iff_continuousAt.mpr
 intro y
 have h:∀ k:ℕ,1/2- ag y i≠-(k:ℂ):=by
   intro k he
   have hr:=congrArg Complex.re he
   norm_num [ag] at hr
   linarith [(Nat.cast_nonneg (α:=ℝ) k)]
 exact (Complex.differentiableAt_Gamma _ h).continuousAt.comp
   (f:=fun y=>1/2- ag y i) (continuous_const.sub (bH i).1).continuousAt
def G_decay (m:ℕ):
   ∃ C:ℝ,0< C ∧ ∀ y: Y n,‖G y‖* rho y^ m≤ C*∏ i,(1+(y i)^2)⁻¹:=by
 obtain ⟨C,hC,h⟩:=a1 (3/8) (3/8) (m+2) (3/8) (by norm_num)
 refine ⟨C^ n,by positivity,fun y=>?_⟩
 have hc:(∏ _: Fin n,C)= C^ n:=by simp
 rw [G,norm_prod,rho,← prod_pow,← hc,← prod_mul_distrib,← prod_mul_distrib]
 refine prod_le_prod (fun _ _=>by positivity) fun i _=>?_
 have he:(1/2- ag y i).re=3/8:=by norm_num [ag]
 have hi:|(1/2- ag y i).im|=|y i|:=by norm_num [ag]
 have hb:=h _ he.ge he.le (fun k _=>le_trans (by
   rw [add_re,natCast_re,he];simp) (Complex.re_le_norm _))
 rw [hi,pow_add] at hb
 refine (mul_le_mul_of_nonneg_right hb (by positivity:0≤(1+|y i|)^m)).trans ?_
 rw [← div_eq_mul_inv]
 have hd:1+(y i)^2≤(1+|y i|)^2:=by nlinarith [sq_abs (y i),abs_nonneg (y i)]
 have hm:0<(1+|y i|)^m:=by positivity
 calc
   _= C/(1+|y i|)^2:=by field_simp
   _≤_:=by gcongr
def Tame.integrable (hf: Tame f):Integrable (fun y=>G y* f y) volume:=by
 obtain ⟨hf,D,hD,m,hm⟩:=hf
 obtain ⟨C,hC,h⟩:=G_decay (n:=n) m
 have hi: Integrable (fun y: Y n=>(D* C)*∏ i,(1+(y i)^2)⁻¹) volume:=by
   apply Integrable.const_mul
   rw [volume_pi]
   exact Integrable.fintype_prod fun _=>integrable_inv_one_add_sq
 apply hi.mono' (G_cont.mul hf).aestronglyMeasurable
 filter_upwards with y
 rw [Pi.mul_apply,norm_mul]
 refine (mul_le_mul_of_nonneg_left (hm y) (norm_nonneg _)).trans ?_
 rw [mul_left_comm,mul_assoc D C]
 exact mul_le_mul_of_nonneg_left (h _) hD
lemma cv (hf: Tame f):
   Integrable (fun y=>W (ag y)* f y) volume:=by
 simp_rw [W,mul_assoc]
 exact ((dY univ).mul hf).integrable
lemma cc (a:ℂ) (k: Fin n) (hf: Tame f):
   Integrable (fun y=>edge a (ag y) k* f y) volume:=by
 have ht:=e4 (univ.erase k) (fun j y=>aK a (ag y k- ag y j))
   (fun j _=>eT a k j)
 have he (y: Y n):edge a (ag y) k=
     G y*(d9 (univ.erase k) (ag y) *
       ∏ j∈ univ.erase k,aK a (ag y k- ag y j)):=by
   rw [G,← prod_erase_mul _ _ (mem_univ k),edge,ca]
   ring
 simp_rw [he,mul_assoc]
 exact ((dY _).mul (ht.mul hf)).integrable
def coord_integral (k: Fin n) (hf: Integrable f volume) (hg: Integrable g volume)
   (h:∀ y,(∫ t:ℝ,f (Function.update y k t))=∫ t:ℝ,g (Function.update y k t)):
   (∫ y,f y)=∫ y,g y:=by
 cases n with
 | zero=>exact Fin.elim0 k
 | succ m=>
   let e:=(MeasurableEquiv.piFinSuccAbove (fun _: Fin (m+1)=>ℝ) k).symm
   have he:=(volume_preserving_piFinSuccAbove (fun _: Fin (m+1)=>ℝ) k).symm
   have hp {F: Y (m+1)→ℂ} (hF: Integrable F volume):
       Integrable (fun p:ℝ × Y m=>F (e p)) (volume.prod volume):=
     (he.integrable_comp_emb e.measurableEmbedding).mpr hF
   rw [← he.integral_comp',← he.integral_comp',Measure.volume_eq_prod,
     integral_prod_symm _ (hp hf),integral_prod_symm _ (hp hg)]
   refine integral_congr_ae (Filter.Eventually.of_forall fun y=>?_)
   simpa [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.update_insertNth] using h (e (0,y))
lemma integrate_shift (k: Fin n) (hf: Integrable f volume) (hg: Integrable g volume)
   (h:∀ y,∃ (c:ℝ) (C:ℂ),∀ t,
     f (Function.update y k t)= C*(edge (1/2) (ag (Function.update y k t)) k *
       Complex.exp ((c:ℂ)*(line t+1))) ∧
     g (Function.update y k t)= C*((1/2- line t)* edge (-1/2) (ag (Function.update y k t)) k *
       Complex.exp ((c:ℂ)* line t))):
   (∫ y,f y)=∫ y,g y:=by
 apply coord_integral k hf hg
 intro y
 obtain ⟨c,C,hc⟩:=h y
 simp_rw [fun t=>(hc t).1,fun t=>(hc t).2]
 rw [integral_const_mul,integral_const_mul,shift_edge]
lemma int_W (n:ℕ):Integrable (fun y: Y n=>W (ag y)) volume:=by
 simpa using cv (cf (n:=n) 1)
lemma int_edge (a:ℂ) (k: Fin n):Integrable (fun y=>edge a (ag y) k) volume:=by
 simpa using cc a k (cf (n:=n) 1)
lemma int_edge_out (k: Fin n):
   Integrable (fun y=>(1/2- ag y k)* edge (-1/2) (ag y) k) volume:=by
 simpa only [mul_comm] using cc (-1/2) k ((cf (1/2)).sub (bH k))
lemma cont_edge (a:ℂ) (k: Fin n):Continuous (fun y=>edge a (ag y) k):=by
 have ht:=e4 (univ.erase k) (fun j y=>aK a (ag y k- ag y j))
   (fun j _=>eT a k j)
 have he (y: Y n):edge a (ag y) k=
     G y*(d9 (univ.erase k) (ag y) *
       ∏ j∈ univ.erase k,aK a (ag y k- ag y j)):=by
   rw [G,← prod_erase_mul _ _ (mem_univ k),edge,ca]
   ring
 simp_rw [he]
 exact G_cont.mul ((dY _).1.mul ht.1)
lemma cont_W (n:ℕ):Continuous (fun y: Y n=>W (ag y)):=
 G_cont.mul (dY _).1
end
end OMA.RealProduct.Mellin
namespace OMA.RealProduct.Angle
open Real MeasureTheory
noncomputable section
variable {a b:ℝ}
def q (a b t:ℝ):=a^2* cos t^2+ b^2* sin t^2
def dot (a b t:ℝ):=a* cos t^2+ b* sin t^2
def bR (a b t:ℝ):=(b- a)* cos t* sin t
def project (a b t:ℝ):=t+ arctan (bR a b t/ dot a b t)
lemma dot_pos (ha:0< a) (hb:0< b) (t:ℝ):0< dot a b t:=by
 unfold dot
 by_cases h: sin t=0
 · have hc:=cos_sq_add_sin_sq t
   rw [h,zero_pow (by decide:2≠0),add_zero] at hc
   rw [hc,h]
   simpa using ha
 · positivity
lemma cz (ha:0< a) (hb:0< b) (t:ℝ):0< q a b t:=
 dot_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb) t
lemma pythag (a b t:ℝ):dot a b t^2+ bR a b t^2= q a b t:=by
 unfold dot bR q
 linear_combination (a^2* cos t^2+ b^2* sin t^2)* cos_sq_add_sin_sq t
def fj (ha:0< a) (hb:0< b) (t:ℝ):
   cos (project a b t)= a* cos t/√(q a b t) ∧
   sin (project a b t)= b* sin t/√(q a b t):=by
 have hd:=dot_pos ha hb t
 have hq:=cz ha hb t
 have h₁:√(1+(bR a b t/ dot a b t)^2)=√(q a b t)/ dot a b t:=by
   rw [← sqrt_sq hd.le,← sqrt_div (by positivity),sqrt_sq hd.le]
   congr 1
   field_simp
   linear_combination pythag a b t
 unfold project
 rw [cos_add,sin_add,sin_arctan,cos_arctan,h₁]
 constructor
 · field_simp
   unfold dot bR
   linear_combination a* cos t* cos_sq_add_sin_sq t
 · field_simp
   unfold dot bR
   linear_combination b* sin t* cos_sq_add_sin_sq t
def project_deriv (ha:0< a) (hb:0< b) (t:ℝ):
   HasDerivAt (project a b) (a* b/ q a b t) t:=by
 have hd:=dot_pos ha hb t
 have hq:=cz ha hb t
 have d₁: HasDerivAt (dot a b) (2*(b- a)* cos t* sin t) t:=by
   convert (((hasDerivAt_cos t).pow 2).const_mul a).add
     (((hasDerivAt_sin t).pow 2).const_mul b) using 1 <;> try rfl
   norm_num
   ring
 have d₂: HasDerivAt (bR a b) ((b- a)*(cos t^2- sin t^2)) t:=by
   convert ((hasDerivAt_cos t).const_mul (b- a)).mul (hasDerivAt_sin t) using 1 <;> try rfl
   ring
 have d₃:=(hasDerivAt_id' t).add ((hasDerivAt_arctan _).comp t (d₂.div d₁ hd.ne'))
 convert d₃ using 1 <;> try rfl
 have denom:1+(bR a b t/ dot a b t)^2= q a b t/ dot a b t^2:=by
   field_simp
   linear_combination pythag a b t
 simp only [Pi.div_apply,denom]
 field_simp
 unfold dot bR q
 linear_combination (a^2* cos t^2+ b^2* sin t^2- a* b*(cos t^2+ sin t^2+1)) *
   cos_sq_add_sin_sq t
lemma substitute (ha:0< a) (hb:0< b) {f:ℝ→ℂ} (hf: Continuous f):
   (∫ t in -π..π,((a* b/ q a b t:ℝ):ℂ)* f (project a b t))=
     ∫ t in -π..π,f t:=by
 have hq: Continuous (fun t=>a* b/ q a b t):=by
   exact continuous_const.div (by unfold q;fun_prop) (fun t=>(cz ha hb t).ne')
 have h:=intervalIntegral.integral_deriv_smul_comp (a:= -π) (b:=π)
   (fun t _=>project_deriv ha hb t) hq.continuousOn hf
 have h₁: project a b (-π)= -π:=by simp [project,bR]
 have h₂: project a b π=π:=by simp [project,bR]
 simpa only [Complex.real_smul,Function.comp_apply,h₁,h₂] using h
def weight (a b:ℝ) (d:ℂ) (t:ℝ):ℂ:=
 Complex.exp ((d-1/2)*(log (q a b t):ℂ)- d*(log (a* b):ℂ))
def aW (u v t:ℝ):=(u* cos t+ v* sin t)^2
def bB (a b u v t:ℝ):=aW (a* u) (b* v) t/ q a b t
lemma q_cont (a b:ℝ):Continuous (q a b):=by unfold q;fun_prop
lemma dh (ha:0< a) (hb:0< b) (d:ℂ):
   Continuous (weight a b d):=by
 have h:=(q_cont a b).log (fun t=>(cz ha hb t).ne')
 unfold weight
 fun_prop
lemma bI (u v:ℝ):Continuous (aW u v):=by unfold aW;fun_prop
lemma c2 (ha:0< a) (hb:0< b) (u v:ℝ):Continuous (bB a b u v):=
 (bI _ _).div (q_cont a b) (fun t=>(cz ha hb t).ne')
lemma project_q (ha:0< a) (hb:0< b) (t:ℝ):
   q b a (project a b t)=(a* b)^2/ q a b t:=by
 have hq:=cz ha hb t
 obtain ⟨hc,hs⟩:=fj ha hb t
 conv_lhs=>unfold q
 rw [hc,hs,div_pow,div_pow,sq_sqrt hq.le]
 field_simp
 linear_combination cos_sq_add_sin_sq t
lemma project_weight (ha:0< a) (hb:0< b) (d:ℂ) (t:ℝ):
   ((a* b/ q a b t:ℝ):ℂ)* weight b a (- d) (project a b t)= weight a b d t:=by
 have hq:=cz ha hb t
 have hab:0< a* b:=mul_pos ha hb
 unfold weight
 rw [project_q ha hb,mul_comm b a,← exp_log (div_pos hab hq),
   Complex.ofReal_exp,← Complex.exp_add,log_div hab.ne' hq.ne',
   log_div (pow_ne_zero _ hab.ne') hq.ne',log_pow]
 push_cast
 congr 1
 ring
lemma eL (ha:0< a) (hb:0< b) (u v t:ℝ):
   aW u v (project a b t)= bB a b u v t:=by
 have hq:=cz ha hb t
 obtain ⟨hc,hs⟩:=fj ha hb t
 unfold bB aW
 rw [hc,hs,← mul_div_assoc,← mul_div_assoc,← add_div,div_pow,sq_sqrt hq.le]
 ring
lemma project_after (ha:0< a) (hb:0< b) (u v t:ℝ):
   bB b a u v (project a b t)= aW u v t:=by
 have hq:=cz ha hb t
 rw [bB,eL ha hb,project_q ha hb,bB]
 unfold aW
 field_simp
def avg (f:ℝ→ℂ):=∫ t in -π..π,f t
lemma eR (ha:0< a) (hb:0< b) (d:ℂ) {f:ℝ→ℝ} (hf: Continuous f):
   avg (fun t=>weight b a (- d) t* f t)=
   avg (fun t=>weight a b d t* f (project a b t)):=by
 unfold avg
 refine (substitute ha hb (f:=fun t=>weight b a (- d) t* f t)
   ((dh hb ha (- d)).mul (Complex.continuous_ofReal.comp hf))).symm.trans ?_
 refine intervalIntegral.integral_congr fun t _=>?_
 simp only [← mul_assoc,project_weight ha hb]
lemma before_swap (ha:0< a) (hb:0< b) (d:ℂ) (u v:ℝ):
   avg (fun t=>weight b a (- d) t* aW u v t)=
   avg (fun t=>weight a b d t* bB a b u v t):=by
 rw [eR ha hb d (bI u v)]
 simp_rw [eL ha hb]
lemma after_swap (ha:0< a) (hb:0< b) (d:ℂ) (u v:ℝ):
   avg (fun t=>weight b a (- d) t* bB b a u v t)=
   avg (fun t=>weight a b d t* aW u v t):=by
 rw [eR ha hb d (c2 hb ha u v)]
 simp_rw [project_after ha hb]
def speed (a b:ℝ) (d:ℂ) (t:ℝ):ℂ:=
 (cos t:ℂ)^2-(sin t:ℂ)^2 +
 (d-1/2)*(2*((b:ℂ)^2-(a:ℂ)^2)*(cos t:ℂ)^2*(sin t:ℂ)^2/ q a b t)
def primitive (ha:0< a) (hb:0< b) (d:ℂ) (t:ℝ):
   HasDerivAt (fun x=>weight a b d x*((sin x* cos x:ℝ):ℂ))
     (weight a b d t* speed a b d t) t:=by
 have dq: HasDerivAt (q a b) (2*(b^2- a^2)* cos t* sin t) t:=by
   convert (((hasDerivAt_cos t).pow 2).const_mul (a^2)).add
     (((hasDerivAt_sin t).pow 2).const_mul (b^2)) using 1 <;> try rfl
   norm_num
   ring
 have dw:=((((dq.log (cz ha hb t).ne').ofReal_comp.const_mul
   (d-1/2)).sub_const (d*(log (a* b):ℂ))).cexp)
 have dr:=dw.mul ((hasDerivAt_sin t).mul (hasDerivAt_cos t)).ofReal_comp
 convert dr using 1 <;> try rfl
 unfold weight speed
 simp only [Pi.mul_apply,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg,
   Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_ofNat]
 ring
lemma avg_speed (ha:0< a) (hb:0< b) (d:ℂ):
   avg (fun t=>weight a b d t* speed a b d t)=0:=by
 have h₁: Continuous (speed a b d):=by
   have hq:∀ t,(q a b t:ℂ)≠0:=fun t=>Complex.ofReal_ne_zero.mpr (cz ha hb t).ne'
   have hc:=q_cont a b
   unfold speed
   fun_prop (disch:=exact hq _)
 unfold avg
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive ha hb d t)
   (((dh ha hb d).mul h₁).intervalIntegrable _ _)]
 simp
def ep (a b:ℝ) (d:ℂ) (u v:ℝ) (t:ℝ):ℂ:=
 d*(aW v (- u) t:ℂ)-1/2*(aW u v t:ℂ) -
   (d-1/2)*(bB a b v (- u) t:ℂ)
def defect_pair (ha:0< a) (hb:0< b) (d:ℂ) (u v t:ℝ):
   ep a b d u v t+ ep a b d u v (- t)=
   ((v:ℂ)^2-(u:ℂ)^2)* speed a b d t:=by
 have h:(q a b t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (cz ha hb t).ne'
 have he: q a b (- t)= q a b t:=by simp [q]
 unfold ep speed bB aW
 rw [he,sin_neg,cos_neg]
 push_cast
 field_simp
 unfold q
 push_cast
 linear_combination 2*(2* d-1)*((u:ℂ)^2*(b:ℂ)^2* Complex.sin t^2 +
   (v:ℂ)^2*(a:ℂ)^2* Complex.cos t^2)* Complex.cos_sq_add_sin_sq (t:ℂ)
lemma defect_cont (ha:0< a) (hb:0< b) (d:ℂ) (u v:ℝ):
   Continuous (ep a b d u v):=by
 have h₁:=bI u v
 have h₂:=bI v (- u)
 have h₃:=c2 ha hb v (- u)
 unfold ep
 fun_prop
def avg_defect (ha:0< a) (hb:0< b) (d:ℂ) (u v:ℝ):
   avg (fun t=>weight a b d t* ep a b d u v t)=0:=by
 let f t:=weight a b d t* ep a b d u v t
 have hc: Continuous f:=(dh ha hb d).mul (defect_cont ha hb d u v)
 have h: avg (fun t=>f (- t))= avg f:=by
   unfold avg
   rw [intervalIntegral.integral_comp_neg,neg_neg]
 have he: avg f+ avg f=0:=calc
   _= avg f+ avg (fun t=>f (- t)):=by rw [h]
   _= avg (fun t=>f t+ f (- t)):=by
     exact (intervalIntegral.integral_add (hc.intervalIntegrable _ _)
       ((hc.comp continuous_neg).intervalIntegrable _ _)).symm
   _= avg (fun t=>((v:ℂ)^2-(u:ℂ)^2)*(weight a b d t* speed a b d t)):=by
     apply intervalIntegral.integral_congr
     intro t _
     have hw: weight a b d (- t)= weight a b d t:=by simp [weight,q]
     dsimp only [f]
     rw [hw,← mul_add,defect_pair ha hb]
     ring
   _=0:=by
     unfold avg
     rw [intervalIntegral.integral_const_mul,show (∫ t in -π..π,
       weight a b d t* speed a b d t)=0 from avg_speed ha hb d,mul_zero]
 change avg f=0
 linear_combination he/2
lemma bA {f:ℝ→ℝ} (ha:0< a) (hb:0< b) (d:ℂ) (hf: Continuous f):
   Continuous (fun t=>weight a b d t* f t):=
 (dh ha hb d).mul (Complex.continuous_ofReal.comp hf)
def before_rule (ha:0< a) (hb:0< b) (d:ℂ) (u v:ℝ):
   d* avg (fun t=>weight a b d t* aW v (- u) t)=
   1/2* avg (fun t=>weight a b d t* aW u v t) +
   (d-1/2)* avg (fun t=>weight b a (- d) t* aW v (- u) t):=by
 rw [before_swap ha hb]
 have hc₁:=(bA ha hb d (bI v (- u))).const_mul d
 have hc₂:=(bA ha hb d (bI u v)).const_mul (1/2:ℂ)
 have hc₃:=(bA ha hb d (c2 ha hb v (- u))).const_mul (d-1/2)
 apply sub_eq_zero.mp
 unfold avg
 erw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
   ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
   (hc₂.intervalIntegrable _ _) (hc₃.intervalIntegrable _ _),
   ← intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _)
     ((hc₂.add hc₃).intervalIntegrable _ _)]
 refine Eq.trans ?_ (avg_defect ha hb d u v)
 apply intervalIntegral.integral_congr
 intro t _
 dsimp [ep]
 ring
lemma norm_eq (ha:0< a) (hb:0< b) (u v t:ℝ):
   bB a b u v t+ bB a b v (- u) t= aW u v t+ aW v (- u) t:=by
 have hq:=cz ha hb t
 trans u^2+ v^2
 · unfold bB aW
   field_simp
   unfold q
   ring
 · unfold aW
   linear_combination -(u^2+ v^2)* cos_sq_add_sin_sq t
def after_rule (ha:0< a) (hb:0< b) (d:ℂ) (u v:ℝ):
   d* avg (fun t=>weight a b d t* bB a b v (- u) t)=
   -1/2* avg (fun t=>weight a b d t* bB a b u v t) +
   (d- -1/2)* avg (fun t=>weight b a (- d) t* bB b a v (- u) t):=by
 have he: avg (fun t=>weight a b d t* bB a b u v t) +
     avg (fun t=>weight a b d t* bB a b v (- u) t)=
     avg (fun t=>weight a b d t* aW u v t) +
     avg (fun t=>weight a b d t* aW v (- u) t):=by
   unfold avg
   rw [← intervalIntegral.integral_add
         ((bA ha hb d (c2 ha hb u v)).intervalIntegrable _ _)
         ((bA ha hb d (c2 ha hb v (- u))).intervalIntegrable _ _),
       ← intervalIntegral.integral_add
         ((bA ha hb d (bI u v)).intervalIntegrable _ _)
         ((bA ha hb d (bI v (- u))).intervalIntegrable _ _)]
   refine intervalIntegral.integral_congr fun t _=>?_
   simp only [← mul_add,← Complex.ofReal_add,norm_eq ha hb]
 have hr:=before_rule ha hb d u v
 rw [before_swap ha hb] at hr
 rw [after_swap ha hb]
 linear_combination he/2- hr
lemma scalar_rule (ha:0< a) (hb:0< b) (d:ℂ):
   avg (weight b a (- d))= avg (weight a b d):=by
 simpa using eR ha hb d (continuous_const (y:=(1:ℝ)))
end
end OMA.RealProduct.Angle
namespace OMA.RealProduct.QR
open Finset InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {n:ℕ} {E: Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def cut (x y: E):=y-(⟪x,y⟫/⟪x,x⟫)•x
def ao (v: Fin n→ E) (r:ℕ) (y: E):=
 y - ∑ i∈ Pieri.pre n r,(⟪gramSchmidt ℝ v i,y⟫/‖gramSchmidt ℝ v i‖^2)•gramSchmidt ℝ v i
def col (v: Fin n→ E) (i: Fin n):=ao v i.val (v i)
def bv (v: Fin n→ E) (i: Fin n):=⟪col v i,col v i⟫
lemma col_eq (v: Fin n→ E) (i: Fin n):col v i= gramSchmidt ℝ v i:=by
 have h: Pieri.pre n i.val= Finset.Iio i:=by ext;simp only [Pieri.mem_pre,mem_Iio,Fin.lt_def]
 rw [col,ao,h,sub_eq_iff_eq_add]
 simpa using gramSchmidt_def'' ℝ v i
lemma bp {v: Fin n→ E} (hv: LinearIndependent ℝ v) (i):0< bv v i:=by
 rw [bv,col_eq,real_inner_self_eq_norm_sq]
 exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero i hv))
@[simp] lemma residual_zero (v: Fin n→ E) (y: E):ao v 0 y= y:=by
 simp [ao]
lemma aL (v: Fin n→ E) (i: Fin n) (y: E):
   ao v (i.val+1) y= cut (col v i) (ao v i.val y):=by
 have h:⟪col v i,ao v i.val y⟫=⟪col v i,y⟫:=by
   rw [ao,inner_sub_right,inner_sum,sum_eq_zero,sub_zero]
   intro j hj
   rw [Pieri.mem_pre] at hj
   rw [real_inner_smul_right,col_eq,gramSchmidt_orthogonal ℝ _ (by omega),mul_zero]
 rw [cut,h,col_eq,real_inner_self_eq_norm_sq,ao,ao,Pieri.pre_succ,
   sum_insert (by simp)]
 abel
lemma residual_add (v: Fin n→ E) (r:ℕ) (x y: E):
   ao v r (x+ y)= ao v r x+ ao v r y:=by
 simp only [ao,inner_add_right,add_div,add_smul,sum_add_distrib]
 abel
lemma fk (v: Fin n→ E) (r:ℕ) (t:ℝ) (x: E):
   ao v r (t•x)= t•ao v r x:=by
 simp only [ao,real_inner_smul_right,smul_sub,smul_sum,smul_smul,mul_div_assoc]
lemma cut_inner {x: E} (hx:0 < ⟪x,x⟫) (y z: E):
   ⟪cut x y,cut x z⟫=⟪y,z⟫ - ⟪x,y⟫*⟪x,z⟫/⟪x,x⟫:=by
 simp only [cut,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
 rw [real_inner_comm x y]
 field_simp
 ring
lemma residual_prefix {v w: Fin n→ E} {r:ℕ} (hr: r≤ n) (h:∀ i: Fin n,i.val< r→ v i= w i):
   ao v r= ao w r:=by
 induction r with
 | zero=>funext;simp
 | succ r ih=>
   let i: Fin n:=⟨r,hr⟩
   have he: ao v i.val= ao w i.val:=ih (by omega) fun j hj=>h j (by omega)
   funext y
   change ao v (i.val+1) y= ao w (i.val+1) y
   rw [aL,aL,col,col,he,h i (by dsimp [i];omega)]
lemma residual_suffix {v w: Fin n→ E} {r:ℕ} (he: ao v r= ao w r)
   (h:∀ i: Fin n,r≤ i.val→ v i= w i) (k:ℕ) (hr: r≤ k) (hn: k≤ n):
   ao v k= ao w k:=by
 induction k,hr using Nat.le_induction with
 | base=>exact he
 | succ k hk ih=>
   let i: Fin n:=⟨k,hn⟩
   have he':ao v i.val= ao w i.val:=ih (by omega)
   funext y
   change ao v (i.val+1) y= ao w (i.val+1) y
   rw [aL,aL,col,col,he',h i hk]
def residual_cont {X: Type*} [TopologicalSpace X] {v: X→ Fin n→ E}
   (hv:∀ i,Continuous fun x=>v x i) (hli:∀ x,LinearIndependent ℝ (v x))
   (r:ℕ) (hr: r≤ n) {y: X→ E} (hy: Continuous y):
   Continuous fun x=>ao (v x) r (y x):=by
 induction r generalizing y with
 | zero=>simpa using hy
 | succ r ih=>
   let i: Fin n:=⟨r,hr⟩
   have hc: Continuous (fun x=>col (v x) i):=ih (by omega) (hv i)
   have hw:=ih (by omega) hy
   change Continuous fun x=>ao (v x) (i.val+1) (y x)
   simp_rw [aL,cut]
   exact hw.sub (((hc.inner (𝕜:=ℝ) hw).div (hc.inner (𝕜:=ℝ) hc) fun x=>
     (bp (hli x) i).ne').smul hc)
lemma col_cont {X: Type*} [TopologicalSpace X] {v: X→ Fin n→ E}
   (hv:∀ i,Continuous fun x=>v x i) (hli:∀ x,LinearIndependent ℝ (v x)) (i):
   Continuous fun x=>col (v x) i:=residual_cont hv hli _ i.isLt.le (hv i)
lemma pivot_cont {X: Type*} [TopologicalSpace X] {v: X→ Fin n→ E}
   (hv:∀ i,Continuous fun x=>v x i) (hli:∀ x,LinearIndependent ℝ (v x)) (i):
   Continuous fun x=>bv (v x) i:=(col_cont hv hli i).inner (𝕜:=ℝ) (col_cont hv hli i)
lemma schur_diff {x y z: E} (hx:0 < ⟪x,x⟫) (f: E→ₗ[ℝ] ℝ):
   f y* f z-((f x* f y*⟪x,z⟫+⟪x,y⟫*(f x* f z))*⟪x,x⟫ -
     (⟪x,y⟫*⟪x,z⟫)*(f x* f x))/⟪x,x⟫^2=
   f (cut x y)* f (cut x z):=by
 simp only [cut,map_sub,map_smul,smul_eq_mul]
 field_simp
 ring
def residual_deriv {v:ℝ→ Fin n→ E} (hli:∀ x,LinearIndependent ℝ (v x))
   (t:ℝ) (f: E→ₗ[ℝ] ℝ)
   (h:∀ i j,HasDerivAt (fun x=>⟪v x i,v x j⟫) (f (v t i)* f (v t j)) t)
   (r:ℕ) (hr: r≤ n) (i j: Fin n):
   HasDerivAt (fun x=>⟪ao (v x) r (v x i),ao (v x) r (v x j)⟫)
     (f (ao (v t) r (v t i))* f (ao (v t) r (v t j))) t:=by
 induction r generalizing i j with
 | zero=>simpa using h i j
 | succ r ih=>
   let k: Fin n:=⟨r,hr⟩
   have hn: r≤ n:=by omega
   have hp (x):0 < ⟪col (v x) k,col (v x) k⟫:=bp (hli x) k
   have hh:=(ih hn i j).sub (((ih hn k i).mul (ih hn k j)).div (ih hn k k) (hp t).ne')
   have he (x:ℝ) (y: E):ao (v x) (r+1) y= cut (col (v x) k) (ao (v x) r y):=
     aL _ k y
   simp_rw [he,cut_inner (hp _)]
   rw [← schur_diff (hp t)]
   exact hh
lemma pivot_deriv {v:ℝ→ Fin n→ E} (hli:∀ x,LinearIndependent ℝ (v x))
   (t:ℝ) (f: E→ₗ[ℝ] ℝ)
   (h:∀ i j,HasDerivAt (fun x=>⟪v x i,v x j⟫) (f (v t i)* f (v t j)) t) (i: Fin n):
   HasDerivAt (fun x=>Real.log (bv (v x) i))
     ((f (col (v t) i))^2/ bv (v t) i) t:=by
 rw [sq]
 exact (residual_deriv hli t f h _ i.isLt.le i i).log (bp (hli t) i).ne'
open Real
def left (x y: E) (t:ℝ):=cos t•x+ sin t•y
def right (x y: E) (t:ℝ):= - sin t•x+ cos t•y
def rotate (i j: Fin n) (t:ℝ) (v: Fin n→ E) (k: Fin n):=
 if k= i then left (v i) (v j) t else if k= j then right (v i) (v j) t else v k
lemma dC (v: Fin n→ E) (i j: Fin n) (t):rotate i j t v i= left (v i) (v j) t:=if_pos rfl
lemma c7 (v: Fin n→ E) {i j: Fin n} (h: i≠ j) (t):
   rotate i j t v j= right (v i) (v j) t:=by simp [rotate,h.symm]
lemma eN (v: Fin n→ E) {i j k: Fin n} (hi: k≠ i) (hj: k≠ j) (t):
   rotate i j t v k= v k:=by simp [rotate,hi,hj]
def rotate_add (v: Fin n→ E) {i j: Fin n} (h: i≠ j) (t s:ℝ):
   rotate i j s (rotate i j t v)= rotate i j (t+ s) v:=by
 funext k
 by_cases hi: k= i
 · subst k
   rw [dC,dC,dC,c7 _ h]
   simp only [left,right,sin_add,cos_add]
   module
 by_cases hj: k= j
 · subst k
   rw [c7 _ h,c7 _ h,dC,c7 _ h]
   simp only [left,right,sin_add,cos_add]
   module
 simp only [eN _ hi hj]
lemma rotate_cont {X: Type*} [TopologicalSpace X] {v: X→ Fin n→ E} {t: X→ℝ}
   (hv:∀ i,Continuous fun x=>v x i) (ht: Continuous t) (i j k):
   Continuous (fun x=>rotate i j (t x) (v x) k):=by
 unfold rotate left right
 split_ifs <;> fun_prop
lemma diagonalize (x y: E):∃ t:ℝ,⟪left x y t,right x y t⟫=0:=by
 let f:=fun t=>⟪left x y t,right x y t⟫
 have hc: Continuous f:=by unfold f left right;fun_prop
 have h₀: f 0=⟪x,y⟫:=by simp [f,left,right]
 have h₁: f (π/2)= -⟪x,y⟫:=by simp [f,left,right,real_inner_comm x y]
 have hp:0≤π/2:=by positivity
 have h:0∈ f '' Set.Icc 0 (π/2):=by
   rcases le_total ⟪x,y⟫ 0 with he|he
   · exact intermediate_value_Icc hp hc.continuousOn (by rw [h₀,h₁];exact ⟨he,neg_nonneg.mpr he⟩)
   · exact intermediate_value_Icc' hp hc.continuousOn (by rw [h₀,h₁];exact ⟨neg_nonpos.mpr he,he⟩)
 obtain ⟨t,_,ht⟩:=h
 exact ⟨t,ht⟩
structure Pair (x y: E) (a b:ℝ):Prop where
 ha:0< a
 hb:0< b
 hx:⟪x,x⟫= a^2
 hy:⟪y,y⟫= b^2
 hxy:⟪x,y⟫=0
variable {x y: E} {a b:ℝ}
lemma Pair.hyx (h: Pair x y a b):⟪y,x⟫=0:=(real_inner_comm x y).trans h.hxy
lemma Pair.first (h: Pair x y a b) (t:ℝ):
   ⟪left x y t,left x y t⟫= Angle.q a b t:=by
 simp only [left,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
   h.hx,h.hy,h.hxy,h.hyx,Angle.q]
 ring
lemma Pair.bR (h: Pair x y a b) (t:ℝ):
   ⟪left x y t,right x y t⟫=(b^2- a^2)* cos t* sin t:=by
 simp only [left,right,inner_add_left,inner_add_right,real_inner_smul_left,
   real_inner_smul_right,h.hx,h.hy,h.hxy,h.hyx]
 ring
lemma Pair.second (h: Pair x y a b) (t:ℝ):
   cut (left x y t) (right x y t)=
     (-(b^2)* sin t/ Angle.q a b t)•x+(a^2* cos t/ Angle.q a b t)•y:=by
 have hp:=Angle.cz h.ha h.hb t
 rw [cut,h.first,h.bR]
 unfold left right
 match_scalars <;> field_simp <;> unfold Angle.q
 · linear_combination - b^2* sin t* cos_sq_add_sin_sq t
 · linear_combination a^2* cos t* cos_sq_add_sin_sq t
lemma Pair.second_sq (h: Pair x y a b) (t:ℝ):
   ⟪cut (left x y t) (right x y t),cut (left x y t) (right x y t)⟫ =
     (a* b)^2/ Angle.q a b t:=by
 have hp:=Angle.cz h.ha h.hb t
 simp only [h.second,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
   h.hx,h.hy,h.hxy,h.hyx]
 field_simp
 unfold Angle.q
 ring
def Pair.tail (h: Pair x y a b) (t:ℝ) (z: E):
   cut (cut (left x y t) (right x y t)) (cut (left x y t) z)= cut y (cut x z):=by
 have hp:=Angle.cz h.ha h.hb t
 have ha:=h.ha
 have hb:=h.hb
 have hn:⟪cut (left x y t) (right x y t),left x y t⟫=0:=by
   rw [cut,inner_sub_left,real_inner_smul_left,real_inner_comm (left x y t) (right x y t),
     h.first,div_mul_cancel₀ _ hp.ne',sub_self]
 rw [cut,h.second_sq,show cut (left x y t) z= z-(⟪left x y t,z⟫/⟪left x y t,left x y t⟫)•left x y t from rfl,inner_sub_right,real_inner_smul_right,
   hn,mul_zero,sub_zero,h.first,h.second]
 simp only [left,cut,inner_add_left,inner_sub_right,real_inner_smul_left,
   real_inner_smul_right,h.hx,h.hy,h.hyx,mul_zero,sub_zero]
 match_scalars <;> first | ring1 | (field_simp;unfold Angle.q;ring)
lemma Pair.mark₁ (h: Pair x y a b) (t:ℝ) (f: E→ₗ[ℝ] ℝ):
   (f (left x y t))^2/⟪left x y t,left x y t⟫= Angle.bB a b (f x/ a) (f y/ b) t:=by
 rw [h.first,Angle.bB,mul_div_cancel₀ _ h.ha.ne',mul_div_cancel₀ _ h.hb.ne']
 simp only [left,Angle.aW,map_add,map_smul,smul_eq_mul]
 ring
lemma Pair.mark₂ (h: Pair x y a b) (t:ℝ) (f: E→ₗ[ℝ] ℝ):
   (f (cut (left x y t) (right x y t)))^2 /
     ⟪cut (left x y t) (right x y t),cut (left x y t) (right x y t)⟫ =
   Angle.bB a b (f y/ b) (-(f x/ a)) t:=by
 have hp:=Angle.cz h.ha h.hb t
 have ha:=h.ha
 have hb:=h.hb
 rw [h.second_sq,h.second]
 simp only [Angle.bB,Angle.aW,map_add,map_smul,smul_eq_mul]
 field_simp
 ring
variable {i j: Fin n} {v: Fin n→ E}
lemma ct (v: Fin n→ E) (hij: i< j) (t:ℝ) (k:ℕ) (hk: k≤ i.val):
   ao (rotate i j t v) k= ao v k:=by
 apply residual_prefix (by omega)
 exact fun l hl=>eN v (by omega) (by omega) t
lemma residual_left (v: Fin n→ E) (r:ℕ) (x y: E) (t:ℝ):
   ao v r (left x y t)= left (ao v r x) (ao v r y) t:=by
 simp only [left,residual_add,fk]
lemma eM (v: Fin n→ E) (r:ℕ) (x y: E) (t:ℝ):
   ao v r (right x y t)= right (ao v r x) (ao v r y) t:=by
 simp only [right,residual_add,fk]
lemma eo (v: Fin n→ E) (hij: i< j) (t:ℝ):
   col (rotate i j t v) i= left (col v i) (ao v i.val (v j)) t:=by
 rw [col,ct _ hij t _ le_rfl,dC,residual_left,col]
lemma col_right (v: Fin n→ E) (h: j.val= i.val+1) (t:ℝ):
   col (rotate i j t v) j= cut (left (col v i) (ao v i.val (v j)) t)
     (right (col v i) (ao v i.val (v j)) t):=by
 have hij: i< j:=by omega
 rw [col,h,aL,eo v hij,ct v hij t _ le_rfl,
   c7 _ hij.ne,eM,col]
def Diag (v: Fin n→ E) (i j: Fin n) (a b:ℝ):=Pair (col v i) (ao v i.val (v j)) a b
def diag_exists (v: Fin n→ E) (h: j.val= i.val+1)
   (hli:∀ t,LinearIndependent ℝ (rotate i j t v)):
   ∃ t a b,Diag (rotate i j t v) i j a b:=by
 have hij: i< j:=by omega
 obtain ⟨t,ht⟩:=diagonalize (col v i) (ao v i.val (v j))
 let w:=rotate i j t v
 have ho:⟪col w i,ao w i.val (w j)⟫=0:=by
   dsimp only [w]
   rw [eo v hij,ct _ hij _ _ le_rfl,c7 _ hij.ne,eM]
   exact ht
 have he: col w j= ao w i.val (w j):=by
   rw [col,h,aL,cut,ho,zero_div,zero_smul,sub_zero]
 refine ⟨t,√(bv w i),√(bv w j),sqrt_pos.mpr (bp (hli t) i),
   sqrt_pos.mpr (bp (hli t) j),(sq_sqrt (bp (hli t) i).le).symm,?_,ho⟩
 rw [sq_sqrt (bp (hli t) j).le]
 change ⟪ao w i.val (w j),ao w i.val (w j)⟫= bv w j
 rw [← he,bv]
lemma diag_right (h: j.val= i.val+1) (hd: Diag v i j a b):
   col v j= ao v i.val (v j):=by
 rw [col,h,aL,cut,hd.hxy,zero_div,zero_smul,sub_zero]
def col_other (h: j.val= i.val+1) (hd: Diag v i j a b) (t:ℝ)
   (k: Fin n) (hi: k≠ i) (hj: k≠ j):
   col (rotate i j t v) k= col v k:=by
 have hij: i< j:=by omega
 rw [col,col,eN _ hi hj]
 rcases lt_or_gt_of_ne hi with hk|hk
 · rw [ct _ hij t _ hk.le]
 have he: ao (rotate i j t v) (j.val+1)= ao v (j.val+1):=by
   funext y
   rw [aL,aL,col_right v h,diag_right h hd,h,aL,
     aL,eo v hij,ct _ hij _ _ le_rfl]
   exact Pair.tail hd t _
 have hk':j.val+1≤ k.val:=by omega
 rw [residual_suffix he (fun l hl=>eN v (by omega) (by omega) t) k.val hk' k.isLt.le]
lemma pivot_left (h: j.val= i.val+1) (hd: Diag v i j a b) (t:ℝ):
   bv (rotate i j t v) i= Angle.q a b t:=by
 rw [bv,eo v (show i< j by omega)]
 exact Pair.first hd t
lemma pivot_right (h: j.val= i.val+1) (hd: Diag v i j a b) (t:ℝ):
   bv (rotate i j t v) j=(a* b)^2/ Angle.q a b t:=by
 rw [bv,col_right v h]
 exact Pair.second_sq hd t
def mark (f: E→ₗ[ℝ] ℝ) (v: Fin n→ E) (i: Fin n):ℝ:=(f (col v i))^2/ bv v i
def raw (f: E→ₗ[ℝ] ℝ) (v: Fin n→ E) (i: Fin n):ℝ:=(f (v i))^2
lemma mark_left (h: j.val= i.val+1) (hd: Diag v i j a b) (t:ℝ) (f: E→ₗ[ℝ] ℝ):
   mark f (rotate i j t v) i=
     Angle.bB a b (f (col v i)/ a) (f (col v j)/ b) t:=by
 rw [mark,bv,eo v (show i< j by omega),diag_right h hd]
 exact Pair.mark₁ hd t f
lemma mark_right (h: j.val= i.val+1) (hd: Diag v i j a b) (t:ℝ) (f: E→ₗ[ℝ] ℝ):
   mark f (rotate i j t v) j=
     Angle.bB a b (f (col v j)/ b) (-(f (col v i)/ a)) t:=by
 rw [mark,bv,col_right v h,diag_right h hd]
 exact Pair.mark₂ hd t f
lemma raw_left (v: Fin n→ E) (i j: Fin n) (t:ℝ) (f: E→ₗ[ℝ] ℝ):
   raw f (rotate i j t v) i= Angle.aW (f (v i)) (f (v j)) t:=by
 simp only [raw,dC,left,map_add,map_smul,smul_eq_mul,Angle.aW]
 ring
lemma raw_right (v: Fin n→ E) (h: i≠ j) (t:ℝ) (f: E→ₗ[ℝ] ℝ):
   raw f (rotate i j t v) j= Angle.aW (f (v j)) (-(f (v i))) t:=by
 simp only [raw,c7 v h,right,map_add,map_smul,smul_eq_mul,Angle.aW]
 ring
def s (z: Pieri.Vec n) (k: Fin n):ℂ:=z k-((n:ℂ)- k.val)/2
def term (z: Pieri.Vec n) (v: Fin n→ E) (k: Fin n):ℂ:=
 s z k*(Real.log (bv v k):ℂ)
def power (z: Pieri.Vec n) (v: Fin n→ E):=Complex.exp (∑ k,term z v k)
def dd (z: Pieri.Vec n) (v: Fin n→ E) (i j: Fin n) (a b:ℝ):=
 Complex.exp ((∑ k∈(univ.erase i).erase j,term z v k) +
   (z i+ z j-((n:ℂ)- j.val))*(log (a* b):ℂ))
def dU (h: j.val= i.val+1) (hd: Diag v i j a b) (z: Pieri.Vec n) (t:ℝ):
   power z (rotate i j t v)= dd z v i j a b* Angle.weight a b (z i- z j) t:=by
 have ht:(∑ k∈(univ.erase i).erase j,term z (rotate i j t v) k)=
     ∑ k∈(univ.erase i).erase j,term z v k:=by
   refine sum_congr rfl fun k hk=>?_
   simp only [mem_erase] at hk
   rw [term,term,bv,bv,col_other h hd t k hk.2.1 hk.1]
 have hab:0< a* b:=mul_pos hd.ha hd.hb
 rw [power,← add_sum_erase _ _ (mem_univ i),
   ← add_sum_erase _ _ (show j∈ univ.erase i by simp;omega),ht,term,term,pivot_left h hd,
   pivot_right h hd,dd,Angle.weight,← Complex.exp_add,
   log_div (pow_ne_zero _ hab.ne') (Angle.cz hd.ha hd.hb t).ne',log_pow]
 unfold s
 rw [h]
 push_cast
 congr 1
 ring
def power_swap (h: j.val= i.val+1) (hd: Diag v i j a b) (z: Pieri.Vec n) (t:ℝ):
   power (z ∘ Equiv.swap i j) (rotate i j (t+π/2) v)=
     dd z v i j a b* Angle.weight b a (-(z i- z j)) t:=by
 have ho: dd (z ∘ Equiv.swap i j) v i j a b= dd z v i j a b:=by
   have ht:(∑ k∈(univ.erase i).erase j,term (z ∘ Equiv.swap i j) v k)=
       ∑ k∈(univ.erase i).erase j,term z v k:=by
     refine sum_congr rfl fun k hk=>?_
     simp only [mem_erase] at hk
     simp only [term,s,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1]
   simp only [dd,ht,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
     add_comm (z j) (z i)]
 have hq: Angle.q a b (t+π/2)= Angle.q b a t:=by simp [Angle.q,cos_add_pi_div_two,sin_add_pi_div_two,add_comm]
 rw [dU h hd,ho]
 simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,neg_sub,Angle.weight,
   hq,mul_comm b a]
lemma rotate_period (v: Fin n→ E) (i j: Fin n) (t:ℝ):
   rotate i j (t+2*π) v= rotate i j t v:=by
 funext k
 simp [rotate,left,right]
def turn (i j: Fin n) (v: Fin n→ E) (F:(Fin n→ E)→ℂ):=
 Angle.avg (fun t=>F (rotate i j t v))
lemma d0 (v: Fin n→ E) (i j: Fin n) (F:(Fin n→ E)→ℂ) (s:ℝ):
   Angle.avg (fun t=>F (rotate i j (t+ s) v))= turn i j v F:=by
 have hp: Function.Periodic (fun t=>F (rotate i j t v)) (2*π):=fun t=>congrArg F (rotate_period _ _ _ t)
 have h₁:=hp.intervalIntegral_add_eq (-π+ s) (-π)
 rw [show -π+ s+2*π=π+ s by ring,show -π+2*π=π by ring] at h₁
 exact (intervalIntegral.integral_comp_add_right (fun t=>F (rotate i j t v)) s).trans h₁
lemma cO (v: Fin n→ E) (h: i≠ j) (F:(Fin n→ E)→ℂ) (s:ℝ):
   turn i j (rotate i j s v) F= turn i j v F:=by
 rw [← d0 v i j F s]
 unfold turn
 simp_rw [rotate_add _ h,add_comm s]
def obs (w:(Fin n→ E)→ Fin n→ℝ) (z: Pieri.Vec n) (k: Fin n) (v: Fin n→ E):=
 power z v*(w v k:ℂ)
lemma turn_other (h: j.val= i.val+1) (hd: Diag v i j a b) (z: Pieri.Vec n) (k: Fin n)
   (w:(Fin n→ E)→ Fin n→ℝ) (hw:∀ t,w (rotate i j t v) k= w v k):
   turn i j v (obs w (z ∘ Equiv.swap i j) k)= turn i j v (obs w z k):=by
 rw [← d0 _ _ _ _ (π/2)]
 unfold turn obs
 simp_rw [power_swap h hd,dU h hd,hw]
 unfold Angle.avg
 rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
   intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
   show (∫ t in -π..π,Angle.weight b a (-(z i- z j)) t)=
     (∫ t in -π..π,Angle.weight a b (z i- z j) t) from Angle.scalar_rule hd.ha hd.hb _]
def turn_first [NeZero n] (h: j.val= i.val+1) (hi: i≠0) (z: Pieri.Vec n)
   (hli:∀ t,LinearIndependent ℝ (rotate i j t v)) (f: E→ₗ[ℝ] ℝ):
   turn i j v (obs (raw f) (z ∘ Equiv.swap i j) 0)= turn i j v (obs (raw f) z 0) ∧
   turn i j v (obs (mark f) (z ∘ Equiv.swap i j) 0)= turn i j v (obs (mark f) z 0):=by
 have hj: j≠0:=by have:(0: Fin n).val=0:=rfl;omega
 obtain ⟨s,a,b,hd⟩:=diag_exists v h hli
 have hij: i≠ j:=by omega
 constructor
 · rw [← cO v hij _ s,← cO v hij (obs (raw f) z 0) s]
   apply turn_other h hd
   intro t
   rw [raw,raw,eN _ hi.symm hj.symm]
 · rw [← cO v hij _ s,← cO v hij (obs (mark f) z 0) s]
   apply turn_other h hd
   intro t
   rw [mark,mark,bv,bv,col_other h hd t 0 hi.symm hj.symm]
def turn_raw (h: j.val= i.val+1) (hd: Diag v i j a b) (z: Pieri.Vec n) (f: E→ₗ[ℝ] ℝ):
   (z i- z j)* turn i j v (obs (raw f) z j)=1/2* turn i j v (obs (raw f) z i) +
   (z i- z j-1/2)* turn i j v (obs (raw f) (z ∘ Equiv.swap i j) i):=by
 have hij: i≠ j:=by omega
 have hu (u v t):Angle.aW u v (t+π/2)= Angle.aW v (- u) t:=by
   rw [Angle.aW,Angle.aW,cos_add_pi_div_two,sin_add_pi_div_two]
   ring
 rw [← d0 v i j (obs (raw f) (z ∘ Equiv.swap i j) i) (π/2)]
 unfold turn obs
 simp_rw [power_swap h hd,dU h hd,raw_right v hij,raw_left,hu,mul_assoc]
 unfold Angle.avg
 rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
   intervalIntegral.integral_const_mul]
 have hr:=Angle.before_rule hd.ha hd.hb (z i- z j) (f (v i)) (f (v j))
 unfold Angle.avg at hr
 linear_combination dd z v i j a b* hr
def turn_mark (h: j.val= i.val+1) (hd: Diag v i j a b) (z: Pieri.Vec n) (f: E→ₗ[ℝ] ℝ):
   (z i- z j)* turn i j v (obs (mark f) z j)= -1/2* turn i j v (obs (mark f) z i) +
   (z i- z j- -1/2)* turn i j v (obs (mark f) (z ∘ Equiv.swap i j) i):=by
 have hu (u v t):Angle.bB a b u v (t+π/2)= Angle.bB b a v (- u) t:=by
   unfold Angle.bB Angle.aW Angle.q
   rw [cos_add_pi_div_two,sin_add_pi_div_two]
   ring
 rw [← d0 v i j (obs (mark f) (z ∘ Equiv.swap i j) i) (π/2)]
 unfold turn obs
 simp_rw [power_swap h hd,dU h hd,mark_right h hd,mark_left h hd,hu,mul_assoc]
 unfold Angle.avg
 rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
   intervalIntegral.integral_const_mul]
 have hr:=Angle.after_rule hd.ha hd.hb (z i- z j) (f (col v i)/ a) (f (col v j)/ b)
 unfold Angle.avg at hr
 linear_combination dd z v i j a b* hr
lemma fn (h: j.val= i.val+1) (z: Pieri.Vec n)
   (hli:∀ t,LinearIndependent ℝ (rotate i j t v)) (f: E→ₗ[ℝ] ℝ):
   (z i- z j)* turn i j v (obs (raw f) z j)=1/2* turn i j v (obs (raw f) z i) +
     (z i- z j-1/2)* turn i j v (obs (raw f) (z ∘ Equiv.swap i j) i) ∧
   (z i- z j)* turn i j v (obs (mark f) z j)= -1/2* turn i j v (obs (mark f) z i) +
     (z i- z j- -1/2)* turn i j v (obs (mark f) (z ∘ Equiv.swap i j) i):=by
 obtain ⟨s,a,b,hd⟩:=diag_exists v h hli
 have hij: i≠ j:=by omega
 have hr:=turn_raw h hd z f
 have hm:=turn_mark h hd z f
 simp only [cO v hij] at hr hm
 exact ⟨hr,hm⟩
lemma cC {X: Type*} [TopologicalSpace X] {v: X→ Fin n→ E}
   (hv:∀ i,Continuous fun x=>v x i) (hli:∀ x,LinearIndependent ℝ (v x))
   {z: X→ Pieri.Vec n} (hz:∀ i,Continuous fun x=>z x i):
   Continuous (fun x=>power (z x) (v x)):=by
 apply Continuous.cexp
 apply continuous_finsetSum
 intro k _
 exact ((hz k).sub continuous_const).mul
   (Complex.continuous_ofReal.comp ((pivot_cont hv hli k).log fun x=>(bp (hli x) k).ne'))
lemma mark_cont {X: Type*} [TopologicalSpace X] {v: X→ Fin n→ E}
   (hv:∀ i,Continuous fun x=>v x i) (hli:∀ x,LinearIndependent ℝ (v x))
   {f: E→ₗ[ℝ] ℝ} (hf: Continuous f) (i):
   Continuous (fun x=>mark f (v x) i):=
 ((hf.comp (col_cont hv hli i)).pow 2).div (pivot_cont hv hli i)
   (fun x=>(bp (hli x) i).ne')
open MeasureTheory Matrix
abbrev O (n:ℕ):=↥(Matrix.orthogonalGroup (Fin n) ℝ)
local instance orthCompact (n:ℕ):CompactSpace (O n):=by
 refine isCompact_iff_compactSpace.mp ?_
 refine (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).matrix.of_isClosed_subset isClosed_unitary ?_
 intro A hA r s
 have h:=congrArg (fun M: Matrix (Fin n) (Fin n) ℝ=>M r r)
   ((mem_orthogonalGroup_iff _ _).mp hA)
 simp only [mul_apply,transpose_apply,one_apply_eq] at h
 have he: A r s* A r s≤1:=
   (single_le_sum (f:=fun k=>A r k* A r k) (fun k _=>mul_self_nonneg _) (mem_univ s)).trans_eq h
 exact ⟨by nlinarith,by nlinarith⟩
local instance orthMeas (n:ℕ):MeasurableSpace (O n):=borel _
local instance orthBorel (n:ℕ):BorelSpace (O n):=⟨rfl⟩
def haar (n:ℕ):Measure (O n):=
 Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
local instance haarProb (n:ℕ):IsProbabilityMeasure (haar n):=
 ⟨Measure.haarMeasure_self⟩
local instance haarLeft (n:ℕ):(haar n).IsMulLeftInvariant:=by unfold haar;infer_instance
abbrev Mat (n:ℕ):=Matrix (Fin n) (Fin n) ℝ
def action (A: Mat n) (v: Fin n→ E) (i: Fin n):=∑ k,A i k•v k
lemma action_mul (A B: Mat n) (v: Fin n→ E):
   action (A* B) v= action A (action B v):=by
 funext k
 simp only [action,mul_apply,smul_sum,sum_smul,smul_smul]
 rw [sum_comm]
def a6 (A: O n) {v: Fin n→ E} (hv: LinearIndependent ℝ v):
   LinearIndependent ℝ (action A.val v):=by
 rw [Fintype.linearIndependent_iff] at *
 intro c hc i
 simp only [action,smul_sum,smul_smul] at hc
 rw [sum_comm] at hc
 have h:∀ k,∑ j,c j* A.val j k=0:=hv _ (by simp only [sum_smul];exact hc)
 have he:=(mem_orthogonalGroup_iff _ _).mp A.property
 calc
   c i=∑ j,c j*(1: Mat n) j i:=by simp [one_apply]
   _=∑ j,c j*(A.val* A.valᵀ) j i:=by rw [he]
   _=∑ k,(∑ j,c j* A.val j k)* A.val i k:=by
     simp only [mul_apply,transpose_apply,mul_sum,sum_mul,mul_assoc]
     rw [sum_comm]
   _=0:=by simp [h]
lemma bo {X: Type*} [TopologicalSpace X] {w: X→ Fin n→ E} {A: X→ O n}
   (hw:∀ k,Continuous fun x=>w x k) (hA: Continuous A) (i):
   Continuous (fun x=>action (A x).val (w x) i):=by
 apply continuous_finsetSum
 intro k _
 exact ((hA.subtype_val.matrix_elem _ _).smul (hw k))
def rot (i j: Fin n) (t:ℝ):Mat n:=
 Matrix.of fun k l=>
   if k= i then cos t*(1: Mat n) i l+ sin t*(1: Mat n) j l
   else if k= j then - sin t*(1: Mat n) i l+ cos t*(1: Mat n) j l
   else (1: Mat n) k l
lemma rot_transpose (h: i≠ j) (t:ℝ):(rot i j t)ᵀ= rot i j (- t):=by
 ext k l
 simp only [transpose_apply,rot,of_apply,one_apply,sin_neg,cos_neg,neg_neg]
 split_ifs <;> grind
lemma c1 (v: Fin n→ E) (i j: Fin n) (t:ℝ):
   action (rot i j t) v= rotate i j t v:=by
 funext k
 simp only [action,rot,of_apply,one_apply,rotate,left,right]
 split_ifs <;> simp [add_smul,sum_add_distrib]
lemma rot_mul (h: i≠ j) (t s:ℝ):rot i j s* rot i j t= rot i j (t+ s):=by
 ext k l
 let w:=fun r: Fin n=>if r= l then (1:ℝ) else 0
 have ev (A: Mat n):action A w k= A k l:=by simp [action,w]
 rw [← ev (rot i j s* rot i j t),← ev (rot i j (t+ s)),action_mul,c1,c1,c1,rotate_add _ h]
lemma rot_zero (i j: Fin n):rot i j 0=1:=by
 ext k l
 simp only [rot,of_apply,cos_zero,sin_zero,one_mul,zero_mul,neg_zero,zero_add,add_zero]
 split_ifs <;> grind
def rotO (h: i≠ j) (t:ℝ):O n:=
 ⟨rot i j t,(mem_orthogonalGroup_iff _ _).mpr (by
   rw [rot_transpose h,rot_mul h,neg_add_cancel,rot_zero])⟩
def mean (v: Fin n→ E) (F:(Fin n→ E)→ℂ):=
 ∫ Q: O n,F (action Q.val v) ∂haar n
lemma rotate_li (h: i≠ j) (hv: LinearIndependent ℝ v) (t:ℝ):
   LinearIndependent ℝ (rotate i j t v):=by
 rw [← c1]
 exact a6 (rotO h t) hv
lemma mean_rotate (h: i≠ j) (v: Fin n→ E) (t:ℝ) (F:(Fin n→ E)→ℂ):
   mean v (fun w=>F (rotate i j t w))= mean v F:=by
 have eq (Q: O n):rotate i j t (action Q.val v)= action ((rotO h t)* Q).val v:=by
   change _= action (rot i j t* Q.val) v
   rw [action_mul,c1]
 simp only [mean,eq]
 exact integral_mul_left_eq_self (fun Q: O n=>F (action Q.val v)) (rotO h t)
def mean_turn (h: i≠ j) (v: Fin n→ E) (F:(Fin n→ E)→ℂ)
   (hc: Continuous (fun p: O n × ℝ=>F (rotate i j p.2 (action p.1.val v)))):
   Integrable (fun Q: O n=>turn i j (action Q.val v) F) (haar n) ∧
   mean v (fun w=>turn i j w F)=((π - -π:ℝ):ℂ)* mean v F:=by
 have hp: -π≤π:=by linarith [Real.pi_pos]
 let f:=fun (Q: O n) (t:ℝ)=>F (rotate i j t (action Q.val v))
 have hf: Integrable (Function.uncurry f) ((haar n).prod (volume.restrict (Set.Ioc (-π) π))):=by
   have he:(haar n).prod (volume.restrict (Set.Ioc (-π) π))=
       ((haar n).prod volume).restrict (Set.univ ×ˢ Set.Ioc (-π) π):=by
     rw [← Measure.prod_restrict,Measure.restrict_univ]
   rw [he]
   exact (hc.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)).mono_set
     (Set.prod_mono (Set.Subset.refl _) Set.Ioc_subset_Icc_self)
 unfold mean turn Angle.avg
 simp_rw [intervalIntegral.integral_of_le hp]
 refine ⟨hf.integral_prod_left,(integral_integral_swap hf).trans ?_⟩
 have ht (t:ℝ):(∫ Q,f Q t ∂haar n)= mean v F:=mean_rotate h v t F
 simp_rw [ht]
 rw [← intervalIntegral.integral_of_le hp,intervalIntegral.integral_const,Complex.real_smul]
 rfl
variable [NeZero n]
def M (v: Fin n→ E) (w:(Fin n→ E)→ Fin n→ℝ) (z: Pieri.Vec n) (k: Fin n):=
 mean v (obs w z k)
def Stable (w:(Fin n→ E)→ Fin n→ℝ):=
 ∀ {X: Type} [TopologicalSpace X] {g: X→ Fin n→ E},
   (∀ i,Continuous fun t=>g t i)→(∀ x,LinearIndependent ℝ (g x))→
   ∀ i,Continuous fun t=>w (g t) i
omit [NeZero n] in
lemma eI {w:(Fin n→ E)→ Fin n→ℝ} (hw: Stable w)
   {X: Type} [TopologicalSpace X] {g: X→ Fin n→ E}
   (hg:∀ i,Continuous fun t=>g t i) (hli:∀ x,LinearIndependent ℝ (g x))
   {z: X→ Pieri.Vec n} (hz:∀ i,Continuous fun x=>z x i) (k):
   Continuous (fun x=>obs w (z x) k (g x)):=
 (cC hg hli hz).mul (Complex.continuous_ofReal.comp (hw hg hli k))
def fi (hv: LinearIndependent ℝ v) (c:ℂ)
   (w:(Fin n→ E)→ Fin n→ℝ) (hw: Stable w)
   (h₀:∀ (i j: Fin n),j.val= i.val+1→ i≠0→∀ (z: Pieri.Vec n) (v: Fin n→ E),
     (∀ t,LinearIndependent ℝ (rotate i j t v))→
     turn i j v (obs w (z ∘ Equiv.swap i j) 0)= turn i j v (obs w z 0))
   (h₁:∀ (i j: Fin n),j.val= i.val+1→∀ (z: Pieri.Vec n) (v: Fin n→ E),
     (∀ t,LinearIndependent ℝ (rotate i j t v))→
     (z i- z j)* turn i j v (obs w z j)= c* turn i j v (obs w z i) +
     (z i- z j- c)* turn i j v (obs w (z ∘ Equiv.swap i j) i)):
   Pieri.Neighbor c (M v w):=by
 have hmean (i j: Fin n) (hij: i≠ j) (z: Pieri.Vec n) (k: Fin n):=
   mean_turn hij v (obs w z k)
     (eI (g:=fun p: O n × ℝ=>rotate i j p.2 (action p.1.val v))
       (z:=fun _=>z) hw
       (rotate_cont (v:=fun p: O n × ℝ=>action p.1.val v)
         (bo (w:=fun _=>v) (fun _=>continuous_const) continuous_fst) continuous_snd i j)
       (fun p=>rotate_li hij (a6 p.1 hv) p.2) (fun _=>continuous_const) k)
 have hp:((π - -π:ℝ):ℂ)≠0:=
   Complex.ofReal_ne_zero.mpr (by linarith [Real.pi_pos])
 constructor
 · intro z i j h hi
   have hij: i≠ j:=by omega
   apply mul_left_cancel₀ hp
   rw [M,M,← (hmean i j hij _ _).2,← (hmean i j hij _ _).2]
   exact integral_congr_ae (Filter.Eventually.of_forall fun Q=>
     h₀ i j h hi z _ (rotate_li hij (a6 Q hv)))
 · intro z i j h
   have hij: i≠ j:=by omega
   apply mul_left_cancel₀ hp
   rw [mul_add,mul_left_comm _ (z i- z j),mul_left_comm _ c,mul_left_comm _ (z i- z j- c)]
   unfold M
   rw [← (hmean i j hij z j).2,← (hmean i j hij z i).2,← (hmean i j hij _ i).2]
   unfold mean
   rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
     ← integral_add ((hmean i j hij z i).1.const_mul c)
       ((hmean i j hij (z ∘ Equiv.swap i j) i).1.const_mul (z i- z j- c))]
   exact integral_congr_ae (Filter.Eventually.of_forall fun Q=>
     h₁ i j h z _ (rotate_li hij (a6 Q hv)))
omit [NeZero n] in
lemma stable_raw {f: E→ₗ[ℝ] ℝ} (hf: Continuous f):Stable (n:=n) (raw f):=
 fun hg _ i=>(hf.comp (hg i)).pow 2
omit [NeZero n] in
lemma dg {f: E→ₗ[ℝ] ℝ} (hf: Continuous f):Stable (n:=n) (mark f):=
 fun hg hli i=>mark_cont hg hli hf i
lemma raw_neighbor (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f):
   Pieri.Neighbor (1/2) (M v (raw f)):=
 fi hv _ _ (stable_raw hf)
   (fun _ _ h hi z _ hli=>(turn_first h hi z hli f).1)
   (fun _ _ h z _ hli=>(fn h z hli f).1)
lemma mark_neighbor (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f):
   Pieri.Neighbor (-1/2) (M v (mark f)):=
 fi hv _ _ (dg hf)
   (fun _ _ h hi z _ hli=>(turn_first h hi z hli f).2)
   (fun _ _ h z _ hli=>(fn h z hli f).2)
omit [NeZero n] in
lemma raw_sum (Q: O n) (v: Fin n→ E) (f: E→ₗ[ℝ] ℝ):
   (∑ k,raw f (action Q.val v) k)=∑ k,raw f v k:=by
 have he (j l: Fin n):(∑ k,Q.val k j* Q.val k l)= if j= l then 1 else 0:=by
   have h:=congrArg (fun A: Mat n=>A j l) ((mem_orthogonalGroup_iff' _ _).mp Q.property)
   simpa only [mul_apply,transpose_apply,one_apply] using h
 simp only [raw,action,map_sum,map_smul,smul_eq_mul,sq]
 calc
   _=∑ k,∑ j,∑ l,(Q.val k j* Q.val k l)*(f (v j)* f (v l)):=by
     simp only [sum_mul,mul_sum]
     exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
   _=∑ j,∑ l,(∑ k,Q.val k j* Q.val k l)*(f (v j)* f (v l)):=by
     rw [sum_comm]
     refine sum_congr rfl fun j _=>?_
     simp only [sum_mul]
     rw [sum_comm]
   _=_:=by simp [he]
omit [NeZero n] in
lemma mean_sum (hv: LinearIndependent ℝ v) {w:(Fin n→ E)→ Fin n→ℝ} (hw: Stable w)
   (z: Pieri.Vec n) (c: Pieri.Vec n):
   (∑ k,c k* M v w z k)=
     mean v (fun g=>power z g*∑ k,c k*(w g k:ℂ)):=by
 have hc (k: Fin n):Continuous (fun Q: O n=>obs w z k (action Q.val v)):=
   eI (g:=fun Q: O n=>action Q.val v)
     (z:=fun _=>z) hw (bo (w:=fun _=>v) (fun _=>continuous_const)
     continuous_id) (fun Q=>a6 Q hv) (fun _=>continuous_const) k
 unfold M mean
 simp_rw [← integral_const_mul]
 rw [← integral_finsetSum _ fun k _=>((hc k).const_mul (c k)).integrable_of_hasCompactSupport
   (HasCompactSupport.of_compactSpace _)]
 apply integral_congr_ae
 filter_upwards with Q
 rw [mul_sum]
 exact sum_congr rfl fun k _=>by unfold obs;ring
def phi (v: Fin n→ E) (z: Pieri.Vec n):=mean v (power z)
def cQ (v: Fin n→ E) (z: Pieri.Vec n) (f: E→ₗ[ℝ] ℝ):=
 mean v (fun g=>power z g*∑ k,s z k*(mark f g k:ℂ))
lemma input_identity (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f)
   {z: Pieri.Vec n} (hz: Function.Injective z):
   ((∑ k,raw f v k:ℝ):ℂ)* phi v z=
     ∑ k,Pieri.P (1/2) z n k* M v (raw f) (Pieri.bi k z) 0:=by
 have h:=mean_sum hv (stable_raw hf) z (fun _=>1)
 simp only [one_mul] at h
 rw [← Pieri.input_sum (raw_neighbor hv hf) z hz,h]
 unfold phi mean
 rw [← integral_const_mul]
 refine integral_congr_ae (Filter.Eventually.of_forall fun Q=>?_)
 simp only [← Complex.ofReal_sum,raw_sum,mul_comm]
lemma output_identity (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f)
   {z: Pieri.Vec n} (hz: Function.Injective z):
   cQ v z f=∑ k,(z k-1/2) *
     (Pieri.P (-1/2) z n k* M v (mark f) (Pieri.bi k z) 0):=by
 rw [cQ,← mean_sum hv (dg hf)]
 exact Pieri.output_sum (mark_neighbor hv hf) z hz
open Mellin
omit [NeZero n] in
lemma dj (v: Fin n→ E) (z w: Z n) (he:∀ i,(z i).re=(w i).re):
   ‖power z v‖=‖power w v‖:=by
 rw [power,power,Complex.norm_exp,Complex.norm_exp,Complex.re_sum,Complex.re_sum]
 congr 1
 refine sum_congr rfl fun i _=>?_
 simp [term,s,Complex.mul_re,he]
lemma front_norm (v: Fin n→ E) (w:(Fin n→ E)→ Fin n→ℝ) (k: Fin n) (y: Y n):
   ‖obs w (Pieri.bi k (ag y)) 0 v‖=‖obs w (ag (0: Y n)) 0 v‖:=by
 rw [obs,obs,norm_mul,norm_mul,dj v _ (ag (0: Y n))]
 intro i
 simp [Pieri.bi,ag]
lemma obs_tame (hv: LinearIndependent ℝ v) (w:(Fin n→ E)→ Fin n→ℝ) (k: Fin n):
   Tame (fun y=>obs w (Pieri.bi k (ag y)) 0 v):=by
 refine dX ?_ ‖obs w (ag (0: Y n)) 0 v‖ fun y=>(front_norm v w k y).le
 exact (cC (v:=fun _=>v) (z:=fun y=>Pieri.bi k (ag y))
   (fun _=>continuous_const) (fun _=>hv) (fun i=>(bH _).1)).mul continuous_const
def front_factor (v: Fin n→ E) (k: Fin n) (y: Y n):
   ∃ A:ℂ,∀ t,power (Pieri.bi k (ag (Function.update y k t))) v=
     A* Complex.exp ((log (bv v 0):ℂ)* line t):=by
 let z:=Pieri.bi k (ag y)
 refine ⟨Complex.exp ((∑ i∈ univ.erase (0: Fin n),term z v i) -
   (n:ℂ)/2*(log (bv v 0):ℂ)),fun t=>?_⟩
 have h (i: Fin n) (hi: i∈ univ.erase (0: Fin n)):
     term (Pieri.bi k (ag (Function.update y k t))) v i= term z v i:=by
   have he: k.cycleRange.symm i≠ k:=by
     intro he
     exact ne_of_mem_erase hi (by simpa using k.cycleRange.symm_apply_eq.mp he)
   simp only [term,s,z,Pieri.bi,Function.comp_apply,ag,Function.update_of_ne he]
 rw [power,← sum_erase_add _ _ (mem_univ (0: Fin n)),sum_congr rfl h,← Complex.exp_add,
   term,s,Pieri.front_apply_zero,fe,Function.update_self]
 simp only [Fin.val_zero,Nat.cast_zero,sub_zero]
 congr 1
 ring
def obs_shift (hv: LinearIndependent ℝ v) (f: E→ₗ[ℝ] ℝ) (k: Fin n):
   (∫ y,edge (1/2) (ag y) k* obs (raw f) (Pieri.bi k (ag y)) 0 v)=
   ∫ y,(1/2- ag y k)* edge (-1/2) (ag y) k *
     obs (mark f) (Pieri.bi k (ag y)) 0 v:=by
 have hg:=cc (-1/2) k
   (((cf (1/2)).sub (bH k)).mul (obs_tame hv (mark f) k))
 simp_rw [← mul_assoc,mul_comm (edge _ _ _) (1/2-_)] at hg
 apply integrate_shift k (cc _ k (obs_tame hv (raw f) k)) hg
 intro y
 obtain ⟨A,hA⟩:=front_factor v k y
 refine ⟨log (bv v 0),A*(mark f v 0:ℂ),fun t=>?_⟩
 have he: raw f v 0= mark f v 0* bv v 0:=by
   rw [mark,div_mul_cancel₀ _ (bp hv 0).ne',raw]
   simp [col]
 have ht: ag (Function.update y k t) k= line t:=by simp [ag]
 rw [obs,obs,hA,ht,he,Complex.ofReal_mul,mul_add (log (bv v 0):ℂ),mul_one,
   Complex.exp_add,← Complex.ofReal_exp,exp_log (bp hv 0)]
 constructor <;> ring
def fh (hv: LinearIndependent ℝ v)
   {w:(Fin n→ E)→ Fin n→ℝ} (hw: Stable w)
   {K: Y n→ℂ} (hc: Continuous K) (hi: Integrable K volume) (k: Fin n):
   Integrable (fun y=>K y* M v w (Pieri.bi k (ag y)) 0) volume ∧
   (∫ y,K y* M v w (Pieri.bi k (ag y)) 0)=
     ∫ Q: O n,(∫ y,K y* obs w (Pieri.bi k (ag y)) 0 (action Q.val v)) ∂haar n:=by
 let F (y: Y n) (Q: O n):=K y* obs w (Pieri.bi k (ag y)) 0 (action Q.val v)
 have hf: Continuous (Function.uncurry F):=
   (hc.comp continuous_fst).mul
     (eI (g:=fun p: Y n × O n=>action p.2.val v)
       (z:=fun p=>Pieri.bi k (ag p.1)) hw
       (bo (w:=fun _=>v) (fun _=>continuous_const) continuous_snd)
       (fun p=>a6 p.2 hv) (fun i=>(bH _).1.comp continuous_fst) 0)
 have hb: Continuous (fun Q: O n=>obs w (ag (0: Y n)) 0 (action Q.val v)):=
   eI (g:=fun Q: O n=>action Q.val v)
     (z:=fun _=>ag (0: Y n)) hw
     (bo (w:=fun _=>v) (fun _=>continuous_const) continuous_id)
     (fun Q=>a6 Q hv) (fun _=>continuous_const) 0
 have hint: Integrable (Function.uncurry F) (volume.prod (haar n)):=by
   apply (hi.norm.mul_prod (hb.norm.integrable_of_hasCompactSupport
     (HasCompactSupport.of_compactSpace _))).mono' hf.aestronglyMeasurable
   filter_upwards with p
   simp only [Function.uncurry,F,norm_mul,front_norm,le_refl]
 have he:(fun y=>K y* M v w (Pieri.bi k (ag y)) 0)=
     (fun y=>∫ Q,F y Q ∂haar n):=by
   funext y
   exact (integral_const_mul _ _).symm
 rw [he]
 exact ⟨hint.integral_prod_left,integral_integral_swap hint⟩
def plus (k: Fin n) (y: Y n):=edge (1/2) (ag y) k
def minus (k: Fin n) (y: Y n):=(1/2- ag y k)* edge (-1/2) (ag y) k
def LHS (v: Fin n→ E) (f: E→ₗ[ℝ] ℝ) (k: Fin n) (y: Y n):=
 plus k y* M v (raw f) (Pieri.bi k (ag y)) 0
def RHS (v: Fin n→ E) (f: E→ₗ[ℝ] ℝ) (k: Fin n) (y: Y n):=
 minus k y* M v (mark f) (Pieri.bi k (ag y)) 0
lemma pair_shift (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f) (k: Fin n):
   Integrable (LHS v f k) volume ∧ Integrable (RHS v f k) volume ∧
   (∫ y,LHS v f k y)=(∫ y,RHS v f k y):=by
 have hp:=fh hv (stable_raw hf) (K:=plus k) (cont_edge _ _) (int_edge _ _) k
 have hm:=fh hv (dg hf) (K:=minus k)
   ((continuous_const.sub (bH k).1).mul (cont_edge _ _)) (int_edge_out k) k
 refine ⟨hp.1,hm.1,hp.2.trans (Eq.trans ?_ hm.2.symm)⟩
 exact integral_congr_ae (Filter.Eventually.of_forall fun Q=>obs_shift (a6 Q hv) f k)
lemma input_weighted (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f)
   (y: Y n):
   (∑ k,raw f v k:ℝ)*(W (ag y)* phi v (ag y))=
     ∑ k,LHS v f k y:=by
 simp only [LHS,plus,edge_eq,mul_assoc,← mul_sum]
 by_cases hz: Function.Injective (ag y)
 · rw [← input_identity hv hf hz,mul_left_comm]
 · simp [W_vanish hz]
lemma output_weighted (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f)
   (y: Y n):
   -(W (ag y)* cQ v (ag y) f)=∑ k,RHS v f k y:=by
 by_cases hz: Function.Injective (ag y)
 · rw [output_identity hv hf hz,mul_sum,← sum_neg_distrib]
   refine sum_congr rfl fun k _=>?_
   rw [RHS,minus,edge_eq]
   ring
 · simp [RHS,minus,edge_eq,W_vanish hz]
def cg (v: Fin n→ E):=∫ y,W (ag y)* phi v (ag y)
lemma ed (hv: LinearIndependent ℝ v) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f):
   (∫ y,W (ag y)* cQ v (ag y) f)=
     -((∑ k,raw f v k:ℝ):ℂ)* cg v:=by
 have h:=pair_shift hv hf
 have he:(∫ y,- (W (ag y)* cQ v (ag y) f))=
     ∫ y,((∑ k,raw f v k:ℝ):ℂ)*(W (ag y)* phi v (ag y)):=by
   simp_rw [input_weighted hv hf,output_weighted hv hf]
   rw [integral_finsetSum _ (fun k _=>(h k).2.1),integral_finsetSum _ (fun k _=>(h k).1)]
   exact sum_congr rfl fun k _=>(h k).2.2.symm
 rw [integral_neg,integral_const_mul] at he
 rw [neg_mul,← neg_eq_iff_eq_neg]
 exact he
open Filter
open scoped Topology
omit [NeZero n] in
lemma mean_cont {X: Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
   {F: X→ O n→ℂ} (hF: Continuous (Function.uncurry F)):
   Continuous (fun x=>∫ Q,F x Q ∂haar n):=by
 simpa using continuous_parametric_integral_of_continuous (μ:=haar n) hF isCompact_univ
omit [NeZero n] in
lemma mean_bound {F: O n→ℂ} {C:ℝ} (h:∀ Q,‖F Q‖≤ C):
   ‖∫ Q,F Q ∂haar n‖≤ C:=by
 simpa using norm_integral_le_of_norm_le_const (μ:=haar n) (Filter.Eventually.of_forall h)
omit [NeZero n] in
lemma mean_deriv {F D:ℝ→ O n→ℂ} (hF: Continuous (Function.uncurry F))
   (hD: Continuous (Function.uncurry D)) (h:∀ t Q,HasDerivAt (fun x=>F x Q) (D t Q) t)
   (t:ℝ):
   HasDerivAt (fun x=>∫ Q,F x Q ∂haar n) (∫ Q,D t Q ∂haar n) t:=by
 obtain ⟨C,hC⟩:=((isCompact_Icc (a:=t-1) (b:=t+1)).prod isCompact_univ).exists_bound_of_continuousOn
   hD.continuousOn
 have hs: Set.Icc (t-1) (t+1)∈𝓝 t:=Icc_mem_nhds (by linarith) (by linarith)
 have hc (r:ℝ):Continuous (F r):=hF.comp (continuous_const.prodMk continuous_id)
 have hd: Continuous (D t):=hD.comp (continuous_const.prodMk continuous_id)
 exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=haar n)
   (F:=F) (F':=D) (bound:=fun _=>C) hs
   (Eventually.of_forall fun r=>(hc r).aestronglyMeasurable)
   ((hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
   hd.aestronglyMeasurable
   (Eventually.of_forall fun Q r hr=>hC (r,Q) ⟨hr,Set.mem_univ _⟩)
   (integrable_const _) (Eventually.of_forall fun Q x _=>h x Q)).2
omit [NeZero n] in
lemma power_deriv {g:ℝ→ Fin n→ E} (hli:∀ t,LinearIndependent ℝ (g t))
   (f: E→ₗ[ℝ] ℝ) (t:ℝ)
   (h:∀ i j,HasDerivAt (fun x=>⟪g x i,g x j⟫) (f (g t i)* f (g t j)) t)
   (z: Pieri.Vec n):
   HasDerivAt (fun x=>power z (g x))
     (power z (g t)*∑ i,s z i*(mark f (g t) i:ℂ)) t:=by
 apply HasDerivAt.cexp
 exact HasDerivAt.fun_sum fun i _=>(pivot_deriv hli t f h i).ofReal_comp.const_mul _
omit [NeZero n] in
lemma action_deriv {g:ℝ→ Fin n→ E} (f: E→ₗ[ℝ] ℝ) (t:ℝ)
   (h:∀ i j,HasDerivAt (fun x=>⟪g x i,g x j⟫) (f (g t i)* f (g t j)) t)
   (A: Mat n) (i j: Fin n):
   HasDerivAt (fun x=>⟪action A (g x) i,action A (g x) j⟫)
     (f (action A (g t) i)* f (action A (g t) j)) t:=by
 simp only [action,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,
   map_sum,map_smul,smul_eq_mul,mul_sum,sum_mul]
 apply HasDerivAt.fun_sum
 intro l _
 apply HasDerivAt.fun_sum
 intro k _
 convert ((h k l).const_mul (A j l)).const_mul (A i k) using 1 <;> try rfl
 all_goals ring_nf
omit [NeZero n] in
lemma phi_cont {X: Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
   {v: X→ Fin n→ E} {z: X→ Pieri.Vec n}
   (hv:∀ i,Continuous fun x=>v x i) (hli:∀ x,LinearIndependent ℝ (v x))
   (hz:∀ i,Continuous fun x=>z x i):
   Continuous (fun x=>phi (v x) (z x)):=by
 apply mean_cont
 exact cC (v:=fun p: X × O n=>action p.2.val (v p.1))
   (z:=fun p=>z p.1)
   (bo (w:=fun p: X × O n=>v p.1) (fun i=>(hv i).comp continuous_fst) continuous_snd)
   (fun p=>a6 _ (hli p.1)) (fun i=>(hz i).comp continuous_fst)
omit [NeZero n] in
lemma slope_cont {X: Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
   {v: X→ Fin n→ E} {z: X→ Pieri.Vec n}
   (hv:∀ i,Continuous fun x=>v x i) (hli:∀ x,LinearIndependent ℝ (v x))
   (hz:∀ i,Continuous fun x=>z x i) {f: E→ₗ[ℝ] ℝ} (hf: Continuous f):
   Continuous (fun x=>cQ (v x) (z x) f):=by
 let w (p: X × O n):=action p.2.val (v p.1)
 have hw:∀ i,Continuous fun p=>w p i:=
   bo (w:=fun p: X × O n=>v p.1) (fun i=>(hv i).comp continuous_fst) continuous_snd
 have hl:∀ p,LinearIndependent ℝ (w p):=fun p=>a6 _ (hli p.1)
 apply mean_cont
 apply (cC (z:=fun p=>z p.1) hw hl (fun i=>(hz i).comp continuous_fst)).mul
 apply continuous_finsetSum
 intro k _
 exact (((hz k).comp continuous_fst).sub continuous_const).mul
   (Complex.continuous_ofReal.comp (mark_cont hw hl hf k))
variable {g:ℝ→ Fin n→ E}
omit [NeZero n] in
lemma phi_deriv (hg:∀ i,Continuous fun t=>g t i) (hli:∀ t,LinearIndependent ℝ (g t))
   {f: E→ₗ[ℝ] ℝ} (hf: Continuous f)
   (h:∀ t i j,HasDerivAt (fun x=>⟪g x i,g x j⟫) (f (g t i)* f (g t j)) t)
   (z: Pieri.Vec n) (t:ℝ):
   HasDerivAt (fun x=>phi (g x) z) (cQ (g t) z f) t:=by
 let w (p:ℝ × O n):=action p.2.val (g p.1)
 have hw:∀ i,Continuous fun p=>w p i:=
   bo (w:=fun p:ℝ × O n=>g p.1) (fun i=>(hg i).comp continuous_fst) continuous_snd
 have hl:∀ p,LinearIndependent ℝ (w p):=fun p=>a6 _ (hli p.1)
 have hc:=cC (z:=fun _=>z) hw hl (fun _=>continuous_const)
 refine mean_deriv (F:=fun t Q=>power z (w (t,Q)))
   (D:=fun t Q=>power z (w (t,Q))*∑ k,s z k*(mark f (w (t,Q)) k:ℂ)) hc
   (hc.mul (continuous_finsetSum _ fun k _=>continuous_const.mul
     (Complex.continuous_ofReal.comp (mark_cont hw hl hf k)))) ?_ t
 exact fun r Q=>power_deriv (g:=fun t=>w (t,Q)) (fun t=>hl _)
   f r (action_deriv f r (h r) Q.val) z
omit [NeZero n] in
lemma df (hg:∀ i,Continuous fun t=>g t i) (hli:∀ t,LinearIndependent ℝ (g t))
   (t:ℝ):
   ∃ C:ℝ,∀ x∈ Set.Icc (t-1) (t+1),∀ y: Y n,‖phi (g x) (ag y)‖≤ C:=by
 have hc:=cC (v:=fun p:ℝ × O n=>action p.2.val (g p.1))
   (z:=fun _=>ag (0: Y n))
   (bo (w:=fun p:ℝ × O n=>g p.1) (fun i=>(hg i).comp continuous_fst) continuous_snd)
   (fun p=>a6 _ (hli p.1)) (fun _=>continuous_const)
 obtain ⟨C,hC⟩:=((isCompact_Icc (a:=t-1) (b:=t+1)).prod isCompact_univ).exists_bound_of_continuousOn
   hc.continuousOn
 refine ⟨C,fun x hx y=>mean_bound fun Q=>?_⟩
 rw [dj _ (ag y) (ag (0: Y n)) (fun i=>by simp [ag])]
 exact hC (x,Q) ⟨hx,Set.mem_univ _⟩
omit [NeZero n] in
lemma int_phi (hv: LinearIndependent ℝ v):
   Integrable (fun y=>W (ag y)* phi v (ag y)) volume:=by
 obtain ⟨C,hC⟩:=df (g:=fun _=>v)
   (fun _=>continuous_const) (fun _=>hv) 0
 exact cv (dX
   (phi_cont (v:=fun _=>v) (z:=ag) (fun _=>continuous_const)
     (fun _=>hv) (fun i=>(bH i).1)) C (hC 0 (by constructor <;> norm_num)))
omit [NeZero n] in
lemma inversion_cont (hg:∀ i,Continuous fun t=>g t i) (hli:∀ t,LinearIndependent ℝ (g t)):
   Continuous (fun t=>cg (g t)):=by
 refine continuous_iff_continuousAt.mpr fun t=>?_
 obtain ⟨C,hC⟩:=df hg hli t
 refine continuousAt_of_dominated (μ:=volume)
   (F:=fun x y=>W (ag y)* phi (g x) (ag y))
   (bound:=fun y=>‖W (ag y)‖* C)
   (Eventually.of_forall fun x=>(int_phi (hli x)).aestronglyMeasurable)
   ?_ ((int_W n).norm.mul_const C) ?_
 · filter_upwards [Icc_mem_nhds (show t-1< t by linarith) (show t< t+1 by linarith)] with x hx
   exact Eventually.of_forall fun y=>by
     rw [norm_mul]
     exact mul_le_mul_of_nonneg_left (hC x hx y) (norm_nonneg _)
 · exact Eventually.of_forall fun y=>(continuous_const.mul
     (phi_cont (z:=fun _=>ag y) hg hli (fun _=>continuous_const))).continuousAt
omit [NeZero n] in
lemma slope_bound (hg:∀ i,Continuous fun t=>g t i) (hli:∀ t,LinearIndependent ℝ (g t))
   {f: E→ₗ[ℝ] ℝ} (hf: Continuous f) (t:ℝ):
   ∃ B: Y n→ℝ,Integrable B volume ∧ ∀ y: Y n,∀ x∈ Set.Icc (t-1) (t+1),
     ‖W (ag y)* cQ (g x) (ag y) f‖≤ B y:=by
 let w (p:ℝ × O n):=action p.2.val (g p.1)
 have hw:∀ i,Continuous fun p=>w p i:=
   bo (w:=fun p:ℝ × O n=>g p.1) (fun i=>(hg i).comp continuous_fst) continuous_snd
 have hl:∀ p,LinearIndependent ℝ (w p):=fun p=>a6 _ (hli p.1)
 have hc (k: Fin n):=eI (dg hf) hw hl
   (z:=fun _=>ag (0: Y n)) (fun _=>continuous_const) k
 have hb (k: Fin n):=((isCompact_Icc (a:=t-1) (b:=t+1)).prod
   isCompact_univ).exists_bound_of_continuousOn (hc k).continuousOn
 choose C hC using hb
 let B (y: Y n):=∑ k,‖W (ag y)* s (ag y) k‖* C k
 have hB: Integrable B volume:=by
   refine integrable_finsetSum _ fun k _=>?_
   exact (cv ((bH k).sub (cf _))).norm.mul_const _
 refine ⟨B,hB,fun y x hx=>?_⟩
 unfold cQ mean
 rw [← integral_const_mul]
 apply mean_bound
 intro Q
 dsimp only
 rw [mul_sum,mul_sum]
 apply (norm_sum_le _ _).trans
 refine sum_le_sum fun k _=>?_
 have he: W (ag y) *
     (power (ag y) (action Q.val (g x)) *
      (s (ag y) k*(mark f (action Q.val (g x)) k:ℂ)))=
     W (ag y)* s (ag y) k *
       obs (mark f) (ag y) k (action Q.val (g x)):=by unfold obs;ring
 rw [he,norm_mul]
 refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
 rw [obs,norm_mul,dj _ _ (ag (0: Y n)) (fun i=>by simp [ag]),← norm_mul]
 exact hC k (x,Q) ⟨hx,Set.mem_univ _⟩
def inversion_deriv (hg:∀ i,Continuous fun t=>g t i) (hli:∀ t,LinearIndependent ℝ (g t))
   {f: E→ₗ[ℝ] ℝ} (hf: Continuous f)
   (h:∀ t i j,HasDerivAt (fun x=>⟪g x i,g x j⟫) (f (g t i)* f (g t j)) t)
   (t:ℝ):
   HasDerivAt (fun x=>cg (g x))
     (-((∑ k,raw f (g t) k:ℝ):ℂ)* cg (g t)) t:=by
 obtain ⟨B,hB,hb⟩:=slope_bound hg hli hf t
 have hs: Set.Icc (t-1) (t+1)∈𝓝 t:=Icc_mem_nhds (by linarith) (by linarith)
 rw [← ed (hli t) hf]
 exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
   (F:=fun x y=>W (ag y)* phi (g x) (ag y))
   (F':=fun x y=>W (ag y)* cQ (g x) (ag y) f)
   (bound:=B) hs (Eventually.of_forall fun x=>(int_phi (hli x)).aestronglyMeasurable)
   (int_phi (hli t))
   ((cont_W n).mul (slope_cont (v:=fun _=>g t) (z:=ag)
     (fun _=>continuous_const) (fun _=>hli t) (fun i=>(bH i).1) hf)).aestronglyMeasurable
   (Eventually.of_forall hb) hB (Eventually.of_forall fun y x _=>
     (phi_deriv hg hli hf h (ag y) x).const_mul _)).2
def size (v: Fin n→ E):=∑ k,⟪v k,v k⟫
def aI (v: Fin n→ E):=Complex.exp (size v)* cg v
omit [NeZero n] in
lemma normalized_cont (hg:∀ i,Continuous fun t=>g t i)
   (hli:∀ t,LinearIndependent ℝ (g t)):Continuous (fun x=>aI (g x)):=
 (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
   (continuous_finsetSum _ fun i _=>(hg i).inner (𝕜:=ℝ) (hg i)))).mul (inversion_cont hg hli)
lemma fa (hg:∀ i,Continuous fun t=>g t i) (hli:∀ t,LinearIndependent ℝ (g t))
   {f: E→ₗ[ℝ] ℝ} (hf: Continuous f)
   (h:∀ t i j,HasDerivAt (fun x=>⟪g x i,g x j⟫) (f (g t i)* f (g t j)) t)
   (x y:ℝ):aI (g x)= aI (g y):=by
 have hd (t:ℝ):HasDerivAt (fun x=>aI (g x)) 0 t:=by
   have hs: HasDerivAt (fun x=>size (g x)) (∑ k,raw f (g t) k) t:=by
     simp only [size,raw,sq]
     exact HasDerivAt.fun_sum (fun i _=>h t i i)
   convert hs.ofReal_comp.cexp.mul (inversion_deriv hg hli hf h t) using 1 <;> try rfl
   ring
 exact is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) x y
variable {F: Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
omit [NeZero n] in
lemma gram_residual {w: Fin n→ F} (hv: LinearIndependent ℝ v) (hw: LinearIndependent ℝ w)
   (h:∀ i j,⟪v i,v j⟫=⟪w i,w j⟫) (r:ℕ) (hr: r≤ n) (i j: Fin n):
   ⟪ao v r (v i),ao v r (v j)⟫ =
     ⟪ao w r (w i),ao w r (w j)⟫:=by
 induction r generalizing i j with
 | zero=>simpa using h i j
 | succ r ih=>
   let k: Fin n:=⟨r,hr⟩
   have h₁:0 < ⟪col v k,col v k⟫:=bp hv k
   have h₂:0 < ⟪col w k,col w k⟫:=bp hw k
   have h₃:=ih (by omega)
   change ⟪ao v (k.val+1) (v i),ao v (k.val+1) (v j)⟫ =
     ⟪ao w (k.val+1) (w i),ao w (k.val+1) (w j)⟫
   simp only [aL,cut_inner h₁,cut_inner h₂]
   simp only [col,show k.val= r from rfl,h₃]
omit [NeZero n] in
lemma gram_action {w: Fin n→ F} (h:∀ i j,⟪v i,v j⟫=⟪w i,w j⟫)
   (A: Mat n) (i j: Fin n):
   ⟪action A v i,action A v j⟫=⟪action A w i,action A w j⟫:=by
 simp only [action,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,h]
omit [NeZero n] in
lemma d7 {w: Fin n→ F} (hv: LinearIndependent ℝ v) (hw: LinearIndependent ℝ w)
   (h:∀ i j,⟪v i,v j⟫=⟪w i,w j⟫):aI v= aI w:=by
 have he (Q: O n) (i: Fin n):bv (action Q.val v) i= bv (action Q.val w) i:=
   gram_residual (a6 Q hv) (a6 Q hw) (gram_action h _) _ i.isLt.le i i
 simp only [aI,size,h,cg,phi,mean,power,term,he]
def fm (v: Fin n→ E) (c: Fin n→ℝ) (t:ℝ) (i: Fin n):=
 WithLp.toLp 2 (v i,t* c i)
omit [NeZero n] in
lemma stack_li (hv: LinearIndependent ℝ v) (c: Fin n→ℝ) (t:ℝ):
   LinearIndependent ℝ (fm v c t):=by
 apply LinearIndependent.of_comp (WithLp.fstₗ 2 ℝ E ℝ)
 exact hv
omit [NeZero n] in
omit [InnerProductSpace ℝ E] in
lemma stack_cont (v: Fin n→ E) (c: Fin n→ℝ) (i: Fin n):
   Continuous fun t=>fm v c t i:=
 (WithLp.prod_continuous_toLp 2 E ℝ).comp
   (continuous_const.prodMk (continuous_id.mul continuous_const))
omit [NeZero n] in
lemma stack_gram (v: Fin n→ E) (c: Fin n→ℝ) (t:ℝ) (i j: Fin n):
   ⟪fm v c t i,fm v c t j⟫=⟪v i,v j⟫+(t* c i)*(t* c j):=by
 simp only [fm,WithLp.prod_inner_apply,Real.inner_apply]
def normalized_stack (hv: LinearIndependent ℝ v) (c: Fin n→ℝ):
   aI (fm v c 1)= aI v:=by
 let w:=fun x=>fm v c (Real.exp x)
 let f: WithLp 2 (E × ℝ)→ₗ[ℝ] ℝ:=Real.sqrt 2•WithLp.sndₗ 2 ℝ E ℝ
 have hf: Continuous f:=continuous_const.mul (WithLp.continuous_snd 2 E ℝ)
 have hg:∀ i,Continuous fun x=>w x i:=fun i=>
   (stack_cont _ _ i).comp Real.continuous_exp
 have hli:∀ x,LinearIndependent ℝ (w x):=fun x=>stack_li hv c _
 have hd (t:ℝ) (i j: Fin n):
     HasDerivAt (fun x=>⟪w x i,w x j⟫) (f (w t i)* f (w t j)) t:=by
   simp only [w,stack_gram]
   change HasDerivAt _ ((√2*(Real.exp t* c i))*(√2*(Real.exp t* c j))) _
   convert (((Real.hasDerivAt_exp t).mul_const (c i)).mul
     ((Real.hasDerivAt_exp t).mul_const (c j))).const_add ⟪v i,v j⟫ using 1 <;> try rfl
   linear_combination (Real.exp t^2* c i* c j)* Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
 have hlim: Tendsto (fun x=>aI (w x)) atBot (𝓝 (aI (fm v c 0))):=
   ((normalized_cont (stack_cont v c) (stack_li hv c)).tendsto _).comp Real.tendsto_exp_atBot
 have hc: Tendsto (fun x=>aI (w x)) atBot (𝓝 (aI (fm v c 1))):=by
   apply tendsto_const_nhds.congr'
   filter_upwards with x
   simpa only [w,Real.exp_zero] using fa hg hli hf hd 0 x
 refine (tendsto_nhds_unique hc hlim).trans (d7 (stack_li hv c 0) hv ?_)
 intro i j
 rw [stack_gram,zero_mul,zero_mul,add_zero]
def cJ (n:ℕ) (A: Fin n→ Fin n→ℝ) (c:ℂ):Prop:=
 ∃ (G: Type) (_: NormedAddCommGroup G) (_: InnerProductSpace ℝ G) (w: Fin n→ G),
   LinearIndependent ℝ w ∧ aI w= c ∧ ∀ i j,⟪w i,w j⟫= A i j
omit [NeZero n] in
lemma cJ.unique {A: Fin n→ Fin n→ℝ} {c d:ℂ}
   (h: cJ n A c) (h':cJ n A d):c= d:=by
 obtain ⟨G,ng,ig,v,hv,rfl,he⟩:=h
 obtain ⟨H,nh,ih,w,hw,rfl,he'⟩:=h'
 exact d7 hv hw fun i j=>(he i j).trans (he' i j).symm
lemma cJ.extend {A: Fin n→ Fin n→ℝ} {c:ℂ} (h: cJ n A c)
   {ι: Type} (s: Finset ι) (b:ι→ Fin n→ℝ):
   cJ n (fun i j=>A i j+∑ l∈ s,b l i* b l j) c:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using h
 | @insert l s hl ih=>
   obtain ⟨G,ng,ig,v,hv,hn,he⟩:=ih
   refine ⟨WithLp 2 (G × ℝ),_,_,fm v (b l) 1,stack_li hv _ _,
     (normalized_stack hv _).trans hn,fun i j=>?_⟩
   simp only [stack_gram,he,sum_insert hl]
   ring
abbrev Eu (m:ℕ):=EuclideanSpace ℝ (Fin m)
omit [NeZero n] in
lemma realizes_gram {r:ℕ} {v: Fin n→ Eu r} (hv: LinearIndependent ℝ v):
   cJ n (fun i j=>⟪v i,v j⟫) (aI v):=⟨Eu r,_,_,v,hv,rfl,fun _ _=>rfl⟩
lemma realizes_add {r m:ℕ} {v: Fin n→ Eu r} (hv: LinearIndependent ℝ v)
   (w: Fin n→ Eu m):
   cJ n (fun i j=>⟪v i,v j⟫+⟪w i,w j⟫) (aI v):=by
 simpa only [PiLp.inner_apply,Real.inner_apply] using
   (realizes_gram hv).extend univ (fun l i=>w i l)
lemma normalized_eq {r m:ℕ} {v: Fin n→ Eu r} {w: Fin n→ Eu m}
   (hv: LinearIndependent ℝ v) (hw: LinearIndependent ℝ w):aI v= aI w:=by
 apply (realizes_add hv w).unique
 simp_rw [add_comm ⟪v _,v _⟫]
 exact realizes_add hw v
def kappa (n:ℕ):=aI (EuclideanSpace.basisFun (Fin n) ℝ)
lemma inversion_eq {r:ℕ} {v: Fin n→ Eu r} (hv: LinearIndependent ℝ v):
   cg v= kappa n* Real.exp (- size v):=by
 have hu:=(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent
 have he: aI v= kappa n:=by
   exact normalized_eq hv hu
 rw [← he,aI,Complex.ofReal_exp,Complex.ofReal_neg,Complex.exp_neg]
 field_simp [Complex.exp_ne_zero]
end
end OMA.RealProduct.QR
namespace OMA.RealProduct.Chi
open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace
noncomputable section
variable {a:ℝ} {n:ℕ}
abbrev chi (a:ℝ):=gammaMeasure a (1/2)
def chi_integral {F: Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ha:0< a)
   (f:ℝ→ F):
   (∫ x,f x ∂chi a)=∫ x in Ioi (0:ℝ),
     ((1/2:ℝ)^a/ Real.Gamma a* x^(a-1)* Real.exp (-(1/2* x)))•f x:=by
 have hm: Measurable (gammaPDF a (1/2)):=(measurable_gammaPDFReal _ _).ennreal_ofReal
 have ht:∀ᵐ x ∂(volume: Measure ℝ),gammaPDF a (1/2) x < ⊤ :=
   Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
 rw [chi,gammaMeasure,integral_withDensity_eq_integral_toReal_smul hm ht,
   ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
 apply integral_congr_ae
 filter_upwards with x
 rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha (by norm_num) x)]
 by_cases hx:0≤ x
 · simp only [gammaPDFReal,if_pos hx,indicator_of_mem (mem_Ici.mpr hx)]
 · simp only [gammaPDFReal,if_neg hx,zero_smul,indicator_of_notMem (mt mem_Ici.mp hx)]
def chi_mgf (ha:0< a) {t:ℝ} (ht: t<1/2):
   mgf id (chi a) t=((1-2* t)⁻¹)^a:=by
 have hp:0<1/2- t:=by linarith
 have hG:=Real.Gamma_pos_of_pos ha
 rw [mgf,chi_integral ha]
 calc
   _=((1/2:ℝ)^a/ Real.Gamma a) *
       ∫ x in Ioi (0:ℝ),x^(a-1)* Real.exp (-((1/2- t)* x)):=by
     rw [← integral_const_mul]
     refine setIntegral_congr_fun measurableSet_Ioi fun x _=>?_
     simp only [id,smul_eq_mul,mul_assoc,← Real.exp_add]
     rw [show -(1/2* x)+ t* x= -((1/2- t)* x) by ring]
   _=((1/2:ℝ)*(1/(1/2- t)))^a:=by
     rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hp,Real.mul_rpow (by norm_num) (by positivity)]
     field_simp
   _=_:=by
     congr 1
     field_simp [show 1-2* t≠0 by linarith]
variable {Ω: Type*} [MeasurableSpace Ω] {μ: Measure Ω} {X:Ω→ℝ}
def chi_analytic (h:∀ t:ℝ,t<1/2→ mgf X μ t=((1-2* t)⁻¹)^a):
   AnalyticOnNhd ℂ (complexMGF X μ) {z:ℂ | z.re<1/2}:=by
 intro z hz
 apply analyticAt_complexMGF
 refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Iio_mem_nhds hz) ?_)
 intro t ht
 change t<1/2 at ht
 change Integrable _ _
 by_contra hn
 have he:=h t ht
 rw [mgf_undef hn] at he
 have:0<1-2* t:=by linarith
 exact (ne_of_gt (by positivity:0<((1-2* t)⁻¹)^a)) he.symm
def chi_law [IsProbabilityMeasure μ] (ha:0< a) (hm: Measurable X)
   (h:∀ t:ℝ,t<1/2→ mgf X μ t=((1-2* t)⁻¹)^a):μ.map X= chi a:=by
 let:=isProbabilityMeasure_gammaMeasure ha (by norm_num:(0:ℝ)<1/2)
 have eq: EqOn (complexMGF X μ) (complexMGF id (chi a)) {z:ℂ | z.re<1/2}:=by
   refine (chi_analytic h).eqOn_of_preconnected_of_frequently_eq
     (chi_analytic (a:=a) (fun _ ht=>chi_mgf ha ht))
     ((convex_Iio (1/2:ℝ)).linear_preimage Complex.reLm).isPreconnected
     (z₀:=0) (by simp) ?_
   have hs:∃ᶠ t:ℝ in 𝓝[≠] 0,complexMGF X μ t= complexMGF id (chi a) t:=by
     apply Eventually.frequently
     filter_upwards [mem_nhdsWithin_of_mem_nhds
       (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with t ht
     rw [complexMGF_ofReal,complexMGF_ofReal,h t ht,chi_mgf ha ht]
   rw [frequently_iff_seq_forall] at hs ⊢
   obtain ⟨u,hu,he⟩:=hs
   refine ⟨fun j=>u j,?_,he⟩
   rw [tendsto_nhdsWithin_iff] at hu ⊢
   exact ⟨by simpa only [Complex.ofReal_zero] using tendsto_ofReal_iff.mpr hu.1,by simpa using hu.2⟩
 apply Measure.ext_of_charFun
 funext t
 have he:=eq (x:=(t:ℂ)* Complex.I) (by simp)
 rwa [complexMGF_mul_I hm.aemeasurable,complexMGF_mul_I aemeasurable_id,Measure.map_id] at he
lemma chi_nonzero (a:ℝ):∀ᵐ x ∂chi a,x≠0:=by
 apply withDensity_absolutelyContinuous volume (gammaPDF a (1/2))
 simp
def factor (a:ℝ) (s:ℂ):ℂ:=
 (2:ℂ)^s* Complex.Gamma ((a:ℂ)+ s)/ Complex.Gamma (a:ℂ)
lemma factor_ne (ha:0< a) {s:ℂ} (hs:0< a+ s.re):factor a s≠0:=by
 apply div_ne_zero
 · exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
     (Complex.Gamma_ne_zero_of_re_pos (by simpa))
 · exact Complex.Gamma_ne_zero_of_re_pos (by simpa)
def chi_moment (ha:0< a) (s:ℂ) (hs:0< a+ s.re):
   (∫ x,Complex.exp (s*(Real.log x:ℂ)) ∂chi a)= factor a s:=by
 have hr:0<((a:ℂ)+ s).re:=by simpa
 have hh:0<(1/2:ℝ):=by norm_num
 have he:=Complex.integral_cpow_mul_exp_neg_mul_Ioi hr hh
 let A:ℝ:=(1/2:ℝ)^a/ Real.Gamma a
 rw [chi_integral ha]
 calc
   _=(A:ℂ)*∫ x in Ioi (0:ℝ),(x:ℂ)^((a:ℂ)+ s-1)* Complex.exp (-((1/2:ℝ)*(x:ℂ))):=by
     rw [← integral_const_mul]
     refine setIntegral_congr_fun measurableSet_Ioi fun x hx=>?_
     have hp:0< x:=hx
     have hn:=Complex.ofReal_ne_zero.mpr hp.ne'
     have hpow: Complex.exp (s*(Real.log x:ℂ))=(x:ℂ)^s:=by
       rw [Complex.cpow_def_of_ne_zero hn,← Complex.ofReal_log hp.le,mul_comm]
     rw [Complex.real_smul,hpow,show (a:ℂ)+ s-1=(↑(a-1:ℝ):ℂ)+ s by push_cast;ring,
       Complex.cpow_add _ _ hn,← Complex.ofReal_cpow hp.le]
     dsimp only [A]
     simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
     ring
   _= factor a s:=by
     rw [he,factor,show (1:ℂ)/↑(1/2:ℝ)=2 by norm_num,Complex.cpow_add _ _ (by norm_num:(2:ℂ)≠0)]
     have hi:(A:ℂ)*(2:ℂ)^(a:ℂ)=1/ Complex.Gamma (a:ℂ):=by
       unfold A
       rw [← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_cpow (by norm_num:(0:ℝ)≤2),
         ← Complex.ofReal_mul,div_mul_eq_mul_div,← Real.mul_rpow hh.le (by norm_num),
         Complex.Gamma_ofReal]
       norm_num
     linear_combination (2:ℂ)^s* Complex.Gamma ((a:ℂ)+ s)* hi
abbrev a4 (ι: Type) [Fintype ι]:=Measure.pi (fun _:ι=>gaussianReal 0 1)
lemma sq_law {ι: Type} [Fintype ι] (hι:0< Fintype.card ι):
   (a4 ι).map (fun x=>∑ i,(x i)^2)= chi ((Fintype.card ι:ℝ)/2):=by
 apply chi_law (by positivity) (by fun_prop)
 intro t ht
 have h:0<1-2* t:=by linarith
 simp only [mgf,Finset.mul_sum,Real.exp_sum]
 rw [integral_fintype_prod_eq_pow (ι:=ι) (μ:=gaussianReal 0 1)
   (fun x:ℝ=>Real.exp (t* x^2)),OMA.aC.gaussian_mgf_sq t ht,
   Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
 congr 1
 ring
lemma norm_law (hn:0< n):
   (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x=>‖x‖^2)= chi ((n:ℝ)/2):=by
 rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
 simpa [Function.comp_def,EuclideanSpace.real_norm_sq_eq] using
   sq_law (ι:=Fin n) (by simpa using hn)
variable {E F: Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
lemma ex {L: E→ F} (hL: Measurable L)
   (h:∀ y: F,∃ z: E,‖z‖=‖y‖ ∧ ∀ x,⟪L x,y⟫=⟪x,z⟫):
   (stdGaussian E).map L= stdGaussian F:=by
 apply Measure.ext_of_charFun
 funext y
 obtain ⟨z,hz,he⟩:=h y
 rw [charFun_stdGaussian,← hz,← charFun_stdGaussian]
 rw [charFun,integral_map hL.aemeasurable (by fun_prop),charFun]
 simp_rw [he]
lemma proj_map (K: Submodule ℝ E):
   (stdGaussian E).map K.orthogonalProjectionOnto= stdGaussian K:=by
 apply ex (by fun_prop)
 exact fun y=>⟨y,rfl,fun x=>K.inner_orthogonalProjectionOnto_eq_of_mem_right y x⟩
lemma norm_general (h:0< Module.finrank ℝ E):
   (stdGaussian E).map (fun x=>‖x‖^2)= chi ((Module.finrank ℝ E:ℝ)/2):=by
 let e:=(stdOrthonormalBasis ℝ E).repr
 have he:=norm_law h
 rw [← stdGaussian_map e,Measure.map_map (by fun_prop) (by fun_prop)] at he
 simpa [Function.comp_def] using he
lemma projected_law (K: Submodule ℝ E) (h:0< Module.finrank ℝ K):
   (stdGaussian E).map (fun x=>‖K.starProjection x‖^2)=
     chi ((Module.finrank ℝ K:ℝ)/2):=by
 have he:=norm_general h
 rw [← proj_map K,Measure.map_map (by fun_prop) (by fun_prop)] at he
 exact he
open InnerProductSpace Submodule
def below (v: Fin n→ E) (i: Fin n):=span ℝ (v '' Iio i)
omit [MeasurableSpace E] [BorelSpace E] in
lemma eZ (v: Fin n→ E) (i: Fin n):
   (below v i)ᗮ.starProjection (v i)= gramSchmidt ℝ v i:=by
 rw [below,← span_gramSchmidt_Iio ℝ v i,starProjection_orthogonal_val,
   gramSchmidt_def'' ℝ v i]
 rw [eq_starProjection_of_mem_orthogonal' (v:=∑ j∈ Finset.Iio i,
   (⟪gramSchmidt ℝ v j,v i⟫/‖gramSchmidt ℝ v j‖^2)•gramSchmidt ℝ v j)
   (z:=gramSchmidt ℝ v i)]
 · simp
 · exact sum_mem fun j hj=>smul_mem _ _ (subset_span
     (mem_image_of_mem _ (Finset.mem_Iio.mp hj)))
 · rw [mem_orthogonal]
   intro y hy
   induction hy using Submodule.span_induction with
   | mem y hy=>
     obtain ⟨j,hj,rfl⟩:=hy
     exact gramSchmidt_orthogonal ℝ v (ne_of_lt hj)
   | zero=>simp
   | add x y _ _ hx hy=>rw [inner_add_left,hx,hy,add_zero]
   | smul c x _ hx=>rw [real_inner_smul_left,hx,mul_zero]
 · simp [add_comm]
def piv (v: Fin n→ E) (i: Fin n):ℝ:=‖gramSchmidt ℝ v i‖^2
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma piv_li {v: Fin n→ E} (h:∀ i,piv v i≠0):LinearIndependent ℝ v:=by
 have hi: LinearIndependent ℝ (gramSchmidt ℝ v):=
   linearIndependent_of_ne_zero_of_inner_eq_zero
     (fun i he=>h i (by simp [piv,he])) (gramSchmidt_pairwise_orthogonal ℝ v)
 rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← span_gramSchmidt ℝ v]
 exact (finrank_span_eq_card hi).symm
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma below_rank {v: Fin n→ E} {i: Fin n} (h:∀ j< i,piv v j≠0):
   Module.finrank ℝ (below v i)= i.val:=by
 have hi: LinearIndependent ℝ (gramSchmidt ℝ v ∘ ((↑):Iio i→ Fin n)):=by
   refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
   · exact fun j he=>h j j.property (by simp [piv,show gramSchmidt ℝ v j=0 from he])
   · exact fun j k hjk=>gramSchmidt_orthogonal ℝ v (Subtype.coe_injective.ne hjk)
 rw [below,← span_gramSchmidt_Iio ℝ v i,image_eq_range]
 refine (finrank_span_eq_card hi).trans ?_
 rw [Fintype.card_Iio,Fin.card_Iio]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma below_update (v: Fin n→ E) {j i: Fin n} (h: j≤ i) (x: E):
   below (Function.update v i x) j= below v j:=by
 unfold below
 congr 1
 exact Set.EqOn.image_eq fun k hk=>Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hk h)) _ _
omit [MeasurableSpace E] [BorelSpace E] in
lemma piv_update (v: Fin n→ E) {j i: Fin n} (h: j< i) (x: E):
   piv (Function.update v i x) j= piv v j:=by
 rw [piv,piv,← eZ,← eZ,below_update _ h.le,Function.update_of_ne h.ne]
def shape (m:ℕ) (i: Fin n):=(((m- i.val:ℕ):ℝ)/2)
lemma piv_law (v: Fin n→ E) (i: Fin n) (hn: n≤ Module.finrank ℝ E)
   (h:∀ j< i,piv v j≠0):
   (stdGaussian E).map (fun x=>piv (Function.update v i x) i)=
     chi (shape (Module.finrank ℝ E) i):=by
 have he:=(below v i).finrank_add_finrank_orthogonal
 rw [below_rank h] at he
 simp_rw [piv,← eZ,below_update v le_rfl,Function.update_self]
 rw [projected_law _ (by omega),shape,show Module.finrank ℝ (below v i)ᗮ=
   Module.finrank ℝ E- i.val by omega]
open _root_.Finset (prod_erase_mul prod_congr ne_of_mem_erase)
open scoped ENNReal
lemma gs_meas (i: Fin n):
   Measurable fun x: Fin n→ E=>gramSchmidt ℝ x i:=by
 induction i using WellFoundedLT.induction with
 | ind i ih=>
   simp_rw [gramSchmidt_def ℝ _ i]
   apply (measurable_pi_apply i).sub
   apply Finset.measurable_sum
   intro j hj
   have hm:=ih j (Finset.mem_Iio.mp hj)
   simp_rw [starProjection_singleton]
   exact ((Measurable.inner (𝕜:=ℝ) hm (measurable_pi_apply i)).div (hm.norm.pow_const 2)).smul hm
lemma dA: Measurable (piv (n:=n) (E:=E)):=
 measurable_pi_lambda _ fun i=>(gs_meas i).norm.pow_const 2
def overwrite {X: Type} [MeasurableSpace X] (μ: Measure X) [IsProbabilityMeasure μ]
   (i: Fin n):
   MeasurePreserving (fun p:(Fin n→ X) × X=>Function.update p.1 i p.2)
     ((Measure.pi fun _=>μ).prod μ) (Measure.pi fun _=>μ):=by
 let f:=fun p:(Fin n→ X) × X=>Function.update p.1 i p.2
 have hf: Measurable f:=by
   apply measurable_pi_lambda
   intro j
   by_cases h: j= i
   · subst j
     simp only [f,Function.update_self]
     exact measurable_snd
   · simp only [f,Function.update_of_ne h]
     exact (measurable_pi_apply j).comp measurable_fst
 refine ⟨hf,(Measure.pi_eq (μ':=Measure.map f ((Measure.pi fun _=>μ).prod μ)) ?_).symm⟩
 intro s hs
 have he: f ⁻¹' (Set.univ.pi s)=(Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i:=by
   ext p
   simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod,f]
   constructor
   · intro H
     refine ⟨fun j=>?_,by simpa using H i⟩
     by_cases h: j= i
     · simp [h]
     · simpa [h] using H j
   · rintro ⟨H,hi⟩ j
     by_cases h: j= i
     · subst j;simpa using hi
     · simpa [h] using H j
 rw [Measure.map_apply hf (.univ_pi hs),he,Measure.prod_prod,Measure.pi_pi,
   ← prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,measure_univ,mul_one,
   ← prod_erase_mul _ (fun j=>μ (s j)) (Finset.mem_univ i)]
 congr 1
 exact prod_congr rfl fun j hj=>by rw [Function.update_of_ne (ne_of_mem_erase hj)]
abbrev frame (E: Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E] (n:ℕ):=
 Measure.pi (fun _: Fin n=>stdGaussian E)
def good (s: Fin n→ Set ℝ) (r:ℕ):Set (Fin n→ E):=
 {v | ∀ j,j.val< r→ piv v j∈ s j ∧ piv v j≠0}
lemma eY (s: Fin n→ Set ℝ) (hs:∀ j,MeasurableSet (s j)) (r:ℕ):
   MeasurableSet (good (E:=E) s r):=by
 have hm (j: Fin n):Measurable fun v: Fin n→ E=>piv v j:=
   (gs_meas j).norm.pow_const 2
 simp only [good,Set.ofPred_forall]
 exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>
   ((hm i) (hs i)).inter (measurableSet_eq_fun (hm i) measurable_const).compl
def good_step (s: Fin n→ Set ℝ) (hs:∀ j,MeasurableSet (s j)) (i: Fin n)
   (hn: n≤ Module.finrank ℝ E):
   frame E n (good s (i.val+1))=
     chi (shape (Module.finrank ℝ E) i) (s i)* frame E n (good s i.val):=by
 let A:=good (E:=E) s i.val
 let B:=good (E:=E) s (i.val+1)
 let P:=fun p:(Fin n→ E) × E=>Function.update p.1 i p.2
 have hm: MeasurableSet B:=eY s hs _
 have ha: MeasurableSet A:=eY s hs _
 have hp: MeasurePreserving P ((frame E n).prod (stdGaussian E)) (frame E n):=
   overwrite (stdGaussian E) i
 let C:=chi (shape (Module.finrank ℝ E) i) (s i)
 have he (v: Fin n→ E):stdGaussian E (Prod.mk v ⁻¹' (P ⁻¹' B))=
     A.indicator (fun _=>C) v:=by
   by_cases hv: v∈ A
   · rw [indicator_of_mem hv]
     let f:=fun x=>piv (Function.update v i x) i
     have hf: Measurable f:=((measurable_pi_apply i).comp dA).comp (by fun_prop)
     have heq: Prod.mk v ⁻¹' (P ⁻¹' B)= f ⁻¹' (s i \ {0}):=by
       ext x
       change (∀ j: Fin n,j.val< i.val+1→ piv (Function.update v i x) j∈ s j ∧
         piv (Function.update v i x) j≠0)↔ f x∈ s i ∧ f x≠0
       constructor
       · exact fun h=>h i (by omega)
       · intro h j hj
         rcases eq_or_ne j i with rfl|hne
         · exact h
         · have hji: j< i:=by omega
           rw [piv_update v hji]
           exact hv j hji
     have hl:(stdGaussian E).map f= chi (shape (Module.finrank ℝ E) i):=
       piv_law v i hn (fun j hj=>(hv j hj).2)
     rw [heq,← Measure.map_apply hf ((hs i).diff (measurableSet_singleton _)),hl]
     exact measure_congr ((chi_nonzero _).mono fun x hx=>propext (show x∈ s i \ {0}↔ x∈ s i by simp [hx]))
   · rw [indicator_of_notMem hv]
     have heq: Prod.mk v ⁻¹' (P ⁻¹' B)=∅:=by
       apply eq_empty_of_forall_notMem
       intro x hx
       apply hv
       intro j hj
       have hh: piv (Function.update v i x) j∈ s j ∧ piv (Function.update v i x) j≠0:=
         hx j (by omega)
       rwa [piv_update v (show j< i from hj)] at hh
     rw [heq,measure_empty]
 change frame E n B= C* frame E n A
 rw [← hp.measure_preimage hm.nullMeasurableSet,Measure.prod_apply (hm.preimage hp.measurable)]
 simp_rw [he]
 rw [lintegral_indicator ha,setLIntegral_const]
lemma dE (m:ℕ) (hm: n≤ m) (i: Fin n):0< shape m i:=by
 have:0< m- i.val:=by omega
 unfold shape
 positivity
def good_full (s: Fin n→ Set ℝ) (hs:∀ j,MeasurableSet (s j)) (hn: n≤ Module.finrank ℝ E):
   frame E n (good s n)=∏ j,chi (shape (Module.finrank ℝ E) j) (s j):=by
 let K:=fun j=>chi (shape (Module.finrank ℝ E) j) (s j)
 have he (r:ℕ) (hr: r≤ n):
     frame E n (good s r)=∏ j∈ Finset.univ with j.val< r,K j:=by
   induction r with
   | zero=>
     have h: good (E:=E) s 0= Set.univ:=by ext;simp [good]
     rw [h,measure_univ]
     simp
   | succ r ih=>
     let i: Fin n:=⟨r,hr⟩
     have h:(Finset.univ.filter fun j: Fin n=>j.val< r+1)=
         insert i (Finset.univ.filter fun j: Fin n=>j.val< r):=by
       ext j
       simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
       have: i.val= r:=rfl
       omega
     rw [h,Finset.prod_insert (by simp [i]),← ih (by omega)]
     exact good_step s hs i hn
 simpa [K] using he n le_rfl
lemma good_ae (hn: n≤ Module.finrank ℝ E):∀ᵐ v ∂frame E n,∀ i,piv v i≠0:=by
 have h:=good_full (fun _=>Set.univ) (fun _=>MeasurableSet.univ) hn
 have hp (i: Fin n):chi (shape (Module.finrank ℝ E) i) Set.univ=1:=
   (isProbabilityMeasure_gammaMeasure (dE _ hn i) (by norm_num:(0:ℝ)<1/2)).measure_univ
 simp_rw [hp,Finset.prod_const_one] at h
 have ha:∀ᵐ v ∂frame E n,v∈ good (fun _=>Set.univ) n:=
   (mem_ae_iff_prob_eq_one (eY _ (fun _=>MeasurableSet.univ) _)).mpr h
 exact ha.mono fun v hv i=>(hv i i.isLt).2
lemma joint_law (hn: n≤ Module.finrank ℝ E):
   (frame E n).map piv= Measure.pi (fun j: Fin n=>chi (shape (Module.finrank ℝ E) j)):=by
 let _ (i: Fin n):IsProbabilityMeasure (chi (shape (Module.finrank ℝ E) i)):=
   isProbabilityMeasure_gammaMeasure (dE _ hn i) (by norm_num)
 symm
 apply Measure.pi_eq
 intro s hs
 rw [Measure.map_apply dA (.univ_pi hs),← good_full s hs hn]
 exact measure_congr ((good_ae hn).mono fun x hx=>propext (by
   change x∈ piv ⁻¹' (Set.univ.pi s)↔ x∈ good s n
   simp [good,hx]))
def bh (s: Fin n→ℂ) (x: Fin n→ℝ):=
 ∏ i,Complex.exp (s i*(Real.log (x i):ℂ))
lemma chars_meas (s: Fin n→ℂ):Measurable (bh s):=by
 unfold bh
 fun_prop
def dQ (m:ℕ) (s: Fin n→ℂ):=∏ i,factor (shape m i) (s i)
def cn (m:ℕ) (s: Fin n→ℂ):=∀ i,0< shape m i+(s i).re
lemma moment_ne {m:ℕ} (hm: n≤ m) {s: Fin n→ℂ} (hs: cn m s):
   dQ m s≠0:=
 Finset.prod_ne_zero_iff.mpr fun i _=>factor_ne (dE _ hm i) (hs i)
lemma chars_average (hn: n≤ Module.finrank ℝ E) {s: Fin n→ℂ}
   (hs: cn (Module.finrank ℝ E) s):
   (∫ v,bh s (piv v) ∂frame E n)= dQ (Module.finrank ℝ E) s:=by
 let _ (i: Fin n):IsProbabilityMeasure (chi (shape (Module.finrank ℝ E) i)):=
   isProbabilityMeasure_gammaMeasure (dE _ hn i) (by norm_num)
 rw [← integral_map dA.aemeasurable (chars_meas s).aestronglyMeasurable,joint_law hn]
 unfold bh
 rw [
   integral_fintype_prod_eq_prod (fun i (x:ℝ)=>Complex.exp (s i*(Real.log x:ℂ)))]
 exact Finset.prod_congr rfl fun i _=>chi_moment (dE _ hn i) (s i) (hs i)
abbrev V (r:ℕ):=EuclideanSpace ℝ (Fin r)
abbrev dI (m r:ℕ):=Fin m × Fin r→ℝ
variable {m r:ℕ}
def act (A: dI m r):V r→ₗ[ℝ] V m:=
 Matrix.toEuclideanLin (Matrix.of fun i j=>A (i,j))
def project (u: Fin n→ V r) (x: V r):V n:=WithLp.toLp 2 (fun i=>⟪x,u i⟫)
def project_law {u: Fin n→ V r} (hu: Orthonormal ℝ u):
   MeasurePreserving (project u) (stdGaussian (V r)) (stdGaussian (V n)):=by
 have hm: Measurable (project u):=by unfold project;fun_prop
 refine ⟨hm,ex hm fun y=>⟨∑ i,y i•u i,?_,?_⟩⟩
 · have h:=hu.inner_sum (fun i=>y i) (fun i=>y i) Finset.univ
   rw [real_inner_self_eq_norm_sq] at h
   have he:‖∑ i,y i•u i‖^2=‖y‖^2:=by
     rw [h,EuclideanSpace.real_norm_sq_eq]
     simp [sq]
   exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
 · intro x
   rw [PiLp.inner_apply,inner_sum]
   exact Finset.sum_congr rfl fun i _=>by
     rw [Real.inner_apply,real_inner_smul_right,mul_comm];rfl
def row (u: Fin n→ V r) (x: Fin r→ℝ) (i: Fin n):ℝ:=∑ j,x j* u i j
def row_law {u: Fin n→ V r} (hu: Orthonormal ℝ u):
   MeasurePreserving (row u) (a4 (Fin r)) (a4 (Fin n)):=by
 have hp (r:ℕ):MeasurePreserving (WithLp.toLp 2) (a4 (Fin r)) (stdGaussian (V r)):=
   ⟨by fun_prop,map_pi_eq_stdGaussian⟩
 have hq (n:ℕ):MeasurePreserving (WithLp.ofLp: V n→ Fin n→ℝ)
     (stdGaussian (V n)) (a4 (Fin n)):=by
   refine ⟨by fun_prop,?_⟩
   rw [← (hp n).map_eq,Measure.map_map (by fun_prop) (hp n).measurable]
   exact Measure.map_id
 have he: row u= WithLp.ofLp ∘ project u ∘ WithLp.toLp 2:=by
   funext x i
   change _=⟪WithLp.toLp 2 x,u i⟫
   simp only [row,PiLp.inner_apply,Real.inner_apply]
 rw [he]
 exact (hq n).comp ((project_law hu).comp (hp r))
lemma columns {X Y: Type} [MeasurableSpace X] [MeasurableSpace Y] {μ: Measure X}
   [IsProbabilityMeasure μ] {ν: Measure Y} {f: X→ Y} (hf: MeasurePreserving f μ ν) (m:ℕ):
   MeasurePreserving (fun x: Fin m→ X=>fun i=>f (x i)) (Measure.pi fun _=>μ)
     (Measure.pi fun _=>ν):=by
 have hm:=hf.measurable
 let: IsProbabilityMeasure (μ.map f):=Measure.isProbabilityMeasure_map hm.aemeasurable
 refine ⟨measurable_pi_lambda _ fun i=>hm.comp (measurable_pi_apply i),?_⟩
 rw [Measure.pi_map_pi (f:=fun _: Fin m=>f) (fun _=>hm.aemeasurable),hf.map_eq]
lemma curryMP (m r:ℕ):
   MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin r) ℝ)
     (a4 (Fin m × Fin r)) (Measure.pi fun _: Fin m=>a4 (Fin r)):=by
 refine MeasurePreserving.symm (e:=(MeasurableEquiv.curry (Fin m) (Fin r) ℝ).symm) ?_
 refine ⟨MeasurableEquiv.measurable _,?_⟩
 simpa only [Measure.infinitePi_eq_pi] using
   Measure.infinitePi_map_curry_symm (fun (_: Fin m) (_: Fin r)=>gaussianReal 0 1)
lemma act_law {u: Fin n→ V r} (hu: Orthonormal ℝ u) (m:ℕ):
   MeasurePreserving (fun A: dI m r=>fun i=>act A (u i))
     (a4 (Fin m × Fin r)) (frame (V m) n):=by
 have ht: MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _=>ℝ)
     (Equiv.prodComm (Fin m) (Fin n))) (a4 (Fin m × Fin n)) (a4 (Fin n × Fin m)):=
   measurePreserving_piCongrLeft (fun _=>gaussianReal 0 1) _
 have hp: MeasurePreserving (WithLp.toLp 2) (a4 (Fin m)) (stdGaussian (V m)):=
   ⟨by fun_prop,map_pi_eq_stdGaussian⟩
 have hc:=(columns hp n).comp ((curryMP n m).comp (ht.comp
   ((curryMP m n).symm.comp ((columns (row_law hu) m).comp (curryMP m r)))))
 exact hc
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
 [MeasurableSpace F] [BorelSpace F] in
lemma below_normed (L: E→ₗ[ℝ] F) (v: Fin n→ E) (i: Fin n):
   below (L ∘ gramSchmidtNormed ℝ v) i= below (L ∘ v) i:=by
 rw [below,below,Set.image_comp,Set.image_comp,← map_span,← map_span,
   span_gramSchmidtNormed,span_gramSchmidt_Iio]
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
lemma piv_map (L: E→ₗ[ℝ] F) {v: Fin n→ E} (hv: LinearIndependent ℝ v) (i: Fin n):
   piv (L ∘ v) i= piv v i* piv (L ∘ gramSchmidtNormed ℝ v) i:=by
 have hm: L (v i)- L (gramSchmidt ℝ v i)∈ below (L ∘ v) i:=by
   rw [← map_sub,below,Set.image_comp,← map_span]
   apply mem_map_of_mem
   rw [← eZ,below,starProjection_orthogonal_val,sub_sub_cancel]
   exact starProjection_apply_mem _ _
 have he:(below (L ∘ v) i)ᗮ.starProjection (L (v i))=
     (below (L ∘ v) i)ᗮ.starProjection (L (gramSchmidt ℝ v i)):=by
   exact sub_eq_zero.mp (by rw [← map_sub];exact starProjection_orthogonal_apply_eq_zero hm)
 have hp:=norm_pos_iff.mpr (gramSchmidt_ne_zero i hv)
 unfold piv
 rw [← eZ (L ∘ v),← eZ (L ∘ gramSchmidtNormed ℝ v),below_normed,
   Function.comp_apply,Function.comp_apply,he,gramSchmidtNormed,map_smul,map_smul,norm_smul]
 rw [norm_inv]
 simp
 field_simp
def sample (v: Fin n→ V r) (A: dI m r):Fin n→ V m:=act A ∘ v
lemma success {v: Fin n→ V r} (hv: LinearIndependent ℝ v) (hm: n≤ m):
   ∀ᵐ A ∂a4 (Fin m × Fin r),
     LinearIndependent ℝ (sample v A) ∧ ∀ i,piv (sample v A) i≠0:=by
 have hd: Module.finrank ℝ (V m)= m:=by simp [V]
 have hg:=good_ae (E:=V m) (hm.trans_eq hd.symm)
 have ht:=(act_law (gramSchmidtNormed_orthonormal hv) m).quasiMeasurePreserving.ae hg
 filter_upwards [ht] with A hA
 have hn (i):piv (sample v A) i≠0:=by
   rw [sample,piv_map _ hv]
   exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hv))) (hA i)
 exact ⟨piv_li hn,hn⟩
def transfer {v: Fin n→ V r} (hv: LinearIndependent ℝ v) (hm: n≤ m)
   {s: Fin n→ℂ} (hs: cn m s):
   (∫ A,bh s (piv (sample v A)) ∂a4 (Fin m × Fin r))=
     bh s (piv v)* dQ m s:=by
 let u:=gramSchmidtNormed ℝ v
 have hp:=act_law (u:=u) (gramSchmidtNormed_orthonormal hv) m
 have hd: Module.finrank ℝ (V m)= m:=by simp [V]
 have hm':n≤ Module.finrank ℝ (V m):=hm.trans_eq hd.symm
 have hc:=chars_average hm' (s:=s) (by rwa [hd])
 rw [hd] at hc
 rw [← hc,← hp.map_eq,integral_map (f:=fun x=>bh s (piv x)) hp.measurable.aemeasurable
   ((chars_meas s).comp dA).aestronglyMeasurable,← integral_const_mul]
 apply integral_congr_ae
 filter_upwards [hp.quasiMeasurePreserving.ae (good_ae hm')] with A hA
 unfold bh
 rw [← Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun i _=>?_
 have hn: piv v i≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hv))
 change ∀ j,piv (act A ∘ gramSchmidtNormed ℝ v) j≠0 at hA
 rw [sample,piv_map _ hv,Real.log_mul hn (hA i),Complex.ofReal_add,mul_add,Complex.exp_add]
 rfl
lemma chars_ne (s: Fin n→ℂ) (x: Fin n→ℝ):bh s x≠0:=
 Finset.prod_ne_zero_iff.mpr fun _ _=>Complex.exp_ne_zero _
lemma chars_norm (s: Fin n→ℂ) (x: Fin n→ℝ):
   bh (fun i=>((s i).re:ℂ)) x=(‖bh s x‖:ℂ):=by
 simp only [bh,norm_prod,Complex.ofReal_prod,Complex.norm_exp,Complex.ofReal_exp,
   Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_mul]
lemma int_sample {v: Fin n→ V r} (hv: LinearIndependent ℝ v) (hm: n≤ m)
   {s: Fin n→ℂ} (hs: cn m s):
   Integrable (fun A=>bh s (piv (sample v A))) (a4 (Fin m × Fin r)):=by
 apply Integrable.of_integral_ne_zero
 rw [transfer hv hm hs]
 exact mul_ne_zero (chars_ne _ _) (moment_ne hm hs)
lemma norm_sample {v: Fin n→ V r} (hv: LinearIndependent ℝ v) (hm: n≤ m)
   {s: Fin n→ℂ} (hs: cn m s):
   (∫ A,‖bh s (piv (sample v A))‖ ∂a4 (Fin m × Fin r))=
     ‖bh s (piv v)‖*(dQ m (fun i=>((s i).re:ℂ))).re:=by
 have h:=transfer hv hm (s:=fun i=>((s i).re:ℂ)) (by simpa only [cn,Complex.ofReal_re] using hs)
 simp_rw [chars_norm] at h
 rw [integral_complex_ofReal] at h
 simpa using congrArg Complex.re h
open OMA.S_arxiv_2611_22414
open scoped Matrix
variable {K:ℕ} (D: Fin (K+2)→ℕ)
private abbrev bW (i: Fin (K+1)):=D i.castSucc
private def b7:
   MatrixEntry (bW D) ⊕ (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc)) ≃
     MatrixEntry D where
 toFun:=Sum.elim (fun a=>⟨a.1.castSucc,a.2⟩) (fun p=>⟨Fin.last K,p⟩)
 invFun a:=Fin.lastCases (motive:=fun j=>
   (Fin (D j.succ) × Fin (D j.castSucc))→
     MatrixEntry (bW D) ⊕ (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc)))
   (fun p=>.inr p) (fun j p=>.inl ⟨j,p⟩) a.1 a.2
 left_inv a:=by
   rcases a with ⟨j,p⟩ | p <;> simp
 right_inv a:=by
   rcases a with ⟨j,p⟩
   induction j using Fin.lastCases <;> simp
private lemma dV {N:ℕ} {d: Fin (N+1)→ℕ} (x: MatrixEntry d→ℝ):
   prefixProduct x 0 (Nat.zero_le N)=(1: Matrix (Fin (d 0)) (Fin (d 0)) ℝ):=by
 refine Matrix.ext (fun (i j: Fin (d 0))=>?_)
 change (if i.val= j.val then (1:ℝ) else 0)=(1: Matrix (Fin (d 0)) (Fin (d 0)) ℝ) i j
 simp [Matrix.one_apply,Fin.ext_iff]
private abbrev mm {l m n:ℕ} (A: Matrix (Fin l) (Fin m) ℝ)
   (B: Matrix (Fin m) (Fin n) ℝ):=A* B
private lemma eG (v: MatrixEntry D→ℝ) (k:ℕ) (hk: k≤ K):
   prefixProduct v k (Nat.le_succ_of_le hk)=
     prefixProduct (d:=bW D) (fun a=>v (b7 D (.inl a))) k hk:=by
 let x: MatrixEntry (bW D)→ℝ:=fun a=>v (b7 D (.inl a))
 induction k with
 | zero=>rfl
 | succ k ih=>
   let j: Fin K:=⟨k,hk⟩
   change mm (OMA.S_arxiv_2611_22414.factor v j.castSucc) (prefixProduct v k (by omega))=
     mm (OMA.S_arxiv_2611_22414.factor x j) (prefixProduct x k (by omega))
   rw [ih (Nat.le_of_succ_le hk)]
   rfl
variable {N:ℕ}
abbrev law (d: Fin (N+1)→ℕ):=a4 (MatrixEntry d)
def out (d: Fin (N+1)→ℕ) (v: Fin n→ V (d 0)) (x: MatrixEntry d→ℝ):
   Fin n→ V (d (Fin.last N)):=
 Matrix.toEuclideanLin (prefixProduct x N le_rfl) ∘ v
def out_meas (d: Fin (N+1)→ℕ):
   Measurable (fun p:(Fin n→ V (d 0)) × (MatrixEntry d→ℝ)=>out d p.1 p.2):=by
 have hp (k:ℕ) (hk: k≤ N) (i: Fin (d ⟨k,Nat.lt_succ_of_le hk⟩)) (l: Fin (d 0)):
     Measurable (fun x: MatrixEntry d→ℝ=>prefixProduct x k hk i l):=by
   induction k with
   | zero=>exact measurable_const
   | succ k ih=>
     simp only [prefixProduct]
     exact Finset.measurable_sum _ (fun j _=>(measurable_pi_apply _).mul (ih _ j))
 let f:=fun p:(Fin n→ V (d 0)) × (MatrixEntry d→ℝ)=>fun i=>
   WithLp.toLp 2 (fun j=>∑ k,prefixProduct p.2 N le_rfl j k* p.1 i k)
 suffices Measurable f from this
 apply measurable_pi_lambda
 intro i
 apply Measurable.comp (f:=fun p:(Fin n→ V (d 0)) × (MatrixEntry d→ℝ)=>
   fun j=>∑ k,prefixProduct p.2 N le_rfl j k* p.1 i k) (g:=WithLp.toLp 2) (by fun_prop)
 exact measurable_pi_lambda _ fun j=>Finset.measurable_sum _ fun k _=>
   ((hp _ _ _ _).comp measurable_snd).mul (by fun_prop)
abbrev splitE:=(MeasurableEquiv.sumPiEquivProdPi
   (fun _: MatrixEntry (bW D) ⊕ (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc))=>ℝ)).symm.trans
   (MeasurableEquiv.piCongrLeft (fun _=>ℝ) (b7 D))
lemma splitMP: MeasurePreserving (splitE D)
   ((law (bW D)).prod (a4 (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc)))) (law D):=
 (measurePreserving_piCongrLeft (fun _: MatrixEntry D=>gaussianReal 0 1) (b7 D)).comp
   (measurePreserving_sumPiEquivProdPi_symm (fun _=>gaussianReal 0 1))
def e1 (v: Fin n→ V (D 0)) (x: MatrixEntry (bW D)→ℝ)
   (y: dI (D (Fin.last _)) (D (Fin.last K).castSucc)):
   out D v (splitE D (x,y))= sample (out (bW D) v x) y:=by
 let w:=splitE D (x,y)
 have he (a):w (b7 D a)= Sum.elim x y a:=by
   unfold w splitE
   rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
   cases a <;> rfl
 have hp:=eG D w K le_rfl
 simp only [he,Sum.elim_inl] at hp
 have hq: OMA.S_arxiv_2611_22414.factor w (Fin.last K)= Matrix.of (fun i j=>y (i,j)):=
   Matrix.ext fun i j=>he (.inr (i,j))
 funext i
 apply WithLp.ofLp_injective 2
 change (mm (OMA.S_arxiv_2611_22414.factor w (Fin.last K)) (prefixProduct w K (by omega))) *ᵥ
   (v i).ofLp= Matrix.of (fun i j=>y (i,j)) *ᵥ (prefixProduct x K le_rfl *ᵥ (v i).ofLp)
 unfold mm
 erw [Matrix.mulVec_mulVec,hq,hp]
 rfl
lemma out_zero (d: Fin (0+1)→ℕ) (v: Fin n→ V (d 0)) (x: MatrixEntry d→ℝ):
   out d v x= v:=by
 funext i
 apply WithLp.ofLp_injective 2
 change prefixProduct x 0 le_rfl *ᵥ (v i).ofLp=(v i).ofLp
 erw [dV,Matrix.one_mulVec]
lemma out_fix (d: Fin (N+1)→ℕ) (v: Fin n→ V (d 0)):Measurable (out d v):=
 (out_meas (n:=n) d).comp (f:=fun x: MatrixEntry d→ℝ=>(v,x)) (measurable_const.prodMk measurable_id)
def out_li (d: Fin (N+1)→ℕ) (hd:∀ i,n≤ d i) (v: Fin n→ V (d 0))
   (hv: LinearIndependent ℝ v):
   ∀ᵐ x ∂law d,LinearIndependent ℝ (out d v x):=by
 induction N with
 | zero=>exact Eventually.of_forall fun x=>by rw [out_zero];exact hv
 | succ K ih=>
   have hp:=splitMP d
   let P:=fun z=>out d v (splitE d z)
   have hm: Measurable P:=(out_fix d v).comp hp.measurable
   have ha:∀ᵐ z ∂(law (bW d)).prod (a4 (Fin (d (Fin.last _)) × Fin (d (Fin.last K).castSucc))),
       P z∈ good (fun _=>Set.univ) n:=by
     rw [Measure.ae_prod_iff_ae_ae (hm (eY _ (fun _=>MeasurableSet.univ) _))]
     filter_upwards [ih (bW d) (fun i=>hd i.castSucc) v hv] with x hx
     filter_upwards [success hx (hd (Fin.last _))] with y hy
     unfold P
     rw [e1]
     exact fun j _=>⟨Set.mem_univ _,hy.2 j⟩
   filter_upwards [hp.symm.quasiMeasurePreserving.ae ha] with w hw
   unfold P at hw
   rw [MeasurableEquiv.apply_symm_apply] at hw
   exact piv_li fun i=>(hw i i.isLt).2
def en (d: Fin (N+1)→ℕ) (s: Fin n→ℂ):=∏ j: Fin N,dQ (d j.succ) s
def average (d: Fin (N+1)→ℕ) (hd:∀ i,n≤ d i)
   (v: Fin n→ V (d 0)) (hv: LinearIndependent ℝ v)
   {s: Fin n→ℂ} (hs:∀ i,cn (d i) s):
   (∫ x,bh s (piv (out d v x)) ∂law d)= bh s (piv v)* en d s:=by
 induction N with
 | zero=>simp [out_zero,en]
 | succ K ih=>
   have hp:=splitMP d
   have hli:=out_li (bW d) (fun i=>hd i.castSucc) v hv
   have hi:=ih (bW d) (fun i=>hd i.castSucc) v hv (fun i=>hs i.castSucc)
   have hi':Integrable (fun x=>bh s (piv (out (bW d) v x))) (law (bW d)):=by
     apply Integrable.of_integral_ne_zero
     rw [hi]
     exact mul_ne_zero (chars_ne _ _) (Finset.prod_ne_zero_iff.mpr fun j _=>
       moment_ne (hd j.succ.castSucc) (hs j.succ.castSucc))
   let f:=fun z=>bh s (piv (out d v (splitE d z)))
   have hm: Measurable f:=
     (chars_meas s).comp (dA.comp ((out_fix d v).comp hp.measurable))
   have hint: Integrable f
       ((law (bW d)).prod (a4 (Fin (d (Fin.last _)) × Fin (d (Fin.last K).castSucc)))):=by
     apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
     constructor
     · filter_upwards [hli] with x hx
       simp only [f,e1]
       exact int_sample hx (hd _) (hs _)
     · refine (hi'.norm.mul_const (dQ (d (Fin.last _)) (fun i=>((s i).re:ℂ))).re).congr ?_
       filter_upwards [hli] with x hx
       simp only [f,e1]
       exact (norm_sample hx (hd _) (hs _)).symm
   rw [← hp.integral_comp',integral_prod f hint]
   have hmul: en d s= en (bW d) s* dQ (d (Fin.last _)) s:=
     Fin.prod_univ_castSucc _
   erw [hmul,← mul_assoc,← hi,← integral_mul_const]
   apply integral_congr_ae
   filter_upwards [hli] with x hx
   simp only [f,e1]
   exact transfer hx (hd _) (hs _)
def exchange {X Y H: Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]
   (μ: Measure X) (ν: Measure Y) (ρ: Measure H) [IsProbabilityMeasure μ] [SFinite ν]
   [IsProbabilityMeasure ρ] (W: Y→ℂ) (F: Y→ H→ X→ℂ) (G: Y→ℂ) (c:ℝ)
   (hw: Measurable W) (hi: Integrable W ν)
   (hm: Measurable (fun p:(Y × H) × X=>F p.1.1 p.1.2 p.2))
   (hint:∀ y q,Integrable (F y q) μ)
   (he:∀ y q,(∫ x,F y q x ∂μ)= G y)
   (hb:∀ y q,(∫ x,‖F y q x‖ ∂μ)= c):
   (∫ x,∫ y,W y*(∫ q,F y q x ∂ρ) ∂ν ∂μ)=∫ y,W y* G y ∂ν:=by
 let f:=fun p:(Y × H) × X=>W p.1.1* F p.1.1 p.1.2 p.2
 have ht: Integrable f ((ν.prod ρ).prod μ):=by
   have hfm: Measurable f:=(hw.comp (measurable_fst.comp measurable_fst)).mul hm
   refine (integrable_prod_iff hfm.aestronglyMeasurable).mpr ⟨?_,?_⟩
   · exact Eventually.of_forall fun p=>(hint p.1 p.2).const_mul (W p.1)
   · simp only [f,norm_mul,integral_const_mul,hb]
     exact (hi.norm.mul_const c).comp_fst ρ
 calc
   _=∫ p,f p ∂((ν.prod ρ).prod μ):=by
     rw [integral_prod_symm f ht]
     apply integral_congr_ae
     filter_upwards [ht.prod_left_ae] with x hx
     rw [integral_prod _ hx]
     simp only [f,integral_const_mul]
   _=_:=by
     rw [integral_prod f ht,integral_prod _ ht.integral_prod_left]
     simp [f,integral_const_mul,he]
set_option maxHeartbeats 800000 in
def exchange_out {Y H: Type} [MeasurableSpace Y] [MeasurableSpace H]
   (ν: Measure Y) (ρ: Measure H) [SFinite ν] [IsProbabilityMeasure ρ]
   (W: Y→ℂ) (hw: Measurable W) (hi: Integrable W ν)
   (d: Fin (N+1)→ℕ) (hd:∀ i,n≤ d i)
   (v: H→ Fin n→ V (d 0)) (hv:∀ q,LinearIndependent ℝ (v q)) (hm: Measurable v)
   (b: Fin n→ℝ) (hb:∀ q,piv (v q)= b) (s: Y→ Fin n→ℂ)
   (hs:∀ y i,cn (d i) (s y)) (ht: Measurable s)
   (u: Fin n→ℂ) (hu:∀ y i,((s y i).re:ℂ)= u i):
   (∫ x,∫ y,W y*(∫ q,bh (s y) (piv (out d (v q) x)) ∂ρ) ∂ν ∂law d)=
     ∫ y,W y*(bh (s y) b* en d (s y)) ∂ν:=by
 let f:=fun y q x=>bh (s y) (piv (out d (v q) x))
 refine exchange (law d) ν ρ W f _ (bh u b* en d u).re hw hi ?_ ?_ ?_ ?_
 · have h₁: Measurable fun p:(Y × H) × (MatrixEntry d→ℝ)=>
       piv (out d (v p.1.2) p.2):=dA.comp ((out_meas (n:=n) d).comp (f:=fun p:(Y × H) × (MatrixEntry d→ℝ)=>(v p.1.2,p.2))
         ((hm.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
   have h₂: Measurable fun p:(Y × H) × (MatrixEntry d→ℝ)=>s p.1.1:=
     ht.comp (measurable_fst.comp measurable_fst)
   have h₃: Measurable fun p:(Fin n→ℂ) × (Fin n→ℝ)=>bh p.1 p.2:=by
     unfold bh
     fun_prop
   exact h₃.comp (h₂.prodMk h₁)
 · intro y q
   apply Integrable.of_integral_ne_zero
   unfold f
   rw [average d hd _ (hv q) (hs y)]
   exact mul_ne_zero (chars_ne _ _) (Finset.prod_ne_zero_iff.mpr fun j _=>
     moment_ne (hd j.succ) (hs y j.succ))
 · intro y q
   unfold f
   rw [average d hd _ (hv q) (hs y),hb]
 · intro y q
   have hu':∀ i,cn (d i) (fun j=>((s y j).re:ℂ)):=by
     simpa only [cn,Complex.ofReal_re] using hs y
   have he:=average d hd _ (hv q) hu'
   rw [hb,funext (hu y)] at he
   have he':(∫ x,(‖f y q x‖:ℂ) ∂law d)= bh u b* en d u:=by
     refine Eq.trans ?_ he
     apply integral_congr_ae
     filter_upwards with x
     rw [← funext (hu y),chars_norm]
   rw [integral_complex_ofReal] at he'
   exact congrArg Complex.re he'
end
end OMA.RealProduct.Chi
namespace OMA.RealProduct.QR
open Finset InnerProductSpace Matrix MeasureTheory
open scoped RealInnerProductSpace
local instance (n:ℕ):CompactSpace (O n):=orthCompact n
local instance (n:ℕ):MeasurableSpace (O n):=orthMeas n
local instance (n:ℕ):BorelSpace (O n):=orthBorel n
local instance (n:ℕ):IsProbabilityMeasure (haar n):=haarProb n
noncomputable section
variable {n:ℕ} {E: Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Chi OMA.S_arxiv_2611_22414
variable {N:ℕ}
def seed (t:ℝ) (i: Fin n):V n:=Real.sqrt t•EuclideanSpace.basisFun (Fin n) ℝ i
lemma seed_li {t:ℝ} (ht:0< t):LinearIndependent ℝ (seed (n:=n) t):=
 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.units_smul
   (fun _=>Units.mk0 (Real.sqrt t) (Real.sqrt_pos.mpr ht).ne')
lemma seed_inner {t:ℝ} (ht:0< t) (Q: O n) (i j: Fin n):
   ⟪action Q.val (seed t) i,action Q.val (seed t) j⟫= if i= j then t else 0:=by
 have he:(∑ k,Q.val j k* Q.val i k)= if i= j then 1 else 0:=by
   have h:=congrArg (fun A: Mat n=>A i j) ((mem_orthogonalGroup_iff _ _).mp Q.property)
   simpa only [mul_apply,transpose_apply,one_apply,mul_comm] using h
 have hf (k l: Fin n):⟪seed t k,seed t l⟫= if k= l then t else 0:=by
   rw [seed,seed,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
     Real.mul_self_sqrt ht.le,orthonormal_iff_ite.mp
       (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal]
   simp
 simp only [action,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,hf]
 simp [← mul_assoc,← sum_mul,he]
lemma seed_piv {t:ℝ} (ht:0< t) (Q: O n):
   piv (action Q.val (seed t))= fun _=>t:=by
 have hg: Pairwise (fun i j=>⟪action Q.val (seed t) i,action Q.val (seed t) j⟫=0):=
   fun i j h=>by dsimp only;rw [seed_inner ht,if_neg h]
 funext i
 rw [piv,gramSchmidt_of_orthogonal ℝ hg,← real_inner_self_eq_norm_sq,seed_inner ht,if_pos rfl]
lemma out_action (d: Fin (N+1)→ℕ) (v: Fin n→ V (d 0))
   (Q: O n) (x: MatrixEntry d→ℝ):
   action Q.val (out d v x)= out d (action Q.val v) x:=by
 funext i
 simp only [out,Function.comp_apply,action,map_sum,map_smul]
lemma seed_coord (d: Fin (N+1)→ℕ) (t:ℝ) (x: MatrixEntry d→ℝ)
   (i: Fin (d 0)) (j: Fin (d (Fin.last N))):
   out d (seed t) x i j= Real.sqrt t* prefixProduct x N le_rfl j i:=by
 change ∑ k,prefixProduct x N le_rfl j k* seed t i k=_
 simp [seed,EuclideanSpace.basisFun_apply,PiLp.single_apply,mul_comm]
lemma seed_size (d: Fin (N+1)→ℕ) {t:ℝ} (ht:0< t) (x: MatrixEntry d→ℝ):
   size (out d (seed t) x)= t* squaredFrobenius x:=by
 simp only [size,real_inner_self_eq_norm_sq,EuclideanSpace.real_norm_sq_eq,
   seed_coord,mul_pow,Real.sq_sqrt ht.le,squaredFrobenius,Finset.mul_sum]
 exact sum_comm
open Mellin
lemma chars_eq (z: Z n) (v: Fin n→ E):
   power z v= bh (s z) (piv v):=by
 simp only [power,Complex.exp_sum,term,bv,col_eq,real_inner_self_eq_norm_sq,bh,piv]
lemma allowed_line {m:ℕ} (hm: n≤ m) (y: Y n):cn m (s (ag y)):=by
 intro i
 have h: i.val≤ m:=le_trans i.isLt.le hm
 simp only [shape,Nat.cast_sub h,s,ag,line_re,Complex.sub_re,Complex.div_ofNat_re,
   Complex.natCast_re]
 linarith [show (n:ℝ)≤ m by exact_mod_cast hm]
def lap (d: Fin (N+1)→ℕ) (t:ℝ):=
 ∫ x,Real.exp (- t* squaredFrobenius x) ∂law d
set_option maxHeartbeats 800000 in
def lap_moment (d: Fin (N+1)→ℕ) (hd:∀ i,d 0≤ d i) (h0:0< d 0)
   {t:ℝ} (ht:0< t):
   kappa (d 0)*(lap d t:ℂ)=
     ∫ y: Y (d 0),W (ag y)*(bh (s (ag y)) (fun _=>t) *
       en d (s (ag y))):=by
 let: NeZero (d 0):=⟨h0.ne'⟩
 let v:=fun Q: O (d 0)=>action Q.val (seed t)
 have hv:∀ q,LinearIndependent ℝ (v q):=fun q=>a6 q (seed_li ht)
 have hm: Measurable v:=
   (continuous_pi fun i=>bo (w:=fun _=>seed t)
     (fun _=>continuous_const) continuous_id i).measurable
 have hs: Measurable fun y: Y (d 0)=>s (ag y):=by
   unfold s ag line
   fun_prop
 have ha:=exchange_out volume (haar (d 0)) _ (cont_W _).measurable (int_W _) d hd v hv hm
   (fun _=>t) (seed_piv ht) _ (fun y i=>allowed_line (hd i) y) hs
   (fun i=>((s (ag (0: Y (d 0))) i).re:ℂ)) (by intro y i;simp [s,ag])
 rw [← ha,lap,← integral_complex_ofReal,← integral_const_mul]
 apply integral_congr_ae
 filter_upwards [out_li d hd (seed t) (seed_li ht)] with x hx
 have he:=inversion_eq hx
 rw [seed_size d ht,← neg_mul] at he
 rw [← he]
 simp only [cg,phi,mean,chars_eq,out_action,v]
def den (n:ℕ) (ν: Fin N→ℕ):ℝ:=
 ∏ j,∏ k∈ Icc 1 n,Real.Gamma (((ν j:ℝ)+ k)/2)
def spec (ν: Fin N→ℕ) (x:ℝ) (z: Z n):ℂ:=
 (∏ i,(x:ℂ)^z i* Complex.Gamma (1/2- z i) *
   ∏ j,Complex.Gamma ((ν j:ℂ)/2+ z i))* d9 univ z
def cZ (n:ℕ) (ν: Fin N→ℕ) (x:ℝ):ℝ:=
 x^(-((n:ℝ)*(n+1)/4))/ den n ν*(∫ y: Y n,spec ν x (ag y)).re
lemma prod_den {m:ℕ} (hm: n≤ m):
   (∏ i: Fin n,Complex.Gamma (shape m i:ℂ))=
   ((∏ k∈ Icc 1 n,Real.Gamma ((((m- n:ℕ):ℝ)+ k)/2)):ℝ):=by
 rw [Complex.ofReal_prod]
 refine prod_bij (fun i _=>n- i.val) (fun i _=>mem_Icc.mpr ⟨by omega,by omega⟩)
   (fun i _ j _ h=>Fin.ext (by omega)) ?_ ?_
 · intro k hk
   rw [mem_Icc] at hk
   exact ⟨⟨n- k,by omega⟩,mem_univ _,by dsimp;omega⟩
 · intro i _
   rw [← Complex.Gamma_ofReal,shape,← Nat.cast_add,
     show m- n+(n- i.val)= m- i.val by omega]
lemma moment_form {m:ℕ} (hm: n≤ m) (z: Z n):
   dQ m (s z)=((∏ i,(2:ℂ)^s z i) *
     ∏ i,Complex.Gamma ((((m- n:ℕ):ℂ)/2)+ z i)) /
     ((∏ k∈ Icc 1 n,Real.Gamma ((((m- n:ℕ):ℝ)+ k)/2)):ℝ):=by
 unfold dQ Chi.factor
 rw [prod_div_distrib,prod_mul_distrib,prod_den hm]
 congr 2
 refine prod_congr rfl fun i _=>?_
 congr 1
 simp only [shape,s,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat,
   Nat.cast_sub hm,Nat.cast_sub (le_trans i.isLt.le hm)]
 ring
lemma chain_form (d: Fin (N+1)→ℕ) (hd:∀ i,n≤ d i) (z: Z n):
   let ν: Fin N→ℕ:=fun j=>d j.succ- n
   en d (s z)=((∏ i,(2:ℂ)^s z i)^N *
     (∏ i,∏ j,Complex.Gamma ((ν j:ℂ)/2+ z i)))/(den n ν:ℂ):=by
 dsimp only
 unfold en den
 simp_rw [moment_form (n:=n) (hd _),prod_div_distrib,prod_mul_distrib,
   prod_const,card_univ,Fintype.card_fin,Complex.ofReal_prod]
 rw [prod_comm (s:=(univ: Finset (Fin N))) (t:=(univ: Finset (Fin n)))]
lemma sum_shift (n:ℕ):(∑ i: Fin n,-(((n:ℂ)- i.val)/2))= -((n:ℂ)*(n+1)/4):=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [Fin.sum_univ_succ]
   have h (i: Fin n): -(((n.succ:ℂ)- i.succ.val)/2)= -(((n:ℂ)- i.val)/2):=by
     simp only [Fin.val_succ,Nat.cast_succ]
     ring
   simp only [h,ih]
   simp only [Fin.val_zero,Nat.cast_zero,Nat.cast_succ]
   ring
def sc_pow {t:ℝ} (ht:0< t) (z: Z n) (N:ℕ):
   let x:=(2:ℝ)^N* t
   bh (s z) (fun _=>t)*(∏ i,(2:ℂ)^s z i)^N=
     ((x^(-((n:ℝ)*(n+1)/4)):ℝ):ℂ)*∏ i,(x:ℂ)^z i:=by
 intro x
 have hx:0< x:=by unfold x;positivity
 have hc (w:ℂ):Complex.exp (w*(Real.log t:ℂ))*((2:ℂ)^w)^N=(x:ℂ)^w:=by
   have he:=Complex.natCast_cpow_natCast_mul 2 N w
   norm_num only [Nat.cast_ofNat] at he
   rw [← Complex.cpow_nat_mul,he,Complex.ofReal_log ht.le,mul_comm w,
     ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),mul_comm]
   unfold x
   rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) ht.le,
     Complex.ofReal_pow,Complex.ofReal_ofNat]
 rw [bh,← prod_pow,← prod_mul_distrib]
 simp_rw [hc]
 have h (i: Fin n):(x:ℂ)^s z i=(x:ℂ)^(-(((n:ℂ)- i.val)/2))*(x:ℂ)^z i:=by
   rw [s,sub_eq_neg_add,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
 simp_rw [h]
 rw [prod_mul_distrib]
 congr 1
 rw [Complex.ofReal_cpow hx.le]
 push_cast
 simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
   ← Complex.exp_sum,← mul_sum,sum_shift]
def spec_eq (d: Fin (N+1)→ℕ) (hd:∀ i,n≤ d i) {t:ℝ} (ht:0< t) (z: Z n):
   let ν: Fin N→ℕ:=fun j=>d j.succ- n
   let x:=(2:ℝ)^N* t
   W z*(bh (s z) (fun _=>t)* en d (s z))=
     ((x^(-((n:ℝ)*(n+1)/4))/ den n ν:ℝ):ℂ)* spec ν x z:=by
 intro ν x
 have hp:=sc_pow ht z N
 dsimp only at hp
 rw [chain_form d hd z]
 unfold W spec
 rw [Complex.ofReal_div,prod_mul_distrib,prod_mul_distrib,← mul_div_assoc,
   ← mul_assoc (bh _ _),hp]
 unfold ν x
 ring
lemma lap_raw (d: Fin (N+1)→ℕ) (hd:∀ i,d 0≤ d i) (h0:0< d 0)
   {t:ℝ} (ht:0< t):
   (kappa (d 0)).re* lap d t=
     cZ (d 0) (fun j: Fin N=>d j.succ- d 0) ((2:ℝ)^N* t):=by
 have he:=lap_moment d hd h0 ht
 simp_rw [spec_eq d hd ht,integral_const_mul] at he
 simpa [cZ] using congrArg Complex.re he
end
end OMA.RealProduct.QR
namespace OMA.RealProduct.Ends
open MeasureTheory ProbabilityTheory Matrix OMA.S_arxiv_2611_22414
open scoped Matrix NNReal
noncomputable section
private abbrev a4 (I: Type) [Fintype I]:=
 Measure.pi (fun _: I=>gaussianReal 0 1)
private def scalarLaplace (t:ℝ) (ht:0≤ t):
   (∫ x:ℝ,Real.exp (- t* x^2) ∂gaussianReal 0 1)=
     Real.sqrt (2* t+1)⁻¹:=by
 rw [integral_gaussianReal_eq_integral_smul (by norm_num:(1:ℝ≥0)≠0)]
 have hfun:(fun x:ℝ ↦ gaussianPDFReal 0 1 x•Real.exp (- t* x^2))=
     fun x ↦ (Real.sqrt (2* Real.pi))⁻¹* Real.exp (-(t+1/2)* x^2):=by
   funext x
   simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,
     ← Real.exp_add]
   congr 2
   ring
 rw [hfun,integral_const_mul,integral_gaussian,← Real.sqrt_inv,← Real.sqrt_mul (by positivity)]
 congr 1
 have ht':t+1/2≠0:=by positivity
 have ht'':2* t+1≠0:=by positivity
 field_simp [Real.pi_ne_zero,ht',ht'']
private def rotate {n:ℕ} {S: Matrix (Fin n) (Fin n) ℝ} (h: S.IsHermitian)
   (f:(Fin n→ℝ)→ℝ) (hf: Continuous f):
   (∫ x,f x ∂a4 (Fin n))=
     ∫ x,f (h.eigenvectorUnitary.val *ᵥ x) ∂a4 (Fin n):=by
 let g (x: EuclideanSpace ℝ (Fin n)):=f x
 have hg: Continuous g:=by unfold g;fun_prop
 have H:=congrArg (fun μ=>∫ x,g x ∂μ)
   ((map_pi_eq_stdGaussian (ι:=Fin n)).trans
     (stdGaussian_eq_map_pi_orthonormalBasis h.eigenvectorBasis))
 rw [integral_map (by fun_prop) hg.aestronglyMeasurable,
   integral_map (Continuous.aemeasurable (by fun_prop)) hg.aestronglyMeasurable] at H
 refine H.trans (integral_congr_ae (Filter.Eventually.of_forall fun x=>?_))
 apply congrArg f
 funext i
 simp [Matrix.mulVec,dotProduct,mul_comm]
private def vectorLaplace {m n:ℕ} (M: Matrix (Fin m) (Fin n) ℝ)
   (t:ℝ) (ht:0≤ t):
   (∫ x,Real.exp (- t*∑ i,(M *ᵥ x) i^2) ∂a4 (Fin n))=
     (Real.sqrt (1+(2* t)•(Mᵀ* M)).det)⁻¹:=by
 let S:=Mᵀ* M
 have ps: S.PosSemidef:=by simpa [S] using posSemidef_conjTranspose_mul_self M
 let h:=ps.isHermitian
 let U:=h.eigenvectorUnitary.val
 let d:=h.eigenvalues
 have hd (i):0≤ d i:=ps.eigenvalues_nonneg i
 have diag: Uᵀ* S* U= diagonal d:=by
   simpa [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,U,d,Function.comp_def] using
     h.conjStarAlgAut_star_eigenvectorUnitary
 have orth: Uᵀ* U=1:=by
   simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
     Unitary.coe_star_mul_self h.eigenvectorUnitary
 have detEq:(1+(2* t)•S).det=∏ i,(2*(t* d i)+1):=by
   have e: Uᵀ*(1+(2* t)•S)* U=
       diagonal (fun i=>2*(t* d i)+1):=by
     rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,orth,Matrix.mul_smul,
       Matrix.smul_mul,diag]
     ext i j
     by_cases hij: i= j <;> simp [hij]
     ring
   rw [← det_diagonal,← e,det_mul,det_mul,mul_right_comm,← det_mul,orth,
     det_one,one_mul]
 have quad (x: Fin n→ℝ):
     (∑ i,(M *ᵥ (U *ᵥ x)) i^2)=∑ i,d i* x i^2:=by
   calc
     _= x ⬝ᵥ ((Uᵀ* S* U) *ᵥ x):=by
       simp only [S,← mulVec_mulVec]
       rw [dotProduct_mulVec,vecMul_transpose,dotProduct_mulVec,vecMul_transpose]
       simp only [dotProduct,sq]
     _=_:=by
       rw [diag]
       simp only [dotProduct,mulVec_diagonal]
       exact Finset.sum_congr rfl fun i _=>by ring
 rw [rotate h _ (by simp only [mulVec,dotProduct];fun_prop),detEq,
   Real.sqrt_prod _ (by intro i _;have:=hd i;positivity),← Finset.prod_inv_distrib]
 have eq (x: Fin n→ℝ):
     Real.exp (- t*∑ i,(M *ᵥ (U *ᵥ x)) i^2)=
     ∏ i,Real.exp (-(t* d i)* x i^2):=by
   rw [quad,← Real.exp_sum,Finset.mul_sum]
   exact congrArg Real.exp (Finset.sum_congr rfl fun i _=>by ring)
 change (∫ x,Real.exp (- t*∑ i,(M *ᵥ (U *ᵥ x)) i^2) ∂a4 (Fin n))=_
 simp_rw [eq]
 rw [integral_fintype_prod_eq_prod (μ:=fun _=>gaussianReal 0 1)
   (fun i y=>Real.exp (-(t* d i)* y^2))]
 exact Finset.prod_congr rfl fun i _=>by
   rw [scalarLaplace _ (mul_nonneg ht (hd i)),Real.sqrt_inv]
private def rowsLaplace {m n:ℕ} (M: Matrix (Fin m) (Fin n) ℝ)
   (b:ℕ) (t:ℝ) (ht:0≤ t):
   (∫ y,Real.exp (- t*∑ l: Fin b,∑ i,
     (M *ᵥ (fun j=>y (l,j))) i^2) ∂a4 (Fin b × Fin n))=
     ((Real.sqrt (1+(2* t)•(Mᵀ* M)).det)⁻¹)^b:=by
 have hp: MeasurePreserving (MeasurableEquiv.curry (Fin b) (Fin n) ℝ).symm
     (Measure.pi (fun _: Fin b=>a4 (Fin n))) (a4 (Fin b × Fin n)):=by
   refine ⟨MeasurableEquiv.measurable _,?_⟩
   simpa only [Measure.infinitePi_eq_pi] using
     Measure.infinitePi_map_curry_symm (fun (_: Fin b) (_: Fin n)=>gaussianReal 0 1)
 rw [← hp.integral_comp']
 change (∫ y,Real.exp (- t*∑ l: Fin b,∑ i,(M *ᵥ y l) i^2)
   ∂Measure.pi (fun _: Fin b=>a4 (Fin n)))=_
 simp_rw [Finset.mul_sum,Real.exp_sum]
 rw [integral_fintype_prod_eq_pow (ι:=Fin b) (μ:=a4 (Fin n))
   (fun x=>∏ i,Real.exp (- t*(M *ᵥ x) i^2)),Fintype.card_fin]
 simp_rw [← Real.exp_sum,← Finset.mul_sum]
 rw [vectorLaplace M t ht]
private def fl {I J R: Type} [Fintype I] [Fintype J] [Fintype R]
   (e: I ⊕ J ≃ R) (f:(R→ℝ)→ℝ) (hf: Integrable f (a4 R))
   (g:(I→ℝ)→(J→ℝ)→ℝ)
   (hg:∀ v,f v= g (fun i=>v (e (.inl i))) (fun j=>v (e (.inr j)))):
   (∫ v,f v ∂a4 R)=∫ x,∫ y,g x y ∂a4 J ∂a4 I:=by
 let E:=(MeasurableEquiv.sumPiEquivProdPi (fun _: I ⊕ J=>ℝ)).symm.trans
   (MeasurableEquiv.piCongrLeft (fun _=>ℝ) e)
 have hp: MeasurePreserving E ((a4 I).prod (a4 J)) (a4 R):=
   (measurePreserving_piCongrLeft (fun _: R=>gaussianReal 0 1) e).comp
     (measurePreserving_sumPiEquivProdPi_symm (fun _: I ⊕ J=>gaussianReal 0 1))
 have he (z:(I→ℝ) × (J→ℝ)) (a: I ⊕ J):
     E z (e a)= Sum.elim z.1 z.2 a:=by
   unfold E
   rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
   cases a <;> rfl
 rw [← hp.integral_comp',integral_prod (fun z=>f (E z))
   ((hp.integrable_comp_emb E.measurableEmbedding).mpr hf)]
 apply integral_congr_ae
 filter_upwards with x
 apply integral_congr_ae
 filter_upwards with y
 rw [hg]
 simp only [he,Sum.elim_inl,Sum.elim_inr]
private def laplaceInt {N:ℕ} (D: Fin (N+1)→ℕ) (t:ℝ) (ht:0≤ t):
   Integrable (fun v=>Real.exp (- t* squaredFrobenius v)) (a4 (MatrixEntry D)):=by
 have hp (k:ℕ) (hk: k≤ N) (i: Fin (D ⟨k,Nat.lt_succ_of_le hk⟩)) (l: Fin (D 0)):
     Measurable (fun x: MatrixEntry D→ℝ=>prefixProduct x k hk i l):=by
   induction k with
   | zero=>exact measurable_const
   | succ k ih=>
     simp only [prefixProduct]
     exact Finset.measurable_sum _ (fun j _=>(measurable_pi_apply _).mul (ih _ j))
 have hm: Measurable (squaredFrobenius (d:=D)):=
   Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>
     (hp N le_rfl i j).pow_const _
 refine (integrable_const (1:ℝ)).mono'
   (Real.continuous_exp.measurable.comp (hm.const_mul (- t))).aestronglyMeasurable ?_
 filter_upwards with x
 rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
 exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by unfold squaredFrobenius;positivity)
variable {K:ℕ} (D: Fin (K+2)→ℕ)
private abbrev tailD (i: Fin (K+1)):=D i.succ
private abbrev bW (i: Fin (K+1)):=D i.castSucc
private def firstSplit:
   MatrixEntry (tailD D) ⊕ (Fin (D 0) × Fin (D 1)) ≃ MatrixEntry D where
 toFun:=Sum.elim (fun a=>⟨a.1.succ,a.2⟩) (fun p=>⟨0,p.swap⟩)
 invFun a:=Fin.cases (motive:=fun j=>
   (Fin (D j.succ) × Fin (D j.castSucc))→
     MatrixEntry (tailD D) ⊕ (Fin (D 0) × Fin (D 1)))
   (fun p=>.inr p.swap) (fun j p=>.inl ⟨j,p⟩) a.1 a.2
 left_inv a:=by
   rcases a with ⟨j,p⟩ | p <;> rfl
 right_inv a:=by
   rcases a with ⟨j,p⟩
   induction j using Fin.cases <;> rfl
private def b7:
   MatrixEntry (bW D) ⊕ (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc)) ≃
     MatrixEntry D where
 toFun:=Sum.elim (fun a=>⟨a.1.castSucc,a.2⟩) (fun p=>⟨Fin.last K,p⟩)
 invFun a:=Fin.lastCases (motive:=fun j=>
   (Fin (D j.succ) × Fin (D j.castSucc))→
     MatrixEntry (bW D) ⊕ (Fin (D (Fin.last _)) × Fin (D (Fin.last K).castSucc)))
   (fun p=>.inr p) (fun j p=>.inl ⟨j,p⟩) a.1 a.2
 left_inv a:=by
   rcases a with ⟨j,p⟩ | p <;> simp
 right_inv a:=by
   rcases a with ⟨j,p⟩
   induction j using Fin.lastCases <;> simp
private lemma dV {N:ℕ} {d: Fin (N+1)→ℕ} (x: MatrixEntry d→ℝ):
   prefixProduct x 0 (Nat.zero_le N)=(1: Matrix (Fin (d 0)) (Fin (d 0)) ℝ):=by
 refine Matrix.ext (fun (i j: Fin (d 0))=>?_)
 change (if i.val= j.val then (1:ℝ) else 0)=(1: Matrix (Fin (d 0)) (Fin (d 0)) ℝ) i j
 simp [Matrix.one_apply,Fin.ext_iff]
private abbrev mm {l m n:ℕ} (A: Matrix (Fin l) (Fin m) ℝ)
   (B: Matrix (Fin m) (Fin n) ℝ):=A* B
private def firstProduct (v: MatrixEntry D→ℝ) (k:ℕ) (hk: k≤ K):
   prefixProduct v (k+1) (Nat.succ_le_succ hk)=
     prefixProduct (d:=tailD D) (fun a=>v (firstSplit D (.inl a))) k hk* factor v 0:=by
 let x: MatrixEntry (tailD D)→ℝ:=fun a=>v (firstSplit D (.inl a))
 induction k with
 | zero=>
   change mm (factor v 0) (prefixProduct v 0 (Nat.zero_le _))=
     mm (prefixProduct x 0 (Nat.zero_le _)) (factor v 0)
   unfold mm
   erw [dV,dV,Matrix.mul_one,Matrix.one_mul]
 | succ k ih=>
   let j: Fin K:=⟨k,hk⟩
   change mm (factor v j.succ) (prefixProduct v (k+1) (Nat.le_succ_of_le hk))=
     mm (mm (factor x j) (prefixProduct x k (Nat.le_of_succ_le hk))) (factor v 0)
   unfold mm
   rw [ih (Nat.le_of_succ_le hk),Matrix.mul_assoc]
   rfl
private lemma eG (v: MatrixEntry D→ℝ) (k:ℕ) (hk: k≤ K):
   prefixProduct v k (Nat.le_succ_of_le hk)=
     prefixProduct (d:=bW D) (fun a=>v (b7 D (.inl a))) k hk:=by
 let x: MatrixEntry (bW D)→ℝ:=fun a=>v (b7 D (.inl a))
 induction k with
 | zero=>rfl
 | succ k ih=>
   let j: Fin K:=⟨k,hk⟩
   change mm (factor v j.castSucc) (prefixProduct v k (by omega))=
     mm (factor x j) (prefixProduct x k (by omega))
   rw [ih (Nat.le_of_succ_le hk)]
   rfl
private def avg (w: Fin (K+1)→ℕ) (b:ℕ) (t:ℝ):=
 ∫ v,(let A:=prefixProduct (d:=w) v K le_rfl;
       ((Real.sqrt (1+(2* t)•(A* Aᵀ)).det)⁻¹)^b) ∂a4 (MatrixEntry w)
private def lap (t:ℝ):=
 ∫ v,Real.exp (- t* squaredFrobenius v) ∂a4 (MatrixEntry D)
private def firstLap (t:ℝ) (ht:0≤ t):
   lap D t= avg (tailD D) (D 0) t:=by
 let A (x: MatrixEntry (tailD D)→ℝ):=prefixProduct x K le_rfl
 refine (fl (firstSplit D) _ (laplaceInt D t ht)
   (fun x y=>Real.exp (- t*∑ l: Fin (D 0),∑ i,
     (A x *ᵥ (fun j=>y (l,j))) i^2)) ?_).trans ?_
 · intro v
   unfold squaredFrobenius
   rw [firstProduct D v K le_rfl,Finset.sum_comm]
   rfl
 · apply integral_congr_ae
   filter_upwards with x
   refine (rowsLaplace (A x) (D 0) t ht).trans ?_
   have he:(1+(2* t)•((A x)ᵀ* A x)).det=(1+(2* t)•(A x*(A x)ᵀ)).det:=by
     rw [← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul]
   rw [he]
private def lastLap (t:ℝ) (ht:0≤ t):
   lap D t= avg (bW D) (D (Fin.last _)) t:=by
 let A (x: MatrixEntry (bW D)→ℝ):=prefixProduct x K le_rfl
 refine (fl (b7 D) _ (laplaceInt D t ht)
   (fun x y=>Real.exp (- t*∑ l: Fin (D (Fin.last _)),∑ i,
     ((A x)ᵀ *ᵥ (fun j=>y (l,j))) i^2)) ?_).trans ?_
 · intro v
   unfold squaredFrobenius
   simp only [prefixProduct,eG D v K le_rfl]
   simp only [mulVec_transpose]
   rfl
 · apply integral_congr_ae
   filter_upwards with x
   refine (rowsLaplace (A x)ᵀ (D (Fin.last _)) t ht).trans ?_
   rw [transpose_transpose]
private lemma ea {N:ℕ} {M: Type*} [CommMonoid M]
   (e: Equiv.Perm (Fin (N+1))) (m: Fin (N+1)) (h: e 0= m) (f: Fin (N+1)→ M):
   (∏ i: Fin N,f (e i.succ))=∏ i: Fin N,f (m.succAbove i):=by
 let g (i: Fin (N+1)):=if i= m then 1 else f i
 have he (i: Fin N):e i.succ≠ m:=by
   rw [← h]
   exact fun h0=>Fin.succ_ne_zero _ (e.injective h0)
 have P:=Equiv.prod_comp e g
 rw [Fin.prod_univ_succ,Fin.prod_univ_succAbove g m] at P
 simpa only [g,h,if_pos rfl,if_neg (he _),if_neg (Fin.succAbove_ne _ _),one_mul] using P
open QR
def lap_all {N:ℕ} (hN:1≤ N) (d: Fin (N+1)→ℕ)
   (hd:∀ i,0< d i) (m: Fin (N+1)) (hm:∀ i,d m≤ d i) {t:ℝ} (ht:0< t):
   (kappa (d m)).re* QR.lap d t=
     cZ (d m) (fun j: Fin N=>d (m.succAbove j)- d m) ((2:ℝ)^N* t):=by
 cases N with
 | zero=>omega
 | succ K=>
   let L (D: Fin (K+2)→ℕ):=∫ v,Real.exp (- t* squaredFrobenius (d:=D) v) ∂(Measure.pi (fun _: MatrixEntry D=>gaussianReal 0 1))
   have rotate (D: Fin (K+2)→ℕ):L D= L (D ∘ finRotate (K+2)):=by
     change lap D t= lap (D ∘ finRotate (K+2)) t
     rw [firstLap D t ht.le,lastLap _ t ht.le]
     unfold tailD bW
     have e:(fun i: Fin (K+1)=>D (finRotate (K+2) i.castSucc))= fun i=>D i.succ:=
       funext fun i=>congrArg D (finRotate_of_lt i.isLt)
     simp only [Function.comp_apply,finRotate_last,e]
   have many (k:ℕ) (D: Fin (K+2)→ℕ):L D= L (D ∘ (finRotate (K+2))^[k]):=by
     induction k generalizing D with
     | zero=>rfl
     | succ k ih=>
       rw [Function.iterate_succ']
       exact (rotate D).trans (ih (D ∘ finRotate (K+2)))
   let e:=finCycle m
   have he: e 0= m:=by simp [e]
   have cyclic: L d= L (d ∘ e):=by
     simpa only [e,finCycle_eq_finRotate_iterate] using many m.val d
   let w (i: Fin (K+1)):=d (e i.succ)
   have h0:(d ∘ e) 0= d m:=by rw [Function.comp_apply,he]
   have B:=lap_raw (d ∘ e) (fun i=>h0.le.trans (hm _)) (hd _) ht
   rw [h0] at B
   change (kappa (d m)).re* L d=_
   rw [cyclic]
   have pC (z:ℂ):
       (∏ i,Complex.Gamma (((w i- d m:ℕ):ℂ)/2+ z))=
       ∏ i,Complex.Gamma (((d (m.succAbove i)- d m:ℕ):ℂ)/2+ z):=
     ea e m he (fun k=>Complex.Gamma (((d k- d m:ℕ):ℂ)/2+ z))
   have pR:
       (∏ i,∏ v∈ Finset.Icc 1 (d m),Real.Gamma ((((w i- d m:ℕ):ℝ)+ v)/2))=
       ∏ i,∏ v∈ Finset.Icc 1 (d m),Real.Gamma ((((d (m.succAbove i)- d m:ℕ):ℝ)+ v)/2):=
     ea e m he (fun k=>∏ v∈ Finset.Icc 1 (d m),
       Real.Gamma ((((d k- d m:ℕ):ℝ)+ v)/2))
   change (kappa (d m)).re* L (d ∘ e)=
     cZ (d m) (fun i: Fin (K+1)=>w i- d m) ((2:ℝ)^(K+1)* t) at B
   unfold cZ den spec at B ⊢
   simp_rw [pC,pR] at B
   exact B
end
end OMA.RealProduct.Ends
namespace OMA.aC
open OMA.S_arxiv_2611_22414 OMA.RealProduct OMA.RealProduct.QR
open Filter MeasureTheory Set Real ProbabilityTheory
open scoped Topology BigOperators NNReal
noncomputable section
def coeff (n:ℕ):ℝ:=
 Real.Gamma (1/2)^n/((n.factorial:ℝ)* gammaSuperfactorial n) /
   (2* Real.pi)^n*(kappa n).re
def canon {N:ℕ} (n:ℕ) (ν: Fin N→ℕ) (x:ℝ):ℝ:=
 Real.Gamma (1/2)^n/((n.factorial:ℝ)* gammaSuperfactorial n) *
   x^(-((n:ℝ)*(n+1)/4))/(den n ν*(2* Real.pi)^n) *
     (∫ y: Mellin.Y n,spec ν x (Mellin.ag y)).re
lemma canon_eq {N:ℕ} (hN:1≤ N) (d: Fin (N+1)→ℕ)
   (hd:∀ i,0< d i) (m: Fin (N+1)) (hm:∀ i,d m≤ d i) {t:ℝ} (ht:0< t):
   coeff (d m)* lap d t=
     canon (d m) (fun j=>d (m.succAbove j)- d m) ((2:ℝ)^N* t):=by
 rw [coeff,mul_assoc,Ends.lap_all hN d hd m hm ht]
 unfold cZ canon
 ring
def scaled_limit (hasymp: H2) (N:ℕ) (hN:1≤ N) (d: Fin (N+1)→ℕ)
   (hd:∀ i,0< d i) (m: Fin (N+1)) (hm:∀ i,d m≤ d i)
   (e: Fin N→ℕ) (he:∑ j,e j= d m)
   (hmin:∀ e':Fin N→ℕ,(∑ j,e' j= d m)→
     occupationCost (d m) (fun j=>d (m.succAbove j)- d m) e≤
       occupationCost (d m) (fun j=>d (m.succAbove j)- d m) e')
   (L:ℕ) (hlo: levelsBelow (fun j=>d (m.succAbove j)- d m) L< d m)
   (hhi: d m≤ levelsBelow (fun j=>d (m.succAbove j)- d m) (L+1)):
   let n:=d m
   let ν: Fin N→ℕ:=fun j=>d (m.succAbove j)- n
   let C:=occupationCost n ν e
   let μ:=shellSize ν L
   let h:=n- levelsBelow ν L
   let q:=h*(μ- h)
   let a:=(C:ℝ)/2
   Tendsto (fun t:ℝ=>coeff n*(t^ a/(Real.log t)^q* lap d t))
     atTop (𝓝 (Real.Gamma (a+1)*(shellVolume μ h* realParticleConstant n C ν e))):=by
 dsimp only
 let n:=d m
 let ν: Fin N→ℕ:=fun j=>d (m.succAbove j)- n
 let C:=occupationCost n ν e
 let a:ℝ:=(C:ℝ)/2
 have hpos:0< a:=by
   have hn:0< n:=hd m
   have hmul:=Nat.mul_le_mul (show 1≤ n by omega) (show 2≤ n+1 by omega)
   have:0< C:=by dsimp [C,occupationCost];omega
   dsimp [a]
   positivity
 have bt (j: Fin N):=cutoff_occupation (ν:=ν) he hmin hlo hhi j
 have hb:=hasymp N n hN (hd m) ν e L he hlo hhi bt
 have hz:=OMA.bV.zero_gap_count_H2 (ν:=ν) (L:=L) he bt
 have hlevel:=OMA.bV.levelsBelow_succ ν L
 have hh: n- levelsBelow ν L≤ shellSize ν L:=by
   change n≤ levelsBelow ν (L+1) at hhi
   omega
 have hdet:=dm (shellSize ν L-(n- levelsBelow ν L)) (n- levelsBelow ν L)
 rw [Nat.sub_add_cancel hh] at hdet
 dsimp only at hb
 rw [hz,hdet] at hb
 let Dstar:ℝ:=(∏ j,∏ k∈ Finset.range (e j),Real.Gamma (((ν j:ℝ)+(1+ k:ℕ))/2)) *
   (∏ j,∏ k∈ Finset.range (e j),Real.Gamma (((e j:ℝ)-(k:ℝ))/2)) *
   (∏ i,∏ j∈ Finset.univ.erase i,∏ l∈(Finset.range (e j)).filter (fun l=>ν i+ e i≠ν j+ l),
     Real.Gamma (((ν i+ e i:ℕ)-(ν j+ l:ℝ))/2)) /
   (gammaSuperfactorial n*∏ j,∏ v∈ Finset.Icc 1 n,Real.Gamma (((ν j:ℝ)+ v)/2))
 have hnorm:=dT ν e he C
 change 2^(-(N:ℝ)*(C:ℝ)/2)/ Real.Gamma (a+1)* Dstar= realParticleConstant n C ν e at hnorm
 have hpow:(2:ℝ)^(-(N:ℝ)*(C:ℝ)/2)=(((2:ℝ)^N)^a)⁻¹:=by
   rw [show -(N:ℝ)*(C:ℝ)/2= -((N:ℝ)* a) by dsimp [a];ring,Real.rpow_neg (by norm_num),
     Real.rpow_natCast_mul (by norm_num)]
 rw [hpow] at hnorm
 let D:=shellVolume (shellSize ν L) (n- levelsBelow ν L)
 have hG: Real.Gamma (a+1)≠0:=(Real.Gamma_pos_of_pos (by linarith)).ne'
 have hK: D* Dstar/(((2:ℝ)^N)^a)= Real.Gamma (a+1)*(D* realParticleConstant n C ν e):=by
   rw [← hnorm];field_simp [hG]
 have hf:=fg (c:=(2:ℝ)^N) (by positivity) hb
 change Tendsto _ _ (𝓝 (D* Dstar/(((2:ℝ)^N)^a))) at hf
 rw [hK] at hf
 apply hf.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 rw [mul_left_comm (coeff _),canon_eq hN d hd m hm ht]
 rfl
def coeff_eq_one (hasymp: H2) {n:ℕ} (hn:0< n):coeff n=1:=by
 let d: Fin 2→ℕ:=fun _=>n
 let e: Fin 1→ℕ:=fun _=>n
 let ν: Fin 1→ℕ:=fun j=>d ((0: Fin 2).succAbove j)- d 0
 have hd:∀ i,0< d i:=fun _=>hn
 have hm:∀ i,d 0≤ d i:=fun _=>le_rfl
 have he:∑ j,e j= d 0:=by simp [e,d]
 have hmin:∀ e':Fin 1→ℕ,(∑ j,e' j= d 0)→
     occupationCost (d 0) ν e≤ occupationCost (d 0) ν e':=by
   intro e' he'
   have h: e= e':=by
     funext j
     rw [Fin.fin_one_eq_zero j]
     simpa [e,d] using he'.symm
   rw [h]
 have hlo: levelsBelow ν (n-1)< d 0:=by simp [levelsBelow,ν,d];omega
 have hhi: d 0≤ levelsBelow ν (n-1+1):=by simp [levelsBelow,ν,d];omega
 have h₁:=scaled_limit hasymp 1 le_rfl d hd 0 hm e he hmin (n-1) hlo hhi
 have h₂:=cN d 0 hd hm e he (n-1) hlo hhi
 let C:=occupationCost (d 0) ν e
 let D:=shellVolume (shellSize ν (n-1)) (n- levelsBelow ν (n-1))* realParticleConstant (d 0) C ν e
 have hp:0< D:=by
   rw [show D=_ from (fb d 0 hd hm e he (n-1) hlo hhi).2.2]
   exact div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
 have hg:0< Real.Gamma ((C:ℝ)/2+1):=Real.Gamma_pos_of_pos (by positivity)
 have h: coeff n*(Real.Gamma ((C:ℝ)/2+1)* D)= Real.Gamma ((C:ℝ)/2+1)* D:=
   tendsto_nhds_unique (h₂.const_mul (coeff n)) h₁
 exact mul_right_cancel₀ (mul_pos hg hp).ne' (h.trans (one_mul _).symm)
def finish: H2→ type_of% @OMA.S_arxiv_2611_22414.main:=by
 intro hasymp N hN d hd m hm e he hmin L hlo hhi
 let n:=d m
 let ν: Fin N→ℕ:=fun j=>d (m.succAbove j)- n
 let C:=occupationCost n ν e
 let a:ℝ:=(C:ℝ)/2
 let P:=Measure.pi (fun _: MatrixEntry d=>ProbabilityTheory.gaussianReal 0 1)
 have hpre (k:ℕ) (hk: k≤ N) (i: Fin (d ⟨k,Nat.lt_succ_of_le hk⟩)) (l: Fin (d 0)):
     Measurable (fun x: MatrixEntry d→ℝ=>prefixProduct x k hk i l):=by
   induction k with
   | zero=>exact measurable_const
   | succ k ih=>
     simp only [prefixProduct]
     exact Finset.measurable_sum _ (fun j _=>(measurable_pi_apply _).mul (ih _ j))
 have hmeas: Measurable (squaredFrobenius (d:=d)):=by
   unfold squaredFrobenius
   exact Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>(hpre N le_rfl i j).pow_const _
 have hnn (v: MatrixEntry d→ℝ):0≤ squaredFrobenius v:=by
   unfold squaredFrobenius
   positivity
 have hpos:0< a:=by
   have hn:0< n:=hd m
   have hmul:=Nat.mul_le_mul (show 1≤ n by omega) (show 2≤ n+1 by omega)
   have:0< C:=by dsimp [C,occupationCost];omega
   dsimp [a]
   positivity
 apply Taub.karamata P hmeas hnn hpos
 have h:=scaled_limit hasymp N hN d hd m hm e he hmin L hlo hhi
 dsimp only at h
 simp only [coeff_eq_one hasymp (hd m),one_mul] at h
 exact h
end
end OMA.aC
theorem OMA.solution: type_of% @OMA.S_arxiv_2611_22414.main:=
 OMA.aC.finish OMA.bV.H2_proof
