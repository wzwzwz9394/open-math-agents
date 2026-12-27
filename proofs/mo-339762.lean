import OMAStatements.S_mo_339762
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_mo_339762
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff TensorProduct
/-
Proof outline

A nonzero covector gives an acyclic complex by exterior multiplication,
with contracting homotopy given by a vector on which it takes value one.
We use this away from finitely many disjoint boxes. All derivatives of
bundle coefficients are taken in a single trivialization inside a box.

At the centre of each box choose a degree κ. In coordinates s about the
centre, KDat.dK uses the commuting operators εᵢ sᵢ for i < κ and
εᵢ (sᵢ + a(sᵢ) ∂ᵢ) for i ≥ κ. The bump a is positive in the interval.
The first operators have a cokernel detected at zero. For the others
ode_exists gives a solution vanishing at the centre of each line and
ode_unique gives uniqueness with that condition. KDat.normal reduces
cocycles to a single coefficient in degree κ.
LDat inserts transverse cutoffs with disjoint derivative and active
regions in each coordinate. GDat.D glues the corrections to exterior
multiplication. GDat.coh identifies cohomology with one copy of V per
centre assigned to the given degree.

It remains to produce as many centres as the sum of the Betti numbers.
The second part constructs a Morse function and filters scalar forms by
vanishing on open sublevel sets. Relative cohomology is additive in Euler
characteristic. A regular step is acyclic by a local homotopy and a
critical step reduces to a box of the given index. Thus morse_clopen gives
finite dimensions and the signed count on any clopen part of M.

cancel_zeros removes opposite signs in the same component. On each of the
two clopen parts of constant sign the unsigned count now differs from the
sum of the Betti numbers by a nonnegative even number. Creating pairs and
normalizing near the zeros yields topInput. The labels κ can be assigned
independently of these signs, as required by exists_diff.
-/
namespace KD
abbrev W (m:ℕ) (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k:ℕ):=
 (Fin m→ℝ) [⋀^Fin k]→L[ℝ] V
variable {m:ℕ} {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
noncomputable def wedge (θ:(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k):W m V (k+1):=
 alternatizeUncurryFin (θ.smulRight w)
noncomputable def contr (v:Fin m→ℝ) (w:W m V (k+1)):W m V k:=w.curryLeft v
theorem J4 (θ:(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k) (v:Fin (k+1)→Fin m→ℝ):
   wedge θ w v=∑ i,(-1:ℤ)^i.val•(θ (v i)•w (i.removeNth v)):=by
 simp [wedge,alternatizeUncurryFin_apply]
theorem J10 (v:Fin m→ℝ) (w:W m V (k+1)) (u:Fin k→Fin m→ℝ):
   contr v w u=w (Matrix.vecCons v u):=rfl
theorem J26 (θ:(Fin m→ℝ) →L[ℝ] ℝ) (v:Fin m→ℝ) (w:W m V (k+1)):
   contr v (wedge θ w)+wedge θ (contr v w)=θ v•w:=by
 ext u
 rw [ContinuousAlternatingMap.add_apply,J10,J4,J4,Fin.sum_univ_succ]
 have h:∀ i:Fin (k+1),(-1:ℤ)^(i.succ:Fin (k+2)).val•
     (θ (Matrix.vecCons v u i.succ)•w (i.succ.removeNth (Matrix.vecCons v u)))=
     - ((-1:ℤ)^i.val•(θ (u i)•(contr v w) (i.removeNth u))):=by
   intro i
   have:(i.succ.removeNth (Matrix.vecCons v u):Fin (k+1)→Fin m→ℝ)=
       Matrix.vecCons v (i.removeNth u):=by
     funext j
     refine Fin.cases ?_ (fun j=>?_) j
     · simp [Fin.removeNth]
     · simp [Fin.removeNth]
   rw [this,J10]
   simp [pow_succ]
 rw [Finset.sum_congr rfl fun i _=>h i]
 simp [Matrix.vecCons]
theorem J43 (θ:(Fin m→ℝ) →L[ℝ] ℝ) (v:Fin m→ℝ) (w:W m V 0):
   contr v (wedge θ w)=θ v•w:=by
 ext u
 rw [J10,J4]
 simp
theorem J32 (θ:(Fin m→ℝ) →L[ℝ] ℝ) (w w':W m V k):
   wedge θ (w+w')=wedge θ w+wedge θ w':=by
 ext v; simp [J4,Finset.sum_add_distrib]
theorem J6 (θ:(Fin m→ℝ) →L[ℝ] ℝ) (c:ℝ) (w:W m V k):
   wedge θ (c•w)=c•wedge θ w:=by
 ext v
 simp only [J4,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [smul_comm (θ (v i)) c,smul_comm c ((-1:ℤ)^i.val)]
theorem J53 (θ θ':(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k):
   wedge (θ+θ') w=wedge θ w+wedge θ' w:=by
 ext v; simp [J4,Finset.sum_add_distrib,add_smul]
theorem J50 (c:ℝ) (θ:(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k):
   wedge (c•θ) w=c•wedge θ w:=by
 ext v
 simp only [J4,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [_root_.smul_apply,smul_assoc,smul_comm c ((-1:ℤ)^i.val)]
set_option synthInstance.maxHeartbeats 200000 in
theorem J46 (θ:(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k):wedge θ (wedge θ w)=0:=by
 have:=ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
   (𝕜:=ℝ) (E:=Fin m→ℝ) (F:=V) (n:=k)
   (f:=θ.smulRight (θ.smulRight w)) (by intro x y; simp [smul_smul,mul_comm])
 have h2:(alternatizeUncurryFinCLM ℝ (Fin m→ℝ) V ∘L θ.smulRight (θ.smulRight w))=
     θ.smulRight (alternatizeUncurryFin (θ.smulRight w)):=by
   refine ContinuousLinearMap.ext fun x=>?_
   change alternatizeUncurryFin ((θ.smulRight (θ.smulRight w)) x)=θ x•_
   rw [←alternatizeUncurryFin_smul]; rfl
 rw [h2] at this
 exact this
theorem J51 (θ θ':(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k):
   wedge θ (wedge θ' w) =-wedge θ' (wedge θ w):=by
 have h:=J46 (θ+θ') w
 rw [J53,J53,J32,J32,J46,J46] at h
 simp only [zero_add,add_zero] at h
 exact eq_neg_of_add_eq_zero_left h
noncomputable def wedgeL:((Fin m→ℝ) →L[ℝ] ℝ) →L[ℝ] W m V k →L[ℝ] W m V (k+1):=
 LinearMap.mkContinuous₂
   { toFun:=fun θ=>{ toFun:=fun w=>wedge θ w,map_add':=J32 θ,map_smul':=J6 θ }
     map_add':=fun θ θ'=>by ext1 w; exact J53 θ θ' w
     map_smul':=fun c θ=>by ext1 w; exact J50 c θ w } (k+1) (fun θ w=>by
       refine (norm_alternatizeUncurryFin_le _).trans ?_
       rw [ContinuousLinearMap.norm_smulRight_apply,mul_assoc])
noncomputable def contrL:(Fin m→ℝ) →L[ℝ] W m V (k+1) →L[ℝ] W m V k:=
 ContinuousLinearMap.flip (curryLeftLI (𝕜:=ℝ) (E:=Fin m→ℝ) (F:=V) (n:=k)).toContinuousLinearMap
theorem J147 (v:Fin m→ℝ) (w:W m V (k+1)):contrL v w=contr v w:=rfl
end KD
namespace KD
section Alg
variable {m:ℕ} {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
theorem J135 (θ:(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k) (B:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):
   (wedge θ w).compContinuousLinearMap B=wedge (θ.comp B) (w.compContinuousLinearMap B):=by
 ext v
 rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,J4,J4]
 rfl
theorem J142 (A:V →L[ℝ] V) (θ:(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k):
   A.compContinuousAlternatingMap (wedge θ w)=wedge θ (A.compContinuousAlternatingMap w):=by
 ext v
 rw [J4]
 change A (wedge θ w v)=_
 rw [J4,_root_.map_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [map_zsmul,map_smul]
 rfl
theorem J137 (v:Fin m→ℝ) (w:W m V (k+1)) (B:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):
   (contr (B v) w).compContinuousLinearMap B=contr v (w.compContinuousLinearMap B):=by
 ext u
 change w (Matrix.vecCons (B v) (B∘u))=w (B∘Matrix.vecCons v u)
 congr 1
 funext j
 refine Fin.cases ?_ (fun j=>?_) j <;> simp
theorem J141 (A:V →L[ℝ] V) (v:Fin m→ℝ) (w:W m V (k+1)):
   A.compContinuousAlternatingMap (contr v w)=contr v (A.compContinuousAlternatingMap w):=rfl
noncomputable def evalB:W m V k →L[ℝ] ((Fin k→Fin m)→V):=
 ContinuousLinearMap.pi fun s=>
   ContinuousAlternatingMap.apply ℝ (Fin m→ℝ) V fun i=>Pi.single (s i) (1:ℝ)
theorem J117:Function.Injective (evalB:W m V k →L[ℝ] ((Fin k→Fin m)→V)):=by
 intro w w' h
 apply ContinuousAlternatingMap.toAlternatingMap_injective
 refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin m)) fun s _=>?_
 have:=congrFun h s
 simpa [evalB] using this
theorem J22 [FiniteDimensional ℝ V] {X:Type} [NormedAddCommGroup X]
   [NormedSpace ℝ X] {n:ℕ∞ω} {f:X→W m V k} {z:X}
   (h:∀ v:Fin k→Fin m→ℝ,ContDiffAt ℝ n (fun z=>f z v) z):ContDiffAt ℝ n f z:=by
 obtain ⟨g,hg⟩:=LinearMap.exists_leftInverse_of_injective
   (evalB:W m V k →L[ℝ] ((Fin k→Fin m)→V)).toLinearMap
   (LinearMap.ker_eq_bot.2 J117)
 have h1:ContDiffAt ℝ n (fun z=>evalB (f z)) z:=contDiffAt_pi.2 fun s=>h _
 have h2:f=fun z=>LinearMap.toContinuousLinearMap g (evalB (f z)):=by
   funext z
   exact (LinearMap.congr_fun hg (f z)).symm
 rw [h2]
 exact (LinearMap.toContinuousLinearMap g).contDiff.contDiffAt.comp z h1
theorem J87 [FiniteDimensional ℝ V] {X:Type} [NormedAddCommGroup X]
   [NormedSpace ℝ X] {n:ℕ∞ω} {w:X→W m V k} {A:X→V →L[ℝ] V} {z:X}
   (hw:ContDiffAt ℝ n w z) (hA:ContDiffAt ℝ n A z):
   ContDiffAt ℝ n (fun z=>(A z).compContinuousAlternatingMap (w z)) z:=by
 refine J22 fun v=>?_
 have h1:ContDiffAt ℝ n (fun z=>w z v) z:=
   hw.continuousLinearMap_comp (ContinuousAlternatingMap.apply ℝ (Fin m→ℝ) V v)
 exact hA.clm_apply h1
set_option synthInstance.maxHeartbeats 200000 in
theorem J25 [FiniteDimensional ℝ V] {X:Type} [NormedAddCommGroup X]
   [NormedSpace ℝ X] {n:ℕ∞ω} {w:X→W m V k} {B:X→(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)} {z:X}
   (hw:ContDiffAt ℝ n w z) (hB:ContDiffAt ℝ n B z):
   ContDiffAt ℝ n (fun z=>(w z).compContinuousLinearMap (B z)) z:=by
 refine J22 fun v=>?_
 have h1:ContDiffAt ℝ n (fun z=>ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
     ℝ (fun _:Fin k=>Fin m→ℝ) (fun _:Fin k=>Fin m→ℝ) V (fun _=>B z)) z:=
   (ContinuousMultilinearMap.contDiff _).contDiffAt.comp z (contDiffAt_pi.2 fun _=>hB)
 let L:W m V k →L[ℝ] ContinuousMultilinearMap ℝ (fun _:Fin k=>Fin m→ℝ) V:=
   ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
 have h2:ContDiffAt ℝ n (fun z=>L (w z)) z:=hw.continuousLinearMap_comp L
 have h3:=h1.clm_apply h2
 exact h3.continuousLinearMap_comp (ContinuousMultilinearMap.apply ℝ (fun _:Fin k=>Fin m→ℝ) V v)
theorem J63 [FiniteDimensional ℝ V] {X:Type} [NormedAddCommGroup X]
   [NormedSpace ℝ X] {n:ℕ∞ω} {w:X→W m V k} {θ:X→(Fin m→ℝ) →L[ℝ] ℝ} {z:X}
   (hθ:ContDiffAt ℝ n θ z) (hw:ContDiffAt ℝ n w z):
   ContDiffAt ℝ n (fun z=>wedge (θ z) (w z)) z:=by
 refine J22 fun v=>?_
 have h:(fun z=>wedge (θ z) (w z) v)=fun z=>∑ i:Fin (k+1),
     ((-1:ℝ)^i.val)•(θ z (v i)•w z (i.removeNth v)):=by
   funext z
   rw [J4]
   refine Finset.sum_congr rfl fun i _=>?_
   rcases neg_one_pow_eq_or ℤ i.val with h | h <;> rcases neg_one_pow_eq_or ℝ i.val with h' | h' <;>
     rw [h,h'] <;> first | simp | skip
   · exact absurd h (by
       rcases Nat.even_or_odd i.val with e | e
       · rw [e.neg_one_pow] at h'; norm_num at h'
       · rw [e.neg_one_pow]; norm_num)
   · exact absurd h (by
       rcases Nat.even_or_odd i.val with e | e
       · rw [e.neg_one_pow]; norm_num
       · rw [e.neg_one_pow] at h'; norm_num at h')
 rw [h]
 refine ContDiffAt.sum fun i _=>ContDiffAt.const_smul _ ?_
 have h1:ContDiffAt ℝ n (fun z=>θ z (v i)) z:=hθ.clm_apply contDiffAt_const
 have h2:ContDiffAt ℝ n (fun z=>w z (i.removeNth v)) z:=
   hw.continuousLinearMap_comp (ContinuousAlternatingMap.apply ℝ (Fin m→ℝ) V (i.removeNth v))
 exact h1.smul h2
theorem J151 (v:Fin m→ℝ) (w:W m V (k+1)) (u:Fin k→Fin m→ℝ):
   contr v w u=∑ i,v i•w (Matrix.vecCons (fun j=>if i=j then 1 else 0) u):=
 LinearMap.pi_apply_eq_sum_univ (⟨⟨fun v=>contr v w u,fun a b=>by
     change (w.curryLeft (a+b)) u=(w.curryLeft a) u+(w.curryLeft b) u
     rw [_root_.map_add]; rfl⟩,fun c a=>by
     change (w.curryLeft (c•a)) u=c•(w.curryLeft a) u
     rw [_root_.map_smul]; rfl⟩:(Fin m→ℝ) →ₗ[ℝ] V) v
theorem J59 [FiniteDimensional ℝ V] {X:Type} [NormedAddCommGroup X]
   [NormedSpace ℝ X] {n:ℕ∞ω} {w:X→W m V (k+1)} {v:X→Fin m→ℝ} {z:X}
   (hv:ContDiffAt ℝ n v z) (hw:ContDiffAt ℝ n w z):
   ContDiffAt ℝ n (fun z=>contr (v z) (w z)) z:=by
 refine J22 fun u=>?_
 simp only [J151]
 refine ContDiffAt.sum fun i _=>ContDiffAt.smul (contDiffAt_pi.1 hv i) ?_
 exact hw.continuousLinearMap_comp (ContinuousAlternatingMap.apply ℝ (Fin m→ℝ) V _)
end Alg
section Geom
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
noncomputable def dS (p:M) (z:Fin m→ℝ):(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=
 mfderiv 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) (chartAt (Fin m→ℝ) p).symm z
noncomputable def dE (p:M) (y:M):(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=
 mfderiv 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) (chartAt (Fin m→ℝ) p) y
noncomputable def trans (p q:M) (z:Fin m→ℝ):Fin m→ℝ:=
 chartAt (Fin m→ℝ) q ((chartAt (Fin m→ℝ) p).symm z)
section
variable [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem dE_dS (p:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target):
   (dE p ((chartAt (Fin m→ℝ) p).symm z)).comp (dS p z)=ContinuousLinearMap.id ℝ (Fin m→ℝ):=
 (mdifferentiable_chart (I:=𝓘(ℝ,Fin m→ℝ)) p).comp_symm_deriv hz
theorem dS_dE (p:M) {y:M} (hy:y∈(chartAt (Fin m→ℝ) p).source):
   (dS p (chartAt (Fin m→ℝ) p y)).comp (dE p y)=ContinuousLinearMap.id ℝ (Fin m→ℝ):=
 (mdifferentiable_chart (I:=𝓘(ℝ,Fin m→ℝ)) p).symm_comp_deriv hy
theorem J100 (p:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (v:Fin m→ℝ):dE p ((chartAt (Fin m→ℝ) p).symm z) (dS p z v)=v:=
 DFunLike.congr_fun (dE_dS p hz) v
theorem J33 (p:M) {y:M} (hy:y∈(chartAt (Fin m→ℝ) p).source) (v:Fin m→ℝ):
   dS p (chartAt (Fin m→ℝ) p y) (dE p y v)=v:=
 DFunLike.congr_fun (dS_dE p hy) v
theorem J16 (p:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (v:Fin m→ℝ):dS p z (dE p ((chartAt (Fin m→ℝ) p).symm z) v)=v:=by
 have:=J33 p ((chartAt (Fin m→ℝ) p).map_target hz) v
 rwa [(chartAt (Fin m→ℝ) p).right_inv hz] at this
theorem J37 (p q:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source):
   fderiv ℝ (trans p q) z=(dE q ((chartAt (Fin m→ℝ) p).symm z)).comp (dS p z):=by
 rw [←mfderiv_eq_fderiv]
 exact mfderiv_comp z
   ((mdifferentiable_chart (I:=𝓘(ℝ,Fin m→ℝ)) q).mdifferentiableAt hq)
   ((mdifferentiable_chart (I:=𝓘(ℝ,Fin m→ℝ)) p).mdifferentiableAt_symm hz)
theorem J90 (p q:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source):
   dS p z=(dS q (trans p q z)).comp (fderiv ℝ (trans p q) z):=by
 rw [J37 p q hz hq]
 ext1 v
 exact (J33 q hq _).symm
theorem J3 (p q:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source):
   ContDiffAt ℝ ∞ (trans p q) z:=by
 have a:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) ∞ (chartAt (Fin m→ℝ) p).symm z:=
   (contMDiffOn_chart_symm (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=p)).contMDiffAt
     ((chartAt (Fin m→ℝ) p).open_target.mem_nhds hz)
 have b:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) ∞ (chartAt (Fin m→ℝ) q)
     ((chartAt (Fin m→ℝ) p).symm z):=
   (contMDiffOn_chart (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=q)).contMDiffAt
     ((chartAt (Fin m→ℝ) q).open_source.mem_nhds hq)
 exact contMDiffAt_iff_contDiffAt.1 (b.comp z a)
theorem J0 (p q:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source):
   ContDiffAt ℝ ∞ (fderiv ℝ (trans p q)) z:=
 (J3 p q hz hq).fderiv_right (by simp)
omit [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem J24 (p q:M) {z:Fin m→ℝ}
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source):
   (chartAt (Fin m→ℝ) q).symm (trans p q z)=(chartAt (Fin m→ℝ) p).symm z:=
 (chartAt (Fin m→ℝ) q).left_inv hq
end
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 {k:ℕ}
variable (m V E) in
def dom (p:M):Set M:=
 {x | x∈(chartAt (Fin m→ℝ) p).source∧x∈(trivializationAt V E p).baseSet}
variable (m V E) in
def ldom (p:M):Set (Fin m→ℝ):=
 {z | z∈(chartAt (Fin m→ℝ) p).target∧
   (chartAt (Fin m→ℝ) p).symm z∈(trivializationAt V E p).baseSet}
theorem J161 (p:M):IsOpen (dom m V E p):=
 (chartAt (Fin m→ℝ) p).open_source.inter (trivializationAt V E p).open_baseSet
theorem J74 (p:M):IsOpen (ldom m V E p):=
 (chartAt (Fin m→ℝ) p).isOpen_inter_preimage_symm (trivializationAt V E p).open_baseSet
theorem J44 (p:M):p∈dom m V E p:=
 ⟨mem_chart_source _ p,FiberBundle.mem_baseSet_trivializationAt' p⟩
theorem J36 {p:M} {z:Fin m→ℝ} (hz:z∈ldom m V E p):
   (chartAt (Fin m→ℝ) p).symm z∈dom m V E p:=
 ⟨(chartAt (Fin m→ℝ) p).map_target hz.1,hz.2⟩
theorem J52 {p x:M} (hx:x∈dom m V E p):
   chartAt (Fin m→ℝ) p x∈ldom m V E p:=by
 refine ⟨(chartAt (Fin m→ℝ) p).map_source hx.1,?_⟩
 rw [(chartAt (Fin m→ℝ) p).left_inv hx.1]
 exact hx.2
variable (V) in
noncomputable def rep (p:M) (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x)
   (y:M):W m V k:=
 ((trivializationAt V E p).continuousLinearMapAt ℝ y).compContinuousAlternatingMap (η y)
theorem J91 (p:M) (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x)
   (y:M) (v:Fin k→Fin m→ℝ):
   rep V p η y v=(trivializationAt V E p).continuousLinearMapAt ℝ y (η y v):=rfl
theorem J17 (p:M)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x) (z:Fin m→ℝ):
   localEForm V p η z=
     (rep V p η ((chartAt (Fin m→ℝ) p).symm z)).compContinuousLinearMap (dS p z):=rfl
theorem J109 (p q:M) {y:M} (hp:y∈(trivializationAt V E p).baseSet)
   (hq:y∈(trivializationAt V E q).baseSet) (u:E y):
   (trivializationAt V E p).continuousLinearMapAt ℝ y u=
     (trivializationAt V E q).coordChangeL ℝ (trivializationAt V E p) y
       ((trivializationAt V E q).continuousLinearMapAt ℝ y u):=by
 rw [Trivialization.coordChangeL_apply _ _ ⟨hq,hp⟩,←Trivialization.symmL_apply (R:=ℝ) _ hq,
   Trivialization.symmL_continuousLinearMapAt _ hq,
   Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
theorem J160 (p q:M) {y:M} (hp:y∈(trivializationAt V E p).baseSet)
   (hq:y∈(trivializationAt V E q).baseSet)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x):
   rep V p η y=((trivializationAt V E q).coordChangeL ℝ (trivializationAt V E p) y:
     V →L[ℝ] V).compContinuousAlternatingMap (rep V q η y):=by
 ext v
 exact J109 p q hp hq _
theorem J95 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] (p q:M) {z:Fin m→ℝ}
   (hz:z∈ldom m V E p) (hq:(chartAt (Fin m→ℝ) p).symm z∈dom m V E q)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x):
   localEForm V p η z=((trivializationAt V E q).coordChangeL ℝ (trivializationAt V E p)
     ((chartAt (Fin m→ℝ) p).symm z):V →L[ℝ] V).compContinuousAlternatingMap
       ((localEForm V q η (trans p q z)).compContinuousLinearMap (fderiv ℝ (trans p q) z)):=by
 rw [J17,J17,J24 p q hq.1,J90 p q hz.1 hq.1,
   J160 p q hz.2 hq.2]
 rfl
end Geom
section Forms
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 {k:ℕ}
theorem J80 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] (p q:M) {z:Fin m→ℝ}
   (hz:z∈ldom m V E p) (hq:(chartAt (Fin m→ℝ) p).symm z∈dom m V E q)
   {η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x}
   (h:ContDiffAt ℝ ∞ (localEForm V q η) (trans p q z)):
   ContDiffAt ℝ ∞ (localEForm V p η) z:=by
 have a:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) ∞ (chartAt (Fin m→ℝ) p).symm z:=
   (contMDiffOn_chart_symm (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=p)).contMDiffAt
     ((chartAt (Fin m→ℝ) p).open_target.mem_nhds hz.1)
 have hg:ContDiffAt ℝ ∞ (fun z=>((trivializationAt V E q).coordChangeL ℝ
     (trivializationAt V E p) ((chartAt (Fin m→ℝ) p).symm z):V →L[ℝ] V)) z:=
   contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.coordChangeL a hq.2 hz.2)
 have h1:=J25 (h.comp z (J3 p q hz.1 hq.1))
   (J0 p q hz.1 hq.1)
 refine (J87 h1 hg).congr_of_eventuallyEq ?_
 filter_upwards [(J74 p).mem_nhds hz,
   ((chartAt (Fin m→ℝ) p).isOpen_inter_preimage_symm (J161 (V:=V) (E:=E) q)).mem_nhds
     ⟨hz.1,hq⟩] with z' h1 h2
 exact J95 p q h1 h2.2 η
theorem J85 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)]
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x) {p q x:M}
   (hp:x∈dom m V E p) (hq:x∈dom m V E q):
   ContDiffAt ℝ ∞ (localEForm V q η) (chartAt (Fin m→ℝ) q x) ↔
     ContDiffAt ℝ ∞ (localEForm V p η) (chartAt (Fin m→ℝ) p x):=by
 have key:∀ {p q:M},x∈dom m V E p→x∈dom m V E q→
     ContDiffAt ℝ ∞ (localEForm V q η) (chartAt (Fin m→ℝ) q x)→
     ContDiffAt ℝ ∞ (localEForm V p η) (chartAt (Fin m→ℝ) p x):=by
   intro p q hp hq h
   have hl:=(chartAt (Fin m→ℝ) p).left_inv hp.1
   refine J80 p q (J52 hp) (by rw [hl]; exact hq) ?_
   rw [trans,hl]
   exact h
 exact ⟨key hp hq,key hq hp⟩
theorem J146 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)]
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x) {p x:M}
   (hp:x∈dom m V E p):
   ContDiffAt ℝ ∞ (localEForm V x η) (chartAt (Fin m→ℝ) x x) ↔
     ContDiffAt ℝ ∞ (localEForm V p η) (chartAt (Fin m→ℝ) p x):=
 J85 η hp (J44 x)
theorem form_ext [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
   {η η':∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x} {p x:M}
   (hp:x∈dom m V E p)
   (h:localEForm V p η (chartAt (Fin m→ℝ) p x)=localEForm V p η' (chartAt (Fin m→ℝ) p x)):
   η x=η' x:=by
 rw [J17,J17,(chartAt (Fin m→ℝ) p).left_inv hp.1] at h
 refine ContinuousAlternatingMap.ext fun v=>?_
 have h1:=DFunLike.congr_fun h (fun i=>dE p x (v i))
 have h2:(dS p (chartAt (Fin m→ℝ) p x))∘(fun i=>dE p x (v i))=v:=
   funext fun i=>J33 p hp.1 (v i)
 rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
   ContinuousAlternatingMap.compContinuousLinearMap_apply,h2] at h1
 have h3:(trivializationAt V E p).symmL ℝ x ((trivializationAt V E p).continuousLinearMapAt ℝ x
     (η x v))=(trivializationAt V E p).symmL ℝ x ((trivializationAt V E p).continuousLinearMapAt ℝ x
     (η' x v)):=congrArg ((trivializationAt V E p).symmL ℝ x) h1
 rwa [ Trivialization.symmL_continuousLinearMapAt _ hp.2,
   Trivialization.symmL_continuousLinearMapAt _ hp.2] at h3
variable [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
theorem J67 {η η':EValuedForm m M V E k} (h:∀ x,η.toFun x=η'.toFun x):η=η':=by
 cases η; cases η'; congr; exact funext h
theorem J48 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] (η:EValuedForm m M V E k) (p:M)
   {z:Fin m→ℝ} (hz:z∈ldom m V E p):ContDiffAt ℝ ∞ (localEForm V p η.toFun) z:=
 J80 p ((chartAt (Fin m→ℝ) p).symm z) hz (J44 _) (η.smooth _)
open Classical in
noncomputable def ofLocal (p:M) (G:(Fin m→ℝ)→W m V k) (y:M):
   (TangentSpace 𝓘(ℝ,Fin m→ℝ) y) [⋀^Fin k]→L[ℝ] E y:=
 if y∈dom m V E p then
   ((trivializationAt V E p).symmL ℝ y).compContinuousAlternatingMap
     ((G (chartAt (Fin m→ℝ) p y)).compContinuousLinearMap (dE p y))
 else 0
omit [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)] in
theorem J83 (p:M) (G:(Fin m→ℝ)→W m V k) {y:M} (hy:y∈dom m V E p)
   (v:Fin k→Fin m→ℝ):(ofLocal p G y:(TangentSpace 𝓘(ℝ,Fin m→ℝ) y) [⋀^Fin k]→L[ℝ] E y) v=
     (trivializationAt V E p).symmL ℝ y (G (chartAt (Fin m→ℝ) p y) (fun i=>dE p y (v i))):=by
 rw [ofLocal,if_pos hy]
 rfl
omit [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)] in
theorem J54 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] (p:M) (G:(Fin m→ℝ)→W m V k)
   {z:Fin m→ℝ} (hz:z∈ldom m V E p):
   localEForm V p (ofLocal (E:=E) p G) z=G z:=by
 ext v
 have h1:localEForm V p (ofLocal (E:=E) p G) z v=
     (trivializationAt V E p).continuousLinearMapAt ℝ ((chartAt (Fin m→ℝ) p).symm z)
       (ofLocal (E:=E) p G ((chartAt (Fin m→ℝ) p).symm z) (fun i=>dS p z (v i))):=rfl
 rw [h1,J83 p G (J36 hz),
   Trivialization.continuousLinearMapAt_symmL _ hz.2,(chartAt (Fin m→ℝ) p).right_inv hz.1]
 congr 1
 exact funext fun i=>J100 p hz.1 (v i)
omit [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)] in
theorem J66 (p:M) (G:(Fin m→ℝ)→W m V k) {y:M}
   (h:y∈dom m V E p→G (chartAt (Fin m→ℝ) p y)=0):ofLocal (E:=E) p G y=0:=by
 by_cases hy:y∈dom m V E p
 · refine ContinuousAlternatingMap.ext fun v=>?_
   refine (J83 p G hy v).trans ?_
   rw [h hy]
   exact map_zero ((trivializationAt V E p).symmL ℝ y)
 · rw [ofLocal,if_neg hy]
omit [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)] in
theorem J126 [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] (p:M) {G:(Fin m→ℝ)→W m V k}
   (hG:ContDiff ℝ ∞ G) {K:Set (Fin m→ℝ)} (hK:IsCompact K)
   (hKs:K⊆ldom m V E p) (h0:∀ z,z∉K→G z=0) (x:M):
   ContDiffAt ℝ ∞ (localEForm V x (ofLocal (E:=E) p G)) (chartAt (Fin m→ℝ) x x):=by
 by_cases hx:x∈dom m V E p
 · refine (J146 _ hx).2 (hG.contDiffAt.congr_of_eventuallyEq ?_)
   filter_upwards [(J74 p).mem_nhds (J52 hx)] with z hz
   exact J54 p G hz
 · have hS:IsCompact ((chartAt (Fin m→ℝ) p).symm '' K):=
     hK.image_of_continuousOn ((chartAt (Fin m→ℝ) p).continuousOn_symm.mono fun z hz=>(hKs hz).1)
   have hxS:x∉(chartAt (Fin m→ℝ) p).symm '' K:=by
     rintro ⟨z,hz,rfl⟩
     exact hx (J36 (hKs hz))
   have hc:ContinuousAt (chartAt (Fin m→ℝ) x).symm (chartAt (Fin m→ℝ) x x):=
     (chartAt (Fin m→ℝ) x).continuousAt_symm (mem_chart_target _ x)
   have hn:((chartAt (Fin m→ℝ) p).symm '' K)ᶜ∈
       nhds ((chartAt (Fin m→ℝ) x).symm (chartAt (Fin m→ℝ) x x)):=by
     rw [(chartAt (Fin m→ℝ) x).left_inv (mem_chart_source _ x)]
     exact hS.isClosed.isOpen_compl.mem_nhds hxS
   refine (contDiffAt_const (c:=(0:W m V k))).congr_of_eventuallyEq ?_
   filter_upwards [hc.preimage_mem_nhds hn] with z hz
   have h1:ofLocal (E:=E) p G ((chartAt (Fin m→ℝ) x).symm z)=0:=by
     refine J66 p G fun hy=>h0 _ fun hk=>hz ⟨_,hk,?_⟩
     exact (chartAt (Fin m→ℝ) p).left_inv hy.1
   ext v
   refine (congrArg (fun w:(TangentSpace 𝓘(ℝ,Fin m→ℝ) ((chartAt (Fin m→ℝ) x).symm z))
     [⋀^Fin k]→L[ℝ] E ((chartAt (Fin m→ℝ) x).symm z)=>
       (trivializationAt V E x).continuousLinearMapAt ℝ _ (w (fun i=>dS x z (v i)))) h1).trans ?_
   exact map_zero ((trivializationAt V E x).continuousLinearMapAt ℝ _)
noncomputable def ofLocalForm [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] (p:M) (G:(Fin m→ℝ)→W m V k)
   (hG:ContDiff ℝ ∞ G) {K:Set (Fin m→ℝ)} (hK:IsCompact K)
   (hKs:K⊆ldom m V E p) (h0:∀ z,z∉K→G z=0):EValuedForm m M V E k:=
 ⟨ofLocal p G,J126 p hG hK hKs h0⟩
end Forms
section WedgeContr
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
noncomputable def oneAt (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ) (y:M):
   (Fin m→ℝ) →L[ℝ] ℝ:=θ y
noncomputable def vecAt (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x) (y:M):Fin m→ℝ:=Y y
noncomputable def localOne (p:M) (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (z:Fin m→ℝ):(Fin m→ℝ) →L[ℝ] ℝ:=
 (oneAt θ ((chartAt (Fin m→ℝ) p).symm z)).comp (dS p z)
noncomputable def localVec (p:M) (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x)
   (z:Fin m→ℝ):Fin m→ℝ:=
 dE p ((chartAt (Fin m→ℝ) p).symm z) (vecAt Y ((chartAt (Fin m→ℝ) p).symm z))
def SmoothOne (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ):Prop:=
 ∀ x₀:M,ContDiffAt ℝ ∞ (localOne x₀ θ) (chartAt (Fin m→ℝ) x₀ x₀)
def SmoothVec (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x):Prop:=
 ∀ x₀:M,ContDiffAt ℝ ∞ (localVec x₀ Y) (chartAt (Fin m→ℝ) x₀ x₀)
theorem J45 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] (p q:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source)
   (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ):
   localOne p θ z=(localOne q θ (trans p q z)).comp (fderiv ℝ (trans p q) z):=by
 rw [localOne,localOne,J24 p q hq,J90 p q hz hq]
 rfl
theorem SmoothOne.contDiffAt [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
   {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (h:SmoothOne θ) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):ContDiffAt ℝ ∞ (localOne p θ) z:=by
 have hq:=mem_chart_source (Fin m→ℝ) ((chartAt (Fin m→ℝ) p).symm z)
 have h1:ContDiffAt ℝ ∞ (localOne ((chartAt (Fin m→ℝ) p).symm z) θ)
   (trans p ((chartAt (Fin m→ℝ) p).symm z) z):=h _
 refine ((h1.comp z (J3 p _ hz hq)).clm_comp
   (J0 p _ hz hq)).congr_of_eventuallyEq ?_
 filter_upwards [((chartAt (Fin m→ℝ) p).isOpen_inter_preimage_symm
   (chartAt (Fin m→ℝ) ((chartAt (Fin m→ℝ) p).symm z)).open_source).mem_nhds ⟨hz,hq⟩] with z' hz'
 exact J45 p _ hz'.1 hz'.2 θ
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 {k:ℕ}
noncomputable def wedgePt (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x) (y:M):
   (TangentSpace 𝓘(ℝ,Fin m→ℝ) y) [⋀^Fin (k+1)]→L[ℝ] E y:=
 ((trivializationAt V E y).symmL ℝ y).compContinuousAlternatingMap
   (wedge (oneAt θ y) (rep V y η y))
noncomputable def contrPt (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin (k+1)]→L[ℝ] E x) (y:M):
   (TangentSpace 𝓘(ℝ,Fin m→ℝ) y) [⋀^Fin k]→L[ℝ] E y:=
 ((trivializationAt V E y).symmL ℝ y).compContinuousAlternatingMap
   (contr (vecAt Y y) (rep V y η y))
theorem rep_self (p y:M) (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x):
   (((trivializationAt V E p).continuousLinearMapAt ℝ y).comp
     ((trivializationAt V E y).symmL ℝ y)).compContinuousAlternatingMap (rep V y η y)=
     rep V p η y:=by
 ext v
 exact congrArg ((trivializationAt V E p).continuousLinearMapAt ℝ y)
   (Trivialization.symmL_continuousLinearMapAt _ (FiberBundle.mem_baseSet_trivializationAt' y) _)
theorem J27 (p y:M) (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x):
   rep V p (wedgePt (V:=V) θ η) y=wedge (oneAt θ y) (rep V p η y):=by
 rw [←rep_self p y η,←J142]
 rfl
theorem J29 (p y:M) (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin (k+1)]→L[ℝ] E x):
   rep V p (contrPt (V:=V) Y η) y=contr (vecAt Y y) (rep V p η y):=by
 rw [←rep_self p y η,←J141]
 rfl
theorem J55 (p:M) (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x) (z:Fin m→ℝ):
   localEForm V p (wedgePt (V:=V) θ η) z=wedge (localOne p θ z) (localEForm V p η z):=by
 rw [J17,J27,J135]
 rfl
theorem J88 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] (p:M)
   (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x)
   (η:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin (k+1)]→L[ℝ] E x) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   localEForm V p (contrPt (V:=V) Y η) z=contr (localVec p Y z) (localEForm V p η z):=by
 have h:vecAt Y ((chartAt (Fin m→ℝ) p).symm z)=dS p z (localVec p Y z):=
   (J16 p hz _).symm
 rw [J17,J29,h,J137]
 rfl
variable [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
theorem rep_add (p y:M) (η η':EValuedForm m M V E k):
   rep V p (η+η').toFun y=rep V p η.toFun y+rep V p η'.toFun y:=by
 ext v
 exact map_add ((trivializationAt V E p).continuousLinearMapAt ℝ y) _ _
theorem rep_smul (p y:M) (c:ℝ) (η:EValuedForm m M V E k):
   rep V p (c•η).toFun y=c•rep V p η.toFun y:=by
 ext v
 exact map_smul ((trivializationAt V E p).continuousLinearMapAt ℝ y) c _
theorem J23 {η η':EValuedForm m M V E k}
   (h:∀ y,rep V y η.toFun y=rep V y η'.toFun y):η=η':=by
 refine J67 fun y=>ContinuousAlternatingMap.ext fun v=>?_
 have h1:(trivializationAt V E y).symmL ℝ y ((trivializationAt V E y).continuousLinearMapAt ℝ y
     (η.toFun y v))=(trivializationAt V E y).symmL ℝ y
     ((trivializationAt V E y).continuousLinearMapAt ℝ y (η'.toFun y v)):=
   congrArg ((trivializationAt V E y).symmL ℝ y) (DFunLike.congr_fun (h y) v)
 rwa [
   Trivialization.symmL_continuousLinearMapAt _ (FiberBundle.mem_baseSet_trivializationAt' y),
   Trivialization.symmL_continuousLinearMapAt _ (FiberBundle.mem_baseSet_trivializationAt' y)] at h1
noncomputable def wedgeForm [FiniteDimensional ℝ V] (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (hθ:SmoothOne θ):EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k+1) where
 toFun η:=⟨wedgePt (V:=V) θ η.toFun,fun x₀=>by
   rw [funext (J55 x₀ θ η.toFun)]
   exact J63 (hθ x₀) (η.smooth x₀)⟩
 map_add' η η':=J23 fun y=>by
   rw [rep_add,J27,J27,J27,rep_add,J32]
 map_smul' c η:=J23 fun y=>by
   rw [RingHom.id_apply,rep_smul,J27,J27,rep_smul,J6]
theorem J79 [FiniteDimensional ℝ V] (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (hθ:SmoothOne θ) (η:EValuedForm m M V E k) (p:M) (z:Fin m→ℝ):
   localEForm V p (wedgeForm θ hθ η).toFun z=
     wedge (localOne p θ z) (localEForm V p η.toFun z):=
 J55 p θ η.toFun z
noncomputable def contrForm [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x)
   (hY:SmoothVec Y):EValuedForm m M V E (k+1) →ₗ[ℝ] EValuedForm m M V E k where
 toFun η:=⟨contrPt (V:=V) Y η.toFun,fun x₀=>by
   refine (J59 (hY x₀) (η.smooth x₀)).congr_of_eventuallyEq ?_
   filter_upwards [(chartAt (Fin m→ℝ) x₀).open_target.mem_nhds (mem_chart_target _ x₀)] with z hz
   exact J88 x₀ Y η.toFun hz⟩
 map_add' η η':=J23 fun y=>by
   rw [rep_add,J29,J29,J29,rep_add]
   exact map_add (contrL (vecAt Y y)) _ _
 map_smul' c η:=J23 fun y=>by
   rw [RingHom.id_apply,rep_smul,J29,J29,rep_smul]
   exact map_smul (contrL (vecAt Y y)) c _
end WedgeContr
section Extra
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
theorem J118 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] (p q:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source)
   (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x):
   localVec p Y z=fderiv ℝ (trans q p) (trans p q z) (localVec q Y (trans p q z)):=by
 have hs:=J24 p q hq
 have ht:trans p q z∈(chartAt (Fin m→ℝ) q).target:=(chartAt (Fin m→ℝ) q).map_source hq
 rw [J37 q p ht
   (by rw [hs]; exact (chartAt (Fin m→ℝ) p).map_target hz),localVec,localVec,hs]
 exact congrArg (dE p ((chartAt (Fin m→ℝ) p).symm z)) (J33 q hq _).symm
theorem SmoothVec.contDiffAt [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
   {Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x} (h:SmoothVec Y) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):ContDiffAt ℝ ∞ (localVec p Y) z:=by
 have hq:=mem_chart_source (Fin m→ℝ) ((chartAt (Fin m→ℝ) p).symm z)
 have h1:ContDiffAt ℝ ∞ (localVec ((chartAt (Fin m→ℝ) p).symm z) Y)
   (trans p ((chartAt (Fin m→ℝ) p).symm z) z):=h _
 have ht:=J3 p _ hz hq
 have h2:ContDiffAt ℝ ∞ (fderiv ℝ (trans ((chartAt (Fin m→ℝ) p).symm z) p))
     (trans p ((chartAt (Fin m→ℝ) p).symm z) z):=
   J0 _ p ((chartAt (Fin m→ℝ) _).map_source hq)
     (by rw [J24 p _ hq]; exact (chartAt (Fin m→ℝ) p).map_target hz)
 refine ((h2.comp z ht).clm_apply (h1.comp z ht)).congr_of_eventuallyEq ?_
 filter_upwards [((chartAt (Fin m→ℝ) p).isOpen_inter_preimage_symm
   (chartAt (Fin m→ℝ) ((chartAt (Fin m→ℝ) p).symm z)).open_source).mem_nhds ⟨hz,hq⟩] with z' hz'
 exact J118 p _ hz'.1 hz'.2 Y
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)] [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 {k:ℕ}
theorem J101 (p y:M) (f:SmoothFun m M) (η:EValuedForm m M V E k):
   rep V p (smulFun f η).toFun y=f.1 y•rep V p η.toFun y:=by
 ext v
 exact map_smul ((trivializationAt V E p).continuousLinearMapAt ℝ y) (f.1 y) _
theorem J12 (p:M) (f:SmoothFun m M) (η:EValuedForm m M V E k)
   (z:Fin m→ℝ):localEForm V p (smulFun f η).toFun z=
     f.1 ((chartAt (Fin m→ℝ) p).symm z)•localEForm V p η.toFun z:=by
 ext v
 exact map_smul ((trivializationAt V E p).continuousLinearMapAt ℝ _) (f.1 _) _
theorem J15 [FiniteDimensional ℝ V] (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (hθ:SmoothOne θ) (η:EValuedForm m M V E k) (p y:M):
   rep V p (wedgeForm θ hθ η).toFun y=wedge (oneAt θ y) (rep V p η.toFun y):=
 J27 p y θ η.toFun
theorem J140 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x) (hY:SmoothVec Y)
   (η:EValuedForm m M V E (k+1)) (p y:M):
   rep V p (contrForm Y hY η).toFun y=contr (vecAt Y y) (rep V p η.toFun y):=
 J29 p y Y η.toFun
theorem J41 [FiniteDimensional ℝ V]
   (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ) (hθ:SmoothOne θ) (f:SmoothFun m M)
   (η:EValuedForm m M V E k):
   wedgeForm θ hθ (smulFun f η)=smulFun f (wedgeForm θ hθ η):=
 J23 fun y=>by
   rw [J101,J15,J15,J101,J6]
theorem J125 [FiniteDimensional ℝ V]
   (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ) (hθ:SmoothOne θ)
   (η:EValuedForm m M V E k):wedgeForm θ hθ (wedgeForm θ hθ η)=0:=
 J23 fun y=>by
   rw [J15,J15,J46]
   ext v
   exact (map_zero ((trivializationAt V E y).continuousLinearMapAt ℝ y)).symm
end Extra
section Glue
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)] [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 {k:ℕ}
theorem J30 [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] (p:M) (G:(Fin m→ℝ)→W m V k)
   (hG:ContDiff ℝ ∞ G) {K:Set (Fin m→ℝ)} (hK:IsCompact K)
   (hKs:K⊆ldom m V E p) (h0:∀ z,z∉K→G z=0) {z:Fin m→ℝ} (hz:z∈ldom m V E p):
   localEForm V p (ofLocalForm (E:=E) p G hG hK hKs h0).toFun z=G z:=
 J54 p G hz
theorem J21 [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] (p:M) (G:(Fin m→ℝ)→W m V k)
   (hG:ContDiff ℝ ∞ G) {K:Set (Fin m→ℝ)} (hK:IsCompact K)
   (hKs:K⊆ldom m V E p) (h0:∀ z,z∉K→G z=0) {y:M}
   (hy:y∉(chartAt (Fin m→ℝ) p).symm '' K):
   (ofLocalForm (E:=E) p G hG hK hKs h0).toFun y=0:=
 J66 p G fun h=>h0 _ fun hk=>hy ⟨_,hk,(chartAt (Fin m→ℝ) p).left_inv h.1⟩
theorem J77 [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] [FiniteDimensional ℝ V]
   [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] (p:M) (G:(Fin m→ℝ)→W m V k)
   (hG:ContDiff ℝ ∞ G) {K:Set (Fin m→ℝ)} (hK:IsCompact K)
   (hKs:K⊆ldom m V E p) (h0:∀ z,z∉K→G z=0) (η:EValuedForm m M V E k)
   (hη:∀ y,y∉(chartAt (Fin m→ℝ) p).symm '' K→η.toFun y=0)
   (h:∀ z∈K,localEForm V p η.toFun z=G z):
   η=ofLocalForm p G hG hK hKs h0:=by
 refine J67 fun y=>?_
 by_cases hy:y∈(chartAt (Fin m→ℝ) p).symm '' K
 · obtain ⟨z,hz,rfl⟩:=hy
   refine form_ext (J36 (hKs hz)) ?_
   rw [(chartAt (Fin m→ℝ) p).right_inv (hKs hz).1,h z hz,
     J30 p G hG hK hKs h0 (hKs hz)]
 · rw [hη y hy,J21 p G hG hK hKs h0 hy]
end Glue
end KD
namespace KD
theorem par_aux {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n:ℕ):
   ∀ (G:Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F:E × ℝ→G),
     ContDiff ℝ ∞ F→ ContDiff ℝ n (fun z=>∫ t in (0:ℝ)..1,F (z,t)):=by
 induction n with
 | zero=>
   intro G _ _ _ F hF
   rw [Nat.cast_zero,contDiff_zero]
   exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
     (f:=fun z t=>F (z,t)) hF.continuous 0 1
 | succ n ih=>
   intro G _ _ _ F hF
   have h1:ContDiff ℝ ∞ (fun p:E × ℝ=>(fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)):=
     (hF.fderiv_right (m:=∞) le_rfl).clm_comp contDiff_const
   push_cast
   rw [contDiff_succ_iff_hasFDerivAt]
   refine ⟨_,ih _ _ h1,fun z=>?_⟩
   have hK:IsCompact (Metric.closedBall z 1 ×ˢ Set.Icc (0:ℝ) 1):=
     (isCompact_closedBall z 1).prod isCompact_Icc
   obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn h1.continuous.continuousOn
   have hcx:∀ x:E,Continuous fun t:ℝ=>(x,t):=fun x=>by fun_prop
   refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound:=fun _=>C)
     (F:=fun z t=>F (z,t))
     (F':=fun z t=>(fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
     (Metric.ball_mem_nhds z one_pos) ?_ ?_ ?_ ?_ ?_ ?_
   · exact Filter.Eventually.of_forall fun x=>(hF.continuous.comp (hcx x)).aestronglyMeasurable
   · exact (hF.continuous.comp (hcx z)).intervalIntegrable _ _
   · exact (h1.continuous.comp (hcx z)).aestronglyMeasurable
   · refine Filter.Eventually.of_forall fun t ht x hx=>hC (x,t) ⟨Metric.ball_subset_closedBall hx,?_⟩
     rw [Set.uIoc_of_le zero_le_one] at ht
     exact ⟨ht.1.le,ht.2⟩
   · exact intervalIntegrable_const
   · refine Filter.Eventually.of_forall fun t ht x hx=>?_
     exact ((hF.differentiable (by simp)) (x,t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
theorem par {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   {G:Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F:E × ℝ→G)
   (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (fun z=>∫ t in (0:ℝ)..1,F (z,t)):=
 contDiff_infty.2 fun n=>par_aux n G F hF
theorem J64 {m:ℕ} (i:Fin m) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {φ:E→Fin m→ℝ} {ψ:E→ℝ} (hφ:ContDiff ℝ ∞ φ) (hψ:ContDiff ℝ ∞ ψ):
   ContDiff ℝ ∞ (fun p=>Function.update (φ p) i (ψ p)):=by
 refine contDiff_pi.2 fun j=>?_
 rcases eq_or_ne j i with rfl | hj
 · simpa using hψ
 · simpa [Function.update_of_ne hj] using contDiff_pi.1 hφ j
theorem J31 {m:ℕ} (i:Fin m) {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
   {f:(Fin m→ℝ)→U} (z:Fin m→ℝ) (c s σ:ℝ)
   (hf:DifferentiableAt ℝ f (Function.update z i (c+σ*s))):
   HasDerivAt (fun s=>f (Function.update z i (c+σ*s)))
     (σ•fderiv ℝ f (Function.update z i (c+σ*s)) (Pi.single i 1)) s:=by
 have h1:HasDerivAt (fun s:ℝ=>c+σ*s) σ s:=by
   simpa using ((hasDerivAt_id s).const_mul σ).const_add c
 have h2:=(hasDerivAt_update z i (c+σ*s)).scomp s h1
 have h3:=hf.hasFDerivAt.comp_hasDerivAt s h2
 rw [_root_.map_smul] at h3
 exact h3
theorem hadamard {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
   (i:Fin m) (c:ℝ) (h:(Fin m→ℝ)→U) (hh:ContDiff ℝ ∞ h) (h0:∀ z,z i=c→h z=0):
   ∃ f:(Fin m→ℝ)→U,ContDiff ℝ ∞ f∧∀ z,h z=(z i-c)•f z:=by
 have:CompleteSpace U:=FiniteDimensional.complete ℝ U
 have hu:ContDiff ℝ ∞ (fun p:(Fin m→ℝ) × ℝ=>
     Function.update p.1 i (c+(p.1 i-c)*p.2)):=
   J64 i contDiff_fst (by fun_prop)
 have hF:ContDiff ℝ ∞ (fun p:(Fin m→ℝ) × ℝ=>
     fderiv ℝ h (Function.update p.1 i (c+(p.1 i-c)*p.2)) (Pi.single i 1)):=
   ((hh.fderiv_right (m:=∞) le_rfl).comp hu).clm_apply contDiff_const
 refine ⟨_,par _ hF,fun z=>?_⟩
 have hd:∀ t∈Set.uIcc (0:ℝ) 1,HasDerivAt
     (fun t=>h (Function.update z i (c+(z i-c)*t)))
     ((z i-c)•fderiv ℝ h (Function.update z i (c+(z i-c)*t)) (Pi.single i 1)) t:=
   fun t _=>J31 i z c t (z i-c) (hh.differentiable (by simp) _)
 have hint:Continuous fun t:ℝ=>
     ((z i-c)•fderiv ℝ h (Function.update z i (c+(z i-c)*t)) (Pi.single i 1)):=
   (hF.continuous.comp (by fun_prop:Continuous fun t:ℝ=>(z,t))).const_smul (z i-c)
 have:=intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint.intervalIntegrable _ _)
 rw [intervalIntegral.integral_smul] at this
 simp only
 rw [this,h0 (Function.update z i (c+(z i-c)*0)) (by simp)]
 simp
theorem J163 {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {r ε δ K s₁ s₂:ℝ}
   {y y':ℝ→U} {α:ℝ→ℝ} (hr:0< r) (h12:s₁≤ s₂) (h2:s₂< r)
   (hy:∀ s∈Set.Icc s₁ s₂,HasDerivAt y (y' s) s)
   (hα:∀ s∈Set.Icc s₁ s₂,0<α s∧α s≤ r/4*(r-s))
   (he:∀ s∈Set.Icc s₁ s₂,‖α s•y' s+r•y s‖≤ε+r/4*‖y s‖)
   (hε:ε<3*r/4*δ) (hK:0≤K) (h1:‖y s₁‖≤δ+K*(r-s₁)):
   ‖y s₂‖≤δ+K*(r-s₂):=by
 refine image_norm_le_of_liminf_right_slope_norm_lt_deriv_boundary (a:=s₁) (b:=s₂) (f:=y)
   (f':=fun s=>(ε-3*r/4*‖y s‖)/α s) (B:=fun s=>δ+K*(r-s))
   (B':=fun _ => -K) (fun s hs=>(hy s hs).continuousAt.continuousWithinAt) ?_ h1
   (by fun_prop) ?_ ?_ ⟨h12,le_rfl⟩
 · intro x hx ρ hρ
   have hx':x∈Set.Icc s₁ s₂:=⟨hx.1,hx.2.le⟩
   obtain ⟨hA,-⟩:=hα x hx'
   have hex:=he x hx'
   set A:=α x
   set q:=(ε-3*r/4*‖y x‖)/A with hq
   have hη:0<(ρ-q)/2:=by linarith
   have hl:=(hasDerivAt_iff_isLittleO.1 (hy x hx')).def hη
   refine Filter.Eventually.frequently ?_
   filter_upwards [nhdsWithin_le_nhds hl,self_mem_nhdsWithin,
     nhdsWithin_le_nhds (eventually_lt_nhds (show x<x+A/r by
       have:=div_pos hA hr; linarith))] with z hz hzx hzr
   have hzx':0<z-x:=sub_pos.2 hzx
   have hh:(z-x)*r/A≤1:=by
     rw [div_le_one hA,←le_div_iff₀ hr]; linarith
   have e:y z=(y z-y x-(z-x)•y' x)+((1-(z-x)*r/A)•y x+
       ((z-x)/A)•(A•y' x+r•y x)):=by
     rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hA.ne']
     module
   have hn:‖y z‖≤(ρ-q)/2*(z-x)+((1-(z-x)*r/A)*‖y x‖+
       ((z-x)/A)*(ε+r/4*‖y x‖)):=by
     rw [e]
     refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
     · rwa [Real.norm_of_nonneg hzx'.le] at hz
     · rw [norm_smul,Real.norm_of_nonneg (by linarith)]
     · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
       exact mul_le_mul_of_nonneg_left hex (by positivity)
   have e2:(1-(z-x)*r/A)*‖y x‖+((z-x)/A)*(ε+r/4*‖y x‖)=
       ‖y x‖+q*(z-x):=by
     rw [hq]; field_simp; ring
   rw [e2] at hn
   rw [slope_def_field,div_lt_iff₀ hzx']
   simp only [Function.comp]
   nlinarith
 · intro x _
   have:=(((hasDerivAt_id x).const_sub r).const_mul K).const_add δ
   simpa using this.hasDerivWithinAt
 · intro x hx hxe
   obtain ⟨hA,hA2⟩:=hα x ⟨hx.1,hx.2.le⟩
   have h3:0≤K*(r-x):=mul_nonneg hK (by linarith [hx.2])
   have h4:=mul_le_mul_of_nonneg_left hA2 hK
   rw [div_lt_iff₀ hA,hxe]
   nlinarith [mul_nonneg hr.le h3]
theorem J169 {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (i:Fin m) (c r:ℝ)
   (hr:0< r) (R:(Fin m→ℝ)→U) (hR:ContDiff ℝ 1 R) (hR0:∀ z,r≤|z i-c|→R z=0)
   (z:Fin m→ℝ) (hz:r≤|z i-c|):fderiv ℝ R z=0:=by
 have hc:Continuous (fderiv ℝ R):=hR.continuous_fderiv (by simp)
 let q:=fun t:ℝ=>Function.update z i (c+(1+t)*(z i-c))
 have hq:Continuous q:=continuous_const.update i (by fun_prop)
 have hq0:q 0=z:=by simp [q]
 have ht:Filter.Tendsto (fun t=>fderiv ℝ R (q t)) (nhdsWithin 0 (Set.Ioi 0))
     (nhds (fderiv ℝ R z)):=by
   have:=(hc.comp hq).tendsto 0
   simp only [Function.comp_def,hq0] at this
   exact this.mono_left nhdsWithin_le_nhds
 refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
 filter_upwards [self_mem_nhdsWithin] with t ht
 have ht':(0:ℝ)<t:=ht
 have h1:r < |q t i-c|:=by
   have:q t i-c=(1+t)*(z i-c):=by simp [q]
   rw [this,abs_mul,abs_of_pos (by linarith:0<1+t)]
   nlinarith
 have h2:R =ᶠ[nhds (q t)] fun _=>0:=by
   filter_upwards [(isOpen_lt continuous_const (by fun_prop:
     Continuous fun w:Fin m→ℝ=>|w i-c|)).mem_nhds h1] with w hw
   exact hR0 w (le_of_lt hw)
 rw [h2.fderiv_eq]; simp
theorem bdry_at {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (i:Fin m) (c r:ℝ)
   (hr:0< r) (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a) (hpos:∀ s,|s|< r→0<a s)
   (hz:∀ s,r≤|s|→a s=0) (B:(Fin m→ℝ)→U →L[ℝ] U) (G R:(Fin m→ℝ)→U)
   (hB:Continuous B)
   (hBb:∀ z,|z i-c|=r→B z=(z i-c)•ContinuousLinearMap.id ℝ U)
   (hG:∀ z,|z i-c|< r→DifferentiableAt ℝ G z) (hG0:∀ z,r≤|z i-c|→G z=0)
   (hR:Continuous R) (hR0:∀ z,r≤|z i-c|→R z=0)
   (heq:∀ z,|z i-c|< r→
     a (z i-c)•fderiv ℝ G z (Pi.single i 1)+B z (G z)=R z)
   (z₀:Fin m→ℝ) (σ:ℝ) (hσ:σ*σ=1) (hσ1:|σ|=1) (hz₀:z₀ i-c=σ*r):
   ContinuousAt G z₀:=by
 have hσr:|σ*r|=r:=by rw [abs_mul,hσ1,one_mul,abs_of_pos hr]
 have haσ:a (σ*r)=0:=hz _ hσr.ge
 have haD:HasDerivAt a 0 (σ*r):=by
   have hmin:IsLocalMin a (σ*r):=Filter.Eventually.of_forall fun x=>by
     rw [haσ]
     rcases lt_or_ge |x| r with hx | hx
     · exact (hpos x hx).le
     · exact (hz x hx).ge
   have:=(ha.differentiable (by simp) (σ*r)).hasDerivAt
   rwa [hmin.deriv_eq_zero] at this
 rw [Metric.continuousAt_iff]
 intro ε hε
 have hG00:G z₀=0:=hG0 _ (by rw [hz₀,hσr])
 have hR00:R z₀=0:=hR0 _ (by rw [hz₀,hσr])
 have E1:∀ᶠ z in nhds z₀,‖R z‖< r/4*(ε/2):=by
   have:=(hR.norm.tendsto z₀)
   rw [hR00,norm_zero] at this
   exact this.eventually_lt_const (by positivity)
 have E2:∀ᶠ z in nhds z₀,‖B z-(σ*r)•ContinuousLinearMap.id ℝ U‖< r/4:=by
   have hcB:Continuous fun z=>‖B z-(σ*r)•ContinuousLinearMap.id ℝ U‖:=
     (hB.sub continuous_const).norm
   have:Filter.Tendsto (fun z=>‖B z-(σ*r)•ContinuousLinearMap.id ℝ U‖) (nhds z₀)
       (nhds ‖B z₀-(σ*r)•ContinuousLinearMap.id ℝ U‖):=hcB.tendsto z₀
   rw [hBb z₀ (by rw [hz₀,hσr]),hz₀,sub_self,norm_zero] at this
   exact this.eventually_lt_const (by positivity)
 have E3:=(hasDerivAt_iff_isLittleO.1 haD).def (show 0< r/4 by positivity)
 obtain ⟨η1,hη1,H1⟩:=Metric.eventually_nhds_iff.1 (E1.and E2)
 obtain ⟨η2,hη2,H2⟩:=Metric.eventually_nhds_iff.1 E3
 obtain ⟨η,hη,hηle1,hηle2,hηr⟩:∃ η:ℝ,0<η∧η≤η1∧η≤η2∧η≤ r:=
   ⟨min (min η1 η2) r,by positivity,(min_le_left _ _).trans (min_le_left _ _),
     (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩
 set s₁:=r-η/2 with hs₁
 have hs₁0:0<s₁:=by linarith
 have habs:∀ s,0<s→|σ*s|=s:=fun s hs=>by rw [abs_mul,hσ1,one_mul,abs_of_pos hs]
 set p:=Function.update z₀ i (c+σ*s₁) with hp
 have hpG:ContinuousAt G p:=(hG p (by
   simp only [hp,Function.update_self,add_sub_cancel_left]
   rw [habs _ hs₁0]; linarith)).continuousAt
 obtain ⟨κ,hκ,Hκ⟩:=Metric.continuousAt_iff.1 hpG 1 one_pos
 set K:=(‖G p‖+1)/(r-s₁) with hK
 have hrs:0< r-s₁:=by linarith
 have hK0:0<K:=by positivity
 refine ⟨min (min (η/2) κ) (ε/(2*(K+1))),by positivity,fun {z} hzz=>?_⟩
 rw [hG00,dist_zero_right]
 have hz1:dist z z₀<η/2:=hzz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
 have hz2:dist z z₀<κ:=hzz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
 have hz3:dist z z₀<ε/(2*(K+1)):=hzz.trans_le (min_le_right _ _)
 rcases lt_or_ge |z i-c| r with hzΩ | hzΩ
 swap
 · rw [hG0 z hzΩ,norm_zero]; exact hε
 set s₂:=σ*(z i-c) with hs₂
 have hσs₂:σ*s₂=z i-c:=by rw [hs₂,←mul_assoc,hσ,one_mul]
 have hs₂r:s₂< r:=lt_of_le_of_lt ((le_abs_self _).trans (by
   rw [hs₂,abs_mul,hσ1,one_mul])) hzΩ
 have hd:r-s₂≤dist z z₀:=by
   have h1:r-s₂ = -σ*(z i-z₀ i):=by
     have:z₀ i=c+σ*r:=by linarith
     rw [this,hs₂]; linear_combination (-r)*hσ
   rw [h1]
   refine (le_abs_self _).trans ?_
   rw [abs_mul,abs_neg,hσ1,one_mul,←Real.dist_eq]
   exact dist_le_pi_dist z z₀ i
 have h12:s₁≤ s₂:=by linarith
 have hq:∀ s∈Set.Icc s₁ s₂,0<s∧s< r∧dist (Function.update z i (c+σ*s)) z₀<η:=by
   intro s hs
   refine ⟨hs₁0.trans_le hs.1,hs.2.trans_lt hs₂r,?_⟩
   rw [dist_pi_lt_iff hη]
   intro j
   rcases eq_or_ne j i with rfl | hj
   · have:c+σ*s-z₀ j=σ*(s-r):=by linarith
     rw [Function.update_self,Real.dist_eq,this,abs_mul,hσ1,one_mul,abs_lt]
     constructor <;> linarith [hs.1,hs.2]
   · rw [Function.update_of_ne hj]
     exact (dist_le_pi_dist z z₀ j).trans_lt (by linarith)
 have hqi:∀ s,Function.update z i (c+σ*s) i-c=σ*s:=fun s=>by simp
 have key:=J163 (y:=fun s=>G (Function.update z i (c+σ*s)))
   (y':=fun s=>σ•fderiv ℝ G (Function.update z i (c+σ*s)) (Pi.single i 1))
   (α:=fun s=>a (σ*s)) (ε:=r/4*(ε/2)) (δ:=ε/2) (K:=K) hr h12 hs₂r
   (fun s hs=>J31 i z c s σ (hG _ (by rw [hqi,habs _ (hq s hs).1]; exact (hq s hs).2.1)))
   (fun s hs=>by
     obtain ⟨h0,h1,h2⟩:=hq s hs
     refine ⟨hpos _ (by rw [habs _ h0]; exact h1),?_⟩
     have h3:|σ*s-σ*r|=r-s:=by
       rw [←mul_sub,abs_mul,hσ1,one_mul,abs_sub_comm,abs_of_pos (by linarith)]
     have h4:=@H2 (σ*s) (by rw [Real.dist_eq,h3]; linarith [hs.1])
     rw [haσ,sub_zero,smul_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,h3] at h4
     exact (le_abs_self _).trans h4)
   (fun s hs=>by
     obtain ⟨h0,h1,h2⟩:=hq s hs
     obtain ⟨h3,h4⟩:=H1 (h2.trans_le hηle1)
     have h5:=heq (Function.update z i (c+σ*s)) (by rw [hqi,habs _ h0]; exact h1)
     rw [hqi] at h5
     set w:=Function.update z i (c+σ*s)
     have h6:a (σ*s)•σ•fderiv ℝ G w (Pi.single i 1)+r•G w=
         σ•(R w-(B w-(σ*r)•ContinuousLinearMap.id ℝ U) (G w)):=by
       rw [←h5]
       have h7:r•G w=(σ*σ)•r•G w:=by rw [hσ,one_smul]
       rw [h7]
       simp only [_root_.sub_apply,_root_.smul_apply,
         ContinuousLinearMap.id_apply]
       module
     show ‖a (σ*s)•σ•fderiv ℝ G w (Pi.single i 1)+r•G w‖≤_
     rw [h6,norm_smul,Real.norm_eq_abs,hσ1,one_mul]
     refine (norm_sub_le _ _).trans (add_le_add h3.le ?_)
     exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h4.le (norm_nonneg _)))
   (by nlinarith [mul_pos hr hε]) hK0.le (by
     have h1:K*(r-s₁)=‖G p‖+1:=by rw [hK]; field_simp
     have h2:dist (Function.update z i (c+σ*s₁)) p<κ:=by
       rw [dist_pi_lt_iff hκ]
       intro j
       rcases eq_or_ne j i with rfl | hj
       · simp [hp,hκ]
       · rw [hp,Function.update_of_ne hj,Function.update_of_ne hj]
         exact (dist_le_pi_dist z z₀ j).trans_lt hz2
     have h3:=Hκ h2
     rw [dist_eq_norm] at h3
     have h4:=norm_le_norm_add_norm_sub (G p) (G (Function.update z i (c+σ*s₁)))
     rw [norm_sub_rev] at h4
     rw [h1]
     show ‖G (Function.update z i (c+σ*s₁))‖≤_
     linarith)
 have h1:Function.update z i (c+σ*s₂)=z:=by
   rw [hσs₂,add_sub_cancel,Function.update_eq_self]
 simp only [h1] at key
 have h2:K*(r-s₂)<ε/2:=by
   have h3:r-s₂<ε/(2*(K+1)):=hd.trans_lt hz3
   rw [lt_div_iff₀ (by positivity)] at h3
   nlinarith [sub_pos.2 hs₂r]
 linarith
theorem J177 {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (i:Fin m) (c r:ℝ)
   (hr:0< r) (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a) (hpos:∀ s,|s|< r→0<a s)
   (hz:∀ s,r≤|s|→a s=0) (B:(Fin m→ℝ)→U →L[ℝ] U) (G R:(Fin m→ℝ)→U)
   (hB:Continuous B)
   (hBb:∀ z,|z i-c|=r→B z=(z i-c)•ContinuousLinearMap.id ℝ U)
   (hG:∀ z,|z i-c|< r→DifferentiableAt ℝ G z) (hG0:∀ z,r≤|z i-c|→G z=0)
   (hR:Continuous R) (hR0:∀ z,r≤|z i-c|→R z=0)
   (heq:∀ z,|z i-c|< r→
     a (z i-c)•fderiv ℝ G z (Pi.single i 1)+B z (G z)=R z):Continuous G:=by
 rw [continuous_iff_continuousAt]
 intro z₀
 rcases lt_trichotomy |z₀ i-c| r with h | h | h
 · exact (hG z₀ h).continuousAt
 · rcases le_total 0 (z₀ i-c) with h0 | h0
   · exact bdry_at i c r hr a ha hpos hz B G R hB hBb hG hG0 hR hR0 heq z₀ 1 (by norm_num)
       (by norm_num) (by rw [←h,abs_of_nonneg h0,one_mul])
   · exact bdry_at i c r hr a ha hpos hz B G R hB hBb hG hG0 hR hR0 heq z₀ (-1) (by norm_num)
       (by norm_num) (by rw [←h,abs_of_nonpos h0]; ring)
 · have h2:G =ᶠ[nhds z₀] fun _=>0:=by
     filter_upwards [(isOpen_lt continuous_const (by fun_prop:
       Continuous fun w:Fin m→ℝ=>|w i-c|)).mem_nhds h] with w hw
     exact hG0 w (le_of_lt hw)
   exact continuousAt_const.congr h2.symm
section
variable {E U:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
 [NormedSpace ℝ U]
noncomputable def opB (p:E →L[ℝ] ℝ) (e:E) (B:U →L[ℝ] U) (φ:ℝ):
   (E →L[ℝ] U) →L[ℝ] (E →L[ℝ] U):=
 ContinuousLinearMap.compL ℝ E U U B+φ•
   (ContinuousLinearMap.smulRightL ℝ E U p).comp (ContinuousLinearMap.apply ℝ U e)
theorem J176 (p:E →L[ℝ] ℝ) (e:E) (B:U →L[ℝ] U) (φ:ℝ) (W:E →L[ℝ] U) (v:E):
   opB p e B φ W v=B (W v)+φ•p v•W e:=rfl
theorem opB_zero (p:E →L[ℝ] ℝ) (e:E) (s:ℝ):
   opB p e (s•ContinuousLinearMap.id ℝ U) 0=s•ContinuousLinearMap.id ℝ (E →L[ℝ] U):=by
 refine ContinuousLinearMap.ext fun W=>ContinuousLinearMap.ext fun v=>?_
 rw [J176,zero_smul,add_zero]
 rfl
theorem J145 {W:Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L:(U →L[ℝ] U) →L[ℝ] W)
   (T:W) (B:E→U →L[ℝ] U) (φ:E→ℝ) (hB:ContDiff ℝ ∞ B) (hφ:ContDiff ℝ ∞ φ):
   ContDiff ℝ ∞ (fun z=>L (B z)+φ z•T):=
 (L.contDiff.comp hB).add (hφ.smul (contDiff_const (c:=T)))
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem J143 (p:E →L[ℝ] ℝ) (e:E) (B:E→U →L[ℝ] U) (φ:E→ℝ)
   (hB:ContDiff ℝ ∞ B) (hφ:ContDiff ℝ ∞ φ):ContDiff ℝ ∞ (fun z=>opB p e (B z) (φ z)):=
 J145 (ContinuousLinearMap.compL ℝ E U U)
   ((ContinuousLinearMap.smulRightL ℝ E U p).comp (ContinuousLinearMap.apply ℝ U e)) B φ hB hφ
noncomputable def opR (B:E→U →L[ℝ] U) (G R:E→U) (z:E):E →L[ℝ] U:=
 fderiv ℝ R z-(fderiv ℝ B z).flip (G z)
theorem J144 (k:ℕ) (B:E→U →L[ℝ] U) (G R:E→U) (hB:ContDiff ℝ ∞ B)
   (hG:ContDiff ℝ k G) (hR:ContDiff ℝ (k+1:ℕ) R):ContDiff ℝ k (opR B G R):=by
 have h1:ContDiff ℝ k (fun z=>ContinuousLinearMap.flipₗᵢ ℝ E U U (fderiv ℝ B z)):=by
   refine (LinearIsometryEquiv.contDiff _).comp (hB.fderiv_right (m:=k) ?_)
   exact_mod_cast le_top
 exact (hR.fderiv_right (m:=k) (by push_cast; exact le_rfl)).sub (h1.clm_apply hG)
end
theorem J148:(2:WithTop ℕ∞)≤∞:=by
 have:((2:ℕ∞):WithTop ℕ∞)≤((⊤:ℕ∞):WithTop ℕ∞):=WithTop.coe_le_coe.2 le_top
 exact this
theorem step_eq {E U:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
   [NormedSpace ℝ U] (p:E →L[ℝ] ℝ) (e:E) (c:ℝ)
   (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a) (B:E→U →L[ℝ] U) (G R:E→U)
   (hB:ContDiff ℝ ∞ B) (z:E) (hG:ContDiffAt ℝ ∞ G z) (hR1:ContDiff ℝ 1 R)
   (hev:R =ᶠ[nhds z] fun w=>a (p w-c)•fderiv ℝ G w e+B w (G w))
   (v:E):
   a (p z-c)•fderiv ℝ (fderiv ℝ G) z e v+
     (B z (fderiv ℝ G z v)+deriv a (p z-c)•p v•fderiv ℝ G z e)=
     fderiv ℝ R z v-fderiv ℝ B z v (G z):=by
 have hD2:HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z:=
   ((hG.fderiv_right (m:=∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
 have hDG:HasFDerivAt G (fderiv ℝ G z) z:=(hG.differentiableAt (by simp)).hasFDerivAt
 have hsym:IsSymmSndFDerivAt ℝ G z:=hG.isSymmSndFDerivAt (by
   rw [minSmoothness_of_isRCLikeNormedField]; exact J148)
 have hp:HasFDerivAt (fun w:E=>p w-c) p z:=p.hasFDerivAt.sub_const c
 have hf1:HasFDerivAt (fun w:E=>a (p w-c)) (deriv a (p z-c)•
     p) z:=
   (ha.differentiable (by simp) (p z-c)).hasDerivAt.comp_hasFDerivAt z hp
 have hf2:HasFDerivAt (fun w=>fderiv ℝ G w e)
     ((ContinuousLinearMap.apply ℝ U e).comp
       (fderiv ℝ (fderiv ℝ G) z)) z:=
   (ContinuousLinearMap.apply ℝ U e).hasFDerivAt.comp z hD2
 have hBd:HasFDerivAt B (fderiv ℝ B z) z:=(hB.differentiable (by simp) z).hasFDerivAt
 have hRd:HasFDerivAt R (fderiv ℝ R z) z:=(hR1.differentiable (by simp) z).hasFDerivAt
 have hsum:=(hf1.smul hf2).add (hBd.clm_apply hDG)
 have huniq:=(hsum.congr_of_eventuallyEq hev).unique hRd
 have h3:=DFunLike.congr_fun huniq v
 have h4:=hsym v e
 rw [←h3,←h4]
 simp
 module
theorem ode_key_gen {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p:E →L[ℝ] ℝ) (e:E) (c r:ℝ)
   (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a) (hpos:∀ s,|s|< r→0<a s)
   (hz:∀ s,r≤|s|→a s=0)
   (H:∀ (U:Type) [NormedAddCommGroup U] [NormedSpace ℝ U] (B:E→U →L[ℝ] U)
     (G R:E→U),Continuous B→
     (∀ z,|p z-c|=r→B z=(p z-c)•ContinuousLinearMap.id ℝ U)→
     (∀ z,|p z-c|< r→DifferentiableAt ℝ G z)→(∀ z,r≤|p z-c|→G z=0)→
     Continuous R→(∀ z,r≤|p z-c|→R z=0)→
     (∀ z,|p z-c|< r→a (p z-c)•fderiv ℝ G z e+B z (G z)=R z)→ Continuous G)
   (H2:∀ (U:Type) [NormedAddCommGroup U] [NormedSpace ℝ U] (R:E→U),ContDiff ℝ 1 R→
     (∀ z,r≤|p z-c|→R z=0)→∀ z,r≤|p z-c|→fderiv ℝ R z=0) (k:ℕ):
   ∀ (U:Type) [NormedAddCommGroup U] [NormedSpace ℝ U] (B:E→U →L[ℝ] U)
     (G R:E→U),ContDiff ℝ ∞ B→
     (∀ z,|p z-c|=r→B z=(p z-c)•ContinuousLinearMap.id ℝ U)→
     (∀ z,|p z-c|< r→ ContDiffAt ℝ ∞ G z)→(∀ z,r≤|p z-c|→G z=0)→
     ContDiff ℝ k R→(∀ z,r≤|p z-c|→R z=0)→
     (∀ z,|p z-c|< r→
       a (p z-c)•fderiv ℝ G z e+B z (G z)=R z)→ ContDiff ℝ k G:=by
 have haσ:∀ s,|s|=r→deriv a s=0:=by
   intro s hs
   have hmin:IsLocalMin a s:=Filter.Eventually.of_forall fun x=>by
     rw [hz s hs.ge]
     rcases lt_or_ge |x| r with hx | hx
     · exact (hpos x hx).le
     · exact (hz x hx).ge
   exact hmin.deriv_eq_zero
 have ha':ContDiff ℝ ∞ (deriv a):=(contDiff_infty_iff_deriv.1 ha).2
 induction k with
 | zero=>
   intro U _ _ B G R hB hBb hG hG0 hR hR0 heq
   rw [Nat.cast_zero,contDiff_zero] at hR ⊢
   exact H U B G R hB.continuous hBb
     (fun z h=>(hG z h).differentiableAt (by simp)) hG0 hR hR0 heq
 | succ k ih=>
   intro U _ _ B G R hB hBb hG hG0 hR hR0 heq
   have hRk:ContDiff ℝ k R:=hR.of_le (by exact_mod_cast Nat.le_succ k)
   have hR1:ContDiff ℝ 1 R:=hR.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
   have hGk:ContDiff ℝ k G:=ih U B G R hB hBb hG hG0 hRk hR0 heq
   have hΩo:IsOpen {z:E | |p z-c|< r}:=
     isOpen_lt (by fun_prop) continuous_const
   let G1:E→E →L[ℝ] U:=fun z=>
     if |p z-c|< r then fderiv ℝ G z else 0
   have hG1e:∀ z,|p z-c|< r→G1 =ᶠ[nhds z] fderiv ℝ G:=fun z h=>by
     filter_upwards [hΩo.mem_nhds h] with w hw
     exact if_pos hw
   have hG10:∀ z,r≤|p z-c|→G1 z=0:=fun z h=>if_neg (not_lt.2 h)
   let B1:E→(E →L[ℝ] U) →L[ℝ] (E →L[ℝ] U):=fun z=>
     opB p e (B z) (deriv a (p z-c))
   have hB1:ContDiff ℝ ∞ B1:=J143 _ _ B _ hB (ha'.comp (by fun_prop))
   have hB1b:∀ z,|p z-c|=r→
       B1 z=(p z-c)•ContinuousLinearMap.id ℝ (E →L[ℝ] U):=by
     intro z h
     simp only [B1]
     rw [haσ _ h,hBb z h]
     exact opB_zero _ _ _
   have hR1k:ContDiff ℝ k (opR B G R):=J144 k B G R hB hGk hR
   have hR10:∀ z,r≤|p z-c|→ opR B G R z=0:=by
     intro z h
     rw [opR,H2 U R hR1 hR0 z h,hG0 z h,_root_.map_zero,sub_zero]
   have h1:ContDiff ℝ k G1:=by
     refine ih (E →L[ℝ] U) B1 G1 (opR B G R) hB1 hB1b ?_ hG10 hR1k hR10 ?_
     · intro z h
       exact ((hG z h).fderiv_right (m:=∞) le_rfl).congr_of_eventuallyEq (hG1e z h)
     · intro z h
       have hev:R =ᶠ[nhds z] fun w=>
           a (p w-c)•fderiv ℝ G w e+B w (G w):=by
         filter_upwards [hΩo.mem_nhds h] with w hw
         exact (heq w hw).symm
       rw [(hG1e z h).fderiv_eq,(hG1e z h).self_of_nhds]
       refine ContinuousLinearMap.ext fun v=>?_
       exact step_eq p e c a ha B G R hB z (hG z h) hR1 hev v
   push_cast
   rw [contDiff_succ_iff_hasFDerivAt]
   refine ⟨G1,h1,fun z=>?_⟩
   rcases lt_or_ge |p z-c| r with h | h
   · rw [(hG1e z h).self_of_nhds]
     exact ((hG z h).differentiableAt (by simp)).hasFDerivAt
   · have hconv:Convex ℝ {z:E | |p z-c|< r}:=by
       have:{z:E | |p z-c|< r}=(fun z=>p z) ⁻¹' (Metric.ball c r):=by
         ext w; simp [Real.dist_eq]
       rw [this]
       exact (convex_ball c r).is_linear_preimage (p:E →ₗ[ℝ] ℝ).isLinear
     have h5:HasFDerivWithinAt G (G1 z) (closure {z:E | |p z-c|< r}) z:=by
       refine hasFDerivWithinAt_closure_of_tendsto_fderiv
         (fun w hw=>((hG w hw).differentiableAt (by simp)).differentiableWithinAt) hconv hΩo
         (fun w _=>hGk.continuous.continuousWithinAt) ?_
       refine ((h1.continuous.tendsto z).mono_left nhdsWithin_le_nhds).congr' ?_
       filter_upwards [self_mem_nhdsWithin] with w hw
       exact if_pos hw
     have h6:HasFDerivWithinAt G (G1 z) {z:E | |p z-c|< r}ᶜ z:=by
       rw [hG10 z h]
       exact (hasFDerivWithinAt_const (0:U) z _).congr (fun w hw=>hG0 w (not_lt.1 hw)) (hG0 z h)
     have h7:=h5.union h6
     rw [←hasFDerivWithinAt_univ]
     refine h7.mono fun w _=>?_
     by_cases hw:|p w-c|< r
     · exact Or.inl (subset_closure hw)
     · exact Or.inr hw
theorem ode_key {m:ℕ} (i:Fin m) (c r:ℝ)
   (hr:0< r) (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a) (hpos:∀ s,|s|< r→0<a s)
   (hz:∀ s,r≤|s|→a s=0) (k:ℕ):
   ∀ (U:Type) [NormedAddCommGroup U] [NormedSpace ℝ U] (B:(Fin m→ℝ)→U →L[ℝ] U)
     (G R:(Fin m→ℝ)→U),ContDiff ℝ ∞ B→
     (∀ z,|z i-c|=r→B z=(z i-c)•ContinuousLinearMap.id ℝ U)→
     (∀ z,|z i-c|< r→ ContDiffAt ℝ ∞ G z)→(∀ z,r≤|z i-c|→G z=0)→
     ContDiff ℝ k R→(∀ z,r≤|z i-c|→R z=0)→
     (∀ z,|z i-c|< r→
       a (z i-c)•fderiv ℝ G z (Pi.single i 1)+B z (G z)=R z)→ ContDiff ℝ k G:=
 ode_key_gen (E:=Fin m→ℝ) (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin m=>ℝ) i)
   (Pi.single i 1) c r a ha hpos hz
   (fun U _ _ B G R=>J177 i c r hr a ha hpos hz B G R)
   (fun U _ _ R hR hR0=>J169 i c r hr R hR hR0) k
noncomputable def gg (b:ℝ→ℝ) (s:ℝ):ℝ:=∫ t in (0:ℝ)..1,s•((s*t)*b (s*t))
theorem J71 {b:ℝ→ℝ} (hb:ContDiff ℝ ∞ b):ContDiff ℝ ∞ (gg b):=by
 have h1:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>p.1*p.2):=contDiff_fst.mul contDiff_snd
 exact par (fun p:ℝ × ℝ=>p.1•((p.1*p.2)*b (p.1*p.2)))
   (contDiff_fst.smul (h1.mul (hb.comp h1)))
theorem J81 {b:ℝ→ℝ} (hb:Continuous b) (s:ℝ):HasDerivAt (gg b) (s*b s) s:=by
 have h1:gg b=fun s=>∫ x in (0:ℝ)..s,x*b x:=by
   funext s
   rw [gg,intervalIntegral.integral_smul,
     intervalIntegral.smul_integral_comp_mul_left (fun x=>x*b x)]
   simp
 rw [h1]
 exact ((continuous_id.mul hb).integral_hasStrictDerivAt 0 s).hasDerivAt
theorem gg_congr {b b':ℝ→ℝ} {ρ s:ℝ} (hbb:∀ x,|x|<ρ→b x=b' x) (hs:|s|<ρ):
   gg b s=gg b' s:=by
 refine intervalIntegral.integral_congr fun t ht=>?_
 rw [Set.uIcc_of_le zero_le_one] at ht
 have:|s*t|<ρ:=by
   rw [abs_mul,abs_of_nonneg ht.1]
   exact (mul_le_of_le_one_right (abs_nonneg s) ht.2).trans_lt hs
 rw [hbb _ this]
noncomputable def gf {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (i:Fin m) (c:ℝ)
   (b:ℝ→ℝ) (h:(Fin m→ℝ)→U) (z:Fin m→ℝ):U:=
 Real.exp (-gg b (z i-c))•∫ t in (0:ℝ)..1,(z i-c)•
   ((Real.exp (gg b ((z i-c)*t))*b ((z i-c)*t))•
     h (Function.update z i (c+(z i-c)*t)))
section
variable {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (i:Fin m) (c:ℝ)
theorem gf_congr {b b':ℝ→ℝ} {ρ:ℝ} (hbb:∀ x,|x|<ρ→b x=b' x) (h:(Fin m→ℝ)→U)
   (z:Fin m→ℝ) (hs:|z i-c|<ρ):gf i c b h z=gf i c b' h z:=by
 rw [gf,gf,gg_congr hbb hs]
 congr 1
 refine intervalIntegral.integral_congr fun t ht=>?_
 rw [Set.uIcc_of_le zero_le_one] at ht
 have:|(z i-c)*t|<ρ:=by
   rw [abs_mul,abs_of_nonneg ht.1]
   exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt hs
 rw [hbb _ this,gg_congr hbb this]
theorem J105 [FiniteDimensional ℝ U] {b:ℝ→ℝ} (hb:ContDiff ℝ ∞ b)
   {h:(Fin m→ℝ)→U} (hh:ContDiff ℝ ∞ h):ContDiff ℝ ∞ (gf i c b h):=by
 have:CompleteSpace U:=FiniteDimensional.complete ℝ U
 have h0:ContDiff ℝ ∞ (fun z:Fin m→ℝ=>z i-c):=by fun_prop
 have h1:ContDiff ℝ ∞ (fun p:(Fin m→ℝ) × ℝ=>p.1 i-c):=h0.comp contDiff_fst
 have h2:ContDiff ℝ ∞ (fun p:(Fin m→ℝ) × ℝ=>(p.1 i-c)*p.2):=h1.mul contDiff_snd
 have h3:ContDiff ℝ ∞ (fun p:(Fin m→ℝ) × ℝ=>
     Function.update p.1 i (c+(p.1 i-c)*p.2)):=
   J64 i contDiff_fst (contDiff_const.add h2)
 refine ((J71 hb).comp h0).neg.exp.smul (par (fun p:(Fin m→ℝ) × ℝ=>(p.1 i-c)•
   ((Real.exp (gg b ((p.1 i-c)*p.2))*b ((p.1 i-c)*p.2))•
     h (Function.update p.1 i (c+(p.1 i-c)*p.2)))) ?_)
 exact h1.smul ((((J71 hb).comp h2).exp.mul (hb.comp h2)).smul (hh.comp h3))
theorem gf_line [CompleteSpace U] {b:ℝ→ℝ} (hb:ContDiff ℝ ∞ b)
   {h:(Fin m→ℝ)→U} (hh:ContDiff ℝ ∞ h) (z:Fin m→ℝ) (s:ℝ):
   HasDerivAt (fun s=>gf i c b h (Function.update z i (c+1*s)))
     (b s•h (Function.update z i (c+1*s))-
       (s*b s)•gf i c b h (Function.update z i (c+1*s))) s:=by
 let J:ℝ→U:=fun x=>(Real.exp (gg b x)*b x)•h (Function.update z i (c+x))
 have hJ:Continuous J:=by
   refine ((Real.continuous_exp.comp (J71 hb).continuous).mul hb.continuous).smul
     (hh.continuous.comp ?_)
   exact continuous_const.update i (by fun_prop)
 have h1:(fun s=>gf i c b h (Function.update z i (c+1*s)))=
     fun s=>Real.exp (-gg b s)•∫ x in (0:ℝ)..s,J x:=by
   funext s
   simp only [gf,Function.update_self,Function.update_idem,one_mul,add_sub_cancel_left]
   rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left J]
   simp
 have h2:=congrFun h1 s
 rw [h1,h2]
 have h3:HasDerivAt (fun s=>Real.exp (-gg b s)•∫ x in (0:ℝ)..s,J x)
     (Real.exp (-gg b s)•J s+(Real.exp (-gg b s) * -(s*b s))•∫ x in (0:ℝ)..s,J x) s:=
   ((J81 hb.continuous s).neg.exp).smul (hJ.integral_hasStrictDerivAt 0 s).hasDerivAt
 have hJs:Real.exp (-gg b s)•J s=b s•h (Function.update z i (c+1*s)):=by
   simp only [J,smul_smul,one_mul]
   rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
 rw [hJs] at h3
 convert h3 using 1
 module
theorem J171 [FiniteDimensional ℝ U] {b:ℝ→ℝ} (hb:ContDiff ℝ ∞ b)
   {h:(Fin m→ℝ)→U} (hh:ContDiff ℝ ∞ h) (z:Fin m→ℝ):
   fderiv ℝ (gf i c b h) z (Pi.single i 1)=
     b (z i-c)•h z-((z i-c)*b (z i-c))•gf i c b h z:=by
 have:CompleteSpace U:=FiniteDimensional.complete ℝ U
 have h1:=gf_line i c hb hh z (z i-c)
 have h2:=J31 i z c (z i-c) 1 ((J105 i c hb hh).differentiable (by simp) _)
 have h3:=h2.unique h1
 simpa using h3
end
theorem ode_cut (r:ℝ) (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a) (hpos:∀ s,|s|< r→0<a s) (ρ:ℝ)
   (hρ:0<ρ) (hρr:ρ< r):
   ∃ b:ℝ→ℝ,ContDiff ℝ ∞ b∧∀ x,|x|<ρ→b x=(a x)⁻¹:=by
 let χ:ContDiffBump (0:ℝ):=⟨ρ,(ρ+r)/2,hρ,by linarith⟩
 refine ⟨fun x=>χ x*(a x)⁻¹,contDiff_iff_contDiffAt.2 fun x=>?_,fun x hx=>?_⟩
 · rcases lt_or_ge |x| r with h | h
   · exact χ.contDiff.contDiffAt.mul (ha.contDiffAt.inv (hpos x h).ne')
   · have h1:(fun x=>χ x*(a x)⁻¹) =ᶠ[nhds x] fun _=>0:=by
       filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
         (show (ρ+r)/2 < |x| by linarith)] with w hw
       have:χ w=0:=χ.zero_of_le_dist (by
         rw [Real.dist_eq,sub_zero]; exact le_of_lt hw)
       rw [this,zero_mul]
     exact contDiffAt_const.congr_of_eventuallyEq h1
 · have:χ x=1:=χ.one_of_mem_closedBall (by
     rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact hx.le)
   simp only
   rw [this,one_mul]
theorem ode_exists {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
   [FiniteDimensional ℝ U] (i:Fin m) (c r:ℝ) (hr:0< r) (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a)
   (hpos:∀ s,|s|< r→0<a s) (hz:∀ s,r≤|s|→a s=0) (h:(Fin m→ℝ)→U)
   (hh:ContDiff ℝ ∞ h) (hs:∀ z,r≤|z i-c|→h z=0):
   ∃ f:(Fin m→ℝ)→U,ContDiff ℝ ∞ f∧(∀ z,r≤|z i-c|→f z=0)∧
     (∀ z,(z i-c)•f z+a (z i-c)•fderiv ℝ f z (Pi.single i 1)=h z)∧
     (∀ z,z i=c→f z=0)∧
     (∀ z,(∀ s,h (Function.update z i s)=0)→f z=0):=by
 let G:(Fin m→ℝ)→U:=fun z=>if |z i-c|< r then gf i c (fun x=>(a x)⁻¹) h z else 0
 have hG0:∀ z,r≤|z i-c|→G z=0:=fun z hz=>if_neg (not_lt.2 hz)
 have loc:∀ z,|z i-c|< r→∃ b:ℝ→ℝ,ContDiff ℝ ∞ b∧b (z i-c)=(a (z i-c))⁻¹∧
     G =ᶠ[nhds z] gf i c b h:=by
   intro z hzr
   have h0:=abs_nonneg (z i-c)
   obtain ⟨b,hb,hb1⟩:=ode_cut r a ha hpos ((|z i-c|+r)/2) (by linarith) (by linarith)
   refine ⟨b,hb,hb1 _ (by linarith),?_⟩
   filter_upwards [(isOpen_lt (by fun_prop:Continuous fun w:Fin m→ℝ=>|w i-c|)
     continuous_const).mem_nhds (show |z i-c|<(|z i-c|+r)/2 by linarith)] with w hw
   have hw':|w i-c|<(|z i-c|+r)/2:=hw
   rw [gf_congr i c hb1 h w hw']
   exact if_pos (by linarith)
 have hsm:∀ z,|z i-c|< r→ ContDiffAt ℝ ∞ G z:=fun z hzr=>by
   obtain ⟨b,hb,-,hG⟩:=loc z hzr
   exact (J105 i c hb hh).contDiffAt.congr_of_eventuallyEq hG
 have heq:∀ z,|z i-c|< r→
     a (z i-c)•fderiv ℝ G z (Pi.single i 1)+(z i-c)•G z=h z:=fun z hzr=>by
   obtain ⟨b,hb,hb1,hG⟩:=loc z hzr
   rw [hG.fderiv_eq,hG.self_of_nhds,J171 i c hb hh z,hb1,smul_sub,smul_smul,smul_smul,
     mul_inv_cancel₀ (hpos _ hzr).ne',one_smul,
     show a (z i-c)*((z i-c)*(a (z i-c))⁻¹)=z i-c by
       have:=(hpos _ hzr).ne'; field_simp,sub_add_cancel]
 refine ⟨G,contDiff_infty.2 fun k=>?_,hG0,fun z=>?_,fun z hzc=>?_,fun z hzs=>?_⟩
 · refine ode_key i c r hr a ha hpos hz k U (fun z=>(z i-c)•ContinuousLinearMap.id ℝ U) G h
     ((by fun_prop:ContDiff ℝ ∞ fun z:Fin m→ℝ=>z i-c).smul
       (contDiff_const (c:=ContinuousLinearMap.id ℝ U))) (fun _ _=>rfl) hsm hG0
     (contDiff_infty.1 hh k) hs heq
 · rcases lt_or_ge |z i-c| r with h1 | h1
   · rw [add_comm]; exact heq z h1
   · rw [hG0 z h1,hz _ h1,hs z h1,smul_zero,zero_smul,add_zero]
 · simp [G,gf,hzc]
 · simp [G,gf,hzs]
theorem ode_unique {m:ℕ} {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
   (i:Fin m) (c r:ℝ) (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a)
   (hpos:∀ s,|s|< r→0<a s) (f:(Fin m→ℝ)→U) (hf:ContDiff ℝ ∞ f)
   (heq:∀ z,|z i-c|< r→(z i-c)•f z+a (z i-c)•fderiv ℝ f z (Pi.single i 1)=0)
   (h0:∀ z,z i=c→f z=0) (z:Fin m→ℝ) (hzr:|z i-c|< r):f z=0:=by
 have h1:=abs_nonneg (z i-c)
 set ρ:=(|z i-c|+r)/2 with hρ
 obtain ⟨b,hb,hb1⟩:=ode_cut r a ha hpos ρ (by linarith) (by linarith)
 let Y:ℝ→U:=fun x=>Real.exp (gg b x)•f (Function.update z i (c+1*x))
 have hY:∀ x∈Metric.ball (0:ℝ) ρ,HasDerivWithinAt Y ((fun _=>0) x) (Metric.ball (0:ℝ) ρ) x:=by
   intro x hx
   rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
   have hxr:|x|< r:=by linarith
   have h2:HasDerivAt Y _ x:=((J81 hb.continuous x).exp).smul
     (J31 i z c x 1 (hf.differentiable (by simp) _))
   have h3:=heq (Function.update z i (c+1*x)) (by simpa using hxr)
   rw [show Function.update z i (c+1*x) i-c=x by simp] at h3
   refine HasDerivAt.hasDerivWithinAt ?_
   convert h2 using 1
   have h4:fderiv ℝ f (Function.update z i (c+1*x)) (Pi.single i 1)=
       -((a x)⁻¹*x)•f (Function.update z i (c+1*x)):=by
     have h5:=congrArg (fun u=>(a x)⁻¹•u) (eq_neg_of_add_eq_zero_right h3)
     simp only [smul_smul,inv_mul_cancel₀ (hpos x hxr).ne',one_smul,smul_neg] at h5
     rw [h5,neg_smul]
   rw [h4,hb1 x hx]
   module
 have h6:=(convex_ball (0:ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=0) hY
   (fun x _=>by simp) (x:=0) (y:=z i-c)
   (Metric.mem_ball_self (by linarith)) (by
     rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith)
 have h7:Y 0=0:=by simp [Y,h0]
 rw [zero_mul,h7,sub_zero,norm_le_zero_iff] at h6
 have h8:Y (z i-c)=Real.exp (gg b (z i-c))•f z:=by simp [Y]
 rw [h8] at h6
 exact (smul_eq_zero.1 h6).resolve_left (Real.exp_ne_zero _)
theorem ode_kernel (r:ℝ) (hr:0< r) (a:ℝ→ℝ) (ha:ContDiff ℝ ∞ a)
   (hpos:∀ s,|s|< r→0<a s) (hz:∀ s,r≤|s|→a s=0):
   ∃ u:ℝ→ℝ,ContDiff ℝ ∞ u∧u 0=1∧(∀ s,r≤|s|→u s=0)∧
     ∀ s,s*u s+a s*deriv u s=0:=by
 let χ:ContDiffBump (0:ℝ):=⟨r/4,r/2,by linarith,by linarith⟩
 have hχ:ContDiff ℝ ∞ (χ:ℝ→ℝ):=χ.contDiff
 have hχ':ContDiff ℝ ∞ (deriv (χ:ℝ→ℝ)):=(contDiff_infty_iff_deriv.1 hχ).2
 have hχ0:∀ s,r≤|s|→χ s=0:=fun s h=>χ.zero_of_le_dist (by
   rw [Real.dist_eq,sub_zero]; show r/2≤|s|; linarith)
 have hp:ContDiff ℝ ∞ (fun z:Fin 1→ℝ=>z 0):=by fun_prop
 obtain ⟨f,hf,hf0,hfe,hfc,-⟩:=ode_exists (0:Fin 1) 0 r hr a ha hpos hz
   (fun z=>z 0*χ (z 0)+a (z 0)*deriv (χ:ℝ→ℝ) (z 0))
   ((hp.mul (hχ.comp hp)).add ((ha.comp hp).mul (hχ'.comp hp)))
   (fun z h=>by
     rw [sub_zero] at h
     rw [hχ0 _ h,hz _ h,mul_zero,zero_mul,add_zero])
 have hl:∀ s:ℝ,HasDerivAt (fun s=>f (Function.update 0 0 (0+1*s)))
     ((1:ℝ)•fderiv ℝ f (Function.update 0 0 (0+1*s)) (Pi.single 0 1)) s:=fun s=>
   J31 0 0 0 s 1 (hf.differentiable (by simp) _)
 refine ⟨fun s=>χ s-f (Function.update 0 0 (0+1*s)),?_,?_,fun s hs=>?_,fun s=>?_⟩
 · exact hχ.sub (hf.comp (J64 0 contDiff_const (by fun_prop)))
 · have h1:χ 0=1:=χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by
     show 0≤ r/4; linarith))
   simp only
   rw [h1,hfc _ (by simp),sub_zero]
 · simp only
   rw [hχ0 s hs,hf0 _ (by simpa using hs),sub_zero]
 · have h1:HasDerivAt (χ:ℝ→ℝ) (deriv (χ:ℝ→ℝ) s) s:=
     (hχ.differentiable (by simp) s).hasDerivAt
   have h3:HasDerivAt (fun s=>χ s-f (Function.update 0 0 (0+1*s))) _ s:=h1.sub (hl s)
   rw [h3.deriv]
   have h2:=hfe (Function.update 0 0 (0+1*s))
   simp only [Function.update_self,zero_add,one_mul,sub_zero,smul_eq_mul,one_smul] at h2 ⊢
   linear_combination -h2
end KD
namespace KD
structure KDat (m:ℕ) where
 κ:ℕ
 hκ:κ≤ m
 ε:Fin m→ℝ
 hε:∀ i,ε i≠0
 c:Fin m→ℝ
 r:ℝ
 hr:0< r
 a:ℝ→ℝ
 ha:ContDiff ℝ ∞ a
 hpos:∀ s,|s|< r→0<a s
 hz:∀ s,r≤|s|→a s=0
section koszul
variable {m:ℕ} (D:KDat m) {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
 {U':Type} [NormedAddCommGroup U'] [NormedSpace ℝ U']
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
noncomputable def KDat.b (i:Fin m) (s:ℝ):ℝ:=if D.κ≤ i.val then D.a s else 0
noncomputable def KDat.A (i:Fin m) (F:(Fin m→ℝ)→U) (z:Fin m→ℝ):U:=
 D.ε i•((z i-D.c i)•F z+D.b i (z i-D.c i)•fderiv ℝ F z (Pi.single i 1))
def KDat.S (U:Type) [NormedAddCommGroup U] [NormedSpace ℝ U]:
   Submodule ℝ ((Fin m→ℝ)→U) where
 carrier:={F | ContDiff ℝ ∞ F∧∀ z,(∃ i,D.r≤|z i-D.c i|)→F z=0}
 add_mem':=fun {F G} hF hG=>⟨hF.1.add hG.1,fun z hz=>by
   simp [hF.2 z hz,hG.2 z hz]⟩
 zero_mem':=⟨contDiff_const,fun z _=>rfl⟩
 smul_mem':=fun t F hF=>⟨contDiff_const.smul hF.1,fun z hz=>by simp [hF.2 z hz]⟩
noncomputable def KDat.dK (F:(Fin m→ℝ)→W m V k) (z:Fin m→ℝ):W m V (k+1):=
 ∑ i,wedge (ContinuousLinearMap.proj i) (D.A i F z)
theorem KDat.b_smooth (i:Fin m):ContDiff ℝ ∞ (D.b i):=by
 unfold KDat.b
 split_ifs
 · exact D.ha
 · exact contDiff_const
theorem J7 {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (j:Fin m) (z:Fin m→ℝ):
   HasDerivAt (fun t=>F (Function.update z j t)) (fderiv ℝ F z (Pi.single j 1)) (z j):=by
 have h1:HasDerivAt (fun t=>Function.update z j t) (Pi.single j (1:ℝ)) (z j):=
   hasDerivAt_update z j (z j)
 have h2:HasFDerivAt F (fderiv ℝ F z) (Function.update z j (z j)):=by
   rw [Function.update_eq_self]
   exact (hF.differentiable (by simp) z).hasFDerivAt
 exact h2.comp_hasDerivAt (z j) h1
theorem J1 {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (j:Fin m) (z:Fin m→ℝ)
   {v:U} (h:HasDerivAt (fun t=>F (Function.update z j t)) v (z j)):
   fderiv ℝ F z (Pi.single j 1)=v:=(J7 hF j z).unique h
theorem J35 {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (j:Fin m) (z:Fin m→ℝ)
   (h:∀ t,F (Function.update z j t)=0):
   fderiv ℝ F z (Pi.single j 1)=0:=by
 refine J1 hF j z ?_
 simp only [h]
 exact hasDerivAt_const _ _
theorem D_smooth {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (j:Fin m):
   ContDiff ℝ ∞ (fun z=>fderiv ℝ F z (Pi.single j 1)):=
 (hF.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
theorem J14 (i:Fin m) (c:ℝ):ContDiff ℝ ∞ (fun z:Fin m→ℝ=>z i-c):=
 (contDiff_apply ℝ ℝ i).sub contDiff_const
theorem KDat.A_smooth {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (i:Fin m):
   ContDiff ℝ ∞ (D.A i F):=
 contDiff_const.smul (((J14 i _).smul hF).add
   (((D.b_smooth i).comp (J14 i _)).smul (D_smooth hF i)))
theorem KDat.A_mem {F:(Fin m→ℝ)→U} (hF:F∈D.S U) (i:Fin m):D.A i F∈D.S U:=by
 refine ⟨D.A_smooth hF.1 i,?_⟩
 rintro z ⟨l,hl⟩
 have h0:F z=0:=hF.2 z ⟨l,hl⟩
 unfold KDat.A
 rw [h0,smul_zero,zero_add]
 by_cases hli:l=i
 · subst hli
   have:D.b l (z l-D.c l)=0:=by
     unfold KDat.b
     split_ifs
     · exact D.hz _ hl
     · rfl
   rw [this,zero_smul,smul_zero]
 · rw [J35 hF.1 i z,smul_zero,smul_zero]
   intro t
   exact hF.2 _ ⟨l,by rwa [Function.update_of_ne hli]⟩
theorem D_comm {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (i j:Fin m) (z:Fin m→ℝ):
   fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single j 1)) z (Pi.single i 1)=
   fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single i 1)) z (Pi.single j 1):=by
 have hd:DifferentiableAt ℝ (fderiv ℝ F) z:=
   ((hF.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) z
 have hs:IsSymmSndFDerivAt ℝ F z:=
   (hF.contDiffAt).isSymmSndFDerivAt
     (by
       have h2:((2:ℕ∞):ℕ∞ω)≤((⊤:ℕ∞):ℕ∞ω):=WithTop.coe_le_coe.2 le_top
       rw [minSmoothness_of_isRCLikeNormedField]
       exact h2)
 have key:∀ v w:Fin m→ℝ,fderiv ℝ (fun z=>fderiv ℝ F z v) z w=
     fderiv ℝ (fderiv ℝ F) z w v:=by
   intro v w
   rw [fderiv_clm_apply hd (differentiableAt_const v)]
   simp
 rw [key,key]
 exact hs _ _
theorem KDat.D_A {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) {i j:Fin m} (hij:j≠i)
   (z:Fin m→ℝ):fderiv ℝ (D.A j F) z (Pi.single i 1)=
     D.ε j•((z j-D.c j)•fderiv ℝ F z (Pi.single i 1)+D.b j (z j-D.c j)•
       fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single j 1)) z (Pi.single i 1)):=by
 refine J1 (D.A_smooth hF j) i z ?_
 have h1:=J7 hF i z
 have h2:=J7 (D_smooth hF j) i z
 have:=((h1.const_smul (z j-D.c j)).add (h2.const_smul (D.b j (z j-D.c j)))).const_smul
   (D.ε j)
 refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>?_)
 simp [KDat.A,Function.update_of_ne hij]
theorem KDat.A_comm {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (i j:Fin m):
   D.A i (D.A j F)=D.A j (D.A i F):=by
 by_cases hij:i=j
 · rw [hij]
 funext z
 change D.ε i•((z i-D.c i)•D.A j F z+D.b i (z i-D.c i)•
   fderiv ℝ (D.A j F) z (Pi.single i 1))=D.ε j•((z j-D.c j)•D.A i F z+
   D.b j (z j-D.c j)•fderiv ℝ (D.A i F) z (Pi.single j 1))
 rw [D.D_A hF (Ne.symm hij),D.D_A hF hij,D_comm hF i j]
 unfold KDat.A
 module
theorem KDat.A_clm {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (T:U →L[ℝ] U') (i:Fin m):
   D.A i (fun z=>T (F z))=fun z=>T (D.A i F z):=by
 funext z
 have:fderiv ℝ (fun z=>T (F z)) z (Pi.single i 1)=T (fderiv ℝ F z (Pi.single i 1)):=by
   refine J1 (T.contDiff.comp hF) i z ?_
   exact T.hasFDerivAt.comp_hasDerivAt (z i) (J7 hF i z)
 simp only [KDat.A,this,map_smul,map_add]
theorem KDat.A_add {F G:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
   (i:Fin m):D.A i (F+G)=D.A i F+D.A i G:=by
 funext z
 have:fderiv ℝ (F+G) z (Pi.single i 1)=fderiv ℝ F z (Pi.single i 1)+
     fderiv ℝ G z (Pi.single i 1):=
   J1 (hF.add hG) i z ((J7 hF i z).add (J7 hG i z))
 simp only [KDat.A,this,Pi.add_apply]
 module
theorem KDat.A_smul {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (t:ℝ)
   (i:Fin m):D.A i (t•F)=t•D.A i F:=by
 funext z
 have:fderiv ℝ (t•F) z (Pi.single i 1)=t•fderiv ℝ F z (Pi.single i 1):=
   J1 (contDiff_const.smul hF) i z ((J7 hF i z).const_smul t)
 simp only [KDat.A,this,Pi.smul_apply]
 module
theorem KDat.A_sum {ι:Type} (s:Finset ι) (F:ι→(Fin m→ℝ)→U)
   (hF:∀ l,ContDiff ℝ ∞ (F l)) (i:Fin m):
   D.A i (fun z=>∑ l∈s,F l z)=fun z=>∑ l∈s,D.A i (F l) z:=by
 funext z
 have:fderiv ℝ (fun z=>∑ l∈s,F l z) z (Pi.single i 1)=
     ∑ l∈s,fderiv ℝ (F l) z (Pi.single i 1):=
   J1 (ContDiff.sum fun l _=>hF l) i z
     (HasDerivAt.fun_sum fun l _=>J7 (hF l) i z)
 simp only [KDat.A,this,Finset.smul_sum,←Finset.sum_add_distrib]
theorem J47 (θ:(Fin m→ℝ) →L[ℝ] ℝ) {F:(Fin m→ℝ)→W m V k}
   (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (fun z=>wedge θ (F z)):=
 (wedgeL (m:=m) (V:=V) (k:=k) θ).contDiff.comp hF
theorem J20 {x:U} (h:x = -x):x=0:=by
 have h2:(2:ℝ)•x=0:=by
   rw [two_smul]
   nth_rewrite 2 [h]
   exact add_neg_cancel x
 exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
theorem KDat.dK_smooth {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F):
   ContDiff ℝ ∞ (D.dK F):=by
 unfold KDat.dK
 exact ContDiff.sum fun i _=>J47 _ (D.A_smooth hF i)
theorem J13 (θ:(Fin m→ℝ) →L[ℝ] ℝ):wedge θ (0:W m V k)=0:=
 (wedgeL θ).map_zero
theorem KDat.dK_mem {F:(Fin m→ℝ)→W m V k} (hF:F∈D.S (W m V k)):
   D.dK F∈D.S (W m V (k+1)):=by
 refine ⟨D.dK_smooth hF.1,fun z hz=>?_⟩
 unfold KDat.dK
 refine Finset.sum_eq_zero fun i _=>?_
 rw [(D.A_mem hF i).2 z hz,J13]
theorem KDat.A_dK {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F) (j:Fin m):
   D.A j (D.dK F)=D.dK (D.A j F):=by
 unfold KDat.dK
 rw [D.A_sum Finset.univ (fun i z=>wedge (ContinuousLinearMap.proj i) (D.A i F z))
   (fun i=>J47 _ (D.A_smooth hF i))]
 funext z
 refine Finset.sum_congr rfl fun i _=>?_
 rw [D.A_comm hF i j]
 exact congrFun (D.A_clm (D.A_smooth hF i) (wedgeL (ContinuousLinearMap.proj i)) j) z
theorem KDat.dK_dK {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F):D.dK (D.dK F)=0:=by
 funext z
 have h:D.dK (D.dK F) z=∑ i,∑ j,wedge (ContinuousLinearMap.proj i)
     (wedge (ContinuousLinearMap.proj j) (D.A i (D.A j F) z)):=by
   change ∑ i,wedge (ContinuousLinearMap.proj i) (D.A i (D.dK F) z)=_
   refine Finset.sum_congr rfl fun i _=>?_
   rw [D.A_dK hF i]
   change wedgeL _ (∑ j,wedge (ContinuousLinearMap.proj j) (D.A j (D.A i F) z))=_
   rw [_root_.map_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   rw [D.A_comm hF j i]
   rfl
 have h2:D.dK (D.dK F) z =-D.dK (D.dK F) z:=by
   conv_lhs=>rw [h,Finset.sum_comm]
   rw [h,←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun i _=>?_
   rw [←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun j _=>?_
   rw [J51,D.A_comm hF i j]
 exact J20 h2
theorem KDat.dK_add {F G:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
   D.dK (F+G)=D.dK F+D.dK G:=by
 funext z
 simp only [KDat.dK,D.A_add hF hG,Pi.add_apply,J32,Finset.sum_add_distrib]
theorem KDat.dK_smul {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F) (t:ℝ):
   D.dK (t•F)=t•D.dK F:=by
 funext z
 simp only [KDat.dK,D.A_smul hF,Pi.smul_apply,J6,Finset.smul_sum]
theorem KDat.dK_zero:D.dK (0:(Fin m→ℝ)→W m V k)=0:=by
 have:=D.dK_smul (F:=(0:(Fin m→ℝ)→W m V k)) contDiff_const 0
 simpa using this
theorem KDat.cartan {F:(Fin m→ℝ)→W m V (k+1)} (hF:ContDiff ℝ ∞ F) (j:Fin m)
   (z:Fin m→ℝ):contr (Pi.single j 1) (D.dK F z)+
     D.dK (fun z=>contr (Pi.single j 1) (F z)) z=D.A j F z:=by
 have h1:contr (Pi.single j 1) (D.dK F z)=∑ i,contr (Pi.single j 1)
     (wedge (ContinuousLinearMap.proj i) (D.A i F z)):=_root_.map_sum (contrL (Pi.single j 1)) _ _
 have h2:D.dK (fun z=>contr (Pi.single j 1) (F z)) z=∑ i,
     wedge (ContinuousLinearMap.proj i) (contr (Pi.single j 1) (D.A i F z)):=by
   unfold KDat.dK
   refine Finset.sum_congr rfl fun i _=>?_
   have:=congrFun (D.A_clm hF (contrL (Pi.single j 1)) i) z
   exact congrArg _ this
 rw [h1,h2,←Finset.sum_add_distrib]
 simp only [J26]
 rw [Finset.sum_eq_single j]
 · simp
 · intro i _ hij
   simp [Pi.single_eq_of_ne hij]
 · simp
theorem J40 (u v:Fin m→ℝ) (w:W m V (k+2)):
   contr u (contr v w) =-contr v (contr u w):=by
 ext x
 rw [ContinuousAlternatingMap.neg_apply,J10,J10,J10,J10]
 have h:=w.toAlternatingMap.map_swap (Matrix.vecCons u (Matrix.vecCons v x))
   (i:=(0:Fin (k+2))) (j:=1) (by simp)
 have e:(Matrix.vecCons u (Matrix.vecCons v x))∘Equiv.swap (0:Fin (k+2)) 1=
     Matrix.vecCons v (Matrix.vecCons u x):=by
   funext l
   refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun l=>?_) l) l
   · simp
   · simp
   · have h1:(l.succ.succ:Fin (k+2))≠0:=Fin.succ_ne_zero _
     have h2:(l.succ.succ:Fin (k+2))≠1:=by
       intro h; exact Fin.succ_ne_zero l (Fin.succ_injective _ h)
     rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h1 h2]
     simp
 rw [e] at h
 exact h
theorem J42 {v:Fin m→ℝ} {w:W m V (k+1)} (h:contr v w=0)
   (x:Fin (k+1)→Fin m→ℝ) (l:Fin (k+1)) (hl:x l=v):w x=0:=by
 by_cases h0:l=0
 · subst h0
   have:w x=contr v w (Matrix.vecTail x):=by
     rw [J10,←hl]; congr 1; exact (Matrix.cons_head_tail x).symm
   rw [this,h]; rfl
 · have hs:=w.toAlternatingMap.map_swap x (i:=0) (j:=l) (Ne.symm h0)
   have:w (x∘Equiv.swap 0 l)=0:=by
     have e:w (x∘Equiv.swap 0 l)=
         contr v w (Matrix.vecTail (x∘Equiv.swap 0 l)):=by
       rw [J10]; congr 1
       have:v=Matrix.vecHead (x∘Equiv.swap 0 l):=by simp [Matrix.vecHead,hl]
       rw [this]; exact (Matrix.cons_head_tail _).symm
     rw [e,h]; rfl
   have h3:w (x∘Equiv.swap 0 l) =-w x:=hs
   rw [this] at h3
   exact neg_eq_zero.mp h3.symm
def fr (m κ:ℕ) (hκ:κ≤ m) (l:Fin κ):Fin m→ℝ:=Pi.single (Fin.castLE hκ l) 1
theorem J61 {w:W m V k} (h:∀ σ:Fin k→Fin m,Function.Injective σ→
   w (fun l=>Pi.single (σ l) 1)=0):w=0:=by
 have:w.toAlternatingMap=0:=by
   refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin m)) fun σ hσ=>?_
   simpa using h σ hσ
 ext x
 exact congrArg (fun f=>f x) this
theorem J69 {κ:ℕ} {w:W m V (k+1)} (hk:κ<k+1)
   (h:∀ j:Fin m,κ≤j.val→ contr (Pi.single j 1) w=0):w=0:=by
 refine J61 fun σ hσ=>?_
 by_cases hl:∃ l,κ≤(σ l).val
 · obtain ⟨l,hl⟩:=hl
   exact J42 (h _ hl) _ l rfl
 · push Not at hl
   have:=Fintype.card_le_of_injective (fun l=>(⟨(σ l).val,hl l⟩:Fin κ))
     (fun a b hab=>hσ (Fin.ext (by simpa using hab)))
   simp at this
   omega
theorem J122 {κ:ℕ} (hκ:κ≤ m) {w:W m V k} (hk:k<κ)
   (h:∀ i:Fin m,i.val<κ→wedge (ContinuousLinearMap.proj i) w=0):w=0:=by
 refine J61 fun σ hσ=>?_
 obtain ⟨i,hi⟩:∃ i:Fin κ,∀ l,σ l≠Fin.castLE hκ i:=by
   by_contra hcon
   push Not at hcon
   choose g hg using hcon
   have:=Fintype.card_le_of_injective g (fun a b hab=>by
     have:Fin.castLE hκ a=Fin.castLE hκ b:=by rw [←hg a,←hg b,hab]
     exact Fin.castLE_injective hκ this)
   simp at this
   omega
 have h1:=congrArg (fun f=>f (Matrix.vecCons (Pi.single (Fin.castLE hκ i) 1)
   (fun l=>Pi.single (σ l) (1:ℝ)))) (h (Fin.castLE hκ i) i.2)
 simp only [J4,Fin.sum_univ_succ] at h1
 have h2:∀ l,(Pi.single (σ l) (1:ℝ):Fin m→ℝ) (Fin.castLE hκ i)=0:=fun l=>
   Pi.single_eq_of_ne (Ne.symm (hi l)) _
 simp [h2] at h1
 convert h1 using 2
theorem J111 {κ:ℕ} (hκ:κ≤ m) {w:W m V κ}
   (h:∀ j:Fin m,κ≤j.val→∀ x:Fin κ→Fin m→ℝ,∀ l,x l=Pi.single j 1→w x=0)
   (h0:w (fr m κ hκ)=0):w=0:=by
 refine J61 fun σ hσ=>?_
 by_cases hl:∃ l,κ≤(σ l).val
 · obtain ⟨l,hl⟩:=hl
   exact h _ hl _ l rfl
 · push Not at hl
   have hinj:Function.Injective (fun l=>(⟨(σ l).val,hl l⟩:Fin κ)):=
     fun a b hab=>hσ (Fin.ext (by simpa using hab))
   let e:Equiv.Perm (Fin κ):=Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
   have h1:=w.toAlternatingMap.map_perm (fr m κ hκ) e
   have h2:(fun l=>Pi.single (σ l) (1:ℝ))=fun l=>fr m κ hκ (e l):=rfl
   rw [h2]
   refine Eq.trans h1 ?_
   have h3:w.toAlternatingMap (fr m κ hκ)=0:=h0
   rw [h3,smul_zero]
instance finW [FiniteDimensional ℝ V]:FiniteDimensional ℝ (W m V k):=by
 let T:W m V k →ₗ[ℝ] MultilinearMap ℝ (fun _:Fin k=>Fin m→ℝ) V:=
   { toFun:=fun w=>w.toAlternatingMap.toMultilinearMap
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
 exact Module.Finite.of_injective T (fun w w' h=>by
   ext x
   exact congrArg (fun f=>f x) h)
theorem exists_vol {κ:ℕ} (hκ:κ≤ m) (v:V):∃ w:W m V κ,w (fr m κ hκ)=v∧
   ∀ j:Fin m,κ≤j.val→∀ x:Fin κ→Fin m→ℝ,∀ l,x l=Pi.single j 1→w x=0:=by
 let P:(Fin m→ℝ) →ₗ[ℝ] (Fin κ→ℝ):=LinearMap.funLeft ℝ ℝ (Fin.castLE hκ)
 let f:(Fin m→ℝ) [⋀^Fin κ]→ₗ[ℝ] V:=
   ((LinearMap.toSpanSingleton ℝ V v).compAlternatingMap
     ((Matrix.detRowAlternating (n:=Fin κ) (R:=ℝ)).compLinearMap P))
 have hf:∀ x,f x=Matrix.det (fun a b=>x a (Fin.castLE hκ b))•v:=fun x=>rfl
 have hc:Continuous f:=by
   have:(f:(Fin κ→Fin m→ℝ)→V)=
     fun x=>Matrix.det (fun a b=>x a (Fin.castLE hκ b))•v:=funext hf
   rw [this]
   refine Continuous.smul (Continuous.matrix_det ?_) continuous_const
   fun_prop
 refine ⟨{ f with cont:=hc },?_,?_⟩
 · change f _=v
   rw [hf]
   have:(fun a b=>fr m κ hκ a (Fin.castLE hκ b))=(1:Matrix (Fin κ) (Fin κ) ℝ):=by
     funext a b
     simp [fr,Matrix.one_apply,Pi.single_apply,eq_comm]
   rw [this]; simp
 · intro j hj x l hl
   change f x=0
   have h0:Matrix.det (Matrix.of fun a b=>x a (Fin.castLE hκ b))=0:=by
     refine Matrix.det_eq_zero_of_row_eq_zero l fun b=>?_
     rw [Matrix.of_apply,hl]
     refine Pi.single_eq_of_ne ?_ _
     intro h
     have:=congrArg Fin.val h
     simp at this
     omega
   exact (hf x).trans ((congrArg (fun t:ℝ=>t•v) h0).trans (zero_smul _ _))
theorem KDat.clm_mem {F:(Fin m→ℝ)→U} (hF:F∈D.S U) (T:U →L[ℝ] U'):
   (fun z=>T (F z))∈D.S U':=
 ⟨T.contDiff.comp hF.1,fun z hz=>by
   change T (F z)=0
   rw [hF.2 z hz,_root_.map_zero]⟩
theorem KDat.b_eq {i:Fin m} (hi:D.κ≤ i.val) (s:ℝ):D.b i s=D.a s:=if_pos hi
theorem KDat.b_zero {i:Fin m} (hi:i.val<D.κ) (s:ℝ):D.b i s=0:=
 if_neg (not_le.mpr hi)
theorem KDat.A_unique [FiniteDimensional ℝ U] {i:Fin m} (hi:D.κ≤ i.val)
   {g:(Fin m→ℝ)→U} (hg:g∈D.S U) (h:D.A i g=0) (h0:∀ z,z i=D.c i→ g z=0):
   g=0:=by
 funext z
 by_cases hz:D.r≤|z i-D.c i|
 · exact hg.2 z ⟨i,hz⟩
 · refine ode_unique i (D.c i) D.r D.a D.ha D.hpos g hg.1 (fun z _=>?_) h0 z (not_le.mp hz)
   have:=congrFun h z
   unfold KDat.A at this
   rw [D.b_eq hi] at this
   exact (smul_eq_zero.mp this).resolve_left (D.hε i)
def KDat.N1 (j:Fin m) (F:(Fin m→ℝ)→W m V (k+1)):Prop:=
 D.A j F=0∧∀ z,contr (Pi.single j 1) (F z)=0
theorem KDat.step1 [FiniteDimensional ℝ V] {F:(Fin m→ℝ)→W m V (k+1)}
   (hF:F∈D.S (W m V (k+1))) (hd:D.dK F=0) {i:Fin m} (hi:D.κ≤ i.val):
   ∃ G∈D.S (W m V k),∃ F'∈D.S (W m V (k+1)),F=F'+D.dK G∧D.dK F'=0∧
     D.N1 i F'∧∀ j:Fin m,D.κ≤j.val→D.N1 j F→D.N1 j F':=by
 obtain ⟨f,hf1,hf2,hf3,hf4,hf5⟩:=ode_exists i (D.c i) D.r D.hr D.a D.ha D.hpos D.hz
   ((D.ε i)⁻¹•F) (contDiff_const.smul hF.1) (fun z hz=>by simp [hF.2 z ⟨i,hz⟩])
 have hfS:f∈D.S (W m V (k+1)):=by
   refine ⟨hf1,?_⟩
   rintro z ⟨l,hl⟩
   by_cases hli:l=i
   · subst hli; exact hf2 z hl
   · refine hf5 z fun s=>?_
     have:F (Function.update z i s)=0:=
       hF.2 _ ⟨l,by rwa [Function.update_of_ne hli]⟩
     simp [this]
 have hAf:D.A i f=F:=by
   funext z
   unfold KDat.A
   rw [D.b_eq hi,hf3 z,Pi.smul_apply,smul_smul,mul_inv_cancel₀ (D.hε i),one_smul]
 have hGS:(fun z=>contr (Pi.single i 1) (f z))∈D.S (W m V k):=
   D.clm_mem hfS (contrL (Pi.single i 1))
 have hHS:=D.dK_mem hfS
 have hF'S:(fun z=>contr (Pi.single i 1) (D.dK f z))∈D.S (W m V (k+1)):=
   D.clm_mem hHS (contrL (Pi.single i 1))
 have hFe:F=(fun z=>contr (Pi.single i 1) (D.dK f z))+
     D.dK (fun z=>contr (Pi.single i 1) (f z)):=by
   funext z
   rw [Pi.add_apply,D.cartan hf1 i z,hAf]
 have hAF':∀ j,D.A j (fun z=>contr (Pi.single i 1) (D.dK f z))=
     fun z=>contr (Pi.single i 1) (D.dK (D.A j f) z):=by
   intro j
   rw [←D.A_dK hf1 j]
   exact D.A_clm hHS.1 (contrL (Pi.single i 1)) j
 refine ⟨_,hGS,_,hF'S,hFe,?_,⟨?_,?_⟩,?_⟩
 · have h:=hd
   rw [hFe,D.dK_add hF'S.1 (D.dK_smooth hGS.1),D.dK_dK hGS.1,add_zero] at h
   exact h
 · rw [hAF',hAf,hd]
   funext z
   exact (contrL (Pi.single i 1)).map_zero
 · intro z
   exact J20 (J40 (Pi.single i 1) (Pi.single i 1) (D.dK f z))
 · intro j hj hN
   by_cases hij:j=i
   · subst hij
     refine ⟨?_,?_⟩
     · rw [hAF',hAf,hd]
       funext z
       exact (contrL (Pi.single j 1)).map_zero
     · intro z
       exact J20 (J40 (Pi.single j 1) (Pi.single j 1) (D.dK f z))
   have h1:D.A j f=0:=by
     refine D.A_unique hi (D.A_mem hfS j) ?_ ?_
     · rw [D.A_comm hf1 i j,hAf,hN.1]
     · intro z hz
       unfold KDat.A
       rw [hf4 z hz,J35 hf1 j z]
       · simp
       · intro t
         exact hf4 _ (by rwa [Function.update_of_ne (Ne.symm hij)])
   have h2:(fun z=>contr (Pi.single j 1) (f z))=0:=by
     refine D.A_unique hi (D.clm_mem hfS (contrL (Pi.single j 1))) ?_ ?_
     · refine (D.A_clm hf1 (contrL (Pi.single j 1)) i).trans ?_
       rw [hAf]
       funext z
       exact hN.2 z
     · intro z hz
       rw [hf4 z hz]
       exact (contrL (Pi.single j 1)).map_zero
   refine ⟨?_,?_⟩
   · rw [hAF',h1,D.dK_zero]
     funext z
     exact (contrL (Pi.single i 1)).map_zero
   · intro z
     have h3:=D.cartan hf1 j z
     rw [h1,h2,D.dK_zero,Pi.zero_apply,add_zero] at h3
     rw [J40,h3]
     exact neg_eq_zero.mpr ((contrL (Pi.single i 1)).map_zero)
theorem KDat.phase1 [FiniteDimensional ℝ V] {F:(Fin m→ℝ)→W m V (k+1)}
   (hF:F∈D.S (W m V (k+1))) (hd:D.dK F=0) (n:ℕ):
   ∃ G∈D.S (W m V k),∃ F'∈D.S (W m V (k+1)),F=F'+D.dK G∧D.dK F'=0∧
     ∀ j:Fin m,D.κ≤j.val→j.val<n→D.N1 j F':=by
 induction n with
 | zero=>exact ⟨0,Submodule.zero_mem _,F,hF,by rw [D.dK_zero,add_zero],hd,
     fun j _ h=>absurd h (Nat.not_lt_zero _)⟩
 | succ n ih=>
   obtain ⟨G,hG,F',hF',he,hd',hN⟩:=ih
   by_cases hn:D.κ≤n∧n< m
   · obtain ⟨G2,hG2,F2,hF2,he2,hd2,hNi,hNj⟩:=D.step1 hF' hd' (i:=⟨n,hn.2⟩) hn.1
     refine ⟨G2+G,Submodule.add_mem _ hG2 hG,F2,hF2,?_,hd2,?_⟩
     · rw [D.dK_add hG2.1 hG.1,←add_assoc,←he2,he]
     · intro j hj hjn
       by_cases hjn':j.val=n
       · have:j=⟨n,hn.2⟩:=Fin.ext hjn'
         rw [this]; exact hNi
       · exact hNj j hj (hN j hj (by omega))
   · refine ⟨G,hG,F',hF',he,hd',fun j hj hjn=>hN j hj ?_⟩
     have:=j.2
     by_contra hcon
     exact hn ⟨by omega,by omega⟩
def KDat.P (u:ℝ→ℝ) (j:Fin m) (F:(Fin m→ℝ)→U) (z:Fin m→ℝ):U:=
 u (z j-D.c j)•F (Function.update z j (D.c j))
theorem J138 (j:Fin m) (t:ℝ):
   ContDiff ℝ ∞ (fun z:Fin m→ℝ=>Function.update z j t):=by
 refine contDiff_pi.2 fun l=>?_
 by_cases h:l=j
 · subst h; simpa using contDiff_const
 · simp only [Function.update_of_ne h]
   exact contDiff_apply ℝ ℝ l
theorem KDat.P_smooth {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) (j:Fin m) {F:(Fin m→ℝ)→U}
   (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (D.P u j F):=
 (hu.comp (J14 j _)).smul (hF.comp (J138 j _))
theorem KDat.P_mem {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) (hu0:∀ s,D.r≤|s|→u s=0)
   (j:Fin m) {F:(Fin m→ℝ)→U} (hF:F∈D.S U):D.P u j F∈D.S U:=by
 refine ⟨D.P_smooth hu j hF.1,?_⟩
 rintro z ⟨l,hl⟩
 unfold KDat.P
 by_cases h:l=j
 · subst h; rw [hu0 _ hl,zero_smul]
 · rw [hF.2 (Function.update z j (D.c j)) ⟨l,by rwa [Function.update_of_ne h]⟩,smul_zero]
theorem KDat.A_P_ne {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) {i j:Fin m} (hij:i≠j)
   {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F):D.A j (D.P u i F)=D.P u i (D.A j F):=by
 funext z
 have h:fderiv ℝ (D.P u i F) z (Pi.single j 1)=u (z i-D.c i)•
     fderiv ℝ F (Function.update z i (D.c i)) (Pi.single j 1):=by
   refine J1 (D.P_smooth hu i hF) j z ?_
   have h1:=(J7 hF j (Function.update z i (D.c i))).const_smul (u (z i-D.c i))
   rw [Function.update_of_ne (Ne.symm hij)] at h1
   refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>?_)
   simp only [KDat.P,Function.update_of_ne hij,Pi.smul_apply]
   rw [Function.update_comm hij]
 unfold KDat.A
 rw [h]
 simp only [KDat.P,Function.update_of_ne (Ne.symm hij)]
 module
theorem KDat.A_P_self {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u)
   (hk:∀ s,s*u s+D.a s*deriv u s=0) {j:Fin m} (hj:D.κ≤j.val)
   {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F):D.A j (D.P u j F)=0:=by
 funext z
 have h:fderiv ℝ (D.P u j F) z (Pi.single j 1)=deriv u (z j-D.c j)•
     F (Function.update z j (D.c j)):=by
   refine J1 (D.P_smooth hu j hF) j z ?_
   have h1:HasDerivAt u (deriv u (z j-D.c j)) (z j-D.c j):=
     (hu.differentiable (by simp) _).hasDerivAt
   have h2:=(h1.comp_sub_const (z j) (D.c j)).smul_const (F (Function.update z j (D.c j)))
   refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>?_)
   simp [KDat.P]
 unfold KDat.A
 rw [h,D.b_eq hj]
 simp only [KDat.P,smul_smul,←add_smul,hk,zero_smul,smul_zero,Pi.zero_apply]
theorem J103 {G:(Fin m→ℝ)→U} (hG:ContDiff ℝ ∞ G) (t:ℝ):
   ContDiff ℝ ∞ (t•G):=contDiff_const.smul hG
theorem KDat.A_sub {F G:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
   (i:Fin m):D.A i (F-G)=D.A i F-D.A i G:=by
 have h:F-G=F+(-1:ℝ)•G:=by
   funext z
   simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
   module
 rw [h,D.A_add hF (J103 hG _),D.A_smul hG]
 funext z
 simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
 module
theorem KDat.dK_sub {F G:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
   D.dK (F-G)=D.dK F-D.dK G:=by
 have h:F-G=F+(-1:ℝ)•G:=by
   funext z
   simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
   module
 rw [h,D.dK_add hF (J103 hG _),D.dK_smul hG]
 funext z
 simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
 module
theorem KDat.eq_P [FiniteDimensional ℝ U] {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) (hu1:u 0=1)
   (hu0:∀ s,D.r≤|s|→u s=0)
   (hk:∀ s,s*u s+D.a s*deriv u s=0) {j:Fin m} (hj:D.κ≤j.val)
   {F:(Fin m→ℝ)→U} (hF:F∈D.S U) (h:D.A j F=0):F=D.P u j F:=by
 refine sub_eq_zero.mp (D.A_unique hj (Submodule.sub_mem _ hF (D.P_mem hu hu0 j hF)) ?_ ?_)
 · rw [D.A_sub hF.1 (D.P_smooth hu j hF.1),h,D.A_P_self hu hk hj hF.1,sub_zero]
 · intro z hz
   have:Function.update z j (D.c j)=z:=by rw [←hz,Function.update_eq_self]
   simp [KDat.P,this,hz,hu1]
theorem J173 {g:ℝ→U} (hg:Continuous g) {c:ℝ} (h:∀ t,(t-c)•g t=0) (t:ℝ):
   g t=0:=by
 have h1:∀ t,t≠c→ g t=0:=fun t ht=>
   (smul_eq_zero.mp (h t)).resolve_left (sub_ne_zero.mpr ht)
 have h2:g=fun _=>0:=by
   refine Continuous.ext_on (dense_compl_singleton c) hg continuous_const fun t ht=>h1 t ht
 rw [h2]
theorem J131 {f:(Fin m→ℝ)→U} (hf:Continuous f) (i:Fin m) (c:ℝ) (z:Fin m→ℝ)
   (h:∀ t,(t-c)•f (Function.update z i t)=0):f z=0:=by
 have:=J173 (g:=fun t=>f (Function.update z i t))
   (hf.comp (continuous_const.update i continuous_id)) h (z i)
 simpa using this
theorem KDat.A_inj {i:Fin m} (hi:i.val<D.κ) {f:(Fin m→ℝ)→U} (hf:Continuous f)
   (h:D.A i f=0):f=0:=by
 funext z
 refine J131 hf i (D.c i) z fun t=>?_
 have:=congrFun h (Function.update z i t)
 unfold KDat.A at this
 rw [D.b_zero hi,zero_smul,add_zero,Function.update_self] at this
 exact (smul_eq_zero.mp this).resolve_left (D.hε i)
theorem KDat.A_center {i:Fin m} (hi:i.val<D.κ) (f:(Fin m→ℝ)→U) {z:Fin m→ℝ}
   (hz:z i=D.c i):D.A i f z=0:=by
 unfold KDat.A
 rw [D.b_zero hi,hz]
 simp
theorem KDat.dK_P {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) {i:Fin m} (hi:i.val<D.κ)
   {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F) (hd:D.dK F=0) (z:Fin m→ℝ):
   D.dK (D.P u i F) z=wedge (ContinuousLinearMap.proj i) (D.A i (D.P u i F) z):=by
 have h1:∀ j,j≠i→wedge (ContinuousLinearMap.proj j) (D.A j (D.P u i F) z)=
     u (z i-D.c i)•wedge (ContinuousLinearMap.proj j)
       (D.A j F (Function.update z i (D.c i))):=by
   intro j hj
   rw [D.A_P_ne hu (Ne.symm hj) hF,←J6]
   rfl
 have h2:D.A i F (Function.update z i (D.c i))=0:=D.A_center hi F (by simp)
 have h3:∑ j∈Finset.univ.erase i,wedge (ContinuousLinearMap.proj j)
     (D.A j F (Function.update z i (D.c i)))=0:=by
   have h4:D.dK F (Function.update z i (D.c i))=0:=by rw [hd]; rfl
   unfold KDat.dK at h4
   rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),h2,J13,zero_add] at h4
   exact h4
 change ∑ j,wedge (ContinuousLinearMap.proj j) (D.A j (D.P u i F) z)=_
 rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),
   Finset.sum_congr rfl fun j hj=>h1 j (Finset.ne_of_mem_erase hj),←Finset.smul_sum,h3,
   smul_zero,add_zero]
noncomputable def KDat.Q (u:ℝ→ℝ) (i:Fin m) (F:(Fin m→ℝ)→W m V (k+1)) (z:Fin m→ℝ):
   W m V (k+1):=
 wedge (ContinuousLinearMap.proj i) (contr (Pi.single i 1) (D.P u i F z))
theorem KDat.Q_mem {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) (hu0:∀ s,D.r≤|s|→u s=0)
   (i:Fin m) {F:(Fin m→ℝ)→W m V (k+1)} (hF:F∈D.S (W m V (k+1))):
   D.Q u i F∈D.S (W m V (k+1)):=
 D.clm_mem (D.clm_mem (D.P_mem hu hu0 i hF) (contrL (Pi.single i 1)))
   (wedgeL (ContinuousLinearMap.proj i))
theorem J70 (i:Fin m):
   (ContinuousLinearMap.proj i:(Fin m→ℝ) →L[ℝ] ℝ) (Pi.single i 1)=1:=by simp
theorem J39 {i j:Fin m} (h:i≠j):
   (ContinuousLinearMap.proj i:(Fin m→ℝ) →L[ℝ] ℝ) (Pi.single j 1)=0:=by
 simp [Pi.single_eq_of_ne h]
theorem KDat.step2 [FiniteDimensional ℝ V] {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) (hu1:u 0=1)
   (hu0:∀ s,D.r≤|s|→u s=0) {F:(Fin m→ℝ)→W m V (k+1)}
   (hF:F∈D.S (W m V (k+1))) (hd:D.dK F=0) {i:Fin m} (hi:i.val<D.κ):
   ∃ G∈D.S (W m V k),F=D.Q u i F+D.dK G:=by
 have hP:=D.P_mem hu hu0 i hF
 have hQ:=D.Q_mem hu hu0 i hF
 obtain ⟨f,hf1,hf2⟩:=hadamard i (D.c i) ((D.ε i)⁻¹•(F-D.P u i F))
   (contDiff_const.smul (hF.1.sub hP.1)) (fun z hz=>by
     have:Function.update z i (D.c i)=z:=by rw [←hz,Function.update_eq_self]
     simp [KDat.P,this,hz,hu1])
 have hAf:D.A i f=F-D.P u i F:=by
   funext z
   unfold KDat.A
   rw [D.b_zero hi,zero_smul,add_zero,←hf2 z,Pi.smul_apply,smul_smul,
     mul_inv_cancel₀ (D.hε i),one_smul]
 have hfS:f∈D.S (W m V (k+1)):=by
   refine ⟨hf1,?_⟩
   rintro z ⟨l,hl⟩
   have hR:=Submodule.sub_mem _ hF hP
   by_cases hli:l=i
   · subst hli
     have h1:=hf2 z
     rw [Pi.smul_apply,hR.2 z ⟨l,hl⟩,smul_zero] at h1
     refine (smul_eq_zero.mp h1.symm).resolve_left fun h0=>?_
     rw [h0,abs_zero] at hl
     exact absurd D.hr (not_lt.mpr hl)
   · refine J131 hf1.continuous i (D.c i) z fun t=>?_
     have h1:=hf2 (Function.update z i t)
     rw [Pi.smul_apply,hR.2 _ ⟨l,by rwa [Function.update_of_ne hli]⟩,smul_zero,
       Function.update_self] at h1
     exact h1.symm
 have hG:(fun z=>contr (Pi.single i 1) (f z))∈D.S (W m V k):=
   D.clm_mem hfS (contrL (Pi.single i 1))
 refine ⟨_,hG,?_⟩
 have hE:F-D.Q u i F-D.dK (fun z=>contr (Pi.single i 1) (f z))=0:=by
   have hFQ:ContDiff ℝ ∞ (F-D.Q u i F):=hF.1.sub hQ.1
   refine D.A_inj hi (hFQ.sub (D.dK_smooth hG.1)).continuous ?_
   rw [D.A_sub hFQ (D.dK_smooth hG.1),D.A_sub hF.1 hQ.1,D.A_dK hG.1]
   have h1:D.A i (fun z=>contr (Pi.single i 1) (f z))=
       (fun z=>contr (Pi.single i 1) (F z))-fun z=>contr (Pi.single i 1) (D.P u i F z):=by
     refine (D.A_clm hf1 (contrL (Pi.single i 1)) i).trans ?_
     rw [hAf]
     funext z
     exact map_sub (contrL (Pi.single i 1)) _ _
   have h2:D.A i (D.Q u i F)=fun z=>wedge (ContinuousLinearMap.proj i)
       (contr (Pi.single i 1) (D.A i (D.P u i F) z)):=by
     have h3:D.A i (fun z=>contr (Pi.single i 1) (D.P u i F z))=
         fun z=>contr (Pi.single i 1) (D.A i (D.P u i F) z):=
       D.A_clm hP.1 (contrL (Pi.single i 1)) i
     refine (D.A_clm (D.clm_mem hP (contrL (Pi.single i 1))).1
       (wedgeL (ContinuousLinearMap.proj i)) i).trans ?_
     funext z
     exact congrArg (wedge (ContinuousLinearMap.proj i)) (congrFun h3 z)
   have hcF:ContDiff ℝ ∞ (fun z=>contr (Pi.single i 1) (F z)):=
     (D.clm_mem hF (contrL (Pi.single i 1))).1
   have hcP:ContDiff ℝ ∞ (fun z=>contr (Pi.single i 1) (D.P u i F z)):=
     (D.clm_mem hP (contrL (Pi.single i 1))).1
   rw [h1,D.dK_sub hcF hcP,h2]
   funext z
   have c1:=D.cartan hF.1 i z
   have c2:=D.cartan hP.1 i z
   have c3:=J26 (ContinuousLinearMap.proj i) (Pi.single i 1) (D.A i (D.P u i F) z)
   rw [hd,Pi.zero_apply,show contr (Pi.single i 1) (0:W m V (k+1+1))=0 from
     (contrL (Pi.single i 1)).map_zero,zero_add] at c1
   rw [D.dK_P hu hi hF.1 hd] at c2
   rw [J70,one_smul] at c3
   simp only [Pi.sub_apply,Pi.zero_apply]
   rw [c1,←sub_eq_iff_eq_add'.mpr c2.symm,←sub_eq_iff_eq_add'.mpr c3.symm]
   abel
 rw [sub_sub,sub_eq_zero] at hE
 exact hE
def KDat.M (u:ℝ→ℝ) (n:ℕ) (F:(Fin m→ℝ)→W m V (k+1)):Prop:=
 (∀ j:Fin m,D.κ≤j.val→∀ z,contr (Pi.single j 1) (F z)=0)∧
 (∀ j:Fin m,D.κ≤j.val∨j.val<n→F=D.P u j F)∧
 (∀ j:Fin m,j.val<D.κ→j.val<n→∀ z,wedge (ContinuousLinearMap.proj j) (F z)=0)
theorem KDat.M_step {u:ℝ→ℝ} (hu1:u 0=1) {n:ℕ} {F:(Fin m→ℝ)→W m V (k+1)}
   {i:Fin m} (hi:i.val<D.κ) (hin:i.val=n) (hM:D.M u n F):
   D.M u (n+1) (D.Q u i F):=by
 have hwc:∀ (θ:(Fin m→ℝ) →L[ℝ] ℝ) (v:Fin m→ℝ) (w:W m V (k+1)),
     wedge θ (contr v w)=θ v•w-contr v (wedge θ w):=fun θ v w=>
   eq_sub_of_add_eq' (J26 θ v w)
 have hcs:∀ (v:Fin m→ℝ) (t:ℝ) (w:W m V (k+1)),contr v (t•w)=t•contr v w:=
   fun v t w=>(contrL v).map_smul t w
 have hc0:∀ (l:ℕ) (v:Fin m→ℝ),contr v (0:W m V (l+1))=0:=
   fun l v=>(contrL v).map_zero
 refine ⟨?_,?_,?_⟩
 · intro j hj z
   have hij:i≠j:=by rintro rfl; omega
   have h1:contr (Pi.single j 1) (D.P u i F z)=0:=by
     unfold KDat.P
     rw [hcs,hM.1 j hj,smul_zero]
   have h2:contr (Pi.single j 1) (wedge (ContinuousLinearMap.proj i) (D.P u i F z))=0:=by
     have:=J26 (ContinuousLinearMap.proj i) (Pi.single j 1) (D.P u i F z)
     rw [h1,J13,add_zero,J39 hij,zero_smul] at this
     exact this
   unfold KDat.Q
   rw [hwc,J70,one_smul]
   refine (map_sub (contrL (Pi.single j 1)) _ _).trans ?_
   change contr (Pi.single j 1) (D.P u i F z)-contr (Pi.single j 1) (contr (Pi.single i 1)
     (wedge (ContinuousLinearMap.proj i) (D.P u i F z)))=0
   rw [h1,J40,h2,hc0,neg_zero,sub_zero]
 · intro j hj
   funext z
   by_cases hij:i=j
   · subst hij
     simp only [KDat.Q,KDat.P,Function.update_self,Function.update_idem,sub_self,hu1,
       one_smul,hcs,J6]
   · have h1:F=D.P u j F:=hM.2.1 j (by
       rcases hj with hj | hj
       · exact Or.inl hj
       · refine Or.inr ?_
         have:j.val≠n:=fun h=>hij (Fin.ext (by omega))
         omega)
     have h2:=congrFun h1 (Function.update z i (D.c i))
     unfold KDat.P at h2
     rw [Function.update_of_ne (Ne.symm hij)] at h2
     simp only [KDat.Q,KDat.P,Function.update_of_ne hij]
     rw [h2,Function.update_comm hij]
     simp only [hcs,J6]
     rw [smul_comm]
 · intro j hj hjn z
   unfold KDat.Q
   by_cases hij:i=j
   · subst hij; exact J46 _ _
   · have h1:wedge (ContinuousLinearMap.proj j) (D.P u i F z)=0:=by
       unfold KDat.P
       have:j.val≠n:=fun h=>hij (Fin.ext (by omega))
       rw [J6,hM.2.2 j hj (by omega),smul_zero]
     rw [J51,hwc,h1,hc0,J39 (Ne.symm hij),zero_smul,sub_zero,
       J13,neg_zero]
theorem KDat.normal [FiniteDimensional ℝ V] {u:ℝ→ℝ} (hu:ContDiff ℝ ∞ u) (hu1:u 0=1)
   (hu0:∀ s,D.r≤|s|→u s=0) (hk:∀ s,s*u s+D.a s*deriv u s=0)
   {F:(Fin m→ℝ)→W m V (k+1)}
   (hF:F∈D.S (W m V (k+1))) (hd:D.dK F=0) (n:ℕ) (hn:n≤D.κ):
   ∃ G∈D.S (W m V k),∃ F'∈D.S (W m V (k+1)),F=F'+D.dK G∧D.dK F'=0∧
     D.M u n F':=by
 induction n with
 | zero=>
   obtain ⟨G,hG,F',hF',he,hd',hN⟩:=D.phase1 hF hd m
   refine ⟨G,hG,F',hF',he,hd',fun j hj=>(hN j hj j.2).2,fun j hj=>?_,
     fun j _ h=>absurd h (Nat.not_lt_zero _)⟩
   have hj':=hj.resolve_right (Nat.not_lt_zero _)
   exact D.eq_P hu hu1 hu0 hk hj' hF' (hN j hj' j.2).1
 | succ n ih=>
   obtain ⟨G,hG,F',hF',he,hd',hM⟩:=ih (by omega)
   have hi:n< m:=lt_of_lt_of_le (Nat.lt_of_succ_le hn) D.hκ
   obtain ⟨G2,hG2,he2⟩:=D.step2 hu hu1 hu0 hF' hd' (i:=⟨n,hi⟩) (Nat.lt_of_succ_le hn)
   have hQ:=D.Q_mem hu hu0 (⟨n,hi⟩:Fin m) hF'
   refine ⟨G2+G,Submodule.add_mem _ hG2 hG,_,hQ,?_,?_,
     D.M_step hu1 (Nat.lt_of_succ_le hn) rfl hM⟩
   · rw [D.dK_add hG2.1 hG.1,←add_assoc,←he2,he]
   · have h:=hd'
     rw [he2,D.dK_add hQ.1 (D.dK_smooth hG2.1),D.dK_dK hG2.1,add_zero] at h
     exact h
theorem KDat.zero_of_center {u:ℝ→ℝ} {F:(Fin m→ℝ)→U} (h:∀ j,F=D.P u j F)
   (h0:F D.c=0):F=0:=by
 have key:∀ s:Finset (Fin m),∀ z,(∀ i,i∉s→z i=D.c i)→F z=0:=by
   intro s
   induction s using Finset.induction_on with
   | empty=>
     intro z hz
     rw [show z=D.c from funext fun i=>hz i (by simp),h0]
   | insert j s hj ih=>
     intro z hz
     rw [h j]
     unfold KDat.P
     rw [ih _ fun i hi=>?_,smul_zero]
     by_cases hij:i=j
     · subst hij; simp
     · rw [Function.update_of_ne hij]
       exact hz i (by simp [hij,hi])
 exact funext fun z=>key Finset.univ z (by simp)
theorem KDat.A_of_closed0 {F:(Fin m→ℝ)→W m V 0} (hd:D.dK F=0) (j:Fin m):
   D.A j F=0:=by
 funext z
 have h1:contr (Pi.single j 1) (D.dK F z)=∑ i,contr (Pi.single j 1)
     (wedge (ContinuousLinearMap.proj i) (D.A i F z)):=
   _root_.map_sum (contrL (Pi.single j 1)) _ _
 rw [hd,Pi.zero_apply,show contr (Pi.single j 1) (0:W m V (0+1))=0 from
     (contrL (Pi.single j 1)).map_zero] at h1
 simp only [J43] at h1
 rw [Finset.sum_eq_single j (fun i _ hij=>by rw [J39 hij,zero_smul]) (by simp),
   J70,one_smul] at h1
 exact h1.symm
theorem KDat.H_zero (hκ:D.κ≠0) {F:(Fin m→ℝ)→W m V 0} (hF:F∈D.S (W m V 0))
   (hd:D.dK F=0):F=0:=
 D.A_inj (i:=⟨0,lt_of_lt_of_le (Nat.pos_of_ne_zero hκ) D.hκ⟩) (Nat.pos_of_ne_zero hκ)
   hF.1.continuous (D.A_of_closed0 hd _)
theorem KDat.H_ne [FiniteDimensional ℝ V] (hκ:k+1≠D.κ) {F:(Fin m→ℝ)→W m V (k+1)}
   (hF:F∈D.S (W m V (k+1))) (hd:D.dK F=0):∃ G∈D.S (W m V k),D.dK G=F:=by
 obtain ⟨u,hu,hu1,hu0,hk⟩:=ode_kernel D.r D.hr D.a D.ha D.hpos D.hz
 obtain ⟨G,hG,F',hF',he,hd',hM⟩:=D.normal hu hu1 hu0 hk hF hd D.κ le_rfl
 refine ⟨G,hG,?_⟩
 have:F'=0:=by
   funext z
   rcases Nat.lt_or_gt_of_ne hκ with h | h
   · exact J122 D.hκ h fun i hi=>hM.2.2 i hi hi z
   · exact J69 h fun j hj=>hM.1 j hj z
 rw [he,this,zero_add]
def KDat.Lam (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k:ℕ) (hk:k≤ m):
   ((Fin m→ℝ)→W m V k) →ₗ[ℝ] V where
 toFun F:=F D.c (fr m k hk)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem KDat.Lam_inj_zero [FiniteDimensional ℝ V] (hκ:0=D.κ) (h0:0≤ m)
   {F:(Fin m→ℝ)→W m V 0}
   (hF:F∈D.S (W m V 0)) (hd:D.dK F=0) (hL:D.Lam V 0 h0 F=0):F=0:=by
 obtain ⟨u,hu,hu1,hu0,hk⟩:=ode_kernel D.r D.hr D.a D.ha D.hpos D.hz
 refine D.zero_of_center (u:=u) (fun j=>D.eq_P hu hu1 hu0 hk (by omega) hF
   (D.A_of_closed0 hd j)) ?_
 ext x
 rw [Subsingleton.elim x (fr m 0 h0)]
 exact hL
theorem KDat.Lam_dK (hκ:k+1=D.κ) (h0:k+1≤ m) (G:(Fin m→ℝ)→W m V k):
   D.Lam V (k+1) h0 (D.dK G)=0:=by
 change (D.dK G D.c) (fr m (k+1) h0)=0
 have h1:(D.dK G D.c) (fr m (k+1) h0)=
     ∑ i,(wedge (ContinuousLinearMap.proj i) (D.A i G D.c)) (fr m (k+1) h0):=by
   unfold KDat.dK
   rw [ContinuousAlternatingMap.sum_apply]
 rw [h1]
 refine Finset.sum_eq_zero fun i _=>?_
 by_cases hi:i.val<D.κ
 · rw [D.A_center hi G rfl,J13]; rfl
 · rw [J4]
   refine Finset.sum_eq_zero fun l _=>?_
   have h2:(ContinuousLinearMap.proj i:(Fin m→ℝ) →L[ℝ] ℝ) (fr m (k+1) h0 l)=0:=by
     refine Pi.single_eq_of_ne ?_ _
     intro h
     have h3:=congrArg Fin.val h
     have h4:=l.2
     simp only [Fin.val_castLE] at h3
     omega
   rw [h2,zero_smul,smul_zero]
theorem KDat.Lam_inj [FiniteDimensional ℝ V] (hκ:k+1=D.κ) (h0:k+1≤ m)
   {F:(Fin m→ℝ)→W m V (k+1)} (hF:F∈D.S (W m V (k+1))) (hd:D.dK F=0)
   (hL:D.Lam V (k+1) h0 F=0):∃ G∈D.S (W m V k),F=D.dK G:=by
 obtain ⟨u,hu,hu1,hu0,hk⟩:=ode_kernel D.r D.hr D.a D.ha D.hpos D.hz
 obtain ⟨G,hG,F',hF',he,hd',hM⟩:=D.normal hu hu1 hu0 hk hF hd D.κ le_rfl
 refine ⟨G,hG,?_⟩
 have hL':D.Lam V (k+1) h0 F'=0:=by
   rw [he,map_add,D.Lam_dK hκ h0 G,add_zero] at hL
   exact hL
 have:F'=0:=by
   refine D.zero_of_center (u:=u) (fun j=>hM.2.1 j (by omega)) ?_
   exact J111 h0 (fun j hj x l hl=>
     J42 (hM.1 j (by omega) D.c) x l hl) hL'
 rw [he,this,zero_add]
theorem KDat.Lam_surj (hκ:k=D.κ) (h0:k≤ m) (v:V):
   ∃ F∈D.S (W m V k),D.dK F=0∧D.Lam V k h0 F=v:=by
 obtain ⟨u,hu,hu1,hu0,hk⟩:=ode_kernel D.r D.hr D.a D.ha D.hpos D.hz
 obtain ⟨w,hw,hw0⟩:=exists_vol h0 v
 have hsm:ContDiff ℝ ∞ (fun z:Fin m→ℝ=>(∏ j,u (z j-D.c j))•w):=
   (contDiff_prod fun j _=>hu.comp (J14 j _)).smul contDiff_const
 refine ⟨fun z=>(∏ j,u (z j-D.c j))•w,⟨hsm,?_⟩,?_,?_⟩
 · rintro z ⟨i,hi⟩
   change (∏ j,u (z j-D.c j))•w=0
   rw [Finset.prod_eq_zero (Finset.mem_univ i) (hu0 _ hi),zero_smul]
 · funext z
   change ∑ j,wedge (ContinuousLinearMap.proj j) _=0
   refine Finset.sum_eq_zero fun j _=>?_
   by_cases hj:D.κ≤j.val
   · have h1:(fun z:Fin m→ℝ=>(∏ j,u (z j-D.c j))•w)=
         D.P u j (fun z:Fin m→ℝ=>(∏ j,u (z j-D.c j))•w):=by
       funext z
       unfold KDat.P
       rw [smul_smul,←Finset.mul_prod_erase _ _ (Finset.mem_univ j),
         ←Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self,sub_self,hu1,
         one_mul]
       congr 2
       refine Finset.prod_congr rfl fun l hl=>?_
       rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
     rw [h1,D.A_P_self hu hk hj hsm,Pi.zero_apply,J13]
   · have hj':=not_le.mp hj
     have hww:wedge (ContinuousLinearMap.proj j) w=0:=by
       refine J69 (κ:=k) (Nat.lt_succ_self k) fun l hl=>?_
       have hjl:j≠l:=by rintro rfl; omega
       cases k with
       | zero=>omega
       | succ k=>
         have h2:contr (Pi.single l 1) w=0:=by
           ext x
           exact hw0 l hl _ 0 rfl
         have h3:=J26 (ContinuousLinearMap.proj j) (Pi.single l 1) w
         rw [h2,J13,add_zero,J39 hjl,zero_smul] at h3
         exact h3
     unfold KDat.A
     rw [D.b_zero hj',zero_smul,add_zero,J6,J6,J6,hww]
     simp
 · change ((∏ j,u (D.c j-D.c j))•w) (fr m k h0)=v
   simp [hu1,hw]
end koszul
end KD
namespace KD
structure LDat (m:ℕ) extends KDat m where
 cut:ℝ→ℝ
 hcut:ContDiff ℝ ∞ cut
 cut_one:∀ s,|s|≤ r→cut s=1
 cut_zero:∀ s,2*r≤|s|→cut s=0
section ldat
variable {m:ℕ} (D:LDat m) {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
noncomputable def LDat.β (i:Fin m) (z:Fin m→ℝ):ℝ:=
 D.toKDat.b i (z i-D.c i)*∏ j∈Finset.univ.erase i,D.cut (z j-D.c j)
noncomputable def LDat.At (i:Fin m) (F:(Fin m→ℝ)→U) (z:Fin m→ℝ):U:=
 D.ε i•((z i-D.c i)•F z+D.β i z•fderiv ℝ F z (Pi.single i 1))
noncomputable def LDat.dT (F:(Fin m→ℝ)→W m V k) (z:Fin m→ℝ):W m V (k+1):=
 ∑ i,wedge (ContinuousLinearMap.proj i) (D.At i F z)
end ldat
section gdat
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin m→ℝ) M]
 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)] [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] {k:ℕ}
variable (m V E) in
structure GDat where
 ι:Type
 fin:Fintype ι
 p:ι→M
 L:ι→LDat m
 θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ
 hθ:SmoothOne θ
 Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x
 hY:SmoothVec Y
 hbox:∀ q,Metric.closedBall (L q).c (3*(L q).r)⊆ldom m V E (p q)
 hdisj:∀ q q',q≠q'→Disjoint
   ((chartAt (Fin m→ℝ) (p q)).symm '' Metric.closedBall (L q).c (3*(L q).r))
   ((chartAt (Fin m→ℝ) (p q')).symm '' Metric.closedBall (L q').c (3*(L q').r))
 hloc:∀ q,∀ z∈Metric.closedBall (L q).c (3*(L q).r),localOne (p q) θ z=
   ∑ j,((L q).ε j*(z j-(L q).c j))•(ContinuousLinearMap.proj j:(Fin m→ℝ) →L[ℝ] ℝ)
 hY1:∀ x:M,(∀ q,x∉(chartAt (Fin m→ℝ) (p q)).symm ''
   Metric.closedBall (L q).c (2*(L q).r))→ oneAt θ x (vecAt Y x)=1
end gdat
end KD
namespace KD
section ldat3
variable {m:ℕ} (D:LDat m) {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
 {U':Type} [NormedAddCommGroup U'] [NormedSpace ℝ U']
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
theorem LDat.β_smooth (i:Fin m):ContDiff ℝ ∞ (D.β i):=
 ((D.toKDat.b_smooth i).comp (J14 i _)).mul
   (contDiff_prod fun j _=>D.hcut.comp (J14 j _))
theorem LDat.b_far (i:Fin m) {s:ℝ} (hs:D.r≤|s|):D.toKDat.b i s=0:=by
 unfold KDat.b
 split_ifs
 · exact D.hz _ hs
 · rfl
theorem LDat.β_far {i:Fin m} {z:Fin m→ℝ} (hz:D.r≤|z i-D.c i|):D.β i z=0:=by
 unfold LDat.β
 rw [D.b_far i hz,zero_mul]
theorem LDat.β_deriv {i j:Fin m} (hij:i≠j) (z:Fin m→ℝ):
   D.β i z*fderiv ℝ (D.β j) z (Pi.single i 1)=0:=by
 by_cases hz:D.r≤|z i-D.c i|
 · rw [D.β_far hz,zero_mul]
 · have hz':=not_le.mp hz
   have h:fderiv ℝ (D.β j) z (Pi.single i 1)=0:=by
     refine J1 (D.β_smooth j) i z ?_
     refine (hasDerivAt_const (z i) (D.β j z)).congr_of_eventuallyEq ?_
     have ho:IsOpen {t:ℝ | |t-D.c i|<D.r}:=
       isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
     filter_upwards [ho.mem_nhds hz'] with t ht
     unfold LDat.β
     rw [Function.update_of_ne (Ne.symm hij)]
     congr 1
     refine Finset.prod_congr rfl fun l _=>?_
     by_cases hl:l=i
     · subst hl
       rw [Function.update_self,D.cut_one _ (le_of_lt ht),D.cut_one _ (le_of_lt hz')]
     · rw [Function.update_of_ne hl]
   rw [h,mul_zero]
theorem LDat.At_smooth {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (i:Fin m):
   ContDiff ℝ ∞ (D.At i F):=
 contDiff_const.smul (((J14 i _).smul hF).add ((D.β_smooth i).smul (D_smooth hF i)))
theorem LDat.D_At {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) {i j:Fin m} (hij:j≠i)
   (z:Fin m→ℝ):fderiv ℝ (D.At j F) z (Pi.single i 1)=
     D.ε j•((z j-D.c j)•fderiv ℝ F z (Pi.single i 1)+(D.β j z•
       fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single j 1)) z (Pi.single i 1)+
       fderiv ℝ (D.β j) z (Pi.single i 1)•fderiv ℝ F z (Pi.single j 1))):=by
 refine J1 (D.At_smooth hF j) i z ?_
 have h1:=J7 hF i z
 have h2:=J7 (D_smooth hF j) i z
 have h3:=J7 (D.β_smooth j) i z
 have h4:=h3.smul h2
 simp only [Function.update_eq_self] at h4
 have:=((h1.const_smul (z j-D.c j)).add h4).const_smul (D.ε j)
 refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>?_)
 simp [LDat.At,Function.update_of_ne hij]
theorem LDat.At_comm {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (i j:Fin m):
   D.At i (D.At j F)=D.At j (D.At i F):=by
 by_cases hij:i=j
 · rw [hij]
 funext z
 have e:∀ i j:Fin m,i≠j→D.At i (D.At j F) z=(D.ε i*D.ε j)•
     (((z i-D.c i)*(z j-D.c j))•F z+
       ((z i-D.c i)*D.β j z)•fderiv ℝ F z (Pi.single j 1)+
       ((z j-D.c j)*D.β i z)•fderiv ℝ F z (Pi.single i 1)+
       (D.β i z*D.β j z)•
         fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single j 1)) z (Pi.single i 1)):=by
   intro i j hij
   have h0:=D.β_deriv hij z
   change D.ε i•((z i-D.c i)•D.At j F z+D.β i z•
     fderiv ℝ (D.At j F) z (Pi.single i 1))=_
   rw [D.D_At hF (Ne.symm hij)]
   have h1:D.β i z•(fderiv ℝ (D.β j) z (Pi.single i 1)•fderiv ℝ F z (Pi.single j 1))=
       (0:U):=by rw [smul_smul,h0,zero_smul]
   have h2:D.β i z•(D.ε j•((z j-D.c j)•fderiv ℝ F z (Pi.single i 1)+(D.β j z•
       fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single j 1)) z (Pi.single i 1)+
       fderiv ℝ (D.β j) z (Pi.single i 1)•fderiv ℝ F z (Pi.single j 1))))=
       D.β i z•(D.ε j•((z j-D.c j)•fderiv ℝ F z (Pi.single i 1)+(D.β j z•
       fderiv ℝ (fun z=>fderiv ℝ F z (Pi.single j 1)) z (Pi.single i 1))))+
       D.ε j•(D.β i z•(fderiv ℝ (D.β j) z (Pi.single i 1)•
         fderiv ℝ F z (Pi.single j 1))):=by module
   rw [h2,h1,smul_zero,add_zero]
   unfold LDat.At
   module
 rw [e i j hij,e j i (Ne.symm hij),D_comm hF i j]
 module
theorem LDat.At_clm {F:(Fin m→ℝ)→U} (hF:ContDiff ℝ ∞ F) (T:U →L[ℝ] U') (i:Fin m):
   D.At i (fun z=>T (F z))=fun z=>T (D.At i F z):=by
 funext z
 have:fderiv ℝ (fun z=>T (F z)) z (Pi.single i 1)=T (fderiv ℝ F z (Pi.single i 1)):=by
   refine J1 (T.contDiff.comp hF) i z ?_
   exact T.hasFDerivAt.comp_hasDerivAt (z i) (J7 hF i z)
 simp only [LDat.At,this,map_smul,map_add]
theorem LDat.At_sum {ι:Type} (s:Finset ι) (F:ι→(Fin m→ℝ)→U)
   (hF:∀ l,ContDiff ℝ ∞ (F l)) (i:Fin m):
   D.At i (fun z=>∑ l∈s,F l z)=fun z=>∑ l∈s,D.At i (F l) z:=by
 funext z
 have:fderiv ℝ (fun z=>∑ l∈s,F l z) z (Pi.single i 1)=
     ∑ l∈s,fderiv ℝ (F l) z (Pi.single i 1):=
   J1 (ContDiff.sum fun l _=>hF l) i z
     (HasDerivAt.fun_sum fun l _=>J7 (hF l) i z)
 simp only [LDat.At,this,Finset.smul_sum,←Finset.sum_add_distrib]
theorem LDat.dT_smooth' {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F):
   ContDiff ℝ ∞ (D.dT F):=by
 unfold LDat.dT
 exact ContDiff.sum fun i _=>J47 _ (D.At_smooth hF i)
theorem LDat.At_dT {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F) (j:Fin m):
   D.At j (D.dT F)=D.dT (D.At j F):=by
 unfold LDat.dT
 rw [D.At_sum Finset.univ (fun i z=>wedge (ContinuousLinearMap.proj i) (D.At i F z))
   (fun i=>J47 _ (D.At_smooth hF i))]
 funext z
 refine Finset.sum_congr rfl fun i _=>?_
 rw [D.At_comm hF i j]
 exact congrFun (D.At_clm (D.At_smooth hF i) (wedgeL (ContinuousLinearMap.proj i)) j) z
theorem LDat.dT_dT' {F:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F):D.dT (D.dT F)=0:=by
 funext z
 have h:D.dT (D.dT F) z=∑ i,∑ j,wedge (ContinuousLinearMap.proj i)
     (wedge (ContinuousLinearMap.proj j) (D.At i (D.At j F) z)):=by
   change ∑ i,wedge (ContinuousLinearMap.proj i) (D.At i (D.dT F) z)=_
   refine Finset.sum_congr rfl fun i _=>?_
   rw [D.At_dT hF i]
   change wedgeL _ (∑ j,wedge (ContinuousLinearMap.proj j) (D.At j (D.At i F) z))=_
   rw [_root_.map_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   rw [D.At_comm hF j i]
   rfl
 have h2:D.dT (D.dT F) z =-D.dT (D.dT F) z:=by
   conv_lhs=>rw [h,Finset.sum_comm]
   rw [h,←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun i _=>?_
   rw [←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun j _=>?_
   rw [J51,D.At_comm hF i j]
 exact J20 h2
theorem LDat.dT_congr {F F':(Fin m→ℝ)→W m V k} {z:Fin m→ℝ}
   (h:F =ᶠ[nhds z] F'):D.dT F z=D.dT F' z:=by
 unfold LDat.dT LDat.At
 rw [h.fderiv_eq,h.eq_of_nhds]
theorem globalize {O:Set (Fin m→ℝ)} (hO:IsOpen O) {F:(Fin m→ℝ)→U}
   (hF:ContDiffOn ℝ ∞ F O) {z:Fin m→ℝ} (hz:z∈O):
   ∃ F':(Fin m→ℝ)→U,ContDiff ℝ ∞ F'∧F =ᶠ[nhds z] F':=by
 obtain ⟨R,hR,hRO⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hz)
 let χ:ContDiffBump z:=⟨R/2,R,by positivity,by linarith⟩
 refine ⟨fun x=>χ x•F x,contDiff_iff_contDiffAt.2 fun x=>?_,?_⟩
 · by_cases hx:x∈tsupport (fun x=>χ x•F x)
   · have hx1:x∈tsupport χ:=closure_mono (Function.support_smul_subset_left χ F) hx
     rw [χ.tsupport_eq] at hx1
     exact χ.contDiffAt.smul (hF.contDiffAt (hO.mem_nhds (hRO hx1)))
   · exact (contDiffAt_const (c:=(0:U))).congr_of_eventuallyEq
       (notMem_tsupport_iff_eventuallyEq.mp hx)
 · filter_upwards [χ.eventuallyEq_one] with x hx
   rw [hx,Pi.one_apply,one_smul]
theorem LDat.dT_congr_nhds {F F':(Fin m→ℝ)→W m V k} {z:Fin m→ℝ}
   (h:F =ᶠ[nhds z] F'):D.dT F =ᶠ[nhds z] D.dT F':=
 h.eventuallyEq_nhds.mono fun _ hy=>D.dT_congr hy
theorem LDat.dT_dT {O:Set (Fin m→ℝ)} (hO:IsOpen O) {F:(Fin m→ℝ)→W m V k}
   (hF:ContDiffOn ℝ ∞ F O) {z:Fin m→ℝ} (hz:z∈O):D.dT (D.dT F) z=0:=by
 obtain ⟨F',hF',he⟩:=globalize hO hF hz
 rw [D.dT_congr (D.dT_congr_nhds he),D.dT_dT' hF']
 rfl
theorem LDat.dT_eq_dK {F:(Fin m→ℝ)→W m V k} (hF:F∈D.S (W m V k)):
   D.dT F=D.dK F:=by
 funext z
 unfold LDat.dT KDat.dK
 refine Finset.sum_congr rfl fun i _=>congrArg _ ?_
 unfold LDat.At KDat.A
 by_cases h:∀ j,j≠i→|z j-D.c j|≤D.r
 · have:D.β i z=D.toKDat.b i (z i-D.c i):=by
     unfold LDat.β
     rw [Finset.prod_eq_one fun j hj=>D.cut_one _ (h j (Finset.ne_of_mem_erase hj)),mul_one]
   rw [this]
 · push Not at h
   obtain ⟨j,hj,hj2⟩:=h
   rw [J35 hF.1 i z fun t=>hF.2 _ ⟨j,by
     rw [Function.update_of_ne hj]; exact hj2.le⟩]
   simp
theorem LDat.dT_sub {F G:(Fin m→ℝ)→W m V k} {z:Fin m→ℝ}
   (hF:DifferentiableAt ℝ F z) (hG:DifferentiableAt ℝ G z):
   D.dT (F-G) z=D.dT F z-D.dT G z:=by
 unfold LDat.dT
 rw [←Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun i _=>?_
 have h:D.At i (F-G) z=D.At i F z-D.At i G z:=by
   unfold LDat.At
   rw [fderiv_sub hF hG,_root_.sub_apply,Pi.sub_apply]
   module
 rw [h]
 exact _root_.map_sub (wedgeL (m:=m) (V:=V) (k:=k) (ContinuousLinearMap.proj i)) _ _
theorem LDat.cartan {F:(Fin m→ℝ)→W m V (k+1)} (hF:ContDiff ℝ ∞ F) (j:Fin m)
   (z:Fin m→ℝ):contr (Pi.single j 1) (D.dT F z)+
     D.dT (fun z=>contr (Pi.single j 1) (F z)) z=D.At j F z:=by
 have h1:contr (Pi.single j 1) (D.dT F z)=∑ i,contr (Pi.single j 1)
     (wedge (ContinuousLinearMap.proj i) (D.At i F z)):=
   _root_.map_sum (contrL (Pi.single j 1)) _ _
 have h2:D.dT (fun z=>contr (Pi.single j 1) (F z)) z=∑ i,
     wedge (ContinuousLinearMap.proj i) (contr (Pi.single j 1) (D.At i F z)):=by
   unfold LDat.dT
   refine Finset.sum_congr rfl fun i _=>?_
   have:=congrFun (D.At_clm hF (contrL (Pi.single j 1)) i) z
   exact congrArg _ this
 rw [h1,h2,←Finset.sum_add_distrib]
 simp only [J26]
 rw [Finset.sum_eq_single j]
 · simp
 · intro i _ hij
   simp [Pi.single_eq_of_ne hij]
 · simp
theorem LDat.contr_dT_zero (F:(Fin m→ℝ)→W m V 0) (j:Fin m) (z:Fin m→ℝ):
   contr (Pi.single j 1) (D.dT F z)=D.At j F z:=by
 have h1:contr (Pi.single j 1) (D.dT F z)=∑ i,contr (Pi.single j 1)
     (wedge (ContinuousLinearMap.proj i) (D.At i F z)):=
   _root_.map_sum (contrL (Pi.single j 1)) _ _
 rw [h1]
 simp only [J43]
 rw [Finset.sum_eq_single j]
 · simp
 · intro i _ hij
   simp [Pi.single_eq_of_ne hij]
 · simp
theorem LDat.At_far {i:Fin m} {z:Fin m→ℝ} (hz:D.r≤|z i-D.c i|)
   (F:(Fin m→ℝ)→U):D.At i F z=(D.ε i*(z i-D.c i))•F z:=by
 unfold LDat.At
 rw [D.β_far hz,zero_smul,add_zero,smul_smul]
theorem LDat.far_ne {i:Fin m} {z:Fin m→ℝ} (hz:D.r≤|z i-D.c i|):
   D.ε i*(z i-D.c i)≠0:=by
 refine mul_ne_zero (D.hε i) fun h=>?_
 rw [h,abs_zero] at hz
 exact absurd D.hr (not_lt.mpr hz)
theorem LDat.reduce_zero {F:(Fin m→ℝ)→W m V 0} (hF:ContDiff ℝ ∞ F)
   (_h1:∀ z,z∉Metric.closedBall D.c (2*D.r)→F z=0)
   (h2:∀ z,(∃ i,D.r≤|z i-D.c i|)→D.dT F z=0):F∈D.S (W m V 0):=by
 refine ⟨hF,?_⟩
 rintro z ⟨i,hi⟩
 have h3:=D.contr_dT_zero F i z
 rw [h2 z ⟨i,hi⟩,D.At_far hi] at h3
 have h4:contr (Pi.single i 1) (0:W m V (0+1))=0:=(contrL (Pi.single i 1)).map_zero
 rw [h4] at h3
 exact (smul_eq_zero.mp h3.symm).resolve_left (D.far_ne hi)
theorem LDat.exists_g (i:Fin m):∃ g:ℝ→ℝ,ContDiff ℝ ∞ g∧
   ∀ s,D.r≤|s|→ g s*(D.ε i*s)=1:=by
 refine ⟨fun s=>(1-D.cut (2*s))*(D.ε i*s)⁻¹,?_,?_⟩
 · rw [contDiff_iff_contDiffAt]
   intro s
   by_cases hs:s=0
   · subst hs
     have ho:IsOpen {t:ℝ | |2*t|<D.r}:=
       isOpen_lt (continuous_const.mul continuous_id).abs continuous_const
     have h0:(0:ℝ)∈{t:ℝ | |2*t|<D.r}:=by simp [D.hr]
     refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
     filter_upwards [ho.mem_nhds h0] with t ht
     rw [D.cut_one _ (le_of_lt ht),sub_self,zero_mul]
   · refine ContDiffAt.mul ?_ ?_
     · exact (contDiff_const.sub (D.hcut.comp (contDiff_const.mul contDiff_id))).contDiffAt
     · exact (contDiff_const.mul contDiff_id).contDiffAt.inv (mul_ne_zero (D.hε i) hs)
 · intro s hs
   have h1:D.cut (2*s)=0:=D.cut_zero _ (by rw [abs_mul,abs_two]; linarith)
   have h2:s≠0:=by
     rintro rfl
     rw [abs_zero] at hs
     exact absurd D.hr (not_lt.mpr hs)
   change (1-D.cut (2*s))*(D.ε i*s)⁻¹*(D.ε i*s)=1
   rw [h1,sub_zero,one_mul,inv_mul_cancel₀ (mul_ne_zero (D.hε i) h2)]
theorem LDat.At_mul {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) {H:(Fin m→ℝ)→U}
   (hH:ContDiff ℝ ∞ H) {i:Fin m} {z:Fin m→ℝ} (hz:D.r≤|z i-D.c i|) (j:Fin m):
   D.At j (fun z=>g (z i-D.c i)•H z) z=g (z i-D.c i)•D.At j H z:=by
 by_cases hij:i=j
 · subst hij
   rw [D.At_far hz,D.At_far hz,smul_comm]
 · have h:fderiv ℝ (fun z=>g (z i-D.c i)•H z) z (Pi.single j 1)=
       g (z i-D.c i)•fderiv ℝ H z (Pi.single j 1):=by
     refine J1 ((hg.comp (J14 i _)).smul hH) j z ?_
     refine ((J7 hH j z).const_smul (g (z i-D.c i))).congr_of_eventuallyEq
       (Filter.Eventually.of_forall fun t=>?_)
     simp [Function.update_of_ne hij]
   unfold LDat.At
   rw [h]
   module
theorem LDat.dT_far {l:Fin m} {z:Fin m→ℝ} (hz:D.r≤|z l-D.c l|)
   {H:(Fin m→ℝ)→W m V k} (hH:ContDiff ℝ ∞ H)
   (h0:∀ w:Fin m→ℝ,D.r≤|w l-D.c l|→H w=0):D.dT H z=0:=by
 unfold LDat.dT
 refine Finset.sum_eq_zero fun j _=>?_
 have:D.At j H z=0:=by
   by_cases hlj:l=j
   · subst hlj
     rw [D.At_far hz,h0 z hz,smul_zero]
   · unfold LDat.At
     rw [h0 z hz,J35 hH j z fun t=>h0 _ (by rwa [Function.update_of_ne hlj])]
     simp
 rw [this,J13]
theorem LDat.dT_off {H:(Fin m→ℝ)→W m V k}
   (h0:∀ z,z∉Metric.closedBall D.c (2*D.r)→H z=0) {z:Fin m→ℝ}
   (hz:z∉Metric.closedBall D.c (2*D.r)):D.dT H z=0:=by
 have h1:H =ᶠ[nhds z] fun _=>0:=by
   filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
   exact h0 w hw
 rw [D.dT_congr h1]
 unfold LDat.dT
 refine Finset.sum_eq_zero fun j _=>?_
 have:D.At j (fun _=>(0:W m V k)) z=0:=by
   unfold LDat.At
   simp
 rw [this,J13]
theorem LDat.dT_add {F G:(Fin m→ℝ)→W m V k} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
   D.dT (F+G)=D.dT F+D.dT G:=by
 funext z
 have h1:DifferentiableAt ℝ (F+G) z:=(hF.add hG).differentiable (by simp) z
 have h2:=D.dT_sub h1 (hG.differentiable (by simp) z)
 rw [add_sub_cancel_right] at h2
 rw [Pi.add_apply,h2,sub_add_cancel]
def LDat.R (n:ℕ) (F:(Fin m→ℝ)→W m V k):Prop:=
 ContDiff ℝ ∞ F∧(∀ z,z∉Metric.closedBall D.c (2*D.r)→F z=0)∧
   (∀ z,(∃ i,D.r≤|z i-D.c i|)→D.dT F z=0)∧
   ∀ i:Fin m,i.val<n→∀ z,D.r≤|z i-D.c i|→F z=0
theorem LDat.R_step {F:(Fin m→ℝ)→W m V (k+1)} {n:ℕ} (hF:D.R n F) (hn:n< m):
   ∃ G:(Fin m→ℝ)→W m V k,ContDiff ℝ ∞ G∧
     (∀ z,z∉Metric.closedBall D.c (2*D.r)→G z=0)∧D.R (n+1) (F-D.dT G):=by
 obtain ⟨h1,h2,h3,h4⟩:=hF
 obtain ⟨i,hin⟩:∃ i:Fin m,i.val=n:=⟨⟨n,hn⟩,rfl⟩
 obtain ⟨g,hg,hg1⟩:=D.exists_g i
 have hc0:contr (Pi.single i 1) (0:W m V (k+1))=0:=(contrL (Pi.single i 1)).map_zero
 have hc0':contr (Pi.single i 1) (0:W m V (k+1+1))=0:=
   (contrL (Pi.single i 1)).map_zero
 have hC:ContDiff ℝ ∞ (fun z=>contr (Pi.single i 1) (F z)):=
   (contrL (m:=m) (V:=V) (k:=k) (Pi.single i 1)).contDiff.comp h1
 have hG:ContDiff ℝ ∞ (fun z=>g (z i-D.c i)•contr (Pi.single i 1) (F z)):=
   (hg.comp (J14 i _)).smul hC
 have hG2:∀ z,F z=0→ g (z i-D.c i)•contr (Pi.single i 1) (F z)=0:=by
   intro z hz
   rw [hz,hc0,smul_zero]
 have hG3:=D.dT_smooth' hG
 refine ⟨_,hG,fun z hz=>hG2 z (h2 z hz),h1.sub hG3,?_,?_,?_⟩
 · intro z hz
   rw [Pi.sub_apply,h2 z hz,D.dT_off (fun z hz=>hG2 z (h2 z hz)) hz,sub_zero]
 · intro z hz
   rw [D.dT_sub (h1.differentiable (by simp) z) (hG3.differentiable (by simp) z),h3 z hz,
     D.dT_dT' hG,Pi.zero_apply,sub_zero]
 · intro l hl z hz
   rw [Pi.sub_apply]
   by_cases hln:l.val<n
   · rw [h4 l hln z hz,D.dT_far hz hG fun w hw=>hG2 w (h4 l hln w hw),sub_zero]
   · have hli:l=i:=Fin.ext (by omega)
     rw [hli] at hz
     have e1:D.dT (fun z=>g (z i-D.c i)•contr (Pi.single i 1) (F z)) z=
         g (z i-D.c i)•D.dT (fun z=>contr (Pi.single i 1) (F z)) z:=by
       unfold LDat.dT
       rw [Finset.smul_sum]
       refine Finset.sum_congr rfl fun j _=>?_
       rw [D.At_mul hg hC hz j,J6]
     have e2:=D.cartan h1 i z
     rw [h3 z ⟨i,hz⟩,hc0',zero_add,D.At_far hz] at e2
     rw [e1,e2,smul_smul,hg1 _ hz,one_smul,sub_self]
theorem LDat.reduce {F:(Fin m→ℝ)→W m V (k+1)} (hF:ContDiff ℝ ∞ F)
   (h1:∀ z,z∉Metric.closedBall D.c (2*D.r)→F z=0)
   (h2:∀ z,(∃ i,D.r≤|z i-D.c i|)→D.dT F z=0):
   ∃ G:(Fin m→ℝ)→W m V k,ContDiff ℝ ∞ G∧
     (∀ z,z∉Metric.closedBall D.c (2*D.r)→G z=0)∧
     F-D.dT G∈D.S (W m V (k+1)):=by
 have key:∀ n:ℕ,n≤ m→∃ G:(Fin m→ℝ)→W m V k,ContDiff ℝ ∞ G∧
     (∀ z,z∉Metric.closedBall D.c (2*D.r)→G z=0)∧D.R n (F-D.dT G):=by
   intro n
   induction n with
   | zero=>
     intro _
     have h0:D.dT (0:(Fin m→ℝ)→W m V k)=0:=by
       funext z
       have:=D.dT_sub (F:=(0:(Fin m→ℝ)→W m V k)) (G:=0) (z:=z)
         (differentiableAt_const 0) (differentiableAt_const 0)
       rw [sub_self,sub_self] at this
       exact this
     refine ⟨0,contDiff_const,fun _ _=>rfl,?_⟩
     rw [h0,sub_zero]
     exact ⟨hF,h1,h2,fun i hi=>absurd hi (Nat.not_lt_zero _)⟩
   | succ n ih=>
     intro hn
     obtain ⟨G,hG,hG1,hR⟩:=ih (by omega)
     obtain ⟨G2,hG2,hG3,hR2⟩:=D.R_step hR (by omega)
     refine ⟨G+G2,hG.add hG2,fun z hz=>?_,?_⟩
     · rw [Pi.add_apply,hG1 z hz,hG3 z hz,add_zero]
     · rw [D.dT_add hG hG2,←sub_sub]
       exact hR2
 obtain ⟨G,hG,hG1,hR⟩:=key m le_rfl
 refine ⟨G,hG,hG1,hR.1,?_⟩
 rintro z ⟨i,hi⟩
 exact hR.2.2.2 i i.2 z hi
end ldat3
end KD
namespace KD
section r1local
variable {m:ℕ} (D:LDat m) {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
theorem J164 (w:W m V k):wedge (0:(Fin m→ℝ) →L[ℝ] ℝ) w=0:=by
 ext v; simp [J4]
theorem J133 {ι:Type} (s:Finset ι) (θ:ι→(Fin m→ℝ) →L[ℝ] ℝ) (w:W m V k):
   wedge (∑ i∈s,θ i) w=∑ i∈s,wedge (θ i) w:=
 _root_.map_sum (⟨⟨fun θ=>wedge θ w,J164 w⟩,fun θ θ'=>J53 θ θ' w⟩:
   ((Fin m→ℝ) →L[ℝ] ℝ) →+ W m V (k+1)) θ s
noncomputable def LDat.tT (F:(Fin m→ℝ)→W m V k) (z:Fin m→ℝ):W m V (k+1):=
 ∑ i,wedge (ContinuousLinearMap.proj i) ((D.ε i*D.β i z)•fderiv ℝ F z (Pi.single i 1))
theorem LDat.dT_eq (F:(Fin m→ℝ)→W m V k) (z:Fin m→ℝ):
   D.dT F z=wedge (∑ j,(D.ε j*(z j-D.c j))•
     (ContinuousLinearMap.proj j:(Fin m→ℝ) →L[ℝ] ℝ)) (F z)+D.tT F z:=by
 rw [LDat.dT,LDat.tT,J133,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [LDat.At,J50,←J6,←J32]
 congr 1
 module
theorem LDat.dT_congr1 {F F':(Fin m→ℝ)→W m V k} {z:Fin m→ℝ} (h:F =ᶠ[nhds z] F'):
   D.dT F z=D.dT F' z:=by
 unfold LDat.dT LDat.At
 rw [h.fderiv_eq,h.eq_of_nhds]
theorem LDat.β_smooth1 (i:Fin m):ContDiff ℝ ∞ (D.β i):=by
 have h:∀ j:Fin m,ContDiff ℝ ∞ (fun z:Fin m→ℝ=>z j-D.c j):=fun j=>
   (contDiff_apply ℝ ℝ j).sub contDiff_const
 exact ((D.toKDat.b_smooth i).comp (h i)).mul
   (contDiff_prod fun j _=>D.hcut.comp (h j))
theorem LDat.β_zero (i:Fin m) {z:Fin m→ℝ}
   (hz:z∉Metric.closedBall D.c (2*D.r)):D.β i z=0:=by
 have hr:=D.hr
 rw [Metric.mem_closedBall,dist_pi_le_iff (by positivity)] at hz
 push Not at hz
 obtain ⟨j,hj⟩:=hz
 rw [Real.dist_eq] at hj
 by_cases hij:j=i
 · subst hij
   have h:D.toKDat.b j (z j-D.c j)=0:=by
     unfold KDat.b
     split_ifs
     · exact D.hz _ (by linarith)
     · rfl
   rw [LDat.β,h,zero_mul]
 · rw [LDat.β,Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij,Finset.mem_univ j⟩)
     (D.cut_zero _ hj.le),mul_zero]
theorem LDat.tT_zero (F:(Fin m→ℝ)→W m V k) {z:Fin m→ℝ}
   (hz:z∉Metric.closedBall D.c (2*D.r)):D.tT F z=0:=by
 refine Finset.sum_eq_zero fun i _=>?_
 rw [D.β_zero i hz,mul_zero,zero_smul,J13]
theorem LDat.tT_smooth [FiniteDimensional ℝ V] {F:(Fin m→ℝ)→W m V k}
   (hF:∀ z∈Metric.closedBall D.c (2*D.r),ContDiffAt ℝ ∞ F z):ContDiff ℝ ∞ (D.tT F):=by
 refine contDiff_iff_contDiffAt.2 fun z=>?_
 by_cases hz:z∈Metric.closedBall D.c (2*D.r)
 · change ContDiffAt ℝ ∞ (fun z=>∑ i,wedge (ContinuousLinearMap.proj i)
     ((D.ε i*D.β i z)•fderiv ℝ F z (Pi.single i 1))) z
   refine ContDiffAt.sum fun i _=>J63 contDiffAt_const ?_
   have h1:ContDiffAt ℝ ∞ (fun z=>D.ε i*D.β i z) z:=
     (contDiff_const.mul (D.β_smooth1 i)).contDiffAt
   have h2:ContDiffAt ℝ ∞ (fun z=>fderiv ℝ F z (Pi.single i 1)) z:=
     ((hF z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
   exact h1.smul h2
 · refine (contDiffAt_const (c:=(0:W m V (k+1)))).congr_of_eventuallyEq ?_
   filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with z' hz'
   exact D.tT_zero F hz'
theorem LDat.tT_add {F G:(Fin m→ℝ)→W m V k} {z:Fin m→ℝ} (hF:DifferentiableAt ℝ F z)
   (hG:DifferentiableAt ℝ G z):D.tT (fun z=>F z+G z) z=D.tT F z+D.tT G z:=by
 rw [LDat.tT,LDat.tT,LDat.tT,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [fderiv_fun_add hF hG,←J32,←smul_add]
 rfl
theorem LDat.tT_smul (t:ℝ) {F:(Fin m→ℝ)→W m V k} {z:Fin m→ℝ}
   (hF:DifferentiableAt ℝ F z):D.tT (fun z=>t•F z) z=t•D.tT F z:=by
 rw [LDat.tT,LDat.tT,Finset.smul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [fderiv_fun_const_smul hF,←J6,smul_comm t]
 rfl
noncomputable def LDat.sym (L:(Fin m→ℝ) →L[ℝ] ℝ) (z:Fin m→ℝ):(Fin m→ℝ) →L[ℝ] ℝ:=
 ∑ i,(D.ε i*D.β i z*L (Pi.single i 1))•(ContinuousLinearMap.proj i:(Fin m→ℝ) →L[ℝ] ℝ)
theorem LDat.sym_comb (a b:ℝ) (L L':(Fin m→ℝ) →L[ℝ] ℝ) (z:Fin m→ℝ):
   D.sym (a•L+b•L') z=a•D.sym L z+b•D.sym L' z:=by
 rw [LDat.sym,LDat.sym,LDat.sym,Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>?_
 have h:(a•L+b•L') (Pi.single i 1)=a*L (Pi.single i 1)+b*L' (Pi.single i 1):=rfl
 rw [h]
 module
theorem LDat.dT_smul_fun {φ:(Fin m→ℝ)→ℝ} {F:(Fin m→ℝ)→W m V k} {z:Fin m→ℝ}
   (hφ:DifferentiableAt ℝ φ z) (hF:DifferentiableAt ℝ F z):
   D.dT (fun z=>φ z•F z) z=φ z•D.dT F z+wedge (D.sym (fderiv ℝ φ z) z) (F z):=by
 rw [LDat.dT,LDat.dT,LDat.sym,J133,Finset.smul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>?_
 have h:fderiv ℝ (fun z=>φ z•F z) z (Pi.single i 1)=
     φ z•fderiv ℝ F z (Pi.single i 1)+fderiv ℝ φ z (Pi.single i 1)•F z:=by
   rw [fderiv_fun_smul hφ hF]
   rfl
 rw [LDat.At,LDat.At,h,J50,←J6,←J6,←J32]
 congr 1
 module
theorem LDat.dT_order {f g:(Fin m→ℝ)→ℝ} {F:(Fin m→ℝ)→W m V k} {z:Fin m→ℝ}
   (hf:DifferentiableAt ℝ f z) (hg:DifferentiableAt ℝ g z) (hF:DifferentiableAt ℝ F z):
   D.dT (fun z=>(f z*g z)•F z) z-f z•D.dT (fun z=>g z•F z) z-
     g z•D.dT (fun z=>f z•F z) z+(f z*g z)•D.dT F z=0:=by
 rw [D.dT_smul_fun (hf.fun_mul hg) hF,D.dT_smul_fun hf hF,D.dT_smul_fun hg hF,
   fderiv_fun_mul hf hg,D.sym_comb,J53,J50,J50]
 module
end r1local
section r1glob
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)] [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 {k:ℕ}
theorem lE_add (p:M) (η η':EValuedForm m M V E k) (z:Fin m→ℝ):
   localEForm V p (η+η').toFun z=localEForm V p η.toFun z+localEForm V p η'.toFun z:=by
 ext v; exact map_add ((trivializationAt V E p).continuousLinearMapAt ℝ _) _ _
theorem lE_sub (p:M) (η η':EValuedForm m M V E k) (z:Fin m→ℝ):
   localEForm V p (η-η').toFun z=localEForm V p η.toFun z-localEForm V p η'.toFun z:=by
 ext v; exact map_sub ((trivializationAt V E p).continuousLinearMapAt ℝ _) _ _
theorem lE_smul (p:M) (t:ℝ) (η:EValuedForm m M V E k) (z:Fin m→ℝ):
   localEForm V p (t•η).toFun z=t•localEForm V p η.toFun z:=by
 ext v; exact map_smul ((trivializationAt V E p).continuousLinearMapAt ℝ _) t _
theorem lE_zero (p:M) (z:Fin m→ℝ):
   localEForm V p (0:EValuedForm m M V E k).toFun z=0:=by
 ext v; exact map_zero ((trivializationAt V E p).continuousLinearMapAt ℝ _)
theorem lE_congr (p:M) {η η':∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x}
   {z:Fin m→ℝ} (h:η ((chartAt (Fin m→ℝ) p).symm z)=η' ((chartAt (Fin m→ℝ) p).symm z)):
   localEForm V p η z=localEForm V p η' z:=by
 ext v
 exact congrArg (fun w:(TangentSpace 𝓘(ℝ,Fin m→ℝ) ((chartAt (Fin m→ℝ) p).symm z))
   [⋀^Fin k]→L[ℝ] E ((chartAt (Fin m→ℝ) p).symm z)=>
     (trivializationAt V E p).continuousLinearMapAt ℝ _ (w (fun i=>dS p z (v i)))) h
theorem J170 {ι:Type} (s:Finset ι) (f:ι→EValuedForm m M V E k) (x:M):
   (∑ q∈s,f q).toFun x=∑ q∈s,(f q).toFun x:=
 _root_.map_sum (⟨⟨fun η=>η.toFun x,rfl⟩,fun _ _=>rfl⟩:
   EValuedForm m M V E k →+ (TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x) f s
theorem J114 [FiniteDimensional ℝ V]
   (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ) (hθ:SmoothOne θ)
   {η η':EValuedForm m M V E k} {x:M} (h:η.toFun x=η'.toFun x):
   (wedgeForm θ hθ η).toFun x=(wedgeForm θ hθ η').toFun x:=by
 have h1:rep V x η.toFun x=rep V x η'.toFun x:=by
   ext v
   exact congrArg (fun w:(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] E x=>
     (trivializationAt V E x).continuousLinearMapAt ℝ _ (w v)) h
 exact congrArg (fun w:W m V k=>(((trivializationAt V E x).symmL ℝ x).compContinuousAlternatingMap
   (wedge (oneAt θ x) w):(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin (k+1)]→L[ℝ] E x)) h1
theorem J68 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] (f:SmoothFun m M) (p:M)
   {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target):
   ContDiffAt ℝ ∞ (fun z=>f.1 ((chartAt (Fin m→ℝ) p).symm z)) z:=by
 have a:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) ∞ (chartAt (Fin m→ℝ) p).symm z:=
   (contMDiffOn_chart_symm (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=p)).contMDiffAt
     ((chartAt (Fin m→ℝ) p).open_target.mem_nhds hz)
 exact contMDiffAt_iff_contDiffAt.1 (f.2.contMDiffAt.comp z a)
end r1glob
section r1gdat
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin m→ℝ) M]
 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)] [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] {k:ℕ} (Δ:GDat m V E)
theorem GDat.ball2 (q:Δ.ι):Metric.closedBall (Δ.L q).c (2*(Δ.L q).r) ⊆
   Metric.closedBall (Δ.L q).c (3*(Δ.L q).r):=
 Metric.closedBall_subset_closedBall (by linarith [(Δ.L q).hr])
theorem GDat.sub2 (q:Δ.ι):Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)⊆ldom m V E (Δ.p q):=
 (Δ.ball2 q).trans (Δ.hbox q)
theorem GDat.lE_diff (q:Δ.ι) (η:EValuedForm m M V E k) {z:Fin m→ℝ}
   (hz:z∈ldom m V E (Δ.p q)):DifferentiableAt ℝ (localEForm V (Δ.p q) η.toFun) z:=
 (J48 η (Δ.p q) hz).differentiableAt (by simp)
noncomputable def GDat.T (q:Δ.ι) (η:EValuedForm m M V E k):EValuedForm m M V E (k+1):=
 ofLocalForm (Δ.p q) ((Δ.L q).tT (localEForm V (Δ.p q) η.toFun))
   ((Δ.L q).tT_smooth fun _ hz=>J48 η (Δ.p q) (Δ.sub2 q hz))
   (isCompact_closedBall _ _) (Δ.sub2 q) (fun _ hz=>(Δ.L q).tT_zero _ hz)
theorem GDat.T_loc (q:Δ.ι) (η:EValuedForm m M V E k) {z:Fin m→ℝ}
   (hz:z∈ldom m V E (Δ.p q)):localEForm V (Δ.p q) (Δ.T q η).toFun z=
     (Δ.L q).tT (localEForm V (Δ.p q) η.toFun) z:=
 J30 _ _ _ _ _ _ hz
theorem GDat.T_off (q:Δ.ι) (η:EValuedForm m M V E k) {x:M}
   (hx:x∉(chartAt (Fin m→ℝ) (Δ.p q)).symm '' Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)):
   (Δ.T q η).toFun x=0:=
 J21 _ _ _ _ _ _ hx
theorem GDat.T_add (q:Δ.ι) (η η':EValuedForm m M V E k):
   Δ.T q (η+η')=Δ.T q η+Δ.T q η':=by
 symm
 refine J77 (Δ.p q) _ _ _ _ _ _ (fun y hy=>?_) fun z hz=>?_
 · change (Δ.T q η).toFun y+(Δ.T q η').toFun y=0
   rw [Δ.T_off q η hy,Δ.T_off q η' hy,add_zero]
 · have hl:=Δ.sub2 q hz
   rw [lE_add,Δ.T_loc q η hl,Δ.T_loc q η' hl,funext (lE_add (Δ.p q) η η'),
     (Δ.L q).tT_add (Δ.lE_diff q η hl) (Δ.lE_diff q η' hl)]
theorem GDat.T_smul (q:Δ.ι) (t:ℝ) (η:EValuedForm m M V E k):
   Δ.T q (t•η)=t•Δ.T q η:=by
 symm
 refine J77 (Δ.p q) _ _ _ _ _ _ (fun y hy=>?_) fun z hz=>?_
 · change t•(Δ.T q η).toFun y=0
   rw [Δ.T_off q η hy,smul_zero]
 · have hl:=Δ.sub2 q hz
   rw [lE_smul,Δ.T_loc q η hl,funext (lE_smul (Δ.p q) t η),
     (Δ.L q).tT_smul t (Δ.lE_diff q η hl)]
noncomputable def GDat.D:EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k+1) where
 toFun η:=wedgeForm Δ.θ Δ.hθ η+∑ q∈@Finset.univ Δ.ι Δ.fin,Δ.T q η
 map_add' η η':=by
   rw [Finset.sum_congr rfl fun q _=>Δ.T_add q η η',Finset.sum_add_distrib,_root_.map_add]
   abel
 map_smul' t η:=by
   rw [Finset.sum_congr rfl fun q _=>Δ.T_smul q t η,←Finset.smul_sum,_root_.map_smul,
     ←smul_add]
   rfl
theorem GDat.D_toFun (η:EValuedForm m M V E k) (x:M):(Δ.D η).toFun x=
   (wedgeForm Δ.θ Δ.hθ η).toFun x+∑ q∈@Finset.univ Δ.ι Δ.fin,(Δ.T q η).toFun x:=by
 rw [←J170]
 rfl
theorem GDat.D_off (η:EValuedForm m M V E k) {x:M}
   (hx:∀ q,x∉(chartAt (Fin m→ℝ) (Δ.p q)).symm ''
     Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)):
   (Δ.D η).toFun x=(wedgeForm Δ.θ Δ.hθ η).toFun x:=by
 rw [Δ.D_toFun,Finset.sum_eq_zero fun q _=>Δ.T_off q η (hx q),add_zero]
theorem GDat.D_near (q:Δ.ι) (η:EValuedForm m M V E k) {x:M}
   (hx:x∈(chartAt (Fin m→ℝ) (Δ.p q)).symm '' Metric.closedBall (Δ.L q).c (3*(Δ.L q).r)):
   (Δ.D η).toFun x=(wedgeForm Δ.θ Δ.hθ η+Δ.T q η).toFun x:=by
 rw [Δ.D_toFun,Finset.sum_eq_single q]
 · rfl
 · intro q' _ hq
   refine Δ.T_off q' η fun h=>?_
   exact Set.disjoint_left.1 (Δ.hdisj q' q hq) (Set.image_mono (Δ.ball2 q') h) hx
 · intro h
   exact absurd (@Finset.mem_univ Δ.ι Δ.fin q) h
theorem GDat.D_loc_closed (q:Δ.ι) (η:EValuedForm m M V E k) {z:Fin m→ℝ}
   (hz:z∈Metric.closedBall (Δ.L q).c (3*(Δ.L q).r)):
   localEForm V (Δ.p q) (Δ.D η).toFun z=
     (Δ.L q).dT (localEForm V (Δ.p q) η.toFun) z:=by
 rw [lE_congr (Δ.p q) (Δ.D_near q η ⟨z,hz,rfl⟩),lE_add,Δ.T_loc q η (Δ.hbox q hz),
   J79,Δ.hloc q z hz,LDat.dT_eq]
theorem GDat.D_loc (q:Δ.ι) (η:EValuedForm m M V E k) {z:Fin m→ℝ}
   (hz:z∈Metric.ball (Δ.L q).c (3*(Δ.L q).r)):
   localEForm V (Δ.p q) (Δ.D η).toFun z=
     (Δ.L q).dT (localEForm V (Δ.p q) η.toFun) z:=
 Δ.D_loc_closed q η (Metric.ball_subset_closedBall hz)
theorem GDat.ext_cases {ζ ζ':EValuedForm m M V E k}
   (h1:∀ q,∀ z∈Metric.ball (Δ.L q).c (3*(Δ.L q).r),
     localEForm V (Δ.p q) ζ.toFun z=localEForm V (Δ.p q) ζ'.toFun z)
   (h2:∀ x,(∀ q,x∉(chartAt (Fin m→ℝ) (Δ.p q)).symm ''
     Metric.closedBall (Δ.L q).c (2*(Δ.L q).r))→ζ.toFun x=ζ'.toFun x):ζ=ζ':=by
 refine J67 fun x=>?_
 by_cases hx:∀ q,x∉(chartAt (Fin m→ℝ) (Δ.p q)).symm ''
     Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)
 · exact h2 x hx
 · push Not at hx
   obtain ⟨q,z,hz,rfl⟩:=hx
   refine form_ext (J36 (Δ.sub2 q hz)) ?_
   rw [(chartAt (Fin m→ℝ) (Δ.p q)).right_inv (Δ.sub2 q hz).1]
   exact h1 q z (Metric.closedBall_subset_ball (by linarith [(Δ.L q).hr]) hz)
theorem GDat.D_D (η:EValuedForm m M V E k):Δ.D (Δ.D η)=0:=by
 refine Δ.ext_cases (fun q z hz=>?_) fun x hx=>?_
 · rw [Δ.D_loc q _ hz,lE_zero]
   have h:localEForm V (Δ.p q) (Δ.D η).toFun =ᶠ[nhds z]
       (Δ.L q).dT (localEForm V (Δ.p q) η.toFun):=by
     filter_upwards [Metric.isOpen_ball.mem_nhds hz] with z' hz'
     exact Δ.D_loc q η hz'
   rw [(Δ.L q).dT_congr1 h]
   exact (Δ.L q).dT_dT Metric.isOpen_ball (fun z' hz'=>(J48 η (Δ.p q)
     (Δ.hbox q (Metric.ball_subset_closedBall hz'))).contDiffWithinAt) hz
 · rw [Δ.D_off _ hx,J114 Δ.θ Δ.hθ (Δ.D_off η hx),J125]
theorem GDat.D_order:IsDiffOpOrderOne (Δ.D (k:=k)):=by
 intro f g η
 refine Δ.ext_cases (fun q z hz=>?_) fun x hx=>?_
 · have hl:=Δ.hbox q (Metric.ball_subset_closedBall hz)
   rw [lE_add,lE_sub,lE_sub,J12,J12,J12,
     Δ.D_loc q _ hz,Δ.D_loc q _ hz,Δ.D_loc q _ hz,Δ.D_loc q _ hz,lE_zero,
     funext (J12 (Δ.p q) (mulFun f g) η),funext (J12 (Δ.p q) f η),
     funext (J12 (Δ.p q) g η)]
   exact (Δ.L q).dT_order ((J68 f (Δ.p q) hl.1).differentiableAt (by simp))
     ((J68 g (Δ.p q) hl.1).differentiableAt (by simp)) (Δ.lE_diff q η hl)
 · change (Δ.D (smulFun (mulFun f g) η)).toFun x-f.1 x•(Δ.D (smulFun g η)).toFun x-
     g.1 x•(Δ.D (smulFun f η)).toFun x+(f.1 x*g.1 x)•(Δ.D η).toFun x=0
   rw [Δ.D_off _ hx,Δ.D_off _ hx,Δ.D_off _ hx,Δ.D_off _ hx,J41,
     J41,J41]
   change (f.1 x*g.1 x)•(wedgeForm Δ.θ Δ.hθ η).toFun x-
     f.1 x•g.1 x•(wedgeForm Δ.θ Δ.hθ η).toFun x-
     g.1 x•f.1 x•(wedgeForm Δ.θ Δ.hθ η).toFun x+
     (f.1 x*g.1 x)•(wedgeForm Δ.θ Δ.hθ η).toFun x=0
   rw [smul_smul,smul_smul,mul_comm (g.1 x) (f.1 x)]
   abel
end r1gdat
end KD
namespace KD
theorem quot_equiv {Γ W:Type} [AddCommGroup Γ] [Module ℝ Γ] [AddCommGroup W] [Module ℝ W]
   (Z B P:Submodule ℝ Γ) (Φ:Γ →ₗ[ℝ] W) (hBZ:B≤Z) (h1:∀ z∈Z,∃ b∈B,z-b∈P)
   (h2:∀ w,∃ z∈Z,z∈P∧Φ z=w) (h3:∀ z∈Z,z∈P→(Φ z=0↔z∈B)):
   Nonempty ((Z ⧸ B.comap Z.subtype) ≃ₗ[ℝ] W):=by
 let f:(Z⊓P:Submodule ℝ Γ) →ₗ[ℝ] (Z ⧸ B.comap Z.subtype):=
   (B.comap Z.subtype).mkQ.comp (Submodule.inclusion inf_le_left)
 let g:(Z⊓P:Submodule ℝ Γ) →ₗ[ℝ] W:=Φ.comp (Z⊓P:Submodule ℝ Γ).subtype
 have hf:Function.Surjective f:=by
   intro y
   obtain ⟨⟨z,hz⟩,rfl⟩:=(B.comap Z.subtype).mkQ_surjective y
   obtain ⟨b,hb,hzb⟩:=h1 z hz
   refine ⟨⟨z-b,Z.sub_mem hz (hBZ hb),hzb⟩,?_⟩
   refine (Submodule.Quotient.eq _).2 ?_
   show z-b-z∈B
   rw [sub_sub_cancel_left]
   exact B.neg_mem hb
 have hg:Function.Surjective g:=by
   intro w
   obtain ⟨z,hz,hzP,hw⟩:=h2 w
   exact ⟨⟨z,hz,hzP⟩,hw⟩
 have hk:LinearMap.ker f=LinearMap.ker g:=by
   ext ⟨z,hz,hzP⟩
   rw [LinearMap.mem_ker,LinearMap.mem_ker]
   refine Iff.trans (Submodule.Quotient.mk_eq_zero _) ?_
   exact (h3 z hz hzP).symm
 exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans
   ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg))⟩
theorem J65 {m:ℕ} (D:KDat m) (z:Fin m→ℝ):
   z∉Metric.ball D.c D.r↔∃ i,D.r≤|z i-D.c i|:=by
 rw [Metric.mem_ball,dist_pi_lt_iff D.hr]
 simp [Real.dist_eq]
theorem LDat.dT_zero_off {m:ℕ} (D:LDat m) {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
   {F:(Fin m→ℝ)→W m V k} (h0:∀ z,z∉Metric.closedBall D.c (2*D.r)→F z=0)
   {z:Fin m→ℝ} (hz:z∉Metric.closedBall D.c (2*D.r)):D.dT F z=0:=by
 have h1:F =ᶠ[nhds z] 0:=by
   filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
   exact h0 w hw
 rw [D.dT_congr h1,D.dT_eq_dK (Submodule.zero_mem _),KDat.dK_zero]
 rfl
section gdat
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin m→ℝ) M]
 [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 {E:M→Type} [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)] [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)] {k:ℕ}
noncomputable def locLin (p:M):EValuedForm m M V E k →ₗ[ℝ] ((Fin m→ℝ)→W m V k) where
 toFun η:=localEForm V p η.toFun
 map_add' η₁ η₂:=by
   ext z v; exact _root_.map_add ((trivializationAt V E p).continuousLinearMapAt ℝ _) _ _
 map_smul' c η:=by
   ext z v; exact _root_.map_smul ((trivializationAt V E p).continuousLinearMapAt ℝ _) c _
theorem J38 (p:M) (η:EValuedForm m M V E k) (z:Fin m→ℝ)
   (h:η.toFun ((chartAt (Fin m→ℝ) p).symm z)=0):localEForm V p η.toFun z=0:=by
 ext v
 show (trivializationAt V E p).continuousLinearMapAt ℝ _
   (η.toFun ((chartAt (Fin m→ℝ) p).symm z) _)=0
 rw [h]
 exact _root_.map_zero ((trivializationAt V E p).continuousLinearMapAt ℝ _)
theorem J99 {p x:M} (η:EValuedForm m M V E k) (hx:x∈dom m V E p)
   (h:localEForm V p η.toFun (chartAt (Fin m→ℝ) p x)=0):η.toFun x=0:=by
 have h0:localEForm V p (0:EValuedForm m M V E k).toFun=0:=(locLin p).map_zero
 exact form_ext (η':=(0:EValuedForm m M V E k).toFun) hx (by rw [h,h0]; rfl)
theorem J86 {p:M} {z:Fin m→ℝ} (η:EValuedForm m M V E k) (hz:z∈ldom m V E p)
   (h:localEForm V p η.toFun z=0):η.toFun ((chartAt (Fin m→ℝ) p).symm z)=0:=
 J99 η (J36 hz) (by rwa [(chartAt (Fin m→ℝ) p).right_inv hz.1])
theorem J73 {x:M} (η:EValuedForm m M V E k) (h:rep V x η.toFun x=0):
   η.toFun x=0:=by
 refine J99 (p:=x) η (J44 x) ?_
 rw [J17,(chartAt (Fin m→ℝ) x).left_inv (mem_chart_source _ x),h]
 rfl
theorem J72 {x:M} (p:M) (η:EValuedForm m M V E k) (h:η.toFun x=0):
   rep V p η.toFun x=0:=by
 ext v
 rw [J91,h]
 exact _root_.map_zero ((trivializationAt V E p).continuousLinearMapAt ℝ _)
theorem rep_sub (p x:M) (η η':EValuedForm m M V E k):
   rep V p (η-η').toFun x=rep V p η.toFun x-rep V p η'.toFun x:=by
 ext v
 exact _root_.map_sub ((trivializationAt V E p).continuousLinearMapAt ℝ _) _ _
variable (Δ:GDat m V E)
def GDat.supp (s:∀ _:Δ.ι,Set (Fin m→ℝ)) (k:ℕ):Submodule ℝ (EValuedForm m M V E k) where
 carrier:={η | ∀ x,(∀ q,x∉(chartAt (Fin m→ℝ) (Δ.p q)).symm '' s q)→η.toFun x=0}
 add_mem':=fun {η η'} h h' x hx=>by
   show η.toFun x+η'.toFun x=0
   rw [h x hx,h' x hx,add_zero]
 zero_mem':=fun x _=>rfl
 smul_mem':=fun c η h x hx=>by
   show c•η.toFun x=0
   rw [h x hx,smul_zero]
def GDat.Gs (k:ℕ):Submodule ℝ (EValuedForm m M V E k):=
 Δ.supp (fun q=>Metric.ball (Δ.L q).c (Δ.L q).r) k
def GDat.Ks (k:ℕ):Submodule ℝ (EValuedForm m M V E k):=
 Δ.supp (fun q=>Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)) k
theorem GDat.ball_sub (q:Δ.ι):Metric.ball (Δ.L q).c (Δ.L q).r ⊆
   Metric.closedBall (Δ.L q).c (2*(Δ.L q).r):=
 Metric.ball_subset_closedBall.trans
   (Metric.closedBall_subset_closedBall (by linarith [(Δ.L q).hr]))
theorem GDat.cb_sub (q:Δ.ι):Metric.closedBall (Δ.L q).c (2*(Δ.L q).r) ⊆
   Metric.closedBall (Δ.L q).c (3*(Δ.L q).r):=
 Metric.closedBall_subset_closedBall (by linarith [(Δ.L q).hr])
theorem GDat.cb_sub_ball (q:Δ.ι):Metric.closedBall (Δ.L q).c (2*(Δ.L q).r) ⊆
   Metric.ball (Δ.L q).c (3*(Δ.L q).r):=
 Metric.closedBall_subset_ball (by linarith [(Δ.L q).hr])
theorem GDat.Gs_le:Δ.Gs k≤Δ.Ks k:=fun η h x hx=>
 h x fun q hq=>hx q (Set.image_mono (Δ.ball_sub q) hq)
theorem GDat.not_img {q:Δ.ι} {z:Fin m→ℝ}
   (hz:z∈Metric.closedBall (Δ.L q).c (3*(Δ.L q).r)) (s:∀ _:Δ.ι,Set (Fin m→ℝ))
   (hs:∀ q,s q⊆Metric.closedBall (Δ.L q).c (3*(Δ.L q).r)) (q':Δ.ι)
   (h:q=q'→z∉s q):
   (chartAt (Fin m→ℝ) (Δ.p q)).symm z∉(chartAt (Fin m→ℝ) (Δ.p q')).symm '' s q':=by
 rintro ⟨w,hw,hwz⟩
 by_cases hq:q=q'
 · subst hq
   have:w=z:=(chartAt (Fin m→ℝ) (Δ.p q)).symm.injOn (Δ.hbox q (hs q hw)).1
     (Δ.hbox q hz).1 hwz
   exact h rfl (this ▸ hw)
 · exact Set.disjoint_left.1 (Δ.hdisj q q' hq) ⟨z,hz,rfl⟩ ⟨w,hs q' hw,hwz⟩
noncomputable def GDat.loc (q:Δ.ι) (η:EValuedForm m M V E k):(Fin m→ℝ)→W m V k:=
 (Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)).indicator (localEForm V (Δ.p q) η.toFun)
theorem GDat.loc_in (q:Δ.ι) (η:EValuedForm m M V E k) {z:Fin m→ℝ}
   (hz:z∈Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)):
   Δ.loc q η z=localEForm V (Δ.p q) η.toFun z:=Set.indicator_of_mem hz _
theorem GDat.loc_off (q:Δ.ι) (η:EValuedForm m M V E k) (z:Fin m→ℝ)
   (hz:z∉Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)):Δ.loc q η z=0:=
 Set.indicator_of_notMem hz _
theorem GDat.loc_sub (q:Δ.ι) (η η':EValuedForm m M V E k):
   Δ.loc q (η-η')=Δ.loc q η-Δ.loc q η':=by
 have h:localEForm V (Δ.p q) (η-η').toFun=
     localEForm V (Δ.p q) η.toFun-localEForm V (Δ.p q) η'.toFun:=(locLin (Δ.p q)).map_sub η η'
 rw [GDat.loc,h,Set.indicator_sub']
 rfl
theorem GDat.loc_zero (q:Δ.ι):Δ.loc q (0:EValuedForm m M V E k)=0:=by
 have h:localEForm V (Δ.p q) (0:EValuedForm m M V E k).toFun=0:=(locLin (Δ.p q)).map_zero
 rw [GDat.loc,h,Set.indicator_zero']
theorem GDat.loc_eq {q:Δ.ι} {η:EValuedForm m M V E k} (hη:η∈Δ.Ks k) {z:Fin m→ℝ}
   (hz:z∈Metric.closedBall (Δ.L q).c (3*(Δ.L q).r)):
   Δ.loc q η z=localEForm V (Δ.p q) η.toFun z:=by
 by_cases h:z∈Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)
 · exact Δ.loc_in q η h
 · rw [Δ.loc_off q η z h,J38 _ _ _ (hη _ fun q'=>
     Δ.not_img hz _ Δ.cb_sub q' fun _=>h)]
theorem GDat.loc_smooth (q:Δ.ι) {η:EValuedForm m M V E k} (hη:η∈Δ.Ks k):
   ContDiff ℝ ∞ (Δ.loc q η):=by
 rw [contDiff_iff_contDiffAt]
 intro z
 by_cases hz:z∈Metric.ball (Δ.L q).c (3*(Δ.L q).r)
 · refine (J48 η (Δ.p q) (Δ.hbox q (Metric.ball_subset_closedBall hz))).congr_of_eventuallyEq ?_
   filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
   exact Δ.loc_eq hη (Metric.ball_subset_closedBall hw)
 · have h1:Δ.loc q η =ᶠ[nhds z] fun _=>0:=by
     filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
       (fun h=>hz (Δ.cb_sub_ball q h))] with w hw
     exact Δ.loc_off q η w hw
   exact contDiffAt_const.congr_of_eventuallyEq h1
theorem GDat.loc_mem (q:Δ.ι) {η:EValuedForm m M V E k} (hη:η∈Δ.Gs k):
   Δ.loc q η∈(Δ.L q).S (W m V k):=by
 refine ⟨Δ.loc_smooth q (Δ.Gs_le hη),fun z hz=>?_⟩
 rw [←J65] at hz
 by_cases h:z∈Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)
 · rw [Δ.loc_in q η h]
   exact J38 _ _ _ (hη _ fun q'=>Δ.not_img (Δ.cb_sub q h) _
     (fun q=>(Δ.ball_sub q).trans (Δ.cb_sub q)) q' fun _=>hz)
 · exact Δ.loc_off q η z h
theorem GDat.mem_Gs {η:EValuedForm m M V E k} (hη:η∈Δ.Ks k)
   (h:∀ q,Δ.loc q η∈(Δ.L q).S (W m V k)):η∈Δ.Gs k:=by
 intro x hx
 by_cases h1:∃ q,x∈(chartAt (Fin m→ℝ) (Δ.p q)).symm ''
     Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)
 · obtain ⟨q,z,hz,rfl⟩:=h1
   refine J86 η (Δ.hbox q (Δ.cb_sub q hz)) ?_
   rw [←Δ.loc_in q η hz]
   exact (h q).2 z ((J65 _ z).1 fun hb=>hx q ⟨z,hb,rfl⟩)
 · exact hη x (not_exists.1 h1)
theorem GDat.eq_zero {η:EValuedForm m M V E k} (hη:η∈Δ.Ks k) (h:∀ q,Δ.loc q η=0):
   η=0:=by
 refine J67 fun x=>?_
 by_cases h1:∃ q,x∈(chartAt (Fin m→ℝ) (Δ.p q)).symm ''
     Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)
 · obtain ⟨q,z,hz,rfl⟩:=h1
   refine J86 η (Δ.hbox q (Δ.cb_sub q hz)) ?_
   rw [←Δ.loc_in q η hz,h q]
   rfl
 · exact hη x (not_exists.1 h1)
theorem GDat.D_Ks {η:EValuedForm m M V E k} (hη:η∈Δ.Ks k):Δ.D η∈Δ.Ks (k+1):=by
 intro x hx
 rw [Δ.D_off η hx]
 refine J73 _ ?_
 rw [J15,J72 x η (hη x hx),J13]
theorem GDat.loc_D (q:Δ.ι) {η:EValuedForm m M V E k} (hη:η∈Δ.Ks k):
   Δ.loc q (Δ.D η)=(Δ.L q).dT (Δ.loc q η):=by
 funext z
 by_cases hz:z∈Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)
 · rw [Δ.loc_in q _ hz,Δ.D_loc q η (Δ.cb_sub_ball q hz)]
   refine (Δ.L q).dT_congr ?_
   filter_upwards [Metric.isOpen_ball.mem_nhds (Δ.cb_sub_ball q hz)] with w hw
   exact (Δ.loc_eq hη (Metric.ball_subset_closedBall hw)).symm
 · rw [Δ.loc_off q _ z hz,(Δ.L q).dT_zero_off (Δ.loc_off q η) hz]
noncomputable def GDat.glue (F:∀ _:Δ.ι,(Fin m→ℝ)→W m V k)
   (hF:∀ q,ContDiff ℝ ∞ (F q)∧
     ∀ z,z∉Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)→F q z=0):EValuedForm m M V E k:=
 let _:=Δ.fin
 ∑ q,ofLocalForm (Δ.p q) (F q) (hF q).1 (isCompact_closedBall _ _)
   ((Δ.cb_sub q).trans (Δ.hbox q)) (hF q).2
theorem GDat.glue_Ks (F:∀ _:Δ.ι,(Fin m→ℝ)→W m V k)
   (hF:∀ q,ContDiff ℝ ∞ (F q)∧
     ∀ z,z∉Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)→F q z=0):
   Δ.glue F hF∈Δ.Ks k:=by
 let _:=Δ.fin
 refine Submodule.sum_mem _ fun q _ x hx=>?_
 exact J21 _ _ _ _ _ _ (hx q)
theorem GDat.loc_glue (F:∀ _:Δ.ι,(Fin m→ℝ)→W m V k)
   (hF:∀ q,ContDiff ℝ ∞ (F q)∧
     ∀ z,z∉Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)→F q z=0) (q:Δ.ι):
   Δ.loc q (Δ.glue F hF)=F q:=by
 let _:=Δ.fin
 funext z
 by_cases hz:z∈Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)
 · rw [Δ.loc_in q _ hz]
   have h1:localEForm V (Δ.p q) (Δ.glue F hF).toFun z=∑ q',localEForm V (Δ.p q)
       (ofLocalForm (E:=E) (Δ.p q') (F q') (hF q').1 (isCompact_closedBall _ _)
         ((Δ.cb_sub q').trans (Δ.hbox q')) (hF q').2).toFun z:=by
     have h2:=_root_.map_sum (locLin (V:=V) (E:=E) (k:=k) (Δ.p q)) (fun q'=>
       ofLocalForm (E:=E) (Δ.p q') (F q') (hF q').1 (isCompact_closedBall _ _)
         ((Δ.cb_sub q').trans (Δ.hbox q')) (hF q').2) Finset.univ
     have h3:=congrFun h2 z
     rw [Finset.sum_apply] at h3
     exact h3
   rw [h1,Finset.sum_eq_single q]
   · exact J30 _ _ _ _ _ _ (Δ.hbox q (Δ.cb_sub q hz))
   · intro q' _ hq
     refine J38 _ _ _ (J21 _ _ _ _ _ _ ?_)
     exact Δ.not_img (Δ.cb_sub q hz) (fun q=>Metric.closedBall (Δ.L q).c (2*(Δ.L q).r))
       Δ.cb_sub q' fun h=>absurd h.symm hq
   · intro h; exact absurd (Finset.mem_univ q) h
 · rw [Δ.loc_off q _ z hz,(hF q).2 z hz]
theorem GDat.S_off {q:Δ.ι} {F:(Fin m→ℝ)→W m V k} (hF:F∈(Δ.L q).S (W m V k)):
   ContDiff ℝ ∞ F∧∀ z,z∉Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)→F z=0:=
 ⟨hF.1,fun z hz=>hF.2 z ((J65 _ z).1 fun h=>hz (Δ.ball_sub q h))⟩
theorem GDat.glue_Gs (F:∀ _:Δ.ι,(Fin m→ℝ)→W m V k)
   (hF:∀ q,F q∈(Δ.L q).S (W m V k)):
   Δ.glue F (fun q=>Δ.S_off (hF q))∈Δ.Gs k:=
 Δ.mem_Gs (Δ.glue_Ks _ _) fun q=>by rw [Δ.loc_glue]; exact hF q
theorem GDat.reduce₀ {η:EValuedForm m M V E (k+1)} (h:Δ.D η∈Δ.Gs (k+2)):
   η-Δ.D (contrForm Δ.Y Δ.hY η)∈Δ.Ks (k+1):=by
 intro x hx
 refine J73 _ ?_
 have h1:wedge (oneAt Δ.θ x) (rep V x η.toFun x)=0:=by
   rw [←J15 Δ.θ Δ.hθ η x x]
   exact J72 x _ (by rw [←Δ.D_off η hx]; exact Δ.Gs_le h x hx)
 have h2:rep V x (Δ.D (contrForm Δ.Y Δ.hY η)).toFun x=
     wedge (oneAt Δ.θ x) (contr (vecAt Δ.Y x) (rep V x η.toFun x)):=by
   rw [←J140 Δ.Y Δ.hY η x x,←J15 Δ.θ Δ.hθ _ x x]
   ext v
   rw [J91,J91,Δ.D_off _ hx]
 have h3:=J26 (oneAt Δ.θ x) (vecAt Δ.Y x) (rep V x η.toFun x)
 have h4:contr (vecAt Δ.Y x) (0:W m V (k+1+1))=0:=rfl
 rw [h1,h4,zero_add,Δ.hY1 x hx,one_smul] at h3
 rw [rep_sub,h2,h3,sub_self]
theorem GDat.reduce {η:EValuedForm m M V E (k+1)} (h:Δ.D η∈Δ.Gs (k+2)):
   ∃ ζ:EValuedForm m M V E k,η-Δ.D ζ∈Δ.Gs (k+1):=by
 have h0:=Δ.reduce₀ h
 set η₁:=η-Δ.D (contrForm Δ.Y Δ.hY η) with hη₁
 have hD:Δ.D η₁=Δ.D η:=by rw [hη₁,_root_.map_sub,Δ.D_D,sub_zero]
 have h1:∀ q,∃ G:(Fin m→ℝ)→W m V k,ContDiff ℝ ∞ G∧
     (∀ z,z∉Metric.closedBall (Δ.L q).c (2*(Δ.L q).r)→G z=0)∧
     Δ.loc q η₁-(Δ.L q).dT G∈(Δ.L q).S (W m V (k+1)):=fun q=>by
   refine (Δ.L q).reduce (Δ.loc_smooth q h0) (Δ.loc_off q η₁) fun z hz=>?_
   rw [←Δ.loc_D q h0,hD]
   exact (Δ.loc_mem q h).2 z hz
 choose G hG1 hG2 hG3 using h1
 refine ⟨contrForm Δ.Y Δ.hY η+Δ.glue G fun q=>⟨hG1 q,hG2 q⟩,?_⟩
 rw [_root_.map_add,←sub_sub,←hη₁]
 refine Δ.mem_Gs (Submodule.sub_mem _ h0 (Δ.D_Ks (Δ.glue_Ks _ _))) fun q=>?_
 rw [Δ.loc_sub,Δ.loc_D q (Δ.glue_Ks _ _),Δ.loc_glue]
 exact hG3 q
theorem GDat.reduce_zero {η:EValuedForm m M V E 0} (h:Δ.D η∈Δ.Gs 1):η∈Δ.Gs 0:=by
 have h0:η∈Δ.Ks 0:=by
   intro x hx
   refine J73 _ ?_
   have h1:wedge (oneAt Δ.θ x) (rep V x η.toFun x)=0:=by
     rw [←J15 Δ.θ Δ.hθ η x x]
     exact J72 x _ (by rw [←Δ.D_off η hx]; exact Δ.Gs_le h x hx)
   have h3:=J43 (oneAt Δ.θ x) (vecAt Δ.Y x) (rep V x η.toFun x)
   rw [h1,Δ.hY1 x hx,one_smul] at h3
   exact h3.symm
 refine Δ.mem_Gs h0 fun q=>(Δ.L q).reduce_zero (Δ.loc_smooth q h0) (Δ.loc_off q η) fun z hz=>?_
 rw [←Δ.loc_D q h0]
 exact (Δ.loc_mem q h).2 z hz
theorem GDat.exists_Gs {η:EValuedForm m M V E k} (h:Δ.D η∈Δ.Gs (k+1)):
   ∃ η'∈Δ.Gs k,Δ.D η'=Δ.D η:=by
 cases k with
 | zero=>exact ⟨η,Δ.reduce_zero h,rfl⟩
 | succ k=>
   obtain ⟨ζ,hζ⟩:=Δ.reduce h
   exact ⟨_,hζ,by rw [_root_.map_sub,Δ.D_D,sub_zero]⟩
theorem GDat.dK_loc (q:Δ.ι) {η:EValuedForm m M V E k} (h:η∈Δ.Gs k):
   (Δ.L q).dK (Δ.loc q η)=Δ.loc q (Δ.D η):=by
 rw [Δ.loc_D q (Δ.Gs_le h),(Δ.L q).dT_eq_dK (Δ.loc_mem q h)]
noncomputable def GDat.Phi (k:ℕ):
   EValuedForm m M V E k →ₗ[ℝ] ({q:Δ.ι // (Δ.L q).κ=k}→V):=
 LinearMap.pi fun q=>((Δ.L q.1).Lam V k (q.2 ▸ (Δ.L q.1).hκ)).comp (locLin (Δ.p q.1))
theorem GDat.Phi_apply (η:EValuedForm m M V E k) (q:{q:Δ.ι // (Δ.L q).κ=k}) (hk:k≤ m):
   Δ.Phi k η q=(Δ.L q.1).Lam V k hk (Δ.loc q.1 η):=by
 have h1:(Δ.L q.1).c∈Metric.closedBall (Δ.L q.1).c (2*(Δ.L q.1).r):=
   Metric.mem_closedBall_self (by linarith [(Δ.L q.1).hr])
 show localEForm V (Δ.p q.1) η.toFun (Δ.L q.1).c (fr m k hk)=Δ.loc q.1 η (Δ.L q.1).c (fr m k hk)
 rw [Δ.loc_in q.1 η h1]
theorem GDat.Phi_surj (w:{q:Δ.ι // (Δ.L q).κ=k}→V):
   ∃ z:EValuedForm m M V E k,Δ.D z=0∧z∈Δ.Gs k∧Δ.Phi k z=w:=by
 have h1:∀ q,∃ F∈(Δ.L q).S (W m V k),(Δ.L q).dK F=0∧
     ∀ (h:(Δ.L q).κ=k) (hk:k≤ m),(Δ.L q).Lam V k hk F=w ⟨q,h⟩:=by
   intro q
   by_cases h:(Δ.L q).κ=k
   · obtain ⟨F,hF,hd,hL⟩:=(Δ.L q).Lam_surj h.symm (h ▸ (Δ.L q).hκ) (w ⟨q,h⟩)
     exact ⟨F,hF,hd,fun _ _=>hL⟩
   · exact ⟨0,Submodule.zero_mem _,KDat.dK_zero _,fun h'=>absurd h' h⟩
 choose F hF hd hL using h1
 have hG:=Δ.glue_Gs F hF
 refine ⟨_,?_,hG,?_⟩
 · refine Δ.eq_zero (Δ.D_Ks (Δ.Gs_le hG)) fun q=>?_
   rw [←Δ.dK_loc q hG,Δ.loc_glue,hd q]
 · funext q
   rw [Δ.Phi_apply _ q (q.2 ▸ (Δ.L q.1).hκ),Δ.loc_glue]
   exact hL q.1 q.2 _
theorem GDat.Phi_zero_iff {z:EValuedForm m M V E (k+1)} (hz:Δ.D z=0) (hG:z∈Δ.Gs (k+1)):
   Δ.Phi (k+1) z=0↔∃ η:EValuedForm m M V E k,Δ.D η=z:=by
 constructor
 · intro h
   have h1:∀ q,∃ G∈(Δ.L q).S (W m V k),(Δ.L q).dK G=Δ.loc q z:=by
     intro q
     have hd:(Δ.L q).dK (Δ.loc q z)=0:=by rw [Δ.dK_loc q hG,hz,Δ.loc_zero]
     by_cases hq:(Δ.L q).κ=k+1
     · have hk:k+1≤ m:=hq ▸ (Δ.L q).hκ
       obtain ⟨G,hG1,hG2⟩:=(Δ.L q).Lam_inj hq.symm hk (Δ.loc_mem q hG) hd (by
         rw [←Δ.Phi_apply z ⟨q,hq⟩ hk,h]; rfl)
       exact ⟨G,hG1,hG2.symm⟩
     · exact (Δ.L q).H_ne (Ne.symm hq) (Δ.loc_mem q hG) hd
   choose G hG1 hG2 using h1
   have hg:=Δ.glue_Gs G hG1
   refine ⟨_,sub_eq_zero.1 (Δ.eq_zero (Submodule.sub_mem _ (Δ.D_Ks (Δ.Gs_le hg)) (Δ.Gs_le hG))
     fun q=>?_)⟩
   rw [Δ.loc_sub,←Δ.dK_loc q hg,Δ.loc_glue,hG2,sub_self]
 · rintro ⟨η,rfl⟩
   obtain ⟨η',hη',he⟩:=Δ.exists_Gs hG
   funext q
   rw [←he,Δ.Phi_apply _ q (q.2 ▸ (Δ.L q.1).hκ),←Δ.dK_loc q.1 hη']
   exact (Δ.L q.1).Lam_dK q.2.symm _ _
theorem GDat.Phi_zero {z:EValuedForm m M V E 0} (hz:Δ.D z=0) (hG:z∈Δ.Gs 0)
   (h:Δ.Phi 0 z=0):z=0:=by
 refine Δ.eq_zero (Δ.Gs_le hG) fun q=>?_
 have hd:(Δ.L q).dK (Δ.loc q z)=0:=by rw [Δ.dK_loc q hG,hz,Δ.loc_zero]
 by_cases hq:(Δ.L q).κ=0
 · exact (Δ.L q).Lam_inj_zero hq.symm (Nat.zero_le m) (Δ.loc_mem q hG) hd (by
     rw [←Δ.Phi_apply z ⟨q,hq⟩ (Nat.zero_le m),h]; rfl)
 · exact (Δ.L q).H_zero hq (Δ.loc_mem q hG) hd
theorem GDat.coh (k:ℕ):Nonempty (ComplexCohomology (fun k=>Δ.D (k:=k)) k ≃ₗ[ℝ]
   ({q:Δ.ι // (Δ.L q).κ=k}→V)):=by
 cases k with
 | zero=>
   refine quot_equiv (LinearMap.ker (Δ.D (k:=0))) ⊥ (Δ.Gs 0) (Δ.Phi 0) bot_le ?_ ?_ ?_
   · intro z hz
     refine ⟨0,Submodule.zero_mem _,?_⟩
     rw [sub_zero]
     refine Δ.reduce_zero ?_
     rw [LinearMap.mem_ker.1 hz]
     exact Submodule.zero_mem _
   · intro w
     obtain ⟨z,h1,h2,h3⟩:=Δ.Phi_surj w
     exact ⟨z,h1,h2,h3⟩
   · intro z hz hG
     rw [Submodule.mem_bot]
     exact ⟨Δ.Phi_zero hz hG,fun h=>by rw [h,_root_.map_zero]⟩
 | succ k=>
   refine quot_equiv (LinearMap.ker (Δ.D (k:=k+1))) (LinearMap.range (Δ.D (k:=k)))
     (Δ.Gs (k+1)) (Δ.Phi (k+1)) ?_ ?_ ?_ ?_
   · rintro _ ⟨η,rfl⟩
     exact Δ.D_D η
   · intro z hz
     obtain ⟨ζ,hζ⟩:=Δ.reduce (η:=z) (by
       rw [LinearMap.mem_ker.1 hz]; exact Submodule.zero_mem _)
     exact ⟨_,⟨ζ,rfl⟩,hζ⟩
   · intro w
     obtain ⟨z,h1,h2,h3⟩:=Δ.Phi_surj w
     exact ⟨z,h1,h2,h3⟩
   · intro z hz hG
     exact Δ.Phi_zero_iff hz hG
end gdat
end KD
namespace KD
section vec
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem J62 {f:M→ℝ} (hf:ContMDiff 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,ℝ) ∞ f) (p:M)
   {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target):
   ContDiffAt ℝ ∞ (fun z=>f ((chartAt (Fin m→ℝ) p).symm z)) z:=by
 have a:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) ∞ (chartAt (Fin m→ℝ) p).symm z:=
   (contMDiffOn_chart_symm (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=p)).contMDiffAt
     ((chartAt (Fin m→ℝ) p).open_target.mem_nhds hz)
 exact contMDiffAt_iff_contDiffAt.1 ((hf _).comp z a)
theorem J57 (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ)
   (Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   localOne p θ z (localVec p Y z)=oneAt θ ((chartAt (Fin m→ℝ) p).symm z)
     (vecAt Y ((chartAt (Fin m→ℝ) p).symm z)):=by
 change oneAt θ _ (dS p z (dE p _ _))=_
 rw [J16 p hz]
theorem J119 {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (hθ:SmoothOne θ)
   {Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x} (hY:SmoothVec Y) {P U:Set M}
   (hP:IsClosed P) (hU:IsOpen U) (hPU:P⊆U)
   (h:∀ x,x∉P→ oneAt θ x (vecAt Y x)≠0):
   ∃ Y':∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x,SmoothVec Y'∧
     ∀ x,x∉U→ oneAt θ x (vecAt Y' x)=1:=by
 obtain ⟨χ,h0,h1,-⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Fin m→ℝ) (n:=⊤)
   hP hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hPU)
 let g:M→ℝ:=fun x=>χ x*(oneAt θ x (vecAt Y x))⁻¹
 let Y':∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x:=fun x=>(g x•vecAt Y x:Fin m→ℝ)
 have hYv:∀ x,vecAt Y' x=g x•vecAt Y x:=fun x=>rfl
 refine ⟨Y',?_,?_⟩
 · intro x₀
   have ht:chartAt (Fin m→ℝ) x₀ x₀∈(chartAt (Fin m→ℝ) x₀).target:=mem_chart_target _ x₀
   have hl:∀ z,localVec x₀ Y' z=g ((chartAt (Fin m→ℝ) x₀).symm z)•localVec x₀ Y z:=by
     intro z
     change dE x₀ _ (vecAt Y' _)=_
     rw [hYv,ContinuousLinearMap.map_smul]
     rfl
   have hs:(chartAt (Fin m→ℝ) x₀).symm (chartAt (Fin m→ℝ) x₀ x₀)=x₀:=
     (chartAt (Fin m→ℝ) x₀).left_inv (mem_chart_source _ x₀)
   by_cases hx:x₀∈P
   · have hc:ContinuousAt (chartAt (Fin m→ℝ) x₀).symm (chartAt (Fin m→ℝ) x₀ x₀):=
       (chartAt (Fin m→ℝ) x₀).continuousAt_symm ht
     have h0':∀ᶠ x in nhds x₀,χ x=0:=h0.filter_mono (nhds_le_nhdsSet hx)
     refine (contDiffAt_const (c:=(0:Fin m→ℝ))).congr_of_eventuallyEq ?_
     have h2:=hc.eventually (by rw [hs]; exact h0')
     filter_upwards [h2] with z hz
     rw [hl z]
     simp [g,hz]
   · have h2:ContDiffAt ℝ ∞ (fun z=>g ((chartAt (Fin m→ℝ) x₀).symm z))
         (chartAt (Fin m→ℝ) x₀ x₀):=by
       have h3:ContDiffAt ℝ ∞ (fun z=>localOne x₀ θ z (localVec x₀ Y z))
           (chartAt (Fin m→ℝ) x₀ x₀):=(hθ x₀).clm_apply (hY x₀)
       have h4:localOne x₀ θ (chartAt (Fin m→ℝ) x₀ x₀)
           (localVec x₀ Y (chartAt (Fin m→ℝ) x₀ x₀))≠0:=by
         rw [J57 θ Y x₀ ht,hs]; exact h x₀ hx
       refine ((J62 χ.contMDiff x₀ ht).mul (h3.inv h4)).congr_of_eventuallyEq ?_
       filter_upwards [(chartAt (Fin m→ℝ) x₀).open_target.mem_nhds ht] with z hz
       change χ _*(oneAt θ _ (vecAt Y _))⁻¹=χ _*(localOne x₀ θ z (localVec x₀ Y z))⁻¹
       rw [J57 θ Y x₀ hz]
     refine (h2.smul (hY x₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z=>?_)
     exact hl z
 · intro x hx
   have h2:χ x=1:=h1.self_of_nhdsSet x hx
   rw [hYv,ContinuousLinearMap.map_smul,smul_eq_mul]
   change χ x*_*_=1
   rw [h2,one_mul]
   exact inv_mul_cancel₀ (h x fun hp=>hx (hPU hp))
end vec
end KD
namespace KD
theorem J154 (r:ℝ) (hr:0< r):∃ a:ℝ→ℝ,ContDiff ℝ ∞ a∧(∀ s,|s|< r→0<a s)∧
   ∀ s,r≤|s|→a s=0:=by
 refine ⟨fun s=>expNegInvGlue (r^2-s^2),?_,fun s hs=>?_,fun s hs=>?_⟩
 · exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
 · refine expNegInvGlue.pos_of_pos ?_
   have:=sq_lt_sq' (by linarith [abs_nonneg s]:-r < |s|) hs
   rw [sq_abs] at this; linarith
 · refine expNegInvGlue.zero_of_nonpos ?_
   have:=pow_le_pow_left₀ hr.le hs 2
   rw [sq_abs] at this; linarith
theorem J168 (r:ℝ) (hr:0< r):∃ b:ℝ→ℝ,ContDiff ℝ ∞ b∧(∀ s,|s|≤ r→b s=1)∧
   ∀ s,2*r≤|s|→b s=0:=by
 refine ⟨fun s=>Real.smoothTransition ((4*r^2-s^2)/(3*r^2)),?_,fun s hs=>?_,
   fun s hs=>?_⟩
 · exact Real.smoothTransition.contDiff.comp
     ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
 · refine Real.smoothTransition.one_of_one_le ?_
   have:=pow_le_pow_left₀ (abs_nonneg s) hs 2
   rw [sq_abs] at this
   rw [le_div_iff₀ (by positivity)]; linarith
 · refine Real.smoothTransition.zero_of_nonpos ?_
   have:=pow_le_pow_left₀ (by positivity) hs 2
   rw [sq_abs] at this
   refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
   nlinarith
theorem exists_degrees {ι:Type} [Fintype ι] (m:ℕ) (b:ℕ→ℕ)
   (h:Fintype.card ι=∑ k∈Finset.range (m+1),b k):
   ∃ κ:ι→ℕ,(∀ q,κ q≤ m)∧∀ k,k≤ m→Nat.card {q // κ q=k}=b k:=by
 have h1:Fintype.card ι=Fintype.card (Σ k:Fin (m+1),Fin (b k)):=by
   rw [h,Fintype.card_sigma,Finset.sum_range]; simp
 let e:ι ≃ Σ k:Fin (m+1),Fin (b k):=Fintype.equivOfCardEq h1
 refine ⟨fun q=>(e q).1,fun q=>Nat.lt_succ_iff.1 (e q).1.2,fun k hk=>?_⟩
 let f:{q // ((e q).1:ℕ)=k} ≃ {x:Σ k:Fin (m+1),Fin (b k) // x.1=⟨k,Nat.lt_succ_of_le hk⟩}:=
   e.subtypeEquiv fun q=>by rw [Fin.ext_iff]
 rw [Nat.card_congr f,Nat.card_congr (Equiv.sigmaSubtype _)]
 simp
theorem J9 {m k:ℕ} (hk:m<k):
   ∀ w:(Fin m→ℝ) [⋀^Fin k]→L[ℝ] ℝ,w=0:=by
 intro w
 ext v
 refine w.toAlternatingMap.map_linearDependent v fun h=>?_
 have:=h.fintype_card_le_finrank
 simp at this
 omega
theorem deRham_top {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M] {k:ℕ}
   (hk:m<k):Module.finrank ℝ (DeRhamCohomology m M k)=0:=by
 have h1:∀ a:SmoothForm m M k,a=0:=by
   intro a
   have:a.toFun=(0:SmoothForm m M k).toFun:=
     funext fun x=>(J9 hk (a.toFun x)).trans (J9 hk _).symm
   cases a; cases h:(0:SmoothForm m M k); simp_all
 have:Subsingleton (SmoothForm m M k):=⟨fun a b=>(h1 a).trans (h1 b).symm⟩
 have h2:Subsingleton (ClosedForm m M k):=inferInstance
 have h3:Subsingleton (DeRhamCohomology m M k):=
   ⟨fun a b=>by
     induction a using Submodule.Quotient.induction_on
     induction b using Submodule.Quotient.induction_on
     congr 1
     exact Subsingleton.elim _ _⟩
 exact Module.finrank_zero_of_subsingleton
theorem equiv_of_card {H C V S:Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
   [AddCommGroup C] [Module ℝ C] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Finite S]
   (h:Nat.card S=Module.finrank ℝ H) (e:Nonempty (C ≃ₗ[ℝ] (S→V))):
   Nonempty (C ≃ₗ[ℝ] (H ⊗[ℝ] V)):=by
 obtain ⟨e⟩:=e
 have:=Fintype.ofFinite S
 refine ⟨e.trans (LinearEquiv.ofFinrankEq _ _ ?_)⟩
 rw [Module.finrank_tensorProduct,Module.finrank_pi_fintype,←h]
 simp
end KD
namespace KD
structure TopInput (m:ℕ) (M:Type) [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
   [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] where
 ι:Type
 fin:Fintype ι
 p:ι→M
 inj:Function.Injective p
 ε:ι→Fin m→ℝ
 hε:∀ q i,ε q i≠0
 R:ℝ
 hR:0<R
 θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ
 hθ:SmoothOne θ
 Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x
 hY:SmoothVec Y
 hloc:∀ q,∀ z∈Metric.closedBall (chartAt (Fin m→ℝ) (p q) (p q)) R,localOne (p q) θ z=
   ∑ j,(ε q j*(z j-chartAt (Fin m→ℝ) (p q) (p q) j))•
     (ContinuousLinearMap.proj j:(Fin m→ℝ) →L[ℝ] ℝ)
 hpos:∀ x,x∉Set.range p→ oneAt θ x (vecAt Y x)≠0
 hfin:∀ k,FiniteDimensional ℝ (DeRhamCohomology m M k)
 hcard:Fintype.card ι=
   ∑ k∈Finset.range (m+1),Module.finrank ℝ (DeRhamCohomology m M k)
section
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
 (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
 (E:M→Type) [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
theorem J134 {ι:Type} [Fintype ι] (p:ι→M) (hp:Function.Injective p) {R:ℝ}
   (hR:0<R):∃ r:ℝ,0< r∧3*r≤R∧
     (∀ q,Metric.closedBall (chartAt (Fin m→ℝ) (p q) (p q)) (3*r)⊆ldom m V E (p q))∧
     ∀ q q',q≠q'→Disjoint
       ((chartAt (Fin m→ℝ) (p q)).symm '' Metric.closedBall (chartAt (Fin m→ℝ) (p q) (p q)) (3*r))
       ((chartAt (Fin m→ℝ) (p q')).symm '' Metric.closedBall (chartAt (Fin m→ℝ) (p q') (p q'))
         (3*r)):=by
 classical
 obtain ⟨O,hO,hOd⟩:=(Set.toFinite (Set.range p)).t2_separation
 have h1:∀ q,∃ s:ℝ,0<s∧Metric.closedBall (chartAt (Fin m→ℝ) (p q) (p q)) s ⊆
     ldom m V E (p q)∩(chartAt (Fin m→ℝ) (p q)).symm ⁻¹' O (p q):=by
   intro q
   refine Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
     ((J74 (p q)).mem_nhds (J52 (J44 (p q)))) ?_)
   refine ((chartAt (Fin m→ℝ) (p q)).continuousAt_symm (mem_chart_target _ (p q))).preimage_mem_nhds ?_
   rw [(chartAt (Fin m→ℝ) (p q)).left_inv (mem_chart_source _ (p q))]
   exact (hO (p q)).2.mem_nhds (hO (p q)).1
 choose s hs hsub using h1
 obtain ⟨t,ht,hts⟩:∃ t:ℝ,0<t∧∀ q,t≤ s q:=by
   rcases isEmpty_or_nonempty ι with h | h
   · exact ⟨1,one_pos,fun q=>h.elim q⟩
   · obtain ⟨q0,hq0⟩:=Finite.exists_min s
     exact ⟨s q0,hs q0,hq0⟩
 have hm:3*(min t R/3)=min t R:=by ring
 refine ⟨min t R/3,by have:=lt_min ht hR; positivity,by rw [hm]; exact min_le_right _ _,
   fun q=>?_,fun q q' hqq=>?_⟩
 · rw [hm]
   exact (Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (hts q))).trans
     ((hsub q).trans Set.inter_subset_left)
 · rw [hm]
   have hi:∀ q,(chartAt (Fin m→ℝ) (p q)).symm ''
       Metric.closedBall (chartAt (Fin m→ℝ) (p q) (p q)) (min t R)⊆O (p q):=by
     rintro q _ ⟨z,hz,rfl⟩
     exact (hsub q (Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (hts q)) hz)).2
   exact (hOd ⟨q,rfl⟩ ⟨q',rfl⟩ (hp.ne hqq)).mono (hi q) (hi q')
end
section
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
 (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 (E:M→Type) [∀ x,TopologicalSpace (E x)] [∀ x,AddCommGroup (E x)]
 [∀ x,Module ℝ (E x)] [∀ x,IsTopologicalAddGroup (E x)] [∀ x,ContinuousSMul ℝ (E x)]
 [TopologicalSpace (TotalSpace V E)] [FiberBundle V E] [VectorBundle ℝ V E]
 [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,Fin m→ℝ)]
theorem exists_gdat (T:TopInput m M) (κ:T.ι→ℕ) (hκ:∀ q,κ q≤ m):
   ∃ Δ:GDat m V E,∃ e:Δ.ι ≃ T.ι,∀ q,(Δ.L q).κ=κ (e q):=by
 letI:=T.fin
 obtain ⟨r,hr,hrR,hbox,hdis⟩:=J134 (m:=m) V E T.p T.inj T.hR
 obtain ⟨a,ha,hpos,hz⟩:=J154 r hr
 obtain ⟨b,hb,hb1,hb0⟩:=J168 r hr
 have hsm:∀ q,Metric.ball (chartAt (Fin m→ℝ) (T.p q) (T.p q)) (2*r) ⊆
     (chartAt (Fin m→ℝ) (T.p q)).target:=fun q z hz=>
   (hbox q (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))).1
 obtain ⟨Y,hY,hY1⟩:=J119 T.hθ T.hY (P:=Set.range T.p)
   (U:=⋃ q,(chartAt (Fin m→ℝ) (T.p q)).symm ''
     Metric.ball (chartAt (Fin m→ℝ) (T.p q) (T.p q)) (2*r))
   (Set.finite_range T.p).isClosed
   (isOpen_iUnion fun q=>(chartAt (Fin m→ℝ) (T.p q)).symm.isOpen_image_of_subset_source
     Metric.isOpen_ball (hsm q))
   (by
     rintro _ ⟨q,rfl⟩
     exact Set.mem_iUnion.2 ⟨q,_,Metric.mem_ball_self (by linarith),
       (chartAt (Fin m→ℝ) (T.p q)).left_inv (mem_chart_source _ _)⟩)
   T.hpos
 refine ⟨{
   ι:=T.ι
   fin:=T.fin
   p:=T.p
   L:=fun q=>
     { κ:=κ q
       hκ:=hκ q
       ε:=T.ε q
       hε:=T.hε q
       c:=chartAt (Fin m→ℝ) (T.p q) (T.p q)
       r:=r
       hr:=hr
       a:=a
       ha:=ha
       hpos:=hpos
       hz:=hz
       cut:=b
       hcut:=hb
       cut_one:=hb1
       cut_zero:=hb0 }
   θ:=T.θ
   hθ:=T.hθ
   Y:=Y
   hY:=hY
   hbox:=hbox
   hdisj:=hdis
   hloc:=fun q z hz=>T.hloc q z (Metric.closedBall_subset_closedBall hrR hz)
   hY1:=fun x hx=>hY1 x fun h=>?_ },Equiv.refl _,fun q=>rfl⟩
 obtain ⟨q,z,hz,rfl⟩:=Set.mem_iUnion.1 h
 exact hx q ⟨z,Metric.ball_subset_closedBall hz,rfl⟩
theorem exists_diff (T:TopInput m M):
   ∃ (d:∀ k:ℕ,EValuedForm m M V E k →ₗ[ℝ] EValuedForm m M V E (k+1)),
       (∀ k:ℕ,IsDiffOpOrderOne (d k))∧
       (∀ (k:ℕ) (η:EValuedForm m M V E k),d (k+1) (d k η)=0)∧
       (∀ k:ℕ,Nonempty (ComplexCohomology d k ≃ₗ[ℝ] (DeRhamCohomology m M k ⊗[ℝ] V))):=by
 letI:=T.fin
 obtain ⟨κ,hκ,hcard⟩:=exists_degrees (ι:=T.ι) m
   (fun k=>Module.finrank ℝ (DeRhamCohomology m M k)) T.hcard
 obtain ⟨Δ,e,he⟩:=exists_gdat V E T κ hκ
 refine ⟨fun k=>Δ.D (k:=k),fun k=>Δ.D_order,fun k η=>Δ.D_D η,fun k=>?_⟩
 have:=T.hfin k
 letI:=Δ.fin
 refine equiv_of_card (S:={q:Δ.ι // (Δ.L q).κ=k}) ?_ (Δ.coh k)
 have h1:Nat.card {q:Δ.ι // (Δ.L q).κ=k}=Nat.card {q:T.ι // κ q=k}:=
   Nat.card_congr (e.subtypeEquiv fun q=>by rw [he q])
 rw [h1]
 by_cases hk:k≤ m
 · exact hcard k hk
 · rw [deRham_top (not_le.1 hk)]
   have:IsEmpty {q:T.ι // κ q=k}:=⟨fun q=>hk (q.2 ▸ hκ q.1)⟩
   exact Nat.card_of_isEmpty
end
end KD
theorem main_of_topology (H:∀ (m:ℕ) (M:Type) [TopologicalSpace M] [T2Space M]
   [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Fin m→ℝ) M]
   [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M],Nonempty (KD.TopInput m M)):
   type_of% @OMA.S_mo_339762.main:=by
 intro m M _ _ _ _ _ _ V _ _ _ E _ _ _ _ _ _ _ _ _
 obtain ⟨T⟩:=H m M
 exact KD.exists_diff V E T
namespace KD
section poincare
variable {m:ℕ} {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k:ℕ}
theorem J172 {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   {G:Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F:E × ℝ→G)
   (hF:ContDiff ℝ ∞ F) (z:E):HasFDerivAt (fun z=>∫ t in (0:ℝ)..1,F (z,t))
     (∫ t in (0:ℝ)..1,(fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) z:=by
 have h1:ContDiff ℝ ∞ (fun p:E × ℝ=>(fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)):=
   (hF.fderiv_right (m:=∞) le_rfl).clm_comp contDiff_const
 have hK:IsCompact (Metric.closedBall z 1 ×ˢ Set.Icc (0:ℝ) 1):=
   (isCompact_closedBall z 1).prod isCompact_Icc
 obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn h1.continuous.continuousOn
 have hcx:∀ x:E,Continuous fun t:ℝ=>(x,t):=fun x=>by fun_prop
 refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound:=fun _=>C)
   (F:=fun z t=>F (z,t))
   (F':=fun z t=>(fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
   (Metric.ball_mem_nhds z one_pos) ?_ ?_ ?_ ?_ ?_ ?_
 · exact Filter.Eventually.of_forall fun x=>(hF.continuous.comp (hcx x)).aestronglyMeasurable
 · exact (hF.continuous.comp (hcx z)).intervalIntegrable _ _
 · exact (h1.continuous.comp (hcx z)).aestronglyMeasurable
 · refine Filter.Eventually.of_forall fun t ht x hx=>hC (x,t) ⟨Metric.ball_subset_closedBall hx,?_⟩
   rw [Set.uIoc_of_le zero_le_one] at ht
   exact ⟨ht.1.le,ht.2⟩
 · exact intervalIntegrable_const
 · refine Filter.Eventually.of_forall fun t ht x hx=>?_
   exact ((hF.differentiable (by simp)) (x,t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
theorem globalize_compact {U:Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
   {O K:Set (Fin m→ℝ)} (hO:IsOpen O) (hK:IsCompact K) (hKO:K⊆O)
   {F:(Fin m→ℝ)→U} (hF:ContDiffOn ℝ ∞ F O):
   ∃ F':(Fin m→ℝ)→U,ContDiff ℝ ∞ F'∧∀ x∈K,F' =ᶠ[nhds x] F:=by
 obtain ⟨L,hL,hKL,hLO⟩:=exists_compact_between hK hO hKO
 obtain ⟨f,hf1,hf0,-⟩:=exists_contMDiffMap_one_nhds_of_subset_interior
   (n:=(⊤:ℕ∞)) 𝓘(ℝ,Fin m→ℝ) hK.isClosed hKL
 have hfs:ContDiff ℝ ∞ (fun x=>f x):=f.contMDiff.contDiff
 refine ⟨fun x=>f x•F x,contDiff_iff_contDiffAt.2 fun x=>?_,fun x hx=>?_⟩
 · by_cases hx:x∈L
   · exact hfs.contDiffAt.smul (hF.contDiffAt (hO.mem_nhds (hLO hx)))
   · refine (contDiffAt_const (c:=(0:U))).congr_of_eventuallyEq ?_
     filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
     rw [hf0 y hy,zero_smul]
 · filter_upwards [eventually_nhdsSet_iff_forall.mp hf1 x hx] with y hy
   rw [hy,one_smul]
theorem alt_cartan (f:(Fin m→ℝ) →L[ℝ] W m V (k+1)) (v:Fin m→ℝ):
   contr v (alternatizeUncurryFin f)+
     alternatizeUncurryFin ((contrL v:W m V (k+1) →L[ℝ] W m V k).comp f)=f v:=by
 ext u
 rw [ContinuousAlternatingMap.add_apply,J10,alternatizeUncurryFin_apply,
   alternatizeUncurryFin_apply,Fin.sum_univ_succ]
 have h:∀ i:Fin (k+1),(-1:ℤ)^(i.succ:Fin (k+2)).val•
     (f (Matrix.vecCons v u i.succ) (i.succ.removeNth (Matrix.vecCons v u)))=
     - ((-1:ℤ)^i.val•((contrL v:W m V (k+1) →L[ℝ] W m V k).comp f) (u i)
       (i.removeNth u)):=by
   intro i
   have:(i.succ.removeNth (Matrix.vecCons v u):Fin (k+1)→Fin m→ℝ)=
       Matrix.vecCons v (i.removeNth u):=by
     funext j
     refine Fin.cases ?_ (fun j=>?_) j
     · simp [Fin.removeNth]
     · simp [Fin.removeNth]
   rw [this,ContinuousLinearMap.comp_apply,J147,J10]
   simp [pow_succ]
 rw [Finset.sum_congr rfl fun i _=>h i]
 simp [Matrix.vecCons]
theorem J123 (f:(Fin m→ℝ) →L[ℝ] W m V 0) (v:Fin m→ℝ):
   contr v (alternatizeUncurryFin f)=f v:=by
 ext u
 rw [J10,alternatizeUncurryFin_apply]
 simp
section abstract_cone
variable {E Y G H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
 [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
 [NormedSpace ℝ H]
theorem J175 (F:E × ℝ→G) (z:E) (t:ℝ) (hF:DifferentiableAt ℝ F (z,t)):
   HasFDerivAt (fun z=>F (z,t))
     ((fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) z:=
 hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)
end abstract_cone
end poincare
end KD
namespace KD
section zero
variable {M:Type} [TopologicalSpace M] [ChartedSpace (Fin 0→ℝ) M]
theorem J34 {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
   (f:(Fin 0→ℝ)→F) (z:Fin 0→ℝ):ContDiffAt ℝ ∞ f z:=by
 have:f=fun _=>f 0:=funext fun x=>congrArg f (Subsingleton.elim _ _)
 rw [this]; exact contDiffAt_const
theorem J96:DiscreteTopology M:=by
 refine discreteTopology_iff_isOpen_singleton.2 fun x=>?_
 have:({x}:Set M)=(chartAt (Fin 0→ℝ) x).source:=by
   refine Set.Subset.antisymm (Set.singleton_subset_iff.2 (mem_chart_source _ x)) fun y hy=>?_
   exact (chartAt (Fin 0→ℝ) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
 rw [this]; exact (chartAt (Fin 0→ℝ) x).open_source
noncomputable def formZero:SmoothForm 0 M 0 →ₗ[ℝ] (M→ℝ) where
 toFun α x:=(α.toFun x:(Fin 0→ℝ) [⋀^Fin 0]→L[ℝ] ℝ) 0
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem J93:Function.Bijective (formZero (M:=M)):=by
 constructor
 · intro α β h
   have h1:α.toFun=β.toFun:=by
     funext x
     refine ContinuousAlternatingMap.ext fun v=>?_
     have h2:=congrFun h x
     have h3:v=0:=Subsingleton.elim _ _
     rw [h3]; exact h2
   cases α; cases β; congr
 · intro f
   exact ⟨⟨fun x=>(ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 0→ℝ) (Fin 0) (f x):
     (Fin 0→ℝ) [⋀^Fin 0]→L[ℝ] ℝ),fun x₀=>J34 _ _⟩,rfl⟩
theorem J120 (α:SmoothForm 0 M 0):α∈ClosedForm 0 M 0:=
 fun _=>J9 (by norm_num) _
theorem J108 [Fintype M]:
   Module.finrank ℝ (DeRhamCohomology 0 M 0)=Fintype.card M:=by
 have h0:Submodule.comap (ClosedForm 0 M 0).subtype (ExactForm 0 M 0)=⊥:=by
   change Submodule.comap (ClosedForm 0 M 0).subtype ⊥=⊥
   rw [Submodule.comap_bot]; exact Submodule.ker_subtype _
 have h1:ClosedForm 0 M 0=⊤:=eq_top_iff.2 fun α _=>J120 α
 let e:DeRhamCohomology 0 M 0 ≃ₗ[ℝ] (M→ℝ):=
   (Submodule.quotEquivOfEqBot _ h0).trans ((LinearEquiv.ofTop _ h1).trans
     (LinearEquiv.ofBijective formZero J93))
 rw [e.finrank_eq]; simp
theorem J112 [Finite M] (k:ℕ):FiniteDimensional ℝ (DeRhamCohomology 0 M k):=by
 rcases Nat.eq_zero_or_pos k with rfl | hk
 · have:FiniteDimensional ℝ (SmoothForm 0 M 0):=
     Module.Finite.of_injective formZero J93.1
   exact inferInstance
 · have h1:∀ a:SmoothForm 0 M k,a=0:=by
     intro a
     have:a.toFun=(0:SmoothForm 0 M k).toFun:=
       funext fun x=>(J9 hk (a.toFun x)).trans (J9 hk _).symm
     cases a; cases h:(0:SmoothForm 0 M k); simp_all
   have:Subsingleton (SmoothForm 0 M k):=⟨fun a b=>(h1 a).trans (h1 b).symm⟩
   exact inferInstance
theorem topInput_zero [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,Fin 0→ℝ) ∞ M]:
   Nonempty (TopInput 0 M):=by
 have:=J96 (M:=M)
 have:Finite M:=finite_of_compact_of_discrete
 letI:=Fintype.ofFinite M
 exact ⟨{
   ι:=M
   fin:=Fintype.ofFinite M
   p:=id
   inj:=Function.injective_id
   ε:=fun _ i=>i.elim0
   hε:=fun _ i=>i.elim0
   R:=1
   hR:=one_pos
   θ:=fun _=>0
   hθ:=fun _=>J34 _ _
   Y:=fun _=>0
   hY:=fun _=>J34 _ _
   hloc:=fun q z _=>by
     refine ContinuousLinearMap.ext fun v=>?_
     have h3:v=0:=Subsingleton.elim _ _
     rw [h3,_root_.map_zero,_root_.map_zero]
   hpos:=fun x hx=>absurd ⟨x,rfl⟩ hx
   hfin:=J112
   hcard:=by simpa using (J108 (M:=M)).symm }⟩
end zero
end KD
namespace KD
theorem J116:minSmoothness ℝ 2≤(∞:WithTop ℕ∞):=by
 rw [minSmoothness_of_isRCLikeNormedField]
 exact WithTop.coe_le_coe.2 (le_top:(2:ℕ∞)≤⊤)
section leibniz
variable {m k:ℕ} {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem J128 {A B X:Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
   [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X] (L:A →L[ℝ] B) {f:X→A} {z:X}
   (hf:ContDiffAt ℝ ∞ f z):ContDiffAt ℝ ∞ (fun z=>L (f z)) z:=
 L.contDiff.contDiffAt.comp z hf
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem J84 {w:(Fin m→ℝ)→W m V k} {z:Fin m→ℝ}
   (hw:ContDiffAt ℝ ∞ w z):ContDiffAt ℝ ∞ (extDeriv w) z:=by
 have h1:ContDiffAt ℝ ∞ (fderiv ℝ w) z:=hw.fderiv_right (m:=∞) le_rfl
 have h2:=J128 (alternatizeUncurryFinCLM ℝ (Fin m→ℝ) V (n:=k)) h1
 exact h2
end leibniz
section deRham
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M] {k:ℕ}
theorem J5 {α β:SmoothForm m M k} (h:∀ x,α.toFun x=β.toFun x):α=β:=by
 cases α; cases β; congr; exact funext h
noncomputable def atComp (α:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ) (y:M)
   (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):W m ℝ k:=
 ContinuousAlternatingMap.compContinuousLinearMap (α y:W m ℝ k) A
theorem J2 (p:M)
   (α:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ) (z:Fin m→ℝ):
   localScalarForm p α z=atComp α ((chartAt (Fin m→ℝ) p).symm z) (dS p z):=rfl
theorem J56 (p q:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source):
   ∀ᶠ w in nhds z,w∈(chartAt (Fin m→ℝ) p).target∧
     (chartAt (Fin m→ℝ) p).symm w∈(chartAt (Fin m→ℝ) q).source:=
 Filter.Eventually.and ((chartAt (Fin m→ℝ) p).open_target.mem_nhds hz)
   (((chartAt (Fin m→ℝ) p).continuousAt_symm hz).eventually
     ((chartAt (Fin m→ℝ) q).open_source.mem_nhds hq))
theorem J129 (α β:SmoothForm m M k) (x:M):
   extDerivAt (α+β) x=extDerivAt α x+extDerivAt β x:=by
 have h:localScalarForm x (α+β).toFun=
     localScalarForm x α.toFun+localScalarForm x β.toFun:=by
   ext z v; rfl
 exact (congrArg (fun w=>extDeriv w (chartAt (Fin m→ℝ) x x)) h).trans
   (extDeriv_add ((α.smooth x).differentiableAt (by simp)) ((β.smooth x).differentiableAt (by simp)))
theorem J113 (c:ℝ) (α:SmoothForm m M k) (x:M):
   extDerivAt (c•α) x=c•extDerivAt α x:=by
 have h:localScalarForm x (c•α).toFun=c•localScalarForm x α.toFun:=by
   ext z v; rfl
 exact (congrArg (fun w=>extDeriv w (chartAt (Fin m→ℝ) x x)) h).trans (extDeriv_smul c _)
variable [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem J28 (p q:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) q).source)
   (α:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ):
   localScalarForm p α z=
     (localScalarForm q α (trans p q z)).compContinuousLinearMap (fderiv ℝ (trans p q) z):=by
 rw [J2,J2,J24 p q hq,J90 p q hz hq]
 rfl
theorem J60 (α:SmoothForm m M k) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   ContDiffAt ℝ ∞ (localScalarForm p α.toFun) z:=by
 set y:=(chartAt (Fin m→ℝ) p).symm z with hy
 have hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) y).source:=mem_chart_source _ y
 have h1:ContDiffAt ℝ ∞ (fun w=>localScalarForm y α.toFun (trans p y w)) z:=
   ContDiffAt.comp z (g:=localScalarForm y α.toFun) (f:=trans p y) (α.smooth y)
     (J3 p y hz hq)
 have h2:=J25 h1 (J0 p y hz hq)
 refine h2.congr_of_eventuallyEq ?_
 filter_upwards [J56 p y hz hq] with w hw
 exact J28 p y hw.1 hw.2 α.toFun
theorem dE_self (y:M):dE (m:=m) y y=ContinuousLinearMap.id ℝ (Fin m→ℝ):=by
 have h:dE (m:=m) y y=tangentCoordChange 𝓘(ℝ,Fin m→ℝ) y y y:=
   mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ y)
 rw [h]
 exact ContinuousLinearMap.ext fun v=>tangentCoordChange_self (mem_extChartAt_source y)
theorem J78 (α:SmoothForm m M k) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   extDeriv (localScalarForm p α.toFun) z=
     atComp (extDerivAt α) ((chartAt (Fin m→ℝ) p).symm z) (dS p z):=by
 set y:=(chartAt (Fin m→ℝ) p).symm z with hy
 have hq:(chartAt (Fin m→ℝ) p).symm z∈(chartAt (Fin m→ℝ) y).source:=mem_chart_source _ y
 have h1:localScalarForm p α.toFun =ᶠ[nhds z] fun w=>
     (localScalarForm y α.toFun (trans p y w)).compContinuousLinearMap (fderiv ℝ (trans p y) w):=by
   filter_upwards [J56 p y hz hq] with w hw
   exact J28 p y hw.1 hw.2 α.toFun
 have hd:DifferentiableAt ℝ (localScalarForm y α.toFun) (trans p y z):=
   (α.smooth y).differentiableAt (by simp)
 have h2:fderiv ℝ (trans p y) z=dS p z:=by
   rw [J37 p y hz hq,←hy,dE_self]
   exact ContinuousLinearMap.id_comp _
 rw [h1.extDeriv_eq,extDeriv_pullback hd (J3 p y hz hq) J116,h2]
 rfl
noncomputable def dR:SmoothForm m M k →ₗ[ℝ] SmoothForm m M (k+1) where
 toFun α:=⟨extDerivAt α,fun x₀=>by
   refine (J84 (α.smooth x₀)).congr_of_eventuallyEq ?_
   filter_upwards [(chartAt (Fin m→ℝ) x₀).open_target.mem_nhds (mem_chart_target _ x₀)] with z hz
   exact (J78 α x₀ hz).symm⟩
 map_add' α β:=J5 fun x=>J129 α β x
 map_smul' c α:=J5 fun x=>J113 c α x
theorem J8 (α:SmoothForm m M k) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   localScalarForm p (dR α).toFun z=extDeriv (localScalarForm p α.toFun) z:=
 (J78 α p hz).symm
theorem dR_dR (α:SmoothForm m M k):dR (dR α)=0:=by
 refine J5 fun x=>?_
 have h:localScalarForm x (dR α).toFun =ᶠ[nhds (chartAt (Fin m→ℝ) x x)]
     extDeriv (localScalarForm x α.toFun):=by
   filter_upwards [(chartAt (Fin m→ℝ) x).open_target.mem_nhds (mem_chart_target _ x)] with z hz
   exact J8 α x hz
 exact h.extDeriv_eq.trans (extDeriv_extDeriv_apply (α.smooth x) J116)
theorem J89 (α:SmoothForm m M k):α∈ClosedForm m M k↔dR α=0:=
 ⟨fun h=>J5 fun x=>h x,fun h x=>congrFun (congrArg SmoothForm.toFun h) x⟩
theorem J97 (β:SmoothForm m M (k+1)):
   β∈ExactForm m M (k+1)↔∃ α:SmoothForm m M k,dR α=β:=
 ⟨fun ⟨α,h⟩=>⟨α,J5 fun x=>h x⟩,
   fun ⟨α,h⟩=>⟨α,fun x=>congrFun (congrArg SmoothForm.toFun h) x⟩⟩
theorem J18 (f:SmoothFun m M) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   ContDiffAt ℝ ∞ (fun z=>f.1 ((chartAt (Fin m→ℝ) p).symm z)) z:=by
 have a:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) ∞ (chartAt (Fin m→ℝ) p).symm z:=
   (contMDiffOn_chart_symm (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=p)).contMDiffAt
     ((chartAt (Fin m→ℝ) p).open_target.mem_nhds hz)
 exact contMDiffAt_iff_contDiffAt.1 ((f.2.contMDiffAt).comp z a)
noncomputable def smulS (f:SmoothFun m M):SmoothForm m M k →ₗ[ℝ] SmoothForm m M k where
 toFun α:=⟨fun x=>f.1 x•α.toFun x,fun x₀=>
   (J18 f x₀ (mem_chart_target _ x₀)).smul (α.smooth x₀)⟩
 map_add' α β:=J5 fun x=>smul_add (f.1 x) (α.toFun x) (β.toFun x)
 map_smul' c α:=J5 fun x=>smul_comm (f.1 x) c (α.toFun x)
theorem J106 (f:SmoothFun m M) (α:SmoothForm m M k) (x:M):
   (smulS f α).toFun x=f.1 x•α.toFun x:=rfl
end deRham
end KD
namespace KD
section ifdefs
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
noncomputable def jac (f:(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] ℝ)) (z:Fin m→ℝ):
   Matrix (Fin m) (Fin m) ℝ:=
 Matrix.of fun i j=>fderiv ℝ f z (Pi.single i 1) (Pi.single j 1)
noncomputable def zdet (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ) (x:M):ℝ:=
 (jac (localOne x θ) (chartAt (Fin m→ℝ) x x)).det
structure NDForm (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ):Prop where
 smooth:SmoothOne θ
 nondeg:∀ x,oneAt θ x=0→zdet θ x≠0
def zeros (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ):Set M:={x | oneAt θ x=0}
noncomputable def scount (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ) (U:Set M):ℤ:=
 ∑ᶠ x∈zeros θ∩U,(SignType.sign (zdet θ x):ℤ)
noncomputable def dfun (h:SmoothFun m M) (x:M):TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ:=
 mfderiv 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,ℝ) h.1 x
noncomputable def lin (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (y:Fin m→ℝ):M:=
 (chartAt (Fin m→ℝ) p).symm (chartAt (Fin m→ℝ) p p+L y)
structure MorseDat (m:ℕ) (M:Type) [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M] where
 h:SmoothFun m M
 S:Finset M
 crit:∀ x,x∈S↔oneAt (dfun h) x=0
 L:M→(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)
 I:M→Finset (Fin m)
 ρ:ℝ
 hρ:0<ρ
 tgt:∀ p∈S,∀ y:Fin m→ℝ,‖y‖≤ρ→
   chartAt (Fin m→ℝ) p p+L p y∈(chartAt (Fin m→ℝ) p).target
 quad:∀ p∈S,∀ y:Fin m→ℝ,‖y‖≤ρ→
   h.1 (lin p (L p) y)=h.1 p+∑ i,(if i∈I p then -1 else 1)*(y i)^2
 sgn:∀ p∈S,0<zdet (dfun h) p*(-1)^(I p).card
variable (m) in
def Van (G:Set M) (k:ℕ):Submodule ℝ (SmoothForm m M k) where
 carrier:={α | ∀ x∈G,α.toFun x=0}
 zero_mem':=fun _ _=>rfl
 add_mem':=fun {α β} ha hb x hx=>by
   change α.toFun x+β.toFun x=0
   rw [ha x hx,hb x hx,add_zero]
 smul_mem':=fun c {α} ha x hx=>by
   change c•α.toFun x=0
   rw [ha x hx,smul_zero]
variable [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
variable (m) in
noncomputable def relZ (G' G:Set M) (k:ℕ):Submodule ℝ (SmoothForm m M k):=
 Van m G' k⊓(Van m G (k+1)).comap (dR (m:=m) (M:=M) (k:=k))
variable (m) in
noncomputable def relB (G' G:Set M):(k:ℕ)→Submodule ℝ (SmoothForm m M k)
 | 0=>Van m G 0
 | k+1=>(Van m G' k).map (dR (m:=m) (M:=M) (k:=k))⊔Van m G (k+1)
variable (m) in
abbrev RelH (G' G:Set M) (k:ℕ):=
 (relZ m G' G k) ⧸ (relB m G' G k).comap (relZ m G' G k).subtype
variable (m) in
def RelFin (G' G:Set M) (χ:ℤ):Prop:=
 (∀ k,FiniteDimensional ℝ (RelH m G' G k))∧
   ∑ k∈Finset.range (m+1),(-1:ℤ)^k*(Module.finrank ℝ (RelH m G' G k):ℤ)=χ
end ifdefs
end KD
namespace KD
section gsec
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
omit [SecondCountableTopology M] [CompactSpace M] in
theorem glue_one {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (hθ:SmoothOne θ) (p:M)
   {K:Set (Fin m→ℝ)} (hK:IsCompact K) (hKt:K⊆(chartAt (Fin m→ℝ) p).target)
   {g:(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] ℝ)} (hg:ContDiffOn ℝ ∞ g (chartAt (Fin m→ℝ) p).target)
   (hgK:∀ z∈(chartAt (Fin m→ℝ) p).target,z∉K→ g z=localOne p θ z):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ,SmoothOne θ'∧
     (∀ z∈(chartAt (Fin m→ℝ) p).target,localOne p θ' z=g z)∧
     ∀ x,x∉(chartAt (Fin m→ℝ) p).symm '' K→θ' x=θ x:=by
 classical
 set e:=chartAt (Fin m→ℝ) p with he
 let θ₁:M→((Fin m→ℝ) →L[ℝ] ℝ):=fun x=>
   if x∈e.source then (g (e x)).comp (dE p x) else oneAt θ x
 let θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ:=θ₁
 have hone:∀ x,oneAt θ' x=θ₁ x:=fun x=>rfl
 have hcl:IsClosed (e.symm '' K):=(hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
 have hloc:∀ z∈e.target,localOne p θ' z=g z:=by
   intro z hz
   have h1:θ₁ (e.symm z)=(g z).comp (dE p (e.symm z)):=by
     simp only [θ₁,if_pos (e.map_target hz),e.right_inv hz]
   rw [localOne,hone,h1,ContinuousLinearMap.comp_assoc,dE_dS p hz,ContinuousLinearMap.comp_id]
 have hoff:∀ x,x∉e.symm '' K→ oneAt θ' x=oneAt θ x:=by
   intro x hx
   rw [hone]
   by_cases hxs:x∈e.source
   · have h1:e x∉K:=fun h2=>hx ⟨e x,h2,e.left_inv hxs⟩
     simp only [θ₁,if_pos hxs]
     rw [hgK _ (e.map_source hxs) h1,localOne,←he,e.left_inv hxs,ContinuousLinearMap.comp_assoc,
       dS_dE p hxs,ContinuousLinearMap.comp_id]
   · simp only [θ₁,if_neg hxs]
 refine ⟨θ',fun x=>?_,hloc,hoff⟩
 have hxt:=mem_chart_target (Fin m→ℝ) x
 have hx:=(chartAt (Fin m→ℝ) x).left_inv (mem_chart_source (Fin m→ℝ) x)
 by_cases hxs:x∈e.source
 · have hq:(chartAt (Fin m→ℝ) x).symm (chartAt (Fin m→ℝ) x x)∈e.source:=by rw [hx]; exact hxs
   have h1:localOne x θ' =ᶠ[nhds (chartAt (Fin m→ℝ) x x)] fun z=>
       (g (trans x p z)).comp (fderiv ℝ (trans x p) z):=by
     filter_upwards [J56 x p hxt hq] with z hz
     rw [J45 x p hz.1 hz.2,hloc]
     exact e.map_source hz.2
   refine ContDiffAt.congr_of_eventuallyEq ?_ h1
   refine ContDiffAt.clm_comp ?_ (J0 x p hxt hq)
   exact ContDiffAt.comp _ (hg.contDiffAt (e.open_target.mem_nhds (e.map_source hq)))
     (J3 x p hxt hq)
 · have h1:x∉e.symm '' K:=by
     rintro ⟨z,hz,rfl⟩
     exact hxs (e.map_target (hKt hz))
   have h2:∀ᶠ z in nhds (chartAt (Fin m→ℝ) x x),(chartAt (Fin m→ℝ) x).symm z∉e.symm '' K:=by
     have h3:=(chartAt (Fin m→ℝ) x).continuousAt_symm hxt
     have h4:(e.symm '' K)ᶜ∈nhds ((chartAt (Fin m→ℝ) x).symm (chartAt (Fin m→ℝ) x x)):=by
       rw [hx]
       exact hcl.isOpen_compl.mem_nhds h1
     exact h3.preimage_mem_nhds h4
   refine (hθ x).congr_of_eventuallyEq ?_
   filter_upwards [h2] with z hz
   rw [localOne,localOne,hoff _ hz]
theorem K173 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] ℝ) (u v:Fin m→ℝ):
   A u v=∑ k,∑ l,u k*A (Pi.single k 1) (Pi.single l 1)*v l:=by
 conv_lhs=>rw [pi_eq_sum_univ' u,pi_eq_sum_univ' v]
 simp only [_root_.map_sum,_root_.map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun l _=>?_
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun k _=>?_
 ring
omit [SecondCountableTopology M] [CompactSpace M] [T2Space M] in
theorem zdet_chart {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (hθ:SmoothOne θ) (p:M)
   {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target) (h0:localOne p θ z=0):
   ∃ c:ℝ,0<c∧zdet θ ((chartAt (Fin m→ℝ) p).symm z)=c*(jac (localOne p θ) z).det:=by
 set e:=chartAt (Fin m→ℝ) p with he
 set x:=e.symm z with hxd
 have hxs:x∈e.source:=e.map_target hz
 have hwt:=mem_chart_target (Fin m→ℝ) x
 have hx:=(chartAt (Fin m→ℝ) x).left_inv (mem_chart_source (Fin m→ℝ) x)
 set w:=chartAt (Fin m→ℝ) x x with hw
 have hq:(chartAt (Fin m→ℝ) x).symm w∈e.source:=by rw [hx]; exact hxs
 have htz:trans x p w=z:=by
   rw [trans,hx,←he,hxd,e.right_inv hz]
 set T:=fderiv ℝ (trans x p) w with hT
 have hTd:HasFDerivAt (trans x p) T w:=
   ((J3 x p hwt hq).differentiableAt (by simp)).hasFDerivAt
 have hfd:HasFDerivAt (localOne p θ) (fderiv ℝ (localOne p θ) z) (trans x p w):=by
   rw [htz]
   exact ((hθ.contDiffAt p hz).differentiableAt (by simp)).hasFDerivAt
 have hT2:HasFDerivAt (fderiv ℝ (trans x p)) (fderiv ℝ (fderiv ℝ (trans x p)) w) w:=
   ((J0 x p hwt hq).differentiableAt (by simp)).hasFDerivAt
 have hF:localOne x θ =ᶠ[nhds w] fun u=>(localOne p θ (trans x p u)).comp (fderiv ℝ (trans x p) u):=by
   filter_upwards [J56 x p hwt hq] with u hu
   exact J45 x p hu.1 hu.2 θ
 have hder:=(HasFDerivAt.clm_comp (hfd.comp w hTd) hT2).congr_of_eventuallyEq hF
 have hjac:∀ i j,jac (localOne x θ) w i j=
     fderiv ℝ (localOne p θ) z (T (Pi.single i 1)) (T (Pi.single j 1)):=by
   intro i j
   change fderiv ℝ (localOne x θ) w (Pi.single i 1) (Pi.single j 1)=_
   rw [hder.fderiv]
   change (localOne p θ (trans x p w)) (fderiv ℝ (fderiv ℝ (trans x p)) w (Pi.single i 1) (Pi.single j 1))+
     fderiv ℝ (localOne p θ) z (T (Pi.single i 1)) (T (Pi.single j 1))=_
   rw [htz,h0,ContinuousLinearMap.zero_apply,zero_add]
 set N:Matrix (Fin m) (Fin m) ℝ:=Matrix.of fun i k=>T (Pi.single i 1) k with hN
 have hmat:jac (localOne x θ) w=N*jac (localOne p θ) z*N.transpose:=by
   ext i j
   rw [hjac,K173,Matrix.mul_apply]
   simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
   rw [Finset.sum_comm]
   rfl
 have hNd:N.det≠0:=by
   have h1:N.transpose=LinearMap.toMatrix' (T:(Fin m→ℝ) →ₗ[ℝ] (Fin m→ℝ)):=by
     ext i j
     rfl
   rw [←Matrix.det_transpose,h1,LinearMap.det_toMatrix']
   intro h2
   refine (LinearMap.bot_lt_ker_of_det_eq_zero h2).ne' (LinearMap.ker_eq_bot'.2 fun v hv=>?_)
   have h3:T v=0:=hv
   rw [hT,J37 x p hwt hq,ContinuousLinearMap.comp_apply,hx] at h3
   have h4:=J33 p hxs (dS x w v)
   rw [h3,_root_.map_zero] at h4
   have h5:=J100 x hwt v
   rw [←h4,_root_.map_zero] at h5
   exact h5.symm
 refine ⟨N.det^2,by positivity,?_⟩
 change (jac (localOne x θ) w).det=_
 rw [hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
 ring
omit [T2Space M] [SecondCountableTopology M] in
theorem zeros_finite {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ):
   (zeros θ).Finite:=by
 by_contra hinf
 obtain ⟨x,_,hacc⟩:=Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_univ (Set.subset_univ _)
 rw [accPt_iff_frequently_nhdsNE] at hacc
 refine hacc ?_
 set e:=chartAt (Fin m→ℝ) x with he
 have hxs:x∈e.source:=mem_chart_source _ x
 have hxt:e x∈e.target:=e.map_source hxs
 have hx:e.symm (e x)=x:=e.left_inv hxs
 have hsm:ContDiffAt ℝ ∞ (localOne x θ) (e x):=hθ.smooth x
 have key:∀ᶠ z in nhdsWithin (e x) {e x}ᶜ,localOne x θ z≠0:=by
   by_cases h0:localOne x θ (e x)=0
   · have h1:oneAt θ x=0:=by
       ext1 v
       have h2:localOne x θ (e x) (dE x (e.symm (e x)) v)=0:=by rw [h0]; rfl
       rw [localOne,ContinuousLinearMap.comp_apply,J16 x hxt,←he,hx] at h2
       exact h2
     have h3:(jac (localOne x θ) (e x)).det≠0:=hθ.nondeg x h1
     refine (hsm.differentiableAt (by simp)).hasFDerivAt.eventually_ne ?_
     obtain ⟨κ,_,hκ⟩:=LinearMap.exists_antilipschitzWith
       (fderiv ℝ (localOne x θ) (e x):(Fin m→ℝ) →ₗ[ℝ] ((Fin m→ℝ) →L[ℝ] ℝ))
       (LinearMap.ker_eq_bot'.2 fun v hv=>by
         refine Matrix.eq_zero_of_vecMul_eq_zero h3 ?_
         funext j
         have h4:fderiv ℝ (localOne x θ) (e x) v (Pi.single j 1)=0:=by
           have h5:fderiv ℝ (localOne x θ) (e x) v=0:=hv
           rw [h5]; rfl
         rw [Pi.zero_apply,←h4]
         conv_rhs=>rw [pi_eq_sum_univ' v]
         simp [Matrix.vecMul,dotProduct,jac])
     exact ⟨κ,hκ⟩
   · exact (hsm.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
 have ht:Filter.Tendsto e (nhdsWithin x {x}ᶜ) (nhdsWithin (e x) {e x}ᶜ):=by
   refine tendsto_nhdsWithin_iff.2 ⟨(e.continuousAt hxs).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
   filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (e.open_source.mem_nhds hxs)] with y hy hys
   exact fun h1=>hy (e.injOn hys hxs h1)
 filter_upwards [ht.eventually key,nhdsWithin_le_nhds (e.open_source.mem_nhds hxs)] with y hy hys hyz
 refine hy ?_
 have h1:oneAt θ (e.symm (e y))=0:=by rw [e.left_inv hys]; exact hyz
 rw [localOne,←he,h1,ContinuousLinearMap.zero_comp]
end gsec
end KD
namespace KD
section aloc
variable {m:ℕ}
theorem a_sard {g:(Fin m→ℝ)→ℝ} {T:Set (Fin m→ℝ)} (hT:IsOpen T)
   (hg:ContDiffOn ℝ ∞ g T) {U:Set (Fin m→ℝ)} (hU:U∈nhds (0:Fin m→ℝ)):
   ∃ a∈U,∀ z∈T,(∀ i,fderiv ℝ g z (Pi.single i 1)+a i=0)→
     (jac (fderiv ℝ g) z).det≠0:=by
 classical
 set G:(Fin m→ℝ)→(Fin m→ℝ):=fun z i=>fderiv ℝ g z (Pi.single i 1) with hG
 set G':(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):=fun z=>
   ContinuousLinearMap.pi fun i=>
     (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ):Fin m→ℝ)).comp
       (fderiv ℝ (fderiv ℝ g) z) with hG'
 have hd:∀ z∈T,HasFDerivAt G (G' z) z:=by
   intro z hz
   have h1:ContDiffAt ℝ ∞ g z:=hg.contDiffAt (hT.mem_nhds hz)
   have h2:ContDiffAt ℝ 1 (fderiv ℝ g) z:=h1.fderiv_right (by norm_cast)
   have h3:HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z:=
     (h2.differentiableAt (by norm_num)).hasFDerivAt
   refine hasFDerivAt_pi.2 fun i=>?_
   exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ):Fin m→ℝ)).hasFDerivAt.comp z h3
 have hdet:∀ z,(G' z).det=(jac (fderiv ℝ g) z).det:=by
   intro z
   rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix',←Matrix.det_transpose]
   congr 1
 set S:Set (Fin m→ℝ):={z | z∈T∧(jac (fderiv ℝ g) z).det=0} with hS
 have h0:MeasureTheory.volume (G '' S)=0:=
   MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
     (fun z hz=>(hd z hz.1).hasFDerivWithinAt) (fun z hz=>by rw [hdet]; exact hz.2)
 have hU':(fun x:Fin m→ℝ => -x) ⁻¹' U∈nhds (0:Fin m→ℝ):=
   continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU)
 have h1:∃ b∈(fun x:Fin m→ℝ => -x) ⁻¹' U,b∉G '' S:=by
   by_contra hcon
   push Not at hcon
   have h2:=MeasureTheory.measure_mono (μ:=MeasureTheory.volume) hcon
   rw [h0] at h2
   exact (MeasureTheory.Measure.measure_pos_of_mem_nhds MeasureTheory.volume hU').ne' (le_antisymm h2 bot_le)
 obtain ⟨b,hb,hbS⟩:=h1
 refine ⟨-b,hb,fun z hz hza hd0=>hbS ⟨z,⟨hz,hd0⟩,?_⟩⟩
 funext i
 have:=hza i
 simp only [Pi.neg_apply] at this
 change fderiv ℝ g z (Pi.single i 1)=b i
 linarith
theorem K145 {A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] ℝ}
   (hA:(Matrix.of fun i j=>A (Pi.single i 1) (Pi.single j 1):Matrix (Fin m) (Fin m) ℝ).det≠0)
   {v:Fin m→ℝ} (hv:A v=0):v=0:=by
 refine Matrix.eq_zero_of_vecMul_eq_zero hA ?_
 funext j
 have h1:A v (Pi.single j 1)=0:=by rw [hv]; rfl
 rw [Pi.zero_apply,←h1]
 conv_rhs=>rw [show v=∑ i,v i•(Pi.single i 1:Fin m→ℝ) from pi_eq_sum_univ' v]
 simp [Matrix.vecMul,dotProduct,ContinuousLinearMap.sum_apply]
end aloc
end KD
namespace KD
section aloc
variable {m:ℕ}
theorem K168 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] ℝ) (hs:∀ u v,A u v=A v u)
   (hA:(Matrix.of fun i j=>A (Pi.single i 1) (Pi.single j 1):Matrix (Fin m) (Fin m) ℝ).det≠0):
   ∃ (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (I:Finset (Fin m)),∀ y,
     (1/2:ℝ)*A (L y) (L y)=∑ i,(if i∈I then -1 else 1)*(y i)^2:=by
 classical
 let B:LinearMap.BilinForm ℝ (Fin m→ℝ):=
   LinearMap.mk₂ ℝ (fun u v=>(1/2:ℝ)*A u v) (by intros; simp [mul_add])
     (by intros; simp; ring) (by intros; simp [mul_add]) (by intros; simp; ring)
 have hB:∀ u v,B u v=(1/2:ℝ)*A u v:=fun u v=>rfl
 have hsymm:∀ x y,QuadraticMap.associated (R:=ℝ) (LinearMap.BilinMap.toQuadraticMap B) x y=B x y:=by
   intro x y
   have hB1:∀ x y,B x y=B y x:=fun x y=>by rw [hB,hB,hs]
   exact LinearMap.congr_fun₂ (QuadraticMap.associated_left_inverse ℝ hB1) x y
 have hsep:(QuadraticMap.associated (R:=ℝ) (LinearMap.BilinMap.toQuadraticMap B)).SeparatingLeft:=by
   intro x hx
   refine K145 hA ?_
   ext1 y
   have:=hx y
   rw [hsymm,hB] at this
   simpa using this
 have key:∀ n:ℕ,n=m→(∃ w:Fin n→ℝ,(∀ i,w i = -1∨w i=1)∧
     QuadraticMap.Equivalent (LinearMap.BilinMap.toQuadraticMap B) (QuadraticMap.weightedSumSquares ℝ w))→
     ∃ (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (I:Finset (Fin m)),∀ y,
     (1/2:ℝ)*A (L y) (L y)=∑ i,(if i∈I then -1 else 1)*(y i)^2:=by
   rintro n rfl ⟨w,hw,⟨e⟩⟩
   refine ⟨e.symm.toLinearEquiv.toContinuousLinearEquiv,Finset.univ.filter fun i=>w i = -1,fun y=>?_⟩
   have h1:=e.symm.map_app y
   rw [LinearMap.BilinMap.toQuadraticMap_apply,hB,QuadraticMap.weightedSumSquares_apply] at h1
   refine Eq.trans h1 (Finset.sum_congr rfl fun i _=>?_)
   rcases hw i with h | h <;> simp [h,sq]
   norm_num
 exact key _ (Module.finrank_fin_fun ℝ) (QuadraticForm.equivalent_one_neg_one_weighted_sum_squared _ hsep)
end aloc
end KD
namespace KD
section aloc
variable {m:ℕ}
theorem K109 {g:(Fin m→ℝ)→ℝ} {c:Fin m→ℝ} (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ))
   (I:Finset (Fin m)) {C:ℝ}
   (h:∀ᶠ y in nhds (0:Fin m→ℝ),g (c+L y)=C+∑ i,(if i∈I then -1 else 1)*(y i)^2):
   fderiv ℝ g c=0∧0<(jac (fderiv ℝ g) c).det*(-1)^I.card:=by
 classical
 set s:Fin m→ℝ:=fun i=>if i∈I then -1 else 1 with hs
 set B:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=(L.symm:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) with hB
 set l:Fin m→((Fin m→ℝ) →L[ℝ] ℝ):=fun k=>(ContinuousLinearMap.proj k).comp B with hl
 have hlv:∀ k v,l k v=L.symm v k:=fun k v=>rfl
 have h1:∀ᶠ z in nhds c,g z=C+∑ i,s i*(l i (z-c))^2:=by
   have ht:Filter.Tendsto (fun z=>L.symm (z-c)) (nhds c) (nhds 0):=by
     have:Continuous fun z=>L.symm (z-c):=L.symm.continuous.comp (continuous_id.sub continuous_const)
     simpa using this.tendsto c
   filter_upwards [ht.eventually h] with z hz
   rw [L.apply_symm_apply,add_sub_cancel] at hz
   exact hz
 set F:(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] ℝ):=fun z=>∑ i,(2*s i*l i (z-c))•l i with hF
 have h2:∀ z,HasFDerivAt (fun z=>C+∑ i,s i*(l i (z-c))^2) (F z) z:=by
   intro z
   refine HasFDerivAt.const_add C ?_
   refine HasFDerivAt.fun_sum fun i _=>?_
   have h3:HasFDerivAt (fun z=>l i (z-c)) (l i) z:=
     ((l i).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)).congr_fderiv
       (ContinuousLinearMap.comp_id _)
   have h4:=(h3.pow 2).const_mul (s i)
   refine h4.congr_fderiv ?_
   ext v
   simp
   ring
 have h5:fderiv ℝ g =ᶠ[nhds c] F:=by
   filter_upwards [h1.eventually_nhds] with z hz
   exact ((h2 z).congr_of_eventuallyEq hz).fderiv
 have h6:HasFDerivAt F (∑ i,((2*s i)•l i).smulRight (l i)) c:=by
   refine HasFDerivAt.fun_sum fun i _=>?_
   have h3:HasFDerivAt (fun z=>2*s i*l i (z-c)) ((2*s i)•l i) c:=by
     have:=((l i).hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)).const_mul (2*s i)
     simpa using this
   exact h3.smul_const (l i)
 have h7:fderiv ℝ (fderiv ℝ g) c=∑ i,((2*s i)•l i).smulRight (l i):=by
   rw [h5.fderiv_eq,h6.fderiv]
 refine ⟨by rw [h5.eq_of_nhds,hF]; simp,?_⟩
 set N:Matrix (Fin m) (Fin m) ℝ:=Matrix.of fun i k=>l k (Pi.single i 1) with hN
 have h8:jac (fderiv ℝ g) c=N*Matrix.diagonal (fun k=>2*s k)*N.transpose:=by
   ext i j
   rw [Matrix.mul_apply]
   simp only [jac,Matrix.of_apply,h7,Matrix.mul_diagonal,Matrix.transpose_apply,hN]
   simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
     ContinuousLinearMap.smul_apply,smul_eq_mul]
   exact Finset.sum_congr rfl fun k _=>by ring
 have h9:N.det≠0:=by
   have:N.transpose=LinearMap.toMatrix' (L.symm.toLinearEquiv:(Fin m→ℝ) →ₗ[ℝ] (Fin m→ℝ)):=by
     ext i j
     rfl
   rw [←Matrix.det_transpose,this,LinearMap.det_toMatrix']
   exact (LinearEquiv.isUnit_det' _).ne_zero
 have h10:(∏ k,(2*s k))=2^m*(-1)^I.card:=by
   rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,hs,
     Finset.prod_ite_mem]
   simp
 rw [h8,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,h10]
 have h11:((-1:ℝ)^I.card)*(-1)^I.card=1:=by rw [←mul_pow]; simp
 have h12:N.det*(2^m*(-1)^I.card)*N.det*(-1)^I.card
     = 2^m*N.det^2*((-1:ℝ)^I.card*(-1)^I.card):=by ring
 rw [h12,h11]
 positivity
end aloc
end KD
namespace KD
section aquad
variable {m:ℕ}
theorem K92:minSmoothness ℝ 2≤(∞:WithTop ℕ∞):=by
 rw [minSmoothness_of_isRCLikeNormedField]
 exact WithTop.coe_le_coe.2 (le_top:(2:ℕ∞)≤⊤)
theorem K89 {g:(Fin m→ℝ)→ℝ} {T:Set (Fin m→ℝ)} (hT:IsOpen T)
   (hg:ContDiffOn ℝ ∞ g T) {c:Fin m→ℝ} (hc:c∈T) (h0:fderiv ℝ g c=0)
   (hd:(jac (fderiv ℝ g) c).det≠0) {W:Set (Fin m→ℝ)} (hW:W∈nhds c):
   ∃ (g':(Fin m→ℝ)→ℝ) (K:Set (Fin m→ℝ)),IsCompact K∧K⊆T∧K⊆W∧
     ContDiffOn ℝ ∞ g' T∧
     (∀ z,z∉K→ g' z=g z)∧(∀ z∈K,fderiv ℝ g' z=0→z=c)∧
     ∃ (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (I:Finset (Fin m)),∀ᶠ y in nhds (0:Fin m→ℝ),
       g' (c+L y)=g' c+∑ i,(if i∈I then -1 else 1)*(y i)^2:=by
 classical
 have hgc:ContDiffAt ℝ ∞ g c:=hg.contDiffAt (hT.mem_nhds hc)
 set A:=fderiv ℝ (fderiv ℝ g) c with hA
 have hs:∀ u v,A u v=A v u:=fun u v=>(hgc.isSymmSndFDerivAt K92).eq u v
 have hinj:∀ v,A v=0→v=0:=fun v hv=>K145 hd hv
 have hgd:∀ z∈T,HasFDerivAt g (fderiv ℝ g z) z:=fun z hz=>
   ((hg.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
 have hAd:HasFDerivAt (fderiv ℝ g) A c:=by
   have h2:ContDiffAt ℝ 1 (fderiv ℝ g) c:=hgc.fderiv_right (by norm_cast)
   exact (h2.differentiableAt (by norm_num)).hasFDerivAt
 set R:(Fin m→ℝ)→ℝ:=fun z=>(1/2:ℝ)*A (z-c) (z-c)+g c-g z with hR
 have hq:∀ z,HasFDerivAt (fun z=>(1/2:ℝ)*A (z-c) (z-c)) (A (z-c)) z:=by
   intro z
   have h1:HasFDerivAt (fun z=>z-c) (ContinuousLinearMap.id ℝ (Fin m→ℝ)) z:=
     (hasFDerivAt_id z).sub_const c
   have h2:HasFDerivAt (fun z=>A (z-c)) (A.comp (ContinuousLinearMap.id ℝ (Fin m→ℝ))) z:=
     A.hasFDerivAt.comp z h1
   refine ((h2.clm_apply h1).const_mul (1/2:ℝ)).congr_fderiv ?_
   ext v
   change (1/2:ℝ)*(A (z-c) v+A v (z-c))=A (z-c) v
   rw [hs v (z-c)]
   ring
 have hRd:∀ z∈T,HasFDerivAt R (A (z-c)-fderiv ℝ g z) z:=fun z hz=>
   ((hq z).add_const (g c)).sub (hgd z hz)
 have hRc:R c=0:=by simp [hR]
 obtain ⟨κ,hκ,hal⟩:=LinearMap.exists_antilipschitzWith
   (A:(Fin m→ℝ) →ₗ[ℝ] ((Fin m→ℝ) →L[ℝ] ℝ)) (LinearMap.ker_eq_bot'.2 hinj)
 have hal':∀ v,‖v‖≤κ*‖A v‖:=by
   intro v
   simpa using hal.le_mul_dist v 0
 let b:ContDiffBump (0:Fin m→ℝ):=⟨1,2,one_pos,one_lt_two⟩
 have hbs:ContDiff ℝ ∞ b:=b.contDiff
 obtain ⟨C,hC⟩:∃ C,∀ v,‖fderiv ℝ b v‖≤C:=
   (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support
     (b.hasCompactSupport.fderiv ℝ)
 have hC0:0≤C:=(norm_nonneg _).trans (hC 0)
 set P:ℝ:=κ*(1+2*C)+1 with hP
 have hκ':(0:ℝ)<κ:=hκ
 have hP0:0<P:=by positivity
 obtain ⟨δ,hδ,hδ1⟩:∃ δ>0,∀ z,dist z c<δ→z∈T∧z∈W∧
     ‖A (z-c)-fderiv ℝ g z‖≤(1/P)*‖z-c‖:=by
   have h1:=(hasFDerivAt_iff_isLittleO.1 hAd).def (show 0<1/P by positivity)
   have hT1:∀ᶠ z in nhds c,z∈T:=hT.mem_nhds hc
   have hW1:∀ᶠ z in nhds c,z∈W:=hW
   have h2:=Metric.eventually_nhds_iff.1 ((hT1.and hW1).and h1)
   obtain ⟨δ,hδ,h3⟩:=h2
   refine ⟨δ,hδ,fun z hz=>⟨(h3 hz).1.1,(h3 hz).1.2,?_⟩⟩
   have h4:=(h3 hz).2
   rw [h0,sub_zero,norm_sub_rev] at h4
   exact h4
 have hRb:∀ z,dist z c<δ→|R z|≤(1/P)*‖z-c‖*‖z-c‖:=by
   intro z hz
   have hsub:∀ x∈Metric.closedBall c ‖z-c‖,dist x c<δ:=fun x hx=>
     lt_of_le_of_lt (Metric.mem_closedBall.1 hx) (by rwa [←dist_eq_norm])
   have h1:=Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜:=ℝ) (f:=R)
     (f':=fun x=>A (x-c)-fderiv ℝ g x) (C:=(1/P)*‖z-c‖)
     (s:=Metric.closedBall c ‖z-c‖) (x:=c) (y:=z)
     (fun x hx=>(hRd x (hδ1 x (hsub x hx)).1).hasFDerivWithinAt)
     (fun x hx=>(hδ1 x (hsub x hx)).2.2.trans (mul_le_mul_of_nonneg_left
       (by rw [←dist_eq_norm]; exact Metric.mem_closedBall.1 hx) (by positivity)))
     (convex_closedBall c _) (Metric.mem_closedBall_self (norm_nonneg _))
     (Metric.mem_closedBall.2 (by rw [dist_eq_norm]))
   rw [hRc,sub_zero] at h1
   exact h1
 set r:ℝ:=δ/4 with hr
 have hr0:0< r:=by positivity
 have hKδ:∀ z∈Metric.closedBall c (2*r),dist z c<δ:=fun z hz=>
   lt_of_le_of_lt (Metric.mem_closedBall.1 hz) (by rw [hr]; linarith)
 have hRs:ContDiffOn ℝ ∞ R T:=by
   refine ContDiffOn.sub (ContDiff.contDiffOn ?_) hg
   refine ContDiff.add (contDiff_const.mul ?_) contDiff_const
   exact (A.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply (contDiff_id.sub contDiff_const)
 have hbr:ContDiff ℝ ∞ fun z:Fin m→ℝ=>b (r⁻¹•(z-c)):=
   hbs.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
 have hnear:∀ z∈Metric.closedBall c r,b (r⁻¹•(z-c))=1:=by
   intro z hz
   refine b.one_of_mem_closedBall ?_
   rw [Metric.mem_closedBall,dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hr0,
     ←dist_eq_norm,inv_mul_le_iff₀ hr0]
   simpa [b] using Metric.mem_closedBall.1 hz
 refine ⟨fun z=>g z+b (r⁻¹•(z-c))*R z,Metric.closedBall c (2*r),isCompact_closedBall _ _,
   fun z hz=>(hδ1 z (hKδ z hz)).1,fun z hz=>(hδ1 z (hKδ z hz)).2.1,
   hg.add (hbr.contDiffOn.mul hRs),?_,?_,?_⟩
 · intro z hz
   have h1:b (r⁻¹•(z-c))=0:=by
     refine b.zero_of_le_dist ?_
     rw [dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hr0,
       ←dist_eq_norm,le_inv_mul_iff₀ hr0]
     rw [Metric.mem_closedBall,not_le] at hz
     simpa [b,mul_comm] using hz.le
   simp [h1]
 · intro z hz hz0
   have hzT:=(hδ1 z (hKδ z hz)).1
   set w:=r⁻¹•(z-c) with hw
   set D:=A (z-c)-fderiv ℝ g z with hD
   have h1:HasFDerivAt (fun z:Fin m→ℝ=>b (r⁻¹•(z-c)))
       (r⁻¹•fderiv ℝ b w) z:=by
     have h2:HasFDerivAt (fun z:Fin m→ℝ=>r⁻¹•(z-c))
         (r⁻¹•ContinuousLinearMap.id ℝ (Fin m→ℝ)) z:=
       ((hasFDerivAt_id z).sub_const c).const_smul r⁻¹
     have h3:HasFDerivAt b (fderiv ℝ b w) (r⁻¹•(z-c)):=
       ((hbs.differentiable (by simp)) _).hasFDerivAt
     refine (h3.comp z h2).congr_fderiv ?_
     ext v
     simp
   have h2:=((hgd z hzT).add (h1.mul (hRd z hzT))).fderiv
   have h3:fderiv ℝ g z+(b w•D+R z•(r⁻¹•fderiv ℝ b w))=0:=h2.symm.trans hz0
   have h4:A (z-c)=(1-b w)•D-(R z*r⁻¹)•fderiv ℝ b w:=by
     ext1 v
     have e1:fderiv ℝ g z v+(b w*D v+R z*(r⁻¹*fderiv ℝ b w v))=0:=
       DFunLike.congr_fun h3 v
     have e2:D v=A (z-c) v-fderiv ℝ g z v:=rfl
     change A (z-c) v=(1-b w)*D v-(R z*r⁻¹)*fderiv ℝ b w v
     linear_combination e1-e2
   have hb0:0≤b w:=b.nonneg
   have hb1:b w≤1:=b.le_one
   set N:=‖z-c‖ with hN
   have hN0:0≤N:=norm_nonneg _
   have hN2:N≤2*r:=by rw [hN,←dist_eq_norm]; exact Metric.mem_closedBall.1 hz
   have h5:‖A (z-c)‖≤(1/P)*N*(1+2*C):=by
     rw [h4]
     refine (norm_sub_le _ _).trans ?_
     have h6:‖(1-b w)•D‖≤(1/P)*N:=by
       rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
       calc (1-b w)*‖D‖≤1*‖D‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
         _≤_:=by rw [one_mul]; exact (hδ1 z (hKδ z hz)).2.2
     have h7:‖(R z*r⁻¹)•fderiv ℝ b w‖≤(1/P)*N*(2*C):=by
       rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.2 hr0)]
       have h8:|R z| *r⁻¹≤(1/P)*N*2:=by
         rw [←div_eq_mul_inv,div_le_iff₀ hr0]
         calc |R z|≤(1/P)*N*N:=hRb z (hKδ z hz)
           _≤(1/P)*N*(2*r):=mul_le_mul_of_nonneg_left hN2 (by positivity)
           _=_:=by ring
       calc |R z| *r⁻¹*‖fderiv ℝ b w‖≤((1/P)*N*2)*C:=
             mul_le_mul h8 (hC w) (norm_nonneg _) (by positivity)
         _=_:=by ring
     calc _≤(1/P)*N+(1/P)*N*(2*C):=add_le_add h6 h7
       _=_:=by ring
   have h6:N≤κ*((1/P)*N*(1+2*C)):=
     (hal' (z-c)).trans (mul_le_mul_of_nonneg_left h5 hκ'.le)
   have h7:N*P≤N*(P-1):=by
     have h8:κ*((1/P)*N*(1+2*C))=N*(P-1)/P:=by
       rw [hP]; field_simp; ring
     rw [h8,le_div_iff₀ hP0] at h6
     exact h6
   have h8:N=0:=by nlinarith
   exact sub_eq_zero.1 (norm_eq_zero.1 h8)
 · obtain ⟨L,I,hL⟩:=K168 A hs hd
   refine ⟨L,I,?_⟩
   have ht:Filter.Tendsto (fun y=>c+L y) (nhds 0) (nhds c):=by
     have:Continuous fun y=>c+L y:=continuous_const.add L.continuous
     simpa using this.tendsto 0
   filter_upwards [ht.eventually (Metric.closedBall_mem_nhds c hr0)] with y hy
   have h1:=hnear _ hy
   have h2:R (c+L y)=∑ i,(if i∈I then -1 else 1)*(y i)^2+g c-g (c+L y):=by
     rw [←hL y]
     change (1/2:ℝ)*A (c+L y-c) (c+L y-c)+g c-g (c+L y)=_
     rw [add_sub_cancel_left]
   simp only [h1,h2,hRc]
   ring
end aquad
end KD
namespace KD
section aman
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M]
noncomputable def K1 (h:SmoothFun m M) (p:M) (z:Fin m→ℝ):ℝ:=
 h.1 ((chartAt (Fin m→ℝ) p).symm z)
def a_nd (h:SmoothFun m M) (x:M):Prop:=oneAt (dfun h) x=0→zdet (dfun h) x≠0
noncomputable def K20 (h:SmoothFun m M) (B:Fin m→SmoothFun m M) (a:Fin m→ℝ):
   SmoothFun m M:=
 ⟨fun x=>h.1 x+∑ i,a i*(B i).1 x,
   h.2.add (contMDiff_finsetSum fun i _=>contMDiff_const.mul (B i).2)⟩
theorem K11 {f g:(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] ℝ)} {z:Fin m→ℝ}
   (h:f =ᶠ[nhds z] g):jac f z=jac g z:=by
 unfold jac
 rw [h.fderiv_eq]
variable [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K38 (h:SmoothFun m M) (p:M):
   ContDiffOn ℝ ∞ (K1 h p) (chartAt (Fin m→ℝ) p).target:=fun z hz=>
 (J18 h p hz).contDiffWithinAt
theorem K30 (h:SmoothFun m M) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   localOne p (dfun h) z=fderiv ℝ (K1 h p) z:=by
 have h1:MDifferentiableAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) (chartAt (Fin m→ℝ) p).symm z:=
   ((contMDiffOn_chart_symm (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=p)).contMDiffAt
     ((chartAt (Fin m→ℝ) p).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
 have h2:MDifferentiableAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,ℝ) h.1 ((chartAt (Fin m→ℝ) p).symm z):=
   (h.2 _).mdifferentiableAt (by simp)
 have h3:=mfderiv_comp z h2 h1
 rw [mfderiv_eq_fderiv] at h3
 exact h3.symm
theorem K8 (h:SmoothFun m M) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   localOne p (dfun h) =ᶠ[nhds z] fderiv ℝ (K1 h p):=by
 filter_upwards [(chartAt (Fin m→ℝ) p).open_target.mem_nhds hz] with w hw
 exact K30 h p hw
theorem K52 (h:SmoothFun m M):SmoothOne (dfun h):=fun x=>by
 have hx:=mem_chart_target (Fin m→ℝ) x
 refine ContDiffAt.congr_of_eventuallyEq ?_ (K8 h x hx)
 exact (J18 h x hx).fderiv_right (by simp)
theorem K6 (h:SmoothFun m M) (p:M) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):
   oneAt (dfun h) ((chartAt (Fin m→ℝ) p).symm z)=0↔fderiv ℝ (K1 h p) z=0:=by
 rw [←K30 h p hz]
 constructor
 · intro h0
   rw [localOne,h0,ContinuousLinearMap.zero_comp]
 · intro h0
   ext1 v
   have h1:localOne p (dfun h) z (dE p ((chartAt (Fin m→ℝ) p).symm z) v)=0:=by rw [h0]; rfl
   rw [localOne,ContinuousLinearMap.comp_apply,J16 p hz] at h1
   exact h1
theorem K13 [T2Space M] [SecondCountableTopology M] [CompactSpace M]
   (h:SmoothFun m M) (p:M) {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target):
   a_nd h ((chartAt (Fin m→ℝ) p).symm z) ↔
     (fderiv ℝ (K1 h p) z=0→(jac (fderiv ℝ (K1 h p)) z).det≠0):=by
 unfold a_nd
 rw [K6 h p hz]
 refine forall_congr' fun h0=>?_
 obtain ⟨c,hc,h1⟩:=zdet_chart (K52 h) p hz (by rw [K30 h p hz,h0])
 rw [h1,K11 (K8 h p hz)]
 exact ⟨fun h2 h3=>h2 (by rw [h3,mul_zero]),fun h2=>mul_ne_zero hc.ne' h2⟩
theorem K55 [T2Space M] (h:SmoothFun m M) (p:M) {K:Set (Fin m→ℝ)} (hK:IsCompact K)
   (hKt:K⊆(chartAt (Fin m→ℝ) p).target) {g:(Fin m→ℝ)→ℝ}
   (hg:ContDiffOn ℝ ∞ g (chartAt (Fin m→ℝ) p).target)
   (hgK:∀ z∈(chartAt (Fin m→ℝ) p).target,z∉K→ g z=K1 h p z):
   ∃ h':SmoothFun m M,(∀ z∈(chartAt (Fin m→ℝ) p).target,K1 h' p z=g z)∧
     ∀ x,x∉(chartAt (Fin m→ℝ) p).symm '' K→h'.1 =ᶠ[nhds x] h.1:=by
 classical
 set e:=chartAt (Fin m→ℝ) p with he
 set f:M→ℝ:=fun x=>if x∈e.source then g (e x) else h.1 x with hf
 have hcl:IsClosed (e.symm '' K):=(hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
 have hoff:∀ x,x∉e.symm '' K→f x=h.1 x:=by
   intro x hx
   by_cases hxs:x∈e.source
   · have h1:e x∉K:=fun h2=>hx ⟨e x,h2,e.left_inv hxs⟩
     simp only [hf,if_pos hxs]
     rw [hgK _ (e.map_source hxs) h1,K1,←he,e.left_inv hxs]
   · simp only [hf,if_neg hxs]
 have hnear:∀ x,x∉e.symm '' K→f =ᶠ[nhds x] h.1:=by
   intro x hx
   filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
   exact hoff y hy
 have hsm:ContMDiff 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,ℝ) ∞ f:=by
   intro x
   by_cases hxs:x∈e.source
   · have h1:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,Fin m→ℝ) ∞ e x:=
       (contMDiffOn_chart (I:=𝓘(ℝ,Fin m→ℝ)) (n:=∞) (x:=p)).contMDiffAt
         (e.open_source.mem_nhds hxs)
     have h2:ContMDiffAt 𝓘(ℝ,Fin m→ℝ) 𝓘(ℝ,ℝ) ∞ g (e x):=
       (hg.contDiffAt (e.open_target.mem_nhds (e.map_source hxs))).contMDiffAt
     refine (h2.comp x h1).congr_of_eventuallyEq ?_
     filter_upwards [e.open_source.mem_nhds hxs] with y hy
     simp only [hf,if_pos hy,Function.comp_apply]
   · have h1:x∉e.symm '' K:=by
       rintro ⟨z,hz,rfl⟩
       exact hxs (e.map_target (hKt hz))
     exact (h.2 x).congr_of_eventuallyEq (hnear x h1)
 refine ⟨⟨f,hsm⟩,fun z hz=>?_,hnear⟩
 change f (e.symm z)=g z
 simp only [hf,if_pos (e.map_target hz),e.right_inv hz]
theorem dfun_ndform [T2Space M] [SecondCountableTopology M] [CompactSpace M] (D:MorseDat m M):
   NDForm (dfun D.h):=by
 refine ⟨K52 D.h,fun x hx h0=>?_⟩
 have h1:=D.sgn x ((D.crit x).2 hx)
 rw [h0,zero_mul] at h1
 exact lt_irrefl _ h1
end aman
end KD
namespace KD
section aopen
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K130 {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H:(Fin m→ℝ)→F}
   {b:Fin m→(Fin m→ℝ)→F} {c:Fin m→ℝ} (hH:ContinuousAt H c) (hb:∀ i,ContinuousAt (b i) c):
   Filter.Tendsto (fun q:(Fin m→ℝ) × (Fin m→ℝ)=>H q.2+∑ i,q.1 i•b i q.2) (nhds (0,c))
     (nhds (H c)):=by
 have hsnd:Filter.Tendsto (fun q:(Fin m→ℝ) × (Fin m→ℝ)=>q.2) (nhds (0,c)) (nhds c):=
   continuousAt_snd
 have hfst:∀ i,Filter.Tendsto (fun q:(Fin m→ℝ) × (Fin m→ℝ)=>q.1 i) (nhds (0,c)) (nhds 0):=
   fun i=>((continuous_apply i).comp continuous_fst).tendsto (0,c)
 have h1:=(hH.tendsto.comp hsnd).add (tendsto_finsetSum Finset.univ fun i _=>
   (hfst i).smul ((hb i).tendsto.comp hsnd))
 simpa using h1
theorem K117 {H:(Fin m→ℝ)→(Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] ℝ}
   {b:Fin m→(Fin m→ℝ)→(Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] ℝ} {c:Fin m→ℝ}
   (hH:∀ i j:Fin m,ContinuousAt (fun z=>H z (Pi.single i 1) (Pi.single j 1)) c)
   (hb:∀ k,∀ i j:Fin m,ContinuousAt (fun z=>b k z (Pi.single i 1) (Pi.single j 1)) c):
   Filter.Tendsto (fun q:(Fin m→ℝ) × (Fin m→ℝ)=>(Matrix.of fun i j=>
     (H q.2+∑ k,q.1 k•b k q.2) (Pi.single i 1) (Pi.single j 1):Matrix (Fin m) (Fin m) ℝ).det)
     (nhds (0,c))
     (nhds (Matrix.of fun i j=>H c (Pi.single i 1) (Pi.single j 1):Matrix (Fin m) (Fin m) ℝ).det):=by
 have h1:∀ i j:Fin m,Filter.Tendsto (fun q:(Fin m→ℝ) × (Fin m→ℝ)=>
     (H q.2+∑ k,q.1 k•b k q.2) (Pi.single i 1) (Pi.single j 1)) (nhds (0,c))
     (nhds (H c (Pi.single i 1) (Pi.single j 1))):=by
   intro i j
   refine (K130 (F:=ℝ) (hH i j) fun k=>hb k i j).congr fun q=>?_
   simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
 have h3:Filter.Tendsto (fun q:(Fin m→ℝ) × (Fin m→ℝ)=>(Matrix.of fun i j=>
     (H q.2+∑ k,q.1 k•b k q.2) (Pi.single i 1) (Pi.single j 1):Matrix (Fin m) (Fin m) ℝ))
     (nhds (0,c)) (nhds (Matrix.of fun i j=>H c (Pi.single i 1) (Pi.single j 1))):=
   tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>h1 i j
 have h4:Continuous fun A:Matrix (Fin m) (Fin m) ℝ=>A.det:=Continuous.matrix_det continuous_id
 exact (h4.tendsto _).comp h3
theorem K23 (h:SmoothFun m M) (B:Fin m→SmoothFun m M) (a:Fin m→ℝ) (p:M)
   {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target):
   fderiv ℝ (K1 (K20 h B a) p) z=
     fderiv ℝ (K1 h p) z+∑ i,a i•fderiv ℝ (K1 (B i) p) z:=by
 have hd:∀ f:SmoothFun m M,HasFDerivAt (K1 f p) (fderiv ℝ (K1 f p) z) z:=fun f=>
   ((J18 f p hz).differentiableAt (by simp)).hasFDerivAt
 exact ((hd h).add (HasFDerivAt.fun_sum fun i _=>(hd (B i)).const_mul (a i))).fderiv
theorem K88 (h:SmoothFun m M) (B:Fin m→SmoothFun m M) (a:Fin m→ℝ) (p:M)
   {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target):
   fderiv ℝ (fderiv ℝ (K1 (K20 h B a) p)) z=
     fderiv ℝ (fderiv ℝ (K1 h p)) z+∑ i,a i•fderiv ℝ (fderiv ℝ (K1 (B i) p)) z:=by
 have hd:∀ f:SmoothFun m M,
     HasFDerivAt (fderiv ℝ (K1 f p)) (fderiv ℝ (fderiv ℝ (K1 f p)) z) z:=fun f=>by
   have h1:ContDiffAt ℝ 1 (fderiv ℝ (K1 f p)) z:=(J18 f p hz).fderiv_right (by norm_cast)
   exact (h1.differentiableAt (by norm_num)).hasFDerivAt
 have h2:fderiv ℝ (K1 (K20 h B a) p) =ᶠ[nhds z]
     fun z=>fderiv ℝ (K1 h p) z+∑ i,a i•fderiv ℝ (K1 (B i) p) z:=by
   filter_upwards [(chartAt (Fin m→ℝ) p).open_target.mem_nhds hz] with w hw
   exact K23 h B a p hw
 rw [h2.fderiv_eq]
 exact ((hd h).add (HasFDerivAt.fun_sum fun i _=>(hd (B i)).const_smul (a i))).fderiv
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem K155 (h:SmoothFun m M) (B:Fin m→SmoothFun m M) {K:Set M} (hK:IsCompact K)
   (hn:∀ x∈K,a_nd h x):∀ᶠ a in nhds (0:Fin m→ℝ),∀ x∈K,a_nd (K20 h B a) x:=by
 refine hK.eventually_forall_of_forall_eventually fun x hx=>?_
 set e:=chartAt (Fin m→ℝ) x with he
 have hxs:x∈e.source:=mem_chart_source _ x
 have hxt:e x∈e.target:=e.map_source hxs
 have ht:Filter.Tendsto (fun q:(Fin m→ℝ) × M=>(q.1,e q.2)) (nhds (0,x)) (nhds (0,e x)):=by
   refine Filter.Tendsto.prodMk_nhds continuousAt_fst ?_
   exact (e.continuousAt hxs).tendsto.comp continuousAt_snd
 have hsrc:∀ᶠ q:(Fin m→ℝ) × M in nhds (0,x),q.2∈e.source:=
   continuousAt_snd.eventually (e.open_source.mem_nhds hxs)
 have hc1:∀ f:SmoothFun m M,ContinuousAt (fderiv ℝ (K1 f x)) (e x):=fun f=>by
   have h1:ContDiffAt ℝ 1 (fderiv ℝ (K1 f x)) (e x):=
     (J18 f x hxt).fderiv_right (by norm_cast)
   exact h1.continuousAt
 have hc2:∀ (f:SmoothFun m M) (i j:Fin m),ContinuousAt (fun z=>
     fderiv ℝ (fderiv ℝ (K1 f x)) z (Pi.single i 1) (Pi.single j 1)) (e x):=fun f i j=>by
   have h1:ContDiffAt ℝ 1 (fderiv ℝ (K1 f x)) (e x):=
     (J18 f x hxt).fderiv_right (by norm_cast)
   have h2:ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (K1 f x))) (e x):=h1.fderiv_right (by norm_num)
   exact ((h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const).continuousAt
 have hP1:=K130 (hc1 h) fun i=>hc1 (B i)
 have hP2:=K117 (hc2 h) fun k=>hc2 (B k)
 have h0:=hn x hx
 rw [←e.left_inv hxs,K13 h x hxt] at h0
 by_cases h1:fderiv ℝ (K1 h x) (e x)=0
 · have h2:=hP2.eventually_ne (h0 h1)
   filter_upwards [ht.eventually h2,hsrc] with q hq hqs
   rw [←e.left_inv hqs,K13 _ x (e.map_source hqs)]
   intro _
   have h7:=K88 h B q.1 x (e.map_source hqs)
   unfold jac
   rw [h7]
   exact hq
 · have h2:=hP1.eventually_ne h1
   filter_upwards [ht.eventually h2,hsrc] with q hq hqs
   rw [←e.left_inv hqs,K13 _ x (e.map_source hqs)]
   intro h3
   rw [K23 h B q.1 x (e.map_source hqs)] at h3
   exact absurd h3 hq
theorem a_step (p:M):∃ s∈nhds p,IsCompact s∧∀ (K:Set M) (h:SmoothFun m M),IsCompact K→
   (∀ x∈K,a_nd h x)→∃ h':SmoothFun m M,∀ x∈K∪s,a_nd h' x:=by
 set e:=chartAt (Fin m→ℝ) p with he
 have hps:p∈e.source:=mem_chart_source _ p
 have hpt:e p∈e.target:=e.map_source hps
 obtain ⟨R',hR',hRt'⟩:=Metric.isOpen_iff.1 e.open_target (e p) hpt
 set R:=R'/4 with hR
 have hR0:0<R:=by positivity
 have hRt:Metric.closedBall (e p) (2*R)⊆e.target:=
   (Metric.closedBall_subset_ball (by rw [hR]; linarith)).trans hRt'
 let b:ContDiffBump (e p):=⟨R,2*R,hR0,by linarith⟩
 have hB:∀ i,∃ B:SmoothFun m M,∀ z∈e.target,K1 B p z=b z*z i:=by
   intro i
   obtain ⟨B,hB,_⟩:=K55 (⟨fun _=>0,contMDiff_const⟩:SmoothFun m M) p
     (isCompact_closedBall (e p) (2*R)) hRt (g:=fun z=>b z*z i)
     ((b.contDiff.mul (contDiff_apply ℝ ℝ i)).contDiffOn) (fun z _ hz=>by
       have h1:b z=0:=b.zero_of_le_dist (le_of_lt (by simpa using hz))
       simp [h1,K1])
   exact ⟨B,hB⟩
 choose B hB using hB
 refine ⟨e.symm '' Metric.closedBall (e p) (R/2),?_,?_,?_⟩
 · filter_upwards [e.open_source.mem_nhds hps,(e.continuousAt hps).preimage_mem_nhds
     (Metric.closedBall_mem_nhds _ (half_pos hR0))] with x hx hx2
   exact ⟨e x,hx2,e.left_inv hx⟩
 · exact (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono
     ((Metric.closedBall_subset_closedBall (by linarith)).trans hRt))
 · intro K h hK hn
   obtain ⟨a,haU,ha⟩:=a_sard e.open_target (K38 h p) (K155 h B hK hn)
   refine ⟨K20 h B a,?_⟩
   rintro x (hx | ⟨z,hz,rfl⟩)
   · exact haU x hx
   · have hzt:z∈e.target:=hRt (Metric.closedBall_subset_closedBall (by linarith) hz)
     set l:(Fin m→ℝ) →L[ℝ] ℝ:=∑ i,a i•ContinuousLinearMap.proj i with hl
     have hli:∀ i,l (Pi.single i 1)=a i:=by
       intro i
       simp [hl,ContinuousLinearMap.sum_apply,Pi.single_apply]
     have h1:∀ w∈Metric.ball (e p) R,w∈e.target→
         fderiv ℝ (K1 (K20 h B a) p) w=fderiv ℝ (K1 h p) w+l:=by
       intro w hw hwt
       rw [K23 h B a p hwt,hl]
       congr 1
       refine Finset.sum_congr rfl fun i _=>?_
       congr 1
       have h2:K1 (B i) p =ᶠ[nhds w] fun z=>z i:=by
         filter_upwards [Metric.isOpen_ball.mem_nhds hw,e.open_target.mem_nhds hwt] with u hu hut
         rw [hB i u hut,b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu),one_mul]
       rw [h2.fderiv_eq]
       exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin m=>ℝ) i).hasFDerivAt.fderiv
     have hzb:z∈Metric.ball (e p) R:=Metric.closedBall_subset_ball (by linarith) hz
     rw [K13 _ p hzt,h1 z hzb hzt]
     intro h3
     have h4:fderiv ℝ (K1 (K20 h B a) p) =ᶠ[nhds z] fun w=>fderiv ℝ (K1 h p) w+l:=by
       filter_upwards [Metric.isOpen_ball.mem_nhds hzb,e.open_target.mem_nhds hzt] with u hu hut
       exact h1 u hu hut
     have h5:jac (fderiv ℝ (K1 (K20 h B a) p)) z=jac (fderiv ℝ (K1 h p)) z:=by
       unfold jac
       rw [h4.fderiv_eq,fderiv_add_const]
     rw [h5]
     refine ha z hzt fun i=>?_
     have h6:(fderiv ℝ (K1 h p) z+l) (Pi.single i 1)=0:=by rw [h3]; rfl
     rw [ContinuousLinearMap.add_apply,hli] at h6
     exact h6
theorem a_exists_nd:∃ h:SmoothFun m M,∀ x,a_nd h x:=by
 have key:=(isCompact_univ (X:=M)).induction_on
   (p:=fun s=>∀ (K:Set M) (h:SmoothFun m M),IsCompact K→(∀ x∈K,a_nd h x)→
     ∃ (h':SmoothFun m M) (K':Set M),IsCompact K'∧K⊆K'∧s⊆K'∧∀ x∈K',a_nd h' x)
   (fun K h hK hn=>⟨h,K,hK,subset_rfl,Set.empty_subset _,hn⟩)
   (fun s t hst ht K h hK hn=>by
     obtain ⟨h',K',h1,h2,h3,h4⟩:=ht K h hK hn
     exact ⟨h',K',h1,h2,hst.trans h3,h4⟩)
   (fun s t hs ht K h hK hn=>by
     obtain ⟨h',K',h1,h2,h3,h4⟩:=hs K h hK hn
     obtain ⟨h'',K'',g1,g2,g3,g4⟩:=ht K' h' h1 h4
     exact ⟨h'',K'',g1,h2.trans g2,Set.union_subset (h3.trans g2) g3,g4⟩)
   (fun x _=>by
     obtain ⟨s,hs,hsc,h1⟩:=a_step (m:=m) x
     refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,fun K h hK hn=>?_⟩
     obtain ⟨h',h2⟩:=h1 K h hK hn
     exact ⟨h',K∪s,hK.union hsc,Set.subset_union_left,Set.subset_union_right,h2⟩)
 obtain ⟨h',K',_,_,h3,h4⟩:=key ∅ ⟨fun _=>0,contMDiff_const⟩ isCompact_empty
   (fun x hx=>absurd hx (Set.notMem_empty x))
 exact ⟨h',fun x=>h4 x (h3 (Set.mem_univ x))⟩
end aopen
end KD
namespace KD
section afin
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
def K14 (h:SmoothFun m M) (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (I:Finset (Fin m)):Prop:=
 ∀ᶠ y in nhds (0:Fin m→ℝ),K1 h p (chartAt (Fin m→ℝ) p p+L y)=
   h.1 p+∑ i,(if i∈I then -1 else 1)*(y i)^2
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K49 {h h':SmoothFun m M} {p:M} {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target)
   (hh:h'.1 =ᶠ[nhds ((chartAt (Fin m→ℝ) p).symm z)] h.1):K1 h' p =ᶠ[nhds z] K1 h p:=
 ((chartAt (Fin m→ℝ) p).continuousAt_symm hz).eventually hh
theorem K60 {h h':SmoothFun m M} {x:M} (hh:h'.1 =ᶠ[nhds x] h.1):
   (oneAt (dfun h') x=0↔oneAt (dfun h) x=0)∧(a_nd h x→a_nd h' x):=by
 have hxt:=mem_chart_target (Fin m→ℝ) x
 have hx:=(chartAt (Fin m→ℝ) x).left_inv (mem_chart_source (Fin m→ℝ) x)
 have h1:K1 h' x =ᶠ[nhds (chartAt (Fin m→ℝ) x x)] K1 h x:=
   K49 hxt (by rw [hx]; exact hh)
 have h2:fderiv ℝ (K1 h' x) =ᶠ[nhds (chartAt (Fin m→ℝ) x x)] fderiv ℝ (K1 h x):=h1.fderiv
 constructor
 · have h3:=K6 h' x hxt
   have h4:=K6 h x hxt
   rw [hx] at h3 h4
   rw [h3,h4,h2.eq_of_nhds]
 · have h3:=K13 h' x hxt
   have h4:=K13 h x hxt
   rw [hx] at h3 h4
   rw [h3,h4,h2.eq_of_nhds,K11 h2]
   exact id
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K94 {h h':SmoothFun m M} {p:M} (hh:h'.1 =ᶠ[nhds p] h.1)
   {L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)} {I:Finset (Fin m)} (hq:K14 h p L I):
   K14 h' p L I:=by
 have hx:=(chartAt (Fin m→ℝ) p).left_inv (mem_chart_source (Fin m→ℝ) p)
 have h1:K1 h' p =ᶠ[nhds (chartAt (Fin m→ℝ) p p)] K1 h p:=
   K49 (mem_chart_target (Fin m→ℝ) p) (by rw [hx]; exact hh)
 have ht:Filter.Tendsto (fun y=>chartAt (Fin m→ℝ) p p+L y) (nhds 0)
     (nhds (chartAt (Fin m→ℝ) p p)):=by
   have:Continuous fun y=>chartAt (Fin m→ℝ) p p+L y:=continuous_const.add L.continuous
   simpa using this.tendsto 0
 unfold K14
 filter_upwards [hq,ht.eventually h1] with y hy hy1
 rw [hy1,hy,hh.eq_of_nhds]
theorem K54 {h:SmoothFun m M} {p:M} {L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)}
   {I:Finset (Fin m)} (hq:K14 h p L I):
   oneAt (dfun h) p=0∧0<zdet (dfun h) p*(-1)^I.card:=by
 have hxt:=mem_chart_target (Fin m→ℝ) p
 have hx:=(chartAt (Fin m→ℝ) p).left_inv (mem_chart_source (Fin m→ℝ) p)
 obtain ⟨h1,h2⟩:=K109 (g:=K1 h p) L I hq
 constructor
 · have h3:=K6 h p hxt
   rw [hx] at h3
   exact h3.2 h1
 · unfold zdet
   rw [K11 (K8 h p hxt)]
   exact h2
theorem K106 (S:Finset M) (h:SmoothFun m M) (hS:∀ x,x∈S↔oneAt (dfun h) x=0)
   (hn:∀ x,a_nd h x) {p:M} (hp:p∈S):
   ∃ h':SmoothFun m M,(∀ x,x∈S↔oneAt (dfun h') x=0)∧(∀ x,a_nd h' x)∧
     (∃ L I,K14 h' p L I)∧∀ q∈S,q≠p→h'.1 =ᶠ[nhds q] h.1:=by
 classical
 set e:=chartAt (Fin m→ℝ) p with he
 have hps:p∈e.source:=mem_chart_source _ p
 have hpt:e p∈e.target:=e.map_source hps
 have hx:e.symm (e p)=p:=e.left_inv hps
 have h0:fderiv ℝ (K1 h p) (e p)=0:=by
   rw [←K6 h p hpt,←he,hx]
   exact (hS p).1 hp
 have hd:(jac (fderiv ℝ (K1 h p)) (e p)).det≠0:=by
   have h1:=hn p
   rw [←hx,K13 h p hpt] at h1
   exact h1 h0
 have hW:{z | e.symm z∈((S.erase p:Finset M):Set M)ᶜ}∈nhds (e p):=by
   refine (e.continuousAt_symm hpt).preimage_mem_nhds ((S.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds ?_)
   rw [hx]
   simp
 obtain ⟨g,K,hK,hKt,hKW,hg,hgK,hgz,L,I,hq⟩:=
   K89 e.open_target (K38 h p) hpt h0 hd hW
 obtain ⟨h',hh',hoff⟩:=K55 h p hK hKt hg (fun z _ hz=>hgK z hz)
 have hqp:K14 h' p L I:=by
   have h1:K1 h' p =ᶠ[nhds (e p)] g:=by
     filter_upwards [e.open_target.mem_nhds hpt] with z hz
     exact hh' z hz
   have ht:Filter.Tendsto (fun y=>e p+L y) (nhds 0) (nhds (e p)):=by
     have:Continuous fun y=>e p+L y:=continuous_const.add L.continuous
     simpa using this.tendsto 0
   have h2:h'.1 p=g (e p):=by
     rw [←hh' _ hpt,K1,←he,hx]
   unfold K14
   rw [h2]
   filter_upwards [hq,ht.eventually h1] with y hy hy1
   exact hy1.trans hy
 have hsg:=K54 hqp
 have hin:∀ z∈K,e.symm z≠p→e.symm z∉S∧oneAt (dfun h') (e.symm z)≠0:=by
   intro z hz hzp
   refine ⟨fun h1=>hKW hz (by simp [hzp,h1]),fun h1=>hzp ?_⟩
   have hzt:=hKt hz
   have h2:K1 h' p =ᶠ[nhds z] g:=by
     filter_upwards [e.open_target.mem_nhds hzt] with w hw
     exact hh' w hw
   rw [K6 h' p hzt,h2.fderiv_eq] at h1
   rw [hgz z hz h1,hx]
 refine ⟨h',fun x=>?_,fun x=>?_,⟨L,I,hqp⟩,fun q hq hqp'=>hoff q ?_⟩
 · by_cases hxp:x=p
   · subst hxp
     exact ⟨fun _=>hsg.1,fun _=>hp⟩
   · by_cases hxK:x∈e.symm '' K
     · obtain ⟨z,hz,rfl⟩:=hxK
       exact ⟨fun h1=>absurd h1 (hin z hz hxp).1,fun h1=>absurd h1 (hin z hz hxp).2⟩
     · rw [hS x,(K60 (hoff x hxK)).1]
 · by_cases hxp:x=p
   · subst hxp
     intro _ h1
     have h2:=hsg.2
     rw [h1,zero_mul] at h2
     exact lt_irrefl _ h2
   · by_cases hxK:x∈e.symm '' K
     · obtain ⟨z,hz,rfl⟩:=hxK
       exact fun h1=>absurd h1 (hin z hz hxp).2
     · exact (K60 (hoff x hxK)).2 (hn x)
 · rintro ⟨z,hz,rfl⟩
   exact (hin z hz hqp').1 hq
theorem exists_morse:Nonempty (MorseDat m M):=by
 classical
 obtain ⟨h₀,hn₀⟩:=a_exists_nd (m:=m) (M:=M)
 have hfin:(zeros (dfun h₀)).Finite:=zeros_finite ⟨K52 h₀,hn₀⟩
 set S:Finset M:=hfin.toFinset with hSdef
 have hS₀:∀ x,x∈S↔oneAt (dfun h₀) x=0:=fun x=>hfin.mem_toFinset
 have key:∀ S':Finset M,S'⊆S→∃ h:SmoothFun m M,(∀ x,x∈S↔oneAt (dfun h) x=0)∧
     (∀ x,a_nd h x)∧∀ p∈S',∃ L I,K14 h p L I:=by
   intro S'
   induction S' using Finset.induction_on with
   | empty=>exact fun _=>⟨h₀,hS₀,hn₀,fun p hp=>absurd hp (Finset.notMem_empty p)⟩
   | insert p S' hpS' ih=>
     intro hsub
     obtain ⟨h,h1,h2,h3⟩:=ih ((Finset.subset_insert p S').trans hsub)
     obtain ⟨h',g1,g2,g3,g4⟩:=K106 S h h1 h2 (hsub (Finset.mem_insert_self p S'))
     refine ⟨h',g1,g2,fun q hq=>?_⟩
     by_cases hqp:q=p
     · subst hqp
       exact g3
     · have hq':q∈S':=(Finset.mem_insert.1 hq).resolve_left hqp
       obtain ⟨L,I,h5⟩:=h3 q hq'
       exact ⟨L,I,K94 (g4 q (hsub hq) hqp) h5⟩
 obtain ⟨h,hS,_,hq⟩:=key S subset_rfl
 have hq':∀ p,∃ (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (I:Finset (Fin m)),p∈S→K14 h p L I:=by
   intro p
   by_cases hp:p∈S
   · obtain ⟨L,I,h1⟩:=hq p hp
     exact ⟨L,I,fun _=>h1⟩
   · exact ⟨ContinuousLinearEquiv.refl ℝ _,∅,fun h1=>absurd h1 hp⟩
 choose L I hLI using hq'
 have hev:∀ᶠ y in nhds (0:Fin m→ℝ),∀ p∈S,
     chartAt (Fin m→ℝ) p p+L p y∈(chartAt (Fin m→ℝ) p).target∧
     K1 h p (chartAt (Fin m→ℝ) p p+L p y)=
       h.1 p+∑ i,(if i∈I p then -1 else 1)*(y i)^2:=by
   refine (Filter.eventually_all_finset S).2 fun p hp=>?_
   have ht:Filter.Tendsto (fun y=>chartAt (Fin m→ℝ) p p+L p y) (nhds 0)
       (nhds (chartAt (Fin m→ℝ) p p)):=by
     have:Continuous fun y=>chartAt (Fin m→ℝ) p p+L p y:=continuous_const.add (L p).continuous
     simpa using this.tendsto 0
   exact (ht.eventually ((chartAt (Fin m→ℝ) p).open_target.mem_nhds
     (mem_chart_target (Fin m→ℝ) p))).and (hLI p hp)
 obtain ⟨r,hr,hr1⟩:=Metric.eventually_nhds_iff.1 hev
 have hlt:∀ y:Fin m→ℝ,‖y‖≤ r/2→dist y 0< r:=fun y hy=>by
   rw [dist_zero_right]; linarith
 exact ⟨{ h:=h,S:=S,crit:=hS,L:=L,I:=I,ρ:=r/2,hρ:=by positivity
          tgt:=fun p hp y hy=>(hr1 (hlt y hy) p hp).1
          quad:=fun p hp y hy=>(hr1 (hlt y hy) p hp).2
          sgn:=fun p hp=>(K54 (hLI p hp)).2 }⟩
end afin
end KD
namespace KD
section b1abs
variable {Ω:ℕ→Type} [∀ k,AddCommGroup (Ω k)] [∀ k,Module ℝ (Ω k)] (d:∀ k,Ω k →ₗ[ℝ] Ω (k+1))
def b1Z (A B:∀ k,Submodule ℝ (Ω k)) (k:ℕ):Submodule ℝ (Ω k):=A k⊓(B (k+1)).comap (d k)
def b1B (A B:∀ k,Submodule ℝ (Ω k)):(k:ℕ)→Submodule ℝ (Ω k)
 | 0=>B 0
 | k+1=>(A k).map (d k)⊔B (k+1)
abbrev b1H (A B:∀ k,Submodule ℝ (Ω k)) (k:ℕ):=(b1Z d A B k) ⧸ (b1B d A B k).comap (b1Z d A B k).subtype
theorem K69 (A B:∀ k,Submodule ℝ (Ω k)) (k:ℕ):B k≤b1B d A B k:=by
 cases k with
 | zero=>exact le_rfl
 | succ k=>exact le_sup_right
theorem K43 {A A' B B':∀ k,Submodule ℝ (Ω k)} (h:∀ k,A k≤A' k) (h':∀ k,B k≤B' k) (k:ℕ):
   b1B d A B k≤b1B d A' B' k:=by
 cases k with
 | zero=>exact h' 0
 | succ k=>exact sup_le_sup (Submodule.map_mono (h k)) (h' (k+1))
theorem K79 {A A' B B':∀ k,Submodule ℝ (Ω k)} (h:∀ k,A k≤A' k) (h':∀ k,B k≤B' k) (k:ℕ):
   b1Z d A B k≤b1Z d A' B' k:=fun _ hx=>⟨h k hx.1,h' (k+1) hx.2⟩
def b1i {A A' B B':∀ k,Submodule ℝ (Ω k)} (h:∀ k,A k≤A' k) (h':∀ k,B k≤B' k) (k:ℕ):
   b1H d A B k →ₗ[ℝ] b1H d A' B' k:=
 Submodule.mapQ _ _ (Submodule.inclusion (K79 d h h' k)) fun x hx=>K43 d h h' k hx
theorem b1i_mk {A A' B B':∀ k,Submodule ℝ (Ω k)} (h:∀ k,A k≤A' k) (h':∀ k,B k≤B' k) (k:ℕ)
   (x:b1Z d A B k):b1i d h h' k (Submodule.Quotient.mk x)=
     Submodule.Quotient.mk (⟨x.1,K79 d h h' k x.2⟩:b1Z d A' B' k):=rfl
variable {d}
theorem K5 {A B:∀ k,Submodule ℝ (Ω k)} {k:ℕ} (x:b1Z d A B k):
   (Submodule.Quotient.mk x:b1H d A B k)=0↔x.1∈b1B d A B k:=by
 rw [Submodule.Quotient.mk_eq_zero]; rfl
theorem K15 {A B:∀ k,Submodule ℝ (Ω k)} {k:ℕ} (x y:b1Z d A B k):
   (Submodule.Quotient.mk x:b1H d A B k)=Submodule.Quotient.mk y↔x.1-y.1∈b1B d A B k:=by
 rw [Submodule.Quotient.eq]; rfl
variable {A₀ A₁ A₂:∀ k,Submodule ℝ (Ω k)}
def b1dZ (hdd:∀ k x,d (k+1) (d k x)=0) (A₀ A₁ A₂:∀ k,Submodule ℝ (Ω k)) (k:ℕ):
   b1Z d A₀ A₁ k →ₗ[ℝ] b1Z d A₁ A₂ (k+1):=
 ((d k).comp (b1Z d A₀ A₁ k).subtype).codRestrict _ fun x=>⟨x.2.2,by
   change d (k+1) (d k x.1)∈A₂ (k+1+1)
   rw [hdd]; exact Submodule.zero_mem _⟩
def b1δ (hdd:∀ k x,d (k+1) (d k x)=0) (A₀ A₁ A₂:∀ k,Submodule ℝ (Ω k)) (k:ℕ):
   b1H d A₀ A₁ k →ₗ[ℝ] b1H d A₁ A₂ (k+1):=
 Submodule.mapQ _ _ (b1dZ hdd A₀ A₁ A₂ k) fun x hx=>by
   change d k x.1∈b1B d A₁ A₂ (k+1)
   have hx':x.1∈b1B d A₀ A₁ k:=hx
   cases k with
   | zero=>exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hx')
   | succ k=>
     obtain ⟨y,hy,a,ha,h⟩:=Submodule.mem_sup.1 hx'
     obtain ⟨b,-,rfl⟩:=Submodule.mem_map.1 hy
     rw [←h,_root_.map_add,hdd,zero_add]
     exact Submodule.mem_sup_left (Submodule.mem_map_of_mem ha)
theorem K143 (h01:∀ k,A₁ k≤A₀ k) (h12:∀ k,A₂ k≤A₁ k) (hdd:∀ k x,d (k+1) (d k x)=0)
   (hdA:∀ k,∀ x∈A₂ k,d k x∈A₂ (k+1)) (k:ℕ):
   LinearMap.ker (b1i d (fun k=>le_refl (A₀ k)) h12 k)=LinearMap.range (b1i d h01 (fun k=>le_refl (A₂ k)) k):=by
 ext x
 obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ x
 rw [LinearMap.mem_ker,b1i_mk,K5,LinearMap.mem_range]
 constructor
 · intro hx
   have key:∃ a:Ω k,a∈A₁ k∧d k a∈A₂ (k+1)∧x.1-a∈b1B d A₀ A₂ k:=by
     cases k with
     | zero=>exact ⟨x.1,hx,x.2.2,by rw [sub_self]; exact Submodule.zero_mem _⟩
     | succ k=>
       obtain ⟨y,hy,a,ha,h⟩:=Submodule.mem_sup.1 hx
       obtain ⟨b,hb,rfl⟩:=Submodule.mem_map.1 hy
       have h1:d (k+1) a=d (k+1) x.1:=by
         have h2:=congrArg (d (k+1)) h
         rwa [_root_.map_add,hdd,zero_add] at h2
       refine ⟨a,ha,h1 ▸ x.2.2,?_⟩
       have h3:x.1-a=d k b:=by rw [sub_eq_iff_eq_add]; exact h.symm
       rw [h3]
       exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hb)
   obtain ⟨a,ha,hda,hxa⟩:=key
   refine ⟨Submodule.Quotient.mk ⟨a,ha,hda⟩,?_⟩
   rw [b1i_mk,K15,←neg_sub]
   exact Submodule.neg_mem _ hxa
 · rintro ⟨y,hy⟩
   obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ y
   rw [b1i_mk,K15] at hy
   have h1:y.1∈b1B d A₀ A₁ k:=K69 d A₀ A₁ k y.2.1
   have h2:=K43 d (fun k=>le_refl (A₀ k)) h12 k hy
   have h3:=Submodule.sub_mem _ h1 h2
   simpa using h3
theorem K137 (h01:∀ k,A₁ k≤A₀ k) (h12:∀ k,A₂ k≤A₁ k) (hdd:∀ k x,d (k+1) (d k x)=0) (k:ℕ):
   LinearMap.ker (b1δ hdd A₀ A₁ A₂ k)=LinearMap.range (b1i d (fun k=>le_refl (A₀ k)) h12 k):=by
 ext x
 obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ x
 have hmk:b1δ hdd A₀ A₁ A₂ k (Submodule.Quotient.mk x)=Submodule.Quotient.mk (b1dZ hdd A₀ A₁ A₂ k x):=rfl
 rw [LinearMap.mem_ker,hmk,K5,LinearMap.mem_range]
 change d k x.1∈(A₁ k).map (d k)⊔A₂ (k+1)↔_
 constructor
 · intro hx
   obtain ⟨y,hy,a,ha,h⟩:=Submodule.mem_sup.1 hx
   obtain ⟨b,hb,rfl⟩:=Submodule.mem_map.1 hy
   have h1:d k (x.1-b)=a:=by rw [_root_.map_sub,←h,add_sub_cancel_left]
   refine ⟨Submodule.Quotient.mk ⟨x.1-b,Submodule.sub_mem _ x.2.1 (h01 k hb),?_⟩,?_⟩
   · change d k (x.1-b)∈A₂ (k+1)
     rw [h1]; exact ha
   · rw [b1i_mk,K15]
     refine K69 d A₀ A₁ k ?_
     change x.1-b-x.1∈A₁ k
     rw [sub_sub_cancel_left]
     exact Submodule.neg_mem _ hb
 · rintro ⟨y,hy⟩
   obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ y
   have h0:b1δ hdd A₀ A₁ A₂ k (Submodule.Quotient.mk x)=0:=by
     rw [←hy,b1i_mk]
     change (Submodule.Quotient.mk (b1dZ hdd A₀ A₁ A₂ k ⟨y.1,_⟩):b1H d A₁ A₂ (k+1))=0
     rw [K5]
     exact Submodule.mem_sup_right y.2.2
   rw [hmk,K5] at h0
   exact h0
theorem K138 (h01:∀ k,A₁ k≤A₀ k) (hdd:∀ k x,d (k+1) (d k x)=0) (h12:∀ k,A₂ k≤A₁ k) (k:ℕ):
   LinearMap.ker (b1i d h01 (fun k=>le_refl (A₂ k)) (k+1))=LinearMap.range (b1δ hdd A₀ A₁ A₂ k):=by
 ext x
 obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ x
 rw [LinearMap.mem_ker,b1i_mk,K5,LinearMap.mem_range]
 change x.1∈(A₀ k).map (d k)⊔A₂ (k+1)↔_
 constructor
 · intro hx
   obtain ⟨y,hy,a,ha,h⟩:=Submodule.mem_sup.1 hx
   obtain ⟨b,hb,rfl⟩:=Submodule.mem_map.1 hy
   have h1:d k b=x.1-a:=by rw [←h,add_sub_cancel_right]
   refine ⟨Submodule.Quotient.mk ⟨b,hb,?_⟩,?_⟩
   · change d k b∈A₁ (k+1)
     rw [h1]; exact Submodule.sub_mem _ x.2.1 (h12 _ ha)
   · change (Submodule.Quotient.mk (b1dZ hdd A₀ A₁ A₂ k ⟨b,_⟩):b1H d A₁ A₂ (k+1))=_
     rw [K15]
     change d k b-x.1∈_
     rw [h1,sub_sub_cancel_left]
     exact Submodule.neg_mem _ (Submodule.mem_sup_right ha)
 · rintro ⟨y,hy⟩
   obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ y
   have hy':(Submodule.Quotient.mk (b1dZ hdd A₀ A₁ A₂ k y):b1H d A₁ A₂ (k+1))=Submodule.Quotient.mk x:=hy
   rw [K15] at hy'
   have h2:=K43 d h01 (fun k=>le_refl (A₂ k)) (k+1) hy'
   have h1:d k y.1∈b1B d A₀ A₂ (k+1):=Submodule.mem_sup_left (Submodule.mem_map_of_mem y.2.1)
   have h3:=Submodule.sub_mem _ h1 h2
   have h4:d k y.1-(d k y.1-x.1)=x.1:=sub_sub_cancel _ _
   exact h4 ▸ h3
theorem K134 (h01:∀ k,A₁ k≤A₀ k):LinearMap.ker (b1i d h01 (fun k=>le_refl (A₂ k)) 0)=⊥:=by
 rw [LinearMap.ker_eq_bot']
 intro x hx
 obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ x
 rw [b1i_mk,K5] at hx
 exact (K5 x).2 hx
variable (d) in
def b1Fin (A B:∀ k,Submodule ℝ (Ω k)) (m:ℕ) (χ:ℤ):Prop:=
 (∀ k,FiniteDimensional ℝ (b1H d A B k))∧
   ∑ k∈Finset.range (m+1),(-1:ℤ)^k*(Module.finrank ℝ (b1H d A B k):ℤ)=χ
theorem K140 (h01:∀ k,A₁ k≤A₀ k) (h12:∀ k,A₂ k≤A₁ k) (hdd:∀ k x,d (k+1) (d k x)=0)
   (hdA:∀ k,∀ x∈A₂ k,d k x∈A₂ (k+1)) {m:ℕ} (hm:Subsingleton (Ω (m+1))) {a b:ℤ}
   (ha:b1Fin d A₀ A₁ m a) (hb:b1Fin d A₁ A₂ m b):b1Fin d A₀ A₂ m (a+b):=by
 obtain ⟨ha1,ha2⟩:=ha
 obtain ⟨hb1,hb2⟩:=hb
 let i:=fun k=>b1i d h01 (fun k=>le_refl (A₂ k)) k
 let p:=fun k=>b1i d (fun k=>le_refl (A₀ k)) h12 k
 let δ:=fun k=>b1δ hdd A₀ A₁ A₂ k
 have e1:∀ k,LinearMap.ker (p k)=LinearMap.range (i k):=K143 h01 h12 hdd hdA
 have e2:∀ k,LinearMap.ker (δ k)=LinearMap.range (p k):=K137 h01 h12 hdd
 have e3:∀ k,LinearMap.ker (i (k+1))=LinearMap.range (δ k):=K138 h01 hdd h12
 have hf:∀ k,FiniteDimensional ℝ (b1H d A₀ A₂ k):=fun k=>by
   have:=ha1 k
   have:=hb1 k
   have h1:FiniteDimensional ℝ (LinearMap.ker (p k)):=by rw [e1 k]; infer_instance
   have h2:FiniteDimensional ℝ (b1H d A₀ A₂ k ⧸ LinearMap.ker (p k)):=
     Module.Finite.equiv (p k).quotKerEquivRange.symm
   exact Module.Finite.of_submodule_quotient (LinearMap.ker (p k))
 refine ⟨hf,?_⟩
 let r:=fun k=>Module.finrank ℝ (LinearMap.range (i k))
 let s:=fun k=>Module.finrank ℝ (LinearMap.range (p k))
 let t:=fun k=>Module.finrank ℝ (LinearMap.range (δ k))
 have f02:∀ k,Module.finrank ℝ (b1H d A₀ A₂ k)=s k+r k:=fun k=>by
   have:=hf k
   rw [←LinearMap.finrank_range_add_finrank_ker (p k),e1 k]
 have f01:∀ k,Module.finrank ℝ (b1H d A₀ A₁ k)=t k+s k:=fun k=>by
   have:=ha1 k
   rw [←LinearMap.finrank_range_add_finrank_ker (δ k),e2 k]
 have f12:∀ k,Module.finrank ℝ (b1H d A₁ A₂ (k+1))=r (k+1)+t k:=fun k=>by
   have:=hb1 (k+1)
   rw [←LinearMap.finrank_range_add_finrank_ker (i (k+1)),e3 k]
 have f120:Module.finrank ℝ (b1H d A₁ A₂ 0)=r 0:=by
   have:=hb1 0
   rw [←LinearMap.finrank_range_add_finrank_ker (i 0),show LinearMap.ker (i 0)=⊥ from K134 h01,
     finrank_bot,add_zero]
 have ht:t m=0:=by
   have:Subsingleton (b1H d A₁ A₂ (m+1)):=(Submodule.Quotient.mk_surjective _).subsingleton
   exact Module.finrank_zero_of_subsingleton
 have key:∀ N,∑ k∈Finset.range (N+1),(-1:ℤ)^k*(Module.finrank ℝ (b1H d A₀ A₂ k):ℤ)=
     ∑ k∈Finset.range (N+1),(-1:ℤ)^k*(Module.finrank ℝ (b1H d A₀ A₁ k):ℤ)+
     ∑ k∈Finset.range (N+1),(-1:ℤ)^k*(Module.finrank ℝ (b1H d A₁ A₂ k):ℤ)-(-1)^N*(t N:ℤ):=by
   intro N
   induction N with
   | zero=>simp only [zero_add,Finset.sum_range_one,pow_zero,one_mul,f02,f01,f120]; push_cast; ring
   | succ N ih=>
     rw [Finset.sum_range_succ,ih,Finset.sum_range_succ _ (N+1),Finset.sum_range_succ _ (N+1),
       f02,f01,f12]
     push_cast
     ring
 rw [key m,ha2,hb2,ht]
 simp
theorem K153 (A:∀ k,Submodule ℝ (Ω k)) (m:ℕ):b1Fin d A A m 0:=by
 have h:∀ k,Subsingleton (b1H d A A k):=fun k=>by
   refine ⟨fun x y=>?_⟩
   obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ x
   obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ y
   rw [K15]
   exact K69 d A A k (Submodule.sub_mem _ x.2.1 y.2.1)
 refine ⟨fun k=>?_,Finset.sum_eq_zero fun k _=>?_⟩
 · have:=h k; infer_instance
 · have:=h k
   rw [Module.finrank_zero_of_subsingleton]; simp
end b1abs
end KD
namespace KD
section b1tr
theorem K170 {m k:ℕ} {γ δ:W m ℝ k} (A B:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (h:∀ v,A (B v)=v)
   (h':γ.compContinuousLinearMap A=δ.compContinuousLinearMap A):γ=δ:=by
 refine ContinuousAlternatingMap.ext fun v=>?_
 have h4:=congrArg (fun w:W m ℝ k=>w (fun i=>B (v i))) h'
 have h5:(⇑A∘fun i=>B (v i))=v:=funext fun i=>h (v i)
 simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h4
 rw [h5] at h4
 exact h4
theorem K34 {V:Type} [AddCommGroup V] [Module ℝ V] {Z Z' B B':Submodule ℝ V} (h:Z=Z') (h':B=B'):
   (FiniteDimensional ℝ (Z ⧸ B.comap Z.subtype)↔FiniteDimensional ℝ (Z' ⧸ B'.comap Z'.subtype))∧
     Module.finrank ℝ (Z ⧸ B.comap Z.subtype)=Module.finrank ℝ (Z' ⧸ B'.comap Z'.subtype):=by
 subst h; subst h'
 exact ⟨Iff.rfl,rfl⟩
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K53 {k:ℕ} {α β:SmoothForm m M k} {x:M} (h:∀ᶠ y in nhds x,α.toFun y=β.toFun y):
   (dR α).toFun x=(dR β).toFun x:=by
 have hz:=mem_chart_target (Fin m→ℝ) x
 have hs:(chartAt (Fin m→ℝ) x).symm (chartAt (Fin m→ℝ) x x)=x:=
   (chartAt (Fin m→ℝ) x).left_inv (mem_chart_source _ x)
 have h1:localScalarForm x α.toFun =ᶠ[nhds (chartAt (Fin m→ℝ) x x)] localScalarForm x β.toFun:=by
   have h2:=((chartAt (Fin m→ℝ) x).continuousAt_symm hz).eventually
     (p:=fun y=>α.toFun y=β.toFun y) (by rw [hs]; exact h)
   filter_upwards [h2] with z hz
   rw [J2,J2,atComp,atComp,hz]
 have h3:localScalarForm x (dR α).toFun (chartAt (Fin m→ℝ) x x)=
     localScalarForm x (dR β).toFun (chartAt (Fin m→ℝ) x x):=by
   rw [J8 α x hz,J8 β x hz,h1.extDeriv_eq]
 rw [J2,J2,hs] at h3
 exact K170 (dS x (chartAt (Fin m→ℝ) x x)) (dE x x) (fun v=>J33 x (mem_chart_source _ x) v) h3
theorem K147 {G:Set M} (hG:IsOpen G) {k:ℕ} {α:SmoothForm m M k} (h:α∈Van m G k):
   dR α∈Van m G (k+1):=fun x hx=>by
 have h1:(dR α).toFun x=(dR (0:SmoothForm m M k)).toFun x:=
   K53 (by filter_upwards [hG.mem_nhds hx] with y hy using h y hy)
 rw [h1,_root_.map_zero]
 rfl
theorem K115 {A B:Set M} (h:A⊆B) (k:ℕ):Van m B k≤Van m A k:=fun _ hα x hx=>hα x (h hx)
theorem K73 (G' G:Set M) (k:ℕ):
   relB m G' G k=b1B (Ω:=SmoothForm m M) (fun k=>dR (k:=k)) (Van m G') (Van m G) k:=by
 cases k <;> rfl
theorem K59 (G' G:Set M) (χ:ℤ):
   RelFin m G' G χ↔b1Fin (Ω:=SmoothForm m M) (fun k=>dR (k:=k)) (Van m G') (Van m G) m χ:=by
 have c:=fun k=>K34 (rfl:relZ m G' G k=b1Z (Ω:=SmoothForm m M) (fun k=>dR (k:=k))
   (Van m G') (Van m G) k) (K73 G' G k)
 have e:∑ k∈Finset.range (m+1),(-1:ℤ)^k*(Module.finrank ℝ (RelH m G' G k):ℤ)=
     ∑ k∈Finset.range (m+1),(-1:ℤ)^k*
       (Module.finrank ℝ (b1H (Ω:=SmoothForm m M) (fun k=>dR (k:=k)) (Van m G') (Van m G) k):ℤ):=
   Finset.sum_congr rfl fun k _=>congrArg (fun n:ℕ=>(-1:ℤ)^k*(n:ℤ)) (c k).2
 exact ⟨fun h=>⟨fun k=>(c k).1.1 (h.1 k),e.symm.trans h.2⟩,
   fun h=>⟨fun k=>(c k).1.2 (h.1 k),e.trans h.2⟩⟩
theorem K167:Subsingleton (SmoothForm m M (m+1)):=
 ⟨fun α β=>J5 fun x=>by
   have h:=J9 (Nat.lt_succ_self m)
   exact (h (α.toFun x)).trans (h (β.toFun x)).symm⟩
theorem K66 {G₀ G₁ G₂:Set M} (h₂:IsOpen G₂)
   (h01:G₀⊆G₁) (h12:G₁⊆G₂) {a b:ℤ} (ha:RelFin m G₀ G₁ a) (hb:RelFin m G₁ G₂ b):
   RelFin m G₀ G₂ (a+b):=by
 rw [K59] at ha hb ⊢
 exact K140 (K115 h01) (K115 h12) (fun k x=>dR_dR x) (fun k x hx=>K147 h₂ hx) K167 ha hb
theorem K75 (G:Set M):RelFin m G G 0:=by
 rw [K59]
 exact K153 _ m
end b1tr
section b1thms
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem relFin_trans {G₀ G₁ G₂:Set M} (h₀:IsOpen G₀) (h₁:IsOpen G₁) (h₂:IsOpen G₂)
   (h01:G₀⊆G₁) (h12:G₁⊆G₂) {a b:ℤ} (ha:RelFin m G₀ G₁ a) (hb:RelFin m G₁ G₂ b):
   RelFin m G₀ G₂ (a+b):=K66 h₂ h01 h12 ha hb
theorem relFin_self (G:Set M):RelFin m G G 0:=K75 G
end b1thms
section b1split
variable {Ω:ℕ→Type} [∀ k,AddCommGroup (Ω k)] [∀ k,Module ℝ (Ω k)] {d:∀ k,Ω k →ₗ[ℝ] Ω (k+1)}
theorem K141 (P:∀ k,Ω k →ₗ[ℝ] Ω k) (hPd:∀ k x,P (k+1) (d k x)=d k (P k x))
   {A A' T Z:∀ k,Submodule ℝ (Ω k)} (hT:∀ k x,x∈T k) (hZ:∀ k x,x∈Z k↔x=0)
   (h1:∀ k x,P k x∈A k) (h2:∀ k x,x-P k x∈A' k) (h3:∀ k,∀ x∈A k,P k x=x)
   (h4:∀ k,∀ x∈A' k,P k x=0) (k:ℕ) (hf:FiniteDimensional ℝ (b1H d A Z k))
   (hf':FiniteDimensional ℝ (b1H d A' Z k)):
   FiniteDimensional ℝ (b1H d T Z k)∧Module.finrank ℝ (b1H d T Z k)=
     Module.finrank ℝ (b1H d A Z k)+Module.finrank ℝ (b1H d A' Z k):=by
 let u:b1H d A Z k →ₗ[ℝ] b1H d T Z k:=b1i d (fun k x _=>hT k x) (fun k=>le_refl (Z k)) k
 let v:b1H d A' Z k →ₗ[ℝ] b1H d T Z k:=b1i d (fun k x _=>hT k x) (fun k=>le_refl (Z k)) k
 have hinj:∀ a b,u a+v b=0→a=0∧b=0:=by
   intro a b hab
   obtain ⟨a,rfl⟩:=Submodule.Quotient.mk_surjective _ a
   obtain ⟨b,rfl⟩:=Submodule.Quotient.mk_surjective _ b
   have h5:a.1+b.1∈b1B d T Z k:=by
     have h6:u (Submodule.Quotient.mk a)+v (Submodule.Quotient.mk b)=Submodule.Quotient.mk
       ((⟨a.1,hT k a.1,a.2.2⟩:b1Z d T Z k)+⟨b.1,hT k b.1,b.2.2⟩):=rfl
     rw [h6,K5] at hab
     exact hab
   have ha:=h3 k a.1 a.2.1
   have hb:=h4 k b.1 b.2.1
   rw [K5,K5]
   cases k with
   | zero=>
     have h6:a.1+b.1=0:=(hZ 0 _).1 h5
     have h7:a.1=0:=by
       have:=congrArg (P 0) h6
       rwa [_root_.map_add,ha,hb,add_zero,_root_.map_zero] at this
     refine ⟨(hZ 0 _).2 h7,(hZ 0 _).2 ?_⟩
     rwa [h7,zero_add] at h6
   | succ k=>
     obtain ⟨y,hy,z,hz,h⟩:=Submodule.mem_sup.1 h5
     obtain ⟨c,-,rfl⟩:=Submodule.mem_map.1 hy
     rw [(hZ _ z).1 hz,add_zero] at h
     have h7:d k (P k c)=a.1:=by
       rw [←hPd,h,_root_.map_add,ha,hb,add_zero]
     have h8:d k (c-P k c)=b.1:=by
       rw [_root_.map_sub,h7,h,add_sub_cancel_left]
     exact ⟨h7 ▸ Submodule.mem_sup_left (Submodule.mem_map_of_mem (h1 k c)),
       h8 ▸ Submodule.mem_sup_left (Submodule.mem_map_of_mem (h2 k c))⟩
 have hsurj:∀ c,∃ a b,u a+v b=c:=by
   intro c
   obtain ⟨c,rfl⟩:=Submodule.Quotient.mk_surjective _ c
   have hc:d k c.1=0:=(hZ _ _).1 c.2.2
   have h5:d k (P k c.1)=0:=by rw [←hPd,hc,_root_.map_zero]
   refine ⟨Submodule.Quotient.mk ⟨P k c.1,h1 k _,(hZ _ _).2 h5⟩,
     Submodule.Quotient.mk ⟨c.1-P k c.1,h2 k _,(hZ _ _).2 (by rw [_root_.map_sub,hc,h5,sub_zero])⟩,?_⟩
   change (Submodule.Quotient.mk ((⟨P k c.1,_⟩:b1Z d T Z k)+⟨c.1-P k c.1,_⟩):b1H d T Z k)=_
   congr 1
   exact Subtype.ext (add_sub_cancel _ _)
 let e:(b1H d A Z k × b1H d A' Z k) ≃ₗ[ℝ] b1H d T Z k:=LinearEquiv.ofBijective (u.coprod v)
   ⟨(injective_iff_map_eq_zero _).2 fun x hx=>by
       have:=hinj x.1 x.2 (by simpa [LinearMap.coprod_apply] using hx)
       exact Prod.ext this.1 this.2,
     fun c=>by
       obtain ⟨a,b,h⟩:=hsurj c
       exact ⟨(a,b),by rw [LinearMap.coprod_apply]; exact h⟩⟩
 exact ⟨Module.Finite.equiv e,by rw [←e.finrank_eq,Module.finrank_prod]⟩
end b1split
section b1dr
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem relH_deRham {U:Set M} (hU:IsClopen U) (h₁:∀ k,FiniteDimensional ℝ (RelH m Uᶜ Set.univ k))
   (h₂:∀ k,FiniteDimensional ℝ (RelH m U Set.univ k)) (k:ℕ):
   FiniteDimensional ℝ (DeRhamCohomology m M k)∧Module.finrank ℝ (DeRhamCohomology m M k)=
     Module.finrank ℝ (RelH m Uᶜ Set.univ k)+Module.finrank ℝ (RelH m U Set.univ k):=by
 classical
 let f:SmoothFun m M:=⟨fun x=>if x∈U then 1 else 0,fun x=>by
   by_cases hx:x∈U
   · refine contMDiffAt_const (c:=(1:ℝ)) |>.congr_of_eventuallyEq ?_
     filter_upwards [hU.isOpen.mem_nhds hx] with y hy using if_pos hy
   · refine contMDiffAt_const (c:=(0:ℝ)) |>.congr_of_eventuallyEq ?_
     filter_upwards [hU.compl.isOpen.mem_nhds hx] with y hy using if_neg hy⟩
 have f1:∀ x∈U,f.1 x=1:=fun x hx=>if_pos hx
 have f0:∀ x,x∉U→f.1 x=0:=fun x hx=>if_neg hx
 let P:∀ k,SmoothForm m M k →ₗ[ℝ] SmoothForm m M k:=fun k=>smulS f
 have P1:∀ k (α:SmoothForm m M k),∀ x∈U,(P k α).toFun x=α.toFun x:=fun k α x hx=>by
   change (smulS f α).toFun x=_
   rw [J106,f1 x hx,one_smul]
 have P0:∀ k (α:SmoothForm m M k),∀ x,x∉U→(P k α).toFun x=0:=fun k α x hx=>by
   change (smulS f α).toFun x=_
   rw [J106,f0 x hx,zero_smul]
 have hsub:∀ k (α β:SmoothForm m M k) x,(α-β).toFun x=α.toFun x-β.toFun x:=fun k α β x=>rfl
 have key:=K141 (Ω:=SmoothForm m M) (d:=fun k=>dR (k:=k)) P (fun k α=>J5 fun x=>by
     by_cases hx:x∈U
     · rw [P1 _ _ x hx]
       exact K53 (by filter_upwards [hU.isOpen.mem_nhds hx] with y hy using (P1 _ _ y hy).symm)
     · rw [P0 _ _ x hx]
       have h:(dR (P k α)).toFun x=(dR (0:SmoothForm m M k)).toFun x:=
         K53 (by filter_upwards [hU.compl.isOpen.mem_nhds hx] with y hy using P0 _ _ y hy)
       rw [h,_root_.map_zero]; rfl)
   (A:=Van m Uᶜ) (A':=Van m U) (T:=Van m (∅:Set M)) (Z:=Van m (Set.univ:Set M))
   (fun k α x hx=>absurd hx (Set.notMem_empty x))
   (fun k α=>⟨fun h=>J5 fun x=>h x (Set.mem_univ x),fun h x _=>by rw [h]; rfl⟩)
   (fun k α x hx=>P0 k α x hx) (fun k α x hx=>by rw [hsub,P1 k α x hx,sub_self])
   (fun k α hα=>J5 fun x=>by
     by_cases hx:x∈U
     · exact P1 k α x hx
     · rw [P0 k α x hx]; exact (hα x hx).symm)
   (fun k α hα=>J5 fun x=>by
     by_cases hx:x∈U
     · rw [P1 k α x hx]; exact hα x hx
     · exact P0 k α x hx) k
 have c1:=K34 (rfl:relZ m Uᶜ (Set.univ:Set M) k=_) (K73 Uᶜ (Set.univ:Set M) k)
 have c2:=K34 (rfl:relZ m U (Set.univ:Set M) k=_) (K73 U (Set.univ:Set M) k)
 have hZ:ClosedForm m M k=b1Z (Ω:=SmoothForm m M) (fun k=>dR (k:=k)) (Van m (∅:Set M))
     (Van m (Set.univ:Set M)) k:=by
   ext α
   rw [J89]
   constructor
   · intro h
     refine ⟨fun x hx=>absurd hx (Set.notMem_empty x),fun x _=>?_⟩
     change (dR α).toFun x=0
     rw [h]; rfl
   · intro h
     exact J5 fun x=>h.2 x (Set.mem_univ x)
 have hB:ExactForm m M k=b1B (Ω:=SmoothForm m M) (fun k=>dR (k:=k)) (Van m (∅:Set M))
     (Van m (Set.univ:Set M)) k:=by
   have h0:∀ k (α:SmoothForm m M k),α∈Van m (Set.univ:Set M) k→α=0:=fun k α h=>
     J5 fun x=>h x (Set.mem_univ x)
   cases k with
   | zero=>
     ext α
     constructor
     · intro h
       have h':α=0:=h
       rw [h']; exact Submodule.zero_mem _
     · intro h
       have h':α=0:=h0 0 α h
       rw [h']; exact Submodule.zero_mem _
   | succ k=>
     ext α
     rw [J97]
     constructor
     · rintro ⟨β,rfl⟩
       exact Submodule.mem_sup_left (Submodule.mem_map_of_mem fun x hx=>absurd hx (Set.notMem_empty x))
     · intro h
       obtain ⟨y,hy,z,hz,h⟩:=Submodule.mem_sup.1 h
       obtain ⟨β,-,rfl⟩:=Submodule.mem_map.1 hy
       exact ⟨β,by rw [←h,h0 _ z hz,add_zero]⟩
 have c3:=K34 hZ hB
 obtain ⟨k1,k2⟩:=key (c1.1.1 (h₁ k)) (c2.1.1 (h₂ k))
 exact ⟨c3.1.2 k1,c3.2.trans (k2.trans (congrArg₂ (·+·) c1.2.symm c2.2.symm))⟩
end b1dr
end KD
namespace KD
section K10
variable {m k:ℕ}
theorem K116 {E G H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H]
   [NormedSpace ℝ H] [CompleteSpace H] (F:E × ℝ→G) (hF:ContDiff ℝ ∞ F)
   (T:(E →L[ℝ] G) →L[ℝ] H) (z:E) (Ψ:ℝ→H)
   (hΨ:∀ t∈Set.Icc (0:ℝ) 1,HasDerivAt Ψ
     (T ((fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ E ℝ))) t):
   T (fderiv ℝ (fun z=>∫ t in (0:ℝ)..1,F (z,t)) z)=Ψ 1-Ψ 0:=by
 have hc:Continuous fun t:ℝ=>(fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ E ℝ):=by
   have h2:ContDiff ℝ ∞ (fun q:E × ℝ=>(fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ E ℝ)):=
     (hF.fderiv_right (m:=∞) le_rfl).clm_comp contDiff_const
   exact h2.continuous.comp (by fun_prop:Continuous fun t:ℝ=>(z,t))
 rw [(J172 F hF z).fderiv,←T.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)]
 refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>?_)
   ((T.continuous.comp hc).intervalIntegrable 0 1)
 rw [Set.uIcc_of_le zero_le_one] at ht
 exact hΨ t ht
noncomputable def b2_G (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   (F:(Fin m→ℝ)→W m ℝ (k+1)) (q:(Fin m→ℝ) × ℝ):W m ℝ k:=
 (contr (A q.1+b) (F (q.1+q.2•(A q.1+b)))).compContinuousLinearMap
   (ContinuousLinearMap.id ℝ (Fin m→ℝ)+q.2•A)
theorem K24 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ (k+1)} (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (b2_G A b F):=by
 refine contDiff_iff_contDiffAt.2 fun q=>?_
 have h1:ContDiff ℝ ∞ (fun q:(Fin m→ℝ) × ℝ=>A q.1+b):=
   (A.contDiff.comp contDiff_fst).add contDiff_const
 have h2:ContDiff ℝ ∞ (fun q:(Fin m→ℝ) × ℝ=>q.1+q.2•(A q.1+b)):=
   contDiff_fst.add (contDiff_snd.smul h1)
 have h3:ContDiff ℝ ∞ (fun q:(Fin m→ℝ) × ℝ=>
     ContinuousLinearMap.id ℝ (Fin m→ℝ)+q.2•A):=
   contDiff_const.add (contDiff_snd.smul contDiff_const)
 exact J25 (J59 h1.contDiffAt (hF.comp h2).contDiffAt) h3.contDiffAt
theorem K121 (w:W m ℝ (k+1)) (B A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ))
   (v:Fin (k+1)→Fin m→ℝ):
   w.fderivCompContinuousLinearMap B A v=
     ∑ i:Fin (k+1),(-1:ℤ)^(i:ℕ)•((contr (A (v i)) w).compContinuousLinearMap B)
       (i.removeNth v):=by
 rw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
 refine Finset.sum_congr rfl fun i _=>?_
 have h1:(fun j=>Function.update (fun _=>B) i A j (v j))=
     i.insertNth (A (v i)) (fun j=>B (i.removeNth v j)):=by
   funext j
   refine Fin.succAboveCases i ?_ (fun j=>?_) j
   · simp
   · simp [Fin.removeNth]
 rw [h1,ContinuousAlternatingMap.map_insertNth]
 rfl
theorem K107 (f:(Fin m→ℝ) →L[ℝ] W m ℝ (k+1)) (u:Fin m→ℝ)
   (B:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (v:Fin (k+1)→Fin m→ℝ):
   ∑ i:Fin (k+1),(-1:ℤ)^(i:ℕ)•((contr u (f (B (v i)))).compContinuousLinearMap B)
       (i.removeNth v)=
     f u (fun i=>B (v i))-contr u (alternatizeUncurryFin f) (fun i=>B (v i)):=by
 have h:=congrArg (fun w:W m ℝ (k+1)=>w (fun i=>B (v i))) (alt_cartan f u)
 simp only [ContinuousAlternatingMap.add_apply] at h
 rw [←h,add_sub_cancel_left,alternatizeUncurryFin_apply]
 rfl
theorem K96 {E Y G H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
   [NormedAddCommGroup H] [NormedSpace ℝ H] (B:E →L[ℝ] Y →L[ℝ] G) (T:G →L[ℝ] H)
   (A:E →L[ℝ] E) (b:E) {η:E→Y} (hη:ContDiff ℝ ∞ η) (z:E) (t:ℝ) {D:E →L[ℝ] H}
   (hD:HasFDerivAt (fun z=>T (B (A z+b) (η (z+t•(A z+b))))) D z) (v:E):
   D v=T (B (A v) (η (z+t•(A z+b))))+T (B (A z+b) (fderiv ℝ η (z+t•(A z+b))
     ((ContinuousLinearMap.id ℝ E+t•A) v))):=by
 have h2:HasFDerivAt (fun z:E=>A z+b) A z:=A.hasFDerivAt.add_const b
 have h3:HasFDerivAt (fun z:E=>z+t•(A z+b))
     (ContinuousLinearMap.id ℝ E+t•A) z:=(hasFDerivAt_id z).add (h2.const_smul t)
 have h4:HasFDerivAt (fun z:E=>η (z+t•(A z+b)))
     ((fderiv ℝ η (z+t•(A z+b))).comp (ContinuousLinearMap.id ℝ E+t•A)) z:=
   HasFDerivAt.comp z ((hη.differentiable (by simp)) _).hasFDerivAt h3
 have h5:=(B.hasFDerivAt.comp z h2).clm_apply h4
 have h6:=T.hasFDerivAt.comp z h5
 rw [hD.unique h6]
 simp only [ContinuousLinearMap.comp_apply,_root_.add_apply,
   ContinuousLinearMap.flip_apply,map_add,Function.comp_apply]
 exact add_comm _ _
theorem K123 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ (k+1)} (hF:ContDiff ℝ ∞ F) (z:Fin m→ℝ) (t:ℝ)
   (v:Fin m→ℝ):
   (fderiv ℝ (b2_G A b F) (z,t)).comp (ContinuousLinearMap.inl ℝ (Fin m→ℝ) ℝ) v=
     (contr (A v) (F (z+t•(A z+b)))).compContinuousLinearMap
       (ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A)+
     (contr (A z+b) (fderiv ℝ F (z+t•(A z+b))
       ((ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A) v))).compContinuousLinearMap
       (ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A):=by
 have h1:HasFDerivAt (fun z=>b2_G A b F (z,t))
     ((fderiv ℝ (b2_G A b F) (z,t)).comp (ContinuousLinearMap.inl ℝ (Fin m→ℝ) ℝ)) z:=
   J175 (b2_G A b F) z t ((K24 A b hF).differentiable (by simp) (z,t))
 exact K96 (contrL (m:=m) (V:=ℝ) (k:=k))
   (compContinuousLinearMapCLM (ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A):
     W m ℝ k →L[ℝ] W m ℝ k) A b hF z t h1 v
end K10
end KD
namespace KD
section b2_hom2
variable {m k:ℕ}
theorem K86 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ (k+1)} (hF:ContDiff ℝ ∞ F) (z:Fin m→ℝ) (t:ℝ)
   (hd:extDeriv F (z+t•(A z+b))=0):
   HasDerivAt (fun t:ℝ=>(F (z+t•(A z+b))).compContinuousLinearMap
       (ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A))
     (alternatizeUncurryFinCLM (n:=k) ℝ (Fin m→ℝ) ℝ
       ((fderiv ℝ (b2_G A b F) (z,t)).comp (ContinuousLinearMap.inl ℝ (Fin m→ℝ) ℝ))) t:=by
 have e1:HasDerivAt (fun t:ℝ=>z+t•(A z+b)) (A z+b) t:=by
   have:=((hasDerivAt_id t).smul_const (A z+b)).const_add z
   simpa using this
 have e2:HasDerivAt (fun t:ℝ=>F (z+t•(A z+b)))
     (fderiv ℝ F (z+t•(A z+b)) (A z+b)) t:=
   ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t e1
 have e3:HasDerivAt (fun t:ℝ=>ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A) A t:=by
   have:=((hasDerivAt_id t).smul_const A).const_add (ContinuousLinearMap.id ℝ (Fin m→ℝ))
   simpa using this
 have e4:=(e2.hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap
   e3.hasFDerivAt).hasDerivAt
 refine e4.congr_deriv ?_
 have h0:=K107 (fderiv ℝ F (z+t•(A z+b))) (A z+b)
   (ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A)
 have h1:alternatizeUncurryFin (fderiv ℝ F (z+t•(A z+b)))=0:=hd
 have h2:contr (A z+b) (0:W m ℝ (k+2))=0:=(contrL (A z+b)).map_zero
 rw [h1,h2] at h0
 ext v
 have h3:=h0 v
 rw [alternatizeUncurryFinCLM_apply,alternatizeUncurryFin_apply]
 have h6:∀ i:Fin (k+1),(-1:ℤ)^(i:ℕ)•((fderiv ℝ (b2_G A b F) (z,t)).comp
     (ContinuousLinearMap.inl ℝ (Fin m→ℝ) ℝ) (v i)) (i.removeNth v)=
     (-1:ℤ)^(i:ℕ)•((contr (A (v i)) (F (z+t•(A z+b)))).compContinuousLinearMap
       (ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A)) (i.removeNth v)+
     (-1:ℤ)^(i:ℕ)•((contr (A z+b) (fderiv ℝ F (z+t•(A z+b))
       ((ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A) (v i)))).compContinuousLinearMap
       (ContinuousLinearMap.id ℝ (Fin m→ℝ)+t•A)) (i.removeNth v):=fun i=>by
   rw [K123 A b hF,ContinuousAlternatingMap.add_apply,zsmul_add]
 rw [Finset.sum_congr rfl fun i _=>h6 i,Finset.sum_add_distrib,←K121,h3]
 simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
   ContinuousLinearMap.toSpanSingleton_apply,one_smul,ContinuousAlternatingMap.add_apply]
 refine Eq.trans ?_ (congrArg _ (sub_zero _).symm)
 exact add_comm _ _
end b2_hom2
end KD
namespace KD
section b2_hom2
variable {m k:ℕ}
noncomputable def K10 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   (F:(Fin m→ℝ)→W m ℝ (k+1)) (z:Fin m→ℝ):W m ℝ k:=
 ∫ t in (0:ℝ)..1,b2_G A b F (z,t)
set_option maxHeartbeats 1000000 in
theorem K87 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ (k+1)} (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (K10 A b F):=
 par (G:=W m ℝ k) _ (K24 A b hF)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem K74 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ (k+1)} (hF:ContDiff ℝ ∞ F) (z:Fin m→ℝ)
   (hd:∀ t∈Set.Icc (0:ℝ) 1,extDeriv F (z+t•(A z+b))=0):
   extDeriv (K10 A b F) z=(F (z+(A z+b))).compContinuousLinearMap
     (ContinuousLinearMap.id ℝ (Fin m→ℝ)+A)-F z:=by
 have h:=K116 (b2_G A b F) (K24 A b hF)
   (alternatizeUncurryFinCLM (n:=k) ℝ (Fin m→ℝ) ℝ) z _
   (fun t ht=>K86 A b hF z t (hd t ht))
 refine Eq.trans ?_ (h.trans ?_)
 · rfl
 · ext v
   simp
end b2_hom2
end KD
namespace KD
section b2_hom2
variable {m k:ℕ}
theorem K98 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ (k+1)} {O U:Set (Fin m→ℝ)} (hO:IsOpen O) (hU:IsOpen U)
   (hF:ContDiffOn ℝ ∞ F U)
   (hOU:∀ z∈O,∀ t∈Set.Icc (0:ℝ) 1,z+t•(A z+b)∈U):
   ContDiffOn ℝ ∞ (K10 A b F) O∧∀ z∈O,
     (∀ t∈Set.Icc (0:ℝ) 1,extDeriv F (z+t•(A z+b))=0)→
     extDeriv (K10 A b F) z=(F (z+(A z+b))).compContinuousLinearMap
       (ContinuousLinearMap.id ℝ (Fin m→ℝ)+A)-F z:=by
 have key:∀ z0∈O,∃ F':(Fin m→ℝ)→W m ℝ (k+1),ContDiff ℝ ∞ F'∧
     K10 A b F =ᶠ[nhds z0] K10 A b F'∧∀ t∈Set.Icc (0:ℝ) 1,
       F' =ᶠ[nhds (z0+t•(A z0+b))] F:=by
   intro z0 hz0
   obtain ⟨R,hR,hRO⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hz0)
   let φ:(Fin m→ℝ) × ℝ→Fin m→ℝ:=fun q=>q.1+q.2•(A q.1+b)
   have hφ:Continuous φ:=by fun_prop
   have hK:IsCompact (φ '' (Metric.closedBall z0 R ×ˢ Set.Icc (0:ℝ) 1)):=
     ((isCompact_closedBall z0 R).prod isCompact_Icc).image hφ
   have hKO:φ '' (Metric.closedBall z0 R ×ˢ Set.Icc (0:ℝ) 1)⊆U:=by
     rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
     exact hOU z (hRO hz) t ht
   obtain ⟨F',h1,h2⟩:=globalize_compact hU hK hKO hF
   refine ⟨F',h1,?_,fun t ht=>h2 _ ⟨(z0,t),⟨Metric.mem_closedBall_self hR.le,ht⟩,rfl⟩⟩
   filter_upwards [Metric.closedBall_mem_nhds z0 hR] with z hz
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw [Set.uIcc_of_le zero_le_one] at ht
   have h3:F' (z+t•(A z+b))=F (z+t•(A z+b)):=
     (h2 _ ⟨(z,t),⟨hz,ht⟩,rfl⟩).eq_of_nhds
   simp only [b2_G,h3]
 refine ⟨fun z hz=>?_,fun z hz hd=>?_⟩
 · obtain ⟨F',h1,h2,-⟩:=key z hz
   exact ((K87 A b h1).contDiffAt.congr_of_eventuallyEq h2).contDiffWithinAt
 · obtain ⟨F',h1,h2,h3⟩:=key z hz
   rw [h2.extDeriv_eq,K74 A b h1 z fun t ht=>?_]
   · have h4:=(h3 1 ⟨zero_le_one,le_rfl⟩).eq_of_nhds
     have h5:=(h3 0 ⟨le_rfl,zero_le_one⟩).eq_of_nhds
     rw [one_smul] at h4
     rw [zero_smul,add_zero] at h5
     rw [h4,h5]
   · rw [(h3 t ht).extDeriv_eq]
     exact hd t ht
theorem K104 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ (k+1)} {z:Fin m→ℝ}
   (h:∀ t∈Set.Icc (0:ℝ) 1,F (z+t•(A z+b))=0):K10 A b F z=0:=by
 have h1:K10 A b F z=∫ t in (0:ℝ)..1,(0:W m ℝ k):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw [Set.uIcc_of_le zero_le_one] at ht
   have h2:contr (A z+b) (0:W m ℝ (k+1))=0:=(contrL (A z+b)).map_zero
   simp only [b2_G,h t ht,h2]
   rfl
 rw [h1,intervalIntegral.integral_zero]
theorem K136 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ)
   {F:(Fin m→ℝ)→W m ℝ 0} {U:Set (Fin m→ℝ)} (hU:IsOpen U)
   (hF:ContDiffOn ℝ ∞ F U) {z:Fin m→ℝ}
   (hz:∀ t∈Set.Icc (0:ℝ) 1,z+t•(A z+b)∈U)
   (hd:∀ t∈Set.Icc (0:ℝ) 1,extDeriv F (z+t•(A z+b))=0):
   F (z+(A z+b))=F z:=by
 have h:∀ t∈Set.Icc (0:ℝ) 1,HasDerivAt (fun t:ℝ=>F (z+t•(A z+b))) 0 t:=by
   intro t ht
   have e1:HasDerivAt (fun t:ℝ=>z+t•(A z+b)) (A z+b) t:=by
     have:=((hasDerivAt_id t).smul_const (A z+b)).const_add z
     simpa using this
   have e2:HasDerivAt (fun t:ℝ=>F (z+t•(A z+b)))
       (fderiv ℝ F (z+t•(A z+b)) (A z+b)) t:=
     ((hF.contDiffAt (hU.mem_nhds (hz t ht))).differentiableAt
       (by simp)).hasFDerivAt.comp_hasDerivAt t e1
   refine e2.congr_deriv ?_
   have h1:alternatizeUncurryFin (fderiv ℝ F (z+t•(A z+b)))=0:=hd t ht
   rw [←J123 (fderiv ℝ F (z+t•(A z+b))) (A z+b),h1]
   exact (contrL (A z+b)).map_zero
 have h2:=constant_of_has_deriv_right_zero (a:=(0:ℝ)) (b:=1)
   (f:=fun t:ℝ=>F (z+t•(A z+b)))
   (fun t ht=>(h t ht).continuousAt.continuousWithinAt)
   (fun t ht=>(h t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one,le_rfl⟩
 simpa using h2
end b2_hom2
end KD
namespace KD
section b2_man
variable {m:ℕ} {M:Type} [TopologicalSpace M] [ChartedSpace (Fin m→ℝ) M] {k:ℕ}
open Classical in
noncomputable def K28 (p:M) (g:(Fin m→ℝ)→W m ℝ k) (x:M):W m ℝ k:=
 if x∈(chartAt (Fin m→ℝ) p).source then
   (g (chartAt (Fin m→ℝ) p x)).compContinuousLinearMap (dE p x)
 else 0
noncomputable def K31 (p:M) (g:(Fin m→ℝ)→W m ℝ k) (x:M):
   (TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ:=K28 p g x
theorem K32 (p:M) (g:(Fin m→ℝ)→W m ℝ k) {x:M}
   (hx:x∈(chartAt (Fin m→ℝ) p).source):
   K28 p g x=(g (chartAt (Fin m→ℝ) p x)).compContinuousLinearMap (dE p x):=if_pos hx
theorem K61 (p:M) (g:(Fin m→ℝ)→W m ℝ k) {x:M}
   (hx:x∉(chartAt (Fin m→ℝ) p).source):K28 p g x=0:=if_neg hx
theorem K51 (p:M) (g:(Fin m→ℝ)→W m ℝ k) {L:Set (Fin m→ℝ)}
   (h0:∀ z,z∉L→ g z=0) {x:M} (hx:x∉(chartAt (Fin m→ℝ) p).symm '' L):
   K28 p g x=0:=by
 by_cases h:x∈(chartAt (Fin m→ℝ) p).source
 · rw [K32 p g h,h0 _ fun h4=>hx ⟨_,h4,(chartAt (Fin m→ℝ) p).left_inv h⟩]
   rfl
 · exact K61 p g h
theorem K70 (α:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ) (y:M)
   (A B:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):
   (atComp α y A).compContinuousLinearMap B=atComp α y (A.comp B):=rfl
theorem K91 (α:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ) (y:M):
   atComp α y (ContinuousLinearMap.id ℝ (Fin m→ℝ))=(α y:W m ℝ k):=rfl
theorem K99 (p:M) (g:(Fin m→ℝ)→W m ℝ k) (y:M)
   (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):
   atComp (K31 p g) y A=(K28 p g y).compContinuousLinearMap A:=rfl
variable [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K95 (w:W m ℝ k) (A B:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):
   (w.compContinuousLinearMap A).compContinuousLinearMap B=
     w.compContinuousLinearMap (A.comp B):=rfl
theorem K120 (w:W m ℝ k):
   w.compContinuousLinearMap (ContinuousLinearMap.id ℝ (Fin m→ℝ))=w:=rfl
theorem K44 (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)):
   (0:W m ℝ k).compContinuousLinearMap A=0:=rfl
theorem K48 (p:M) (g:(Fin m→ℝ)→W m ℝ k) {z:Fin m→ℝ}
   (hz:z∈(chartAt (Fin m→ℝ) p).target):localScalarForm p (K31 p g) z=g z:=by
 rw [J2]
 have h1:=(chartAt (Fin m→ℝ) p).map_target hz
 rw [K99,K32 p g h1,K95,dE_dS p hz,K120,
   (chartAt (Fin m→ℝ) p).right_inv hz]
theorem K131 (p:M) (α:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ) {x:M}
   (hx:x∈(chartAt (Fin m→ℝ) p).source):
   (α x:W m ℝ k)=(localScalarForm p α (chartAt (Fin m→ℝ) p x)).compContinuousLinearMap
     (dE p x):=by
 rw [J2,K70,dS_dE p hx,K91,
   (chartAt (Fin m→ℝ) p).left_inv hx]
theorem K2 (p:M) (α:∀ x:M,(TangentSpace 𝓘(ℝ,Fin m→ℝ) x) [⋀^Fin k]→L[ℝ] ℝ)
   {z:Fin m→ℝ} (hz:z∈(chartAt (Fin m→ℝ) p).target):
   localScalarForm p α z=0↔α ((chartAt (Fin m→ℝ) p).symm z)=0:=by
 constructor
 · intro h
   have h1:=K131 p α ((chartAt (Fin m→ℝ) p).map_target hz)
   rw [(chartAt (Fin m→ℝ) p).right_inv hz,h,K44] at h1
   exact h1
 · intro h
   rw [J2]
   unfold atComp
   rw [h]
   rfl
theorem K41 [T2Space M] (p:M) {g:(Fin m→ℝ)→W m ℝ k}
   {L:Set (Fin m→ℝ)} (hL:IsCompact L) (hLt:L⊆(chartAt (Fin m→ℝ) p).target)
   (hg:ContDiffOn ℝ ∞ g (chartAt (Fin m→ℝ) p).target) (h0:∀ z,z∉L→ g z=0) (x₀:M):
   ContDiffAt ℝ ∞ (localScalarForm x₀ (K31 p g)) (chartAt (Fin m→ℝ) x₀ x₀):=by
 have hzt:=mem_chart_target (Fin m→ℝ) x₀
 have hinv:(chartAt (Fin m→ℝ) x₀).symm (chartAt (Fin m→ℝ) x₀ x₀)=x₀:=
   (chartAt (Fin m→ℝ) x₀).left_inv (mem_chart_source _ x₀)
 by_cases hx:x₀∈(chartAt (Fin m→ℝ) p).source
 · have hx':(chartAt (Fin m→ℝ) x₀).symm (chartAt (Fin m→ℝ) x₀ x₀)∈
       (chartAt (Fin m→ℝ) p).source:=by rw [hinv]; exact hx
   have h1:localScalarForm x₀ (K31 p g) =ᶠ[nhds (chartAt (Fin m→ℝ) x₀ x₀)] fun z=>
       (g (trans x₀ p z)).compContinuousLinearMap (fderiv ℝ (trans x₀ p) z):=by
     filter_upwards [J56 x₀ p hzt hx'] with z hz
     rw [J28 x₀ p hz.1 hz.2,K48]
     exact (chartAt (Fin m→ℝ) p).map_source hz.2
   refine ContDiffAt.congr_of_eventuallyEq ?_ h1
   refine J25 ?_ (J0 x₀ p hzt hx')
   have h2:trans x₀ p (chartAt (Fin m→ℝ) x₀ x₀)∈(chartAt (Fin m→ℝ) p).target:=
     (chartAt (Fin m→ℝ) p).map_source hx'
   exact (hg.contDiffAt ((chartAt (Fin m→ℝ) p).open_target.mem_nhds h2)).comp _
     (J3 x₀ p hzt hx')
 · have hc:IsClosed ((chartAt (Fin m→ℝ) p).symm '' L):=
     (hL.image_of_continuousOn ((chartAt (Fin m→ℝ) p).continuousOn_symm.mono hLt)).isClosed
   have hn:x₀∉(chartAt (Fin m→ℝ) p).symm '' L:=by
     rintro ⟨z,hz,rfl⟩
     exact hx ((chartAt (Fin m→ℝ) p).map_target (hLt hz))
   have h1:localScalarForm x₀ (K31 p g) =ᶠ[nhds (chartAt (Fin m→ℝ) x₀ x₀)] fun _=>0:=by
     have h2:ContinuousAt (chartAt (Fin m→ℝ) x₀).symm (chartAt (Fin m→ℝ) x₀ x₀):=
       (chartAt (Fin m→ℝ) x₀).continuousAt_symm hzt
     have h3:=h2.eventually (hc.isOpen_compl.mem_nhds (by rw [hinv]; exact hn))
     filter_upwards [h3,(chartAt (Fin m→ℝ) x₀).open_target.mem_nhds hzt] with z hz hzt'
     rw [K2 x₀ _ hzt']
     exact K51 p g h0 hz
   exact contDiffAt_const.congr_of_eventuallyEq h1
theorem K114 [T2Space M] (p:M) {g:(Fin m→ℝ)→W m ℝ k}
   {L:Set (Fin m→ℝ)} (hL:IsCompact L) (hLt:L⊆(chartAt (Fin m→ℝ) p).target)
   (hg:ContDiffOn ℝ ∞ g (chartAt (Fin m→ℝ) p).target) (h0:∀ z,z∉L→ g z=0):
   ∃ γ:SmoothForm m M k,
     (∀ z∈(chartAt (Fin m→ℝ) p).target,localScalarForm p γ.toFun z=g z)∧
     ∀ x,x∉(chartAt (Fin m→ℝ) p).symm '' L→γ.toFun x=0:=by
 exact ⟨⟨K31 p g,K41 p hL hLt hg h0⟩,fun z hz=>K48 p g hz,
   fun x hx=>K51 p g h0 hx⟩
theorem K65 (α:SmoothForm m M k) {U:Set M} (hU:IsOpen U)
   (h:∀ x∈U,α.toFun x=0):∀ x∈U,(dR α).toFun x=0:=by
 intro x hx
 have hzt:=mem_chart_target (Fin m→ℝ) x
 have hinv:(chartAt (Fin m→ℝ) x).symm (chartAt (Fin m→ℝ) x x)=x:=
   (chartAt (Fin m→ℝ) x).left_inv (mem_chart_source _ x)
 have h1:localScalarForm x (dR α).toFun (chartAt (Fin m→ℝ) x x)=0:=by
   rw [J8 α x hzt]
   have h2:localScalarForm x α.toFun =ᶠ[nhds (chartAt (Fin m→ℝ) x x)] fun _=>0:=by
     have h2:ContinuousAt (chartAt (Fin m→ℝ) x).symm (chartAt (Fin m→ℝ) x x):=
       (chartAt (Fin m→ℝ) x).continuousAt_symm hzt
     have h3:=h2.eventually (hU.mem_nhds (by rw [hinv]; exact hx))
     filter_upwards [h3,(chartAt (Fin m→ℝ) x).open_target.mem_nhds hzt] with z hz hzt'
     exact (K2 x _ hzt').2 (h _ hz)
   rw [h2.extDeriv_eq]
   ext v
   simp [extDeriv,alternatizeUncurryFin_apply]
 rw [K2 x _ hzt,hinv] at h1
 exact h1
end b2_man
end KD
namespace KD
section b2_main
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K33 (X:Type) [AddCommGroup X] [Module ℝ X] [Subsingleton X]:
   Module.Finite ℝ X:=
 Module.Finite.of_surjective (0:ℝ →ₗ[ℝ] X) fun x=>⟨0,Subsingleton.elim _ _⟩
omit [T2Space M] in
theorem K17 {G' G:Set M} {k:ℕ} (h:relZ m G' G k≤ relB m G' G k):
   Subsingleton (RelH m G' G k):=
 Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 h)
omit [T2Space M] in
theorem K29 {G' G:Set M} (h:∀ k,relZ m G' G k≤ relB m G' G k):
   RelFin m G' G 0:=by
 have h1:∀ k,Subsingleton (RelH m G' G k):=fun k=>
   K17 (h k)
 refine ⟨fun k=>?_,Finset.sum_eq_zero fun k _=>?_⟩
 · have:=h1 k
   exact K33 _
 · have:=h1 k
   rw [Module.finrank_zero_of_subsingleton]
   simp
omit [T2Space M] in
theorem K27 (p:M) {G:Set M} {k:ℕ} {α:SmoothForm m M k}
   (hα:dR α∈Van m G (k+1)) {w:Fin m→ℝ} (hw:w∈(chartAt (Fin m→ℝ) p).target)
   (hG:(chartAt (Fin m→ℝ) p).symm w∈G):
   extDeriv (localScalarForm p α.toFun) w=0:=by
 rw [←J8 α p hw]
 exact (K2 p _ hw).2 (hα _ hG)
theorem K111 (p:M) {O K:Set (Fin m→ℝ)} (hO:IsOpen O) (hK:IsCompact K) (hKO:K⊆O)
   (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ) {G' G:Set M}
   (hflow:∀ z∈O,∀ s∈Set.Icc (0:ℝ) 1,z+s•(A z+b)∈(chartAt (Fin m→ℝ) p).target)
   (hsG:∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G→∀ s∈Set.Icc (0:ℝ) 1,
     (chartAt (Fin m→ℝ) p).symm (z+s•(A z+b))∈G)
   (hsG':∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G'→∀ s∈Set.Icc (0:ℝ) 1,
     (chartAt (Fin m→ℝ) p).symm (z+s•(A z+b))∈G')
   {k:ℕ} {α:SmoothForm m M (k+1)} (hα:α∈relZ m G' G (k+1)):
   ∃ γ:SmoothForm m M k,γ∈Van m G' k∧∀ z∈K,(chartAt (Fin m→ℝ) p).symm z∈G→
     localScalarForm p (α+dR γ).toFun z=
       (localScalarForm p α.toFun (z+(A z+b))).compContinuousLinearMap
         (ContinuousLinearMap.id ℝ (Fin m→ℝ)+A):=by
 have hOU:O⊆(chartAt (Fin m→ℝ) p).target:=fun z hz=>by
   have:=hflow z hz 0 ⟨le_rfl,zero_le_one⟩
   rwa [zero_smul,add_zero] at this
 have hF:ContDiffOn ℝ ∞ (localScalarForm p α.toFun) (chartAt (Fin m→ℝ) p).target:=
   fun z hz=>(J60 α p hz).contDiffWithinAt
 obtain ⟨hsm,hform⟩:=K98 A b hO (chartAt (Fin m→ℝ) p).open_target hF hflow
 obtain ⟨L,hL,hKL,hLO⟩:=exists_compact_between hK hO hKO
 obtain ⟨f,hf1,hf0,-⟩:=exists_contMDiffMap_one_nhds_of_subset_interior
   (n:=(⊤:ℕ∞)) 𝓘(ℝ,Fin m→ℝ) hK.isClosed hKL
 have hfs:ContDiff ℝ ∞ (fun x=>f x):=f.contMDiff.contDiff
 have hg:ContDiff ℝ ∞ (fun z=>f z•K10 A b (localScalarForm p α.toFun) z):=by
   refine contDiff_iff_contDiffAt.2 fun x=>?_
   by_cases hx:x∈L
   · exact hfs.contDiffAt.smul (hsm.contDiffAt (hO.mem_nhds (hLO hx)))
   · refine (contDiffAt_const (c:=(0:W m ℝ k))).congr_of_eventuallyEq ?_
     filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
     rw [hf0 y hy,zero_smul]
 obtain ⟨γ,hγ1,hγ2⟩:=K114 p hL (hLO.trans hOU) hg.contDiffOn
   (fun z hz=>by rw [hf0 z hz,zero_smul])
 refine ⟨γ,fun x hx=>?_,fun z hz hzG=>?_⟩
 · by_cases hxL:x∈(chartAt (Fin m→ℝ) p).symm '' L
   · obtain ⟨z,hz,rfl⟩:=hxL
     refine (K2 p _ (hOU (hLO hz))).1 ?_
     rw [hγ1 z (hOU (hLO hz)),K104 A b fun t ht=>?_,smul_zero]
     exact (K2 p _ (hflow z (hLO hz) t ht)).2 (hα.1 _ (hsG' z (hLO hz) hx t ht))
   · exact hγ2 x hxL
 · have h1:localScalarForm p γ.toFun =ᶠ[nhds z] K10 A b (localScalarForm p α.toFun):=by
     filter_upwards [eventually_nhdsSet_iff_forall.mp hf1 z hz,
       hO.mem_nhds (hKO hz)] with w hw hwO
     rw [hγ1 w (hOU hwO),hw,one_smul]
   have h2:localScalarForm p (α+dR γ).toFun z=
       localScalarForm p α.toFun z+localScalarForm p (dR γ).toFun z:=rfl
   rw [h2,J8 γ p (hOU (hKO hz)),h1.extDeriv_eq,hform z (hKO hz) fun t ht=>
     K27 p hα.2 (hflow z (hKO hz) t ht) (hsG z (hKO hz) hzG t ht)]
   exact add_sub_cancel _ _
omit [T2Space M] in
theorem K45 (p:M) (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ) {G' G:Set M}
   {z:Fin m→ℝ}
   (hflow:∀ s∈Set.Icc (0:ℝ) 1,z+s•(A z+b)∈(chartAt (Fin m→ℝ) p).target)
   (hsG:∀ s∈Set.Icc (0:ℝ) 1,(chartAt (Fin m→ℝ) p).symm (z+s•(A z+b))∈G)
   {α:SmoothForm m M 0} (hα:α∈relZ m G' G 0):
   localScalarForm p α.toFun (z+(A z+b))=localScalarForm p α.toFun z:=
 K136 A b (chartAt (Fin m→ℝ) p).open_target
   (fun z hz=>(J60 α p hz).contDiffWithinAt) hflow
   fun t ht=>K27 p hα.2 (hflow t ht) (hsG t ht)
theorem b2_acyclic (p:M) {O K:Set (Fin m→ℝ)} (hO:IsOpen O) (hK:IsCompact K) (hKO:K⊆O)
   (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ) {G' G:Set M} (hG':IsOpen G')
   (hG:IsOpen G) (hsub:G'⊆G)
   (hdiff:∀ x∈G,x∉G'→x∈(chartAt (Fin m→ℝ) p).source∧chartAt (Fin m→ℝ) p x∈K)
   (hflow:∀ z∈O,∀ s∈Set.Icc (0:ℝ) 1,z+s•(A z+b)∈(chartAt (Fin m→ℝ) p).target)
   (hsG:∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G→∀ s∈Set.Icc (0:ℝ) 1,
     (chartAt (Fin m→ℝ) p).symm (z+s•(A z+b))∈G)
   (hsG':∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G'→∀ s∈Set.Icc (0:ℝ) 1,
     (chartAt (Fin m→ℝ) p).symm (z+s•(A z+b))∈G')
   (hend:∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G→
     (chartAt (Fin m→ℝ) p).symm (z+(A z+b))∈G') (k:ℕ):
   relZ m G' G k≤ relB m G' G k:=by
 have hend':∀ z∈O,z+(A z+b)∈(chartAt (Fin m→ℝ) p).target:=fun z hz=>by
   have:=hflow z hz 1 ⟨zero_le_one,le_rfl⟩
   rwa [one_smul] at this
 cases k with
 | zero=>
   intro α hα x hx
   by_cases hxG':x∈G'
   · exact hα.1 x hxG'
   obtain ⟨hxs,hxK⟩:=hdiff x hx hxG'
   have hx':(chartAt (Fin m→ℝ) p).symm (chartAt (Fin m→ℝ) p x)=x:=
     (chartAt (Fin m→ℝ) p).left_inv hxs
   have h1:=K45 p A b (z:=chartAt (Fin m→ℝ) p x) (hflow _ (hKO hxK))
     (hsG _ (hKO hxK) (by rw [hx']; exact hx)) hα
   have h2:=(K2 p α.toFun (hend' _ (hKO hxK))).2
     (hα.1 _ (hend _ (hKO hxK) (by rw [hx']; exact hx)))
   have h3:=(K2 p α.toFun ((chartAt (Fin m→ℝ) p).map_source hxs)).1
     (h1.symm.trans h2)
   rwa [hx'] at h3
 | succ k=>
   intro α hα
   obtain ⟨γ,hγ1,hγ2⟩:=K111 p hO hK hKO A b hflow hsG hsG' hα
   refine Submodule.mem_sup.2 ⟨dR (-γ),Submodule.mem_map_of_mem (Submodule.neg_mem _ hγ1),
     α+dR γ,fun x hx=>?_,?_⟩
   · by_cases hxG':x∈G'
     · change α.toFun x+(dR γ).toFun x=0
       rw [hα.1 x hxG',K65 γ hG' hγ1 x hxG',add_zero]
     obtain ⟨hxs,hxK⟩:=hdiff x hx hxG'
     have hx':(chartAt (Fin m→ℝ) p).symm (chartAt (Fin m→ℝ) p x)=x:=
       (chartAt (Fin m→ℝ) p).left_inv hxs
     have h1:=hγ2 _ hxK (by rw [hx']; exact hx)
     rw [(K2 p α.toFun (hend' _ (hKO hxK))).2
       (hα.1 _ (hend _ (hKO hxK) (by rw [hx']; exact hx))),K44] at h1
     have h3:=(K2 p _ ((chartAt (Fin m→ℝ) p).map_source hxs)).1 h1
     rwa [hx'] at h3
   · rw [map_neg]
     abel
theorem rel_acyclic (p:M) {O K:Set (Fin m→ℝ)} (hO:IsOpen O) (hK:IsCompact K) (hKO:K⊆O)
   (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ) {G' G:Set M} (hG':IsOpen G')
   (hG:IsOpen G) (hsub:G'⊆G)
   (hdiff:∀ x∈G,x∉G'→x∈(chartAt (Fin m→ℝ) p).source∧chartAt (Fin m→ℝ) p x∈K)
   (hflow:∀ z∈O,∀ s∈Set.Icc (0:ℝ) 1,z+s•(A z+b)∈(chartAt (Fin m→ℝ) p).target)
   (hsG:∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G→∀ s∈Set.Icc (0:ℝ) 1,
     (chartAt (Fin m→ℝ) p).symm (z+s•(A z+b))∈G)
   (hsG':∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G'→∀ s∈Set.Icc (0:ℝ) 1,
     (chartAt (Fin m→ℝ) p).symm (z+s•(A z+b))∈G')
   (hend:∀ z∈O,(chartAt (Fin m→ℝ) p).symm z∈G→
     (chartAt (Fin m→ℝ) p).symm (z+(A z+b))∈G'):RelFin m G' G 0:=
 K29 (b2_acyclic p hO hK hKO A b hG' hG hsub hdiff hflow hsG hsG' hend)
end b2_main
end KD
namespace KD
section b3_abs
variable {m:ℕ} {M:Type} [TopologicalSpace M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K4 {A B:Set M} (h:A⊆B) (k:ℕ):Van m B k≤Van m A k:=
 fun _ hα x hx=>hα x (h hx)
theorem K39 {G' A B:Set M} (h:A⊆B):∀ k,relB m G' B k≤ relB m G' A k
 | 0=>K4 h 0
 | k+1=>sup_le_sup_left (K4 h (k+1)) _
theorem K7 {A B:Set M} {k:ℕ} {α:SmoothForm m M k} (h1:α∈Van m A k)
   (h2:α∈Van m B k):α∈Van m (A∪B) k:=fun x hx=>hx.elim (h1 x) (h2 x)
theorem K16 {U:Set M} (hU:IsOpen U) {k:ℕ} {α:SmoothForm m M k} (h:α∈Van m U k):
   dR α∈Van m U (k+1):=K65 α hU h
variable {G' U₁ U₂:Set M} (ψ:∀ k,SmoothForm m M k →ₗ[ℝ] SmoothForm m M k)
theorem K58 (h₁:IsOpen U₁) (h₂:IsOpen U₂) (hs₁:G'⊆U₁)
   (hψ₁:∀ k (β:SmoothForm m M k),β∈Van m (U₁∩U₂) k→ψ k β∈Van m U₁ k)
   (hψ₂:∀ k (β:SmoothForm m M k),β∈Van m (U₁∩U₂) k→ψ k β-β∈Van m U₂ k)
   {k:ℕ} {a:SmoothForm m M k} (ha:a∈Van m (U₁∩U₂) k):
   ψ (k+1) (dR a)∈relB m G' (U₁∪U₂) (k+1):=by
 have hda:=K16 (h₁.inter h₂) ha
 refine Submodule.mem_sup.2 ⟨dR (ψ k a),Submodule.mem_map_of_mem
   (K4 hs₁ k (hψ₁ k a ha)),ψ (k+1) (dR a)-dR (ψ k a),?_,by abel⟩
 refine K7 ?_ ?_
 · exact Submodule.sub_mem _ (hψ₁ _ _ hda) (K16 h₁ (hψ₁ k a ha))
 · have h:ψ (k+1) (dR a)-dR (ψ k a)=(ψ (k+1) (dR a)-dR a)-dR (ψ k a-a):=by
     rw [map_sub]; abel
   rw [h]
   exact Submodule.sub_mem _ (hψ₂ _ _ hda) (K16 h₂ (hψ₂ k a ha))
theorem K151 (h₁:IsOpen U₁) (h₂:IsOpen U₂) (hs₁:G'⊆U₁)
   (hac₁:∀ k,relZ m G' U₁ k≤ relB m G' U₁ k) (hac₂:∀ k,relZ m G' U₂ k≤ relB m G' U₂ k)
   (hψ₁:∀ k (β:SmoothForm m M k),β∈Van m (U₁∩U₂) k→ψ k β∈Van m U₁ k)
   (hψ₂:∀ k (β:SmoothForm m M k),β∈Van m (U₁∩U₂) k→ψ k β-β∈Van m U₂ k)
   (k:ℕ):Nonempty (RelH m G' (U₁∩U₂) k ≃ₗ[ℝ] RelH m G' (U₁∪U₂) (k+1)):=by
 have hcl:∀ a∈relZ m G' (U₁∩U₂) k,ψ (k+1) (dR a)∈relZ m G' (U₁∪U₂) (k+1):=by
   intro a ha
   have h3:=hψ₁ _ _ ha.2
   refine ⟨K4 hs₁ _ h3,K7 (K16 h₁ h3) ?_⟩
   have h4:=K16 h₂ (hψ₂ _ _ ha.2)
   rwa [map_sub,dR_dR,sub_zero] at h4
 let Φ0:relZ m G' (U₁∩U₂) k →ₗ[ℝ] relZ m G' (U₁∪U₂) (k+1):=
   LinearMap.codRestrict _ ((ψ (k+1)).comp (dR.comp (relZ m G' (U₁∩U₂) k).subtype))
     (fun a=>hcl a a.2)
 let Φ:relZ m G' (U₁∩U₂) k →ₗ[ℝ] RelH m G' (U₁∪U₂) (k+1):=
   (Submodule.mkQ ((relB m G' (U₁∪U₂) (k+1)).comap
     (relZ m G' (U₁∪U₂) (k+1)).subtype)).comp Φ0
 have hΦ:∀ a:relZ m G' (U₁∩U₂) k,Φ a=0 ↔
     ψ (k+1) (dR (a:SmoothForm m M k))∈relB m G' (U₁∪U₂) (k+1):=fun a=>
   Submodule.Quotient.mk_eq_zero _
 have hker:LinearMap.ker Φ=(relB m G' (U₁∩U₂) k).comap (relZ m G' (U₁∩U₂) k).subtype:=by
   ext a
   rw [LinearMap.mem_ker,hΦ]
   change _↔(a:SmoothForm m M k)∈relB m G' (U₁∩U₂) k
   obtain ⟨a,ha⟩:=a
   change ψ (k+1) (dR a)∈_↔a∈_
   constructor
   · intro h
     obtain ⟨_,⟨v,hv,rfl⟩,w,hw,hvw⟩:=Submodule.mem_sup.1 h
     have hw₁:=K4 Set.subset_union_left _ hw
     have hw₂:=K4 Set.subset_union_right _ hw
     have hv1:v∈relZ m G' U₁ k:=by
       refine ⟨hv,?_⟩
       change dR v∈Van m U₁ (k+1)
       rw [eq_sub_of_add_eq hvw]
       exact Submodule.sub_mem _ (hψ₁ _ _ ha.2) hw₁
     have hv2:a-v∈relZ m G' U₂ k:=by
       refine ⟨Submodule.sub_mem _ ha.1 hv,?_⟩
       change dR (a-v)∈Van m U₂ (k+1)
       have h5:dR (a-v)=w-(ψ (k+1) (dR a)-dR a):=by
         rw [map_sub,←hvw]; abel
       rw [h5]
       exact Submodule.sub_mem _ hw₂ (hψ₂ _ _ ha.2)
     have h6:=Submodule.add_mem _ (K39 Set.inter_subset_left k (hac₁ k hv1))
       (K39 Set.inter_subset_right k (hac₂ k hv2))
     rwa [add_sub_cancel] at h6
   · intro h
     cases k with
     | zero=>exact K58 ψ h₁ h₂ hs₁ hψ₁ hψ₂ h
     | succ k=>
       obtain ⟨_,⟨c,hc,rfl⟩,a',ha',rfl⟩:=Submodule.mem_sup.1 h
       rw [map_add,dR_dR,zero_add]
       exact K58 ψ h₁ h₂ hs₁ hψ₁ hψ₂ ha'
 have hsurj:Function.Surjective Φ:=by
   intro q
   obtain ⟨⟨b,hb⟩,rfl⟩:=Submodule.mkQ_surjective _ q
   have hb1:b∈relZ m G' U₁ (k+1):=⟨hb.1,K4 Set.subset_union_left _ hb.2⟩
   have hb2:b∈relZ m G' U₂ (k+1):=⟨hb.1,K4 Set.subset_union_right _ hb.2⟩
   obtain ⟨_,⟨v₁,hv₁,rfl⟩,w₁,hw₁,e₁⟩:=Submodule.mem_sup.1 (hac₁ _ hb1)
   obtain ⟨_,⟨v₂,hv₂,rfl⟩,w₂,hw₂,e₂⟩:=Submodule.mem_sup.1 (hac₂ _ hb2)
   have hda:dR (v₂-v₁)=w₁-w₂:=by
     rw [map_sub,eq_sub_of_add_eq e₁,eq_sub_of_add_eq e₂]; abel
   have hda':dR (v₂-v₁)∈Van m (U₁∩U₂) (k+1):=by
     rw [hda]
     exact Submodule.sub_mem _ (K4 Set.inter_subset_left _ hw₁)
       (K4 Set.inter_subset_right _ hw₂)
   refine ⟨⟨v₂-v₁,Submodule.sub_mem _ hv₂ hv₁,hda'⟩,?_⟩
   refine (Submodule.Quotient.eq _).2 ?_
   change ψ (k+1) (dR (v₂-v₁))-b∈relB m G' (U₁∪U₂) (k+1)
   refine Submodule.mem_sup.2 ⟨dR (-v₁),Submodule.mem_map_of_mem (Submodule.neg_mem _ hv₁),
     ψ (k+1) (dR (v₂-v₁))-w₁,K7 ?_ ?_,?_⟩
   · exact Submodule.sub_mem _ (hψ₁ _ _ hda') hw₁
   · have h7:ψ (k+1) (dR (v₂-v₁))-w₁=
         (ψ (k+1) (dR (v₂-v₁))-dR (v₂-v₁))-w₂:=by
       rw [sub_sub,hda]; abel_nf
     rw [h7]
     exact Submodule.sub_mem _ (hψ₂ _ _ hda') hw₂
   · rw [map_neg,←e₁]; abel
 exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)⟩
theorem K164 (G' G:Set M) {k:ℕ} (hk:m<k):Subsingleton (RelH m G' G k):=by
 have h:∀ α:SmoothForm m M k,α=0:=fun α=>
   J5 fun x=>J9 hk _
 refine K17 ?_
 intro α _
 rw [h α]
 exact Submodule.zero_mem _
theorem b3_mv (h₁:IsOpen U₁) (h₂:IsOpen U₂) (hs₁:G'⊆U₁)
   (hac₁:∀ k,relZ m G' U₁ k≤ relB m G' U₁ k) (hac₂:∀ k,relZ m G' U₂ k≤ relB m G' U₂ k)
   (hψ₁:∀ k (β:SmoothForm m M k),β∈Van m (U₁∩U₂) k→ψ k β∈Van m U₁ k)
   (hψ₂:∀ k (β:SmoothForm m M k),β∈Van m (U₁∩U₂) k→ψ k β-β∈Van m U₂ k)
   {c:ℤ} (h:RelFin m G' (U₁∩U₂) c):RelFin m G' (U₁∪U₂) (-c):=by
 have e:=fun k=>K151 ψ h₁ h₂ hs₁ hac₁ hac₂ hψ₁ hψ₂ k
 have h0:Subsingleton (RelH m G' (U₁∪U₂) 0):=by
   refine K17 ?_
   intro a ha
   exact K7 (hac₁ 0 ⟨ha.1,K4 Set.subset_union_left _ ha.2⟩)
     (hac₂ 0 ⟨ha.1,K4 Set.subset_union_right _ ha.2⟩)
 refine ⟨fun k=>?_,?_⟩
 · cases k with
   | zero=>exact K33 _
   | succ k=>
     obtain ⟨e⟩:=e k
     have:=h.1 k
     exact Module.Finite.equiv e
 · have hm:Module.finrank ℝ (RelH m G' (U₁∩U₂) m)=0:=by
     obtain ⟨e⟩:=e m
     have:=K164 (m:=m) G' (U₁∪U₂) (Nat.lt_succ_self m)
     rw [e.finrank_eq,Module.finrank_zero_of_subsingleton]
   have h2:=h.2
   rw [Finset.sum_range_succ,hm] at h2
   rw [Finset.sum_range_succ',Module.finrank_zero_of_subsingleton,←h2]
   simp only [Nat.cast_zero,mul_zero,add_zero]
   rw [←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun k _=>?_
   obtain ⟨e⟩:=e k
   rw [e.finrank_eq,pow_succ]
   ring
end b3_abs
end KD
namespace KD
section b3_geo
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
omit [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K56 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {y y':Fin m→ℝ}
   (h:chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target)
   (h':chartAt (Fin m→ℝ) p p+L y'∈(chartAt (Fin m→ℝ) p).target)
   (e:lin p L y=lin p L y'):y=y':=
 L.injective (add_left_cancel ((chartAt (Fin m→ℝ) p).symm.injOn h h' e))
omit [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K47 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {S:Set (Fin m→ℝ)} (hS:IsOpen S)
   (h:∀ y∈S,chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target):
   IsOpen (lin p L '' S):=by
 have h1:IsOpen ((fun y=>chartAt (Fin m→ℝ) p p+L y) '' S):=
   (L.toHomeomorph.trans (Homeomorph.addLeft (chartAt (Fin m→ℝ) p p))).isOpenMap S hS
 have h2:=(chartAt (Fin m→ℝ) p).isOpen_image_symm_of_subset_target h1
   (by rintro _ ⟨y,hy,rfl⟩; exact h y hy)
 rwa [Set.image_image] at h2
theorem K9 (I:Finset (Fin m)) (r:ℝ) (a:Fin m→ℝ):
   IsOpen {y:Fin m→ℝ | (∀ i∈I,|y i|< r)∧∀ i∉I,|y i|<a i}:=by
 have h:{y:Fin m→ℝ | (∀ i∈I,|y i|< r)∧∀ i∉I,|y i|<a i}=
     ⋂ i,{y:Fin m→ℝ | |y i|< if i∈I then r else a i}:=by
   ext y
   simp only [Set.mem_setOf_eq,Set.mem_iInter]
   constructor
   · intro h i
     split_ifs with hi
     · exact h.1 i hi
     · exact h.2 i hi
   · intro h
     refine ⟨fun i hi=>?_,fun i hi=>?_⟩
     · have:=h i; rwa [if_pos hi] at this
     · have:=h i; rwa [if_neg hi] at this
 rw [h]
 exact isOpen_iInter_of_finite fun i=>isOpen_lt (by fun_prop) continuous_const
theorem K12 (I:Finset (Fin m)) (r:ℝ) (a:Fin m→ℝ):
   IsCompact {y:Fin m→ℝ | (∀ i∈I,|y i|≤ r)∧∀ i∉I,|y i|≤a i}:=by
 have h:{y:Fin m→ℝ | (∀ i∈I,|y i|≤ r)∧∀ i∉I,|y i|≤a i}=
     Set.pi Set.univ fun i=>Set.Icc (-(if i∈I then r else a i)) (if i∈I then r else a i):=by
   ext y
   simp only [Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_imp_iff,Set.mem_Icc,←abs_le]
   constructor
   · intro h i
     split_ifs with hi
     · exact h.1 i hi
     · exact h.2 i hi
   · intro h
     refine ⟨fun i hi=>?_,fun i hi=>?_⟩
     · have:=h i; rwa [if_pos hi] at this
     · have:=h i; rwa [if_neg hi] at this
 rw [h]
 exact isCompact_univ_pi fun i=>isCompact_Icc
theorem b3_acyclic (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {O K:Set (Fin m→ℝ)}
   (hO:IsOpen O) (hK:IsCompact K) (hKO:K⊆O)
   (A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (b:Fin m→ℝ) {G' G:Set M} (hG':IsOpen G')
   (hG:IsOpen G) (hsub:G'⊆G) (hdiff:∀ x∈G,x∉G'→∃ y∈K,x=lin p L y)
   (hflow:∀ y∈O,∀ s∈Set.Icc (0:ℝ) 1,
     chartAt (Fin m→ℝ) p p+L (y+s•(A y+b))∈(chartAt (Fin m→ℝ) p).target)
   (hsG:∀ y∈O,lin p L y∈G→∀ s∈Set.Icc (0:ℝ) 1,lin p L (y+s•(A y+b))∈G)
   (hsG':∀ y∈O,lin p L y∈G'→∀ s∈Set.Icc (0:ℝ) 1,lin p L (y+s•(A y+b))∈G')
   (hend:∀ y∈O,lin p L y∈G→lin p L (y+(A y+b))∈G') (k:ℕ):
   relZ m G' G k≤ relB m G' G k:=by
 have hφ:Continuous fun y=>chartAt (Fin m→ℝ) p p+L y:=by fun_prop
 have hψ:Continuous fun z=>L.symm (z-chartAt (Fin m→ℝ) p p):=by fun_prop
 have hz:∀ z,chartAt (Fin m→ℝ) p p+L (L.symm (z-chartAt (Fin m→ℝ) p p))=z:=by
   intro z; simp
 have hy:∀ y,L.symm (chartAt (Fin m→ℝ) p p+L y-chartAt (Fin m→ℝ) p p)=y:=by
   intro y; simp
 have hlin:∀ z,lin p L (L.symm (z-chartAt (Fin m→ℝ) p p))=
     (chartAt (Fin m→ℝ) p).symm z:=fun z=>by rw [lin,hz]
 let A':(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=
   (L:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)).comp (A.comp (L.symm:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)))
 have key:∀ z (s:ℝ),z+s•(A' z+(L b-A' (chartAt (Fin m→ℝ) p p)))=
     chartAt (Fin m→ℝ) p p+L (L.symm (z-chartAt (Fin m→ℝ) p p)+
       s•(A (L.symm (z-chartAt (Fin m→ℝ) p p))+b)):=by
   intro z s
   have h1:A' z=L (A (L.symm z)):=rfl
   have h2:A' (chartAt (Fin m→ℝ) p p)=L (A (L.symm (chartAt (Fin m→ℝ) p p))):=rfl
   rw [h1,h2]
   simp only [map_add,map_smul,map_sub,ContinuousLinearEquiv.apply_symm_apply]
   module
 have key1:∀ z,z+(A' z+(L b-A' (chartAt (Fin m→ℝ) p p)))=
     chartAt (Fin m→ℝ) p p+L (L.symm (z-chartAt (Fin m→ℝ) p p)+
       (A (L.symm (z-chartAt (Fin m→ℝ) p p))+b)):=by
   intro z
   have:=key z 1
   rwa [one_smul,one_smul] at this
 refine b2_acyclic p (O:=(fun z=>L.symm (z-chartAt (Fin m→ℝ) p p)) ⁻¹' O)
   (K:=(fun y=>chartAt (Fin m→ℝ) p p+L y) '' K) (hO.preimage hψ) (hK.image hφ) ?_ A'
   (L b-A' (chartAt (Fin m→ℝ) p p)) hG' hG hsub ?_ ?_ ?_ ?_ ?_ k
 · rintro _ ⟨y,h,rfl⟩
   change L.symm (chartAt (Fin m→ℝ) p p+L y-chartAt (Fin m→ℝ) p p)∈O
   rw [hy]
   exact hKO h
 · intro x hx hx'
   obtain ⟨y,hyK,rfl⟩:=hdiff x hx hx'
   have h1:=hflow y (hKO hyK) 0 ⟨le_rfl,zero_le_one⟩
   rw [zero_smul,add_zero] at h1
   exact ⟨(chartAt (Fin m→ℝ) p).map_target h1,y,hyK,
     ((chartAt (Fin m→ℝ) p).right_inv h1).symm⟩
 · intro z h s hs
   rw [key]
   exact hflow _ h s hs
 · intro z h h1 s hs
   rw [key]
   exact hsG _ h (by rw [hlin]; exact h1) s hs
 · intro z h h1 s hs
   rw [key]
   exact hsG' _ h (by rw [hlin]; exact h1) s hs
 · intro z h h1
   rw [key1]
   exact hend _ h (by rw [hlin]; exact h1)
theorem K84 (p:M) {S:Set (Fin m→ℝ)} (hS:IsCompact S)
   (hSt:S⊆(chartAt (Fin m→ℝ) p).target) {g:(Fin m→ℝ)→ℝ} (hg:ContDiff ℝ ∞ g)
   (h0:∀ z,z∉S→ g z=0):
   ∃ (φ:M→ℝ) (ψ:∀ k,SmoothForm m M k →ₗ[ℝ] SmoothForm m M k),
     (∀ k (β:SmoothForm m M k) x,(ψ k β).toFun x=φ x•β.toFun x)∧
     ∀ z∈(chartAt (Fin m→ℝ) p).target,φ ((chartAt (Fin m→ℝ) p).symm z)=g z:=by
 classical
 let φ:M→ℝ:=fun x=>
   if x∈(chartAt (Fin m→ℝ) p).source then g (chartAt (Fin m→ℝ) p x) else 0
 have h1:∀ k (β:SmoothForm m M k),(fun x=>φ x•β.toFun x)=
     K31 p (fun z=>g z•localScalarForm p β.toFun z):=by
   intro k β
   funext x
   change ((φ x•(β.toFun x:W m ℝ k):W m ℝ k))=K28 p _ x
   by_cases hx:x∈(chartAt (Fin m→ℝ) p).source
   · have h3:φ x=g (chartAt (Fin m→ℝ) p x):=if_pos hx
     rw [K32 p _ hx,h3,K131 p β.toFun hx]
     rfl
   · have h3:φ x=0:=if_neg hx
     rw [K61 p _ hx,h3,zero_smul]
     rfl
 have h2:∀ k (β:SmoothForm m M k) x₀,ContDiffAt ℝ ∞
     (localScalarForm x₀ (fun x=>φ x•β.toFun x)) (chartAt (Fin m→ℝ) x₀ x₀):=by
   intro k β x₀
   rw [h1]
   exact K41 p hS hSt
     (fun z hz=>(hg.contDiffAt.smul (J60 β p hz)).contDiffWithinAt)
     (fun z hz=>by
       change g z•localScalarForm p β.toFun z=0
       rw [h0 z hz,zero_smul]) x₀
 let ψ:∀ k,SmoothForm m M k →ₗ[ℝ] SmoothForm m M k:=fun k=>
   { toFun:=fun β=>⟨fun x=>φ x•β.toFun x,h2 k β⟩
     map_add':=fun α β=>J5 fun x=>smul_add (φ x) (α.toFun x) (β.toFun x)
     map_smul':=fun c α=>J5 fun x=>smul_comm (φ x) c (α.toFun x) }
 refine ⟨φ,ψ,fun k β x=>rfl,fun z hz=>?_⟩
 simp only [φ]
 rw [if_pos ((chartAt (Fin m→ℝ) p).map_target hz),(chartAt (Fin m→ℝ) p).right_inv hz]
end b3_geo
end KD
namespace KD
section b3_cube
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K93 {k:ℕ} (w:W m ℝ (k+1)):
   w.compContinuousLinearMap (ContinuousLinearMap.id ℝ (Fin m→ℝ)+
     -ContinuousLinearMap.id ℝ (Fin m→ℝ))=0:=by
 rw [add_neg_cancel]
 ext v
 exact w.map_coord_zero 0 rfl
theorem K22 (i:Fin m) (σ c:ℝ):IsOpen {y:Fin m→ℝ | σ*y i<c}:=
 isOpen_lt (continuous_const.mul (continuous_apply i)) continuous_const
theorem K71 (i:Fin m) (σ c:ℝ):IsClosed {y:Fin m→ℝ | σ*y i≤ c}:=
 isClosed_le (continuous_const.mul (continuous_apply i)) continuous_const
theorem K57 (I:Finset (Fin m)) {i:Fin m} (hi:i∈I) {r:ℝ} {a y:Fin m→ℝ} {t:ℝ}
   (hy:(∀ j∈I,|y j|< r)∧∀ j∉I,|y j|<a j) (ht:|t|< r):
   (∀ j∈I,|Function.update y i t j|< r)∧∀ j∉I,|Function.update y i t j|<a j:=by
 refine ⟨fun j hj=>?_,fun j hj=>?_⟩
 · by_cases h:j=i
   · subst h; rwa [Function.update_self]
   · rw [Function.update_of_ne h]; exact hy.1 j hj
 · have h:j≠i:=fun h=>hj (h ▸ hi)
   rw [Function.update_of_ne h]; exact hy.2 j hj
theorem K154 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {r₀ r₁:ℝ} (hr₀:0< r₀)
   (hr:r₀< r₁) {G':Set M} (hG':IsOpen G') {I:Finset (Fin m)} {i:Fin m} (hi:i∈I)
   {a:Fin m→ℝ} (ha:∀ j,0<a j) {δ:ℝ} (hδ:0<δ) (hδ':2*δ< r₀)
   (h:∀ y:Fin m→ℝ,((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<2*a j)→
     chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target∧
       (lin p L y∈G'↔∃ j∈I,r₀ < |y j|)) {σ:ℝ} (hσ:σ=1∨σ = -1) (k:ℕ):
   relZ m G' (G'∪lin p L '' {y | ((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<a j)∧σ*y i<δ}) k
     ≤ relB m G' (G'∪lin p L ''
       {y | ((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<a j)∧σ*y i<δ}) k:=by
 obtain ⟨e,he1,he2,he3⟩:∃ e:ℝ,|e|< r₁∧r₀ < |e|∧σ*e < -r₀:=by
   refine ⟨-σ*((r₀+r₁)/2),?_⟩
   have h1:|(r₀+r₁)/2|=(r₀+r₁)/2:=abs_of_pos (by linarith)
   rcases hσ with rfl | rfl
   · refine ⟨?_,?_,?_⟩
     · rw [neg_one_mul,abs_neg,h1]; linarith
     · rw [neg_one_mul,abs_neg,h1]; linarith
     · linarith
   · refine ⟨?_,?_,?_⟩
     · rw [neg_neg,one_mul,h1]; linarith
     · rw [neg_neg,one_mul,h1]; linarith
     · linarith
 have hσa:∀ t,|σ*t|=|t|:=fun t=>by
   rcases hσ with rfl | rfl
   · rw [one_mul]
   · rw [neg_one_mul,abs_neg]
 have hbig:∀ y:Fin m→ℝ,((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<a j)→
     ((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<2*a j):=fun y hy=>
   ⟨hy.1,fun j hj=>by linarith [hy.2 j hj,ha j]⟩
 let A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=
   ContinuousLinearMap.pi fun j=>if j=i then -(ContinuousLinearMap.proj i) else 0
 let b:Fin m→ℝ:=fun j=>if j=i then e else 0
 have hpath:∀ (y:Fin m→ℝ) (s:ℝ),
     y+s•(A y+b)=Function.update y i ((1-s)*y i+s*e):=by
   intro y s
   funext j
   by_cases hj:j=i
   · subst hj
     simp [A,b]
     ring
   · simp [A,b,hj]
 have hpath1:∀ (y:Fin m→ℝ),y+(A y+b)=Function.update y i e:=by
   intro y
   have:=hpath y 1
   simpa using this
 have hcv:∀ (y:Fin m→ℝ) (s:ℝ),s∈Set.Icc (0:ℝ) 1→|y i|< r₁→
     |(1-s)*y i+s*e|< r₁:=by
   intro y s hs hy
   rw [abs_lt] at hy he1 ⊢
   exact convex_Ioo (-r₁) r₁ hy he1 (sub_nonneg.2 hs.2) hs.1 (by ring)
 have hcv2:∀ (y:Fin m→ℝ) (s c:ℝ),s∈Set.Icc (0:ℝ) 1→σ*y i<c → -r₀≤ c→
     σ*((1-s)*y i+s*e)<c:=by
   intro y s c hs hy hc
   have h1:=convex_Iio (𝕜:=ℝ) c (x:=σ*y i) hy (y:=σ*e) (lt_of_lt_of_le he3 hc)
     (sub_nonneg.2 hs.2) hs.1 (by ring)
   have h2:σ*((1-s)*y i+s*e)=(1-s)•(σ*y i)+s•(σ*e):=by
     simp only [smul_eq_mul]; ring
   rw [h2]
   exact h1
 have hTopen:IsOpen {y:Fin m→ℝ | ((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<a j)∧
     σ*y i<δ}:=
   (K9 I r₁ a).inter (K22 i σ δ)
 have hO:IsOpen {y:Fin m→ℝ | ((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<2*a j)∧
     σ*y i<2*δ}:=
   (K9 I r₁ fun j=>2*a j).inter (K22 i σ (2*δ))
 have hK:IsCompact {y:Fin m→ℝ | ((∀ j∈I,|y j|≤ r₀)∧∀ j∉I,|y j|≤a j)∧
     σ*y i≤δ}:=
   (K12 I r₀ a).inter_right (K71 i σ δ)
 have hstay:∀ y∈{y:Fin m→ℝ | ((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<2*a j)∧
     σ*y i<2*δ},lin p L y∈G'→∀ s∈Set.Icc (0:ℝ) 1,
     lin p L (y+s•(A y+b))∈G':=by
   intro y hy hyG s hs
   rw [hpath]
   obtain ⟨j,hj,hj'⟩:=(h y hy.1).2.1 hyG
   refine (h _ (K57 I hi hy.1 (hcv y s hs (hy.1.1 i hi)))).2.2 ?_
   by_cases hji:j=i
   · subst hji
     refine ⟨j,hj,?_⟩
     rw [Function.update_self,←hσa]
     rw [←hσa] at hj'
     have h1:σ*y j < -r₀:=by
       rcases lt_abs.1 hj' with h2 | h2
       · linarith [hy.2]
       · linarith
     have h2:=hcv2 y s (-r₀) hs h1 le_rfl
     exact lt_abs.2 (Or.inr (by linarith))
   · refine ⟨j,hj,?_⟩
     rwa [Function.update_of_ne hji]
 refine b3_acyclic p L hO hK ?_ A b hG'
   (hG'.union (K47 p L hTopen fun y hy=>(h y (hbig y hy.1)).1)) Set.subset_union_left
   ?_ ?_ ?_ hstay ?_ k
 · rintro y ⟨⟨h1,h2⟩,h3⟩
   exact ⟨⟨fun j hj=>lt_of_le_of_lt (h1 j hj) hr,fun j hj=>by linarith [h2 j hj,ha j]⟩,
     by linarith⟩
 · rintro x (hx | ⟨y,hy,rfl⟩) hx'
   · exact absurd hx hx'
   · refine ⟨y,⟨⟨fun j hj=>?_,fun j hj=>(hy.1.2 j hj).le⟩,hy.2.le⟩,rfl⟩
     by_contra h1
     exact hx' ((h y (hbig y hy.1)).2.2 ⟨j,hj,not_le.1 h1⟩)
 · intro y hy s hs
   rw [hpath]
   exact (h _ (K57 I hi hy.1 (hcv y s hs (hy.1.1 i hi)))).1
 · rintro y hy (hyG | ⟨y',hy',hyy⟩) s hs
   · exact Or.inl (hstay y hy hyG s hs)
   · have h1:y'=y:=K56 p L (h y' (hbig y' hy'.1)).1 (h y hy.1).1 hyy
     subst h1
     refine Or.inr ⟨_,?_,rfl⟩
     rw [hpath]
     refine ⟨K57 I hi hy'.1 (hcv y' s hs (hy.1.1 i hi)),?_⟩
     rw [Function.update_self]
     exact hcv2 y' s δ hs hy'.2 (by linarith)
 · intro y hy _
   rw [hpath1]
   refine (h _ (K57 I hi hy.1 he1)).2.2 ⟨i,hi,?_⟩
   rwa [Function.update_self]
end b3_cube
end KD
namespace KD
section b3_base
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
omit [T2Space M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K19 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (y:Fin m→ℝ) (s:ℝ):
   chartAt (Fin m→ℝ) p p+L y+s•((-ContinuousLinearMap.id ℝ (Fin m→ℝ))
     (chartAt (Fin m→ℝ) p p+L y)+chartAt (Fin m→ℝ) p p)=
     chartAt (Fin m→ℝ) p p+L ((1-s)•y):=by
 rw [map_smul]
 simp only [_root_.neg_apply,ContinuousLinearMap.id_apply]
 module
theorem b3_base (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {G':Set M} (hG':IsOpen G')
   {a:Fin m→ℝ} (ha:∀ j,0<a j)
   (h:∀ y:Fin m→ℝ,(∀ j,|y j|<2*a j)→
     chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target∧lin p L y∉G'):
   RelFin m G' (G'∪lin p L '' {y | ∀ j,|y j|<a j}) 1:=by
 have hbig:∀ y:Fin m→ℝ,(∀ j,|y j|<a j)→∀ j,|y j|<2*a j:=
   fun y hy j=>by linarith [hy j,ha j]
 have hsc:∀ (y r:Fin m→ℝ) (s:ℝ),s∈Set.Icc (0:ℝ) 1→(∀ j,|y j|< r j)→
     ∀ j,|((1-s)•y) j|< r j:=by
   intro y r s hs hy j
   rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sub_nonneg.2 hs.2)]
   exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])) (hy j)
 have hT0:∀ r:Fin m→ℝ,IsOpen {y:Fin m→ℝ | ∀ j,|y j|< r j}:=fun r=>by
   have:=K9 (∅:Finset (Fin m)) 0 r
   simpa using this
 have hK0:IsCompact {y:Fin m→ℝ | ∀ j,|y j|≤a j}:=by
   have:=K12 (∅:Finset (Fin m)) 0 a
   simpa using this
 set c:=chartAt (Fin m→ℝ) p p with hc
 set T:Set M:=lin p L '' {y | ∀ j,|y j|<a j} with hT
 have hTo:IsOpen T:=K47 p L (hT0 a) fun y hy=>(h y (hbig y hy)).1
 have hφ:Continuous fun y=>c+L y:=by fun_prop
 have hψ:Continuous fun z=>L.symm (z-c):=by fun_prop
 have hz:∀ z,c+L (L.symm (z-c))=z:=fun z=>by simp
 have hy:∀ y,L.symm (c+L y-c)=y:=fun y=>by simp
 have hO:IsOpen ((fun z=>L.symm (z-c)) ⁻¹' {y:Fin m→ℝ | ∀ j,|y j|<2*a j}):=
   (hT0 fun j=>2*a j).preimage hψ
 have hK:IsCompact ((fun y=>c+L y) '' {y:Fin m→ℝ | ∀ j,|y j|≤a j}):=hK0.image hφ
 have hKO:(fun y=>c+L y) '' {y:Fin m→ℝ | ∀ j,|y j|≤a j} ⊆
     (fun z=>L.symm (z-c)) ⁻¹' {y:Fin m→ℝ | ∀ j,|y j|<2*a j}:=by
   rintro _ ⟨y,h1,rfl⟩
   change ∀ j,|L.symm (c+L y-c) j|<2*a j
   rw [hy]
   exact fun j=>by linarith [h1 j,ha j]
 have h0t:c∈(chartAt (Fin m→ℝ) p).target:=mem_chart_target _ p
 have hpos:∀ k,relZ m G' (G'∪T) (k+1)≤ relB m G' (G'∪T) (k+1):=by
   intro k α hα
   have hf1:∀ z∈(fun z=>L.symm (z-c)) ⁻¹' {y:Fin m→ℝ | ∀ j,|y j|<2*a j},
       ∀ s∈Set.Icc (0:ℝ) 1,z+s•((-ContinuousLinearMap.id ℝ (Fin m→ℝ)) z+c)∈
         (chartAt (Fin m→ℝ) p).target:=by
     intro z hzO s hs
     have h1:=K19 p L (L.symm (z-c)) s
     rw [←hc,hz] at h1
     rw [h1]
     exact (h _ (hsc _ _ s hs hzO)).1
   have hf2:∀ z∈(fun z=>L.symm (z-c)) ⁻¹' {y:Fin m→ℝ | ∀ j,|y j|<2*a j},
       (chartAt (Fin m→ℝ) p).symm z∈G'∪T→∀ s∈Set.Icc (0:ℝ) 1,
         (chartAt (Fin m→ℝ) p).symm
           (z+s•((-ContinuousLinearMap.id ℝ (Fin m→ℝ)) z+c))∈G'∪T:=by
     intro z hzO hzG s hs
     have h1:=K19 p L (L.symm (z-c)) s
     rw [←hc,hz] at h1
     rw [h1]
     have h2:(chartAt (Fin m→ℝ) p).symm z=lin p L (L.symm (z-c)):=by rw [lin,←hc,hz]
     rcases hzG with hzG | ⟨y,hyT,hyz⟩
     · exact absurd (h2 ▸ hzG) (h _ hzO).2
     · have h3:y=L.symm (z-c):=
         K56 p L (h y (hbig y hyT)).1 (h _ hzO).1 (hyz.trans h2)
       exact Or.inr ⟨_,hsc _ _ s hs (h3 ▸ hyT),rfl⟩
   have hf3:∀ z∈(fun z=>L.symm (z-c)) ⁻¹' {y:Fin m→ℝ | ∀ j,|y j|<2*a j},
       (chartAt (Fin m→ℝ) p).symm z∈G'→∀ s∈Set.Icc (0:ℝ) 1,
         (chartAt (Fin m→ℝ) p).symm
           (z+s•((-ContinuousLinearMap.id ℝ (Fin m→ℝ)) z+c))∈G':=by
     intro z hzO hzG s hs
     have h2:(chartAt (Fin m→ℝ) p).symm z=lin p L (L.symm (z-c)):=by rw [lin,←hc,hz]
     exact absurd (h2 ▸ hzG) (h _ hzO).2
   obtain ⟨γ,hγ1,hγ2⟩:=K111 p hO hK hKO (-ContinuousLinearMap.id ℝ (Fin m→ℝ)) c
     hf1 hf2 hf3 hα
   refine Submodule.mem_sup.2 ⟨dR (-γ),Submodule.mem_map_of_mem (Submodule.neg_mem _ hγ1),
     α+dR γ,K7 ?_ ?_,?_⟩
   · exact Submodule.add_mem _ hα.1 (K16 hG' hγ1)
   · rintro x ⟨y,hyT,rfl⟩
     have h1:=hγ2 (c+L y) ⟨y,fun j=>(hyT j).le,rfl⟩ (Or.inr ⟨y,hyT,rfl⟩)
     rw [K93] at h1
     exact (K2 p _ (h y (hbig y hyT)).1).1 h1
   · rw [map_neg]
     abel
 have hsub:∀ k,Subsingleton (RelH m G' (G'∪T) (k+1)):=fun k=>
   K17 (hpos k)
 let ev:relZ m G' (G'∪T) 0 →ₗ[ℝ] ℝ:=
   { toFun:=fun α=>localScalarForm p (α:SmoothForm m M 0).toFun c 0
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
 have hker:LinearMap.ker ev=
     (relB m G' (G'∪T) 0).comap (relZ m G' (G'∪T) 0).subtype:=by
   ext α
   rw [LinearMap.mem_ker]
   change localScalarForm p (α:SmoothForm m M 0).toFun c 0=0 ↔
     (α:SmoothForm m M 0)∈Van m (G'∪T) 0
   constructor
   · intro h1
     have h2:localScalarForm p (α:SmoothForm m M 0).toFun c=0:=by
       ext v
       rw [Subsingleton.elim v 0,h1]
       rfl
     refine K7 α.2.1 ?_
     rintro x ⟨y,hyT,rfl⟩
     refine (K2 p _ (h y (hbig y hyT)).1).1 ?_
     have h3:=K45 (G':=G') (G:=G'∪T) p (-ContinuousLinearMap.id ℝ (Fin m→ℝ)) c
       (z:=c+L y) (fun s hs=>by
         have h1:=K19 p L y s
         rw [←hc] at h1
         rw [h1]; exact (h _ (hsc _ _ s hs (hbig y hyT))).1)
       (fun s hs=>by
         have h1:=K19 p L y s
         rw [←hc] at h1
         rw [h1]; exact Or.inr ⟨_,hsc _ _ s hs hyT,rfl⟩) α.2
     have h4:c+L y+((-ContinuousLinearMap.id ℝ (Fin m→ℝ)) (c+L y)+c)=c:=by
       have h1:=K19 p L y 1
       rw [←hc] at h1
       simpa using h1
     rw [h4,h2] at h3
     exact h3.symm
   · intro h1
     have h2:(chartAt (Fin m→ℝ) p).symm c∈G'∪T:=
       Or.inr ⟨0,fun j=>by simpa using ha j,by rw [lin,_root_.map_zero,add_zero]⟩
     rw [(K2 p _ h0t).2 (h1 _ h2)]
     rfl
 have hsurj:Function.Surjective ev:=by
   obtain ⟨S,hS,hKS,hSO⟩:=exists_compact_between hK hO hKO
   obtain ⟨f,hf1,hf0,-⟩:=exists_contMDiffMap_one_nhds_of_subset_interior
     (n:=(⊤:ℕ∞)) 𝓘(ℝ,Fin m→ℝ) hK.isClosed hKS
   have hfs:ContDiff ℝ ∞ (fun x=>f x):=f.contMDiff.contDiff
   let w:W m ℝ 0:=ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m→ℝ) (Fin 0) (1:ℝ)
   have hSt:S⊆(chartAt (Fin m→ℝ) p).target:=fun z hzS=>by
     have h1:c+L (L.symm (z-c))∈(chartAt (Fin m→ℝ) p).target:=(h _ (hSO hzS)).1
     rwa [hz] at h1
   obtain ⟨γ,hγ1,hγ2⟩:=K114 p (g:=fun z=>f z•w) hS hSt
     (hfs.smul contDiff_const).contDiffOn (fun z hz=>by rw [hf0 z hz,zero_smul])
   have hγG':γ∈Van m G' 0:=by
     intro x hx
     refine hγ2 x ?_
     rintro ⟨z,hzS,rfl⟩
     have h2:(chartAt (Fin m→ℝ) p).symm z=lin p L (L.symm (z-c)):=by rw [lin,←hc,hz]
     exact (h _ (hSO hzS)).2 (h2 ▸ hx)
   have hγc:dR γ∈Van m (G'∪T) 1:=by
     refine K7 (K16 hG' hγG') ?_
     rintro x ⟨y,hyT,rfl⟩
     have ht:=(h y (hbig y hyT)).1
     refine (K2 p _ ht).1 ?_
     have h1:localScalarForm p γ.toFun =ᶠ[nhds (c+L y)] fun _=>w:=by
       filter_upwards [eventually_nhdsSet_iff_forall.mp hf1 (c+L y)
         ⟨y,fun j=>(hyT j).le,rfl⟩,
         (chartAt (Fin m→ℝ) p).open_target.mem_nhds ht] with z hz1 hz2
       rw [hγ1 z hz2,hz1,one_smul]
     rw [J8 γ p ht,h1.extDeriv_eq]
     ext v
     simp [extDeriv,alternatizeUncurryFin_apply]
   intro r
   refine ⟨r•⟨γ,hγG',hγc⟩,?_⟩
   rw [map_smul]
   have h1:ev ⟨γ,hγG',hγc⟩=1:=by
     change localScalarForm p γ.toFun c 0=1
     have h2:f c=1:=(eventually_nhdsSet_iff_forall.mp hf1 c
       ⟨0,fun j=>by simpa using (ha j).le,by simp⟩).self_of_nhds
     rw [hγ1 c h0t,h2,one_smul]
     rfl
   rw [h1,smul_eq_mul,mul_one]
 have e0:RelH m G' (G'∪T) 0 ≃ₗ[ℝ] ℝ:=
   (Submodule.quotEquivOfEq _ _ hker.symm).trans (ev.quotKerEquivOfSurjective hsurj)
 refine ⟨fun k=>?_,?_⟩
 · cases k with
   | zero=>exact Module.Finite.equiv e0.symm
   | succ k=>have:=hsub k; exact K33 _
 · rw [Finset.sum_range_succ',e0.finrank_eq,Finset.sum_eq_zero fun k _=>?_]
   · simp
   · have:=hsub k
     rw [Module.finrank_zero_of_subsingleton]
     simp
end b3_base
end KD
namespace KD
section b3_core
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K156 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {r₀ r₁:ℝ} (hr:r₀< r₁)
   {G':Set M} {I:Finset (Fin m)} (i:Fin m)
   {a:Fin m→ℝ} (ha:∀ j,0<a j) {δ:ℝ} (hδ:0<δ)
   (h:∀ y:Fin m→ℝ,((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<2*a j)→
     chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target∧
       (lin p L y∈G'↔∃ j∈I,r₀ < |y j|)):
   ∃ (φ:M→ℝ) (ψ:∀ k,SmoothForm m M k →ₗ[ℝ] SmoothForm m M k),
     (∀ k (β:SmoothForm m M k) x,(ψ k β).toFun x=φ x•β.toFun x)∧
     ∀ y:Fin m→ℝ,((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<a j)→lin p L y∉G'→
       (y i ≤ -δ→φ (lin p L y)=0)∧(δ≤y i→φ (lin p L y)=1):=by
 have hφ:Continuous fun y=>chartAt (Fin m→ℝ) p p+L y:=by fun_prop
 have hψ:Continuous fun z=>L.symm (z-chartAt (Fin m→ℝ) p p):=by fun_prop
 have hz:∀ z,chartAt (Fin m→ℝ) p p+L (L.symm (z-chartAt (Fin m→ℝ) p p))=z:=
   fun z=>by simp
 have hy:∀ y,L.symm (chartAt (Fin m→ℝ) p p+L y-chartAt (Fin m→ℝ) p p)=y:=
   fun y=>by simp
 have hO:=(K9 I r₁ fun j=>2*a j).preimage hψ
 have hK:=(K12 I r₀ a).image hφ
 obtain ⟨S,hS,hKS,hSO⟩:=exists_compact_between hK hO (by
   rintro _ ⟨y,h1,rfl⟩
   rw [Set.mem_preimage,hy]
   exact ⟨fun j hj=>lt_of_le_of_lt (h1.1 j hj) hr,
     fun j hj=>by linarith [h1.2 j hj,ha j]⟩)
 obtain ⟨f,hf1,hf0,-⟩:=exists_contMDiffMap_one_nhds_of_subset_interior
   (n:=(⊤:ℕ∞)) 𝓘(ℝ,Fin m→ℝ) hK.isClosed hKS
 have hfs:ContDiff ℝ ∞ (fun x=>f x):=f.contMDiff.contDiff
 have hSt:S⊆(chartAt (Fin m→ℝ) p).target:=fun z hzS=>by
   have:=(h _ (hSO hzS)).1
   rwa [hz] at this
 have hcoord:ContDiff ℝ ∞ fun z:Fin m→ℝ=>L.symm (z-chartAt (Fin m→ℝ) p p) i:=
   (contDiff_apply ℝ ℝ i).comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))
 have hθ:ContDiff ℝ ∞ fun z:Fin m→ℝ=>Real.smoothTransition
     ((L.symm (z-chartAt (Fin m→ℝ) p p) i+δ)/(2*δ)):=
   Real.smoothTransition.contDiff.comp ((hcoord.add contDiff_const).div_const _)
 obtain ⟨φ,ψ,h1,h2⟩:=K84 p hS hSt (hθ.mul hfs) (fun z hz0=>by
   change _*f z=0
   rw [hf0 z hz0,mul_zero])
 refine ⟨φ,ψ,h1,fun y hyb hyG=>?_⟩
 have hyb':((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<2*a j):=
   ⟨hyb.1,fun j hj=>by linarith [hyb.2 j hj,ha j]⟩
 have h3:=h2 _ (h y hyb').1
 change φ (lin p L y)=_*f _ at h3
 have h4:f (chartAt (Fin m→ℝ) p p+L y)=1:=
   (eventually_nhdsSet_iff_forall.mp hf1 _ ⟨y,⟨fun j hj=>by
     by_contra h5
     exact hyG ((h y hyb').2.2 ⟨j,hj,not_le.1 h5⟩),fun j hj=>(hyb.2 j hj).le⟩,
     rfl⟩).self_of_nhds
 rw [h4,mul_one] at h3
 refine ⟨fun h5=>?_,fun h5=>?_⟩
 · rw [h3]
   refine Real.smoothTransition.zero_of_nonpos ?_
   rw [hy]
   exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
 · rw [h3]
   refine Real.smoothTransition.one_of_one_le ?_
   rw [hy,le_div_iff₀ (by linarith)]
   linarith
theorem b3_core (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {r₀ r₁:ℝ} (hr₀:0< r₀)
   (hr:r₀< r₁) {G':Set M} (hG':IsOpen G') (I:Finset (Fin m)):
   ∀ a:Fin m→ℝ,(∀ j,0<a j)→
   (∀ y:Fin m→ℝ,((∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<2*a j)→
     chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target∧
       (lin p L y∈G'↔∃ j∈I,r₀ < |y j|))→
   RelFin m G' (G'∪lin p L '' {y | (∀ j∈I,|y j|< r₁)∧∀ j∉I,|y j|<a j})
     ((-1)^I.card):=by
 induction I using Finset.induction_on with
 | empty=>
   intro a ha h
   have h1:=b3_base p L hG' ha fun y hy=>by
     have h2:=h y ⟨fun j hj=>absurd hj (Finset.notMem_empty j),fun j _=>hy j⟩
     refine ⟨h2.1,fun h3=>?_⟩
     obtain ⟨j,hj,-⟩:=h2.2.1 h3
     exact absurd hj (Finset.notMem_empty j)
   simpa using h1
 | insert i J hiJ ih=>
   intro a ha h
   have hi:i∈insert i J:=Finset.mem_insert_self i J
   have hδ:0< r₀/4:=by linarith
   have hδ':2*(r₀/4)< r₀:=by linarith
   have ha':∀ j,0<Function.update a i (r₀/4) j:=fun j=>by
     by_cases hj:j=i
     · subst hj; rwa [Function.update_self]
     · rw [Function.update_of_ne hj]; exact ha j
   have hne:∀ j∈J,j≠i:=fun j hj hji=>hiJ (hji ▸ hj)
   have h':∀ y:Fin m→ℝ,((∀ j∈J,|y j|< r₁)∧
       ∀ j∉J,|y j|<2*Function.update a i (r₀/4) j)→
       chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target∧
         (lin p L y∈G'↔∃ j∈J,r₀ < |y j|):=by
     intro y hy
     have hyi:|y i|<2*(r₀/4):=by
       have:=hy.2 i hiJ
       rwa [Function.update_self] at this
     have h1:=h y ⟨fun j hj=>?_,fun j hj=>?_⟩
     · refine ⟨h1.1,h1.2.trans ⟨?_,?_⟩⟩
       · rintro ⟨j,hj,hj'⟩
         rcases Finset.mem_insert.1 hj with rfl | hj
         · linarith
         · exact ⟨j,hj,hj'⟩
       · rintro ⟨j,hj,hj'⟩
         exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩
     · rcases Finset.mem_insert.1 hj with rfl | hj
       · linarith
       · exact hy.1 j hj
     · have h2:j≠i:=fun h2=>hj (h2 ▸ hi)
       have h3:=hy.2 j fun h3=>hj (Finset.mem_insert_of_mem h3)
       rwa [Function.update_of_ne h2] at h3
   have hbig:∀ y:Fin m→ℝ,((∀ j∈insert i J,|y j|< r₁)∧
       ∀ j∉insert i J,|y j|<a j)→
       ((∀ j∈insert i J,|y j|< r₁)∧∀ j∉insert i J,|y j|<2*a j):=fun y hy=>
     ⟨hy.1,fun j hj=>by linarith [hy.2 j hj,ha j]⟩
   have hIH:=ih _ ha' h'
   have hac:=fun (σ:ℝ) (hσ:σ=1∨σ = -1)=>K154 p L hr₀ hr hG' hi ha hδ hδ' h hσ
   have hop:∀ σ:ℝ,IsOpen (G'∪lin p L '' {y | ((∀ j∈insert i J,|y j|< r₁)∧
       ∀ j∉insert i J,|y j|<a j)∧σ*y i< r₀/4}):=fun σ=>
     hG'.union (K47 p L ((K9 _ r₁ a).inter
       (K22 i σ (r₀/4))) fun y hy=>(h y (hbig y hy.1)).1)
   obtain ⟨φ,ψ,hψ,hφ⟩:=K156 p L hr i ha hδ h
   have hcap:(G'∪lin p L '' {y | ((∀ j∈insert i J,|y j|< r₁)∧
       ∀ j∉insert i J,|y j|<a j)∧1*y i< r₀/4}) ∩
       (G'∪lin p L '' {y | ((∀ j∈insert i J,|y j|< r₁)∧
       ∀ j∉insert i J,|y j|<a j) ∧ -1*y i< r₀/4})=
       G'∪lin p L '' {y | (∀ j∈J,|y j|< r₁)∧
         ∀ j∉J,|y j|<Function.update a i (r₀/4) j}:=by
     ext x
     constructor
     · rintro ⟨hx | ⟨y,hy,rfl⟩,hx' | ⟨y',hy',hyy⟩⟩
       · exact Or.inl hx
       · exact Or.inl hx
       · exact Or.inl hx'
       · have h1:y'=y:=K56 p L (h y' (hbig y' hy'.1)).1 (h y (hbig y hy.1)).1 hyy
         subst h1
         refine Or.inr ⟨y',⟨fun j hj=>hy.1.1 j (Finset.mem_insert_of_mem hj),fun j hj=>?_⟩,rfl⟩
         by_cases hji:j=i
         · subst hji
           rw [Function.update_self,abs_lt]
           exact ⟨by linarith [hy'.2],by linarith [hy.2]⟩
         · rw [Function.update_of_ne hji]
           exact hy.1.2 j fun h1=>(Finset.mem_insert.1 h1).elim hji hj
     · rintro (hx | ⟨y,hy,rfl⟩)
       · exact ⟨Or.inl hx,Or.inl hx⟩
       · have hyi:|y i|< r₀/4:=by
           have:=hy.2 i hiJ
           rwa [Function.update_self] at this
         have hyb:(∀ j∈insert i J,|y j|< r₁)∧∀ j∉insert i J,|y j|<a j:=by
           refine ⟨fun j hj=>?_,fun j hj=>?_⟩
           · rcases Finset.mem_insert.1 hj with rfl | hj
             · linarith
             · exact hy.1 j hj
           · have h2:j≠i:=fun h2=>hj (h2 ▸ hi)
             have h3:=hy.2 j fun h3=>hj (Finset.mem_insert_of_mem h3)
             rwa [Function.update_of_ne h2] at h3
         rw [abs_lt] at hyi
         exact ⟨Or.inr ⟨y,⟨hyb,by linarith [hyi.2]⟩,rfl⟩,
           Or.inr ⟨y,⟨hyb,by linarith [hyi.1]⟩,rfl⟩⟩
   have hcup:(G'∪lin p L '' {y | ((∀ j∈insert i J,|y j|< r₁)∧
       ∀ j∉insert i J,|y j|<a j)∧1*y i< r₀/4}) ∪
       (G'∪lin p L '' {y | ((∀ j∈insert i J,|y j|< r₁)∧
       ∀ j∉insert i J,|y j|<a j) ∧ -1*y i< r₀/4})=
       G'∪lin p L '' {y | (∀ j∈insert i J,|y j|< r₁)∧∀ j∉insert i J,|y j|<a j}:=by
     ext x
     constructor
     · rintro ((hx | ⟨y,hy,rfl⟩) | (hx | ⟨y,hy,rfl⟩))
       · exact Or.inl hx
       · exact Or.inr ⟨y,hy.1,rfl⟩
       · exact Or.inl hx
       · exact Or.inr ⟨y,hy.1,rfl⟩
     · rintro (hx | ⟨y,hy,rfl⟩)
       · exact Or.inl (Or.inl hx)
       · rcases lt_or_ge (y i) (r₀/4) with h1 | h1
         · exact Or.inl (Or.inr ⟨y,⟨hy,by linarith⟩,rfl⟩)
         · exact Or.inr (Or.inr ⟨y,⟨hy,by linarith⟩,rfl⟩)
   have hmv:=b3_mv ψ (hop 1) (hop (-1)) Set.subset_union_left (hac 1 (Or.inl rfl))
     (hac (-1) (Or.inr rfl)) ?_ ?_ (c:=(-1)^J.card) (by rw [hcap]; exact hIH)
   · rw [hcup] at hmv
     rw [Finset.card_insert_of_notMem hiJ,pow_succ,mul_neg_one]
     exact hmv
   · intro k β hβ x hx
     rw [hψ]
     by_cases hxG:x∈G'
     · rw [hβ x ⟨Or.inl hxG,Or.inl hxG⟩]
       exact smul_zero _
     rcases hx with hx | ⟨y,hy,rfl⟩
     · exact absurd hx hxG
     rcases lt_or_ge (-(r₀/4)) (y i) with h1 | h1
     · rw [hβ _ ⟨Or.inr ⟨y,hy,rfl⟩,Or.inr ⟨y,⟨hy.1,by linarith⟩,rfl⟩⟩]
       exact smul_zero _
     · rw [(hφ y hy.1 hxG).1 h1]
       exact zero_smul ℝ _
   · intro k β hβ x hx
     change (ψ k β).toFun x-β.toFun x=0
     rw [hψ]
     by_cases hxG:x∈G'
     · rw [hβ x ⟨Or.inl hxG,Or.inl hxG⟩]
       exact (sub_zero _).trans (smul_zero _)
     rcases hx with hx | ⟨y,hy,rfl⟩
     · exact absurd hx hxG
     rcases lt_or_ge (y i) (r₀/4) with h1 | h1
     · rw [hβ _ ⟨Or.inr ⟨y,⟨hy.1,by linarith⟩,rfl⟩,Or.inr ⟨y,hy,rfl⟩⟩]
       exact (sub_zero _).trans (smul_zero _)
     · rw [(hφ y hy.1 hxG).2 h1]
       exact sub_eq_zero.2 (one_smul ℝ _)
end b3_core
section b3_final
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem rel_cube (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) (I:Finset (Fin m)) {r₀ r₁ ε:ℝ}
   (hr₀:0< r₀) (hr:r₀< r₁) (hε:0<ε) {G' G:Set M} (hG':IsOpen G') (hG:IsOpen G)
   (hsub:G'⊆G)
   (htgt:∀ y:Fin m→ℝ,(∀ i∈I,|y i|< r₁)→(∀ i∉I,|y i|<2*ε)→
     chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target)
   (hdiff:∀ x∈G,x∉G'→∃ y:Fin m→ℝ,(∀ i∈I,|y i|≤ r₀)∧(∀ i∉I,|y i|≤ε)∧x=lin p L y)
   (hT:∀ y:Fin m→ℝ,(∀ i∈I,|y i|< r₁)→(∀ i∉I,|y i|<ε)→lin p L y∈G)
   (hcG:∀ y:Fin m→ℝ,(∀ i∈I,|y i|< r₁)→(∀ i∉I,|y i|<2*ε)→lin p L y∈G→
     ∀ s:Fin m→ℝ,(∀ i∈I,s i=1)→(∀ i,0≤ s i∧s i≤1)→lin p L (s*y)∈G)
   (hcG':∀ y:Fin m→ℝ,(∀ i∈I,|y i|< r₁)→(∀ i∉I,|y i|<2*ε)→lin p L y∈G'→
     ∀ s:Fin m→ℝ,(∀ i∈I,s i=1)→(∀ i,0≤ s i∧s i≤1)→lin p L (s*y)∈G')
   (hout:∀ y:Fin m→ℝ,(∀ i∈I,|y i|< r₁)→(∀ i∉I,|y i|<ε)→(∃ i∈I,r₀ < |y i|)→
     lin p L y∈G')
   (hin:∀ y:Fin m→ℝ,(∀ i∈I,|y i|≤ r₀)→(∀ i∉I,|y i|<2*ε)→lin p L y∉G'):
   RelFin m G' G ((-1)^I.card):=by
 have hcore:=b3_core p L hr₀ hr hG' I (fun _=>ε/2) (fun _=>by linarith) (by
   intro y hy
   have hy2:∀ i∉I,|y i|<ε:=fun i hi=>by linarith [hy.2 i hi]
   have hy3:∀ i∉I,|y i|<2*ε:=fun i hi=>by linarith [hy2 i hi]
   refine ⟨htgt y hy.1 hy3,fun h1=>?_,hout y hy.1 hy2⟩
   by_contra h2
   push Not at h2
   exact hin y h2 hy3 h1)
 have hTo:IsOpen (lin p L '' {y | (∀ i∈I,|y i|< r₁)∧∀ i∉I,|y i|<ε/2}):=
   K47 p L (K9 I r₁ fun _=>ε/2) fun y hy=>
     htgt y hy.1 fun i hi=>by linarith [hy.2 i hi]
 have hTG:G'∪lin p L '' {y | (∀ i∈I,|y i|< r₁)∧∀ i∉I,|y i|<ε/2}⊆G:=by
   rintro x (hx | ⟨y,hy,rfl⟩)
   · exact hsub hx
   · exact hT y hy.1 fun i hi=>by linarith [hy.2 i hi]
 let A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=
   ContinuousLinearMap.pi fun j=>if j∈I then 0 else -(ContinuousLinearMap.proj j)
 have hpath:∀ (y:Fin m→ℝ) (s:ℝ),
     y+s•(A y+0)=(fun j=>if j∈I then 1 else 1-s)*y:=by
   intro y s
   funext j
   by_cases hj:j∈I
   · simp [A,hj]
   · simp [A,hj]
     ring
 have hs1:∀ s∈Set.Icc (0:ℝ) 1,(∀ j∈I,(if j∈I then (1:ℝ) else 1-s)=1)∧
     ∀ j,0≤(if j∈I then (1:ℝ) else 1-s)∧(if j∈I then (1:ℝ) else 1-s)≤1:=by
   intro s hs
   refine ⟨fun j hj=>if_pos hj,fun j=>?_⟩
   split_ifs
   · exact ⟨zero_le_one,le_rfl⟩
   · exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
 have hbox:∀ (y:Fin m→ℝ) (s c:ℝ),s∈Set.Icc (0:ℝ) 1→
     ((∀ i∈I,|y i|< r₁)∧∀ i∉I,|y i|<c)→
     (∀ i∈I,|((fun j=>if j∈I then (1:ℝ) else 1-s)*y) i|< r₁)∧
       ∀ i∉I,|((fun j=>if j∈I then (1:ℝ) else 1-s)*y) i|<c:=by
   intro y s c hs hy
   have h1:∀ i,|((fun j=>if j∈I then (1:ℝ) else 1-s)*y) i|≤|y i|:=fun i=>by
     rw [Pi.mul_apply,abs_mul,abs_of_nonneg ((hs1 s hs).2 i).1]
     exact mul_le_of_le_one_left (abs_nonneg _) ((hs1 s hs).2 i).2
   exact ⟨fun i hi=>(h1 i).trans_lt (hy.1 i hi),fun i hi=>(h1 i).trans_lt (hy.2 i hi)⟩
 have hac:=b3_acyclic p L
   (O:={y:Fin m→ℝ | (∀ i∈I,|y i|< r₁)∧∀ i∉I,|y i|<2*ε})
   (K:={y:Fin m→ℝ | (∀ i∈I,|y i|≤ r₀)∧∀ i∉I,|y i|≤ε})
   (K9 I r₁ fun _=>2*ε) (K12 I r₀ fun _=>ε)
   (fun y hy=>⟨fun i hi=>(hy.1 i hi).trans_lt hr,fun i hi=>by linarith [hy.2 i hi]⟩)
   A 0 (hG'.union hTo) hG hTG
   (fun x hx hx'=>by
     obtain ⟨y,h1,h2,h3⟩:=hdiff x hx fun h=>hx' (Or.inl h)
     exact ⟨y,⟨h1,h2⟩,h3⟩)
   (fun y hy s hs=>by
     rw [hpath]
     have h1:=hbox y s _ hs hy
     exact htgt _ h1.1 h1.2)
   (fun y hy hyG s hs=>by
     rw [hpath]
     exact hcG y hy.1 hy.2 hyG _ (hs1 s hs).1 (hs1 s hs).2)
   (fun y hy hyG s hs=>by
     rw [hpath]
     rcases hyG with hyG | ⟨y',hy',hyy⟩
     · exact Or.inl (hcG' y hy.1 hy.2 hyG _ (hs1 s hs).1 (hs1 s hs).2)
     · have h1:y'=y:=K56 p L
         (htgt y' hy'.1 fun i hi=>by linarith [hy'.2 i hi]) (htgt y hy.1 hy.2) hyy
       subst h1
       exact Or.inr ⟨_,hbox y' s _ hs hy',rfl⟩)
   (fun y hy _=>by
     have h1:=hpath y 1
     rw [one_smul] at h1
     rw [h1]
     refine Or.inr ⟨_,⟨(hbox y 1 _ ⟨zero_le_one,le_rfl⟩ hy).1,fun i hi=>?_⟩,rfl⟩
     simp [hi,hε])
 have h2:=relFin_trans hG' (hG'.union hTo) hG Set.subset_union_left hTG hcore
   (K29 hac)
 rwa [add_zero] at h2
end b3_final
end KD
namespace KD
section b4crit
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K112 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {O K:Set (Fin m→ℝ)} (hO:IsOpen O)
   (hK:IsCompact K) (hKO:K⊆O) (a:Fin m→ℝ) {G' G:Set M} (hG':IsOpen G') (hG:IsOpen G)
   (hsub:G'⊆G) (hdiff:∀ x∈G,x∉G'→∃ y∈K,x=lin p L y)
   (htgt:∀ y∈O,∀ s∈Set.Icc (0:ℝ) 1,
     chartAt (Fin m→ℝ) p p+L (fun i=>(1+s*a i)*y i)∈(chartAt (Fin m→ℝ) p).target)
   (hsG:∀ y∈O,lin p L y∈G→∀ s∈Set.Icc (0:ℝ) 1,lin p L (fun i=>(1+s*a i)*y i)∈G)
   (hsG':∀ y∈O,lin p L y∈G'→∀ s∈Set.Icc (0:ℝ) 1,lin p L (fun i=>(1+s*a i)*y i)∈G')
   (hend:∀ y∈O,lin p L y∈G→lin p L (fun i=>(1+a i)*y i)∈G'):RelFin m G' G 0:=by
 set c:=chartAt (Fin m→ℝ) p p with hc
 let dg:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=
   ContinuousLinearMap.pi fun i=>(a i)•(ContinuousLinearMap.proj i:(Fin m→ℝ) →L[ℝ] ℝ)
 have hdg:∀ y i,dg y i=a i*y i:=fun y i=>rfl
 let A:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ):=
   (L:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)).comp (dg.comp (L.symm:(Fin m→ℝ) →L[ℝ] (Fin m→ℝ)))
 have hA:∀ z,A z=L (dg (L.symm z)):=fun z=>rfl
 have hflow:∀ z (s:ℝ),z+s•(A z + -(A c))=c+L (fun i=>(1+s*a i)*L.symm (z-c) i):=by
   intro z s
   have h1:(fun i=>(1+s*a i)*L.symm (z-c) i)=L.symm (z-c)+s•dg (L.symm (z-c)):=by
     funext i
     rw [Pi.add_apply,Pi.smul_apply,hdg,smul_eq_mul]
     ring
   rw [h1,_root_.map_add,L.apply_symm_apply,_root_.map_smul,←hA,_root_.map_sub,←sub_eq_add_neg]
   abel
 have hlin:∀ z,(chartAt (Fin m→ℝ) p).symm z=lin p L (L.symm (z-c)):=by
   intro z
   rw [lin,L.apply_symm_apply,←hc,add_sub_cancel]
 have hfl:∀ z (s:ℝ),(chartAt (Fin m→ℝ) p).symm (z+s•(A z + -(A c)))=
     lin p L (fun i=>(1+s*a i)*L.symm (z-c) i):=by
   intro z s
   rw [hflow,lin]
 have hcont:Continuous fun z=>L.symm (z-c):=L.symm.continuous.comp (continuous_id.sub continuous_const)
 refine rel_acyclic p (O:=(fun z=>L.symm (z-c)) ⁻¹' O) (K:=(fun y=>c+L y) '' K)
   (hO.preimage hcont) (hK.image (continuous_const.add L.continuous)) ?_ A (-(A c)) hG' hG hsub
   ?_ ?_ ?_ ?_ ?_
 · rintro _ ⟨y,hy,rfl⟩
   simpa using hKO hy
 · intro x hx hx'
   obtain ⟨y,hy,rfl⟩:=hdiff x hx hx'
   have h1:c+L y∈(chartAt (Fin m→ℝ) p).target:=by
     simpa using htgt y (hKO hy) 0 ⟨le_rfl,zero_le_one⟩
   exact ⟨(chartAt (Fin m→ℝ) p).map_target h1,y,hy,((chartAt (Fin m→ℝ) p).right_inv h1).symm⟩
 · intro z hz s hs
   rw [hflow]
   exact htgt _ hz s hs
 · intro z hz hzG s hs
   rw [hfl]
   rw [hlin] at hzG
   exact hsG _ hz hzG s hs
 · intro z hz hzG s hs
   rw [hfl]
   rw [hlin] at hzG
   exact hsG' _ hz hzG s hs
 · intro z hz hzG
   rw [hlin] at hzG
   have h1:=hfl z 1
   rw [one_smul] at h1
   rw [h1]
   simpa using hend _ hz hzG
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K122 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {y y':Fin m→ℝ}
   (h:chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target)
   (h':chartAt (Fin m→ℝ) p p+L y'∈(chartAt (Fin m→ℝ) p).target)
   (he:lin p L y=lin p L y'):y=y':=by
 have h1:=(chartAt (Fin m→ℝ) p).symm.injOn h h' he
 exact L.injective (add_left_cancel h1)
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K25 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)) {B:Set (Fin m→ℝ)} (hB:IsOpen B)
   (h:∀ y∈B,chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target):
   IsOpen (lin p L '' B):=by
 have h1:IsOpen ((fun y=>chartAt (Fin m→ℝ) p p+L y) '' B):=
   ((Homeomorph.addLeft _).isOpenMap.comp L.toHomeomorph.isOpenMap) B hB
 have h2:=(chartAt (Fin m→ℝ) p).symm.isOpen_image_of_subset_source h1 (by
   rintro _ ⟨y,hy,rfl⟩
   exact h y hy)
 rw [Set.image_image] at h2
 exact h2
theorem K139 (I:Finset (Fin m)) (y:Fin m→ℝ):
   ∑ i,(if i∈I then (-1:ℝ) else 1)*(y i)^2=∑ i∈Iᶜ,(y i)^2-∑ i∈I,(y i)^2:=by
 classical
 rw [←Finset.sum_add_sum_compl I,add_comm,sub_eq_add_neg,←Finset.sum_neg_distrib]
 congr 1
 · refine Finset.sum_congr rfl fun i hi=>?_
   rw [if_neg (Finset.mem_compl.1 hi),one_mul]
 · refine Finset.sum_congr rfl fun i hi=>?_
   rw [if_pos hi]; ring
theorem K37 (J:Finset (Fin m)) {y:Fin m→ℝ} {r:ℝ} (h:∀ i∈J,|y i|≤ r):
   ∑ i∈J,(y i)^2≤ m*r^2:=by
 calc ∑ i∈J,(y i)^2≤∑ _i∈J,r^2:=
       Finset.sum_le_sum fun i hi=>sq_le_sq' (abs_le.1 (h i hi)).1 (abs_le.1 (h i hi)).2
   _=J.card*r^2:=by rw [Finset.sum_const,nsmul_eq_mul]
   _≤ m*r^2:=by
       refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
       have h1:=Finset.card_le_univ J
       rw [Fintype.card_fin] at h1
       exact_mod_cast h1
theorem K81 (J:Finset (Fin m)) (y:Fin m→ℝ) {r:ℝ} (hr:0≤ r) {i:Fin m} (hi:i∈J)
   (h:r≤|y i|):r^2≤∑ i∈J,(y i)^2:=by
 calc r^2≤|y i|^2:=pow_le_pow_left₀ hr h 2
   _=(y i)^2:=sq_abs _
   _≤_:=Finset.single_le_sum (f:=fun i=>(y i)^2) (fun j _=>sq_nonneg _) hi
end b4crit
end KD
namespace KD
section b4crit2
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
set_option maxHeartbeats 4000000 in
theorem b4_crit_step (D:MorseDat m M) {p:M} (hp:p∈D.S) {ψ β:M→ℝ} (hψ:Continuous ψ)
   (hβ:Continuous β) {t₀ t₁:ℝ} (h0:t₀<D.h.1 p) (h1:D.h.1 p<t₁)
   (hsmall:(8*(2*m+1))^2*(D.h.1 p-t₀)≤D.ρ^2)
   (hψ0:∀ y:Fin m→ℝ,‖y‖≤D.ρ→ψ (lin p (D.L p) y)=0)
   (hβ0:∀ x,β x≠0→∃ y:Fin m→ℝ,‖y‖≤3/4*D.ρ∧x=lin p (D.L p) y)
   (hβ1:∀ y:Fin m→ℝ,‖y‖≤D.ρ/2→β (lin p (D.L p) y)=1) (hβnn:∀ x,0≤β x)
   (hβm:∀ y s:Fin m→ℝ,‖y‖≤D.ρ→(∀ i,0≤ s i∧s i≤1)→
     β (lin p (D.L p) y)≤β (lin p (D.L p) (s*y))):
   RelFin m {x | D.h.1 x<t₀+(t₁-t₀)*ψ x} {x | D.h.1 x<t₀+(t₁-t₀)*(ψ x+β x)}
     ((-1)^(D.I p).card):=by
 classical
 have hhc:Continuous D.h.1:=D.h.2.continuous
 have hρ:=D.hρ
 set L:=D.L p with hL
 set I:=D.I p with hI
 set ρ:=D.ρ with hρd
 set δ:=t₁-t₀ with hδ
 have hδ0:0<δ:=by rw [hδ]; linarith
 set E:=D.h.1 p-t₀ with hE
 have hE0:0<E:=by rw [hE]; linarith
 have hm0:(0:ℝ)≤ m:=Nat.cast_nonneg m
 set e:=Real.sqrt E with he
 have he0:0<e:=Real.sqrt_pos.2 hE0
 have he2:e^2=E:=Real.sq_sqrt hE0.le
 have heρ:8*(2*m+1)*e≤ρ:=by
   refine le_of_sq_le_sq ?_ hρ.le
   rw [mul_pow,he2]
   exact hsmall
 set G':Set M:={x | D.h.1 x<t₀+δ*ψ x} with hG'
 set G:Set M:={x | D.h.1 x<t₀+δ*(ψ x+β x)} with hG
 have hG'o:IsOpen G':=isOpen_lt hhc (continuous_const.add (continuous_const.mul hψ))
 have hGo:IsOpen G:=isOpen_lt hhc (continuous_const.add (continuous_const.mul (hψ.add hβ)))
 let P:(Fin m→ℝ)→ℝ:=fun y=>∑ i∈I,(y i)^2
 let N:(Fin m→ℝ)→ℝ:=fun y=>∑ i∈Iᶜ,(y i)^2
 have hN0:∀ y,0≤N y:=fun y=>Finset.sum_nonneg fun i _=>sq_nonneg _
 have hval:∀ y:Fin m→ℝ,‖y‖≤ρ→D.h.1 (lin p L y)=t₀+E+N y-P y:=by
   intro y hy
   rw [D.quad p hp y hy,K139,hE]
   ring
 have hinG':∀ y:Fin m→ℝ,‖y‖≤ρ→(lin p L y∈G'↔E+N y<P y):=by
   intro y hy
   simp only [hG',Set.mem_setOf_eq]
   rw [hval y hy,hψ0 y hy,mul_zero]
   constructor <;> intro h <;> linarith
 have hinG:∀ y:Fin m→ℝ,‖y‖≤ρ→(lin p L y∈G↔E+N y<P y+δ*β (lin p L y)):=by
   intro y hy
   simp only [hG,Set.mem_setOf_eq]
   rw [hval y hy,hψ0 y hy,zero_add]
   constructor <;> intro h <;> linarith
 have hG'G:G'⊆G:=by
   intro x hx
   simp only [hG,hG',Set.mem_setOf_eq] at hx ⊢
   have:=mul_nonneg hδ0.le (hβnn x)
   rw [mul_add]; linarith
 obtain ⟨ε,hε0,hε1,hε2,hε3⟩:∃ ε:ℝ,0<ε∧m*ε^2≤E∧m*ε^2<δ-E∧4*ε≤ρ:=by
   have hd:0<δ-E:=by rw [hδ,hE]; linarith
   have ht:Filter.Tendsto (fun ε:ℝ=>m*ε^2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0):=by
     have:Continuous fun ε:ℝ=>m*ε^2:=continuous_const.mul (continuous_pow 2)
     simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
   have h4:∀ᶠ ε:ℝ in nhdsWithin 0 (Set.Ioi 0),ε<ρ/4:=
     nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
   obtain ⟨ε,⟨⟨h5,h6⟩,h7⟩,h8⟩:=(((ht.eventually (Iio_mem_nhds hE0)).and
     (ht.eventually (Iio_mem_nhds hd))).and h4).and self_mem_nhdsWithin |>.exists
   exact ⟨ε,h8,le_of_lt h5,h6,by linarith⟩
 set r₀:=e/(2*m+1) with hr₀
 set r₁:=2*e with hr₁
 set Λ:ℝ:=2*(2*m+1) with hΛ
 have hr₀0:0< r₀:=by positivity
 have hr₀e:r₀*(2*m+1)=e:=by rw [hr₀]; field_simp
 have hr₀1:r₀≤e:=by nlinarith
 have hr01:r₀< r₁:=by rw [hr₁]; linarith
 have hr₀E:m*r₀^2<E:=by
   rw [←he2,←hr₀e]
   nlinarith [sq_nonneg (m:ℝ),mul_pos hr₀0 hr₀0,mul_nonneg hm0 (sq_nonneg r₀)]
 have hr₁E:E+m*ε^2< r₁^2:=by rw [hr₁,mul_pow,he2]; linarith
 have hr₁ρ:Λ*(2*r₁)≤ρ:=by rw [hΛ,hr₁]; linarith
 have hr₁4:4*r₁≤ρ:=by rw [hr₁]; nlinarith [mul_nonneg hm0 he0.le]
 have hΛr:E+m*ε^2<(Λ*r₀)^2:=by
   have:Λ*r₀=2*e:=by rw [hΛ,←hr₀e]; ring
   rw [this,mul_pow,he2]; linarith
 let bx:ℝ→ℝ→Set (Fin m→ℝ):=fun a b=>{y | (∀ i∈I,|y i|<a)∧∀ i∉I,|y i|<b}
 have hbxo:∀ a b,IsOpen (bx a b):=by
   intro a b
   have h2:bx a b=⋂ i,{y:Fin m→ℝ | |y i|< if i∈I then a else b}:=by
     ext y
     simp only [bx,Set.mem_setOf_eq,Set.mem_iInter]
     constructor
     · intro h i
       by_cases hi:i∈I
       · rw [if_pos hi]; exact h.1 i hi
       · rw [if_neg hi]; exact h.2 i hi
     · intro h
       refine ⟨fun i hi=>?_,fun i hi=>?_⟩
       · have:=h i; rwa [if_pos hi] at this
       · have:=h i; rwa [if_neg hi] at this
   rw [h2]
   exact isOpen_iInter_of_finite fun i=>isOpen_lt (continuous_apply i).abs continuous_const
 have hbxρ:∀ a b,a≤ρ→b≤ρ→∀ y∈bx a b,‖y‖≤ρ:=by
   intro a b ha hb y hy
   refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i=>?_
   rw [Real.norm_eq_abs]
   by_cases hi:i∈I
   · exact (hy.1 i hi).le.trans ha
   · exact (hy.2 i hi).le.trans hb
 have hr₁ρ':r₁≤ρ/2:=by linarith
 have hερ':ε≤ρ/4:=by linarith
 have htgt:∀ y:Fin m→ℝ,‖y‖≤ρ→chartAt (Fin m→ℝ) p p+L y∈(chartAt (Fin m→ℝ) p).target:=
   D.tgt p hp
 have hinj:∀ y y':Fin m→ℝ,‖y‖≤ρ→‖y'‖≤ρ→lin p L y=lin p L y'→y=y':=
   fun y y' hy hy' h=>K122 p L (htgt y hy) (htgt y' hy') h
 set T:Set M:=lin p L '' bx r₁ ε with hT
 have hTo:IsOpen T:=K25 p L (hbxo _ _) fun y hy=>
   htgt y (hbxρ _ _ (by linarith) (by linarith) y hy)
 let B':Set (Fin m→ℝ):=bx r₁ ε∩{y | ∃ i∈I,r₀ < |y i|}
 have hB'o:IsOpen B':=by
   refine (hbxo _ _).inter ?_
   have h2:{y:Fin m→ℝ | ∃ i∈I,r₀ < |y i|}=⋃ i∈I,{y | r₀ < |y i|}:=by ext y; simp
   rw [h2]
   exact isOpen_biUnion fun i _=>isOpen_lt continuous_const (continuous_apply i).abs
 set T':Set M:=lin p L '' B' with hT'
 have hT'o:IsOpen T':=K25 p L hB'o fun y hy=>
   htgt y (hbxρ _ _ (by linarith) (by linarith) y hy.1)
 have hT'T:T'⊆T:=Set.image_mono Set.inter_subset_left
 have hTmem:∀ y:Fin m→ℝ,‖y‖≤ρ→lin p L y∈T→y∈bx r₁ ε:=by
   rintro y hy ⟨y',hy',h2⟩
   rwa [hinj y y' hy (hbxρ _ _ (by linarith) (by linarith) y' hy') h2.symm]
 have hT'mem:∀ y:Fin m→ℝ,‖y‖≤ρ→lin p L y∈T'→y∈B':=by
   rintro y hy ⟨y',hy',h2⟩
   rwa [hinj y y' hy (hbxρ _ _ (by linarith) (by linarith) y' hy'.1) h2.symm]
 have hTG:T⊆G:=by
   rintro _ ⟨y,hy,rfl⟩
   have hy2:‖y‖≤ρ/2:=by
     refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i=>?_
     rw [Real.norm_eq_abs]
     by_cases hi:i∈I
     · exact (hy.1 i hi).le.trans hr₁ρ'
     · exact (hy.2 i hi).le.trans (by linarith)
   rw [hinG y (by linarith),hβ1 y hy2]
   have h2:N y≤ m*ε^2:=K37 _ fun i hi=>(hy.2 i (Finset.mem_compl.1 hi)).le
   have h3:0≤P y:=Finset.sum_nonneg fun i _=>sq_nonneg _
   linarith
 have hshr:∀ y s:Fin m→ℝ,(∀ i,0≤ s i∧s i≤1)→(∀ i∈I,s i=1)→
     P (s*y)=P y∧N (s*y)≤N y∧∀ i,|(s*y) i|≤|y i|:=by
   intro y s hs hsI
   have h3:∀ i,|(s*y) i|≤|y i|:=fun i=>by
     rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hs i).1]
     exact mul_le_of_le_one_left (abs_nonneg _) (hs i).2
   refine ⟨Finset.sum_congr rfl fun i hi=>by rw [Pi.mul_apply,hsI i hi,one_mul],
     Finset.sum_le_sum fun i _=>sq_le_sq.2 (h3 i),h3⟩
 have hnorm:∀ y z:Fin m→ℝ,(∀ i,|z i|≤|y i|)→‖z‖≤‖y‖:=fun y z h=>
   (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i=>(h i).trans (norm_le_pi_norm y i)
 have hbxs:∀ a b (y z:Fin m→ℝ),(∀ i,|z i|≤|y i|)→y∈bx a b→z∈bx a b:=fun a b y z h hy=>
   ⟨fun i hi=>(h i).trans_lt (hy.1 i hi),fun i hi=>(h i).trans_lt (hy.2 i hi)⟩
 have hG's:∀ y s:Fin m→ℝ,‖y‖≤ρ→(∀ i,0≤ s i∧s i≤1)→(∀ i∈I,s i=1)→
     lin p L y∈G'→lin p L (s*y)∈G':=by
   intro y s hy hs hsI h
   obtain ⟨h2,h3,h4⟩:=hshr y s hs hsI
   rw [hinG' _ ((hnorm _ _ h4).trans hy),h2]
   rw [hinG' y hy] at h
   linarith
 have hTs:∀ y s:Fin m→ℝ,‖y‖≤ρ→(∀ i,0≤ s i∧s i≤1)→(∀ i∈I,s i=1)→
     lin p L y∈T→lin p L (s*y)∈T:=fun y s hy hs hsI h=>
   ⟨s*y,hbxs _ _ _ _ (hshr y s hs hsI).2.2 (hTmem y hy h),rfl⟩
 have hT's:∀ y s:Fin m→ℝ,‖y‖≤ρ→(∀ i,0≤ s i∧s i≤1)→(∀ i∈I,s i=1)→
     lin p L y∈T'→lin p L (s*y)∈T':=by
   intro y s hy hs hsI h
   obtain ⟨h2,i,hi,h3⟩:=hT'mem y hy h
   refine ⟨s*y,⟨hbxs _ _ _ _ (hshr y s hs hsI).2.2 h2,i,hi,?_⟩,rfl⟩
   rwa [Pi.mul_apply,hsI i hi,one_mul]
 have step1:RelFin m G' (G'∪T') 0:=by
   let a:Fin m→ℝ:=fun i=>if i∈I then Λ-1 else 0
   have hΛ1:1≤Λ:=by rw [hΛ]; linarith
   have hfl:∀ (y:Fin m→ℝ) (s:ℝ),0≤ s→s≤1→∃ μ,1≤μ∧μ≤Λ∧(s=1→μ=Λ)∧
       (∀ i∈I,(1+s*a i)*y i=μ*y i)∧∀ i∉I,(1+s*a i)*y i=y i:=by
     intro y s hs0 hs1
     refine ⟨1+s*(Λ-1),by nlinarith,by nlinarith,fun h=>by rw [h]; ring,
       fun i hi=>by simp only [a,if_pos hi],fun i hi=>by simp only [a,if_neg hi]; ring⟩
   have hPz:∀ (y z:Fin m→ℝ) (μ:ℝ),(∀ i∈I,z i=μ*y i)→P z=μ^2*P y:=by
     intro y z μ h
     simp only [P]
     rw [Finset.mul_sum]
     exact Finset.sum_congr rfl fun i hi=>by rw [h i hi]; ring
   have hNz:∀ (y z:Fin m→ℝ),(∀ i∉I,z i=y i)→N z=N y:=fun y z h=>
     Finset.sum_congr rfl fun i hi=>by rw [h i (Finset.mem_compl.1 hi)]
   have hP0:∀ y,0≤P y:=fun y=>Finset.sum_nonneg fun i _=>sq_nonneg _
   have hOρ:∀ y∈bx (2*r₁) (2*ε),‖y‖≤ρ:=hbxρ _ _ (by linarith) (by linarith)
   have hzρ:∀ y∈bx (2*r₁) (2*ε),∀ (z:Fin m→ℝ) (μ:ℝ),1≤μ→μ≤Λ→
       (∀ i∈I,z i=μ*y i)→(∀ i∉I,z i=y i)→‖z‖≤ρ:=by
     intro y hy z μ h1 h2 h3 h4
     refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i=>?_
     rw [Real.norm_eq_abs]
     by_cases hi:i∈I
     · rw [h3 i hi,abs_mul,abs_of_nonneg (by linarith)]
       exact (mul_le_mul h2 (hy.1 i hi).le (abs_nonneg _) (by linarith)).trans hr₁ρ
     · rw [h4 i hi]
       exact (hy.2 i hi).le.trans (by linarith)
   have hG'm:∀ (y z:Fin m→ℝ) (μ:ℝ),‖y‖≤ρ→‖z‖≤ρ→1≤μ→
       (∀ i∈I,z i=μ*y i)→(∀ i∉I,z i=y i)→lin p L y∈G'→lin p L z∈G':=by
     intro y z μ hy hz h1 h3 h4 h
     rw [hinG' y hy] at h
     rw [hinG' z hz,hPz y z μ h3,hNz y z h4]
     have h5:1≤μ^2:=one_le_pow₀ h1
     nlinarith [hP0 y]
   have hbig:∀ (y z:Fin m→ℝ) (r:ℝ),y∈bx r₁ ε→‖z‖≤ρ→(∀ i∉I,z i=y i)→0≤ r→
       E+m*ε^2< r^2→(∃ i∈I,r≤|z i|)→lin p L z∈G':=by
     rintro y z r hy hz h4 hr0 hr ⟨i,hi,h5⟩
     rw [hinG' z hz,hNz y z h4]
     have h6:N y≤ m*ε^2:=K37 _ fun i hi=>(hy.2 i (Finset.mem_compl.1 hi)).le
     have h7:r^2≤P z:=K81 I z hr0 hi h5
     linarith
   have hT'm:∀ (y z:Fin m→ℝ) (μ:ℝ),‖y‖≤ρ→‖z‖≤ρ→1≤μ→
       (∀ i∈I,z i=μ*y i)→(∀ i∉I,z i=y i)→lin p L y∈T'→lin p L z∈G'∪T':=by
     intro y z μ hy hz h1 h3 h4 h
     obtain ⟨h5,i,hi,h6⟩:=hT'mem y hy h
     by_cases h7:∃ j∈I,r₁≤|z j|
     · exact Or.inl (hbig y z r₁ h5 hz h4 (by linarith) hr₁E h7)
     · refine Or.inr ⟨z,⟨⟨fun j hj=>?_,fun j hj=>by rw [h4 j hj]; exact h5.2 j hj⟩,i,hi,?_⟩,rfl⟩
       · by_contra hcon
         exact h7 ⟨j,hj,not_lt.1 hcon⟩
       · rw [h3 i hi,abs_mul,abs_of_nonneg (by linarith)]
         exact h6.trans_le (le_mul_of_one_le_left (abs_nonneg _) h1)
   refine K112 p L (hbxo (2*r₁) (2*ε))
     (K:=Set.pi Set.univ fun i=>Set.Icc (-(if i∈I then r₁ else ε)) (if i∈I then r₁ else ε))
     (isCompact_univ_pi fun i=>isCompact_Icc) ?_ a hG'o (hG'o.union hT'o) Set.subset_union_left
     ?_ ?_ ?_ ?_ ?_
   · intro y hy
     have h1:∀ i,|y i|≤ if i∈I then r₁ else ε:=fun i=>abs_le.2 (hy i (Set.mem_univ i))
     refine ⟨fun i hi=>?_,fun i hi=>?_⟩
     · have:=h1 i
       rw [if_pos hi] at this
       linarith
     · have:=h1 i
       rw [if_neg hi] at this
       linarith
   · intro x hx hx'
     obtain ⟨y,hy,rfl⟩:=hx.resolve_left hx'
     refine ⟨y,fun i _=>abs_le.1 ?_,rfl⟩
     by_cases hi:i∈I
     · rw [if_pos hi]; exact (hy.1.1 i hi).le
     · rw [if_neg hi]; exact (hy.1.2 i hi).le
   · intro y hy s hs
     obtain ⟨μ,h1,h2,_,h3,h4⟩:=hfl y s hs.1 hs.2
     exact htgt _ (hzρ y hy _ μ h1 h2 h3 h4)
   · intro y hy hyG s hs
     obtain ⟨μ,h1,h2,_,h3,h4⟩:=hfl y s hs.1 hs.2
     have hz:=hzρ y hy _ μ h1 h2 h3 h4
     rcases hyG with h | h
     · exact Or.inl (hG'm y _ μ (hOρ y hy) hz h1 h3 h4 h)
     · exact hT'm y _ μ (hOρ y hy) hz h1 h3 h4 h
   · intro y hy hyG s hs
     obtain ⟨μ,h1,h2,_,h3,h4⟩:=hfl y s hs.1 hs.2
     exact hG'm y _ μ (hOρ y hy) (hzρ y hy _ μ h1 h2 h3 h4) h1 h3 h4 hyG
   · intro y hy hyG
     obtain ⟨μ,h1,h2,h2',h3,h4⟩:=hfl y 1 zero_le_one le_rfl
     simp only [one_mul] at h3 h4
     have hz:=hzρ y hy _ μ h1 h2 h3 h4
     rcases hyG with h | h
     · exact hG'm y _ μ (hOρ y hy) hz h1 h3 h4 h
     · obtain ⟨h5,i,hi,h6⟩:=hT'mem y (hOρ y hy) h
       refine hbig y _ (Λ*r₀) h5 hz h4 (by positivity) hΛr ⟨i,hi,?_⟩
       rw [h3 i hi,h2' rfl,abs_mul,abs_of_nonneg (by linarith)]
       exact mul_le_mul_of_nonneg_left h6.le (by linarith)
 have step2:RelFin m (G'∪T') (G'∪T) ((-1)^I.card):=by
   refine rel_cube p L I hr₀0 hr01 hε0 (hG'o.union hT'o) (hG'o.union hTo)
     (Set.union_subset_union_right _ hT'T) ?_ ?_ ?_ ?_ ?_ ?_ ?_
   · exact fun y hy1 hy2=>htgt y (hbxρ r₁ (2*ε) (by linarith) (by linarith) y ⟨hy1,hy2⟩)
   · rintro x hx hx'
     rw [Set.mem_union,not_or] at hx'
     obtain ⟨y,hy,rfl⟩:=hx.resolve_left hx'.1
     refine ⟨y,fun i hi=>?_,fun i hi=>(hy.2 i hi).le,rfl⟩
     by_contra hcon
     exact hx'.2 ⟨y,⟨hy,i,hi,not_le.1 hcon⟩,rfl⟩
   · exact fun y hy1 hy2=>Or.inr ⟨y,⟨hy1,hy2⟩,rfl⟩
   · intro y hy1 hy2 hy s hsI hs
     have hyρ:=hbxρ r₁ (2*ε) (by linarith) (by linarith) y ⟨hy1,hy2⟩
     exact hy.imp (hG's y s hyρ hs hsI) (hTs y s hyρ hs hsI)
   · intro y hy1 hy2 hy s hsI hs
     have hyρ:=hbxρ r₁ (2*ε) (by linarith) (by linarith) y ⟨hy1,hy2⟩
     exact hy.imp (hG's y s hyρ hs hsI) (hT's y s hyρ hs hsI)
   · exact fun y hy1 hy2 hy3=>Or.inr ⟨y,⟨⟨hy1,hy2⟩,hy3⟩,rfl⟩
   · intro y hy1 hy2 hy
     have hyρ:=hbxρ r₁ (2*ε) (by linarith) (by linarith) y
       ⟨fun i hi=>(hy1 i hi).trans_lt hr01,hy2⟩
     rcases hy with hy | hy
     · rw [hinG' y hyρ] at hy
       have h2:P y≤ m*r₀^2:=K37 _ hy1
       linarith [hN0 y]
     · obtain ⟨_,i,hi,h3⟩:=hT'mem y hyρ hy
       exact absurd (hy1 i hi) (not_le.2 h3)
 have step3:RelFin m (G'∪T) G 0:=by
   let a:Fin m→ℝ:=fun i=>if i∈I then 0 else -1
   have hσ:∀ s∈Set.Icc (0:ℝ) 1,(∀ i,0≤1+s*a i∧1+s*a i≤1)∧
       ∀ i∈I,1+s*a i=1:=by
     intro s hs
     refine ⟨fun i=>?_,fun i hi=>by simp [a,hi]⟩
     by_cases hi:i∈I
     · simp [a,hi]
     · simp only [a,if_neg hi]
       exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
   have hOρ:∀ y∈Metric.ball (0:Fin m→ℝ) ρ,‖y‖≤ρ:=fun y hy=>
     (mem_ball_zero_iff.1 hy).le
   refine K112 p L (Metric.isOpen_ball (x:=(0:Fin m→ℝ)) (ε:=ρ))
     (isCompact_closedBall (0:Fin m→ℝ) (3/4*ρ))
     (Metric.closedBall_subset_ball (by linarith)) a (hG'o.union hTo) hGo (Set.union_subset hG'G hTG)
     ?_ ?_ ?_ ?_ ?_
   · intro x hx hx'
     have h1:β x≠0:=by
       intro h1
       refine hx' (Or.inl ?_)
       simp only [hG,hG',Set.mem_setOf_eq] at hx ⊢
       rwa [h1,add_zero] at hx
     obtain ⟨y,hy,h2⟩:=hβ0 x h1
     exact ⟨y,mem_closedBall_zero_iff.2 hy,h2⟩
   · intro y hy s hs
     exact htgt _ ((hnorm _ _ (hshr y (fun i=>1+s*a i) (hσ s hs).1 (hσ s hs).2).2.2).trans (hOρ y hy))
   · intro y hy hyG s hs
     obtain ⟨h1,h2,h3⟩:=hshr y (fun i=>1+s*a i) (hσ s hs).1 (hσ s hs).2
     have h4:=hβm y (fun i=>1+s*a i) (hOρ y hy) (hσ s hs).1
     change lin p L ((fun i=>1+s*a i)*y)∈G
     rw [hinG _ ((hnorm _ _ h3).trans (hOρ y hy)),h1]
     rw [hinG y (hOρ y hy)] at hyG
     have h5:=mul_le_mul_of_nonneg_left h4 hδ0.le
     linarith
   · intro y hy hyG s hs
     exact hyG.imp (hG's y (fun i=>1+s*a i) (hOρ y hy) (hσ s hs).1 (hσ s hs).2)
       (hTs y (fun i=>1+s*a i) (hOρ y hy) (hσ s hs).1 (hσ s hs).2)
   · intro y hy _
     have hs1:(1:ℝ)∈Set.Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
     have hσ1:=hσ 1 hs1
     simp only [one_mul] at hσ1
     obtain ⟨h1,h2,h3⟩:=hshr y (fun i=>1+a i) hσ1.1 hσ1.2
     have hzI:∀ i∉I,((fun i=>1+a i)*y) i=0:=by
       intro i hi
       simp [a,hi]
     change lin p L ((fun i=>1+a i)*y)∈G'∪T
     by_cases h4:∃ i∈I,r₁≤|y i|
     · obtain ⟨i,hi,h5⟩:=h4
       left
       rw [hinG' _ ((hnorm _ _ h3).trans (hOρ y hy)),h1]
       have h6:N ((fun i=>1+a i)*y)=0:=
         Finset.sum_eq_zero fun j hj=>by rw [hzI j (Finset.mem_compl.1 hj)]; ring
       have h7:r₁^2≤P y:=K81 I y (by linarith) hi h5
       have h8:0≤ m*ε^2:=by positivity
       rw [h6]
       linarith
     · right
       refine ⟨_,⟨fun i hi=>?_,fun i hi=>?_⟩,rfl⟩
       · refine (h3 i).trans_lt ?_
         by_contra hcon
         exact h4 ⟨i,hi,not_lt.1 hcon⟩
       · rw [hzI i hi,abs_zero]
         exact hε0
 have h4:=relFin_trans (hG'o) (hG'o.union hT'o) (hG'o.union hTo) Set.subset_union_left
   (Set.union_subset_union_right _ hT'T) step1 step2
 have h5:=relFin_trans (hG'o) (hG'o.union hTo) hGo Set.subset_union_left
   (Set.union_subset hG'G hTG) h4 step3
 simpa using h5
end b4crit2
end KD
namespace KD
section b4reg
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
set_option maxHeartbeats 4000000 in
theorem b4_reg (h:SmoothFun m M) {q:M} (hq:oneAt (dfun h) q≠0):∃ W∈nhds q,
   ∀ ψ:SmoothFun m M,(∀ x,0≤ψ.1 x∧ψ.1 x≤1)→∃ ψ':SmoothFun m M,
     (∀ x,ψ.1 x≤ψ'.1 x∧ψ'.1 x≤1)∧(∀ x∈W,ψ'.1 x=1)∧∃ ε₀:ℝ,0<ε₀∧
     ∀ t₀ t₁:ℝ,t₀<t₁→t₁-t₀<ε₀→RelFin m {x | h.1 x<t₀+(t₁-t₀)*ψ.1 x}
       {x | h.1 x<t₀+(t₁-t₀)*ψ'.1 x} 0:=by
 set e:=chartAt (Fin m→ℝ) q with he
 have hqs:q∈e.source:=mem_chart_source _ q
 have hct:e q∈e.target:=e.map_source hqs
 set c:=e q with hc
 have hcq:e.symm c=q:=e.left_inv hqs
 have h0:fderiv ℝ (K1 h q) c≠0:=fun h1=>hq (by
   rw [←K6 h q hct,←he,hcq] at h1
   exact h1)
 have hdif:∀ (φ:SmoothFun m M) z,z∈e.target→
     HasFDerivAt (K1 φ q) (fderiv ℝ (K1 φ q) z) z:=fun φ z hz=>
   ((J18 φ q hz).differentiableAt (by simp)).hasFDerivAt
 have hdc:∀ (φ:SmoothFun m M) z,z∈e.target→ ContinuousAt (fderiv ℝ (K1 φ q)) z:=fun φ z hz=>by
   have h1:ContDiffAt ℝ 1 (fderiv ℝ (K1 φ q)) z:=(J18 φ q hz).fderiv_right (by norm_cast)
   exact h1.continuousAt
 obtain ⟨w,hw⟩:∃ w,fderiv ℝ (K1 h q) c w = -2:=by
   obtain ⟨u,hu⟩:∃ u,fderiv ℝ (K1 h q) c u≠0:=by
     by_contra hcon
     push Not at hcon
     exact h0 (ContinuousLinearMap.ext hcon)
   refine ⟨(-2/fderiv ℝ (K1 h q) c u)•u,?_⟩
   rw [_root_.map_smul,smul_eq_mul,div_mul_cancel₀ _ hu]
 have hev:∀ᶠ z in nhds c,z∈e.target∧fderiv ℝ (K1 h q) z w < -1:=by
   refine Filter.Eventually.and (e.open_target.mem_nhds hct) ?_
   have h1:ContinuousAt (fun z=>fderiv ℝ (K1 h q) z w) c:=
     (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp (hdc h c hct)
   exact h1.eventually (Iio_mem_nhds (by change fderiv ℝ (K1 h q) c w < -1; rw [hw]; norm_num))
 obtain ⟨R,hR,hR1⟩:=Metric.eventually_nhds_iff.1 hev
 set r:=R/2 with hr
 have hr0:0< r:=by positivity
 have hrt:∀ z,dist z c≤ r→z∈e.target∧fderiv ℝ (K1 h q) z w < -1:=fun z hz=>
   hR1 (by linarith)
 set T:=r/(4*(‖w‖+1)) with hT
 have hT0:0<T:=by positivity
 set v:=T•w with hv
 have hvn:‖v‖≤ r/4:=by
   rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos hT0]
   have h1:T*(‖w‖+1)=r/4:=by rw [hT]; field_simp
   nlinarith [norm_nonneg w]
 have hzs:∀ z∈Metric.ball c (r/2),∀ s∈Set.Icc (0:ℝ) 1,dist (z+s•v) c≤ r:=by
   intro z hz s hs
   have h1:dist (z+s•v) z≤ r/4:=by
     rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
     exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hvn
   have h2:=Metric.mem_ball.1 hz
   linarith [dist_triangle (z+s•v) z c]
 have hder:∀ (φ:SmoothFun m M),∀ z∈Metric.ball c (r/2),∀ s∈Set.Icc (0:ℝ) 1,
     HasDerivAt (fun s:ℝ=>K1 φ q (z+s•v)) (fderiv ℝ (K1 φ q) (z+s•v) v) s:=by
   intro φ z hz s hs
   have h1:HasDerivAt (fun s:ℝ=>z+s•v) v s:=by
     simpa using ((hasDerivAt_id s).smul_const v).const_add z
   exact (hdif φ _ (hrt _ (hzs z hz s hs)).1).comp_hasDerivAt s h1
 have hdec:∀ z∈Metric.ball c (r/2),∀ s∈Set.Icc (0:ℝ) 1,
     K1 h q (z+s•v)≤K1 h q z-T*s:=by
   intro z hz s hs
   have h1:=Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0:ℝ) 1)
     (f:=fun s:ℝ=>K1 h q (z+s•v)) (C := -T)
     (fun s hs=>(hder h z hz s hs).continuousAt.continuousWithinAt)
     (fun s hs=>(hder h z hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
     (fun s hs=>by
       rw [(hder h z hz s (interior_subset hs)).deriv,hv,_root_.map_smul,smul_eq_mul]
       have:=(hrt _ (hzs z hz s (interior_subset hs))).2
       rw [hv] at this
       nlinarith) 0 ⟨le_rfl,zero_le_one⟩ s hs hs.1
   simp only [zero_smul,add_zero,sub_zero] at h1
   linarith
 have hlip:∀ φ:SmoothFun m M,∃ C:ℝ,0≤C∧∀ z∈Metric.ball c (r/2),
     ∀ s∈Set.Icc (0:ℝ) 1,K1 φ q z≤K1 φ q (z+s•v)+C*s:=by
   intro φ
   obtain ⟨C₀,hC₀⟩:=(isCompact_closedBall c r).exists_bound_of_continuousOn
     (f:=fderiv ℝ (K1 φ q)) (fun z hz=>(hdc φ z (hrt z hz).1).continuousWithinAt)
   have hC₀0:0≤C₀:=(norm_nonneg _).trans (hC₀ c (Metric.mem_closedBall_self hr0.le))
   refine ⟨C₀*‖v‖,by positivity,fun z hz s hs=>?_⟩
   have h1:=Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0:ℝ) 1)
     (f:=fun s:ℝ=>K1 φ q (z+s•v)) (C := -(C₀*‖v‖))
     (fun s hs=>(hder φ z hz s hs).continuousAt.continuousWithinAt)
     (fun s hs=>(hder φ z hz s (interior_subset hs)).differentiableAt.differentiableWithinAt)
     (fun s hs=>by
       rw [(hder φ z hz s (interior_subset hs)).deriv]
       have h2:=(fderiv ℝ (K1 φ q) (z+s•v)).le_opNorm v
       have h3:=mul_le_mul_of_nonneg_right (hC₀ _ (Metric.mem_closedBall.2
         (hzs z hz s (interior_subset hs)))) (norm_nonneg v)
       exact neg_le_of_abs_le (h2.trans h3)) 0 ⟨le_rfl,zero_le_one⟩ s hs hs.1
   simp only [zero_smul,add_zero,sub_zero] at h1
   linarith
 let b:ContDiffBump c:=⟨r/8,r/4,by positivity,by linarith⟩
 have hKO:Metric.closedBall c (r/4)⊆Metric.ball c (r/2):=
   Metric.closedBall_subset_ball (by linarith)
 have hKt:Metric.closedBall c (r/4)⊆e.target:=fun z hz=>
   (hrt z ((Metric.mem_closedBall.1 hz).trans (by linarith))).1
 obtain ⟨χ,hχ,hχ0⟩:=K55 (⟨fun _=>0,contMDiff_const⟩:SmoothFun m M) q
   (isCompact_closedBall c (r/4)) hKt (g:=b) b.contDiff.contDiffOn (fun z _ hz=>
     b.zero_of_le_dist (le_of_lt (by simpa using hz)))
 have hχoff:∀ x,x∉e.symm '' Metric.closedBall c (r/4)→χ.1 x=0:=fun x hx=>
   (hχ0 x hx).eq_of_nhds
 have hχ01:∀ x,0≤χ.1 x∧χ.1 x≤1:=by
   intro x
   by_cases hx:x∈e.symm '' Metric.closedBall c (r/4)
   · obtain ⟨z,hz,rfl⟩:=hx
     have h1:χ.1 (e.symm z)=b z:=hχ z (hKt hz)
     rw [h1]
     exact ⟨b.nonneg,b.le_one⟩
   · rw [hχoff x hx]
     exact ⟨le_rfl,zero_le_one⟩
 refine ⟨e.symm '' Metric.closedBall c (r/8),?_,fun ψ hψ=>?_⟩
 · filter_upwards [e.open_source.mem_nhds hqs,(e.continuousAt hqs).preimage_mem_nhds
     (Metric.closedBall_mem_nhds _ (show 0< r/8 by positivity))] with x hx hx2
   exact ⟨e x,hx2,e.left_inv hx⟩
 let ψ':SmoothFun m M:=⟨fun x=>ψ.1 x+(1-ψ.1 x)*χ.1 x,
   ψ.2.add ((contMDiff_const.sub ψ.2).mul χ.2)⟩
 have hψ':∀ x,ψ'.1 x=ψ.1 x+(1-ψ.1 x)*χ.1 x:=fun x=>rfl
 have hle:∀ x,ψ.1 x≤ψ'.1 x∧ψ'.1 x≤1:=by
   intro x
   rw [hψ']
   have h1:=hψ x
   have h2:=hχ01 x
   constructor <;> nlinarith
 obtain ⟨C₁,hC₁,hl₁⟩:=hlip ψ
 obtain ⟨C₂,hC₂,hl₂⟩:=hlip ψ'
 refine ⟨ψ',hle,?_,T/(C₁+C₂+1),by positivity,fun t₀ t₁ ht hδ=>?_⟩
 · rintro _ ⟨z,hz,rfl⟩
   have h1:χ.1 (e.symm z)=b z:=hχ z (hKt (Metric.closedBall_subset_closedBall (by linarith) hz))
   rw [hψ',h1,b.one_of_mem_closedBall hz]
   ring
 set δ:=t₁-t₀ with hδd
 have hδ0:0<δ:=by rw [hδd]; linarith
 rw [lt_div_iff₀ (by positivity)] at hδ
 have hd1:δ*C₁≤T:=by nlinarith [mul_nonneg hδ0.le hC₂,mul_nonneg hδ0.le hC₁]
 have hd2:δ*C₂≤T:=by nlinarith [mul_nonneg hδ0.le hC₂,mul_nonneg hδ0.le hC₁]
 have hd3:δ≤T:=by nlinarith [mul_nonneg hδ0.le hC₂,mul_nonneg hδ0.le hC₁]
 have hop:∀ φ:SmoothFun m M,IsOpen {x | h.1 x<t₀+δ*φ.1 x}:=fun φ=>
   isOpen_lt h.2.continuous (continuous_const.add (continuous_const.mul φ.2.continuous))
 have hstay:∀ (φ:SmoothFun m M) (C:ℝ),δ*C≤T→(∀ z∈Metric.ball c (r/2),
     ∀ s∈Set.Icc (0:ℝ) 1,K1 φ q z≤K1 φ q (z+s•v)+C*s)→
     ∀ z∈Metric.ball c (r/2),e.symm z∈{x | h.1 x<t₀+δ*φ.1 x}→
     ∀ s∈Set.Icc (0:ℝ) 1,e.symm (z+s•v)∈{x | h.1 x<t₀+δ*φ.1 x}:=by
   intro φ C hC hl z hz hzG s hs
   have h1:K1 h q z<t₀+δ*K1 φ q z:=hzG
   change K1 h q (z+s•v)<t₀+δ*K1 φ q (z+s•v)
   have h2:=hdec z hz s hs
   have h3:=mul_le_mul_of_nonneg_left (hl z hz s hs) hδ0.le
   have h4:=mul_le_mul_of_nonneg_right hC hs.1
   nlinarith
 refine rel_acyclic q (O:=Metric.ball c (r/2)) (K:=Metric.closedBall c (r/4))
   Metric.isOpen_ball (isCompact_closedBall _ _) hKO 0 v (hop ψ) (hop ψ') ?_ ?_ ?_ ?_ ?_ ?_
 · intro x hx
   simp only [Set.mem_setOf_eq] at hx ⊢
   have:=mul_le_mul_of_nonneg_left (hle x).1 hδ0.le
   linarith
 · intro x hx hx'
   have h1:x∈e.symm '' Metric.closedBall c (r/4):=by
     by_contra h1
     refine hx' ?_
     simp only [Set.mem_setOf_eq] at hx ⊢
     rwa [hψ',hχoff x h1,mul_zero,add_zero] at hx
   obtain ⟨z,hz,rfl⟩:=h1
   exact ⟨e.map_target (hKt hz),by rw [←he,e.right_inv (hKt hz)]; exact hz⟩
 · intro z hz s hs
   rw [ContinuousLinearMap.zero_apply,zero_add]
   exact (hrt _ (hzs z hz s hs)).1
 · intro z hz hzG s hs
   rw [ContinuousLinearMap.zero_apply,zero_add]
   exact hstay ψ' C₂ hd2 hl₂ z hz hzG s hs
 · intro z hz hzG s hs
   rw [ContinuousLinearMap.zero_apply,zero_add]
   exact hstay ψ C₁ hd1 hl₁ z hz hzG s hs
 · intro z hz hzG
   rw [ContinuousLinearMap.zero_apply,zero_add]
   have h1:K1 h q z<t₀+δ*K1 ψ' q z:=hzG
   have h2:=hdec z hz 1 ⟨zero_le_one,le_rfl⟩
   rw [one_smul] at h2
   change K1 h q (z+v)<t₀+δ*K1 ψ q (z+v)
   have h3:K1 ψ' q z≤1:=(hle _).2
   have h4:0≤K1 ψ q (z+v):=(hψ _).1
   have h5:=mul_le_mul_of_nonneg_left h3 hδ0.le
   have h6:=mul_nonneg hδ0.le h4
   linarith
set_option maxHeartbeats 4000000 in
theorem b4_reg_all (h:SmoothFun m M) {N:Set M} (hN:IsCompact N)
   (hreg:∀ x∈N,oneAt (dfun h) x≠0) (ψ:SmoothFun m M) (hψ:∀ x,0≤ψ.1 x∧ψ.1 x≤1):
   ∃ ψ':SmoothFun m M,(∀ x,ψ.1 x≤ψ'.1 x∧ψ'.1 x≤1)∧(∀ x∈N,ψ'.1 x=1)∧
     ∃ ε₀:ℝ,0<ε₀∧∀ t₀ t₁:ℝ,t₀<t₁→t₁-t₀<ε₀→
       RelFin m {x | h.1 x<t₀+(t₁-t₀)*ψ.1 x} {x | h.1 x<t₀+(t₁-t₀)*ψ'.1 x} 0:=by
 have hop:∀ (φ:SmoothFun m M) (t₀ δ:ℝ),IsOpen {x | h.1 x<t₀+δ*φ.1 x}:=fun φ t₀ δ=>
   isOpen_lt h.2.continuous (continuous_const.add (continuous_const.mul φ.2.continuous))
 have key:=hN.induction_on (p:=fun s=>∀ ψ:SmoothFun m M,(∀ x,0≤ψ.1 x∧ψ.1 x≤1)→
   ∃ ψ':SmoothFun m M,(∀ x,ψ.1 x≤ψ'.1 x∧ψ'.1 x≤1)∧(∀ x∈s,ψ'.1 x=1)∧
     ∃ ε₀:ℝ,0<ε₀∧∀ t₀ t₁:ℝ,t₀<t₁→t₁-t₀<ε₀→
       RelFin m {x | h.1 x<t₀+(t₁-t₀)*ψ.1 x} {x | h.1 x<t₀+(t₁-t₀)*ψ'.1 x} 0)
   (fun ψ hψ=>⟨ψ,fun x=>⟨le_rfl,(hψ x).2⟩,fun x hx=>absurd hx (Set.notMem_empty x),1,
     one_pos,fun t₀ t₁ _ _=>relFin_self _⟩)
   (fun s t hst ht ψ hψ=>by
     obtain ⟨ψ',h1,h2,h3⟩:=ht ψ hψ
     exact ⟨ψ',h1,fun x hx=>h2 x (hst hx),h3⟩)
   (fun s t hs ht ψ hψ=>by
     obtain ⟨ψ₁,h1,h2,ε₁,h3,h4⟩:=hs ψ hψ
     obtain ⟨ψ₂,g1,g2,ε₂,g3,g4⟩:=ht ψ₁ fun x=>⟨(hψ x).1.trans (h1 x).1,(h1 x).2⟩
     refine ⟨ψ₂,fun x=>⟨(h1 x).1.trans (g1 x).1,(g1 x).2⟩,?_,min ε₁ ε₂,lt_min h3 g3,?_⟩
     · rintro x (hx | hx)
       · exact le_antisymm (g1 x).2 (by rw [←h2 x hx]; exact (g1 x).1)
       · exact g2 x hx
     · intro t₀ t₁ ht hδ
       have hδ0:0≤t₁-t₀:=by linarith
       have h5:=relFin_trans (hop ψ t₀ (t₁-t₀)) (hop ψ₁ t₀ (t₁-t₀)) (hop ψ₂ t₀ (t₁-t₀))
         (fun x hx=>by
           have:=mul_le_mul_of_nonneg_left (h1 x).1 hδ0
           simp only [Set.mem_setOf_eq] at hx ⊢
           linarith)
         (fun x hx=>by
           have:=mul_le_mul_of_nonneg_left (g1 x).1 hδ0
           simp only [Set.mem_setOf_eq] at hx ⊢
           linarith)
         (h4 t₀ t₁ ht (hδ.trans_le (min_le_left _ _))) (g4 t₀ t₁ ht (hδ.trans_le (min_le_right _ _)))
       rwa [add_zero] at h5)
   (fun x hx=>by
     obtain ⟨W,hW,h1⟩:=b4_reg h (hreg x hx)
     exact ⟨W,mem_nhdsWithin_of_mem_nhds hW,h1⟩)
 exact key ψ hψ
end b4reg
end KD
namespace KD
section b4loc
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
set_option maxHeartbeats 4000000 in
theorem K149 (D:MorseDat m M) {p:M} (hp:p∈D.S):∃ β:SmoothFun m M,
   (∀ x,0≤β.1 x∧β.1 x≤1)∧
   (∀ x,β.1 x≠0→∃ y:Fin m→ℝ,‖y‖≤3/4*D.ρ∧x=lin p (D.L p) y)∧
   (∀ y:Fin m→ℝ,‖y‖≤D.ρ/2→β.1 (lin p (D.L p) y)=1)∧
   (∀ y s:Fin m→ℝ,‖y‖≤D.ρ→(∀ i,0≤ s i∧s i≤1)→
     β.1 (lin p (D.L p) y)≤β.1 (lin p (D.L p) (s*y))):=by
 have hρ:=D.hρ
 set ρ:=D.ρ with hρd
 set L:=D.L p with hL
 set c:=chartAt (Fin m→ℝ) p p with hc
 let χ:ℝ→ℝ:=fun t=>Real.smoothTransition ((9/16*ρ^2-t^2)/(5/16*ρ^2))
 have hpos:0<5/16*ρ^2:=by positivity
 have hχs:ContDiff ℝ ∞ χ:=
   Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
 have hχ1:∀ t,|t|≤ρ/2→χ t=1:=by
   intro t ht
   refine Real.smoothTransition.one_of_one_le ?_
   rw [le_div_iff₀ hpos]
   have h1:t^2≤(ρ/2)^2:=sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
   nlinarith
 have hχ0:∀ t,3/4*ρ≤|t|→χ t=0:=by
   intro t ht
   refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hpos.le)
   have h1:(3/4*ρ)^2≤|t|^2:=pow_le_pow_left₀ (by positivity) ht 2
   rw [sq_abs] at h1
   nlinarith
 have hχm:∀ s t,0≤ s→s≤1→χ t≤χ (s*t):=by
   intro s t h0 h1
   refine Real.smoothTransition.monotone (div_le_div_of_nonneg_right ?_ hpos.le)
   have h2:(s*t)^2≤t^2:=by
     rw [mul_pow]
     exact mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ h0 h1)
   linarith
 let B:(Fin m→ℝ)→ℝ:=fun y=>∏ i,χ (y i)
 have hBs:ContDiff ℝ ∞ B:=contDiff_prod fun i _=>hχs.comp (contDiff_apply ℝ ℝ i)
 have hB01:∀ y,0≤B y∧B y≤1:=fun y=>
   ⟨Finset.prod_nonneg fun i _=>Real.smoothTransition.nonneg _,
     Finset.prod_le_one (fun i _=>Real.smoothTransition.nonneg _) fun i _=>Real.smoothTransition.le_one _⟩
 have hB0:∀ y:Fin m→ℝ,3/4*ρ<‖y‖→B y=0:=by
   intro y hy
   obtain ⟨i,hi⟩:∃ i,3/4*ρ < |y i|:=by
     by_contra hcon
     push Not at hcon
     exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).2 hcon) (not_le.2 hy)
   exact Finset.prod_eq_zero (Finset.mem_univ i) (hχ0 _ hi.le)
 have hKt:(fun y=>c+L y) '' Metric.closedBall 0 (3/4*ρ)⊆(chartAt (Fin m→ℝ) p).target:=by
   rintro _ ⟨y,hy,rfl⟩
   exact D.tgt p hp y ((mem_closedBall_zero_iff.1 hy).trans (by linarith))
 obtain ⟨β,h1,h2⟩:=K55 (⟨fun _=>0,contMDiff_const⟩:SmoothFun m M) p
   ((isCompact_closedBall (0:Fin m→ℝ) (3/4*ρ)).image (continuous_const.add L.continuous)) hKt
   (g:=fun z=>B (L.symm (z-c)))
   (hBs.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn (fun z _ hz=>by
     refine hB0 _ ?_
     by_contra hcon
     exact hz ⟨L.symm (z-c),mem_closedBall_zero_iff.2 (not_lt.1 hcon),by
       change c+L (L.symm (z-c))=z
       rw [L.apply_symm_apply,add_sub_cancel]⟩)
 have h3:∀ y:Fin m→ℝ,‖y‖≤ρ→β.1 (lin p L y)=B y:=by
   intro y hy
   have h4:=h1 _ (D.tgt p hp y hy)
   rw [←hc,←hL,add_sub_cancel_left,L.symm_apply_apply] at h4
   exact h4
 have h5:∀ x,β.1 x≠0→∃ y:Fin m→ℝ,‖y‖≤3/4*ρ∧x=lin p L y:=by
   intro x hx
   by_contra hcon
   refine hx ((h2 x ?_).eq_of_nhds)
   rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
   exact hcon ⟨y,mem_closedBall_zero_iff.1 hy,rfl⟩
 refine ⟨β,fun x=>?_,h5,fun y hy=>?_,fun y s hy hs=>?_⟩
 · by_cases hx:β.1 x=0
   · rw [hx]; exact ⟨le_rfl,zero_le_one⟩
   · obtain ⟨y,hy,rfl⟩:=h5 x hx
     rw [h3 y (by linarith)]
     exact hB01 y
 · rw [h3 y (by linarith)]
   exact Finset.prod_eq_one fun i _=>hχ1 _ ((norm_le_pi_norm y i).trans hy)
 · have h6:‖s*y‖≤ρ:=(pi_norm_le_iff_of_nonneg hρ.le).2 fun i=>by
     rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hs i).1]
     exact (mul_le_of_le_one_left (norm_nonneg _) (hs i).2).trans ((norm_le_pi_norm y i).trans hy)
   rw [h3 y hy,h3 _ h6]
   exact Finset.prod_le_prod (fun i _=>Real.smoothTransition.nonneg _)
     fun i _=>hχm (s i) (y i) (hs i).1 (hs i).2
noncomputable def K132 (D:MorseDat m M) {r:ℝ} (hr:0< r) (hrρ:r≤D.ρ):MorseDat m M where
 h:=D.h
 S:=D.S
 crit:=D.crit
 L:=D.L
 I:=D.I
 ρ:=r
 hρ:=hr
 tgt:=fun p hp y hy=>D.tgt p hp y (hy.trans hrρ)
 quad:=fun p hp y hy=>D.quad p hp y (hy.trans hrρ)
 sgn:=D.sgn
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M] in
theorem K67 (p:M) (L:(Fin m→ℝ) ≃L[ℝ] (Fin m→ℝ)):
   Filter.Tendsto (lin p L) (nhds 0) (nhds p):=by
 have h1:Continuous fun y=>chartAt (Fin m→ℝ) p p+L y:=continuous_const.add L.continuous
 have h2:Filter.Tendsto (fun y=>chartAt (Fin m→ℝ) p p+L y) (nhds 0)
     (nhds (chartAt (Fin m→ℝ) p p)):=by simpa using h1.tendsto 0
 have h3:=((chartAt (Fin m→ℝ) p).continuousAt_symm (mem_chart_target _ p)).tendsto
 rw [(chartAt (Fin m→ℝ) p).left_inv (mem_chart_source _ p)] at h3
 exact h3.comp h2
omit [SecondCountableTopology M] [CompactSpace M] in
theorem K82 (D:MorseDat m M) (U:M→Set M) (hU:∀ p∈D.S,U p∈nhds p):
   ∃ r:ℝ,0< r∧r≤D.ρ∧∀ p∈D.S,∀ y:Fin m→ℝ,‖y‖≤ r→lin p (D.L p) y∈U p:=by
 have hev:∀ᶠ y in nhds (0:Fin m→ℝ),∀ p∈D.S,lin p (D.L p) y∈U p:=
   (Filter.eventually_all_finset D.S).2 fun p hp=>(K67 p (D.L p)).eventually (hU p hp)
 obtain ⟨r,hr,h1⟩:=Metric.eventually_nhds_iff.1 hev
 refine ⟨min (r/2) D.ρ,lt_min (by positivity) D.hρ,min_le_right _ _,fun p hp y hy=>h1 ?_ p hp⟩
 rw [dist_zero_right]
 have:=hy.trans (min_le_left _ _)
 linarith
def K68 (D:MorseDat m M):Prop:=∀ p∈D.S,∀ q∈D.S,p≠q→∀ y z:Fin m→ℝ,
 ‖y‖≤D.ρ→‖z‖≤D.ρ→lin p (D.L p) y≠lin q (D.L q) z
theorem K77 (D:MorseDat m M):∃ D':MorseDat m M,D'.h=D.h∧D'.S=D.S∧
   D'.I=D.I∧K68 D':=by
 obtain ⟨U,hU,hd⟩:=D.S.finite_toSet.t2_separation
 obtain ⟨r,hr,hrρ,h1⟩:=K82 D U fun p _=>(hU p).2.mem_nhds (hU p).1
 refine ⟨K132 D hr hrρ,rfl,rfl,rfl,fun p hp q hq hpq y z hy hz he=>?_⟩
 have h2:lin p (D.L p) y∈U p:=h1 p hp y hy
 have h3:lin q (D.L q) z∈U q:=h1 q hq z hz
 have he':lin p (D.L p) y=lin q (D.L q) z:=he
 rw [he'] at h2
 exact Set.disjoint_left.1 (show Disjoint (U p) (U q) from hd hp hq hpq) h2 h3
end b4loc
end KD
namespace KD
section b4glob
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
set_option maxHeartbeats 4000000 in
open Classical in
theorem b4_local (D:MorseDat m M) (hd:K68 D) (t:ℝ):∃ ε:ℝ,0<ε∧
   (∀ p∈D.S,|D.h.1 p-t|<ε→D.h.1 p=t)∧
   ∀ t₀ t₁:ℝ,t₀<t₁→|t₀-t|<ε→|t₁-t|<ε→
     (∀ p∈D.S,D.h.1 p=t→t₀<t∧t<t₁)→
     RelFin m {x | D.h.1 x<t₀} {x | D.h.1 x<t₁}
       (∑ p∈D.S.filter (fun p=>t₀<D.h.1 p∧D.h.1 p<t₁),(-1:ℤ)^(D.I p).card):=by
 have hρ:=D.hρ
 have hhc:Continuous D.h.1:=D.h.2.continuous
 have hb:∀ p,∃ β:SmoothFun m M,p∈D.S→(∀ x,0≤β.1 x∧β.1 x≤1)∧
     (∀ x,β.1 x≠0→∃ y:Fin m→ℝ,‖y‖≤3/4*D.ρ∧x=lin p (D.L p) y)∧
     (∀ y:Fin m→ℝ,‖y‖≤D.ρ/2→β.1 (lin p (D.L p) y)=1)∧
     (∀ y s:Fin m→ℝ,‖y‖≤D.ρ→(∀ i,0≤ s i∧s i≤1)→
       β.1 (lin p (D.L p) y)≤β.1 (lin p (D.L p) (s*y))):=by
   intro p
   by_cases hp:p∈D.S
   · obtain ⟨β,h⟩:=K149 D hp
     exact ⟨β,fun _=>h⟩
   · exact ⟨⟨fun _=>0,contMDiff_const⟩,fun h=>absurd h hp⟩
 choose β hβ using hb
 have hbox:∀ p∈D.S,∀ q∈D.S,p≠q→∀ y:Fin m→ℝ,‖y‖≤D.ρ→
     (β q).1 (lin p (D.L p) y)=0:=by
   intro p hp q hq hpq y hy
   by_contra hcon
   obtain ⟨z,hz,h1⟩:=(hβ q hq).2.1 _ hcon
   exact hd p hp q hq hpq y z hy (by linarith) h1
 let ψ:Finset M→SmoothFun m M:=fun S'=>
   ⟨fun x=>∑ p∈S',(β p).1 x,contMDiff_finsetSum fun p _=>(β p).2⟩
 have hψ:∀ S' x,(ψ S').1 x=∑ p∈S',(β p).1 x:=fun _ _=>rfl
 have h01:∀ S'⊆D.S,∀ x,0≤(ψ S').1 x∧(ψ S').1 x≤1:=by
   intro S' hS' x
   rw [hψ]
   refine ⟨Finset.sum_nonneg fun p hp=>((hβ p (hS' hp)).1 x).1,?_⟩
   by_cases h1:∃ q∈S',(β q).1 x≠0
   · obtain ⟨q,hq,h2⟩:=h1
     obtain ⟨y,hy,rfl⟩:=(hβ q (hS' hq)).2.1 _ h2
     rw [Finset.sum_eq_single q (fun p hp hpq=>hbox q (hS' hq) p (hS' hp) (Ne.symm hpq) y (by linarith))
       (fun h=>absurd hq h)]
     exact ((hβ q (hS' hq)).1 _).2
   · push Not at h1
     rw [Finset.sum_eq_zero h1]
     exact zero_le_one
 set Sc:=D.S.filter (fun p=>D.h.1 p=t) with hSc
 have hScS:Sc⊆D.S:=Finset.filter_subset _ _
 set κ:ℝ:=(8*(2*m+1))^2 with hκ
 have hκ0:0<κ:=by positivity
 have hop:∀ (φ:SmoothFun m M) (t₀ δ:ℝ),IsOpen {x | D.h.1 x<t₀+δ*φ.1 x}:=fun φ t₀ δ=>
   isOpen_lt hhc (continuous_const.add (continuous_const.mul φ.2.continuous))
 have hop0:∀ t₀,IsOpen {x | D.h.1 x<t₀}:=fun t₀=>isOpen_lt hhc continuous_const
 have hcrit:∀ t₀ t₁:ℝ,t₀<t₁→κ*(t-t₀)≤D.ρ^2→
     (∀ p∈D.S,D.h.1 p=t→t₀<t∧t<t₁)→∀ S':Finset M,S'⊆Sc→
     RelFin m {x | D.h.1 x<t₀} {x | D.h.1 x<t₀+(t₁-t₀)*(ψ S').1 x}
       (∑ p∈S',(-1:ℤ)^(D.I p).card):=by
   intro t₀ t₁ ht hsm hcr S'
   induction S' using Finset.induction_on with
   | empty=>
     intro _
     have h1:{x | D.h.1 x<t₀+(t₁-t₀)*(ψ ∅).1 x}={x | D.h.1 x<t₀}:=by
       ext x
       simp [hψ]
     rw [h1,Finset.sum_empty]
     exact relFin_self _
   | insert p S' hpS' ih=>
     intro hsub
     have hS':S'⊆Sc:=(Finset.subset_insert p S').trans hsub
     have hpc:p∈Sc:=hsub (Finset.mem_insert_self p S')
     have hp:p∈D.S:=hScS hpc
     have hpt:D.h.1 p=t:=(Finset.mem_filter.1 hpc).2
     obtain ⟨b1,b2,b3,b4⟩:=hβ p hp
     have h1:=b4_crit_step D hp (ψ:=(ψ S').1) (β:=(β p).1) (ψ S').2.continuous
       (β p).2.continuous (t₀:=t₀) (t₁:=t₁) (by rw [hpt]; exact (hcr p hp hpt).1)
       (by rw [hpt]; exact (hcr p hp hpt).2) (by rw [hpt]; exact hsm)
       (fun y hy=>Finset.sum_eq_zero fun q hq=>hbox p hp q (hScS (hS' hq))
         (fun h=>hpS' (h ▸ hq)) y hy) b2 b3 (fun x=>(b1 x).1) b4
     have h2:{x | D.h.1 x<t₀+(t₁-t₀)*((ψ S').1 x+(β p).1 x)}=
         {x | D.h.1 x<t₀+(t₁-t₀)*(ψ (insert p S')).1 x}:=by
       ext x
       simp only [Set.mem_setOf_eq]
       rw [hψ,hψ,Finset.sum_insert hpS',add_comm (∑ p∈S',(β p).1 x)]
     rw [h2] at h1
     have hδ0:0≤t₁-t₀:=by linarith
     have h3:=relFin_trans (hop0 t₀) (hop (ψ S') t₀ (t₁-t₀)) (hop (ψ (insert p S')) t₀ (t₁-t₀))
       (fun x hx=>by
         have:=mul_nonneg hδ0 (h01 S' (hS'.trans hScS) x).1
         simp only [Set.mem_setOf_eq] at hx ⊢
         linarith)
       (fun x hx=>by
         have h4:(ψ S').1 x≤(ψ (insert p S')).1 x:=by
           rw [hψ,hψ,Finset.sum_insert hpS']
           linarith [(b1 x).1]
         have:=mul_le_mul_of_nonneg_left h4 hδ0
         simp only [Set.mem_setOf_eq] at hx ⊢
         linarith) (ih hS') h1
     rwa [Finset.sum_insert hpS',add_comm]
 obtain ⟨ε',hε',hfar⟩:∃ ε':ℝ,0<ε'∧∀ p∈D.S,D.h.1 p≠t→ε' < |D.h.1 p-t|:=by
   have h1:∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),∀ p∈D.S,D.h.1 p≠t→ε < |D.h.1 p-t|:=by
     refine (Filter.eventually_all_finset D.S).2 fun p _=>?_
     by_cases h2:D.h.1 p=t
     · exact Filter.Eventually.of_forall fun ε h3=>absurd h2 h3
     · have h3:0 < |D.h.1 p-t|:=abs_pos.2 (sub_ne_zero.2 h2)
       have h4:∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),ε < |D.h.1 p-t|:=
         nhdsWithin_le_nhds (Iio_mem_nhds h3)
       exact h4.mono fun ε h5 _=>h5
   obtain ⟨ε',h2,h3⟩:=(h1.and self_mem_nhdsWithin).exists
   exact ⟨ε',h3,h2⟩
 set V:Set M:=⋃ p∈Sc,lin p (D.L p) '' Metric.ball 0 (D.ρ/2) with hV
 have hVo:IsOpen V:=isOpen_biUnion fun p hp=>K25 p (D.L p) Metric.isOpen_ball fun y hy=>
   D.tgt p (hScS hp) y ((mem_ball_zero_iff.1 hy).le.trans (by linarith))
 set N:Set M:={x | |D.h.1 x-t|≤ε'}∩Vᶜ with hN
 have hNc:IsCompact N:=
   ((isClosed_le (hhc.sub continuous_const).abs continuous_const).inter hVo.isClosed_compl).isCompact
 have hNr:∀ x∈N,oneAt (dfun D.h) x≠0:=by
   intro x hx h1
   have hxS:x∈D.S:=(D.crit x).2 h1
   have hxt:D.h.1 x=t:=by
     by_contra h2
     exact absurd hx.1 (not_le.2 (hfar x hxS h2))
   refine hx.2 (Set.mem_biUnion (Finset.mem_filter.2 ⟨hxS,hxt⟩) ⟨0,by simpa using hρ,?_⟩)
   rw [lin,_root_.map_zero,add_zero]
   exact (chartAt (Fin m→ℝ) x).left_inv (mem_chart_source _ x)
 obtain ⟨ψ',hψ'1,hψ'N,ε₀,hε₀,hreg⟩:=b4_reg_all D.h hNc hNr (ψ Sc) (h01 Sc hScS)
 refine ⟨min (min ε' (ε₀/2)) (D.ρ^2/κ),by positivity,?_,?_⟩
 · intro p hp h1
   by_contra h2
   exact absurd (h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (not_lt.2 (hfar p hp h2).le)
 · intro t₀ t₁ ht h₀ h₁ hcr
   have e1:min (min ε' (ε₀/2)) (D.ρ^2/κ)≤ε':=(min_le_left _ _).trans (min_le_left _ _)
   have e2:min (min ε' (ε₀/2)) (D.ρ^2/κ)≤ε₀/2:=(min_le_left _ _).trans (min_le_right _ _)
   have e3:min (min ε' (ε₀/2)) (D.ρ^2/κ)≤D.ρ^2/κ:=min_le_right _ _
   have f0:=abs_lt.1 h₀
   have f1:=abs_lt.1 h₁
   have hδ0:0≤t₁-t₀:=by linarith
   have hsm:κ*(t-t₀)≤D.ρ^2:=by
     have h2:t-t₀≤D.ρ^2/κ:=by linarith [f0.1]
     rw [le_div_iff₀ hκ0] at h2
     linarith
   have h2:=hcrit t₀ t₁ ht hsm hcr Sc subset_rfl
   have h3:=hreg t₀ t₁ ht (by linarith [f0.1,f1.2])
   have h4:=relFin_trans (hop0 t₀) (hop (ψ Sc) t₀ (t₁-t₀)) (hop ψ' t₀ (t₁-t₀))
     (fun x hx=>by
       have:=mul_nonneg hδ0 (h01 Sc hScS x).1
       simp only [Set.mem_setOf_eq] at hx ⊢
       linarith)
     (fun x hx=>by
       have:=mul_le_mul_of_nonneg_left (hψ'1 x).1 hδ0
       simp only [Set.mem_setOf_eq] at hx ⊢
       linarith) h2 h3
   have h5:{x | D.h.1 x<t₀+(t₁-t₀)*ψ'.1 x}={x | D.h.1 x<t₁}:=by
     ext x
     simp only [Set.mem_setOf_eq]
     have g1:=mul_nonneg hδ0 ((h01 Sc hScS x).1.trans (hψ'1 x).1)
     have g2:=mul_le_mul_of_nonneg_left (hψ'1 x).2 hδ0
     by_cases hx:|D.h.1 x-t|≤ε'
     · have h6:ψ'.1 x=1:=by
         by_cases hxV:x∈V
         · obtain ⟨p,hp,y,hy,rfl⟩:=Set.mem_iUnion₂.1 hxV
           have hpS:=hScS hp
           refine le_antisymm (hψ'1 _).2 (le_trans ?_ (hψ'1 _).1)
           rw [hψ,←(hβ p hpS).2.2.1 y (mem_ball_zero_iff.1 hy).le]
           exact Finset.single_le_sum (f:=fun q=>(β q).1 (lin p (D.L p) y))
             (fun q hq=>((hβ q (hScS hq)).1 _).1) hp
         · exact hψ'N x ⟨hx,hxV⟩
       rw [h6,mul_one,add_sub_cancel]
     · rcases lt_abs.1 (not_le.1 hx) with h6 | h6
       · constructor <;> intro h7 <;> linarith [f0.1,f1.2]
       · constructor <;> intro h7 <;> linarith [f0.1,f1.1]
   rw [h5,add_zero] at h4
   have h6:D.S.filter (fun p=>t₀<D.h.1 p∧D.h.1 p<t₁)=Sc:=by
     refine Finset.filter_congr fun p hp=>⟨fun h7=>?_,fun h7=>?_⟩
     · by_contra h8
       have h9:=hfar p hp h8
       exact absurd h9 (not_lt.2 (abs_le.2 ⟨by linarith [f0.1],by linarith [f1.2]⟩))
     · rw [h7]; exact hcr p hp h7
   rw [h6]
   exact h4
set_option maxHeartbeats 4000000 in
open Classical in
theorem K119 (D:MorseDat m M) (hd:K68 D) {a b:ℝ} (hab:a<b)
   (ha:∀ p∈D.S,D.h.1 p≠a) (hb:∀ p∈D.S,D.h.1 p≠b):
   RelFin m {x | D.h.1 x<a} {x | D.h.1 x<b}
     (∑ p∈D.S.filter (fun p=>a<D.h.1 p∧D.h.1 p<b),(-1:ℤ)^(D.I p).card):=by
 let P:ℝ→ℝ→Prop:=fun u v=>RelFin m {x | D.h.1 x<u} {x | D.h.1 x<v}
     (∑ p∈D.S.filter (fun p=>u<D.h.1 p∧D.h.1 p<v),(-1:ℤ)^(D.I p).card)
 have hop:∀ t₀,IsOpen {x | D.h.1 x<t₀}:=fun t₀=>isOpen_lt D.h.2.continuous continuous_const
 have htrans:∀ u v w,u≤v→v≤w→(∀ p∈D.S,D.h.1 p≠v)→P u v→P v w→P u w:=by
   intro u v w huv hvw hv h1 h2
   have h3:=relFin_trans (hop u) (hop v) (hop w) (fun x hx=>lt_of_lt_of_le hx huv)
     (fun x hx=>lt_of_lt_of_le hx hvw) h1 h2
   have h4:(∑ p∈D.S.filter (fun p=>u<D.h.1 p∧D.h.1 p<v),(-1:ℤ)^(D.I p).card)+
       (∑ p∈D.S.filter (fun p=>v<D.h.1 p∧D.h.1 p<w),(-1:ℤ)^(D.I p).card)=
       ∑ p∈D.S.filter (fun p=>u<D.h.1 p∧D.h.1 p<w),(-1:ℤ)^(D.I p).card:=by
     rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun p hp=>?_
     rcases lt_or_gt_of_ne (hv p hp) with h5 | h5
     · rw [if_neg (fun h6:v<D.h.1 p∧D.h.1 p<w=>absurd h6.1 (not_lt.2 h5.le)),add_zero]
       exact if_congr ⟨fun h6=>⟨h6.1,h6.2.trans_le hvw⟩,fun h6=>⟨h6.1,h5⟩⟩ rfl rfl
     · rw [if_neg (fun h6:u<D.h.1 p∧D.h.1 p<v=>absurd h6.2 (not_lt.2 (le_of_lt h5))),zero_add]
       exact if_congr ⟨fun h6=>⟨huv.trans_lt h6.1,h6.2⟩,fun h6=>⟨h5,h6.2⟩⟩ rfl rfl
   change RelFin m _ _ _
   rw [←h4]
   exact h3
 set A:Set ℝ:={t | a≤t∧t≤b∧(∀ p∈D.S,D.h.1 p≠t)∧P a t} with hA
 have haA:a∈A:=by
   refine ⟨le_rfl,hab.le,ha,?_⟩
   have h1:D.S.filter (fun p=>a<D.h.1 p∧D.h.1 p<a)=∅:=
     Finset.filter_eq_empty_iff.2 fun p _ h2=>lt_asymm h2.1 h2.2
   change RelFin m _ _ _
   rw [h1,Finset.sum_empty]
   exact relFin_self _
 have hbdd:BddAbove A:=⟨b,fun t ht=>ht.2.1⟩
 by_contra hcon
 have hbA:b∉A:=fun h1=>hcon h1.2.2.2
 set s:=sSup A with hs
 have has:a≤ s:=le_csSup hbdd haA
 have hsb:s≤b:=csSup_le ⟨a,haA⟩ fun t ht=>ht.2.1
 obtain ⟨ε,hε,hiso,hloc⟩:=b4_local D hd s
 obtain ⟨t',ht',hst'⟩:=exists_lt_of_lt_csSup ⟨a,haA⟩ (show s-ε<sSup A by rw [←hs]; linarith)
 have ht's:t'≤ s:=le_csSup hbdd ht'
 have hnear:|t'-s|<ε:=by rw [abs_lt]; constructor <;> linarith
 rcases lt_or_eq_of_le hsb with h1 | h1
 · set v:=min (s+ε/2) b with hv
   have hsv:s<v:=lt_min (by linarith) h1
   have hvs:v≤ s+ε/2:=min_le_left _ _
   have hvn:|v-s|<ε:=by rw [abs_lt]; constructor <;> linarith
   have hvc:∀ p∈D.S,D.h.1 p≠v:=by
     intro p hp h2
     have h3:=hiso p hp (by rw [h2]; exact hvn)
     linarith
   have h2:P t' v:=hloc t' v (by linarith) hnear hvn fun p hp h3=>
     ⟨lt_of_le_of_ne ht's fun h4=>ht'.2.2.1 p hp (h3.trans h4.symm),hsv⟩
   have h3:v∈A:=⟨by linarith,min_le_right _ _,hvc,
     htrans a t' v ht'.1 (by linarith) ht'.2.2.1 ht'.2.2.2 h2⟩
   exact absurd (le_csSup hbdd h3) (not_le.2 hsv)
 · rcases lt_or_eq_of_le ht's with h2 | h2
   · refine hbA ⟨hab.le,le_rfl,hb,htrans a t' b ht'.1 (by linarith) ht'.2.2.1 ht'.2.2.2 ?_⟩
     exact hloc t' b (by linarith) hnear (by rw [h1,sub_self,abs_zero]; exact hε)
       fun p hp h3=>absurd (h3.trans h1) (hb p hp)
   · rw [h2,h1] at ht'
     exact hbA ht'
open Classical in
theorem morse_rel (D:MorseDat m M) {a b:ℝ} (hab:a<b) (ha:∀ p∈D.S,D.h.1 p≠a)
   (hb:∀ p∈D.S,D.h.1 p≠b):
   RelFin m {x | D.h.1 x<a} {x | D.h.1 x<b}
     (∑ p∈D.S.filter (fun p=>a<D.h.1 p∧D.h.1 p<b),(-1:ℤ)^(D.I p).card):=by
 obtain ⟨D',h1,h2,h3,h4⟩:=K77 D
 have h5:=K119 D' h4 hab (by rw [h1,h2]; exact ha) (by rw [h1,h2]; exact hb)
 rw [h1,h2,h3] at h5
 exact h5
theorem K26 {h h':SmoothFun m M} {x:M} {C:ℝ}
   (hh:∀ᶠ y in nhds x,h'.1 y=h.1 y+C):
   (oneAt (dfun h') x=0↔oneAt (dfun h) x=0)∧zdet (dfun h') x=zdet (dfun h) x:=by
 have hxt:=mem_chart_target (Fin m→ℝ) x
 have hx:=(chartAt (Fin m→ℝ) x).left_inv (mem_chart_source (Fin m→ℝ) x)
 have hc:=((chartAt (Fin m→ℝ) x).continuousAt_symm hxt).tendsto
 rw [hx] at hc
 have h1:K1 h' x =ᶠ[nhds (chartAt (Fin m→ℝ) x x)] fun z=>K1 h x z+C:=hc.eventually hh
 have h2:fderiv ℝ (K1 h' x) =ᶠ[nhds (chartAt (Fin m→ℝ) x x)] fderiv ℝ (K1 h x):=by
   refine h1.fderiv.trans (Filter.Eventually.of_forall fun z=>?_)
   exact fderiv_add_const C
 constructor
 · have h3:=K6 h' x hxt
   have h4:=K6 h x hxt
   rw [hx] at h3 h4
   rw [h3,h4,h2.eq_of_nhds]
 · unfold zdet
   rw [K11 (K8 h' x hxt),K11 (K8 h x hxt),K11 h2]
set_option maxHeartbeats 4000000 in
open Classical in
theorem morse_clopen (D:MorseDat m M) {U:Set M} (hU:IsClopen U):
   RelFin m Uᶜ Set.univ (∑ p∈D.S.filter (·∈U),(-1:ℤ)^(D.I p).card):=by
 obtain ⟨B₀,hB₀⟩:=isCompact_univ.exists_bound_of_continuousOn (D.h.2.continuous.continuousOn (s:=Set.univ))
 set B:=|B₀| with hB
 have hB0:0≤B:=abs_nonneg _
 have hBb:∀ x,-B≤D.h.1 x∧D.h.1 x≤B:=fun x=>
   abs_le.1 (by rw [←Real.norm_eq_abs]; exact (hB₀ x (Set.mem_univ x)).trans (le_abs_self _))
 let k:M→ℝ:=fun x=>if x∈U then 0 else -(2*B+3)
 have hkU:∀ x∈U,k x=0:=fun x hx=>if_pos hx
 have hkU':∀ x,x∉U→k x = -(2*B+3):=fun x hx=>if_neg hx
 let W:M→Set M:=fun x=>if x∈U then U else Uᶜ
 have hW:∀ x,W x∈nhds x:=by
   intro x
   by_cases hx:x∈U
   · simp only [W,if_pos hx]; exact hU.isOpen.mem_nhds hx
   · simp only [W,if_neg hx]; exact hU.compl.isOpen.mem_nhds hx
 have hWk:∀ x,∀ y∈W x,k y=k x:=by
   intro x y hy
   by_cases hx:x∈U
   · simp only [W,if_pos hx] at hy
     rw [hkU x hx,hkU y hy]
   · simp only [W,if_neg hx] at hy
     rw [hkU' x hx,hkU' y hy]
 have hnear:∀ x,∀ᶠ y in nhds x,D.h.1 y+k y=D.h.1 y+k x:=fun x=>by
   filter_upwards [hW x] with y hy
   rw [hWk x y hy]
 let h':SmoothFun m M:=⟨fun x=>D.h.1 x+k x,fun x=>
   ((D.h.2 x).add contMDiffAt_const).congr_of_eventuallyEq (hnear x)⟩
 have hh':∀ x,h'.1 x=D.h.1 x+k x:=fun x=>rfl
 obtain ⟨r,hr,hrρ,hbox⟩:=K82 D W fun p _=>hW p
 let D':MorseDat m M:=
   { h:=h',S:=D.S,L:=D.L,I:=D.I,ρ:=r,hρ:=hr
     crit:=fun x=>(D.crit x).trans (K26 (h:=D.h) (h':=h') (hnear x)).1.symm
     tgt:=fun p hp y hy=>D.tgt p hp y (hy.trans hrρ)
     quad:=fun p hp y hy=>by
       rw [hh',hh',hWk p _ (hbox p hp y hy),D.quad p hp y (hy.trans hrρ)]
       ring
     sgn:=fun p hp=>by
       rw [(K26 (h:=D.h) (h':=h') (hnear p)).2]
       exact D.sgn p hp }
 have hval:∀ x,(x∈U → -B≤h'.1 x∧h'.1 x≤B)∧(x∉U→h'.1 x ≤ -B-3):=by
   intro x
   have h1:=hBb x
   refine ⟨fun hx=>?_,fun hx=>?_⟩
   · rw [hh',hkU x hx,add_zero]; exact h1
   · rw [hh',hkU' x hx]; linarith
 have h1:=morse_rel D' (a := -B-1) (b:=B+1) (by linarith)
   (fun p _ h2=>by
     change h'.1 p=_ at h2
     by_cases hp:p∈U
     · linarith [((hval p).1 hp).1]
     · linarith [(hval p).2 hp])
   (fun p _ h2=>by
     change h'.1 p=_ at h2
     by_cases hp:p∈U
     · linarith [((hval p).1 hp).2]
     · linarith [(hval p).2 hp])
 have h2:{x | D'.h.1 x < -B-1}=Uᶜ:=by
   ext x
   change h'.1 x<_↔x∉U
   by_cases hx:x∈U
   · exact ⟨fun h3=>by linarith [((hval x).1 hx).1],fun h3=>absurd hx h3⟩
   · exact ⟨fun _=>hx,fun _=>by linarith [(hval x).2 hx]⟩
 have h3:{x | D'.h.1 x<B+1}=Set.univ:=by
   refine Set.eq_univ_of_forall fun x=>?_
   change h'.1 x<_
   by_cases hx:x∈U
   · linarith [((hval x).1 hx).2]
   · linarith [(hval x).2 hx]
 have h4:D'.S.filter (fun p => -B-1<D'.h.1 p∧D'.h.1 p<B+1)=D.S.filter (·∈U):=by
   refine Finset.filter_congr fun p _=>?_
   change (-B-1<h'.1 p∧h'.1 p<B+1)↔p∈U
   by_cases hp:p∈U
   · exact ⟨fun _=>hp,fun _=>⟨by linarith [((hval p).1 hp).1],by linarith [((hval p).1 hp).2]⟩⟩
   · exact ⟨fun h5=>by linarith [(hval p).2 hp,h5.1],fun h5=>absurd h5 hp⟩
 rw [h2,h3,h4] at h1
 exact h1
end b4glob
end KD
namespace KD
section c1alg
def MSm {n:ℕ} (P:ℝ→Matrix (Fin n) (Fin n) ℝ):Prop:=∀ i j,ContDiff ℝ ∞ fun t=>P t i j
theorem K46 {n:ℕ} {P Q:ℝ→Matrix (Fin n) (Fin n) ℝ} (hP:MSm P) (hQ:MSm Q):
   MSm fun t=>P t*Q t:=fun i j=>by
 simp only [Matrix.mul_apply]
 exact ContDiff.sum fun l _=>(hP i l).mul (hQ l j)
theorem K18 {n:ℕ} (A:Matrix (Fin n) (Fin n) ℝ):MSm fun _=>A:=fun _ _=>contDiff_const
theorem K50 {x y:ℝ} (hx:0<x) (hy:0<y):
   ∃ c:ℝ→ℝ,ContDiff ℝ ∞ c∧c 0=x∧c 1=y∧∀ t,0<c t:=by
 refine ⟨fun t=>Real.exp (Real.log x+t*(Real.log y-Real.log x)),?_,?_,?_,fun t=>Real.exp_pos _⟩
 · exact (contDiff_const.add (contDiff_id.mul contDiff_const)).exp
 · simp [Real.exp_log hx]
 · simp [Real.exp_log hy]
theorem K108 {n:ℕ} (c:ℝ) (v:Fin n→ℝ):
   (1+Matrix.of fun i j=>c*v i*v j).det=1+c*∑ i,v i*v i:=by
 have h:=Matrix.det_one_add_replicateCol_mul_replicateRow (ι:=Unit) (fun i=>c*v i) v
 have h2:(Matrix.replicateCol Unit fun i=>c*v i)*Matrix.replicateRow Unit v=
     Matrix.of fun i j=>c*v i*v j:=by
   ext i j; simp [Matrix.mul_apply]
 rw [h2] at h
 rw [h,dotProduct,Finset.mul_sum]
 congr 1
 exact Finset.sum_congr rfl fun i _=>by ring
noncomputable def c1E {n:ℕ} (i:Fin n) (s:ℝ):Matrix (Fin n) (Fin n) ℝ:=
 Matrix.diagonal (Function.update 1 i s)
theorem c1E_det {n:ℕ} (i:Fin n) (s:ℝ):(c1E i s).det=s:=by
 rw [c1E,Matrix.det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ i)]
 simp
theorem c1E_mul {n:ℕ} (i:Fin n) (s t:ℝ):c1E i s*c1E i t=c1E i (s*t):=by
 rw [c1E,c1E,c1E,Matrix.diagonal_mul_diagonal]
 congr 1
 funext j
 by_cases h:j=i
 · subst h; simp
 · simp [h]
theorem c1E_one {n:ℕ} (i:Fin n):c1E i 1=1:=by
 rw [c1E,show Function.update (1:Fin n→ℝ) i 1=1 by simp]
 exact Matrix.diagonal_one
theorem c1E_eq {n:ℕ} (i:Fin n) (s:ℝ):
   c1E i s=1+Matrix.of fun a b=>(s-1)*(Pi.single i 1:Fin n→ℝ) a*(Pi.single i 1:Fin n→ℝ) b:=by
 ext a b
 by_cases h:a=b
 · subst h
   by_cases h':a=i
   · subst h'; simp [c1E]
   · simp [c1E,h',Pi.single_apply]
 · by_cases h':a=i
   · subst h'; simp [c1E,h,Pi.single_apply,Ne.symm h]
   · simp [c1E,h,h',Pi.single_apply]
def C1J {n:ℕ} (i₀:Fin n) (A:Matrix (Fin n) (Fin n) ℝ):Prop:=
 ∃ P:ℝ→Matrix (Fin n) (Fin n) ℝ,MSm P∧P 0=c1E i₀ (SignType.sign A.det:ℝ)∧P 1=A∧
   ∀ t,(P t).det≠0
theorem c1J_mul {n:ℕ} (i₀:Fin n) {A B:Matrix (Fin n) (Fin n) ℝ} (hA:C1J i₀ A) (hB:C1J i₀ B):
   C1J i₀ (A*B):=by
 obtain ⟨P,hP,hP0,hP1,hPd⟩:=hA
 obtain ⟨Q,hQ,hQ0,hQ1,hQd⟩:=hB
 refine ⟨fun t=>P t*Q t,K46 hP hQ,?_,?_,fun t=>?_⟩
 · simp only [hP0,hQ0,c1E_mul,Matrix.det_mul,sign_mul]
   simp
 · simp only [hP1,hQ1]
 · simp only [Matrix.det_mul]; exact mul_ne_zero (hPd t) (hQd t)
theorem c1J_E {n:ℕ} (i₀ i:Fin n) (s:ℝ) (hs:s≠0):C1J i₀ (c1E i s):=by
 obtain ⟨d,hd,hd0,hd1,hdp⟩:=K50 one_pos (abs_pos.2 hs)
 let v:ℝ→Fin n→ℝ:=fun t=>
   if i₀=i then Pi.single i 1 else fun a=>Real.cos (Real.pi/2*t)*(Pi.single i₀ 1:Fin n→ℝ) a+
     Real.sin (Real.pi/2*t)*(Pi.single i 1:Fin n→ℝ) a
 have hv:∀ a,ContDiff ℝ ∞ fun t=>v t a:=fun a=>by
   simp only [v]
   split_ifs
   · exact contDiff_const
   · exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).add
       ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
 have hv1:v 1=Pi.single i 1:=by
   simp only [v]
   split_ifs
   · rfl
   · funext a; simp
 have hv0:v 0=Pi.single i₀ 1:=by
   simp only [v]
   split_ifs with h
   · rw [h]
   · funext a; simp
 have hvv:∀ t,∑ a,v t a*v t a=1:=fun t=>by
   simp only [v]
   split_ifs with h
   · simp [Pi.single_apply]
   · have h1:=Real.cos_sq_add_sin_sq (Real.pi/2*t)
     have h2:∀ a,(Real.cos (Real.pi/2*t)*(Pi.single i₀ 1:Fin n→ℝ) a+
         Real.sin (Real.pi/2*t)*(Pi.single i 1:Fin n→ℝ) a)*
         (Real.cos (Real.pi/2*t)*(Pi.single i₀ 1:Fin n→ℝ) a+
         Real.sin (Real.pi/2*t)*(Pi.single i 1:Fin n→ℝ) a)=
         Real.cos (Real.pi/2*t)^2*(Pi.single i₀ 1:Fin n→ℝ) a+
         Real.sin (Real.pi/2*t)^2*(Pi.single i 1:Fin n→ℝ) a:=fun a=>by
       by_cases ha:a=i₀
       · subst ha; simp [h]; ring
       · by_cases hb:a=i
         · subst hb; simp [ha]; ring
         · simp [ha,hb]
     rw [Finset.sum_congr rfl fun a _=>h2 a,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
     simp [h1]
 have hdet:∀ (c:ℝ) t,(1+Matrix.of fun a b=>(c-1)*v t a*v t b).det=c:=fun c t=>by
   rw [K108,hvv]; ring
 rcases lt_or_gt_of_ne hs with h | h
 · refine ⟨fun t=>1+Matrix.of fun a b=>(-d t-1)*v t a*v t b,fun a b=>?_,?_,?_,fun t=>?_⟩
   · simp only [Matrix.add_apply,Matrix.of_apply]
     exact contDiff_const.add (((hd.neg.sub contDiff_const).mul (hv a)).mul (hv b))
   · have hσ:((SignType.sign (c1E i s).det:SignType):ℝ) = -1:=by rw [c1E_det,sign_neg h]; simp
     rw [hσ,c1E_eq]
     simp only [hd0,hv0]
   · simp only [hd1,hv1,abs_of_neg h,neg_neg,c1E_eq]
   · rw [hdet]; exact (neg_neg_of_pos (hdp t)).ne
 · refine ⟨fun t=>1+Matrix.of fun a b=>(d t-1)*v 1 a*v 1 b,fun a b=>?_,?_,?_,fun t=>?_⟩
   · simp only [Matrix.add_apply,Matrix.of_apply]
     exact contDiff_const.add (((hd.sub contDiff_const).mul contDiff_const).mul contDiff_const)
   · have hσ:((SignType.sign (c1E i s).det:SignType):ℝ)=1:=by rw [c1E_det,sign_pos h]; simp
     rw [hσ,c1E_one]
     ext a b
     simp [hd0]
   · simp only [hd1,hv1,abs_of_pos h,c1E_eq]
   · rw [hdet]; exact (hdp t).ne'
theorem c1J_diag {n:ℕ} (i₀:Fin n) (D:Fin n→ℝ) (hD:∀ i,D i≠0) (s:Finset (Fin n)):
   C1J i₀ (Matrix.diagonal fun i=>if i∈s then D i else 1):=by
 classical
 induction s using Finset.induction_on with
 | empty=>
   have:=c1J_E i₀ i₀ 1 one_ne_zero
   rw [c1E_one] at this
   simpa using this
 | insert a s ha ih=>
   have h:=c1J_mul i₀ (c1J_E i₀ a (D a) (hD a)) ih
   convert h using 1
   rw [c1E,Matrix.diagonal_mul_diagonal]
   congr 1
   funext j
   by_cases hj:j=a
   · subst hj; simp [ha]
   · simp [hj]
theorem c1J_all {n:ℕ} (i₀:Fin n) (A:Matrix (Fin n) (Fin n) ℝ) (hA:A.det≠0):C1J i₀ A:=by
 refine Matrix.diagonal_transvection_induction_of_det_ne_zero (C1J i₀) A hA (fun D hD=>?_) (fun s=>?_)
   fun A B _ _ hA hB=>c1J_mul i₀ hA hB
 · rw [Matrix.det_diagonal] at hD
   simpa using c1J_diag i₀ D (fun i=>Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)) Finset.univ
 · refine ⟨fun t=>Matrix.transvection s.i s.j (t*s.c),fun i j=>?_,?_,?_,fun t=>?_⟩
   · simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
     split_ifs
     · exact contDiff_const.add (contDiff_id.mul contDiff_const)
     · exact contDiff_const
   · simp [c1E_one]
   · simp [Matrix.TransvectionStruct.toMatrix]
   · rw [Matrix.det_transvection_of_ne _ _ s.hij]; exact one_ne_zero
theorem K124 {n:ℕ} (A B:Matrix (Fin n) (Fin n) ℝ) (h:0<A.det*B.det):
   ∃ P:ℝ→Matrix (Fin n) (Fin n) ℝ,MSm P∧P 0=A∧P 1=B∧∀ t,(P t).det≠0:=by
 have hA:A.det≠0:=left_ne_zero_of_mul h.ne'
 have hu:IsUnit A.det:=isUnit_iff_ne_zero.2 hA
 rcases Nat.eq_zero_or_pos n with hn | hn
 · subst hn
   exact ⟨fun _=>A,K18 A,rfl,Subsingleton.elim _ _,fun _=>hA⟩
 have hd:0<(A⁻¹*B).det:=by
   rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv']
   have:A.det⁻¹*B.det=A.det*B.det*(A.det⁻¹)^2:=by field_simp
   rw [this]; positivity
 obtain ⟨P,hP,hP0,hP1,hPd⟩:=c1J_all ⟨0,hn⟩ (A⁻¹*B) hd.ne'
 refine ⟨fun t=>A*P t,K46 (K18 A) hP,?_,?_,fun t=>?_⟩
 · simp only [hP0,sign_pos hd]
   simp [c1E_one]
 · simp only [hP1]
   rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu]
 · simp only [Matrix.det_mul]; exact mul_ne_zero hA (hPd t)
end c1alg
end KD
namespace KD
section c1stat
theorem K21 {n:ℕ} (X:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hX:X 0 0≠0):
   X.det=X 0 0*(Matrix.of fun i j:Fin n=>X i.succ j.succ-X i.succ 0*X 0 j.succ/X 0 0).det:=by
 let c:Fin (n+1)→ℝ:=Fin.cons 0 fun i=>X i.succ 0/X 0 0
 let B:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=Matrix.of fun i j=>X i j-c i*X 0 j
 have h1:X.det=B.det:=by
   refine Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j=>?_
   simp [B,c]
 have h2:∀ i:Fin n,B i.succ 0=0:=fun i=>by
   simp only [B,c,Matrix.of_apply,Fin.cons_succ]
   field_simp
   ring
 have h3:B 0 0=X 0 0:=by simp [B,c]
 rw [h1,Matrix.det_succ_column_zero,Fin.sum_univ_succ,Finset.sum_eq_zero fun i _=>by rw [h2 i]; ring,h3]
 simp only [Fin.val_zero,pow_zero,one_mul,add_zero]
 congr 2
 ext i j
 simp only [B,c,Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ,Fin.succAbove_zero]
 ring
theorem K133 {n:ℕ} (X Y:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hX:0<X 0 0) (hY:0<Y 0 0)
   (h:0<X.det*Y.det):
   ∃ P:ℝ→Matrix (Fin (n+1)) (Fin (n+1)) ℝ,MSm P∧P 0=X∧P 1=Y∧
     ∀ t,(P t).det≠0∧0<P t 0 0:=by
 obtain ⟨x,hx,hx0,hx1,hxp⟩:=K50 hX hY
 rw [K21 X hX.ne',K21 Y hY.ne'] at h
 set SX:=(Matrix.of fun i j:Fin n=>X i.succ j.succ-X i.succ 0*X 0 j.succ/X 0 0) with hSX
 set SY:=(Matrix.of fun i j:Fin n=>Y i.succ j.succ-Y i.succ 0*Y 0 j.succ/Y 0 0) with hSY
 have h':0<SX.det*SY.det:=by
   have h1:X 0 0*SX.det*(Y 0 0*SY.det)=(X 0 0*Y 0 0)*(SX.det*SY.det):=by ring
   rw [h1] at h
   exact (pos_iff_pos_of_mul_pos h).1 (mul_pos hX hY)
 obtain ⟨S,hS,hS0,hS1,hSd⟩:=K124 SX SY h'
 let r:ℝ→Fin n→ℝ:=fun t j=>(1-t)*X 0 j.succ+t*Y 0 j.succ
 let c:ℝ→Fin n→ℝ:=fun t i=>(1-t)*X i.succ 0+t*Y i.succ 0
 have hr:∀ j,ContDiff ℝ ∞ fun t=>r t j:=fun j=>
   ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
 have hc:∀ j,ContDiff ℝ ∞ fun t=>c t j:=fun j=>
   ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
 let P:ℝ→Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=fun t=>Matrix.of
   (Fin.cons (Fin.cons (x t) (r t)) fun i=>Fin.cons (c t i) fun j=>S t i j+c t i*r t j/x t)
 have h00:∀ t,P t 0 0=x t:=fun t=>rfl
 have h01:∀ t j,P t 0 (Fin.succ j)=r t j:=fun t j=>rfl
 have h10:∀ t i,P t (Fin.succ i) 0=c t i:=fun t j=>rfl
 have h11:∀ t i j,P t (Fin.succ i) (Fin.succ j)=S t i j+c t i*r t j/x t:=fun t i j=>rfl
 refine ⟨P,fun i j=>?_,?_,?_,fun t=>⟨?_,hxp t⟩⟩
 · refine Fin.cases ?_ (fun i=>?_) i
   · refine Fin.cases ?_ (fun j=>?_) j
     · simpa only [h00] using hx
     · simpa only [h01] using hr j
   · refine Fin.cases ?_ (fun j=>?_) j
     · simpa only [h10] using hc i
     · simp only [h11]
       exact (hS i j).add (((hc i).mul (hr j)).div hx fun t=>(hxp t).ne')
 · ext i j
   refine Fin.cases ?_ (fun i=>?_) i
   · refine Fin.cases ?_ (fun j=>?_) j
     · rw [h00,hx0]
     · rw [h01]; simp [r]
   · refine Fin.cases ?_ (fun j=>?_) j
     · rw [h10]; simp [c]
     · rw [h11,hS0,hx0,hSX]; simp [r,c]
 · ext i j
   refine Fin.cases ?_ (fun i=>?_) i
   · refine Fin.cases ?_ (fun j=>?_) j
     · rw [h00,hx1]
     · rw [h01]; simp [r]
   · refine Fin.cases ?_ (fun j=>?_) j
     · rw [h10]; simp [c]
     · rw [h11,hS1,hx1,hSY]; simp [r,c]
 · rw [K21 (P t) (by rw [h00]; exact (hxp t).ne')]
   refine mul_ne_zero (by rw [h00]; exact (hxp t).ne') ?_
   have:(Matrix.of fun i j:Fin n=>P t i.succ j.succ-P t i.succ 0*P t 0 j.succ/P t 0 0)=S t:=by
     ext i j
     rw [Matrix.of_apply,h11,h10,h01,h00,add_sub_cancel_right]
   rw [this]
   exact hSd t
theorem K85 {n:ℕ} (N N':Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (v:Fin (n+1)→ℝ)
   (h:0<N.det*N'.det) (hv:0<N.mulVec v 0) (hv':0<N'.mulVec v 0):
   ∃ P:ℝ→Matrix (Fin (n+1)) (Fin (n+1)) ℝ,MSm P∧P 0=N∧P 1=N'∧
     ∀ t,(P t).det≠0∧0<(P t).mulVec v 0:=by
 have hN:IsUnit N.det:=isUnit_iff_ne_zero.2 (left_ne_zero_of_mul h.ne')
 let C:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=Matrix.updateCol 1 0 (N.mulVec v)
 have hC:C.det=N.mulVec v 0:=by
   rw [←Matrix.cramer_apply,Matrix.cramer_one]; rfl
 let V:=N⁻¹*C
 have hV0:V.mulVec (Pi.single 0 1)=v:=by
   have h1:C.mulVec (Pi.single 0 1)=N.mulVec v:=by
     ext i; simp [C]
   simp only [V]
   rw [←Matrix.mulVec_mulVec,h1,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hN,Matrix.one_mulVec]
 have hNV:N*V=C:=Matrix.mul_nonsing_inv_cancel_left _ _ hN
 have hVd:N.det*V.det=N.mulVec v 0:=by rw [←Matrix.det_mul,hNV,hC]
 have hV:IsUnit V.det:=isUnit_iff_ne_zero.2 (right_ne_zero_of_mul (hVd ▸ hv.ne'))
 have key:∀ M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ,(M*V) 0 0=M.mulVec v 0:=fun M=>by
   rw [←hV0,Matrix.mulVec_mulVec]; simp
 obtain ⟨P,hP,hP0,hP1,hPd⟩:=K133 (N*V) (N'*V) (by rw [key]; exact hv) (by rw [key]; exact hv')
   (by
     rw [show (N*V).det=N.det*V.det from Matrix.det_mul _ _,
       show (N'*V).det=N'.det*V.det from Matrix.det_mul _ _]
     have:N.det*V.det*(N'.det*V.det)=N.det*N'.det*V.det^2:=by ring
     rw [this]
     exact mul_pos h (by have:=hV.ne_zero; positivity))
 refine ⟨fun t=>P t*V⁻¹,K46 hP (K18 _),?_,?_,fun t=>⟨?_,?_⟩⟩
 · simp only [hP0]; exact Matrix.mul_nonsing_inv_cancel_right _ _ hV
 · simp only [hP1]; exact Matrix.mul_nonsing_inv_cancel_right _ _ hV
 · rw [Matrix.det_mul]
   exact mul_ne_zero (hPd t).1 ((Matrix.isUnit_nonsing_inv_det _ hV).ne_zero)
 · rw [←key,Matrix.nonsing_inv_mul_cancel_right _ _ hV]
   exact (hPd t).2
end c1stat
end KD
namespace KD
section c1lift
variable {n:ℕ}
theorem K160 {x y z:ℝ} (h1:0<x*y) (h2:0<x*z):0<y*z:=by
 have h3:0<x^2*(y*z):=by
   have:=mul_pos h1 h2
   calc 0<x*y*(x*z):=this
     _=_:=by ring
 exact (pos_iff_pos_of_mul_pos h3).1 (by have:=left_ne_zero_of_mul h1.ne'; positivity)
def C1P (k:ℝ→Fin (n+1)→ℝ) (a b:ℝ) (N N':Matrix (Fin (n+1)) (Fin (n+1)) ℝ):Prop:=
 ∃ R:ℝ→Matrix (Fin (n+1)) (Fin (n+1)) ℝ,MSm R∧(∀ t,t≤a→R t=N)∧(∀ t,b≤t→R t=N')∧
   (∀ t,(R t).det≠0)∧∀ t∈Set.Icc a b,0<(R t).mulVec (k t) 0
theorem J130 {k:ℝ→Fin (n+1)→ℝ} {a b c:ℝ} {N N' N'':Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
   (hab:a≤b) (hbc:b≤ c) (h1:C1P k a b N N') (h2:C1P k b c N' N''):C1P k a c N N'':=by
 obtain ⟨R,hR,hRa,hRb,hRd,hRk⟩:=h1
 obtain ⟨S,hS,hSa,hSb,hSd,hSk⟩:=h2
 have e1:∀ t,t≤b→R t+S t-N'=R t:=fun t ht=>by rw [hSa t ht,add_sub_cancel_right]
 have e2:∀ t,b≤t→R t+S t-N'=S t:=fun t ht=>by rw [hRb t ht,add_sub_cancel_left]
 refine ⟨fun t=>R t+S t-N',fun i j=>?_,fun t ht=>?_,fun t ht=>?_,fun t=>?_,fun t ht=>?_⟩
 · simp only [Matrix.sub_apply,Matrix.add_apply]
   exact ((hR i j).add (hS i j)).sub contDiff_const
 · exact (e1 t (ht.trans hab)).trans (hRa t ht)
 · exact (e2 t (hbc.trans ht)).trans (hSb t ht)
 · rcases le_total t b with h | h
   · simp only [e1 t h]; exact hRd t
   · simp only [e2 t h]; exact hSd t
 · rcases le_total t b with h | h
   · simp only [e1 t h]; exact hRk t ⟨ht.1,h⟩
   · simp only [e2 t h]; exact hSk t ⟨h,ht.2⟩
theorem J178 {k:ℝ→Fin (n+1)→ℝ} {a b:ℝ} {N:Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
   (hN:N.det≠0) (h:∀ t∈Set.Icc a b,0<N.mulVec (k t) 0):C1P k a b N N:=
 ⟨fun _=>N,K18 N,fun _ _=>rfl,fun _ _=>rfl,fun _=>hN,h⟩
theorem c1P_jump {k:ℝ→Fin (n+1)→ℝ} (hk:Continuous k) (t₀:ℝ)
   {N N':Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hd:0<N.det*N'.det)
   (h:0<N.mulVec (k t₀) 0) (h':0<N'.mulVec (k t₀) 0):
   ∃ η:ℝ,0<η∧∀ a b,a<b→|a-t₀|<η→|b-t₀|<η→C1P k a b N N':=by
 obtain ⟨P,hP,hP0,hP1,hPd⟩:=K85 N N' (k t₀) hd h h'
 have hF:Continuous fun z:ℝ × ℝ=>(P z.2).mulVec (k z.1) 0:=by
   simp only [Matrix.mulVec,dotProduct]
   refine continuous_finsetSum _ fun j _=>?_
   exact ((hP 0 j).continuous.comp continuous_snd).mul (((continuous_apply j).comp hk).comp continuous_fst)
 have h1:∀ᶠ t in nhds t₀,∀ s∈Set.Icc (0:ℝ) 1,0<(P s).mulVec (k t) 0:=by
   refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _=>?_
   exact (isOpen_lt continuous_const hF).mem_nhds (hPd s).2
 obtain ⟨η,hη,hb⟩:=Metric.eventually_nhds_iff_ball.1 h1
 refine ⟨η,hη,fun a b hab ha hb'=>?_⟩
 have hba:0<b-a:=by linarith
 refine ⟨fun t=>P (Real.smoothTransition ((t-a)/(b-a))),fun i j=>?_,fun t ht=>?_,fun t ht=>?_,
   fun t=>(hPd _).1,fun t ht=>?_⟩
 · exact (hP i j).comp (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
 · simp only
   rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le),hP0]
 · simp only
   rw [Real.smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith)),hP1]
 · refine hb t ?_ _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
   rw [Metric.mem_ball,Real.dist_eq]
   rw [abs_lt] at ha hb' ⊢
   constructor <;> linarith [ht.1,ht.2]
theorem K161 (v:Fin (n+1)→ℝ) (hv:v≠0) (hn:0<n) (d:ℝ) (hd:d≠0):
   ∃ M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ,0<d*M.det∧0<M.mulVec v 0:=by
 obtain ⟨j,hj⟩:=Function.ne_iff.1 hv
 have hj':v j≠0:=hj
 let C:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=Matrix.updateCol 1 j v
 have hC:C.det=v j:=by
   rw [←Matrix.cramer_apply,Matrix.cramer_one]; rfl
 have hCu:IsUnit C.det:=isUnit_iff_ne_zero.2 (hC ▸ hj')
 have hCe:C.mulVec (Pi.single j 1)=v:=by ext i; simp [C]
 let M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=(C⁻¹).submatrix (Equiv.swap 0 j) id
 have hM:M.mulVec v 0=1:=by
   have h1:M.mulVec v 0=(C⁻¹).mulVec v j:=by
     simp [M,Matrix.mulVec,dotProduct]
   rw [h1]
   conv_lhs=>rw [←hCe]
   rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hCu,Matrix.one_mulVec]
   simp
 have hMd:M.det≠0:=by
   simp only [M]
   rw [Matrix.det_permute]
   refine mul_ne_zero ?_ (Matrix.isUnit_nonsing_inv_det _ hCu).ne_zero
   have:=(Equiv.Perm.sign (Equiv.swap 0 j)).ne_zero
   exact_mod_cast this
 rcases lt_or_gt_of_ne (mul_ne_zero hd hMd) with h | h
 · let i:Fin (n+1):=Fin.succ ⟨0,hn⟩
   refine ⟨Matrix.diagonal (Function.update 1 i (-1))*M,?_,?_⟩
   · have h2:(Matrix.diagonal (Function.update (1:Fin (n+1)→ℝ) i (-1))).det = -1:=by
       rw [Matrix.det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ i)]; simp
     rw [Matrix.det_mul,h2]; linarith
   · rw [←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,hM]
     have:(0:Fin (n+1))≠i:=(Fin.succ_ne_zero _).symm
     simp [Function.update_of_ne this]
 · exact ⟨M,h,by rw [hM]; exact one_pos⟩
theorem K146 {k:ℝ→Fin (n+1)→ℝ} (hk:Continuous k) {a b:ℝ}
   (hk0:∀ t∈Set.Icc a b,k t≠0) {N:Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hN:N.det≠0)
   (ha:0<N.mulVec (k a) 0) (s:ℝ) (hs:s∈Set.Icc a b):
   ∃ M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ,0<N.det*M.det∧0<M.mulVec (k s) 0:=by
 rcases Nat.eq_zero_or_pos n with hn | hn
 · subst hn
   refine ⟨N,mul_self_pos.2 hN,?_⟩
   by_contra hc
   have hN0:N 0 0≠0:=by rwa [Matrix.det_fin_one] at hN
   have h1:∀ t,N.mulVec (k t) 0=N 0 0*k t 0:=fun t=>by simp [Matrix.mulVec,dotProduct]
   have h2:ContinuousOn (fun t=>N 0 0*k t 0) (Set.Icc a s):=
     (continuous_const.mul ((continuous_apply 0).comp hk)).continuousOn
   rw [h1] at hc ha
   obtain ⟨t,ht,ht0⟩:=intermediate_value_Icc' hs.1 h2 ⟨not_lt.1 hc,ha.le⟩
   have h3:k t 0=0:=(mul_eq_zero.1 ht0).resolve_left hN0
   refine hk0 t ⟨ht.1,ht.2.trans hs.2⟩ ?_
   ext i
   rw [show i=0 from Fin.eq_zero i,h3]; rfl
 · exact K161 (k s) (hk0 s hs) hn _ hN
theorem c1_lift {k:ℝ→Fin (n+1)→ℝ} (hk:Continuous k) {a b:ℝ} (hab:a<b)
   (hk0:∀ t∈Set.Icc a b,k t≠0) {N₀ N₁:Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
   (hd:0<N₀.det*N₁.det) (ha:0<N₀.mulVec (k a) 0) (hb:0<N₁.mulVec (k b) 0):
   C1P k a b N₀ N₁:=by
 have hN:N₀.det≠0:=left_ne_zero_of_mul hd.ne'
 choose M hMd hMk using fun s:Set.Icc a b=>K146 hk hk0 hN ha s.1 s.2
 have hc:∀ N:Matrix (Fin (n+1)) (Fin (n+1)) ℝ,Continuous fun t=>N.mulVec (k t) 0:=fun N=>by
   simp only [Matrix.mulVec,dotProduct]
   exact continuous_finsetSum _ fun j _=>continuous_const.mul ((continuous_apply j).comp hk)
 obtain ⟨t,ht0,htm,⟨m,hm⟩,htc⟩:=exists_monotone_Icc_subset_open_cover_Icc hab.le
   (c:=fun s:Set.Icc a b=>{t:Set.Icc a b | 0<(M s).mulVec (k t.1) 0})
   (fun s=>isOpen_lt continuous_const ((hc (M s)).comp continuous_subtype_val))
   (fun s _=>Set.mem_iUnion.2 ⟨s,hMk s⟩)
 have key:∀ i:ℕ,(t i:ℝ)=a∨∀ N':Matrix (Fin (n+1)) (Fin (n+1)) ℝ,0<N₀.det*N'.det→
     0<N'.mulVec (k (t i)) 0→C1P k a (t i) N₀ N':=by
   intro i
   induction i with
   | zero=>exact Or.inl ht0
   | succ i ih=>
     obtain ⟨s,hs⟩:=htc i
     have hxy:(t i:ℝ)≤t (i+1):=htm (Nat.le_succ i)
     rcases hxy.eq_or_lt with he | hlt
     · rw [←he]; exact ih
     refine Or.inr fun N' hN' hN'k=>?_
     have hM:∀ u,(t i:ℝ)≤u→u≤t (i+1)→0<(M s).mulVec (k u) 0:=fun u h1 h2=>
       hs (show (⟨u,(t i).2.1.trans h1,h2.trans (t (i+1)).2.2⟩:Set.Icc a b)∈Set.Icc (t i) (t (i+1))
         from ⟨h1,h2⟩)
     have hMd':(M s).det≠0:=right_ne_zero_of_mul (hMd s).ne'
     obtain ⟨p,hp1,hp2,hp⟩:∃ p,(t i:ℝ)≤p∧p<t (i+1)∧C1P k a p N₀ (M s):=by
       rcases ih with h | h
       · obtain ⟨η,hη,hj⟩:=c1P_jump hk a (hMd s) ha (by rw [←h]; exact hM _ le_rfl hxy)
         have h3:0< min (η/2) ((t (i+1)-a)/2):=lt_min (by linarith) (by linarith)
         refine ⟨a+min (η/2) ((t (i+1)-a)/2),by linarith,?_,hj _ _ (by linarith) (by simpa using hη) ?_⟩
         · have:=min_le_right (η/2) ((t (i+1)-a)/2); linarith
         · rw [add_sub_cancel_left,abs_of_pos h3]
           have:=min_le_left (η/2) ((t (i+1)-a)/2); linarith
       · exact ⟨t i,le_rfl,hlt,h (M s) (hMd s) (hM _ le_rfl hxy)⟩
     obtain ⟨η,hη,hj⟩:=c1P_jump hk (t (i+1)) (K160 (hMd s) hN') (hM _ hxy le_rfl) hN'k
     have hq1:p≤ max p (t (i+1)-η/2):=le_max_left _ _
     have hq2:max p (t (i+1)-η/2)<t (i+1):=max_lt hp2 (by linarith)
     have hq3:=le_max_right p (t (i+1)-η/2)
     refine J130 ((t i).2.1.trans (hp1.trans hq1)) hq2.le
       (J130 ((t i).2.1.trans hp1) hq1 hp (J178 hMd' fun u hu=>?_)) (hj _ _ hq2 ?_ (by simpa using hη))
     · exact hM u (hp1.trans hu.1) (hu.2.trans hq2.le)
     · rw [abs_lt]; constructor <;> linarith
 have h:=key m
 rw [hm m le_rfl] at h
 exact h.resolve_left hab.ne' N₁ hd hb
end c1lift
end KD
namespace KD
section c1ana
variable {n:ℕ}
theorem c1_k {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ:ℝ→E} {s:Set ℝ} (hs:IsOpen s)
   (hI:Set.Icc (-1:ℝ) 1⊆s) (hφ:ContinuousOn φ s) {a b:E} (ha:HasDerivAt φ a (-1))
   (hb:HasDerivAt φ b 1) (h0:φ (-1)=0) (h1:φ 1=0):
   ∃ k:ℝ→E,Continuous k∧(∀ t∈Set.Icc (-1:ℝ) 1,φ t=(1-t^2)•k t)∧
     k (-1)=(1/2:ℝ)•a∧k 1 = -((1/2:ℝ)•b):=by
 have hm1:s∈nhds (-1:ℝ):=hs.mem_nhds (hI ⟨le_rfl,by norm_num⟩)
 have hp1:s∈nhds (1:ℝ):=hs.mem_nhds (hI ⟨by norm_num,le_rfl⟩)
 have hne:(1:ℝ) ≠ -1:=by norm_num
 have c1:ContinuousOn (dslope φ (-1)) s:=(continuousOn_dslope hm1).2 ⟨hφ,ha.differentiableAt⟩
 have d1:DifferentiableAt ℝ (dslope φ (-1)) 1:=(differentiableAt_dslope_of_ne hne).2 hb.differentiableAt
 have c2:ContinuousOn (dslope (dslope φ (-1)) 1) s:=(continuousOn_dslope hp1).2 ⟨c1,d1⟩
 have e1:∀ t,(t+1)•dslope φ (-1) t=φ t:=fun t=>by
   have:=sub_smul_dslope φ (-1) t
   rwa [h0,sub_zero,sub_neg_eq_add] at this
 have e10:dslope φ (-1) 1=0:=by
   have:=e1 1
   rw [h1] at this
   exact (smul_eq_zero.1 this).resolve_left (by norm_num)
 have e2:∀ t,(t-1)•dslope (dslope φ (-1)) 1 t=dslope φ (-1) t:=fun t=>by
   have:=sub_smul_dslope (dslope φ (-1)) 1 t
   rwa [e10,sub_zero] at this
 have hle:(-1:ℝ)≤1:=by norm_num
 let k:ℝ→E:=Set.IccExtend hle (Set.domRestrict (Set.Icc (-1:ℝ) 1) fun t => -dslope (dslope φ (-1)) 1 t)
 have hk:∀ t∈Set.Icc (-1:ℝ) 1,k t = -dslope (dslope φ (-1)) 1 t:=fun t ht=>by
   simp only [k]; rw [Set.IccExtend_of_mem hle _ ht]; rfl
 refine ⟨k,(continuousOn_iff_continuous_domRestrict.1 (c2.mono hI).neg).Icc_extend',fun t ht=>?_,?_,?_⟩
 · rw [hk t ht,←e1 t,←e2 t,smul_smul]
   module
 · rw [hk _ ⟨le_rfl,hle⟩]
   have h3:=e2 (-1)
   rw [dslope_same,ha.deriv] at h3
   rw [←h3]
   module
 · rw [hk _ ⟨hle,le_rfl⟩,dslope_same]
   have h3:HasDerivAt φ ((1+1:ℝ)•deriv (dslope φ (-1)) 1+(1:ℝ)•dslope φ (-1) 1) 1:=by
     have h4:=((hasDerivAt_id (1:ℝ)).add_const 1).smul d1.hasDerivAt
     have h5:(fun t:ℝ=>(id t+1)•dslope φ (-1) t)=φ:=funext e1
     change HasDerivAt (fun t:ℝ=>(id t+1)•dslope φ (-1) t) _ _ at h4
     rw [h5] at h4
     exact h4
   rw [hb.unique h3,e10]
   module
noncomputable def c1D (n:ℕ) (σ:ℝ):(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ):=
 ContinuousLinearMap.pi fun i=>if i=0 then σ•ContinuousLinearMap.proj 0 else ContinuousLinearMap.proj i
theorem c1D_zero (σ:ℝ) (v:Fin (n+1)→ℝ):c1D n σ v 0=σ*v 0:=by simp [c1D]
theorem c1D_ne (σ:ℝ) (v:Fin (n+1)→ℝ) {i:Fin (n+1)} (hi:i≠0):c1D n σ v i=v i:=by
 simp [c1D,hi]
theorem c1D_norm {σ:ℝ} (hσ:|σ|=1) (v:Fin (n+1)→ℝ):‖v‖≤‖c1D n σ v‖:=by
 refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i=>?_
 refine le_trans (le_of_eq ?_) (norm_le_pi_norm (c1D n σ v) i)
 by_cases hi:i=0
 · subst hi; rw [c1D_zero,norm_mul,Real.norm_eq_abs σ,hσ,one_mul]
 · rw [c1D_ne _ _ hi]
noncomputable def c1M (z:Fin (n+1)→ℝ):Fin (n+1)→ℝ:=Function.update z 0 ((1-z 0^2)/2)
theorem J94:ContDiff ℝ ∞ (c1M (n:=n)):=by
 refine contDiff_pi.2 fun i=>?_
 by_cases hi:i=0
 · subst hi; simp only [c1M,Function.update_self]; fun_prop
 · simp only [c1M,Function.update_of_ne hi]; fun_prop
theorem J132 {σ:ℝ} {p:Fin (n+1)→ℝ} (hp:p 0 = -σ):HasFDerivAt (c1M (n:=n)) (c1D n σ) p:=by
 refine hasFDerivAt_pi'.2 fun i=>?_
 have hc:∀ j:Fin (n+1),HasFDerivAt (fun z:Fin (n+1)→ℝ=>z j)
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℝ) j) p:=fun j=>hasFDerivAt_apply j p
 by_cases hi:i=0
 · subst hi
   have h1:=(((hc 0).pow 2).const_sub 1).const_mul (1/2)
   have h3:HasFDerivAt (fun z:Fin (n+1)→ℝ=>c1M z 0) _ p:=
     h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z=>by
       simp only [c1M,Function.update_self]; ring)
   refine h3.congr_fderiv ?_
   ext v
   simp [c1D_zero,hp]
   try ring
 · refine ((hc i).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z=>?_)).congr_fderiv ?_
   · simp only [c1M,Function.update_of_ne hi]
   · ext v
     simp [c1D,hi]
theorem K35 {P:ℝ→Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hP:MSm P)
   {f:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ} {O:Set (Fin (n+1)→ℝ)} (hf:ContDiffOn ℝ ∞ f O):
   ContDiffOn ℝ ∞ (fun z=>(P (z 0)).mulVec (f z)) O:=by
 refine contDiffOn_pi.2 fun i=>?_
 simp only [Matrix.mulVec,dotProduct]
 refine ContDiffOn.sum fun j _=>?_
 exact ((hP i j).comp (contDiff_apply ℝ ℝ (0:Fin (n+1)))).contDiffOn.mul (contDiffOn_pi.1 hf j)
theorem K42 {P:ℝ→Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (hP:MSm P)
   {f:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ} {f' D:(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ)}
   {p:Fin (n+1)→ℝ} (hf:HasFDerivAt f f' p) (h0:f p=0)
   (hD:∀ v,(P (p 0)).mulVec (f' v)=D v):HasFDerivAt (fun z=>(P (z 0)).mulVec (f z)) D p:=by
 refine hasFDerivAt_pi'.2 fun i=>?_
 simp only [Matrix.mulVec,dotProduct]
 have h1:∀ j∈(Finset.univ:Finset (Fin (n+1))),HasFDerivAt (fun z:Fin (n+1)→ℝ=>P (z 0) i j*f z j)
     (P (p 0) i j•(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℝ) j).comp f') p:=by
   intro j _
   have h2:HasFDerivAt (fun z:Fin (n+1)→ℝ=>P (z 0) i j) _ p:=
     (((hP i j).comp (contDiff_apply ℝ ℝ (0:Fin (n+1)))).differentiable (by simp) p).hasFDerivAt
   have h3:=h2.mul (hasFDerivAt_pi'.1 hf j)
   rw [h0] at h3
   exact h3.congr_fderiv (by ext v; simp)
 convert HasFDerivAt.fun_sum h1 using 1
 ext v
 rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,←hD v]
 simp [Matrix.mulVec,dotProduct]
theorem K127 {F G:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ} {D:(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ)}
   {p:Fin (n+1)→ℝ} (hF:HasFDerivAt F D p) (hG:HasFDerivAt G D p) (hF0:F p=0) (hG0:G p=0)
   (hD:∀ v,‖v‖≤‖D v‖):
   ∀ᶠ z in nhds p,∀ l∈Set.Icc (0:ℝ) 1,(1-l)•F z+l•G z=0→z=p:=by
 have h1:=(hasFDerivAt_iff_isLittleO.1 hF).def (c:=1/4) (by norm_num)
 have h2:=(hasFDerivAt_iff_isLittleO.1 hG).def (c:=1/4) (by norm_num)
 filter_upwards [h1,h2] with z h1 h2 l hl h
 rw [hF0,sub_zero] at h1
 rw [hG0,sub_zero] at h2
 have h3:D (z-p) = -((1-l)•(F z-D (z-p))+l•(G z-D (z-p))):=by
   have:(1-l)•(F z-D (z-p))+l•(G z-D (z-p))=
     ((1-l)•F z+l•G z)-D (z-p):=by module
   rw [this,h,zero_sub,neg_neg]
 have h4:‖D (z-p)‖≤1/4*‖z-p‖+1/4*‖z-p‖:=by
   rw [h3,norm_neg]
   refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
   · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.2 hl.2)]
     exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hl.1])).trans h1
   · rw [norm_smul,Real.norm_of_nonneg hl.1]
     exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans h2
 have h5:=hD (z-p)
 have h6:‖z-p‖≤0:=by linarith [norm_nonneg (z-p)]
 exact sub_eq_zero.1 (norm_le_zero_iff.1 h6)
theorem K36 {k:ℕ} {P:ℝ→Matrix (Fin k) (Fin k) ℝ} (hP:MSm P):
   ContDiff ℝ ∞ fun t=>(P t).det:=by
 simp only [Matrix.det_apply]
 exact ContDiff.sum fun σ _=>(contDiff_prod fun i _=>hP _ _).const_smul _
theorem K126 {k:ℕ} {P:ℝ→Matrix (Fin k) (Fin k) ℝ} (hP:MSm P) (hd:∀ t,(P t).det≠0):
   MSm fun t=>(P t)⁻¹:=fun i j=>by
 simp only [Matrix.inv_def,Matrix.smul_apply,Matrix.adjugate_apply,Ring.inverse_eq_inv',smul_eq_mul]
 refine ((K36 hP).inv hd).mul (K36 (P:=fun t=>(P t).updateRow j (Pi.single i 1)) fun a b=>?_)
 by_cases ha:a=j
 · subst ha; simp only [Matrix.updateRow_self]; exact contDiff_const
 · simp only [Matrix.updateRow_ne ha]; exact hP a b
end c1ana
end KD
namespace KD
section c1core
variable {n:ℕ}
theorem K113 {K S:Set (Fin (n+1)→ℝ)} (hK:IsClosed K) (hKS:K⊆interior S):
   ∃ β:(Fin (n+1)→ℝ)→ℝ,ContDiff ℝ ∞ β∧(∀ᶠ z in nhdsSet K,β z=1)∧(∀ z,z∉S→β z=0)∧
     ∀ z,β z∈Set.Icc (0:ℝ) 1:=by
 obtain ⟨β,h1,h0,h⟩:=exists_contMDiffMap_one_nhds_of_subset_interior (n:=(⊤:ℕ∞))
   𝓘(ℝ,Fin (n+1)→ℝ) hK hKS
 exact ⟨β,β.contMDiff.contDiff,h1,h0,h⟩
theorem c1_core {f:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ} {O U:Set (Fin (n+1)→ℝ)} (hO:IsOpen O)
   (hU:IsOpen U) (hUO:U⊆O) (hf:ContDiffOn ℝ ∞ f O)
   (hseg:∀ t∈Set.Icc (-1:ℝ) 1,(Pi.single 0 t:Fin (n+1)→ℝ)∈U)
   (h0:f (Pi.single 0 (-1))=0) (h1:f (Pi.single 0 1)=0)
   (hz:∀ z∈U,f z=0→z=Pi.single 0 (-1)∨z=Pi.single 0 1)
   (hdet:(LinearMap.toMatrix' (fderiv ℝ f (Pi.single 0 (-1)):(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det*
     (LinearMap.toMatrix' (fderiv ℝ f (Pi.single 0 1):(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det<0):
   ∃ g:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ,ContDiffOn ℝ ∞ g O∧(∀ z,z∉U→ g z=f z)∧
     ∀ z∈U,g z≠0:=by
 let x:ℝ→Fin (n+1)→ℝ:=fun t=>Pi.single 0 t
 have hx0:∀ t,x t 0=t:=fun t=>by simp [x]
 have hxn:∀ t (i:Fin (n+1)),i≠0→x t i=0:=fun t i hi=>by simp [x,hi]
 have hxs:∀ t,x t=t•(Pi.single 0 1:Fin (n+1)→ℝ):=fun t=>by
   ext i
   by_cases hi:i=0
   · subst hi; simp [x]
   · simp [x,hi]
 have hxd:∀ t,HasDerivAt x (Pi.single 0 1) t:=fun t=>by
   have:=(hasDerivAt_id t).smul_const (Pi.single 0 1:Fin (n+1)→ℝ)
   rw [one_smul] at this
   exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall hxs)
 have hxc:Continuous x:=continuous_iff_continuousAt.2 fun t=>(hxd t).continuousAt
 have hm:(-1:ℝ)∈Set.Icc (-1:ℝ) 1:=⟨le_rfl,by norm_num⟩
 have hp:(1:ℝ)∈Set.Icc (-1:ℝ) 1:=⟨by norm_num,le_rfl⟩
 have hfd:∀ t∈Set.Icc (-1:ℝ) 1,HasFDerivAt f (fderiv ℝ f (x t)) (x t):=fun t ht=>
   ((hf.contDiffAt (hO.mem_nhds (hUO (hseg t ht)))).differentiableAt (by simp)).hasFDerivAt
 set fA:=fderiv ℝ f (x (-1)) with hfA
 set fB:=fderiv ℝ f (x 1) with hfB
 set A:=LinearMap.toMatrix' (fA:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ)) with hA
 set B:=LinearMap.toMatrix' (fB:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ)) with hB
 replace hdet:A.det*B.det<0:=hdet
 have hAu:IsUnit A.det:=isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hdet.ne)
 have hBu:IsUnit B.det:=isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hdet.ne)
 have hAv:∀ v,(A⁻¹).mulVec (fA v)=v:=fun v=>by
   have:fA v=A.mulVec v:=by rw [hA,LinearMap.toMatrix'_mulVec]; rfl
   rw [this,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hAu,Matrix.one_mulVec]
 have hBv:∀ v,(B⁻¹).mulVec (fB v)=v:=fun v=>by
   have:fB v=B.mulVec v:=by rw [hB,LinearMap.toMatrix'_mulVec]; rfl
   rw [this,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hBu,Matrix.one_mulVec]
 obtain ⟨k,hk,hkf,hkm,hkp⟩:=c1_k (φ:=fun t=>f (x t)) (s:=x ⁻¹' O) (hO.preimage hxc)
   (fun t ht=>hUO (hseg t ht)) (hf.continuousOn.comp hxc.continuousOn fun t ht=>ht)
   ((hfd _ hm).comp_hasDerivAt (-1:ℝ) (hxd (-1))) ((hfd _ hp).comp_hasDerivAt (1:ℝ) (hxd 1)) h0 h1
 let N₁:Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=Matrix.diagonal (Function.update 1 0 (-1))*B⁻¹
 have hEd:(Matrix.diagonal (Function.update (1:Fin (n+1)→ℝ) 0 (-1))).det = -1:=by
   rw [Matrix.det_diagonal,Finset.prod_update_of_mem (Finset.mem_univ 0)]; simp
 have hN₁v:∀ v,N₁.mulVec (fB v)=c1D n (-1) v:=fun v=>by
   simp only [N₁]
   rw [←Matrix.mulVec_mulVec,hBv]
   ext i
   rw [Matrix.mulVec_diagonal]
   by_cases hi:i=0
   · subst hi; rw [c1D_zero]; simp
   · rw [c1D_ne _ _ hi]; simp [hi]
 have hNk0:0<(A⁻¹).mulVec (k (-1)) 0:=by
   rw [hkm,Matrix.mulVec_smul,hAv]; simp
 have hNk1:0<N₁.mulVec (k 1) 0:=by
   rw [hkp,Matrix.mulVec_neg,Matrix.mulVec_smul,hN₁v,Pi.neg_apply,Pi.smul_apply,c1D_zero]; simp
 have hNd:0<(A⁻¹).det*N₁.det:=by
   simp only [N₁]
   rw [Matrix.det_mul,hEd,Matrix.det_nonsing_inv,Matrix.det_nonsing_inv,Ring.inverse_eq_inv']
   have h2:A.det⁻¹*(-1*B.det⁻¹) = -(A.det*B.det)⁻¹:=by rw [mul_inv]; ring
   rw [h2]
   exact neg_pos.2 (inv_lt_zero.2 hdet)
 have hkne:∀ t∈Set.Icc (-1:ℝ) 1,k t≠0:=fun t ht h=>by
   have h2:f (x t)=0:=by rw [hkf t ht,h,smul_zero]
   rcases hz _ (hseg t ht) h2 with h3 | h3
   · have h4:t = -1:=by have:=congrFun h3 0; simpa [x] using this
     rw [h4] at h; rw [h,Matrix.mulVec_zero] at hNk0; exact lt_irrefl _ hNk0
   · have h4:t=1:=by have:=congrFun h3 0; simpa [x] using this
     rw [h4] at h; rw [h,Matrix.mulVec_zero] at hNk1; exact lt_irrefl _ hNk1
 obtain ⟨R,hR,hRm,hRp,hRd,hRk⟩:=c1_lift hk (by norm_num:(-1:ℝ)<1) hkne hNd hNk0 hNk1
 let F:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun z=>(R (z 0)).mulVec (f z)
 have hFs:ContDiffOn ℝ ∞ F O:=K35 hR hf
 have hF0:F (x (-1))=0:=by
   change (R _).mulVec (f (Pi.single 0 (-1)))=0
   rw [h0,Matrix.mulVec_zero]
 have hF1:F (x 1)=0:=by
   change (R _).mulVec (f (Pi.single 0 1))=0
   rw [h1,Matrix.mulVec_zero]
 have hM:∀ s:ℝ,s^2=1→c1M (x s)=0:=fun s hs=>by
   ext i
   by_cases hi:i=0
   · subst hi; simp [c1M,hx0,hs]
   · simp [c1M,hi,hxn]
 have hdm:HasFDerivAt F (c1D n 1) (x (-1)):=K42 hR (hfd _ hm) h0 fun v=>by
   rw [hx0,hRm _ le_rfl,←hfA,hAv]
   ext i
   by_cases hi:i=0
   · subst hi; rw [c1D_zero,one_mul]
   · rw [c1D_ne _ _ hi]
 have hdp:HasFDerivAt F (c1D n (-1)) (x 1):=K42 hR (hfd _ hp) h1 fun v=>by
   rw [hx0,hRp _ le_rfl,←hfB,hN₁v]
 have claim:∀ t∈Set.Icc (-1:ℝ) 1,∀ᶠ z in nhds (x t),∀ l∈Set.Icc (0:ℝ) 1,
     (1-l)•F z+l•c1M z=0→z=x (-1)∨z=x 1:=by
   intro t ht
   rcases eq_or_lt_of_le ht.1 with h | h
   · rw [←h]
     filter_upwards [K127 hdm (J132 (by rw [hx0])) hF0 (hM _ (by norm_num))
       (c1D_norm (by norm_num))] with z hz l hl h
     exact Or.inl (hz l hl h)
   rcases eq_or_lt_of_le ht.2 with h' | h'
   · rw [h']
     filter_upwards [K127 hdp (J132 (by rw [hx0]; norm_num)) hF1 (hM _ (by norm_num))
       (c1D_norm (by norm_num))] with z hz l hl h
     exact Or.inr (hz l hl h)
   have ht2:0<1-t^2:=by nlinarith
   have c1:ContinuousAt (fun z=>F z 0) (x t):=(continuous_apply 0).continuousAt.comp
     (hFs.continuousOn.continuousAt (hO.mem_nhds (hUO (hseg t ht))))
   have c2:ContinuousAt (fun z=>c1M z 0) (x t):=
     ((continuous_apply 0).comp J94.continuous).continuousAt
   have p1:0<F (x t) 0:=by
     have:F (x t)=(1-t^2)•(R t).mulVec (k t):=by
       simp only [F]
       rw [hx0,←Matrix.mulVec_smul,←hkf t ht]
     rw [this,Pi.smul_apply,smul_eq_mul]
     exact mul_pos ht2 (hRk t ht)
   have p2:0<c1M (x t) 0:=by simp only [c1M,Function.update_self,hx0]; linarith
   filter_upwards [c1.eventually (lt_mem_nhds p1),c2.eventually (lt_mem_nhds p2)] with z q1 q2 l hl h
   exfalso
   have h3:=congrFun h 0
   simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h3
   rcases eq_or_lt_of_le hl.1 with h4 | h4
   · rw [←h4] at h3; linarith
   · nlinarith [mul_nonneg (sub_nonneg.2 hl.2) q1.le,mul_pos h4 q2]
 let K:Set (Fin (n+1)→ℝ):=x '' Set.Icc (-1:ℝ) 1
 have hK:IsClosed K:=(isCompact_Icc.image hxc).isClosed
 let S:Set (Fin (n+1)→ℝ):={z | z∈U∧∀ l∈Set.Icc (0:ℝ) 1,
     (1-l)•F z+l•c1M z=0→z=x (-1)∨z=x 1}
 have hKS:K⊆interior S:=by
   rintro _ ⟨t,ht,rfl⟩
   rw [mem_interior_iff_mem_nhds]
   exact Filter.inter_mem (hU.mem_nhds (hseg t ht)) (claim t ht)
 obtain ⟨β,hβ,hβ1,hβ0,hβI⟩:=K113 hK hKS
 obtain ⟨γ,hγ,hγ1,hγ0,hγI⟩:=K113 (S:={z | β z=1}) hK (subset_interior_iff_mem_nhdsSet.2 hβ1)
 have hγK:∀ z∈K,γ z=1:=fun z hz=>hγ1.self_of_nhdsSet z hz
 have hmK:x (-1)∈K:=⟨_,hm,rfl⟩
 have hpK:x 1∈K:=⟨_,hp,rfl⟩
 let H:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun z=>
   β z•(c1M z-γ z•(Pi.single 0 1:Fin (n+1)→ℝ)-F z)
 have hH:ContDiffOn ℝ ∞ H O:=hβ.contDiffOn.smul
   (((J94.sub (hγ.smul contDiff_const)).contDiffOn).sub hFs)
 have hoff:∀ z,z∉S→f z+((R (z 0))⁻¹).mulVec (H z)=f z:=fun z hz=>by
   simp only [H]
   rw [hβ0 z hz,zero_smul,Matrix.mulVec_zero,add_zero]
 refine ⟨fun z=>f z+((R (z 0))⁻¹).mulVec (H z),hf.add (K35 (K126 hR hRd) hH),
   fun z hz=>hoff z fun h=>hz h.1,fun z hzU hg=>?_⟩
 by_cases hzS:z∈S
 · have e1:F z+H z=0:=by
     have h2:=congrArg (R (z 0)).mulVec hg
     simp only at h2
     rwa [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hRd _)),
       Matrix.one_mulVec,Matrix.mulVec_zero] at h2
   by_cases hγz:γ z=0
   · have e2:(1-β z)•F z+β z•c1M z=0:=by
       rw [←e1]
       simp only [H,hγz,zero_smul,sub_zero]
       module
     rcases hzS.2 _ (hβI z) e2 with h | h
     · rw [h,hγK _ hmK] at hγz; exact one_ne_zero hγz
     · rw [h,hγK _ hpK] at hγz; exact one_ne_zero hγz
   · have hβz:β z=1:=by
       by_contra h
       exact hγz (hγ0 z h)
     have e2:c1M z-γ z•(Pi.single 0 1:Fin (n+1)→ℝ)=0:=by
       rw [←e1]
       simp only [H,hβz,one_smul]
       module
     have e3:(1-z 0^2)/2=γ z:=by
       have:=congrFun e2 0
       simp only [Pi.sub_apply,Pi.smul_apply,c1M,Function.update_self,Pi.single_eq_same,smul_eq_mul,
         mul_one,Pi.zero_apply] at this
       linarith
     have e4:z=x (z 0):=by
       ext i
       by_cases hi:i=0
       · subst hi; rw [hx0]
       · have:=congrFun e2 i
         simp only [Pi.sub_apply,Pi.smul_apply,c1M,Function.update_of_ne hi,Pi.single_eq_of_ne hi,
           smul_eq_mul,mul_zero,sub_zero,Pi.zero_apply] at this
         rw [this,hxn _ _ hi]
     by_cases hzI:z 0∈Set.Icc (-1:ℝ) 1
     · have:γ z=1:=hγK z ⟨z 0,hzI,e4.symm⟩
       rw [this] at e3
       nlinarith [sq_nonneg (z 0)]
     · have h3:=(hγI z).1
       refine hzI (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_))
       nlinarith
 · replace hg:f z+((R (z 0))⁻¹).mulVec (H z)=0:=hg
   rw [hoff z hzS] at hg
   rcases hz z hzU hg with h | h
   · exact hzS (h ▸ interior_subset (hKS hmK))
   · exact hzS (h ▸ interior_subset (hKS hpK))
end c1core
section c1fin
theorem c1_seg {n:ℕ} {f:(Fin (n+1)→ℝ)→((Fin (n+1)→ℝ) →L[ℝ] ℝ)} {O U:Set (Fin (n+1)→ℝ)}
   (hO:IsOpen O) (hf:ContDiffOn ℝ ∞ f O) (hU:IsOpen U) (hbO:U⊆O)
   {p q:Fin (n+1)→ℝ} (hs:segment ℝ p q⊆U) (hpq:p≠q)
   (hfp:f p=0) (hfq:f q=0) (hz:∀ z∈U,f z=0→z=p∨z=q)
   (hdet:(jac f p).det*(jac f q).det<0):
   ∃ g:(Fin (n+1)→ℝ)→((Fin (n+1)→ℝ) →L[ℝ] ℝ),ContDiffOn ℝ ∞ g O∧
     (∀ z,z∉U→ g z=f z)∧∀ z∈U,g z≠0:=by
 have hp:p∈U:=hs (left_mem_segment ℝ p q)
 have hq:q∈U:=hs (right_mem_segment ℝ p q)
 let T:(Fin (n+1)→ℝ) ≃L[ℝ] ((Fin (n+1)→ℝ) →L[ℝ] ℝ):=
   (((Pi.basisFun ℝ (Fin (n+1))).constr (M':=ℝ) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
 have hT:∀ w i,T w (Pi.single i 1)=w i:=fun w i=>by
   have:=(Pi.basisFun ℝ (Fin (n+1))).constr_basis ℝ w i
   rw [Pi.basisFun_apply] at this
   exact this
 have hTs:∀ u i,T.symm u i=u (Pi.single i 1):=fun u i=>
   (hT _ i).symm.trans (by rw [T.apply_symm_apply])
 have hv:(1/2:ℝ)•(q-p)≠0:=smul_ne_zero (by norm_num) (sub_ne_zero.2 hpq.symm)
 have he:(Pi.single 0 1:Fin (n+1)→ℝ)≠0:=fun h=>by
   have:=congrFun h 0; simp at this
 obtain ⟨L,hL⟩:=SeparatingDual.exists_continuousLinearEquiv_apply_eq (R:=ℝ) he hv
 let c₀:Fin (n+1)→ℝ:=(1/2:ℝ)•(p+q)
 let A:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun y=>c₀+L y
 have hA:ContDiff ℝ ∞ A:=contDiff_const.add L.contDiff
 let A':(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun z=>L.symm (z-c₀)
 have hA':ContDiff ℝ ∞ A':=L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
 have hAA':∀ z,A (A' z)=z:=fun z=>by simp [A,A']
 have hAi:∀ y y',A y=A y'→y=y':=fun y y' h=>L.injective (add_left_cancel h)
 have hAx:∀ t:ℝ,A (Pi.single 0 t)=((1-t)/2)•p+((1+t)/2)•q:=fun t=>by
   have:(Pi.single 0 t:Fin (n+1)→ℝ)=t•Pi.single 0 1:=by
     ext i
     by_cases hi:i=0
     · subst hi; simp
     · simp [hi]
   simp only [A,c₀]
   rw [this,map_smul,hL]
   module
 have hAm:A (Pi.single 0 (-1))=p:=by rw [hAx]; module
 have hAp:A (Pi.single 0 1)=q:=by rw [hAx]; module
 let F:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun y=>T.symm (f (A y))
 have hFd:∀ y,A y∈O→(LinearMap.toMatrix' (fderiv ℝ F y:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det=
     (jac f (A y)).det*(LinearMap.toMatrix' (L:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det:=by
   intro y hy
   have h1:HasFDerivAt f (fderiv ℝ f (A y)) (A y):=
     ((hf.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
   have h2:HasFDerivAt A (L:(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ)) y:=
     L.hasFDerivAt.const_add c₀
   have h3:HasFDerivAt F ((T.symm:((Fin (n+1)→ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin (n+1)→ℝ)).comp
       ((fderiv ℝ f (A y)).comp (L:(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ)))) y:=
     T.symm.hasFDerivAt.comp y (h1.comp y h2)
   let G:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ):=
     ((T.symm:((Fin (n+1)→ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin (n+1)→ℝ)).comp (fderiv ℝ f (A y)):
       (Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ))
   have h4:(fderiv ℝ F y:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))=
       G.comp (L:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ)):=by
     rw [h3.fderiv]; rfl
   have h5:LinearMap.toMatrix' G=(jac f (A y)).transpose:=by
     ext i j
     rw [Matrix.transpose_apply,LinearMap.toMatrix'_apply]
     exact hTs _ _
   rw [h4,LinearMap.toMatrix'_comp,Matrix.det_mul,h5,Matrix.det_transpose]
 obtain ⟨g,hg,hgo,hgz⟩:=c1_core (f:=F) (O:=A ⁻¹' O) (U:=A ⁻¹' U)
   (hO.preimage hA.continuous) (hU.preimage hA.continuous) (Set.preimage_mono hbO)
   (T.symm.contDiff.comp_contDiffOn (hf.comp hA.contDiffOn fun y hy=>hy))
   (fun t ht=>by
     change A (Pi.single 0 t)∈U
     rw [hAx]
     exact hs ⟨_,_,by linarith [ht.2],by linarith [ht.1],by ring,rfl⟩)
   (by simp only [F]; rw [hAm,hfp,_root_.map_zero]) (by simp only [F]; rw [hAp,hfq,_root_.map_zero])
   (fun y hy h=>by
     have h1:f (A y)=0:=T.symm.injective (by rw [_root_.map_zero]; exact h)
     rcases hz _ hy h1 with h2 | h2
     · exact Or.inl (hAi _ _ (h2.trans hAm.symm))
     · exact Or.inr (hAi _ _ (h2.trans hAp.symm)))
   (by
     rw [hFd _ (by rw [hAm]; exact hbO hp),hFd _ (by rw [hAp]; exact hbO hq),hAm,hAp]
     have hLd:(LinearMap.toMatrix' (L:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det≠0:=by
       rw [LinearMap.det_toMatrix']
       exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
     have:∀ a b d:ℝ,a*d*(b*d)=a*b*d^2:=fun a b d=>by ring
     rw [this]
     exact mul_neg_of_neg_of_pos hdet (by positivity))
 have hgF:∀ z,z∉U→T (g (A' z))=f z:=fun z hz'=>by
   rw [hgo (A' z) (by change A (A' z)∉U; rwa [hAA'])]
   simp only [F]
   rw [hAA',T.apply_symm_apply]
 refine ⟨fun z=>T (g (A' z)),T.contDiff.comp_contDiffOn (hg.comp hA'.contDiffOn fun z hz'=>?_),
   hgF,fun z hz' h=>?_⟩
 · change A (A' z)∈O
   rwa [hAA']
 · refine hgz (A' z) (by change A (A' z)∈U; rwa [hAA']) (T.injective ?_)
   rw [_root_.map_zero]; exact h
end c1fin
end KD
namespace KD
section c2loc
variable {n:ℕ}
theorem K163 (c:Fin (n+1)→ℝ) {r:ℝ} (hr:0< r):
   ∃ δ:ℝ,0<δ∧δ≤ r∧∀ y∈Metric.ball c δ,∀ y'∈Metric.ball c δ,
     ∃ φ:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ,ContDiff ℝ ∞ φ∧Function.Bijective φ∧
       (∀ z,z∉Metric.closedBall c r→φ z=z)∧φ y=y'∧
       ∀ z,0<(LinearMap.toMatrix' (fderiv ℝ φ z:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det:=by
 let β:ContDiffBump c:=⟨r/2,r,by linarith,by linarith⟩
 have hβ:ContDiff ℝ ∞ (β:(Fin (n+1)→ℝ)→ℝ):=β.contDiff
 obtain ⟨C,hC⟩:=hβ.lipschitzWith_of_hasCompactSupport β.hasCompactSupport (by simp)
 have hC0:(0:ℝ)≤C:=C.2
 have hδ:0< min (r/2) (1/(4*((C:ℝ)+1))):=lt_min (by linarith) (by positivity)
 refine ⟨min (r/2) (1/(4*((C:ℝ)+1))),hδ,(min_le_left _ _).trans (by linarith),fun y hy y' hy'=>?_⟩
 have hv:(C:ℝ)*‖y'-y‖≤1/2:=by
   have h1:‖y'-y‖≤2*(1/(4*((C:ℝ)+1))):=by
     rw [Metric.mem_ball] at hy hy'
     rw [←dist_eq_norm]
     have:=dist_triangle_right y' y c
     have:=min_le_right (r/2) (1/(4*((C:ℝ)+1)))
     linarith
   calc (C:ℝ)*‖y'-y‖≤C*(2*(1/(4*((C:ℝ)+1)))):=mul_le_mul_of_nonneg_left h1 hC0
     _≤1/2:=by
       rw [show (C:ℝ)*(2*(1/(4*((C:ℝ)+1))))=C/(2*(C+1)) by field_simp; ring,
         div_le_div_iff₀ (by positivity) (by norm_num)]
       linarith
 let φ:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun z=>z+β z•(y'-y)
 have hφ:ContDiff ℝ ∞ φ:=contDiff_id.add (hβ.smul contDiff_const)
 have happ:ApproximatesLinearOn φ
     ((ContinuousLinearEquiv.refl ℝ (Fin (n+1)→ℝ)):(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ))
     Set.univ (1/2:NNReal):=by
   intro a _ b _
   have h1:φ a-φ b-((ContinuousLinearEquiv.refl ℝ (Fin (n+1)→ℝ):
       (Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ))) (a-b)=(β a-β b)•(y'-y):=by
     simp only [φ,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.id_apply]
     module
   rw [h1,norm_smul]
   have h2:=hC.dist_le_mul a b
   rw [dist_eq_norm,dist_eq_norm] at h2
   calc ‖β a-β b‖*‖y'-y‖≤(C*‖a-b‖)*‖y'-y‖:=mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
     _=(C*‖y'-y‖)*‖a-b‖:=by ring
     _≤1/2*‖a-b‖:=mul_le_mul_of_nonneg_right hv (norm_nonneg _)
     _=_:=by simp
 have hbij:Function.Bijective φ:=by
   have h3:‖((ContinuousLinearEquiv.refl ℝ (Fin (n+1)→ℝ)).symm:
       (Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ))‖₊=1:=ContinuousLinearMap.nnnorm_id
   have h4:=(happ.toHomeomorph φ (Or.inr (by rw [h3,inv_one]; exact NNReal.half_lt_self one_ne_zero))).bijective
   exact h4
 refine ⟨φ,hφ,hbij,fun z hz=>?_,?_,fun z=>?_⟩
 · have:β z=0:=β.zero_of_le_dist (by rw [Metric.mem_closedBall,not_le] at hz; exact hz.le)
   simp only [φ,this,zero_smul,add_zero]
 · have:β y=1:=β.one_of_mem_closedBall (Metric.ball_subset_closedBall
     (Metric.ball_subset_ball (min_le_left _ _) hy))
   simp only [φ,this,one_smul,add_sub_cancel]
 · have h1:HasFDerivAt (β:(Fin (n+1)→ℝ)→ℝ) (fderiv ℝ β z) z:=
     (hβ.differentiable (by simp) z).hasFDerivAt
   have h2:HasFDerivAt φ (ContinuousLinearMap.id ℝ (Fin (n+1)→ℝ)+(fderiv ℝ β z).smulRight (y'-y)) z:=
     (hasFDerivAt_id z).add (h1.smul_const (y'-y))
   have h5:∀ j,(fun j'=>if j'=j then (1:ℝ) else 0)=(Pi.single j 1:Fin (n+1)→ℝ):=fun j=>by
     ext j'; simp [Pi.single_apply]
   have h6:LinearMap.toMatrix' (fderiv ℝ φ z:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))=
       1+Matrix.replicateCol Unit (y'-y)*Matrix.replicateRow Unit fun j=>fderiv ℝ β z (Pi.single j 1):=by
     rw [h2.fderiv]
     ext i j
     simp [LinearMap.toMatrix'_apply,h5,Matrix.mul_apply,Matrix.one_apply,Pi.single_apply,mul_comm]
   have h7:(fun j=>fderiv ℝ β z (Pi.single j 1)) ⬝ᵥ (y'-y)=fderiv ℝ β z (y'-y):=by
     conv_rhs=>rw [←Finset.univ_sum_single (y'-y),_root_.map_sum]
     refine Finset.sum_congr rfl fun j _=>?_
     have:(Pi.single j ((y'-y) j):Fin (n+1)→ℝ)=(y'-y) j•Pi.single j 1:=by
       ext i; simp [Pi.single_apply]
     rw [this,map_smul,smul_eq_mul,mul_comm]
   rw [h6,Matrix.det_one_add_replicateCol_mul_replicateRow,h7]
   have h8:|fderiv ℝ β z (y'-y)|≤C*‖y'-y‖:=
     ((fderiv ℝ β z).le_opNorm _).trans
       (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _))
   have:=neg_abs_le (fderiv ℝ β z (y'-y))
   linarith
theorem K105 {f:(Fin (n+1)→ℝ)→((Fin (n+1)→ℝ) →L[ℝ] ℝ)}
   {φ:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ} {z:Fin (n+1)→ℝ} (hf:DifferentiableAt ℝ f (φ z))
   (hφ:DifferentiableAt ℝ φ z):
   (jac (fun z=>f (φ z)) z).det=
     (LinearMap.toMatrix' (fderiv ℝ φ z:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det*(jac f (φ z)).det:=by
 have h1:HasFDerivAt (fun z=>f (φ z)) ((fderiv ℝ f (φ z)).comp (fderiv ℝ φ z)) z:=
   hf.hasFDerivAt.comp z hφ.hasFDerivAt
 have h5:∀ j,(fun j'=>if j'=j then (1:ℝ) else 0)=(Pi.single j 1:Fin (n+1)→ℝ):=fun j=>by
   ext j'; simp [Pi.single_apply]
 have h2:jac (fun z=>f (φ z)) z=(LinearMap.toMatrix' (fderiv ℝ φ z:
     (Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).transpose*jac f (φ z):=by
   ext i j
   simp only [jac,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,LinearMap.toMatrix'_apply,h5]
   rw [h1.fderiv,ContinuousLinearMap.comp_apply]
   generalize hw:fderiv ℝ φ z (Pi.single i 1)=w
   conv_lhs=>rw [←Finset.univ_sum_single w,_root_.map_sum,_root_.sum_apply]
   refine Finset.sum_congr rfl fun k _=>?_
   have:(Pi.single k (w k):Fin (n+1)→ℝ)=w k•Pi.single k 1:=by
     ext i; simp [Pi.single_apply]
   rw [this,map_smul]
   change w k*_=_
   simp [hw]
 rw [h2,Matrix.det_mul,Matrix.det_transpose]
end c2loc
end KD
namespace KD
section c2man
variable {n:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin (n+1)→ℝ) M] [IsManifold 𝓘(ℝ,Fin (n+1)→ℝ) ∞ M]
theorem K3 (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ) (p:M) {z:Fin (n+1)→ℝ}
   (hz:z∈(chartAt (Fin (n+1)→ℝ) p).target):
   oneAt θ ((chartAt (Fin (n+1)→ℝ) p).symm z)=0↔localOne p θ z=0:=by
 constructor
 · intro h; rw [localOne,h,ContinuousLinearMap.zero_comp]
 · intro h
   refine ContinuousLinearMap.ext fun v=>?_
   have h1:=congrArg (fun u:(Fin (n+1)→ℝ) →L[ℝ] ℝ=>u (dE p ((chartAt (Fin (n+1)→ℝ) p).symm z) v)) h
   simp only [localOne,ContinuousLinearMap.comp_apply] at h1
   rw [J16 p hz] at h1
   exact h1
theorem K76 {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ) (p:M)
   {K:Set (Fin (n+1)→ℝ)} (hK:IsCompact K) (hKt:K⊆(chartAt (Fin (n+1)→ℝ) p).target)
   {g:(Fin (n+1)→ℝ)→((Fin (n+1)→ℝ) →L[ℝ] ℝ)}
   (hg:ContDiffOn ℝ ∞ g (chartAt (Fin (n+1)→ℝ) p).target)
   (hgK:∀ z∈(chartAt (Fin (n+1)→ℝ) p).target,z∉K→ g z=localOne p θ z)
   (hnd:∀ z∈K,g z=0→(jac g z).det≠0):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧
     (∀ x,x∉(chartAt (Fin (n+1)→ℝ) p).symm '' K→ oneAt θ' x=oneAt θ x∧zdet θ' x=zdet θ x)∧
     ∀ z∈(chartAt (Fin (n+1)→ℝ) p).target,
       (oneAt θ' ((chartAt (Fin (n+1)→ℝ) p).symm z)=0↔g z=0)∧
       (g z=0→∃ c:ℝ,0<c∧zdet θ' ((chartAt (Fin (n+1)→ℝ) p).symm z)=c*(jac g z).det):=by
 obtain ⟨θ',hs,hl,ho⟩:=glue_one hθ.smooth p hK hKt hg hgK
 have hC:IsClosed ((chartAt (Fin (n+1)→ℝ) p).symm '' K):=
   (hK.image_of_continuousOn ((chartAt (Fin (n+1)→ℝ) p).continuousOn_symm.mono hKt)).isClosed
 have hoff:∀ x,x∉(chartAt (Fin (n+1)→ℝ) p).symm '' K→
     oneAt θ' x=oneAt θ x∧zdet θ' x=zdet θ x:=fun x hx=>by
   refine ⟨ho x hx,?_⟩
   have hxt:=mem_chart_target (Fin (n+1)→ℝ) x
   have h1:∀ᶠ z in nhds (chartAt (Fin (n+1)→ℝ) x x),(chartAt (Fin (n+1)→ℝ) x).symm z∈
       ((chartAt (Fin (n+1)→ℝ) p).symm '' K)ᶜ:=by
     refine ((chartAt (Fin (n+1)→ℝ) x).continuousAt_symm hxt).eventually (hC.isOpen_compl.mem_nhds ?_)
     rw [(chartAt (Fin (n+1)→ℝ) x).left_inv (mem_chart_source _ x)]
     exact hx
   have h2:localOne x θ' =ᶠ[nhds (chartAt (Fin (n+1)→ℝ) x x)] localOne x θ:=by
     filter_upwards [h1] with z hz
     have h3:oneAt θ' ((chartAt (Fin (n+1)→ℝ) x).symm z)=oneAt θ ((chartAt (Fin (n+1)→ℝ) x).symm z):=
       ho _ hz
     rw [localOne,localOne,h3]
   simp only [zdet,jac,h2.fderiv_eq]
 have hin:∀ z∈(chartAt (Fin (n+1)→ℝ) p).target,
       (oneAt θ' ((chartAt (Fin (n+1)→ℝ) p).symm z)=0↔g z=0)∧
       (g z=0→∃ c:ℝ,0<c∧zdet θ' ((chartAt (Fin (n+1)→ℝ) p).symm z)=c*(jac g z).det):=
   fun z hz=>by
   refine ⟨by rw [K3 θ' p hz,hl z hz],fun h=>?_⟩
   obtain ⟨c,hc,h1⟩:=zdet_chart hs p hz (by rw [hl z hz,h])
   refine ⟨c,hc,h1.trans ?_⟩
   have h2:localOne p θ' =ᶠ[nhds z] g:=by
     filter_upwards [(chartAt (Fin (n+1)→ℝ) p).open_target.mem_nhds hz] with w hw using hl w hw
   simp only [jac,h2.fderiv_eq]
 refine ⟨θ',⟨hs,fun x hx=>?_⟩,hoff,hin⟩
 by_cases h:x∈(chartAt (Fin (n+1)→ℝ) p).symm '' K
 · obtain ⟨z,hz,rfl⟩:=h
   have h1:=((hin z (hKt hz)).1).1 hx
   obtain ⟨c,hc,h2⟩:=(hin z (hKt hz)).2 h1
   rw [h2]
   exact mul_ne_zero hc.ne' (hnd z hz h1)
 · rw [(hoff x h).2]
   exact hθ.nondeg x (by rw [←(hoff x h).1]; exact hx)
theorem K103 {x y:ℝ} (h:x*y<0):(SignType.sign x:ℤ)+(SignType.sign y:ℤ)=0:=by
 rcases mul_neg_iff.1 h with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw [sign_pos h1,sign_neg h2]; rfl
 · rw [sign_neg h1,sign_pos h2]; rfl
theorem K40 (p:M) {K:Set (Fin (n+1)→ℝ)} (hK:IsPreconnected K)
   (hKt:K⊆(chartAt (Fin (n+1)→ℝ) p).target) {W:Set M} (hW:IsClopen W) {a b:Fin (n+1)→ℝ}
   (ha:a∈K) (hb:b∈K) (h:(chartAt (Fin (n+1)→ℝ) p).symm a∈W):
   (chartAt (Fin (n+1)→ℝ) p).symm b∈W:=
 (hK.image _ ((chartAt (Fin (n+1)→ℝ) p).continuousOn_symm.mono hKt)).subset_isClopen hW
   ⟨_,⟨a,ha,rfl⟩,h⟩ ⟨b,hb,rfl⟩
theorem c2_cancel {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ) (p:M)
   {c:Fin (n+1)→ℝ} {r R:ℝ} (hrR:r<R) (hR:Metric.closedBall c R⊆(chartAt (Fin (n+1)→ℝ) p).target)
   {a₀ b₀:Fin (n+1)→ℝ} (ha₀:a₀∈Metric.closedBall c r) (hb₀:b₀∈Metric.closedBall c r)
   (hza:oneAt θ ((chartAt (Fin (n+1)→ℝ) p).symm a₀)=0)
   (hzb:oneAt θ ((chartAt (Fin (n+1)→ℝ) p).symm b₀)=0)
   (hsg:zdet θ ((chartAt (Fin (n+1)→ℝ) p).symm a₀)*zdet θ ((chartAt (Fin (n+1)→ℝ) p).symm b₀)<0):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧
     (∀ W:Set M,IsClopen W→scount θ' W=scount θ W)∧(zeros θ').ncard<(zeros θ).ncard:=by
 set e:=chartAt (Fin (n+1)→ℝ) p with he
 have hfin:(zeros θ).Finite:=zeros_finite hθ
 have hrt:Metric.closedBall c r⊆e.target:=(Metric.closedBall_subset_closedBall hrR.le).trans hR
 let Z:Set (Fin (n+1)→ℝ):={z | z∈e.target∧oneAt θ (e.symm z)=0}
 have hZ:Z.Finite:=by
   refine Set.Finite.of_finite_image (f:=e.symm) (hfin.subset ?_) (e.symm.injOn.mono fun z hz=>hz.1)
   rintro _ ⟨z,hz,rfl⟩
   exact hz.2
 let s:(Fin (n+1)→ℝ)→ℝ:=fun z=>zdet θ (e.symm z)
 have hs0:∀ z∈Z,s z≠0:=fun z hz=>hθ.nondeg _ hz.2
 let T:Set ((Fin (n+1)→ℝ) × (Fin (n+1)→ℝ)):=
   {ab | ab∈Z ×ˢ Z∧(ab.1∈Metric.closedBall c r∧ab.2∈Metric.closedBall c r)∧s ab.1*s ab.2<0}
 have hT:T.Finite:=(hZ.prod hZ).subset fun ab h=>h.1
 obtain ⟨⟨a,b⟩,⟨⟨haZ,hbZ⟩,⟨har,hbr⟩,hab⟩,hmin⟩:=Set.exists_min_image T (fun ab=>dist ab.1 ab.2) hT
   ⟨(a₀,b₀),⟨⟨hrt ha₀,hza⟩,⟨hrt hb₀,hzb⟩⟩,⟨ha₀,hb₀⟩,hsg⟩
 simp only at haZ hbZ har hbr hab hmin
 have hne:a≠b:=fun h=>by rw [h] at hab; exact absurd hab (not_lt.2 (mul_self_nonneg _))
 have hsr:segment ℝ a b⊆Metric.closedBall c r:=(convex_closedBall c r).segment_subset har hbr
 have hseg:∀ z∈segment ℝ a b,z∈Z→z=a∨z=b:=by
   intro z hz hzZ
   by_contra hcon
   rw [not_or] at hcon
   have hd:=dist_add_dist_of_mem_segment hz
   have h1:0<dist a z:=dist_pos.2 (Ne.symm hcon.1)
   have h2:0<dist z b:=dist_pos.2 hcon.2
   rcases lt_or_gt_of_ne (mul_ne_zero (hs0 a haZ) (hs0 z hzZ)) with h | h
   · have:=hmin (a,z) ⟨⟨haZ,hzZ⟩,⟨har,hsr hz⟩,h⟩
     simp only at this; linarith
   · have h3:s z*s b<0:=by
       have h4:(s a*s z)*(s z*s b)<0:=by
         have h5:(s a*s z)*(s z*s b)=(s z)^2*(s a*s b):=by ring
         rw [h5]; exact mul_neg_of_pos_of_neg (by have:=hs0 z hzZ; positivity) hab
       exact neg_of_mul_neg_right h4 h.le
     have:=hmin (z,b) ⟨⟨hzZ,hbZ⟩,⟨hsr hz,hbr⟩,h3⟩
     simp only at this; linarith
 let U:Set (Fin (n+1)→ℝ):=Metric.ball c R∩(Z \ {a,b})ᶜ
 have hU:IsOpen U:=Metric.isOpen_ball.inter (hZ.subset Set.sdiff_subset).isClosed.isOpen_compl
 have hsegc:IsCompact (segment ℝ a b):=by
   rw [segment_eq_image]
   exact isCompact_Icc.image (by fun_prop)
 obtain ⟨V,hV,hsV,hVU,hVc⟩:=exists_open_between_and_isCompact_closure hsegc hU fun z hz=>
   ⟨Metric.closedBall_subset_ball hrR (hsr hz),fun h=>by
     rcases hseg z hz h.1 with h1 | h1
     · exact h.2 (Or.inl h1)
     · exact h.2 (Or.inr h1)⟩
 have hUt:U⊆e.target:=fun z hz=>hR (Metric.ball_subset_closedBall hz.1)
 have hUz:∀ z∈U,localOne p θ z=0→z=a∨z=b:=fun z hz h=>by
   by_contra hcon
   exact hz.2 ⟨⟨hUt hz,(K3 θ p (hUt hz)).2 h⟩,hcon⟩
 have haV:a∈V:=hsV (left_mem_segment ℝ a b)
 have hbV:b∈V:=hsV (right_mem_segment ℝ a b)
 have hfa:localOne p θ a=0:=(K3 θ p haZ.1).1 haZ.2
 have hfb:localOne p θ b=0:=(K3 θ p hbZ.1).1 hbZ.2
 obtain ⟨ca,hca,hda⟩:=zdet_chart hθ.smooth p haZ.1 hfa
 obtain ⟨cb,hcb,hdb⟩:=zdet_chart hθ.smooth p hbZ.1 hfb
 have hf:ContDiffOn ℝ ∞ (localOne p θ) e.target:=fun z hz=>(hθ.smooth.contDiffAt p hz).contDiffWithinAt
 obtain ⟨g,hg,hgo,hgz⟩:=c1_seg e.open_target hf hV ((subset_closure.trans hVU).trans hUt) hsV hne hfa hfb
   (fun z hz h=>hUz z (hVU (subset_closure hz)) h) (by
     have h1:s a*s b=(ca*cb)*((jac (localOne p θ) a).det*(jac (localOne p θ) b).det):=by
       simp only [s]; rw [hda,hdb]; ring
     rw [h1] at hab
     exact neg_of_mul_neg_right hab (mul_pos hca hcb).le)
 have hgK:∀ z∈closure V,g z≠0:=fun z hz h=>by
   by_cases hzV:z∈V
   · exact hgz z hzV h
   · rw [hgo z hzV] at h
     rcases hUz z (hVU hz) h with h1 | h1
     · exact hzV (h1 ▸ haV)
     · exact hzV (h1 ▸ hbV)
 obtain ⟨θ',hθ',hoff,hin⟩:=K76 hθ p hVc (hVU.trans hUt) hg
   (fun z _ hz=>hgo z fun h=>hz (subset_closure h)) fun z hz h=>absurd h (hgK z hz)
 have hAB:e.symm a≠e.symm b:=fun h=>hne (e.symm.injOn haZ.1 hbZ.1 h)
 have hz':zeros θ=zeros θ'∪{e.symm a,e.symm b}:=by
   ext x
   by_cases hx:x∈e.symm '' closure V
   · obtain ⟨z,hz,rfl⟩:=hx
     have h1:e.symm z∉zeros θ':=fun h=>hgK z hz ((hin z (hUt (hVU hz))).1.1 h)
     constructor
     · intro h
       refine Or.inr ?_
       rcases hUz z (hVU hz) ((K3 θ p (hUt (hVU hz))).1 h) with h2 | h2
       · exact Or.inl (by rw [h2])
       · exact Or.inr (by rw [h2]; rfl)
     · rintro (h | h | h)
       · exact absurd h h1
       · rw [h]; exact haZ.2
       · rw [Set.mem_singleton_iff.1 h]; exact hbZ.2
   · constructor
     · intro h; exact Or.inl (((hoff x hx).1).trans h)
     · rintro (h | h | h)
       · exact ((hoff x hx).1).symm.trans h
       · exact absurd ⟨a,subset_closure haV,h.symm⟩ hx
       · exact absurd ⟨b,subset_closure hbV,(Set.mem_singleton_iff.1 h).symm⟩ hx
 have hdj:∀ x∈zeros θ',x∉e.symm '' closure V:=by
   rintro _ hx ⟨z,hz,rfl⟩
   exact hgK z hz ((hin z (hUt (hVU hz))).1.1 hx)
 have hfin':(zeros θ').Finite:=zeros_finite hθ'
 have hdis:Disjoint (zeros θ') {e.symm a,e.symm b}:=by
   rw [Set.disjoint_right]
   rintro x (h | h) hx
   · exact hdj x hx ⟨a,subset_closure haV,h.symm⟩
   · exact hdj x hx ⟨b,subset_closure hbV,(Set.mem_singleton_iff.1 h).symm⟩
 refine ⟨θ',hθ',fun W hW=>?_,?_⟩
 · have h1:zeros θ∩W=(zeros θ'∩W)∪({e.symm a,e.symm b}∩W):=by
     rw [hz',Set.union_inter_distrib_right]
   rw [scount,scount,h1,finsum_mem_union (hdis.mono Set.inter_subset_left Set.inter_subset_left)
     (hfin'.subset Set.inter_subset_left) (((Set.finite_singleton _).insert _).subset Set.inter_subset_left)]
   have h2:∑ᶠ x∈zeros θ'∩W,(SignType.sign (zdet θ' x):ℤ)=
       ∑ᶠ x∈zeros θ'∩W,(SignType.sign (zdet θ x):ℤ):=
     finsum_mem_congr rfl fun x hx=>by rw [(hoff x (hdj x hx.1)).2]
   rw [h2,left_eq_add]
   have hpc:IsPreconnected (Metric.closedBall c r):=(convex_closedBall c r).isPreconnected
   by_cases haW:e.symm a∈W
   · have hbW:e.symm b∈W:=K40 p hpc hrt hW har hbr haW
     rw [Set.inter_eq_left.2 (by rintro x (h | h); exacts [h ▸ haW,(Set.mem_singleton_iff.1 h) ▸ hbW]),
       finsum_mem_pair hAB]
     exact K103 hab
   · have hbW:e.symm b∉W:=fun h=>haW (K40 p hpc hrt hW hbr har h)
     rw [show ({e.symm a,e.symm b}∩W:Set M)=∅ by
       ext x
       simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
       rintro ⟨h | h,h'⟩
       · exact haW (h ▸ h')
       · exact hbW (h ▸ h')]
     exact finsum_mem_empty
 · refine Set.ncard_lt_ncard ⟨fun x hx=>hz' ▸ Or.inl hx,fun h=>?_⟩ hfin
   exact Set.disjoint_right.1 hdis (Or.inl rfl) (h haZ.2)
end c2man
end KD
namespace KD
section c2fin
variable {n:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin (n+1)→ℝ) M] [IsManifold 𝓘(ℝ,Fin (n+1)→ℝ) ∞ M]
theorem K148 {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ) (p:M)
   {c:Fin (n+1)→ℝ} {r:ℝ} (hr:Metric.closedBall c r⊆(chartAt (Fin (n+1)→ℝ) p).target)
   {φ:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ} (hφ:ContDiff ℝ ∞ φ) (hb:Function.Bijective φ)
   (hoff:∀ z,z∉Metric.closedBall c r→φ z=z)
   (hd:∀ z,0<(LinearMap.toMatrix' (fderiv ℝ φ z:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧
     (∀ W:Set M,IsClopen W→scount θ' W=scount θ W)∧(zeros θ').ncard=(zeros θ).ncard∧
     (∀ x,x∉(chartAt (Fin (n+1)→ℝ) p).symm '' Metric.closedBall c r→
       oneAt θ' x=oneAt θ x∧zdet θ' x=zdet θ x)∧
     ∀ z∈Metric.closedBall c r,oneAt θ ((chartAt (Fin (n+1)→ℝ) p).symm (φ z))=0→
       oneAt θ' ((chartAt (Fin (n+1)→ℝ) p).symm z)=0∧
       SignType.sign (zdet θ' ((chartAt (Fin (n+1)→ℝ) p).symm z))=
         SignType.sign (zdet θ ((chartAt (Fin (n+1)→ℝ) p).symm (φ z))):=by
 classical
 set e:=chartAt (Fin (n+1)→ℝ) p with he
 have hK:∀ z∈Metric.closedBall c r,φ z∈Metric.closedBall c r:=fun z hz=>by
   by_contra h
   have h1:=hb.1 (hoff _ h)
   rw [h1] at h
   exact h hz
 have ht:∀ z∈e.target,φ z∈e.target:=fun z hz=>by
   by_cases h:z∈Metric.closedBall c r
   · exact hr (hK z h)
   · rw [hoff z h]; exact hz
 have hf:ContDiffOn ℝ ∞ (localOne p θ) e.target:=fun z hz=>(hθ.smooth.contDiffAt p hz).contDiffWithinAt
 have hj:∀ z∈e.target,localOne p θ (φ z)=0→∃ d:ℝ,0<d∧
     zdet θ (e.symm (φ z))=d*(jac (fun z=>localOne p θ (φ z)) z).det:=fun z hz h=>by
   obtain ⟨d,hd0,h1⟩:=zdet_chart hθ.smooth p (ht z hz) h
   refine ⟨d/(LinearMap.toMatrix' (fderiv ℝ φ z:(Fin (n+1)→ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ))).det,
     div_pos hd0 (hd z),?_⟩
   rw [K105 ((hθ.smooth.contDiffAt p (ht z hz)).differentiableAt (by simp))
     (hφ.differentiable (by simp) z),h1]
   have:=(hd z).ne'
   field_simp
 obtain ⟨θ',hθ',ho,hin⟩:=K76 hθ p (isCompact_closedBall c r) hr
   (g:=fun z=>localOne p θ (φ z)) (hf.comp hφ.contDiffOn ht)
   (fun z _ h=>by rw [hoff z h]) fun z hz h h0=>by
     obtain ⟨d,-,h1⟩:=hj z (hr hz) h
     rw [h0,mul_zero] at h1
     exact hθ.nondeg _ ((K3 θ p (ht z (hr hz))).2 h) h1
 have hz1:∀ z∈Metric.closedBall c r,(oneAt θ' (e.symm z)=0↔oneAt θ (e.symm (φ z))=0):=fun z hz=>by
   rw [(hin z (hr hz)).1,K3 θ p (ht z (hr hz))]
 have hz2:∀ z∈Metric.closedBall c r,oneAt θ (e.symm (φ z))=0→
     SignType.sign (zdet θ' (e.symm z))=SignType.sign (zdet θ (e.symm (φ z))):=fun z hz h=>by
   have h1:=(K3 θ p (ht z (hr hz))).1 h
   obtain ⟨d,hd0,h2⟩:=hj z (hr hz) h1
   obtain ⟨d',hd0',h3⟩:=(hin z (hr hz)).2 h1
   rw [h2,h3,sign_mul,sign_mul,sign_pos hd0,sign_pos hd0']
 let Φ:M→M:=fun x=>if x∈e.symm '' Metric.closedBall c r then e.symm (φ (e x)) else x
 have hΦ1:∀ z∈Metric.closedBall c r,Φ (e.symm z)=e.symm (φ z):=fun z hz=>by
   simp only [Φ]
   rw [if_pos ⟨z,hz,rfl⟩,e.right_inv (hr hz)]
 have hΦ2:∀ x,x∉e.symm '' Metric.closedBall c r→Φ x=x:=fun x hx=>if_neg hx
 have hbij:∀ W:Set M,IsClopen W→Set.BijOn Φ (zeros θ'∩W) (zeros θ∩W):=by
   intro W hW
   have hcl:∀ a∈Metric.closedBall c r,∀ b∈Metric.closedBall c r,e.symm a∈W→e.symm b∈W:=
     fun a ha b hb h=>K40 p (convex_closedBall c r).isPreconnected hr hW ha hb h
   refine ⟨?_,?_,?_⟩
   · rintro x ⟨hx,hxW⟩
     by_cases h:x∈e.symm '' Metric.closedBall c r
     · obtain ⟨z,hz,rfl⟩:=h
       rw [hΦ1 z hz]
       exact ⟨(hz1 z hz).1 hx,hcl z hz _ (hK z hz) hxW⟩
     · rw [hΦ2 x h]
       exact ⟨((ho x h).1).symm.trans hx,hxW⟩
   · rintro x-y-hxy
     by_cases h:x∈e.symm '' Metric.closedBall c r
     · obtain ⟨z,hz,rfl⟩:=h
       by_cases h':y∈e.symm '' Metric.closedBall c r
       · obtain ⟨w,hw,rfl⟩:=h'
         rw [hΦ1 z hz,hΦ1 w hw] at hxy
         rw [hb.1 (e.symm.injOn (hr (hK z hz)) (hr (hK w hw)) hxy)]
       · rw [hΦ1 z hz,hΦ2 y h'] at hxy
         exact absurd ⟨_,hK z hz,hxy⟩ h'
     · by_cases h':y∈e.symm '' Metric.closedBall c r
       · obtain ⟨w,hw,rfl⟩:=h'
         rw [hΦ1 w hw,hΦ2 x h] at hxy
         exact absurd ⟨_,hK w hw,hxy.symm⟩ h
       · rwa [hΦ2 x h,hΦ2 y h'] at hxy
   · rintro x ⟨hx,hxW⟩
     by_cases h:x∈e.symm '' Metric.closedBall c r
     · obtain ⟨w,hw,rfl⟩:=h
       obtain ⟨z,rfl⟩:=hb.2 w
       have hz:z∈Metric.closedBall c r:=by
         by_contra h
         rw [hoff z h] at hw
         exact h hw
       exact ⟨e.symm z,⟨(hz1 z hz).2 hx,hcl _ hw _ hz hxW⟩,hΦ1 z hz⟩
     · exact ⟨x,⟨((ho x h).1).trans hx,hxW⟩,hΦ2 x h⟩
 refine ⟨θ',hθ',fun W hW=>?_,?_,ho,fun z hz h=>⟨(hz1 z hz).2 h,hz2 z hz h⟩⟩
 · refine finsum_mem_eq_of_bijOn Φ (hbij W hW) ?_
   rintro x ⟨hx,-⟩
   by_cases h:x∈e.symm '' Metric.closedBall c r
   · obtain ⟨z,hz,rfl⟩:=h
     rw [hΦ1 z hz,hz2 z hz ((hz1 z hz).1 hx)]
   · rw [hΦ2 x h,(ho x h).2]
 · have h1:=hbij Set.univ isClopen_univ
   rw [Set.inter_univ,Set.inter_univ] at h1
   rw [←h1.image_eq,Set.ncard_image_of_injOn h1.injOn]
theorem K102 {x y:ℝ} (h:SignType.sign x=SignType.sign y) (hy:0<y):0<x:=by
 rw [sign_pos hy] at h
 exact sign_eq_one_iff.1 h
theorem c2_all {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧
     (∀ W:Set M,IsClopen W→scount θ' W=scount θ W)∧
     ∃ U:Set M,IsClopen U∧∀ x∈zeros θ',(x∈U→0<zdet θ' x)∧(x∉U→zdet θ' x<0):=by
 classical
 let C:ℕ→(∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ)→Prop:=fun N θ'=>
   NDForm θ'∧(∀ W:Set M,IsClopen W→scount θ' W=scount θ W)∧(zeros θ').ncard=N
 have hex:∃ N,∃ θ',C N θ':=⟨_,θ,hθ,fun _ _=>rfl,rfl⟩
 obtain ⟨N,⟨θ₁,h₁⟩,hmin⟩:∃ N,(∃ θ',C N θ')∧∀ N'<N,¬ ∃ θ',C N' θ':=
   ⟨Nat.find hex,Nat.find_spec hex,fun N' h=>Nat.find_min hex h⟩
 have hloc:∀ q:M,∃ V∈nhds q,∀ x∈V,∀ y∈V,∀ b:M,
     (∃ θ',C N θ'∧(oneAt θ' x=0∧0<zdet θ' x)∧oneAt θ' b=0∧zdet θ' b<0)→
     ∃ θ',C N θ'∧(oneAt θ' y=0∧0<zdet θ' y)∧oneAt θ' b=0∧zdet θ' b<0:=by
   intro q
   let e:=chartAt (Fin (n+1)→ℝ) q
   obtain ⟨R,hR,hRt⟩:=Metric.nhds_basis_closedBall.mem_iff.1
     (e.open_target.mem_nhds (mem_chart_target (Fin (n+1)→ℝ) q))
   have hrR:R/2<R:=by linarith
   have hrt:Metric.closedBall (e q) (R/2)⊆e.target:=(Metric.closedBall_subset_closedBall hrR.le).trans hRt
   obtain ⟨δ,hδ,hδr,hφ⟩:=K163 (e q) (half_pos hR)
   have hq:q∈e.source:=mem_chart_source _ q
   refine ⟨e.source∩e ⁻¹' Metric.ball (e q) δ,Filter.inter_mem (e.open_source.mem_nhds hq)
     ((e.continuousAt hq).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)),?_⟩
   rintro x ⟨hxs,hx⟩ y ⟨hys,hy⟩ b ⟨θ',hC,⟨hx0,hxp⟩,hb0,hbn⟩
   obtain ⟨φ,hφs,hφb,hφo,hφy,hφd⟩:=hφ (e y) hy (e x) hx
   have hbo:b∉e.symm '' Metric.closedBall (e q) (R/2):=by
     rintro ⟨w,hw,rfl⟩
     have hxe:e.symm (e x)=x:=e.left_inv hxs
     obtain ⟨θ'',h1,h2,h3⟩:=c2_cancel hC.1 q hrR hRt
       (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδr hx)) hw
       (by change oneAt θ' (e.symm (e x))=0; rw [hxe]; exact hx0) hb0
       (by
         change zdet θ' (e.symm (e x))*_<0
         rw [hxe]; exact mul_neg_of_pos_of_neg hxp hbn)
     exact hmin _ (hC.2.2 ▸ h3) ⟨θ'',h1,fun W hW=>(h2 W hW).trans (hC.2.1 W hW),rfl⟩
   obtain ⟨θ'',h1,h2,h3,h4,h5⟩:=K148 hC.1 q hrt hφs hφb hφo hφd
   have h6:=h5 (e y) (Metric.ball_subset_closedBall (Metric.ball_subset_ball hδr hy)) (by
     rw [hφy]
     change oneAt θ' (e.symm (e x))=0
     rw [e.left_inv hxs]; exact hx0)
   rw [hφy] at h6
   change oneAt θ'' (e.symm (e y))=0∧SignType.sign (zdet θ'' (e.symm (e y)))=
     SignType.sign (zdet θ' (e.symm (e x))) at h6
   rw [e.left_inv hys,e.left_inv hxs] at h6
   exact ⟨θ'',⟨h1,fun W hW=>(h2 W hW).trans (hC.2.1 W hW),h3.trans hC.2.2⟩,
     ⟨h6.1,K102 h6.2 hxp⟩,((h4 b hbo).1).trans hb0,by rw [(h4 b hbo).2]; exact hbn⟩
 let Q:M→Set M:=fun b=>
   {z | ∃ θ',C N θ'∧(oneAt θ' z=0∧0<zdet θ' z)∧oneAt θ' b=0∧zdet θ' b<0}
 have hQ:∀ b,IsClopen (Q b):=fun b=>by
   constructor
   · rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
     intro z hz
     obtain ⟨V,hV,h⟩:=hloc z
     exact Filter.mem_of_superset hV fun y hy hyQ=>hz (h y hy z (mem_of_mem_nhds hV) b hyQ)
   · rw [isOpen_iff_mem_nhds]
     intro z hz
     obtain ⟨V,hV,h⟩:=hloc z
     exact Filter.mem_of_superset hV fun y hy=>h z (mem_of_mem_nhds hV) y hy b hz
 have hfin:{b | b∈zeros θ₁∧zdet θ₁ b<0}.Finite:=(zeros_finite h₁.1).subset fun b hb=>hb.1
 refine ⟨θ₁,h₁.1,h₁.2.1,⋂ b∈{b | b∈zeros θ₁∧zdet θ₁ b<0},Q b,hfin.isClopen_biInter fun b _=>hQ b,
   fun x hx=>⟨fun h=>?_,fun h=>?_⟩⟩
 · by_contra hcon
   have h2:zdet θ₁ x<0:=lt_of_le_of_ne (not_lt.1 hcon) (h₁.1.nondeg x hx)
   obtain ⟨θ',-,⟨-,h3⟩,-,h4⟩:=Set.mem_iInter₂.1 h x ⟨hx,h2⟩
   exact lt_asymm h3 h4
 · by_contra hcon
   have h2:0<zdet θ₁ x:=lt_of_le_of_ne (not_lt.1 hcon) (h₁.1.nondeg x hx).symm
   exact h (Set.mem_iInter₂.2 fun b hb=>⟨θ₁,h₁,⟨hx,h2⟩,hb.1,hb.2⟩)
end c2fin
theorem cancel_zeros {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
   [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
   (hm:0< m) {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ,NDForm θ'∧
     (∀ W:Set M,IsClopen W→scount θ' W=scount θ W)∧
     ∃ U:Set M,IsClopen U∧∀ x∈zeros θ',(x∈U→0<zdet θ' x)∧(x∉U→zdet θ' x<0):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
 exact c2_all hθ
end KD
namespace KD
section r4path
variable {m:ℕ}
noncomputable def tvProd (L:List (Matrix.TransvectionStruct (Fin m) ℝ)) (t:ℝ):
   Matrix (Fin m) (Fin m) ℝ:=
 (L.map fun s=>Matrix.transvection s.i s.j (t*s.c)).prod
theorem J75 (s:Matrix.TransvectionStruct (Fin m) ℝ)
   (L:List (Matrix.TransvectionStruct (Fin m) ℝ)) (t:ℝ):
   tvProd (s :: L) t=Matrix.transvection s.i s.j (t*s.c)*tvProd L t:=by
 simp [tvProd]
theorem J82 (L:List (Matrix.TransvectionStruct (Fin m) ℝ)):
   ∀ i j,ContDiff ℝ ∞ fun t=>tvProd L t i j:=by
 induction L with
 | nil=>intro i j; exact contDiff_const
 | cons s L ih=>
   intro i j
   simp only [J75,Matrix.mul_apply]
   refine ContDiff.sum fun l _=>ContDiff.mul ?_ (ih l j)
   simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
   split_ifs
   · exact contDiff_const.add (contDiff_id.mul contDiff_const)
   · exact contDiff_const
theorem J124 (L:List (Matrix.TransvectionStruct (Fin m) ℝ)):
   tvProd L 1=(L.map Matrix.TransvectionStruct.toMatrix).prod:=by
 simp only [tvProd,one_mul]
 rfl
theorem J104 (L:List (Matrix.TransvectionStruct (Fin m) ℝ)):tvProd L 0=1:=by
 induction L with
 | nil=>rfl
 | cons s L ih=>rw [J75,ih,zero_mul,Matrix.transvection_zero,one_mul]
theorem J110 (L:List (Matrix.TransvectionStruct (Fin m) ℝ)) (t:ℝ):
   (tvProd L t).det=1:=by
 induction L with
 | nil=>exact Matrix.det_one
 | cons s L ih=>rw [J75,Matrix.det_mul,ih,Matrix.det_transvection_of_ne _ _ s.hij,one_mul]
theorem matrix_path (J:Matrix (Fin m) (Fin m) ℝ) (hJ:J.det≠0):
   ∃ (P:ℝ→Matrix (Fin m) (Fin m) ℝ) (ε:Fin m→ℝ),
     (∀ i j,ContDiff ℝ ∞ fun t=>P t i j)∧P 1=J∧(∀ t,(P t).det≠0)∧
     P 0=Matrix.diagonal ε∧∀ i,ε i≠0:=by
 obtain ⟨L,L',D,h⟩:=Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec J
 have h1:tvProd L 1*Matrix.diagonal D*tvProd L' 1=J:=by
   rw [J124,J124,h]
 have hd:∀ t,(tvProd L t*Matrix.diagonal D*tvProd L' t).det=∏ i,D i:=fun t=>by
   rw [Matrix.det_mul,Matrix.det_mul,J110,J110,Matrix.det_diagonal,one_mul,mul_one]
 have hD:∏ i,D i≠0:=by rw [←hd 1,h1]; exact hJ
 refine ⟨fun t=>tvProd L t*Matrix.diagonal D*tvProd L' t,D,fun i j=>?_,h1,
   fun t=>by rw [hd t]; exact hD,?_,fun i=>Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)⟩
 · simp only [Matrix.mul_apply]
   refine ContDiff.sum fun l _=>ContDiff.mul (ContDiff.sum fun l' _=>?_) (J82 L' l j)
   exact (J82 L i l').mul contDiff_const
 · change tvProd L 0*Matrix.diagonal D*tvProd L' 0=_
   rw [J104,J104,one_mul,mul_one]
end r4path
section r4normal
variable {m:ℕ}
theorem normal_form (g:(Fin m→ℝ)→Fin m→ℝ) (c:Fin m→ℝ) {R:ℝ} (hR:0<R)
   {O:Set (Fin m→ℝ)} (hO:IsOpen O) (hOR:Metric.closedBall c R⊆O)
   (hg:ContDiffOn ℝ ∞ g O) (h0:g c=0)
   (hdet:(LinearMap.toMatrix' (fderiv ℝ g c:(Fin m→ℝ) →ₗ[ℝ] (Fin m→ℝ))).det≠0):
   ∃ (r₀ r₁:ℝ) (ε:Fin m→ℝ) (g':(Fin m→ℝ)→Fin m→ℝ),
     0< r₀∧r₀< r₁∧r₁<R∧(∀ i,ε i≠0)∧
     (∀ z,z∉Metric.closedBall c r₁→ g' z=g z)∧ContDiffOn ℝ ∞ g' O∧
     (∀ z∈Metric.closedBall c r₀,∀ i,g' z i=ε i*(z i-c i))∧
     ∀ z,0<‖z-c‖→‖z-c‖≤ r₁→ g' z≠0:=by
 obtain ⟨P,ε,hPs,hP1,hPd,hP0,hε⟩:=matrix_path _ hdet
 have hJ:∀ v,(P 1).mulVec v=fderiv ℝ g c v:=fun v=>by
   rw [hP1,LinearMap.toMatrix'_mulVec]; rfl
 have hinj:Function.Injective (fderiv ℝ g c:(Fin m→ℝ) →ₗ[ℝ] (Fin m→ℝ)):=by
   refine (injective_iff_map_eq_zero _).2 fun v hv=>?_
   exact Matrix.eq_zero_of_mulVec_eq_zero (hPd 1) ((hJ v).trans hv)
 obtain ⟨K,hK,hKa⟩:=(LinearMap.injective_iff_antilipschitz _).1 hinj
 have hKb:∀ v,‖v‖≤K*‖fderiv ℝ g c v‖:=
   (fderiv ℝ g c).bound_of_antilipschitz hKa
 have hK':(0:ℝ)<K:=hK
 have hcO:c∈O:=hOR (Metric.mem_closedBall_self hR.le)
 have hd:HasFDerivAt g (fderiv ℝ g c) c:=
   ((hg.contDiffAt (hO.mem_nhds hcO)).differentiableAt (by simp)).hasFDerivAt
 have hl:=(hasFDerivAt_iff_isLittleO.1 hd).def (c:=1/(2*(K:ℝ))) (by positivity)
 obtain ⟨s,hs,hsl⟩:=Metric.eventually_nhds_iff_ball.1 hl
 have hr1:0< min s R/2:=by positivity
 generalize hr:min s R/2=r at hr1
 have hrs:r<s:=by have:=min_le_left s R; linarith
 have hrR:r<R:=by have:=min_le_right s R; linarith
 let χ:ContDiffBump c:=⟨r/2,r,by linarith,by linarith⟩
 let ψ:ContDiffBump c:=⟨r/4,r/2,by linarith,by linarith⟩
 let A:(Fin m→ℝ)→Fin m→ℝ:=fun z=>(P (1-ψ z)).mulVec (z-c)
 have hA:ContDiff ℝ ∞ A:=by
   refine contDiff_pi.2 fun i=>?_
   change ContDiff ℝ ∞ fun z=>∑ j,P (1-ψ z) i j*(z j-c j)
   refine ContDiff.sum fun j _=>ContDiff.mul ?_ ((contDiff_apply ℝ ℝ j).sub contDiff_const)
   exact (hPs i j).comp (contDiff_const.sub ψ.contDiff)
 refine ⟨r/4,r,ε,fun z=>(1-χ z)•g z+χ z•A z,by linarith,by linarith,hrR,hε,
   fun z hz=>?_,?_,fun z hz i=>?_,fun z hz hzr h=>?_⟩
 · rw [Metric.mem_closedBall,not_le] at hz
   have h1:χ z=0:=χ.zero_of_le_dist hz.le
   simp only [h1,sub_zero,one_smul,zero_smul,add_zero]
 · exact ((contDiff_const.sub χ.contDiff).contDiffOn.smul hg).add
     (χ.contDiff.smul hA).contDiffOn
 · have h1:χ z=1:=χ.one_of_mem_closedBall
     (Metric.closedBall_subset_closedBall (by change r/4≤ r/2; linarith) hz)
   have h2:ψ z=1:=ψ.one_of_mem_closedBall hz
   have h3:A z=(Matrix.diagonal ε).mulVec (z-c):=by
     change (P (1-ψ z)).mulVec (z-c)=_
     rw [h2,sub_self,hP0]
   simp only [h1,sub_self,zero_smul,one_smul,zero_add]
   rw [h3,Matrix.mulVec_diagonal,Pi.sub_apply]
 · have hne:z-c≠0:=norm_pos_iff.1 hz
   rcases le_total ‖z-c‖ (r/2) with hc | hc
   · have h1:χ z=1:=χ.one_of_mem_closedBall (by rw [mem_closedBall_iff_norm]; exact hc)
     simp only [h1,sub_self,zero_smul,one_smul,zero_add] at h
     exact hne (Matrix.eq_zero_of_mulVec_eq_zero (hPd _) h)
   · have h1:ψ z=0:=ψ.zero_of_le_dist (by rw [dist_eq_norm]; exact hc)
     have h2:A z=fderiv ℝ g c (z-c):=by
       change (P (1-ψ z)).mulVec (z-c)=_
       rw [h1,sub_zero,hJ]
     have h3:=hsl z (by rw [mem_ball_iff_norm]; linarith)
     rw [h0,sub_zero] at h3
     have h4:fderiv ℝ g c (z-c) = -((1-χ z)•(g z-fderiv ℝ g c (z-c))):=by
       replace h:(1-χ z)•g z+χ z•A z=0:=h
       rw [h2] at h
       have:(1-χ z)•g z = -(χ z•fderiv ℝ g c (z-c)):=eq_neg_of_add_eq_zero_left h
       rw [smul_sub,this]
       module
     have h5:‖fderiv ℝ g c (z-c)‖≤1/(2*(K:ℝ))*‖z-c‖:=by
       rw [h4,norm_neg,norm_smul,Real.norm_of_nonneg (sub_nonneg.2 χ.le_one)]
       refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) h3
       linarith [χ.nonneg (x:=z)]
     have h6:=hKb (z-c)
     have h7:(K:ℝ)*(1/(2*(K:ℝ))*‖z-c‖)=‖z-c‖/2:=by field_simp
     have h8:=mul_le_mul_of_nonneg_left h5 hK'.le
     linarith
end r4normal
end KD
namespace KD
section dloc
variable {n:ℕ}
theorem d_T (m:ℕ):∃ T:(Fin m→ℝ) ≃L[ℝ] ((Fin m→ℝ) →L[ℝ] ℝ),
   (∀ w i,T w (Pi.single i 1)=w i)∧(∀ u i,T.symm u i=u (Pi.single i 1))∧
     ∀ w,T w=∑ j,w j•(ContinuousLinearMap.proj j:(Fin m→ℝ) →L[ℝ] ℝ):=by
 let T:(Fin m→ℝ) ≃L[ℝ] ((Fin m→ℝ) →L[ℝ] ℝ):=
   (((Pi.basisFun ℝ (Fin m)).constr (M':=ℝ) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
 have hT:∀ w i,T w (Pi.single i 1)=w i:=fun w i=>by
   have:=(Pi.basisFun ℝ (Fin m)).constr_basis ℝ w i
   rw [Pi.basisFun_apply] at this
   exact this
 refine ⟨T,hT,fun u i=>(hT _ i).symm.trans (by rw [T.apply_symm_apply]),fun w=>?_⟩
 refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin m)).ext fun i=>?_)
 rw [Pi.basisFun_apply]
 change T w (Pi.single i 1)=(∑ j,w j•(ContinuousLinearMap.proj j:(Fin m→ℝ) →L[ℝ] ℝ)) (Pi.single i 1)
 rw [hT]
 simp [Pi.single_apply]
theorem K97 {m:ℕ} {f:(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] ℝ)} {f':(Fin m→ℝ) →L[ℝ] ((Fin m→ℝ) →L[ℝ] ℝ)}
   {z:Fin m→ℝ} (h:HasFDerivAt f f' z) (hinj:∀ v,f' v=0→v=0):(jac f z).det≠0:=by
 intro h0
 obtain ⟨v,hv,hvm⟩:=Matrix.exists_vecMul_eq_zero_iff.2 h0
 refine hv (hinj v (ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin m)).ext fun j=>?_)))
 rw [Pi.basisFun_apply]
 change f' v (Pi.single j 1)=0
 have h1:=congrFun hvm j
 simp only [Matrix.vecMul,dotProduct,jac,Matrix.of_apply,h.fderiv,Pi.zero_apply] at h1
 rw [←h1]
 conv_lhs=>rw [←Finset.univ_sum_single v,_root_.map_sum,_root_.sum_apply]
 refine Finset.sum_congr rfl fun k _=>?_
 have:(Pi.single k (v k):Fin m→ℝ)=v k•Pi.single k 1:=by
   ext i; simp [Pi.single_apply]
 rw [this,map_smul]
 rfl
theorem K142 {m:ℕ} {f:(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] ℝ)} {O:Set (Fin m→ℝ)} (hO:IsOpen O)
   (hf:ContDiffOn ℝ ∞ f O) {c:Fin m→ℝ} {R:ℝ} (hR:0<R) (hRO:Metric.closedBall c R⊆O)
   (h0:f c=0) (hdet:(jac f c).det≠0):
   ∃ (r:ℝ) (ε:Fin m→ℝ) (f':(Fin m→ℝ)→((Fin m→ℝ) →L[ℝ] ℝ)),0< r∧r<R∧(∀ i,ε i≠0)∧
     ContDiffOn ℝ ∞ f' O∧(∀ z,z∉Metric.closedBall c r→f' z=f z)∧
     (∀ᶠ z in nhds c,f' z=∑ j,(ε j*(z j-c j))•(ContinuousLinearMap.proj j:(Fin m→ℝ) →L[ℝ] ℝ))∧
     ∀ z∈Metric.closedBall c r,f' z=0→z=c:=by
 obtain ⟨T,hT,hTs,hTe⟩:=d_T m
 have hfd:HasFDerivAt f (fderiv ℝ f c) c:=
   ((hf.contDiffAt (hO.mem_nhds (hRO (Metric.mem_closedBall_self hR.le)))).differentiableAt (by simp)).hasFDerivAt
 have hgd:HasFDerivAt (fun z=>T.symm (f z))
     ((T.symm:((Fin m→ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin m→ℝ)).comp (fderiv ℝ f c)) c:=
   T.symm.hasFDerivAt.comp c hfd
 have hM:LinearMap.toMatrix' (fderiv ℝ (fun z=>T.symm (f z)) c:(Fin m→ℝ) →ₗ[ℝ] (Fin m→ℝ))=
     (jac f c).transpose:=by
   rw [hgd.fderiv]
   ext i j
   rw [Matrix.transpose_apply,LinearMap.toMatrix'_apply]
   exact hTs _ _
 obtain ⟨r₀,r₁,ε,g',hr₀,hr₀₁,hr₁,hε,hoff,hg',hlin,hne⟩:=normal_form (fun z=>T.symm (f z)) c hR hO hRO
   (T.symm.contDiff.comp_contDiffOn hf) (by rw [h0,_root_.map_zero])
   (by rw [hM,Matrix.det_transpose]; exact hdet)
 refine ⟨r₁,ε,fun z=>T (g' z),hr₀.trans hr₀₁,hr₁,hε,T.contDiff.comp_contDiffOn hg',fun z hz=>?_,?_,
   fun z hz h=>?_⟩
 · simp only; rw [hoff z hz,T.apply_symm_apply]
 · filter_upwards [Metric.closedBall_mem_nhds c hr₀] with z hz
   rw [hTe]
   exact Finset.sum_congr rfl fun j _=>by rw [hlin z hz j]
 · by_contra hcon
   refine hne z (norm_pos_iff.2 (sub_ne_zero.2 hcon)) (by rwa [mem_closedBall_iff_norm] at hz) (T.injective ?_)
   rw [_root_.map_zero]; exact h
theorem K90 (c p:Fin (n+1)→ℝ) (a:ℝ):
   HasFDerivAt (fun z:Fin (n+1)→ℝ=>(Function.update (z-c) 0 ((z 0-c 0)^2-a^2):Fin (n+1)→ℝ))
     (c1D n (2*(p 0-c 0))) p:=by
 refine hasFDerivAt_pi'.2 fun i=>?_
 have hc:∀ j:Fin (n+1),HasFDerivAt (fun z:Fin (n+1)→ℝ=>z j-c j)
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℝ) j) p:=fun j=>
     (hasFDerivAt_apply j p).sub_const (c j)
 by_cases hi:i=0
 · subst hi
   have h1:=((hc 0).pow 2).sub_const (a^2)
   refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z=>?_)).congr_fderiv ?_
   · simp only [Function.update_self]
   · ext v
     simp [c1D_zero]
 · refine ((hc i).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z=>?_)).congr_fderiv ?_
   · simp only [Function.update_of_ne hi,Pi.sub_apply]
   · ext v
     simp [c1D,hi]
theorem d_pair {f:(Fin (n+1)→ℝ)→((Fin (n+1)→ℝ) →L[ℝ] ℝ)} {O:Set (Fin (n+1)→ℝ)} (hO:IsOpen O)
   (hf:ContDiffOn ℝ ∞ f O) {c:Fin (n+1)→ℝ} {R:ℝ} (hR:0<R) (hRO:Metric.closedBall c R⊆O)
   (h0:f c≠0):
   ∃ (ρ:ℝ) (f':(Fin (n+1)→ℝ)→((Fin (n+1)→ℝ) →L[ℝ] ℝ)) (p q:Fin (n+1)→ℝ),0<ρ∧ρ≤R∧
     p≠q∧p∈Metric.closedBall c ρ∧q∈Metric.closedBall c ρ∧ContDiffOn ℝ ∞ f' O∧
     (∀ z,z∉Metric.closedBall c ρ→f' z=f z)∧(∀ z∈Metric.closedBall c ρ,f z≠0)∧
     (∀ z∈Metric.closedBall c ρ,f' z=0↔z=p∨z=q)∧
     ∀ z∈Metric.closedBall c ρ,f' z=0→(jac f' z).det≠0:=by
 obtain ⟨T,hT,hTs,hTe⟩:=d_T (n+1)
 have he:(Pi.single 0 1:Fin (n+1)→ℝ)≠0:=fun h=>by
   have:=congrFun h 0; simp at this
 have hw:T.symm (f c)≠0:=fun h=>h0 (T.symm.injective (by rw [h,_root_.map_zero]))
 obtain ⟨B,hB⟩:=SeparatingDual.exists_continuousLinearEquiv_apply_eq (R:=ℝ) hw he
 let G:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun z=>B (T.symm (f z))
 have hG:ContDiffOn ℝ ∞ G O:=B.contDiff.comp_contDiffOn (T.symm.contDiff.comp_contDiffOn hf)
 have hGc:ContinuousAt (fun z=>G z 0) c:=(continuous_apply 0).continuousAt.comp
   (hG.continuousOn.continuousAt (hO.mem_nhds (hRO (Metric.mem_closedBall_self hR.le))))
 have hG0:0<G c 0:=by simp only [G]; rw [hB]; simp
 obtain ⟨ρ₁,hρ₁,hball⟩:=Metric.nhds_basis_closedBall.mem_iff.1 (hGc.eventually (lt_mem_nhds hG0))
 let ρ:=min ρ₁ R
 have hρ:0<ρ:=lt_min hρ₁ hR
 have hGp:∀ z∈Metric.closedBall c ρ,0<G z 0:=fun z hz=>
   hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)
 let β:ContDiffBump c:=⟨ρ/2,ρ,by linarith,by linarith⟩
 let γ:ContDiffBump c:=⟨ρ/8,ρ/4,by linarith,by linarith⟩
 let N:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun z=>
   Function.update (z-c) 0 ((1-γ z)+γ z*((z 0-c 0)^2-(ρ/16)^2))
 have hN:ContDiff ℝ ∞ N:=by
   refine contDiff_pi.2 fun i=>?_
   by_cases hi:i=0
   · subst hi
     simp only [N,Function.update_self]
     exact (contDiff_const.sub γ.contDiff).add (γ.contDiff.mul (by fun_prop))
   · simp only [N,Function.update_of_ne hi,Pi.sub_apply]; fun_prop
 let H:(Fin (n+1)→ℝ)→Fin (n+1)→ℝ:=fun z=>(1-β z)•G z+β z•N z
 have hH:ContDiffOn ℝ ∞ H O:=
   ((contDiff_const.sub β.contDiff).contDiffOn.smul hG).add (β.contDiff.smul hN).contDiffOn
 let f':(Fin (n+1)→ℝ)→((Fin (n+1)→ℝ) →L[ℝ] ℝ):=fun z=>T (B.symm (H z))
 have hf'0:∀ z,f' z=0↔H z=0:=fun z=>by simp [f']
 let P:ℝ→Fin (n+1)→ℝ:=fun s=>c+Pi.single 0 s
 have hP0:∀ s,P s 0=c 0+s:=fun s=>by simp [P]
 have hPn:∀ s i,i≠0→P s i=c i:=fun s i hi=>by simp [P,hi]
 have hPd:∀ s,dist (P s) c=|s|:=fun s=>by
   rw [dist_eq_norm]; simp only [P,add_sub_cancel_left]; rw [Pi.norm_single,Real.norm_eq_abs]
 have hγ1:∀ z∈Metric.closedBall c (ρ/8),γ z=1:=fun z hz=>γ.one_of_mem_closedBall hz
 have hβ1:∀ z∈Metric.closedBall c (ρ/2),β z=1:=fun z hz=>β.one_of_mem_closedBall hz
 have hloc:∀ z∈Metric.closedBall c (ρ/8),
     H z=Function.update (z-c) 0 ((z 0-c 0)^2-(ρ/16)^2):=fun z hz=>by
   simp only [H,N]
   rw [hγ1 z hz,hβ1 z (Metric.closedBall_subset_closedBall (by linarith) hz)]
   simp
 have hzero:∀ s,|s|=ρ/16→H (P s)=0:=fun s hs=>by
   have h1:s^2=(ρ/16)^2:=by rw [←sq_abs,hs]
   rw [hloc _ (by rw [Metric.mem_closedBall,hPd,hs]; linarith)]
   ext i
   by_cases hi:i=0
   · subst hi; rw [Function.update_self,hP0,add_sub_cancel_left,h1,sub_self]; rfl
   · rw [Function.update_of_ne hi,Pi.sub_apply,hPn _ _ hi,sub_self]; rfl
 have hiff:∀ z∈Metric.closedBall c ρ,H z=0→z=P (ρ/16)∨z=P (-(ρ/16)):=fun z hz h=>by
   have hz0:=congrFun h 0
   simp only [H,N,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.update_self,Pi.zero_apply] at hz0
   have hG1:=hGp z hz
   have hβ0:0≤β z:=β.nonneg
   have hβ2:β z≤1:=β.le_one
   by_cases hγ:γ z=0
   · exfalso
     rw [hγ] at hz0
     rcases eq_or_lt_of_le hβ0 with h1 | h1
     · rw [←h1] at hz0; linarith
     · nlinarith [mul_nonneg (sub_nonneg.2 hβ2) hG1.le]
   · have hzb:dist z c<ρ/4:=by
       by_contra hcon
       exact hγ (γ.zero_of_le_dist (not_lt.1 hcon))
     have hβz:β z=1:=hβ1 z (by rw [Metric.mem_closedBall]; linarith)
     rw [hβz] at hz0
     have hγ0:0<γ z:=lt_of_le_of_ne γ.nonneg (Ne.symm hγ)
     have hγ2:γ z≤1:=γ.le_one
     have hzi:∀ i,i≠0→z i=c i:=fun i hi=>by
       have:=congrFun h i
       simp only [H,N,hβz,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.update_of_ne hi,
         Pi.sub_apply,Pi.zero_apply] at this
       linarith
     have hzP:z=P (z 0-c 0):=by
       ext i
       by_cases hi:i=0
       · subst hi; rw [hP0]; ring
       · rw [hPn _ _ hi,hzi i hi]
     rcases lt_or_ge |z 0-c 0| (ρ/8) with h1 | h1
     · have h2:γ z=1:=hγ1 z (by rw [Metric.mem_closedBall,hzP,hPd]; exact h1.le)
       rw [h2] at hz0
       have h3:(z 0-c 0)^2=(ρ/16)^2:=by linarith
       rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
       · left; rw [hzP,h4]
       · right; rw [hzP,h4]
     · exfalso
       have h2:(ρ/8)^2≤(z 0-c 0)^2:=by
         rw [←sq_abs (z 0-c 0)]; exact pow_le_pow_left₀ (by linarith) h1 2
       have h3:0<(z 0-c 0)^2-(ρ/16)^2:=by nlinarith
       nlinarith [mul_pos hγ0 h3]
 have hab:|ρ/16|=ρ/16:=abs_of_pos (by linarith)
 have hab':|-(ρ/16)|=ρ/16:=by rw [abs_neg,hab]
 have hPm:∀ s,|s|=ρ/16→P s∈Metric.closedBall c ρ:=fun s hs=>by
   rw [Metric.mem_closedBall,hPd,hs]; linarith
 have hiff':∀ z∈Metric.closedBall c ρ,f' z=0↔z=P (ρ/16)∨z=P (-(ρ/16)):=fun z hz=>by
   rw [hf'0]
   refine ⟨hiff z hz,?_⟩
   rintro (h | h)
   · rw [h]; exact hzero _ hab
   · rw [h]; exact hzero _ hab'
 have hder:∀ s,|s|=ρ/16→(jac f' (P s)).det≠0:=fun s hs=>by
   have h1:HasFDerivAt H (c1D n (2*(P s 0-c 0))) (P s):=by
     refine (K90 c (P s) (ρ/16)).congr_of_eventuallyEq ?_
     filter_upwards [Metric.isOpen_ball.mem_nhds (show P s∈Metric.ball c (ρ/8) by
       rw [Metric.mem_ball,hPd,hs]; linarith)] with z hz
     exact hloc z (Metric.ball_subset_closedBall hz)
   have h2:HasFDerivAt f' ((T:(Fin (n+1)→ℝ) →L[ℝ] ((Fin (n+1)→ℝ) →L[ℝ] ℝ)).comp
       ((B.symm:(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ)).comp (c1D n (2*(P s 0-c 0))))) (P s):=
     T.hasFDerivAt.comp _ (B.symm.hasFDerivAt.comp _ h1)
   refine K97 h2 fun v hv=>?_
   have h3:c1D n (2*(P s 0-c 0)) v=0:=by
     have h4:T (B.symm (c1D n (2*(P s 0-c 0)) v))=0:=hv
     simpa using h4
   have hs0:s≠0:=fun h=>by rw [h,abs_zero] at hs; linarith
   ext i
   by_cases hi:i=0
   · subst hi
     have h4:=congrFun h3 0
     rw [c1D_zero,hP0,add_sub_cancel_left] at h4
     exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero hs0)
   · have h4:=congrFun h3 i
     rwa [c1D_ne _ _ hi] at h4
 refine ⟨ρ,f',P (ρ/16),P (-(ρ/16)),hρ,min_le_right _ _,fun h=>?_,hPm _ hab,hPm _ hab',?_,fun z hz=>?_,
   fun z hz h=>?_,hiff',fun z hz h=>?_⟩
 · have:=congrFun h 0
   rw [hP0,hP0] at this
   linarith
 · exact T.contDiff.comp_contDiffOn (B.symm.contDiff.comp_contDiffOn hH)
 · have h1:β z=0:=β.zero_of_le_dist (by rw [Metric.mem_closedBall,not_le] at hz; exact hz.le)
   simp only [f',H,G]
   rw [h1,sub_zero,one_smul,zero_smul,add_zero,B.symm_apply_apply,T.apply_symm_apply]
 · have h1:=hGp z hz
   simp only [G] at h1
   rw [h,_root_.map_zero,_root_.map_zero] at h1
   exact lt_irrefl _ h1
 · rcases (hiff' z hz).1 h with h1 | h1
   · rw [h1]; exact hder _ hab
   · rw [h1]; exact hder _ hab'
end dloc
end KD
namespace KD
section dman
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem K118 (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (m)→ℝ) x →L[ℝ] ℝ) (p:M) {z:Fin (m)→ℝ}
   (hz:z∈(chartAt (Fin (m)→ℝ) p).target):
   oneAt θ ((chartAt (Fin (m)→ℝ) p).symm z)=0↔localOne p θ z=0:=by
 constructor
 · intro h; rw [localOne,h,ContinuousLinearMap.zero_comp]
 · intro h
   refine ContinuousLinearMap.ext fun v=>?_
   have h1:=congrArg (fun u:(Fin (m)→ℝ) →L[ℝ] ℝ=>u (dE p ((chartAt (Fin (m)→ℝ) p).symm z) v)) h
   simp only [localOne,ContinuousLinearMap.comp_apply] at h1
   rw [J16 p hz] at h1
   exact h1
theorem K80 {T:(Fin m→ℝ) ≃L[ℝ] ((Fin m→ℝ) →L[ℝ] ℝ)}
   (hTs:∀ u i,T.symm u i=u (Pi.single i 1)) (u:(Fin m→ℝ) →L[ℝ] ℝ):
   0≤u (T.symm u)∧(u≠0→0<u (T.symm u)):=by
 have h1:u (T.symm u)=∑ j,(T.symm u j)^2:=by
   conv_lhs=>rw [←Finset.univ_sum_single (T.symm u),_root_.map_sum]
   refine Finset.sum_congr rfl fun j _=>?_
   have:(Pi.single j (T.symm u j):Fin m→ℝ)=T.symm u j•Pi.single j 1:=by
     ext i; simp [Pi.single_apply]
   rw [this,map_smul,smul_eq_mul,←hTs u j,sq]
 rw [h1]
 refine ⟨Finset.sum_nonneg fun j _=>sq_nonneg _,fun hu=>?_⟩
 have h2:T.symm u≠0:=fun h=>hu (T.symm.injective (by rw [h,_root_.map_zero]))
 obtain ⟨j,hj⟩:=Function.ne_iff.1 h2
 exact Finset.sum_pos' (fun j _=>sq_nonneg _) ⟨j,Finset.mem_univ j,by
   have:T.symm u j≠0:=hj
   positivity⟩
theorem K174 {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (hθ:SmoothOne θ):
   ∃ Y:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x,SmoothVec Y∧
     ∀ x,oneAt θ x≠0→ oneAt θ x (vecAt Y x)≠0:=by
 classical
 obtain ⟨T,-,hTs,-⟩:=d_T m
 obtain ⟨t,-,ht⟩:=(isCompact_univ (X:=M)).elim_nhds_subcover (fun p=>(chartAt (Fin m→ℝ) p).source)
   fun p _=>(chartAt (Fin m→ℝ) p).open_source.mem_nhds (mem_chart_source _ p)
 obtain ⟨f,hf⟩:=SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Fin m→ℝ) (isClosed_univ (X:=M))
   (fun i:{x // x∈t}=>(chartAt (Fin m→ℝ) i.1).source)
   (fun i=>(chartAt (Fin m→ℝ) i.1).open_source) (fun x hx=>by
     obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.1 (ht hx)
     exact Set.mem_iUnion.2 ⟨⟨p,hp⟩,hxp⟩)
 have hfs:∀ (i:{x // x∈t}) (x:M),x∉(chartAt (Fin m→ℝ) (i:M)).source→f i x=0:=fun i x hx=>by
   by_contra h
   exact hx (hf i (subset_tsupport _ h))
 let u:{x // x∈t}→M→(Fin m→ℝ) →L[ℝ] ℝ:=fun i y=>localOne i.1 θ (chartAt (Fin m→ℝ) i.1 y)
 let w:{x // x∈t}→M→Fin m→ℝ:=fun i y=>dS i.1 (chartAt (Fin m→ℝ) i.1 y) (T.symm (u i y))
 let Yv:M→Fin m→ℝ:=fun y=>∑ i,f i y•w i y
 refine ⟨fun x=>Yv x,fun x₀=>?_,fun x hx=>?_⟩
 · have hz₀:=mem_chart_target (Fin m→ℝ) x₀
   have hs₀:(chartAt (Fin m→ℝ) x₀).symm (chartAt (Fin m→ℝ) x₀ x₀)=x₀:=
     (chartAt (Fin m→ℝ) x₀).left_inv (mem_chart_source _ x₀)
   have hcs:=(chartAt (Fin m→ℝ) x₀).continuousAt_symm hz₀
   have h1:localVec x₀ (fun x=>Yv x)=fun z=>∑ i,f i ((chartAt (Fin m→ℝ) x₀).symm z)•
       dE x₀ ((chartAt (Fin m→ℝ) x₀).symm z) (w i ((chartAt (Fin m→ℝ) x₀).symm z)):=by
     funext z
     change dE x₀ _ (∑ i,f i _•w i _)=_
     rw [_root_.map_sum]
     exact Finset.sum_congr rfl fun i _=>map_smul _ _ _
   rw [h1]
   refine ContDiffAt.sum fun i _=>?_
   by_cases hi:x₀∈(chartAt (Fin m→ℝ) (i:M)).source
   · have hev:∀ᶠ z in nhds (chartAt (Fin m→ℝ) x₀ x₀),z∈(chartAt (Fin m→ℝ) x₀).target∧
         (chartAt (Fin m→ℝ) x₀).symm z∈(chartAt (Fin m→ℝ) (i:M)).source:=
       Filter.Eventually.and ((chartAt (Fin m→ℝ) x₀).open_target.mem_nhds hz₀)
         (hcs.eventually ((chartAt (Fin m→ℝ) (i:M)).open_source.mem_nhds (by rw [hs₀]; exact hi)))
     have hq:(chartAt (Fin m→ℝ) x₀).symm (chartAt (Fin m→ℝ) x₀ x₀)∈(chartAt (Fin m→ℝ) (i:M)).source:=by
       rw [hs₀]; exact hi
     have ht₀:trans x₀ (i:M) (chartAt (Fin m→ℝ) x₀ x₀)∈(chartAt (Fin m→ℝ) (i:M)).target:=
       (chartAt (Fin m→ℝ) (i:M)).map_source hq
     have hq':(chartAt (Fin m→ℝ) (i:M)).symm (trans x₀ (i:M) (chartAt (Fin m→ℝ) x₀ x₀))∈
         (chartAt (Fin m→ℝ) x₀).source:=by
       rw [J24 x₀ (i:M) hq,hs₀]; exact mem_chart_source _ x₀
     have htr:=J3 x₀ (i:M) hz₀ hq
     have h2:ContDiffAt ℝ ∞ (fun z=>f i ((chartAt (Fin m→ℝ) x₀).symm z)•
         fderiv ℝ (trans (i:M) x₀) (trans x₀ (i:M) z) (T.symm (localOne (i:M) θ (trans x₀ (i:M) z))))
         (chartAt (Fin m→ℝ) x₀ x₀):=by
       refine (J62 (f i).contMDiff x₀ hz₀).smul (ContDiffAt.clm_apply ?_ ?_)
       · exact (J0 (i:M) x₀ ht₀ hq').comp _ htr
       · exact T.symm.contDiff.contDiffAt.comp _ ((hθ.contDiffAt (i:M) ht₀).comp _ htr)
     refine h2.congr_of_eventuallyEq ?_
     filter_upwards [hev] with z hz
     have h3:trans x₀ (i:M) z∈(chartAt (Fin m→ℝ) (i:M)).target:=
       (chartAt (Fin m→ℝ) (i:M)).map_source hz.2
     have h4:(chartAt (Fin m→ℝ) (i:M)).symm (trans x₀ (i:M) z)∈(chartAt (Fin m→ℝ) x₀).source:=by
       rw [J24 x₀ (i:M) hz.2]; exact (chartAt (Fin m→ℝ) x₀).map_target hz.1
     rw [J37 (i:M) x₀ h3 h4,J24 x₀ (i:M) hz.2]
     rfl
   · have h2:x₀∉tsupport (f i):=fun h=>hi (hf i h)
     have h3:∀ᶠ z in nhds (chartAt (Fin m→ℝ) x₀ x₀),(chartAt (Fin m→ℝ) x₀).symm z∈(tsupport (f i))ᶜ:=
       hcs.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds (by rw [hs₀]; exact h2))
     refine (contDiffAt_const (c:=(0:Fin m→ℝ))).congr_of_eventuallyEq ?_
     filter_upwards [h3] with z hz
     rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
 · have h1:oneAt θ x (Yv x)=∑ i,f i x*u i x (T.symm (u i x)):=by
     simp only [Yv]
     rw [_root_.map_sum]
     refine Finset.sum_congr rfl fun i _=>?_
     rw [map_smul,smul_eq_mul]
     by_cases hi:x∈(chartAt (Fin m→ℝ) (i:M)).source
     · congr 1
       change _=oneAt θ ((chartAt (Fin m→ℝ) (i:M)).symm (chartAt (Fin m→ℝ) (i:M) x)) (dS _ _ _)
       rw [(chartAt (Fin m→ℝ) (i:M)).left_inv hi]
     · rw [hfs i x hi,zero_mul,zero_mul]
   have h2:∑ i,f i x=1:=by
     rw [←finsum_eq_sum_of_fintype]; exact f.sum_eq_one (Set.mem_univ x)
   obtain ⟨i,-,hi⟩:∃ i∈(Finset.univ:Finset {x // x∈t}),f i x≠0:=by
     by_contra hcon
     push Not at hcon
     rw [Finset.sum_eq_zero hcon] at h2
     exact zero_ne_one h2
   have hxi:x∈(chartAt (Fin m→ℝ) (i:M)).source:=by
     by_contra h; exact hi (hfs i x h)
   have hu:u i x≠0:=fun h=>hx (by
     have h3:=(K118 θ (i:M) ((chartAt (Fin m→ℝ) (i:M)).map_source hxi)).2 h
     rwa [(chartAt (Fin m→ℝ) (i:M)).left_inv hxi] at h3)
   change oneAt θ x (Yv x)≠0
   rw [h1]
   refine (Finset.sum_pos' (fun j _=>mul_nonneg (f.nonneg j x) (K80 hTs _).1) ⟨i,Finset.mem_univ i,?_⟩).ne'
   exact mul_pos (lt_of_le_of_ne (f.nonneg i x) (Ne.symm hi)) ((K80 hTs _).2 hu)
end dman
end KD
namespace KD
section dasm
variable {n:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin (n+1)→ℝ) M] [IsManifold 𝓘(ℝ,Fin (n+1)→ℝ) ∞ M]
theorem K172 {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ) (hM:Nonempty M):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧
     (zeros θ').ncard=(zeros θ).ncard+2:=by
 obtain ⟨x₀⟩:=hM
 set e:=chartAt (Fin (n+1)→ℝ) x₀ with he
 have hfin:=zeros_finite hθ
 have hinf:(e.target).Infinite:=
   infinite_of_mem_nhds (e x₀) (e.open_target.mem_nhds (mem_chart_target (Fin (n+1)→ℝ) x₀))
 have hZ:{z | z∈e.target∧oneAt θ (e.symm z)=0}.Finite:=by
   refine Set.Finite.of_finite_image (f:=e.symm) (hfin.subset ?_) (e.symm.injOn.mono fun z hz=>hz.1)
   rintro _ ⟨z,hz,rfl⟩
   exact hz.2
 obtain ⟨c,hc,hcZ⟩:=hinf.exists_notMem_finite hZ
 have hfc:localOne x₀ θ c≠0:=fun h=>hcZ ⟨hc,(K3 θ x₀ hc).2 h⟩
 obtain ⟨R,hR,hRt⟩:=Metric.nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds hc)
 have hf:ContDiffOn ℝ ∞ (localOne x₀ θ) e.target:=fun z hz=>(hθ.smooth.contDiffAt x₀ hz).contDiffWithinAt
 obtain ⟨ρ,g,p,q,hρ,hρR,hpq,hpK,hqK,hg,hgo,hfn,hgz,hgd⟩:=d_pair e.open_target hf hR hRt hfc
 have hKt:Metric.closedBall c ρ⊆e.target:=(Metric.closedBall_subset_closedBall hρR).trans hRt
 obtain ⟨θ',hθ',hoff,hin⟩:=K76 hθ x₀ (isCompact_closedBall c ρ) hKt hg (fun z _ hz=>hgo z hz) hgd
 have hz':zeros θ'=zeros θ∪{e.symm p,e.symm q}:=by
   ext x
   by_cases hx:x∈e.symm '' Metric.closedBall c ρ
   · obtain ⟨z,hz,rfl⟩:=hx
     constructor
     · intro h
       rcases (hgz z hz).1 ((hin z (hKt hz)).1.1 h) with h2 | h2
       · exact Or.inr (Or.inl (by rw [h2]))
       · exact Or.inr (Or.inr (by rw [h2]; rfl))
     · rintro (h | h | h)
       · exact absurd ((K3 θ x₀ (hKt hz)).1 h) (hfn z hz)
       · rw [h]; exact (hin p (hKt hpK)).1.2 ((hgz p hpK).2 (Or.inl rfl))
       · rw [Set.mem_singleton_iff.1 h]; exact (hin q (hKt hqK)).1.2 ((hgz q hqK).2 (Or.inr rfl))
   · constructor
     · intro h; exact Or.inl (((hoff x hx).1).symm.trans h)
     · rintro (h | h | h)
       · exact ((hoff x hx).1).trans h
       · exact absurd ⟨p,hpK,h.symm⟩ hx
       · exact absurd ⟨q,hqK,(Set.mem_singleton_iff.1 h).symm⟩ hx
 refine ⟨θ',hθ',?_⟩
 have hdis:Disjoint (zeros θ) {e.symm p,e.symm q}:=by
   rw [Set.disjoint_right]
   rintro x (h | h) hx
   · rw [h] at hx; exact hfn p hpK ((K3 θ x₀ (hKt hpK)).1 hx)
   · rw [Set.mem_singleton_iff.1 h] at hx; exact hfn q hqK ((K3 θ x₀ (hKt hqK)).1 hx)
 rw [hz',Set.ncard_union_eq hdis hfin ((Set.finite_singleton _).insert _),
   Set.ncard_pair fun h=>hpq (e.symm.injOn (hKt hpK) (hKt hqK) h)]
theorem K166 {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ) (j:ℕ)
   (hM:j≠0→Nonempty M):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧
     (zeros θ').ncard=(zeros θ).ncard+2*j:=by
 induction j with
 | zero=>exact ⟨θ,hθ,by simp⟩
 | succ j ih=>
   obtain ⟨θ₁,h₁,h₂⟩:=ih fun _=>hM (Nat.succ_ne_zero j)
   obtain ⟨θ₂,h₃,h₄⟩:=K172 h₁ (hM (Nat.succ_ne_zero j))
   exact ⟨θ₂,h₃,by rw [h₄,h₂]; ring⟩
def DNrm (θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ) (q:M):Prop:=
 ∃ ε:Fin (n+1)→ℝ,(∀ i,ε i≠0)∧∀ᶠ z in nhds (chartAt (Fin (n+1)→ℝ) q q),localOne q θ z=
   ∑ j,(ε j*(z j-chartAt (Fin (n+1)→ℝ) q q j))•
     (ContinuousLinearMap.proj j:(Fin (n+1)→ℝ) →L[ℝ] ℝ)
theorem K129 {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ) (a:M)
   (ha:oneAt θ a=0):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧zeros θ'=zeros θ∧
     DNrm θ' a∧∀ q∈zeros θ,q≠a→DNrm θ q→DNrm θ' q:=by
 set e:=chartAt (Fin (n+1)→ℝ) a with he
 have hat:e a∈e.target:=mem_chart_target (Fin (n+1)→ℝ) a
 have has:e.symm (e a)=a:=e.left_inv (mem_chart_source _ a)
 have hfin:=zeros_finite hθ
 have hN:{z | z∈e.target∧e.symm z∈(zeros θ \ {a})ᶜ}∈nhds (e a):=
   Filter.inter_mem (e.open_target.mem_nhds hat) ((e.continuousAt_symm hat).eventually
     ((hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by rw [has]; exact fun h=>h.2 rfl)))
 obtain ⟨R,hR,hRt⟩:=Metric.nhds_basis_closedBall.mem_iff.1 hN
 have hf:ContDiffOn ℝ ∞ (localOne a θ) e.target:=fun z hz=>(hθ.smooth.contDiffAt a hz).contDiffWithinAt
 obtain ⟨r,ε,g,hr,hrR,hε,hg,hgo,hgl,hgz⟩:=K142 e.open_target hf hR (fun z hz=>(hRt hz).1)
   ((K3 θ a hat).1 (by rw [has]; exact ha)) (hθ.nondeg a ha)
 have hKt:Metric.closedBall (e a) r⊆e.target:=fun z hz=>
   (hRt (Metric.closedBall_subset_closedBall hrR.le hz)).1
 have hgd:(jac g (e a)).det≠0:=by
   obtain ⟨T,-,-,hTe⟩:=d_T (n+1)
   let D:(Fin (n+1)→ℝ) →L[ℝ] (Fin (n+1)→ℝ):=
     ContinuousLinearMap.pi fun j=>ε j•ContinuousLinearMap.proj j
   have h1:HasFDerivAt (fun z:Fin (n+1)→ℝ=>T (D (z-e a)))
       ((T:(Fin (n+1)→ℝ) →L[ℝ] ((Fin (n+1)→ℝ) →L[ℝ] ℝ)).comp D) (e a):=by
     have h2:HasFDerivAt (fun z:Fin (n+1)→ℝ=>z-e a)
       (ContinuousLinearMap.id ℝ (Fin (n+1)→ℝ)) (e a):=(hasFDerivAt_id _).sub_const _
     exact T.hasFDerivAt.comp _ (D.hasFDerivAt.comp _ h2)
   have h3:g =ᶠ[nhds (e a)] fun z=>T (D (z-e a)):=by
     filter_upwards [hgl] with z hz
     rw [hz,hTe]
     exact Finset.sum_congr rfl fun j _=>rfl
   refine K97 (h1.congr_of_eventuallyEq h3) fun v hv=>?_
   have h4:D v=0:=T.injective (by rw [_root_.map_zero]; exact hv)
   ext i
   have h5:ε i*v i=0:=congrFun h4 i
   exact (mul_eq_zero.1 h5).resolve_left (hε i)
 have hgd':∀ z∈Metric.closedBall (e a) r,g z=0→(jac g z).det≠0:=fun z hz h=>by
   rw [hgz z hz h]; exact hgd
 have hga:g (e a)=0:=by
   rw [hgl.self_of_nhds]
   exact Finset.sum_eq_zero fun j _=>by rw [sub_self,mul_zero,zero_smul]
 have hK:=isCompact_closedBall (e a) r
 obtain ⟨θ',hs,hl,ho⟩:=glue_one hθ.smooth a hK hKt hg (fun z _ hz=>hgo z hz)
 have hC:IsClosed (e.symm '' Metric.closedBall (e a) r):=
   (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
 have hloc:∀ x,x∉e.symm '' Metric.closedBall (e a) r→
     localOne x θ' =ᶠ[nhds (chartAt (Fin (n+1)→ℝ) x x)] localOne x θ:=fun x hx=>by
   have hxt:=mem_chart_target (Fin (n+1)→ℝ) x
   have h1:∀ᶠ z in nhds (chartAt (Fin (n+1)→ℝ) x x),(chartAt (Fin (n+1)→ℝ) x).symm z∈
       (e.symm '' Metric.closedBall (e a) r)ᶜ:=by
     refine ((chartAt (Fin (n+1)→ℝ) x).continuousAt_symm hxt).eventually (hC.isOpen_compl.mem_nhds ?_)
     rw [(chartAt (Fin (n+1)→ℝ) x).left_inv (mem_chart_source _ x)]
     exact hx
   filter_upwards [h1] with z hz
   have h3:oneAt θ' ((chartAt (Fin (n+1)→ℝ) x).symm z)=oneAt θ ((chartAt (Fin (n+1)→ℝ) x).symm z):=
     ho _ hz
   rw [localOne,localOne,h3]
 have hla:localOne a θ' =ᶠ[nhds (e a)] g:=by
   filter_upwards [e.open_target.mem_nhds hat] with w hw using hl w hw
 have hzz:zeros θ'=zeros θ:=by
   ext x
   by_cases hx:x∈e.symm '' Metric.closedBall (e a) r
   · obtain ⟨z,hz,rfl⟩:=hx
     have h1:oneAt θ' (e.symm z)=0↔z=e a:=by
       rw [K3 θ' a (hKt hz),hl z (hKt hz)]
       exact ⟨hgz z hz,fun h=>by rw [h]; exact hga⟩
     have h2:oneAt θ (e.symm z)=0↔z=e a:=by
       constructor
       · intro h
         by_contra hcon
         refine (hRt (Metric.closedBall_subset_closedBall hrR.le hz)).2 ⟨h,fun h3=>hcon ?_⟩
         rw [←Set.mem_singleton_iff.1 h3,e.right_inv (hKt hz)]
       · intro h; rw [h,has]; exact ha
     exact h1.trans h2.symm
   · change oneAt θ' x=0↔oneAt θ x=0
     have:oneAt θ' x=oneAt θ x:=ho x hx
     rw [this]
 refine ⟨θ',⟨hs,fun x hx=>?_⟩,hzz,⟨ε,hε,?_⟩,fun q hq hqa hN=>?_⟩
 · by_cases hxa:x=a
   · subst hxa
     simp only [zdet,jac]
     rw [hla.fderiv_eq]
     exact hgd
   · have h1:x∉e.symm '' Metric.closedBall (e a) r:=by
       rintro ⟨z,hz,rfl⟩
       exact (hRt (Metric.closedBall_subset_closedBall hrR.le hz)).2 ⟨hzz ▸ hx,hxa⟩
     have h2:=hθ.nondeg x (hzz ▸ hx:x∈zeros θ)
     simp only [zdet,jac] at h2 ⊢
     rw [(hloc x h1).fderiv_eq]
     exact h2
 · filter_upwards [hla,hgl] with z h1 h2
   rw [h1,h2]
 · obtain ⟨ε',hε',h⟩:=hN
   have h1:q∉e.symm '' Metric.closedBall (e a) r:=by
     rintro ⟨z,hz,rfl⟩
     exact (hRt (Metric.closedBall_subset_closedBall hrR.le hz)).2 ⟨hq,hqa⟩
   refine ⟨ε',hε',?_⟩
   filter_upwards [hloc q h1,h] with z h2 h3
   rw [h2,h3]
theorem d_nrm_all {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ):
   ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧zeros θ'=zeros θ∧
     ∀ q∈zeros θ,DNrm θ' q:=by
 classical
 have hfin:=zeros_finite hθ
 have key:∀ s:Finset M,(∀ q∈s,q∈zeros θ)→
     ∃ θ':∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ,NDForm θ'∧zeros θ'=zeros θ∧
       ∀ q∈s,DNrm θ' q:=by
   intro s
   induction s using Finset.induction_on with
   | empty=>exact fun _=>⟨θ,hθ,rfl,fun q hq=>absurd hq (Finset.notMem_empty q)⟩
   | insert a s ha ih=>
     intro hs
     obtain ⟨θ₁,h₁,h₂,h₃⟩:=ih fun q hq=>hs q (Finset.mem_insert_of_mem hq)
     have haz:a∈zeros θ₁:=h₂ ▸ hs a (Finset.mem_insert_self a s)
     obtain ⟨θ₂,h₄,h₅,h₆,h₇⟩:=K129 h₁ a haz
     refine ⟨θ₂,h₄,h₅.trans h₂,fun q hq=>?_⟩
     rcases Finset.mem_insert.1 hq with h | h
     · rw [h]; exact h₆
     · exact h₇ q (h₂ ▸ hs q hq) (fun h'=>ha (h' ▸ h)) (h₃ q h)
 obtain ⟨θ',h₁,h₂,h₃⟩:=key hfin.toFinset fun q hq=>hfin.mem_toFinset.1 hq
 exact ⟨θ',h₁,h₂,fun q hq=>h₃ q (hfin.mem_toFinset.2 hq)⟩
theorem d_all {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin (n+1)→ℝ) x →L[ℝ] ℝ}
   (hθ:NDForm θ) (hfin:∀ k,FiniteDimensional ℝ (DeRhamCohomology (n+1) M k)) (j:ℕ)
   (hj:j≠0→Nonempty M)
   (hcard:(zeros θ).ncard+2*j=
     ∑ k∈Finset.range (n+1+1),Module.finrank ℝ (DeRhamCohomology (n+1) M k)):
   Nonempty (TopInput (n+1) M):=by
 classical
 obtain ⟨θ₁,h₁,h₂⟩:=K166 hθ j hj
 obtain ⟨θ₂,h₃,h₄,h₅⟩:=d_nrm_all h₁
 obtain ⟨Y,hY,hYp⟩:=K174 h₃.smooth
 have hzf:(zeros θ₂).Finite:=zeros_finite h₃
 have:Finite (zeros θ₂):=hzf
 let inst:Fintype (zeros θ₂):=Fintype.ofFinite _
 choose ε hε hloc using fun q:zeros θ₂=>h₅ q.1 (h₄ ▸ q.2)
 have hR:∀ᶠ R in nhdsWithin (0:ℝ) (Set.Ioi 0),∀ q:zeros θ₂,
     Metric.closedBall (chartAt (Fin (n+1)→ℝ) q.1 q.1) R⊆{z | localOne q.1 θ₂ z=
       ∑ j,(ε q j*(z j-chartAt (Fin (n+1)→ℝ) q.1 q.1 j))•
         (ContinuousLinearMap.proj j:(Fin (n+1)→ℝ) →L[ℝ] ℝ)}:=by
   refine Filter.eventually_all.2 fun q=>?_
   obtain ⟨r,hr,hrs⟩:=Metric.nhds_basis_closedBall.mem_iff.1 (hloc q)
   filter_upwards [Ioc_mem_nhdsGT hr] with R hR
   exact (Metric.closedBall_subset_closedBall hR.2).trans hrs
 obtain ⟨R,hR1,hR2⟩:=(hR.and self_mem_nhdsWithin).exists
 refine ⟨{ ι:=zeros θ₂,fin:=inst,p:=Subtype.val,inj:=Subtype.val_injective,ε:=ε,hε:=hε,
           R:=R,hR:=hR2,θ:=θ₂,hθ:=h₃.smooth,Y:=Y,hY:=hY,hloc:=fun q z hz=>hR1 q hz,
           hpos:=fun x hx=>hYp x fun h=>hx ⟨⟨x,h⟩,rfl⟩,hfin:=hfin,hcard:=?_ }⟩
 rw [←hcard,←h₂,←h₄,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
end dasm
theorem topInput_of_form {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
   [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
   (hm:0< m) {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ}
   (hθ:NDForm θ) (hfin:∀ k,FiniteDimensional ℝ (DeRhamCohomology m M k)) (j:ℕ)
   (hj:j≠0→Nonempty M)
   (hcard:(zeros θ).ncard+2*j=
     ∑ k∈Finset.range (m+1),Module.finrank ℝ (DeRhamCohomology m M k)):
   Nonempty (TopInput m M):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
 exact d_all hθ hfin j hj hcard
end KD
namespace KD
section assembly
variable {m:ℕ} {M:Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
 [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]
theorem asm_alt (n:ℕ) (b:ℕ→ℕ) (N:ℕ) (s:ℤ) (hs:s=1∨s = -1)
   (h:∑ k∈Finset.range n,(-1:ℤ)^k*(b k:ℤ)=s*N):
   ∃ j:ℕ,N+2*j=∑ k∈Finset.range n,b k:=by
 have h1:∀ n:ℕ,∃ u v:ℕ,∑ k∈Finset.range n,(-1:ℤ)^k*(b k:ℤ)=(u:ℤ)-v∧
     ∑ k∈Finset.range n,b k=u+v:=by
   intro n
   induction n with
   | zero=>exact ⟨0,0,by simp,by simp⟩
   | succ n ih=>
     obtain ⟨u,v,h1,h2⟩:=ih
     rcases neg_one_pow_eq_or ℤ n with e | e
     · refine ⟨u+b n,v,?_,?_⟩
       · rw [Finset.sum_range_succ,h1,e]; push_cast; ring
       · rw [Finset.sum_range_succ,h2]; ring
     · refine ⟨u,v+b n,?_,?_⟩
       · rw [Finset.sum_range_succ,h1,e]; push_cast; ring
       · rw [Finset.sum_range_succ,h2]; ring
 obtain ⟨u,v,e1,e2⟩:=h1 n
 rw [e1] at h
 rcases hs with rfl | rfl
 · exact ⟨v,by omega⟩
 · exact ⟨u,by omega⟩
theorem asm_scount (D:MorseDat m M) (U:Set M):
   scount (dfun D.h) U=by classical exact ∑ p∈D.S.filter (·∈U),(-1:ℤ)^(D.I p).card:=by
 classical
 have h1:zeros (dfun D.h)∩U=((D.S.filter (·∈U):Finset M):Set M):=by
   ext x
   simp only [Set.mem_inter_iff,Finset.coe_filter,Set.mem_setOf_eq,D.crit x]
   rfl
 unfold scount
 rw [h1,finsum_mem_coe_finset]
 refine Finset.sum_congr rfl fun p hp=>?_
 have h2:=D.sgn p (Finset.mem_filter.1 hp).1
 rcases neg_one_pow_eq_or ℝ (D.I p).card with e | e
 · have e':(-1:ℤ)^(D.I p).card=1:=by exact_mod_cast e
   rw [e,mul_one] at h2
   rw [e',sign_pos h2]; rfl
 · have e':(-1:ℤ)^(D.I p).card = -1:=by exact_mod_cast e
   rw [e] at h2
   rw [e',sign_neg (by linarith)]; rfl
theorem asm_count {θ:∀ x:M,TangentSpace 𝓘(ℝ,Fin m→ℝ) x →L[ℝ] ℝ} (hθ:NDForm θ) (U:Set M)
   (s:ℤ) (h:∀ x∈zeros θ∩U,(SignType.sign (zdet θ x):ℤ)=s):
   scount θ U=s*((zeros θ∩U).ncard:ℤ):=by
 have hf:(zeros θ∩U).Finite:=(zeros_finite hθ).subset Set.inter_subset_left
 unfold scount
 rw [finsum_mem_eq_finite_toFinset_sum _ hf,
   Finset.sum_congr rfl fun x hx=>h x (hf.mem_toFinset.1 hx),Finset.sum_const,
   Set.ncard_eq_toFinset_card _ hf]
 simp [mul_comm]
theorem topInput (m:ℕ) (M:Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
   [CompactSpace M] [ChartedSpace (Fin m→ℝ) M] [IsManifold 𝓘(ℝ,Fin m→ℝ) ∞ M]:
   Nonempty (TopInput m M):=by
 classical
 rcases Nat.eq_zero_or_pos m with rfl | hm
 · exact topInput_zero
 obtain ⟨D⟩:=exists_morse (m:=m) (M:=M)
 obtain ⟨θ,hθ,hc,U,hU,hs⟩:=cancel_zeros hm (dfun_ndform D)
 have r1:=morse_clopen D hU
 have r2:=morse_clopen D hU.compl
 rw [compl_compl] at r2
 have hd:=relH_deRham (m:=m) hU r1.1 r2.1
 have c1:scount θ U=(1:ℤ)*((zeros θ∩U).ncard:ℤ):=asm_count hθ U 1 fun x hx=>by
   rw [sign_pos ((hs x hx.1).1 hx.2)]; rfl
 have c2:scount θ Uᶜ=(-1:ℤ)*((zeros θ∩Uᶜ).ncard:ℤ):=asm_count hθ Uᶜ (-1) fun x hx=>by
   rw [sign_neg ((hs x hx.1).2 hx.2)]; rfl
 have e1:=r1.2.trans ((asm_scount D U).symm.trans ((hc U hU).symm.trans c1))
 have e2:=r2.2.trans ((asm_scount D Uᶜ).symm.trans ((hc Uᶜ hU.compl).symm.trans c2))
 obtain ⟨j1,h1⟩:=asm_alt _ _ _ 1 (Or.inl rfl) e1
 obtain ⟨j2,h2⟩:=asm_alt _ _ _ (-1) (Or.inr rfl) e2
 have hN:(zeros θ).ncard=(zeros θ∩U).ncard+(zeros θ∩Uᶜ).ncard:=by
   exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard (zeros θ) U (zeros_finite hθ)).symm
 have hcard:(zeros θ).ncard+2*(j1+j2)=
     ∑ k∈Finset.range (m+1),Module.finrank ℝ (DeRhamCohomology m M k):=by
   rw [Finset.sum_congr rfl fun k _=>(hd k).2,Finset.sum_add_distrib,←h1,←h2,hN]
   ring
 refine topInput_of_form hm hθ (fun k=>(hd k).1) (j1+j2) (fun _=>?_) hcard
 by_contra hM
 rw [not_nonempty_iff] at hM
 have hz:∀ k,Module.finrank ℝ (DeRhamCohomology m M k)=0:=by
   intro k
   have hf:Subsingleton (SmoothForm m M k):=
     ⟨fun a b=>J5 fun x=>(hM.false x).elim⟩
   have h3:Subsingleton (DeRhamCohomology m M k):=
     ⟨fun a b=>by
       induction a using Submodule.Quotient.induction_on
       induction b using Submodule.Quotient.induction_on
       congr 1
       exact Subsingleton.elim _ _⟩
   exact Module.finrank_zero_of_subsingleton
 rw [Finset.sum_congr rfl fun k _=>hz k] at hcard
 simp at hcard
 omega
end assembly
end KD
theorem OMA.solution : type_of% @OMA.S_mo_339762.main := by
  have h : ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Fin m → ℝ) M]
      [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M], Nonempty (KD.TopInput m M) := by
    intro m M _ _ _ _ _ _
    exact KD.topInput m M
  exact main_of_topology h
