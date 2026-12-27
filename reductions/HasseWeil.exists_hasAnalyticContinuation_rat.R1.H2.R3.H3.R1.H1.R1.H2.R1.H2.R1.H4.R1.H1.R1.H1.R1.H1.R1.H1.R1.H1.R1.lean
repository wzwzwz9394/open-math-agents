import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/81537400884c819b52aefd950a2cd26c47ae6cd4/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean


/-!
# Selecting Taylor–Wiles primes from local tests

Use the trace variation at regular residual Frobenius to detect a class
modulo local coboundaries. A separating family contains a basis of the
dual space, giving the required number of distinct auxiliary primes.
Cyclic Frobenius density realises each prescribed finite Galois test.
The field and its automorphism may depend on the class.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open IsLocalRing Ideal NumberField
open scoped Classical Padic

def H1 : Prop :=
 ∀ W:WeierstrassCurve ℤ,W.Δ≠0→IsCoprime W.c₄ W.Δ →
 (∀ x:ℚ,((W.baseChange ℚ).Ψ₃).eval x≠0) →
 let N:=∏ p ∈ W.Δ.natAbs.primeFactors,p
 let a (p:ℕ):=(p:ℤ)+1-(Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point:ℤ)
 let C (M:ℕ):=CuspForm ((Gamma0 M).map (mapGL ℝ)) 2
 let T (p:ℕ) (f:ℍ→ℂ) (z:ℂ):=∀ τ:ℍ,
 (p:ℂ)*f (ofComplex (p*(τ:ℂ)))+(p:ℂ)⁻¹*∑ j ∈ Finset.range p,
 f (ofComplex (((τ:ℂ)+j)/p))=z*f τ
 (∃ M S:ℕ,0<M∧0<S∧3*M*N∣S ∧
 ∃ (g:C M) (c:ℕ→ℂ) (R:Subring ℂ) (I:Ideal R),
 g≠0∧(∀ p,Nat.Prime p→¬p∣M→T p g (c p))∧I.IsMaximal∧(3:R)∈I ∧
 ∀ p,Nat.Prime p→¬p∣S→∃ h:c p∈R,(⟨c p,h⟩-(a p:R))∈I) →
 ∃ g:ℕ,let p:ℕ:=3
 letI : Fact p.Prime:=⟨Nat.prime_three⟩
 let B:=MvPowerSeries (Fin g) ℤ_[p]
 ∃ (d r:ℕ) (t:ℕ→B) (ω:B→+*ℂ) (q:B→+*(Fin r→ℂ)),0<d ∧
 (∀ n:ℕ,0<n →
 let m:=p^n
 let A:=ZMod m
 let k:=ZMod p
 let H:=Matrix (Fin 2) (Fin 2) k
 let F (l:ℕ):H:=!![0,-1;1,(a l:k)]
 let P (l:ℕ):=Nat.Prime l∧m∣l-1∧(F l).trace^2≠4*(F l).det
 ∃ c:ℕ→(Fin g→k)→ₗ[k] H,(∀ l x,(c l x).trace=0) ∧
 (∀ x,x≠0→∃ (L:Type) (_:Field L) (_:NumberField L) (_:IsGalois ℚ L)
 (s:L≃ₐ[ℚ]L) (b:ℕ),∀ l>b,Nat.Prime l→∀ (Q:Ideal (𝓞 L)) [Q.IsPrime]
 [Q.LiesOver (span {(l:ℤ)})] [Finite (𝓞 L ⧸ Q)],∀ i:ℕ,i.Coprime (orderOf s) →
 IsConj (s^i) (arithFrobAt ℤ (L≃ₐ[ℚ]L) Q)→P l∧(c l x*F l).trace≠0) ∧
 ∀ Q:Fin g→ℕ,Function.Injective Q→(∀ i,P (Q i)∧p*N<Q i) →
 (∀ x,(∀ i,let f:=F (Q i);∃ X:H,X.trace=0∧c (Q i) x*f=f*X-X*f)→x=0) →
 let U:=(i:Fin g)→(ZMod (Q i))ˣ
 let K:=(powMonoidHom m:U→*U).range
 let D:=U ⧸ K
 ∃ (_:Fintype D) (L:Type) (_:AddCommGroup L) (_:Module A L)
 (_:Finite L) (δ:D→*Module.End A L) (ρ:B→+*Module.End A L)
 (f:L→ₗ[A] (Fin d→A)),Function.Surjective f ∧
 LinearMap.ker f ≤ Submodule.span A {y | ∃ u x,y=δ u x-x} ∧
 (∀ x,(∑ u:D,δ u x)=0→f x=0) ∧
 (∀ i (z:(ZMod (Q i))ˣ),∃ b:B,ω b=1 ∧
 ρ b=δ (QuotientGroup.mk' K (Pi.mulSingle i z))) ∧
 ∀ b ∈ RingHom.ker q,∀ x,f (ρ b x)=0) ∧
 (∀ p,Nat.Prime p→¬p∣N→ω (t p)=(a p:ℂ)) ∧
 ∀ i,∃ f:C N,f≠0 ∧
 ∀ p,Nat.Prime p→¬p∣N→IsIntegral ℤ (q (t p) i)∧T p f (q (t p) i)

def H2 : Prop :=
  ∀ (k : Type) [Field k] (F C : Matrix (Fin 2) (Fin 2) k),
    F.trace ^ 2 ≠ 4 * F.det → C.trace = 0 →
    ((C * F).trace = 0 ↔
      ∃ X : Matrix (Fin 2) (Fin 2) k, X.trace = 0 ∧ C * F = F * X - X * F)

def H3 : Prop :=
  ∀ (k : Type) [Field k] (g : ℕ) (P : ℕ → Prop) (e : ℕ → (Fin g → k) →ₗ[k] k),
    (∀ x, x ≠ 0 → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (s : L ≃ₐ[ℚ] L) (b : ℕ), ∀ l > b, Nat.Prime l → ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime]
      [Q.LiesOver (span {(l : ℤ)})] [Finite (𝓞 L ⧸ Q)], ∀ i : ℕ, i.Coprime (orderOf s) →
      IsConj (s^i) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) → P l ∧ e l x ≠ 0) →
    ∀ B : ℕ, ∃ Q : Fin g → ℕ, Function.Injective Q ∧ (∀ i, P (Q i) ∧ B < Q i) ∧
      ∀ x, (∀ i, e (Q i) x = 0) → x = 0

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro arithmetic test pick W hΔ hcop hroot N a T hres
  obtain ⟨g,hg⟩ := arithmetic W hΔ hcop hroot hres
  let p : ℕ := 3
  haveI : Fact p.Prime := ⟨Nat.prime_three⟩
  obtain ⟨d,r,t,ω,q,hd,levels,hw,forms⟩ := hg
  refine ⟨g,d,r,t,ω,q,hd,?_,hw,forms⟩
  intro n hn
  let m := p^n
  let k := ZMod p
  let V := Fin g → k
  let F (l : ℕ) : Matrix (Fin 2) (Fin 2) k := !![0,-1;1,(a l:k)]
  let P (l : ℕ) := Nat.Prime l ∧ m ∣ l-1 ∧ (F l).trace^2 ≠ 4*(F l).det
  obtain ⟨c,hc,hsep,hlevel⟩ := levels n hn
  let E (l : ℕ) : V →ₗ[k] k :=
    { toFun := fun v => (c l v * F l).trace
      map_add' := by
        intro v w
        rw [map_add, add_mul, Matrix.trace_add]
      map_smul' := by
        intro z v
        simp only [map_smul, smul_mul_assoc, Matrix.trace_smul, RingHom.id_apply] }
  have hdet (l : ℕ) (hl : P l) (v : V) := test k (F l) (c l v) hl.2.2 (hc l v)
  obtain ⟨Q,hinj,hQ,hzero⟩ := pick k g P E hsep (p*N)
  refine ⟨Q,hinj,?_,hlevel Q hinj hQ ?_⟩
  · intro i
    have hN : 0 < N := Finset.prod_pos fun l hl => (Nat.prime_of_mem_primeFactors hl).pos
    have hpN : 0 < p*N := Nat.mul_pos ‹Fact p.Prime›.1.pos hN
    exact ⟨(hQ i).1.1,fun h => (hQ i).2.not_ge (Nat.le_of_dvd hpN h),(hQ i).1.2.1⟩
  · intro v hv
    exact hzero v fun i => (hdet (Q i) (hQ i).1 v).mpr (hv i)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
