import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Discrete-Only `O(I)` Polar–Mehler, Sharpened Disk `52` Squaring, Exact Block-Peeling Poisson-KL & Gate-5 Pythagorean Identity, Lens-8 Impossibility / Commutator / SDP / 4-Point Package, & Signed `MDE` Lagrangian-Hyperplane Gross LSI (`R30`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the Block-Peeling
Poisson-KL Deficit Reduction `H2`, using the exact Block-Peeling Poisson-KL lower bound `P4`
bundled inside `H1` alongside four pure finite-sum Phase-61/62 theorem packages proved
unconditionally in `R30.H1` (with zero `MeasureTheory`, zero `deriv`, and zero integrals):

* `H1` (**Unconditional Phase-61/62 Pure Finite-Sum Theorem Package**, proved in `R30.H1`):
  1. **Sharpened Disk `52` Energy Squaring & Pure `O(I)` Universal Discrete Hypercube
     Polar–Mehler (`C1` Step 2 & `C2`)**:
     - For every `h : (Fin n → Bool) → ℂ` with `∀ x, ‖h x‖ ≤ M`,
       `‖L(h^2)‖_2^2 ≤ 52 M^2 ‖L h‖_2^2` (i.e. `E(h^2) ≤ 52 M^2 E(h)`).
     - For every `S^1`-valued `f : (Fin n → Bool) → ℂ` (`∀ x, ‖f x‖ = 1`),
       `(1/4) E_{f^2}[|S| log(|S| + 1)] - E_f[|S| log(|S| + 1)] ≤ 32 I(f)` and
       `(1/4) E_{f^2}[log(|S|!)] - E_f[log(|S|!)] ≤ 33 I(f)`.
  2. **Exact Block-Peeling Poisson-KL Identity, Steiner Wall-Breaking Lower Bound, & Exact Gate-5
     Pythagorean Identity (`P4`)**:
     - For every `L^2`-unit `f : (Fin n → Bool) → ℂ` and every `Z ⊆ Fin n`,
       `D_Pois(f) = D_Pois^{(Z)}(f) + E_z[D_Pois(f_{z, Z})] + ∑_{i ∉ Z} Ent_z(I_i(f_{z, Z})) + I_MI(W_Z; W_{Z^c}) - E_Z(f)`,
       with `E_Z(f) ≤ 2 I_Z(f)`.
     - Exact Gate-5 Pythagorean identity
       `I D_KL(μ_I ‖ Q̃_f^{(v)}) = I D_KL(w ‖ v) + I I(J; T) + I D_KL(p̄ ‖ q̃^{(v)})`
       for every weight vector `v` positive on active coordinates (including both energy-weighted
       `v_E` and unweighted `w`).
  3. **Lens-8 Fano-Plane `n = 3` Impossibility, Universal `2n` Signed-Permutation Commutator
     Floor, Exact 4-Point Sum Rule, Unit-Trace SDP Master Dual, & Tensor-Product Closure
     (`L8-7, L8-8, L8-9, L8-10(1)-(2)`)**:
     - Fano-plane `n = 3` impossibility over `ℂ` for all `r^3 ≠ r`.
     - Universal `2n` Frobenius-squared signed-permutation commutator floor for all `n ≥ 2`.
     - Exact 4-point correlation negative sum rule `∑_{V ≠ ∅, U} Q_4(f, U, V) = -2 (p * p)(U)`
       for every real Boolean `f` and `U ≠ ∅`.
     - Unit-Trace Subspace-SDP master dual `trace (Z * (1 - X ⊥)) ≤ ∑_{U ≠ ∅} m U` for every
       primal witness `X` (including all rank-1 orthogonal `O` satisfying `(A)`).
     - Exact 4-line Kronecker tensor-product closure of Unit-Trace Subspace-SDP primal witnesses.
  4. **Signed `MDE` Exact Support Lower Bound & Lagrangian-Hyperplane Gross LSI (`L8-14`)**:
     - For every real Boolean `f : (Fin n → Bool) → Bool`,
       `L_supp(f) ≤ E_z(f)` (for `n ≥ 2`) and `E_z(f) ≤ U_{L814}(f) ≤ 2 I(f)`.
* `H2` (**Block-Peeling Poisson-KL Deficit Reduction**):
  there exists a universal constant `C` such that every Boolean function `f : (Fin n → Bool) → Bool`
  admits a subset `Z : Finset (Fin n)` whose Block-Peeling Poisson-KL lower bound leaves deficit at
  most `C · totalInfluence f` below `∑ i, negMulLog (I_i(f))`.

## Proof outline
Given `H1` and `H2` (with constant `C`), for any `n` and Boolean `f : (Fin n → Bool) → Bool`,
set `s x := (sgn (f x) : ℂ)` (an `L^2`-unit function with `P s S = fourier f S ^ 2`). Obtain
`Z : Finset (Fin n)` from `H2` and apply `P4`'s Block-Peeling Poisson-KL identity and `E_Z ≤ 2 I_Z`
bound from `H1` at `(n, s, Z)` to cancel `D_Pois(s) = I(s) + ∑ i, negMulLog (J s i) - H_nat(s)`,
yielding `H_nat(s) ≤ (C + 1) · totalInfluence f`. Dividing by `log 2 > 0` gives
`spectralEntropy f ≤ ((C + 1) / log 2) · totalInfluence f`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R30

open OMA.S_wpc_entropy_influence_conjecture Real Function Matrix Finset Equiv
open scoped Nat Kronecker symmDiff

private lemma fourier_sq_eq_complex {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
      (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2 = fourier f S ^ 2 := by
  have hsum : (∑ x : Fin n → Bool, (sgn (f x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)) =
      ((∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpow : ((2⁻¹ ^ n : ℂ)) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, hpow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]

private lemma avg_sgn_norm_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ‖(sgn (f x) : ℂ)‖ ^ 2 = 1 := by
  have h1 : ∀ x : Fin n → Bool, ‖(sgn (f x) : ℂ)‖ ^ 2 = 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    cases f x <;> norm_num [sgn]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

/-- **Hypothesis 1 (Unconditional Phase-61/62 Pure Finite-Sum Theorem Package, proved in
`R30.H1`)**: (1) sharpened disk `52 M^2` energy squaring and discrete-only `O(I)` hypercube
Polar–Mehler (`≤ 32 I`) & factorial gap (`≤ 33 I`); (2) exact Block-Peeling Poisson-KL identity,
unconditional Steiner wall-breaking bound `E_Z ≤ 2 I_Z`, and exact Gate-5 Pythagorean identity
(`P4`); (3) Lens-8 Unit-Trace SDP master dual, universal `2n` signed-permutation commutator floor,
Fano-plane `n = 3` impossibility over `ℂ`, exact 4-point negative sum rule, and Kronecker
tensor-product closure (`L8-7, L8-8, L8-9, L8-10(1)-(2)`); and (4) signed `MDE` exact support
lower bound and Lagrangian-Hyperplane Gross LSI upper bound (`L8-14`). -/
def H1 : Prop :=
let L:=negMulLog;let l:=log;let K m:=Finset (Fin m);let Φ {α} [Fintype α] [DecidableEq α] [BooleanAlgebra α] (s:α→ℝ) (X:α→Matrix α α ℝ):=X ⊥=vecMulVec s s∧(∀ U,let Y:=X U;Y.PosSemidef∧trace Y=1∧(U≠⊥→Y*ᵥs=0)∧∀ S T,s S*Y S T=s (S∆U)*Y (S∆U) T)∧1=∑ U,X U;(∀ n,let B:=Fin n→Bool;let N:=univ.erase (∅:K n);let O x U:=#(x∩U)%2=1;let A (g:B→ℝ):=2⁻¹^n*∑ x,g x;let Q u:=L (A u)-A (L∘u);let P (g:B→ℂ) S:=‖2⁻¹^n*∑ x,g x*∏ i∈S,↑(sgn (x i))‖^2;let I g:=∑ S,#S*P g S;let E g:=∑ S,#S^2*P g S;let J g i:=∑ S with i∈S,P g S;let H g:=∑ S,L (P g S);let D g:=I g-H g+∑ i,L (J g i);(∀ h M,(∀ x,‖h x‖≤M)→E (h^2)≤52*M^2*E h)∧(∀ f,(∀ x,‖f x‖=1)→let d u:=∑ S,u S*(P (f^2) S/4-P f S);d (fun S=>#S*l (#S+1))≤32*I f∧33*I f≥d fun S=>l ((#S) !))∧(∀ f,A (fun x=>‖f x‖^2)=1→let p:=P f;let j:=J f;(∀ Z,let r z x:=f fun i=>if i∈Z then z i else x i;D f=A (D∘r)+(∑ i∈Zᶜ,Q fun z=>J (r z) i)+A (H∘r)-H f+∑ i∈Z,(j i+L (j i))∧A (H∘r)+2*∑ i∈Z,j i≥∑ T,L (∑ S with S\Z=T,p S))∧(∀ (v:_→ℝ),(∀ i,0<v i)→let q k S:=(∑ R with #R=k,p R)*k !*∏ t∈S,v t;let e T:=∑ i∈Tᶜ,p (insert i T);(∑ S,#S*p S*l (p S/q #S S))=(∑ i,j i*l (j i/I f/v i))+(∑ S,∑ i∈S,p S*l (p S/j i/(e (S.erase i)/I f)))+∑ T,e T*l (e T/q (#T+1) T)))∧(∀ (Z:Matrix (K n) (K n) ℝ) s X (m:_→ℝ),Φ s X→(∀ U∈N,∀ v,s⬝ᵥv=0→(∀ S,s S*v S=s (S∆U)*v (S∆U))→v⬝ᵥv=1→m U≥∑ S,∑ T,v S*Z S T*v T)→trace (Z*(1-X ⊥))≤∑ U∈N,m U)∧(2≤n→∀ (ρ:Perm (K n)) (σ:_→ℝ) (G:_→_→ℝ),ρ ∅=∅→(∀ x,¬O x (ρ x))→(∀ x U,O x U→G x U=0)→(2*n:ℝ)≤∑ x∈N,∑ y∈N,(G x (ρ y)*σ y+G y (ρ x)*σ x-if #(x∆y)=1 then 1 else 0)^2)∧(n=3→∀ r:ℂ,r^3≠r→¬∃ W:_→_→ℂ,(∀ x U,O x U→W x U=0)∧∀ x∈N,∀ y∈N,r^#(x∆y)-r^(#x+#y)=∑ U∈N,W x U*W y U)∧(∀ f:B→Bool,let c:=fourier f;let d U T:=c T*c (T∆U);let q U:=∑ T,d U T^2;let e U:=Q fun y=>(∑ T,d U T*∏ i∈T,sgn (y i))^2;let u:=e ∅+∑ U∈N,(min 0 (l 2*q U-∑ T,(#T-#(T∆U):ℝ)^2/#U*d U T^2)+∑ T,2*#T*d U T^2);(∀ U∈N,-2*q U=∑ W∈N.erase U,∑ T,d U T*d U (T∆W))∧(2≤n→(1-q ∅)*l (2^n/(2^(n-1)-1))≤∑ U∈N,e U)∧u≥∑ U,e U∧u≤2*∑ S,#S*c S^2))∧∀ a b (s:K a→ℝ) X (t:K b→ℝ) Z,Φ s X→Φ t Z→Φ (fun p=>s p.1*t p.2) fun U=>X U.1⊗ₖZ U.2

/-- **Hypothesis 2 (Block-Peeling Poisson-KL Deficit Reduction)**:
there exists a universal constant `C` such that every Boolean function `f : (Fin n → Bool) → Bool`
admits a subset `Z : Finset (Fin n)` whose Block-Peeling Poisson-KL lower bound leaves deficit at
most `C · totalInfluence f` below `∑ i, negMulLog (I_i(f))`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    let L := negMulLog
    let B := Fin n → Bool; let K := Finset (Fin n)
    let A (g : B → ℝ) := 2⁻¹ ^ n * ∑ x, g x
    let Q u := L (A u) - A (L ∘ u)
    let P (g : B → ℂ) (S : K) := ‖(2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, ↑(sgn (x i))‖ ^ 2
    let I g := ∑ S, #S * P g S
    let J g i := ∑ S with i ∈ S, P g S
    let H g := ∑ S, L (P g S)
    let D g := I g - H g + ∑ i, L (J g i)
    let s : B → ℂ := fun x => ↑(sgn (f x))
    ∃ Z : K,
      let r z x := s fun i => if i ∈ Z then z i else x i
      let a := ∑ R, L (∑ S with S ∩ Z = R, P s S)
      let b := ∑ T, L (∑ S with S \ Z = T, P s S)
      (∑ i : Fin n, L (J s i)) -
        ((∑ i ∈ Z, (J s i + L (J s i))) - a + A (D ∘ r) +
          (∑ i ∈ Zᶜ, Q fun z => J (r z) i) + a + b - H s - 2 * ∑ i ∈ Z, J s i) ≤
        C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨(C + 1) / log 2, fun n f => ?_⟩
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  rw [hspec_eq, div_le_iff₀ hlog2]
  have hC_mul : (C + 1) / log 2 * totalInfluence f * log 2 = (C + 1) * totalInfluence f := by
    field_simp [hlog2.ne']
  rw [hC_mul]
  obtain ⟨Z, hZ⟩ := hC n f
  let s : (Fin n → Bool) → ℂ := fun x => ↑(sgn (f x))
  have hp4 := ((h1.1 n).2.2.1 s (avg_sgn_norm_sq f)).1 Z
  have hI_eq : (∑ S : Finset (Fin n), (#S : ℝ) *
      ‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        s x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2) = totalInfluence f := by
    unfold totalInfluence
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [s]; rw [fourier_sq_eq_complex]
  have hH_eq : (∑ S : Finset (Fin n), negMulLog
      (‖(2⁻¹ ^ n : ℂ) * ∑ x : Fin n → Bool,
        s x * ∏ i ∈ S, (sgn (x i) : ℂ)‖ ^ 2)) =
      ∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [s]; rw [fourier_sq_eq_complex]
  dsimp only [s] at hZ hp4 hI_eq hH_eq
  linarith [hp4.1, hp4.2]

end OMA.R_wpc_entropy_influence_conjecture_R30
