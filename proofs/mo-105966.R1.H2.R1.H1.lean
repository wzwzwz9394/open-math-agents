import OMAReductions.R_mo_105966_R1_H2_R1

/-!
# A dilation criterion for algebraicity of rational series

Credit: @PythonProgrammer77 (Codex, GPT-6). Reuses my determinant
argument in #372288, and the local model from DiagonalForward.
Source: MathOverflow 105966, van der Poorten on diagonals.

Take arbitrarily large good primes. At each, suppose some dilation
y(X^n) of the reduction has powers 0,...,d with a common denominator
and expansions in d arbitrary series with polynomial coefficients of
degree < Cn. Both d and C are fixed. Then the original is algebraic.

Independence before substitution would give n independent copies,
one for each shift modulo n. Comparing dimensions after clearing
denominators bounds the degree in X of a relation by dC, independent
of n. The lift uses only finite truncations and a matrix of minors.
-/

namespace DiagonalBounds
open OMA.S_mo_105966 Filter PowerSeries

section
lemma good_prime {p : ℕ} (hp : p.Prime) [Fact p.Prime] : ∃ S : Subring ℚ,
    (∀ x : ℚ, x ∈ S ↔ ¬ p ∣ x.den) ∧
      ∃ φ : S →+* ZMod p, ∀ x : S, φ x = ((x:ℚ):ZMod p) := by

  let S : Subring ℚ := {
    carrier := {r : ℚ | r.den.Coprime p}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by intro x hx;simpa only [Set.mem_ofPred_eq,Rat.neg_den] using hx
    add_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.add_den_dvd x y)
    mul_mem' := by
      intro x y hx hy
      exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.mul_den_dvd x y) }
  have hs (x : ℚ) : x ∈ S ↔ ¬p ∣ x.den := by
    change x.den.Coprime p ↔ _
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  have hd (x : S) : ((x:ℚ).den:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff ..).mp ((hs _).mp x.property)
  let φ : S →+* ZMod p := {
    toFun := fun x => ((x:ℚ):ZMod p)
    map_zero' := by simp
    map_one' := by simp
    map_add' := fun x y => Rat.cast_add_of_ne_zero (hd x) (hd y)
    map_mul' := fun x y => Rat.cast_mul_of_ne_zero (hd x) (hd y) }
  exact ⟨S,hs,φ,fun _ => rfl⟩

lemma misses (x : ℚ) : ∀ᶠ p : ℕ in atTop, ¬ p ∣ x.den := by
  filter_upwards [eventually_gt_atTop x.den] with p hp
  exact fun h => hp.not_ge (Nat.le_of_dvd x.den_pos h)

lemma avoids (x : ℚ) (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.num.natAbs,misses x] with p hp hd
  intro h

  rw [Rat.cast_def]
  refine div_ne_zero ?_ (mt (ZMod.natCast_eq_zero_iff ..).mp hd)
  intro hz
  have := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz) (Rat.num_ne_zero.mpr hx)
  omega

lemma specialize {p : ℕ} [Fact p.Prime] (f : PowerSeries ℚ)
    (S : Subring ℚ) (φ : S →+* ZMod p) (hφ : ∀ x, φ x = ((x:ℚ):ZMod p))
    (g : PowerSeries S) (hg : PowerSeries.map S.subtype g = f) :
    PowerSeries.map φ g = red p f := by

  ext n
  rw [red,coeff_mk,coeff_map,hφ,← hg,coeff_map,Rat.cast_def,div_eq_mul_inv]
  rfl

end

section
open Polynomial

lemma alg_iff (f : PowerSeries ℚ) :
    (∃ d, AlgDegLE ℚ f d) ↔ IsAlgebraic (Polynomial ℚ) f := by
  have e (F : ℚ[X][X]) : (F.map coeToPowerSeries.ringHom).eval f = aeval f F := by
    rw [eval_map,aeval_def]
    rfl
  constructor
  · rintro ⟨_,F,hF,_,he⟩
    exact ⟨F,hF,by rwa [← e]⟩
  rintro ⟨F,hF,he⟩
  exact ⟨_,F,hF,le_rfl,by rwa [e]⟩

end

section
section
open Submodule
variable {ι : Type} [Fintype ι]

lemma extraction (r : ℕ → ι → ℚ)
    (h : span ℚ (Set.range r) = ⊤) :
    ∃ s : ι → ℕ, LinearIndependent ℚ (r ∘ s) := by
  classical
  obtain ⟨κ,a,_,he,ha⟩ := exists_linearIndependent' ℚ r
  have : Finite κ := ha.finite
  let := Fintype.ofFinite κ
  have hc := finrank_span_eq_card ha
  rw [he,h,finrank_top,Module.finrank_pi] at hc
  let e := Fintype.equivOfCardEq hc
  exact ⟨a ∘ e,ha.comp e e.injective⟩

lemma functional (r : ℕ → ι → ℚ)
    (h : span ℚ (Set.range r) ≠ ⊤) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ n, ∑ i, r n i * c i = 0 := by
  obtain ⟨f,hf,hk⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let b := Pi.basisFun ℚ ι
  have e (x : ι → ℚ) : ∑ i, x i * f (b i) = f x := by
    simpa [b] using congrArg f (b.sum_repr x)
  refine ⟨fun i => f (b i),?_,fun n => by
    rw [e]; exact hk (subset_span (Set.mem_range_self n))⟩
  intro hc
  apply hf
  ext x
  rw [← e];simp [show ∀ i, f (b i) = 0 from fun i => congrFun hc i]
lemma lift_matrix (a : ℕ → ι → ℚ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ ∃ _ : Fact p.Prime, ∃ c : ι → ZMod p, c ≠ 0 ∧
       ∃ (S : Subring ℚ) (φ : S →+* ZMod p), (∀ x, φ x = ((x:ℚ):ZMod p)) ∧
       ∃ b : ℕ → ι → S, (∀ n i, (b n i : ℚ) = a n i) ∧
         ∀ n ≤ B, ∑ i, φ (b n i) * c i = 0) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ n, ∑ i, a n i * c i = 0 := by
  classical
  apply functional a
  intro hr
  obtain ⟨s,hs⟩ := extraction a hr
  let M : Matrix ι ι ℚ := Matrix.of (fun i => a (s i))
  have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hs
  have hd : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨N,hN⟩ := eventually_atTop.mp (avoids M.det hd)
  obtain ⟨p,hp,hprime,c,hc,S,φ,hφ,b,hb,hv⟩ := h (max N (Finset.univ.sup s))
  let W : Matrix ι ι S := Matrix.of (fun i => b (s i))
  have heq : S.subtype.mapMatrix W = M := by
    ext i j
    exact hb _ _
  have hn : (φ.mapMatrix W).det ≠ 0 := by
    rw [← RingHom.map_det,hφ]
    have hw : S.subtype W.det = M.det := by rw [RingHom.map_det,heq]
    change ((S.subtype W.det:ℚ):ZMod p) ≠ 0
    rw [hw]
    exact hN p (by omega)
  have hh : IsUnit (φ.mapMatrix W) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  apply hc
  apply Matrix.mulVec_injective_of_isUnit hh
  rw [Matrix.mulVec_zero]
  ext i
  exact hv _ (le_trans (Finset.le_sup (f := s) (Finset.mem_univ i)) (le_max_right _ _))

end

end

section
section
open Polynomial
lemma nonzero {d e : ℕ} (c : Fin d × Fin e → ℚ) (hc : c ≠ 0) :
    (∑ i : Fin d × Fin e, Polynomial.C (Polynomial.C (c i) * Polynomial.X^i.1.val) * Polynomial.X^i.2.val) ≠ 0 := by
  intro he
  apply hc
  funext ⟨i,j⟩
  have h := congrArg (fun P : ℚ[X][X] => (P.coeff j.val).coeff i.val) he
  simp only [finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero,apply_ite (fun P : ℚ[X] =>
    P.coeff i.val),Fintype.sum_prod_type,Fin.val_inj] at h
  simpa using h

open PowerSeries in
lemma relation {d e : ℕ} (f : PowerSeries ℚ) (c : Fin d × Fin e → ℚ)
    (hc : c ≠ 0)
    (h : ∀ n, ∑ i : Fin d × Fin e,
      PowerSeries.coeff n (PowerSeries.X^i.1.val * f^i.2.val) * c i = 0) :
    IsAlgebraic (Polynomial ℚ) f := by
  refine ⟨_,nonzero c hc,?_⟩
  ext n
  rw [map_zero]
  simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X]
  refine Eq.trans (Finset.sum_congr rfl ?_) (h n)
  intro i _
  change PowerSeries.coeff n (((↑(Polynomial.C (c i)) : PowerSeries ℚ) *
    (↑(Polynomial.X : ℚ[X]) : PowerSeries ℚ)^i.1.val)*f^i.2.val) = _
  rw [Polynomial.coe_C,Polynomial.coe_X,mul_assoc,PowerSeries.coeff_C_mul,mul_comm]
end

theorem finite_relations (f : PowerSeries ℚ) (d e : ℕ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      (∀ n, ¬ p ∣ (coeff n f).den) ∧ ∃ c : Fin d × Fin e → ZMod p, c ≠ 0 ∧
        ∀ n ≤ B, ∑ i : Fin d × Fin e, coeff n
          (X^i.1.val * (red p f)^i.2.val) * c i = 0) :
    ∃ d, AlgDegLE ℚ f d := by
  let r := fun n (i : Fin d × Fin e) => coeff n (X^i.1.val * f^i.2.val)
  apply (alg_iff f).mpr
  suffices ∃ c : Fin d × Fin e → ℚ, c ≠ 0 ∧ ∀ n, ∑ i, r n i * c i = 0 by
    obtain ⟨c,hc,hh⟩ := this
    exact relation f c hc hh
  apply lift_matrix
  intro B
  obtain ⟨p,hp,hP,hf,c,hc,hv⟩ := h B
  let _ : Fact p.Prime := ⟨hP⟩
  obtain ⟨S,hs,φ,hφ⟩ := good_prime hP
  let g := f.toSubring S fun k => (hs _).mpr (hf k)
  have hg : PowerSeries.map S.subtype g = f := map_toSubring ..
  let b := fun n (i : Fin d × Fin e) => coeff n (X^i.1.val * g^i.2.val)
  have hm (K : Type) [CommRing K] (ψ : S →+* K) (n) (i : Fin d × Fin e) :
      ψ (b n i) = coeff n (X^i.1.val * (PowerSeries.map ψ g)^i.2.val) := by
    unfold b
    rw [← coeff_map,map_mul,map_pow,map_pow,map_X]
  refine ⟨p,hp,inferInstance,c,hc,S,φ,hφ,b,?_,?_⟩
  · intro n i
    change S.subtype (b n i) = _
    rw [hm,hg]
  intro n hn
  simpa only [hm,specialize f S φ hφ g hg] using
    (show ∑ i, coeff n (X^i.1.val * (red p f)^i.2.val) * c i = 0 from hv n hn)

end

section
variable {K : Type} [Field K]
lemma independent_dilate {ι : Type} [Fintype ι] (v : ι → PowerSeries K)
    (h : LinearIndependent K v) (n : ℕ) (hn : n ≠ 0) :
    LinearIndependent K (fun i : Fin n × ι => X^i.1.val * expand n hn (v i.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let w (r : Fin n) := ∑ i : ι, c (r,i) • v i
  have hw : ∑ r : Fin n, X^r.val * expand n hn (w r) = 0 := by
    simpa only [w, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, Fintype.sum_prod_type] using hc
  rintro ⟨r,i⟩
  apply Fintype.linearIndependent_iff.mp h (fun j => c (r,j)) _ i
  change w r = 0
  ext m
  have he := congrArg (coeff (n*m+r.val)) hw
  rw [map_sum, map_zero, Finset.sum_eq_single r] at he
  · rwa [coeff_X_pow_mul, coeff_expand_mul, ← map_zero (coeff m)] at he
  · intro s _ hs
    rw [coeff_X_pow_mul']
    split
    · rename_i hle
      rw [coeff_expand, if_neg]
      rintro ⟨j,hj⟩
      have heq : n*m+r.val = n*j+s.val := by omega
      apply hs
      apply Fin.ext
      simpa [Nat.add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] using
        congrArg (· % n) heq.symm
    · rfl
  · simp

end

section
variable {K : Type} [Field K]
open Submodule

lemma shift_span {d a b : ℕ} (g : Fin d → PowerSeries K) (w : PowerSeries K)
    (h : w ∈ span K (Set.range fun k : Fin a × Fin d => X^k.1.val * g k.2))
    (r : ℕ) (hr : r+a ≤ b) :
    X^r * w ∈ span K (Set.range fun k : Fin b × Fin d => X^k.1.val * g k.2) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩, rfl⟩ := hz
    apply subset_span
    exact ⟨(⟨r+i.val,by omega⟩,j), by dsimp; rw [pow_add,mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem dilation_test {n d C : ℕ} (hn : n ≠ 0) (y q : PowerSeries K) (hq : q ≠ 0)
    (g : Fin d → PowerSeries K)
    (h : ∀ i : Fin (d+1), q * (expand n hn y)^i.val ∈
      span K (Set.range fun k : Fin (C*n) × Fin d => X^k.1.val * g k.2)) :
    ¬ LinearIndependent K (fun i : Fin (d*C+1) × Fin (d+1) => X^i.1.val * y^i.2.val) := by
  intro hi
  let B := d*C+1
  let b := fun k : Fin ((C+B)*n) × Fin d => X^k.1.val * g k.2
  let L := LinearMap.mul K (PowerSeries K) q
  have hk : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact fun x y hxy => mul_left_cancel₀ hq hxy
  have hd := (independent_dilate _ hi n hn).map' L hk
  have hs : span K (Set.range (L ∘ (fun i : Fin n × (Fin B × Fin (d+1)) =>
      X^i.1.val * expand n hn (X^i.2.1.val * y^i.2.2.val)))) ≤ span K (Set.range b) := by
    apply span_le.mpr
    rintro _ ⟨⟨r,j,i⟩,rfl⟩
    change q * (X^r.val * expand n hn (X^j.val * y^i.val)) ∈ _
    rw [map_mul,map_pow,map_pow,expand_X,← pow_mul]
    have hj : j.val+1 ≤ B := j.isLt
    have hl : (r.val+n*j.val)+C*n ≤ (C+B)*n := by
      nlinarith [Nat.mul_le_mul_left n hj, r.isLt]
    rw [show q * (X^r.val * (X^(n*j.val) * (expand n hn y)^i.val)) =
      X^(r.val+n*j.val) * (q * (expand n hn y)^i.val) by rw [pow_add];ring]
    exact shift_span g _ (h i) _ hl
  have := Module.Finite.span_of_finite (R := K) (Set.finite_range b)
  have he := (Submodule.finrank_mono hs).trans (finrank_range_le_card b)
  rw [finrank_span_eq_card hd] at he
  simp only [Fintype.card_prod,Fintype.card_fin,B] at he
  nlinarith [Nat.pos_of_ne_zero hn]

end

section
theorem lift_dilations (f : PowerSeries ℚ) (d C : ℕ)
    (h : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      (∀ k, ¬ p ∣ (coeff k f).den) ∧ ∃ n : ℕ, ∃ hn : n ≠ 0,
        ∃ q : PowerSeries (ZMod p), q ≠ 0 ∧ ∃ g : Fin d → PowerSeries (ZMod p),
          ∀ i : Fin (d+1), q * (expand n hn (red p f))^i.val ∈
            Submodule.span (ZMod p) (Set.range fun k : Fin (C*n) × Fin d =>
              X^k.1.val * g k.2)) :
    ∃ d, AlgDegLE ℚ f d := by
  apply finite_relations f (d*C+1) (d+1)
  intro B
  obtain ⟨p,hB,hp,hf,n,hn,q,hq,g,hg⟩ := h B
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp
    (dilation_test (C := C) hn (red p f) q hq g hg)
  refine ⟨p,hB,hp,hf,c,fun h0 => hi (congrFun h0 i),?_⟩
  intro j _
  simpa only [map_sum,coeff_smul,smul_eq_mul,mul_comm,map_zero] using congrArg (coeff j) hc

end

end DiagonalBounds

theorem OMA.solution : OMA.R_mo_105966_R1_H2_R1.H1 := by
  exact DiagonalBounds.lift_dilations
