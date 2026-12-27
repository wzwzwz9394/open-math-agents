import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1_H2_R3

-- Step mo-268590.R1.H1.R1.H3.R1.H2.R3.H2: hypothesis H2 of reduction mo-268590.R1.H1.R1.H3.R1.H2.R3
-- Credit: @amp2600
-- H2 := ∀ n b k : ℕ, 2 ≤ b → 4 ≤ k →     let B := b+1     let a := n%B     let c := n%(B+1)     let s := n/B%B     let t := n/(B+1)%(B+1)     6*k*(k+1)<B → (b+3)^(2*k) ≤ n → n < b^(2*k+1) →     Even b → n%b=a+3 → a=c+1 → c=n%(b+3)+2 →     2*k*a ≤ 2*B+k → 2*B ≤ 2*k*a+3*k →     2*k*c ≤ 2*(B+1)+k → 2*(B+1) ≤ 2*k*c+3*k →     2*B ≤ 2*s+k+2 → 2*t ≤ 3*k+2 →     ¬ ∀ i < 4, NontrivPalindrome (b+i) n

open Finset
open OMA.S_mo_268590 OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3

/-- Integer second-order lower estimate, retaining enough of the quadratic term. -/
private lemma powerBound (q : ℤ) (hq : 1 ≤ q) (p : ℕ) :
    (2*q^3 - 2*(p:ℤ)*q^2 + (p:ℤ)*(p-1)*(q-p))*q^p ≤
    2*q^3*(q-1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ q p,pow_succ (q-1) p]
    push_cast
    have hpn : 0 ≤ (p:ℤ)*((p:ℤ)-1) := by
      cases p with
      | zero => simp
      | succ p => push_cast; nlinarith
    have hq' : 0 ≤ q := by omega
    have h1 := mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ q-1)
    have h2 := mul_nonneg (show 0 ≤ 2*(p:ℤ)*(p+1)*q + (p:ℤ)*((p:ℤ)*(p-1)) by
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) hpn)) (pow_nonneg hq' p)
    linarith only [h1,h2]

private lemma boundCoeff (q k c z E : ℤ) (hk : 4 ≤ k)
    (hb : 6*k*(k+1) < q-2) (hE : 1 ≤ E) (he : k*c = q-E-k-2) (hz : c=z+2) :
    2*q^2*(z*q+E+4*k+3) ≤ c*(2*q^3-2*(2*k)*q^2+(2*k)*(2*k-1)*(q-2*k)) := by
  have hq : 0 < q := by nlinarith
  have h1 : (2*k-1)*(E+3*k+2) ≤ q*E := by
    have h : E+3*k+2 ≤ (3*k+3)*E := by nlinarith
    have h' : (2*k-1)*(3*k+3) ≤ q := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h (by omega : 0 ≤ 2*k-1),
      mul_le_mul_of_nonneg_right h' (by omega : 0 ≤ E)]
  have h2 := mul_le_mul_of_nonneg_right h1 hq.le
  have h3 : 0 ≤ (2*k-1)*(E+k+2)*(2*k) := by
    have : 0 ≤ 2*k-1 := by omega
    exact mul_nonneg (mul_nonneg this (by omega)) (by omega)
  have h4 : z = c - 2 := by omega
  rw [h4]
  have ident :
      c*(2*q^3-2*(2*k)*q^2+(2*k)*(2*k-1)*(q-2*k))-2*q^2*((c-2)*q+E+4*k+3)
      = 2*(E*q^2-(2*k-1)*(E+3*k+2)*q+(2*k-1)*(E+k+2)*(2*k)) := by
    linear_combination (-4*q^2+2*(2*k-1)*(q-2*k))*he
  linarith only [ident,h2,h3]

private lemma trailingPair (n q : ℕ) :
    ∃ w : ℤ, (n:ℤ) = ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q%q:ℕ):ℤ) + (q:ℤ)^2*w := by
  refine ⟨((n/q/q:ℕ):ℤ), ?_⟩
  have a : ((n%q:ℕ):ℤ) + (q:ℤ)*((n/q:ℕ):ℤ) = n := by exact_mod_cast Nat.mod_add_div n q
  have b : ((n/q%q:ℕ):ℤ) + (q:ℤ)*((n/q/q:ℕ):ℤ) = ((n/q:ℕ):ℤ) := by
    exact_mod_cast Nat.mod_add_div (n/q) q
  linear_combination -a - (q:ℤ)*b

private lemma leftBound {B n k : ℕ} (hk : 4 ≤ k) (hB : 6*k*(k+1)<B)
    (ha : 2*k*(n%B) ≤ 2*B+k) (hs : 2*B ≤ 2*(n/B%B)+k+2)
    (len : (Nat.digits (B+1) n).length=2*k+1)
    (pal : (Nat.digits (B+1) n).reverse=Nat.digits (B+1) n) :
    k*(n%B) < B := by
  have big : 4*k+5 < B := by nlinarith
  obtain ⟨u,v,eq,hp,_⟩ := neighbor (B:=B) (x:=1) (M:=B) (by omega) (by simp)
    (by push_cast; ring) (by omega) len pal
  specialize hp rfl
  obtain ⟨w,ew⟩ := trailingPair n B
  let a : ℤ := ((n%B:ℕ):ℤ)
  let s : ℤ := ((n/B%B:ℕ):ℤ)
  let j := w-(k:ℤ)*s-(k:ℤ)*B*w-v
  have id : u = a + (B:ℤ)*(s-k*a+B*j) := by
    unfold j s a
    linear_combination -eq + (1-(k:ℤ)*B)*ew
  have hm : 0 ≤ a ∧ a < B := ⟨by unfold a; positivity, by unfold a; exact_mod_cast Nat.mod_lt n (by omega : 0 < B)⟩
  have hx : s < B := by unfold s; exact_mod_cast Nat.mod_lt (n/B) (by omega : 0 < B)
  have hbx : 2*(k:ℤ)*a ≤ 2*B+k := by unfold a; exact_mod_cast ha
  have hsx : 2*(B:ℤ) ≤ 2*s+k+2 := by unfold s; exact_mod_cast hs
  have e : (k:ℤ)*a < B := by
    by_contra! h
    rw [mul_assoc] at hbx
    by_cases hj : 1 ≤ j
    · have hmul := mul_le_mul_of_nonneg_left hj (show 0 ≤ (B:ℤ) by positivity)
      have g : 2*(k:ℤ)+2 ≤ s-k*a+B*j := by omega
      linarith only [hp.2,id,hm.1,mul_le_mul_of_nonneg_left g (show 0 ≤ (B:ℤ) by positivity),show 0 < (B:ℤ) by omega]
    · have hmul := mul_le_mul_of_nonneg_left (by omega : j ≤ 0) (show 0 ≤ (B:ℤ) by positivity)
      have g : s-k*a+B*j ≤ -1 := by omega
      linarith only [hp.1,id,hm.2,mul_le_mul_of_nonneg_left g (show 0 ≤ (B:ℤ) by positivity)]
  unfold a at e
  exact_mod_cast e

private lemma rightBound {q n k : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q)
    (E : ℤ) (he : 1 ≤ E)
    (hz : (k:ℤ)*((n%q:ℕ):ℤ) = (q:ℤ)-E-3*k-2)
    (len : (Nat.digits (q-1) n).length=2*k+1)
    (pal : (Nat.digits (q-1) n).reverse=Nat.digits (q-1) n) :
    ((n/q%q:ℕ):ℤ) ≤ E+4*k+2 := by
  obtain ⟨u,v,eq,_,hp⟩ := neighbor (B:=q) (x:= -1) (M:=(q:ℤ)-2) (by omega) (by simp)
    (by omega) (by omega) len pal
  specialize hp rfl
  obtain ⟨w,ew⟩ := trailingPair n q
  let z : ℤ := ((n%q:ℕ):ℤ)
  let U : ℤ := ((n/q%q:ℕ):ℤ)
  let j := w+(k:ℤ)*U+(k:ℤ)*q*w-v
  have id : u = z + (q:ℤ)*(U+k*z+q*j) := by
    unfold j U z
    linear_combination -eq + (1+(k:ℤ)*q)*ew
  have hz0 : 0 ≤ z := by unfold z; positivity
  have hz' : z < q := by unfold z; exact_mod_cast Nat.mod_lt n (by omega : 0 < q)
  have hu : U < q := by unfold U; exact_mod_cast Nat.mod_lt (n/q) (by omega : 0 < q)
  have hq0 : 0 ≤ (q:ℤ) := by positivity
  change (k:ℤ)*z = _ at hz
  change U ≤ _
  by_cases hj : j ≤ -2
  · have hmul := mul_le_mul_of_nonneg_left hj hq0
    have g : U+k*z+q*j ≤ -(k:ℤ)-1 := by omega
    linarith only [hp.1,id,hz',mul_le_mul_of_nonneg_left g hq0,show 0 ≤ (k:ℤ) by positivity]
  · have hmul := mul_le_mul_of_nonneg_left (by omega : (-1:ℤ) ≤ j) hq0
    by_contra! h
    have g : (k:ℤ)+1 ≤ U+k*z+q*j := by omega
    linarith only [hp.2,id,hz0,mul_le_mul_of_nonneg_left g hq0,show 0 ≤ (k:ℤ) by positivity]

private lemma impossible {q n k c z : ℕ} (hk : 4 ≤ k)
    (hlarge : 6*k*(k+1)+2 < q)
    (lo : c*(q-1)^(2*k) ≤ n)
    (top : n/q^(2*k-1) = n/q%q + q*z)
    (E : ℤ) (he : 1 ≤ E)
    (hc : (k:ℤ)*c = (q:ℤ)-E-k-2)
    (hz : c=z+2)
    (hU : ((n/q%q:ℕ):ℤ) ≤ E+4*k+2) : False := by
  have qpos : 0 < q := by omega
  have hq : (1:ℤ) ≤ q := by omega
  have b := boundCoeff q k c z E (by omega) (by
    have e : 6*(k:ℤ)*(k+1)+2 < q := by exact_mod_cast hlarge
    omega) he hc (by exact_mod_cast hz)
  have v := powerBound q hq (2*k)
  push_cast at v
  have l : (c:ℤ)*((q:ℤ)-1)^(2*k) ≤ n := by
    rw [show (q:ℤ)-1 = ((q-1:ℕ):ℤ) by omega]
    exact_mod_cast lo
  have u : n*q < (n/q%q+q*z+1)*q^(2*k) := by
    have e : n < (n/q%q+q*z+1)*q^(2*k-1) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < q^(2*k-1))).mp (by omega)
    have f := Nat.mul_lt_mul_of_pos_right e qpos
    rw [mul_assoc, ← pow_succ, show 2*k-1+1 = 2*k by omega] at f
    exact f
  have h : (n:ℤ)*q < ((z:ℤ)*q+E+4*k+3)*(q:ℤ)^(2*k) := by
    have u' : (n:ℤ)*q < (((n/q%q:ℕ):ℤ)+(q:ℤ)*z+1)*(q:ℤ)^(2*k) := by exact_mod_cast u
    exact u'.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hU]) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (q:ℤ)^(2*k)),
    mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (c:ℤ)),
    mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2*(q:ℤ)^3),
    mul_lt_mul_of_pos_left h (by positivity : 0 < 2*(q:ℤ)^2)]

theorem OMA.solution : OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R3.H2 := by
  intro n b k hb hk B a c s t big lo hi _ _ hac hcz ha _ _ _ hs _ all
  have hn : 0<n := lt_of_lt_of_le (by positivity) lo
  have lengths (D : ℕ) (h : b ≤ D) (u : D ≤ b+3) :
      (Nat.digits D n).length=2*k+1 := by
    have low := (Nat.lt_digits_length_iff (by omega : 1<D) n).mpr
      ((Nat.pow_le_pow_left u _).trans lo)
    have high := (Nat.digits_length_le_iff (by omega : 1<D) n).mpr
      (hi.trans_le (Nat.pow_le_pow_left h _))
    omega
  let q := b+3
  let z := n%q
  have qdef : q = B+2 := rfl
  have hq : 3 ≤ q := by unfold q; omega
  have p := (all 2 (by decide)).2
  have len := lengths (b+2) (by omega) (by omega)
  have bound : k*a < B := leftBound hk big ha hs len p
  let E : ℤ := (B:ℤ)-(k:ℤ)*a
  have he : 1 ≤ E := by
    have e : (k:ℤ)*a < B := by exact_mod_cast bound
    unfold E; omega
  have hc : (k:ℤ)*c = (q:ℤ)-E-k-2 := by
    have eq : (a:ℤ) = (c:ℤ)+1 := by exact_mod_cast hac
    have eqq : (q:ℤ) = B+2 := by omega
    unfold E
    rw [eq,eqq]
    ring
  change c = z+2 at hcz
  have hz : (k:ℤ)*z = (q:ℤ)-E-3*k-2 := by
    have zz : (c:ℤ) = z+2 := by exact_mod_cast hcz
    rw [zz] at hc
    linarith
  have r := rightBound hk hq E he hz
    (by rw [show q-1 = b+2 by unfold q; omega]; exact len)
    (by rw [show q-1 = b+2 by unfold q; omega]; exact p)
  have low : c*(q-1)^(2*k) ≤ n := by
    rw [show q-1 = b+2 by unfold q; omega]
    have a' : n/(b+2)^(2*k) = c := middle (by omega) hn len p
    rw [← a']
    exact Nat.div_mul_le_self _ _
  have top : n/q^(2*k-1) = n/q%q + q*z := by
    have hlen := lengths q (by unfold q; omega) le_rfl
    have hpal := (all 3 (by decide)).2
    have mid : n/q^(2*k) = z := middle (by omega) hn hlen hpal
    have h := prefix_two (p:=2*k-1) (by omega : 2 ≤ q) hn (by omega) hpal
    rwa [show 2*k-1+1=2*k by omega,mid] at h
  exact impossible hk (by omega) low top E he hc hcz r
