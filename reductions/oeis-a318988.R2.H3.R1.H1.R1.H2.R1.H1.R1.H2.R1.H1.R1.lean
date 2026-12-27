import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

lemma covered_factor {b : ℤ} (hb : 1 < b) : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ b := by
  obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd (show b.natAbs ≠ 1 by omega)
  exact ⟨q, hq, Int.ofNat_dvd_left.mpr d⟩

lemma no_double {d : ℤ} {a : Pell.Solution₁ d} (hx : 1 < a.x)
    (cover : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (a^2).y → (q : ℤ) ∣ d) : False := by
  obtain ⟨q,hq,qx⟩ := covered_factor hx
  have qy : (q : ℤ) ∣ (a^2).y := by
    rw [pow_two, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_of_dvd_left qx _) (dvd_mul_of_dvd_right qx _)
  have qd := cover q hq qy
  have one : (q : ℤ) ∣ 1 := by
    rw [← a.prop, pow_two]
    exact dvd_sub (dvd_mul_of_dvd_left qx _) (dvd_mul_of_dvd_left qd _)
  have oneNat : q ∣ (1 : ℕ) := by exact_mod_cast one
  exact hq.one_lt.not_ge (Nat.le_of_dvd Nat.one_pos oneNat)

lemma odd_norm {d : ℤ} (a : Pell.Solution₁ d) (m : ℕ) :
    (a^(2*m+1)).y * a.y = (a^(m+1)).y ^ 2 - (a^m).y ^ 2 := by
  have h : a.x ^ 2 - d * a.y ^ 2 = 1 := by
    simpa only [pow_two, mul_assoc] using a.prop
  calc
    _ = (a^(m+1)).y ^ 2 - (a^m).y ^ 2 * (a.x ^ 2 - d * a.y ^ 2) := by
      rw [show 2*m+1 = m+(m+1) by ring, pow_add a m (m+1), pow_succ a m]
      simp only [Pell.Solution₁.y_mul, Pell.Solution₁.x_mul]
      ring
    _ = _ := by rw [h, mul_one]

lemma coeffs {d : ℤ} (a : Pell.Solution₁ d) (hy : 0 < a.y) :
    ∃ f : ℕ → ℤ, f 0 = 0 ∧ f 1 = 1 ∧
      (∀ n, f (n+2) = 2*a.x*f (n+1) - f n) ∧
      (∀ n, (a^n).y = f n * a.y) := by
  have step (n : ℕ) :
      (a^(n+2)).y = 2*a.x*(a^(n+1)).y - (a^n).y := by
    calc
      _ = 2*a.x*(a^(n+1)).y - (a^n).y * (a.x^2 - d*a.y^2) := by
        simp [pow_succ]
        ring
      _ = _ := by rw [a.prop, mul_one]
  have divs (n : ℕ) : a.y ∣ (a^n).y ∧ a.y ∣ (a^(n+1)).y := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change a.y ∣ (a^(n+2)).y
      rw [step n]
      exact dvd_sub (dvd_mul_of_dvd_right ih.2 _) ih.1
  let f : ℕ → ℤ := fun n => (a^n).y / a.y
  have eq (n : ℕ) : (a^n).y = f n * a.y :=
    (Int.ediv_mul_cancel (divs n).1).symm
  refine ⟨f, ?_, ?_, ?_, eq⟩
  · apply mul_right_cancel₀ hy.ne'
    rw [← eq 0]
    simp
  · apply mul_right_cancel₀ hy.ne'
    rw [← eq 1]
    simp
  · intro n
    apply mul_right_cancel₀ hy.ne'
    rw [← eq (n+2), step n, eq (n+1), eq n]
    ring

lemma coeff_growth {x : ℤ} (hx : 1 < x) {f : ℕ → ℤ} (zero : f 0 = 0)
    (one : f 1 = 1) (recF : ∀ n, f (n+2) = 2*x*f (n+1) - f n)
    (m : ℕ) (hm : 0 < m) : 1 < f (m+1) - f m ∧ 1 < f (m+1) + f m := by
  have step (n : ℕ) (h : 0 ≤ f n ∧ f n < f (n+1)) :
      1 < f (n+2) - f (n+1) := by
    obtain ⟨hn, hs⟩ := h
    have bound := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ x by omega)
      (show 0 ≤ f (n+1) by omega)
    rw [recF n, mul_assoc (2 : ℤ) x (f (n+1))]
    omega
  have grow (n : ℕ) : 0 ≤ f n ∧ f n < f (n+1) := by
    induction n with
    | zero =>
      change 0 ≤ f 0 ∧ f 0 < f 1
      rw [zero, one]
      constructor <;> omega
    | succ n ih =>
      have gap := step n ih
      obtain ⟨hn, hs⟩ := ih
      change 0 ≤ f (n+1) ∧ f (n+1) < f (n+2)
      constructor <;> omega
  cases m with
  | zero => omega
  | succ n =>
    have gap := step n (grow n)
    have pos := (grow (n+1)).1
    change 1 < f (n+2) - f (n+1) ∧ 1 < f (n+2) + f (n+1)
    exact ⟨gap, by omega⟩

lemma coeff_mod {x : ℤ} {f : ℕ → ℤ} (zero : f 0 = 0) (one : f 1 = 1)
    (recF : ∀ n, f (n+2) = 2*x*f (n+1) - f n) (n : ℕ) {q : ℤ}
    (hq : q ∣ x^2-1) : q ∣ f (n+1) - (↑n+1)*x^n := by
  let e (i : ℕ) : ℤ := f (i+1) - (↑i+1)*x^i
  have pair : q ∣ e n ∧ q ∣ e (n+1) := by
    induction n with
    | zero =>
      have two : f (1+1) = 2*x*f 1 - f 0 := recF 0
      have ez : e 1 = 0 := by
        unfold e
        rw [two, one, zero, Nat.cast_one]
        ring
      refine ⟨by simp [e, one], ?_⟩
      change q ∣ e 1
      rw [ez]
      exact dvd_zero q
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have step : e (i+1+1) = 2*x*e (i+1) - e i + (↑i+1)*x^i*(x^2-1) := by
        unfold e
        rw [recF (i+1)]
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      rw [step]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right ih.2 _) ih.1)
        (dvd_mul_of_dvd_right hq _)
  exact pair.1

-- If q divides the discriminant, the recurrence detects the index modulo q.
lemma coefficient_index {d : ℤ} (a : Pell.Solution₁ d)
    {f : ℕ → ℤ} (zero : f 0 = 0) (one : f 1 = 1)
    (recF : ∀ n, f (n+2) = 2*a.x*f (n+1) - f n)
    (n b q : ℕ) (hq : q.Prime) (qd : (q : ℤ) ∣ d)
    (hf : (q : ℤ) ∣ b * f (n+1)) : q ∣ b * (n+1) := by
  have he : (q : ℤ) ∣ a.x^2-1 := by
    rw [← a.prop_y]
    exact dvd_mul_of_dvd_left qd _
  have bad : ¬ q ∣ a.x.natAbs := by
    intro h
    have hx : (q : ℤ) ∣ a.x := Int.ofNat_dvd_left.mpr h
    have hu : (q : ℤ) ∣ 1 := by
      rw [← a.prop, pow_two]
      exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left qd _)
    exact hq.not_dvd_one (by exact_mod_cast hu)
  have cut := dvd_sub hf (dvd_mul_of_dvd_right (coeff_mod zero one recF n he) (b : ℤ))
  rw [mul_sub, sub_sub_cancel, ← mul_assoc] at cut
  have t := Int.ofNat_dvd_left.mp cut
  simp only [Int.natAbs_mul, Int.natAbs_pow, ← Nat.cast_succ, Int.natAbs_natCast] at t
  exact (hq.dvd_mul.mp t).resolve_right (fun k => bad (hq.dvd_of_dvd_pow k))

-- For a prime odd index both factors of the normalized y-coordinate exceed 1.
-- A prime in either factor must divide the index, but they cannot both contain it.
lemma no_prime_power {d : ℤ} {a : Pell.Solution₁ d}
    (hx : 1 < a.x) (hy : 0 < a.y) {p : ℕ} (hp : p.Prime)
    (cover : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (a^p).y → (q : ℤ) ∣ d) : False := by
  rcases hp.eq_two_or_odd with e|hm
  · subst p
    exact no_double hx cover
  let m := p/2
  have ep : p = 2*m+1 := by omega
  have mp : 0 < m := by have := hp.one_lt; omega
  obtain ⟨f,zero,one,recF,rep⟩ := coeffs a hy
  have prod : f p = (f (m+1)-f m)*(f (m+1)+f m) := by
    have h := odd_norm a m
    rw [← ep, rep p, rep (m+1), rep m] at h
    apply mul_right_cancel₀ (pow_ne_zero 2 hy.ne')
    calc
      _ = f p * a.y * a.y := by ring
      _ = _ := by rw [h]; ring
  have force (q : ℕ) (hq : q.Prime) (div : (q : ℤ) ∣ f p) : q = p := by
    have qd := cover q hq (by rw [rep]; exact dvd_mul_of_dvd_left div _)
    have h := coefficient_index a zero one recF (2*m) 1 q hq qd
      (by rw [← ep]; simpa using div)
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (by simpa only [one_mul, ← ep] using h)
  obtain ⟨l,r⟩ := coeff_growth hx zero one recF m mp
  obtain ⟨q,hq,dq⟩ := covered_factor l
  obtain ⟨t,ht,dt⟩ := covered_factor r
  have e₁ := force q hq (by rw [prod]; exact dvd_mul_of_dvd_left dq _)
  have e₂ := force t ht (by rw [prod]; exact dvd_mul_of_dvd_right dt _)
  subst q
  subst t
  have pd := cover p hp (by rw [rep,prod]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dq _) _)
  have sum : (p : ℤ) ∣ (2:ℕ)*f (m+1) := by
    have hsum : (↑(2:ℕ) : ℤ)*f (m+1) =
        (f (m+1)-f m)+(f (m+1)+f m) := by push_cast; ring
    rw [hsum]
    exact dvd_add dq dt
  have fin := coefficient_index a zero one recF m 2 p hp pd sum
  have hdiv : p ∣ p+1 := by rwa [show p+1=2*(m+1) by omega]
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hdiv)

lemma covered_power {d : ℤ} (a : Pell.Solution₁ d) {n : ℕ} (hn : 0 < n)
    (hx : 1 < a.x) (hy : 0 < a.y)
    (cover : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (a^n).y → (q : ℤ) ∣ d) : n = 1 := by
  by_contra hn1
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hn1
  cases k with
  | zero =>
    rw [Nat.mul_zero] at hk
    exact hn.ne' hk
  | succ k =>
    have ax : 0 < a.x := zero_lt_one.trans hx
    have bx := Pell.Solution₁.x_pow_pos ax k.succ
    have bypos := Pell.Solution₁.y_pow_succ_pos ax hy k
    have bx1 : 1 < (a ^ k.succ).x := by
      by_contra h
      have e : (a ^ k.succ).x = 1 := by omega
      have eq := Pell.Solution₁.eq_one_of_x_eq_one
        (Pell.Solution₁.d_pos_of_one_lt_x hx).ne' e
      rw [eq, Pell.Solution₁.y_one] at bypos
      exact lt_irrefl _ bypos
    refine no_prime_power bx1 bypos hp ?_
    rw [← pow_mul, Nat.mul_comm k.succ p, ← hk]
    exact cover

lemma fundamental {d : ℤ} (a : Pell.Solution₁ d) (hx : 1 < a.x) (hy : 0 < a.y)
    (cover : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ a.y → (q : ℤ) ∣ d) :
    Pell.IsFundamental a := by
  obtain ⟨b, hb⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hx) (Pell.Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n, rfl⟩ := hb.eq_pow_of_nonneg (show 0 < a.x from zero_lt_one.trans hx) hy.le
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, pow_zero, Pell.Solution₁.y_one] at hy
    exact lt_irrefl _ hy
  have en := covered_power b hn hb.1 hb.2.1 cover
  rw [en, pow_one]
  exact hb

lemma pell_data {k E Z J D : ℕ}
    (h : (3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
         (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3)) :
    (k+2)^2 = 1+3*(Z*J) ∧ k*(k+4) = 3*(E*D) := by
  rcases h with ⟨he,hd,hz,hj⟩ | ⟨he,hd,hz,hj⟩
  · rw [← Nat.mul_assoc 3 Z J, hz, hj, ← Nat.mul_assoc 3 E D, he, hd]
    constructor <;> ring
  · rw [← Nat.mul_assoc 3 Z J, hz, hj, ← Nat.mul_assoc 3 E D, he, hd]
    constructor <;> ring

lemma cover_y {y c v : ℕ} (hy : 0 < y) (eq : y = c*v^2)
    (same : c.primeFactors = y.primeFactors) :
    ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (v : ℤ) → (q : ℤ) ∣ (↑(3*c : ℕ) : ℤ) := by
  intro q hq hqv
  have qv : q ∣ v := by exact_mod_cast hqv
  have qy : q ∣ y := by
    rw [eq, pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left qv v) c
  have mem : q ∈ c.primeFactors := by
    rw [same]
    exact hq.mem_primeFactors qy hy.ne'
  have q3c : q ∣ 3*c := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mem) 3
  exact_mod_cast q3c

lemma extract_coeff (y : ℕ) (hy : 0 < y) :
    ∃ c v : ℕ, y = c*v^2 ∧ 0 < c ∧ 0 < v ∧ c.primeFactors = y.primeFactors ∧
      c ∣ (∏ t ∈ y.primeFactors, t)^2 := by
  let j := fun p : ℕ => (y.factorization p - 1) % 2 + 1
  let k := fun p : ℕ => (y.factorization p - 1) / 2
  let c := ∏ p ∈ y.primeFactors, p ^ j p
  let v := ∏ p ∈ y.primeFactors, p ^ k p
  have hc : 0 < c := Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
  have hv : 0 < v := Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
  have h : y = c*v^2 := by
    refine (Nat.prod_primeFactors_pow_factorization hy.ne').trans ?_
    unfold c v
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro p hp
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hy.ne' (Nat.dvd_of_mem_primeFactors hp)
    have e : y.factorization p = j p + k p * 2 := by
      dsimp only [j, k]
      omega
    rw [← pow_mul, ← pow_add]
    exact congrArg (fun n : ℕ => p ^ n) e
  refine ⟨c, v, h, hc, hv, ?_, ?_⟩
  · refine Finset.Subset.antisymm
      (Nat.primeFactors_mono (show c ∣ y from ⟨v^2, h⟩) hy.ne') ?_
    intro p hp
    have low : p ∣ p ^ j p := dvd_pow_self p (Nat.succ_ne_zero _)
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (dvd_trans low (Finset.dvd_prod_of_mem (fun t => t ^ j t) hp)) hc.ne'
  · unfold c
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p ?_
    dsimp only [j]
    omega

-- Square extraction keeps each prime once or twice. This forces the Pell solution to be fundamental.
lemma canonical {y k c v : ℕ} (hy : 0 < y) (eq : (k+2)^2 = 1+3*y)
    (prod : y=c*v^2) (vp : 0 < v) (same : c.primeFactors=y.primeFactors) :
    ∃ a : Pell.Solution₁ (↑(3*c : ℕ) : ℤ), Pell.IsFundamental a ∧
      a.x.toNat - 2 = k ∧ c * a.y.toNat^2 = y := by
  have norm : (↑(k+2 : ℕ) : ℤ)^2 - ↑(3*c : ℕ)*(v:ℤ)^2 = 1 := by
    have e : (k+2)^2 = 1 + (3*c)*v^2 := by rw [eq,prod]; ring
    have cast := congrArg (fun z : ℕ => (z:ℤ)) e
    push_cast at cast ⊢
    omega
  let a := Pell.Solution₁.mk _ _ norm
  have hx : 1 < a.x := by change 1 < (↑(k+2 : ℕ) : ℤ); omega
  have ha : 0 < a.y := by change 0 < (v:ℤ); omega
  refine ⟨a,fundamental a hx ha (cover_y hy prod same),?_,?_⟩
  · change (↑(k+2 : ℕ) : ℤ).toNat - 2 = k
    omega
  · change c * (v:ℤ).toNat^2 = y
    simpa using prod.symm

open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1 (even_parts)
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1 (translate x_rate)

-- Both tests depend on the prime set, before any choice of exponents.
lemma prefilter {x y p : ℕ} (xp : 0 < x) (ex : 2 ∣ x) (fx : 4 ∣ x)
    (gap : y=x+1) (eq : x.totient = 2*y.totient)
    (pp : p.Prime) (hp : 2 < p) (dv : p ∣ x) :
    let V := ∏ t ∈ y.primeFactors, (t-1)
    let H := ∏ t ∈ y.primeFactors, t
    4*p*V < (p-1)*H ∧
    ∀ h : ℕ, h ∣ p-1 → h.Coprime H → h ∣ V := by
  intro V H
  let v := y / H
  have rep : v*H = y := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd y)
  have f : y.totient = v*V := Nat.totient_eq_div_primeFactors_mul y
  constructor
  · have bound := x_rate xp ex pp hp dv
    rw [eq,f] at bound
    have lt : 4*p*V*v < (p-1)*H*v := by
      calc
        _ = 2*p*(2*(v*V)) := by ring
        _ ≤ (p-1)*x := bound
        _ < (p-1)*y := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = (p-1)*H*v := by rw [← rep]; ac_rfl
    exact Nat.lt_of_mul_lt_mul_right lt
  · intro h dh co
    have mem : p ∈ x.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hp.ne',pp.mem_primeFactors dv xp.ne'⟩
    obtain ⟨_,_,et,du,_⟩ := even_parts xp fx
    have d : 2*(p-1) ∣ x.totient := by
      rw [et]
      exact Nat.mul_dvd_mul du (Finset.dvd_prod_of_mem (fun t => t-1) mem)
    rw [eq,f] at d
    have cut := dh.trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d)
    have cv : h.Coprime v := by
      apply Nat.coprime_of_dvd
      intro q hq qh qv
      have qy : q ∣ y := qv.trans ⟨H,rep.symm⟩
      have qm := hq.mem_primeFactors qy (show y ≠ 0 by omega)
      have qt : q ∣ H := Finset.dvd_prod_of_mem (fun t => t) qm
      exact hq.not_dvd_one (by rw [← co.gcd_eq_one]; exact Nat.dvd_gcd qh qt)
    exact cv.dvd_of_dvd_mul_left cut

lemma combine_coeff {Z J z j : ℕ} (zp : 0 < Z) (jp : 0 < J) (cop : Z.Coprime J)
    (sz : z.primeFactors = Z.primeFactors) (sj : j.primeFactors = J.primeFactors)
    (zpos : 0 < z) (jpos : 0 < j) (dz : z ∣ (∏ t ∈ Z.primeFactors, t)^2)
    (dj : j ∣ (∏ t ∈ J.primeFactors, t)^2) :
    (z*j).primeFactors = (Z*J).primeFactors ∧ z*j ∣ (∏ t ∈ (Z*J).primeFactors, t)^2 := by
  rw [Nat.primeFactors_mul zp.ne' jp.ne']
  constructor
  · rw [Nat.primeFactors_mul zpos.ne' jpos.ne', sz, sj]
  · rw [Finset.prod_union cop.disjoint_primeFactors, mul_pow]
    exact Nat.mul_dvd_mul dz dj

lemma half_rate {F O : ℕ} (fp : 0 < F) (op : 0 < O)
    (fo : 4 ∣ F) (eq : F.totient = O.totient)
    (near : F ≤ O+3) {L : ℕ} (big : L < O) :
    2*(∏ t ∈ O.primeFactors, (t-1))*L < (∏ t ∈ O.primeFactors, t)*(L+3) := by
  let T := ∏ t ∈ O.primeFactors, t
  let W := ∏ t ∈ O.primeFactors, (t-1)
  have tp : 0 < T := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd O) op
  have cross : T * O.totient = W * O := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change T*(O/T*W) = W*O
    rw [← Nat.mul_assoc, Nat.mul_comm T (O/T), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O),
      Nat.mul_comm O W]
  have bound : 2*F.totient ≤ F := by
    let S := F.primeFactors.erase 2
    let u := F / ∏ t ∈ F.primeFactors, t
    obtain ⟨_,ef,et,_,_⟩ := even_parts fp fo
    change F = 2*u*(∏ t ∈ S, t) at ef
    change F.totient = u*(∏ t ∈ S, (t-1)) at et
    have le : (∏ t ∈ S, (t-1)) ≤ ∏ t ∈ S, t :=
      Finset.prod_le_prod' fun t _ => Nat.sub_le t 1
    rw [et, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (2*u) le).trans_eq ef.symm
  have gate : F*L < (L+3)*O := by
    nlinarith only [Nat.mul_le_mul_right L near, big]
  change 2*W*L < T*(L+3)
  suffices h : 2*W*L*O < T*(L+3)*O by
    exact Nat.lt_of_mul_lt_mul_right h
  calc
    _ = 2*(W*O)*L := by ac_rfl
    _ = 2*F.totient*(T*L) := by rw [← cross, ← eq]; ac_rfl
    _ ≤ F*(T*L) := Nat.mul_le_mul_right _ bound
    _ = T*(F*L) := by ac_rfl
    _ < T*((L+3)*O) := Nat.mul_lt_mul_of_pos_left gate tp
    _ = T*(L+3)*O := by ac_rfl

lemma side_rate {F O w : ℕ} (fp : 0 < F) (op : 0 < O) (fo : 4 ∣ F)
    (eq : F.totient = O.totient) (wp : w.Prime) (wo : 2 < w) (wf : w ∣ F)
    (near : F ≤ O+3) {L : ℕ} (big : L < O) :
    2*w*(∏ t ∈ O.primeFactors, (t-1))*L <
      (w-1)*(∏ t ∈ O.primeFactors, t)*(L+3) := by
  let T := ∏ t ∈ O.primeFactors, t
  let V := ∏ t ∈ O.primeFactors, (t-1)
  have tp : 0 < T := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd O) op
  have cross : T * O.totient = V * O := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change T*(O/T*V) = V*O
    rw [← Nat.mul_assoc, Nat.mul_comm T (O/T), Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O),
      Nat.mul_comm O V]
  have bound := x_rate fp (dvd_trans (by decide : 2 ∣ 4) fo) wp wo wf
  have gate : F*L < (L+3)*O := by
    nlinarith only [Nat.mul_le_mul_right L near, big]
  change 2*w*V*L < (w-1)*T*(L+3)
  suffices h : 2*w*V*L*O < (w-1)*T*(L+3)*O by
    exact Nat.lt_of_mul_lt_mul_right h
  calc
    _ = 2*w*(V*O)*L := by ac_rfl
    _ = 2*w*F.totient*(T*L) := by rw [← cross, ← eq]; ac_rfl
    _ ≤ (w-1)*F*(T*L) := Nat.mul_le_mul_right _ bound
    _ = (w-1)*T*(F*L) := by ac_rfl
    _ < (w-1)*T*((L+3)*O) :=
      Nat.mul_lt_mul_of_pos_left gate (Nat.mul_pos (Nat.sub_pos_of_lt wp.one_lt) tp)
    _ = (w-1)*T*(L+3)*O := by ac_rfl

lemma residue_test {k E Z J D p z j u v : ℕ}
    (layout : (3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3))
    (div : k%4 = 0) (gap : Z*J = E*D+1) (px : p ∣ E*D) (hp : 2 < p)
    (ez : Z=z*u^2) (ej : J=j*v^2) (hz : 0 < z) (hj : 0 < j) :
    let M := 8*p*(z*j)
    ∃ b l : ℕ, b < M ∧ l < M ∧
      let A := z*b^2
      let B := j*l^2
      A*B ≡ 1 [MOD p] ∧
      ((A%4=1 ∧ 3*A ≡ B+2 [MOD M]) ∨ (A%4=3 ∧ 3*A+2 ≡ B [MOD M])) := by
  intro M
  have pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.mul_pos hz hj)
  refine ⟨u%M,v%M,Nat.mod_lt _ pos,Nat.mod_lt _ pos,?_⟩
  let A := z*(u%M)^2
  let B := j*(v%M)^2
  have ha : A ≡ Z [MOD M] := by
    rw [ez]
    exact ((Nat.mod_modEq u M).pow 2).mul_left _
  have hb : B ≡ J [MOD M] := by
    rw [ej]
    exact ((Nat.mod_modEq v M).pow 2).mul_left _
  have low : A%4=Z%4 := ha.of_dvd (show 4 ∣ M from
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) _) _)
  constructor
  · have pm : p ∣ M := dvd_mul_of_dvd_left (dvd_mul_left p 8) _
    apply ((ha.mul hb).of_dvd pm).trans
    rw [gap]
    have h : E*D ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr px
    simpa only [zero_add] using h.add_right 1
  rcases layout with h|h
  · left
    exact ⟨show A%4=1 by omega, (ha.mul_left 3).trans
      (by rw [show 3*Z=J+2 by omega]; exact (hb.add_right 2).symm)⟩
  · right
    exact ⟨show A%4=3 by omega, ((ha.mul_left 3).add_right 2).trans
      (by rw [show 3*Z+2=J by omega]; exact hb.symm)⟩

-- Pick the two primes first. The list and the two product tests bound the
-- coefficient choices before calling the fundamental-solution test.
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → 131 ≤ p → 263 ≤ r →
    p ≤ 227 ∧ r < 255*p →
    2*p ∣ r-1 → 22789*r < p*(100*r+22689) →
    ∀ z j : ℕ, 0 < z → 0 < j → z.Coprime j → 3 ∣ z →
    let c := z*j
    c.primeFactors.card = 22 → r ∈ c.primeFactors →
    let S := c.primeFactors.erase r
    (∃ a b t : ℕ, (a,b,t) ∈ ({(67,79,89), (67,83,83), (67,83,89),
   (71,79,89), (71,83,83), (71,83,89), (71,83,97), (71,83,101),
   (73,79,89), (73,79,97), (73,83,83), (73,83,89), (73,83,97), (73,83,101), (73,83,103),
   (79,83,79), (79,83,83), (79,83,89), (79,83,97), (79,83,101), (79,83,103),
   (79,83,107), (79,83,109), (79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧
      S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b})) →
    let V := ∏ t ∈ c.primeFactors, (t-1)
    let H := ∏ t ∈ c.primeFactors, t
    4*p*V < (p-1)*H →
    (∀ h : ℕ, h ∣ p-1 → h.Coprime H → h ∣ V) →
    c ∣ H^2 →
    let Z₀ := ∏ t ∈ z.primeFactors, t
    let J₀ := ∏ t ∈ j.primeFactors, t
    let Vz := ∏ t ∈ z.primeFactors, (t-1)
    let Vj := ∏ t ∈ j.primeFactors, (t-1)
    2*Vz*10^14 < Z₀*(10^14+3) → 2*Vj*10^14 < J₀*(10^14+3) →
    (2*p*Vz*10^14 < (p-1)*Z₀*(10^14+3) ∨
     2*p*Vj*10^14 < (p-1)*J₀*(10^14+3)) →
    let M := 8*p*c
    (∃ b l : ℕ, b < M ∧ l < M ∧
      let A := z*b^2
      let B := j*l^2
      A*B ≡ 1 [MOD p] ∧
      ((A%4=1 ∧ 3*A ≡ B+2 [MOD M]) ∨ (A%4=3 ∧ 3*A+2 ≡ B [MOD M]))) →
    ∀ a : Pell.Solution₁ (↑(3*c : ℕ) : ℤ), Pell.IsFundamental a →
    (c * a.y.toNat^2).primeFactors = c.primeFactors →
    let k := a.x.toNat - 2
    1268393623316648 ≤ k → k%4 = 0 →
    p^2 ∣ k*(k+4)/3 →
    if k%3 = 0 then
      (k/3).totient ≠ ((k+3)/3).totient ∨ (k+4).totient ≠ (k+1).totient
    else
      ((k+4)/3).totient ≠ ((k+1)/3).totient ∨ k.totient ≠ (k+3).totient

def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → 131 ≤ p → 263 ≤ r →
    229 ≤ p ∧ r = 2*p+1 ∧ r < 1024 →
    2*p ∣ r-1 → 22789*r < p*(100*r+22689) →
    ∀ z j : ℕ, 0 < z → 0 < j → z.Coprime j → 3 ∣ z →
    let c := z*j
    c.primeFactors.card = 22 → r ∈ c.primeFactors →
    let S := c.primeFactors.erase r
    (∃ a b t : ℕ, (a,b,t) ∈ ({(67,79,89), (67,83,83), (67,83,89),
   (71,79,89), (71,83,83), (71,83,89), (71,83,97), (71,83,101),
   (73,79,89), (73,79,97), (73,83,83), (73,83,89), (73,83,97), (73,83,101), (73,83,103),
   (79,83,79), (79,83,83), (79,83,89), (79,83,97), (79,83,101), (79,83,103),
   (79,83,107), (79,83,109), (79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧
      S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b})) →
    let V := ∏ t ∈ c.primeFactors, (t-1)
    let H := ∏ t ∈ c.primeFactors, t
    4*p*V < (p-1)*H →
    (∀ h : ℕ, h ∣ p-1 → h.Coprime H → h ∣ V) →
    c ∣ H^2 →
    let Z₀ := ∏ t ∈ z.primeFactors, t
    let J₀ := ∏ t ∈ j.primeFactors, t
    let Vz := ∏ t ∈ z.primeFactors, (t-1)
    let Vj := ∏ t ∈ j.primeFactors, (t-1)
    2*Vz*10^14 < Z₀*(10^14+3) → 2*Vj*10^14 < J₀*(10^14+3) →
    (2*p*Vz*10^14 < (p-1)*Z₀*(10^14+3) ∨
     2*p*Vj*10^14 < (p-1)*J₀*(10^14+3)) →
    let M := 8*p*c
    (∃ b l : ℕ, b < M ∧ l < M ∧
      let A := z*b^2
      let B := j*l^2
      A*B ≡ 1 [MOD p] ∧
      ((A%4=1 ∧ 3*A ≡ B+2 [MOD M]) ∨ (A%4=3 ∧ 3*A+2 ≡ B [MOD M]))) →
    ∀ a : Pell.Solution₁ (↑(3*c : ℕ) : ℤ), Pell.IsFundamental a →
    (c * a.y.toNat^2).primeFactors = c.primeFactors →
    let k := a.x.toNat - 2
    1268393623316648 ≤ k → k%4 = 0 →
    p^2 ∣ k*(k+4)/3 →
    if k%3 = 0 then
      (k/3).totient ≠ ((k+3)/3).totient ∨ (k+4).totient ≠ (k+1).totient
    else
      ((k+4)/3).totient ≠ ((k+1)/3).totient ∨ k.totient ≠ (k+3).totient

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro small large i hi k Z J E D r big lim div layout et dt
  dsimp only
  intro three hc hr top rr away profile listed p pp hp sq twice window others disjoint
  obtain ⟨xp,ex,gap,cop,eq⟩ := translate big div layout et dt
  obtain ⟨_,lp,rate⟩ := profile p pp hp sq
  have pr := Nat.prime_of_mem_primeFactors hr
  have px : p ∣ E*D := (dvd_mul_right p p).trans (show p*p ∣ E*D by simpa only [pow_two] using sq)
  have fx : 4 ∣ E*D := dvd_mul_of_dvd_left (show 4 ∣ E by rcases layout with h|h <;> omega) D
  obtain ⟨bound,pred⟩ := prefilter xp ex fx gap eq pp hp px
  obtain ⟨norm,scale⟩ := pell_data layout
  have zp : 0 < Z := by rcases layout with h|h <;> omega
  have jp : 0 < J := by rcases layout with h|h <;> omega
  obtain ⟨z,u,ez,zpos,up,sz,dz⟩ := extract_coeff Z zp
  obtain ⟨j,v,ej,jpos,vp,sj,dj⟩ := extract_coeff J jp
  obtain ⟨same,cut⟩ := combine_coeff zp jp cop sz sj zpos jpos dz dj
  have cop' : z.Coprime j := Nat.Coprime.of_dvd
    (show z ∣ Z from ⟨_,ez⟩) (show j ∣ J from ⟨_,ej⟩) cop
  have threeZ : 3 ∣ Z := (Nat.prime_three.dvd_mul.mp three).resolve_right
    (by rcases layout with h|h <;> omega)
  have threez : 3 ∣ z := Nat.dvd_of_mem_primeFactors
    (by rw [sz]; exact Nat.prime_three.mem_primeFactors threeZ zp.ne')
  have prod : Z*J=z*j*(u*v)^2 := by rw [ez,ej]; ring
  obtain ⟨a,fund,ka,rep⟩ := canonical (show 0 < Z*J by omega) norm prod (Nat.mul_pos up vp) same
  have dp : 0 < D := by rcases layout with h|h <;> omega
  have ep : 0 < E := by rcases layout with h|h <;> omega
  have ef : 4 ∣ E := by rcases layout with h|h <;> omega
  have df : 4 ∣ D := by rcases layout with h|h <;> omega
  have zn : E ≤ Z+3 := by rcases layout with h|h <;> omega
  have jn : D ≤ J+3 := by rcases layout with h|h <;> omega
  have zb : 10^14 < Z := by rcases layout with h|h <;> omega
  have jb : 10^14 < J := by rcases layout with h|h <;> omega
  have zr := half_rate ep zp ef et zn zb
  have jr := half_rate dp jp df dt jn jb
  have localCheck := residue_test layout div gap px hp ez ej zpos jpos
  have squared : p^2 ∣ k*(k+4)/3 := by
    rw [scale, show 3*(E*D)/3=E*D by omega]
    exact sq
  have fail : if k%3 = 0 then
      (k/3).totient ≠ ((k+3)/3).totient ∨ (k+4).totient ≠ (k+1).totient
    else
      ((k+4)/3).totient ≠ ((k+1)/3).totient ∨ k.totient ≠ (k+3).totient := by
    have chk := window.elim
      (fun h => small p r pp pr lp rr h twice rate z j zpos jpos cop' threez)
      (fun h => large p r pp pr lp rr h twice rate z j zpos jpos cop' threez)
    dsimp only at chk
    rw [same,sz,sj] at chk
    have can := chk hc hr listed bound pred cut zr jr
    have choose : (2*p*(∏ t ∈ Z.primeFactors, (t-1))*10^14 <
        (p-1)*(∏ t ∈ Z.primeFactors, t)*(10^14+3)) ∨
        (2*p*(∏ t ∈ J.primeFactors, (t-1))*10^14 <
        (p-1)*(∏ t ∈ J.primeFactors, t)*(10^14+3)) :=
      (pp.dvd_mul.mp px).elim
        (fun h => Or.inl (side_rate ep zp ef et pp hp h zn zb))
        (fun h => Or.inr (side_rate dp jp df dt pp hp h jn jb))
    have test := can choose localCheck a fund (congrArg Nat.primeFactors rep)
    rw [ka] at test
    exact test big div squared
  rcases layout with h|h
  · rw [if_pos (show k%3=0 by omega),show k/3=E by omega,show (k+3)/3=Z by omega,
      ← h.2.1,← h.2.2.2] at fail
    exact fail.elim (fun ne => ne et) (fun ne => ne dt)
  · rw [if_neg (show k%3≠0 by omega),show (k+4)/3=E by omega,show (k+1)/3=Z by omega,
      ← h.2.2.2,← h.2.1] at fail
    exact fail.elim (fun ne => ne et) (fun ne => ne dt)

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
