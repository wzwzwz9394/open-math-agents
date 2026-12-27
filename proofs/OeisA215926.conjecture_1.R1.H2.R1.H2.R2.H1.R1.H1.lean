import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
The three-prime case of @TianXyousa's reduction, for 1 ≤ a ≤ 10.
Write t = 2^(a+1) and b² = PQR with bases p < q < r. Put N = tPQ,
F = (t-1)σ(P)σ(Q), D = N - F. Then (N-rD)(1+r+...+R/r) = D-1.
This pins N/D between r and r+1/(r+1), with a further gap between R = r²
and R ≥ r⁴. Bound p and q, then enclose σ(P)/P and σ(Q)/Q by finite
geometric sums and their limits. The kernel checks all remaining intervals.
The prime-power calculation and the decomposition of b² follow the
two-prime argument in OeisA215926.conjecture_1.R1.H2.R1.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace ThreePrimes

/-- An interval test. A/B and C/D enclose tPQ/(tPQ-(t-1)σ(P)σ(Q)).
A zero lower denominator rules out the interval. A zero upper denominator gives no upper bound. -/
def apart (q A B C D : ℕ) : Bool :=
  if B == 0 then true else
  let s := max (q+1) ((A*q-B)/(q*B)+1)
  (C ≤ s*D) || ((C ≤ (s+1)*D) &&
    ((B ≤ (A-s*B)*(s+1)) ||
     (((s*(s+2)+1)*D > C*(s+2)) && ((A-s*B)*s^3 > B))))

def gap (t p q i j : ℕ) (u v : Bool) : Bool :=
  let x := p^(2*i)
  let y := q^(2*j)
  let g := (p*x-1)/(p-1)
  let h := (q*y-1)/(q-1)
  let A := t*x*y
  let B := A - (t-1)*g*h
  let C := t*(if u then x else p-1)*(if v then y else q-1)
  let D := C - (t-1)*(if u then g else p)*(if v then h else q)
  apart q A B C D

def covers (test : ℕ → Bool → Bool) : ℕ → ℕ → Bool
  | 0, k => test k false
  | n+1, k => test k false || (test k true && covers test n (k+1))

def atP (t p q i : ℕ) (u : Bool) : Bool :=
  covers (fun j v => gap t p q i j u v) 4 1

def screen (t p q : ℕ) : Bool :=
  atP t p q 1 true && covers (atP t p q) 3 2

def run (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (a+n) && run f a n

/-- N/(N-F) is just above r. The last condition separates the square
of r from all higher even powers. -/
structure Fit (N F q r : ℕ) : Prop where
  pos : F < N
  qr : q < r
  qp : 0 < q
  below : r * (N-F) < N
  rough : N*q < (r*q+1)*(N-F)
  close : N*(r+1) < (r*(r+1)+1)*(N-F)
  split : (r*(r+2)+1)*(N-F) ≤ N*(r+2) ∨ N*r^3 < (r*r^3+1)*(N-F)

theorem not_apart {q r A B C D : ℕ} (hqr : q < r) (hq : 0 < q) (hb : 0 < B)
    (hu : r * D < C)
    (hx : A*q < (r*q+1)*B)
    (hy : A*(r+1) < (r*(r+1)+1)*B)
    (hz : (r*(r+2)+1)*D ≤ C*(r+2) ∨ A*r^3 < (r*r^3+1)*B) :
    apart q A B C D = false := by
  let s := max (q+1) ((A*q-B)/(q*B)+1)
  have sr : s ≤ r := by
    refine max_le hqr ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hq hb)).mpr ?_)
    rw [add_mul, one_mul, mul_assoc] at hx
    have := Nat.mul_pos (Nat.zero_lt_of_lt hqr) (Nat.mul_pos hq hb)
    omega
  have hno : ¬ C ≤ s*D := not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_right D sr) hu)
  unfold apart
  rw [if_neg (by simp [Nat.ne_of_gt hb])]
  change (decide (C ≤ s*D) || (decide (C ≤ (s+1)*D) && _)) = false
  rw [decide_eq_false hno, Bool.false_or]
  by_cases hs : C ≤ (s+1)*D
  · have eq : r = s := by
      by_contra hne
      exact (not_le_of_gt hu) (hs.trans (Nat.mul_le_mul_right D (by omega)))
    have hh : ¬ B ≤ (A-s*B)*(s+1) := by
      rw [←eq]
      by_cases h : r*B ≤ A
      · rw [Nat.sub_mul, mul_right_comm r B]
        rw [add_mul, one_mul] at hy
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]
        omega
    rw [decide_eq_false hh, Bool.false_or]
    rcases hz with h | h
    · rw [eq] at h
      rw [decide_eq_false (not_lt.mpr h), Bool.false_and, Bool.and_false]
    · have h' : ¬ B < (A-s*B)*s^3 := by
        rw [←eq, Nat.sub_mul, mul_right_comm r B]
        rw [add_mul, one_mul] at h
        omega
      rw [decide_eq_false h', Bool.and_false, Bool.and_false]
  · rw [decide_eq_false hs, Bool.false_and]

/-- Clear cross products so every test uses natural-number arithmetic. -/
theorem transfer {q r N F A L C H : ℕ} (f : Fit N F q r) (ha : 0 < A) (hc : 0 < C)
    (lo : L*N ≤ F*A) (hi : F*C ≤ H*N) :
    apart q A (A-L) C (C-H) = false := by
  have hn := Nat.zero_lt_of_lt f.pos
  have hd : 0 < N-F := Nat.sub_pos_of_lt f.pos
  have hb : 0 < A-L := by
    refine Nat.sub_pos_of_lt (Nat.lt_of_mul_lt_mul_right (a := N) ?_)
    exact lt_of_le_of_lt lo (by rw [mul_comm A]; exact Nat.mul_lt_mul_of_pos_right f.pos ha)
  have low : A*(N-F) ≤ N*(A-L) := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm N A, mul_comm A F, mul_comm N L]
    exact Nat.sub_le_sub_left lo _
  have high : N*(C-H) ≤ C*(N-F) := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm C N, mul_comm N H, mul_comm C F]
    exact Nat.sub_le_sub_left hi _
  have down (k l : ℕ) (h : N*k < l*(N-F)) : A*k < l*(A-L) := by
    apply Nat.lt_of_mul_lt_mul_right (a := N-F)
    calc
      _ = A*(N-F)*k := by ring
      _ ≤ N*(A-L)*k := Nat.mul_le_mul_right _ low
      _ = N*k*(A-L) := by ring
      _ < l*(N-F)*(A-L) := Nat.mul_lt_mul_of_pos_right h hb
      _ = _ := by ring
  refine not_apart f.qr f.qp hb ?_ (down _ _ f.rough) (down _ _ f.close) ?_
  · apply Nat.lt_of_mul_lt_mul_right (a := N)
    calc
      _ = N*(C-H)*r := by ring
      _ ≤ C*(N-F)*r := Nat.mul_le_mul_right _ high
      _ = r*(N-F)*C := by ring
      _ < N*C := Nat.mul_lt_mul_of_pos_right f.below hc
      _ = _ := mul_comm _ _
  · rcases f.split with h | h
    · left
      apply Nat.le_of_mul_le_mul_right _ hd
      calc
        _ = (r*(r+2)+1)*(N-F)*(C-H) := by ring
        _ ≤ N*(r+2)*(C-H) := Nat.mul_le_mul_right _ h
        _ = N*(C-H)*(r+2) := by ring
        _ ≤ C*(N-F)*(r+2) := Nat.mul_le_mul_right _ high
        _ = _ := by ring
    · exact Or.inr (down _ _ h)

/-- The prime-power identity used in the two-prime argument in the parent reduction. -/
theorem geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^e) * (p-1) + 1 = p * p^e := by
  rw [sigma_one_apply_prime_pow hp]
  have h := hp.two_le
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [sum_range_succ _ (e+1), add_mul, add_right_comm, ih, ←pow_succ']
    rw [mul_comm p (p^(e+1)), Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (p^(e+1)) (show 1 ≤ p by omega)
    rw [mul_one] at this
    omega

theorem sigma_gt {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < σ 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  exact sum_pos (fun _ _ => pow_pos hp.pos _) (nonempty_range_iff.mpr (by omega))

theorem increasing {p : ℕ} (hp : p.Prime) {i e : ℕ} (hi : i ≤ e) :
    σ 1 (p^i) * p^e ≤ σ 1 (p^e) * p^i := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 from Nat.sub_pos_of_lt hp.one_lt)
  have he := congrArg (· * p^i) (geom hp e)
  have hj := congrArg (· * p^e) (geom hp i)
  linarith only [he, hj, Nat.pow_le_pow_right hp.pos hi]

def includes (e i : ℕ) (u : Bool) : Prop := i ≤ e ∧ (u = true → i = e)

theorem covered {f : ℕ → Bool → Bool} {n i e : ℕ} (h : covers f n i = true)
    (hi : i ≤ e) : ∃ j u, includes e j u ∧ f j u = true := by
  induction n generalizing i with
  | zero => exact ⟨i,false,⟨hi,by simp⟩,h⟩
  | succ n ih =>
    rw [covers, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨i,false,⟨hi,by simp⟩,h⟩
    · rcases hi.eq_or_lt with he | he
      · exact ⟨i,true,⟨hi,fun _ => he⟩,h.1⟩
      · exact ih h.2 he

theorem point {p e i : ℕ} (hp : p.Prime) {u : Bool} (hr : includes e i u) :
    let x := p^(2*i)
    let g := (p*x-1)/(p-1)
    g * p^(2*e) ≤ σ 1 (p^(2*e)) * x ∧
    0 < (if u then x else p-1) ∧
    σ 1 (p^(2*e)) * (if u then x else p-1) ≤ (if u then g else p) * p^(2*e) := by
  have ep : (p*p^(2*i)-1)/(p-1) = σ 1 (p^(2*i)) := by
    rw [sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le, pow_succ']
  dsimp only
  rw [ep]
  refine ⟨increasing hp (Nat.mul_le_mul_left 2 hr.1), ?_⟩
  split
  · rename_i h
    rw [hr.2 h]
    exact ⟨pow_pos hp.pos _, le_rfl⟩
  · exact ⟨Nat.sub_pos_of_lt hp.one_lt, by have := geom hp (2*e); omega⟩

theorem scaled {a b c d x y z w t k : ℕ} (h : a*x ≤ b*y) (g : c*z ≤ d*w) :
    k*a*c*(t*x*z) ≤ k*b*d*(t*y*w) := by
  calc
    _ = k*t*(a*x)*(c*z) := by ring
    _ ≤ k*t*(b*y)*(d*w) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) g
    _ = _ := by ring

theorem screen_fail {t p q r e f : ℕ}
    (ht : 0 < t) (hp : p.Prime) (hq : q.Prime) (he : 1 ≤ e) (hf : 1 ≤ f)
    (fit : Fit (t*p^(2*e)*q^(2*f))
      ((t-1)*σ 1 (p^(2*e))*σ 1 (q^(2*f))) q r)
    (h : screen t p q = true) : False := by
  have hx : ∃ i u, includes e i u ∧ atP t p q i u = true := by
    rw [screen, Bool.and_eq_true] at h
    rcases he.eq_or_lt with ee | ee
    · exact ⟨1,true,⟨he, fun _ => ee⟩,h.1⟩
    · exact covered h.2 ee
  obtain ⟨i,u,iu,hh⟩ := hx
  unfold atP at hh
  obtain ⟨j,v,jv,hg⟩ := covered hh hf
  have hx := point hp iu
  have hy := point hq jv
  have h0 := transfer fit (Nat.mul_pos (Nat.mul_pos ht (pow_pos hp.pos (2*i))) (pow_pos hq.pos (2*j)))
    (Nat.mul_pos (Nat.mul_pos ht hx.2.1) hy.2.1)
    (scaled hx.1 hy.1) (scaled hx.2.2 hy.2.2)
  change gap t p q i j u v = false at h0
  exact Bool.false_ne_true (h0.symm.trans hg)

/-- Eliminating the last prime power gives an integer one-sided approximation. -/
theorem squeeze {N F q r R Z L : ℕ} (hqr : q < r) (hq : 0 < q)
    (hne : N ≠ r) (hz : Z = R + L) (hr : R + L = r*L + 1)
    (hl : r + 1 ≤ L) (hs : L = r+1 ∨ r^3 ≤ L)
    (h : 1 + F * Z = N * R) : Fit N F q r := by
  have hf : F < N := by
    refine Nat.lt_of_mul_lt_mul_right (a := R) ?_
    have : F*R ≤ F*Z := Nat.mul_le_mul_left F (by omega)
    omega
  let D := N-F
  have hd : D+F = N := Nat.sub_add_cancel hf.le
  have dp : 0 < D := Nat.sub_pos_of_lt hf
  have lp : 0 < L := by omega
  have step : r*D*L + D = N*L + 1 := by
    rw [hz] at h
    linarith only [h, congrArg (D * ·) hr, congrArg (· * R) hd, congrArg (· * L) hd]
  have low : r*D < N := by
    have le : r*D ≤ N := Nat.le_of_mul_le_mul_right (by omega) lp
    rcases le.eq_or_lt with e | e
    · rw [e] at step
      have u : D = 1 := by omega
      rw [u,mul_one] at e
      exact False.elim (hne e.symm)
    · exact e
  let δ := N - r*D
  have dpos : 1 ≤ δ := Nat.sub_pos_of_lt low
  have de : δ + r*D = N := Nat.sub_add_cancel low.le
  have inv : δ * L + 1 = D := by
    linarith only [step, congrArg (· * L) de]
  have strict (w : ℕ) (hw : w ≤ L) : N*w < (r*w+1)*D := by
    linarith only [inv, Nat.mul_le_mul_left δ hw, congrArg (· * w) de]
  refine ⟨hf,hqr,hq,low,strict q (by omega), strict _ hl, ?_⟩
  rcases hs with e | e
  · left
    rw [e] at inv
    change (r*(r+2)+1)*D ≤ N*(r+2)
    linarith only [inv, dpos, congrArg (· * (r+2)) de]
  · exact Or.inr (strict (r^3) e)

theorem fit_of_root {t p q r e f g : ℕ} (ht : 1 < t) (htr : t < r) (hq : 0 < q)
    (hr : r.Prime) (hqr : q < r) (hg : 1 ≤ g)
    (h : 1 + (t-1)*σ 1 (p^(2*e))*σ 1 (q^(2*f))*σ 1 (r^(2*g)) =
      t*p^(2*e)*q^(2*f)*r^(2*g)) :
    Fit (t*p^(2*e)*q^(2*f)) ((t-1)*σ 1 (p^(2*e))*σ 1 (q^(2*f))) q r := by
  have hn : t*p^(2*e)*q^(2*f) ≠ r := by
    intro heq
    have div : t ∣ r := by
      rw [← heq]
      exact ⟨_, mul_assoc _ _ _⟩
    rcases (Nat.dvd_prime hr).mp div with h' | h' <;> omega
  let L := ∑ i ∈ range (2*g), r^i
  have hz : σ 1 (r^(2*g)) = r^(2*g) + L := by
    rw [sigma_one_apply_prime_pow hr, sum_range_succ, add_comm]
  have hz' : r^(2*g) + L = r*L+1 := by
    have hh := geom hr (2*g)
    rw [hz, Nat.mul_sub, mul_one] at hh
    have hle := Nat.mul_le_mul_left (r^(2*g)+L) (show 1 ≤ r from hr.pos)
    rw [mul_one] at hle
    rw [add_mul, mul_comm (r^(2*g)) r, mul_comm L r] at hh hle
    omega
  have hl : r+1 ≤ L := by
    calc
      _ = ∑ i ∈ range 2, r^i := by simp [sum_range_succ,add_comm]
      _ ≤ L := sum_le_sum_of_subset (range_mono (by omega))
  refine squeeze hqr hq hn hz hz' hl ?_ h
  rcases hg.eq_or_lt with he | he
  · left
    subst g
    simp [L,sum_range_succ,add_comm]
  · right
    exact single_le_sum (f := fun i => r^i) (fun _ _ => Nat.zero_le _)
      (show 3 ∈ range (2*g) from mem_range.mpr (by omega))

def leftQ (t p : ℕ) : ℕ :=
  let u := (t-1)*(p^2+p+1)
  max p (u/(t*p^2-u))

def rightQ (t p : ℕ) : ℕ := 2*t*(p-1)/(p-t)

theorem shrink {N F q r C H : ℕ} (h : Fit N F q r) (hc : 0 < C) (hi : F*C ≤ H*N) :
    C*q < H*q + C := by
  have hn := Nat.zero_lt_of_lt h.pos
  have hi' : N*(C-H) ≤ C*(N-F) := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm C N, mul_comm N H, mul_comm C F]
    exact Nat.sub_le_sub_left hi _
  have lt : (C-H)*q < C := by
    apply Nat.lt_of_mul_lt_mul_right (a := N)
    calc
      _ = N*(C-H)*q := by ring
      _ ≤ C*(N-F)*r := Nat.mul_le_mul hi' h.qr.le
      _ = r*(N-F)*C := by ring
      _ < N*C := Nat.mul_lt_mul_of_pos_right h.below hc
      _ = _ := mul_comm _ _
  rw [Nat.sub_mul] at lt
  omega

theorem limits {t p q r e f : ℕ}
    (ht : 1 < t) (tp : t < p) (pq : p < q) (hp : p.Prime) (hq : q.Prime)
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (fit : Fit (t*p^(2*e)*q^(2*f))
      ((t-1)*σ 1 (p^(2*e))*σ 1 (q^(2*f))) q r) :
    p < 3*t ∧ leftQ t p < q ∧ q ≤ rightQ t p := by
  have lp : (p^2+p+1)*p^(2*e) ≤ σ 1 (p^(2*e))*p^2 := by
    have ha := increasing hp (show 2 ≤ 2*e by omega)
    rw [sigma_one_apply_prime_pow (i:=2) hp] at ha
    simpa [sum_range_succ,add_comm,add_assoc,add_left_comm] using ha
  have lq : (q+1)*q^(2*f) ≤ σ 1 (q^(2*f))*q := by
    have ha := increasing hq (show 1 ≤ 2*f by omega)
    rw [sigma_one_apply_prime_pow (i:=1) hq] at ha
    simpa [sum_range_succ,add_comm] using ha
  have tp0 : 0 < t := by omega
  have pp := hp.pos
  have qp := hq.pos
  have low : (t-1)*(p^2+p+1)*(q+1) < t*p^2*q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t*p^(2*e)*q^(2*f))
    exact lt_of_le_of_lt (scaled lp lq) (by
      conv_rhs => rw [mul_comm]
      exact Nat.mul_lt_mul_of_pos_right fit.pos (by positivity))
  let u := (t-1)*(p^2+p+1)
  have left : u/(t*p^2-u) < q := by
    change u*(q+1) < t*p^2*q at low
    have lt : u < t*p^2 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=q)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left u (Nat.le_succ q)) low
    rw [Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt lt), Nat.mul_sub, mul_comm q, mul_comm q u]
    rw [mul_add,mul_one] at low
    omega
  have up : σ 1 (p^(2*e)) * (p-1) ≤ p*p^(2*e) := by
    have := geom hp (2*e)
    omega
  have uq : σ 1 (q^(2*f)) * (q-1) ≤ q*q^(2*f) := by
    have := geom hq (2*f)
    omega
  have cp : 0 < t*(p-1)*(q-1) := Nat.mul_pos
    (Nat.mul_pos tp0 (Nat.sub_pos_of_lt hp.one_lt)) (Nat.sub_pos_of_lt hq.one_lt)
  have high := shrink fit cp (scaled up uq)
  have high' : q*(p-t) < 2*t*(p-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    have h1 := congrArg (· * (p*q^2)) (Nat.sub_add_cancel (show 1 ≤ t by omega))
    have h2 := congrArg (· * (t*q^2)) (Nat.sub_add_cancel (show 1 ≤ p by omega))
    have h3 := congrArg (· * (t*(p-1)*q)) (Nat.sub_add_cancel (show 1 ≤ q by omega))
    have h4 := congrArg (· * (q^2)) (Nat.sub_add_cancel tp.le)
    have h5 := congrArg (· * (t*(p-1))) (Nat.sub_add_cancel (show 1 ≤ q by omega))
    linarith only [high, h1, h2, h3, h4, h5, Nat.zero_le (t*(p-1))]
  have least : p < 3*t := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p)
    have l := Nat.mul_le_mul_right (p-t) pq.le
    have e1 := congrArg (p * ·) (Nat.sub_add_cancel tp.le)
    linarith only [high',l,e1,Nat.mul_le_mul_left (2*t) (Nat.sub_le p 1)]
  exact ⟨least,max_lt pq left,(Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt tp)).mpr high'.le⟩

/-- Product of the primes up to 1300. Only its divisibility into 1300! is needed. -/
def wheel : ℕ := 6584378892022984102527478535433033880558726381642769657434241685768583490488354446515285048818007914434191301644874914319140017965282241704053845031818251895305673316377768879173998033736082485926912404952506060145751434262290737192393453036568454055910347834635341914789251319556298229237972941942203440559136810508624491508031408459992581084079019728649309620226459749405902831341589830229268243718483675503527091474946895479078103910967094516890993265145972617439588883182222412002461703354989982150663614562054736475093096163302966132522696810

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem wheel_dvd : wheel ∣ Nat.factorial 1300 := by decide +kernel

/-- Only residues 1 and 5 modulo 6 can give primes above 3. -/
def qval (j : ℕ) := 3*j+1+j%2

def jLo (t p : ℕ) : ℕ :=
  let v := leftQ t p
  v/3 + if qval (v/3) ≤ v then 1 else 0

def jHi (t p : ℕ) : ℕ := rightQ t p / 3 + 1

def pairTest (t p j : ℕ) : Bool :=
  let q := qval j
  if q ≤ 1300 then !(q.minFac == q) || screen t p q
  else !(Nat.gcd q wheel == 1) || screen t p q

theorem pair_sound {t p q : ℕ} (hq : q.Prime) (e : qval (q/3) = q)
    (test : pairTest t p (q/3) = true) : screen t p q = true := by
  dsimp only [pairTest] at test
  rw [e] at test
  split at test
  · simpa [hq.minFac_eq] using test
  · rename_i h
    have hc : Nat.gcd q wheel = 1 :=
      (hq.coprime_factorial_of_lt (by omega : 1300 < q)).of_dvd_right wheel_dvd
    simpa [hc] using test

theorem val_prime {q : ℕ} (hq : q.Prime) (h : 3 < q) : qval (q/3) = q := by
  have hn : q % 3 ≠ 0 := by
    intro z
    have := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have := hq.eq_two_or_odd
  unfold qval
  omega

theorem jLo_le {t p q : ℕ} (hq : qval (q/3) = q) (hl : leftQ t p < q) :
    jLo t p ≤ q/3 := by
  unfold jLo
  dsimp only
  split
  · rename_i h
    by_cases e : leftQ t p / 3 = q/3
    · rw [e, hq] at h
      omega
    · omega
  · omega

/-- Group the indices into blocks so reduction has bounded stack depth. -/
def pieces (test : ℕ → Bool) (a b : ℕ) : Bool :=
  let d := b-a
  run (fun i => run test (a+128*i) 128) 0 (d/128) &&
    run test (a+128*(d/128)) (d%128)

def Slice (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ j, a ≤ j → j < b → f j = true

theorem run_ok {f : ℕ → Bool} {a d : ℕ} (h : run f a d = true) :
    Slice f a (a+d) := by
  intro j hj hj'
  induction d with
  | zero => omega
  | succ d ih =>
    rw [run, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show j ≤ a+d by omega) with e | e
    · exact e.symm ▸ h.1
    · exact ih h.2 e

theorem piece {f : ℕ → Bool} {a b : ℕ} (h : pieces f a b = true) : Slice f a b := by
  intro j lo hi
  simp only [pieces, Bool.and_eq_true] at h
  by_cases e : (j-a)/128 < (b-a)/128
  · exact run_ok (run_ok h.1 ((j-a)/128) (Nat.zero_le _) (by omega)) j (by omega) (by omega)
  · exact run_ok h.2 j (by omega) (by omega)

theorem glue {f : ℕ → Bool} {a c : ℕ} (b : ℕ) (h : Slice f a b) (k : Slice f b c) :
    Slice f a c := by
  intro j x y
  rcases Nat.lt_or_ge j b with e | e
  · exact h j x e
  · exact k j e y

def Valid (t a b : ℕ) : Prop :=
  ∀ p, a ≤ p → p < b → p.Prime → Slice (pairTest t p) (jLo t p) (jHi t p)

theorem joinValid {t a c : ℕ} (b : ℕ) (h : Valid t a b) (k : Valid t b c) :
    Valid t a c := by
  intro p lo hi hp
  rcases Nat.lt_or_ge p b with e | e
  · exact h p lo e hp
  · exact k p e hi hp

def primeTest (t p : ℕ) : Bool :=
  !(p.minFac == p) || pieces (pairTest t p) (jLo t p) (jHi t p)

theorem block {t a b : ℕ} (h : run (primeTest t) a (b-a) = true) : Valid t a b := by
  intro p lo hi hp
  apply piece
  simpa [primeTest,hp.minFac_eq] using run_ok h p lo (by omega)

theorem single {t p : ℕ} (h : Slice (pairTest t p) (jLo t p) (jHi t p)) :
    Valid t p (p+1) := by
  intro q hq hq' _
  obtain rfl : p = q := by omega
  exact h

theorem sorted {s : Finset ℕ} (h : s.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ s = {p,q,r} := by
  obtain ⟨p,hp,hmin⟩ := s.exists_min_image id (card_pos.mp (by omega))
  have card : (s.erase p).card = 2 := by rw [card_erase_of_mem hp, h]
  obtain ⟨q,r,ne,e⟩ := card_eq_two.mp card
  have en : s = {p,q,r} := by rw [←e, insert_erase hp]
  have larger (z : ℕ) (hz : z ∈ s.erase p) : p < z :=
    lt_of_le_of_ne (hmin z (mem_of_mem_erase hz)) (ne_of_mem_erase hz).symm
  rcases Nat.lt_or_gt_of_ne ne with a | a
  · exact ⟨p,q,r,larger q (by simp [e]),a,en⟩
  · exact ⟨p,r,q,larger r (by simp [e]),a,by rw [en,pair_comm q r]⟩

theorem conclude {t b : ℕ} (ht : 4 ≤ t) (cert : Valid t (t+1) (3*t)) (odd : Odd b)
    (card : b.primeFactors.card = 3) (big : ∀ p ∈ b.primeFactors, t < p) :
    1 + (t-1)*σ 1 (b^2) ≠ t*b^2 := by
  intro heq
  have bn : b ≠ 0 := by rintro rfl; simp at odd
  obtain ⟨p,q,r,hpq,hqr,bs⟩ := sorted card
  have hpr := hpq.trans hqr
  have parts (x : ℕ) (h : x ∈ ({p,q,r} : Finset ℕ)) :
      x.Prime ∧ 1 ≤ b.factorization x ∧ t < x := by
    rw [← bs] at h
    have pri := Nat.prime_of_mem_primeFactors h
    exact ⟨pri,pri.factorization_pos_of_dvd bn (Nat.dvd_of_mem_primeFactors h),big _ h⟩
  obtain ⟨hp,he,tp⟩ := parts p (by simp)
  obtain ⟨hq,hf,_⟩ := parts q (by simp)
  obtain ⟨hr,hg,tr⟩ := parts r (by simp)
  let e := b.factorization p
  let f := b.factorization q
  let g := b.factorization r
  have dec : b^2 = p^(2*e)*q^(2*f)*r^(2*g) := by
    have hh := Nat.prod_factorization_pow_eq_self bn
    rw [Finsupp.prod, Nat.support_factorization, bs, prod_insert (by simp [hpq.ne,hpr.ne]),
      prod_pair hqr.ne] at hh
    calc
      _ = (p^e*(q^f*r^g))^2 := congrArg (·^2) hh.symm
      _ = _ := by
        rw [mul_pow,mul_pow, mul_comm 2 e,mul_comm 2 f,mul_comm 2 g,pow_mul,pow_mul,pow_mul,mul_assoc]
  have pqcop := (Nat.coprime_primes hp hq).mpr hpq.ne
  have prcop := (Nat.coprime_primes hp hr).mpr hpr.ne
  have qrcop := (Nat.coprime_primes hq hr).mpr hqr.ne
  have divsum : σ 1 (b^2) =
      σ 1 (p^(2*e))*σ 1 (q^(2*f))*σ 1 (r^(2*g)) := by
    rw [dec,isMultiplicative_sigma.map_mul_of_coprime
      ((prcop.pow (2*e) (2*g)).mul_left (qrcop.pow (2*f) (2*g))),
      isMultiplicative_sigma.map_mul_of_coprime (pqcop.pow _ _)]
  rw [divsum,dec] at heq
  have fit : Fit (t*p^(2*e)*q^(2*f)) ((t-1)*σ 1 (p^(2*e))*σ 1 (q^(2*f))) q r := by
    apply fit_of_root (by omega) tr hq.pos hr hqr hg
    simpa only [mul_assoc] using heq
  obtain ⟨sm,l,u⟩ := limits (by omega) tp hpq hp hq he hf fit
  have val := val_prime hq (by omega)
  have both := cert p tp sm hp (q/3) (jLo_le val l) (by unfold jHi; omega)
  exact screen_fail (by omega) hp hq he hf fit (pair_sound hq val both)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level1 : Valid 4 5 12 := by
  exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level2 : Valid 8 9 24 := by
  exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level3 : Valid 16 17 48 := by
  exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level4 : Valid 32 33 96 := by
  exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level5 : Valid 64 65 192 := by
  exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level6 : Valid 128 129 384 := by
  exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level7 : Valid 256 257 768 := by
  refine joinValid 277 ?_ ?_
  · refine joinValid 258 ?_ ?_
    · apply single
      refine glue 29313 ?_ ?_
      · exact piece (by decide +kernel)
      · refine glue 36865 ?_ ?_
        · exact piece (by decide +kernel)
        · exact piece (by decide +kernel)
    · exact block (by decide +kernel)
  · refine joinValid 367 ?_ ?_
    · exact block (by decide +kernel)
    · refine joinValid 647 ?_ ?_
      · exact block (by decide +kernel)
      · exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level8 : Valid 512 513 1536 := by
  refine joinValid 577 ?_ ?_
  · refine joinValid 523 ?_ ?_
    · refine joinValid 521 ?_ ?_
      · exact block (by decide +kernel)
      · refine joinValid 522 ?_ ?_
        · apply single
          refine glue 17411 ?_ ?_
          · exact piece (by decide +kernel)
          · exact piece (by decide +kernel)
        · exact block (by decide +kernel)
    · refine joinValid 524 ?_ ?_
      · apply single
        refine glue 15649 ?_ ?_
        · exact piece (by decide +kernel)
        · exact piece (by decide +kernel)
      · refine joinValid 557 ?_ ?_
        · exact block (by decide +kernel)
        · exact block (by decide +kernel)
  · refine joinValid 739 ?_ ?_
    · refine joinValid 613 ?_ ?_
      · exact block (by decide +kernel)
      · refine joinValid 659 ?_ ?_
        · exact block (by decide +kernel)
        · exact block (by decide +kernel)
    · refine joinValid 977 ?_ ?_
      · refine joinValid 839 ?_ ?_
        · exact block (by decide +kernel)
        · exact block (by decide +kernel)
      · refine joinValid 1129 ?_ ?_
        · exact block (by decide +kernel)
        · exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level9 : Valid 1024 1025 3072 := by
  refine joinValid 1163 ?_ ?_
  · refine joinValid 1062 ?_ ?_
    · refine joinValid 1040 ?_ ?_
      · refine joinValid 1033 ?_ ?_
        · refine joinValid 1031 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1032 ?_ ?_
            · apply single
              refine glue 72873 ?_ ?_
              · refine glue 57769 ?_ ?_
                · exact piece (by decide +kernel)
                · refine glue 65321 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
              · refine glue 87977 ?_ ?_
                · refine glue 80425 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
                · refine glue 95529 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 1034 ?_ ?_
          · apply single
            refine glue 61791 ?_ ?_
            · refine glue 46687 ?_ ?_
              · exact piece (by decide +kernel)
              · refine glue 54239 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
            · refine glue 69343 ?_ ?_
              · exact piece (by decide +kernel)
              · refine glue 76895 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
          · refine joinValid 1039 ?_ ?_
            · exact block (by decide +kernel)
            · apply single
              refine glue 38723 ?_ ?_
              · refine glue 31171 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
              · refine glue 46275 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
      · refine joinValid 1051 ?_ ?_
        · refine joinValid 1049 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1050 ?_ ?_
            · apply single
              refine glue 21860 ?_ ?_
              · exact piece (by decide +kernel)
              · exact piece (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 1052 ?_ ?_
          · apply single
            refine glue 20825 ?_ ?_
            · exact piece (by decide +kernel)
            · exact piece (by decide +kernel)
          · refine joinValid 1061 ?_ ?_
            · exact block (by decide +kernel)
            · apply single
              refine glue 17330 ?_ ?_
              · exact piece (by decide +kernel)
              · exact piece (by decide +kernel)
    · refine joinValid 1093 ?_ ?_
      · refine joinValid 1069 ?_ ?_
        · refine joinValid 1063 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1064 ?_ ?_
            · apply single
              refine glue 16846 ?_ ?_
              · exact piece (by decide +kernel)
              · exact piece (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 1070 ?_ ?_
          · apply single
            refine glue 15653 ?_ ?_
            · exact piece (by decide +kernel)
            · exact piece (by decide +kernel)
          · refine joinValid 1091 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
      · refine joinValid 1109 ?_ ?_
        · refine joinValid 1097 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1103 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 1123 ?_ ?_
          · refine joinValid 1117 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
          · refine joinValid 1151 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
  · refine joinValid 1549 ?_ ?_
    · refine joinValid 1297 ?_ ?_
      · refine joinValid 1223 ?_ ?_
        · refine joinValid 1181 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1201 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 1237 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1279 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
      · refine joinValid 1427 ?_ ?_
        · refine joinValid 1319 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1373 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 1453 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1489 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
    · refine joinValid 1933 ?_ ?_
      · refine joinValid 1709 ?_ ?_
        · refine joinValid 1597 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1637 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 1783 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 1867 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
      · refine joinValid 2203 ?_ ?_
        · refine joinValid 2011 ?_ ?_
          · exact block (by decide +kernel)
          · refine joinValid 2089 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
        · refine joinValid 2437 ?_ ?_
          · refine joinValid 2309 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)
          · refine joinValid 2671 ?_ ?_
            · exact block (by decide +kernel)
            · exact block (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem level10 : Valid 2048 2049 6144 := by
  refine joinValid 2477 ?_ ?_
  · refine joinValid 2213 ?_ ?_
    · refine joinValid 2114 ?_ ?_
      · refine joinValid 2084 ?_ ?_
        · refine joinValid 2069 ?_ ?_
          · refine joinValid 2054 ?_ ?_
            · refine joinValid 2053 ?_ ?_
              · exact block (by decide +kernel)
              · apply single
                refine glue 423627 ?_ ?_
                · refine glue 348107 ?_ ?_
                  · refine glue 310347 ?_ ?_
                    · refine glue 295243 ?_ ?_
                      · refine glue 287691 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 302795 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                    · refine glue 325451 ?_ ?_
                      · refine glue 317899 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 333003 ?_ ?_
                        · exact piece (by decide +kernel)
                        · refine glue 340555 ?_ ?_
                          · exact piece (by decide +kernel)
                          · exact piece (by decide +kernel)
                  · refine glue 385867 ?_ ?_
                    · refine glue 363211 ?_ ?_
                      · refine glue 355659 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 370763 ?_ ?_
                        · exact piece (by decide +kernel)
                        · refine glue 378315 ?_ ?_
                          · exact piece (by decide +kernel)
                          · exact piece (by decide +kernel)
                    · refine glue 400971 ?_ ?_
                      · refine glue 393419 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 408523 ?_ ?_
                        · exact piece (by decide +kernel)
                        · refine glue 416075 ?_ ?_
                          · exact piece (by decide +kernel)
                          · exact piece (by decide +kernel)
                · refine glue 491595 ?_ ?_
                  · refine glue 453835 ?_ ?_
                    · refine glue 438731 ?_ ?_
                      · refine glue 431179 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 446283 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                    · refine glue 468939 ?_ ?_
                      · refine glue 461387 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 476491 ?_ ?_
                        · exact piece (by decide +kernel)
                        · refine glue 484043 ?_ ?_
                          · exact piece (by decide +kernel)
                          · exact piece (by decide +kernel)
                  · refine glue 529355 ?_ ?_
                    · refine glue 506699 ?_ ?_
                      · refine glue 499147 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 514251 ?_ ?_
                        · exact piece (by decide +kernel)
                        · refine glue 521803 ?_ ?_
                          · exact piece (by decide +kernel)
                          · exact piece (by decide +kernel)
                    · refine glue 544459 ?_ ?_
                      · refine glue 536907 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 552011 ?_ ?_
                        · exact piece (by decide +kernel)
                        · refine glue 559563 ?_ ?_
                          · exact piece (by decide +kernel)
                          · exact piece (by decide +kernel)
            · refine joinValid 2063 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2064 ?_ ?_
                · apply single
                  refine glue 139153 ?_ ?_
                  · refine glue 116497 ?_ ?_
                    · refine glue 101393 ?_ ?_
                      · exact piece (by decide +kernel)
                      · refine glue 108945 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                    · refine glue 124049 ?_ ?_
                      · exact piece (by decide +kernel)
                      · refine glue 131601 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                  · refine glue 161809 ?_ ?_
                    · refine glue 146705 ?_ ?_
                      · exact piece (by decide +kernel)
                      · refine glue 154257 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                    · refine glue 176913 ?_ ?_
                      · refine glue 169361 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                      · refine glue 184465 ?_ ?_
                        · exact piece (by decide +kernel)
                        · exact piece (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2081 ?_ ?_
            · refine joinValid 2070 ?_ ?_
              · apply single
                refine glue 97433 ?_ ?_
                · refine glue 82329 ?_ ?_
                  · refine glue 74777 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
                  · refine glue 89881 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
                · refine glue 112537 ?_ ?_
                  · refine glue 104985 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
                  · refine glue 120089 ?_ ?_
                    · exact piece (by decide +kernel)
                    · refine glue 127641 ?_ ?_
                      · exact piece (by decide +kernel)
                      · exact piece (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2082 ?_ ?_
              · apply single
                refine glue 65684 ?_ ?_
                · refine glue 50580 ?_ ?_
                  · exact piece (by decide +kernel)
                  · refine glue 58132 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
                · refine glue 73236 ?_ ?_
                  · exact piece (by decide +kernel)
                  · refine glue 80788 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
              · refine joinValid 2083 ?_ ?_
                · exact block (by decide +kernel)
                · apply single
                  refine glue 63264 ?_ ?_
                  · refine glue 48160 ?_ ?_
                    · exact piece (by decide +kernel)
                    · refine glue 55712 ?_ ?_
                      · exact piece (by decide +kernel)
                      · exact piece (by decide +kernel)
                  · refine glue 70816 ?_ ?_
                    · exact piece (by decide +kernel)
                    · refine glue 78368 ?_ ?_
                      · exact piece (by decide +kernel)
                      · exact piece (by decide +kernel)
        · refine joinValid 2099 ?_ ?_
          · refine joinValid 2088 ?_ ?_
            · refine joinValid 2087 ?_ ?_
              · exact block (by decide +kernel)
              · apply single
                refine glue 51617 ?_ ?_
                · refine glue 44065 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
                · refine glue 59169 ?_ ?_
                  · exact piece (by decide +kernel)
                  · refine glue 66721 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
            · refine joinValid 2089 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2090 ?_ ?_
                · apply single
                  refine glue 49869 ?_ ?_
                  · refine glue 42317 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
                  · refine glue 57421 ?_ ?_
                    · exact piece (by decide +kernel)
                    · refine glue 64973 ?_ ?_
                      · exact piece (by decide +kernel)
                      · exact piece (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2111 ?_ ?_
            · refine joinValid 2100 ?_ ?_
              · apply single
                refine glue 43187 ?_ ?_
                · refine glue 35635 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
                · refine glue 50739 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2112 ?_ ?_
              · apply single
                refine glue 37967 ?_ ?_
                · refine glue 30415 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
                · refine glue 45519 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
              · refine joinValid 2113 ?_ ?_
                · exact block (by decide +kernel)
                · apply single
                  refine glue 29733 ?_ ?_
                  · exact piece (by decide +kernel)
                  · refine glue 37285 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
      · refine joinValid 2144 ?_ ?_
        · refine joinValid 2137 ?_ ?_
          · refine joinValid 2130 ?_ ?_
            · refine joinValid 2129 ?_ ?_
              · exact block (by decide +kernel)
              · apply single
                refine glue 25486 ?_ ?_
                · exact piece (by decide +kernel)
                · refine glue 33038 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
            · refine joinValid 2131 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2132 ?_ ?_
                · apply single
                  refine glue 25071 ?_ ?_
                  · exact piece (by decide +kernel)
                  · refine glue 32623 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2141 ?_ ?_
            · refine joinValid 2138 ?_ ?_
              · apply single
                refine glue 23935 ?_ ?_
                · exact piece (by decide +kernel)
                · refine glue 31487 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2142 ?_ ?_
              · apply single
                refine glue 23260 ?_ ?_
                · exact piece (by decide +kernel)
                · refine glue 30812 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
              · refine joinValid 2143 ?_ ?_
                · exact block (by decide +kernel)
                · apply single
                  refine glue 22944 ?_ ?_
                  · exact piece (by decide +kernel)
                  · refine glue 30496 ?_ ?_
                    · exact piece (by decide +kernel)
                    · exact piece (by decide +kernel)
        · refine joinValid 2179 ?_ ?_
          · refine joinValid 2154 ?_ ?_
            · refine joinValid 2153 ?_ ?_
              · exact block (by decide +kernel)
              · apply single
                refine glue 21543 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
            · refine joinValid 2161 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2162 ?_ ?_
                · apply single
                  refine glue 20601 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2204 ?_ ?_
            · refine joinValid 2180 ?_ ?_
              · apply single
                refine glue 18901 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
              · refine joinValid 2203 ?_ ?_
                · exact block (by decide +kernel)
                · apply single
                  refine glue 17250 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
            · refine joinValid 2207 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2208 ?_ ?_
                · apply single
                  refine glue 17023 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
                · exact block (by decide +kernel)
    · refine joinValid 2339 ?_ ?_
      · refine joinValid 2251 ?_ ?_
        · refine joinValid 2238 ?_ ?_
          · refine joinValid 2221 ?_ ?_
            · refine joinValid 2214 ?_ ?_
              · apply single
                refine glue 16703 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2222 ?_ ?_
              · apply single
                refine glue 16312 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
              · refine joinValid 2237 ?_ ?_
                · exact block (by decide +kernel)
                · apply single
                  refine glue 15628 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
          · refine joinValid 2240 ?_ ?_
            · refine joinValid 2239 ?_ ?_
              · exact block (by decide +kernel)
              · apply single
                refine glue 15551 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
            · refine joinValid 2243 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2244 ?_ ?_
                · apply single
                  refine glue 15401 ?_ ?_
                  · exact piece (by decide +kernel)
                  · exact piece (by decide +kernel)
                · exact block (by decide +kernel)
        · refine joinValid 2287 ?_ ?_
          · refine joinValid 2269 ?_ ?_
            · refine joinValid 2252 ?_ ?_
              · apply single
                refine glue 15118 ?_ ?_
                · exact piece (by decide +kernel)
                · exact piece (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2273 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2281 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2309 ?_ ?_
            · refine joinValid 2293 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2297 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
            · refine joinValid 2311 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2333 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
      · refine joinValid 2393 ?_ ?_
        · refine joinValid 2371 ?_ ?_
          · refine joinValid 2347 ?_ ?_
            · refine joinValid 2341 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2351 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2357 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2381 ?_ ?_
            · refine joinValid 2377 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2383 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2389 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
        · refine joinValid 2437 ?_ ?_
          · refine joinValid 2411 ?_ ?_
            · refine joinValid 2399 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2417 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2423 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2459 ?_ ?_
            · refine joinValid 2441 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2447 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
            · refine joinValid 2467 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2473 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
  · refine joinValid 3343 ?_ ?_
    · refine joinValid 2791 ?_ ?_
      · refine joinValid 2663 ?_ ?_
        · refine joinValid 2579 ?_ ?_
          · refine joinValid 2531 ?_ ?_
            · refine joinValid 2503 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2543 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2551 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2617 ?_ ?_
            · refine joinValid 2593 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2633 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2657 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
        · refine joinValid 2713 ?_ ?_
          · refine joinValid 2687 ?_ ?_
            · refine joinValid 2677 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2693 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2707 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2741 ?_ ?_
            · refine joinValid 2729 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2753 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2777 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
      · refine joinValid 3023 ?_ ?_
        · refine joinValid 2897 ?_ ?_
          · refine joinValid 2819 ?_ ?_
            · refine joinValid 2801 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2843 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 2861 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 2953 ?_ ?_
            · refine joinValid 2917 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 2969 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3001 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
        · refine joinValid 3169 ?_ ?_
          · refine joinValid 3079 ?_ ?_
            · refine joinValid 3049 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 3109 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3137 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 3253 ?_ ?_
            · refine joinValid 3191 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3217 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
            · refine joinValid 3299 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3319 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
    · refine joinValid 4091 ?_ ?_
      · refine joinValid 3659 ?_ ?_
        · refine joinValid 3517 ?_ ?_
          · refine joinValid 3407 ?_ ?_
            · refine joinValid 3371 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 3457 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3469 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 3559 ?_ ?_
            · refine joinValid 3539 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 3593 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3623 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
        · refine joinValid 3847 ?_ ?_
          · refine joinValid 3719 ?_ ?_
            · refine joinValid 3691 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 3761 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3797 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 3947 ?_ ?_
            · refine joinValid 3881 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 3919 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
            · refine joinValid 4007 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 4049 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
      · refine joinValid 4603 ?_ ?_
        · refine joinValid 4297 ?_ ?_
          · refine joinValid 4159 ?_ ?_
            · refine joinValid 4129 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 4219 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 4259 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 4423 ?_ ?_
            · refine joinValid 4363 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 4483 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 4547 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
        · refine joinValid 4999 ?_ ?_
          · refine joinValid 4733 ?_ ?_
            · refine joinValid 4663 ?_ ?_
              · exact block (by decide +kernel)
              · exact block (by decide +kernel)
            · refine joinValid 4813 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 4931 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
          · refine joinValid 5387 ?_ ?_
            · refine joinValid 5099 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 5227 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)
            · refine joinValid 5521 ?_ ?_
              · exact block (by decide +kernel)
              · refine joinValid 5783 ?_ ?_
                · exact block (by decide +kernel)
                · exact block (by decide +kernel)

end ThreePrimes

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro a b _ alo ahi odd card big
  interval_cases a
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level1 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level2 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level3 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level4 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level5 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level6 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level7 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level8 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level9 odd card big
  · exact ThreePrimes.conclude (by decide) ThreePrimes.level10 odd card big
