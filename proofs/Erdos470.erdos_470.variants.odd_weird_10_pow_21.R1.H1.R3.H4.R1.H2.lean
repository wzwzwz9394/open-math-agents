import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1

/-!
For the branch with least cofactor prime above 304, extract the two smallest
distinct primes and bound them using the divisor sum. Establish an interval
of attainable sums for the two-prime seed and grow it along subsequent layers.
For the small excesses, certify a finite prefix tree separately. Each terminal
inequality is checked in the kernel. No assumption on the result of a search
is used. See Fang (2022), arXiv:2207.12906 for context on the original bound.
-/

open Finset
namespace Dense315
abbrev total (s : Finset ℕ) := ∑ d ∈ s, d
abbrev full (a : ℕ) := total a.divisors
abbrev part (a : ℕ) := total a.properDivisors
abbrev excess (m : ℕ) := part (315*m) - 315*m

structure Inputs (m : ℕ) : Prop where
  many : 1 < m
  cap : 315*m < 10^21
  odd : Odd m
  abundant : (315*m).Abundant
  primitive : ∀ d ∈ (315*m).properDivisors, d.Deficient
  least : 304 < m.minFac
  large : 621 < excess m

structure Pair (p q : ℕ) : Prop where
  pp : p.Prime
  qp : q.Prime
  lo : 307 ≤ p
  pq : p < q
  pmax : p ≤ 617
  qmax : q ≤ 787
  ratio : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧ 315*p*q^k < 10^21 ∧
    105*(p-1)*(q-1)^k < 104*p*q^k

def seed (p q : ℕ) : Finset ℕ :=
  let D := (315 : ℕ).divisors
  D ∪ D.image (p * ·) ∪ D.image (q * ·)

def Hit (S : Finset ℕ) (E : ℕ) : Prop :=
  ∃ s ⊆ S \ (315 : ℕ).properDivisors, ∃ r : ℕ,
    total s + r = E ∧ r ≤ 309 ∧ r ≠ 2 ∧ r ≠ 307

def Dense (S : Finset ℕ) : Prop := ∀ t : ℕ, 3550 ≤ t → t + 3550 ≤ total S → Hit S t

def Extract : Prop := ∀ m, Inputs m → ∃ p q a b v : ℕ, Pair p q ∧
  1 ≤ a ∧ 1 ≤ b ∧ 0 < v ∧ m = p^a*q^b*v ∧ (∀ r : ℕ, r.Prime → r ∣ v → q < r)

def SeedCertificate : Prop := ∀ p q, Pair p q →
  2*p*q + 7100 ≤ 624*(1+p+q) ∧ Dense (seed p q)

def SmallCertificate : Prop := ∀ m, Inputs m → excess m < 3600 →
  Hit (315*m).properDivisors (excess m)

def Finish : Prop := Extract → SeedCertificate → SmallCertificate →
  ∀ m, Inputs m → Hit (315*m).properDivisors (excess m)
end Dense315

open Finset
namespace Dense315

lemma Hit.mono {S T : Finset ℕ} {E : ℕ} (h : Hit S E) (st : S ⊆ T) : Hit T E := by
  obtain ⟨s,hs,r,hr⟩ := h
  refine ⟨s,?_,r,hr⟩
  intro d hd
  obtain ⟨l,n⟩ := mem_sdiff.mp (hs hd)
  exact mem_sdiff.mpr ⟨st l,n⟩

lemma Dense.insert {S : Finset ℕ} {x : ℕ} (h : Dense S) (ne : x ∉ S)
    (out : x ∉ (315 : ℕ).properDivisors) (bound : x + 7099 ≤ total S) : Dense (Insert.insert x S) := by
  intro t lo hi
  have add : total (Insert.insert x S) = x + total S := sum_insert ne
  rw [add] at hi
  by_cases small : t + 3550 ≤ total S
  · exact (h t lo small).mono (subset_insert _ _)
  obtain ⟨s,hs,r,he,hr⟩ := h (t-x) (by omega) (by omega)
  have nx : x ∉ s := fun hx => ne (mem_sdiff.mp (hs hx)).1
  refine ⟨Insert.insert x s,?_,r,?_,hr⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hmem
    · exact mem_sdiff.mpr ⟨mem_insert_self ..,out⟩
    obtain ⟨l,n⟩ := mem_sdiff.mp (hs hmem)
    exact mem_sdiff.mpr ⟨mem_insert_of_mem l,n⟩
  have eq : total (Insert.insert x s) = x + total s := sum_insert nx
  omega
end Dense315

open Finset
namespace Dense315

lemma extractBlock {v : ℕ} (hv : 1 < v) :
    ∃ p a w : ℕ, p = v.minFac ∧ p.Prime ∧ 1 ≤ a ∧ 0 < w ∧ v = p^a*w ∧
        ¬ p ∣ w ∧ (∀ r : ℕ, r.Prime → r ∣ w → p < r) := by
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ v := Nat.minFac_dvd v
  obtain ⟨a,w,hw,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v ≠ 0 by omega) p pp.ne_one
  refine ⟨p,a,w,rfl,pp,?_,?_,he,hw,?_⟩
  · by_contra! h
    have ha : a = 0 := by omega
    simp [ha] at he
    exact hw (he ▸ pd)
  · rw [he] at hv
    exact Nat.pos_of_mul_pos_left (by omega : 0 < p^a*w)
  · intro r hr hd
    have dd : r ∣ v := by rw [he]; exact dvd_mul_of_dvd_right hd _
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le dd) (by
      exact fun e => hw (e.symm ▸ hd))

lemma eulerLayer {p q a w : ℕ} (hp : p.Prime) (hw : ¬ p ∣ w)
    (hq : 2 ≤ q) (hl : q ≤ p) :
    (q-1) * full (p^a*w) ≤ q * p^a * full w := by
  have cp := (hp.coprime_iff_not_dvd.mpr hw).pow_left a
  have g : (p-1) * full (p^a) + 1 = p * p^a := by
    unfold full total
    rw [Nat.sum_divisors_prime_pow hp, mul_comm, mul_comm p, ← pow_succ]
    have h := geom_sum_mul_add (p-1) (a+1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact h
  have h : (q-1) * full (p^a) ≤ q * p^a := by
    apply le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    have m : (q-1)*p ≤ (p-1)*q := by
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm q]
      omega
    calc
      _ = (q-1)*((p-1)*full (p^a)) := by ring
      _ ≤ (q-1)*(p*p^a) := Nat.mul_le_mul_left _ (by omega)
      _ = (q-1)*p*p^a := by ring
      _ ≤ (p-1)*q*p^a := Nat.mul_le_mul_right _ m
      _ = _ := by ring
  have e : full (p^a*w) = full (p^a) * full w := cp.sum_divisors_mul
  rw [e, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

lemma tailRatio (k q v : ℕ) (hq : 2 ≤ q) (hv : 0 < v)
    (hl : ∀ p : ℕ, p.Prime → p ∣ v → q ≤ p) (hs : v < q^(k+1)) :
    (q-1)^k * full v ≤ q^k * v := by
  induction k generalizing v with
  | zero =>
    by_cases e : v = 1
    · simp [e,full,total]
    have h := hl _ (Nat.minFac_prime e) (Nat.minFac_dvd v)
    have b := Nat.le_of_dvd hv (Nat.minFac_dvd v)
    rw [pow_one] at hs
    omega
  | succ k ih =>
    by_cases h : v = 1
    · simpa [h,full,total] using Nat.pow_le_pow_left (Nat.sub_le q 1) (k+1)
    obtain ⟨p,a,w,ep,pp,ha,hw,he,hn,hm⟩ := extractBlock (show 1 < v by omega)
    have u := hl _ pp (ep.symm ▸ Nat.minFac_dvd v : p ∣ v)
    have pa : q ≤ p^a := u.trans (Nat.le_self_pow (by omega) _)
    have ws : w < q^(k+1) := by
      by_contra! z
      rw [he,pow_succ q (k+1),mul_comm (q^(k+1))] at hs
      exact hs.not_ge (Nat.mul_le_mul pa z)
    have b := ih w hw (fun r hr d => u.trans (hm r hr d).le) ws
    rw [he,pow_succ,pow_succ]
    calc
      _ = (q-1)^k*((q-1)*full (p^a*w)) := by ring
      _ ≤ (q-1)^k*(q*p^a*full w) := Nat.mul_le_mul_left _ (eulerLayer pp hn hq u)
      _ = q*p^a*((q-1)^k*full w) := by ring
      _ ≤ q*p^a*(q^k*w) := Nat.mul_le_mul_left _ b
      _ = _ := by ring

lemma ratioCmp {p p₀ : ℕ} (hp : p₀ ≤ p) : p * (p₀-1) ≤ (p-1) * p₀ := by
  rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]
  omega

lemma cutoffPair {p q k p₀ q₀ : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (lp : 2 ≤ p₀) (lq : 2 ≤ q₀)
    (bound : 10^21 ≤ 315*p₀*q₀^6)
    (bad : 104*p₀*q₀^5 ≤ 105*(p₀-1)*(q₀-1)^5)
    (cap : 315*p*q^k < 10^21)
    (ratio : 105*(p-1)*(q-1)^k < 104*p*q^k) : False := by
  have h : k ≤ 5 := by
    by_contra! e
    apply cap.not_ge
    exact bound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
      ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have B : q^k*(q₀-1)^5 ≤ (q-1)^k*q₀^5 := by
    have g := Nat.pow_le_pow_left (ratioCmp hq) k
    rw [mul_pow,mul_pow] at g
    have w := Nat.mul_le_mul g (Nat.pow_le_pow_left (Nat.sub_le q₀ 1) (5-k))
    rw [mul_assoc,mul_assoc ((q-1)^k),← pow_add,← pow_add,Nat.add_sub_of_le h] at w
    exact w
  have pos : 0 < (p₀-1)*(q₀-1)^5 := by
    have a : 0 < p₀-1 := by omega
    have b : 0 < q₀-1 := by omega
    positivity
  have u := Nat.mul_le_mul (ratioCmp hp) B
  apply (Nat.mul_lt_mul_of_pos_right ratio pos).not_ge
  calc
    _ = 104*(p*(p₀-1)*(q^k*(q₀-1)^5)) := by ring
    _ ≤ 104*((p-1)*p₀*((q-1)^k*q₀^5)) := Nat.mul_le_mul_left _ u
    _ = (104*p₀*q₀^5)*((p-1)*(q-1)^k) := by ring
    _ ≤ (105*(p₀-1)*(q₀-1)^5)*((p-1)*(q-1)^k) := Nat.mul_le_mul_right _ bad
    _ = _ := by ring

lemma fromBounds {p q k : ℕ} (pp : p.Prime) (qp : q.Prime) (lo : 307 ≤ p)
    (sep : p < q) (hk : 1 ≤ k) (cap : 315*p*q^k < 10^21)
    (ratio : 105*(p-1)*(q-1)^k < 104*p*q^k) : Pair p q := by
  have hi : k ≤ 6 := by
    by_contra! e
    apply cap.not_ge
    exact le_trans (by decide : 10^21 ≤ 315*307*307^7)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ lo) ((Nat.pow_le_pow_left (lo.trans sep.le) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))
  refine ⟨pp,qp,lo,sep,?_,?_,k,hk,hi,cap,ratio⟩
  · by_contra! e
    have hx : 619 ≤ p := by
      by_contra! w
      have : p = 618 := by omega
      rw [this] at pp
      exact (by norm_num : ¬ Nat.Prime 618) pp
    have hy : 631 ≤ q := by
      by_contra! w
      have h0 : 620 ≤ q := by omega
      interval_cases q <;> exact absurd qp (by norm_num)
    exact cutoffPair hx hy (by decide) (by decide) (by decide) (by decide) cap ratio
  · by_contra! e
    have hy : 794 ≤ q := by
      by_contra! w
      interval_cases q <;> exact absurd qp (by norm_num)
    exact cutoffPair lo hy (by decide) (by decide) (by decide) (by decide) cap ratio

lemma mul315Ratio {m : ℕ} (h : Inputs m) : 105*m < 104*full m := by
  have co : Nat.Coprime 315 m := by
    apply Nat.coprime_of_dvd
    intro k hk hd hm
    have mf := Nat.minFac_le_of_dvd hk.two_le hm
    have lo := h.least
    change k ∣ 3 * 3 * 5 * 7 at hd
    rcases hk.dvd_mul.mp hd with a|a
    · rcases hk.dvd_mul.mp a with b|b
      · have := Nat.le_of_dvd (by decide : 0 < 3*3) b
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) b
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) a
      omega
  have e : full (315*m) = full 315 * full m := co.sum_divisors_mul
  have w : full 315 = 624 := by decide +kernel
  rw [w] at e
  have e₁ : full (315*m) = part (315*m) + 315*m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have e₂ : 315*m < part (315*m) := h.abundant
  omega

theorem extracted : Extract := by
  intro m hm
  obtain ⟨p,a,u,ep,pp,ha,hu,he,hnu,hmn⟩ := extractBlock hm.many
  have lo : 307 ≤ p := by
    have e : 304 < p := ep.symm ▸ hm.least
    by_contra! z
    interval_cases p <;> exact absurd pp (by norm_num)
  have er := eulerLayer (a:=a) pp hnu pp.two_le le_rfl
  have main : 105*(p-1)*u < 104*p*full u := by
    have ab := mul315Ratio hm
    rw [he] at ab
    have t : 0 < p-1 := by omega
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p^a))
    calc
      _ = (p-1)*(105*(p^a*u)) := by ring
      _ < (p-1)*(104*full (p^a*u)) := Nat.mul_lt_mul_of_pos_left ab t
      _ = 104*((p-1)*full (p^a*u)) := by ring
      _ ≤ 104*(p*p^a*full u) := Nat.mul_le_mul_left _ er
      _ = _ := by ring
  have hu' : 1 < u := by
    by_contra! hu'
    have : u = 1 := by omega
    rw [this] at main
    have e : full 1 = 1 := by simp [full,total]
    rw [e] at main
    omega
  obtain ⟨q,b,v,eq,qp,hb,hv,hue,_,hvm⟩ := extractBlock hu'
  have qd : q ∣ u := eq.symm ▸ Nat.minFac_dvd u
  have sep := hmn q qp qd
  let k := Nat.log q u
  have low : q^k ≤ u := Nat.pow_log_le_self q hu.ne'
  have high : u < q^(k+1) := Nat.lt_pow_succ_log_self qp.one_lt u
  have hk : 1 ≤ k := by
    by_contra! e
    have hx : k = 0 := by omega
    rw [hx,pow_one] at high
    exact high.not_ge (Nat.le_of_dvd hu qd)
  have cap : 315*p*q^k < 10^21 := by
    have c := hm.cap
    rw [he,← mul_assoc] at c
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 315
      (Nat.le_self_pow (show a ≠ 0 by omega) p)) low) c
  have all : ∀ r : ℕ, r.Prime → r ∣ u → q ≤ r := by
    intro r pr hd
    rw [eq]
    exact Nat.minFac_le_of_dvd pr.two_le hd
  have ratio : 105*(p-1)*(q-1)^k < 104*p*q^k := by
    have W := tailRatio k q u qp.two_le hu all high
    have t : 0 < (q-1)^k := pow_pos (by omega) _
    apply lt_of_mul_lt_mul_right _ hu.le
    calc
      _ = (q-1)^k*(105*(p-1)*u) := by ring
      _ < (q-1)^k*(104*p*full u) := Nat.mul_lt_mul_of_pos_left main t
      _ = 104*p*((q-1)^k*full u) := by ring
      _ ≤ 104*p*(q^k*u) := Nat.mul_le_mul_left _ W
      _ = _ := by ring
  refine ⟨p,q,a,b,v,fromBounds pp qp lo sep hk cap ratio,ha,hb,hv,?_,hvm⟩
  rw [he,hue,mul_assoc]

end Dense315


open Finset
namespace Dense315
structure Tiny (m : ℕ) : Prop extends Inputs m where
  small : excess m < 3600

structure Stage (m u s last v : ℕ) : Prop where
  base : Tiny m
  pos : 0 < v
  prod : m = u*v
  rough : ∀ p : ℕ, p.Prime → p ∣ v → last < p
  equation : 105*u*v + excess m/6 = 104*s*full v
  rem : excess m % 12 = 6

lemma tiny_eq {m : ℕ} (h : Tiny m) :
    105*m + excess m/6 = 104*full m ∧ excess m % 12 = 6 ∧ 0 < excess m := by
  have co : Nat.Coprime 315 m := by
    apply Nat.coprime_of_dvd
    intro k hk hd hm
    have mf := Nat.minFac_le_of_dvd hk.two_le hm
    have lo := h.least
    change k ∣ 3 * 3 * 5 * 7 at hd
    rcases hk.dvd_mul.mp hd with a|a
    · rcases hk.dvd_mul.mp a with b|b
      · have := Nat.le_of_dvd (by decide : 0 < 3*3) b
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) b
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 7) a
      omega
  have e : full (315*m) = full 315 * full m := co.sum_divisors_mul
  have w : full 315 = 624 := by decide +kernel
  rw [w] at e
  have e₁ : full (315*m) = part (315*m) + 315*m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have e₂ : 315*m < part (315*m) := h.abundant
  obtain ⟨t,ht⟩ := h.odd
  unfold excess
  omega

lemma tiny_start {m p q a b v : ℕ} (h : Tiny m) (hv : 0 < v) (eq : m = p^a*q^b*v)
    (hp : Pair p q) (hr : ∀ r : ℕ, r.Prime → r ∣ v → q < r) :
    Stage m (p^a*q^b) (full (p^a)*full (q^b)) q v := by
  have pco : p.Coprime v :=
    hp.pp.coprime_iff_not_dvd.mpr (fun d => (hr _ hp.pp d).not_ge hp.pq.le)
  have qco : q.Coprime v :=
    hp.qp.coprime_iff_not_dvd.mpr (fun d => (hr _ hp.qp d).false)
  have pq := (Nat.coprime_primes hp.pp hp.qp).mpr hp.pq.ne
  have h₁ : full (p^a*q^b) = full (p^a)*full (q^b) :=
    ((pq.pow_left a).pow_right b).sum_divisors_mul
  have h₂ : full m = full (p^a*q^b)*full v := by
    rw [eq]
    exact ((pco.pow_left a).mul_left (qco.pow_left b)).sum_divisors_mul
  obtain ⟨h₃,h₄,_⟩ := tiny_eq h
  refine ⟨h,hv,eq,hr,?_,h₄⟩
  rw [h₂,h₁] at h₃
  rw [mul_assoc 105,← eq,mul_assoc 104]
  exact h₃

lemma Stage.next {m u s l v r a w : ℕ} (h : Stage m u s l v) (hr : r.Prime) (hw : 0 < w)
    (eq : v = r^a*w) (hrw : ∀ p : ℕ, p.Prime → p ∣ w → r < p) :
    Stage m (u*r^a) (s*full (r^a)) r w := by
  have cp := hr.coprime_iff_not_dvd.mpr (show ¬ r ∣ w from fun d => (hrw _ hr d).false)
  have H : full v = full (r^a)*full w := by
    rw [eq]
    exact (cp.pow_left a).sum_divisors_mul
  refine ⟨h.base,hw,?_,hrw,?_,h.rem⟩
  · rw [h.prod,eq,mul_assoc]
  · have h' := h.equation
    rw [H,eq] at h'
    simpa only [mul_assoc] using h'

lemma Stage.cut {m u s l v L k : ℕ} (h : Stage m u s l v) (hv : 1 < v) (hn : ¬v.Prime)
    (hl : 2 ≤ L) (hc : 315*u*L^2 ≥ 10^21 ∨
      (315*u*L^(k+1) ≥ 10^21 ∧ 105*u*(L-1)^k ≥ 104*s*L^k)) : v.minFac < L := by
  by_contra! t
  have c := h.base.cap
  rw [h.prod,← mul_assoc] at c
  rcases hc with hx | ⟨hx,hy⟩
  · exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left t 2).trans
      (Nat.minFac_sq_le_self h.pos hn))))
  have vs : v < L^(k+1) := by
    by_contra! bad
    exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ bad))
  have b := tailRatio k L v hl h.pos (Nat.le_minFac.mp (Or.inr t)) vs
  have e : 105*u*v < 104*s*full v := by
    have a := h.equation
    have f := h.rem
    omega
  have pos : 0 < (L-1)^k := pow_pos (by omega) _
  apply (Nat.mul_lt_mul_of_pos_right e pos).not_ge
  calc
    _ = 104*s*((L-1)^k*full v) := by ring
    _ ≤ 104*s*(L^k*v) := Nat.mul_le_mul_left _ b
    _ = 104*s*L^k*v := by ring
    _ ≤ 105*u*(L-1)^k*v := Nat.mul_le_mul_right _ hy
    _ = _ := by ring

end Dense315


namespace Dense315

-- Propose a positive multiplier. Only its checked inequality is used below.
def witnessZ (B V t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | k+1,x,y,z,w =>
    if x*V+t*z < B then z else
      let r := y % x
      let j := w + y / x * z
      if r == 0 then 0 else
        witnessZ B V t k (x % r) r (z + x/r*j) j

def clear (u s t : ℕ) : Bool :=
  let A := 105*u
  let B := 104*s
  let V := (10^21-1)/(315*u)
  let z := witnessZ B V t 14 (A-B) B 1 0
  decide (0 < z ∧ (A*z % B)*V+t*z < B)

def terminal (u s w : ℕ) : Bool :=
  clear u s 600 || (List.range' 105 495).all (fun t =>
    decide (t%2=0 ∨ w.testBit (6*t) = true ∨ ¬ Nat.gcd (105*u) (104*s) ∣ t) || clear u s t)

def tinyPrime (A B w : ℕ) : Bool :=
  decide (600 ≤ B%(A-B)) || (List.range' 105 495).all (fun t =>
    decide (t%2=0 ∨ w.testBit (6*t) = true ∨ B%(A-B) ≠ t%(A-B)))

lemma Stage.tinyRange {m u s l v : ℕ} (h : Stage m u s l v) :
    excess m/6 ∈ List.range' 105 495 := by
  apply List.mem_range'.mpr
  have a := h.base.large
  have b := h.base.small
  have c := h.rem
  exact ⟨excess m/6-105,by omega,by omega⟩

lemma Stage.abundant_fail {m u s l v : ℕ} (h : Stage m u s l v)
    (hx : 105*u+600 ≤ 104*s) : False := by
  have eq : full v = part v + v := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have g := Nat.mul_le_mul hx (show v ≤ full v by omega)
  rw [add_mul] at g
  have e := h.equation
  have c := h.base.small
  have a := h.pos
  omega

lemma Stage.no_clear {m u s l v t : ℕ} (h : Stage m u s l v)
    (ht : excess m/6 ≤ t) (ok : clear u s t = true) : False := by
  let V := (10^21-1)/(315*u)
  let z := witnessZ (104*s) V t 14 (105*u-104*s) (104*s) 1 0
  have a : 0 < z ∧ (105*u*z % (104*s))*V + t*z < 104*s :=
    of_decide_eq_true ok
  have mpos := h.base.many
  have upos : 0 < u := by
    by_contra! e
    have he := h.prod
    have : u = 0 := by omega
    rw [this,zero_mul] at he
    omega
  have bound : v ≤ V := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 315*u)).mpr
    rw [mul_comm v, mul_assoc, ← h.prod]
    have := h.base.cap
    omega
  have d : (104*s) ∣ (105*u*z % (104*s))*v + excess m/6*z := by
    apply (((Nat.mod_modEq (105*u*z) (104*s)).mul_right v).add_right
      (excess m/6*z)).dvd_iff (dvd_refl _) |>.mpr
    rw [mul_right_comm (105*u) z v, ← add_mul, h.equation, mul_assoc (104*s)]
    exact dvd_mul_right _ _
  have e := h.rem
  have pos := Nat.mul_pos (by omega : 0 < excess m/6) a.1
  have low := Nat.le_of_dvd (Nat.add_pos_right _ pos) d
  exact a.2.not_ge (low.trans (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
    (Nat.mul_le_mul_right _ ht)))

lemma Stage.terminal_fail {m u s l v w : ℕ} (h : Stage m u s l v)
    (_defi : 104*s < 105*u) (miss : w.testBit (excess m) = false)
    (ok : terminal u s w = true) : False := by
  simp only [terminal, Bool.or_eq_true] at ok
  rcases ok with e|e
  · have := h.base.small
    exact h.no_clear (by omega) e
  have g := List.all_eq_true.mp e (excess m/6) h.tinyRange
  simp only [Bool.or_eq_true] at g
  rcases g with b|b
  · have r := h.rem
    rcases of_decide_eq_true b with f|f|f
    · omega
    · have eq : 6*(excess m/6) = excess m := by omega
      rw [eq,miss] at f
      contradiction
    · apply f
      have h' := Nat.gcd_dvd_left (105*u) (104*s)
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h' v)).mpr
      rw [h.equation]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  · exact h.no_clear le_rfl b

lemma Stage.not_prime {m u s l v w : ℕ} (h : Stage m u s l v)
    (defi : 104*s < 105*u) (miss : w.testBit (excess m) = false)
    (ok : tinyPrime (105*u) (104*s) w = true) : ¬ v.Prime := by
  intro pr
  have eq : 104*s % (105*u-104*s) = (excess m/6) % (105*u-104*s) := by
    have a := h.equation
    have b : full v = v+1 := pr.sum_divisors
    rw [b,mul_add,mul_one] at a
    have d : (105*u-104*s)*v + excess m/6 = 104*s := by
      have t := Nat.mul_le_mul_right v defi.le
      rw [Nat.sub_mul]
      omega
    conv_lhs => lhs; rw [← d]
    simp
  simp only [tinyPrime, Bool.or_eq_true] at ok
  rcases ok with e|e
  · have f := of_decide_eq_true e
    have b := Nat.mod_le (excess m/6) (105*u-104*s)
    have a := h.base.small
    omega
  have g := List.all_eq_true.mp e (excess m/6) h.tinyRange
  have r := h.rem
  rcases of_decide_eq_true g with f|f|f
  · omega
  · have a : 6*(excess m/6) = excess m := by omega
    rw [a,miss] at f
    contradiction
  · exact f eq

end Dense315


-- The ordered prime-power layers build on our H1 proof, PR 380726.
-- A gap of six is retained after each extension. A missing coin of size x
-- extends a two-sided interval once its width is at least x-1.
open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1
namespace Dense315.Layers
lemma eqn (a : ℕ) : full a = part a + a :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self
lemma co315 {m : ℕ} (hm : 107 ≤ m.minFac) : Nat.Coprime 315 m := by
  apply Nat.coprime_of_dvd
  intro k hk hkd hkm
  have h1 := Nat.minFac_le_of_dvd hk.two_le hkm
  have h2 : k ∣ 3 * 3 * 5 * 7 := hkd
  rcases hk.dvd_mul.mp h2 with h|h
  · rcases hk.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3*3) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) h
    omega

lemma s315 {m : ℕ} (hm : Nat.Coprime 315 m) : full (315*m) = 624*full m := by
  have h₀ : full 315 = 624 := by decide +kernel
  exact hm.sum_divisors_mul.trans (congrArg (· * full m) h₀)

lemma ample {u : ℕ} (hc : Nat.Coprime 315 u) : 309*u ≤ part (315*u) := by
  have := s315 hc
  rw [eqn, eqn] at this
  omega

def Gap (D : Finset ℕ) (b : ℕ) : Prop := ∀ S : Finset ℕ, ¬ D ⊆ S →
  ∃ x ∈ D, x ∉ S ∧ x ≤ total S + b

def Grows (A B : Finset ℕ) : Prop := A ⊆ B ∧
  ∀ S : Finset ℕ, A ⊆ S → ¬ B ⊆ S → ∃ x ∈ B, x ∉ S ∧ x + 7099 ≤ total S

structure Ready (S : Finset ℕ) : Prop where
  inc : (315 : ℕ).properDivisors ⊆ S
  dense : Dense S
  gap : Gap S 6

lemma monoSum {S T : Finset ℕ} (h : S ⊆ T) : total S ≤ total T := sum_le_sum_of_subset h

lemma gap315 : Gap (315 : ℕ).properDivisors 2 := by
  intro S h
  by_cases h1 : 1 ∈ S
  · have hu : 1 ≤ total S := by
      have a := monoSum (singleton_subset_iff.mpr h1)
      simpa [total] using a
    by_cases lo : total S = 1
    · refine ⟨3, Nat.mem_properDivisors.mpr (by decide), ?_, by omega⟩
      intro h3
      have a : 3 ≤ total S := by simpa [total] using monoSum (singleton_subset_iff.mpr h3)
      omega
    by_cases hi : total S ≤ 305
    · obtain ⟨T, ht, _, e⟩ := cover315 (S := (315 : ℕ).properDivisors) (Subset.refl _)
        (total S + 1) (by omega) (by omega)
      have n : ¬ T ⊆ S := by
        intro u
        have le := monoSum u
        change total T = _ at e
        omega
      obtain ⟨x, hx, nx⟩ := not_subset.mp n
      refine ⟨x, ht hx, nx, ?_⟩
      have le : x ≤ total T := by simpa [total] using monoSum (singleton_subset_iff.mpr hx)
      change total T = _ at e
      omega
    obtain ⟨x,hx,nx⟩ := not_subset.mp h
    have cap : ∀ x ∈ (315 : ℕ).properDivisors, x ≤ 105 := by decide +kernel
    exact ⟨x,hx,nx,(cap x hx).trans (by omega)⟩
  exact ⟨1,Nat.mem_properDivisors.mpr (by decide),h1,by omega⟩

lemma scaled {c : ℕ} {S T : Finset ℕ} (cp : 0 < c)
    (hs : ∀ d ∈ T, c*d ∈ S) (a : Finset ℕ) (ha : a ⊆ S)
    (dis : ∀ d ∈ T, c*d ∉ a) :
    total a + c * total T ≤ total S := by
  have union : a ∪ (T.image (c * ·)) ⊆ S := union_subset ha (by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact hs d hd)
  have adj : Disjoint a (T.image (c * ·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    exact dis d hd hx
  have h := monoSum union
  unfold total at *
  rw [sum_union adj, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left cp he)] at h
  rwa [mul_sum]

lemma Grows.apply {A B : Finset ℕ} (h : Grows A B) (r : Ready A) : Ready B := by
  classical
  refine ⟨Subset.trans r.inc h.1, ?_, ?_⟩
  · let U := B.powerset.filter (fun S => A ⊆ S ∧ Dense S)
    have hu : U.Nonempty :=
      ⟨A,mem_filter.mpr ⟨mem_powerset.mpr h.1,Subset.refl _,r.dense⟩⟩
    obtain ⟨S,hS,best⟩ := exists_max_image U card hu
    obtain ⟨ss,inc,ds⟩ := mem_filter.mp hS
    have sub := mem_powerset.mp ss
    by_cases all : B ⊆ S
    · exact (Subset.antisymm sub all) ▸ ds
    obtain ⟨x,hx,xn,bound⟩ := h.2 S inc all
    have out : x ∉ (315 : ℕ).properDivisors := fun hx => xn (inc (r.inc hx))
    have ex : insert x S ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,sub⟩),
        Subset.trans inc (subset_insert _ _),ds.insert xn out bound⟩
    have big := best _ ex
    rw [card_insert_of_notMem xn] at big
    omega
  intro S hn
  by_cases t : A ⊆ S
  · obtain ⟨x,hx,nx,l⟩ := h.2 _ t hn
    exact ⟨x,hx,nx,by omega⟩
  obtain ⟨x,hx,nx,l⟩ := r.gap _ t
  exact ⟨x,h.1 hx,nx,l⟩

lemma gapFull : Gap (315 : ℕ).divisors 6 := by
  intro S h
  by_cases proper : (315 : ℕ).properDivisors ⊆ S
  · have he : (315 : ℕ).divisors = insert 315 (315 : ℕ).properDivisors := by decide +kernel
    rw [he,insert_subset_iff] at h
    have ht : 309 ≤ total S := by
      have := monoSum proper
      rwa [show total (315 : ℕ).properDivisors = 309 from by decide +kernel] at this
    exact ⟨315,Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩,fun hs => h ⟨hs,proper⟩,by omega⟩
  obtain ⟨x,hx,nx,l⟩ := gap315 S proper
  exact ⟨x,Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hx).1,by decide⟩,nx,by omega⟩

lemma scaleGap {D S : Finset ℕ} {x g : ℕ} (x0 : 0 < x)
    (hg : Gap D g) (notall : ¬ ∀ d ∈ D, x*d ∈ S) :
    ∃ d ∈ D, x*d ∉ S ∧ x*d ≤ total S + g*x := by
  let T := D.filter (fun d => x*d ∈ S)
  have missing : ¬ D ⊆ T := fun all => notall (fun _ hd => (mem_filter.mp (all hd)).2)
  obtain ⟨d,hd,dm,le⟩ := hg _ missing
  have b := scaled (T:=T) x0 (S:=S) (fun _ he => (mem_filter.mp he).2)
    ∅ (empty_subset _) (by simp)
  have ob := Nat.mul_le_mul_left x le
  rw [mul_add,mul_comm x g] at ob
  exact ⟨d,hd,fun he => dm (mem_filter.mpr ⟨hd,he⟩),by omega⟩

lemma shiftHit {S T : Finset ℕ} (inc : (315 : ℕ).properDivisors ⊆ T)
    (h : Hit S (total T + 1)) : ∃ d ∈ S, d ∉ T ∧ d ≤ total T+1 := by
  obtain ⟨s,hs,r,he,hr,-⟩ := h
  have no : ¬ s ⊆ T := by
    intro all
    have sub : s ∪ (315 : ℕ).properDivisors ⊆ T := union_subset all inc
    have dis : Disjoint s (315 : ℕ).properDivisors :=
      disjoint_left.mpr fun _ hd => (mem_sdiff.mp (hs hd)).2
    have a := monoSum sub
    have rewrite : total (s ∪ (315 : ℕ).properDivisors) = total s + 309 := by
      unfold total
      rw [sum_union dis,show (∑ d ∈ (315 : ℕ).properDivisors,d) = 309 from by decide +kernel]
    omega
  obtain ⟨d,hd,m⟩ := not_subset.mp no
  have le : d ≤ total s := by simpa [total] using monoSum (singleton_subset_iff.mpr hd)
  exact ⟨d,(mem_sdiff.mp (hs hd)).1,m,by omega⟩
end Dense315.Layers

open Finset
namespace Dense315.Layers

variable {p q : ℕ}

lemma cop (x : ℕ) (xp : x.Prime) (xl : 307 ≤ x) : x.Coprime 315 := by
  apply xp.coprime_iff_not_dvd.mpr
  intro h
  rcases xp.dvd_mul.mp (show x ∣ 45*7 from h) with t|t
  · have := Nat.le_of_dvd (by decide : 0 < 45) t
    omega
  have := Nat.le_of_dvd (by decide : 0 < 7) t
  omega

lemma seedDef (h : Pair p q) : total (seed p q) = 624*(1+p+q) := by
  let D := (315 : ℕ).divisors
  have p0 := h.pp.pos
  have q0 := h.qp.pos
  have pco := cop p h.pp h.lo
  have qco := cop q h.qp (h.lo.trans h.pq.le)
  have pp : Disjoint D (D.image (p * ·)) := by
    apply disjoint_left.mpr
    intro x hx hix
    obtain ⟨d,-,rfl⟩ := mem_image.mp hix
    exact h.pp.coprime_iff_not_dvd.mp pco ((dvd_mul_right p d).trans (Nat.mem_divisors.mp hx).1)
  have qq : Disjoint (D ∪ D.image (p * ·)) (D.image (q * ·)) := by
    apply disjoint_left.mpr
    intro x hx hix
    obtain ⟨d,-,rfl⟩ := mem_image.mp hix
    apply h.qp.coprime_iff_not_dvd.mp qco
    rcases mem_union.mp hx with hd|hd
    · exact (dvd_mul_right q d).trans (Nat.mem_divisors.mp hd).1
    obtain ⟨a,ha,eq⟩ := mem_image.mp hd
    have dv : q ∣ p*a := ⟨d,eq⟩
    have ca := (Nat.coprime_primes h.qp h.pp).mpr h.pq.ne'
    exact (ca.dvd_of_dvd_mul_left dv).trans (Nat.mem_divisors.mp ha).1
  have tot : (∑ d ∈ D, d) = 624 := by decide +kernel
  unfold total seed
  rw [sum_union qq,sum_union pp,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left p0 e),
    sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left q0 e),← mul_sum,← mul_sum,tot]
  ring

lemma seedGap (h : Pair p q) (ds : Dense (seed p q)) : Ready (seed p q) := by
  let D := (315 : ℕ).divisors
  have init : (315 : ℕ).properDivisors ⊆ D := by decide +kernel
  have pre : D ⊆ seed p q := fun _ hd => mem_union.mpr (.inl (mem_union.mpr (.inl hd)))
  refine ⟨Subset.trans init pre,ds,?_⟩
  intro S no
  by_contra bad
  have put (x : ℕ) (hx : x ∈ seed p q) (b : x ≤ total S + 6) : x ∈ S :=
    Classical.byContradiction fun xno => bad ⟨x,hx,xno,b⟩
  have st : D ⊆ S := by
    by_contra miss
    obtain ⟨x,hx,xn,le⟩ := gapFull S miss
    exact xn (put x (pre hx) le)
  have base : total D = 624 := by decide +kernel
  have pL := h.lo
  have qL := h.pq
  have pU := h.pmax
  have qU := h.qmax
  have c (x : ℕ) (xp : x.Prime) (xl : 307 ≤ x) (m : ℕ) : x*m ∉ D := by
    intro hx
    exact xp.coprime_iff_not_dvd.mp (cop x xp xl)
      ((dvd_mul_right _ _).trans (Nat.mem_divisors.mp hx).1)
  have act (T : Finset ℕ) (x : ℕ) (ts : T ⊆ S) (out : x ∉ T)
      (xs : x ∈ seed p q) (xl : x ≤ total T + 6) :
      insert x T ⊆ S ∧ total (insert x T) = x+total T :=
    ⟨insert_subset_iff.mpr ⟨put x xs (by have := monoSum ts;omega),ts⟩,sum_insert out⟩
  have addp (m : ℕ) (hm : m ∈ D) : p*m ∈ seed p q :=
    mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨m,hm,rfl⟩))))
  have addq (m : ℕ) (hm : m ∈ D) : q*m ∈ seed p q :=
    mem_union.mpr (.inr (mem_image.mpr ⟨m,hm,rfl⟩))
  have cp := c p h.pp pL
  have cq := c q h.qp (by omega)
  obtain ⟨s1,e1⟩ := act D (p*1) st (cp 1) (addp 1 (by decide)) (by omega)
  obtain ⟨s2,e2⟩ := act _ (q*1) s1 (by simp only [mem_insert, not_or];exact ⟨by omega,cq 1⟩)
      (addq 1 (by decide)) (by omega)
  obtain ⟨s3,e3⟩ := act _ (p*3) s2 (by simp only [mem_insert, not_or];exact ⟨by omega,by omega,cp 3⟩)
      (addp 3 (by decide)) (by omega)
  obtain ⟨s4,e4⟩ := act _ (q*3) s3 (by simp only [mem_insert, not_or];exact ⟨by omega,by omega,by omega,cq 3⟩)
      (addq 3 (by decide)) (by omega)
  have dif : p*5 ≠ q*3 := by
    intro e
    have d : p ∣ q*3 := ⟨5,e.symm⟩
    have c' := (Nat.coprime_primes h.pp h.qp).mpr qL.ne
    have := Nat.le_of_dvd (by decide : 0 < 3) (c'.dvd_of_dvd_mul_left d)
    omega
  obtain ⟨s5,e5⟩ := act _ (p*5) s4 (by simp only [mem_insert, not_or];exact ⟨by omega,by omega,by omega,by omega,cp 5⟩)
      (addp 5 (by decide)) (by omega)
  have sz := monoSum s5
  by_cases hi : total S+1+3550 ≤ total (seed p q)
  · obtain ⟨x,hx,nx,xl⟩ := shiftHit (Subset.trans init st)
      (ds (total S + 1) (by omega) hi)
    exact nx (put x hx (by omega))
  rw [seedDef h] at hi
  apply no
  intro x hx
  apply put x hx
  rcases mem_union.mp hx with hy|hy
  · rcases mem_union.mp hy with a|a
    · have := Nat.le_of_dvd (by decide : 0 < 315) (Nat.mem_divisors.mp a).1
      omega
    obtain ⟨d,hd,rfl⟩ := mem_image.mp a
    have := Nat.mul_le_mul_left p (Nat.le_of_dvd (by decide : 0 < 315) (Nat.mem_divisors.mp hd).1)
    omega
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
  have := Nat.mul_le_mul_left q (Nat.le_of_dvd (by decide : 0 < 315) (Nat.mem_divisors.mp hd).1)
  omega
end Dense315.Layers

open Finset
namespace Dense315.Layers

lemma pairBase {p q : ℕ} (h : Pair p q) (cert : SeedCertificate) :
    Ready (315*(p*q)).properDivisors := by
  obtain ⟨bound,ds⟩ := cert p q h
  have pc := h.pp
  have qc := h.qp
  have pp := pc.pos
  have qp := qc.pos
  have co := cop p pc h.lo
  have cq := cop q qc (h.lo.trans h.pq.le)
  have np : ¬ p ∣ 315 := pc.coprime_iff_not_dvd.mp co
  have nq : ¬ q ∣ 315 := qc.coprime_iff_not_dvd.mp cq
  have pg (r : ℕ) (dr : r ∣ p*q) (lt : r < p*q)
      (d : ℕ) (hd : d ∈ (315 : ℕ).divisors) : r*d ∈ (315*(p*q)).properDivisors := by
    obtain ⟨dv,-⟩ := Nat.mem_divisors.mp hd
    have le := Nat.le_of_dvd (by decide : 0 < 315) dv
    rw [mul_comm r d]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dv dr, by nlinarith⟩
  have sub : seed p q ⊆ (315*(p*q)).properDivisors := by
    intro x hx
    rcases mem_union.mp hx with h'|h'
    · rcases mem_union.mp h' with a|a
      · have b : 1 < p*q := by nlinarith [pc.one_lt,qc.one_lt]
        simpa using pg 1 (one_dvd _) b x a
      obtain ⟨d,hd,rfl⟩ := mem_image.mp a
      exact pg p (dvd_mul_right _ _) (by nlinarith [qc.one_lt]) d hd
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h'
    exact pg q (dvd_mul_left _ _) (by nlinarith [pc.one_lt]) d hd
  apply Grows.apply (A := seed p q) _ (seedGap h ds)
  refine ⟨sub,?_⟩
  intro S inc no
  let T := (315 : ℕ).properDivisors.filter (fun d => (p*q)*d ∈ S)
  have notall : ¬ (315 : ℕ).properDivisors ⊆ T := by
    intro all
    apply no
    intro x hx
    obtain ⟨dx,xlt⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨d,r,dv,dr,rfl⟩ := Nat.dvd_mul.mp dx
    have d315 := Nat.mem_divisors.mpr ⟨dv,show (315 : ℕ) ≠ 0 by decide⟩
    obtain ⟨i,j,di,dj,rfl⟩ := Nat.dvd_mul.mp dr
    rcases (Nat.dvd_prime pc).mp di with rfl|rfl <;>
      rcases (Nat.dvd_prime qc).mp dj with rfl|rfl
    · apply inc
      simpa using (show d ∈ seed p q from mem_union.mpr (.inl (mem_union.mpr (.inl d315))))
    · rw [one_mul,mul_comm]
      exact inc (mem_union.mpr (.inr (mem_image.mpr ⟨d,d315,rfl⟩)))
    · rw [mul_one,mul_comm]
      exact inc (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨d,d315,rfl⟩)))))
    rw [mul_comm]
    exact (mem_filter.mp (all (Nat.mem_properDivisors.mpr
      ⟨dv,Nat.lt_of_mul_lt_mul_right xlt⟩))).2
  have dis (d : ℕ) (_ : d ∈ T) : p*q*d ∉ seed p q := by
    intro hx
    rcases mem_union.mp hx with hv|hv
    · rcases mem_union.mp hv with a|a
      · exact np ((dvd_mul_of_dvd_left (dvd_mul_right p q) d).trans (Nat.mem_divisors.mp a).1)
      obtain ⟨z,hz,e⟩ := mem_image.mp a
      rw [mul_assoc] at e
      exact nq ((show q ∣ z from ⟨d,Nat.eq_of_mul_eq_mul_left pp e⟩).trans (Nat.mem_divisors.mp hz).1)
    obtain ⟨z,hz,e⟩ := mem_image.mp hv
    rw [mul_comm p q,mul_assoc] at e
    exact np ((show p ∣ z from ⟨d,Nat.eq_of_mul_eq_mul_left qp e⟩).trans (Nat.mem_divisors.mp hz).1)
  have le := scaled (by positivity : 0 < p*q) (S:=S) (T:=T)
    (fun _ ht => (mem_filter.mp ht).2) _ inc dis
  obtain ⟨d,hd,dm,dl⟩ := gap315 T notall
  have kl := Nat.mul_le_mul_left (p*q) dl
  rw [mul_add,mul_two] at kl
  rw [seedDef h] at le
  rw [mul_assoc 2 p] at bound
  refine ⟨p*q*d,?_,fun mem => dm (mem_filter.mpr ⟨hd,mem⟩),by omega⟩
  obtain ⟨hd',lt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm _ d]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hd' _,
    Nat.mul_lt_mul_of_pos_right lt (by positivity)⟩
end Dense315.Layers

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1
namespace Dense315.Layers
def Extends (b A c : ℕ) : Prop :=
  ∀ T : Finset ℕ, ¬ b.properDivisors ⊆ T →
    ∃ d ∈ b.properDivisors, d ∉ T ∧
      (c*d + 7099 ≤ part A + c * total T ∨
      (A + 7099 ≤ part A + c * total T ∧ c*d + 7099 ≤ part A + A + c * total T))

lemma layer {b q k : ℕ} (hb : 1 < b) (hq : q.Prime) (hc : q.Coprime b)
    (bl : b ≤ 2 * part b) (lower : 7099 ≤ part (b*q^k))
    (h : Extends b (b*q^k) (q^(k+1))) (g : Ready (b*q^k).properDivisors) :
    Ready (b*q^(k+1)).properDivisors := by
  apply Grows.apply (A := (b*q^k).properDivisors) _ g
  let A := b*q^k
  let c := q^(k+1)
  have q0 := hq.pos
  have A0 : 0 < A := by unfold A; positivity
  have c0 : 0 < c := by unfold c; positivity
  have mul : b*q^(k+1) = A*q := by rw [pow_succ, ← mul_assoc]
  have old : A ∈ (b*q^(k+1)).properDivisors :=
    Nat.mem_properDivisors.mpr (mul.symm ▸
      ⟨dvd_mul_right _ _, by nlinarith [hq.one_lt]⟩ : A ∣ b*q^(k+1) ∧ A < b*q^(k+1))
  refine ⟨nested (Nat.mem_properDivisors.mp old).1 (by positivity), ?_⟩
  intro S hs hn
  change A.properDivisors ⊆ S at hs
  have new (d : ℕ) (hd : d ∈ b.properDivisors) : c*d ∈ (b*q^(k+1)).properDivisors := by
    obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm b]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ h1, Nat.mul_lt_mul_of_pos_left h2 c0⟩
  have notdvd (d : ℕ) : ¬ c*d ∣ A := by
    intro h
    have t : q^k*q ∣ q^k*b := by
      rw [← pow_succ,mul_comm _ b]
      exact (dvd_mul_right c d).trans h
    exact hq.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mul_dvd_mul_left (by positivity) t)
  let T := b.properDivisors.filter (fun d => c*d ∈ S)
  have sel (d : ℕ) (hd : d ∈ T) : c*d ∈ S := (mem_filter.mp hd).2
  have dis (d : ℕ) (_ : d ∈ T) : c*d ∉ A.properDivisors :=
    fun hd => notdvd d (Nat.mem_properDivisors.mp hd).1
  have basic : part A + c*total T ≤ total S := scaled c0 sel _ hs dis
  by_cases aa : A ∉ S ∧ A+7099 ≤ total S
  · exact ⟨A,old,aa⟩
  change 7099 ≤ part A at lower
  have missing : ¬ b.properDivisors ⊆ T := by
    intro cover
    have A_in : A ∈ S := by
      by_contra no
      have h : part b ≤ total T := monoSum cover
      have b2 : b ≤ 2 * total T := by omega
      have m2 : A ≤ c*total T := by
        have u := Nat.mul_le_mul_left (q^k) b2
        have w := Nat.mul_le_mul_right (q^k * total T) hq.two_le
        unfold c A
        rw [pow_succ',mul_comm b]
        nlinarith
      exact aa ⟨no,by omega⟩
    apply hn
    intro x hx
    obtain ⟨⟨z,e⟩,lt⟩ := Nat.mem_properDivisors.mp hx
    by_cases dv : q ∣ z
    · obtain ⟨w,rfl⟩ := dv
      rw [mul,mul_comm q w,← mul_assoc] at e
      have ez := Nat.eq_of_mul_eq_mul_right hq.pos e
      have xd : x ∣ A := ⟨w,ez⟩
      rcases (Nat.le_of_dvd A0 xd).eq_or_lt with eq|le
      · rwa [eq]
      exact hs (Nat.mem_properDivisors.mpr ⟨xd,le⟩)
    have hz : z ∣ b := (hq.coprime_iff_not_dvd.mpr dv).symm.pow_right (k+1)
      |>.dvd_of_dvd_mul_right (show z ∣ b*q^(k+1) from ⟨x,e.trans (mul_comm x z)⟩)
    obtain ⟨d,ed⟩ := hz
    have zp : 0 < z := Nat.pos_of_dvd_of_pos (show z ∣ b from ⟨d,ed⟩) (by omega)
    have xd : x = c*d := by
      apply Nat.eq_of_mul_eq_mul_right zp
      rw [← e,ed]
      unfold c
      ring
    rw [xd] at lt ⊢
    rw [mul_comm b] at lt
    exact sel d (cover (Nat.mem_properDivisors.mpr
      ⟨⟨z,ed.trans (mul_comm z d)⟩,Nat.lt_of_mul_lt_mul_left lt⟩))
  obtain ⟨d,hd,dm,le⟩ := h _ missing
  refine ⟨c*d,new d hd,fun hx => dm (mem_filter.mpr ⟨hd,hx⟩),?_⟩
  rcases le with l|⟨f,l⟩
  · exact l.trans basic
  have x : A ∈ S := Classical.byContradiction fun n => aa ⟨n,f.trans basic⟩
  have add : insert A A.properDivisors ⊆ S := insert_subset_iff.mpr ⟨x,hs⟩
  have disc (d : ℕ) (h : d ∈ T) : c*d ∉ insert A A.properDivisors := by
    intro h'
    rcases mem_insert.mp h' with he|he
    · exact notdvd d (dvd_of_eq he)
    exact dis d h he
  have h := scaled c0 sel _ add disc
  have miss : A ∉ A.properDivisors := fun ha => (Nat.mem_properDivisors.mp ha).2.false
  have eq : total (insert A A.properDivisors) = A+part A := sum_insert miss
  rw [eq] at h
  exact l.trans (by rw [add_comm (part A) A];exact h)
end Dense315.Layers

open Finset
namespace Dense315.Layers

lemma firstGap {p j : ℕ} (pp : p.Prime) :
    Gap (315*p^j).divisors (6*p^j) := by
  intro T miss
  have p0 := pp.pos
  obtain ⟨d,hd,dn⟩ := not_subset.mp miss
  obtain ⟨a,b,ad,bd,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
  obtain ⟨e,ej,rfl⟩ := (Nat.dvd_prime_pow pp).mp bd
  have missing : ¬ ∀ x ∈ (315 : ℕ).divisors, p^e*x ∈ T := by
    intro all
    apply dn
    rw [mul_comm]
    exact all a (Nat.mem_divisors.mpr ⟨ad,by decide⟩)
  obtain ⟨x,hx,xn,xl⟩ := scaleGap (by positivity : 0 < p^e) gapFull missing
  have le := Nat.pow_le_pow_right p0 ej
  refine ⟨p^e*x,Nat.mem_divisors.mpr ⟨?_,by positivity⟩,xn,by omega⟩
  rw [mul_comm]
  exact Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1 (pow_dvd_pow p ej)

lemma lowerLayer {p j : ℕ} (pp : p.Prime) :
    (315*p^j).divisors ⊆ (315*p^(j+1)).properDivisors := by
  intro d hd
  have p0 := pp.pos
  have pos : 0 < 315*p^j := by positivity
  have dv := (Nat.mem_divisors.mp hd).1
  rw [pow_succ,← mul_assoc]
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,
    (Nat.le_of_dvd pos dv).trans_lt (by nlinarith [pp.one_lt])⟩

lemma lastGap {p j : ℕ} (pp : p.Prime) (cp : p.Coprime 315)
    (T : Finset ℕ) (mis : ¬ (315*p^(j+1)).properDivisors ⊆ T)
    (inc : (315*p^j).divisors ⊆ T) :
    ∃ d ∈ (315*p^(j+1)).properDivisors, d ∉ T ∧
      d + 624*p^j ≤ total T + 2*p^(j+1) := by
  have p0 := pp.pos
  let R := (315 : ℕ).properDivisors.filter (fun d => p^(j+1)*d ∈ T)
  have no : ¬ (315 : ℕ).properDivisors ⊆ R := by
    intro ok
    apply mis
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨a,b,ad,bd,rfl⟩ := Nat.dvd_mul.mp dv
    obtain ⟨e,ej,rfl⟩ := (Nat.dvd_prime_pow pp).mp bd
    rcases ej.eq_or_lt with eq|le
    · rw [eq] at lt ⊢
      rw [mul_comm]
      exact (mem_filter.mp (ok (Nat.mem_properDivisors.mpr
        ⟨ad,Nat.lt_of_mul_lt_mul_right lt⟩))).2
    exact inc (Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul ad (pow_dvd_pow p (by omega)),by positivity⟩)
  have dis (d : ℕ) (_ : d ∈ R) : p^(j+1)*d ∉ (315*p^j).divisors := by
    intro hx
    have f := (dvd_mul_right (p^(j+1)) d).trans (Nat.mem_divisors.mp hx).1
    rw [pow_succ,mul_comm 315] at f
    exact pp.coprime_iff_not_dvd.mp cp (Nat.dvd_of_mul_dvd_mul_left (by positivity) f)
  have sz := scaled (T:=R) (by positivity : 0 < p^(j+1))
    (fun _ hx => (mem_filter.mp hx).2) _ inc dis
  have sig := s315 (cp.pow_left j).symm
  change full (315*p^j) + _ ≤ _ at sz
  rw [sig,eqn] at sz
  obtain ⟨d,hd,dm,dl⟩ := gap315 R no
  have t := Nat.mul_le_mul_left (p^(j+1)) dl
  rw [mul_add,mul_two] at t
  refine ⟨p^(j+1)*d,?_,fun h => dm (mem_filter.mpr ⟨hd,h⟩),by omega⟩
  obtain ⟨ad,lt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm _ d]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right ad _,
    Nat.mul_lt_mul_of_pos_right lt (by positivity : 0 < p^(j+1))⟩

lemma expand {p q j k : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pc : p.Coprime 315) (qc : q.Coprime 315)
    (pl : 307 ≤ p) (pu : p ≤ 787) (ql : 307 ≤ q) (qu : q ≤ 787)
    (cap : 2*p*q + 7100 ≤ 624*(1+p+q)) :
    Extends (315*p^(j+1)) (315*p^(j+1)*q^k) (q^(k+1)) := by
  intro T miss
  let A := 315*p^(j+1)*q^k
  let u := p^j*q^k
  let c := q^(k+1)
  have p0 := pp.pos
  have q0 := qp.pos
  have u0 : 0 < u := by unfold u;positivity
  have u1 : 1 ≤ u := u0
  have c0 : 0 < c := by unfold c;positivity
  have a : A = 315*(p*u) := by unfold A u; rw [pow_succ'];ring
  have copm : Nat.Coprime 315 (p*u) :=
    pc.symm.mul_right ((pc.pow_left j).symm.mul_right (qc.pow_left k).symm)
  have excessCap : 309*p*u ≤ part A := by rw [a,mul_assoc];exact ample copm
  have scale : c*p^j = q*u := by unfold c u; rw [pow_succ']; ring
  by_cases cover : (315*p^j).divisors ⊆ T
  · obtain ⟨d,hd,dm,dl⟩ := lastGap pp pc T miss cover
    have lower : 624*p^j ≤ total T := by
      have sub : full (315*p^j) ≤ total T := monoSum cover
      rw [s315 (pc.pow_left j).symm,eqn] at sub
      omega
    have uL : u ∈ (p*u).properDivisors := Nat.mem_properDivisors.mpr
      ⟨dvd_mul_left _ _,by nlinarith⟩
    have uh : u ≤ part (p*u) := by
      simpa [total,part] using monoSum (singleton_subset_iff.mpr uL)
    have big : 624*((1+p)*u) ≤ part A + A := by
      rw [← eqn,a,s315 copm,eqn,add_mul,one_mul]
      omega
    have low : 624*q*u ≤ c*total T := by
      rw [mul_assoc,← scale]
      exact le_trans (le_of_eq (by ring : 624*(c*p^j)=c*(624*p^j))) (Nat.mul_le_mul_left _ lower)
    have fit : A + 7099 ≤ part A + c * total T := by
      rw [a] at excessCap ⊢
      have l : 6*p + 7099 ≤ 624*q := by omega
      have eq := Nat.mul_le_mul_right u l
      linarith only [eq,low,excessCap,u1]
    refine ⟨d,hd,dm,.inr ⟨fit,?_⟩⟩
    have sum : c*d+624*q*u ≤ c*total T + (2*p*q)*u := by
      have same : 2*p*q*u = c*(2*p^(j+1)) := by unfold c u; rw [pow_succ',pow_succ']; ring
      rw [same,mul_assoc 624,← scale]
      linarith only [Nat.mul_le_mul_left c dl]
    change c*d+7099 ≤ part A+A+c*total T
    linarith only [sum,big,Nat.mul_le_mul_right u cap,u1]
  obtain ⟨d,hd,dm,dl⟩ := firstGap pp T cover
  refine ⟨d,lowerLayer pp hd,dm,.inl ?_⟩
  have step : c*d ≤ c*total T+6*q*u := by
    rw [mul_assoc 6,← scale]
    linarith only [Nat.mul_le_mul_left c dl]
  have lt : 6*q + 7099 ≤ 309*p := by omega
  change c*d+7099 ≤ part A+c*total T
  linarith only [step,Nat.mul_le_mul_right u lt,u1,excessCap]

lemma timesPower {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p ≠ q) (pl : 307 ≤ p) (pu : p ≤ 787) (ql : 307 ≤ q) (qu : q ≤ 787)
    (cap : 2*p*q + 7100 ≤ 624*(1+p+q)) (j k : ℕ)
    (start : Ready (315*p^(j+1)*q).properDivisors) :
    Ready (315*p^(j+1)*q^(k+1)).properDivisors := by
  have pc := cop p pp pl
  have qc := cop q qp ql
  have cpo := (pc.pow_left (j+1)).symm
  have small := ample cpo
  have p0 := pp.pos
  have q0 := qp.pos
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have gu : 307 ≤ p^(j+1) := pl.trans (by simpa using Nat.pow_le_pow_right p0 (by omega : 1 ≤ j+1))
    refine layer (by omega) qp (qc.mul_right (((Nat.coprime_primes pp qp).mpr ne).symm.pow_right _))
      (by omega) ?_ (expand pp qp pc qc pl pu ql qu cap) ih
    rw [mul_assoc 315]
    have h := ample (cpo.mul_right (qc.pow_left (k+1)).symm)
    have hi := Nat.le_mul_of_pos_right (p^(j+1)) (by positivity : 0 < q^(k+1))
    omega

lemma pairPowers {p q a b : ℕ} (h : Pair p q) (a1 : 1 ≤ a) (b1 : 1 ≤ b)
    (cert : SeedCertificate) :
    Ready (315*(p^a*q^b)).properDivisors := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have pl := h.lo
  have ql := h.lo.trans h.pq.le
  have pu := h.pq.le.trans h.qmax
  have qu := h.qmax
  have cap := (cert p q h).1
  have base : Ready (315*q^(0+1)*p).properDivisors := by
    rw [pow_one,mul_assoc,mul_comm q]
    exact pairBase h cert
  have flip : 2*q*p + 7100 ≤ 624*(1+q+p) := by
    rw [mul_right_comm,add_right_comm]
    exact cap
  have one := timesPower h.qp h.pp h.pq.ne' ql qu pl pu flip 0 a base
  rw [pow_one,mul_right_comm] at one
  rw [← mul_assoc]
  exact timesPower h.pp h.qp h.pq.ne pl pu ql qu cap a b one
end Dense315.Layers

open Finset OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1
namespace Dense315.Layers

lemma largeStep {u r : ℕ} (rp : r.Prime) (hl : 90000 ≤ u)
    (hb : r ≤ 103*u) (hu : Nat.Coprime 315 u)
    (hr : Nat.Coprime 315 r) (hg : Gap (315*u).properDivisors 6) (k : ℕ) :
    Extends (315*u) (315*u*r^k) (r^(k+1)) := by
  let A := 315*u*r^k
  let c := r^(k+1)
  let w := u*r^k
  have r0 := rp.pos
  have wL : 90000 ≤ w := hl.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have ca : c ≤ 103*w := by
    unfold c w
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have eq : A = 315*w := by unfold A w;ring
  have am : 309*w ≤ part A := by rw [eq];exact ample (hu.mul_right (hr.pow_right k))
  intro T miss
  by_cases one : 1 ∈ T
  · have le : 1 ≤ total T := by simpa [total] using monoSum (singleton_subset_iff.mpr one)
    have amount := Nat.mul_le_mul_left c le
    obtain ⟨d,hd,dm,dl⟩ := hg T miss
    refine ⟨d,hd,dm,?_⟩
    change c*d+7099 ≤ part A+c*total T ∨
      (A+7099 ≤ part A+c*total T ∧ c*d+7099 ≤ part A+A+c*total T)
    have t := Nat.mul_le_mul_left c dl
    rw [mul_add] at t
    omega
  refine ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩,one,.inl ?_⟩
  change c*1+7099 ≤ part A+c*total T
  omega

lemma largePower {u r : ℕ} (rp : r.Prime) (hl : 90000 ≤ u)
    (hb : r ≤ 103*u) (hu : Nat.Coprime 315 u)
    (hr : r.Coprime (315*u)) (hg : Ready (315*u).properDivisors) (k : ℕ) :
    Ready (315*(u*r^k)).properDivisors := by
  rw [← mul_assoc]
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have hc : Nat.Coprime 315 r := hr.symm.of_dvd_left (dvd_mul_right _ _)
    have am := ample hu
    refine layer (by omega) rp hr (by omega) ?_ (largeStep rp hl hb hu hc hg.gap k) ih
    rw [mul_assoc 315]
    have := ample (hu.mul_right (hc.pow_right k))
    have r0 := rp.pos
    have le := Nat.le_mul_of_pos_right u (by positivity : 0 < r^k)
    omega

lemma lastFactor {m u v : ℕ} (h : Inputs m) (eq : m=u*v) (hl : 90000 ≤ u)
    (one : 1 < v) (big : 103*u < v.minFac) : v.Prime := by
  have pp := Nat.minFac_prime (show v ≠ 1 by omega)
  obtain ⟨w,ew⟩ := Nat.minFac_dvd v
  by_cases h1 : w = 1
  · have e : v = v.minFac := by simpa [h1] using ew
    exact e.symm ▸ pp
  have wp := Nat.pos_of_mul_pos_left (show 0 < v.minFac*w by omega)
  have mn := Nat.minFac_prime h1
  have dv := (Nat.minFac_dvd w).trans (show w ∣ v from ew.symm ▸ dvd_mul_left _ _)
  have le := (Nat.minFac_le_of_dvd mn.two_le dv).trans (Nat.le_of_dvd wp (Nat.minFac_dvd w))
  have lb : 9270000 ≤ v.minFac := by omega
  have huge : 10^21 ≤ 315*m := by
    rw [eq,ew]
    exact le_trans (by decide : 10^21 ≤ 315*(90000*(9270000*9270000)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (Nat.mul_le_mul lb (lb.trans le))))
  exact False.elim ((not_le_of_gt h.cap) huge)

lemma finalHit {m u v : ℕ} (h : Inputs m) (eq : m=u*v)
    (hl : 90000 ≤ u) (one : 1 < v) (big : 103*u < v.minFac)
    (lo : 3600 ≤ excess m) (hg : Ready (315*u).properDivisors)
    (cu : Nat.Coprime 315 u) (cv : v.Coprime (315*u)) :
    Hit (315*m).properDivisors (excess m) := by
  have pp := lastFactor h eq hl one big
  have same : 315*m = 315*u*v := by rw [eq,mul_assoc]
  have dv : 315*u ∣ 315*m := ⟨v,same⟩
  have pr : 315*u ∈ (315*m).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dv,by rw [same];nlinarith⟩
  have df : part (315*u) < 315*u := h.primitive _ pr
  have sg := s315 cu
  have se := eqn (315*u)
  have d : full (315*u)+6 ≤ 630*u := by omega
  have pv : full v = v+1 := pp.sum_divisors
  have vf : full (315*m) = full (315*u)*(v+1) := by
    rw [same,← pv]
    exact cv.symm.sum_divisors_mul
  have le := Nat.le_of_dvd (by omega : 0 < v) (Nat.minFac_dvd v)
  have fullB : full (315*m) ≤ 630*m + 12*u := by
    rw [vf,eq]
    linarith only [Nat.mul_le_mul_right (v+1) d,le,big]
  have hi : excess m + 3550 ≤ part (315*u) := by
    rw [eqn] at fullB
    have am := ample cu
    unfold excess
    omega
  have m1 := h.many
  exact (hg.dense _ (by omega) hi).mono (nested dv (by omega))
end Dense315.Layers

open Finset
namespace Dense315.Layers

lemma remaining {m : ℕ} (h : Inputs m) (lo : 3600 ≤ excess m)
    (v u : ℕ) (v0 : 0 < v) (hu : 90000 ≤ u) (eq : m = u*v)
    (hg : Ready (315*u).properDivisors)
    (coprime : (315*u).Coprime v) :
    Hit (315*m).properDivisors (excess m) := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases one : v = 1
    · rw [one,mul_one] at eq
      rw [← eq] at hg
      have a : 315*m < part (315*m) := h.abundant
      have ml : 90000 ≤ m := by omega
      have hi : excess m+3550 ≤ part (315*m) := by
        unfold excess
        omega
      exact hg.dense _ (by omega) hi
    obtain ⟨r,k,w,rf,rp,k1,w0,ew,nw,-⟩ := extractBlock (show 1 < v by omega)
    have rm : r ∣ v := rf.symm ▸ (Nat.minFac_dvd v)
    have cm : Nat.Coprime 315 m := co315 (by have := h.least;omega)
    have cu := cm.of_dvd_right (show u ∣ m from ⟨v,eq⟩)
    by_cases high : 103*u < r
    · exact finalHit h eq hu (by omega) (by omega) lo hg cu coprime.symm
    have rc := (coprime.of_dvd_right rm).symm
    have pk : 1 < r^k :=
      lt_of_lt_of_le rp.one_lt (by simpa using Nat.pow_le_pow_right rp.pos k1)
    have wv : w < v := by rw [ew];nlinarith
    have ul := hu.trans (Nat.le_mul_of_pos_right u (show 0 < r^k by omega))
    have cw := coprime.of_dvd_right (show w ∣ v from ⟨r^k,ew.trans (mul_comm _ w)⟩)
    refine ih w wv (u*r^k) w0 ul ?_ (largePower rp hu (by omega) cu rc hg k) ?_
    · rw [eq,ew,mul_assoc]
    rw [← mul_assoc]
    exact cw.mul_left ((rp.coprime_iff_not_dvd.mpr nw).pow_left k)

lemma finish : Finish := by
  intro ext cert small m h
  by_cases short : excess m < 3600
  · exact small m h short
  obtain ⟨p,q,a,b,v,pair,a1,b1,v0,eq,more⟩ := ext m h
  have p0 := pair.pp.pos
  have q0 := pair.qp.pos
  have pl := pair.lo.trans (show p ≤ p^a by simpa using Nat.pow_le_pow_right p0 a1)
  have ql := (pair.lo.trans pair.pq.le).trans
    (show q ≤ q^b by simpa using Nat.pow_le_pow_right q0 b1)
  have large : 90000 ≤ p^a*q^b :=
    le_trans (by decide : 90000 ≤ 307*307) (Nat.mul_le_mul pl ql)
  apply remaining h (by omega) v _ v0 large eq (pairPowers pair a1 b1 cert)
  have pv : p.Coprime v := pair.pp.coprime_iff_not_dvd.mpr
    (fun d => (not_lt_of_ge pair.pq.le) (more p pair.pp d))
  have qv : q.Coprime v := pair.qp.coprime_iff_not_dvd.mpr
    (fun d => (lt_irrefl q) (more q pair.qp d))
  have dv : v ∣ m := ⟨p^a*q^b,eq.trans (mul_comm _ _)⟩
  have cv := (co315 (show 107 ≤ m.minFac by have := h.least;omega)).of_dvd_right dv
  exact cv.mul_left ((pv.pow_left a).mul_left (qv.pow_left b))
end Dense315.Layers

open Finset
namespace Dense315
def firstMask : ℕ := ((2 ^ 310 - 1) ^^^ 2 ^ 2) ^^^ 2 ^ 307
def mask : List ℕ → ℕ
  | [] => firstMask
  | d :: l => let w := mask l; w ||| (w <<< d)
def trunc (w : ℕ) : ℕ := w &&& (2 ^ 3600 - 1)
def smallMask : List ℕ → ℕ
  | [] => firstMask
  | d :: l => let w := smallMask l; trunc (w ||| (w <<< d))

lemma above105 {v : ℕ} (hv : 105 < v) : v ∉ (315 : ℕ).properDivisors := by
  have h315 : (315 : ℕ).properDivisors = {1,3,5,7,9,15,21,35,45,63,105} := by decide +kernel
  rw [h315]
  simp only [mem_insert, mem_singleton]
  omega

private lemma from_first {t : ℕ} (h : firstMask.testBit t = true) :
    t ≤ 309 ∧ t ≠ 2 ∧ t ≠ 307 := by
  unfold firstMask at h
  by_cases a : t = 2
  · subst t; revert h; decide +kernel
  by_cases b : t = 307
  · subst t; revert h; decide +kernel
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
      Nat.testBit_two_pow, decide_eq_false (Ne.symm a), decide_eq_false (Ne.symm b)] at h
  simp only [Bool.xor_false, decide_eq_true_eq] at h
  omega

private lemma mask_subset {l : List ℕ} {E : ℕ} (hd : l.Nodup) (h : (mask l).testBit E = true) :
    ∃ s ⊆ l.toFinset, ∃ r : ℕ, total s + r = E ∧ r ≤ 309 ∧ r ≠ 2 ∧ r ≠ 307 := by
  induction l generalizing E with
  | nil =>
    exact ⟨∅, empty_subset _, E, by simp [total], from_first h⟩
  | cons d l ih =>
    rw [List.nodup_cons] at hd
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨he,h⟩
    · obtain ⟨s,hs,x,hx⟩ := ih hd.2 h
      exact ⟨s,hs.trans (subset_insert _ _),x,hx⟩
    · obtain ⟨s,hs,x,eq,hx⟩ := ih hd.2 h
      have ne : d ∉ s := fun hds => hd.1 (List.mem_toFinset.mp (hs hds))
      refine ⟨insert d s, insert_subset_insert d hs, x, ?_, hx⟩
      rw [total, sum_insert ne]
      unfold total at eq
      omega

theorem mask_hit {S : Finset ℕ} {l : List ℕ} {E : ℕ}
    (hd : l.Nodup) (hs : ∀ x ∈ l, x ∈ S ∧ 105 < x)
    (h : (mask l).testBit E = true) : Hit S E := by
  obtain ⟨s,hsub,r,hr⟩ := mask_subset hd h
  refine ⟨s,?_,r,hr⟩
  intro x hx
  have hx' := hs x (List.mem_toFinset.mp (hsub hx))
  exact mem_sdiff.mpr ⟨hx'.1,above105 hx'.2⟩

theorem smallMask_implies_mask {l : List ℕ} {E : ℕ}
    (h : (smallMask l).testBit E = true) : (mask l).testBit E = true := by
  induction l generalizing E with
  | nil => exact h
  | cons d l ih =>
    simp only [smallMask, trunc, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true]
    rcases h.1 with h | ⟨h₁,h₂⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨h₁,ih h₂⟩

theorem mask_small_hit {S : Finset ℕ} {l : List ℕ} {E : ℕ}
    (hd : l.Nodup) (hs : ∀ x ∈ l, x ∈ S ∧ 105 < x)
    (h : (smallMask l).testBit E = true) : Hit S E :=
  mask_hit hd hs (smallMask_implies_mask h)
end Dense315


open Finset
namespace Dense315

def seedP : List ℕ := [307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617]
def seedAll : List ℕ := [307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787]
def canPair (p q : ℕ) : Bool :=
  decide (p < q) && [1,2,3,4,5,6].any (fun k : ℕ =>
    decide (315*p*q^k < 10^21 ∧ 105*(p-1)*(q-1)^k < 104*p*q^k))
def seedQ (p : ℕ) : List ℕ := seedAll.filter (canPair p)

private def seedListed (a : ℕ) : Bool :=
  decide (a % 2 = 0 ∨ a % 3 = 0 ∨ a % 5 = 0 ∨ a % 7 = 0 ∨ a % 11 = 0 ∨
    a % 13 = 0 ∨ a % 17 = 0 ∨ a % 19 = 0 ∨ a % 23 = 0 ∨
    (a ∈ seedAll ∧ (a ≤ 617 → a ∈ seedP)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem seedListed_check :
    (List.range' 307 481).all seedListed = true := by decide +kernel

private lemma seedPrime {a : ℕ} (hp : a.Prime) (lo : 307 ≤ a) (hi : a ≤ 787) :
    a ∈ seedAll ∧ (a ≤ 617 → a ∈ seedP) := by
  have h := List.all_eq_true.mp seedListed_check a (by exact List.mem_range'.mpr ⟨a-307,by omega,by omega⟩)
  unfold seedListed at h
  rw [decide_eq_true_eq] at h
  have nd : ∀ d : ℕ, 1 < d → d < a → a % d ≠ 0 := by
    intro d hd he hm
    exact (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm)).elim
      (by omega) (by omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · exact (nd 2 (by decide) (by omega) h).elim
  · exact (nd 3 (by decide) (by omega) h).elim
  · exact (nd 5 (by decide) (by omega) h).elim
  · exact (nd 7 (by decide) (by omega) h).elim
  · exact (nd 11 (by decide) (by omega) h).elim
  · exact (nd 13 (by decide) (by omega) h).elim
  · exact (nd 17 (by decide) (by omega) h).elim
  · exact (nd 19 (by decide) (by omega) h).elim
  · exact (nd 23 (by decide) (by omega) h).elim
  · exact h

theorem pair_mem {p q : ℕ} (h : Pair p q) : p ∈ seedP ∧ q ∈ seedQ p := by
  have lt := h.pq
  have lo := h.lo
  have top := h.qmax
  refine ⟨(seedPrime h.pp lo (by omega)).2 h.pmax, List.mem_filter.mpr
    ⟨(seedPrime h.qp (by omega) top).1, ?_⟩⟩
  obtain ⟨k,hk,kk,b,t⟩ := h.ratio
  unfold canPair
  rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨lt,k,?_,decide_eq_true ⟨b,t⟩⟩
  simp only [List.mem_cons, List.not_mem_nil]
  omega

end Dense315


open Finset
namespace Dense315
set_option maxRecDepth 12000 in
def smallPrimes : List ℕ := [307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093]

private def seedDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

private def smallKeep (a : ℕ) : Bool := seedDivisors.all (fun d => decide (a % d ≠ 0))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem verify_small_primes :
    (List.range' 307 3789).filter smallKeep = smallPrimes := by decide +kernel

theorem small_prime_mem {r : ℕ} (hr : r.Prime) (lo : 307 ≤ r) (hi : r ≤ 4095) :
    r ∈ smallPrimes := by
  rw [← verify_small_primes, List.mem_filter]
  refine ⟨List.mem_range'.mpr ⟨r-307,by omega,by omega⟩, List.all_eq_true.mpr ?_⟩
  intro d hd
  have hb : seedDivisors.all (fun d => decide (1 < d ∧ d < 307)) = true := by decide +kernel
  have hb' := of_decide_eq_true (List.all_eq_true.mp hb d hd)
  refine decide_eq_true ?_
  intro he
  exact (hr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero he)).elim (by omega) (by omega)
end Dense315


namespace Dense315

def coinsTiny (p : ℕ) : List ℕ := [p,3*p,5*p,7*p,9*p]

private theorem tinyEntry {p d : ℕ} (h : d ∈ coinsTiny p) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 9 ∧ b ∣ 315 ∧ d = b*p := by
  simp only [coinsTiny,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,by decide,by decide,by decide, by simp⟩
  · exact ⟨3,by decide,by decide,by decide,rfl⟩
  · exact ⟨5,by decide,by decide,by decide,rfl⟩
  · exact ⟨7,by decide,by decide,by decide,rfl⟩
  · exact ⟨9,by decide,by decide,by decide,rfl⟩

private theorem tinyNodup {l : List ℕ} (hl : l.Nodup)
    (hd : ∀ p ∈ l, p.Prime ∧ 307 ≤ p) : (l.flatMap coinsTiny ++ [315]).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨np,nl⟩ := List.nodup_cons.mp hl
    obtain ⟨pp,lo⟩ := hd p List.mem_cons_self
    have hd' : ∀ q ∈ l, q.Prime ∧ 307 ≤ q := fun q h => hd q (List.mem_cons_of_mem _ h)
    have hn : (coinsTiny p).Nodup := by
      simp [coinsTiny] <;> omega
    rw [List.flatMap_cons,List.append_assoc]
    refine hn.append (ih nl hd') (List.disjoint_left.mpr ?_)
    intro d hp hq
    obtain ⟨a,al,au,_,rfl⟩ := tinyEntry hp
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,bl,bu,_,he⟩ := tinyEntry h
      have hpq : p ∣ b*q := he ▸ dvd_mul_left p a
      rcases pp.dvd_mul.mp hpq with hab | hpq
      · exact Nat.not_dvd_of_pos_of_lt bl (by omega) hab
      · have hqp := (hd' q hq).1.dvd_iff_eq pp.ne_one |>.mp hpq
        exact np (hqp ▸ hq)
    · have e := List.mem_singleton.mp h
      have hp315 : p ∣ 315 := e ▸ dvd_mul_left p a
      rcases pp.dvd_mul.mp (show p ∣ 3*105 from hp315) with h | h
      · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
      · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

theorem missTiny {m E : ℕ} (hm : Inputs m) (hn : ¬ Hit (315*m).properDivisors E)
    (l : List ℕ) (hl : l.Nodup) (hd : ∀ p ∈ l, p.Prime ∧ 307 ≤ p ∧ p ∣ m) :
    (smallMask (l.flatMap coinsTiny ++ [315])).testBit E = false := by
  refine Bool.eq_false_iff.mpr (fun hit => hn (mask_small_hit
    (tinyNodup hl (fun p h => ⟨(hd p h).1,(hd p h).2.1⟩)) ?_ hit))
  intro x hx
  rw [Nat.mem_properDivisors]
  have big := hm.many
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,lo,dvd⟩ := hd p hp
    obtain ⟨b,bl,bu,dc,rfl⟩ := tinyEntry h
    have pm := Nat.le_of_dvd (by omega) dvd
    refine ⟨⟨Nat.mul_dvd_mul dc dvd,?_⟩,?_⟩
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show b < 315 by omega) (by omega))
        (Nat.mul_le_mul_left _ pm)
    · exact lt_of_lt_of_le (show 105 < p by omega) (Nat.le_mul_of_pos_left _ bl)
  · have := List.mem_singleton.mp h
    subst x
    exact ⟨⟨dvd_mul_right _ _,by omega⟩,by decide⟩
end Dense315


namespace Dense315

def tinySeed (p q : ℕ) : List ℕ := [p,3*p,5*p,7*p,q,3*q,5*q,7*q,315]
def windowMask (w : ℕ) : ℕ := (2 ^ w - 1) <<< 3550
def seedOk (p q : ℕ) : Bool :=
    let x := windowMask (624 + 16*(p+q) + 1 - 7100)
    decide (2*p*q + 7100 ≤ 624*(1+p+q)) && ((mask (tinySeed p q) &&& x) == x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem seedPairs_ok : seedP.all (fun p => (seedQ p).all (seedOk p)) = true := by decide +kernel

end Dense315


open Finset
namespace Dense315

def laterCoins (p q : ℕ) : List ℕ :=
  [315*q,315*p,105*q,105*p,63*q,63*p,45*q,45*p,35*q,35*p,21*q,21*p,15*q,15*p,9*q,9*p]
def allCoins (p q : ℕ) : List ℕ := laterCoins p q ++ tinySeed p q

def baseCoins (l : List ℕ) : Finset ℕ := (315 : ℕ).properDivisors ∪ l.toFinset

private lemma coin_total {l : List ℕ} (hd : l.Nodup) (hb : ∀ x ∈ l, 105 < x) :
    total (baseCoins l) = 309 + l.sum := by
  have dis : Disjoint (315 : ℕ).properDivisors l.toFinset := by
    exact disjoint_left.mpr fun x hx h => above105 (hb x (List.mem_toFinset.mp h)) hx
  have hsum : total (315 : ℕ).properDivisors = 309 := by decide +kernel
  unfold total at hsum
  rw [total, baseCoins, sum_union dis, hsum, List.sum_toFinset (fun x => x) hd]
  simp

private lemma window_is_set {n a t : ℕ} (l : a ≤ t) (u : t - a < n) :
    (((2 ^ n - 1 : ℕ) <<< a).testBit t) = true := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true]
  exact ⟨decide_eq_true l,decide_eq_true u⟩

private lemma goodMask {p q t : ℕ} (h : seedOk p q = true) (lo : 3550 ≤ t)
    (hi : t + 3550 ≤ 624 + 16*(p+q)) : (mask (tinySeed p q)).testBit t = true := by
  simp only [seedOk,Bool.and_eq_true,beq_iff_eq] at h
  have e := h.2
  have bits := congrArg (fun z : ℕ => z.testBit t) e
  have bit : (windowMask (624 + 16*(p+q) + 1 - 7100)).testBit t = true := by
    exact window_is_set (n := 624 + 16*(p+q) + 1 - 7100) lo (by omega)
  rw [Nat.testBit_and, bit, Bool.and_true] at bits
  exact bits

private lemma dense_seed_start {p q : ℕ} (h : seedOk p q = true)
    (hd : (tinySeed p q).Nodup) (hb : ∀ x ∈ tinySeed p q, 105 < x) :
    Dense (baseCoins (tinySeed p q)) := by
  intro t lo hi
  rw [coin_total hd hb] at hi
  have len : 309 + (tinySeed p q).sum = 624 + 16*(p+q) := by
    simp only [tinySeed, List.sum_cons, List.sum_nil]
    omega
  rw [len] at hi
  exact mask_hit hd (fun x hx =>
    ⟨mem_union.mpr (Or.inr (List.mem_toFinset.mpr hx)), hb x hx⟩) (goodMask h lo hi)

private def Fits (s : ℕ) : List ℕ → Prop
  | [] => True
  | d :: l => Fits s l ∧ d + 7099 ≤ s + l.sum

private lemma extend_coins {l a : List ℕ} (h : Dense (baseCoins a))
    (hd : (l ++ a).Nodup) (hb : ∀ x ∈ l ++ a, 105 < x)
    (hf : Fits (309 + a.sum) l) : Dense (baseCoins (l ++ a)) := by
  induction l with
  | nil => simpa using h
  | cons d l ih =>
    rw [List.cons_append,List.nodup_cons] at hd
    rw [List.cons_append] at hb
    rw [Fits] at hf
    have out := above105 (hb d List.mem_cons_self)
    have tail : ∀ x ∈ l ++ a, 105 < x := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have ne : d ∉ baseCoins (l ++ a) := by
      simp only [baseCoins,mem_union,List.mem_toFinset]
      exact fun hn => hn.elim out hd.1
    have e : baseCoins (d :: l ++ a) = insert d (baseCoins (l ++ a)) := by
      rw [List.cons_append,baseCoins,baseCoins,List.toFinset_cons,union_insert]
    rw [e]
    apply (ih hd.2 tail hf.1).insert ne out
    rw [coin_total hd.2 tail,List.sum_append]
    omega

set_option maxHeartbeats 1200000 in
private lemma later_fits {p q : ℕ} (lo : 307 ≤ p) (lt : p < q) (top : q ≤ 787) :
    Fits (309 + (tinySeed p q).sum) (laterCoins p q) := by
  simp only [tinySeed, laterCoins, Fits, List.sum_cons, List.sum_nil]
  repeat' first | apply And.intro | exact True.intro | omega

private lemma high_coins {p q : ℕ} (lo : 307 ≤ p) (lt : p < q) :
    ∀ d ∈ allCoins p q, 105 < d := by
  simp only [allCoins,laterCoins,tinySeed,List.forall_mem_append,List.forall_mem_cons]
  repeat' first | apply And.intro | trivial | omega

set_option maxHeartbeats 2000000 in
private lemma seed_eq (p q : ℕ) : seed p q = baseCoins (allCoins p q) := by
  have f : (315 : ℕ).divisors = {1,3,5,7,9,15,21,35,45,63,105,315} := by decide +kernel
  have g : (315 : ℕ).properDivisors = {1,3,5,7,9,15,21,35,45,63,105} := by decide +kernel
  simp only [seed,baseCoins,allCoins,laterCoins,tinySeed,f,g,List.toFinset_append,
    List.toFinset_cons,List.toFinset_nil,image_insert,image_singleton,
    Nat.mul_comm p,Nat.mul_comm q]
  simp only [← singleton_union, union_empty]
  ac_rfl

private lemma seed_index {p : ℕ} (lo : 307 ≤ p) (pp : p.Prime) :
    ¬ p ∣ 315 := by
  intro h
  rcases pp.dvd_mul.mp (show p ∣ 3 * 105 from h) with h|h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma seed_count {p q : ℕ} (h : Pair p q) : (seed p q).card = 36 := by
  let D := (315 : ℕ).divisors
  have card : D.card = 12 := by decide +kernel
  have pp := h.pp
  have qp := h.qp
  have lt := h.pq
  have lo := h.lo
  have dn : ∀ r : ℕ, 307 ≤ r → r.Prime → Disjoint D (D.image (r*·)) := by
    intro r hr rp
    refine disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact seed_index hr rp (dvd_trans (dvd_mul_right _ _) (Nat.dvd_of_mem_divisors hx))
  have dpq : Disjoint (D.image (p*·)) (D.image (q*·)) := by
    refine disjoint_left.mpr ?_
    intro x hx hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,e⟩ := mem_image.mp hq
    rcases pp.dvd_mul.mp (show p ∣ q*b by rw [e]; exact dvd_mul_right p a) with dv|dv
    · exact ne_of_gt lt ((qp.dvd_iff_eq pp.ne_one).mp dv)
    · exact seed_index lo pp (dvd_trans dv (Nat.dvd_of_mem_divisors hb))
  have dp : (D.image (p*·)).card = 12 := by
    rw [card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left pp.pos e),card]
  have dq : (D.image (q*·)).card = 12 := by
    rw [card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left qp.pos e),card]
  change (D ∪ D.image (p*·) ∪ D.image (q*·)).card = _
  have hq := dn q (by omega) qp
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hq,dpq⟩),
      card_union_of_disjoint (dn p lo pp),card,dp,dq]

private lemma uniq_on_size (l : List ℕ) :
    l.toFinset.card ≤ l.length ∧ (l.length ≤ l.toFinset.card → l.Nodup) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.toFinset_cons, List.length_cons, List.nodup_cons]
    by_cases hx : x ∈ l
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr hx)]
      exact ⟨by omega, fun h => False.elim (by omega)⟩
    · rw [card_insert_of_notMem (fun h => hx (List.mem_toFinset.mp h))]
      exact ⟨by omega, fun h => ⟨hx, ih.2 (by omega)⟩⟩

private lemma nodup_all {p q : ℕ} (h : Pair p q) :
    (allCoins p q).Nodup := by
  have c := seed_count h
  rw [seed_eq,baseCoins] at c
  have hb := Finset.card_union_le (315 : ℕ).properDivisors (allCoins p q).toFinset
  have cd : (315 : ℕ).properDivisors.card = 11 := by decide +kernel
  have len : (allCoins p q).length = 25 := rfl
  apply (uniq_on_size _).2
  omega

theorem seedCertificate : SeedCertificate := by
  intro p q hp
  obtain ⟨h₁,h₂⟩ := pair_mem hp
  have ok := List.all_eq_true.mp (List.all_eq_true.mp seedPairs_ok p h₁) q h₂
  have hd := nodup_all hp
  have hb := high_coins hp.lo hp.pq
  have init := dense_seed_start ok (List.nodup_append.mp hd).2.1
    (fun d h => hb d (List.mem_append.mpr (Or.inr h)))
  refine ⟨?_, ?_⟩
  · simp only [seedOk,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1
  · rw [seed_eq]
    exact extend_coins init hd hb (later_fits hp.lo hp.pq hp.qmax)
end Dense315

namespace Dense315

def smallTarget : ℕ := ((2 ^ (12*248) - 1) / (2^12 - 1)) <<< 630
def allSmall (w : ℕ) : Bool := (w &&& smallTarget) == smallTarget
def tinyPush (r t : ℕ) : ℕ := trunc (t ||| (t <<< r))
def addPrime (p w : ℕ) : ℕ :=
  tinyPush p (tinyPush (3*p) (tinyPush (5*p) (tinyPush (7*p) (tinyPush (9*p) w))))

def tinyPowers (u p : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (if 10^21 ≤ 315*u*p^2 then [1] else [1,2,3,4,5,6,7]).all (fun a =>
    let z := p^a
    decide (10^21 ≤ 315*u*z) || f z ((z*p-1)/(p-1)))

def propose (u s last k : ℕ) : ℕ :=
  let A := 105*u
  let D := A-104*s
  max (last+1) ((k*A+D-1)/D)

def chooseCut (u s last : ℕ) : ℕ × ℕ :=
  if 10^21 ≤ 315*u*(last+1)^2 then (last+1, 1)
  else
    let k := ([2,3,4,5,6].find? (fun k => decide (10^21 ≤ 315*u*(propose u s last k)^(k+1)))).getD 6
    (propose u s last k,k)

def tinyBound (u s L k : ℕ) : Bool :=
  decide (2 ≤ L ∧ L ≤ 4096 ∧ (315*u*L^2 ≥ 10^21 ∨
    (315*u*L^(k+1) ≥ 10^21 ∧ 105*u*(L-1)^k ≥ 104*s*L^k)))

def tinyWalk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,u,s,_,w =>
    if 105*u ≤ 104*s then decide (105*u+600 ≤ 104*s) else terminal u s w
  | n+1,u,s,l,w =>
    if 105*u ≤ 104*s then decide (105*u+600 ≤ 104*s)
    else
      let bound := chooseCut u s l
      let L := bound.1
      tinyPrime (105*u) (104*s) w && tinyBound u s L bound.2 &&
        (decide (L ≤ l+1) || smallPrimes.all fun r =>
          decide (r ≤ l ∨ L ≤ r) ||
          let w' := addPrime r w
          allSmall w' || tinyPowers u r (fun z f => tinyWalk n (u*z) (s*f) r w'))

def tinyPair (p q : ℕ) : Bool :=
  let w := addPrime q (addPrime p (smallMask [315]))
  allSmall w || tinyPowers q p (fun x a =>
    tinyPowers x q (fun y b => tinyWalk 2 (x*y) (a*b) q w))

def tinyRow (p : ℕ) : Bool := (seedQ p).all (tinyPair p)
end Dense315

open Finset
namespace Dense315

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem target_bits : (List.range' 105 495).all (fun t =>
    decide (t%2=0) || smallTarget.testBit (6*t)) = true := by decide +kernel

private lemma miss_allSmall {m w : ℕ} (h : Tiny m) (rem : excess m % 12 = 6)
    (miss : w.testBit (excess m) = false) : allSmall w = false := by
  have a := h.large
  have b := h.small
  have h0 : excess m/6 ∈ List.range' 105 495 := List.mem_range'.mpr
    ⟨excess m/6-105, by omega, by omega⟩
  have h1 := List.all_eq_true.mp target_bits _ h0
  rw [Bool.or_eq_true,decide_eq_true_eq,show 6*(excess m/6) = excess m by omega] at h1
  have h2 := h1.resolve_left (by omega)
  apply Bool.eq_false_iff.mpr
  intro he
  have eq := beq_iff_eq.mp he
  have hi := congrArg (fun w : ℕ => w.testBit (excess m)) eq
  simp only [Nat.testBit_and,miss,h2] at hi
  contradiction

private lemma tinyPowers_ok {u p a : ℕ} {f : ℕ → ℕ → Bool}
    (ok : tinyPowers u p f = true) (hu : 0 < u) (hp : p.Prime)
    (pl : 307 ≤ p) (ha : 1 ≤ a) (bound : 315*u*p^a < 10^21) :
    f (p^a) (full (p^a)) = true := by
  have ub : a < 8 := by
    by_contra! hh
    have h : 315*307^8 ≤ 315*u*p^a :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hu)
        ((Nat.pow_le_pow_left pl 8).trans (Nat.pow_le_pow_right hp.pos hh))
    omega
  have g : ((p^a*p-1)/(p-1)) = full (p^a) := by
    apply Nat.div_eq_of_eq_mul_right (by omega)
    have hg : (p-1) * full (p^a) + 1 = p * p^a := by
      unfold full total
      rw [Nat.sum_divisors_prime_pow hp, mul_comm, mul_comm p, ← pow_succ]
      have h := geom_sum_mul_add (p-1) (a+1)
      rw [Nat.sub_add_cancel hp.one_le] at h
      exact h
    rw [mul_comm (p^a)]
    omega
  unfold tinyPowers at ok
  have listed : a ∈ (if 10^21 ≤ 315*u*p^2 then [1] else [1,2,3,4,5,6,7]) := by
    split
    · have h2 : a < 2 := by
        by_contra! hh
        have h := Nat.mul_le_mul_left (315*u) (Nat.pow_le_pow_right hp.pos hh)
        omega
      simp [show a = 1 by omega]
    · simp only [List.mem_cons,List.not_mem_nil]; omega
  have hv := List.all_eq_true.mp ok a listed
  exact (show f (p^a) ((p^a*p-1)/(p-1)) = true from
    (Bool.or_eq_true_iff.mp hv).resolve_left (fun h => bound.not_ge (of_decide_eq_true h))) |>
    fun r => g ▸ r

private def carried (xs : List ℕ) : ℕ :=
  smallMask (xs.flatMap coinsTiny ++ [315])

private lemma carried_next (r : ℕ) (xs : List ℕ) :
    carried (r::xs) = addPrime r (carried xs) := by
  simp only [carried,List.flatMap_cons,coinsTiny,List.cons_append,List.nil_append,
    smallMask,tinyPush,addPrime]

private structure CutList (m l : ℕ) (xs : List ℕ) : Prop where
  low : 307 ≤ l
  uniq : xs.Nodup
  valid : ∀ p ∈ xs, p.Prime ∧ 307 ≤ p ∧ p ∣ m ∧ p ≤ l

private lemma CutList.push {m l : ℕ} {xs : List ℕ} (c : CutList m l xs)
    {r : ℕ} (pr : r.Prime) (dv : r ∣ m) (lt : l < r) : CutList m r (r::xs) := by
  have lo := c.low
  refine ⟨by omega,List.nodup_cons.mpr ⟨?_,c.uniq⟩,?_⟩
  · intro hr
    exact lt.not_ge (c.valid r hr).2.2.2
  · intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p; exact ⟨pr,by omega,dv,le_rfl⟩
    · obtain ⟨pa,pb,pc,pd⟩ := c.valid p h
      exact ⟨pa,pb,pc,pd.trans lt.le⟩

private lemma CutList.miss {m l : ℕ} {xs : List ℕ} (c : CutList m l xs)
    (h : Tiny m) (miss : ¬Hit (315*m).properDivisors (excess m)) :
    (carried xs).testBit (excess m) = false := by
  refine missTiny h.toInputs miss xs c.uniq ?_
  intro p hp
  obtain ⟨a,b,d,_⟩ := c.valid p hp
  exact ⟨a,b,d⟩

private lemma Stage.tail_many {m u s l v} (h : Stage m u s l v)
    (de : 104*s < 105*u) : 1 < v := by
  have pos := h.pos
  by_contra! he
  have e := h.equation
  have o : full 1 = 1 := by simp [full,total]
  rw [show v = 1 by omega,o,mul_one,mul_one] at e
  omega

private lemma tinyWalk_sound (n : ℕ) {m : ℕ}
    (miss : ¬Hit (315*m).properDivisors (excess m))
    {u s l v} (h : Stage m u s l v)
    {xs : List ℕ} (c : CutList m l xs)
    (ok : tinyWalk n u s l (carried xs) = true) : False := by
  induction n generalizing u s l v xs with
  | zero =>
    rw [tinyWalk] at ok
    split at ok
    · exact h.abundant_fail (of_decide_eq_true ok)
    · exact h.terminal_fail (by omega) (c.miss h.base miss) ok
  | succ n ih =>
    rw [tinyWalk] at ok
    split at ok
    · exact h.abundant_fail (of_decide_eq_true ok)
    have de : 104*s < 105*u := by omega
    have hv := h.tail_many de
    let L := (chooseCut u s l).1
    let k := (chooseCut u s l).2
    obtain ⟨tim,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pr,cut⟩ := Bool.and_eq_true_iff.mp tim
    have hn := h.not_prime de (c.miss h.base miss) pr
    have hc : 2 ≤ L ∧ L ≤ 4096 ∧ (315*u*L^2 ≥ 10^21 ∨
      (315*u*L^(k+1) ≥ 10^21 ∧ 105*u*(L-1)^k ≥ 104*s*L^k)) := of_decide_eq_true cut
    have bound := h.cut hv hn hc.1 hc.2.2
    obtain ⟨r,a,w,er,rp,ha,hw,ew,_,rw'⟩ := extractBlock hv
    have dv : r ∣ v := er.symm ▸ Nat.minFac_dvd v
    have ll : l < r := h.rough r rp dv
    have rl : 307 ≤ r := c.low.trans ll.le
    have ru : r < L := er.symm ▸ bound
    have rr : r ∈ smallPrimes := small_prime_mem rp rl (by omega)
    have dd : r ∣ m := h.prod.symm ▸ dvd_mul_of_dvd_right dv u
    have nw := c.push rp dd ll
    have miss' := nw.miss h.base miss
    rw [carried_next] at miss'
    have fail := miss_allSmall h.base h.rem miss'
    have lst := (Bool.or_eq_true_iff.mp rest).resolve_left (fun bad =>
      (show ¬L ≤ l+1 by omega) (of_decide_eq_true bad))
    have opt := List.all_eq_true.mp lst r rr
    have go := (Bool.or_eq_true_iff.mp opt).resolve_left (fun bad =>
      (show ¬(r ≤ l ∨ L ≤ r) by omega) (of_decide_eq_true bad))
    have oks := (Bool.or_eq_true_iff.mp go).resolve_left (fun bad => Bool.false_ne_true (fail.symm.trans bad))
    have next := h.next rp hw ew rw'
    have cap : 315*u*r^a < 10^21 := by
      have z := h.base.cap
      rw [next.prod, ← mul_assoc, ← mul_assoc] at z
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) z
    have hu : 0 < u := by
      have he := h.prod
      have hm := h.base.many
      exact Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
    have done := tinyPowers_ok oks hu rp rl ha cap
    apply ih next nw
    rw [carried_next]
    exact done

theorem small_from_rows (ext : Extract)
    (rows : seedP.all tinyRow = true) : SmallCertificate := by
  intro m hu hsmall
  have h : Tiny m := ⟨hu,hsmall⟩
  obtain ⟨p,q,a,b,v,hpair,ha,hb,hv,hm,hvpr⟩ := ext m hu
  have stage := tiny_start h hv hm hpair hvpr
  obtain ⟨hp,hq⟩ := pair_mem hpair
  have ok : tinyPair p q = true :=
    List.all_eq_true.mp (List.all_eq_true.mp rows p hp) q hq
  have lowp := hpair.lo
  have pq := hpair.pq
  have lowq : 307 ≤ q := by omega
  have pa : p ∣ m := hm.symm ▸
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) (q^b)) v
  have qb : q ∣ m := hm.symm ▸
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : b ≠ 0)) (p^a)) v
  have c : CutList m q [q,p] := by
    refine ⟨lowq,by simp [pq.ne'],?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨hpair.qp,lowq,qb,le_rfl⟩
    · exact ⟨hpair.pp,lowp,pa,pq.le⟩
  by_contra miss
  have msk := c.miss h miss
  rw [carried_next,carried_next] at msk
  have fail := miss_allSmall h stage.rem msk
  unfold tinyPair at ok
  have pk := (Bool.or_eq_true_iff.mp ok).resolve_left (fun bad => Bool.false_ne_true (fail.symm.trans bad))
  have qbound : 315*p^a*q^b < 10^21 := by
    have z := h.cap
    rw [hm, ← mul_assoc, ← mul_assoc] at z
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hv) z
  have pbound : 315*q*p^a < 10^21 := by
    rw [mul_right_comm]
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : b ≠ 0) q)) qbound
  have qk := tinyPowers_ok pk hpair.qp.pos hpair.pp lowp ha pbound
  have tree := tinyPowers_ok qk (pow_pos hpair.pp.pos a) hpair.qp lowq hb qbound
  apply tinyWalk_sound 2 miss stage c
  rw [carried_next,carried_next]
  exact tree

end Dense315

namespace Dense315

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_307 : tinyRow 307 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_311 : tinyRow 311 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_313 : tinyRow 313 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_317 : tinyRow 317 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_331 : tinyRow 331 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_337 : tinyRow 337 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_347 : tinyRow 347 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_349 : tinyRow 349 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_353 : tinyRow 353 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_359 : tinyRow 359 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_367 : tinyRow 367 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_373 : tinyRow 373 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_379 : tinyRow 379 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_383 : tinyRow 383 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_389 : tinyRow 389 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_397 : tinyRow 397 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_401 : tinyRow 401 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_409 : tinyRow 409 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_419 : tinyRow 419 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_421 : tinyRow 421 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_431 : tinyRow 431 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_433 : tinyRow 433 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_439 : tinyRow 439 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_443 : tinyRow 443 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_449 : tinyRow 449 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_457 : tinyRow 457 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_461 : tinyRow 461 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_463 : tinyRow 463 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_467 : tinyRow 467 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_479 : tinyRow 479 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_487 : tinyRow 487 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_491 : tinyRow 491 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_499 : tinyRow 499 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_503 : tinyRow 503 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_509 : tinyRow 509 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_521 : tinyRow 521 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_523 : tinyRow 523 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_541 : tinyRow 541 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_547 : tinyRow 547 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_557 : tinyRow 557 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_563 : tinyRow 563 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_569 : tinyRow 569 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_571 : tinyRow 571 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_577 : tinyRow 577 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_587 : tinyRow 587 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_593 : tinyRow 593 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_599 : tinyRow 599 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_601 : tinyRow 601 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_607 : tinyRow 607 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_613 : tinyRow 613 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_617 : tinyRow 617 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem tiny_rows : seedP.all tinyRow = true := by
  simp only [seedP, List.all_cons, List.all_nil, Bool.true_and,
    row_307, row_311, row_313, row_317, row_331, row_337,
    row_347, row_349, row_353, row_359, row_367, row_373,
    row_379, row_383, row_389, row_397, row_401, row_409,
    row_419, row_421, row_431, row_433, row_439, row_443,
    row_449, row_457, row_461, row_463, row_467, row_479,
    row_487, row_491, row_499, row_503, row_509, row_521,
    row_523, row_541, row_547, row_557, row_563, row_569,
    row_571, row_577, row_587, row_593, row_599, row_601,
    row_607, row_613, row_617]

end Dense315
open Dense315

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1.H2 := by
  intro m many cap odd ab pr least E large
  exact Layers.finish extracted seedCertificate (small_from_rows extracted tiny_rows)
    m ⟨many,cap,odd,ab,pr,least,large⟩
