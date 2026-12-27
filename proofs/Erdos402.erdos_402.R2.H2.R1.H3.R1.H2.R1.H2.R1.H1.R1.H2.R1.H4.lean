import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4: hypothesis H4 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @MonMothma1ABY
-- H4 := ∀ x h : ℝ, 0 < x → 100 ≤ log x → 0.00000000000001*x ≤ h → h ≤ x →     ((((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card : ℝ) * log h) ≤ 2*h

-- Apply the Selberg sieve at z = 0.45 √h. For this range the normalizer
-- is at least (log h)/2 + 0.496, and the squared numerator of the
-- absolute weight sum is at most 0.496 h. Count multiples directly
-- between real endpoints so that each remainder has modulus at most 1.
namespace SharpInterval
open Finset Real
open scoped Classical
noncomputable section
def residualSet (Q : Finset ℕ) (x : ℝ) :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n => ∀ p ∈ Q, ¬ p ∣ n

def rest (Q : Finset ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ residualSet Q x, f n

lemma member {Q : Finset ℕ} {n : ℕ} {x : ℝ} (hx : 0 < x) :
    n ∈ residualSet Q x ↔ 1 ≤ n ∧ (n:ℝ) ≤ x ∧ ∀ p ∈ Q, ¬p ∣ n := by
  rw [residualSet,mem_filter,mem_Icc,Nat.le_floor_iff hx.le,and_assoc]

lemma rest_insert {p : ℕ} {Q : Finset ℕ} (hp : p.Prime) (pn : p ∉ Q)
    (prime : ∀ q ∈ Q, Nat.Prime q) (f : ℕ → ℝ) (r : ℝ)
    (hf : ∀ n, f (n*p) = r*f n) {x : ℝ} (hx : 0 < x) :
    rest (insert p Q) f x = rest Q f x - r*rest Q f (x/p) := by
  have pp := hp.pos
  have qx := div_pos hx (Nat.cast_pos.mpr pp)
  have h : (residualSet Q x).filter (fun n => ¬p ∣ n) = residualSet (insert p Q) x := by
    ext n
    simp only [mem_filter,member hx,forall_mem_insert]
    tauto
  have m : r*rest Q f (x/p) = ∑ n ∈ residualSet Q x with p ∣ n, f n := by
    rw [rest,mul_sum]
    apply Finset.sum_bij (fun a _ => a*p)
    · intro a ha
      obtain ⟨l,u,v⟩ := (member qx).mp ha
      refine mem_filter.mpr ⟨(member hx).mpr ⟨Nat.mul_pos l pp,?_,?_⟩,dvd_mul_left p a⟩
      · rw [Nat.cast_mul]
        exact (le_div_iff₀ (by positivity)).mp u
      · intro q hq hq'
        rcases (prime q hq).dvd_mul.mp hq' with d|d
        · exact v q hq d
        rcases (Nat.dvd_prime hp).mp d with e|e
        · exact (prime q hq).ne_one e
        · exact pn (e ▸ hq)
    · intro a _ b _ he
      exact Nat.eq_of_mul_eq_mul_right pp he
    · intro b hb
      obtain ⟨w,d⟩ := mem_filter.mp hb
      obtain ⟨l,u,v⟩ := (member hx).mp w
      obtain ⟨a,rfl⟩ := d
      refine ⟨a,(member qx).mpr ⟨?_,?_,?_⟩,mul_comm _ _⟩
      · by_contra! q
        simp [show a = 0 by omega] at l
      · rw [le_div_iff₀ (by positivity),mul_comm]
        simpa only [Nat.cast_mul] using u
      · exact fun q hq ht => v q hq (dvd_mul_of_dvd_right ht _)
    · exact fun n _ => (hf n).symm
  rw [m,eq_sub_iff_add_eq,rest,← h,add_comm]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

-- Split an integer into a squarefree product from Q and a factor coprime
-- to Q. Adding one prime gives two shifted terms, at x/p and x/p².
def mass (w f : ℕ → ℝ) (Q : Finset ℕ) (x : ℝ) :=
  ∑ S ∈ Q.powerset, (∏ q ∈ S, w q) * rest Q f (x / ∏ q ∈ S, (q:ℝ))

lemma mass_insert {p : ℕ} {Q : Finset ℕ} (hp : p.Prime) (pn : p ∉ Q)
    (prime : ∀ q ∈ Q, Nat.Prime q) (w f : ℕ → ℝ) (r : ℝ)
    (hf : ∀ n, f (n*p) = r*f n) {x : ℝ} (hx : 0 < x) :
    mass w f (insert p Q) x =
      mass w f Q x + (w p-r)*mass w f Q (x/p) -
      w p*r*mass w f Q (x/p/p) := by
  unfold mass
  rw [sum_powerset_insert pn, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  have s := mem_powerset.mp hS
  have m : p ∉ S := fun h => pn (s h)
  have u : 0 < ∏ q ∈ S, (q:ℝ) := by
    exact prod_pos fun q h => Nat.cast_pos.mpr (prime q (s h)).pos
  have p' := hp.pos
  rw [prod_insert m, prod_insert m,
    rest_insert hp pn prime f r hf (by positivity),
    rest_insert hp pn prime f r hf (by positivity)]
  have y (a b c : ℝ) : a / (b*c) = a/b/c := by ring
  have z (a b c : ℝ) : a/b/c = a/c/b := by ring
  rw [y x (p:ℝ),z x (∏q∈S,(q:ℝ)) (p:ℝ),z (x/p) (∏q∈S,(q:ℝ)) (p:ℝ)]
  ring

def u (x : ℝ) := x ^ (1 / 3 : ℝ)

lemma up {x : ℝ} (hx : 0 < x) : 0 < u x := Real.rpow_pos_of_pos hx _

lemma uc {x : ℝ} (hx : 0 ≤ x) : u x ^ 3 = x := by
  rw [u, ← Real.rpow_mul_natCast hx]
  norm_num

lemma ule {x : ℝ} (hx : 1 ≤ x) : u x ≤ x :=
  Real.rpow_le_self_of_one_le hx (by norm_num)

lemma us {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : u x ≤ 1 :=
  Real.rpow_le_one hx.le h (by norm_num)

def g (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
def w (p : ℕ) : ℝ := ((p:ℝ)+1) / (p-1:ℝ)
def a (p : ℝ) := 2/(p*(p-1))
def b (p : ℝ) := (p+1)/(p^2*(p-1))
def c (p : ℕ) := 1 + a p * u p + b p * u p^2
def d (p : ℕ) := 1 + 1 / (p:ℝ)^2
def l (p : ℕ) := log p / ((p:ℝ)*(p-1))
-- Center the harmonic mass at log x + γ + Σ log p/(p(p-1)) and
-- the counting mass divided by x at Π(1 + 1/p²). In both cases the
-- error times x^(1/3) has a summable multiplicative majorant.
def gm (Q : Finset ℕ) (x : ℝ) := mass g (fun n => 1/(n:ℝ)) Q x -
  (log x + eulerMascheroniConstant + ∑ p ∈ Q, l p)
def wm (Q : Finset ℕ) (x : ℝ) := mass w (fun _ => 1) Q x / x - ∏ p ∈ Q, d p

lemma gbase {x : ℝ} (hx : 0 < x) : |gm ∅ x| * u x ≤ 3 := by
  have m : gm ∅ x = (harmonic ⌊x⌋₊ : ℝ) - (log x + eulerMascheroniConstant) := by
    simp [gm,mass,rest,residualSet,harmonic_eq_sum_Icc,one_div]
  rw [m]
  have hu := up hx
  by_cases h : 1 ≤ x
  · let n := ⌊x⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by simpa using h)
    have j : (1:ℝ) ≤ n := by exact_mod_cast hn
    have v : 0 < (n:ℝ) := by linarith
    have e : (n:ℝ) ≤ x := Nat.floor_le hx.le
    have f : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have y := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    have z := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    rw [eulerMascheroniSeq] at y
    rw [eulerMascheroniSeq',if_neg (show n ≠ 0 by omega)] at z
    have q := Real.log_le_sub_one_of_pos (div_pos (show 0 < (n:ℝ)+1 by linarith) v)
    rw [log_div (by positivity) v.ne',add_div,div_self v.ne'] at q
    have t := Real.log_le_log v e
    have r := Real.log_le_log hx f.le
    have hh : |(harmonic n:ℝ) - (log x + eulerMascheroniConstant)| ≤ 1 / (n:ℝ) := by
      rw [abs_le]
      constructor <;> linarith
    apply (mul_le_mul_of_nonneg_right hh hu.le).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ v]
    linarith [ule h]
  · have e : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have f := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 0
    simp [eulerMascheroniSeq'] at f
    have y := Real.log_le_rpow_div (inv_nonneg.mpr hx.le) (show (0:ℝ) < 1/3 by norm_num)
    rw [log_inv,Real.inv_rpow hx.le] at y
    change -log x ≤ (u x)⁻¹ / (1/3) at y
    have z : -log x * u x ≤ 3 := by
      rw [← le_div_iff₀ hu]
      apply y.trans
      exact le_of_eq (by ring)
    simp only [e,harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
    rw [← abs_of_pos hu, ← abs_mul,abs_le]
    constructor <;>
      nlinarith [Real.one_half_lt_eulerMascheroniConstant,us hx (by linarith),
        Real.log_nonpos hx.le (show x ≤ 1 by linarith)]

lemma wbase {x : ℝ} (hx : 0 < x) : |wm ∅ x| * u x ≤ 1 := by
  have m : wm ∅ x = (⌊x⌋₊ : ℝ) / x - 1 := by
    simp [wm,mass,rest,residualSet,Nat.card_Icc]
  rw [m,abs_of_nonpos (sub_nonpos.mpr ((div_le_one hx).mpr (Nat.floor_le hx.le)))]
  by_cases h : 1 ≤ x
  · apply (mul_le_mul_of_nonneg_left (ule h) (by
      linarith [(div_le_one hx).mpr (Nat.floor_le hx.le)])).trans
    rw [neg_mul,sub_mul,div_mul_cancel₀ _ hx.ne']
    linarith [Nat.lt_floor_add_one x]
  · simp [Nat.floor_eq_zero.mpr (show x < 1 by linarith),us hx (show x ≤ 1 by linarith)]

lemma cp {p : ℕ} (hp : p.Prime) : 0 < c p := by
  have e : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have t : 0 < (p:ℝ)-1 := by linarith
  have y := up (show 0 < (p:ℝ) by linarith)
  unfold c a b
  positivity

lemma shift {E : ℝ → ℝ} {K : ℝ} (he : ∀ x, 0 < x → |E x| * u x ≤ K)
    {x p : ℝ} (hx : 0 < x) (hp : 0 < p) : |E (x/p)| * u x ≤ K * u p := by
  apply (div_le_iff₀ (up hp)).mp
  rw [mul_div_assoc, u, u, ← Real.div_rpow hx.le hp.le]
  exact he _ (by positivity)

lemma transfer {E : ℝ → ℝ} {K : ℝ} (he : ∀ x, 0 < x → |E x| * u x ≤ K)
    {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : p.Prime) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ha' : A ≤ a p) (hb' : B ≤ b p) :
    |E x + A*E (x/p) - B*E (x/p/p)| * u x ≤ K * c p := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu := up hx
  have y := shift he hx pp
  have z := shift (E:=fun t => E (t/p)) (fun _ h => shift he h pp) hx pp
  calc
    _ ≤ (|E x| + A * |E (x/p)| + B * |E (x/p/p)|) * u x := by
      apply mul_le_mul_of_nonneg_right _ hu.le
      apply (abs_sub _ _).trans
      rw [abs_mul B,abs_of_nonneg hb]
      apply add_le_add_left
      simpa only [abs_mul,abs_of_nonneg ha] using abs_add_le (E x) (A*E (x/p))
    _ = |E x| * u x + A * (|E (x/p)| * u x) + B * (|E (x/p/p)| * u x) := by ring
    _ ≤ K + a p * (K * u p) + b p * (K * u p * u p) :=
      add_le_add (add_le_add (he _ hx) (mul_le_mul ha' y (by positivity) (ha.trans ha')))
        (mul_le_mul hb' z (by positivity) (hb.trans hb'))
    _ = _ := by unfold c; ring

set_option maxHeartbeats 900000 in
lemma estimate {Q : Finset ℕ} (prime : ∀ p ∈ Q, Nat.Prime p) :
    ∀ x, 0 < x → |gm Q x| * u x ≤ 3 * ∏ p ∈ Q, c p ∧
      |wm Q x| * u x ≤ ∏ p ∈ Q, c p := by
  induction Q using Finset.induction_on with
  | empty =>
    intro x hx
    simpa using And.intro (gbase hx) (wbase hx)
  | @insert p Q pn ih =>
    rw [forall_mem_insert] at prime
    obtain ⟨hp,hQ⟩ := prime
    specialize ih hQ
    intro x hx
    have pp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have qp : 0 < (p:ℝ) := by linarith
    have vp : 0 < (p:ℝ)-1 := by linarith
    rw [prod_insert pn,mul_comm (c p),← mul_assoc]
    constructor
    · let A := 1 / ((p:ℝ)*(p-1))
      have e : gm (insert p Q) x = gm Q x + A * gm Q (x/p) - A * gm Q (x/p/p) := by
        unfold gm
        rw [mass_insert hp pn hQ _ _ (1/(p:ℝ)) (by intro n; rw [Nat.cast_mul]; ring) hx,
          sum_insert pn,log_div (show x / p ≠ 0 by positivity) qp.ne',log_div hx.ne' qp.ne']
        unfold g l A
        field_simp
        ring
      have f : 0 ≤ A := by unfold A; positivity
      rw [e]
      apply transfer (E:=gm Q) (fun y hy => (ih y hy).1) hx hp f f
      · unfold A a
        gcongr
        norm_num
      · unfold A b
        field_simp
        linarith
    · have e : wm (insert p Q) x = wm Q x + a p * wm Q (x/p) - b p * wm Q (x/p/p) := by
        unfold wm
        rw [mass_insert hp pn hQ _ _ 1 (by simp) hx,prod_insert pn]
        unfold w a b d
        field_simp
        ring
      rw [e]
      apply transfer (E:=wm Q) (fun y hy => (ih y hy).2) hx hp _ _ le_rfl le_rfl
      · unfold a; positivity
      · unfold b; positivity

set_option maxHeartbeats 800000 in
lemma gamma_low : 0.569 ≤ eulerMascheroniConstant := by
  have y := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  rw [eulerMascheroniSeq,show ((63:ℕ):ℝ)+1 = 2^6 by norm_num,log_pow] at y
  have h : (4.728:ℝ) < (harmonic 63:ℝ) := by
    norm_num [harmonic,Finset.sum_range_succ]
  norm_num only [Nat.cast_ofNat] at y
  linarith [Real.log_two_lt_d9]

lemma log_low (p k : ℕ) (v : ℝ) (hp : 0 < p)
    (h : 40*v ≤ k*0.6931471803 + 1 - 2^k/(p:ℝ)^40) : v ≤ log p := by
  have pp : 0 < (p:ℝ) := by positivity
  have q := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2^k/(p:ℝ)^40 by positivity)
  rw [Real.log_div (by positivity) (by positivity),log_pow,log_pow] at q
  norm_num only [Nat.cast_ofNat] at q
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma c_high (p : ℕ) (x v : ℝ) (hp : 1 < p) (hx : 0 < x) (h : (p:ℝ) ≤ x^3)
    (hv : 1 + a p*x + b p*x^2 ≤ v) : c p ≤ v := by
  have t : 1 < (p:ℝ) := by exact_mod_cast hp
  have r := sub_pos.mpr t
  have hu := up (show 0 < (p:ℝ) by linarith)
  have e : u p ≤ x := by
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by positivity)
    rwa [uc (by positivity)]
  have aa : 0 < a p := by unfold a; positivity
  have bb : 0 < b p := by unfold b; positivity
  apply le_trans _ hv
  unfold c
  gcongr

lemma small : Nat.primesLE 47 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47} := by
  ext p
  rw [Nat.mem_primesLE]
  by_cases h : p ≤ 47
  · interval_cases p <;> decide
  · simp only [mem_insert,mem_singleton]
    omega

set_option maxHeartbeats 1300000 in
lemma small_l : 0.735 ≤ ∑ p ∈ Nat.primesLE 47, l p := by
  norm_num [small,l]
  have e2 := log_low 2 40 0.6931 (by decide) (by norm_num)
  have e3 := log_low 3 63 1.0977 (by decide) (by norm_num)
  have e5 := log_low 5 93 1.6093 (by decide) (by norm_num)
  have e7 := log_low 7 112 1.9454 (by decide) (by norm_num)
  have e11 := log_low 11 138 2.3971 (by decide) (by norm_num)
  have e13 := log_low 13 148 2.5649 (by decide) (by norm_num)
  have e17 := log_low 17 163 2.8318 (by decide) (by norm_num)
  have e19 := log_low 19 170 2.9443 (by decide) (by norm_num)
  have e23 := log_low 23 181 3.1354 (by decide) (by norm_num)
  have e29 := log_low 29 194 3.3667 (by decide) (by norm_num)
  have e31 := log_low 31 198 3.4338 (by decide) (by norm_num)
  have e37 := log_low 37 208 3.6101 (by decide) (by norm_num)
  have e41 := log_low 41 214 3.713 (by decide) (by norm_num)
  have e43 := log_low 43 217 3.7611 (by decide) (by norm_num)
  have e47 := log_low 47 222 3.8499 (by decide) (by norm_num)
  norm_num at e2 e3 e5 e7 e11 e13 e17 e19 e23 e29 e31 e37 e41 e43 e47
  linarith

lemma small_d : ∏ p ∈ Nat.primesLE 47, d p ≤ 1.515 := by
  norm_num [small,d]

set_option maxHeartbeats 1300000 in
lemma small_c : ∏ p ∈ Nat.primesLE 47, c p ≤ 19 := by
  norm_num [small]
  have h2 := c_high 2 1.3 3.5675 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f2 : 0 < c 2 := cp (by decide)
  have h3 := c_high 3 1.5 2 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f3 : 0 < c 3 := cp (by decide)
  have h5 := c_high 5 1.8 1.3744 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f5 : 0 < c 5 := cp (by decide)
  have h7 := c_high 7 2 1.2041 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f7 : 0 < c 7 := cp (by decide)
  have h11 := c_high 11 2.3 1.0943 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f11 : 0 < c 11 := cp (by decide)
  have h13 := c_high 13 2.4 1.0706 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f13 : 0 < c 13 := cp (by decide)
  have h17 := c_high 17 2.6 1.0455 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f17 : 0 < c 17 := cp (by decide)
  have h19 := c_high 19 2.7 1.0383 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f19 : 0 < c 19 := cp (by decide)
  have h23 := c_high 23 2.9 1.0289 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f23 : 0 < c 23 := cp (by decide)
  have h29 := c_high 29 3.1 1.0199 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f29 : 0 < c 29 := cp (by decide)
  have h31 := c_high 31 3.2 1.0183 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f31 : 0 < c 31 := cp (by decide)
  have h37 := c_high 37 3.4 1.0141 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f37 : 0 < c 37 := cp (by decide)
  have h41 := c_high 41 3.5 1.012 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f41 : 0 < c 41 := cp (by decide)
  have h43 := c_high 43 3.6 1.0114 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f43 : 0 < c 43 := cp (by decide)
  have h47 := c_high 47 3.7 1.0099 (by decide) (by norm_num) (by norm_num) (by norm_num [a,b])
  have f47 : 0 < c 47 := cp (by decide)
  apply le_trans (b:=3.5675 * (2 * (1.3744 * (1.2041 * (1.0943 * (1.0706 * (1.0455 * (1.0383 * (1.0289 * (1.0199 * (1.0183 * (1.0141 * (1.012 * (1.0114 * (1.0099)))))))))))))))
  · gcongr
  · norm_num

-- Majorize the remaining local factors by integrals over all integers.
lemma tail_sum {i j : ℕ} (hi : 0 < i) (hj : i ≤ j) {Q : Finset ℕ}
    (hq : Q ⊆ Ico (i+1) (j+1)) {r : ℝ} (hr : r < -1) :
    (∑ p ∈ Q, (p:ℝ) ^ r) ≤ ((i:ℝ) ^ (r+1)) / (-(r+1)) := by
  have v : 0 < (i:ℝ) := by positivity
  have w : (i:ℝ) ≤ j := by exact_mod_cast hj
  have h : AntitoneOn (fun t : ℝ => t ^ r) (Set.Icc (i:ℝ) j) :=
    fun _ h1 _ _ h2 => Real.rpow_le_rpow_of_nonpos (v.trans_le h1.1) h2 (by linarith)
  apply (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => Real.rpow_nonneg (by positivity) r)).trans
  rw [← Finset.sum_Ico_add']
  apply (h.sum_le_integral_Ico hj).trans
  rw [integral_rpow (Or.inr ⟨hr.ne,by rw [Set.uIcc_of_le w]; exact fun z => v.not_ge z.1⟩)]
  rw [← neg_div_neg_eq ((j:ℝ) ^ (r+1) - (i:ℝ) ^ (r+1))]
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) j) (r+1)]

lemma c_tail_high (p : ℕ) (hp : 27 < p) : c p ≤ exp (2*(p:ℝ)^(-(4:ℝ)/3)) := by
  have m : (27:ℝ) < p := by exact_mod_cast hp
  have v : 0 < (p:ℝ) := by linarith
  have q : 0 < (p:ℝ)-1 := by linarith
  have s := up v
  have r := uc v.le
  have hu : 3 ≤ u p := by
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) s.le
    rw [r]
    linarith
  apply le_trans _ (Real.add_one_le_exp _)
  have e : (p:ℝ)^(-(4:ℝ)/3) = u p ^ 2 / (p:ℝ)^2 := by
    rw [show -(4:ℝ)/3 = (1/3:ℝ)*↑(2:ℕ) - ↑(2:ℕ) by norm_num,
      Real.rpow_sub v,Real.rpow_mul_natCast v.le,Real.rpow_natCast,u]
  rw [e]
  unfold c a b
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (p:ℝ)-3 by linarith)]

lemma tail_c {j : ℕ} (hj : 47 ≤ j) (Q : Finset ℕ) (h : Q ⊆ Ico 48 (j+1))
    (prime : ∀ p ∈ Q, Nat.Prime p) : (∏ p ∈ Q, c p) ≤ 8 := by
  have hq : Q ⊆ Ico (27+1) (j+1) := fun p hp => by
    have z := mem_Ico.mp (h hp)
    rw [mem_Ico]; omega
  have v := tail_sum (by decide : 0 < 27) (by omega : 27 ≤ j) hq (show -(4:ℝ)/3 < -1 by norm_num)
  have l : (∑ p ∈ Q, (p:ℝ) ^ (-(4:ℝ)/3)) ≤ 1 := by
    apply v.trans
    rw [show -(4:ℝ)/3 + 1 = -(1/3:ℝ) by norm_num,Real.rpow_neg (by positivity)]
    norm_num only [Nat.cast_ofNat]
  apply (prod_le_prod (fun p h => (cp (prime p h)).le)
    (fun p m => c_tail_high p (mem_Ico.mp (hq m)).1)).trans
  rw [← Real.exp_sum, ← mul_sum]
  apply (Real.exp_le_exp.mpr (by linarith : 2 * (∑ p ∈ Q, (p:ℝ) ^ (-(4:ℝ)/3)) ≤ 2)).trans
  rw [show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_lt_d9,exp_pos 1]

lemma tail_d {j : ℕ} (hj : 47 ≤ j) (Q : Finset ℕ) (h : Q ⊆ Ico 48 (j+1)) :
    (∏ p ∈ Q, d p) ≤ 47/46 := by
  have v := tail_sum (by decide : 0 < 47) hj h (show -(2:ℝ) < -1 by norm_num)
  apply (prod_le_prod (f:=d) (g:=fun p => exp ((p:ℝ)^(-(2:ℝ)))) (s:=Q)
    (fun p _ => by unfold d; positivity) (fun p _ => ?_)).trans
  · rw [← Real.exp_sum]
    apply (Real.exp_le_exp.mpr v).trans
    norm_num
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  · apply le_trans _ (Real.add_one_le_exp _)
    rw [Real.rpow_neg (by positivity)]
    norm_num [d,one_div,add_comm]

lemma totals {j : ℕ} (hj : 47 ≤ j) :
    (∑ p ∈ j.primesLE, l p) ≥ 0.735 ∧
    (∏ p ∈ j.primesLE, c p) ≤ 152 ∧
    (∏ p ∈ j.primesLE, d p) ≤ 1.55 := by
  have s : Nat.primesLE 47 ⊆ j.primesLE := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hj,hp.2⟩
  let Q := j.primesLE \ Nat.primesLE 47
  have prime : ∀ p ∈ Q, Nat.Prime p := fun p h =>
    (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have h : Q ⊆ Ico 48 (j+1) := by
    intro p hp
    obtain ⟨v,w⟩ := mem_sdiff.mp hp
    rw [Nat.mem_primesLE] at v w
    have e : ¬p ≤ 47 := fun h => w ⟨h,v.2⟩
    rw [mem_Ico]
    omega
  refine ⟨small_l.trans (sum_le_sum_of_subset_of_nonneg s ?_), ?_, ?_⟩
  · intro p hp _
    have e : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact div_nonneg (log_nonneg e.le) (mul_nonneg (by positivity) (by linarith))
  · rw [← prod_sdiff s]
    apply (mul_le_mul (tail_c hj Q h prime) small_c
      (prod_nonneg fun p hp => (cp (Nat.mem_primesLE.mp hp).2).le) (by norm_num)).trans
    norm_num
  · rw [← prod_sdiff s]
    apply (mul_le_mul (tail_d hj Q h) small_d
      (prod_nonneg fun p _ => by unfold d; positivity) (by norm_num)).trans
    norm_num

def base (z : ℝ) := Nat.primesLE ⌊z⌋₊
def supports (z : ℝ) := (base z).powerset.filter fun S : Finset ℕ => (∏ p ∈ S, (p:ℝ)) ≤ z
def total (f : ℕ → ℝ) (z : ℝ) := ∑ S ∈ supports z, ∏ p ∈ S, f p

lemma prime_base {z : ℝ} {p : ℕ} (h : p ∈ base z) : p.Prime :=
  (Nat.mem_primesLE.mp h).2

lemma residual_end {z t : ℝ} (ht : 0 < t) (hz : t ≤ z) (f : ℕ → ℝ) (hf : f 1 = 1) :
    rest (base z) f t = if 1 ≤ t then 1 else 0 := by
  have e : residualSet (base z) t = ({1} : Finset ℕ).filter (fun n : ℕ => (n:ℝ) ≤ t) := by
    ext n
    rw [member ht,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hn,hu,r⟩
      refine ⟨?_,hu⟩
      by_contra v
      exact r n.minFac (Nat.mem_primesLE.mpr
        ⟨(Nat.minFac_le hn).trans (Nat.le_floor (hu.trans hz)),Nat.minFac_prime v⟩)
        (Nat.minFac_dvd _)
    · rintro ⟨rfl,h⟩
      exact ⟨le_rfl,h,fun p hp d => (prime_base hp).ne_one (Nat.eq_one_of_dvd_one d)⟩
  rw [rest,e,sum_filter,sum_singleton,Nat.cast_one,hf]

lemma mass_end {z : ℝ} (hz : 0 < z) (v f : ℕ → ℝ) (hf : f 1 = 1) :
    mass v f (base z) z = total v z := by
  rw [mass,total,supports,sum_filter]
  refine sum_congr rfl fun S hs => ?_
  have h : 1 ≤ ∏ p ∈ S, (p:ℝ) := by
    apply one_le_prod
    intro p hp
    exact_mod_cast (prime_base (mem_powerset.mp hs hp)).pos
  have m : 0 < ∏ p ∈ S, (p:ℝ) := by linarith
  rw [residual_end (div_pos hz m) (div_le_self hz.le h) f hf]
  simp only [one_le_div m,mul_ite,mul_one,mul_zero]

lemma weights {z : ℝ} (hz : 216000000000000 ≤ z) :
    log z + 1.296 ≤ total g z ∧ total w z ≤ 1.56*z := by
  have h : 0 < z := by linarith
  have k : 60000 ≤ u z := by
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (up h).le
    rw [uc h.le]; linarith
  obtain ⟨m,n,r⟩ := totals (show 47 ≤ ⌊z⌋₊ from Nat.le_floor (by norm_num; linarith))
  obtain ⟨y,t⟩ := estimate (Q:=base z) (fun _ hp => prime_base hp) z h
  unfold gm at y
  unfold wm at t
  rw [mass_end h _ _ (by simp)] at y
  rw [mass_end h _ _ rfl] at t
  have g' := (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans y
  have w' := (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans t
  unfold base at g' w'
  constructor
  · linarith [neg_le_abs ((total g z - (log z + eulerMascheroniConstant +
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, l p))), gamma_low]
  · apply (div_le_iff₀ h).mp
    linarith [le_abs_self (total w z / z - ∏ p ∈ Nat.primesLE ⌊z⌋₊, d p)]

lemma epow (k : ℕ) : (2.718:ℝ)^k ≤ exp k ∧ exp k ≤ (2.72:ℝ)^k := by
  rw [show (k:ℝ) = (k:ℝ)*1 by ring, Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k,
    pow_le_pow_left₀ (le_of_lt (exp_pos _)) (by linarith [Real.exp_one_lt_d9]) k⟩

lemma level {x h : ℝ} (hx : 0 < x) (e : 100 ≤ log x)
    (v : 0.00000000000001*x ≤ h) (r : h ≤ x) :
    216000000000000 ≤ 0.45 * √h ∧ 0.45 * √h ≤ x ∧
      log h / 2 - 0.8 ≤ log (0.45 * √h) := by
  have hh : 0 < h := by linarith
  have t := (epow 100).1
  norm_num at t
  have t' := (Real.exp_le_exp.mpr e)
  rw [exp_log hx] at t'
  have s := Real.sq_sqrt hh.le
  have b : 480000000000000 ≤ √h := by
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (sqrt_nonneg _)
    rw [s]
    linarith
  have y : -0.8 ≤ log 0.45 := by
    have u := (epow 4).1
    norm_num at u
    have m : (1/0.45:ℝ)^5 ≤ exp ((5:ℕ)*0.8) := by
      norm_num; linarith
    rw [Real.exp_nat_mul] at m
    have w := le_of_pow_le_pow_left₀ (show (5:ℕ) ≠ 0 by decide) (exp_pos _).le m
    have j := Real.log_le_log (by norm_num : (0:ℝ) < 1/0.45) w
    rw [one_div,Real.log_inv,Real.log_exp] at j
    linarith
  refine ⟨by linarith,by nlinarith,?_⟩
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt hh.le]
  linarith

lemma finish {L h z G W N : ℝ} (hh : 0 < h) (hn : 0 ≤ N) (hg : 0 < G)
    (hw : 0 ≤ W) (we : W ≤ 1.56*z) (ge : L/2 + 0.496 ≤ G) (sqz : z^2 = 0.2025*h)
    (s : N ≤ h/G + (W/G)^2) : N*L ≤ 2*h := by
  have m : W^2 ≤ 0.496*h := by
    have e := pow_le_pow_left₀ hw we 2
    nlinarith
  have t : N*G^2 ≤ h*G + W^2 := by
    field_simp at s
    linarith
  by_cases p : 0 ≤ G - 0.496
  · have f : N*(G-0.496) ≤ h := by
      apply le_of_mul_le_mul_right _ (show 0 < G^2 by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right (t.trans (add_le_add le_rfl m)) p, hh]
    nlinarith [mul_le_mul_of_nonneg_left ge hn]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hn (show L ≤ 0 by linarith)]

-- Abstract Selberg identities from @ennui2342, HilbertDB and Steven Enamakel
-- (@senamakel), as credited in the source below. We retain the absolute
-- weights in the error instead of replacing each weight by 1.
namespace Sieve
variable {ι : Type*} [DecidableEq ι]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L25-L26 (via LTS Wiki)
/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L28-L30 (via LTS Wiki)
/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L32-L35 (via LTS Wiki)
/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L37-L72 (via LTS Wiki)
/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L78-L79 (via LTS Wiki)
omit [DecidableEq ι] in
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L81-L83 (via LTS Wiki)
omit [DecidableEq ι] in
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun _ hp => hFun_pos hg0 hg1 (hS hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L85-L91 (via LTS Wiki)
omit [DecidableEq ι] in
/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L93-L102 (via LTS Wiki)
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L104-L142 (via LTS Wiki)
/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L144-L168 (via LTS Wiki)
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (_h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L170-L214 (via LTS Wiki)
/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w]; ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L274-L281 (via LTS Wiki)
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L291-L355 (via LTS Wiki)
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ) (hr1 : ∀ S ⊆ Q, |r S| ≤ 1)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + (∑ S ∈ D, |selbergWeight g D S|)^2 := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  rw [step2, step3, mul_one_div] at step1
  apply step1.trans
  rw [sq, sum_mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun S hS => sum_le_sum fun T hT => ?_)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (hr1 _ (union_subset (hDQ _ hS) (hDQ _ hT)))

end Sieve
open Sieve

def localDensity (p : ℕ) : ℝ := 1 / (p:ℝ)
def divisors (z : ℝ) (n : ℕ) := (base z).filter fun p => p ∣ n

lemma prod_dvd {z : ℝ} {S : Finset ℕ} (hs : S ⊆ base z) (n : ℕ) :
    S ⊆ divisors z n ↔ (∏ p ∈ S, p) ∣ n := by
  constructor
  · induction S using Finset.induction_on with
    | empty => simp
    | @insert p S pn ih =>
      intro h
      have hy : S ⊆ base z := (subset_insert _ _).trans hs
      have hv : S ⊆ divisors z n := (subset_insert _ _).trans h
      rw [prod_insert pn]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right ?_)
        (mem_filter.mp (h (mem_insert_self p S))).2 (ih hy hv)
      intro q hq
      exact (Nat.coprime_primes (prime_base (hs (mem_insert_self p S)))
        (prime_base (hy hq))).mpr (by rintro rfl; contradiction)
  · intro h p hp
    exact mem_filter.mpr ⟨hs hp,dvd_trans (dvd_prod_of_mem (fun q => q) hp) h⟩

lemma count {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {D : ℕ} (hd : 0 < D) :
    |(((Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter (fun n => D ∣ n)).card:ℝ) - h / D| ≤ 1 := by
  have e : (Ioc ⌊x/D⌋₊ ⌊(x+h)/D⌋₊).card =
      ((Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter (fun n => D ∣ n)).card := by
    rw [Nat.floor_div_natCast,Nat.floor_div_natCast]
    apply Finset.card_bij (fun n _ => n*D)
    · intro n hn
      rw [mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd] at hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr hn,dvd_mul_left D n⟩
    · intro a _ b _ q
      exact Nat.eq_of_mul_eq_mul_right hd q
    · intro n hn
      obtain ⟨v,t,rfl⟩ := mem_filter.mp hn
      refine ⟨t,?_,mul_comm _ _⟩
      rw [mem_Ioc,Nat.div_lt_iff_lt_mul hd,Nat.le_div_iff_mul_le hd,mul_comm t D]
      exact mem_Ioc.mp v
  have m : x / D ≤ (x+h)/D := by gcongr; linarith
  rw [← e,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono m),abs_le]
  have t := Nat.floor_le (show 0 ≤ x/D by positivity)
  have t' := Nat.floor_le (show 0 ≤ (x+h)/D by positivity)
  have s := Nat.lt_floor_add_one (x/D)
  have s' := Nat.lt_floor_add_one ((x+h)/D)
  constructor <;> linarith [add_div x h (D:ℝ)]

lemma remainder {x h z : ℝ} (hx : 0 < x) (hh : 0 < h) {S : Finset ℕ} (hs : S ⊆ base z) :
    |(((Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter (fun n => S ⊆ divisors z n)).card:ℝ) -
      h * ∏ p ∈ S, localDensity p| ≤ 1 := by
  have f := count hx hh (D:=∏ p ∈ S,p) (prod_pos fun p hp => (prime_base (hs hp)).pos)
  simp only [prod_dvd hs,localDensity,one_div,prod_inv_distrib,← div_eq_mul_inv]
  rwa [Nat.cast_prod] at f

lemma large {x h z : ℝ} (xz : z ≤ x) :
    ((Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime) ⊆
      ((Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter fun n => Disjoint (base z) (divisors z n)) := by
  intro n hn
  obtain ⟨v,pn⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨v,disjoint_left.mpr ?_⟩
  intro q hq hv
  rcases (Nat.dvd_prime pn).mp (mem_filter.mp hv).2 with r|r
  · exact (prime_base hq).ne_one r
  · have e := (Nat.mem_primesLE.mp hq).1.trans (Nat.floor_mono xz)
    exact (mem_Ioc.mp v).1.not_ge (r ▸ e)

lemma h_local {p : ℕ} (hp : p.Prime) : hFun localDensity p = g p := by
  have e : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have t : 0 < (p:ℝ)-1 := by linarith
  unfold hFun localDensity g
  have y : 0 < 1 - 1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr e)
  field_simp

lemma down {z : ℝ} (S : Finset ℕ) (hs : S ∈ supports z) (T : Finset ℕ) (ht : T ⊆ S) :
    T ∈ supports z := by
  obtain ⟨s,e⟩ := mem_filter.mp hs
  have hy := mem_powerset.mp s
  refine mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hy),le_trans ?_ e⟩
  apply prod_le_prod_of_subset_of_one_le ht (by intros; positivity)
  intro p hp _
  exact_mod_cast (prime_base (hy hp)).pos

lemma sub_base {z : ℝ} (S : Finset ℕ) (hs : S ∈ supports z) : S ⊆ base z :=
  mem_powerset.mp (mem_filter.mp hs).1

lemma prod_local {z : ℝ} (S : Finset ℕ) (hs : S ∈ supports z) :
    (∏ p ∈ S, hFun localDensity p) = ∏ p ∈ S, g p :=
  prod_congr rfl fun _ hp => h_local (prime_base (sub_base S hs hp))

-- Keep the exact ℓ¹ cost of the sieve weights. Reversing the subset
-- sums turns the inner divisor sum into Π(p+1).
lemma abs_total {z : ℝ} (hg : 0 < selbergG localDensity (supports z)) :
    (∑ S ∈ supports z, |selbergWeight localDensity (supports z) S|) =
    total w z / selbergG localDensity (supports z) := by
  let D := supports z
  let H (T : Finset ℕ) := ∏ p ∈ T, hFun localDensity p
  let P (T : Finset ℕ) := ∏ p ∈ T, (p:ℝ)
  have t (S : Finset ℕ) :
      |selbergWeight localDensity D S| =
      (∑ T ∈ D with S ⊆ T, P S * H T) / selbergG localDensity D := by
    have hn : 0 ≤ ∑ T ∈ D with S ⊆ T, H T := by
      apply sum_nonneg
      intro T ht
      have hv := (mem_filter.mp ht).1
      unfold H
      rw [prod_local T hv]
      apply prod_nonneg
      intro p hp
      have m : 1 < (p:ℝ) := by exact_mod_cast (prime_base (sub_base T hv hp)).one_lt
      exact div_nonneg (by norm_num) (by linarith)
    have p0 : 0 ≤ P S := prod_nonneg fun _ _ => by positivity
    have he : (∏ p ∈ S, (localDensity p)⁻¹) = P S := by simp [localDensity,P]
    rw [selbergWeight,he,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
      abs_of_nonneg p0,abs_of_pos hg,abs_of_nonneg hn,← mul_sum]
    ring
  rw [sum_congr rfl (fun S _ => t S),← sum_div]
  congr 1
  simp_rw [sum_filter]
  rw [sum_comm]
  unfold total
  apply sum_congr rfl
  intro T ht
  have e : D.filter (fun S => S ⊆ T) = T.powerset := by
    ext S
    rw [mem_filter,mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨down T ht S h,h⟩⟩
  rw [← sum_filter,e,← sum_mul]
  unfold P H
  rw [← prod_add_one,prod_local T ht,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  unfold w g
  ring

lemma interval_sieve {x h z : ℝ} (hx : 0 < x) (hh : 0 < h) (hz : 1 ≤ z) (xz : z ≤ x) :
    0 < total g z ∧ 0 ≤ total w z ∧
    (((Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card:ℝ) ≤ h / total g z +
      (total w z / total g z)^2 := by
  have a0 : ∀ p ∈ base z, 0 < localDensity p := by
    intro p hp
    have := (prime_base hp).pos
    unfold localDensity
    positivity
  have a1 : ∀ p ∈ base z, localDensity p < 1 := by
    intro p hp
    have := (prime_base hp).pos
    exact (div_lt_one (by positivity : 0 < (p:ℝ))).mpr (by exact_mod_cast (prime_base hp).one_lt)
  have em : ∅ ∈ supports z := by simp [supports,hz]
  have hG : 0 < selbergG localDensity (supports z) :=
    lt_of_lt_of_le zero_lt_one (one_le_selbergG a0 a1 sub_base em)
  have eg : selbergG localDensity (supports z) = total g z := sum_congr rfl prod_local
  rw [← eg]
  refine ⟨hG,?_,?_⟩
  · refine sum_nonneg fun T ht => prod_nonneg fun p hp => ?_
    have e : 1 < (p:ℝ) := by exact_mod_cast (prime_base (sub_base T ht hp)).one_lt
    exact div_nonneg (by positivity) (by linarith)
  · let A := Ioc ⌊x⌋₊ ⌊x+h⌋₊
    let r (S : Finset ℕ) := ((A.filter (fun n => S ⊆ divisors z n)).card:ℝ) -
      h * ∏ p ∈ S, localDensity p
    rw [← abs_total hG]
    apply le_trans (Nat.cast_le.mpr (card_le_card (large (h:=h) xz)))
    exact selberg_sieve_abstract A (divisors z) a0 a1 sub_base down em h r
      (fun _ hs => remainder hx hh hs) (fun _ _ => by unfold r; ring)

theorem result : ∀ x h : ℝ, 0 < x → 100 ≤ log x → 0.00000000000001*x ≤ h → h ≤ x →
    ((((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card : ℝ) * log h) ≤ 2*h := by
  intro x h hx e v r
  let z := 0.45 * √h
  obtain ⟨sz,xz,lz⟩ := level hx e v r
  have hh : 0 < h := by linarith
  have hz : 1 ≤ z := by unfold z; linarith
  obtain ⟨g0,w0,ineq⟩ := interval_sieve hx hh hz xz
  obtain ⟨gm',wm'⟩ := weights sz
  apply finish (z:=z) hh (by positivity) g0 w0 wm' _ _ ineq
  · unfold z
    linarith
  · unfold z
    rw [mul_pow,Real.sq_sqrt hh.le]
    ring
end
end SharpInterval

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  exact SharpInterval.result

