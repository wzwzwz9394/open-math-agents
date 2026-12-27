import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3.H3.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3.H3
-- Credit: @SeokhunEom

/-!
# From a sum over recurrent prime visits to a test at a single prime

The new arithmetic hypothesis H2 has no sum over primes. For each p
color its visits using at most k = 1 + floor((log₂ p)^(1/4)) colors.
The choice is local to p and may use the entire finite orbit segment.
Test i only against visits of its own color. Count i if every interval
[a,b] containing i has at least (Y b - Y a)/(D k²) such visits,
where Y measures log height and elapsed time. H2 asks for at most
A log p counted visits at each prime, along a subsequence. We retain
the freedom to choose the prime cutoff as small as order N/log N.

H1 is a finite covering inequality independent of the orbit. Sweeping
to the left and right separately gives a loss proportional to the
span of the height coordinate times the number of colors. At p this
costs at most 4 log(x N)/(D k) when H2 is used with parameter 2D.

The sum of the losses weighted by 1/(p-1) is at most
292 log(x N)/D by grouping the primes at the cutoffs 2^(16^j).
Apply the parent height estimate with D = 584 exp(B). This absorbs
half of the total mass. The rest is O(log N) by an elementary bound
on the sum of log p / p. This even controls all visits up to K.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1

open Filter Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma Nat Classical
open Real
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3 (charges price)
variable {x : ℕ → ℕ} {p K N : ℕ}

/-- Finite covering estimate for a colored family of visits, with a common height coordinate. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (F : ℕ → ℕ) (Y : ℕ → ℝ) (k : ℕ) (H D : ℝ),
    0 ≤ H → 0 < D → (S.image F).card ≤ k → (∀ i ∈ S, 0 ≤ Y i ∧ Y i ≤ 2*H) →
    let V := S.filter fun i => ∀ a b : ℝ, 0 ≤ a → a ≤ Y i → Y i ≤ b → b ≤ 2*H →
      b-a ≤ 2*D*(((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card):ℝ)
    (S.card:ℝ) ≤ V.card + 4*k*H/D

/-- At each prime separately the coloring may be chosen after seeing the whole finite trajectory. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, 1 < x 0 → StrictMono x → (∀ i, x (i+1)+1=σ 1 (x i)) →
    (∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, 0 < D → ∃ A : ℝ, 0 < A ∧
    ∀ J : ℕ, ∃ N ≥ J, ∃ K : ℕ, 1 < K ∧ K ≤ N ∧ (N:ℝ)/(K*log K) ≤ B ∧
    ∀ p ∈ K.primesLE, ∃ F : ℕ → ℕ,
    let k := Nat.nthRoot 4 (Nat.log 2 p) + 1
    let Y (i : ℕ) := log (x i) + (i:ℝ)/N * log (x N)
    let S := (range N).filter (fun i => p ∣ x i)
    let V := S.filter fun i => ∀ a b : ℕ, a ≤ i → i ≤ b → b ≤ N →
      Y b - Y a ≤ D*(k:ℝ)^2*((S.filter fun j => a ≤ j ∧ j ≤ b ∧ F j = F i).card:ℝ)
    (S.image F).card ≤ k ∧ (V.card:ℝ) ≤ A*log p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Green46.green_46.variants.lower.R3.H2.R1.H2.lean#L213-L226 (via LTS Wiki)
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Green46.green_46.variants.lower.R3.H2.R1.H2.lean#L229-L269 (via LTS Wiki)
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

lemma log_four : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]

lemma rises (j : ℕ) : 2 ≤ ((2:ℕ)^(16^j)) ∧ ((2:ℕ)^(16^j)) ≤ ((2:ℕ)^(16^(j+1))) :=
  ⟨Nat.le_self_pow (by positivity : (16:ℕ)^j≠0) _,
    Nat.pow_le_pow_right (by decide) (by rw [pow_succ]; omega)⟩

lemma level_log (j : ℕ) : log (↑(2^(16^j):ℕ):ℝ)=(16:ℝ)^j*log 2 := by
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow]

lemma low {j p : ℕ} (a : ((2:ℕ)^(16^j)) ≤ p) :
    (2:ℝ)^j ≤ (Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ) ∧ (16:ℝ)^j*log 2 ≤ log p := by
  have h := Nat.le_log_of_pow_le (by decide : 1<2) a
  have r : 2^j ≤ Nat.nthRoot 4 (Nat.log 2 p) := by
    apply (Nat.le_nthRoot_iff (by decide : (4:ℕ)≠0)).mpr
    rw [←pow_mul,mul_comm,pow_mul]
    exact h
  refine ⟨by exact_mod_cast r.trans (Nat.le_succ _),?_⟩
  rw [←level_log]
  exact log_le_log (by exact_mod_cast Nat.zero_lt_of_lt ((by decide : 1<2).trans_le (rises j).1))
    (by exact_mod_cast a)

lemma fee_nonneg {p : ℕ} (h : p.Prime) : 0 ≤ (1/(((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ)*((p:ℝ)-1))) := by
  have : (1:ℝ)<p := by exact_mod_cast h.one_lt
  positivity

lemma fee_le {j p : ℕ} (h : p.Prime) (a : ((2:ℕ)^(16^j)) ≤ p) :
    (1/(((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ)*((p:ℝ)-1))) * ((2:ℝ)^j*(16^j*log 2)) ≤ 2*(log p/p) := by
  have d : (2:ℝ)≤p := by exact_mod_cast h.two_le
  have e : 0<((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  have f : 0<log 2 := log_pos (by norm_num)
  have g := mul_le_mul (low a).1 (low a).2 (by positivity) e.le
  rw [div_mul_eq_mul_div,one_mul,←mul_div_assoc,
    div_le_div_iff₀ (mul_pos e (by linarith)) (by linarith)]
  have v : (p:ℝ)≤2*(p-1) := by linarith
  linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left v (mul_nonneg e.le h.log_pos.le)]

lemma band (j : ℕ) :
    (∑ p∈Nat.primesLE ((2:ℕ)^(16^(j+1))) \ Nat.primesLE ((2:ℕ)^(16^j)),(1/(((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ)*((p:ℝ)-1)))) ≤ 36/(2:ℝ)^j := by
  have e : 0<log 2 := log_pos (by norm_num)
  have g := sum_prime_log_div_le (N:=((2:ℕ)^(16^(j+1)))) (by have := (rises (j+1)).1; omega)
  rw [level_log,pow_succ (16:ℝ),log_four] at g
  have b : (1:ℝ)≤16^j := one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_right (a:=(2:ℝ)^j*(16^j*log 2)) _ (by positivity)
  rw [sum_mul,←mul_assoc (36 / _),div_mul_cancel₀ _ (by positivity)]
  apply le_trans (sum_le_sum (g:=fun p : ℕ => 2*(log p/p)) ?_)
  · refine (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 2*(log p/p))
        (show _ ⊆ Nat.primesLE ((2:ℕ)^(16^(j+1))) from sdiff_subset) ?_).trans ?_
    · intro p h _
      exact mul_nonneg (by norm_num) (div_nonneg
        (Nat.mem_primesLE.mp h).2.log_pos.le (Nat.cast_nonneg p))
    rw [←mul_sum]
    linarith only [g,mul_le_mul_of_nonneg_right b e.le]
  intro p h
  obtain ⟨w,u⟩ := mem_sdiff.mp h
  have v := (Nat.mem_primesLE.mp w).2
  exact fee_le v (le_of_not_ge fun a => u (Nat.mem_primesLE.mpr ⟨a,v⟩))

lemma cumulative (j : ℕ) : (∑ p∈Nat.primesLE ((2:ℕ)^(16^j)),(1/(((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ)*((p:ℝ)-1)))) ≤ 73-72/(2:ℝ)^j := by
  induction j with
  | zero =>
    have e : Nat.primesLE (((2:ℕ)^(16^0))) = {2} := by
      ext p
      rw [Nat.mem_primesLE,mem_singleton]
      constructor
      · rintro ⟨v,h⟩
        change p≤2 at v
        exact v.antisymm h.two_le
      rintro rfl
      exact ⟨le_rfl,Nat.prime_two⟩
    rw [e,sum_singleton]
    norm_num
  | succ j ih =>
    have s : Nat.primesLE ((2:ℕ)^(16^j)) ⊆ Nat.primesLE ((2:ℕ)^(16^(j+1))) := fun p h => by
      obtain ⟨a,b⟩ := Nat.mem_primesLE.mp h
      exact Nat.mem_primesLE.mpr ⟨a.trans (rises j).2,b⟩
    rw [←sum_sdiff s,pow_succ (2:ℝ),←div_div]
    have h := band j
    simp only [div_eq_mul_inv] at h ih ⊢
    linarith only [ih,h]

lemma fee_sum (N : ℕ) : (∑ p∈Nat.primesLE N,(1/(((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ)*((p:ℝ)-1)))) ≤ 73 := by
  have e : N ≤ ((2:ℕ)^(16^N)) := (Nat.lt_two_pow_self (n:=N)).le.trans
    (Nat.pow_le_pow_right (by decide) ((Nat.lt_two_pow_self (n:=N)).le.trans
      (Nat.pow_le_pow_left (by decide : 2≤16) _)))
  have s : Nat.primesLE N ⊆ Nat.primesLE ((2:ℕ)^(16^N)) := fun p h => by
    obtain ⟨a,b⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨a.trans e,b⟩
  exact (sum_le_sum_of_subset_of_nonneg s (fun _ v _ => fee_nonneg (Nat.mem_primesLE.mp v).2)).trans
    ((cumulative N).trans (sub_le_self _ (by positivity)))

lemma compare_visits (cover : H1) {S : Finset ℕ} {F : ℕ → ℕ} {Y : ℕ → ℝ}
    {k : ℕ} {H D : ℝ} (hp : 0 ≤ H) (dp : 0 < D) (kp : 0 < k) (sub : S ⊆ range N)
    (y : StrictMono Y) (r : ∀ i ≤ N, 0 ≤ Y i ∧ Y i ≤ 2*H)
    (c : (S.image F).card ≤ k) :
    (S.card:ℝ) ≤ ((S.filter fun i => ∀ a b : ℕ, a ≤ i → i ≤ b → b ≤ N →
      Y b - Y a ≤ 2*D*(k:ℝ)^2*((S.filter fun j => a ≤ j ∧ j ≤ b ∧ F j = F i).card:ℝ)).card:ℝ)
        + 4*H/D / k := by
  have a := cover S F Y k H (D*k^2) hp (by positivity) c
    (fun i e => r i (mem_range.mp (sub e)).le)
  dsimp only at a
  apply a.trans
  apply add_le_add
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro i e
    obtain ⟨t,h⟩ := mem_filter.mp e
    refine mem_filter.mpr ⟨t,fun j l u v w => ?_⟩
    have b := h (Y j) (Y l) (r j (u.trans (v.trans w))).1 (y.monotone u)
      (y.monotone v) (r l w).2
    have z : (S.filter fun m => Y j ≤ Y m ∧ Y m ≤ Y l ∧ F m = F i) =
        S.filter fun m => j ≤ m ∧ m ≤ l ∧ F m = F i := by
      ext m
      simp only [mem_filter,y.le_iff_le]
    rw [z,←mul_assoc] at b
    exact b
  exact le_of_eq (by field_simp)

lemma coordinates (inc : StrictMono x) (pos : ∀ i, 1 < x i) (N : ℕ) :
    let Y (i : ℕ) := log (x i) + (i:ℝ)/N * log (x N)
    StrictMono Y ∧ ∀ i ≤ N, 0 ≤ Y i ∧ Y i ≤ 2*log (x N) := by
  have z (i : ℕ) : 0 ≤ log (x i) := log_nonneg (by exact_mod_cast (pos i).le)
  have y : StrictMono (fun i => log (x i)) := fun i j h =>
    log_lt_log (by exact_mod_cast Nat.zero_lt_of_lt (pos i)) (by exact_mod_cast inc h)
  constructor
  · exact fun i j h => add_lt_add_of_lt_of_le (y h) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast h.le) (by positivity)) (z _))
  intro i h
  have v := mul_le_mul_of_nonneg_right
    (div_le_one_of_le₀ (show (i:ℝ)≤N by exact_mod_cast h) (by positivity)) (z N)
  exact ⟨add_nonneg (z i) (mul_nonneg (by positivity) (z N)),by
    linarith only [y.monotone h,v]⟩

theorem aggregate {A H D : ℝ} (a : 0<A) (h : 0≤H) (d : 0<D) (k : 1<K)
    (S : ℕ→Finset ℕ)
    (u : ∀ p∈K.primesLE, ((S p).card:ℝ) ≤ A*log p +
       4*H/D / ((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ)) :
    (∑ p∈K.primesLE, ((S p).card:ℝ)*((p:ℝ)-1)⁻¹) ≤
      2*A*(log K + log 4) + (4*H/D)*73 := by
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (sum_prime_log_div_le k.le) (show 0≤2*A by positivity))
    (mul_le_mul_of_nonneg_left (fee_sum K) (show 0≤4*H/D by positivity)))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p v
  have g := (Nat.mem_primesLE.mp v).2
  obtain ⟨f,y⟩ := charges g
  apply (mul_le_mul_of_nonneg_right (u p v) f.le).trans
  rw [add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left y (mul_nonneg a.le g.log_pos.le)).trans
    exact le_of_eq (by ring)
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

lemma combine {U H R A B D : ℝ} (e : D=584*exp B) (f : H≤exp B*(U+R))
    (v : R≤A+(4*H/D)*73) : R≤U+2*A := by
  have p := exp_pos B
  have t := mul_le_mul_of_nonneg_left f
    (show 0≤292/D by rw [e];positivity)
  have z : 292/D*(exp B*(U+R))=(U+R)/2 := by rw [e];field_simp;ring
  rw [z] at t
  have o : 292/D*H=(4*H/D)*73 := by ring
  rw [o] at t
  linarith only [t,v]

theorem core (c : H1) (w : H2) (v : 1<x 0) (inc : StrictMono x)
    (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    ∃ B : ℝ, 0<B ∧ ∃ R : ℝ, ∀ J : ℕ, ∃ N≥J, ∃ K : ℕ,
      1<K ∧ K≤N ∧ (N:ℝ)/(K*log K) ≤ B ∧
      (∑ p∈K.primesLE, (((range N).filter fun i => p∣x i).card:ℝ)*((p:ℝ)-1)⁻¹) ≤ R*log N := by
  obtain ⟨B,b,f⟩ := w x v inc st ok
  let D := 584*exp B
  have d : 0<D := by unfold D;positivity
  obtain ⟨A,a,t⟩ := f (2*D) (by positivity)
  refine ⟨B,b,1+8*A,fun J => ?_⟩
  obtain ⟨N,j,K,k,e,z,u⟩ := t (J+x 0+4)
  refine ⟨N,by omega,K,k,e,z,?_⟩
  have pos (i : ℕ) := v.trans_le (inc.monotone (Nat.zero_le i))
  have h : 0≤log (x N) := log_nonneg (by exact_mod_cast (pos N).le)
  let S := fun p => (range N).filter fun i => p∣x i
  obtain ⟨y,r⟩ := coordinates inc pos N
  have g (p : ℕ) (m : p ∈ K.primesLE) : ((S p).card:ℝ) ≤ A*log p +
      4*log (x N)/D/((Nat.nthRoot 4 (Nat.log 2 p) + 1 : ℕ):ℝ) := by
    obtain ⟨F,q,l⟩ := u p m
    have m₀ := compare_visits c h d (Nat.succ_pos _) (filter_subset _ _) y r q
    exact m₀.trans (add_le_add_left l _)
  have q := aggregate a h d k S g
  have m := (price inc pos st k N).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr z)
    (add_nonneg (log_nonneg (by exact_mod_cast v.le)) (sum_nonneg fun p t =>
      mul_nonneg (Nat.cast_nonneg _) (charges (Nat.mem_primesLE.mp t).2).1.le)))
  apply (combine rfl m q).trans
  have l₀ : log (x 0)≤log N := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt v)
    (by exact_mod_cast (by omega : x 0 ≤ N))
  have l₁ : log K≤log N := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt k) (by exact_mod_cast e)
  have l₂ : log 4≤log N := log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ N))
  linarith only [l₀,mul_le_mul_of_nonneg_left l₁ a.le,mul_le_mul_of_nonneg_left l₂ a.le]

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3.H3 := by
  intro c w x v inc st ok
  obtain ⟨B,b,R,t⟩ := core c w v inc st ok
  refine ⟨B,b,fun _ _ => ⟨1,by decide,R,fun J => ?_⟩⟩
  obtain ⟨N,j,K,k,e,z,h⟩ := t J
  refine ⟨N,j,K,k,e,z,?_⟩
  apply le_trans _ h
  exact sum_le_sum fun p g => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (charges (Nat.mem_primesLE.mp g).2).1.le

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1
