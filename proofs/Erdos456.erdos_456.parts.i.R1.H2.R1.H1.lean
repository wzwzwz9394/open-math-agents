import OMAReductions.R_Erdos456_erdos_456_parts_i_R1_H2_R1

/-! An elementary upper sieve by a second moment of Ramanujan sums. -/
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section
namespace Linear456

lemma count {a d : ℕ} (hd : 0 < d) (hc : d.Coprime a) (N : ℕ) :
    |(∑ n ∈ range N, if d ∣ n*a+1 then (d : ℝ) else 0) - N| ≤ (d : ℝ)^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < d
    · have u : (∑ n ∈ range N, if d ∣ n*a+1 then (d : ℝ) else 0) ≤ N * (d : ℝ) := by
        simpa using sum_le_sum (s := range N) (f := fun n => if d ∣ n*a+1 then (d : ℝ) else 0)
          (g := fun _ => (d : ℝ)) (fun i _ => by split <;> simp)
      have v : 0 ≤ (∑ n ∈ range N, if d ∣ n*a+1 then (d : ℝ) else 0) :=
        sum_nonneg fun _ _ => by split <;> simp
      have w : (N : ℝ) < d := by exact_mod_cast h
      have z : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [abs_le]
      constructor <;> nlinarith
    let k := N-d
    have hk : N = k+d := by unfold k; omega
    let F := fun i : ℕ => ((k+i)*a+1)%d
    have inj : Set.InjOn F (range d : Set ℕ) := by
      intro i hi j hj he
      have g : (k+i)*a+1 ≡ (k+j)*a+1 [MOD d] := he
      have t := Nat.ModEq.add_left_cancel' k
        (Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_right_cancel' 1 g))
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using t
    have im : (range d).image F = range d :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ hd))
        (card_image_of_injOn inj).ge
    have block : (∑ i ∈ range d, if d ∣ (k+i)*a+1 then (d : ℝ) else 0) = d := by
      have e := sum_image (f := fun i : ℕ => if i = 0 then (d : ℝ) else 0) inj
      rw [im] at e
      simpa [F, Nat.dvd_iff_mod_eq_zero, hd] using e.symm
    have prev := ih k (by omega)
    rw [hk, sum_range_add, block, Nat.cast_add, add_sub_add_right_eq_sub]
    exact prev

lemma invert (f g : ℕ → ℝ) (h : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n)
    (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.divisors, (μ (n/i) : ℝ) * g i = f n := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℝ) * g y)]
  exact sum_eq_iff_sum_mul_moebius_eq.mp h n hn

lemma diag {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (∑ e ∈ r.divisors, ∑ d ∈ q.divisors,
      (μ (r/e) : ℝ) * ((μ (q/d) : ℝ) * d.gcd e)) =
      if q = r then (q.totient : ℝ) else 0 := by
  have first (e : ℕ) :
      (∑ d ∈ q.divisors, (μ (q/d) : ℝ) * d.gcd e) =
      if q ∣ e then (q.totient : ℝ) else 0 := by
    apply invert (fun i => if i ∣ e then (i.totient : ℝ) else 0) (fun i => (i.gcd e : ℝ)) _ q hq
    intro n hn
    have eq : n.divisors.filter (· ∣ e) = (n.gcd e).divisors := by
      ext i
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hn.ne', (Nat.gcd_pos_of_pos_left e hn).ne']
    rw [← sum_filter, eq, ← Nat.cast_sum, Nat.sum_totient]
  simp_rw [← mul_sum, first]
  apply invert (fun i => if q = i then (q.totient : ℝ) else 0)
    (fun i => if q ∣ i then (q.totient : ℝ) else 0) _ r hr
  intro n hn
  simp [Nat.mem_divisors, hn.ne']

def W (q d : ℕ) : ℝ := (μ (q/d) : ℝ)
def B (q : ℕ) : ℝ := (μ q : ℝ) / q
def T (q x : ℕ) : ℝ := ∑ d ∈ q.divisors, W q d * (if d ∣ x then (d : ℝ) else 0)

lemma muBound (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)

lemma sumBound {s : Finset ℕ} {Q : ℕ} (hs : s.card ≤ Q) {f : ℕ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ s, f i ≤ b) : ∑ i ∈ s, f i ≤ Q*b := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb

lemma pairBound {a d e Q : ℕ} (hd : 0 < d) (he : 0 < e) (hdq : d ≤ Q) (heq : e ≤ Q)
    (hc : d.Coprime a) (hc' : e.Coprime a) (N : ℕ) :
    |(∑ n ∈ range N, (if d ∣ n*a+1 then (d : ℝ) else 0) *
      (if e ∣ n*a+1 then (e : ℝ) else 0)) - N * (d.gcd e : ℝ)| ≤ (Q : ℝ)^5 := by
  have hl := Nat.lcm_pos hd he
  have co : (d.lcm e).Coprime a :=
    Nat.Coprime.of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) (hc.mul_left hc')
  have eq (x : ℕ) : (if d ∣ x then (d : ℝ) else 0) * (if e ∣ x then (e : ℝ) else 0) =
      (if d.lcm e ∣ x then (d.lcm e : ℝ) else 0) * (d.gcd e : ℝ) := by
    simp only [Nat.lcm_dvd_iff]
    by_cases h : d ∣ x <;> by_cases j : e ∣ x <;> simp [h,j]
    exact_mod_cast (Nat.gcd_mul_lcm d e).symm.trans (Nat.mul_comm _ _)
  simp_rw [eq]
  rw [← sum_mul, ← sub_mul, abs_mul, Nat.abs_cast]
  have l : d.lcm e ≤ Q^2 := (Nat.le_of_dvd (Nat.mul_pos hd he)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans (by rw [sq]; gcongr)
  have g := (Nat.gcd_le_left e hd).trans hdq
  refine (mul_le_mul_of_nonneg_right (count hl co N) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast (show (d.lcm e)^2 * d.gcd e ≤ Q^5 from
    (Nat.mul_le_mul (Nat.pow_le_pow_left l 2) g).trans_eq (by ring))

lemma corr {a q r Q : ℕ} (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (hc : q.Coprime a) (hc' : r.Coprime a) (N : ℕ) :
    |(∑ n ∈ range N, T r (n*a+1) * T q (n*a+1)) -
      N * (if q = r then (q.totient : ℝ) else 0)| ≤ (Q : ℝ)^7 := by
  rw [← diag hq hr]
  unfold T
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [show (Q : ℝ)^7 = Q * ((Q : ℝ) * (Q : ℝ)^5) by ring]
  apply sumBound ((Nat.card_divisors_le_self r).trans hrQ) (by positivity)
  intro e he
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sumBound ((Nat.card_divisors_le_self q).trans hqQ) (by positivity)
  intro d hd
  have u := pairBound (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)
    ((Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)).trans hqQ)
    ((Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors he)).trans hrQ)
    (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors hd) hc)
    (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors he) hc') N
  have eq (x y : ℝ) : W r e * x * (W q d * y) = W r e * (W q d * (y*x)) := by ring
  simp_rw [eq, ← mul_sum]
  rw [show (N : ℝ) * ((μ (r/e) : ℝ) * ((μ (q/d) : ℝ) * d.gcd e)) =
    W r e * (W q d * (N * (d.gcd e : ℝ))) by unfold W; ring, ← mul_sub, ← mul_sub,
    abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (muBound _)).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (muBound _)).trans u)

def S (a Q : ℕ) := (Icc 1 Q).filter fun q => Squarefree q ∧ q.Coprime a
def G (a Q : ℕ) : ℝ := ∑ q ∈ S a Q, (q : ℝ)⁻¹
def V (a Q x : ℕ) : ℝ := ∑ q ∈ S a Q, B q * T q x

lemma spec {a Q q : ℕ} (h : q ∈ S a Q) :
    0 < q ∧ q ≤ Q ∧ Squarefree q ∧ q.Coprime a := by
  simp [S] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

lemma size (a Q : ℕ) : (S a Q).card ≤ Q := by
  simpa [S] using (card_filter_le (Icc 1 Q) (fun q => Squarefree q ∧ q.Coprime a))

lemma coeff {q : ℕ} (hq : 0 < q) : |B q| ≤ (q : ℝ)⁻¹ := by
  rw [B, abs_div, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right (muBound _) (by positivity)

lemma unitB {q : ℕ} (hq : 0 < q) : |B q| ≤ 1 :=
  (coeff hq).trans (inv_le_one_of_one_le₀ (by exact_mod_cast hq))

lemma moment (a Q N : ℕ) :
    ∑ n ∈ range N, V a Q (n*a+1)^2 ≤ N * G a Q + (Q : ℝ)^9 := by
  unfold V G
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm, show (Q : ℝ)^9 = Q * ((Q : ℝ) * (Q : ℝ)^7) by ring, ← sub_le_iff_le_add']
  -- bound each row
  rw [← sum_sub_distrib]
  apply sumBound (size a Q) (by positivity)
  intro r hr
  obtain ⟨rp,rl,_,rc⟩ := spec hr
  rw [sum_comm]
  have row : (N : ℝ) * (r : ℝ)⁻¹ =
      ∑ q ∈ S a Q, if q = r then (N : ℝ) * (r : ℝ)⁻¹ else 0 := by simp [hr]
  rw [row, ← sum_sub_distrib]
  apply sumBound (size a Q) (by positivity)
  intro q hq
  obtain ⟨qp,ql,_,qc⟩ := spec hq
  have u := corr qp rp ql rl qc rc N
  have eq (x y : ℝ) : B r * x * (B q * y) = (B r * B q) * (x*y) := by ring
  simp_rw [eq, ← mul_sum]
  have hmain : B r * B q * (N * (if q = r then (q.totient : ℝ) else 0)) ≤
      if q = r then (N : ℝ) * (r : ℝ)⁻¹ else 0 := by
    by_cases h : q = r
    · subst q
      simp only [if_true]
      have t : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
      calc
        _ ≤ |B r| * |B r| * ((N : ℝ) * r.totient) := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
        _ ≤ (r : ℝ)⁻¹ * (r : ℝ)⁻¹ * ((N : ℝ) * r) := by gcongr <;> exact coeff rp
        _ = _ := by have : (r : ℝ) ≠ 0 := by positivity
                    field_simp
    · simp [h]
  refine (sub_le_sub_left hmain _).trans ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (unitB rp) (abs_nonneg _) (unitB qp))).trans u

lemma harmonic (k : ℕ) : (k : ℝ) ≤ 2 * ∑ n ∈ Icc 1 (2^k : ℕ), (n : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let b := 2^k
    have hb : 0 < b := by unfold b; positivity
    have e : Icc 1 (2^(k+1) : ℕ) = Icc 1 b ∪ Ioc b (b*2) := by
      rw [pow_succ]
      change Icc 1 (b*2) = _
      ext i
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    have dis : Disjoint (Icc 1 b) (Ioc b (b*2)) := by
      simp only [disjoint_left, mem_Icc, mem_Ioc]
      omega
    have u : (1 : ℝ) ≤ 2 * ∑ n ∈ Ioc b (b*2), (n : ℝ)⁻¹ := by
      have z : (b : ℝ) ≠ 0 := by positivity
      calc
        _ = 2 * ∑ _n ∈ Ioc b (b*2), ((b : ℝ)*2)⁻¹ := by
          rw [sum_const, Nat.card_Ioc, show b*2-b = b by omega, nsmul_eq_mul]
          field_simp
        _ ≤ _ := by
          gcongr 2 * ∑ _ ∈ _, ?_ with n hn
          obtain ⟨l,r⟩ := mem_Ioc.mp hn
          have : 0 < n := by omega
          simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n) (show (n : ℝ) ≤ b*2 by exact_mod_cast r)
    rw [e, sum_union dis, mul_add, Nat.cast_succ]
    exact add_le_add ih u

lemma squares (L : ℕ) : (∑ n ∈ Icc 1 L, ((n : ℝ)⁻¹)^2) ≤ 2 := by
  suffices (∑ n ∈ Icc 1 L, ((n : ℝ)⁻¹)^2) ≤ 2 - 2 / ((L : ℝ)+1) by
    exact this.trans (sub_le_self _ (by positivity))
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    nlinarith

lemma cover {α : Type} [Nonempty α] (s : Finset ℕ) (t : Finset α) (p : α → ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (h : ∀ n ∈ s, ∃ i ∈ t, p i = n) :
    ∑ n ∈ s, f n ≤ ∑ i ∈ t, f (p i) := by
  choose! g hg he using h
  have hi : Set.InjOn g s := fun i hi j hj e => (he i hi).symm.trans ((congrArg p e).trans (he j hj))
  calc
    _ = ∑ i ∈ s.image g, f (p i) := by
      rw [sum_image hi]
      exact sum_congr rfl fun i hi => by rw [he i hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg) (fun _ _ _ => hf _)

def A (a : ℕ) : ℝ := ∑ d ∈ a.divisors, (d : ℝ)⁻¹

lemma lower {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (k : ℝ) ≤ 4 * A a * G a (2^k) := by
  let Q := 2^k
  have h := cover (Icc 1 Q) ((Icc 1 Q) ×ˢ (a.divisors ×ˢ S a Q))
    (fun i => i.1^2 * (i.2.1 * i.2.2)) (fun n => (n : ℝ)⁻¹) (fun _ => by positivity)
  have u : (∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹) ≤
      (∑ b ∈ Icc 1 Q, ((b : ℝ)⁻¹)^2) * (A a * G a Q) := by
    refine (h ?_).trans_eq ?_
    · intro n hn
      obtain ⟨hp,hl⟩ := mem_Icc.mp hn
      obtain ⟨m,b,hm,hb,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos hp
      subst n
      have ml : m ≤ Q := (Nat.le_mul_of_pos_left m (by positivity : 0 < b^2)).trans hl
      have bl : b ≤ Q := (Nat.le_of_dvd (by positivity : 0 < b^2*m)
        (dvd_mul_of_dvd_left (dvd_pow_self b (by decide : 2 ≠ 0)) m)).trans hl
      have dvd := Nat.gcd_dvd_left m a
      have dp : 0 < m / m.gcd a := Nat.div_pos (Nat.le_of_dvd hm dvd) (Nat.gcd_pos_of_pos_left a hm)
      refine ⟨(b,m.gcd a,m / m.gcd a), mem_product.mpr ⟨mem_Icc.mpr ⟨hb,bl⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m a,ha.ne'⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨dp,(Nat.div_le_self _ _).trans ml⟩,
          sf.squarefree_of_dvd (Nat.div_dvd_of_dvd dvd), Nat.coprime_div_gcd_of_squarefree sf ha.ne'⟩⟩⟩, ?_⟩
      simp [Nat.mul_div_cancel' dvd]
    · unfold A G
      rw [sum_mul]
      simp only [sum_product, Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow]
      apply sum_congr rfl
      intro b _
      rw [sum_mul, mul_sum]
      simp only [mul_sum]
  have v : 0 ≤ A a * G a Q := by unfold A G; positivity
  apply (harmonic k).trans
  change 2 * (∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹) ≤ _
  change _ ≤ 4 * A a * G a Q
  linarith [mul_le_mul_of_nonneg_right (squares Q) v, show G a (2^k) = G a Q from rfl]

lemma average (L : ℕ) : ∑ a ∈ Icc 1 L, A a ≤ 2 * (L : ℝ) := by
  have row (a : ℕ) (ha : a ∈ Icc 1 L) :
      A a = ∑ d ∈ Icc 1 L, if d ∣ a then (d : ℝ)⁻¹ else 0 := by
    rw [← sum_filter]
    obtain ⟨ap,al⟩ := mem_Icc.mp ha
    have e : (Icc 1 L).filter (· ∣ a) = a.divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 ap,
        (Nat.le_of_dvd ap h.1).trans al⟩,h.1⟩⟩
    rw [e]; rfl
  rw [sum_congr rfl row, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (squares L) (Nat.cast_nonneg L))
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  have dp : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  have h := cover ((Icc 1 L).filter (d ∣ ·)) (Icc 1 (L/d)) (d * ·)
    (fun _ => (d : ℝ)⁻¹) (fun _ => by positivity)
  refine (h ?_).trans ?_
  · intro n hn
    obtain ⟨hn,dvd⟩ := mem_filter.mp hn
    obtain ⟨np,nl⟩ := mem_Icc.mp hn
    exact ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd np dvd) dp,
      Nat.div_le_div_right nl⟩,Nat.mul_div_cancel' dvd⟩
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have u : (↑(L/d) : ℝ) * d ≤ L := by exact_mod_cast Nat.div_mul_le_self L d
  have z : (d : ℝ) > 0 := by positivity
  field_simp
  nlinarith

lemma atPrime {a Q p : ℕ} (hp : p.Prime) (h : Q < p) : V a Q p = G a Q := by
  apply sum_congr rfl
  intro q hq
  obtain ⟨qp,ql,sf,_⟩ := spec hq
  have e : T q p = (μ q : ℝ) := by
    unfold T
    rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,qp.ne'⟩)]
    · simp [W]
    intro d hd ne
    have dl := (Nat.le_of_dvd qp (Nat.dvd_of_mem_divisors hd)).trans ql
    have nd : ¬ d ∣ p := fun g => ne ((Nat.dvd_prime hp).mp g |>.resolve_right (by omega))
    simp [nd]
  have v : |(μ q : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree sf
  have z : (μ q : ℝ) * (μ q : ℝ) = 1 := by rw [← sq, ← sq_abs, v, one_pow]
  rw [e,B, div_mul_eq_mul_div,z,one_div]

def P (a N : ℕ) := ((range N).filter fun n => (n*a+1).Prime).card

lemma estimate {a Q N : ℕ} (ha : 0 < a) (hq : 1 ≤ Q) (hn : Q^9 ≤ N) :
    (P a N : ℝ) * G a Q ≤ 3 * N := by
  have gl : 1 ≤ G a Q := by
    have h : 1 ∈ S a Q := by simp [S,hq]
    simpa [G] using (single_le_sum (f := fun q : ℕ => (q : ℝ)⁻¹) (fun _ _ => by positivity) h)
  have gu : G a Q ≤ Q := by
    simpa [G] using sumBound (size a Q) (f := fun q => (q : ℝ)⁻¹) (b := 1) zero_le_one
      (fun q h => inv_le_one_of_one_le₀ (by exact_mod_cast (spec h).1))
  have u : (P a N : ℝ) * G a Q ^2 ≤
      (∑ n ∈ range N, V a Q (n*a+1)^2) + Q * G a Q ^2 := by
    let F := fun n : ℕ => if n < Q then G a Q ^2 else 0
    have t : ∑ n ∈ range N, F n ≤ Q * G a Q ^2 := by
      unfold F
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card (show (range N).filter (· < Q) ⊆ range Q from
        fun i hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range _)
    refine le_trans ?_ (add_le_add le_rfl t)
    rw [← sum_add_distrib, P, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => add_nonneg (sq_nonneg _) (show 0 ≤ F n by unfold F; split <;> positivity)))
    intro n hn'
    unfold F
    split
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · have hl := Nat.le_mul_of_pos_right n ha
      rw [atPrime (mem_filter.mp hn').2 (by omega), add_zero]
  have h9 : (Q : ℝ)^9 ≤ N := by exact_mod_cast hn
  have h2 : (Q : ℝ)^2 ≤ N := by exact_mod_cast (Nat.pow_le_pow_right hq (by decide : 2 ≤ 9)).trans hn
  have h3 : (Q : ℝ)*G a Q ≤ N := (mul_le_mul_of_nonneg_left gu (Nat.cast_nonneg _)).trans (by rwa [← sq])
  apply le_of_mul_le_mul_right _ (show 0 < G a Q by linarith)
  have v := moment a Q N
  nlinarith only [u,v,h9,mul_le_mul_of_nonneg_left gl (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ G a Q by linarith)]

lemma total (L k N : ℕ) (hn : (2^k)^9 ≤ N) :
    k * (∑ a ∈ Icc 1 L, P a N) ≤ 24 * N * L := by
  suffices (k : ℝ) * (∑ a ∈ Icc 1 L, (P a N : ℝ)) ≤ 24 * N * L by exact_mod_cast this
  calc
    _ ≤ ∑ a ∈ Icc 1 L, 12 * (N : ℝ) * A a := by
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      have ap : 0 < a := (mem_Icc.mp ha).1
      have v := estimate ap (show 0 < (2 : ℕ)^k by positivity) hn
      have z : 0 ≤ A a := by unfold A; positivity
      linarith only [mul_le_mul_of_nonneg_right (lower ap k) (Nat.cast_nonneg (P a N)),
        mul_le_mul_of_nonneg_left v z]
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (average L) (show 0 ≤ 12 * (N : ℝ) by positivity)]

end Linear456

open Linear456 in
theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R1_H2_R1.H1 := by
  intro M hM
  refine ⟨216*M, by omega, 2^9, ?_⟩
  intro N hN
  let k := Nat.log 2 N / 9
  let L := Nat.log 2 N / (216*M)
  have hk : 0 < k := by
    have h := Nat.log_mono_right (b := 2) hN
    rw [Nat.log_pow (by decide)] at h
    unfold k
    omega
  have hl : 24 * M * L ≤ k := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr
    rw [show 24*M*L*9 = L*(216*M) by ring]
    exact Nat.div_mul_le_self _ _
  have hn : (2^k)^9 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
  change M * (∑ a ∈ Icc 1 L, P a N) ≤ N
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← mul_assoc, mul_comm k, mul_assoc]
  exact (Nat.mul_le_mul_left M (total L k N hn)).trans
    (by rw [show M*(24*N*L) = 24*M*L*N by ring]; exact Nat.mul_le_mul_right N hl)
