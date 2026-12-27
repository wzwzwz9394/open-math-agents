import OMAReductions.R_oeis_a386424_R1

/-!
# A386424, twice an odd square

Credit: @para1lel. Following @JeremyDevs and @Value-DD (#129237), with the
quotient observation of @William7743 (receipt 77330). The bounds adapt our
#271943 and #276023. Reconstruction adapts #270161 and #269578.

Write 3σ(w²)=K w² and w=ht, retaining in h the entire 3-part and every
repeated prime power. For C=3σ(h²), N=Kh², the number of primes in t is at
most ω(C)+v₃(N). Recover t from h and K by iterating the radical of the
reduced numerator of Cσ(x²)/N. Any missing part s at a fixed point would
satisfy s² ∣ σ(s²), impossible for squarefree s>1 prime to 3.

At fixed h there are only finitely many K to try. At fixed support the
reciprocal approximation bounds w itself. If 3 divides w, the valuation of
σ away from 3 determines the exponent, with a cubic bound from LTE. If 3
does not divide w the Euler product requires at least 1606 distinct primes.
Both uniform exclusions remain open.
-/

namespace OMA.R_oeis_a386424_R1_H2_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 550000 in
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]

set_option maxHeartbeats 550000 in
private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

set_option maxHeartbeats 550000 in
private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
set_option maxHeartbeats 550000 in
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

set_option maxHeartbeats 550000 in
private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega

set_option maxHeartbeats 550000 in
private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h

set_option maxHeartbeats 550000 in
private lemma rational_force {a b x y k U K : ℕ} (ha : 0 < a) (ho : Odd a) (he : 3*b=K*a)
    (hK : 0<K) (hy : 0 < y) (hd : y ∣ a*b) (hden : (K*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0<b := by have := Nat.mul_pos hK ha;omega
  have hex : (a:ℚ)/b = 3/K := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact_mod_cast he.symm
  rw [hex] at hgap
  have hs : |(K:ℚ)*x-3*y| < 1 := by
    rw [show (K:ℚ)*x-3*y=((x:ℚ)/y-3/K)*(K*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<K*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : K*x < 3*y+1 := by exact_mod_cast (show (K:ℚ)*x<3*y+1 by linarith)
  have h₂ : 3*y < K*x+1 := by exact_mod_cast (show (3:ℚ)*y<K*x+1 by linarith)
  have hxy : 3*y=K*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left 3 hd
    rw [hxy,mul_left_comm 3,he,mul_left_comm a] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hK).mp hd')
  have hmatch : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<3 by decide)
    rw [mul_left_comm 3 a,hxy,mul_left_comm 3 x,he];ring
  exact (hord hx).2 hmatch ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < K*k+1)).trans hden

set_option maxHeartbeats 550000 in
private lemma rational_bound {m K : ℕ} (hm : Odd m) (hK : 0 < K) (he : 3*sigma 1 m=K*m) :
    sigma 1 m ≤ (K*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hm.pos hm
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine rational_force hm.pos hm he hK hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))

set_option maxHeartbeats 550000 in
private lemma multiplier_limit {m K : ℕ} (hm : 0 < m) (he : 3*sigma 1 m = K * m) :
    K ≤ 3*(m.primeFactors.card+1) := by
  have hcard (s : Finset ℕ) (hs : s ⊆ m.primeFactors) (p : ℕ) (hp : p ∈ s)
      (hle : ∀ q ∈ s, q ≤ p) : s.card + 1 ≤ p := by
    have hp2 := (Nat.prime_of_mem_primeFactors (hs hp)).two_le
    have hsub : s ⊆ Icc 2 p := fun q hq =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (hs hq)).two_le, hle q hq⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  have bound (s : Finset ℕ) (hs : s ⊆ m.primeFactors) :
      (∏ p ∈ s, ∑ i ∈ range (m.factorization p + 1), p ^ i) ≤
        (s.card + 1) * ∏ p ∈ s, p ^ m.factorization p := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert p s hlt ih =>
      have hp : p ∉ s := fun h => (hlt p h).false
      have hc := hcard _ hs p (mem_insert_self _ _) (by
        intro q hq
        rcases mem_insert.mp hq with rfl | h
        · exact le_rfl
        · exact (hlt q h).le)
      rw [card_insert_of_notMem hp] at hc
      have hg : (∑ i ∈ range (m.factorization p), p ^ i) * (s.card + 1) ≤
          p ^ m.factorization p := by
        refine (Nat.mul_le_mul_left _ (show s.card + 1 ≤ p - 1 by omega)).trans ?_
        rw [geom_sum_mul_of_one_le (show 1 ≤ p by omega)]
        exact Nat.sub_le _ _
      rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
      refine (Nat.mul_le_mul_left _ (ih ((subset_insert _ _).trans hs))).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [sum_range_succ, add_mul, add_one_mul, add_comm ((s.card + 1) * _),
        mul_comm (s.card + 1)]
      exact Nat.add_le_add_right hg _
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [← he, mul_assoc 3 (m.primeFactors.card+1), sigma_one_apply, Nat.sum_divisors hm.ne']
  apply Nat.mul_le_mul_left
  simpa only [← Nat.prod_primeFactors_pow_factorization hm.ne'] using
    bound m.primeFactors (Subset.refl _)

-- Adapted from the quotient argument of @William7743 (LTS receipt 77330),
-- building on @Value-DD's R1 (#129237) for @JeremyDevs's A386424 statement.
set_option maxHeartbeats 550000 in
private lemma double_extract {w : ℕ} (hw : 1 < w) (ho : Odd w)
    (he : OMA.S_oeis_a386424.pp (sigma 1 (2 * w ^ 2)) = OMA.S_oeis_a386424.pp (2 * w ^ 2)) :
    ∃ K : ℕ, 5 ≤ K ∧ Odd K ∧ Squarefree K ∧ K.Coprime w ∧ 3 * sigma 1 (w ^ 2) = K * w ^ 2 := by
  have hw2 : 1 < w ^ 2 := one_lt_pow₀ hw two_ne_zero
  have hw0 : w ^ 2 ≠ 0 := (zero_lt_one.trans hw2).ne'
  have hc : Nat.Coprime 2 (w ^ 2) := Nat.coprime_two_left.mpr ho.pow
  have hpp : OMA.S_oeis_a386424.pp (2 * w ^ 2) = w ^ 2 := by
    have hx : 2 * w ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hw0
    have h2 : (2 * w ^ 2).factorization 2 = 1 := by
      rw [Nat.factorization_mul two_ne_zero hw0, Finsupp.add_apply,
        Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hc), add_zero]
    have hs : (2 * w ^ 2).primeFactors.filter (fun p => ¬ 2 ≤ (2 * w ^ 2).factorization p) =
        {2} := by
      ext p
      rw [mem_filter, Nat.mem_primeFactors, mem_singleton]
      constructor
      · rintro ⟨⟨hp, hd, _⟩, hlow⟩
        rcases hp.dvd_mul.mp hd with h | h
        · exact ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
        · exact (hlow ((hp.pow_dvd_iff_le_factorization hx).mp
            ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).mul_left 2))).elim
      · rintro rfl
        exact ⟨⟨Nat.prime_two, Nat.dvd_mul_right _ _, hx⟩, by simp [h2]⟩
    have h := prod_filter_not_mul_prod_filter (2 * w ^ 2).primeFactors
      (fun p => 2 ≤ (2 * w ^ 2).factorization p) (fun p => p ^ (2 * w ^ 2).factorization p)
    rw [hs, prod_singleton, h2, pow_one, ← Nat.prod_primeFactors_pow_factorization hx] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hsigma : sigma 1 2 = 3 := by
    rw [sigma_one_apply, Nat.prime_two.divisors]
    norm_num
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hsigma, hpp] at he
  let n := 3 * sigma 1 (w ^ 2)
  have hlt : 3 * w ^ 2 < n := by
    apply Nat.mul_lt_mul_of_pos_left _ (by decide : 0 < 3)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h := single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hw2)
    omega
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt hlt).ne'
  have hodd : Odd n := by
    apply (by decide : Odd (3 : ℕ)).mul
    rw [sigma_one_apply, Nat.odd_iff, sum_nat_mod]
    have hd : ∀ d ∈ (w ^ 2).divisors, d % 2 = 1 := fun _ h =>
      Nat.odd_iff.mp (ho.pow.of_dvd_nat (Nat.mem_divisors.mp h).1)
    rw [sum_congr rfl hd, sum_const, smul_eq_mul, mul_one, Nat.card_divisors hw0, prod_nat_mod]
    have hf : ∀ p ∈ (w ^ 2).primeFactors, ((w ^ 2).factorization p + 1) % 2 = 1 := by
      intro p _
      simp [Nat.factorization_pow, Nat.add_mod]
    rw [prod_congr rfl hf, prod_const_one]
    norm_num
  let S := n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p)
  let K := ∏ p ∈ S, p
  have hp : ∀ p ∈ S, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hmul : n = K * w ^ 2 := by
    have hK : K = ∏ p ∈ S, p ^ n.factorization p := by
      refine prod_congr rfl fun p h => ?_
      obtain ⟨hmem, hlow⟩ := mem_filter.mp h
      have hpos := (hp p h).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)
      rw [show n.factorization p = 1 by omega, pow_one]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ = K * OMA.S_oeis_a386424.pp n := by
        rw [hK]
        exact (prod_filter_not_mul_prod_filter n.primeFactors (fun p => 2 ≤ n.factorization p)
          (fun p => p ^ n.factorization p)).symm
      _ = K * w ^ 2 := congrArg (K * ·) he
  have hko : Odd K := hodd.of_dvd_nat ⟨_, hmul⟩
  refine ⟨K, ?_, hko, ?_, ?_, hmul⟩
  · have hk : 3 < K := by
      by_contra! hk
      have h := Nat.mul_le_mul_right (w ^ 2) hk
      rw [← hmul] at h
      exact hlt.not_ge h
    rw [Nat.odd_iff] at hko
    omega
  · refine squarefree_prod_of_pairwise_isCoprime (fun p h q k hne => ?_)
      (fun p h => (hp p h).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne)
  · refine Nat.coprime_prod_left_iff.mpr fun p h => (hp p h).coprime_iff_not_dvd.mpr ?_
    intro hd
    apply (mem_filter.mp h).2
    apply ((hp p h).pow_dvd_iff_le_factorization hn).mp
    rw [hmul]
    exact (pow_dvd_pow_of_dvd hd 2).mul_left K

set_option maxHeartbeats 550000 in
private lemma geom_cube_size {p e : ℕ} (hp : 5 ≤ p) (he : 2 ≤ e) :
    (e + 1)^3 ≤ ∑ i ∈ range (e + 1), p^i := by
  induction e, he using Nat.le_induction with
  | base =>
    norm_num [sum_range_succ]
    nlinarith
  | succ e he ih =>
    rw [geom_sum_succ]
    calc
      (e + 1 + 1)^3 ≤ 5 * (e + 1)^3 := by
        have h := Nat.pow_le_pow_left (show 2 * (e + 1 + 1) ≤ 3 * (e + 1) by omega) 3
        nlinarith
      _ ≤ p * ∑ i ∈ range (e + 1), p^i := Nat.mul_le_mul hp ih
      _ ≤ _ := Nat.le_add_right _ _

set_option maxHeartbeats 550000 in
private lemma geom_cube {p e : ℕ} (hp : 5 ≤ p) (hc : ¬ 3 ∣ p) (he : Even e ∨ p % 3 = 1) :
    (3^((∑ i ∈ range (e + 1), p^i : ℕ).factorization 3))^3 ≤ ∑ i ∈ range (e + 1), p^i := by
  have hs : 0 < ∑ i ∈ range (e + 1), p^i := by
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  by_cases hd : 3 ∣ ∑ i ∈ range (e + 1), p^i
  · have hp1 : 1 ≤ p := by omega
    have hm : p % 3 = 1 := by
      by_contra hn
      obtain ⟨k, hk⟩ := (he.resolve_right hn).two_dvd
      have h2 : p ≡ 2 [MOD 3] := by
        rw [Nat.dvd_iff_mod_eq_zero] at hc
        show p % 3 = 2 % 3
        omega
      have hsq : p^2 ≡ 1 [MOD 3] := (h2.pow 2).trans (by decide)
      have hpow : p^(e + 1) ≡ p [MOD 3] := by
        rw [hk, pow_succ, pow_mul]
        simpa only [one_pow, one_mul] using (hsq.pow k).mul_right p
      have hdiv := Nat.dvd_mul_right_of_dvd hd (p - 1)
      rw [geom_sum_mul_of_one_le hp1] at hdiv
      have hmod := (Nat.modEq_iff_dvd' (Nat.one_le_pow (e + 1) p (by omega))).mpr hdiv
      exact hn (hmod.trans hpow).symm
    have hd1 : 3 ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).mp (show 1 ≡ p [MOD 3] from hm.symm)
    have hval := padicValNat.pow_sub_pow (show Odd 3 from ⟨1, rfl⟩) (show 1 < p by omega)
      hd1 hc (Nat.succ_ne_zero e)
    rw [one_pow, ← geom_sum_mul_of_one_le hp1, ← Nat.factorization_def _ Nat.prime_three,
      Nat.factorization_mul hs.ne' (by omega), Finsupp.add_apply,
      ← Nat.factorization_def _ Nat.prime_three, ← Nat.factorization_def _ Nat.prime_three,
      add_comm _ ((p - 1).factorization 3)] at hval
    rw [Nat.add_left_cancel hval]
    by_cases he2 : 2 ≤ e
    · exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos e) (Nat.ordProj_dvd _ 3)) 3).trans
        (geom_cube_size hp he2)
    · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ e + 1 by omega), pow_zero, one_pow]
      exact hs
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, one_pow]
    exact hs

-- Adapted from our A061652 proof #271943. All exponents in the cofactor
-- square are even, so every geometric block satisfies the cube bound.
set_option maxHeartbeats 550000 in
private lemma ternary_cube {t : ℕ} (ho : Odd t) (h3 : ¬ 3 ∣ t) :
    (3^((sigma 1 (t^2)).factorization 3))^3 ≤ sigma 1 (t^2) := by
  let f (p : ℕ) := ∑ i ∈ range ((t^2).factorization p + 1), p^i
  have hf (p : ℕ) (_ : p ∈ (t^2).primeFactors) : f p ≠ 0 := by
    unfold f
    rw [geom_sum_succ]
    exact Nat.succ_ne_zero _
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero 2 ho.pos.ne'), Nat.factorization_prod hf,
    Finsupp.finsetSum_apply, ← prod_pow_eq_pow_sum, ← prod_pow]
  refine prod_le_prod' fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := hp'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  have hodd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
  have hp3 : ¬ 3 ∣ p := fun h => h3 (h.trans hd)
  have hp2 := hp'.two_le
  have he : Even ((t^2).factorization p) := by
    rw [Nat.factorization_pow, two_smul, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  exact geom_cube (by omega : 5 ≤ p) hp3 (Or.inl he)

-- A386424 by @JeremyDevs, parent reduction by @Value-DD (#129237).
-- The quotient from @William7743 (receipt 77330) contributes no factor of three.
set_option maxHeartbeats 550000 in
private lemma recover_three {w K : ℕ} (hw : 0 < w) (ho : Odd w) (h3 : 3 ∣ w)
    (hc : K.Coprime w) (he : 3*sigma 1 (w^2) = K*w^2) :
    ∃ t : ℕ, 0 < t ∧ Odd t ∧ ¬ 3 ∣ t ∧
      (let a := (sigma 1 (t^2)).factorization 3
       Odd a ∧ w^2 = 3^(a+1)*t^2 ∧ (3^a)^3 ≤ sigma 1 (t^2)) := by
  let b := w.factorization 3
  let t := ordCompl[3] w
  have hw' : 3^b*t = w := Nat.ordProj_mul_ordCompl_eq_self w 3
  have ht : 0 < t := Nat.ordCompl_pos 3 hw.ne'
  have hto : Odd t := ho.of_dvd_nat (hw' ▸ dvd_mul_left t (3^b))
  have hct : Nat.Coprime 3 t := Nat.coprime_ordCompl Nat.prime_three hw.ne'
  have ht3 := Nat.prime_three.coprime_iff_not_dvd.mp hct
  have hk3 := Nat.prime_three.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left h3)
  have hk : K ≠ 0 := by omega
  have hw2 : w^2 = 3^(2*b)*t^2 := by
    rw [mul_comm 2 b, pow_mul, ← mul_pow, hw']
  have hg : ¬ 3 ∣ sigma 1 (3^(2*b)) := by
    rw [sigma_one_apply_prime_pow Nat.prime_three, geom_sum_succ]
    omega
  rw [hw2, isMultiplicative_sigma.map_mul_of_coprime ((hct.pow_right 2).pow_left (2*b))] at he
  have hv := congrArg (fun n : ℕ => n.factorization 3) he
  have hs := (sigma_pos 1 (3^(2*b)) (by positivity)).ne'
  have hu := (sigma_pos 1 (t^2) (by positivity)).ne'
  rw [Nat.factorization_mul (by decide : 3 ≠ 0) (mul_ne_zero hs hu),
    Nat.factorization_mul hs hu, Nat.factorization_mul hk (by positivity),
    Nat.factorization_mul (by positivity : 3^(2*b) ≠ 0) (by positivity : t^2 ≠ 0),
    Nat.prime_three.factorization_pow] at hv
  simp only [Finsupp.add_apply, Nat.prime_three.factorization_self, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hg, Nat.factorization_eq_zero_of_not_dvd hk3,
    Nat.factorization_eq_zero_of_not_dvd (Nat.prime_three.coprime_iff_not_dvd.mp (hct.pow_right 2)),
    zero_add, add_zero] at hv
  refine ⟨t, ht, hto, ht3, ?_, ?_, ternary_cube hto ht3⟩
  · rw [Nat.odd_iff]
    omega
  · rw [add_comm _ 1, hv, hw2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega


set_option maxHeartbeats 550000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

set_option maxHeartbeats 550000 in
private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega


set_option maxHeartbeats 550000 in
private lemma terminal {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hd : s^2 ∣ sigma 1 (s^2)) : s = 1 := by
  have hprod : sigma 1 (s^2) = ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    have h := phi_product s.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [hprod] at hd
  have h1 (p) (hp : p ∈ s.primeFactors) : p%3=1 := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn := mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr ((dvd_pow hpd two_ne_zero).trans hd))
    rw [Nat.coprime_prod_right_iff] at hn
    push Not at hn
    obtain ⟨q,_,hq⟩ := hn
    exact (cyclotomic_prime_mod_three (Nat.prime_of_mem_primeFactors hp)
      (not_not.mp (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq))).resolve_left
        (fun he => h3 (he ▸ hpd))
  have hv : 3^s.primeFactors.card ∣ ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1 p hp]
  have hle := (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right 2).mul_dvd_of_dvd_of_dvd hv hd
  by_contra hn
  have hne := Nat.nonempty_primeFactors.mpr (show 1<s by have := hs.ne_zero;omega)
  have hlt : ∏ p ∈ s.primeFactors, (p^2+p+1) < ∏ p ∈ s.primeFactors, 3*p^2 := by
    refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => ?_) hne
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.prod_primeFactors_of_squarefree hs] at hlt
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) hle)

-- Keep the full 3-part, even if 3 occurs only once in the root.
set_option maxHeartbeats 550000 in
private lemma split_core {w : ℕ} (hw : 0<w) :
    ∃ h t : ℕ, 0<h ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ w=h*t ∧
      ∀ q ∈ h.primeFactors, q=3 ∨ q^2 ∣ h := by
  let S := w.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q^2 ∣ w
  obtain ⟨h,he⟩ : (∏ q ∈ S, q) ∣ w :=
    (prod_dvd_prod_of_subset S w.primeFactors (fun q => q)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w)
  have hd : h ∣ w := ⟨_, he.trans (mul_comm _ _)⟩
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨_, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (dvd_prod_of_mem (fun p => p) hq) hqh
  refine ⟨h,_,Nat.pos_of_dvd_of_pos hd hw,?_,?_,hco,he.trans (mul_comm _ _),?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p h q k hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne))
      (fun p h => (hp p h).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun q hq => (Nat.coprime_primes Nat.prime_three (hp q hq)).mpr (mem_filter.mp hq).2.1.symm
  intro q hq
  obtain ⟨hpr,hqh,_⟩ := Nat.mem_primeFactors.mp hq
  have hqt := hco.of_dvd_left hqh
  refine or_iff_not_imp_left.mpr fun hne => ?_
  apply (hqt.pow_left 2).dvd_of_dvd_mul_left
  rw [← he]
  by_contra hn
  have hqs : q ∈ S := mem_filter.mpr ⟨hpr.mem_primeFactors (hqh.trans hd) hw.ne',hne,hn⟩
  exact hpr.coprime_iff_not_dvd.mp hqt (dvd_prod_of_mem (fun p => p) hqs)

set_option maxHeartbeats 550000 in
private lemma core_limit {K w h t : ℕ} (hw : 0<w) (hh : 0<h) (ht : 0<t)
    (hs : Squarefree K) (he : 3*sigma 1 (w^2)=K*w^2) (hw' : w=h*t)
    (ha : t.primeFactors.card ≤ (3*sigma 1 (h^2)).primeFactors.card + (K*h^2).factorization 3) :
    K ≤ 3*(h.primeFactors.card+(3*sigma 1 (h^2)).primeFactors.card+2*h.factorization 3+2) := by
  have hlim := multiplier_limit (show 0<w^2 by positivity) he
  rw [Nat.primeFactors_pow _ two_ne_zero,hw',Nat.primeFactors_mul hh.ne' ht.ne'] at hlim
  have hcard := card_union_le h.primeFactors t.primeFactors
  have hk := (Nat.squarefree_iff_factorization_le_one hs.ne_zero).mp hs 3
  rw [Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 hh.ne'),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ha
  omega

set_option maxHeartbeats 550000 in
private lemma no_three {K w : ℕ} (h3 : ¬3 ∣ w) (hk : 5≤K) (hko : Odd K) (hks : Squarefree K)
    (hc : K.Coprime w) (he : 3*sigma 1 (w^2)=K*w^2) :
    15 ≤ K ∧ ¬3 ∣ sigma 1 (w^2) ∧ 5*w^2 ≤ sigma 1 (w^2) ∧
    (5 ∣ w → 7*w^2 ≤ sigma 1 (w^2)) := by
  have hd := (Nat.prime_three.dvd_mul.mp (show 3 ∣ K*w^2 by rw [← he];exact dvd_mul_right _ _)).resolve_right
    (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h))
  have hn : ¬9 ∣ K := fun h => (by have hu := hks 3 (by simpa using h);simp at hu)
  have hns : ¬3 ∣ sigma 1 (w^2) := by
    intro h
    have h9 : 9 ∣ K*w^2 := by rw [← he]; exact Nat.mul_dvd_mul (dvd_refl 3) h
    exact hn (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2).pow_left 2 |>.dvd_of_dvd_mul_right h9)
  rw [Nat.odd_iff] at hko
  have h15 : 15≤K := by omega
  refine ⟨h15,hns,by have := Nat.mul_le_mul_right (w^2) h15; omega,?_⟩
  intro h5
  have hn5 := Nat.prime_five.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left h5)
  have h21 : 21≤K := by omega
  have := Nat.mul_le_mul_right (w^2) h21
  omega

-- Prime splitting argument of @para1lel (#270161, #269578) and @dk8827 (LTS Wiki #19566).
set_option maxHeartbeats 550000 in
private lemma tail_budget {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hc : 0 < C)
    (hn : 0 < N) (h : C * sigma 1 (t^2) = N * t^2) :
    t.primeFactors.card ≤ C.primeFactors.card + N.factorization 3 := by
  have hphi := phi_product t.primeFactors (fun _ hq => (Nat.mem_primeFactors.mp hq).1)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hphi
  rw [hphi] at h
  let A := t.primeFactors.filter (fun q => q % 3 = 1)
  let B := t.primeFactors.filter (fun q => ¬q % 3 = 1)
  have hB : B ⊆ C.primeFactors := by
    intro q hq
    obtain ⟨hmem, hres⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hcop : q.Coprime (∏ r ∈ t.primeFactors, (r^2+r+1)) := by
      refine Nat.coprime_prod_right_iff.mpr fun r _ => hp.coprime_iff_not_dvd.mpr fun hr => ?_
      rcases cyclotomic_prime_mod_three hp hr with he | he
      · exact h3 (he ▸ hd)
      · exact hres he
    refine Nat.mem_primeFactors.mpr ⟨hp, hcop.dvd_of_dvd_mul_right ?_, hc.ne'⟩
    rw [h, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd t) N
  have hA : 3^A.card ∣ ∏ q ∈ A, (q^2+q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hres := (Finset.mem_filter.mp hq).2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (q^2), Nat.pow_mod, hres]
  have hpow : 3^A.card ∣ N * t^2 := by
    rw [← h]
    exact dvd_mul_of_dvd_right (hA.trans (Finset.prod_dvd_prod_of_subset A t.primeFactors
      (fun q => q^2+q+1) (Finset.filter_subset _ _))) C
  have hcop := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2).pow_left A.card
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp
    (hcop.dvd_of_dvd_mul_right hpow)
  rw [← Finset.card_filter_add_card_filter_not (fun q => q % 3 = 1), Nat.add_comm]
  exact Nat.add_le_add (Finset.card_le_card hB) hval

-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
set_option maxHeartbeats 550000 in
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

/- Iterating the radical of the reduced numerator recovers the squarefree tail. -/
set_option maxHeartbeats 550000 in
private lemma recover_tail {t C N a : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0 < N)
    (h : C*sigma 1 (t^2) = N*t^2) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a] 1 = t := by
  let g := fun x : ℕ => (C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N
  let f := fun x : ℕ => ∏ p ∈ (g x).primeFactors, p
  have hgt : g t = t^2 := by
    unfold g
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hft : f t = t := by
    unfold f
    rw [hgt, Nat.primeFactors_pow t (by decide : 2 ≠ 0), Nat.prod_primeFactors_of_squarefree hs]
  have hsplit (x s : ℕ) (hxs : Squarefree (x*s)) :
      sigma 1 ((x*s)^2) = sigma 1 (x^2)*sigma 1 (s^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_of_squarefree_mul hxs).pow_left 2).pow_right 2)]
  have gmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : g x ∣ g y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 (x^2) ∣ C*sigma 1 ((x*z)^2) := by
      rw [hsplit x z sy]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have gdvd (x : ℕ) (dx : x ∣ t) : g x ∣ t^2 :=
    (gmono x t dx (dvd_refl t)).trans (dvd_of_eq hgt)
  have gnz (x : ℕ) (dx : x ∣ t) : g x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hs.ne_zero) (gdvd x dx)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (Nat.primeFactors_mono (gmono x y d dy) (gnz y dy))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := (show ∃ s, t = x*s from dx)
    have hsf : Squarefree (x*s) := he ▸ hs
    have hcop : (g x).Coprime s := by
      refine Nat.coprime_of_dvd' fun p hp hpg hps => ?_
      have hpx : p ∣ x := by
        have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpg,gnz x dx⟩
        exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).trans (dvd_of_eq e)
      simpa only [(Nat.coprime_of_squarefree_mul hsf).gcd_eq_one] using Nat.dvd_gcd hpx hps
    have hd : C*sigma 1 (x^2) ∣ N*x^2 := by
      apply (strip_divides hn).mp
      apply (hcop.pow_right 2).dvd_of_dvd_mul_right
      rw [← mul_pow, ← he]
      exact gdvd x dx
    have hdiv : s^2 ∣ sigma 1 (s^2) := by
      apply Nat.dvd_of_mul_dvd_mul_left (mul_pos hn (pow_pos (Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero) 2))
      rw [he, hsplit x s hsf, mul_pow, ← mul_assoc, ← mul_assoc] at h
      rw [← h]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    have hst : s ∣ t := by rw [he]; exact dvd_mul_left _ _
    rw [he, terminal hsf.of_mul_right (fun d => h3 (d.trans hst)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n] 1 ∣ t ∧ f^[n] 1 ∣ f (f^[n] 1) ∧
      (f^[n] 1 = t ∨ n ≤ (f^[n] 1).primeFactors.card) := by
    induction n with
    | zero => exact ⟨one_dvd _, one_dvd _, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,_,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

-- For @Value-DD's A386424 (#129237), using @JeremyDevs's setup and
-- @William7743's quotient reduction (receipt 77330). Adapted from the
-- finite Euler-product comparison in our #272838 and the local bound in #271565.
set_option maxHeartbeats 550000 in
private lemma five_compare {D r : ℕ} (t s : Finset ℕ) (hD : 1 < D)
    (ht : ∀ p ∈ t, 1 < p) (hs : ∀ p ∈ s, 1 < p ∧ p ≤ D)
    (ho : ∀ p ∈ t, p ∉ s → D ≤ p) (hk : t.card ≤ s.card+r)
    (hc : (∏ p ∈ s, p) < 5 * (∏ p ∈ s, (p-1))) :
    (∏ p ∈ t, p) * (D-1)^r < 5 * (∏ p ∈ t, (p-1)) * D^r := by
  let w := fun p : ℕ => (p : ℚ) / (p-1 : ℕ)
  have mono {x y : ℕ} (hx : 1 < x) (hxy : x ≤ y) : w y ≤ w x := by
    unfold w
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hx.trans_le hxy))
      (by exact_mod_cast Nat.sub_pos_of_lt hx), Nat.cast_sub hx.le,
      Nat.cast_sub (hx.le.trans hxy), Nat.cast_one]
    linarith only [show (x:ℚ) ≤ y by exact_mod_cast hxy]
  have hcD : 1 ≤ w D := by
    rw [show w D = (D:ℚ)/(D-1:ℕ) from rfl, one_le_div (by exact_mod_cast Nat.sub_pos_of_lt hD)]
    exact_mod_cast Nat.sub_le D 1
  have hdiff : (t \ s).card ≤ (s \ t).card + r := by
    have h₁ := card_sdiff_add_card_inter t s
    have h₂ := card_sdiff_add_card_inter s t
    rw [inter_comm] at h₂
    omega
  have hnn (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hprod : (∏ p ∈ t, w p) ≤ (∏ p ∈ s, w p) * w D ^ r := by
    rw [← prod_inter_mul_prod_sdiff t s, ← prod_inter_mul_prod_sdiff s t, inter_comm s t,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p _ => hnn p)
    calc
      _ ≤ ∏ _p ∈ t \ s, w D := prod_le_prod (fun p _ => hnn p) fun p hp =>
        mono hD (ho p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
      _ ≤ (∏ _p ∈ s \ t, w D) * w D ^ r := by
        simpa only [prod_const, pow_add] using pow_le_pow_right₀ hcD hdiff
      _ ≤ _ := mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => hnn _) fun p hp =>
        (hs p (mem_sdiff.mp hp).1).elim fun h k => mono h k) (pow_nonneg (hnn D) _)
  have ht0 : 0 < ∏ p ∈ t, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (ht p hp)
  have hs0 : 0 < ∏ p ∈ s, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1
  have hsmall : (∏ p ∈ s, w p) < 5 := by
    unfold w
    rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      div_lt_iff₀ (by exact_mod_cast hs0)]
    exact_mod_cast hc
  have hlt := hprod.trans_lt (mul_lt_mul_of_pos_right hsmall (pow_pos (one_pos.trans_le hcD) r))
  unfold w at hlt
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, div_pow, ← mul_div_assoc,
      div_lt_div_iff₀ (by exact_mod_cast ht0) (pow_pos (by exact_mod_cast Nat.sub_pos_of_lt hD) r),
      mul_right_comm (5 : ℚ)] at hlt
  exact_mod_cast hlt

set_option maxHeartbeats 550000 in
private lemma five_trial {t : Finset ℕ} (D k R r : ℕ) (ds : List ℕ)
    (ht : ∀ p ∈ t, 5 ≤ p ∧ Nat.Prime p) (hk : t.card ≤ k+r)
    (hD : 1 < D) (hd : ∀ d ∈ ds, 0 < d ∧ d ≤ R)
    (hc : let l := (List.range D).filter fun q => 5 ≤ q &&
            (q.gcd ds.prod == 1 || (q ≤ R && decide (Nat.Prime q)))
          k ≤ l.length ∧ l.prod < 5*(l.map (fun q => q-1)).prod) :
    (∏ p ∈ t, p) * (D-1)^r < 5 * (∏ p ∈ t, (p-1)) * D^r := by
  let l := (List.range D).filter fun q => 5 ≤ q &&
    (q.gcd ds.prod == 1 || (q ≤ R && decide (Nat.Prime q)))
  have hn : l.Nodup := List.nodup_range.filter _
  apply five_compare t l.toFinset hD (fun p hp => (ht p hp).2.one_lt)
  · intro p hp
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hp)
    refine ⟨?_, (List.mem_range.mp hh.1).le⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact lt_of_lt_of_le (by decide : 1 < 5) hh.2.1
  · intro p hp hn'
    by_contra! hlt
    apply hn'
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hlt, ?_⟩
    obtain ⟨h5,hpr⟩ := ht p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨h5, ?_⟩
    by_cases hs : p ≤ R
    · exact Or.inr ⟨hs,hpr⟩
    left
    apply Nat.coprime_list_prod_right_iff.mpr
    intro d hmem
    apply hpr.coprime_iff_not_dvd.mpr
    intro hdiv
    exact hs ((Nat.le_of_dvd (hd d hmem).1 hdiv).trans (hd d hmem).2)
  · rw [List.toFinset_card_of_nodup hn]
    exact hk.trans (Nat.add_le_add_right hc.1 r)
  · rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc.2

set_option maxHeartbeats 550000 in
private lemma five_necessary {w c : ℕ} (hw : 1 < w) (he : c*w^2 ≤ sigma 1 (w^2)) :
    c*(∏ p ∈ w.primeFactors, (p-1)) ≤ ∏ p ∈ w.primeFactors, p := by
  have hw0 : 0 < w := by omega
  have hn : 0 < w^2 := by positivity
  rw [← Nat.primeFactors_pow w (by decide : 2 ≠ 0)]
  have h : (∏ p ∈ (w^2).primeFactors, sigma 1 (p^(w^2).factorization p)*(p-1)) ≤
      ∏ p ∈ (w^2).primeFactors, p^(w^2).factorization p*p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_one_apply_prime_pow hpr, ← pow_succ]
    have h := geom_sum_mul_add (p-1) ((w^2).factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at h
    omega
  have hnprod : (∏ p ∈ (w^2).primeFactors, p^(w^2).factorization p) = w^2 :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hsprod : (∏ p ∈ (w^2).primeFactors, sigma 1 (p^(w^2).factorization p)) = sigma 1 (w^2) :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn.ne').symm
  rw [prod_mul_distrib, prod_mul_distrib, hnprod, hsprod] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, mul_comm (w^2)]
  exact (Nat.mul_le_mul_right _ he).trans h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 550000 in
private lemma five_bound {t : Finset ℕ} (r : ℕ) (ht : ∀ p ∈ t, 5 ≤ p ∧ Nat.Prime p)
    (hk : t.card ≤ 606+r) :
    (∏ p ∈ t, p) * 4482^r < 5 * (∏ p ∈ t, (p-1)) * 4483^r := by
  exact five_trial 4483 606 61 r [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
    ht hk (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 550000 in
private lemma five_primes {w : ℕ} (ho : Odd w) (h3 : ¬3 ∣ w)
    (p : ℕ) (hp : p ∈ w.primeFactors) : 5 ≤ p ∧ Nat.Prime p := by
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨?_,hpr⟩
  have h2 : ¬2 ∣ w := fun hd' => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd')
  have hp2 : p ≠ 2 := by rintro rfl; exact h2 hd
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hd
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hpr
  have := hpr.two_le
  omega

set_option maxHeartbeats 550000 in
private lemma five_lower_extra {w : ℕ} (hw : 1 < w) (ho : Odd w) (h3 : ¬3 ∣ w)
    (he : 5*w^2 ≤ sigma 1 (w^2)) (h5 : 5 ∣ w → 7*w^2 ≤ sigma 1 (w^2)) :
    1606 ≤ w.primeFactors.card := by
  by_contra! h
  let t := insert 5 w.primeFactors
  have ht (p : ℕ) (hp : p ∈ t) : 5 ≤ p ∧ Nat.Prime p := by
    rcases mem_insert.mp hp with rfl | hp
    · decide
    exact five_primes ho h3 p hp
  have hk : t.card ≤ 606+1000 := by
    have := card_insert_le 5 w.primeFactors
    unfold t
    omega
  have hl : 25*(∏ p ∈ t, (p-1)) ≤ 4*(∏ p ∈ t, p) := by
    unfold t
    by_cases hi : 5 ∈ w.primeFactors
    · rw [insert_eq_of_mem hi]
      have hh := five_necessary hw (h5 (Nat.dvd_of_mem_primeFactors hi))
      omega
    rw [prod_insert hi, prod_insert hi]
    have hh := five_necessary hw he
    omega
  have hu := Nat.mul_lt_mul_of_pos_left (five_bound 1000 ht hk) (by decide : 0 < 4)
  have hn : 4*4483^1000 ≤ 5*4482^1000 := by decide +kernel
  apply hu.not_ge
  calc
    _ = (5*(∏ p ∈ t, (p-1))) * (4*4483^1000) := by rw [mul_left_comm]
    _ ≤ (5*(∏ p ∈ t, (p-1))) * (5*4482^1000) := Nat.mul_le_mul_left _ hn
    _ = 25*(∏ p ∈ t, (p-1))*4482^1000 := by
      rw [← mul_assoc, mul_right_comm 5, show (5:ℕ)*5=25 by decide]
    _ ≤ _ := by rw [← mul_assoc 4]; exact Nat.mul_le_mul_right _ hl

/- The 3-part is recovered from the cofactor. -/
def H1 : Prop :=
  ∀ h : ℕ, 1<h → Odd h → 3 ∣ h → (∀ q ∈ h.primeFactors, q=3 ∨ q^2 ∣ h) →
    let C := 3*sigma 1 (h^2)
    ∀ K : ℕ, 5≤K → K ≤ 3*(h.primeFactors.card+C.primeFactors.card+2*h.factorization 3+2) →
    Odd K → Squarefree K →
    let N := K*h^2
    let a := C.primeFactors.card+N.factorization 3
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a] 1
    let w := h*t
    let k := w.primeFactors.card
    Squarefree t → ¬3 ∣ t → h.Coprime t → K.Coprime w → K≤3*(k+1) →
    sigma 1 (w^2) ≤ (K*k+1)^(2^(k*2)) →
    ∀ u : ℕ, 0<u → Odd u → ¬3 ∣ u →
    let b := (sigma 1 (u^2)).factorization 3
    Odd b → w^2=3^(b+1)*u^2 → (3^b)^3 ≤ sigma 1 (u^2) → C*sigma 1 (t^2) ≠ N*t^2

/- Without 3, the support is large even when 5 is absent. -/
def H2 : Prop :=
  ∀ h : ℕ, 1<h → Odd h → ¬3 ∣ h → (∀ q ∈ h.primeFactors, q^2 ∣ h) →
    let C := 3*sigma 1 (h^2)
    ∀ K : ℕ, 15≤K → K ≤ 3*(h.primeFactors.card+C.primeFactors.card+2*h.factorization 3+2) →
    Odd K → Squarefree K →
    let N := K*h^2
    let a := C.primeFactors.card+N.factorization 3
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a] 1
    let w := h*t
    let k := w.primeFactors.card
    Squarefree t → ¬3 ∣ t → h.Coprime t → K.Coprime w → K≤3*(k+1) →
    sigma 1 (w^2) ≤ (K*k+1)^(2^(k*2)) →
    1606≤k → ¬3 ∣ sigma 1 (w^2) → C*sigma 1 (t^2) ≠ N*t^2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a386424_R1.H2 := by
  intro h1 h2 w ho hw _ he
  rw [← sigma_one_apply] at he
  obtain ⟨K,hk,hko,hks,hcw,hs⟩ := double_extract hw ho he
  obtain ⟨h,t,hh,ht,h3t,hct,rfl,hcore⟩ := split_core ho.pos
  let C := 3*sigma 1 (h^2)
  let N := K*h^2
  have hk0 : 0<K := by omega
  have hn : 0<N := by unfold N;positivity
  have hc : 0<C := by
    have hpos : 0 < sigma 1 (h^2) := by
      rw [sigma_one_apply]
      exact lt_of_lt_of_le Nat.one_pos (single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_divisors.mpr (by positivity)))
    unfold C;positivity
  have hb : C*sigma 1 (t^2)=N*t^2 := by
    unfold C N
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hct.pow_left 2).pow_right 2),
      ← mul_assoc,← mul_assoc] at hs
    exact hs
  have ht' := Nat.pos_of_ne_zero ht.ne_zero
  have hh1 : 1<h := by
    by_contra! hle
    obtain rfl : h=1 := by omega
    simp only [one_mul] at hw hs
    have hd := (show t^2 ∣ 3*sigma 1 (t^2) by rw [hs];exact dvd_mul_left _ _)
    have hcl := terminal ht h3t (((Nat.prime_three.coprime_iff_not_dvd.mpr h3t).symm.pow_left 2).dvd_of_dvd_mul_left hd)
    omega
  have hbudget := tail_budget ht h3t hc hn hb
  have hKlim := core_limit ho.pos hh ht' hks hs rfl hbudget
  have hrec := recover_tail ht h3t hn hb hbudget
  have hlim := multiplier_limit (show 0<(h*t)^2 by positivity) hs
  have hmax := rational_bound ho.pow hk0 hs
  rw [Nat.primeFactors_pow _ two_ne_zero] at hlim hmax
  have hho := ho.of_dvd_nat (dvd_mul_right h t)
  by_cases h3 : 3 ∣ h*t
  · have h3h := (Nat.prime_three.dvd_mul.mp h3).resolve_right h3t
    obtain ⟨u,hu,huo,hu3,hbo,heq,hc3⟩ := recover_three ho.pos ho h3 hcw hs
    have hf := h1 h hh1 hho h3h hcore K hk hKlim hko hks
    dsimp only at hf
    rw [show (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[C.primeFactors.card+N.factorization 3] 1 = t from hrec] at hf
    exact hf ht h3t hct hcw hlim hmax u hu huo hu3 hbo heq hc3 hb
  have hh3 : ¬3 ∣ h := fun hd => h3 (hd.trans (dvd_mul_right _ _))
  have hpow (q) (hq : q ∈ h.primeFactors) : q^2 ∣ h :=
    (hcore q hq).resolve_left (fun heq => hh3 (heq ▸ Nat.dvd_of_mem_primeFactors hq))
  obtain ⟨h15,hns,h5,h7⟩ := no_three h3 hk hko hks hcw hs
  have hcount := five_lower_extra hw ho h3 h5 h7
  have hf := h2 h hh1 hho hh3 hpow K h15 hKlim hko hks
  dsimp only at hf
  rw [show (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[C.primeFactors.card+N.factorization 3] 1 = t from hrec] at hf
  exact hf ht h3t hct hcw hlim hmax hcount hns hb

end OMA.R_oeis_a386424_R1_H2_R1

