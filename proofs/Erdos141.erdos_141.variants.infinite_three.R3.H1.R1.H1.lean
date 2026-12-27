import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R1

/-!
# A dimension-three lower sieve

We adapt our own finite orthogonal sieve from the Erdős 854 lower-bound
proof (PR 380099, originally based on our Erdős 141 upper sieve, PR 379674).
Here the number of prohibited classes varies from one to three per prime.
At the sifting ratio 100 a linear cutoff in log modulus suffices.
-/
namespace Trio

open Finset
noncomputable section

def den (s : Finset ℕ) := ∏ p ∈ s, p

lemma den_pos {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) : 0 < den s :=
  prod_pos (fun p h => (hp p h).pos)

lemma period_sum (p q : ℕ) (pc : Nat.Coprime p q) (hp : 0 < p) (hq : 0 < q)
    (f g : ℕ → ℝ) :
    (∑ x ∈ range (p*q), f (x%p) * g (x%q)) =
      (∑ x ∈ range p, f x) * ∑ x ∈ range q, g x := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply sum_bij (fun a _ => (a%p,a%q))
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
  · intro a ha b hb he
    have eq : a ≡ b [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul pc).mp (Prod.mk.inj he)
    exact eq.eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    let x := Nat.chineseRemainder pc u v
    refine ⟨x,mem_range.mpr (Nat.chineseRemainder_lt_mul pc u v hp.ne' hq.ne'), ?_⟩
    exact Prod.ext (Eq.trans x.property.1 (Nat.mod_eq_of_lt (mem_range.mp hu)))
      (Eq.trans x.property.2 (Nat.mod_eq_of_lt (mem_range.mp hv)))
  · exact fun _ _ => rfl

def fn (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) := ∏ p ∈ s, F p (x % p)

lemma fn_mod (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) :
    fn F s (x % den s) = fn F s x := by
  exact prod_congr rfl fun p h =>
    congrArg (F p) (Nat.mod_mod_of_dvd x (dvd_prod_of_mem (fun a : ℕ => a) h))

lemma fn_add (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (x : ℕ) :
    fn F s (den s + x) = fn F s x := by
  rw [← fn_mod, Nat.add_mod_left, fn_mod]

lemma fn_sum (F : ℕ → ℕ → ℝ) {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) :
    ∑ x ∈ range (den s), fn F s x = ∏ p ∈ s, ∑ a ∈ range p, F p a := by
  induction s using Finset.induction_on with
  | empty => simp [den,fn]
  | @insert p s hn ih =>
    have h : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have pp := hp p (mem_insert_self p s)
    have co : Nat.Coprime p (den s) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes pp (h q hq)).mpr (fun e => hn (e ▸ hq))
    have de : den (insert p s) = p * den s := prod_insert hn
    rw [de, prod_insert hn, ← ih h, ← period_sum p (den s) co pp.pos (den_pos h)]
    apply sum_congr rfl
    intro x _
    rw [fn_mod]
    exact prod_insert hn


def pair (F : ℕ → ℕ → ℝ) (s t : Finset ℕ) (p x : ℕ) :=
  (if p ∈ s then F p x else 1) * (if p ∈ t then F p x else 1)

lemma fn_pair (F : ℕ → ℕ → ℝ) (s t : Finset ℕ) (x : ℕ) :
    fn (pair F s t) (s ∪ t) x = fn F s x * fn F t x := by
  have same (u v : Finset ℕ) (h : u ⊆ v) :
      (∏ p ∈ v, if p ∈ u then F p (x % p) else 1) = fn F u x := by
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
    rfl
  simp only [fn, pair,prod_mul_distrib]
  rw [same s _ subset_union_left, same t _ subset_union_right]
  rfl

lemma pair_sum {P s t : Finset ℕ} (hs : s ⊆ P) (ht : t ⊆ P)
    (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ P, (∑ a ∈ range p, F p a) = 0)
    (hf2 : ∀ p ∈ P, (∑ a ∈ range p, F p a * F p a) = p * w p) :
    (∏ p ∈ s ∪ t, ∑ a ∈ range p, pair F s t p a) =
      (den (s ∪ t) : ℝ) * (if s = t then ∏ p ∈ s, w p else 0) := by
  by_cases h : s = t
  · subst t
    simp only [union_idempotent, ↓reduceIte, den, Nat.cast_prod, ←prod_mul_distrib]
    exact prod_congr rfl fun p hp => by simpa [pair,hp] using hf2 p (hs hp)
  · rw [if_neg h, mul_zero]
    have ex : ∃ p, (p ∈ s ∧ p ∉ t) ∨ (p ∈ t ∧ p ∉ s) := by
      by_contra! hn
      exact h (Subset.antisymm (fun p hp => (hn p).1 hp) (fun p hp => (hn p).2 hp))
    obtain ⟨p,hp⟩ := ex
    apply prod_eq_zero (i := p)
    · rcases hp with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
    · rcases hp with ⟨a,b⟩|⟨a,b⟩
      · simpa [pair,a,b] using hf p (hs a)
      · simpa [pair,a,b] using hf p (ht a)


open Real

abbrev PF (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

abbrev bad (a p x : ℕ) := p ∣ x ∨ (5 ≤ p ∧ (p ∣ a+x ∨ p ∣ 2*a+x))

def hit (a p x : ℕ) : ℝ := if bad a p x then 1 else 0
def cnt (a p : ℕ) : ℝ := ∑ x ∈ range p, hit a p x
def wt (a p : ℕ) : ℝ := cnt a p / ((p:ℝ)-cnt a p)
def mass (a : ℕ) (s : Finset ℕ) := ∏ p ∈ s, wt a p
def test (a p x : ℕ) : ℝ := if bad a p x then -1 else wt a p
def len (s : Finset ℕ) := log (den s)
def cut (P : Finset ℕ) (T : ℝ) := P.powerset.filter fun s => len s ≤ T
def sqSum (a : ℕ) (P : Finset ℕ) (b : Finset ℕ → ℝ) (x : ℕ) :=
  ∑ s ∈ P.powerset, b s * fn (test a) s x
def cost (a : ℕ) (P : Finset ℕ) (b : Finset ℕ → ℝ) :=
  ∑ s ∈ P.powerset, mass a s * (b s)^2
def err (T : ℝ) := 6 * (exp T ^ 3)^2
def Valid (P : Finset ℕ) (T : ℝ) (b : Finset ℕ → ℝ) :=
  ∀ s ∈ P.powerset, 0 ≤ b s ∧ b s ≤ 1 ∧ (T < len s → b s = 0)
lemma mem_cut {s P : Finset ℕ} {T : ℝ} : s ∈ cut P T ↔ s ⊆ P ∧ len s ≤ T := by
  simp only [cut,mem_filter,mem_powerset]
lemma pf_sub {P s : Finset ℕ} (hp : PF P) (hs : s ⊆ P) : PF s :=
  fun p h => hp p (hs h)
lemma len_nn {s : Finset ℕ} (hp : PF s) : 0 ≤ len s :=
  log_nonneg (by exact_mod_cast den_pos hp)
lemma lp_nn {p : ℕ} (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_lt.le)
lemma len_ins {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hs : PF s) (hn : p ∉ s) :
    len (insert p s) = log p + len s := by
  rw [len,show den (insert p s) = p * den s from prod_insert hn,Nat.cast_mul,
    log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast (den_pos hs).ne')]
  rfl
lemma len_eq {s : Finset ℕ} (hs : PF s) : len s = ∑ p ∈ s, log p := by
  rw [len,den,Nat.cast_prod,log_prod]
  exact fun p h => by exact_mod_cast (hs p h).ne_zero
lemma den_inj {s t : Finset ℕ} (hs : PF s) (ht : PF t) (he : den s = den t) : s = t := by
  have h1 : (den s).primeFactors = s := Nat.primeFactors_prod hs
  have h2 : (den t).primeFactors = t := Nat.primeFactors_prod ht
  rw [← h1,he,h2]
lemma den_mono {s t : Finset ℕ} (ht : PF t) (hs : s ⊆ t) : den s ≤ den t :=
  Nat.le_of_dvd (den_pos ht) (prod_dvd_prod_of_subset s t (fun p => p) hs)
lemma len_mono {s t : Finset ℕ} (ht : PF t) (hs : s ⊆ t) : len s ≤ len t :=
  log_le_log (by exact_mod_cast den_pos (pf_sub ht hs)) (by exact_mod_cast den_mono ht hs)

lemma cut_count {P : Finset ℕ} (hp : PF P) {T : ℝ} (_hT : 0 ≤ T) :
    (∑ s ∈ cut P T, (den s:ℝ)^2) ≤ exp T ^ 3 := by
  let M := ⌊exp T⌋₊
  let D := cut P T
  have pf (s) (h : s ∈ D) := pf_sub hp (mem_cut.mp h).1
  have hi (s) (h : s ∈ D) : den s ≤ M :=
    Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast den_pos (pf s h))).mp
      (mem_cut.mp h).2)

  have ha : D.card ≤ M := by
    have ht : D.card ≤ (Icc 1 M).card := card_le_card_of_injOn den
      (fun s h => mem_Icc.mpr ⟨den_pos (pf s h),hi s h⟩)
      (fun s h t ht e => den_inj (pf s h) (pf t ht) e)
    simpa using ht
  have hm : (M:ℝ) ≤ exp T := Nat.floor_le (exp_pos _).le
  calc
    _ ≤ ∑ _ ∈ D, (exp T)^2 := sum_le_sum fun s hs =>
      pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr (hi s hs)).trans hm) _
    _ = (D.card:ℝ) * (exp T)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by rw [pow_succ' _ 2]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ha).trans hm) (sq_nonneg _)

def single (a q x : ℕ) : ℝ := if q ∣ a+x then 1 else 0
lemma mod_hit (a q x : ℕ) : q ∣ a+x%q ↔ q ∣ a+x := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod_mod]
lemma hit_sum (a q : ℕ) (h : 0 < q) :
    ∑ x ∈ range q, single a q x = 1 := by
  let v := (q - a % q) % q
  have hv : q ∣ a+v := (mod_hit _ _ _).mp <| by
    rw [show v % q = (q-a%q)%q from Nat.mod_mod _ _]
    apply (mod_hit _ _ _).mpr
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le (Nat.mod_lt a h).le,Nat.mod_self]
  rw [sum_eq_single_of_mem v (mem_range.mpr (Nat.mod_lt _ h))]
  · simp [single,hv]
  intro x hx ne
  refine if_neg fun he => ne ?_
  exact ((Nat.modEq_zero_iff_dvd.mpr he).trans
    (Nat.modEq_zero_iff_dvd.mpr hv).symm).add_left_cancel' a |>.eq_of_lt_of_lt
      (mem_range.mp hx) (Nat.mod_lt _ h)


lemma bad_mod (a p x : ℕ) : bad a p (x%p) ↔ bad a p x := by
  simp only [bad,mod_hit,show p ∣ x%p ↔ p ∣ x by simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod]]
lemma cnt_one (a : ℕ) : cnt a 1 = 1 := by simp [cnt,hit,bad]
lemma cnt_bounds (a p : ℕ) (hp : p.Prime) :
    0 ≤ cnt a p ∧ cnt a p ≤ 3 ∧ (p < 5 → cnt a p = 1) ∧ cnt a p < p := by
  have small (h : p < 5) : cnt a p = 1 := by
    simpa [cnt,hit,bad,not_le.mpr h,single] using hit_sum 0 p hp.pos
  have cap : cnt a p ≤ 3 := by
    calc
      _ ≤ ∑ x ∈ range p, (single 0 p x + single a p x + single (2*a) p x) := by
        apply sum_le_sum
        intro x _
        simp only [hit,bad,single,zero_add]
        split_ifs <;> first | norm_num1;done | tauto
      _ = 3 := by rw [sum_add_distrib,sum_add_distrib,hit_sum _ _ hp.pos,
          hit_sum _ _ hp.pos,hit_sum _ _ hp.pos];norm_num
  refine ⟨sum_nonneg fun _ _ => by unfold hit;split <;> norm_num, cap,small,?_⟩
  by_cases h : p < 5
  · rw [small h]; exact_mod_cast hp.one_lt
  · exact cap.trans_lt (by exact_mod_cast (by omega : 3 < p))

lemma wt_nn (a : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ wt a p :=
  div_nonneg (cnt_bounds a p hp).1 (sub_nonneg.mpr (cnt_bounds a p hp).2.2.2.le)
lemma mass_nn (a : ℕ) {s : Finset ℕ} (hp : PF s) : 0 ≤ mass a s :=
  prod_nonneg fun p h => wt_nn a (hp p h)

lemma test_sum (a p : ℕ) (h : p.Prime) :
    (∑ x ∈ range p, test a p x) = 0 ∧
    (∑ x ∈ range p, test a p x * test a p x) = p*wt a p := by
  have general (f : ℝ → ℝ) :
      (∑ x ∈ range p, f (test a p x)) = cnt a p*f (-1) + ((p:ℝ)-cnt a p)*f (wt a p) := by
    have he (x) : f (test a p x) =
        (f (-1)-f (wt a p))*hit a p x + f (wt a p) := by
      unfold test hit
      split <;> ring
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,←cnt,sum_const,card_range,nsmul_eq_mul]
    ring
  have h1 := (sub_pos.mpr (cnt_bounds a p h).2.2.2).ne'
  constructor
  · rw [general (fun y => y)]
    unfold wt
    field_simp
    ring
  · rw [general (fun y => y*y)]
    unfold wt
    field_simp
    ring


lemma per_error (d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) (hf : ∀ x, f (d+x) = f x)
    (c B : ℝ) (he : ∑ x ∈ range d, f x = d*c)
    (hb : ∑ x ∈ range d, |f x| ≤ B) (L : ℕ) :
    |(∑ x ∈ range L, f x) - L*c| ≤ 2*B := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hL : L < d
    · have h1 := (abs_sum_le_sum_abs f (range L)).trans
        ((sum_le_sum_of_subset_of_nonneg (range_mono hL.le) (by intros;positivity)).trans hb)
      have h2 := (abs_sum_le_sum_abs f (range d)).trans hb
      rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h2
      have h3 : (L:ℝ)*|c| ≤ B :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hL.le : (L:ℝ) ≤ d) (abs_nonneg c)).trans h2
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L)]
      linarith
    · let Y := L-d
      have hY : L = d+Y := (Nat.add_sub_of_le (le_of_not_gt hL)).symm
      have hlt : Y < L := by omega
      conv_lhs => rw [hY,sum_range_add,he,Nat.cast_add]
      simp_rw [hf]
      ring_nf
      convert ih Y hlt using 1 <;> ring_nf


end
end Trio

namespace Trio
open Finset Real
noncomputable section
lemma crt_aux {s : Finset ℕ} (hs : PF s) (F : ℕ → ℕ → ℝ)
    {a q : ℕ} (hq : 0 < q) (hc : Nat.Coprime q (den s)) :
    ∑ x ∈ range (q*den s), hit a q x * fn F s x =
      cnt a q * ∏ p ∈ s, ∑ x ∈ range p, F p x := by
  rw [← fn_sum F hs,cnt,← period_sum _ _ hc hq (den_pos hs)]
  exact sum_congr rfl fun x _ => by simp only [fn_mod,hit,bad_mod]

lemma residue_bound {s t : Finset ℕ} (hs : PF s) (ht : PF t) (a : ℕ) :
    ∏ p ∈ s ∪ t, ∑ x ∈ range p, |pair (test a) s t p x| ≤
      (den s:ℝ)^2 * (den t:ℝ)^2 := by
  have hu : PF (s ∪ t) := fun p h => (mem_union.mp h).elim (hs p) (ht p)
  have bound (p) (h : p ∈ s ∪ t) :
      ∑ x ∈ range p, |pair (test a) s t p x| ≤ (p:ℝ)^2 := by
    have pp := hu p h
    have hp : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    have h1 : wt a p ≤ if p < 5 then (1:ℝ) else 2 := by
      obtain ⟨_,h3,hsm,hp'⟩ := cnt_bounds a p pp
      rw [wt,div_le_iff₀ (sub_pos.mpr hp')]
      split
      · rename_i h; linarith [hsm h]
      · rename_i h; linarith [show (5:ℝ) ≤ p by exact_mod_cast le_of_not_gt h]
    let B : ℝ := if p < 5 then 1 else 2
    have hb : 1 ≤ B := by unfold B;split <;> norm_num
    have hh (u : Finset ℕ) (x : ℕ) : |if p ∈ u then test a p x else 1| ≤ B := by
      unfold test
      split_ifs <;> first | simpa using hb | rw [abs_of_nonneg (wt_nn a pp)];exact h1
    have hb' : B*B ≤ p := by
      unfold B
      split
      · linarith
      · rename_i h; linarith [show (5:ℝ) ≤ p by exact_mod_cast le_of_not_gt h]
    calc
      _ ≤ ∑ _ ∈ range p, (p:ℝ) := sum_le_sum fun x _ => by
        rw [pair,abs_mul]
        exact (mul_le_mul (hh s x) (hh t x) (abs_nonneg _) (by linarith)).trans hb'
      _ = _ := by simp [sq]
  have de : den (s ∪ t) ≤ den s * den t := by
    apply Nat.le_of_dvd (Nat.mul_pos (den_pos hs) (den_pos ht))
    rw [den,den,den,←prod_union_inter]
    exact dvd_mul_right _ _
  calc
    _ ≤ ∏ p ∈ s ∪ t, (p:ℝ)^2 := prod_le_prod (fun _ _ => by positivity) bound
    _ ≤ _ := by
      rw [prod_pow,←mul_pow,← Nat.cast_prod]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast de) _

lemma pair_error {P s t : Finset ℕ} (hp : PF P) (hs : s ⊆ P) (ht : t ⊆ P)
    {q : ℕ} (hq : 0 < q) (hc : ∀ p ∈ P, Nat.Coprime q p) (a L : ℕ) :
    |(∑ x ∈ range L, hit a q x * (fn (test a) s x * fn (test a) t x)) -
      (L:ℝ)/q * cnt a q * (if s=t then mass a s else 0)| ≤
        6*((den s:ℝ)^2 * (den t:ℝ)^2) := by
  have hu := union_subset hs ht
  have hpf := pf_sub hp hu
  have hd := den_pos hpf
  have hj : Nat.Coprime q (den (s ∪ t)) :=
    Nat.Coprime.prod_right fun p h => hc p (hu h)
  let F := pair (test a) s t
  have hq' : (q:ℝ) ≠ 0 := by positivity

  have hq3 : cnt a q ≤ 3 := by
    calc
      _ ≤ ∑ x ∈ range q, (single 0 q x + single a q x + single (2*a) q x) := by
        apply sum_le_sum
        intro x _
        simp only [hit,bad,single,zero_add]
        split_ifs <;> first | norm_num1;done | tauto
      _ = 3 := by rw [sum_add_distrib,sum_add_distrib,hit_sum _ _ hq,
          hit_sum _ _ hq,hit_sum _ _ hq];norm_num
  simp_rw [← fn_pair]
  rw [show (6:ℝ)=2*3 by norm_num,mul_assoc (2:ℝ) 3, div_eq_mul_inv, mul_assoc (L:ℝ), mul_assoc (L:ℝ)]
  apply per_error (q*den (s ∪ t)) (Nat.mul_pos hq hd)
  · intro x
    have h2 : (q*den (s ∪ t)+x) % den (s ∪ t) = x % den (s ∪ t) := by
      rw [Nat.mul_comm,Nat.mul_add_mod]
    rw [← fn_mod _ _ (_+x),h2,fn_mod]

    have hd' : (q*den (s ∪ t)+x) % q = x % q := Nat.mul_add_mod _ _ _
    have hb : bad a q (q*den (s ∪ t)+x) ↔ bad a q x := by
      rw [←bad_mod a q (_+x),hd',bad_mod]
    simp only [hit,hb]
  · rw [crt_aux hpf F hq hj,pair_sum hs ht _ (wt a)
      (fun p h => (test_sum a p (hp p h)).1)
      (fun p h => (test_sum a p (hp p h)).2),Nat.cast_mul]
    unfold mass
    field_simp
  · have he (x) : |hit a q x * fn F (s ∪ t) x| =
        hit a q x * fn (fun p y => |F p y|) (s ∪ t) x := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ hit a q x by unfold hit;split <;> norm_num),
        fn,abs_prod]
      rfl
    unfold F at he
    simp_rw [he]
    rw [crt_aux hpf _ hq hj]

    exact (mul_le_mul hq3 (residue_bound (pf_sub hp hs) (pf_sub hp ht) a)
      (by positivity) (by norm_num))
lemma energy {P : Finset ℕ} (hp : PF P) {q : ℕ} (hq : 0 < q)
    (hc : ∀ p ∈ P, Nat.Coprime q p) (a L : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {b : Finset ℕ → ℝ} (hb : Valid P T b) :
    |(∑ x ∈ range L, hit a q x * (sqSum a P b x)^2) -
      (L:ℝ)/q * cnt a q * cost a P b| ≤ err T := by
  let D := cut P T
  let H := fun (s t : Finset ℕ) => ∑ x ∈ range L,
    hit a q x * (fn (test a) s x * fn (test a) t x)
  have hD : D ⊆ P.powerset := filter_subset _ _
  have he : ∀ s ∈ P.powerset, s ∉ D → b s = 0 := by
    intro s h hn
    exact (hb s h).2.2 (lt_of_not_ge fun ht => hn (mem_filter.mpr ⟨h,ht⟩))
  have hsq (x) : sqSum a P b x = ∑ s ∈ D, b s * fn (test a) s x :=
    (sum_subset hD fun s h hn => by rw [he s h hn,zero_mul]).symm
  have hsum : (∑ x ∈ range L, hit a q x * (sqSum a P b x)^2) =
      ∑ s ∈ D, ∑ t ∈ D, (b s*b t)*H s t := by
    simp_rw [hsq,sq,sum_mul_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    unfold H
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hcost : (L:ℝ)/q * cnt a q * cost a P b = ∑ s ∈ D, ∑ t ∈ D,
      (b s*b t)*((L:ℝ)/q * cnt a q * (if s=t then mass a s else 0)) := by
    have hz : cost a P b = ∑ s ∈ D, mass a s * (b s)^2 :=
      (sum_subset hD fun s h hn => by simp [he s h hn]).symm
    rw [hz,mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [sum_eq_single_of_mem s hs]
    · rw [if_pos rfl];ring
    · intro t _ ht
      simp [Ne.symm ht]
  rw [hsum,hcost,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ D, ∑ t ∈ D, 6*((den s:ℝ)^2 * (den t:ℝ)^2) := by
      apply sum_le_sum
      intro s hs
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro t ht
      rw [abs_mul]
      have hs' := hb s (hD hs)
      have ht' := hb t (hD ht)
      have hw : |b s * b t| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hs'.1 ht'.1)]
        exact (mul_le_of_le_one_right hs'.1 ht'.2.1).trans hs'.2.1
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans
        (pair_error hp (mem_cut.mp hs).1 (mem_cut.mp ht).1 hq hc a L)
    _ = 6 * (∑ s ∈ D, (den s:ℝ)^2)^2 := by
      simp_rw [← mul_sum]
      rw [← sum_mul,sq]
    _ ≤ _ := by
      unfold err
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (cut_count hp hT) _) (by norm_num)

def drop (p : ℕ) (b : Finset ℕ → ℝ) (s : Finset ℕ) := b s - b (insert p s)

lemma eval_drop {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) {a x : ℕ} (hx : bad a p x)
    (b : Finset ℕ → ℝ) :
    sqSum a P b x = sqSum a (P.erase p) (drop p b) x := by
  let Q := P.erase p
  have hn : p ∉ Q := notMem_erase _ _
  change _ = sqSum a Q _ _
  have he : P = insert p Q := (insert_erase hp).symm
  conv_lhs => rw [he,sqSum,sum_powerset_insert hn,← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have ht : test a p (x%p) = -1 := if_pos ((bad_mod _ _ _).mpr hx)
  have hr : p ∉ s := fun h => hn (mem_powerset.mp hs h)
  unfold fn drop
  rw [prod_insert hr,ht]
  ring

def clean (P : Finset ℕ) (a L : ℕ) :=
  (range L).filter fun x => ∀ p ∈ P, ¬ bad a p x

def score (a : ℕ) (P : Finset ℕ) (b : Finset ℕ → ℝ) :=
  ∑ s ∈ P.powerset, mass a s * b s

lemma eval_clean {P : Finset ℕ} {a x : ℕ} (hx : ∀ p ∈ P, ¬ bad a p x)
    (b : Finset ℕ → ℝ) : sqSum a P b x = score a P b := by
  apply sum_congr rfl
  intro s hs
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun p h => if_neg fun hp =>
    hx p (mem_powerset.mp hs h) ((bad_mod _ _ _).mp hp)

lemma energy_lower {P : Finset ℕ} (hp : PF P) (a L : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {b : Finset ℕ → ℝ} (hb : Valid P T b)
    (hd : ∀ p ∈ P, Valid (P.erase p) T (drop p b)) :
    L * (cost a P b - ∑ p ∈ P, (p:ℝ)⁻¹ * cnt a p * cost a (P.erase p) (drop p b)) ≤
      (clean P a L).card * (score a P b)^2 + (1+(P.card:ℝ))*err T := by
  let Z := sqSum a P b
  have h0 := (abs_le.mp (energy hp (q:=1) (by decide)
    (fun p _ => Nat.coprime_one_left _) a L hT hb)).1
  simp only [hit,bad,one_dvd,true_or,if_true,one_mul,Nat.cast_one,div_one,cnt_one,mul_one] at h0
  have hm : ∑ x ∈ range L, (Z x)^2 ≤
      (clean P a L).card * (score a P b)^2 +
      ∑ p ∈ P, ∑ x ∈ range L, hit a p x * (Z x)^2 := by
    have hi : (clean P a L).card * (score a P b)^2 =
        ∑ x ∈ range L, if (∀ p ∈ P, ¬ bad a p x) then (score a P b)^2 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul];rfl
    rw [hi,sum_comm,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · rename_i h
      change (Z x)^2 ≤ _
      rw [show Z x = _ from eval_clean h b]
      exact le_add_of_nonneg_right (sum_nonneg fun p _ =>
        mul_nonneg (by unfold hit;split <;> norm_num) (sq_nonneg _))
    · rename_i h
      push Not at h
      obtain ⟨p,hp,h⟩ := h
      rw [zero_add]
      refine le_trans ?_ (single_le_sum (f:=fun q => hit a q x*(Z x)^2)
        (fun q _ => mul_nonneg (by unfold hit;split <;> norm_num) (sq_nonneg _)) hp)
      rw [hit,if_pos h,one_mul]
  have hd' (p) (h : p ∈ P) :
      ∑ x ∈ range L, hit a p x * (Z x)^2 ≤
        (L:ℝ)*((p:ℝ)⁻¹ * cnt a p * cost a (P.erase p) (drop p b)) + err T := by
    have he (x) : hit a p x * (Z x)^2 =
        hit a p x * (sqSum a (P.erase p) (drop p b) x)^2 := by
      unfold hit Z
      split
      · rw [eval_drop h (by assumption)]
      · simp
    have co : ∀ q ∈ P.erase p, Nat.Coprime p q := fun q hq =>
      (Nat.coprime_primes (hp p h) (hp q (mem_erase.mp hq).2)).mpr (mem_erase.mp hq).1.symm
    simp_rw [he]
    have hi := (abs_le.mp (energy (pf_sub hp (erase_subset p P)) (hp p h).pos co
      a L hT (hd p h))).2
    rw [div_eq_mul_inv] at hi
    linarith only [hi]
  have hk := sum_le_sum hd'
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hk
  change -err T ≤ (∑ x ∈ range L, (Z x)^2) - L * cost a P b at h0
  linarith

end
end Trio
/- The upper estimate A_le and its dependencies are reproduced from @ivillar's
proof of Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1, upstream blob
440d9d5db87e1facacd4fbdf536143400e2c929a. -/

section
open Finset Real Nat
namespace OMA.Mertens687
lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, Real.log m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [factorial_succ, cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (by omega)]
    push_cast
    ring

lemma sum_floor_log_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
  rw [log_factorial_eq]
  have key : ∀ m ∈ Ioc 0 n,
      ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        ≤ Real.log m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      simp only [mem_Ioc] at hm
      omega
    rw [← ArithmeticFunction.vonMangoldt_sum]
    calc ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        = ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m),
            ArithmeticFunction.vonMangoldt p := by
          apply sum_congr rfl
          intro p hp
          simp only [mem_filter, mem_range] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
      _ ≤ ∑ i ∈ m.divisors, ArithmeticFunction.vonMangoldt i := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter, mem_range] at hp
            simp only [mem_divisors]
            exact ⟨hp.2, hm0⟩
          · intro i _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      = ∑ m ∈ Ioc 0 n,
          ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p := by
        simp_rw [sum_filter (s := (range (n + 1)).filter Nat.Prime)]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [← sum_filter, sum_const, nsmul_eq_mul, Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ m ∈ Ioc 0 n, Real.log m := sum_le_sum key

lemma theta_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (cast_nonneg n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
  exact h1

lemma A_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log n + Real.log 4 := by
  have h1 := sum_floor_log_le n
  have h2 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have hle := factorial_le_pow n
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast factorial_pos n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
          apply log_le_log hpos
          exact_mod_cast hle
      _ = n * Real.log n := by rw [Real.log_pow]
  have h3 := theta_le n
  have h4 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p := by
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have hlog : 0 ≤ Real.log p := log_nonneg (by exact_mod_cast hp'.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    have hdm := div_add_mod n p
    have hmod := mod_lt n hp'.pos
    have e1 : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast hdm.symm
    have e2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hmod
    nlinarith
  have h5 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
        - ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left h6 hn'

end OMA.Mertens687
end
namespace Trio
open Finset Real
noncomputable section

def primes (T : ℝ) := (⌊exp T⌋₊ : ℕ).primesLE
def A (T : ℝ) := ∑ p ∈ primes T, log p / p
lemma pf (T : ℝ) : PF (primes T) := fun _ hp => (Nat.mem_primesLE.mp hp).2
lemma mem_pr {p : ℕ} {T : ℝ} : p ∈ primes T ↔ p.Prime ∧ log p ≤ T := by
  rw [primes,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos T).le]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp,(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr h⟩
  · rintro ⟨hp,h⟩
    exact ⟨(log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h,hp⟩
lemma primes_sub {u t : ℝ} (h : u ≤ t) : primes u ⊆ primes t := by
  intro p hp
  exact mem_pr.mpr ⟨pf _ _ hp,(mem_pr.mp hp).2.trans h⟩
lemma A_large (T : ℝ) (hT : 0 ≤ T) : A T ≤ T+log 4 := by
  have hx := Nat.floor_pos.mpr (one_le_exp_iff.mpr hT)
  have h := OMA.Mertens687.A_le ⌊exp T⌋₊ hx
  have hl : log (⌊exp T⌋₊:ℝ) ≤ T :=
    (log_le_iff_le_exp (by exact_mod_cast hx)).mpr (Nat.floor_le (exp_pos _).le)
  exact h.trans (by linarith)

lemma mean_log (P : Finset ℕ) (w : ℕ → ℝ) (h : ∀ p ∈ P, 0 ≤ w p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, w p) * ∑ p ∈ s, log p) =
    (∏ p ∈ P, (1 + w p)) * ∑ p ∈ P, w p * log p / (1 + w p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hw : (1 + w p) * (w p * log p / (1+w p)) = w p * log p :=
      mul_div_cancel₀ _ (by linarith [h p (mem_insert_self p S)])
    have hd : ∀ s ∈ S.powerset, p ∉ s := fun _ h hp => hn (mem_powerset.mp h hp)
    have hins :
        (∑ s ∈ S.powerset, (∏ i ∈ insert p s, w i) * ∑ i ∈ insert p s, log i) =
          w p * log p * (∏ i ∈ S, (1 + w i)) +
          w p * (∑ s ∈ S.powerset, (∏ i ∈ s, w i) * ∑ i ∈ s, log i) := by
      rw [prod_one_add S, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro s h
      rw [prod_insert (hd s h), sum_insert (hd s h)]
      ring
    rw [sum_powerset_insert hn, hins, ih (fun p j => h p (mem_insert_of_mem j)),
      prod_insert hn, sum_insert hn]
    linarith only [congrArg (fun r => r * (∏ i ∈ S, (1 + w i))) hw]

lemma avg {T : ℝ} (ht : 50 ≤ T) (w : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ p ∈ primes T, 0 ≤ w p)
    (hw : ∀ p ∈ primes T, w p * log p / (1 + w p) ≤ b * (log p / p)) :
    (∑ s ∈ (primes T).powerset, (∏ p ∈ s, w p) * len s) ≤
      (∏ p ∈ primes T, (1 + w p)) * (b * (1.1 * T)) := by
  have eq : (∑ s ∈ (primes T).powerset, (∏ p ∈ s, w p) * len s) =
      (∑ s ∈ (primes T).powerset, (∏ p ∈ s, w p) * ∑ p ∈ s, log p) :=
    sum_congr rfl fun _ hs => by rw [len_eq (pf_sub (pf _) (mem_powerset.mp hs))]
  rw [eq,mean_log _ _ h]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => by linarith [h p hp])
  have he := sum_le_sum hw
  rw [←mul_sum] at he
  have ha := A_large T (by linarith)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hb
  exact ha.trans (by linarith [Real.log_le_self (show (0:ℝ) ≤ 4 by norm_num)])

lemma geom (T : ℝ) (ht : 50 ≤ T) : ∏ p ∈ primes T, (1 + (p:ℝ)⁻¹) ≤ 5*T := by
  let P := primes T
  let Z := ∏ p ∈ P, (1 + (p:ℝ)⁻¹)
  have h := avg ht (fun p => (p:ℝ)⁻¹) 1 zero_le_one (by intros;positivity) (by
    intro p hp
    rw [one_mul,div_eq_mul_inv (log _),mul_comm (log _)]
    exact div_le_self (mul_nonneg (by positivity) (lp_nn (pf _ p hp))) (by simp))
  let D := cut P (2*T)
  let M := ⌊exp (2*T)⌋₊
  have hp (s) (hs : s ∈ P.powerset) := pf_sub (pf T) (mem_powerset.mp hs)
  have hr (s : Finset ℕ) : (∏ p ∈ s, (p:ℝ)⁻¹) = (den s:ℝ)⁻¹ := by
    simp [den]
  have ha : ∑ s ∈ D, (den s:ℝ)⁻¹ ≤ 1+2*T := by
    have hb := harmonic_floor_le_one_add_log (exp (2*T)) (one_le_exp_iff.mpr (by linarith))
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,log_exp] at hb
    simp only [Rat.cast_inv,Rat.cast_natCast] at hb
    have he : Set.InjOn den (D:Set (Finset ℕ)) := fun s hs t ht =>
      den_inj (hp _ (mem_filter.mp hs).1) (hp _ (mem_filter.mp ht).1)
    have hs : D.image den ⊆ Icc 1 M := by
      intro d hd
      obtain ⟨s,h,rfl⟩ := mem_image.mp hd
      have pos := den_pos (hp _ (mem_filter.mp h).1)
      exact mem_Icc.mpr ⟨pos,Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast pos)).mp
        (mem_cut.mp h).2)⟩
    rw [← sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) he]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hb
  have hb : 2*T*Z ≤ 2*T*(1+2*T) + Z*(1*(1.1*T)) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith)) h)
    dsimp only [Z,D,P]
    rw [prod_one_add,cut,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro s hs
    rw [hr]
    split
    · exact le_add_of_le_of_nonneg (by ring_nf; exact le_rfl)
        (mul_nonneg (by positivity) (len_nn (hp s hs)))
    · rename_i hl; rw [mul_zero,zero_add,mul_comm];gcongr; linarith
  change Z ≤ _
  nlinarith [show 0 < T by linarith]

def corr (p : ℕ) := if 5 ≤ p then 16 * (1/((p:ℝ)-1)-1/(p:ℝ)) else 0

lemma corr_nn (p : ℕ) : 0 ≤ corr p := by
  unfold corr
  split
  · rename_i h
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast h
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)))
  · exact le_rfl

lemma corr_sum (T : ℝ) : ∑ p ∈ primes T, corr p ≤ 4 := by
  have aux (n : ℕ) (hn : 4 ≤ n) :
      ∑ p ∈ range (n+1), corr p = 4-16/(n:ℝ) := by
    induction n,hn using Nat.le_induction with
    | base => norm_num [sum_range_succ,corr]
    | succ n hn ih =>
      rw [sum_range_succ,ih,corr,if_pos (show 5 ≤ n+1 by omega)]
      push_cast
      rw [add_sub_cancel_right]
      ring
  apply le_trans (sum_le_sum_of_subset_of_nonneg (show primes T ⊆ range (⌊exp T⌋₊+4+1) from
    fun p hp => mem_range.mpr (by have := (Nat.mem_primesLE.mp hp).1;omega)) (fun p _ _ => corr_nn p))
  rw [aux _ (by omega)]
  exact sub_le_self _ (by positivity)

lemma factor (a p : ℕ) (hp : p.Prime) :
    1 + wt a p ≤ (1+(p:ℝ)⁻¹)^3 * exp (corr p) := by
  obtain ⟨_,cap,sm,lo⟩ := cnt_bounds a p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have ne : (p:ℝ)-cnt a p ≠ 0 := by linarith
  rw [wt,show 1 + cnt a p/((p:ℝ)-cnt a p) = (p:ℝ)/(p-cnt a p) by field_simp;ring]
  by_cases hh : p < 5
  · rw [sm hh,corr,if_neg (by omega),exp_zero,mul_one]
    have : 2 ≤ p := hp.two_le
    interval_cases p <;> norm_num
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hh
  calc
    _ ≤ (p:ℝ)/(p-3) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    _ ≤ (1+(p:ℝ)⁻¹)^3 * (corr p + 1) := by
      rw [corr,if_pos (by omega)]
      have h1 : 0 < (p:ℝ)-1 := by linarith
      have h3 : 0 < (p:ℝ)-3 := by linarith
      field_simp
      obtain ⟨u,hu,he⟩ := exists_nonneg_add_of_le h5
      rw [←he]; apply sub_nonneg.mp; ring_nf; positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)

end
end Trio

namespace Trio

open Finset Real
noncomputable section

def Z (a : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1 + wt a p)
lemma Zsum (a P) : Z a P = ∑ s ∈ P.powerset, mass a s := prod_one_add P
lemma Zpos (a) {P} (hp : PF P) : 1 ≤ Z a P :=
  one_le_prod (fun p h => le_add_of_nonneg_right (wt_nn _ (hp p h)))

lemma Zhigh (a : ℕ) {T : ℝ} (hT : 50 ≤ T) : Z a (primes T) ≤ 10125*T^3 := by
  have he : exp 4 ≤ 81 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 3 by
      linarith [Real.exp_one_lt_d9]) 4).trans (by norm_num)
  calc
    _ ≤ ∏ p ∈ primes T, (1+(p:ℝ)⁻¹)^3 * exp (corr p) :=
      prod_le_prod (fun p h => add_nonneg zero_le_one (wt_nn a (pf T p h)))
        (fun p h => factor a p (pf T p h))
    _ = (∏ p ∈ primes T, (1+(p:ℝ)⁻¹))^3 * exp (∑ p ∈ primes T, corr p) := by
      rw [prod_mul_distrib,prod_pow,exp_sum]
    _ ≤ (5*T)^3 * 81 := by
      apply mul_le_mul _ ((exp_le_exp.mpr (corr_sum _)).trans he) (by positivity)
        (by have : 0 < T := by linarith
            positivity)
      exact pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) (geom T hT) _
    _ = _ := by ring

def linear (u : ℝ) (s : Finset ℕ) := max 0 (1-len s/u)

lemma valid {u : ℝ} (hu : 0 < u) {P} (hp : PF P) : Valid P u (linear u) := by
  intro s h
  have hl := len_nn (pf_sub hp (mem_powerset.mp h))
  unfold linear
  refine ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg hl hu.le)),fun h => ?_⟩
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hu).mpr (by linarith)))

lemma drop_bounds {P} (hp : PF P) {u : ℝ} (hu : 0 < u) {p : ℕ}
    (h : p ∈ P) (s) (hs : s ∈ (P.erase p).powerset) :
    0 ≤ drop p (linear u) s ∧ drop p (linear u) s ≤ linear u s ∧
    drop p (linear u) s ≤ log p / u := by
  have sub := mem_powerset.mp hs
  have hn : p ∉ s := fun hh => notMem_erase _ _ (sub hh)
  have hs' := pf_sub hp (sub.trans (erase_subset p P))
  have hi := div_nonneg (lp_nn (hp p h)) hu.le
  rw [drop,linear,linear,len_ins (hp p h) hs' hn,add_div]
  exact ⟨sub_nonneg.mpr (max_le_max le_rfl (by linarith)),sub_le_self _ (le_max_left ..),
    by simp only [sub_le_iff_le_add,max_le_iff]; constructor <;>
         linarith [le_max_left (0:ℝ) (1-(log p/u+len s/u)),
           le_max_right (0:ℝ) (1-(log p/u+len s/u))]⟩

lemma drop_valid {P} (hp : PF P) {u : ℝ} (hu : 0 < u) {p : ℕ} (h : p ∈ P) :
    Valid (P.erase p) u (drop p (linear u)) := by
  intro s hs
  obtain ⟨lo,hi,_⟩ := drop_bounds hp hu h s hs
  have g := valid hu (pf_sub hp (erase_subset p P)) s hs
  exact ⟨lo,hi.trans g.2.1, fun x => le_antisymm (hi.trans (g.2.2 x).le) lo⟩

lemma lower_cost (a : ℕ) {T : ℝ} (hT : 50 ≤ T) :
    0.49 * Z a (primes T) ≤ cost a (primes T) (linear (13*T)) := by
  have ht : 0 < T := by linarith
  let P := primes T
  have h := avg hT (wt a) 3 (by norm_num) (fun p h => wt_nn a (pf T p h)) (by
    intro p hp
    obtain ⟨_,cap,_,lo⟩ := cnt_bounds a p (pf _ _ hp)
    have hp0 := (pf T p hp).pos
    have h0 : (0:ℝ) < p := by positivity
    have he : wt a p * log p / (1 + wt a p) = cnt a p * (log p / p) := by
      have hx := sub_pos.mpr lo
      rw [wt,show 1 + cnt a p/((p:ℝ)-cnt a p) = (p:ℝ)/(p-cnt a p) by field_simp;ring]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right cap (div_nonneg (lp_nn (pf T p hp)) h0.le))
  change (∑ s ∈ P.powerset, mass a s * len s) ≤ Z a P * _ at h
  have eq : 13*T*Z a P - 2*(∑ s ∈ P.powerset, mass a s * len s) ≤
      13*T*cost a P (linear (13*T)) := by
    rw [Zsum,cost,mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro s hs
    have hh : 1- len s / (13*T) ≤ linear (13*T) s := le_max_right ..
    have hc : 13*T - 2*len s ≤ 13*T*(linear (13*T) s)^2 := by
      have hl := (le_div_iff₀ (show 0 < 13*T by positivity)).mp
        (show 1-linear (13*T) s ≤ len s/(13*T) by linarith only [hh])
      nlinarith only [hl,mul_nonneg ht.le (sq_nonneg (linear (13*T) s - 1))]
    linarith only [mul_le_mul_of_nonneg_left hc (mass_nn a (pf_sub (pf T) (mem_powerset.mp hs)))]
  apply le_of_mul_le_mul_left _ ht
  change T*(0.49*Z a P) ≤ _
  linarith only [eq,h,mul_nonneg ht.le (zero_le_one.trans (Zpos a (pf T)))]
end
end Trio

namespace Trio
open Finset Real
noncomputable section

lemma loss (a : ℕ) {T : ℝ} (hT : 50 ≤ T) :
    (∑ p ∈ primes T, (p:ℝ)⁻¹ * cnt a p *
      cost a ((primes T).erase p) (drop p (linear (13*T)))) ≤
      0.26 * Z a (primes T) := by
  let P := primes T
  have hp : PF P := pf T
  have ht : 0 < T := by linarith
  have hu : 0 < 13*T := by positivity
  have hz := zero_le_one.trans (Zpos a hp)
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, log p / p * (3*Z a P) := by
      apply sum_le_sum
      intro p h
      have hl := lp_nn (hp p h)
      obtain ⟨h0,h1,_⟩ := cnt_bounds a p (hp p h)
      have hd : 13*T * cost a (P.erase p) (drop p (linear (13*T))) ≤ log p * Z a P := by
        rw [cost,Zsum,mul_sum,mul_sum]
        have sub : (P.erase p).powerset ⊆ P.powerset := fun s hs =>
          mem_powerset.mpr ((mem_powerset.mp hs).trans (erase_subset p P))
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun s hs _ =>
          mul_nonneg hl (mass_nn a (pf_sub hp (mem_powerset.mp hs)))))
        apply sum_le_sum
        intro s hs
        have f := drop_valid hp hu h s hs
        have g := (le_div_iff₀ hu).mp (drop_bounds hp hu h s hs).2.2
        have v := mul_le_mul_of_nonneg_right
          (show drop p (linear (13*T)) s ^2 ≤ drop p (linear (13*T)) s by
            nlinarith only [f.1,f.2.1]) hu.le
        linarith only [mul_le_mul_of_nonneg_right (v.trans g)
          (mass_nn a (pf_sub hp (mem_powerset.mp (sub hs))))]
      linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (p:ℝ)⁻¹*cnt a p by positivity),
        mul_le_mul_of_nonneg_right h1 (show 0 ≤ (p:ℝ)⁻¹*log p*Z a P by positivity),
        show log p / p * (3*Z a P) = 3 * ((p:ℝ)⁻¹*log p*Z a P) by rw [div_eq_mul_inv];ring]
    _ ≤ _ := by
      rw [←sum_mul]
      have hx : A T ≤ 1.1*T := by linarith [A_large T ht.le,log_le_self (show (0:ℝ) ≤ 4 by norm_num)]
      change A T * (3*Z a P) ≤ 13*T*(0.26*Z a P)
      linarith only [mul_le_mul_of_nonneg_right hx hz, mul_nonneg ht.le hz]

lemma err_small {T : ℝ} (hT : 100 ≤ T) :
    (1+((primes T).card:ℝ))*err (13*T) ≤ 0.01*exp (100*T) := by
  have h : (primes T).card ≤ ⌊exp T⌋₊ + 1 := by
    rw [←card_range (⌊exp T⌋₊ + 1)]
    exact card_le_card (fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1))
  have h' : ((primes T).card:ℝ) ≤ (⌊exp T⌋₊:ℝ)+1 := by exact_mod_cast h
  have hx : 1+((primes T).card:ℝ) ≤ 3*exp T := by
    linarith [Nat.floor_le (exp_pos T).le, add_one_le_exp T]
  have hy : 18 ≤ 0.01*exp (21*T) := by linarith [add_one_le_exp (21*T)]
  calc
    _ ≤ 3*exp T * (6*(exp (13*T)^3)^2) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = 18 * exp (79*T) := by
      rw [←pow_mul,←exp_nat_mul,show 79*T=T+((3*2:ℕ):ℝ)*(13*T) by norm_num;ring,exp_add]
      ring
    _ ≤ _ := by
      rw [show 100*T=21*T+79*T by ring,exp_add,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hy (exp_pos _).le

lemma lower_bound (a : ℕ) {T : ℝ} (hT : 100 ≤ T) {X : ℕ} (he : exp (100*T) = X) :
    0.2*(X:ℝ) ≤ (clean (primes T) a X).card * (10125*T^3) := by
  let P := primes T
  let b := linear (13*T)
  have hp : PF P := pf T
  have ht : 50 ≤ T := by linarith
  have hu : 0 < 13*T := by linarith
  have hz : 1 ≤ Z a P := Zpos a hp
  have e := energy_lower hp a X hu.le (valid hu hp) (fun _ h => drop_valid hp hu h)
  have h0 : 0 ≤ score a P b := sum_nonneg (fun s hs =>
    mul_nonneg (mass_nn a (pf_sub hp (mem_powerset.mp hs))) (valid hu hp s hs).1)
  have h1 : score a P b ≤ Z a P := by
    rw [score,Zsum]
    exact sum_le_sum fun s hs => mul_le_of_le_one_right
      (mass_nn a (pf_sub hp (mem_powerset.mp hs))) (valid hu hp s hs).2.1
  apply le_of_mul_le_mul_right _ (show 0 < Z a P by linarith)
  have g := err_small hT
  rw [he] at g
  have aux := (pow_le_pow_left₀ h0 h1 2).trans
    (show (Z a P)^2 ≤ (10125*T^3) * Z a P by
      rw [sq];exact mul_le_mul_of_nonneg_right (Zhigh a ht) (zero_le_one.trans hz))
  dsimp [P,b] at e hz aux ⊢
  have hx : 0 ≤ (X:ℝ) := by positivity
  linarith only [e,g,hx,mul_le_mul_of_nonneg_left (lower_cost a ht) hx,
    mul_le_mul_of_nonneg_left (loss a ht) hx,mul_le_mul_of_nonneg_left hz hx,
    mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α:=ℝ) (clean (primes T) a X).card)]

end
end Trio

namespace Trio

open Finset Real
open scoped Classical
noncomputable section

def survivors (N X d : ℕ) :=
  (Icc N X).filter fun x =>
    ∀ q : ℕ, q.Prime → q^100 ≤ X → ¬ q ∣ x * (x+d) * (x+2*d)

lemma bad_of_dvd {x d p : ℕ} (hd : 6 ∣ d) (hp : p.Prime)
    (h : p ∣ x * (x+d) * (x+2*d)) : bad d p x := by
  by_cases h5 : 5 ≤ p
  · rw [hp.dvd_mul,hp.dvd_mul] at h
    rcases h with (hx|hx)|hx
    · exact .inl hx
    · exact .inr ⟨h5,.inl (by rwa [Nat.add_comm])⟩
    · exact .inr ⟨h5,.inr (by rwa [Nat.add_comm])⟩
  have h6 : p ∣ 6 := by
    have ht : ∀ i : ℕ, i < 5 → i.Prime → i ∣ 6 := by decide
    exact ht p (lt_of_not_ge h5) hp
  have hpd := h6.trans hd
  left
  rw [hp.dvd_mul,hp.dvd_mul] at h
  rcases h with (hx|hx)|hx
  · exact hx
  · exact (Nat.dvd_add_iff_left hpd).mpr hx
  · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpd 2)).mpr hx

lemma survivor_count (N X d : ℕ) (hd : 6 ∣ d) :
    ((clean (primes (log X / 100)) d X).card:ℝ) ≤
      N + ((survivors N X d).card:ℝ) := by
  have sub : clean (primes (log X/100)) d X ⊆ range N ∪ survivors N X d := by
    intro x h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    apply mem_union.mpr
    by_cases hN : x < N
    · exact .inl (mem_range.mpr hN)
    right
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt hN,(mem_range.mp h1).le⟩,?_⟩
    intro q hq hpow hdiv
    have hq0 := hq.pos
    have hl := log_le_log (show (0:ℝ) < (q:ℝ)^100 by positivity)
      (show (q:ℝ)^100 ≤ X by exact_mod_cast hpow)
    rw [log_pow] at hl
    norm_num at hl
    exact h2 q (mem_pr.mpr ⟨hq,by linarith⟩) (bad_of_dvd hd hq hdiv)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  exact_mod_cast hc

lemma each (N X d : ℕ) (hd : 6 ∣ d) (hx : 0 < (X:ℝ))
    (ht : 100 + 202500 * (N:ℝ) ≤ log X/100) :
    12 * (X:ℝ) ≤ (log X)^3 * ((survivors N X d).card:ℝ) := by
  let T := log X/100
  have he : exp (100*T) = X := by
    rw [show 100*T = log X by dsimp [T];ring,exp_log hx]
  have hT : 100 ≤ T := by dsimp [T]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have ht0 : 0 ≤ T := by linarith
  have hN : (N:ℝ)* (10125*T^3) ≤ 0.05*X := by
    have hn : 202500 * (N:ℝ) ≤ exp (97*T) := by
      change 100 + 202500 * (N:ℝ) ≤ T at ht
      linarith [add_one_le_exp (97*T)]
    have hv := mul_le_mul hn (pow_le_pow_left₀ ht0
      (show T ≤ exp T by linarith [add_one_le_exp T]) 3) (by positivity) (exp_pos _).le
    rw [←exp_nat_mul,←exp_add,show 97*T+(3:ℕ)*T = 100*T by norm_num;ring,he] at hv
    linarith
  have h := lower_bound d hT he
  have g := mul_le_mul_of_nonneg_right (survivor_count N X d hd)
    (show 0 ≤ 10125*T^3 by positivity)
  dsimp [T] at hN g h
  linarith only [hN,g,h,hx]

end
end Trio

open Finset Real Trio in
theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R1.H1 := by
  intro N
  obtain ⟨M,hM⟩ := exists_nat_ge (exp (100*(100+202500*(N:ℝ))))
  refine ⟨M,?_⟩
  intro X H hX hH _
  have h := hM.trans (show (M:ℝ) ≤ X by exact_mod_cast hX)
  have hx := lt_of_lt_of_le (exp_pos _) h
  have ht : 100 + 202500 * (N:ℝ) ≤ log X/100 := by
    linarith [(le_log_iff_exp_le hx).mpr h]
  have hl : 0 ≤ log X := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  let D := Icc 1 (H / 6)
  let f := fun d : ℕ => ((survivors N X d).card:ℝ)
  have hs : D.image (fun n => 6*n) ⊆ Icc 1 H := by
    intro d hd
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr (by omega)
  have hk : H ≤ D.card * 12 := by
    rw [show D = Icc 1 (H/6) by rfl,Nat.card_Icc]; omega
  calc
    (X:ℝ)*H ≤ (D.card:ℝ)*(12*(X:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_right
        (show (H:ℝ) ≤ D.card*12 by exact_mod_cast hk) hx.le]
    _ = ∑ _n ∈ D, 12*(X:ℝ) := by simp
    _ ≤ ∑ n ∈ D, (log X)^3 * f (6*n) := sum_le_sum fun n _ =>
      each N X _ (dvd_mul_right 6 n) hx ht
    _ = (log X)^3 * (∑ d ∈ D.image (fun n => 6*n), f d) := by
      rw [sum_image (by intro m _ n _ he;dsimp at he;omega),mul_sum]
    _ ≤ (log X)^3 * ∑ d ∈ Icc 1 H, f d :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => Nat.cast_nonneg _)) (by positivity)

