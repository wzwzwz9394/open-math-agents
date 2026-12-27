import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! Lift the interval of divisor sums from 7371. An estimate on the
    four prime reciprocals in the last deficient prefix bounds the
    product of the five primes. The remaining small excesses are 2, 6
    and 18. Check the prefix by a list recursion, stopping at each
    level by abundance and size, and the last prime by division. -/
namespace Five47
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private lemma join {n m p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (dv : n ∣ m) (ha : Rep n a) (hb : Rep m b) : Rep (m*p) (a+b*p) := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (hs _ hi))
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hs i hi).trans (dv.trans (Nat.dvd_mul_right _ _))
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mul_dvd_mul_right (ht j hj) p
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private def Span (L n : ℕ) : Prop := ∀ t, L ≤ t → 5*t ≤ 4*n → Rep n t

private def Window (L n b u : ℕ) : Prop := ∀ t, L ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

private def certificate (L n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, u => decide (4*n ≤ 5*u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ n ∧ d + (L-1) ≤ u) && certificate L n ds d (u+d)

private lemma extend {ds : List ℕ} {L n b u : ℕ} (w : Window L n b u)
    (h : certificate L n ds b u = true) : Span L n := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (by omega)
    exact ⟨s,fun i hi => (hs i hi).1,he⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma seed : Span 19 7371 := by
  let ds : List ℕ := [1,3,7,9,13,21,27,39]
  have cert : ∀ t : Fin 102, 19 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 7371 ∧ i ≤ 39 := by decide
  apply extend (ds := [63,81,91,117,189,273,351,567,819,1053,2457]) (b := 39) (u := 101) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma low {B y : ℕ} (dv : 7371 ∣ B) (hy : y < 19) :
    ∃ k ≤ 2, k ≤ y ∧ Rep B (y-k) := by
  let ds : List ℕ := [1,3,7,9,13]
  have cert : ∀ y : Fin 19, ∃ k : Fin 3, k.val ≤ y.val ∧ reachable ds (y.val-k.val) = true := by
    decide +kernel
  obtain ⟨k,he,hr⟩ := cert ⟨y,hy⟩
  have sound : ∀ i ∈ ds, i ∣ 7371 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨k.val,by omega,he,s,fun i hi => (sound i (hs i hi)).trans dv,h⟩

private lemma digit (t : ℕ) : ∃ d ≤ 31, d%13 = t%13 ∧ Rep 567 d := by
  let ds : List ℕ := [1,3,7,9,21,27]
  have cert : ∀ i : Fin 13, ∃ v : Fin 32, v.val%13 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%13,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 567 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+31) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 31, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    by_cases small : 5*t ≤ 4*(m*p^i)
    · exact enlarge (ih t lo small) (Nat.dvd_mul_right _ _)
    have big := wide.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hp i)))
    obtain ⟨d,hd,he,rep⟩ := digit t
    have le : d ≤ t := by omega
    have dl : p ∣ t-d := (Nat.modEq_iff_dvd' le).mp he
    have lower : L ≤ (t-d)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have upper : 5*((t-d)/p) ≤ 4*(m*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,Nat.div_mul_cancel dl,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi
    have r := join hp fresh (div.trans (Nat.dvd_mul_right _ _)) rep (ih _ lower upper)
    rwa [Nat.div_mul_cancel dl,Nat.add_sub_of_le le] at r

private lemma grow {B p : ℕ} (seed : Span 19 B) (dv : 7371 ∣ B) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(3*p+19) ≤ 4*B) (i : ℕ) : Span 19 (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-19) hp
    have hu : 5*((t-19)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : 19+(t-19)%p+(t-19)/p*p = t := by
      rw [add_assoc,mul_comm ((t-19)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    obtain ⟨k,hk,hq,h⟩ : ∃ k ≤ 2, k ≤ (t-19)/p ∧ Rep (B*p^i) ((t-19)/p-k) := by
      by_cases big : 19 ≤ (t-19)/p
      · exact ⟨0,by decide,Nat.zero_le _,ih _ big hu⟩
      exact low (dv.trans d) (by omega)
    have kp := Nat.mul_le_mul_right p hk
    have lower := Nat.mul_le_mul_right p hq
    have eq' : 19+(t-19)%p+k*p+((t-19)/p-k)*p = t := by
      rw [Nat.sub_mul]
      omega
    exact eq' ▸ join hp fresh d (seed (19+(t-19)%p+k*p) (by omega) (by omega)) h

private def weight (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => weight p i + p^(i+1)

private lemma expansion (p i : ℕ) : weight p i = ∑ j ∈ range (i+1), p^j := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [sum_range_succ,weight,ih]

private lemma sigma_step {n p : ℕ} (pp : p.Prime) (fresh : ¬p ∣ n) (i : ℕ) :
    sigma 1 (n*p^i) = sigma 1 n * weight p i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_pow_of_not_dvd fresh).gcd_eq_one,
      sigma_one_apply_prime_pow pp,expansion]

private lemma exact_ratio (p i : ℕ) : weight p i*p+1 = weight p i+p*p^i := by
  induction i with
  | zero => simp [weight,add_comm]
  | succ i ih =>
    rw [weight,add_mul,add_right_comm,ih,mul_comm p (p^i),← pow_succ,mul_comm p (p^(i+1))]

private lemma single_ratio {p a i : ℕ} (hp : 0 < p) (ha : a ≤ p) :
    weight p i*(a-1) ≤ a*p^i := by
  have H : weight p i*(p-1) ≤ p*p^i := by
    have eq := exact_ratio p i
    rw [Nat.mul_sub,mul_one]; omega
  have h : p*(a-1) ≤ (p-1)*a := by rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]; omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = weight p i*(p*(a-1)) := by ring
    _ ≤ weight p i*((p-1)*a) := Nat.mul_le_mul_left _ h
    _ = weight p i*(p-1)*a := by rw [mul_assoc]
    _ ≤ p*p^i*a := Nat.mul_le_mul_right _ H
    _ = _ := by ring

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma final_digit {F t o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F) (large : 2000 ≤ F)
    (_hk : 2 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 31 ≤ t) (ho : 0 < o)
    (room : 14 ≤ K ∨ 5*(3*t+19) ≤ 4*F)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 16 → x ≠ 9 →
      2*(F*t^o)+x = sigma 1 F*weight t o → False)
    (hw : Nat.Weird (F*t^o)) (prim : ∀ d ∈ (F*t^o).properDivisors, d.Deficient) : False := by
  have pos := Nat.mul_pos (show 0 < F by omega) (pow_pos tp.pos o)
  have dep := proper_bound pos prim (show 0 < F by omega)
    (tp.one_lt.trans_le (Nat.le_self_pow ho.ne' t)) (dvd_refl _)
  have gap : sigma 1 F + K ≤ 2*F := by
    have gd : K ∣ 2*F-sigma 1 F := Nat.dvd_sub two multiple
    have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt dep) gd
    omega
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have sig := sigma_step tp fresh o
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he] at sig
  have eq : 2*F*t^o+x = sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have ab : 2*F*t^o < sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have frac : (2*F*t^o+x)*(t-1) ≤ sigma 1 F*(t*t^o) := by
    rw [eq,mul_assoc]
    exact Nat.mul_le_mul_left _ (single_ratio tp.pos le_rfl)
  have aux (gap : sigma 1 F + 14 ≤ 2*F) : 5*(3*t+19) ≤ 4*F := by
    have h : 2*F*(t-1) < sigma 1 F*t := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^o))
      rw [mul_right_comm,mul_assoc (sigma 1 F)]
      exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < t-1)).trans_le (by rwa [eq] at frac)
    rw [Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t gap
    rw [add_mul] at h'
    omega
  have carry := room.elim (fun _ => aux (by omega)) id
  have cap : 5*x ≤ 4*(F*t^o) := by
    have hi := frac.trans (Nat.mul_le_mul_right _ dep.le)
    rw [add_mul,mul_right_comm (2*F),← mul_assoc (2*F) t] at hi
    have div : 5 ≤ t-1 := by omega
    have le := Nat.mul_le_mul_left x div
    rw [Nat.mul_sub,mul_one,Nat.sub_mul] at hi
    rw [mul_assoc 2 F (t^o)] at hi
    clear * - hi le
    omega
  have g : K ∣ x := (Nat.dvd_add_right (dvd_mul_of_dvd_left two (t^o))).mp
    (eq.symm ▸ dvd_mul_of_dvd_left multiple (weight t o))
  by_cases hx : 19 ≤ x
  · exact contradict_weird hw pos he (by omega) (grow seed dv tp.pos fresh carry o x hx cap)
  have lift : 7371 ∣ F*t^o := dvd_mul_of_dvd_left dv _
  by_cases h₁ : x = 12
  · apply contradict_weird hw pos he (by omega)
    rw [h₁]
    exact enlarge ⟨{3,9},by decide,by decide⟩ lift
  by_cases h₂ : x = 14
  · apply contradict_weird hw pos he (by omega)
    rw [h₂]
    exact enlarge ⟨{1,13},by decide,by decide⟩ lift
  by_cases n4 : x = 4
  · apply contradict_weird hw pos he (by omega)
    rw [n4]
    exact enlarge ⟨{1,3},by decide,by decide⟩ lift
  by_cases n8 : x = 8
  · apply contradict_weird hw pos he (by omega)
    rw [n8]
    exact enlarge ⟨{1,7},by decide,by decide⟩ lift
  by_cases n10 : x = 10
  · apply contradict_weird hw pos he (by omega)
    rw [n10]
    exact enlarge ⟨{3,7},by decide,by decide⟩ lift
  by_cases n16 : x = 16
  · apply contradict_weird hw pos he (by omega)
    rw [n16]
    exact enlarge ⟨{7,9},by decide,by decide⟩ lift
  by_cases n9 : x = 9
  · apply contradict_weird hw pos he (by omega)
    rw [n9]
    exact enlarge ⟨{9},by decide,by decide⟩ lift
  exact exclude x (by omega) (by omega) g h₁ h₂ n4 n8 n10 n16 n9 (by rw [← mul_assoc]; exact eq)

private lemma regular {F q r s t k l m o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 6300000 ≤ F) (hk₀ : 2 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 51 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (room : 14 ≤ K ∨ 51 ≤ q)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 16 → x ≠ 9 →
       sigma 1 F*weight q k*weight r l*weight s m*weight t o =
       2*(F*q^k*r^l*s^m*t^o)+x → False)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 500000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 53 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      (hs.trans (Nat.le_self_pow hm.ne' _))) ((by omega : 500000 ≤ t).trans (Nat.le_self_pow ho.ne' _))) size
    norm_num at z
  have fq' : ¬ r ∣ F*q^k := prime_step rp fr qp.pos (by omega)
  have fs' : ¬ s ∣ F*q^k*r^l := prime_step sp (prime_step sp fs qp.pos (by omega)) rp.pos (by omega)
  have ft' : ¬ t ∣ F*q^k*r^l*s^m := prime_step tp
    (prime_step tp (prime_step tp ft qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have d₁ := dvd_mul_of_dvd_left dv (q^k)
  have d₂ := dvd_mul_of_dvd_left d₁ (r^l)
  have d₃ := dvd_mul_of_dvd_left d₂ (s^m)
  have a := Nat.le_mul_of_pos_right F (pow_pos qp.pos k)
  have b := Nat.le_mul_of_pos_right (F*q^k) (pow_pos rp.pos l)
  have c := Nat.le_mul_of_pos_right (F*q^k*r^l) (pow_pos sp.pos m)
  have wq := grow seed dv qp.pos fq (by omega) k
  have wr := grow wq d₁ rp.pos fq' (by omega) l
  have ws := grow wr d₂ sp.pos fs' (by omega) m
  refine final_digit ws d₃ (by omega) hk₀ ?_ ?_ tp ft' (by omega) ho ?_ ?_ hw prim
  · rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left two _) _) _
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left multiple _) _) _
  · rcases room with h|h
    · exact Or.inl h
    right
    have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 53 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 55 ≤ s).trans (Nat.le_self_pow hm.ne' _))
    have u := lt_of_le_of_lt (Nat.mul_le_mul lo (Nat.le_self_pow ho.ne' _)) size
    omega
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact fun x b c d e f j k l m n h => exclude x b c d e f j k l m n h.symm

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma sigBase {f i j p u : ℕ} (pp : p.Prime) (hp : 49 ≤ p) :
    sigma 1 (81*7^f*13^i*47^j*p^u) = 121*weight 7 f*weight 13 i*weight 47 j*weight p u := by
  have free {d : ℕ} (dp : d.Prime) (dh : 7 ≤ d) : ¬ d ∣ 81 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
  have fp : ¬p ∣ 81*7^f*13^i*47^j := prime_step pp (prime_step pp
    (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have f47 : ¬47 ∣ 81*7^f*13^i := prime_step (by decide : Nat.Prime 47)
    (prime_step (by decide : Nat.Prime 47) (by decide : ¬47 ∣ 81) (by decide) (by decide)) (by decide) (by decide)
  have f13 : ¬13 ∣ 81*7^f := prime_step (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  have sg : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 47) f47,
    sigma_step (by decide : Nat.Prime 13) f13,sigma_step (by decide : Nat.Prime 7) (by decide),sg]

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma amgm2 (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have aux (x y : ℕ) (h : y ≤ x) : 4*x*y ≤ (x+y)^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+z+y)^2 = 4*(y+z)*y+z^2 by ring]
    omega
  rcases le_total a b with h | h
  · simpa only [mul_assoc,mul_comm,mul_left_comm,add_comm] using aux b a h
  exact aux a b h

private lemma amgm4 (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 4^2*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (amgm2 _ _) (amgm2 _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (amgm2 _ _) _
    _ = _ := by ring

private lemma product_bound {p q r s B S L : ℕ}
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) (pos : 0 < p*q*r*s) :
    L^4 ≤ p*q*r*s := by
  let A := p*q*r+p*q*s+p*r*s+q*r*s
  let U := p*q*r*s
  have h : S*A < (2*B-S)*U := by
    have h₁ : S*(U+A) ≤ S*(p+1)*(q+1)*(r+1)*(s+1) := by
      rw [show S*(p+1)*(q+1)*(r+1)*(s+1) =
        S*((U+A)+(p*q+p*r+p*s+q*r+q*s+r*s+p+q+r+s+1)) by unfold U A; ring]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    have h₂ := h₁.trans_lt hd
    rw [mul_add] at h₂
    rw [Nat.sub_mul]
    have hu : 2*B*U = 2*B*p*q*r*s := by simp only [U,mul_assoc]
    omega
  have ha : 4^4*U^3 ≤ A^4 := by
    simpa only [pow_succ,pow_zero,mul_one,mul_assoc,mul_left_comm,mul_comm,U,A]
      using amgm4 (p*q*r) (p*q*s) (p*r*s) (q*r*s)
  have vd : 0 < 2*B-S := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos vd 4) (pow_pos pos 3))
  calc
    _ = ((2*B-S)*L)^4 * U^3 := by unfold U; ring
    _ ≤ (4*S)^4 * U^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left coef _)
    _ = S^4 * (4^4*U^3) := by ring
    _ ≤ S^4 * A^4 := Nat.mul_le_mul_left _ ha
    _ = (S*A)^4 := by ring
    _ ≤ ((2*B-S)*U)^4 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold U; ring

private lemma prefix3 {n a b c d f i j u p : ℕ} (pp : p.Prime)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hp : 49 ≤ p) (ha : p < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 81*7^f*13^i*47^j*p^u*a*b*c*d ∣ n) :
    121*weight 7 f*weight 13 i*weight 47 j*weight p u*(a+1)*(b+1)*(c+1) <
      162*7^f*13^i*47^j*p^u*a*b*c := by
  let F := 81*7^f*13^i*47^j*p^u
  have free {d : ℕ} (dp : d.Prime) (dh : p < d) : ¬d ∣ F := by
    have hn : ¬ d ∣ 81 := fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
      (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
    exact prime_step dp (prime_step dp (prime_step dp (prime_step dp hn (by decide) (by omega))
      (by decide) (by omega)) (by decide) (by omega)) pp.pos dh
  have p0 := pp.pos
  have fp : 0 < F := by unfold F; positivity
  have fb : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (free pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (free pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have sub := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fp pa.pos) pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [append_prime pc fc,append_prime pb fb,append_prime pa (free pa ha)] at sub
  unfold F at sub
  rw [sigBase pp hp] at sub
  simpa only [← mul_assoc,show 2*81 = 162 by decide] using sub

private lemma smallDigit (t : ℕ) : ∃ d ≤ 31, d%7 = t%7 ∧ Rep 81 d := by
  let ds : List ℕ := [1,3,9]
  have cert : ∀ i : Fin 7, ∃ v : Fin 32, v.val%7 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%7,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 81 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

set_option maxHeartbeats 1000000 in
private lemma general {f i j u p q r s t k l m o K : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 49 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (wide : 2 ≤ K) (two : K ∣ 2*(81*7^f*13^i*47^j))
    (multiple : K ∣ 121*weight 7 f*weight 13 i*weight 47 j)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 16 → x ≠ 9 →
      121*weight 7 f*weight 13 i*weight 47 j*weight p u*weight q k*weight r l*weight s m*weight t o =
       2*(81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o)+x → False)
    (size : 81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have initial : Span 19 (81*7^f*13^i) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f by omega)
    have base := start hi
    have h := repeat_power base (by decide : 0 < 7) (by decide : ¬7 ∣ 81)
      (dvd_mul_of_dvd_left (by decide : 81 ∣ 567) _) (by
        have z := Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)
        omega) smallDigit a
    rw [ha,pow_add,pow_one,← mul_assoc,mul_right_comm (81*7)]
    exact h
  have d₁ : 7371 ∣ 81*7^f*13^i := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (Nat.pow_dvd_pow 7 (show 1 ≤ f by omega))) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (47^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (p^u)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.le_self_pow (show 0 < f by omega).ne' 7))
    (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have mid := Nat.mul_le_mul lo (Nat.le_self_pow (show 0 < j from hj).ne' 47)
  have large := Nat.mul_le_mul mid (hp.trans (Nat.le_self_pow hu.ne' p))
  have pu : p < 10000 := by
    by_contra! h
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul mid (h.trans (Nat.le_self_pow hu.ne' p)))
      ((by omega : 10000 ≤ q).trans (Nat.le_self_pow hk.ne' q)))
      ((by omega : 10000 ≤ r).trans (Nat.le_self_pow hl.ne' r)))
      ((by omega : 10000 ≤ s).trans (Nat.le_self_pow hm.ne' s)))
      ((by omega : 10000 ≤ t).trans (Nat.le_self_pow ho.ne' t))) size
    norm_num at z
  have free {p : ℕ} (pp : p.Prime) (hp : 47 ≤ p) : ¬p ∣ 81*7^f*13^i := by
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
      (pp.dvd_of_dvd_pow (show p ∣ 3^4 from he))
  have f47 := free (by decide : Nat.Prime 47) le_rfl
  have fp : ¬p ∣ 81*7^f*13^i*47^j := prime_step pp (free pp (by omega)) (by decide) (by omega)
  have next {b : ℕ} (bp : b.Prime) (hb : p < b) : ¬b ∣ 81*7^f*13^i*47^j*p^u :=
    prime_step bp (prime_step bp (free bp (by omega)) (by decide) (by omega)) pp.pos hb
  have w₁ := grow initial d₁ (by decide) f47 (by omega) j
  have w₂ := grow w₁ d₂ pp.pos fp (by omega) u
  have eq := sigBase (f := f) (i := i) (j := j) (u := u) pp (by omega)
  refine regular w₂ d₃ (by omega) (by omega : 2 ≤ K) (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left two _)
    (by rw [eq]; exact dvd_mul_of_dvd_left multiple _) qp rp sp tp
    (next qp (by omega)) (next rp (by omega)) (next sp (by omega)) (next tp (by omega))
    (by omega) qr rs st hk hl hm ho (Or.inr (by omega)) ?_ size hw prim
  rw [eq]
  exact exclude

private lemma volume {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) : L^4 ≤ p*q*r*s ∧ L^5 ≤ p*q*r*s*t := by
  have bound := product_bound hd coef (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pp.pos qp.pos) rp.pos) sp.pos)
  have lt : L ≤ t := by
    by_contra! ht
    have small : p*q*r*s ≤ t^4 := by
      simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (by omega : p ≤ t) (by omega : q ≤ t)) (by omega : r ≤ t)) (by omega : s ≤ t)
    exact (Nat.pow_lt_pow_left ht (by decide : 4 ≠ 0)).not_ge (bound.trans small)
  exact ⟨bound,by rw [pow_succ]; exact Nat.mul_le_mul bound lt⟩

private lemma forbid {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (size : B*p*q*r*s*t < 10^21)
    (coef : (2*B-S)*L ≤ 4*S) (limit : 10^21 ≤ B*L^5) : False := by
  have z := limit.trans (Nat.mul_le_mul_left B (volume pp qp rp sp pq qr rs st hd coef).2)
  exact size.not_ge (by simpa only [← mul_assoc] using z)

private lemma count {a b c d w i j k l u F L Q : ℕ} (pos : 0 < Q) (limit : 10^21 ≤ F*L^5*Q^4)
    (ha : Q ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dw : d < w)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hu : 0 < u)
    (vol : L^5 ≤ a*b*c*d*w) (bound : F*a^i*b^j*c^k*d^l*w^u < 10^21) :
    i ≤ 4 ∧ j ≤ 4 ∧ k ≤ 4 ∧ l ≤ 4 ∧ u ≤ 4 := by
  have base {p e : ℕ} (hp : Q ≤ p) (he : 0 < e) : p*Q^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left F (base ha hi)) (base (by omega : Q ≤ b) hj))
    (base (by omega : Q ≤ c) hk)) (base (by omega : Q ≤ d) hl)) (base (by omega : Q ≤ w) hu)) bound
  have eq : F*(a*Q^(i-1))*(b*Q^(j-1))*(c*Q^(k-1))*(d*Q^(l-1))*(w*Q^(u-1)) =
      F*(a*b*c*d*w)*Q^((i-1)+(j-1)+(k-1)+(l-1)+(u-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  by_contra! hnot
  have hlower : 4 ≤ (i-1)+(j-1)+(k-1)+(l-1)+(u-1) := by omega
  have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left F vol)
    (Nat.pow_le_pow_right pos hlower)) h
  exact limit.not_gt (by simpa using h')


private lemma positive (p i : ℕ) : 0 < weight p i := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; omega

private lemma larger {p i : ℕ} (hi : 0 < i) : p^i < weight p i := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [weight]
  exact Nat.lt_add_of_pos_left (positive p i)

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 6%(M-T) && T%(M-T) != 18%(M-T) &&
     let u := T/(M-T)+1
     decide (2*10^21 ≤ M*u^2) || (List.range' 2 3).all fun i =>
       let a := T*weight u i
       let b := M*u^i
       a != b+2 && a != b+6 && a != b+18)

private lemma terminal {T M u i x : ℕ} (hx : x = 2 ∨ x = 6 ∨ x = 18)
    (hh : 18 < T) (hu : 0 < u) (hi : 0 < i) (ui : i ≤ 4)
    (size : M*u^i < 2*10^21) (eq : T*weight u i = M*u^i+x) (chk : last T M = true) : False := by
  have hle : T < M := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (u^i) bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [weight,mul_add] at eq
    simp only [Nat.succ_eq_add_one] at eq h
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true] at chk
  obtain ⟨⟨⟨a₂,a⟩,b⟩,d⟩ := chk.resolve_left hle.not_ge
  by_cases simple : i = 1
  · subst i
    simp [weight,mul_add] at eq
    have he : T = (M-T)*u+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl|rfl
    · exact a₂ hr
    · exact a hr
    · exact b hr
  have pos : 0 < M-T := by omega
  have lo : T/(M-T) < u := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [mul_comm]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [show 2+j = j+2 by omega] at eq
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (u^(j+1)))
    rw [mul_assoc (M-T),mul_comm u,← pow_succ,Nat.sub_mul]
    rw [weight,weight,mul_add,mul_add] at eq
    rw [show j+1+1 = j+2 by omega] at *
    have := Nat.le_mul_of_pos_right T (positive u j)
    omega
  have ub : u ≤ T/(M-T)+1 := by
    have h : M*(u-1) ≤ T*u := by
      apply le_of_mul_le_mul_right _ (pow_pos hu i)
      rw [mul_right_comm M,mul_assoc T]
      exact (Nat.mul_le_mul_right _ (show M*u^i ≤ T*weight u i by omega)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (single_ratio hu (le_refl u)))
    have hh' : (M-T)*(u-1) ≤ T := by
      rw [Nat.sub_mul,Nat.mul_sub T,mul_one]
      omega
    have h' := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact hh' : (u-1)*(M-T) ≤ T)
    omega
  have et : T/(M-T)+1 = u := by omega
  rw [et] at d
  have sz := (Nat.mul_le_mul_left M (Nat.pow_le_pow_right hu (by omega : 2 ≤ i))).trans_lt size
  have mem : i ∈ List.range' 2 3 := by simp; omega
  obtain ⟨⟨a₂',a'⟩,b'⟩ := d.resolve_left sz.not_ge i mem
  rcases hx with rfl|rfl|rfl
  · exact a₂' eq
  · exact a' eq
  · exact b' eq

private def viable (T : ℕ) : Bool := T%27 != 0 && T%7 != 0 && T%13 != 0 && T%47 != 0

set_option maxRecDepth 18000 in
private def primes : List ℕ :=
  [53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,
   131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,
   223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,
   311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,
   409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,
   503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,
   613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,
   719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,
   827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,
   941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,
   1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,
   1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,
   1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,
   1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,
   1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,
   1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,
   1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,
   1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,
   2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,
   2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,
   2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,
   2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,
   2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,
   2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,
   2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2809,2819,2833,2837,2843,2851,
   2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private lemma prime_list : primes =
    (List.range' 49 1476 2).filter (fun p => p.gcd (Nat.factorial 48) == 1) := by decide +kernel

private def stop (k T M a : ℕ) : Bool :=
  decide (2*10^21 ≤ M*a^k ∨ T*a^k ≤ M*(a-1)^k)

private def visit (k v T M : ℕ) (key : ℕ → Bool) (f : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => stop k T M 3001
  | p::ps => stop k T M p || ((!key p || decide (p < v+2 ∨ M*p ≤ T*(p+1)) ||
      if k = 2 ∧ 2*10^21 ≤ M*p*p*p then last (T*(p+1)) (M*p) else
      (List.range' 1 4).all (fun i =>
        decide (2*10^21 ≤ M*p^i*p^(k-1)) || !viable (T*weight p i) || f p i)) && visit k v T M key f ps)

private def pass (d b k v p : ℕ) :=
  if k = 3 then decide ((v*37+p)%d = b/4)
  else if k = 2 then decide ((p/2)%4 = b%4)
  else true

private def walk (d b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, T, M => last T M
  | k+1, v, T, M => decide (M ≤ T) ||
      visit (k+2) v T M (pass d b (k+1) v) (fun p i => walk d b k p (T*weight p i) (M*p^i)) primes

private lemma viable_of_dvd {T W M x : ℕ} (hx : x = 2 ∨ x = 6 ∨ x = 18)
    (eq : W = M+x) (m27 : 27 ∣ M) (m7 : 7 ∣ M) (m13 : 13 ∣ M) (m47 : 47 ∣ M)
    (div : T ∣ W) : viable T = true := by
  simp only [viable,Bool.and_eq_true,bne_iff_ne]
  have avoid {p : ℕ} (d : p ∣ M) (n : ¬p ∣ x) (h : T%p = 0) : False := by
    have w := dvd_trans (Nat.dvd_of_mod_eq_zero h) div
    rw [eq] at w
    exact n ((Nat.dvd_add_right d).mp w)
  refine ⟨⟨⟨avoid m27 ?_, avoid m7 ?_⟩, avoid m13 ?_⟩, avoid m47 ?_⟩ <;>
    rcases hx with rfl|rfl|rfl <;> decide

private def Ratio (k p W N : ℕ) : Prop :=
  N < W ∧ ∀ a, 1 < a → a ≤ p → a^k ≤ N ∧ W*(a-1)^k ≤ a^k*N

private lemma ratio_one {p i : ℕ} (pp : 0 < p) (hi : 0 < i) : Ratio 1 p (weight p i) (p^i) := by
  refine ⟨larger hi,fun a ha ap => ?_⟩
  rw [pow_one,pow_one]
  exact ⟨ap.trans (Nat.le_self_pow hi.ne' _),single_ratio pp ap⟩

private lemma prepend {p i q k W N : ℕ} (pp : 0 < p) (hi : 0 < i) (pq : p ≤ q)
    (rest : Ratio k q W N) : Ratio (k+1) p (weight p i*W) (p^i*N) := by
  obtain ⟨hw,h⟩ := rest
  refine ⟨(Nat.mul_lt_mul_of_pos_left hw (pow_pos pp i)).trans_le (Nat.mul_le_mul_right W (larger hi).le),?_⟩
  intro a ha ap
  obtain ⟨low,upper⟩ := h a ha (ap.trans pq)
  rw [pow_succ',pow_succ']
  refine ⟨Nat.mul_le_mul (ap.trans (Nat.le_self_pow hi.ne' _)) low,?_⟩
  simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul (single_ratio (i := i) pp ap) upper

private lemma valid {k p W N M T : ℕ} (ratio : Ratio k p W N)
    (size : M*N < 2*10^21) (ab : M*N < T*W) {a : ℕ} (ha : 1 < a) (ap : a ≤ p) :
    stop k T M a = false := by
  obtain ⟨low,high⟩ := ratio.2 a ha ap
  have x := Nat.mul_lt_mul_of_pos_right ab (pow_pos (Nat.sub_pos_of_lt ha) k)
  rw [mul_assoc T,mul_right_comm M] at x
  have y := x.trans_le (Nat.mul_le_mul_left _ high)
  rw [← mul_assoc T] at y
  have lt := lt_of_mul_lt_mul_right y (Nat.zero_le N)
  have lt' := (Nat.mul_le_mul_left M low).trans_lt size
  simp only [stop,decide_eq_false_iff_not]
  omega

private lemma visit_ok {k v T M p i : ℕ} {key : ℕ → Bool} {f : ℕ → ℕ → Bool} {xs : List ℕ}
    (sorted : xs.Pairwise (· < ·)) (small : ∀ a ∈ xs, 1 < a ∧ a < 3001)
    (fast : k = 2 → i = 1 → last (T*(p+1)) (M*p) = true → f p i = true)
    (ok : visit k v T M key f xs = true) (hit : key p = true)
    (mem : p ∈ xs ∨ 3001 ≤ p)
    (go : ∀ a, 1 < a → a ≤ p → stop k T M a = false)
    (growth : T*(p+1) < M*p) (gap : v+2 ≤ p) (hi : 1 ≤ i) (cap : i ≤ 4)
    (sz : M*p^i*p^(k-1) < 2*10^21) (good : viable (T*weight p i) = true) : f p i = true := by
  induction xs with
  | nil =>
    have h := mem.resolve_left (by simp)
    rw [visit,go 3001 (by decide) h] at ok
    contradiction
  | cons a xs ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp sorted
    obtain ⟨lo,up⟩ := small a (by simp)
    have le : a ≤ p := by
      rcases mem with m|m
      · rcases List.mem_cons.mp m with rfl|m
        · omega
        exact (h p m).le
      omega
    rw [visit,go a lo le,Bool.false_or,Bool.and_eq_true] at ok
    rcases mem with m|m
    · rcases List.mem_cons.mp m with rfl|m
      · have im : i ∈ List.range' 1 4 := by simp; omega
        have test := ok.1
        simp only [hit,Bool.not_true,gap.not_gt,growth.not_ge,or_self,decide_false,Bool.false_or] at test
        split at test
        · rename_i hs
          have one : i = 1 := by
            by_contra h
            have h₂ := Nat.pow_le_pow_right (show 0 < p by omega) (show 2 ≤ i by omega)
            rw [hs.1,show 2-1=1 by decide,pow_one] at sz
            have y := lt_of_le_of_lt (Nat.mul_le_mul_right p (Nat.mul_le_mul_left M h₂)) sz
            rw [sq,← mul_assoc] at y
            exact hs.2.not_gt y
          exact fast hs.1 one test
        · simpa only [sz.not_ge,decide_false,good,Bool.not_true,Bool.false_or] using List.all_eq_true.mp test i im
      exact ih hs (fun a ma => small a (List.mem_cons_of_mem _ ma)) ok.2 (Or.inl m)
    exact ih hs (fun a ma => small a (List.mem_cons_of_mem _ ma)) ok.2 (Or.inr m)

private lemma ratio_gap {p i T M N W x : ℕ} (hi : 0 < i) (hu : x < T) (tail : N < W)
    (eq : T*weight p i*W = M*p^i*N+x) : T*(p+1) < M*p := by
  have lt : T*weight p i < M*p^i := by
    by_contra! bad
    have g := Nat.mul_le_mul_right N bad
    have h := Nat.mul_le_mul_left (T*weight p i) tail
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at h
    have q := Nat.le_mul_of_pos_right T (positive p i)
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have z : p^i*(p+1) ≤ weight p (i+1) := by
    rw [weight,mul_add,mul_one,← pow_succ,add_comm (weight p i)]
    exact Nat.add_le_add_left (show p^i ≤ weight p i from by cases i with
      | zero => simp [weight]
      | succ j => exact (larger (Nat.succ_pos j)).le) _
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left T z) lt
  rw [mul_comm (p^i),← mul_assoc,pow_succ',← mul_assoc] at h
  exact lt_of_mul_lt_mul_right h (Nat.zero_le _)

private lemma advance {d b k v T M p i q W N x : ℕ} (h : walk d b (k+1) v T M = true)
    (key : pass d b (k+1) v p = true)
    (pp : p.Prime) (lo : 49 ≤ p) (gap : v+2 ≤ p) (hi : 0 < i) (cap : i ≤ 4)
    (pq : p ≤ q) (tail : Ratio (k+1) q W N)
    (eq : T*weight p i*W = M*p^i*N+x) (hx : 0 < x) (up : x < T)
    (sz : M*p^i*N < 2*10^21) (good : viable (T*weight p i) = true) :
    walk d b k p (T*weight p i) (M*p^i) = true := by
  have growth := ratio_gap hi up tail.1 eq
  have r := prepend pp.pos hi pq tail
  rw [mul_assoc T,mul_assoc M] at eq
  rw [mul_assoc M] at sz
  have lt : T < M := by
    by_contra! bad
    have y := Nat.mul_le_mul_left T r.1
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at y
    have z := Nat.mul_le_mul_right (p^i*N) bad
    omega
  have mem : p ∈ primes ∨ 3001 ≤ p := by
    by_cases h : 3001 ≤ p
    · exact Or.inr h
    left
    rw [prime_list,List.mem_filter,beq_iff_eq]
    have odd := pp.eq_two_or_odd
    refine ⟨?_,pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)⟩
    rw [List.mem_range']
    exact ⟨(p-49)/2,by omega,by omega⟩
  have sorted : primes.Pairwise (· < ·) := by
    rw [prime_list]
    exact List.Pairwise.filter _ (List.pairwise_lt_range' 2 (by decide))
  have small : ∀ a ∈ primes, 1 < a ∧ a < 3001 := by
    intro a ha
    rw [prime_list,List.mem_filter,List.mem_range'] at ha
    obtain ⟨⟨l,hh,rfl⟩,_⟩ := ha
    omega
  rw [walk,show decide (M ≤ T) = false by simp [lt.not_ge],Bool.false_or] at h
  have fast : k+2 = 2 → i = 1 → last (T*(p+1)) (M*p) = true →
      walk d b k p (T*weight p i) (M*p^i) = true := by
    intro h hi c
    have hz : k = 0 := by omega
    subst k i
    simpa [walk,weight,add_comm 1] using c
  apply visit_ok sorted small fast h key mem (fun a ha ap => valid r sz (by omega) ha ap) growth gap hi cap _ good
  have low := (tail.2 p (by omega) pq).1
  rw [show k+2-1 = k+1 by omega,mul_assoc M]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ low)).trans_lt sz
set_option maxHeartbeats 1400000 in
private lemma exceptional {p q r s t u k l m o F S L d : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 49 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*F*p*q*r*s)
    (size : F*p^u*q^k*r^l*s^m*t^o < 10^21)
    (coef : (2*F-S)*L ≤ 4*S) (limit : 10^21 ≤ F*L^5*49^4)
    (fb : 115479 ∣ F) (sh : 18 < S) (dp : 0 < d) (cert : ∀ b < d*4, walk d b 4 47 S (2*F) = true)
    (x : ℕ) (xx : x = 2 ∨ x = 6 ∨ x = 18)
    (e : S*weight p u*weight q k*weight r l*weight s m*weight t o =
      2*(F*p^u*q^k*r^l*s^m*t^o)+x) : False := by
  have vol := volume pp qp rp sp pq qr rs st sub coef
  obtain ⟨cu,ck,cl,cm,co⟩ := count (by decide) limit hp (by omega) (by omega) (by omega)
    (by omega) hu hk hl hm ho vol.2 size
  have hx : 0 < x := by omega
  have db : 115479 ∣ 2*(F*p^u*q^k*r^l*s^m*t^o) := by
    apply dvd_mul_of_dvd_right
    iterate 5 apply dvd_mul_of_dvd_left
    exact fb
  have ok {a : ℕ} (ha : a ∣ S*weight p u*weight q k*weight r l*weight s m*weight t o) :=
    viable_of_dvd xx e ((by decide : 27 ∣ 115479).trans db) ((by decide : 7 ∣ 115479).trans db)
      ((by decide : 13 ∣ 115479).trans db) ((by decide : 47 ∣ 115479).trans db) ha
  have z := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at e z
  have rt := ratio_one tp.pos ho
  have ts := prepend sp.pos hm (by omega) rt
  have tr := prepend rp.pos hl (by omega) ts
  have tq := prepend qp.pos hk (by omega) tr
  have gs : x < S := by omega
  have gp := gs.trans_le (Nat.le_mul_of_pos_right S (positive p u))
  have gq := gp.trans_le (Nat.le_mul_of_pos_right _ (positive q k))
  have gr := gq.trans_le (Nat.le_mul_of_pos_right _ (positive r l))
  have gt := gr.trans_le (Nat.le_mul_of_pos_right _ (positive s m))
  have vp := ok (a := S*weight p u) (by
    iterate 4 apply dvd_mul_of_dvd_left
    exact dvd_refl _)
  have vq := ok (a := S*weight p u*weight q k) (by
    iterate 3 apply dvd_mul_of_dvd_left
    exact dvd_refl _)
  have vr := ok (a := S*weight p u*weight q k*weight r l) (by
    iterate 2 apply dvd_mul_of_dvd_left
    exact dvd_refl _)
  have vs := ok (a := S*weight p u*weight q k*weight r l*weight s m) (dvd_mul_right ..)
  have hg := Nat.mod_lt (p*37+q) dp
  have test := cert ((p*37+q)%d*4+(r/2)%4) (by omega)
  have cp := advance test (by simp [pass]) pp hp hp hu cu (by omega) tq (by simpa only [← mul_assoc] using e) hx gs
    (by simpa only [← mul_assoc] using z) vp
  have cq := advance cp (by simp [pass]; omega) qp (by omega) pq hk ck (by omega) tr (by simpa only [← mul_assoc] using e) hx gp
    (by simpa only [← mul_assoc] using z) vq
  have cr := advance cq (by simp [pass]) rp (by omega) qr hl cl (by omega) ts (by simpa only [← mul_assoc] using e) hx gq
    (by simpa only [← mul_assoc] using z) vr
  have cs := advance cr (by simp [pass]) sp (by omega) rs hm cm (by omega) rt e hx gr z vs
  have big := (((sh.trans_le (Nat.le_mul_of_pos_right S (positive p u))).trans_le
    (Nat.le_mul_of_pos_right _ (positive q k))).trans_le (Nat.le_mul_of_pos_right _ (positive r l))).trans_le
    (Nat.le_mul_of_pos_right _ (positive s m))
  exact terminal xx big tp.pos ho co z e cs


private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))


private def admissible (f i j : ℕ) : Prop :=
  let F := 81*7^f*13^i*47^j
  let S := 121*weight 7 f*weight 13 i*weight 47 j
  let K := Nat.gcd (2*F) S
  S < 2*F → F*(4*S/(2*F-S))^5 < 10^21 →
    2 ≤ K ∧ (K = 14 ∨ 18 < K ∨
    (f = 1 ∧ i = 2 ∧ j = 1 ∧ K = 18) ∨
    (f = 1 ∧ i = 2 ∧ j = 2 ∧ K = 6) ∨
    (f = 1 ∧ i = 2 ∧ j = 4 ∧ K = 6) ∨
    (f = 1 ∧ i = 4 ∧ j = 1 ∧ K = 6) ∨
    (f = 1 ∧ i = 4 ∧ j = 2 ∧ K = 2) ∨
    (f = 1 ∧ i = 6 ∧ j = 1 ∧ K = 6) ∨
    (f = 2 ∧ i = 2 ∧ j = 2 ∧ K = 9) ∨
    (f = 2 ∧ i = 4 ∧ j = 1 ∧ K = 18) ∨
    (f = 3 ∧ i = 2 ∧ j = 1 ∧ K = 18) ∨
    (f = 3 ∧ i = 2 ∧ j = 2 ∧ K = 6) ∨
    (f = 3 ∧ i = 4 ∧ j = 1 ∧ K = 6) ∨
    (f = 4 ∧ i = 2 ∧ j = 1 ∧ K = 18))

private instance (f i j : ℕ) : Decidable (admissible f i j) := by
  unfold admissible
  dsimp only
  infer_instance

set_option maxHeartbeats 4000000 in
private lemma cases47 {f i j : ℕ} (hf : 1 ≤ f) (uf : f < 6) (hi : 2 ≤ i)
    (ui : i < 8) (hj : 1 ≤ j) (uj : j < 5) : admissible f i j := by
  have tab : ∀ f : Fin 5, ∀ i : Fin 6, ∀ j : Fin 4,
      admissible (f.val+1) (i.val+2) (j.val+1) := by decide +kernel
  have ok := tab ⟨f-1,by omega⟩ ⟨i-2,by omega⟩ ⟨j-1,by omega⟩
  simpa only [Nat.sub_add_cancel hf,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using ok

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert121 : ∀ b < 4, walk 1 b 4 47 8502912 9007362 = true := by
  have check0 : walk 1 0 4 47 8502912 9007362 = true := by decide +kernel
  have check1 : walk 1 1 4 47 8502912 9007362 = true := by decide +kernel
  have check2 : walk 1 2 4 47 8502912 9007362 = true := by decide +kernel
  have check3 : walk 1 3 4 47 8502912 9007362 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert122 : ∀ b < 4, walk 1 b 4 47 399814008 423346014 = true := by
  have check0 : walk 1 0 4 47 399814008 423346014 = true := by decide +kernel
  have check1 : walk 1 1 4 47 399814008 423346014 = true := by decide +kernel
  have check2 : walk 1 2 4 47 399814008 423346014 = true := by decide +kernel
  have check3 : walk 1 3 4 47 399814008 423346014 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert124 : ∀ b < 4, walk 1 b 4 47 883197646584 935171344926 = true := by
  have check0 : walk 1 0 4 47 883197646584 935171344926 = true := by decide +kernel
  have check1 : walk 1 1 4 47 883197646584 935171344926 = true := by decide +kernel
  have check2 : walk 1 2 4 47 883197646584 935171344926 = true := by decide +kernel
  have check3 : walk 1 3 4 47 883197646584 935171344926 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert141 : ∀ b < 4, walk 1 b 4 47 1437642624 1522244178 = true := by
  have check0 : walk 1 0 4 47 1437642624 1522244178 = true := by decide +kernel
  have check1 : walk 1 1 4 47 1437642624 1522244178 = true := by decide +kernel
  have check2 : walk 1 2 4 47 1437642624 1522244178 = true := by decide +kernel
  have check3 : walk 1 3 4 47 1437642624 1522244178 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert142 : ∀ b < 4, walk 1 b 4 47 67599154216 71545476366 = true := by
  have check0 : walk 1 0 4 47 67599154216 71545476366 = true := by decide +kernel
  have check1 : walk 1 1 4 47 67599154216 71545476366 = true := by decide +kernel
  have check2 : walk 1 2 4 47 67599154216 71545476366 = true := by decide +kernel
  have check3 : walk 1 3 4 47 67599154216 71545476366 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert161 : ∀ b < 4, walk 1 b 4 47 242962253952 257259266082 = true := by
  have check0 : walk 1 0 4 47 242962253952 257259266082 = true := by decide +kernel
  have check1 : walk 1 1 4 47 242962253952 257259266082 = true := by decide +kernel
  have check2 : walk 1 2 4 47 242962253952 257259266082 = true := by decide +kernel
  have check3 : walk 1 3 4 47 242962253952 257259266082 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert222 : ∀ b < 4, walk 1 b 4 47 2848674807 2963422098 = true := by
  have check0 : walk 1 0 4 47 2848674807 2963422098 = true := by decide +kernel
  have check1 : walk 1 1 4 47 2848674807 2963422098 = true := by decide +kernel
  have check2 : walk 1 2 4 47 2848674807 2963422098 = true := by decide +kernel
  have check3 : walk 1 3 4 47 2848674807 2963422098 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert241 : ∀ b < 4, walk 1 b 4 47 10243203696 10655709246 = true := by
  have check0 : walk 1 0 4 47 10243203696 10655709246 = true := by decide +kernel
  have check1 : walk 1 1 4 47 10243203696 10655709246 = true := by decide +kernel
  have check2 : walk 1 2 4 47 10243203696 10655709246 = true := by decide +kernel
  have check3 : walk 1 3 4 47 10243203696 10655709246 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert321 : ∀ b < 20, walk 5 b 4 47 425145600 441360738 = true := by
  have check0 : walk 5 0 4 47 425145600 441360738 = true := by decide +kernel
  have check1 : walk 5 1 4 47 425145600 441360738 = true := by decide +kernel
  have check2 : walk 5 2 4 47 425145600 441360738 = true := by decide +kernel
  have check3 : walk 5 3 4 47 425145600 441360738 = true := by decide +kernel
  have check4 : walk 5 4 4 47 425145600 441360738 = true := by decide +kernel
  have check5 : walk 5 5 4 47 425145600 441360738 = true := by decide +kernel
  have check6 : walk 5 6 4 47 425145600 441360738 = true := by decide +kernel
  have check7 : walk 5 7 4 47 425145600 441360738 = true := by decide +kernel
  have check8 : walk 5 8 4 47 425145600 441360738 = true := by decide +kernel
  have check9 : walk 5 9 4 47 425145600 441360738 = true := by decide +kernel
  have check10 : walk 5 10 4 47 425145600 441360738 = true := by decide +kernel
  have check11 : walk 5 11 4 47 425145600 441360738 = true := by decide +kernel
  have check12 : walk 5 12 4 47 425145600 441360738 = true := by decide +kernel
  have check13 : walk 5 13 4 47 425145600 441360738 = true := by decide +kernel
  have check14 : walk 5 14 4 47 425145600 441360738 = true := by decide +kernel
  have check15 : walk 5 15 4 47 425145600 441360738 = true := by decide +kernel
  have check16 : walk 5 16 4 47 425145600 441360738 = true := by decide +kernel
  have check17 : walk 5 17 4 47 425145600 441360738 = true := by decide +kernel
  have check18 : walk 5 18 4 47 425145600 441360738 = true := by decide +kernel
  have check19 : walk 5 19 4 47 425145600 441360738 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert322 : ∀ b < 12, walk 3 b 4 47 19990700400 20743954686 = true := by
  have check0 : walk 3 0 4 47 19990700400 20743954686 = true := by decide +kernel
  have check1 : walk 3 1 4 47 19990700400 20743954686 = true := by decide +kernel
  have check2 : walk 3 2 4 47 19990700400 20743954686 = true := by decide +kernel
  have check3 : walk 3 3 4 47 19990700400 20743954686 = true := by decide +kernel
  have check4 : walk 3 4 4 47 19990700400 20743954686 = true := by decide +kernel
  have check5 : walk 3 5 4 47 19990700400 20743954686 = true := by decide +kernel
  have check6 : walk 3 6 4 47 19990700400 20743954686 = true := by decide +kernel
  have check7 : walk 3 7 4 47 19990700400 20743954686 = true := by decide +kernel
  have check8 : walk 3 8 4 47 19990700400 20743954686 = true := by decide +kernel
  have check9 : walk 3 9 4 47 19990700400 20743954686 = true := by decide +kernel
  have check10 : walk 3 10 4 47 19990700400 20743954686 = true := by decide +kernel
  have check11 : walk 3 11 4 47 19990700400 20743954686 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert341 : ∀ b < 4, walk 1 b 4 47 71882131200 74589964722 = true := by
  have check0 : walk 1 0 4 47 71882131200 74589964722 = true := by decide +kernel
  have check1 : walk 1 1 4 47 71882131200 74589964722 = true := by decide +kernel
  have check2 : walk 1 2 4 47 71882131200 74589964722 = true := by decide +kernel
  have check3 : walk 1 3 4 47 71882131200 74589964722 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3

set_option maxRecDepth 22000 in
set_option maxHeartbeats 80000000 in
private lemma cert421 : ∀ b < 12, walk 3 b 4 47 2977082064 3089525166 = true := by
  have check0 : walk 3 0 4 47 2977082064 3089525166 = true := by decide +kernel
  have check1 : walk 3 1 4 47 2977082064 3089525166 = true := by decide +kernel
  have check2 : walk 3 2 4 47 2977082064 3089525166 = true := by decide +kernel
  have check3 : walk 3 3 4 47 2977082064 3089525166 = true := by decide +kernel
  have check4 : walk 3 4 4 47 2977082064 3089525166 = true := by decide +kernel
  have check5 : walk 3 5 4 47 2977082064 3089525166 = true := by decide +kernel
  have check6 : walk 3 6 4 47 2977082064 3089525166 = true := by decide +kernel
  have check7 : walk 3 7 4 47 2977082064 3089525166 = true := by decide +kernel
  have check8 : walk 3 8 4 47 2977082064 3089525166 = true := by decide +kernel
  have check9 : walk 3 9 4 47 2977082064 3089525166 = true := by decide +kernel
  have check10 : walk 3 10 4 47 2977082064 3089525166 = true := by decide +kernel
  have check11 : walk 3 11 4 47 2977082064 3089525166 = true := by decide +kernel
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11

set_option maxHeartbeats 4500000 in
private lemma finish {f i j u p q r s t k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 49 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*47^w*p^1*q*r*s*t ∣ 81*7^f*13^i*47^j*p^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 47 hw))
        (Nat.pow_dvd_pow p hu)) (one hk)) (one hl)) (one hm)) (one ho)
  have sub {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      121*weight 7 g*weight 13 v*weight 47 w*(p+1)*(q+1)*(r+1)*(s+1) <
        2*(81*7^g*13^v*47^w)*p*q*r*s := by
    have z := prefix3 pp qp rp sp (by omega) (by omega) (by omega) (by omega) (by omega)
      pos prim (dv hg hv hw)
    simpa only [weight,Nat.reduceAdd,pow_one,add_comm 1,← mul_assoc,show 2*81 = 162 by decide] using z
  have fits {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*47^w*p*q*r*s*t < 10^21 := by
    simpa only [pow_one] using lt_of_le_of_lt (Nat.le_of_dvd pos (dv hg hv hw)) size
  by_cases big : 8 ≤ i
  · exact forbid (S := 41060621568384) (B := 21738407983929) (L := 67) pp qp rp sp pq qr rs st
      (sub (v := 8) (w := 1) (g := 1) (by omega) (by omega) (by omega))
      (fits (v := 8) (w := 1) (g := 1) (by omega) (by omega) (by omega)) (by decide) (by decide)
  by_cases h : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7
  · refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 14)
      (by decide) ?_ ?_ ?_ size hw prim
    · rw [← mul_assoc,← mul_assoc]
      iterate 2 apply dvd_mul_of_dvd_left
      rw [← mul_assoc]
      exact Nat.mul_dvd_mul (dvd_mul_right 2 81) (dvd_pow_self 7 (by omega))
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rcases h with rfl|rfl|rfl|rfl <;> decide
    · intro x hx xb dv n r
      omega
  by_cases bigf : 6 ≤ f
  · exact forbid (S := 145885524048) (B := 75693366567) (L := 106) pp qp rp sp pq qr rs st
      (sub (v := 2) (w := 1) (g := 6) (by omega) (by omega) (by omega))
      (fits (v := 2) (w := 1) (g := 6) (by omega) (by omega) (by omega)) (by decide) (by decide)
  by_cases bigj : 5 ≤ j
  · exact forbid (S := 41510289566592) (B := 21976526605761) (L := 67) pp qp rp sp pq qr rs st
      (sub (v := 2) (w := 5) (g := 1) (by omega) (by omega) (by omega))
      (fits (v := 2) (w := 5) (g := 1) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have spec := cases47 hf (by omega) (by omega : 2 ≤ i) (by omega) hj (by omega)
  let F := 81*7^f*13^i*47^j
  let S := 121*weight 7 f*weight 13 i*weight 47 j
  have sub₁ : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*F*p*q*r*s := sub le_rfl le_rfl le_rfl
  have fit₁ : F*p*q*r*s*t < 10^21 := fits le_rfl le_rfl le_rfl
  have lt : S < 2*F := drop (drop (drop (drop sub₁)))
  let L := 4*S/(2*F-S)
  have coef : (2*F-S)*L ≤ 4*S := Nat.mul_div_le _ _
  have b := volume pp qp rp sp pq qr rs st sub₁ coef
  have fit₂ : F*L^5 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left F b.2)
    (by simpa only [mul_assoc] using fit₁)
  obtain ⟨wide,cs⟩ := spec lt fit₂
  refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho wide
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) ?_ size hw prim
  intro x hx xb dx nt nf n4 n8 n10 n16 n9 eq
  rcases cs with h14|h18|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩|⟨rfl,rfl,rfl,he⟩
  · rw [h14] at dx
    omega
  · exact (lt_irrefl 18) (lt_of_lt_of_le h18 ((Nat.le_of_dvd hx dx).trans (by omega)))
  · rw [he] at dx
    exact exceptional (d := 1) (S := 8502912) (F := 4503681) (L := 67) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert121 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 399814008) (F := 211673007) (L := 67) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert122 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 883197646584) (F := 467585672463) (L := 67) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert124 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 1437642624) (F := 761122089) (L := 67) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert141 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 67599154216) (F := 35772738183) (L := 68) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert142 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 242962253952) (F := 128629633041) (L := 67) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert161 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 2848674807) (F := 1481711049) (L := 99) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert222 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 10243203696) (F := 5327854623) (L := 99) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert241 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 5) (S := 425145600) (F := 220680369) (L := 104) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert321 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 3) (S := 19990700400) (F := 10371977343) (L := 106) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert322 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 1) (S := 71882131200) (F := 37294982361) (L := 106) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert341 x (by omega) eq
  · rw [he] at dx
    exact exceptional (d := 3) (S := 2977082064) (F := 1544762583) (L := 105) pp qp rp sp tp hp
      pq qr rs st hu hk hl hm ho sub₁ size (by decide) (by decide) (by decide) (by decide)
      (by decide) cert421 x (by omega) eq

end Five47

open Five47 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  rintro xs ys ⟨hxs,hys,hlen⟩ _
  obtain ⟨⟨p,u⟩,ys₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp h₄
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hu,pq,_,qp,_,hk,qr,_,rp,_,hl,rs,_,sp,_,hm,st,_,tp,_,ho⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact finish pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho
