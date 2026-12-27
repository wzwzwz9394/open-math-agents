import OMAReductions.R_oeis_a360209_R1

/-!
# Density of opportunities and shifted smooth numbers in A360209

Reduction of the direct surjectivity step R1.H1. Credit: @bjquinn.

Each available prime p in an adjacent sum gives an upper bound p*(n+64)^6
on the chosen term. This uses all three selection conditions. A prime not
dividing the product of the prefix provides a fresh cofactor. A simultaneous
product and height induction keeps that prime polynomially small.

If m is missed, consider active positions with second term y and successor z.
The known bound on small y handles the polynomial range. For larger y the
successor is small by the new cofactor bound. H2 forces a large decrease in
the logarithm of the pair maximum between two such visits at short distance.
The logarithm increases by at most one per step in the chosen base, so these
visits have zero upper density. This contradicts H1.

H1 and H2 below are hypotheses. H2 is an arithmetic question about bounded
paths, with no sequence-specific definitions. H1 concerns position counts
and imposes no size windows on the second terms.
-/

open OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1
namespace OMA.R_oeis_a360209_R1_H1_R2

/- The invariant, shift lemmas, and blocked sums follow @Oceanswave (R1.H2)
and @MonMothma1ABY (#374623, notes #3178616 and #3178883).
The greedy cofactor estimate below is new. -/

lemma chooseStep (L : List ℕ) {p : ℕ} (hp : p.Prime)
    (hs : p ∣ L.getD 0 0 + L.getD 1 0) (hx : ¬p ∣ L.getD 1 0) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd (L.getD 1 0 + L.getD 0 0) ∧
    (next L).gcd (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ next L + L.getD 0 0 ∧
      ¬q ∣ L.getD 0 0 := by
  have := Nat.lt_pow_self (n := L.sum + 1) hp.one_lt
  have hy := (hp.coprime_iff_not_dvd.2 fun h => hx ((Nat.dvd_add_right h).1 hs)).pow_left (L.sum + 1)
  obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd (show p ^ (L.sum + 1) + L.getD 0 0 ≠ 1 by omega)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < m.gcd (L.getD 1 0 + L.getD 0 0) ∧
      m.gcd (L.getD 1 0) = 1 ∧ ∃ q : ℕ, q.Prime ∧ q ∣ m + L.getD 0 0 ∧ ¬q ∣ L.getD 0 0})
    ⟨_, by omega, fun h => by have := L.le_sum_of_mem h; omega,
      hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
        (Nat.dvd_gcd (dvd_pow_self p (by omega)) (by rwa [add_comm]))),
      (hp.coprime_iff_not_dvd.2 hx).pow_left _, q, hq, hqs,
      fun d => hq.not_dvd_one (Nat.coprime_add_self_left.2 hy ▸ Nat.dvd_gcd hqs d)⟩

lemma validStep (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    1 < (next (terms k)).gcd ((terms k).getD 1 0 + (terms k).getD 0 0) ∧
    (next (terms k)).gcd ((terms k).getD 1 0) = 1 ∧
    ∃ q : ℕ, q.Prime ∧ q ∣ next (terms k) + (terms k).getD 0 0 ∧ ¬q ∣ (terms k).getD 0 0 := by
  induction k with
  | zero => exact chooseStep _ Nat.prime_three (by decide) (by decide)
  | succ k ih =>
    obtain ⟨_, hq, hs, hn⟩ := ih.2.2.2.2
    exact chooseStep _ hq hs hn

lemma fresh : OMA.R_oeis_a360209_R1.H2 := by
  exact fun k => ⟨(validStep k).1, (validStep k).2.1⟩

lemma pos (n : ℕ) : 0 < a n := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> simp [a, terms]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [a_add_three]
    exact (fresh k).1

lemma newest (n : ℕ) : (terms n).getD 0 0 = a (n+2) := by
  cases n with
  | zero => exact a_two.symm
  | succ n => exact (a_add_three n).symm

lemma previous (n : ℕ) : (terms n).getD 1 0 = a (n+1) := by
  cases n with
  | zero => exact a_one.symm
  | succ n => exact newest n

lemma skip (n : ℕ) : (a (n+1)).Coprime (a (n+3)) := by
  rw [a_add_three, ← previous, Nat.coprime_comm]
  exact (validStep n).2.2.2.1

lemma force (m n : ℕ) (hm : 0 < m) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hs : 1 < Nat.gcd m (a (n+1) + a (n+2))) (hx : m.Coprime (a (n+1)))
    (hw : ∃ p : ℕ, p.Prime ∧ p ∣ m + a (n+2) ∧ ¬ p ∣ a (n+2)) : a (n+3) < m := by
  have hmem : m ∉ terms n := by
    clear hs hx hw
    induction n with
    | zero =>
      have h1 := hmiss 1 (by decide)
      have h2 := hmiss 2 (by decide)
      rw [a_one] at h1
      rw [a_two] at h2
      simp [terms, h1.symm, h2.symm]
    | succ n ih =>
      rw [terms, ← a_add_three]
      intro h
      exact (List.mem_cons.mp h).elim (hmiss (n+3) (by omega)).symm ih
  refine lt_of_le_of_ne ?_ (hmiss _ (by omega))
  rw [a_add_three, next]
  apply Nat.sInf_le
  rw [← previous n] at hs hx
  rw [← newest n] at hs hw
  exact ⟨hm, hmem, hs, hx, hw⟩

lemma plentiful (u : ℕ) (hu : 64 ≤ u) :
    4*u^3 < (u^6).primesLE.card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hu' : (64 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (1 : ℝ) < u := by linarith
  have h6 : (1 : ℝ) < (u:ℝ)^6 := one_lt_pow₀ h1 (by decide)
  have hl : Real.log ((u:ℝ)^6) ≤ 6*u := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < (u:ℝ) by linarith)]
  have ha : Real.log ((u:ℝ)^6+1) ≤ 7*u := by
    have he : (u:ℝ)^6+1 ≤ (u:ℝ)^7 := by
      rw [pow_succ]
      nlinarith
    apply (Real.log_le_log (by positivity) he).trans
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < (u:ℝ) by linarith)]
  have hb := Chebyshev.pi_ge (u^6)
  push_cast at hb
  suffices (4:ℝ)*u^3 < ((u^6).primeCounting:ℝ) by exact_mod_cast this
  apply lt_of_lt_of_le _ hb
  apply (lt_div_iff₀ (Real.log_pos h6)).mpr
  have h2 : (64:ℝ) < (u:ℝ)^2 := by nlinarith
  have h3 : (1:ℝ) < (u:ℝ)^3 := one_lt_pow₀ h1 (by decide)
  linarith only [ha, mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*(u:ℝ)^3 by positivity),
    mul_lt_mul_of_pos_right Real.log_two_gt_d9 (show 0 < (u:ℝ)^6 by positivity),
    mul_lt_mul_of_pos_right h2 (show 0 < (u:ℝ)^4 by positivity),
    mul_lt_mul_of_pos_right h3 (show 0 < (u:ℝ) by linarith)]

lemma spare (u P : ℕ) (hu : 64 ≤ u) (hp : 0 < P) (hP : P ≤ 2^(4*u^3)) :
    ∃ t : ℕ, t.Prime ∧ t ≤ u^6 ∧ ¬ t ∣ P := by
  by_contra! hh
  have hs : (u^6).primesLE ⊆ P.primeFactors := by
    intro t ht
    obtain ⟨hle,htp⟩ := Nat.mem_primesLE.mp ht
    exact Nat.mem_primeFactors.mpr ⟨htp,hh t htp hle,hp.ne'⟩
  have he : 2 ^ P.primeFactors.card ≤ P := calc
    _ = ∏ _ ∈ P.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ P.primeFactors, p := Finset.prod_le_prod (fun _ _ => by decide)
      (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)
    _ ≤ P := Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd P)
  exact (plentiful u hu).not_ge ((Finset.card_le_card hs).trans
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans hP)))

lemma competitor (n p t : ℕ) (hp : p.Prime)
    (hs : p ∣ a (n+1) + a (n+2)) (hx : ¬p ∣ a (n+1))
    (ht : t.Prime) (hf : ¬t ∣ (terms n).prod) : a (n+3) ≤ p*t := by
  have hnew : p*t ∉ terms n := fun h => hf (dvd_trans (dvd_mul_left _ _) (List.dvd_prod h))
  have ht' (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n+2) : t.Coprime (a i) :=
    ht.coprime_iff_not_dvd.mpr fun h =>
      hf (dvd_trans h (List.dvd_prod (mem_terms n i hi hi')))
  have hcy : (p*t).Coprime (a (n+2)) :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hx ((Nat.dvd_add_left h).mp hs))).mul_left
      (ht' _ (by omega) le_rfl)
  have hcx := (hp.coprime_iff_not_dvd.mpr hx).mul_left (ht' (n+1) (by omega) (by omega))
  have hpt := Nat.mul_pos hp.pos ht.pos
  have hgt := pos (n+2)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show p*t+a (n+2) ≠ 1 by omega)
  have hqn : ¬q ∣ a (n+2) := fun h =>
    hq.not_dvd_one ((Nat.coprime_add_self_left.mpr hcy).gcd_eq_one ▸ Nat.dvd_gcd hqd h)
  rw [a_add_three, next]
  apply Nat.sInf_le
  rw [previous, newest]
  exact ⟨hpt, hnew, hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpt)
    (Nat.dvd_gcd (dvd_mul_right _ _) hs)), hcx, q, hq, hqd, hqn⟩
lemma driver (n : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∣ a (n+1) + a (n+2) ∧
    ¬p ∣ a (n+1) ∧ p ∣ a (n+3) := by
  have hv := validStep n
  rw [previous, newest, ← a_add_three] at hv
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hv.2.2.1.ne'
  obtain ⟨hz,hs⟩ := Nat.dvd_gcd_iff.mp hd
  exact ⟨p,hp,hs,fun hx => hp.not_dvd_one (hv.2.2.2.1 ▸ Nat.dvd_gcd hz hx),hz⟩

lemma prefixEstimate (n : ℕ) :
    a (n+1) ≤ 2^(4*(n+64)^2) ∧ a (n+2) ≤ 2^(4*(n+64)^2) ∧
    0 < (terms n).prod ∧ (terms n).prod ≤ 2^(4*(n+64)^3) := by
  induction n with
  | zero =>
    rw [a_one,a_two]
    have h (j : ℕ) (hj : 1 ≤ j) : 2 ≤ 2^j := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
    exact ⟨one_le_pow₀ (by decide), h _ (by norm_num), by simp [terms],
      by simpa only [terms, List.prod_cons, List.prod_nil, mul_one] using h (4*(0+64)^3) (by norm_num)⟩
  | succ n ih =>
    let u := n+64
    obtain ⟨p,hp,hs,hx,_⟩ := driver n
    obtain ⟨t,ht,htb,hf⟩ := spare u _ (by unfold u; omega) ih.2.2.1 ih.2.2.2
    have hs' := Nat.le_of_dvd (Nat.add_pos_left (pos (n+1)) _) hs
    have hpb : p ≤ 2^(4*u^2+1) := by
      rw [pow_succ]
      exact hs'.trans (by rw [mul_two]; exact Nat.add_le_add ih.1 ih.2.1)
    have htb' : t ≤ 2^(u*6) := by
      rw [pow_mul]
      exact htb.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 6)
    have hz : a (n+3) ≤ 2^(4*(u+1)^2) := calc
      _ ≤ p*t := competitor n p t hp hs hx ht hf
      _ ≤ 2^(4*u^2+1) * 2^(u*6) := Nat.mul_le_mul hpb htb'
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    rw [show n+1+64=u+1 by unfold u; omega]
    refine ⟨ih.2.1.trans (Nat.pow_le_pow_right (by decide) ?_), hz, ?_, ?_⟩
    · change 4*u^2 ≤ 4*(u+1)^2
      gcongr; omega
    · rw [terms, List.prod_cons, ← a_add_three]
      exact Nat.mul_pos (pos _) ih.2.2.1
    · rw [terms, List.prod_cons, ← a_add_three]
      apply (Nat.mul_le_mul hz ih.2.2.2).trans
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change 4*(u+1)^2+4*u^3 ≤ 4*(u+1)^3
      ring_nf
      omega

lemma cofactor (n p : ℕ) (hp : p.Prime) (hs : p ∣ a (n+1) + a (n+2))
    (hx : ¬p ∣ a (n+1)) : a (n+3) ≤ p*(n+64)^6 := by
  obtain ⟨t,ht,htb,hf⟩ := spare (n+64) _ (by omega) (prefixEstimate n).2.2.1 (prefixEstimate n).2.2.2
  exact (competitor n p t hp hs hx ht hf).trans (Nat.mul_le_mul_left _ htb)

open Finset
lemma smooth_bound (S : Finset ℕ) (m L : ℕ) (hm : 1 < m)
    (hs : ∀ y ∈ S, y + m < 2^L ∧ (y+m).primeFactors ⊂ m.primeFactors) :
    S.card ≤ m.primeFactors.card * L^(m.primeFactors.card-1) := by
  classical
  let T (p : ℕ) := S.filter (fun y => p ∉ (y+m).primeFactors)
  have cover : S ⊆ m.primeFactors.biUnion T := by
    intro y hy
    have h := (hs y hy).2
    obtain ⟨p, hp, hp'⟩ := (ssubset_iff_of_subset h.1).mp h
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hy, hp'⟩⟩
  have bound (p : ℕ) (hp : p ∈ m.primeFactors) :
      (T p).card ≤ L^(m.primeFactors.card-1) := by
    let P := m.primeFactors.erase p
    have digits (y : ↥(T p)) (q : ↥P) : (y.val+m).factorization q.val < L := by
      have hq := Nat.prime_of_mem_primeFactors (mem_erase.mp q.property).2
      have hlt := (hs y.val (mem_filter.mp y.property).1).1
      by_contra! h
      have hd : q.val ^ L ∣ y.val + m :=
        (hq.pow_dvd_iff_le_factorization (by omega)).mpr h
      exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left hq.two_le L).trans
        (Nat.le_of_dvd (by omega) hd))
    let f : ↥(T p) → ↥P → Fin L := fun y q =>
      ⟨(y.val+m).factorization q.val, digits y q⟩
    have zero_out (y : ↥(T p)) (q : ℕ) (hq : q ∉ P) :
        (y.val+m).factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      intro h
      have hy := mem_filter.mp y.property
      apply hq
      exact mem_erase.mpr ⟨fun he => hy.2 (he ▸ h), (hs y.val hy.1).2.1 h⟩
    have inj : Function.Injective f := by
      intro y z he
      apply Subtype.ext
      apply Nat.add_right_cancel (m := m)
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro q
      by_cases hq : q ∈ P
      · exact congrArg Fin.val (congrFun he ⟨q,hq⟩)
      · rw [zero_out y q hq, zero_out z q hq]
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, P,
      card_erase_of_mem hp] using Fintype.card_le_of_injective f inj
  calc
    S.card ≤ (m.primeFactors.biUnion T).card := card_le_card cover
    _ ≤ ∑ p ∈ m.primeFactors, (T p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ m.primeFactors, L^(m.primeFactors.card-1) := sum_le_sum bound
    _ = _ := by simp

lemma blocked (m n p : ℕ) (hm : 1 < m) (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (hx : ∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1))
    (hp : p ∈ m.primeFactors) (hs : p ∣ a (n+1) + a (n+2))
    (hz : m ≤ a (n+3)) :
    (a (n+2)+m).primeFactors ⊆ m.primeFactors.erase p := by
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have co : m.Coprime (a (n+1)) :=
    Nat.coprime_of_dvd (fun q hq hqm => hx q (Nat.mem_primeFactors.mpr ⟨hq,hqm,hn⟩))
  have hg : 1 < Nat.gcd m (a (n+1)+a (n+2)) :=
    hpr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd hd hs))
  intro q hq
  obtain ⟨hprime,hsum,_⟩ := Nat.mem_primeFactors.mp hq
  have hy : q ∣ a (n+2) := by
    by_contra h
    exact hz.not_gt (force m n (by omega) hmiss hg co
      ⟨q,hprime,by rwa [Nat.add_comm],h⟩)
  have hqm := (Nat.dvd_add_right hy).mp hsum
  have hne : q ≠ p := by
    rintro rfl
    exact hx _ hp ((Nat.dvd_add_left hy).mp hs)
  exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hprime,hqm,hn⟩⟩

lemma inject_shift (d : ℕ) (hd : 0 < d) : Function.Injective (fun n => a (n+d)) := by
  intro i j heq
  change a (i+d) = a (j+d) at heq
  rcases lt_trichotomy i j with h | h | h
  · exact (ne_of_lt fresh (i+d) (j+d) (by omega) (by omega) heq).elim
  · exact h
  · exact (ne_of_lt fresh (j+d) (i+d) (by omega) (by omega) heq.symm).elim

/-- If m is omitted, the number of relevant pairs with second term
    below 2^L is bounded by a polynomial in L. -/
lemma sparse (m L : ℕ) (hm : 1 < m) (hl : m ≤ 2^L)
    (hmiss : ∀ i : ℕ, 1 ≤ i → a i ≠ m)
    (S : Finset ℕ) (hs : ∀ n ∈ S, a (n+2) < 2^L ∧
      (∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1)) ∧
      ∃ p ∈ m.primeFactors, p ∣ a (n+1) + a (n+2)) :
    S.card ≤ m + m.primeFactors.card * (L+1)^(m.primeFactors.card-1) := by
  let T := S.filter (fun n => a (n+3) < m)
  let U := S.filter (fun n => ¬ a (n+3) < m)
  have ht : T.card ≤ m := by
    have sub : T.image (fun n => a (n+3)) ⊆ Finset.range m := by
      intro z hz
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa only [Finset.card_image_of_injective T (inject_shift 3 (by decide)),
      Finset.card_range] using Finset.card_le_card sub
  have hu := smooth_bound (U.image (fun n => a (n+2))) m (L+1) hm (by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hh,hz⟩ := Finset.mem_filter.mp hn
    obtain ⟨hy,hx,p,hp,hps⟩ := hs n hh
    have sub := blocked m n p hm hmiss hx hp hps (by omega)
    refine ⟨by rw [pow_succ]; omega, sub.trans (Finset.erase_subset _ _), ?_⟩
    intro rev
    exact Finset.notMem_erase p _ (sub (rev hp)))
  rw [Finset.card_image_of_injective U (inject_shift 2 (by decide))] at hu
  have he : T.card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun n => a (n+3) < m)
  exact he ▸ Nat.add_le_add ht hu

lemma shortReturns (H : ℕ → ℕ) (N h : ℕ)
    (up : ∀ i < N, H (i+1) ≤ H i + 1)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i < N)
    (down : ∀ i ∈ S, ∀ j ∈ S, i < j → j ≤ i+h → H j + h ≤ H i) :
    h*S.card ≤ H 0 + 2*N + h := by
  have grow (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : H j + i ≤ H i + j := by
    induction j, hij using Nat.le_induction with
    | base => omega
    | succ j h ih =>
      have := up j (by omega)
      have := ih (by omega)
      omega
  suffices S.Nonempty → ∃ j ∈ S, h*S.card + H j ≤ H 0 + 2*j + h by
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨j,hj,hb⟩ := this hn
    have := hs j hj
    omega
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hj ih =>
    intro _
    have hsj : j < N := hs _ (mem_insert_self _ _)
    have hsub : S ⊆ insert j S := subset_insert _ _
    have hnj : j ∉ S := fun he => (hj _ he).false
    refine ⟨j, mem_insert_self _ _, ?_⟩
    rw [card_insert_of_notMem hnj, Nat.mul_succ]
    rcases S.eq_empty_or_nonempty with rfl|hne
    · have := grow 0 j (by omega) (by omega)
      simp only [card_empty,mul_zero]
      omega
    obtain ⟨i,hi,hb⟩ := ih (fun k hk => hs k (hsub hk))
      (fun k hk l hl => down k (hsub hk) l (hsub hl)) hne
    have hij := hj i hi
    by_cases hclose : j ≤ i+h
    · have := down i (hsub hi) j (mem_insert_self _ _) hij hclose
      omega
    · have := grow i j hij.le hsj.le
      omega

lemma logDrop (K x h : ℕ) (hk : 1 < K) (hx : 0 < x) :
    Nat.log K (x*K^h) = Nat.log K x + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base hk (by positivity), ih, Nat.add_assoc]

lemma growthStep (K i : ℕ) (hk : 1 < K) (hb : 2*(i+1+64)^6 ≤ K) :
    Nat.log K (max (a (i+3)) (a (i+4))) ≤ Nat.log K (max (a (i+2)) (a (i+3))) + 1 := by
  let M := max (a (i+2)) (a (i+3))
  have hm : 0 < M := (pos _).trans_le (le_max_left _ _)
  rw [← Nat.log_mul_base hk hm.ne']
  apply Nat.log_mono_right
  apply max_le ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨p,hp,hs,hx,_⟩ := driver (i+1)
  have hb' : p ≤ M*2 := by
    apply (Nat.le_of_dvd (Nat.add_pos_left (pos _) _) hs).trans
    rw [mul_two]
    exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
  exact (cofactor (i+1) p hp hs hx).trans
    ((Nat.mul_le_mul_right _ hb').trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hb))

open Filter Topology in
lemma smallPoly (A B d : ℕ) :
    ∃ U : ℕ, ∀ L ≥ U, A*(B*L)^d < 2^L := by
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)).const_mul
      ((A:ℝ)*B^d)
    rw [mul_zero] at ht
    obtain ⟨U,hU⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
    refine ⟨U,fun L hL => ?_⟩
    have this := hU L hL
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, mul_assoc, ← mul_pow] at this
    exact_mod_cast this

/- H1 asks for positive upper density in the index for the first two
arithmetic tests. It places no restriction on the magnitude of the terms,
on the spacing between second values or on the continuation test. -/
def H1 : Prop := ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime) →
  ∃ c : ℕ, 0 < c ∧ ∀ U : ℕ, ∃ L ≥ U, ∃ S : Finset ℕ, 2^L ≤ c*S.card ∧
    ∀ i ∈ S, U ≤ i ∧ i < 2^L ∧ (∀ p ∈ P, ¬p ∣ a (i+1)) ∧
      ∃ p ∈ P, p ∣ a (i+1) + a (i+2)

/- A finite Diophantine question independent of the greedy sequence.
A bounded path starts at a large shifted smooth number, resets to a small
second entry, then takes small multiples of divisors of adjacent sums.
At another shifted smooth value it must have dropped by a large factor.
The exponent C may depend on the shift and path length. -/
def H2 : Prop := ∀ m h : ℕ, 1 < m → ∃ C : ℕ, ∀ K k : ℕ, 1 < K → 0 < k → k ≤ h →
  ∀ b : ℕ → ℕ, (∀ t, 0 < b t) → m < b 1 → b 1 ≤ K →
  (∀ t, t+2 ≤ k → ∃ q : ℕ, q ∣ b t + b (t+1) ∧ b (t+2) ≤ q*K ∧ q ∣ b (t+2)) →
  (b 0+m).primeFactors ⊆ m.primeFactors →
  (b k+m).primeFactors ⊆ m.primeFactors →
  K^C < b 0 → b k * K^h ≤ b 0

lemma boundLarge (gap : H2) (m h : ℕ) (hm : 1 < m) :
    ∃ C : ℕ, ∀ N K : ℕ, 1 < K → 2*(N+64)^6 ≤ K →
    ∀ S : Finset ℕ, (∀ i ∈ S, i < N ∧ K^C < a (i+2) ∧ m < a (i+3) ∧
      a (i+3) ≤ K ∧ (a (i+2)+m).primeFactors ⊆ m.primeFactors) →
    h*S.card ≤ 3 + 2*N + h := by
  obtain ⟨C,hC⟩ := gap m h hm
  refine ⟨C+1, ?_⟩
  intro N K hk hb S hs
  let H := fun i : ℕ => Nat.log K (max (a (i+2)) (a (i+3)))
  have h0 : H 0 ≤ 3 := by
    change Nat.log K (max (a 2) (a 3)) ≤ 3
    have h3 : a 3 = 3 := by
      have hl := (pos 3)
      have h1 := ne_of_lt fresh 1 3 (by decide) (by decide)
      have h2 := ne_of_lt fresh 2 3 (by decide) (by decide)
      rw [a_one] at h1
      rw [a_two] at h2
      have hle : a 3 ≤ 3 := by
        rw [a_add_three 0, next]
        apply Nat.sInf_le
        exact ⟨by decide, by decide, by decide, by decide, 5, by decide, by decide, by decide⟩
      omega
    rw [a_two,h3]
    exact Nat.log_le_self K 3
  have hH (i : ℕ) (hi : i ∈ S) : H i = Nat.log K (a (i+2)) := by
    obtain ⟨_,hy,_,hz,_⟩ := hs i hi
    have ht : K ≤ K^(C+1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < K) (by omega : 1 ≤ C+1)
    exact congrArg (Nat.log K) (max_eq_left (hz.trans (ht.trans hy.le)))
  refine (shortReturns H N h ?_ S (fun i hi => (hs i hi).1) ?_).trans (by omega)
  · intro i hi
    exact growthStep K i hk ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 6)).trans hb)
  intro i hi j hj hij hclose
  rw [hH i hi, hH j hj, ← logDrop K _ h hk (pos _)]
  apply Nat.log_mono_right
  obtain ⟨hiN,hy,hzm,hzk,hys⟩ := hs i hi
  obtain ⟨hjN,_,_,_,hjs⟩ := hs j hj
  let b := fun t : ℕ => a (i+t+2)
  have he : b (j-i) = a (j+2) := by unfold b; congr 1; omega
  rw [← he] at hjs ⊢
  apply hC K (j-i) hk (by omega) (by omega) b (fun _ => pos _) hzm hzk _ hys hjs
    ((Nat.pow_le_pow_right (by omega : 0 < K) (Nat.le_succ C)).trans_lt hy)
  intro t ht
  obtain ⟨p,hp,hps,hpx,hpd⟩ := driver (i+t+1)
  refine ⟨p,hps,?_,hpd⟩
  apply (cofactor _ p hp hps hpx).trans
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (by omega : i+t+1+64 ≤ N+64) 6).trans (by omega)

lemma scale (m L : ℕ) (hl : 64 ≤ L) (hm : m ≤ L) :
    m * (2^L+64)^6 ≤ 2^(16*L) := by
  have hn : L ≤ 2^L := Nat.lt_two_pow_self.le
  have h : 2^L+64 ≤ 2^(L+1) := by rw [pow_succ]; omega
  apply (Nat.mul_le_mul (hm.trans hn) (Nat.pow_le_pow_left h 6)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma budget (c m s C : ℕ) : ∃ U : ℕ, ∀ L ≥ U,
    4*c*(m + s*(16*L*(C+1)+2)^(s-1)) + 4*c+3 < 2^L := by
  obtain ⟨U,hU⟩ := smallPoly (4*c*(m+s)+4*c+3) (16*(C+1)+2) (s-1)
  refine ⟨U+1,fun L hL => ?_⟩
  have hh : 16*L*(C+1)+2 ≤ (16*(C+1)+2)*L := by nlinarith
  have he := Nat.pow_le_pow_left hh (s-1)
  have hp : 1 ≤ ((16*(C+1)+2)*L)^(s-1) := one_le_pow₀ (by nlinarith)
  apply lt_of_le_of_lt _ (hU L (by omega))
  linarith only [Nat.mul_le_mul_left (4*c*s) he, Nat.mul_le_mul_left (4*c*m+4*c+3) hp]

theorem main : H1 → H2 → OMA.R_oeis_a360209_R1.H1 := by
  intro density gap m hm1
  by_contra! miss
  have hm : 1 < m := by
    have := miss 1 (by decide)
    rw [a_one] at this
    omega
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm.ne'
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  obtain ⟨c,hc,hd⟩ := density m.primeFactors hne (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  obtain ⟨C,hC⟩ := boundLarge gap m (4*c) hm
  obtain ⟨U,hU⟩ := budget c m m.primeFactors.card C
  obtain ⟨V,hV⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (inject_shift 3 (by decide)).nat_tendsto_atTop (m+1))
  obtain ⟨L,hl,S,hsize,hs⟩ := hd (U+V+m+64)
  let K := 2^(16*L)
  have hk : 1 < K := one_lt_pow₀ (by decide) (by omega)
  let T := S.filter (fun i => a (i+2) ≤ K^C)
  let R := S.filter (fun i => ¬a (i+2) ≤ K^C)
  have he : T.card + R.card = S.card := card_filter_add_card_filter_not (fun i => a (i+2) ≤ K^C)
  have hsmall : T.card ≤ m + m.primeFactors.card*(16*L*(C+1)+2)^(m.primeFactors.card-1) := by
    have hml : m ≤ 2^(16*L*(C+1)+1) := by
      exact le_trans (by nlinarith) Nat.lt_two_pow_self.le
    apply sparse m (16*L*(C+1)+1) hm hml miss
    intro i hi
    obtain ⟨hi,hy⟩ := mem_filter.mp hi
    refine ⟨?_, (hs i hi).2.2⟩
    rw [pow_succ, pow_mul]
    have ht : a (i+2) ≤ K^(C+1) := hy.trans (Nat.pow_le_pow_right (by omega : 0 < K) (Nat.le_succ C))
    have ht' : 0 < K^(C+1) := by positivity
    change a (i+2) < K^(C+1)*2
    omega
  have hlarge : 4*c*R.card ≤ 3 + 2*2^L + 4*c := by
    apply hC _ K hk (scale 2 L (by omega) (by omega))
    intro i hi
    obtain ⟨hi,hy⟩ := mem_filter.mp hi
    obtain ⟨hlo,hhi,hx,p,hp,hps⟩ := hs i hi
    have hz : m < a (i+3) := hV i (by omega)
    refine ⟨hhi,lt_of_not_ge hy,hz,?_,(blocked m i p hm miss hx hp hps hz.le).trans
      (erase_subset _ _)⟩
    have pp := Nat.prime_of_mem_primeFactors hp
    apply (cofactor i p pp hps (hx _ hp)).trans
    apply le_trans _ (scale m L (by omega) (by omega))
    exact Nat.mul_le_mul (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.pow_le_pow_left (by omega) _)
  linarith only [hU L (by omega), Nat.mul_le_mul_left (4*c) hsmall, hlarge,
    congrArg (fun t => 4*c*t) he, hsize, Nat.zero_le (2^L)]

end OMA.R_oeis_a360209_R1_H1_R2
