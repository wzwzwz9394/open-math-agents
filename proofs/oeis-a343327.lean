import OMAStatements.S_oeis_a343327

open OMA.S_oeis_a343327 Finset

namespace A343

def D (n : ℕ) := n.divisors.card
def v (n : ℕ) := a (n+1)
def C : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, d => C n d + if D (v n) = d then 1 else 0

lemma v_head (n : ℕ) : v n = (terms n).headD 0 := by
  simp [v, a]
lemma vn_zero : v 0 = 1 := by rfl
lemma prefix_count (n d : ℕ) : ((terms n).filter (fun x => D x = d)).length = C (n+1) d := by
  induction n with
  | zero => by_cases h : D 1 = d <;> simp [C, terms, vn_zero, h]
  | succ n ih =>
    have hv : next (terms n) = v (n+1) := by rw [v_head, terms]; rfl
    rw [terms, hv]
    by_cases h : D (v (n+1)) = d <;> simp [ih, C, h, Nat.add_comm]
lemma v_step (n : ℕ) : v (n+1) = D (v n) * C (n+1) (D (v n)) := by
  rw [v_head (n+1), terms]
  change D ((terms n).headD 0) * ((terms n).filter (fun x => D x = D ((terms n).headD 0))).length = _
  rw [← v_head, prefix_count]

lemma Dpos {n : ℕ} (hn : 0 < n) : 0 < D n := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩⟩
lemma v_pos (n : ℕ) : 0 < v n := by
  induction n with
  | zero => simp [vn_zero]
  | succ n ih =>
    rw [v_step, C, if_pos rfl]
    exact Nat.mul_pos (Dpos ih) (Nat.succ_pos _)
lemma C_step (n d : ℕ) : C (n+1) d ≤ C n d + 1 := by simp [C]; split <;> omega
lemma C_mono (d : ℕ) : Monotone (fun n => C n d) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [C]
lemma emit {n d k : ℕ} (hk : 0 < k) (h : k ≤ C n d) : ∃ m ≤ n, v m = d*k := by
  induction n with
  | zero => simp [C] at h; omega
  | succ n ih =>
    by_cases h' : k ≤ C n d
    · obtain ⟨m, hm, hv⟩ := ih h'
      exact ⟨m, by omega, hv⟩
    · have he : D (v n) = d := by
        by_contra hn
        simp [C, hn] at h
        contradiction
      have hc : C (n+1) d = k := by have := C_step n d; omega
      exact ⟨n+1, le_rfl, by rw [v_step, he, hc]⟩
lemma C_card (n d : ℕ) : C n d = ((range n).filter (fun i => D (v i) = d)).card := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [C, ih, range_add_one, filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (by simp)]
    · rfl
lemma Dle (n : ℕ) : D n ≤ n := Nat.card_divisors_le_self n
lemma Dtwo {x : ℕ} (hx : 1 < x) : 1 < D x := by
  have hin : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro k hk
    have nz : x ≠ 0 := by omega
    simp at hk
    rcases hk with rfl | rfl <;> simp [Nat.mem_divisors, nz]
  have hh := card_le_card hin
  change 2 ≤ D x
  simpa [D, show (1 : ℕ) ≠ x by omega] using hh
lemma earlier_mult {n z : ℕ} (hz : 0 < z) (hd : D (v n) ∣ z) (hlt : z < v (n+1)) : ∃ m < n+1, v m = z := by
  obtain ⟨k,rfl⟩ := hd
  rw [v_step] at hlt
  have hkc : k ≤ C (n+1) (D (v n)) := Nat.le_of_mul_le_mul_left hlt.le (Dpos (v_pos n))
  have hk : 0 < k := by by_contra! h; interval_cases k; simp at hz
  obtain ⟨m,hm,he⟩ := emit hk hkc
  refine ⟨m,lt_of_le_of_ne hm ?_,he⟩
  rintro rfl
  rw [← v_step] at hlt
  omega
lemma rank_strict {i j d : ℕ} (hi : i < j) (hj : D (v j) = d) : C (i+1) d < C (j+1) d := by
  have h : C (j+1) d = C j d + 1 := by rw [C, if_pos hj]
  rw [h]
  exact Nat.lt_succ_of_le (C_mono _ (by omega))
lemma unbounded (B : ℕ) : ∃ n, B ≤ v n := by
  by_contra! h
  let f (i : ℕ) := (D (v i), C (i+1) (D (v i)))
  have hcard : (range (B*B+1)).card ≤ ((range B) ×ˢ (range B)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_product.mpr ⟨mem_range.mpr ((Dle _).trans_lt (h i)),mem_range.mpr (by
        have hl : C (i+1) (D (v i)) ≤ v (i+1) := by
          rw [v_step]; exact Nat.le_mul_of_pos_left _ (Dpos (v_pos i))
        exact hl.trans_lt (h (i+1)))⟩
    · intro i hi j hj hij
      have hd : D (v i) = D (v j) := congrArg Prod.fst hij
      have hc : C (i+1) (D (v i)) = C (j+1) (D (v j)) := congrArg Prod.snd hij
      rw [hd] at hc
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact (Nat.ne_of_lt (rank_strict hlt rfl) hc).elim
      · exact heq
      · exact (Nat.ne_of_lt (rank_strict hgt hd) hc.symm).elim
  simp at hcard
lemma v_init : v 1 = 1 ∧ v 2 = 2 ∧ v 3 = 2 := by decide
lemma v_ge2 (n : ℕ) (h : 2 ≤ n) : 2 ≤ v n := by
  induction n, h using Nat.le_induction with
  | base => rw [v_init.2.1]
  | succ n hn ih =>
    rw [v_step, C, if_pos rfl]
    have hd : 2 ≤ D (v n) := Dtwo (by omega)
    exact hd.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
lemma prev_class {j p : ℕ} (hp : p.Prime) (ht : 3 ≤ j ∨ 2 < p) (hj : v j = p) : ∃ k, j = k+1 ∧ D (v k) = p := by
  cases j with
  | zero => rw [vn_zero] at hj; have := hp.two_le; omega
  | succ k =>
    refine ⟨k,rfl,?_⟩
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · change v 1 = p at hj; rw [v_init.1] at hj; omega
      · change v 2 = p at hj; rw [v_init.2.1] at hj; omega
    have hdiv : D (v k) ∣ p := ⟨_, (hj.symm.trans (v_step k))⟩
    rcases hp.eq_one_or_self_of_dvd _ hdiv with h | h
    · have hn := Dtwo (show 1 < v k from v_ge2 _ hk); omega
    · exact h
lemma class_emit {k p : ℕ} (h : D (v k) = p) : ∃ z ≤ k+1, v z = p := by
  have hc : 1 ≤ C (k+1) p := by rw [C, if_pos h]; omega
  obtain ⟨m,hm,he⟩ := emit (by decide : 0 < 1) hc
  exact ⟨m,hm,by simpa using he⟩
lemma Dpow {p : ℕ} (hp : p.Prime) (e : ℕ) : D (p^e) = e+1 := by
  rw [D, Nat.card_divisors (pow_ne_zero _ hp.ne_zero)]
  by_cases he : e = 0
  · subst e; simp
  · rw [Nat.primeFactors_pow _ he, hp.primeFactors]
    simp [Nat.factorization_pow, hp.factorization]
lemma Dmul {x y : ℕ} (h : x.Coprime y) : D (x*y) = D x * D y := Nat.Coprime.card_divisors_mul h
lemma Dsf {n : ℕ} (hn : Squarefree n) : D n = 2^n.primeFactors.card := by
  rw [D, Nat.card_divisors hn.ne_zero, ← prod_const]
  apply prod_congr rfl
  intro p hp
  have h1 := (Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn p
  have h2 : 0 < n.factorization p := by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  omega
lemma pem {n : ℕ} (h : Nat.Prime (D n)) : ∃ p e, p.Prime ∧ n = p^e ∧ e+1 = D n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (Nat.not_prime_zero h).elim
  | one => exact (Nat.not_prime_one h).elim
  | prime_pow p e hp he => exact ⟨p,e,hp,rfl,(Dpow hp e).symm⟩
  | coprime a b ha hb hab iha ihb =>
    rw [Dmul hab] at h
    have ha' := Dtwo ha
    have hb' := Dtwo hb
    rcases h.eq_one_or_self_of_dvd (D a) (dvd_mul_right (D a) (D b)) with hh | hh
    · omega
    · exfalso; nlinarith
lemma uniqueness {p i j : ℕ} (hp : p.Prime) (hit : 3 ≤ i ∨ 2 < p) (hjt : 3 ≤ j ∨ 2 < p) (hi : v i = p) (hj : v j = p) : i = j := by
  obtain ⟨k,rfl,hk⟩ := prev_class hp hit hi
  obtain ⟨l,rfl,hl⟩ := prev_class hp hjt hj
  have H (n : ℕ) (hn : D (v n) = p) (he : v (n+1) = p) : C (n+1) p = 1 := by
    rw [v_step, hn] at he
    exact Nat.eq_of_mul_eq_mul_left hp.pos (he.trans (Nat.mul_one p).symm)
  have h1 := H k hk hi
  have h2 := H l hl hj
  rcases lt_trichotomy k l with hlt | heq | hgt
  · have := rank_strict hlt hl; omega
  · omega
  · have := rank_strict hgt hk; omega
lemma order_of_bounded_witness {p q j m : ℕ} (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q)
    (hj : v j = q) (hm : D (v m) = p) (hsmall : ∀ i < m, D (v i) < 2^p) : ∃ z < j, v z = p := by
  obtain ⟨k,rfl,hk⟩ := prev_class hq (Or.inr (by omega)) hj
  by_cases h : m < k
  · obtain ⟨z,hz,hv⟩ := class_emit hm
    exact ⟨z,by omega,hv⟩
  · have hk0 : k ≠ 0 := by rintro rfl; rw [vn_zero] at hk; change 1 = q at hk; omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    obtain ⟨r,e,hr,he,hq'⟩ := pem (hk ▸ hq)
    have ht : D (v n) < 2^p := hsmall n (by omega)
    have hd : D (v n) ∣ r^e := ⟨_, he.symm.trans (v_step n)⟩
    obtain ⟨s,hs,hs'⟩ := (Nat.dvd_prime_pow hr).mp hd
    have hsp : s ≤ p-1 := by
      by_contra! hh
      have hh1 : p ≤ s := by omega
      have hh2 : 2^p ≤ r^s := (Nat.pow_le_pow_left hr.two_le p).trans (Nat.pow_le_pow_right hr.pos hh1)
      omega
    have hd' : D (v n) ∣ r^(p-1) := by rw [hs']; exact pow_dvd_pow r hsp
    have hlt : r^(p-1) < v (n+1) := by
      rw [he]
      exact Nat.pow_lt_pow_right hr.one_lt (by omega)
    obtain ⟨z,hz,hv⟩ := earlier_mult (pow_pos hr.pos _) hd' hlt
    have hclass : D (v z) = p := by rw [hv, Dpow hr]; omega
    obtain ⟨i,hi,hv⟩ := class_emit hclass
    exact ⟨i,by omega,hv⟩

lemma ratio_mono {p e : ℕ} (h : (e+2)^4 ≤ p * (e+1)^4) : (e+3)^4 ≤ p * (e+2)^4 := by
  have hc : (e+3)*(e+1) ≤ (e+2)*(e+2) := by nlinarith
  have hd := Nat.pow_le_pow_left hc 4
  have hmul := Nat.mul_le_mul_left ((e+2)^4) h
  simp only [mul_pow] at hd
  apply Nat.le_of_mul_le_mul_right (c := (e+1)^4) _ (by positivity)
  exact hd.trans (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul)
lemma ratio_after {p e : ℕ} (base : (e+2)^4 ≤ p * (e+1)^4) {k : ℕ} (hk : e ≤ k) : (k+2)^4 ≤ p * (k+1)^4 := by
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ n _ ih => exact ratio_mono ih
lemma pbound {p e k c d : ℕ} (hk : k ≤ e) (base : d*(k+1)^4 ≤ c*p^k) (ratio : (k+2)^4 ≤ p*(k+1)^4) : d*(e+1)^4 ≤ c*p^e := by
  induction e, hk using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have hh := ratio_after ratio hn
    change d*(n+2)^4 ≤ c*p^(n+1)
    rw [pow_succ p n]
    exact (Nat.mul_le_mul_left d hh).trans (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left p ih)
def W (p : ℕ) : ℚ := if p = 2 then 41 else if p = 3 then 10 else if p = 5 then 13/4 else if p = 7 then 7/3 else if p = 11 then 3/2 else if p = 13 then 5/4 else 1
lemma W_one (p : ℕ) : 1 ≤ W p := by unfold W; split <;> norm_num; split <;> norm_num; split <;> norm_num; split <;> norm_num; split <;> norm_num; split <;> norm_num
lemma ppW {p : ℕ} (hp : p.Prime) (e : ℕ) : ((e:ℚ)+1)^4 ≤ W p * (p:ℚ)^e := by
  have K (c d : ℕ) (hd : 0 < d) (hw : W p = (c:ℚ)/d) (he : d*(e+1)^4 ≤ c*p^e) : ((e:ℚ)+1)^4 ≤ W p * (p:ℚ)^e := by
    rw [hw, div_mul_eq_mul_div]
    apply (le_div_iff₀ (show (0:ℚ) < (d:ℚ) by exact_mod_cast hd)).mpr
    rw [mul_comm _ (d:ℚ)]
    exact_mod_cast he
  by_cases h : p < 16
  · interval_cases p <;> norm_num at hp
    · apply K 41 1 (by decide) (by norm_num [W]); by_cases h : 5 ≤ e
      · exact pbound h (by decide) (by decide)
      · interval_cases e <;> decide
    · apply K 10 1 (by decide) (by norm_num [W]); by_cases h : 3 ≤ e
      · exact pbound h (by decide) (by decide)
      · interval_cases e <;> decide
    · apply K 13 4 (by decide) (by norm_num [W]); by_cases h : 2 ≤ e
      · exact pbound h (by decide) (by decide)
      · interval_cases e <;> decide
    · apply K 7 3 (by decide) (by norm_num [W]); by_cases h : 1 ≤ e
      · exact pbound h (by decide) (by decide)
      · interval_cases e <;> decide
    · apply K 3 2 (by decide) (by norm_num [W]); by_cases h : 1 ≤ e
      · exact pbound h (by decide) (by decide)
      · interval_cases e <;> decide
    · apply K 5 4 (by decide) (by norm_num [W]); by_cases h : 1 ≤ e
      · exact pbound h (by decide) (by decide)
      · interval_cases e <;> decide
  · apply K 1 1 (by decide) (by simp [W, show p ≠ 2 by omega,show p ≠ 3 by omega,show p ≠ 5 by omega,show p ≠ 7 by omega,show p ≠ 11 by omega,show p ≠ 13 by omega])
    exact pbound (Nat.zero_le e) (by simp) (by simp; omega)
lemma Dfour {n : ℕ} (hn : n ≠ 0) : D n ^ 4 ≤ 8192*n := by
  have h : ((D n : ℕ) : ℚ)^4 ≤ (8192:ℚ)*(n:ℚ) := by
    rw [D, Nat.card_divisors hn, Nat.cast_prod, ← prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, W p * (p : ℚ) ^ n.factorization p := by
        apply prod_le_prod
        · intro p _; positivity
        · intro p hp
          push_cast
          exact ppW (Nat.prime_of_mem_primeFactors hp) _
      _ = (∏ p ∈ n.primeFactors, W p) * n := by
        rw [prod_mul_distrib]
        have hprod : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = (n:ℚ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
        rw [hprod]
      _ ≤ _ := by
        gcongr
        let s : Finset ℕ := {2,3,5,7,11,13}
        have he : ∏ p ∈ n.primeFactors, W p = ∏ p ∈ n.primeFactors ∩ s, W p := by
          symm
          apply prod_subset inter_subset_left
          intro p hp hps
          simp only [mem_inter, hp, true_and] at hps
          unfold s at hps
          simp only [mem_insert, mem_singleton, not_or] at hps
          simp [W, hps.1, hps.2.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2.1, hps.2.2.2.2.2]
        rw [he]
        have hj : (∏ p ∈ n.primeFactors ∩ s, W p) ≤ ∏ p ∈ s, W p := by
          rw [← prod_inter_mul_prod_sdiff s n.primeFactors W, inter_comm s]
          have hh : 1 ≤ ∏ p ∈ s \ n.primeFactors, W p := one_le_prod (fun p _ => W_one p)
          have hpos : 0 ≤ ∏ p ∈ n.primeFactors ∩ s, W p := le_trans (by decide : (0:ℚ) ≤ 1) (one_le_prod (fun p _ => W_one p))
          exact le_mul_of_one_le_right hpos hh
        exact hj.trans (by norm_num [s, W, prod_insert])
  exact_mod_cast h

lemma rExp {e : ℕ} (he : 0 < e) : e ≤ 2 ^ Nat.clog 2 (e+1) - 1 ∧ 2 ^ Nat.clog 2 (e+1) - 1 + 1 ≤ 2*e ∧ 1 ≤ Nat.clog 2 (e+1) := by
  have a := Nat.le_pow_clog (by decide : 1 < 2) (e+1)
  have b : 0 < Nat.clog 2 (e+1) := Nat.clog_pos (by decide) (by omega)
  have c := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < e+1)
  change (2:ℕ) ^ (Nat.clog 2 (e+1) - 1) < e+1 at c
  have eq : 2 ^ Nat.clog 2 (e+1) = 2 ^ (Nat.clog 2 (e+1) - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel b, pow_succ]
  omega
lemma auxRound (t : ℕ) (ht : t ≠ 0) : ∃ R s, 0 < R ∧ t ∣ R ∧ R.primeFactors = t.primeFactors ∧ D R = 2^s ∧
    R*(∏ p ∈ t.primeFactors, p) ≤ t^2 ∧ t.primeFactors.card ≤ s ∧ (Squarefree t ∧ R = t ∨ t.primeFactors.card < s) := by
  induction t using Nat.recOnPrimePow with
  | zero => contradiction
  | one => exact ⟨1,0,by decide,by decide,rfl,by decide,by simp,by simp,Or.inl ⟨by simp,rfl⟩⟩
  | prime_pow_mul a p e hp hpa he ih =>
    have ha : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero _)
    obtain ⟨R,s,hR,hd,hF,hD,hB,hS,hA⟩ := ih ha
    obtain ⟨hex,he2,hcl⟩ := rExp he
    let j := Nat.clog 2 (e+1)
    let f := 2^j-1
    have hf : f ≠ 0 := by dsimp [f,j]; omega
    have hpR : ¬p ∣ R := by
      intro h
      apply hpa
      exact Nat.dvd_of_mem_primeFactors (hF ▸ (Nat.mem_primeFactors.mpr ⟨hp,h,hR.ne'⟩))
    have hcopR : (p^f).Coprime R := (hp.coprime_iff_not_dvd.mpr hpR).pow_left _
    have hFa : (p^e*a).primeFactors = insert p a.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ha, Nat.primeFactors_pow _ he.ne', hp.primeFactors, singleton_union]
    have hpfa : p ∉ a.primeFactors := fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    have heq : f+1 = 2^j := Nat.sub_add_cancel (pow_pos (by decide : (0:ℕ)<2) j)
    have h1 : 1 ≤ j := hcl
    refine ⟨p^f*R,j+s,Nat.mul_pos (pow_pos hp.pos _) hR, mul_dvd_mul (pow_dvd_pow p hex) hd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hR.ne', Nat.primeFactors_pow _ hf, hp.primeFactors, hF, singleton_union, hFa]
    · rw [Dmul hcopR, Dpow hp, heq, hD, pow_add]
    · rw [hFa, prod_insert hpfa, mul_pow]
      calc
        _ = p^(f+1) * (R * ∏ x ∈ a.primeFactors, x) := by rw [pow_succ]; ac_rfl
        _ ≤ p^(2*e) * a^2 := Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos he2) hB
        _ = _ := by rw [mul_comm 2 e, pow_mul]
    · rw [hFa, card_insert_of_notMem hpfa]; omega
    · rw [hFa, card_insert_of_notMem hpfa]
      by_cases h : j = 1
      · rcases hA with ⟨hsq,rfl⟩ | hlt
        · left
          have hf1 : f = 1 := by simp [f,h]
          have hef : e ≤ f := hex
          have he1 : e = 1 := by omega
          rw [hf1, he1, pow_one]
          exact ⟨(Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hpa)).mpr ⟨hp.squarefree,hsq⟩, rfl⟩
        · right; omega
      · right; omega
lemma round_ineq {t R s : ℕ} (ht : t ≠ 0) (hB : R*(∏ p ∈ t.primeFactors, p) ≤ t^2) (hS : t.primeFactors.card ≤ s)
    (hA : Squarefree t ∧ R = t ∨ t.primeFactors.card < s) : R ≤ t^2 ∧ 4*R*2^t.primeFactors.card ≤ (max 6 t)^2*2^s := by
  have hrad : 0 < ∏ p ∈ t.primeFactors, p := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hrt : R ≤ t^2 := (Nat.le_mul_of_pos_right _ hrad).trans hB
  refine ⟨hrt,?_⟩
  rcases le_or_gt t 3 with ht3 | ht3
  · have h1 : 4*R ≤ (max 6 t)^2 := by rw [max_eq_left (by omega)]; nlinarith
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) hS)
  · rcases hA with ⟨_,he⟩ | hlt
    · rw [he]
      exact Nat.mul_le_mul ((by nlinarith : 4*t ≤ t^2).trans (Nat.pow_le_pow_left (le_max_right 6 t) 2)) (Nat.pow_le_pow_right (by decide) hS)
    · have h2 : 2 ≤ ∏ p ∈ t.primeFactors, p := by
        obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
        have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,ht⟩
        exact hp.two_le.trans (Nat.le_of_dvd hrad (dvd_prod_of_mem _ hm))
      have hh : 2*R ≤ (max 6 t)^2 := by
        calc
          _ ≤ R * ∏ p ∈ t.primeFactors, p := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ h2
          _ ≤ t^2 := hB
          _ ≤ _ := Nat.pow_le_pow_left (le_max_right 6 t) 2
      calc
        _ = (2*R)*2^(t.primeFactors.card+1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul hh (Nat.pow_le_pow_right (by decide) hlt)

def SF (L : ℕ) := (Ioc 0 L).filter Squarefree
def SFC (L R : ℕ) := (SF L).filter (fun k => k.Coprime R)
def bad (L q : ℕ) := {x ∈ Ioc 0 L | q*q ∣ x}
lemma rational_sum (L : ℕ) : (∑ i ∈ range L, (1:ℚ)/((i:ℚ)+3)^2) ≤ 1/2 := by
  calc
    _ ≤ ∑ i ∈ range L, ((1:ℚ)/((i:ℚ)+2) - 1/((i:ℚ)+3)) := by
      apply sum_le_sum
      intro i hi
      have h2 : (0:ℚ) < (i:ℚ)+2 := by positivity
      have h3 : (0:ℚ) < (i:ℚ)+3 := by positivity
      field_simp
      nlinarith
    _ ≤ _ := by
      have he (k : ℕ) : (∑ i ∈ range k, ((1:ℚ)/((i:ℚ)+2) - 1/((i:ℚ)+3))) = 1/2 - 1/((k:ℚ)+2) := by
        induction k with
        | zero => norm_num
        | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [he]
      exact sub_le_self _ (by positivity)
lemma sf_dense (L : ℕ) : L ≤ 4*(SF L).card := by
  classical
  let T := (range L).biUnion (fun i => bad L (i+3))
  have hsub : ((Ioc 0 L).filter (fun x => ¬ Squarefree x)) ⊆ bad L 2 ∪ T := by
    intro x hx
    rw [mem_filter] at hx
    have hn := hx.2
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨q,hq,hqx⟩ := hn
    rcases eq_or_lt_of_le hq.two_le with rfl | hq2
    · exact mem_union_left _ (mem_filter.mpr ⟨hx.1,hqx⟩)
    · apply mem_union_right
      have hb : q*q ≤ L := (Nat.le_of_dvd (mem_Ioc.mp hx.1).1 hqx).trans (mem_Ioc.mp hx.1).2
      have hqL : q ≤ L := (by nlinarith : q ≤ q*q).trans hb
      exact mem_biUnion.mpr ⟨q-3, mem_range.mpr (by omega), by simpa [bad, Nat.sub_add_cancel (show 3 ≤ q by omega)] using And.intro hx.1 hqx⟩
  have hcnt : (((Ioc 0 L).filter (fun x => ¬ Squarefree x)).card : ℚ) ≤ 3*(L:ℚ)/4 := by
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    have ht : T.card ≤ ∑ i ∈ range L, (bad L (i+3)).card := card_biUnion_le
    calc
      _ ≤ ((bad L 2).card : ℚ) + (T.card : ℚ) := by exact_mod_cast hh
      _ ≤ (L:ℚ)/4 + (L:ℚ)*∑ i ∈ range L, (1:ℚ)/((i:ℚ)+3)^2 := by
        have hc (q : ℕ) (hq : 0 < q) : ((bad L q).card : ℚ) ≤ (L:ℚ)/(q:ℚ)^2 := by
          rw [bad, Nat.Ioc_filter_dvd_card_eq_div, le_div_iff₀ (by positivity), ← Nat.cast_pow, ← Nat.cast_mul, sq]
          exact_mod_cast Nat.div_mul_le_self L (q*q)
        have hsum := (show (T.card : ℚ) ≤ ∑ i ∈ range L, ((bad L (i+3)).card : ℚ) by exact_mod_cast ht)
        rw [mul_sum]
        apply add_le_add (by simpa only [Nat.cast_ofNat, show (2:ℚ)^2 = 4 by norm_num] using hc 2 (by decide)) (hsum.trans ?_)
        apply sum_le_sum
        intro i hi
        simpa [div_eq_mul_inv, mul_assoc] using hc (i+3) (by omega)
      _ ≤ _ := by have hm := mul_le_mul_of_nonneg_left (rational_sum L) (show (0:ℚ) ≤ L by positivity); linarith
  have he := card_filter_add_card_filter_not (s := Ioc 0 L) Squarefree
  simp only [Nat.card_Ioc, Nat.sub_zero] at he
  have he' : ((SF L).card : ℚ) + (((Ioc 0 L).filter (fun x => ¬ Squarefree x)).card : ℚ) = (L:ℚ) := by exact_mod_cast he
  have hf : (L:ℚ) ≤ 4*((SF L).card : ℚ) := by linarith
  exact_mod_cast hf
lemma rad_coprime_count (L R : ℕ) (hR : R ≠ 0) : (SF L).card ≤ 2^R.primeFactors.card * (SFC L R).card := by
  classical
  let f (x : ℕ) := (x.primeFactors ∩ R.primeFactors, x / x.gcd R)
  rw [← card_powerset R.primeFactors, ← card_product]
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hxL,hs⟩ := mem_filter.mp hx
    obtain ⟨hx0,hx1⟩ := mem_Ioc.mp hxL
    have hd : x.gcd R ∣ x := Nat.gcd_dvd_left _ _
    have hpos : 0 < x / x.gcd R := Nat.div_pos (Nat.le_of_dvd hx0 hd) (Nat.gcd_pos_of_pos_left _ hx0)
    have hh : x / x.gcd R ∈ SFC L R := by
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,(Nat.div_le_self _ _).trans hx1⟩, ?_⟩, Nat.coprime_div_gcd_of_squarefree hs hR⟩
      exact hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,hh⟩
  · intro x hx y hy he
    have hsx : Squarefree x := (mem_filter.mp hx).2
    have hsy : Squarefree y := (mem_filter.mp hy).2
    have hxg : Squarefree (x.gcd R) := hsx.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
    have hyg : Squarefree (y.gcd R) := hsy.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
    have h1 : x.gcd R = y.gcd R := by
      rw [← Nat.prod_primeFactors_of_squarefree hxg, ← Nat.prod_primeFactors_of_squarefree hyg, Nat.primeFactors_gcd hsx.ne_zero hR, Nat.primeFactors_gcd hsy.ne_zero hR]
      rw [show x.primeFactors ∩ R.primeFactors = y.primeFactors ∩ R.primeFactors from congrArg Prod.fst he]
    calc
      x = x / x.gcd R * x.gcd R := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = y / y.gcd R * y.gcd R := by rw [show x / x.gcd R = y / y.gcd R from congrArg Prod.snd he,h1]
      _ = y := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
lemma density (L R : ℕ) (hr : R ≠ 0) : L ≤ 4*2^R.primeFactors.card*(SFC L R).card := by
  rw [Nat.mul_assoc]
  exact (sf_dense L).trans (Nat.mul_le_mul_left _ (rad_coprime_count L R hr))
lemma pow_sum (n : ℕ) : (∑ i ∈ range n, (2:ℕ)^i) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega
lemma crossing {p n : ℕ} (hp : 13 ≤ p) (hB : (2^p)^3 ≤ v (n+1))
    (hsmall : ∀ m < n+1, D (v m) < 2^p) : ∃ m < n+1, v m = 2^(p-1) := by
  classical
  by_contra! hnone
  let A : ℕ := 2^p
  let t : ℕ := D (v n)
  have ht : 0 < t := Dpos (v_pos n)
  have htA : t < A := hsmall n (by omega)
  have hA : 8192 ≤ A := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hp
  obtain ⟨R,s,hR,hd,hF,hD,hRB,hS,hR'⟩ := auxRound t ht.ne'
  obtain ⟨hRt,hweight⟩ := round_ineq ht.ne' hRB hS hR'
  have hmax : max 6 t < A := max_lt (by omega) htA
  have hR_lt : R < A^3 := by
    have h1 := Nat.pow_lt_pow_left htA (by decide : 2 ≠ 0)
    have h2 : A^2 ≤ A^3 := Nat.pow_le_pow_right (by omega) (by decide)
    exact hRt.trans_lt (h1.trans_le h2)
  obtain ⟨m,hm,hvm⟩ := earlier_mult hR hd (hR_lt.trans_le hB)
  have hs : s < p := by
    have hh := hsmall m hm
    rw [hvm,hD] at hh
    by_contra! h
    exact (not_le_of_gt hh) (Nat.pow_le_pow_right (by decide) h)
  let w := t.primeFactors.card
  let L := 4 * 2^w * 2^(p-s)
  have hRL : R*L < A^3 := by
    have h1 : 2^s * 2^(p-s) = A := by rw [← pow_add, Nat.add_sub_of_le hs.le]
    have h2 : 0 < (2:ℕ)^s := by positivity
    have h3 : 0 < A := by omega
    refine Nat.lt_of_mul_lt_mul_right (show (R*L)*2^s < A^3*2^s from ?_)
    calc
      _ = (4*R*2^w)*A := by dsimp [L]; rw [← h1]; ring
      _ ≤ ((max 6 t)^2*2^s)*A := Nat.mul_le_mul_right _ hweight
      _ < (A^2*2^s)*A := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hmax (by decide)) h2) h3
      _ = _ := by ring
  have hn' : ∀ m ≤ n+1, v m ≠ 2^(p-1) := by
    intro m hm he
    rcases lt_or_eq_of_le hm with hl | rfl
    · exact hnone m hl he
    · have hlt : 2^(p-1) < A^3 := by
        have hh : (2:ℕ)^(p-1) < 2^p := Nat.pow_lt_pow_right (by decide) (by omega)
        exact hh.trans_le (Nat.le_self_pow (by decide) A)
      have hb' : A^3 ≤ v (n+1) := hB
      rw [he] at hb'
      exact (not_lt_of_ge hb') hlt
  have hC (e : ℕ) (he : e < p-s) : C (n+1) (2^(p-1-e)) ≤ 2^e := by
    by_contra! hh
    obtain ⟨m,hm,hv⟩ := emit (by positivity : 0 < (2:ℕ)^e) hh.le
    rw [← pow_add, Nat.sub_add_cancel (show e ≤ p-1 by omega)] at hv
    exact hn' m hm hv
  let T := (range (p-s)).biUnion (fun e => {i ∈ range (n+1) | D (v i) = 2^(p-1-e)})
  have hcnt : (SFC L R).card ≤ T.card := by
    apply card_le_card_of_surjOn (fun i => v i / R)
    intro k hk
    obtain ⟨hk, hc⟩ := mem_filter.mp hk
    obtain ⟨hkl, hks⟩ := mem_filter.mp hk
    obtain ⟨hk0,hk1⟩ := mem_Ioc.mp hkl
    have hz : R*k < v (n+1) := ((Nat.mul_le_mul_left _ hk1).trans_lt hRL).trans_le hB
    obtain ⟨i,hi,hv⟩ := earlier_mult (Nat.mul_pos hR hk0) (hd.trans (dvd_mul_right R k)) hz
    have heq : D (v i) = 2^(s+k.primeFactors.card) := by rw [hv, Dmul hc.symm, hD, Dsf hks, pow_add]
    have hsum : s+k.primeFactors.card < p := by
      have hh := hsmall i hi
      rw [heq] at hh
      by_contra! h
      exact (not_le_of_gt hh) (Nat.pow_le_pow_right (by decide) h)
    refine ⟨i,mem_biUnion.mpr ⟨p-1-(s+k.primeFactors.card),mem_range.mpr (by omega),mem_filter.mpr ⟨mem_range.mpr hi,?_⟩⟩,?_⟩
    · rw [heq, show p-1-(p-1-(s+k.primeFactors.card)) = s+k.primeFactors.card by omega]
    · change v i / R = k
      rw [hv, Nat.mul_div_cancel_left _ hR]
  have hsum : T.card ≤ ∑ e ∈ range (p-s), (2:ℕ)^e := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro e he
    rw [← C_card]
    exact hC e (mem_range.mp he)
  have hlow := density L R hR.ne'
  rw [hF] at hlow
  have hup : (SFC L R).card < 2^(p-s) := by have := pow_sum (p-s); omega
  have hf := Nat.mul_lt_mul_of_pos_left hup (show 0 < 4*(2:ℕ)^w by positivity)
  exact (not_lt_of_ge hlow) hf
lemma large_witness {p : ℕ} (hp : 13 ≤ p) : ∃ m, v m = 2^(p-1) ∧ ∀ i < m, D (v i) < 2^p := by
  let A : ℕ := 2^p
  have hA : 8192 ≤ A := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hp
  let B := A^3
  let n := Nat.find (unbounded B)
  have hn : B ≤ v n := Nat.find_spec (unbounded B)
  have hn0 : n ≠ 0 := by
    intro he
    rw [he,vn_zero] at hn
    have hB : A ≤ B := Nat.le_self_pow (by decide) _
    omega
  have hsmall (i : ℕ) (hi : i < n) : D (v i) < A := by
    have hv : v i < B := by
      exact Nat.lt_of_not_ge (Nat.find_min (unbounded B) hi)
    have h4 := Dfour (v_pos i).ne'
    by_contra! hh
    have hle : A^4 ≤ D (v i)^4 := Nat.pow_le_pow_left hh _
    have ht : 8192 * v i < 8192 * B := Nat.mul_lt_mul_of_pos_left hv (by decide)
    have hs : 8192 * B ≤ A^4 := by
      calc
        _ ≤ A * B := Nat.mul_le_mul_right _ hA
        _ = _ := by dsimp [B]; ring
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  obtain ⟨m,hm,he⟩ := crossing hp (by simpa only [hk] using hn) (by simpa only [hk] using hsmall)
  exact ⟨m,he,fun i hi => hsmall i (hi.trans (by simpa only [hk] using hm))⟩

def runner : ℕ → ℕ × (ℕ → ℕ) × ℕ
  | 0 => (1,fun _ => 0,1)
  | n+1 =>
    let st := runner n
    let d := D st.1
    let k := st.2.1 d + 1
    let y := d * k
    (y,(fun d' => if d = d' then k else st.2.1 d'),max st.2.2 y)
lemma runner_ok (n : ℕ) : (runner n).1 = v n ∧ (runner n).2.1 = C n := by
  induction n with
  | zero => constructor <;> rfl
  | succ n ih =>
    simp only [runner, ih.1, ih.2]
    constructor
    · rw [v_step, C, if_pos rfl]
    · funext d
      rw [C]
      split_ifs <;> simp_all
lemma max_runner {i n : ℕ} (hi : i ≤ n) : v i ≤ (runner n).2.2 := by
  rw [← (runner_ok i).1]
  induction n, hi using Nat.le_induction with
  | base => cases i <;> simp [runner]
  | succ n hin ih => exact ih.trans (le_max_left _ _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma runs : ((runner 4).1 = 4 ∧ (runner 4).2.2 < 8) ∧
    ((runner 12).1 = 16 ∧ (runner 12).2.2 < 32) ∧
    ((runner 40).1 = 64 ∧ (runner 40).2.2 < 128) ∧
    ((runner 505).1 = 1024 ∧ (runner 505).2.2 < 2048) := by
  decide +kernel
lemma small_check {p n : ℕ} (hv : (runner n).1 = 2^(p-1)) (hb : (runner n).2.2 < 2^p) :
    ∃ m, v m = 2^(p-1) ∧ ∀ i < m, D (v i) < 2^p :=
  ⟨n,(runner_ok n).1.symm.trans hv,fun i hi => ((Dle (v i)).trans (max_runner hi.le)).trans_lt hb⟩
lemma witness {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : ∃ m, D (v m) = p ∧ ∀ i < m, D (v i) < 2^p := by
  have h : ∃ m, v m = 2^(p-1) ∧ ∀ i < m, D (v i) < 2^p := by
    by_cases hb : 13 ≤ p
    · exact large_witness hb
    · interval_cases p <;> norm_num at hp
      · exact small_check runs.1.1 runs.1.2
      · exact small_check runs.2.1.1 runs.2.1.2
      · exact small_check runs.2.2.1.1 runs.2.2.1.2
      · exact small_check runs.2.2.2.1 runs.2.2.2.2
  obtain ⟨m,hm,hs⟩ := h
  exact ⟨m,by rw [hm,Dpow Nat.prime_two]; omega,hs⟩

end A343

open A343

theorem OMA.solution : type_of% @OMA.S_oeis_a343327.main := by
  intro i j hi hij hpi hpj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  change (v k).Prime at hpi
  change (v l).Prime at hpj
  change v k < v l
  have hbig : 2 < v l := by
    have hl2 := hpj.two_le
    by_contra! hh
    have he : v l = 2 := by omega
    have := uniqueness Nat.prime_two (Or.inl (by omega : 3 ≤ l)) (Or.inl (by decide : 3 ≤ 3)) he v_init.2.2
    omega
  by_contra! hle
  have hlt : v l < v k := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · have := uniqueness hpi (Or.inl (by omega : 3 ≤ k)) (Or.inl (by omega : 3 ≤ l)) rfl h
      omega
  obtain ⟨m,hm,hs⟩ := witness hpj hbig
  obtain ⟨z,hz,hv⟩ := order_of_bounded_witness hpi hbig hlt rfl hm hs
  have := uniqueness hpj (Or.inr hbig) (Or.inr hbig) rfl hv
  omega