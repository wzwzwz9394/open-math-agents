import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @para1lel
-- Source: https://arxiv.org/abs/2207.12906 (background on the parent bound)

/-!
The tangent product inequality on deficient proper divisors bounds the
extra factor in the tail by 70. Thus at most one prime is repeated.
The core 5978505 covers multiples of 6 from 36 to 278400. Extend this cover
through the tail, bounding the excess by dropping a factor of 43. The
normalized excess is odd. Use 6 = 1 + 5 and 18 = 5 + 13. Exclude excess 30
by modular pruning, distinguishing a possible square. Complement the
excess representation to contradict weirdness.
-/

open Finset

private lemma decomp (ys : List (ℕ × ℕ)) (l : ℕ)
    (hy : (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p =>
      p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1+2))
      (fun _ => True) l)) :
    ∃ s : Finset ℕ, s.card = ys.length ∧ (∀ p ∈ s, p.Prime ∧ l ≤ p) ∧
      ∃ k : ℕ, 0 < k ∧ (k = 1 ∨ k ∈ s ∨ l*l ≤ k) ∧
        (ys.map (fun (p,e) => p^e)).prod = k * ∏ p ∈ s, p := by
  induction ys generalizing l with
  | nil => exact ⟨∅,rfl,by simp,1,by decide,Or.inl rfl,by simp⟩
  | cons x ys ih =>
    rcases x with ⟨p,e⟩
    obtain ⟨hl,hp,hpr,_,he,ht⟩ := hy
    change 0 < e at he
    change l ≤ p at hl
    change 2 < p at hp
    change Nat.Prime p at hpr
    obtain ⟨s,hc,hs,k,hk,hd,hy'⟩ := ih (p+2) ht
    have hnot : p ∉ s := fun h => by have := (hs p h).2;omega
    refine ⟨insert p s,by rw [card_insert_of_notMem hnot,hc,List.length_cons],?_,
      p^(e-1)*k, Nat.mul_pos (pow_pos hpr.pos _) hk,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact ⟨hpr,hl⟩
      exact ⟨(hs q h).1,by have := (hs q h).2;omega⟩
    · by_cases e1 : e = 1
      · rw [e1,Nat.sub_self,pow_zero,one_mul]
        rcases hd with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl (mem_insert_of_mem h))
        exact Or.inr (Or.inr ((Nat.mul_le_mul (show l ≤ p+2 by omega)
          (show l ≤ p+2 by omega)).trans h))
      by_cases e2 : e = 2
      · rw [e2,show 2-1=1 by decide,pow_one]
        by_cases hk1 : k = 1
        · rw [hk1,mul_one]
          exact Or.inr (Or.inl (mem_insert_self _ _))
        have hk' : l ≤ k := by
          rcases hd with h|h|h
          · contradiction
          · have := (hs k h).2
            omega
          exact le_trans (show l ≤ p+2 by omega)
            ((Nat.le_mul_of_pos_left _ (by omega : 0 < p+2)).trans h)
        exact Or.inr (Or.inr (Nat.mul_le_mul hl hk'))
      right;right
      exact le_trans (Nat.mul_le_mul hl hl) (le_trans (by
        rw [←sq]; exact Nat.pow_le_pow_right hpr.pos (by omega : 2 ≤ e-1))
          (Nat.le_mul_of_pos_right _ hk))
    · simp only [List.map_cons,List.prod_cons,hy',prod_insert hnot]
      rw [show p^e = p^(e-1)*p by rw [← pow_succ,Nat.sub_add_cancel he]]
      ring

private lemma coprime {p : ℕ} (hp : p.Prime) (hl : 45 ≤ p) : ¬p ∣ 5978505 := by
  intro hd
  rw [show (5978505:ℕ) = 3*5*13*23*31*43 by decide] at hd
  rcases hp.dvd_mul.mp hd with hd|h
  · rcases hp.dvd_mul.mp hd with hd|h
    · rcases hp.dvd_mul.mp hd with hd|h
      · rcases hp.dvd_mul.mp hd with hd|h
        · rcases hp.dvd_mul.mp hd with hd|h
          · have := Nat.le_of_dvd (by decide : 0 < 3) hd
            omega
          · have := Nat.le_of_dvd (by decide : 0 < 5) h
            omega
        · have := Nat.le_of_dvd (by decide : 0 < 13) h
          omega
      · have := Nat.le_of_dvd (by decide : 0 < 23) h
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 31) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 43) h
    omega

private def sums : List ℕ → ℕ
  | [] => 1
  | a :: l => sums l ||| (sums l <<< a)

private lemma realize (l : List ℕ) (hl : l.Nodup) (t : ℕ)
    (ht : (sums l).testBit t = true) :
    ∃ u ⊆ l.toFinset, ∑ x ∈ u, x = t := by
  induction l generalizing t with
  | nil =>
    cases t with
    | zero => exact ⟨∅,empty_subset _,sum_empty⟩
    | succ t => simp [sums,Nat.testBit_succ] at ht
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.nodup_cons.mp hl
    rw [sums,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at ht
    rw [List.toFinset_cons]
    rcases ht with ht | ⟨hle,ht⟩
    · obtain ⟨u,hu,he⟩ := ih hl' t ht
      exact ⟨u,hu.trans (subset_insert _ _),he⟩
    · obtain ⟨u,hu,he⟩ := ih hl' (t-a) ht
      have hnot : a ∉ u := fun h => ha (List.mem_toFinset.mp (hu h))
      exact ⟨insert a u,insert_subset_insert a hu,by rw [sum_insert hnot,he];omega⟩

private def covers (d c : ℕ) :=
  ∀ k : ℕ, 6 ≤ k → k ≤ c → ∃ s ⊆ d.properDivisors, ∑ x ∈ s, x = 6*k

private lemma core : covers 5978505 46400 := by
  intro k hk hk'
  let L : List ℕ := [1,3,5,13,15,23,31,39,43,65,69,93,115,129,155,195,215,299,345,403,465,559,645,713,897,989,1209,1333,1495,1677,2015,2139,2795,2967,3565,3999,4485,4945,6045,6665,8385,9269,10695,12857,14835,17329,19995,27807,30659,38571,46345]
  have h : ((sums L ||| (2^36-1)) &&& (2^278401-1)) = 2^278401-1 := by
    unfold L
    decide +kernel
  have hbit := congrArg (fun n : ℕ => n.testBit (6*k)) h
  have hu : 6*k < 278401 := by omega
  have hl : ¬6*k < 36 := by omega
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    decide_eq_true hu,decide_eq_false hl,Bool.or_false,Bool.and_true] at hbit
  obtain ⟨s,hs,he⟩ := realize L (by unfold L;decide) _ hbit
  have hdiv : ∀ x ∈ L.toFinset, x ∣ 5978505 ∧ x < 5978505 := by unfold L; decide +kernel
  exact ⟨s,fun x hx => Nat.mem_properDivisors.mpr (hdiv x (hs hx)),he⟩

private lemma grow_pow (d c p e : ℕ) (hp : 0 < p) (hne : ¬p ∣ d)
    (hcap : 6*p+6 ≤ c) (hc : covers d c) :
    covers (d*p^e) (c*p^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    intro k hk hk'
    have hsub : d.properDivisors ⊆ (d*p^e*p).properDivisors := by
      intro x hx
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hx
      rw [mul_assoc d]
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
        hl.trans_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hp _) hp))⟩
    by_cases low : k ≤ c
    · obtain ⟨s,hs,he⟩ := hc k hk low
      exact ⟨s,hs.trans hsub,he⟩
    let q := (k-6)/p
    let r := (k-6)%p
    have hr : r < p := Nat.mod_lt _ hp
    have he : r+p*q = k-6 := Nat.mod_add_div _ _
    have hq : 6 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hq' : q ≤ c*p^e := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [mul_comm p (c*p^e)]
      omega
    obtain ⟨u,hu,hu'⟩ := hc (r+6) (by omega) (by omega)
    obtain ⟨v,hv,hv'⟩ := ih q hq hq'
    have hdis : Disjoint u (v.image (p*·)) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨y,_,rfl⟩ := mem_image.mp hy
      exact hne ((Nat.dvd_mul_right p y).trans (Nat.mem_properDivisors.mp (hu hx)).1)
    refine ⟨u ∪ v.image (p*·),union_subset (hu.trans hsub) ?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hv hy)
      rw [mul_comm p]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hd p,Nat.mul_lt_mul_of_pos_right hl hp⟩
    · rw [sum_union hdis,sum_image (fun a _ b _ hh => Nat.mul_left_cancel hp hh),
        hu',← Finset.mul_sum,hv',mul_left_comm p 6]
      omega

private lemma grow (d c p : ℕ) (hp : 0 < p) (hne : ¬p ∣ d)
    (hcap : 6*p+6 ≤ c) (hc : covers d c) :
    covers (d*p) (c*p) := by
  simpa using grow_pow d c p 1 hp hne hcap hc

private lemma grow_rest (A C : ℕ) (hC : 2088000 ≤ C) (hbase : covers A C) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p ∧ p ≤ 20363 ∧ ¬p ∣ A) :
    covers (A*(∏ p ∈ s, p)) (C*(∏ p ∈ s, p)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hbase
  | @insert p s hnot ih =>
    obtain ⟨hp,_,hhi,hne⟩ := hs p (mem_insert_self _ _)
    have ht := fun q hq => hs q (mem_insert_of_mem hq)
    have hcp : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht r hr).1).mpr fun he => hnot (he ▸ hr)
    have hnd : ¬p ∣ A*(∏ r ∈ s, r) :=
      hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hne).mul_right hcp)
    have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p h => (ht p h).1.pos
    rw [prod_insert hnot,mul_comm p,← mul_assoc,← mul_assoc]
    exact grow _ _ _ hp.pos hnd (by
      have := Nat.mul_le_mul_right (∏ p ∈ s, p) hC
      omega) (ih ht)

private lemma grow_all (s : Finset ℕ) (hc : s.card = 6)
    (hn : 5978505*(∏ p ∈ s, p) < 10^21)
    (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p ∧ p ≤ 20363 ∧ ¬p ∣ 5978505) :
    covers (5978505*(∏ p ∈ s, p)) (46400*(∏ p ∈ s, p)) := by
  let p := s.min' (card_pos.mp (by omega))
  have hps : p ∈ s := s.min'_mem _
  obtain ⟨hp,hlo,_,hnd⟩ := hs p hps
  have hcap : 6*p+6 ≤ 46400 := by
    by_contra! h
    have hprod : (∏ _x ∈ s, 7733) ≤ ∏ x ∈ s, x :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun x hx =>
        le_trans (by omega : 7733 ≤ p) (s.min'_le x hx))
    rw [prod_const,hc] at hprod
    omega
  have hbase := grow _ _ p hp.pos hnd hcap core
  rw [← mul_prod_erase _ (fun q => q) hps,← mul_assoc,← mul_assoc]
  apply grow_rest _ _ (by omega) hbase
  intro q hq
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  obtain ⟨hqpr,hqlo,hqhi,hqd⟩ := hs q hq'
  exact ⟨hqpr,hqlo,hqhi,hqpr.coprime_iff_not_dvd.mp
    ((hqpr.coprime_iff_not_dvd.mpr hqd).mul_right ((Nat.coprime_primes hqpr hp).mpr hne))⟩

private lemma grow_full (s : Finset ℕ) (hc : s.card = 6)
    (hn : 5978505*(∏ p ∈ s, p) < 10^21)
    (r : ℕ) (hr : r = 1 ∨ r ∈ s) (hr' : r ≤ 70)
    (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p ∧ p ≤ 20363 ∧ ¬p ∣ 5978505) :
    covers (5978505*(r*∏ p ∈ s, p)) (46400*(r*∏ p ∈ s, p)) := by
  rcases hr with rfl|hr
  · rw [one_mul]; exact grow_all s hc hn hs
  obtain ⟨hp,hlo,_,hnd⟩ := hs r hr
  have hbase := grow_pow _ _ r 2 hp.pos hnd (by omega) core
  rw [← mul_prod_erase _ (fun x => x) hr,← mul_assoc r r,← sq,← mul_assoc,← mul_assoc]
  apply grow_rest _ _ (by
    have : 45^2 ≤ r^2 := Nat.pow_le_pow_left hlo _
    omega) hbase
  intro q hq
  obtain ⟨hne,hq'⟩ := mem_erase.mp hq
  obtain ⟨hqpr,hqlo,hqhi,hqd⟩ := hs q hq'
  exact ⟨hqpr,hqlo,hqhi,hqpr.coprime_iff_not_dvd.mp
    ((hqpr.coprime_iff_not_dvd.mpr hqd).mul_right
      (((Nat.coprime_primes hqpr hp).mpr hne).pow_right _))⟩

private def blocked (A B q t : ℕ) : Bool :=
  if ¬ A.gcd B ∣ t then true else if A.gcd B ≠ 1 then false else
    let z := ((-B.gcdA A * (t:ℤ)) % (A:ℤ)).toNat
    decide (A ∣ B*z+t ∧ 167265896741743 < q*(z%A))

private lemma admissible (A B q D P t : ℕ) (hk : q*P ≤ 167265896741743)
    (he : A*D = B*P+t) : blocked A B q t = false := by
  have hd : A ∣ B*P+t := ⟨D,he.symm⟩
  have hdt : A.gcd B ∣ t :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) _)).mp
      ((Nat.gcd_dvd_left A B).trans hd)
  rw [blocked,if_neg (not_not.mpr hdt)]
  by_cases hcp : A.gcd B = 1
  case neg => rw [if_pos hcp]
  rw [if_neg (not_not.mpr hcp),decide_eq_false_iff_not]
  let z := ((-B.gcdA A * (t:ℤ)) % (A:ℤ)).toNat
  rintro ⟨hz,ht⟩
  have hz' : B*z + t ≡ B*P + t [MOD A] :=
    (Nat.modEq_zero_iff_dvd.mpr hz).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  have hm : z%A = P%A := Nat.ModEq.cancel_left_of_coprime hcp (Nat.ModEq.add_right_cancel' _ hz')
  change 167265896741743 < q*(z%A) at ht
  rw [hm] at ht
  exact ht.not_ge ((Nat.mul_le_mul_left _ (Nat.mod_le P A)).trans hk)

private def forbidden (A B q : ℕ) : Bool :=
  let d := A.gcd B
  [5].all fun t =>
    if d ∣ t then blocked (A/d) (B/d) q (t/d) else true

private lemma possible (A B q D P : ℕ) (hk : q*P ≤ 167265896741743)
    (ha : B*P < A*D) (he : A*D-B*P ∈ [5]) : forbidden A B q = false := by
  let d := A.gcd B
  let t := A*D-B*P
  have hdt : d ∣ t := Nat.dvd_sub
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) _)
  have hdA : d*(A/d) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hdB : d*(B/d) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mul_pos_right
    (Nat.zero_le _ |>.trans_lt ha))
  have eq : A/d*D = B/d*P + t/d := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [mul_add,← mul_assoc,← mul_assoc,hdA,hdB,Nat.mul_div_cancel' hdt]
    unfold t
    omega
  rw [Bool.eq_false_iff]
  intro h
  have hit := List.all_eq_true.mp h t he
  rw [if_pos hdt,admissible _ _ _ _ _ _ hk eq] at hit
  contradiction

private lemma even_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    2^s.card ∣ ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    obtain ⟨hp,hl⟩ := hs p (mem_insert_self _ _)
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rw [card_insert_of_notMem hnot,pow_succ',prod_insert hnot]
    exact Nat.mul_dvd_mul (by omega) (ih fun q hq => hs q (mem_insert_of_mem hq))

private def closes : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, q, h =>
    decide (1892352*h - 1992835*q ∉ [5])
  | m+1, l, q, h =>
    if forbidden (1892352*h*2^(m+1)) (1992835*q) q ∨ 167265896741743 < q ∨ 1992836*q ≤ 1892352*h then true
    else if 0 < m ∧ 167265896741743 * 51^(51*(m+1)) * (1992836*q)^52 ≤
        q * 52^(52*(m+1)) * (1892352*h)^52 then true
    else
      let lo := max l (1892352*h / (1992836*q - 1892352*h) + 1)
      let hi := if 1892352*h < 1992835*q then min 20363 (1992835*q*(m+1)/(1992835*q - 1892352*h)) else 20363
      let first := lo + (lo+1)%2
      let last := if m = 1 then min hi (Nat.sqrt (167265896741743/q)) else hi
      (List.range' first ((last+2-first)/2) 2).all fun p =>
        if q*p^(m+1) ≤ 167265896741743 ∧
            ((p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97))
        then closes m (p+1) (q*p) (h*(p+1))
        else true

private lemma tangent (b p : ℕ) (hb : 0 < b) (hp : 0 < p) :
    (b+1)^(b+1) * p^b ≤ b^b * (p+1)^(b+1) := by
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  let a := ((b:ℚ)/p - 1) / (b+1)
  have ha : -2 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    linarith [show 0 ≤ (b:ℚ)/p by positivity]
  have h := one_add_mul_le_pow ha (b+1)
  have he : 1 + (↑(b+1:ℕ) : ℚ) * a = (b:ℚ)/p := by unfold a; push_cast; field_simp; ring
  have hf : 1 + a = (b:ℚ)*(p+1)/(p*(b+1)) := by unfold a; field_simp; ring
  rw [he,hf,div_pow,div_le_div_iff₀ hp' (by positivity),mul_comm _ (p:ℚ)] at h
  have hh : b * (p*(b+1))^(b+1) ≤ p * (b*(p+1))^(b+1) := by exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hb hp)
  calc
    _ = b * (p*(b+1))^(b+1) := by rw [mul_pow, pow_succ p]; ring
    _ ≤ _ := hh
    _ = _ := by rw [mul_pow, pow_succ b b]; ring

private lemma prune (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (b A B q : ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hsize : q * (∏ p ∈ s, p) ≤ 167265896741743)
    (hdef : A * (∏ p ∈ s, (p+1)) < B * (∏ p ∈ s, p)) :
    q * (b+1)^((b+1)*s.card) * A^(b+1) < 167265896741743 * b^(b*s.card) * B^(b+1) := by
  let P := ∏ p ∈ s, p
  let D := ∏ p ∈ s, (p+1)
  have ht : (∏ p ∈ s, (b+1)^(b+1) * p^b) ≤ ∏ p ∈ s, b^b * (p+1)^(b+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => tangent b p hb (hs p hp).pos)
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prod_pow, prod_pow,
    ← pow_mul, ← pow_mul] at ht
  apply Nat.lt_of_mul_lt_mul_left (a:=P^b)
  calc
    _ = q * A^(b+1) * ((b+1)^((b+1)*s.card) * P^b) := by ring
    _ ≤ q * A^(b+1) * (b^(b*s.card)*D^(b+1)) := Nat.mul_le_mul_left _ ht
    _ = q * b^(b*s.card) * (A * D)^(b+1) := by rw [mul_pow]; ring
    _ < q * b^(b*s.card) * (B * P)^(b+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hdef (by omega)) (by positivity)
    _ = P^b * ((q * P) * b^(b*s.card) * B^(b+1)) := by rw [mul_pow, pow_succ P]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize))

private lemma tail_control (s : Finset ℕ) (p : ℕ) (hl : ∀ x ∈ s, p ≤ x) :
    p * (∏ x ∈ s, (x+1)) ≤ p * (∏ x ∈ s, x) + s.card * (∏ x ∈ s, (x+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h := ih (fun r hr => hl r (mem_insert_of_mem hr))
    rw [prod_insert hx,prod_insert hx,card_insert_of_notMem hx]
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    calc
      _ = x * (p * D) + p * D := by ring
      _ ≤ x * (p * P + s.card * D) + x * D :=
        Nat.add_le_add (Nat.mul_le_mul_left x h)
          (Nat.mul_le_mul_right _ (hl x (mem_insert_self _ _)))
      _ ≤ _ := by unfold D P; nlinarith [Nat.zero_le (∏ y ∈ s, (y+1)), Nat.zero_le (s.card * (∏ y ∈ s, (y+1)))]

private lemma upper (s : Finset ℕ) (p q h : ℕ) (hp : 0 < p)
    (hl : ∀ x ∈ s, p ≤ x)
    (ha : 1992835*q*(∏ x ∈ s, x) < 1892352*h*(∏ x ∈ s, (x+1))) (hcap : p ≤ 20363) :
    p ≤ if 1892352*h < 1992835*q then min 20363 (1992835*q*s.card/(1992835*q-1892352*h)) else 20363 := by
  split
  · rename_i ht
    apply le_min hcap
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 1992835*q-1892352*h)).mpr
    let D := ∏ y ∈ s, (y+1)
    let P := ∏ y ∈ s, y
    have hb : 1992835*q*(p*D) ≤ 1992835*q*(p*P+s.card*D) := Nat.mul_le_mul_left _ (tail_control s p hl)
    have he : p * (1992835*q-1892352*h) + p * (1892352*h) = p * (1992835*q) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel ht.le]
    have hltd : p*(1992835*q*P) < p*(1892352*h*D) := Nat.mul_lt_mul_of_pos_left ha hp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < D from prod_pos fun _ _ => Nat.succ_pos _)
    have hz := congrArg (· * D) he
    nlinarith only [hb,hltd,hz]
  · exact hcap

private lemma search (m : ℕ) (q h l : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ l ≤ p ∧ p ≤ 20363)
    (hc : s.card = m) (hl5 : 5 ≤ l) (hq : 0 < q)
    (hk : q * (∏ p ∈ s, p) ≤ 167265896741743)
    (ha : 1992835*q*(∏ x ∈ s, x) < 1892352*h*(∏ x ∈ s, (x+1)))
    (hd : 1892352*h*(∏ x ∈ s, (x+1)) < 1992836*q*(∏ x ∈ s, x))
    (he : 1892352*h*(∏ x ∈ s, (x+1)) - 1992835*q*(∏ x ∈ s, x) ∈ [5])
    (ht : closes m l q h = true) :
    False := by
  induction m generalizing q h l s with
  | zero =>
    have heq := card_eq_zero.mp hc
    rw [closes,decide_eq_true_eq] at ht
    subst s
    simp only [prod_empty,mul_one] at hk ha hd he
    exact ht he
  | succ m ih =>
    let p := s.min' (card_pos.mp (by omega))
    have hps : p ∈ s := s.min'_mem _
    have hl : ∀ r ∈ s, p ≤ r := fun r hr => s.min'_le r hr
    obtain ⟨hp,hpl,hpu⟩ := hs p hps
    have hpr : ∀ x ∈ s, x.Prime := fun x hx => (hs x hx).1
    have hqp := prune s hpr 51 (1892352*h) (1992836*q) q (by decide) hq hk hd
    rw [hc] at hqp
    let t := s.erase p
    let P := ∏ x ∈ t, x
    let D := ∏ x ∈ t, (x+1)
    have ep : (∏ x ∈ s, x) = p*P := (mul_prod_erase s (fun x => x) hps).symm
    have ed : (∏ x ∈ s, (x+1)) = (p+1)*D := (mul_prod_erase s (fun x => x+1) hps).symm
    have hP : 0 < P := prod_pos fun x hx => (hpr x (mem_erase.mp hx).2).pos
    have hPD : P ≤ D := prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.le_succ _
    have hsmall : 1892352*h*(p+1) < 1992836*q*p := by
      apply Nat.lt_of_mul_lt_mul_right (a:=P)
      rw [ed,ep,← mul_assoc,← mul_assoc] at hd
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hPD) hd
    have hsep : 1892352*h < 1992836*q := by
      apply Nat.lt_of_mul_lt_mul_right (a:=p)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ p)) hsmall
    have hlo : max l (1892352*h / (1992836*q - 1892352*h) + 1) ≤ p := by
      apply max_le hpl
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 1992836*q - 1892352*h)).mpr
      rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
      nlinarith only [hsmall]
    have hhi := upper s p q h hp.pos hl ha hpu
    rw [hc] at hhi
    have hkq : q * p^(m+1) ≤ 167265896741743 := by
      have hpw : (∏ _x ∈ s, p) ≤ ∏ x ∈ s, x :=
        prod_le_prod (fun _ _ => Nat.zero_le _) hl
      rw [prod_const,hc] at hpw
      exact (Nat.mul_le_mul_left q hpw).trans hk
    have hq' : q ≤ 167265896741743 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)) hkq
    obtain ⟨D',hD'⟩ := even_prod s (fun x hx => ⟨hpr x hx,hl5.trans (hs x hx).2.1⟩)
    rw [hc] at hD'
    have he' := he
    have ha' := ha
    rw [hD',← mul_assoc] at he' ha'
    rw [closes,possible _ _ _ _ _ hk ha' he',if_neg (not_or.mpr ⟨by decide,not_or.mpr ⟨not_lt.mpr hq',not_le.mpr hsep⟩⟩),
      if_neg (fun h => hqp.not_ge h.2)] at ht
    have hit := List.all_eq_true.mp ht p
    have htest : (p ≤ 97 ∧ p.Prime) ∨ p.Coprime (Nat.factorial 97) := by
      by_cases hu : p ≤ 97
      · exact Or.inl ⟨hu,hp⟩
      exact Or.inr (hp.coprime_iff_not_dvd.mpr (fun hf => hu (hp.dvd_factorial.mp hf)))
    let lo := max l (1892352*h / (1992836*q - 1892352*h) + 1)
    have hod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hh : m = 1 → p ≤ Nat.sqrt (167265896741743 / q) := by
      intro hm
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le hq).mpr
      rw [mul_comm q] at hkq
      rw [← sq]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))) hkq
    specialize hit (List.mem_range'.mpr ⟨(p - (lo + (lo+1)%2))/2, by
      unfold lo
      split <;> omega, by unfold lo; omega⟩)
    rw [if_pos (And.intro hkq htest)] at hit
    rw [ep] at hk
    rw [ep,ed] at hd ha he
    apply ih (q*p) (h*(p+1)) (p+1) t _ _ (by omega) (Nat.mul_pos hq hp.pos) _ _ _ _ hit
    · intro x hx
      obtain ⟨hne,hsx⟩ := mem_erase.mp hx
      exact ⟨hpr x hsx, lt_of_le_of_ne (hl x hsx) (Ne.symm hne), (hs x hsx).2.2⟩
    · unfold t; rw [card_erase_of_mem hps]; omega
    · simpa only [mul_assoc] using hk
    · simpa only [mul_assoc] using ha
    · simpa only [mul_assoc] using hd
    · simpa only [mul_assoc] using he

private lemma tail_sum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ d ∈ (∏ p ∈ s, p).divisors, d) = ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    have hp := hs p (mem_insert_self p s)
    have ht : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht r hr)).mpr fun he => hnot (he ▸ hr)
    rw [prod_insert hnot,prod_insert hnot,hc.sum_divisors_mul,ih ht,
      Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm 1 p]

private lemma sum_full : (∑ i ∈ (5978505:ℕ).divisors, i) = 11354112 := by
  rw [show (5978505:ℕ) = 3*5*13*23*31*43 by decide,
    (by decide : Nat.Coprime (3*5*13*23*31) 43).sum_divisors_mul,
    (by decide : Nat.Coprime (3*5*13*23) 31).sum_divisors_mul,
    (by decide : Nat.Coprime (3*5*13) 23).sum_divisors_mul,
    (by decide : Nat.Coprime (3*5) 13).sum_divisors_mul,
    (by decide : Nat.Coprime 3 5).sum_divisors_mul]
  decide +kernel

private lemma sum_short : (∑ i ∈ (139035:ℕ).divisors, i) = 258048 := by
  rw [show (139035:ℕ) = 3*5*13*23*31 by decide,
    (by decide : Nat.Coprime (3*5*13*23) 31).sum_divisors_mul,
    (by decide : Nat.Coprime (3*5*13) 23).sum_divisors_mul,
    (by decide : Nat.Coprime (3*5) 13).sum_divisors_mul,
    (by decide : Nat.Coprime 3 5).sum_divisors_mul]
  decide +kernel

private lemma deficit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p)
    (hdef : (5978505 * ∏ p ∈ s, p).Deficient) :
    11354112 * (∏ p ∈ s, (p+1)) < 11957010 * (∏ p ∈ s, p) := by
  have hcop : Nat.Coprime 5978505 (∏ p ∈ s, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hs p hp).1.coprime_iff_not_dvd.mpr (coprime (hs p hp).1 (hs p hp).2)).symm
  rw [← sum_full,← tail_sum s (fun p hp => (hs p hp).1),← hcop.sum_divisors_mul,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hdef
  omega

private lemma no_spare (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p) (hc : s.card = 6)
    (r : ℕ) (hr : 71 ≤ r)
    (hn : 5978505*(r * ∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (5978505*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have hlt : P < r*P := by
    have := Nat.mul_le_mul_right P hr
    omega
  have hdef := hd (5978505*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _),Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune s (fun p hp => (hs p hp).1) 115 11354112 11957010 r (by decide)
    (by omega) (by omega) (deficit s hs hdef)
  rw [hc] at h
  have c : 167265896741743 * 115^(115*6) * 11957010^(115+1) ≤
      (71:ℕ) * (115+1)^((115+1)*6) * 11354112^(115+1) := by decide +kernel
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))

private lemma bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p) (hc : s.card = 6)
    (hn : 5978505*(∏ p ∈ s, p) < 10^21)
    (hd : ∀ d ∈ (5978505*(∏ p ∈ s, p)).properDivisors, d.Deficient)
    (p : ℕ) (hp : p ∈ s) : p ≤ 20363 := by
  let t := s.erase p
  let P := ∏ x ∈ t, x
  have ht : ∀ x ∈ t, x.Prime ∧ 45 ≤ x := fun x hx => hs x (mem_of_mem_erase hx)
  have hP : 0 < P := prod_pos fun x hx => (ht x hx).1.pos
  have heq : p*P = ∏ x ∈ s, x := mul_prod_erase _ (fun x => x) hp
  have hlt : P < ∏ x ∈ s, x := by
    rw [← heq]
    have := Nat.mul_le_mul_right P (hs p hp).2
    omega
  have hdef := hd (5978505*P) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ (by rw [← heq];exact Nat.dvd_mul_left _ _),
      Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩)
  have h := prune t (fun x hx => (ht x hx).1) 96 11354112 11957010 p (by decide)
    (hs p hp).1.pos (show p*P ≤ _ by omega) (deficit t ht hdef)
  rw [show t.card = 5 by unfold t;rw [card_erase_of_mem hp,hc]] at h
  have c : 167265896741743 * 96^(96*5) * 11957010^(96+1) ≤
      (20364:ℕ) * (96+1)^((96+1)*5) * 11354112^(96+1) := by decide +kernel
  by_contra! hlt'
  exact h.not_ge (le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt')))

private lemma finite_check : closes 6 45 1 1 = true := by
  rw [closes]
  split
  · rfl
  split
  · rfl
  apply List.all_eq_true.mpr
  intro p hp
  change p ∈ List.range' 45 37 2 at hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  interval_cases i <;> decide +kernel

private lemma square_check (r : ℕ) (hr : r.Prime) (hlo : 45 ≤ r) (hhi : r ≤ 70) :
    closes 5 45 (r^2) (1+r+r^2) = true := by
  have h : ∀ p ∈ Icc 45 70, Nat.Prime p → closes 5 45 (p^2) (1+p+p^2) = true := by
    decide +kernel
  exact h r (mem_Icc.mpr ⟨hlo,hhi⟩) hr

private lemma gap_search (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p ∧ p ≤ 20363)
    (hc : s.card = 6) (r : ℕ) (hr : r = 1 ∨ r ∈ s) (hr' : r ≤ 70)
    (Q D : ℕ) (heq : Q = r * ∏ x ∈ s, x) (hd : D = ∑ x ∈ Q.divisors, x)
    (hk : Q ≤ 167265896741743) (ha : 1992835*Q < 1892352*D) (hu : 1892352*D < 1992836*Q)
    (he : 1892352*D - 1992835*Q ∈ [5]) : False := by
  subst D Q
  rcases hr with rfl|hr
  · rw [one_mul] at hk ha hu he
    rw [tail_sum s (fun x hx => (hs x hx).1)] at ha hu he
    refine search 6 1 1 45 s hs hc (by decide) (by decide) (by rw [one_mul]; exact hk)
      ?_ ?_ ?_ finite_check
    · simpa only [mul_one] using ha
    · simpa only [mul_one] using hu
    · simpa only [mul_one] using he
  obtain ⟨hp,hl,_⟩ := hs r hr
  let t := s.erase r
  have ht : ∀ p ∈ t, p.Prime ∧ 45 ≤ p ∧ p ≤ 20363 := fun p h => hs p (mem_erase.mp h).2
  have hcp : (r^2).Coprime (∏ p ∈ t, p) :=
    Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun p h =>
      (Nat.coprime_primes hp (ht p h).1).mpr (Ne.symm (mem_erase.mp h).1))
  have eq : (r * ∏ p ∈ s, p) = r^2 * ∏ p ∈ t, p := by
    rw [← mul_prod_erase _ (fun x => x) hr,← mul_assoc,← sq]
  have sqsum : (∑ x ∈ (r^2).divisors, x) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hp]
    simp [sum_range_succ]
  rw [eq] at hk ha hu he
  rw [hcp.sum_divisors_mul,sqsum,tail_sum t (fun x hx => (ht x hx).1)] at ha hu he
  apply search 5 (r^2) (1+r+r^2) 45 t ht _ (by decide) (pow_pos hp.pos _) hk _ _ _
    (square_check r hp hl hr')
  · unfold t; rw [card_erase_of_mem hr,hc]
  · simpa only [mul_assoc] using ha
  · simpa only [mul_assoc] using hu
  · simpa only [mul_assoc] using he

private lemma odd_five {x y : ℕ} (hx : 2 ∣ x) (hy : ¬ 2 ∣ y)
    (hl : y < x) (bad : x-y ≠ 1 ∧ x-y ≠ 3 ∧ x-y < 6) :
    x-y ∈ [5] := by rw [List.mem_singleton];omega

private lemma ensure_small (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p)
    (hc : s.card = 6) (r : ℕ) (hrmem : r = 1 ∨ r ∈ s) (hr' : r ≤ 70)
    (hb : ∀ p ∈ s, p ≤ 20363) (Q : ℕ) (heq : Q = r * ∏ p ∈ s, p)
    (hn : 5978505*Q < 10^21) (hQ : 45 ≤ Q) (hodd : ¬ 2 ∣ Q)
    (D : ℕ) (hd : D = ∑ x ∈ Q.divisors, x) (hlow : 1992835*Q < 1892352*D) :
    let E := 1892352*D - 1992835*Q; E = 1 ∨ E = 3 ∨ 6 ≤ E := by
  intro E
  have hsmall : E = 1 ∨ E = 3 ∨ 6 ≤ E := by
    by_contra! bad
    have he : 1892352*D - 1992835*Q ∈ [5] := by
      have h1 : 2 ∣ 1892352*D := dvd_mul_of_dvd_left (by decide) _
      have h2 : ¬2 ∣ 1992835*Q := fun h => hodd ((by decide : Nat.Coprime 2 1992835).dvd_of_dvd_mul_left h)
      exact odd_five h1 h2 hlow bad
    exact gap_search s (fun p hp => ⟨(hs p hp).1,(hs p hp).2,hb p hp⟩)
      hc r hrmem hr' Q D heq hd (by omega) hlow (by omega) he
  exact hsmall

private lemma finish (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 45 ≤ p)
    (hc : s.card = 6) (r : ℕ) (hr : 0 < r) (hge : r = 1 ∨ r ∈ s ∨ 45*45 ≤ r)
    (hn : 5978505*(r * ∏ p ∈ s, p) < 10^21)
    (hw : (5978505*(r * ∏ p ∈ s, p)).Weird)
    (hd : ∀ d ∈ (5978505*(r * ∏ p ∈ s, p)).properDivisors, d.Deficient) : False := by
  have hr' : r ≤ 70 := by
    by_contra! big
    exact no_spare s hs hc r big hn hd
  have hrmem : r = 1 ∨ r ∈ s := by
    rcases hge with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    omega
  obtain ⟨ha,hnot⟩ := hw
  let P := ∏ p ∈ s, p
  let Q := r*P
  let D := ∑ x ∈ Q.divisors, x
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hP : 45 ≤ P := by
    have h : (∏ _p ∈ s, 45) ≤ P :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).2)
    rw [prod_const,hc] at h
    omega
  have hPQ : P ≤ Q := Nat.le_mul_of_pos_left P hr
  have hsub : (5978505*P).properDivisors ⊆ (5978505*Q).properDivisors := by
    intro x hx
    obtain ⟨hdv,hl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr
      ⟨hdv.trans (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left _ _)),hl.trans_le
        (Nat.mul_le_mul_left _ hPQ)⟩
  change 5978505*Q < 10^21 at hn
  have hn' : 5978505*P < 10^21 := by omega
  have hb := bound s hs hc hn' (fun d h => hd d (hsub h))
  have hrc : Nat.Coprime 5978505 r ∧ Nat.Coprime 2 r := by
    rcases hrmem with he|hm
    · rw [he]; simp
    exact ⟨((hpr r hm).coprime_iff_not_dvd.mpr (coprime (hpr r hm) (hs r hm).2)).symm,
      (Nat.coprime_primes Nat.prime_two (hpr r hm)).mpr (by have := (hs r hm).2; omega)⟩
  have hcop : Nat.Coprime 5978505 Q := hrc.1.mul_right
    (Nat.Coprime.prod_right fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (coprime (hpr p hp) (hs p hp).2)).symm)
  have hodd : ¬ 2 ∣ Q :=
    Nat.prime_two.coprime_iff_not_dvd.mp (hrc.2.mul_right
      (Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes Nat.prime_two (hpr p hp)).mpr (by have := (hs p hp).2;omega)))
  have heq : (∑ i ∈ (5978505*Q).properDivisors, i) + 5978505*Q = 11354112*D := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self,hcop.sum_divisors_mul,sum_full]
  unfold Nat.Abundant at ha
  change 5978505*Q < (∑ i ∈ (5978505*Q).properDivisors, i) at ha
  let E := 1892352*D - 1992835*Q
  have hlow : 1992835*Q < 1892352*D := by omega
  have hsmall : E = 1 ∨ E = 3 ∨ 6 ≤ E := ensure_small s hs hc r hrmem hr' hb Q rfl hn
    (hP.trans hPQ) hodd D rfl hlow
  have hshort : 258048*D < 278070*Q := by
    have hcp : Nat.Coprime 139035 Q := hcop.of_dvd_left (by decide)
    have hdef := hd (139035*Q) (Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right (by decide) Q,by change 139035*Q < 5978505*Q; omega⟩)
    unfold Nat.Deficient at hdef
    unfold D
    rw [← sum_short,← hcp.sum_divisors_mul,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbig : E ≤ 46400*Q := by unfold E;omega
  have cover : ∃ u ⊆ (5978505*Q).properDivisors, ∑ i ∈ u, i = 6*E := by
    rcases hsmall with h|h|h
    · refine ⟨{1,5},?_,by rw [h];decide⟩
      intro x hx
      have ha : x ∣ 5978505 ∧ x < 5978505 := by
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left ha.1 _,by omega⟩
    · refine ⟨{5,13},?_,by rw [h];decide⟩
      intro x hx
      have ha : x ∣ 5978505 ∧ x < 5978505 := by
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left ha.1 _,by omega⟩
    exact grow_full s hc hn' r hrmem hr' (fun p hp =>
      ⟨hpr p hp,(hs p hp).2,hb p hp,coprime (hpr p hp) (hs p hp).2⟩) E h hbig
  obtain ⟨u,hu,hue⟩ := cover
  apply hnot
  refine ⟨show 0 < 5978505*Q by omega,(5978505*Q).properDivisors \ u,sdiff_subset,?_⟩
  have hsum := sum_sdiff (f:=fun x => x) hu
  unfold E at hue
  change (∑ i ∈ (5978505*Q).properDivisors \ u, i) = 5978505*Q
  omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2
  intro fitsBox closed xs ys hbox _ n hn hw hd
  obtain ⟨hx,hy,hc⟩ := hbox
  cases hx with
  | cons h1 tail =>
    cases tail with
    | cons h2 tail =>
      cases tail with
      | cons h3 tail =>
        cases tail with
        | cons h4 tail =>
          cases tail with
          | cons h5 tail =>
            cases tail with
            | cons h6 tail =>
              cases tail
              obtain ⟨s,hs,hp,k,hk,hsk,hy'⟩ := decomp ys 45 hy
              have eq : n = 5978505 * (k * ∏ p ∈ s, p) := by
                unfold n
                simp only [List.cons_append,List.nil_append,List.map_cons,List.prod_cons,hy']
                rw [← h1.2.1,← h1.2.2.2 rfl,
                  ← h2.2.1,← h2.2.2.2 rfl,
                  ← h3.2.1,← h3.2.2.2 rfl,
                  ← h4.2.1,← h4.2.2.2 rfl,
                  ← h5.2.1,← h5.2.2.2 rfl,
                  ← h6.2.1,← h6.2.2.2 rfl]
                ring
              rw [eq] at hn hw hd
              exact finish s hp (hs.trans hc) k hk hsk hn hw hd
