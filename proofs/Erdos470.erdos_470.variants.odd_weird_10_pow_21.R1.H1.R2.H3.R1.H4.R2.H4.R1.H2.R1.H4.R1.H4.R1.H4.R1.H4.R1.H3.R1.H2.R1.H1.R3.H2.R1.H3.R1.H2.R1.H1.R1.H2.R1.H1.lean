import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/- The 17²,19,43 branch of @AndrewRegnier's reduction.

Write n = B*p*q*r*s*m with four distinct tail primes. Deficiency of
proper divisors bounds m by AM–GM. To close gaps in a subset-sum
interval we sieve by the prefix divisor sum, then use the congruences
from one repeated prime power or from the two smallest primes of a simple tail.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def Reaches (D : Finset ℕ) (t : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = t

private lemma Reaches.mono {D E : Finset ℕ} {t : ℕ} (h : Reaches D t) (sub : D ⊆ E) :
    Reaches E t := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨S,hS.trans sub,e⟩

private lemma Reaches.add {D : Finset ℕ} {t : ℕ} (h : Reaches D t) {d : ℕ} (fresh : d ∉ D) :
    Reaches (insert d D) (d+t) := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨insert d S,insert_subset_insert d hS,by rw [sum_insert (fun hd => fresh (hS hd)),e]⟩

-- Bit t records whether a subset has sum t.
private def mask : List ℕ → ℕ
  | [] => 1
  | d::ds => let n := mask ds; n ||| (n <<< d)

private lemma mask_sound (ds : List ℕ) (nd : ds.Nodup) (t : ℕ)
    (bit : (mask ds).testBit t = true) : Reaches ds.toFinset t := by
  induction ds generalizing t with
  | nil =>
    change ((2:ℕ)^0).testBit t = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨∅,empty_subset _,by simpa using bit⟩
  | cons d ds ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    simp only [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with h | ⟨le,h⟩
    · exact (ih nd t h).mono (subset_insert _ _)
    · simpa only [Nat.add_sub_of_le le] using (ih nd (t-d) h).add
        (d := d) (by simpa using fresh)

private def chain (lo : ℕ) : ℕ → List ℕ → ℕ
  | hi, [] => hi
  | hi, d::ds => if d+lo ≤ hi+1 then chain lo (hi+d) ds else 0

private def Covers (D : Finset ℕ) (lo hi : ℕ) :=
  ∀ t : ℕ, lo ≤ t → t ≤ hi → Reaches D t

private lemma grow (lo hi : ℕ) (xs ds : List ℕ) (nd : (ds ++ xs).Nodup)
    (h : Covers xs.toFinset lo hi) (pos : 0 < lo) :
    Covers (ds ++ xs).toFinset lo (chain lo hi ds) := by
  induction ds generalizing xs hi with
  | nil => simpa [chain] using h
  | cons d ds ih =>
    change (d :: (ds ++ xs)).Nodup at nd
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_append,not_or] at fresh
    rw [chain]
    split
    · rename_i hb
      have nd' : (ds ++ d :: xs).Nodup := by
        obtain ⟨nd₁,nd₂,disj⟩ := List.nodup_append.mp nd
        refine List.nodup_append.mpr ⟨nd₁,List.nodup_cons.mpr ⟨fresh.2,nd₂⟩,?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact fun e => fresh.1 (e ▸ ha)
        · exact disj a ha b hb
      have sub : (ds ++ d :: xs).toFinset ⊆ (d :: ds ++ xs).toFinset := by
        intro a hmem
        simp at hmem ⊢
        tauto
      have step : Covers (d :: xs).toFinset lo (hi+d) := by
        rw [List.toFinset_cons]
        intro t hl hu
        by_cases ht : t ≤ hi
        · exact (h t hl ht).mono (subset_insert _ _)
        · have eq : d + (t-d) = t := by omega
          simpa only [eq] using (h (t-d) (by omega) (by omega)).add
            (d := d) (by simpa using fresh.2)
      exact fun t l u => (ih _ _ nd' step _ l u).mono sub
    · intro t ht hu
      omega

private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 16*p + 16 ≤ H) (cov : Covers b.divisors 16 H) :
    Covers (b*p).divisors 16 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-16)/p
  have jlo : 16 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 16).trans high)
  let i := 16 + (t-16)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-16) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-16) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  obtain ⟨V,hV,eV⟩ := cov j jlo jhi
  have disj : Disjoint U (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,_,rfl⟩ := mem_image.mp h₂
    exact np (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp (hU h₁)).1)
  refine ⟨U ∪ V.image (p * ·),union_subset (hU.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      eU,← mul_sum,eV,eq]

-- Separate multiples of p from the divisors prime to p. The latter divide
-- n / p^e, which sharpens the excess estimate whenever an exponent repeats.
private lemma excess_bound {n p e : ℕ} (hn : 0 < n) (hp : p.Prime)
    (pe : 0 < e) (dvd : p^e ∣ n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    σ 1 n < 2*n + 2*(n / p^e) := by
  have def_lt {d : ℕ} (hd : d ∣ n) (big : 1 < d) : σ 1 (n/d) < 2*(n/d) := by
    have bad := prim (n/d) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn big⟩)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at bad
    omega
  have pd : p ∣ n := dvd_trans (dvd_pow_self p pe.ne') dvd
  have hl := Nat.mul_lt_mul_of_pos_left (def_lt pd hp.one_lt) hp.pos
  rw [show p*(2*(n/p)) = 2*n by rw [mul_left_comm,Nat.mul_div_cancel' pd]] at hl
  have hr := def_lt dvd (one_lt_pow₀ hp.one_lt pe.ne')
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add hl hr)
  simp only [sigma_one_apply]
  let S := (n/p).divisors.image (p * ·)
  have sub : n.divisors ⊆ S ∪ (n / p^e).divisors := by
    intro d hd
    have div := (Nat.mem_divisors.mp hd).1
    rw [mem_union]
    by_cases hit : p ∣ d
    · obtain ⟨q,rfl⟩ := hit
      exact .inl (mem_image.mpr ⟨q,Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd pd).mpr div,(Nat.div_pos (Nat.le_of_dvd hn pd) hp.pos).ne'⟩,rfl⟩)
    · have co := (hp.coprime_iff_not_dvd.mpr hit).symm.pow_right e
      have div' : d ∣ (n / p^e) * p^e := by rwa [Nat.div_mul_cancel dvd]
      exact .inr (Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_right div',
        (Nat.div_pos (Nat.le_of_dvd hn dvd) (pow_pos hp.pos _)).ne'⟩)
  have total : ∑ i ∈ S, i = p * ∑ i ∈ (n/p).divisors, i := by
    unfold S
    rw [sum_image (by exact fun _ _ _ _ eq => Nat.mul_left_cancel hp.pos eq),mul_sum]
  rw [← total]
  refine (sum_le_sum_of_subset sub).trans ?_
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
private lemma quad (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    have v : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    exact_mod_cast v
  calc
    256*(a*b*c*d) = 16*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 16*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair (a+b) (c+d)) _
    _ = (a+b+c+d)^4 := by ring

private def trial : ℕ := 13082761331670030

private lemma hits {p : ℕ} (hp : p.Prime) {xs : List ℕ} (d : p ∣ xs.prod) :
    ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil => exact False.elim (hp.not_dvd_one d)
  | cons a xs ih =>
    rw [List.prod_cons,hp.dvd_mul] at d
    rcases d with h|h
    · exact ⟨a,.head _,h⟩
    obtain ⟨x,hx,dx⟩ := ih h
    exact ⟨x,.tail _ hx,dx⟩

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 45 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43],
        0 < (y : ℕ) ∧ y < 45 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

private lemma parameter {P W C M v A w e K : ℕ}
    (eq : A*P+e = M*W) (lt : C*P < 10^21)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K+v)) : ∃ i < K, P = M*i+v ∧ W = A*i+w := by
  have d : A*P+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have g : A*v+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨w,cong⟩
  have j : P%M = v%M := Nat.ModEq.cancel_left_of_coprime cm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (d.trans g.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_add_div P M
  rw [j,add_comm] at h
  refine ⟨P/M,?_,h.symm,?_⟩
  · by_contra! l
    have low := (Nat.add_le_add_right (Nat.mul_le_mul_left M l) v).trans h.le
    exact limit.not_gt ((Nat.mul_le_mul_left C low).trans_lt lt)
  · apply Nat.eq_of_mul_eq_mul_left mp
    rw [← eq]
    calc
      A*P+e = A*(M*(P/M)+v)+e := by rw [h]
      _ = M*(A*(P/M))+(A*v+e) := by ring
      _ = M*(A*(P/M)+w) := by rw [cong]; ring

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 45 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩


-- The multiplier p need not be coprime to b. The remainder i is below
-- 2p, so only p itself can collide with a scaled divisor. If it was
-- used, move it into the quotient before choosing the scaled subset.
private lemma rescale {b p H : ℕ} (bp : 0 < b) (lp : 16 ≤ p)
    (room : 16*p + 16 ≤ H) (cov : Covers b.divisors 16 H) :
    Covers (b*p).divisors 16 (H*p) := by
  intro t low high
  have pos : 0 < p := by omega
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-16)/p
  have jlo : 16 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 16).trans high)
  let i := 16 + (t-16)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-16) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-16) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  have lt : i < 2*p := by
    have := Nat.mod_lt (t-16) pos
    unfold i
    omega
  obtain ⟨T,hT,small,miss,k,kl,ku,eqk⟩ : ∃ T ⊆ b.divisors, (∑ d ∈ T, d) < 2*p ∧ p ∉ T ∧
      ∃ k, 16 ≤ k ∧ k ≤ H ∧ (∑ d ∈ T, d) + p*k = t := by
    by_cases used : p ∈ U
    · have e := sum_erase_add _ (fun d : ℕ => d) used
      have bound : j+1 ≤ H := by
        apply Nat.le_of_mul_le_mul_left _ pos
        rw [Nat.mul_succ,mul_comm p H]
        omega
      exact ⟨U.erase p,(erase_subset p U).trans hU,by omega,notMem_erase _ _,
        j+1,by omega,bound,by rw [Nat.mul_succ]; omega⟩
    · exact ⟨U,hU,by omega,used,j,jlo,jhi,by rw [eU]; exact eq⟩
  obtain ⟨V,hV,eV⟩ := cov k kl ku
  have disj : Disjoint T (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h₂
    have h := (single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h₁).trans_lt small
    rw [mul_comm 2] at h
    have rpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hV hr)).1 bp
    have := Nat.lt_of_mul_lt_mul_left h
    rw [show r = 1 by omega,mul_one] at h₁
    exact miss h₁
  refine ⟨T ∪ V.image (p * ·),union_subset (hT.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      ← mul_sum,eV,eqk]

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => geom p n + p^(n+1)

private lemma geom_eq (p n : ℕ) : geom p n = ∑ i ∈ range (n+1), p^i := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom,ih,← sum_range_succ]

private def B : ℕ := 81*7*289*19*43

private def seed : List ℕ := [1,3,7,9,17,19,21,27,43,51,57,63]
private def more : List ℕ :=
  [81,119,129,133,153,171,189,289,301,323,
   357,387,399,459,513,567,731,817,867,903,
   969,1071,1161,1197,1377,1539,2023,2193,2261,2451,
   2601,2709,2907,3213,3483,3591,5117,5491,5719,6069,
   6579,6783,7353,7803,8127,8721,9639,10773,12427,13889,
   15351,16473,17157,18207,19737,20349,22059,23409,24381,26163,
   37281,38437,41667,46053,49419,51471,54621,59211,61047,66177,
   86989,97223,111843,115311,125001,138159,148257,154413,163863,183141,
   236113,260967,291669,335529,345933,375003,414477,444771,463239,708339,
   782901,875007,1006587,1037799,1125009,1652791,2125017,2348703,2625021,3113397,
   4958373,6375051,7046109,7875063,14875119,19125153,44625357]

private lemma base_interval (t : ℕ) (ht : t ≤ 100000000) (low : 16 ≤ t ∨ (t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 100000000 ≤ chain 16 302 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^5 ||| 2^6 ||| 2^14 ||| 2^15) &&& (2^303-1)) = 2^303-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 302) (hl : 16 ≤ u ∨ (u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 14 ∧ u ≠ 15)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 303 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with ((((yes|e)|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 302
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 16 302 := fun u l r => hseed u r (.inl l)
  exact (grow 16 302 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

private def factor (b c d : ℕ) := 7^b*19^c*43^d

private def total (b c d : ℕ) :=
  121*geom 7 (1+b)*geom 17 (2)*geom 19 (1+c)*geom 43 (1+d)

private lemma prefix_sigma (b c d : ℕ) : σ 1 (B*factor b c d) = total b c d := by
  have h₁ := (show Nat.Coprime 81 7 by decide).pow_right (1+b)
  have h₂ := ((show Nat.Coprime 81 17 by decide).mul_left
    ((show Nat.Coprime 7 17 by decide).pow_left (1+b))).pow_right (2)
  have h₃ := (((show Nat.Coprime 81 19 by decide).mul_left
    ((show Nat.Coprime 7 19 by decide).pow_left (1+b))).mul_left
    ((show Nat.Coprime 17 19 by decide).pow_left (2))).pow_right (1+c)
  have h₄ := ((((show Nat.Coprime 81 43 by decide).mul_left
    ((show Nat.Coprime 7 43 by decide).pow_left (1+b))).mul_left
    ((show Nat.Coprime 17 43 by decide).pow_left (2))).mul_left
    ((show Nat.Coprime 19 43 by decide).pow_left (1+c))).pow_right (1+d)
  rw [show B*factor b c d = 81*7^(1+b)*17^(2)*19^(1+c)*43^(1+d) by unfold B factor; ring,
    isMultiplicative_sigma.map_mul_of_coprime h₄,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 43),show 81 = 3^4 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  unfold total
  simp only [geom_eq]
  rw [show (∑ i ∈ range (4+1), 3^i : ℕ) = 121 by decide]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 45 ≤ p) : ¬p ∣ B := by
  rw [show B = 3^4*7*17^2*19*43 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 17) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide) h; omega
  · have := Nat.le_of_dvd (by decide) h; omega

private lemma amgm {p q r s a : ℕ}
    (h : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s) :
    (4*a)^4 < p*q*r*s := by
  let t := p*q*r*s
  let u := p*q*r+p*q*s+p*r*s+q*r*s
  have ag : 256*t^3 ≤ u^4 := by
    unfold u t
    convert quad (p*q*r) (p*q*s) (p*r*s) (q*r*s) using 1
    ring
  have lt : (4*a)^4*t^3 < t*t^3 := by
    calc
      (4*a)^4*t^3 = a^4*(256*t^3) := by ring
      _ ≤ a^4*u^4 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^4 := by rw [mul_pow]
      _ < t^4 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^3 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma low {C a p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 45 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1))
    (hm : 1 < m) (eq : n = C*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have d := proper prim (show C*p*q*r*s ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  suffices 2*C*(a*(p*q*r+p*q*s+p*r*s+q*r*s)) < 2*C*(p*q*r*s) from
    Nat.lt_of_mul_lt_mul_left this
  have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    clear * - p q r s
    ring_nf
    omega
  have h := Nat.mul_le_mul weight ex
  have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
  linarith only [h,v]

private lemma mass {C a L p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 45 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have lower := low pp pq pr ps hp hpq hqr hrs bp cp weight (by omega) eq prim
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 45 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 16 H) (hl : 100000000 ≤ H)
    (lp : p ≤ 150000) (lqq : q ≤ 10000000) (size : r ≤ 500000000) (small : s ≤ 900000000) : Covers (C*p*q*r*s).divisors 16 (H*p*q*r*s) := by
  have poq := pq.pos
  have por := pr.pos
  have np := cp pp (by omega)
  have nq := extend pq pp hpq (cp pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (cp pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (cp ps (by omega))))
  have b := dilate bp pp np (by omega) a
  have h₀ := Nat.mul_le_mul hl hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.mul_le_mul h₀ (hp.trans hpq.le)
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.mul_le_mul lq ((hp.trans hpq.le).trans hqr.le)
  exact dilate (by positivity) ps ns (by omega) d

private lemma bound_by_power {n t m p q r s k e H : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ H*k^e) : t ≤ H*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ H*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = H*p*q*r*s*k^e := by ring

private lemma product_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    σ 1 (p*q*r*s) = (p+1)*(q+1)*(r+1)*(s+1) := by
  have c₁ := (Nat.coprime_primes pp pq).mpr hpq.ne
  have c₂ := ((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).mul_left
    ((Nat.coprime_primes pq pr).mpr hqr.ne)
  have c₃ := (((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).mul_left
    ((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne)).mul_left
    ((Nat.coprime_primes pr ps).mpr hrs.ne)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_prime pq]

private lemma product_pow_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (i j k l : ℕ) :
    σ 1 (p^i*q^j*r^k*s^l) = σ 1 (p^i) * σ 1 (q^j) * σ 1 (r^k) * σ 1 (s^l) := by
  have c₁ := ((Nat.coprime_primes pp pq).mpr hpq.ne).pow_left i |>.pow_right j
  have c₂ := (((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).pow_left i |>.pow_right k).mul_left
    (((Nat.coprime_primes pq pr).mpr hqr.ne).pow_left j |>.pow_right k)
  have c₃ := ((((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).pow_left i |>.pow_right l).mul_left
    (((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne).pow_left j |>.pow_right l)).mul_left
    (((Nat.coprime_primes pr ps).mpr hrs.ne).pow_left k |>.pow_right l)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,
    isMultiplicative_sigma.map_mul_of_coprime c₂,isMultiplicative_sigma.map_mul_of_coprime c₁]

private lemma parts (a b c d : ℕ) :
    a ∣ a*b*c*d ∧ b ∣ a*b*c*d ∧ c ∣ a*b*c*d ∧ d ∣ a*b*c*d :=
  ⟨⟨b*c*d,by ring⟩,⟨a*c*d,by ring⟩,⟨a*b*d,by ring⟩,dvd_mul_left _ _⟩

private def Exceptional (C S t : ℕ) : Prop :=
    (t = 2 ∧ C = 133876071 ∧ S = 261514880) ∨
    (t = 6 ∧ C = 133876071 ∧ S = 261514880) ∨
    (t = 14 ∧ C = 133876071 ∧ S = 261514880) ∨
    (t = 6 ∧ C = 5756671053 ∧ S = 11251083360) ∨
    (t = 2 ∧ C = 247536855279 ∧ S = 483802528000) ∨
    (t = 6 ∧ C = 247536855279 ∧ S = 483802528000) ∨
    (t = 14 ∧ C = 247536855279 ∧ S = 483802528000) ∨
    (t = 6 ∧ C = 2543645349 ∧ S = 4981858464) ∨
    (t = 2 ∧ C = 48329261631 ∧ S = 94668386560) ∨
    (t = 6 ∧ C = 48329261631 ∧ S = 94668386560) ∨
    (t = 14 ∧ C = 48329261631 ∧ S = 94668386560) ∨
    (t = 2 ∧ C = 918255970989 ∧ S = 1798712420384) ∨
    (t = 6 ∧ C = 918255970989 ∧ S = 1798712420384) ∨
    (t = 14 ∧ C = 918255970989 ∧ S = 1798712420384) ∨
    (t = 2 ∧ C = 6559927479 ∧ S = 13075744000) ∨
    (t = 6 ∧ C = 6559927479 ∧ S = 13075744000) ∨
    (t = 14 ∧ C = 6559927479 ∧ S = 13075744000) ∨
    (t = 6 ∧ C = 282076881597 ∧ S = 562554168000) ∨
    (t = 6 ∧ C = 124638622101 ∧ S = 249092923200) ∨
    (t = 2 ∧ C = 45919492353 ∧ S = 91562897360) ∨
    (t = 6 ∧ C = 45919492353 ∧ S = 91562897360) ∨
    (t = 14 ∧ C = 45919492353 ∧ S = 91562897360) ∨
    (t = 6 ∧ C = 872470354707 ∧ S = 1744273194708)

set_option synthInstance.maxSize 600 in
private instance (C S t : ℕ) : Decidable (Exceptional C S t) := by
  unfold Exceptional; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma exceptions {b c d t : ℕ} (m : factor b c d ≤ 10325)
    (g : Nat.gcd (2*(B*factor b c d)) (total b c d) ∣ t) (gap : t ∈ [2,5,6,14,15]) :
    Exceptional (B*factor b c d) (total b c d) t := by
  have cert : ∀ y ∈ List.range 5, ∀ z ∈ List.range 4, ∀ w ∈ List.range 4,
      factor y z w ≤ 10325 → ∀ v ∈ [2,5,6,14,15], Nat.gcd (2*(B*factor y z w)) (total y z w) ∣ v →
      Exceptional (B*factor y z w) (total y z w) v := by decide +kernel
  obtain ⟨_,b₁,c₁,d₁⟩ := parts 1 (7^b) (19^c) (43^d)
  have pos : 0 < factor b c d := by unfold factor; positivity
  simp only [one_mul] at b₁ c₁ d₁
  have mb : b < 5 := by
    by_contra! e
    exact (show ¬7^5 ≤ (10325 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos b₁).trans m))
  have mc : c < 4 := by
    by_contra! e
    exact (show ¬19^4 ≤ (10325 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos c₁).trans m))
  have md : d < 4 := by
    by_contra! e
    exact (show ¬43^4 ≤ (10325 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos d₁).trans m))
  exact cert b (List.mem_range.mpr mb)
    c (List.mem_range.mpr mc) d (List.mem_range.mpr md) m t gap g

private def qs : List ℕ :=
  [47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,
   157,163,167,173,179,181,191,193,197,199,211,
   223,227,229,233,239,241,251,257,263,269,271,
   277,281,283,293,307,311,313,317,331,337,347,
   349,353,359,367,373,379,383,389,397,401,409,
   419,421,431,433,439,443,449,457,461,463,467,
   479,487,491,499,503,509,521,523,541,547,557,
   563,569,571,577,587,593,599,601,607,613,617,
   619,631,641,643,647,653,659,661,673,677,683,
   691,701,709,719,727,733,739,743,751,757,761,
   769,773,787,797,809,811,821,823,827,829,839,
   853,857,859,863,877,881,883,887,907,911,919,
   929,937,941,947,953,967,971,977,983,991,997,
   1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,
   1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,
   1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,
   1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,
   1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,
   1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,
   1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,
   1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,
   1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,
   1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,
   1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,
   1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,
   1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,
   2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,
   2141,2143,2153,2161,2179]

private def allQ : ℕ := 1053762081126755068759877974002975260936557286291890640202427248881684205384545218923172218630045478675501602919754646814035750409198555066489310183258752817799384056559960666780960094755651944428761386437136204242523727099055907619541889396068244980726598498676534155508595571246165457782398380865263583573691712962492316507322305885510922323149064368455652244053709015926582496814464493678176972193888925195868923624404862121829446802419444550940528214396838599542029001225611637475807776499738131478629024225149871949961082235435064450918651994783432927821723237788783208561380470457493332910417170402772951138340772771617755684019778571456250747115976433842515143595557507318576878905771549197444202215039111971631039586330175414325218022074087572185400793187111470315413110348594885076867760229712413056125462968505134057723043414342695104713437873692911580461190321301226794627214547475158034969477837

private lemma second_list {q : ℕ} (hq : q.Prime) (m : 45 ≤ q) (v : q ≤ 2200) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 2201, 45 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 2200 ∧ Nat.gcd y trial = 1 := by decide +kernel
  obtain ⟨a,da⟩ := dx
  have mq : 47 ≤ q := by
    by_contra! bad
    interval_cases q <;> revert hq <;> decide
  have ma : a < 47 := by
    have := Nat.mul_le_mul_right a mq
    have := (h x hx).1
    omega
  have sa : a = 1 := by
    have cd : Nat.gcd a trial = 1 := Nat.Coprime.of_dvd_left ⟨q,da.trans (Nat.mul_comm _ _)⟩ (h x hx).2
    have c : ∀ u ∈ List.range 47, Nat.gcd u trial = 1 → u = 1 := by decide +kernel
    exact c a (List.mem_range.mpr ma) cd
  simpa only [da,sa,mul_one] using hx

-- For a fixed excess and prefix, P = M*i+v is the product of the tail
-- primes, and W = A*i+w is the product of their successors divided by the appropriate power of two.
-- Combine p ∣ P and p+1 ∣ 2W modulo p(p+1) before testing q.
private def safe (M v A w K p i : ℕ) : Prop :=
  let P := M*i+v
  let W := A*i+w
  i < K → ¬3 ∣ P → p*p ≤ Nat.gcd P allQ →
    ∀ q ∈ qs, p < q → q ∣ P → ¬ (p+1)*(q+1) ∣ 4*W

private instance (M v A w K p i : ℕ) : Decidable (safe M v A w K p i) := by
  unfold safe; infer_instance

private def valid (M v A w K J p r : ℕ) : Prop :=
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := (p+1)*v + 2*p*w
  let D := L / L.gcd a
  L.gcd a ∣ b → K ≤ J*D ∧ r < D ∧ L ∣ a*r+b ∧
    ∀ j ∈ List.range J, safe M v A w K p (r+D*j)

private instance (M v A w K J p r : ℕ) : Decidable (valid M v A w K J p r) := by
  unfold valid; infer_instance

private def checked (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) :=
  (∀ i ∈ List.range 901, 45 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst) ∧
  ∀ r ∈ rows, valid M v A w K J r.1 r.2

private instance (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) : Decidable (checked M v A w K J rows) := by
  unfold checked; infer_instance

private lemma linear {a b L r i K J : ℕ} (hl : 0 < L) (h : L ∣ a*i+b)
    (hi : i < K) (d : K ≤ J*(L / L.gcd a)) (hr : r < L / L.gcd a)
    (s : L ∣ a*r+b) : ∃ j ∈ List.range J, i = r + L / L.gcd a * j := by
  let D := L / L.gcd a
  have c : a*i+b ≡ a*r+b [MOD L] := (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr s).symm
  have v : i % D = r % D := Nat.ModEq.cancel_left_div_gcd hl
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) c)
  rw [Nat.mod_eq_of_lt hr] at v
  refine ⟨i/D,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by unfold D; omega)).mpr ?_),?_⟩
  · unfold D; omega
  · simpa only [v] using (Nat.mod_add_div i D).symm

private lemma no_pair {p q i M v A w K J : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 45 ≤ p)
    (mp : p ≤ 900) (hpq : p < q) (mq : q ≤ 2200)
    {rows : List (ℕ × ℕ)} (hc : checked M v A w K J rows) (hi : i < K)
    (avoid : ¬3 ∣ M*i+v) (dp : p ∣ M*i+v) (dq : q ∣ M*i+v)
    (sp : p+1 ∣ 2*(A*i+w))
    (sq : (p+1)*(q+1) ∣ 4*(A*i+w)) : False := by
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := ((p+1)*v + 2*p*w)
  have hl : 0 < L := Nat.mul_pos pp.pos (Nat.succ_pos _)
  have s : L ∣ a*i+b := by
    rw [show a*i+b = (M*i+v)*(p+1) + p*(2*(A*i+w)) by
      unfold a b; ring]
    exact dvd_add (Nat.mul_dvd_mul dp (dvd_refl _)) (Nat.mul_dvd_mul (dvd_refl _) sp)
  have t : L.gcd a ∣ b := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right L a) i)).mpr ((Nat.gcd_dvd_left _ _).trans s)
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (hc.1 p (List.mem_range.mpr (by omega)) hp (no_small pp hp))
  have hx := hc.2 r hr
  rw [e] at hx
  obtain ⟨d,u,h,hv⟩ := hx t
  obtain ⟨j,hj,hw⟩ := linear hl s hi d u h
  have ok : safe M v A w K p i := by rw [hw]; exact hv j hj
  obtain ⟨iq,aq⟩ := second_list pq (hp.trans hpq.le) mq
  have ap := (second_list pp hp (hpq.le.trans mq)).2
  have cp := (pq.coprime_iff_not_dvd.mpr (fun d => hpq.not_ge (Nat.le_of_dvd pp.pos d))).symm
  have g := Nat.dvd_gcd (cp.mul_dvd_of_dvd_of_dvd dp dq) (cp.mul_dvd_of_dvd_of_dvd ap aq)
  have pos : 0 < allQ := by decide
  exact ok hi avoid ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos) g))
    q iq hpq dq sq

private def rows1_2 : List (ℕ × ℕ) :=
  [(47,0),(53,0),(59,0),(61,229),(67,0),(71,0),(73,1341),(79,106),
   (83,0),(89,0),(97,0),(101,0),(103,330),(107,0),(109,3501),(113,0),
   (127,2138),(131,0),(137,0),(139,0),(149,0),(151,0),(157,4256),(163,3340),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,14887),(197,0),(199,2506),
   (211,21922),(223,0),(227,0),(229,16666),(233,0),(239,0),(241,10695),(251,0),
   (257,0),(263,0),(269,0),(271,0),(277,7199),(281,0),(283,3734),(293,0),
   (307,0),(311,0),(313,40711),(317,0),(331,8984),(337,7948),(347,0),(349,0),
   (353,0),(359,0),(367,3234),(373,0),(379,0),(383,0),(389,0),(397,6141),
   (401,0),(409,39051),(419,0),(421,49950),(431,0),(433,0),(439,87266),(443,0),
   (449,0),(457,72429),(461,0),(463,63258),(467,0),(479,0),(487,64118),(491,0),
   (499,23056),(503,0),(509,0),(521,0),(523,109364),(541,21419),(547,106410),(557,0),
   (563,0),(569,0),(571,18868),(577,0),(587,0),(593,0),(599,0),(601,0),
   (607,0),(613,59272),(617,0),(619,58416),(631,148826),(641,0),(643,0),(647,0),
   (653,0),(659,0),(661,62363),(673,67092),(677,0),(683,0),(691,45790),(701,0),
   (709,158301),(719,0),(727,0),(733,176945),(739,226486),(743,0),(751,232650),(757,144796),
   (761,0),(769,0),(773,0),(787,85138),(797,0),(809,0),(811,0),(821,0),
   (823,281506),(827,0),(829,281556),(839,0),(853,0),(857,0),(859,0),(863,0),
   (877,193703),(881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve1_2 : checked 2092119040 1176597929 133876071 75291274 3570 2 rows1_2 := by decide +kernel

private def rows1_6 : List (ℕ × ℕ) :=
  [(47,119),(53,0),(59,199),(61,688),(67,0),(71,0),(73,1323),(79,319),
   (83,0),(89,0),(97,0),(101,0),(103,991),(107,0),(109,4509),(113,0),
   (127,6415),(131,1363),(137,756),(139,0),(149,3519),(151,0),(157,366),(163,10021),
   (167,0),(173,1623),(179,0),(181,0),(191,1487),(193,7220),(197,0),(199,7519),
   (211,21035),(223,0),(227,0),(229,23664),(233,0),(239,5799),(241,2925),(251,0),
   (257,0),(263,3035),(269,0),(271,0),(277,21598),(281,7004),(283,11203),(293,0),
   (307,0),(311,367),(313,23852),(317,3704),(331,26953),(337,23845),(347,14151),(349,0),
   (353,10225),(359,0),(367,9703),(373,0),(379,0),(383,2575),(389,5814),(397,18424),
   (401,24912),(409,33309),(419,0),(421,61020),(431,0),(433,0),(439,68639),(443,5985),
   (449,0),(457,7982),(461,0),(463,82359),(467,0),(479,3599),(487,73527),(491,4937),
   (499,69169),(503,0),(509,0),(521,0),(523,54041),(541,64258),(547,19475),(557,0),
   (563,38917),(569,0),(571,56605),(577,0),(587,0),(593,0),(599,37719),(601,0),
   (607,0),(613,177817),(617,27729),(619,175249),(631,47687),(641,30927),(643,0),(647,0),
   (653,3446),(659,49499),(661,187090),(673,201277),(677,51459),(683,0),(691,137371),(701,0),
   (709,223209),(719,0),(727,0),(733,261825),(739,132599),(743,13243),(751,133199),(757,147486),
   (761,46325),(769,0),(773,0),(787,255415),(797,0),(809,0),(811,0),(821,89482),
   (823,166367),(827,0),(829,156599),(839,0),(853,0),(857,53173),(859,0),(863,0),
   (877,196107),(881,0),(883,0),(887,42171)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve1_6 : checked 2092119040 1437674747 133876071 91997751 3570 10 rows1_6 := by decide +kernel

private def rows1_14 : List (ℕ × ℕ) :=
  [(47,0),(53,0),(59,0),(61,1606),(67,0),(71,0),(73,1287),(79,745),
   (83,0),(89,0),(97,298),(101,0),(103,2313),(107,0),(109,530),(113,0),
   (127,6841),(131,0),(137,0),(139,975),(149,0),(151,0),(157,4989),(163,10017),
   (167,0),(173,0),(179,0),(181,935),(191,0),(193,10607),(197,0),(199,17545),
   (211,19261),(223,1513),(227,0),(229,11325),(233,0),(239,0),(241,16546),(251,0),
   (257,0),(263,0),(269,0),(271,0),(277,11893),(281,0),(283,26141),(293,0),
   (307,0),(311,0),(313,39275),(317,0),(331,7945),(337,55639),(347,0),(349,3520),
   (353,0),(359,0),(367,22641),(373,0),(379,0),(383,0),(389,0),(397,42990),
   (401,0),(409,21825),(419,0),(421,83160),(431,0),(433,11309),(439,31385),(443,0),
   (449,0),(457,88394),(461,0),(463,13145),(467,0),(479,0),(487,92345),(491,0),
   (499,36645),(503,0),(509,0),(521,0),(523,80421),(541,3325),(547,145361),(557,0),
   (563,0),(569,0),(571,132079),(577,0),(587,0),(593,0),(599,0),(601,0),
   (607,0),(613,38525),(617,0),(619,25135),(631,44805),(641,0),(643,29173),(647,0),
   (653,0),(659,0),(661,217753),(673,16045),(677,0),(683,0),(691,81447),(701,0),
   (709,101330),(719,0),(727,14065),(733,162574),(739,218255),(743,0),(751,216673),(757,152866),
   (761,0),(769,20000),(773,0),(787,285891),(797,0),(809,0),(811,46669),(821,0),
   (823,275165),(827,0),(829,250720),(839,0),(853,37811),(857,0),(859,0),(863,0),
   (877,200915),(881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve1_14 : checked 2092119040 1959828383 133876071 125410705 3570 6 rows1_14 := by decide +kernel

private def rows43_6 : List (ℕ × ℕ) :=
  [(47,0),(53,0),(59,0),(61,313),(67,0),(71,0),(73,751),(79,2932),
   (83,0),(89,0),(97,0),(101,0),(103,4308),(107,0),(109,4562),(113,0),
   (127,2244),(131,0),(137,0),(139,0),(149,0),(151,0),(157,1980),(163,410),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,5768),(197,0),(199,2472),
   (211,18314),(223,0),(227,0),(229,14147),(233,0),(239,0),(241,21689),(251,0),
   (257,0),(263,0),(269,0),(271,0),(277,4639),(281,0),(283,24030),(293,0),
   (307,0),(311,0),(313,38841),(317,0),(331,9830),(337,31517),(347,0),(349,0),
   (353,0),(359,0),(367,25164),(373,0),(379,0),(383,0),(389,0),(397,29871),
   (401,0),(409,63222),(419,0),(421,50847),(431,0),(433,0),(439,70012),(443,0),
   (449,0),(457,66924),(461,0),(463,49868),(467,0),(479,0),(487,31852),(491,0),
   (499,69422),(503,0),(509,0),(521,0),(523,113372),(541,142651),(547,63726),(557,0),
   (563,0),(569,0),(571,49288),(577,0),(587,0),(593,0),(599,0),(601,0),
   (607,0),(613,116179),(617,0),(619,29732),(631,0),(641,0),(643,0),(647,0),
   (653,0),(659,0),(661,57748),(673,32992),(677,0),(683,0),(691,199964),(701,0),
   (709,210192),(719,0),(727,0),(733,180432),(739,104092),(743,0),(751,147892),(757,211453),
   (761,0),(769,0),(773,0),(787,249534),(797,0),(809,0),(811,0),(821,0),
   (823,100056),(827,0),(829,199817),(839,0),(853,0),(857,0),(859,0),(863,0),
   (877,207895),(881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve43_6 : checked 30002888960 24979631729 1918890351 1597618628 5 1 rows43_6 := by decide +kernel

private def rows19_6 : List (ℕ × ℕ) :=
  [(47,0),(53,0),(59,0),(61,539),(67,0),(71,0),(73,1712),(79,2552),
   (83,0),(89,0),(97,0),(101,0),(103,3688),(107,0),(109,4032),(113,0),
   (127,0),(131,0),(137,0),(139,0),(149,0),(151,0),(157,7538),(163,2038),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,9804),(197,0),(199,8812),
   (211,9480),(223,0),(227,0),(229,6242),(233,0),(239,0),(241,19674),(251,0),
   (257,0),(263,0),(269,0),(271,0),(277,9944),(281,0),(283,4206),(293,0),
   (307,0),(311,0),(313,16021),(317,0),(331,40664),(337,7042),(347,0),(349,0),
   (353,0),(359,0),(367,22664),(373,0),(379,0),(383,0),(389,0),(397,12561),
   (401,0),(409,33772),(419,0),(421,80133),(431,0),(433,0),(439,38352),(443,0),
   (449,0),(457,53238),(461,0),(463,14304),(467,0),(479,0),(487,39808),(491,0),
   (499,1762),(503,0),(509,0),(521,0),(523,64446),(541,76663),(547,123020),(557,0),
   (563,0),(569,0),(571,105166),(577,0),(587,0),(593,0),(599,0),(601,0),
   (607,0),(613,136007),(617,0),(619,33182),(631,139468),(641,0),(643,0),(647,0),
   (653,0),(659,0),(661,19866),(673,140869),(677,0),(683,0),(691,44140),(701,0),
   (709,227572),(719,0),(727,0),(733,108637),(739,22062),(743,0),(751,95424),(757,271717),
   (761,0),(769,0),(773,0),(787,18308),(797,0),(809,0),(811,0),(821,0),
   (823,192908),(827,0),(829,141592),(839,0),(853,0),(857,0),(859,0),(863,0),
   (877,324083),(881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve19_6 : checked 13284955904 5162819705 847881783 329505104 30 1 rows19_6 := by decide +kernel

private def rows49_2 : List (ℕ × ℕ) :=
  [(47,0),(53,0),(59,0),(61,1039),(67,0),(71,0),(73,1670),(79,541),
   (83,0),(89,0),(97,0),(101,0),(103,1193),(107,0),(109,2176),(113,0),
   (127,2757),(131,0),(137,0),(139,0),(149,0),(151,0),(157,10379),(163,7371),
   (167,0),(173,0),(179,0),(181,0),(191,0),(193,4506),(197,0),(199,17561),
   (211,16203),(223,0),(227,0),(229,5746),(233,0),(239,0),(241,2396),(251,0),
   (257,0),(263,0),(269,0),(271,0),(277,38018),(281,0),(283,22997),(293,0),
   (307,0),(311,0),(313,20976),(317,0),(331,36043),(337,29897),(347,0),(349,0),
   (353,0),(359,0),(367,67501),(373,0),(379,0),(383,0),(389,0),(397,58206),
   (401,0),(409,6141),(419,0),(421,35407),(431,0),(433,0),(439,17301),(443,0),
   (449,0),(457,21771),(461,0),(463,5637),(467,0),(479,0),(487,3469),(491,0),
   (499,27861),(503,0),(509,0),(521,0),(523,65313),(541,84803),(547,5059),(557,0),
   (563,0),(569,0),(571,31535),(577,0),(587,0),(593,0),(599,0),(601,0),
   (607,0),(613,32592),(617,0),(619,51011),(631,87957),(641,0),(643,0),(647,0),
   (653,0),(659,0),(661,51195),(673,19837),(677,0),(683,0),(691,200655),(701,0),
   (709,119131),(719,0),(727,0),(733,197822),(739,25091),(743,0),(751,173669),(757,131214),
   (761,0),(769,0),(773,0),(787,291887),(797,0),(809,0),(811,0),(821,0),
   (823,96993),(827,0),(829,105431),(839,0),(853,0),(857,0),(859,0),(863,0),
   (877,290952),(881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve49_2 : checked 104605952000 79268357881 6559927479 4970985581 1 1 rows49_2 := by decide +kernel

private def rows49_6 : List (ℕ × ℕ) :=
  [(47,65),(53,0),(59,375),(61,1228),(67,0),(71,0),(73,2311),(79,1625),
   (83,0),(89,0),(97,0),(101,0),(103,3581),(107,0),(109,535),(113,0),
   (127,145),(131,1833),(137,2589),(139,0),(149,585),(151,0),(157,6333),(163,8749),
   (167,0),(173,3457),(179,0),(181,0),(191,5329),(193,13520),(197,0),(199,12885),
   (211,3879),(223,0),(227,0),(229,17240),(233,0),(239,4985),(241,7190),(251,0),
   (257,0),(263,8961),(269,0),(271,0),(277,37050),(281,3210),(283,28807),(293,0),
   (307,0),(311,12317),(313,13789),(317,3190),(331,53185),(337,32740),(347,10011),(349,0),
   (353,1041),(359,0),(367,67449),(373,0),(379,0),(383,20881),(389,23770),(397,16614),
   (401,10658),(409,18425),(419,0),(421,17392),(431,0),(433,0),(439,51905),(443,25251),
   (449,0),(457,65315),(461,0),(463,16913),(467,0),(479,22305),(487,10409),(491,19081),
   (499,83585),(503,0),(509,0),(521,0),(523,58915),(541,107800),(547,15179),(557,0),
   (563,47343),(569,0),(571,94607),(577,0),(587,0),(593,0),(599,41285),(601,0),
   (607,0),(613,97778),(617,20503),(619,153035),(631,64477),(641,1860),(643,0),(647,0),
   (653,14498),(659,28365),(661,153587),(673,59513),(677,70589),(683,0),(691,123795),(701,0),
   (709,105700),(719,0),(727,0),(733,55446),(739,75275),(743,54269),(751,238633),(757,106741),
   (761,53352),(769,0),(773,0),(787,255507),(797,0),(809,0),(811,0),(821,65732),
   (823,290981),(827,0),(829,316295),(839,0),(853,0),(857,39838),(859,0),(863,0),
   (877,102852),(881,0),(883,0),(887,97697)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve49_6 : checked 104605952000 28593169643 6559927479 1793101785 2 1 rows49_6 := by decide +kernel

private def rows49_14 : List (ℕ × ℕ) :=
  [(47,0),(53,0),(59,0),(61,1605),(67,0),(71,0),(73,891),(79,632),
   (83,0),(89,0),(97,0),(101,0),(103,3000),(107,0),(109,3247),(113,0),
   (127,3048),(131,0),(137,0),(139,172),(149,0),(151,0),(157,10643),(163,11504),
   (167,0),(173,0),(179,0),(181,1700),(191,0),(193,12826),(197,0),(199,3532),
   (211,1596),(223,1528),(227,0),(229,13892),(233,0),(239,0),(241,16777),(251,0),
   (257,0),(263,0),(269,0),(271,0),(277,35113),(281,0),(283,240),(293,0),
   (307,0),(311,0),(313,48555),(317,0),(331,32522),(337,38425),(347,0),(349,5432),
   (353,0),(359,0),(367,67344),(373,0),(379,0),(383,0),(389,0),(397,12432),
   (401,0),(409,42992),(419,0),(421,70192),(431,0),(433,11959),(439,24532),(443,0),
   (449,0),(457,47749),(461,0),(463,39464),(467,0),(479,0),(487,24288),(491,0),
   (499,70282),(503,0),(509,0),(521,0),(523,46118),(541,7182),(547,35418),(557,0),
   (563,0),(569,0),(571,57444),(577,0),(587,0),(593,0),(599,0),(601,0),
   (607,0),(613,39958),(617,0),(619,165192),(631,17516),(641,0),(643,12374),(647,0),
   (653,0),(659,0),(661,139579),(673,138864),(677,0),(683,0),(691,209160),(701,0),
   (709,78837),(719,0),(727,35032),(733,39704),(739,175642),(743,0),(751,86184),(757,57794),
   (761,0),(769,5722),(773,0),(787,182746),(797,0),(809,0),(811,26936),(821,0),
   (823,804),(827,0),(829,49952),(839,0),(853,27582),(857,0),(859,0),(863,0),
   (877,111654),(881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve49_14 : checked 104605952000 31848745167 6559927479 1997261672 2 1 rows49_14 := by decide +kernel

private lemma obstruct {p q r s C S t M v A w e K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 45 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21)
    (a : S*901^4 ≤ 2*C*900^4 ∨ 2200000000 ≤ C) (b : S*(46*2201^3) ≤ 2*C*(45*2200^3) ∨ 2200000000 ≤ C)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K+v)) (cert : K = 0 ∨ checked M v A w K J rows)
    {g : ℕ} (hg : 0 < g) (te : t = g*e) (ca : 2*C = g*A) (sm : 16*S = g*M) : False := by
  have aux (x m : ℕ) (hx : m ≤ x) : m*(x+1) ≤ (m+1)*x := by nlinarith
  have up : p ≤ 900 := by
    by_contra! bad
    rcases a with a|a
    · have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 900 bad.le) (aux q 900 (by omega)))
        (Nat.mul_le_mul (aux r 900 (by omega)) (aux s 900 (by omega)))
      linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) a,eq,ht]
    have h := bad.le
    have l := h.trans hpq.le
    have e := l.trans hqr.le
    have low := Nat.mul_le_mul a (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h l) e) (e.trans hrs.le))
    exact (show ¬(2200000000 : ℕ)*(900*900*900*900) < 10^21 by decide) (low.trans_lt lt)
  have uq : q ≤ 2200 := by
    by_contra! bad
    rcases b with b|b
    · have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 45 hp) (aux q 2200 bad.le))
        (Nat.mul_le_mul (aux r 2200 (by omega)) (aux s 2200 (by omega)))
      linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) b,eq,ht]
    · have h : 2201 ≤ q := bad
      have lr := h.trans hqr.le
      have ls := lr.trans hrs.le
      have low := Nat.mul_le_mul b (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp h) lr) ls)
      exact (show ¬(2200000000 : ℕ)*(45*2201*2201*2201) < 10^21 by decide) (low.trans_lt lt)
  obtain ⟨x,hx⟩ := plus_two pp (by omega)
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨z,hz⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  rw [hx,hy,hz,hu,ca,te] at eq
  have norm : A*(p*q*r*s)+e = M*(x*y*z*u) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [eq,congrArg (· * (x*y*z*u)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  have avoid : ¬3 ∣ p*q*r*s := by
    have c (x : ℕ) (px : x.Prime) (hx : 45 ≤ x) : ¬3 ∣ x := by
      intro d
      rcases (Nat.dvd_prime px).mp d with h|h <;> omega
    simp only [(by decide : Nat.Prime 3).dvd_mul]
    exact fun bad => by
      rcases bad with ((b|b)|b)|b
      · exact c p pp hp b
      · exact c q pq (by omega) b
      · exact c r pr (by omega) b
      · exact c s ps (by omega) b
  rw [hP] at avoid
  apply no_pair pp pq hp up hpq uq (cert.resolve_left (by omega)) hi avoid
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*z*u,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨z*u,by ring⟩

set_option maxHeartbeats 1000000 in
private lemma plain {p q r s C S t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : Exceptional C S t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21) : False := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 2092119040) (A := 133876071) (v := 1176597929) (w := 75291274) (K := 3570) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve1_2)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 2092119040) (A := 133876071) (v := 1437674747) (w := 91997751) (K := 3570) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve1_6)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 2092119040) (A := 133876071) (v := 1959828383) (w := 125410705) (K := 3570) (e := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve1_14)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 30002888960) (A := 1918890351) (v := 24979631729) (w := 1597618628) (K := 5) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve43_6)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 3870420224000) (A := 247536855279) (v := 480663005681) (w := 30741315410) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 3870420224000) (A := 247536855279) (v := 1441989017043) (w := 92223946230) (K := 0) (e := 3) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 3870420224000) (A := 247536855279) (v := 3364641039767) (w := 215189207870) (K := 0) (e := 7) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 13284955904) (A := 847881783) (v := 5162819705) (w := 329505104) (K := 30) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve19_6)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 757347092480) (A := 48329261631) (v := 90793112129) (w := 5793861380) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 757347092480) (A := 48329261631) (v := 272379336387) (w := 17381584140) (K := 0) (e := 3) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 757347092480) (A := 48329261631) (v := 635551784903) (w := 40557029660) (K := 0) (e := 7) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 14389699363072) (A := 918255970989) (v := 12641309720283) (w := 806685243304) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 14389699363072) (A := 918255970989) (v := 9144530434705) (w := 583543787934) (K := 0) (e := 3) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 14389699363072) (A := 918255970989) (v := 2150971863549) (w := 137260877194) (K := 0) (e := 7) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 104605952000) (A := 6559927479) (v := 79268357881) (w := 4970985581) (K := 1) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve49_2)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 104605952000) (A := 6559927479) (v := 28593169643) (w := 1793101785) (K := 2) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve49_6)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 104605952000) (A := 6559927479) (v := 31848745167) (w := 1997261672) (K := 2) (e := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve49_14)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 1500144448000) (A := 94025627199) (v := 687514715201) (w := 43091851849) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 664247795200) (A := 41546207367) (v := 626938385097) (w := 39212643748) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 732503178880) (A := 45919492353) (v := 590131199103) (w := 36994412947) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 732503178880) (A := 45919492353) (v := 305387239549) (w := 19144254135) (K := 0) (e := 3) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 732503178880) (A := 45919492353) (v := 468402499321) (w := 29363428864) (K := 0) (e := 7) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 4651395185888) (A := 290823451569) (v := 964471865263) (w := 60302559896) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)

private def good (C S t e x v : ℕ) :=
  let A := 2*C*x^e
  let M := S*geom x e
  Nat.gcd M A ∣ t → v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v)

private instance (C S t e x v : ℕ) : Decidable (good C S t e x v) := by
  unfold good; infer_instance

private def checks (C S t e a : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, rs =>
    let x := a+n
    if x.gcd trial = 1 then
      match rs with
      | [] => false
      | r::rs => decide (good C S t e x r) && checks C S t e a n rs
    else checks C S t e a n rs

private lemma checks_good {C S t e a n x : ℕ} {rs : List ℕ} (h : checks C S t e a n rs = true)
    (left : a ≤ x) (right : x < a+n) (prime : x.gcd trial = 1) : ∃ r, good C S t e x r := by
  induction n generalizing rs with
  | zero => omega
  | succ n ih =>
    rw [checks.eq_def] at h
    dsimp only at h
    by_cases v : (a+n).gcd trial = 1
    · rw [if_pos v] at h
      cases rs with
      | nil => contradiction
      | cons r rs =>
        change (decide (good C S t e (a+n) r) && checks C S t e a n rs) = true at h
        obtain ⟨gg,more⟩ := Bool.and_eq_true_iff.mp h
        by_cases e : x = a+n
        · exact ⟨r,e.symm ▸ of_decide_eq_true gg⟩
        · exact ih more (by omega)
    · rw [if_neg v] at h
      have ne : x ≠ a+n := fun e => v (e ▸ prime)
      exact ih h (by omega)

private lemma force {x e T C S t : ℕ} {n : ℕ} {rs : List ℕ}
    (px : x.Prime) (lx : 45 ≤ x) (ux : x < 45+n) (ps : 0 < S)
    (dt : x^e ∣ T) (ds : σ 1 (x^e) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cert : checks C S t e 45 n rs = true) : False := by
  obtain ⟨v,ok⟩ := checks_good cert lx ux (no_small px lx)
  rw [sigma_one_apply_prime_pow px,← geom_eq] at ds
  obtain ⟨Y,hY⟩ := dt
  obtain ⟨W,hW⟩ := ds
  let A := 2*C*x^e
  let M := S*geom x e
  have hm : 0 < M := by
    have g : 0 < geom x e := by
      cases e with
      | zero => rw [geom]; decide
      | succ k => rw [geom]; have := px.pos; positivity
    exact Nat.mul_pos ps g
  have norm : A*Y+t = M*W := by
    unfold A M
    rw [hW,hY] at eq
    linarith only [eq]
  have cg : Nat.gcd M A ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M A) Y)).mpr
    rw [norm]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  obtain ⟨vr,d,hb⟩ : v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v) := ok cg
  have n₁ : A*Y+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,norm⟩
  have n₂ : A*v+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr d
  have j : Y%(M / M.gcd A) = v%(M / M.gcd A) := Nat.ModEq.cancel_left_div_gcd hm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (n₁.trans n₂.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_le Y (M / M.gcd A)
  rw [j] at h
  rw [hY] at lt
  exact lt.not_ge (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test1_2_2 : checks 133876071 261514880 2 2 45 10281
  [0,0,0,0,10613507694725769,0,0,0,
   0,2365624692791361,10992917093545721,0,0,10810864164547401,11884269929038369,0,
   0,5937519340162441,0,6113921320219409,0,351527969822649,13378244637285441,0,
   3223289407327289,0,0,13229910645028049,0,0,0,0,
   0,0,0,0,10820249218764969,0,6499111611608641,0,
   0,0,8808613390911921,0,0,0,0,0,
   1242977846671081,0,0,0,0,2359667637240369,0,0,
   0,6944687892217761,0,0,0,0,0,11067710769641089,
   0,7808472030643241,0,0,0,1324571512628761,0,0,
   0,10661734452886641,0,9526430476097129,0,0,0,0,
   11283740997094769,172020048978761,0,0,0,0,6545622301392409,0,
   0,3359851280190969,0,4859628742191041,0,0,0,0,
   0,10726831290154521,0,11557475456423561,0,0,9432948526485881,0,
   0,1092024850732561,1388659493769289,0,0,6549922889657761,0,7720245925869129,
   0,3451785620933241,1205907910513089,0,3785447351191929,0,8780566095172881,0,
   0,0,6829995895259681,0,0,0,0,3141849285802001,
   0,0,0,0,0,0,5708550747567889,66261903713241,
   0,0,7091900366411809,0,2367561628500721,0,0,10264288096085929,
   0,0,0,0,0,0,0,0,
   11119646287287641,0,2384528138125849,3232053008350961,0,0,0,0,
   0,0,0,0,3290420164262001,0,0,7457774374290969,
   0,0,0,0,0,0,0,0,
   0,6179124995574089,0,2755823306199649,0,7612119783793881,0,0,
   1151153955368849,0,0,0,0,0,0,0,
   0,0,0,5521297735710881,4726816744698009,0,7941709606884241,0,
   0,0,5537045418429889,0,0,0,4258899985040801,0,
   0,0,7249407848279689,0,9324412510876241,0,0,1751521188488769,
   1805025344411001,0,0,7157044625048201,0,3077840223929241,0,2130542311523081,
   0,5636833661014609,0,0,0,0,0,8102241034892689,
   3996469457617521,0,4209737265402969,0,1092697103829409,0,0,0,
   9395690719562409,0,0,6383942427890241,0,0,2131808252905769,0,
   9651217620244721,0,3333720930679841,0,0,6940330106241321,0,0,
   0,0,3910639139888361,0,0,31544175688369,0,0,
   0,0,0,0,0,3908287195942849,0,0,
   0,0,167820097772001,0,0,0,539192500871601,1543300526676881,
   0,0,5790344866778729,0,0,0,0,0,
   0,5645745991814281,0,0,0,0,184359562535041,0,
   216448899036089,0,0,0,0,0,0,0,
   0,0,2279434899243841,0,0,3979459373296081,0,3459947547429129,
   0,1910481963635041,0,0,0,233508829255689,8166498994147729,0,
   0,4483498422372289,3797493895637049,0,0,0,7190085030800409,0,
   0,0,2142248575386929,0,0,0,0,8080164625810281,
   0,0,0,0,0,5017003794792929,0,690275788945521,
   0,0,0,0,4010431928293121,0,5944927120186409,2439415653998449,
   0,762520927218521,325194103604129,0,0,0,6878144974688001,0,
   0,0,0,0,4818971488014281,0,0,0,
   0,2921697917764849,0,0,4493228656109241,0,0,317835267445249,
   0,6274926673477201,0,0,0,0,0,0,
   90559045502289,0,4690991219313721,0,0,0,3596840587460409,0,
   2174474808122321,0,0,0,5982110343512161,0,3427302736243681,0,
   0,0,0,0,4840822239913529,0,0,0,
   4880760498112849,5576756205278681,0,0,0,0,0,0,
   0,4598689215980601,0,6007821707731889,0,0,0,5701592910685961,
   0,0,0,0,4991660879117441,0,141969190475121,0,
   0,0,4836671153730529,0,0,1030229205659889,0,0,
   0,0,0,6348984463374569,0,0,0,4088848408975001,
   0,0,58356610142121,2425069988955001,0,0,0,0,
   4807510288837921,0,2792132967012249,0,3212424579955889,5631353530369681,0,2420791657425849,
   0,0,0,983008825109481,3048059538830289,0,0,0,
   0,1978776692670881,0,3595307654195601,0,0,0,0,
   3923499992884481,0,1489348542338361,0,0,0,4887618222132361,0,
   0,4414341298132681,0,0,0,977413855525441,0,2681799881176249,
   0,534677039193489,650171817954761,0,2310055864789209,0,0,0,
   5183859526721769,0,0,0,0,0,0,0,
   0,0,0,837755922670241,0,0,0,0,
   5415369537411769,0,0,0,4301843443794009,0,2135603387003681,0,
   3390257656970969,0,0,0,950058908096681,0,0,997705912681641,
   0,0,3044501704097561,0,0,0,0,4136714244796329,
   0,0,0,2773668915039729,0,0,0,0,
   1005214592652249,0,0,0,2653831778055929,0,0,1022676819184641,
   0,0,0,1998628772950929,3177524535659401,0,0,0,
   0,2439073556305241,1408071826107081,0,0,0,3694124320288769,0,
   0,4331870295060881,0,0,1018863441843041,0,796781838822729,0,
   0,0,0,1506753300874369,0,0,0,0,
   2522480574476889,0,3912618060847841,0,0,0,0,4261347312343401,
   0,0,0,0,0,0,0,4538290715633889,
   4164391298175689,4509043477876081,0,0,0,0,0,0,
   0,0,0,0,1607068227565849,0,3843010677932721,0,
   0,0,0,2939120370888001,0,0,0,2668337880058481,
   0,2954096310456729,0,0,0,0,0,0,
   0,1263047843409089,0,0,412316416612721,0,0,0,
   0,0,0,0,0,2302093842419321,0,0,
   0,0,0,0,0,1627353015373849,0,2307797195571921,
   0,0,1162473652830329,0,2667664791863569,0,0,3167856195742089,
   2706546621867361,0,2680369491901729,0,0,3302430452399761,0,3417942120844289,
   0,0,0,0,0,0,0,828789051685401,
   0,0,0,2033651487321481,0,0,0,3329725970316409,
   0,99985776395761,0,0,0,2831874007595169,0,674371347654921,
   0,0,2051948241582889,0,0,0,721946814910641,0,
   0,0,0,0,0,2017626498886441,0,3133044619937409,
   0,0,0,0,0,0,0,0,
   0,0,1635237451980521,1864294725404409,0,0,0,0,
   0,383753844285769,0,0,0,0,0,3137160720303921,
   0,0,0,2920058686205761,0,0,0,0,
   1218613136229641,0,0,2907150904684449,578383497705049,0,0,0,
   0,352565475351929,2811647966929921,0,0,0,0,0,
   1868478087076041,0,0,0,2458694285993401,0,412702951165761,0,
   0,0,2226865539674249,0,2243560507907361,0,0,2556809334761289,
   0,1684527932854441,1601407144605569,311707347790969,0,0,604458153200049,0,
   0,45848132710169,0,0,0,0,0,0,
   0,911594421006201,0,0,0,0,0,2132939611677361,
   0,0,0,0,2188261752340481,0,0,569830757360489,
   0,0,0,2352830692796769,0,0,0,0,
   2431384297121849,0,2126825858489601,0,3621474512561,0,0,0,
   0,0,1718641210862449,0,0,0,27075308722089,1218877414988561,
   0,2178321016905929,0,197104337425889,0,0,2049208935866569,0,
   0,0,307133971766521,0,0,0,0,0,
   0,0,443552679660641,0,0,892790027881361,0,0,
   0,0,0,0,0,713623489914569,0,0,
   0,1514248547804169,0,0,2033787374608449,0,1432663819479161,0,
   0,1477557071370609,0,563353841045961,1150844240249201,0,0,0,
   804124619906881,0,0,284664310609529,0,0,0,140608578081689,
   0,117563166361569,0,0,1349480689837809,0,0,0,
   721929942927169,0,1467811521885041,0,1706027419733729,0,36085882289241,0,
   0,0,0,0,0,0,1377976978381161,0,
   1337608472460209,0,0,0,0,1471862670458009,0,0,
   0,0,0,0,0,0,1128077862931209,0,
   0,0,0,0,229614689214161,0,0,0,
   0,478013022816321,0,631702488193401,0,0,0,57190184021089,
   0,0,0,0,185160383882769,0,1314095419436089,0,
   0,0,1021814543493001,0,0,0,0,0,
   60993986002409,0,0,0,0,0,1048437503540241,0,
   0,0,0,0,0,0,0,0,
   605235509287809,541058929880041,0,794954816648369,0,1035268358253849,0,172412233217049,
   0,0,0,1108650624549161,0,1278946302940289,487528909449321,0,
   0,0,0,0,956144796990641,0,0,0,
   0,453476101886889,0,984044665884041,0,1120286066585889,0,640017763586969,
   0,974673237882169,0,506621262984961,0,833345996951889,103795729730441,0,
   0,419388998813401,57855442827081,0,0,0,0,0,
   0,676900700058961,0,0,0,0,0,0,
   0,0,276870853059409,989374724459961,0,0,0,0,
   0,0,649596565995609,0,0,0,0,0,
   869893091119121,0,14398068304361,0,0,0,65126303979001,0,
   0,0,0,34588648259489,0,477883335633289,0,0,
   696467646774849,0,0,392270126997809,0,0,0,0,
   0,0,0,0,0,0,0,507399929315929,
   0,563539577582041,0,357119568290609,394486473084969,234971921431801,0,0,
   264857958360769,0,0,403453723209201,113411181356489,0,0,708596221103329,
   0,0,232822337081489,665640667564601,0,0,0,23208891517161,
   0,538366287190161,0,403177899201441,0,0,0,10276944588881,
   0,0,0,0,0,0,0,155553922989089,
   0,0,285829282032969,0,0,192119607801729,0,411536246505081,
   0,0,0,0,0,0,0,0,
   0,0,400455692750081,0,0,0,0,483763061679569,
   402536382536561,0,0,0,231991214047729,0,0,0,
   201112875160169,0,255999211543601,0,0,0,0,378266349963481,
   0,15872048947881,95185486743169,0,0,0,0,0,
   0,0,0,0,0,0,0,360296026056129,
   0,262796704705001,0,0,14004080723681,0,0,15879711105041,
   0,0,0,241149590407361,0,0,99449959988009,0,
   31556514851401,0,20310524069729,0,185177219055449,28106499136521,0,0,
   0,0,0,72356465056529,0,0,116358988690761,0,
   0,0,0,0,0,0,0,220316612688441,
   0,52800445429121,0,0,0,0,213633606632801,0,
   104725856909129,0,0,68611846830649,34148562021841,0,200165212920689,0,
   0,121526539197209,0,0,167366681857761,93154083682609,0,0,
   0,0,0,125673374471401,0,0,129452042867481,0,
   68643852702049,0,115905367637361,0,0,0,0,0,
   0,0,52379252513241,0,46202477717729,0,0,0,
   0,0,114266716760249,0,0,0,0,0,
   125656244863601,0,0,0,37238215014361,0,17450282048369,0,
   9294192881081,0,48874239556289,0,14766439705769,0,30743977469769,0,
   101397518254041,0,0,0,0,0,72449570297721,0,
   60369479649209,0,82533299453201,0,0,0,0,26298331948321,
   0,72233749590161,0,4415575826489,0,0,6433563827321,0,
   0,0,52602875473289,0,9221825635489,0,0,41750067990481,
   0,0,44202527777409,0,21546973452601,0,0,0,
   0,16117367909721,0,0,0,0,23357146302601,38057055685361,
   0,0,0,6719101967361,0,0,0,0,
   14254238552409,0,25500529834521,0,4868716252849,0,0,0,
   0,23752762001409,0,6967686327209,0,0,0,0,
   0,17061218838049,0,0,0,0,8941407078761,0,
   0,0,0,0,0,0,0,0,
   0,0,0,0,8315207061841,0,1209916870969,0,
   0,4496701371969,0,3775938929321,0,0,0,0,
   0,373041191521,0,0,0,0,0,0,
   0,0,3276383673601,1665984035961,0,0,0,0,
   0,0,1910846825889,0,546982804681,0,0,0,
   1080976678609,0,899302245689,0,0,0,503858737529,0,
   0,225443669009,0,229890817161] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test1_2_3 : checks 133876071 261514880 2 3 45 57
  [0,0,0,0,44436360797671,21863378458257,0,0,
   18578939447989,0,0,0] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test1_6_2 : checks 133876071 261514880 6 2 45 10281
  [2353798912255707,0,588724015898683,0,4152946105369627,0,0,0,
   0,7096874078374083,5516745007633003,0,0,5099069527241563,8383415499588067,2347541822571003,
   0,4225886776861403,0,4787062911112307,3485303084287803,1054583909467947,13121101176969283,0,
   9669868221981867,0,0,12803528078804467,0,1665156246595923,0,0,
   0,4019323211197187,1497151910481283,0,5891797961538427,2795024935398547,6244472429171843,0,
   1580712417141323,0,77848061299603,0,4261745181184747,0,0,0,
   3728933540013243,3979938141727443,0,0,1165403026483083,7079002911721107,1910386312512467,0,
   0,7973179386759203,0,2650973003673987,0,0,831680757279707,7729744285801987,
   1728698241704867,10719675504595643,0,0,0,3973714537886283,2685961709538867,3414705115807723,
   0,6851370962998483,0,3506951641513147,872841286248243,0,0,0,
   8993514219849427,516060146936283,0,1426984705547443,0,2815593367089067,7284384016440587,0,
   0,10079553840572907,2236917723560347,2332928025511043,3763116846522147,931256340056667,0,341646547046267,
   0,7961142398078923,1974447832952387,10483265743722523,0,0,4230260050541803,0,
   1215801892972683,3276074552197683,4165978481307867,2524469181350163,0,7765535757808163,2784112112763843,11306403862672667,
   0,10355356862799723,3617723731539267,0,11356342053575787,0,2901189382690483,2667369893270603,
   0,3719825777607547,8843892316460963,0,0,2287706447143107,0,9425547857406003,
   178761759772667,0,0,0,3269576758158947,0,5641878374856947,198785711139723,
   0,2067939871012603,9865333150630307,0,7102684885502163,0,2700065286713723,8118469502746747,
   835340093268627,0,0,0,0,1137623540988427,0,3556033176882707,
   10946771845914763,0,7153584414377547,9696159025052883,0,3053991452721907,0,0,
   1473746311290587,2605251743117923,0,0,9871260492786003,0,0,423572994097867,
   1751721400126963,0,0,270788032609923,0,0,14133239825563,1899737453213667,
   0,7777068958651547,0,8267469918598947,2599560454447467,1429468609897483,23767829704963,0,
   3453461866106547,0,0,0,1446623397785883,3225033145879307,0,54402805702947,
   839751113655963,0,0,6058273905545123,3702941166957707,0,2954300171698483,0,
   0,2716603133727283,6231716450858627,1333208895526883,0,3177726956173467,2494908101148323,389381267053563,
   0,0,1268038501212187,1291426135226987,7548557453192563,0,0,5254563565466307,
   5415076033233003,0,2633405543291147,1295294095534363,1890639500393427,9233520671787723,0,6391626934569243,
   0,6918825106950707,1949108471763963,0,0,0,33545321892963,4514936755419187,
   2107160783146643,0,2774227132742987,0,3278091311488227,0,0,20621751181307,
   8667350199687547,0,425276572254227,9419059768768643,3114514760521563,2783869749824227,6395424758717307,0,
   9623255645170003,482020643045747,389849848311203,0,0,1732654937296123,1856868892568947,0,
   1005140478721883,0,2254659618573563,0,0,94632527065107,0,0,
   960597263048707,0,0,0,2192522233716827,2433699344434307,0,1747745284594787,
   1037197153055523,364712100708147,503460293316003,0,401011516400683,0,1617577502614803,4629901580030643,
   0,0,8316426687705467,2074956280455523,0,0,644692102092723,0,
   332571759675963,7986786209218523,0,83196123658283,0,0,553078687605123,452148398464203,
   649346697108267,891072798601507,0,1997110328459547,0,334009249032827,2414542068294467,0,
   872796283818603,1639736263750907,6838304697731523,2142885749107723,0,3309530815215923,0,1776469502075867,
   0,5731445890905123,0,0,2739189927659843,700526487767067,7470476737497907,0,
   2504543824213203,4973928077068547,2941162712467307,605905985720843,0,350610007911827,4793528712787147,0,
   370213940119083,0,6426745726160787,0,32529806749203,2617487227391067,0,7764034698794683,
   0,1150002664282763,0,0,0,6887340210378467,713563748132843,2070827366836563,
   0,0,0,2563055044365363,3966508617304643,0,1754460737908987,7318246961995347,
   0,2287562781655563,975582310812387,0,0,0,4896781432915843,0,
   2566933522618403,2049156241946147,0,2174081731863387,6648831087220763,0,1522190953261683,0,
   2068621778436227,1029591739297427,0,0,5780347539511403,0,1884848417907163,953505802335747,
   0,3546271865307763,0,2174421440245107,0,1775959071425603,0,2085979053148587,
   271677136506867,0,6565076673999083,0,0,0,3318251735086187,2004280306711907,
   6523424424366963,0,235283694399323,0,3143790417607843,385958010008187,2892438238196963,45922221990723,
   0,0,1268733101489467,0,7203601059538667,1518069940871763,0,0,
   121706225025907,2279761028321803,0,2356765615291267,2204141855830203,0,0,0,
   957597347991947,6698546351567723,1423958446884747,3897699391248787,0,0,1909732539772267,3117058336786843,
   749119740497987,0,0,701611083118203,1101782223182083,0,425907571425363,0,
   1163581158588883,1783869003224883,841762781507107,0,252071134054403,3090687616979667,0,0,
   0,0,1299395631929827,5604635875866427,1802601987153867,0,1650580857487147,5623902912822923,
   0,0,175069830426363,688368390282923,0,0,149255633798947,2018876794332443,
   1448544136925923,0,1911490467858827,95655482357763,3194412580163027,4030357301566003,0,852514113765227,
   0,1313944442411547,0,2949026475328443,2789129969252147,0,0,0,
   943634210941107,5936330078012643,28148450350843,4528943179892723,0,120501728262963,1527210855276947,0,
   5556861580051523,0,4468045627015083,0,0,0,2343507675318043,0,
   0,1031135982659803,0,0,1687839319800363,2932241566576323,1878869787399243,2014281632699627,
   418464446035747,1604031117580467,1950515453864283,1077926105137363,952214251068107,0,0,0,
   3743742141652027,19365622478227,0,0,175662420988707,0,552254214179787,0,
   256111868671123,0,0,2513267768010723,1052218410835307,140023140823043,0,922883324819483,
   4856246176128427,0,0,33692199612307,1618984578916747,0,784134719756963,1728391847936043,
   4558382125344587,0,0,0,2850176724290043,0,0,2993117738044923,
   0,1675837854501787,3653957287892363,551673760557747,0,0,714823522644907,1592790765697147,
   1047162743912883,0,1373619144238243,2982741288579347,0,40235018765683,0,151713218826987,
   3015643777956747,0,1407248481864043,0,2723016110389547,0,0,3068030457553923,
   639602089828683,0,1177950814963107,806947166367347,4363384581260123,0,0,0,
   0,2187418922304203,4224215478321243,1173839467170923,0,1230638912082067,959900025268867,100804660804043,
   0,2931625752497203,0,0,3056590325529123,0,2390345516468187,0,
   154846413758507,0,1287958315781523,4520259902623107,610825987893067,0,0,0,
   2718692895018827,479390429297147,2078538744259363,0,169789305075523,0,0,3219852536346043,
   0,678759930517843,0,0,637355550282443,0,0,4258303070657827,
   3174109190253787,4226789671733203,0,1341754811579323,0,0,1246306209003043,0,
   0,0,1194700565521203,837434033130667,301113372151307,999688713478467,2525713596250003,0,
   1099967264256763,271023246885427,0,4352453103006083,137030632042907,610824785104483,0,3585832814859923,
   0,60377224713547,0,0,0,0,1439349659205803,0,
   218099362348123,3789143530227267,0,0,1236949249838163,0,935087856516147,0,
   580246730466027,209684051928323,1038733673466347,0,881173961396147,2721088002643883,0,0,
   693718272772123,553382784214027,0,0,0,793944290716427,0,2861555154027443,
   0,110916840469043,3487420958490987,326192324069203,1294665394867,0,0,1536548888296987,
   187224861653923,552716560722363,125967575640547,0,0,2061058581955123,0,2459076975654787,
   850640049541067,0,0,66858702970723,1196521036653067,0,1141048312550547,2486367155056203,
   0,0,0,2297241061282523,0,0,969198828463563,2499770159780587,
   462713641236003,299957329187283,0,983857564306323,430253425757307,1123310697315427,0,2023114042964763,
   0,1138705185693947,2511226777978427,0,0,0,2165840444731923,0,
   0,948892975934803,0,368877367421443,0,2539600598982203,0,2405071903446787,
   913143754965083,0,0,0,0,0,700924456597803,0,
   914394677198787,0,1521362386223483,2216512240939307,0,0,213227849900387,0,
   511450702132187,1151261532857307,92391407352627,0,0,241515982642947,0,2864453740418323,
   1032617063246187,0,284070210766963,2291421656856643,60537152227787,0,467916623802083,0,
   460363853783003,0,540748646447923,2361491117521507,1735150493115147,0,19204243567403,0,
   96120630600307,1057696426055787,2213503074985603,0,855751931325987,0,21773576707067,830765742499267,
   2570775451174043,0,66037353219707,0,1367087306152363,939265042052947,1238108853497283,0,
   864707045633227,0,776439767438107,806887688525843,871173107599843,0,0,1840591066446427,
   563938812808963,2160848329340603,1926227558379587,935122043372907,0,785909030437963,1813374459600147,0,
   704657484785747,137544398130507,0,433561249645627,0,414142240639427,0,229544945990803,
   844829716505307,2734783263018603,0,0,0,82170121187507,0,1047687500183443,
   0,0,217750755591483,483633953307443,1284396312361603,0,293151266190883,1709492272081467,
   0,0,0,1876351658997667,0,805668708946347,247735460144043,0,
   2209338372743467,2524850883547,1323300995424643,0,10864423537683,0,653687895791923,0,
   0,0,249409436119507,267163387147563,0,153490975915403,81225926166267,1257445963320563,
   767866605244443,1763437605008347,490236134497587,591313012277667,0,88802157263043,1442889647093467,773451079335467,
   0,412392781793587,921401915299563,0,426639294224267,555458375772067,0,0,
   0,358508636616507,1330658038981923,0,0,444271607870963,730129974669947,0,
   0,0,25104273231843,0,527141485459403,2140870469743707,0,0,
   78998921753987,254306697961627,0,261384899620307,1876228085376067,0,98047579289323,196686527260963,
   0,270371355880147,468214237819003,1690061523137883,1414971307285523,0,0,0,
   399513049704323,0,0,853992931828587,344442154256803,0,0,421825734245067,
   38675686125363,352689499084707,0,159585399023043,169116479304787,0,0,490618601406363,
   256226088790787,0,632126650570963,200597803683803,1382441312540707,0,108257646867723,0,
   0,476852969466547,0,461056067856283,0,0,527619034208443,585902798399587,
   429783110467987,0,0,0,430789324660203,890390180768587,0,188123473545203,
   0,443144771952347,0,0,136586750911843,0,1690087762420187,0,
   0,0,258255825873347,415673069072427,688844067642483,0,280491081404403,0,
   0,1434039068448963,170271763733707,268059033998123,345386506437603,0,280048036294227,171570552063267,
   0,0,0,497311860752683,555481151648307,367395720067963,830507363929387,0,
   0,0,28979452450843,36360620684667,0,315366080945283,0,477282850979067,
   182981958007227,0,0,43433472618123,424559416037667,0,256709891804083,36455086518987,
   0,466767694754003,0,0,0,0,0,355033131421203,
   433305790551107,256039368299003,0,1027855499906387,0,411968801003467,0,517236699651147,
   0,357992530560707,336639550108667,702158176259323,251803532612083,1242781022377987,175422649429883,0,
   105601641118747,0,417591318160307,0,381957972833683,186977340086507,222705642860083,0,
   0,150827448031547,114528159051683,561481861843483,0,989144971558627,303043158215147,743628472323467,
   0,617999546333227,0,376153697460803,236197387323723,240376566319987,311387189191323,0,
   0,155840850161483,173566328481243,0,0,0,0,0,
   0,973463734358963,0,78512653941723,0,0,138306581035203,0,
   0,251371986137067,830612559178227,950665801015723,53163968720723,0,0,281519698971107,
   0,2529757968467,459122942347,223917902693307,0,0,145092046637123,0,
   712403725305523,256750291600507,43194204913083,0,39770177726163,0,195378911937003,0,
   0,81706461587723,0,103765944778467,3983272002603,543258396036827,188270710081403,0,
   349329739968067,0,241841079212747,326893428107987,0,237761789230227,0,260138130412587,
   0,29958485579507,0,0,236278129819043,0,0,742764756430667,
   181213927671283,154649527753483,0,310960649044307,430610251953467,704915764295403,0,166108044952283,
   52977431552387,0,0,483636554293523,340233544069467,0,5827978435827,694449469686307,
   0,47068068250987,1034154589427,616513878009643,0,0,109669806467787,69626674551483,
   200964650623587,270505199702323,0,551393190154403,156213681775867,0,0,30830833766643,
   0,0,107118111145203,0,25655595992027,0,0,466661768967267,
   0,174552300025987,264532799152667,0,0,576358823405187,168376268713227,95016592079083,
   0,0,0,0,0,0,116052990637827,0,
   63101782787323,0,151642950236803,0,0,112495557875083,0,426563787434227,
   189086359929043,79892472061627,0,105501851382723,208157776037267,0,0,0,
   136506974860667,120149327234187,307076743328723,0,0,7826065223123,69090710856627,242181555126283,
   0,47616146843643,285556460229507,0,0,0,104084277351563,1938628945243,
   0,36823969207723,0,48303016616067,0,33744486158003,0,316639346490307,
   17740482064867,34833156790843,67090933847523,53234359170227,42012242171043,0,107526777042283,47639133315123,
   0,0,0,42625378383043,65179915543307,0,298349879964027,0,
   94669544554203,0,60931572209187,92330630525563,237524202031307,84319497409563,0,43525126875883,
   0,0,0,217069395169587,0,0,59755601154203,4209238015123,
   0,54844383244347,78388670125507,0,0,18576719431403,0,123556896311083,
   65522811981267,158401336287363,0,0,43465684844107,0,147552214233763,0,
   71794727075867,0,49786684580427,205835540491947,102445686065523,0,157514798985427,0,
   49200781812627,147154708027787,0,43313707671227,75305930809123,72036362920787,28384447960507,13787315546643,
   13284393248987,0,0,183197454800123,0,0,15843088390603,0,
   23401625040227,0,170705441388563,30872748050043,0,0,9827274165283,0,
   0,0,157137757539723,9484872606643,138607433153187,0,27353193115587,42773649450603,
   0,45709141069747,54754324189867,31377142049947,0,0,37392543095587,0,
   108345095607763,8293985771867,3054984382323,0,111714645043083,0,52350846145107,36228122653803,
   27882578643243,0,30716316431747,5939386711883,44299319117307,0,92231932409307,0,
   98208528925963,10698352942083,0,0,0,27206997595187,25054989025003,0,
   88955694775787,14968045392547,68525753675443,0,0,15599118656147,0,78894995844963,
   12826436032323,60236111521843,11652769720507,13246727479467,12121043215763,0,19300691481963,0,
   0,2206635185483,22427341826587,0,27665476906467,0,0,5213043447283,
   1031286300603,10951732541907,18864039910147,0,9819948335723,8884660570083,0,15402046961867,
   0,48352103729163,0,10001779623163,6703689758507,0,24013045969883,23907475619923,
   0,0,0,20157305902083,0,10757855308963,0,9756900481043,
   7201530002507,0,10204167730123,0,14606148758547,0,0,0,
   0,15560062317187,0,20903058981627,0,7893545084747,477300883163,0,
   5393585713267,5162006416867,2581604263467,0,812060536323,0,7593332263163,6161435023987,
   0,3602875555163,0,0,0,0,0,0,
   0,717168341803,0,0,2417944877683,1233885154803,3629750612907,0,
   1340090850587,3993060491267,0,2657683213883,0,110063711387,0,0,
   354466534387,1119123574563,36015077883,1940369839747,447696126507,0,0,0,
   651689529107,0,1956768588163,1329290613803,0,1025366005283,0,0,
   770512473747,0,1210163657827,618392371323,1640948414043,0,0,59280153003,
   548542227187,45025029883,602911033387,0,0,150915800843,174450631147,0,
   133358954147,213318911987,0,99433367323] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test1_6_3 : checks 133876071 261514880 6 3 45 57
  [0,0,0,0,2719011916213,14016785889971,0,0,
   25562708459807,2442660697833,0,0] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test1_14_2 : checks 133876071 261514880 14 2 45 10281
  [0,0,0,1393066144170663,5075611416061183,0,0,0,
   1925411563788743,2812285763372807,8295403972309647,0,0,7342241735830207,1381706640687463,0,
   0,802621650259327,1837672326306967,2133346092898103,0,2460695788758543,12606814256336967,0,
   9088085532570703,0,0,11950762946357303,1451343454559767,0,0,0,
   208397371604527,0,0,700977171483223,9319370294463583,0,5735194064298247,515686251857543,
   0,0,8964309513511127,0,0,30032249564847,0,0,
   8700844926697567,0,0,0,0,3594468082765463,0,0,
   641546239229287,10030162375842087,0,0,0,0,0,1053811318123783,
   0,3836341865166367,0,840015431988343,281821727555583,9272000588401327,0,0,
   0,11797560181052887,0,4004163865734303,0,0,0,0,
   4413060665358743,1204140342851327,0,0,0,0,8761907446536943,0,
   0,11242612208188943,0,9525484793213127,0,0,0,0,
   1549228081390503,2429764613927727,0,8334846318320447,0,0,5859175863111567,0,
   0,7644173955127927,9720616456385023,0,0,10196761494108967,0,6624385821345023,
   0,573201552728527,8441355373591623,0,2998163486339023,0,2862690409139767,0,
   1278770277796183,0,1225589789545447,0,0,0,470021083590423,10406007435330487,
   0,0,0,0,0,439513415322207,5508533629435063,463833325992687,
   0,0,4001830770462183,0,5206494028016727,0,0,3826832316068383,
   0,979650245426247,0,0,0,0,338702243130687,0,
   10601022963169007,0,5529148625525103,357227119212567,440997259090423,0,1048222172475983,0,
   0,0,0,45609574239543,1025652517161367,0,818310286457727,8304920362486703,
   0,0,1265604606489407,0,0,0,0,0,
   0,212650856735743,0,8558906273062503,0,10471057003588847,0,1169869062718143,
   8058077687581943,0,0,1497745567658823,0,0,896388502435983,0,
   0,0,953388740927983,7132226245213607,1655190011477103,0,3414895625804087,0,
   573921461465567,0,7621058515716103,0,0,0,9248716187337447,0,
   0,0,9785484850704063,0,3996847337825207,421017342914783,0,2089866393828743,
   2492053822022927,0,0,9747632816116927,0,1396596564740527,0,4894669087614847,
   0,9482807998822903,0,0,0,0,0,7236221371101623,
   8210791023910807,0,9758191530888943,0,7648879726805863,1140083007484207,0,0,
   7210669159937823,0,0,5756526935623367,0,0,5230459843317343,0,
   9567331695020567,0,4113420627302247,0,24935050090103,861472290119647,0,1033225347823247,
   0,0,8419958377035487,0,0,220809229818583,0,0,
   0,1036165680444087,0,0,0,8775685884811463,778278561922127,0,
   0,0,1174740684404007,0,0,245383280282623,3774347506101207,1669983253804087,
   0,0,4313982416928223,0,0,436835824951407,0,0,
   0,3718414877802687,0,0,0,60021135455047,1290516937745287,0,
   1515142293252623,0,0,0,736383043186863,0,0,1139682848532183,
   0,0,7276135686684807,0,0,1969673699055607,591783102327127,7012886551580863,
   0,4808141242907367,0,67271131208687,0,1634561804789823,6078432224198263,0,
   0,5954787386461063,1228500346127823,0,0,0,416076760623,1170266671036007,
   0,0,6670097259146263,0,0,0,0,7131774844763487,
   0,0,0,939864512297663,154579455538727,2464341867549223,0,4831930522618647,
   0,0,0,0,3878661995327687,0,1413688284679263,1044767351552663,
   29163278691007,5337646490529647,2276358725228903,719746611464447,0,0,934054349371527,0,
   0,0,491302263281143,0,2500466908811647,0,0,0,
   0,4980881396359703,0,0,655246877499407,0,0,2224846872116743,
   0,5728216326530807,0,0,0,0,0,0,
   633913318516023,849977422461087,2805350599427727,0,101451198042823,0,2761074030337743,0,
   324192065772087,4811270423383,0,283391077172143,4868420872263527,0,1822709242103527,0,
   599883261824343,0,0,29270138609247,4610293038587023,0,0,931354497278047,
   5124172948164663,2911024468165167,0,0,0,0,0,882805703143047,
   0,3800739326367887,0,6740337624256023,0,384024391791783,0,4941849386624127,
   0,0,0,0,258625118396487,0,993784333325847,361911462779327,
   0,0,6520196716744743,0,0,411467927215703,0,0,
   0,0,0,4115938700850143,0,0,0,2051369606416687,
   184750203179583,823909066726583,408496270994847,3801806769520847,0,0,0,0,
   1217605197895847,0,150205469551983,0,3158388580577303,828364843958647,0,4125819884956303,
   0,0,351712567402767,515069515344287,2271270830095863,0,0,0,
   0,1228700168972007,0,139234448592887,461543482632223,0,0,11985391714823,
   2609946355783687,0,4222613207450447,0,0,438543993667863,3414960077228927,825048349961327,
   0,370669307583167,0,705368957958167,0,789447209087367,0,679245135746383,
   0,3742739274354423,4551202725683327,0,4214484366925423,0,0,418253663479703,
   863507371512543,0,0,0,0,472840785786783,0,0,
   0,0,95912102085863,75782109612967,0,0,0,0,
   3737999453561743,0,0,0,1896539725394863,405524754453607,3703872826517607,0,
   1282240216523503,0,665066192793207,0,1079065748494687,494283328302543,0,1463688250269407,
   610703099054583,0,4872868455481967,0,0,8431732835583,0,1913619791844703,
   0,0,0,3400886035658583,0,0,0,0,
   1748247490102703,0,0,0,2861384775056783,534417746175367,0,1940102782638407,
   0,339375173389903,0,3612523105685623,1565915646743487,0,0,0,
   640721394745703,1684109654302127,4736524319575487,0,0,0,552687903027783,0,
   0,131136667369847,0,132904729868567,2148603071604967,0,613386566731583,0,
   0,669228847828767,0,715544568660743,0,5225581578527,162795429694103,0,
   3111117536102703,0,3240037830224487,0,0,408957079287063,0,1136862984351327,
   0,0,133815038796743,0,0,0,626373929906727,3698327780705703,
   1193544974409983,3662282059447447,0,0,0,0,0,0,
   353047939130367,0,0,0,2209294971868463,0,4392778651658647,1737660113463,
   0,0,246297475709903,2714210557584327,0,0,0,1001641859147287,
   587177617706687,3074850759883823,0,0,0,260062091683327,0,0,
   0,220543172797383,0,285832663905527,2886214916289047,0,0,456644577144487,
   0,0,0,0,0,3559076323093007,0,259846533500743,
   0,0,0,0,122708566066863,3215241596806703,0,3969071070938487,
   0,0,48586322701263,0,2670254122653303,0,0,2257444122871423,
   3080996345175207,0,2932304643182823,0,0,3501431228687927,543156478914783,541346685275783,
   0,0,0,0,0,72836753170583,0,1963883112703727,
   0,0,522014230648943,2824420209204607,106070162673367,0,0,839858538708943,
   0,699900434770327,0,0,0,1392339739490983,416969077519727,1051087100842367,
   0,0,3429783850769503,354896347435407,211276603543623,0,1466767149456407,0,
   373200722645823,0,0,0,18310593655543,70269901496607,0,949126470465543,
   0,0,125328042847927,0,0,0,0,0,
   0,0,1293612254709407,2920947272009103,0,210175614786447,0,142561799006263,
   0,2686276910000383,0,0,76549885745383,0,219059265649023,2319039780647127,
   0,0,0,1034147598158407,0,246480061522767,0,0,
   2139340843795647,144000369130287,0,1270171543195623,884160784166703,0,0,0,
   0,2467958327463503,1017213291096967,0,0,316310101853423,0,0,
   940711369315967,0,0,0,2188371122384207,0,2888920658160327,0,
   0,0,827666648758143,0,1056152515045927,0,0,408154529816703,
   0,220753653090207,2575868385927623,2181951434536783,133534750820767,0,1389902427052823,0,
   0,320936928971183,0,0,0,0,0,0,
   0,887132651465167,0,0,387136203931263,0,149313177828647,1552748944619927,
   0,303779971923447,0,0,2116859904733767,0,0,1362703405481503,
   254883765564287,0,0,923393591399463,0,0,0,40953874002103,
   1765246523986703,0,2244839559316807,137678744860623,25350321587927,0,0,0,
   0,76404746907007,2217460083101463,0,5074286183687,0,189527161054623,1334583059984567,
   0,933670781213183,0,1379730361981223,35537844121447,0,230251069547263,0,
   0,0,2149937802365647,70399216666503,0,0,0,0,
   0,0,844751643410407,0,209344464493463,1781333243623287,0,112665673077407,
   0,0,0,0,0,643149850165503,0,0,
   0,2022861943727423,0,0,1561109506911303,174918846485767,1628758978057807,0,
   0,2018299783130903,0,1899716786659007,1943225441358167,0,0,115481355193423,
   1603150719315527,0,255672162743367,1992650174266703,0,0,0,984260046571823,
   0,822942164530983,0,0,1687713648447383,0,0,0,
   1234382120508743,40855329295607,846410865484887,0,735269098154663,0,252601176024687,0,
   160391792510143,0,0,0,0,17999776737103,630059096330527,0,
   405653539939863,0,0,119516602765287,0,1490044116692463,0,0,
   0,0,158352791027087,0,0,0,1119961735024703,38865580693167,
   0,43907450351463,0,0,1607302824499127,7136145592223,0,0,
   104211706643783,80914959144007,0,1167820556189647,0,0,0,400331288147623,
   0,0,76810356360407,0,1296122687179383,0,1419220700105423,0,
   0,194667101968407,1079773448394687,0,0,0,199044141519383,0,
   426957902016863,0,0,0,0,133834236587103,117555977740087,0,
   0,0,0,137400253919463,0,0,155123768250447,0,
   89446353077703,1053137666478047,0,136647916383703,0,512287823381743,0,1206885632519343,
   0,0,0,1201070128373727,0,1170450461253383,838374208309087,0,
   0,131843681136063,0,0,476822533588887,0,0,0,
   0,755130997949983,0,911682321666687,0,726862781504103,0,950849889796463,
   0,1057662246891983,46890594390087,115218566412487,0,184268417324023,726570108113087,0,
   87444164657383,731070699136367,404988099789567,0,118583524336543,13536921767047,0,0,
   0,509351437141047,15081139352407,0,0,0,0,0,
   0,0,920631665212023,873247954127247,0,0,81756450871647,0,
   116851206833943,0,650514811880303,0,0,1829877093743,0,31612457943063,
   397424993678327,0,100786478130527,0,0,0,455884127853007,0,
   99892239707167,0,0,242120537816423,0,674008516843903,0,0,
   525090526532743,0,0,196140030328343,0,0,54010486774823,0,
   0,0,0,0,0,42166806837623,37916709519167,434059379143023,
   0,104854030592687,102976072192127,218642810551703,502857809690463,146625760338767,0,0,
   370812821465543,0,0,644002216462167,70848074871103,0,0,666155966852263,
   89384151086567,0,234890646260343,518260298899727,0,0,0,162462240620127,
   0,407079855660727,0,189683264610407,0,50861413192807,0,71938612122167,
   0,57149198647967,0,0,0,41001102668847,0,489220833662503,
   0,0,221939833392063,0,23188874971423,192105553545223,0,31773356945167,
   0,24581037647583,42496661699543,0,0,52530598356783,0,0,
   0,0,178879529216967,0,21895925965447,0,0,312165238943543,
   271447708554327,0,0,0,160490900016343,47091227014927,0,46241031520903,
   7295174261663,0,409231806898967,0,25046981280383,0,0,416320712833967,
   0,111104342635167,237213552846663,0,0,29321953464887,0,0,
   0,0,0,0,17511605735927,0,0,229325987358663,
   0,332463018286687,0,0,98028565065767,0,0,111157977735287,
   0,0,43731615157383,326400347173447,0,0,25415571147423,0,
   220895603959807,0,142173668488103,0,24210712847983,196745493955647,0,0,
   0,15451265325447,0,212487020798263,0,0,235870190999167,0,
   34272514704623,0,0,0,0,0,36387811316383,198733934433487,
   0,103151229341767,0,2651493114783,0,0,15389429435687,22883405237167,
   5932467409343,0,0,24964339029263,15502637298807,0,72213971114903,0,
   0,198411045688943,0,0,104581486093927,29800921397143,0,0,
   0,24407938210823,0,104422946843487,0,0,161138219648687,14965462668647,
   115447102782503,0,103294927367447,0,0,0,0,0,
   0,15949504618687,51658264028527,0,11855576893863,0,0,0,
   19666936414263,0,79752452094543,0,0,15236227206543,0,7702998202743,
   73722797096087,0,0,0,7711222578287,4664256531967,122151974338583,0,
   65059350167567,8035350818887,110306872419783,0,103365077940383,0,106570246140863,0,
   91830550269807,0,0,0,2024644788447,0,26412687413647,0,
   53975380857103,0,40510662119927,0,4188712030423,0,0,17763029354087,
   0,36240835385207,0,30909030785423,0,0,45034946791247,0,
   0,0,29766916829823,0,206650952103,0,5465511186967,52176154885047,
   0,0,25058835886663,0,41186870124047,0,6219748117343,0,
   0,13104121019887,0,0,0,5217521918703,25324845304447,40740161207127,
   0,0,1468478820943,5513911576007,3882785551367,0,0,0,
   28657298557423,0,12760154408047,0,2493546716823,0,0,0,
   0,27023774792263,0,22354132781023,1446311911607,0,0,953895589503,
   0,4374406623143,0,2565927608063,0,2072863651383,4897182631967,0,
   0,0,1732189742863,0,0,940193183287,0,0,
   527971994087,0,0,0,1887258663287,0,8469418096783,0,
   0,2985778729863,236323566607,421171783007,0,0,0,751392169967,
   0,2611288340647,0,0,0,0,0,273198926943,
   0,428435903623,3253729633607,655903769487,0,0,0,123687373783,
   0,4425584367,2069985731623,0,459783433727,0,58429491287,0,
   830867228663,0,10128608783,0,0,0,184197209103,0,
   0,189069397943,35517285847,133638009727] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test1_14_3 : checks 133876071 261514880 14 3 45 57
  [0,4506992097471,0,0,49874384630097,49896950238199,0,0,
   9356136599283,0,0,0] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test43_6_2 : checks 5756671053 11251083360 6 2 45 196
  [0,0,0,85851661464201,0,0,0,0,
   0,0,0,0,28329078966041,11669024880801,0,0,
   0,0,0,0,13859397816569,0,6117492681681,0,
   0,0,6493101258569,0,4331351127969,0,0,0,
   8793254821009,0,0,1414553752409,0,4652146561] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test19_6_2 : checks 2543645349 4981858464 6 2 45 499
  [0,0,106220346251417,0,67794051179641,0,85389906408545,0,
   0,0,0,109430486838001,0,150371305027369,0,0,
   0,0,0,142817690244305,0,0,0,0,
   63304899049609,0,0,0,0,0,0,0,
   0,0,0,0,0,0,17645492754001,0,
   13742937067801,0,0,28026502010657,0,30074655035449,0,0,
   0,0,0,6505942929169,0,0,0,0,
   0,0,0,0,21772756306065,17457487271353,0,0,
   0,0,0,0,10340199097601,0,4253405741657,0,
   0,0,7959588443441,0,1437584539753,0,0,0,
   3130314219369,0,0,1339340952193,0,88332785129] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test49_2_2 : checks 6559927479 13075744000 2 2 45 166
  [0,0,0,0,0,0,307856271889,131581718961929,
   0,0,0,0,0,0,20435839265521,0,
   63473934173849,0,0,0,25261326139681,0,26526462010761,0,
   0,0,22168363895241,0,0,10549937586401,0,5220477842009] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test49_6_2 : checks 6559927479 13075744000 6 2 45 166
  [26030521002843,0,0,0,20584012213763,0,923568815667,27879007477787,
   0,23322606133907,0,0,20684681374083,0,61307517796563,7763558377067,
   21966992569547,0,0,19040715244827,8424283203043,5404646208427,27204493440283,0,
   0,3203877945467,33076952149723,0,7718672780883,8499208007203,0,905456422027] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2300000 in
private lemma test49_14_2 : checks 6559927479 13075744000 14 2 45 166
  [0,0,0,23562502313807,0,21160403317687,2154993903223,3906659213503,
   0,0,0,982391133767,0,3863401606943,29991454362647,0,
   23180514336943,0,9019711866183,0,42109892545767,0,28560556299327,0,
   0,0,21465989122687,0,0,4397748848807,452574521863,7031390686063] = true := by decide +kernel

private lemma no_repeat {C S t u x i T : ℕ} (px : x.Prime) (lx : 45 ≤ x) (ub : x^i ≤ u)
    (dt : x^(1+i) ∣ T) (ds : σ 1 (x^(1+i)) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cs : (C = 133876071 ∧ S = 261514880 ∧ (t = 2 ∨ t = 6 ∨ t = 14) ∧ u ≤ 10325) ∨
        (C = 5756671053 ∧ S = 11251083360 ∧ t = 6 ∧ u ≤ 240) ∨
        (C = 2543645349 ∧ S = 4981858464 ∧ t = 6 ∧ u ≤ 543) ∨
        (C = 6559927479 ∧ S = 13075744000 ∧ (t = 2 ∨ t = 6 ∨ t = 14) ∧ u ≤ 210) ∨ u < 45) : i = 0 := by
  by_contra h
  have ux := (Nat.le_self_pow h x).trans ub
  have small (u' : u ≤ 543) : i = 1 := by
    have hi : i ≤ 1 := by
      by_contra! bad
      exact (show ¬45^2 ≤ 543 by decide) (((Nat.pow_le_pow_left lx 2).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans u'))
    omega
  rcases cs with ⟨rfl,rfl,et,b⟩|⟨rfl,rfl,rfl,b⟩|⟨rfl,rfl,rfl,b⟩|⟨rfl,rfl,et,b⟩|b
  · have hi : i ≤ 2 := by
      by_contra! bad
      exact (show ¬45^3 ≤ 10325 by decide) (((Nat.pow_le_pow_left lx 3).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans b))
    have choices : i = 1 ∨ i = 2 := by omega
    rcases choices with rfl|rfl
    · rcases et with rfl|rfl|rfl
      · exact force px lx (by omega) (by decide) dt ds eq lt test1_2_2
      · exact force px lx (by omega) (by decide) dt ds eq lt test1_6_2
      · exact force px lx (by omega) (by decide) dt ds eq lt test1_14_2
    have xu : x ≤ 101 := by
      by_contra! h
      exact (show ¬102^2 ≤ 10325 by decide) ((Nat.pow_le_pow_left h 2).trans (ub.trans b))
    rcases et with rfl|rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test1_2_3
    · exact force px lx (by omega) (by decide) dt ds eq lt test1_6_3
    · exact force px lx (by omega) (by decide) dt ds eq lt test1_14_3
  · have := small (by omega)
    subst i
    exact force px lx (by omega) (by decide) dt ds eq lt test43_6_2
  · have := small b
    subst i
    exact force px lx (by omega) (by decide) dt ds eq lt test19_6_2
  · have := small (by omega)
    subst i
    rcases et with rfl|rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test49_2_2
    · exact force px lx (by omega) (by decide) dt ds eq lt test49_6_2
    · exact force px lx (by omega) (by decide) dt ds eq lt test49_14_2
  · omega

private lemma gap {p q r s b c d i j k l t T u : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pu : 0 < u) (ms : factor b c d*u ≤ 10325) (eu : u = p^i*q^j*r^k*s^l)
    (e : T = p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)) (cop : Nat.Coprime (B*factor b c d) T)
    (lt : B*factor b c d*T < 10^21) (eq : σ 1 (B*factor b c d*T) = 2*(B*factor b c d*T)+t) :
    t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 := by
  by_contra! bad
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prefix_sigma] at eq
  have dg : Nat.gcd (2*(B*factor b c d)) (total b c d) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*(B*factor b c d)) (total b c d)) T)).mpr
    rw [mul_assoc 2,← eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h := (Nat.le_mul_of_pos_right _ pu).trans ms
  have cases := exceptions h dg (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  have cs : (B*factor b c d = 133876071 ∧ total b c d = 261514880 ∧ (t = 2 ∨ t = 6 ∨ t = 14) ∧ u ≤ 10325) ∨
        (B*factor b c d = 5756671053 ∧ total b c d = 11251083360 ∧ t = 6 ∧ u ≤ 240) ∨
        (B*factor b c d = 2543645349 ∧ total b c d = 4981858464 ∧ t = 6 ∧ u ≤ 543) ∨
        (B*factor b c d = 6559927479 ∧ total b c d = 13075744000 ∧ (t = 2 ∨ t = 6 ∨ t = 14) ∧ u ≤ 210) ∨ u < 45 := by
    clear * - cases ms
    unfold B at *
    rcases cases with ⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩
    · rw [show factor b c d = 1 by omega] at ms; omega
    · rw [show factor b c d = 1 by omega] at ms; omega
    · rw [show factor b c d = 1 by omega] at ms; omega
    · rw [show factor b c d = 43 by omega] at ms; omega
    · rw [show factor b c d = 1849 by omega] at ms; omega
    · rw [show factor b c d = 1849 by omega] at ms; omega
    · rw [show factor b c d = 1849 by omega] at ms; omega
    · rw [show factor b c d = 19 by omega] at ms; omega
    · rw [show factor b c d = 361 by omega] at ms; omega
    · rw [show factor b c d = 361 by omega] at ms; omega
    · rw [show factor b c d = 361 by omega] at ms; omega
    · rw [show factor b c d = 6859 by omega] at ms; omega
    · rw [show factor b c d = 6859 by omega] at ms; omega
    · rw [show factor b c d = 6859 by omega] at ms; omega
    · rw [show factor b c d = 49 by omega] at ms; omega
    · rw [show factor b c d = 49 by omega] at ms; omega
    · rw [show factor b c d = 49 by omega] at ms; omega
    · rw [show factor b c d = 2107 by omega] at ms; omega
    · rw [show factor b c d = 931 by omega] at ms; omega
    · rw [show factor b c d = 343 by omega] at ms; omega
    · rw [show factor b c d = 343 by omega] at ms; omega
    · rw [show factor b c d = 343 by omega] at ms; omega
    · rw [show factor b c d = 6517 by omega] at ms; omega
  obtain ⟨u₁,u₂,u₃,u₄⟩ := parts (p^i) (q^j) (r^k) (s^l)
  rw [← eu] at u₁ u₂ u₃ u₄
  obtain ⟨d₁,d₂,d₃,d₄⟩ := parts (p^(1+i)) (q^(1+j)) (r^(1+k)) (s^(1+l))
  rw [← e] at d₁ d₂ d₃ d₄
  obtain ⟨w₁,w₂,w₃,w₄⟩ := parts (σ 1 (p^(1+i))) (σ 1 (q^(1+j))) (σ 1 (r^(1+k))) (σ 1 (s^(1+l)))
  rw [← product_pow_sigma pp pq pr ps hpq hqr hrs,← e] at w₁ w₂ w₃ w₄
  have zero0 := no_repeat pp (by omega) (Nat.le_of_dvd pu u₁) d₁ w₁ eq lt cs
  have zero1 := no_repeat pq (by omega) (Nat.le_of_dvd pu u₂) d₂ w₂ eq lt cs
  have zero2 := no_repeat pr (by omega) (Nat.le_of_dvd pu u₃) d₃ w₃ eq lt cs
  have zero3 := no_repeat ps (by omega) (Nat.le_of_dvd pu u₄) d₄ w₄ eq lt cs
  rw [zero0,zero1,zero2,zero3,add_zero,pow_one,pow_one,pow_one,pow_one] at e
  rw [e,product_sigma pp pq pr ps hpq hqr hrs,← mul_assoc 2] at eq
  rw [e] at lt
  exact plain pp pq pr ps hp hpq hqr hrs cases eq lt

private lemma tail_coprime {p : ℕ} (pp : p.Prime) (hp : 45 ≤ p) (b c d : ℕ) :
    Nat.Coprime (B*factor b c d) p := by
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  unfold factor
  simp only [pp.dvd_mul]
  rintro (h|(h|h)|h)
  · exact coprime_B pp hp h
  · have := Nat.le_of_dvd (by decide : 0 < 7) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 19) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 43) (pp.dvd_of_dvd_pow h); omega

private lemma fill {n p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ms : m ≤ 10325) (pos : 0 < n) (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (lp : p ≤ 150000) (lqq : q ≤ 10000000)
    (size : r ≤ 500000000) (bound : s ≤ 900000000) (gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15) :
    Reaches n.divisors t := by
  have div : B*p*q*r*s ∣ n := ⟨m,eqm⟩
  have ds : s^1 ∣ n := by rw [pow_one,eqm]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bp : 0 < B := by decide
  have ls := ((hp.trans hpq.le).trans hqr.le).trans hrs.le
  by_cases h : t ≤ 100000000
  · apply (base_interval t h (.inr gapfree)).mono
    apply Nat.divisors_subset_of_dvd pos.ne'
    exact dvd_trans (by simp only [mul_assoc]; exact dvd_mul_right _ _) div
  have base : Covers B.divisors 16 100000000 := fun v l e => base_interval v e (.inl l)
  have cov := reach pp pq pr ps hp hpq hqr hrs bp coprime_B base le_rfl lp lqq size bound
  by_cases short : t ≤ 100000000*p*q*r*s
  · exact (cov t (by omega) short).mono (Nat.divisors_subset_of_dvd pos.ne' div)
  have lm : 16 ≤ m := by
    by_contra! l
    apply short
    apply bound_by_power pos prim eq eqm ps (by decide) ds
    rw [pow_one]
    clear * - l ls
    unfold B
    omega
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have room : 16*(m)+16 ≤ 100000000*p*q*r*s := by
    have low : 100000000*45 ≤ 100000000*p*q*r*s := by
      have qrs := Nat.le_mul_of_pos_right (100000000*p) (Nat.mul_pos (Nat.mul_pos pq' pr') ps')
      rw [← mul_assoc,← mul_assoc] at qrs
      exact (Nat.mul_le_mul_left _ hp).trans qrs
    omega
  have high := bound_by_power (H := 100000000*(m)) pos prim eq eqm ps (by decide) ds (by
    rw [pow_one,mul_assoc 100000000,mul_comm (m) s,← mul_assoc 100000000 s (m)]
    exact Nat.mul_le_mul_right (m) (show 2*B ≤ 100000000*s by clear * - ls; unfold B; omega))
  rw [eqm]
  exact rescale (by positivity) lm room cov t (by omega) (by linarith only [high])

set_option maxHeartbeats 1100000 in
private lemma no_weird {n p q r s b c f i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^4*(7^b*(17^2*(19^c*(43^f*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
  let d := factor x y z
  let u := p^i*q^j*r^k*s^l
  let T := p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)
  have eqT : n = B*d*T := by rw [e]; unfold B d T factor; ring
  have eT : T = p*q*r*s*u := by unfold T u; simp only [pow_add,pow_one]; ring
  have eqm : n = B*p*q*r*s*(d*u) := by rw [eqT,eT]; ring
  have pu : 0 < u := by
    have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; unfold u; positivity
  have ms : d*u ≤ 10325 := mass (a := 41) pp pq pr ps hp hpq hqr hrs (by decide) coprime_B
    (by have hs : σ 1 B = 261514880 := by exact (prefix_sigma 0 0 0).trans (by decide)
        rw [hs]; decide) (by decide) (by decide) eqm lt prim
  have cop : Nat.Coprime (B*d) T := by
    have c₁ := tail_coprime pp hp x y z
    have c₂ := tail_coprime pq (hp.trans hpq.le) x y z
    have c₃ := tail_coprime pr ((hp.trans hpq.le).trans hqr.le) x y z
    have c₄ := tail_coprime ps (((hp.trans hpq.le).trans hqr.le).trans hrs.le) x y z
    exact (((c₁.pow_right (1+i)).mul_right (c₂.pow_right (1+j))).mul_right
      (c₃.pow_right (1+k))).mul_right (c₄.pow_right (1+l))
  have div : B*p*q*r*s ∣ n := ⟨d*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have bound : s ≤ 900000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 150000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*150000*150000*150000*150000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have lqq : q ≤ 10000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp) h.le)
      (h.le.trans hqr.le)) (h.le.trans (hqr.le.trans hrs.le))
    exact (show 10^21 ≤ B*45*10000000*10000000*10000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have size : r ≤ 500000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) h.le) (h.le.trans hrs.le)
    exact (show 10^21 ≤ B*45*45*500000000*500000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 := by
    rw [eqT] at eq lt
    exact gap pp pq pr ps hp hpq hqr hrs (i := i) (j := j) (k := k) (l := l) (b := x) (c := y) (d := z) (u := u) (T := T) pu ms rfl rfl cop lt eq
  have ds : s^1 ∣ n := by
    rw [pow_one,eqm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos ps (by decide : 0 < 1) ds prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/s) (show 3 ≤ s by clear * - hp hpq hqr hrs; omega)
    have g : n/s*s ≤ n := Nat.div_mul_le_self n s
    clear * - v low g pos
    omega
  have reached := fill pp pq pr ps hp hpq hqr hrs ms pos eq eqm prim lp lqq size bound gapfree
  obtain ⟨S,hS,hs⟩ := reached
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    exact Nat.mem_properDivisors.mpr ⟨d₀,d₁.trans_lt strict⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  clear * - add ab
  unfold t at add
  omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_four.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,_⟩
  cases slots
  rename_i h₁ slots
  cases slots
  rename_i h₂ slots
  cases slots
  rename_i h₃ slots
  cases slots
  rename_i h₄ slots
  cases slots
  rename_i h₅ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,← h₅.2.1,
    ← h₁.2.2.2 rfl,← h₃.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    h₂.2.2.1 h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl
