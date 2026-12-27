import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2_H2_R1

/-! Extend by translating a block of reflected primes and discarding light residue classes. -/
open Finset Real

private noncomputable def mass (t : Finset ℕ) : ℝ := ∑ d ∈ t, (d : ℝ)⁻¹

-- Average over n = p + d. The harmonic weight of the distance interval
-- compensates for the logarithmic factor in the prime counting bound.
private lemma block (L : ℕ) (h : 100 ≤ L) :
    ∃ n : ℕ, ∃ t : Finset ℕ, 1 / 100 ≤ mass t ∧
      ∀ d ∈ t, L^3 < d ∧ d ≤ L^5 ∧ ∃ p : ℕ, p.Prime ∧ L^6 < p ∧ p + d = n := by
  let P := (L^8 : ℕ).primesLE \ (L^6 : ℕ).primesLE
  let D := Icc 1 (L^5) \ Icc 1 (L^3)
  have hl : (100 : ℝ) ≤ L := by exact_mod_cast h
  have hp : 0 < (L : ℝ) := by linarith
  have lg : 1 ≤ log L := by
    have a := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ L by linarith)
    rw [Real.log_pow] at a
    norm_num at a
    linarith [Real.log_two_gt_d9]
  have lu : log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hp]
  have hd : log L ≤ mass D := by
    have sub : Icc 1 (L^3) ⊆ Icc 1 (L^5) :=
      Icc_subset_Icc_right (Nat.pow_le_pow_right (by omega) (by decide))
    have a := log_le_harmonic_floor ((L:ℝ)^5) (by positivity)
    rw [← Nat.cast_pow, Nat.floor_natCast, Nat.cast_pow, Real.log_pow] at a
    have b := harmonic_le_one_add_log (L^3)
    rw [Nat.cast_pow, Real.log_pow] at b
    unfold mass D
    rw [sum_sdiff_eq_sub sub]
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at a b
    norm_num at a b
    linarith
  have pc : (L:ℝ)^8 / 25 ≤ P.card * log L := by
    have a := Chebyshev.pi_ge (L^8)
    rw [Nat.cast_pow, Real.log_pow, div_le_iff₀ (by positivity : 0 < (↑(8:ℕ):ℝ) * log L)] at a
    have b := Real.log_le_log (by positivity : 0 < (L:ℝ)^8 + 1)
      (show (L:ℝ)^8 + 1 ≤ (L:ℝ)^9 by
        nlinarith [one_le_pow₀ (show (1:ℝ) ≤ L by linarith) (n := 8),
          mul_nonneg (sub_nonneg.mpr hl) (show (0:ℝ) ≤ (L:ℝ)^8 by positivity)])
    rw [Real.log_pow] at b
    have c : (L^8 : ℕ).primeCounting ≤ P.card + (L^6 + 1) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have e := card_le_card_sdiff_add_card (s := (L^8 : ℕ).primesLE) (t := (L^6 : ℕ).primesLE)
      have f : (L^6 : ℕ).primesLE.card ≤ L^6 + 1 :=
        (card_filter_le _ _).trans_eq (card_range _)
      exact e.trans (Nat.add_le_add_left f _)
    have cr : (((L^8 : ℕ).primeCounting : ℝ)) ≤ P.card + ((L:ℝ)^6 + 1) := by exact_mod_cast c
    have z := mul_le_mul_of_nonneg_right cr (show 0 ≤ log L by linarith)
    have u := mul_le_mul_of_nonneg_left lu (show 0 ≤ (L:ℝ)^6 + 1 by positivity)
    have v := mul_le_mul_of_nonneg_right hl (show 0 ≤ (L:ℝ)^7 by positivity)
    have w := pow_le_pow_right₀ (show (1:ℝ) ≤ L by linarith) (show 1 ≤ 7 by decide)
    norm_num at a b w
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show 0 ≤ (L:ℝ)^8 by positivity)]
  let F := fun n : ℕ => D.filter fun d => ∃ p ∈ P, p + d = n
  have total : ∑ n ∈ range (3*L^8), mass (F n) = P.card * mass D := by
    let g := fun x : ℕ × ℕ => x.1 + x.2
    have maps : ∀ x ∈ P ×ˢ D, g x ∈ range (3*L^8) := by
      rintro ⟨p,d⟩ hx
      obtain ⟨a,b⟩ := mem_product.mp hx
      have i := (Nat.mem_primesLE.mp (mem_sdiff.mp a).1)
      have j := (mem_Icc.mp (mem_sdiff.mp b).1).2
      have k : L^5 ≤ L^8 := Nat.pow_le_pow_right (by omega) (by decide)
      simp only [g, mem_range]
      have : 0 < L^8 := by positivity
      omega
    rw [← show ∑ x ∈ P ×ˢ D, (x.2 : ℝ)⁻¹ = P.card * mass D by
          simp [sum_product, mass], ← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun n _ => ?_
    symm
    refine sum_nbij' Prod.snd (fun d => (n-d,d)) ?_ ?_ ?_ ?_ (by simp)
    · rintro ⟨p,d⟩ hx
      simp only [mem_filter, mem_product, g] at hx
      exact mem_filter.mpr ⟨hx.1.2,p,hx.1.1,hx.2⟩
    · intro d hd'
      obtain ⟨a,p,b,c⟩ := mem_filter.mp hd'
      rw [show n-d = p by omega]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,c⟩
    · rintro ⟨p,d⟩ hx
      have c : p+d = n := (mem_filter.mp hx).2
      simp [show n-d = p by omega]
    · simp
  obtain ⟨n,_,hn⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity : 3*L^8 ≠ 0))
    (f := fun _ => (1:ℝ)/100) (g := fun n => mass (F n)) (by
      rw [total, sum_const, card_range, nsmul_eq_mul]
      push_cast
      linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) P.card),
        show 0 ≤ (L:ℝ)^8 by positivity])
  refine ⟨n,F n,hn,fun d hd' => ?_⟩
  obtain ⟨a,p,b,c⟩ := mem_filter.mp hd'
  simp only [D,P,mem_sdiff,mem_Icc,Nat.mem_primesLE] at a b
  exact ⟨by omega,by omega,p,b.1.2,lt_of_not_ge (fun e => b.2 ⟨e,b.1.2⟩),c⟩

private def misses (s : Finset ℕ) (q : ℕ) : Prop :=
  ∃ a : ℕ, ∀ d ∈ s, d % q ≠ a % q

-- At least half the residues are available, so one costs at most 2/q of the mass.
private lemma prune (s t Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2*s.card < q) :
    ∃ u ⊆ t, (∀ q ∈ Q, misses (s ∪ u) q) ∧
      mass t - (∑ q ∈ Q, (q : ℝ)⁻¹) * (2 * mass t) ≤ mass u := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨t,Subset.rfl,by simp,by simp⟩
  | @insert q Q hq ih =>
    have h := hQ q (mem_insert_self ..)
    have pos : 0 < q := by omega
    obtain ⟨u,hu,good,hm⟩ := ih fun p hp => hQ p (mem_insert_of_mem hp)
    let A := range q \ s.image (· % q)
    have ca : q ≤ 2*A.card := by
      have a := card_le_card_sdiff_add_card (s := range q) (t := s.image (· % q))
      rw [card_range] at a
      unfold A
      have b : (s.image (· % q)).card ≤ s.card := card_image_le
      omega
    have mt : 0 ≤ mass t := by unfold mass; positivity
    have mu : mass u ≤ mass t :=
      sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => by positivity
    let W := fun a => mass (u.filter fun d => d % q = a)
    have bound : ∑ a ∈ A, W a ≤ ∑ _a ∈ A, (q:ℝ)⁻¹ * (2 * mass t) := by
      calc
        _ ≤ ∑ a ∈ range q, W a :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by unfold W mass; positivity
        _ = mass u := sum_fiberwise_of_maps_to (g := fun d => d % q)
          (fun d _ => mem_range.mpr (Nat.mod_lt d pos)) _
        _ ≤ mass t := mu
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          have c : (q:ℝ) ≤ 2*A.card := by exact_mod_cast ca
          field_simp
          nlinarith
    obtain ⟨a,ha,hw⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) bound
    let v := u.filter fun d => d % q = a
    have sub : u \ v ⊆ u := sdiff_subset
    refine ⟨u \ v,sub.trans hu,?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl | he
      · refine ⟨a,fun d hd => ?_⟩
        rw [Nat.mod_eq_of_lt (mem_range.mp (mem_sdiff.mp ha).1)]
        rcases mem_union.mp hd with hs | hv
        · exact fun e => (mem_sdiff.mp ha).2 (mem_image.mpr ⟨d,hs,e⟩)
        · exact fun e => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨sub hv,e⟩)
      · obtain ⟨b,hb⟩ := good p he
        exact ⟨b,fun d hd => hb d (union_subset_union Subset.rfl sub hd)⟩
    · rw [sum_insert hq]
      have eq : mass (u \ v) = mass u - W a := sum_sdiff_eq_sub (filter_subset _ _)
      rw [eq]
      linarith

-- Average the reciprocal sum of conflicting primes over an arithmetic progression.
-- Each old point conflicts at most once per complete period of length q.
private lemma shift (s : Finset ℕ) (L B M b : ℕ)
    (hb : 100*(s.card+1) ≤ B) (hl : B ≤ L)
    (cop : ∀ q : ℕ, q.Prime → B < q → q.Coprime M) :
    ∃ j ∈ range (L^2), ∃ Q : Finset ℕ, (∀ q ∈ Q, B < q) ∧
      (∑ q ∈ Q, (q:ℝ)⁻¹) ≤ 1/4 ∧
      ∀ q : ℕ, q.Prime → B < q → q ≤ L^6 → q ∉ Q →
        ∀ d ∈ s, d % q ≠ (b + M*j) % q := by
  let R := (L^6 : ℕ).primesLE.filter (B < ·)
  let T := fun (q j : ℕ) => (b + M*j) % q ∈ s.image (· % q)
  let Q := fun j => R.filter fun q => T q j
  have pb : 0 < B := by omega
  have pl : 0 < L := by omega
  have bl : B ≤ L^6 := hl.trans (Nat.le_self_pow (by decide) _)
  have sq : ∑ q ∈ R, (q:ℝ)⁻¹ * (q:ℝ)⁻¹ ≤ (B:ℝ)⁻¹ := by
    have sub : R ⊆ Ico (B+1) (L^6+1) := by
      intro q hq
      simp only [R,mem_filter,Nat.mem_primesLE,mem_Ico] at *
      omega
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    rw [← sum_Ico_add' (fun q : ℕ => (q:ℝ)⁻¹ * (q:ℝ)⁻¹) B (L^6) 1]
    calc
      _ ≤ ∑ i ∈ Ico B (L^6), (-((↑(i+1):ℝ)⁻¹) - -((i:ℝ)⁻¹)) := by
        refine sum_le_sum fun i hi => ?_
        have pi := pb.trans_le (mem_Ico.mp hi).1
        push_cast
        field_simp
        nlinarith
      _ ≤ _ := by
        rw [sum_Ico_sub (fun i : ℕ => -((i:ℝ)⁻¹)) bl]
        linarith [show 0 ≤ ((↑(L^6:ℕ):ℝ)⁻¹) by positivity]
  have lin : ∑ q ∈ R, (q:ℝ)⁻¹ ≤ 1 + 6*(L:ℝ) := by
    have sub : R ⊆ Icc 1 (L^6) := by
      intro q hq
      obtain ⟨a,c⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨by omega,(Nat.mem_primesLE.mp a).1⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    have e := harmonic_le_one_add_log (L^6)
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_pow,Real.log_pow] at e
    norm_num at e
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < L by positivity)]
  have count : ∀ q ∈ R, ((range (L^2)).filter fun j => T q j).card ≤
      s.card * (L^2 / q + 1) := by
    intro q hq
    obtain ⟨a,c⟩ := mem_filter.mp hq
    have co := cop q (Nat.mem_primesLE.mp a).2 c
    calc
      _ ≤ #((s.image (· % q)) ×ˢ range (L^2 / q + 1)) := by
        apply card_le_card_of_injOn (fun j => ((b+M*j)%q,j/q))
        · intro j hj
          obtain ⟨e,f⟩ := mem_filter.mp hj
          exact mem_product.mpr ⟨by simpa [T] using f,
            mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp e).le))⟩
        · intro i _ j _ he
          have eq : i ≡ j [MOD q] := Nat.ModEq.cancel_left_of_coprime co
            (Nat.ModEq.add_left_cancel' b (Prod.mk.inj he).1)
          have e : i/q = j/q := (Prod.mk.inj he).2
          change i%q = j%q at eq
          have z := Nat.div_add_mod i q
          rw [eq,e,Nat.div_add_mod] at z
          exact z.symm
      _ ≤ _ := by rw [card_product,card_range]; exact Nat.mul_le_mul_right _ card_image_le
  have avg : ∑ j ∈ range (L^2), ∑ q ∈ Q j, (q:ℝ)⁻¹ ≤
      ∑ _j ∈ range (L^2), (1:ℝ)/4 := by
    simp only [Q,sum_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ q ∈ R, (s.card:ℝ) * ((L:ℝ)^2 * ((q:ℝ)⁻¹ * (q:ℝ)⁻¹) + (q:ℝ)⁻¹) := by
        refine sum_le_sum fun q hq => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        have a := Nat.cast_le (α := ℝ) |>.mpr (count q hq)
        rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at a
        have e : (↑(L^2 / q : ℕ) : ℝ) ≤ (L:ℝ)^2 / q := by
          rw [← Nat.cast_pow]
          exact Nat.cast_div_le
        refine (mul_le_mul_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_left
          (add_le_add_left e _) (by positivity))) (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans ?_
        rw [div_eq_mul_inv]
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
        have x : 100*((s.card:ℝ)+1) ≤ B := by exact_mod_cast hb
        have y : (B:ℝ) ≤ L := by exact_mod_cast hl
        have u : (s.card:ℝ) * (B:ℝ)⁻¹ ≤ 1/100 := by
          rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
          linarith
        have v : (s.card:ℝ) * (1+6*(L:ℝ)) ≤ (L:ℝ)^2/10 := by
          nlinarith [mul_le_mul_of_nonneg_right (x.trans y) (show (0:ℝ) ≤ L by positivity)]
        grw [sq,lin]
        nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ (L:ℝ)^2 by positivity)]
  obtain ⟨j,hj,e⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity)) avg
  refine ⟨j,hj,Q j,fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2,e,?_⟩
  intro q hp hc he hn d hd eq
  apply hn
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨he,hp⟩,hc⟩,
    by simpa [T] using (show (b+M*j)%q ∈ s.image (· % q) from mem_image.mpr ⟨d,hd,eq⟩)⟩

private def adm (s : Finset ℕ) : Prop :=
  (∀ d ∈ s, 0 < d) ∧ ∀ q : ℕ, q.Prime → misses s q

-- CRT handles the small primes. For the remaining primes up to L^6,
-- the reflected primes miss n+k, and we prune only when s occupies it.
private lemma extendSmall (s : Finset ℕ) (hs : adm s) :
    ∃ u : Finset ℕ, Disjoint s u ∧ adm (s ∪ u) ∧ 1/400 ≤ mass u := by
  let B := 100*(s.card+1)
  let M := ∏ q ∈ B.primesLE, q
  let L := B + M + s.sup id + 1
  have hb : 100 ≤ B := by unfold B; omega
  have hl : B ≤ L := by unfold L; omega
  have ml : M ≤ L := by unfold L; omega
  have sl : ∀ d ∈ s, d < L := by
    intro d hd
    have : d ≤ s.sup id := le_sup (f := id) hd
    unfold L
    omega
  obtain ⟨n,t,ht,ht'⟩ := block L (by omega)
  have cop : ∀ q : ℕ, q.Prime → B < q → q.Coprime M := by
    intro q hq e
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    obtain ⟨a,c⟩ := Nat.mem_primesLE.mp hp
    exact (Nat.coprime_primes hq c).mpr (by omega)
  have small : ∀ q ∈ B.primesLE, ∃ r : ℕ, ∀ d ∈ s, d % q ≠ (n+r) % q := by
    intro q hq
    have pp := (Nat.mem_primesLE.mp hq).2
    obtain ⟨a,ha⟩ := hs.2 q pp
    refine ⟨a+q-n%q,fun d hd => ?_⟩
    have eq : (n + (a+q-n%q)) % q = a % q := by
      rw [← Nat.mod_add_mod,show n%q+(a+q-n%q) = a+q by
        have := Nat.mod_lt n pp.pos
        omega,Nat.add_mod_right]
    rw [eq]
    exact ha d hd
  choose! a ha using small
  have nz : ∀ q ∈ B.primesLE, q ≠ 0 := fun q hq => (Nat.mem_primesLE.mp hq).2.ne_zero
  have pair : Set.Pairwise (↑B.primesLE : Set ℕ) (fun x y => Nat.Coprime x y) := by
    intro x hx y hy e
    exact (Nat.coprime_primes (Nat.mem_primesLE.mp hx).2 (Nat.mem_primesLE.mp hy).2).mpr e
  let r := Nat.chineseRemainderOfFinset a id B.primesLE nz pair
  have hr : r.val < M := Nat.chineseRemainderOfFinset_lt_prod a id nz pair
  obtain ⟨j,hj,Q,hQ,cost,free⟩ := shift s L B M (n+r.val) le_rfl hl cop
  let k := r.val + M*j
  have hk : k ≤ L^3 := by
    have e := Nat.mul_le_mul ml (show j+1 ≤ L^2 from mem_range.mp hj)
    unfold k
    rw [Nat.mul_add,Nat.mul_one,← pow_succ'] at e
    change M*j + M ≤ L^3 at e
    omega
  have l3 : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have l5 : L^3 ≤ L^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have l6 : L^5 + L^5 < L^6 := by
    rw [pow_succ]
    nlinarith [show 0 < L^5 by positivity]
  let v := t.image (· + k)
  have vm : 1/200 ≤ mass v := by
    have e : mass t ≤ 2 * mass v := by
      unfold mass v
      rw [sum_image (by intro x _ y _ he; exact Nat.add_right_cancel he),mul_sum]
      refine sum_le_sum fun d hd => ?_
      have i := (ht' d hd).1
      have pd : 0 < d := by omega
      have kd : (k:ℝ) ≤ d := by exact_mod_cast hk.trans i.le
      push_cast
      field_simp
      linarith
    linarith
  obtain ⟨u,hu,good,um⟩ := prune s v Q (fun q hq => by
    have := hQ q hq
    unfold B at this
    omega)
  have bounds : ∀ d ∈ u, L ≤ d ∧ d < L^6 := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu hd)
    obtain ⟨e,f,_⟩ := ht' x hx
    omega
  refine ⟨u,disjoint_left.mpr (fun d ds du => (sl d ds).not_ge (bounds d du).1),
    ⟨?_,?_⟩,?_⟩
  · intro d hd
    rcases mem_union.mp hd with e | e
    · exact hs.1 d e
    · exact lt_of_lt_of_le (by omega) (bounds d e).1
  · intro q pq
    by_cases big : L^6 < q
    · refine ⟨L^6,fun d hd => ?_⟩
      have e : d < L^6 := by
        rcases mem_union.mp hd with a' | a'
        · have := sl d a'
          omega
        · exact (bounds d a').2
      rw [Nat.mod_eq_of_lt (e.trans big),Nat.mod_eq_of_lt big]
      exact e.ne
    by_cases bad : q ∈ Q
    · exact good q bad
    refine ⟨n+k,fun d hd => ?_⟩
    rcases mem_union.mp hd with ds | du
    · by_cases e : B < q
      · rw [show n+k = n+r.val+M*j by unfold k; omega]
        exact free q pq e (by omega) bad d ds
      have hq := Nat.mem_primesLE.mpr ⟨le_of_not_gt e,pq⟩
      have dv : q ∣ M := dvd_prod_of_mem id hq
      have eq : n+k ≡ n+a q [MOD q] := by
        have z : M*j ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv _)
        simpa only [k,add_zero] using (((show r.val ≡ a q [MOD q] from r.property q hq).add z).add_left n)
      exact fun f => ha q hq d ds (f.trans eq)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu du)
      obtain ⟨_,_,p,pp,hp,ep⟩ := ht' x hx
      have co := (Nat.coprime_primes pq pp).mpr (by omega)
      intro eq
      have z : 0 + (x+k) ≡ p + (x+k) [MOD q] := by
        rw [zero_add,← add_assoc p x k,ep]
        exact eq
      exact (pq.coprime_iff_not_dvd.mp co) (Nat.modEq_zero_iff_dvd.mp
        (Nat.ModEq.add_right_cancel' (x+k) z).symm)
  · nlinarith [mul_le_mul_of_nonneg_right cost (show 0 ≤ mass v by linarith)]

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1.H1 := by
  intro s hs
  have build : ∀ m : ℕ, ∃ t : Finset ℕ, Disjoint s t ∧ adm (s ∪ t) ∧
      (m:ℝ)/400 ≤ mass t := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅,by simp,?_,by simp [mass]⟩
      rw [union_empty]
      exact hs
    | succ m ih =>
      obtain ⟨t,st,a,b⟩ := ih
      obtain ⟨u,h,c,d⟩ := extendSmall (s ∪ t) a
      obtain ⟨su,tu⟩ := disjoint_union_left.mp h
      refine ⟨t ∪ u,disjoint_union_right.mpr ⟨st,su⟩,by rwa [← union_assoc],?_⟩
      unfold mass at *
      rw [sum_union tu,Nat.cast_succ]
      linarith
  obtain ⟨t,h,a,b⟩ := build 400
  refine ⟨t,h,a,?_⟩
  have e : (1:ℝ) ≤ mass t := by norm_num at b; exact b
  apply Rat.cast_le (K := ℝ) |>.mp
  simpa only [Rat.cast_one,Rat.cast_sum,Rat.cast_inv,Rat.cast_div,Rat.cast_natCast,one_div,mass] using e
