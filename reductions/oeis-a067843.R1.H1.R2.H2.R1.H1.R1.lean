import OMAReductions.R_oeis_a067843_R1_H1_R2_H2_R1

-- Reduction oeis-a067843.R1.H1.R2.H2.R1.H1.R1 of step oeis-a067843.R1.H1.R2.H2.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a067843_R1_H1_R2_H2_R1_H1_R1

-- The Euler comparison adapts half_certificate and the residue exclusion.
-- Credit: @para1lel, building on @ordinarybob (#141272), @jiyongparkphysics
-- (#249145), @Aeronix-Liu (#221307), and @MarvinRem (#111625).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ad4697d61a9675493aed53de74028e88f27709bf/reductions/oeis-a067843.R1.H1.R1.H2.R1.lean
-- Totient product identity by @MBimrose.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a067843.R1.H1.R2.lean#L279-L297 (via LTS Wiki)

/-!
For S the prime support of a solution, p,r in S implies p does not divide r−1.
Split only on whether 5 belongs to S. In each branch choose a list P of
mutually compatible small primes. Discard all candidates q below D with
gcd(q−1, product P) > 1. Each discarded q in S forces some p in P to be
absent from S. The product of (q−1)/q over ALL possible neighbors of p
is at least (p−1)/p, so one missing p pays for every such q. Neighbor
sets may overlap. The remaining cardinality comparison uses the cutoff D.
The two lists have 285 and 72 pivots, with D = 636005 and 240005.

This excludes all supports through 32768 and yields a decimal bound by
ordering prime factors on their possible residues modulo 30. Remove the
largest prime p. The remaining product M gives d = 2φ(M)−M and
d(p−1) = M−3, so there is just one possible p. Split at d = 1.
-/

open Finset

/-- Unit defect. This restricts the equation of OEIS A050474 to squarefree
prefixes M with all factors 5 modulo 6 and tests only the candidate M−2. -/
def H1 : Prop :=
  let limit := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun r next m => next (m * (2*m*(r+1))))
  ∀ M : ℕ, 3 < M → Squarefree M → (∀ r ∈ M.primeFactors, r%6=5) →
    32768 ≤ M.primeFactors.card → Even M.primeFactors.card →
    M+1 = 2*M.totient →
    let p := M-2
    p%6=5 → (∀ r ∈ M.primeFactors, r < p) →
    (M*p)%24=11 → 10^160256 ≤ M*p → M*p ≤ limit (M.primeFactors.card+1) 1 →
    ¬ p.Prime

/-- Larger defect. The quotient is uniquely prescribed by M. Only divisors
of M−3 congruent to 1 modulo 6 and at least 7 need to be tested. -/
def H2 : Prop :=
  let limit := Nat.rec (motive := fun _ => ℕ → ℕ) id (fun r next m => next (m * (2*m*(r+1))))
  ∀ M : ℕ, 3 < M → Squarefree M → (∀ r ∈ M.primeFactors, r%6=5) →
    32768 ≤ M.primeFactors.card → Even M.primeFactors.card →
    let d := 2*M.totient-M
    7 ≤ d → d%6=1 → d ∣ M-3 →
    let p := (M-3)/d+1
    p%6=5 → (∀ r ∈ M.primeFactors, r < p) →
    (M*p)%24=11 → 10^160256 ≤ M*p → M*p ≤ limit (M.primeFactors.card+1) 1 →
    ¬ p.Prime

namespace Charge

/-- Products over a cover can be bounded without disjointness. -/
theorem cover (M E : Finset ℕ) (B : ℕ → Finset ℕ) (w : ℕ → ℚ)
    (pos : ∀ q ∈ E, 0 ≤ w q ∧ w q ≤ 1)
    (valid : ∀ p ∈ M, ∀ q ∈ B p, 0 ≤ w q ∧ w q ≤ 1)
    (bound : ∀ p ∈ M, 0 ≤ w p ∧ w p ≤ ∏ q ∈ B p, w q)
    (incl : ∀ q ∈ E, ∃ p ∈ M, q ∈ B p) :
    ∏ p ∈ M, w p ≤ ∏ q ∈ E, w q := by
  induction M using Finset.induction_on generalizing E with
  | empty =>
    have emp : E = ∅ := eq_empty_of_forall_notMem fun q hq => by
      simpa using incl q hq
    rw [emp]
  | @insert p M hp ih =>
    -- Assign E ∩ B p to p, leaving only E \ B p for the other blocks.
    have remaining : ∀ q ∈ E \ B p, ∃ r ∈ M, q ∈ B r := by
      intro q hq
      obtain ⟨mem, out⟩ := mem_sdiff.mp hq
      obtain ⟨r, hr, hqr⟩ := incl q mem
      rcases mem_insert.mp hr with rfl | hr
      · exact (out hqr).elim
      · exact ⟨r, hr, hqr⟩
    have right : ∏ r ∈ M, w r ≤ ∏ q ∈ E \ B p, w q :=
      ih _ (fun q hq => pos q (mem_sdiff.mp hq).1)
        (fun r hr => valid r (mem_insert_of_mem hr))
        (fun r hr => bound r (mem_insert_of_mem hr)) remaining
    have vb := valid p (mem_insert_self _ _)
    have left : w p ≤ ∏ q ∈ E ∩ B p, w q :=
      (bound p (mem_insert_self _ _)).2.trans
        (prod_le_prod_of_subset_of_le_one inter_subset_right
          (fun q hq => (vb q hq).1) (fun q hq _ => (vb q hq).2))
    rw [prod_insert hp, mul_comm]
    calc
      _ ≤ (∏ r ∈ E \ B p, w r) * ∏ q ∈ E ∩ B p, w q :=
        mul_le_mul right left (bound p (mem_insert_self _ _)).1
          (prod_nonneg fun q hq => (pos q (mem_sdiff.mp hq).1).1)
      _ = ∏ q ∈ E, w q := by rw [← prod_union (disjoint_sdiff_inter E (B p)), sdiff_union_inter]

/-- A discarded prime forces an absent pivot and lies in its progression. -/
theorem linked {N D : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (P : List ℕ) (hp : ∀ p ∈ P, 5 ≤ p ∧ p%6=5 ∧ p.Prime)
    (allowed : ℕ → Bool) (ha : ∀ q ∈ N.primeFactors, allowed q = true)
    {q : ℕ} (hq : q ∈ N.primeFactors) (lt : q < D) (bad : Nat.gcd (q-1) P.prod ≠ 1) :
    ∃ p ∈ P.toFinset \ N.primeFactors,
      q ∈ (((List.range (D / (6*p) + 1)).map (fun i => (6*i+2)*p+1)).filter allowed).toFinset := by
  obtain ⟨p, prime, div⟩ := Nat.exists_prime_and_dvd bad
  have pmem : p ∈ P := mem_list_primes_of_dvd_prod prime.prime
    (fun r h => (hp r h).2.2.prime) (div.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨low, pres, _⟩ := hp p pmem
  have pred : p ∣ q-1 := div.trans (Nat.gcd_dvd_left _ _)
  have miss : p ∉ N.primeFactors := by
    intro mem
    have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at dt
    have dn := Nat.dvd_of_mem_primeFactors mem
    rw [he] at dn
    have d3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (pred.trans dt) 2)).mp dn
    have := Nat.le_of_dvd (by decide : 0 < 3) d3
    omega
  refine ⟨p, mem_sdiff.mpr ⟨List.mem_toFinset.mpr pmem, miss⟩, ?_⟩
  obtain ⟨t, deq⟩ := pred
  have qres := hr q hq
  have four : (q-1)%6 = 4 := by omega
  rw [deq, Nat.mul_mod, pres] at four
  have repr : (6*(t/6)+2)*p+1 = q := by
    rw [show 6*(t/6)+2 = t by omega, mul_comm, ← deq]
    omega
  have idx : t/6 ≤ D/(6*p) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 6*p)).mpr
    nlinarith
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨t/6, List.mem_range.mpr (by omega), repr⟩, ha q hq⟩)

/-- Account separately for the omitted pivots and the ordinary missing terms. -/
theorem half_certificate {number slack : ℕ} (D : ℕ) (hD : 1 < D) (initial : Finset ℕ) (positive : 0 < number)
    (small : ∀ divisor ∈ initial, 1 < divisor ∧ divisor ≤ D)
    (P : Finset ℕ) (B : ℕ → Finset ℕ) (sub : P ⊆ initial)
    (blocks : ∀ p ∈ P, (∀ q ∈ B p, 1 < q) ∧
      1 - (p : ℚ)⁻¹ ≤ ∏ q ∈ B p, (1 - (q : ℚ)⁻¹))
    (outside : ∀ q ∈ number.primeFactors, q ∉ initial → q < D →
      ∃ p ∈ P \ number.primeFactors, q ∈ B p)
    (size : number.primeFactors.card + P.card ≤ initial.card + slack)
    (certificate : (∏ divisor ∈ initial, divisor) * D ^ slack <
      2 * (∏ divisor ∈ initial, (divisor - 1)) * (D-1:ℕ) ^ slack) : number < 2 * number.totient := by
  let weight := fun divisor : ℕ => 1 - (divisor : ℚ)⁻¹
  let cutoff : ℚ := weight D
  have hD' : (1:ℚ) < D := by exact_mod_cast hD
  have hd : 0 < D := by omega
  have cutpos : 0 ≤ cutoff := by
    dsimp [cutoff,weight]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hD'.le)
  have cutle : cutoff ≤ 1 := sub_le_self _ (by positivity)
  have cross : (∏ divisor ∈ initial, weight divisor) * (∏ divisor ∈ initial, (divisor : ℚ)) =
      ∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro divisor belongs
    have h := (small divisor belongs).1
    dsimp [weight]; rw [Nat.cast_sub h.le, Nat.cast_one, sub_mul, one_mul,
      inv_mul_cancel₀ (by exact_mod_cast (show divisor ≠ 0 by omega) : (divisor : ℚ) ≠ 0)]
  have converted : (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack <
      2 * (∏ divisor ∈ initial, ((divisor - 1 : ℕ) : ℚ)) * (D-1:ℕ) ^ slack := by
    simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr certificate
  have exactLower : 1 / 2 < (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack := by
    have positiveProd : (0 : ℚ) < ∏ divisor ∈ initial, (divisor : ℚ) := prod_pos fun divisor belongs => by
      exact_mod_cast Nat.zero_lt_of_lt (small divisor belongs).1
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack by positivity)).mp
    have regroup : ((∏ divisor ∈ initial, weight divisor) * cutoff ^ slack) * ((∏ divisor ∈ initial, (divisor : ℚ)) * D ^ slack) =
        ((∏ divisor ∈ initial, weight divisor) * ∏ divisor ∈ initial, (divisor : ℚ)) * (cutoff ^ slack * D ^ slack) := by ring
    have hmul : cutoff * D = ((D-1:ℕ):ℚ) := by
      dsimp [cutoff,weight]
      rw [Nat.cast_sub hD.le,Nat.cast_one,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
    rw [regroup, cross, ← mul_pow, hmul]
    linarith only [converted]
  have mono {first second : ℕ} (above : 0 < first) (ordered : first ≤ second) : weight first ≤ weight second := by
    dsimp [weight]; apply sub_le_sub_left
    simpa [one_div] using one_div_le_one_div_of_le (by exact_mod_cast above : 0 < (first : ℚ))
      (by exact_mod_cast ordered : (first : ℚ) ≤ second)
  have nonneg {divisor : ℕ} (pos : 0 < divisor) : 0 ≤ weight divisor := by
    simpa [weight] using mono (by decide : 0 < 1) pos
  let S := number.primeFactors
  let M := P \ S
  let U := (initial \ S) \ M
  let F := S \ initial
  let E := F.filter fun q => q < D
  have sm : M ⊆ initial \ S := sdiff_subset_sdiff sub (Subset.refl _)
  have cut : (initial \ S) ∩ M = M := inter_eq_right.mpr sm
  have su : U ⊆ initial := sdiff_subset.trans sdiff_subset
  have sizeU : F.card ≤ U.card + slack := by
    have left := card_sdiff_add_card_inter initial S
    have right := card_sdiff_add_card_inter S initial
    have mid := card_sdiff_add_card_inter (initial \ S) M
    rw [inter_comm] at right
    rw [cut] at mid
    have mle : M.card ≤ P.card := card_le_card sdiff_subset
    change S.card + P.card ≤ initial.card + slack at size
    unfold F U
    omega
  have weightLe (p : ℕ) : weight p ≤ 1 := sub_le_self _ (by positivity)
  have paid : (∏ p ∈ M, weight p) ≤ ∏ q ∈ E, weight q := by
    apply cover M E B weight
    · intro q hq
      have h := (mem_sdiff.mp (mem_filter.mp hq).1).1
      exact ⟨nonneg (Nat.pos_of_mem_primeFactors h), weightLe q⟩
    · intro p hp q hq
      exact ⟨nonneg (Nat.zero_lt_of_lt ((blocks p (mem_sdiff.mp hp).1).1 q hq)), weightLe q⟩
    · intro p hp
      have h := (mem_sdiff.mp hp).1
      exact ⟨nonneg (Nat.zero_lt_of_lt (small p (sub h)).1), (blocks p h).2⟩
    · intro q hq
      obtain ⟨a,b⟩ := mem_filter.mp hq
      exact outside q (mem_sdiff.mp a).1 (mem_sdiff.mp a).2 b
  have missingBound : (∏ q ∈ U, weight q) ≤ cutoff ^ U.card := by
    calc
      _ ≤ ∏ _q ∈ U, cutoff := by
        apply prod_le_prod
        · intro q h; exact nonneg (Nat.zero_lt_of_lt (small q (su h)).1)
        · intro q h
          obtain ⟨gt, bound⟩ := small q (su h)
          exact mono (Nat.zero_lt_of_lt gt) bound
      _ = _ := by simp
  have ordinary : (∏ q ∈ U, weight q) * cutoff ^ slack ≤
      ∏ q ∈ F \ E, weight q := calc
    _ ≤ cutoff ^ U.card * cutoff ^ slack :=
      mul_le_mul_of_nonneg_right missingBound (pow_nonneg cutpos slack)
    _ = cutoff ^ (U.card + slack) := by rw [pow_add]
    _ ≤ cutoff ^ (F \ E).card :=
      pow_le_pow_of_le_one cutpos cutle ((card_le_card sdiff_subset).trans sizeU)
    _ = ∏ _q ∈ F \ E, cutoff := by simp
    _ ≤ _ := by
      apply prod_le_prod (fun _ _ => cutpos)
      intro q hq
      apply mono hd
      exact le_of_not_gt fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,h⟩)
  have lowerDiff : (∏ q ∈ initial \ S, weight q) * cutoff ^ slack ≤
      ∏ q ∈ F, weight q := by
    have cutE : F ∩ E = E := inter_eq_right.mpr (filter_subset _ _)
    rw [← prod_inter_mul_prod_sdiff (initial \ S) M, cut, mul_assoc,
        ← prod_inter_mul_prod_sdiff F E, cutE]
    exact mul_le_mul paid ordinary (mul_nonneg (prod_nonneg fun q h =>
      nonneg (Nat.zero_lt_of_lt (small q (su h)).1)) (pow_nonneg cutpos _))
      (prod_nonneg fun q h =>
        nonneg (Nat.pos_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1))
  have lower : (∏ divisor ∈ initial, weight divisor) * cutoff ^ slack ≤ ∏ divisor ∈ number.primeFactors, weight divisor := by
    rw [← prod_inter_mul_prod_sdiff initial number.primeFactors, ← prod_inter_mul_prod_sdiff number.primeFactors initial,
      inter_comm number.primeFactors initial, mul_assoc]
    exact mul_le_mul_of_nonneg_left lowerDiff (prod_nonneg fun divisor mem =>
      nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp mem).2))
  have product := exactLower.trans_le lower
  have formula := Nat.totient_eq_mul_prod_factors number
  change (number.totient : ℚ) = number * ∏ divisor ∈ number.primeFactors, weight divisor at formula
  have multiplied := mul_lt_mul_of_pos_left product (by exact_mod_cast positive : (0 : ℚ) < number)
  exact_mod_cast (show (number : ℚ) < 2 * number.totient by linarith only [formula, multiplied])

theorem single {p : ℕ} (hp : 1 < p) (L : List ℕ) (hn : L.Nodup)
    (hl : ∀ q ∈ L.toFinset, 1 < q)
    (bound : (p-1)*L.prod ≤ p*(L.map (fun q => q-1)).prod) :
    1 - (p : ℚ)⁻¹ ≤ ∏ q ∈ L.toFinset, (1 - (q : ℚ)⁻¹) := by
  let s := L.toFinset
  have int : (p-1)*(∏ q ∈ s, q) ≤ p*∏ q ∈ s, (q-1) := by
    unfold s
    rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact bound
  have rat : ((p-1 : ℕ) : ℚ)*(∏ q ∈ s, (q:ℚ)) ≤
      (p:ℚ)*∏ q ∈ s, ((q-1 : ℕ) : ℚ) := by
    simpa only [Nat.cast_prod,Nat.cast_mul] using (Nat.cast_le (α := ℚ)).mpr int
  have tr (q : ℕ) (hq : 1 < q) : (1 - (q:ℚ)⁻¹)*q = ((q-1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hq.le, Nat.cast_one, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
  have scale : 0 < (p:ℚ)*(∏ q ∈ s, (q:ℚ)) :=
    mul_pos (by positivity) (prod_pos fun q hq => by
      exact_mod_cast Nat.zero_lt_of_lt (hl q hq))
  apply (mul_le_mul_iff_left₀ scale).mp
  rw [← mul_assoc, tr p hp, mul_left_comm (∏ q ∈ L.toFinset, (1 - (q : ℚ)⁻¹))]
  change _ ≤ (p:ℚ)*((∏ q ∈ s, (1 - (q : ℚ)⁻¹)) * ∏ q ∈ s, (q:ℚ))
  rw [← prod_mul_distrib, prod_congr (s₂ := s) (g := fun q => ((q-1 : ℕ) : ℚ)) rfl (fun q hq => tr q (hl q hq))]
  exact rat

/-- Certificate format for the sieve, with a separate check for each pivot. -/
theorem supported {N : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (D k slack : ℕ) (P : List ℕ) (allowed : ℕ → Bool)
    (ha : ∀ q ∈ N.primeFactors, allowed q = true)
    (rem : D%6=5)
    (size : 32768 + P.length ≤ k+slack)
    (good : P.all (fun p => decide (5 ≤ p ∧ p%6=5 ∧ p.minFac = p ∧ p < D) &&
        allowed p && Nat.gcd (p-1) P.prod == 1) = true)
    (hc : P.all (fun p =>
      let r := ((List.range (D/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter allowed
      decide ((p-1)*r.prod ≤ p*(r.map (fun q => q-1)).prod)) = true)
    (num : ∀ l : List ℕ, l = ((List.range (D/6)).map (fun i => 6*i+5)).filter (fun p =>
             allowed p && Nat.gcd (p-1) P.prod == 1) →
           l.length = k ∧ l.prod*D^slack < 2*(l.map (fun q => q-1)).prod*(D-1)^slack) :
    32769 ≤ N.primeFactors.card := by
  let l := ((List.range (D/6)).map (fun i => 6*i+5)).filter (fun p =>
    allowed p && Nat.gcd (p-1) P.prod == 1)
  have num := num l rfl
  let r := fun p : ℕ => ((List.range (D/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter allowed
  have inj : Function.Injective (fun i : ℕ => 6*i+5) := by
    intro x y heq; dsimp at heq; omega
  have nd : l.Nodup := (List.nodup_range.map inj).filter _
  have small (q : ℕ) (hq : q ∈ l.toFinset) : 1 < q ∧ q ≤ D := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    omega
  have mem (q : ℕ) (h1 : q%6=5) (lt : q < D) (ok : allowed q = true)
      (g : Nat.gcd (q-1) P.prod = 1) : q ∈ l.toFinset := by
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ?_, by simp [ok,g]⟩)
    exact ⟨q/6,List.mem_range.mpr (by omega),by omega⟩
  have facts (p : ℕ) (hp : p ∈ P) : (5 ≤ p ∧ p%6=5 ∧ p.minFac = p ∧ p < D) ∧
      allowed p = true ∧ Nat.gcd (p-1) P.prod = 1 := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using
      List.all_eq_true.mp good p hp
  have piv : P.toFinset ⊆ l.toFinset := by
    intro p hp
    obtain ⟨⟨_,u,_,v⟩,w,x⟩ := facts p (List.mem_toFinset.mp hp)
    exact mem p u v w x
  have hs (p : ℕ) (hp : p ∈ P) : 5 ≤ p ∧ p%6=5 ∧ p.Prime := by
    obtain ⟨⟨a,b,c,_⟩,_⟩ := facts p hp
    exact ⟨a,b,Nat.prime_def_minFac.mpr ⟨by omega,c⟩⟩
  have charge (p : ℕ) (hp : p ∈ P.toFinset) : (∀ q ∈ (r p).toFinset, 1 < q) ∧
      1 - (p : ℚ)⁻¹ ≤ ∏ q ∈ (r p).toFinset, (1 - (q : ℚ)⁻¹) := by
    have hh := List.mem_toFinset.mp hp
    have hp5 := (hs p hh).1
    have right (q : ℕ) (hq : q ∈ (r p).toFinset) : 1 < q := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
      exact Nat.lt_add_of_pos_left (by positivity)
    have one : Function.Injective (fun i : ℕ => (6*i+2)*p+1) := by
      intro i j e
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (Nat.add_right_cancel e)
      omega
    refine ⟨right,single (by omega) (r p) ((List.nodup_range.map one).filter _) right ?_⟩
    exact of_decide_eq_true (List.all_eq_true.mp hc p hh)
  have miss (q : ℕ) (hq : q ∈ N.primeFactors) (notmem : q ∉ l.toFinset) (lt : q < D) :
      ∃ p ∈ P.toFinset \ N.primeFactors, q ∈ (r p).toFinset :=
    linked he hr P hs allowed ha hq lt fun g => notmem (mem q (hr q hq) lt (ha q hq) g)
  have cert : (∏ q ∈ l.toFinset, q)*D^slack < 2*(∏ q ∈ l.toFinset, (q-1))*(D-1)^slack := by
    rw [List.prod_toFinset _ nd, List.prod_toFinset _ nd, List.map_id']
    exact num.2
  by_contra! h
  have bound : N.primeFactors.card + P.toFinset.card ≤ l.toFinset.card + slack := by
    have hlen : l.length = k := num.1
    rw [List.toFinset_card_of_nodup nd, hlen]
    exact (Nat.add_le_add (show N.primeFactors.card ≤ 32768 by omega) (List.toFinset_card_le P)).trans size
  have := half_certificate D (by omega) l.toFinset (by omega : 0 < N) small
    P.toFinset (fun p => (r p).toFinset) piv charge miss bound cert
  omega

/-- Combine rational lower bounds from adjacent intervals. -/
theorem merge (f : ℕ → Bool) (a b c k m x y u v r n j z w : ℕ)
    (er : r = a+b) (en : n = b+c) (ej : j = k+m) (ez : z = x*u) (ew : w = y*v)
    (h1 : ∀ l : List ℕ, l = ((List.range' a b).map (fun i => 6*i+5)).filter f →
          l.length = k ∧ l.prod*x ≤ (l.map (fun q => q-1)).prod*y)
    (h2 : ∀ l : List ℕ, l = ((List.range' r c).map (fun i => 6*i+5)).filter f →
          l.length = m ∧ l.prod*u ≤ (l.map (fun q => q-1)).prod*v) :
    ∀ l : List ℕ, l = ((List.range' a n).map (fun i => 6*i+5)).filter f →
    l.length = j ∧ l.prod*z ≤ (l.map (fun q => q-1)).prod*w := by
  subst r n j z w
  intro l he
  subst l
  have h1 := h1 _ rfl
  have h2 := h2 _ rfl
  rw [← List.range'_append_1, List.map_append, List.filter_append, List.length_append,
    List.prod_append, List.map_append, List.prod_append]
  refine ⟨congrArg₂ Nat.add h1.1 h2.1, ?_⟩
  rw [mul_mul_mul_comm _ _ x u, mul_mul_mul_comm _ _ y v]
  exact Nat.mul_le_mul h1.2 h2.2

theorem finish (f : ℕ → Bool) (D k slack x y n : ℕ) (en : n = D/6)
    (h : ∀ l : List ℕ, l = ((List.range' 0 n).map (fun i => 6*i+5)).filter f →
         l.length = k ∧ l.prod*x ≤ (l.map (fun q => q-1)).prod*y)
    (arith : y*D^slack < 2*x*(D-1)^slack) :
    ∀ l : List ℕ, l = ((List.range (D/6)).map (fun i => 6*i+5)).filter f →
    l.length = k ∧ l.prod*D^slack < 2*(l.map (fun q => q-1)).prod*(D-1)^slack := by
  subst n
  intro l hl
  rw [List.range_eq_range'] at hl
  have h := h l hl
  refine ⟨h.1, ?_⟩
  let P := (l.map (fun q => q-1)).prod
  have pos : 0 < P := by
    apply List.prod_pos
    intro a ha
    rw [hl] at ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    omega
  have step : x * (l.prod*D^slack) < x * (2*P*(D-1)^slack) := by
    calc
      _ = (l.prod*x)*D^slack := by ac_rfl
      _ ≤ (P*y)*D^slack := Nat.mul_le_mul_right _ h.2
      _ = P*(y*D^slack) := mul_assoc _ _ _
      _ < P*(2*x*(D-1)^slack) := Nat.mul_lt_mul_of_pos_left arith pos
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left step

-- Each piece proves a rounded-down rational bound by integer arithmetic.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_0 :
    ∀ l : List ℕ, l = ((List.range' 0 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 2335 ∧ l.prod*53657826285958 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_1 :
    ∀ l : List ℕ, l = ((List.range' 16000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 2108 ∧ l.prod*98486435532056 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_2 :
    ∀ l : List ℕ, l = ((List.range' 32000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1983 ∧ l.prod*99164926984320 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_3 :
    ∀ l : List ℕ, l = ((List.range' 48000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1947 ∧ l.prod*99418653499092 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_4 :
    ∀ l : List ℕ, l = ((List.range' 64000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1902 ∧ l.prod*99557916117003 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_5 :
    ∀ l : List ℕ, l = ((List.range' 80000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1921 ∧ l.prod*99635989884838 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece5_6 :
    ∀ l : List ℕ, l = ((List.range' 96000 10000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 1191 ∧ l.prod*99803473862314 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem certp5 :
    ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).all (fun p =>
      let r := ((List.range (636005/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1))
      decide ((p-1)*r.prod ≤ p*(r.map (fun q => q-1)).prod)) = true := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem cert5 :
    ∀ l : List ℕ, l = ((List.range (636005/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1) →
    l.length = 13387 ∧ l.prod*636005^19774 < 2*(l.map (fun q => q-1)).prod*(636005-1)^19774 := by
  let f := fun p : ℕ => (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p && Nat.gcd (p-1) ([17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533] : List ℕ).prod == 1
  exact finish f 636005 13387 19774 51579029178067207227446668544922086090503552810068984701382893828431620238869821372253229720043520 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 106000 rfl
       (merge f 0 96000 10000 12196 1191 516805950554628502566065471320501093726838270188294635620884589934502038361827655680 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 99803473862314 100000000000000 96000 106000 13387 51579029178067207227446668544922086090503552810068984701382893828431620238869821372253229720043520 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 80000 16000 10275 1921 5186940493610460875545406500904554641189479742982003809890162306703360 10000000000000000000000000000000000000000000000000000000000000000000000 99635989884838 100000000000000 80000 96000 12196 516805950554628502566065471320501093726838270188294635620884589934502038361827655680 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 64000 16000 8373 1902 52099729443057408227783319269451390853800702888505221120 100000000000000000000000000000000000000000000000000000000 99557916117003 100000000000000 64000 80000 10275 5186940493610460875545406500904554641189479742982003809890162306703360 10000000000000000000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 48000 16000 6426 1947 524043804752729225029172190566611115919360 1000000000000000000000000000000000000000000 99418653499092 100000000000000 48000 64000 8373 52099729443057408227783319269451390853800702888505221120 100000000000000000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 32000 16000 4443 1983 5284568049302262402131669648 10000000000000000000000000000 99164926984320 100000000000000 32000 48000 6426 524043804752729225029172190566611115919360 1000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 16000 16000 2335 2108 53657826285958 100000000000000 98486435532056 100000000000000 16000 32000 4443 5284568049302262402131669648 10000000000000000000000000000 rfl rfl rfl rfl rfl
        piece5_0 piece5_1) piece5_2) piece5_3) piece5_4) piece5_5) piece5_6) (by decide +kernel)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece0_0 :
    ∀ l : List ℕ, l = ((List.range' 0 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 2956 ∧ l.prod*57305053144887 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece0_1 :
    ∀ l : List ℕ, l = ((List.range' 16000 16000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 2621 ∧ l.prod*98122222342548 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem piece0_2 :
    ∀ l : List ℕ, l = ((List.range' 32000 8000).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 1259 ∧ l.prod*99415440292927 ≤ (l.map (fun q => q-1)).prod*100000000000000 := by
  intro l he
  subst l
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem certp0 :
    ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).all (fun p =>
      let r := ((List.range (240005/(6*p)+1)).map (fun i => (6*i+2)*p+1)).filter (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1))
      decide ((p-1)*r.prod ≤ p*(r.map (fun q => q-1)).prod)) = true := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem cert0 :
    ∀ l : List ℕ, l = ((List.range (240005/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1) →
    l.length = 6836 ∧ l.prod*240005^26771 < 2*(l.map (fun q => q-1)).prod*(240005-1)^26771 := by
  let f := fun p : ℕ => (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p && Nat.gcd (p-1) ([11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553] : List ℕ).prod == 1
  exact finish f 240005 6836 26771 559002996314015244327414270082135819366452 1000000000000000000000000000000000000000000 40000 rfl
       (merge f 0 32000 8000 5577 1259 5622899166034131723588752076 10000000000000000000000000000 99415440292927 100000000000000 32000 40000 6836 559002996314015244327414270082135819366452 1000000000000000000000000000000000000000000 rfl rfl rfl rfl rfl
        (merge f 0 16000 16000 2956 2621 57305053144887 100000000000000 98122222342548 100000000000000 16000 32000 5577 5622899166034131723588752076 10000000000000000000000000000 rfl rfl rfl rfl rfl
        piece0_0 piece0_1) piece0_2) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem run5 {N : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (h5 : 5 ∈ N.primeFactors) : 32769 ≤ N.primeFactors.card := by
  have allowed (p : ℕ) (hp : p ∈ N.primeFactors) : (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have good : (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1) = true := by
      by_cases h : p ≤ 798
      · simp [h,pr.minFac_eq]
      · simp [h,(pr.coprime_factorial_of_lt (lt_of_not_ge h)).gcd_eq_one]
    have avoid : p%5 ≠ 1 := by
      intro hx
      have div : 5 ∣ p-1 := by omega
      have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.totient_prime pr] at dt
      have dn := Nat.dvd_of_mem_primeFactors h5
      rw [he] at dn
      exact (by decide : ¬ 5 ∣ 3) ((Nat.dvd_add_right (dvd_mul_of_dvd_right (div.trans dt) 2)).mp dn)
    simp [good,avoid]
  exact supported he hr 636005 13387 19774 [17, 23, 29, 53, 83, 89, 113, 149, 173, 197, 257, 263, 269, 293, 317, 353, 359, 383, 389, 419, 449, 467, 479, 503, 509, 557, 563, 569, 593, 617, 653, 659, 677, 683, 773, 797, 809, 827, 857, 863, 887, 947, 977, 983, 1049, 1097, 1109, 1217, 1223, 1229, 1283, 1373, 1409, 1433, 1439, 1487, 1493, 1499, 1523, 1553, 1559, 1607, 1613, 1637, 1709, 1733, 1787, 1823, 1847, 1877, 1889, 1907, 1913, 1949, 1997, 2003, 2027, 2039, 2063, 2069, 2129, 2207, 2213, 2237, 2243, 2267, 2273, 2297, 2309, 2339, 2357, 2399, 2417, 2477, 2543, 2549, 2579, 2609, 2633, 2663, 2693, 2699, 2729, 2753, 2777, 2837, 2897, 2903, 2909, 2927, 2957, 2963, 3023, 3089, 3137, 3167, 3203, 3209, 3257, 3323, 3329, 3347, 3389, 3407, 3413, 3449, 3527, 3533, 3557, 3623, 3659, 3677, 3719, 3797, 3803, 3863, 3929, 3947, 3989, 4019, 4133, 4157, 4229, 4253, 4283, 4289, 4337, 4349, 4373, 4397, 4493, 4517, 4637, 4643, 4673, 4703, 4733, 4787, 4793, 4817, 4889, 4919, 4967, 5003, 5009, 5039, 5189, 5297, 5303, 5309, 5333, 5393, 5477, 5483, 5573, 5639, 5657, 5669, 5693, 5717, 5783, 5813, 5879, 5897, 5903, 5939, 5987, 6029, 6089, 6113, 6173, 6197, 6203, 6263, 6269, 6299, 6317, 6353, 6389, 6449, 6569, 6599, 6653, 6689, 6719, 6737, 6803, 6833, 6863, 6917, 6959, 6977, 6983, 7013, 7079, 7109, 7187, 7229, 7253, 7283, 7307, 7349, 7433, 7457, 7517, 7523, 7529, 7547, 7559, 7589, 7643, 7649, 7673, 7703, 7757, 7793, 7823, 7829, 7853, 7877, 7907, 7919, 7937, 7949, 8009, 8069, 8087, 8117, 8123, 8147, 8219, 8273, 8369, 8387, 8423, 8429, 8447, 8513, 8537, 8543, 8573, 8597, 8627, 8663, 8753, 8783, 8819, 8837, 8849, 8867, 8963, 8969, 8999, 9029, 9059, 9137, 9173, 9203, 9209, 9323, 9413, 9437, 9473, 9497, 9533]
    (fun p : ℕ => p%5 != 1 && (if p ≤ 798 then p.minFac == p else Nat.gcd p (Nat.factorial 798) == 1)) allowed (by decide) (by decide +kernel) (by decide +kernel) certp5 cert5

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem run0 {N : ℕ} (he : N = 2*N.totient+3) (hr : ∀ q ∈ N.primeFactors, q%6=5)
    (h5 : 5 ∉ N.primeFactors) : 32769 ≤ N.primeFactors.card := by
  have allowed (p : ℕ) (hp : p ∈ N.primeFactors) : (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) p = true := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have good : (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1) = true := by
      by_cases h : p ≤ 490
      · simp [h,pr.minFac_eq]
      · simp [h,(pr.coprime_factorial_of_lt (lt_of_not_ge h)).gcd_eq_one]
    have ne : p ≠ 5 := by rintro rfl; contradiction
    simp [good,ne]
  exact supported he hr 240005 6836 26771 [11, 17, 29, 41, 47, 53, 71, 101, 113, 131, 149, 167, 173, 179, 191, 197, 251, 257, 269, 281, 293, 311, 317, 389, 401, 431, 449, 461, 467, 479, 491, 509, 521, 557, 593, 599, 641, 653, 677, 701, 719, 761, 773, 797, 827, 839, 857, 887, 911, 971, 977, 1031, 1091, 1097, 1109, 1151, 1163, 1181, 1217, 1229, 1289, 1301, 1319, 1367, 1373, 1427, 1481, 1487, 1493, 1499, 1511, 1553]
    (fun p : ℕ => p != 5 && (if p ≤ 490 then p.minFac == p else Nat.gcd p (Nat.factorial 490) == 1)) allowed (by decide) (by decide +kernel) (by decide +kernel) certp0 cert0

/-- No squarefreeness or size assumption is needed for the support bound. -/
theorem count {N : ℕ} (he : N = 2*N.totient+3)
    (hr : ∀ q ∈ N.primeFactors, q%6=5) : 32769 ≤ N.primeFactors.card := by
  by_cases h : 5 ∈ N.primeFactors
  · exact run5 he hr h
  · exact run0 he hr h

end Charge

namespace Size
open Finset

private theorem index_strict {x y : ℕ} (hx : x%6 = 5) (hy : y%6 = 5) (py : y.Prime)
    (lt : x < y) : (2*x+2)/15 < (2*y+2)/15 := by
  have nd : ¬ 5 ∣ y := by
    intro h
    have := py.eq_one_or_self_of_dvd 5 h
    omega
  have residues : y%30 = 11 ∨ y%30 = 17 ∨ y%30 = 23 ∨ y%30 = 29 := by
    have small : y%30 < 30 := Nat.mod_lt _ (by decide)
    have h₆ : (y%30)%6 = 5 := by rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 30), hy]
    have h₅ : (y%30)%5 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)]
      exact mt Nat.dvd_of_mod_eq_zero nd
    omega
  rcases residues with h|h|h|h <;> omega

private theorem ordered (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p%6 = 5) :
    (∏ i ∈ range S.card, max 5 (15*i/2-1)) ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S gt ih =>
    obtain ⟨prime, res⟩ := hS p (mem_insert_self _ _)
    have hs : ∀ r ∈ S, r.Prime ∧ r%6 = 5 := fun r hr => hS r (mem_insert_of_mem hr)
    have rank : S.card ≤ (2*p+2)/15 := by
      rw [← card_range ((2*p+2)/15)]
      apply card_le_card_of_injOn (fun x => (2*x+2)/15)
      · exact fun x hx => mem_range.mpr (index_strict (hs x hx).2 res prime (gt x hx))
      · intro x hx y hy eq
        rcases lt_trichotomy x y with h | h | h
        · exact False.elim ((index_strict (hs x hx).2 (hs y hy).2 (hs y hy).1 h).ne eq)
        · exact h
        · exact False.elim ((index_strict (hs y hy).2 (hs x hx).2 (hs x hx).1 h).ne eq.symm)
    have miss : p ∉ S := fun h => (gt p h).false
    rw [card_insert_of_notMem miss, prod_range_succ, prod_insert miss, mul_comm p]
    exact Nat.mul_le_mul (ih hs) (by omega)

private theorem grouped (b : ℕ) :
    (∏ i ∈ range b, max 5 (15*(i*512)/2-1))^512 ≤
      ∏ i ∈ range (b*512), max 5 (15*i/2-1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ, mul_pow, Nat.succ_mul b 512, prod_range_add]
    refine Nat.mul_le_mul ih ?_
    have const : (∏ _i ∈ range 512, max 5 (15*(b*512)/2-1)) =
        (max 5 (15*(b*512)/2-1))^512 := by rw [prod_const, card_range]
    rw [← const]
    exact prod_le_prod (by intros; omega) (by intros; omega)

theorem lower {N : ℕ} (sq : Squarefree N) (res : ∀ p ∈ N.primeFactors, p%6=5)
    (big : 32769 ≤ N.primeFactors.card) : 10^160256 ≤ N := by
  have basic : 10^313 ≤ ∏ i ∈ range 64, max 5 (15*(i*512)/2-1) := by decide +kernel
  have first := (pow_le_pow_left₀ (Nat.zero_le _) basic 512).trans (grouped 64)
  rw [← pow_mul, show 313*512 = 160256 by decide] at first
  refine first.trans ?_
  calc
    (∏ i ∈ range (64*512), max 5 (15*i/2-1)) ≤ ∏ i ∈ range N.primeFactors.card, max 5 (15*i/2-1) :=
      prod_le_prod_of_subset_of_one_le (range_mono (by omega))
        (fun _ _ => Nat.zero_le _) (by intros; omega)
    _ ≤ ∏ p ∈ N.primeFactors, p :=
      ordered _ fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, res p hp⟩
    _ = N := Nat.prod_primeFactors_of_squarefree sq

end Size

namespace Largest

theorem take_out {N : ℕ} (sq : Squarefree N) (he : N = 2*N.totient+3)
    (big : 3 ≤ N.primeFactors.card) (lo : ∀ p ∈ N.primeFactors, 5 ≤ p) :
    ∃ M p : ℕ, N = M*p ∧ Nat.Prime p ∧ (∀ r ∈ M.primeFactors, r < p) ∧
      Squarefree M ∧ M.primeFactors.card + 1 = N.primeFactors.card ∧
      3 < M ∧ M < 2*M.totient ∧ (2*M.totient - M) * (p - 1) = M - 3 := by
  obtain ⟨p, hp, hmax⟩ := N.primeFactors.exists_max_image (fun x => x)
    (Finset.card_pos.mp (by omega))
  have prime := Nat.prime_of_mem_primeFactors hp
  let M := ∏ r ∈ N.primeFactors.erase p, r
  have fac : N = M*p :=
    (Nat.prod_primeFactors_of_squarefree sq).symm.trans
      (Finset.prod_erase_mul N.primeFactors (fun r => r) hp).symm
  have factors : M.primeFactors = N.primeFactors.erase p :=
    Nat.primeFactors_prod fun _ hr => Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  have smaller : ∀ r ∈ M.primeFactors, r < p := by
    rw [factors]
    intro r hr
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hr
    exact lt_of_le_of_ne (hmax _ mem) ne
  have card : M.primeFactors.card + 1 = N.primeFactors.card := by
    rw [factors, Finset.card_erase_add_one hp]
  have gt : 3 < M := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < M.primeFactors.card by omega)
    have upper := Nat.le_of_mem_primeFactors hr
    rw [factors] at hr
    have lower := lo _ (Finset.mem_erase.mp hr).2
    omega
  rw [fac] at sq
  obtain ⟨cop, sqM, _⟩ := Nat.squarefree_mul_iff.mp sq
  refine ⟨M, p, fac, prime, smaller, sqM, card, gt, ?_⟩
  rw [fac, Nat.totient_mul cop, Nat.totient_prime prime, ← mul_assoc] at he
  have split : M*(p-1) + M = M*p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel prime.one_le]
  have lt : M < 2*M.totient := by
    by_contra! h
    have := Nat.mul_le_mul_right (p-1) h
    omega
  refine ⟨lt, ?_⟩
  rw [Nat.sub_mul]
  omega

end Largest

theorem mod_three {M : ℕ} (sq : Squarefree M) (res : ∀ q ∈ M.primeFactors, q%6=5) :
    M.totient%3 = 1 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
    Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul]
  suffices ∀ S : Finset ℕ, (∀ q ∈ S, q%6=5) → (∏ q ∈ S, (q-1)) % 3 = 1 from this _ res
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro h
    have := h p (mem_insert_self _ _)
    rw [prod_insert hp, Nat.mul_mod, ih fun q hq => h q (mem_insert_of_mem hq)]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H1_R2_H2_R1.H1 := by
  intro unit other k _ odd N lim sq _cop res cls card he
  have hr (q : ℕ) (hq : q ∈ N.primeFactors) : q%6=5 := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have ne : q ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors hq
      omega
    have := Nat.odd_iff.mp (pr.odd_of_ne_two ne)
    have := res q hq
    omega
  have big := Charge.count he hr
  have digits := Size.lower sq hr big
  obtain ⟨M,p,fac,prime,large,sqm,cardM,gt,lt,eq⟩ :=
    Largest.take_out sq he (by omega) (fun q hq => by have := hr q hq; omega)
  have ps : p%6=5 := hr p (Nat.mem_primeFactors.mpr ⟨prime,fac ▸ dvd_mul_left _ _,sq.ne_zero⟩)
  have rs : ∀ r ∈ M.primeFactors, r%6=5 := by
    intro r rmem
    apply hr
    rw [fac, Nat.primeFactors_mul sqm.ne_zero prime.ne_zero]
    exact mem_union_left _ rmem
  have cm : 32768 ≤ M.primeFactors.card := by omega
  have even : Even M.primeFactors.card := by
    rw [Nat.even_iff]
    have := Nat.odd_iff.mp odd
    omega
  rw [fac] at digits cls
  rw [← card, ← cardM, fac] at lim
  let d := 2*M.totient-M
  have pos : 0 < d := Nat.sub_pos_of_lt lt
  have dmod : d%6=1 := by
    have mres : (M%6*5)%6=5 := by
      rw [← ps, ← Nat.mul_mod]
      omega
    have := mod_three sqm rs
    unfold d
    omega
  have div : d ∣ M-3 := ⟨p-1,eq.symm⟩
  by_cases hd : d = 1
  · have one : M+1 = 2*M.totient := by unfold d at hd; omega
    change d * (p-1) = M-3 at eq
    rw [hd,one_mul] at eq
    have pe : M-2 = p := by omega
    have deny := unit M gt sqm rs cm even one
    dsimp only at deny
    rw [pe] at deny
    exact deny ps large cls digits lim prime
  · have ge : 7 ≤ d := by omega
    have pe : (M-3)/d+1 = p := by
      rw [← eq, Nat.mul_div_cancel_left _ pos, Nat.sub_add_cancel prime.one_le]
    have deny := other M gt sqm rs cm even ge dmod div
    dsimp only at deny
    rw [pe] at deny
    exact deny ps large cls digits lim prime

end OMA.R_oeis_a067843_R1_H1_R2_H2_R1_H1_R1
