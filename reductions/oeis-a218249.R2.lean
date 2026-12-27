import OMAStatements.S_oeis_a218249

-- Reduction oeis-a218249.R2 of A218249: Difference sequence of A219096.
-- Credit: @teamwong111
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a218249_R2

open Finset OMA.S_oeis_a218249

/-!
This route uses counts of ordinary prime translates, without progressions
or any compositeness conditions. Put N = 2^(m^6) and H = m^3. The two
lower bounds allow a factor m loss from the prime tuple heuristic, and
only need to hold on subsequences, different for each d.

For d ≥ 3 write r = d - 2. The offsets are 0, 6, 12, followed by r
arbitrary positive jumps, then two more jumps of 6. Thus H2 counts pairs
of ordinary triples in a short window, weighted by the number of ways
to choose r - 1 intervening primes. The entire mass may come from
patterns that change with m. No single fixed pattern is required to recur.
-/

/-- Lower bound for the four ordinary prime translates. -/
def H1 : Prop := ∀ M : ℕ, ∃ m > M,
    let N := 2 ^ (m ^ 6)
    N < ((Ico N (2*N)).filter fun x =>
      ∀ a ∈ ({0,6,12,18} : Finset ℕ), Nat.Prime (x+a)).card * m ^ 25

/-- A lower bound averaged over the free jumps. A vector entry encodes
a jump one greater than its value. Only patterns of diameter below H count. -/
def H2 : Prop := ∀ d : ℕ, 3 ≤ d → ∀ M : ℕ, ∃ m > M,
    let N := 2 ^ (m ^ 6)
    let H := m ^ 3
    let f := fun (v : Fin (d-2) → Fin H) (i : ℕ) =>
      ∑ j ∈ range i, if h : 2 ≤ j ∧ j < d then (v ⟨j-2, by omega⟩).val + 1 else 6
    let V := univ.filter fun v => f v (d+2) < H
    let A := fun v => (range (d+3)).image (f v)
    let T := fun S : Finset ℕ => (Ico N (2*N)).filter fun x => ∀ a ∈ S, Nat.Prime (x+a)
    N * H ^ (d-2) < (∑ v ∈ V, (T (A v)).card) * m ^ (6*(d+3)+1)

/-- Uniform upper-bound sieve with a factor m of slack. For fixed k
the singular series is O_k((log H)^k), which is o(m). Compare
Lichtman and Teräväinen, On the Hardy–Littlewood–Chowla conjecture
on average, Lemma 2.3. -/
def H3 : Prop := ∀ k : ℕ, ∃ M : ℕ, ∀ m > M,
    let N := 2 ^ (m ^ 6)
    ∀ S : Finset ℕ, S ⊆ range (m ^ 3) → S.card = k →
      ((Ico N (2*N)).filter fun x => ∀ a ∈ S, Nat.Prime (x+a)).card * m ^ (6*k) ≤ N*m

/-- Freeing a prescribed coordinate injects the vectors having value 5
there, together with a new letter, into the full alphabet power. -/
lemma fixed_letter {r H : ℕ} (V : Finset (Fin r → Fin H)) (i : Fin r) :
    (V.filter fun v => (v i).val = 5).card * H ≤ H ^ r := by
  let S := V.filter fun v => (v i).val = 5
  let F := fun p : (Fin r → Fin H) × Fin H => Function.update p.1 i p.2
  have hi : Set.InjOn F ↑(S ×ˢ (univ : Finset (Fin H))) := by
    rintro ⟨v,a⟩ hv ⟨w,b⟩ hw he
    have hv5 := (mem_filter.mp (mem_product.mp hv).1).2
    have hw5 := (mem_filter.mp (mem_product.mp hw).1).2
    change Function.update v i a = Function.update w i b at he
    apply Prod.ext
    · change v = w
      funext j
      by_cases h : j = i
      · subst j
        exact Fin.ext (hv5.trans hw5.symm)
      · simpa only [Function.update_of_ne h] using congrFun he j
    · simpa only [Function.update_self] using congrFun he i
  have hc := card_le_card_of_injOn (t := univ) F (fun _ _ => mem_univ _) hi
  simpa only [S, card_product, card_univ, Fintype.card_fun, Fintype.card_fin] using hc

lemma six_jumps {r H : ℕ} (V : Finset (Fin r → Fin H)) :
    (V.filter fun v => ∃ i, (v i).val = 5).card * H ≤ r * H ^ r := by
  let B := fun i : Fin r => V.filter fun v => (v i).val = 5
  have sub : (V.filter fun v => ∃ i, (v i).val = 5) ⊆ univ.biUnion B := by
    intro v hv
    obtain ⟨h, i, hi⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨h,hi⟩⟩
  refine le_trans (Nat.mul_le_mul_right H ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Finset.sum_mul]
  exact (sum_le_sum (fun i _ => fixed_letter V i)).trans (by simp)

/-- Count the translates having an extra prime by the union over all
unselected offsets. This consumes one of the two factors H in m^6. -/
lemma extra_bound {H L B : ℕ} {T : Finset ℕ → Finset ℕ} {A : Finset ℕ}
    (bound : ∀ u ∈ range H \ A, (T (insert u A)).card * (L * (H * H)) ≤ B)
    (cover : ∀ x ∈ T A, ∃ u ∈ range H \ A, x ∈ T (insert u A)) :
    (T A).card * L * H ≤ B := by
  by_cases hp : H = 0
  · simp [hp]
  let D := range H \ A
  let E := fun u => T (insert u A)
  have sub : T A ⊆ D.biUnion E := fun x hx => mem_biUnion.mpr (cover x hx)
  have hd : D.card ≤ H := (card_le_card sdiff_subset).trans (by simp)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hp)
  rw [mul_assoc, mul_assoc]
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _u ∈ D, B := sum_le_sum bound
    _ = D.card * B := by simp
    _ ≤ H * B := Nat.mul_le_mul_right _ hd
    _ = B * H := mul_comm _ _

/-- Average-to-exact extraction. Contributions of vectors with a free
jump 6 are controlled at dimension k. For the rest, if none is exact,
every occurrence is covered at dimension k+1. -/
lemma extract {m N H r k : ℕ} (hm : r + 1 ≤ m) (hH : H = m ^ 3)
    (T : Finset ℕ → Finset ℕ) (V : Finset (Fin r → Fin H))
    (A : (Fin r → Fin H) → Finset ℕ)
    (fit : ∀ v ∈ V, A v ⊆ range H ∧ (A v).card = k)
    (low : N * H ^ r < (∑ v ∈ V, (T (A v)).card) * m ^ (6*k+1))
    (up : ∀ S ⊆ range H, S.card = k → (T S).card * m ^ (6*k) ≤ N*m)
    (up' : ∀ S ⊆ range H, S.card = k+1 → (T S).card * m ^ (6*(k+1)) ≤ N*m) :
    ∃ v ∈ V, (∀ i, (v i).val ≠ 5) ∧
      ∃ x ∈ T (A v), ∀ u ∈ range H \ A v, x ∉ T (insert u (A v)) := by
  classical
  let L := m ^ (6*k)
  let B := N*m
  let bad := fun v : Fin r → Fin H => ∃ i, (v i).val = 5
  let P := V.filter bad
  let Q := V.filter fun v => ¬bad v
  let C := fun v => (T (A v)).card
  have hp : P.card * H ≤ r * H ^ r := six_jumps V
  have hq : Q.card ≤ H ^ r := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
      (card_le_card (subset_univ Q))
  have splitV : (∑ v ∈ P, C v) + (∑ v ∈ Q, C v) = ∑ v ∈ V, C v :=
    sum_filter_add_sum_filter_not V bad C
  have smallP : (∑ v ∈ P, C v) * L * H ≤ r * H ^ r * B := by
    have s : (∑ v ∈ P, C v) * L ≤ P.card * B := by
      rw [Finset.sum_mul]
      calc
        _ ≤ ∑ _v ∈ P, B := by
          apply sum_le_sum
          intro v hv
          obtain ⟨sub, c⟩ := fit v (mem_filter.mp hv).1
          exact up _ sub c
        _ = _ := by simp
    refine (Nat.mul_le_mul_right H s).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right B hp
  by_contra none
  have smallQ : (∑ v ∈ Q, C v) * L * H ≤ H ^ r * B := by
    rw [Finset.sum_mul, Finset.sum_mul]
    calc
      _ ≤ ∑ _v ∈ Q, B := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hV, good⟩ := mem_filter.mp hv
        obtain ⟨sub, c⟩ := fit v hV
        refine extra_bound (T := T) (A := A v) ?_ ?_
        · intro u hu
          obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hu
          have he : L * (H * H) = m ^ (6*(k+1)) := by
            dsimp only [L]
            rw [hH, ← pow_add, ← pow_add, show 6*k+(3+3) = 6*(k+1) by omega]
          rw [he]
          exact up' _ (insert_subset h₁ sub) (by rw [card_insert_of_notMem h₂, c])
        · intro x hx
          by_contra! hn
          exact none ⟨v,hV,fun i hi => good ⟨i,hi⟩,x,hx,hn⟩
      _ = Q.card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right B hq
  have total : (∑ v ∈ V, C v) * L * H ≤ (r+1) * H ^ r * B := by
    rw [← splitV, add_mul, add_mul, add_mul r, one_mul, add_mul]
    exact Nat.add_le_add smallP smallQ
  have pos : 0 < m ^ 2 := pow_pos (by omega) _
  apply (not_lt_of_ge (Nat.le_of_mul_le_mul_right (c := m^2) ?_ pos)) low
  calc
    _ = (∑ v ∈ V, C v) * L * H := by
      rw [pow_succ]
      conv_rhs => arg 2; rw [hH]
      dsimp only [C,L]
      ring
    _ ≤ (r+1) * H ^ r * B := total
    _ ≤ m * H ^ r * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_right _ hm)
    _ = N * H ^ r * m ^ 2 := by dsimp only [B]; ring

-- Credit: @diptobiswas (the index conversion in R1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a218249.R1.lean#L93-L103 (via LTS Wiki)
theorem next_index {j q : ℕ} (hq : q.Prime) (hlt : Nat.nth Nat.Prime j < q)
    (empty : ∀ n, Nat.nth Nat.Prime j < n → n < q → ¬n.Prime) :
    Nat.nth Nat.Prime (j+1) = q := by
  have inf := Nat.infinite_setOfPred_prime
  have sm := Nat.nth_strictMono inf
  obtain ⟨l,_,hl⟩ := Nat.exists_lt_card_nth_eq hq
  have hjl : j < l := sm.lt_iff_lt.mp (hl ▸ hlt)
  have bound : Nat.nth Nat.Prime (j+1) ≤ q := hl ▸ sm.monotone (by omega)
  apply Nat.le_antisymm bound
  by_contra! short
  exact empty _ (sm (by omega)) short (Nat.nth_mem_of_infinite inf _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a218249.R1.lean#L107-L132 (via LTS Wiki)
theorem consecutive {f : ℕ → ℕ} {B x : ℕ}
    (hinc : StrictMonoOn f (Set.Iic B))
    (prime : ∀ k ≤ B, Nat.Prime (x+f k))
    (exactly : ∀ u ≤ f B, Nat.Prime (x+u) → ∃ k ≤ B, f k = u) :
    ∃ j, ∀ k ≤ B, Nat.nth Nat.Prime (j+k) = x+f k := by
  obtain ⟨j,_,hj⟩ := Nat.exists_lt_card_nth_eq (prime 0 (Nat.zero_le B))
  refine ⟨j,?_⟩
  intro k hk
  induction k with
  | zero => exact hj
  | succ k ih =>
    have hk' : k ≤ B := by omega
    have hi := ih hk'
    have gap := hinc hk' hk (show k<k+1 by omega)
    apply next_index (j := j+k) (prime _ hk) (by rw [hi]; omega)
    intro n hn hn' pp
    rw [hi] at hn
    have htop := hinc.monotoneOn hk (Set.mem_Iic.mpr le_rfl) hk
    let u := n-x
    have eq : x+u=n := by dsimp [u]; omega
    obtain ⟨t,ht,hv⟩ := exactly u (by omega) (eq ▸ pp)
    by_cases small : t ≤ k
    · have := hinc.monotoneOn ht hk' small
      omega
    · have := hinc.monotoneOn hk ht (show k+1≤t by omega)
      omega

/-- Two consecutive jumps of six occur only at the indicated starts.
This also covers d = 1, where the two triples overlap. -/
lemma endpoints {j d : ℕ} (hd : 0 < d) (hne : d ≠ 2)
    (jump : ∀ i < d+2, Nat.nth Nat.Prime (j+i+1) = Nat.nth Nat.Prime (j+i) + 6 ↔
      i < 2 ∨ d ≤ i) :
    IsStart j ∧ IsStart (j+d) ∧ ∀ u, j < u → u < j+d → ¬ IsStart u := by
  have at_i (i : ℕ) (hi : i ≤ d) : IsStart (j+i) ↔ i = 0 ∨ i = d := by
    have h := jump i (by omega)
    have h' := jump (i+1) (by omega)
    unfold IsStart
    rw [← Nat.add_assoc j i 1, Nat.add_assoc (j+i) 1 1, show (1:ℕ)+1=2 by rfl] at h'
    omega
  refine ⟨(at_i 0 (by omega)).2 (Or.inl rfl), (at_i d le_rfl).2 (Or.inr rfl), ?_⟩
  intro u hj hu
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj.le
  rw [at_i i (by omega)]
  omega

/-- The plain four-shift bound is the zero-free-jump instance of
the weighted lower bound. -/
lemma lower (h₁ : H1) (h₂ : H2) (d : ℕ) (hd : 0 < d) (hne : d ≠ 2)
    (M : ℕ) (hM : 18 ≤ M) :
    ∃ m > M,
      let N := 2 ^ (m ^ 6)
      let H := m ^ 3
      let f := fun (v : Fin (d-2) → Fin H) (i : ℕ) =>
        ∑ j ∈ range i, if h : 2 ≤ j ∧ j < d then (v ⟨j-2, by omega⟩).val + 1 else 6
      let V := univ.filter fun v => f v (d+2) < H
      let A := fun v => (range (d+3)).image (f v)
      let T := fun S : Finset ℕ => (Ico N (2*N)).filter fun x => ∀ a ∈ S, Nat.Prime (x+a)
      N * H ^ (d-2) < (∑ v ∈ V, (T (A v)).card) * m ^ (6*(d+3)+1) := by
  by_cases h : 3 ≤ d
  · exact h₂ d h M
  have he : d = 1 := by omega
  subst d
  obtain ⟨m,hm,low⟩ := h₁ M
  refine ⟨m,hm,?_⟩
  let H := m ^ 3
  let v : Fin (1-2) → Fin H := fun i => Fin.elim0 i
  let f := fun (w : Fin (1-2) → Fin H) (i : ℕ) =>
    ∑ j ∈ range i, if h : 2 ≤ j ∧ j < 1 then (w ⟨j-2, by omega⟩).val + 1 else 6
  have form (w) (i) : f w i = i * 6 := by
    have hn (j : ℕ) : ¬ (2 ≤ j ∧ j < 1) := by omega
    simp only [f, dif_neg (hn _)]
    simp
  have fit : 18 < H := lt_of_lt_of_le (by omega : 18 < m)
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3))
  have hv : v ∈ univ.filter (fun w => f w 3 < H) :=
    mem_filter.mpr ⟨mem_univ _, by rw [form]; exact fit⟩
  have ha : (range 4).image (f v) = {0,6,12,18} := by
    rw [show f v = fun i => i * 6 from funext (form v)]
    decide
  let N := 2 ^ (m ^ 6)
  let T := fun S : Finset ℕ => (Ico N (2*N)).filter fun x => ∀ a ∈ S, Nat.Prime (x+a)
  change N * H ^ 0 < (∑ w ∈ univ.filter (fun w => f w 3 < H),
    (T ((range 4).image (f w))).card) * m ^ 25
  rw [pow_zero, mul_one]
  have one := single_le_sum (f := fun w => (T ((range 4).image (f w))).card)
    (fun _ _ => Nat.zero_le _) hv
  rw [ha] at one
  exact lt_of_lt_of_le low (Nat.mul_le_mul_right _ one)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a218249.main := by
  intro h₁ h₂ h₃ d hd hne
  apply Set.infinite_of_forall_exists_gt
  intro J
  obtain ⟨b, hb⟩ := h₃ (d+3)
  obtain ⟨c, hc⟩ := h₃ (d+3+1)
  let M := Nat.nth Nat.Prime J + b + c + d + 18
  obtain ⟨m,hm,hlow⟩ := lower h₁ h₂ d hd hne M (by dsimp [M]; omega)
  dsimp only [M] at hm
  let N := 2 ^ (m ^ 6)
  let H := m ^ 3
  let jump := fun (v : Fin (d-2) → Fin H) (j : ℕ) =>
    if h : 2 ≤ j ∧ j < d then (v ⟨j-2, by omega⟩).val + 1 else 6
  let f := fun (v : Fin (d-2) → Fin H) (i : ℕ) => ∑ j ∈ range i, jump v j
  let V := univ.filter fun v => f v (d+2) < H
  let A := fun v => (range (d+3)).image (f v)
  let T := fun S : Finset ℕ => (Ico N (2*N)).filter fun x => ∀ a ∈ S, Nat.Prime (x+a)
  have succ (v) (i) : f v (i+1) = f v i + jump v i := sum_range_succ _ _
  have inc (v) : StrictMono (f v) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [succ]
    have : 0 < jump v i := by dsimp only [jump]; split <;> omega
    omega
  have fit (v) (hv : v ∈ V) : A v ⊆ range H ∧ (A v).card = d+3 := by
    refine ⟨?_, (card_image_of_injective _ (inc v).injective).trans (card_range _)⟩
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have := mem_range.mp hi
    exact mem_range.mpr (lt_of_le_of_lt ((inc v).monotone (by omega : i ≤ d+2))
      (mem_filter.mp hv).2)
  obtain ⟨v,hv,good,x,hx,clean⟩ := extract (m := m) (N := N) (k := d+3)
    (by omega) rfl T V A fit hlow (hb m (by omega)) (hc m (by omega))
  obtain ⟨hwin,hpr⟩ := mem_filter.mp hx
  have exactly (u : ℕ) (hu : u ≤ f v (d+2)) (hp : Nat.Prime (x+u)) :
      ∃ i ≤ d+2, f v i = u := by
    have hmem : u ∈ A v := by
      by_contra hu'
      have hr := mem_range.mpr (lt_of_le_of_lt hu (mem_filter.mp hv).2)
      apply clean u (mem_sdiff.mpr ⟨hr,hu'⟩)
      refine mem_filter.mpr ⟨hwin,?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hp
      · exact hpr a ha
    obtain ⟨i,hi,he⟩ := mem_image.mp hmem
    exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), he⟩
  obtain ⟨j,block⟩ := consecutive ((inc v).strictMonoOn _)
    (fun i hi => hpr _ (mem_image_of_mem _ (mem_range.mpr (by omega : i < d+3)))) exactly
  refine ⟨j,endpoints hd hne ?_,?_⟩
  · intro i hi
    rw [Nat.add_assoc j i 1, block (i+1) (by omega), block i hi.le, succ]
    have h6 : jump v i = 6 ↔ i < 2 ∨ d ≤ i := by
      dsimp only [jump]
      split
      · rename_i h
        have := good ⟨i-2, by omega⟩
        omega
      · omega
    omega
  · have hj := block 0 (by omega)
    have hxN := (mem_Ico.mp hwin).1
    have hmN : m < N := lt_of_le_of_lt
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 6))
      Nat.lt_two_pow_self
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    change Nat.nth Nat.Prime J < Nat.nth Nat.Prime j
    change Nat.nth Nat.Prime j = x + f v 0 at hj
    rw [hj]
    omega

end OMA.R_oeis_a218249_R2
