import OMAReductions.R_oeis_a227456_R1

/-!
# A227456. Separate the multiples of three

The divisibility observation in Zhi-Wei Sun's comment on OEIS A227456 applies at
all interior edges. A path from 0 to 1 has to visit every multiple of three before
any other vertex. The two blocks can therefore be updated independently, provided
we can arrange compatible endpoints. We ask for 3 and 2 since 4(3² + 2) - 1 = 43.
-/

namespace OMA.R_oeis_a227456_R1_H2_R1

open List

/-- The prime 3 itself is excluded by positivity of the target multiple of three. -/
private theorem no_return {x y : ℕ} (h : (4 * (x ^ 2 + y) - 1).Prime) (hy : y ≠ 0)
    (hx : (x % 3 == 0) ≠ true) : (y % 3 == 0) ≠ true := by
  intro h₃
  have hx' : x % 3 ≠ 0 := fun e => hx (beq_iff_eq.mpr e)
  have hy' : y % 3 = 0 := beq_iff_eq.mp h₃
  have sq : x ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with he | he <;> rw [he]
  have div : 3 ∣ 4 * (x ^ 2 + y) - 1 := by omega
  have eq := ((Nat.dvd_prime h).mp div).resolve_left (by decide)
  omega

/-- The two filtered lists are contiguous blocks in the original order. -/
private theorem split_order (l : List ℕ)
    (h : l.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime ∧ y ≠ 0)) :
    l.filter (fun x => x % 3 == 0) ++ l.filter (fun x => !(x % 3 == 0)) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : (x % 3 == 0) = true
    · have tail : xs.IsChain (fun a b => (4 * (a ^ 2 + b) - 1).Prime ∧ b ≠ 0) := by
        cases xs with
        | nil => simp
        | cons => exact (isChain_cons_cons.mp h).2
      simp [hx, ih tail]
    · have all : ∀ a ∈ x :: xs, (a % 3 == 0) ≠ true :=
        h.induction (fun a => (a % 3 == 0) ≠ true) (x :: xs)
          (fun _ _ he => no_return he.1 he.2) (fun _ => hx)
      rw [filter_eq_nil_iff.mpr all, nil_append, filter_eq_self.mpr]
      intro a ha
      simpa using all a ha

private theorem unpack {n : ℕ} (hn : 120 ≤ n) (s : Equiv.Perm (Fin (n + 1)))
    (zero : s 0 = 0) (one : s (Fin.last n) = 1)
    (prime : ∀ i, i ≠ Fin.last n → (4 * ((s i).val ^ 2 + (s (i + 1)).val) - 1).Prime) :
    ∃ l : List ℕ, l.Perm (range (n + 1)) ∧ l.head? = some 0 ∧ l.getLast? = some 1 ∧
      l.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime ∧ y ≠ 0) := by
  have ran : ofFn (@Fin.val (n + 1)) = range (n + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_ofFn, getElem_range]
  refine ⟨ofFn (Fin.val ∘ s), ?_, ?_, ?_, ?_⟩
  · rw [← ran]
    exact s.ofFn_comp_perm Fin.val
  · rw [head?_eq_getElem?, getElem?_eq_getElem (by simp), List.getElem_ofFn]
    exact congrArg (fun i : Fin (n + 1) => some i.val) zero
  · rw [getLast?_eq_getElem?, length_ofFn, Nat.add_sub_cancel,
      getElem?_eq_getElem (by simp), List.getElem_ofFn]
    change some (s (Fin.last n)).val = some 1
    rw [one]
    simp
    omega
  · rw [isChain_iff_getElem]
    intro i hi
    rw [length_ofFn] at hi
    let k : Fin (n + 1) := ⟨i, by omega⟩
    have ne : k ≠ Fin.last n := fun h => by
      have eq : i = n := congrArg Fin.val h
      omega
    have next : k + 1 = ⟨i + 1, hi⟩ := Fin.ext (by rw [Fin.val_add_one, if_neg ne])
    rw [List.getElem_ofFn, List.getElem_ofFn]
    change (4 * ((s k).val ^ 2 + (s ⟨i+1, hi⟩).val) - 1).Prime ∧ (s ⟨i+1, hi⟩).val ≠ 0
    rw [← next]
    refine ⟨prime k ne, fun h => ?_⟩
    have eq := s.injective ((show s (k + 1) = 0 from Fin.ext h).trans zero.symm)
    have bad : i + 1 = 0 := congrArg Fin.val (next.symm.trans eq)
    omega

/-- Recover the `Fin` permutation, including the successor indexing at the last edge. -/
private theorem pack {m : ℕ} (l : List ℕ) (hp : l.Perm (range (m + 2)))
    (first : l.head? = some 0) (last : l.getLast? = some 1) (chain : l.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime)) :
    ∃ s : Equiv.Perm (Fin ((m + 1) + 1)), s 0 = 0 ∧ s (Fin.last (m + 1)) = 1 ∧
      ∀ k, k ≠ Fin.last (m + 1) → (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime := by
  have len : l.length = m + 2 := hp.length_eq.trans length_range
  have nd : l.Nodup := hp.nodup_iff.mpr nodup_range
  let f : Fin (m + 2) → Fin (m + 2) := fun i =>
    ⟨l[i.val]'(by omega), mem_range.mp (hp.mem_iff.mp (getElem_mem (by omega)))⟩
  have inj : Function.Injective f := fun _ _ eq => Fin.ext (nd.getElem_inj_iff.mp (congrArg Fin.val eq))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_, ?_, ?_⟩
  · rw [head?_eq_getElem?, getElem?_eq_getElem (by omega)] at first
    exact Fin.ext (Option.some.inj first)
  · rw [getLast?_eq_getElem?, len, show m + 2 - 1 = m + 1 by omega,
      getElem?_eq_getElem (by omega)] at last
    exact Fin.ext (Option.some.inj last)
  · intro k hk
    have ne : k.val ≠ m + 1 := fun e => hk (Fin.ext e)
    have next : (k + 1).val = k.val + 1 := by rw [Fin.val_add_one, if_neg hk]
    change (4 * ((l[k.val]'(by omega)) ^ 2 + (l[(k + 1).val]'(by omega))) - 1).Prime
    simp only [next]
    exact isChain_iff_getElem.mp chain k.val (by omega)

/-- Update just the multiples of three, arranging 3 as the exit vertex. -/
def H1 : Prop := ∀ n : ℕ, 120 ≤ n →
  (∃ u : List ℕ, u.Perm ((range (n + 1)).filter (fun x => x % 3 == 0)) ∧ u.head? = some 0 ∧ u.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime)) →
  ∃ u : List ℕ, u.Perm ((range (n + 2)).filter (fun x => x % 3 == 0)) ∧ u.head? = some 0 ∧
    u.getLast? = some 3 ∧ u.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime)

/-- Update just the nonmultiples of three, arranging 2 as the entry vertex. -/
def H2 : Prop := ∀ n : ℕ, 120 ≤ n →
  (∃ v : List ℕ, v.Perm ((range (n + 1)).filter (fun x => !(x % 3 == 0))) ∧
    v.getLast? = some 1 ∧ v.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime)) →
  ∃ v : List ℕ, v.Perm ((range (n + 2)).filter (fun x => !(x % 3 == 0))) ∧
    v.head? = some 2 ∧ v.getLast? = some 1 ∧ v.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a227456_R1.H2 := by
  rintro left right n hn ⟨s, zero, one, prime⟩
  obtain ⟨l, perm, first, last, chain⟩ := unpack hn s zero one prime
  have order := split_order l chain
  have edges : l.IsChain (fun x y => (4 * (x ^ 2 + y) - 1).Prime) := chain.imp (fun _ _ h => h.1)
  rw [← order, isChain_append] at edges
  have first' : (l.filter (fun x => x % 3 == 0)).head? = some 0 := by
    obtain ⟨xs, rfl⟩ := head?_eq_some_iff.mp first
    simp
  have last' : (l.filter fun x => !(x % 3 == 0)).getLast? = some 1 := by
    obtain ⟨xs, rfl⟩ := getLast?_eq_some_iff.mp last
    simp [filter_append, getLast?_append]
  obtain ⟨u, pu, hu, endu, cu⟩ := left n hn ⟨_, perm.filter (fun x => x % 3 == 0), first', edges.1⟩
  obtain ⟨v, pv, startv, hv, cv⟩ := right n hn ⟨_, perm.filter _, last', edges.2.1⟩
  apply pack (u ++ v) ((pu.append pv).trans (filter_append_perm (fun x => x % 3 == 0) _))
  · rw [head?_append, hu]; rfl
  · rw [getLast?_append, hv]; rfl
  · apply cu.append cv
    rw [endu, startv]
    have bridge : (4 * (3 ^ 2 + 2) - 1 : ℕ).Prime := by decide
    simpa using bridge

end OMA.R_oeis_a227456_R1_H2_R1
