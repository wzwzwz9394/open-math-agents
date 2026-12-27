import OMAReductions.R_oeis_a257313_R1_H2_R1_H1_R1

/-!
# A common odd prime along each edge of A257313

Use the entire odd last entry as a modulus for Dirichlet's theorem. This
makes the minimum a fresh, admissible entry. A prime divisor of the actual
edge gcd then suffices for the restricted greedy comparison.
-/

-- Credit: @qwe75983 with OpenAI Codex
-- The arithmetic progression argument follows the idea of @hiromarukai-maker in R1.

open OMA.S_oeis_a257313

namespace OMA.P_oeis_a257313_R1_H2_R1_H1_R1_H2

private noncomputable abbrev pick := OMA.S_oeis_a257313.next

private theorem eligible (l : List ℕ) (big : 1 < l.getLastD 1) (odd : Odd (l.getLastD 1)) :
    (∃ p : ℕ, p.Prime ∧ pick l = p + 8) ∧ pick l ∉ l ∧ 1 < (pick l).gcd (l.getLastD 1) := by
  let m := l.getLastD 1
  change 1 < m at big
  let _ : NeZero m := ⟨by omega⟩
  have co : Nat.Coprime 8 m := odd.coprime_two_left.pow_left 3
  have unit : IsUnit (-8 : ZMod m) := by
    have u := (ZMod.isUnit_iff_coprime 8 m).mpr co
    exact (by exact_mod_cast u : IsUnit (8 : ZMod m)).neg
  have ex : ∃ q : ℕ, q.Prime ∧ (q : ZMod m) = -8 ∧ l.sum < q := by
    by_contra! h
    apply Nat.infinite_setOfPred_prime_and_eq_mod unit
    exact (Set.finite_Iic l.sum).subset fun q hq => h q hq.1 hq.2
  obtain ⟨q,hq,eq,lo⟩ := ex
  have d : m ∣ q + 8 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [eq, neg_add_cancel]
  have gcd : 1 < Nat.gcd (q + 8) m := by rw [Nat.gcd_eq_right d]; exact big
  have outside : q + 8 ∉ l := fun h => (show l.sum < q + 8 by omega).not_ge (List.le_sum_of_mem h)
  have ne : {x : ℕ | (∃ p : ℕ, p.Prime ∧ x = p + 8) ∧ x ∉ l ∧ 1 < x.gcd m}.Nonempty :=
    ⟨q+8, ⟨q,hq,rfl⟩, outside, gcd⟩
  exact Nat.sInf_mem ne

private theorem inv (j : ℕ) : (L j).Nodup ∧ 10 ∈ L j ∧
    1 < (L j).getLastD 1 ∧ Odd ((L j).getLastD 1) := by
  induction j with
  | zero => simp [L]; decide
  | succ j ih =>
    obtain ⟨nd,ten,big,odd⟩ := ih
    obtain ⟨⟨p,hp,e⟩,fresh,_⟩ := eligible (L j) big odd
    have op : Odd p := by
      rcases hp.eq_two_or_odd with eq | h
      · exact (fresh (by rw [e,eq]; exact ten)).elim
      exact Nat.odd_iff.mpr h
    rw [L]
    refine ⟨List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩),
      List.mem_append_left _ ten, ?_⟩
    change 1 < (L j ++ [pick (L j)]).getLastD 1 ∧ Odd ((L j ++ [pick (L j)]).getLastD 1)
    rw [e]
    rw [List.getLastD_eq_getLast?, List.getLast?_concat]
    obtain ⟨t,ht⟩ := op
    exact ⟨by change 1 < p+8; omega, ⟨t+4,by change p+8 = _; omega⟩⟩

private theorem len (j : ℕ) : (L j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [L,List.length_append,ih]; rfl

private lemma read {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j + 2) : a i = (L j).getD (i-1) 0 := by
  have stable : ∀ x y : ℕ, i ≤ x + 2 → x ≤ y →
      (L x).getD (i-1) 0 = (L y).getD (i-1) 0 := by
    intro x y hx hxy
    induction y, hxy using Nat.le_induction with
    | base => rfl
    | succ y le ih => rw [L,List.getD_append _ _ _ _ (by rw [len]; omega),ih]
  unfold a
  rcases le_total i j with h' | h'
  · exact stable _ _ (by omega) h'
  · exact (stable _ _ h h').symm

private lemma distinct : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have l := len (i+j)
  rw [read (j := i+j) hi (by omega),read (j := i+j) hj (by omega),
    List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at eq
  have := (inv _).1.getElem_inj_iff.mp eq
  omega

private lemma at_end (j : ℕ) : a (j+2) = (L j).getLastD 1 := by
  rw [read (j := j) (by omega) le_rfl]
  cases j with
  | zero => rfl
  | succ j =>
    rw [L,List.getD_append_right _ _ _ _ (by rw [len]; omega), len,
      show j+1+2-1-(j+2) = 0 by omega, List.getLastD_eq_getLast?, List.getLast?_concat]
    rfl

theorem main : OMA.R_oeis_a257313_R1_H2_R1_H1_R1.H2 := by
  refine ⟨distinct, fun n => (Nat.gcd (a (n+1)) (a n)).minFac, ?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = j + 2 := ⟨n-2,by omega⟩
  have nx : a (j+2+1) = pick (L j) := by
    rw [show j+2+1 = j+1+2 by omega, at_end, L]
    rw [List.getLastD_eq_getLast?, List.getLast?_concat]
    rfl
  dsimp only
  rw [nx,at_end]
  obtain ⟨_,_,big,odd⟩ := inv j
  obtain ⟨⟨q,_,e⟩,_,g⟩ := eligible (L j) big odd
  let p := (Nat.gcd (pick (L j)) ((L j).getLastD 1)).minFac
  have hp : p.Prime := Nat.minFac_prime g.ne'
  have pd : p ∣ (L j).getLastD 1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  refine ⟨hp, fun he => ?_, (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
    by rw [e]; omega, pd, ?_⟩
  · have d : 2 ∣ (L j).getLastD 1 := he ▸ pd
    obtain ⟨t,ht⟩ := odd
    omega
  intro r hr dr un
  have miss : r+8 ∉ L j := by
    intro mem
    obtain ⟨i,li,eq⟩ := List.getElem_of_mem mem
    apply un (i+1) (by omega)
    rw [read (j := j) (by omega) (by rw [len] at li; omega), Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ li,eq]
  have greater : 1 < (r+8).gcd ((L j).getLastD 1) :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd dr pd))
  exact Nat.sInf_le (s := {x : ℕ | (∃ p : ℕ, p.Prime ∧ x = p + 8) ∧ x ∉ L j ∧
    1 < x.gcd ((L j).getLastD 1)}) ⟨⟨r,hr,rfl⟩,miss,greater⟩

end OMA.P_oeis_a257313_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a257313_R1_H2_R1_H1_R1.H2 :=
  OMA.P_oeis_a257313_R1_H2_R1_H1_R1_H2.main
