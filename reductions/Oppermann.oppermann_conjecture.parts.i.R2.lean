import FormalConjectures.Wikipedia.Oppermann

/-
# Record gaps and an extremal pair

For a strict record gap D beginning at r, H1 asks that
(D-3)(D-4) < r with truncated subtraction. This scale allows
the record from 113 to 127. No estimate on short-interval
prime counts is used in the transfer.

If a window is empty, the last prime p before it and the first
prime q after it are strictly outside both composite endpoints
for x at least three. A gap of length at least x+3 would give
a first such gap, necessarily a record contradicting H1.
Thus both primes must be exactly one unit outside the window.
H2 excludes just these consecutive pairs. Neither hypothesis
is claimed proved here.

Credit: @TheBeems
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R2

def H1 : Prop :=
  ∀ r s : ℕ, r.Prime → s.Prime → r < s →
    (∀ t : ℕ, r < t → t < s → ¬ t.Prime) →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b →
      (∀ t : ℕ, a < t → t < b → ¬ t.Prime) → a < r → b-a < s-r) →
    (s-r-3) * (s-r-4) < r

def H2 : Prop :=
  ∀ x : ℕ, 3 ≤ x → (x*(x-1)-1).Prime → (x^2+1).Prime →
    ∃ t : ℕ, x*(x-1)-1 < t ∧ t < x^2+1 ∧ t.Prime

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture.parts.i := by
  classical
  intro records extremal x hx
  by_cases he : x = 2
  · subst x
    exact ⟨3, by decide, by decide⟩
  have hx3 : 3 ≤ x := by omega
  have notPrimeMul (u v : ℕ) (hu : 1 < u) (hv : 1 < v) : ¬ (u*v).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp (dvd_mul_right u v) with h1 | heq
    · omega
    · have hl : u < u*v := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hv (by omega : 0 < u)
      exact hl.ne heq
  let a := x*(x-1)
  have hleft : ¬ a.Prime := notPrimeMul x (x-1) (by omega) (by omega)
  have hright : ¬ (x^2).Prime := by
    rw [pow_two]
    exact notPrimeMul _ _ (by omega) (by omega)
  have ha : 2 ≤ a := by
    exact le_trans (show 2 ≤ 3*2 by decide) (Nat.mul_le_mul hx3 (by omega))
  have width : a + x = x^2 := by
    dsimp [a]
    rw [pow_two, ← Nat.mul_succ, show (x - 1).succ = x by omega]
  let S := (Finset.range (a+1)).filter Nat.Prime
  have hS : S.Nonempty := ⟨2, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  let p := S.max' hS
  have hpS : p ∈ S := Finset.max'_mem S hS
  obtain ⟨hpR, hp⟩ := Finset.mem_filter.mp hpS
  have hpa : p < a := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hpR))
    (fun h => hleft (h ▸ hp))
  have hex : ∃ r : ℕ, a < r ∧ r.Prime := by
    obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (a+1)
    exact ⟨r, by omega, hpr⟩
  let q := Nat.find hex
  have hq : a < q ∧ q.Prime := Nat.find_spec hex
  have gap : ∀ t : ℕ, p < t → t < q → ¬ t.Prime := by
    intro t hpt htq ht
    by_cases hta : t ≤ a
    · have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩
      exact hpt.not_ge (Finset.le_max' S t htS)
    · exact (Nat.find_min hex htq) ⟨by omega, ht⟩
  by_cases inside : q < x^2
  · exact ⟨q, Finset.mem_Ioo.mpr ⟨hq.1, inside⟩, hq.2⟩
  exfalso
  have beyond : x^2 < q := lt_of_le_of_ne (by omega)
    (fun h => hright (h.symm ▸ hq.2))
  have bound : q-p < x+3 := by
    by_contra hn
    let P := fun r : ℕ => ∃ s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧
      (∀ t : ℕ, r < t → t < s → ¬ t.Prime) ∧ x+3 ≤ s-r
    have witness : ∃ r, P r := ⟨p,q,hp,hq.2,by omega,gap,by omega⟩
    let r := Nat.find witness
    have hr : r ≤ p := Nat.find_min' witness ⟨q,hp,hq.2,by omega,gap,by omega⟩
    have hspec : P r := Nat.find_spec witness
    obtain ⟨s,pr,ps,hrs,adj,long⟩ := hspec
    have recbd : (s-r-3)*(s-r-4) < r := by
      apply records r s pr ps hrs adj
      intro u v pu pv huv huv' hur
      by_contra h
      exact Nat.find_min witness hur ⟨v,pu,pv,huv,huv',by omega⟩
    have low : a ≤ (s-r-3)*(s-r-4) :=
      Nat.mul_le_mul (by omega : x ≤ s-r-3) (by omega : x-1 ≤ s-r-4)
    omega
  have ep : p = x*(x-1)-1 := by change p = a-1; omega
  have eq : q = x^2+1 := by omega
  obtain ⟨t,ht,ht',pt⟩ := extremal x hx3 (ep ▸ hp) (eq ▸ hq.2)
  exact gap t (ep.symm ▸ ht) (eq.symm ▸ ht') pt

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R2
