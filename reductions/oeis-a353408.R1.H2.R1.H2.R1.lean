import OMAReductions.R_oeis_a353408_R1_H2_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a353408_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a353408
open scoped Classical
noncomputable section


private lemma old {x j k : ℕ} (hj : j ≤ k) (h : x ∈ terms j) : x ∈ terms k := by
  induction k, hj using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

private lemma appears {x k : ℕ} (h : x ∈ terms k) : ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
  induction k with
  | zero =>
    simp only [terms,List.mem_singleton] at h
    exact ⟨1,le_rfl,by rw [h]; rfl⟩
  | succ k ih =>
    rw [terms] at h
    rcases List.mem_cons.mp h with eq|h
    · exact ⟨k+2,by omega,by rw [eq]; rfl⟩
    · exact ih h

/-- A lower bound along a subsequence for the number of neighbors in the
static prime graph. There is no condition on the greedy trajectory. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → ∀ B : ℕ, ∃ X ≥ B,
    p + X.sqrt < ((range X).filter fun q =>
      q.Prime ∧ q % 12 = 11 ∧ (q+p).primeFactorsList.length = 2).card

/-- A density estimate, allowing an unbounded number of omissions. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ X ≥ B, ((range X).filter fun q =>
    q.Prime ∧ q % 12 = 11 ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = q).card ≤ X.sqrt

theorem main : H1 → H2 → OMA.R_oeis_a353408_R1_H2_R1.H2 := by
  rintro many ⟨B,holes⟩ p hp modp big
  by_contra missing
  obtain ⟨X,ge,lo⟩ := many p hp modp big B
  let S := (range X).filter fun q =>
    q.Prime ∧ q % 12 = 11 ∧ (q+p).primeFactorsList.length = 2
  let U := (range X).filter fun q =>
    q.Prime ∧ q % 12 = 11 ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ a n = q
  let V := S \ U
  have time (q : ℕ) (hq : q ∈ V) :
      ∃ k : ℕ, (terms k).headD 0 = q := by
    obtain ⟨s,u⟩ := mem_sdiff.mp hq
    obtain ⟨r,hprime,hm,_⟩ := mem_filter.mp s
    by_contra miss
    exact u (mem_filter.mpr ⟨r,hprime,hm,fun ⟨n,_,e⟩ => miss ⟨n-1,e⟩⟩)
  choose! k visit using time
  let F := fun q => OMA.S_oeis_a353408.next (terms (k q))
  have prop (q : ℕ) (hq : q ∈ V) : F q < p ∧ F q ∉ terms (k q) := by
    let l := terms (k q)
    let C := {m : ℕ | m.Prime ∧ m ∉ l ∧ (l.headD 0 + m).primeFactorsList.length = 2}
    have cand : p ∈ C := by
      refine ⟨hp,fun mem => missing (appears mem),?_⟩
      rw [show l.headD 0 = q from visit q hq]
      exact (mem_filter.mp (mem_sdiff.mp hq).1).2.2.2
    have mem : F q ∈ C := Nat.sInf_mem ⟨p,cand⟩
    refine ⟨lt_of_le_of_ne (Nat.sInf_le (s:=C) cand) ?_,mem.2.1⟩
    intro e
    exact missing ⟨k q+2,by omega,e⟩
  have prior (x y : ℕ) (hy : y ∈ V) (eq : F x = F y) : k y ≤ k x := by
    by_contra! lt
    apply (prop y hy).2
    rw [← eq]
    exact old (j:=k x+1) lt (by rw [terms]; exact List.mem_cons_self)
  have inj : Set.InjOn F V := by
    intro x hx y hy eq
    have e := le_antisymm (prior y x hx eq.symm) (prior x y hy eq)
    exact (visit x hx).symm.trans (by rw [e, visit y hy])
  have sub : V.image F ⊆ range p := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (prop q hq).1
  have cap := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at cap
  have cover : S ⊆ V ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact lo.not_ge ((card_le_card cover).trans
    ((card_union_le V U).trans (Nat.add_le_add cap (holes X ge))))

end
end OMA.R_oeis_a353408_R1_H2_R1_H2_R1
