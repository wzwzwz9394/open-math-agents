import OMAReductions.R_oeis_a399669_R2_H2_R1

-- Step oeis-a399669.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a399669.R2.H2.R1
-- Credit: @bdolan02
-- Reduction by @walterreade (https://lefttosolve.com/r/148666#reductions/oeis-a399669.R2.H2.R1.lean).
-- Jaspal Gupta's conjecture at https://oeis.org/A399669, stated by
-- @sturdy4days. This verifies a finite part of @perturbedmuffin's R2
-- criterion and is consistent with the broader sieve reported on the
-- A399669 board. The R1.H1 certificate for @dogaozden’s split concerns
-- the original claim through 345. Here the witnesses also meet the least-prime condition.
namespace LeastGoldbach

-- The pair at position i provides (l,q) for n = 108 + 3*i.
-- The excluded n = 165 has a dummy entry. We can drop the condition
-- on primality of 2*n-1 over the rest of this interval.
def choices : List (ℕ × ℕ) := [
  (5,37), (5,67), (5,37), (5,37), (7,79), (5,37), (5,97), (5,37),
  (5,37), (7,79), (5,37), (5,127), (5,67), (5,67), (7,79), (5,37),
  (5,37), (5,37), (5,97), (7,0), (5,67), (5,37), (5,37), (5,127),
  (7,79), (5,37), (5,37), (5,67), (5,37), (7,79), (5,67), (5,37),
  (5,37), (5,37), (11,211), (5,97), (5,37), (5,67), (5,37), (7,79),
  (5,37), (5,67), (5,37), (5,37), (7,331), (5,67), (5,37), (5,37),
  (5,67), (7,79), (5,97), (5,37), (5,67), (5,37), (7,79), (5,127),
  (5,67), (5,37), (5,67), (7,163), (5,37), (5,37), (5,67), (5,97),
  (7,79), (5,37), (5,37), (5,97), (5,127), (11,211), (5,37), (5,37),
  (5,37), (5,37), (7,163), (5,37), (5,67), (5,37), (5,67), (7,79),
  (5,37), (5,97), (5,37), (5,97), (7,79), (5,37), (5,127), (5,67),
  (5,37), (7,79), (5,67), (5,37), (5,37), (5,37), (7,163), (5,37),
  (5,37), (5,67), (5,37), (7,79)]

def test (i : ℕ) : Bool :=
  let n := 108 + 3*i
  let w := choices.getD i (0,0)
  let l := w.1
  let q := w.2
  let p := 2*n+2-q
  decide (n = 165 ∨ (l.Prime ∧ ¬ l ∣ 2*n ∧
    (∀ r : Fin l, r.val.Prime → r.val ∣ 2*n) ∧
    p.Prime ∧ q.Prime ∧ p + q = 2*n+2 ∧ l + 2 < q ∧ l ∣ q - 2))

set_option maxRecDepth 4096 in
theorem certificate : (List.range 100).all test = true := by decide +kernel

end LeastGoldbach

theorem OMA.solution : OMA.R_oeis_a399669_R2_H2_R1.H1 := by
  intro n hlo hhi h3 hne _
  let i := (n-108)/3
  have hi : i < 100 := by unfold i; omega
  have he : 108 + 3*i = n := by unfold i; omega
  have h := List.all_eq_true.mp LeastGoldbach.certificate i (List.mem_range.mpr hi)
  simp only [LeastGoldbach.test, he, decide_eq_true_eq] at h
  obtain ⟨hl,hd,hm,hp,hq,rest⟩ := h.resolve_left hne
  exact ⟨_,_,_,hl,hd,fun r hr hr' => hm ⟨r,hr'⟩ hr,hp,hq,rest⟩
