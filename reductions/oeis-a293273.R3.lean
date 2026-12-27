import OMAStatements.S_oeis_a293273
import Mathlib

-- Reduction oeis-a293273.R3 of A293273: a(n) is the smallest positive k <> n such that f(k) is divisible by f(n) where f = A005132, or 0 if no such k exists.
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a293273_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381459
-- Credit: @dchaplinsky for the alternating block verifier.
-- Source: https://lefttosolve.com/p/oeis-a293273
-- Credit: @yuka30240 for the observation on residues of long alternating runs.
-- Related growth question: https://arxiv.org/abs/2612.03291

/- The finite certificate checks the first 100000 indices and proves both
cutoffs are sharp. Its compressed runs carry no assumed values. For the
unbounded tail, avoiding a modulus forces frequent changes from the alternating
pattern. Telescoping the contributions of pairs of moves then forces either
quadratic growth along a subsequence or frequent consecutive subtractions. -/

namespace RecMask

theorem span (l r i : ℕ) :
    (((2^r - 1 : ℕ) <<< l).testBit i = true) ↔ l ≤ i ∧ i < l+r := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff,
    decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- Extending the quotient by three bits adds just the new bit at position 3r. -/
private theorem stride (r i : ℕ) :
    (((2^(3*r) - 1 : ℕ) / 7).testBit i = true) ↔ ∃ j < r, i = 3*j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have pos := Nat.two_pow_pos (3*r)
    have small : (2^(3*r) - 1 : ℕ) / 7 < 2^(3*r) := by omega
    have step : (2^(3*(r+1)) - 1 : ℕ) / 7 = (2^(3*r) - 1) / 7 + 2^(3*r) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, show (2:ℕ)^3 = 8 by decide]
      omega
    rw [step, ← Nat.or_two_pow_eq_add_of_lt small, Nat.testBit_or,
      Bool.or_eq_true_iff, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j,hj,e⟩ | e)
      · exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
      · exact ⟨r, Nat.lt_succ_self r, e.symm⟩
    · rintro ⟨j,hj,e⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
      · exact Or.inl ⟨j,lt,e⟩
      · exact Or.inr (by omega)

theorem triple (l r i : ℕ) :
    ((((2^(3*r) - 1 : ℕ) / 7) <<< l).testBit i = true) ↔ ∃ j < r, i = l + 3*j := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, stride]
  constructor
  · rintro ⟨h,j,hj,e⟩
    exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,e⟩
    exact ⟨by omega,j,hj,by omega⟩

end RecMask

namespace RecPairs
open scoped Classical

private theorem seen_succ (a : ℕ → ℕ) (k v : ℕ) :
    (∃ j ≤ k+1, a j = v) ↔ (∃ j ≤ k, a j = v) ∨ a (k+1) = v := by
  constructor
  · rintro ⟨j,hj,hv⟩
    by_cases h : j ≤ k
    · exact Or.inl ⟨j,h,hv⟩
    · exact Or.inr (by rwa [← show j = k+1 by omega])
  · rintro (⟨j,hj,hv⟩ | he)
    · exact ⟨j,by omega,hv⟩
    · exact ⟨k+1,le_rfl,he⟩

private theorem trace_pairs {a : ℕ → ℕ}
    (step : ∀ n : ℕ, a (n+1) = if n+1 < a n ∧ ¬∃ j ≤ n, a j = a n - (n+1)
      then a n - (n+1) else a n + (n+1))
    (n x r : ℕ) (start : a n = x) (le : r < x)
    (fresh : ∀ v, x-r ≤ v → v < x → ¬∃ j ≤ n, a j = v)
    (blocked : ∀ i < r, n+1+3*i < x → ∃ j ≤ n, a j = x-(n+1+3*i)) :
    (a (n+2*r) = x-r ∧ ∀ v, (∃ j ≤ n+2*r, a j = v) ↔
      (∃ j ≤ n, a j = v) ∨ (x-r ≤ v ∧ v < x) ∨ (x+n+1 ≤ v ∧ v < x+n+1+r)) ∧
    (∀ i < r, a (n+2*i+1) = x+n+1+i ∧ a (n+2*i+2) = x-1-i) := by
  induction r with
  | zero =>
    simp [start]
  | succ r ih =>
    obtain ⟨⟨hstart,seen⟩,earlier⟩ := ih (by omega)
      (fun v hv hl => fresh v (by omega) hl)
      (fun i hi => blocked i (by omega))
    have hplus : a (n+2*r+1) = x+n+1+r := by
      have fail : ¬ (n+2*r+1 < a (n+2*r) ∧ ¬∃ j ≤ n+2*r, a j = a (n+2*r) - (n+2*r+1)) := by
        rintro ⟨hlt,hnew⟩
        obtain ⟨j,hj,hv⟩ := blocked r (by omega) (by omega)
        exact hnew ⟨j,by omega,hv.trans (by omega)⟩
      rw [step (n+2*r), if_neg fail]
      clear fail
      rw [hstart]
      omega
    have hminus : a (n+2*r+1+1) = x-1-r := by
      have good : n+2*r+1+1 < a (n+2*r+1) ∧
          ¬∃ j ≤ n+2*r+1, a j = a (n+2*r+1) - (n+2*r+1+1) := by
        refine ⟨by omega, ?_⟩
        rintro ⟨j,hj,hv⟩
        have he : a j = x-1-r := by omega
        by_cases hjn : j ≤ n+2*r
        · rcases (seen _).mp ⟨j,hjn,he⟩ with hv'|hv'|hv'
          · exact fresh _ (by omega) (by omega) hv'
          · omega
          · omega
        · have hj' : j = n+2*r+1 := by omega
          subst j
          omega
      rw [step (n+2*r+1), if_pos good]
      omega
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [show n+2*(r+1) = n+2*r+1+1 by omega, hminus]
      omega
    · intro v
      rw [show n+2*(r+1) = n+2*r+1+1 by omega, seen_succ, seen_succ, hplus, hminus, seen]
      by_cases old : ∃ j ≤ n, a j = v
      · simp only [old, true_or]
      · simp only [old, false_or]
        omega
    · intro i hi
      by_cases h : i < r
      · exact earlier i h
      · have : i = r := by omega
        subst i
        exact ⟨hplus,hminus⟩

theorem run {a : ℕ → ℕ}
    (step : ∀ n : ℕ, a (n+1) = if n+1 < a n ∧ ¬∃ j ≤ n, a j = a n - (n+1)
      then a n - (n+1) else a n + (n+1))
    (n x r : ℕ) (start : a n = x) (le : r < x)
    (fresh : ∀ v, x-r ≤ v → v < x → ¬∃ j ≤ n, a j = v)
    (blocked : ∀ i < r, n+1+3*i < x → ∃ j ≤ n, a j = x-(n+1+3*i)) :
    a (n+2*r) = x-r ∧ ∀ v, (∃ j ≤ n+2*r, a j = v) ↔
      (∃ j ≤ n, a j = v) ∨ (x-r ≤ v ∧ v < x) ∨ (x+n+1 ≤ v ∧ v < x+n+1+r) :=
  (trace_pairs step n x r start le fresh blocked).1

theorem pairs {a : ℕ → ℕ}
    (step : ∀ n : ℕ, a (n+1) = if n+1 < a n ∧ ¬∃ j ≤ n, a j = a n - (n+1)
      then a n - (n+1) else a n + (n+1))
    (n x r : ℕ) (start : a n = x) (le : r < x)
    (fresh : ∀ v, x-r ≤ v → v < x → ¬∃ j ≤ n, a j = v)
    (blocked : ∀ i < r, n+1+3*i < x → ∃ j ≤ n, a j = x-(n+1+3*i)) :
    ∀ i < r, a (n+2*i+1) = x+n+1+i ∧ a (n+2*i+2) = x-1-i :=
  (trace_pairs step n x r start le fresh blocked).2

end RecPairs

namespace RecPage

theorem read (w : ℕ) (hw : 0 < w) (s : List ℕ) (v : ℕ) :
    (s.foldr (fun p u : ℕ => p % (2^w) ||| (u <<< w)) 0).testBit v =
      (s.getD (v/w) 0).testBit (v%w) := by
  induction s generalizing v with
  | nil => simp
  | cons p s ih =>
    rw [List.foldr_cons, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases h : v < w
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getD_cons_zero]
      simp [h, Nat.not_le.mpr h]
    · have h' := Nat.le_of_not_gt h
      rw [Nat.div_eq_sub_div hw h', List.getD_cons_succ, ih, ← Nat.mod_eq_sub_mod h']
      simp [h, h']

theorem add (w : ℕ) (hw : 0 < w) (s : List ℕ) (l mask v : ℕ)
    (idx : l/w < s.length) (size : mask < 2^(w-l%w)) :
    let i := l/w
    let out := s.set i ((s.getD i 0) ||| (mask <<< (l%w)))
    (out.getD (v/w) 0).testBit (v%w) =
      ((s.getD (v/w) 0).testBit (v%w) || (mask <<< l).testBit v) := by
  dsimp only
  have hl := Nat.mod_add_div l w
  have hv := Nat.mod_add_div v w
  by_cases same : l/w = v/w
  · rw [← same] at hv ⊢
    have cutoff : v ≥ l ↔ v%w ≥ l%w := by omega
    have offset : v - l = v%w - l%w := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self idx, Option.getD_some,
      Nat.testBit_or, Nat.testBit_shiftLeft, cutoff, offset]
  · have outside : (mask <<< l).testBit v = false := by
      by_cases h : l ≤ v
      · have nextPage : l/w+1 ≤ v/w :=
          Nat.lt_of_le_of_ne (Nat.div_le_div_right h) same
        have bound := Nat.mul_le_mul_left w nextPage
        rw [Nat.mul_add, Nat.mul_one] at bound
        have rem := Nat.mod_lt l hw
        have gap : w-l%w ≤ v-l := by omega
        have small := size.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two gap)
        simp [Nat.testBit_lt_two_pow small]
      · simp [h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne same, outside, Bool.or_false]

end RecPage

namespace RecRead
theorem slice {w l m v : ℕ} (hw : 0 < w) (sz : m < 2^(w-l%w))
    (h : (m <<< l).testBit v = true) :
    v/w = l/w ∧ (m <<< (l%w)).testBit (v%w) = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  have sm : v-l < w-l%w := by
    by_contra! hle
    have low := Nat.testBit_eq_false_of_lt
      (sz.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    exact Bool.false_ne_true (low.symm.trans h.2)
  have eql : v/w = l/w := by
    have ll : l/w ≤ v/w := Nat.div_le_div_right h.1
    have less : v/w < l/w+1 := by
      rw [Nat.div_lt_iff_lt_mul hw,Nat.add_mul,one_mul,mul_comm (l/w)]
      have := Nat.div_add_mod l w
      omega
    omega
  have dv := Nat.div_add_mod v w
  rw [eql] at dv
  have dl := Nat.div_add_mod l w
  refine ⟨eql,?_⟩
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff,decide_eq_true_eq,show v%w-l%w=v-l by omega]
  exact ⟨by omega,h.2⟩

theorem single (y v : ℕ) : ((1:ℕ) <<< y).testBit v = true ↔ y = v := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

theorem initial (w : ℕ) (_hw : 0 < w) (pages : ℕ) (v : ℕ) :
    ((1 :: List.replicate (pages-1) (0:ℕ)).getD (v/w) 0).testBit (v%w) = true ↔ v = 0 := by
  have div := Nat.div_add_mod v w
  cases h : v/w with
  | zero =>
    rw [h, mul_zero,zero_add] at div
    change (1:ℕ).testBit (v%w) = true ↔ _
    rw [div,show (1:ℕ) = 2^(0:ℕ) by decide,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
  | succ k =>
    have nz : v ≠ 0 := by intro e;rw [e,Nat.zero_div] at h;omega
    simp [List.getD,List.getElem?_replicate,nz]
    split <;> simp
end RecRead

namespace RecCover

private theorem subset_bit {b c v : ℕ} (h : b &&& c = c) (hc : c.testBit v = true) :
    b.testBit v = true := by
  have hh := congrArg (fun z : ℕ => z.testBit v) h
  simpa [Nat.testBit_and,hc] using hh

/-- Each new bit in the union comes from one of the listed closed intervals. -/
private theorem origin (rows : List (ℕ × ℕ × ℕ)) (u d : ℕ)
    (h : (rows.foldl (fun w r => w ||| ((2^(r.2.1+1-r.1)-1 : ℕ) <<< r.1)) u).testBit d = true) :
    u.testBit d = true ∨ ∃ l h z : ℕ, (l,h,z) ∈ rows ∧ l ≤ d ∧ d ≤ h := by
  induction rows generalizing u with
  | nil => exact .inl h
  | cons r rs ih =>
    obtain ⟨l,v,z⟩ := r
    rw [List.foldl_cons] at h
    rcases ih _ h with head | tail
    · change (u ||| ((2^(v+1-l)-1 : ℕ) <<< l)).testBit d = true at head
      rw [Nat.testBit_or,Bool.or_eq_true,RecMask.span] at head
      rcases head with old | ⟨lo,hi⟩
      · exact .inl old
      · exact .inr ⟨l,v,z,List.mem_cons_self,lo,by omega⟩
    · obtain ⟨x,y,q,mem,low,high⟩ := tail
      exact .inr ⟨x,y,q,List.mem_cons_of_mem _ mem,low,high⟩

/-- A row (l,h,z) witnesses a larger multiple of every positive d in [l,h]
by certifying that every value in [l*z,h*z] occurs by time N. The union
must cover [1,M] and the positive values of the prefix ending at P. -/
theorem cover {f : ℕ → ℕ} (zero : f 0 = 0) {N P M b c : ℕ}
    (endHits : ∀ v, (∃ j ≤ N, f j = v) ↔ b.testBit v = true)
    (prefixHits : ∀ v, (∃ j ≤ P, f j = v) ↔ c.testBit v = true)
    (rows : List (ℕ × ℕ × ℕ))
    (valid : (rows.all fun (l,h,z) =>
      let mask := (2^(h*z+1-l*z)-1 : ℕ) <<< (l*z)
      decide (l ≤ h ∧ 2 ≤ z ∧ b &&& mask = mask)) = true)
    (full : let need := (2^(M+1)-1 : ℕ) ||| c
            let hits := rows.foldl (fun u r => u ||| ((2^(r.2.1+1-r.1)-1 : ℕ) <<< r.1)) (1:ℕ)
            hits &&& need = need) :
    ∀ d : ℕ, 0 < d → (d ≤ M ∨ ∃ j ≤ P, f j = d) →
      ∃ k, 1 ≤ k ∧ k ≤ N ∧ d < f k ∧ d ∣ f k := by
  intro d hd req
  have needed : ((2^(M+1)-1 : ℕ) ||| c).testBit d = true := by
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact req.imp (fun h => by omega) (prefixHits d).mp
  obtain base | row := origin rows 1 d (subset_bit full needed)
  · rw [show (1:ℕ) = 2^(0:ℕ) by decide,Nat.testBit_two_pow,decide_eq_true_eq] at base
    omega
  obtain ⟨l,h,z,mem,low,high⟩ := row
  have hv := List.all_eq_true.mp valid _ mem
  change decide (l ≤ h ∧ 2 ≤ z ∧
    b &&& ((2^(h*z+1-l*z)-1 : ℕ) <<< (l*z)) = ((2^(h*z+1-l*z)-1 : ℕ) <<< (l*z))) = true at hv
  obtain ⟨_,hz,mask⟩ := of_decide_eq_true hv
  have bit : b.testBit (d*z) = true := by
    apply subset_bit mask
    rw [RecMask.span]
    have lower := Nat.mul_le_mul_right z low
    have upper := Nat.mul_le_mul_right z high
    omega
  obtain ⟨k,hk,eq⟩ := (endHits (d*z)).mpr bit
  have lt : d < d*z := by
    have h := Nat.mul_le_mul_left d hz
    omega
  have pos : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, zero] at eq
    omega
  exact ⟨k,pos,hk,eq.symm ▸ lt,⟨z,eq⟩⟩

end RecCover

namespace RecCheck

/-- If the quotient is constant at both ends, the interval (l,u]
contains no multiple of the positive divisor. -/
private theorem flat {d l u y : ℕ} (hd : 0 < d) (eq : l/d = u/d)
    (hy : l < y) (hu : y ≤ u) : ¬ d ∣ y := by
  intro dvd
  have bound : y/d ≤ l/d := by
    rw [eq]
    exact Nat.div_le_div_right hu
  have le := (Nat.le_div_iff_mul_le hd).mp bound
  rw [Nat.div_mul_cancel dvd] at le
  exact hy.not_ge le

/-- Two quotient comparisons exclude a multiple in the whole run of pairs. -/
theorem nohit {a : ℕ → ℕ} {n x r d : ℕ} (hr : r < x)
    (trace : ∀ i < r, a (n+2*i+1) = x+n+1+i ∧ a (n+2*i+2) = x-1-i)
    (hi : (x+n)/d=(x+n+r)/d) (lo : (x-1-r)/d=(x-1)/d)
    (hd : 0 < d) {j : ℕ} (h : n < j) (e : j ≤ n+2*r) : ¬ d ∣ a j := by
  let i := (j-n-1)/2
  have small : i < r := by dsimp [i]; omega
  obtain ⟨odd,even⟩ := trace i small
  have cases : j = n+2*i+1 ∨ j = n+2*i+2 := by dsimp [i]; omega
  rcases cases with first | second
  · rw [first,odd]
    exact flat hd hi (by omega) (by omega)
  · rw [second,even]
    exact flat hd lo (by omega) (by omega)

end RecCheck

namespace RecCheck
open scoped Classical

theorem evaluate {a : ℕ → ℕ} (zero : a 0 = 0)
    (step : ∀ n : ℕ, a (n+1) = if n+1 < a n ∧ ¬∃ j ≤ n, a j = a n - (n+1)
      then a n - (n+1) else a n + (n+1))
    (w pages : ℕ) (hw : 0 < w) (N P M : ℕ) (long short : List ℕ)
    (rows : List (ℕ × ℕ × ℕ)) :

  let push : List ℕ → ℕ → ℕ → List ℕ := fun b l mask =>
    b.set (l/w) ((b.getD (l/w) 0) ||| (mask <<< (l%w)))
  let act : ℕ × ℕ × List ℕ → ℕ → ℕ × ℕ × List ℕ := fun st r =>
    let n := st.1
    let x := st.2.1
    let b := st.2.2
    if r = 0 then
      let z := x-(n+1)
      let y := if z = 0 ∨ (b.getD (z/w) 0).testBit (z%w) = true then x+(n+1) else z
      if y/w < b.length ∧
          (n+1 ≠ 90742 ∨ y = 377409) ∧ (n+1 ≠ N ∨ y = 3396681) ∧
          (y%377409 ≠ 0 ∨ n+1 = 90742 ∨ n+1 = N) ∧
          (y%349511 ≠ 0 ∨ y = 349511) then (n+1,y,push b y 1) else st
    else
      let k := min r ((x+1-n)/3)
      let l := x+2-(n+3*k)
      let small := x-r
      let big := x+n+1
      let mask := 2^r-1
      let block := (2^(3*k)-1)/7
      let window := block <<< (l%w)
      if r < x ∧ (n+2*r < 90742 ∨ 90742 ≤ n) ∧ (n+2*r < N ∨ N ≤ n) ∧
          (x+n)/377409=(x+n+r)/377409 ∧ (x-1-r)/377409=(x-1)/377409 ∧
          (x+n)/349511=(x+n+r)/349511 ∧ (x-1-r)/349511=(x-1)/349511 ∧
          small/w < b.length ∧ big/w < b.length ∧
          r+small%w ≤ w ∧ r+big%w ≤ w ∧ 3*k+l%w ≤ w ∧
          b.getD (small/w) 0 &&& (mask <<< (small%w)) = 0 ∧
          b.getD (l/w) 0 &&& window = window then
        (n+2*r,small,push (push b small mask) big mask)
      else st
  let init : ℕ × ℕ × List ℕ := (0,0,1 :: List.replicate (pages-1) 0)

  let out := long.foldl act init
  let pre := short.foldl act init
  let b := out.2.2.foldr (fun p u : ℕ => p % (2^w) ||| (u <<< w)) 0
  let c := pre.2.2.foldr (fun p u : ℕ => p % (2^w) ||| (u <<< w)) 0
  let need := (2^(M+1)-1 : ℕ) ||| c
  let hits := rows.foldl (fun u r => u ||| ((2^(r.2.1+1-r.1)-1 : ℕ) <<< r.1)) (1:ℕ)
  (out.1 = N ∧ pre.1 = P ∧ (rows.all fun (l,h,z) =>
    let mask := (2^(h*z+1-l*z)-1 : ℕ) <<< (l*z)
    decide (l ≤ h ∧ 2 ≤ z ∧ b &&& mask = mask)) = true ∧ hits &&& need = need) →
  (∀ d : ℕ, 0 < d → (d ≤ M ∨ ∃ j ≤ P, a j = d) →
    ∃ k, 1 ≤ k ∧ k ≤ N ∧ d < a k ∧ d ∣ a k) ∧
    ∀ j, 1 ≤ j → j ≤ N →
      (j = 90742 → a j = 377409) ∧ (j = N → a j = 3396681) ∧
      (377409 ∣ a j → j = 90742 ∨ j = N) ∧
      (349511 ∣ a j → a j = 349511) := by
  intro push act init out pre b c need hits
  rintro ⟨hl,hs,valid,full⟩
  let audited (n : ℕ) := ∀ j, 1 ≤ j → j ≤ n →
      (j = 90742 → a j = 377409) ∧ (j = N → a j = 3396681) ∧
      (377409 ∣ a j → j = 90742 ∨ j = N) ∧
      (349511 ∣ a j → a j = 349511)
  let good : ℕ × ℕ × List ℕ → Prop := fun st =>
    audited st.1 ∧ a st.1 = st.2.1 ∧ ∀ v, (∃ j ≤ st.1, a j = v) ↔
      (st.2.2.getD (v/w) 0).testBit (v%w) = true
  have ginit : good init := by
    refine ⟨?_,zero,?_⟩
    · intro j hj hj0;change j ≤ 0 at hj0;omega
    intro v
    dsimp only [init]
    rw [RecRead.initial w hw]
    simp [zero,eq_comm]
  have keep (st : ℕ × ℕ × List ℕ) (r : ℕ) (h : good st) : good (act st r) := by
    rcases st with ⟨n,x,s⟩
    change audited n ∧ a n = x ∧ ∀ v, (∃ j ≤ n, a j = v) ↔ (s.getD (v/w) 0).testBit (v%w) = true at h
    obtain ⟨audit,start,seen⟩ := h
    by_cases rr : r = 0
    · subst r
      let z := x-(n+1)
      let y := if z = 0 ∨ (s.getD (z/w) 0).testBit (z%w) = true then x+(n+1) else z
      have hy : a (n+1) = y := by
        rw [step,start]
        dsimp only [y,z]
        split_ifs with ha hb hb
        · rcases hb with e|e
          · omega
          · exact (ha.2 ((seen _).mpr e)).elim
        · rfl
        · rfl
        · exact (ha ⟨by omega,fun e => hb (.inr ((seen _).mp e))⟩).elim
      change good (if y/w < s.length ∧
          (n+1 ≠ 90742 ∨ y = 377409) ∧ (n+1 ≠ N ∨ y = 3396681) ∧
          (y%377409 ≠ 0 ∨ n+1 = 90742 ∨ n+1 = N) ∧
          (y%349511 ≠ 0 ∨ y = 349511) then (n+1,y,push s y 1) else (n,x,s))
      split
      next idx =>
        obtain ⟨idx,first,last,hit,other⟩ := idx
        refine ⟨?_,hy,?_⟩
        · change audited (n+1)
          intro j hj hj1
          rcases lt_or_eq_of_le hj1 with lt|rfl
          · exact audit j hj (by omega)
          rw [hy]
          exact ⟨fun h => first.resolve_left (not_not.mpr h),
            fun h => last.resolve_left (not_not.mpr h),
            fun h => hit.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd h)),
            fun h => other.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd h))⟩
        clear first last hit other
        intro v
        have size : 1 < 2^(w-y%w) := one_lt_pow₀ (by decide) (by have := Nat.mod_lt y hw; omega)
        have write := RecPage.add w hw s y 1 v idx size
        change (∃ j ≤ n+1, a j = v) ↔ ((push s y 1).getD (v/w) 0).testBit (v%w) = true
        dsimp only [push]
        rw [write,Bool.or_eq_true,RecRead.single,← seen]
        constructor
        · rintro ⟨j,hj,e⟩
          rcases lt_or_eq_of_le hj with hj|rfl
          · exact .inl ⟨j,by omega,e⟩
          · exact .inr (hy.symm.trans e)
        · rintro (⟨j,hj,e⟩|e)
          · exact ⟨j,by omega,e⟩
          · exact ⟨n+1,le_rfl,hy.trans e⟩
      next => exact ⟨audit,start,seen⟩
    let k := min r ((x+1-n)/3)
    let l := x+2-(n+3*k)
    let small := x-r
    let big := x+n+1
    let mask := 2^r-1
    let block := (2^(3*k)-1)/7
    let window := block <<< (l%w)
    have ff : act (n,x,s) r = if r < x ∧ (n+2*r < 90742 ∨ 90742 ≤ n) ∧ (n+2*r < N ∨ N ≤ n) ∧
          (x+n)/377409=(x+n+r)/377409 ∧ (x-1-r)/377409=(x-1)/377409 ∧
          (x+n)/349511=(x+n+r)/349511 ∧ (x-1-r)/349511=(x-1)/349511 ∧
          small/w < s.length ∧ big/w < s.length ∧
          r+small%w ≤ w ∧ r+big%w ≤ w ∧ 3*k+l%w ≤ w ∧
          s.getD (small/w) 0 &&& (mask <<< (small%w)) = 0 ∧
          s.getD (l/w) 0 &&& window = window then
        (n+2*r,small,push (push s small mask) big mask) else (n,x,s) := by
      dsimp only [act];rw [if_neg rr]
    rw [ff]
    split
    next h =>
      obtain ⟨lt,first,last,hi1,lo1,hi2,lo2,ii,jj,ls,lb,lk,free,past⟩ := h
      have mark (trace : ∀ i < r, a (n+2*i+1) = x+n+1+i ∧ a (n+2*i+2) = x-1-i) : audited (n+2*r) := by
        intro j hj hj1
        by_cases earlier : j ≤ n
        · exact audit j hj earlier
        have d := nohit lt trace hi1 lo1 (by decide) (lt_of_not_ge earlier) hj1
        have e := nohit lt trace hi2 lo2 (by decide) (lt_of_not_ge earlier) hj1
        exact ⟨fun h => by clear * - first earlier hj1 h; omega,
          fun h => by clear * - last earlier hj1 h; omega,
          fun h => (d h).elim,fun h => (e h).elim⟩
      clear first last hi1 lo1 hi2 lo2
      have below : mask < 2^r := by dsimp [mask];have := Nat.two_pow_pos r;omega
      have ss : mask < 2^(w-small%w) := below.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have sb : mask < 2^(w-big%w) := below.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have sk : block < 2^(w-l%w) := by
        apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3*k ≤ w-l%w by omega))
        dsimp only [block]
        have := Nat.two_pow_pos (3*k)
        omega
      have fresh : ∀ v, x-r ≤ v → v < x → ¬∃ j ≤ n, a j = v := by
        intro v lower upper hit
        have hh : (mask <<< small).testBit v = true :=
          (RecMask.span (x-r) r v).mpr ⟨lower,by omega⟩
        obtain ⟨same,bit⟩ := RecRead.slice hw ss hh
        have vh := (seen _).mp hit
        rw [same] at vh
        have f := congrArg (fun z : ℕ => z.testBit (v%w)) free
        simp only [Nat.testBit_and,bit,vh] at f
        simp at f
      have blocked : ∀ i < r, n+1+3*i < x → ∃ j ≤ n, a j = x-(n+1+3*i) := by
        intro i ir ip
        have h : (block <<< l).testBit (x-(n+1+3*i)) = true := by
          apply (RecMask.triple _ k _).mpr
          dsimp [l,k]
          exact ⟨min r ((x+1-n)/3)-1-i,by omega,by omega⟩
        obtain ⟨same,bit⟩ := RecRead.slice hw sk h
        apply (seen _).mpr
        rw [same]
        have eq := congrArg (fun z : ℕ => z.testBit ((x-(n+1+3*i))%w)) past
        change window.testBit ((x-(n+1+3*i))%w) = true at bit
        simpa [Nat.testBit_and,bit] using eq
      obtain ⟨value,all⟩ := RecPairs.run step n x r start lt fresh blocked
      refine ⟨mark (RecPairs.pairs step n x r start lt fresh blocked),value,?_⟩
      intro v
      have idx : big/w < (push s small mask).length := by simpa [push] using jj
      have hi := RecPage.add w hw (push s small mask) big mask v idx sb
      have lo := RecPage.add w hw s small mask v ii ss
      change (∃ j ≤ n+2*r, a j = v) ↔
        ((push (push s small mask) big mask).getD (v/w) 0).testBit (v%w) = true
      dsimp only [push] at hi ⊢
      rw [all,seen,hi,lo,Bool.or_eq_true,Bool.or_eq_true]
      dsimp only [small,big,mask]
      rw [RecMask.span,RecMask.span,Nat.sub_add_cancel lt.le,or_assoc]
    next => exact ⟨audit,start,seen⟩
  have fold (l : List ℕ) (st) (h : good st) : good (l.foldl act st) := by
    induction l generalizing st with
    | nil => exact h
    | cons r rs ih => exact ih _ (keep st r h)
  have read (l : List ℕ) (v : ℕ) :
      (∃ j ≤ (l.foldl act init).1, a j = v) ↔
      ((l.foldl act init).2.2.foldr (fun p u : ℕ => p % (2^w) ||| (u <<< w)) 0).testBit v = true := by
    rw [RecPage.read w hw]
    exact (fold l init ginit).2.2 v
  refine ⟨?_,?_⟩
  case refine_2 =>
    change audited N
    rw [← hl]
    exact (fold long init ginit).1
  apply RecCover.cover zero (M := M) (b:=b) (c:=c) _ _ rows valid full
  · rw [← hl];exact read long
  · rw [← hs];exact read short
end RecCheck

namespace RecCheck
open scoped Classical

/- A zero runs the ordinary recurrence once. A positive entry r checks and
executes r consecutive addition/subtraction pairs. The last table gives
intervals [l,h] with multipliers z where every value from l*z to h*z occurs. -/
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 16384 in
theorem finite {a : ℕ → ℕ} (zero : a 0 = 0)
    (step : ∀ n : ℕ, a (n+1) = if n+1 < a n ∧ ¬∃ j ≤ n, a j = a n - (n+1)
      then a n - (n+1) else a n + (n+1)) :
    (∀ d : ℕ, 0 < d → (d ≤ 349510 ∨ ∃ j ≤ 100000, a j = d) →
      ∃ k, 1 ≤ k ∧ k ≤ 2940917 ∧ d < a k ∧ d ∣ a k) ∧
    ∀ j, 1 ≤ j → j ≤ 2940917 →
      (j = 90742 → a j = 377409) ∧ (j = 2940917 → a j = 3396681) ∧
      (377409 ∣ a j → j = 90742 ∨ j = 2940917) ∧
      (349511 ∣ a j → a j = 349511) := by
  exact evaluate zero step 524288 36 (by decide) 2940917 100000 349510
    [
    0,0,1,0,0,5,0,0,2,0,4,0,0,2,0,13,0,0,5,0,11,0,0,4,0,0,0,0,0,2,0,0,4,0,
    1,0,0,1,0,17,0,0,6,0,1,0,0,1,0,0,1,0,13,0,0,5,0,25,0,0,9,0,0,15,0,0,6,0,
    7,0,18,0,0,7,0,15,0,0,6,0,0,21,0,0,8,0,0,73,0,0,25,0,3,0,10,0,0,4,0,1,0,1,
    0,0,1,0,34,0,0,12,0,0,56,0,0,21,0,0,99,0,0,34,0,2,0,0,1,0,6,0,12,0,0,0,0,6,
    0,0,0,23,0,0,8,0,142,0,0,48,0,0,81,0,0,28,0,15,0,0,6,0,3,0,1,0,0,1,0,0,0,24,
    0,0,9,0,12,0,74,0,0,25,0,13,0,1,0,0,0,7,0,0,5,0,22,0,0,8,0,38,0,17,0,0,6,0,
    7,0,0,0,1,0,105,0,0,39,0,0,67,0,0,23,0,0,367,0,0,123,0,0,9,0,0,0,11,0,11,0,28,0,
    126,0,0,43,0,7,0,0,3,0,4,0,11,0,4,0,0,0,9,0,0,39,0,22,0,0,8,0,2,0,5,0,0,2,
    0,96,0,0,33,0,0,73,0,0,25,0,0,301,0,0,101,0,0,213,0,0,72,0,0,198,0,0,70,0,38,0,136,0,
    0,46,0,7,0,0,3,0,11,0,88,0,110,0,0,37,0,11,0,7,0,0,0,12,0,0,29,0,49,0,0,17,0,0,
    86,0,0,29,0,33,0,0,12,0,25,0,31,0,14,0,0,5,0,46,0,0,0,1,0,25,0,4,0,0,2,0,235,0,
    0,79,0,0,201,0,0,68,0,0,141,0,0,48,0,3,0,124,0,0,42,0,0,278,0,0,102,0,0,116,0,0,55,0,
    0,524,0,0,175,0,0,6,0,0,0,8,0,11,0,2,0,76,0,0,26,0,59,0,116,0,0,39,0,0,184,0,0,62,
    0,0,209,0,0,70,0,49,0,16,0,0,6,0,13,0,1,0,0,1,0,40,0,0,0,1,0,10,0,0,4,0,0,26,
    0,22,0,0,8,0,9,0,14,0,0,5,0,0,42,0,0,15,0,77,0,0,26,0,0,9,0,68,0,0,23,0,10,0,
    0,4,0,0,49,0,0,0,1,0,17,0,29,0,0,10,0,86,0,0,29,0,0,3,0,11,0,0,0,14,0,0,195,0,
    0,66,0,0,192,0,0,65,0,0,213,0,0,72,0,0,518,0,0,173,0,7,0,720,0,0,241,0,0,811,0,0,271,0,
    0,27,0,0,0,29,0,2,0,109,0,0,37,0,2,0,11,0,0,0,0,5,0,0,0,0,0,8,0,0,3,0,0,0,
    0,9,0,3,0,0,0,8,0,0,15,0,0,255,0,0,86,0,0,111,0,0,38,0,0,191,0,0,64,0,0,23,0,0,
    8,0,82,0,125,0,0,42,0,0,163,0,0,55,0,0,116,0,0,39,0,282,0,1,0,0,1,0,2,0,40,0,0,14,
    0,27,0,29,0,0,10,0,0,64,0,0,22,0,6,0,0,0,0,4,0,0,56,0,0,19,0,0,56,0,35,0,0,12,
    0,0,89,0,0,30,0,89,0,77,0,0,26,0,30,0,40,0,0,14,0,91,0,0,0,1,0,30,0,0,0,1,0,11,
    0,0,0,1,0,97,0,0,33,0,0,0,0,0,0,0,3,0,42,0,2,0,10,0,1,0,0,0,0,16,0,0,26,0,
    0,0,0,0,0,12,0,0,0,71,0,30,0,0,0,4,0,3,0,14,0,0,0,0,6,0,0,100,0,2,0,0,0,37,
    0,0,832,0,0,278,0,11,0,309,0,0,104,0,0,4,0,0,0,6,0,0,10,0,628,0,0,210,0,0,302,0,0,101,
    0,0,427,0,0,172,0,0,17,0,0,0,19,0,0,0,926,0,0,309,0,0,1210,0,0,404,0,106,0,0,36,0,0,4,
    0,33,0,0,0,36,0,0,30,0,49,0,0,0,61,0,0,0,167,0,0,56,0,0,237,0,0,80,0,0,173,0,0,58,
    0,11,0,0,4,0,0,61,0,163,0,0,55,0,0,13,0,0,0,15,0,0,0,161,0,0,54,0,75,0,0,26,0,53,
    0,26,0,1029,0,0,344,0,0,446,0,0,149,0,55,0,0,0,0,20,0,0,30,0,20,0,0,0,32,0,0,123,0,141,
    0,0,48,0,26,0,27,0,0,10,0,56,0,0,0,1,0,42,0,43,0,0,15,0,0,57,0,0,20,0,84,0,0,29,
    0,0,0,85,0,0,29,0,61,0,110,0,0,37,0,166,0,0,56,0,0,30,0,0,0,0,12,0,0,54,0,1,0,0,
    0,21,0,0,84,0,0,29,0,0,53,0,5,0,0,0,24,0,7,0,252,0,0,85,0,0,49,0,0,0,0,18,0,0,
    0,1,0,0,0,0,5,0,0,0,3,0,2,0,0,1,0,296,0,0,0,1,0,17,0,0,0,1,0,13,0,0,0,1,
    0,154,0,1,0,0,1,0,153,0,0,0,1,0,932,0,0,311,0,0,439,0,0,199,0,0,487,0,0,163,0,0,273,0,
    0,143,0,0,162,0,0,66,0,0,32,0,0,11,0,0,347,0,0,215,0,0,156,0,0,53,0,0,854,0,0,285,0,0,
    365,0,0,122,0,2,0,0,1,0,0,1,0,2627,0,0,876,0,0,280,0,0,0,282,0,0,0,50,0,0,0,0,87,0,
    0,0,0,36,0,0,13,0,249,0,53,0,0,0,138,0,36,0,128,0,0,0,0,44,0,0,0,180,0,0,0,182,0,0,
    125,0,191,0,0,0,234,0,0,0,362,0,0,0,364,0,0,0,21,0,0,0,0,38,0,0,0,28,0,19,0,0,7,0,
    3,0,782,0,0,261,0,0,922,0,0,128,0,0,43,0,0,77,0,71,0,371,0,0,21,0,0,7,0,8,0,71,0,0,
    374,0,0,125,0,11,0,0,4,0,20,0,66,0,0,0,0,24,0,0,67,0,10,0,0,0,34,0,0,21,0,60,0,0,
    21,0,53,0,93,0,0,32,0,76,0,0,26,0,125,0,268,0,242,0,0,81,0,4,0,0,0,0,0,0,2,0,0,235,
    0,40,0,0,14,0,639,0,341,0,0,114,0,533,0,111,0,0,38,0,157,0,24,0,0,9,0,69,0,0,0,1,0,9,
    0,13,0,0,5,0,102,0,0,0,1,0,21,0,50,0,0,17,0,94,0,0,0,1,0,40,0,1,0,0,1,0,0,40,
    0,0,14,0,0,0,0,0,2,0,0,131,0,1,0,0,1,0,409,0,0,0,1,0,14,0,0,0,1,0,85,0,15,0,
    0,6,0,32,0,0,11,0,41,0,0,14,0,10,0,0,27,0,1,0,0,0,41,0,0,14,0,0,57,0,0,20,0,0,
    12,0,0,233,0,19,0,0,0,98,0,0,286,0,1,0,0,0,98,0,18,0,9,0,0,0,0,0,18,0,0,0,862,0,
    0,289,0,0,1042,0,0,348,0,0,1383,0,0,475,0,1,0,0,1,0,29,0,0,311,0,0,104,0,0,15,0,0,0,17,
    0,0,0,222,0,0,75,0,0,93,0,0,32,0,0,696,0,0,233,0,0,336,0,0,113,0,0,352,0,0,118,0,0,564,
    0,0,189,0,0,978,0,0,38,0,0,13,0,0,256,0,0,3186,0,0,1063,0,0,1322,0,0,441,0,12,0,982,0,0,328,
    0,0,198,0,0,67,0,0,921,0,0,308,0,0,13,0,0,0,15,0,27,0,35,0,0,12,0,7,0,63,0,0,22,0,
    15,0,102,0,0,0,0,36,0,0,12,0,0,3,0,0,1,0,10,0,0,142,0,68,0,101,0,0,0,57,0,0,52,0,
    17,0,0,0,36,0,0,69,0,132,0,0,45,0,0,25,0,0,9,0,26,0,33,0,0,12,0,0,9,0,0,4,0,11,
    0,46,0,0,16,0,181,0,78,0,0,27,0,0,66,0,0,23,0,76,0,0,0,1,0,9,0,0,0,1,0,40,0,0,
    14,0,0,0,1,0,1,0,0,0,1,0,23,0,139,0,108,0,0,37,0,8,0,0,3,0,4,0,0,0,965,0,0,322,
    0,129,0,503,0,0,168,0,0,245,0,0,0,70,0,0,0,21,0,0,0,23,0,0,0,16,0,0,0,18,0,0,89,0,
    205,0,0,53,0,0,18,0,0,0,0,100,0,0,34,0,0,42,0,0,15,0,0,5,0,0,2,0,24,0,0,14,0,66,
    0,120,0,0,41,0,10,0,39,0,926,0,0,240,0,0,80,0,0,0,417,0,0,140,0,0,0,537,0,0,180,0,0,596,
    0,0,199,0,0,441,0,0,148,0,0,56,0,0,19,0,52,0,0,18,0,2,0,0,1,0,47,0,26,0,0,1384,0,0,
    462,0,174,0,0,0,0,60,0,0,25,0,1,0,0,0,11,0,0,18,0,125,0,0,0,133,0,0,0,11,0,0,0,0,
    22,0,0,0,325,0,690,0,0,231,0,257,0,102,0,0,35,0,0,144,0,0,49,0,0,334,0,0,112,0,0,267,0,0,
    90,0,3,0,0,0,0,3,0,0,191,0,0,64,0,0,317,0,148,0,0,50,0,257,0,301,0,0,101,0,294,0,0,99,
    0,204,0,1,0,0,1,0,0,29,0,0,10,0,0,7,0,0,3,0,4,0,89,0,0,0,0,31,0,0,31,0,0,0,
    0,12,0,0,362,0,14,0,0,0,136,0,0,286,0,38,0,0,0,135,0,0,853,0,505,0,0,169,0,250,0,0,0,1,
    0,510,0,1,0,0,1,0,207,0,44,0,0,15,0,901,0,11,0,0,4,0,617,0,0,0,1,0,694,0,0,0,1,0,
    27,0,0,0,1,0,16,0,0,0,1,0,2,0,0,0,1,0,122,0,0,41,0,0,605,0,0,202,0,0,1499,0,0,501,
    0,0,514,0,0,178,0,0,691,0,0,240,0,0,1596,0,0,971,0,0,231,0,0,0,87,0,0,29,0,0,75,0,27,0,
    0,99,0,0,0,101,0,229,0,0,1606,0,0,536,0,0,2181,0,0,728,0,0,273,0,0,92,0,0,809,0,0,270,0,0,
    264,0,0,89,0,0,6013,0,0,2005,0,0,1020,0,0,341,0,0,1299,0,0,434,0,0,2272,0,0,758,0,0,1743,0,0,582,
    0,715,0,242,0,0,81,0,0,19,0,0,0,21,0,0,7,0,1,0,0,0,5,0,0,5,0,50,0,0,17,0,0,34,
    0,0,12,0,0,209,0,0,70,0,82,0,398,0,0,133,0,11,0,662,0,0,0,1,0,219,0,22,0,444,0,0,149,0,
    241,0,0,0,1,0,20,0,120,0,0,41,0,79,0,35,0,0,12,0,5,0,0,2,0,95,0,0,32,0,0,108,0,234,
    0,0,0,0,80,0,68,0,53,0,1,0,0,0,20,0,0,100,0,26,0,0,0,61,0,56,0,0,19,0,56,0,0,0,
    325,0,0,109,0,0,105,0,0,36,0,2,0,131,0,0,44,0,178,0,0,60,0,0,0,377,0,0,126,0,0,114,0,0,
    39,0,318,0,554,0,0,185,0,0,150,0,0,51,0,327,0,0,110,0,0,0,20,0,0,0,0,37,0,0,38,0,0,13,
    0,57,0,0,0,649,0,0,217,0,0,60,0,0,0,62,0,0,0,24,0,0,0,26,0,0,13,0,161,0,0,54,0,155,
    0,585,0,0,196,0,0,462,0,0,155,0,0,167,0,0,56,0,107,0,561,0,0,188,0,148,0,249,0,0,84,0,0,867,
    0,0,290,0,486,0,0,163,0,0,0,2996,0,0,88,0,0,30,0,0,839,0,0,28,0,0,0,30,0,0,239,0,0,80,
    0,42,0,0,513,0,0,172,0,0,138,0,0,47,0,230,0,1536,0,0,513,0,50,0,34,0,0,0,52,0,0,202,0,1,
    0,0,0,70,0,0,19,0,54,0,0,0,62,0,0,129,0,37,0,0,0,82,0,0,89,0,1,0,0,0,32,0,0,101,
    0,0,34,0,21,0,97,0,347,0,0,116,0,4,0,0,2,0,74,0,198,0,822,0,0,275,0,90,0,260,0,0,87,0,
    42,0,179,0,0,60,0,176,0,216,0,0,39,0,0,13,0,24,0,61,0,13,0,195,0,0,66,0,517,0,398,0,0,133,
    0,0,117,0,0,40,0,624,0,0,209,0,0,15,0,799,0,0,267,0,0,256,0,0,86,0,26,0,673,0,0,225,0,120,
    0,0,41,0,146,0,0,655,0,0,219,0,24,0,105,0,0,36,0,179,0,19,0,0,7,0,141,0,0,0,1,0,47,0,
    0,16,0,1,0,0,1,0,45,0,0,36,0,1,0,0,0,15,0,0,21,0,0,0,0,9,0,0,26,0,171,0,0,58,
    0,203,0,0,0,1,0,96,0,0,0,1,0,242,0,287,0,0,96,0,0,35,0,0,12,0,374,0,143,0,0,48,0,0,
    48,0,0,17,0,0,43,0,0,15,0,92,0,22,0,0,8,0,78,0,0,27,0,11,0,120,0,0,41,0,0,211,0,0,
    71,0,0,283,0,0,95,0,0,841,0,0,281,0,0,8,0,0,0,0,0,11,0,29,0,0,393,0,1,0,0,0,134,0,
    49,0,1,0,0,0,19,0,0,0,105,0,0,36,0,0,54,0,50,0,0,0,19,0,0,21,0,0,47,0,0,16,0,0,
    2,0,82,0,57,0,0,20,0,14,0,1003,0,0,0,0,336,0,13,0,840,0,0,0,0,282,0,127,0,506,0,0,0,0,
    170,0,0,1105,0,0,369,0,0,7350,0,0,2451,0,0,861,0,0,135,0,0,45,0,742,0,0,0,331,0,0,0,333,0,0,
    0,100,0,0,0,102,0,0,0,40,0,0,0,42,0,0,0,12,0,0,0,14,0,0,0,214,0,0,0,216,0,0,0,1287,
    0,0,430,0,0,1590,0,0,531,0,0,389,0,0,130,0,0,341,0,0,114,0,0,20,0,0,0,22,0,0,0,44,0,0,
    15,0,34,0,1875,0,0,626,0,0,3699,0,0,1234,0,0,585,0,0,196,0,0,172,0,0,58,0,0,643,0,0,215,0,0,
    330,0,0,111,0,106,0,13144,0,0,4382,0,0,3265,0,0,1089,0,0,298,0,0,0,300,0,0,0,1801,0,0,601,0,0,9388,
    0,0,3130,0,80,0,637,0,0,0,665,0,140,0,0,328,0,0,0,330,0,0,5,0,816,0,0,0,819,0,0,14,0,0,
    0,16,0,0,27,0,14,0,465,0,0,0,439,0,0,0,329,0,0,0,331,0,0,2,0,220,0,0,0,222,0,0,13,0,
    629,0,0,0,163,0,0,55,0,0,341,0,61,0,0,21,0,0,89,0,300,0,0,101,0,0,0,458,0,0,0,460,0,0,
    20,0,381,0,0,0,389,0,0,34,0,42,0,0,0,0,107,0,0,0,1782,0,4617,0,0,1540,0,0,125,0,0,0,127,0,
    0,83,0,0,28,0,115,0,0,1547,0,0,516,0,0,255,0,0,86,0,0,238,0,0,80,0,0,2151,0,0,718,0,0,578,
    0,0,193,0,656,0,139,0,0,47,0,1,0,116,0,0,39,0,2,0,37,0,0,13,0,7,0,8,0,0,3,0,116,0,
    151,0,0,51,0,259,0,1,0,0,1,0,41,0,38,0,0,13,0,38,0,1,0,0,1,0,283,0,616,0,0,206,0,0,
    154,0,0,52,0,363,0,37,0,0,13,0,0,14,0,0,5,0,30,0,1,0,0,1,0,42,0,0,0,1,0,146,0,0,
    0,1,0,90,0,15,0,0,6,0,114,0,0,39,0,0,305,0,1,0,0,1,0,99,0,1,0,0,1,0,13,0,9,0,
    0,4,0,88,0,0,30,0,12,0,28,0,0,0,0,11,0,0,105,0,878,0,0,155,0,0,52,0,0,14,0,69,0,0,
    0,1,0,368,0,218,0,0,73,0,74,0,420,0,0,141,0,186,0,0,0,1,0,276,0,646,0,0,216,0,164,0,272,0,
    0,91,0,0,177,0,0,60,0,0,119,0,0,40,0,0,108,0,0,37,0,148,0,0,50,0,0,64,0,330,0,0,111,0,
    0,205,0,0,69,0,78,0,0,27,0,6,0,329,0,484,0,0,162,0,151,0,122,0,0,41,0,0,85,0,0,29,0,424,
    0,260,0,0,87,0,127,0,0,43,0,0,64,0,113,0,0,38,0,26,0,7,0,0,3,0,1426,0,631,0,0,211,0,19,
    0,0,7,0,40,0,219,0,0,74,0,0,205,0,1274,0,0,425,0,0,339,0,0,114,0,0,430,0,0,144,0,96,0,0,
    33,0,0,0,491,0,0,164,0,0,155,0,0,52,0,0,134,0,0,45,0,279,0,1,0,0,1,0,83,0,0,28,0,4,
    0,0,2,0,89,0,37,0,0,0,0,14,0,0,0,501,0,60,0,0,21,0,374,0,0,0,1,0,28,0,28,0,0,10,
    0,40,0,0,0,1,0,32,0,1,0,0,1,0,40,0,0,0,1,0,214,0,60,0,0,21,0,0,26,0,0,9,0,34,
    0,1,0,0,1,0,51,0,1,0,0,1,0,33,0,0,12,0,2,0,0,1,0,15,0,3,0,0,2,0,8,0,30,0,
    94,0,21,0,0,0,54,0,0,73,0,0,0,0,26,0,0,580,0,0,194,0,12,0,0,5,0,0,130,0,1,0,0,0,
    46,0,3,0,0,234,0,172,0,0,0,126,0,0,0,2,0,0,0,0,7,0,36,0,3,0,0,2,0,74,0,0,56,0,
    1,0,0,0,0,22,0,1,0,0,1,0,10,0,0,0,1,0,23,0,119,0,0,9,0,0,0,11,0,0,0,233,0,0,
    78,0,0,259,0,0,87,0,0,0,232,0,0,0,28,0,3,0,0,2,0,7,0,0,0,1,0,11,0,0,59,0,0,20,
    0,0,527,0,0,176,0,0,8,0,0,0,10,0,0,29,0,0,10,0,136,0,0,93,0,635,0,0,212,0,286,0,517,0,
    0,173,0,194,0,127,0,0,43,0,454,0,1,0,0,1,0,14,0,1,0,0,1,0,61,0,0,0,1,0,39,0,23,0,
    0,8,0,211,0,0,0,1,0,252,0,0,0,1,0,82,0,4,0,0,2,0,60,0,88,0,0,30,0,964,0,53,0,0,
    0,46,0,0,347,0,24,0,0,9,0,41,0,40,0,0,14,0,2,0,57,0,0,20,0,98,0,0,0,1,0,111,0,61,
    0,0,21,0,0,32,0,0,11,0,158,0,0,53,0,66,0,0,23,0,0,42,0,0,69,0,0,0,24,0,0,1314,0,559,
    0,0,187,0,149,0,0,0,0,51,0,0,582,0,84,0,0,29,0,359,0,62,0,0,21,0,41,0,18,0,0,7,0,2452,
    0,0,0,1,0,403,0,0,135,0,0,41,0,0,0,0,0,44,0,759,0,47,0,0,16,0,0,126,0,0,43,0,48,0,
    203,0,15945,0,0,5316,0,0,83,0,0,0,85,0,86,0,0,1057,0,0,0,1029,0,0,0,1,0,27,0,217,0,0,4416,0,
    0,1473,0,0,226,0,0,0,228,0,0,0,420,0,0,0,422,0,0,0,928,0,0,310,0,0,2974,0,0,992,0,0,3623,0,
    0,1208,0,51,0,2551,0,0,851,0,0,1720,0,0,574,0,0,1053,0,0,352,0,0,1314,0,0,439,0,0,2914,0,0,972,0,
    0,241,0,0,0,243,0,19,0,0,3499,0,0,1167,0,0,508,0,0,170,0,0,4408,0,0,1470,0,0,11444,0,0,3815,0,124,
    0,0,42,0,123,0,0,6075,0,0,2205,0,0,791,0,0,171,0,0,57,0,640,0,0,0,14025,0,0,4676,0,823,0,0,275,
    0,0,0,114,0,0,198,0,0,0,315,0,0,15,0,99,0,0,0,106,0,0,266,0,63,0,0,0,153,0,0,248,0,0,
    0,0,84,0,0,44,0,0,0,0,16,0,0,28,0,1,0,0,0,12,0,0,210,0,0,0,0,72,0,0,32,0,3,0,
    0,0,15,0,0,150,0,67,0,0,0,119,0,461,0,0,103,0,0,0,105,0,0,0,195,0,0,0,41,0,0,6,0,0,
    0,0,0,9,0,143,0,102,0,187,0,0,63,0,0,0,876,0,0,0,878,0,0,45,0,0,0,47,0,0,9,0,0,773,
    0,0,0,707,0,0,325,0,0,109,0,0,230,0,64,0,0,0,142,0,0,0,1639,0,0,0,1641,0,0,0,1716,0,0,0,
    1718,0,0,0,545,0,0,0,547,0,0,0,411,0,0,0,413,0,0,215,0,0,72,0,136,0,0,289,0,0,0,291,0,0,
    0,303,0,0,0,305,0,0,73,0,0,0,75,0,0,376,0,0,2784,0,0,929,0,157,0,0,0,0,54,0,0,0,406,0,
    0,136,0,2576,0,0,859,0,0,18,0,1830,0,0,611,0,0,1504,0,0,502,0,0,285,0,0,96,0,0,579,0,0,194,0,
    0,542,0,0,181,0,0,1697,0,0,566,0,0,4567,0,0,1523,0,0,1095,0,0,366,0,0,573,0,0,192,0,291,0,302,0,
    0,101,0,0,2162,0,0,721,0,2410,0,0,804,0,0,220,0,359,0,0,0,434,0,0,146,0,14,0,0,0,64,0,0,0,
    58,0,0,0,60,0,0,520,0,4,0,0,0,179,0,0,0,231,0,0,0,233,0,0,47,0,0,0,0,0,50,0,0,0,
    676,0,1,0,0,0,228,0,0,124,0,36,0,0,0,79,0,0,0,126,0,0,0,128,0,0,217,0,201,0,0,0,275,0,
    0,0,141,0,0,0,143,0,0,0,256,0,0,0,258,0,0,0,398,0,0,0,91,0,0,31,0,0,234,0,0,0,8,0,
    0,0,0,17,0,0,0,0,728,0,0,0,706,0,0,0,629,0,0,0,631,0,0,0,997,0,0,333,0,173,0,245,0,0,
    82,0,34,0,199,0,0,67,0,0,513,0,0,172,0,0,49,0,0,0,51,0,0,0,55,0,0,0,57,0,0,0,83,0,
    0,28,0,487,0,780,0,0,261,0,2081,0,0,0,1,0,1544,0,71,0,0,24,0,17,0,2140,0,0,714,0,49,0,70,0,
    0,0,88,0,0,0,585,0,0,196,0,29,0,0,10,0,149,0,0,50,0,26,0,0,1222,0,271,0,0,91,0,0,230,0,
    0,77,0,0,7,0,0,0,9,0,0,6,0,156,0,0,53,0,1216,0,286,0,0,96,0,0,1058,0,0,353,0,582,0,0,
    0,1,0,73,0,0,0,1,0,0,108,0,0,37,0,56,0,0,0,1,0,39,0,1,0,0,1,0,68,0,0,23,0,4,
    0,0,2,0,9,0,1,0,0,1,0,17,0,265,0,270,0,0,0,0,92,0,0,284,0,1,0,0,0,97,0,0,321,0,
    0,0,0,109,0,0,18,0,0,0,0,0,21,0,2,0,0,103,0,0,0,0,205,0,0,69,0,0,0,0,1,0,0,1,
    0,394,0,0,132,0,3,0,0,2,0,0,68,0,626,0,179,0,1,0,0,0,62,0,0,593,0,0,0,0,199,0,0,0,
    133,0,0,0,135,0,0,0,12,0,0,0,0,23,0,0,0,34,0,0,0,1,0,115,0,145,0,0,0,185,0,0,651,0,
    62,0,0,0,292,0,0,636,0,1,0,0,0,215,0,0,3310,0,730,0,0,47,0,0,16,0,119,0,0,403,0,106,0,0,
    36,0,293,0,303,0,0,102,0,1787,0,0,0,1,0,28,0,0,0,1,0,399,0,51,0,0,18,0,128,0,0,0,1,0,
    176,0,0,0,1,0,27,0,0,0,1,0,32,0,0,0,1,0,28,0,40,0,0,0,8,0,0,79,0,0,0,0,28,0,
    0,440,0,1,0,0,1,0,640,0,0,0,1,0,649,0,0,0,1,0,343,0,25,0,0,9,0,0,53,0,0,18,0,27,
    0,0,0,1,0,65,0,117,0,0,40,0,162,0,0,0,1,0,72,0,102,0,0,35,0,9,0,28,0,0,10,0,0,75,
    0,0,26,0,77,0,1,0,0,1,0,955,0,40,0,0,14,0,97,0,28,0,0,0,62,0,0,806,0,47,0,0,16,0,
    894,0,13,0,0,5,0,1266,0,0,0,1,0,648,0,0,0,1,0,39,0,0,0,1,0,349,0,0,0,1,0,28,0,0,
    0,1,0,8,0,0,0,1,0,242,0,1,0,0,1,0,57,0,29,0,0,10,0,16,0,0,0,1,0,355,0,0,0,1,
    0,54,42,0,0,0,1,0,481,0,0,0,1,0,422,0,0,0,0,142,0,0,120,0,70,0,0,0,0,130,0,55,0,0,
    44,0,0,0,0,0,28,0,0,0,1,0,16,0,95,0,0,1028,0,0,0,0,344,0,0,881,0,0,0,0,295,0,0,2931,
    0,1,0,0,1,0,11,0,0,0,1,0,108,0,0,41,0,0,65,0,0,0,0,23,0,0,387,0,0,130,0,0,1221,0,
    0,1385,0,0,4395,0,0,1466,0,71,0,0,24,0,61,0,0,3520,0,0,933,0,0,311,0,0,298,0,0,14111,0,0,4704,0,
    0,89,0,0,0,91,0,187,0,0,3209,0,0,1070,0,0,165,0,0,0,167,0,87,0,5,0,773,0,0,258,0,0,411,0,
    0,138,0,0,1182,0,0,395,0,0,2336,0,0,779,0,7,0,1575,0,0,526,0,0,2353,0,0,785,0,0,123,0,0,0,125,
    0,178,0,0,7446,0,0,2509,0,0,7405,0,0,2469,0,0,2221,0,0,741,0,0,367,0,0,123,0,0,155,0,0,52,0,0,
    3035,0,0,1012,0,0,647,0,0,216,0,0,1492,0,0,498,0,0,950,0,0,317,0,0,258,0,0,87,0,0,270,0,0,91,
    0,0,273,0,0,92,0,0,1979,0,0,660,0,0,266,0,0,89,0,0,1928,0,0,643,0,0,1941,0,0,648,0,0,6061,0,
    0,2021,0,0,2017,0,0,673,0,0,3568,0,0,1190,0,158,0,0,53,0,0,103,0,0,35,0,20,0,0,20788,0,0,6930,0,
    0,778,0,0,0,780,0,28,0,0,6120,0,0,2041,0,0,4254,0,0,1419,0,0,21812,0,0,7271,0,0,1582,0,0,0,1584,0,
    940,0,0,126,0,0,0,0,527,0,0,0,66,0,53,0,0,18,0,0,1795,0,0,0,800,0,1,0,0,1,0,311,0,0,
    147,0,1343,0,0,0,1394,0,238,0,1,0,0,0,82,0,0,500,0,467,0,0,0,0,157,0,0,104,0,0,0,0,36,0,
    0,206,0,81,0,0,0,151,0,49,0,0,141,0,0,0,143,0,0,61,0,98,0,0,0,120,0,0,86,0,224,0,0,75,
    0,0,649,0,0,0,476,0,1,0,0,1,0,77,0,205,0,0,69,0,139,0,158,0,0,0,0,54,0,0,0,219,0,50,
    0,0,0,34,0,0,407,0,255,0,0,0,109,0,0,72,0,1,0,0,0,27,0,0,752,0,1,0,0,0,253,0,0,0,
    512,0,0,0,514,0,0,377,0,1,0,0,0,128,0,0,1072,0,0,358,0,116,0,0,39,0,175,0,0,2412,0,433,0,0,
    0,1239,0,0,101,0,3051,0,0,0,3086,0,0,0,79,0,0,0,0,135,0,0,0,0,313,0,0,0,0,524,0,0,0,430,
    0,784,0,0,0,223,0,0,0,36,0,0,0,0,63,0,19,0,0,0,282,0,0,0,196,0,38,0,0,13,0,51,0,0,
    0,1,0,0,162,0,0,55,0,0,93,0,0,32,0,0,212,0,0,454,0,0,0,150,0,4,0,0,2,0,51,0,166,0,
    0,692,0,0,0,491,0,1,0,0,1,0,86,0,0,0,1,0,54,0,0,0,1,0,53,0,38,0,0,13,0,0,0,0,
    0,2,0,0,47,0,93,0,0,32,0,17,0,501,0,0,168,0,0,67,0,0,11,0,0,0,0,44,0,0,125,0,885,0,
    92,0,0,0,389,0,0,46,0,1473,0,0,0,740,0,0,0,2,0,0,0,0,7,0,0,0,78,0,2999,0,0,0,2796,0,
    0,19,0,1110,0,0,0,1204,0,0,0,901,0,0,0,903,0,0,0,1238,0,0,0,1296,0,0,42,0,0,0,44,0,26,0,
    0,1513,0,0,505,0,14,0,0,5,0,45,0,0,0,1,0,676,0,0,0,2094,0,0,0,94,0,0,32,0,0,1185,0,0,
    0,277,0,0,0,0,16,0,37,0,0,13,0,0,53,0,0,18,0,365,0,214,0,0,1023,0,5217,0,0,1740,0,0,2810,0,
    0,937,0,31,0,0,11,0,1295,0,1097,0,3698,0,0,1233,0,0,37,0,0,0,39,0,0,0,1254,0,0,419,0,1309,0,1,
    0,0,1,0,320,0,1,0,0,1,0,86,0,0,0,1,0,389,0,347,0,0,116,0,0,71,0,0,24,0,65,0,84,0,
    0,29,0,331,0,0,0,1,0,124,0,348,0,0,117,0,1184,0,1,0,0,1,0,15,0,225,0,0,0,149,0,0,0,285,
    0,0,96,0,424,0,1,0,0,1,0,440,0,1,0,0,1,0,566,0,0,0,1,0,105,0,1,0,0,1,0,60,0,185,
    0,0,62,0,390,0,0,0,1,0,85,0,0,0,1,0,0,56,0,0,19,0,309,0,306,0,0,103,0,216,0,1083,0,0,
    362,0,42,0,44,0,0,0,60,0,0,484,0,243,0,0,82,0,178,0,199,0,0,67,0,278,0,1348,0,0,450,0,573,0,
    8,0,0,3,0,2716,0,0,0,1,0,105,0,743,0,0,248,0,196,0,1386,0,0,463,0,0,1467,0,0,490,0,0,1691,0,
    0,564,0,390,0,2200,0,0,734,0,19,0,132,0,0,0,140,0,0,0,60,0,0,0,62,0,0,0,381,0,0,128,0,0,
    268,0,0,90,0,317,0,1490,0,0,497,0,0,572,0,0,191,0,0,363,0,0,122,0,105,0,204,0,0,69,0,113,0,334,
    0,0,112,0,670,0,419,0,0,140,0,0,888,0,0,297,0,1174,0,968,0,0,323,0,511,0,1218,0,0,407,0,10,0,71,
    0,0,0,76,0,0,286,0,382,0,0,128,0,4706,0,7,0,0,3,0,35,0,0,0,1,0,703,0,2771,0,0,924,0,0,
    163,0,0,0,165,0,0,0,389,0,0,130,0,18,0,743,0,0,248,0,218,0,2202,0,0,735,0,1531,0,16,0,0,6,0,
    0,244,0,0,82,0,0,960,0,0,321,0,0,1068,0,0,357,0,0,1140,0,0,381,0,167,0,0,0,0,57,0,0,0,403,
    0,0,135,0,2708,0,0,903,0,0,75,0,16,0,0,0,0,105,0,0,0,0,5,0,0,2,0,14,0,98,0,0,33,0,
    67,0,0,0,1,0,23,0,1,0,0,1,0,1,0,0,0,1,0,392,0,83,0,0,0,215,0,0,570,0,273,0,0,0,
    466,0,0,223,0,0,0,0,76,0,0,97,0,434,0,0,0,476,0,0,621,0,1,0,0,0,232,0,234,0,252,0,0,0,
    0,86,0,0,213,0,20,0,0,0,93,0,0,0,205,0,0,0,207,0,0,51,0,115,0,0,0,134,0,0,20,0,489,0,
    0,0,497,0,0,153,0,6,0,0,0,0,166,0,22,0,0,99,0,739,0,0,0,532,0,0,79,0,0,0,81,0,0,9,
    0,0,0,11,0,0,100,0,0,119,0,1339,0,0,349,0,0,117,0,827,0,0,223,0,244,0,0,0,320,0,0,719,0,0,
    240,0,0,1930,0,0,0,0,645,0,6,0,0,3,0,0,12,0,0,5,0,0,91,0,341,0,0,0,0,115,0,0,132,0,
    19,0,0,0,65,0,0,502,0,345,0,0,0,514,0,157,0,0,53,0,43,0,0,0,26,0,0,0,0,47,0,0,0,1341,
    0,478,0,0,0,927,0,160,0,814,0,88,0,0,0,361,0,0,24,0,0,0,0,0,27,0,0,0,471,0,0,0,0,159,
    0,0,441,0,146,0,0,0,295,0,0,334,0,0,0,0,113,0,0,1315,0,0,0,0,440,0,0,30,0,1,0,0,0,0,
    35,0,0,0,68,0,1,0,0,1,0,79,0,119,0,0,0,147,0,0,846,0,143,0,0,0,427,0,0,3177,0,0,1083,0,
    0,2158,0,0,0,0,721,0,1023,0,0,0,1,0,27,0,0,0,1,0,70,0,138,0,0,0,0,48,0,0,471,0,1,0,
    0,0,160,0,0,1920,0,0,0,0,642,0,0,445,0,0,0,0,150,0,0,1678,0,0,0,0,561,0,0,1289,0,109,0,0,
    0,540,0,0,3333,0,0,0,0,1113,0,0,16213,0,0,5405,0,0,296,0,0,0,298,0,36,0,0,1280,0,0,0,1282,0,0,
    0,832,0,0,0,834,0,0,0,51,0,0,0,0,88,0,0,0,0,696,0,0,0,587,0,0,0,438,0,0,0,452,0,0,
    0,979,0,0,0,981,0,0,0,4879,0,0,1627,0,0,268,0,0,0,270,0,0,0,2037,0,0,680,0,0,1726,0,0,576,0,
    0,367,0,0,123,0,0,414,0,0,139,0,2,0,891,0,0,298,0,0,457,0,0,153,0,0,3513,0,0,1172,0,0,4380,0,
    0,7,0,0,3,0,36,0,1384,0,0,2132,0,0,711,0,0,2488,0,0,830,0,0,10418,0,0,3473,0,0,23973,0,0,7992,0,
    0,12530,0,0,4177,0,0,4812,0,0,1605,0,0,10892,0,0,3631,0,0,52269,0,0,17424,0,0,17191,0,0,5731,0,0,528,0,0,
    0,530,0,0,0,9806,0,0,3269,0,0,7475,0,0,2492,0,0,13966,0,0,4656,0,0,3154,0,0,1052,0,3868,0,0,1290,0,109,
    0,2755,0,0,0,0,920,0,53,0,0,378,0,0,0,361,0,0,0,2,0,0,0,0,7,0,9,0,0,264,0,38,0,0,
    0,128,0,0,0,551,0,0,0,553,0,0,0,550,0,0,0,552,0,0,0,2110,0,0,704,0,78,0,2,0,0,0,30,0,
    0,78,0,402,0,0,135,0,0,261,0,0,88,0,72,0,823,0,0,275,0,0,1018,0,0,340,0,0,623,0,0,208,0,0,
    609,0,0,204,0,127,0,863,0,0,288,0,470,0,0,157,0,0,3685,0,0,1229,0,0,0,1021,0,0,0,1023,0,0,0,656,
    0,0,0,658,0,0,1255,0,0,0,0,420,0,0,33,0,0,0,35,0,0,71,0,167,0,1,0,0,1,0,490,0,459,0,
    0,0,624,0,0,320,0,0,107,0,0,687,0,310,0,0,0,597,0,385,0,0,880,0,0,0,696,0,0,359,0,0,0,0,
    121,0,0,11,0,141,0,0,0,331,0,30,0,365,0,282,0,0,0,405,0,0,391,0,0,0,0,132,0,0,265,0,711,0,
    0,0,801,0,170,0,0,743,0,0,0,687,0,0,0,1,0,55,0,30,0,132,0,264,0,0,0,310,0,0,0,4425,0,0,
    1476,0,0,2641,0,0,881,0,187,0,0,63,0,0,311,0,827,0,0,276,0,402,0,0,0,1,0,0,0,0,1,0,0,5101,
    0,0,1701,0,146,0,0,49,0,77,0,4,0,0,2,0,103,0,3,0,0,2,0,433,0,685,0,2778,0,0,927,0,0,1951,
    0,0,651,0,0,795,0,0,266,0,0,44,0,0,0,46,0,0,0,17,0,0,0,19,0,0,0,96,0,0,19,0,0,7,
    0,79,0,0,0,178,0,0,60,0,0,1589,0,0,530,0,0,103,0,0,0,105,0,0,0,864,0,0,289,0,0,532,0,0,
    178,0,298,0,0,100,0,244,0,0,255,0,0,86,0,0,3242,0,0,1081,0,94,0,482,0,0,161,0,139,0,590,0,0,197,
    0,0,356,0,0,119,0,602,0,1017,0,0,340,0,5,0,1026,0,0,343,0,74,0,2357,0,0,786,0,0,645,0,0,216,0,
    0,175,0,0,59,0,0,145,0,0,49,0,0,204,0,0,69,0,55,0,930,0,0,311,0,1979,0,696,0,0,233,0,0,1538,
    0,0,513,0,0,6527,0,0,2176,0,0,2617,0,0,873,0,0,734,0,0,245,0,780,0,3397,0,0,1133,0,0,680,0,0,227,
    0,0,2130,0,0,711,0,0,203,0,0,0,205,0,0,0,511,0,0,171,0,71,0,298,0,0,100,0,0,368,0,0,123,0,
    0,375,0,0,126,0,0,95,0,0,32,0,87,0,312,0,0,105,0,558,0,3080,0,0,1027,0,0,723,0,0,242,0,437,0,
    2660,0,0,887,0,794,0,6771,0,0,2258,0,194,0,5106,0,0,1703,0,1967,0,0,656,0,0,1290,0,9188,0,0,3063,0,0,3527,
    0,0,1176,0,0,653,0,0,218,0,0,943,0,0,315,0,302,0,1865,0,0,622,0,1083,0,3461,0,0,1154,0,0,731,0,0,
    214,30,0,727,0,0,243,0,175,0,0,1501,0,0,501,0,0,1354,0,0,452,0,2417,0,0,806,0,2827,0,0,6005,0,0,2002,
    0,0,6304,0,0,2102,0,4318,0,459,0,0,154,0,0,160,0,0,54,0,0,924,0,0,309,0,101,0,224,0,0,75,0,0,
    220,0,0,74,0,13,0,10,0,0,0,16,0,0,715,0,385,0,0,129,0,0,365,0,0,122,0,0,826,0,0,276,0,0,
    774,0,0,259,0,225,0,1,0,0,0,78,0,0,3059,0,1,0,0,1,0,145,0,111,0,0,38,0,257,0,1,0,0,1,
    0,2030,0,0,0,0,678,0,0,227,0,0,0,0,11,0,0,4,0,219,0,946,0,0,164,0,178,0,0,0,0,464,0,0,
    0,1134,0,242,0,0,0,81,0,0,0,121,0,0,0,123,0,0,0,1315,0,0,0,58,0,1,0,0,1,0,84,0,195,0,
    5700,0,1,0,0,1,0,233,0,2065,0,0,689,0,0,2657,0,0,886,0,53,0,0,0,0,19,0,0,30,0,3318,0,0,162,
    0,0,54,0,374,0,193,0,0,2348,0,0,235,0,0,79,0,0,172,0,0,58,0,0,51,0,284,0,1858,0,0,620,0,0,
    450,0,0,151,0,0,551,0,0,184,0,0,149,0,0,50,0,0,455,0,0,152,0,1571,0,949,0,0,317,0,10,0,1106,0,
    0,369,0,0,785,0,0,0,23,0,223,0,0,91,0,0,0,17,0,1,0,0,1,0,72,0,0,111,0,1675,0,0,360,0,
    0,120,0,0,0,0,758,0,0,253,0,614,0,0,0,1,0,0,532,0,0,0,13,0,155,0,50,0,3249,0,0,882,0,0,
    294,0,0,0,148,0,0,0,150,0,0,0,0,770,0,0,0,137,0,28,0,589,0,267,0,0,90,0,0,80,0,0,27,0,
    1647,0,320,0,0,107,0,0,344,0,0,115,0,0,757,0,0,253,0,82,0,1592,0,0,531,0,0,854,0,0,285,0,510,0,
    284,0,0,95,0,0,13,0,0,0,15,0,0,0,247,0,0,0,94,0,0,0,301,0,0,0,303,0,0,0,414,0,0,3,
    0,0,1,0,38,0,0,13,0,0,340,0,0,980,0,996,0,0,333,0,0,2202,0,0,735,0,530,0,0]
    [
    0,0,1,0,0,5,0,0,2,0,4,0,0,2,0,13,0,0,5,0,11,0,0,4,0,0,0,0,0,2,0,0,4,0,
    1,0,0,1,0,17,0,0,6,0,1,0,0,1,0,0,1,0,13,0,0,5,0,25,0,0,9,0,0,15,0,0,6,0,
    7,0,18,0,0,7,0,15,0,0,6,0,0,21,0,0,8,0,0,73,0,0,25,0,3,0,10,0,0,4,0,1,0,1,
    0,0,1,0,34,0,0,12,0,0,56,0,0,21,0,0,99,0,0,34,0,2,0,0,1,0,6,0,12,0,0,0,0,6,
    0,0,0,23,0,0,8,0,142,0,0,48,0,0,81,0,0,28,0,15,0,0,6,0,3,0,1,0,0,1,0,0,0,24,
    0,0,9,0,12,0,74,0,0,25,0,13,0,1,0,0,0,7,0,0,5,0,22,0,0,8,0,38,0,17,0,0,6,0,
    7,0,0,0,1,0,105,0,0,39,0,0,67,0,0,23,0,0,367,0,0,123,0,0,9,0,0,0,11,0,11,0,28,0,
    126,0,0,43,0,7,0,0,3,0,4,0,11,0,4,0,0,0,9,0,0,39,0,22,0,0,8,0,2,0,5,0,0,2,
    0,96,0,0,33,0,0,73,0,0,25,0,0,301,0,0,101,0,0,213,0,0,72,0,0,198,0,0,70,0,38,0,136,0,
    0,46,0,7,0,0,3,0,11,0,88,0,110,0,0,37,0,11,0,7,0,0,0,12,0,0,29,0,49,0,0,17,0,0,
    86,0,0,29,0,33,0,0,12,0,25,0,31,0,14,0,0,5,0,46,0,0,0,1,0,25,0,4,0,0,2,0,235,0,
    0,79,0,0,201,0,0,68,0,0,141,0,0,48,0,3,0,124,0,0,42,0,0,278,0,0,102,0,0,116,0,0,55,0,
    0,524,0,0,175,0,0,6,0,0,0,8,0,11,0,2,0,76,0,0,26,0,59,0,116,0,0,39,0,0,184,0,0,62,
    0,0,209,0,0,70,0,49,0,16,0,0,6,0,13,0,1,0,0,1,0,40,0,0,0,1,0,10,0,0,4,0,0,26,
    0,22,0,0,8,0,9,0,14,0,0,5,0,0,42,0,0,15,0,77,0,0,26,0,0,9,0,68,0,0,23,0,10,0,
    0,4,0,0,49,0,0,0,1,0,17,0,29,0,0,10,0,86,0,0,29,0,0,3,0,11,0,0,0,14,0,0,195,0,
    0,66,0,0,192,0,0,65,0,0,213,0,0,72,0,0,518,0,0,173,0,7,0,720,0,0,241,0,0,811,0,0,271,0,
    0,27,0,0,0,29,0,2,0,109,0,0,37,0,2,0,11,0,0,0,0,5,0,0,0,0,0,8,0,0,3,0,0,0,
    0,9,0,3,0,0,0,8,0,0,15,0,0,255,0,0,86,0,0,111,0,0,38,0,0,191,0,0,64,0,0,23,0,0,
    8,0,82,0,125,0,0,42,0,0,163,0,0,55,0,0,116,0,0,39,0,282,0,1,0,0,1,0,2,0,40,0,0,14,
    0,27,0,29,0,0,10,0,0,64,0,0,22,0,6,0,0,0,0,4,0,0,56,0,0,19,0,0,56,0,35,0,0,12,
    0,0,89,0,0,30,0,89,0,77,0,0,26,0,30,0,40,0,0,14,0,91,0,0,0,1,0,30,0,0,0,1,0,11,
    0,0,0,1,0,97,0,0,33,0,0,0,0,0,0,0,3,0,42,0,2,0,10,0,1,0,0,0,0,16,0,0,26,0,
    0,0,0,0,0,12,0,0,0,71,0,30,0,0,0,4,0,3,0,14,0,0,0,0,6,0,0,100,0,2,0,0,0,37,
    0,0,832,0,0,278,0,11,0,309,0,0,104,0,0,4,0,0,0,6,0,0,10,0,628,0,0,210,0,0,302,0,0,101,
    0,0,427,0,0,172,0,0,17,0,0,0,19,0,0,0,926,0,0,309,0,0,1210,0,0,404,0,106,0,0,36,0,0,4,
    0,33,0,0,0,36,0,0,30,0,49,0,0,0,61,0,0,0,167,0,0,56,0,0,237,0,0,80,0,0,173,0,0,58,
    0,11,0,0,4,0,0,61,0,163,0,0,55,0,0,13,0,0,0,15,0,0,0,161,0,0,54,0,75,0,0,26,0,53,
    0,26,0,1029,0,0,344,0,0,446,0,0,149,0,55,0,0,0,0,20,0,0,30,0,20,0,0,0,32,0,0,123,0,141,
    0,0,48,0,26,0,27,0,0,10,0,56,0,0,0,1,0,42,0,43,0,0,15,0,0,57,0,0,20,0,84,0,0,29,
    0,0,0,85,0,0,29,0,61,0,110,0,0,37,0,166,0,0,56,0,0,30,0,0,0,0,12,0,0,54,0,1,0,0,
    0,21,0,0,84,0,0,29,0,0,53,0,5,0,0,0,24,0,7,0,252,0,0,85,0,0,49,0,0,0,0,18,0,0,
    0,1,0,0,0,0,5,0,0,0,3,0,2,0,0,1,0,296,0,0,0,1,0,17,0,0,0,1,0,13,0,0,0,1,
    0,154,0,1,0,0,1,0,153,0,0,0,1,0,932,0,0,311,0,0,439,0,0,199,0,0,487,0,0,163,0,0,273,0,
    0,143,0,0,162,0,0,66,0,0,32,0,0,11,0,0,347,0,0,215,0,0,156,0,0,53,0,0,854,0,0,285,0,0,
    365,0,0,122,0,2,0,0,1,0,0,1,0,2627,0,0,876,0,0,280,0,0,0,282,0,0,0,50,0,0,0,0,87,0,
    0,0,0,36,0,0,13,0,249,0,53,0,0,0,138,0,36,0,128,0,0,0,0,44,0,0,0,180,0,0,0,182,0,0,
    125,0,191,0,0,0,234,0,0,0,362,0,0,0,364,0,0,0,21,0,0,0,0,38,0,0,0,28,0,19,0,0,7,0,
    3,0,782,0,0,261,0,0,922,0,0,128,0,0,43,0,0,77,0,71,0,371,0,0,21,0,0,7,0,8,0,71,0,0,
    374,0,0,125,0,11,0,0,4,0,20,0,66,0,0,0,0,24,0,0,67,0,10,0,0,0,34,0,0,21,0,60,0,0,
    21,0,53,0,93,0,0,32,0,76,0,0,26,0,125,0,268,0,242,0,0,81,0,4,0,0,0,0,0,0,2,0,0,235,
    0,40,0,0,14,0,639,0,341,0,0,114,0,533,0,111,0,0,38,0,157,0,24,0,0,9,0,69,0,0,0,1,0,9,
    0,13,0,0,5,0,102,0,0,0,1,0,21,0,50,0,0,17,0,94,0,0,0,1,0,40,0,1,0,0,1,0,0,40,
    0,0,14,0,0,0,0,0,2,0,0,131,0,1,0,0,1,0,409,0,0,0,1,0,14,0,0,0,1,0,85,0,15,0,
    0,6,0,32,0,0,11,0,41,0,0,14,0,10,0,0,27,0,1,0,0,0,41,0,0,14,0,0,57,0,0,20,0,0,
    12,0,0,233,0,19,0,0,0,98,0,0,286,0,1,0,0,0,98,0,18,0,9,0,0,0,0,0,18,0,0,0,111,0]
    [
      (1,677,2),(678,1153,7),(1154,2018,4),(2019,2691,3),(2692,4037,2),
      (4038,4585,18),(4586,5287,6),(5288,5896,14),(5897,6773,2),(6774,7504,11),
      (7505,8254,10),(8255,9171,9),(9172,10574,3),(10575,11792,7),(11793,12615,2),
      (12616,13757,6),(13758,15862,2),(15863,16544,16),(16545,17950,2),(17951,20636,4),
      (20637,21996,3),(21997,23025,17),(23026,24751,6),(24752,27515,3),(27516,29701,5),
      (29702,30740,48),(30741,31514,23),(31515,33089,8),(33090,33874,24),(33875,35716,6),
      (35717,41273,2),(41274,42859,5),(42860,44119,6),(44120,45345,13),(45346,46446,5),
      (46447,49502,3),(49503,50881,29),(50882,53574,4),(53575,55919,7),(55920,56885,21),
      (56886,59194,2),(59195,60482,11),(60483,61481,24),(61482,62873,19),(62874,66179,4),
      (66180,67749,12),(67750,71433,3),(71434,74253,2),(74254,75183,48),(75184,78287,5),
      (78288,80537,9),(80538,81975,18),(81976,84212,7),(84213,88239,3),(88240,90604,8),
      (90605,92222,16),(92223,92916,10),(92917,95043,7),(95044,98370,15),(98371,99549,12),
      (99550,101623,8),(101624,107149,2),(107150,108619,3),(108620,110884,6),(110885,113504,13),
      (113505,116141,7),(116142,117897,5),(117898,120805,6),(120806,122962,12),(122963,124441,29),
      (124442,125906,8),(125907,132359,2),(132360,135498,6),(135499,138398,3),(138399,139214,25),
      (139215,141915,6),(141916,144966,5),(144967,147555,10),(147556,149324,8),(149325,150605,5),
      (150606,152341,6),(152342,153578,2),(153579,154996,8),(154997,156905,23),(156906,158423,5),
      (158424,163950,9),(163951,166326,4),(166327,167875,6),(167876,170656,7),(170657,171915,6),
      (171916,173383,12),(173384,174121,2),(174122,174422,3),(174423,174892,5),(174893,175585,11),
      (175586,181208,4),(181209,184444,8),(184445,185832,5),(185833,187165,6),(187166,195718,2),
      (195719,199098,6),(199099,203247,4),(203248,207598,2),(207599,210793,7),(210794,212872,4),
      (212873,214943,7),(214944,215556,4),(215557,216098,16),(216099,221769,3),(221770,223504,2),
      (223505,225551,16),(225552,228511,4),(228512,231178,9),(231179,232290,4),(232291,232951,2),
      (232952,235290,2),(235291,241611,3),(241612,245925,6),(245926,247993,5),(247994,251813,4),
      (251814,255055,2),(255056,257772,14),(257773,260075,8),(260076,260599,2),(260600,260754,7),
      (260755,260962,29),(260963,264039,3),(264040,267232,5),(267233,270996,3),(270997,271915,2),
      (271916,273371,3),(273372,273764,6),(273765,277601,13),(277602,283830,3),(283831,284480,6),
      (284481,285366,2),(285367,295110,5),(295111,298648,4),(298649,300920,5),(300921,304682,3),
      (304683,304965,19),(304966,305032,12),(305033,305258,3),(305259,305754,8),(305755,306273,11),
      (306274,306469,2),(306470,306763,19),(306764,309992,4),(309993,310732,11),(310733,311642,2),
      (311643,313300,3),(313301,316555,2),(316556,317397,6),(317398,317497,3),(317498,317780,6),
      (317781,318790,6),(318791,322960,5),(322961,323360,2),(323361,328074,11),(328075,332653,2),
      (332654,335751,3),(335752,335908,13),(335909,336896,3),(336897,339080,2),(339081,339894,3),
      (339895,340844,17),(340845,343830,3),(343831,346767,6),(346768,348035,10),(348036,348607,10),
      (348608,348619,8),(348620,348682,10),(348683,349433,7),(349434,349510,3),(350351,350555,3),
      (350556,351217,3),(364240,368888,4),(370785,374331,3),(377409,377468,9),(392039,398197,3),
      (398753,406494,2),(417700,425745,2),(432164,432370,2),(449962,451102,8),(454355,457023,2),
      (493517,503627,2),(591890,597296,2)] (by decide +kernel)

end RecCheck

namespace RecFrequency

/-- If all successive moves alternate, the even offsets from the
start form an arithmetic progression of step minus one or plus one. -/
private theorem alternating {f : ℕ → ℕ} {n m : ℕ}
    (jump : ∀ i, f (i+1) = f i+(i+1) ∨ f (i+1)+(i+1) = f i)
    (avoid : ∀ j ∈ Finset.Ico n (n+2*m),
      f (j+2) ≠ f j + (2*j+3) ∧ f (j+2)+(2*j+3) ≠ f j)
    (i : ℕ) (hi : i ≤ m) :
    (f (n+1) = f n+(n+1) →
      f (n+2*i)+i = f n ∧ f (n+2*i+1) = f (n+2*i)+(n+2*i+1)) ∧
    (f (n+1)+(n+1) = f n →
      f (n+2*i) = f n+i ∧ f (n+2*i+1)+(n+2*i+1) = f (n+2*i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨up, down⟩ := ih (by omega)
    have one := jump (n+2*i+1)
    have two := jump (n+2*i+2)
    have a := avoid (n+2*i) (Finset.mem_Ico.mpr (by omega))
    have b := avoid (n+2*i+1) (Finset.mem_Ico.mpr (by omega))
    rw [show n+2*i+1+1 = n+2*i+2 by omega] at one
    rw [show n+2*i+1+2 = n+2*i+2+1 by omega] at b
    rw [show n+2*(i+1) = n+2*i+2 by omega]
    constructor
    · intro h
      have step := up h
      omega
    · intro h
      have step := down h
      omega

/-- A tail missing multiples of m has a pair of successive moves in
the same direction in every block of 2m+1 moves. -/
theorem regime {f : ℕ → ℕ} {m T : ℕ} (hm : 0 < m)
    (jump : ∀ i, f (i+1) = f i+(i+1) ∨ f (i+1)+(i+1) = f i)
    (miss : ∀ j, T < j → ¬ m ∣ f j) (n : ℕ) (hn : T < n) :
    ∃ j ∈ Finset.Ico n (n+2*m),
      f (j+2) = f j + (2*j+3) ∨ f (j+2)+(2*j+3) = f j := by
  by_contra! avoid
  have prog := alternating jump avoid
  have rem := Nat.mod_lt (f n) hm
  have div := Nat.mod_add_div (f n) m
  rcases jump n with up | down
  · have eq := ((prog (f n % m) rem.le).1 up).1
    apply miss (n+2*(f n % m)) (by omega)
    exact ⟨f n / m, by omega⟩
  · have eq := ((prog (m - f n % m) (Nat.sub_le _ _)).2 down).1
    apply miss (n+2*(m - f n % m)) (by omega)
    exact ⟨f n / m + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩

/-- Disjoint blocks contribute distinct starting indices. -/
theorem count_regime {f : ℕ → ℕ} {m T : ℕ} (hm : 0 < m)
    (jump : ∀ i, f (i+1) = f i+(i+1) ∨ f (i+1)+(i+1) = f i)
    (miss : ∀ j, T < j → ¬ m ∣ f j) (K : ℕ) :
    K ≤ ((Finset.Ico (T+1) (T+1+2*m*K)).filter (fun j =>
      f (j+2) = f j + (2*j+3) ∨ f (j+2)+(2*j+3) = f j)).card := by
  let S (k : ℕ) := (Finset.Ico (T+1) (T+1+2*m*k)).filter (fun j =>
    f (j+2) = f j + (2*j+3) ∨ f (j+2)+(2*j+3) = f j)
  change K ≤ (S K).card
  induction K with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨j,hj,good⟩ := regime hm jump miss (T+1+2*m*k) (by omega)
    rw [Finset.mem_Ico] at hj
    have fresh : j ∉ S k := by
      intro h
      exact hj.1.not_gt (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
    have sub : insert j (S k) ⊆ S (k+1) := by
      intro i h
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico, Nat.mul_succ] at h ⊢
      rcases h with rfl | ⟨hi, ok⟩
      · exact ⟨by omega, good⟩
      · exact ⟨by omega, ok⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem fresh] at bound
    exact (Nat.succ_le_succ ih).trans bound

end RecFrequency

namespace RecEnergy

private theorem weighted {n k : ℕ} (hk : n ≤ k) (c : ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    c * ((Finset.Ico n (k+1)).filter p).card =
      c * ((Finset.Ico n k).filter p).card + (if p k then c else 0) := by
  rw [Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_insert_right hk, Finset.filter_insert]
  by_cases h : p k
  · have fresh : k ∉ (Finset.Ico n k).filter p := by simp
    rw [if_pos h, if_pos h, Finset.card_insert_of_notMem fresh, Nat.mul_succ]
  · rw [if_neg h, if_neg h, Nat.add_zero]

private theorem pair {f : ℕ → ℕ}
    (jump : ∀ i, f (i+1) = f i+(i+1) ∨ f (i+1)+(i+1) = f i)
    {n j : ℕ} (lo : n ≤ j) (hi : j < 2*n) :
    (if f (j+2) = f j + (2*j+3) ∨ f (j+2)+(2*j+3) = f j then 2*n else 0) + f j ≤
      f (j+2) + 1 + (if f (j+2)+(2*j+3) = f j then 6*n+3 else 0) := by
  have one := jump j
  have two := jump (j+1)
  rw [show j+1+1 = j+2 by omega] at two
  split <;> split <;> omega

/-- On a dyadic interval, the number of pairs of moves in the same
direction is controlled by the final value and the double subtractions. -/
theorem energy {f : ℕ → ℕ}
    (jump : ∀ i, f (i+1) = f i+(i+1) ∨ f (i+1)+(i+1) = f i)
    (n : ℕ) (hn : 0 < n) :
    2*n * ((Finset.Ico n (2*n)).filter (fun j =>
      f (j+2) = f j + (2*j+3) ∨ f (j+2)+(2*j+3) = f j)).card ≤
    2*f (2*n)+4*n+(6*n+3)*((Finset.Ico n (2*n)).filter (fun j =>
      f (j+2)+(2*j+3) = f j)).card := by
  have telescope : ∀ k : ℕ, n ≤ k → k ≤ 2*n →
      2*n * ((Finset.Ico n k).filter (fun j =>
        f (j+2) = f j + (2*j+3) ∨ f (j+2)+(2*j+3) = f j)).card + f n + f (n+1) ≤
      f k + f (k+1) + (k-n) + (6*n+3)*((Finset.Ico n k).filter (fun j =>
        f (j+2)+(2*j+3) = f j)).card := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      intro hi
      have prior := ih (by omega)
      have next := pair jump hk (by omega)
      rw [weighted hk, weighted hk, show k+1+1 = k+2 by omega]
      omega
  have total := telescope (2*n) (by omega) le_rfl
  have last := jump (2*n)
  omega

end RecEnergy

namespace RecTail

/-- Subquadratic growth along the even indices and arbitrarily late
intervals with few pairs of consecutive subtractions force every
positive modulus to divide some value after any prescribed time. -/
theorem later {f : ℕ → ℕ}
    (h1 : ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B, C * f (2*n) ≤ n*n)
    (h2 : ∀ C B : ℕ, ∃ n ≥ B, C*((Finset.Ico n (2*n)).filter
      (fun j => f (j+2)+(2*j+3)=f j)).card ≤ n)
    (jump : ∀ i, f (i+1) = f i+(i+1) ∨ f (i+1)+(i+1)=f i)
    (m T : ℕ) (hm : 0 < m) : ∃ j > T, m ∣ f j := by
  by_contra! miss
  obtain ⟨B,hB⟩ := h1 (64*m)
  obtain ⟨n,large,sparse⟩ := h2 (64*m) (max B (max (64*m) (T+1)))
  obtain ⟨nb,big⟩ := max_le_iff.mp large
  obtain ⟨size,late⟩ := max_le_iff.mp big
  have hn : 0 < n := by omega
  have small := hB n nb
  -- Pack floor(n/(2m)) disjoint blocks into the half-open interval [n,2n).
  let K := n/(2*m)
  have room : 2*m*K ≤ n := Nat.mul_div_le n (2*m)
  have many : n ≤ 4*m*K := by
    have rem := Nat.mod_lt n (show 0 < 2*m by omega)
    have div : n%(2*m) + 2*m*K = n := Nat.mod_add_div n (2*m)
    rw [show 4*m*K = 2*m*K + 2*m*K by ring]
    omega
  have miss' : ∀ j, n-1 < j → ¬ m ∣ f j := fun j hj => miss j (by omega)
  have hits := RecFrequency.count_regime hm jump miss' K
  rw [Nat.sub_add_cancel hn] at hits
  have lower : K ≤ ((Finset.Ico n (2*n)).filter (fun j =>
      f (j+2)=f j + (2*j+3) ∨ f (j+2)+(2*j+3)=f j)).card := by
    refine hits.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hi,good⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),good⟩
  have freq := many.trans (Nat.mul_le_mul_left (4*m) lower)
  have floor := Nat.mul_le_mul_left n freq
  have ceiling := Nat.mul_le_mul_left (2*m) (RecEnergy.energy jump n hn)
  have lin := Nat.mul_le_mul_right n size
  have err := Nat.mul_le_mul_left (12*n+6) sparse
  have sq : n ≤ n*n := by simpa using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
  linarith only [floor,ceiling,small,lin,err,sq,hn]

end RecTail

open OMA.S_oeis_a293273
open scoped Classical

theorem zero : recaman 0 = 0 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA5132.conjecture.R2.lean#L28-L43 (via LTS Wiki)
-- Credit: @perturbedmuffin for the forward-list analogue.
private theorem seen_iff (n m : ℕ) :
    m ∈ recamanRev n ↔ ∃ j ≤ n, recaman j = m := by
  induction n with
  | zero => simp [recamanRev,recaman,eq_comm]
  | succ n ih =>
    have eq : recamanRev (n+1) = recaman (n+1) :: recamanRev n := by
      simp only [recaman,recamanRev]
      split <;> rfl
    rw [eq,List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,hj,h⟩)
      · exact ⟨n+1,le_rfl,e.symm⟩
      · exact ⟨j,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases lt_or_eq_of_le hj with hj|rfl
      · exact .inr ⟨j,by omega,h⟩
      · exact .inl h.symm

theorem step (n : ℕ) : recaman (n+1) =
    if n+1 < recaman n ∧ ¬∃ j ≤ n, recaman j = recaman n - (n+1)
    then recaman n - (n+1) else recaman n + (n+1) := by
  have eq : recaman (n+1) =
      if n+1 ≤ recaman n ∧ recaman n - (n+1) ∉ recamanRev n
      then recaman n - (n+1) else recaman n + (n+1) := by
    simp only [recaman,recamanRev]
    rw [apply_ite (fun l : List ℕ => l.headD 0)]
    rfl
  rw [eq]
  simp only [seen_iff]
  split_ifs with ha hb hb
  · rfl
  · exact (hb ⟨by
      by_contra h
      exact ha.2 ⟨0,Nat.zero_le _,by rw [zero];omega⟩,ha.2⟩).elim
  · exact (ha ⟨hb.1.le,hb.2⟩).elim
  · rfl

theorem positive {n : ℕ} (hn : 1 ≤ n) : 0 < recaman n := by
  cases n with
  | zero => omega
  | succ n => rw [step];split <;> omega

theorem jump (i : ℕ) :
    recaman (i+1) = recaman i+(i+1) ∨ recaman (i+1)+(i+1) = recaman i := by
  rw [step]
  split <;> omega

/-- The strict multiple always gives a different index, even for repeated terms. -/
theorem large_multiples (d : ℕ) (hd : 0 < d)
    (small : d ≤ 349510 ∨ ∃ j ≤ 100000, recaman j = d) :
    ∃ k, 1 ≤ k ∧ k ≤ 2940917 ∧ d < recaman k ∧ d ∣ recaman k :=
  (RecCheck.finite zero step).1 d hd small

theorem first_hundred_thousand (n : ℕ) (hn : 1 ≤ n) (small : n ≤ 100000) :
    ∃ k, 1 ≤ k ∧ k ≤ 2940917 ∧ k ≠ n ∧ recaman n < recaman k ∧ recaman n ∣ recaman k := by
  obtain ⟨k,hk,b,lt,h⟩ := large_multiples _ (positive hn) (.inr ⟨n,small,rfl⟩)
  exact ⟨k,hk,b,fun e => (ne_of_lt lt) (congrArg recaman e.symm),lt,h⟩

/-- The bound on k is optimal even if equality of values is allowed. -/
theorem sharp_witness : recaman 90742 = 377409 ∧ recaman 2940917 = 3396681 ∧
    IsLeast {k : ℕ | 1 ≤ k ∧ k ≠ 90742 ∧ recaman 90742 ∣ recaman k} 2940917 := by
  have audit := (RecCheck.finite zero step).2
  have a := (audit 90742 (by decide) (by decide)).1 rfl
  have b := (audit 2940917 (by decide) le_rfl).2.1 rfl
  refine ⟨a,b,⟨by decide,by decide,?_⟩,?_⟩
  · rw [a,b]
    decide
  · rintro k ⟨hk,ne,dvd⟩
    rw [a] at dvd
    by_contra! h
    exact ne (((audit k hk h.le).2.2.1 dvd).resolve_right (ne_of_lt h))

theorem sharp_modulus (k : ℕ) (hk : 1 ≤ k) (b : k ≤ 2940917)
    (dvd : 349511 ∣ recaman k) : recaman k = 349511 :=
  ((RecCheck.finite zero step).2 k hk b).2.2.2 dvd

/-- Subquadratic growth on the even subsequence. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B, C * recaman (2*n) ≤ n*n

/-- Arbitrarily late doubling intervals with arbitrarily low density of
pairs of consecutive subtractions. -/
def H2 : Prop :=
  ∀ C B : ℕ, ∃ n ≥ B, C*((Finset.Ico n (2*n)).filter
    (fun j => recaman (j+2)+(2*j+3)=recaman j)).card ≤ n

theorem later_multiple (h1 : H1) (h2 : H2) (m T : ℕ) (hm : 0 < m) :
    ∃ k > T, m ∣ recaman k :=
  RecTail.later h1 h2 jump m T hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293273.main := by
  intro h1 h2 n hn
  by_cases small : n ≤ 100000
  · obtain ⟨k,hk,_,ne,_,dvd⟩ := first_hundred_thousand n hn small
    exact ⟨k,hk,ne,dvd⟩
  obtain ⟨k,hk,dvd⟩ := later_multiple h1 h2 (recaman n) n (positive hn)
  exact ⟨k,by omega,by omega,dvd⟩

end OMA.R_oeis_a293273_R3
