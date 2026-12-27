import OMAStatements.S_tag_system_11111_20_1
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The 11111_20_1 tag system and sparse binary exponents

Source: https://wiki.bbchallenge.org/wiki/Post_Tag_System (realsheepthe's tag system).
The Lean statement is by @thatoneguy006.

After certification of both sweeps of the tape we can forget the letters.
Starting at seven ones, record the times of the odd transitions in increasing
order. Time here counts arithmetic steps, not individual deletions. The
numerator at time t has denominator 2^t. An even step preserves the numerator,
and an odd step at time j sends it to five times itself plus 3 * 2^j.

If the process stops, the last odd argument u > 1 satisfies 5*u + 3 = 2^e.
No such argument is divisible by 5. Working modulo 25 and excluding u = 1
leaves four families of exponential equations with no tape or run variables.
-/

namespace OMA.R_tag_system_11111_20_1_R1
open OMA.S_tag_system_11111_20_1
open OMA.S_tag_system_11111_20_1.Letter

/-- Last odd argument congruent to 4 modulo five. -/
def H1 : Prop :=
  ∀ (L : List ℕ) (t r : ℕ), (L ++ [t]).Pairwise (· < ·) →
    5 * L.foldl (fun b j => 5*b + 3*2^j) 7 + 3*2^t ≠ 2^(t + (20*r + 11))

/-- Last odd argument congruent to 3 modulo five. -/
def H2 : Prop :=
  ∀ (L : List ℕ) (t r : ℕ), (L ++ [t]).Pairwise (· < ·) →
    5 * L.foldl (fun b j => 5*b + 3*2^j) 7 + 3*2^t ≠ 2^(t + (20*r + 15))

/-- Last odd argument congruent to 2 modulo five. -/
def H3 : Prop :=
  ∀ (L : List ℕ) (t r : ℕ), (L ++ [t]).Pairwise (· < ·) →
    5 * L.foldl (fun b j => 5*b + 3*2^j) 7 + 3*2^t ≠ 2^(t + (20*r + 19))

/-- Last odd argument congruent to 1 modulo five. -/
def H4 : Prop :=
  ∀ (L : List ℕ) (t r : ℕ), (L ++ [t]).Pairwise (· < ·) →
    5 * L.foldl (fun b j => 5*b + 3*2^j) 7 + 3*2^t ≠ 2^(t + (20*r + 23))

/-- Consume n identical pairs at the head, accumulating their productions at the tail. -/
theorem sweep (a b : Letter) (n t : ℕ) (z : List Letter)
    (h : run t = some ((List.replicate n [a,b]).flatten ++ z)) :
    run (t+n) = some (z ++ (List.replicate n (production a)).flatten) := by
  induction n generalizing t z with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc] at h
    have h' : run (t+1) = some ((List.replicate n [a,b]).flatten ++ (z ++ production a)) := by
      rw [run, h]
      simp only [List.cons_append, List.nil_append, Option.bind_some, step, List.append_assoc]
    rw [show t+n.succ = t+1+n by omega, ih _ _ h', List.replicate_succ,
      List.flatten_cons, List.append_assoc]

theorem blocks (d n : ℕ) :
    (List.replicate n (List.replicate d one)).flatten = List.replicate (d*n) one := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm]
    exact (List.replicate_add _ _ _).symm

theorem even_jump (k t : ℕ) (h : run t = some (List.replicate (2*k) one)) :
    run (t+2*k) = some (List.replicate k one) := by
  rw [← blocks 2 k] at h
  have p := sweep one one k t [] (by simpa using h)
  simp only [List.nil_append, production] at p
  have q := sweep two zero k (t+k) [] (by simpa using p)
  rw [show t+2*k = t+k+k by omega, q, List.nil_append]
  exact congrArg some ((blocks 1 k).trans (by rw [one_mul]))

theorem odd_jump (k t : ℕ) (h : run t = some (List.replicate (2*(k+1)+1) one)) :
    run (t+2*(k+1)+2) = some (List.replicate (5*k+9) one) := by
  rw [List.replicate_succ', ← blocks 2 (k+1)] at h
  have p := sweep one one (k+1) t [one] h
  have q : run (t+(k+1)+1) =
      some ((List.replicate (k+1) [zero,two]).flatten ++ [zero]) := by
    rw [run, p, production, List.replicate_succ, List.flatten_cons]
    simp only [List.cons_append, List.nil_append, Option.bind_some, step]
    have cross (j : ℕ) : zero :: (List.replicate j [two,zero]).flatten ++ [two] =
        (List.replicate (j+1) [zero,two]).flatten := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [List.replicate_succ, List.flatten_cons, List.replicate_succ (n := j+1),
          List.flatten_cons]
        exact congrArg (fun z => zero :: two :: z) ih
    rw [← cross k, List.append_assoc]
    rfl
  have r := sweep zero two (k+1) _ [zero] q
  change run _ = some ([zero] ++ (List.replicate (k+1) (List.replicate 5 one)).flatten) at r
  rw [blocks, show 5*(k+1) = 5*k+4+1 by omega, List.replicate_succ] at r
  rw [show t+2*(k+1)+2 = t+(k+1)+1+(k+1)+1 by omega, run, r,
    show 5*k+9 = 5*k+4+5 by omega, List.replicate_add (5*k+4) 5]
  rfl

/-- The arithmetic clock counts one tick per completed homogeneous transition. -/
theorem jump (n t : ℕ) (hn : 2 ≤ n) (h : run t = some (List.replicate n one)) :
    ∃ t', t < t' ∧ run t' =
      some (List.replicate (if n%2 = 0 then n/2 else (5*n+3)/2) one) := by
  by_cases e : n%2 = 0
  · rw [if_pos e]
    refine ⟨t+2*(n/2), by omega, even_jump (n/2) t ?_⟩
    rwa [show 2*(n/2) = n by omega]
  · let k := n/2-1
    have eq : n = 2*(k+1)+1 := by omega
    rw [if_neg e, show (5*n+3)/2 = 5*k+9 by omega]
    exact ⟨t+2*(k+1)+2, by omega, odd_jump k t (by rwa [← eq])⟩

theorem terminal_residue (u e : ℕ) (hu : 1 < u) (h5 : u%5 ≠ 0)
    (h : 5*u+3 = 2^e) :
    ∃ r : ℕ, e = 20*r+11 ∨ e = 20*r+15 ∨ e = 20*r+19 ∨ e = 20*r+23 := by
  have pow : 2^e%25 = 2^(e%20)%25 := by
    conv => lhs; rw [← Nat.mod_add_div e 20, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (2^20), show 2^20%25 = 1 by decide, one_pow]
    simp
  rw [← h] at pow
  have table : ∀ i : Fin 20, (2^i.val%25)%5 = 3 →
      2^i.val%25 ≠ 3 → i.val = 3 ∨ i.val = 11 ∨ i.val = 15 ∨ i.val = 19 := by decide
  have cases := table ⟨e%20, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
  have ne : e ≠ 3 := by rintro rfl; norm_num at h; omega
  simp only at cases
  have := Nat.mod_add_div e 20
  rcases cases with a|a|a|a
  · exact ⟨e/20-1, by omega⟩
  all_goals exact ⟨e/20, by omega⟩

/-- Track the last odd argument separately so that the trailing divisions
can be counted without factoring the entire numerator. -/
theorem progress (a : H1) (b : H2) (c : H3) (d : H4) (bound : ℕ) :
    ∃ (s n u e t : ℕ) (L : List ℕ), bound ≤ s ∧ run s = some (List.replicate n one) ∧
      1 < u ∧ u%5 ≠ 0 ∧ 0 < e ∧ 5*u+3 = 2^e*n ∧ (L ++ [t]).Pairwise (· < ·) ∧
      L.foldl (fun z j => 5*z + 3*2^j) 7 = 2^t*u := by
  induction bound with
  | zero =>
    have h5 : run 1 = some (List.replicate 5 one) := rfl
    have h14 := odd_jump 1 1 h5
    have h7 := even_jump 7 _ h14
    have h19 := odd_jump 2 _ h7
    exact ⟨29,19,7,1,0,[], by decide, h19, by decide, by decide, by decide,
      by decide, by simp, rfl⟩
  | succ bound ih =>
    obtain ⟨s,n,u,e,t,L,hs,hr,hu,h5,he,hpow,hl,hnum⟩ := ih
    have hn : 2 ≤ n := by
      by_contra h
      have nz : n ≠ 0 := by intro hn; rw [hn,mul_zero] at hpow; omega
      have eq : n = 1 := by omega
      rw [eq,mul_one] at hpow
      obtain ⟨r,hres⟩ := terminal_residue u e hu h5 hpow
      have bad : 5 * L.foldl (fun z j => 5*z + 3*2^j) 7 + 3*2^t = 2^(t+e) := by
        rw [hnum,pow_add,← hpow]
        ring
      rcases hres with ha|hb|hc|hd
      · exact a L t r hl (ha ▸ bad)
      · exact b L t r hl (hb ▸ bad)
      · exact c L t r hl (hc ▸ bad)
      · exact d L t r hl (hd ▸ bad)
    obtain ⟨s',hs',hr'⟩ := jump n s hn hr
    by_cases par : n%2 = 0
    · rw [if_pos par] at hr'
      refine ⟨s',n/2,u,e+1,t,L,by omega,hr',hu,h5,by omega,?_,hl,hnum⟩
      rw [hpow,pow_succ,mul_assoc,show 2*(n/2) = n by omega]
    · rw [if_neg par] at hr'
      have h5' : n%5 ≠ 0 := by
        intro h
        obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero h
        rw [show 2^e*(5*r) = 5*(2^e*r) by ring] at hpow
        omega
      refine ⟨s',(5*n+3)/2,n,1,t+e,L ++ [t], by omega,hr',hn,h5',by decide,?_,?_,?_⟩
      · rw [pow_one]; omega
      · refine List.pairwise_append.mpr ⟨hl, by simp, ?_⟩
        intro j hj k hk
        obtain rfl := List.mem_singleton.mp hk
        rcases List.mem_append.mp hj with h|h
        · have := (List.pairwise_append.mp hl).2.2 _ h t (by simp)
          omega
        · simp at h; omega
      · rw [List.foldl_append,List.foldl_cons,List.foldl_nil,hnum,pow_add,mul_assoc,← hpow]
        ring

/-- Conversely, divisibility of the final numerator forces every earlier
parity choice. This rules out spurious solutions of the four equations. -/
theorem recover (safe : ∀ i, run i ≠ none) (t n : ℕ) (L : List ℕ)
    (ord : L.Pairwise (· < ·)) (lt : ∀ j ∈ L, j < t)
    (eq : L.foldl (fun z j => 5*z + 3*2^j) 7 = 2^t*n) :
    ∃ s, run s = some (List.replicate n one) := by
  have large (s x : ℕ) (h : run s = some (List.replicate x one)) : 2 ≤ x := by
    by_contra hx
    apply safe (s+1)
    rw [run,h]
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> rfl
  induction t generalizing n L with
  | zero =>
    have hn : L = [] := by
      cases L with
      | nil => rfl
      | cons j l => exact False.elim (Nat.not_lt_zero _ (lt j (by simp)))
    subst L
    simp at eq
    subst n
    exact ⟨_, even_jump 7 _ (odd_jump 1 1 rfl)⟩
  | succ t ih =>
    by_cases earlier : ∀ j ∈ L, j < t
    · rw [pow_succ,mul_assoc] at eq
      obtain ⟨s,h⟩ := ih (2*n) L ord earlier eq
      exact ⟨_,even_jump n s h⟩
    obtain ⟨M,j,rfl⟩ := (List.eq_nil_or_concat L).resolve_left (by
      intro h; subst L; simp at earlier)
    rw [List.concat_eq_append] at ord lt eq earlier
    obtain ⟨hm,_,hl⟩ := List.pairwise_append.mp ord
    have low (i : ℕ) (hi : i ∈ M) : i < j := hl i hi j (by simp)
    have hj : j = t := by
      have := lt j (by simp)
      by_contra h
      apply earlier
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · have := low x hx; omega
      · simp at hx; omega
    subst j
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,pow_succ,mul_assoc] at eq
    let B := M.foldl (fun z i => 5*z + 3*2^i) 7
    have div : 2^t ∣ B := by
      apply ((show Nat.Coprime 2 5 by decide).pow_left t).dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left (dvd_mul_left (2^t) 3)).mpr
      exact ⟨2*n,eq⟩
    obtain ⟨u,hu⟩ := div
    obtain ⟨s,h⟩ := ih u M hm low hu
    have stepEq : 5*u+3 = 2*n := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^t from Nat.pow_pos (by decide))
      calc
        _ = 5*B + 3*2^t := by rw [hu]; ring
        _ = _ := eq
    obtain ⟨s',_,h'⟩ := jump u s (large _ _ h) h
    rw [if_neg (show u%2 ≠ 0 by omega),show (5*u+3)/2 = n by omega] at h'
    exact ⟨_,h'⟩

theorem exclude (safe : ∀ i, run i ≠ none) (L : List ℕ) (t e : ℕ) (he : 0 < e)
    (ord : (L ++ [t]).Pairwise (· < ·)) :
    5 * L.foldl (fun b j => 5*b + 3*2^j) 7 + 3*2^t ≠ 2^(t+e) := by
  intro eq
  have lt (j : ℕ) (hj : j ∈ L ++ [t]) : j < t+e := by
    rcases List.mem_append.mp hj with h|h
    · have := (List.pairwise_append.mp ord).2.2 _ h t (by simp)
      omega
    · simp at h; omega
  obtain ⟨s,h⟩ := recover safe (t+e) 1 (L ++ [t]) ord lt (by
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,mul_one]; exact eq)
  apply safe (s+1)
  rw [run,h]
  rfl

theorem necessary (safe : ∀ i, run i ≠ none) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro L t r ord
    apply exclude safe L t _ _ ord
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_tag_system_11111_20_1.main := by
  intro a b c d n h
  obtain ⟨s,m,_,_,_,_,hs,hr,_⟩ := progress a b c d n
  have stay (j : ℕ) : run (n+j) = none := by
    induction j with
    | zero => exact h
    | succ j ih => rw [← Nat.add_assoc,run,ih]; rfl
  rw [← Nat.add_sub_of_le hs,stay] at hr
  contradiction

end OMA.R_tag_system_11111_20_1_R1
