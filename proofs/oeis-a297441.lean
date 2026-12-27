import OMAStatements.S_oeis_a297441
import Mathlib.Data.Nat.Nth

open OMA.S_oeis_a297441 Nat

-- Adding a pair of digits can gain at most two. At a maximum
-- ending in 0, precisely the suffix 6 (in decimal) realizes the gain.
theorem digit {x i : ℕ} (p : 0 < x) (q : i < 3) :
    variation (3*x+i) = variation x + (x%3-i) := by
  unfold variation
  rw [Nat.add_comm (3*x), Nat.digits_add 3 (by decide) i x q (.inr p.ne'),
      Nat.digits_def' (by decide : 1<3) p]
  simp [Nat.add_comm]

theorem pair {x b : ℕ} (p : 0 < x) (q : b < 9) :
    variation (9*x+b) = variation x + (x%3-b/3) + (b/3-b%3) := by
  rw [show 9*x+b=3*(3*x+b/3)+b%3 by omega, digit (by omega) (by omega),
    digit p (by omega), show (3*x+b/3)%3=b/3 by omega]

abbrev R (n x : ℕ) := 0 < x ∧ variation x = n
abbrev safe (n x : ℕ) := variation x ≤ n ∧ (variation x = n → x%3 = 0)
def Cap (n B : ℕ) := ∀ x < B, safe n x

theorem block {n B y : ℕ} (p : 0<n) (h : Cap n B) (l : y < 9*B) :
    safe (n+2) y ∧ (R (n+2) y ↔ R n (y/9) ∧ y%9 = 6) := by
  unfold safe R
  by_cases s : y < 9
  · have a : ∀ i : Fin 9, variation i ≤ 2 := by decide
    have : variation y ≤ 2 := a ⟨y,s⟩
    omega
  have ⟨f,g⟩ := h (y/9) (by omega)
  have t := pair (x:=y/9) (b:=y%9) (by omega) (by omega)
  rw [show 9*(y/9)+y%9=y by omega] at t
  omega

theorem count_step {n B : ℕ} (p : 0<n) (h : Cap n B) :
    count (R (n+2)) (9*B) = count (R n) B := by
  rw [count_eq_card_filter_range, count_eq_card_filter_range]
  apply Finset.card_bij (fun y _ => y/9) <;> simp only [Finset.mem_filter, Finset.mem_range]
  · rintro y ⟨l,r⟩
    exact ⟨by omega, ((block p h l).2.mp r).1⟩
  · rintro y ⟨l,r⟩ z ⟨m,s⟩ eq
    have := ((block p h l).2.mp r).2
    have := ((block p h m).2.mp s).2
    omega
  · rintro x ⟨l,r⟩
    have b : 9*x+6 < 9*B := by omega
    refine ⟨9*x+6, ⟨b, (block p h b).2.mpr ?_⟩, by omega⟩
    rw [show (9*x+6)/9=x by omega]
    exact ⟨r,by omega⟩

-- The boundary carries only two possible digit patterns. Each
-- step copies the old row in order and appends at least one entry.
abbrev edge (n B : ℕ) := (B%3 = 0 ∧ variation B = n+1) ∨
  (B%3 = 1 ∧ variation B = n ∧ variation (B+1) = n)

theorem advance {n B : ℕ} (p : 0<n) (q : 0<B) (h : Cap n B) (e : edge n B) :
    ∃ C, 0<C ∧ Cap (n+2) C ∧ edge (n+2) C ∧ count (R n) B < count (R (n+2)) C := by
  have grow (C : ℕ) (l : 9*B+(if B%3=0 then 3 else 6)<C) : count (R n) B < count (R (n+2)) C := by
    rw [← count_step p h]
    apply lt_of_le_of_lt (count_monotone _ (show 9*B ≤ 9*B+(if B%3=0 then 3 else 6) by omega))
    apply count_strict_mono _ l
    unfold edge at e
    exact ⟨by omega, by rw [pair q (by split <;> decide)]; split <;> omega⟩
  rcases e with ⟨d,v⟩ | ⟨d,v,w⟩
  · refine ⟨9*B+6, by omega, ?_, .inl ⟨by omega,?_⟩, grow _ (by split <;> omega)⟩
    · intro y l
      by_cases t : y<9*B
      · exact (block p h t).1
      have z := pair (b:=y-9*B) q (by omega)
      rw [show 9*B+(y-9*B)=y by omega] at z
      unfold safe; omega
    · rw [pair q (by decide)]; omega
  · have u := pair (b:=1) (x:=B+1) (by omega) (by decide)
    have a := pair (b:=2) (x:=B+1) (by omega) (by decide)
    rw [show 9*(B+1)+1=9*B+10 by omega] at u
    rw [show 9*(B+1)+2=9*B+10+1 by omega] at a
    refine ⟨9*B+10, by omega, ?_, .inr ⟨by omega,by omega,by omega⟩, grow _ (by split <;> omega)⟩
    intro y l
    by_cases t : y<9*B
    · exact (block p h t).1
    by_cases m : y=9*B+9
    · have z := pair (b:=0) (x:=B+1) (by omega) (by decide)
      rw [show 9*(B+1)+0=y by omega] at z
      unfold safe; omega
    have z := pair (b:=y-9*B) q (by omega)
    rw [show 9*B+(y-9*B)=y by omega] at z
    unfold safe; omega

theorem frontier (n : ℕ) (p : 0<n) :
    ∃ B, 0<B ∧ Cap n B ∧ edge n B ∧ n ≤ 2*count (R n) B+2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|_|m
    · omega
    · exact ⟨6, by decide, fun x l => (by decide : ∀ i : Fin 6, safe 1 i) ⟨x,l⟩,
        by decide,by omega⟩
    · exact ⟨19, by decide, fun x l => (by decide : ∀ i : Fin 19, safe 2 i) ⟨x,l⟩,
        by decide,by omega⟩
    obtain ⟨B,q,h,e,c⟩ := ih (m+1) (by omega) (by omega)
    obtain ⟨C,r,H,E,L⟩ := advance (by omega) q h e
    change _ < count (R (m+1+1+1)) C at L
    exact ⟨C,r,H,E,by omega⟩

theorem many (n : ℕ) : (Set.ofPred (R n)).Infinite := by
  have seed (r : ℕ) : ∃ x, R r x := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      rcases r with _|_|m
      · exact ⟨1,by decide⟩
      · exact ⟨3,by decide⟩
      obtain ⟨x,p,v⟩ := ih m (by omega)
      exact ⟨9*x+6,by omega,by rw [pair p (by decide)]; omega⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  induction b with
  | zero => obtain ⟨x,h⟩ := seed n; exact ⟨x,h,h.1⟩
  | succ b ih =>
    obtain ⟨x,⟨p,v⟩,l⟩ := ih
    exact ⟨3*x+x%3,⟨by omega,by rw [digit p (by omega)]; omega⟩,by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a297441.main := by
  intro k
  let c n := nth (R n) k
  have spec n : R n (c n) := nth_mem_of_infinite (many n) k
  have rank n : count (R n) (c n) = k := count_nth_of_infinite (many n) k
  refine ⟨c,fun r => ⟨(spec r).1,(spec r).2,?_⟩,2*k+3,?_⟩
  · simpa only [count,List.countP_eq_length_filter] using rank r
  have step (n : ℕ) (l : 2*k+3 ≤ n) : c (n+2) = 9*c n+6 := by
    have p : 0<n := by omega
    obtain ⟨B,_,h,_,g⟩ := frontier n p
    have u : c n < B := nth_lt_of_lt_count (by omega)
    have v : c (n+2) < 9*B := nth_lt_of_lt_count (by rw [count_step p h]; omega)
    obtain ⟨r,s⟩ := (block p h v).2.mp (spec _)
    have t := count_step p (show Cap n (c n) from fun x a => h x (by omega))
    have w := count_step p (show Cap n (c n+1) from fun x a => h x (by omega))
    rw [count_succ_eq_succ_count (spec n),rank] at w
    rw [rank] at t
    have := rank (n+2)
    have := lt_of_count_lt_count (show count (R (n+2)) (c (n+2)) < count (R (n+2)) (9*(c n+1)) by omega)
    by_cases a : c (n+2) < 9*c n
    · have := count_strict_mono (spec (n+2)) a
      omega
    omega
  intro n l
  have := step n l
  have h : c (n+3) = 9*c (n+1)+6 := step (n+1) (by omega)
  omega
