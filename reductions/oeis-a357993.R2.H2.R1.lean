import OMAReductions.R_oeis_a357993_R2

/-!
# A357993 — finite rank transitions between successive powers of two

Credit: @billylubanski (Codex, GPT-6). Sources: https://oeis.org/A357993
and https://oeis.org/A357961. Uses the unused-rank formulation of @treybeathard-jpg
and the elementary prefix and binary bounds of @thehalvo (cited below).

At time 2^e−e, store the current weight minus one and the weights minus one
of the unused labels strictly below 2^e, in order. One move removes the entry
at the current zero-based rank and makes it the new rank. A run returns none
if its finite buffer is exhausted. Appending an untouched suffix preserves a
successful run.

After adjoining 2^e, the entries above it repeat the original weights raised
by one. When a finite comparison matches the initial trajectory with one
extra unused entry in front, that entry is never selected during the shared
trajectory. All later moves then commute with the rank shift up to the next
dyadic cut. The calculation below proves the strict deadline for 3 ≤ e ≤ 66
and obtains the exact starting state at e = 67.

H1 asks for continuation of these finite matches. H2 asks that every reachable
state passes the local deadline test. Rank zero in a residual list includes
any unused power of two. Neither statement assumes the original permutation
or asks to follow it from 1 to an exponential index.
-/

namespace OMA.R_oeis_a357993_R2_H2_R1
open OMA.S_oeis_a357993
open scoped Classical

/-- Existence of a chain of synchronized finite transitions to each level. -/
def H1 : Prop :=
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let seed (b : ℕ) : (ℕ × List ℕ) :=
    (0, (List.range (b-1)).map (fun j => code (j+2)))
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let paired := fun (s : ℕ → (ℕ × List ℕ)) (i : ℕ) =>
    ∃ (t b p : ℕ) (u : (ℕ × List ℕ)),
      1 ≤ t ∧ t ≤ 2^i-i ∧ 1 ≤ b ∧ b < 2^i ∧
      run (t-1) (seed b) = some u ∧
      run (i+t-1) (cover (s i) b) = some (raised p u) ∧
      s (i+1) = raised p (s i)
  ∀ e : ℕ, 67 ≤ e → ∃ s : ℕ → (ℕ × List ℕ),
    s 67 = (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66]) ∧
    ∀ i, 67 ≤ i → i < e → paired s i

/-- After 3e−1 removals from a reachable cut, no zero remains in a sufficient buffer. -/
def H2 : Prop :=
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let seed (b : ℕ) : (ℕ × List ℕ) :=
    (0, (List.range (b-1)).map (fun j => code (j+2)))
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let paired := fun (s : ℕ → (ℕ × List ℕ)) (i : ℕ) =>
    ∃ (t b p : ℕ) (u : (ℕ × List ℕ)),
      1 ≤ t ∧ t ≤ 2^i-i ∧ 1 ≤ b ∧ b < 2^i ∧
      run (t-1) (seed b) = some u ∧
      run (i+t-1) (cover (s i) b) = some (raised p u) ∧
      s (i+1) = raised p (s i)
  ∀ (e : ℕ) (s : ℕ → (ℕ × List ℕ)), 67 ≤ e →
    s 67 = (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66]) →
    (∀ i, 67 ≤ i → i < e → paired s i) →
    ∃ (b : ℕ) (v : (ℕ × List ℕ)), b < 2^e ∧ run (3*e-1) (cover (s e) b) = some v ∧ 0 ∉ v.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3db5d88230150ab43a3a371d2b4f11ea939875f/reductions/oeis-a357993.R1.lean (via LTS Wiki)
-- Elementary unused-count and digit lemmas from @thehalvo.
lemma unused_succ (a : ℕ → ℕ) (n m : ℕ) :
    Unused a (n + 1) m ↔ Unused a n m ∧ a (n + 1) ≠ m := by
  unfold Unused
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨h, ha⟩
    exact ⟨⟨h, fun i hi => ha i ⟨hi.1, by omega⟩⟩, ha _ ⟨by omega, le_rfl⟩⟩
  · rintro ⟨⟨h, ha⟩, hlast⟩
    refine ⟨h, fun i hi => ?_⟩
    rcases Nat.lt_or_ge n i with hni | hin
    · simpa [show i = n + 1 by omega] using hlast
    · exact ha i ⟨hi.1, hin⟩

lemma free_set (a : ℕ → ℕ) (n x : ℕ) :
    unusedBelow a n (x + 1) = ((Finset.Icc 1 x) \ ((Finset.Icc 1 n).image a)).card := by
  classical
  unfold unusedBelow
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Unused, Finset.mem_sdiff,
    Finset.mem_Icc, Finset.mem_image]
  aesop

lemma hole_lower (a : ℕ → ℕ) (n x : ℕ) : x ≤ unusedBelow a n (x + 1) + n := by
  classical
  rw [free_set]
  have h := Finset.le_card_sdiff ((Finset.Icc 1 n).image a) (Finset.Icc 1 x)
  have hc := Finset.card_image_le (s := Finset.Icc 1 n) (f := a)
  simp at h hc
  omega

lemma binary_weight_bound (m k : ℕ) (hm : m < 2 ^ k) : (Nat.digits 2 m).sum ≤ k := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, d < 2) : l.sum ≤ l.length := by
    induction l with
    | nil => simp
    | cons h t ih =>
      have hh := hl h (by simp)
      have ht := ih (fun i hi => hl i (by simp [hi]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (aux _ (fun _ hi => Nat.digits_lt_base (by decide) hi)).trans
    ((Nat.digits_length_le_iff (by decide) _).2 hm)

lemma positive_weight {x : ℕ} (hx : 0 < x) : 0 < (Nat.digits 2 x).sum := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [Nat.digits_eq_cons_digits_div (by decide) hx.ne', List.sum_cons]
    by_cases h : x / 2 = 0
    · have : x = 1 := by omega
      subst x; decide
    · have hlt : x / 2 < x := Nat.div_lt_self hx (by decide)
      have hi := ih _ hlt (by omega)
      change 0 < x % 2 + (Nat.digits 2 (x / 2)).sum
      omega

lemma weight_offset {e j : ℕ} (hj : j < 2 ^ e) :
    (Nat.digits 2 (2 ^ e + j)).sum = (Nat.digits 2 j).sum + 1 := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) j).2 hj
  have hd := Nat.digits_append_zeroes_append_digits (b := 2) (n := j) (m := 1)
    (k := e - (Nat.digits 2 j).length) (by decide) (by decide)
  rw [Nat.add_sub_of_le hlen, Nat.mul_one, Nat.add_comm j] at hd
  rw [← hd]
  simp

section PrefixBounds
variable {a : ℕ → ℕ}
lemma index_bound (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    {n : ℕ} (hn : 0 < n) : a (n + 1) ≤ n + (Nat.digits 2 (a n)).sum := by
  obtain ⟨hu, hw⟩ := rule n hn
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hu.1.ne'
  have hl := hole_lower a n v
  rw [← hw, hv]
  change v + 1 ≤ n + (unusedBelow a n (v + 1) + 1)
  omega

lemma prefix_bound (first : a 1 = 1) (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
      unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum)
    (k n : ℕ) (hn : 0 < n) (hi : n + k ≤ 2 ^ k) (hk : 0 < k) :
    a n < 2 ^ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · rw [show (0:ℕ) + 1 = 1 by rfl, first]
      exact one_lt_pow₀ (by decide) hk.ne'
    · have hb := binary_weight_bound _ k (ih hp (by omega))
      have hv := index_bound rule hp
      omega

end PrefixBounds

-- A finite calculation of 61 pairs of runs, checked by the kernel.
-- Each row gives the zero-based protected rank, time and buffer length.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma rank_table :
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let seed (b : ℕ) : (ℕ × List ℕ) :=
    (0, (List.range (b-1)).map (fun j => code (j+2)))
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let tapeOK (e : ℕ) (s : (ℕ × List ℕ)) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
    rows.foldr (fun row (tail : ℕ → (ℕ × List ℕ) → Bool) (i : ℕ) (q : (ℕ × List ℕ)) =>
      let p := row.1
      let t := row.2.1
      let b := row.2.2
      (decide (1 ≤ t ∧ t ≤ 2^i-i ∧ 1 ≤ b ∧ b < 2^i) &&
       (run (t-1) (seed b)).any (fun u =>
         (run (i+t-1) (cover q b) == some (raised p u)) &&
         (run (3*i-1) (cover q b)).any (fun v => !v.2.contains 0))) &&
      tail (i+1) (raised p q)) (fun _ _ => true) e s
  tapeOK 6 (4,[2,2,4,4,5])
    [(4,36,38),(3,36,38),(4,7,18),(5,67,70),(6,36,38),(6,36,38),
     (7,67,70),(8,40,42),(8,67,70),(9,67,70),(10,36,38),(10,71,73),
     (11,66,68),(12,162,164),(13,98,100),(15,162,164),(2,66,68),(15,162,164),
     (16,71,73),(22,66,68),(18,162,164),(18,162,164),(19,162,164),(23,162,164),
     (21,162,164),(21,162,164),(22,162,164),(28,162,164),(26,162,164),(24,162,164),
     (25,291,294),(27,162,164),(29,162,164),(27,71,81),(33,162,164),(29,194,198),
     (32,162,164),(32,162,164),(36,291,294),(32,169,173),(37,162,164),(43,291,294),
     (36,578,582),(39,162,164),(36,291,294),(37,291,294),(48,291,294),(48,163,166),
     (39,291,294),(50,96,113),(51,162,164),(41,254,257),(52,163,166),(53,291,294),
     (43,254,257),(54,162,164),(52,254,257),(50,291,294),(54,291,294),(54,254,257),
     (51,291,294)] = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem main : H1 → H2 → OMA.R_oeis_a357993_R2.H2 := by
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let seed (b : ℕ) : (ℕ × List ℕ) :=
    (0, (List.range (b-1)).map (fun j => code (j+2)))
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  have run_zero (s : (ℕ × List ℕ)) : run 0 s = some s := by rfl
  have run_succ (k : ℕ) (s : (ℕ × List ℕ)) : run (k+1) s = (advance s).bind (run k) := by rfl
  have run_add (i j : ℕ) (s : (ℕ × List ℕ)) :
      run (i+j) s = (run i s).bind (run j) := by
    induction i generalizing s with
    | zero => simp [run_zero]
    | succ i ih =>
      rw [Nat.succ_add, run_succ, run_succ]
      cases advance s with
      | none => rfl
      | some t => exact ih t

  have advance_extend {s t : (ℕ × List ℕ)} (z : List ℕ) (h : advance s = some t) :
      advance (extend s z) = some (extend t z) := by
    obtain ⟨r,l⟩ := s
    simp only [advance, extend] at h ⊢
    cases hget : l[r]? with
    | none => simp [hget] at h
    | some v =>
      have hl := (List.getElem?_eq_some_iff.mp hget).choose
      simp only [hget, Option.map_some, Option.some.injEq] at h
      subst t
      rw [List.getElem?_append_left hl, hget,
        List.eraseIdx_append_of_lt_length hl]
      rfl

  have advance_raised {s t : (ℕ × List ℕ)} (p : ℕ) (h : advance s = some t) :
      advance (raised p s) = some (raised p t) := by
    obtain ⟨r,l⟩ := s
    simp only [advance, raised] at h ⊢
    cases hget : l[r]? with
    | none => simp [hget] at h
    | some v =>
      simp only [hget, Option.map_some, Option.some.injEq] at h
      subst t
      simp [hget, List.eraseIdx_map]

  have run_transport (F : (ℕ × List ℕ) → (ℕ × List ℕ))
      (hf : ∀ {s t}, advance s = some t → advance (F s) = some (F t))
      {k : ℕ} {s t : (ℕ × List ℕ)} (h : run k s = some t) :
      run k (F s) = some (F t) := by
    induction k generalizing s with
    | zero => simp [run_zero] at h; subst t; rfl
    | succ k ih =>
      rw [run_succ] at h ⊢
      cases he : advance s with
      | none => simp [he] at h
      | some v =>
        rw [he] at h
        rw [hf he]
        exact ih h

  have run_extend {k : ℕ} {s t : (ℕ × List ℕ)} (z : List ℕ) (h : run k s = some t) :
      run k (extend s z) = some (extend t z) :=
    run_transport (fun q => extend q z) (advance_extend z) h

  have run_raised {k : ℕ} {s t : (ℕ × List ℕ)} (p : ℕ) (h : run k s = some t) :
      run k (raised p s) = some (raised p t) :=
    run_transport (raised p) (advance_raised p) h

  let Follows (a : ℕ → ℕ) : Prop :=
    ∀ n : ℕ, 0 < n → Unused a n (a (n + 1)) ∧
        unusedBelow a n (a (n + 1)) + 1 = (Nat.digits 2 (a n)).sum

  let mask (a : ℕ → ℕ) (n : ℕ) (l : List ℕ) : List ℕ :=
    (l.filter (fun v => decide (Unused a n v))).map code

  let actual (a : ℕ → ℕ) (n M : ℕ) : (ℕ × List ℕ) :=
    (code (a n), mask a n (List.range M))

  have mask_append (a : ℕ → ℕ) (n : ℕ) (l r : List ℕ) :
      mask a n (l ++ r) = mask a n l ++ mask a n r := by
    simp [mask]

  have mask_size (a : ℕ → ℕ) (n m : ℕ) :
      (mask a n (List.range m)).length = unusedBelow a n m := by
    unfold mask unusedBelow
    rw [List.length_map, ← List.toFinset_card_of_nodup
      (List.Nodup.filter _ (List.nodup_range (n := m)))]
    simp [List.toFinset_filter, List.toFinset_range]

  have mask_same {a : ℕ → ℕ} {n : ℕ} {l : List ℕ} (h : a (n+1) ∉ l) :
      mask a (n+1) l = mask a n l := by
    unfold mask
    congr 1
    apply List.filter_congr
    intro x hx
    have he : a (n+1) ≠ x := fun e => h (e.symm ▸ hx)
    simp [unused_succ, he]

  have mask_all {a : ℕ → ℕ} {n : ℕ} {l : List ℕ} (h : ∀ x ∈ l, Unused a n x) :
      mask a n l = l.map code := by
    unfold mask
    rw [List.filter_eq_self.mpr (by simpa using h)]

  have actual_advance {a : ℕ → ℕ} (hr : Follows a) {n M : ℕ} (hn : 0 < n)
      (hM : a (n+1) < M) :
      advance (actual a n M) = some (actual a (n+1) M) := by
    let v := a (n+1)
    let A := List.range v
    let B := (List.range (M-(v+1))).map (fun x => v+1+x)
    have hrng : List.range M = (A ++ [v]) ++ B := by
      have he : M = v + 1 + (M - (v+1)) := by dsimp [v]; omega
      calc
        _ = List.range (v+1+(M-(v+1))) := congrArg List.range he
        _ = _ := by rw [List.range_add (n := v+1), List.range_succ]
    have ha : a (n+1) ∉ A := by simp [A,v]
    have hb : a (n+1) ∉ B := by simp [B,v]; intros; omega
    have hu : Unused a n v := (hr n hn).1
    have hf : ¬ Unused a (n+1) v := by simp [unused_succ,v]
    have h1 : mask a n [v] = [code v] := by simp [mask,hu]
    have h2 : mask a (n+1) [v] = [] := by simp [mask,hf]
    have hc : code (a n) = (mask a n A).length := by
      unfold code; rw [← (hr n hn).2, mask_size]
      rfl
    simp only [actual, advance, hrng, mask_append, mask_same ha, mask_same hb, h1, h2,
      hc, List.append_nil]
    simp only [List.append_assoc, List.singleton_append]
    rw [List.getElem?_append_right (le_refl _), List.eraseIdx_append_of_length_le (le_refl _)]
    simp [v]

  have actual_run {a : ℕ → ℕ} (hr : Follows a) {n M k : ℕ} (hn : 0 < n)
      (hM : ∀ i, n < i → i ≤ n+k → a i < M) :
      run k (actual a n M) = some (actual a (n+k) M) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run_add k 1, ih (by intro i h u; exact hM i h (by omega))]
      change (advance (actual a (n+k) M)).bind (run 0) = _
      rw [actual_advance hr (by omega) (hM (n+k+1) (by omega) (by omega))]
      rfl

  have seed_eq {a : ℕ → ℕ} (h1 : a 1 = 1) {b : ℕ} (hb : 1 ≤ b) :
      actual a 1 (b+1) = seed b := by
    have he : List.range (b+1) = [0,1] ++ (List.range (b-1)).map (fun i => i+2) := by
      conv => lhs; rw [show b+1 = 2+(b-1) by omega, List.range_add]
      simp [show List.range 2 = [0,1] by rfl, Nat.add_comm]
    have hu : ∀ v ∈ (List.range (b-1)).map (fun i => i+2), Unused a 1 v := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      simp [Unused, h1]
    have h0 : mask a 1 [0,1] = [] := by
      simp [mask, Unused]
      exact ⟨1, le_rfl, le_rfl, h1⟩
    simp only [actual, h1, he, mask_append, mask_all hu, h0, List.nil_append,
      List.map_map, Function.comp_def, seed]
    rfl

  have code_pow {e j : ℕ} (hj : j < 2^e) :
      code (2^e + j) = (Nat.digits 2 j).sum := by
    unfold code; rw [weight_offset hj]; omega

  have cover_eq {a : ℕ → ℕ} (ha : a 1 = 1) (hr : Follows a)
      {e n : ℕ} (he : 0 < e) (hn : n+e ≤ 2^e) :
      actual a n (2^(e+1)) = cover (actual a n (2^e)) (2^e-1) := by
    let X := 2^e
    have hp : 0 < X := by dsimp [X]; positivity
    let B := (List.range (X-1)).map fun i => X+(i+1)
    have heq : List.range (2^(e+1)) = List.range X ++ (X :: B) := by
      have hlen : 2^(e+1) = (X+1)+(X-1) := by rw [pow_succ]; change X*2 = _; omega
      rw [hlen, List.range_add (n := X+1), List.range_succ, List.append_assoc, List.singleton_append]
      dsimp [B]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    have hu : ∀ v ∈ X :: B, Unused a n v := by
      intro v hv
      have hg : X ≤ v := by
        rcases List.mem_cons.mp hv with h|h
        · omega
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
          omega
      refine ⟨by omega, fun i hi => ?_⟩
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      have ht : a i < X := prefix_bound ha hr e i hl (by omega) he
      omega
    have hz : code X = 0 := by
      simpa [X] using code_pow (j:=0) (e:=e) hp
    have hb : B.map code = (List.range (X-1)).map (fun i => code (i+1) + 1) := by
      dsimp [B]
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      have hlt := List.mem_range.mp hi
      have hbit : 0 < (Nat.digits 2 (i+1)).sum := positive_weight (by omega)
      change code (2^e + (i+1)) = _
      rw [code_pow (show i+1 < 2^e from (show i+1 < X by omega))]; unfold code
      omega
    simp only [actual, heq, mask_append, mask_all hu, List.map_cons, hz, hb]
    rfl

  let more (b B : ℕ) := (List.range (B-b)).map (fun i => code (b+1+i))

  have seed_more {b B : ℕ} (hp : 1 ≤ b) (hb : b ≤ B) :
      seed B = extend (seed b) (more b B) := by
    unfold seed extend more
    simp only
    rw [show B-1 = (b-1)+(B-b) by omega, List.range_add, List.map_append, List.map_map]
    congr 2
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    congr 1
    omega

  have cover_more (s : (ℕ × List ℕ)) {b B : ℕ} (hb : b ≤ B) :
      cover s B = extend (cover s b) ((more b B).map Nat.succ) := by
    let g := fun j => code (j+1)+1
    have he : (List.range B).map g = (List.range b).map g ++ (more b B).map Nat.succ := by
      conv => lhs; rw [show B = b+(B-b) by omega, List.range_add, List.map_append, List.map_map]
      unfold more
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, g, Nat.add_assoc, Nat.add_comm 1]
    change (s.1, s.2 ++ (0 :: (List.range B).map g)) =
      (s.1, (s.2 ++ (0 :: (List.range b).map g)) ++ (more b B).map Nat.succ)
    rw [he, List.append_assoc, List.cons_append]

  have raised_extend (p : ℕ) (u : (ℕ × List ℕ)) (z : List ℕ) :
      extend (raised p u) (z.map Nat.succ) = raised p (extend u z) := by
    simp [extend, raised]

  let cut (e : ℕ) := 2^e - e
  let snapshot (a : ℕ → ℕ) (e : ℕ) := actual a (cut e) (2^e)

  have cut_big (e : ℕ) (he : 4 ≤ e) : 3*e ≤ 2^e := by
    induction e, he using Nat.le_induction with
    | base => decide
    | succ e he ih => rw [pow_succ]; omega

  have cut_iterate {a : ℕ → ℕ} (ha : a 1 = 1) (hr : Follows a)
      {e : ℕ} (he : 4 ≤ e) :
      run (2^e-1) (cover (snapshot a e) (2^e-1)) = some (snapshot a (e+1)) := by
    have hh := cut_big e he
    have hx : cut e + (2^e - 1) = cut (e+1) := by unfold cut; rw [pow_succ]; omega
    unfold snapshot
    rw [← cover_eq ha hr (by omega) (by unfold cut; omega)]
    rw [actual_run hr (by unfold cut; omega) ?_, hx]
    intro i hi hle
    apply prefix_bound ha hr _ _ (by omega) _ (by omega)
    rw [pow_succ]; unfold cut at hle; omega

  have sync_once {a : ℕ → ℕ} (ha : a 1 = 1) (hr : Follows a)
      {e t b p : ℕ} {u : (ℕ × List ℕ)} (he : 4 ≤ e) (ht : 1 ≤ t)
      (hu : t ≤ 2^e-e) (hp : 1 ≤ b) (hb : b < 2^e)
      (h1 : run (t-1) (seed b) = some u)
      (h2 : run (e+t-1) (cover (snapshot a e) b) = some (raised p u)) :
      snapshot a (e+1) = raised p (snapshot a e) := by
    let X := 2^e
    have hh := cut_big e he
    have hbe : b ≤ X-1 := by unfold X; omega
    let z := more b (X-1)
    have hC : run (cut e - t) (extend u z) = some (snapshot a e) := by
      have hl : run (cut e-1) (seed (X-1)) = some (snapshot a e) := by
        rw [← seed_eq ha (by unfold X; omega), show X-1+1=2^e by unfold X;omega]
        rw [actual_run hr (by omega) ?_, show 1+(cut e-1)=cut e by unfold cut;omega]
        · intro i hi hle; apply prefix_bound ha hr _ _ (by omega) _ (by omega)
          unfold cut at hle; omega
      rw [seed_more hp hbe, show cut e-1 = (t-1)+(cut e-t) by unfold cut;omega,
          run_add, run_extend z h1] at hl
      exact hl
    have hl := cut_iterate ha hr he
    rw [cover_more _ (show b ≤ 2^e-1 from hbe)] at hl
    conv at hl => lhs; arg 1; rw [show 2^e-1 = (e+t-1) + (cut e-t) by unfold cut;omega]
    rw [run_add] at hl
    have hj : run (e+t-1) (extend (cover (snapshot a e) b) (z.map Nat.succ)) =
        some (raised p (extend u z)) := by
      rw [run_extend _ h2, raised_extend]
    rw [hj] at hl
    change run (cut e-t) (raised p (extend u z)) = some (snapshot a (e+1)) at hl
    exact Option.some.inj (hl.symm.trans (run_raised p hC))

  let early (a : ℕ → ℕ) (e : ℕ) : Prop := ¬ Unused a (2^e+2*e-1) (2^e)

  have no_zero_early {a : ℕ → ℕ} {e M : ℕ} (he : 2^e < M)
      (h : 0 ∉ (actual a (2^e+2*e-1) M).2) : early a e := by
    intro hf
    apply h
    have hz : code (2^e) = 0 := by
      simpa using code_pow (j:=0) (e:=e) (by positivity)
    exact List.mem_map.mpr ⟨2^e, List.mem_filter.mpr ⟨List.mem_range.mpr he,
      decide_eq_true hf⟩, hz⟩

  have hit_once {a : ℕ → ℕ} (ha : a 1 = 1) (hr : Follows a)
      {e b : ℕ} {v : (ℕ × List ℕ)} (he : 4 ≤ e) (hb : b < 2^e)
      (h1 : run (3*e-1) (cover (snapshot a e) b) = some v)
      (h2 : 0 ∉ v.2) : early a e := by
    have hh := cut_big e he
    have hz : cut e + (3*e-1) = 2^e+2*e-1 := by unfold cut; omega
    have ht : 2^e < 2^(e+1) := by rw [pow_succ]; omega
    apply no_zero_early ht
    have hrun := run_extend ((more b (2^e-1)).map Nat.succ) h1
    rw [← cover_more (snapshot a e) (show b ≤ 2^e-1 by omega)] at hrun
    unfold snapshot at hrun
    rw [← cover_eq ha hr (by omega) (by unfold cut; omega),
      actual_run hr (by unfold cut; omega) ?_, hz, Option.some.injEq] at hrun
    · rw [hrun]
      simp [extend,h2]
    · intro i hi hi'
      apply prefix_bound ha hr _ _ (by omega) _ (by omega)
      rw [hz] at hi'
      rw [pow_succ]
      omega

  have base_six {a : ℕ → ℕ} (ha : a 1 = 1) (hr : Follows a) :
      snapshot a 6 = (4,[2,2,4,4,5]) := by
    have hc : run 57 (seed 63) = some (4,[2,2,4,4,5]) := by decide +kernel
    rw [← seed_eq ha (by decide), actual_run hr (n:=1) (by decide) ?_, Option.some.injEq] at hc
    · exact hc
    · intro i hi hu
      exact prefix_bound ha hr 6 i (by omega) (by change i+6 ≤ 64; omega) (by decide)

  have tiny {a : ℕ → ℕ} (ha : a 1 = 1) (hr : Follows a) (e : ℕ) (hl : 3 ≤ e)
      (hu : e ≤ 5) : early a e := by
    have hsmall : 2^e + 2 + (e+1) ≤ 2^(e+1) := by
      have : e=3 ∨ e=4 ∨ e=5 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hlim : 2^e < 2^(e+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hz : ((run (2^e+1) (seed (2^(e+1)-1))).map (fun v => decide (0 ∈ v.2))) =
        some false := by
      have : e=3 ∨ e=4 ∨ e=5 := by omega
      rcases this with rfl | rfl | rfl <;> decide +kernel
    have actual_small : run (2^e+1) (seed (2^(e+1)-1)) =
        some (actual a (1+(2^e+1)) (2^(e+1))) := by
      rw [← seed_eq ha (by omega), Nat.sub_add_cancel (show 1 ≤ 2^(e+1) by omega)]
      apply actual_run hr (n:=1) (k:=2^e+1) (M:=2^(e+1)) (by decide)
      intro i hi hi'
      exact prefix_bound ha hr (e+1) i (by omega) (by omega) (by omega)
    have heq : decide (0 ∈ (actual a (1+(2^e+1)) (2^(e+1))).2) = false :=
      Option.some.inj ((congrArg (Option.map (fun v : (ℕ × List ℕ) => decide (0 ∈ v.2)))
        actual_small).symm.trans hz)
    have hnil := of_decide_eq_false heq
    intro hf
    apply hnil
    have h0 : code (2^e) = 0 := by
      simpa using code_pow (j:=0) (e:=e) (by positivity)
    refine List.mem_map.mpr ⟨2^e,List.mem_filter.mpr ⟨List.mem_range.mpr hlim,
      decide_eq_true ?_⟩,h0⟩
    refine ⟨hf.1,fun i hi => hf.2 i ?_⟩
    simp only [Finset.mem_Icc] at hi ⊢
    omega

  let tapeOK (e : ℕ) (s : (ℕ × List ℕ)) (rows : List (ℕ × ℕ × ℕ)) : Bool :=
    rows.foldr (fun row (tail : ℕ → (ℕ × List ℕ) → Bool) (i : ℕ) (q : (ℕ × List ℕ)) =>
      let p := row.1
      let t := row.2.1
      let b := row.2.2
      (decide (1 ≤ t ∧ t ≤ 2^i-i ∧ 1 ≤ b ∧ b < 2^i) &&
       (run (t-1) (seed b)).any (fun u =>
         (run (i+t-1) (cover q b) == some (raised p u)) &&
         (run (3*i-1) (cover q b)).any (fun v => !v.2.contains 0))) &&
      tail (i+1) (raised p q)) (fun _ _ => true) e s
  have tape_step (e : ℕ) (s : (ℕ × List ℕ)) (p t b : ℕ) (rows : List (ℕ × ℕ × ℕ)) :
      tapeOK e s ((p,t,b) :: rows) =
      ((decide (1 ≤ t ∧ t ≤ 2^e-e ∧ 1 ≤ b ∧ b < 2^e) &&
        (run (t-1) (seed b)).any (fun u =>
          (run (e+t-1) (cover s b) == some (raised p u)) &&
          (run (3*e-1) (cover s b)).any (fun v => !v.2.contains 0))) &&
        tapeOK (e+1) (raised p s) rows) := by rfl
  have byRuns (e : ℕ) (s : (ℕ × List ℕ)) (p t b : ℕ)
      (h : (decide (1 ≤ t ∧ t ≤ 2^e-e ∧ 1 ≤ b ∧ b < 2^e) &&
        (run (t-1) (seed b)).any (fun u =>
          (run (e+t-1) (cover s b) == some (raised p u)) &&
          (run (3*e-1) (cover s b)).any (fun v => !v.2.contains 0))) = true) :
      ∃ (t b : ℕ) (u v : (ℕ × List ℕ)), 1 ≤ t ∧ t ≤ 2^e-e ∧ 1 ≤ b ∧ b < 2^e ∧
        run (t-1) (seed b) = some u ∧ run (e+t-1) (cover s b) = some (raised p u) ∧
        run (3*e-1) (cover s b) = some v ∧ 0 ∉ v.2 := by
    cases hu : run (t-1) (seed b) with
    | none => simp [hu] at h
    | some u =>
      cases hv : run (3*e-1) (cover s b) with
      | none => simp [hu,hv] at h
      | some v =>
        simp [hu,hv] at h
        exact ⟨t,b,u,v,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,hu,h.2.1,hv,h.2.2⟩

  have passRows (P : ℕ → (ℕ × List ℕ) → Prop) (G : ℕ → Prop)
      (step : ∀ (e : ℕ) (s : (ℕ × List ℕ)) (p : ℕ), 6 ≤ e → P e s →
        (∃ (t b : ℕ) (u v : (ℕ × List ℕ)), 1 ≤ t ∧ t ≤ 2^e-e ∧ 1 ≤ b ∧ b < 2^e ∧
          run (t-1) (seed b) = some u ∧ run (e+t-1) (cover s b) = some (raised p u) ∧
          run (3*e-1) (cover s b) = some v ∧ 0 ∉ v.2) →
        G e ∧ P (e+1) (raised p s))
      (rows : List (ℕ × ℕ × ℕ)) (e : ℕ) (s : (ℕ × List ℕ)) (he : 6 ≤ e) (base : P e s)
      (h : tapeOK e s rows = true) :
      (∀ i, e ≤ i → i < e+rows.length → G i) ∧
        P (e+rows.length) (rows.foldl (fun t z => raised z.1 t) s) := by
    induction rows generalizing e s with
    | nil => exact ⟨fun i h1 h2 => (not_lt_of_ge h1 h2).elim, base⟩
    | cons row rows ih =>
      obtain ⟨p,t,b⟩ := row
      rw [tape_step, Bool.and_eq_true] at h
      obtain ⟨g,hs⟩ := step e s p he base (byRuns e s p t b h.1)
      obtain ⟨grest,hrest⟩ := ih (e+1) (raised p s) (by omega) hs h.2
      simp only [List.length_cons,List.foldl_cons,
        show e+(rows.length+1) = e+1+rows.length by omega]
      refine ⟨?_, hrest⟩
      intro i h1 h2
      by_cases eq : i = e
      · exact eq.symm ▸ g
      · exact grest i (by omega) h2

  have finite_certs (P : ℕ → (ℕ × List ℕ) → Prop) (G : ℕ → Prop)
      (base : P 6 (4,[2,2,4,4,5]))
      (step : ∀ (e : ℕ) (s : (ℕ × List ℕ)) (p : ℕ), 6 ≤ e → P e s →
        (∃ (t b : ℕ) (u v : (ℕ × List ℕ)), 1 ≤ t ∧ t ≤ 2^e-e ∧ 1 ≤ b ∧ b < 2^e ∧
          run (t-1) (seed b) = some u ∧ run (e+t-1) (cover s b) = some (raised p u) ∧
          run (3*e-1) (cover s b) = some v ∧ 0 ∉ v.2) →
        G e ∧ P (e+1) (raised p s)) :

      (∀ i, 6 ≤ i → i ≤ 66 → G i) ∧
        P 67 (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66]) := by
    let rows : List (ℕ × ℕ × ℕ) :=
      [(4,36,38),(3,36,38),(4,7,18),(5,67,70),(6,36,38),(6,36,38),
       (7,67,70),(8,40,42),(8,67,70),(9,67,70),(10,36,38),(10,71,73),
       (11,66,68),(12,162,164),(13,98,100),(15,162,164),(2,66,68),(15,162,164),
       (16,71,73),(22,66,68),(18,162,164),(18,162,164),(19,162,164),(23,162,164),
       (21,162,164),(21,162,164),(22,162,164),(28,162,164),(26,162,164),(24,162,164),
       (25,291,294),(27,162,164),(29,162,164),(27,71,81),(33,162,164),(29,194,198),
       (32,162,164),(32,162,164),(36,291,294),(32,169,173),(37,162,164),(43,291,294),
       (36,578,582),(39,162,164),(36,291,294),(37,291,294),(48,291,294),(48,163,166),
       (39,291,294),(50,96,113),(51,162,164),(41,254,257),(52,163,166),(53,291,294),
       (43,254,257),(54,162,164),(52,254,257),(50,291,294),(54,291,294),(54,254,257),
       (51,291,294)]
    have h := passRows P G step rows 6 (4,[2,2,4,4,5]) le_rfl base rank_table
    have hL : 6 + rows.length = 67 := by decide +kernel
    have hS : rows.foldl (fun t z => raised z.1 t) (4,[2,2,4,4,5]) =
        (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66]) := by decide +kernel
    rw [hL, hS] at h
    exact ⟨fun i hi hi' => h.1 i hi (show i < 67 by omega), h.2⟩

  have through66 {a : ℕ → ℕ} (ha : a 1 = 1) (hr : Follows a) :
      (∀ i, 6 ≤ i → i ≤ 66 → early a i) ∧
      snapshot a 67 = (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66]) := by
    apply finite_certs (fun i q => snapshot a i = q) (early a) (base_six ha hr)
    intro e s p he hs hcert
    obtain ⟨t,b,u,v,ht,hu,hb,hlt,hbase,hsync,hfinal,hzero⟩ := hcert
    subst s
    exact ⟨hit_once ha hr (by omega) hlt hfinal hzero,
      sync_once ha hr (by omega) ht hu hb hlt hbase hsync⟩

  intro hchain hshort a ha hr e n he _ hn _ hmiss _
  have hh : early a e := by
    by_cases he5 : e ≤ 5
    · exact tiny ha hr e (by omega) he5
    obtain ⟨done, start⟩ := through66 ha hr
    by_cases he66 : e ≤ 66
    · exact done e (by omega) he66
    have h67 : 67 ≤ e := by omega
    obtain ⟨s, init, good⟩ := hchain e h67
    have shadow (i : ℕ) (h : 67 ≤ i) (hle : i ≤ e) : snapshot a i = s i := by
      induction i, h using Nat.le_induction with
      | base => exact start.trans init.symm
      | succ j hj ih =>
        obtain ⟨t,b,p,u,ht,hu,hb,hlt,hbase,hsync,hs⟩ := good j hj (by omega)
        rw [← ih (by omega)] at hsync hs
        exact (sync_once ha hr (by omega) ht hu hb hlt hbase hsync).trans hs.symm
    obtain ⟨b,v,hb,hrun,hz⟩ := hshort e s h67 init good
    rw [← shadow e h67 le_rfl] at hrun
    exact hit_once ha hr (by omega) hb hrun hz
  apply hh
  refine ⟨hmiss.1, fun i hi => hmiss.2 i ?_⟩
  simp only [Finset.mem_Icc] at hi ⊢
  omega

end OMA.R_oeis_a357993_R2_H2_R1
