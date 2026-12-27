import OMAReductions.R_oeis_a335214_R1_H2_R1

-- Reduction oeis-a335214.R1.H2.R1.H2.R1 of step oeis-a335214.R1.H2.R1.H2
-- Credit: @billylubanski
-- Written with Codex (GPT-6) for @billylubanski.
-- Source: https://oeis.org/A335214 (Eric Angelini and Jean-Marc Falcoz)

/-!
# From infinite extensions to multiples and descent

We use Sudharsan Rajendiran's statement, the reduction by @kaitsbox37-pixel
and the omitted-value step by @Viking78Bot. Some digit-string arguments
adapt @DTitovAI's proof of R1.H1. The finite certificate below was generated
by the local rule and is checked from the definitions, including every
rejected smaller candidate.

An extension problem becomes a finite test. After the terms through x,
delete the digits of the remainders already consumed. A new label y
must be positive and unused. Read the digits of max(x,y) % min(x,y)
and then one digit strictly below y. That suffices: choose the next
term large in the specified residue class, then continue indefinitely
by consuming one digit at a time.

The certificate settles the labels 1 through 171 by index 451. The
unread length grows at least quadratically in the number of decades
reached, so any fixed number of future remainders eventually fits
in the old digits.

H1 only asks to hit a multiple of each larger label. H2 supplies descent
when a prime multiple is hit, restricted by the prefix and divisibility
tests proved below. If m is absent, take the least k with m*k present.
Write k = c*p with p prime. Applying H2 at b = m*c gives a hit at
b*s with 0 < s < p, contradicting the choice of k.
-/

namespace OMA.R_oeis_a335214_R1_H2_R1_H2_R1

open OMA.S_oeis_a335214

namespace LexAppend
open OMA.S_oeis_a335214

-- The digit-string append and prefix arguments adapt @DTitovAI's proof of R1.H1.
private theorem str_succ (a : ℕ → ℕ) (n : ℕ) :
    digitStr a (n + 1) = digitStr a n ++ dig (a n) := by
  simp only [digitStr, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

private theorem str_prefix (a : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) :
    digitStr a n <+: digitStr a m := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ m _ ih =>
    rw [str_succ]
    exact List.prefix_append_of_prefix ih

private theorem str_eq {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    digitStr a n = digitStr b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [str_succ, str_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem rem_str_eq {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i ≤ n, a i = b i) :
    digitStr (rem a) n = digitStr (rem b) n := by
  apply str_eq
  intro i hi
  unfold rem
  rw [h i (by omega), h (i + 1) (by omega)]

private theorem single {d : ℕ} (hd : d < 10) : dig d = [d] := by
  by_cases hz : d = 0
  · simp [dig, hz]
  rw [dig, if_neg hz, Nat.digits_eq_cons_digits_div (by decide) hz,
    Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd]
  simp

private theorem one_step (a : ℕ → ℕ) (n : ℕ)
    (hpos : ∀ i ≤ n, 0 < a i)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j)
    (hpref : digitStr (rem a) n <+: digitStr a n) (hbig : 10 ≤ a n) :
    ∃ b : ℕ → ℕ, ((∀ i ≤ n + 1, 0 < b i) ∧
      (∀ i ≤ n + 1, ∀ j ≤ n + 1, b i = b j → i = j) ∧
      digitStr (rem b) (n + 1) <+: digitStr b (n + 1) ∧ 10 ≤ b (n + 1)) ∧
      ∀ i ≤ n, b i = a i := by
  obtain ⟨u, hu⟩ := hpref
  have hn : u ++ dig (a n) ≠ [] := by
    have hne : Nat.digits 10 (a n) ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    simp [dig, show a n ≠ 0 by omega, hne]
  obtain ⟨d, r, hd⟩ := List.exists_cons_of_ne_nil hn
  have parts : digitStr a (n + 1) = digitStr (rem a) n ++ d :: r := by
    rw [str_succ, ← hu, List.append_assoc, hd]
  have hdigit : d < 10 := by
    have hm : d ∈ digitStr a (n + 1) := by rw [parts]; simp
    unfold digitStr at hm
    obtain ⟨i, hi, hdi⟩ := List.mem_flatMap.mp hm
    have hi' := List.mem_range.mp hi
    rw [dig, if_neg (hpos i (by omega)).ne'] at hdi
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hdi)
  let M := (Finset.range (n + 1)).sup a
  let v := d + (M + 1) * a n
  have large (i : ℕ) (hi : i ≤ n) : a i < v := by
    have h0 : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    have hmul := Nat.le_mul_of_pos_right (M + 1) (hpos n le_rfl)
    unfold v
    omega
  let b := fun i => if i = n + 1 then v else a i
  have eq (i : ℕ) (hi : i ≤ n) : b i = a i := if_neg (by omega)
  have last : b (n + 1) = v := if_pos rfl
  have hl := large n le_rfl
  have hrem : rem b n = d := by
    rw [rem, eq n le_rfl, last, max_eq_right hl.le, min_eq_left hl.le]
    unfold v
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨b, ⟨?_, ?_, ?_, ?_⟩, eq⟩
  · intro i hi
    by_cases h : i = n + 1
    · rw [h, last]; omega
    rw [eq i (by omega)]
    exact hpos i (by omega)
  · intro i hi j hj hij
    by_cases h : i = n + 1
    · by_contra hne
      rw [h, last, eq j (by omega)] at hij
      exact (large j (by omega)).ne hij.symm
    by_cases h' : j = n + 1
    · rw [h', last, eq i (by omega)] at hij
      exact False.elim ((large i (by omega)).ne hij)
    rw [eq i (by omega), eq j (by omega)] at hij
    exact hinj i (by omega) j (by omega) hij
  · rw [str_succ (rem b) n, rem_str_eq eq, hrem, single hdigit,
      str_eq (a := b) (b := a) (n := n + 1) (fun i hi => eq i (by omega)), parts]
    exact ⟨r, by simp [List.append_assoc]⟩
  · rw [last]; omega

theorem extend (a : ℕ → ℕ) (n : ℕ) (hpos : ∀ i ≤ n, 0 < a i)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, a i = a j → i = j)
    (hpref : digitStr (rem a) n <+: digitStr a n) (hbig : 10 ≤ a n) :
    ∃ f : ℕ → ℕ, Valid f ∧ ∀ i ≤ n, f i = a i := by
  let P := fun m (g : ℕ → ℕ) => (∀ i ≤ m, 0 < g i) ∧
    (∀ i ≤ m, ∀ j ≤ m, g i = g j → i = j) ∧
    digitStr (rem g) m <+: digitStr g m ∧ 10 ≤ g m
  let S := fun t : ℕ => {g : ℕ → ℕ // P (n + t) g}
  have step (k : ℕ) (x : S k) :
      ∃ b, P (n + (k + 1)) b ∧ ∀ i ≤ n + k, b i = x.val i :=
    one_step x.val (n + k) x.property.1 x.property.2.1 x.property.2.2.1 x.property.2.2.2
  let u : ∀ t, S t := Nat.rec (motive := S)
    ⟨a, hpos, hinj, hpref, hbig⟩
    (fun k x => ⟨(step k x).choose, (step k x).choose_spec.1⟩)
  have agree (t : ℕ) : ∀ i ≤ n + t, (u (t + 1)).val i = (u t).val i :=
    (step t (u t)).choose_spec.2
  let f : ℕ → ℕ := fun i => (u (i - n)).val i
  have agrees (j i : ℕ) (hi : i ≤ n + j) : f i = (u j).val i := by
    have h : i - n ≤ j := by omega
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (ih (by omega)).trans (agree j i (by omega)).symm
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun i hi => agrees 0 i (by omega)⟩
  · intro i
    rw [agrees i i (by omega)]
    exact (u i).property.1 i (by omega)
  · intro i j hij
    rw [agrees (i + j) i (by omega), agrees (i + j) j (by omega)] at hij
    exact (u (i + j)).property.2.1 i (by omega) j (by omega) hij
  · intro N M
    let t := N + M
    have pref : digitStr (rem f) (n + t) <+: digitStr f (n + t) := by
      rw [rem_str_eq (agrees t),
        str_eq (a := f) (b := (u t).val) (n := n + t) (fun i hi => agrees t i (by omega))]
      exact (u t).property.2.2.1
    exact List.prefix_or_prefix_of_prefix
      (str_prefix f (m := n + t) (by unfold t; omega))
      ((str_prefix (rem f) (by unfold t; omega)).trans pref)

end LexAppend

namespace LexBridge

lemma dig_small {x : ℕ} (hx : x < 10) : dig x = [x] := by
  by_cases h : x = 0
  · simp [dig, h]
  · simp [dig, h, Nat.digits_of_lt 10 x h hx]

lemma dig_len (x : ℕ) : (dig x).length = Nat.log 10 x + 1 := by
  by_cases h : x = 0
  · simp [dig, h]
  · simp [dig, h, Nat.length_digits 10 x (by decide) h]

lemma str_succ (a : ℕ → ℕ) (n : ℕ) :
    digitStr a (n+1) = digitStr a n ++ dig (a n) := by
  simp [digitStr, List.range_succ]

lemma rem_lt (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i) (i : ℕ) :
    rem a i < a i ∧ rem a i < a (i+1) := by
  have h := Nat.mod_lt (max (a i) (a (i+1))) (lt_min (hpos i) (hpos (i+1)))
  exact lt_min_iff.mp h

lemma consumed_le (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i) (n : ℕ) :
    (digitStr (rem a) n).length ≤ (digitStr a n).length := by
  induction n with
  | zero => simp [digitStr]
  | succ n ih =>
    rw [str_succ, str_succ a, List.length_append, List.length_append, dig_len, dig_len]
    exact Nat.add_le_add ih (Nat.add_le_add_right
      (Nat.log_mono_right (rem_lt a hpos n).1.le) 1)

lemma rem_prefix (a : ℕ → ℕ) (hv : Valid a) (n : ℕ) :
    digitStr (rem a) n <+: digitStr a n := by
  rcases hv.2.2 n n with h | h
  · rw [h.eq_of_length (Nat.le_antisymm h.length_le (consumed_le a hv.1 n))]
  · exact h

lemma str_matches {a b : ℕ → ℕ} {n : ℕ} (hab : ∀ i < n, a i = b i) :
    digitStr a n = digitStr b n := by
  exact List.flatMap_congr (fun i hi => congrArg dig (hab i (List.mem_range.mp hi)))

lemma rem_matches {a b : ℕ → ℕ} {n : ℕ} (hab : ∀ i ≤ n, a i = b i) :
    digitStr (rem a) n = digitStr (rem b) n := by
  apply str_matches
  intro i hi
  simp only [rem, hab i hi.le, hab (i+1) hi]

lemma prefixes_valid (a : ℕ → ℕ) (hp : ∀ i, 0 < a i) (hi : Function.Injective a)
    (he : ∀ n : ℕ, ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i) :
    Valid a := by
  refine ⟨hp, hi, ?_⟩
  intro n m
  obtain ⟨f, hf, heq⟩ := he (n+m+1)
  rw [← str_matches (a := f) (b := a) (n := n) (fun i h => heq i (by omega)),
      ← rem_matches (a := f) (b := a) (n := m) (fun i h => heq i (by omega))]
  exact hf.2.2 n m

lemma admissible (a : ℕ → ℕ) (hv : Valid a) (i y : ℕ)
    (hbig : 10 ≤ y) (fresh : ∀ j ≤ i, a j ≠ y)
    (ok : digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) <+:
      digitStr a (i+1)) :
    ∃ f : ℕ → ℕ, Valid f ∧ (∀ j < i+1, f j = a j) ∧ f (i+1) = y := by
  let b (j : ℕ) := if j ≤ i then a j else y
  have agree : ∀ j ≤ i, b j = a j := fun j hj => if_pos hj
  have last : b (i+1) = y := if_neg (by omega)
  have hp : ∀ j ≤ i+1, 0 < b j := by
    intro j hj
    by_cases h : j ≤ i
    · rw [agree j h]; exact hv.1 j
    · rw [show b j = y from if_neg h]; omega
  have hi : ∀ j ≤ i+1, ∀ k ≤ i+1, b j = b k → j = k := by
    intro j hj k hk h
    by_cases jm : j ≤ i <;> by_cases km : k ≤ i
    · rw [agree j jm, agree k km] at h
      exact hv.2.1 h
    · rw [agree j jm, show b k = y from if_neg km] at h
      exact (fresh j jm h).elim
    · rw [agree k km, show b j = y from if_neg jm] at h
      exact (fresh k km h.symm).elim
    · omega
  have hs : digitStr (rem b) (i+1) <+: digitStr b (i+1) := by
    rw [str_succ, rem_matches agree,
      str_matches (a:=b) (b:=a) (n:=i+1) (fun j hj => agree j (by omega))]
    simpa only [rem, last, agree i le_rfl] using ok
  obtain ⟨f,hf,hbf⟩ := LexAppend.extend b (i+1) hp hi hs (by rw [last]; exact hbig)
  exact ⟨f,hf,fun j hj => (hbf j hj.le).trans (agree j (by omega)),
    (hbf _ le_rfl).trans last⟩

lemma spent (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) (i y : ℕ)
    (hbig : 10 ≤ y) (hlt : y < a (i+1))
    (hp : dig (max (a i) y % min (a i) y) <+: dig (rem a i)) :
    ∃ j ≤ i, a j = y := by
  by_contra! fresh
  have h : digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) <+:
      digitStr a (i+1) := by
    apply List.IsPrefix.trans _ (rem_prefix a hv (i+1))
    rw [str_succ]
    obtain ⟨z,hz⟩ := hp
    exact ⟨z, by rw [List.append_assoc,hz]⟩
  obtain ⟨f,hf,hfa,hfy⟩ := admissible a hv i y hbig fresh h
  apply hlt.not_ge
  rw [ha (i+1)]
  exact Nat.sInf_le ⟨f,hf,hfa,hfy⟩

lemma used (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) (i y : ℕ)
    (hbig : 10 ≤ y) (hxy : a i < y) (hlt : y < a (i+1))
    (hp : dig (y % a i) <+: dig (rem a i)) :
    ∃ j ≤ i, a j = y := by
  apply spent a ha hv i y hbig hlt
  rwa [max_eq_right hxy.le, min_eq_left hxy.le]

lemma delayed (a : ℕ → ℕ) (hv : Valid a) (m : ℕ) :
    ∃ K : ℕ, ∀ i ≥ K, m < a i := by
  exact Filter.eventually_atTop.1 (hv.2.1.nat_tendsto_atTop.eventually
    (Filter.eventually_gt_atTop m))

end LexBridge

namespace LexSmall
open OMA.S_oeis_a335214
open LexBridge

private lemma append_fresh (a : ℕ → ℕ) (i y : ℕ)
    (hp : ∀ j ≤ i, 0 < a j) (hi : ∀ j ≤ i, ∀ k ≤ i, a j = a k → j = k)
    (hy : 0 < y) (fresh : ∀ j ≤ i, a j ≠ y) :
    ∃ b : ℕ → ℕ, (∀ j ≤ i, b j = a j) ∧ b (i+1) = y ∧
      (∀ j ≤ i+1, 0 < b j) ∧ (∀ j ≤ i+1, ∀ k ≤ i+1, b j = b k → j = k) := by
  let b (j : ℕ) := if j ≤ i then a j else y
  have agree : ∀ j ≤ i, b j = a j := fun j hj => if_pos hj
  refine ⟨b, agree, if_neg (by omega), ?_, ?_⟩
  · intro j hj
    by_cases h : j ≤ i
    · rw [agree j h]; exact hp j h
    · rw [show b j = y from if_neg h]; exact hy
  · intro j hj k hk h
    by_cases jm : j ≤ i <;> by_cases km : k ≤ i
    · rw [agree j jm, agree k km] at h
      exact hi j jm k km h
    · rw [agree j jm, show b k = y from if_neg km] at h
      exact (fresh j jm h).elim
    · rw [agree k km, show b j = y from if_neg jm] at h
      exact (fresh k km h.symm).elim
    · omega

theorem admissible (a : ℕ → ℕ) (hv : Valid a) (i y : ℕ)
    (hpos : 0 < y) (fresh : ∀ j ≤ i, a j ≠ y)
    (ok : ∃ d : ℕ, d < 10 ∧ d < y ∧
      digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) ++ [d] <+:
        digitStr a (i+1) ++ dig y) :
    ∃ f : ℕ → ℕ, Valid f ∧ (∀ j < i+1, f j = a j) ∧ f (i+1) = y := by
  obtain ⟨d, hd, hdy, hpre⟩ := ok
  obtain ⟨b, ba, byy, bp, bi⟩ := append_fresh a i y
    (fun j _ => hv.1 j) (fun _ _ _ _ h => hv.2.1 h) hpos fresh
  let M := (Finset.range (i+2)).sup b
  let z := d + (M + 11) * y
  have hM : M + 11 ≤ z := by
    have hmul := Nat.le_mul_of_pos_right (M + 11) hpos
    unfold z
    omega
  have big (j : ℕ) (hj : j ≤ i+1) : b j < z := by
    have h : b j ≤ M := Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega))
    omega
  obtain ⟨c, cb, cz, cp, ci⟩ := append_fresh b (i+1) z bp bi (by omega)
    (fun j hj => (big j hj).ne)
  have hzy : y < z := by rw [← byy]; exact big _ le_rfl
  have hdrem : rem c (i+1) = d := by
    rw [rem, cb _ le_rfl, byy, cz, max_eq_right hzy.le, min_eq_left hzy.le]
    unfold z
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdy]
  have hs : digitStr (rem c) (i+2) <+: digitStr c (i+2) := by
    rw [str_succ, rem_matches cb, hdrem, dig_small hd, str_succ (rem b) i,
      rem_matches ba, str_matches (a := c) (b := b) (n := i+2) (fun j hj => cb j (by omega)),
      str_succ b (i+1), str_matches (a := b) (b := a) (n := i+1) (fun j hj => ba j (by omega)),
      byy, rem, ba i le_rfl, byy]
    exact hpre
  obtain ⟨f, hf, fc⟩ := LexAppend.extend c (i+2) cp ci hs (by rw [cz]; omega)
  refine ⟨f, hf, ?_, ?_⟩
  · intro j hj
    rw [fc j (by omega), cb j (by omega), ba j (by omega)]
  · rw [fc _ (by omega), cb _ le_rfl, byy]

theorem first (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) : a 0 = 10 := by
  apply Nat.le_antisymm
  · have hpre : digitStr (rem (fun j => 10 + j)) 1 <+: digitStr (fun j => 10 + j) 1 :=
      ⟨[0], by decide⟩
    obtain ⟨f, hf, he⟩ := LexAppend.extend (fun j => 10 + j) 1 (by intros; omega)
      (by intros; omega) hpre (by decide)
    rw [ha 0]
    exact Nat.sInf_le ⟨f, hf, fun _ h => (Nat.not_lt_zero _ h).elim, he 0 (by decide)⟩
  · by_contra! h
    have hr := (rem_lt a hv.1 0).1
    have hpre := rem_prefix a hv (0+1)
    rw [str_succ, str_succ a, dig_small h, dig_small (hr.trans h)] at hpre
    have he : [rem a 0] = [a 0] := hpre.eq_of_length rfl
    exact hr.ne (List.cons.inj he).1

end LexSmall

namespace LexCursor
open LexBridge

lemma digit_bounds {x d : ℕ} (hd : d ∈ dig x) : d < 10 ∧ d ≤ x := by
  by_cases h : x < 10
  · rw [dig_small h, List.mem_singleton] at hd
    omega
  · have hh : x ≠ 0 := by omega
    have hmem : d ∈ Nat.digits 10 x := by simpa [dig, hh] using hd
    have lt := Nat.digits_lt_base (by decide : 1 < 10) hmem
    omega

lemma slack (a : ℕ → ℕ) (hv : Valid a) (h0 : a 0 = 10) (i : ℕ) :
    (digitStr (rem a) (i+1)).length + 1 ≤ (digitStr a (i+1)).length := by
  induction i with
  | zero =>
    have h : rem a 0 < 10 := (rem_lt a hv.1 0).1.trans_le h0.le
    rw [str_succ, str_succ a, dig_small h, h0]
    simp only [digitStr, List.range_zero, List.flatMap_nil, List.nil_append, dig_len]
    change 1 + 1 ≤ Nat.log 10 10 + 1
    decide
  | succ i ih =>
    have h := Nat.log_mono_right (b:=10) (rem_lt a hv.1 (i+1)).1.le
    rw [str_succ (rem a) (i+1), str_succ a (i+1),
      List.length_append, List.length_append, dig_len, dig_len]
    omega

lemma next_actual (a : ℕ → ℕ) (hv : Valid a) (h0 : a 0 = 10) (i : ℕ) :
    ∃ d : ℕ, d < a (i+1) ∧
      digitStr (rem a) i ++ dig (rem a i) ++ [d] <+: digitStr a (i+1) := by
  have hs := slack a hv h0 i
  have hp := rem_prefix a hv (i+2)
  have hy : ∃ d t, dig (rem a (i+1)) = d :: t := by
    have l := dig_len (rem a (i+1))
    cases h : dig (rem a (i+1)) with
    | nil => rw [h, List.length_nil] at l; omega
    | cons d t => exact ⟨d,t,rfl⟩
  obtain ⟨d,t,h⟩ := hy
  have hd : d ∈ dig (rem a (i+1)) := by rw [h]; simp
  refine ⟨d, (digit_bounds hd).2.trans_lt (rem_lt a hv.1 (i+1)).1, ?_⟩
  rw [← str_succ]
  rw [str_succ (rem a) (i+1), h] at hp
  have p : digitStr (rem a) (i+1) ++ [d] <+: digitStr a (i+2) := by
    apply List.IsPrefix.trans _ hp
    exact ⟨t, by simp⟩
  have q : digitStr a (i+1) <+: digitStr a (i+2) := by
    rw [str_succ a (i+1)]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix p q with ok|ok
  · exact ok
  · have le : (digitStr (rem a) (i+1) ++ [d]).length ≤
        (digitStr a (i+1)).length := by simpa using hs
    rw [ok.eq_of_length (Nat.le_antisymm ok.length_le le)]

lemma minimum (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (h0 : a 0 = 10) (i y : ℕ) (hy : y ≤ a (i+1)) :
    a (i+1) = y ↔ 0 < y ∧ (∀ j ≤ i, a j ≠ y) ∧
      ∃ d : ℕ, d < y ∧ digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) ++
        [d] <+: digitStr a (i+1) := by
  constructor
  · rintro rfl
    refine ⟨hv.1 _, ?_, next_actual a hv h0 i⟩
    intro j hj hj'
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le hj)) (hv.2.1 hj')
  · rintro ⟨hp,hfresh,d,hd,h⟩
    have avail : ∃ f : ℕ → ℕ, Valid f ∧ (∀ j < i+1, f j = a j) ∧ f (i+1) = y := by
      by_cases hbig : 10 ≤ y
      · exact admissible a hv i y hbig hfresh ((List.prefix_append _ [d]).trans h)
      · exact LexSmall.admissible a hv i y hp hfresh
          ⟨d, by omega, hd, h.trans (List.prefix_append _ _)⟩
    apply Nat.le_antisymm _ hy
    rw [ha (i+1)]
    exact Nat.sInf_le avail

end LexCursor

namespace LexGrowth
open OMA.S_oeis_a335214

/-- Dropping low decimal positions takes a prefix provided a digit remains. -/
private lemma prefix_div {r j : ℕ} (hj : 10^j ≤ r) :
    dig (r / 10^j) <+: dig r := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have h : 10^j ≤ r / 10 := (Nat.le_div_iff_mul_le (by decide)).mpr
      (by rw [← pow_succ]; exact hj)
    have h₁ : 0 < r / 10 := lt_of_lt_of_le (Nat.pow_pos (by decide)) h
    refine (ih h).trans ?_
    have h₂ : 0 < r := by omega
    rw [dig, dig, if_neg h₁.ne', if_neg h₂.ne',
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h₂.ne', List.reverse_cons]
    exact List.prefix_append _ _

private lemma multiples (x k : ℕ) : x * (k - Nat.log 10 x) ≤ 10^k := by
  by_cases h : k ≤ Nat.log 10 x
  · simp [Nat.sub_eq_zero_of_le h]
  let j := k - Nat.log 10 x - 1
  have hj : k - Nat.log 10 x = j+1 := by unfold j; omega
  have hj' : Nat.log 10 x + 1 + j = k := by omega
  have hj'' : j+1 ≤ 10^j := Nat.lt_pow_self (by decide)
  rw [hj]
  exact (Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 10) x).le hj'').trans
    (by rw [← pow_add, hj'])

/-- At the first crossing of twice a power of ten, the following smaller
    successors all preserve a nonempty prefix of the chosen remainder.
    First truncate that remainder, then subtract full multiples of x. -/
private lemma candidates {x y k r : ℕ} (hx : 0 < x) (hxy : x < y)
    (hy : 2 * 10^k ≤ y) (hr : r = y % x) :
    ∃ f : ℕ → ℕ,
      (∀ j < Nat.log 10 r + (k - Nat.log 10 x),
        10^k ≤ f j ∧ x < f j ∧ f j < y ∧ dig (f j % x) <+: dig r) ∧
      ∀ j l : ℕ, j < l → l < Nat.log 10 r + (k - Nat.log 10 x) → f l < f j := by
  have hrx : r < x := by rw [hr]; exact Nat.mod_lt y hx
  have hdiv : x ≤ y-r := Nat.le_of_dvd (by omega) (by rw [hr]; exact Nat.dvd_sub_mod y)
  have hig : 10^k ≤ y-r := by omega
  have top (j : ℕ) (hj : j < Nat.log 10 r) : 10^(j+1) ≤ r := by
    have h : r ≠ 0 := by intro he; simp [he] at hj
    exact Nat.pow_le_of_le_log h hj
  have bulk (j : ℕ) (hj : Nat.log 10 r ≤ j)
      (ht : j < Nat.log 10 r + (k - Nat.log 10 x)) :
      x ≤ x*(j - Nat.log 10 r + 1) ∧ x*(j - Nat.log 10 r + 1) ≤ 10^k ∧ x < 10^k := by
    exact ⟨Nat.le_mul_of_pos_right x (by omega),
      (Nat.mul_le_mul_left x (show j - Nat.log 10 r + 1 ≤ k - Nat.log 10 x by omega)).trans
        (multiples x k), Nat.lt_pow_of_log_lt (by decide) (by omega)⟩
  refine ⟨fun j => if j < Nat.log 10 r then y-r + r/10^(j+1)
      else y-x*(j - Nat.log 10 r + 1), ?_, ?_⟩
  · intro j hj
    dsimp
    split
    · rename_i ht
      have pow := top j ht
      have pos := Nat.div_pos pow (by exact Nat.pow_pos (by decide))
      have sml := Nat.div_lt_self (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (10:ℕ))) pow)
        (show 1 < 10^(j+1) by exact Nat.one_lt_pow (by omega) (by decide))
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hm : (y-r) % x = 0 := Nat.mod_eq_zero_of_dvd (by rw [hr]; exact Nat.dvd_sub_mod y)
      rw [Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (sml.trans hrx)]
      exact prefix_div pow
    · rename_i ht
      obtain ⟨_,_,_⟩ := bulk j (by omega) hj
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [Nat.sub_mul_mod (by omega), ← hr]
  · intro j l hj hl
    dsimp
    by_cases h : l < Nat.log 10 r
    · rw [if_pos h, if_pos (hj.trans h)]
      apply Nat.add_lt_add_left
      by_contra! hf
      have hlog := Nat.log_mono_right (b:=10) hf
      rw [Nat.log_div_base_pow, Nat.log_div_base_pow] at hlog
      omega
    rw [if_neg h]
    obtain ⟨hlo,hhi,_⟩ := bulk l (by omega) hl
    split
    · have hsub : y-x*(l - Nat.log 10 r + 1) < y-r := by omega
      exact lt_of_lt_of_le hsub (Nat.le_add_right _ _)
    · have hh := Nat.mul_lt_mul_of_pos_left
        (show j - Nat.log 10 r + 1 < l - Nat.log 10 r + 1 by omega) hx
      omega

private lemma balance (a : ℕ → ℕ) (hv : Valid a) (j : ℕ) :
    (digitStr a (j+1)).length - (digitStr (rem a) (j+1)).length +
      Nat.log 10 (rem a j) =
    (digitStr a j).length - (digitStr (rem a) j).length + Nat.log 10 (a j) := by
  have h := (LexBridge.rem_prefix a hv j).length_le
  have hl := Nat.log_mono_right (b := 10) (LexBridge.rem_lt a hv.1 j).1.le
  rw [LexBridge.str_succ, LexBridge.str_succ (rem a), List.length_append,
    List.length_append, LexBridge.dig_len, LexBridge.dig_len]
  omega

private lemma increasing (a : ℕ → ℕ) (hv : Valid a) :
    Monotone (fun i => (digitStr a i).length - (digitStr (rem a) i).length) := by
  apply monotone_nat_of_le_succ
  intro j
  have h := balance a hv j
  have hl := Nat.log_mono_right (b := 10) (LexBridge.rem_lt a hv.1 j).1.le
  omega

/-- Two terms below twice U have remainder below U. -/
private lemma low_pair {x y U : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hX : x < 2*U) (hY : y < 2*U) : max x y % min x y < U := by
  have he : max x y % min x y < min x y := Nat.mod_lt _ (lt_min hx hy)
  have lo : min x y ≤ max x y := by omega
  have he' := Nat.mod_eq_sub_mod lo
  have ht := Nat.mod_le (max x y - min x y) (min x y)
  omega

/-- Distinct earlier labels with strict growth use distinct deficit levels. -/
private lemma count_levels {D : ℕ → ℕ} (hD : Monotone D)
    {L i p : ℕ} (hp : p ≤ D i)
    (t : Fin L → ℕ) (hi : Function.Injective t)
    (hs : ∀ z, t z < i ∧ p ≤ D (t z) ∧ D (t z) < D (t z + 1)) :
    p + L ≤ D i := by
  have upper (z : Fin L) : D (t z) < D i := (hs z).2.2.trans_le (hD (hs z).1)
  let f : Fin L → Fin (D i-p) := fun z =>
    ⟨D (t z)-p, by have hup := upper z; have := (hs z).2.1; omega⟩
  have inj : Function.Injective f := by
    intro u v h
    have eq : D (t u)-p = D (t v)-p := congrArg Fin.val h
    have hu := (hs u).2.1
    have hv := (hs v).2.1
    apply hi
    rcases lt_trichotomy (t u) (t v) with h'|h'|h'
    · have hi' := (hs u).2.2.trans_le (hD h')
      omega
    · exact h'
    · have hi' := (hs v).2.2.trans_le (hD h')
      omega
  have hm := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_fin] at hm
  omega

/-- Crossing from 10^k to twice that threshold earns at least k digits.
    This is local to the first crossing. Any earlier position at or above
    the lower threshold may be used for the inductive lower bound p. -/
private lemma crossing (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    {k i p : ℕ} (hk : 0 < k) (hsmall : ∀ j ≤ i, a j < 2*10^k)
    (hy : 2*10^k ≤ a (i+1))
    (hp : ∀ j ≤ i, 10^k ≤ a j →
      p ≤ (digitStr a j).length - (digitStr (rem a) j).length) :
    p+k ≤ (digitStr a (i+1)).length - (digitStr (rem a) (i+1)).length := by
  let D := fun j => (digitStr a j).length - (digitStr (rem a) j).length
  have hD : Monotone D := increasing a hv
  have hxy := lt_of_lt_of_le (hsmall i le_rfl) hy
  have hr : rem a i = a (i+1) % a i := by
    rw [rem, max_eq_right hxy.le, min_eq_left hxy.le]
  obtain ⟨f,hf,hdec⟩ := candidates (hv.1 i) hxy hy hr
  let L := Nat.log 10 (rem a i) + (k - Nat.log 10 (a i))
  have ten : 10 ≤ 10^k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hk)
  have old (z : Fin L) : ∃ j, j < i ∧ a j = f z ∧ 10^k ≤ a j := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf z.val z.isLt
    obtain ⟨j,hj,hv'⟩ := LexBridge.used a ha hv i (f z.val) (ten.trans h₁) h₂ h₃ h₄
    refine ⟨j,lt_of_le_of_ne hj ?_,hv',hv'.symm ▸ h₁⟩
    intro he
    subst j
    exact h₂.ne hv'
  let t (z : Fin L) := (old z).choose
  have ts (z : Fin L) : t z < i ∧ a (t z) = f z ∧ 10^k ≤ a (t z) := (old z).choose_spec
  have ti : Function.Injective t := by
    intro u v he
    have eq : f u = f v := (ts u).2.1.symm.trans ((congrArg a he).trans (ts v).2.1)
    apply Fin.ext
    rcases lt_trichotomy u.val v.val with huv|huv|hvu
    · exact False.elim ((hdec _ _ huv v.isLt).ne eq.symm)
    · exact huv
    · exact False.elim ((hdec _ _ hvu u.isLt).ne eq)
  have hs (z : Fin L) : t z < i ∧ p ≤ D (t z) ∧ D (t z) < D (t z+1) := by
    obtain ⟨hj,_,hz⟩ := ts z
    refine ⟨hj,hp _ hj.le hz,?_⟩
    have low : rem a (t z) < 10^k :=
      low_pair (hv.1 _) (hv.1 _) (hsmall _ hj.le) (hsmall _ hj)
    have h₁ := Nat.log_lt_of_lt_pow' (Nat.ne_of_gt hk) low
    have h₂ := Nat.le_log_of_pow_le (by decide : 1 < 10) hz
    have eq : D (t z+1) + Nat.log 10 (rem a (t z)) =
        D (t z) + Nat.log 10 (a (t z)) := balance a hv _
    omega
  have hpi : p ≤ D i := by
    by_cases hx : 10^k ≤ a i
    · exact hp i le_rfl hx
    have lo := Nat.log_lt_of_lt_pow' hk.ne' (lt_of_not_ge hx)
    let z : Fin L := ⟨0,by unfold L; omega⟩
    exact (hs z).2.1.trans (hD (ts z).1.le)
  have bound : p + (Nat.log 10 (rem a i) + (k - Nat.log 10 (a i))) ≤ D i :=
    count_levels hD hpi t ti hs
  have eq : D (i+1) + Nat.log 10 (rem a i) = D i + Nat.log 10 (a i) := balance a hv i
  change p + k ≤ D (i+1)
  omega

/-- A bound at the first visit to each successive doubled power of ten.
    This also controls the length of the largest label reached so far. -/
theorem record_bound (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (b k n : ℕ) (hb : Nat.log 10 (a 0) ≤ b)
    (hit : 2 * 10^(b+k) ≤ a n) :
    k*(2*b+k+1)/2 ≤ (digitStr a n).length - (digitStr (rem a) n).length := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have ex : ∃ j, 2 * 10^(b+k+1) ≤ a j := ⟨n,hit⟩
    have hp := Nat.find_spec ex
    have hn := Nat.find_min' ex (show 2 * 10^(b+k+1) ≤ a n from hit)
    have hzero : Nat.find ex ≠ 0 := by
      intro h
      rw [h] at hp
      have lt := Nat.lt_pow_of_log_lt (by decide : 1 < 10)
        (show Nat.log 10 (a 0) < b+k+1 by omega)
      omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    rw [hi] at hp hn
    have first (j : ℕ) (hj : j ≤ i) : a j < 2*10^(b+k+1) :=
      lt_of_not_ge (Nat.find_min ex (by omega))
    have previous (j : ℕ) (_ : j ≤ i) (hj : 10^(b+k+1) ≤ a j) :
        k*(2*b+k+1)/2 ≤ (digitStr a j).length - (digitStr (rem a) j).length := by
      apply ih
      rw [pow_succ] at hj
      omega
    have hc := (crossing a ha hv (by omega : 0 < b+k+1) first hp previous).trans
      (increasing a hv hn)
    have ar : (k+1) * (2*b+(k+1)+1) = k*(2*b+k+1)+2*(b+k+1) := by ring
    dsimp only at hc
    rw [ar]
    omega

/-- Injectivity forces a visit to a value at least M by time M. -/
private lemma reach (a : ℕ → ℕ) (hv : Valid a) (M : ℕ) :
    ∃ j ≤ M, M ≤ a j := by
  by_contra! h
  let f : Fin (M+1) → Fin M := fun i => ⟨a i, h i (by omega)⟩
  have inj : Function.Injective f := by
    intro x y hxy
    exact Fin.ext (hv.2.1 (show a x = a y from congrArg Fin.val hxy))
  have bad := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fin] at bad
  omega

/-- The backlog grows at least quadratically in the number of decades. -/
theorem quadratic (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (k n : ℕ) (hn : 2 * 10^(Nat.log 10 (a 0)+k) ≤ n) :
    (digitStr (rem a) n).length + k*(2*Nat.log 10 (a 0)+k+1)/2 ≤
      (digitStr a n).length := by
  obtain ⟨j,hj,hj'⟩ := reach a hv n
  have h := (record_bound a ha hv _ k j le_rfl (hn.trans hj')).trans (increasing a hv hj)
  dsimp only at h
  have hl := (LexBridge.rem_prefix a hv n).length_le
  omega

theorem deficit (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (digitStr (rem a) n).length + B ≤ (digitStr a n).length := by
  refine ⟨2 * 10^(Nat.log 10 (a 0)+2*B), ?_⟩
  intro n hn
  have h := quadratic a ha hv (2*B) n hn
  have hw := Nat.le_mul_of_pos_right (2*B)
    (show 0 < 2*Nat.log 10 (a 0)+2*B+1 by omega)
  omega


end LexGrowth

namespace LexGrowth
open OMA.S_oeis_a335214

/-- A fixed number of whole source terms is eventually still untouched.
    For large labels the record bound pays for their digit length, while
    a fixed deficit threshold handles the remaining labels uniformly. -/
theorem whole (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) (B : ℕ) :
    ∃ K, ∀ n ≥ K, digitStr (rem a) (n+B) <+: digitStr a n := by
  by_cases hB : B = 0
  · subst B
    exact ⟨0,fun n _ => LexBridge.rem_prefix a hv n⟩
  let b := Nat.log 10 (a 0) + 1
  have hb : 0 < b := Nat.succ_pos _
  obtain ⟨K,hK⟩ := deficit a ha hv (B*(b+2*B+2))
  refine ⟨K,?_⟩
  intro n hn
  let d := (digitStr a (n+B)).length - (digitStr (rem a) (n+B)).length
  have fixed : B*(b+2*B+2) ≤ d := by
    have h := hK (n+B) (by omega)
    unfold d
    omega
  have size (j : ℕ) (hj : j ≤ n+B) : (dig (a j)).length ≤ d/B := by
    rw [LexBridge.dig_len, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hB), Nat.mul_comm]
    by_cases hl : Nat.log 10 (a j) + 1 ≤ b+2*B+2
    · exact (Nat.mul_le_mul_left B hl).trans fixed
    let k := Nat.log 10 (a j) - (b+1)
    have hk : b+k+1 = Nat.log 10 (a j) := by unfold k; omega
    have hit : 2 * 10^(b+k) ≤ a j := by
      have h := Nat.pow_log_le_self 10 (hv.1 j).ne'
      rw [← hk,pow_succ] at h
      omega
    have bound : k * (2*b+k+1)/2 ≤ d :=
      (record_bound a ha hv b k j (Nat.le_succ _) hit).trans (increasing a hv hj)
    have twice : 2*B*(Nat.log 10 (a j)+1) ≤ k*(2*b+k+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_assoc] at twice
    omega
  have add (l : ℕ) (hl : l ≤ B) :
      (digitStr a (n+l)).length ≤ (digitStr a n).length + l*(d/B) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hl' := ih (by omega)
      have hs := size (n+l) (by omega)
      rw [← Nat.add_assoc, LexBridge.str_succ, List.length_append, Nat.succ_mul]
      omega
  have hcmp : (digitStr (rem a) (n+B)).length ≤ (digitStr a n).length := by
    have h := (LexBridge.rem_prefix a hv (n+B)).length_le
    have hsum := add B le_rfl
    have hmul := Nat.mul_div_le d B
    have eq : d + (digitStr (rem a) (n+B)).length = (digitStr a (n+B)).length :=
      Nat.sub_add_cancel h
    omega
  rcases hv.2.2 n (n+B) with h|h
  · rw [h.eq_of_length (Nat.le_antisymm h.length_le hcmp)]
  · exact h

end LexGrowth

namespace LexFinite
open OMA.S_oeis_a335214
-- The digitStr successor identity also appears in @DTitovAI's proof of R1.H1.
private theorem lex_digits_step (f : ℕ → ℕ) (n : ℕ) :
    digitStr f (n+1) = digitStr f n ++ dig (f n) := by
  simp only [digitStr, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

-- A valid choice is visible in every extension of the current unread digits.
private theorem lex_visible {u q : List ℕ} (tail : List ℕ) {d y : ℕ}
    (hd : d < y) (hp : u ++ [d] <+: q) :
    (u.isPrefixOf (q ++ tail) && decide (((q ++ tail).drop u.length).headD 10 < y)) = true := by
  obtain ⟨rest, h⟩ := hp
  rw [← h, List.append_assoc, List.append_assoc, Bool.and_eq_true, List.isPrefixOf_iff_prefix,
    List.drop_left]
  exact ⟨List.prefix_append _ _, by simpa using hd⟩

-- Conversely the length check ensures that the choice and its next digit
-- are both justified by the known prefix, without using any future digits.
private theorem lex_inside {u q tail : List ℕ} {y : ℕ} (hlen : u.length < q.length)
    (h : (u.isPrefixOf (q ++ tail) && decide (((q ++ tail).drop u.length).headD 10 < y))
      = true) : ∃ d : ℕ, d < y ∧ u ++ [d] <+: q := by
  rw [Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take,
    List.take_append_of_le_length hlen.le, List.drop_append_of_le_length hlen.le] at h
  have hq := List.take_append_drop u.length q
  rw [← h.1] at hq
  cases hd : q.drop u.length with
  | nil =>
    have hlen' := List.length_drop (i := u.length) (l := q)
    rw [hd, List.length_nil] at hlen'
    omega
  | cons d rest =>
    exact ⟨d, by simpa [hd] using h.2, rest, by simpa [hd] using hq⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem small_values_171 {a : ℕ → ℕ} (h0 : a 0 = 10)
    (hstep : ∀ i y : ℕ, y ≤ a (i+1) → (a (i+1) = y ↔ 0 < y ∧
      (∀ j ≤ i, a j ≠ y) ∧ ∃ d : ℕ, d < y ∧
      (digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) ++ [d]) <+: digitStr a (i+1))) :
    ∀ m : ℕ, 0 < m → m ≤ 171 → ∃ j ≤ 451, a j = m := by
  let check := fun (x y : ℕ) (t : List ℕ) =>
    let r := dig (max x y % min x y)
    r.isPrefixOf t && decide ((t.drop r.length).headD 10 < y)
  let run := fun (ys : List ℕ) =>
    ys.foldr (fun y (rec : ℕ → ℕ → List ℕ → ℕ → Bool) x seen tape slack =>
      let w := (dig (max x y % min x y)).length
      !seen.testBit y && check x y tape && decide (w < slack) &&
        (List.range y).all (fun b => seen.testBit b || !check x b tape) &&
        rec y (seen ||| 2 ^ y) (tape.drop w) (slack - w + (dig y).length))
      (fun _ seen _ _ => (List.range 172).all seen.testBit)
  have solve (ys : List ℕ) (i seen : ℕ) (q : List ℕ)
      (hlen : i + ys.length = 451)
      (hseen : ∀ b, seen.testBit b = true ↔ b = 0 ∨ ∃ j ≤ i, a j = b)
      (hp : digitStr a (i+1) = digitStr (rem a) i ++ q)
      (hr : run ys (a i) seen (q ++ ys.flatMap dig) q.length = true) :
      ∀ m : ℕ, 0 < m → m ≤ 171 → ∃ j ≤ 451, a j = m := by
    induction ys generalizing i seen q with
    | nil =>
      intro m hm hm'
      change (List.range 172).all seen.testBit = true at hr
      have h := (hseen m).mp (List.all_eq_true.mp hr m (List.mem_range.mpr (by omega)))
      simp only [List.length_nil, Nat.add_zero] at hlen
      rw [← hlen]
      exact h.resolve_left (by omega)
    | cons y ys ih =>
      let r := dig (max (a i) y % min (a i) y)
      let tail := (y :: ys).flatMap dig
      have hnext := (Bool.and_eq_true_iff.mp hr).2
      have hall := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).2
      have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).1
      have hw : r.length < q.length := of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
      have ht : check (a i) y (q ++ tail) = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
      have hny : ¬seen.testBit y = true := by
        have ha : (!seen.testBit y) = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
        simpa using ha
      rw [hseen] at hny
      obtain ⟨d, hd, hq⟩ := lex_inside (tail := tail) (y := y) hw ht
      have he : a (i+1) = y := by
        rcases le_or_gt y (a (i+1)) with hle | hlt
        · apply (hstep i y hle).mpr
          refine ⟨Nat.pos_of_ne_zero (fun h => hny (.inl h)), ?_, d, hd, ?_⟩
          · exact fun j hj hj' => hny (.inr ⟨j, hj, hj'⟩)
          · rw [hp, List.append_assoc, List.prefix_append_right_inj]
            exact hq
        · obtain ⟨hb, fresh, d', hd', hq'⟩ := (hstep i _ le_rfl).mp rfl
          rw [hp, List.append_assoc, List.prefix_append_right_inj] at hq'
          have hv : check (a i) (a (i+1)) (q ++ tail) = true := lex_visible tail hd' hq'
          have hf : seen.testBit (a (i+1)) = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            rcases (hseen _).mp h with h | ⟨j, hj, hj'⟩
            · omega
            · exact fresh j hj hj'
          have ht' : (seen.testBit (a (i+1)) || !check (a i) (a (i+1)) (q ++ tail)) = true :=
            List.all_eq_true.mp hall _ (List.mem_range.mpr hlt)
          simp [hf, hv] at ht'
      have hs : r ++ q.drop r.length = q := by
        obtain ⟨rest, hrest⟩ := hq
        rw [List.append_assoc] at hrest
        rw [← hrest, List.drop_left]
      apply ih (i+1) (seen ||| 2 ^ y) (q.drop r.length ++ dig y)
      · simp only [List.length_cons] at hlen
        omega
      · intro b
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, hseen]
        constructor
        · rintro ((h | ⟨j, hj, heq⟩) | h)
          · exact .inl h
          · exact .inr ⟨j, by omega, heq⟩
          · exact .inr ⟨i+1, le_rfl, he.trans h⟩
        · rintro (h | ⟨j, hj, heq⟩)
          · exact .inl (.inl h)
          rcases Nat.eq_or_lt_of_le hj with rfl | hj'
          · exact .inr (he.symm.trans heq)
          · exact .inl (.inr ⟨j, by omega, heq⟩)
      · rw [lex_digits_step a, lex_digits_step (rem a), hp, he]
        have hr' : dig (rem a i) = r := by simp only [rem, he, r]
        rw [hr']
        simp only [List.append_assoc]
        rw [← List.append_assoc r, hs]
      · change run ys y (seen ||| 2 ^ y) ((q ++ tail).drop r.length)
          (q.length - r.length + (dig y).length) = true at hnext
        rw [List.drop_append_of_le_length hw.le] at hnext
        rw [he, List.append_assoc, List.length_append, List.length_drop]
        exact hnext
  have start (ys : List ℕ) (hlen : ys.length = 451)
      (cert : run ys 10 1025 (dig 10 ++ ys.flatMap dig) 2 = true) :
      ∀ m : ℕ, 0 < m → m ≤ 171 → ∃ j ≤ 451, a j = m := by
    apply solve ys 0 1025 (dig 10)
    · omega
    · intro b
      change ((2 ^ 0 ||| 2 ^ 10) : ℕ).testBit b = true ↔ _
      rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
      simp [h0]
      omega
    · simp [digitStr, h0]
    · rw [h0, show (dig 10).length = 2 by decide +kernel]
      exact cert
  let ys : List ℕ := [3,6,9,15,24,23,18,8,12,5,13,14,22,30,29,27,11,34,31,17,19,21,45,90,44,35,33,26,25,4,7,32,63,46,47,38,36,37,41,87,39,78,74,70,67,62,59,28,54,52,57,53,60,92,43,20,16,86,82,75,72,64,61,55,58,51,106,88,81,42,49,155,148,48,103,206,40,127,65,124,96,91,95,100,98,93,168,66,132,123,99,102,50,2,69,137,131,139,56,117,110,84,80,141,68,73,151,143,138,149,298,115,107,188,146,71,222,207,101,203,199,191,187,179,89,178,175,173,346,85,125,113,120,114,109,97,198,189,183,174,193,94,104,208,217,128,159,153,145,79,171,150,152,307,316,225,450,112,162,136,227,190,177,83,122,249,243,116,239,76,228,144,224,105,121,129,202,201,196,185,142,280,133,275,246,119,108,221,211,140,288,296,282,215,214,192,170,340,111,212,210,420,389,290,271,130,268,197,118,126,135,134,409,164,157,319,302,269,223,231,180,182,233,220,219,440,880,293,279,278,556,457,386,377,369,184,176,167,166,158,161,160,234,235,226,229,238,242,232,236,216,514,343,315,300,209,156,301,147,303,286,285,270,540,77,283,253,260,257,241,263,258,213,426,314,313,251,250,247,309,311,240,330,329,252,169,181,364,362,358,266,262,259,248,186,375,366,359,297,295,287,273,277,255,551,1102,590,478,469,267,265,530,411,350,342,291,333,305,610,477,475,200,402,356,237,345,323,322,320,321,310,306,612,292,284,570,474,446,424,272,413,404,383,376,752,412,401,400,379,357,347,351,331,328,336,244,154,335,324,294,562,365,354,435,433,372,337,338,304,264,355,349,308,621,274,467,934,456,387,385,408,406,403,392,312,494,261,481,230,554,550,1100,506,1012,505,496,464,471,462,460,382,327,391,334,671,195,393,470,434,425,407,448,441,380,374,367,368,742,681,623,607,491,982,245,493,163,165,498,503,501,499,437,204,410,792,394,396,373,371,348,702,486,537,533,536,532,529,526,511,254,1]
  have cert : run ys 10 1025 (dig 10 ++ ys.flatMap dig) 2 = true := by
    decide +kernel
  exact start ys (by decide +kernel) cert

theorem small_values {a : ℕ → ℕ} (h0 : a 0 = 10)
    (hstep : ∀ i y : ℕ, y ≤ a (i+1) → (a (i+1) = y ↔ 0 < y ∧
      (∀ j ≤ i, a j ≠ y) ∧ ∃ d : ℕ, d < y ∧
      (digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) ++ [d]) <+: digitStr a (i+1))) :
    ∀ m : ℕ, 0 < m → m ≤ 9 → ∃ j ≤ 451, a j = m := by
  exact fun m hm h9 => small_values_171 h0 hstep m hm (by omega)

end LexFinite

namespace LexCover
open OMA.S_oeis_a335214

theorem through171 (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a) :
    ∀ m : ℕ, 0 < m → m ≤ 171 → ∃ j ≤ 451, a j = m := by
  have h0 := LexSmall.first a ha hv
  exact LexFinite.small_values_171 h0 (LexCursor.minimum a ha hv h0)
end LexCover

namespace LexDescent
open LexBridge

/-- A divisor of the current label minus any initial segment of
the actual remainder is already used, if it is big enough. -/
lemma divisor (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (i m w : ℕ) (hb : 10 ≤ m) (hx : m < a i) (hy : m < a (i+1))
    (hw : w < m) (hd : m ∣ a i - w) (hp : dig w <+: dig (rem a i)) :
    ∃ j ≤ i, a j = m := by
  apply spent a ha hv i m hb hy
  have ht : a i % m = w := by
    obtain ⟨t,ht⟩ := hd
    have eq : a i = w + m*t := by omega
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
  rwa [max_eq_left hx.le, min_eq_right hx.le, ht]

lemma smaller_prefix (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (i b p : ℕ) (hb : 172 ≤ b) (hit : a (i+1) = b*p)
    (avoid : ∀ s : ℕ, 0 < s → s < p → ∀ j : ℕ, a j ≠ b*s)
    (s : ℕ) (hs : 0 < s) (hlt : s < p) :
    ¬ dig (max (a i) (b*s) % min (a i) (b*s)) <+: dig (rem a i) := by
  intro hp
  have lb := Nat.le_mul_of_pos_right b hs
  have hy : b*s < a (i+1) := by rw [hit]; exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  obtain ⟨j,_,r⟩ := spent a ha hv i (b*s) (by omega) hy hp
  exact avoid s hs hlt j r

/-- If we fall to b*p with quotient q and remainder r,
each divisor s of q below p gives the lower bound b*s ≤ r. -/
lemma falling (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (i b p : ℕ) (hb : 172 ≤ b) (hit : a (i+1) = b*p)
    (avoid : ∀ s : ℕ, 0 < s → s < p → ∀ j : ℕ, a j ≠ b*s)
    (h : b*p < a i) (s : ℕ) (hs : 0 < s) (hlt : s < p) (hd : s ∣ a i / (b*p)) :
    b*s ≤ a i % (b*p) := by
  by_contra! gt
  have small := Nat.mul_lt_mul_of_pos_left hlt (show 0 < b by omega)
  have lb := Nat.le_mul_of_pos_right b hs
  have div : b*s ∣ a i - a i % (b*p) := by
    obtain ⟨t,ht⟩ := hd
    refine ⟨p*t, ?_⟩
    have e := Nat.mod_add_div (a i) (b*p)
    rw [ht] at e
    rw [show b*s*(p*t) = b*p*(s*t) by ring]
    omega
  have pref : dig (a i % (b*p)) <+: dig (rem a i) := by
    rw [rem, hit, max_eq_left h.le, min_eq_right h.le]
  obtain ⟨j,_,hj⟩ := divisor a ha hv i (b*s) _ (by omega) (by omega) (by omega) gt div pref
  exact avoid s hs hlt j hj

lemma rising (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (i b p : ℕ) (hb : 172 ≤ b) (hit : a (i+1) = b*p)
    (avoid : ∀ s : ℕ, 0 < s → s < p → ∀ j : ℕ, a j ≠ b*s)
    (h : a i < b*p) (d : ℕ) (hd : 0 < d) (lt : d < p) (hdiv : a i ∣ b*d) :
    b*(p-d) < a i := by
  by_contra! hl
  apply smaller_prefix a ha hv i b p hb hit avoid (p-d) (by omega) (by omega)
  obtain ⟨t,ht⟩ := hdiv
  have he : b*p % a i = b*(p-d) % a i := by
    have eq : b*p = b*(p-d) + a i * t := by
      rw [← ht, ← Nat.mul_add, Nat.sub_add_cancel lt.le]
    rw [eq, Nat.add_mul_mod_self_left]
  rw [rem, hit, max_eq_right hl, min_eq_left hl, max_eq_right h.le,
    min_eq_left h.le, he]

lemma nonzero (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (i b p : ℕ) (hb : 172 ≤ b) (hp : 1 < p) (hit : a (i+1) = b*p)
    (avoid : ∀ s : ℕ, 0 < s → s < p → ∀ j : ℕ, a j ≠ b*s)
    (large : b < a (i+2)) : rem a (i+1) ≠ 0 := by
  intro zero
  have lt : b < b*p := by simpa using Nat.mul_lt_mul_of_pos_left hp (show 0 < b by omega)
  obtain ⟨j,_,hj⟩ := divisor a ha hv (i+1) b 0 (by omega) (by omega) large
    (by omega) (by rw [hit,Nat.sub_zero]; exact Nat.dvd_mul_right b p) (by rw [zero])
  exact avoid 1 (by decide) hp j (by simpa using hj)

end LexDescent

/-- Each modulus has a visit to some positive multiple.
Only the local decimal rule and its proven growth constraints are required. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 10 → (∀ i, 0 < a i) → Function.Injective a →
    (∀ i y : ℕ, y ≤ a (i+1) → (a (i+1) = y ↔ 0 < y ∧ (∀ j ≤ i, a j ≠ y) ∧
      ∃ d : ℕ, d < y ∧ digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) ++
        [d] <+: digitStr a (i+1))) →
    (∀ B : ℕ, ∃ K, ∀ n ≥ K, digitStr (rem a) (n+B) <+: digitStr a n) →
    (∀ k n : ℕ, 2*10^(1+k) ≤ n →
      (digitStr (rem a) n).length + k*(2+k+1)/2 ≤ (digitStr a n).length) →
    ∀ m : ℕ, 172 ≤ m → ∃ j : ℕ, m ∣ a j

/-- Descent from a prime multiple. Only the exceptional incoming and
outgoing edges that survive the arithmetic tests need to be treated. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 10 → (∀ i, 0 < a i) → Function.Injective a →
    (∀ i y : ℕ, y ≤ a (i+1) → (a (i+1) = y ↔ 0 < y ∧ (∀ j ≤ i, a j ≠ y) ∧
      ∃ d : ℕ, d < y ∧ digitStr (rem a) i ++ dig (max (a i) y % min (a i) y) ++
        [d] <+: digitStr a (i+1))) →
    (∀ B : ℕ, ∃ K, ∀ n ≥ K, digitStr (rem a) (n+B) <+: digitStr a n) →
    (∀ k n : ℕ, 2*10^(1+k) ≤ n →
      (digitStr (rem a) n).length + k*(2+k+1)/2 ≤ (digitStr a n).length) →
    ∀ b p i : ℕ, 172 ≤ b → p.Prime → a (i+1) = b*p →
    (∀ s : ℕ, 0 < s → s < p →
      ¬ dig (max (a i) (b*s) % min (a i) (b*s)) <+: dig (rem a i)) →
    (b*p < a i → ∀ s : ℕ, 0 < s → s < p → s ∣ a i / (b*p) → b*s ≤ a i % (b*p)) →
    (a i < b*p → ∀ d : ℕ, 0 < d → d < p → a i ∣ b*d → b*(p-d) < a i) →
    (b < a (i+2) → rem a (i+1) ≠ 0) →
    ∃ s : ℕ, 0 < s ∧ s < p ∧ ∃ j : ℕ, a j = b*s

theorem via_multiple (reach : H1) (down : H2)
    (a : ℕ → ℕ) (ha : IsLexEarliest a) (hv : Valid a)
    (m : ℕ) (hm : 172 ≤ m) : ∃ j : ℕ, a j = m := by
  classical
  have h0 := LexSmall.first a ha hv
  have localRule := LexCursor.minimum a ha hv h0
  have hlag := LexGrowth.whole a ha hv
  have hk : Nat.log 10 (a 0) = 1 := by rw [h0]; decide
  have q := LexGrowth.quadratic a ha hv
  rw [hk] at q
  obtain ⟨j,jm⟩ := reach a h0 hv.1 hv.2.1 localRule hlag q m hm
  have hex : ∃ k : ℕ, 0 < k ∧ ∃ i, a i = m*k := by
    obtain ⟨w,hw⟩ := jm
    have pos := hv.1 j
    exact ⟨w, Nat.pos_of_ne_zero (by intro h; rw [hw,h,Nat.mul_zero] at pos; omega),j,hw⟩
  let k := Nat.find hex
  obtain ⟨kpos, idx, hit⟩ := Nat.find_spec hex
  change 0 < k at kpos
  change a idx = m*k at hit
  by_cases hk1 : k = 1
  · exact ⟨idx,by simpa [hk1] using hit⟩
  obtain ⟨p,pp,c,hc⟩ := Nat.exists_prime_and_dvd hk1
  have cpos : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [hc,h,Nat.mul_zero] at kpos; omega)
  let b := m*c
  have hb : 172 ≤ b := hm.trans (Nat.le_mul_of_pos_right m cpos)
  have he : a idx = b*p := by rw [hit,hc]; unfold b; ring
  have avoid : ∀ s : ℕ, 0 < s → s < p → ∀ j : ℕ, a j ≠ b*s := by
    intro s hs hsp j hj
    have small : c*s < k := by rw [hc, Nat.mul_comm p c]; exact Nat.mul_lt_mul_of_pos_left hsp cpos
    exact Nat.find_min hex small ⟨Nat.mul_pos cpos hs,j,by simpa [b, Nat.mul_assoc] using hj⟩
  cases idx with
  | zero =>
    have := Nat.le_mul_of_pos_right b pp.pos
    omega
  | succ i =>
    have fall := LexDescent.falling a ha hv i b p hb he avoid
    have rise := LexDescent.rising a ha hv i b p hb he avoid
    have nz := LexDescent.nonzero a ha hv i b p hb pp.one_lt he avoid
    have pre := LexDescent.smaller_prefix a ha hv i b p hb he avoid
    obtain ⟨s,hs,hsp,t,ht⟩ := down a h0 hv.1 hv.2.1 localRule hlag q b p i hb pp he pre fall rise nz
    exact (avoid s hs hsp t ht).elim

theorem main : H1 → H2 → OMA.R_oeis_a335214_R1_H2_R1.H2 := by
  intro reach down a ha hp hi he m hm miss
  have hv := LexBridge.prefixes_valid a hp hi he
  by_cases sm : m ≤ 171
  · obtain ⟨j,_,hj⟩ := LexCover.through171 a ha hv m hm sm
    exact (miss j hj).elim
  · obtain ⟨j,hj⟩ := via_multiple reach down a ha hv m (by omega)
    exact (miss j hj).elim

end OMA.R_oeis_a335214_R1_H2_R1_H2_R1
