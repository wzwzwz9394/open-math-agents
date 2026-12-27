import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1`

Self-contained Lean 4 formalization of `CrossAndChordEngines -> TradeoffsAndTwoCycleMicro`:
1. Universal finite-`ZMod L` `{2..d+1}`-free bitmask reflection theorem (`exactMaxT`).
2. Universal finite-`ZMod` `r = 2` Kneser window incompatibility (`exactKneserR2Forb`).
3. Exact `m = 5` joint two-cycle bound `e(C_1) + e(C_2) + e_{12} <= 38`.
4. Exact `d1 = d2 = 1` two-cycle cross bounds for `m in {6, 7, 8}` (`e_{12} <= 14, 16, 22`).
-/

namespace Erdos556EvenH4R1H3R1H3R1H1

open SimpleGraph Finset
open scoped Classical

/- ### Local Mirrors of Reduction Private Helpers (Definitionally Equal) -/

private def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

private def isForbDelsarte (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1) == 0
    else true

private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

private def exactMaxT (L d : ℕ) (forb : ℕ → Bool) (wS : ℕ) : ℕ :=
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m =>
    popcntL L m == wS && (wS == 0 || (m &&& 1 == 1))
  sMasks.foldl (fun best sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

private def diffWinMask (L m sm tm : ℕ) : ℕ :=
  (List.range (m - 3)).foldl (fun acc j =>
    let r := j + 1
    let hit := (List.range L).any fun s =>
      ((sm >>> s) &&& 1 == 1) && ((tm >>> ((s + L - r) % L)) &&& 1 == 1)
    if hit then acc ||| (1 <<< j) else acc) 0

private def exactKneserR2Forb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
  let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
  let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (p1 == 0 || (mk &&& 1 == 1))
  let t1s := df1.filter fun mk => popcntL L1 mk == q1
  let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (p2 == 0 || (mk &&& 1 == 1))
  let t2s := df2.filter fun mk => popcntL L2 mk == q2
  let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffWinMask L1 m sm tm).eraseDups
  let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffWinMask L2 m sm tm).eraseDups
  w1s.all fun m1 =>
    w2s.all fun m2 =>
      (List.range (m - 3)).any fun j =>
        let r := j + 1
        let r2 := m - 2 - r
        ((m1 >>> j) &&& 1 == 1) && (1 ≤ r2) && (r2 ≤ m - 3) && ((m2 >>> (r2 - 1)) &&& 1 == 1)

/- ### Part 1 & 2: Bitmask Reflection Engine (`exactMaxT` & `exactKneserR2Forb`) -/

private lemma shift_and_one_eq (n k : ℕ) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : n / 2 ^ k % 2 = 1 <;> simp [h] <;> omega

private lemma shift_and_one_beq_one (n k : ℕ) :
    (((n >>> k) &&& 1) == 1) = n.testBit k := by
  rw [shift_and_one_eq]; cases n.testBit k <;> rfl

private lemma shift_and_one_beq_zero (n k : ℕ) :
    (((n >>> k) &&& 1) == 0) = !(n.testBit k) := by
  rw [shift_and_one_eq]; cases n.testBit k <;> rfl

private lemma one_shiftLeft_eq (k : ℕ) : (1 <<< k) = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma foldl_or_bit (n : ℕ) (p : ℕ → Bool) :
    let m := (List.range n).foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0
    m < 2 ^ n ∧ ∀ k : ℕ, m.testBit k = (decide (k < n) && p k) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.zero_lt_one, Nat.zero_testBit,
      Nat.not_lt_zero, decide_false, Bool.false_and, implies_true, and_self]
  | succ n ih =>
    rcases ih with ⟨hlt, hbit⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set m0 := (List.range n).foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0
    by_cases hp : p n = true
    · simp only [hp, ↓reduceIte]
      have hbit' : ∀ k : ℕ, (m0 ||| (1 <<< n)).testBit k = (decide (k < n + 1) && p k) := by
        intro k
        rw [Nat.testBit_or, hbit k, one_shiftLeft_eq, Nat.testBit_two_pow]
        by_cases hkn : k < n
        · have hne : n ≠ k := by omega
          have hk1 : k < n + 1 := by omega
          simp [hkn, hk1, hne]
        · by_cases hkeq : k = n
          · subst hkeq; simp [hp]
          · have h1 : ¬ (k < n + 1) := by omega
            have hne : n ≠ k := by omega
            simp [hkn, h1, hne]
      refine ⟨?_, hbit'⟩
      have hpow : 1 <<< n = 2 ^ n := one_shiftLeft_eq n
      have hle : m0 ||| 2 ^ n < 2 ^ (n + 1) := by
        apply Nat.or_lt_two_pow
        · exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
        · exact Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hpow]; exact hle
    · have hpf : p n = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      intro k
      rw [hbit k]
      by_cases hkn : k < n
      · have hk1 : k < n + 1 := by omega
        simp [hkn, hk1]
      · by_cases hkeq : k = n
        · subst hkeq; simp [hpf]
        · have h1 : ¬ (k < n + 1) := by omega
          simp [hkn, h1]

private noncomputable def maskOf (L : ℕ) [NeZero L] (A : Finset (ZMod L)) : ℕ :=
  (List.range L).foldl (fun acc (x : ℕ) => if decide ((x : ZMod L) ∈ A) then acc ||| (1 <<< x) else acc) 0

private lemma maskOf_lt (L : ℕ) [NeZero L] (A : Finset (ZMod L)) :
    maskOf L A < 1 <<< L := by
  rw [one_shiftLeft_eq]
  exact (foldl_or_bit L (fun x => decide ((x : ZMod L) ∈ A))).1

private lemma maskOf_testBit (L : ℕ) [NeZero L] (A : Finset (ZMod L)) (k : ℕ) :
    (maskOf L A).testBit k = (decide (k < L) && decide ((k : ZMod L) ∈ A)) :=
  (foldl_or_bit L (fun x => decide ((x : ZMod L) ∈ A))).2 k

private lemma popcntL_aux (n mask : ℕ) :
    (List.range n).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0 =
      ((Finset.range n).filter fun x => mask.testBit x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.range_add_one, Finset.filter_insert]
    rw [shift_and_one_eq]
    by_cases h : mask.testBit n = true
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
    · have hf : mask.testBit n = false := Bool.eq_false_iff.mpr h
      simp [hf]

private lemma popcntL_maskOf (L : ℕ) [NeZero L] (A : Finset (ZMod L)) :
    popcntL L (maskOf L A) = A.card := by
  unfold popcntL
  rw [popcntL_aux]
  refine Finset.card_bij (fun x _ => (x : ZMod L)) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter, Finset.mem_range] at hx
    have hb := maskOf_testBit L A x
    rw [hx.2] at hb
    simp [hx.1] at hb
    exact hb
  · intro x1 hx1 x2 hx2 heq
    rw [mem_filter, Finset.mem_range] at hx1 hx2
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hx1.1, ZMod.val_natCast_of_lt hx2.1] at hv
    exact hv
  · intro z hz
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    rw [mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt z, ?_⟩
    rw [maskOf_testBit L A z.val]
    simp [ZMod.val_lt z, ZMod.natCast_zmod_val z, hz]

private lemma isDfreeMask_maskOf (L d : ℕ) [NeZero L] (hL : 1 ≤ L) (A : Finset (ZMod L))
    (hA : ∀ x ∈ A, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ A) :
    isDfreeMask L d (maskOf L A) = true := by
  unfold isDfreeMask
  rw [List.all_eq_true]
  intro x hx
  rw [List.mem_range] at hx
  rw [shift_and_one_beq_one, maskOf_testBit L A x]
  simp only [hx, decide_true, Bool.true_and]
  by_cases hxA : (x : ZMod L) ∈ A
  · simp only [hxA, decide_true, ↓reduceIte]
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [shift_and_one_beq_zero, maskOf_testBit L A ((x + (j + 2)) % L)]
    have hmod : (x + (j + 2)) % L < L := Nat.mod_lt _ (by omega)
    have hnot : (((x + (j + 2)) % L : ℕ) : ZMod L) ∉ A := by
      have hcast : (((x + (j + 2)) % L : ℕ) : ZMod L) = (x : ZMod L) + ((j + 2 : ℕ) : ZMod L) := by
        rw [ZMod.natCast_mod, Nat.cast_add x (j + 2)]
      rw [hcast]
      exact hA (x : ZMod L) hxA (j + 2) (by omega) (by omega)
    rw [decide_eq_true hmod, decide_eq_false hnot]; rfl
  · simp [hxA]

private lemma foldl_max_ge_of_mem {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) {a : α} (ha : a ∈ l) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  have hmono : ∀ (xs : List α) (v : ℕ), v ≤ xs.foldl (fun acc x => max acc (f x)) v := by
    intro xs
    induction xs with
    | nil => intro v; exact le_refl v
    | cons x xs ih =>
      intro v
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left v (f x)) (ih _)
  induction l generalizing init with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact le_trans (Nat.le_max_right init (f a)) (hmono xs _)
    · exact ih (max init (f x)) hxs

private lemma bitwise_and_eq_of_testBit (a b : ℕ)
    (h : ∀ k : ℕ, a.testBit k = true → b.testBit k = true) :
    (a &&& b) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases ha : a.testBit k
  · simp
  · simp [h k ha]

private lemma engine_exactMaxT :
    ∀ (L d : ℕ) [NeZero L], 2 ≤ L → 1 ≤ d →
      ∀ (forb : ℕ → Bool) (S T : Finset (ZMod L)),
        (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
        (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
        (∀ s ∈ S, ∀ t ∈ T, forb (s - t).val = false) →
        T.card ≤ exactMaxT L d forb S.card := by
  intro L d _ hL hd forb S T hS hT hforb
  have hshift : ∃ (S' T' : Finset (ZMod L)),
      S'.card = S.card ∧ T'.card = T.card ∧
      (S'.card = 0 ∨ (0 : ZMod L) ∈ S') ∧
      (∀ x ∈ S', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S') ∧
      (∀ y ∈ T', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T') ∧
      (∀ s ∈ S', ∀ t ∈ T', forb (s - t).val = false) := by
    by_cases hSne : S.Nonempty
    · obtain ⟨s0, hs0⟩ := hSne
      let S' := S.image (fun x => x - s0)
      let T' := T.image (fun y => y - s0)
      have hinj : Function.Injective (fun x : ZMod L => x - s0) := fun a b h => sub_left_inj.mp h
      refine ⟨S', T', Finset.card_image_of_injective S hinj, Finset.card_image_of_injective T hinj,
        Or.inr (mem_image.mpr ⟨s0, hs0, sub_self s0⟩), ?_, ?_, ?_⟩
      · intro x hx t ht2 htd hx2
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, hbeq⟩ := mem_image.mp hx2
        have hba : b = a + (t : ZMod L) := by
          have : b - s0 = a + (t : ZMod L) - s0 := by rw [hbeq]; ring
          exact sub_left_inj.mp this
        exact hS a ha t ht2 htd (hba ▸ hb)
      · intro y hy t ht2 htd hy2
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        obtain ⟨b, hb, hbeq⟩ := mem_image.mp hy2
        have hba : b = a + (t : ZMod L) := by
          have : b - s0 = a + (t : ZMod L) - s0 := by rw [hbeq]; ring
          exact sub_left_inj.mp this
        exact hT a ha t ht2 htd (hba ▸ hb)
      · intro s hs t ht
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
        have : (a - s0) - (b - s0) = a - b := by ring
        rw [this]; exact hforb a ha b hb
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨S, T, rfl, rfl, Or.inl (by simp [hSne]), hS, hT, hforb⟩
  obtain ⟨S', T', hSc, hTc, h0S, hS', hT', hforb'⟩ := hshift
  let sm := maskOf L S'
  let tm := maskOf L T'
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m => popcntL L m == S.card && (S.card == 0 || (m &&& 1 == 1))
  have hsm_all : sm ∈ allDfree := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨maskOf_lt L S', isDfreeMask_maskOf L d (by omega) S' hS'⟩
  have htm_all : tm ∈ allDfree := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨maskOf_lt L T', isDfreeMask_maskOf L d (by omega) T' hT'⟩
  have hsm_mem : sm ∈ sMasks := by
    rw [List.mem_filter]
    refine ⟨hsm_all, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, popcntL_maskOf L S']
    refine ⟨hSc, ?_⟩
    rcases h0S with h0 | h0
    · rw [Bool.or_eq_true]; left; exact beq_iff_eq.mpr (by omega)
    · rw [Bool.or_eq_true]; right
      have hbit0 := maskOf_testBit L S' 0
      have h0lt : 0 < L := by omega
      have : sm.testBit 0 = true := by
        dsimp only [sm]; rw [hbit0]; simp [h0lt, h0]
      have hs0 := shift_and_one_beq_one sm 0
      simpa using hs0.trans this
  unfold exactMaxT
  change T.card ≤ sMasks.foldl _ 0
  refine le_trans ?_ (foldl_max_ge_of_mem sMasks _ 0 hsm_mem)
  dsimp only
  let allowedT := (List.range L).foldl (fun acc t =>
    let ok := (List.range L).all fun s =>
      if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
    if ok then acc ||| (1 <<< t) else acc) 0
  have htm_sub : (tm &&& allowedT) == tm := by
    rw [beq_iff_eq]
    apply bitwise_and_eq_of_testBit
    intro k hk
    have htm_b := maskOf_testBit L T' k
    rw [hk] at htm_b
    have hkL : k < L := by
      by_contra h; simp [h] at htm_b
    have hkT : (k : ZMod L) ∈ T' := by
      simp [hkL] at htm_b; exact htm_b
    have hall_b := (foldl_or_bit L (fun t => (List.range L).all fun s =>
      if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true)).2 k
    change allowedT.testBit k = true
    rw [hall_b]
    simp only [hkL, decide_true, Bool.true_and]
    rw [List.all_eq_true]
    intro s hs
    rw [List.mem_range] at hs
    rw [shift_and_one_beq_one, maskOf_testBit L S' s]
    simp only [hs, decide_true, Bool.true_and]
    by_cases hsS : (s : ZMod L) ∈ S'
    · simp only [hsS, decide_true, ↓reduceIte, Bool.not_eq_true']
      have hval : ((s : ZMod L) - (k : ZMod L)).val = (s + L - k) % L := by
        have hcast : ((s : ZMod L) - (k : ZMod L)) = (((s + L - k) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have : (s + L - k : ℕ) + k = s + L := by omega
          have h1 : (((s + L - k : ℕ) : ZMod L) + (k : ZMod L)) = (s : ZMod L) := by
            rw [← Nat.cast_add, this, Nat.cast_add, ZMod.natCast_self, add_zero]
          exact eq_sub_of_add_eq h1 |>.symm
        rw [hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      rw [← hval]
      exact hforb' (s : ZMod L) hsS (k : ZMod L) hkT
    · simp [hsS]
  have hge := foldl_max_ge_of_mem allDfree
    (fun tm' => if (tm' &&& allowedT) == tm' then popcntL L tm' else 0) 0 htm_all
  have hfold_eq : ∀ (xs : List ℕ) (init : ℕ),
      xs.foldl (fun b tm' => if (tm' &&& allowedT) == tm' then max b (popcntL L tm') else b) init =
      xs.foldl (fun b tm' => max b (if (tm' &&& allowedT) == tm' then popcntL L tm' else 0)) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      by_cases hx : (x &&& allowedT) == x
      · simp only [hx, ↓reduceIte]; exact ih _
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.max_zero]; exact ih _
  rw [hfold_eq]
  refine le_trans ?_ hge
  simp only [htm_sub, ↓reduceIte]
  dsimp only [tm]
  rw [popcntL_maskOf L T', hTc]

private lemma diffWinMask_testBit (L m sm tm j : ℕ) (hj : j < m - 3) :
    (diffWinMask L m sm tm).testBit j =
      (List.range L).any (fun s =>
        ((sm >>> s) &&& 1 == 1) && ((tm >>> ((s + L - (j + 1)) % L)) &&& 1 == 1)) := by
  unfold diffWinMask
  have hb := (foldl_or_bit (m - 3) (fun j' =>
    (List.range L).any fun s =>
      ((sm >>> s) &&& 1 == 1) && ((tm >>> ((s + L - (j' + 1)) % L)) &&& 1 == 1))).2 j
  rw [hb]; simp [hj]

private lemma engine_exactKneserR2Forb :
    ∀ (m d1 d2 : ℕ) [NeZero (m + d1)] [NeZero (m + d2)], 5 ≤ m → 1 ≤ d1 → 1 ≤ d2 →
      ∀ (S1 T1 : Finset (ZMod (m + d1))) (S2 T2 : Finset (ZMod (m + d2))),
        (∀ x ∈ S1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → x + (t : ZMod (m + d1)) ∉ S1) →
        (∀ y ∈ T1, ∀ t : ℕ, 2 ≤ t → t ≤ d1 + 1 → y + (t : ZMod (m + d1)) ∉ T1) →
        (∀ x ∈ S2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → x + (t : ZMod (m + d2)) ∉ S2) →
        (∀ y ∈ T2, ∀ t : ℕ, 2 ≤ t → t ≤ d2 + 1 → y + (t : ZMod (m + d2)) ∉ T2) →
        exactKneserR2Forb m d1 d2 S1.card T1.card S2.card T2.card = true →
        ∃ r : ℕ, 1 ≤ r ∧ r ≤ m - 3 ∧
          (∃ s1 ∈ S1, ∃ t1 ∈ T1, s1 - t1 = (r : ZMod (m + d1))) ∧
          (∃ s2 ∈ S2, ∃ t2 ∈ T2, s2 - t2 = ((m - 2 - r : ℕ) : ZMod (m + d2))) := by
  intro m d1 d2 _ _ hm hd1 hd2 S1 T1 S2 T2 hS1 hT1 hS2 hT2 hok
  let L1 := m + d1
  let L2 := m + d2
  have hshift_one : ∀ (L d : ℕ) [NeZero L] (S T : Finset (ZMod L)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      ∃ (S' T' : Finset (ZMod L)),
        S'.card = S.card ∧ T'.card = T.card ∧
        (S'.card = 0 ∨ (0 : ZMod L) ∈ S') ∧
        (∀ x ∈ S', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S') ∧
        (∀ y ∈ T', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T') ∧
        (∀ r : ZMod L, (∃ s' ∈ S', ∃ t' ∈ T', s' - t' = r) → (∃ s ∈ S, ∃ t ∈ T, s - t = r)) := by
    intro L d _ S T hS hT
    by_cases hSne : S.Nonempty
    · obtain ⟨s0, hs0⟩ := hSne
      let S' := S.image (fun x => x - s0)
      let T' := T.image (fun y => y - s0)
      have hinj : Function.Injective (fun x : ZMod L => x - s0) := fun a b h => sub_left_inj.mp h
      refine ⟨S', T', Finset.card_image_of_injective S hinj, Finset.card_image_of_injective T hinj,
        Or.inr (mem_image.mpr ⟨s0, hs0, sub_self s0⟩), ?_, ?_, ?_⟩
      · intro x hx t ht2 htd hx2
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, hbeq⟩ := mem_image.mp hx2
        have hba : b = a + (t : ZMod L) := sub_left_inj.mp (by rw [hbeq]; ring)
        exact hS a ha t ht2 htd (hba ▸ hb)
      · intro y hy t ht2 htd hy2
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        obtain ⟨b, hb, hbeq⟩ := mem_image.mp hy2
        have hba : b = a + (t : ZMod L) := sub_left_inj.mp (by rw [hbeq]; ring)
        exact hT a ha t ht2 htd (hba ▸ hb)
      · rintro r ⟨s', hs', t', ht', hdiff⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hs'
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ht'
        refine ⟨a, ha, b, hb, ?_⟩
        rw [← hdiff]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨S, T, rfl, rfl, Or.inl (by simp [hSne]), hS, hT, fun _ h => h⟩
  obtain ⟨S1', T1', hS1c, hT1c, h01, hS1', hT1', hback1⟩ := hshift_one L1 d1 S1 T1 hS1 hT1
  obtain ⟨S2', T2', hS2c, hT2c, h02, hS2', hT2', hback2⟩ := hshift_one L2 d2 S2 T2 hS2 hT2
  let sm1 := maskOf L1 S1'; let tm1 := maskOf L1 T1'
  let sm2 := maskOf L2 S2'; let tm2 := maskOf L2 T2'
  let m1 := diffWinMask L1 m sm1 tm1
  let m2 := diffWinMask L2 m sm2 tm2
  unfold exactKneserR2Forb at hok
  dsimp only at hok
  rw [List.all_eq_true] at hok
  have hm1_mem : m1 ∈ (((List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)).filter
      (fun mk => popcntL L1 mk == S1.card && (S1.card == 0 || (mk &&& 1 == 1)))
      |>.flatMap fun sm =>
        (((List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)).filter
          fun mk => popcntL L1 mk == T1.card).map fun tm => diffWinMask L1 m sm tm).eraseDups := by
    rw [List.mem_eraseDups, List.mem_flatMap]
    refine ⟨sm1, ?_, List.mem_map.mpr ⟨tm1, ?_, rfl⟩⟩
    · rw [List.mem_filter, List.mem_filter, List.mem_range]
      refine ⟨⟨maskOf_lt L1 S1', isDfreeMask_maskOf L1 d1 (by omega) S1' hS1'⟩, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq, popcntL_maskOf L1 S1']
      refine ⟨hS1c, ?_⟩
      rcases h01 with h0 | h0
      · rw [Bool.or_eq_true]; left; exact beq_iff_eq.mpr (by omega)
      · rw [Bool.or_eq_true]; right
        have hb := maskOf_testBit L1 S1' 0
        have : sm1.testBit 0 = true := by dsimp only [sm1]; rw [hb]; simp [show 0 < L1 by omega, h0]
        simpa using (shift_and_one_beq_one sm1 0).trans this
    · rw [List.mem_filter, List.mem_filter, List.mem_range]
      exact ⟨⟨maskOf_lt L1 T1', isDfreeMask_maskOf L1 d1 (by omega) T1' hT1'⟩,
        beq_iff_eq.mpr ((popcntL_maskOf L1 T1').trans hT1c)⟩
  have hm2_mem : m2 ∈ (((List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)).filter
      (fun mk => popcntL L2 mk == S2.card && (S2.card == 0 || (mk &&& 1 == 1)))
      |>.flatMap fun sm =>
        (((List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)).filter
          fun mk => popcntL L2 mk == T2.card).map fun tm => diffWinMask L2 m sm tm).eraseDups := by
    rw [List.mem_eraseDups, List.mem_flatMap]
    refine ⟨sm2, ?_, List.mem_map.mpr ⟨tm2, ?_, rfl⟩⟩
    · rw [List.mem_filter, List.mem_filter, List.mem_range]
      refine ⟨⟨maskOf_lt L2 S2', isDfreeMask_maskOf L2 d2 (by omega) S2' hS2'⟩, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq, popcntL_maskOf L2 S2']
      refine ⟨hS2c, ?_⟩
      rcases h02 with h0 | h0
      · rw [Bool.or_eq_true]; left; exact beq_iff_eq.mpr (by omega)
      · rw [Bool.or_eq_true]; right
        have hb := maskOf_testBit L2 S2' 0
        have : sm2.testBit 0 = true := by dsimp only [sm2]; rw [hb]; simp [show 0 < L2 by omega, h0]
        simpa using (shift_and_one_beq_one sm2 0).trans this
    · rw [List.mem_filter, List.mem_filter, List.mem_range]
      exact ⟨⟨maskOf_lt L2 T2', isDfreeMask_maskOf L2 d2 (by omega) T2' hT2'⟩,
        beq_iff_eq.mpr ((popcntL_maskOf L2 T2').trans hT2c)⟩
  have h12 := hok m1 hm1_mem
  rw [List.all_eq_true] at h12
  have hhit := h12 m2 hm2_mem
  rw [List.any_eq_true] at hhit
  obtain ⟨j, hj, hcond⟩ := hhit
  rw [List.mem_range] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨hm1j, hr2_1⟩, hr2_hi⟩, hm2j⟩
  rw [shift_and_one_beq_one, diffWinMask_testBit L1 m sm1 tm1 j hj, List.any_eq_true] at hm1j
  rw [shift_and_one_beq_one, diffWinMask_testBit L2 m sm2 tm2 (m - 2 - (j + 1) - 1) (by omega),
    List.any_eq_true] at hm2j
  obtain ⟨s1, hs1r, hs1c⟩ := hm1j
  obtain ⟨s2, hs2r, hs2c⟩ := hm2j
  rw [List.mem_range] at hs1r hs2r
  rw [Bool.and_eq_true, shift_and_one_beq_one, shift_and_one_beq_one,
    maskOf_testBit L1 S1' s1, maskOf_testBit L1 T1' _] at hs1c
  rw [Bool.and_eq_true, shift_and_one_beq_one, shift_and_one_beq_one,
    maskOf_testBit L2 S2' s2, maskOf_testBit L2 T2' _] at hs2c
  have ht1_lt : (s1 + L1 - (j + 1)) % L1 < L1 := Nat.mod_lt _ (by omega)
  have ht2_lt : (s2 + L2 - (m - 2 - (j + 1) - 1 + 1)) % L2 < L2 := Nat.mod_lt _ (by omega)
  simp only [hs1r, ht1_lt, decide_true, Bool.true_and, decide_eq_true_eq] at hs1c
  simp only [hs2r, ht2_lt, decide_true, Bool.true_and, decide_eq_true_eq] at hs2c
  refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
  · apply hback1
    refine ⟨(s1 : ZMod L1), hs1c.1, (((s1 + L1 - (j + 1)) % L1 : ℕ) : ZMod L1), hs1c.2, ?_⟩
    rw [ZMod.natCast_mod]
    have hadd : (s1 + L1 - (j + 1) : ℕ) + (j + 1) = s1 + L1 := by omega
    have h1 : (((s1 + L1 - (j + 1) : ℕ) : ZMod L1) + ((j + 1 : ℕ) : ZMod L1)) = (s1 : ZMod L1) := by
      rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
    exact sub_eq_of_eq_add' h1.symm
  · apply hback2
    have hr2eq : m - 2 - (j + 1) - 1 + 1 = m - 2 - (j + 1) := by omega
    refine ⟨(s2 : ZMod L2), hs2c.1, (((s2 + L2 - (m - 2 - (j + 1) - 1 + 1)) % L2 : ℕ) : ZMod L2), hs2c.2, ?_⟩
    rw [hr2eq, ZMod.natCast_mod]
    have hadd : (s2 + L2 - (m - 2 - (j + 1)) : ℕ) + (m - 2 - (j + 1)) = s2 + L2 := by omega
    have h2 : (((s2 + L2 - (m - 2 - (j + 1)) : ℕ) : ZMod L2) + ((m - 2 - (j + 1) : ℕ) : ZMod L2)) = (s2 : ZMod L2) := by
      rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
    exact sub_eq_of_eq_add' h2.symm

/- ### Part 3: Universal Two-Cycle `C_{2m}` Witness Verifier and Symmetries -/

private lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x y : Fin n)
    (h : (y - x).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact eq_add_of_sub_eq' h1

private lemma cycleGraph_of_seq {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1))) :
    cycleGraph (2 * k) ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) v u h
    rw [hu]; exact (hstep v).symm
  · have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) u v h
    rw [hv]; exact hstep u

private def vertOf (L u : ℕ) (hu : u < 4 * L) : Fin (L + L) ⊕ Fin (L + L) :=
  if h1 : u < 2 * L then
    if u % 2 = 0 then Sum.inl ⟨u / 2, by omega⟩ else Sum.inr ⟨u / 2, by omega⟩
  else
    let v := u - 2 * L
    if v % 2 = 0 then Sum.inl ⟨L + v / 2, by omega⟩ else Sum.inr ⟨L + v / 2, by omega⟩

private lemma vertOf_inj (L u1 u2 : ℕ) (h1 : u1 < 4 * L) (h2 : u2 < 4 * L)
    (heq : vertOf L u1 h1 = vertOf L u2 h2) : u1 = u2 := by
  unfold vertOf at heq
  dsimp only at heq
  split_ifs at heq with a1 b1 a2 b2 a2' b2' <;> simp at heq <;> omega

private def isCycStep (L u v : ℕ) : Bool :=
  (u < 2 * L && v < 2 * L && ((u + 1) % (2 * L) == v || (v + 1) % (2 * L) == u)) ||
  (2 * L ≤ u && u < 4 * L && 2 * L ≤ v && v < 4 * L &&
    ((u - 2 * L + 1) % (2 * L) == v - 2 * L || (v - 2 * L + 1) % (2 * L) == u - 2 * L))

private def isExtraStep (extra : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  extra.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private def noDupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

private def validWit (m L : ℕ) (extra : List (ℕ × ℕ)) (path : List ℕ) : Bool :=
  path.length == 2 * m &&
  path.all (fun u => u < 4 * L) &&
  noDupNat path &&
  (List.range (2 * m)).all fun i =>
    let u := path.getD i 0
    let v := path.getD ((i + 1) % (2 * m)) 0
    isCycStep L u v || isExtraStep extra u v

private lemma noDupNat_nodup (l : List ℕ) (h : noDupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [this] at h; cases h.1

private lemma cycStep_adj {L : ℕ} (hL : 2 ≤ L)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (u v : ℕ) (hu : u < 4 * L) (hv : v < 4 * L)
    (hstep : isCycStep L u v = true) :
    G.Adj (vertOf L u hu) (vertOf L v hv) := by
  have h1dir : ∀ a b : ℕ, (ha : a < 2 * L) → (hb : b < 2 * L) → (a + 1) % (2 * L) = b →
      G.Adj (vertOf L a (by omega)) (vertOf L b (by omega)) := by
    intro a b ha hb hab
    unfold vertOf
    simp only [ha, hb, ↓reduceDIte]
    by_cases he : a % 2 = 0
    · have hb_eq : b = a + 1 := by
        have hlt : a + 1 < 2 * L := by omega
        rw [Nat.mod_eq_of_lt hlt] at hab; exact hab.symm
      have hbo : ¬ (b % 2 = 0) := by omega
      have hdiv : b / 2 = a / 2 := by omega
      simp only [he, ↓reduceIte, hbo]
      simpa only [hdiv] using hc1a ⟨a / 2, by omega⟩
    · have hbe : b % 2 = 0 := by
        by_cases hlast : a + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab; omega
        · have : a + 1 = 2 * L := by omega
          rw [this, Nat.mod_self] at hab; omega
      have hdiv : b / 2 = (a / 2 + 1) % L := by
        by_cases hlast : a + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab
          have : a / 2 + 1 < L := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        · have : a + 1 = 2 * L := by omega
          rw [this, Nat.mod_self] at hab
          have : a / 2 + 1 = L := by omega
          rw [this, Nat.mod_self]; omega
      simp only [he, ↓reduceIte, hbe]
      simpa only [hdiv] using hc1b ⟨a / 2, by omega⟩
  have h2dir : ∀ a b : ℕ, (ha1 : 2 * L ≤ a) → (ha2 : a < 4 * L) →
      (hb1 : 2 * L ≤ b) → (hb2 : b < 4 * L) →
      (a - 2 * L + 1) % (2 * L) = b - 2 * L →
      G.Adj (vertOf L a ha2) (vertOf L b hb2) := by
    intro a b ha1 ha2 hb1 hb2 hab
    unfold vertOf
    have hna : ¬ (a < 2 * L) := by omega
    have hnb : ¬ (b < 2 * L) := by omega
    simp only [hna, hnb, ↓reduceDIte]
    set x := a - 2 * L
    set y := b - 2 * L
    by_cases he : x % 2 = 0
    · have hy_eq : y = x + 1 := by
        have hlt : x + 1 < 2 * L := by omega
        rw [Nat.mod_eq_of_lt hlt] at hab; exact hab.symm
      have hyo : ¬ (y % 2 = 0) := by omega
      have hdiv : y / 2 = x / 2 := by omega
      have hxe : (a - 2 * L) % 2 = 0 := he
      have hyo' : ¬ ((b - 2 * L) % 2 = 0) := hyo
      change G.Adj (if (a - 2 * L) % 2 = 0 then Sum.inl ⟨L + (a - 2 * L) / 2, by omega⟩ else Sum.inr ⟨L + (a - 2 * L) / 2, by omega⟩)
        (if (b - 2 * L) % 2 = 0 then Sum.inl ⟨L + (b - 2 * L) / 2, by omega⟩ else Sum.inr ⟨L + (b - 2 * L) / 2, by omega⟩)
      simp only [hxe, ↓reduceIte, hyo']
      simpa only [show (b - 2 * L) / 2 = (a - 2 * L) / 2 from hdiv] using hc2a ⟨(a - 2 * L) / 2, by omega⟩
    · have hye : y % 2 = 0 := by
        by_cases hlast : x + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab; omega
        · have : x + 1 = 2 * L := by omega
          rw [this, Nat.mod_self] at hab; omega
      have hdiv : y / 2 = (x / 2 + 1) % L := by
        by_cases hlast : x + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab
          have : x / 2 + 1 < L := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        · have : x + 1 = 2 * L := by omega
          rw [this, Nat.mod_self] at hab
          have : x / 2 + 1 = L := by omega
          rw [this, Nat.mod_self]; omega
      have hxe : ¬ ((a - 2 * L) % 2 = 0) := he
      have hye' : (b - 2 * L) % 2 = 0 := hye
      change G.Adj (if (a - 2 * L) % 2 = 0 then Sum.inl ⟨L + (a - 2 * L) / 2, by omega⟩ else Sum.inr ⟨L + (a - 2 * L) / 2, by omega⟩)
        (if (b - 2 * L) % 2 = 0 then Sum.inl ⟨L + (b - 2 * L) / 2, by omega⟩ else Sum.inr ⟨L + (b - 2 * L) / 2, by omega⟩)
      simp only [hxe, ↓reduceIte, hye']
      simpa only [show (b - 2 * L) / 2 = ((a - 2 * L) / 2 + 1) % L from hdiv] using hc2b ⟨(a - 2 * L) / 2, by omega⟩
  unfold isCycStep at hstep
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
  rcases hstep with ⟨⟨hu1, hv1⟩, hab | hba⟩ | ⟨⟨⟨⟨hu1, hu2⟩, hv1⟩, hv2⟩, hab | hba⟩
  · exact h1dir u v hu1 hv1 hab
  · exact (h1dir v u hv1 hu1 hba).symm
  · exact h2dir u v hu1 hu2 hv1 hv2 hab
  · exact (h2dir v u hv1 hv2 hu1 hu2 hba).symm

private lemma validWit_sound {m L : ℕ} (hm : 2 ≤ m) (hL : 2 ≤ L)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (extra : List (ℕ × ℕ))
    (hextra : ∀ e ∈ extra, ∃ (h1 : e.1 < 4 * L) (h2 : e.2 < 4 * L),
      G.Adj (vertOf L e.1 h1) (vertOf L e.2 h2))
    (path : List ℕ) (hwit : validWit m L extra path = true) :
    cycleGraph (2 * m) ⊑ G := by
  unfold validWit at hwit
  simp only [Bool.and_eq_true, beq_iff_eq] at hwit
  rcases hwit with ⟨⟨⟨hlen, hall⟩, hnd⟩, hsteps⟩
  rw [List.all_eq_true] at hall hsteps
  have hnodup : path.Nodup := noDupNat_nodup path hnd
  have hget_lt : ∀ i : Fin (2 * m), path.getD i.val 0 < 4 * L := by
    intro i
    have hi : i.val < path.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact decide_eq_true_eq.mp (hall _ (List.getElem_mem hi))
  letI : NeZero (2 * m) := ⟨by omega⟩
  refine cycleGraph_of_seq hm (fun i : Fin (2 * m) => vertOf L (path.getD i.val 0) (hget_lt i)) ?_ ?_
  · intro i j hij
    have heq := vertOf_inj L _ _ (hget_lt i) (hget_lt j) hij
    have hi : i.val < path.length := by omega
    have hj : j.val < path.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  · intro i
    have hs := hsteps i.val (List.mem_range.mpr i.isLt)
    have hsucc : (i + 1).val = (i.val + 1) % (2 * m) := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
    rw [Bool.or_eq_true] at hs
    have hget_next : path.getD (i + 1).val 0 = path.getD ((i.val + 1) % (2 * m)) 0 := by rw [hsucc]
    rcases hs with hcyc | hex
    · have hadj := cycStep_adj hL G hc1a hc1b hc2a hc2b _ _ (hget_lt i) (hget_lt (i + 1)) (by rwa [hget_next])
      exact hadj
    · unfold isExtraStep at hex
      rw [List.any_eq_true] at hex
      obtain ⟨e, hemem, hmatch⟩ := hex
      obtain ⟨he1, he2, headj⟩ := hextra e hemem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : path.getD i.val 0 = e.1 := h1.symm
        have h2' : path.getD (i + 1).val 0 = e.2 := hget_next.trans h2.symm
        convert headj using 1 <;> simp only [h1', h2']
      · have h1' : path.getD i.val 0 = e.2 := h2.symm
        have h2' : path.getD (i + 1).val 0 = e.1 := hget_next.trans h1.symm
        convert headj.symm using 1 <;> simp only [h1', h2']

private lemma vertOf_c1_left (L x : ℕ) (hx : x < L) :
    vertOf L (2 * x) (by omega) = Sum.inl ⟨x, by omega⟩ := by
  unfold vertOf
  have h1 : 2 * x < 2 * L := by omega
  have h2 : (2 * x) % 2 = 0 := by omega
  have h3 : (2 * x) / 2 = x := by omega
  simp [h1, h2, h3]

private lemma vertOf_c1_right (L y : ℕ) (hy : y < L) :
    vertOf L (2 * y + 1) (by omega) = Sum.inr ⟨y, by omega⟩ := by
  unfold vertOf
  have h1 : 2 * y + 1 < 2 * L := by omega
  have h2 : ¬ ((2 * y + 1) % 2 = 0) := by omega
  have h3 : (2 * y + 1) / 2 = y := by omega
  simp [h1, h2, h3]

private lemma vertOf_c2_left (L x : ℕ) (hx : x < L) :
    vertOf L (2 * L + 2 * x) (by omega) = Sum.inl ⟨L + x, by omega⟩ := by
  unfold vertOf
  have h1 : ¬ (2 * L + 2 * x < 2 * L) := by omega
  have h2 : (2 * L + 2 * x - 2 * L) % 2 = 0 := by omega
  have h3 : (2 * L + 2 * x - 2 * L) / 2 = x := by omega
  simp [h1, h2, h3]

private lemma vertOf_c2_right (L y : ℕ) (hy : y < L) :
    vertOf L (2 * L + 2 * y + 1) (by omega) = Sum.inr ⟨L + y, by omega⟩ := by
  unfold vertOf
  have h1 : ¬ (2 * L + 2 * y + 1 < 2 * L) := by omega
  have h2 : ¬ ((2 * L + 2 * y + 1 - 2 * L) % 2 = 0) := by omega
  have h3 : (2 * L + 2 * y + 1 - 2 * L) / 2 = y := by omega
  simp [h1, h2, h3]

/-- Pullback of `G` on `Fin (L+L) ⊕ Fin (L+L)` along a permutation of the two `C_{2L}` cycles. -/
private def permGraph {L : ℕ} (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (f : Fin (L + L) ⊕ Fin (L + L) ≃ Fin (L + L) ⊕ Fin (L + L)) :
    SimpleGraph (Fin (L + L) ⊕ Fin (L + L)) :=
  G.comap f

private lemma permGraph_noCyc {L k : ℕ} (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (f : Fin (L + L) ⊕ Fin (L + L) ≃ Fin (L + L) ⊕ Fin (L + L))
    (hno : ¬ (cycleGraph k ⊑ G)) : ¬ (cycleGraph k ⊑ permGraph G f) := by
  intro ⟨c⟩
  apply hno
  refine ⟨⟨⟨f ∘ c.toHom, ?_⟩, f.injective.comp c.injective⟩⟩
  intro u v huv; exact c.toHom.map_rel huv

private lemma mod_add_sub_cancel {L a r : ℕ} (hL : 0 < L) (ha : a < L) :
    ((a + r) % L + L - r % L) % L = a := by
  have hrm := Nat.mod_lt r hL
  rw [Nat.add_mod a r L]
  rw [Nat.mod_eq_of_lt ha]
  by_cases h : a + r % L < L
  · rw [Nat.mod_eq_of_lt h]
    have h1 : a + r % L + L - r % L = a + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (a + r % L) % L = a + r % L - L :=
      (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1]
    have h2 : a + r % L - L + L - r % L = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private lemma mod_sub_add_cancel {L a r : ℕ} (hL : 0 < L) (ha : a < L) :
    ((a + L - r % L) % L + r) % L = a := by
  have hrm := Nat.mod_lt r hL
  rw [Nat.add_mod _ r L, Nat.mod_mod]
  by_cases h : a + L - r % L < L
  · have h1 : (a + L - r % L) % L = a + L - r % L := Nat.mod_eq_of_lt h
    rw [h1]
    have h2 : a + L - r % L + r % L = a + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (a + L - r % L) % L = a - r % L := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1]
    have h2 : a - r % L + r % L = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private def allFastAux {α : Type*} (fuel : ℕ) (p : α → Bool) (xs : List α) : Bool :=
  match fuel with
  | 0 => xs.all p
  | fuel + 1 =>
    if xs.length ≤ 16 then xs.all p
    else
      let k := xs.length / 2
      allFastAux fuel p (xs.take k) && allFastAux fuel p (xs.drop k)

private lemma allFastAux_eq {α : Type*} (fuel : ℕ) (p : α → Bool) (xs : List α) :
    allFastAux fuel p xs = xs.all p := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ f ih =>
    unfold allFastAux
    split_ifs
    · rfl
    · dsimp only
      rw [ih, ih, ← List.all_append, List.take_append_drop]

/-- Shift `C_1` by `r1` and `C_2` by `r2` (and optionally reflect `C_2` via `rev2`). -/
private def shiftEquiv (L r1 r2 : ℕ) (rev2 : Bool) :
    Fin (L + L) ⊕ Fin (L + L) ≃ Fin (L + L) ⊕ Fin (L + L) := by
  by_cases hL : 0 < L
  · let fwd1 : Fin L → Fin L := fun i => ⟨(i.val + r1) % L, Nat.mod_lt _ hL⟩
    let bwd1 : Fin L → Fin L := fun i => ⟨(i.val + L - r1 % L) % L, Nat.mod_lt _ hL⟩
    let fwd2L : Fin L → Fin L := fun i =>
      if rev2 then ⟨(L + r2 % L - i.val) % L, Nat.mod_lt _ hL⟩
      else ⟨(i.val + r2) % L, Nat.mod_lt _ hL⟩
    let fwd2R : Fin L → Fin L := fun i =>
      if rev2 then ⟨(L + r2 % L - 1 - i.val + L) % L, Nat.mod_lt _ hL⟩
      else ⟨(i.val + r2) % L, Nat.mod_lt _ hL⟩
    -- Actually for rev2 on C_2: map inl i -> inl (r2 - i), inr i -> inr (r2 - 1 - i)?
    -- Check edges: (inl i, inr i) -> (inl (r2 - i), inr (r2 - 1 - i)) which is (inr j, inl (j + 1)) with j = r2 - 1 - i!
    -- And (inr i, inl (i + 1)) -> (inr (r2 - 1 - i), inl (r2 - 1 - i)) which is (inl j, inr j)!
    -- Wait: for E1 edges (inl x on C_1, inr y on C_2), we want y -> (r2 - y) % L on inr!
    -- Check: map inl i -> inl ((r2 + 1 - i) % L) and inr i -> inr ((r2 - i) % L)!
    -- Then (inl i, inr i) -> (inl (r2 + 1 - i), inr (r2 - i)) = (inr j, inl (j + 1)) with j = r2 - i!
    -- And (inr i, inl (i + 1)) -> (inr (r2 - i), inl (r2 - i)) = (inl j, inr j)!
    -- YES!! Both cycle edges are preserved AND inr y maps to inr ((r2 - y) % L)!!
    let mapL : Fin (L + L) → Fin (L + L) := fun p =>
      if hp : p.val < L then ⟨(p.val + r1) % L, by have := Nat.mod_lt (p.val + r1) hL; omega⟩
      else if rev2 then ⟨L + (2 * L + r2 % L + 1 - (p.val - L)) % L,
        by have := Nat.mod_lt (2 * L + r2 % L + 1 - (p.val - L)) hL; omega⟩
      else ⟨L + ((p.val - L) + r2) % L, by have := Nat.mod_lt ((p.val - L) + r2) hL; omega⟩
    let mapR : Fin (L + L) → Fin (L + L) := fun p =>
      if hp : p.val < L then ⟨(p.val + r1) % L, by have := Nat.mod_lt (p.val + r1) hL; omega⟩
      else if rev2 then ⟨L + (2 * L + r2 % L - (p.val - L)) % L,
        by have := Nat.mod_lt (2 * L + r2 % L - (p.val - L)) hL; omega⟩
      else ⟨L + ((p.val - L) + r2) % L, by have := Nat.mod_lt ((p.val - L) + r2) hL; omega⟩
    let invL : Fin (L + L) → Fin (L + L) := fun p =>
      if hp : p.val < L then ⟨(p.val + L - r1 % L) % L, by have := Nat.mod_lt (p.val + L - r1 % L) hL; omega⟩
      else if rev2 then ⟨L + (2 * L + r2 % L + 1 - (p.val - L)) % L,
        by have := Nat.mod_lt (2 * L + r2 % L + 1 - (p.val - L)) hL; omega⟩
      else ⟨L + ((p.val - L) + L - r2 % L) % L, by have := Nat.mod_lt ((p.val - L) + L - r2 % L) hL; omega⟩
    let invR : Fin (L + L) → Fin (L + L) := fun p =>
      if hp : p.val < L then ⟨(p.val + L - r1 % L) % L, by have := Nat.mod_lt (p.val + L - r1 % L) hL; omega⟩
      else if rev2 then ⟨L + (2 * L + r2 % L - (p.val - L)) % L,
        by have := Nat.mod_lt (2 * L + r2 % L - (p.val - L)) hL; omega⟩
      else ⟨L + ((p.val - L) + L - r2 % L) % L, by have := Nat.mod_lt ((p.val - L) + L - r2 % L) hL; omega⟩
    exact Equiv.sumCongr
      ⟨mapL, invL, by
        intro p; apply Fin.ext; dsimp only [mapL, invL]
        by_cases hp : p.val < L
        · have hlt := Nat.mod_lt (p.val + r1) hL
          simp only [hp, ↓reduceDIte, hlt]
          have hrm := Nat.mod_lt r1 hL
          have : ((p.val + r1) % L + L - r1 % L) % L = p.val := mod_add_sub_cancel hL hp
          exact this
        · cases rev2
          · have hlt := Nat.mod_lt (p.val - L + r2) hL
            have hge : ¬ (L + (p.val - L + r2) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, Bool.false_eq_true, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (p.val - L + r2) % L - L = (p.val - L + r2) % L := by omega
            rw [hsub]
            have : ((p.val - L + r2) % L + L - r2 % L) % L = p.val - L :=
              mod_add_sub_cancel hL (by omega)
            omega
          · have hlt := Nat.mod_lt (2 * L + r2 % L + 1 - (p.val - L)) hL
            have hge : ¬ (L + (2 * L + r2 % L + 1 - (p.val - L)) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (2 * L + r2 % L + 1 - (p.val - L)) % L - L =
                (2 * L + r2 % L + 1 - (p.val - L)) % L := by omega
            rw [hsub]
            have hpl : p.val - L < L := by omega
            have : (2 * L + r2 % L + 1 - (2 * L + r2 % L + 1 - (p.val - L)) % L) % L = p.val - L := by
              have := Nat.mod_add_div (2 * L + r2 % L + 1 - (p.val - L)) L
              have h1 : (2 * L + r2 % L + 1 - (2 * L + r2 % L + 1 - (p.val - L)) % L) =
                  (p.val - L) + L * ((2 * L + r2 % L + 1 - (p.val - L)) / L) := by omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpl]
            omega,
       by
        intro p; apply Fin.ext; dsimp only [mapL, invL]
        by_cases hp : p.val < L
        · have hlt := Nat.mod_lt (p.val + L - r1 % L) hL
          simp only [hp, ↓reduceDIte, hlt]
          have hrm := Nat.mod_lt r1 hL
          have : ((p.val + L - r1 % L) % L + r1) % L = p.val := mod_sub_add_cancel hL hp
          exact this
        · cases rev2
          · have hlt := Nat.mod_lt (p.val - L + L - r2 % L) hL
            have hge : ¬ (L + (p.val - L + L - r2 % L) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, Bool.false_eq_true, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (p.val - L + L - r2 % L) % L - L = (p.val - L + L - r2 % L) % L := by omega
            rw [hsub]
            have hpl : p.val - L < L := by omega
            have : ((p.val - L + L - r2 % L) % L + r2) % L = p.val - L :=
              mod_sub_add_cancel hL hpl
            omega
          · have hlt := Nat.mod_lt (2 * L + r2 % L + 1 - (p.val - L)) hL
            have hge : ¬ (L + (2 * L + r2 % L + 1 - (p.val - L)) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (2 * L + r2 % L + 1 - (p.val - L)) % L - L =
                (2 * L + r2 % L + 1 - (p.val - L)) % L := by omega
            rw [hsub]
            have hpl : p.val - L < L := by omega
            have : (2 * L + r2 % L + 1 - (2 * L + r2 % L + 1 - (p.val - L)) % L) % L = p.val - L := by
              have := Nat.mod_add_div (2 * L + r2 % L + 1 - (p.val - L)) L
              have h1 : (2 * L + r2 % L + 1 - (2 * L + r2 % L + 1 - (p.val - L)) % L) =
                  (p.val - L) + L * ((2 * L + r2 % L + 1 - (p.val - L)) / L) := by omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpl]
            omega⟩
      ⟨mapR, invR, by
        intro p; apply Fin.ext; dsimp only [mapR, invR]
        by_cases hp : p.val < L
        · have hlt := Nat.mod_lt (p.val + r1) hL
          simp only [hp, ↓reduceDIte, hlt]
          have hrm := Nat.mod_lt r1 hL
          have : ((p.val + r1) % L + L - r1 % L) % L = p.val := mod_add_sub_cancel hL hp
          exact this
        · cases rev2
          · have hlt := Nat.mod_lt (p.val - L + r2) hL
            have hge : ¬ (L + (p.val - L + r2) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, Bool.false_eq_true, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (p.val - L + r2) % L - L = (p.val - L + r2) % L := by omega
            rw [hsub]
            have hpl : p.val - L < L := by omega
            have : ((p.val - L + r2) % L + L - r2 % L) % L = p.val - L :=
              mod_add_sub_cancel hL hpl
            omega
          · have hlt := Nat.mod_lt (2 * L + r2 % L - (p.val - L)) hL
            have hge : ¬ (L + (2 * L + r2 % L - (p.val - L)) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (2 * L + r2 % L - (p.val - L)) % L - L =
                (2 * L + r2 % L - (p.val - L)) % L := by omega
            rw [hsub]
            have hpl : p.val - L < L := by omega
            have : (2 * L + r2 % L - (2 * L + r2 % L - (p.val - L)) % L) % L = p.val - L := by
              have := Nat.mod_add_div (2 * L + r2 % L - (p.val - L)) L
              have h1 : (2 * L + r2 % L - (2 * L + r2 % L - (p.val - L)) % L) =
                  (p.val - L) + L * ((2 * L + r2 % L - (p.val - L)) / L) := by omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpl]
            omega,
       by
        intro p; apply Fin.ext; dsimp only [mapR, invR]
        by_cases hp : p.val < L
        · have hlt := Nat.mod_lt (p.val + L - r1 % L) hL
          simp only [hp, ↓reduceDIte, hlt]
          have hrm := Nat.mod_lt r1 hL
          have : ((p.val + L - r1 % L) % L + r1) % L = p.val := mod_sub_add_cancel hL hp
          exact this
        · cases rev2
          · have hlt := Nat.mod_lt (p.val - L + L - r2 % L) hL
            have hge : ¬ (L + (p.val - L + L - r2 % L) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, Bool.false_eq_true, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (p.val - L + L - r2 % L) % L - L = (p.val - L + L - r2 % L) % L := by omega
            rw [hsub]
            have hpl : p.val - L < L := by omega
            have : ((p.val - L + L - r2 % L) % L + r2) % L = p.val - L :=
              mod_sub_add_cancel hL hpl
            omega
          · have hlt := Nat.mod_lt (2 * L + r2 % L - (p.val - L)) hL
            have hge : ¬ (L + (2 * L + r2 % L - (p.val - L)) % L < L) := by omega
            simp only [hp, ↓reduceDIte, hge, ↓reduceIte]
            have hrm := Nat.mod_lt r2 hL
            have hsub : L + (2 * L + r2 % L - (p.val - L)) % L - L =
                (2 * L + r2 % L - (p.val - L)) % L := by omega
            rw [hsub]
            have hpl : p.val - L < L := by omega
            have : (2 * L + r2 % L - (2 * L + r2 % L - (p.val - L)) % L) % L = p.val - L := by
              have := Nat.mod_add_div (2 * L + r2 % L - (p.val - L)) L
              have h1 : (2 * L + r2 % L - (2 * L + r2 % L - (p.val - L)) % L) =
                  (p.val - L) + L * ((2 * L + r2 % L - (p.val - L)) / L) := by omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpl]
            omega⟩
  · exact Equiv.refl _

/- ### Part 4: Exact `m = 5` Joint Two-Cycle Bound (`e(C_1) + e(C_2) + e_{12} <= 38`) -/

private def m5KilledWits : List (ℕ × ℕ × List ℕ) :=
  [(0, 1, [0,3,4,5,6,7,8,9,10,11]),
   (0, 4, [0,9,8,7,6,5,4,3,2,1]),
   (1, 2, [2,5,6,7,8,9,10,11,0,1]),
   (1, 5, [2,11,10,9,8,7,6,5,4,3]),
   (2, 3, [4,7,8,9,10,11,0,1,2,3]),
   (2, 0, [4,1,0,11,10,9,8,7,6,5]),
   (3, 4, [6,9,10,11,0,1,2,3,4,5]),
   (3, 1, [6,3,2,1,0,11,10,9,8,7]),
   (4, 5, [8,11,0,1,2,3,4,5,6,7]),
   (4, 2, [8,5,4,3,2,1,0,11,10,9]),
   (5, 0, [10,1,2,3,4,5,6,7,8,9]),
   (5, 3, [10,7,6,5,4,3,2,1,0,11])]

private def m5SurvChords : List (ℕ × ℕ) :=
  [(0,2),(0,3),(1,3),(1,4),(2,4),(2,5),(3,5),(3,0),(4,0),(4,1),(5,1),(5,2)]

private def m5C2Wits : List (ℕ × ℕ × List ℕ) :=
  [(0, 2, [2,7,8,9,10,11,0,5,4,3]),
   (0, 4, [4,9,8,7,6,5,0,1,2,3]),
   (0, 8, [8,1,2,3,4,5,0,11,10,9]),
   (0, 10, [10,3,2,1,0,5,6,7,8,9]),
   (1, 3, [2,9,10,11,0,7,6,5,4,3]),
   (1, 5, [4,11,10,9,8,7,0,1,2,3]),
   (1, 9, [8,3,4,5,6,7,0,11,10,9]),
   (1, 11, [10,5,4,3,2,1,0,7,8,9]),
   (2, 4, [4,9,10,11,0,1,2,7,6,5]),
   (2, 6, [6,11,10,9,8,7,2,3,4,5]),
   (2, 10, [10,3,4,5,6,7,2,1,0,11]),
   (3, 5, [4,11,0,1,2,9,8,7,6,5]),
   (3, 7, [6,1,0,11,10,9,2,3,4,5]),
   (3, 11, [10,5,6,7,8,9,2,1,0,11]),
   (4, 6, [6,11,0,1,2,3,4,9,8,7]),
   (4, 8, [8,1,0,11,10,9,4,5,6,7]),
   (5, 7, [6,1,2,3,4,11,10,9,8,7]),
   (5, 9, [8,3,2,1,0,11,4,5,6,7]),
   (6, 8, [8,1,2,3,4,5,6,11,10,9]),
   (6, 10, [10,3,2,1,0,11,6,7,8,9]),
   (7, 9, [8,3,4,5,6,1,0,11,10,9]),
   (7, 11, [10,5,4,3,2,1,6,7,8,9]),
   (8, 10, [10,3,4,5,6,7,8,1,0,11]),
   (9, 11, [10,5,6,7,8,3,2,1,0,11])]

private def m5Extra3Wits : List (ℕ × List ℕ) :=
  [(585, [8,3,4,5,6,11,0,1,2,9]),
   (1170, [10,3,4,9,8,7,6,1,0,11]),
   (2340, [10,5,6,7,8,1,2,3,4,11])]

private def m5CrossEdges : List (ℕ × ℕ) :=
  [(0,13),(0,15),(0,17),(0,19),(0,21),(0,23),(1,12),(1,14),(1,16),(1,18),(1,20),(1,22),(2,13),(2,15),(2,17),(2,19),(2,21),(2,23),(3,12),(3,14),(3,16),(3,18),(3,20),(3,22),(4,13),(4,15),(4,17),(4,19),(4,21),(4,23),(5,12),(5,14),(5,16),(5,18),(5,20),(5,22),(6,13),(6,15),(6,17),(6,19),(6,21),(6,23),(7,12),(7,14),(7,16),(7,18),(7,20),(7,22),(8,13),(8,15),(8,17),(8,19),(8,21),(8,23),(9,12),(9,14),(9,16),(9,18),(9,20),(9,22),(10,13),(10,15),(10,17),(10,19),(10,21),(10,23),(11,12),(11,14),(11,16),(11,18),(11,20),(11,22)]

private def m5Cliques : List (List ℕ) :=
  [[0,2,4,6,8,10,12,14,16,37,39,41,42,44,46,48,50,52],
   [1,3,5,7,9,11,13,15,17,36,38,40,43,45,47,49,51,53],
   [18,20,22,24,26,28,31,33,35,66,68,70],
   [19,21,23,25,27,29,30,32,34,67,69,71],
   [54,56,58,60,62,64],
   [55,57,59,61,63,65]]

private def m5ClPW0 : List (ℕ × ℕ × List ℕ) := [
  (0, 2, [0, 17, 18, 19, 20, 21, 22, 23, 12, 13]),
  (0, 4, [0, 21, 20, 19, 18, 17, 16, 15, 14, 13]),
  (0, 6, [1, 12, 13, 0, 11, 10, 9, 8, 7, 6]),
  (0, 8, [1, 16, 15, 14, 13, 0, 5, 4, 3, 2]),
  (0, 10, [1, 20, 21, 22, 23, 12, 13, 0, 11, 6]),
  (0, 12, [2, 13, 0, 11, 10, 9, 8, 7, 6, 1]),
  (0, 14, [2, 17, 16, 15, 14, 13, 0, 11, 6, 1]),
  (0, 16, [2, 21, 22, 23, 12, 13, 0, 11, 6, 1]),
  (0, 37, [6, 15, 14, 13, 0, 11, 10, 9, 8, 7]),
  (0, 39, [6, 19, 20, 21, 22, 23, 12, 13, 0, 11]),
  (0, 41, [6, 23, 12, 13, 0, 11, 10, 9, 8, 7]),
  (0, 42, [7, 12, 13, 0, 5, 6, 11, 10, 9, 8]),
  (0, 44, [7, 16, 15, 14, 13, 0, 11, 10, 9, 8]),
  (0, 46, [7, 20, 21, 22, 23, 12, 13, 0, 11, 6]),
  (0, 48, [8, 13, 0, 5, 4, 3, 2, 1, 6, 7]),
  (0, 50, [8, 17, 16, 15, 14, 13, 0, 11, 10, 9]),
  (0, 52, [8, 21, 22, 23, 12, 13, 0, 11, 10, 9]),
  (2, 4, [0, 21, 22, 23, 12, 13, 14, 15, 16, 17]),
  (2, 6, [1, 12, 23, 22, 21, 20, 19, 18, 17, 0]),
  (2, 8, [1, 16, 17, 0, 11, 10, 9, 8, 7, 6]),
  (2, 10, [1, 20, 19, 18, 17, 0, 5, 4, 3, 2]),
  (2, 12, [2, 13, 14, 15, 16, 17, 0, 11, 6, 1]),
  (2, 14, [2, 17, 0, 11, 10, 9, 8, 7, 6, 1]),
  (2, 16, [2, 21, 20, 19, 18, 17, 0, 11, 6, 1]),
  (2, 37, [6, 15, 16, 17, 0, 11, 10, 9, 8, 7]),
  (2, 39, [6, 19, 18, 17, 0, 11, 10, 9, 8, 7]),
  (2, 41, [6, 23, 22, 21, 20, 19, 18, 17, 0, 11]),
  (2, 42, [7, 12, 23, 22, 21, 20, 19, 18, 17, 0]),
  (2, 44, [7, 16, 17, 0, 5, 6, 11, 10, 9, 8]),
  (2, 46, [7, 20, 19, 18, 17, 0, 11, 10, 9, 8]),
  (2, 48, [8, 13, 14, 15, 16, 17, 0, 11, 10, 9]),
  (2, 50, [8, 17, 0, 5, 4, 3, 2, 1, 6, 7]),
  (2, 52, [8, 21, 20, 19, 18, 17, 0, 11, 10, 9]),
  (4, 6, [1, 12, 23, 22, 21, 0, 5, 4, 3, 2]),
  (4, 8, [1, 16, 17, 18, 19, 20, 21, 0, 11, 6]),
  (4, 10, [1, 20, 21, 0, 11, 10, 9, 8, 7, 6]),
  (4, 12, [2, 13, 12, 23, 22, 21, 0, 11, 6, 1]),
  (4, 14, [2, 17, 18, 19, 20, 21, 0, 11, 6, 1]),
  (4, 16, [2, 21, 0, 11, 10, 9, 8, 7, 6, 1]),
  (4, 37, [6, 15, 16, 17, 18, 19, 20, 21, 0, 11]),
  (4, 39, [6, 19, 20, 21, 0, 11, 10, 9, 8, 7]),
  (4, 41, [6, 23, 22, 21, 0, 11, 10, 9, 8, 7]),
  (4, 42, [7, 12, 23, 22, 21, 0, 11, 10, 9, 8]),
  (4, 44, [7, 16, 17, 18, 19, 20, 21, 0, 11, 6]),
  (4, 46, [7, 20, 21, 0, 5, 6, 11, 10, 9, 8]),
  (4, 48, [8, 13, 12, 23, 22, 21, 0, 11, 10, 9]),
  (4, 50, [8, 17, 18, 19, 20, 21, 0, 11, 10, 9]),
  (4, 52, [8, 21, 0, 5, 4, 3, 2, 1, 6, 7]),
  (6, 8, [1, 16, 17, 18, 19, 20, 21, 22, 23, 12]),
  (6, 10, [1, 20, 19, 18, 17, 16, 15, 14, 13, 12]),
  (6, 12, [2, 13, 12, 1, 6, 11, 0, 5, 4, 3]),
  (6, 14, [2, 17, 18, 19, 20, 21, 22, 23, 12, 1]),
  (6, 16, [2, 21, 22, 23, 12, 1, 6, 5, 4, 3]),
  (6, 37, [6, 15, 14, 13, 12, 1, 2, 3, 4, 5]),
  (6, 39, [6, 19, 20, 21, 22, 23, 12, 1, 0, 11]),
  (6, 41, [6, 23, 12, 1, 2, 3, 4, 5, 0, 11]),
  (6, 42, [7, 12, 1, 6, 5, 0, 11, 10, 9, 8]),
  (6, 44, [7, 16, 15, 14, 13, 12, 1, 6, 11, 0]),
  (6, 46, [7, 20, 21, 22, 23, 12, 1, 6, 11, 0])
]
private def m5ClPW1 : List (ℕ × ℕ × List ℕ) := [
  (6, 48, [8, 13, 12, 1, 6, 7, 0, 11, 10, 9]),
  (6, 50, [8, 17, 16, 15, 14, 13, 12, 1, 6, 7]),
  (6, 52, [8, 21, 22, 23, 12, 1, 6, 11, 10, 9]),
  (8, 10, [1, 20, 21, 22, 23, 12, 13, 14, 15, 16]),
  (8, 12, [2, 13, 14, 15, 16, 1, 6, 5, 4, 3]),
  (8, 14, [2, 17, 16, 1, 6, 11, 0, 5, 4, 3]),
  (8, 16, [2, 21, 22, 23, 12, 13, 14, 15, 16, 1]),
  (8, 37, [6, 15, 16, 1, 2, 3, 4, 5, 0, 11]),
  (8, 39, [6, 19, 18, 17, 16, 1, 2, 3, 4, 5]),
  (8, 41, [6, 23, 22, 21, 20, 19, 18, 17, 16, 1]),
  (8, 42, [7, 12, 13, 14, 15, 16, 1, 6, 11, 0]),
  (8, 44, [7, 16, 1, 6, 5, 0, 11, 10, 9, 8]),
  (8, 46, [7, 20, 19, 18, 17, 16, 1, 6, 11, 0]),
  (8, 48, [8, 13, 14, 15, 16, 1, 6, 11, 10, 9]),
  (8, 50, [8, 17, 16, 1, 6, 7, 0, 11, 10, 9]),
  (8, 52, [8, 21, 20, 19, 18, 17, 16, 1, 6, 7]),
  (10, 12, [2, 13, 14, 15, 16, 17, 18, 19, 20, 1]),
  (10, 14, [2, 17, 18, 19, 20, 1, 6, 5, 4, 3]),
  (10, 16, [2, 21, 20, 1, 6, 11, 0, 5, 4, 3]),
  (10, 37, [6, 15, 16, 17, 18, 19, 20, 1, 0, 11]),
  (10, 39, [6, 19, 20, 1, 2, 3, 4, 5, 0, 11]),
  (10, 41, [6, 23, 22, 21, 20, 1, 2, 3, 4, 5]),
  (10, 42, [7, 12, 23, 22, 21, 20, 1, 6, 11, 0]),
  (10, 44, [7, 16, 17, 18, 19, 20, 1, 6, 11, 0]),
  (10, 46, [7, 20, 1, 6, 5, 0, 11, 10, 9, 8]),
  (10, 48, [8, 13, 12, 23, 22, 21, 20, 1, 6, 7]),
  (10, 50, [8, 17, 18, 19, 20, 1, 6, 11, 10, 9]),
  (10, 52, [8, 21, 20, 1, 6, 7, 0, 11, 10, 9]),
  (12, 14, [2, 17, 18, 19, 20, 21, 22, 23, 12, 13]),
  (12, 16, [2, 21, 20, 19, 18, 17, 16, 15, 14, 13]),
  (12, 37, [6, 15, 14, 13, 2, 3, 4, 5, 0, 11]),
  (12, 39, [6, 19, 20, 21, 22, 23, 12, 13, 2, 1]),
  (12, 41, [6, 23, 12, 13, 2, 3, 4, 5, 0, 11]),
  (12, 42, [7, 12, 13, 2, 3, 4, 5, 6, 11, 0]),
  (12, 44, [7, 16, 15, 14, 13, 2, 3, 4, 5, 6]),
  (12, 46, [7, 20, 21, 22, 23, 12, 13, 2, 1, 6]),
  (12, 48, [8, 13, 2, 3, 4, 5, 6, 11, 10, 9]),
  (12, 50, [8, 17, 16, 15, 14, 13, 2, 1, 6, 7]),
  (12, 52, [8, 21, 22, 23, 12, 13, 2, 1, 6, 7]),
  (14, 16, [2, 21, 22, 23, 12, 13, 14, 15, 16, 17]),
  (14, 37, [6, 15, 16, 17, 2, 3, 4, 5, 0, 11]),
  (14, 39, [6, 19, 18, 17, 2, 3, 4, 5, 0, 11]),
  (14, 41, [6, 23, 22, 21, 20, 19, 18, 17, 2, 1]),
  (14, 42, [7, 12, 13, 14, 15, 16, 17, 2, 1, 6]),
  (14, 44, [7, 16, 17, 2, 3, 4, 5, 6, 11, 0]),
  (14, 46, [7, 20, 19, 18, 17, 2, 3, 4, 5, 6]),
  (14, 48, [8, 13, 14, 15, 16, 17, 2, 1, 6, 7]),
  (14, 50, [8, 17, 2, 3, 4, 5, 6, 11, 10, 9]),
  (14, 52, [8, 21, 20, 19, 18, 17, 2, 1, 6, 7]),
  (16, 37, [6, 15, 16, 17, 18, 19, 20, 21, 2, 1]),
  (16, 39, [6, 19, 20, 21, 2, 3, 4, 5, 0, 11]),
  (16, 41, [6, 23, 22, 21, 2, 3, 4, 5, 0, 11]),
  (16, 42, [7, 12, 23, 22, 21, 2, 3, 4, 5, 6]),
  (16, 44, [7, 16, 17, 18, 19, 20, 21, 2, 1, 6]),
  (16, 46, [7, 20, 21, 2, 3, 4, 5, 6, 11, 0]),
  (16, 48, [8, 13, 12, 23, 22, 21, 2, 1, 6, 7]),
  (16, 50, [8, 17, 18, 19, 20, 21, 2, 1, 6, 7]),
  (16, 52, [8, 21, 2, 3, 4, 5, 6, 11, 10, 9]),
  (37, 39, [6, 19, 20, 21, 22, 23, 12, 13, 14, 15])
]
private def m5ClPW2 : List (ℕ × ℕ × List ℕ) := [
  (37, 41, [6, 23, 22, 21, 20, 19, 18, 17, 16, 15]),
  (37, 42, [7, 12, 13, 14, 15, 6, 11, 10, 9, 8]),
  (37, 44, [7, 16, 15, 6, 5, 4, 3, 2, 1, 0]),
  (37, 46, [7, 20, 21, 22, 23, 12, 13, 14, 15, 6]),
  (37, 48, [8, 13, 14, 15, 6, 7, 0, 11, 10, 9]),
  (37, 50, [8, 17, 16, 15, 6, 7, 0, 11, 10, 9]),
  (37, 52, [8, 21, 22, 23, 12, 13, 14, 15, 6, 7]),
  (39, 41, [6, 23, 12, 13, 14, 15, 16, 17, 18, 19]),
  (39, 42, [7, 12, 23, 22, 21, 20, 19, 6, 11, 0]),
  (39, 44, [7, 16, 17, 18, 19, 6, 11, 10, 9, 8]),
  (39, 46, [7, 20, 19, 6, 5, 4, 3, 2, 1, 0]),
  (39, 48, [8, 13, 14, 15, 16, 17, 18, 19, 6, 7]),
  (39, 50, [8, 17, 18, 19, 6, 7, 0, 11, 10, 9]),
  (39, 52, [8, 21, 20, 19, 6, 7, 0, 11, 10, 9]),
  (41, 42, [7, 12, 23, 6, 5, 4, 3, 2, 1, 0]),
  (41, 44, [7, 16, 17, 18, 19, 20, 21, 22, 23, 6]),
  (41, 46, [7, 20, 21, 22, 23, 6, 11, 10, 9, 8]),
  (41, 48, [8, 13, 12, 23, 6, 7, 0, 11, 10, 9]),
  (41, 50, [8, 17, 18, 19, 20, 21, 22, 23, 6, 7]),
  (41, 52, [8, 21, 22, 23, 6, 7, 0, 11, 10, 9]),
  (42, 44, [7, 16, 17, 18, 19, 20, 21, 22, 23, 12]),
  (42, 46, [7, 20, 19, 18, 17, 16, 15, 14, 13, 12]),
  (42, 48, [8, 13, 12, 7, 6, 5, 0, 11, 10, 9]),
  (42, 50, [8, 17, 18, 19, 20, 21, 22, 23, 12, 7]),
  (42, 52, [8, 21, 22, 23, 12, 7, 6, 11, 10, 9]),
  (44, 46, [7, 20, 21, 22, 23, 12, 13, 14, 15, 16]),
  (44, 48, [8, 13, 14, 15, 16, 7, 6, 11, 10, 9]),
  (44, 50, [8, 17, 16, 7, 6, 5, 0, 11, 10, 9]),
  (44, 52, [8, 21, 22, 23, 12, 13, 14, 15, 16, 7]),
  (46, 48, [8, 13, 14, 15, 16, 17, 18, 19, 20, 7]),
  (46, 50, [8, 17, 18, 19, 20, 7, 6, 11, 10, 9]),
  (46, 52, [8, 21, 20, 7, 6, 5, 0, 11, 10, 9]),
  (48, 50, [8, 17, 18, 19, 20, 21, 22, 23, 12, 13]),
  (48, 52, [8, 21, 20, 19, 18, 17, 16, 15, 14, 13]),
  (50, 52, [8, 21, 22, 23, 12, 13, 14, 15, 16, 17]),
  (1, 3, [0, 19, 20, 21, 22, 23, 12, 13, 14, 15]),
  (1, 5, [0, 23, 22, 21, 20, 19, 18, 17, 16, 15]),
  (1, 7, [1, 14, 15, 0, 11, 10, 9, 8, 7, 6]),
  (1, 9, [1, 18, 17, 16, 15, 0, 5, 4, 3, 2]),
  (1, 11, [1, 22, 23, 12, 13, 14, 15, 0, 11, 6]),
  (1, 13, [2, 15, 0, 11, 10, 9, 8, 7, 6, 1]),
  (1, 15, [2, 19, 18, 17, 16, 15, 0, 11, 6, 1]),
  (1, 17, [2, 23, 12, 13, 14, 15, 0, 11, 6, 1]),
  (1, 36, [6, 13, 14, 15, 0, 11, 10, 9, 8, 7]),
  (1, 38, [6, 17, 16, 15, 0, 11, 10, 9, 8, 7]),
  (1, 40, [6, 21, 22, 23, 12, 13, 14, 15, 0, 11]),
  (1, 43, [7, 14, 15, 0, 5, 6, 11, 10, 9, 8]),
  (1, 45, [7, 18, 17, 16, 15, 0, 11, 10, 9, 8]),
  (1, 47, [7, 22, 23, 12, 13, 14, 15, 0, 11, 6]),
  (1, 49, [8, 15, 0, 5, 4, 3, 2, 1, 6, 7]),
  (1, 51, [8, 19, 18, 17, 16, 15, 0, 11, 10, 9]),
  (1, 53, [8, 23, 12, 13, 14, 15, 0, 11, 10, 9]),
  (3, 5, [0, 23, 12, 13, 14, 15, 16, 17, 18, 19]),
  (3, 7, [1, 14, 15, 16, 17, 18, 19, 0, 11, 6]),
  (3, 9, [1, 18, 19, 0, 11, 10, 9, 8, 7, 6]),
  (3, 11, [1, 22, 21, 20, 19, 0, 5, 4, 3, 2]),
  (3, 13, [2, 15, 16, 17, 18, 19, 0, 11, 6, 1]),
  (3, 15, [2, 19, 0, 11, 10, 9, 8, 7, 6, 1]),
  (3, 17, [2, 23, 22, 21, 20, 19, 0, 11, 6, 1])
]
private def m5ClPW3 : List (ℕ × ℕ × List ℕ) := [
  (3, 36, [6, 13, 14, 15, 16, 17, 18, 19, 0, 11]),
  (3, 38, [6, 17, 18, 19, 0, 11, 10, 9, 8, 7]),
  (3, 40, [6, 21, 20, 19, 0, 11, 10, 9, 8, 7]),
  (3, 43, [7, 14, 15, 16, 17, 18, 19, 0, 11, 6]),
  (3, 45, [7, 18, 19, 0, 5, 6, 11, 10, 9, 8]),
  (3, 47, [7, 22, 21, 20, 19, 0, 11, 10, 9, 8]),
  (3, 49, [8, 15, 16, 17, 18, 19, 0, 11, 10, 9]),
  (3, 51, [8, 19, 0, 5, 4, 3, 2, 1, 6, 7]),
  (3, 53, [8, 23, 22, 21, 20, 19, 0, 11, 10, 9]),
  (5, 7, [1, 14, 13, 12, 23, 0, 5, 4, 3, 2]),
  (5, 9, [1, 18, 19, 20, 21, 22, 23, 0, 11, 6]),
  (5, 11, [1, 22, 23, 0, 11, 10, 9, 8, 7, 6]),
  (5, 13, [2, 15, 14, 13, 12, 23, 0, 11, 6, 1]),
  (5, 15, [2, 19, 20, 21, 22, 23, 0, 11, 6, 1]),
  (5, 17, [2, 23, 0, 11, 10, 9, 8, 7, 6, 1]),
  (5, 36, [6, 13, 12, 23, 0, 11, 10, 9, 8, 7]),
  (5, 38, [6, 17, 18, 19, 20, 21, 22, 23, 0, 11]),
  (5, 40, [6, 21, 22, 23, 0, 11, 10, 9, 8, 7]),
  (5, 43, [7, 14, 13, 12, 23, 0, 11, 10, 9, 8]),
  (5, 45, [7, 18, 19, 20, 21, 22, 23, 0, 11, 6]),
  (5, 47, [7, 22, 23, 0, 5, 6, 11, 10, 9, 8]),
  (5, 49, [8, 15, 14, 13, 12, 23, 0, 11, 10, 9]),
  (5, 51, [8, 19, 20, 21, 22, 23, 0, 11, 10, 9]),
  (5, 53, [8, 23, 0, 5, 4, 3, 2, 1, 6, 7]),
  (7, 9, [1, 18, 19, 20, 21, 22, 23, 12, 13, 14]),
  (7, 11, [1, 22, 21, 20, 19, 18, 17, 16, 15, 14]),
  (7, 13, [2, 15, 14, 1, 6, 11, 0, 5, 4, 3]),
  (7, 15, [2, 19, 20, 21, 22, 23, 12, 13, 14, 1]),
  (7, 17, [2, 23, 12, 13, 14, 1, 6, 5, 4, 3]),
  (7, 36, [6, 13, 14, 1, 2, 3, 4, 5, 0, 11]),
  (7, 38, [6, 17, 16, 15, 14, 1, 2, 3, 4, 5]),
  (7, 40, [6, 21, 22, 23, 12, 13, 14, 1, 0, 11]),
  (7, 43, [7, 14, 1, 6, 5, 0, 11, 10, 9, 8]),
  (7, 45, [7, 18, 17, 16, 15, 14, 1, 6, 11, 0]),
  (7, 47, [7, 22, 23, 12, 13, 14, 1, 6, 11, 0]),
  (7, 49, [8, 15, 14, 1, 6, 7, 0, 11, 10, 9]),
  (7, 51, [8, 19, 18, 17, 16, 15, 14, 1, 6, 7]),
  (7, 53, [8, 23, 12, 13, 14, 1, 6, 11, 10, 9]),
  (9, 11, [1, 22, 23, 12, 13, 14, 15, 16, 17, 18]),
  (9, 13, [2, 15, 16, 17, 18, 1, 6, 5, 4, 3]),
  (9, 15, [2, 19, 18, 1, 6, 11, 0, 5, 4, 3]),
  (9, 17, [2, 23, 12, 13, 14, 15, 16, 17, 18, 1]),
  (9, 36, [6, 13, 14, 15, 16, 17, 18, 1, 0, 11]),
  (9, 38, [6, 17, 18, 1, 2, 3, 4, 5, 0, 11]),
  (9, 40, [6, 21, 20, 19, 18, 1, 2, 3, 4, 5]),
  (9, 43, [7, 14, 15, 16, 17, 18, 1, 6, 11, 0]),
  (9, 45, [7, 18, 1, 6, 5, 0, 11, 10, 9, 8]),
  (9, 47, [7, 22, 21, 20, 19, 18, 1, 6, 11, 0]),
  (9, 49, [8, 15, 16, 17, 18, 1, 6, 11, 10, 9]),
  (9, 51, [8, 19, 18, 1, 6, 7, 0, 11, 10, 9]),
  (9, 53, [8, 23, 22, 21, 20, 19, 18, 1, 6, 7]),
  (11, 13, [2, 15, 16, 17, 18, 19, 20, 21, 22, 1]),
  (11, 15, [2, 19, 20, 21, 22, 1, 6, 5, 4, 3]),
  (11, 17, [2, 23, 22, 1, 6, 11, 0, 5, 4, 3]),
  (11, 36, [6, 13, 12, 23, 22, 1, 2, 3, 4, 5]),
  (11, 38, [6, 17, 18, 19, 20, 21, 22, 1, 0, 11]),
  (11, 40, [6, 21, 22, 1, 2, 3, 4, 5, 0, 11]),
  (11, 43, [7, 14, 13, 12, 23, 22, 1, 6, 11, 0]),
  (11, 45, [7, 18, 19, 20, 21, 22, 1, 6, 11, 0])
]
private def m5ClPW4 : List (ℕ × ℕ × List ℕ) := [
  (11, 47, [7, 22, 1, 6, 5, 0, 11, 10, 9, 8]),
  (11, 49, [8, 15, 14, 13, 12, 23, 22, 1, 6, 7]),
  (11, 51, [8, 19, 20, 21, 22, 1, 6, 11, 10, 9]),
  (11, 53, [8, 23, 22, 1, 6, 7, 0, 11, 10, 9]),
  (13, 15, [2, 19, 20, 21, 22, 23, 12, 13, 14, 15]),
  (13, 17, [2, 23, 22, 21, 20, 19, 18, 17, 16, 15]),
  (13, 36, [6, 13, 14, 15, 2, 3, 4, 5, 0, 11]),
  (13, 38, [6, 17, 16, 15, 2, 3, 4, 5, 0, 11]),
  (13, 40, [6, 21, 22, 23, 12, 13, 14, 15, 2, 1]),
  (13, 43, [7, 14, 15, 2, 3, 4, 5, 6, 11, 0]),
  (13, 45, [7, 18, 17, 16, 15, 2, 3, 4, 5, 6]),
  (13, 47, [7, 22, 23, 12, 13, 14, 15, 2, 1, 6]),
  (13, 49, [8, 15, 2, 3, 4, 5, 6, 11, 10, 9]),
  (13, 51, [8, 19, 18, 17, 16, 15, 2, 1, 6, 7]),
  (13, 53, [8, 23, 12, 13, 14, 15, 2, 1, 6, 7]),
  (15, 17, [2, 23, 12, 13, 14, 15, 16, 17, 18, 19]),
  (15, 36, [6, 13, 14, 15, 16, 17, 18, 19, 2, 1]),
  (15, 38, [6, 17, 18, 19, 2, 3, 4, 5, 0, 11]),
  (15, 40, [6, 21, 20, 19, 2, 3, 4, 5, 0, 11]),
  (15, 43, [7, 14, 15, 16, 17, 18, 19, 2, 1, 6]),
  (15, 45, [7, 18, 19, 2, 3, 4, 5, 6, 11, 0]),
  (15, 47, [7, 22, 21, 20, 19, 2, 3, 4, 5, 6]),
  (15, 49, [8, 15, 16, 17, 18, 19, 2, 1, 6, 7]),
  (15, 51, [8, 19, 2, 3, 4, 5, 6, 11, 10, 9]),
  (15, 53, [8, 23, 22, 21, 20, 19, 2, 1, 6, 7]),
  (17, 36, [6, 13, 12, 23, 2, 3, 4, 5, 0, 11]),
  (17, 38, [6, 17, 18, 19, 20, 21, 22, 23, 2, 1]),
  (17, 40, [6, 21, 22, 23, 2, 3, 4, 5, 0, 11]),
  (17, 43, [7, 14, 13, 12, 23, 2, 3, 4, 5, 6]),
  (17, 45, [7, 18, 19, 20, 21, 22, 23, 2, 1, 6]),
  (17, 47, [7, 22, 23, 2, 3, 4, 5, 6, 11, 0]),
  (17, 49, [8, 15, 14, 13, 12, 23, 2, 1, 6, 7]),
  (17, 51, [8, 19, 20, 21, 22, 23, 2, 1, 6, 7]),
  (17, 53, [8, 23, 2, 3, 4, 5, 6, 11, 10, 9]),
  (36, 38, [6, 17, 18, 19, 20, 21, 22, 23, 12, 13]),
  (36, 40, [6, 21, 20, 19, 18, 17, 16, 15, 14, 13]),
  (36, 43, [7, 14, 13, 6, 5, 4, 3, 2, 1, 0]),
  (36, 45, [7, 18, 19, 20, 21, 22, 23, 12, 13, 6]),
  (36, 47, [7, 22, 23, 12, 13, 6, 11, 10, 9, 8]),
  (36, 49, [8, 15, 14, 13, 6, 7, 0, 11, 10, 9]),
  (36, 51, [8, 19, 20, 21, 22, 23, 12, 13, 6, 7]),
  (36, 53, [8, 23, 12, 13, 6, 7, 0, 11, 10, 9]),
  (38, 40, [6, 21, 22, 23, 12, 13, 14, 15, 16, 17]),
  (38, 43, [7, 14, 15, 16, 17, 6, 11, 10, 9, 8]),
  (38, 45, [7, 18, 17, 6, 5, 4, 3, 2, 1, 0]),
  (38, 47, [7, 22, 23, 12, 13, 14, 15, 16, 17, 6]),
  (38, 49, [8, 15, 16, 17, 6, 7, 0, 11, 10, 9]),
  (38, 51, [8, 19, 18, 17, 6, 7, 0, 11, 10, 9]),
  (38, 53, [8, 23, 22, 21, 20, 19, 18, 17, 6, 7]),
  (40, 43, [7, 14, 15, 16, 17, 18, 19, 20, 21, 6]),
  (40, 45, [7, 18, 19, 20, 21, 6, 11, 10, 9, 8]),
  (40, 47, [7, 22, 21, 6, 5, 4, 3, 2, 1, 0]),
  (40, 49, [8, 15, 16, 17, 18, 19, 20, 21, 6, 7]),
  (40, 51, [8, 19, 20, 21, 6, 7, 0, 11, 10, 9]),
  (40, 53, [8, 23, 22, 21, 6, 7, 0, 11, 10, 9]),
  (43, 45, [7, 18, 19, 20, 21, 22, 23, 12, 13, 14]),
  (43, 47, [7, 22, 21, 20, 19, 18, 17, 16, 15, 14]),
  (43, 49, [8, 15, 14, 7, 6, 5, 0, 11, 10, 9]),
  (43, 51, [8, 19, 20, 21, 22, 23, 12, 13, 14, 7])
]
private def m5ClPW5 : List (ℕ × ℕ × List ℕ) := [
  (43, 53, [8, 23, 12, 13, 14, 7, 6, 11, 10, 9]),
  (45, 47, [7, 22, 23, 12, 13, 14, 15, 16, 17, 18]),
  (45, 49, [8, 15, 16, 17, 18, 7, 6, 11, 10, 9]),
  (45, 51, [8, 19, 18, 7, 6, 5, 0, 11, 10, 9]),
  (45, 53, [8, 23, 12, 13, 14, 15, 16, 17, 18, 7]),
  (47, 49, [8, 15, 16, 17, 18, 19, 20, 21, 22, 7]),
  (47, 51, [8, 19, 20, 21, 22, 7, 6, 11, 10, 9]),
  (47, 53, [8, 23, 22, 7, 6, 5, 0, 11, 10, 9]),
  (49, 51, [8, 19, 20, 21, 22, 23, 12, 13, 14, 15]),
  (49, 53, [8, 23, 22, 21, 20, 19, 18, 17, 16, 15]),
  (51, 53, [8, 23, 12, 13, 14, 15, 16, 17, 18, 19]),
  (18, 20, [3, 16, 17, 18, 19, 20, 21, 22, 23, 12]),
  (18, 22, [3, 20, 19, 18, 17, 16, 15, 14, 13, 12]),
  (18, 24, [4, 13, 12, 3, 2, 1, 6, 11, 0, 5]),
  (18, 26, [4, 17, 18, 19, 20, 21, 22, 23, 12, 3]),
  (18, 28, [4, 21, 22, 23, 12, 3, 2, 1, 6, 5]),
  (18, 31, [5, 14, 13, 12, 3, 2, 1, 6, 11, 0]),
  (18, 33, [5, 18, 19, 20, 21, 22, 23, 12, 3, 4]),
  (18, 35, [5, 22, 23, 12, 3, 2, 1, 6, 11, 0]),
  (18, 66, [11, 12, 3, 4, 5, 6, 7, 8, 9, 10]),
  (18, 68, [11, 16, 15, 14, 13, 12, 3, 4, 5, 6]),
  (18, 70, [11, 20, 21, 22, 23, 12, 3, 4, 5, 6]),
  (20, 22, [3, 20, 21, 22, 23, 12, 13, 14, 15, 16]),
  (20, 24, [4, 13, 14, 15, 16, 3, 2, 1, 6, 5]),
  (20, 26, [4, 17, 16, 3, 2, 1, 6, 11, 0, 5]),
  (20, 28, [4, 21, 22, 23, 12, 13, 14, 15, 16, 3]),
  (20, 31, [5, 14, 15, 16, 3, 2, 1, 6, 11, 0]),
  (20, 33, [5, 18, 17, 16, 3, 2, 1, 6, 11, 0]),
  (20, 35, [5, 22, 23, 12, 13, 14, 15, 16, 3, 4]),
  (20, 66, [11, 12, 13, 14, 15, 16, 3, 4, 5, 6]),
  (20, 68, [11, 16, 3, 4, 5, 6, 7, 8, 9, 10]),
  (20, 70, [11, 20, 19, 18, 17, 16, 3, 4, 5, 6]),
  (22, 24, [4, 13, 14, 15, 16, 17, 18, 19, 20, 3]),
  (22, 26, [4, 17, 18, 19, 20, 3, 2, 1, 6, 5]),
  (22, 28, [4, 21, 20, 3, 2, 1, 6, 11, 0, 5]),
  (22, 31, [5, 14, 15, 16, 17, 18, 19, 20, 3, 4]),
  (22, 33, [5, 18, 19, 20, 3, 2, 1, 6, 11, 0]),
  (22, 35, [5, 22, 21, 20, 3, 2, 1, 6, 11, 0]),
  (22, 66, [11, 12, 23, 22, 21, 20, 3, 4, 5, 6]),
  (22, 68, [11, 16, 17, 18, 19, 20, 3, 4, 5, 6]),
  (22, 70, [11, 20, 3, 4, 5, 6, 7, 8, 9, 10]),
  (24, 26, [4, 17, 18, 19, 20, 21, 22, 23, 12, 13]),
  (24, 28, [4, 21, 20, 19, 18, 17, 16, 15, 14, 13]),
  (24, 31, [5, 14, 13, 4, 3, 2, 1, 6, 11, 0]),
  (24, 33, [5, 18, 19, 20, 21, 22, 23, 12, 13, 4]),
  (24, 35, [5, 22, 23, 12, 13, 4, 3, 2, 1, 6]),
  (24, 66, [11, 12, 13, 4, 5, 6, 7, 8, 9, 10]),
  (24, 68, [11, 16, 15, 14, 13, 4, 5, 6, 7, 0]),
  (24, 70, [11, 20, 21, 22, 23, 12, 13, 4, 5, 6]),
  (26, 28, [4, 21, 22, 23, 12, 13, 14, 15, 16, 17]),
  (26, 31, [5, 14, 15, 16, 17, 4, 3, 2, 1, 6]),
  (26, 33, [5, 18, 17, 4, 3, 2, 1, 6, 11, 0]),
  (26, 35, [5, 22, 23, 12, 13, 14, 15, 16, 17, 4]),
  (26, 66, [11, 12, 13, 14, 15, 16, 17, 4, 5, 6]),
  (26, 68, [11, 16, 17, 4, 5, 6, 7, 8, 9, 10]),
  (26, 70, [11, 20, 19, 18, 17, 4, 5, 6, 7, 0]),
  (28, 31, [5, 14, 15, 16, 17, 18, 19, 20, 21, 4]),
  (28, 33, [5, 18, 19, 20, 21, 4, 3, 2, 1, 6]),
  (28, 35, [5, 22, 21, 4, 3, 2, 1, 6, 11, 0])
]
private def m5ClPW6 : List (ℕ × ℕ × List ℕ) := [
  (28, 66, [11, 12, 23, 22, 21, 4, 5, 6, 7, 0]),
  (28, 68, [11, 16, 17, 18, 19, 20, 21, 4, 5, 6]),
  (28, 70, [11, 20, 21, 4, 5, 6, 7, 8, 9, 10]),
  (31, 33, [5, 18, 19, 20, 21, 22, 23, 12, 13, 14]),
  (31, 35, [5, 22, 21, 20, 19, 18, 17, 16, 15, 14]),
  (31, 66, [11, 12, 13, 14, 5, 6, 7, 8, 9, 10]),
  (31, 68, [11, 16, 15, 14, 5, 6, 7, 8, 9, 10]),
  (31, 70, [11, 20, 21, 22, 23, 12, 13, 14, 5, 6]),
  (33, 35, [5, 22, 23, 12, 13, 14, 15, 16, 17, 18]),
  (33, 66, [11, 12, 23, 22, 21, 20, 19, 18, 5, 6]),
  (33, 68, [11, 16, 17, 18, 5, 6, 7, 8, 9, 10]),
  (33, 70, [11, 20, 19, 18, 5, 6, 7, 8, 9, 10]),
  (35, 66, [11, 12, 23, 22, 5, 6, 7, 8, 9, 10]),
  (35, 68, [11, 16, 17, 18, 19, 20, 21, 22, 5, 6]),
  (35, 70, [11, 20, 21, 22, 5, 6, 7, 8, 9, 10]),
  (66, 68, [11, 16, 17, 18, 19, 20, 21, 22, 23, 12]),
  (66, 70, [11, 20, 19, 18, 17, 16, 15, 14, 13, 12]),
  (68, 70, [11, 20, 21, 22, 23, 12, 13, 14, 15, 16]),
  (19, 21, [3, 18, 19, 20, 21, 22, 23, 12, 13, 14]),
  (19, 23, [3, 22, 21, 20, 19, 18, 17, 16, 15, 14]),
  (19, 25, [4, 15, 14, 3, 2, 1, 6, 11, 0, 5]),
  (19, 27, [4, 19, 20, 21, 22, 23, 12, 13, 14, 3]),
  (19, 29, [4, 23, 12, 13, 14, 3, 2, 1, 6, 5]),
  (19, 30, [5, 12, 13, 14, 3, 2, 1, 6, 11, 0]),
  (19, 32, [5, 16, 15, 14, 3, 2, 1, 6, 11, 0]),
  (19, 34, [5, 20, 21, 22, 23, 12, 13, 14, 3, 4]),
  (19, 67, [11, 14, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19, 69, [11, 18, 17, 16, 15, 14, 3, 4, 5, 6]),
  (19, 71, [11, 22, 23, 12, 13, 14, 3, 4, 5, 6]),
  (21, 23, [3, 22, 23, 12, 13, 14, 15, 16, 17, 18]),
  (21, 25, [4, 15, 16, 17, 18, 3, 2, 1, 6, 5]),
  (21, 27, [4, 19, 18, 3, 2, 1, 6, 11, 0, 5]),
  (21, 29, [4, 23, 12, 13, 14, 15, 16, 17, 18, 3]),
  (21, 30, [5, 12, 23, 22, 21, 20, 19, 18, 3, 4]),
  (21, 32, [5, 16, 17, 18, 3, 2, 1, 6, 11, 0]),
  (21, 34, [5, 20, 19, 18, 3, 2, 1, 6, 11, 0]),
  (21, 67, [11, 14, 15, 16, 17, 18, 3, 4, 5, 6]),
  (21, 69, [11, 18, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, 71, [11, 22, 21, 20, 19, 18, 3, 4, 5, 6]),
  (23, 25, [4, 15, 16, 17, 18, 19, 20, 21, 22, 3]),
  (23, 27, [4, 19, 20, 21, 22, 3, 2, 1, 6, 5]),
  (23, 29, [4, 23, 22, 3, 2, 1, 6, 11, 0, 5]),
  (23, 30, [5, 12, 23, 22, 3, 2, 1, 6, 11, 0]),
  (23, 32, [5, 16, 17, 18, 19, 20, 21, 22, 3, 4]),
  (23, 34, [5, 20, 21, 22, 3, 2, 1, 6, 11, 0]),
  (23, 67, [11, 14, 13, 12, 23, 22, 3, 4, 5, 6]),
  (23, 69, [11, 18, 19, 20, 21, 22, 3, 4, 5, 6]),
  (23, 71, [11, 22, 3, 4, 5, 6, 7, 8, 9, 10]),
  (25, 27, [4, 19, 20, 21, 22, 23, 12, 13, 14, 15]),
  (25, 29, [4, 23, 22, 21, 20, 19, 18, 17, 16, 15]),
  (25, 30, [5, 12, 13, 14, 15, 4, 3, 2, 1, 6]),
  (25, 32, [5, 16, 15, 4, 3, 2, 1, 6, 11, 0]),
  (25, 34, [5, 20, 21, 22, 23, 12, 13, 14, 15, 4]),
  (25, 67, [11, 14, 15, 4, 5, 6, 7, 8, 9, 10]),
  (25, 69, [11, 18, 17, 16, 15, 4, 5, 6, 7, 0]),
  (25, 71, [11, 22, 23, 12, 13, 14, 15, 4, 5, 6]),
  (27, 29, [4, 23, 12, 13, 14, 15, 16, 17, 18, 19]),
  (27, 30, [5, 12, 13, 14, 15, 16, 17, 18, 19, 4]),
  (27, 32, [5, 16, 17, 18, 19, 4, 3, 2, 1, 6])
]
private def m5ClPW7 : List (ℕ × ℕ × List ℕ) := [
  (27, 34, [5, 20, 19, 4, 3, 2, 1, 6, 11, 0]),
  (27, 67, [11, 14, 15, 16, 17, 18, 19, 4, 5, 6]),
  (27, 69, [11, 18, 19, 4, 5, 6, 7, 8, 9, 10]),
  (27, 71, [11, 22, 21, 20, 19, 4, 5, 6, 7, 0]),
  (29, 30, [5, 12, 23, 4, 3, 2, 1, 6, 11, 0]),
  (29, 32, [5, 16, 17, 18, 19, 20, 21, 22, 23, 4]),
  (29, 34, [5, 20, 21, 22, 23, 4, 3, 2, 1, 6]),
  (29, 67, [11, 14, 13, 12, 23, 4, 5, 6, 7, 0]),
  (29, 69, [11, 18, 19, 20, 21, 22, 23, 4, 5, 6]),
  (29, 71, [11, 22, 23, 4, 5, 6, 7, 8, 9, 10]),
  (30, 32, [5, 16, 17, 18, 19, 20, 21, 22, 23, 12]),
  (30, 34, [5, 20, 19, 18, 17, 16, 15, 14, 13, 12]),
  (30, 67, [11, 14, 13, 12, 5, 6, 7, 8, 9, 10]),
  (30, 69, [11, 18, 19, 20, 21, 22, 23, 12, 5, 6]),
  (30, 71, [11, 22, 23, 12, 5, 6, 7, 8, 9, 10]),
  (32, 34, [5, 20, 21, 22, 23, 12, 13, 14, 15, 16]),
  (32, 67, [11, 14, 15, 16, 5, 6, 7, 8, 9, 10]),
  (32, 69, [11, 18, 17, 16, 5, 6, 7, 8, 9, 10]),
  (32, 71, [11, 22, 23, 12, 13, 14, 15, 16, 5, 6]),
  (34, 67, [11, 14, 15, 16, 17, 18, 19, 20, 5, 6]),
  (34, 69, [11, 18, 19, 20, 5, 6, 7, 8, 9, 10]),
  (34, 71, [11, 22, 21, 20, 5, 6, 7, 8, 9, 10]),
  (67, 69, [11, 18, 19, 20, 21, 22, 23, 12, 13, 14]),
  (67, 71, [11, 22, 21, 20, 19, 18, 17, 16, 15, 14]),
  (69, 71, [11, 22, 23, 12, 13, 14, 15, 16, 17, 18]),
  (54, 56, [9, 16, 17, 18, 19, 20, 21, 22, 23, 12]),
  (54, 58, [9, 20, 19, 18, 17, 16, 15, 14, 13, 12]),
  (54, 60, [10, 13, 12, 9, 8, 7, 6, 5, 0, 11]),
  (54, 62, [10, 17, 18, 19, 20, 21, 22, 23, 12, 9]),
  (54, 64, [10, 21, 22, 23, 12, 9, 8, 7, 6, 11]),
  (56, 58, [9, 20, 21, 22, 23, 12, 13, 14, 15, 16]),
  (56, 60, [10, 13, 14, 15, 16, 9, 8, 7, 6, 11]),
  (56, 62, [10, 17, 16, 9, 8, 7, 6, 5, 0, 11]),
  (56, 64, [10, 21, 22, 23, 12, 13, 14, 15, 16, 9]),
  (58, 60, [10, 13, 14, 15, 16, 17, 18, 19, 20, 9]),
  (58, 62, [10, 17, 18, 19, 20, 9, 8, 7, 6, 11]),
  (58, 64, [10, 21, 20, 9, 8, 7, 6, 5, 0, 11]),
  (60, 62, [10, 17, 18, 19, 20, 21, 22, 23, 12, 13]),
  (60, 64, [10, 21, 20, 19, 18, 17, 16, 15, 14, 13]),
  (62, 64, [10, 21, 22, 23, 12, 13, 14, 15, 16, 17]),
  (55, 57, [9, 18, 19, 20, 21, 22, 23, 12, 13, 14]),
  (55, 59, [9, 22, 21, 20, 19, 18, 17, 16, 15, 14]),
  (55, 61, [10, 15, 14, 9, 8, 7, 6, 5, 0, 11]),
  (55, 63, [10, 19, 20, 21, 22, 23, 12, 13, 14, 9]),
  (55, 65, [10, 23, 12, 13, 14, 9, 8, 7, 6, 11]),
  (57, 59, [9, 22, 23, 12, 13, 14, 15, 16, 17, 18]),
  (57, 61, [10, 15, 16, 17, 18, 9, 8, 7, 6, 11]),
  (57, 63, [10, 19, 18, 9, 8, 7, 6, 5, 0, 11]),
  (57, 65, [10, 23, 12, 13, 14, 15, 16, 17, 18, 9]),
  (59, 61, [10, 15, 16, 17, 18, 19, 20, 21, 22, 9]),
  (59, 63, [10, 19, 20, 21, 22, 9, 8, 7, 6, 11]),
  (59, 65, [10, 23, 22, 9, 8, 7, 6, 5, 0, 11]),
  (61, 63, [10, 19, 20, 21, 22, 23, 12, 13, 14, 15]),
  (61, 65, [10, 23, 22, 21, 20, 19, 18, 17, 16, 15]),
  (63, 65, [10, 23, 12, 13, 14, 15, 16, 17, 18, 19])
]
private def m5ClPWChunks : List (List (ℕ × ℕ × List ℕ)) := [m5ClPW0, m5ClPW1, m5ClPW2, m5ClPW3, m5ClPW4, m5ClPW5, m5ClPW6, m5ClPW7]
private def m5ClPairWits : List (ℕ × ℕ × List ℕ) := m5ClPWChunks.flatten

private def forb2Wits6 : List (ℕ × ℕ × List ℕ) :=
  [(0, 2, [0,19,20,21,22,23,24,25,26,27,14,15]),
   (0, 5, [0,25,24,23,22,21,20,19,18,17,16,15]),
   (1, 3, [2,21,22,23,24,25,26,27,14,15,0,1]),
   (1, 4, [2,23,22,21,20,19,18,17,16,15,0,1]),
   (2, 0, [4,15,0,13,12,11,10,9,8,7,6,5]),
   (2, 3, [4,21,20,19,18,17,16,15,0,1,2,3]),
   (2, 4, [4,23,24,25,26,27,14,15,0,1,2,3]),
   (3, 1, [6,17,16,15,0,13,12,11,10,9,8,7]),
   (3, 2, [6,19,18,17,16,15,0,1,2,3,4,5]),
   (3, 5, [6,25,26,27,14,15,0,1,2,3,4,5]),
   (3, 6, [6,27,14,15,0,13,12,11,10,9,8,7]),
   (4, 1, [8,17,16,15,0,1,2,3,4,5,6,7]),
   (4, 2, [8,19,18,17,16,15,0,13,12,11,10,9]),
   (4, 5, [8,25,26,27,14,15,0,13,12,11,10,9]),
   (4, 6, [8,27,14,15,0,1,2,3,4,5,6,7]),
   (5, 0, [10,15,0,1,2,3,4,5,6,7,8,9]),
   (5, 3, [10,21,20,19,18,17,16,15,0,13,12,11]),
   (5, 4, [10,23,24,25,26,27,14,15,0,13,12,11]),
   (6, 3, [12,21,22,23,24,25,26,27,14,15,0,13]),
   (6, 4, [12,23,22,21,20,19,18,17,16,15,0,13])]

private def forb2Wits7 : List (ℕ × ℕ × List ℕ) :=
  [(0, 2, [0,21,22,23,24,25,26,27,28,29,30,31,16,17]),
   (0, 6, [0,29,28,27,26,25,24,23,22,21,20,19,18,17]),
   (1, 3, [2,23,24,25,26,27,28,29,30,31,16,17,0,1]),
   (1, 5, [2,27,26,25,24,23,22,21,20,19,18,17,0,1]),
   (2, 0, [4,17,0,15,14,13,12,11,10,9,8,7,6,5]),
   (2, 4, [4,25,26,27,28,29,30,31,16,17,0,1,2,3]),
   (3, 1, [6,19,18,17,0,15,14,13,12,11,10,9,8,7]),
   (3, 3, [6,23,22,21,20,19,18,17,0,1,2,3,4,5]),
   (3, 5, [6,27,28,29,30,31,16,17,0,1,2,3,4,5]),
   (3, 7, [6,31,16,17,0,15,14,13,12,11,10,9,8,7]),
   (4, 2, [8,21,20,19,18,17,0,15,14,13,12,11,10,9]),
   (4, 6, [8,29,30,31,16,17,0,15,14,13,12,11,10,9]),
   (5, 1, [10,19,18,17,0,1,2,3,4,5,6,7,8,9]),
   (5, 3, [10,23,22,21,20,19,18,17,0,15,14,13,12,11]),
   (5, 5, [10,27,28,29,30,31,16,17,0,15,14,13,12,11]),
   (5, 7, [10,31,16,17,0,1,2,3,4,5,6,7,8,9]),
   (6, 0, [12,17,0,1,2,3,4,5,6,7,8,9,10,11]),
   (6, 4, [12,25,26,27,28,29,30,31,16,17,0,15,14,13]),
   (7, 3, [14,23,24,25,26,27,28,29,30,31,16,17,0,15]),
   (7, 5, [14,27,26,25,24,23,22,21,20,19,18,17,0,15])]

private def forb2Wits8 : List (ℕ × ℕ × List ℕ) :=
  [(0, 2, [0,23,24,25,26,27,28,29,30,31,32,33,34,35,18,19]),
   (0, 7, [0,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19]),
   (1, 3, [2,25,26,27,28,29,30,31,32,33,34,35,18,19,0,1]),
   (1, 6, [2,31,30,29,28,27,26,25,24,23,22,21,20,19,0,1]),
   (2, 0, [4,19,0,17,16,15,14,13,12,11,10,9,8,7,6,5]),
   (2, 4, [4,27,28,29,30,31,32,33,34,35,18,19,0,1,2,3]),
   (2, 5, [4,29,28,27,26,25,24,23,22,21,20,19,0,1,2,3]),
   (3, 1, [6,21,20,19,0,17,16,15,14,13,12,11,10,9,8,7]),
   (3, 4, [6,27,26,25,24,23,22,21,20,19,0,1,2,3,4,5]),
   (3, 5, [6,29,30,31,32,33,34,35,18,19,0,1,2,3,4,5]),
   (3, 8, [6,35,18,19,0,17,16,15,14,13,12,11,10,9,8,7]),
   (4, 2, [8,23,22,21,20,19,0,17,16,15,14,13,12,11,10,9]),
   (4, 3, [8,25,24,23,22,21,20,19,0,1,2,3,4,5,6,7]),
   (4, 6, [8,31,32,33,34,35,18,19,0,1,2,3,4,5,6,7]),
   (4, 7, [8,33,34,35,18,19,0,17,16,15,14,13,12,11,10,9]),
   (5, 2, [10,23,22,21,20,19,0,1,2,3,4,5,6,7,8,9]),
   (5, 3, [10,25,24,23,22,21,20,19,0,17,16,15,14,13,12,11]),
   (5, 6, [10,31,32,33,34,35,18,19,0,17,16,15,14,13,12,11]),
   (5, 7, [10,33,34,35,18,19,0,1,2,3,4,5,6,7,8,9]),
   (6, 1, [12,21,20,19,0,1,2,3,4,5,6,7,8,9,10,11]),
   (6, 4, [12,27,26,25,24,23,22,21,20,19,0,17,16,15,14,13]),
   (6, 5, [12,29,30,31,32,33,34,35,18,19,0,17,16,15,14,13]),
   (6, 8, [12,35,18,19,0,1,2,3,4,5,6,7,8,9,10,11]),
   (7, 0, [14,19,0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
   (7, 4, [14,27,28,29,30,31,32,33,34,35,18,19,0,17,16,15]),
   (7, 5, [14,29,28,27,26,25,24,23,22,21,20,19,0,17,16,15]),
   (8, 3, [16,25,26,27,28,29,30,31,32,33,34,35,18,19,0,17]),
   (8, 6, [16,31,30,29,28,27,26,25,24,23,22,21,20,19,0,17])]

/- ### Part 5: Universal `E1CertTree` Engine for `m in {6, 7, 8}` (`|E1| <= 7, 8, 11`) -/

private inductive CT where
  | sz : CT
  | cl : List (List ℕ) → CT
  | kl : List (ℕ × List ℕ) → CT → CT
  | br : ℕ → CT → CT → CT

private def pts_m6g1 : List (ℕ × ℕ) := [(0,4),(1,0),(1,1),(1,2),(1,6),(2,2),(2,6),(3,4),(4,4),(5,2),(5,6),(6,0),(6,1),(6,2),(6,6)]
private def cwits_m6g1 : List (ℕ × ℕ × List ℕ) :=
  []
private def adj_m6g1 : List ℕ := [6150,3721,5777,24898,24868,6160,6152,24582,6168,16390,8198,8547,16741,3224,4760]
private def ct_m6g1 : CT := CT.br 1 (CT.br 2 (CT.br 5 (CT.kl [(14,[12,27,14,15,2,3,4,19,18,17,0,13])] (CT.br 6 (CT.kl [(13,[12,19,18,17,2,3,4,27,14,15,0,13])] (CT.sz)) (CT.sz))) (CT.br 6 (CT.kl [(13,[12,19,18,17,2,3,4,27,14,15,0,13])] (CT.sz)) (CT.sz))) (CT.br 4 (CT.sz) (CT.br 12 (CT.sz) (CT.br 5 (CT.kl [(14,[12,27,14,15,2,3,4,19,18,17,0,13])] (CT.sz)) (CT.sz))))) (CT.br 2 (CT.br 3 (CT.sz) (CT.br 11 (CT.sz) (CT.br 5 (CT.br 6 (CT.kl [(13,[12,19,18,17,2,3,4,27,14,15,0,13])] (CT.sz)) (CT.sz)) (CT.sz)))) (CT.br 11 (CT.br 12 (CT.br 3 (CT.kl [(10,[10,27,14,15,0,1,2,19,18,17,12,11])] (CT.br 4 (CT.kl [(9,[10,19,18,17,0,1,2,27,14,15,12,11])] (CT.sz)) (CT.sz))) (CT.br 4 (CT.kl [(9,[10,19,18,17,0,1,2,27,14,15,12,11])] (CT.sz)) (CT.sz))) (CT.br 14 (CT.sz) (CT.br 3 (CT.br 4 (CT.kl [(9,[10,19,18,17,0,1,2,27,14,15,12,11]),(10,[10,27,2,19,18,17,16,15,0,13,12,11])] (CT.sz)) (CT.sz)) (CT.sz)))) (CT.br 12 (CT.br 13 (CT.sz) (CT.br 3 (CT.kl [(10,[10,27,14,15,0,1,2,19,18,17,12,11])] (CT.sz)) (CT.sz))) (CT.br 0 (CT.br 7 (CT.kl [(3,[2,19,18,17,16,15,0,23,6,5,4,3]),(4,[2,27,14,15,16,17,0,23,6,5,4,3]),(9,[10,19,18,17,16,15,0,23,6,7,8,9]),(10,[10,27,14,15,16,17,0,23,6,7,8,9])] (CT.sz)) (CT.br 8 (CT.kl [(5,[4,19,18,17,16,15,0,23,8,7,6,5]),(6,[4,27,14,15,16,17,0,23,8,7,6,5]),(13,[12,19,18,17,16,15,0,23,8,9,10,11]),(14,[12,27,14,15,16,17,0,23,8,9,10,11])] (CT.sz)) (CT.cl [[3,6],[4,5],[9,14],[10,13]]))) (CT.br 3 (CT.cl [[4,5],[7],[9],[10]]) (CT.br 4 (CT.sz) (CT.br 7 (CT.br 8 (CT.br 5 (CT.br 6 (CT.kl [(9,[10,19,4,27,26,25,24,23,6,7,8,9]),(10,[10,27,4,19,20,21,22,23,6,7,8,9])] (CT.sz)) (CT.sz)) (CT.sz)) (CT.sz)) (CT.cl [[5],[6],[8],[9,14],[10,13]]))))))))

private def pts_m6g3 : List (ℕ × ℕ) := [(0,4),(0,6),(1,1),(1,2),(1,5),(2,1),(2,2),(2,5),(3,0),(3,3),(4,0),(4,3),(5,1),(5,2),(5,5),(6,1),(6,2),(6,5)]
private def cwits_m6g3 : List (ℕ × ℕ × List ℕ) :=
  [(2, 4, [2,25,26,27,14,15,0,21,20,19,18,17]),
   (2, 8, [6,15,0,21,20,19,18,17,2,3,4,5]),
   (3, 4, [2,25,24,23,22,21,0,15,16,17,18,19]),
   (3, 9, [6,21,0,15,16,17,18,19,2,3,4,5]),
   (4, 8, [6,15,0,21,22,23,24,25,2,3,4,5]),
   (4, 9, [6,21,0,15,14,27,26,25,2,3,4,5]),
   (5, 7, [4,25,26,27,14,15,0,21,20,19,18,17]),
   (5, 10, [8,15,0,21,20,19,18,17,4,5,6,7]),
   (6, 7, [4,25,24,23,22,21,0,15,16,17,18,19]),
   (6, 11, [8,21,0,15,16,17,18,19,4,5,6,7]),
   (7, 10, [8,15,0,21,22,23,24,25,4,5,6,7]),
   (7, 11, [8,21,0,15,14,27,26,25,4,5,6,7]),
   (8, 12, [10,17,18,19,20,21,0,15,6,7,8,9]),
   (8, 14, [10,25,24,23,22,21,0,15,6,7,8,9]),
   (9, 13, [10,19,18,17,16,15,0,21,6,7,8,9]),
   (9, 14, [10,25,26,27,14,15,0,21,6,7,8,9]),
   (10, 15, [12,17,18,19,20,21,0,15,8,9,10,11]),
   (10, 17, [12,25,24,23,22,21,0,15,8,9,10,11]),
   (11, 16, [12,19,18,17,16,15,0,21,8,9,10,11]),
   (11, 17, [12,25,26,27,14,15,0,21,8,9,10,11]),
   (12, 14, [10,25,26,27,14,15,0,21,20,19,18,17]),
   (13, 14, [10,25,24,23,22,21,0,15,16,17,18,19]),
   (15, 17, [12,25,26,27,14,15,0,21,20,19,18,17]),
   (16, 17, [12,25,24,23,22,21,0,15,16,17,18,19])]
private def adj_m6g3 : List ℕ := [39462,75081,175505,204434,233324,74897,39058,3180,251926,255001,164542,197085,147785,148006,111360,149333,150330,114460]
private def ct_m6g3 : CT := CT.br 8 (CT.cl [[0,5],[3,7,10],[6],[9,13]]) (CT.br 9 (CT.cl [[1,6],[2,7,11],[5],[12]]) (CT.br 10 (CT.cl [[0,11],[6,12],[13,14],[16]]) (CT.br 11 (CT.cl [[1,13],[5],[12,14],[15]]) (CT.br 0 (CT.cl [[3,4,16,17],[6,7],[13,14]]) (CT.cl [[1,3,16],[2,4,15,17],[5,7],[6,12],[13,14]])))))

private def pts_m7g1 : List (ℕ × ℕ) := [(0,4),(0,5),(1,0),(1,1),(1,2),(1,7),(2,2),(2,3),(2,6),(2,7),(4,0),(4,1),(4,4),(4,5),(6,2),(6,3),(6,6),(6,7),(7,0),(7,1),(7,2),(7,7)]
private def cwits_m7g1 : List (ℕ × ℕ × List ℕ) :=
  []
private def adj_m7g1 : List ℕ := [2621480,1310740,436370,611617,1223174,2184265,2621472,1310724,2621448,1310736,2621480,1310740,2621480,1310740,2097192,262164,524328,1048596,1092230,2168137,404114,546145]
private def ct_m7g1 : CT := CT.br 2 (CT.br 3 (CT.sz) (CT.br 5 (CT.sz) (CT.br 19 (CT.sz) (CT.br 0 (CT.kl [(9,[4,31,30,29,28,27,26,25,0,19,18,17,2,3])] (CT.br 10 (CT.kl [(6,[4,21,22,23,24,25,0,19,18,17,8,7,6,5]),(8,[4,29,28,27,26,25,0,19,18,17,8,7,6,5]),(14,[12,21,22,23,24,25,0,19,18,17,8,9,10,11]),(16,[12,29,28,27,26,25,0,19,18,17,8,9,10,11]),(20,[14,21,22,23,24,25,0,17,8,9,10,11,12,13])] (CT.sz)) (CT.br 12 (CT.kl [(6,[4,21,20,19,18,17,2,1,0,25,8,7,6,5]),(8,[4,29,30,31,16,17,18,19,0,25,8,7,6,5]),(14,[12,21,20,19,18,17,2,1,0,25,8,9,10,11]),(16,[12,29,30,31,16,17,18,19,0,25,8,9,10,11]),(20,[14,21,20,19,18,17,0,25,8,9,10,11,12,13])] (CT.sz)) (CT.br 6 (CT.kl [(8,[4,29,30,31,16,17,18,19,0,25,24,23,22,21])] (CT.sz)) (CT.sz))))) (CT.br 10 (CT.kl [(20,[14,21,20,19,0,1,2,17,8,9,10,11,12,13])] (CT.br 12 (CT.kl [(6,[4,21,22,23,24,25,8,17,18,19,0,1,2,3]),(8,[4,29,28,27,26,25,8,17,18,19,0,1,2,3]),(9,[4,31,30,29,28,27,26,25,8,17,0,1,2,3]),(14,[12,21,22,23,24,25,8,17,18,19,0,15,14,13]),(16,[12,29,28,27,26,25,8,17,18,19,0,15,14,13])] (CT.sz)) (CT.br 6 (CT.kl [(14,[12,21,4,5,6,7,8,17,18,19,0,15,14,13])] (CT.sz)) (CT.sz)))) (CT.br 21 (CT.sz) (CT.br 9 (CT.kl [(16,[12,29,30,31,4,3,2,17,18,19,0,15,14,13])] (CT.sz)) (CT.br 6 (CT.br 8 (CT.kl [(14,[12,21,4,29,30,31,16,17,18,19,0,15,14,13]),(16,[12,29,4,21,20,19,18,17,2,1,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz))))))))) (CT.br 3 (CT.br 4 (CT.sz) (CT.br 18 (CT.sz) (CT.br 1 (CT.kl [(6,[4,21,22,23,24,25,26,27,0,17,18,19,2,3])] (CT.br 11 (CT.kl [(7,[4,23,24,25,26,27,0,17,18,19,8,7,6,5]),(9,[4,31,30,29,28,27,0,17,18,19,8,7,6,5]),(15,[12,23,24,25,26,27,0,17,18,19,8,9,10,11]),(17,[12,31,30,29,28,27,0,17,18,19,8,9,10,11]),(21,[14,31,30,29,28,27,0,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 13 (CT.kl [(7,[4,23,22,21,20,19,18,17,0,27,8,7,6,5]),(9,[4,31,16,17,18,19,2,1,0,27,8,7,6,5]),(15,[12,23,22,21,20,19,18,17,0,27,8,9,10,11]),(17,[12,31,16,17,18,19,2,1,0,27,8,9,10,11]),(21,[14,31,16,17,18,19,0,27,8,9,10,11,12,13])] (CT.sz)) (CT.br 7 (CT.kl [(9,[4,31,30,29,28,27,0,17,18,19,20,21,22,23])] (CT.sz)) (CT.sz))))) (CT.br 11 (CT.kl [(21,[14,31,16,17,0,1,2,19,8,9,10,11,12,13])] (CT.br 13 (CT.kl [(6,[4,21,22,23,24,25,26,27,8,19,0,1,2,3]),(7,[4,23,24,25,26,27,8,19,18,17,0,1,2,3]),(9,[4,31,30,29,28,27,8,19,18,17,0,1,2,3]),(15,[12,23,24,25,26,27,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,28,27,8,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 6 (CT.kl [(15,[12,23,22,21,4,5,6,7,8,19,0,15,14,13])] (CT.sz)) (CT.sz)))) (CT.br 20 (CT.sz) (CT.br 6 (CT.kl [(15,[12,23,22,21,4,3,2,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 7 (CT.br 9 (CT.kl [(15,[12,23,4,31,16,17,18,19,2,1,0,15,14,13]),(17,[12,31,4,23,22,21,20,19,18,17,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz)))))))) (CT.br 18 (CT.br 19 (CT.sz) (CT.br 21 (CT.sz) (CT.br 0 (CT.kl [(17,[12,31,30,29,28,27,26,25,0,19,18,17,14,13])] (CT.br 10 (CT.kl [(4,[2,21,22,23,24,25,0,17,8,7,6,5,4,3]),(6,[4,21,22,23,24,25,0,19,18,17,8,7,6,5]),(8,[4,29,28,27,26,25,0,19,18,17,8,7,6,5]),(14,[12,21,22,23,24,25,0,19,18,17,8,9,10,11]),(16,[12,29,28,27,26,25,0,19,18,17,8,9,10,11])] (CT.sz)) (CT.br 12 (CT.kl [(4,[2,21,20,19,18,17,0,25,8,7,6,5,4,3]),(6,[4,21,20,19,18,17,14,15,0,25,8,7,6,5]),(8,[4,29,30,31,16,17,18,19,0,25,8,7,6,5]),(14,[12,21,20,19,18,17,14,15,0,25,8,9,10,11]),(16,[12,29,30,31,16,17,18,19,0,25,8,9,10,11])] (CT.sz)) (CT.br 4 (CT.kl [(8,[4,29,30,31,16,17,14,15,0,19,20,21,2,3])] (CT.sz)) (CT.sz))))) (CT.br 10 (CT.kl [(4,[2,21,20,19,0,15,14,17,8,7,6,5,4,3])] (CT.br 12 (CT.kl [(6,[4,21,22,23,24,25,8,17,18,19,0,1,2,3]),(8,[4,29,28,27,26,25,8,17,18,19,0,1,2,3]),(14,[12,21,22,23,24,25,8,17,18,19,0,15,14,13]),(16,[12,29,28,27,26,25,8,17,18,19,0,15,14,13]),(17,[12,31,30,29,28,27,26,25,8,17,0,15,14,13])] (CT.sz)) (CT.br 6 (CT.kl [(14,[12,21,4,5,6,7,8,17,18,19,0,15,14,13])] (CT.sz)) (CT.sz)))) (CT.br 5 (CT.sz) (CT.br 4 (CT.kl [(8,[4,29,30,31,16,17,14,15,0,19,20,21,2,3])] (CT.sz)) (CT.br 6 (CT.br 8 (CT.kl [(14,[12,21,4,29,30,31,16,17,18,19,0,15,14,13]),(17,[12,31,30,29,4,21,20,19,18,17,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz)))))))) (CT.br 19 (CT.br 20 (CT.sz) (CT.br 1 (CT.kl [(14,[12,21,22,23,24,25,26,27,0,17,18,19,14,13])] (CT.br 11 (CT.kl [(5,[2,31,30,29,28,27,0,19,8,7,6,5,4,3]),(7,[4,23,24,25,26,27,0,17,18,19,8,7,6,5]),(9,[4,31,30,29,28,27,0,17,18,19,8,7,6,5]),(15,[12,23,24,25,26,27,0,17,18,19,8,9,10,11]),(17,[12,31,30,29,28,27,0,17,18,19,8,9,10,11])] (CT.sz)) (CT.br 13 (CT.kl [(5,[2,31,16,17,18,19,0,27,8,7,6,5,4,3]),(7,[4,23,22,21,20,19,18,17,0,27,8,7,6,5]),(9,[4,31,16,17,18,19,14,15,0,27,8,7,6,5]),(15,[12,23,22,21,20,19,18,17,0,27,8,9,10,11]),(17,[12,31,16,17,18,19,14,15,0,27,8,9,10,11])] (CT.sz)) (CT.br 5 (CT.kl [(7,[4,23,24,25,26,27,0,19,18,17,16,31,2,3])] (CT.sz)) (CT.sz))))) (CT.br 11 (CT.kl [(5,[2,31,16,17,0,15,14,19,8,7,6,5,4,3])] (CT.br 13 (CT.kl [(7,[4,23,24,25,26,27,8,19,18,17,0,1,2,3]),(9,[4,31,30,29,28,27,8,19,18,17,0,1,2,3]),(14,[12,21,22,23,24,25,26,27,8,19,0,15,14,13]),(15,[12,23,24,25,26,27,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,28,27,8,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 7 (CT.kl [(14,[12,21,22,23,4,5,6,7,8,19,0,15,14,13]),(15,[12,23,4,5,6,7,8,19,18,17,0,15,14,13])] (CT.sz)) (CT.sz)))) (CT.br 4 (CT.sz) (CT.br 5 (CT.kl [(7,[4,23,22,21,20,19,14,15,0,17,16,31,2,3])] (CT.sz)) (CT.br 7 (CT.kl [(14,[12,21,22,23,4,3,2,1,0,17,18,19,14,13])] (CT.sz)) (CT.sz))))))) (CT.br 0 (CT.br 1 (CT.br 10 (CT.kl [(6,[4,21,22,23,24,25,26,27,0,17,8,7,6,5]),(7,[4,23,24,25,26,27,0,19,18,17,8,7,6,5]),(8,[4,29,28,27,26,25,0,19,18,17,8,7,6,5]),(9,[4,31,30,29,28,27,26,25,0,17,8,7,6,5]),(14,[12,21,22,23,24,25,26,27,0,17,8,9,10,11]),(15,[12,23,24,25,26,27,0,19,18,17,8,9,10,11]),(16,[12,29,28,27,26,25,0,19,18,17,8,9,10,11]),(17,[12,31,30,29,28,27,26,25,0,17,8,9,10,11])] (CT.sz)) (CT.br 11 (CT.kl [(6,[4,21,22,23,24,25,26,27,0,19,8,7,6,5]),(7,[4,23,24,25,26,27,0,17,18,19,8,7,6,5]),(8,[4,29,28,27,26,25,0,17,18,19,8,7,6,5]),(9,[4,31,30,29,28,27,26,25,0,19,8,7,6,5]),(14,[12,21,22,23,24,25,26,27,0,19,8,9,10,11]),(15,[12,23,24,25,26,27,0,17,18,19,8,9,10,11]),(16,[12,29,28,27,26,25,0,17,18,19,8,9,10,11]),(17,[12,31,30,29,28,27,26,25,0,19,8,9,10,11])] (CT.sz)) (CT.br 12 (CT.kl [(6,[4,21,20,19,18,17,0,27,26,25,8,7,6,5]),(7,[4,23,22,21,20,19,18,17,0,25,8,7,6,5]),(8,[4,29,30,31,16,17,18,19,0,25,8,7,6,5]),(9,[4,31,16,17,18,19,0,27,26,25,8,7,6,5]),(14,[12,21,20,19,18,17,0,27,26,25,8,9,10,11]),(15,[12,23,22,21,20,19,18,17,0,25,8,9,10,11]),(16,[12,29,30,31,16,17,18,19,0,25,8,9,10,11]),(17,[12,31,16,17,18,19,0,27,26,25,8,9,10,11])] (CT.sz)) (CT.br 13 (CT.kl [(6,[4,21,20,19,18,17,0,25,26,27,8,7,6,5]),(7,[4,23,22,21,20,19,18,17,0,27,8,7,6,5]),(8,[4,29,30,31,16,17,18,19,0,27,8,7,6,5]),(9,[4,31,16,17,18,19,0,25,26,27,8,7,6,5]),(14,[12,21,20,19,18,17,0,25,26,27,8,9,10,11]),(15,[12,23,22,21,20,19,18,17,0,27,8,9,10,11]),(16,[12,29,30,31,16,17,18,19,0,27,8,9,10,11]),(17,[12,31,16,17,18,19,0,25,26,27,8,9,10,11])] (CT.sz)) (CT.br 6 (CT.kl [(8,[4,29,30,31,16,17,18,19,0,25,24,23,22,21]),(9,[4,31,30,29,28,27,26,25,0,17,18,19,20,21])] (CT.br 7 (CT.br 14 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,25,24,23,22,21]),(17,[12,31,30,29,28,27,26,25,0,17,18,19,20,21])] (CT.sz)) (CT.br 15 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,27,26,25,24,23]),(17,[12,31,30,29,28,27,26,25,0,19,20,21,22,23])] (CT.sz)) (CT.sz))) (CT.br 14 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,25,24,23,22,21]),(17,[12,31,30,29,28,27,26,25,0,17,18,19,20,21])] (CT.sz)) (CT.sz)))) (CT.br 7 (CT.kl [(8,[4,29,30,31,16,17,18,19,0,27,26,25,24,23]),(9,[4,31,30,29,28,27,26,25,0,19,20,21,22,23])] (CT.br 15 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,27,26,25,24,23]),(17,[12,31,30,29,28,27,26,25,0,19,20,21,22,23])] (CT.sz)) (CT.sz))) (CT.br 8 (CT.br 9 (CT.br 16 (CT.kl [(14,[12,21,22,23,24,25,26,27,0,17,16,31,30,29]),(15,[12,23,24,25,26,27,0,19,18,17,16,31,30,29])] (CT.sz)) (CT.br 17 (CT.kl [(14,[12,21,22,23,24,25,26,27,0,19,18,17,16,31]),(15,[12,23,24,25,26,27,0,1,2,3,4,29,30,31])] (CT.sz)) (CT.sz))) (CT.br 16 (CT.kl [(14,[12,21,22,23,24,25,26,27,0,17,16,31,30,29]),(15,[12,23,24,25,26,27,0,19,18,17,16,31,30,29])] (CT.sz)) (CT.sz))) (CT.br 9 (CT.br 17 (CT.kl [(14,[12,21,22,23,24,25,26,27,0,19,18,17,16,31]),(15,[12,23,22,21,20,19,18,17,0,27,28,29,30,31])] (CT.sz)) (CT.sz)) (CT.sz))))))))) (CT.br 11 (CT.kl [(6,[4,21,22,23,24,25,0,17,18,19,8,7,6,5]),(8,[4,29,28,27,26,25,0,17,18,19,8,7,6,5]),(9,[4,31,30,29,28,27,26,25,0,19,8,7,6,5]),(14,[12,21,22,23,24,25,0,17,18,19,8,9,10,11]),(16,[12,29,28,27,26,25,0,17,18,19,8,9,10,11]),(17,[12,31,30,29,28,27,26,25,0,19,8,9,10,11])] (CT.br 10 (CT.br 12 (CT.kl [(7,[4,23,22,21,20,19,18,17,8,25,0,1,2,3]),(15,[12,23,22,21,20,19,18,17,8,25,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 10 (CT.kl [(4,[2,21,22,23,24,25,0,17,8,7,6,5,4,3]),(6,[4,21,22,23,24,25,0,19,18,17,8,7,6,5]),(8,[4,29,28,27,26,25,0,19,18,17,8,7,6,5]),(9,[4,31,30,29,28,27,26,25,0,17,8,7,6,5]),(14,[12,21,22,23,24,25,0,19,18,17,8,9,10,11]),(16,[12,29,28,27,26,25,0,19,18,17,8,9,10,11]),(17,[12,31,30,29,28,27,26,25,0,17,8,9,10,11]),(20,[14,21,22,23,24,25,0,17,8,9,10,11,12,13])] (CT.sz)) (CT.br 12 (CT.kl [(4,[2,21,20,19,18,17,0,25,8,7,6,5,4,3]),(7,[4,23,22,21,20,19,18,17,0,25,8,7,6,5]),(8,[4,29,30,31,16,17,18,19,0,25,8,7,6,5]),(15,[12,23,22,21,20,19,18,17,0,25,8,9,10,11]),(16,[12,29,30,31,16,17,18,19,0,25,8,9,10,11]),(20,[14,21,20,19,18,17,0,25,8,9,10,11,12,13])] (CT.br 13 (CT.kl [(6,[4,21,20,19,18,17,0,25,26,27,8,7,6,5]),(9,[4,31,16,17,18,19,0,25,26,27,8,7,6,5]),(14,[12,21,20,19,18,17,0,25,26,27,8,9,10,11]),(17,[12,31,16,17,18,19,0,25,26,27,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.br 4 (CT.kl [(8,[4,29,30,31,16,17,0,25,24,23,22,21,2,3])] (CT.sz)) (CT.br 20 (CT.kl [(16,[12,29,30,31,16,17,0,25,24,23,22,21,14,13])] (CT.sz)) (CT.br 6 (CT.kl [(8,[4,29,30,31,16,17,18,19,0,25,24,23,22,21]),(9,[4,31,30,29,28,27,26,25,0,17,18,19,20,21]),(13,[8,27,26,25,0,17,18,19,20,21,4,5,6,7])] (CT.br 7 (CT.br 14 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,25,24,23,22,21]),(17,[12,31,30,29,28,27,26,25,0,17,18,19,20,21])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 7 (CT.kl [(8,[4,29,28,27,26,25,0,17,18,19,20,21,22,23]),(9,[4,31,30,29,28,27,26,25,0,19,20,21,22,23]),(13,[8,27,26,25,0,19,20,21,22,23,4,5,6,7])] (CT.sz)) (CT.br 8 (CT.kl [(13,[8,27,26,25,0,17,16,31,30,29,4,5,6,7])] (CT.br 9 (CT.br 16 (CT.kl [(14,[12,21,22,23,24,25,0,19,18,17,16,31,30,29]),(15,[12,23,22,21,20,19,18,17,0,25,26,27,28,29])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 9 (CT.kl [(13,[8,27,26,25,0,19,18,17,16,31,4,5,6,7])] (CT.sz)) (CT.sz))))))))))) (CT.br 1 (CT.br 10 (CT.kl [(6,[4,21,22,23,24,25,26,27,0,17,8,7,6,5]),(7,[4,23,24,25,26,27,0,19,18,17,8,7,6,5]),(9,[4,31,30,29,28,27,0,19,18,17,8,7,6,5]),(14,[12,21,22,23,24,25,26,27,0,17,8,9,10,11]),(15,[12,23,24,25,26,27,0,19,18,17,8,9,10,11]),(17,[12,31,30,29,28,27,0,19,18,17,8,9,10,11])] (CT.br 11 (CT.br 13 (CT.kl [(8,[4,29,30,31,16,17,18,19,8,27,0,1,2,3]),(16,[12,29,30,31,16,17,18,19,8,27,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 11 (CT.kl [(5,[2,31,30,29,28,27,0,19,8,7,6,5,4,3]),(6,[4,21,22,23,24,25,26,27,0,19,8,7,6,5]),(7,[4,23,24,25,26,27,0,17,18,19,8,7,6,5]),(9,[4,31,30,29,28,27,0,17,18,19,8,7,6,5]),(14,[12,21,22,23,24,25,26,27,0,19,8,9,10,11]),(15,[12,23,24,25,26,27,0,17,18,19,8,9,10,11]),(17,[12,31,30,29,28,27,0,17,18,19,8,9,10,11]),(21,[14,31,30,29,28,27,0,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 13 (CT.kl [(5,[2,31,16,17,18,19,0,27,8,7,6,5,4,3]),(7,[4,23,22,21,20,19,18,17,0,27,8,7,6,5]),(8,[4,29,30,31,16,17,18,19,0,27,8,7,6,5]),(15,[12,23,22,21,20,19,18,17,0,27,8,9,10,11]),(16,[12,29,30,31,16,17,18,19,0,27,8,9,10,11]),(21,[14,31,16,17,18,19,0,27,8,9,10,11,12,13])] (CT.br 12 (CT.kl [(6,[4,21,20,19,18,17,0,27,26,25,8,7,6,5]),(9,[4,31,16,17,18,19,0,27,26,25,8,7,6,5]),(14,[12,21,20,19,18,17,0,27,26,25,8,9,10,11]),(17,[12,31,16,17,18,19,0,27,26,25,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.br 5 (CT.kl [(7,[4,23,24,25,26,27,0,19,18,17,16,31,2,3])] (CT.sz)) (CT.br 21 (CT.kl [(15,[12,23,24,25,26,27,0,19,18,17,16,31,14,13])] (CT.sz)) (CT.br 6 (CT.kl [(8,[4,29,30,31,16,17,0,27,26,25,24,23,22,21]),(9,[4,31,16,17,18,19,0,27,26,25,24,23,22,21]),(12,[8,25,26,27,0,17,18,19,20,21,4,5,6,7])] (CT.br 7 (CT.br 14 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,1,2,3,4,21]),(17,[12,31,30,29,28,27,0,1,2,3,4,23,22,21])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 7 (CT.kl [(8,[4,29,30,31,16,17,18,19,0,27,26,25,24,23]),(9,[4,31,30,29,28,27,0,17,18,19,20,21,22,23]),(12,[8,25,26,27,0,19,20,21,22,23,4,5,6,7])] (CT.sz)) (CT.br 8 (CT.kl [(12,[8,25,26,27,0,17,16,31,30,29,4,5,6,7])] (CT.br 9 (CT.br 16 (CT.kl [(14,[12,21,22,23,24,25,26,27,0,17,16,31,30,29]),(15,[12,23,24,25,26,27,0,19,18,17,16,31,30,29])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 9 (CT.kl [(12,[8,25,26,27,0,19,18,17,16,31,4,5,6,7])] (CT.sz)) (CT.sz)))))))))) (CT.br 10 (CT.br 11 (CT.br 12 (CT.kl [(6,[4,21,22,23,24,25,8,19,18,17,0,1,2,3]),(8,[4,29,28,27,26,25,8,19,18,17,0,1,2,3]),(9,[4,31,30,29,28,27,26,25,8,19,0,1,2,3]),(14,[12,21,22,23,24,25,8,19,18,17,0,15,14,13]),(16,[12,29,28,27,26,25,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,28,27,26,25,8,19,0,15,14,13])] (CT.sz)) (CT.br 13 (CT.kl [(6,[4,21,22,23,24,25,26,27,8,19,0,1,2,3]),(7,[4,23,24,25,26,27,8,19,18,17,0,1,2,3]),(9,[4,31,30,29,28,27,8,19,18,17,0,1,2,3]),(14,[12,21,22,23,24,25,26,27,8,19,0,15,14,13]),(15,[12,23,24,25,26,27,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,28,27,8,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 6 (CT.kl [(14,[12,21,4,5,6,7,8,19,18,17,0,15,14,13]),(15,[12,23,22,21,4,5,6,7,8,19,0,15,14,13])] (CT.br 7 (CT.br 8 (CT.kl [(16,[12,29,4,23,22,21,20,19,18,17,8,9,10,11]),(17,[12,31,30,29,4,23,22,21,20,19,8,9,10,11])] (CT.sz)) (CT.br 9 (CT.kl [(16,[12,29,30,31,4,23,22,21,20,19,8,9,10,11]),(17,[12,31,4,23,22,21,20,19,18,17,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.br 8 (CT.kl [(16,[12,29,4,5,6,7,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,4,21,20,19,18,17,8,9,10,11])] (CT.sz)) (CT.sz)))) (CT.br 7 (CT.kl [(14,[12,21,22,23,4,5,6,7,8,19,0,15,14,13]),(15,[12,23,4,5,6,7,8,19,18,17,0,15,14,13])] (CT.br 8 (CT.kl [(16,[12,29,4,23,22,21,20,19,18,17,8,9,10,11]),(17,[12,31,30,29,4,23,22,21,20,19,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.br 8 (CT.kl [(16,[12,29,4,5,6,7,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,4,5,6,7,8,19,0,15,14,13])] (CT.sz)) (CT.br 9 (CT.kl [(16,[12,29,30,31,4,5,6,7,8,19,0,15,14,13]),(17,[12,31,4,5,6,7,8,19,18,17,0,15,14,13])] (CT.sz)) (CT.sz))))))) (CT.br 13 (CT.kl [(6,[4,21,22,23,24,25,26,27,8,17,0,1,2,3]),(7,[4,23,24,25,26,27,8,17,18,19,0,1,2,3]),(9,[4,31,30,29,28,27,8,17,18,19,0,1,2,3]),(14,[12,21,22,23,24,25,26,27,8,17,0,15,14,13]),(15,[12,23,24,25,26,27,8,17,18,19,0,15,14,13]),(17,[12,31,30,29,28,27,8,17,18,19,0,15,14,13])] (CT.sz)) (CT.br 12 (CT.kl [(6,[4,21,22,23,24,25,8,17,18,19,0,1,2,3]),(8,[4,29,28,27,26,25,8,17,18,19,0,1,2,3]),(9,[4,31,30,29,28,27,26,25,8,17,0,1,2,3]),(14,[12,21,22,23,24,25,8,17,18,19,0,15,14,13]),(16,[12,29,28,27,26,25,8,17,18,19,0,15,14,13]),(17,[12,31,30,29,28,27,26,25,8,17,0,15,14,13])] (CT.sz)) (CT.br 4 (CT.kl [(7,[4,23,22,21,2,1,0,19,18,17,8,7,6,5]),(14,[12,21,2,3,4,5,6,7,8,17,0,15,14,13])] (CT.sz)) (CT.br 20 (CT.kl [(6,[4,21,14,13,12,11,10,9,8,17,0,1,2,3]),(15,[12,23,22,21,14,15,0,19,18,17,8,9,10,11])] (CT.sz)) (CT.br 6 (CT.kl [(14,[12,21,4,5,6,7,8,17,18,19,0,15,14,13]),(15,[12,23,22,21,4,5,6,7,8,17,0,15,14,13])] (CT.br 7 (CT.br 8 (CT.kl [(16,[12,29,4,23,22,21,20,19,18,17,8,9,10,11]),(17,[12,31,30,29,4,23,22,21,20,19,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 7 (CT.kl [(14,[12,21,22,23,4,5,6,7,8,17,0,15,14,13]),(15,[12,23,4,5,6,7,8,17,18,19,0,15,14,13])] (CT.sz)) (CT.br 8 (CT.kl [(16,[12,29,4,5,6,7,8,17,18,19,0,15,14,13]),(17,[12,31,30,29,4,5,6,7,8,17,0,15,14,13])] (CT.sz)) (CT.sz))))))))) (CT.br 11 (CT.br 12 (CT.kl [(6,[4,21,22,23,24,25,8,19,18,17,0,1,2,3]),(8,[4,29,28,27,26,25,8,19,18,17,0,1,2,3]),(9,[4,31,30,29,28,27,26,25,8,19,0,1,2,3]),(14,[12,21,22,23,24,25,8,19,18,17,0,15,14,13]),(16,[12,29,28,27,26,25,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,28,27,26,25,8,19,0,15,14,13])] (CT.sz)) (CT.br 13 (CT.kl [(6,[4,21,22,23,24,25,26,27,8,19,0,1,2,3]),(7,[4,23,24,25,26,27,8,19,18,17,0,1,2,3]),(9,[4,31,30,29,28,27,8,19,18,17,0,1,2,3]),(14,[12,21,22,23,24,25,26,27,8,19,0,15,14,13]),(15,[12,23,24,25,26,27,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,28,27,8,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 5 (CT.kl [(8,[4,29,30,31,2,1,0,17,18,19,8,7,6,5]),(17,[12,31,2,3,4,5,6,7,8,19,0,15,14,13])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,31,14,13,12,11,10,9,8,19,0,1,2,3]),(16,[12,29,30,31,14,15,0,17,18,19,8,9,10,11])] (CT.sz)) (CT.br 6 (CT.kl [(14,[12,21,4,5,6,7,8,19,18,17,0,15,14,13]),(15,[12,23,22,21,4,5,6,7,8,19,0,15,14,13])] (CT.br 7 (CT.br 8 (CT.kl [(16,[12,29,4,23,22,21,20,19,18,17,0,15,14,13]),(17,[12,31,30,29,4,23,22,21,20,19,8,9,10,11])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 7 (CT.kl [(14,[12,21,22,23,4,5,6,7,8,19,0,15,14,13]),(15,[12,23,4,5,6,7,8,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 8 (CT.kl [(16,[12,29,4,5,6,7,8,19,18,17,0,15,14,13]),(17,[12,31,30,29,4,5,6,7,8,19,0,15,14,13])] (CT.sz)) (CT.sz)))))))) (CT.br 4 (CT.br 5 (CT.sz) (CT.br 6 (CT.br 7 (CT.kl [(8,[4,29,30,31,16,17,18,19,0,1,2,21,22,23])] (CT.sz)) (CT.sz)) (CT.cl [[7],[8,21],[12],[14],[16]]))) (CT.br 5 (CT.br 9 (CT.br 7 (CT.kl [(8,[4,29,30,31,2,1,0,17,18,19,20,21,22,23]),(15,[12,23,4,3,2,31,16,17,18,19,0,15,14,13]),(17,[12,31,4,23,22,21,20,19,18,17,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.cl [[7,20],[8],[13],[15],[17]])) (CT.br 20 (CT.br 21 (CT.sz) (CT.br 6 (CT.kl [(16,[12,29,30,31,16,17,0,1,2,3,4,21,14,13])] (CT.sz)) (CT.sz))) (CT.br 21 (CT.br 9 (CT.kl [(15,[12,23,22,21,20,19,0,1,2,3,4,31,14,13])] (CT.sz)) (CT.sz)) (CT.br 6 (CT.br 7 (CT.br 8 (CT.kl [(14,[12,21,22,23,4,29,30,31,16,17,0,15,14,13]),(15,[12,23,22,21,4,29,30,31,16,17,0,15,14,13]),(16,[12,29,4,23,22,21,20,19,18,17,0,15,14,13]),(17,[12,31,30,29,4,23,22,21,20,19,0,15,14,13])] (CT.sz)) (CT.br 9 (CT.kl [(14,[12,21,22,23,4,31,16,17,18,19,0,15,14,13]),(15,[12,23,22,21,4,31,16,17,18,19,0,15,14,13]),(16,[12,29,30,31,4,23,22,21,20,19,0,15,14,13]),(17,[12,31,4,23,22,21,20,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 14 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,1,2,3,4,21]),(17,[12,31,16,17,18,19,0,1,2,3,4,23,22,21])] (CT.sz)) (CT.br 15 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,1,2,3,4,23]),(17,[12,31,16,17,18,19,0,1,2,3,4,21,22,23])] (CT.sz)) (CT.sz))))) (CT.br 8 (CT.kl [(14,[12,21,4,29,30,31,16,17,18,19,0,15,14,13]),(15,[12,23,22,21,4,29,30,31,16,17,0,15,14,13]),(17,[12,31,30,29,4,21,20,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 9 (CT.kl [(15,[12,23,22,21,4,31,16,17,18,19,0,15,14,13]),(16,[12,29,30,31,4,21,20,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 14 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,1,2,3,4,21])] (CT.sz)) (CT.sz))))) (CT.br 7 (CT.br 8 (CT.kl [(14,[12,21,22,23,4,29,30,31,16,17,0,15,14,13]),(15,[12,23,4,29,30,31,16,17,18,19,0,15,14,13]),(16,[12,29,4,23,22,21,20,19,18,17,0,15,14,13]),(17,[12,31,30,29,4,23,22,21,20,19,0,15,14,13])] (CT.sz)) (CT.br 9 (CT.kl [(14,[12,21,22,23,4,31,16,17,18,19,0,15,14,13]),(16,[12,29,30,31,4,23,22,21,20,19,0,15,14,13]),(17,[12,31,4,23,22,21,20,19,18,17,0,15,14,13])] (CT.sz)) (CT.br 15 (CT.kl [(16,[12,29,30,31,16,17,18,19,0,1,2,3,4,23])] (CT.sz)) (CT.sz)))) (CT.br 8 (CT.br 9 (CT.br 16 (CT.kl [(14,[12,21,20,19,18,17,0,1,2,3,4,31,30,29]),(15,[12,23,22,21,20,19,18,17,0,1,2,3,4,29])] (CT.sz)) (CT.br 17 (CT.kl [(14,[12,21,20,19,18,17,0,1,2,3,4,29,30,31]),(15,[12,23,22,21,20,19,18,17,0,1,2,3,4,31])] (CT.sz)) (CT.sz))) (CT.br 16 (CT.kl [(15,[12,23,22,21,20,19,18,17,0,1,2,3,4,29])] (CT.sz)) (CT.sz))) (CT.br 9 (CT.br 17 (CT.kl [(15,[12,23,22,21,20,19,18,17,0,1,2,3,4,31])] (CT.sz)) (CT.sz)) (CT.sz))))))))))))))))

private def pts_m7g3 : List (ℕ × ℕ) := [(0,4),(0,7),(1,1),(1,2),(1,4),(1,7),(2,1),(2,2),(2,5),(2,6),(4,0),(4,3),(4,4),(4,7),(6,1),(6,2),(6,5),(6,6),(7,1),(7,2),(7,4),(7,7)]
private def cwits_m7g3 : List (ℕ × ℕ × List ℕ) :=
  [(4, 8, [4,27,28,29,30,31,16,17,0,23,24,25,2,3]),
   (5, 9, [4,29,28,27,26,25,24,23,0,17,16,31,2,3]),
   (6, 8, [4,27,28,29,30,31,16,17,0,23,22,21,20,19]),
   (6, 13, [8,31,16,17,0,23,22,21,20,19,4,5,6,7]),
   (7, 9, [4,29,28,27,26,25,24,23,0,17,18,19,20,21]),
   (7, 12, [8,25,24,23,0,17,18,19,20,21,4,5,6,7]),
   (8, 11, [8,23,0,17,16,31,30,29,28,27,4,5,6,7]),
   (8, 13, [8,31,16,17,0,23,24,25,26,27,4,5,6,7]),
   (9, 10, [8,17,0,23,24,25,26,27,28,29,4,5,6,7]),
   (9, 12, [8,25,24,23,0,17,16,31,30,29,4,5,6,7]),
   (10, 17, [12,29,28,27,26,25,24,23,0,17,8,9,10,11]),
   (11, 16, [12,27,28,29,30,31,16,17,0,23,8,9,10,11]),
   (12, 15, [12,21,20,19,18,17,0,23,24,25,8,9,10,11]),
   (12, 17, [12,29,30,31,16,17,0,23,24,25,8,9,10,11]),
   (13, 14, [12,19,20,21,22,23,0,17,16,31,8,9,10,11]),
   (13, 16, [12,27,26,25,24,23,0,17,16,31,8,9,10,11]),
   (14, 16, [12,27,28,29,30,31,16,17,0,23,22,21,20,19]),
   (15, 17, [12,29,28,27,26,25,24,23,0,17,18,19,20,21]),
   (16, 20, [14,25,24,23,0,17,16,31,30,29,28,27,12,13]),
   (17, 21, [14,31,16,17,0,23,24,25,26,27,28,29,12,13])]
private def adj_m7g3 : List ℕ := [2359332,1572888,431649,616722,1141066,2266757,1581328,2363936,1583192,2364580,2490916,1638680,2523812,1655128,1122328,2232356,1599512,2397220,2233989,1124682,616786,431777]
private def ct_m7g3 : CT := CT.br 10 (CT.br 11 (CT.br 12 (CT.kl [(6,[4,19,20,21,22,23,24,25,8,17,0,1,2,3]),(14,[12,19,20,21,22,23,24,25,8,17,0,15,14,13])] (CT.sz)) (CT.br 13 (CT.kl [(7,[4,21,20,19,18,17,16,31,8,23,0,1,2,3]),(15,[12,21,20,19,18,17,16,31,8,23,0,15,14,13])] (CT.sz)) (CT.br 0 (CT.kl [(6,[4,19,20,21,22,23,24,25,0,17,8,7,6,5]),(7,[4,21,20,19,18,17,8,23,24,25,0,1,2,3]),(14,[12,19,20,21,22,23,24,25,0,17,8,9,10,11]),(15,[12,21,20,19,18,17,8,23,24,25,0,15,14,13])] (CT.sz)) (CT.br 1 (CT.kl [(6,[4,19,20,21,22,23,8,17,16,31,0,1,2,3]),(7,[4,21,20,19,18,17,16,31,0,23,8,7,6,5]),(14,[12,19,20,21,22,23,8,17,16,31,0,15,14,13]),(15,[12,21,20,19,18,17,16,31,0,23,8,9,10,11])] (CT.sz)) (CT.sz))))) (CT.br 13 (CT.cl [[0],[1],[7,12],[15]]) (CT.br 1 (CT.kl [(6,[4,19,20,21,22,23,0,31,16,17,8,7,6,5]),(8,[4,27,26,25,24,23,0,31,16,17,8,7,6,5]),(14,[12,19,20,21,22,23,0,31,16,17,8,9,10,11]),(16,[12,27,26,25,24,23,0,31,16,17,8,9,10,11])] (CT.sz)) (CT.br 12 (CT.cl [[0],[3,4,8],[6,19,20],[14,16]]) (CT.br 0 (CT.kl [(3,[2,21,22,23,24,25,0,17,8,7,6,5,4,3]),(6,[4,19,20,21,22,23,24,25,0,17,8,7,6,5]),(14,[12,19,20,21,22,23,24,25,0,17,8,9,10,11]),(19,[14,21,22,23,24,25,0,17,8,9,10,11,12,13])] (CT.cl [[4,8,20],[7],[15],[16]])) (CT.cl [[3,4,8],[6,19,20],[7],[14,16],[15]])))))) (CT.br 11 (CT.br 12 (CT.cl [[0],[1],[6,13],[14]]) (CT.br 0 (CT.kl [(7,[4,21,20,19,18,17,0,25,24,23,8,7,6,5]),(9,[4,29,30,31,16,17,0,25,24,23,8,7,6,5]),(15,[12,21,20,19,18,17,0,25,24,23,8,9,10,11]),(17,[12,29,30,31,16,17,0,25,24,23,8,9,10,11])] (CT.sz)) (CT.br 13 (CT.cl [[1],[2,5,9],[7,18,21],[15,17]]) (CT.br 1 (CT.kl [(2,[2,19,18,17,16,31,0,23,8,7,6,5,4,3]),(7,[4,21,20,19,18,17,16,31,0,23,8,7,6,5]),(15,[12,21,20,19,18,17,16,31,0,23,8,9,10,11]),(18,[14,19,18,17,16,31,0,23,8,9,10,11,12,13])] (CT.cl [[5,9,21],[6],[14],[17]])) (CT.cl [[2,5,9],[6],[7,18,21],[14],[15,17]]))))) (CT.cl [[0,2,5],[1,3,4],[6,8,13,19,20],[7,9,12,18,21],[14,16],[15,17]]))

private def pts_m7g4 : List (ℕ × ℕ) := [(0,1),(0,3),(0,5),(0,7),(1,0),(1,2),(1,4),(1,6),(2,1),(2,2),(2,3),(2,5),(2,6),(2,7),(3,0),(3,2),(3,4),(3,6),(4,0),(4,1),(4,3),(4,4),(4,5),(4,7),(5,0),(5,2),(5,4),(5,6),(6,1),(6,2),(6,3),(6,5),(6,6),(6,7),(7,0),(7,2),(7,4),(7,6)]
private def cwits_m7g4 : List (ℕ × ℕ × List ℕ) :=
  [(5, 12, [4,29,30,31,16,17,0,25,24,23,22,21,2,3]),
   (5, 18, [8,17,0,25,24,23,22,21,2,3,4,5,6,7]),
   (5, 21, [8,25,0,17,18,19,20,21,2,3,4,5,6,7]),
   (7, 9, [4,21,22,23,24,25,0,17,16,31,30,29,2,3]),
   (7, 18, [8,17,0,25,26,27,28,29,2,3,4,5,6,7]),
   (7, 21, [8,25,0,17,16,31,30,29,2,3,4,5,6,7]),
   (8, 12, [4,29,30,31,16,17,0,25,24,23,22,21,20,19]),
   (8, 18, [8,17,0,25,24,23,22,21,20,19,4,5,6,7]),
   (9, 11, [4,27,28,29,30,31,16,17,0,25,24,23,22,21]),
   (9, 13, [4,31,30,29,28,27,26,25,0,17,18,19,20,21]),
   (9, 17, [6,29,30,31,16,17,0,25,24,23,22,21,4,5]),
   (9, 19, [8,19,18,17,0,25,24,23,22,21,4,5,6,7]),
   (9, 20, [8,23,24,25,0,17,18,19,20,21,4,5,6,7]),
   (9, 22, [8,27,26,25,0,17,18,19,20,21,4,5,6,7]),
   (9, 23, [8,31,16,17,0,25,24,23,22,21,4,5,6,7]),
   (9, 24, [10,17,0,25,24,23,22,21,4,5,6,7,8,9]),
   (9, 26, [10,25,0,17,18,19,20,21,4,5,6,7,8,9]),
   (10, 12, [4,29,28,27,26,25,0,17,18,19,20,21,22,23]),
   (10, 21, [8,25,0,17,18,19,20,21,22,23,4,5,6,7]),
   (11, 21, [8,25,0,17,16,31,30,29,28,27,4,5,6,7]),
   (12, 15, [6,21,22,23,24,25,0,17,16,31,30,29,4,5]),
   (12, 19, [8,19,18,17,0,25,26,27,28,29,4,5,6,7]),
   (12, 20, [8,23,24,25,0,17,16,31,30,29,4,5,6,7]),
   (12, 22, [8,27,26,25,0,17,16,31,30,29,4,5,6,7]),
   (12, 23, [8,31,16,17,0,25,26,27,28,29,4,5,6,7]),
   (12, 24, [10,17,0,25,26,27,28,29,4,5,6,7,8,9]),
   (12, 26, [10,25,0,17,16,31,30,29,4,5,6,7,8,9]),
   (13, 18, [8,17,0,25,26,27,28,29,30,31,4,5,6,7]),
   (14, 29, [12,21,22,23,24,25,0,17,6,7,8,9,10,11]),
   (14, 32, [12,29,28,27,26,25,0,17,6,7,8,9,10,11]),
   (16, 29, [12,21,20,19,18,17,0,25,6,7,8,9,10,11]),
   (16, 32, [12,29,30,31,16,17,0,25,6,7,8,9,10,11]),
   (18, 28, [12,19,20,21,22,23,24,25,0,17,8,9,10,11]),
   (18, 33, [12,31,30,29,28,27,26,25,0,17,8,9,10,11]),
   (18, 35, [14,21,22,23,24,25,0,17,8,9,10,11,12,13]),
   (18, 37, [14,29,28,27,26,25,0,17,8,9,10,11,12,13]),
   (19, 29, [12,21,22,23,24,25,0,17,18,19,8,9,10,11]),
   (19, 32, [12,29,28,27,26,25,0,17,18,19,8,9,10,11]),
   (20, 29, [12,21,20,19,18,17,0,25,24,23,8,9,10,11]),
   (20, 32, [12,29,30,31,16,17,0,25,24,23,8,9,10,11]),
   (21, 30, [12,23,22,21,20,19,18,17,0,25,8,9,10,11]),
   (21, 31, [12,27,28,29,30,31,16,17,0,25,8,9,10,11]),
   (21, 35, [14,21,20,19,18,17,0,25,8,9,10,11,12,13]),
   (21, 37, [14,29,30,31,16,17,0,25,8,9,10,11,12,13]),
   (22, 29, [12,21,20,19,18,17,0,25,26,27,8,9,10,11]),
   (22, 32, [12,29,30,31,16,17,0,25,26,27,8,9,10,11]),
   (23, 29, [12,21,22,23,24,25,0,17,16,31,8,9,10,11]),
   (23, 32, [12,29,28,27,26,25,0,17,16,31,8,9,10,11]),
   (25, 32, [12,29,30,31,16,17,0,25,24,23,22,21,10,11]),
   (27, 29, [12,21,22,23,24,25,0,17,16,31,30,29,10,11]),
   (28, 32, [12,29,30,31,16,17,0,25,24,23,22,21,20,19]),
   (29, 31, [12,27,28,29,30,31,16,17,0,25,24,23,22,21]),
   (29, 33, [12,31,30,29,28,27,26,25,0,17,18,19,20,21]),
   (29, 37, [14,29,30,31,16,17,0,25,24,23,22,21,12,13]),
   (30, 32, [12,29,28,27,26,25,0,17,18,19,20,21,22,23]),
   (32, 35, [14,21,22,23,24,25,0,17,16,31,30,29,12,13])]
private def adj_m7g4 : List ℕ := [208835693002,164539131029,54216870202,112999523429,98160954534,183978866780,98160959913,183978854227,267618563269,98183296,260377303450,267620247093,98075936,260375415658,188799421535,98159392943,188803096927,98148370351,180657070496,265156762618,272349427445,175019920544,265005620218,272299046645,89293684655,186927721823,94934499247,173763374431,220323636469,148324827136,161492486650,61797557493,35749707776,106142616058,175118134614,101116112300,180755279193,87962774947]
private def ct_m7g4 : CT := CT.br 14 (CT.br 16 (CT.kl [(25,[10,21,22,23,24,25,6,17,0,15,14,13,12,11]),(27,[10,29,30,31,16,17,6,25,0,15,14,13,12,11])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,6,7,8,17,0,1,2,3]),(12,[4,29,30,31,16,17,8,7,6,25,0,1,2,3])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,22,23,24,25,8,7,6,17,0,1,2,3]),(12,[4,29,30,31,16,17,6,7,8,25,0,1,2,3])] (CT.sz)) (CT.cl [[5,12],[7,9],[34],[36]])))) (CT.br 18 (CT.br 21 (CT.kl [(9,[4,21,22,23,24,25,8,7,6,17,0,1,2,3]),(12,[4,29,30,31,16,17,6,7,8,25,0,1,2,3]),(25,[10,21,22,23,24,25,8,17,0,15,14,13,12,11]),(27,[10,29,30,31,16,17,8,25,0,15,14,13,12,11])] (CT.cl [[19,23,34],[36]])) (CT.br 19 (CT.sz) (CT.br 23 (CT.sz) (CT.br 34 (CT.kl [(9,[4,21,22,23,24,25,0,15,14,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,15,14,17,8,7,6,5]),(25,[10,21,22,23,24,25,0,15,14,17,6,7,8,9]),(27,[10,29,28,27,26,25,0,15,14,17,6,7,8,9])] (CT.sz)) (CT.br 36 (CT.kl [(9,[4,21,22,23,24,25,14,15,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,14,15,0,17,8,7,6,5]),(25,[10,21,22,23,24,25,14,15,0,17,6,7,8,9]),(27,[10,29,28,27,26,25,14,15,0,17,6,7,8,9])] (CT.sz)) (CT.sz)))))) (CT.br 34 (CT.kl [(5,[2,21,22,23,24,25,0,15,14,17,6,5,4,3]),(7,[2,29,28,27,26,25,0,15,14,17,6,5,4,3]),(25,[10,21,22,23,24,25,0,15,14,17,6,7,8,9]),(27,[10,29,28,27,26,25,0,15,14,17,6,7,8,9])] (CT.sz)) (CT.br 36 (CT.kl [(5,[2,21,22,23,24,25,14,15,0,17,6,5,4,3]),(7,[2,29,28,27,26,25,14,15,0,17,6,5,4,3]),(25,[10,21,22,23,24,25,14,15,0,17,6,7,8,9]),(27,[10,29,28,27,26,25,14,15,0,17,6,7,8,9])] (CT.sz)) (CT.br 21 (CT.cl [[8,12,19],[9,13,23],[25],[27]]) (CT.cl [[5,12,19,23],[7,8],[9,13],[25],[27]])))))) (CT.br 16 (CT.br 21 (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,6,7,8,17,0,1,2,3]),(12,[4,29,30,31,16,17,8,7,6,25,0,1,2,3]),(25,[10,21,22,23,24,25,8,17,0,15,14,13,12,11]),(27,[10,29,30,31,16,17,8,25,0,15,14,13,12,11])] (CT.cl [[20,22,34],[36]])) (CT.br 20 (CT.sz) (CT.br 22 (CT.sz) (CT.br 34 (CT.kl [(9,[4,21,20,19,18,17,14,15,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,14,15,0,25,8,7,6,5]),(25,[10,21,20,19,18,17,14,15,0,25,6,7,8,9]),(27,[10,29,30,31,16,17,14,15,0,25,6,7,8,9])] (CT.sz)) (CT.br 36 (CT.kl [(9,[4,21,20,19,18,17,0,15,14,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,15,14,25,8,7,6,5]),(25,[10,21,20,19,18,17,0,15,14,25,6,7,8,9]),(27,[10,29,30,31,16,17,0,15,14,25,6,7,8,9])] (CT.sz)) (CT.sz)))))) (CT.br 34 (CT.kl [(5,[2,21,20,19,18,17,14,15,0,25,6,5,4,3]),(7,[2,29,30,31,16,17,14,15,0,25,6,5,4,3]),(25,[10,21,20,19,18,17,14,15,0,25,6,7,8,9]),(27,[10,29,30,31,16,17,14,15,0,25,6,7,8,9])] (CT.sz)) (CT.br 36 (CT.kl [(5,[2,21,20,19,18,17,0,15,14,25,6,5,4,3]),(7,[2,29,30,31,16,17,0,15,14,25,6,5,4,3]),(25,[10,21,20,19,18,17,0,15,14,25,6,7,8,9]),(27,[10,29,30,31,16,17,0,15,14,25,6,7,8,9])] (CT.sz)) (CT.br 18 (CT.cl [[9,11,22],[10,12,20],[25],[27]]) (CT.cl [[5,11,22],[7,9,20],[10,12],[25],[27]]))))) (CT.br 24 (CT.br 26 (CT.kl [(15,[6,21,22,23,24,25,10,17,0,1,2,3,4,5]),(17,[6,29,30,31,16,17,10,25,0,1,2,3,4,5])] (CT.br 18 (CT.kl [(29,[12,21,22,23,24,25,10,9,8,17,0,15,14,13]),(32,[12,29,30,31,16,17,8,9,10,25,0,15,14,13])] (CT.sz)) (CT.br 21 (CT.kl [(29,[12,21,22,23,24,25,8,9,10,17,0,15,14,13]),(32,[12,29,30,31,16,17,10,9,8,25,0,15,14,13])] (CT.sz)) (CT.cl [[4],[6],[29,37],[32,35]])))) (CT.br 4 (CT.kl [(15,[6,21,22,23,24,25,0,1,2,17,10,9,8,7]),(17,[6,29,28,27,26,25,0,1,2,17,10,9,8,7]),(35,[14,21,22,23,24,25,0,1,2,17,10,11,12,13]),(37,[14,29,28,27,26,25,0,1,2,17,10,11,12,13])] (CT.br 6 (CT.br 18 (CT.kl [(29,[12,21,22,23,24,25,2,1,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,2,1,0,17,8,9,10,11])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 6 (CT.kl [(15,[6,21,22,23,24,25,2,1,0,17,10,9,8,7]),(17,[6,29,28,27,26,25,2,1,0,17,10,9,8,7]),(35,[14,21,22,23,24,25,2,1,0,17,10,11,12,13]),(37,[14,29,28,27,26,25,2,1,0,17,10,11,12,13])] (CT.sz)) (CT.br 18 (CT.br 21 (CT.kl [(15,[6,21,22,23,24,25,8,17,0,1,2,3,4,5]),(17,[6,29,30,31,16,17,8,25,0,1,2,3,4,5]),(29,[12,21,22,23,24,25,8,9,10,17,0,15,14,13]),(32,[12,29,30,31,16,17,10,9,8,25,0,15,14,13])] (CT.sz)) (CT.cl [[15,23],[17,19],[29],[32]])) (CT.cl [[15,23,33],[17,19,28],[21,35],[29,37],[32]]))))) (CT.br 26 (CT.br 4 (CT.kl [(15,[6,21,20,19,18,17,2,1,0,25,10,9,8,7]),(17,[6,29,30,31,16,17,2,1,0,25,10,9,8,7]),(35,[14,21,20,19,18,17,2,1,0,25,10,11,12,13]),(37,[14,29,30,31,16,17,2,1,0,25,10,11,12,13])] (CT.br 6 (CT.br 18 (CT.kl [(29,[12,21,22,23,24,25,10,9,8,17,0,15,14,13]),(32,[12,29,30,31,16,17,8,9,10,25,0,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 6 (CT.kl [(15,[6,21,20,19,18,17,0,1,2,25,10,9,8,7]),(17,[6,29,30,31,16,17,0,1,2,25,10,9,8,7]),(35,[14,21,20,19,18,17,0,1,2,25,10,11,12,13]),(37,[14,29,30,31,16,17,0,1,2,25,10,11,12,13])] (CT.sz)) (CT.br 21 (CT.br 18 (CT.kl [(15,[6,21,22,23,24,25,8,17,0,1,2,3,4,5]),(17,[6,29,30,31,16,17,8,25,0,1,2,3,4,5]),(29,[12,21,22,23,24,25,10,9,8,17,0,15,14,13]),(32,[12,29,30,31,16,17,8,9,10,25,0,15,14,13])] (CT.sz)) (CT.cl [[15,22],[17,20],[29],[32]])) (CT.cl [[15,22,31],[17,20,30],[18,35],[29,37],[32]])))) (CT.br 4 (CT.br 6 (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,2,1,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,2,1,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,2,1,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,2,1,0,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,2,1,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,2,1,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,2,1,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,2,1,0,25,8,9,10,11])] (CT.sz)) (CT.cl [[9,17],[12,15],[29,37],[32,35]]))) (CT.br 0 (CT.kl [(13,[4,31,30,29,28,27,26,25,0,19,18,17,2,3])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,19,18,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,19,18,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,19,18,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,19,18,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,2,1,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,18,19,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,2,1,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,18,19,0,25,8,9,10,11])] (CT.sz)) (CT.cl [[9],[12],[29],[32,35]])))) (CT.br 3 (CT.kl [(8,[4,19,20,21,22,23,24,25,0,31,16,17,2,3])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,31,16,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,31,16,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,31,16,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,31,16,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,16,31,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,2,1,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,16,31,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,2,1,0,25,8,9,10,11])] (CT.sz)) (CT.cl [[9],[12],[29,37],[32]])))) (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,1,2,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,1,2,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,1,2,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,1,2,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,2,1,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,2,1,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,2,1,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,2,1,0,25,8,9,10,11])] (CT.sz)) (CT.br 8 (CT.sz) (CT.cl [[9,13],[12,15],[17],[29,37],[32,35]]))))))) (CT.br 6 (CT.br 1 (CT.kl [(11,[4,27,28,29,30,31,16,17,0,23,24,25,2,3])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,2,1,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,24,23,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,2,1,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,24,23,0,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,0,23,24,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,23,24,25,8,7,6,5]),(29,[12,21,20,19,18,17,0,23,24,25,8,9,10,11]),(32,[12,29,30,31,16,17,0,23,24,25,8,9,10,11])] (CT.sz)) (CT.cl [[9],[12],[29],[32,35]])))) (CT.br 2 (CT.kl [(10,[4,23,22,21,20,19,18,17,0,27,26,25,2,3])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,26,27,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,2,1,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,26,27,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,2,1,0,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,0,27,26,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,27,26,25,8,7,6,5]),(29,[12,21,20,19,18,17,0,27,26,25,8,9,10,11]),(32,[12,29,30,31,16,17,0,27,26,25,8,9,10,11])] (CT.sz)) (CT.cl [[9],[12],[29,37],[32]])))) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,0,1,2,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,1,2,25,8,7,6,5]),(29,[12,21,20,19,18,17,0,1,2,25,8,9,10,11]),(32,[12,29,30,31,16,17,0,1,2,25,8,9,10,11])] (CT.sz)) (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,2,1,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,2,1,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,2,1,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,2,1,0,17,8,9,10,11])] (CT.sz)) (CT.br 10 (CT.sz) (CT.cl [[9,11],[12,15],[17],[29,37],[32,35]])))))) (CT.br 34 (CT.br 36 (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,14,15,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,14,15,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,14,15,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,14,15,0,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,14,15,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,14,15,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,14,15,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,14,15,0,25,8,9,10,11])] (CT.sz)) (CT.cl [[5,12],[7,9],[25,32],[27,29]]))) (CT.br 0 (CT.kl [(33,[12,31,30,29,28,27,26,25,0,19,18,17,14,13])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,19,18,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,19,18,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,19,18,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,19,18,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,14,15,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,18,19,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,14,15,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,18,19,0,25,8,9,10,11])] (CT.sz)) (CT.cl [[5,12],[9],[29],[32]])))) (CT.br 3 (CT.kl [(28,[12,19,20,21,22,23,24,25,0,31,16,17,14,13])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,31,16,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,31,16,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,31,16,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,31,16,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,16,31,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,14,15,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,16,31,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,14,15,0,25,8,9,10,11])] (CT.sz)) (CT.cl [[7,9],[12],[29],[32]])))) (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,15,14,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,15,14,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,15,14,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,15,14,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,14,15,0,25,8,7,6,5]),(12,[4,29,30,31,16,17,14,15,0,25,8,7,6,5]),(29,[12,21,20,19,18,17,14,15,0,25,8,9,10,11]),(32,[12,29,30,31,16,17,14,15,0,25,8,9,10,11])] (CT.sz)) (CT.cl [[5,12],[7,9],[25,32],[27,28],[29,33]])))))) (CT.br 36 (CT.br 1 (CT.kl [(31,[12,27,28,29,30,31,16,17,0,23,24,25,14,13])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,14,15,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,24,23,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,14,15,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,24,23,0,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,0,23,24,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,23,24,25,8,7,6,5]),(29,[12,21,20,19,18,17,0,23,24,25,8,9,10,11]),(32,[12,29,30,31,16,17,0,23,24,25,8,9,10,11])] (CT.sz)) (CT.cl [[5,12],[9],[29],[32]])))) (CT.br 2 (CT.kl [(30,[12,23,22,21,20,19,18,17,0,27,26,25,14,13])] (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,26,27,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,14,15,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,26,27,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,14,15,0,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,0,27,26,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,27,26,25,8,7,6,5]),(29,[12,21,20,19,18,17,0,27,26,25,8,9,10,11]),(32,[12,29,30,31,16,17,0,27,26,25,8,9,10,11])] (CT.sz)) (CT.cl [[7,9],[12],[29],[32]])))) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,0,15,14,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,15,14,25,8,7,6,5]),(29,[12,21,20,19,18,17,0,15,14,25,8,9,10,11]),(32,[12,29,30,31,16,17,0,15,14,25,8,9,10,11])] (CT.sz)) (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,14,15,0,17,8,7,6,5]),(12,[4,29,28,27,26,25,14,15,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,14,15,0,17,8,9,10,11]),(32,[12,29,28,27,26,25,14,15,0,17,8,9,10,11])] (CT.sz)) (CT.cl [[5,12],[7,9],[25,31],[27,29],[30,32]]))))) (CT.br 0 (CT.br 19 (CT.kl [(13,[4,31,30,29,28,27,26,25,0,19,8,7,6,5]),(33,[12,31,30,29,28,27,26,25,0,19,8,9,10,11])] (CT.br 21 (CT.sz) (CT.br 18 (CT.br 2 (CT.kl [(10,[4,23,24,25,26,27,0,19,18,17,8,7,6,5]),(30,[12,23,24,25,26,27,0,19,18,17,8,9,10,11])] (CT.sz)) (CT.sz)) (CT.sz)))) (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,19,18,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,19,18,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,19,18,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,19,18,17,8,9,10,11])] (CT.cl [[2],[10,21],[22],[30]])) (CT.br 21 (CT.kl [(12,[4,29,30,31,16,17,18,19,0,25,8,7,6,5]),(32,[12,29,30,31,16,17,18,19,0,25,8,9,10,11])] (CT.cl [[2],[9,13],[22,29],[33]])) (CT.br 2 (CT.br 22 (CT.kl [(10,[4,23,22,21,20,19,18,17,0,27,8,7,6,5]),(13,[4,31,16,17,18,19,0,25,26,27,8,7,6,5]),(30,[12,23,22,21,20,19,18,17,0,27,8,9,10,11]),(33,[12,31,16,17,18,19,0,25,26,27,8,9,10,11])] (CT.sz)) (CT.cl [[9,13],[10,12],[29,33],[30,32]])) (CT.cl [[5,12,22],[9,13],[10,35],[29,33],[30,32]]))))) (CT.br 2 (CT.br 22 (CT.kl [(10,[4,23,22,21,20,19,18,17,0,27,8,7,6,5]),(30,[12,23,22,21,20,19,18,17,0,27,8,9,10,11])] (CT.cl [[13,18],[19],[21],[33]])) (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,26,27,0,17,8,7,6,5]),(29,[12,21,22,23,24,25,26,27,0,17,8,9,10,11])] (CT.cl [[10,12],[19,32],[21,30]])) (CT.br 21 (CT.cl [[9,13],[12,19],[29,33],[32]]) (CT.cl [[7,9,19],[10,12],[13,37],[29,33],[30,32]])))) (CT.br 1 (CT.br 20 (CT.kl [(11,[4,27,28,29,30,31,16,17,0,23,8,7,6,5]),(31,[12,27,28,29,30,31,16,17,0,23,8,9,10,11])] (CT.br 18 (CT.sz) (CT.br 21 (CT.br 3 (CT.kl [(8,[4,19,18,17,16,31,0,25,24,23,8,7,6,5]),(28,[12,19,18,17,16,31,0,25,24,23,8,9,10,11])] (CT.sz)) (CT.sz)) (CT.sz)))) (CT.br 18 (CT.kl [(12,[4,29,28,27,26,25,24,23,0,17,8,7,6,5]),(32,[12,29,28,27,26,25,24,23,0,17,8,9,10,11])] (CT.cl [[3],[9,11],[21,31],[23,29]])) (CT.br 21 (CT.kl [(9,[4,21,20,19,18,17,0,23,24,25,8,7,6,5]),(12,[4,29,30,31,16,17,0,23,24,25,8,7,6,5]),(29,[12,21,20,19,18,17,0,23,24,25,8,9,10,11]),(32,[12,29,30,31,16,17,0,23,24,25,8,9,10,11])] (CT.sz)) (CT.br 3 (CT.br 23 (CT.kl [(8,[4,19,20,21,22,23,24,25,0,31,8,7,6,5]),(11,[4,27,26,25,24,23,0,17,16,31,8,7,6,5]),(28,[12,19,20,21,22,23,24,25,0,31,8,9,10,11]),(31,[12,27,26,25,24,23,0,17,16,31,8,9,10,11])] (CT.sz)) (CT.cl [[8,12],[9,11],[28,32],[29,31]])) (CT.cl [[5,11,35],[8,12],[9,23],[28,32],[29,31]]))))) (CT.br 3 (CT.br 23 (CT.kl [(8,[4,19,20,21,22,23,24,25,0,31,8,7,6,5]),(28,[12,19,20,21,22,23,24,25,0,31,8,9,10,11])] (CT.cl [[11,21],[18],[20],[31]])) (CT.br 18 (CT.kl [(9,[4,21,22,23,24,25,0,31,16,17,8,7,6,5]),(12,[4,29,28,27,26,25,0,31,16,17,8,7,6,5]),(29,[12,21,22,23,24,25,0,31,16,17,8,9,10,11]),(32,[12,29,28,27,26,25,0,31,16,17,8,9,10,11])] (CT.sz)) (CT.br 21 (CT.cl [[8,12],[9,20],[28,32],[29]]) (CT.cl [[7,8,37],[9,11],[12,20],[28,32],[29,31]])))) (CT.br 18 (CT.br 21 (CT.cl [[9,17,19,20],[12,15,22,23],[25,32],[27,29]]) (CT.br 19 (CT.cl [[10,25],[15,22],[30]]) (CT.br 22 (CT.sz) (CT.br 20 (CT.cl [[11,15,25],[23],[31]]) (CT.br 23 (CT.sz) (CT.br 10 (CT.cl [[9],[15,30],[29],[32]]) (CT.cl [[9,11],[12,15],[17,25,31],[27,29],[30,32]]))))))) (CT.br 21 (CT.br 19 (CT.cl [[13,15,25],[22],[33]]) (CT.br 22 (CT.sz) (CT.br 20 (CT.cl [[8,25],[15,23],[28]]) (CT.br 23 (CT.sz) (CT.br 8 (CT.cl [[9],[15,28],[29],[32]]) (CT.br 15 (CT.sz) (CT.br 17 (CT.sz) (CT.cl [[9,13],[12],[25,32],[27,28],[29,33]])))))))) (CT.br 19 (CT.cl [[10,25],[13,15],[22],[30],[33]]) (CT.br 22 (CT.cl [[10,17,27],[13],[30],[33]]) (CT.br 20 (CT.cl [[8,25],[11,15],[23],[28],[31]]) (CT.br 23 (CT.cl [[8,17,27],[11],[28],[31]]) (CT.br 5 (CT.cl [[7,8,10],[9],[25,32],[27,29]]) (CT.br 7 (CT.cl [[11,13,25],[12],[27,29],[32]]) (CT.cl [[8,10,12],[9,11,13],[15,25,31,33],[17,27,28,30],[29,37],[32,35]]))))))))))))))))))))

private def pts_m8g1 : List (ℕ × ℕ) := [(0,4),(0,5),(0,6),(1,0),(1,1),(1,2),(1,5),(1,8),(2,2),(2,3),(2,7),(2,8),(3,3),(3,7),(4,0),(4,1),(4,5),(5,0),(5,1),(5,5),(6,3),(6,7),(7,2),(7,3),(7,7),(7,8),(8,0),(8,1),(8,2),(8,5),(8,8)]
private def cwits_m8g1 : List (ℕ × ℕ × List ℕ) :=
  []
private def adj_m8g1 : List ℕ := [169121812,1342177440,73556233,640778788,678511745,294299658,741394688,1099714834,168034500,1342177288,1342177296,71434337,740311169,739278884,301994196,1077944425,1342177304,1745881124,874512769,201326752,1073881177,268701788,1610647572,67109024,134217888,805323017,277624908,1091187025,103106082,38154328,139691650]
private def ct_m8g1 : CT := CT.br 3 (CT.br 4 (CT.br 1 (CT.kl [(8,[4,23,22,21,0,29,30,31,32,33,34,35,18,19,2,3]),(11,[4,35,18,19,0,29,28,27,26,25,24,23,22,21,2,3])] (CT.br 6 (CT.br 17 (CT.kl [(12,[6,25,26,27,28,29,2,1,0,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,21,20,19,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 18 (CT.kl [(12,[6,25,26,27,28,29,2,1,0,19,20,21,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,19,20,21,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,19,20,21,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,19,20,21,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.br 17 (CT.kl [(12,[6,25,26,27,28,29,0,1,2,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,0,1,2,21,20,19,10,9,8,7]),(23,[14,25,26,27,28,29,0,1,2,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,0,1,2,21,20,19,10,11,12,13])] (CT.sz)) (CT.sz)))) (CT.br 6 (CT.kl [(28,[16,23,22,21,2,29,30,31,32,33,34,35,18,19,0,17]),(30,[16,35,18,19,2,29,28,27,26,25,24,23,22,21,0,17])] (CT.br 17 (CT.kl [(12,[6,25,26,27,28,29,2,1,0,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,21,20,19,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.br 17 (CT.kl [(8,[4,23,22,21,0,17,16,15,14,13,12,11,10,19,2,3]),(28,[16,23,22,21,2,3,4,5,6,7,8,9,10,19,0,17])] (CT.sz)) (CT.br 18 (CT.kl [(11,[4,35,18,19,0,17,16,15,14,13,12,11,10,21,2,3]),(30,[16,35,18,19,2,3,4,5,6,7,8,9,10,21,0,17])] (CT.sz)) (CT.br 8 (CT.kl [(24,[14,33,34,35,18,19,2,3,4,23,22,21,0,17,16,15])] (CT.br 11 (CT.kl [(23,[14,25,24,23,22,21,2,3,4,35,18,19,0,17,16,15])] (CT.sz)) (CT.sz))) (CT.br 11 (CT.kl [(23,[14,25,24,23,22,21,2,3,4,35,18,19,0,17,16,15])] (CT.sz)) (CT.sz))))))) (CT.br 7 (CT.cl [[0,11],[6,27],[10,28],[13],[17],[22]]) (CT.br 27 (CT.cl [[1,28],[10],[11,22],[14],[18],[23]]) (CT.br 0 (CT.kl [(13,[6,33,32,31,30,29,28,27,0,21,20,19,2,3,4,5]),(19,[10,29,28,27,0,21,20,19,2,3,4,5,6,7,8,9])] (CT.br 1 (CT.kl [(8,[4,23,22,21,0,29,30,31,32,33,34,35,18,19,2,3])] (CT.cl [[6,14],[10],[17],[22],[23],[24]])) (CT.cl [[6,8],[10,28],[14],[17,30],[22],[23],[24]]))) (CT.br 6 (CT.kl [(22,[14,23,24,25,26,27,28,29,2,19,20,21,0,17,16,15]),(30,[16,35,18,19,2,29,28,27,26,25,24,23,22,21,0,17])] (CT.br 1 (CT.br 17 (CT.kl [(10,[4,33,32,31,30,29,2,1,0,19,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,21,20,19,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 18 (CT.kl [(10,[4,33,34,35,18,19,2,29,0,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,19,20,21,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,19,20,21,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,19,20,21,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,19,20,21,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.br 18 (CT.kl [(10,[4,33,34,35,18,19,2,1,0,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,19,20,21,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,19,20,21,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,19,20,21,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,19,20,21,10,11,12,13])] (CT.sz)) (CT.cl [[10,28],[12],[13],[17],[19],[23],[24]])))) (CT.br 1 (CT.kl [(8,[4,23,22,21,0,29,30,31,32,33,34,35,18,19,2,3])] (CT.br 14 (CT.kl [(11,[4,35,34,33,32,31,30,29,0,21,20,19,8,7,6,5]),(18,[10,21,22,23,24,25,26,27,28,29,0,1,2,19,8,9]),(19,[10,29,28,27,26,25,24,23,22,21,0,1,2,19,8,9]),(22,[14,23,24,25,26,27,28,29,0,19,8,9,10,11,12,13]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 17 (CT.kl [(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 18 (CT.kl [(10,[4,33,34,35,18,19,2,1,0,21,10,9,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,0,1,2,19,20,21,10,9,8,7]),(13,[6,33,32,31,30,29,0,1,2,19,20,21,10,9,8,7]),(22,[14,23,24,25,26,27,28,29,0,19,20,21,10,11,12,13]),(23,[14,25,26,27,28,29,0,1,2,19,20,21,10,11,12,13]),(24,[14,33,32,31,30,29,0,1,2,19,20,21,10,11,12,13])] (CT.sz)) (CT.cl [[10],[11,22],[12],[13],[19],[23],[24]]))))) (CT.br 14 (CT.kl [(19,[10,29,28,27,26,25,24,23,22,21,0,1,2,19,8,9]),(23,[14,25,24,23,22,21,0,1,2,19,8,9,10,11,12,13])] (CT.cl [[8,18],[10,30],[11,17],[13],[22],[24]])) (CT.br 17 (CT.kl [(8,[4,23,22,21,0,17,16,15,14,13,12,11,10,19,2,3])] (CT.br 18 (CT.kl [(10,[4,33,34,35,18,19,2,1,0,21,10,9,8,7,6,5])] (CT.sz)) (CT.cl [[10,28],[12],[13],[19],[22],[23],[24]]))) (CT.br 18 (CT.cl [[10,30],[11,22],[12],[13],[19],[23],[24]]) (CT.br 10 (CT.cl [[8],[11,22],[12],[13],[19],[23],[24]]) (CT.br 22 (CT.sz) (CT.br 8 (CT.kl [(24,[14,33,34,35,18,19,2,3,4,23,22,21,0,17,16,15])] (CT.sz)) (CT.sz))))))))))))) (CT.br 4 (CT.br 5 (CT.cl [[2,8],[6,26],[9,30],[12],[18],[25]]) (CT.br 26 (CT.cl [[1,30],[8,25],[9],[15],[17],[24]]) (CT.br 2 (CT.kl [(12,[6,25,26,27,28,29,30,31,0,19,20,21,2,3,4,5]),(19,[10,29,30,31,0,19,20,21,2,3,4,5,6,7,8,9])] (CT.br 1 (CT.kl [(11,[4,35,18,19,0,29,28,27,26,25,24,23,22,21,2,3])] (CT.cl [[6,15],[9],[18],[23],[24],[25]])) (CT.cl [[6,11],[9,28],[15,30],[18],[23],[24],[25]]))) (CT.br 6 (CT.kl [(25,[14,35,34,33,32,31,30,29,2,21,20,19,0,17,16,15]),(28,[16,23,22,21,2,29,30,31,32,33,34,35,18,19,0,17])] (CT.br 1 (CT.br 17 (CT.kl [(9,[4,25,26,27,28,29,2,21,20,19,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,21,20,19,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 18 (CT.kl [(9,[4,25,26,27,28,29,2,1,0,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,19,20,21,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,19,20,21,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,19,20,21,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,19,20,21,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.br 17 (CT.kl [(9,[4,25,26,27,28,29,2,21,20,19,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,21,20,19,10,9,8,7]),(23,[14,25,26,27,28,29,2,1,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.cl [[9,30],[12],[13],[18],[19],[23],[24]])))) (CT.br 1 (CT.kl [(11,[4,35,18,19,0,29,28,27,26,25,24,23,22,21,2,3])] (CT.br 15 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,19,20,21,8,7,6,5]),(17,[10,19,18,35,34,33,32,31,30,29,0,1,2,21,8,9]),(19,[10,29,30,31,32,33,34,35,18,19,0,1,2,21,8,9]),(23,[14,25,26,27,28,29,0,19,20,21,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,0,1,2,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,8,9,10,11,12,13])] (CT.sz)) (CT.br 18 (CT.kl [(9,[4,25,26,27,28,29,0,19,20,21,10,9,8,7,6,5]),(25,[14,35,34,33,32,31,30,29,0,19,20,21,10,11,12,13])] (CT.sz)) (CT.br 17 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,19,10,9,8,7,6,5]),(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,0,1,2,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,0,1,2,21,20,19,10,9,8,7]),(23,[14,25,26,27,28,29,0,1,2,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,0,1,2,21,20,19,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.cl [[8,25],[9],[12],[13],[19],[23],[24]]))))) (CT.br 15 (CT.kl [(19,[10,29,30,31,32,33,34,35,18,19,0,1,2,21,8,9]),(24,[14,33,34,35,18,19,0,1,2,21,8,9,10,11,12,13])] (CT.cl [[8,18],[9,28],[11,17],[12],[23],[25]])) (CT.br 17 (CT.kl [(9,[4,25,24,23,22,21,2,1,0,19,10,9,8,7,6,5]),(28,[16,23,22,21,2,3,4,5,6,7,8,9,10,19,0,17])] (CT.cl [[8,18],[12],[13],[19],[23],[24],[25]])) (CT.br 18 (CT.kl [(11,[4,35,18,19,0,17,16,15,14,13,12,11,10,21,2,3])] (CT.cl [[9,30],[12],[13],[19],[23],[24],[25]])) (CT.br 9 (CT.cl [[8,25],[11],[12],[13],[19],[23],[24]]) (CT.br 25 (CT.sz) (CT.br 8 (CT.br 11 (CT.kl [(23,[14,25,24,23,22,21,2,3,4,35,18,19,0,17,16,15])] (CT.sz)) (CT.sz)) (CT.sz)))))))))))) (CT.br 26 (CT.br 27 (CT.br 1 (CT.kl [(22,[14,23,22,21,0,29,30,31,32,33,34,35,18,19,16,15]),(25,[14,35,18,19,0,29,28,27,26,25,24,23,22,21,16,15])] (CT.br 29 (CT.br 14 (CT.kl [(9,[4,25,26,27,28,29,16,17,0,21,20,19,8,7,6,5]),(10,[4,33,32,31,30,29,16,17,0,21,20,19,8,7,6,5]),(20,[12,25,26,27,28,29,16,17,0,21,20,19,8,9,10,11]),(21,[12,33,32,31,30,29,16,17,0,21,20,19,8,9,10,11])] (CT.sz)) (CT.br 15 (CT.kl [(9,[4,25,26,27,28,29,16,17,0,19,20,21,8,7,6,5]),(10,[4,33,32,31,30,29,16,17,0,19,20,21,8,7,6,5]),(20,[12,25,26,27,28,29,16,17,0,19,20,21,8,9,10,11]),(21,[12,33,32,31,30,29,16,17,0,19,20,21,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.br 14 (CT.kl [(9,[4,25,26,27,28,29,0,17,16,21,20,19,8,7,6,5]),(10,[4,33,32,31,30,29,0,17,16,21,20,19,8,7,6,5]),(20,[12,25,26,27,28,29,0,17,16,21,20,19,8,9,10,11]),(21,[12,33,32,31,30,29,0,17,16,21,20,19,8,9,10,11])] (CT.sz)) (CT.sz)))) (CT.br 14 (CT.kl [(5,[2,23,22,21,16,15,14,13,12,11,10,9,8,19,0,1]),(22,[14,23,22,21,0,1,2,3,4,5,6,7,8,19,16,15])] (CT.br 15 (CT.br 16 (CT.kl [(9,[4,25,26,27,28,29,8,21,20,19,16,17,0,1,2,3]),(10,[4,33,32,31,30,29,8,21,20,19,16,17,0,1,2,3]),(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,21,20,19,0,17,16,15,14,13])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 15 (CT.kl [(7,[2,35,18,19,16,15,14,13,12,11,10,9,8,21,0,1]),(25,[14,35,18,19,0,1,2,3,4,5,6,7,8,21,16,15])] (CT.sz)) (CT.br 29 (CT.kl [(5,[2,23,22,21,16,29,30,31,32,33,34,35,18,19,0,1]),(7,[2,35,18,19,16,29,28,27,26,25,24,23,22,21,0,1])] (CT.sz)) (CT.br 5 (CT.kl [(21,[12,33,34,35,18,19,0,1,2,23,22,21,16,15,14,13])] (CT.br 7 (CT.kl [(20,[12,25,24,23,22,21,0,1,2,35,18,19,16,15,14,13])] (CT.sz)) (CT.sz))) (CT.br 7 (CT.kl [(20,[12,25,24,23,22,21,0,1,2,35,18,19,16,15,14,13])] (CT.sz)) (CT.sz))))))) (CT.br 30 (CT.cl [[0,25],[5,24],[8],[14],[21],[29]]) (CT.br 0 (CT.kl [(16,[8,29,28,27,0,21,20,19,16,15,14,13,12,11,10,9]),(21,[12,33,32,31,30,29,28,27,0,21,20,19,16,15,14,13])] (CT.br 1 (CT.kl [(22,[14,23,22,21,0,29,30,31,32,33,34,35,18,19,16,15])] (CT.cl [[8],[9],[10],[14],[17,29],[24]])) (CT.cl [[5,17],[7,8],[9],[10],[14],[22,29],[24]]))) (CT.br 17 (CT.kl [(9,[4,25,24,23,22,21,0,17,16,19,10,9,8,7,6,5]),(16,[8,29,28,27,26,25,24,23,22,21,0,17,16,19,10,9])] (CT.cl [[1,7],[8,25],[10],[14],[15,22],[21],[24]])) (CT.br 1 (CT.kl [(22,[14,23,22,21,0,29,30,31,32,33,34,35,18,19,16,15])] (CT.br 29 (CT.kl [(8,[4,23,24,25,26,27,28,29,16,19,20,21,0,1,2,3])] (CT.br 14 (CT.kl [(9,[4,25,26,27,28,29,16,17,0,21,20,19,8,7,6,5]),(10,[4,33,32,31,30,29,16,17,0,21,20,19,8,7,6,5]),(20,[12,25,26,27,28,29,16,17,0,21,20,19,8,9,10,11]),(21,[12,33,32,31,30,29,16,17,0,21,20,19,8,9,10,11]),(24,[14,33,32,31,30,29,16,17,0,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 15 (CT.kl [(9,[4,25,26,27,28,29,16,17,0,19,20,21,8,7,6,5]),(10,[4,33,32,31,30,29,16,17,0,19,20,21,8,7,6,5]),(20,[12,25,26,27,28,29,16,17,0,19,20,21,8,9,10,11]),(21,[12,33,32,31,30,29,16,17,0,19,20,21,8,9,10,11]),(24,[14,33,34,35,18,19,16,29,0,21,8,9,10,11,12,13])] (CT.sz)) (CT.sz)))) (CT.br 14 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,21,20,19,8,7,6,5]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 15 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,19,20,21,8,7,6,5]),(9,[4,25,26,27,28,29,0,17,16,19,20,21,8,7,6,5]),(10,[4,33,32,31,30,29,0,17,16,19,20,21,8,7,6,5]),(20,[12,25,26,27,28,29,0,17,16,19,20,21,8,9,10,11]),(21,[12,33,32,31,30,29,0,17,16,19,20,21,8,9,10,11]),(24,[14,33,34,35,18,19,16,17,0,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,8,9,10,11,12,13])] (CT.sz)) (CT.cl [[8,25],[9],[10],[16],[20],[21],[24]]))))) (CT.br 14 (CT.kl [(22,[14,23,22,21,0,1,2,3,4,5,6,7,8,19,16,15])] (CT.br 15 (CT.kl [(24,[14,33,34,35,18,19,16,17,0,21,8,9,10,11,12,13])] (CT.br 16 (CT.kl [(8,[4,23,24,25,26,27,28,29,8,21,20,19,0,1,2,3]),(9,[4,25,26,27,28,29,8,21,20,19,16,17,0,1,2,3]),(10,[4,33,32,31,30,29,8,21,20,19,16,17,0,1,2,3]),(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,21,20,19,0,17,16,15,14,13])] (CT.sz)) (CT.sz))) (CT.br 16 (CT.kl [(8,[4,23,24,25,26,27,28,29,8,19,20,21,0,1,2,3]),(20,[12,25,26,27,28,29,8,19,20,21,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,19,20,21,0,17,16,15,14,13])] (CT.sz)) (CT.cl [[5,24],[8],[9],[10],[20],[21],[29]])))) (CT.br 15 (CT.kl [(7,[2,35,18,19,16,15,14,13,12,11,10,9,8,21,0,1]),(24,[14,33,34,35,18,19,16,17,0,21,8,9,10,11,12,13])] (CT.cl [[8,25],[9],[10],[16],[20],[21],[29]])) (CT.br 29 (CT.cl [[5,24],[7,8],[9],[10],[16],[20],[21]]) (CT.br 7 (CT.kl [(20,[12,25,24,23,22,21,0,1,2,35,18,19,16,15,14,13])] (CT.sz)) (CT.cl [[5,24],[8,25],[9],[10],[16],[20],[21],[22]])))))))))) (CT.br 27 (CT.br 28 (CT.cl [[2,22],[7,23],[11],[15],[20],[29]]) (CT.br 2 (CT.kl [(16,[8,29,30,31,0,19,20,21,16,15,14,13,12,11,10,9]),(20,[12,25,26,27,28,29,30,31,0,19,20,21,16,15,14,13])] (CT.br 1 (CT.kl [(25,[14,35,18,19,0,29,28,27,26,25,24,23,22,21,16,15])] (CT.cl [[9],[10],[11],[15],[18,29],[23]])) (CT.cl [[5,11],[7,18],[9],[10],[15],[23],[25,29]]))) (CT.br 18 (CT.kl [(10,[4,33,34,35,18,19,0,17,16,21,10,9,8,7,6,5]),(16,[8,29,30,31,32,33,34,35,18,19,0,17,16,21,10,9])] (CT.cl [[1,5],[9],[11,22],[14,25],[15],[20],[23]])) (CT.br 1 (CT.kl [(25,[14,35,18,19,0,29,28,27,26,25,24,23,22,21,16,15])] (CT.br 29 (CT.kl [(11,[4,35,34,33,32,31,30,29,16,21,20,19,0,1,2,3])] (CT.br 14 (CT.kl [(9,[4,25,26,27,28,29,16,17,0,21,20,19,8,7,6,5]),(10,[4,33,32,31,30,29,16,17,0,21,20,19,8,7,6,5]),(20,[12,25,26,27,28,29,16,17,0,21,20,19,8,9,10,11]),(21,[12,33,32,31,30,29,16,17,0,21,20,19,8,9,10,11]),(23,[14,25,26,27,28,29,16,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 15 (CT.kl [(9,[4,25,26,27,28,29,16,17,0,19,20,21,8,7,6,5]),(10,[4,33,32,31,30,29,16,17,0,19,20,21,8,7,6,5]),(20,[12,25,26,27,28,29,16,17,0,19,20,21,8,9,10,11]),(21,[12,33,32,31,30,29,16,17,0,19,20,21,8,9,10,11]),(23,[14,25,26,27,28,29,16,17,0,21,8,9,10,11,12,13])] (CT.sz)) (CT.sz)))) (CT.br 15 (CT.kl [(11,[4,35,34,33,32,31,30,29,0,19,20,21,8,7,6,5]),(23,[14,25,26,27,28,29,0,19,20,21,8,9,10,11,12,13])] (CT.sz)) (CT.br 14 (CT.kl [(9,[4,25,26,27,28,29,0,17,16,21,20,19,8,7,6,5]),(10,[4,33,32,31,30,29,0,17,16,21,20,19,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,20,19,8,7,6,5]),(20,[12,25,26,27,28,29,0,17,16,21,20,19,8,9,10,11]),(21,[12,33,32,31,30,29,0,17,16,21,20,19,8,9,10,11]),(22,[14,23,24,25,26,27,28,29,0,19,8,9,10,11,12,13]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.cl [[9],[10],[11,22],[16],[20],[21],[23]]))))) (CT.br 14 (CT.kl [(5,[2,23,22,21,16,15,14,13,12,11,10,9,8,19,0,1]),(23,[14,25,24,23,22,21,16,17,0,19,8,9,10,11,12,13])] (CT.br 15 (CT.br 16 (CT.kl [(9,[4,25,26,27,28,29,8,19,20,21,16,17,0,1,2,3]),(10,[4,33,32,31,30,29,8,19,20,21,16,17,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,8,21,20,19,0,1,2,3]),(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,21,20,19,0,17,16,15,14,13])] (CT.sz)) (CT.sz)) (CT.cl [[9],[10],[11,22],[16],[20],[21],[29]]))) (CT.br 15 (CT.kl [(25,[14,35,18,19,0,1,2,3,4,5,6,7,8,21,16,15])] (CT.br 16 (CT.kl [(11,[4,35,34,33,32,31,30,29,8,21,20,19,0,1,2,3]),(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,21,20,19,0,17,16,15,14,13])] (CT.sz)) (CT.cl [[7,23],[9],[10],[11],[20],[21],[29]]))) (CT.br 29 (CT.cl [[5,11],[7,23],[9],[10],[16],[20],[21]]) (CT.br 5 (CT.kl [(21,[12,33,34,35,18,19,0,1,2,23,22,21,16,15,14,13])] (CT.sz)) (CT.cl [[7,23],[9],[10],[11,22],[16],[20],[21],[25]]))))))))) (CT.br 0 (CT.br 1 (CT.br 6 (CT.kl [(9,[4,25,26,27,0,19,18,35,34,33,32,31,30,29,2,3]),(13,[6,33,34,35,18,19,20,21,0,27,28,29,2,3,4,5]),(17,[10,19,20,21,0,27,28,29,2,3,4,5,6,7,8,9])] (CT.sz)) (CT.br 29 (CT.kl [(14,[8,19,20,21,0,27,28,29,16,15,14,13,12,11,10,9]),(21,[12,33,34,35,18,19,20,21,0,27,28,29,16,15,14,13]),(23,[14,25,26,27,0,19,18,35,34,33,32,31,30,29,16,15])] (CT.sz)) (CT.br 14 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,21,20,19,8,7,6,5]),(10,[4,33,32,31,30,29,28,27,0,21,20,19,8,7,6,5]),(21,[12,33,32,31,30,29,28,27,0,21,20,19,8,9,10,11]),(22,[14,23,24,25,26,27,28,29,0,19,8,9,10,11,12,13]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,28,27,0,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,27,28,29,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,27,28,29,8,7,6,5]),(21,[12,33,34,35,18,19,20,21,0,27,28,29,8,9,10,11]),(22,[14,23,22,21,20,19,0,27,28,29,8,9,10,11,12,13]),(23,[14,25,24,23,22,21,20,19,0,29,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,29,8,9,10,11,12,13])] (CT.sz)) (CT.br 17 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,19,10,9,8,7,6,5]),(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,28,27,0,19,10,9,8,7,6,5]),(13,[6,33,32,31,30,29,28,27,0,21,20,19,10,9,8,7]),(22,[14,23,24,25,26,27,28,29,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,28,27,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 19 (CT.kl [(8,[4,23,22,21,20,19,0,27,28,29,10,9,8,7,6,5]),(9,[4,25,24,23,22,21,20,19,0,29,10,9,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,29,10,9,8,7,6,5]),(13,[6,33,34,35,18,19,20,21,0,27,28,29,10,9,8,7]),(23,[14,25,24,23,22,21,20,19,0,27,28,29,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,27,28,29,10,11,12,13])] (CT.sz)) (CT.br 8 (CT.kl [(10,[4,33,34,35,18,19,20,21,0,29,28,27,26,25,24,23]),(13,[6,33,34,35,18,19,20,21,0,27,26,25,24,23,4,5])] (CT.sz)) (CT.sz)))))))) (CT.br 14 (CT.kl [(5,[2,23,24,25,26,27,0,21,20,19,8,7,6,5,4,3]),(10,[4,33,32,31,30,29,28,27,0,21,20,19,8,7,6,5]),(21,[12,33,32,31,30,29,28,27,0,21,20,19,8,9,10,11]),(22,[14,23,24,25,26,27,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,28,27,0,19,8,9,10,11,12,13]),(29,[16,29,28,27,0,21,20,19,8,9,10,11,12,13,14,15])] (CT.cl [[8],[9,30],[13],[16],[17],[19],[23]])) (CT.br 17 (CT.kl [(6,[2,29,28,27,0,21,20,19,10,9,8,7,6,5,4,3]),(8,[4,23,24,25,26,27,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,28,27,0,19,10,9,8,7,6,5]),(13,[6,33,32,31,30,29,28,27,0,21,20,19,10,9,8,7]),(24,[14,33,32,31,30,29,28,27,0,21,20,19,10,11,12,13]),(28,[16,23,24,25,26,27,0,21,20,19,10,11,12,13,14,15])] (CT.sz)) (CT.br 5 (CT.cl [[6,8],[7,30],[9],[10],[16],[21],[22,29]]) (CT.br 7 (CT.cl [[6,21],[9,28],[10],[13,29],[16],[22]]) (CT.br 28 (CT.cl [[6,8],[13,29],[19],[22,30],[23],[24]]) (CT.br 30 (CT.cl [[6,8],[13,29],[19],[21],[23],[24]]) (CT.br 6 (CT.kl [(9,[4,25,26,27,0,19,18,35,34,33,32,31,30,29,2,3]),(13,[6,33,34,35,18,19,20,21,0,27,28,29,2,3,4,5])] (CT.sz)) (CT.br 29 (CT.kl [(21,[12,33,34,35,18,19,20,21,0,27,28,29,16,15,14,13]),(23,[14,25,26,27,0,19,18,35,34,33,32,31,30,29,16,15])] (CT.sz)) (CT.br 8 (CT.kl [(13,[6,33,34,35,18,19,20,21,0,27,26,25,24,23,4,5]),(19,[10,29,28,27,0,19,20,21,22,23,4,5,6,7,8,9])] (CT.sz)) (CT.br 9 (CT.kl [(10,[4,33,32,31,30,29,28,27,0,19,20,21,22,23,24,25]),(13,[6,33,32,31,30,29,28,27,0,21,22,23,24,25,4,5]),(16,[8,29,28,27,0,19,20,21,22,23,24,25,4,5,6,7]),(19,[10,29,28,27,0,21,22,23,24,25,4,5,6,7,8,9])] (CT.sz)) (CT.sz)))))))))))) (CT.br 2 (CT.br 1 (CT.br 6 (CT.kl [(10,[4,33,32,31,0,21,22,23,24,25,26,27,28,29,2,3]),(12,[6,25,24,23,22,21,20,19,0,31,30,29,2,3,4,5]),(18,[10,21,20,19,0,31,30,29,2,3,4,5,6,7,8,9])] (CT.sz)) (CT.br 29 (CT.kl [(15,[8,21,20,19,0,31,30,29,16,15,14,13,12,11,10,9]),(20,[12,25,24,23,22,21,20,19,0,31,30,29,16,15,14,13]),(24,[14,33,32,31,0,21,22,23,24,25,26,27,28,29,16,15])] (CT.sz)) (CT.br 15 (CT.kl [(9,[4,25,26,27,28,29,30,31,0,19,20,21,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,19,20,21,8,7,6,5]),(20,[12,25,26,27,28,29,30,31,0,19,20,21,8,9,10,11]),(23,[14,25,26,27,28,29,30,31,0,21,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,19,20,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,31,30,29,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,31,30,29,8,7,6,5]),(20,[12,25,24,23,22,21,20,19,0,31,30,29,8,9,10,11]),(23,[14,25,24,23,22,21,20,19,0,29,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,29,8,9,10,11,12,13]),(25,[14,35,18,19,20,21,0,31,30,29,8,9,10,11,12,13])] (CT.sz)) (CT.br 18 (CT.kl [(9,[4,25,26,27,28,29,30,31,0,21,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,19,20,21,10,9,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,30,31,0,19,20,21,10,9,8,7]),(23,[14,25,26,27,28,29,30,31,0,19,20,21,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,19,20,21,10,11,12,13])] (CT.sz)) (CT.br 19 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,29,10,9,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,29,10,9,8,7,6,5]),(11,[4,35,18,19,20,21,0,31,30,29,10,9,8,7,6,5]),(12,[6,25,24,23,22,21,20,19,0,31,30,29,10,9,8,7]),(23,[14,25,24,23,22,21,20,19,0,31,30,29,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,31,30,29,10,11,12,13])] (CT.sz)) (CT.br 9 (CT.kl [(10,[4,33,34,35,18,19,20,21,0,31,30,29,28,27,26,25]),(11,[4,35,34,33,32,31,30,29,0,19,20,21,22,23,24,25])] (CT.sz)) (CT.sz)))))))) (CT.br 15 (CT.kl [(7,[2,35,34,33,32,31,0,19,20,21,8,7,6,5,4,3]),(9,[4,25,26,27,28,29,30,31,0,19,20,21,8,7,6,5]),(20,[12,25,26,27,28,29,30,31,0,19,20,21,8,9,10,11]),(23,[14,25,26,27,28,29,30,31,0,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,0,19,20,21,8,9,10,11,12,13]),(29,[16,29,30,31,0,19,20,21,8,9,10,11,12,13,14,15])] (CT.cl [[10,28],[11],[12],[16],[18],[19],[24]])) (CT.br 18 (CT.kl [(6,[2,29,30,31,0,19,20,21,10,9,8,7,6,5,4,3]),(9,[4,25,26,27,28,29,30,31,0,21,10,9,8,7,6,5]),(11,[4,35,34,33,32,31,0,19,20,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,30,31,0,19,20,21,10,9,8,7]),(23,[14,25,26,27,28,29,30,31,0,19,20,21,10,11,12,13]),(30,[16,35,34,33,32,31,0,19,20,21,10,11,12,13,14,15])] (CT.sz)) (CT.br 5 (CT.cl [[6,20],[7,12],[9,30],[10],[16],[25,29]]) (CT.br 7 (CT.cl [[6,11],[9,28],[10],[16],[20],[25,29]]) (CT.br 28 (CT.cl [[6,11],[12,29],[19],[20,30],[23],[24]]) (CT.br 30 (CT.cl [[6,11],[12,29],[19],[23],[24],[25]]) (CT.br 6 (CT.kl [(10,[4,33,32,31,0,21,22,23,24,25,26,27,28,29,2,3]),(12,[6,25,24,23,22,21,20,19,0,31,30,29,2,3,4,5])] (CT.sz)) (CT.br 29 (CT.kl [(20,[12,25,24,23,22,21,20,19,0,31,30,29,16,15,14,13]),(24,[14,33,32,31,0,21,22,23,24,25,26,27,28,29,16,15])] (CT.sz)) (CT.br 9 (CT.kl [(10,[4,33,34,35,18,19,20,21,0,31,30,29,28,27,26,25]),(16,[8,29,30,31,0,19,20,21,22,23,24,25,4,5,6,7]),(19,[10,29,30,31,0,21,22,23,24,25,4,5,6,7,8,9])] (CT.sz)) (CT.br 10 (CT.kl [(12,[6,25,26,27,28,29,30,31,0,19,18,35,34,33,4,5]),(16,[8,29,30,31,0,21,20,19,18,35,34,33,4,5,6,7]),(19,[10,29,30,31,0,19,18,35,34,33,4,5,6,7,8,9])] (CT.sz)) (CT.sz)))))))))))) (CT.br 14 (CT.br 15 (CT.br 17 (CT.kl [(21,[12,33,34,35,18,19,10,9,8,21,0,17,16,15,14,13])] (CT.br 18 (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(9,[4,25,26,27,28,29,8,9,10,21,20,19,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,21,20,19,0,1,2,3]),(23,[14,25,26,27,28,29,8,9,10,21,20,19,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz))) (CT.br 1 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,21,20,19,8,7,6,5]),(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(8,[4,23,24,25,26,27,28,29,8,21,20,19,0,1,2,3]),(9,[4,25,26,27,28,29,8,9,10,19,20,21,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,19,20,21,0,1,2,3]),(23,[14,25,26,27,28,29,8,9,10,19,20,21,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,19,20,21,0,17,16,15])] (CT.sz)) (CT.sz))))) (CT.br 18 (CT.kl [(20,[12,25,24,23,22,21,10,9,8,19,0,17,16,15,14,13])] (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,19,20,21,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,19,20,21,10,9,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,20,19,8,7,6,5]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(9,[4,25,26,27,28,29,8,9,10,21,20,19,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,21,20,19,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,8,21,20,19,0,1,2,3]),(23,[14,25,26,27,28,29,8,9,10,21,20,19,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz)))) (CT.br 1 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,21,20,19,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,20,19,8,7,6,5]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.br 16 (CT.kl [(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(21,[12,33,34,35,18,19,20,21,8,29,0,17,16,15,14,13])] (CT.sz)) (CT.sz))) (CT.br 16 (CT.kl [(8,[4,23,24,25,26,27,28,29,8,21,20,19,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,8,21,20,19,0,1,2,3]),(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,21,20,19,0,17,16,15,14,13])] (CT.sz)) (CT.br 8 (CT.kl [(19,[10,29,28,27,26,25,24,23,4,3,2,1,0,21,8,9]),(20,[12,25,24,23,4,5,6,7,8,21,0,17,16,15,14,13]),(23,[14,25,24,23,4,5,6,7,8,21,20,19,0,17,16,15]),(29,[16,29,28,27,26,25,24,23,4,5,6,7,8,21,0,17])] (CT.sz)) (CT.br 9 (CT.kl [(19,[10,29,28,27,26,25,4,3,2,1,0,21,20,19,8,9]),(20,[12,25,4,5,6,7,8,21,20,19,0,17,16,15,14,13]),(23,[14,25,4,3,2,1,0,21,20,19,8,9,10,11,12,13]),(29,[16,29,28,27,26,25,4,5,6,7,8,21,20,19,0,17])] (CT.sz)) (CT.br 10 (CT.kl [(19,[10,29,30,31,32,33,4,3,2,1,0,21,20,19,8,9]),(21,[12,33,4,5,6,7,8,21,20,19,0,17,16,15,14,13]),(24,[14,33,4,3,2,1,0,21,20,19,8,9,10,11,12,13]),(29,[16,29,30,31,32,33,4,5,6,7,8,21,20,19,0,17])] (CT.sz)) (CT.sz)))))))) (CT.br 17 (CT.br 18 (CT.kl [(13,[6,33,34,35,18,19,8,9,10,21,0,1,2,3,4,5])] (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,21,20,19,10,11,12,13]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(9,[4,25,26,27,28,29,8,9,10,21,20,19,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,21,20,19,0,1,2,3]),(22,[14,23,24,25,26,27,28,29,8,19,20,21,10,11,12,13]),(23,[14,25,26,27,28,29,8,9,10,21,20,19,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz)))) (CT.br 1 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,21,20,19,8,7,6,5]),(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,21,20,19,10,11,12,13]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(8,[4,23,24,25,26,27,28,29,8,19,20,21,0,1,2,3]),(9,[4,25,26,27,28,29,8,9,10,19,20,21,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,19,20,21,0,1,2,3]),(13,[6,33,32,31,30,29,8,19,20,21,0,1,2,3,4,5]),(21,[12,33,32,31,30,29,8,19,20,21,0,17,16,15,14,13]),(22,[14,23,24,25,26,27,28,29,8,19,20,21,0,17,16,15]),(23,[14,25,26,27,28,29,8,9,10,19,20,21,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,19,20,21,0,17,16,15])] (CT.sz)) (CT.br 19 (CT.kl [(8,[4,23,24,25,26,27,28,29,10,19,20,21,0,1,2,3]),(9,[4,25,26,27,28,29,10,9,8,19,20,21,0,1,2,3]),(10,[4,33,32,31,30,29,10,9,8,19,20,21,0,1,2,3]),(13,[6,33,32,31,30,29,10,19,20,21,0,1,2,3,4,5]),(21,[12,33,32,31,30,29,10,19,20,21,0,17,16,15,14,13]),(22,[14,23,24,25,26,27,28,29,10,19,20,21,0,17,16,15]),(23,[14,25,26,27,28,29,10,9,8,19,20,21,0,17,16,15]),(24,[14,33,32,31,30,29,10,9,8,19,20,21,0,17,16,15])] (CT.sz)) (CT.br 8 (CT.kl [(22,[14,23,4,5,6,7,8,9,10,19,20,21,0,17,16,15]),(23,[14,25,24,23,4,5,6,7,8,19,20,21,0,17,16,15])] (CT.sz)) (CT.sz)))))) (CT.br 18 (CT.kl [(13,[6,33,34,35,18,19,8,9,10,21,0,1,2,3,4,5]),(20,[12,25,24,23,22,21,10,9,8,19,0,17,16,15,14,13])] (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,19,20,21,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,19,20,21,10,9,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,20,19,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,19,20,21,10,11,12,13]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(5,[2,23,24,25,26,27,28,29,8,9,10,21,20,19,0,1]),(9,[4,25,26,27,28,29,8,9,10,21,20,19,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,21,20,19,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,8,19,20,21,0,1,2,3]),(22,[14,23,24,25,26,27,28,29,8,19,20,21,10,11,12,13]),(23,[14,25,26,27,28,29,8,9,10,21,20,19,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.cl [[5,11],[9,30],[10],[19],[22],[23],[24]])))) (CT.br 1 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,21,20,19,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,20,19,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,19,8,9,10,11,12,13]),(23,[14,25,26,27,28,29,0,21,20,19,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,21,20,19,8,9,10,11,12,13])] (CT.cl [[9],[10],[13,20],[16],[19],[21],[29]])) (CT.br 16 (CT.kl [(8,[4,23,24,25,26,27,28,29,8,19,20,21,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,8,19,20,21,0,1,2,3]),(13,[6,33,32,31,30,29,8,19,20,21,0,1,2,3,4,5]),(20,[12,25,26,27,28,29,8,19,20,21,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,19,20,21,0,17,16,15,14,13]),(22,[14,23,24,25,26,27,28,29,8,19,20,21,0,17,16,15])] (CT.sz)) (CT.br 5 (CT.cl [[8],[9,30],[10],[20],[21],[22,29]]) (CT.br 30 (CT.cl [[8],[11],[13,29],[19],[21],[23],[24]]) (CT.br 13 (CT.kl [(19,[10,29,30,31,32,33,6,5,4,3,2,1,0,19,8,9]),(21,[12,33,6,5,4,3,2,1,0,21,20,19,8,9,10,11]),(24,[14,33,6,5,4,3,2,1,0,19,8,9,10,11,12,13])] (CT.sz)) (CT.br 22 (CT.kl [(8,[4,23,14,13,12,11,10,9,8,19,20,21,0,1,2,3]),(9,[4,25,24,23,14,15,16,17,0,21,20,19,8,7,6,5]),(19,[10,29,28,27,26,25,24,23,14,15,16,17,0,19,8,9]),(20,[12,25,24,23,14,15,16,17,0,21,20,19,8,9,10,11])] (CT.sz)) (CT.br 8 (CT.kl [(19,[10,29,28,27,26,25,24,23,4,3,2,1,0,19,8,9]),(20,[12,25,24,23,4,5,6,7,8,19,0,17,16,15,14,13]),(23,[14,25,24,23,4,5,6,7,8,19,20,21,0,17,16,15]),(29,[16,29,28,27,26,25,24,23,4,5,6,7,8,19,0,17])] (CT.sz)) (CT.br 9 (CT.kl [(19,[10,29,28,27,26,25,4,3,2,1,0,21,20,19,8,9]),(20,[12,25,4,5,6,7,8,19,20,21,0,17,16,15,14,13]),(23,[14,25,4,3,2,1,0,21,20,19,8,9,10,11,12,13]),(29,[16,29,28,27,26,25,4,5,6,7,8,19,20,21,0,17])] (CT.sz)) (CT.sz)))))))))))) (CT.br 15 (CT.br 18 (CT.br 17 (CT.kl [(12,[6,25,24,23,22,21,8,9,10,19,0,1,2,3,4,5])] (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(23,[14,25,26,27,28,29,0,19,20,21,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,19,20,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(9,[4,25,26,27,28,29,8,9,10,21,20,19,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,21,20,19,0,1,2,3]),(23,[14,25,26,27,28,29,8,9,10,21,20,19,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,21,20,19,0,17,16,15]),(25,[14,35,34,33,32,31,30,29,8,21,20,19,10,11,12,13])] (CT.sz)) (CT.sz)))) (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,19,20,21,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,19,20,21,10,9,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,10,9,8,7,6,5]),(23,[14,25,26,27,28,29,0,19,20,21,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,19,20,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,8,9,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(9,[4,25,26,27,28,29,8,9,10,21,20,19,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,21,20,19,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,8,21,20,19,0,1,2,3]),(12,[6,25,26,27,28,29,8,21,20,19,0,1,2,3,4,5]),(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(23,[14,25,26,27,28,29,8,9,10,21,20,19,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,21,20,19,0,17,16,15]),(25,[14,35,34,33,32,31,30,29,8,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 19 (CT.kl [(9,[4,25,26,27,28,29,10,9,8,21,20,19,0,1,2,3]),(10,[4,33,32,31,30,29,10,9,8,21,20,19,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,10,21,20,19,0,1,2,3]),(12,[6,25,26,27,28,29,10,21,20,19,0,1,2,3,4,5]),(20,[12,25,26,27,28,29,10,21,20,19,0,17,16,15,14,13]),(23,[14,25,26,27,28,29,10,9,8,21,20,19,0,17,16,15]),(24,[14,33,32,31,30,29,10,9,8,21,20,19,0,17,16,15]),(25,[14,35,34,33,32,31,30,29,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 9 (CT.kl [(20,[12,25,4,5,6,7,8,21,20,19,0,17,16,15,14,13]),(23,[14,25,4,5,6,7,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz)))))) (CT.br 17 (CT.kl [(12,[6,25,24,23,22,21,8,9,10,19,0,1,2,3,4,5]),(21,[12,33,34,35,18,19,10,9,8,21,0,17,16,15,14,13])] (CT.br 1 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,19,20,21,8,7,6,5]),(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(23,[14,25,26,27,28,29,0,19,20,21,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,19,20,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 16 (CT.kl [(7,[2,35,34,33,32,31,30,29,8,9,10,19,20,21,0,1]),(8,[4,23,24,25,26,27,28,29,8,21,20,19,0,1,2,3]),(9,[4,25,26,27,28,29,8,9,10,19,20,21,0,1,2,3]),(10,[4,33,32,31,30,29,8,9,10,19,20,21,0,1,2,3]),(23,[14,25,26,27,28,29,8,9,10,19,20,21,0,17,16,15]),(24,[14,33,32,31,30,29,8,9,10,19,20,21,0,17,16,15]),(25,[14,35,34,33,32,31,30,29,8,21,20,19,10,11,12,13])] (CT.sz)) (CT.cl [[7,8],[9,28],[10],[19],[23],[24],[25]])))) (CT.br 1 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,19,20,21,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,19,20,21,8,7,6,5]),(23,[14,25,26,27,28,29,0,19,20,21,8,9,10,11,12,13]),(24,[14,33,32,31,30,29,0,19,20,21,8,9,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,8,9,10,11,12,13])] (CT.cl [[9],[10],[12,21],[16],[19],[20],[29]])) (CT.br 16 (CT.kl [(8,[4,23,24,25,26,27,28,29,8,21,20,19,0,1,2,3]),(11,[4,35,34,33,32,31,30,29,8,21,20,19,0,1,2,3]),(12,[6,25,26,27,28,29,8,21,20,19,0,1,2,3,4,5]),(20,[12,25,26,27,28,29,8,21,20,19,0,17,16,15,14,13]),(21,[12,33,32,31,30,29,8,21,20,19,0,17,16,15,14,13]),(25,[14,35,34,33,32,31,30,29,8,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 7 (CT.cl [[9,28],[10],[11],[20],[21],[25,29]]) (CT.br 28 (CT.cl [[8],[11],[12,29],[19],[20],[23],[24]]) (CT.br 12 (CT.kl [(19,[10,29,28,27,26,25,6,5,4,3,2,1,0,21,8,9]),(20,[12,25,6,5,4,3,2,1,0,19,20,21,8,9,10,11]),(23,[14,25,6,5,4,3,2,1,0,21,8,9,10,11,12,13])] (CT.sz)) (CT.br 25 (CT.kl [(10,[4,33,34,35,14,15,16,17,0,19,20,21,8,7,6,5]),(11,[4,35,14,13,12,11,10,9,8,21,20,19,0,1,2,3]),(19,[10,29,30,31,32,33,34,35,14,15,16,17,0,21,8,9]),(21,[12,33,34,35,14,15,16,17,0,19,20,21,8,9,10,11])] (CT.sz)) (CT.br 8 (CT.kl [(19,[10,29,28,27,26,25,24,23,4,3,2,1,0,21,8,9]),(20,[12,25,24,23,4,5,6,7,8,21,0,17,16,15,14,13]),(23,[14,25,24,23,4,5,6,7,8,21,20,19,0,17,16,15]),(29,[16,29,28,27,26,25,24,23,4,5,6,7,8,21,0,17])] (CT.sz)) (CT.br 9 (CT.kl [(19,[10,29,28,27,26,25,4,3,2,1,0,19,20,21,8,9]),(20,[12,25,4,5,6,7,8,21,20,19,0,17,16,15,14,13]),(23,[14,25,4,3,2,1,0,19,20,21,8,9,10,11,12,13]),(29,[16,29,28,27,26,25,4,5,6,7,8,21,20,19,0,17])] (CT.sz)) (CT.sz))))))))))) (CT.br 17 (CT.br 18 (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,21,20,19,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,20,19,10,11,12,13])] (CT.br 19 (CT.kl [(12,[6,25,26,27,28,29,10,21,20,19,0,1,2,3,4,5]),(13,[6,33,34,35,18,19,20,21,10,29,0,1,2,3,4,5])] (CT.sz)) (CT.sz))) (CT.br 19 (CT.kl [(12,[6,25,26,27,28,29,10,21,20,19,0,1,2,3,4,5]),(13,[6,33,32,31,30,29,10,21,20,19,0,1,2,3,4,5]),(22,[14,23,24,25,26,27,28,29,10,21,20,19,0,17,16,15]),(25,[14,35,34,33,32,31,30,29,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 6 (CT.kl [(9,[4,25,26,27,28,29,2,1,0,21,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,2,1,0,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,21,20,19,10,9,8,7]),(22,[14,23,24,25,26,27,28,29,2,1,0,21,10,11,12,13]),(23,[14,25,26,27,28,29,2,1,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,21,20,19,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,2,1,0,21,10,11,12,13])] (CT.sz)) (CT.br 9 (CT.kl [(16,[8,29,28,27,26,25,4,3,2,1,0,21,20,19,10,9]),(22,[14,23,24,25,4,5,6,7,8,9,10,21,0,17,16,15]),(23,[14,25,4,5,6,7,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 10 (CT.kl [(16,[8,29,30,31,32,33,4,3,2,1,0,21,20,19,10,9]),(24,[14,33,4,5,6,7,8,9,10,21,20,19,0,17,16,15]),(25,[14,35,34,33,4,5,6,7,8,9,10,21,0,17,16,15])] (CT.sz)) (CT.sz)))))) (CT.br 1 (CT.kl [(8,[4,23,24,25,26,27,28,29,0,19,10,9,8,7,6,5]),(9,[4,25,26,27,28,29,0,21,20,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,21,20,19,10,9,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,21,20,19,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,21,20,19,10,11,12,13])] (CT.cl [[6,21],[12],[13],[16],[19],[23],[24]])) (CT.br 19 (CT.kl [(8,[4,23,24,25,26,27,28,29,10,19,20,21,0,1,2,3]),(12,[6,25,26,27,28,29,10,19,20,21,0,1,2,3,4,5]),(13,[6,33,32,31,30,29,10,19,20,21,0,1,2,3,4,5]),(21,[12,33,32,31,30,29,10,19,20,21,0,17,16,15,14,13]),(22,[14,23,24,25,26,27,28,29,10,19,20,21,0,17,16,15]),(25,[14,35,34,33,32,31,30,29,10,19,20,21,0,17,16,15])] (CT.sz)) (CT.br 28 (CT.cl [[6,8],[7,12],[13],[22],[23],[24]]) (CT.br 7 (CT.cl [[6,21],[9],[10],[13],[16],[22],[25]]) (CT.br 6 (CT.kl [(9,[4,25,26,27,28,29,2,1,0,19,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,2,1,0,19,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,21,20,19,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,21,20,19,10,9,8,7]),(22,[14,23,24,25,26,27,28,29,2,1,0,19,10,11,12,13]),(23,[14,25,26,27,28,29,2,1,0,21,20,19,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,21,20,19,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,2,1,0,19,10,11,12,13])] (CT.sz)) (CT.br 8 (CT.kl [(12,[6,25,24,23,4,3,2,1,0,21,20,19,10,9,8,7]),(16,[8,29,28,27,26,25,24,23,4,3,2,1,0,19,10,9]),(22,[14,23,4,5,6,7,8,9,10,19,20,21,0,17,16,15]),(23,[14,25,24,23,4,5,6,7,8,9,10,19,0,17,16,15])] (CT.sz)) (CT.br 12 (CT.kl [(16,[8,29,28,27,26,25,6,5,4,3,2,1,0,19,10,9]),(22,[14,23,24,25,6,7,8,9,10,19,20,21,0,17,16,15]),(23,[14,25,6,5,4,3,2,1,0,21,20,19,10,11,12,13])] (CT.sz)) (CT.br 9 (CT.kl [(16,[8,29,28,27,26,25,4,3,2,1,0,21,20,19,10,9]),(22,[14,23,24,25,4,5,6,7,8,9,10,19,0,17,16,15]),(23,[14,25,4,5,6,7,8,9,10,19,20,21,0,17,16,15])] (CT.sz)) (CT.sz)))))))))) (CT.br 18 (CT.br 1 (CT.kl [(9,[4,25,26,27,28,29,0,19,20,21,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,0,19,20,21,10,9,8,7,6,5]),(11,[4,35,34,33,32,31,30,29,0,21,10,9,8,7,6,5]),(22,[14,23,24,25,26,27,28,29,0,19,20,21,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,0,19,20,21,10,11,12,13])] (CT.cl [[6,20],[12],[13],[16],[19],[23],[24]])) (CT.br 19 (CT.kl [(11,[4,35,34,33,32,31,30,29,10,21,20,19,0,1,2,3]),(12,[6,25,26,27,28,29,10,21,20,19,0,1,2,3,4,5]),(13,[6,33,32,31,30,29,10,21,20,19,0,1,2,3,4,5]),(20,[12,25,26,27,28,29,10,21,20,19,0,17,16,15,14,13]),(22,[14,23,24,25,26,27,28,29,10,21,20,19,0,17,16,15]),(25,[14,35,34,33,32,31,30,29,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 30 (CT.cl [[5,11],[6],[12],[13],[23],[24],[25]]) (CT.br 5 (CT.cl [[6,20],[9],[10],[12],[16],[22],[25]]) (CT.br 6 (CT.kl [(9,[4,25,26,27,28,29,2,1,0,21,10,9,8,7,6,5]),(10,[4,33,32,31,30,29,2,1,0,21,10,9,8,7,6,5]),(12,[6,25,26,27,28,29,2,1,0,19,20,21,10,9,8,7]),(13,[6,33,32,31,30,29,2,1,0,19,20,21,10,9,8,7]),(22,[14,23,24,25,26,27,28,29,2,1,0,21,10,11,12,13]),(23,[14,25,26,27,28,29,2,1,0,19,20,21,10,11,12,13]),(24,[14,33,32,31,30,29,2,1,0,19,20,21,10,11,12,13]),(25,[14,35,34,33,32,31,30,29,2,1,0,21,10,11,12,13])] (CT.sz)) (CT.br 11 (CT.kl [(13,[6,33,34,35,4,3,2,1,0,19,20,21,10,9,8,7]),(16,[8,29,30,31,32,33,34,35,4,3,2,1,0,21,10,9]),(24,[14,33,34,35,4,5,6,7,8,9,10,21,0,17,16,15]),(25,[14,35,4,5,6,7,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 13 (CT.kl [(16,[8,29,30,31,32,33,6,5,4,3,2,1,0,21,10,9]),(24,[14,33,6,5,4,3,2,1,0,19,20,21,10,11,12,13]),(25,[14,35,34,33,6,7,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 9 (CT.kl [(16,[8,29,28,27,26,25,4,3,2,1,0,19,20,21,10,9]),(20,[12,25,4,5,6,7,8,9,10,21,0,17,16,15,14,13]),(22,[14,23,24,25,4,5,6,7,8,9,10,21,0,17,16,15]),(23,[14,25,4,5,6,7,8,9,10,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz))))))))) (CT.br 1 (CT.br 6 (CT.br 16 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,1,2,29,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,1,2,29,8,7,6,5]),(22,[14,23,22,21,20,19,0,1,2,29,8,9,10,11,12,13]),(23,[14,25,24,23,22,21,20,19,0,29,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,29,8,9,10,11,12,13]),(25,[14,35,18,19,20,21,0,1,2,29,8,9,10,11,12,13])] (CT.sz)) (CT.br 19 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,29,10,9,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,29,10,9,8,7,6,5]),(12,[6,25,24,23,22,21,20,19,0,1,2,29,10,9,8,7]),(13,[6,33,34,35,18,19,20,21,0,1,2,29,10,9,8,7]),(23,[14,25,24,23,22,21,20,19,0,1,2,29,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,1,2,29,10,11,12,13])] (CT.sz)) (CT.br 9 (CT.kl [(10,[4,33,34,35,18,19,20,21,0,1,2,29,28,27,26,25]),(13,[6,33,34,35,18,19,20,21,0,29,28,27,26,25,4,5])] (CT.sz)) (CT.sz)))) (CT.br 29 (CT.br 16 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,17,16,29,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,17,16,29,8,7,6,5]),(20,[12,25,24,23,22,21,20,19,0,17,16,29,8,9,10,11]),(21,[12,33,34,35,18,19,20,21,0,17,16,29,8,9,10,11]),(23,[14,25,24,23,22,21,20,19,0,29,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,29,8,9,10,11,12,13])] (CT.sz)) (CT.br 19 (CT.kl [(8,[4,23,22,21,20,19,0,17,16,29,10,9,8,7,6,5]),(9,[4,25,24,23,22,21,20,19,0,29,10,9,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,29,10,9,8,7,6,5]),(11,[4,35,18,19,20,21,0,17,16,29,10,9,8,7,6,5]),(23,[14,25,24,23,22,21,20,19,0,17,16,29,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,17,16,29,10,11,12,13])] (CT.sz)) (CT.br 8 (CT.kl [(10,[4,33,34,35,18,19,20,21,0,29,28,27,26,25,24,23]),(11,[4,35,34,33,32,31,30,29,16,17,0,19,20,21,22,23])] (CT.sz)) (CT.sz)))) (CT.br 16 (CT.kl [(23,[14,25,24,23,22,21,20,19,0,29,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,29,8,9,10,11,12,13])] (CT.cl [[8,25],[9],[10],[11,22],[12,21],[13,20],[19]])) (CT.br 19 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,29,10,9,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,29,10,9,8,7,6,5])] (CT.cl [[8,25],[11,22],[12,21],[13,20],[23],[24]])) (CT.cl [[8,25],[9],[10],[11,22],[12,21],[13,20],[23],[24]]))))) (CT.br 5 (CT.br 6 (CT.cl [[7,12],[9,30],[10],[16],[22],[25]]) (CT.cl [[7,8],[9,30],[10],[12,21],[16],[20],[22,29],[25]])) (CT.br 7 (CT.cl [[6,11],[9,28],[10],[13,20],[16],[21],[22,29],[25]]) (CT.br 6 (CT.br 16 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,1,2,29,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,1,2,29,8,7,6,5]),(22,[14,23,22,21,20,19,0,1,2,29,8,9,10,11,12,13]),(23,[14,25,24,23,22,21,0,1,2,29,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,0,1,2,29,8,9,10,11,12,13]),(25,[14,35,18,19,20,21,0,1,2,29,8,9,10,11,12,13])] (CT.sz)) (CT.br 19 (CT.kl [(9,[4,25,24,23,22,21,0,1,2,29,10,9,8,7,6,5]),(10,[4,33,34,35,18,19,0,1,2,29,10,9,8,7,6,5]),(12,[6,25,24,23,22,21,20,19,0,1,2,29,10,9,8,7]),(13,[6,33,34,35,18,19,20,21,0,1,2,29,10,9,8,7]),(23,[14,25,24,23,22,21,20,19,0,1,2,29,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,1,2,29,10,11,12,13]),(28,[16,23,22,21,20,19,0,1,2,29,10,11,12,13,14,15]),(30,[16,35,18,19,20,21,0,1,2,29,10,11,12,13,14,15])] (CT.sz)) (CT.cl [[9,28],[10,30],[12],[13],[22],[23],[24],[25]]))) (CT.br 28 (CT.cl [[8],[11,22],[12,29],[13,20],[19],[23],[24],[30]]) (CT.br 30 (CT.cl [[8,25],[11],[12,21],[13,29],[19],[23],[24]]) (CT.br 29 (CT.br 16 (CT.kl [(9,[4,25,24,23,22,21,20,19,0,17,16,29,8,7,6,5]),(10,[4,33,34,35,18,19,20,21,0,17,16,29,8,7,6,5]),(20,[12,25,24,23,22,21,20,19,0,17,16,29,8,9,10,11]),(21,[12,33,34,35,18,19,20,21,0,17,16,29,8,9,10,11]),(23,[14,25,24,23,22,21,0,17,16,29,8,9,10,11,12,13]),(24,[14,33,34,35,18,19,0,17,16,29,8,9,10,11,12,13])] (CT.sz)) (CT.br 19 (CT.kl [(8,[4,23,22,21,20,19,0,17,16,29,10,9,8,7,6,5]),(9,[4,25,24,23,22,21,0,17,16,29,10,9,8,7,6,5]),(10,[4,33,34,35,18,19,0,17,16,29,10,9,8,7,6,5]),(11,[4,35,18,19,20,21,0,17,16,29,10,9,8,7,6,5]),(23,[14,25,24,23,22,21,20,19,0,17,16,29,10,11,12,13]),(24,[14,33,34,35,18,19,20,21,0,17,16,29,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.br 8 (CT.br 11 (CT.kl [(20,[12,25,24,23,4,35,18,19,20,21,0,17,16,15,14,13]),(21,[12,33,34,35,4,23,22,21,20,19,0,17,16,15,14,13])] (CT.br 9 (CT.kl [(24,[14,33,34,35,4,25,24,23,22,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz))) (CT.br 9 (CT.br 12 (CT.kl [(13,[6,33,34,35,18,19,20,21,0,1,2,3,4,23,24,25]),(20,[12,25,6,5,4,23,22,21,20,19,0,17,16,15,14,13])] (CT.sz)) (CT.br 20 (CT.kl [(10,[4,33,34,35,18,19,20,21,0,17,16,15,14,13,12,25]),(21,[12,33,34,35,18,19,20,21,0,1,2,3,4,23,24,25]),(24,[14,33,34,35,18,19,20,21,0,1,2,3,4,25,12,13])] (CT.sz)) (CT.br 10 (CT.kl [(21,[12,33,4,25,24,23,22,21,20,19,0,17,16,15,14,13]),(22,[14,23,24,25,4,33,34,35,18,19,20,21,0,17,16,15]),(23,[14,25,24,23,4,33,34,35,18,19,20,21,0,17,16,15])] (CT.sz)) (CT.sz)))) (CT.cl [[10],[12,21],[13,20],[16],[19],[22],[23],[24]]))) (CT.br 11 (CT.br 9 (CT.kl [(21,[12,33,34,35,4,25,24,23,22,21,0,17,16,15,14,13]),(24,[14,33,34,35,4,25,24,23,22,21,20,19,0,17,16,15])] (CT.cl [[10],[12],[13,20],[16],[19],[23],[25]])) (CT.cl [[10],[12,21],[13,20],[16],[19],[23],[24],[25]])) (CT.br 12 (CT.br 13 (CT.kl [(22,[14,23,24,25,6,33,34,35,18,19,20,21,0,17,16,15]),(25,[14,35,34,33,6,25,24,23,22,21,20,19,0,17,16,15])] (CT.sz)) (CT.br 9 (CT.br 10 (CT.kl [(20,[12,25,6,5,4,33,34,35,18,19,0,17,16,15,14,13]),(22,[14,23,24,25,6,5,4,33,34,35,18,19,0,17,16,15]),(23,[14,25,6,5,4,33,34,35,18,19,20,21,0,17,16,15]),(24,[14,33,4,5,6,25,24,23,22,21,20,19,0,17,16,15]),(25,[14,35,34,33,4,25,24,23,22,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz)) (CT.sz))) (CT.br 13 (CT.br 10 (CT.br 9 (CT.kl [(21,[12,33,6,5,4,25,24,23,22,21,0,17,16,15,14,13]),(22,[14,23,24,25,4,33,34,35,18,19,20,21,0,17,16,15]),(23,[14,25,4,5,6,33,34,35,18,19,20,21,0,17,16,15]),(24,[14,33,6,5,4,25,24,23,22,21,20,19,0,17,16,15]),(25,[14,35,34,33,6,5,4,25,24,23,22,21,0,17,16,15])] (CT.sz)) (CT.sz)) (CT.sz)) (CT.br 9 (CT.br 10 (CT.kl [(20,[12,25,4,33,34,35,18,19,20,21,0,17,16,15,14,13]),(21,[12,33,4,25,24,23,22,21,20,19,0,17,16,15,14,13]),(22,[14,23,24,25,4,33,34,35,18,19,20,21,0,17,16,15]),(25,[14,35,34,33,4,25,24,23,22,21,20,19,0,17,16,15])] (CT.sz)) (CT.sz)) (CT.sz))))))))))))))))))))))

private def pts_m8g3 : List (ℕ × ℕ) := [(0,4),(0,6),(0,8),(1,1),(1,2),(1,4),(1,5),(1,7),(1,8),(2,1),(2,2),(2,6),(3,0),(3,3),(3,6),(4,4),(4,8),(5,4),(5,8),(6,0),(6,3),(6,6),(7,1),(7,2),(7,6),(8,1),(8,2),(8,4),(8,5),(8,7),(8,8)]
private def cwits_m8g3 : List (ℕ × ℕ × List ℕ) :=
  [(3, 6, [2,29,30,31,32,33,34,35,18,19,0,25,24,23,22,21]),
   (3, 11, [4,31,32,33,34,35,18,19,0,25,24,23,22,21,2,3]),
   (3, 16, [8,35,18,19,0,25,24,23,22,21,2,3,4,5,6,7]),
   (4, 7, [2,33,32,31,30,29,28,27,26,25,0,19,20,21,22,23]),
   (4, 11, [4,31,30,29,28,27,26,25,0,19,20,21,22,23,2,3]),
   (4, 15, [8,27,26,25,0,19,20,21,22,23,2,3,4,5,6,7]),
   (5, 14, [6,31,32,33,34,35,18,19,0,25,26,27,2,3,4,5]),
   (5, 18, [10,35,18,19,0,25,26,27,2,3,4,5,6,7,8,9]),
   (5, 19, [12,19,0,25,26,27,2,3,4,5,6,7,8,9,10,11]),
   (6, 11, [4,31,32,33,34,35,18,19,0,25,26,27,28,29,2,3]),
   (6, 13, [6,25,0,19,18,35,34,33,32,31,30,29,2,3,4,5]),
   (6, 16, [8,35,18,19,0,25,26,27,28,29,2,3,4,5,6,7]),
   (7, 11, [4,31,30,29,28,27,26,25,0,19,18,35,34,33,2,3]),
   (7, 12, [6,19,0,25,26,27,28,29,30,31,32,33,2,3,4,5]),
   (7, 15, [8,27,26,25,0,19,18,35,34,33,2,3,4,5,6,7]),
   (8, 14, [6,31,30,29,28,27,26,25,0,19,18,35,2,3,4,5]),
   (8, 17, [10,27,26,25,0,19,18,35,2,3,4,5,6,7,8,9]),
   (8, 20, [12,25,0,19,18,35,2,3,4,5,6,7,8,9,10,11]),
   (9, 14, [6,31,32,33,34,35,18,19,0,25,24,23,22,21,4,5]),
   (9, 18, [10,35,18,19,0,25,24,23,22,21,4,5,6,7,8,9]),
   (9, 19, [12,19,0,25,24,23,22,21,4,5,6,7,8,9,10,11]),
   (10, 14, [6,31,30,29,28,27,26,25,0,19,20,21,22,23,4,5]),
   (10, 17, [10,27,26,25,0,19,20,21,22,23,4,5,6,7,8,9]),
   (10, 20, [12,25,0,19,20,21,22,23,4,5,6,7,8,9,10,11]),
   (11, 15, [8,27,26,25,0,19,18,35,34,33,32,31,4,5,6,7]),
   (11, 16, [8,35,18,19,0,25,26,27,28,29,30,31,4,5,6,7]),
   (12, 16, [8,35,34,33,32,31,30,29,28,27,26,25,0,19,6,7]),
   (12, 21, [12,31,30,29,28,27,26,25,0,19,6,7,8,9,10,11]),
   (12, 22, [14,21,22,23,24,25,0,19,6,7,8,9,10,11,12,13]),
   (12, 27, [16,27,26,25,0,19,6,7,8,9,10,11,12,13,14,15]),
   (13, 15, [8,27,28,29,30,31,32,33,34,35,18,19,0,25,6,7]),
   (13, 21, [12,31,32,33,34,35,18,19,0,25,6,7,8,9,10,11]),
   (13, 23, [14,23,22,21,20,19,0,25,6,7,8,9,10,11,12,13]),
   (13, 30, [16,35,18,19,0,25,6,7,8,9,10,11,12,13,14,15]),
   (14, 17, [10,27,26,25,0,19,18,35,34,33,32,31,6,7,8,9]),
   (14, 18, [10,35,18,19,0,25,26,27,28,29,30,31,6,7,8,9]),
   (14, 19, [12,19,0,25,26,27,28,29,30,31,6,7,8,9,10,11]),
   (14, 20, [12,25,0,19,18,35,34,33,32,31,6,7,8,9,10,11]),
   (15, 21, [12,31,32,33,34,35,18,19,0,25,26,27,8,9,10,11]),
   (15, 23, [14,23,22,21,20,19,0,25,26,27,8,9,10,11,12,13]),
   (15, 30, [16,35,18,19,0,25,26,27,8,9,10,11,12,13,14,15]),
   (16, 21, [12,31,30,29,28,27,26,25,0,19,18,35,8,9,10,11]),
   (16, 22, [14,21,22,23,24,25,0,19,18,35,8,9,10,11,12,13]),
   (16, 27, [16,27,26,25,0,19,18,35,8,9,10,11,12,13,14,15]),
   (17, 20, [12,25,0,19,18,35,34,33,32,31,30,29,28,27,10,11]),
   (17, 24, [14,31,32,33,34,35,18,19,0,25,26,27,10,11,12,13]),
   (17, 26, [16,23,22,21,20,19,0,25,26,27,10,11,12,13,14,15]),
   (17, 29, [16,33,34,35,18,19,0,25,26,27,10,11,12,13,14,15]),
   (18, 19, [12,19,0,25,26,27,28,29,30,31,32,33,34,35,10,11]),
   (18, 24, [14,31,30,29,28,27,26,25,0,19,18,35,10,11,12,13]),
   (18, 25, [16,21,22,23,24,25,0,19,18,35,10,11,12,13,14,15]),
   (18, 28, [16,29,28,27,26,25,0,19,18,35,10,11,12,13,14,15]),
   (19, 29, [16,33,32,31,30,29,28,27,26,25,0,19,12,13,14,15]),
   (20, 28, [16,29,30,31,32,33,34,35,18,19,0,25,12,13,14,15]),
   (21, 22, [14,21,22,23,24,25,0,19,18,35,34,33,32,31,12,13]),
   (21, 23, [14,23,22,21,20,19,0,25,26,27,28,29,30,31,12,13]),
   (21, 27, [16,27,26,25,0,19,18,35,34,33,32,31,12,13,14,15]),
   (21, 30, [16,35,18,19,0,25,26,27,28,29,30,31,12,13,14,15]),
   (24, 25, [16,21,22,23,24,25,0,19,18,35,34,33,32,31,14,15]),
   (24, 26, [16,23,22,21,20,19,0,25,26,27,28,29,30,31,14,15]),
   (24, 28, [16,29,28,27,26,25,0,19,18,35,34,33,32,31,14,15]),
   (24, 29, [16,33,34,35,18,19,0,25,26,27,28,29,30,31,14,15]),
   (25, 28, [16,29,30,31,32,33,34,35,18,19,0,25,24,23,22,21]),
   (26, 29, [16,33,32,31,30,29,28,27,26,25,0,19,20,21,22,23])]
private def adj_m8g3 : List ℕ := [572010634,29855237,337129554,328681793,625920164,1210929680,324385932,629914193,1211294728,337395874,572145986,907653338,769853669,1407486405,1209927480,1722296786,510662890,1964004762,990405242,956616373,1896042317,1321316640,673263698,1344319626,907948250,1361423433,690199188,74273056,597633612,358522001,45277472]
private def ct_m8g3 : CT := CT.cl [[0,1],[2,4,19],[3,6,11,16,20,28],[5,9,14,18],[7,12,17,24,26,29],[8,10],[13,15,21,23,30],[22,27],[25]]

private def pts_m8g4 : List (ℕ × ℕ) := [(0,1),(0,3),(0,5),(0,8),(1,0),(1,2),(1,4),(1,5),(1,8),(2,1),(2,2),(2,3),(2,6),(2,7),(3,2),(3,6),(3,7),(4,0),(4,4),(4,5),(4,8),(5,0),(5,4),(5,5),(5,8),(6,2),(6,6),(6,7),(7,1),(7,2),(7,3),(7,6),(7,7),(8,0),(8,2),(8,4),(8,5),(8,8)]
private def cwits_m8g4 : List (ℕ × ℕ × List ℕ) :=
  [(5, 7, [2,29,30,31,32,33,34,35,18,19,0,27,26,25,24,23]),
   (5, 8, [2,35,34,33,32,31,30,29,28,27,0,19,20,21,22,23]),
   (5, 12, [4,31,32,33,34,35,18,19,0,27,26,25,24,23,2,3]),
   (5, 13, [4,33,32,31,30,29,28,27,0,19,20,21,22,23,2,3]),
   (5, 19, [8,29,28,27,0,19,20,21,22,23,2,3,4,5,6,7]),
   (5, 20, [8,35,18,19,0,27,26,25,24,23,2,3,4,5,6,7]),
   (7, 11, [4,25,26,27,0,19,18,35,34,33,32,31,30,29,2,3]),
   (7, 15, [6,31,32,33,34,35,18,19,0,27,28,29,2,3,4,5]),
   (8, 9, [4,21,20,19,0,27,28,29,30,31,32,33,34,35,2,3]),
   (8, 16, [6,33,32,31,30,29,28,27,0,19,18,35,2,3,4,5]),
   (9, 12, [4,31,32,33,34,35,18,19,0,27,26,25,24,23,22,21]),
   (9, 20, [8,35,18,19,0,27,26,25,24,23,22,21,4,5,6,7]),
   (10, 15, [6,31,32,33,34,35,18,19,0,27,26,25,24,23,4,5]),
   (10, 16, [6,33,32,31,30,29,28,27,0,19,20,21,22,23,4,5]),
   (10, 23, [10,29,28,27,0,19,20,21,22,23,4,5,6,7,8,9]),
   (10, 24, [10,35,18,19,0,27,26,25,24,23,4,5,6,7,8,9]),
   (11, 13, [4,33,32,31,30,29,28,27,0,19,20,21,22,23,24,25]),
   (11, 19, [8,29,28,27,0,19,20,21,22,23,24,25,4,5,6,7]),
   (12, 14, [6,23,24,25,26,27,0,19,18,35,34,33,32,31,4,5]),
   (12, 19, [8,29,28,27,0,19,18,35,34,33,32,31,4,5,6,7]),
   (12, 22, [10,27,0,19,18,35,34,33,32,31,4,5,6,7,8,9]),
   (12, 24, [10,35,18,19,0,27,28,29,30,31,4,5,6,7,8,9]),
   (13, 14, [6,23,22,21,20,19,0,27,28,29,30,31,32,33,4,5]),
   (13, 20, [8,35,18,19,0,27,28,29,30,31,32,33,4,5,6,7]),
   (13, 21, [10,19,0,27,28,29,30,31,32,33,4,5,6,7,8,9]),
   (13, 23, [10,29,28,27,0,19,18,35,34,33,4,5,6,7,8,9]),
   (15, 23, [10,29,28,27,0,19,18,35,34,33,32,31,6,7,8,9]),
   (16, 24, [10,35,18,19,0,27,28,29,30,31,32,33,6,7,8,9]),
   (17, 32, [14,33,32,31,30,29,28,27,0,19,8,9,10,11,12,13]),
   (18, 31, [14,31,32,33,34,35,18,19,0,27,8,9,10,11,12,13]),
   (19, 26, [12,31,32,33,34,35,18,19,0,27,28,29,8,9,10,11]),
   (19, 29, [14,23,22,21,20,19,0,27,28,29,8,9,10,11,12,13]),
   (19, 32, [14,33,34,35,18,19,0,27,28,29,8,9,10,11,12,13]),
   (20, 27, [12,33,32,31,30,29,28,27,0,19,18,35,8,9,10,11]),
   (20, 29, [14,23,24,25,26,27,0,19,18,35,8,9,10,11,12,13]),
   (20, 31, [14,31,30,29,28,27,0,19,18,35,8,9,10,11,12,13]),
   (23, 30, [14,25,24,23,22,21,20,19,0,27,28,29,10,11,12,13]),
   (23, 31, [14,31,32,33,34,35,18,19,0,27,28,29,10,11,12,13]),
   (23, 34, [16,23,22,21,20,19,0,27,28,29,10,11,12,13,14,15]),
   (24, 28, [14,21,22,23,24,25,26,27,0,19,18,35,10,11,12,13]),
   (24, 32, [14,33,32,31,30,29,28,27,0,19,18,35,10,11,12,13]),
   (24, 34, [16,23,24,25,26,27,0,19,18,35,10,11,12,13,14,15]),
   (25, 31, [14,31,32,33,34,35,18,19,0,27,26,25,24,23,12,13]),
   (25, 32, [14,33,32,31,30,29,28,27,0,19,20,21,22,23,12,13]),
   (26, 29, [14,23,24,25,26,27,0,19,18,35,34,33,32,31,12,13]),
   (26, 36, [16,29,28,27,0,19,18,35,34,33,32,31,12,13,14,15]),
   (27, 29, [14,23,22,21,20,19,0,27,28,29,30,31,32,33,12,13]),
   (27, 37, [16,35,18,19,0,27,28,29,30,31,32,33,12,13,14,15]),
   (28, 31, [14,31,32,33,34,35,18,19,0,27,26,25,24,23,22,21]),
   (28, 37, [16,35,34,33,32,31,30,29,28,27,0,19,20,21,14,15]),
   (30, 32, [14,33,32,31,30,29,28,27,0,19,20,21,22,23,24,25]),
   (30, 36, [16,29,30,31,32,33,34,35,18,19,0,27,26,25,14,15]),
   (31, 34, [16,23,24,25,26,27,0,19,18,35,34,33,32,31,14,15]),
   (32, 34, [16,23,22,21,20,19,0,27,28,29,30,31,32,33,14,15]),
   (34, 36, [16,29,30,31,32,33,34,35,18,19,0,27,26,25,24,23]),
   (34, 37, [16,35,34,33,32,31,30,29,28,27,0,19,20,21,22,23])]
private def adj_m8g4 : List ℕ := [36898656842,14137649173,154972226338,87116286113,112174307362,24997655004,181698961953,79910308904,177276913188,100004337989,25264512,191484175002,87002989105,154915588194,249311014947,181638663333,112055289642,21743305154,20401160593,161950489210,94095043189,240585286178,214882588705,63653852970,65800846501,23647584723,87512664405,155429421786,175180032181,206361329664,81966437226,26082019489,52665385762,20430570194,255812581932,21770651985,18865017496,18126268740]
private def ct_m8g4 : CT := CT.br 0 (CT.br 4 (CT.cl [[2,8,37],[7,10],[13,21],[16],[17,32,34],[23,30],[29]]) (CT.br 33 (CT.cl [[2,5,8],[10],[11,13,37],[17,32],[19,29],[21,36],[27]]) (CT.br 2 (CT.br 7 (CT.cl [[13,21],[16],[19,29],[23,30],[32]]) (CT.cl [[10,16],[11,13],[17,32],[19,29],[21,36],[23,30],[27]])) (CT.cl [[5,7],[8,10,16],[11,13,34,37],[17,32],[19,29],[21,36],[23,30],[27]])))) (CT.br 1 (CT.br 6 (CT.cl [[3,7,36],[8,10],[12,22],[15],[18,31,34],[24,28],[29]]) (CT.br 35 (CT.cl [[3,5,7],[9,12,36],[10],[18,31],[20,29],[22,37],[26]]) (CT.br 3 (CT.br 8 (CT.cl [[12,22],[15],[20,29],[24,28],[31]]) (CT.cl [[9,12],[10,15],[18,31],[20,29],[22,37],[24,28],[26]])) (CT.cl [[5,7,15],[8,9],[10,24],[12,22,36],[18,31,34],[20,29],[26],[28,37]])))) (CT.br 4 (CT.br 6 (CT.br 7 (CT.br 2 (CT.br 21 (CT.kl [(14,[6,23,24,25,26,27,28,29,2,1,0,19,10,9,8,7]),(16,[6,33,32,31,30,29,28,27,2,1,0,19,10,9,8,7]),(29,[14,23,24,25,26,27,28,29,2,1,0,19,10,11,12,13]),(32,[14,33,32,31,30,29,28,27,2,1,0,19,10,11,12,13])] (CT.sz)) (CT.br 22 (CT.kl [(14,[6,23,22,21,20,19,2,1,0,29,28,27,10,9,8,7]),(16,[6,33,34,35,18,19,2,1,0,29,28,27,10,9,8,7]),(29,[14,23,22,21,20,19,2,1,0,29,28,27,10,11,12,13]),(32,[14,33,34,35,18,19,2,1,0,29,28,27,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.br 8 (CT.sz) (CT.br 23 (CT.kl [(14,[6,23,22,21,20,19,2,1,0,27,28,29,10,9,8,7]),(16,[6,33,34,35,18,19,2,1,0,27,28,29,10,9,8,7]),(29,[14,23,22,21,20,19,2,1,0,27,28,29,10,11,12,13]),(32,[14,33,34,35,18,19,2,1,0,27,28,29,10,11,12,13])] (CT.sz)) (CT.cl [[14],[16],[21],[22],[29],[32,34]])))) (CT.br 8 (CT.br 3 (CT.br 21 (CT.kl [(14,[6,23,24,25,26,27,2,1,0,35,18,19,10,9,8,7]),(15,[6,31,30,29,28,27,2,1,0,35,18,19,10,9,8,7]),(29,[14,23,24,25,26,27,2,1,0,35,18,19,10,11,12,13]),(31,[14,31,30,29,28,27,2,1,0,35,18,19,10,11,12,13])] (CT.sz)) (CT.br 22 (CT.kl [(14,[6,23,22,21,20,19,18,35,2,1,0,27,10,9,8,7]),(15,[6,31,32,33,34,35,18,19,2,1,0,27,10,9,8,7]),(29,[14,23,22,21,20,19,18,35,2,1,0,27,10,11,12,13]),(31,[14,31,32,33,34,35,18,19,2,1,0,27,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.br 24 (CT.kl [(14,[6,23,24,25,26,27,2,1,0,19,18,35,10,9,8,7]),(15,[6,31,30,29,28,27,2,1,0,19,18,35,10,9,8,7]),(29,[14,23,24,25,26,27,2,1,0,19,18,35,10,11,12,13]),(31,[14,31,30,29,28,27,2,1,0,19,18,35,10,11,12,13])] (CT.sz)) (CT.cl [[14],[15],[21],[22],[29],[31,34]]))) (CT.br 2 (CT.kl [(31,[14,31,32,33,34,35,18,19,2,27,28,29,0,17,16,15])] (CT.br 3 (CT.kl [(14,[6,23,24,25,26,27,28,29,0,35,18,19,2,3,4,5]),(21,[10,19,18,35,0,29,28,27,2,3,4,5,6,7,8,9]),(22,[10,27,28,29,0,35,18,19,2,3,4,5,6,7,8,9]),(32,[14,33,32,31,30,29,28,27,2,19,18,35,0,17,16,15])] (CT.sz)) (CT.br 23 (CT.kl [(14,[6,23,22,21,20,19,2,1,0,27,28,29,10,9,8,7]),(16,[6,33,34,35,18,19,2,1,0,27,28,29,10,9,8,7]),(29,[14,23,22,21,20,19,2,1,0,27,28,29,10,11,12,13]),(32,[14,33,34,35,18,19,2,1,0,27,28,29,10,11,12,13])] (CT.sz)) (CT.cl [[10,16],[14],[21],[22],[29],[32]])))) (CT.br 3 (CT.kl [(32,[14,33,32,31,30,29,28,27,2,19,18,35,0,17,16,15])] (CT.br 24 (CT.kl [(14,[6,23,24,25,26,27,2,1,0,19,18,35,10,9,8,7]),(15,[6,31,30,29,28,27,2,1,0,19,18,35,10,9,8,7]),(29,[14,23,24,25,26,27,2,1,0,19,18,35,10,11,12,13]),(31,[14,31,30,29,28,27,2,1,0,19,18,35,10,11,12,13])] (CT.sz)) (CT.cl [[10,15],[14],[21],[22],[29],[31]]))) (CT.br 21 (CT.kl [(10,[4,23,24,25,26,27,2,1,0,19,10,9,8,7,6,5]),(16,[6,33,32,31,30,29,28,27,2,1,0,19,10,9,8,7]),(32,[14,33,32,31,30,29,28,27,2,1,0,19,10,11,12,13]),(34,[16,23,24,25,26,27,2,1,0,19,10,11,12,13,14,15])] (CT.cl [[14],[15,23],[22],[24],[29],[31]])) (CT.cl [[10,15,23],[14],[16,24],[22],[29],[31,34],[32]])))))) (CT.br 8 (CT.br 3 (CT.kl [(13,[4,33,34,35,0,27,26,25,24,23,22,21,20,19,2,3])] (CT.br 21 (CT.kl [(14,[6,23,24,25,26,27,0,1,2,35,18,19,10,9,8,7]),(15,[6,31,30,29,28,27,0,1,2,35,18,19,10,9,8,7]),(29,[14,23,24,25,26,27,0,1,2,35,18,19,10,11,12,13]),(31,[14,31,30,29,28,27,0,1,2,35,18,19,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.cl [[7,15],[13,14],[21],[22],[24,34],[29],[31]])) (CT.br 7 (CT.kl [(30,[14,25,24,23,22,21,20,19,2,29,28,27,0,17,16,15])] (CT.br 2 (CT.br 21 (CT.kl [(14,[6,23,24,25,26,27,28,29,2,1,0,19,10,9,8,7]),(16,[6,33,32,31,30,29,28,27,0,1,2,19,10,9,8,7]),(29,[14,23,24,25,26,27,28,29,2,1,0,19,10,11,12,13]),(32,[14,33,32,31,30,29,28,27,0,1,2,19,10,11,12,13])] (CT.sz)) (CT.cl [[13,14],[16],[22],[23],[29],[32]])) (CT.cl [[9,16],[13,14,37],[21],[22],[23,34],[29],[32]]))) (CT.br 2 (CT.br 23 (CT.cl [[14],[16],[17,32],[21],[22],[29]]) (CT.br 3 (CT.kl [(13,[4,33,34,35,0,27,26,25,24,23,22,21,20,19,2,3]),(14,[6,23,24,25,26,27,28,29,0,35,18,19,2,3,4,5]),(22,[10,27,28,29,0,35,18,19,2,3,4,5,6,7,8,9])] (CT.sz)) (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,28,29,0,1,2,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,0,1,2,19,8,7,6,5]),(29,[14,23,24,25,26,27,28,29,0,19,8,9,10,11,12,13]),(30,[14,25,26,27,28,29,0,1,2,19,8,9,10,11,12,13]),(31,[14,31,30,29,28,27,0,1,2,19,8,9,10,11,12,13])] (CT.sz)) (CT.cl [[10,16],[13,14],[21],[22],[29],[30,32],[31]])))) (CT.br 3 (CT.kl [(13,[4,33,34,35,0,27,26,25,24,23,22,21,20,19,2,3])] (CT.br 37 (CT.sz) (CT.br 17 (CT.cl [[9,21],[10,24],[14],[22],[29],[31]]) (CT.cl [[9,21],[10,15],[14],[22],[24,32],[29],[31]])))) (CT.br 17 (CT.kl [(9,[4,21,22,23,24,25,26,27,0,1,2,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,0,1,2,19,8,7,6,5]),(24,[10,35,34,33,32,31,30,29,28,27,0,1,2,19,8,9]),(29,[14,23,24,25,26,27,0,1,2,19,8,9,10,11,12,13]),(31,[14,31,30,29,28,27,0,1,2,19,8,9,10,11,12,13])] (CT.cl [[10,16],[14,37],[21],[22],[23,30]])) (CT.cl [[9,16],[10,15,23],[13,14,37],[21],[22],[24,30,32],[29],[31,34]]))))))) (CT.br 6 (CT.br 7 (CT.br 2 (CT.kl [(12,[4,31,30,29,0,19,20,21,22,23,24,25,26,27,2,3])] (CT.br 21 (CT.kl [(14,[6,23,24,25,26,27,28,29,2,1,0,19,10,9,8,7]),(16,[6,33,32,31,30,29,28,27,2,1,0,19,10,9,8,7]),(29,[14,23,24,25,26,27,28,29,2,1,0,19,10,11,12,13]),(32,[14,33,32,31,30,29,28,27,2,1,0,19,10,11,12,13])] (CT.sz)) (CT.sz))) (CT.cl [[8,16],[12,14],[21],[22],[23,34],[29],[32]])) (CT.br 8 (CT.kl [(28,[14,21,22,23,24,25,26,27,2,35,18,19,0,17,16,15])] (CT.br 3 (CT.br 22 (CT.kl [(14,[6,23,22,21,20,19,18,35,2,1,0,27,10,9,8,7]),(15,[6,31,32,33,34,35,18,19,0,1,2,27,10,9,8,7]),(29,[14,23,22,21,20,19,18,35,2,1,0,27,10,11,12,13]),(31,[14,31,32,33,34,35,18,19,0,1,2,27,10,11,12,13])] (CT.sz)) (CT.cl [[12,14],[15],[21],[24],[29],[31]])) (CT.cl [[11,15],[12,14,36],[21],[22],[24,34],[29],[31]]))) (CT.br 3 (CT.br 24 (CT.cl [[14],[15],[18,31],[21],[22],[29]]) (CT.br 2 (CT.kl [(12,[4,31,30,29,0,19,20,21,22,23,24,25,26,27,2,3]),(14,[6,23,22,21,20,19,18,35,0,29,28,27,2,3,4,5]),(21,[10,19,18,35,0,29,28,27,2,3,4,5,6,7,8,9])] (CT.sz)) (CT.br 18 (CT.kl [(10,[4,23,22,21,20,19,18,35,0,1,2,27,8,7,6,5]),(12,[4,31,32,33,34,35,18,19,0,1,2,27,8,7,6,5]),(28,[14,21,20,19,18,35,0,1,2,27,8,9,10,11,12,13]),(29,[14,23,22,21,20,19,18,35,0,27,8,9,10,11,12,13]),(32,[14,33,34,35,18,19,0,1,2,27,8,9,10,11,12,13])] (CT.sz)) (CT.cl [[10,15],[12,14],[21],[22],[28,31],[29],[32]])))) (CT.br 2 (CT.kl [(12,[4,31,30,29,0,19,20,21,22,23,24,25,26,27,2,3])] (CT.br 36 (CT.sz) (CT.br 18 (CT.cl [[10,23],[11,22],[14],[21],[29],[32]]) (CT.cl [[10,16],[11,22],[14],[21],[23,31],[29],[32]])))) (CT.br 18 (CT.cl [[10,15,23],[11,22],[12,14,36],[21],[24,28],[29],[32]]) (CT.cl [[10,15,23],[11,22],[12,14,36],[16,24,28],[21],[29],[31,34],[32]])))))) (CT.br 34 (CT.cl [[7,10,15],[8,16],[14],[21],[22],[28,30],[29]]) (CT.br 33 (CT.br 35 (CT.br 36 (CT.br 2 (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,28,29,16,17,0,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,16,17,0,19,8,7,6,5]),(25,[12,23,24,25,26,27,28,29,16,17,0,19,8,9,10,11]),(27,[12,33,32,31,30,29,28,27,16,17,0,19,8,9,10,11])] (CT.sz)) (CT.br 18 (CT.kl [(10,[4,23,22,21,20,19,16,17,0,29,28,27,8,7,6,5]),(13,[4,33,34,35,18,19,16,17,0,29,28,27,8,7,6,5]),(25,[12,23,22,21,20,19,16,17,0,29,28,27,8,9,10,11]),(27,[12,33,34,35,18,19,16,17,0,29,28,27,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.br 37 (CT.sz) (CT.br 19 (CT.kl [(10,[4,23,22,21,20,19,16,17,0,27,28,29,8,7,6,5]),(13,[4,33,34,35,18,19,16,17,0,27,28,29,8,7,6,5]),(25,[12,23,22,21,20,19,16,17,0,27,28,29,8,9,10,11]),(27,[12,33,34,35,18,19,16,17,0,27,28,29,8,9,10,11])] (CT.sz)) (CT.cl [[5,13],[10],[17],[18],[25],[27]])))) (CT.br 37 (CT.br 3 (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,16,17,0,35,18,19,8,7,6,5]),(12,[4,31,30,29,28,27,16,17,0,35,18,19,8,7,6,5]),(25,[12,23,24,25,26,27,16,17,0,35,18,19,8,9,10,11]),(26,[12,31,30,29,28,27,16,17,0,35,18,19,8,9,10,11])] (CT.sz)) (CT.br 18 (CT.kl [(10,[4,23,22,21,20,19,18,35,16,17,0,27,8,7,6,5]),(12,[4,31,32,33,34,35,18,19,16,17,0,27,8,7,6,5]),(25,[12,23,22,21,20,19,18,35,16,17,0,27,8,9,10,11]),(26,[12,31,32,33,34,35,18,19,16,17,0,27,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.br 20 (CT.kl [(10,[4,23,24,25,26,27,16,17,0,19,18,35,8,7,6,5]),(12,[4,31,30,29,28,27,16,17,0,19,18,35,8,7,6,5]),(25,[12,23,24,25,26,27,16,17,0,19,18,35,8,9,10,11]),(26,[12,31,30,29,28,27,16,17,0,19,18,35,8,9,10,11])] (CT.sz)) (CT.cl [[5,12],[10],[17],[18],[25],[26]]))) (CT.br 2 (CT.kl [(12,[4,31,32,33,34,35,18,19,16,27,28,29,0,1,2,3])] (CT.br 3 (CT.kl [(13,[4,33,32,31,30,29,28,27,16,19,18,35,0,1,2,3]),(17,[8,19,18,35,0,29,28,27,16,15,14,13,12,11,10,9]),(18,[8,27,28,29,0,35,18,19,16,15,14,13,12,11,10,9]),(25,[12,23,24,25,26,27,28,29,0,35,18,19,16,15,14,13])] (CT.sz)) (CT.br 19 (CT.kl [(10,[4,23,22,21,20,19,16,17,0,27,28,29,8,7,6,5]),(13,[4,33,34,35,18,19,16,17,0,27,28,29,8,7,6,5]),(25,[12,23,22,21,20,19,16,17,0,27,28,29,8,9,10,11]),(27,[12,33,34,35,18,19,16,17,0,27,28,29,8,9,10,11])] (CT.sz)) (CT.cl [[10],[13],[17],[18],[25],[27,29]])))) (CT.br 3 (CT.kl [(13,[4,33,32,31,30,29,28,27,16,19,18,35,0,1,2,3])] (CT.br 20 (CT.kl [(10,[4,23,24,25,26,27,16,17,0,19,18,35,8,7,6,5]),(12,[4,31,30,29,28,27,16,17,0,19,18,35,8,7,6,5]),(25,[12,23,24,25,26,27,16,17,0,19,18,35,8,9,10,11]),(26,[12,31,30,29,28,27,16,17,0,19,18,35,8,9,10,11])] (CT.sz)) (CT.cl [[10],[12],[17],[18],[25],[26,29]]))) (CT.br 17 (CT.kl [(5,[2,23,24,25,26,27,16,17,0,19,8,7,6,5,4,3]),(13,[4,33,32,31,30,29,28,27,16,17,0,19,8,7,6,5]),(27,[12,33,32,31,30,29,28,27,16,17,0,19,8,9,10,11]),(29,[14,23,24,25,26,27,16,17,0,19,8,9,10,11,12,13])] (CT.cl [[10],[12,19],[18],[20],[25],[26]])) (CT.cl [[5,12,19],[10],[13,20],[18],[25],[26,29],[27]])))))) (CT.br 37 (CT.br 3 (CT.kl [(32,[14,33,34,35,0,27,26,25,24,23,22,21,20,19,16,15])] (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,0,17,16,35,18,19,8,7,6,5]),(12,[4,31,30,29,28,27,0,17,16,35,18,19,8,7,6,5]),(25,[12,23,24,25,26,27,0,17,16,35,18,19,8,9,10,11]),(26,[12,31,30,29,28,27,0,17,16,35,18,19,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.cl [[5,12],[10],[17,32],[18],[20,36],[25],[26]])) (CT.br 36 (CT.kl [(11,[4,25,24,23,22,21,20,19,16,29,28,27,0,1,2,3])] (CT.br 2 (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,28,29,16,17,0,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,0,17,16,19,8,7,6,5]),(25,[12,23,24,25,26,27,28,29,16,17,0,19,8,9,10,11]),(27,[12,33,32,31,30,29,28,27,0,17,16,19,8,9,10,11])] (CT.sz)) (CT.cl [[10],[13],[18],[19,32],[25],[27]])) (CT.br 17 (CT.cl [[5,13],[10],[18],[19],[25],[27]]) (CT.cl [[5,8,32],[10],[13,28],[18],[19],[25],[27]])))) (CT.br 2 (CT.br 19 (CT.cl [[10],[13,21],[17],[18],[25],[27]]) (CT.br 3 (CT.kl [(18,[8,27,28,29,0,35,18,19,16,15,14,13,12,11,10,9]),(25,[12,23,24,25,26,27,28,29,0,35,18,19,16,15,14,13]),(32,[14,33,34,35,0,27,26,25,24,23,22,21,20,19,16,15])] (CT.sz)) (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,28,29,0,17,16,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,0,17,16,19,8,7,6,5]),(25,[12,23,24,25,26,27,28,29,0,17,16,19,8,9,10,11]),(27,[12,33,32,31,30,29,28,27,0,17,16,19,8,9,10,11]),(29,[14,23,24,25,26,27,28,29,0,19,8,9,10,11,12,13])] (CT.sz)) (CT.cl [[10],[11,13],[12],[18],[21],[25,32],[27,29]])))) (CT.br 3 (CT.kl [(32,[14,33,34,35,0,27,26,25,24,23,22,21,20,19,16,15])] (CT.br 8 (CT.sz) (CT.br 20 (CT.cl [[10],[12],[17,28],[18],[21,26],[25]]) (CT.cl [[10],[12],[13,21],[17,28],[18],[25],[26,29]])))) (CT.br 17 (CT.cl [[5,12,19],[10],[11,13,20],[18],[21,26],[25],[27,29]]) (CT.br 21 (CT.cl [[8,10],[11,19,28],[12],[18],[20,27,29],[25,32]]) (CT.cl [[5,8,32],[10],[11,13,20],[12,19],[18],[25],[26,29],[27,28]])))))))) (CT.br 35 (CT.br 36 (CT.br 2 (CT.kl [(31,[14,31,30,29,0,19,20,21,22,23,24,25,26,27,16,15])] (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,28,29,16,17,0,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,16,17,0,19,8,7,6,5]),(25,[12,23,24,25,26,27,28,29,16,17,0,19,8,9,10,11]),(27,[12,33,32,31,30,29,28,27,16,17,0,19,8,9,10,11])] (CT.sz)) (CT.sz))) (CT.cl [[5,13],[10],[17],[18,31],[19,37],[25],[27]])) (CT.br 37 (CT.kl [(9,[4,21,22,23,24,25,26,27,16,35,18,19,0,1,2,3])] (CT.br 3 (CT.br 18 (CT.kl [(10,[4,23,22,21,20,19,18,35,16,17,0,27,8,7,6,5]),(12,[4,31,32,33,34,35,18,19,0,17,16,27,8,7,6,5]),(25,[12,23,22,21,20,19,18,35,16,17,0,27,8,9,10,11]),(26,[12,31,32,33,34,35,18,19,0,17,16,27,8,9,10,11])] (CT.sz)) (CT.cl [[10],[12],[17],[20,31],[25],[26]])) (CT.br 18 (CT.cl [[5,12],[10],[17],[20],[25],[26]]) (CT.cl [[5,7,31],[10],[12,30],[17],[20],[25],[26]])))) (CT.br 3 (CT.br 20 (CT.cl [[10],[12,22],[17],[18],[25],[26]]) (CT.br 2 (CT.kl [(17,[8,19,18,35,0,29,28,27,16,15,14,13,12,11,10,9]),(25,[12,23,22,21,20,19,18,35,0,29,28,27,16,15,14,13]),(31,[14,31,30,29,0,19,20,21,22,23,24,25,26,27,16,15])] (CT.sz)) (CT.br 18 (CT.kl [(10,[4,23,22,21,20,19,18,35,0,17,16,27,8,7,6,5]),(12,[4,31,32,33,34,35,18,19,0,17,16,27,8,7,6,5]),(25,[12,23,22,21,20,19,18,35,0,17,16,27,8,9,10,11]),(26,[12,31,32,33,34,35,18,19,0,17,16,27,8,9,10,11]),(29,[14,23,22,21,20,19,18,35,0,27,8,9,10,11,12,13])] (CT.sz)) (CT.cl [[9,12],[10],[13],[17],[22],[25,31],[26,29]])))) (CT.br 2 (CT.kl [(31,[14,31,30,29,0,19,20,21,22,23,24,25,26,27,16,15])] (CT.br 7 (CT.sz) (CT.br 19 (CT.cl [[10],[13],[17],[18,30],[22,27],[25]]) (CT.cl [[10],[12,22],[13],[17],[18,30],[25],[27,29]])))) (CT.br 18 (CT.kl [(5,[2,23,22,21,20,19,0,17,16,27,8,7,6,5,4,3]),(12,[4,31,32,33,34,35,18,19,0,17,16,27,8,7,6,5]),(26,[12,31,32,33,34,35,18,19,0,17,16,27,8,9,10,11]),(29,[14,23,22,21,20,19,0,17,16,27,8,9,10,11,12,13])] (CT.cl [[9,19],[10],[13,20],[17],[22,27],[25]])) (CT.br 22 (CT.cl [[7,10],[9,19],[13,20],[17],[25,31],[26,29],[30]]) (CT.br 17 (CT.cl [[5,12,19],[9,20,27],[10],[13],[25,31],[26,29],[30]]) (CT.cl [[5,7,31],[9,12,19],[10],[13,20],[25],[26,29],[27],[30]])))))))) (CT.br 2 (CT.br 7 (CT.cl [[12,14,19],[13,21],[16],[22],[23,30],[29],[32]]) (CT.br 36 (CT.cl [[10,23],[11,13],[17,32],[18,31],[19],[25],[27]]) (CT.br 19 (CT.cl [[10,16],[13,21],[17],[18,30],[22,27],[23,25]]) (CT.br 23 (CT.cl [[11,22],[14,27],[16,18],[17,32],[21],[29]]) (CT.br 3 (CT.br 17 (CT.kl [(10,[4,23,24,25,26,27,28,29,0,35,18,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,0,35,18,19,8,7,6,5]),(25,[12,23,24,25,26,27,28,29,0,35,18,19,8,9,10,11]),(29,[14,23,24,25,26,27,28,29,0,19,8,9,10,11,12,13]),(31,[14,31,30,29,28,27,0,35,18,19,8,9,10,11,12,13])] (CT.sz)) (CT.cl [[10],[12,14],[13,21],[18,31],[22],[25,32],[29]])) (CT.br 18 (CT.kl [(11,[4,25,24,23,22,21,20,19,0,29,28,27,8,7,6,5]),(12,[4,31,32,33,34,35,18,19,0,29,28,27,8,7,6,5]),(29,[14,23,22,21,20,19,0,29,28,27,8,9,10,11,12,13]),(32,[14,33,34,35,18,19,0,29,28,27,8,9,10,11,12,13])] (CT.cl [[10],[13,14],[17],[21],[22,27],[25]])) (CT.br 22 (CT.cl [[10,16],[13,14],[17,32],[21],[25,31],[29],[30]]) (CT.cl [[10,16],[11,13],[12,14],[17,32],[21],[25,31],[27,29],[30]])))))))) (CT.br 3 (CT.br 8 (CT.br 20 (CT.sz) (CT.cl [[12,14],[13,21],[15],[22],[24,28],[29],[31]])) (CT.br 37 (CT.cl [[9,12],[10,24],[17,32],[18,31],[20],[25],[26]]) (CT.br 20 (CT.cl [[10,15],[12,22],[17,28],[18],[21,26],[24,25]]) (CT.br 24 (CT.cl [[9,21],[14,26],[15,17],[18,31],[22],[29]]) (CT.br 17 (CT.kl [(9,[4,21,22,23,24,25,26,27,0,35,18,19,8,7,6,5]),(13,[4,33,32,31,30,29,28,27,0,35,18,19,8,7,6,5]),(29,[14,23,24,25,26,27,0,35,18,19,8,9,10,11,12,13]),(31,[14,31,30,29,28,27,0,35,18,19,8,9,10,11,12,13])] (CT.cl [[10],[12,14],[18],[21,26],[22],[25]])) (CT.br 21 (CT.cl [[10,15],[12,14],[18,31],[22],[25,32],[28],[29]]) (CT.cl [[9,12],[10,15],[13,14],[18,31],[22],[25,32],[26,29],[28]]))))))) (CT.br 5 (CT.cl [[9,11],[10],[17],[18],[25],[26,29,36],[27,37]]) (CT.br 17 (CT.br 18 (CT.kl [(26,[12,31,32,33,34,35,18,19,8,27,0,17,16,15,14,13]),(27,[12,33,32,31,30,29,28,27,8,19,0,17,16,15,14,13])] (CT.br 19 (CT.cl [[10,23],[13,20],[21,36],[22],[25]]) (CT.cl [[9,11,20],[10,23],[12,14,36],[13,21,37],[22],[24,25],[29]]))) (CT.br 20 (CT.cl [[10,16,24],[12,19],[21,26],[22,37],[25]]) (CT.cl [[9,11,19],[10,16,24],[12,14,36],[13,21,37],[22,27],[23,25,31],[26,29],[30]]))) (CT.br 18 (CT.br 19 (CT.cl [[10,15,23],[13,20],[21,36],[22,27],[25]]) (CT.cl [[9,11,20],[10,15,23],[12,14,36],[13,21,37],[22,27],[24,25,32],[26,29],[28]])) (CT.br 21 (CT.br 22 (CT.kl [(15,[6,31,32,33,34,35,18,19,10,27,0,1,2,3,4,5]),(16,[6,33,32,31,30,29,28,27,10,19,0,1,2,3,4,5])] (CT.cl [[7,10,24],[8,23,25],[14,19],[20,29],[28,30],[31],[32]])) (CT.cl [[7,10,15],[8,16,25],[11,19,24,28],[12,14],[20,23,30],[27,29],[31],[32]])) (CT.cl [[7,10,15],[8,9,16],[11,13,20],[12,14,19],[22,27,37],[23,25,31],[24,28,30],[26,29,36],[32]])))))))))))))

/- ### Cycle Symmetries (`swapLR`, `swapCycles`, `shiftCycles`) -/

private def swapLREquiv (L : ℕ) (hL : 0 < L) :
    Fin (L + L) ⊕ Fin (L + L) ≃ Fin (L + L) ⊕ Fin (L + L) :=
  let revIdx : Fin (L + L) → Fin (L + L) := fun p =>
    if p.val < L then ⟨(L - p.val) % L, by have := Nat.mod_lt (L - p.val) hL; omega⟩
    else ⟨L + (L - (p.val - L)) % L, by have := Nat.mod_lt (L - (p.val - L)) hL; omega⟩
  have hrev_inv : ∀ p : Fin (L + L), revIdx (revIdx p) = p := by
    intro p; apply Fin.ext; dsimp only [revIdx]
    by_cases hp : p.val < L
    · have h1 := Nat.mod_lt (L - p.val) hL
      simp only [hp, ↓reduceIte, h1]
      by_cases hp0 : p.val = 0
      · simp [hp0]
      · have hlt : L - p.val < L := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : L - (L - p.val) = p.val := by omega
        rw [this, Nat.mod_eq_of_lt hp]
    · have h1 := Nat.mod_lt (L - (p.val - L)) hL
      have hge : ¬ (L + (L - (p.val - L)) % L < L) := by omega
      simp only [hp, ↓reduceIte, hge]
      have hsub : L + (L - (p.val - L)) % L - L = (L - (p.val - L)) % L := by omega
      rw [hsub]
      by_cases hp0 : p.val - L = 0
      · simp [hp0]; omega
      · have hpl : p.val - L < L := by omega
        have hlt : L - (p.val - L) < L := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : L - (L - (p.val - L)) = p.val - L := by omega
        rw [this, Nat.mod_eq_of_lt hpl]; omega
  { toFun := fun v => match v with | Sum.inl p => Sum.inr (revIdx p) | Sum.inr p => Sum.inl (revIdx p)
    invFun := fun v => match v with | Sum.inl p => Sum.inr (revIdx p) | Sum.inr p => Sum.inl (revIdx p)
    left_inv := fun v => by cases v <;> simp [hrev_inv]
    right_inv := fun v => by cases v <;> simp [hrev_inv] }

private lemma shiftEquiv_inl {L r1 r2 : ℕ} (hL : 0 < L) (rev2 : Bool) (p : Fin (L + L)) :
    shiftEquiv L r1 r2 rev2 (Sum.inl p) =
      Sum.inl (if hp : p.val < L then ⟨(p.val + r1) % L, by have := Nat.mod_lt (p.val + r1) hL; omega⟩
        else if rev2 then ⟨L + (2 * L + r2 % L + 1 - (p.val - L)) % L,
          by have := Nat.mod_lt (2 * L + r2 % L + 1 - (p.val - L)) hL; omega⟩
        else ⟨L + ((p.val - L) + r2) % L, by have := Nat.mod_lt ((p.val - L) + r2) hL; omega⟩) := by
  unfold shiftEquiv
  simp only [hL, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk]

private lemma shiftEquiv_inr {L r1 r2 : ℕ} (hL : 0 < L) (rev2 : Bool) (p : Fin (L + L)) :
    shiftEquiv L r1 r2 rev2 (Sum.inr p) =
      Sum.inr (if hp : p.val < L then ⟨(p.val + r1) % L, by have := Nat.mod_lt (p.val + r1) hL; omega⟩
        else if rev2 then ⟨L + (2 * L + r2 % L - (p.val - L)) % L,
          by have := Nat.mod_lt (2 * L + r2 % L - (p.val - L)) hL; omega⟩
        else ⟨L + ((p.val - L) + r2) % L, by have := Nat.mod_lt ((p.val - L) + r2) hL; omega⟩) := by
  unfold shiftEquiv
  simp only [hL, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_mk]

private lemma swapLREquiv_inl {L : ℕ} (hL : 0 < L) (p : Fin (L + L)) :
    swapLREquiv L hL (Sum.inl p) =
      Sum.inr (if p.val < L then ⟨(L - p.val) % L, by have := Nat.mod_lt (L - p.val) hL; omega⟩
        else ⟨L + (L - (p.val - L)) % L, by have := Nat.mod_lt (L - (p.val - L)) hL; omega⟩) := rfl

private lemma swapLREquiv_inr {L : ℕ} (hL : 0 < L) (p : Fin (L + L)) :
    swapLREquiv L hL (Sum.inr p) =
      Sum.inl (if p.val < L then ⟨(L - p.val) % L, by have := Nat.mod_lt (L - p.val) hL; omega⟩
        else ⟨L + (L - (p.val - L)) % L, by have := Nat.mod_lt (L - (p.val - L)) hL; omega⟩) := rfl

private def swapCyclesEquiv (L : ℕ) :
    Fin (L + L) ⊕ Fin (L + L) ≃ Fin (L + L) ⊕ Fin (L + L) :=
  let sw : Fin (L + L) → Fin (L + L) := fun p =>
    if h : p.val < L then ⟨L + p.val, by omega⟩ else ⟨p.val - L, by omega⟩
  have hsw : ∀ p, sw (sw p) = p := by
    intro p; apply Fin.ext; dsimp only [sw]
    by_cases hp : p.val < L
    · have hge : ¬ (L + p.val < L) := by omega
      simp only [hp, ↓reduceDIte, hge]; omega
    · have hlt : p.val - L < L := by omega
      simp only [hp, ↓reduceDIte, hlt]; omega
  Equiv.sumCongr ⟨sw, sw, hsw, hsw⟩ ⟨sw, sw, hsw, hsw⟩

private lemma swapCyclesEquiv_inl (L : ℕ) (p : Fin (L + L)) :
    swapCyclesEquiv L (Sum.inl p) =
      Sum.inl (if h : p.val < L then ⟨L + p.val, by omega⟩ else ⟨p.val - L, by omega⟩) := rfl

private lemma swapCyclesEquiv_inr (L : ℕ) (p : Fin (L + L)) :
    swapCyclesEquiv L (Sum.inr p) =
      Sum.inr (if h : p.val < L then ⟨L + p.val, by omega⟩ else ⟨p.val - L, by omega⟩) := rfl

private lemma shiftEquiv_preserves_cycles {L : ℕ} (hL : 2 ≤ L)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (r1 r2 : ℕ) (rev2 : Bool) :
    let G' := permGraph G (shiftEquiv L r1 r2 rev2)
    (∀ i : Fin L, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) ∧
    (∀ i : Fin L, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) ∧
    (∀ i : Fin L, G'.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) ∧
    (∀ i : Fin L, G'.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) := by
  have hL0 : 0 < L := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
    have hi := i.isLt
    simp only [hi, ↓reduceDIte]
    exact hc1a ⟨(i.val + r1) % L, Nat.mod_lt _ hL0⟩
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inr hL0, shiftEquiv_inl hL0]
    have hi := i.isLt
    have h1 := Nat.mod_lt (i.val + 1) hL0
    simp only [hi, h1, ↓reduceDIte]
    have hmod : ((i.val + 1) % L + r1) % L = ((i.val + r1) % L + 1) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((i.val + r1) % L) 1, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    simpa only [hmod] using hc1b ⟨(i.val + r1) % L, Nat.mod_lt _ hL0⟩
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
    have hi := i.isLt
    have hge : ¬ (L + i.val < L) := by omega
    have hsub : L + i.val - L = i.val := by omega
    simp only [hge, ↓reduceDIte, hsub]
    cases rev2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hc2a ⟨(i.val + r2) % L, Nat.mod_lt _ hL0⟩
    · simp only [↓reduceIte]
      have hmod : (2 * L + r2 % L + 1 - i.val) % L = ((2 * L + r2 % L - i.val) % L + 1) % L := by
        have h1 : 2 * L + r2 % L + 1 - i.val = (2 * L + r2 % L - i.val) + 1 := by omega
        rw [h1, Nat.add_mod, Nat.add_mod ((2 * L + r2 % L - i.val) % L) 1, Nat.mod_mod]
      simpa only [hmod] using (hc2b ⟨(2 * L + r2 % L - i.val) % L, Nat.mod_lt _ hL0⟩).symm
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inr hL0, shiftEquiv_inl hL0]
    have hi := i.isLt
    have h1 := Nat.mod_lt (i.val + 1) hL0
    have hge1 : ¬ (L + i.val < L) := by omega
    have hge2 : ¬ (L + (i.val + 1) % L < L) := by omega
    have hsub1 : L + i.val - L = i.val := by omega
    have hsub2 : L + (i.val + 1) % L - L = (i.val + 1) % L := by omega
    simp only [hge1, hge2, ↓reduceDIte, hsub1, hsub2]
    cases rev2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmod : ((i.val + 1) % L + r2) % L = ((i.val + r2) % L + 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((i.val + r2) % L) 1, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      simpa only [hmod] using hc2b ⟨(i.val + r2) % L, Nat.mod_lt _ hL0⟩
    · simp only [↓reduceIte]
      have hmod : (2 * L + r2 % L + 1 - (i.val + 1) % L) % L = (2 * L + r2 % L - i.val) % L := by
        by_cases hlast : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlast]
          have : 2 * L + r2 % L + 1 - (i.val + 1) = 2 * L + r2 % L - i.val := by omega
          rw [this]
        · have hiL : i.val + 1 = L := by omega
          rw [hiL, Nat.mod_self, Nat.sub_zero]
          have h1 : 2 * L + r2 % L + 1 = (2 * L + r2 % L - i.val) + L := by omega
          rw [h1, Nat.add_mod_right]
      simpa only [hmod] using (hc2a ⟨(2 * L + r2 % L - i.val) % L, Nat.mod_lt _ hL0⟩).symm

private lemma swapLREquiv_preserves_cycles {L : ℕ} (hL : 2 ≤ L)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) :
    let G' := permGraph G (swapLREquiv L (by omega))
    (∀ i : Fin L, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) ∧
    (∀ i : Fin L, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) ∧
    (∀ i : Fin L, G'.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) ∧
    (∀ i : Fin L, G'.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) := by
  have hL0 : 0 < L := by omega
  have hstep_rev : ∀ i : ℕ, i < L → ((L - (i + 1) % L) % L + 1) % L = (L - i) % L := by
    intro i hi
    by_cases hlast : i + 1 < L
    · rw [Nat.mod_eq_of_lt hlast]
      have h1 : L - (i + 1) < L := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : L - (i + 1) + 1 = L - i := by omega
      rw [h2]
    · have hiL : i + 1 = L := by omega
      rw [hiL, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      have : L - i = 1 := by omega
      rw [this]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, swapLREquiv_inl, swapLREquiv_inr]
    simp only [i.isLt, ↓reduceIte]; exact (hc1a ⟨(L - i.val) % L, Nat.mod_lt _ hL0⟩).symm
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, swapLREquiv_inr, swapLREquiv_inl]
    have h1 := Nat.mod_lt (i.val + 1) hL0
    simp only [i.isLt, h1, ↓reduceIte]
    simpa only [hstep_rev i.val i.isLt] using (hc1b ⟨(L - (i.val + 1) % L) % L, Nat.mod_lt _ hL0⟩).symm
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, swapLREquiv_inl, swapLREquiv_inr]
    have hge : ¬ (L + i.val < L) := by omega
    have hsub : L + i.val - L = i.val := by omega
    simp only [hge, ↓reduceIte, hsub]
    exact (hc2a ⟨(L - i.val) % L, Nat.mod_lt _ hL0⟩).symm
  · intro i
    rw [permGraph, SimpleGraph.comap_adj, swapLREquiv_inr, swapLREquiv_inl]
    have h1 := Nat.mod_lt (i.val + 1) hL0
    have hge1 : ¬ (L + i.val < L) := by omega
    have hge2 : ¬ (L + (i.val + 1) % L < L) := by omega
    have hsub1 : L + i.val - L = i.val := by omega
    have hsub2 : L + (i.val + 1) % L - L = (i.val + 1) % L := by omega
    simp only [hge1, hge2, ↓reduceIte, hsub1, hsub2]
    simpa only [hstep_rev i.val i.isLt] using (hc2b ⟨(L - (i.val + 1) % L) % L, Nat.mod_lt _ hL0⟩).symm

/- ### Part 4 Proofs: `m = 5` Joint Two-Cycle Bound (`<= 38`) -/

private lemma m5_killed_ok :
    m5KilledWits.all (fun t => validWit 5 6 [(2 * t.1, 2 * t.2.1 + 1)] t.2.2) = true := by decide

private lemma m5_c2_ok :
    m5C2Wits.all (fun t =>
      let e1 := m5SurvChords.getD t.1 (0, 0)
      let e2 := m5SurvChords.getD t.2.1 (0, 0)
      validWit 5 6 [(2 * e1.1, 2 * e1.2 + 1), (2 * e2.1, 2 * e2.2 + 1)] t.2.2) = true := by decide

private lemma m5_extra3_ok :
    m5Extra3Wits.all (fun t =>
      let ex := (List.range 12).filterMap fun k =>
        if (t.1 >>> k) &&& 1 == 1 then
          let e := m5SurvChords.getD k (0, 0)
          some (2 * e.1, 2 * e.2 + 1)
        else none
      validWit 5 6 ex t.2) = true := by decide

private def m5OrbMasks : List ℕ := [195, 780, 3120, 390, 1560, 2145]

private lemma m5_orbit_classification :
    (List.range 4096).all (fun mk =>
      if popcntL 12 mk < 4 then true
      else if m5C2Wits.any (fun t => ((mk >>> t.1) &&& 1 == 1) && ((mk >>> t.2.1) &&& 1 == 1)) then true
      else if m5Extra3Wits.any (fun t => (mk &&& t.1) == t.1) then true
      else m5OrbMasks.contains mk) = true := by
  have h2 : (List.range 64).all (fun a => (List.range 64).all fun b =>
      let mk := 64 * a + b
      if popcntL 12 mk < 4 then true
      else if m5C2Wits.any (fun t => ((mk >>> t.1) &&& 1 == 1) && ((mk >>> t.2.1) &&& 1 == 1)) then true
      else if m5Extra3Wits.any (fun t => (mk &&& t.1) == t.1) then true
      else m5OrbMasks.contains mk) = true := by decide
  rw [List.all_eq_true]
  intro mk hmk
  rw [List.mem_range] at hmk
  have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp h2) (mk / 64) (List.mem_range.mpr (by omega))))
    (mk % 64) (List.mem_range.mpr (by omega))
  have heq : 64 * (mk / 64) + mk % 64 = mk := by omega
  simpa only [heq] using h1

private lemma m5_cliques_cover_ok :
    (List.range 72).all (fun idx => m5Cliques.any fun cl => cl.contains idx) = true := by decide

private lemma m5_cliques_wits_ok :
    m5Cliques.length = 6 ∧
    m5ClPairWits.all (fun t =>
      let e1 := m5CrossEdges.getD t.1 (0, 0)
      let e2 := m5CrossEdges.getD t.2.1 (0, 0)
      validWit 5 6 [(0, 5), (0, 7), (6, 1), (6, 11), e1, e2] t.2.2) = true := by
  refine ⟨by decide, ?_⟩
  have hch : m5ClPWChunks.all (fun ch => ch.all fun t =>
      let e1 := m5CrossEdges.getD t.1 (0, 0)
      let e2 := m5CrossEdges.getD t.2.1 (0, 0)
      validWit 5 6 [(0, 5), (0, 7), (6, 1), (6, 11), e1, e2] t.2.2) = true := by decide
  rw [List.all_eq_true]
  intro t ht
  rw [m5ClPairWits, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma m5_cliques_pairs_ok :
    m5Cliques.all (fun cl =>
      cl.all fun a => cl.all fun b =>
        if a < b then m5ClPairWits.any fun t => t.1 == a && t.2.1 == b else true) = true := by
  have hfast : m5Cliques.all (fun cl =>
      cl.all fun a => cl.all fun b =>
        if a < b then m5ClPWChunks.any fun ch => ch.any fun t => t.1 == a && t.2.1 == b else true) = true := by decide
  rw [List.all_eq_true]
  intro cl hcl; rw [List.all_eq_true]
  intro a ha; rw [List.all_eq_true]
  intro b hb
  have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hfast) cl hcl)) a ha)) b hb
  split_ifs at h1 ⊢
  · rw [List.any_eq_true] at h1 ⊢
    obtain ⟨ch, hchm, ht⟩ := h1
    rw [List.any_eq_true] at ht
    obtain ⟨t, htm, hteq⟩ := ht
    exact ⟨t, by rw [m5ClPairWits, List.mem_flatten]; exact ⟨ch, hchm, htm⟩, hteq⟩
  · rfl

private lemma m5_e12_le_six_of_c1_4
    (G : SimpleGraph (Fin 12 ⊕ Fin 12))
    (hc1a : ∀ i : Fin 6, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin 6, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩))
    (hc2a : ∀ i : Fin 6, G.Adj (Sum.inl ⟨6 + i.val, by omega⟩) (Sum.inr ⟨6 + i.val, by omega⟩))
    (hc2b : ∀ i : Fin 6, G.Adj (Sum.inr ⟨6 + i.val, by omega⟩)
      (Sum.inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩))
    (hno10 : ¬ (cycleGraph 10 ⊑ G))
    (hch1 : G.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨2, by omega⟩))
    (hch2 : G.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨3, by omega⟩))
    (hch3 : G.Adj (Sum.inl ⟨3, by omega⟩) (Sum.inr ⟨0, by omega⟩))
    (hch4 : G.Adj (Sum.inl ⟨3, by omega⟩) (Sum.inr ⟨5, by omega⟩)) :
    (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
      ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 6 := by
  -- Map each cross edge p to its index in Fin 72 (m5CrossEdges)
  let crossIdx : Fin 12 × Fin 12 → ℕ := fun p =>
    if p.1.val < 6 then 6 * (2 * p.1.val) + (p.2.val - 6)
    else 6 * (2 * p.2.val + 1) + (p.1.val - 6)
  have hEdgeAdj : ∀ idx : ℕ, idx < 72 →
      let e := m5CrossEdges.getD idx (0, 0)
      ∃ (h1 : e.1 < 24) (h2 : e.2 < 24),
        (G.Adj (vertOf 6 e.1 h1) (vertOf 6 e.2 h2) ↔
          ∃ p : Fin 12 × Fin 12, ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            crossIdx p = idx ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)) := by
    intro idx hidx
    -- Direct check via coordinates of m5CrossEdges[idx]
    have hspec : (List.range 72).all (fun k =>
        let e := m5CrossEdges.getD k (0, 0)
        e.1 < 12 && 12 ≤ e.2 && e.2 < 24 && (e.1 + e.2) % 2 == 1 &&
        (if e.1 % 2 == 0 then 6 * e.1 + (e.2 - 12) / 2 == k else 6 * e.1 + (e.2 - 12) / 2 == k)) = true := by decide
    have hk := (List.all_eq_true.mp hspec) idx (List.mem_range.mpr hidx)
    dsimp only at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    rcases hk with ⟨⟨⟨⟨he1, he2lo⟩, he2hi⟩, hpar⟩, hidx_eq⟩
    refine ⟨by omega, by omega, ?_⟩
    set e := m5CrossEdges.getD idx (0, 0)
    by_cases he1e : e.1 % 2 = 0
    · have he2o : (e.2 - 12) % 2 = 1 := by omega
      have h1 : vertOf 6 e.1 (by omega) = Sum.inl ⟨e.1 / 2, by omega⟩ := by
        have := vertOf_c1_left 6 (e.1 / 2) (by omega)
        have heq : 2 * (e.1 / 2) = e.1 := by omega
        simpa only [heq] using this
      have h2 : vertOf 6 e.2 (by omega) = Sum.inr ⟨6 + (e.2 - 12) / 2, by omega⟩ := by
        have := vertOf_c2_right 6 ((e.2 - 12) / 2) (by omega)
        have heq : 2 * 6 + 2 * ((e.2 - 12) / 2) + 1 = e.2 := by omega
        simpa only [heq] using this
      rw [h1, h2]
      constructor
      · intro hadj
        refine ⟨(⟨e.1 / 2, by omega⟩, ⟨6 + (e.2 - 12) / 2, by omega⟩),
          Or.inl ⟨show e.1 / 2 < 6 by omega, show 6 ≤ 6 + (e.2 - 12) / 2 by omega⟩, ?_, hadj⟩
        dsimp only [crossIdx]
        have hlt : e.1 / 2 < 6 := by omega
        simp only [hlt, ↓reduceIte]
        have : 6 * (2 * (e.1 / 2)) + (6 + (e.2 - 12) / 2 - 6) = 6 * e.1 + (e.2 - 12) / 2 := by omega
        rw [this]; simpa [he1e] using hidx_eq
      · rintro ⟨p, hp, hci, hadj⟩
        dsimp only [crossIdx] at hci
        rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · simp only [hp1, ↓reduceIte] at hci
          have h1eq : 6 * e.1 + (e.2 - 12) / 2 = idx := by simpa [he1e] using hidx_eq
          have hp1eq : p.1.val = e.1 / 2 := by omega
          have hp2eq : p.2.val = 6 + (e.2 - 12) / 2 := by omega
          have hpe1 : p.1 = ⟨e.1 / 2, by omega⟩ := Fin.ext hp1eq
          have hpe2 : p.2 = ⟨6 + (e.2 - 12) / 2, by omega⟩ := Fin.ext hp2eq
          rwa [← hpe1, ← hpe2]
        · have hnot : ¬ (p.1.val < 6) := by omega
          simp only [hnot, ↓reduceIte] at hci
          have h1eq : 6 * e.1 + (e.2 - 12) / 2 = idx := by simpa [he1e] using hidx_eq
          omega
    · have he2e : (e.2 - 12) % 2 = 0 := by omega
      have h1 : vertOf 6 e.1 (by omega) = Sum.inr ⟨e.1 / 2, by omega⟩ := by
        have := vertOf_c1_right 6 (e.1 / 2) (by omega)
        have heq : 2 * (e.1 / 2) + 1 = e.1 := by omega
        simpa only [heq] using this
      have h2 : vertOf 6 e.2 (by omega) = Sum.inl ⟨6 + (e.2 - 12) / 2, by omega⟩ := by
        have := vertOf_c2_left 6 ((e.2 - 12) / 2) (by omega)
        have heq : 2 * 6 + 2 * ((e.2 - 12) / 2) = e.2 := by omega
        simpa only [heq] using this
      rw [h1, h2]
      constructor
      · intro hadj
        refine ⟨(⟨6 + (e.2 - 12) / 2, by omega⟩, ⟨e.1 / 2, by omega⟩),
          Or.inr ⟨show 6 ≤ 6 + (e.2 - 12) / 2 by omega, show e.1 / 2 < 6 by omega⟩, ?_, hadj.symm⟩
        dsimp only [crossIdx]
        have hnot : ¬ (6 + (e.2 - 12) / 2 < 6) := by omega
        simp only [hnot, ↓reduceIte]
        have : 6 * (2 * (e.1 / 2) + 1) + (6 + (e.2 - 12) / 2 - 6) = 6 * e.1 + (e.2 - 12) / 2 := by omega
        rw [this]; simpa [he1e] using hidx_eq
      · rintro ⟨p, hp, hci, hadj⟩
        dsimp only [crossIdx] at hci
        rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · simp only [hp1, ↓reduceIte] at hci
          have h1eq : 6 * e.1 + (e.2 - 12) / 2 = idx := by simpa [he1e] using hidx_eq
          omega
        · have hnot : ¬ (p.1.val < 6) := by omega
          simp only [hnot, ↓reduceIte] at hci
          have h1eq : 6 * e.1 + (e.2 - 12) / 2 = idx := by simpa [he1e] using hidx_eq
          have hp1eq : p.1.val = 6 + (e.2 - 12) / 2 := by omega
          have hp2eq : p.2.val = e.1 / 2 := by omega
          have hpe1 : p.1 = ⟨6 + (e.2 - 12) / 2, by omega⟩ := Fin.ext hp1eq
          have hpe2 : p.2 = ⟨e.1 / 2, by omega⟩ := Fin.ext hp2eq
          rw [← hpe1, ← hpe2]; exact hadj.symm
  -- No two distinct indices a < b in the same clique of m5Cliques can both be active!
  let Act : Finset ℕ := (Finset.range 72).filter fun idx =>
    ∃ p : Fin 12 × Fin 12, ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
      crossIdx p = idx ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hcard_eq : (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
      ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ Act.card := by
    refine Finset.card_le_card_of_injOn crossIdx ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_filter] at hp
      rw [Finset.mem_coe, mem_filter, Finset.mem_range]
      refine ⟨?_, p, hp.2.1, rfl, hp.2.2⟩
      dsimp only [crossIdx]
      rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, ↓reduceIte]; have := p.2.isLt; omega
      · have hnot : ¬ (p.1.val < 6) := by omega
        simp only [hnot, ↓reduceIte]; have := p.1.isLt; omega
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe, mem_filter] at hp1 hp2
      dsimp only [crossIdx] at heq
      rcases hp1.2.1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp2.2.1 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · simp only [h1a, h2a, ↓reduceIte] at heq
        have := p1.2.isLt; have := p2.2.isLt
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · have hn2 : ¬ (p2.1.val < 6) := by omega
        simp only [h1a, hn2, ↓reduceIte] at heq
        have := p1.2.isLt; have := p2.1.isLt; omega
      · have hn1 : ¬ (p1.1.val < 6) := by omega
        simp only [hn1, h2a, ↓reduceIte] at heq
        have := p1.1.isLt; have := p2.2.isLt; omega
      · have hn1 : ¬ (p1.1.val < 6) := by omega
        have hn2 : ¬ (p2.1.val < 6) := by omega
        simp only [hn1, hn2, ↓reduceIte] at heq
        have := p1.1.isLt; have := p2.1.isLt
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  -- Each clique in m5Cliques hits Act in <= 1 element!
  have hpair_no : ∀ a b : ℕ, a < 72 → b < 72 → a < b →
      (m5ClPairWits.any fun t => t.1 == a && t.2.1 == b) = true →
      ¬ (a ∈ Act ∧ b ∈ Act) := by
    intro a b ha hb hab hmem ⟨haAct, hbAct⟩
    rw [List.any_eq_true] at hmem
    obtain ⟨t, htmem, hteq⟩ := hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hteq
    have hwit := (List.all_eq_true.mp m5_cliques_wits_ok.2) t htmem
    rw [hteq.1, hteq.2] at hwit
    obtain ⟨ha1, ha2, haiff⟩ := hEdgeAdj a ha
    obtain ⟨hb1, hb2, hbiff⟩ := hEdgeAdj b hb
    have hadj_a : G.Adj (vertOf 6 (m5CrossEdges.getD a (0, 0)).1 ha1)
        (vertOf 6 (m5CrossEdges.getD a (0, 0)).2 ha2) := haiff.mpr (mem_filter.mp haAct).2
    have hadj_b : G.Adj (vertOf 6 (m5CrossEdges.getD b (0, 0)).1 hb1)
        (vertOf 6 (m5CrossEdges.getD b (0, 0)).2 hb2) := hbiff.mpr (mem_filter.mp hbAct).2
    apply hno10
    refine validWit_sound (by omega) (by omega) G hc1a hc1b hc2a hc2b _ ?_ t.2.2 hwit
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by omega, by simpa only [vertOf_c1_left 6 0 (by omega), vertOf_c1_right 6 2 (by omega)] using hch1⟩
    · exact ⟨by omega, by omega, by simpa only [vertOf_c1_left 6 0 (by omega), vertOf_c1_right 6 3 (by omega)] using hch2⟩
    · exact ⟨by omega, by omega, by simpa only [vertOf_c1_left 6 3 (by omega), vertOf_c1_right 6 0 (by omega)] using hch3⟩
    · exact ⟨by omega, by omega, by simpa only [vertOf_c1_left 6 3 (by omega), vertOf_c1_right 6 5 (by omega)] using hch4⟩
    · exact ⟨ha1, ha2, hadj_a⟩
    · exact ⟨hb1, hb2, hadj_b⟩
  -- Cover Act by the 6 cliques => Act.card <= 6!
  have hAct_le : Act.card ≤ m5Cliques.length := by
    have hcov : ∀ idx ∈ Act, ∃ c : Fin m5Cliques.length, (m5Cliques[c.val]).contains idx = true := by
      intro idx hidx
      have hlt : idx < 72 := Finset.mem_range.mp (mem_filter.mp hidx).1
      have h1 := (List.all_eq_true.mp m5_cliques_cover_ok) idx (List.mem_range.mpr hlt)
      rw [List.any_eq_true] at h1
      obtain ⟨cl, hclmem, hcont⟩ := h1
      obtain ⟨c, hc⟩ := List.mem_iff_get.mp hclmem
      simp only [List.get_eq_getElem] at hc
      exact ⟨c, by simpa [hc] using hcont⟩
    choose f hf using hcov
    have hinj : Set.InjOn (fun idx => if h : idx ∈ Act then f idx h else ⟨0, by decide⟩) (Act : Set ℕ) := by
      intro a ha b hb heq
      rw [Finset.mem_coe] at ha hb
      simp only [ha, hb, ↓reduceDIte] at heq
      by_contra hne
      have hca := hf a ha
      have hcb := hf b hb
      rw [← heq] at hcb
      have hcl_mem : m5Cliques[(f a ha).val] ∈ m5Cliques := List.getElem_mem _
      have hcl_ok := (List.all_eq_true.mp m5_cliques_pairs_ok) _ hcl_mem
      have hal : a ∈ m5Cliques[(f a ha).val] := List.contains_iff_mem.mp hca
      have hbl : b ∈ m5Cliques[(f a ha).val] := List.contains_iff_mem.mp hcb
      have halt : a < 72 := Finset.mem_range.mp (mem_filter.mp ha).1
      have hblt : b < 72 := Finset.mem_range.mp (mem_filter.mp hb).1
      rcases Nat.lt_or_gt_of_ne hne with hab | hba
      · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_ok) a hal)) b hbl
        simp only [hab, ↓reduceIte] at hp
        exact hpair_no a b halt hblt hab hp ⟨ha, hb⟩
      · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_ok) b hbl)) a hal
        simp only [hba, ↓reduceIte] at hp
        exact hpair_no b a hblt halt hba hp ⟨hb, ha⟩
    have hcard_le := Finset.card_le_card_of_injOn
      (fun idx => if h : idx ∈ Act then f idx h else ⟨0, by decide⟩)
      (fun idx _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard_le
  have hlen6 : m5Cliques.length = 6 := by decide
  omega

private lemma m5_e12_le_8_delsarte (hcc : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1)
    (G : SimpleGraph (Fin 12 ⊕ Fin 12))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hc1a : ∀ i : Fin 6, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin 6, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩))
    (hc2a : ∀ i : Fin 6, G.Adj (Sum.inl ⟨6 + i.val, by omega⟩) (Sum.inr ⟨6 + i.val, by omega⟩))
    (hc2b : ∀ i : Fin 6, G.Adj (Sum.inr ⟨6 + i.val, by omega⟩)
      (Sum.inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩))
    (hno10 : ¬ (cycleGraph 10 ⊑ G)) :
    (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
      ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 8 := by
  let alt : Fin 6 → ℤ := fun i => if i.val % 2 = 0 then 1 else -1
  let one : Fin 6 → ℤ := fun _ => 1
  let zero : Fin 6 → ℤ := fun _ => 0
  let terms : List ((Fin 6 → ℤ) × (Fin 6 → ℤ) × (Fin 6 → ℤ) × (Fin 6 → ℤ) × ℕ) :=
    [(one, zero, alt, zero, 1), (alt, zero, one, zero, 1), (alt, zero, alt, zero, 1)]
  have hdel := hcc.2.2.2.2.2.2.2 5 1 1 (by omega) (by omega) (by omega) G hbip hc1a hc1b hc2a hc2b
    (fun k hk1 hk2 => by
      have hk5 : k = 5 := by omega
      subst hk5
      exact hno10)
    terms 3 1 (by omega) (by decide) (by decide)
  exact hdel

private lemma engine_m5_two_cycle (hcc : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1)
    (G : SimpleGraph (Fin 12 ⊕ Fin 12))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hc1a : ∀ i : Fin 6, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin 6, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩))
    (hc2a : ∀ i : Fin 6, G.Adj (Sum.inl ⟨6 + i.val, by omega⟩) (Sum.inr ⟨6 + i.val, by omega⟩))
    (hc2b : ∀ i : Fin 6, G.Adj (Sum.inr ⟨6 + i.val, by omega⟩)
      (Sum.inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩))
    (hno10 : ¬ (cycleGraph 10 ⊑ G)) :
    (Finset.univ.filter fun p : Fin 12 × Fin 12 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 38 := by
  let E1 := Finset.univ.filter fun p : Fin 12 × Fin 12 =>
    p.1.val < 6 ∧ p.2.val < 6 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E2 := Finset.univ.filter fun p : Fin 12 × Fin 12 =>
    6 ≤ p.1.val ∧ 6 ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E12 := Finset.univ.filter fun p : Fin 12 × Fin 12 =>
    ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
      G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hpart : (Finset.univ.filter fun p : Fin 12 × Fin 12 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
      E1.card + E2.card + E12.card := by
    have hu : (Finset.univ.filter fun p : Fin 12 × Fin 12 => G.Adj (Sum.inl p.1) (Sum.inr p.2)) =
        (E1 ∪ E2) ∪ E12 := by
      ext p; simp only [E1, E2, E12, mem_union, mem_filter, mem_univ, true_and]
      by_cases h1 : p.1.val < 6 <;> by_cases h2 : p.2.val < 6
      · have h1n : ¬ (6 ≤ p.1.val) := by omega
        have h2n : ¬ (6 ≤ p.2.val) := by omega
        simp [h1, h2, h1n, h2n]
      · have h2ge : 6 ≤ p.2.val := by omega
        have h1n : ¬ (6 ≤ p.1.val) := by omega
        simp [h1, h2, h1n, h2ge]
      · have h1ge : 6 ≤ p.1.val := by omega
        have h2n : ¬ (6 ≤ p.2.val) := by omega
        simp [h1, h2, h1ge, h2n]
      · have h1ge : 6 ≤ p.1.val := by omega
        have h2ge : 6 ≤ p.2.val := by omega
        simp [h1, h2, h1ge, h2ge]
    have hd12 : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [E1, E2, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hd3 : Disjoint (E1 ∪ E2) E12 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [E1, E2, E12, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
    rw [hu, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd12]
  have hE12_le8 : E12.card ≤ 8 := m5_e12_le_8_delsarte hcc G hbip hc1a hc1b hc2a hc2b hno10
  -- Helper: for ANY valid H, C_1 has <= 16 edges, AND if C_1 has = 16 edges then E12(H) <= 6!
  have h16_gives_6 : ∀ H : SimpleGraph (Fin 12 ⊕ Fin 12),
      (∀ i : Fin 6, H.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin 6, H.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
      (∀ i : Fin 6, H.Adj (Sum.inl ⟨6 + i.val, by omega⟩) (Sum.inr ⟨6 + i.val, by omega⟩)) →
      (∀ i : Fin 6, H.Adj (Sum.inr ⟨6 + i.val, by omega⟩)
        (Sum.inl ⟨6 + (i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩)) →
      ¬ (cycleGraph 10 ⊑ H) →
      (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
        p.1.val < 6 ∧ p.2.val < 6 ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 16 ∧
      ((Finset.univ.filter fun p : Fin 12 × Fin 12 =>
        p.1.val < 6 ∧ p.2.val < 6 ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)).card = 16 →
       (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
        ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
          H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 6) := by
    intro H h1a h1b h2a h2b hnoH
    -- Show none of the 12 killed chords are in H
    have hno_killed : ∀ i j : Fin 6, (j.val + 6 - i.val) % 6 = 1 ∨ (j.val + 6 - i.val) % 6 = 4 →
        ¬ H.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨j.val, by omega⟩) := by
      intro i j hd hadj
      have hmem : ∃ t ∈ m5KilledWits, t.1 = i.val ∧ t.2.1 = j.val := by
        have hcheck : (List.range 6).all (fun a => (List.range 6).all fun b =>
            if (b + 6 - a) % 6 == 1 || (b + 6 - a) % 6 == 4 then
              m5KilledWits.any fun t => t.1 == a && t.2.1 == b
            else true) = true := by decide
        have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hcheck) i.val (List.mem_range.mpr i.isLt)))
          j.val (List.mem_range.mpr j.isLt)
        have hcond : (((j.val + 6 - i.val) % 6 == 1) || ((j.val + 6 - i.val) % 6 == 4)) = true := by
          rcases hd with h | h <;> simp [h]
        rw [hcond] at h1; simp only [↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
        exact h1
      obtain ⟨t, htmem, hti, htj⟩ := hmem
      have hw := (List.all_eq_true.mp m5_killed_ok) t htmem
      apply hnoH
      refine validWit_sound (by omega) (by omega) H h1a h1b h2a h2b _ ?_ t.2.2 hw
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      refine ⟨by omega, by omega, ?_⟩
      dsimp only
      have h1 : vertOf 6 (2 * t.1) (by omega) = Sum.inl ⟨i.val, by omega⟩ := by
        have hv := vertOf_c1_left 6 t.1 (by omega)
        simpa only [hti] using hv
      have h2 : vertOf 6 (2 * t.2.1 + 1) (by omega) = Sum.inr ⟨j.val, by omega⟩ := by
        have hv := vertOf_c1_right 6 t.2.1 (by omega)
        simpa only [htj] using hv
      rw [h1, h2]
      exact hadj
    -- Build the 12-bit mask of surviving chords present in H
    let chordOn : ℕ → Prop := fun k =>
      let e := m5SurvChords.getD k (0, 0)
      ∃ (h1 : e.1 < 6) (h2 : e.2 < 6), H.Adj (Sum.inl ⟨e.1, by omega⟩) (Sum.inr ⟨e.2, by omega⟩)
    let mk : ℕ := (List.range 12).foldl (fun acc k =>
      if decide (chordOn k) then acc ||| (1 <<< k) else acc) 0
    have hmk_bit : mk < 4096 ∧ ∀ k : ℕ, mk.testBit k = (decide (k < 12) && decide (chordOn k)) :=
      foldl_or_bit 12 (fun k => decide (chordOn k))
    -- Bound C1E.card <= 12 + popcntL 12 mk!
    have hC1_le_pop : (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
        p.1.val < 6 ∧ p.2.val < 6 ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 12 + popcntL 12 mk := by
      unfold popcntL
      rw [popcntL_aux]
      let C1E := Finset.univ.filter fun p : Fin 12 × Fin 12 =>
        p.1.val < 6 ∧ p.2.val < 6 ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)
      let CycE := C1E.filter fun p => p.2.val = p.1.val ∨ p.1.val = (p.2.val + 1) % 6
      let NonCycE := C1E.filter fun p => ¬ (p.2.val = p.1.val ∨ p.1.val = (p.2.val + 1) % 6)
      have hCyc_le : CycE.card ≤ 12 := by
        have hsub : CycE ⊆ (Finset.univ.image fun i : Fin 6 => (⟨i.val, by omega⟩, ⟨i.val, by omega⟩)) ∪
            (Finset.univ.image fun i : Fin 6 => (⟨(i.val + 1) % 6, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 6); omega⟩, ⟨i.val, by omega⟩)) := by
          intro p hp
          rw [mem_filter] at hp
          rw [mem_union, mem_image, mem_image]
          rcases hp.2 with h | h
          · left; refine ⟨⟨p.1.val, (mem_filter.mp hp.1).2.1⟩, mem_univ _, Prod.ext rfl (Fin.ext h.symm)⟩
          · right; refine ⟨⟨p.2.val, (mem_filter.mp hp.1).2.2.1⟩, mem_univ _, Prod.ext (Fin.ext h.symm) rfl⟩
        calc CycE.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 6 + 6 := Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
          _ = 12 := rfl
      have hsum : CycE.card + NonCycE.card = C1E.card := by
        have hu : CycE ∪ NonCycE = C1E := by
          ext p; simp only [CycE, NonCycE, mem_union, mem_filter]; tauto
        have hd : Disjoint CycE NonCycE := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hNon_le : NonCycE.card ≤ ((Finset.range 12).filter fun k => mk.testBit k).card := by
        let idxOf : Fin 12 × Fin 12 → ℕ := fun p =>
          2 * p.1.val + (if (p.2.val + 6 - p.1.val) % 6 = 2 then 0 else 1)
        refine Finset.card_le_card_of_injOn idxOf ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, mem_filter, mem_filter] at hp
          rcases hp with ⟨⟨_, hp1, hp2, hadj⟩, hnotcyc⟩
          have hd_ne0 : (p.2.val + 6 - p.1.val) % 6 ≠ 0 := by omega
          have hd_ne5 : (p.2.val + 6 - p.1.val) % 6 ≠ 5 := by omega
          have hd_ne1 : (p.2.val + 6 - p.1.val) % 6 ≠ 1 :=
            fun h => hno_killed ⟨p.1.val, hp1⟩ ⟨p.2.val, hp2⟩ (Or.inl h) hadj
          have hd_ne4 : (p.2.val + 6 - p.1.val) % 6 ≠ 4 :=
            fun h => hno_killed ⟨p.1.val, hp1⟩ ⟨p.2.val, hp2⟩ (Or.inr h) hadj
          have hd23 : (p.2.val + 6 - p.1.val) % 6 = 2 ∨ (p.2.val + 6 - p.1.val) % 6 = 3 := by omega
          have hsurv_eq : (List.range 6).all (fun a =>
              m5SurvChords.getD (2 * a) (0, 0) == (a, (a + 2) % 6) &&
              m5SurvChords.getD (2 * a + 1) (0, 0) == (a, (a + 3) % 6)) = true := by decide
          have hsa := (List.all_eq_true.mp hsurv_eq) p.1.val (List.mem_range.mpr hp1)
          simp only [Bool.and_eq_true, beq_iff_eq] at hsa
          rw [Finset.mem_coe, mem_filter, Finset.mem_range]
          have hidx_lt : idxOf p < 12 := by dsimp only [idxOf]; split_ifs <;> omega
          refine ⟨hidx_lt, ?_⟩
          rw [hmk_bit.2 (idxOf p)]
          simp only [hidx_lt, decide_true, Bool.true_and, decide_eq_true_eq]
          dsimp only [chordOn, idxOf]
          rcases hd23 with h2 | h3
          · simp only [h2, ↓reduceIte, Nat.add_zero, hsa.1]
            have hp2eq : (p.1.val + 2) % 6 = p.2.val := by omega
            refine ⟨hp1, by omega, ?_⟩
            simpa only [hp2eq] using hadj
          · have hne2 : (p.2.val + 6 - p.1.val) % 6 ≠ 2 := by omega
            simp only [hne2, ↓reduceIte, hsa.2]
            have hp2eq : (p.1.val + 3) % 6 = p.2.val := by omega
            refine ⟨hp1, by omega, ?_⟩
            simpa only [hp2eq] using hadj
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_coe, mem_filter, mem_filter] at hp1 hp2
          rcases hp1 with ⟨⟨_, h1a, h1b, hadj1⟩, hnc1⟩
          rcases hp2 with ⟨⟨_, h2a, h2b, hadj2⟩, hnc2⟩
          have hd1 : (p1.2.val + 6 - p1.1.val) % 6 = 2 ∨ (p1.2.val + 6 - p1.1.val) % 6 = 3 := by
            have h1 : (p1.2.val + 6 - p1.1.val) % 6 ≠ 1 := fun h => hno_killed ⟨p1.1.val, h1a⟩ ⟨p1.2.val, h1b⟩ (Or.inl h) hadj1
            have h4 : (p1.2.val + 6 - p1.1.val) % 6 ≠ 4 := fun h => hno_killed ⟨p1.1.val, h1a⟩ ⟨p1.2.val, h1b⟩ (Or.inr h) hadj1
            omega
          have hd2 : (p2.2.val + 6 - p2.1.val) % 6 = 2 ∨ (p2.2.val + 6 - p2.1.val) % 6 = 3 := by
            have h1 : (p2.2.val + 6 - p2.1.val) % 6 ≠ 1 := fun h => hno_killed ⟨p2.1.val, h2a⟩ ⟨p2.2.val, h2b⟩ (Or.inl h) hadj2
            have h4 : (p2.2.val + 6 - p2.1.val) % 6 ≠ 4 := fun h => hno_killed ⟨p2.1.val, h2a⟩ ⟨p2.2.val, h2b⟩ (Or.inr h) hadj2
            omega
          dsimp only [idxOf] at heq
          rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> simp [h1, h2] at heq <;>
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      change C1E.card ≤ 12 + ((Finset.range 12).filter fun k => mk.testBit k).card
      omega
    -- No 2-chord or 3-chord conflict in mk!
    have hno_c2 : m5C2Wits.any (fun t => ((mk >>> t.1) &&& 1 == 1) && ((mk >>> t.2.1) &&& 1 == 1)) = false := by
      rw [Bool.eq_false_iff]; intro h
      rw [List.any_eq_true] at h
      obtain ⟨t, htmem, htbits⟩ := h
      rw [Bool.and_eq_true, shift_and_one_beq_one, shift_and_one_beq_one, hmk_bit.2 t.1, hmk_bit.2 t.2.1] at htbits
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htbits
      obtain ⟨h1a', h1b', h1adj⟩ := htbits.1.2
      obtain ⟨h2a', h2b', h2adj⟩ := htbits.2.2
      have hw := (List.all_eq_true.mp m5_c2_ok) t htmem
      apply hnoH
      refine validWit_sound (by omega) (by omega) H h1a h1b h2a h2b _ ?_ t.2.2 hw
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine ⟨by omega, by omega, ?_⟩
        rw [vertOf_c1_left 6 _ h1a', vertOf_c1_right 6 _ h1b']
        exact h1adj
      · refine ⟨by omega, by omega, ?_⟩
        rw [vertOf_c1_left 6 _ h2a', vertOf_c1_right 6 _ h2b']
        exact h2adj
    have hno_e3 : m5Extra3Wits.any (fun t => (mk &&& t.1) == t.1) = false := by
      rw [Bool.eq_false_iff]; intro h
      rw [List.any_eq_true] at h
      obtain ⟨t, htmem, hsub⟩ := h
      rw [beq_iff_eq] at hsub
      have hw := (List.all_eq_true.mp m5_extra3_ok) t htmem
      apply hnoH
      refine validWit_sound (by omega) (by omega) H h1a h1b h2a h2b _ ?_ t.2 hw
      intro e he
      rw [List.mem_filterMap] at he
      obtain ⟨k, hk, hkopt⟩ := he
      rw [List.mem_range] at hk
      by_cases hkb : ((t.1 >>> k) &&& 1 == 1) = true
      · simp only [hkb, ↓reduceIte, Option.some.injEq] at hkopt
        subst hkopt
        rw [shift_and_one_beq_one] at hkb
        have hmk_k : mk.testBit k = true := by
          have := congrArg (fun n => n.testBit k) hsub
          rw [Nat.testBit_and, hkb, Bool.and_true] at this
          exact this
        have hmb := hmk_bit.2 k
        rw [hmk_k] at hmb
        simp only [hk, decide_true, Bool.true_and] at hmb
        obtain ⟨h1a', h1b', h1adj⟩ := of_decide_eq_true hmb.symm
        refine ⟨by omega, by omega, ?_⟩
        rw [vertOf_c1_left 6 _ h1a', vertOf_c1_right 6 _ h1b']
        exact h1adj
      · simp only [hkb, ↓reduceIte] at hkopt; cases hkopt
    have horb := (List.all_eq_true.mp m5_orbit_classification) mk (List.mem_range.mpr hmk_bit.1)
    have hpop_le4 : popcntL 12 mk ≤ 4 := by
      by_cases hlt4 : popcntL 12 mk < 4
      · omega
      · simp only [hlt4, ↓reduceIte, hno_c2, hno_e3, Bool.false_eq_true] at horb
        have hmem_orb : mk ∈ m5OrbMasks := List.contains_iff_mem.mp horb
        simp only [m5OrbMasks, List.mem_cons, List.not_mem_nil, or_false] at hmem_orb
        rcases hmem_orb with hmk | hmk | hmk | hmk | hmk | hmk <;> rw [hmk] <;> decide
    refine ⟨by omega, ?_⟩
    intro hC1_16
    have hnotlt : ¬ (popcntL 12 mk < 4) := by omega
    simp only [hnotlt, ↓reduceIte, hno_c2, hno_e3, Bool.false_eq_true] at horb
    have hmem_orb : mk ∈ m5OrbMasks := List.contains_iff_mem.mp horb
    have hbit_adj : ∀ k : ℕ, k < 12 → mk.testBit k = true → chordOn k := by
      intro k hk htb
      have hmb := hmk_bit.2 k; rw [htb] at hmb
      simp only [hk, decide_true, Bool.true_and] at hmb
      exact of_decide_eq_true hmb.symm
    -- Helper: shift by r preserves e12 card
    have hshift_e12 : ∀ r : ℕ,
        let H' := permGraph H (shiftEquiv 6 r 0 false)
        (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            H.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            H'.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
      intro r
      let e := shiftEquiv 6 r 0 false
      refine Finset.card_bij (fun p _ =>
        (⟨if p.1.val < 6 then (p.1.val + 6 - r % 6) % 6 else p.1.val, by split_ifs <;> omega⟩,
         ⟨if p.2.val < 6 then (p.2.val + 6 - r % 6) % 6 else p.2.val, by split_ifs <;> omega⟩)) ?_ ?_ ?_
      · intro p hp
        rw [mem_filter] at hp ⊢
        refine ⟨mem_univ _, ?_, ?_⟩
        · rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; have h2n : ¬ (p.2.val < 6) := by omega
            simp only [h1, h2n, ↓reduceIte]; exact ⟨Nat.mod_lt _ (by omega), h2⟩
          · right; have h1n : ¬ (p.1.val < 6) := by omega
            simp only [h1n, h2, ↓reduceIte]; exact ⟨h1, Nat.mod_lt _ (by omega)⟩
        · have h6 : 0 < 6 := by omega
          rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl h6, shiftEquiv_inr h6]
          rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h2n : ¬ (p.2.val < 6) := by omega
            have h1m := Nat.mod_lt (p.1.val + 6 - r % 6) h6
            simp only [h1, h2n, ↓reduceIte, h1m, ↓reduceDIte, Bool.false_eq_true]
            have h1eq : ((p.1.val + 6 - r % 6) % 6 + r) % 6 = p.1.val := mod_sub_add_cancel h6 h1
            have h2eq : 6 + (p.2.val - 6 + 0) % 6 = p.2.val := by
              have : p.2.val - 6 < 6 := by have := p.2.isLt; omega
              rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
            simpa only [h1eq, h2eq] using hp.2.2
          · have h1n : ¬ (p.1.val < 6) := by omega
            have h2m := Nat.mod_lt (p.2.val + 6 - r % 6) h6
            simp only [h1n, h2, ↓reduceIte, h2m, ↓reduceDIte, Bool.false_eq_true]
            have h2eq : ((p.2.val + 6 - r % 6) % 6 + r) % 6 = p.2.val := mod_sub_add_cancel h6 h2
            have h1eq : 6 + (p.1.val - 6 + 0) % 6 = p.1.val := by
              have : p.1.val - 6 < 6 := by have := p.1.isLt; omega
              rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
            simpa only [h1eq, h2eq] using hp.2.2
      · intro p1 hp1 p2 hp2 heq
        have h1 := congrArg (fun q => q.1.val) heq
        have h2 := congrArg (fun q => q.2.val) heq
        dsimp only at h1 h2
        have hr := Nat.mod_lt r (by omega : 0 < 6)
        have hinv : ∀ a b : ℕ, a < 6 → b < 6 → (a + 6 - r % 6) % 6 = (b + 6 - r % 6) % 6 → a = b := by
          intro a b ha hb h; omega
        by_cases h1a : p1.1.val < 6 <;> by_cases h2a : p2.1.val < 6 <;>
        by_cases h1b : p1.2.val < 6 <;> by_cases h2b : p2.2.val < 6 <;>
          simp only [h1a, h2a, h1b, h2b, ↓reduceIte] at h1 h2
        all_goals
          first
          | (have := Nat.mod_lt (p1.1.val + 6 - r % 6) (by omega : 0 < 6); omega)
          | (have := Nat.mod_lt (p2.1.val + 6 - r % 6) (by omega : 0 < 6); omega)
          | (have := Nat.mod_lt (p1.2.val + 6 - r % 6) (by omega : 0 < 6); omega)
          | (have := Nat.mod_lt (p2.2.val + 6 - r % 6) (by omega : 0 < 6); omega)
          | exact Prod.ext (Fin.ext (by first | exact hinv _ _ h1a h2a h1 | omega))
              (Fin.ext (by first | exact hinv _ _ h1b h2b h2 | omega))
      · intro q hq
        rw [mem_filter] at hq
        let p : Fin 12 × Fin 12 :=
          (⟨if q.1.val < 6 then (q.1.val + r) % 6 else q.1.val, by split_ifs <;> omega⟩,
           ⟨if q.2.val < 6 then (q.2.val + r) % 6 else q.2.val, by split_ifs <;> omega⟩)
        refine ⟨p, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, ?_, ?_⟩
          · rcases hq.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; have h2n : ¬ (q.2.val < 6) := by omega
              dsimp only [p]; simp only [h1, h2n, ↓reduceIte]; exact ⟨Nat.mod_lt _ (by omega), h2⟩
            · right; have h1n : ¬ (q.1.val < 6) := by omega
              dsimp only [p]; simp only [h1n, h2, ↓reduceIte]; exact ⟨h1, Nat.mod_lt _ (by omega)⟩
          · have hadj := hq.2.2
            have h6 : 0 < 6 := by omega
            rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl h6, shiftEquiv_inr h6] at hadj
            rcases hq.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h2n : ¬ (q.2.val < 6) := by omega
              simp only [h1, h2n, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hadj
              have h2eq : 6 + (q.2.val - 6 + 0) % 6 = q.2.val := by
                have : q.2.val - 6 < 6 := by have := q.2.isLt; omega
                rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
              dsimp only [p]; simp only [h1, h2n, ↓reduceIte]
              simpa only [h2eq] using hadj
            · have h1n : ¬ (q.1.val < 6) := by omega
              simp only [h1n, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hadj
              have h1eq : 6 + (q.1.val - 6 + 0) % 6 = q.1.val := by
                have : q.1.val - 6 < 6 := by have := q.1.isLt; omega
                rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
              dsimp only [p]; simp only [h1n, h2, ↓reduceIte]
              simpa only [h1eq] using hadj
        · apply Prod.ext <;> apply Fin.ext <;> dsimp only [p]
          · by_cases h1 : q.1.val < 6
            · have h1m := Nat.mod_lt (q.1.val + r) (by omega : 0 < 6)
              simp only [h1, h1m, ↓reduceIte]
              exact mod_add_sub_cancel (by omega : 0 < 6) h1
            · simp [h1]
          · by_cases h2 : q.2.val < 6
            · have h2m := Nat.mod_lt (q.2.val + r) (by omega : 0 < 6)
              simp only [h2, h2m, ↓reduceIte]
              exact mod_add_sub_cancel (by omega : 0 < 6) h2
            · simp [h2]
    -- Helper: swapLR preserves e12 card
    have hswapLR_e12 :
        let H' := permGraph H (swapLREquiv 6 (by omega))
        (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            H.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            H'.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
      let rev6 : Fin 12 → Fin 12 := fun x =>
        if x.val < 6 then ⟨(6 - x.val) % 6, by have := Nat.mod_lt (6 - x.val) (by omega : 0 < 6); omega⟩
        else ⟨6 + (6 - (x.val - 6)) % 6, by have := Nat.mod_lt (6 - (x.val - 6)) (by omega : 0 < 6); omega⟩
      have hrev6_inv : ∀ x, rev6 (rev6 x) = x := by
        intro x; apply Fin.ext; dsimp only [rev6]
        by_cases hx : x.val < 6
        · have hm := Nat.mod_lt (6 - x.val) (by omega : 0 < 6)
          simp only [hx, hm, ↓reduceIte]; omega
        · have hm := Nat.mod_lt (6 - (x.val - 6)) (by omega : 0 < 6)
          have hge : ¬ (6 + (6 - (x.val - 6)) % 6 < 6) := by omega
          simp only [hx, hge, ↓reduceIte]; have := x.isLt; omega
      refine Finset.card_bij (fun p _ => (rev6 p.2, rev6 p.1)) ?_ ?_ ?_
      · intro p hp
        rw [mem_filter] at hp ⊢
        refine ⟨mem_univ _, ?_, ?_⟩
        · rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; dsimp only [rev6]
            have h2n : ¬ (p.2.val < 6) := by omega
            simp only [h1, h2n, ↓reduceIte]; exact ⟨by omega, Nat.mod_lt _ (by omega)⟩
          · left; dsimp only [rev6]
            have h1n : ¬ (p.1.val < 6) := by omega
            simp only [h1n, h2, ↓reduceIte]; exact ⟨Nat.mod_lt _ (by omega), by omega⟩
        · dsimp only [permGraph, SimpleGraph.comap_adj, swapLREquiv, Equiv.coe_fn_mk]
          have h1 : rev6 (rev6 p.2) = p.2 := hrev6_inv p.2
          have h2 : rev6 (rev6 p.1) = p.1 := hrev6_inv p.1
          change H.Adj (Sum.inr (rev6 (rev6 p.2))) (Sum.inl (rev6 (rev6 p.1)))
          rw [h1, h2]; exact hp.2.2.symm
      · intro p1 _ p2 _ heq
        have h1 : p1.2 = p2.2 := by
          have := congrArg (fun q => rev6 q.1) heq; dsimp only at this; rwa [hrev6_inv, hrev6_inv] at this
        have h2 : p1.1 = p2.1 := by
          have := congrArg (fun q => rev6 q.2) heq; dsimp only at this; rwa [hrev6_inv, hrev6_inv] at this
        exact Prod.ext h2 h1
      · intro q hq
        rw [mem_filter] at hq
        refine ⟨(rev6 q.2, rev6 q.1), ?_, by simp [hrev6_inv]⟩
        rw [mem_filter]; refine ⟨mem_univ _, ?_, ?_⟩
        · rcases hq.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; dsimp only [rev6]
            have h2n : ¬ (q.2.val < 6) := by omega
            simp only [h1, h2n, ↓reduceIte]; exact ⟨by omega, Nat.mod_lt _ (by omega)⟩
          · left; dsimp only [rev6]
            have h1n : ¬ (q.1.val < 6) := by omega
            simp only [h1n, h2, ↓reduceIte]; exact ⟨Nat.mod_lt _ (by omega), by omega⟩
        · have hadj := hq.2.2
          dsimp only [permGraph, SimpleGraph.comap_adj, swapLREquiv, Equiv.coe_fn_mk] at hadj
          exact hadj.symm
    -- Dispatch all 6 orbit masks [69, 276, 1104, 390, 1560, 2145]!
    simp only [m5OrbMasks, List.mem_cons, List.not_mem_nil, or_false] at hmem_orb
    have hL_case : ∀ (r : ℕ) (_hr : r < 3),
        H.Adj (Sum.inl ⟨r, by omega⟩) (Sum.inr ⟨r + 2, by omega⟩) →
        H.Adj (Sum.inl ⟨r, by omega⟩) (Sum.inr ⟨r + 3, by omega⟩) →
        H.Adj (Sum.inl ⟨r + 3, by omega⟩) (Sum.inr ⟨r, by omega⟩) →
        H.Adj (Sum.inl ⟨r + 3, by omega⟩) (Sum.inr ⟨(r + 5) % 6, by have := Nat.mod_lt (r + 5) (by omega : 0 < 6); omega⟩) →
        (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 6 := by
      intro r hr ha1 ha2 ha3 ha4
      rw [hshift_e12 r]
      obtain ⟨s1a, s1b, s2a, s2b⟩ := shiftEquiv_preserves_cycles (L := 6) (by omega) H h1a h1b h2a h2b r 0 false
      refine m5_e12_le_six_of_c1_4 _ s1a s1b s2a s2b (permGraph_noCyc (L := 6) H _ hnoH) ?_ ?_ ?_ ?_
      · rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl (by omega), shiftEquiv_inr (by omega)]
        simp only [show (0 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega, ↓reduceDIte]
        have h1 : (0 + r) % 6 = r := by omega
        have h2 : (2 + r) % 6 = r + 2 := by omega
        simpa only [h1, h2] using ha1
      · rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl (by omega), shiftEquiv_inr (by omega)]
        simp only [show (0 : ℕ) < 6 by omega, show (3 : ℕ) < 6 by omega, ↓reduceDIte]
        have h1 : (0 + r) % 6 = r := by omega
        have h2 : (3 + r) % 6 = r + 3 := by omega
        simpa only [h1, h2] using ha2
      · rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl (by omega), shiftEquiv_inr (by omega)]
        simp only [show (3 : ℕ) < 6 by omega, show (0 : ℕ) < 6 by omega, ↓reduceDIte]
        have h1 : (3 + r) % 6 = r + 3 := by omega
        have h2 : (0 + r) % 6 = r := by omega
        simpa only [h1, h2] using ha3
      · rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl (by omega), shiftEquiv_inr (by omega)]
        simp only [show (3 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega, ↓reduceDIte]
        have h1 : (3 + r) % 6 = r + 3 := by omega
        have h2 : (5 + r) % 6 = (r + 5) % 6 := by congr 1; omega
        simpa only [h1, h2] using ha4
    have hR_case : ∀ (r : ℕ) (_hr : r < 3),
        H.Adj (Sum.inl ⟨r, by omega⟩) (Sum.inr ⟨r + 3, by omega⟩) →
        H.Adj (Sum.inl ⟨r + 1, by omega⟩) (Sum.inr ⟨r + 3, by omega⟩) →
        H.Adj (Sum.inl ⟨r + 3, by omega⟩) (Sum.inr ⟨r, by omega⟩) →
        H.Adj (Sum.inl ⟨(r + 4) % 6, by have := Nat.mod_lt (r + 4) (by omega : 0 < 6); omega⟩) (Sum.inr ⟨r, by omega⟩) →
        (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 6 := by
      intro r hr ha1 ha2 ha3 ha4
      rw [hswapLR_e12]
      let H1 := permGraph H (swapLREquiv 6 (by omega))
      obtain ⟨t1a, t1b, t2a, t2b⟩ := swapLREquiv_preserves_cycles (L := 6) (by omega) H h1a h1b h2a h2b
      have hsh : (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            H1.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 6 := by
        have hEqCard : (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
            ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
              H1.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
            (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
              ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
                (permGraph H1 (shiftEquiv 6 (3 - r) 0 false)).Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
          let r' := 3 - r
          refine Finset.card_bij (fun p _ =>
            (⟨if p.1.val < 6 then (p.1.val + 6 - r' % 6) % 6 else p.1.val, by split_ifs <;> omega⟩,
             ⟨if p.2.val < 6 then (p.2.val + 6 - r' % 6) % 6 else p.2.val, by split_ifs <;> omega⟩)) ?_ ?_ ?_
          · intro p hp; rw [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_, ?_⟩
            · rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; have h2n : ¬ (p.2.val < 6) := by omega
                simp only [h1, h2n, ↓reduceIte]; exact ⟨Nat.mod_lt _ (by omega), h2⟩
              · right; have h1n : ¬ (p.1.val < 6) := by omega
                simp only [h1n, h2, ↓reduceIte]; exact ⟨h1, Nat.mod_lt _ (by omega)⟩
            · have h6 : 0 < 6 := by omega
              rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl h6, shiftEquiv_inr h6]
              rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h2n : ¬ (p.2.val < 6) := by omega
                have h1m := Nat.mod_lt (p.1.val + 6 - r' % 6) h6
                simp only [h1, h2n, ↓reduceIte, h1m, ↓reduceDIte, Bool.false_eq_true]
                have h1eq : ((p.1.val + 6 - r' % 6) % 6 + (3 - r)) % 6 = p.1.val := mod_sub_add_cancel h6 h1
                have h2eq : 6 + (p.2.val - 6 + 0) % 6 = p.2.val := by
                  have : p.2.val - 6 < 6 := by have := p.2.isLt; omega
                  rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
                simpa only [h1eq, h2eq] using hp.2.2
              · have h1n : ¬ (p.1.val < 6) := by omega
                have h2m := Nat.mod_lt (p.2.val + 6 - r' % 6) h6
                simp only [h1n, h2, ↓reduceIte, h2m, ↓reduceDIte, Bool.false_eq_true]
                have h2eq : ((p.2.val + 6 - r' % 6) % 6 + (3 - r)) % 6 = p.2.val := mod_sub_add_cancel h6 h2
                have h1eq : 6 + (p.1.val - 6 + 0) % 6 = p.1.val := by
                  have : p.1.val - 6 < 6 := by have := p.1.isLt; omega
                  rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
                simpa only [h1eq, h2eq] using hp.2.2
          · intro p1 _ p2 _ heq
            have h1 := congrArg (fun q => q.1.val) heq; have h2 := congrArg (fun q => q.2.val) heq
            dsimp only at h1 h2
            by_cases h1a : p1.1.val < 6 <;> by_cases h2a : p2.1.val < 6 <;>
            by_cases h1b : p1.2.val < 6 <;> by_cases h2b : p2.2.val < 6 <;>
              simp only [h1a, h2a, h1b, h2b, ↓reduceIte] at h1 h2 <;>
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          · intro q hq; rw [mem_filter] at hq
            let p : Fin 12 × Fin 12 :=
              (⟨if q.1.val < 6 then (q.1.val + r') % 6 else q.1.val, by split_ifs <;> omega⟩,
               ⟨if q.2.val < 6 then (q.2.val + r') % 6 else q.2.val, by split_ifs <;> omega⟩)
            refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
            · rcases hq.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; have h2n : ¬ (q.2.val < 6) := by omega
                dsimp only [p]; simp only [h1, h2n, ↓reduceIte]; exact ⟨Nat.mod_lt _ (by omega), h2⟩
              · right; have h1n : ¬ (q.1.val < 6) := by omega
                dsimp only [p]; simp only [h1n, h2, ↓reduceIte]; exact ⟨h1, Nat.mod_lt _ (by omega)⟩
            · have hadj := hq.2.2
              have h6 : 0 < 6 := by omega
              rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl h6, shiftEquiv_inr h6] at hadj
              rcases hq.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h2n : ¬ (q.2.val < 6) := by omega
                simp only [h1, h2n, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hadj
                have h2eq : 6 + (q.2.val - 6 + 0) % 6 = q.2.val := by
                  have : q.2.val - 6 < 6 := by have := q.2.isLt; omega
                  rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
                dsimp only [p]; simp only [h1, h2n, ↓reduceIte]; simpa only [h2eq] using hadj
              · have h1n : ¬ (q.1.val < 6) := by omega
                simp only [h1n, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hadj
                have h1eq : 6 + (q.1.val - 6 + 0) % 6 = q.1.val := by
                  have : q.1.val - 6 < 6 := by have := q.1.isLt; omega
                  rw [Nat.add_zero, Nat.mod_eq_of_lt this]; omega
                dsimp only [p]; simp only [h1n, h2, ↓reduceIte]; simpa only [h1eq] using hadj
            · apply Prod.ext <;> apply Fin.ext <;> dsimp only [p]
              · by_cases h1 : q.1.val < 6
                · have hm := Nat.mod_lt (q.1.val + r') (by omega : 0 < 6)
                  simp only [h1, hm, ↓reduceIte]; exact mod_add_sub_cancel (by omega : 0 < 6) h1
                · simp [h1]
              · by_cases h2 : q.2.val < 6
                · have hm := Nat.mod_lt (q.2.val + r') (by omega : 0 < 6)
                  simp only [h2, hm, ↓reduceIte]; exact mod_add_sub_cancel (by omega : 0 < 6) h2
                · simp [h2]
        rw [hEqCard]
        obtain ⟨u1a, u1b, u2a, u2b⟩ := shiftEquiv_preserves_cycles (L := 6) (by omega) H1 t1a t1b t2a t2b (3 - r) 0 false
        refine m5_e12_le_six_of_c1_4 _ u1a u1b u2a u2b
          (permGraph_noCyc (L := 6) H1 _ (permGraph_noCyc (L := 6) H _ hnoH)) ?_ ?_ ?_ ?_
        all_goals
          dsimp only [H1]
          rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl (by omega), shiftEquiv_inr (by omega),
            permGraph, SimpleGraph.comap_adj, swapLREquiv_inl, swapLREquiv_inr]
          simp only [show (0 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega, show (3 : ℕ) < 6 by omega,
            show (5 : ℕ) < 6 by omega, ↓reduceDIte]
          first
          | (have h1 : (6 - (0 + (3 - r)) % 6) % 6 = r + 3 := by omega
             have h2 : (6 - (2 + (3 - r)) % 6) % 6 = r + 1 := by omega
             have hlt1 : (0 + (3 - r)) % 6 < 6 := by omega
             have hlt2 : (2 + (3 - r)) % 6 < 6 := by omega
             simp only [hlt1, hlt2, ↓reduceIte, h1, h2]; exact ha2.symm)
          | (have h1 : (6 - (0 + (3 - r)) % 6) % 6 = r + 3 := by omega
             have h2 : (6 - (3 + (3 - r)) % 6) % 6 = r := by omega
             have hlt1 : (0 + (3 - r)) % 6 < 6 := by omega
             have hlt2 : (3 + (3 - r)) % 6 < 6 := by omega
             simp only [hlt1, hlt2, ↓reduceIte, h1, h2]; exact ha1.symm)
          | (have h1 : (6 - (3 + (3 - r)) % 6) % 6 = r := by omega
             have h2 : (6 - (0 + (3 - r)) % 6) % 6 = r + 3 := by omega
             have hlt1 : (3 + (3 - r)) % 6 < 6 := by omega
             have hlt2 : (0 + (3 - r)) % 6 < 6 := by omega
             simp only [hlt1, hlt2, ↓reduceIte, h1, h2]; exact ha3.symm)
          | (have h1 : (6 - (3 + (3 - r)) % 6) % 6 = r := by omega
             have h2 : (6 - (5 + (3 - r)) % 6) % 6 = (r + 4) % 6 := by omega
             have hlt1 : (3 + (3 - r)) % 6 < 6 := by omega
             have hlt2 : (5 + (3 - r)) % 6 < 6 := by omega
             simp only [hlt1, hlt2, ↓reduceIte, h1, h2]; exact ha4.symm)
      exact hsh
    rcases hmem_orb with hmk | hmk | hmk | hmk | hmk | hmk
    · exact hL_case 0 (by omega)
        (hbit_adj 0 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 1 (by omega) (by rw [hmk]; decide)).2.2
        (hbit_adj 7 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 6 (by omega) (by rw [hmk]; decide)).2.2
    · exact hL_case 1 (by omega)
        (hbit_adj 2 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 3 (by omega) (by rw [hmk]; decide)).2.2
        (hbit_adj 9 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 8 (by omega) (by rw [hmk]; decide)).2.2
    · exact hL_case 2 (by omega)
        (hbit_adj 4 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 5 (by omega) (by rw [hmk]; decide)).2.2
        (hbit_adj 11 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 10 (by omega) (by rw [hmk]; decide)).2.2
    · exact hR_case 0 (by omega)
        (hbit_adj 1 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 2 (by omega) (by rw [hmk]; decide)).2.2
        (hbit_adj 7 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 8 (by omega) (by rw [hmk]; decide)).2.2
    · exact hR_case 1 (by omega)
        (hbit_adj 3 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 4 (by omega) (by rw [hmk]; decide)).2.2
        (hbit_adj 9 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 10 (by omega) (by rw [hmk]; decide)).2.2
    · exact hR_case 2 (by omega)
        (hbit_adj 5 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 6 (by omega) (by rw [hmk]; decide)).2.2
        (hbit_adj 11 (by omega) (by rw [hmk]; decide)).2.2 (hbit_adj 0 (by omega) (by rw [hmk]; decide)).2.2
  -- Finish m = 5!
  obtain ⟨hE1_le, hE1_16_imp⟩ := h16_gives_6 G hc1a hc1b hc2a hc2b hno10
  let G' := permGraph G (swapCyclesEquiv 6)
  have hE1'_eq : (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
      p.1.val < 6 ∧ p.2.val < 6 ∧ G'.Adj (Sum.inl p.1) (Sum.inr p.2)).card = E2.card := by
    refine Finset.card_bij (fun p hp =>
      (⟨6 + p.1.val, by have := (mem_filter.mp hp).2.1; omega⟩,
       ⟨6 + p.2.val, by have := (mem_filter.mp hp).2.2.1; omega⟩)) ?_ ?_ ?_
    · intro p hp; rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, show 6 ≤ 6 + p.1.val by omega, show 6 ≤ 6 + p.2.val by omega, ?_⟩
      have hadj := hp.2.2.2
      dsimp only [G'] at hadj
      rw [permGraph, SimpleGraph.comap_adj, swapCyclesEquiv_inl, swapCyclesEquiv_inr] at hadj
      simp only [hp.2.1, hp.2.2.1, ↓reduceDIte] at hadj
      exact hadj
    · intro p1 _ p2 _ heq
      exact Prod.ext (Fin.ext (by have := congrArg (fun q => q.1.val) heq; dsimp at this; omega))
        (Fin.ext (by have := congrArg (fun q => q.2.val) heq; dsimp at this; omega))
    · intro q hq; rw [mem_filter] at hq
      refine ⟨(⟨q.1.val - 6, by have := q.1.isLt; omega⟩, ⟨q.2.val - 6, by have := q.2.isLt; omega⟩), ?_, ?_⟩
      · rw [mem_filter]; refine ⟨mem_univ _, show q.1.val - 6 < 6 by have := q.1.isLt; omega,
          show q.2.val - 6 < 6 by have := q.2.isLt; omega, ?_⟩
        dsimp only [G']
        rw [permGraph, SimpleGraph.comap_adj, swapCyclesEquiv_inl, swapCyclesEquiv_inr]
        have h1 : q.1.val - 6 < 6 := by have := q.1.isLt; omega
        have h2 : q.2.val - 6 < 6 := by have := q.2.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        have h1e : 6 + (q.1.val - 6) = q.1.val := by omega
        have h2e : 6 + (q.2.val - 6) = q.2.val := by omega
        simpa only [h1e, h2e] using hq.2.2.2
      · apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  have hG'_res := h16_gives_6 G'
    (fun i => by
      dsimp only [G']; rw [permGraph, SimpleGraph.comap_adj, swapCyclesEquiv_inl, swapCyclesEquiv_inr]
      simp only [i.isLt, ↓reduceDIte]; exact hc2a i)
    (fun i => by
      dsimp only [G']; rw [permGraph, SimpleGraph.comap_adj, swapCyclesEquiv_inr, swapCyclesEquiv_inl]
      have h1 := Nat.mod_lt (i.val + 1) (by omega : 0 < 6)
      simp only [i.isLt, h1, ↓reduceDIte]; exact hc2b i)
    (fun i => by
      dsimp only [G']; rw [permGraph, SimpleGraph.comap_adj, swapCyclesEquiv_inl, swapCyclesEquiv_inr]
      have hge : ¬ (6 + i.val < 6) := by omega
      have hsub : 6 + i.val - 6 = i.val := by omega
      simp only [hge, ↓reduceDIte, hsub]; exact hc1a i)
    (fun i => by
      dsimp only [G']; rw [permGraph, SimpleGraph.comap_adj, swapCyclesEquiv_inr, swapCyclesEquiv_inl]
      have h1 := Nat.mod_lt (i.val + 1) (by omega : 0 < 6)
      have hge1 : ¬ (6 + i.val < 6) := by omega
      have hge2 : ¬ (6 + (i.val + 1) % 6 < 6) := by omega
      have hsub1 : 6 + i.val - 6 = i.val := by omega
      have hsub2 : 6 + (i.val + 1) % 6 - 6 = (i.val + 1) % 6 := by omega
      simp only [hge1, hge2, ↓reduceDIte, hsub1, hsub2]; exact hc1b i)
    (permGraph_noCyc (L := 6) G _ hno10)
  have hE1_le' : E1.card ≤ 16 := hE1_le
  have hE2_le : E2.card ≤ 16 := by rw [← hE1'_eq]; exact hG'_res.1
  by_cases hE1_16 : E1.card = 16
  · have h6 : E12.card ≤ 6 := hE1_16_imp hE1_16
    omega
  · by_cases hE2_16 : E2.card = 16
    · have hE12_eq : E12.card = (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
          ((p.1.val < 6 ∧ 6 ≤ p.2.val) ∨ (6 ≤ p.1.val ∧ p.2.val < 6)) ∧
            G'.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
        let sw : Fin 12 → Fin 12 := fun x => if h : x.val < 6 then ⟨6 + x.val, by omega⟩ else ⟨x.val - 6, by omega⟩
        have hsw : ∀ x, sw (sw x) = x := fun x => by
          apply Fin.ext; dsimp only [sw]
          by_cases hx : x.val < 6
          · have hge : ¬ (6 + x.val < 6) := by omega
            simp only [hx, ↓reduceDIte, hge]; omega
          · have hlt : x.val - 6 < 6 := by have := x.isLt; omega
            simp only [hx, ↓reduceDIte, hlt]; omega
        refine Finset.card_bij (fun p _ => (sw p.1, sw p.2)) ?_ ?_ ?_
        · intro p hp; rw [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_, ?_⟩
          · rcases hp.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right; dsimp only [sw]; have h2n : ¬ (p.2.val < 6) := by omega
              simp only [h1, h2n, ↓reduceDIte]; exact ⟨by omega, by have := p.2.isLt; omega⟩
            · left; dsimp only [sw]; have h1n : ¬ (p.1.val < 6) := by omega
              simp only [h1n, h2, ↓reduceDIte]; exact ⟨by have := p.1.isLt; omega, by omega⟩
          · dsimp only [G']
            rw [permGraph, SimpleGraph.comap_adj, swapCyclesEquiv_inl, swapCyclesEquiv_inr]
            change G.Adj (Sum.inl (sw (sw p.1))) (Sum.inr (sw (sw p.2)))
            rw [hsw, hsw]; exact hp.2.2
        · intro p1 _ p2 _ heq
          have h1 := congrArg (fun q => sw q.1) heq; have h2 := congrArg (fun q => sw q.2) heq
          dsimp only at h1 h2; rw [hsw, hsw] at h1 h2; exact Prod.ext h1 h2
        · intro q hq; rw [mem_filter] at hq
          refine ⟨(sw q.1, sw q.2), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp [hsw]⟩
          · rcases hq.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right; dsimp only [sw]; have h2n : ¬ (q.2.val < 6) := by omega
              simp only [h1, h2n, ↓reduceDIte]; exact ⟨by omega, by have := q.2.isLt; omega⟩
            · left; dsimp only [sw]; have h1n : ¬ (q.1.val < 6) := by omega
              simp only [h1n, h2, ↓reduceDIte]; exact ⟨by have := q.1.isLt; omega, by omega⟩
          · exact hq.2.2
      have h6 : E12.card ≤ 6 := by
        rw [hE12_eq]
        exact hG'_res.2 (by rw [hE1'_eq]; exact hE2_16)
      omega
    · omega

/- ### Part 5 Proofs: Universal `E1CertTree` Soundness & `m = 6, 7, 8` (`e_{12} <= 14, 16, 22`) -/

private def e1EdgePair (L : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (2 * p.1, 2 * L + 2 * p.2 + 1)

private def isAdjBit (adj : List ℕ) (i j : ℕ) : Bool :=
  ((adj.getD i 0 >>> j) &&& 1) == 1

private def checkCT (m L tgt g : ℕ) (pts : List (ℕ × ℕ)) (adj : List ℕ)
    (picked cand : List ℕ) : CT → Bool
  | CT.sz => decide (2 + picked.length + cand.length ≤ tgt)
  | CT.cl cs =>
      decide (2 + picked.length + cs.length ≤ tgt) &&
      cand.all (fun v => cs.any fun cl => cl.contains v) &&
      cs.all (fun cl => cl.all fun a => cl.all fun b => if a < b then isAdjBit adj a b else true)
  | CT.kl ks sub =>
      let baseEx := [e1EdgePair L (0, 0), e1EdgePair L (0, g)] ++
        picked.map (fun i => e1EdgePair L (pts.getD i (0, 0)))
      ks.all (fun kw => validWit m L (e1EdgePair L (pts.getD kw.1 (0, 0)) :: baseEx) kw.2) &&
      let killIds := ks.map Prod.fst
      checkCT m L tgt g pts adj picked (cand.filter fun u => !(killIds.contains u)) sub
  | CT.br v t1 t2 =>
      checkCT m L tgt g pts adj (v :: picked)
        (cand.filter fun u => u != v && !(isAdjBit adj v u)) t1 &&
      checkCT m L tgt g pts adj picked
        (cand.filter fun u => u != v) t2

private lemma checkCT_sound {m L tgt g : ℕ} (hm : 2 ≤ m) (hL : 2 ≤ L)
    (pts : List (ℕ × ℕ)) (adj : List ℕ)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G))
    (h00 : G.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + 0, by omega⟩))
    (h0g : ∃ (hg : g < L), G.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + g, by omega⟩))
    (hpts_lt : ∀ i : ℕ, i < pts.length → (pts.getD i (0, 0)).1 < L ∧ (pts.getD i (0, 0)).2 < L)
    (hadj_no : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length), isAdjBit adj i j = true →
      ¬ (G.Adj (Sum.inl ⟨(pts.getD i (0, 0)).1, by have := (hpts_lt i hi).1; omega⟩)
               (Sum.inr ⟨L + (pts.getD i (0, 0)).2, by have := (hpts_lt i hi).2; omega⟩) ∧
         G.Adj (Sum.inl ⟨(pts.getD j (0, 0)).1, by have := (hpts_lt j hj).1; omega⟩)
               (Sum.inr ⟨L + (pts.getD j (0, 0)).2, by have := (hpts_lt j hj).2; omega⟩)))
    (t : CT) :
    ∀ (picked cand : List ℕ) (S : Finset ℕ),
      (∀ i ∈ picked, ∃ (hi : i < pts.length),
        G.Adj (Sum.inl ⟨(pts.getD i (0, 0)).1, by have := (hpts_lt i hi).1; omega⟩)
              (Sum.inr ⟨L + (pts.getD i (0, 0)).2, by have := (hpts_lt i hi).2; omega⟩)) →
      (∀ i ∈ S, i ∈ cand ∧ ∃ (hi : i < pts.length),
        G.Adj (Sum.inl ⟨(pts.getD i (0, 0)).1, by have := (hpts_lt i hi).1; omega⟩)
              (Sum.inr ⟨L + (pts.getD i (0, 0)).2, by have := (hpts_lt i hi).2; omega⟩)) →
      checkCT m L tgt g pts adj picked cand t = true →
      2 + picked.length + S.card ≤ tgt := by
  obtain ⟨hg_lt, h0g_adj⟩ := h0g
  induction t with
  | sz =>
    intro picked cand S _ hS hchk
    simp only [checkCT, decide_eq_true_eq] at hchk
    have hsub : S ⊆ cand.toFinset := fun i hi => List.mem_toFinset.mpr (hS i hi).1
    have hle : S.card ≤ cand.length := (Finset.card_le_card hsub).trans (List.toFinset_card_le cand)
    omega
  | cl cs =>
    intro picked cand S _ hS hchk
    simp only [checkCT, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hsz, hcov⟩, hcl_ok⟩
    have hS_le_cs : S.card ≤ cs.length := by
      have hex : ∀ i ∈ S, ∃ c : Fin cs.length, (cs[c.val]).contains i = true := by
        intro i hi
        have h1 := (List.all_eq_true.mp hcov) i (hS i hi).1
        rw [List.any_eq_true] at h1
        obtain ⟨cl, hclmem, hcont⟩ := h1
        obtain ⟨c, hc⟩ := List.mem_iff_get.mp hclmem
        simp only [List.get_eq_getElem] at hc
        exact ⟨c, by simpa [hc] using hcont⟩
      choose f hf using hex
      by_cases hcs0 : cs.length = 0
      · have hS0 : S = ∅ := by
          by_contra hne
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have := (f i hi).isLt; omega
        rw [hS0]; simp
      · have hinj : Set.InjOn (fun i => if h : i ∈ S then f i h else ⟨0, by omega⟩) (S : Set ℕ) := by
          intro a ha b hb heq
          rw [Finset.mem_coe] at ha hb
          simp only [ha, hb, ↓reduceDIte] at heq
          by_contra hne
          have hca := hf a ha
          have hcb := hf b hb
          rw [← heq] at hcb
          have hcl_mem : cs[(f a ha).val] ∈ cs := List.getElem_mem _
          have hcl_pair := (List.all_eq_true.mp hcl_ok) _ hcl_mem
          have hal : a ∈ cs[(f a ha).val] := List.contains_iff_mem.mp hca
          have hbl : b ∈ cs[(f a ha).val] := List.contains_iff_mem.mp hcb
          obtain ⟨ha_lt, ha_adj⟩ := (hS a ha).2
          obtain ⟨hb_lt, hb_adj⟩ := (hS b hb).2
          rcases Nat.lt_or_gt_of_ne hne with hab | hba
          · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_pair) a hal)) b hbl
            simp only [hab, ↓reduceIte] at hp
            exact hadj_no a b ha_lt hb_lt hp ⟨ha_adj, hb_adj⟩
          · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_pair) b hbl)) a hal
            simp only [hba, ↓reduceIte] at hp
            exact hadj_no b a hb_lt ha_lt hp ⟨hb_adj, ha_adj⟩
        have hle := Finset.card_le_card_of_injOn
          (fun i => if h : i ∈ S then f i h else ⟨0, by omega⟩)
          (fun i _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        simpa only [Finset.card_univ, Fintype.card_fin] using hle
    omega
  | kl ks sub ih =>
    intro picked cand S hpicked hS hchk
    simp only [checkCT, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hkw_all, hsub_chk⟩
    refine ih picked (cand.filter fun u => !((ks.map Prod.fst).contains u)) S hpicked ?_ hsub_chk
    intro i hi
    refine ⟨?_, (hS i hi).2⟩
    rw [List.mem_filter]
    refine ⟨(hS i hi).1, ?_⟩
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    intro hcont
    have hmem_fst : i ∈ ks.map Prod.fst := List.contains_iff_mem.mp hcont
    rw [List.mem_map] at hmem_fst
    obtain ⟨kw, hkwmem, rfl⟩ := hmem_fst
    have hwit := (List.all_eq_true.mp hkw_all) kw hkwmem
    apply hno2m
    refine validWit_sound hm hL G hc1a hc1b hc2a hc2b _ ?_ kw.2 hwit
    intro e he
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false, false_or, or_assoc] at he
    rcases he with rfl | rfl | rfl | ⟨j, hjmem, rfl⟩
    · obtain ⟨hkw_lt, hkw_adj⟩ := (hS kw.1 hi).2
      have hlt := hpts_lt kw.1 hkw_lt
      dsimp only [e1EdgePair]
      refine ⟨by omega, by omega, ?_⟩
      rw [vertOf_c1_left L _ hlt.1, vertOf_c2_right L _ hlt.2]
      exact hkw_adj
    · dsimp only [e1EdgePair]
      refine ⟨by omega, by omega, ?_⟩
      rw [vertOf_c1_left L 0 (by omega), vertOf_c2_right L 0 (by omega)]
      exact h00
    · dsimp only [e1EdgePair]
      refine ⟨by omega, by omega, ?_⟩
      rw [vertOf_c1_left L 0 (by omega), vertOf_c2_right L g hg_lt]
      exact h0g_adj
    · obtain ⟨hjp_lt, hjp_adj⟩ := hpicked j hjmem
      have hlt := hpts_lt j hjp_lt
      dsimp only [e1EdgePair]
      refine ⟨by omega, by omega, ?_⟩
      rw [vertOf_c1_left L _ hlt.1, vertOf_c2_right L _ hlt.2]
      exact hjp_adj
  | br v t1 t2 ih1 ih2 =>
    intro picked cand S hpicked hS hchk
    simp only [checkCT, Bool.and_eq_true] at hchk
    by_cases hv : v ∈ S
    · have h1 := ih1 (v :: picked) (cand.filter fun u => u != v && !(isAdjBit adj v u)) (S.erase v)
        (fun i hi => by
          rcases List.mem_cons.mp hi with hiv | hip
          · rw [hiv]; exact (hS v hv).2
          · exact hpicked i hip)
        (fun i hi => by
          rw [mem_erase] at hi
          refine ⟨List.mem_filter.mpr ⟨(hS i hi.2).1, ?_⟩, (hS i hi.2).2⟩
          rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff]
          obtain ⟨hv_lt, hv_adj⟩ := (hS v hv).2
          obtain ⟨hi_lt, hi_adj⟩ := (hS i hi.2).2
          refine ⟨hi.1, fun hadj => hadj_no v i hv_lt hi_lt hadj ⟨hv_adj, hi_adj⟩⟩)
        hchk.1
      rw [List.length_cons, Finset.card_erase_of_mem hv] at h1
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · refine ih2 picked (cand.filter fun u => u != v) S hpicked ?_ hchk.2
      intro i hi
      refine ⟨List.mem_filter.mpr ⟨(hS i hi).1, bne_iff_ne.mpr (fun h => hv (h ▸ hi))⟩, (hS i hi).2⟩

private lemma forb2_kills_of_wits {m L : ℕ} (hm : 2 ≤ m) (hL : 2 ≤ L)
    (fw : List (ℕ × ℕ × List ℕ))
    (hfw_ok : fw.all (fun t => validWit m L [e1EdgePair L (0, 0), e1EdgePair L (t.1, t.2.1)] t.2.2) = true)
    (hfw_cov : (List.range L).all (fun dx => (List.range L).all fun dy =>
      if isForbDelsarte m 1 1 dx dy then fw.any fun t => t.1 == dx && t.2.1 == dy else true) = true)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G))
    (x1 y1 x2 y2 : Fin L)
    (hf : isForbDelsarte m 1 1 ((x2.val + L - x1.val) % L) ((y2.val + L - y1.val) % L) = true)
    (h1 : G.Adj (Sum.inl ⟨x1.val, by omega⟩) (Sum.inr ⟨L + y1.val, by omega⟩))
    (h2 : G.Adj (Sum.inl ⟨x2.val, by omega⟩) (Sum.inr ⟨L + y2.val, by omega⟩)) : False := by
  let dx := (x2.val + L - x1.val) % L
  let dy := (y2.val + L - y1.val) % L
  have hdx : dx < L := Nat.mod_lt _ (by omega)
  have hdy : dy < L := Nat.mod_lt _ (by omega)
  have hcov := (List.all_eq_true.mp ((List.all_eq_true.mp hfw_cov) dx (List.mem_range.mpr hdx)))
    dy (List.mem_range.mpr hdy)
  dsimp only [dx, dy] at hcov
  simp only [hf, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨t, htmem, htx, hty⟩ := hcov
  have hwit := (List.all_eq_true.mp hfw_ok) t htmem
  let G' := permGraph G (shiftEquiv L x1.val y1.val false)
  obtain ⟨s1a, s1b, s2a, s2b⟩ := shiftEquiv_preserves_cycles hL G hc1a hc1b hc2a hc2b x1.val y1.val false
  apply permGraph_noCyc G (shiftEquiv L x1.val y1.val false) hno2m
  refine validWit_sound hm hL G' s1a s1b s2a s2b _ ?_ t.2.2 hwit
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  have hL0 : 0 < L := by omega
  rcases he with rfl | rfl
  · dsimp only [e1EdgePair]
    refine ⟨by omega, by omega, ?_⟩
    rw [vertOf_c1_left L 0 hL0, vertOf_c2_right L 0 hL0]
    dsimp only [G']
    rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
    simp only [hL0, ↓reduceDIte, show ¬ (L + 0 < L) by omega, show L + 0 - L = 0 by omega,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt x1.isLt, Nat.mod_eq_of_lt y1.isLt]
    exact h1
  · dsimp only [e1EdgePair]
    refine ⟨by omega, by omega, ?_⟩
    have hv1 : vertOf L (2 * t.1) (by omega) = Sum.inl ⟨dx, by omega⟩ := by
      simpa only [htx] using vertOf_c1_left L t.1 (by omega)
    have hv2 : vertOf L (2 * L + 2 * t.2.1 + 1) (by omega) = Sum.inr ⟨L + dy, by omega⟩ := by
      simpa only [hty] using vertOf_c2_right L t.2.1 (by omega)
    rw [hv1, hv2]
    dsimp only [G']
    rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
    simp only [hdx, ↓reduceDIte, show ¬ (L + dy < L) by omega, show L + dy - L = dy by omega,
      Bool.false_eq_true, ↓reduceIte]
    have hx_eq : (dx + x1.val) % L = x2.val := by
      dsimp only [dx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : x2.val + L - x1.val + x1.val = x2.val + L := by have := x1.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x2.isLt]
    have hy_eq : (dy + y1.val) % L = y2.val := by
      dsimp only [dy]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : y2.val + L - y1.val + y1.val = y2.val + L := by have := y1.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y2.isLt]
    simpa only [hx_eq, hy_eq] using h2

private lemma e1_cherry_case_sound {m L tgt g : ℕ} (hm : 2 ≤ m) (hL : 2 ≤ L) (hg : g < L)
    (fw : List (ℕ × ℕ × List ℕ))
    (hfw_ok : fw.all (fun t => validWit m L [e1EdgePair L (0, 0), e1EdgePair L (t.1, t.2.1)] t.2.2) = true)
    (hfw_cov : (List.range L).all (fun dx => (List.range L).all fun dy =>
      if isForbDelsarte m 1 1 dx dy then fw.any fun t => t.1 == dx && t.2.1 == dy else true) = true)
    (pts : List (ℕ × ℕ)) (cwits : List (ℕ × ℕ × List ℕ)) (adj : List ℕ) (t : CT)
    (hpts_ok : pts.all (fun p => p.1 < L && p.2 < L) = true)
    (hpts_cov : (List.range L).all (fun x => (List.range L).all fun y =>
      if (x == 0 && (y == 0 || y == g)) || isForbDelsarte m 1 1 x y || isForbDelsarte m 1 1 x ((y + L - g) % L) then true
      else pts.contains (x, y)) = true)
    (hcw_ok : cwits.all (fun c =>
      validWit m L [e1EdgePair L (0, 0), e1EdgePair L (0, g),
        e1EdgePair L (pts.getD c.1 (0, 0)), e1EdgePair L (pts.getD c.2.1 (0, 0))] c.2.2) = true)
    (hadj_ok : (List.range pts.length).all (fun i => (List.range pts.length).all fun j =>
      if isAdjBit adj i j then
        let p1 := pts.getD i (0, 0)
        let p2 := pts.getD j (0, 0)
        isForbDelsarte m 1 1 ((p2.1 + L - p1.1) % L) ((p2.2 + L - p1.2) % L) ||
        cwits.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true)
    (hct_ok : checkCT m L tgt g pts adj [] (List.range pts.length) t = true)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G))
    (h00 : G.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + 0, by omega⟩))
    (h0g : G.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + g, by omega⟩)) :
    (Finset.univ.filter fun p : Fin L × Fin L =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)).card ≤ tgt := by
  have hpts_lt : ∀ i : ℕ, i < pts.length → (pts.getD i (0, 0)).1 < L ∧ (pts.getD i (0, 0)).2 < L := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    have h1 := (List.all_eq_true.mp hpts_ok) _ (List.getElem_mem hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  have hadj_no : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length), isAdjBit adj i j = true →
      ¬ (G.Adj (Sum.inl ⟨(pts.getD i (0, 0)).1, by have := (hpts_lt i hi).1; omega⟩)
               (Sum.inr ⟨L + (pts.getD i (0, 0)).2, by have := (hpts_lt i hi).2; omega⟩) ∧
         G.Adj (Sum.inl ⟨(pts.getD j (0, 0)).1, by have := (hpts_lt j hj).1; omega⟩)
               (Sum.inr ⟨L + (pts.getD j (0, 0)).2, by have := (hpts_lt j hj).2; omega⟩)) := by
    intro i j hi hj hij ⟨hai, haj⟩
    have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hadj_ok) i (List.mem_range.mpr hi)))
      j (List.mem_range.mpr hj)
    simp only [hij, ↓reduceIte, Bool.or_eq_true] at h1
    rcases h1 with hf2 | hcw
    · exact forb2_kills_of_wits hm hL fw hfw_ok hfw_cov G hc1a hc1b hc2a hc2b hno2m
        ⟨(pts.getD i (0, 0)).1, (hpts_lt i hi).1⟩ ⟨(pts.getD i (0, 0)).2, (hpts_lt i hi).2⟩
        ⟨(pts.getD j (0, 0)).1, (hpts_lt j hj).1⟩ ⟨(pts.getD j (0, 0)).2, (hpts_lt j hj).2⟩
        hf2 hai haj
    · rw [List.any_eq_true] at hcw
      obtain ⟨c, hcmem, hceq⟩ := hcw
      have hw := (List.all_eq_true.mp hcw_ok) c hcmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hceq
      apply hno2m
      refine validWit_sound hm hL G hc1a hc1b hc2a hc2b _ ?_ c.2.2 hw
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · dsimp only [e1EdgePair]
        exact ⟨by omega, by omega, by rw [vertOf_c1_left L 0 (by omega), vertOf_c2_right L 0 (by omega)]; exact h00⟩
      · dsimp only [e1EdgePair]
        exact ⟨by omega, by omega, by rw [vertOf_c1_left L 0 (by omega), vertOf_c2_right L g hg]; exact h0g⟩
      · dsimp only [e1EdgePair]
        rcases hceq with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · rw [hc1]
          exact ⟨by have := (hpts_lt i hi).1; omega, by have := (hpts_lt i hi).2; omega,
            by rw [vertOf_c1_left L _ (hpts_lt i hi).1, vertOf_c2_right L _ (hpts_lt i hi).2]; exact hai⟩
        · rw [hc1]
          exact ⟨by have := (hpts_lt j hj).1; omega, by have := (hpts_lt j hj).2; omega,
            by rw [vertOf_c1_left L _ (hpts_lt j hj).1, vertOf_c2_right L _ (hpts_lt j hj).2]; exact haj⟩
      · dsimp only [e1EdgePair]
        rcases hceq with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · rw [hc2]
          exact ⟨by have := (hpts_lt j hj).1; omega, by have := (hpts_lt j hj).2; omega,
            by rw [vertOf_c1_left L _ (hpts_lt j hj).1, vertOf_c2_right L _ (hpts_lt j hj).2]; exact haj⟩
        · rw [hc2]
          exact ⟨by have := (hpts_lt i hi).1; omega, by have := (hpts_lt i hi).2; omega,
            by rw [vertOf_c1_left L _ (hpts_lt i hi).1, vertOf_c2_right L _ (hpts_lt i hi).2]; exact hai⟩
  -- Set S = active indices in 0..pts.length - 1
  let S : Finset ℕ := (Finset.range pts.length).filter fun i =>
    ∃ (hi : i < pts.length),
      G.Adj (Sum.inl ⟨(pts.getD i (0, 0)).1, by have := (hpts_lt i hi).1; omega⟩)
            (Sum.inr ⟨L + (pts.getD i (0, 0)).2, by have := (hpts_lt i hi).2; omega⟩)
  have hS_bound := checkCT_sound hm hL pts adj G hc1a hc1b hc2a hc2b hno2m h00 ⟨hg, h0g⟩
    hpts_lt hadj_no t [] (List.range pts.length) S (fun _ h => by cases h)
    (fun i hi => by
      rw [mem_filter, Finset.mem_range] at hi
      exact ⟨List.mem_range.mpr hi.1, hi.2⟩) hct_ok
  rw [List.length_nil, Nat.add_zero] at hS_bound
  -- E1 = {(0,0), (0,g)} U active pts => |E1| <= 2 + |S| <= tgt!
  let E1 := Finset.univ.filter fun p : Fin L × Fin L =>
    G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)
  let base2 : Finset (Fin L × Fin L) := {(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨g, hg⟩)}
  have hrem_le : (E1 \ base2).card ≤ S.card := by
    have hex_idx : ∀ p ∈ E1 \ base2, ∃ i ∈ S, pts.getD i (0, 0) = (p.1.val, p.2.val) := by
      intro p hp
      rw [mem_sdiff, mem_filter] at hp
      have hne00 : ¬ (p.1.val = 0 ∧ p.2.val = 0) := by
        rintro ⟨h1, h2⟩; apply hp.2; exact mem_insert_self _ _ |> fun h => by
          have : p = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
          rwa [this]
      have hne0g : ¬ (p.1.val = 0 ∧ p.2.val = g) := by
        rintro ⟨h1, h2⟩; apply hp.2
        have : p = (⟨0, by omega⟩, ⟨g, hg⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [this]; exact mem_insert_of_mem (mem_singleton_self _)
      have hnf0 : isForbDelsarte m 1 1 p.1.val p.2.val = false := by
        rw [Bool.eq_false_iff]; intro hf
        have h1 : (p.1.val + L - 0) % L = p.1.val := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt p.1.isLt]
        have h2 : (p.2.val + L - 0) % L = p.2.val := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt p.2.isLt]
        exact forb2_kills_of_wits hm hL fw hfw_ok hfw_cov G hc1a hc1b hc2a hc2b hno2m
          ⟨0, by omega⟩ ⟨0, by omega⟩ p.1 p.2 (by rwa [h1, h2]) h00 hp.1.2
      have hnfg : isForbDelsarte m 1 1 p.1.val ((p.2.val + L - g) % L) = false := by
        rw [Bool.eq_false_iff]; intro hf
        have h1 : (p.1.val + L - 0) % L = p.1.val := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt p.1.isLt]
        exact forb2_kills_of_wits hm hL fw hfw_ok hfw_cov G hc1a hc1b hc2a hc2b hno2m
          ⟨0, by omega⟩ ⟨g, hg⟩ p.1 p.2 (by rwa [h1]) h0g hp.1.2
      have hcov := (List.all_eq_true.mp ((List.all_eq_true.mp hpts_cov) p.1.val (List.mem_range.mpr p.1.isLt)))
        p.2.val (List.mem_range.mpr p.2.isLt)
      have hcond : ((p.1.val == 0 && (p.2.val == 0 || p.2.val == g)) ||
          isForbDelsarte m 1 1 p.1.val p.2.val ||
          isForbDelsarte m 1 1 p.1.val ((p.2.val + L - g) % L)) = false := by
        rw [hnf0, hnfg, Bool.or_false, Bool.or_false, Bool.eq_false_iff]
        intro h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        rcases h.2 with h0 | hgv
        · exact hne00 ⟨h.1, h0⟩
        · exact hne0g ⟨h.1, hgv⟩
      rw [hcond] at hcov; simp only [Bool.false_eq_true, ↓reduceIte] at hcov
      obtain ⟨⟨i, hi⟩, heq⟩ := List.mem_iff_get.mp (List.contains_iff_mem.mp hcov)
      have hget : pts.getD i (0, 0) = (p.1.val, p.2.val) := by
        rw [List.getD_eq_getElem _ _ hi]; exact heq
      refine ⟨i, mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, ?_⟩, hget⟩
      have h1 : (pts.getD i (0, 0)).1 = p.1.val := congrArg Prod.fst hget
      have h2 : (pts.getD i (0, 0)).2 = p.2.val := congrArg Prod.snd hget
      simpa only [h1, h2] using hp.1.2
    choose f hfS hfeq using hex_idx
    refine Finset.card_le_card_of_injOn (fun p => if h : p ∈ E1 \ base2 then f p h else 0) ?_ ?_
    · intro p hp; rw [Finset.mem_coe] at hp ⊢; simp only [hp, ↓reduceDIte]; exact hfS p hp
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe] at hp1 hp2; simp only [hp1, hp2, ↓reduceDIte] at heq
      have h1 := hfeq p1 hp1; have h2 := hfeq p2 hp2; rw [heq] at h1
      have hpair := h1.symm.trans h2
      exact Prod.ext (Fin.ext (congrArg Prod.fst hpair)) (Fin.ext (congrArg Prod.snd hpair))
  have hE1_le : E1.card ≤ (E1 \ base2).card + base2.card := by
    have hsub : E1 ⊆ (E1 \ base2) ∪ base2 := fun x hx =>
      if h : x ∈ base2 then mem_union_right _ h else mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hbase_le : base2.card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
  change E1.card ≤ tgt
  omega

private lemma forb2Wits6_ok :
    forb2Wits6.all (fun t => validWit 6 7 [e1EdgePair 7 (0, 0), e1EdgePair 7 (t.1, t.2.1)] t.2.2) = true := by decide

private lemma forb2Wits6_cov :
    (List.range 7).all (fun dx => (List.range 7).all fun dy =>
      if isForbDelsarte 6 1 1 dx dy then forb2Wits6.any fun t => t.1 == dx && t.2.1 == dy else true) = true := by decide

private lemma forb2Wits7_ok :
    forb2Wits7.all (fun t => validWit 7 8 [e1EdgePair 8 (0, 0), e1EdgePair 8 (t.1, t.2.1)] t.2.2) = true := by decide

private lemma forb2Wits7_cov :
    (List.range 8).all (fun dx => (List.range 8).all fun dy =>
      if isForbDelsarte 7 1 1 dx dy then forb2Wits7.any fun t => t.1 == dx && t.2.1 == dy else true) = true := by decide

private lemma forb2Wits8_ok :
    forb2Wits8.all (fun t => validWit 8 9 [e1EdgePair 9 (0, 0), e1EdgePair 9 (t.1, t.2.1)] t.2.2) = true := by decide

private lemma forb2Wits8_cov :
    (List.range 9).all (fun dx => (List.range 9).all fun dy =>
      if isForbDelsarte 8 1 1 dx dy then forb2Wits8.any fun t => t.1 == dx && t.2.1 == dy else true) = true := by decide

private lemma cert_m6g1_pts_ok : pts_m6g1.all (fun p => p.1 < 7 && p.2 < 7) = true := by decide
private lemma cert_m6g1_pts_cov :
    (List.range 7).all (fun x => (List.range 7).all fun y =>
      if (x == 0 && (y == 0 || y == 1)) || isForbDelsarte 6 1 1 x y || isForbDelsarte 6 1 1 x ((y + 7 - 1) % 7) then true
      else pts_m6g1.contains (x, y)) = true := by decide
private lemma cert_m6g1_cw_ok :
    cwits_m6g1.all (fun c =>
      validWit 6 7 [e1EdgePair 7 (0, 0), e1EdgePair 7 (0, 1),
        e1EdgePair 7 (pts_m6g1.getD c.1 (0, 0)), e1EdgePair 7 (pts_m6g1.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m6g1_adj_ok :
    (List.range pts_m6g1.length).all (fun i => (List.range pts_m6g1.length).all fun j =>
      if isAdjBit adj_m6g1 i j then
        let p1 := pts_m6g1.getD i (0, 0)
        let p2 := pts_m6g1.getD j (0, 0)
        isForbDelsarte 6 1 1 ((p2.1 + 7 - p1.1) % 7) ((p2.2 + 7 - p1.2) % 7) ||
        cwits_m6g1.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m6g1_ct_ok :
    checkCT 6 7 7 1 pts_m6g1 adj_m6g1 [] (List.range pts_m6g1.length) ct_m6g1 = true := by decide

private lemma cert_m6g3_pts_ok : pts_m6g3.all (fun p => p.1 < 7 && p.2 < 7) = true := by decide
private lemma cert_m6g3_pts_cov :
    (List.range 7).all (fun x => (List.range 7).all fun y =>
      if (x == 0 && (y == 0 || y == 3)) || isForbDelsarte 6 1 1 x y || isForbDelsarte 6 1 1 x ((y + 7 - 3) % 7) then true
      else pts_m6g3.contains (x, y)) = true := by decide
private lemma cert_m6g3_cw_ok :
    cwits_m6g3.all (fun c =>
      validWit 6 7 [e1EdgePair 7 (0, 0), e1EdgePair 7 (0, 3),
        e1EdgePair 7 (pts_m6g3.getD c.1 (0, 0)), e1EdgePair 7 (pts_m6g3.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m6g3_adj_ok :
    (List.range pts_m6g3.length).all (fun i => (List.range pts_m6g3.length).all fun j =>
      if isAdjBit adj_m6g3 i j then
        let p1 := pts_m6g3.getD i (0, 0)
        let p2 := pts_m6g3.getD j (0, 0)
        isForbDelsarte 6 1 1 ((p2.1 + 7 - p1.1) % 7) ((p2.2 + 7 - p1.2) % 7) ||
        cwits_m6g3.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m6g3_ct_ok :
    checkCT 6 7 7 3 pts_m6g3 adj_m6g3 [] (List.range pts_m6g3.length) ct_m6g3 = true := by decide

private lemma cert_m7g1_pts_ok : pts_m7g1.all (fun p => p.1 < 8 && p.2 < 8) = true := by decide
private lemma cert_m7g1_pts_cov :
    (List.range 8).all (fun x => (List.range 8).all fun y =>
      if (x == 0 && (y == 0 || y == 1)) || isForbDelsarte 7 1 1 x y || isForbDelsarte 7 1 1 x ((y + 8 - 1) % 8) then true
      else pts_m7g1.contains (x, y)) = true := by decide
private lemma cert_m7g1_cw_ok :
    cwits_m7g1.all (fun c =>
      validWit 7 8 [e1EdgePair 8 (0, 0), e1EdgePair 8 (0, 1),
        e1EdgePair 8 (pts_m7g1.getD c.1 (0, 0)), e1EdgePair 8 (pts_m7g1.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m7g1_adj_ok :
    (List.range pts_m7g1.length).all (fun i => (List.range pts_m7g1.length).all fun j =>
      if isAdjBit adj_m7g1 i j then
        let p1 := pts_m7g1.getD i (0, 0)
        let p2 := pts_m7g1.getD j (0, 0)
        isForbDelsarte 7 1 1 ((p2.1 + 8 - p1.1) % 8) ((p2.2 + 8 - p1.2) % 8) ||
        cwits_m7g1.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m7g1_ct_ok :
    checkCT 7 8 8 1 pts_m7g1 adj_m7g1 [] (List.range pts_m7g1.length) ct_m7g1 = true := by decide

private lemma cert_m7g3_pts_ok : pts_m7g3.all (fun p => p.1 < 8 && p.2 < 8) = true := by decide
private lemma cert_m7g3_pts_cov :
    (List.range 8).all (fun x => (List.range 8).all fun y =>
      if (x == 0 && (y == 0 || y == 3)) || isForbDelsarte 7 1 1 x y || isForbDelsarte 7 1 1 x ((y + 8 - 3) % 8) then true
      else pts_m7g3.contains (x, y)) = true := by decide
private lemma cert_m7g3_cw_ok :
    cwits_m7g3.all (fun c =>
      validWit 7 8 [e1EdgePair 8 (0, 0), e1EdgePair 8 (0, 3),
        e1EdgePair 8 (pts_m7g3.getD c.1 (0, 0)), e1EdgePair 8 (pts_m7g3.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m7g3_adj_ok :
    (List.range pts_m7g3.length).all (fun i => (List.range pts_m7g3.length).all fun j =>
      if isAdjBit adj_m7g3 i j then
        let p1 := pts_m7g3.getD i (0, 0)
        let p2 := pts_m7g3.getD j (0, 0)
        isForbDelsarte 7 1 1 ((p2.1 + 8 - p1.1) % 8) ((p2.2 + 8 - p1.2) % 8) ||
        cwits_m7g3.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m7g3_ct_ok :
    checkCT 7 8 8 3 pts_m7g3 adj_m7g3 [] (List.range pts_m7g3.length) ct_m7g3 = true := by decide

private lemma cert_m7g4_pts_ok : pts_m7g4.all (fun p => p.1 < 8 && p.2 < 8) = true := by decide
private lemma cert_m7g4_pts_cov :
    (List.range 8).all (fun x => (List.range 8).all fun y =>
      if (x == 0 && (y == 0 || y == 4)) || isForbDelsarte 7 1 1 x y || isForbDelsarte 7 1 1 x ((y + 8 - 4) % 8) then true
      else pts_m7g4.contains (x, y)) = true := by decide
private lemma cert_m7g4_cw_ok :
    cwits_m7g4.all (fun c =>
      validWit 7 8 [e1EdgePair 8 (0, 0), e1EdgePair 8 (0, 4),
        e1EdgePair 8 (pts_m7g4.getD c.1 (0, 0)), e1EdgePair 8 (pts_m7g4.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m7g4_adj_ok :
    (List.range pts_m7g4.length).all (fun i => (List.range pts_m7g4.length).all fun j =>
      if isAdjBit adj_m7g4 i j then
        let p1 := pts_m7g4.getD i (0, 0)
        let p2 := pts_m7g4.getD j (0, 0)
        isForbDelsarte 7 1 1 ((p2.1 + 8 - p1.1) % 8) ((p2.2 + 8 - p1.2) % 8) ||
        cwits_m7g4.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m7g4_ct_ok :
    checkCT 7 8 8 4 pts_m7g4 adj_m7g4 [] (List.range pts_m7g4.length) ct_m7g4 = true := by decide

private lemma cert_m8g1_pts_ok : pts_m8g1.all (fun p => p.1 < 9 && p.2 < 9) = true := by decide
private lemma cert_m8g1_pts_cov :
    (List.range 9).all (fun x => (List.range 9).all fun y =>
      if (x == 0 && (y == 0 || y == 1)) || isForbDelsarte 8 1 1 x y || isForbDelsarte 8 1 1 x ((y + 9 - 1) % 9) then true
      else pts_m8g1.contains (x, y)) = true := by decide
private lemma cert_m8g1_cw_ok :
    cwits_m8g1.all (fun c =>
      validWit 8 9 [e1EdgePair 9 (0, 0), e1EdgePair 9 (0, 1),
        e1EdgePair 9 (pts_m8g1.getD c.1 (0, 0)), e1EdgePair 9 (pts_m8g1.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m8g1_adj_ok :
    (List.range pts_m8g1.length).all (fun i => (List.range pts_m8g1.length).all fun j =>
      if isAdjBit adj_m8g1 i j then
        let p1 := pts_m8g1.getD i (0, 0)
        let p2 := pts_m8g1.getD j (0, 0)
        isForbDelsarte 8 1 1 ((p2.1 + 9 - p1.1) % 9) ((p2.2 + 9 - p1.2) % 9) ||
        cwits_m8g1.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m8g1_ct_ok :
    checkCT 8 9 11 1 pts_m8g1 adj_m8g1 [] (List.range pts_m8g1.length) ct_m8g1 = true := by decide

private lemma cert_m8g3_pts_ok : pts_m8g3.all (fun p => p.1 < 9 && p.2 < 9) = true := by decide
private lemma cert_m8g3_pts_cov :
    (List.range 9).all (fun x => (List.range 9).all fun y =>
      if (x == 0 && (y == 0 || y == 3)) || isForbDelsarte 8 1 1 x y || isForbDelsarte 8 1 1 x ((y + 9 - 3) % 9) then true
      else pts_m8g3.contains (x, y)) = true := by decide
private lemma cert_m8g3_cw_ok :
    cwits_m8g3.all (fun c =>
      validWit 8 9 [e1EdgePair 9 (0, 0), e1EdgePair 9 (0, 3),
        e1EdgePair 9 (pts_m8g3.getD c.1 (0, 0)), e1EdgePair 9 (pts_m8g3.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m8g3_adj_ok :
    (List.range pts_m8g3.length).all (fun i => (List.range pts_m8g3.length).all fun j =>
      if isAdjBit adj_m8g3 i j then
        let p1 := pts_m8g3.getD i (0, 0)
        let p2 := pts_m8g3.getD j (0, 0)
        isForbDelsarte 8 1 1 ((p2.1 + 9 - p1.1) % 9) ((p2.2 + 9 - p1.2) % 9) ||
        cwits_m8g3.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m8g3_ct_ok :
    checkCT 8 9 11 3 pts_m8g3 adj_m8g3 [] (List.range pts_m8g3.length) ct_m8g3 = true := by decide

private lemma cert_m8g4_pts_ok : pts_m8g4.all (fun p => p.1 < 9 && p.2 < 9) = true := by decide
private lemma cert_m8g4_pts_cov :
    (List.range 9).all (fun x => (List.range 9).all fun y =>
      if (x == 0 && (y == 0 || y == 4)) || isForbDelsarte 8 1 1 x y || isForbDelsarte 8 1 1 x ((y + 9 - 4) % 9) then true
      else pts_m8g4.contains (x, y)) = true := by decide
private lemma cert_m8g4_cw_ok :
    cwits_m8g4.all (fun c =>
      validWit 8 9 [e1EdgePair 9 (0, 0), e1EdgePair 9 (0, 4),
        e1EdgePair 9 (pts_m8g4.getD c.1 (0, 0)), e1EdgePair 9 (pts_m8g4.getD c.2.1 (0, 0))] c.2.2) = true := by decide
private lemma cert_m8g4_adj_ok :
    (List.range pts_m8g4.length).all (fun i => (List.range pts_m8g4.length).all fun j =>
      if isAdjBit adj_m8g4 i j then
        let p1 := pts_m8g4.getD i (0, 0)
        let p2 := pts_m8g4.getD j (0, 0)
        isForbDelsarte 8 1 1 ((p2.1 + 9 - p1.1) % 9) ((p2.2 + 9 - p1.2) % 9) ||
        cwits_m8g4.any (fun c => (c.1 == i && c.2.1 == j) || (c.1 == j && c.2.1 == i))
      else true) = true := by decide
private lemma cert_m8g4_ct_ok :
    checkCT 8 9 11 4 pts_m8g4 adj_m8g4 [] (List.range pts_m8g4.length) ct_m8g4 = true := by decide

private lemma e1_le_of_cherry_bounds {m L tgt : ℕ} (hm : 2 ≤ m) (hL : 2 ≤ L) (hLtgt : L ≤ tgt)
    (fw : List (ℕ × ℕ × List ℕ))
    (hfw_ok : fw.all (fun t => validWit m L [e1EdgePair L (0, 0), e1EdgePair L (t.1, t.2.1)] t.2.2) = true)
    (hfw_cov : (List.range L).all (fun dx => (List.range L).all fun dy =>
      if isForbDelsarte m 1 1 dx dy then fw.any fun t => t.1 == dx && t.2.1 == dy else true) = true)
    (hcherry : ∀ (g : ℕ) (hg : 1 ≤ g ∧ g ≤ L / 2) (hgnf : isForbDelsarte m 1 1 0 g = false)
      (H : SimpleGraph (Fin (L + L) ⊕ Fin (L + L))),
      (∀ i : Fin L, H.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, H.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, H.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, H.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ H) →
      H.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + 0, by omega⟩) →
      H.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + g, by omega⟩) →
      (Finset.univ.filter fun p : Fin L × Fin L =>
        H.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)).card ≤ tgt)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G)) :
    (Finset.univ.filter fun p : Fin L × Fin L =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)).card ≤ tgt := by
  let E1 := Finset.univ.filter fun p : Fin L × Fin L =>
    G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)
  by_cases hrow : ∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
      G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ 1
  · have hsum : E1.card = ∑ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; rw [mem_filter] at hp; rw [Finset.mem_sigma, mem_filter]
        exact ⟨mem_univ _, mem_univ _, hp.2⟩
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
      · intro s hs; rw [Finset.mem_sigma, mem_filter] at hs
        exact ⟨(s.1, s.2), mem_filter.mpr ⟨mem_univ _, hs.2.2⟩, rfl⟩
    calc E1.card = ∑ x : Fin L, (Finset.univ.filter fun y : Fin L =>
          G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card := hsum
      _ ≤ ∑ _x : Fin L, 1 := Finset.sum_le_sum fun x _ => hrow x
      _ = L := by simp
      _ ≤ tgt := hLtgt
  · push_neg at hrow
    obtain ⟨x0, hx0⟩ := hrow
    obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp hx0
    rw [mem_filter] at hy1 hy2
    let d := (y2.val + L - y1.val) % L
    have hd_pos : 1 ≤ d := by
      by_contra h0; have hd0 : d = 0 := by omega
      have h12 : y1.val = y2.val := by
        have hy1lt := y1.isLt; have hy2lt := y2.isLt
        dsimp only [d] at hd0
        by_cases hle' : y1.val ≤ y2.val
        · have hsub : y2.val + L - y1.val = (y2.val - y1.val) + L := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
      exact hne (Fin.ext h12)
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    have hshift_card : ∀ (r1 r2 : ℕ) (rev2 : Bool),
        let H := permGraph G (shiftEquiv L r1 r2 rev2)
        E1.card = (Finset.univ.filter fun p : Fin L × Fin L =>
          H.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)).card := by
      intro r1 r2 rev2
      have hL0 : 0 < L := by omega
      let f1 : Fin L → Fin L := fun i => ⟨(i.val + r1) % L, Nat.mod_lt _ hL0⟩
      let f2 : Fin L → Fin L := fun j =>
        if rev2 then ⟨(2 * L + r2 % L - j.val) % L, Nat.mod_lt _ hL0⟩
        else ⟨(j.val + r2) % L, Nat.mod_lt _ hL0⟩
      have hf1_bij : Function.Bijective f1 := by
        refine (Finite.injective_iff_bijective).mp ?_
        intro a b h; apply Fin.ext
        have hv := congrArg Fin.val h; dsimp only [f1] at hv
        have ha := a.isLt; have hb := b.isLt
        have : ((a.val + r1) % L + L - r1 % L) % L = ((b.val + r1) % L + L - r1 % L) % L := by rw [hv]
        have hr := Nat.mod_lt r1 hL0
        have h1 : ((a.val + r1) % L + L - r1 % L) % L = a.val := mod_add_sub_cancel hL0 ha
        have h2 : ((b.val + r1) % L + L - r1 % L) % L = b.val := mod_add_sub_cancel hL0 hb
        omega
      have hf2_bij : Function.Bijective f2 := by
        refine (Finite.injective_iff_bijective).mp ?_
        intro a b h; apply Fin.ext
        have hv := congrArg Fin.val h; dsimp only [f2] at hv
        have ha := a.isLt; have hb := b.isLt; have hr := Nat.mod_lt r2 hL0
        cases rev2
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv
          have : ((a.val + r2) % L + L - r2 % L) % L = ((b.val + r2) % L + L - r2 % L) % L := by rw [hv]
          have h1 : ((a.val + r2) % L + L - r2 % L) % L = a.val := mod_add_sub_cancel hL0 ha
          have h2 : ((b.val + r2) % L + L - r2 % L) % L = b.val := mod_add_sub_cancel hL0 hb
          omega
        · simp only [↓reduceIte] at hv
          have hinv : ∀ u : ℕ, u < L → (2 * L + r2 % L - (2 * L + r2 % L - u) % L) % L = u := by
            intro u hu
            have := Nat.mod_add_div (2 * L + r2 % L - u) L
            have h1 : 2 * L + r2 % L - (2 * L + r2 % L - u) % L = u + L * ((2 * L + r2 % L - u) / L) := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
          have := congrArg (fun z => (2 * L + r2 % L - z) % L) hv
          rw [hinv a.val ha, hinv b.val hb] at this; exact this
      dsimp only
      symm
      refine Finset.card_bij (fun p _ => (f1 p.1, f2 p.2)) ?_ ?_ ?_
      · intro p hp; rw [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_⟩
        have hadj := hp.2
        rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0] at hadj
        simp only [p.1.isLt, show ¬ (L + p.2.val < L) by omega, show L + p.2.val - L = p.2.val by omega, ↓reduceDIte] at hadj
        cases rev2 <;> simpa [f1, f2] using hadj
      · intro p1 _ p2 _ heq
        exact Prod.ext (hf1_bij.1 (congrArg Prod.fst heq)) (hf2_bij.1 (congrArg Prod.snd heq))
      · intro q hq; rw [mem_filter] at hq
        obtain ⟨a, ha⟩ := hf1_bij.2 q.1
        obtain ⟨b, hb⟩ := hf2_bij.2 q.2
        refine ⟨(a, b), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext ha hb⟩
        rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
        simp only [a.isLt, show ¬ (L + b.val < L) by omega, show L + b.val - L = b.val by omega, ↓reduceDIte]
        cases rev2
        · have ha' : (a.val + r1) % L = q.1.val := congrArg Fin.val ha
          have hb' : (b.val + r2) % L = q.2.val := by
            have := congrArg Fin.val hb; simpa [f2] using this
          simp only [Bool.false_eq_true, ↓reduceIte, ha', hb']; exact hq.2
        · have ha' : (a.val + r1) % L = q.1.val := congrArg Fin.val ha
          have hb' : (2 * L + r2 % L - b.val) % L = q.2.val := by
            have := congrArg Fin.val hb; simpa [f2] using this
          simp only [↓reduceIte, ha', hb']; exact hq.2
    by_cases hle : d ≤ L / 2
    · rw [hshift_card x0.val y1.val false]
      let H := permGraph G (shiftEquiv L x0.val y1.val false)
      obtain ⟨s1a, s1b, s2a, s2b⟩ := shiftEquiv_preserves_cycles hL G hc1a hc1b hc2a hc2b x0.val y1.val false
      have h00 : H.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + 0, by omega⟩) := by
        have hL0 : 0 < L := by omega
        dsimp only [H]
        rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
        simp only [hL0, ↓reduceDIte, show ¬ (L + 0 < L) by omega, show L + 0 - L = 0 by omega,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt x0.isLt, Nat.mod_eq_of_lt y1.isLt]
        exact hy1.2
      have h0d : H.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + d, by omega⟩) := by
        have hL0 : 0 < L := by omega
        dsimp only [H]
        rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
        simp only [hL0, ↓reduceDIte, show ¬ (L + d < L) by omega, show L + d - L = d by omega,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt x0.isLt]
        have hyeq : (d + y1.val) % L = y2.val := by
          dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : y2.val + L - y1.val + y1.val = y2.val + L := by have := y1.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y2.isLt]
        simpa only [hyeq] using hy2.2
      have hdnf : isForbDelsarte m 1 1 0 d = false := by
        rw [Bool.eq_false_iff]; intro hf
        have h1 : (0 + L - 0) % L = 0 := by simp
        have h2 : (d + L - 0) % L = d := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hd_lt]
        exact forb2_kills_of_wits hm hL fw hfw_ok hfw_cov H s1a s1b s2a s2b
          (permGraph_noCyc G _ hno2m) ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨d, hd_lt⟩
          (by rwa [h1, h2]) h00 h0d
      exact hcherry d ⟨hd_pos, hle⟩ hdnf H s1a s1b s2a s2b (permGraph_noCyc G _ hno2m) h00 h0d
    · let g := L - d
      have hg_pos : 1 ≤ g := by omega
      have hg_le : g ≤ L / 2 := by omega
      have hg_lt : g < L := by omega
      rw [hshift_card x0.val y1.val true]
      let H := permGraph G (shiftEquiv L x0.val y1.val true)
      obtain ⟨s1a, s1b, s2a, s2b⟩ := shiftEquiv_preserves_cycles hL G hc1a hc1b hc2a hc2b x0.val y1.val true
      have h00 : H.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + 0, by omega⟩) := by
        have hL0 : 0 < L := by omega
        dsimp only [H]
        rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
        simp only [hL0, ↓reduceDIte, show ¬ (L + 0 < L) by omega, show L + 0 - L = 0 by omega, ↓reduceIte,
          Nat.zero_add, Nat.sub_zero, Nat.mod_eq_of_lt x0.isLt, Nat.mod_eq_of_lt y1.isLt]
        have hyeq : (2 * L + y1.val) % L = y1.val := by
          have : 2 * L + y1.val = y1.val + L * 2 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y1.isLt]
        simpa only [hyeq] using hy1.2
      have h0g : H.Adj (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨L + g, by omega⟩) := by
        have hL0 : 0 < L := by omega
        dsimp only [H]
        rw [permGraph, SimpleGraph.comap_adj, shiftEquiv_inl hL0, shiftEquiv_inr hL0]
        simp only [hL0, ↓reduceDIte, show ¬ (L + g < L) by omega, show L + g - L = g by omega, ↓reduceIte,
          Nat.zero_add, Nat.mod_eq_of_lt x0.isLt, Nat.mod_eq_of_lt y1.isLt]
        have hyeq : (2 * L + y1.val - g) % L = y2.val := by
          have h1 : 2 * L + y1.val - g = (d + y1.val) + L := by omega
          rw [h1, Nat.add_mod_right]
          dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : y2.val + L - y1.val + y1.val = y2.val + L := by have := y1.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt y2.isLt]
        simpa only [hyeq] using hy2.2
      have hgnf : isForbDelsarte m 1 1 0 g = false := by
        rw [Bool.eq_false_iff]; intro hf
        have h1 : (0 + L - 0) % L = 0 := by simp
        have h2 : (g + L - 0) % L = g := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hg_lt]
        exact forb2_kills_of_wits hm hL fw hfw_ok hfw_cov H s1a s1b s2a s2b
          (permGraph_noCyc G _ hno2m) ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨g, hg_lt⟩
          (by rwa [h1, h2]) h00 h0g
      exact hcherry g ⟨hg_pos, hg_le⟩ hgnf H s1a s1b s2a s2b (permGraph_noCyc G _ hno2m) h00 h0g

private lemma e12_le_two_of_e1 {m L tgt : ℕ} (hL : 2 ≤ L)
    (he1 : ∀ H : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ i : Fin L, H.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, H.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, H.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, H.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ H) →
      (Finset.univ.filter fun p : Fin L × Fin L =>
        H.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)).card ≤ tgt)
    (G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)))
    (hc1a : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc1b : ∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hc2a : ∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩))
    (hc2b : ∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
      (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G)) :
    (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
      ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * tgt := by
  let E1 := Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
    p.1.val < L ∧ L ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E2 := Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
    L ≤ p.1.val ∧ p.2.val < L ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsum : (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
      ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card = E1.card + E2.card := by
    have hu : (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)) = E1 ∪ E2 := by
      ext p; simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and]; tauto
    have hd : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [E1, E2, mem_filter, mem_univ, true_and] at h1 h2; omega
    rw [hu, Finset.card_union_of_disjoint hd]
  have h1 : E1.card ≤ tgt := by
    have hbij : E1.card = (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)).card := by
      refine Finset.card_bij (fun p hp => (⟨p.1.val, (mem_filter.mp hp).2.1⟩, ⟨p.2.val - L, by have := p.2.isLt; omega⟩)) ?_ ?_ ?_
      · intro p hp; rw [mem_filter] at hp ⊢
        have h2e : L + (p.2.val - L) = p.2.val := by omega
        exact ⟨mem_univ _, by simpa only [h2e] using hp.2.2.2⟩
      · intro p1 hp1 p2 hp2 heq
        rw [mem_filter] at hp1 hp2
        have h1 := congrArg (fun q => q.1.val) heq; have h2 := congrArg (fun q => q.2.val) heq
        dsimp only at h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
      · intro q hq; rw [mem_filter] at hq
        refine ⟨(⟨q.1.val, by omega⟩, ⟨L + q.2.val, by omega⟩),
          mem_filter.mpr ⟨mem_univ _, q.1.isLt, show L ≤ L + q.2.val by omega, hq.2⟩, ?_⟩
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
    rw [hbij]; exact he1 G hc1a hc1b hc2a hc2b hno2m
  have h2 : E2.card ≤ tgt := by
    let G' := permGraph G (swapLREquiv L (by omega))
    obtain ⟨t1a, t1b, t2a, t2b⟩ := swapLREquiv_preserves_cycles hL G hc1a hc1b hc2a hc2b
    have hbij : E2.card = (Finset.univ.filter fun p : Fin L × Fin L =>
        G'.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨L + p.2.val, by omega⟩)).card := by
      have hL0 : 0 < L := by omega
      let revL : Fin L → Fin L := fun i => ⟨(L - i.val) % L, Nat.mod_lt _ hL0⟩
      have hrev_inv : ∀ i : Fin L, revL (revL i) = i := by
        intro i; apply Fin.ext; dsimp only [revL]
        by_cases h0 : i.val = 0
        · simp [h0]
        · have h1 : L - i.val < L := by omega
          rw [Nat.mod_eq_of_lt h1]
          have h2 : L - (L - i.val) = i.val := by omega
          rw [h2, Nat.mod_eq_of_lt i.isLt]
      refine Finset.card_bij (fun p hp => (revL ⟨p.2.val, (mem_filter.mp hp).2.2.1⟩,
          revL ⟨p.1.val - L, by have := p.1.isLt; omega⟩)) ?_ ?_ ?_
      · intro p hp; rw [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_⟩
        dsimp only [G']
        rw [permGraph, SimpleGraph.comap_adj, swapLREquiv_inl, swapLREquiv_inr]
        have hge : ¬ (L + (revL ⟨p.1.val - L, by have := p.1.isLt; omega⟩).val < L) := by omega
        have hsub : L + (revL ⟨p.1.val - L, by have := p.1.isLt; omega⟩).val - L =
            (revL ⟨p.1.val - L, by have := p.1.isLt; omega⟩).val := by omega
        simp only [(revL _).isLt, hge, ↓reduceIte, hsub]
        have h1 : (L - (revL ⟨p.2.val, hp.2.2.1⟩).val) % L = p.2.val :=
          congrArg Fin.val (hrev_inv ⟨p.2.val, hp.2.2.1⟩)
        have h2 : (L - (revL ⟨p.1.val - L, by have := p.1.isLt; omega⟩).val) % L = p.1.val - L :=
          congrArg Fin.val (hrev_inv ⟨p.1.val - L, by have := p.1.isLt; omega⟩)
        have h2e : L + (p.1.val - L) = p.1.val := by omega
        simpa only [h1, h2, h2e] using hp.2.2.2.symm
      · intro p1 hp1 p2 hp2 heq
        rw [mem_filter] at hp1 hp2
        have h1 : (⟨p1.2.val, hp1.2.2.1⟩ : Fin L) = ⟨p2.2.val, hp2.2.2.1⟩ := by
          have := congrArg (fun q => revL q.1) heq; dsimp only at this; rwa [hrev_inv, hrev_inv] at this
        have h2 : (⟨p1.1.val - L, by have := p1.1.isLt; omega⟩ : Fin L) =
            ⟨p2.1.val - L, by have := p2.1.isLt; omega⟩ := by
          have := congrArg (fun q => revL q.2) heq; dsimp only at this; rwa [hrev_inv, hrev_inv] at this
        have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
        dsimp only at h1v h2v
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h1v)
      · intro q hq; rw [mem_filter] at hq
        refine ⟨(⟨L + (revL q.2).val, by omega⟩, ⟨(revL q.1).val, by omega⟩), ?_, ?_⟩
        · rw [mem_filter]; refine ⟨mem_univ _, show L ≤ L + (revL q.2).val by omega, (revL q.1).isLt, ?_⟩
          have hadj := hq.2
          dsimp only [G'] at hadj
          rw [permGraph, SimpleGraph.comap_adj, swapLREquiv_inl, swapLREquiv_inr] at hadj
          have hge : ¬ (L + q.2.val < L) := by omega
          have hsub : L + q.2.val - L = q.2.val := by omega
          simp only [q.1.isLt, hge, ↓reduceIte, hsub] at hadj
          exact hadj.symm
        · apply Prod.ext
          · exact hrev_inv q.1
          · have hsub : L + (revL q.2).val - L = (revL q.2).val := by omega
            convert hrev_inv q.2 using 2; exact Fin.ext hsub
    rw [hbij]; exact he1 G' t1a t1b t2a t2b (permGraph_noCyc G _ hno2m)
  omega

private lemma engine_m678_e12 :
    ∀ (m : ℕ) (_hm : m = 6 ∨ m = 7 ∨ m = 8),
      let L := m + 1
      let cap := if m = 6 then 14 else if m = 7 then 16 else 22
      ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
          (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        ¬ (cycleGraph (2 * m) ⊑ G) →
        (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
          ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ cap := by
  intro m hm
  rcases hm with rfl | rfl | rfl
  · dsimp only
    intro G _ hc1a hc1b hc2a hc2b hno
    refine e12_le_two_of_e1 (m := 6) (L := 7) (tgt := 7) (by omega) ?_ G hc1a hc1b hc2a hc2b hno
    intro H h1a h1b h2a h2b hnoH
    refine e1_le_of_cherry_bounds (by omega) (by omega) (by omega) forb2Wits6 forb2Wits6_ok forb2Wits6_cov ?_ H h1a h1b h2a h2b hnoH
    intro g hg hgnf H' a1 a2 a3 a4 hnoH' h00 h0g
    have hcases : g = 1 ∨ g = 3 := by
      rcases hg with ⟨h1, h2⟩
      have : g = 1 ∨ g = 2 ∨ g = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · simp [isForbDelsarte] at hgnf
      · exact Or.inr rfl
    rcases hcases with rfl | rfl
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits6 forb2Wits6_ok forb2Wits6_cov
        pts_m6g1 cwits_m6g1 adj_m6g1 ct_m6g1 cert_m6g1_pts_ok cert_m6g1_pts_cov cert_m6g1_cw_ok cert_m6g1_adj_ok cert_m6g1_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits6 forb2Wits6_ok forb2Wits6_cov
        pts_m6g3 cwits_m6g3 adj_m6g3 ct_m6g3 cert_m6g3_pts_ok cert_m6g3_pts_cov cert_m6g3_cw_ok cert_m6g3_adj_ok cert_m6g3_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g
  · dsimp only
    intro G _ hc1a hc1b hc2a hc2b hno
    refine e12_le_two_of_e1 (m := 7) (L := 8) (tgt := 8) (by omega) ?_ G hc1a hc1b hc2a hc2b hno
    intro H h1a h1b h2a h2b hnoH
    refine e1_le_of_cherry_bounds (by omega) (by omega) (by omega) forb2Wits7 forb2Wits7_ok forb2Wits7_cov ?_ H h1a h1b h2a h2b hnoH
    intro g hg hgnf H' a1 a2 a3 a4 hnoH' h00 h0g
    have hcases : g = 1 ∨ g = 3 ∨ g = 4 := by
      rcases hg with ⟨h1, h2⟩
      have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · simp [isForbDelsarte] at hgnf
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits7 forb2Wits7_ok forb2Wits7_cov
        pts_m7g1 cwits_m7g1 adj_m7g1 ct_m7g1 cert_m7g1_pts_ok cert_m7g1_pts_cov cert_m7g1_cw_ok cert_m7g1_adj_ok cert_m7g1_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits7 forb2Wits7_ok forb2Wits7_cov
        pts_m7g3 cwits_m7g3 adj_m7g3 ct_m7g3 cert_m7g3_pts_ok cert_m7g3_pts_cov cert_m7g3_cw_ok cert_m7g3_adj_ok cert_m7g3_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits7 forb2Wits7_ok forb2Wits7_cov
        pts_m7g4 cwits_m7g4 adj_m7g4 ct_m7g4 cert_m7g4_pts_ok cert_m7g4_pts_cov cert_m7g4_cw_ok cert_m7g4_adj_ok cert_m7g4_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g
  · dsimp only
    intro G _ hc1a hc1b hc2a hc2b hno
    refine e12_le_two_of_e1 (m := 8) (L := 9) (tgt := 11) (by omega) ?_ G hc1a hc1b hc2a hc2b hno
    intro H h1a h1b h2a h2b hnoH
    refine e1_le_of_cherry_bounds (by omega) (by omega) (by omega) forb2Wits8 forb2Wits8_ok forb2Wits8_cov ?_ H h1a h1b h2a h2b hnoH
    intro g hg hgnf H' a1 a2 a3 a4 hnoH' h00 h0g
    have hcases : g = 1 ∨ g = 3 ∨ g = 4 := by
      rcases hg with ⟨h1, h2⟩
      have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · simp [isForbDelsarte] at hgnf
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits8 forb2Wits8_ok forb2Wits8_cov
        pts_m8g1 cwits_m8g1 adj_m8g1 ct_m8g1 cert_m8g1_pts_ok cert_m8g1_pts_cov cert_m8g1_cw_ok cert_m8g1_adj_ok cert_m8g1_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits8 forb2Wits8_ok forb2Wits8_cov
        pts_m8g3 cwits_m8g3 adj_m8g3 ct_m8g3 cert_m8g3_pts_ok cert_m8g3_pts_cov cert_m8g3_cw_ok cert_m8g3_adj_ok cert_m8g3_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g
    · exact e1_cherry_case_sound (by omega) (by omega) (by omega) forb2Wits8 forb2Wits8_ok forb2Wits8_cov
        pts_m8g4 cwits_m8g4 adj_m8g4 ct_m8g4 cert_m8g4_pts_ok cert_m8g4_pts_cov cert_m8g4_cw_ok cert_m8g4_adj_ok cert_m8g4_ct_ok
        H' a1 a2 a3 a4 hnoH' h00 h0g

end Erdos556EvenH4R1H3R1H3R1H1

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro hcc
  exact ⟨Erdos556EvenH4R1H3R1H3R1H1.engine_exactMaxT,
   Erdos556EvenH4R1H3R1H3R1H1.engine_exactKneserR2Forb,
   Erdos556EvenH4R1H3R1H3R1H1.engine_m5_two_cycle hcc,
   Erdos556EvenH4R1H3R1H3R1H1.engine_m678_e12⟩

