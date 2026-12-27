import OMAReductions.R_oeis_a322051_R1_H2_R1

-- Credit: @thematthewdunlop-cpu

/-!
A kernel calculation for the first three comparisons.

Store one bit at every thirteenth position, using a row stride of 81
and a time-dependent origin (2t,2t). Every move becomes a nonnegative
shift. Keep two masks, sites hit at least once and sites hit at least
twice. The count is the packed integer modulo 8191, because 2^13 is 1
modulo 8191 and the board has at most 81² cells through time 20.
-/

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H2_R1

namespace SmallKnight

private def moves : List (ℤ × ℤ) :=
  [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]

private def offset (d : ℤ × ℤ) : ℕ := 13 * ((d.1+2).toNat + 81*(d.2+2).toNat)

private def hits (b : ℕ) : List (ℤ × ℤ) → ℕ × ℕ
  | [] => (0,0)
  | d :: ds =>
    let c := b <<< offset d
    let t := hits b ds
    (c ||| t.1, (c &&& t.1) ||| t.2)

private def packed : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let b := packed n
    let z := hits b moves
    (b <<< offset 0) ||| (z.1 ^^^ z.2)

private def delta (t : ℕ) := (packed t % 8191 - packed (t-1) % 8191) / 8

set_option maxRecDepth 4096 in
private theorem sample :
    delta 3 = 5 ∧ delta 5 = 7 ∧ delta 6 = 3 ∧ delta 10 = 6 ∧
    delta 12 = 5 ∧ delta 20 = 8 := by
  decide +kernel

private lemma scan (b i : ℕ) (ds : List (ℤ × ℤ)) :
    let k := (ds.filter fun d => (b <<< offset d).testBit i).length
    ((hits b ds).1.testBit i = true ↔ 1 ≤ k) ∧ ((hits b ds).2.testBit i = true ↔ 2 ≤ k) := by
  dsimp only
  induction ds with
  | nil => simp [hits]
  | cons d ds ih =>
    simp only [hits, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
      List.filter_cons, ih.1, ih.2]
    cases (b <<< offset d).testBit i <;> simp
    omega

private lemma single (b i : ℕ) :
    ((hits b moves).1 ^^^ (hits b moves).2).testBit i = true ↔
      ∃! d, d ∈ knight ∧ (b <<< offset d).testBit i = true := by
  let F := fun d => (b <<< offset d).testBit i
  have h : (moves.filter F).toFinset = knight.filter (fun d => F d = true) := by
    have hl : moves.toFinset = knight := by decide
    rw [← hl]
    ext d
    simp
  have hn : (moves.filter F).Nodup := (by decide : moves.Nodup).filter _
  have he : (moves.filter F).length = 1 ↔ ∃! d, d ∈ knight ∧ F d = true := by
    rw [← List.toFinset_card_of_nodup hn, h, card_eq_one_iff_existsUnique]
    simp only [mem_filter]
  rw [← he, Nat.testBit_xor]
  have logic (a c : Bool) (k : ℕ) (h : (a = true ↔ 1 ≤ k) ∧ (c = true ↔ 2 ≤ k)) :
      (a ^^ c) = true ↔ k = 1 := by
    cases a <;> cases c <;> simp at h ⊢ <;> omega
  exact logic _ _ _ (scan b i moves)

private def inside (t : ℕ) (p : ℤ × ℤ) : Prop :=
  |p.1| ≤ 2*(t : ℤ) ∧ |p.2| ≤ 2*(t : ℤ)

private def addr (t : ℕ) (p : ℤ × ℤ) : ℕ :=
  13 * ((p.1+2*(t : ℤ)).toNat + 81*(p.2+2*(t : ℤ)).toNat)

private lemma move_size : ∀ d ∈ knight, inside 1 d := by
  unfold inside
  decide

private lemma advance {t : ℕ} {p d : ℤ × ℤ} (hp : inside t p) (hd : inside 1 d) :
    inside (t+1) (p+d) ∧ addr (t+1) (p+d) = addr t p + offset d := by
  simp only [inside, abs_le, addr, offset, Prod.fst_add, Prod.snd_add, Nat.cast_add,
    Nat.cast_one] at *
  omega

private lemma bounded (t : ℕ) {p : ℤ × ℤ} (hp : p ∈ gen t) : inside t p := by
  induction t generalizing p with
  | zero =>
    rw [gen, mem_singleton] at hp
    subst p
    simp [inside]
  | succ t ih =>
    rw [gen, mem_union] at hp
    rcases hp with hp|hp
    · simpa using (advance (ih hp) (d := 0) (by simp [inside])).1
    · obtain ⟨q, hq, h⟩ := mem_biUnion.mp (mem_filter.mp hp).1
      obtain ⟨d, hd, rfl⟩ := mem_image.mp h
      exact (advance (ih hq) (move_size d hd)).1

private lemma index_inj {t : ℕ} (ht : t ≤ 20) {p q : ℤ × ℤ}
    (hp : inside t p) (hq : inside t q) (he : addr t p = addr t q) : p = q := by
  simp only [inside, abs_le, addr] at *
  apply Prod.ext <;> omega

private lemma step_iff {t : ℕ} {p : ℤ × ℤ} :
    p ∈ gen (t+1) ↔ p ∈ gen t ∨ ∃! d, d ∈ knight ∧ p-d ∈ gen t := by
  have h : (∃! q, q ∈ nbrs p ∧ q ∈ gen t) ↔ ∃! d, d ∈ knight ∧ p-d ∈ gen t := by
    constructor
    · rintro ⟨q, ⟨hq,hq'⟩,hu⟩
      refine ⟨p-q, ⟨knight_diff.mp (knight_rev hq), by rwa [sub_sub_cancel]⟩, ?_⟩
      rintro d ⟨hd,hd'⟩
      have e : p-d = q := hu _ ⟨knight_rev (knight_diff.mpr (by rwa [sub_sub_cancel])), hd'⟩
      rw [← e, sub_sub_cancel]
    · rintro ⟨d, ⟨hd,hd'⟩,hu⟩
      refine ⟨p-d, ⟨knight_rev (knight_diff.mpr (by rwa [sub_sub_cancel])), hd'⟩, ?_⟩
      rintro q ⟨hq,hq'⟩
      have e : p-q = d := hu _ ⟨knight_diff.mp (knight_rev hq), by rwa [sub_sub_cancel]⟩
      rw [← e, sub_sub_cancel]
  rw [← h]
  by_cases hp : p ∈ gen t
  · exact iff_of_true (gen_step t hp) (Or.inl hp)
  · have h' := birth_iff (t := t) (p := p)
    simpa only [mem_sdiff, hp, not_false_eq_true, true_and, and_true, false_or] using h'

private lemma shifted {t i b : ℕ} {d : ℤ × ℤ} (hd : inside 1 d)
    (h : ∀ j, b.testBit j = true ↔ ∃ q ∈ gen t, addr t q = j) :
    (b <<< offset d).testBit i = true ↔ ∃ q ∈ gen t, addr (t+1) (q+d) = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, h]
  constructor
  · rintro ⟨le, q, hq, he⟩
    exact ⟨q,hq,by rw [(advance (bounded t hq) hd).2, he, Nat.sub_add_cancel le]⟩
  · rintro ⟨q,hq,he⟩
    rw [(advance (bounded t hq) hd).2] at he
    exact ⟨by omega, q, hq, by omega⟩

private lemma bit_at {t : ℕ} (ht : t+1 ≤ 20) (p : ℤ × ℤ) (hp : inside (t+1) p)
    (ih : ∀ j, (packed t).testBit j = true ↔ ∃ q ∈ gen t, addr t q = j) :
    (packed (t+1)).testBit (addr (t+1) p) = true ↔ p ∈ gen (t+1) := by
  have atD (d : ℤ × ℤ) (hd : inside 1 d) :
      (packed t <<< offset d).testBit (addr (t+1) p) = true ↔ p-d ∈ gen t := by
    rw [shifted hd ih]
    constructor
    · rintro ⟨q,hq,he⟩
      rw [← index_inj ht (advance (bounded t hq) hd).1 hp he, add_sub_cancel_right]
      exact hq
    · exact fun h => ⟨p-d,h,by rw [sub_add_cancel]⟩
  rw [packed, step_iff]
  rw [Nat.testBit_or, Bool.or_eq_true, single, atD 0 (by simp [inside]), sub_zero]
  refine or_congr Iff.rfl (existsUnique_congr fun d => ?_)
  exact and_congr_right fun h => atD d (move_size _ h)

private lemma packed_iff (t : ℕ) (ht : t ≤ 20) (i : ℕ) :
    (packed t).testBit i = true ↔ ∃ p ∈ gen t, addr t p = i := by
  induction t generalizing i with
  | zero =>
    rw [packed, Nat.testBit_one_eq_true_iff_self_eq_zero, gen]
    simp only [mem_singleton, exists_eq_left]
    change i = 0 ↔ 0 = i
    exact eq_comm
  | succ t ih =>
    have h := ih (by omega)
    constructor
    · intro ok
      have somePoint : ∃ p, inside (t+1) p ∧ addr (t+1) p = i := by
        rw [packed] at ok
        rw [Nat.testBit_or, Bool.or_eq_true, single] at ok
        obtain ⟨d, hd, hk⟩ : ∃ d, inside 1 d ∧ (packed t <<< offset d).testBit i = true := by
          rcases ok with old|fresh
          · exact ⟨0, by simp [inside], old⟩
          · obtain ⟨d, hd, hb⟩ := fresh.exists
            exact ⟨d, move_size d hd, hb⟩
        obtain ⟨q,hq,he⟩ := (shifted hd h).mp hk
        exact ⟨q+d, (advance (bounded t hq) hd).1, he⟩
      obtain ⟨p,hp,rfl⟩ := somePoint
      exact ⟨p,(bit_at ht p hp h).mp ok,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact (bit_at ht p (bounded _ hp) h).mpr hp

private lemma read_count (l : List ℕ) (h : ∀ a ∈ l, 13 ∣ a) :
    (l.map (fun i => 2^i : ℕ → ℕ)).sum ≡ l.length [MOD 8191] := by
  induction l with
  | nil => exact Nat.ModEq.refl _
  | cons a l ih =>
    obtain ⟨d,hd⟩ := h a (by simp)
    have e : (2:ℕ)^a ≡ 1 [MOD 8191] := by
      rw [hd,pow_mul]
      simpa only [one_pow] using (show 2^13 ≡ 1 [MOD 8191] by decide).pow d
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_comm l.length]
    exact e.add (ih fun b hb => h b (by simp [hb]))

private lemma result {t : ℕ} (ht : t ≤ 20) : packed t % 8191 = (gen t).card := by
  have inj : Set.InjOn (addr t) (gen t) :=
    fun _ hp _ hq he => index_inj ht (bounded _ hp) (bounded _ hq) he
  have he : (packed t).bitIndices.toFinset = (gen t).image (addr t) := by
    ext i
    rw [List.mem_toFinset, Nat.mem_bitIndices, packed_iff _ ht, mem_image]
  have hc : (packed t).bitIndices.length = (gen t).card := by
    rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, he, card_image_of_injOn inj]
  have hl : (gen t).card ≤ (range 6561).card := by
    apply card_le_card_of_injOn (fun p => addr t p / 13)
    · intro p hp
      have hh := bounded t hp
      apply mem_range.mpr
      change addr t p / 13 < 6561
      simp only [inside, abs_le, addr] at hh ⊢
      omega
    · intro p hp q hq heq
      apply inj hp hq
      change addr t p / 13 = addr t q / 13 at heq
      unfold addr at heq ⊢
      omega
  rw [card_range] at hl
  have hm := read_count (packed t).bitIndices (by
    intro i h
    obtain ⟨p,_,rfl⟩ := (packed_iff t ht i).mp (Nat.mem_bitIndices.mp h)
    exact dvd_mul_right _ _)
  rw [Nat.sum_map_two_pow_bitIndices, hc] at hm
  exact Eq.trans hm (Nat.mod_eq_of_lt (by omega : (gen t).card < 8191))

private lemma eval_delta (t : ℕ) (ht : t ≤ 20) : b (t+1) = delta t := by
  rw [delta, result ht, result (by omega : t-1 ≤ 20), b, Nat.add_sub_cancel,
    show t+1-2=t-1 by omega]

/- The initial rows agree below the cutoff, including all four
entries in the exceptional prefix of row 3. -/
set_option maxRecDepth 4096 in
private theorem agree (n j : ℕ) (hn : n < 4)
    (hj : j < (if n = 3 then 4 else (2^n+2)/3)) : row n j = row (n+1) j := by
  have h (k i : ℕ) (hk : k < 4) (hi : i < (if k = 3 then 4 else (2^k+2)/3)) :
      i ≤ 3 ∧ 2^k+i ≤ 20 ∧ 2^(k+1)+i ≤ 20 := by
    interval_cases k <;> norm_num at hi ⊢ <;> omega
  obtain ⟨hj',h₁,h₂⟩ := h n j hn hj
  rw [row,row,Nat.add_right_comm (2^n) 1 j,Nat.add_right_comm (2^(n+1)) 1 j,
    eval_delta _ h₁,eval_delta _ h₂]
  have v : ∀ k ∈ range 4, ∀ i ∈ range 4, i < (if k = 3 then 4 else (2^k+2)/3) →
      delta (2^k+i) = delta (2^(k+1)+i) := by decide +kernel
  exact v n (mem_range.mpr hn) j (mem_range.mpr (by omega)) hj

end SmallKnight

open SmallKnight

theorem OMA.solution : OMA.R_oeis_a322051_R1_H2_R1.H4 := by
  refine ⟨agree,?_,?_⟩
  · change b (16+1) = 1
    rw [eval_delta 16 (by decide)]
    decide +kernel
  rw [eval_delta 3 (by decide), eval_delta 5 (by decide), eval_delta 6 (by decide),
    eval_delta 10 (by decide), eval_delta 12 (by decide), eval_delta 20 (by decide)]
  exact sample
