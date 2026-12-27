import OMAReductions.R_extremal_square_free_four_letters_R1
-- Credit: @qtyan0721

/-!
# Finite tests for the density step of extremal-square-free-four-letters
Credit: @qtyan0721 (AI-assisted).

H1 is a test of a prefix of length 46. The set T, the last gap B and the
threshold B+q may all depend on the prefix. Each mismatch has to be visible.
H2 asks about a factor of exactly 1721 letters. Starting at gap 797, some
initial segment of 1 to 128 gaps has at least 13 short-safe pairs per 50
gaps, counting squares up to half-length 399. Length is chosen afresh at
each step. Only these central gaps are counted, so no boundary truncation
can invalidate a counted pair.

We use the long-square bound of @nlhoahiep in R1. We pay for all remaining
possible failures and retain an actual positive density for long words.
A larger final cutoff then also works on the finite range.
Both finite tests are hypotheses here.
-/

namespace OMA.R_extremal_square_free_four_letters_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get tail)

def H1 : Prop :=
  ∀ x : List (Fin 4), SquareFree x → x.length = 46 →
    ∃ B q : ℕ, B ≤ 22 ∧ 1 ≤ q ∧ B + q ≤ 47 ∧
    ∃ T : Finset (ℕ × Fin 4), T.Nonempty ∧ 7994 ≤ 2 ^ T.card * q + 2 * B ∧
      ∀ p ∈ T, p.1 ≤ B ∧
        ∀ i l : ℕ, 1 ≤ l → l < B + q → i ≤ p.1 → p.1 < i + 2*l →
          ∃ t : ℕ, t < l ∧ i+l+t ≤ 46 ∧
            (x.take p.1 ++ p.2 :: x.drop p.1)[i+t]? ≠
            (x.take p.1 ++ p.2 :: x.drop p.1)[i+l+t]?

def H2 : Prop :=
  ∀ x : List (Fin 4), SquareFree x → x.length = 1721 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 128 ∧
    ∃ U : Finset (ℕ × Fin 4), 13*k ≤ 50*U.card ∧
      ∀ p ∈ U, 797 ≤ p.1 ∧ p.1 < 797 + k ∧
        ∀ i l : ℕ, 1 ≤ l → l ≤ 399 → i + 2*l ≤ 1722 →
          ¬ ∀ t, t < l → (x.take p.1 ++ p.2 :: x.drop p.1)[i+t]? =
            (x.take p.1 ++ p.2 :: x.drop p.1)[i+l+t]?

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/29abac24ba0ec52506c8bb98e843b314a31199da/proofs/extremal-square-free-four-letters.R1.H2.lean
-- The next three lemmas (exI, dbl and left_end) are by @nlhoahiep, PR 359333.
lemma exI (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (b : ℕ) (c : Fin 4) (hb : b ≤ w.length) (i l : ℕ) (hl : b < l) (hi : i + 2 * l ≤ w.length + 1)
    (h : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?) :
    i ≤ b ∧ (∀ j, i ≤ j → j < b → w[j]? = w[j + l - 1]?) ∧
      (∀ j, b ≤ j → j + 1 < i + l → w[j]? = w[j + l]?) ∧ some c = w[b + l - 1]? := by
  have h' : ∀ j, i ≤ j → j < i + l → (if j < b then w[j]? else if j = b then some c else w[j - 1]?) =
      (if j + l < b then w[j + l]? else if j + l = b then some c else w[j + l - 1]?) := by
    intro j h1 h2
    have := h (j - i) (by omega)
    rwa [ins_get w b c hb, ins_get w b c hb, show i + (j - i) = j by omega,
      show i + l + (j - i) = j + l by omega] at this
  rcases Nat.lt_or_ge b i with h1 | h1
  · refine absurd (fun j hj1 hj2 => ?_) (hsq (i - 1) l (by omega) (by omega))
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    have := h' j hj1 (by omega)
    rwa [if_pos hj2, if_neg (by omega), if_neg (by omega)] at this
  · intro j hj1 hj2
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  · have := h' b h1 (by omega)
    rwa [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)] at this

/-- Numbers `≥ B + q` whose distances to `B` at least double. -/
lemma dbl (B q : ℕ) (E : Finset ℕ) : (∀ x ∈ E, B + q ≤ x) →
    (∀ x ∈ E, ∀ y ∈ E, x < y → 2 * x ≤ y + B) →
    ∀ M, (∀ x ∈ E, x ≤ M) → E.Nonempty → 2 ^ E.card * q + 2 * B ≤ 2 * M := by
  induction E using Finset.induction_on_max with
  | empty => intro _ _ _ _ h; exact absurd h (by simp)
  | insert a s hs ih =>
    intro h1 h2 M hM _
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.card_insert_of_notMem ha]
    have hMa := hM a (Finset.mem_insert_self _ _)
    have h1a := h1 a (Finset.mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp; omega
    · obtain ⟨y, hy, hmax⟩ := s.exists_max_image id hne
      have h3 := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
        (fun x hx z hz => h2 x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz))
        y hmax hne
      have h4 := h2 y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self _ _) (hs y hy)
      have : 2 ^ (s.card + 1) * q = 2 * (2 ^ s.card * q) := by ring
      omega

/-- If `|T|` insertions at the gaps `0, …, B` complete squares of half-length `≥ B + q`, then `w`
is exponentially long. -/
lemma left_end (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (B q : ℕ) (hq : 1 ≤ q) (T : Finset (ℕ × Fin 4)) (hne : T.Nonempty)
    (hT : ∀ p ∈ T, p.1 ≤ B ∧ p.1 ≤ w.length ∧ ∃ i l, B + q ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?) :
    2 ^ T.card * q + 2 * B ≤ w.length + 1 := by
  classical
  have hT' : ∀ p ∈ T, ∃ i l, p.1 ≤ B ∧ B + q ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧ i ≤ p.1 ∧
      (∀ j, i ≤ j → j < p.1 → w[j]? = w[j + l - 1]?) ∧
      (∀ j, p.1 ≤ j → j + 1 < i + l → w[j]? = w[j + l]?) ∧ some p.2 = w[p.1 + l - 1]? := by
    intro p hp
    obtain ⟨h1, h2, i, l, h3, h4, h5⟩ := hT p hp
    exact ⟨i, l, h1, h3, h4, exI w hsq p.1 p.2 h2 i l (by omega) h4 h5⟩
  choose! I F hF using hT'
  have hlt : ∀ x ∈ T, ∀ y ∈ T, F x = F y → ¬ x.1 < y.1 := by
    intro x hx y hy hxy hlt
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hF x hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hF y hy
    rw [← hxy] at b2 b3 b5 b6 b7
    rcases Nat.lt_or_ge (I y) y.1 with h | h
    · have e1 := b5 (y.1 - 1) (by omega) (by omega)
      have e2 := a6 (y.1 - 1) (by omega) (by omega)
      refine hsq (y.1 - 1 + F x - 1) 1 le_rfl (by omega) (fun j hj1 hj2 => ?_)
      obtain rfl : j = y.1 - 1 + F x - 1 := by omega
      rw [← e1, e2]
      congr 1
      omega
    · refine hsq (y.1 - 1) (F x) (by omega) (by omega) (fun j hj1 hj2 => ?_)
      rcases Nat.lt_or_ge j y.1 with h9 | h9
      · exact a6 j (by omega) (by omega)
      · exact b6 j h9 (by omega)
  have hinj : Set.InjOn F (T : Set (ℕ × Fin 4)) := by
    intro x hx y hy hxy
    have h1 : x.1 = y.1 := by
      have := hlt x hx y hy hxy
      have := hlt y hy x hx hxy.symm
      omega
    have e1 := (hF x hx).2.2.2.2.2.2
    have e2 := (hF y hy).2.2.2.2.2.2
    rw [← hxy, ← h1, ← e1] at e2
    exact Prod.ext h1 (Option.some.inj e2).symm
  have hsep : ∀ x ∈ T, ∀ y ∈ T, F x < F y → 2 * F x ≤ F y + B := by
    intro x hx y hy hxy
    by_contra hcon
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hF x hx
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hF y hy
    refine hsq (B + F x) (F y - F x) (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := a6 (j - F x) (by omega) (by omega)
    have e2 := b6 (j - F x) (by omega) (by omega)
    rw [show j - F x + F x = j by omega] at e1
    rw [show j - F x + F y = j + (F y - F x) by omega] at e2
    rw [← e1, e2]
  have := dbl B q (T.image F) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact (hF p hp).2.1) (by
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hy
      exact hsep p hp p' hp') ((w.length + 1) / 2) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      have := (hF p hp).2.2.1
      omega) (hne.image F)
  rw [Finset.card_image_of_injOn hinj] at this
  omega


-- End of the three prefix lemmas.

/-- Pointwise form of the square-free hypothesis. -/
lemma noeq {w : List (Fin 4)} (hw : SquareFree w) :
    ∀ i l : ℕ, 1 ≤ l → i + 2*l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]? := by
  intro i l hl hi e
  apply hw i (Finset.mem_range.mpr (by omega)) l
    (Finset.mem_Icc.mpr ⟨hl,by omega⟩) hi
  apply (sq_iff _ _ _).mpr
  intro t ht
  simpa only [show i+t+l = i+l+t by omega] using e (i+t) (by omega) (by omega)

/-- A square in an insertion must meet the inserted symbol. -/
lemma hits {w : List (Fin 4)} (hw : SquareFree w) (b : ℕ) (c : Fin 4)
    (hb : b ≤ w.length) (i l : ℕ) (hl : 1 ≤ l) (hi : i+2*l ≤ w.length+1)
    (h : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i+t]? =
      (w.take b ++ c :: w.drop b)[i+l+t]?) : i ≤ b ∧ b < i+2*l := by
  constructor
  · by_contra hbi
    apply noeq hw (i-1) l hl (by omega)
    intro j hj hj'
    have e := h (j+1-i) (by omega)
    rw [ins_get w b c hb, ins_get w b c hb, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)] at e
    rwa [show i+(j+1-i)-1=j by omega, show i+l+(j+1-i)-1=j+l by omega] at e
  · by_contra hbi
    apply noeq hw i l hl (by omega)
    intro j hj hj'
    have e := h (j-i) (by omega)
    rw [ins_get w b c hb, ins_get w b c hb, if_pos (by omega), if_pos (by omega)] at e
    rwa [show i+(j-i)=j by omega, show i+l+(j-i)=j+l by omega] at e

lemma factor_sf {w : List (Fin 4)} (hw : SquareFree w)
    (s d : ℕ) (hd : s+d ≤ w.length) : SquareFree ((w.drop s).take d) := by
  intro i _ l hl hi e
  have hl' := (Finset.mem_Icc.mp hl).1
  have len : ((w.drop s).take d).length = d := by
    simp only [List.length_take, List.length_drop]; omega
  apply noeq hw (s+i) l hl' (by omega)
  intro j hj hj'
  have h := (sq_iff _ _ _).mp e (j-(s+i)) (by omega)
  simp only [List.getElem?_take, List.getElem?_drop, if_pos (show i+(j-(s+i)) < d by omega),
    if_pos (show i+l+(j-(s+i)) < d by omega), show s+(i+(j-(s+i))) = j by omega,
    show s+(i+l+(j-(s+i))) = j+l by omega] at h
  exact h

lemma factor_ins (w : List (Fin 4)) (s d b : ℕ) (c : Fin 4)
    (hd : s+d ≤ w.length) (hb : b ≤ d) (j : ℕ) (hj : j ≤ d) :
    let x := (w.drop s).take d
    (x.take b ++ c :: x.drop b)[j]? =
      (w.take (s+b) ++ c :: w.drop (s+b))[s+j]? := by
  dsimp only
  have hlen : ((w.drop s).take d).length = d := by
    simp only [List.length_take, List.length_drop]; omega
  rw [ins_get _ _ _ (by omega), ins_get w _ _ (by omega)]
  rcases Nat.lt_trichotomy j b with h|h|h
  · rw [if_pos h, if_pos (by omega), List.getElem?_take, if_pos (by omega), List.getElem?_drop]
  · subst j
    simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.getElem?_take, if_pos (by omega), List.getElem?_drop, show s+(j-1)=s+j-1 by omega]

lemma failed (w : List (Fin 4)) (b : ℕ) (c : Fin 4)
    (h : ¬ SquareFree (w.take b ++ c :: w.drop b)) :
    ∃ i l : ℕ, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t, t < l →
      (w.take b ++ c :: w.drop b)[i+t]? = (w.take b ++ c :: w.drop b)[i+l+t]? := by
  by_contra hn
  apply h
  intro i _ l hl hi e
  have hlen : (w.take b ++ c :: w.drop b).length = w.length+1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  exact hn ⟨i,l,(Finset.mem_Icc.mp hl).1,by omega,(sq_iff _ _ _).mp e⟩

lemma prefix_case (h₁ : H1) (w : List (Fin 4)) (hw : SquareFree w)
    (hlo : 46 ≤ w.length) (hhi : w.length < 7993) :
    ∃ b : ℕ, ∃ c : Fin 4, b ≤ 22 ∧ SquareFree (w.take b ++ c :: w.drop b) := by
  let x := (w.drop 0).take 46
  have hx : x.length = 46 := by simp [x, hlo]
  obtain ⟨B,q,hB,hq,_,T,hne,ht,hT⟩ := h₁ x (factor_sf hw 0 46 (by omega)) hx
  by_contra hn
  have key := left_end w (noeq hw) B q hq T hne (by
    rintro ⟨b,c⟩ hp
    obtain ⟨h1,h2⟩ := hT _ hp
    change b ≤ B at h1
    obtain ⟨i,l,hl,hi,e⟩ := failed w b c (fun hs => hn ⟨b,c,by omega,hs⟩)
    refine ⟨h1, show b ≤ w.length by omega,i,l,?_,hi,e⟩
    by_contra hlq
    obtain ⟨hi1,hi2⟩ := hits hw b c (by omega) i l hl hi e
    obtain ⟨t,ht',ht1,ht2⟩ := h2 i l hl (by omega) hi1 hi2
    apply ht2
    rw [factor_ins w 0 46 b c (by omega) (by omega) (i+t) (by omega),
        factor_ins w 0 46 b c (by omega) (by omega) (i+l+t) ht1]
    simpa using e t ht')
  omega

/-- Transfer one locally safe insertion. A short square containing the
new letter has no more than 797 old letters on either side. -/
lemma move_safe (w : List (Fin 4)) (hw : SquareFree w) (s : ℕ)
    (hd : s+1721 ≤ w.length) (b : ℕ) (c : Fin 4)
    (hb : 797 ≤ b) (hb' : b < 797+128)
    (hs : let x := (w.drop s).take 1721
          ∀ i l : ℕ, 1 ≤ l → l ≤ 399 → i+2*l ≤ 1722 →
            ¬ ∀ t, t < l → (x.take b ++ c :: x.drop b)[i+t]? =
              (x.take b ++ c :: x.drop b)[i+l+t]?) :
    ∀ i l : ℕ, 1 ≤ l → l ≤ 399 → i+2*l ≤ w.length+1 →
      ¬ ∀ t, t < l → (w.take (s+b) ++ c :: w.drop (s+b))[i+t]? =
        (w.take (s+b) ++ c :: w.drop (s+b))[i+l+t]? := by
  intro i l hl hl' hi e
  obtain ⟨ha,hb2⟩ := hits hw (s+b) c (by omega) i l hl hi e
  have hstart : s ≤ i := by omega
  apply hs (i-s) l hl hl' (by omega)
  intro t ht
  rw [factor_ins w s 1721 b c hd (by omega) (i-s+t) (by omega),
      factor_ins w s 1721 b c hd (by omega) (i-s+l+t) (by omega),
      show s+(i-s+t) = i+t by omega, show s+(i-s+l+t) = i+l+t by omega]
  exact e t ht

lemma add_counts (n s k a b c z : ℕ) (hx : 13*k ≤ 50*a)
    (hy : a+b ≤ c) (hz : 13*n ≤ 50*b + 13*(s+k+z)) :
    13*n ≤ 50*c + 13*(s+z) := by omega

/-- Variable length tiling, stated for an arbitrary finite set of pairs. -/
lemma accumulate (S : Finset (ℕ × Fin 4)) (n : ℕ)
    (step : ∀ s : ℕ, s+1721 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 128 ∧
      ∃ A : Finset (ℕ × Fin 4), 13*k ≤ 50*A.card ∧
        ∀ p ∈ A, p ∈ S ∧ s+797 ≤ p.1 ∧ p.1 < s+k+797) :
    13*n ≤ 50*S.card + 13*1720 := by
  have aux : ∀ r s : ℕ, n ≤ r+s →
      13*n ≤ 50*(S.filter (fun p => s+797 ≤ p.1)).card + 13*(s+1720) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro s hrs
      by_cases hn : s+1721 ≤ n
      · obtain ⟨k,hk,hk',A,hc,hA⟩ := step s hn
        have recu := ih (r-k) (by omega) (s+k) (by omega)
        let R := S.filter (fun p => s+k+797 ≤ p.1)
        have hj : Disjoint A R := by
          refine Finset.disjoint_left.mpr ?_
          intro p hp hr
          exact (not_le.mpr (hA p hp).2.2) (Finset.mem_filter.mp hr).2
        have hu : A ∪ R ⊆ S.filter (fun p => s+797 ≤ p.1) := by
          intro p hp
          apply Finset.mem_filter.mpr
          rcases Finset.mem_union.mp hp with h|h
          · exact ⟨(hA p h).1,(hA p h).2.1⟩
          · obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
            exact ⟨h1,by omega⟩
        have hb := Finset.card_le_card hu
        rw [Finset.card_union_of_disjoint hj] at hb
        exact add_counts n s k A.card R.card _ 1720 hc hb recu
      · omega
  have ha := aux n 0 (by omega)
  have hb := Finset.card_filter_le S (fun p : ℕ × Fin 4 => 0+797 ≤ p.1)
  omega

lemma many (h₂ : H2) (w : List (Fin 4)) (hw : SquareFree w) (hn : 7993 ≤ w.length) :
    ∃ G : Finset (ℕ × Fin 4), w.length < 10000*G.card ∧
      ∀ p ∈ G, p.1 ≤ w.length ∧ SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  classical
  let S := ((Finset.range (w.length+1)) ×ˢ (Finset.univ : Finset (Fin 4))).filter
    (fun p => ∀ i l : ℕ, 1 ≤ l → l ≤ 399 → i+2*l ≤ w.length+1 →
      ¬ ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?)
  have hS : 13*w.length ≤ 50*S.card + 13*1720 := by
    apply accumulate
    intro s hs
    let x := (w.drop s).take 1721
    have hx : x.length = 1721 := by
      dsimp only [x]; simp only [List.length_take, List.length_drop]; omega
    obtain ⟨k,hk,hk',U,hu,hU⟩ := h₂ x (factor_sf hw s _ hs) hx
    let f : ℕ × Fin 4 → ℕ × Fin 4 := fun p => (s+p.1,p.2)
    refine ⟨k,hk,hk',U.image f,?_,?_⟩
    · have inj : Function.Injective f := by
        rintro ⟨i,c⟩ ⟨j,d⟩ e
        simpa [f] using e
      rwa [Finset.card_image_of_injective _ inj]
    · intro p hp
      obtain ⟨⟨b,c⟩,hb,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hb1,hb2,hb3⟩ := hU _ hb
      change 797 ≤ b at hb1
      change b < 797+k at hb2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩,?_⟩,?_,?_⟩
      · change s+b < w.length+1
        omega
      · exact move_safe w hw s hs b c hb1 (by omega) hb3
      · change s+797 ≤ s+b
        omega
      · change s+b < s+k+797
        omega
  let T := S.filter (fun p => ¬ SquareFree (w.take p.1 ++ p.2 :: w.drop p.1))
  have dom : ∀ p ∈ S, p.1 ≤ w.length := by
    intro p hp
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
  have hT : 400*T.card ≤ 80*w.length := by
    apply tail w (noeq hw) _ (by decide)
    intro p hp
    obtain ⟨hpS,hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,l,hl,hi,e⟩ := failed w p.1 p.2 hbad
    refine ⟨dom p hpS,i,l,?_,hi,e⟩
    by_contra hc
    exact (Finset.mem_filter.mp hpS).2 i l hl (by omega) hi e
  refine ⟨S \ T,?_,?_⟩
  · have ht : T ⊆ S := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset ht]
    omega
  · intro p hp
    obtain ⟨hpS,hpT⟩ := Finset.mem_sdiff.mp hp
    exact ⟨dom p hpS, Classical.byContradiction (fun h => hpT (Finset.mem_filter.mpr ⟨hpS,h⟩))⟩

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R1.H1 := by
  classical
  intro h₁ h₂
  refine ⟨799999,?_⟩
  intro w hw hlo
  obtain ⟨G,hG,hvalid⟩ : ∃ G : Finset (ℕ × Fin 4), w.length < 10000*G.card ∧
      ∀ p ∈ G, p.1 ≤ w.length ∧ SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
    by_cases h : 7993 ≤ w.length
    · exact many h₂ w hw h
    · obtain ⟨b,c,hb,hc⟩ := prefix_case h₁ w hw (by omega) (by omega)
      refine ⟨{(b,c)},by rw [Finset.card_singleton]; omega,?_⟩
      intro p hp
      obtain rfl := Finset.mem_singleton.mp hp
      exact ⟨show b ≤ w.length by omega,hc⟩
  refine lt_of_lt_of_le (b := (799999+1)*G.card) (by omega)
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hb,hf⟩ := hvalid p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_univ _⟩,?_⟩
  intro i l hl _ hi
  have hlen : (w.take p.1 ++ p.2 :: w.drop p.1).length = w.length+1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  exact hf i (Finset.mem_range.mpr (by omega)) l (Finset.mem_Icc.mpr ⟨hl,by omega⟩) (by omega)

end OMA.R_extremal_square_free_four_letters_R1_H1_R1
