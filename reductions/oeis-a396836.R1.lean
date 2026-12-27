import OMAStatements.S_oeis_a396836
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Fintype.Pigeonhole

namespace OMA.R_oeis_a396836_R1
open OMA.S_oeis_a396836

private def Prior (a : ℕ → ℕ) (n i : ℕ) : Prop :=
  ∃ j < n, ZeroAt (bitOffset a j) (a j) i

private def Safe (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i, Prior a n i → ∀ j, Prior a n j → ¬ KnightMove (position i) (position j)

private theorem offset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) :
    bitOffset a n = bitOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitOffset, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j) :
    Eligible a n v ↔ Eligible b n v := by
  have hp : ∀ i, Prior a n i ↔ Prior b n i := by
    intro i
    unfold Prior
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [offset_congr (n := j) (fun k hk => h k (by omega)), h j hj]
  change (0 < v ∧ _ ∧ ∀ i, Prior a n i ∨ ZeroAt (bitOffset a n) v i →
    ∀ j, Prior a n j ∨ ZeroAt (bitOffset a n) v j → _) ↔
    (0 < v ∧ _ ∧ ∀ i, Prior b n i ∨ ZeroAt (bitOffset b n) v i →
    ∀ j, Prior b n j ∨ ZeroAt (bitOffset b n) v j → _)
  simp only [hp, offset_congr h]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]

private theorem no_mersenne_zero {e : ℕ} (he : 0 < e) (s i : ℕ) :
    ¬ ZeroAt s (2^e - 1) i := by
  rintro ⟨k, hk, _, hb⟩
  have hp : 1 < 2^e := Nat.one_lt_two_pow (by omega)
  have hl : (2^e-1).log2 < e := (Nat.log2_lt (by omega)).2 (by omega)
  unfold bitLength at *
  rw [Nat.testBit_two_pow_sub_one] at hb
  simp at hb
  omega

private theorem exists_eligible {a : ℕ → ℕ} {n : ℕ} (h : Safe a n) :
    ∃ v, Eligible a n v := by
  let m := (Finset.range n).sup a
  have hbig : m < 2^(m+2)-1 := by
    have hpow := Nat.lt_two_pow_self (n := m+2)
    omega
  refine ⟨2^(m+2)-1, by omega, ?_, ?_⟩
  · intro j hj
    have := Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
    change a j ≤ m at this
    omega
  · intro i hi j hj
    exact h i (hi.resolve_right (no_mersenne_zero (e := m+2) (by omega) _ _))
      j (hj.resolve_right (no_mersenne_zero (e := m+2) (by omega) _ _))

private theorem prior_succ (a : ℕ → ℕ) (n i : ℕ) :
    Prior a (n+1) i ↔ Prior a n i ∨ ZeroAt (bitOffset a n) (a n) i := by
  constructor
  · rintro ⟨j,hj,hz⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact Or.inl ⟨j,h,hz⟩
    · exact Or.inr hz
  · rintro (⟨j,hj,hz⟩ | hz)
    · exact ⟨j,by omega,hz⟩
    · exact ⟨n,by omega,hz⟩

private noncomputable def pick (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ v, Eligible a n v then Nat.find h else 1

private noncomputable def history : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n+1 => Function.update (history n) n (pick (history n) n)

private noncomputable def greedy (n : ℕ) := history (n+1) n

private theorem history_eq {j n : ℕ} (h : j < n) : history n j = greedy j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hj | rfl
    · rw [history, Function.update_of_ne (by omega : j ≠ n), ih hj]
    · rfl

theorem greedy_least (n : ℕ) :
    IsLeast {v | Eligible greedy n v} (greedy n) := by
  have step : ∀ n, Safe greedy n → IsLeast {v | Eligible greedy n v} (greedy n) := by
    intro j hs
    have hc := fun v => eligible_congr (v := v) (a := history j) (b := greedy)
      (n := j) (fun _ hj => history_eq hj)
    obtain ⟨v,hv⟩ := exists_eligible hs
    have hex := Exists.intro v ((hc v).2 hv)
    classical
    have heq : greedy j = Nat.find hex := by simp [greedy,history,pick,hex]
    rw [heq]
    exact ⟨(hc _).1 (Nat.find_spec hex),fun w hw => Nat.find_min' hex ((hc w).2 hw)⟩
  apply step
  induction n with
  | zero => rintro i ⟨j,hj,_⟩; omega
  | succ n ih =>
    intro i hi j hj
    exact (step n ih).1.2.2 i ((prior_succ ..).1 hi) j ((prior_succ ..).1 hj)

theorem greedy_zero : greedy 0 = 1 := by
  have h := greedy_least 0
  have he : Eligible greedy 0 1 := by
    refine ⟨by decide, by simp, ?_⟩
    intro i hi
    rcases hi with ⟨j,hj,_⟩ | hz
    · omega
    · exact False.elim (no_mersenne_zero (e := 1) (by decide) _ _ hz)
  have := h.2 he
  have := h.1.1
  omega

theorem exists_unique_greedy : ∃! a : ℕ → ℕ,
    a 0 = 1 ∧ ∀ n : ℕ, IsLeast {v | Eligible a n v} (a n) := by
  refine ⟨greedy,⟨greedy_zero,greedy_least⟩,?_⟩
  intro a ha
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := fun v => eligible_congr (v := v) ih
    exact le_antisymm ((ha.2 n).2 ((hc _).2 (greedy_least n).1))
      ((greedy_least n).2 ((hc _).1 (ha.2 n).1))

/-- Every zero of a shorter positive word is among the trailing zeros of a power of two. -/
theorem zero_subset_power {v k : ℕ} (hv : 0 < v) (hlt : v < 2^k) (s i : ℕ) :
    ZeroAt s v i → ZeroAt s (2^k) i := by
  rintro ⟨j,hj,hi,hb⟩
  have hlog := (Nat.log2_lt (by omega : v ≠ 0)).2 hlt
  have hjpos : j ≠ 0 := by
    rintro rfl
    simp [bitLength, Nat.testBit_log2 (by omega : v ≠ 0)] at hb
  refine ⟨j, ?_, hi, ?_⟩
  · simp only [bitLength, Nat.log2_two_pow] at *
    omega
  · simp only [bitLength, Nat.log2_two_pow, Nat.testBit_two_pow, decide_eq_false_iff_not]
    unfold bitLength at hj
    omega

/-- A power of two marks a completed initial interval of positive integers. -/
theorem prefix_before_power {a : ℕ → ℕ} {n k v : ℕ}
    (h : IsLeast {x | Eligible a n x} (2^k)) (hv : 0 < v) (hlt : v < 2^k) :
    ∃ j < n, a j = v := by
  by_contra! hmiss
  have he : Eligible a n v := by
    refine ⟨hv,hmiss,?_⟩
    intro i hi j hj
    exact h.1.2.2 i (hi.imp_right (zero_subset_power hv hlt _ _))
      j (hj.imp_right (zero_subset_power hv hlt _ _))
  exact (Nat.not_le_of_gt hlt) (h.2 he)

theorem greedy_injective : Function.Injective greedy := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((greedy_least j).1.2.1 i h hij)
  · exact h
  · exact False.elim ((greedy_least i).1.2.1 j h hij.symm)

/-- Every all-ones word is used among the first v positive terms. -/
theorem mersenne_deadline {e : ℕ} (he : 0 < e) :
    ∃ j < 2^e-1, greedy j = 2^e-1 := by
  let v := 2^e-1
  have hv : 0 < v := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  by_contra! h
  have bounds (j : Fin v) : greedy j < v := by
    have hin := (greedy_least j).1
    have hg : Eligible greedy j v := by
      refine ⟨hv,fun t ht => h t (lt_trans ht j.isLt),?_⟩
      intro i hi z hz
      exact hin.2.2 i (Or.inl (hi.resolve_right (no_mersenne_zero he _ _)))
        z (Or.inl (hz.resolve_right (no_mersenne_zero he _ _)))
    exact lt_of_le_of_ne ((greedy_least j).2 hg) (h j j.isLt)
  let f (j : Fin v) : Fin (v-1) := ⟨greedy j - 1, by
    have := bounds j
    have := (greedy_least j).1.1
    omega⟩
  obtain ⟨i,j,hn,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  apply hn
  apply Fin.ext
  apply greedy_injective
  have hval := congrArg Fin.val heq
  change greedy i - 1 = greedy j - 1 at hval
  have := (greedy_least i).1.1
  have := (greedy_least j).1.1
  omega

/-- Removing the last binary digit of a selected word gives an earlier term. -/
theorem parent_occurs {n w : ℕ} (hw : greedy n = w) (h : 1 < w) :
    ∃ j < n, greedy j = w / 2 := by
  have hp : 0 < w/2 := by omega
  have hl : w.log2 = (w/2).log2 + 1 := by
    have ht := Nat.log2_eq_succ_log2_shiftRight (n := w) (by
      rw [Nat.shiftRight_eq_div_pow]; simpa using hp.ne')
    simpa [Nat.shiftRight_eq_div_pow] using ht
  have hz (s i : ℕ) : ZeroAt s (w/2) i → ZeroAt s w i := by
    rintro ⟨k,hk,hi,hb⟩
    simp only [bitLength] at hk hb
    refine ⟨k,by simp only [bitLength,hl]; omega,hi,?_⟩
    change (w / 2^1).testBit _ = false at hb
    rw [Nat.testBit_div_two_pow] at hb
    have heq : bitLength w - 1 - k = ((w/2).log2+1-1-k)+1 := by
      unfold bitLength
      omega
    rwa [heq]
  by_contra! hmiss
  have orig := (greedy_least n).1
  rw [hw] at orig
  have elig : Eligible greedy n (w/2) := by
    refine ⟨hp,hmiss,?_⟩
    intro i hi j hj
    exact orig.2.2 i (hi.imp_right (hz _ _)) j (hj.imp_right (hz _ _))
  have := (greedy_least n).2 elig
  omega

/-- Does the output contain positive multiples of every power of two? -/
def H1 : Prop := ∀ a : ℕ → ℕ, (∀ n, IsLeast {v | Eligible a n v} (a n)) →
  ∀ k : ℕ, ∃ n m : ℕ, 0 < m ∧ a n = m * 2^k

/-- At each scale, a represented odd cofactor greater than one can be lowered. -/
def H2 : Prop := ∀ a : ℕ → ℕ, (∀ n, IsLeast {v | Eligible a n v} (a n)) →
  ∀ k m : ℕ, Odd m → 1 < m → (∃ n, a n = m * 2^k) →
  ∃ d : ℕ, 0 < d ∧ d < m ∧ ∃ j, a j = d * 2^k

theorem power_occurs (h₁ : H1) (h₂ : H2) (k : ℕ) : ∃ n, greedy n = 2^k := by
  classical
  let P := fun m : ℕ => 0 < m ∧ ∃ n, greedy n = m * 2^k
  obtain ⟨n,m,hm,hn⟩ := h₁ greedy greedy_least k
  have hex : ∃ d, P d := ⟨m,hm,n,hn⟩
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  obtain ⟨hdpos,j,hj⟩ := hd
  by_cases hdone : d = 1
  · exact ⟨j,by simpa [hdone] using hj⟩
  have hlarge : 1 < d := by omega
  have smaller : ∃ c < d, P c := by
    rcases Nat.even_or_odd d with ⟨b,hb⟩ | ho
    · have hbp : 0 < b := by omega
      have hmul : d * 2^k = b * 2^k + b * 2^k := by rw [hb, Nat.add_mul]
      have hbig : 1 < d * 2^k := by
        have : 0 < b * 2^k := Nat.mul_pos hbp (Nat.two_pow_pos _)
        omega
      obtain ⟨z,_,hz⟩ := parent_occurs hj hbig
      exact ⟨b,by omega,hbp,z,by rw [hz,hmul]; omega⟩
    · obtain ⟨c,hc,hcd,j',hj'⟩ := h₂ greedy greedy_least k d ho hlarge ⟨j,hj⟩
      exact ⟨c,hcd,hc,j',hj'⟩
  obtain ⟨c,hc,hP⟩ := smaller
  exact False.elim ((Nat.find_min hex hc) hP)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396836.main := by
  intro h₁ h₂
  refine ⟨greedy,greedy_zero,fun n _ => greedy_least n,?_⟩
  intro v hv
  obtain ⟨n,hn⟩ := power_occurs h₁ h₂ v
  obtain ⟨j,_,hj⟩ := prefix_before_power (hn ▸ greedy_least n) hv Nat.lt_two_pow_self
  exact ⟨j,hj⟩

end OMA.R_oeis_a396836_R1
