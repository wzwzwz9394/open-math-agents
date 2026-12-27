import OMAReductions.R_oeis_a304525_R1_H1_R1
import Mathlib

-- Reduction oeis-a304525.R1.H1.R1.H1.R1 of step oeis-a304525.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

/- Source for edge envelopes: joaotiagojose, A304525 desk note 3177055.
An envelope U xy records vertices that can see some label of xy. Fix
these sets before the weights. A label is a symmetric collection M of
ordered edges whose endpoints all lie in the envelope of every member.
The triangle condition forces such collections to be matchings.

H2 only asks for ONE such matching for each assignment of bounded
integer exponents. The two directions below prove this test equivalent
to the assigned hypothesis. The proved H1 uses multiplicative weights:
halving on the chosen edges cuts total weight by a factor of at least
two every 2K rounds. Thus even a cover of arbitrarily large multiplicity
can be replaced by one of logarithmic multiplicity at a factor four in
cost per unit. No single-cover rounding assumption is made. -/

namespace OMA.R_oeis_a304525_R1_H1_R1_H1_R1
open Finset


lemma palette_decay (K : ℕ) (hk : 0 < K) :
    (1 - 1 / (2 * (K : ℝ))) ^ (2*K) ≤ (1/2 : ℝ) := by
  let t := 1 / (2 * (K : ℝ))
  have hK : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    unfold t
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hplus : (2 : ℝ) ≤ (1 + t)^(2*K) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ t) (2*K))
    push_cast
    unfold t
    field_simp
    norm_num
  have hprod : (2 : ℝ) * (1 - t)^(2*K) ≤ 1 := by
    calc
      _ ≤ (1 + t)^(2*K) * (1 - t)^(2*K) :=
        mul_le_mul_of_nonneg_right hplus (pow_nonneg (sub_nonneg.mpr ht') _)
      _ = ((1 + t) * (1 - t))^(2*K) := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (sub_nonneg.mpr ht')) (by nlinarith)
  change (1 - t)^(2*K) ≤ (1/2 : ℝ)
  linarith

lemma palette_threshold (K q c d : ℕ) (hk : 0 < K) (hd : d < 2^q)
    (hc : (1/2 : ℝ)^c ≤ (1 - 1 / (2 * (K : ℝ))) ^ (4*K*q) * (d : ℝ)) :
    q ≤ c := by
  have hsmall : (1/2 : ℝ)^q * (d : ℝ) < 1 := by
    calc
      _ < (1/2 : ℝ)^q * 2^q := mul_lt_mul_of_pos_left (by exact_mod_cast hd) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hlt : (1/2 : ℝ)^c < (1/2 : ℝ)^q := by
    refine lt_of_le_of_lt hc ?_
    rw [show 4*K*q = 2*K*(q+q) by ring, pow_mul]
    calc
      _ ≤ (1/2 : ℝ)^(q+q) * (d : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by rw [mul_comm 2 K, pow_mul]; positivity)
          (palette_decay K hk) _
      _ < (1/2 : ℝ)^q := by
        rw [pow_add, mul_assoc]
        exact mul_lt_of_lt_one_right (by positivity) hsmall
  by_contra! h
  exact (not_le_of_gt hlt) (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le)


lemma palette_average {X : Type} [DecidableEq X] (S : Finset X) (m q K : ℕ)
    (hq : 0 < q) (hm : m ≤ K*q) (L : Fin m → Finset X)
    (hc : ∀ x ∈ S, q ≤ (univ.filter fun i => x ∈ L i).card)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hS : S.Nonempty) :
    ∃ i, (∑ x ∈ S, w x) ≤ (K : ℝ) * ∑ x ∈ S, if x ∈ L i then w x else 0 := by
  have mpos : 0 < m := by
    obtain ⟨x,hx⟩ := hS
    have h := (hc x hx).trans (card_filter_le _ _)
    simpa using hq.trans_le h
  let f (i : Fin m) := ∑ x ∈ S, if x ∈ L i then w x else 0
  obtain ⟨i, _, hmax⟩ := exists_max_image (univ : Finset (Fin m)) f
    ⟨⟨0,mpos⟩, mem_univ _⟩
  have hi : 0 ≤ f i := by
    refine sum_nonneg fun x _ => ?_
    split
    · exact hw x
    · exact le_rfl
  refine ⟨i, (mul_le_mul_iff_right₀ (show (0:ℝ) < q by exact_mod_cast hq)).mp ?_⟩
  calc
    (q:ℝ) * ∑ x ∈ S, w x ≤ ∑ i : Fin m, f i := by
      unfold f
      rw [mul_sum, sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc x hx) (hw x)
    _ ≤ ∑ _j : Fin m, f i := sum_le_sum hmax
    _ = (m:ℝ) * f i := by simp
    _ ≤ ((K:ℝ) * q) * f i := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hi
    _ = (q:ℝ) * ((K:ℝ) * f i) := by ring


lemma palette_step {X : Type} [DecidableEq X] {t : ℕ}
    (L : Fin t → Finset X) (M : Finset X) (x : X) :
    (univ.filter fun i : Fin (t+1) => x ∈ (Fin.cons M L : Fin (t+1) → Finset X) i).card =
    (univ.filter fun i => x ∈ L i).card + if x ∈ M then 1 else 0 := by
  have cnt {k : ℕ} (f : Fin k → Finset X) :
      (univ.filter fun i => x ∈ f i).card =
      ∑ i : Fin k, if x ∈ f i then (1:ℕ) else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [cnt, cnt L, Fin.sum_univ_succ]
  simp [add_comm]

/-- Fractional covering from a single set test. Only finitely many different
weight assignments on the ground set have to be tested. -/
def H1 : Prop :=
  ∀ (X : Type) [DecidableEq X] (S : Finset X) (A : Set (Finset X)) (K q : ℕ),
    0 < K → S.card < 2^q →
    (∀ c : X → ℕ, (∀ x, c x ≤ 4*K*q) → ∃ M ∈ A,
      (∑ x ∈ S, (1/2 : ℝ)^(c x)) ≤ (K : ℝ) *
        ∑ x ∈ S, if x ∈ M then (1/2 : ℝ)^(c x) else 0) →
    ∃ L : Fin (4*K*q) → Finset X, (∀ i, L i ∈ A) ∧
      ∀ x ∈ S, q ≤ (univ.filter fun i => x ∈ L i).card

lemma halving : H1 := by
  intro X inst S A K q hk hd h
  let r : ℝ := 1 - 1 / (2 * (K : ℝ))
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hr : 0 ≤ r := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have run (t : ℕ) (ht : t ≤ 4*K*q) :
      ∃ L : Fin t → Finset X, (∀ i, L i ∈ A) ∧
      (∑ x ∈ S, (1/2 : ℝ)^(univ.filter fun i => x ∈ L i).card) ≤ r^t * S.card := by
    induction t with
    | zero =>
        refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
        simp
    | succ t ih =>
        obtain ⟨L,hL,hB⟩ := ih (by omega)
        let c (x : X) := (univ.filter fun i => x ∈ L i).card
        have hc (x : X) : c x ≤ 4*K*q := by
          have hc' : c x ≤ t := by simpa [c] using
            (card_filter_le (s := (univ : Finset (Fin t))) (fun i => x ∈ L i))
          omega
        obtain ⟨M,hM,hW⟩ := h c hc
        refine ⟨Fin.cons M L, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hM
          · simpa using hL j
        let w (x : X) := (1/2 : ℝ) ^ (c x)
        change (∑ x ∈ S, w x) ≤ r^t * S.card at hB
        change (∑ x ∈ S, w x) ≤ (K : ℝ) * ∑ x ∈ S, if x ∈ M then w x else 0 at hW
        rw [pow_succ',mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hr)
        calc
          _ = (∑ x ∈ S, w x) - (1/2 : ℝ) * ∑ x ∈ S, if x ∈ M then w x else 0 := by
            rw [mul_sum, ← sum_sub_distrib]
            apply sum_congr rfl
            intro x _
            rw [palette_step, pow_add]
            change w x * _ = _
            by_cases hx : x ∈ M
            · simp [hx]; ring
            · simp [hx]
          _ ≤ _ := by
            unfold r
            rw [sub_mul,one_mul]
            apply sub_le_sub_left
            rw [div_mul_eq_mul_div]
            apply (div_le_iff₀ (by positivity)).mpr
            linarith
  obtain ⟨L,hL,hB⟩ := run _ le_rfl
  refine ⟨L,hL,?_⟩
  intro x hx
  apply palette_threshold K q _ S.card hk hd
  exact le_trans (single_le_sum (f := fun y => (1/2 : ℝ)^(univ.filter fun i => y ∈ L i).card)
    (fun _ _ => by positivity) hx) hB


/-- For a fixed C and n this is a finite test. Each exponent is at most
4 C n times the bit length of n². -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    let S := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
    let K := C*n
    ∃ U : Fin n → Fin n → Set (Fin n),
      (∀ x y, U x y = U y x) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → z ∉ U x y ∨ y ∉ U x z) ∧
      ∀ c : Fin n × Fin n → ℕ, (∀ e, c e ≤ 4*K*(Nat.log 2 (n*n)+1)) →
        ∃ M : Finset (Fin n × Fin n), M ⊆ S ∧
          (∀ x y, (x,y) ∈ M ↔ (y,x) ∈ M) ∧
          (∀ x y z w, (x,y) ∈ M → (z,w) ∈ M → z ∈ U x y) ∧
          (∑ x ∈ S, (1/2 : ℝ)^(c x)) ≤ (K : ℝ) *
            ∑ x ∈ S, if x ∈ M then (1/2 : ℝ)^(c x) else 0

lemma match_at_most_once {n : ℕ} (U : Fin n → Fin n → Set (Fin n))
    (test : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → z ∉ U x y ∨ y ∉ U x z)
    (M : Finset (Fin n × Fin n))
    (sym : ∀ x y, (x,y) ∈ M ↔ (y,x) ∈ M)
    (see : ∀ x y z w, (x,y) ∈ M → (z,w) ∈ M → z ∈ U x y)
    (x y z : Fin n) (hy : x ≠ y) (hz : x ≠ z)
    (hey : (x,y) ∈ M) (hez : (x,z) ∈ M) : y = z := by
  by_contra h
  rcases test x y z hy hz h with a|a
  · exact a (see x y z x hey ((sym x z).mp hez))
  · exact a (see x z y x hez ((sym x y).mp hey))

/-- Use the union of the palettes reached by the list on each edge.
The averaging direction actually works for all nonnegative weights. -/
lemma necessary (h : OMA.R_oeis_a304525_R1_H1_R1.H1) : H2 := by
  classical
  obtain ⟨C,hC⟩ := h
  refine ⟨C+1, by omega, ?_⟩
  intro n hn
  let S := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
  have hS : S.Nonempty :=
    ⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,fun e =>
      Nat.zero_ne_one (congrArg Fin.val e)⟩⟩
  obtain ⟨m,q,hq,hm,P,L,sym,inc,test,many⟩ := hC n
  let U (x y : Fin n) : Set (Fin n) := {z | ∃ i ∈ L x y, i ∈ P z}
  let B (i : Fin m) := S.filter fun e => i ∈ L e.1 e.2
  have count (e : Fin n × Fin n) (he : e ∈ S) :
      q ≤ (univ.filter fun i => e ∈ B i).card := by
    apply (many e.1 e.2 (mem_filter.mp he).2).trans
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,mem_filter.mpr ⟨he,hi⟩⟩
  refine ⟨U,?_,?_,?_⟩
  · intro x y
    simp only [U, sym x y]
  · intro x y z hy hz hne
    rcases test x y z hy hz hne with d|d
    · left
      rintro ⟨i,hi,hz'⟩
      exact disjoint_left.mp d hi hz'
    · right
      rintro ⟨i,hi,hy'⟩
      exact disjoint_left.mp d hi hy'
  · intro c _
    have hm' : m ≤ (C+1)*n*q := hm.trans
      (Nat.mul_le_mul_right q (Nat.mul_le_mul_right n (Nat.le_succ C)))
    obtain ⟨i,hi⟩ := palette_average S m q _ hq hm' B count
      (fun x => (1/2:ℝ)^(c x)) (fun _ => by positivity) hS
    refine ⟨B i,filter_subset _ _,?_,?_,hi⟩
    · intro x y
      simp only [B,S,mem_filter,mem_univ,true_and,sym x y,ne_comm (a := x) (b := y)]
    · intro x y z w hxy hzw
      obtain ⟨hzw',hw⟩ := mem_filter.mp hzw
      exact ⟨i,(mem_filter.mp hxy).2,inc z w (mem_filter.mp hzw').2 hw⟩

theorem main : H1 → H2 → OMA.R_oeis_a304525_R1_H1_R1.H1 := by
  classical
  rintro h ⟨C,hC,hU⟩
  refine ⟨4*C,?_⟩
  intro n
  by_cases hn : 2 ≤ n
  · let S := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2
    let q := Nat.log 2 (n*n)+1
    let K := C*n
    have hK : 0 < K := Nat.mul_pos hC (by omega)
    have hd : S.card < 2^q := by
      have hcard : S.card ≤ n*n := by simpa using S.card_le_univ
      exact lt_of_le_of_lt hcard (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n*n))
    obtain ⟨U,_,test,good⟩ := hU n hn
    let A : Set (Finset (Fin n × Fin n)) := {M | M ⊆ S ∧
      (∀ x y, (x,y) ∈ M ↔ (y,x) ∈ M) ∧
      (∀ x y z w, (x,y) ∈ M → (z,w) ∈ M → z ∈ U x y)}
    obtain ⟨L,ok,many⟩ := h _ S A K q hK hd (by
      intro c hc
      obtain ⟨M,sub,sym,see,mass⟩ := good c hc
      exact ⟨M,⟨sub,sym,see⟩,mass⟩)
    let P (x : Fin n) := univ.filter fun i => ∃ y, (x,y) ∈ L i
    let B (x y : Fin n) := univ.filter fun i => (x,y) ∈ L i
    refine ⟨4*K*q,q,Nat.succ_pos _,by unfold K; exact le_of_eq (by ring),P,B,?_,?_,?_,?_⟩
    · intro x y
      ext i
      simp only [B,mem_filter,mem_univ,true_and]
      exact (ok i).2.1 x y
    · intro x y _ i hi
      exact mem_filter.mpr ⟨mem_univ _,y,(mem_filter.mp hi).2⟩
    · intro x y z hy hz hne
      have avoid (a b : Fin n) (hab : b ∉ U x a) : Disjoint (B x a) (P b) := by
        apply disjoint_left.mpr
        intro i hi hj
        obtain ⟨w,hw⟩ := (mem_filter.mp hj).2
        exact hab ((ok i).2.2 x a b w (mem_filter.mp hi).2 hw)
      exact (test x y z hy hz hne).imp (avoid y z) (avoid z y)
    · intro x y hxy
      exact many (x,y) (mem_filter.mpr ⟨mem_univ _,hxy⟩)
  · have small (x y : Fin n) : x = y := Fin.ext (by omega)
    refine ⟨0,1,by decide,Nat.zero_le _,fun _ => ∅,fun _ _ => ∅,fun _ _ => rfl,?_,?_,?_⟩
    · exact fun x y ne => (ne (small x y)).elim
    · exact fun x y _ ne => (ne (small x y)).elim
    · exact fun x y ne => (ne (small x y)).elim

end OMA.R_oeis_a304525_R1_H1_R1_H1_R1

