import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

-- Leaf H1 of H3.R1 (Case 2: 3 <= (Bp0 + Cp0).gcd, 7 <= w + v)
-- Credit: @pokemonlover1234
--
-- Proves H1 of H3.R1: genus-0 single-leaf triples (A = {p, q, 1^s}, B = {1, w} + Bp0,
-- C = {v} + Cp0, 3 <= p <= q, s >= 2, w, v >= 3, w + v >= 7, C.gcd = 1) with
-- m = (Bp0 + Cp0).gcd >= 3.
-- 1. Star-peel at v (star_peel_at_v via edgeAt_lift_digon_z + universal_multiTree) closes
-- all cases with large v.
-- 2. Constant (Bp0, Cp0) and Q1(lo) boundary families are closed via dk_matched_base
-- (explicit (k, k) two-face cycle on Fin k x Fin m) + boosted-leaf star gluing +
-- m-fold digon inflation (m_inflate_digon_z) + exact-tie splitting.
-- 3. Generic Case 2 is closed by swapv_opp 2-edge gluing on (w, max(Cp0)) reserving
-- (max(Bp0), v), where Coprime v m guarantees w2 != v2 (mod m) and automatic gcd
-- bounds, and head_golden_crossing eliminates double J(1, 1) jumps.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
  classical
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [minSum]
  | cons a t ih =>
    cases k with
    | zero => simp [minSum]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
          (t.take k').sum := by
        simpa [minSum] using ih hk'
      rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
      have h0 : (0 : Fin (a :: t).length) ∈
          Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
      rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
      congr 1
      let e : Fin t.length ↪ Fin (a :: t).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.sum_map]
      rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
      maxSum L k := by
  classical
  have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
    have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
    have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
      ext i; simp
    rw [h2, minSum, List.take_length] at h1; exact h1
  have hsum := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val])
  rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
  have htd := congrArg List.sum (List.take_append_drop (L.length - k) L)
  rw [List.sum_append] at htd
  rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
      rw [← Finset.card_erase_add_one h0]
      let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < n - k))
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [hcomp, Finset.card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
  omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
  by_contra hall
  push Not at hall
  have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
    intro i hi j hij
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      exact this ▸ hi
    | succ d ih =>
      have hlt : i.val + d < n := by omega
      have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
      have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev
      have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
      exact this ▸ hnext
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
      intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
    have hc1 := Finset.card_le_card hge
    have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
      have := finset_card_drop (n := n) (k := n - i.val) (by omega)
      have heq : n - (n - i.val) = i.val := by omega
      rwa [heq] at this
    rw [hc2, hcard] at hc1; omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
  classical
  let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
  let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
      have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      exact congrArg Finset.val hu
    have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
      dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
    rw [hmap]
    have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
      have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
        simp [Fin.univ_def]
      have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [h1, Multiset.map_coe, hmap_eq]
    exact hfl.symm
  · simp [s₁]
  · rfl

private lemma discrete_ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  classical
  rcases hstep with hlo | hhi | hG
  · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
      by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
  · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
      by rw [hsum, sum_finset_drop hk]; exact hhi⟩
  · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
        S.card = k → S.sum (fun i => L[i.val]) ≤ B →
        k * L.length - S.sum (fun i => i.val) ≤ rem →
        ∃ T : Finset (Fin L.length), T.card = k ∧
          A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
      intro rem
      induction rem with
      | zero =>
        intro S hcard hle hrem
        have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
            simpa [hcard] using this
        rcases hSmax with hlt | rfl
        · omega
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          have hA0 : A = 0 := by
            have := hmax_ge; simp [maxSum] at this; omega
          exact ⟨∅, rfl, by simp [hA0], by simp⟩
      | succ rem ih =>
        intro S hcard hle hrem
        by_cases hge : A ≤ S.sum (fun i => L[i.val])
        · exact ⟨S, hcard, hge, hle⟩
        · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
            intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
          rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
          let j : Fin L.length := ⟨i.val + 1, hi⟩
          let S' := insert j (S.erase i)
          have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
          have hcard' : S'.card = k := by
            rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
            have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
            omega
          have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
            Finset.sum_erase_add S (fun x => L[x.val]) hi_in
          have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi
          have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
          have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
            Finset.sum_erase_add S (fun x => x.val) hi_in
          have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
            have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
            simpa [hcard] using this
          exact ih S' hcard' hle' (by omega)
    let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
      with ⟨T, hTcard, hTge, hTle⟩
    rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

private lemma maxSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : maxSum L j ≤ maxSum L k := by
  rw [maxSum, maxSum]
  have h : (L.drop (L.length - k)).drop (L.length - j - (L.length - k)) = L.drop (L.length - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [← h]
  have := congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)))
  rw [List.sum_append] at this; omega

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ maxSum L k := by
  have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [minSum]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [maxSum]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega))

/-- 1D Helly theorem for 3 upward-closed predicates `P₁, P₂, P₃` and 3 downward-closed predicates
    `Q₁, Q₂, Q₃` on `[lo, hi]`. -/
private lemma helly_1d_3x3 {lo hi : ℕ} (hlohi : lo ≤ hi)
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
    (hP_hi : P₁ hi ∧ P₂ hi ∧ P₃ hi)
    (hQ_lo : Q₁ lo ∧ Q₂ lo ∧ Q₃ lo)
    (hnojump : ∀ k, lo ≤ k → k < hi →
      (¬ P₁ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₂ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₃ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1))) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P₁ k ∧ P₂ k ∧ P₃ k ∧ Q₁ k ∧ Q₂ k ∧ Q₃ k := by
  classical
  let P : ℕ → Prop := fun k => P₁ k ∧ P₂ k ∧ P₃ k
  have hex : ∃ n, n ≤ hi - lo ∧ P (lo + n) := ⟨hi - lo, le_rfl, by rwa [Nat.add_sub_of_le hlohi]⟩
  let n₀ := Nat.find hex
  have hn₀_spec : n₀ ≤ hi - lo ∧ P (lo + n₀) := Nat.find_spec hex
  have hk_hi : lo + n₀ ≤ hi := by omega
  by_cases hn0 : n₀ = 0
  · refine ⟨lo, le_rfl, hlohi, ?_, ?_, ?_, hQ_lo.1, hQ_lo.2.1, hQ_lo.2.2⟩
    · have := hn₀_spec.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.2; rwa [hn0, Nat.add_zero] at this
  · have hlt : n₀ - 1 < n₀ := by omega
    have hnot : ¬ (n₀ - 1 ≤ hi - lo ∧ P (lo + (n₀ - 1))) := Nat.find_min hex hlt
    have hnotP : ¬ P (lo + (n₀ - 1)) := fun h => hnot ⟨by omega, h⟩
    have hkm : lo + (n₀ - 1) + 1 = lo + n₀ := by omega
    have hnj := hnojump (lo + (n₀ - 1)) (by omega) (by omega)
    have hQ : Q₁ (lo + n₀) ∧ Q₂ (lo + n₀) ∧ Q₃ (lo + n₀) := by
      rw [← hkm]
      by_cases h1 : P₁ (lo + (n₀ - 1))
      · by_cases h2 : P₂ (lo + (n₀ - 1))
        · exact hnj.2.2 (fun h3 => hnotP ⟨h1, h2, h3⟩)
        · exact hnj.2.1 h2
      · exact hnj.1 h1
    exact ⟨lo + n₀, by omega, hk_hi, hn₀_spec.2.1, hn₀_spec.2.2.1, hn₀_spec.2.2.2,
      hQ.1, hQ.2.1, hQ.2.2⟩

/-- Head Golden Crossing for any sorted ascending list `L` bounded above by `w`. -/
private lemma minSum_succ_le_maxSum_add_max {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k w : ℕ} (hk : k < L.length) (hle : ∀ x ∈ L, x ≤ w) :
    minSum L (k + 1) ≤ maxSum L k + w := by
  cases L with
  | nil => simp at hk
  | cons a t =>
    have ha : a ≤ w := hle a (by simp)
    have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
    have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmin : minSum (a :: t) (k + 1) = a + minSum t k := by simp [minSum]
    have hmax : maxSum (a :: t) k = maxSum t k := by
      rw [maxSum, maxSum, List.length_cons]
      have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
      rw [hpos, List.drop_succ_cons]
    rw [hmin, hmax]
    have := minSum_le_maxSum ht_sort hk'
    omega

/-- Lower bound `2 * k ≤ maxSum L k` when every element of `L` is `≥ 2`. -/
private lemma maxSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ maxSum L k := by
  have haux : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha := hl a (by simp)
      have ht := ih (fun x hx => hl x (by simp [hx]))
      omega
  have hdrop := haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
  rw [List.length_drop, show L.length - (L.length - k) = k by omega] at hdrop
  exact hdrop

/-- Pointwise comparison of equal-length lists implies sum comparison. -/
private lemma list_sum_le_of_getElem_le {A B : List ℕ} (hAB : A.length = B.length)
    (hle : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(hAB ▸ hi)) : A.sum ≤ B.sum := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htl : as.sum ≤ bs.sum := ih (Nat.succ.inj hAB) (fun i hi => hle (i + 1) (Nat.succ_lt_succ hi))
      omega

/-- Head Golden Crossing for sorted lists: `minSum L (k + 1) ≤ maxSum L k + L[0]`. -/
private lemma head_golden_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  have htake : L.take (k + 1) = L[0]'(by omega) :: (L.tail).take k := by
    cases L with
    | nil => simp at hk
    | cons a t => simp
  rw [minSum, htake, List.sum_cons, maxSum]
  suffices h : ((L.tail).take k).sum ≤ (L.drop (L.length - k)).sum by omega
  have hlen1 : ((L.tail).take k).length = k := by
    rw [List.length_take, List.length_tail]; omega
  have hlen2 : (L.drop (L.length - k)).length = k := by
    rw [List.length_drop]; omega
  apply list_sum_le_of_getElem_le (by omega)
  intro i hi
  rw [hlen1] at hi
  rw [List.getElem_take, List.getElem_tail, List.getElem_drop]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- 2-vertex edge gluing of two multi-trees with marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma glue_2edge_multiTree {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
        ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
      ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h1 : (w₁ ::ₘ b₁').card + (v₁ ::ₘ c₁').card - 1 = b₁'.card + c₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hcancel : fullCycleType y' + (w₁ ::ₘ {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
      calc fullCycleType y' + (w₁ ::ₘ {w₂})
          = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hcancel : fullCycleType z' + (v₁ ::ₘ {v₂}) =
        ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
      calc fullCycleType z' + (v₁ ::ₘ {v₂})
          = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

-- Write your proof section here (keep 'end <namespace>' at the bottom).

/-- Conjugation preserves `oL` and `SameCycle` under `lift_opA`. -/
private lemma lift_opA_x_pres {m : ℕ} {x y : Perm (Fin m)} (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    (∀ v : Fin m, oL x' (y' v.succ) = oL x (y v)) ∧
    (∀ a b : Fin m, x'.SameCycle (y' a.succ) (y' b.succ) ↔ x.SameCycle (y a) (y b)) := by
  intro t x' y'
  have ht2 : t * t = 1 := swap_mul_self _ _
  have htinv : t⁻¹ = t := swap_inv _ _
  have htt : ∀ z : Fin (m + 1), t (t z) = z := fun z => by rw [← Perm.mul_apply, ht2]; rfl
  have hy_eq : ∀ v : Fin m, y' v.succ = t (y v).succ := fun v => by
    simp only [y', Perm.mul_apply, ext0_succ]
  have hsc_conj : ∀ p q : Fin (m + 1), x'.SameCycle (t p) (t q) ↔ (ext0 x).SameCycle p q := by
    intro p q
    have hx'eq : x' = t * ext0 x * t⁻¹ := by rw [htinv]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hx'eq, conj_zpow, Perm.mul_apply, Perm.mul_apply, htinv, htt] at hn
      exact t.injective (by simpa [Perm.mul_apply] using hn)
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hx'eq, conj_zpow, Perm.mul_apply, Perm.mul_apply, htinv, htt, hn]
  constructor
  · intro v
    rw [hy_eq v]
    have hcard : oL x' (t (y v).succ) = oL (ext0 x) (y v).succ := by
      simp only [oL]
      refine Finset.card_bij (fun w _ => t w) ?_ ?_ ?_
      · intro w hw
        rw [mem_orbSet] at hw ⊢
        have hw' : x'.SameCycle (t (y v).succ) (t (t w)) := by rwa [htt]
        exact (hsc_conj (y v).succ (t w)).mp hw'
      · intro w1 _ w2 _ h; exact t.injective h
      · intro w hw
        refine ⟨t w, ?_, htt w⟩
        rw [mem_orbSet] at hw ⊢
        exact (hsc_conj (y v).succ w).mpr hw
    rw [hcard, ext0_oL_succ]
  · intro a b
    rw [hy_eq a, hy_eq b, hsc_conj]
    exact ext0_sameCycle_succ x (y a) (y b)

/-- Lifting a marked-edge multi-tree by one `lift_opA` creates a digon at `u₀ = 0` on its `z`-vertex. -/
private lemma edgeAt_lift_digon_z {d₁ w₀ v₀ : ℕ} {B₁ C₁ : Multiset ℕ}
    (ht : HasMultiTreeEdgeAt d₁ (w₀ ::ₘ B₁) (v₀ ::ₘ C₁) w₀ v₀) :
    ∃ (x y z : Perm (Fin (d₁ + 1))) (u₀ : Fin (d₁ + 1)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (B₁.card + C₁.card + 1) ::ₘ 1 ::ₘ Multiset.replicate (d₁ - (B₁.card + C₁.card + 1)) 1 ∧
      fullCycleType y = (w₀ + 1) ::ₘ B₁ ∧
      fullCycleType z = (v₀ + 1) ::ₘ C₁ ∧
      oL z u₀ = v₀ + 1 ∧ oL x (y u₀) = 1 := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hcard : (w₀ ::ₘ B₁).card + (v₀ ::ₘ C₁).card - 1 = B₁.card + C₁.card + 1 := by simp; omega
  rw [hcard] at hfx
  rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hz_same⟩
  let t := swap u.succ (0 : Fin (d₁ + 1))
  let x' := t * ext0 x * t
  let y' := t * ext0 y
  let z' := ext0 z * t
  have hfx_eq : fullCycleType x' =
      (B₁.card + C₁.card + 1) ::ₘ 1 ::ₘ Multiset.replicate (d₁ - (B₁.card + C₁.card + 1)) 1 := by
    change fullCycleType x' = fullCycleType x + {1} at hfx'
    rw [hfx', hfx, Multiset.cons_add, add_comm (Multiset.replicate _ 1) {1}, Multiset.singleton_add]
  have hfy_eq : fullCycleType y' = (w₀ + 1) ::ₘ B₁ := by
    change fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} at hfy'
    rw [hfy, hyu] at hfy'
    have h2 : fullCycleType y' + {w₀} = ((w₀ + 1) ::ₘ B₁) + {w₀} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz_eq : fullCycleType z' = (v₀ + 1) ::ₘ C₁ := by
    change fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} at hfz'
    rw [hfz, hzu] at hfz'
    have h2 : fullCycleType z' + {v₀} = ((v₀ + 1) ::ₘ C₁) + {v₀} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz0 : oL z' 0 = v₀ + 1 := by
    have hsc : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    rw [← oL_of_sameCycle hsc, (hz_same u (SameCycle.refl _ _)).1, hzu]
  have hx0 : oL x' (y' 0) = 1 := by
    have hy0 : y' 0 = u.succ := by simp [y', t, ext0_zero]
    rw [hy0]
    exact (oL_eq_one_iff x' u.succ).mpr (by simp [x', t, ext0_zero])
  exact ⟨x', y', z', 0, hxyz', htr', hfx_eq, hfy_eq, hfz_eq, hz0, hx0⟩

/-- `m`-fold digon inflation on a `HasMultiTree d0 B0 (v0 ::ₘ C0)` (`m ≥ 2`),
    yielding a two-face `(f, 1)` map with a digon dart `u0` on the `(m * v0)` `z`-cycle. -/
private lemma m_inflate_digon_z {d g v0 : ℕ} {b c0 : Multiset ℕ}
    (_hd : 1 ≤ d) (hg2 : 2 ≤ g)
    (ht : HasMultiTree d b (v0 ::ₘ c0)) :
    ∃ (x y z : Perm (Fin (d * g))) (u0 : Fin (d * g)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (b.card + c0.card) ::ₘ 1 ::ₘ
        Multiset.replicate (d * g - (b.card + c0.card) - 1) 1 ∧
      fullCycleType y = b.map (g * ·) ∧
      fullCycleType z = (g * v0) ::ₘ c0.map (g * ·) ∧
      oL z u0 = g * v0 ∧ oL x (y u0) = 1 := by
  let c : Multiset ℕ := v0 ::ₘ c0
  change HasMultiTree d b c at ht
  have hg : 1 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k :=
        Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      exact ⟨q, congrArg Prod.fst hm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  have hcard_c : b.card + c.card - 1 = b.card + c0.card := by simp [c]
  have hmem_v0 : v0 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem_v0 with ⟨e0, he0⟩
  have hZu : oL Z (φ (e0, z0)) = g * v0 := by
    rw [show Z = Φ Zp from rfl, hoL_congr, hoL_Z, he0]
  have hXu : oL X (Y (φ (e0, z0))) = 1 := by
    have hlt1 : z0.val + 1 < g := by change 0 + 1 < g; omega
    have hY_eq : Y (φ (e0, z0)) = φ (e0, ⟨1, hlt1⟩) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : z0.val + 1 < g then (e0, ⟨z0.val + 1, h⟩) else (y e0, z0)) = _
      rw [dif_pos hlt1]
    rw [hY_eq, show X = Φ Xp from rfl, hoL_congr]
    exact hoL_Xk e0 ⟨1, hlt1⟩ (fun h => by have := congrArg Fin.val h; change 1 = 0 at this; omega)
  have hfx'' : fullCycleType X = (b.card + c0.card) ::ₘ 1 ::ₘ
      Multiset.replicate (d * g - (b.card + c0.card) - 1) 1 := by
    rw [hfx', hcard_c]
    have hkd : b.card + c0.card ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx, hcard_c] at h1
      simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have hlt : b.card + c0.card < d * g := by nlinarith only [hkd, _hd, hg2]
    congr 1
    rw [← Multiset.replicate_succ]; congr 1; omega
  have hfz'' : fullCycleType Z = (g * v0) ::ₘ c0.map (g * ·) := by
    rw [show fullCycleType Z = (fullCycleType z).map (g * ·) from hmap_fct Zp z hoL_Z, hfz]
    simp [c]
  exact ⟨X, Y, Z, φ (e0, z0), hXYZ', htr', hfx'', by rw [← hfy]; exact hmap_fct Yp y hoL_Y,
    hfz'', hZu, hXu⟩

-- ============================================================================
-- Section 3: dk_matched_base (Fin k x Fin m) + Star Gluing + w = v = 3
-- ============================================================================

/-- Explicit two-face `(k, k)` cycle base map on `Fin k × Fin m` (`2 ≤ k`, `2 ≤ m`):
    `fullCycleType x = [k, k, 1^{k*(m - 2)}]`, `fullCycleType y = [m^k]`, `fullCycleType z = [m^k]`,
    with `k` distinct `z`-cycles `u_i` (`i : Fin k`), where `z_i` touches face `F2` at `u_i`
    and face `F1` at `z u_i`! -/
private lemma dk_matched_base (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ∃ (x y z : Perm (Fin (k * m))) (uF1 uF2 : Fin k → Fin (k * m)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = k ::ₘ k ::ₘ Multiset.replicate (k * (m - 2)) 1 ∧
      fullCycleType y = Multiset.replicate k m ∧
      fullCycleType z = Multiset.replicate k m ∧
      (∀ i : Fin k, oL z (uF1 i) = m ∧ oL z (uF2 i) = m ∧ z.SameCycle (uF2 i) (uF1 i)) ∧
      (∀ i : Fin k, oL x (y (uF1 i)) = k ∧ oL x (y (uF2 i)) = k ∧
        ¬ x.SameCycle (y (uF1 i)) (y (uF2 i))) ∧
      (∀ i j : Fin k, i ≠ j → ¬ z.SameCycle (uF1 i) (uF1 j)) ∧
      (∀ i j : Fin k, x.SameCycle (y (uF1 i)) (y (uF1 j)) ∧
        x.SameCycle (y (uF2 i)) (y (uF2 j))) ∧
      (∃ j0 : Fin k, oL y (uF1 j0) = m ∧ oL y (uF2 ⟨0, by omega⟩) = m ∧
        y.SameCycle (uF2 ⟨0, by omega⟩) (uF1 j0)) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  let stepK : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk0⟩
  let predK : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk0⟩
  have hsp : ∀ i : Fin k, stepK (predK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]
    rw [Nat.mod_add_mod]
    have h1 : i.val + k - 1 + 1 = i.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hps : ∀ i : Fin k, predK (stepK i) = i := fun i => by
    apply Fin.ext; dsimp [stepK, predK]
    have h1 : (i.val + 1) % k + k - 1 = (i.val + 1) % k + (k - 1) := by omega
    rw [h1, Nat.mod_add_mod, show i.val + 1 + (k - 1) = i.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  let z0 : Fin m := ⟨0, hm0⟩
  let z1 : Fin m := ⟨1, by omega⟩
  let mlast : Fin m := ⟨m - 1, by omega⟩
  let Yp : Perm (Fin k × Fin m) :=
    { toFun := fun p => if h : p.2.val + 1 < m then (p.1, ⟨p.2.val + 1, h⟩) else (p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (p.1, mlast)
      left_inv := fun ⟨i, j⟩ => by
        dsimp only
        by_cases hj : j.val + 1 < m
        · rw [dif_pos hj]; dsimp only; rw [dif_pos (Nat.add_pos_right _ zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel j.val 1))
        · rw [dif_neg hj]; dsimp only; rw [dif_neg (show ¬ (0 < z0.val) by change ¬ (0 < 0); omega)]
          exact Prod.ext rfl (Fin.ext (by change m - 1 = j.val; omega))
      right_inv := fun ⟨i, j⟩ => by
        dsimp only
        by_cases hj : 0 < j.val
        · rw [dif_pos hj]; dsimp only; rw [dif_pos (by omega : j.val - 1 + 1 < m)]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hj))
        · rw [dif_neg hj]; dsimp only; rw [dif_neg (show ¬ (mlast.val + 1 < m) by change ¬ (m - 1 + 1 < m); omega)]
          exact Prod.ext rfl (Fin.ext (by change 0 = j.val; omega)) }
  let Zp : Perm (Fin k × Fin m) :=
    { toFun := fun p =>
        if p.2.val = 0 then (stepK p.1, mlast)
        else if p.2.val = 1 then (predK p.1, z0)
        else (p.1, ⟨p.2.val - 1, by omega⟩)
      invFun := fun p =>
        if p.2.val = 0 then (stepK p.1, z1)
        else if h : p.2.val + 1 < m then (p.1, ⟨p.2.val + 1, h⟩)
        else (predK p.1, z0)
      left_inv := fun ⟨i, j⟩ => by
        dsimp only
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0]; dsimp only
          rw [if_neg (by change m - 1 ≠ 0; omega), dif_neg (by change ¬ (m - 1 + 1 < m); omega), hps]
          exact Prod.ext rfl (Fin.ext (by change 0 = j.val; omega))
        · rw [if_neg hj0]
          by_cases hj1 : j.val = 1
          · rw [if_pos hj1]; dsimp only; rw [if_pos rfl, hsp]
            exact Prod.ext rfl (Fin.ext (by change 1 = j.val; omega))
          · rw [if_neg hj1]; dsimp only
            rw [if_neg (by omega : j.val - 1 ≠ 0), dif_pos (by omega : j.val - 1 + 1 < m)]
            exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨i, j⟩ => by
        dsimp only
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0]; dsimp only
          rw [if_neg (by change 1 ≠ 0; omega), if_pos (by change 1 = 1; rfl), hps]
          exact Prod.ext rfl (Fin.ext (by change 0 = j.val; omega))
        · rw [if_neg hj0]
          by_cases hlt : j.val + 1 < m
          · rw [dif_pos hlt]; dsimp only
            rw [if_neg (by omega : j.val + 1 ≠ 0), if_neg (by omega : j.val + 1 ≠ 1)]
            exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
          · rw [dif_neg hlt]; dsimp only; rw [if_pos rfl, hsp]
            exact Prod.ext rfl (Fin.ext (by change m - 1 = j.val; omega)) }
  let Xp : Perm (Fin k × Fin m) :=
    { toFun := fun p =>
        if p.2.val = 0 then (predK p.1, z0)
        else if p.2.val = 1 then (stepK p.1, z1)
        else p
      invFun := fun p =>
        if p.2.val = 0 then (stepK p.1, z0)
        else if p.2.val = 1 then (predK p.1, z1)
        else p
      left_inv := fun ⟨i, j⟩ => by
        dsimp only
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0]; dsimp only; rw [if_pos rfl, hsp]
          exact Prod.ext rfl (Fin.ext (by change 0 = j.val; omega))
        · rw [if_neg hj0]
          by_cases hj1 : j.val = 1
          · rw [if_pos hj1]; dsimp only; rw [if_neg (by change 1 ≠ 0; omega), if_pos rfl, hps]
            exact Prod.ext rfl (Fin.ext (by change 1 = j.val; omega))
          · rw [if_neg hj1, if_neg hj0, if_neg hj1]
      right_inv := fun ⟨i, j⟩ => by
        dsimp only
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0]; dsimp only; rw [if_pos rfl, hps]
          exact Prod.ext rfl (Fin.ext (by change 0 = j.val; omega))
        · rw [if_neg hj0]
          by_cases hj1 : j.val = 1
          · rw [if_pos hj1]; dsimp only; rw [if_neg (by change 1 ≠ 0; omega), if_pos rfl, hsp]
            exact Prod.ext rfl (Fin.ext (by change 1 = j.val; omega))
          · rw [if_neg hj1, if_neg hj0, if_neg hj1] }
  have hXYZp : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨i, j⟩
    simp only [Perm.mul_apply, Perm.one_apply]
    by_cases hj0 : j.val = 0
    · have h1 : Zp (i, j) = (stepK i, mlast) := by simp [Zp, hj0]
      have h2 : Yp (stepK i, mlast) = (stepK i, z0) := by
        show (if h : mlast.val + 1 < m then _ else _) = _
        rw [dif_neg (by change ¬ (m - 1 + 1 < m); omega)]
      have h3 : Xp (stepK i, z0) = (i, z0) := by simp [Xp, z0, hps]
      rw [h1, h2, h3]; exact Prod.ext rfl (Fin.ext (by change 0 = j.val; omega))
    · by_cases hj1 : j.val = 1
      · have h1 : Zp (i, j) = (predK i, z0) := by simp [Zp, hj1]
        have h2 : Yp (predK i, z0) = (predK i, z1) := by
          show (if h : z0.val + 1 < m then _ else _) = _
          rw [dif_pos (by change 0 + 1 < m; omega)]
        have h3 : Xp (predK i, z1) = (i, z1) := by
          simp [Xp, z1, hsp]
        rw [h1, h2, h3]; exact Prod.ext rfl (Fin.ext (by change 1 = j.val; omega))
      · have h1 : Zp (i, j) = (i, ⟨j.val - 1, by omega⟩) := by simp [Zp, hj0, hj1]
        have h2 : Yp (i, ⟨j.val - 1, by omega⟩) = (i, j) := by
          show (if h : j.val - 1 + 1 < m then _ else _) = _
          rw [dif_pos (by omega)]; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
        have h3 : Xp (i, j) = (i, j) := by simp [Xp, hj0, hj1]
        rw [h1, h2, h3]
  -- Power formulas for Yp, Zp, Xp
  have hYp_pow : ∀ (i : Fin k) (r : ℕ) (hr : r < m), (Yp ^ r) (i, z0) = (i, ⟨r, hr⟩) := by
    intro i r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      show (if h : r + 1 < m then (i, ⟨r + 1, h⟩) else (i, z0)) = (i, ⟨r + 1, hr⟩)
      rw [dif_pos hr]
  have hYp_sc_iff : ∀ p q : Fin k × Fin m, Yp.SameCycle p q ↔ p.1 = q.1 := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩
    constructor
    · rintro ⟨n, hn⟩
      have hfst : ∀ (z : ℤ) (a : Fin k × Fin m), ((Yp ^ z) a).1 = a.1 := by
        intro z
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
          have hstep : ∀ b : Fin k × Fin m, (Yp b).1 = b.1 := fun ⟨u, v⟩ => by
            dsimp [Yp]; split_ifs <;> rfl
          rw [hstep, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
          have hstep : ∀ b : Fin k × Fin m, (Yp⁻¹ b).1 = b.1 := fun ⟨u, v⟩ => by
            dsimp [Yp]; split_ifs <;> rfl
          rw [hstep, ih]
      exact (hfst n (i1, j1)).symm.trans (congrArg Prod.fst hn)
    · intro h1; dsimp only at h1; subst h1
      have h1 : Yp.SameCycle (i1, z0) (i1, j1) := ⟨(j1.val : ℤ), by rw [zpow_natCast, hYp_pow i1 j1.val j1.isLt]⟩
      have h2 : Yp.SameCycle (i1, z0) (i1, j2) := ⟨(j2.val : ℤ), by rw [zpow_natCast, hYp_pow i1 j2.val j2.isLt]⟩
      exact h1.symm.trans h2
  -- Zp orbit of (i, z0): (i, 0) -> (stepK i, m-1) -> (stepK i, m-2) -> ... -> (stepK i, 1) -> (i, 0)
  have hZp_step : ∀ (i : Fin k) (r : ℕ) (hr : 1 ≤ r) (hrm : r < m),
      (Zp ^ r) (i, z0) = (stepK i, ⟨m - r, by omega⟩) := by
    intro i r
    induction r with
    | zero => intro hr; omega
    | succ r ih =>
      intro _ hrm
      by_cases hr0 : r = 0
      · subst hr0; simp [Zp, z0, mlast]
      · rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega)]
        have hne0 : m - r ≠ 0 := by omega
        have hne1 : m - r ≠ 1 := by omega
        simp only [Zp, Equiv.coe_fn_mk, hne0, ↓reduceIte, hne1]
        exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  let zIdx : Fin k × Fin m → Fin k := fun p => if p.2.val = 0 then p.1 else predK p.1
  have hzIdx_Z : ∀ p : Fin k × Fin m, zIdx (Zp p) = zIdx p := fun ⟨i, j⟩ => by
    by_cases hj0 : j.val = 0
    · simp only [Zp, Equiv.coe_fn_mk, hj0, ↓reduceIte, zIdx, mlast]
      rw [if_neg (by omega : m - 1 ≠ 0), hps]
    · by_cases hj1 : j.val = 1
      · simp [Zp, hj1, zIdx, z0]
      · simp only [Zp, Equiv.coe_fn_mk, hj0, hj1, ↓reduceIte, zIdx]
        rw [if_neg (by omega : j.val - 1 ≠ 0)]
  have hZp_sc_iff : ∀ p q : Fin k × Fin m, Zp.SameCycle p q ↔ zIdx p = zIdx q := by
    intro p q
    constructor
    · rintro ⟨n, hn⟩
      have hinv : ∀ (z : ℤ) (a : Fin k × Fin m), zIdx ((Zp ^ z) a) = zIdx a := by
        intro z
        induction z using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, hzIdx_Z, ih]
        | pred n ih =>
          intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
          have hzi : ∀ b, zIdx (Zp⁻¹ b) = zIdx b := fun b => by
            have := hzIdx_Z (Zp⁻¹ b)
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this
            exact this.symm
          rw [hzi, ih]
      exact (hinv n p).symm.trans (congrArg zIdx hn)
    · intro hidx
      have hreach : ∀ a : Fin k × Fin m, Zp.SameCycle (zIdx a, z0) a := fun ⟨i, j⟩ => by
        by_cases hj0 : j.val = 0
        · have hjz : j = z0 := Fin.ext hj0
          have hi : zIdx (i, j) = i := by simp [zIdx, hj0]
          rw [hi, hjz]
        · have hi : zIdx (i, j) = predK i := by simp [zIdx, hj0]
          rw [hi]
          refine ⟨((m - j.val : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, hZp_step (predK i) (m - j.val) (by omega) (by omega), hsp]
          exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
      have h1 := hreach p; have h2 := hreach q; rw [hidx] at h1
      exact h1.symm.trans h2
  -- Xp powers on j = 0 and j = 1
  have hXp_pow0 : ∀ (r : ℕ) (i : Fin k), (Xp ^ r) (i, z0) = (⟨(i.val + k * r - r) % k, Nat.mod_lt _ hk0⟩, z0) := by
    intro r
    induction r with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ r ih =>
      intro i
      rw [pow_succ', Perm.mul_apply, ih i]
      simp only [Xp, Equiv.coe_fn_mk, z0, ↓reduceIte, predK]
      refine Prod.ext (Fin.ext ?_) rfl; dsimp only
      have hge : r ≤ i.val + k * r := by
        have : 1 * r ≤ k * r := Nat.mul_le_mul_right r (by omega); omega
      have h1 : (i.val + k * r - r) % k + k - 1 = (i.val + k * r - r) % k + (k - 1) := by omega
      rw [h1, Nat.mod_add_mod]
      have h2 : i.val + k * r - r + (k - 1) = i.val + k * (r + 1) - (r + 1) := by
        have : k * (r + 1) = k * r + k := by ring
        omega
      rw [h2]
  have hXp_pow1 : ∀ (r : ℕ) (i : Fin k), (Xp ^ r) (i, z1) = (⟨(i.val + r) % k, Nat.mod_lt _ hk0⟩, z1) := by
    intro r
    induction r with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ r ih =>
      intro i
      rw [pow_succ', Perm.mul_apply, ih i]
      simp only [Xp, Equiv.coe_fn_mk, z1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, stepK]
      refine Prod.ext (Fin.ext ?_) rfl; dsimp only
      rw [Nat.mod_add_mod, add_assoc]
  have hXp_fix : ∀ (i : Fin k) (j : Fin m), j.val ≠ 0 → j.val ≠ 1 → Xp (i, j) = (i, j) := fun i j h0 h1 => by
    simp [Xp, h0, h1]
  have hXp_snd : ∀ (z : ℤ) (a : Fin k × Fin m), ((Xp ^ z) a).2 = a.2 := by
    have hs : ∀ b : Fin k × Fin m, (Xp b).2 = b.2 := fun ⟨u, v⟩ => by
      by_cases h0 : v.val = 0
      · have hv : v = z0 := Fin.ext h0; subst hv; simp [Xp, z0]
      · by_cases h1 : v.val = 1
        · have hv : v = z1 := Fin.ext h1; subst hv; simp [Xp, z1]
        · simp [Xp, h0, h1]
    have hsi : ∀ b : Fin k × Fin m, (Xp⁻¹ b).2 = b.2 := fun b => by
      have := hs (Xp⁻¹ b); rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this; exact this.symm
    intro z; induction z using Int.induction_on with
    | zero => intro a; rfl
    | succ n ih =>
      intro a; rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, hs, ih]
    | pred n ih =>
      intro a; rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hsi, ih]
  have hXp_sc0 : ∀ (i1 i2 : Fin k) (j : Fin m), Xp.SameCycle (i1, z0) (i2, j) ↔ j = z0 := by
    intro i1 i2 j
    constructor
    · rintro ⟨n, hn⟩
      exact (congrArg Prod.snd hn).symm.trans (hXp_snd n (i1, z0))
    · rintro rfl
      refine ⟨((i1.val + k - i2.val : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, hXp_pow0]
      refine Prod.ext (Fin.ext ?_) rfl; dsimp only
      set r := i1.val + k - i2.val
      have hge : r ≤ i1.val + k * r := by
        have : 1 * r ≤ k * r := Nat.mul_le_mul_right r (by omega); omega
      have hmod : (i1.val + k * r - r) = i2.val + k * (r - 1) := by
        have : k * r = k * (r - 1) + k := by
          have hr1 : 1 ≤ r := by omega
          calc k * r = k * ((r - 1) + 1) := by rw [Nat.sub_add_cancel hr1]
            _ = k * (r - 1) + k := by ring
        omega
      rw [hmod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i2.isLt]
  have hXp_sc1 : ∀ (i1 i2 : Fin k) (j : Fin m), Xp.SameCycle (i1, z1) (i2, j) ↔ j = z1 := by
    intro i1 i2 j
    constructor
    · rintro ⟨n, hn⟩
      exact (congrArg Prod.snd hn).symm.trans (hXp_snd n (i1, z1))
    · rintro rfl
      refine ⟨((i2.val + k - i1.val : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, hXp_pow1]
      refine Prod.ext (Fin.ext ?_) rfl; dsimp only
      have h1 : i1.val + (i2.val + k - i1.val) = i2.val + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
  -- Transfer via finProdFinEquiv
  let φ : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  let Φ : Perm (Fin k × Fin m) ≃* Perm (Fin (k * m)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin k × Fin m)) (u : Fin k × Fin m), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  have hsc_congr : ∀ (P : Perm (Fin k × Fin m)) (u v : Fin k × Fin m),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := fun P u v => by
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩; rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩; rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin k × Fin m)) (u : Fin k × Fin m),
      oL (Φ P) (φ u) = oL P u := fun P u => by
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1; rw [← map_mul, ← map_mul, hXYZp, map_one]
  have htr : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ]
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (k * m))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hstep_i : ∀ (r : ℕ) (i : Fin k), ∃ p ∈ G, p (φ (i, z0)) = φ (⟨(i.val + r) % k, Nat.mod_lt _ hk0⟩, z0) := by
      intro r
      induction r with
      | zero => intro i; exact ⟨1, G.one_mem, by simp [Nat.mod_eq_of_lt i.isLt]⟩
      | succ r ih =>
        intro i
        rcases ih i with ⟨p1, hp1, h1⟩
        refine ⟨Y * Z * p1, G.mul_mem (G.mul_mem hY_mem hZ_mem) hp1, ?_⟩
        rw [Perm.mul_apply, Perm.mul_apply, h1]
        have hZ1 : Z (φ (⟨(i.val + r) % k, Nat.mod_lt _ hk0⟩, z0)) = φ (stepK ⟨(i.val + r) % k, Nat.mod_lt _ hk0⟩, mlast) := by
          rw [show Z = Φ Zp from rfl, hΦ_apply]; simp [Zp, z0]
        have hY1 : Y (φ (stepK ⟨(i.val + r) % k, Nat.mod_lt _ hk0⟩, mlast)) = φ (stepK ⟨(i.val + r) % k, Nat.mod_lt _ hk0⟩, z0) := by
          rw [show Y = Φ Yp from rfl, hΦ_apply]
          congr 1; show (if h : mlast.val + 1 < m then _ else _) = _
          rw [dif_neg (by change ¬ (m - 1 + 1 < m); omega)]
        rw [hZ1, hY1]; congr 1; refine Prod.ext (Fin.ext ?_) rfl
        dsimp only [stepK]; rw [Nat.mod_add_mod, add_assoc]
    have hreach0 : ∀ u : Fin (k * m), ∃ p ∈ G, p (φ (⟨0, hk0⟩, z0)) = u := fun u => by
      rcases φ.surjective u with ⟨⟨i, j⟩, rfl⟩
      rcases hstep_i i.val ⟨0, hk0⟩ with ⟨p1, hp1, h1⟩
      have h1' : p1 (φ (⟨0, hk0⟩, z0)) = φ (i, z0) := by
        rw [h1]; congr 1; refine Prod.ext (Fin.ext ?_) rfl; simp [Nat.mod_eq_of_lt i.isLt]
      refine ⟨Y ^ j.val * p1, G.mul_mem (G.pow_mem hY_mem _) hp1, ?_⟩
      rw [Perm.mul_apply, h1', show Y = Φ Yp from rfl, ← map_pow, hΦ_apply, hYp_pow i j.val j.isLt]
    intro a b
    rcases hreach0 a with ⟨pa, hpa, ha⟩
    rcases hreach0 b with ⟨pb, hpb, hb⟩
    refine ⟨pb * pa⁻¹, G.mul_mem hpb (G.inv_mem hpa), ?_⟩
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq.mpr ha.symm, hb]
  -- Compute oL for Yp, Zp, Xp
  have hoL_Yp : ∀ u : Fin k × Fin m, oL Yp u = m := fun ⟨i, j⟩ => by
    have horb : orbSet Yp (i, j) = ({i} : Finset (Fin k)) ×ˢ Finset.univ := by
      ext ⟨i', j'⟩; simp [mem_orbSet, hYp_sc_iff, eq_comm]
    rw [oL, horb, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fin]
  have hoL_Zp : ∀ u : Fin k × Fin m, oL Zp u = m := fun u => by
    have horb : (orbSet Zp u).card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hj
        dsimp only at hj; subst hj
        rw [mem_orbSet, hZp_sc_iff] at h1 h2
        have hidx : zIdx (i1, j1) = zIdx (i2, j1) := h1.symm.trans h2
        by_cases hj0 : j1.val = 0
        · simp only [zIdx, hj0, ↓reduceIte] at hidx; exact Prod.ext hidx rfl
        · simp only [zIdx, hj0, ↓reduceIte] at hidx
          have := congrArg stepK hidx; rw [hsp, hsp] at this; exact Prod.ext this rfl
      · intro j _
        by_cases hj0 : j.val = 0
        · refine ⟨(zIdx u, j), ?_, rfl⟩
          rw [mem_orbSet, hZp_sc_iff]; simp [zIdx, hj0]
        · refine ⟨(stepK (zIdx u), j), ?_, rfl⟩
          rw [mem_orbSet, hZp_sc_iff]; simp [zIdx, hj0, hps]
    rw [oL, horb, Finset.card_univ, Fintype.card_fin]
  have hoL_Xp0 : ∀ i : Fin k, oL Xp (i, z0) = k := fun i => by
    have horb : orbSet Xp (i, z0) = Finset.univ ×ˢ ({z0} : Finset (Fin m)) := by
      ext ⟨i', j'⟩; simp [mem_orbSet, hXp_sc0, eq_comm]
    rw [oL, horb, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin]
  have hoL_Xp1 : ∀ i : Fin k, oL Xp (i, z1) = k := fun i => by
    have horb : orbSet Xp (i, z1) = Finset.univ ×ˢ ({z1} : Finset (Fin m)) := by
      ext ⟨i', j'⟩; simp [mem_orbSet, hXp_sc1, eq_comm]
    rw [oL, horb, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin]
  have hoL_Xpk : ∀ (i : Fin k) (j : Fin m), j.val ≠ 0 → j.val ≠ 1 → oL Xp (i, j) = 1 := fun i j h0 h1 =>
    (oL_eq_one_iff Xp (i, j)).mpr (hXp_fix i j h0 h1)
  have hfct_const : ∀ (P : Perm (Fin k × Fin m)), (∀ u, oL P u = m) →
      fullCycleType (Φ P) = Multiset.replicate k m := fun P hP => by
    classical
    ext r
    by_cases hr0 : r = 0
    · subst r
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : (Multiset.replicate k m).count 0 = 0 := by rw [Multiset.count_replicate, if_neg (by omega)]
      rw [h1, h2]
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0)
    rw [mul_count_fullCycleType]
    by_cases hrm : r = m
    · subst r
      have hall : Finset.univ.filter (fun u : Fin (k * m) => oL (Φ P) u = m) = Finset.univ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases φ.surjective u with ⟨v, rfl⟩; rw [hoL_congr, hP]
      rw [hall, Finset.card_univ, Fintype.card_fin, Multiset.count_replicate_self, mul_comm]
    · have hemp : Finset.univ.filter (fun u : Fin (k * m) => oL (Φ P) u = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro u _; rcases φ.surjective u with ⟨v, rfl⟩
        rw [hoL_congr, hP]; exact Ne.symm hrm
      rw [hemp, Finset.card_empty, Multiset.count_replicate, if_neg (Ne.symm hrm), mul_zero]
  have hfx : fullCycleType X = k ::ₘ k ::ₘ Multiset.replicate (k * (m - 2)) 1 := by
    classical
    ext r
    by_cases hr0 : r = 0
    · subst r
      have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : (k ::ₘ k ::ₘ Multiset.replicate (k * (m - 2)) 1).count 0 = 0 := by
        simp [show (0 : ℕ) ≠ k by omega, Multiset.mem_replicate]
      rw [h1, h2]
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr0)
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (k * m) => oL X u = r)).card =
        (Finset.univ.filter (fun u : Fin k × Fin m => oL Xp u = r)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
    rw [hcard_eq]
    by_cases hrk : r = k
    · subst r
      have hfilt : Finset.univ.filter (fun u : Fin k × Fin m => oL Xp u = k) =
          Finset.univ ×ˢ ({z0, z1} : Finset (Fin m)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h0 : j.val = 0
        · have hj : j = z0 := Fin.ext h0; subst hj; simp [hoL_Xp0]
        · by_cases h1 : j.val = 1
          · have hj : j = z1 := Fin.ext h1; subst hj; simp [hoL_Xp1]
          · have hne0 : j ≠ z0 := fun h => h0 (congrArg Fin.val h)
            have hne1 : j ≠ z1 := fun h => h1 (congrArg Fin.val h)
            simp [hoL_Xpk i j h0 h1, hne0, hne1, show 1 ≠ k by omega]
      have hz01 : z0 ≠ z1 := fun h => by have := congrArg Fin.val h; change 0 = 1 at this; omega
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_pair hz01]
      simp [Multiset.mem_replicate, show k ≠ 1 by omega]
    · by_cases hr1 : r = 1
      · subst r
        have hfilt : Finset.univ.filter (fun u : Fin k × Fin m => oL Xp u = 1) =
            Finset.univ ×ˢ ((Finset.univ.erase z0).erase z1) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_erase]
          by_cases h0 : j.val = 0
          · have hj : j = z0 := Fin.ext h0; subst hj; simp [hoL_Xp0, show k ≠ 1 by omega]
          · by_cases h1 : j.val = 1
            · have hj : j = z1 := Fin.ext h1; subst hj; simp [hoL_Xp1, show k ≠ 1 by omega]
            · have hne0 : j ≠ z0 := fun h => h0 (congrArg Fin.val h)
              have hne1 : j ≠ z1 := fun h => h1 (congrArg Fin.val h)
              simp [hoL_Xpk i j h0 h1, hne0, hne1]
        have hz1_mem : z1 ∈ (Finset.univ : Finset (Fin m)).erase z0 :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; change 1 = 0 at this; omega, Finset.mem_univ _⟩
        rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem hz1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        simp [show (1 : ℕ) ≠ k by omega]
        omega
      · have hemp : Finset.univ.filter (fun u : Fin k × Fin m => oL Xp u = r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; rintro ⟨i, j⟩ _
          by_cases h0 : j.val = 0
          · have hj : j = z0 := Fin.ext h0; subst hj; rw [hoL_Xp0]; exact Ne.symm hrk
          · by_cases h1 : j.val = 1
            · have hj : j = z1 := Fin.ext h1; subst hj; rw [hoL_Xp1]; exact Ne.symm hrk
            · rw [hoL_Xpk i j h0 h1]; exact Ne.symm hr1
        rw [hemp, Finset.card_empty]
        simp [hrk, hr1, Multiset.mem_replicate]
  let uF1 : Fin k → Fin (k * m) := fun i => φ (stepK i, mlast)
  let uF2 : Fin k → Fin (k * m) := fun i => φ (i, z0)
  have hYu1 : ∀ i : Fin k, Y (uF1 i) = φ (stepK i, z0) := fun i => by
    rw [show Y = Φ Yp from rfl, show uF1 i = φ (stepK i, mlast) from rfl, hΦ_apply]
    congr 1; show (if h : mlast.val + 1 < m then _ else _) = _
    rw [dif_neg (by change ¬ (m - 1 + 1 < m); omega)]
  have hYu2 : ∀ i : Fin k, Y (uF2 i) = φ (i, z1) := fun i => by
    rw [show Y = Φ Yp from rfl, show uF2 i = φ (i, z0) from rfl, hΦ_apply]
    congr 1; show (if h : z0.val + 1 < m then _ else _) = _
    rw [dif_pos (by change 0 + 1 < m; omega)]
  refine ⟨X, Y, Z, uF1, uF2, hXYZ, htr, hfx, hfct_const Yp hoL_Yp, hfct_const Zp hoL_Zp,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨by rw [show Z = Φ Zp from rfl, show uF1 i = φ (stepK i, mlast) from rfl, hoL_congr, hoL_Zp],
      by rw [show Z = Φ Zp from rfl, show uF2 i = φ (i, z0) from rfl, hoL_congr, hoL_Zp], ?_⟩
    rw [show Z = Φ Zp from rfl, show uF2 i = φ (i, z0) from rfl, show uF1 i = φ (stepK i, mlast) from rfl,
      hsc_congr, hZp_sc_iff]
    simp [zIdx, z0, mlast, show m - 1 ≠ 0 by omega, hps]
  · intro i
    refine ⟨by rw [hYu1, show X = Φ Xp from rfl, hoL_congr, hoL_Xp0],
      by rw [hYu2, show X = Φ Xp from rfl, hoL_congr, hoL_Xp1], ?_⟩
    rw [hYu1, hYu2, show X = Φ Xp from rfl, hsc_congr, hXp_sc0]
    intro h; have := congrArg Fin.val h; change 1 = 0 at this; omega
  · intro i j hij hsc
    rw [show Z = Φ Zp from rfl, show uF1 i = φ (stepK i, mlast) from rfl,
      show uF1 j = φ (stepK j, mlast) from rfl, hsc_congr, hZp_sc_iff] at hsc
    simp only [zIdx, mlast, show m - 1 ≠ 0 by omega, ↓reduceIte, hps] at hsc
    exact hij hsc
  · intro i j
    refine ⟨by rw [hYu1, hYu1, show X = Φ Xp from rfl, hsc_congr, hXp_sc0],
      by rw [hYu2, hYu2, show X = Φ Xp from rfl, hsc_congr, hXp_sc1]⟩
  · refine ⟨predK ⟨0, hk0⟩,
      by rw [show Y = Φ Yp from rfl, show uF1 (predK ⟨0, hk0⟩) = φ (stepK (predK ⟨0, hk0⟩), mlast) from rfl, hoL_congr, hoL_Yp],
      by rw [show Y = Φ Yp from rfl, show uF2 ⟨0, hk0⟩ = φ (⟨0, hk0⟩, z0) from rfl, hoL_congr, hoL_Yp], ?_⟩
    rw [show Y = Φ Yp from rfl, show uF2 ⟨0, hk0⟩ = φ (⟨0, hk0⟩, z0) from rfl,
      show uF1 (predK ⟨0, hk0⟩) = φ (stepK (predK ⟨0, hk0⟩), mlast) from rfl,
      hsc_congr, hYp_sc_iff, hsp]

-- ============================================================================
-- Section 4: Unified (B_res, C_res) 3-Interval Helly, no_double_J11, and Overlap
-- ============================================================================

/-- Unified Helly step lemma for general reservation `(B_res, C_res)` (covers both
    opposite-side `|B_res| + |C_res| = 2` and single-side `|B_res| + |C_res| = 1`):
    rules out all 8 non-`J(1, 1)` Helly jumps whenever `2 * (|B_res| + |C_res|) + 1 ≤ B_res.sum + C_res.sum`. -/
private lemma helly_2edge_gen_step {d f1 f2 s w v k : ℕ} {B_res C_res : Multiset ℕ} {Lb Lc : List ℕ}
    (hsort_b : Lb.Pairwise (· ≤ ·)) (hsort_c : Lc.Pairwise (· ≤ ·))
    (hf1 : 3 ≤ f1) (_hf2 : 3 ≤ f2) (hs2 : 2 ≤ s) (hd_eq : f1 + f2 + s = d)
    (_hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hres_sum : 2 * (B_res.card + C_res.card) ≤ B_res.sum + C_res.sum)
    (hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hLb_sum : 1 + w + B_res.sum + Lb.sum = d) (hLc_sum : v + C_res.sum + Lc.sum = d)
    (hBC : Lb.length + Lc.length + B_res.card + C_res.card = f1 + f2 - 3)
    (hk_lt_B : k < Lb.length) (hkc_pos : 1 ≤ f1 - 2 - k) (hkc_le_C : f1 - 2 - k ≤ Lc.length)
    (hno_j11 : w + maxSum Lb k < 1 + minSum Lc (f1 - 2 - k) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - k - 1)) :
    (¬ (1 + minSum Lc (f1 - 2 - k) ≤ w + maxSum Lb k) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1)) ∧
      2 + minSum Lb (k + 1) ≤ d - f2 ∧ f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1))) ∧
    (¬ (f1 ≤ w + maxSum Lb k) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1)) ∧
      2 + minSum Lb (k + 1) ≤ d - f2 ∧ f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1))) ∧
    (¬ (1 + minSum Lc (f1 - 2 - k) ≤ d - f2) →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1)) ∧
      2 + minSum Lb (k + 1) ≤ d - f2 ∧ f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - (k + 1))) := by
  have hLb2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => (hLb_bd x hx).1
  have hLc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => (hLc_bd y hy).1
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx => (hLb_bd x hx).2
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy => (hLc_bd y hy).2
  set kc := f1 - 2 - k
  have hkc1_eq : f1 - 2 - (k + 1) = kc - 1 := by omega
  have hstep_b := minSum_succ_le_maxSum_add_max hsort_b hk_lt_B hLb_le
  have hstep_c : minSum Lc kc ≤ maxSum Lc (kc - 1) + v := by
    have h := minSum_succ_le_maxSum_add_max hsort_c (k := kc - 1) (by omega) hLc_le
    rwa [show kc - 1 + 1 = kc by omega] at h
  have hmax_b_2 := maxSum_ge_two_mul hLb2 (k := k) (by omega)
  have hmax_c_2 := maxSum_ge_two_mul hLc2 (k := kc - 1) (by omega)
  have hcompl_b := minSum_add_maxSum_compl Lb (k := k + 1) (by omega)
  have hcompl_c := minSum_add_maxSum_compl Lc (k := kc) hkc_le_C
  have hrem_b := maxSum_ge_two_mul hLb2 (k := Lb.length - (k + 1)) (by omega)
  have hrem_c := maxSum_ge_two_mul hLc2 (k := Lc.length - kc) (by omega)
  rw [hkc1_eq]
  have hj11 : w + maxSum Lb k < 1 + minSum Lc kc →
      2 + minSum Lb (k + 1) ≤ (v - 1) + maxSum Lc (kc - 1) := hno_j11
  clear hsort_b hsort_c hLb_bd hLc_bd hLb2 hLc2 hLb_le hLc_le hno_j11 hkc1_eq
  refine ⟨fun hnp1 => ⟨hj11 (by omega), by omega, by omega⟩,
    fun hnp2 => ⟨by omega, by omega, by omega⟩,
    fun hnp3 => ⟨by omega, by omega, by omega⟩⟩

/-- Unified 3-interval 1D Helly theorem taking explicit endpoint bounds `hP_hi` and `hQ_lo`. -/
private lemma helly_2edge_gen {d f1 f2 s w v : ℕ} {B_res C_res : Multiset ℕ} {Lb Lc : List ℕ}
    (hsort_b : Lb.Pairwise (· ≤ ·)) (hsort_c : Lc.Pairwise (· ≤ ·))
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hs2 : 2 ≤ s) (hd_eq : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hres_sum : 2 * (B_res.card + C_res.card) ≤ B_res.sum + C_res.sum)
    (hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w) (hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ v)
    (hLb_sum : 1 + w + B_res.sum + Lb.sum = d) (hLc_sum : v + C_res.sum + Lc.sum = d)
    (hBC : Lb.length + Lc.length + B_res.card + C_res.card = f1 + f2 - 3)
    (hres_le : B_res.card + C_res.card ≤ f2 - 1)
    (hP_hi :
      (1 + minSum Lc (f1 - 2 - min Lb.length (f1 - 2)) ≤ w + maxSum Lb (min Lb.length (f1 - 2))) ∧
      (f1 ≤ w + maxSum Lb (min Lb.length (f1 - 2))) ∧
      (1 + minSum Lc (f1 - 2 - min Lb.length (f1 - 2)) ≤ d - f2))
    (hQ_lo :
      (2 + minSum Lb (max 0 (f1 - 2 - Lc.length)) ≤ (v - 1) + maxSum Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length))) ∧
      (2 + minSum Lb (max 0 (f1 - 2 - Lc.length)) ≤ d - f2) ∧
      (f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - max 0 (f1 - 2 - Lc.length)))) :
    (∃ k, k ≤ Lb.length ∧ k ≤ f1 - 2 ∧ f1 - 2 - k ≤ Lc.length ∧
      max (max (2 + minSum Lb k) (1 + minSum Lc (f1 - 2 - k))) f1 ≤
      min (min (w + maxSum Lb k) ((v - 1) + maxSum Lc (f1 - 2 - k))) (d - f2)) ∨
    (∃ k, k < Lb.length ∧ 1 ≤ f1 - 2 - k ∧ f1 - 2 - k ≤ Lc.length ∧
      w + maxSum Lb k < 1 + minSum Lc (f1 - 2 - k) ∧
      (v - 1) + maxSum Lc (f1 - 2 - k - 1) < 2 + minSum Lb (k + 1)) := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno_ov, hno_j11⟩
  have hlohi : max 0 (f1 - 2 - Lc.length) ≤ min Lb.length (f1 - 2) := by omega
  have hnojump := fun k (hlo_k : max 0 (f1 - 2 - Lc.length) ≤ k) (hk_hi : k < min Lb.length (f1 - 2)) =>
    helly_2edge_gen_step hsort_b hsort_c hf1 hf2 hs2 hd_eq hw3 hv3 hwv7 hres_sum
      hLb_bd hLc_bd hLb_sum hLc_sum hBC (by omega) (by omega) (by omega)
      (hno_j11 k (by omega) (by omega) (by omega))
  rcases helly_1d_3x3 hlohi
    (fun k => 1 + minSum Lc (f1 - 2 - k) ≤ w + maxSum Lb k)
    (fun k => f1 ≤ w + maxSum Lb k)
    (fun k => 1 + minSum Lc (f1 - 2 - k) ≤ d - f2)
    (fun k => 2 + minSum Lb k ≤ (v - 1) + maxSum Lc (f1 - 2 - k))
    (fun k => 2 + minSum Lb k ≤ d - f2)
    (fun k => f1 ≤ (v - 1) + maxSum Lc (f1 - 2 - k))
    hP_hi hQ_lo hnojump with ⟨k, hlo_k, hk_hi, hp1, hp2, hp3', hq1, hq2, hq3⟩
  have hle_b := minSum_le_maxSum hsort_b (k := k) (by omega)
  have hle_c := minSum_le_maxSum hsort_c (k := f1 - 2 - k) (by omega)
  exact absurd (by omega) (not_le.mpr (hno_ov k (by omega) (by omega) (by omega)))

/-- Single `J(1, 1)` crossing consequence via `head_golden_crossing`:
    `w + v ≤ Lb[0] + Lc[0] + 2` unconditionally! -/
private lemma j11_implies_hgc {f1 w v k : ℕ} {Lb Lc : List ℕ}
    (hsort_b : Lb.Pairwise (· ≤ ·)) (hsort_c : Lc.Pairwise (· ≤ ·))
    (hk_lt : k < Lb.length) (hkc_pos : 1 ≤ f1 - 2 - k) (hkc_le : f1 - 2 - k ≤ Lc.length)
    (hjp : w + maxSum Lb k < 1 + minSum Lc (f1 - 2 - k))
    (hjq : (v - 1) + maxSum Lc (f1 - 2 - k - 1) < 2 + minSum Lb (k + 1)) :
    w + v ≤ Lb[0]'(by omega) + Lc[0]'(by omega) + 2 := by
  have hgc_b := head_golden_crossing hsort_b hk_lt
  have hgc_c : minSum Lc (f1 - 2 - k) ≤ maxSum Lc (f1 - 2 - k - 1) + Lc[0]'(by omega) := by
    have h := head_golden_crossing hsort_c (k := f1 - 2 - k - 1) (by omega)
    rwa [show f1 - 2 - k - 1 + 1 = f1 - 2 - k by omega] at h
  omega

/-- Unified 2-edge gluing finisher for general `(B_res, C_res)`. -/
private lemma glue_2edge_gen_finish {d f1 f2 s w v k : ℕ}
    {B_res C_res Bp Cp B1 B2_rem C1 C2_rem : Multiset ℕ} {d1 w1 v1 w2 v2 : ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd_eq : f1 + f2 + s = d)
    (hBp_bd : ∀ x ∈ Bp, 2 ≤ x ∧ x ≤ w) (hCp_bd : ∀ y ∈ Cp, 2 ≤ y ∧ y ≤ v)
    (hBC : Bp.card + Cp.card + B_res.card + C_res.card = f1 + f2 - 3)
    (hBp_sp : Bp = B1 + B2_rem) (hCp_sp : Cp = C1 + C2_rem)
    (hB1c : B1.card = k) (hC1c : C1.card = f1 - 2 - k) (hk_f : k ≤ f1 - 2)
    (hw1 : 1 ≤ w1) (hv1 : 1 ≤ v1) (hwv1 : 3 ≤ w1 + v1) (hww : w1 + w2 = w) (hvv : v1 + v2 = v)
    (hB1s : w1 + 1 + B1.sum = d1) (hC1s : v1 + C1.sum = d1) (hd1_lo : f1 ≤ d1) (hd1_hi : d1 + f2 ≤ d)
    (hT2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ (B_res + B2_rem)) (v2 ::ₘ (C_res + C2_rem)) w2 v2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ (B_res + Bp) ∧
      fullCycleType z = v ::ₘ (C_res + Cp) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB1_pos : ∀ x ∈ B1, 0 < x := fun x hx => by
    have := (hBp_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inl hx))).1; omega
  have hC1_pos : ∀ y ∈ C1, 0 < y := fun y hy => by
    have := (hCp_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inl hy))).1; omega
  have hB2c : B2_rem.card + k = Bp.card := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2c : C2_rem.card + (f1 - 2 - k) = Cp.card := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hT1 : HasMultiTreeEdgeAt d1 (w1 ::ₘ 1 ::ₘ B1) (v1 ::ₘ C1) w1 v1 := by
    apply universal_multiTree_edgeAt d1 (by simp only [Multiset.card_cons, hB1c, hC1c]; omega)
      hw1 hv1 hwv1
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb; exact Nat.one_pos; exact hB1_pos x hxb
    · exact hC1_pos
    · simp only [Multiset.sum_cons]; omega
    · omega
    · simp only [Multiset.card_cons, hB1c, hC1c]; omega
    · exact Or.inl (Multiset.mem_cons_self 1 B1)
  rcases glue_2edge_multiTree hT1 hT2 with ⟨x_p, y_p, z_p, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast (show d1 + (d - d1) = d by omega)
  refine ⟨x_p, y_p, z_p, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have h1 : (1 ::ₘ B1).card + C1.card + 1 = f1 := by simp only [Multiset.card_cons, hB1c, hC1c]; omega
    have h2 : (B_res + B2_rem).card + (C_res + C2_rem).card + 1 = f2 := by
      simp only [Multiset.card_add]; omega
    rw [h1, h2]
    have hs_eq : (d1 - f1) + (d - d1 - f2) = s := by omega
    rw [← hs_eq, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hww, hBp_sp]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hvv, hCp_sp]; simp only [← Multiset.singleton_add]; abel

/-- Enhanced 1-vertex `z`-gluing that tracks BOTH faces (`f1` fixed, `f2` growing by `fT`)
    and preserves all `z`-orbits disjoint from `u₀` as well as `z.SameCycle` on `u₀`'s orbit. -/
private lemma glue_multiTree_at_z_track {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
    {B₁ C₁_rem B_t C_t : Multiset ℕ}
    (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
    (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
    (hfy₁ : fullCycleType y₁ = B₁)
    (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
    (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀) = f₂)
    (ht : HasMultiTree d₂ B_t (v_t ::ₘ C_t)) :
    ∃ (x y z : Perm (Fin (d₁ + d₂))),
      fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
        Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 ∧
      fullCycleType y = B₁ + B_t ∧
      fullCycleType z = (v₀ + v_t) ::ₘ (C₁_rem + C_t) ∧
      x * y * z = 1 ∧ Transitive x y z ∧
      (∀ a b : Fin d₁, z₁.SameCycle a b → z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ a b : Fin d₁, ¬ z₁.SameCycle u₀ a → ¬ z₁.SameCycle u₀ b → ¬ z₁.SameCycle a b →
        ¬ z.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) ∧
      (∀ w : Fin d₁, ¬ z₁.SameCycle u₀ w → oL z (finSumFinEquiv (Sum.inl w)) = oL z₁ w) ∧
      (∀ w : Fin d₁, z₁.SameCycle u₀ w → oL z (finSumFinEquiv (Sum.inl w)) = v₀ + v_t) ∧
      (∀ w : Fin d₁, ¬ x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = oL x₁ (y₁ w) ∧
        ¬ x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ w : Fin d₁, x₁.SameCycle (y₁ u₀) (y₁ w) →
        oL x (y (finSumFinEquiv (Sum.inl w))) = f₂ + (B_t.card + C_t.card) ∧
        x.SameCycle (y (finSumFinEquiv (Sum.inl u₀))) (y (finSumFinEquiv (Sum.inl w)))) ∧
      (∀ a b : Fin d₁, x₁.SameCycle (y₁ a) (y₁ b) →
        x.SameCycle (y (finSumFinEquiv (Sum.inl a))) (y (finSumFinEquiv (Sum.inl b)))) ∧
      (∀ w : Fin d₁, oL y (finSumFinEquiv (Sum.inl w)) = oL y₁ w) ∧
      (∀ a b : Fin d₁, y₁.SameCycle a b →
        y.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))) := by
  rcases ht with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, _, hzf₂⟩
  have hv_mem : v_t ∈ fullCycleType z₂ := by rw [hfz₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv_mem with ⟨w₂0, hw₂0⟩
  rcases hzf₂ w₂0 with ⟨u₂, hzsc₂, hxsc₂⟩
  have hzu₂ : oL z₂ u₂ = v_t := by rw [← oL_of_sameCycle hzsc₂, hw₂0]
  have hfT_eq : B_t.card + (v_t ::ₘ C_t).card - 1 = B_t.card + C_t.card := by simp
  have hxyu₂ : oL x₂ (y₂ u₂) = B_t.card + C_t.card := by rw [← oL_of_sameCycle hxsc₂, hgoL₂, hfT_eq]
  have hxyz₁' : x₁⁻¹ * z₁⁻¹ * y₁⁻¹ = 1 := by
    have h1 : y₁ * z₁ = x₁⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₁)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have hxyz₂' : x₂⁻¹ * z₂⁻¹ * y₂⁻¹ = 1 := by
    have h1 : y₂ * z₂ = x₂⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz₂)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have htr₁' : Transitive x₁⁻¹ z₁⁻¹ y₁⁻¹ := by
    rw [transitive_iff_yz hxyz₁']; rw [transitive_iff_yz hxyz₁] at htr₁
    have hle : Subgroup.closure ({y₁, z₁} : Set (Perm (Fin d₁))) ≤
        Subgroup.closure ({z₁⁻¹, y₁⁻¹} : Set (Perm (Fin d₁))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₁]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₁]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₁ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have htr₂' : Transitive x₂⁻¹ z₂⁻¹ y₂⁻¹ := by
    rw [transitive_iff_yz hxyz₂']; rw [transitive_iff_yz hxyz₂] at htr₂
    have hle : Subgroup.closure ({y₂, z₂} : Set (Perm (Fin d₂))) ≤
        Subgroup.closure ({z₂⁻¹, y₂⁻¹} : Set (Perm (Fin d₂))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y₂]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z₂]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr₂ a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₀)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (z₁⁻¹ u₀))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (z₂⁻¹ u₂))
  let X' := permSum x₁⁻¹ x₂⁻¹ * swap j₁ j₂
  let Z' := permSum z₁⁻¹ z₂⁻¹ * swap i₁ i₂
  let Y' := permSum y₁⁻¹ y₂⁻¹
  have halg' : X' * Z' * Y' = 1 := permSum_glue_alg hxyz₁' hxyz₂' u₀ u₂
  have htr' : Transitive X' Z' Y' := permSum_glue_transitive hxyz₁' hxyz₂' htr₁' htr₂' u₀ u₂
  let x := X'⁻¹
  let y := Y'⁻¹
  let z := Z'⁻¹
  have hxyz : x * y * z = 1 := by
    have h1 : Z' * Y' = X'⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using halg')
    have h2 : Y'⁻¹ * Z'⁻¹ = X' := by rw [← mul_inv_rev, h1, inv_inv]
    rw [mul_assoc, h2, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]; rw [transitive_iff_yz halg'] at htr'
    have hle : Subgroup.closure ({Z', Y'} : Set (Perm (Fin (d₁ + d₂)))) ≤
        Subgroup.closure ({y, z} : Set (Perm (Fin (d₁ + d₂)))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqz | hq'
      · rw [hqz, ← inv_inv Z']; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [z]))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv Y']
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp [y]))
    intro a b; rcases htr' a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hsc_x_z1 : x₁.SameCycle (z₁⁻¹ u₀) (y₁ u₀) := by
    have h1 : x₁ (y₁ u₀) = z₁⁻¹ u₀ := by
      have ha : (x₁ * y₁ * z₁) (z₁⁻¹ u₀) = z₁⁻¹ u₀ := by rw [hxyz₁]; rfl
      simp only [Perm.mul_apply] at ha
      rw [← Perm.mul_apply z₁ z₁⁻¹, mul_inv_cancel, Perm.one_apply] at ha
      exact ha
    exact ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; exact h1.symm⟩
  have hsc_x_z2 : x₂.SameCycle (z₂⁻¹ u₂) (y₂ u₂) := by
    have h1 : x₂ (y₂ u₂) = z₂⁻¹ u₂ := by
      have ha : (x₂ * y₂ * z₂) (z₂⁻¹ u₂) = z₂⁻¹ u₂ := by rw [hxyz₂]; rfl
      simp only [Perm.mul_apply] at ha
      rw [← Perm.mul_apply z₂ z₂⁻¹, mul_inv_cancel, Perm.one_apply] at ha
      exact ha
    exact ⟨-1, by rw [zpow_neg_one, Perm.inv_eq_iff_eq]; exact h1.symm⟩
  have hnot_x : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₁ j₂ :=
    permSum_not_sameCycle_lr x₁⁻¹ x₂⁻¹ (z₁⁻¹ u₀) (z₂⁻¹ u₂)
  have hnot_z : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ i₂ :=
    permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ u₀ u₂
  have hfx : fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
      Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, fullCycleType_inv, fullCycleType_inv,
      oL_inv, oL_inv, hfx₁, hfx₂, hfT_eq, oL_of_sameCycle hsc_x_z1, hxyu₀,
      oL_of_sameCycle hsc_x_z2, hxyu₂] at h
    rw [← fullCycleType_inv X'] at h
    have h2 : fullCycleType x + ({f₂} + {B_t.card + C_t.card}) =
        (f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1) +
        ({f₂} + {B_t.card + C_t.card}) := by
      calc fullCycleType x + ({f₂} + {B_t.card + C_t.card})
          = fullCycleType x + {f₂, B_t.card + C_t.card} := rfl
        _ = (f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1) +
            ((B_t.card + C_t.card) ::ₘ Multiset.replicate (d₂ - (B_t.card + C_t.card)) 1) +
            {f₂ + (B_t.card + C_t.card)} := h
        _ = (f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1) +
            ({f₂} + {B_t.card + C_t.card}) := by
            rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy_eq : y = permSum y₁ y₂ := by simp [y, Y', permSum_inv]
  have hfy : fullCycleType y = B₁ + B_t := by rw [hy_eq, permSum_fullCycleType, hfy₁, hfy₂]
  have hfz : fullCycleType z = (v₀ + v_t) ::ₘ (C₁_rem + C_t) := by
    have h := fullCycleType_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, fullCycleType_inv, fullCycleType_inv,
      oL_inv, oL_inv, hfz₁, hfz₂, hzu₀, hzu₂] at h
    rw [← fullCycleType_inv Z'] at h
    have h2 : fullCycleType z + ({v₀} + {v_t}) = ((v₀ + v_t) ::ₘ (C₁_rem + C_t)) + ({v₀} + {v_t}) := by
      calc fullCycleType z + ({v₀} + {v_t})
          = fullCycleType z + {v₀, v_t} := rfl
        _ = (v₀ ::ₘ C₁_rem) + (v_t ::ₘ C_t) + {v₀ + v_t} := h
        _ = ((v₀ + v_t) ::ₘ (C₁_rem + C_t)) + ({v₀} + {v_t}) := by simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hsc_inv_iff : ∀ {n : ℕ} (p : Perm (Fin n)) (a b : Fin n), p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
    fun p a b => ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨-k, by simpa using hk⟩⟩
  have hps_sc_inl : ∀ {n m : ℕ} (p : Perm (Fin n)) (q : Perm (Fin m)) (a b : Fin n),
      (permSum p q).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ p.SameCycle a b := by
    intro n m p q a b
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      have hpow : ∀ (r : ℤ) (u : Fin n), ((permSum p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
          finSumFinEquiv (Sum.inl ((p ^ r) u)) := by
        intro r; induction r using Int.induction_on with
        | zero => intro u; rfl
        | succ r ih => intro u; rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih, permSum_inl, zpow_add, zpow_one, Perm.mul_apply]
        | pred r ih => intro u; rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih, permSum_inv, permSum_inl, zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [hpow] at hk; exact Sum.inl.inj (finSumFinEquiv.injective hk)
    · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
      have hpow : ∀ (r : ℤ) (u : Fin n), ((permSum p q) ^ r) (finSumFinEquiv (Sum.inl u)) =
          finSumFinEquiv (Sum.inl ((p ^ r) u)) := by
        intro r; induction r using Int.induction_on with
        | zero => intro u; rfl
        | succ r ih => intro u; rw [show (r : ℤ) + 1 = 1 + (r : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih, permSum_inl, zpow_add, zpow_one, Perm.mul_apply]
        | pred r ih => intro u; rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih, permSum_inv, permSum_inl, zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [hpow, hk]
  have hy_inl : ∀ w : Fin d₁, y (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inl (y₁ w)) := fun w => by
    rw [hy_eq, permSum_inl]
  refine ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [show z = Z'⁻¹ from rfl, hsc_inv_iff]
    by_cases ha : z₁.SameCycle u₀ a
    · have h1 : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr ha)))
      have h2 : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
        (sameCycle_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (ha.trans hab))))
      exact h1.symm.trans h2
    · have ha1 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := fun h =>
        ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
      have ha2 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
        permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ a u₂ h.symm
      exact (sameCycle_mul_swap_other (permSum z₁⁻¹ z₂⁻¹) ha1 ha2).mpr
        ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
  · intro a b ha hb hab hsc
    rw [show z = Z'⁻¹ from rfl, hsc_inv_iff] at hsc
    have ha1 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) := fun h =>
      ha ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
    have ha2 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) := fun h =>
      permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ a u₂ h.symm
    exact hab ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp
      ((sameCycle_mul_swap_other (permSum z₁⁻¹ z₂⁻¹) ha1 ha2).mp hsc)))
  · intro w hw
    have hw1 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₁ (finSumFinEquiv (Sum.inl w)) := fun h =>
      hw ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h))
    have hw2 : ¬ (permSum z₁⁻¹ z₂⁻¹).SameCycle i₂ (finSumFinEquiv (Sum.inl w)) := fun h =>
      permSum_not_sameCycle_lr z₁⁻¹ z₂⁻¹ w u₂ h.symm
    rw [show z = Z'⁻¹ from rfl, oL_inv, oL_mul_swap_other (permSum z₁⁻¹ z₂⁻¹) hw1 hw2,
      permSum_oL_inl, oL_inv]
  · intro w hw
    have hsc : Z'.SameCycle i₁ (finSumFinEquiv (Sum.inl w)) :=
      (sameCycle_mul_swap (permSum z₁⁻¹ z₂⁻¹) hnot_z _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hw)))
    rw [show z = Z'⁻¹ from rfl, oL_inv, ← oL_of_sameCycle hsc,
      oL_mul_swap_left (permSum z₁⁻¹ z₂⁻¹) hnot_z, permSum_oL_inl, permSum_oL_inr,
      oL_inv, oL_inv, hzu₀, hzu₂]
  · intro w hw
    have hw1 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) := fun h =>
      hw (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
    have hw2 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ w))) := fun h =>
      permSum_not_sameCycle_lr x₁⁻¹ x₂⁻¹ (y₁ w) (z₂⁻¹ u₂) h.symm
    constructor
    · rw [hy_inl, show x = X'⁻¹ from rfl, oL_inv, oL_mul_swap_other (permSum x₁⁻¹ x₂⁻¹) hw1 hw2,
        permSum_oL_inl, oL_inv]
    · rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
      intro hsc
      have hj1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
        (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
      have hjw := (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mp (hj1.trans hsc)
      rcases hjw with h1 | h2
      · exact hw1 h1
      · exact hw2 h2
  · intro w hw
    have hj1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ u₀))) :=
      (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hsc_x_z1)))
    have hjw : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ w))) :=
      (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
        (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans hw))))
    constructor
    · rw [hy_inl, show x = X'⁻¹ from rfl, oL_inv, ← oL_of_sameCycle hjw,
        oL_mul_swap_left (permSum x₁⁻¹ x₂⁻¹) hnot_x, permSum_oL_inl, permSum_oL_inr,
        oL_inv, oL_inv, oL_of_sameCycle hsc_x_z1, hxyu₀, oL_of_sameCycle hsc_x_z2, hxyu₂]
    · rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
      exact hj1.symm.trans hjw
  · intro a b hab
    rw [hy_inl, hy_inl, show x = X'⁻¹ from rfl, hsc_inv_iff]
    by_cases ha : x₁.SameCycle (y₁ u₀) (y₁ a)
    · have h1 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) :=
        (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans ha))))
      have h2 : X'.SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ b))) :=
        (sameCycle_mul_swap (permSum x₁⁻¹ x₂⁻¹) hnot_x _).mpr
          (Or.inl ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr (hsc_x_z1.trans (ha.trans hab)))))
      exact h1.symm.trans h2
    · have ha1 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₁ (finSumFinEquiv (Sum.inl (y₁ a))) := fun h =>
        ha (hsc_x_z1.symm.trans ((hsc_inv_iff _ _ _).mp ((hps_sc_inl _ _ _ _).mp h)))
      have ha2 : ¬ (permSum x₁⁻¹ x₂⁻¹).SameCycle j₂ (finSumFinEquiv (Sum.inl (y₁ a))) := fun h =>
        permSum_not_sameCycle_lr x₁⁻¹ x₂⁻¹ (y₁ a) (z₂⁻¹ u₂) h.symm
      exact (sameCycle_mul_swap_other (permSum x₁⁻¹ x₂⁻¹) ha1 ha2).mpr
        ((hps_sc_inl _ _ _ _).mpr ((hsc_inv_iff _ _ _).mpr hab))
  · intro w; rw [hy_eq, permSum_oL_inl]
  · intro a b hab; rw [hy_eq]; exact (hps_sc_inl y₁ y₂ a b).mpr hab

/-- Helper: attach a star of `r` white leaves of degree `m` (`r ≥ 1`) onto a tracked `z`-vertex. -/
private lemma star_m_multiTree (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    HasMultiTree (r * m) (Multiset.replicate r m) {r * m} := by
  apply universal_multiTree (r + 1)
  · simp
  · exact Multiset.card_pos.mp (by simp; omega)
  · exact Multiset.singleton_ne_zero _
  · intro x hx; rw [Multiset.mem_replicate] at hx; omega
  · intro y hy; rw [Multiset.mem_singleton.mp hy]; exact Nat.mul_pos hr hm
  · simp [Multiset.sum_replicate, smul_eq_mul]
  · simp
  · set g := (Multiset.replicate r m + {r * m}).gcd
    have hgm : g ∣ m := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    have hgle : g ≤ m := dvd_le_of_pos hm hgm
    have hmul : g * r ≤ m * r := Nat.mul_le_mul_right r hgle
    simp only [Multiset.card_replicate, Multiset.card_singleton, Nat.add_sub_cancel]
    have : m * r = r * m := mul_comm m r; omega

/-- Helper: `lift_opA` iterated `t` times on a two-face map at `u₀` increases both `oL y u₀`
    and `oL z u₀` by `t`, preserving BOTH face sizes and all `z`/`x` cycle structure! -/
private lemma two_face_boost_at_u0 (t : ℕ) :
    ∀ {d f₁ f₂ s w₀ v₀ : ℕ} {B_rem C_rem : Multiset ℕ},
    (∃ (x y z : Perm (Fin d)) (uF1 uF2 : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w₀ ::ₘ B_rem ∧ fullCycleType z = v₀ ::ₘ C_rem ∧
      oL y uF2 = w₀ ∧ oL z uF2 = v₀ ∧ z.SameCycle uF2 uF1 ∧
      oL x (y uF1) = f₁ ∧ oL x (y uF2) = f₂ ∧ ¬ x.SameCycle (y uF1) (y uF2)) →
    ∃ (x y z : Perm (Fin (d + t))) (uF1 uF2 : Fin (d + t)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate (s + t) 1 ∧
      fullCycleType y = (w₀ + t) ::ₘ B_rem ∧ fullCycleType z = (v₀ + t) ::ₘ C_rem ∧
      oL y uF2 = w₀ + t ∧ oL z uF2 = v₀ + t ∧ z.SameCycle uF2 uF1 ∧
      oL x (y uF1) = f₁ ∧ oL x (y uF2) = f₂ ∧ ¬ x.SameCycle (y uF1) (y uF2) := by
  induction t with
  | zero => intro d f₁ f₂ s w₀ v₀ B_rem C_rem h; simpa using h
  | succ t ih =>
    intro d f₁ f₂ s w₀ v₀ B_rem C_rem h
    rcases ih h with ⟨x, y, z, uF1, uF2, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hzsc, hxf1, hxf2, hnx⟩
    rcases lift_opA hxyz htr uF2 with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
    have hx_pres := lift_opA_x_pres (x := x) (y := y) uF2
    let τ := swap uF2.succ (0 : Fin (d + t + 1))
    let x' := τ * ext0 x * τ
    let y' := τ * ext0 y
    let z' := ext0 z * τ
    have hfx_eq : fullCycleType x' = f₁ ::ₘ f₂ ::ₘ Multiset.replicate (s + (t + 1)) 1 := by
      change fullCycleType x' = fullCycleType x + {1} at hfx'
      rw [hfx', hfx, Multiset.cons_add, Multiset.cons_add, add_comm (Multiset.replicate _ 1) {1},
        Multiset.singleton_add, ← Multiset.replicate_succ, Nat.add_assoc]
    have hfy_eq : fullCycleType y' = (w₀ + (t + 1)) ::ₘ B_rem := by
      change fullCycleType y' + {oL y uF2} = fullCycleType y + {oL y uF2 + 1} at hfy'
      rw [hfy, hyu] at hfy'
      have h2 : fullCycleType y' + {w₀ + t} = ((w₀ + (t + 1)) ::ₘ B_rem) + {w₀ + t} := by
        rw [hfy', show w₀ + t + 1 = w₀ + (t + 1) by omega]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz_eq : fullCycleType z' = (v₀ + (t + 1)) ::ₘ C_rem := by
      change fullCycleType z' + {oL z uF2} = fullCycleType z + {oL z uF2 + 1} at hfz'
      rw [hfz, hzu] at hfz'
      have h2 : fullCycleType z' + {v₀ + t} = ((v₀ + (t + 1)) ::ₘ C_rem) + {v₀ + t} := by
        rw [hfz', show v₀ + t + 1 = v₀ + (t + 1) by omega]; simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    refine ⟨x', y', z', uF1.succ, uF2.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
      by rw [(hy_same uF2 (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_same uF2 (SameCycle.refl _ _)).1, hzu]; omega,
      (hz_same uF1 hzsc).2,
      by rw [hx_pres.1 uF1, hxf1],
      by rw [hx_pres.1 uF2, hxf2],
      by rw [hx_pres.2 uF1 uF2]; exact hnx⟩

/-- Attach an arbitrary list `L : List (ℕ × ℕ)` of `(r1, r2)` counts of `m`-leaves onto distinct
    `z`-cycles `1, ..., L.length` of `dk_matched_base k m` (`L.length < k`), leaving `z`-cycle `0`
    (with its `uF1 0, uF2 0` darts) completely intact (degree `m`) and boosting `f1` by `∑ r1`,
    `f2` by `∑ r2`, `y` by `∑ (r1 + r2)` copies of `m`! -/
private lemma dk_attach_list_z (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (L : List (ℕ × ℕ)) (hLk : L.length < k) :
    ∃ (x y z : Perm (Fin (k * m + (L.map (fun p => p.1 + p.2)).sum * m)))
      (uF1 uF2 uY1 : Fin (k * m + (L.map (fun p => p.1 + p.2)).sum * m)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (k + (L.map Prod.fst).sum) ::ₘ (k + (L.map Prod.snd).sum) ::ₘ
        Multiset.replicate (k * (m - 2) + (L.map (fun p => p.1 + p.2)).sum * (m - 1)) 1 ∧
      fullCycleType y = Multiset.replicate (k + (L.map (fun p => p.1 + p.2)).sum) m ∧
      fullCycleType z = m ::ₘ ((L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) +
        Multiset.replicate (k - 1 - L.length) m) ∧
      oL z uF1 = m ∧ oL z uF2 = m ∧ z.SameCycle uF2 uF1 ∧
      oL x (y uF1) = k + (L.map Prod.fst).sum ∧
      oL x (y uF2) = k + (L.map Prod.snd).sum ∧
      ¬ x.SameCycle (y uF1) (y uF2) ∧
      oL y uY1 = m ∧ oL y uF2 = m ∧ y.SameCycle uF2 uY1 ∧
      x.SameCycle (y uF1) (y uY1) := by
  -- Prove a stronger invariant tracking ALL remaining indices `i ≥ n` (`0` and `n + 1..k - 1`) plus `uY1`!
  suffices hinv : ∀ (L : List (ℕ × ℕ)) (hLk : L.length < k),
      ∃ (x y z : Perm (Fin (k * m + (L.map (fun p => p.1 + p.2)).sum * m)))
        (uF1 uF2 : Fin k → Fin (k * m + (L.map (fun p => p.1 + p.2)).sum * m))
        (uY1 : Fin (k * m + (L.map (fun p => p.1 + p.2)).sum * m)),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = (k + (L.map Prod.fst).sum) ::ₘ (k + (L.map Prod.snd).sum) ::ₘ
          Multiset.replicate (k * (m - 2) + (L.map (fun p => p.1 + p.2)).sum * (m - 1)) 1 ∧
        fullCycleType y = Multiset.replicate (k + (L.map (fun p => p.1 + p.2)).sum) m ∧
        fullCycleType z = m ::ₘ ((L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) +
          Multiset.replicate (k - 1 - L.length) m) ∧
        (∀ i : Fin k, (i.val = 0 ∨ L.length < i.val) →
          oL z (uF1 i) = m ∧ oL z (uF2 i) = m ∧ z.SameCycle (uF2 i) (uF1 i) ∧
          oL x (y (uF1 i)) = k + (L.map Prod.fst).sum ∧
          oL x (y (uF2 i)) = k + (L.map Prod.snd).sum ∧
          ¬ x.SameCycle (y (uF1 i)) (y (uF2 i))) ∧
        (∀ i j : Fin k, (i.val = 0 ∨ L.length < i.val) → (j.val = 0 ∨ L.length < j.val) →
          i ≠ j → ¬ z.SameCycle (uF1 i) (uF1 j)) ∧
        (∀ i j : Fin k, (i.val = 0 ∨ L.length < i.val) → (j.val = 0 ∨ L.length < j.val) →
          x.SameCycle (y (uF1 i)) (y (uF1 j)) ∧ x.SameCycle (y (uF2 i)) (y (uF2 j))) ∧
        oL y uY1 = m ∧ oL y (uF2 ⟨0, by omega⟩) = m ∧ y.SameCycle (uF2 ⟨0, by omega⟩) uY1 ∧
        x.SameCycle (y (uF1 ⟨0, by omega⟩)) (y uY1) by
    rcases hinv L hLk with ⟨x, y, z, uF1, uF2, uY1, hxyz, htr, hfx, hfy, hfz, htrk, _, _, hy1, hy2, hysc, hxy1⟩
    have h0 := htrk ⟨0, by omega⟩ (Or.inl rfl)
    exact ⟨x, y, z, uF1 ⟨0, by omega⟩, uF2 ⟨0, by omega⟩, uY1, hxyz, htr, hfx, hfy, hfz,
      h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2, hy1, hy2, hysc, hxy1⟩
  intro L
  induction L with
  | nil =>
    intro _
    generalize h_eq : k * m + (List.map (fun p : ℕ × ℕ => p.1 + p.2) []).sum * m = d'
    have h_d' : d' = k * m := by simp [← h_eq]
    subst h_d'
    simp only [List.map_nil, List.sum_nil, zero_mul, add_zero, List.length_nil, Nat.sub_zero,
      Multiset.coe_nil, zero_add]
    rcases dk_matched_base k m hk hm with ⟨x, y, z, uF1, uF2, hxyz, htr, hfx, hfy, hfz, hz, hx, hdz, hsx, j0, hj0_y1, hj0_y2, hj0_sc⟩
    refine ⟨x, y, z, uF1, uF2, uF1 j0, hxyz, htr, hfx, hfy, ?_, ?_, ?_, ?_,
      hj0_y1, hj0_y2, hj0_sc, (hsx ⟨0, by omega⟩ j0).1⟩
    · rw [hfz, ← Multiset.replicate_succ]; congr 1; omega
    · intro i _; exact ⟨(hz i).1, (hz i).2.1, (hz i).2.2, (hx i).1, (hx i).2.1, (hx i).2.2⟩
    · intro i j _ _ hij; exact hdz i j hij
    · intro i j _ _; exact hsx i j
  | cons hd tl ih =>
    intro hLk
    rcases hd with ⟨r1, r2⟩
    have htl_k : tl.length < k := by simp only [List.length_cons] at hLk; omega
    let n := tl.length
    let S := (tl.map (fun p => p.1 + p.2)).sum
    let S1 := (tl.map Prod.fst).sum
    let S2 := (tl.map Prod.snd).sum
    let d0 := k * m + S * m
    rcases ih htl_k with ⟨x0, y0, z0, uF1, uF2, uY1, hxyz0, htr0, hfx0, hfy0, hfz0, htrk0, hdz0, hsx0,
      hy1_0, hy2_0, hysc_0, hxy1_0⟩
    let idx : Fin k := ⟨n + 1, by simp only [List.length_cons] at hLk; omega⟩
    have hidx_ok : idx.val = 0 ∨ n < idx.val := Or.inr (by change n < n + 1; omega)
    have hidx_t := htrk0 idx hidx_ok
    have hfz0_split : fullCycleType z0 = m ::ₘ (m ::ₘ ((tl.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) +
        Multiset.replicate (k - 1 - (n + 1)) m)) := by
      rw [hfz0]
      have hrep : Multiset.replicate (k - 1 - n) m = m ::ₘ Multiset.replicate (k - 1 - (n + 1)) m := by
        rw [← Multiset.replicate_succ]; congr 1; simp only [List.length_cons] at hLk; omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    -- Step A: attach `r1` leaves onto `idx` on face F1 (if r1 > 0)
    have hstep1 : ∃ (x1 y1 z1 : Perm (Fin (d0 + r1 * m)))
        (vF1 vF2 : Fin k → Fin (d0 + r1 * m)) (vY1 : Fin (d0 + r1 * m)),
        x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
        fullCycleType x1 = (k + S1 + r1) ::ₘ (k + S2) ::ₘ
          Multiset.replicate (k * (m - 2) + S * (m - 1) + r1 * (m - 1)) 1 ∧
        fullCycleType y1 = Multiset.replicate (k + S + r1) m ∧
        fullCycleType z1 = ((1 + r1) * m) ::ₘ (m ::ₘ ((tl.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) +
          Multiset.replicate (k - 1 - (n + 1)) m)) ∧
        oL z1 (vF2 idx) = (1 + r1) * m ∧ oL x1 (y1 (vF2 idx)) = k + S2 ∧
        (∀ i : Fin k, (i.val = 0 ∨ n + 1 < i.val) →
          oL z1 (vF1 i) = m ∧ oL z1 (vF2 i) = m ∧ z1.SameCycle (vF2 i) (vF1 i) ∧
          oL x1 (y1 (vF1 i)) = k + S1 + r1 ∧ oL x1 (y1 (vF2 i)) = k + S2 ∧
          ¬ x1.SameCycle (y1 (vF1 i)) (y1 (vF2 i)) ∧
          ¬ z1.SameCycle (vF2 idx) (vF1 i) ∧ ¬ z1.SameCycle (vF2 idx) (vF2 i) ∧
          x1.SameCycle (y1 (vF2 idx)) (y1 (vF2 i))) ∧
        (∀ i j : Fin k, (i.val = 0 ∨ n + 1 < i.val) → (j.val = 0 ∨ n + 1 < j.val) →
          i ≠ j → ¬ z1.SameCycle (vF1 i) (vF1 j)) ∧
        (∀ i j : Fin k, (i.val = 0 ∨ n + 1 < i.val) → (j.val = 0 ∨ n + 1 < j.val) →
          x1.SameCycle (y1 (vF1 i)) (y1 (vF1 j)) ∧ x1.SameCycle (y1 (vF2 i)) (y1 (vF2 j))) ∧
        oL y1 vY1 = m ∧ oL y1 (vF2 ⟨0, by omega⟩) = m ∧ y1.SameCycle (vF2 ⟨0, by omega⟩) vY1 ∧
        x1.SameCycle (y1 (vF1 ⟨0, by omega⟩)) (y1 vY1) := by
      by_cases hr1 : r1 = 0
      · subst hr1
        generalize h_eq : d0 + 0 * m = d'
        have h_d' : d' = d0 := by simp [← h_eq]
        subst h_d'
        refine ⟨x0, y0, z0, uF1, uF2, uY1, hxyz0, htr0,
          by simp only [zero_mul, add_zero]; exact hfx0,
          by simp only [add_zero]; exact hfy0,
          by simpa using hfz0_split, by simpa using hidx_t.2.1, hidx_t.2.2.2.2.1, ?_, ?_, ?_,
          hy1_0, hy2_0, hysc_0, hxy1_0⟩
        · intro i hi
          have hi0 : i.val = 0 ∨ n < i.val := by rcases hi with h | h; exact Or.inl h; exact Or.inr (by omega)
          have hti := htrk0 i hi0
          have hne : idx ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp [idx] at this; rcases hi with h0 | hgt <;> omega
          have hdz_i := hdz0 idx i hidx_ok hi0 hne
          refine ⟨hti.1, hti.2.1, hti.2.2.1, by simpa using hti.2.2.2.1, hti.2.2.2.2.1, hti.2.2.2.2.2,
            fun h => hdz_i (hidx_t.2.2.1.symm.trans h),
            fun h => hdz_i (hidx_t.2.2.1.symm.trans (h.trans hti.2.2.1)),
            (hsx0 idx i hidx_ok hi0).2⟩
        · intro i j hi hj hij
          exact hdz0 i j (by rcases hi with h | h; exact Or.inl h; exact Or.inr (by omega))
            (by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega)) hij
        · intro i j hi hj
          exact hsx0 i j (by rcases hi with h | h; exact Or.inl h; exact Or.inr (by omega))
            (by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega))
      · have hr1_pos : 1 ≤ r1 := by omega
        have hfx0_sw : fullCycleType x0 = (k + S2) ::ₘ (k + S1) ::ₘ
            Multiset.replicate (k * (m - 2) + S * (m - 1)) 1 := by rw [hfx0, Multiset.cons_swap]
        have hstar := star_m_multiTree r1 m hr1_pos (by omega)
        rcases glue_multiTree_at_z_track x0 y0 z0 (uF1 idx) hxyz0 htr0 hfx0_sw hfy0 hfz0_split
            hidx_t.1 hidx_t.2.2.2.1 hstar with
          ⟨x1, y1, z1, hfx1, hfy1, hfz1, hxyz1, htr1, hzsc1, hznsc1, hzoL_o, hzoL_s, hxoL_o, hxoL_s, hxsc1, hyoL1, hysc1⟩
        let emb : Fin d0 → Fin (d0 + r1 * m) := fun u => finSumFinEquiv (Sum.inl u)
        have hcard_r1 : (Multiset.replicate r1 m).card + (0 : Multiset ℕ).card = r1 := by simp
        have hsub_r1 : r1 * m - r1 = r1 * (m - 1) := by
          calc r1 * m - r1 = r1 * ((m - 1) + 1) - r1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
            _ = r1 * (m - 1) := by ring_nf; omega
        rw [hcard_r1, hsub_r1] at hfx1
        rw [Multiset.cons_swap] at hfx1
        rw [← Multiset.replicate_add] at hfy1
        rw [add_zero, show m + r1 * m = (1 + r1) * m by ring] at hfz1
        refine ⟨x1, y1, z1, fun i => emb (uF1 i), fun i => emb (uF2 i), emb uY1, hxyz1, htr1, hfx1, hfy1, hfz1,
          (hzoL_s (uF2 idx) hidx_t.2.2.1.symm).trans (by ring),
          (hxoL_o (uF2 idx) hidx_t.2.2.2.2.2).1.trans hidx_t.2.2.2.2.1, ?_, ?_, ?_,
          (hyoL1 uY1).trans hy1_0, (hyoL1 (uF2 ⟨0, by omega⟩)).trans hy2_0,
          hysc1 _ _ hysc_0, hxsc1 _ _ hxy1_0⟩
        · intro i hi
          have hi0 : i.val = 0 ∨ n < i.val := by rcases hi with h | h; exact Or.inl h; exact Or.inr (by omega)
          have hti := htrk0 i hi0
          have hne : idx ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp [idx] at this; rcases hi with h0 | hgt <;> omega
          have hdz_i : ¬ z0.SameCycle (uF1 idx) (uF1 i) := hdz0 idx i hidx_ok hi0 hne
          have hdz_i2 : ¬ z0.SameCycle (uF1 idx) (uF2 i) := fun h => hdz_i (h.trans hti.2.2.1)
          have hsx_i := hsx0 idx i hidx_ok hi0
          have hnx_i2 : ¬ x0.SameCycle (y0 (uF1 idx)) (y0 (uF2 i)) := fun h =>
            hidx_t.2.2.2.2.2 (h.trans hsx_i.2.symm)
          refine ⟨(hzoL_o (uF1 i) hdz_i).trans hti.1,
            (hzoL_o (uF2 i) hdz_i2).trans hti.2.1,
            hzsc1 _ _ hti.2.2.1,
            (hxoL_s (uF1 i) hsx_i.1).1.trans (by rw [hcard_r1]),
            (hxoL_o (uF2 i) hnx_i2).1.trans hti.2.2.2.2.1,
            fun h => (hxoL_o (uF2 i) hnx_i2).2 ((hxoL_s (uF1 i) hsx_i.1).2.trans h),
            fun h => by
              have hsc_idx := hzsc1 _ _ hidx_t.2.2.1
              have hsc1 := hsc_idx.symm.trans h
              have h_oL := oL_of_sameCycle hsc1
              rw [hzoL_s (uF1 idx) (SameCycle.refl _ _), (hzoL_o (uF1 i) hdz_i).trans hti.1] at h_oL
              have hmul_eq : m + r1 * m = (1 + r1) * m := by ring
              have : 2 * m ≤ (1 + r1) * m := Nat.mul_le_mul_right m (by omega)
              clear * - h_oL hmul_eq this hm; omega,
            fun h => by
              have hsc_idx := hzsc1 _ _ hidx_t.2.2.1
              have hsc1 := hsc_idx.symm.trans h
              have h_oL := oL_of_sameCycle hsc1
              rw [hzoL_s (uF1 idx) (SameCycle.refl _ _), (hzoL_o (uF2 i) hdz_i2).trans hti.2.1] at h_oL
              have hmul_eq : m + r1 * m = (1 + r1) * m := by ring
              have : 2 * m ≤ (1 + r1) * m := Nat.mul_le_mul_right m (by omega)
              clear * - h_oL hmul_eq this hm; omega,
            hxsc1 _ _ hsx_i.2⟩
        · intro i j hi hj hij
          have hi0 : i.val = 0 ∨ n < i.val := by rcases hi with h | h; exact Or.inl h; exact Or.inr (by omega)
          have hj0 : j.val = 0 ∨ n < j.val := by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega)
          have hnei : idx ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp [idx] at this; rcases hi with h0 | hgt <;> omega
          have hnej : idx ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp [idx] at this; rcases hj with h0 | hgt <;> omega
          exact hznsc1 _ _ (hdz0 idx i hidx_ok hi0 hnei) (hdz0 idx j hidx_ok hj0 hnej) (hdz0 i j hi0 hj0 hij)
        · intro i j hi hj
          have hi0 : i.val = 0 ∨ n < i.val := by rcases hi with h | h; exact Or.inl h; exact Or.inr (by omega)
          have hj0 : j.val = 0 ∨ n < j.val := by rcases hj with h | h; exact Or.inl h; exact Or.inr (by omega)
          have hs := hsx0 i j hi0 hj0
          exact ⟨hxsc1 _ _ hs.1, hxsc1 _ _ hs.2⟩
    -- Step B: attach `r2` leaves onto `idx` on face F2 (if r2 > 0)
    rcases hstep1 with ⟨x1, y1, z1, vF1, vF2, vY1, hxyz1, htr1, hfx1, hfy1, hfz1, hzu1, hxu1, htrk1, hdz1, hsx1,
      hy1_1, hy2_1, hysc_1, hxy1_1⟩
    have hdim_eq : d0 + r1 * m + r2 * m = k * m + ((r1 + r2) + S) * m := by dsimp [d0]; ring
    have hfin_cast : ∀ {dA dB : ℕ} (h : dA = dB),
        (∃ (x y z : Perm (Fin dA)) (wF1 wF2 : Fin k → Fin dA) (wY1 : Fin dA),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = (k + (r1 + S1)) ::ₘ (k + (r2 + S2)) ::ₘ
            Multiset.replicate (k * (m - 2) + ((r1 + r2) + S) * (m - 1)) 1 ∧
          fullCycleType y = Multiset.replicate (k + ((r1 + r2) + S)) m ∧
          fullCycleType z = m ::ₘ (((1 + r1 + r2) * m) ::ₘ (tl.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) +
            Multiset.replicate (k - 1 - (n + 1)) m) ∧
          (∀ i : Fin k, (i.val = 0 ∨ n + 1 < i.val) →
            oL z (wF1 i) = m ∧ oL z (wF2 i) = m ∧ z.SameCycle (wF2 i) (wF1 i) ∧
            oL x (y (wF1 i)) = k + (r1 + S1) ∧ oL x (y (wF2 i)) = k + (r2 + S2) ∧
            ¬ x.SameCycle (y (wF1 i)) (y (wF2 i))) ∧
          (∀ i j : Fin k, (i.val = 0 ∨ n + 1 < i.val) → (j.val = 0 ∨ n + 1 < j.val) →
            i ≠ j → ¬ z.SameCycle (wF1 i) (wF1 j)) ∧
          (∀ i j : Fin k, (i.val = 0 ∨ n + 1 < i.val) → (j.val = 0 ∨ n + 1 < j.val) →
            x.SameCycle (y (wF1 i)) (y (wF1 j)) ∧ x.SameCycle (y (wF2 i)) (y (wF2 j))) ∧
          oL y wY1 = m ∧ oL y (wF2 ⟨0, by omega⟩) = m ∧ y.SameCycle (wF2 ⟨0, by omega⟩) wY1 ∧
          x.SameCycle (y (wF1 ⟨0, by omega⟩)) (y wY1)) →
        ∃ (x y z : Perm (Fin dB)) (wF1 wF2 : Fin k → Fin dB) (wY1 : Fin dB),
          x * y * z = 1 ∧ Transitive x y z ∧
          fullCycleType x = (k + (r1 + S1)) ::ₘ (k + (r2 + S2)) ::ₘ
            Multiset.replicate (k * (m - 2) + ((r1 + r2) + S) * (m - 1)) 1 ∧
          fullCycleType y = Multiset.replicate (k + ((r1 + r2) + S)) m ∧
          fullCycleType z = m ::ₘ (((1 + r1 + r2) * m) ::ₘ (tl.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) +
            Multiset.replicate (k - 1 - (n + 1)) m) ∧
          (∀ i : Fin k, (i.val = 0 ∨ n + 1 < i.val) →
            oL z (wF1 i) = m ∧ oL z (wF2 i) = m ∧ z.SameCycle (wF2 i) (wF1 i) ∧
            oL x (y (wF1 i)) = k + (r1 + S1) ∧ oL x (y (wF2 i)) = k + (r2 + S2) ∧
            ¬ x.SameCycle (y (wF1 i)) (y (wF2 i))) ∧
          (∀ i j : Fin k, (i.val = 0 ∨ n + 1 < i.val) → (j.val = 0 ∨ n + 1 < j.val) →
            i ≠ j → ¬ z.SameCycle (wF1 i) (wF1 j)) ∧
          (∀ i j : Fin k, (i.val = 0 ∨ n + 1 < i.val) → (j.val = 0 ∨ n + 1 < j.val) →
            x.SameCycle (y (wF1 i)) (y (wF1 j)) ∧ x.SameCycle (y (wF2 i)) (y (wF2 j))) ∧
          oL y wY1 = m ∧ oL y (wF2 ⟨0, by omega⟩) = m ∧ y.SameCycle (wF2 ⟨0, by omega⟩) wY1 ∧
          x.SameCycle (y (wF1 ⟨0, by omega⟩)) (y wY1) := by
      intro dA dB h; subst h; exact id
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    apply hfin_cast hdim_eq
    by_cases hr2 : r2 = 0
    · subst hr2
      generalize h_eq : d0 + r1 * m + 0 * m = d'
      have h_d' : d' = d0 + r1 * m := by simp [← h_eq]
      subst h_d'
      refine ⟨x1, y1, z1, vF1, vF2, vY1, hxyz1, htr1, ?_, ?_, ?_, ?_, hdz1, hsx1, hy1_1, hy2_1, hysc_1, hxy1_1⟩
      · rw [hfx1]; congr 1; omega; congr 1; omega; congr 1; ring
      · rw [hfy1]; congr 1; omega
      · rw [hfz1]; simp only [add_zero, ← Multiset.singleton_add]; abel
      · intro i hi; have hti := htrk1 i hi
        exact ⟨hti.1, hti.2.1, hti.2.2.1, by rw [hti.2.2.2.1]; omega, by rw [hti.2.2.2.2.1]; omega, hti.2.2.2.2.2.1⟩
    · have hr2_pos : 1 ≤ r2 := by omega
      have hstar := star_m_multiTree r2 m hr2_pos (by omega)
      rcases glue_multiTree_at_z_track x1 y1 z1 (vF2 idx) hxyz1 htr1 hfx1 hfy1 hfz1 hzu1 hxu1 hstar with
        ⟨x2, y2, z2, hfx2, hfy2, hfz2, hxyz2, htr2, hzsc2, hznsc2, hzoL_o, _, hxoL_o, hxoL_s, hxsc2, hyoL2, hysc2⟩
      let emb : Fin (d0 + r1 * m) → Fin (d0 + r1 * m + r2 * m) := fun u => finSumFinEquiv (Sum.inl u)
      have hcard_r2 : (Multiset.replicate r2 m).card + (0 : Multiset ℕ).card = r2 := by simp
      have hsub_r2 : r2 * m - r2 = r2 * (m - 1) := by
        calc r2 * m - r2 = r2 * ((m - 1) + 1) - r2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
          _ = r2 * (m - 1) := by ring_nf; omega
      rw [hcard_r2, hsub_r2] at hfx2
      rw [← Multiset.replicate_add] at hfy2
      refine ⟨x2, y2, z2, fun i => emb (vF1 i), fun i => emb (vF2 i), emb vY1, hxyz2, htr2, ?_, ?_, ?_, ?_, ?_, ?_,
        (hyoL2 vY1).trans hy1_1, (hyoL2 (vF2 ⟨0, by omega⟩)).trans hy2_1,
        hysc2 _ _ hysc_1, hxsc2 _ _ hxy1_1⟩
      · rw [hfx2]; congr 1; omega; congr 1; omega; congr 1; ring
      · rw [hfy2]; congr 1; omega
      · rw [hfz2, add_zero, show (1 + r1) * m + r2 * m = (1 + r1 + r2) * m by ring]
        simp only [← Multiset.singleton_add]; abel
      · intro i hi
        have hti := htrk1 i hi
        have hnx_i1 : ¬ x1.SameCycle (y1 (vF2 idx)) (y1 (vF1 i)) := fun h =>
          hti.2.2.2.2.2.1 (h.symm.trans hti.2.2.2.2.2.2.2.2)
        refine ⟨(hzoL_o (vF1 i) hti.2.2.2.2.2.2.1).trans hti.1,
          (hzoL_o (vF2 i) hti.2.2.2.2.2.2.2.1).trans hti.2.1,
          hzsc2 _ _ hti.2.2.1,
          ((hxoL_o (vF1 i) hnx_i1).1.trans hti.2.2.2.1).trans (by omega),
          ((hxoL_s (vF2 i) hti.2.2.2.2.2.2.2.2).1.trans (by rw [hcard_r2])).trans (by omega),
          fun h => (hxoL_o (vF1 i) hnx_i1).2 ((hxoL_s (vF2 i) hti.2.2.2.2.2.2.2.2).2.trans h.symm)⟩
      · intro i j hi hj hij
        exact hznsc2 _ _ (htrk1 i hi).2.2.2.2.2.2.1 (htrk1 j hj).2.2.2.2.2.2.1 (hdz1 i j hi hj hij)
      · intro i j hi hj
        have hs := hsx1 i j hi hj
        exact ⟨hxsc2 _ _ hs.1, hxsc2 _ _ hs.2⟩

private lemma fullCycleType_sum {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have := cycleType_sum_le p; omega

/-- Thin wrapper around `glue_multiTree_at_z_track` matching `glue_multiTree_at_z_core`. -/
private lemma glue_multiTree_at_z_core {d₁ d₂ f₁ f₂ s₁ v₀ v_t : ℕ}
    {B₁ C₁_rem B_t C_t : Multiset ℕ}
    (x₁ y₁ z₁ : Perm (Fin d₁)) (u₀ : Fin d₁)
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (htr₁ : Transitive x₁ y₁ z₁)
    (hfx₁ : fullCycleType x₁ = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s₁ 1)
    (hfy₁ : fullCycleType y₁ = B₁)
    (hfz₁ : fullCycleType z₁ = v₀ ::ₘ C₁_rem)
    (hzu₀ : oL z₁ u₀ = v₀) (hxyu₀ : oL x₁ (y₁ u₀) = f₂)
    (ht : HasMultiTree d₂ B_t (v_t ::ₘ C_t)) :
    ∃ (x y z : Perm (Fin (d₁ + d₂))),
      fullCycleType x = f₁ ::ₘ (f₂ + (B_t.card + C_t.card)) ::ₘ
        Multiset.replicate (s₁ + (d₂ - (B_t.card + C_t.card))) 1 ∧
      fullCycleType y = B₁ + B_t ∧
      fullCycleType z = (v₀ + v_t) ::ₘ (C₁_rem + C_t) ∧
      x * y * z = 1 ∧ Transitive x y z ∧
      (∀ w₀ : Fin d₁, ¬ z₁.SameCycle u₀ w₀ → ¬ x₁.SameCycle (y₁ u₀) (y₁ w₀) →
        oL z (finSumFinEquiv (Sum.inl w₀)) = oL z₁ w₀ ∧
        oL x (y (finSumFinEquiv (Sum.inl w₀))) = oL x₁ (y₁ w₀)) := by
  rcases glue_multiTree_at_z_track x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxyu₀ ht with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _, _, hzo, _, hxo, _, _, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, fun w₀ hz hx => ⟨hzo w₀ hz, (hxo w₀ hx).1⟩⟩



-- ============================================================================
-- Section 2: Lightweight Digon / Star Peel / EdgeAt-Shift / (2,2)-Split
-- ============================================================================

/-- Star-peel at `v`: peels `p - 1` elements `B_leaves` from `B \ {1}` onto `v ∈ C`,
    using `edgeAt_lift_digon_z` (no `multi_tree_digon`!) + star `universal_multiTree` +
    `glue_multiTree_at_z_core`. -/
private lemma star_peel_at_v {d p q s v : ℕ} {Bno1 B_leaves B_rem Cp0 : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_sp : B_leaves + B_rem = Bno1)
    (hBl_card : B_leaves.card = p - 1) (_hBr_ne : B_rem ≠ 0)
    (hBC : Bno1.card + 1 + (Cp0.card + 1) = p + q)
    (hB_ge2 : ∀ x ∈ Bno1, 2 ≤ x) (hC_ge2 : ∀ y ∈ Cp0, 2 ≤ y)
    (hB_sum : 1 + Bno1.sum = d) (hC_sum : v + Cp0.sum = d)
    (hv_ge : B_leaves.sum + 2 ≤ v) (hd_ge : B_leaves.sum + q + 1 ≤ d)
    (hbx3 : ∃ bx ∈ B_rem, 3 ≤ bx ∨ 3 ≤ v - B_leaves.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ Bno1 ∧
      fullCycleType z = v ::ₘ Cp0 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hbx3 with ⟨bx, hbx_mem, hbx_cond⟩
  have hBs : B_leaves.sum + B_rem.sum = Bno1.sum := by
    have := congrArg Multiset.sum hB_sp; rwa [Multiset.sum_add] at this
  have hBc : B_leaves.card + B_rem.card = Bno1.card := by
    have := congrArg Multiset.card hB_sp; rwa [Multiset.card_add] at this
  have hbx_ge2 : 2 ≤ bx := hB_ge2 bx (hB_sp ▸ Multiset.mem_add.mpr (Or.inr hbx_mem))
  have hBre_card : (B_rem.erase bx).card + 1 = B_rem.card := Multiset.card_erase_add_one hbx_mem
  have hBre_sum : (B_rem.erase bx).sum + bx = B_rem.sum := by
    have := Multiset.sum_erase hbx_mem; omega
  set S := B_leaves.sum
  have hE1 : HasMultiTreeEdgeAt (d - S - 1)
      ((bx - 1) ::ₘ 1 ::ₘ B_rem.erase bx) ((v - S - 1) ::ₘ Cp0) (bx - 1) (v - S - 1) := by
    apply universal_multiTree_edgeAt
    · simp only [Multiset.card_cons]; clear * - hBC hBc hBl_card hBre_card hp3 hpq; omega
    · clear * - hbx_ge2; omega
    · clear * - hv_ge; omega
    · clear * - hbx_ge2 hv_ge hbx_cond; omega
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hB_ge2 x (hB_sp ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hx'))); omega
    · intro y hy; have := hC_ge2 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hB_sum hBs hBre_sum hbx_ge2 hd_ge; omega
    · clear * - hC_sum hv_ge hd_ge; omega
    · simp only [Multiset.card_cons]; clear * - hBC hBc hBl_card hBre_card hd_ge hp3; omega
    · exact Or.inl (Multiset.mem_cons_self _ _)
  rcases edgeAt_lift_digon_z hE1 with ⟨x₁, y₁, z₁, u₀, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hzu₀, hxu₀⟩
  have hcard_q : (1 ::ₘ B_rem.erase bx).card + Cp0.card + 1 = q := by
    simp only [Multiset.card_cons]; clear * - hBC hBc hBl_card hBre_card hp3; omega
  rw [hcard_q] at hfx₁
  have hBl_ne : B_leaves ≠ 0 := Multiset.card_pos.mp (by clear * - hBl_card hp3; omega)
  have hS_ge : 2 * (p - 1) ≤ S := by
    have h2 : B_leaves.card * 2 ≤ S := multiset_sum_ge_mul_card (s := B_leaves) (m := 2)
      (fun x hx => hB_ge2 x (hB_sp ▸ Multiset.mem_add.mpr (Or.inl hx)))
    clear * - h2 hBl_card; omega
  have hS_pos : 1 ≤ S := by clear * - hS_ge hp3; omega
  have hT_star : HasMultiTree S B_leaves {S} := by
    apply universal_multiTree p
    · simp only [hBl_card, Multiset.card_singleton]; clear * - hp3; omega
    · exact hBl_ne
    · exact Multiset.singleton_ne_zero _
    · intro x hx; have := hB_ge2 x (hB_sp ▸ Multiset.mem_add.mpr (Or.inl hx)); omega
    · intro y hy; rw [Multiset.mem_singleton.mp hy]; exact hS_pos
    · rfl
    · simp
    · set g := (B_leaves + {S}).gcd
      have hge_g : ∀ x ∈ B_leaves, g ≤ x := fun x hx =>
        dvd_le_of_pos (by have := hB_ge2 x (hB_sp ▸ Multiset.mem_add.mpr (Or.inl hx)); omega)
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
      have hmul : B_leaves.card * g ≤ S := multiset_sum_ge_mul_card (s := B_leaves) (m := g) hge_g
      rw [hBl_card] at hmul
      simp only [hBl_card, Multiset.card_singleton]
      have hsub : p - 1 + 1 - 1 = p - 1 := by omega
      rw [hsub]
      have : g * (p - 1) = (p - 1) * g := mul_comm _ _
      clear * - hmul this hp3; omega
  rcases glue_multiTree_at_z_core x₁ y₁ z₁ u₀ hxyz₁ htr₁ hfx₁ hfy₁ hfz₁ hzu₀ hxu₀ hT_star with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _⟩
  apply realizable_cast (by clear * - hd_ge hp3 hpq; omega : (d - S - 1 + 1) + S = d)
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, Multiset.cons_swap]
    have hcp : 1 + (B_leaves.card + (0 : Multiset ℕ).card) = p := by
      simp only [hBl_card, Multiset.card_zero]; clear * - hp3; omega
    rw [hcp]
    have hs_eq : (d - S - 1 - q) + (S - (B_leaves.card + (0 : Multiset ℕ).card)) = s := by
      simp only [hBl_card, Multiset.card_zero]; clear * - hd hd_ge hS_ge hp3 hpq; omega
    rw [hs_eq]
  · rw [hfy, ← hB_sp, show bx - 1 + 1 = bx by clear * - hbx_ge2; omega]
    have hce := Multiset.cons_erase hbx_mem
    calc (bx ::ₘ 1 ::ₘ B_rem.erase bx) + B_leaves
        = 1 ::ₘ (B_leaves + (bx ::ₘ B_rem.erase bx)) := by simp only [← Multiset.singleton_add]; abel
      _ = 1 ::ₘ (B_leaves + B_rem) := by rw [hce]
  · rw [hfz, show v - S - 1 + 1 + S = v by clear * - hv_ge; omega, add_zero]

/-- One `lift_opA` step on a marked-edge multi-tree increases both marked degrees by `1`. -/
private lemma edgeAt_lift_opA {d w v : ℕ} {br cr : Multiset ℕ}
    (ht : HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v) :
    HasMultiTreeEdgeAt (d + 1) ((w + 1) ::ₘ br) ((v + 1) ::ₘ cr) (w + 1) (v + 1) := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hcard : (w ::ₘ br).card + (v ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  have hcard' : ((w + 1) ::ₘ br).card + ((v + 1) ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  rw [hcard] at hfx
  rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * ext0 x * t
  let y' := t * ext0 y
  let z' := ext0 z * t
  have hfx_eq : fullCycleType x' = (br.card + cr.card + 1) ::ₘ Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
    change fullCycleType x' = fullCycleType x + {1} at hfx'
    rw [hfx', hfx, Multiset.cons_add]
    have hrep : Multiset.replicate (d - (br.card + cr.card + 1)) 1 + {1} =
        Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
      have hle : br.card + cr.card + 1 ≤ d := by
        have hsum_x : (fullCycleType x).sum = d := fullCycleType_sum x
        rw [hfx, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hsum_x; omega
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy_eq : fullCycleType y' = (w + 1) ::ₘ br := by
    change fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} at hfy'
    rw [hfy, hyu] at hfy'
    have h2 : fullCycleType y' + {w} = ((w + 1) ::ₘ br) + {w} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz_eq : fullCycleType z' = (v + 1) ::ₘ cr := by
    change fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} at hfz'
    rw [hfz, hzu] at hfz'
    have h2 : fullCycleType z' + {v} = ((v + 1) ::ₘ cr) + {v} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  refine ⟨x', y', z', u.succ, hxyz', htr', ?_, hfy_eq, hfz_eq,
    by rw [(hy_same u (SameCycle.refl _ _)).1, hyu],
    by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]⟩
  rw [hcard']; exact hfx_eq

/-- Iterated `lift_opA` lifts `(w, v)` to `(w + t, v + t)` on `d + t` darts. -/
private lemma edgeAt_shift_iter (t : ℕ) :
    ∀ {d w v : ℕ} {br cr : Multiset ℕ},
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v →
    HasMultiTreeEdgeAt (d + t) ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d w v br cr ht; simpa using ht
  | succ t ih =>
    intro d w v br cr ht
    have h1 := edgeAt_lift_opA (ih ht)
    simpa [Nat.add_assoc] using h1

/-- Marked-edge multi-tree for any `w ≠ v` satisfying the single gcd-cardinality inequality
    `g * (|br| + |cr|) ≤ d - min w v`. -/
private lemma hasMultiTreeEdgeAt_of_ne {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hne : w ≠ v)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w + br.sum = d) (hcsum : v + cr.sum = d)
    (hgcd : ((Int.natAbs ((w : ℤ) - (v : ℤ))) ::ₘ (br + cr)).gcd * (br.card + cr.card) ≤ d - min w v) :
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min w v = w := Nat.min_eq_left (le_of_lt hlt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = v - w := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((v - w) ::ₘ (br + cr)).gcd :=
      multiset_gcd_pos Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : br.card + cr.card + 1 ≤ d - (w - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((v - w) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hw1 hbsum; omega
    have hmt : HasMultiTree (d - w) br ((v - w) ::ₘ cr) := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact hbr_ne
      · exact Multiset.cons_ne_zero
      · exact hbr_pos
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; exact hcr_pos y hy'
      · omega
      · simp only [Multiset.sum_cons]; omega
      · have hcomm : br + ((v - w) ::ₘ cr) = (v - w) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]; exact hgcd
    have he1 : HasMultiTreeEdgeAt (d - (w - 1)) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
      multiTree_to_edge_1v (by omega) (by clear * - hw1 hlt hbsum; omega) hle_d
        (by simpa [show d - (w - 1) - 1 = d - w by omega, show v - w + 1 - 1 = v - w by omega] using hmt)
    have hsh := edgeAt_shift_iter (w - 1) he1
    have h1 : d - (w - 1) + (w - 1) = d := by clear * - hw1 hbsum; omega
    have h2 : 1 + (w - 1) = w := by omega
    have h3 : v - w + 1 + (w - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh
  · have hmin : min w v = v := Nat.min_eq_right (le_of_lt hgt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = w - v := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((w - v) ::ₘ (br + cr)).gcd :=
      multiset_gcd_pos Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : cr.card + br.card + 1 ≤ d - (v - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((w - v) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hv1 hcsum; omega
    have hmt : HasMultiTree (d - v) ((w - v) ::ₘ br) cr := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact Multiset.cons_ne_zero
      · exact hcr_ne
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'; omega; exact hbr_pos x hx'
      · exact hcr_pos
      · simp only [Multiset.sum_cons]; omega
      · omega
      · have hcomm : ((w - v) ::ₘ br) + cr = (w - v) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]
        rwa [show br.card + 1 + cr.card - 1 = br.card + cr.card by omega]
    have he1 : HasMultiTreeEdgeAt (d - (v - 1)) ((w - v + 1) ::ₘ br) (1 ::ₘ cr) (w - v + 1) 1 :=
      multiTree_to_edge_w1 (by omega) (by clear * - hv1 hgt hcsum; omega)
        (by clear * - hle_d; omega)
        (by simpa [show d - (v - 1) - 1 = d - v by omega, show w - v + 1 - 1 = w - v by omega] using hmt)
    have hsh := edgeAt_shift_iter (v - 1) he1
    have h1 : d - (v - 1) + (v - 1) = d := by clear * - hv1 hcsum; omega
    have h2 : w - v + 1 + (v - 1) = w := by omega
    have h3 : 1 + (v - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh

/-- Helper: build a list `L : List (ℕ × ℕ)` of length `n` where every entry has `p.1 + p.2 = c`,
    `(L.map Prod.fst).sum = r1`, and `(L.map Prod.snd).sum = n * c - r1` (for `r1 ≤ n * c`). -/
private lemma exists_split_const_list (n c r1 : ℕ) (hr1 : r1 ≤ n * c) :
    ∃ L : List (ℕ × ℕ), L.length = n ∧
      (∀ p ∈ L, p.1 + p.2 = c) ∧
      (L.map Prod.fst).sum = r1 ∧
      (L.map Prod.snd).sum = n * c - r1 := by
  induction n generalizing r1 with
  | zero => exact ⟨[], rfl, by simp, by simp at hr1 ⊢; omega, by simp⟩
  | succ n ih =>
    let a := min r1 c
    have ha_le : a ≤ c := min_le_right _ _
    have hrem : r1 - a ≤ n * c := by
      have hmul : (n + 1) * c = n * c + c := by ring
      dsimp [a]; omega
    rcases ih (r1 - a) hrem with ⟨L, hlen, hall, hs1, hs2⟩
    refine ⟨(a, c - a) :: L, by simp [hlen], ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only; omega
      · exact hall p hp'
    · simp only [List.map_cons, List.sum_cons, hs1]; dsimp [a]; omega
    · simp only [List.map_cons, List.sum_cons, hs2]
      have hmul : (n + 1) * c = n * c + c := by ring
      dsimp [a]; omega

/-- Helper: attach `r` white `m`-leaves onto `z_0` (already of degree `v₀`) on face `F1`
    and glue an arbitrary `HasMultiTree dT BT (vT ::ₘ CT)` onto `z_0` on face `F2`,
    from a two-face map with tracked `uF1, uF2` on the same `z`-cycle touching opposite faces. -/
private lemma two_face_finish_z0 {d dT f1 f2 s v0 vT r m : ℕ}
    {B0 C0_rem BT CT : Multiset ℕ}
    (x0 y0 z0 : Perm (Fin d)) (uF1 uF2 : Fin d)
    (hxyz0 : x0 * y0 * z0 = 1) (htr0 : Transitive x0 y0 z0)
    (hfx0 : fullCycleType x0 = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1)
    (hfy0 : fullCycleType y0 = B0) (hfz0 : fullCycleType z0 = v0 ::ₘ C0_rem)
    (hzu1 : oL z0 uF1 = v0) (hzu2 : oL z0 uF2 = v0) (hzsc : z0.SameCycle uF2 uF1)
    (hxf1 : oL x0 (y0 uF1) = f1) (hxf2 : oL x0 (y0 uF2) = f2)
    (hnx : ¬ x0.SameCycle (y0 uF1) (y0 uF2))
    (hm1 : 1 ≤ m) (hT : HasMultiTree dT BT (vT ::ₘ CT)) :
    ∃ x y z : Perm (Fin (d + r * m + dT)),
      fullCycleType x = (f1 + r) ::ₘ (f2 + (BT.card + CT.card)) ::ₘ
        Multiset.replicate (s + r * (m - 1) + (dT - (BT.card + CT.card))) 1 ∧
      fullCycleType y = B0 + Multiset.replicate r m + BT ∧
      fullCycleType z = (v0 + r * m + vT) ::ₘ (C0_rem + CT) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hr0 : r = 0
  · subst hr0
    generalize h_eq : d + 0 * m + dT = d'
    have h_d' : d' = d + dT := by simp [← h_eq]
    subst h_d'
    rcases glue_multiTree_at_z_core x0 y0 z0 uF2 hxyz0 htr0 hfx0 hfy0 hfz0 hzu2 hxf2 hT with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _⟩
    exact ⟨x, y, z, by simpa using hfx, by simpa using hfy, by simpa using hfz, hxyz, htr⟩
  · have hr1 : 1 ≤ r := by omega
    have hfx_sw : fullCycleType x0 = f2 ::ₘ f1 ::ₘ Multiset.replicate s 1 := by rw [hfx0, Multiset.cons_swap]
    have hstar := star_m_multiTree r m hr1 hm1
    rcases glue_multiTree_at_z_track x0 y0 z0 uF1 hxyz0 htr0 hfx_sw hfy0 hfz0 hzu1 hxf1 hstar with
      ⟨x1, y1, z1, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, hzoL_s, hxoL_o, _, _, _, _⟩
    have hcard_r : (Multiset.replicate r m).card + (0 : Multiset ℕ).card = r := by simp
    have hsub_r : r * m - r = r * (m - 1) := by
      calc r * m - r = r * ((m - 1) + 1) - r := by rw [Nat.sub_add_cancel hm1]
        _ = r * (m - 1) := by ring_nf; omega
    rw [hcard_r, hsub_r, Multiset.cons_swap] at hfx1
    rw [add_zero] at hfz1
    have hzu2' : oL z1 (finSumFinEquiv (Sum.inl uF2)) = v0 + r * m := hzoL_s uF2 hzsc.symm
    have hxf2' : oL x1 (y1 (finSumFinEquiv (Sum.inl uF2))) = f2 := (hxoL_o uF2 hnx).1.trans hxf2
    rcases glue_multiTree_at_z_core x1 y1 z1 (finSumFinEquiv (Sum.inl uF2))
        hxyz1 htr1 hfx1 hfy1 hfz1 hzu2' hxf2' hT with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _⟩
    exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- `m`-fold digon inflation gluing: glues an `m`-inflated `HasMultiTree d0 B0 (v0 ::ₘ C0)`
    (`m ≥ 2`, digon at `m * v0`) to `htB : HasMultiTree dB BB (vB ::ₘ CB)` at `m * v0 + vB`. -/
private lemma m_inflate_digon_glue {d0 dB m v0 vB : ℕ} {B0 C0 BB CB : Multiset ℕ}
    (hd0 : 1 ≤ d0) (hm2 : 2 ≤ m)
    (htA : HasMultiTree d0 B0 (v0 ::ₘ C0))
    (htB : HasMultiTree dB BB (vB ::ₘ CB)) :
    ∃ x y z : Perm (Fin (d0 * m + dB)),
      fullCycleType x = (B0.card + C0.card) ::ₘ (1 + (BB.card + CB.card)) ::ₘ
        Multiset.replicate ((d0 * m - (B0.card + C0.card) - 1) + (dB - (BB.card + CB.card))) 1 ∧
      fullCycleType y = B0.map (m * ·) + BB ∧
      fullCycleType z = (m * v0 + vB) ::ₘ (C0.map (m * ·) + CB) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases m_inflate_digon_z hd0 hm2 htA with ⟨x1, y1, z1, u0, hxyz1, htr1, hfx1, hfy1, hfz1, hzu0, hxu0⟩
  rcases glue_multiTree_at_z_core x1 y1 z1 u0 hxyz1 htr1 hfx1 hfy1 hfz1 hzu0 hxu0 htB with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-- Variant of `dk_attach_list_z` where `L` attaches to ALL `k` `z`-cycles (`L.length = k - 1`
    plus `(r1_0, r2_0)` on `z_0`), returning the `(x⁻¹, z⁻¹, y⁻¹)` flipped map so `y` has
    `[(1 + r1_i + r2_i)*m]` and `z` has `m` at tracked darts `(uF1, uF2)` touching both faces
    with `oL y uF2 = (1 + r1_0 + r2_0)*m`! -/
private lemma dk_attach_all_y_swapped (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (r1_0 r2_0 : ℕ) (L : List (ℕ × ℕ)) (hLk : L.length = k - 1) :
    let tot := (r1_0 + r2_0) + (L.map (fun p => p.1 + p.2)).sum
    let s1 := r1_0 + (L.map Prod.fst).sum
    let s2 := r2_0 + (L.map Prod.snd).sum
    ∃ (x y z : Perm (Fin (k * m + tot * m))) (uF1 uF2 : Fin (k * m + tot * m)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (k + s1) ::ₘ (k + s2) ::ₘ
        Multiset.replicate (k * (m - 2) + tot * (m - 1)) 1 ∧
      fullCycleType y = ((1 + r1_0 + r2_0) * m) ::ₘ (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) ∧
      fullCycleType z = m ::ₘ Multiset.replicate (k - 1 + tot) m ∧
      oL y uF2 = (1 + r1_0 + r2_0) * m ∧ oL z uF1 = m ∧ oL z uF2 = m ∧ z.SameCycle uF2 uF1 ∧
      oL x (y uF1) = k + s1 ∧ oL x (y uF2) = k + s2 ∧ ¬ x.SameCycle (y uF1) (y uF2) := by
  dsimp only
  set S := (L.map (fun p => p.1 + p.2)).sum
  set S1 := (L.map Prod.fst).sum
  set S2 := (L.map Prod.snd).sum
  set d0 := k * m + S * m
  rcases dk_attach_list_z k m hk hm L (by omega) with
    ⟨x0, y0, z0, uF1, uF2, uY1, hxyz0, htr0, hfx0, hfy0, hfz0, hzu1_0, hzu2_0, hzsc_0,
      hxf1_0, hxf2_0, hnx_0, hy1_0, hy2_0, hysc_0, hxy1_0⟩
  have hfz0' : fullCycleType z0 = m ::ₘ (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) := by
    rw [hfz0, show k - 1 - L.length = 0 by omega, Multiset.replicate_zero, add_zero]
  -- Step 1: attach r1_0 leaves onto z_0 on face F1
  have hstep1 : ∃ (x1 y1 z1 : Perm (Fin (d0 + r1_0 * m))) (vF2 vY1 : Fin (d0 + r1_0 * m)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      fullCycleType x1 = (k + S1 + r1_0) ::ₘ (k + S2) ::ₘ
        Multiset.replicate (k * (m - 2) + S * (m - 1) + r1_0 * (m - 1)) 1 ∧
      fullCycleType y1 = Multiset.replicate (k + S + r1_0) m ∧
      fullCycleType z1 = ((1 + r1_0) * m) ::ₘ (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) ∧
      oL z1 vF2 = (1 + r1_0) * m ∧ oL y1 vY1 = m ∧ oL y1 vF2 = m ∧ y1.SameCycle vF2 vY1 ∧
      oL x1 (y1 vY1) = k + S1 + r1_0 ∧ oL x1 (y1 vF2) = k + S2 ∧
      ¬ x1.SameCycle (y1 vY1) (y1 vF2) := by
    by_cases hr1 : r1_0 = 0
    · subst hr1
      generalize h_eq : d0 + 0 * m = d'
      have h_d' : d' = d0 := by simp [← h_eq]
      subst h_d'
      refine ⟨x0, y0, z0, uF2, uY1, hxyz0, htr0,
        by simp only [zero_mul, add_zero]; exact hfx0,
        by simp only [add_zero]; exact hfy0,
        by simpa using hfz0', by simpa using hzu2_0, hy1_0, hy2_0, hysc_0,
        by rw [← oL_of_sameCycle hxy1_0, hxf1_0]; omega, hxf2_0,
        fun h => hnx_0 (hxy1_0.trans h)⟩
    · have hfx0_sw : fullCycleType x0 = (k + S2) ::ₘ (k + S1) ::ₘ
          Multiset.replicate (k * (m - 2) + S * (m - 1)) 1 := by rw [hfx0, Multiset.cons_swap]
      have hstar := star_m_multiTree r1_0 m (by omega) (by omega)
      rcases glue_multiTree_at_z_track x0 y0 z0 uF1 hxyz0 htr0 hfx0_sw hfy0 hfz0' hzu1_0 hxf1_0 hstar with
        ⟨x1, y1, z1, hfx1, hfy1, hfz1, hxyz1, htr1, _, _, _, hzoL_s, hxoL_o, hxoL_s, _, hyoL1, hysc1⟩
      have hcard_r1 : (Multiset.replicate r1_0 m).card + (0 : Multiset ℕ).card = r1_0 := by simp
      have hsub_r1 : r1_0 * m - r1_0 = r1_0 * (m - 1) := by
        calc r1_0 * m - r1_0 = r1_0 * ((m - 1) + 1) - r1_0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
          _ = r1_0 * (m - 1) := by ring_nf; omega
      rw [hcard_r1, hsub_r1, Multiset.cons_swap] at hfx1
      rw [← Multiset.replicate_add] at hfy1
      rw [add_zero, show m + r1_0 * m = (1 + r1_0) * m by ring] at hfz1
      refine ⟨x1, y1, z1, finSumFinEquiv (Sum.inl uF2), finSumFinEquiv (Sum.inl uY1), hxyz1, htr1,
        hfx1, hfy1, hfz1, (hzoL_s uF2 hzsc_0.symm).trans (by ring), (hyoL1 uY1).trans hy1_0, (hyoL1 uF2).trans hy2_0,
        hysc1 _ _ hysc_0, (hxoL_s uY1 hxy1_0).1.trans (by rw [hcard_r1]),
        (hxoL_o uF2 hnx_0).1.trans hxf2_0,
        fun h => (hxoL_o uF2 hnx_0).2 ((hxoL_s uY1 hxy1_0).2.trans h)⟩
  rcases hstep1 with ⟨x1, y1, z1, vF2, vY1, hxyz1, htr1, hfx1, hfy1, hfz1, hzu2_1, hy1_1, hy2_1, hysc_1,
    hxy1_1, hxf2_1, hnx_1⟩
  -- Step 2: attach r2_0 leaves onto z_0 on face F2
  have hstep2 : ∃ (x2 y2 z2 : Perm (Fin (d0 + r1_0 * m + r2_0 * m))) (wF2 wY1 : Fin (d0 + r1_0 * m + r2_0 * m)),
      x2 * y2 * z2 = 1 ∧ Transitive x2 y2 z2 ∧
      fullCycleType x2 = (k + (r1_0 + S1)) ::ₘ (k + (r2_0 + S2)) ::ₘ
        Multiset.replicate (k * (m - 2) + ((r1_0 + r2_0) + S) * (m - 1)) 1 ∧
      fullCycleType y2 = m ::ₘ Multiset.replicate (k - 1 + ((r1_0 + r2_0) + S)) m ∧
      fullCycleType z2 = ((1 + r1_0 + r2_0) * m) ::ₘ (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) ∧
      oL z2 wF2 = (1 + r1_0 + r2_0) * m ∧ oL y2 wY1 = m ∧ oL y2 wF2 = m ∧ y2.SameCycle wF2 wY1 ∧
      oL x2 (y2 wY1) = k + (r1_0 + S1) ∧ oL x2 (y2 wF2) = k + (r2_0 + S2) ∧
      ¬ x2.SameCycle (y2 wY1) (y2 wF2) := by
    by_cases hr2 : r2_0 = 0
    · subst hr2
      generalize h_eq : d0 + r1_0 * m + 0 * m = d'
      have h_d' : d' = d0 + r1_0 * m := by simp [← h_eq]
      subst h_d'
      refine ⟨x1, y1, z1, vF2, vY1, hxyz1, htr1, ?_, ?_, ?_, ?_, hy1_1, hy2_1, hysc_1, ?_, ?_, hnx_1⟩
      · rw [hfx1]; congr 1; omega; congr 1; omega; congr 1; ring
      · rw [hfy1, ← Multiset.replicate_succ]; congr 1; omega
      · rw [hfz1]; simp
      · rw [hzu2_1]; simp
      · rw [hxy1_1]; omega
      · rw [hxf2_1]; omega
    · have hstar := star_m_multiTree r2_0 m (by omega) (by omega)
      rcases glue_multiTree_at_z_track x1 y1 z1 vF2 hxyz1 htr1 hfx1 hfy1 hfz1 hzu2_1 hxf2_1 hstar with
        ⟨x2, y2, z2, hfx2, hfy2, hfz2, hxyz2, htr2, _, _, _, hzoL_s, hxoL_o, hxoL_s, _, hyoL2, hysc2⟩
      have hcard_r2 : (Multiset.replicate r2_0 m).card + (0 : Multiset ℕ).card = r2_0 := by simp
      have hsub_r2 : r2_0 * m - r2_0 = r2_0 * (m - 1) := by
        calc r2_0 * m - r2_0 = r2_0 * ((m - 1) + 1) - r2_0 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
          _ = r2_0 * (m - 1) := by ring_nf; omega
      rw [hcard_r2, hsub_r2] at hfx2
      rw [← Multiset.replicate_add] at hfy2
      rw [add_zero, show (1 + r1_0) * m + r2_0 * m = (1 + r1_0 + r2_0) * m by ring] at hfz2
      have hnx_sym : ¬ x1.SameCycle (y1 vF2) (y1 vY1) := fun h => hnx_1 h.symm
      refine ⟨x2, y2, z2, finSumFinEquiv (Sum.inl vF2), finSumFinEquiv (Sum.inl vY1), hxyz2, htr2,
        ?_, ?_, hfz2, hzoL_s vF2 (SameCycle.refl _ _) |>.trans (by ring),
        (hyoL2 vY1).trans hy1_1, (hyoL2 vF2).trans hy2_1, hysc2 _ _ hysc_1,
        ((hxoL_o vY1 hnx_sym).1.trans hxy1_1).trans (by omega),
        ((hxoL_s vF2 (SameCycle.refl _ _)).1.trans (by rw [hcard_r2])).trans (by omega),
        fun h => (hxoL_o vY1 hnx_sym).2 h.symm⟩
      · rw [hfx2]; congr 1; omega; congr 1; omega; congr 1; ring
      · rw [hfy2, ← Multiset.replicate_succ]; congr 1; omega
  rcases hstep2 with ⟨x2, y2, z2, wF2, wY1, hxyz2, htr2, hfx2, hfy2, hfz2, hzu2_2, hy1_2, hy2_2, hysc_2,
    hxy1_2, hxf2_2, hnx_2⟩
  -- Step 3: flip (x, y, z) -> (x2⁻¹, z2⁻¹, y2⁻¹) using z2⁻¹ w = x2 (y2 w)!
  have hdim_eq : d0 + r1_0 * m + r2_0 * m = k * m + ((r1_0 + r2_0) + S) * m := by dsimp [d0]; ring
  have hcast : ∀ {dA dB : ℕ} (h : dA = dB),
      (∃ (x y z : Perm (Fin dA)) (uF1 uF2 : Fin dA),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = (k + (r1_0 + S1)) ::ₘ (k + (r2_0 + S2)) ::ₘ
          Multiset.replicate (k * (m - 2) + ((r1_0 + r2_0) + S) * (m - 1)) 1 ∧
        fullCycleType y = ((1 + r1_0 + r2_0) * m) ::ₘ (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) ∧
        fullCycleType z = m ::ₘ Multiset.replicate (k - 1 + ((r1_0 + r2_0) + S)) m ∧
        oL y uF2 = (1 + r1_0 + r2_0) * m ∧ oL z uF1 = m ∧ oL z uF2 = m ∧ z.SameCycle uF2 uF1 ∧
        oL x (y uF1) = k + (r1_0 + S1) ∧ oL x (y uF2) = k + (r2_0 + S2) ∧ ¬ x.SameCycle (y uF1) (y uF2)) →
      ∃ (x y z : Perm (Fin dB)) (uF1 uF2 : Fin dB),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = (k + (r1_0 + S1)) ::ₘ (k + (r2_0 + S2)) ::ₘ
          Multiset.replicate (k * (m - 2) + ((r1_0 + r2_0) + S) * (m - 1)) 1 ∧
        fullCycleType y = ((1 + r1_0 + r2_0) * m) ::ₘ (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) ∧
        fullCycleType z = m ::ₘ Multiset.replicate (k - 1 + ((r1_0 + r2_0) + S)) m ∧
        oL y uF2 = (1 + r1_0 + r2_0) * m ∧ oL z uF1 = m ∧ oL z uF2 = m ∧ z.SameCycle uF2 uF1 ∧
        oL x (y uF1) = k + (r1_0 + S1) ∧ oL x (y uF2) = k + (r2_0 + S2) ∧ ¬ x.SameCycle (y uF1) (y uF2) := by
    intro dA dB h; subst h; exact id
  apply hcast hdim_eq
  have hxyz' : x2⁻¹ * z2⁻¹ * y2⁻¹ = 1 := by
    have h1 : y2 * z2 = x2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz2)
    rw [mul_assoc, ← mul_inv_rev, h1, inv_inv, inv_mul_cancel]
  have htr' : Transitive x2⁻¹ z2⁻¹ y2⁻¹ := by
    rw [transitive_iff_yz hxyz']; rw [transitive_iff_yz hxyz2] at htr2
    have hle : Subgroup.closure ({y2, z2} : Set (Perm (Fin (d0 + r1_0 * m + r2_0 * m)))) ≤
        Subgroup.closure ({z2⁻¹, y2⁻¹} : Set (Perm (Fin (d0 + r1_0 * m + r2_0 * m)))) := by
      rw [Subgroup.closure_le]; intro q hq
      rcases Set.mem_insert_iff.mp hq with hqy | hq'
      · rw [hqy, ← inv_inv y2]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · rw [Set.mem_singleton_iff.mp hq', ← inv_inv z2]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro a b; rcases htr2 a b with ⟨p, hp, hpa⟩; exact ⟨p, hle hp, hpa⟩
  have hzy : ∀ w, z2⁻¹ w = x2 (y2 w) := fun w => by
    have ha : (x2 * y2 * z2) (z2⁻¹ w) = z2⁻¹ w := by rw [hxyz2]; rfl
    simp only [Perm.mul_apply] at ha
    rw [← Perm.mul_apply z2 z2⁻¹, mul_inv_cancel, Perm.one_apply] at ha
    exact ha.symm
  have hsc_inv : ∀ (p : Perm (Fin (d0 + r1_0 * m + r2_0 * m))) (a b), p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
    fun p a b => ⟨fun ⟨n, hn⟩ => ⟨-n, by simpa using hn⟩, fun ⟨n, hn⟩ => ⟨-n, by simpa using hn⟩⟩
  have hsc_x : ∀ w, x2.SameCycle (y2 w) (x2 (y2 w)) := fun w => ⟨1, by simp⟩
  refine ⟨x2⁻¹, z2⁻¹, y2⁻¹, wY1, wF2, hxyz', htr',
    by rw [fullCycleType_inv, hfx2], by rw [fullCycleType_inv, hfz2], by rw [fullCycleType_inv, hfy2],
    by rw [oL_inv, hzu2_2], by rw [oL_inv, hy1_2], by rw [oL_inv, hy2_2],
    (hsc_inv y2 _ _).mpr hysc_2,
    by rw [hzy, oL_inv, ← oL_of_sameCycle (hsc_x wY1), hxy1_2],
    by rw [hzy, oL_inv, ← oL_of_sameCycle (hsc_x wF2), hxf2_2],
    fun h => hnx_2 ((hsc_x wY1).trans (((hsc_inv x2 _ _).mp (by rwa [hzy, hzy] at h)).trans (hsc_x wF2).symm))⟩

/-- Case 2 subcase A: `B = [1, m + dw, m^a]`, `C = [v, m^b]` (`dw ≤ 2`, `m ≥ 3`, `¬(m ∣ v)`). -/
private lemma h3_case2_const_t1 {d p q s m a b dw v : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (_hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hm3 : 3 ≤ m) (hdw : dw ≤ 2) (_ha2 : 2 ≤ a) (hb3 : 3 ≤ b)
    (hBC : (a + 2) + (b + 1) = p + q)
    (hBd : 1 + (m + dw) + a * m = d) (hCd : v + b * m = d)
    (hv_ge : m ≤ v) (hv_ndvd : ¬ (m ∣ v)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (m + dw) ::ₘ Multiset.replicate a m ∧
      fullCycleType z = v ::ₘ Multiset.replicate b m ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hv_gt_m : m + 1 ≤ v := by
    have hne : v ≠ m := fun h => hv_ndvd (h ▸ dvd_rfl)
    omega
  have hva : b ≤ a := by
    by_contra hlt
    have h1 : a + 1 ≤ b := by omega
    have hmul : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m h1
    have : (m + dw) + a * m = (a + 1) * m + dw := by ring
    clear * - hBd hCd hmul this hv_gt_m hdw hm3; omega
  have hv_gt : m + dw < v := by
    have hmul : b * m ≤ a * m := Nat.mul_le_mul_right m hva
    clear * - hBd hCd hmul; omega
  set k := min (b + 1) p
  have hk2 : 2 ≤ k := by clear * - hp3 hb3; omega
  have hka : k ≤ a + 1 := by clear * - hva; omega
  have hkb : k ≤ b + 1 := min_le_left _ _
  have hkp : k ≤ p := min_le_right _ _
  set r1 := p - k
  have hr1_le : r1 ≤ a - b := by
    by_cases hpb : p ≤ b + 1
    · have : k = p := Nat.min_eq_right hpb; omega
    · have : k = b + 1 := Nat.min_eq_left (by omega)
      clear * - hBC hpq this; omega
  have hr1_eq0_or : r1 = 0 ∨ k = b + 1 := by
    by_cases hpb : p ≤ b + 1
    · exact Or.inl (by dsimp only [r1]; rw [show k = p from Nat.min_eq_right hpb]; omega)
    · exact Or.inr (Nat.min_eq_left (by omega))
  rcases dk_matched_base k m hk2 (by omega) with
    ⟨x0, y0, z0, uF1, uF2, hxyz0, htr0, hfx0, hfy0, hfz0, hz0, hx0, _, _, _⟩
  let i0 : Fin k := ⟨0, by omega⟩
  have hfy0' : fullCycleType y0 = m ::ₘ Multiset.replicate (k - 1) m := by
    rw [hfy0, ← Multiset.replicate_succ]; congr 1; omega
  have hfz0' : fullCycleType z0 = m ::ₘ Multiset.replicate (k - 1) m := by
    rw [hfz0, ← Multiset.replicate_succ]; congr 1; omega
  have hy0_oL : oL y0 (uF2 i0) = m := by
    have hm_mem : oL y0 (uF2 i0) ∈ fullCycleType y0 := oL_mem_fullCycleType y0 (uF2 i0)
    rw [hfy0, Multiset.mem_replicate] at hm_mem; exact hm_mem.2
  rcases two_face_boost_at_u0 dw
      ⟨x0, y0, z0, uF1 i0, uF2 i0, hxyz0, htr0, hfx0, hfy0', hfz0', hy0_oL, (hz0 i0).2.1,
        (hz0 i0).2.2, (hx0 i0).1, (hx0 i0).2.1, (hx0 i0).2.2⟩ with
    ⟨x1, y1, z1, vF1, vF2, hxyz1, htr1, hfx1, hfy1, hfz1, _, hzu2, hzsc, hxf1, hxf2, hnx⟩
  have hzu1 : oL z1 vF1 = m + dw := by rw [← oL_of_sameCycle hzsc, hzu2]
  set a_rem := a + 1 - k - r1
  set b_rem := b + 1 - k
  set v_rem := v - (m + dw) - r1 * m
  have hv_rem_pos : 1 ≤ v_rem := by
    have hmul : (b + r1) * m ≤ a * m := Nat.mul_le_mul_right m (by clear * - hva hr1_le; omega)
    have : (b + r1) * m = b * m + r1 * m := by ring
    clear * - hBd hCd hmul this; omega
  have hT_rem : HasMultiTree (1 + a_rem * m) (1 ::ₘ Multiset.replicate a_rem m)
      (v_rem ::ₘ Multiset.replicate b_rem m) := by
    apply universal_multiTree (a_rem + b_rem + 2)
    · simp only [Multiset.card_cons, Multiset.card_replicate]; omega
    · exact Multiset.cons_ne_zero
    · exact Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
      · omega
      · rw [Multiset.mem_replicate] at h; clear * - h hm3; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
      · exact hv_rem_pos
      · rw [Multiset.mem_replicate] at h; clear * - h hm3; omega
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : (a + 1) * m = k * m + r1 * m + a_rem * m := by
        have : a + 1 = k + r1 + a_rem := by clear * - hka hr1_le hva; omega
        rw [this]; ring
      have h2 : (b + 1) * m = k * m + b_rem * m := by
        have : b + 1 = k + b_rem := by clear * - hkb; omega
        rw [this]; ring
      have h3 : (a + 1) * m = a * m + m := by ring
      have h4 : (b + 1) * m = b * m + m := by ring
      clear * - hBd hCd h1 h2 h3 h4 hv_rem_pos; omega
    · have hg : ((1 ::ₘ Multiset.replicate a_rem m) + (v_rem ::ₘ Multiset.replicate b_rem m)).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (by simp)
      rw [hg, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]
      have hrem_b : b_rem = 0 ∨ a_rem ≥ b_rem := by
        rcases hr1_eq0_or with hr0 | hkb_eq
        · right; clear * - hva hr0; omega
        · left; clear * - hkb_eq; omega
      rcases hrem_b with hb0 | hge
      · rw [hb0]; have : 1 * a_rem ≤ a_rem * m := by nlinarith only [hm3]
        omega
      · have : 2 * a_rem ≤ a_rem * m := by nlinarith only [hm3]
        clear * - hge this; omega
  rcases two_face_finish_z0 x1 y1 z1 vF1 vF2 hxyz1 htr1 hfx1 hfy1 hfz1 hzu1 hzu2 hzsc hxf1 hxf2 hnx
      (by omega : 1 ≤ m) hT_rem with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : k * m + dw + r1 * m + (1 + a_rem * m) = d := by
    have h1 : a + 1 = k + r1 + a_rem := by clear * - hka hr1_le hva; omega
    have h2 : (a + 1) * m = k * m + r1 * m + a_rem * m := by rw [h1]; ring
    have h3 : (a + 1) * m = a * m + m := by ring
    clear * - hBd h2 h3; omega
  apply realizable_cast hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf1 : k + r1 = p := by clear * - hkp; omega
    have hf2 : k + ((1 ::ₘ Multiset.replicate a_rem m).card + (Multiset.replicate b_rem m).card) = q := by
      simp only [Multiset.card_cons, Multiset.card_replicate]
      clear * - hBC hka hkb hr1_le hkp hva; omega
    rw [hf1, hf2]
    congr 2; congr 1
    have hsumx : (fullCycleType x).sum = k * m + dw + r1 * m + (1 + a_rem * m) := fullCycleType_sum x
    rw [hfx, hf1, hf2, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsumx
    clear * - hsumx hdim hd; omega
  · rw [hfy]
    have hrep : Multiset.replicate (k - 1) m + Multiset.replicate r1 m + Multiset.replicate a_rem m =
        Multiset.replicate a m := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
      clear * - hk2 hka hr1_le hva; omega
    rw [← hrep]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]
    have hv_eq : m + dw + r1 * m + v_rem = v := by clear * - hv_rem_pos hv_gt; omega
    have hrep : Multiset.replicate (k - 1) m + Multiset.replicate b_rem m = Multiset.replicate b m := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hk2 hkb; omega
    rw [hv_eq, hrep]

/-- Helper for Case 2 subcase B Rule 1: `dk_attach_all_y_swapped` + `two_face_boost_at_u0` +
    `two_face_finish_z0` (with `r = 0`) for any face ordering `(f1, f2)` satisfying `k ≤ f1 ≤ k * t`. -/
private lemma h3_case2_const_b_tm_rule1 {d f1 f2 s m t a b dw v k : ℕ}
    (_hf1 : 3 ≤ f1) (_hf2 : 3 ≤ f2) (hd : f1 + f2 + s = d)
    (hm3 : 3 ≤ m) (ht2 : 2 ≤ t) (hdw : dw ≤ 2) (hk2 : 2 ≤ k)
    (hka : k ≤ a + 1) (hkb : k * t ≤ b + 1) (hkf_lo : k ≤ f1) (hkf_hi : f1 ≤ k * t)
    (hBC : (a + 2) + (b + 1) = f1 + f2)
    (hBd : 1 + (t * m + dw) + a * (t * m) = d) (hCd : v + b * m = d) (hv_gt_m : m < v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (t * m + dw) ::ₘ Multiset.replicate a (t * m) ∧
      fullCycleType z = v ::ₘ Multiset.replicate b m ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbc : b + 1 ≤ (a + 1) * t := by
    by_contra hlt
    have h1 : (a + 1) * t + 1 ≤ b + 1 := by omega
    have h2 : (a + 1) * t ≤ b := by omega
    have hmul : (a + 1) * t * m ≤ b * m := Nat.mul_le_mul_right m h2
    have hmul' : (t * m + dw) + a * (t * m) = (a + 1) * t * m + dw := by ring
    clear * - hBd hCd hmul hmul' hv_gt_m hdw hm3; omega
  have hv_gt : m + dw < v := by
    have hmul : b * m ≤ ((a + 1) * t - 1) * m := Nat.mul_le_mul_right m (by omega)
    have h1 : (a + 1) * t * m = ((a + 1) * t - 1) * m + m := by
      have hpos : 1 ≤ (a + 1) * t := by nlinarith only [hk2, ht2, hka]
      calc (a + 1) * t * m = (((a + 1) * t - 1) + 1) * m := by rw [Nat.sub_add_cancel hpos]
        _ = ((a + 1) * t - 1) * m + m := by ring
    have h2 : (t * m + dw) + a * (t * m) = (a + 1) * t * m + dw := by ring
    clear * - hBd hCd hmul h1 h2; omega
  set s1 := f1 - k
  have hs1_le : s1 ≤ k * (t - 1) := by
    have : k * t = k + k * (t - 1) := by
      calc k * t = k * (1 + (t - 1)) := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ t)]
        _ = k + k * (t - 1) := by ring
    clear * - hkf_lo hkf_hi this; omega
  let r1_0 := min s1 (t - 1)
  let r2_0 := (t - 1) - r1_0
  have hrem_s1 : s1 - r1_0 ≤ (k - 1) * (t - 1) := by
    have : k * (t - 1) = (k - 1) * (t - 1) + (t - 1) := by
      calc k * (t - 1) = ((k - 1) + 1) * (t - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        _ = (k - 1) * (t - 1) + (t - 1) := by ring
    dsimp [r1_0]; omega
  rcases exists_split_const_list (k - 1) (t - 1) (s1 - r1_0) hrem_s1 with ⟨L, hLlen, hLall, hLs1, hLs2⟩
  have hLtot : (L.map (fun p => p.1 + p.2)).sum = (k - 1) * (t - 1) := by
    have hmap : L.map (fun p => p.1 + p.2) = List.replicate (k - 1) (t - 1) := by
      apply List.ext_getElem
      · simp [hLlen]
      · intro i hi1 hi2; simp only [List.getElem_map, List.getElem_replicate]
        exact hLall _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hLval : (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) = Multiset.replicate (k - 1) (t * m) := by
    have hmap : L.map (fun p => (1 + p.1 + p.2) * m) = List.replicate (k - 1) (t * m) := by
      apply List.ext_getElem
      · simp [hLlen]
      · intro i hi1 _; simp only [List.length_map] at hi1; simp only [List.getElem_map, List.getElem_replicate]
        have hp := hLall L[i] (List.getElem_mem hi1)
        have : 1 + L[i].1 + L[i].2 = t := by omega
        rw [this]
    rw [hmap]; rfl
  rcases dk_attach_all_y_swapped k m hk2 (by omega) r1_0 r2_0 L hLlen with
    ⟨x0, y0, z0, uF1, uF2, hxyz0, htr0, hfx0, hfy0, hfz0, hy2_0, hz1_0, hz2_0, hzsc_0, hxf1_0, hxf2_0, hnx_0⟩
  have htot_eq : (r1_0 + r2_0) + (L.map (fun p => p.1 + p.2)).sum = k * (t - 1) := by
    rw [hLtot]
    have hr0 : r1_0 + r2_0 = t - 1 := by dsimp [r1_0, r2_0]; omega
    rw [hr0]
    calc (t - 1) + (k - 1) * (t - 1) = (1 + (k - 1)) * (t - 1) := by ring
      _ = k * (t - 1) := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ k)]
  have hs1_eq : r1_0 + (L.map Prod.fst).sum = s1 := by rw [hLs1]; dsimp [r1_0]; omega
  have hs2_eq : r2_0 + (L.map Prod.snd).sum = k * (t - 1) - s1 := by
    rw [hLs2]; dsimp [r1_0, r2_0]
    have h1 : k * (t - 1) = (t - 1) + (k - 1) * (t - 1) := by
      calc k * (t - 1) = (1 + (k - 1)) * (t - 1) := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ k)]
        _ = (t - 1) + (k - 1) * (t - 1) := by ring
    omega
  have ht0_eq : (1 + r1_0 + r2_0) * m = t * m := by
    have : 1 + r1_0 + r2_0 = t := by dsimp [r1_0, r2_0]; omega
    rw [this]
  have hfx0' : fullCycleType x0 = (k + s1) ::ₘ (k + (k * (t - 1) - s1)) ::ₘ
      Multiset.replicate (k * (m - 2) + k * (t - 1) * (m - 1)) 1 := by
    rw [hfx0, hs1_eq, hs2_eq, htot_eq]
  have hfy0' : fullCycleType y0 = (t * m) ::ₘ Multiset.replicate (k - 1) (t * m) := by
    rw [hfy0, ht0_eq, hLval]
  have hfz0' : fullCycleType z0 = m ::ₘ Multiset.replicate (k - 1 + k * (t - 1)) m := by
    rw [hfz0, htot_eq]
  rw [ht0_eq] at hy2_0
  rw [hs1_eq] at hxf1_0
  rw [hs2_eq] at hxf2_0
  rcases two_face_boost_at_u0 dw
      ⟨x0, y0, z0, uF1, uF2, hxyz0, htr0, hfx0', hfy0', hfz0', hy2_0, hz2_0, hzsc_0, hxf1_0, hxf2_0, hnx_0⟩ with
    ⟨x1, y1, z1, vF1, vF2, hxyz1, htr1, hfx1, hfy1, hfz1, _, hzu2, hzsc, hxf1, hxf2, hnx⟩
  have hzu1 : oL z1 vF1 = m + dw := by rw [← oL_of_sameCycle hzsc, hzu2]
  set a_rem := a + 1 - k
  set b_rem := b + 1 - k * t
  set v_rem := v - (m + dw)
  have hv_rem_pos : 1 ≤ v_rem := by clear * - hv_gt; omega
  have hT_rem : HasMultiTree (1 + a_rem * (t * m)) (1 ::ₘ Multiset.replicate a_rem (t * m))
      (v_rem ::ₘ Multiset.replicate b_rem m) := by
    apply universal_multiTree (a_rem + b_rem + 2)
    · simp only [Multiset.card_cons, Multiset.card_replicate]; omega
    · exact Multiset.cons_ne_zero
    · exact Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
      · omega
      · rcases Multiset.mem_replicate.mp h with ⟨_, rfl⟩; nlinarith only [ht2, hm3]
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
      · exact hv_rem_pos
      · rw [Multiset.mem_replicate] at h; clear * - h hm3; omega
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : (a + 1) * (t * m) = k * (t * m) + a_rem * (t * m) := by
        have : a + 1 = k + a_rem := by clear * - hka; omega
        rw [this]; ring
      have h2 : (b + 1) * m = k * t * m + b_rem * m := by
        have : b + 1 = k * t + b_rem := by clear * - hkb; omega
        rw [this]; ring
      have h3 : (t * m + dw) + a * (t * m) = (a + 1) * (t * m) + dw := by ring
      have h4 : (b + 1) * m = b * m + m := by ring
      have h5 : k * (t * m) = k * t * m := by ring
      clear * - hBd hCd h1 h2 h3 h4 h5 hv_gt; omega
    · have hg : ((1 ::ₘ Multiset.replicate a_rem (t * m)) + (v_rem ::ₘ Multiset.replicate b_rem m)).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (by simp)
      rw [hg, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]
      have hbr_le : b_rem ≤ a_rem * t := by
        have h1 : b + 1 ≤ (a + 1) * t := hbc
        have h2 : (a + 1) * t = k * t + a_rem * t := by
          have : a + 1 = k + a_rem := by clear * - hka; omega
          rw [this]; ring
        clear * - h1 h2 hkb; omega
      have htm : a_rem * (t * m) = a_rem * t * m := by ring
      have h3 : 3 * (a_rem * t) ≤ a_rem * t * m := by
        rw [mul_comm (a_rem * t) m]; exact Nat.mul_le_mul_right (a_rem * t) hm3
      have h4 : a_rem ≤ a_rem * t := by nlinarith only [ht2]
      clear * - hbr_le htm h3 h4; omega
  rcases two_face_finish_z0 (r := 0) x1 y1 z1 vF1 vF2 hxyz1 htr1 hfx1 hfy1 hfz1 hzu1 hzu2 hzsc hxf1 hxf2 hnx
      (by omega : 1 ≤ m) hT_rem with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : k * m + k * (t - 1) * m + dw + 0 * m + (1 + a_rem * (t * m)) = d := by
    have hkt : k * m + k * (t - 1) * m = k * (t * m) := by
      calc k * m + k * (t - 1) * m = k * ((1 + (t - 1)) * m) := by ring
        _ = k * (t * m) := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ t)]
    have h1 : (a + 1) * (t * m) = k * (t * m) + a_rem * (t * m) := by
      have : a + 1 = k + a_rem := by clear * - hka; omega
      rw [this]; ring
    have h2 : (t * m + dw) + a * (t * m) = (a + 1) * (t * m) + dw := by ring
    clear * - hBd hkt h1 h2; omega
  have hdim_in : k * m + ((r1_0 + r2_0) + (L.map (fun p => p.1 + p.2)).sum) * m + dw + 0 * m +
      (1 + a_rem * (t * m)) = d := by rw [htot_eq]; exact hdim
  apply realizable_cast hdim_in
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf1_eq : k + s1 + 0 = f1 := by clear * - hkf_lo; omega
    have hf2_eq : k + (k * (t - 1) - s1) + ((1 ::ₘ Multiset.replicate a_rem (t * m)).card +
        (Multiset.replicate b_rem m).card) = f2 := by
      simp only [Multiset.card_cons, Multiset.card_replicate]
      have hkt : k + k * (t - 1) = k * t := by
        calc k + k * (t - 1) = k * (1 + (t - 1)) := by ring
          _ = k * t := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ t)]
      clear * - hBC hka hkb hkf_lo hkf_hi hkt; omega
    rw [hf1_eq, hf2_eq]; congr 2; congr 1
    have hsumx : (fullCycleType x).sum = d := by rw [fullCycleType_sum x, hdim_in]
    rw [hfx, hf1_eq, hf2_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
      smul_eq_mul, mul_one] at hsumx
    clear * - hsumx hd; omega
  · rw [hfy, Multiset.replicate_zero, add_zero]
    have hrep : Multiset.replicate (k - 1) (t * m) + Multiset.replicate a_rem (t * m) =
        Multiset.replicate a (t * m) := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hk2 hka; omega
    rw [← hrep]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, zero_mul, add_zero]
    have hv_eq : m + dw + v_rem = v := by clear * - hv_gt; omega
    have hrep : Multiset.replicate (k - 1 + k * (t - 1)) m + Multiset.replicate b_rem m =
        Multiset.replicate b m := by
      rw [← Multiset.replicate_add]; congr 1
      have hkt : k + k * (t - 1) = k * t := by
        calc k + k * (t - 1) = k * (1 + (t - 1)) := by ring
          _ = k * t := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ t)]
      clear * - hk2 hkb hkt; omega
    rw [hv_eq, hrep]

/-- Case 2 subcase B: `B = [1, t*m + dw, (t*m)^a]`, `C = [v, m^b]` (`t ≥ 2`, `dw ≤ 2`, `m ≥ 3`). -/
private lemma h3_case2_const_b_tm {d p q s m t a b dw v : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (_hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hm3 : 3 ≤ m) (ht2 : 2 ≤ t) (hdw : dw ≤ 2) (ha2 : 2 ≤ a) (hb3 : 3 ≤ b)
    (hBC : (a + 2) + (b + 1) = p + q)
    (hBd : 1 + (t * m + dw) + a * (t * m) = d) (hCd : v + b * m = d)
    (hv_gt_m : m < v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (t * m + dw) ::ₘ Multiset.replicate a (t * m) ∧
      fullCycleType z = v ::ₘ Multiset.replicate b m ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbc : b + 1 ≤ (a + 1) * t := by
    by_contra hlt
    have h2 : (a + 1) * t ≤ b := by omega
    have hmul : (a + 1) * t * m ≤ b * m := Nat.mul_le_mul_right m h2
    have hmul' : (t * m + dw) + a * (t * m) = (a + 1) * t * m + dw := by ring
    clear * - hBd hCd hmul hmul' hv_gt_m hdw hm3; omega
  set k1 := min (a + 1) (min ((b + 1) / t) p)
  by_cases hr1 : 2 ≤ k1 ∧ (k1 ≤ p ∧ p ≤ k1 * t ∨ k1 ≤ q ∧ q ≤ k1 * t)
  · rcases hr1 with ⟨hk1_2, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
    · exact h3_case2_const_b_tm_rule1 hp3 (by omega) hd hm3 ht2 hdw hk1_2
        (min_le_left _ _) (le_trans (Nat.mul_le_mul_right t (le_trans (min_le_right _ _) (min_le_left _ _)))
          (Nat.div_mul_le_self (b + 1) t))
        hlo hhi hBC hBd hCd hv_gt_m
    · rcases h3_case2_const_b_tm_rule1 (s := s) (by omega) hp3 (by omega) hm3 ht2 hdw hk1_2
        (min_le_left _ _) (le_trans (Nat.mul_le_mul_right t (le_trans (min_le_right _ _) (min_le_left _ _)))
          (Nat.div_mul_le_self (b + 1) t))
        hlo hhi (by omega) hBd hCd hv_gt_m with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · -- Rule 2: m_inflate_digon_glue at fA = p with k_inf = max 1 (max ((p + t - 1) / t) (p - b))
    have hk1_eq : k1 = (b + 1) / t ∧ (k1 ≤ 1 ∨ k1 * t < p) := by
      have hk1_le_p : k1 ≤ p := le_trans (min_le_right _ _) (min_le_right _ _)
      have hnot_p : k1 ≠ p := fun h => hr1 ⟨by omega, Or.inl ⟨by omega, by nlinarith only [ht2, h]⟩⟩
      have hnot_a1 : k1 ≠ a + 1 := fun h => by
        have hlt_p : (a + 1) * t < p := by
          by_contra hge; rw [← h] at hge; exact hr1 ⟨by omega, Or.inl ⟨hk1_le_p, by omega⟩⟩
        have h2p : 2 * p ≤ a + b + 3 := by omega
        nlinarith only [hlt_p, h2p, hbc, ha2, ht2]
      have hdiv : k1 = (b + 1) / t := by
        dsimp only [k1] at hnot_p hnot_a1 ⊢
        omega
      refine ⟨hdiv, ?_⟩
      by_cases hk2 : 2 ≤ k1
      · right; by_contra hle; exact hr1 ⟨hk2, Or.inl ⟨hk1_le_p, by omega⟩⟩
      · left; omega
    set k_inf := max 1 (max ((p + t - 1) / t) (p - b))
    have hki_1 : 1 ≤ k_inf := le_max_left _ _
    have hki_p : k_inf ≤ p := by
      have h1 : (p + t - 1) / t ≤ p := Nat.div_le_of_le_mul (by
        have : p + t ≤ t * p + 1 := by nlinarith only [ht2, hp3]
        omega)
      clear * - hp3 h1; omega
    have hki_pb : p - b ≤ k_inf := le_trans (le_max_right _ _) (le_max_right _ _)
    have hki_div : (p + t - 1) / t ≤ k_inf := le_trans (le_max_left _ _) (le_max_right _ _)
    have hki_tmul : p ≤ k_inf * t := by
      have h1 : p + t - 1 < ((p + t - 1) / t + 1) * t := by
        have := Nat.lt_div_mul_add (a := p + t - 1) (by omega : 0 < t); nlinarith only [this]
      have h1' : p + t ≤ ((p + t - 1) / t + 1) * t := by omega
      have h2 : (p + t - 1) / t * t ≤ k_inf * t := Nat.mul_le_mul_right t hki_div
      nlinarith only [h1', h2]
    have hki_lt_mul : p < k_inf * (t + 1) := by nlinarith only [hki_tmul, hki_1]
    have hki_a_and_c : k_inf ≤ a ∧ k_inf * (t + 1) - p ≤ (a + 1) * t - b := by
      have h2p : 2 * p ≤ a + b + 3 := by omega
      have hbt_rem : b + 1 < (k1 + 1) * t := by
        have h := Nat.lt_div_mul_add (a := b + 1) (by omega : 0 < t)
        rw [← hk1_eq.1] at h; nlinarith only [h]
      by_cases hcase1 : k_inf = 1
      · rw [hcase1]; refine ⟨by omega, ?_⟩
        have hpt : p ≤ t := by
          have : p ≤ 1 * t := by rw [← hcase1]; exact hki_tmul
          omega
        have hk1_le1 : k1 ≤ 1 := by
          rcases hk1_eq.2 with h1 | hlt
          · exact h1
          · nlinarith only [hlt, hpt, ht2]
        have hb_lt : b + 1 < 2 * t := by nlinarith only [hbt_rem, hk1_le1, ht2]
        have hsub : 1 * (t + 1) + b ≤ (a + 1) * t + p := by nlinarith only [hb_lt, ha2, hp3, ht2]
        clear * - hsub hbc; omega
      · by_cases hcase3 : k_inf = p - b
        · have hle_a : p - b ≤ a := by clear * - h2p hp3; omega
          rw [hcase3]; refine ⟨hle_a, ?_⟩
          have hsub : (p - b) * (t + 1) - p ≤ (a + 1) * t - b := by
            have hpb_pos : 1 ≤ p - b := by clear * - hcase1 hcase3 hki_1; omega
            have hmul_le : (p - b) * t ≤ (a + 1) * t := Nat.mul_le_mul_right t (by omega)
            have h1 : (p - b) * (t + 1) = (p - b) * t + (p - b) := by ring
            clear * - hmul_le h1 hpb_pos hbc; omega
          exact hsub
        · -- Branch 2: k_inf = (p + t - 1) / t >= 2
          have hki_2 : 2 ≤ k_inf := by clear * - hki_1 hcase1; omega
          have hki_eq : k_inf = (p + t - 1) / t := by clear * - hcase1 hcase3; omega
          have hki_lo : (k_inf - 1) * t + 1 ≤ p := by
            have := Nat.div_mul_le_self (p + t - 1) t
            rw [← hki_eq] at this
            have h1 : k_inf * t = (k_inf - 1) * t + t := by
              calc k_inf * t = ((k_inf - 1) + 1) * t := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k_inf)]
                _ = (k_inf - 1) * t + t := by ring
            omega
          have hb_le : b ≤ k_inf * t - 2 := by
            rcases hk1_eq.2 with h1 | hlt
            · have : (k1 + 1) * t ≤ k_inf * t := Nat.mul_le_mul_right t (by omega)
              omega
            · have : k1 + 1 ≤ k_inf := by nlinarith only [hlt, hki_tmul, ht2]
              have : (k1 + 1) * t ≤ k_inf * t := Nat.mul_le_mul_right t this
              omega
          set δ := k_inf * t - p
          have hδ_le : δ ≤ t - 1 := by
            have h1 : k_inf * t = (k_inf - 1) * t + t := by
              calc k_inf * t = ((k_inf - 1) + 1) * t := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k_inf)]
                _ = (k_inf - 1) * t + t := by ring
            omega
          have hkt_ub : k_inf * t ≤ a + 2 * δ + 1 := by clear * - h2p hb_le hki_tmul; omega
          have hki_le_a : k_inf ≤ a := by
            by_contra hgt
            have ha1 : a + 1 ≤ k_inf := by omega
            have h2t : 2 * (t - 1) + 2 = 2 * t := by omega
            have : (a + 1) * t ≤ a + 2 * (t - 1) + 1 := by nlinarith only [ha1, hkt_ub, hδ_le, ht2]
            have ha2_eq : a = 2 ∧ t = 2 := by constructor <;> nlinarith only [this, h2t, ha2, ht2]
            rcases ha2_eq with ⟨rfl, rfl⟩
            have hki_3 : k_inf = 3 := by clear * - ha1 hkt_ub hδ_le; omega
            have hp_5 : p = 5 := by clear * - hki_3 hki_lo hki_tmul h2p hb_le; omega
            have hb_4 : b ≤ 4 := by clear * - hb_le hki_3; omega
            clear * - h2p hp_5 hb_4; omega
          refine ⟨hki_le_a, ?_⟩
          have hgoal : b + δ + k_inf ≤ (a + 1) * t := by
            by_cases ha_eq2 : a = 2
            · subst ha_eq2
              by_cases ht_eq2 : t = 2
              · subst ht_eq2; clear * - hkt_ub hδ_le hb_le hki_2; omega
              · have ht3 : 3 ≤ t := by omega
                have hδ_lt : δ + 1 ≤ t := by omega
                have hki_eq2 : k_inf = 2 := by nlinarith only [hkt_ub, hδ_lt, ht3, hki_2]
                rw [hki_eq2] at hb_le ⊢; clear * - hb_le hδ_le ht3; omega
            · have ha3 : 3 ≤ a := by omega
              by_cases ht_eq2 : t = 2
              · subst ht_eq2; clear * - hkt_ub hδ_le hb_le ha3; omega
              · have ht3 : 3 ≤ t := by omega
                have hmul1 : t * (b + δ + k_inf) ≤ t * (a + 3 * (t - 1) - 1) + (a + 2 * (t - 1) + 1) := by
                  have h1 : b + δ ≤ a + 3 * (t - 1) - 1 := by clear * - hb_le hkt_ub hδ_le ht3; omega
                  have h2 : t * (b + δ) ≤ t * (a + 3 * (t - 1) - 1) := Nat.mul_le_mul_left t h1
                  have h3 : t * k_inf = k_inf * t := mul_comm _ _
                  nlinarith only [h2, h3, hkt_ub, hδ_le]
                have hmul2 : t * (a + 3 * (t - 1) - 1) + (a + 2 * (t - 1) + 1) ≤ t * ((a + 1) * t) := by
                  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha3
                  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht3
                  have ht1_sub : 3 + t' - 1 = 2 + t' := by omega
                  have ha1_sub : 3 + a' + 3 * (2 + t') - 1 = 8 + a' + 3 * t' := by omega
                  rw [ht1_sub, ha1_sub]
                  have heq : (3 + t') * (8 + a' + 3 * t') + (3 + a' + 2 * (2 + t') + 1) +
                      (4 + 5 * a' + 5 * t' + 5 * a' * t' + t' * t' + a' * t' * t') =
                      (3 + t') * ((3 + a' + 1) * (3 + t')) := by ring
                  omega
                exact Nat.le_of_mul_le_mul_left (le_trans hmul1 hmul2) (by omega)
          have h1 : k_inf * (t + 1) - p = δ + k_inf := by
            have : k_inf * (t + 1) = k_inf * t + k_inf := by ring
            clear * - this hki_tmul; omega
          rw [h1]; clear * - hgoal hbc; omega
    set v0 := k_inf * (t + 1) - p
    have hv0_pos : 1 ≤ v0 := by clear * - hki_lt_mul; omega
    set cA := p - k_inf
    set d0 := k_inf * t
    have hT_A : HasMultiTree d0 (Multiset.replicate k_inf t) (v0 ::ₘ Multiset.replicate cA 1) := by
      apply universal_multiTree (p + 1)
      · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hki_p; omega
      · exact Multiset.card_pos.mp (by simp; omega)
      · exact Multiset.cons_ne_zero
      · intro x hx; rw [Multiset.mem_replicate] at hx; clear * - hx ht2; omega
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
        · exact hv0_pos
        · rw [Multiset.mem_replicate] at h; omega
      · simp only [Multiset.sum_replicate, smul_eq_mul]; rfl
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have : k_inf * (t + 1) = k_inf * t + k_inf := by ring
        clear * - this hki_p hki_lt_mul; omega
      · simp only [Multiset.card_cons, Multiset.card_replicate]
        have hlen : k_inf + (cA + 1) - 1 = p := by clear * - hki_p; omega
        rw [hlen]
        by_cases hcA0 : cA = 0
        · have hkp : k_inf = p := by clear * - hcA0 hki_p; omega
          have hg_le : (Multiset.replicate k_inf t + (v0 ::ₘ Multiset.replicate cA 1)).gcd ≤ t :=
            dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl
              (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
          have hmul : (Multiset.replicate k_inf t + (v0 ::ₘ Multiset.replicate cA 1)).gcd * p ≤ t * p :=
            Nat.mul_le_mul_right p hg_le
          have : t * p = k_inf * t := by rw [hkp]; ring
          omega
        · have hg1 : (Multiset.replicate k_inf t + (v0 ::ₘ Multiset.replicate cA 1)).gcd = 1 :=
            multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr
              (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨hcA0, rfl⟩))))
          rw [hg1, one_mul]; exact hki_tmul
    set aB := a - k_inf
    set bB := b - cA
    set vB := v - m * v0
    have hvB_pos : 1 ≤ vB := by
      have h1 : (t * m + dw) + a * (t * m) = (a + 1) * t * m + dw := by ring
      have h2 : v = 1 + dw + ((a + 1) * t - b) * m := by
        have h3 : ((a + 1) * t - b) * m + b * m = (a + 1) * t * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : b ≤ (a + 1) * t)]
        clear * - hBd hCd h1 h3; omega
      have h3 : m * v0 ≤ ((a + 1) * t - b) * m := by
        rw [mul_comm]; exact Nat.mul_le_mul_right m hki_a_and_c.2
      clear * - h2 h3; omega
    set dB := 1 + (t * m + dw) + aB * (t * m)
    have hT_B : HasMultiTree dB (1 ::ₘ (t * m + dw) ::ₘ Multiset.replicate aB (t * m))
        (vB ::ₘ Multiset.replicate bB m) := by
      apply universal_multiTree q
      · simp only [Multiset.card_cons, Multiset.card_replicate]
        clear * - hBC hki_a_and_c hki_p hki_pb; omega
      · exact Multiset.cons_ne_zero
      · exact Multiset.cons_ne_zero
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h1
        · omega
        · rcases Multiset.mem_cons.mp h1 with rfl | h2
          · nlinarith only [ht2, hm3]
          · rcases Multiset.mem_replicate.mp h2 with ⟨_, rfl⟩; nlinarith only [ht2, hm3]
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h1
        · exact hvB_pos
        · rw [Multiset.mem_replicate] at h1; clear * - h1 hm3; omega
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, dB]; ring
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        have h1 : k_inf * (t * m) + aB * (t * m) = a * (t * m) := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hki_a_and_c.1]
        have h2 : cA * m + bB * m = b * m := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hki_pb hki_p; omega)]
        have h3 : m * v0 + cA * m = k_inf * (t * m) := by
          have : v0 + cA = k_inf * t := by
            have : k_inf * (t + 1) = k_inf * t + k_inf := by ring
            clear * - this hki_p hki_lt_mul; omega
          calc m * v0 + cA * m = (v0 + cA) * m := by ring
            _ = k_inf * t * m := by rw [this]
            _ = k_inf * (t * m) := by ring
        clear * - hBd hCd h1 h2 h3 hvB_pos; omega
      · have hg1 : ((1 ::ₘ (t * m + dw) ::ₘ Multiset.replicate aB (t * m)) +
            (vB ::ₘ Multiset.replicate bB m)).gcd = 1 := multiset_gcd_eq_one_of_mem_one (by simp)
        rw [hg1, one_mul]
        simp only [Multiset.card_cons, Multiset.card_replicate]
        have h1 : dB = vB + bB * m := by
          have h1a : k_inf * (t * m) + aB * (t * m) = a * (t * m) := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hki_a_and_c.1]
          have h2a : cA * m + bB * m = b * m := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hki_pb hki_p; omega)]
          have h3a : m * v0 + cA * m = k_inf * (t * m) := by
            have : v0 + cA = k_inf * t := by
              have : k_inf * (t + 1) = k_inf * t + k_inf := by ring
              clear * - this hki_p hki_lt_mul; omega
            calc m * v0 + cA * m = (v0 + cA) * m := by ring
              _ = k_inf * t * m := by rw [this]
              _ = k_inf * (t * m) := by ring
          clear * - hBd hCd h1a h2a h3a hvB_pos; omega
        have hd1 : 3 * bB ≤ dB := by nlinarith only [h1, hm3, hvB_pos]
        have hd2 : 6 * (aB + 1) ≤ dB := by
          have : (aB + 1) * (t * m) = t * m + aB * (t * m) := by ring
          have h6 : 6 ≤ t * m := by nlinarith only [ht2, hm3]
          dsimp only [dB]; nlinarith only [this, h6]
        clear * - hd1 hd2; omega
    rcases m_inflate_digon_glue (by dsimp only [d0]; nlinarith only [hki_1, ht2] : 1 ≤ d0)
        (by omega : 2 ≤ m) hT_A hT_B with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    have hdim : d0 * m + dB = d := by
      have h1 : d0 * m + aB * (t * m) = a * (t * m) := by
        have : d0 * m = k_inf * (t * m) := by dsimp [d0]; ring
        rw [this, ← Nat.add_mul, Nat.add_sub_cancel' hki_a_and_c.1]
      clear * - hBd h1; omega
    apply realizable_cast hdim
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hf1_eq : (Multiset.replicate k_inf t).card + (Multiset.replicate cA 1).card = p := by
        simp only [Multiset.card_replicate]; clear * - hki_p; omega
      have hf2_eq : 1 + ((1 ::ₘ (t * m + dw) ::ₘ Multiset.replicate aB (t * m)).card +
          (Multiset.replicate bB m).card) = q := by
        simp only [Multiset.card_cons, Multiset.card_replicate]
        clear * - hBC hki_a_and_c hki_p hki_pb; omega
      rw [hf1_eq, hf2_eq]; congr 2; congr 1
      have hsumx : (fullCycleType x).sum = d := by rw [fullCycleType_sum x, hdim]
      rw [hfx, hf1_eq, hf2_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
        smul_eq_mul, mul_one] at hsumx
      clear * - hsumx hd; omega
    · rw [hfy, Multiset.map_replicate, show m * t = t * m by ring]
      have hrep : Multiset.replicate k_inf (t * m) + Multiset.replicate aB (t * m) =
          Multiset.replicate a (t * m) := by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' hki_a_and_c.1]
      rw [← hrep]; simp only [← Multiset.singleton_add]; abel
    · rw [hfz, Multiset.map_replicate, mul_one]
      have hv_eq : m * v0 + vB = v := by clear * - hvB_pos; omega
      have hrep : Multiset.replicate cA m + Multiset.replicate bB m = Multiset.replicate b m := by
        rw [← Multiset.replicate_add, Nat.add_sub_cancel' (by clear * - hki_pb hki_p; omega)]
      rw [hv_eq, hrep]

/-- Case 2 subcase C: `B = [1, m + dw, m^a]`, `C = [v, (t*m)^b]` (`t ≥ 2`, `dw ≤ 2`, `m ≥ 3`). -/
private lemma h3_case2_const_c_tm {d p q s m t a b dw v : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (_hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hm3 : 3 ≤ m) (ht2 : 2 ≤ t) (hdw : dw ≤ 2) (_ha2 : 2 ≤ a) (hb3 : 3 ≤ b)
    (hBC : (a + 2) + (b + 1) = p + q)
    (hBd : 1 + (m + dw) + a * m = d) (hCd : v + b * (t * m) = d)
    (hv_ge : t * m ≤ v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (m + dw) ::ₘ Multiset.replicate a m ∧
      fullCycleType z = v ::ₘ Multiset.replicate b (t * m) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbt_le : b * t ≤ a := by
    by_contra hlt
    have h1 : a + 1 ≤ b * t := by omega
    have hmul : (a + 1) * m ≤ b * t * m := Nat.mul_le_mul_right m h1
    have h2 : (m + dw) + a * m = (a + 1) * m + dw := by ring
    have h3 : b * (t * m) = b * t * m := by ring
    have htm : 4 ≤ t * m := by nlinarith only [ht2, hm3]
    clear * - hBd hCd hmul h2 h3 hv_ge htm hdw hm3; omega
  set k := min (b + 1) p
  have hk2 : 2 ≤ k := by clear * - hp3 hb3; omega
  have hkb : k ≤ b + 1 := min_le_left _ _
  have hkp : k ≤ p := min_le_right _ _
  set s1 := min (p - k) ((k - 1) * (t - 1))
  set r_extra := (p - k) - s1
  have hr_ext_le : r_extra ≤ a - b * t := by
    by_cases hpb : p ≤ b + 1
    · have hk_eq : k = p := Nat.min_eq_right hpb
      have : r_extra = 0 := by clear * - hk_eq; omega
      omega
    · have hk_eq : k = b + 1 := Nat.min_eq_left (by omega)
      by_cases hs1_c : p - k ≤ (k - 1) * (t - 1)
      · have : r_extra = 0 := by clear * - hs1_c; omega
        omega
      · have hs1_eq : s1 = b * (t - 1) := by
          have : k - 1 = b := by omega
          rw [← this]; exact Nat.min_eq_right (by omega)
        have hbt_eq : b + b * (t - 1) = b * t := by
          calc b + b * (t - 1) = b * (1 + (t - 1)) := by ring
            _ = b * t := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ t)]
        have hp_a : p - 1 ≤ a := by clear * - hBC hpq hpb; omega
        clear * - hk_eq hs1_eq hbt_eq hp_a hbt_le; omega
  rcases exists_split_const_list (k - 1) (t - 1) s1 (min_le_right _ _) with ⟨L, hLlen, hLall, hLs1, hLs2⟩
  have hLtot : (L.map (fun p => p.1 + p.2)).sum = (k - 1) * (t - 1) := by
    have hmap : L.map (fun p => p.1 + p.2) = List.replicate (k - 1) (t - 1) := by
      apply List.ext_getElem
      · simp [hLlen]
      · intro i _ _; simp only [List.getElem_map, List.getElem_replicate]
        exact hLall _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hLval : (L.map (fun p => (1 + p.1 + p.2) * m) : Multiset ℕ) = Multiset.replicate (k - 1) (t * m) := by
    have hmap : L.map (fun p => (1 + p.1 + p.2) * m) = List.replicate (k - 1) (t * m) := by
      apply List.ext_getElem
      · simp [hLlen]
      · intro i hi1 _; simp only [List.length_map] at hi1; simp only [List.getElem_map, List.getElem_replicate]
        have hp := hLall L[i] (List.getElem_mem hi1)
        have : 1 + L[i].1 + L[i].2 = t := by omega
        rw [this]
    rw [hmap]; rfl
  rcases dk_attach_list_z k m hk2 (by omega) L (by omega) with
    ⟨x0, y0, z0, uF1, uF2, _, hxyz0, htr0, hfx0, hfy0, hfz0, hzu1_0, hzu2_0, hzsc_0,
      hxf1_0, hxf2_0, hnx_0, _, hy2_0, _, _⟩
  have hfx0' : fullCycleType x0 = (k + s1) ::ₘ (k + ((k - 1) * (t - 1) - s1)) ::ₘ
      Multiset.replicate (k * (m - 2) + (k - 1) * (t - 1) * (m - 1)) 1 := by
    rw [hfx0, hLs1, hLs2, hLtot]
  have hfy0' : fullCycleType y0 = m ::ₘ Multiset.replicate (k - 1 + (k - 1) * (t - 1)) m := by
    rw [hfy0, hLtot, ← Multiset.replicate_succ]; congr 1; omega
  have hfz0' : fullCycleType z0 = m ::ₘ Multiset.replicate (k - 1) (t * m) := by
    rw [hfz0, hLval, show k - 1 - L.length = 0 by omega, Multiset.replicate_zero, add_zero]
  rw [hLs1] at hxf1_0
  rw [hLs2] at hxf2_0
  rcases two_face_boost_at_u0 dw
      ⟨x0, y0, z0, uF1, uF2, hxyz0, htr0, hfx0', hfy0', hfz0', hy2_0, hzu2_0, hzsc_0, hxf1_0, hxf2_0, hnx_0⟩ with
    ⟨x1, y1, z1, vF1, vF2, hxyz1, htr1, hfx1, hfy1, hfz1, _, hzu2, hzsc, hxf1, hxf2, hnx⟩
  have hzu1 : oL z1 vF1 = m + dw := by rw [← oL_of_sameCycle hzsc, hzu2]
  have hkt_eq : (k - 1) + (k - 1) * (t - 1) = (k - 1) * t := by
    calc (k - 1) + (k - 1) * (t - 1) = (k - 1) * (1 + (t - 1)) := by ring
      _ = (k - 1) * t := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ t)]
  have hused_le : (k - 1) * t + r_extra ≤ a := by
    have : (k - 1) * t ≤ b * t := Nat.mul_le_mul_right t (by omega)
    clear * - this hr_ext_le hbt_le; omega
  set a_rem := a - (k - 1) * t - r_extra
  set b_rem := b + 1 - k
  set v_rem := v - (m + dw) - r_extra * m
  have hv_rem_pos : 1 ≤ v_rem := by
    have h1 : (m + dw) + a * m = (a + 1) * m + dw := by ring
    have h2 : b * (t * m) = b * t * m := by ring
    have h3 : (b * t + r_extra) * m ≤ a * m := Nat.mul_le_mul_right m (by clear * - hr_ext_le hbt_le; omega)
    have h4 : (b * t + r_extra) * m = b * t * m + r_extra * m := by ring
    clear * - hBd hCd h1 h2 h3 h4; omega
  have hT_rem : HasMultiTree (1 + a_rem * m) (1 ::ₘ Multiset.replicate a_rem m)
      (v_rem ::ₘ Multiset.replicate b_rem (t * m)) := by
    apply universal_multiTree (a_rem + b_rem + 2)
    · simp only [Multiset.card_cons, Multiset.card_replicate]; omega
    · exact Multiset.cons_ne_zero
    · exact Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
      · omega
      · rw [Multiset.mem_replicate] at h; clear * - h hm3; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
      · exact hv_rem_pos
      · rcases Multiset.mem_replicate.mp h with ⟨_, rfl⟩; nlinarith only [ht2, hm3]
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : a * m = (k - 1) * t * m + r_extra * m + a_rem * m := by
        have : a = (k - 1) * t + r_extra + a_rem := by clear * - hused_le; omega
        rw [this]; ring
      have h2 : b * (t * m) = (k - 1) * t * m + b_rem * (t * m) := by
        have : b = (k - 1) + b_rem := by clear * - hk2 hkb; omega
        rw [this]; ring
      clear * - hBd hCd h1 h2 hv_rem_pos; omega
    · have hg1 : ((1 ::ₘ Multiset.replicate a_rem m) + (v_rem ::ₘ Multiset.replicate b_rem (t * m))).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (by simp)
      rw [hg1, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]
      have hbr_le : b_rem * t ≤ a_rem := by
        have h1 : (b - (k - 1)) * t = b * t - (k - 1) * t := Nat.sub_mul b (k - 1) t
        have h2 : b_rem = b - (k - 1) := by clear * - hk2 hkb; omega
        rw [h2, h1]; clear * - hr_ext_le hbt_le; omega
      have h3 : b_rem ≤ b_rem * t := by nlinarith only [ht2]
      have h4 : 3 * a_rem ≤ a_rem * m := by nlinarith only [hm3]
      clear * - hbr_le h3 h4; omega
  rcases two_face_finish_z0 x1 y1 z1 vF1 vF2 hxyz1 htr1 hfx1 hfy1 hfz1 hzu1 hzu2 hzsc hxf1 hxf2 hnx
      (by omega : 1 ≤ m) hT_rem with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : k * m + (k - 1) * (t - 1) * m + dw + r_extra * m + (1 + a_rem * m) = d := by
    have h1 : k * m + (k - 1) * (t - 1) * m = m + (k - 1) * t * m := by
      have : k + (k - 1) * (t - 1) = 1 + (k - 1) * t := by clear * - hkt_eq hk2; omega
      calc k * m + (k - 1) * (t - 1) * m = (k + (k - 1) * (t - 1)) * m := by ring
        _ = (1 + (k - 1) * t) * m := by rw [this]
        _ = m + (k - 1) * t * m := by ring
    have h2 : (k - 1) * t * m + r_extra * m + a_rem * m = a * m := by
      have : (k - 1) * t + r_extra + a_rem = a := by clear * - hused_le; omega
      rw [← this]; ring
    clear * - hBd h1 h2; omega
  have hdim_in : k * m + (L.map (fun p => p.1 + p.2)).sum * m + dw + r_extra * m + (1 + a_rem * m) = d := by
    rw [hLtot]; exact hdim
  apply realizable_cast hdim_in
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf1_eq : k + s1 + r_extra = p := by clear * - hkp; omega
    have hf2_eq : k + ((k - 1) * (t - 1) - s1) + ((1 ::ₘ Multiset.replicate a_rem m).card +
        (Multiset.replicate b_rem (t * m)).card) = q := by
      simp only [Multiset.card_cons, Multiset.card_replicate]
      clear * - hBC hk2 hkb hkp hkt_eq hused_le; omega
    rw [hf1_eq, hf2_eq]; congr 2; congr 1
    have hsumx : (fullCycleType x).sum = d := by rw [fullCycleType_sum x, hdim_in]
    rw [hfx, hf1_eq, hf2_eq, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
      smul_eq_mul, mul_one] at hsumx
    clear * - hsumx hd; omega
  · rw [hfy]
    have hrep : Multiset.replicate (k - 1 + (k - 1) * (t - 1)) m + Multiset.replicate r_extra m +
        Multiset.replicate a_rem m = Multiset.replicate a m := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
      clear * - hkt_eq hused_le; omega
    rw [← hrep]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]
    have hv_eq : m + dw + r_extra * m + v_rem = v := by clear * - hv_rem_pos; omega
    have hrep : Multiset.replicate (k - 1) (t * m) + Multiset.replicate b_rem (t * m) =
        Multiset.replicate b (t * m) := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hk2 hkb; omega
    rw [hv_eq, hrep]

/-- Case 2 `Q1(lo)` failure discharge: algebraically forced to `p = q`, `B = [1, b0^{a+1}]`,
    `v = 1 + (p - 1)*b0`, `Cp0.sum = lo * b0`; closed by the exact 3-way dichotomy on `g_all = (b0 ::ₘ Cp0).gcd`. -/
private lemma h3_case2_Q1_fail {d p s b0 v lo a : ℕ} {Cp0 : Multiset ℕ}
    (hp3 : 3 ≤ p) (_hs2 : 2 ≤ s) (hd : p + p + s = d)
    (hm3 : 3 ≤ (b0 ::ₘ Cp0).gcd)
    (hlo1 : 1 ≤ lo) (hCp3 : 3 ≤ Cp0.card) (hlo_eq : lo + Cp0.card = p - 1)
    (ha_eq : a + 1 = 2 * p - 2 - Cp0.card)
    (hCp_pos : ∀ y ∈ Cp0, 0 < y) (hb0_pos : 0 < b0)
    (hv_eq : v = 1 + (p - 1) * b0) (hCp_sum : Cp0.sum = lo * b0)
    (hBd : 1 + (a + 1) * b0 = d) (hCd : v + Cp0.sum = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ p ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ Multiset.replicate (a + 1) b0 ∧
      fullCycleType z = v ::ₘ Cp0 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set g := (b0 ::ₘ Cp0).gcd
  have hg3 : 3 ≤ g := hm3
  have hgb0 : g ∣ b0 := Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
  have hgCp : ∀ y ∈ Cp0, g ∣ y := fun y hy => Multiset.gcd_dvd (Multiset.mem_cons_of_mem hy)
  set t := b0 / g
  have htg : t * g = b0 := Nat.div_mul_cancel hgb0
  have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hb0_pos hgb0) (by omega)
  by_cases ht_eq1 : t = 1
  · -- Subcase 1: b0 = g; use dk_attach_list_z (|Cp0| + 1) g + r_extra = |Cp0| on F1 + star T_rem on F2
    have hb0_g : b0 = g := by rw [← htg, ht_eq1, one_mul]
    set k := Cp0.card + 1
    have hk4 : 4 ≤ k := by omega
    let L : List (ℕ × ℕ) := Cp0.toList.map (fun y => (y / g - 1, 0))
    have hLlen : L.length = Cp0.card := by simp [L]
    have hL_snd : (L.map Prod.snd).sum = 0 := by
      have : L.map Prod.snd = List.replicate Cp0.card 0 := by
        apply List.ext_getElem
        · simp [L]
        · intro i _ _; simp [L]
      rw [this, List.sum_replicate, smul_eq_mul, mul_zero]
    have hL_fst_eq : (L.map (fun p => p.1 + p.2)).sum = (L.map Prod.fst).sum := by
      congr 1; apply List.ext_getElem
      · simp [L]
      · intro i _ _; simp [L]
    have hL_val : (L.map (fun p => (1 + p.1 + p.2) * g) : Multiset ℕ) = Cp0 := by
      have hmap : L.map (fun p => (1 + p.1 + p.2) * g) = Cp0.toList := by
        apply List.ext_getElem
        · simp [L]
        · intro i hi1 hi2
          simp only [L, List.getElem_map, add_zero]
          have hmem : Cp0.toList[i] ∈ Cp0 := Multiset.mem_toList.mp (List.getElem_mem hi2)
          have hdvd := hgCp _ hmem
          have hpos := hCp_pos _ hmem
          have hge1 : 1 ≤ Cp0.toList[i] / g := Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by omega)
          rw [Nat.add_sub_cancel' hge1, Nat.div_mul_cancel hdvd]
      rw [hmap, Multiset.coe_toList]
    have hL_s1 : (L.map Prod.fst).sum + Cp0.card = lo := by
      have h1 := congrArg Multiset.sum hL_val
      have h2 : ((L.map (fun p => (1 + p.1 + p.2) * g) : Multiset ℕ)).sum =
          (Cp0.card + (L.map Prod.fst).sum) * g := by
        rw [Multiset.sum_coe]
        have : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 = 0) →
            (l.map (fun p => (1 + p.1 + p.2) * g)).sum = (l.length + (l.map Prod.fst).sum) * g := by
          intro l; induction l with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hall; have hhd := hall hd List.mem_cons_self
            have htl := ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
            simp only [List.map_cons, List.sum_cons, List.length_cons, htl, hhd, add_zero]; ring
        rw [this L (fun p hp => by
          rcases List.mem_map.mp hp with ⟨y, _, rfl⟩; rfl), hLlen]
      rw [h2, hCp_sum, hb0_g] at h1
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < g) h1
      omega
    rcases dk_attach_list_z k g (by omega) (by omega) L (by omega) with
      ⟨x0, y0, z0, uF1, uF2, _, hxyz0, htr0, hfx0, hfy0, hfz0, hzu1, hzu2, hzsc, hxf1, hxf2, hnx, _, _, _, _⟩
    have hfx0' : fullCycleType x0 = (k + (L.map Prod.fst).sum) ::ₘ (k + 0) ::ₘ
        Multiset.replicate (k * (g - 2) + (L.map Prod.fst).sum * (g - 1)) 1 := by
      rw [hfx0, hL_fst_eq, hL_snd]
    have hfy0' : fullCycleType y0 = Multiset.replicate (k + (L.map Prod.fst).sum) g := by
      rw [hfy0, hL_fst_eq]
    have hfz0' : fullCycleType z0 = g ::ₘ Cp0 := by
      rw [hfz0, hL_val, show k - 1 - L.length = 0 by omega, Multiset.replicate_zero, add_zero]
    rw [hL_snd] at hxf2
    have hT_rem : HasMultiTree (1 + (lo - 1) * g) (1 ::ₘ Multiset.replicate (lo - 1) g)
        ({1 + (lo - 1) * g}) := by
      apply universal_multiTree (lo + 1)
      · simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton]; omega
      · exact Multiset.cons_ne_zero
      · exact Multiset.singleton_ne_zero _
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
        · omega
        · rw [Multiset.mem_replicate] at h; clear * - h hg3; omega
      · intro y hy; rw [Multiset.mem_singleton.mp hy]; omega
      · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      · simp
      · have hg1 : ((1 ::ₘ Multiset.replicate (lo - 1) g) + {1 + (lo - 1) * g}).gcd = 1 :=
          multiset_gcd_eq_one_of_mem_one (by simp)
        rw [hg1, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton]
        have hmul : (lo - 1) * 1 ≤ (lo - 1) * g := Nat.mul_le_mul_left (lo - 1) (by omega)
        clear * - hmul hlo1; omega
    rcases two_face_finish_z0 (r := Cp0.card) (m := g) x0 y0 z0 uF1 uF2 hxyz0 htr0 hfx0' hfy0' hfz0'
        hzu1 hzu2 hzsc hxf1 hxf2 hnx (by omega) hT_rem with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    have hdim : k * g + (L.map (fun p => p.1 + p.2)).sum * g + Cp0.card * g + (1 + (lo - 1) * g) = d := by
      rw [hL_fst_eq]
      have htot : k + (L.map Prod.fst).sum + Cp0.card + (lo - 1) = a + 1 := by
        clear * - hL_s1 hlo_eq ha_eq hlo1; omega
      have h1 : k * g + (L.map Prod.fst).sum * g + Cp0.card * g + (lo - 1) * g = (a + 1) * g := by
        rw [← htot]; ring
      rw [hb0_g] at hBd; clear * - hBd h1; omega
    apply realizable_cast hdim
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
      have hf1 : k + (L.map Prod.fst).sum + Cp0.card = p := by clear * - hL_s1 hlo_eq hp3; omega
      have hf2 : k + 0 + ((1 ::ₘ Multiset.replicate (lo - 1) g).card + (0 : Multiset ℕ).card) = p := by
        simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.card_zero]
        clear * - hlo_eq hlo1; omega
      rw [hf1, hf2]; congr 2; congr 1
      have hsumx : (fullCycleType x).sum = d := by rw [fullCycleType_sum x, hdim]
      rw [hfx, hf1, hf2, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
        smul_eq_mul, mul_one] at hsumx
      clear * - hsumx hd; omega
    · rw [hfy, hb0_g]
      have hrep : Multiset.replicate (k + (L.map Prod.fst).sum) g + Multiset.replicate Cp0.card g +
          Multiset.replicate (lo - 1) g = Multiset.replicate (a + 1) g := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
        clear * - hL_s1 hlo_eq ha_eq hlo1; omega
      rw [← hrep]; simp only [← Multiset.singleton_add]; abel
    · rw [hfz, add_zero, hv_eq, hb0_g]
      have : g + Cp0.card * g + (1 + (lo - 1) * g) = 1 + (p - 1) * g := by
        have h1 : 1 + Cp0.card + (lo - 1) = p - 1 := by clear * - hlo_eq hlo1; omega
        calc g + Cp0.card * g + (1 + (lo - 1) * g) = 1 + (1 + Cp0.card + (lo - 1)) * g := by ring
          _ = 1 + (p - 1) * g := by rw [h1]
      rw [this]
  · have ht2 : 2 ≤ t := by omega
    by_cases hinf : p ≤ (lo + 1) * t
    · -- Subcase 2: t >= 2 and (lo + 1) * t >= p -> m_inflate_digon_glue!
      set C0 := Cp0.map (· / g)
      have hC0_map : C0.map (g * ·) = Cp0 := (multiset_div_gcd (by omega : 0 < g) hgCp).1
      have hC0_sum : C0.sum = lo * t := by
        have h1 := (multiset_div_gcd (by omega : 0 < g) hgCp).2
        rw [hCp_sum, ← htg] at h1
        have h2 : lo * (t * g) = (lo * t) * g := by ring
        rw [h2] at h1
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < g) h1
      have hC0_card : C0.card = Cp0.card := Multiset.card_map _ _
      have hgcd_A : (Multiset.replicate (lo + 1) t + (t ::ₘ C0)).gcd = 1 := by
        have hdiv : ∀ x ∈ (b0 ::ₘ Cp0), (g * (Multiset.replicate (lo + 1) t + (t ::ₘ C0)).gcd) ∣ x := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · rw [← htg, mul_comm t g]
            exact Nat.mul_dvd_mul_left g (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
          · have hxg := hgCp x hx'
            have hmem : x / g ∈ C0 := Multiset.mem_map.mpr ⟨x, hx', rfl⟩
            have h1 : (Multiset.replicate (lo + 1) t + (t ::ₘ C0)).gcd ∣ x / g :=
              Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hmem)))
            rw [← Nat.mul_div_cancel' hxg]
            exact Nat.mul_dvd_mul_left g h1
        have hle : g * (Multiset.replicate (lo + 1) t + (t ::ₘ C0)).gcd ≤ g :=
          dvd_le_of_pos (by omega) ((Multiset.dvd_gcd).mpr hdiv)
        have hpos : 0 < (Multiset.replicate (lo + 1) t + (t ::ₘ C0)).gcd :=
          multiset_gcd_pos (by simp) (fun x hx => by
            rcases Multiset.mem_add.mp hx with h1 | h2
            · rw [Multiset.mem_replicate] at h1; clear * - h1 ht2; omega
            · rcases Multiset.mem_cons.mp h2 with rfl | h3
              · omega
              · rcases Multiset.mem_map.mp h3 with ⟨y, hy, rfl⟩
                exact Nat.div_pos (Nat.le_of_dvd (hCp_pos y hy) (hgCp y hy)) (by omega))
        nlinarith only [hle, hpos, hg3]
      have hT_A : HasMultiTree ((lo + 1) * t) (Multiset.replicate (lo + 1) t) (t ::ₘ C0) := by
        apply universal_multiTree (p + 1)
        · simp only [Multiset.card_cons, Multiset.card_replicate, hC0_card]; clear * - hlo_eq hp3; omega
        · exact Multiset.card_pos.mp (by simp)
        · exact Multiset.cons_ne_zero
        · intro x hx; rw [Multiset.mem_replicate] at hx; clear * - hx ht2; omega
        · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h3
          · omega
          · rcases Multiset.mem_map.mp h3 with ⟨z, hz, rfl⟩
            exact Nat.div_pos (Nat.le_of_dvd (hCp_pos z hz) (hgCp z hz)) (by omega)
        · simp only [Multiset.sum_replicate, smul_eq_mul]
        · simp only [Multiset.sum_cons, hC0_sum]; ring
        · rw [hgcd_A, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate, hC0_card]
          clear * - hlo_eq hinf hp3; omega
      have hT_B : HasMultiTree (1 + (p - 2) * b0) (1 ::ₘ Multiset.replicate (p - 2) b0)
          ({1 + (p - 2) * b0}) := by
        apply universal_multiTree p
        · simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton]; clear * - hp3; omega
        · exact Multiset.cons_ne_zero
        · exact Multiset.singleton_ne_zero _
        · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
          · omega
          · rcases Multiset.mem_replicate.mp h with ⟨_, rfl⟩; exact hb0_pos
        · intro y hy; rw [Multiset.mem_singleton.mp hy]; omega
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        · simp
        · have hg1 : ((1 ::ₘ Multiset.replicate (p - 2) b0) + {1 + (p - 2) * b0}).gcd = 1 :=
            multiset_gcd_eq_one_of_mem_one (by simp)
          rw [hg1, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.card_singleton]
          have hmul : (p - 2) * 1 ≤ (p - 2) * b0 := Nat.mul_le_mul_left (p - 2) (by omega)
          clear * - hmul hp3; omega
      rcases m_inflate_digon_glue (by nlinarith only [ht2] : 1 ≤ (lo + 1) * t) (by omega : 2 ≤ g) hT_A hT_B with
        ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      have hdim : (lo + 1) * t * g + (1 + (p - 2) * b0) = d := by
        have h1 : (lo + 1) * t * g = (lo + 1) * b0 := by rw [← htg]; ring
        have h2 : (lo + 1) + (p - 2) = a + 1 := by clear * - hlo_eq ha_eq hp3; omega
        rw [h1]
        have h3 : (lo + 1) * b0 + (p - 2) * b0 = (a + 1) * b0 := by rw [← Nat.add_mul, h2]
        clear * - hBd h3; omega
      apply realizable_cast hdim
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx]
        have hf1 : (Multiset.replicate (lo + 1) t).card + C0.card = p := by
          simp only [Multiset.card_replicate, hC0_card]; clear * - hlo_eq hp3; omega
        have hf2 : 1 + ((1 ::ₘ Multiset.replicate (p - 2) b0).card + (0 : Multiset ℕ).card) = p := by
          simp only [Multiset.card_cons, Multiset.card_replicate, Multiset.card_zero]; clear * - hp3; omega
        rw [hf1, hf2]; congr 2; congr 1
        have hsumx : (fullCycleType x).sum = d := by rw [fullCycleType_sum x, hdim]
        rw [hfx, hf1, hf2, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
          smul_eq_mul, mul_one] at hsumx
        clear * - hsumx hd; omega
      · rw [hfy, Multiset.map_replicate, show g * t = b0 by rw [← htg]; ring]
        have hrep : Multiset.replicate (lo + 1) b0 + Multiset.replicate (p - 2) b0 =
            Multiset.replicate (a + 1) b0 := by
          rw [← Multiset.replicate_add]; congr 1; clear * - hlo_eq ha_eq hp3; omega
        rw [← hrep]; simp only [← Multiset.singleton_add]; abel
      · rw [hfz, hC0_map, add_zero, hv_eq, show g * t = b0 by rw [← htg]; ring]
        have : b0 + (1 + (p - 2) * b0) = 1 + (p - 1) * b0 := by
          have : 1 + (p - 2) = p - 1 := by clear * - hp3; omega
          calc b0 + (1 + (p - 2) * b0) = 1 + (1 + (p - 2)) * b0 := by ring
            _ = 1 + (p - 1) * b0 := by rw [this]
        rw [this]
    · -- Subcase 3: t >= 2 and (lo + 1) * t < p -> Cp0.count g >= 2 * t -> dk_attach_all_y_swapped 2 g!
      have hcnt_g : 2 * t ≤ Cp0.count g := by
        have hsum_lb : (2 * Cp0.card - Cp0.count g) * g ≤ Cp0.sum := by
          have hind : ∀ (S : Multiset ℕ), (∀ y ∈ S, 0 < y ∧ g ∣ y) →
              S.count g * g + (S.card - S.count g) * (2 * g) ≤ S.sum := fun S => by
            induction S using Multiset.induction_on with
            | empty => intro _; simp
            | cons a s ih =>
              intro hall
              have ha_p := hall a (Multiset.mem_cons_self _ _)
              have ih' := ih (fun y hy => hall y (Multiset.mem_cons_of_mem hy))
              by_cases ha : a = g
              · subst ha; simp only [Multiset.count_cons_self, Multiset.card_cons, Nat.add_sub_add_right,
                  Multiset.sum_cons]; nlinarith only [ih']
              · have ha_2g : 2 * g ≤ a := by
                  rcases ha_p.2 with ⟨q, rfl⟩
                  have hq0 : q ≠ 0 := by intro hq; subst hq; omega
                  have hq1 : q ≠ 1 := by intro hq; subst hq; rw [mul_one] at ha; exact ha rfl
                  have hq2 : 2 ≤ q := by omega
                  nlinarith only [hq2, hg3]
                simp only [Multiset.count_cons_of_ne (Ne.symm ha), Multiset.card_cons, Multiset.sum_cons]
                have hle : s.count g ≤ s.card := Multiset.count_le_card g s
                have hsub : s.card + 1 - s.count g = (s.card - s.count g) + 1 := by omega
                rw [hsub]; nlinarith only [ih', ha_2g]
          have h1 := hind Cp0 (fun y hy => ⟨hCp_pos y hy, hgCp y hy⟩)
          have hle : Cp0.count g ≤ Cp0.card := Multiset.count_le_card g Cp0
          have h4 : (2 * Cp0.card - Cp0.count g) * g = Cp0.count g * g + (Cp0.card - Cp0.count g) * (2 * g) := by
            zify [hle, show Cp0.count g ≤ 2 * Cp0.card by omega]; ring
          omega
        rw [hCp_sum, ← htg] at hsum_lb
        have h1 : lo * (t * g) = (lo * t) * g := by ring
        rw [h1] at hsum_lb
        have h2 : 2 * Cp0.card - Cp0.count g ≤ lo * t := Nat.le_of_mul_le_mul_right hsum_lb (by omega)
        have hle : Cp0.count g ≤ Cp0.card := Multiset.count_le_card g Cp0
        have h2' : 2 * Cp0.card ≤ lo * t + Cp0.count g := by clear * - h2 hle; omega
        have hinf' : lo * t + t + 1 ≤ p := by
          have : (lo + 1) * t < p := Nat.lt_of_not_ge hinf
          nlinarith only [this]
        have hp_eq : lo + Cp0.card + 1 = p := by clear * - hlo_eq hp3; omega
        nlinarith only [h2', hinf', hp_eq, hlo1, ht2]
      have hrep_le : Multiset.replicate (2 * t - 1) g ≤ Cp0 := by
        rw [Multiset.le_iff_count]; intro x
        by_cases hx : x = g
        · subst hx; simp only [Multiset.count_replicate_self]; omega
        · simp [Multiset.count_replicate, Ne.symm hx]
      rcases Multiset.le_iff_exists_add.mp hrep_le with ⟨Cp0_rem, hCp0_sp⟩
      have hCp_rem_card : Cp0_rem.card + (2 * t - 1) = Cp0.card := by
        have := congrArg Multiset.card hCp0_sp; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hCp_rem_sum : Cp0_rem.sum + (2 * t - 1) * g = Cp0.sum := by
        have := congrArg Multiset.sum hCp0_sp
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      rcases dk_attach_all_y_swapped 2 g le_rfl (by omega) (t - 1) 0 [(t - 1, 0)] rfl with
        ⟨x0, y0, z0, uF1, uF2, hxyz0, htr0, hfx0, hfy0, hfz0, _, hzu1, hzu2, hzsc, hxf1, hxf2, hnx⟩
      have htot_2 : (t - 1 + 0) + ([(t - 1, 0)].map (fun p => p.1 + p.2)).sum = 2 * (t - 1) := by simp; omega
      have hs1_2 : (t - 1) + ([(t - 1, 0)].map Prod.fst).sum = 2 * (t - 1) := by simp; omega
      have hs2_2 : 0 + ([(t - 1, 0)].map Prod.snd).sum = 0 := by simp
      have ht_g : (1 + (t - 1) + 0) * g = b0 := by rw [← htg]; congr 1; omega
      have hfy0' : fullCycleType y0 = b0 ::ₘ {b0} := by
        rw [hfy0]; simp only [List.map_cons, List.map_nil, ht_g]; rfl
      have hfx0' : fullCycleType x0 = (2 + 2 * (t - 1)) ::ₘ (2 + 0) ::ₘ
          Multiset.replicate (2 * (g - 2) + 2 * (t - 1) * (g - 1)) 1 := by
        rw [hfx0, hs1_2, hs2_2, htot_2]
      have hfz0' : fullCycleType z0 = g ::ₘ Multiset.replicate (2 - 1 + 2 * (t - 1)) g := by
        rw [hfz0, htot_2]
      rw [hs1_2] at hxf1
      rw [hs2_2] at hxf2
      set r_ext := p - 2 * t
      have hp_gt_2t : 2 * t < p := by nlinarith only [hinf, hlo1, ht2]
      set a_rem := lo + 2 * t - 3
      set v_rem := v - g - r_ext * b0
      have hv_rem_eq : v_rem = 1 + ((2 * t - 1) * t - 1) * g := by
        have h1 : (p - 1) * b0 = r_ext * b0 + (2 * t - 1) * t * g := by
          rw [← htg]
          have : p - 1 = r_ext + (2 * t - 1) := by clear * - hp_gt_2t ht2; omega
          rw [this]; ring
        have h2 : (2 * t - 1) * t * g = ((2 * t - 1) * t - 1) * g + g := by
          have hpos : 1 ≤ (2 * t - 1) * t := Nat.mul_pos (by omega) (by omega)
          calc (2 * t - 1) * t * g = (((2 * t - 1) * t - 1) + 1) * g := by rw [Nat.sub_add_cancel hpos]
            _ = ((2 * t - 1) * t - 1) * g + g := by ring
        clear * - hv_eq h1 h2; omega
      have hT_rem : HasMultiTree (1 + a_rem * b0) (1 ::ₘ Multiset.replicate a_rem b0) (v_rem ::ₘ Cp0_rem) := by
        apply universal_multiTree (p - 1)
        · simp only [Multiset.card_cons, Multiset.card_replicate]
          clear * - hlo_eq hCp_rem_card ht2 hlo1; omega
        · exact Multiset.cons_ne_zero
        · exact Multiset.cons_ne_zero
        · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
          · omega
          · rcases Multiset.mem_replicate.mp h with ⟨_, rfl⟩; exact hb0_pos
        · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
          · rw [hv_rem_eq]; omega
          · exact hCp_pos y (hCp0_sp ▸ Multiset.mem_add.mpr (Or.inr h))
        · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        · simp only [Multiset.sum_cons]
          have h1 : Cp0_rem.sum = (lo * t - (2 * t - 1)) * g := by
            rw [hCp_sum, ← htg] at hCp_rem_sum
            have hle : 2 * t - 1 ≤ lo * t := by
              have h1' : Cp0_rem.sum + (2 * t - 1) * g = (lo * t) * g := by
                have : lo * (t * g) = (lo * t) * g := by ring
                omega
              have : (2 * t - 1) * g ≤ (lo * t) * g := by omega
              exact Nat.le_of_mul_le_mul_right this (by omega)
            have : (lo * t - (2 * t - 1)) * g + (2 * t - 1) * g = (lo * t) * g := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hle]
            have : lo * (t * g) = (lo * t) * g := by ring
            omega
          rw [hv_rem_eq, h1, ← htg]
          have hle1 : 2 * t - 1 ≤ lo * t := by
            have h1' : Cp0_rem.sum + (2 * t - 1) * g = (lo * t) * g := by
              rw [hCp_sum, ← htg] at hCp_rem_sum
              have : lo * (t * g) = (lo * t) * g := by ring
              omega
            exact Nat.le_of_mul_le_mul_right (by omega : (2 * t - 1) * g ≤ (lo * t) * g) (by omega)
          have hsum_coeff : ((2 * t - 1) * t - 1) + (lo * t - (2 * t - 1)) = a_rem * t := by
            dsimp only [a_rem]
            zify [hle1, show 1 ≤ 2 * t by omega,
              show 1 ≤ (2 * t - 1) * t from Nat.mul_pos (by omega) (by omega),
              show 3 ≤ lo + 2 * t by omega]; ring
          calc 1 + ((2 * t - 1) * t - 1) * g + (lo * t - (2 * t - 1)) * g
              = 1 + (((2 * t - 1) * t - 1) + (lo * t - (2 * t - 1))) * g := by ring
            _ = 1 + a_rem * t * g := by rw [hsum_coeff]
            _ = 1 + a_rem * (t * g) := by ring
        · have hg1 : ((1 ::ₘ Multiset.replicate a_rem b0) + (v_rem ::ₘ Cp0_rem)).gcd = 1 :=
            multiset_gcd_eq_one_of_mem_one (by simp)
          rw [hg1, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]
          have hCrem_le : Cp0_rem.card * g ≤ Cp0_rem.sum :=
            multiset_sum_ge_mul_card (fun y hy => Nat.le_of_dvd
              (hCp_pos y (hCp0_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
              (hgCp y (hCp0_sp ▸ Multiset.mem_add.mpr (Or.inr hy))))
          have hCrem_card_ub : Cp0_rem.card ≤ lo * t := by
            have : Cp0_rem.sum ≤ (lo * t) * g := by
              rw [hCp_sum, ← htg] at hCp_rem_sum
              have : lo * (t * g) = (lo * t) * g := by ring
              omega
            exact Nat.le_of_mul_le_mul_right (le_trans hCrem_le this) (by omega)
          have hb0_eq : a_rem * b0 = a_rem * t * g := by rw [← htg]; ring
          have hlo_le : lo ≤ a_rem := by clear * - ht2 hlo1; omega
          have h1 : a_rem + 1 + (Cp0_rem.card + 1) - 1 = a_rem + Cp0_rem.card + 1 := by omega
          have h2 : a_rem * t * 3 ≤ a_rem * t * g := Nat.mul_le_mul_left (a_rem * t) hg3
          have h3 : lo * t ≤ a_rem * t := Nat.mul_le_mul_right t hlo_le
          have h4 : a_rem ≤ a_rem * t := by nlinarith only [ht2]
          rw [h1]; clear * - hCrem_card_ub hb0_eq h2 h3 h4; omega
      rcases two_face_finish_z0 (r := r_ext) (m := b0) x0 y0 z0 uF1 uF2 hxyz0 htr0 hfx0' hfy0' hfz0'
          hzu1 hzu2 hzsc hxf1 hxf2 hnx hb0_pos hT_rem with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      have hdim : 2 * g + 2 * (t - 1) * g + r_ext * b0 + (1 + a_rem * b0) = d := by
        have h1 : 2 * g + 2 * (t - 1) * g = 2 * b0 := by
          rw [← htg]; calc 2 * g + 2 * (t - 1) * g = 2 * ((1 + (t - 1)) * g) := by ring
            _ = 2 * (t * g) := by rw [Nat.add_sub_cancel' (by omega : 1 ≤ t)]
        have h2 : 2 + r_ext + a_rem = a + 1 := by clear * - ha_eq hlo_eq hp_gt_2t ht2 hlo1; omega
        rw [h1]
        have h3 : 2 * b0 + r_ext * b0 + a_rem * b0 = (a + 1) * b0 := by rw [← h2]; ring
        clear * - hBd h3; omega
      have hdim_in : 2 * g + ((t - 1 + 0) + ([(t - 1, 0)].map (fun p => p.1 + p.2)).sum) * g +
          r_ext * b0 + (1 + a_rem * b0) = d := by rw [htot_2]; exact hdim
      apply realizable_cast hdim_in
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx]
        have hf1 : 2 + 2 * (t - 1) + r_ext = p := by clear * - hp_gt_2t ht2; omega
        have hf2 : 2 + 0 + ((1 ::ₘ Multiset.replicate a_rem b0).card + Cp0_rem.card) = p := by
          simp only [Multiset.card_cons, Multiset.card_replicate]
          clear * - hlo_eq hCp_rem_card ht2 hlo1; omega
        rw [hf1, hf2]; congr 2; congr 1
        have hsumx : (fullCycleType x).sum = d := by rw [fullCycleType_sum x, hdim_in]
        rw [hfx, hf1, hf2, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
          smul_eq_mul, mul_one] at hsumx
        clear * - hsumx hd; omega
      · rw [hfy]
        have hrep : Multiset.replicate 2 b0 + Multiset.replicate r_ext b0 + Multiset.replicate a_rem b0 =
            Multiset.replicate (a + 1) b0 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
          clear * - ha_eq hlo_eq hp_gt_2t ht2 hlo1; omega
        have h2b : (b0 ::ₘ {b0} : Multiset ℕ) = Multiset.replicate 2 b0 := rfl
        rw [← hrep, ← h2b]; simp only [← Multiset.singleton_add]; abel
      · rw [hfz, hCp0_sp]
        have hv_eq' : g + r_ext * b0 + v_rem = v := by
          rw [hv_rem_eq, hv_eq]
          have h1 : (p - 1) * b0 = r_ext * b0 + (2 * t - 1) * t * g := by
            rw [← htg]; have : p - 1 = r_ext + (2 * t - 1) := by clear * - hp_gt_2t ht2; omega
            rw [this]; ring
          have h2 : (2 * t - 1) * t * g = ((2 * t - 1) * t - 1) * g + g := by
            have hpos : 1 ≤ (2 * t - 1) * t := Nat.mul_pos (by omega) (by omega)
            calc (2 * t - 1) * t * g = (((2 * t - 1) * t - 1) + 1) * g := by rw [Nat.sub_add_cancel hpos]
              _ = ((2 * t - 1) * t - 1) * g + g := by ring
          omega
        have hrep_eq : 2 - 1 + 2 * (t - 1) = 2 * t - 1 := by clear * - ht2; omega
        rw [hv_eq', hrep_eq]

/-- Case 2 `swapv_opp` overlap discharge (for EITHER `(f1, f2) = (p, q)` OR `(f1, f2) = (q, p)`):
    given an overlap `k` in `helly_2edge_gen` with `(w, c0)` glued and `(b0, v)` reserved,
    `w2 ≠ v2` (mod `m`) and `g * (f2 - 1) ≤ d2 - min w2 v2` (via `Nat.Coprime v m`) hold unconditionally! -/
private lemma h3_case2_swapv_of_overlap {d f1 f2 s w v b0 c0 m k : ℕ} {Bp1 Cp1 : Multiset ℕ}
    (hf1 : 3 ≤ f1) (hf2 : 3 ≤ f2) (hd : f1 + f2 + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hm3 : 3 ≤ m)
    (hb0_dvd : m ∣ b0) (hc0_dvd : m ∣ c0) (hb0_pos : 0 < b0) (hc0_pos : 0 < c0)
    (hv_cop : Nat.Coprime v m)
    (hBp1_bd : ∀ x ∈ Bp1, 2 ≤ x ∧ x ≤ w ∧ m ∣ x)
    (hCp1_bd : ∀ y ∈ Cp1, 2 ≤ y ∧ y ≤ c0 ∧ m ∣ y)
    (hB_sum : 1 + w + b0 + Bp1.sum = d) (hC_sum : c0 + v + Cp1.sum = d)
    (hBC : Bp1.card + Cp1.card + 2 = f1 + f2 - 3)
    (hk_le_B : k ≤ Bp1.card) (hk_f1 : k ≤ f1 - 2) (hkc_le_C : f1 - 2 - k ≤ Cp1.card)
    (hov : max (max (2 + minSum (Bp1.sort (· ≤ ·)) k) (1 + minSum (Cp1.sort (· ≤ ·)) (f1 - 2 - k))) f1 ≤
      min (min (w + maxSum (Bp1.sort (· ≤ ·)) k) ((c0 - 1) + maxSum (Cp1.sort (· ≤ ·)) (f1 - 2 - k))) (d - f2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f1 ::ₘ f2 ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ b0 ::ₘ Bp1 ∧
      fullCycleType z = v ::ₘ c0 ::ₘ Cp1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := Bp1.sort (· ≤ ·)
  set Lc := Cp1.sort (· ≤ ·)
  set kc := f1 - 2 - k
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp1 (· ≤ ·)
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp1 (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = Bp1 := Multiset.sort_eq Bp1 (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = Cp1 := Multiset.sort_eq Cp1 (· ≤ ·)
  have hLb_len : Lb.length = Bp1.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = Cp1.card := Multiset.length_sort (· ≤ ·)
  have hc0_3 : 3 ≤ c0 := le_trans hm3 (Nat.le_of_dvd hc0_pos hc0_dvd)
  have hb0_3 : 3 ≤ b0 := le_trans hm3 (Nat.le_of_dvd hb0_pos hb0_dvd)
  -- Bind opaque overlap endpoints L_ov, R_ov to avoid whnf unfolding of min/max in omega
  obtain ⟨L_ov, hL1, hL2, hL3, hL_ub⟩ : ∃ L_ov,
      2 + minSum Lb k ≤ L_ov ∧ 1 + minSum Lc kc ≤ L_ov ∧ f1 ≤ L_ov ∧
      L_ov ≤ min (min (w + maxSum Lb k) ((c0 - 1) + maxSum Lc kc)) (d - f2) :=
    ⟨max (max (2 + minSum Lb k) (1 + minSum Lc kc)) f1,
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _, hov⟩
  obtain ⟨R_ov, hR1, hR2, hR3, hLR⟩ : ∃ R_ov,
      R_ov ≤ w + maxSum Lb k ∧ R_ov ≤ (c0 - 1) + maxSum Lc kc ∧ R_ov ≤ d - f2 ∧ L_ov ≤ R_ov :=
    ⟨min (min (w + maxSum Lb k) ((c0 - 1) + maxSum Lc kc)) (d - f2),
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      min_le_right _ _, hL_ub⟩
  clear hov hL_ub
  have hgap_b : maxGapOk (w - 2) Lb := by
    intro i hi
    have hi' : i < Lb.length := by omega
    have h1 := hBp1_bd Lb[i] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
    have h2 := hBp1_bd Lb[i + 1] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    omega
  have hgap_c : maxGapOk (c0 - 2) Lc := by
    intro i hi
    have hi' : i < Lc.length := by omega
    have h1 := hCp1_bd Lc[i] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
    have h2 := hCp1_bd Lc[i + 1] ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    omega
  have hstep_b : L_ov - w ≤ minSum Lb k ∨ maxSum Lb k ≤ R_ov - 2 ∨ w - 2 ≤ (R_ov - 2) - (L_ov - w) + 1 := by
    by_cases h0 : L_ov ≤ w
    · exact Or.inl (by clear * - h0; omega)
    · exact Or.inr (Or.inr (by clear * - h0 hLR hw3 hL1; omega))
  rcases discrete_ivt_sorted hsort_b hgap_b (by clear * - hk_le_B hLb_len; omega : k ≤ Lb.length)
      (by clear * - hLR hw3; omega) (by clear * - hL1 hLR; omega)
      (by clear * - hR1 hLR; omega) hstep_b with ⟨B1, B2_rem, hBp_sp, hB1c, hSB_lo, hSB_hi⟩
  rw [hLb_coe] at hBp_sp
  obtain ⟨d1, hd1_B_lo, hd1_B_hi, hd1_L, hd1_R⟩ : ∃ d1,
      2 + B1.sum ≤ d1 ∧ d1 ≤ w + B1.sum ∧ L_ov ≤ d1 ∧ d1 ≤ R_ov :=
    ⟨max (2 + B1.sum) L_ov, le_max_left _ _, by clear * - hSB_lo hw3; omega,
      le_max_right _ _, by clear * - hSB_hi hL1 hLR; omega⟩
  have hstep_c : d1 - (c0 - 1) ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d1 - 1 ∨
      c0 - 2 ≤ (d1 - 1) - (d1 - (c0 - 1)) + 1 := by
    by_cases h0 : d1 ≤ c0 - 1
    · exact Or.inl (by clear * - h0; omega)
    · exact Or.inr (Or.inr (by clear * - h0 hc0_3; omega))
  rcases discrete_ivt_sorted hsort_c hgap_c (by clear * - hkc_le_C hLc_len; omega : kc ≤ Lc.length)
      (by clear * - hc0_3; omega) (by clear * - hd1_L hL2; omega)
      (by clear * - hd1_R hR2; omega) hstep_c with ⟨C1, C2_rem, hCp_sp, hC1c, hSC_lo, hSC_hi⟩
  rw [hLc_coe] at hCp_sp
  obtain ⟨w1, hw1_eq⟩ : ∃ w1, w1 = d1 - 1 - B1.sum := ⟨_, rfl⟩
  obtain ⟨v1, hv1_eq⟩ : ∃ v1, v1 = d1 - C1.sum := ⟨_, rfl⟩
  obtain ⟨w2, hw2_eq⟩ : ∃ w2, w2 = w - w1 := ⟨_, rfl⟩
  obtain ⟨v2, hv2_eq⟩ : ∃ v2, v2 = c0 - v1 := ⟨_, rfl⟩
  have hw1_ge : 1 ≤ w1 := by clear * - hw1_eq hd1_B_lo; omega
  have hw2_ge : 1 ≤ w2 := by clear * - hw1_eq hw2_eq hd1_B_hi hw3; omega
  have hv1_ge : 1 ≤ v1 := by clear * - hv1_eq hSC_hi hd1_B_lo; omega
  have hv2_ge : 1 ≤ v2 := by clear * - hv1_eq hv2_eq hSC_lo hc0_3; omega
  have hwv1 : 3 ≤ w1 + v1 := by
    by_contra hlt
    have hw1_1 : w1 = 1 := by clear * - hw1_ge hv1_ge hlt; omega
    have hv1_1 : v1 = 1 := by clear * - hw1_ge hv1_ge hlt; omega
    have hm_B1 : m ∣ B1.sum :=
      Multiset.dvd_sum (fun x hx => (hBp1_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inl hx))).2.2)
    have hm_C1 : m ∣ C1.sum :=
      Multiset.dvd_sum (fun y hy => (hCp1_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inl hy))).2.2)
    have hdiff : C1.sum = B1.sum + 1 := by clear * - hw1_eq hv1_eq hw1_1 hv1_1 hd1_B_lo hSC_hi; omega
    have hm_1 : m ∣ 1 := (Nat.dvd_add_right hm_B1).mp (hdiff ▸ hm_C1)
    have := Nat.le_of_dvd one_pos hm_1; clear * - this hm3; omega
  have hB2_sum : B1.sum + B2_rem.sum = Bp1.sum := by
    have := congrArg Multiset.sum hBp_sp; simp only [Multiset.sum_add] at this; omega
  have hC2_sum : C1.sum + C2_rem.sum = Cp1.sum := by
    have := congrArg Multiset.sum hCp_sp; simp only [Multiset.sum_add] at this; omega
  have hB2_card : B2_rem.card + k = Bp1.card := by
    have := congrArg Multiset.card hBp_sp; simp only [Multiset.card_add, hB1c] at this; omega
  have hC2_card : C2_rem.card + kc = Cp1.card := by
    have := congrArg Multiset.card hCp_sp; simp only [Multiset.card_add, hC1c] at this; omega
  have hw2_sum : w2 + (b0 ::ₘ B2_rem).sum = d - d1 := by
    simp only [Multiset.sum_cons]; clear * - hB_sum hB2_sum hw1_eq hw2_eq hd1_B_lo hd1_B_hi hd1_R hR3 hw3; omega
  have hv2_sum : v2 + (v ::ₘ C2_rem).sum = d - d1 := by
    simp only [Multiset.sum_cons]; clear * - hC_sum hC2_sum hv1_eq hv2_eq hSC_lo hSC_hi hd1_R hR3 hc0_3; omega
  have hm_B2 : m ∣ (b0 ::ₘ B2_rem).sum := by
    rw [Multiset.sum_cons]
    exact Nat.dvd_add hb0_dvd (Multiset.dvd_sum (fun x hx => (hBp1_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hx))).2.2))
  have hm_C2 : m ∣ C2_rem.sum :=
    Multiset.dvd_sum (fun y hy => (hCp1_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hy))).2.2)
  have hne_wv2 : w2 ≠ v2 := by
    intro heq
    rw [heq] at hw2_sum
    have hsum_eq : (b0 ::ₘ B2_rem).sum = v + C2_rem.sum := by
      simp only [Multiset.sum_cons] at hv2_sum; clear * - hw2_sum hv2_sum; omega
    have hm_v : m ∣ v := (Nat.dvd_add_left hm_C2).mp (hsum_eq ▸ hm_B2)
    have hcop_1 : m ∣ Nat.gcd v m := Nat.dvd_gcd hm_v dvd_rfl
    rw [hv_cop.gcd_eq_one] at hcop_1
    have := Nat.le_of_dvd one_pos hcop_1; clear * - this hm3; omega
  -- Prove gcd bound unconditionally using Nat.Coprime v m!
  have hgcd_T2 : ((Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) ::ₘ ((b0 ::ₘ B2_rem) + (v ::ₘ C2_rem))).gcd *
      ((b0 ::ₘ B2_rem).card + (v ::ₘ C2_rem).card) ≤ (d - d1) - min w2 v2 := by
    set g := ((Int.natAbs ((w2 : ℤ) - (v2 : ℤ))) ::ₘ ((b0 ::ₘ B2_rem) + (v ::ₘ C2_rem))).gcd
    have hf2_c : (b0 ::ₘ B2_rem).card + (v ::ₘ C2_rem).card = f2 - 1 := by
      simp only [Multiset.card_cons]; clear * - hBC hB2_card hC2_card hk_f1 hf1 hf2; omega
    by_cases hg1 : g ≤ 1
    · have hsum3 : ((b0 ::ₘ B2_rem).card + (v ::ₘ C2_rem).card) * 2 ≤
          (b0 ::ₘ B2_rem).sum + (v ::ₘ C2_rem).sum := by
        rw [← Multiset.card_add, ← Multiset.sum_add]
        exact multiset_sum_ge_mul_card (fun x hx => by
          rcases Multiset.mem_add.mp hx with hb | hc
          · rcases Multiset.mem_cons.mp hb with rfl | hb'; clear * - hb0_3; omega
            exact (hBp1_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hb'))).1
          · rcases Multiset.mem_cons.mp hc with rfl | hc'; clear * - hv3; omega
            exact (hCp1_bd x (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hc'))).1)
      have hmin : 2 * min w2 v2 ≤ w2 + v2 := by clear * -; omega
      have hg_le : g * ((b0 ::ₘ B2_rem).card + (v ::ₘ C2_rem).card) ≤
          (b0 ::ₘ B2_rem).card + (v ::ₘ C2_rem).card := by nlinarith only [hg1]
      clear * - hsum3 hmin hg_le hw2_sum hv2_sum; omega
    · have hg2 : 2 ≤ g := by clear * - hg1; omega
      have hgv : g ∣ v := Multiset.gcd_dvd (Multiset.mem_cons_of_mem
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
      have hcop_gm : Nat.Coprime g m := Nat.Coprime.coprime_dvd_left hgv hv_cop
      have h3g : ∀ x ∈ (b0 ::ₘ B2_rem) + C2_rem, 3 * g ≤ x := fun x hx => by
        have hgx : g ∣ x := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (by
          rcases Multiset.mem_add.mp hx with hb | hc
          · exact Multiset.mem_add.mpr (Or.inl hb)
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hc))))
        have hmx : m ∣ x := by
          rcases Multiset.mem_add.mp hx with hb | hc
          · rcases Multiset.mem_cons.mp hb with rfl | hb'; exact hb0_dvd
            exact (hBp1_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hb'))).2.2
          · exact (hCp1_bd x (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hc))).2.2
        have hpos : 0 < x := by
          rcases Multiset.mem_add.mp hx with hb | hc
          · rcases Multiset.mem_cons.mp hb with rfl | hb'; exact hb0_pos
            have := (hBp1_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hb'))).1; omega
          · have := (hCp1_bd x (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hc))).1; omega
        have hgm_x : g * m ∣ x := hcop_gm.mul_dvd_of_dvd_of_dvd hgx hmx
        have hle := Nat.le_of_dvd hpos hgm_x
        nlinarith only [hle, hm3]
      have hsum_3g := multiset_sum_ge_mul_card h3g
      rw [Multiset.card_add, Multiset.sum_add] at hsum_3g
      have hv_ge_g : g ≤ v := Nat.le_of_dvd (by clear * - hv3; omega) hgv
      have hmin : 2 * min w2 v2 ≤ w2 + v2 := by clear * -; omega
      have htot_sum : (b0 ::ₘ B2_rem).sum + (v ::ₘ C2_rem).sum = (b0 ::ₘ B2_rem).sum + C2_rem.sum + v := by
        simp only [Multiset.sum_cons]; clear * -; omega
      have hcard_1 : (b0 ::ₘ B2_rem).card + C2_rem.card = f2 - 2 := by
        simp only [Multiset.card_cons] at hf2_c ⊢; clear * - hf2_c hf2; omega
      rw [hcard_1] at hsum_3g
      rw [hf2_c]
      have hsub_f2 : f2 - 2 + 1 = f2 - 1 := by clear * - hf2; omega
      have hd_ge_d1 : d1 ≤ d := by clear * - hd1_R hR3 hf2; omega
      have hsub_min : min w2 v2 ≤ d - d1 := by clear * - hmin hw2_sum hv2_sum; omega
      have hf2_2 : 1 ≤ f2 - 2 := by clear * - hf2; omega
      have h3g_ineq : 2 * (g * (f2 - 1) + min w2 v2) ≤ 2 * (d - d1) := by
        nlinarith only [hsum_3g, hv_ge_g, hmin, htot_sum, hw2_sum, hv2_sum, hsub_f2, hf2_2]
      clear * - h3g_ineq hsub_min; omega
  have hT2 : HasMultiTreeEdgeAt (d - d1) (w2 ::ₘ ({b0} + B2_rem)) (v2 ::ₘ ({v} + C2_rem)) w2 v2 := by
    simp only [Multiset.singleton_add]
    apply hasMultiTreeEdgeAt_of_ne hw2_ge hv2_ge hne_wv2 Multiset.cons_ne_zero Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hb'
      · exact hb0_pos
      · have := (hBp1_bd x (hBp_sp ▸ Multiset.mem_add.mpr (Or.inr hb'))).1; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hc'
      · clear * - hv3; omega
      · have := (hCp1_bd y (hCp_sp ▸ Multiset.mem_add.mpr (Or.inr hc'))).1; omega
    · exact hw2_sum
    · exact hv2_sum
    · exact hgcd_T2
  rcases glue_2edge_gen_finish (B_res := {b0}) (C_res := {v}) (w := w) (v := c0)
      (w1 := w1) (v1 := v1) (w2 := w2) (v2 := v2) hf1 hf2 hd
      (fun x hx => ⟨(hBp1_bd x hx).1, (hBp1_bd x hx).2.1⟩)
      (fun y hy => ⟨(hCp1_bd y hy).1, (hCp1_bd y hy).2.1⟩)
      (by simp only [Multiset.card_singleton]; exact hBC)
      hBp_sp hCp_sp hB1c hC1c hk_f1
      hw1_ge hv1_ge hwv1
      (by clear * - hw1_eq hw2_eq hd1_B_hi hw3; omega)
      (by clear * - hv1_eq hv2_eq hSC_lo hc0_3; omega)
      (by clear * - hw1_eq hd1_B_lo; omega)
      (by clear * - hv1_eq hSC_hi; omega)
      (by clear * - hd1_L hL3; omega)
      (by clear * - hd1_R hR3 hd; omega) hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, Multiset.singleton_add]
  · rw [hfz, Multiset.singleton_add, Multiset.cons_swap]

/-- Branch 1 of `h3_case2_const_t1t2` (`t1 < c_val`): direct `m_inflate_digon_glue`. -/
private lemma h3_case2_const_t1t2_gt {d p q s m t1 t2 a b v k1 : ℕ}
    (hd : p + q + s = d)
    (hm3 : 3 ≤ m) (ht1 : 2 ≤ t1) (ht2 : 2 ≤ t2) (hcop_t : Nat.Coprime t1 t2)
    (hBC : (a + 2) + (b + 1) = p + q)
    (hBd : 1 + (t1 * m + 0) + a * (t1 * m) = d) (hCd : v + b * (t2 * m) = d)
    (hk1_a : k1 < a - 1) (hkc1_1 : 1 ≤ p - 2 - k1) (hkc1_b : p - 2 - k1 ≤ b - 1)
    (hmul_eq : (k1 + 1) * t1 = (p - 2 - k1) * t2)
    (hbt_le : b * t2 + t2 ≤ (a + 1) * t1)
    (hc_gt : t1 < (a + 1) * t1 - b * t2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (t1 * m + 0) ::ₘ Multiset.replicate a (t1 * m) ∧
      fullCycleType z = v ::ₘ Multiset.replicate b (t2 * m) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b0 := t1 * m with hb0_def
  set c0 := t2 * m with hc0_def
  set kc1 := p - 2 - k1
  set c_val := (a + 1) * t1 - b * t2
  set kA := k1 + 2
  set cA := kc1
  have hp_eq : kA + cA = p := by clear * - hk1_a hkc1_1; omega
  have hv0_eq : kA * t1 = t1 + cA * t2 := by
    have : kA * t1 = (k1 + 1) * t1 + t1 := by ring
    rw [this, hmul_eq]; ring
  have hr1_p : p ≤ kA * t1 := by
    have ht2_dvd : t2 ∣ (k1 + 1) :=
      hcop_t.symm.dvd_of_dvd_mul_right ⟨kc1, by rw [hmul_eq, mul_comm]⟩
    rcases ht2_dvd with ⟨r1, hr1⟩
    have hr1_1 : 1 ≤ r1 := by
      by_contra h0
      have hr1_0 : r1 = 0 := by omega
      rw [hr1_0, mul_zero] at hr1; omega
    have hkc1_r1 : kc1 = r1 * t1 :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < t2) (by rw [← hmul_eq, hr1]; ring)
    dsimp only [kA, cA] at hp_eq ⊢
    nlinarith only [hp_eq, hr1, hkc1_r1, hr1_1, ht1, ht2]
  have hT_A : HasMultiTree (kA * t1) (Multiset.replicate kA t1) (t1 ::ₘ Multiset.replicate cA t2) := by
    apply universal_multiTree (p + 1)
    · simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hp_eq; omega
    · exact Multiset.card_pos.mp (by simp [kA])
    · exact Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_replicate.mp hx with ⟨_, rfl⟩; clear * - ht1; omega
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
      · clear * - ht1; omega
      · rcases Multiset.mem_replicate.mp h with ⟨_, rfl⟩; clear * - ht2; omega
    · simp only [Multiset.sum_replicate, smul_eq_mul]
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; exact hv0_eq.symm
    · have hg1 : (Multiset.replicate kA t1 + (t1 ::ₘ Multiset.replicate cA t2)).gcd = 1 := by
        have hd1 : (Multiset.replicate kA t1 + (t1 ::ₘ Multiset.replicate cA t2)).gcd ∣ t1 :=
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
        have hd2 : (Multiset.replicate kA t1 + (t1 ::ₘ Multiset.replicate cA t2)).gcd ∣ t2 :=
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem
            (Multiset.mem_replicate.mpr ⟨by clear * - hkc1_1; omega, rfl⟩))))
        have hd := Nat.dvd_gcd hd1 hd2
        rw [hcop_t.gcd_eq_one] at hd; exact Nat.eq_one_of_dvd_one hd
      rw [hg1, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hr1_p hp_eq; omega
  set aB := a - kA
  set bB := b - cA
  set vB := v - b0
  have hvB_pos : 1 ≤ vB := by
    have h1 : (b0 + 0) + a * b0 = (a + 1) * t1 * m := by rw [hb0_def]; ring
    have h2 : b * c0 = b * t2 * m := by rw [hc0_def]; ring
    have h3 : c_val * m + b * t2 * m = (a + 1) * t1 * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by clear * - hbt_le; omega : b * t2 ≤ (a + 1) * t1)]
    have hv_eq : v = 1 + c_val * m := by clear * - hBd hCd h1 h2 h3; omega
    have hle : b0 ≤ c_val * m := by
      rw [hb0_def]; exact Nat.mul_le_mul_right m (by clear * - hc_gt; omega)
    clear * - hv_eq hle; omega
  have hBd' : 1 + (b0 + 0) + a * b0 = d := by rw [hb0_def]; exact hBd
  have hCd' : v + b * c0 = d := by rw [hc0_def]; exact hCd
  have hT_B : HasMultiTree (1 + (aB + 1) * b0) (1 ::ₘ b0 ::ₘ Multiset.replicate aB b0)
      (vB ::ₘ Multiset.replicate bB c0) := by
    apply universal_multiTree q
    · simp only [Multiset.card_cons, Multiset.card_replicate]
      clear * - hBC hk1_a hkc1_b hp_eq; omega
    · exact Multiset.cons_ne_zero
    · exact Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h1
      · omega
      · rcases Multiset.mem_cons.mp h1 with rfl | h2
        · rw [hb0_def]; nlinarith only [ht1, hm3]
        · rcases Multiset.mem_replicate.mp h2 with ⟨_, rfl⟩; rw [hb0_def]; nlinarith only [ht1, hm3]
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h1
      · exact hvB_pos
      · rcases Multiset.mem_replicate.mp h1 with ⟨_, rfl⟩; rw [hc0_def]; nlinarith only [ht2, hm3]
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; ring
    · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
      have h1 : (aB + 1) * b0 + kA * b0 = (a + 1) * b0 := by
        rw [← Nat.add_mul]; congr 1; clear * - hk1_a; omega
      have h2 : cA * c0 + bB * c0 = b * c0 := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hkc1_b; omega)]
      have h3 : b0 + cA * c0 = kA * b0 := by
        calc b0 + cA * c0 = (t1 + cA * t2) * m := by rw [hb0_def, hc0_def]; ring
          _ = kA * t1 * m := by rw [← hv0_eq]
          _ = kA * b0 := by rw [hb0_def]; ring
      have h4 : (b0 + 0) + a * b0 = (a + 1) * b0 := by ring
      clear * - hBd' hCd' h1 h2 h3 h4 hvB_pos; omega
    · have hg1 : ((1 ::ₘ b0 ::ₘ Multiset.replicate aB b0) + (vB ::ₘ Multiset.replicate bB c0)).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_one (by simp)
      rw [hg1, one_mul]; simp only [Multiset.card_cons, Multiset.card_replicate]
      have hd_eq_C : 1 + (aB + 1) * b0 = vB + bB * c0 := by
        have h1 : (aB + 1) * b0 + kA * b0 = (a + 1) * b0 := by
          rw [← Nat.add_mul]; congr 1; clear * - hk1_a; omega
        have h2 : cA * c0 + bB * c0 = b * c0 := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hkc1_b; omega)]
        have h3 : b0 + cA * c0 = kA * b0 := by
          calc b0 + cA * c0 = (t1 + cA * t2) * m := by rw [hb0_def, hc0_def]; ring
            _ = kA * t1 * m := by rw [← hv0_eq]
            _ = kA * b0 := by rw [hb0_def]; ring
        have h4 : (b0 + 0) + a * b0 = (a + 1) * b0 := by ring
        clear * - hBd' hCd' h1 h2 h3 h4 hvB_pos; omega
      have hb0_6 : 6 ≤ b0 := by rw [hb0_def]; nlinarith only [ht1, hm3]
      have hc0_6 : 6 ≤ c0 := by rw [hc0_def]; nlinarith only [ht2, hm3]
      have hcard : aB + 1 + 1 + (bB + 1) - 1 = aB + bB + 2 := by clear * -; omega
      rw [hcard]
      nlinarith only [hd_eq_C, hb0_6, hc0_6, hvB_pos]
  rcases m_inflate_digon_glue (by dsimp only [kA]; nlinarith only [ht1] : 1 ≤ kA * t1)
      (by clear * - hm3; omega : 2 ≤ m) hT_A hT_B with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : kA * t1 * m + (1 + (aB + 1) * b0) = d := by
    have h1 : kA * t1 * m = kA * b0 := by rw [hb0_def]; ring
    have h2 : kA * b0 + (aB + 1) * b0 = (a + 1) * b0 := by
      rw [← Nat.add_mul]; congr 1; clear * - hk1_a; omega
    have h3 : (b0 + 0) + a * b0 = (a + 1) * b0 := by ring
    clear * - hBd' h1 h2 h3; omega
  apply realizable_cast hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hf1 : (Multiset.replicate kA t1).card + (Multiset.replicate cA t2).card = p := by
      simp only [Multiset.card_replicate]; exact hp_eq
    have hf2 : 1 + ((1 ::ₘ b0 ::ₘ Multiset.replicate aB b0).card + (Multiset.replicate bB c0).card) = q := by
      simp only [Multiset.card_cons, Multiset.card_replicate]; clear * - hBC hk1_a hkc1_b hp_eq; omega
    rw [hf1, hf2]; congr 2; congr 1
    have hsumx : (fullCycleType x).sum = d := by rw [fullCycleType_sum x, hdim]
    rw [hfx, hf1, hf2, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_replicate,
      smul_eq_mul, mul_one] at hsumx
    clear * - hsumx hd; omega
  · rw [hfy, Multiset.map_replicate, show m * t1 = b0 by rw [hb0_def]; ring]
    have hrep : Multiset.replicate kA b0 + Multiset.replicate aB b0 = Multiset.replicate a b0 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hk1_a; omega
    rw [← hrep]; simp only [← Multiset.singleton_add, add_zero]; abel
  · rw [hfz, Multiset.map_replicate, show m * t1 = b0 by rw [hb0_def]; ring,
      show m * t2 = c0 by rw [hc0_def]; ring]
    have hv_eq' : b0 + vB = v := by clear * - hvB_pos; omega
    have hrep : Multiset.replicate cA c0 + Multiset.replicate bB c0 = Multiset.replicate b c0 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hkc1_b; omega
    rw [hv_eq', hrep]

/-- Branch 2 of `h3_case2_const_t1t2` (`c_val ≤ t1`): `helly_2edge_gen` at `(q, p)` must overlap
    because double `J(1, 1)` forces `t1 + t2 ≤ c_val`. -/
private lemma h3_case2_const_t1t2_le {d p q s m t1 t2 a b v k1 : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hm3 : 3 ≤ m) (ht1 : 2 ≤ t1) (ht2 : 2 ≤ t2) (hcop_t : Nat.Coprime t1 t2)
    (ha2 : 2 ≤ a) (hb3 : 3 ≤ b)
    (hBC : (a + 2) + (b + 1) = p + q)
    (hBd : 1 + (t1 * m + 0) + a * (t1 * m) = d) (hCd : v + b * (t2 * m) = d)
    (hv_ge : t2 * m ≤ v) (hv_cop : Nat.Coprime v m)
    (hkc1_1 : 1 ≤ p - 2 - k1)
    (hmul_eq : (k1 + 1) * t1 = (p - 2 - k1) * t2)
    (hbt_le : b * t2 + t2 ≤ (a + 1) * t1)
    (hc_le : (a + 1) * t1 - b * t2 ≤ t1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (t1 * m + 0) ::ₘ Multiset.replicate a (t1 * m) ∧
      fullCycleType z = v ::ₘ Multiset.replicate b (t2 * m) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b0 := t1 * m with hb0_def
  set c0 := t2 * m with hc0_def
  set kc1 := p - 2 - k1
  set c_val := (a + 1) * t1 - b * t2
  have hBd' : 1 + (b0 + 0) + a * b0 = d := by rw [hb0_def]; exact hBd
  have hCd' : v + b * c0 = d := by rw [hc0_def]; exact hCd
  have hv_ge' : c0 ≤ v := by rw [hc0_def]; exact hv_ge
  have hat1_le : a * t1 ≤ b * t2 := by
    have hmul : (a + 1) * t1 = a * t1 + t1 := by ring
    clear * - hc_le hbt_le hmul; omega
  have hp5 : 5 ≤ p := by
    have ht2_dvd : t2 ∣ (k1 + 1) :=
      hcop_t.symm.dvd_of_dvd_mul_right ⟨kc1, by rw [hmul_eq, mul_comm]⟩
    rcases ht2_dvd with ⟨r1, hr1⟩
    have hr1_1 : 1 ≤ r1 := by
      by_contra h0
      have hr1_0 : r1 = 0 := by clear * - h0; omega
      rw [hr1_0, mul_zero] at hr1; clear * - hr1; omega
    have hkc1_r1 : kc1 = r1 * t1 :=
      Nat.eq_of_mul_eq_mul_right (by clear * - ht2; omega : 0 < t2) (by rw [← hmul_eq, hr1]; ring)
    have hp_kc : k1 + kc1 + 2 = p := by clear * - hkc1_1; omega
    nlinarith only [hp_kc, hr1, hkc1_r1, hr1_1, ht1, ht2]
  have hb0_6 : 6 ≤ b0 := by rw [hb0_def]; nlinarith only [ht1, hm3]
  have hc0_6 : 6 ≤ c0 := by rw [hc0_def]; nlinarith only [ht2, hm3]
  set Bp1 := Multiset.replicate (a - 1) b0
  set Cp1 := Multiset.replicate (b - 1) c0
  set Lb := Bp1.sort (· ≤ ·)
  set Lc := Cp1.sort (· ≤ ·)
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp1 (· ≤ ·)
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp1 (· ≤ ·)
  have hLb_len : Lb.length = a - 1 := by simp [Lb, Bp1]
  have hLc_len : Lc.length = b - 1 := by simp [Lc, Cp1]
  have hLb_rep : Lb = List.replicate (a - 1) b0 := by
    apply List.eq_replicate_iff.mpr ⟨hLb_len, fun x hx => by
      have := (Multiset.mem_sort (· ≤ ·)).mp hx; rw [Multiset.mem_replicate] at this; exact this.2⟩
  have hLc_rep : Lc = List.replicate (b - 1) c0 := by
    apply List.eq_replicate_iff.mpr ⟨hLc_len, fun y hy => by
      have := (Multiset.mem_sort (· ≤ ·)).mp hy; rw [Multiset.mem_replicate] at this; exact this.2⟩
  have hLb_min : ∀ j ≤ a - 1, minSum Lb j = j * b0 := fun j hj => by
    rw [minSum, hLb_rep, List.take_replicate, Nat.min_eq_left hj, List.sum_replicate, smul_eq_mul]
  have hLb_max : ∀ j ≤ a - 1, maxSum Lb j = j * b0 := fun j hj => by
    rw [maxSum, hLb_rep, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
    congr 1; clear * - hj; omega
  have hLc_min : ∀ j ≤ b - 1, minSum Lc j = j * c0 := fun j hj => by
    rw [minSum, hLc_rep, List.take_replicate, Nat.min_eq_left hj, List.sum_replicate, smul_eq_mul]
  have hLc_max : ∀ j ≤ b - 1, maxSum Lc j = j * c0 := fun j hj => by
    rw [maxSum, hLc_rep, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
    congr 1; clear * - hj; omega
  have hB_s : 1 + b0 + b0 + Bp1.sum = d := by
    simp only [Bp1, Multiset.sum_replicate, smul_eq_mul]
    have : b0 + b0 + (a - 1) * b0 = (b0 + 0) + a * b0 := by
      have h1 : 1 + (a - 1) = a := by clear * - ha2; omega
      calc b0 + b0 + (a - 1) * b0 = b0 + (1 + (a - 1)) * b0 := by ring
        _ = (b0 + 0) + a * b0 := by rw [h1]; ring
    clear * - hBd' this; omega
  have hC_s : c0 + v + Cp1.sum = d := by
    simp only [Cp1, Multiset.sum_replicate, smul_eq_mul]
    have : c0 + (b - 1) * c0 = b * c0 := by
      calc c0 + (b - 1) * c0 = (1 + (b - 1)) * c0 := by ring
        _ = b * c0 := by rw [Nat.add_sub_cancel' (by clear * - hb3; omega : 1 ≤ b)]
    clear * - hCd' this; omega
  have hLb_sum : 1 + b0 + b0 + Lb.sum = d := by
    rw [← Multiset.sum_coe, Multiset.sort_eq]; exact hB_s
  have hLc_sum : c0 + v + Lc.sum = d := by
    rw [← Multiset.sum_coe, Multiset.sort_eq]; exact hC_s
  have hhelly := helly_2edge_gen (d := d) (f1 := q) (f2 := p) (s := s) (w := b0) (v := c0)
    (B_res := {b0}) (C_res := {v}) hsort_b hsort_c (by clear * - hp3 hpq; omega) hp3 hs2
    (by clear * - hd; omega) (by clear * - hb0_6; omega) (by clear * - hc0_6; omega)
    (by clear * - hb0_6 hc0_6; omega) (by simp; clear * - hb0_6 hc0_6 hv_ge'; omega)
    (fun x hx => by rw [hLb_rep, List.mem_replicate] at hx; rw [hx.2]; clear * - hb0_6; omega)
    (fun y hy => by rw [hLc_rep, List.mem_replicate] at hy; rw [hy.2]; clear * - hc0_6; omega)
    (by simpa using hLb_sum) (by simpa using hLc_sum)
    (by simp only [hLb_len, hLc_len, Multiset.card_singleton]; clear * - hBC ha2 hb3 hp3 hpq; omega)
    (by simp only [Multiset.card_singleton]; clear * - hp5; omega)
    (by
      by_cases hhi : q - 2 ≤ a - 1
      · rw [hLb_len, Nat.min_eq_right hhi, Nat.sub_self, hLb_max (q - 2) hhi, hLc_min 0 (Nat.zero_le _)]
        have hq_sub : q - 2 + 2 = q := by clear * - hp3 hpq; omega
        refine ⟨by clear * - hb0_6; omega, by nlinarith only [hb0_6, hq_sub, hp3, hpq],
          by clear * - hd hp3 hpq hs2; omega⟩
      · rw [hLb_len, Nat.min_eq_left (by clear * - hhi; omega), hLb_max (a - 1) le_rfl,
          hLc_min (q - 2 - (a - 1)) (by clear * - hBC ha2 hb3 hhi hp3 hpq; omega)]
        have hkc_eq : q - 2 - (a - 1) = b + 2 - p := by clear * - hBC ha2 hb3 hhi hp3 hpq; omega
        rw [hkc_eq]
        have h1 : (b + 2 - p) * t2 * m < a * t1 * m := by
          have hlt : (b + 2 - p) * t2 < a * t1 := by
            have hkc1_le : kc1 ≤ p - 2 := by clear * - hkc1_1; omega
            have hp1 : p - 1 = (p - 2) + 1 := by clear * - hp5; omega
            have ht_gt : t1 < (p - 1) * t2 := by rw [hp1]; nlinarith only [hmul_eq, hkc1_le, hkc1_1, ht2]
            have hsub_b : (b + 2 - p) * t2 + (p - 2) * t2 = b * t2 := by
              rw [← Nat.add_mul]; congr 1; clear * - hBC ha2 hb3 hhi hp5; omega
            have hmul_a : (a + 1) * t1 = a * t1 + t1 := by ring
            have hmul_p : (p - 1) * t2 = (p - 2) * t2 + t2 := by
              calc (p - 1) * t2 = ((p - 2) + 1) * t2 := by rw [hp1]
                _ = (p - 2) * t2 + t2 := by ring
            nlinarith only [hbt_le, ht_gt, hsub_b, hmul_a, hmul_p]
          exact Nat.mul_lt_mul_of_pos_right hlt (by clear * - hm3; omega)
        have h2 : (b + 2 - p) * c0 = (b + 2 - p) * t2 * m := by rw [hc0_def]; ring
        have h3 : b0 + (a - 1) * b0 = a * t1 * m := by
          calc b0 + (a - 1) * b0 = (1 + (a - 1)) * (t1 * m) := by rw [hb0_def]; ring
            _ = a * t1 * m := by rw [Nat.add_sub_cancel' (by clear * - ha2; omega : 1 ≤ a)]; ring
        have h4 : q ≤ a * t1 * m := by
          have hqb : q + 2 ≤ a + b := by clear * - hBC hp5; omega
          have hbt2 : 2 * b + 2 ≤ (a + 1) * t1 := by nlinarith only [hbt_le, ht2]
          have h3at : 3 * (a * t1) ≤ a * t1 * m := by
            rw [mul_comm (a * t1) m]; exact Nat.mul_le_mul_right (a * t1) hm3
          nlinarith only [hqb, hbt2, h3at, ha2, ht1]
        have h5 : 1 + (b + 2 - p) * c0 ≤ d - p := by
          have hsub : (b + 2 - p) * c0 + (p - 2) * c0 = b * c0 := by
            rw [← Nat.add_mul]; congr 1; clear * - hBC ha2 hb3 hhi hp5; omega
          have hp2 : p - 2 + 2 = p := by clear * - hp5; omega
          have hlt5 : 1 + (b + 2 - p) * c0 + p ≤ d := by nlinarith only [hCd', hsub, hc0_6, hv_ge', hp5, hp2]
          clear * - hlt5; omega
        exact ⟨by clear * - h1 h2 h3; omega, by clear * - h3 h4; omega, h5⟩)
    (by
      by_cases hlo : q - 2 ≤ b - 1
      · rw [hLc_len, show max 0 (q - 2 - (b - 1)) = 0 by clear * - hlo; omega, Nat.sub_zero,
          hLb_min 0 (Nat.zero_le _), hLc_max (q - 2) hlo]
        have hc1 : c0 - 1 + 1 = c0 := by clear * - hc0_6; omega
        have hq2 : q - 2 + 2 = q := by clear * - hp3 hpq; omega
        refine ⟨by clear * - hc0_6; omega, by clear * - hd hp3 hpq hs2; omega,
          by nlinarith only [hc0_6, hc1, hq2, hp3, hpq]⟩
      · rw [hLc_len, show max 0 (q - 2 - (b - 1)) = q - 2 - (b - 1) by clear * - hlo; omega,
          show q - 2 - (q - 2 - (b - 1)) = b - 1 by clear * - hlo; omega,
          hLb_min (q - 2 - (b - 1)) (by clear * - hBC ha2 hb3 hlo hp3 hpq; omega),
          hLc_max (b - 1) le_rfl]
        have hlo_eq : q - 2 - (b - 1) = a + 2 - p := by clear * - hBC ha2 hb3 hlo hp3 hpq; omega
        rw [hlo_eq]
        have h1 : (a + 2 - p) * b0 + 3 ≤ b * c0 := by
          have hlt : (a + 2 - p) * t1 + 1 ≤ b * t2 := by
            have hsub_a : (a + 2 - p) * t1 + (p - 2) * t1 = a * t1 := by
              rw [← Nat.add_mul]; congr 1; clear * - hBC ha2 hb3 hlo hp5; omega
            have hp2 : p - 2 + 2 = p := by clear * - hp5; omega
            nlinarith only [hat1_le, hsub_a, hp2, hp5, ht1]
          have hmul := Nat.mul_le_mul_right m hlt
          have ha' : (a + 2 - p) * b0 = (a + 2 - p) * t1 * m := by rw [hb0_def]; ring
          have hb' : b * c0 = b * t2 * m := by rw [hc0_def]; ring
          nlinarith only [hmul, ha', hb', hm3]
        have h2 : (c0 - 1) + (b - 1) * c0 = b * c0 - 1 := by
          have hcb : c0 + (b - 1) * c0 = b * c0 := by
            calc c0 + (b - 1) * c0 = (1 + (b - 1)) * c0 := by ring
              _ = b * c0 := by rw [Nat.add_sub_cancel' (by clear * - hb3; omega : 1 ≤ b)]
          clear * - hcb hc0_6; omega
        have h3 : 2 + (a + 2 - p) * b0 ≤ d - p := by
          have hsum_a : (a + 2 - p) * b0 + (p - 1) * b0 = (a + 1) * b0 := by
            rw [← Nat.add_mul]; congr 1; clear * - hBC ha2 hb3 hlo hp5; omega
          have h4 : (b0 + 0) + a * b0 = (a + 1) * b0 := by ring
          have hp1 : p - 1 + 1 = p := by clear * - hp5; omega
          have hlt3 : 2 + (a + 2 - p) * b0 + p ≤ d := by nlinarith only [hBd', hsum_a, h4, hb0_6, hp5, hp1]
          clear * - hlt3; omega
        have h4 : q + 1 ≤ b * c0 := by
          have hq_eq : q = (a + 2 - p) + (b + 1) := by clear * - hBC ha2 hb3 hlo hp5; omega
          nlinarith only [h1, hq_eq, hb0_6, hc0_6]
        exact ⟨by clear * - h1 h2; omega, h3, by clear * - h2 h4; omega⟩)
  rcases hhelly with ⟨k2, hk2_B, hk2_f, hkc2_C, hov2⟩ | ⟨k2, hk2_lt, hkc2_1, hkc2_C, hj2_p, hj2_q⟩
  · rcases h3_case2_swapv_of_overlap (f1 := q) (f2 := p) (s := s) (w := b0) (v := v) (b0 := b0) (c0 := c0)
      (m := m) (Bp1 := Bp1) (Cp1 := Cp1) (by clear * - hp3 hpq; omega) hp3 (by clear * - hd; omega)
      (by clear * - hb0_6; omega) (by clear * - hv_ge' hc0_6; omega) hm3
      ⟨t1, by rw [hb0_def]; ring⟩ ⟨t2, by rw [hc0_def]; ring⟩
      (by clear * - hb0_6; omega) (by clear * - hc0_6; omega) hv_cop
      (fun x hx => by rcases Multiset.mem_replicate.mp hx with ⟨_, rfl⟩; exact ⟨by clear * - hb0_6; omega, le_rfl, ⟨t1, by rw [hb0_def]; ring⟩⟩)
      (fun y hy => by rcases Multiset.mem_replicate.mp hy with ⟨_, rfl⟩; exact ⟨by clear * - hc0_6; omega, le_rfl, ⟨t2, by rw [hc0_def]; ring⟩⟩)
      hB_s hC_s
      (by simp only [Bp1, Cp1, Multiset.card_replicate]; clear * - hBC ha2 hb3 hp3 hpq; omega)
      (by simp only [Bp1, Multiset.card_replicate]; clear * - hk2_B hLb_len; omega)
      hk2_f
      (by simp only [Cp1, Multiset.card_replicate]; clear * - hkc2_C hLc_len; omega)
      hov2 with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx, Multiset.cons_swap], ?_, ?_, hxyz, htr⟩
    · rw [hfy, add_zero]
      have hrep : b0 ::ₘ Bp1 = Multiset.replicate a b0 := by
        dsimp [Bp1]; rw [← Multiset.replicate_succ]; congr 1; clear * - ha2; omega
      rw [hrep]
    · rw [hfz]
      have hrep : c0 ::ₘ Cp1 = Multiset.replicate b c0 := by
        dsimp [Cp1]; rw [← Multiset.replicate_succ]; congr 1; clear * - hb3; omega
      rw [hrep]
  · -- Double J(1, 1) -> c_val + b*(t1 + t2) = (kc1 + kc2)*(t1 + t2) -> t1 + t2 ≤ c_val, contradiction!
    exfalso
    set kc2 := q - 2 - k2
    rw [hLb_max k2 (by clear * - hk2_lt hLb_len; omega), hLc_min kc2 (by clear * - hkc2_C hLc_len; omega)] at hj2_p
    rw [hLc_max (kc2 - 1) (by clear * - hkc2_C hLc_len; omega), hLb_min (k2 + 1) (by clear * - hk2_lt hLb_len; omega)] at hj2_q
    have hmul_eq2 : (k2 + 1) * t1 = kc2 * t2 := by
      have h1 : (k2 + 1) * t1 * m < 1 + kc2 * t2 * m := by
        have ha : b0 + k2 * b0 = (k2 + 1) * t1 * m := by rw [hb0_def]; ring
        have hb : kc2 * c0 = kc2 * t2 * m := by rw [hc0_def]; ring
        clear * - hj2_p ha hb; omega
      have h2 : kc2 * t2 * m < 3 + (k2 + 1) * t1 * m := by
        have ha : (c0 - 1) + (kc2 - 1) * c0 + 1 = kc2 * t2 * m := by
          have hpos : 1 ≤ c0 := by clear * - hc0_6; omega
          calc (c0 - 1) + (kc2 - 1) * c0 + 1
              = (c0 - 1 + 1) + (kc2 - 1) * c0 := by clear * -; omega
            _ = c0 + (kc2 - 1) * c0 := by rw [Nat.sub_add_cancel hpos]
            _ = (1 + (kc2 - 1)) * c0 := by ring
            _ = kc2 * c0 := by rw [Nat.add_sub_cancel' hkc2_1]
            _ = kc2 * t2 * m := by rw [hc0_def]; ring
        have hb : (k2 + 1) * b0 = (k2 + 1) * t1 * m := by rw [hb0_def]; ring
        clear * - hj2_q ha hb; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k2 + 1) * t1 + 1) * m ≤ kc2 * t2 * m := Nat.mul_le_mul_right m hlt
        nlinarith only [this, h2, hm3]
      · have : (kc2 * t2 + 1) * m ≤ (k2 + 1) * t1 * m := Nat.mul_le_mul_right m hgt
        nlinarith only [this, h1, hm3]
    have hsum_xy : ((k1 + 1) + (k2 + 1)) + (kc1 + kc2) = (a + 1) + b := by
      clear * - hBC hkc1_1 hkc2_1 hp3 hpq; omega
    have hmul_xy : ((k1 + 1) + (k2 + 1)) * t1 = (kc1 + kc2) * t2 := by
      calc ((k1 + 1) + (k2 + 1)) * t1 = (k1 + 1) * t1 + (k2 + 1) * t1 := by ring
        _ = kc1 * t2 + kc2 * t2 := by rw [hmul_eq, hmul_eq2]
        _ = (kc1 + kc2) * t2 := by ring
    have hc_id : c_val + b * (t1 + t2) = (kc1 + kc2) * (t1 + t2) := by
      have h1 : c_val + b * t2 = (a + 1) * t1 := by clear * - hbt_le; omega
      calc c_val + b * (t1 + t2) = (c_val + b * t2) + b * t1 := by ring
        _ = ((a + 1) + b) * t1 := by rw [h1]; ring
        _ = (((k1 + 1) + (k2 + 1)) + (kc1 + kc2)) * t1 := by rw [← hsum_xy]
        _ = ((k1 + 1) + (k2 + 1)) * t1 + (kc1 + kc2) * t1 := by ring
        _ = (kc1 + kc2) * t2 + (kc1 + kc2) * t1 := by rw [hmul_xy]
        _ = (kc1 + kc2) * (t1 + t2) := by ring
    have hc_pos : 1 ≤ c_val := by clear * - hbt_le ht2; omega
    have hb_lt : b + 1 ≤ kc1 + kc2 := by nlinarith only [hc_id, hc_pos, ht1, ht2]
    nlinarith only [hc_id, hb_lt, hc_le, ht1, ht2]

/-- Helper: Case 2 `(t1 ≥ 2, t2 ≥ 2, Coprime t1 t2)` constant double-`J(1, 1)` / `swapv_opp` discharge!
    Closed 100% by: `swapv_opp(p, q)` OR `swapv_opp(q, p)` OR `m_inflate_digon_glue(kA = k1 + 2, cA = kc1, v0 = t1)`. -/
private lemma h3_case2_const_t1t2 {d p q s m t1 t2 a b dw v : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hm3 : 3 ≤ m) (ht1 : 2 ≤ t1) (ht2 : 2 ≤ t2) (hcop_t : Nat.Coprime t1 t2)
    (_hdw : dw ≤ 2) (ha2 : 2 ≤ a) (hb3 : 3 ≤ b)
    (hBC : (a + 2) + (b + 1) = p + q)
    (hBd : 1 + (t1 * m + dw) + a * (t1 * m) = d) (hCd : v + b * (t2 * m) = d)
    (hv_ge : t2 * m ≤ v) (hv_cop : Nat.Coprime v m)
    (hJ1_p : ∃ k1, k1 < a - 1 ∧ 1 ≤ p - 2 - k1 ∧ p - 2 - k1 ≤ b - 1 ∧
      (t1 * m + dw) + k1 * (t1 * m) < 1 + (p - 2 - k1) * (t2 * m) ∧
      (t2 * m - 1) + (p - 2 - k1 - 1) * (t2 * m) < 2 + (k1 + 1) * (t1 * m)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ (t1 * m + dw) ::ₘ Multiset.replicate a (t1 * m) ∧
      fullCycleType z = v ::ₘ Multiset.replicate b (t2 * m) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set b0 := t1 * m with hb0_def
  set c0 := t2 * m with hc0_def
  rcases hJ1_p with ⟨k1, hk1_a, hkc1_1, hkc1_b, hj1_p, hj1_q⟩
  set kc1 := p - 2 - k1
  have hdw0 : dw = 0 ∧ (k1 + 1) * t1 = kc1 * t2 := by
    have h1 : (k1 + 1) * t1 * m + dw < 1 + kc1 * t2 * m := by
      have ha : (b0 + dw) + k1 * b0 = (k1 + 1) * t1 * m + dw := by rw [hb0_def]; ring
      have hb : kc1 * c0 = kc1 * t2 * m := by rw [hc0_def]; ring
      omega
    have h2 : kc1 * t2 * m < 3 + (k1 + 1) * t1 * m := by
      have ha : (c0 - 1) + (kc1 - 1) * c0 + 1 = kc1 * t2 * m := by
        have hpos : 1 ≤ c0 := by rw [hc0_def]; nlinarith only [ht2, hm3]
        calc (c0 - 1) + (kc1 - 1) * c0 + 1
            = (c0 - 1 + 1) + (kc1 - 1) * c0 := by omega
          _ = c0 + (kc1 - 1) * c0 := by rw [Nat.sub_add_cancel hpos]
          _ = (1 + (kc1 - 1)) * c0 := by ring
          _ = kc1 * c0 := by rw [Nat.add_sub_cancel' hkc1_1]
          _ = kc1 * t2 * m := by rw [hc0_def]; ring
      have hb : (k1 + 1) * b0 = (k1 + 1) * t1 * m := by rw [hb0_def]; ring
      omega
    have heq_t : (k1 + 1) * t1 = kc1 * t2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k1 + 1) * t1 + 1) * m ≤ kc1 * t2 * m := Nat.mul_le_mul_right m hlt
        nlinarith only [this, h2, hm3]
      · have : (kc1 * t2 + 1) * m ≤ (k1 + 1) * t1 * m := Nat.mul_le_mul_right m hgt
        nlinarith only [this, h1, hm3]
    rw [heq_t] at h1; exact ⟨by omega, heq_t⟩
  rcases hdw0 with ⟨rfl, hmul_eq⟩
  have hbt_le : b * t2 + t2 ≤ (a + 1) * t1 := by
    have h1 : (b0 + 0) + a * b0 = (a + 1) * t1 * m := by rw [hb0_def]; ring
    have h2 : b * c0 = b * t2 * m := by rw [hc0_def]; ring
    have h3 : (b * t2 + t2) * m ≤ 1 + (a + 1) * t1 * m := by
      have : (b * t2 + t2) * m = b * t2 * m + c0 := by rw [hc0_def]; ring
      clear * - hBd hCd h1 h2 hv_ge this; omega
    by_contra hlt
    have h4 : ((a + 1) * t1 + 1) * m ≤ (b * t2 + t2) * m := Nat.mul_le_mul_right m (by omega)
    nlinarith only [h3, h4, hm3]
  by_cases hc_gt : t1 < (a + 1) * t1 - b * t2
  · exact h3_case2_const_t1t2_gt hd hm3 ht1 ht2 hcop_t hBC hBd hCd hk1_a hkc1_1 hkc1_b hmul_eq hbt_le hc_gt
  · exact h3_case2_const_t1t2_le hp3 hpq hs2 hd hm3 ht1 ht2 hcop_t ha2 hb3 hBC hBd hCd hv_ge hv_cop
      hkc1_1 hmul_eq hbt_le (by omega)

/-- Master Case 2 theorem for H3: whenever `m0 ≥ 3` divides every element of `Bp0 + Cp0`
    (`B = 1 ::ₘ w ::ₘ Bp0`, `C = v ::ₘ Cp0`, `w = max B`, `v = max C`, `C.gcd = 1`),
    the triple is realizable unconditionally for all `d ≥ 10`. -/
private lemma realizable_h3_case2 {d p q s w v m0 : ℕ} {Bp0 Cp0 : Multiset ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (_hwv7 : 7 ≤ w + v) (hm0_3 : 3 ≤ m0)
    (hBp0_card : 2 ≤ Bp0.card) (hCp0_card : 3 ≤ Cp0.card)
    (hBC : (Bp0.card + 2) + (Cp0.card + 1) = p + q)
    (hB_sum : 1 + w + Bp0.sum = d) (hC_sum : v + Cp0.sum = d)
    (hCgcd : (v ::ₘ Cp0).gcd = 1)
    (hBp0_bd : ∀ x ∈ Bp0, 2 ≤ x ∧ x ≤ w ∧ m0 ∣ x)
    (hCp0_bd : ∀ y ∈ Cp0, 2 ≤ y ∧ y ≤ v ∧ m0 ∣ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ w ::ₘ Bp0 ∧
      fullCycleType z = v ::ₘ Cp0 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set m := (Bp0 + Cp0).gcd
  have hm0_dvd_m : m0 ∣ m := (Multiset.dvd_gcd).mpr (fun x hx => by
    rcases Multiset.mem_add.mp hx with hb | hc
    · exact (hBp0_bd x hb).2.2
    · exact (hCp0_bd x hc).2.2)
  have hm_pos : 0 < m := multiset_gcd_pos (by
    intro h0; have := congrArg Multiset.card h0; simp only [Multiset.card_add, Multiset.card_zero] at this; omega)
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with hb | hc
      · have := (hBp0_bd x hb).1; omega
      · have := (hCp0_bd x hc).1; omega)
  have hm3 : 3 ≤ m := le_trans hm0_3 (Nat.le_of_dvd hm_pos hm0_dvd_m)
  have hm_B : ∀ x ∈ Bp0, m ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
  have hm_C : ∀ y ∈ Cp0, m ∣ y := fun y hy => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
  have hv_cop : Nat.Coprime v m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd v m ∣ (v ::ₘ Cp0).gcd := (Multiset.dvd_gcd).mpr (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · exact Nat.gcd_dvd_left y m
      · exact dvd_trans (Nat.gcd_dvd_right v m) (hm_C y hy'))
    rw [hCgcd] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
  have hv_ndvd : ¬ (m ∣ v) := fun h => by
    have h1 : m ∣ Nat.gcd v m := Nat.dvd_gcd h dvd_rfl
    rw [hv_cop.gcd_eq_one] at h1; exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
  -- Extract max b0 of Bp0 and max c0 of Cp0
  have hBp0_ne : Bp0 ≠ 0 := Multiset.card_pos.mp (by omega)
  have hCp0_ne : Cp0 ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_max_exists hBp0_ne with ⟨b0, hb0_mem, hb0_max⟩
  rcases multiset_max_exists hCp0_ne with ⟨c0, hc0_mem, hc0_max⟩
  have hb0_ge_m : m ≤ b0 := Nat.le_of_dvd (by have := (hBp0_bd b0 hb0_mem).1; omega) (hm_B b0 hb0_mem)
  have hc0_ge_m : m ≤ c0 := Nat.le_of_dvd (by have := (hCp0_bd c0 hc0_mem).1; omega) (hm_C c0 hc0_mem)
  have hb0_le_w : b0 ≤ w := (hBp0_bd b0 hb0_mem).2.1
  have hc0_le_v : c0 ≤ v := (hCp0_bd c0 hc0_mem).2.1
  -- Special boundary: w + c0 <= 6 -> w = 3, c0 = 3, m = 3, both Bp0 and Cp0 constant 3!
  by_cases hwc6 : w + c0 ≤ 6
  · have hw_eq3 : w = 3 := by omega
    have hc0_eq3 : c0 = 3 := by omega
    have hm_eq3 : m = 3 := by omega
    have hBp_rep : Bp0 = Multiset.replicate Bp0.card 3 := by
      ext x; by_cases hx : x = 3
      · subst hx; rw [Multiset.count_replicate_self]
        have hall : ∀ y ∈ Bp0, y = 3 := fun y hy => by
          have h1 := Nat.le_of_dvd (by have := (hBp0_bd y hy).1; omega) (hm_B y hy)
          have h2 := (hBp0_bd y hy).2.1; omega
        rw [Multiset.count_eq_card.mpr (fun y hy => (hall y hy).symm)]
      · rw [Multiset.count_replicate, if_neg (Ne.symm hx), Multiset.count_eq_zero]
        intro hmem; have h1 := Nat.le_of_dvd (by have := (hBp0_bd x hmem).1; omega) (hm_B x hmem)
        have h2 := (hBp0_bd x hmem).2.1; omega
    have hCp_rep : Cp0 = Multiset.replicate Cp0.card 3 := by
      ext y; by_cases hy : y = 3
      · subst hy; rw [Multiset.count_replicate_self]
        have hall : ∀ x ∈ Cp0, x = 3 := fun x hx => by
          have h1 := Nat.le_of_dvd (by have := (hCp0_bd x hx).1; omega) (hm_C x hx)
          have h2 := hc0_max x hx; omega
        rw [Multiset.count_eq_card.mpr (fun x hx => (hall x hx).symm)]
      · rw [Multiset.count_replicate, if_neg (Ne.symm hy), Multiset.count_eq_zero]
        intro hmem; have h1 := Nat.le_of_dvd (by have := (hCp0_bd y hmem).1; omega) (hm_C y hmem)
        have h2 := hc0_max y hmem; omega
    rw [hBp_rep, hw_eq3] at hB_sum ⊢; rw [hCp_rep] at hC_sum ⊢
    simp only [Multiset.sum_replicate, smul_eq_mul] at hB_sum hC_sum
    exact h3_case2_const_t1 (dw := 0) (m := 3) hp3 hpq hs2 hd le_rfl (by omega) hBp0_card hCp0_card
      hBC (by omega) hC_sum (by omega) (by rw [← hm_eq3]; exact hv_ndvd)
  -- Step 1: check star_peel_at_v!
  set Bno1 := w ::ₘ Bp0
  set LB_all := Bno1.sort (· ≤ ·)
  have hLB_len : LB_all.length = Bp0.card + 1 := by simp [LB_all, Bno1]
  have hLB_coe : (LB_all : Multiset ℕ) = Bno1 := Multiset.sort_eq Bno1 (· ≤ ·)
  by_cases hsp : p - 1 ≤ Bp0.card ∧ minSum LB_all (p - 1) + 2 ≤ v ∧ minSum LB_all (p - 1) + q + 1 ≤ d
  · rcases hsp with ⟨hp_le, hv_sp, hd_sp⟩
    set B_leaves : Multiset ℕ := (LB_all.take (p - 1) : Multiset ℕ)
    set B_rem : Multiset ℕ := (LB_all.drop (p - 1) : Multiset ℕ)
    have hsp_eq : B_leaves + B_rem = Bno1 := by
      dsimp only [B_leaves, B_rem]; rw [Multiset.coe_add, List.take_append_drop, hLB_coe]
    have hBl_card : B_leaves.card = p - 1 := by simp [B_leaves, hLB_len]; omega
    have hBr_card : B_rem.card = Bp0.card + 2 - p := by simp [B_rem, hLB_len]; omega
    have hBr_ne : B_rem ≠ 0 := Multiset.card_pos.mp (by omega)
    rcases Multiset.exists_mem_of_ne_zero hBr_ne with ⟨bx, hbx⟩
    have hbx3 : 3 ≤ bx := by
      have hmem : bx ∈ Bno1 := hsp_eq ▸ Multiset.mem_add.mpr (Or.inr hbx)
      rcases Multiset.mem_cons.mp hmem with rfl | h'
      · exact hw3
      · exact le_trans hm3 (Nat.le_of_dvd (by have := (hBp0_bd bx h').1; omega) (hm_B bx h'))
    have hBl_sum : B_leaves.sum = minSum LB_all (p - 1) := by simp [B_leaves, minSum]
    exact star_peel_at_v hp3 hpq hd hsp_eq hBl_card hBr_ne (by simp [Bno1]; omega)
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | h'; omega; exact (hBp0_bd x h').1)
      (fun y hy => (hCp0_bd y hy).1) (by simp [Bno1]; omega) hC_sum (by rw [hBl_sum]; exact hv_sp)
      (by rw [hBl_sum]; exact hd_sp) ⟨bx, hbx, Or.inl hbx3⟩
  -- Step 2: set up swapv_opp with (w, c0) glued and B_res = {b0}, C_res = {v}
  set Bp1 := Bp0.erase b0
  set Cp1 := Cp0.erase c0
  have hBp_ce : b0 ::ₘ Bp1 = Bp0 := Multiset.cons_erase hb0_mem
  have hCp_ce : c0 ::ₘ Cp1 = Cp0 := Multiset.cons_erase hc0_mem
  have hBp1_card : Bp1.card + 1 = Bp0.card := Multiset.card_erase_add_one hb0_mem
  have hCp1_card : Cp1.card + 1 = Cp0.card := Multiset.card_erase_add_one hc0_mem
  have hBp1_sum : b0 + Bp1.sum = Bp0.sum := by
    have := congrArg Multiset.sum hBp_ce; rwa [Multiset.sum_cons] at this
  have hCp1_sum : c0 + Cp1.sum = Cp0.sum := by
    have := congrArg Multiset.sum hCp_ce; rwa [Multiset.sum_cons] at this
  set Lb := Bp1.sort (· ≤ ·)
  set Lc := Cp1.sort (· ≤ ·)
  have hsort_b : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort Bp1 (· ≤ ·)
  have hsort_c : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort Cp1 (· ≤ ·)
  have hLb_len : Lb.length = Bp1.card := Multiset.length_sort (· ≤ ·)
  have hLc_len : Lc.length = Cp1.card := Multiset.length_sort (· ≤ ·)
  have hLb_sum : Lb.sum = Bp1.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
  have hLc_sum : Lc.sum = Cp1.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
  have hLb_bd : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ w := fun x hx => by
    have hm := (Multiset.mem_sort (· ≤ ·)).mp hx
    have h' := hBp0_bd x (Multiset.mem_of_mem_erase hm); exact ⟨h'.1, h'.2.1⟩
  have hLc_bd : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ c0 := fun y hy => by
    have hm := (Multiset.mem_sort (· ≤ ·)).mp hy
    exact ⟨(hCp0_bd y (Multiset.mem_of_mem_erase hm)).1, hc0_max y (Multiset.mem_of_mem_erase hm)⟩
  have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by
    have hm := Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hx)
    exact le_trans hm3 (Nat.le_of_dvd (by have := (hBp0_bd x hm).1; omega) (hm_B x hm))
  have hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by
    have hm := Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hy)
    exact le_trans hm3 (Nat.le_of_dvd (by have := (hCp0_bd y hm).1; omega) (hm_C y hm))
  -- Check Q1(lo) at f1 = p!
  by_cases hQ1_fail : Lc.length < p - 2 ∧ (c0 - 1) + Lc.sum < 2 + minSum Lb (p - 2 - Lc.length)
  · -- Q1(lo) failed AND ¬star_peel_at_v -> forces p = q, w = b0, Bp0 = [b0^a], Cp0.sum = lo * b0, v = 1 + (p-1)*b0!
    rcases hQ1_fail with ⟨hLc_lt, hQ1_lt⟩
    set lo := p - 2 - Lc.length
    have hlo1 : 1 ≤ lo := by omega
    have hlo_eq : lo + Cp0.card = p - 1 := by clear * - hLc_len hCp1_card hLc_lt; omega
    have hp_le_Bp : p - 1 ≤ Bp0.card := by clear * - hBC hpq hLc_len hCp1_card hLc_lt; omega
    -- Relate minSum LB_all (p - 1) to B_rem (the largest q - Cp0.card - 1 elements of Bno1)
    have hLB_sum : LB_all.sum = w + b0 + Lb.sum := by
      rw [← Multiset.sum_coe, hLB_coe]; simp only [Bno1, Multiset.sum_cons]; omega
    have hcompl_all := minSum_add_maxSum_compl LB_all (k := p - 1) (by omega)
    set B_rem_sum := maxSum LB_all (LB_all.length - (p - 1))
    have hrem_cnt : LB_all.length - (p - 1) = q - 1 - Cp0.card := by
      clear * - hLB_len hBC hp_le_Bp hp3 hpq hLc_len hCp1_card hLc_lt; omega
    have hBrem_lb : B_rem_sum ≤ Cp0.sum := by
      by_contra hgt
      have h1 : Cp0.sum + 1 ≤ B_rem_sum := by omega
      have hv_ok : minSum LB_all (p - 1) + 2 ≤ v := by clear * - hB_sum hC_sum hLB_sum hcompl_all h1 hBp1_sum hLb_sum; omega
      have hd_ok : minSum LB_all (p - 1) + q + 1 ≤ d := by
        have hCp_3 : Cp0.card * 3 ≤ Cp0.sum := multiset_sum_ge_mul_card (fun y hy =>
          le_trans hm3 (Nat.le_of_dvd (by have := (hCp0_bd y hy).1; omega) (hm_C y hy)))
        have hBr_3 : (LB_all.length - (p - 1)) * 3 ≤ B_rem_sum := by
          have hge3 : ∀ x ∈ LB_all, 3 ≤ x := fun x hx => by
            have hm := (Multiset.mem_sort (· ≤ ·)).mp hx
            rcases Multiset.mem_cons.mp hm with rfl | h'; exact hw3
            exact le_trans hm3 (Nat.le_of_dvd (by have := (hBp0_bd x h').1; omega) (hm_B x h'))
          have h1' : (LB_all.drop (LB_all.length - (LB_all.length - (p - 1)))).length * 3 ≤
              (LB_all.drop (LB_all.length - (LB_all.length - (p - 1)))).sum := by
            simpa using multiset_sum_ge_mul_card
              (s := (LB_all.drop (LB_all.length - (LB_all.length - (p - 1))) : Multiset ℕ)) (m := 3)
              (fun x hx => hge3 x (List.mem_of_mem_drop hx))
          rw [List.length_drop] at h1'
          have hlen_sub : LB_all.length - (LB_all.length - (LB_all.length - (p - 1))) = LB_all.length - (p - 1) := by omega
          rwa [hlen_sub] at h1'
        have hBrem_ge_q : q ≤ B_rem_sum := by clear * - h1 hCp_3 hBr_3 hrem_cnt hp3 hpq; omega
        clear * - hB_sum hLB_sum hcompl_all hBrem_ge_q hBp1_sum hLb_sum; omega
      exact hsp ⟨hp_le_Bp, hv_ok, hd_ok⟩
    -- Notice LB_all = Lb ++ [b0, w] (since ∀ x ∈ Lb, x ≤ b0 ≤ w)!
    have hLB_eq : LB_all = Lb ++ [b0, w] := by
      have hsort_rhs : (Lb ++ [b0, w]).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        refine ⟨hsort_b, by simp [hb0_le_w], fun x hx y hy => ?_⟩
        have hxb : x ≤ b0 := hb0_max x (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hx))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl; exact hxb; exact le_trans hxb hb0_le_w
      have hperm : LB_all.Perm (Lb ++ [b0, w]) := by
        rw [← Multiset.coe_eq_coe, hLB_coe, ← Multiset.coe_add, Multiset.sort_eq]
        change w ::ₘ Bp0 = Bp1 + (b0 ::ₘ {w})
        rw [← hBp_ce]; simp only [← Multiset.singleton_add]; abel
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (Multiset.pairwise_sort Bno1 (· ≤ ·)) hsort_rhs hperm
    have hrem_ge_lo : lo ≤ LB_all.length - (p - 1) := by clear * - hrem_cnt hlo_eq hpq; omega
    have hrem_split : (2 ≤ LB_all.length - (p - 1) ∧
          B_rem_sum = w + b0 + maxSum Lb (LB_all.length - (p - 1) - 2)) ∨
        (LB_all.length - (p - 1) = 1 ∧ B_rem_sum = w) := by
      have hlen_all : LB_all.length = Lb.length + 2 := by rw [hLB_eq]; simp
      by_cases h1 : LB_all.length - (p - 1) = 1
      · right; refine ⟨h1, ?_⟩
        dsimp [B_rem_sum, maxSum]; rw [h1, hlen_all, hLB_eq]
        rw [show Lb.length + 2 - 1 = Lb.length + 1 by omega,
          List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append,
          show Lb.length + 1 - Lb.length = 1 by omega]
        simp
      · left
        have h2 : 2 ≤ LB_all.length - (p - 1) := by omega
        refine ⟨h2, ?_⟩
        dsimp [B_rem_sum, maxSum]; rw [hlen_all, hLB_eq]
        have hidx_eq : Lb.length + 2 - (Lb.length + 2 - (p - 1)) =
            Lb.length - (Lb.length + 2 - (p - 1) - 2) := by clear * - h2 hlen_all; omega
        rw [hidx_eq, List.drop_append_of_le_length (Nat.sub_le _ _), List.sum_append]
        simp only [List.sum_cons, List.sum_nil]; omega
    -- Compare B_rem_sum with minSum Lb lo!
    have hCp_ub : Cp0.sum ≤ minSum Lb lo + 2 := by clear * - hQ1_lt hCp1_sum hLc_sum hc0_ge_m hm3; omega
    have hp_eq_q : p = q := by
      by_contra hne
      have hlt : p < q := by omega
      have hrem2 : 2 ≤ LB_all.length - (p - 1) := by clear * - hrem_cnt hlo_eq hlo1 hlt; omega
      rcases hrem_split with ⟨_, hEq⟩ | ⟨h1, _⟩
      · have hge_lo : lo - 1 ≤ LB_all.length - (p - 1) - 2 := by clear * - hrem_cnt hlo_eq hlt; omega
        have hmono := maxSum_mono Lb hge_lo
        have hmin_le : minSum Lb lo ≤ b0 + maxSum Lb (lo - 1) := by
          have h1 := head_golden_crossing hsort_b (k := lo - 1)
            (by clear * - hLb_len hBp1_card hBC hlo_eq hp3 hpq hlt hlo1; omega)
          rw [show lo - 1 + 1 = lo by omega] at h1
          have hb_le : Lb[0]'(by clear * - hLb_len hBp1_card hBC hlo_eq hp3 hpq hlt hlo1; omega) ≤ b0 :=
            hb0_max _ (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)))
          omega
        clear * - hEq hmono hmin_le hBrem_lb hCp_ub hw3 hb0_le_w hb0_ge_m hm3; omega
      · omega
    -- Now p = q, LB_all.length - (p - 1) = lo!
    have hrem_eq_lo : LB_all.length - (p - 1) = lo := by clear * - hrem_cnt hlo_eq hp_eq_q; omega
    -- Prove every element of Lb equals b0 and w = b0!
    have hBrem_ge_min : minSum Lb lo + (w - b0) ≤ B_rem_sum := by
      rcases hrem_split with ⟨h2', hEq⟩ | ⟨h1, hEq⟩
      · have h2 : 2 ≤ lo := by clear * - hrem_eq_lo h2'; omega
        have htake : minSum Lb lo ≤ b0 + b0 + maxSum Lb (lo - 2) := by
          have hmin1 : minSum Lb (lo - 1) ≤ b0 + maxSum Lb (lo - 2) := by
            have h := head_golden_crossing hsort_b (k := lo - 2)
              (by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega)
            rw [show lo - 2 + 1 = lo - 1 by omega] at h
            have hb_le : Lb[0]'(by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega) ≤ b0 :=
              hb0_max _ (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)))
            omega
          have hlo_lt : lo - 1 < Lb.length := by
            clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega
          have hmin2 : minSum Lb lo = minSum Lb (lo - 1) + Lb[lo - 1]'hlo_lt := by
            have h1 : Lb.take lo = Lb.take (lo - 1) ++ [Lb[lo - 1]'hlo_lt] := by
              have := List.take_succ_eq_append_getElem hlo_lt
              rwa [show lo - 1 + 1 = lo by omega] at this
            simp only [minSum, h1, List.sum_append, List.sum_singleton]
          have hb_le2 : Lb[lo - 1]'hlo_lt ≤ b0 :=
            hb0_max _ (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlo_lt)))
          omega
        rw [hrem_eq_lo] at hEq; clear * - hEq htake hb0_le_w; omega
      · have hlo_1 : lo = 1 := by omega
        rw [hlo_1]
        have hmin1 : minSum Lb 1 = Lb[0]'(by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega) := by
          rw [minSum, List.take_one, List.head?_eq_getElem?]
          simp [List.getElem?_eq_getElem (by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega : 0 < Lb.length)]
        have hb_le : Lb[0]'(by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega) ≤ b0 :=
          hb0_max _ (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)))
        omega
    have hall_b0 : ∀ x ∈ Bp0, x = b0 := by
      intro x hx
      by_contra hne
      have hx_le : x ≤ b0 := hb0_max x hx
      have hdiff_m : m ≤ b0 - x := by
        have h1 : m ∣ (b0 - x) := Nat.dvd_sub (hm_B b0 hb0_mem) (hm_B x hx)
        exact Nat.le_of_dvd (by omega) h1
      have hx_mem_Lb : x ∈ Lb := (Multiset.mem_sort (· ≤ ·)).mpr
        ((Multiset.mem_erase_of_ne hne).mpr hx)
      have hLb0_le_x : Lb[0]'(by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega) ≤ x := by
        rcases List.getElem_of_mem hx_mem_Lb with ⟨idx, hidx, rfl⟩
        by_cases h0 : idx = 0
        · subst h0; exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort_b 0 idx (by omega) hidx (by omega)
      -- Pair index i < lo with index LB_all.length - 1 - i using 2 * lo <= LB_all.length.
      have hgap_m : minSum Lb lo + m ≤ B_rem_sum := by
        have h2lo : 2 * lo ≤ LB_all.length := by clear * - hLB_len hBC hp_eq_q hlo_eq hCp0_card; omega
        have htake_lb : LB_all.take lo = Lb.take lo := by
          rw [hLB_eq, List.take_append_of_le_length (by clear * - hLb_len hBp1_card hBC hp_eq_q hlo_eq hCp0_card; omega)]
        have hmin_eq : minSum LB_all lo = minSum Lb lo := by simp [minSum, htake_lb]
        -- Pair index i (0 <= i < lo) with index (LB_all.length - 1 - i):
        -- For i = 0: LB_all[0] + m <= b0 <= w = LB_all[LB_all.length - 1]!
        -- For 1 <= i < lo: LB_all[i] <= LB_all[LB_all.length - 1 - i] (since i < lo <= LB_all.length - 1 - i)!
        have hdrop_step : ∀ (i : ℕ) (hi : i < LB_all.length),
            (LB_all.drop i).sum = LB_all[i]'hi + (LB_all.drop (i + 1)).sum := fun i hi => by
          have h1 := congrArg List.sum (List.take_append_drop i LB_all)
          have h2 := congrArg List.sum (List.take_append_drop (i + 1) LB_all)
          rw [List.sum_append] at h1 h2
          rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton] at h2
          omega
        have hpair : ∀ n (hn : n ≤ lo), (LB_all.take n).sum + (if 0 < n then m else 0) ≤
            (LB_all.drop (LB_all.length - n)).sum := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            have hn_lt : n < LB_all.length := by omega
            have hi_lt : LB_all.length - (n + 1) < LB_all.length := by omega
            have hstep := hdrop_step (LB_all.length - (n + 1)) hi_lt
            rw [show LB_all.length - (n + 1) + 1 = LB_all.length - n by omega] at hstep
            rw [List.take_succ_eq_append_getElem hn_lt, List.sum_append, List.sum_singleton, hstep]
            by_cases hn0 : n = 0
            · subst hn0; simp only [List.take_zero, List.sum_nil, zero_add, Nat.sub_zero,
                ↓reduceIte, Nat.zero_lt_one, List.drop_length, add_zero]
              have h0_eq : LB_all[0]'(by omega) = Lb[0]'(by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega) := by
                simp [hLB_eq, List.getElem_append_left (by clear * - hLb_len hBp1_card hp_le_Bp hlo_eq hCp0_card hlo1; omega : 0 < Lb.length)]
              have hlast_eq : LB_all[LB_all.length - 1]'(by omega) = w := by
                simp only [hLB_eq, List.length_append, List.length_cons, List.length_nil]
                rw [List.getElem_append_right (by omega)]
                simp
              rw [h0_eq, hlast_eq]; omega
            · have hih := ih (by omega)
              simp only [show 0 < n by omega, show 0 < n + 1 by omega, ↓reduceIte] at hih ⊢
              have hle_i : LB_all[n]'hn_lt ≤ LB_all[LB_all.length - (n + 1)]'hi_lt :=
                List.pairwise_iff_getElem.mp (Multiset.pairwise_sort Bno1 (· ≤ ·)) n (LB_all.length - (n + 1))
                  hn_lt hi_lt (by omega)
              omega
        have hp_lo := hpair lo le_rfl
        simp only [show 0 < lo by omega, ↓reduceIte] at hp_lo
        have hp_lo' : minSum LB_all lo + m ≤ B_rem_sum := by
          simpa [minSum, B_rem_sum, maxSum, hrem_eq_lo] using hp_lo
        rwa [hmin_eq] at hp_lo'
      clear * - hgap_m hBrem_lb hCp_ub hm3; omega
    have hBp0_rep : Bp0 = Multiset.replicate Bp0.card b0 := by
      ext x; by_cases hx : x = b0
      · subst hx; rw [Multiset.count_replicate_self, Multiset.count_eq_card.mpr (fun y hy => (hall_b0 y hy).symm)]
      · rw [Multiset.count_replicate, if_neg (Ne.symm hx), Multiset.count_eq_zero]
        intro hmem; exact hx (hall_b0 x hmem)
    have hLb_all_b0 : minSum Lb lo = lo * b0 := by
      have hLb_rep : Lb = List.replicate Lb.length b0 := List.eq_replicate_iff.mpr ⟨rfl, fun x hx =>
        hall_b0 x (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hx))⟩
      rw [minSum, hLb_rep, List.take_replicate,
        Nat.min_eq_left (by clear * - hLb_len hBp1_card hBC hp_eq_q hlo_eq hCp0_card; omega),
        List.sum_replicate, smul_eq_mul]
    have hCp_m_dvd : m ∣ Cp0.sum := Multiset.dvd_sum hm_C
    have hb0_m_dvd : m ∣ b0 := hm_B b0 hb0_mem
    have hCp_eq_lo : Cp0.sum = lo * b0 ∧ w = b0 := by
      rw [hLb_all_b0] at hBrem_ge_min hCp_ub
      have hdiff_dvd : m ∣ (Cp0.sum - lo * b0) := Nat.dvd_sub hCp_m_dvd (dvd_mul_of_dvd_right hb0_m_dvd lo)
      have hzero : Cp0.sum - lo * b0 = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (by omega) hdiff_dvd; omega
      exact ⟨by omega, by omega⟩
    rcases hCp_eq_lo with ⟨hCp_sum_eq, hw_eq_b0⟩
    have hB_rep_all : 1 ::ₘ w ::ₘ Bp0 = 1 ::ₘ Multiset.replicate (Bp0.card + 1) b0 := by
      conv_lhs => rw [hw_eq_b0, hBp0_rep, ← Multiset.replicate_succ]
    have hB_sum_eq : 1 + (Bp0.card + 1) * b0 = d := by
      rw [hw_eq_b0, hBp0_rep, Multiset.sum_replicate, smul_eq_mul] at hB_sum
      have : b0 + Bp0.card * b0 = (Bp0.card + 1) * b0 := by ring
      omega
    have hv_eq : v = 1 + (p - 1) * b0 := by
      have : (Bp0.card + 1) = (p - 1) + lo := by clear * - hBC hp_eq_q hlo_eq; omega
      have h1 : (Bp0.card + 1) * b0 = (p - 1) * b0 + lo * b0 := by rw [this]; ring
      clear * - hB_sum_eq hC_sum hCp_sum_eq h1; omega
    have hg_ge3 : 3 ≤ (b0 ::ₘ Cp0).gcd := by
      have hdvd : m ∣ (b0 ::ₘ Cp0).gcd := (Multiset.dvd_gcd).mpr (fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'; exact hb0_m_dvd; exact hm_C y hy')
      have hpos : 0 < (b0 ::ₘ Cp0).gcd := multiset_gcd_pos Multiset.cons_ne_zero (fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; have := (hCp0_bd y hy').1; omega)
      exact le_trans hm3 (Nat.le_of_dvd hpos hdvd)
    rw [← hp_eq_q, hB_rep_all]
    exact h3_case2_Q1_fail hp3 hs2 (by omega) hg_ge3 hlo1 hCp0_card hlo_eq
      (by clear * - hBC hp_eq_q; omega) (fun y hy => by have := (hCp0_bd y hy).1; omega)
      (by omega) hv_eq hCp_sum_eq hB_sum_eq hC_sum
  -- Step 3: Q1(lo) holds -> run helly_2edge_gen at f1 = p, f2 = q!
  have hQ1_ok : Lc.length < p - 2 → 2 + minSum Lb (p - 2 - Lc.length) ≤ (c0 - 1) + Lc.sum := by
    intro hlt; by_contra hgt; exact hQ1_fail ⟨hlt, by omega⟩
  have hP_hi : (1 + minSum Lc (p - 2 - min Lb.length (p - 2)) ≤ w + maxSum Lb (min Lb.length (p - 2))) ∧
      (p ≤ w + maxSum Lb (min Lb.length (p - 2))) ∧
      (1 + minSum Lc (p - 2 - min Lb.length (p - 2)) ≤ d - q) := by
    by_cases hhi : p - 2 ≤ Lb.length
    · rw [Nat.min_eq_right hhi, Nat.sub_self]
      have hmin0 : minSum Lc 0 = 0 := rfl
      have hmax2 := maxSum_ge_two_mul (fun x hx => (hLb_bd x hx).1) (k := p - 2) hhi
      rw [hmin0]; exact ⟨by omega, by omega, by omega⟩
    · rw [Nat.min_eq_left (by omega)]
      have hmax_all : maxSum Lb Lb.length = Lb.sum := by simp [maxSum]
      rw [hmax_all]
      set j_hi := p - 2 - Lb.length
      have hj_le : 2 * j_hi ≤ Lc.length := by clear * - hBC hLb_len hLc_len hBp1_card hCp1_card hBp0_card hpq hhi; omega
      have hmin_le_half : 2 * minSum Lc j_hi ≤ Lc.sum := by
        have h1 := minSum_le_maxSum hsort_c (k := j_hi) (by omega)
        have h2 := maxSum_mono Lc (show j_hi ≤ Lc.length - j_hi by omega)
        have h3 := minSum_add_maxSum_compl Lc (k := j_hi) (by omega); omega
      have hLb_3 : 3 ≤ Lb.sum := by
        have h1 : Lb.length * 3 ≤ Lb.sum := by
          have := multiset_sum_ge_mul_card (s := (Lb : Multiset ℕ)) (m := 3) hLb_ge3
          simpa using this
        clear * - h1 hLb_len hBp1_card hBp0_card; omega
      have hcompl_c := minSum_add_maxSum_compl Lc (k := j_hi) (by clear * - hBC hLb_len hLc_len hBp1_card hCp1_card hpq; omega)
      have hrem_3 : (Lc.length - j_hi) * 3 ≤ maxSum Lc (Lc.length - j_hi) := by
        have h1 : (Lc.drop (Lc.length - (Lc.length - j_hi))).length * 3 ≤
            (Lc.drop (Lc.length - (Lc.length - j_hi))).sum := by
          simpa using multiset_sum_ge_mul_card
            (s := (Lc.drop (Lc.length - (Lc.length - j_hi)) : Multiset ℕ))
            (m := 3) (fun y hy => hLc_ge3 y (List.mem_of_mem_drop hy))
        rw [List.length_drop] at h1
        have hsub : Lc.length - (Lc.length - (Lc.length - j_hi)) = Lc.length - j_hi := by omega
        rwa [hsub] at h1
      have hrem_eq : Lc.length - j_hi = q - 3 := by clear * - hBC hLb_len hLc_len hBp1_card hCp1_card hhi; omega
      rw [hrem_eq] at hrem_3 hcompl_c
      refine ⟨by clear * - hmin_le_half hB_sum hC_sum hBp1_sum hCp1_sum hLb_sum hLc_sum hb0_le_w hLb_3 hv3 hc0_ge_m hm3; omega,
        by clear * - hB_sum hBp1_sum hLb_sum hb0_le_w hLb_3 hd hpq hs2; omega,
        by clear * - hcompl_c hrem_3 hC_sum hCp1_sum hLc_sum hv3 hc0_ge_m hm3 hp3 hpq; omega⟩
  have hQ_lo : (2 + minSum Lb (max 0 (p - 2 - Lc.length)) ≤ (c0 - 1) + maxSum Lc (p - 2 - max 0 (p - 2 - Lc.length))) ∧
      (2 + minSum Lb (max 0 (p - 2 - Lc.length)) ≤ d - q) ∧
      (p ≤ (c0 - 1) + maxSum Lc (p - 2 - max 0 (p - 2 - Lc.length))) := by
    by_cases hlo : p - 2 ≤ Lc.length
    · rw [show max 0 (p - 2 - Lc.length) = 0 by omega, Nat.sub_zero]
      have hmin0 : minSum Lb 0 = 0 := rfl
      have hmax2 := maxSum_ge_two_mul (fun y hy => (hLc_bd y hy).1) (k := p - 2) hlo
      rw [hmin0]; exact ⟨by clear * - hc0_ge_m hm3; omega, by omega, by clear * - hmax2 hc0_ge_m hm3; omega⟩
    · rw [show max 0 (p - 2 - Lc.length) = p - 2 - Lc.length by omega,
        show p - 2 - (p - 2 - Lc.length) = Lc.length by omega]
      have hmax_all : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
      rw [hmax_all]
      have hq1 := hQ1_ok (by omega)
      set lo := p - 2 - Lc.length
      have hcompl_b := minSum_add_maxSum_compl Lb (k := lo) (by clear * - hBC hLb_len hLc_len hBp1_card hCp1_card hpq; omega)
      have hrem_3 : (Lb.length - lo) * 3 ≤ maxSum Lb (Lb.length - lo) := by
        have h1 : (Lb.drop (Lb.length - (Lb.length - lo))).length * 3 ≤
            (Lb.drop (Lb.length - (Lb.length - lo))).sum := by
          simpa using multiset_sum_ge_mul_card
            (s := (Lb.drop (Lb.length - (Lb.length - lo)) : Multiset ℕ))
            (m := 3) (fun x hx => hLb_ge3 x (List.mem_of_mem_drop hx))
        rw [List.length_drop] at h1
        have hsub : Lb.length - (Lb.length - (Lb.length - lo)) = Lb.length - lo := by omega
        rwa [hsub] at h1
      have hrem_eq : Lb.length - lo = q - 3 := by clear * - hBC hLb_len hLc_len hBp1_card hCp1_card hlo; omega
      rw [hrem_eq] at hrem_3 hcompl_b
      have hlo_3 : lo * 3 ≤ minSum Lb lo := by
        have h1 : (Lb.take lo).length * 3 ≤ (Lb.take lo).sum := by
          simpa using multiset_sum_ge_mul_card (s := (Lb.take lo : Multiset ℕ)) (m := 3)
            (fun x hx => hLb_ge3 x (List.mem_of_mem_take hx))
        rw [List.length_take, Nat.min_eq_left
          (by clear * - hBC hLb_len hLc_len hBp1_card hCp1_card hpq; omega : lo ≤ Lb.length)] at h1
        exact h1
      have hLc_3 : Lc.length * 3 ≤ Lc.sum := by
        have := multiset_sum_ge_mul_card (s := (Lc : Multiset ℕ)) (m := 3) hLc_ge3
        simpa using this
      exact ⟨hq1, by clear * - hcompl_b hrem_3 hB_sum hBp1_sum hLb_sum hw3 hb0_ge_m hm3 hp3 hpq; omega,
        by clear * - hq1 hlo_3 hLc_3 hc0_ge_m hm3 hp3 hlo; omega⟩
  have hhelly := helly_2edge_gen (f1 := p) (f2 := q) (w := w) (v := c0) (B_res := {b0}) (C_res := {v})
    hsort_b hsort_c hp3 (by omega) hs2 hd hw3 (by omega) (by omega) (by simp; omega)
    hLb_bd hLc_bd (by simp; omega) (by simp; omega)
    (by simp only [hLb_len, hLc_len, Multiset.card_singleton]; omega)
    (by simp only [Multiset.card_singleton]; omega) hP_hi hQ_lo
  rcases hhelly with ⟨k, hk_B, hk_p, hkc_C, hov⟩ | ⟨k1, hk1_lt, hkc1_1, hkc1_C, hj1_p, hj1_q⟩
  · -- Direct swapv_opp overlap!
    rcases h3_case2_swapv_of_overlap (f1 := p) (f2 := q) (w := w) (v := v) (b0 := b0) (c0 := c0)
      (m := m) (Bp1 := Bp1) (Cp1 := Cp1) hp3 (by omega) hd hw3 hv3 hm3 (hm_B b0 hb0_mem)
      (hm_C c0 hc0_mem) (by omega) (by omega) hv_cop
      (fun x hx => ⟨(hBp0_bd x (Multiset.mem_of_mem_erase hx)).1,
        (hBp0_bd x (Multiset.mem_of_mem_erase hx)).2.1, hm_B x (Multiset.mem_of_mem_erase hx)⟩)
      (fun y hy => ⟨(hCp0_bd y (Multiset.mem_of_mem_erase hy)).1,
        hc0_max y (Multiset.mem_of_mem_erase hy), hm_C y (Multiset.mem_of_mem_erase hy)⟩)
      (by omega) (by omega) (by omega) (by omega) hk_p (by omega) hov with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, hfx, by rw [hfy, hBp_ce], by rw [hfz, hCp_ce], hxyz, htr⟩
  · -- J(1, 1) at f1 = p -> j11_implies_hgc forces constant Bp0 = [b0^a], Cp0 = [c0^b], dw = w - b0 <= 2!
    have hgc := j11_implies_hgc hsort_b hsort_c hk1_lt hkc1_1 hkc1_C hj1_p hj1_q
    have hLb0_le : Lb[0]'(by omega) ≤ b0 :=
      hb0_max _ (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : 0 < Lb.length))))
    have hLc0_le : Lc[0]'(by omega) ≤ c0 :=
      hc0_max _ (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : 0 < Lc.length))))
    have hLb0_eq : Lb[0]'(by omega) = b0 := by
      have hmem := Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : 0 < Lb.length)))
      have hdvd : m ∣ (b0 - Lb[0]'(by omega)) := Nat.dvd_sub (hm_B b0 hb0_mem) (hm_B _ hmem)
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hLc0_eq : Lc[0]'(by omega) = c0 := by
      have hmem := Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : 0 < Lc.length)))
      have hdvd : m ∣ (c0 - Lc[0]'(by omega)) := Nat.dvd_sub (hm_C c0 hc0_mem) (hm_C _ hmem)
      by_contra hne
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hdw_le2 : w - b0 ≤ 2 := by rw [hLb0_eq, hLc0_eq] at hgc; omega
    have hall_Bp : ∀ x ∈ Bp0, x = b0 := fun x hx => by
      by_cases hxb : x = b0
      · exact hxb
      · have hm : x ∈ Lb := (Multiset.mem_sort (· ≤ ·)).mpr ((Multiset.mem_erase_of_ne hxb).mpr hx)
        rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
        have hge : Lb[0]'(by omega) ≤ Lb[i]'hi := by
          by_cases hi0 : i = 0; subst hi0; exact le_rfl
          exact List.pairwise_iff_getElem.mp hsort_b 0 i (by omega) hi (by omega)
        have hle := hb0_max _ hx; omega
    have hall_Cp : ∀ y ∈ Cp0, y = c0 := fun y hy => by
      by_cases hyc : y = c0
      · exact hyc
      · have hm : y ∈ Lc := (Multiset.mem_sort (· ≤ ·)).mpr ((Multiset.mem_erase_of_ne hyc).mpr hy)
        rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
        have hge : Lc[0]'(by omega) ≤ Lc[i]'hi := by
          by_cases hi0 : i = 0; subst hi0; exact le_rfl
          exact List.pairwise_iff_getElem.mp hsort_c 0 i (by omega) hi (by omega)
        have hle := hc0_max _ hy; omega
    have hBp_rep : Bp0 = Multiset.replicate Bp0.card b0 := by
      ext x; by_cases hx : x = b0
      · subst hx; rw [Multiset.count_replicate_self, Multiset.count_eq_card.mpr (fun y hy => (hall_Bp y hy).symm)]
      · rw [Multiset.count_replicate, if_neg (Ne.symm hx), Multiset.count_eq_zero]; exact fun hm => hx (hall_Bp x hm)
    have hCp_rep : Cp0 = Multiset.replicate Cp0.card c0 := by
      ext y; by_cases hy : y = c0
      · subst hy; rw [Multiset.count_replicate_self, Multiset.count_eq_card.mpr (fun x hx => (hall_Cp x hx).symm)]
      · rw [Multiset.count_replicate, if_neg (Ne.symm hy), Multiset.count_eq_zero]; exact fun hm => hy (hall_Cp y hm)
    set t1 := b0 / m
    set t2 := c0 / m
    have ht1_m : t1 * m = b0 := Nat.div_mul_cancel (hm_B b0 hb0_mem)
    have ht2_m : t2 * m = c0 := Nat.div_mul_cancel (hm_C c0 hc0_mem)
    have ht1_1 : 1 ≤ t1 := Nat.div_pos hb0_ge_m hm_pos
    have ht2_1 : 1 ≤ t2 := Nat.div_pos hc0_ge_m hm_pos
    have hcop_t : Nat.Coprime t1 t2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd : m * Nat.gcd t1 t2 ∣ m := (Multiset.dvd_gcd).mpr (fun x hx => by
        rcases Multiset.mem_add.mp hx with hb | hc
        · rw [hall_Bp x hb, ← ht1_m, mul_comm t1 m]
          exact Nat.mul_dvd_mul_left m (Nat.gcd_dvd_left t1 t2)
        · rw [hall_Cp x hc, ← ht2_m, mul_comm t2 m]
          exact Nat.mul_dvd_mul_left m (Nat.gcd_dvd_right t1 t2))
      have hpos : 0 < Nat.gcd t1 t2 := Nat.gcd_pos_of_pos_left t2 (by omega)
      have hle := Nat.le_of_dvd hm_pos hdvd
      nlinarith only [hle, hpos, hm3]
    set dw := w - b0
    have hw_eq : w = t1 * m + dw := by omega
    dsimp only [Bno1]
    rw [hBp_rep, ← ht1_m, hw_eq] at hB_sum ⊢
    rw [hCp_rep, ← ht2_m] at hC_sum ⊢
    simp only [Multiset.sum_replicate, smul_eq_mul] at hB_sum hC_sum
    by_cases ht1_eq1 : t1 = 1
    · rw [ht1_eq1, one_mul] at hB_sum ⊢
      by_cases ht2_eq1 : t2 = 1
      · rw [ht2_eq1, one_mul] at hC_sum ⊢
        exact h3_case2_const_t1 hp3 hpq hs2 hd hm3 hdw_le2 hBp0_card hCp0_card hBC hB_sum hC_sum
          (by omega) hv_ndvd
      · exact h3_case2_const_c_tm hp3 hpq hs2 hd hm3 (by omega) hdw_le2 hBp0_card hCp0_card hBC
          hB_sum hC_sum (by omega)
    · by_cases ht2_eq1 : t2 = 1
      · rw [ht2_eq1, one_mul] at hC_sum ⊢
        exact h3_case2_const_b_tm hp3 hpq hs2 hd hm3 (by omega) hdw_le2 hBp0_card hCp0_card hBC
          hB_sum hC_sum (by have hne : v ≠ m := fun h => hv_ndvd (h ▸ dvd_rfl); omega)
      · -- Both t1 >= 2 and t2 >= 2! Transfer hj1_p and hj1_q to h3_case2_const_t1t2!
        have hLb_rep : Lb = List.replicate (Bp0.card - 1) (t1 * m) := List.eq_replicate_iff.mpr
          ⟨by omega, fun x hx => by rw [hall_Bp x (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hx)), ← ht1_m]⟩
        have hLc_rep : Lc = List.replicate (Cp0.card - 1) (t2 * m) := List.eq_replicate_iff.mpr
          ⟨by omega, fun y hy => by rw [hall_Cp y (Multiset.mem_of_mem_erase ((Multiset.mem_sort (· ≤ ·)).mp hy)), ← ht2_m]⟩
        have hmax_b : maxSum Lb k1 = k1 * (t1 * m) := by
          rw [maxSum, hLb_rep, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
          congr 1; omega
        have hmin_b : minSum Lb (k1 + 1) = (k1 + 1) * (t1 * m) := by
          rw [minSum, hLb_rep, List.take_replicate, Nat.min_eq_left (by omega), List.sum_replicate, smul_eq_mul]
        have hmin_c : minSum Lc (p - 2 - k1) = (p - 2 - k1) * (t2 * m) := by
          rw [minSum, hLc_rep, List.take_replicate, Nat.min_eq_left (by omega), List.sum_replicate, smul_eq_mul]
        have hmax_c : maxSum Lc (p - 2 - k1 - 1) = (p - 2 - k1 - 1) * (t2 * m) := by
          rw [maxSum, hLc_rep, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
          congr 1; omega
        rw [hmax_b, hmin_c, hw_eq] at hj1_p
        rw [hmax_c, hmin_b, ← ht2_m] at hj1_q
        exact h3_case2_const_t1t2 hp3 hpq hs2 hd hm3 (by omega) (by omega) hcop_t hdw_le2
          hBp0_card hCp0_card hBC hB_sum hC_sum (by omega) hv_cop
          ⟨k1, by omega, hkc1_1, by omega, hj1_p, hj1_q⟩



end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1

open OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1 in

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro d p q s w v Bp0 Cp0 hp3 hpq hs2 hd hw3 hv3 hwv7 hmg hBp hCp hBC hBs hCs hCgcd hBp_bd hCp_bd
  exact realizable_h3_case2 hp3 hpq hs2 hd hw3 hv3 hwv7 hmg hBp hCp hBC hBs hCs hCgcd
    (fun x hx => ⟨(hBp_bd x hx).1, (hBp_bd x hx).2, Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))⟩)
    (fun y hy => ⟨(hCp_bd y hy).1, (hCp_bd y hy).2, Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))⟩)
