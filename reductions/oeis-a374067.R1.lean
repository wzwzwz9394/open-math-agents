import OMAStatements.S_oeis_a374067

/-!
# A374067 via prefix excesses of squared primes

Credit: @Qwert-ly

The finite checks use the Ryser proof of @istamenkovic. Each mask
marks the omitted rows. The two remaining cases split at the first band.
-/

namespace OMA.R_oeis_a374067_R1
open OMA.S_oeis_a374067
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ) (hn : 6 ≤ n) (σ : Equiv.Perm (Fin n)),
    let z : Fin n := ⟨0, by omega⟩
    let e : Equiv.Perm (Fin n) := Equiv.refl _
    let w := fun i : Fin n => (Nat.nth Nat.Prime i.val : ℤ) ^ 2
    let Q := fun τ : Equiv.Perm (Fin n) =>
      ∑ i : Fin n, ((n - i.val : ℕ) : ℤ) * w (τ i)
    let R := fun τ : Equiv.Perm (Fin n) =>
      ((toeplitz n τ).permanent : ℤ) - Q τ
    let D := fun j : Fin n =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ j), (w (σ i) - w i)
    σ z = z → D z < R e - R σ →
      R e - R σ - D z ≤ ∑ j ∈ (Finset.univ.erase z), D j

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 6 ≤ n) (σ : Equiv.Perm (Fin n)),
    let z : Fin n := ⟨0, by omega⟩
    let e : Equiv.Perm (Fin n) := Equiv.refl _
    let w := fun i : Fin n => (Nat.nth Nat.Prime i.val : ℤ) ^ 2
    let Q := fun τ : Equiv.Perm (Fin n) =>
      ∑ i : Fin n, ((n - i.val : ℕ) : ℤ) * w (τ i)
    let R := fun τ : Equiv.Perm (Fin n) =>
      ((toeplitz n τ).permanent : ℤ) - Q τ
    let D := fun j : Fin n =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ j), (w (σ i) - w i)
    σ z ≠ z → D z < R e - R σ →
      R e - R σ - D z ≤ ∑ j ∈ (Finset.univ.erase z), D j

section Helpers

open Finset Matrix

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem permanent_ryser {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :
    M.permanent = ∑ t ∈ (univ : Finset ι).powerset,
      (-1 : ℤ) ^ t.card • ∏ j : ι, ∑ i ∈ tᶜ, M i j := by
  classical
  let avoid (r : ι) : Finset (ι → ι) := univ.filter (fun f => ∀ j, f j ≠ r)
  let weight (f : ι → ι) : R := ∏ j, M (f j) j
  have hsurj (f : ι → ι) :
      f ∈ (univ : Finset ι).inf (fun i => (avoid i)ᶜ) ↔ Function.Surjective f := by
    simp [Finset.mem_inf, avoid, Function.Surjective]
  have hper : M.permanent =
      ∑ f ∈ (univ : Finset ι).inf (fun i => (avoid i)ᶜ), weight f := by
    unfold Matrix.permanent
    refine Finset.sum_bij (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι))
      (fun σ _ => (hsurj _).2 σ.surjective) (fun _ _ _ _ h => Equiv.ext (congrFun h))
      (fun f hf => ?_) (fun _ _ => rfl)
    exact ⟨Equiv.ofBijective f ((hsurj f).1 hf).bijective_of_finite, mem_univ _, rfl⟩
  rw [hper, Finset.inclusion_exclusion_sum_inf_compl]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun z : R => (-1 : ℤ) ^ t.card • z) ?_
  have hinf : t.inf avoid = Fintype.piFinset (fun _ : ι => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, avoid, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_compl]
    exact ⟨fun h j hj => h (f j) hj j rfl, fun h i hi j e => h j (e.symm ▸ hi)⟩
  rw [hinf]
  exact Finset.sum_prod_piFinset _ (fun j i => M i j)

private lemma listSum {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (g : α → ℤ) : ∑ i ∈ l.toFinset, g i = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    simp [Finset.sum_insert, hi, ih hl]

private lemma listProd {α : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (g : α → ℤ) : ∏ i ∈ l.toFinset, g i = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    simp [Finset.prod_insert, hi, ih hl]

private def omitted (m k : ℕ) :=
  (List.finRange m).filter (fun i => k.testBit i.val)

private def kept (m k : ℕ) :=
  (List.finRange m).filter (fun i => !(k.testBit i.val))

private def masks (m : ℕ) :=
  (List.range (2 ^ m)).map (fun k => (omitted m k).toFinset)

private def ryserInt (m : ℕ) (M : Fin m → Fin m → ℤ) : ℤ :=
  ((List.range (2 ^ m)).map fun k =>
    (-1 : ℤ) ^ (omitted m k).length *
      ((List.finRange m).map fun j => ((kept m k).map fun i => M i j).sum).prod).sum

private lemma evalRyser {m : ℕ} (hm : (masks m).Nodup)
    (M : Matrix (Fin m) (Fin m) ℤ) : M.permanent = ryserInt m M := by
  have full : (masks m).toFinset = (univ : Finset (Fin m)).powerset := by
    apply Finset.eq_of_subset_of_card_le
    · intro t _
      exact mem_powerset.mpr (subset_univ _)
    · rw [List.toFinset_card_of_nodup hm]
      simp [masks]
  have cols : (List.finRange m).toFinset = univ := by ext; simp
  rw [permanent_ryser, ← full, listSum _ hm]
  unfold masks ryserInt
  rw [List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  have complRows : (omitted m k).toFinsetᶜ = (kept m k).toFinset := by
    ext i
    simp [omitted, kept]
  have ho : (omitted m k).Nodup := (List.nodup_finRange m).filter _
  have hk : (kept m k).Nodup := (List.nodup_finRange m).filter _
  rw [complRows, List.toFinset_card_of_nodup ho, Int.zsmul_eq_mul,
    ← cols, listProd _ (List.nodup_finRange m)]
  simp only [listSum _ hk]

private def smallPrime (i : ℕ) : ℤ := ([2, 3, 5, 7, 11] : List ℤ)[i]?.getD 0

private lemma lookup (i : ℕ) (hi : i < 5) :
    (Nat.nth Nat.Prime i : ℤ) = smallPrime i := by
  interval_cases i
  · have hc : Nat.count Nat.Prime 2 = 0 := by decide +kernel
    have hp := Nat.nth_count (show Nat.Prime 2 by norm_num)
    rw [hc] at hp
    rw [hp]
    rfl
  · have hc : Nat.count Nat.Prime 3 = 1 := by decide +kernel
    have hp := Nat.nth_count (show Nat.Prime 3 by norm_num)
    rw [hc] at hp
    rw [hp]
    rfl
  · have hc : Nat.count Nat.Prime 5 = 2 := by decide +kernel
    have hp := Nat.nth_count (show Nat.Prime 5 by norm_num)
    rw [hc] at hp
    rw [hp]
    rfl
  · have hc : Nat.count Nat.Prime 7 = 3 := by decide +kernel
    have hp := Nat.nth_count (show Nat.Prime 7 by norm_num)
    rw [hc] at hp
    rw [hp]
    rfl
  · have hc : Nat.count Nat.Prime 11 = 4 := by decide +kernel
    have hp := Nat.nth_count (show Nat.Prime 11 by norm_num)
    rw [hc] at hp
    rw [hp]
    rfl

private def ranks {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map (fun i => (σ i).val)

private def ryserBand (n : ℕ) (l : List ℕ) : ℤ :=
  ryserInt (n + 1) fun i j =>
    let d := Int.natAbs ((i : ℤ) - (j : ℤ))
    if i = j then 1 else smallPrime (l[d - 1]?.getD 0)

private lemma evalBand {n : ℕ} (hn : n ≤ 5) (hm : (masks (n + 1)).Nodup)
    (σ : Equiv.Perm (Fin n)) :
    ((toeplitz n σ).permanent : ℤ) = ryserBand n (ranks σ) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun i j => (toeplitz n σ i j : ℤ)
  have hc : ((toeplitz n σ).permanent : ℤ) = M.permanent := by
    simp only [M, Matrix.permanent, Nat.cast_sum, Nat.cast_prod]
  rw [hc, evalRyser hm]
  unfold ryserBand
  apply congrArg (ryserInt (n + 1))
  funext i j
  by_cases hij : i = j
  · simp [M, toeplitz, hij]
  let d := Int.natAbs ((i : ℤ) - (j : ℤ))
  have hd : d - 1 < n := by unfold d; omega
  have hl : d - 1 < (ranks σ).length := by simpa [ranks] using hd
  have hr : (ranks σ)[d - 1]?.getD 0 = (σ ⟨d - 1, hd⟩).val := by
    rw [List.getElem?_eq_getElem hl]
    simp [ranks]
  unfold d at hd hr
  simp only [M, toeplitz, if_neg hij, dif_pos hd, hr]
  exact lookup (σ ⟨_, hd⟩).val (lt_of_lt_of_le (σ ⟨_, hd⟩).isLt hn)

private def ins (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (ins x ys).map (y :: ·)

private def perms : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (ins x)

private lemma mem_ins (x : ℕ) (a b : List ℕ) :
    a ++ x :: b ∈ ins x (a ++ b) := by
  induction a with
  | nil =>
    cases b with
    | nil => simp [ins]
    | cons y ys => simp [ins]
  | cons y ys ih =>
    simp only [List.cons_append, ins, List.mem_cons, List.mem_map]
    exact Or.inr ⟨ys ++ x :: b, ih, rfl⟩

private lemma mem_perms {l t : List ℕ} (h : l.Perm t) : l ∈ perms t := by
  induction t generalizing l with
  | nil =>
    have hl : l = [] := List.perm_nil.mp h
    simp [hl, perms]
  | cons x xs ih =>
    have hx : x ∈ l := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    have hrest : (a ++ b).Perm xs := by
      have h1 : (x :: (a ++ b)).Perm (a ++ x :: b) := List.perm_middle.symm
      exact (List.perm_cons x).mp (h1.trans h)
    rw [perms, List.mem_flatMap]
    exact ⟨a ++ b, ih hrest, mem_ins x a b⟩

private lemma covered {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ranks σ ∈ perms (List.range n) := by
  apply mem_perms
  have h : (ranks σ).Nodup :=
    (List.nodup_finRange n).map (fun _ _ e => σ.injective (Fin.ext e))
  apply (List.perm_ext_iff_of_nodup h List.nodup_range).mpr
  intro x
  rw [List.mem_range]
  unfold ranks
  rw [List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (σ i).isLt
  · intro hx
    obtain ⟨i, hi⟩ := σ.surjective ⟨x, hx⟩
    exact ⟨i, by simp, by rw [hi]⟩

private def check (n : ℕ) (v : ℤ) (l : List ℕ) : Bool :=
  decide (v ≤ ryserBand n l)

private def chunk (k : ℕ) :=
  ((perms (List.range 5)).drop (24 * k)).take 24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma part0 : (chunk 0).all (check 5 1226225) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma part1 : (chunk 1).all (check 5 1226225) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma part2 : (chunk 2).all (check 5 1226225) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma part3 : (chunk 3).all (check 5 1226225) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma part4 : (chunk 4).all (check 5 1226225) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma allFive :
    (perms (List.range 5)).all (check 5 1226225) = true := by
  have h : perms (List.range 5) =
      chunk 0 ++ chunk 1 ++ chunk 2 ++ chunk 3 ++ chunk 4 := by decide +kernel
  rw [h]
  simp only [List.all_append, part0, part1, part2, part3, part4, Bool.true_and]

private lemma small {n : ℕ} (hn : n ≤ 5) (hm : (masks (n + 1)).Nodup)
    (v : ℤ) (he : ryserBand n (ranks (Equiv.refl (Fin n))) = v)
    (ha : (perms (List.range n)).all (check n v) = true)
    (σ : Equiv.Perm (Fin n)) :
    (toeplitz n (Equiv.refl _)).permanent ≤ (toeplitz n σ).permanent := by
  apply Int.ofNat_le.mp
  rw [evalBand hn hm, evalBand hn hm, he]
  have h := List.all_eq_true.mp ha _ (covered σ)
  unfold check at h
  exact of_decide_eq_true h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma finiteCases {n : ℕ} (hn : n < 6) (σ : Equiv.Perm (Fin n)) :
    (toeplitz n (Equiv.refl _)).permanent ≤ (toeplitz n σ).permanent := by
  interval_cases n
  · rw [Subsingleton.elim σ (Equiv.refl _)]
  · rw [Subsingleton.elim σ (Equiv.refl _)]
  · exact small (by decide) (by decide +kernel) 42 (by decide +kernel) (by decide +kernel) σ
  · exact small (by decide) (by decide +kernel) 753 (by decide +kernel) (by decide +kernel) σ
  · exact small (by decide) (by decide +kernel) 22969 (by decide +kernel) (by decide +kernel) σ
  · exact small (by decide) (by decide +kernel) 1226225 (by decide +kernel) allFive σ

private lemma prefixNonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℤ)
    (hw : StrictMono w) (j : Fin n) :
    0 ≤ ∑ i ∈ univ.filter (fun i : Fin n => i ≤ j), (w (σ i) - w i) := by
  let A := univ.filter (fun i : Fin n => i ≤ j)
  let B := A.image σ
  have hb : B.card = A.card := card_image_of_injective _ σ.injective
  have hc : (A \ B).card = (B \ A).card := by
    have ha := card_sdiff_add_card_inter A B
    have hd := card_sdiff_add_card_inter B A
    rw [inter_comm B A, hb] at hd
    omega
  have bound : ∑ i ∈ A \ B, w i ≤ ∑ i ∈ B \ A, w i := by
    calc
      _ ≤ ∑ _i ∈ A \ B, w j := sum_le_sum fun i hi =>
        hw.monotone (mem_filter.mp (mem_sdiff.mp hi).1).2
      _ = ∑ _i ∈ B \ A, w j := by rw [sum_const, sum_const, hc]
      _ ≤ _ := sum_le_sum fun i hi => hw.monotone (le_of_not_ge fun hij =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hij⟩))
  rw [sum_sub_distrib, sub_nonneg]
  have him : ∑ i ∈ B, w i = ∑ i ∈ A, w (σ i) :=
    sum_image (fun _ _ _ _ h => σ.injective h)
  change ∑ i ∈ A, w i ≤ ∑ i ∈ A, w (σ i)
  rw [← him, ← sum_inter_add_sum_sdiff A B w, ← sum_inter_add_sum_sdiff B A w,
    inter_comm B A]
  exact add_le_add_right bound _

private lemma total {n : ℕ} (g : Fin n → ℤ) :
    (∑ j : Fin n, ∑ i ∈ univ.filter (fun i : Fin n => i ≤ j), g i) =
      ∑ i : Fin n, ((n - i.val : ℕ) : ℤ) * g i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h : univ.filter (fun j : Fin n => i ≤ j) = Finset.Ici i := by ext; simp
  rw [← sum_filter, h, sum_const, Fin.card_Ici, Int.nsmul_eq_mul]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374067.main := by
  intro h₁ h₂ n σ
  by_cases hn : 6 ≤ n
  swap
  · exact finiteCases (by omega) σ
  let z : Fin n := ⟨0, by omega⟩
  let e : Equiv.Perm (Fin n) := Equiv.refl _
  let w := fun i : Fin n => (Nat.nth Nat.Prime i.val : ℤ) ^ 2
  let Q := fun τ : Equiv.Perm (Fin n) =>
    ∑ i : Fin n, ((n - i.val : ℕ) : ℤ) * w (τ i)
  let R := fun τ : Equiv.Perm (Fin n) =>
    ((toeplitz n τ).permanent : ℤ) - Q τ
  let D := fun j : Fin n =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ j), (w (σ i) - w i)
  have hw : StrictMono w := by
    intro i j hij
    have h : Nat.nth Nat.Prime i.val < Nat.nth Nat.Prime j.val :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i.val < j.val from hij)
    unfold w
    have hc : (Nat.nth Nat.Prime i.val : ℤ) < (Nat.nth Nat.Prime j.val : ℤ) := by exact_mod_cast h
    nlinarith [show (0 : ℤ) ≤ Nat.nth Nat.Prime i.val by positivity]
  have ht : D z + ∑ j ∈ Finset.univ.erase z, D j = Q σ - Q e := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    unfold D Q
    rw [total (fun i => w (σ i) - w i)]
    simp only [mul_sub, Finset.sum_sub_distrib, e, Equiv.refl_apply]
  have hl : R e - R σ - D z ≤ ∑ j ∈ Finset.univ.erase z, D j := by
    by_cases h : D z < R e - R σ
    · by_cases hz : σ z = z
      · exact h₁ n hn σ hz h
      · exact h₂ n hn σ hz h
    · exact le_trans (sub_nonpos.mpr (le_of_not_gt h))
        (Finset.sum_nonneg fun j _ => prefixNonneg σ w hw j)
  apply Int.ofNat_le.mp
  change ((toeplitz n e).permanent : ℤ) ≤ ((toeplitz n σ).permanent : ℤ)
  unfold R at hl
  linarith only [ht, hl]

end OMA.R_oeis_a374067_R1
