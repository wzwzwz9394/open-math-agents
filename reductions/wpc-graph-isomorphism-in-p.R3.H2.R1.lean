import OMAReductions.R_wpc_graph_isomorphism_in_p_R3

/-!
# Reduction of wpc-graph-isomorphism-in-p.R3.H2

For any `d ≥ 2`, write `r n = 2*(n+1)^d + 5`, `W n = r n + 2*n`, and let
`coOcc M i j` be the number of columns where rows `i` and `j` are both `true`.
Under `good d n m M` and `good d k l N`:

1. `weight M (e_i + e_j) = 2 * W n - 2 * coOcc M i j` for all `i ≠ j`.
2. Any (not necessarily linear) isometry `e : (Fin n → ZMod 2) ≃ (Fin k → ZMod 2)`
   forces `n = k` and induces a bijection `π : Fin n ≃ Fin k` satisfying
   `∀ i j, i ≠ j → coOcc M i j = coOcc N (π i) (π j)`.
3. Conversely, any bijection `π : Fin n ≃ Fin k` preserving `coOcc` within `±1`
   on distinct pairs induces a coordinate-permutation map `f x = x ∘ π.symm`
   whose distortion on every pair with `weight M (x - y) ≤ 2 * W n` is at most `2 ≤ 3`.

This reduces `H2` to a pure combinatorial promise problem on pairwise co-occurrence
matrices (exact co-occurrence isomorphism vs. absence of any `±1`-approximate isomorphism),
with no `ZMod 2`, `weight`, `iso`, or `localMap` quantifiers.
-/

namespace OMA.R_wpc_graph_isomorphism_in_p_R3_H2_R1

open OMA.S_wpc_graph_isomorphism_in_p
open Finset

private abbrev Rect : Type := Σ n : ℕ, Σ m : ℕ, Fin n → Fin m → Bool

private def pack (M : Rect) : List Bool :=
  delimit (Computability.encodeNat M.1) ++ delimit (Computability.encodeNat M.2.1) ++
    (List.finRange M.1).flatMap (fun i => (List.finRange M.2.1).map (M.2.2 i))

private def pair (p : Rect × Rect) : List Bool :=
  delimit (pack p.1) ++ pack p.2

private def wt {n m : ℕ} (M : Fin n → Fin m → Bool) (x : Fin n → ZMod 2) : ℕ :=
  ∑ j, (∑ i, if M i j then x i else 0).val

private def goodMat (d n m : ℕ) (M : Fin n → Fin m → Bool) : Prop :=
  let r := 2 * (n + 1) ^ d + 5
  (∀ j, (univ.filter fun i => M i j = true).card ≤ 2) ∧
  (∀ x : Fin n → ZMod 2, r * (∑ i, (x i : ZMod 2).val) ≤ wt M x ∧
    wt M x ≤ (r + 2 * n) * (∑ i, (x i).val)) ∧
  ∀ i : Fin n, wt M (fun j => if j = i then 1 else 0) = r + 2 * n

private def coOcc {n m : ℕ} (M : Fin n → Fin m → Bool) (i j : Fin n) : ℕ :=
  (univ.filter fun c : Fin m => M i c = true ∧ M j c = true).card

private def evec {n : ℕ} (i : Fin n) : Fin n → ZMod 2 :=
  fun j => if j = i then 1 else 0

private def hwt {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ∑ i, (x i).val

private lemma zmod2_val_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma evec_ne_zero {n : ℕ} (i : Fin n) : evec i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [evec] at this

private lemma evec_injective {n : ℕ} : Function.Injective (@evec n) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [evec, hij] at this

private lemma hwt_zero {n : ℕ} : hwt (0 : Fin n → ZMod 2) = 0 := by
  simp [hwt]

private lemma hwt_eq_zero_iff {n : ℕ} (x : Fin n → ZMod 2) : hwt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : (x i).val = 0 := by
      have := Finset.sum_eq_zero_iff.mp h i (mem_univ i)
      exact this
    rcases zmod2_val_cases (x i) with h0 | h1
    · exact h0
    · simp [h1] at hi
  · rintro rfl; exact hwt_zero

private lemma hwt_evec {n : ℕ} (i : Fin n) : hwt (evec i) = 1 := by
  unfold hwt evec
  rw [Finset.sum_eq_single i]
  · simp; decide
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (mem_univ i) hi

private lemma hwt_eq_card_support {n : ℕ} (x : Fin n → ZMod 2) :
    hwt x = (univ.filter fun i : Fin n => x i = 1).card := by
  unfold hwt
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  congr 1; funext i
  rcases zmod2_val_cases (x i) with h0 | h1
  · simp [h0]
  · simp [h1]; decide

private lemma eq_evec_of_hwt_eq_one {n : ℕ} {x : Fin n → ZMod 2} (h : hwt x = 1) :
    ∃ i : Fin n, x = evec i := by
  rw [hwt_eq_card_support] at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst hji
    have : j ∈ univ.filter (fun i : Fin n => x i = 1) := by rw [hi]; simp
    simp at this
    simp [evec, this]
  · have : j ∉ univ.filter (fun i : Fin n => x i = 1) := by rw [hi]; simp [hji]
    simp at this
    rcases zmod2_val_cases (x j) with h0 | h1
    · simp [evec, hji, h0]
    · exact absurd h1 this

private lemma eq_evec_add_of_hwt_eq_two {n : ℕ} {x : Fin n → ZMod 2} (h : hwt x = 2) :
    ∃ i j : Fin n, i ≠ j ∧ x = evec i + evec j := by
  rw [hwt_eq_card_support] at h
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp h
  refine ⟨i, j, hij, funext fun t => ?_⟩
  by_cases hti : t = i
  · subst hti
    have : t ∈ univ.filter (fun a : Fin n => x a = 1) := by rw [hs]; simp
    simp at this
    simp [evec, hij, this]
  · by_cases htj : t = j
    · subst htj
      have : t ∈ univ.filter (fun a : Fin n => x a = 1) := by rw [hs]; simp
      simp at this
      simp [evec, hij.symm, this]
    · have : t ∉ univ.filter (fun a : Fin n => x a = 1) := by rw [hs]; simp [hti, htj]
      simp at this
      rcases zmod2_val_cases (x t) with h0 | h1
      · simp [evec, hti, htj, h0]
      · exact absurd h1 this

private lemma hwt_evec_add {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    hwt (evec i + evec j) = 2 := by
  rw [hwt_eq_card_support]
  have hs : (univ.filter fun t : Fin n => (evec i + evec j) t = 1) = {i, j} := by
    ext t
    rw [mem_filter, mem_insert, mem_singleton]
    simp only [mem_univ, true_and, Pi.add_apply, evec]
    constructor
    · intro ht
      by_cases hti : t = i
      · exact Or.inl hti
      · by_cases htj : t = j
        · exact Or.inr htj
        · simp [hti, htj] at ht
    · rintro (rfl | rfl)
      · simp [hij]
      · simp [hij.symm]
  rw [hs, Finset.card_pair hij]

private lemma wt_zero {n m : ℕ} (M : Fin n → Fin m → Bool) : wt M 0 = 0 := by
  simp [wt]

private lemma bool_pair_wt (a b : Bool) :
    ((if a then (1 : ZMod 2) else 0) + (if b then 1 else 0)).val +
      2 * (if a && b then 1 else 0) =
    (if a then (1 : ZMod 2) else 0).val + (if b then (1 : ZMod 2) else 0).val := by
  cases a <;> cases b <;> decide

private lemma wt_evec_add {n m : ℕ} (M : Fin n → Fin m → Bool) {i j : Fin n} (_hij : i ≠ j) :
    wt M (evec i + evec j) + 2 * coOcc M i j = wt M (evec i) + wt M (evec j) := by
  unfold wt coOcc
  have hrow (a : Fin n) (c : Fin m) :
      (∑ t : Fin n, if M t c then evec a t else 0) = if M a c then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · simp [evec]
    · intro t _ hta; simp [evec, hta]
    · intro ha; exact absurd (mem_univ a) ha
  have hsum (c : Fin m) :
      (∑ t : Fin n, if M t c then (evec i + evec j) t else 0) =
      (if M i c then (1 : ZMod 2) else 0) + (if M j c then 1 else 0) := by
    have : (fun t : Fin n => if M t c then (evec i + evec j) t else 0) =
        fun t => (if M t c then evec i t else 0) + (if M t c then evec j t else 0) := by
      funext t; cases M t c <;> simp
    rw [this, Finset.sum_add_distrib, hrow i c, hrow j c]
  simp_rw [hsum, hrow i, hrow j]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1; funext c
  have h := bool_pair_wt (M i c) (M j c)
  cases hi : M i c <;> cases hj : M j c <;> simp [hi, hj] at h ⊢; exact h

private lemma pow_succ_gap {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    k ^ d + 2 * k ≤ (k + 1) ^ d := by
  have hstep : ∀ t : ℕ, 2 ≤ t → k ^ t + t * k ^ (t - 1) ≤ (k + 1) ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => ring_nf; omega
    | succ t ht ih =>
      have : (k + 1) ^ (t + 1) = (k + 1) ^ t * (k + 1) := by ring
      rw [this]
      calc
        k ^ (t + 1) + (t + 1) * k ^ t
            = (k ^ t + t * k ^ (t - 1)) * k + k ^ t := by
              have hkt : k ^ (t - 1) * k = k ^ t := by
                rw [← pow_succ]; congr 1; omega
              ring_nf
              nlinarith
        _ ≤ (k + 1) ^ t * k + (k + 1) ^ t := by
              exact Nat.add_le_add (Nat.mul_le_mul_right k ih) (Nat.pow_le_pow_left (by omega) t)
        _ = (k + 1) ^ t * (k + 1) := by ring
  have h1 := hstep d hd
  have h2 : 2 * k ≤ d * k ^ (d - 1) := by
    have hkpow : k ≤ k ^ (d - 1) := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ (d - 1) := Nat.pow_le_pow_right hk (by omega)
    exact Nat.mul_le_mul hd hkpow
  omega

private lemma r_ineqs {d n : ℕ} (hd : 2 ≤ d) :
    let r := 2 * (n + 1) ^ d + 5
    let W := r + 2 * n
    0 < W ∧ W < 2 * r ∧ 2 * W < 3 * r := by
  intro r W
  have hp : (n + 1) ^ 2 ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
  have hr : 2 * (n + 1) ^ 2 + 5 ≤ r := by dsimp [r]; omega
  dsimp [W]
  refine ⟨by omega, ?_, ?_⟩ <;> nlinarith

private lemma dim_lt_contradiction {d n k : ℕ} (hd : 2 ≤ d) (hnk : n < k) :
    2 * (n + 1) ^ d + 5 + 2 * n < 2 * (k + 1) ^ d + 5 := by
  have hk1 : 1 ≤ k := by omega
  have h1 : (n + 1) ^ d ≤ k ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : k ^ d + 2 * k ≤ (k + 1) ^ d := pow_succ_gap hd hk1
  omega

private lemma iso_implies_dim_eq {d n m k l : ℕ} {M : Fin n → Fin m → Bool}
    {N : Fin k → Fin l → Bool} (hd : 2 ≤ d)
    (hM : goodMat d n m M) (hN : goodMat d k l N)
    (e : (Fin n → ZMod 2) ≃ (Fin k → ZMod 2))
    (he : ∀ x y, wt M (x - y) = wt N (e x - e y)) : n = k := by
  by_contra hne
  have aux : ∀ {n₁ m₁ k₁ l₁ : ℕ} {M₁ : Fin n₁ → Fin m₁ → Bool} {N₁ : Fin k₁ → Fin l₁ → Bool},
      goodMat d n₁ m₁ M₁ → goodMat d k₁ l₁ N₁ → n₁ < k₁ →
      (e₁ : (Fin n₁ → ZMod 2) ≃ (Fin k₁ → ZMod 2)) →
      (∀ x y, wt M₁ (x - y) = wt N₁ (e₁ x - e₁ y)) → False := by
    intro n₁ m₁ k₁ l₁ M₁ N₁ hM₁ hN₁ hlt e₁ he₁
    let i₀ : Fin n₁ := ⟨0, by
      by_contra h0
      have hn0 : n₁ = 0 := by omega
      subst hn0
      have hcard : Fintype.card (Fin 0 → ZMod 2) = Fintype.card (Fin k₁ → ZMod 2) :=
        Fintype.card_congr e₁
      simp at hcard
      have : 1 < 2 ^ k₁ := Nat.one_lt_pow (by omega) (by omega)
      omega⟩
    have hneq : e₁ (evec i₀) - e₁ 0 ≠ 0 := by
      intro hz
      have h1 : e₁ (evec i₀) = e₁ 0 := sub_eq_zero.mp hz
      exact evec_ne_zero i₀ (e₁.injective h1)
    have hpos : 1 ≤ hwt (e₁ (evec i₀) - e₁ 0) := by
      have : hwt (e₁ (evec i₀) - e₁ 0) ≠ 0 := mt (hwt_eq_zero_iff _).mp hneq
      omega
    have hlow := (hN₁.2.1 (e₁ (evec i₀) - e₁ 0)).1
    have hmid : (2 * (k₁ + 1) ^ d + 5) * 1 ≤ wt N₁ (e₁ (evec i₀) - e₁ 0) :=
      (Nat.mul_le_mul_left _ hpos).trans hlow
    have hup : wt N₁ (e₁ (evec i₀) - e₁ 0) = 2 * (n₁ + 1) ^ d + 5 + 2 * n₁ := by
      rw [← he₁ (evec i₀) 0, sub_zero]
      exact hM₁.2.2 i₀
    have hlt' := dim_lt_contradiction hd hlt
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux hM hN hlt e he
  · exact aux hN hM hgt e.symm (fun x y => by
      simpa using (he (e.symm x) (e.symm y)).symm)

private lemma evec_add_eq_of_unit_diffs {n : ℕ} {a b z : Fin n → ZMod 2}
    (ha : ∃ i, a = evec i) (hb : ∃ j, b = evec j) (hab : a ≠ b) (hz : z ≠ 0)
    (h1 : ∃ u, z - a = evec u) (h2 : ∃ v, z - b = evec v) : z = a + b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hij : i ≠ j := fun h => hab (by rw [h])
  have hzu : z = evec i + evec u := by
    funext t
    have := congrFun hu t
    rw [Pi.sub_apply, zmod2_sub_eq_add] at this
    calc z t = (z t + evec i t) + evec i t := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = evec u t + evec i t := by rw [this]
      _ = evec i t + evec u t := add_comm _ _
  have hzv : z = evec j + evec v := by
    funext t
    have := congrFun hv t
    rw [Pi.sub_apply, zmod2_sub_eq_add] at this
    calc z t = (z t + evec j t) + evec j t := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = evec v t + evec j t := by rw [this]
      _ = evec j t + evec v t := add_comm _ _
  have heq : evec i + evec u = evec j + evec v := hzu.symm.trans hzv
  have hiu : u = j := by
    by_contra huj
    have hju : j ≠ u := Ne.symm huj
    have ht := congrFun heq j
    simp [evec, hij.symm, hju] at ht
    have hvj : v = j := by
      by_contra hvn
      have hjv : j ≠ v := Ne.symm hvn
      simp [hjv] at ht
    subst hvj
    apply hz
    rw [hzv]
    funext t
    simp [zmod2_add_self]
  rw [hzu, hiu]

private lemma iso_implies_coOcc_equiv {d n m k l : ℕ} {M : Fin n → Fin m → Bool}
    {N : Fin k → Fin l → Bool} (hd : 2 ≤ d)
    (hM : goodMat d n m M) (hN : goodMat d k l N)
    (e : (Fin n → ZMod 2) ≃ (Fin k → ZMod 2))
    (he : ∀ x y, wt M (x - y) = wt N (e x - e y)) :
    n = k ∧ ∃ π : Fin n ≃ Fin k,
      ∀ i j : Fin n, i ≠ j → coOcc M i j = coOcc N (π i) (π j) := by
  have hnk : n = k := iso_implies_dim_eq hd hM hN e he
  subst hnk
  obtain ⟨hWpos, hW2r, _⟩ := r_ineqs (n := n) hd
  let r := 2 * (n + 1) ^ d + 5
  let W := r + 2 * n
  let g : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => e x - e 0
  have hg (x y) : wt M (x - y) = wt N (g x - g y) := by
    dsimp [g]; rw [sub_sub_sub_cancel_right]; exact he x y
  have hunit (x y) (hxy : wt M (x - y) = W) : ∃ i : Fin n, g x - g y = evec i := by
    have hw : wt N (g x - g y) = W := (hg x y).symm.trans hxy
    have hlo : r * hwt (g x - g y) ≤ wt N (g x - g y) := (hN.2.1 (g x - g y)).1
    have hh1 : hwt (g x - g y) = 1 := by
      have hge1 : 1 ≤ hwt (g x - g y) := by
        by_contra h0
        have : hwt (g x - g y) = 0 := by omega
        have hz := (hwt_eq_zero_iff _).mp this
        rw [hz, wt_zero] at hw
        omega
      have hle1 : hwt (g x - g y) ≤ 1 := by
        by_contra h2
        have hmul : 2 * r ≤ r * hwt (g x - g y) := by nlinarith
        omega
      omega
    exact eq_evec_of_hwt_eq_one hh1
  have hπ_ex (i : Fin n) : ∃ j : Fin n, g (evec i) = evec j := by
    have := hunit (evec i) 0 (by rw [sub_zero]; exact hM.2.2 i)
    simpa [g] using this
  let πf : Fin n → Fin n := fun i => Classical.choose (hπ_ex i)
  have hπf (i : Fin n) : g (evec i) = evec (πf i) := Classical.choose_spec (hπ_ex i)
  have hπ_inj : Function.Injective πf := by
    intro i j hij
    have : g (evec i) = g (evec j) := by rw [hπf i, hπf j, hij]
    have : e (evec i) = e (evec j) := sub_left_inj.mp this
    exact evec_injective (e.injective this)
  let π : Fin n ≃ Fin n := Equiv.ofBijective πf (Finite.injective_iff_bijective.mp hπ_inj)
  refine ⟨rfl, π, fun i j hij => ?_⟩
  have hzi : ∃ u, g (evec i + evec j) - g (evec i) = evec u := by
    apply hunit
    have : evec i + evec j - evec i = evec j := by
      funext t; simp
    rw [this]
    exact hM.2.2 j
  have hzj : ∃ v, g (evec i + evec j) - g (evec j) = evec v := by
    apply hunit
    have : evec i + evec j - evec j = evec i := by
      funext t; simp
    rw [this]
    exact hM.2.2 i
  have hπ_eq (a : Fin n) : g (evec a) = evec (π a) := hπf a
  have hgz : g (evec i + evec j) = evec (π i) + evec (π j) := by
    have hne_g : g (evec i) ≠ g (evec j) := by
      intro h; exact hij (π.injective (evec_injective (by rwa [← hπ_eq i, ← hπ_eq j])))
    have hz_ne : g (evec i + evec j) ≠ 0 := by
      intro h
      have hg0 : g 0 = 0 := by simp [g]
      have : e (evec i + evec j) = e 0 := sub_left_inj.mp (h.trans hg0.symm)
      have h0 : evec i + evec j = 0 := e.injective this
      have := congrFun h0 i
      simp [evec, hij] at this
    have := evec_add_eq_of_unit_diffs ⟨π i, hπ_eq i⟩ ⟨π j, hπ_eq j⟩ hne_g hz_ne hzi hzj
    rwa [hπ_eq i, hπ_eq j] at this
  have hweq : wt M (evec i + evec j) = wt N (evec (π i) + evec (π j)) := by
    have := hg (evec i + evec j) 0
    have hg0 : g 0 = 0 := by simp [g]
    rw [sub_zero, hg0, sub_zero, hgz] at this
    exact this
  have hM_e (a : Fin n) : wt M (evec a) = W := hM.2.2 a
  have hN_e (a : Fin n) : wt N (evec a) = W := hN.2.2 a
  have h1 := wt_evec_add M hij
  have h2 := wt_evec_add N (π.injective.ne hij)
  rw [hM_e i, hM_e j] at h1
  rw [hN_e (π i), hN_e (π j)] at h2
  omega

private lemma coOcc_approx_implies_localMap {d n m k l : ℕ} {M : Fin n → Fin m → Bool}
    {N : Fin k → Fin l → Bool} (hd : 2 ≤ d)
    (hM : goodMat d n m M) (hN : goodMat d k l N)
    (hnk : n = k) (π : Fin n ≃ Fin k)
    (hπ : ∀ i j : Fin n, i ≠ j →
      coOcc M i j ≤ coOcc N (π i) (π j) + 1 ∧
      coOcc N (π i) (π j) ≤ coOcc M i j + 1) :
    let W := 2 * (n + 1) ^ d + 5 + 2 * n
    n = k ∧ ∃ f : (Fin n → ZMod 2) → (Fin k → ZMod 2),
      ∀ x y, wt M (x - y) ≤ 2 * W →
        wt M (x - y) ≤ wt N (f x - f y) + 3 ∧
        wt N (f x - f y) ≤ wt M (x - y) + 3 := by
  subst hnk
  obtain ⟨_, _, h2W3r⟩ := r_ineqs (n := n) hd
  let r := 2 * (n + 1) ^ d + 5
  let W := r + 2 * n
  let f : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x => x ∘ π.symm
  refine ⟨rfl, f, fun x y hxy => ?_⟩
  have hsub : f x - f y = (x - y) ∘ π.symm := rfl
  have hf_evec (i : Fin n) : evec i ∘ π.symm = evec (π i) := by
    funext t
    simp only [Function.comp_apply, evec]
    by_cases h : π.symm t = i
    · have ht : t = π i := by rw [← h, Equiv.apply_symm_apply]
      simp [ht]
    · have ht : t ≠ π i := fun h' => h (by rw [h', Equiv.symm_apply_apply])
      simp [h, ht]
  have hle2 : hwt (x - y) ≤ 2 := by
    by_contra h3
    have hlow : r * hwt (x - y) ≤ wt M (x - y) := (hM.2.1 (x - y)).1
    have hmul : 3 * r ≤ r * hwt (x - y) := by nlinarith
    omega
  have hwt_cases : hwt (x - y) = 0 ∨ hwt (x - y) = 1 ∨ hwt (x - y) = 2 := by omega
  have hM_e (i : Fin n) : wt M (evec i) = W := hM.2.2 i
  have hN_e (i : Fin n) : wt N (evec i) = W := hN.2.2 i
  rw [hsub]
  rcases hwt_cases with h0 | h1 | h2
  · have hz := (hwt_eq_zero_iff _).mp h0
    simp [hz, wt_zero]
  · obtain ⟨i, hi⟩ := eq_evec_of_hwt_eq_one h1
    rw [hi, hf_evec i, hM_e i, hN_e (π i)]
    omega
  · obtain ⟨i, j, hij, hij_eq⟩ := eq_evec_add_of_hwt_eq_two h2
    have hcomp : (evec i + evec j) ∘ π.symm = evec (π i) + evec (π j) := by
      funext t
      change evec i (π.symm t) + evec j (π.symm t) = evec (π i) t + evec (π j) t
      rw [← Function.comp_apply (f := evec i), ← Function.comp_apply (f := evec j),
        hf_evec i, hf_evec j]
    rw [hij_eq, hcomp]
    have h1 := wt_evec_add M hij
    have h2 := wt_evec_add N (π.injective.ne hij)
    rw [hM_e i, hM_e j] at h1
    rw [hN_e (π i), hN_e (π j)] at h2
    have ⟨ha, hb⟩ := hπ i j hij
    omega

/-- Pure combinatorial core of `R3.H2` for pairs of equal vertex count `n`:
distinguish exact isomorphism of pairwise co-occurrence matrices from absence
of any `±1`-approximate isomorphism, with no `ZMod 2`, `weight`, or `localMap`. -/
def H1 : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∃ f : Rect × Rect → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime pair encodeBool f) ∧
    ∀ (n m l : ℕ) (M : Fin n → Fin m → Bool) (N : Fin n → Fin l → Bool),
      goodMat d n m M → goodMat d n l N →
        ((∃ π : Fin n ≃ Fin n,
            ∀ i j : Fin n, i ≠ j → coOcc M i j = coOcc N (π i) (π j)) →
          f (⟨n, m, M⟩, ⟨n, l, N⟩) = true) ∧
        (f (⟨n, m, M⟩, ⟨n, l, N⟩) = true →
          ∃ π : Fin n ≃ Fin n,
            ∀ i j : Fin n, i ≠ j →
              coOcc M i j ≤ coOcc N (π i) (π j) + 1 ∧
              coOcc N (π i) (π j) ≤ coOcc M i j + 1)

/-- Elementary TM2 guard: given a polynomial-time Boolean predicate on pairs of
matrices, check that the two row counts match before running it. -/
def H2 : Prop :=
  ∀ f : Rect × Rect → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime pair encodeBool f) →
    ∃ g : Rect × Rect → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime pair encodeBool g) ∧
      ∀ p, g p = (decide (p.1.1 = p.2.1) && f p)

theorem main : H1 → H2 → OMA.R_wpc_graph_isomorphism_in_p_R3.H2 := by
  intro ⟨d, hd, f, hTM, hf⟩ hguard
  obtain ⟨g, hTMg, hg⟩ := hguard f hTM
  refine ⟨d, hd, g, hTMg, fun n m k l M N hM hN => ?_⟩
  constructor
  · rintro ⟨e, he⟩
    have ⟨hnk, π, hπ⟩ := iso_implies_coOcc_equiv hd hM hN e he
    subst hnk
    rw [hg]
    simp [(hf n m l M N hM hN).1 ⟨π, hπ⟩]
  · intro htrue
    rw [hg, Bool.and_eq_true, decide_eq_true_eq] at htrue
    obtain ⟨hnk, hft⟩ := htrue
    change n = k at hnk
    subst hnk
    obtain ⟨π, hπ⟩ := (hf n m l M N hM hN).2 hft
    exact coOcc_approx_implies_localMap hd hM hN rfl π hπ

end OMA.R_wpc_graph_isomorphism_in_p_R3_H2_R1
