import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

private def opposite (d : AffineType) (i : Fin (d.rank + 1)) : Fin (d.rank + 1) :=
  Fin.ofNat (d.rank + 1) (match d with
    | .A k => k + 2 - i.val
    | .D k => if k % 2 = 1 ∧ i.val = k + 3 then k + 4
              else if k % 2 = 1 ∧ i.val = k + 4 then k + 3 else i.val
    | .E6 => if i.val = 1 then 6 else if i.val = 6 then 1
              else if i.val = 3 then 5 else if i.val = 5 then 3 else i.val
    | _ => i.val)

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def wordAction (d : AffineType) (w : List (Node d)) (v : Point d) : Point d :=
  w.foldr (reflect d) v

private def realizes {X : Type} (d : AffineType) (scale : ℤ) (projection : X → Point d) :
    Submonoid (Equiv.Perm X) where
  carrier := {p | ∃ w : List (Node d), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ (x : X) (v : Point d),
    (∀ i, i.val ≠ 0 → scale * v i = projection x i) →
    ∀ i, i.val ≠ 0 → scale * wordAction d w v i = projection (p x) i}
  one_mem' := ⟨[], by simp, fun _ _ h _ hi => h _ hi⟩
  mul_mem' := by
    rintro p q ⟨u, huf, hu⟩ ⟨w, hwf, hw⟩
    refine ⟨u ++ w, ?_, fun x v h i hi => ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact huf s hs
      · exact hwf s hs
    · simpa only [wordAction, List.foldr_append, Equiv.Perm.mul_apply] using
        hu (q x) (wordAction d w v) (hw x v h) i hi

private def permute {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n → ℤ) where
  toFun p :=
    { toFun := fun x i => x (p.symm i)
      invFun := fun x i => x (p i)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem realizes_swaps (d : AffineType) {n : ℕ} (scale : ℤ)
    (projection : (Fin (n + 1) → ℤ) → Point d)
    (hs : ∀ j : Fin n,
      permute (Equiv.swap j.castSucc j.succ) ∈ realizes d scale projection)
    (p : Equiv.Perm (Fin (n + 1))) : permute p ∈ realizes d scale projection := by
  have he : Submonoid.closure (Set.range fun j : Fin n => Equiv.swap j.castSucc j.succ) ≤
      (realizes d scale projection).comap permute := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hs j
  apply he
  rw [Equiv.Perm.mclosure_swap_castSucc_succ]
  trivial

private def entry {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  x (Fin.ofNat (n + 1) i)

private def difference {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  entry x i - entry x (i - 1)

private def adjacentCoeff (s i : ℕ) : ℤ :=
  if s = i then 2 else if s + 1 = i ∨ i + 1 = s then -1 else 0

private theorem entry_swap {n : ℕ} (x : Fin (n + 1) → ℤ) (j : Fin n)
    (i : ℕ) (hi : i ≤ n) :
    entry (permute (Equiv.swap j.castSucc j.succ) x) i =
      if i = j.val then entry x (j.val + 1)
      else if i = j.val + 1 then entry x j.val else entry x i := by
  classical
  have hj : j.val < n := j.isLt
  have hmod : i % (n + 1) = i := Nat.mod_eq_of_lt (by omega)
  have hjmod : j.val % (n + 1) = j.val := Nat.mod_eq_of_lt (by omega)
  have hsmod : (j.val + 1) % (n + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
  have hsymm := Equiv.symm_swap j.castSucc j.succ
  change x ((Equiv.swap j.castSucc j.succ).symm (Fin.ofNat _ i)) = _
  rw [hsymm, Equiv.swap_apply_def]
  have hc : j.castSucc = Fin.ofNat (n + 1) j.val := Fin.ext (by simp [Fin.ofNat, hjmod])
  have hs : j.succ = Fin.ofNat (n + 1) (j.val + 1) := Fin.ext (by simp [Fin.ofNat, hsmod])
  rw [hc, hs]
  simp only [entry, Fin.ext_iff, Fin.ofNat, hmod, hjmod, hsmod]
  split_ifs <;> rfl

private theorem difference_swap {n : ℕ} (x : Fin (n + 1) → ℤ) (j : Fin n)
    (i : ℕ) (hi : i ≤ n) (hi0 : i ≠ 0) :
    difference (permute (Equiv.swap j.castSucc j.succ) x) i =
      difference x i - adjacentCoeff (j.val + 1) i * difference x (j.val + 1) := by
  have hj := j.isLt
  unfold difference adjacentCoeff
  rw [entry_swap _ _ _ hi, entry_swap _ _ _ (by omega)]
  by_cases h : i = j.val + 1
  · subst i
    simp
    ring
  · by_cases hnext : i = j.val + 2
    · subst i
      simp
    · by_cases hprev : i = j.val
      · subst i
        simp [show j.val - 1 ≠ j.val by omega, show j.val - 1 ≠ j.val + 1 by omega]
      · have h1 : i - 1 ≠ j.val := by omega
        have h2 : i - 1 ≠ j.val + 1 := by omega
        have h3 : j.val + 1 + 1 ≠ i := by omega
        simp [h, hprev, h1, h2, h3, Ne.symm h]

private def cumulative {n : ℕ} (b : ℕ → ℤ) (c : ℤ) : Fin (n + 1) → ℤ :=
  fun j => c + ∑ a ∈ Finset.range j.val, b (a + 1)

private theorem difference_cumulative {n : ℕ} (b : ℕ → ℤ) (c : ℤ)
    (i : ℕ) (hi : i ≤ n) (hi0 : i ≠ 0) :
    difference (cumulative b c : Fin (n + 1) → ℤ) i = b i := by
  have hm : i % (n + 1) = i := Nat.mod_eq_of_lt (by omega)
  have hm' : (i - 1) % (n + 1) = i - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [difference, entry, cumulative, Fin.ofNat, hm, hm']
  conv_lhs =>
    arg 1
    arg 2
    rw [show i = (i - 1) + 1 by omega, Finset.sum_range_succ]
  rw [show i - 1 + 1 = i by omega]
  ring

private theorem cartan_A (k : ℕ) (s i : Node (.A (k + 1)))
    (hs : s.val ≠ 0) (hi : i.val ≠ 0) :
    cartan (.A (k + 1)) s i = adjacentCoeff s.val i.val := by
  by_cases he : s = i
  · subst i
    simp [cartan, AffineType.exponent, adjacentCoeff]
  have hv : s.val ≠ i.val := fun h => he (Fin.ext h)
  have hmin : min s.val i.val ≠ 0 := by omega
  simp only [cartan, AffineType.exponent, if_neg he, AffineType.edgeLabel, hmin, false_and,
    or_false, adjacentCoeff, if_neg hv]
  have hh : max s.val i.val = min s.val i.val + 1 ↔
      s.val + 1 = i.val ∨ i.val + 1 = s.val := by omega
  by_cases ha : s.val + 1 = i.val ∨ i.val + 1 = s.val
  · simp [ha, hh.mpr ha]
  · have hn : max s.val i.val ≠ min s.val i.val + 1 := fun hb => ha (hh.mp hb)
    simp [ha, hn]

private theorem opposition_A (k : ℕ) :
    ∃ w : List (Node (.A (k + 1))), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction (.A (k + 1)) w v i = -v (opposite (.A (k + 1)) i) := by
  let d := AffineType.A (k + 1)
  let P : (Fin ((k + 2) + 1) → ℤ) → Point d := fun x i => difference x i.val
  have hw := realizes_swaps d 1 P (p := Fin.revPerm) (by
    intro j
    change ∃ w, _
    have hs : (j.succ).val ≠ 0 := by simp
    refine ⟨[j.succ], fun j hj => (List.mem_singleton.mp hj).symm ▸ hs, ?_⟩
    intro x v hx i hi
    simp only [one_mul] at hx
    change 1 * reflect d j.succ v i = _
    rw [one_mul]
    unfold reflect
    rw [hx i hi, hx j.succ hs, cartan_A k j.succ i hs hi]
    exact (difference_swap x j i.val (Nat.le_of_lt_succ i.isLt) hi).symm)
  obtain ⟨w, hfinite, hw⟩ := hw
  refine ⟨w, hfinite, fun v i hi => ?_⟩
  let x : Fin ((k + 2) + 1) → ℤ :=
    cumulative (fun j => v (Fin.ofNat (k + 3) j)) 0
  have hx (j : Node d) (hj : j.val ≠ 0) : v j = P x j := by
    have hju : j.val ≤ k + 2 := Nat.le_of_lt_succ j.isLt
    have he := difference_cumulative (fun t => v (Fin.ofNat (k + 3) t)) 0 j.val hju hj
    calc
      v j = v (Fin.ofNat (k + 3) j.val) :=
        congrArg v (Fin.ext (Nat.mod_eq_of_lt j.isLt).symm)
      _ = P x j := he.symm
  have hh := hw x v (by simpa only [one_mul] using hx) i hi
  rw [one_mul] at hh
  rw [hh]
  change difference (permute Fin.revPerm x) i.val = _
  have his : i.val < k + 3 := i.isLt
  have hprev : i.val - 1 < k + 3 := by omega
  have hop : opposite d i = Fin.ofNat (k + 3) (k + 3 - i.val) := rfl
  have hob : (opposite d i).val = k + 3 - i.val := by
    rw [hop]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hx _ (show (opposite d i).val ≠ 0 by omega)]
  change difference (permute Fin.revPerm x) i.val = -difference x (opposite d i).val
  unfold difference entry
  change x (Fin.revPerm.symm (Fin.ofNat (k + 3) i.val)) -
      x (Fin.revPerm.symm (Fin.ofNat (k + 3) (i.val - 1))) =
    -(x (Fin.ofNat (k + 3) (opposite d i).val) -
      x (Fin.ofNat (k + 3) ((opposite d i).val - 1)))
  rw [Fin.revPerm_symm]
  have h₁ : Fin.revPerm (Fin.ofNat (k + 3) i.val) =
      Fin.ofNat (k + 3) ((opposite d i).val - 1) := by
    apply Fin.ext
    change k + 3 - ((Fin.ofNat (k + 3) _).val + 1) = _
    simp only [Fin.ofNat]
    rw [Nat.mod_eq_of_lt his, Nat.mod_eq_of_lt (show (opposite d i).val - 1 < k + 3 by omega)]
    omega
  have h₂ : Fin.revPerm (Fin.ofNat (k + 3) (i.val - 1)) =
      Fin.ofNat (k + 3) (opposite d i).val := by
    apply Fin.ext
    change k + 3 - ((Fin.ofNat (k + 3) _).val + 1) = _
    simp only [Fin.ofNat]
    rw [Nat.mod_eq_of_lt hprev, Nat.mod_eq_of_lt (show (opposite d i).val < k + 3 by omega)]
    omega
  rw [h₁, h₂]
  ring
private def flip {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Fin n → ℤ) where
  toFun x i := if i ∈ S then -x i else x i
  invFun x i := if i ∈ S then -x i else x i
  left_inv x := by funext i; dsimp; split_ifs <;> simp_all
  right_inv x := by funext i; dsimp; split_ifs <;> simp_all

private theorem flip_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℤ) (i : Fin n) :
    flip S x i = if i ∈ S then -x i else x i := rfl

private theorem permute_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → ℤ) (i : Fin n) :
    permute p x i = x (p.symm i) := rfl

private theorem flip_insert {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    flip (insert i S) = flip {i} * flip S := by
  ext x j : 2
  simp only [Equiv.Perm.mul_apply, flip_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [h]

private theorem flip_conj {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permute p * flip S * permute p⁻¹ = flip (S.map p.toEmbedding) := by
  ext x j : 2
  simp only [Equiv.Perm.mul_apply, permute_apply, flip_apply, Equiv.Perm.inv_def,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  have h : j ∈ S.map p.toEmbedding ↔ p.symm j ∈ S := by
    simp [Finset.mem_map, ← p.eq_symm_apply]
  simp [h]

private theorem flip_all {n : ℕ} (P : Submonoid (Equiv.Perm (Fin n → ℤ)))
    (hp : ∀ p, permute p ∈ P) (j : Fin n) (hj : flip {j} ∈ P) :
    flip Finset.univ ∈ P := by
  have hs (i : Fin n) : flip {i} ∈ P := by
    have hm := mul_mem (mul_mem (hp (Equiv.swap j i)) hj) (hp (Equiv.swap j i)⁻¹)
    rw [flip_conj, Finset.map_singleton, Equiv.toEmbedding_apply, Equiv.swap_apply_left] at hm
    exact hm
  have hall (S : Finset (Fin n)) : flip S ∈ P := by
    induction S using Finset.induction_on with
    | empty =>
        have he : flip (∅ : Finset (Fin n)) = 1 := by
          ext x i : 2
          simp [flip_apply]
        simpa [he] using (one_mem P)
    | insert i S hi ih =>
      rw [flip_insert hi]
      exact mul_mem (hs i) ih
  exact hall Finset.univ

private def BCorC (isB : Bool) (k : ℕ) : AffineType := if isB then .B k else .C k
private def scaleBC (isB : Bool) : ℤ := if isB then 1 else 2

private def projBC {n : ℕ} (isB : Bool) (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  if i = n + 1 then -scaleBC isB * entry x n else difference x i

set_option maxHeartbeats 800000 in
private theorem cartan_BC_swap (isB : Bool) (k : ℕ)
    (s i : Node (BCorC isB k)) (hs : s.val ≠ 0) (hsU : s.val < (BCorC isB k).rank)
    (hi : i.val ≠ 0) :
    cartan (BCorC isB k) s i =
      if i.val = (BCorC isB k).rank then
        (if s.val + 1 = i.val then -scaleBC isB else 0)
      else adjacentCoeff s.val i.val := by
  by_cases h : s = i
  · subst i
    have hh : s.val ≠ (BCorC isB k).rank := Nat.ne_of_lt hsU
    have hc : cartan (BCorC isB k) s s = 2 := by simp [cartan, AffineType.exponent]
    simp [hc, hh, adjacentCoeff]
  have hne : s.val ≠ i.val := fun hval => h (Fin.ext hval)
  have hs0 : 0 < s.val := Nat.pos_of_ne_zero hs
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero hi
  have hmin : min s.val i.val ≠ 0 := by omega
  have hadj : max s.val i.val = min s.val i.val + 1 ↔
      s.val + 1 = i.val ∨ i.val + 1 = s.val := by omega
  cases isB <;>
    simp [BCorC, AffineType.rank] at *
  all_goals
    simp only [cartan, AffineType.exponent, if_neg h, AffineType.edgeLabel, hmin, false_and,
      or_false, adjacentCoeff, if_neg hne, scaleBC, Bool.false_eq_true, ↓reduceIte,
      isShort, decide_eq_true_eq]
    split_ifs <;> simp_all [BCorC, AffineType.rank, Fin.val_zero] <;> omega

private theorem cartan_BC_last (isB : Bool) (k : ℕ)
    (s i : Node (BCorC isB k)) (hs : s.val = (BCorC isB k).rank) (hi : i.val ≠ 0) :
    cartan (BCorC isB k) s i =
      if i.val = s.val then 2 else if i.val + 1 = s.val then
        (if isB then -2 else -1) else 0 := by
  have hiU : i.val ≤ (BCorC isB k).rank := Nat.le_of_lt_succ i.isLt
  by_cases h : s = i
  · subst i
    simp [cartan, AffineType.exponent]
  have hne : i.val ≠ s.val := fun hval => h (Fin.ext hval.symm)
  have hle : i.val ≤ s.val := by omega
  cases isB <;>
    simp [BCorC, AffineType.rank] at *
  all_goals
    simp only [cartan, AffineType.exponent, if_neg h, AffineType.edgeLabel, min_eq_right hle,
      max_eq_left hle, if_neg hne, isShort, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp_all [BCorC, AffineType.rank, Fin.val_zero] <;> omega

private theorem entry_flip_last {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) (hi : i ≤ n) :
    entry (flip {Fin.last n} x) i = if i = n then -entry x i else entry x i := by
  simp [entry, flip_apply, Fin.ext_iff, Fin.ofNat, Nat.mod_eq_of_lt (show i < n+1 by omega)]

private theorem opposition_BC (isB : Bool) (k : ℕ) :
    let d := BCorC isB k
    ∃ w : List (Node d), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction d w v i = -v (opposite d i) := by
  let d := BCorC isB k
  let n := d.rank - 1
  have hn : n + 1 = d.rank := by
    cases isB <;> simp [n, d, BCorC, AffineType.rank]
  let P : (Fin (n + 1) → ℤ) → Point d := fun x i => projBC isB x i.val
  let R := realizes d 2 P
  have hp (p : Equiv.Perm (Fin (n + 1))) : permute p ∈ R := by
    apply realizes_swaps
    intro j
    have hj := j.isLt
    let s : Node d := ⟨j.val + 1, by omega⟩
    have hs : s.val ≠ 0 := by simp [s]
    have hsU : s.val < d.rank := by dsimp [s]; omega
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    change 2 * reflect d s v i = _
    have hx' : 2 * v s = difference x (j.val + 1) := by
      simpa [P, projBC, s, show j.val ≠ n by omega] using hx s hs
    rw [reflect, mul_sub, mul_left_comm, hx']
    rw [cartan_BC_swap isB k s i hs hsU hi]
    have hiv : i.val = (BCorC isB k).rank ↔ i.val = n+1 := by change i.val = d.rank ↔ _; omega
    simp only [hiv]
    by_cases hlast : i.val = n + 1
    · rw [if_pos hlast, hx i hi]
      simp only [P, projBC, if_pos hlast]
      rw [entry_swap _ j n (by omega)]
      change _ = -scaleBC isB * (if n = j.val then _ else _)
      rw [if_neg (show n ≠ j.val by omega)]
      change -scaleBC isB * entry x n -
        (if j.val + 1 + 1 = i.val then -scaleBC isB else 0) *
          difference x (j.val + 1) = _
      by_cases hjn : n = j.val + 1
      · rw [if_pos hjn, if_pos (show j.val + 1 + 1 = i.val by omega)]
        unfold difference
        rw [Nat.add_sub_cancel]
        have he : entry x n = entry x (j.val + 1) := congrArg (entry x) hjn
        rw [he]
        ring
      · rw [if_neg hjn, if_neg (show j.val + 1 + 1 ≠ i.val by omega)]
        ring
    · have hiU : i.val ≤ n := by have := i.isLt; omega
      rw [if_neg hlast, hx i hi]
      simp only [P, projBC, if_neg hlast]
      exact (difference_swap x j i.val hiU hi).symm
  have hflip : flip {Fin.last n} ∈ R := by
    let s : Node d := ⟨n+1, by omega⟩
    have hs : s.val ≠ 0 := by simp [s]
    have hsr : s.val = d.rank := hn
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    change 2 * reflect d s v i = _
    have hiU : i.val ≤ n+1 := by have := i.isLt; omega
    have hx' : 2 * v s = -scaleBC isB * entry x n := by
      simpa [P, projBC, s] using hx s hs
    rw [reflect, mul_sub, mul_left_comm, hx', hx i hi, cartan_BC_last isB k s i hsr hi]
    by_cases hlast : i.val = n+1
    · simp [P, projBC, s, hlast, entry_flip_last]
      ring
    · have hiU' : i.val ≤ n := by omega
      simp only [P, projBC, if_neg hlast, s]
      unfold difference
      rw [entry_flip_last _ _ hiU', entry_flip_last _ _ (by omega)]
      have hn' : i.val - 1 ≠ n := by omega
      rw [if_neg hn']
      by_cases hnear : i.val = n
      · rw [if_pos hnear, if_pos (show i.val + 1 = n + 1 by omega)]
        cases isB <;> norm_num [scaleBC] <;> rw [hnear] <;> ring
      · rw [if_neg hnear, if_neg (show i.val + 1 ≠ n + 1 by omega)]
        ring
  obtain ⟨w, hfinite, hw⟩ := flip_all R hp (Fin.last n) hflip
  refine ⟨w, hfinite, fun v i hi => ?_⟩
  let b (j : ℕ) := 2 * v (Fin.ofNat (d.rank + 1) j)
  let e : ℤ := -(if isB then 2 else 1) * v (Fin.last d.rank)
  let x : Fin (n + 1) → ℤ := cumulative b (e - ∑ a ∈ Finset.range n, b (a+1))
  have hx (j : Node d) (hj : j.val ≠ 0) : 2 * v j = P x j := by
    change _ = projBC isB x j.val
    by_cases hlast : j.val = n+1
    · rw [projBC, if_pos hlast]
      have he : entry x n = e := by
        simp [entry, cumulative, x, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      have hje : j = Fin.last d.rank := Fin.ext (hlast.trans hn)
      rw [he, hje]
      cases isB <;> simp [scaleBC, e]
    · have hjU : j.val ≤ n := by have := j.isLt; omega
      rw [projBC, if_neg hlast]
      dsimp [x]
      rw [difference_cumulative _ _ _ hjU hj]
      have he : Fin.ofNat (d.rank + 1) j.val = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      change 2 * v j = 2 * v (Fin.ofNat (d.rank + 1) j.val)
      rw [he]
  have he := hw x v hx i hi
  have hP : P (flip Finset.univ x) i = -P x i := by
    simp only [P, projBC, difference, entry, flip_apply, Finset.mem_univ, if_true]
    split_ifs <;> ring
  rw [hP, ← hx i hi] at he
  have hopen : opposite d i = i := by
    cases isB <;> exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hopen]
  change wordAction d w v i = -v i
  omega
private theorem flip_union {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    flip (S ∪ T) = flip S * flip T := by
  ext x i : 2
  simp only [Equiv.Perm.mul_apply, flip_apply, Finset.mem_union]
  by_cases hs : i ∈ S
  · have ht : i ∉ T := fun ht => Finset.disjoint_left.mp h hs ht
    simp [hs, ht]
  · simp [hs]

private theorem flip_even {n : ℕ} (P : Submonoid (Equiv.Perm (Fin n → ℤ)))
    (hp : ∀ p, permute p ∈ P) {a b : Fin n} (hab : a ≠ b) (hbase : flip {a,b} ∈ P)
    (S : Finset (Fin n)) (hS : Even S.card) : flip S ∈ P := by
  have hpair (i j : Fin n) (hij : i ≠ j) : flip {i,j} ∈ P := by
    let q := Equiv.swap a i
    let p := Equiv.swap (q b) j * q
    have hqa : q a = i := Equiv.swap_apply_left _ _
    have hqb : q b ≠ i := fun he => hab (q.injective (hqa.trans he.symm))
    have hpa : p a = i := by
      change Equiv.swap (q b) j (q a) = i
      rw [hqa, Equiv.swap_apply_of_ne_of_ne hqb.symm hij]
    have hpb : p b = j := Equiv.swap_apply_left _ _
    have hm := mul_mem (mul_mem (hp p) hbase) (hp p⁻¹)
    rw [flip_conj, Finset.map_insert, Finset.map_singleton,
      Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, hpa, hpb] at hm
    exact hm
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hempty : S = ∅
  · subst S
    have he : flip (∅ : Finset (Fin n)) = 1 := by
      ext x i : 2
      simp [flip_apply]
    simpa [he] using one_mem P
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hcard : 1 < S.card := by
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      obtain ⟨m, hm⟩ := hS
      omega
    have hne : (S.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hi]
      omega)
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    let T := (S.erase i).erase j
    have ht : T ⊂ S := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
    have hT : Even T.card := by
      dsimp [T]
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]
      obtain ⟨m, hm⟩ := hS
      exact ⟨m-1, by omega⟩
    have hd : Disjoint ({i,j} : Finset (Fin n)) T := by
      simp [T, Finset.disjoint_left, Finset.mem_erase]
    have he : ({i,j} : Finset (Fin n)) ∪ T = S := by
      ext x
      simp [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxi : x = i
      · subst x
        simp [hi]
      · by_cases hxj : x = j
        · subst x
          simp [hjS]
        · simp [hxi, hxj]
    rw [← he, flip_union hd]
    exact mul_mem (hpair i j hji.symm) (ih T ht hT)

private def projD {n : ℕ} (x : Fin (n + 1) → ℤ) (i : ℕ) : ℤ :=
  if i = n + 1 then -(entry x n + entry x (n - 1)) else difference x i

private theorem cartan_D_swap (k : ℕ) (s i : Node (.D k)) (hs : s.val ≠ 0)
    (hsU : s.val < k+4) (hi : i.val ≠ 0) :
    cartan (.D k) s i =
      if i.val = k+4 then (if s.val = k+2 then -1 else 0)
      else adjacentCoeff s.val i.val := by
  by_cases he : s = i
  · subst i
    simp [cartan, AffineType.exponent, adjacentCoeff, Nat.ne_of_lt hsU]
  · have hv : s.val ≠ i.val := fun h => he (Fin.ext h)
    have hmin : min s.val i.val ≠ 0 := by omega
    have hiU : i.val ≤ k+4 := Nat.le_of_lt_succ i.isLt
    simp only [cartan, AffineType.exponent, if_neg he, AffineType.edgeLabel, hmin,
      false_and, false_or, adjacentCoeff, if_neg hv]
    split_ifs <;> first | rfl | omega

private theorem cartan_D_last (k : ℕ) (s i : Node (.D k)) (hs : s.val = k+4)
    (hi : i.val ≠ 0) :
    cartan (.D k) s i =
      if i.val = k+4 then 2 else if i.val = k+2 then -1 else 0 := by
  by_cases h : s = i
  · subst i
    simp [cartan, AffineType.exponent, hs]
  · have hiU : i.val ≤ k+4 := Nat.le_of_lt_succ i.isLt
    have hle : i.val ≤ s.val := by omega
    have hne : i.val ≠ k+4 := fun hh => h (Fin.ext (hs.trans hh.symm))
    have hm : min s.val i.val = i.val := min_eq_right hle
    have hx : max s.val i.val = s.val := max_eq_left hle
    have hm' : min (k + 4) i.val = i.val := min_eq_right hiU
    simp [cartan, AffineType.exponent, h, AffineType.edgeLabel, hi, hs, hne, hiU]
    split_ifs <;> rfl

private theorem entry_flip_pair {n : ℕ} (hn : n ≠ 0) (x : Fin (n + 1) → ℤ)
    (j : Fin n) (hj : j.val + 1 = n) (i : ℕ) (hi : i ≤ n) :
    entry (flip {j.castSucc, j.succ} x) i =
      if i = n - 1 ∨ i = n then -entry x i else entry x i := by
  simp [entry, flip_apply, Fin.ext_iff, Fin.ofNat,
    Nat.mod_eq_of_lt (show i < n+1 by omega), show n-1 = j.val by omega, hj]

private theorem opposition_D (k : ℕ) :
    ∃ w : List (Node (.D k)), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction (.D k) w v i = -v (opposite (.D k) i) := by
  let d := AffineType.D k
  let n := k+3
  let P : (Fin (n + 1) → ℤ) → Point d := fun x i => projD x i.val
  let R := realizes d 2 P
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hp (p : Equiv.Perm (Fin (n + 1))) : permute p ∈ R := by
    apply realizes_swaps
    intro j
    have hj := j.isLt
    let s : Node d := ⟨j.val + 1, by simpa [d, AffineType.rank] using
      (show j.val + 1 < k+4+1 by dsimp [n] at hj; omega)⟩
    have hs : s.val ≠ 0 := by simp [s]
    have hsU : s.val < k+4 := by dsimp [s, n] at *; omega
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    change 2 * reflect d s v i = _
    have hx' : 2 * v s = difference x (j.val + 1) := by
      simpa [P, projD, s, show j.val ≠ n by omega] using hx s hs
    rw [reflect, mul_sub, mul_left_comm, hx', hx i hi, cartan_D_swap k s i hs hsU hi]
    by_cases hlast : i.val = n + 1
    · have he : i.val = k+4 := hlast
      rw [if_pos he]
      simp only [P, projD, if_pos hlast]
      rw [entry_swap _ j n (by omega), entry_swap _ j (n-1) (by omega)]
      change - (entry x n + entry x (n-1)) -
        (if j.val + 1 = k+2 then -1 else 0) * difference x (j.val + 1) = _
      by_cases hn1 : j.val + 1 = n
      · have hje : n-1 = j.val := by omega
        simp only [if_neg (show n ≠ k+2 by dsimp [n]; omega),
          if_neg (show n ≠ j.val by omega), if_pos hn1.symm, if_pos hje, hn1, if_true]
        have hef : entry x (n-1) = entry x j.val := congrArg (entry x) hje
        rw [hef]
        ring
      · by_cases hn2 : j.val + 2 = n
        · have hje : n-1 = j.val+1 := by omega
          simp only [if_pos (show j.val+1 = k+2 by dsimp [n] at hn2; omega),
            if_neg (show n ≠ j.val by omega), if_neg (Ne.symm hn1), if_neg (show n-1 ≠ j.val by omega),
            if_pos hje, difference, Nat.add_sub_cancel]
          have hef : entry x (n-1) = entry x (j.val+1) := congrArg (entry x) hje
          rw [hef]
          ring
        · have ha : j.val + 1 ≠ k+2 := by dsimp [n] at hn2; omega
          simp only [if_neg ha, if_neg (show n ≠ j.val by omega), if_neg (Ne.symm hn1),
            if_neg (show n-1 ≠ j.val by omega), if_neg (show n-1 ≠ j.val+1 by omega)]
          ring
    · have hiU : i.val ≤ n := by have := i.isLt; change i.val < k+4+1 at this; omega
      rw [if_neg (show i.val ≠ k+4 from hlast)]
      simp only [P, projD, if_neg hlast]
      exact (difference_swap x j i.val hiU hi).symm
  let j : Fin n := ⟨n-1, by omega⟩
  have hj : j.val + 1 = n := by dsimp [j]; omega
  let pair : Finset (Fin (n + 1)) := {j.castSucc,j.succ}
  have hflipSwap : flip pair * permute (Equiv.swap j.castSucc j.succ) ∈ R := by
    let s : Node d := ⟨k+4, by simp [d, AffineType.rank]⟩
    have hs : s.val ≠ 0 := by simp [s]
    change ∃ w, _
    refine ⟨[s], fun a ha => (List.mem_singleton.mp ha).symm ▸ hs, ?_⟩
    intro x v hx i hi
    have hiU : i.val ≤ n+1 := by have := i.isLt; change i.val < k+4+1 at this; omega
    have hx' : 2 * v s = -(entry x n + entry x (n-1)) := by
      simpa [P, projD, s, n] using hx s hs
    change 2 * reflect d s v i = projD (flip pair (permute _ x)) i.val
    rw [reflect, mul_sub, mul_left_comm, hx', hx i hi, cartan_D_last k s i rfl hi]
    by_cases hlast : i.val = n+1
    · have hlast' : i.val = k+4 := hlast
      simp only [P, projD, if_pos hlast, if_pos hlast']
      dsimp [pair]
      rw [entry_flip_pair hn _ j hj n (by omega),
        entry_flip_pair hn _ j hj (n-1) (by omega), entry_swap _ j n (by omega),
        entry_swap _ j (n-1) (by omega)]
      simp [hj, show n ≠ j.val by omega, show n-1 = j.val by omega]
      ring
    · have hlast' : i.val ≠ k+4 := hlast
      have hiU' : i.val ≤ n := by omega
      simp only [P, projD, if_neg hlast, if_neg hlast', difference]
      dsimp [pair]
      rw [entry_flip_pair hn _ j hj _ hiU', entry_flip_pair hn _ j hj _ (by omega),
        entry_swap _ j _ hiU', entry_swap _ j _ (by omega)]
      have hn1 : j.val = n-1 := rfl
      by_cases hnear : i.val = n
      · simp only [if_neg (show i.val ≠ k+2 by dsimp [n] at hnear; omega),
          if_pos (show i.val = n-1 ∨ i.val = n from Or.inr hnear),
          if_pos (show i.val-1 = n-1 ∨ i.val-1 = n from Or.inl (by omega)),
          if_neg (show i.val ≠ j.val by omega), if_pos (show i.val = j.val+1 by omega),
          if_pos (show i.val-1 = j.val by omega)]
        have he₁ : entry x i.val = entry x (j.val+1) := congrArg (entry x) (by omega)
        have he₂ : entry x (i.val-1) = entry x j.val := congrArg (entry x) (by omega)
        rw [he₁, he₂]
        ring
      · by_cases hnear' : i.val = n-1
        · simp only [if_pos (show i.val = k+2 by dsimp [n] at hnear'; omega),
            if_pos (show i.val = n-1 ∨ i.val = n from Or.inl hnear'),
            if_neg (show ¬(i.val-1 = n-1 ∨ i.val-1 = n) by omega),
            if_pos (show i.val = j.val by omega), if_neg (show i.val-1 ≠ j.val by omega),
            if_neg (show i.val-1 ≠ j.val+1 by omega)]
          have he₁ : entry x n = entry x (j.val+1) := congrArg (entry x) hj.symm
          have he₂ : entry x (n-1) = entry x i.val := congrArg (entry x) hnear'.symm
          rw [he₁, he₂]
          ring
        · simp only [if_neg (show i.val ≠ k+2 by dsimp [n] at hnear'; omega),
            if_neg (show ¬(i.val = n-1 ∨ i.val = n) by omega),
            if_neg (show ¬(i.val-1 = n-1 ∨ i.val-1 = n) by omega),
            if_neg (show i.val ≠ j.val by omega), if_neg (show i.val ≠ j.val+1 by omega),
            if_neg (show i.val-1 ≠ j.val by omega), if_neg (show i.val-1 ≠ j.val+1 by omega)]
          ring
  have hflip : flip pair ∈ R := by
    have h := mul_mem hflipSwap (hp (Equiv.swap j.castSucc j.succ)⁻¹)
    rwa [map_inv, mul_inv_cancel_right] at h
  let S : Finset (Fin (n + 1)) := if k % 2 = 1 then Finset.univ.erase (Fin.last n) else Finset.univ
  have hS : Even S.card := by
    dsimp [S]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact ⟨(k+3)/2, by dsimp [n]; omega⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      exact ⟨(k+4)/2, by dsimp [n]; omega⟩
  obtain ⟨w, hfinite, hw⟩ := flip_even R hp
    (show j.castSucc ≠ j.succ from fun he => by have := congrArg Fin.val he; simp at this)
    hflip S hS
  refine ⟨w, hfinite, fun v i hi => ?_⟩
  let b (j : ℕ) := 2 * v (Fin.ofNat (k+5) j)
  let e := -v (Fin.last (k+4)) + v (Fin.ofNat (k+5) n)
  let x : Fin (n + 1) → ℤ := cumulative b (e - ∑ a ∈ Finset.range n, b (a+1))
  have hxlast : entry x n = e := by
    simp [entry, cumulative, x, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  have hxdiff (a : ℕ) (ha : a ≤ n) (ha0 : a ≠ 0) :
      difference x a = b a :=
    difference_cumulative _ _ _ ha ha0
  have hx (a : Node d) (ha : a.val ≠ 0) : 2 * v a = P x a := by
    change _ = projD x a.val
    by_cases hlast : a.val = n+1
    · rw [projD, if_pos hlast]
      have hh := hxdiff n le_rfl hn
      rw [difference, hxlast] at hh
      have hae : a = Fin.last (k+4) := Fin.ext hlast
      rw [hae, hxlast]
      dsimp [b, e] at hh ⊢
      omega
    · have haU : a.val ≤ n := by have := a.isLt; change a.val < k+5 at this; omega
      rw [projD, if_neg hlast, hxdiff _ haU ha]
      have he : Fin.ofNat (k+5) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      change 2 * v a = 2 * v (Fin.ofNat (k + 5) a.val)
      rw [he]
  have hproj : P (flip S x) i = -P x (opposite d i) := by
    have hiU : i.val ≤ n+1 := by have := i.isLt; change i.val < k+5 at this; omega
    have hO (j : Node d) : (opposite d j).val =
        if k % 2 = 1 ∧ j.val = n then n+1 else
          if k % 2 = 1 ∧ j.val = n+1 then n else j.val := by
      have hjU : j.val < k+5 := j.isLt
      simp only [d, opposite, Fin.ofNat, AffineType.rank, n]
      split_ifs <;> exact Nat.mod_eq_of_lt (by omega)
    have hentry (a : ℕ) (ha : a ≤ n) :
        entry (flip S x) a = if k % 2 = 1 ∧ a = n then entry x a else -entry x a := by
      dsimp [S]
      by_cases hk : k%2=1
      · simp [hk, entry, flip_apply, Finset.mem_erase, Fin.ext_iff, Fin.ofNat,
          Nat.mod_eq_of_lt (show a < n+1 by omega)]
      · simp [hk, entry, flip_apply]
    change projD (flip S x) i.val = -projD x (opposite d i).val
    rw [hO i]
    by_cases hilast : i.val = n+1
    · simp only [projD, if_pos hilast]
      rw [hentry n le_rfl, hentry (n-1) (by omega)]
      have hn' : n-1 ≠ n := by omega
      by_cases hk : k % 2 = 1
      · simp [hk, hilast, show n+1 ≠ n by omega, show n ≠ n+1 by omega, hn', difference]
        ring
      · simp [hk, hilast]
        ring
    · have hiU' : i.val ≤ n := by omega
      simp only [projD, if_neg hilast, difference]
      rw [hentry _ hiU', hentry _ (by omega)]
      have hprev : i.val-1 ≠ n := by omega
      by_cases hin : i.val = n
      · by_cases hk : k%2=1
        · simp [hk, hin, show n-1 ≠ n by omega]
        · simp [hk, hilast] <;> ring
      · simp [hin, hprev, hilast] <;> ring
  have hiop : (opposite d i).val ≠ 0 := by
    have hiU : i.val < k+5 := i.isLt
    simp only [d, opposite, Fin.ofNat, AffineType.rank]
    split_ifs <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  have he := hw x v hx i hi
  rw [hproj, ← hx _ hiop] at he
  change wordAction d w v i = -v (opposite d i)
  omega
private def reflectLinear (d : AffineType) (s : Node d) : Point d →ₗ[ℤ] Point d where
  toFun := reflect d s
  map_add' u v := by
    funext i
    simp only [reflect, Pi.add_apply]
    ring
  map_smul' a v := by
    funext i
    simp only [reflect, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private def wordLinear (d : AffineType) : List (Node d) → Point d →ₗ[ℤ] Point d
  | [] => LinearMap.id
  | s :: w => (reflectLinear d s).comp (wordLinear d w)

private theorem wordLinear_apply (d : AffineType) (w : List (Node d)) (v : Point d) :
    wordLinear d w v = wordAction d w v := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change reflect d s (wordLinear d w v) = reflect d s (wordAction d w v)
    rw [ih]

private def packed (d : AffineType) (w : List (Node d)) (v : Vector ℤ (d.rank + 1)) :
    Vector ℤ (d.rank + 1) :=
  w.foldr (fun s u => Vector.ofFn fun i => u.get i - cartan d s i * u.get s) v

private theorem packed_get (d : AffineType) (w : List (Node d))
    (v : Vector ℤ (d.rank + 1)) (i : Node d) :
    (packed d w v).get i = wordAction d w v.get i := by
  induction w generalizing i with
  | nil => rfl
  | cons s w ih =>
    change (Vector.ofFn fun j => (packed d w v).get j -
      cartan d s j * (packed d w v).get s).get i = _
    rw [Vector.get_ofFn, ih i, ih s]
    rfl

private theorem wordLinear_append (d : AffineType) (w u : List (Node d)) :
    wordLinear d (w ++ u) = (wordLinear d w).comp (wordLinear d u) := by
  ext v i
  simp only [LinearMap.comp_apply, wordLinear_apply, wordAction, List.foldr_append]

private theorem wordLinear_of_entries {d : AffineType} {w : List (Node d)}
    {m : Matrix (Node d) (Node d) ℤ}
    (h : ∀ i j, (packed d w (Vector.ofFn fun k => if k = j then 1 else 0)).get i = m i j) :
    wordLinear d w = m.toLin' := by
  apply (Pi.basisFun ℤ (Node d)).ext
  intro j
  funext i
  rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    wordLinear_apply]
  have hj := h i j
  rw [packed_get] at hj
  have hf : (Vector.ofFn (fun k : Node d => if k = j then (1 : ℤ) else 0)).get =
      Pi.single j 1 := by
    funext k
    simp [Vector.get_ofFn, Pi.single_apply]
  rw [hf] at hj
  exact hj

private theorem opposition_of_matrix {d : AffineType} {w : List (Node d)}
    {m : Matrix (Node d) (Node d) ℤ}
    (h : wordLinear d w = m.toLin')
    (hm : ∀ i j, i.val ≠ 0 → m i j = if opposite d i = j then -1 else 0) :
    ∀ v i, i.val ≠ 0 → wordAction d w v i = -v (opposite d i) := by
  intro v i hi
  rw [← wordLinear_apply, h, Matrix.toLin'_apply]
  change ∑ j : Node d, m i j * v j = -v (opposite d i)
  simp [hm i _ hi, ite_mul]

private def e6block : List (Node .E6) := [1, 4, 6, 2, 3, 5]

private def e6m1 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,0,1,0,0,0,0],
    ![0,-1,0,-1,0,0,0],
    ![0,0,0,1,1,1,0],
    ![0,1,1,1,1,1,0],
    ![0,0,-1,-1,-1,-1,0],
    ![0,0,1,1,1,1,1],
    ![0,0,0,0,0,-1,-1]]

private def e6m2 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,0,1,1,1,1,0],
    ![0,0,-1,0,-1,-1,0],
    ![0,1,1,1,1,1,1],
    ![0,0,1,1,2,2,1],
    ![0,-1,-1,-2,-2,-2,-1],
    ![0,1,1,2,2,1,0],
    ![0,0,-1,-1,-1,0,0]]

private def e6m4 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,1,3,3,4,3,1],
    ![0,-1,-1,-1,-1,0,0],
    ![0,1,0,1,1,1,1],
    ![0,1,1,1,2,1,0],
    ![0,-1,-1,-2,-3,-2,-1],
    ![0,0,1,1,2,1,1],
    ![0,0,-1,0,-1,-1,-1]]

private def e6m6 : Matrix (Node .E6) (Node .E6) ℤ :=
  Matrix.of ![![1,2,4,4,6,4,2],
    ![0,0,0,0,0,0,-1],
    ![0,0,-1,0,0,0,0],
    ![0,0,0,0,0,-1,0],
    ![0,0,0,0,-1,0,0],
    ![0,0,0,-1,0,0,0],
    ![0,-1,0,0,0,0,0]]

private theorem e6m1_ok : wordLinear .E6 ((List.replicate 1 e6block).flatten) = e6m1.toLin' := by
  change wordLinear .E6 e6block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m1_mul_1 : e6m1 * e6m1 = e6m2 := by
  ext i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m2_ok :
    wordLinear .E6 ((List.replicate 2 e6block).flatten) = e6m2.toLin' := by
  change wordLinear .E6 (((List.replicate 1 e6block).flatten) ++
    ((List.replicate 1 e6block).flatten)) = _
  simp only [wordLinear_append, e6m1_ok]
  rw [← Matrix.toLin'_mul, e6m1_mul_1]

private theorem e6m2_mul_2 : e6m2 * e6m2 = e6m4 := by
  ext i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m4_ok :
    wordLinear .E6 ((List.replicate 4 e6block).flatten) = e6m4.toLin' := by
  change wordLinear .E6 (((List.replicate 2 e6block).flatten) ++
    ((List.replicate 2 e6block).flatten)) = _
  simp only [wordLinear_append, e6m2_ok]
  rw [← Matrix.toLin'_mul, e6m2_mul_2]

private theorem e6m4_mul_2 : e6m4 * e6m2 = e6m6 := by
  ext i j
  change Fin 7 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e6m6_ok :
    wordLinear .E6 ((List.replicate 6 e6block).flatten) = e6m6.toLin' := by
  change wordLinear .E6 (((List.replicate 4 e6block).flatten) ++
    ((List.replicate 2 e6block).flatten)) = _
  simp only [wordLinear_append, e6m4_ok, e6m2_ok]
  rw [← Matrix.toLin'_mul, e6m4_mul_2]

private theorem opposition_E6 :
    ∃ w : List (Node .E6), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .E6 w v i = -v (opposite .E6 i) := by
  refine ⟨(List.replicate 6 e6block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix e6m6_ok
    intro i j hi
    change Fin 7 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def e7block : List (Node .E7) := [1, 4, 6, 2, 3, 5, 7]

private def e7m1 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,1,0,1,0,0,0,0],
    ![0,-1,0,-1,0,0,0,0],
    ![0,0,0,1,1,1,0,0],
    ![0,1,1,1,1,1,0,0],
    ![0,0,-1,-1,-1,-1,0,0],
    ![0,0,1,1,1,1,1,1],
    ![0,0,0,0,0,-1,-1,-1],
    ![0,0,0,0,0,1,1,0]]

private def e7m2 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,1,1,1,1,1,0,0],
    ![0,0,-1,0,-1,-1,0,0],
    ![0,1,1,1,1,1,1,1],
    ![0,0,1,1,2,2,1,1],
    ![0,-1,-1,-2,-2,-2,-1,-1],
    ![0,1,1,2,2,2,1,0],
    ![0,0,-1,-1,-1,-1,-1,0],
    ![0,0,1,1,1,0,0,0]]

private def e7m4 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,2,2,3,3,3,2,1],
    ![0,-1,-1,-1,-1,-1,-1,0],
    ![0,1,1,2,2,1,1,1],
    ![0,1,2,2,3,2,1,0],
    ![0,-1,-2,-3,-4,-3,-2,-1],
    ![0,1,1,2,3,3,2,1],
    ![0,-1,-1,-1,-2,-2,-1,-1],
    ![0,0,1,0,1,1,1,1]]

private def e7m8 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,3,4,6,8,6,4,2],
    ![0,0,0,-1,-1,0,0,0],
    ![0,0,1,0,1,0,0,0],
    ![0,1,0,1,1,0,0,0],
    ![0,-1,-1,-1,-2,-1,-1,0],
    ![0,0,0,0,1,1,1,0],
    ![0,0,0,0,-1,-1,-1,-1],
    ![0,0,0,0,0,0,1,1]]

private def e7m9 : Matrix (Node .E7) (Node .E7) ℤ :=
  Matrix.of ![![1,4,4,6,8,6,4,2],
    ![0,-1,0,0,0,0,0,0],
    ![0,0,-1,0,0,0,0,0],
    ![0,0,0,-1,0,0,0,0],
    ![0,0,0,0,-1,0,0,0],
    ![0,0,0,0,0,-1,0,0],
    ![0,0,0,0,0,0,-1,0],
    ![0,0,0,0,0,0,0,-1]]

private theorem e7m1_ok : wordLinear .E7 ((List.replicate 1 e7block).flatten) = e7m1.toLin' := by
  change wordLinear .E7 e7block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m1_mul_1 : e7m1 * e7m1 = e7m2 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m2_ok :
    wordLinear .E7 ((List.replicate 2 e7block).flatten) = e7m2.toLin' := by
  change wordLinear .E7 (((List.replicate 1 e7block).flatten) ++
    ((List.replicate 1 e7block).flatten)) = _
  simp only [wordLinear_append, e7m1_ok]
  rw [← Matrix.toLin'_mul, e7m1_mul_1]

private theorem e7m2_mul_2 : e7m2 * e7m2 = e7m4 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m4_ok :
    wordLinear .E7 ((List.replicate 4 e7block).flatten) = e7m4.toLin' := by
  change wordLinear .E7 (((List.replicate 2 e7block).flatten) ++
    ((List.replicate 2 e7block).flatten)) = _
  simp only [wordLinear_append, e7m2_ok]
  rw [← Matrix.toLin'_mul, e7m2_mul_2]

private theorem e7m4_mul_4 : e7m4 * e7m4 = e7m8 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m8_ok :
    wordLinear .E7 ((List.replicate 8 e7block).flatten) = e7m8.toLin' := by
  change wordLinear .E7 (((List.replicate 4 e7block).flatten) ++
    ((List.replicate 4 e7block).flatten)) = _
  simp only [wordLinear_append, e7m4_ok]
  rw [← Matrix.toLin'_mul, e7m4_mul_4]

private theorem e7m8_mul_1 : e7m8 * e7m1 = e7m9 := by
  ext i j
  change Fin 8 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e7m9_ok :
    wordLinear .E7 ((List.replicate 9 e7block).flatten) = e7m9.toLin' := by
  change wordLinear .E7 (((List.replicate 8 e7block).flatten) ++
    ((List.replicate 1 e7block).flatten)) = _
  simp only [wordLinear_append, e7m8_ok, e7m1_ok]
  rw [← Matrix.toLin'_mul, e7m8_mul_1]

private theorem opposition_E7 :
    ∃ w : List (Node .E7), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .E7 w v i = -v (opposite .E7 i) := by
  refine ⟨(List.replicate 9 e7block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix e7m9_ok
    intro i j hi
    change Fin 8 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def e8block : List (Node .E8) := [1, 4, 6, 8, 2, 3, 5, 7]

private def e8m1 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,0,0,0,0,0,0,1,1],
    ![0,-1,0,-1,0,0,0,0,0],
    ![0,0,0,1,1,1,0,0,0],
    ![0,1,1,1,1,1,0,0,0],
    ![0,0,-1,-1,-1,-1,0,0,0],
    ![0,0,1,1,1,1,1,1,0],
    ![0,0,0,0,0,-1,-1,-1,0],
    ![0,0,0,0,0,1,1,1,1],
    ![0,0,0,0,0,0,0,-1,-1]]

private def e8m2 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,0,0,0,0,1,1,1,1],
    ![0,0,-1,0,-1,-1,0,0,0],
    ![0,1,1,1,1,1,1,1,0],
    ![0,0,1,1,2,2,1,1,0],
    ![0,-1,-1,-2,-2,-2,-1,-1,0],
    ![0,1,1,2,2,2,1,1,1],
    ![0,0,-1,-1,-1,-1,-1,-1,-1],
    ![0,0,1,1,1,1,1,0,0],
    ![0,0,0,0,0,-1,-1,0,0]]

private def e8m4 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,1,1,2,2,2,1,1,1],
    ![0,-1,-1,-1,-1,-1,-1,-1,-1],
    ![0,1,1,2,2,2,2,1,0],
    ![0,1,2,2,3,3,2,1,1],
    ![0,-1,-2,-3,-4,-4,-3,-2,-1],
    ![0,1,2,3,4,3,2,2,1],
    ![0,-1,-2,-2,-3,-2,-1,-1,0],
    ![0,1,1,1,2,2,1,1,0],
    ![0,-1,0,-1,-1,-1,0,0,0]]

private def e8m8 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,2,4,5,7,6,4,3,2],
    ![0,0,-1,-1,-2,-2,-2,-1,0],
    ![0,1,1,2,3,3,2,1,1],
    ![0,1,2,3,4,3,3,2,1],
    ![0,-2,-3,-4,-6,-5,-4,-3,-2],
    ![0,2,3,3,5,4,3,2,1],
    ![0,-2,-2,-3,-4,-3,-2,-1,0],
    ![0,1,1,2,3,2,1,1,0],
    ![0,0,-1,-1,-2,-1,0,0,0]]

private def e8m12 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,4,6,8,11,9,7,5,3],
    ![0,-1,0,-1,-1,-1,-1,-1,-1],
    ![0,0,1,1,2,1,1,1,1],
    ![0,1,1,1,2,2,2,1,1],
    ![0,-1,-2,-2,-4,-3,-3,-2,-1],
    ![0,1,1,2,3,2,2,1,0],
    ![0,-1,-1,-2,-3,-2,-1,0,0],
    ![0,1,1,1,2,1,0,0,0],
    ![0,-1,-1,-1,-1,0,0,0,0]]

private def e8m14 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,4,6,8,12,10,8,6,3],
    ![0,0,0,-1,-1,0,0,0,0],
    ![0,0,1,0,1,0,0,0,0],
    ![0,1,0,1,1,0,0,0,0],
    ![0,-1,-1,-1,-2,-1,-1,0,0],
    ![0,0,0,0,1,1,1,0,0],
    ![0,0,0,0,-1,-1,-1,-1,-1],
    ![0,0,0,0,0,0,1,1,1],
    ![0,0,0,0,0,0,-1,-1,0]]

private def e8m15 : Matrix (Node .E8) (Node .E8) ℤ :=
  Matrix.of ![![1,4,6,8,12,10,8,6,4],
    ![0,-1,0,0,0,0,0,0,0],
    ![0,0,-1,0,0,0,0,0,0],
    ![0,0,0,-1,0,0,0,0,0],
    ![0,0,0,0,-1,0,0,0,0],
    ![0,0,0,0,0,-1,0,0,0],
    ![0,0,0,0,0,0,-1,0,0],
    ![0,0,0,0,0,0,0,-1,0],
    ![0,0,0,0,0,0,0,0,-1]]

private theorem e8m1_ok : wordLinear .E8 ((List.replicate 1 e8block).flatten) = e8m1.toLin' := by
  change wordLinear .E8 e8block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m1_mul_1 : e8m1 * e8m1 = e8m2 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m2_ok :
    wordLinear .E8 ((List.replicate 2 e8block).flatten) = e8m2.toLin' := by
  change wordLinear .E8 (((List.replicate 1 e8block).flatten) ++
    ((List.replicate 1 e8block).flatten)) = _
  simp only [wordLinear_append, e8m1_ok]
  rw [← Matrix.toLin'_mul, e8m1_mul_1]

private theorem e8m2_mul_2 : e8m2 * e8m2 = e8m4 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m4_ok :
    wordLinear .E8 ((List.replicate 4 e8block).flatten) = e8m4.toLin' := by
  change wordLinear .E8 (((List.replicate 2 e8block).flatten) ++
    ((List.replicate 2 e8block).flatten)) = _
  simp only [wordLinear_append, e8m2_ok]
  rw [← Matrix.toLin'_mul, e8m2_mul_2]

private theorem e8m4_mul_4 : e8m4 * e8m4 = e8m8 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m8_ok :
    wordLinear .E8 ((List.replicate 8 e8block).flatten) = e8m8.toLin' := by
  change wordLinear .E8 (((List.replicate 4 e8block).flatten) ++
    ((List.replicate 4 e8block).flatten)) = _
  simp only [wordLinear_append, e8m4_ok]
  rw [← Matrix.toLin'_mul, e8m4_mul_4]

private theorem e8m8_mul_4 : e8m8 * e8m4 = e8m12 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m12_ok :
    wordLinear .E8 ((List.replicate 12 e8block).flatten) = e8m12.toLin' := by
  change wordLinear .E8 (((List.replicate 8 e8block).flatten) ++
    ((List.replicate 4 e8block).flatten)) = _
  simp only [wordLinear_append, e8m8_ok, e8m4_ok]
  rw [← Matrix.toLin'_mul, e8m8_mul_4]

private theorem e8m12_mul_2 : e8m12 * e8m2 = e8m14 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m14_ok :
    wordLinear .E8 ((List.replicate 14 e8block).flatten) = e8m14.toLin' := by
  change wordLinear .E8 (((List.replicate 12 e8block).flatten) ++
    ((List.replicate 2 e8block).flatten)) = _
  simp only [wordLinear_append, e8m12_ok, e8m2_ok]
  rw [← Matrix.toLin'_mul, e8m12_mul_2]

private theorem e8m14_mul_1 : e8m14 * e8m1 = e8m15 := by
  ext i j
  change Fin 9 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem e8m15_ok :
    wordLinear .E8 ((List.replicate 15 e8block).flatten) = e8m15.toLin' := by
  change wordLinear .E8 (((List.replicate 14 e8block).flatten) ++
    ((List.replicate 1 e8block).flatten)) = _
  simp only [wordLinear_append, e8m14_ok, e8m1_ok]
  rw [← Matrix.toLin'_mul, e8m14_mul_1]

private theorem opposition_E8 :
    ∃ w : List (Node .E8), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .E8 w v i = -v (opposite .E8 i) := by
  refine ⟨(List.replicate 15 e8block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix e8m15_ok
    intro i j hi
    change Fin 9 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def f4block : List (Node .F4) := [1, 3, 2, 4]

private def f4m1 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,1,1,0,0],
    ![0,-1,-1,0,0],
    ![0,1,2,2,2],
    ![0,0,-1,-1,-1],
    ![0,0,1,1,0]]

private def f4m2 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,1,2,2,2],
    ![0,0,-1,-2,-2],
    ![0,1,3,4,2],
    ![0,-1,-2,-2,-1],
    ![0,1,1,1,1]]

private def f4m4 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,3,5,6,4],
    ![0,-1,-1,-2,-2],
    ![0,1,2,4,2],
    ![0,-1,-2,-3,-1],
    ![0,1,1,1,0]]

private def f4m6 : Matrix (Node .F4) (Node .F4) ℤ :=
  Matrix.of ![![1,4,6,8,4],
    ![0,-1,0,0,0],
    ![0,0,-1,0,0],
    ![0,0,0,-1,0],
    ![0,0,0,0,-1]]

private theorem f4m1_ok : wordLinear .F4 ((List.replicate 1 f4block).flatten) = f4m1.toLin' := by
  change wordLinear .F4 f4block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m1_mul_1 : f4m1 * f4m1 = f4m2 := by
  ext i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m2_ok :
    wordLinear .F4 ((List.replicate 2 f4block).flatten) = f4m2.toLin' := by
  change wordLinear .F4 (((List.replicate 1 f4block).flatten) ++
    ((List.replicate 1 f4block).flatten)) = _
  simp only [wordLinear_append, f4m1_ok]
  rw [← Matrix.toLin'_mul, f4m1_mul_1]

private theorem f4m2_mul_2 : f4m2 * f4m2 = f4m4 := by
  ext i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m4_ok :
    wordLinear .F4 ((List.replicate 4 f4block).flatten) = f4m4.toLin' := by
  change wordLinear .F4 (((List.replicate 2 f4block).flatten) ++
    ((List.replicate 2 f4block).flatten)) = _
  simp only [wordLinear_append, f4m2_ok]
  rw [← Matrix.toLin'_mul, f4m2_mul_2]

private theorem f4m4_mul_2 : f4m4 * f4m2 = f4m6 := by
  ext i j
  change Fin 5 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem f4m6_ok :
    wordLinear .F4 ((List.replicate 6 f4block).flatten) = f4m6.toLin' := by
  change wordLinear .F4 (((List.replicate 4 f4block).flatten) ++
    ((List.replicate 2 f4block).flatten)) = _
  simp only [wordLinear_append, f4m4_ok, f4m2_ok]
  rw [← Matrix.toLin'_mul, f4m4_mul_2]

private theorem opposition_F4 :
    ∃ w : List (Node .F4), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .F4 w v i = -v (opposite .F4 i) := by
  refine ⟨(List.replicate 6 f4block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix f4m6_ok
    intro i j hi
    change Fin 5 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private def g2block : List (Node .G2) := [1, 2]

private def g2m1 : Matrix (Node .G2) (Node .G2) ℤ :=
  Matrix.of ![![1,0,1],
    ![0,-1,-1],
    ![0,3,2]]

private def g2m2 : Matrix (Node .G2) (Node .G2) ℤ :=
  Matrix.of ![![1,3,3],
    ![0,-2,-1],
    ![0,3,1]]

private def g2m3 : Matrix (Node .G2) (Node .G2) ℤ :=
  Matrix.of ![![1,6,4],
    ![0,-1,0],
    ![0,0,-1]]

private theorem g2m1_ok : wordLinear .G2 ((List.replicate 1 g2block).flatten) = g2m1.toLin' := by
  change wordLinear .G2 g2block = _
  apply wordLinear_of_entries
  intro i j
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem g2m1_mul_1 : g2m1 * g2m1 = g2m2 := by
  ext i j
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem g2m2_ok :
    wordLinear .G2 ((List.replicate 2 g2block).flatten) = g2m2.toLin' := by
  change wordLinear .G2 (((List.replicate 1 g2block).flatten) ++
    ((List.replicate 1 g2block).flatten)) = _
  simp only [wordLinear_append, g2m1_ok]
  rw [← Matrix.toLin'_mul, g2m1_mul_1]

private theorem g2m2_mul_1 : g2m2 * g2m1 = g2m3 := by
  ext i j
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem g2m3_ok :
    wordLinear .G2 ((List.replicate 3 g2block).flatten) = g2m3.toLin' := by
  change wordLinear .G2 (((List.replicate 2 g2block).flatten) ++
    ((List.replicate 1 g2block).flatten)) = _
  simp only [wordLinear_append, g2m2_ok, g2m1_ok]
  rw [← Matrix.toLin'_mul, g2m2_mul_1]

private theorem opposition_G2 :
    ∃ w : List (Node .G2), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction .G2 w v i = -v (opposite .G2 i) := by
  refine ⟨(List.replicate 3 g2block).flatten, ?_, ?_⟩
  · decide +kernel
  · apply opposition_of_matrix g2m3_ok
    intro i j hi
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private theorem opposition_exists : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro d hd
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact opposition_A k
  | B k => exact opposition_BC true k
  | C k => exact opposition_BC false k
  | D k => exact opposition_D k
  | E6 => exact opposition_E6
  | E7 => exact opposition_E7
  | E8 => exact opposition_E8
  | F4 => exact opposition_F4
  | G2 => exact opposition_G2

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3.opposition_exists
