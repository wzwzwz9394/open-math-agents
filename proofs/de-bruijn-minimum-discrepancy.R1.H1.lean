import OMAReductions.R_de_bruijn_minimum_discrepancy_R1
import Mathlib

namespace OMA.P_de_bruijn_R1_H1

open Finset

def flipBit (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

lemma flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by
  fin_cases b <;> rfl

lemma flipBit_ne (b : Fin 2) : flipBit b ≠ b := by
  fin_cases b <;> decide

lemma flipBit_cast (b : Fin 2) : ((flipBit b : Fin 2).val : ℤ) = 1 - (b.val : ℤ) := by
  fin_cases b <;> decide

abbrev V (n : ℕ) := Fin n → Fin 2

def zeroV (n : ℕ) : V n := fun _ => 0
def oneV (n : ℕ) : V n := fun _ => 1

def comp {n : ℕ} (v : V n) : V n := fun i => flipBit (v i)

lemma comp_comp {n : ℕ} (v : V n) : comp (comp v) = v := by
  funext i; exact flipBit_flipBit (v i)

lemma comp_zeroV (n : ℕ) : comp (zeroV n) = oneV n := by
  funext i; rfl

def hat {n : ℕ} (v : V n) : V n :=
  fun i => if i.val = 0 then flipBit (v i) else v i

lemma hat_hat {n : ℕ} (v : V n) : hat (hat v) = v := by
  funext i; dsimp [hat]; split_ifs
  · exact flipBit_flipBit _
  · rfl

lemma hat_comp {n : ℕ} (v : V n) : hat (comp v) = comp (hat v) := by
  funext i; dsimp [hat, comp]; split_ifs <;> rfl

lemma hat_ne {n : ℕ} (hn : 0 < n) (v : V n) : hat v ≠ v := by
  intro h
  have := congrFun h ⟨0, hn⟩
  dsimp [hat] at this
  exact flipBit_ne (v ⟨0, hn⟩) this

def ccr {n : ℕ} (hn : 0 < n) (v : V n) : V n :=
  fun i => if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else flipBit (v ⟨0, hn⟩)

def ccrInv {n : ℕ} (hn : 0 < n) (v : V n) : V n :=
  fun i => if h : i.val = 0 then flipBit (v ⟨n - 1, by omega⟩) else v ⟨i.val - 1, by omega⟩

def ccrEquiv {n : ℕ} (hn : 0 < n) : Equiv.Perm (V n) where
  toFun := ccr hn
  invFun := ccrInv hn
  left_inv v := by
    funext i
    dsimp [ccr, ccrInv]
    by_cases h0 : i.val = 0
    · have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp only [h0, ↓reduceIte, hnot, ↓reduceDIte]
      have hi : i = ⟨0, hn⟩ := Fin.ext h0
      rw [hi, flipBit_flipBit]
    · have hlt : i.val - 1 + 1 < n := by omega
      simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
  right_inv v := by
    funext i
    dsimp [ccr, ccrInv]
    split_ifs with h1
    · congr 1
    · have hi : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, flipBit_flipBit]

lemma ccr_iter {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n) (v : V n) (i : Fin n) :
    ((ccr hn)^[k] v) i =
      if h : i.val + k < n then v ⟨i.val + k, h⟩
      else flipBit (v ⟨i.val + k - n, by omega⟩) := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero, i.isLt, ↓reduceDIte]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp [ccr]
    split_ifs with h1 h2
    · rw [ih (by omega) ⟨i.val + 1, h1⟩]
      have hlt : i.val + 1 + k < n := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [ih (by omega) ⟨i.val + 1, h1⟩]
      have hge : ¬ (i.val + 1 + k < n) := by omega
      simp only [hge, ↓reduceDIte]
      congr 2; apply Fin.ext; dsimp; omega
    · omega
    · rw [ih (by omega) ⟨0, hn⟩]
      have hlt : 0 + k < n := by omega
      simp only [hlt, ↓reduceDIte]
      congr 2; apply Fin.ext; dsimp; omega

lemma ccr_iter_n {n : ℕ} (hn : 0 < n) (v : V n) : (ccr hn)^[n] v = comp v := by
  funext i
  rw [ccr_iter hn n (le_refl n) v i]
  have hge : ¬ (i.val + n < n) := by omega
  simp only [hge, ↓reduceDIte, comp]
  congr 2; apply Fin.ext; dsimp; omega

lemma ccr_iter_two_n {n : ℕ} (hn : 0 < n) (v : V n) : (ccr hn)^[2 * n] v = v := by
  rw [two_mul, Function.iterate_add_apply, ccr_iter_n, ccr_iter_n, comp_comp]

def ccrOrbit {n : ℕ} (hn : 0 < n) (v : V n) : Finset (V n) :=
  (Finset.range (2 * n)).image (fun k => (ccr hn)^[k] v)

lemma mem_ccrOrbit_self {n : ℕ} (hn : 0 < n) (v : V n) : v ∈ ccrOrbit hn v :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩

lemma ccr_mem_ccrOrbit {n : ℕ} (hn : 0 < n) {v x : V n} (hx : x ∈ ccrOrbit hn v) :
    ccr hn x ∈ ccrOrbit hn v := by
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  have hk' := Finset.mem_range.mp hk
  by_cases hlast : k + 1 < 2 * n
  · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hlast,
      Function.iterate_succ_apply' (ccr hn) k v⟩
  · have heq : k + 1 = 2 * n := by omega
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    calc (ccr hn)^[0] v = v := rfl
      _ = (ccr hn)^[2 * n] v := (ccr_iter_two_n hn v).symm
      _ = (ccr hn)^[k + 1] v := by rw [heq]
      _ = ccr hn ((ccr hn)^[k] v) := Function.iterate_succ_apply' (ccr hn) k v

lemma ccr_iter_mem_of_closed {n : ℕ} (hn : 0 < n) {C : Finset (V n)}
    (hC : ∀ x ∈ C, ccr hn x ∈ C) {x : V n} (hx : x ∈ C) (k : ℕ) :
    (ccr hn)^[k] x ∈ C := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hC _ ih

lemma comp_mem_of_closed {n : ℕ} (hn : 0 < n) {C : Finset (V n)}
    (hC : ∀ x ∈ C, ccr hn x ∈ C) {x : V n} (hx : x ∈ C) : comp x ∈ C := by
  rw [← ccr_iter_n hn x]
  exact ccr_iter_mem_of_closed hn hC hx n

lemma disjoint_ccrOrbit_of_notMem {n : ℕ} (hn : 0 < n) {C : Finset (V n)}
    (hC : ∀ x ∈ C, ccr hn x ∈ C) {v : V n} (hv : v ∉ C) :
    Disjoint C (ccrOrbit hn v) := by
  rw [Finset.disjoint_left]
  intro x hxC hxO
  rcases Finset.mem_image.mp hxO with ⟨k, hk, rfl⟩
  have hk' := Finset.mem_range.mp hk
  have hv_eq : (ccr hn)^[2 * n - k] ((ccr hn)^[k] v) = v := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hk'), ccr_iter_two_n]
  exact hv (hv_eq ▸ ccr_iter_mem_of_closed hn hC hxC (2 * n - k))

/-- Weight of a binary string in `ℤ`. -/
def wt {n : ℕ} (v : V n) : ℤ := ∑ i : Fin n, ((v i).val : ℤ)

lemma wt_bounds {n : ℕ} (v : V n) : 0 ≤ wt v ∧ wt v ≤ (n : ℤ) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  · calc wt v = ∑ i : Fin n, ((v i).val : ℤ) := rfl
      _ ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
          have := (v i).isLt; omega
      _ = (n : ℤ) := by simp

lemma wt_pos_of_ne_zero {n : ℕ} {v : V n} (hv : v ≠ zeroV n) : 1 ≤ wt v := by
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have h1 : (1 : ℤ) ≤ ((v i₀).val : ℤ) := by
    have hlt := (v i₀).isLt
    have hne : (v i₀).val ≠ 0 := fun h => hi₀ (Fin.ext h)
    omega
  have hle : ((v i₀).val : ℤ) ≤ wt v :=
    Finset.single_le_sum (f := fun i : Fin n => ((v i).val : ℤ))
      (fun i _ => Int.natCast_nonneg _) (Finset.mem_univ i₀)
  omega

lemma wt_lt_of_ne_one {n : ℕ} {v : V n} (hv : v ≠ oneV n) : wt v ≤ (n : ℤ) - 1 := by
  have hex : ∃ i : Fin n, v i ≠ 1 := by
    by_contra hall
    push_neg at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have h0 : ((v i₀).val : ℤ) = 0 := by
    have hlt := (v i₀).isLt
    have hne : (v i₀).val ≠ 1 := fun h => hi₀ (Fin.ext h)
    omega
  have hsum : wt v = ((v i₀).val : ℤ) + ∑ i ∈ Finset.univ.erase i₀, ((v i).val : ℤ) := by
    unfold wt; exact (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have hrest : ∑ i ∈ Finset.univ.erase i₀, ((v i).val : ℤ) ≤ (n : ℤ) - 1 := by
    calc ∑ i ∈ Finset.univ.erase i₀, ((v i).val : ℤ)
        ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
            have := (v i).isLt; omega
      _ = ((Finset.univ.erase i₀).card : ℤ) := by simp
      _ = (n : ℤ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            have : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i₀).ne'
            omega
  omega

lemma wt_ccr {n : ℕ} (hn : 0 < n) (v : V n) :
    wt (ccr hn v) - wt v = 1 - 2 * ((v ⟨0, hn⟩).val : ℤ) := by
  have hsum1 : wt v = ((v ⟨0, hn⟩).val : ℤ) +
      ∑ j : Fin (n - 1), ((v ⟨j.val + 1, by omega⟩).val : ℤ) := by
    unfold wt
    have heq : ∑ i : Fin n, ((v i).val : ℤ) =
        ((v ⟨0, hn⟩).val : ℤ) + ∑ j : Fin (n - 1), ((v ⟨j.val + 1, by omega⟩).val : ℤ) := by
      have h := Fin.sum_univ_succ (n := n - 1) (f := fun i : Fin (n - 1 + 1) =>
        ((v ⟨i.val, by omega⟩).val : ℤ))
      have h1 : ∑ i : Fin n, ((v i).val : ℤ) =
          ∑ i : Fin (n - 1 + 1), ((v ⟨i.val, by omega⟩).val : ℤ) := by
        apply Finset.sum_nbij (fun i => ⟨i.val, by omega⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [h1, h]
      rfl
    exact heq
  have hsum2 : wt (ccr hn v) =
      (∑ j : Fin (n - 1), ((v ⟨j.val + 1, by omega⟩).val : ℤ)) +
        ((flipBit (v ⟨0, hn⟩)).val : ℤ) := by
    unfold wt
    have h1 : ∑ i : Fin n, ((ccr hn v i).val : ℤ) =
        ∑ i : Fin (n - 1 + 1), ((ccr hn v ⟨i.val, by omega⟩).val : ℤ) := by
      apply Finset.sum_nbij (fun i => ⟨i.val, by omega⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [h1, Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      dsimp [ccr]
      have hlt : j.val + 1 < n := by omega
      simp [hlt]
    · dsimp [ccr]
      have hge : ¬ (n - 1 + 1 < n) := by omega
      simp [hge]
  rw [hsum1, hsum2, flipBit_cast]
  ring

lemma wt_hat {n : ℕ} (hn : 0 < n) (v : V n) :
    wt (hat v) - wt v = 1 - 2 * ((v ⟨0, hn⟩).val : ℤ) := by
  have h1 : wt v = ((v ⟨0, hn⟩).val : ℤ) +
      ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ((v i).val : ℤ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have h2 : wt (hat v) = ((hat v ⟨0, hn⟩).val : ℤ) +
      ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ((hat v i).val : ℤ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ((hat v i).val : ℤ) =
      ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ((v i).val : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    simp [hat, hne]
  have h0 : ((hat v ⟨0, hn⟩).val : ℤ) = 1 - ((v ⟨0, hn⟩).val : ℤ) := by
    simp [hat, flipBit_cast]
  rw [h1, h2, hrest, h0]
  ring

/-- Connectivity: if `C` is nonempty, `ccr`-closed, and `hat`-closed, then `C = univ`. -/
lemma eq_univ_of_closed {n : ℕ} (hn : 0 < n) {C : Finset (V n)} (hne : C.Nonempty)
    (hccr : ∀ x ∈ C, ccr hn x ∈ C) (hhat : ∀ x ∈ C, hat x ∈ C) : C = Finset.univ := by
  -- First show C is closed under flipping any single coordinate j : Fin n
  have hflip : ∀ (j : Fin n), ∀ x ∈ C,
      (fun i : Fin n => if i = j then flipBit (x i) else x i) ∈ C := by
    intro j x hx
    -- Rotate left by j, apply hat, rotate left by 2*n - j!
    have h1 : (ccr hn)^[j.val] x ∈ C := ccr_iter_mem_of_closed hn hccr hx j.val
    have h2 : hat ((ccr hn)^[j.val] x) ∈ C := hhat _ h1
    have h3 : (ccr hn)^[2 * n - j.val] (hat ((ccr hn)^[j.val] x)) ∈ C :=
      ccr_iter_mem_of_closed hn hccr h2 (2 * n - j.val)
    suffices h : (ccr hn)^[2 * n - j.val] (hat ((ccr hn)^[j.val] x)) =
        (fun i : Fin n => if i = j then flipBit (x i) else x i) by
      exact h ▸ h3
    -- Check by applying (ccr hn)^[j.val] to both sides (since ccr is injective)
    have hinj : Function.Injective ((ccr hn)^[j.val]) := (ccrEquiv hn).injective.iterate j.val
    apply hinj
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega), ccr_iter_two_n]
    funext i
    dsimp [hat]
    rw [ccr_iter hn j.val (le_of_lt j.isLt) x i, ccr_iter hn j.val (le_of_lt j.isLt) _ i]
    by_cases h0 : i.val = 0
    · have hlt : i.val + j.val < n := by omega
      have heq : (⟨i.val + j.val, hlt⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp [h0, hlt, heq]
    · by_cases hlt : i.val + j.val < n
      · have hne' : (⟨i.val + j.val, hlt⟩ : Fin n) ≠ j := fun h => h0 (by
          have := congrArg Fin.val h; dsimp at this; omega)
        simp [h0, hlt, hne']
      · have hne' : (⟨i.val + j.val - n, by omega⟩ : Fin n) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [h0, hlt, hne']
  obtain ⟨x₀, hx₀⟩ := hne
  ext y
  simp only [Finset.mem_univ, iff_true]
  -- Induct on number of coordinates where y differs from x₀
  suffices ∀ k : ℕ, ∀ z : V n,
      (Finset.univ.filter fun i : Fin n => z i ≠ x₀ i).card = k → z ∈ C by
    exact this _ y rfl
  intro k
  induction k with
  | zero =>
    intro z hz
    have heq : z = x₀ := by
      funext i
      by_contra hne'
      have : i ∈ Finset.univ.filter (fun i : Fin n => z i ≠ x₀ i) := by simp [hne']
      have := Finset.card_pos.mpr ⟨i, this⟩
      omega
    exact heq ▸ hx₀
  | succ k ih =>
    intro z hz
    have hpos : 0 < (Finset.univ.filter fun i : Fin n => z i ≠ x₀ i).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hzj : z j ≠ x₀ j := (Finset.mem_filter.mp hj).2
    let z' : V n := fun i => if i = j then flipBit (z i) else z i
    have hz'j : z' j = x₀ j := by
      dsimp [z']; simp only [↓reduceIte]
      have h1 := (z j).isLt; have h2 := (x₀ j).isLt
      have hne' : (z j).val ≠ (x₀ j).val := fun h => hzj (Fin.ext h)
      apply Fin.ext
      dsimp [flipBit]
      split_ifs with h0
      · have : (z j).val = 0 := congrArg Fin.val h0
        dsimp; omega
      · have : (z j).val ≠ 0 := fun h => h0 (Fin.ext h)
        dsimp; omega
    have hfilt : (Finset.univ.filter fun i : Fin n => z' i ≠ x₀ i) =
        (Finset.univ.filter fun i : Fin n => z i ≠ x₀ i).erase j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hij : i = j
      · subst hij; simp [hz'j]
      · simp [z', hij]
    have hcard : (Finset.univ.filter fun i : Fin n => z' i ≠ x₀ i).card = k := by
      rw [hfilt, Finset.card_erase_of_mem hj, hz]; omega
    have hz'C : z' ∈ C := ih z' hcard
    have hz_eq : (fun i : Fin n => if i = j then flipBit (z' i) else z' i) = z := by
      funext i; dsimp [z']; split_ifs
      · exact flipBit_flipBit _
      · rfl
    exact hz_eq ▸ hflip j z' hz'C

/-- Cycle-joining reachability: swapping `v ∈ C` with `w ∈ C2` merges the two cycles into one. -/
lemma cycle_join_reach {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (C C2 : Finset α) (hdisj : Disjoint C C2)
    (hC_cl : ∀ x ∈ C, σ x ∈ C) (hC2_cl : ∀ x ∈ C2, σ x ∈ C2)
    {v w : α} (hv : v ∈ C) (hw : w ∈ C2)
    (hC_reach : ∀ x ∈ C, ∃ k : ℕ, σ^[k] v = x)
    (hC2_reach : ∀ x ∈ C2, ∃ k : ℕ, σ^[k] w = x) :
    let σ' := σ * Equiv.swap v w
    (∀ x ∈ C ∪ C2, σ' x ∈ C ∪ C2) ∧
    (∀ x ∈ C ∪ C2, ∃ k : ℕ, σ'^[k] v = x) := by
  intro σ'
  have hvw : v ≠ w := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hw)
  have hσ'_v : σ' v = σ w := by simp [σ']
  have hσ'_w : σ' w = σ v := by simp [σ']
  have hσ'_other : ∀ x, x ≠ v → x ≠ w → σ' x = σ x := fun x h1 h2 => by
    simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcl : ∀ x ∈ C ∪ C2, σ' x ∈ C ∪ C2 := by
    intro x hx
    by_cases h1 : x = v
    · subst h1; rw [hσ'_v]; exact Finset.mem_union_right _ (hC2_cl w hw)
    · by_cases h2 : x = w
      · subst h2; rw [hσ'_w]; exact Finset.mem_union_left _ (hC_cl v hv)
      · rw [hσ'_other x h1 h2]
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_union_left _ (hC_cl x h)
        · exact Finset.mem_union_right _ (hC2_cl x h)
  refine ⟨hcl, ?_⟩
  -- Find smallest positive period p2 of w under σ in C2
  have hex_p2 : ∃ k : ℕ, 0 < k ∧ σ^[k] w = w := by
    obtain ⟨k, hk⟩ := hC2_reach (σ⁻¹ w) (by
      have := hC2_reach w hw
      -- σ maps C2 bijectively to C2
      have hmap : C2.image σ = C2 := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr hC2_cl)
        (by rw [Finset.card_image_of_injective C2 σ.injective])
      have hw' : w ∈ C2.image σ := hmap.symm ▸ hw
      rcases Finset.mem_image.mp hw' with ⟨u, hu, huw⟩
      have : u = σ⁻¹ w := by rw [← huw]; simp
      exact this ▸ hu)
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    rw [Function.iterate_succ_apply', hk]; simp
  have hC_iter : ∀ s : ℕ, σ^[s] v ∈ C := by
    intro s; induction s with
    | zero => exact hv
    | succ s ihs => rw [Function.iterate_succ_apply']; exact hC_cl _ ihs
  have hC2_iter : ∀ s : ℕ, σ^[s] w ∈ C2 := by
    intro s; induction s with
    | zero => exact hw
    | succ s ihs => rw [Function.iterate_succ_apply']; exact hC2_cl _ ihs
  -- For any x ∈ C2, pick smallest k ≥ 1 with σ^[k] w = x; before hitting w, σ' = σ
  have hreach_C2 : ∀ x ∈ C2, ∃ k : ℕ, 1 ≤ k ∧ σ'^[k] v = x := by
    intro x hx
    have hex : ∃ k : ℕ, 1 ≤ k ∧ σ^[k] w = x := by
      obtain ⟨k, hk⟩ := hC2_reach x hx
      by_cases hk0 : k = 0
      · subst hk0; simp at hk; subst hk; exact hex_p2
      · exact ⟨k, by omega, hk⟩
    classical
    let k := Nat.find hex
    have hk_spec : 1 ≤ k ∧ σ^[k] w = x := Nat.find_spec hex
    -- Show by induction on t ≤ k that for 1 ≤ t ≤ k, σ'^[t] v = σ^[t] w
    have hagree : ∀ t, 1 ≤ t → t ≤ k → σ'^[t] v = σ^[t] w := by
      intro t
      induction t with
      | zero => intro h; omega
      | succ t ih =>
        intro _ htk
        by_cases ht0 : t = 0
        · subst ht0; simp [hσ'_v]
        · have hprev := ih (by omega) (by omega)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
          have hmem : σ^[t] w ∈ C2 := hC2_iter t
          have hnev : σ^[t] w ≠ v := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hmem)
          have hnew : σ^[t] w ≠ w := by
            intro h
            have hlt : t < k := by omega
            have hstep : σ^[k - t] w = x := by
              have := hk_spec.2
              rw [show k = (k - t) + t by omega, Function.iterate_add_apply, h] at this
              exact this
            have hlt2 : k - t < k := by omega
            have hge1 : 1 ≤ k - t := by
              by_contra h0
              have : t = k := by omega
              omega
            exact Nat.find_min hex hlt2 ⟨hge1, hstep⟩
          exact hσ'_other _ hnev hnew
    exact ⟨k, hk_spec.1, (hagree k hk_spec.1 (le_refl k)).trans hk_spec.2⟩
  -- In particular, w is reached from v in some k_w ≥ 1 steps!
  obtain ⟨kw, hkw1, hkw⟩ := hreach_C2 w hw
  -- Now reach every x ∈ C from w via σ'
  have hreach_C : ∀ x ∈ C, ∃ k : ℕ, σ'^[k] v = x := by
    intro x hx
    by_cases hxv : x = v
    · exact ⟨0, hxv.symm⟩
    · have hex : ∃ k : ℕ, 1 ≤ k ∧ σ^[k] v = x := by
        obtain ⟨k, hk⟩ := hC_reach x hx
        by_cases hk0 : k = 0
        · subst hk0; simp at hk; exact absurd hk.symm hxv
        · exact ⟨k, by omega, hk⟩
      classical
      let k := Nat.find hex
      have hk_spec : 1 ≤ k ∧ σ^[k] v = x := Nat.find_spec hex
      have hagree : ∀ t, 1 ≤ t → t ≤ k → σ'^[t] w = σ^[t] v := by
        intro t
        induction t with
        | zero => intro h; omega
        | succ t ih =>
          intro _ htk
          by_cases ht0 : t = 0
          · subst ht0; simp [hσ'_w]
          · have hprev := ih (by omega) (by omega)
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
            have hmem : σ^[t] v ∈ C := hC_iter t
            have hnew : σ^[t] v ≠ w := fun h => Finset.disjoint_left.mp hdisj hmem (h ▸ hw)
            have hnev : σ^[t] v ≠ v := by
              intro h
              have hstep : σ^[k - t] v = x := by
                have := hk_spec.2
                rw [show k = (k - t) + t by omega, Function.iterate_add_apply, h] at this
                exact this
              have hlt2 : k - t < k := by omega
              have hge1 : 1 ≤ k - t := by
                by_contra h0
                have : t = k := by omega
                omega
              exact Nat.find_min hex hlt2 ⟨hge1, hstep⟩
            exact hσ'_other _ hnev hnew
      refine ⟨k + kw, ?_⟩
      rw [Function.iterate_add_apply, hkw, hagree k hk_spec.1 (le_refl k), hk_spec.2]
  intro x hx
  rcases Finset.mem_union.mp hx with hC | hC2
  · exact hreach_C x hC
  · obtain ⟨k, _, hk⟩ := hreach_C2 x hC2
    exact ⟨k, hk⟩

/-- Existence of a full balanced de Bruijn cycle on `V n` for `n ≥ 2`. -/
lemma exists_balanced_cycle (n : ℕ) (hn : 2 ≤ n) :
    ∃ (σ : Equiv.Perm (V n)) (off : V n → ℤ),
      (∀ x : V n, ∃ k : ℕ, σ^[k] (zeroV n) = x) ∧
      (∀ x : V n, ∀ i : Fin n, ∀ hi : i.val + 1 < n, (σ x) i = x ⟨i.val + 1, hi⟩) ∧
      (∀ x : V n, 0 ≤ wt x + off x ∧ wt x + off x ≤ (n : ℤ)) ∧
      (∀ x : V n, wt (σ x) + off (σ x) - (wt x + off x) =
        2 * ((σ x ⟨n - 1, by omega⟩ : Fin 2).val : ℤ) - 1) := by
  classical
  have hn0 : 0 < n := by omega
  -- Invariant predicate parameterized by C : Finset (V n)
  let Inv : Finset (V n) → Prop := fun C =>
    ∃ (σ : Equiv.Perm (V n)) (off : V n → ℤ),
      zeroV n ∈ C ∧
      (∀ x ∈ C, ccr hn0 x ∈ C) ∧
      (∀ x ∈ C, σ x ∈ C) ∧
      (∀ x ∈ C, ∃ k : ℕ, σ^[k] (zeroV n) = x) ∧
      (∀ x, x ∉ C → σ x = ccr hn0 x) ∧
      (∀ x ∈ C, hat x ∉ C → σ x = ccr hn0 x) ∧
      (∀ x : V n, ∀ i : Fin n, ∀ hi : i.val + 1 < n, (σ x) i = x ⟨i.val + 1, hi⟩) ∧
      (∀ x ∈ C, off (ccr hn0 x) = off x) ∧
      (∀ x ∈ C, -1 ≤ off x ∧ off x ≤ 1) ∧
      (∀ x ∈ C, (x = zeroV n ∨ x = oneV n) → off x = 0) ∧
      (∀ x ∈ C, wt (σ x) + off (σ x) - (wt x + off x) =
        2 * ((σ x ⟨n - 1, by omega⟩ : Fin 2).val : ℤ) - 1)
  have hbase : Inv (ccrOrbit hn0 (zeroV n)) := by
    refine ⟨ccrEquiv hn0, fun _ => 0, mem_ccrOrbit_self hn0 _,
      fun x hx => ccr_mem_ccrOrbit hn0 hx,
      fun x hx => ccr_mem_ccrOrbit hn0 hx,
      fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩,
      fun _ _ => rfl,
      fun _ _ _ => rfl,
      fun x i hi => by simp [ccrEquiv, ccr, hi],
      fun _ _ => rfl,
      fun _ _ => ⟨by norm_num, by norm_num⟩,
      fun _ _ _ => rfl,
      fun x _ => by
        change wt (ccr hn0 x) + 0 - (wt x + 0) = 2 * ((ccr hn0 x ⟨n - 1, by omega⟩).val : ℤ) - 1
        rw [add_zero, add_zero, wt_ccr hn0 x]
        dsimp [ccr]
        have hge : ¬ (n - 1 + 1 < n) := by omega
        simp only [hge, ↓reduceDIte, flipBit_cast]
        ring⟩
  have hstep : ∀ C : Finset (V n), Inv C → C ≠ Finset.univ →
      ∃ C' : Finset (V n), C.card < C'.card ∧ Inv C' := by
    intro C hInv hne
    obtain ⟨σ, off, h0C, hC_ccr, hC_σ, hC_reach, hσ_out, hσ_guard, hσ_db,
      hoff_ccr, hoff_rng, hoff_01, hpot⟩ := hInv
    -- Find v₀ ∈ C with hat v₀ ∉ C
    have hex_v0 : ∃ v₀ ∈ C, hat v₀ ∉ C := by
      by_contra hall
      push_neg at hall
      exact hne (eq_univ_of_closed hn0 ⟨zeroV n, h0C⟩ hC_ccr hall)
    obtain ⟨v₀, hv₀C, hv₀hat⟩ := hex_v0
    -- Helper: off (comp x) = off x for x ∈ C
    have hoff_comp : ∀ x ∈ C, off (comp x) = off x := by
      intro x hx
      rw [← ccr_iter_n hn0 x]
      have hiter : ∀ k, off ((ccr hn0)^[k] x) = off x := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', hoff_ccr _ (ccr_iter_mem_of_closed hn0 hC_ccr hx k), ih]
      exact hiter n
    -- Choose v ∈ {v₀, comp v₀} so that off v + (2 * v 0 - 1) ∈ [-1, 1]
    let v : V n :=
      if off v₀ = 1 then (if v₀ ⟨0, hn0⟩ = 0 then v₀ else comp v₀)
      else if off v₀ = -1 then (if v₀ ⟨0, hn0⟩ = 1 then v₀ else comp v₀)
      else v₀
    have hv_cases : v = v₀ ∨ v = comp v₀ := by
      dsimp [v]; split_ifs <;> simp
    have hvC : v ∈ C := by
      rcases hv_cases with h | h <;> rw [h]
      · exact hv₀C
      · exact comp_mem_of_closed hn0 hC_ccr hv₀C
    have hvhat : hat v ∉ C := by
      rcases hv_cases with h | h <;> rw [h]
      · exact hv₀hat
      · intro h'; rw [hat_comp] at h'
        have := comp_mem_of_closed hn0 hC_ccr h'; rw [comp_comp] at this; exact hv₀hat this
    have hoff_v : off v = off v₀ := by
      rcases hv_cases with h | h
      · rw [h]
      · rw [h]; exact hoff_comp v₀ hv₀C
    let c : ℤ := off v + (2 * ((v ⟨0, hn0⟩).val : ℤ) - 1)
    have hc_rng : -1 ≤ c ∧ c ≤ 1 := by
      have hrng := hoff_rng v₀ hv₀C
      have hv0_lt := (v₀ ⟨0, hn0⟩).isLt
      have hbv : (v ⟨0, hn0⟩).val = 0 ∨ (v ⟨0, hn0⟩).val = 1 := by
        have := (v ⟨0, hn0⟩).isLt; omega
      dsimp [c]
      rw [hoff_v]
      by_cases h1 : off v₀ = 1
      · have hv0' : (v ⟨0, hn0⟩).val = 0 := by
          dsimp [v]; rw [if_pos h1]
          split_ifs with h0
          · exact congrArg Fin.val h0
          · dsimp [comp, flipBit]
            rw [if_neg h0]; rfl
        omega
      · by_cases h2 : off v₀ = -1
        · have hv0' : (v ⟨0, hn0⟩).val = 1 := by
            dsimp [v]; rw [if_neg h1, if_pos h2]
            split_ifs with h0
            · exact congrArg Fin.val h0
            · dsimp [comp, flipBit]
              have h0' : v₀ ⟨0, hn0⟩ = 0 := Fin.ext (by
                have hne' : (v₀ ⟨0, hn0⟩).val ≠ 1 := fun h => h0 (Fin.ext h)
                omega)
              rw [if_pos h0']; rfl
          omega
        · have h0 : off v₀ = 0 := by omega
          omega
    set C2 := ccrOrbit hn0 (hat v)
    have hdisj : Disjoint C C2 := disjoint_ccrOrbit_of_notMem hn0 hC_ccr hvhat
    have hC2_ne : C2.Nonempty := ⟨hat v, mem_ccrOrbit_self hn0 _⟩
    have hcard_lt : C.card < (C ∪ C2).card := by
      rw [Finset.card_union_of_disjoint hdisj]
      have := Finset.card_pos.mpr hC2_ne; omega
    let σ' : Equiv.Perm (V n) := σ * Equiv.swap v (hat v)
    let off' : V n → ℤ := fun x => if x ∈ C2 then c else off x
    have hσ_v : σ v = ccr hn0 v := hσ_guard v hvC hvhat
    have hσ_hatv : σ (hat v) = ccr hn0 (hat v) := hσ_out (hat v) hvhat
    have hC2_σ : ∀ x ∈ C2, σ x ∈ C2 := fun x hx => by
      have hx_notC : x ∉ C := fun h => Finset.disjoint_left.mp hdisj h hx
      rw [hσ_out x hx_notC]
      exact ccr_mem_ccrOrbit hn0 hx
    have hC_reach_v : ∀ x ∈ C, ∃ k : ℕ, σ^[k] v = x := by
      -- Since every x ∈ C is reachable from zeroV and σ is a finite perm on C, v reaches zeroV
      have h0_from_v : ∃ k : ℕ, σ^[k] v = zeroV n := by
        obtain ⟨kv, hkv⟩ := hC_reach v hvC
        have hfin : ∃ p : ℕ, 0 < p ∧ σ^[p] (zeroV n) = zeroV n := by
          have hord := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
          obtain ⟨p, hp, hpeq⟩ := hord
          refine ⟨p, hp, ?_⟩
          have : (σ ^ p) (zeroV n) = zeroV n := by rw [hpeq]; rfl
          simpa [Equiv.Perm.coe_pow] using this
        obtain ⟨p, hp, hpeq⟩ := hfin
        have hmult : ∀ m : ℕ, σ^[m * p] (zeroV n) = zeroV n := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Nat.succ_mul, Function.iterate_add_apply, hpeq, ihm]
        refine ⟨(kv + 1) * p - kv, ?_⟩
        rw [← hkv, ← Function.iterate_add_apply, Nat.sub_add_cancel (by nlinarith), hmult]
      obtain ⟨k0, hk0⟩ := h0_from_v
      intro x hx
      obtain ⟨kx, hkx⟩ := hC_reach x hx
      refine ⟨kx + k0, ?_⟩
      rw [Function.iterate_add_apply, hk0, hkx]
    have hC2_iter : ∀ k : ℕ, σ^[k] (hat v) = (ccr hn0)^[k] (hat v) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        have hmem : (ccr hn0)^[k] (hat v) ∈ C2 :=
          ccr_iter_mem_of_closed hn0 (fun _ h => ccr_mem_ccrOrbit hn0 h)
            (mem_ccrOrbit_self hn0 _) k
        exact hσ_out _ (fun h => Finset.disjoint_left.mp hdisj h hmem)
    have hC2_reach_w : ∀ x ∈ C2, ∃ k : ℕ, σ^[k] (hat v) = x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact ⟨k, hC2_iter k⟩
    obtain ⟨hjoin_cl, hjoin_reach_v⟩ :=
      cycle_join_reach σ C C2 hdisj hC_σ hC2_σ hvC (mem_ccrOrbit_self hn0 _)
        hC_reach_v hC2_reach_w
    have hjoin_reach_0 : ∀ x ∈ C ∪ C2, ∃ k : ℕ, σ'^[k] (zeroV n) = x := by
      -- Since v reaches zeroV and v reaches everything in C ∪ C2, zeroV reaches v and everything!
      obtain ⟨k0, hk0⟩ := hjoin_reach_v (zeroV n) (Finset.mem_union_left _ h0C)
      have hfin : ∃ p : ℕ, 0 < p ∧ σ'^[p] v = v := by
        obtain ⟨p, hp, hpeq⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ')
        refine ⟨p, hp, ?_⟩
        have : (σ' ^ p) v = v := by rw [hpeq]; rfl
        simpa [Equiv.Perm.coe_pow] using this
      obtain ⟨p, hp, hpeq⟩ := hfin
      have hmult : ∀ m : ℕ, σ'^[m * p] v = v := by
        intro m; induction m with
        | zero => simp
        | succ m ihm => rw [Nat.succ_mul, Function.iterate_add_apply, hpeq, ihm]
      intro x hx
      obtain ⟨kx, hkx⟩ := hjoin_reach_v x hx
      change (σ'^[k0]) v = zeroV n at hk0
      change (σ'^[kx]) v = x at hkx
      refine ⟨kx + ((k0 + 1) * p - k0), ?_⟩
      rw [← hk0, ← Function.iterate_add_apply, add_assoc,
        Nat.sub_add_cancel (by nlinarith), Function.iterate_add_apply, hmult, hkx]
    refine ⟨C ∪ C2, hcard_lt, σ', off', Finset.mem_union_left _ h0C, ?_, hjoin_cl,
      hjoin_reach_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ccr-closed
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (hC_ccr x h)
      · exact Finset.mem_union_right _ (ccr_mem_ccrOrbit hn0 h)
    · -- outside C ∪ C2
      intro x hx
      have h1 : x ≠ v := fun h => hx (Finset.mem_union_left _ (h ▸ hvC))
      have h2 : x ≠ hat v := fun h => hx (Finset.mem_union_right _ (h ▸ mem_ccrOrbit_self hn0 _))
      have hnotC : x ∉ C := fun h => hx (Finset.mem_union_left _ h)
      simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2, hσ_out x hnotC]
    · -- swap_guard
      intro x hx hhat_not
      have h1 : x ≠ v := fun h => hhat_not (Finset.mem_union_right _ (h ▸ mem_ccrOrbit_self hn0 _))
      have h2 : x ≠ hat v := fun h => by
        have : hat x = v := by rw [h, hat_hat]
        exact hhat_not (Finset.mem_union_left _ (this ▸ hvC))
      rw [show σ' x = σ x by simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]]
      rcases Finset.mem_union.mp hx with h | h
      · exact hσ_guard x h (fun hh => hhat_not (Finset.mem_union_left _ hh))
      · exact hσ_out x (fun hh => Finset.disjoint_left.mp hdisj hh h)
    · -- de Bruijn property
      intro x i hi
      by_cases h1 : x = v
      · subst h1
        simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
        rw [hσ_db (hat v) i hi]
        dsimp [hat]
      · by_cases h2 : x = hat v
        · subst h2
          simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
          rw [hσ_db v i hi]
          dsimp [hat]
        · simp only [σ', Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hσ_db x i hi
    · -- off' constant on ccr-orbits
      intro x hx
      dsimp [off']
      rcases Finset.mem_union.mp hx with h | h
      · have h1 : x ∉ C2 := Finset.disjoint_left.mp hdisj h
        have h2 : ccr hn0 x ∉ C2 := Finset.disjoint_left.mp hdisj (hC_ccr x h)
        simp [h1, h2, hoff_ccr x h]
      · have h2 : ccr hn0 x ∈ C2 := ccr_mem_ccrOrbit hn0 h
        simp [h, h2]
    · -- off' range
      intro x hx
      dsimp [off']
      split_ifs with h
      · exact hc_rng
      · rcases Finset.mem_union.mp hx with hC | hC2
        · exact hoff_rng x hC
        · exact absurd hC2 h
    · -- off' on zeroV and oneV
      intro x _ h01
      have h01C : x ∈ C := by
        rcases h01 with rfl | rfl
        · exact h0C
        · rw [← comp_zeroV n]; exact comp_mem_of_closed hn0 hC_ccr h0C
      have hxnotC2 : x ∉ C2 := Finset.disjoint_left.mp hdisj h01C
      simp [off', hxnotC2, hoff_01 x h01C h01]
    · -- potential equation
      intro x hx
      by_cases h1 : x = v
      · subst h1
        have hσ'v : σ' v = ccr hn0 (hat v) := by simp [σ', hσ_hatv]
        have hmemC2 : ccr hn0 (hat v) ∈ C2 := ccr_mem_ccrOrbit hn0 (mem_ccrOrbit_self hn0 _)
        have hvnotC2 : v ∉ C2 := Finset.disjoint_left.mp hdisj hvC
        rw [hσ'v]
        simp only [off', hmemC2, hvnotC2, ↓reduceIte]
        have hwt1 := wt_ccr hn0 (hat v)
        have hwt2 := wt_hat hn0 v
        have hhat0 : ((hat v ⟨0, hn0⟩).val : ℤ) = 1 - ((v ⟨0, hn0⟩).val : ℤ) := by
          simp [hat, flipBit_cast]
        have hlast : ((ccr hn0 (hat v) ⟨n - 1, by omega⟩).val : ℤ) = ((v ⟨0, hn0⟩).val : ℤ) := by
          dsimp [ccr, hat]
          have hge : ¬ (n - 1 + 1 < n) := by omega
          simp [hge, flipBit_flipBit]
        rw [hlast]
        dsimp [c]
        linarith
      · by_cases h2 : x = hat v
        · subst h2
          have hσ'w : σ' (hat v) = ccr hn0 v := by simp [σ', hσ_v]
          have hmemC : ccr hn0 v ∈ C := hC_ccr v hvC
          have hnotC2 : ccr hn0 v ∉ C2 := Finset.disjoint_left.mp hdisj hmemC
          have hwinC2 : hat v ∈ C2 := mem_ccrOrbit_self hn0 _
          rw [hσ'w]
          simp only [off', hnotC2, hwinC2, ↓reduceIte, hoff_ccr v hvC]
          have hwt1 := wt_ccr hn0 v
          have hwt2 := wt_hat hn0 v
          have hlast : ((ccr hn0 v ⟨n - 1, by omega⟩).val : ℤ) = 1 - ((v ⟨0, hn0⟩).val : ℤ) := by
            dsimp [ccr]
            have hge : ¬ (n - 1 + 1 < n) := by omega
            simp [hge, flipBit_cast]
          rw [hlast]
          dsimp [c]
          linarith
        · have hσ'x : σ' x = σ x := by simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [hσ'x]
          rcases Finset.mem_union.mp hx with hC | hC2
          · have hxnotC2 : x ∉ C2 := Finset.disjoint_left.mp hdisj hC
            have hσxnotC2 : σ x ∉ C2 := Finset.disjoint_left.mp hdisj (hC_σ x hC)
            simp only [off', hxnotC2, hσxnotC2, ↓reduceIte]
            exact hpot x hC
          · have hxnotC : x ∉ C := fun h => Finset.disjoint_left.mp hdisj h hC2
            have hσx : σ x = ccr hn0 x := hσ_out x hxnotC
            have hσxC2 : ccr hn0 x ∈ C2 := hσx ▸ hC2_σ x hC2
            rw [hσx]
            simp only [off', hC2, hσxC2, ↓reduceIte]
            have hwt := wt_ccr hn0 x
            have hlast : ((ccr hn0 x ⟨n - 1, by omega⟩).val : ℤ) = 1 - ((x ⟨0, hn0⟩).val : ℤ) := by
              dsimp [ccr]
              have hge : ¬ (n - 1 + 1 < n) := by omega
              simp [hge, flipBit_cast]
            rw [hlast]
            linarith
  -- Induct on Fintype.card (V n) - C.card to reach C = Finset.univ
  have hfull : Inv Finset.univ := by
    suffices ∀ d : ℕ, ∀ C : Finset (V n), Fintype.card (V n) - C.card ≤ d → Inv C → Inv Finset.univ by
      exact this (Fintype.card (V n)) (ccrOrbit hn0 (zeroV n)) (Nat.sub_le _ _) hbase
    intro d
    induction d with
    | zero =>
      intro C hd hInv
      have heq : C = Finset.univ := Finset.eq_univ_of_card C (by
        have hle : C.card ≤ Fintype.card (V n) := Finset.card_le_univ C
        omega)
      exact heq ▸ hInv
    | succ d ih =>
      intro C hd hInv
      by_cases hU : C = Finset.univ
      · exact hU ▸ hInv
      · obtain ⟨C', hlt, hInv'⟩ := hstep C hInv hU
        exact ih C' (by omega) hInv'
  obtain ⟨σ, off, _, _, _, hreach, _, _, hdb, _, hrng, h01, hpot⟩ := hfull
  refine ⟨σ, off, fun x => hreach x (Finset.mem_univ x), hdb, ?_, fun x => hpot x (Finset.mem_univ x)⟩
  intro x
  have hwb := wt_bounds x
  have hr := hrng x (Finset.mem_univ x)
  by_cases h0 : x = zeroV n
  · have := h01 x (Finset.mem_univ x) (Or.inl h0); omega
  · by_cases h1 : x = oneV n
    · have := h01 x (Finset.mem_univ x) (Or.inr h1); omega
    · have hlo := wt_pos_of_ne_zero h0
      have hhi := wt_lt_of_ne_one h1
      omega

end OMA.P_de_bruijn_R1_H1

theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R1.H1 := by
  intro n hn
  obtain ⟨σ, off, hreach, hdb, hbounds, hpot⟩ := OMA.P_de_bruijn_R1_H1.exists_balanced_cycle n hn
  let v0 := OMA.P_de_bruijn_R1_H1.zeroV n
  let w : ℕ → Fin 2 := fun t => (σ^[t + 1] v0) ⟨n - 1, by omega⟩
  -- Orbit of v0 under σ has size 2^n, so σ^[2^n] v0 = v0 and σ^[i] v0 are distinct for i < 2^n
  have hcardV : Fintype.card (OMA.P_de_bruijn_R1_H1.V n) = 2 ^ n := by
    simp [OMA.P_de_bruijn_R1_H1.V]
  -- Find minimal positive period p of v0 under σ
  have hex_p : ∃ p : ℕ, 0 < p ∧ σ^[p] v0 = v0 := by
    obtain ⟨p, hp, hpeq⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
    refine ⟨p, hp, ?_⟩
    have : (σ ^ p) v0 = v0 := by rw [hpeq]; rfl
    simpa [Equiv.Perm.coe_pow] using this
  classical
  let p := Nat.find hex_p
  have hp_spec : 0 < p ∧ σ^[p] v0 = v0 := Nat.find_spec hex_p
  have hp_inj : ∀ i j, i < p → j < p → σ^[i] v0 = σ^[j] v0 → i = j := by
    intro i j hi hj heq
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi heq.symm (by omega)).symm
    by_contra hne
    have hlt : 0 < j - i := by omega
    have hltp : j - i < p := by omega
    have hinj : Function.Injective (σ^[i]) := σ.injective.iterate i
    have hper : σ^[j - i] v0 = v0 := by
      apply hinj
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, heq]
    exact Nat.find_min hex_p hltp ⟨hlt, hper⟩
  have hp_surj : (Finset.range p).image (fun k => σ^[k] v0) = Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    obtain ⟨k, rfl⟩ := hreach x
    refine ⟨k % p, Nat.mod_lt k hp_spec.1, ?_⟩
    have hmult : ∀ m : ℕ, σ^[m * p] v0 = v0 := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Nat.succ_mul, Function.iterate_add_apply, hp_spec.2, ihm]
    have hdm := Nat.div_add_mod k p
    have hk_eq : k = k % p + (k / p) * p := by nlinarith
    conv_rhs => rw [hk_eq, Function.iterate_add_apply]
    change (σ^[k % p]) v0 = (σ^[k % p]) ((σ^[k / p * p]) v0)
    rw [hmult]
  have hp_eq : p = 2 ^ n := by
    have h1 : ((Finset.range p).image (fun k => σ^[k] v0)).card = p := by
      rw [Finset.card_image_of_injOn (fun i hi j hj h =>
        hp_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h), Finset.card_range]
    rw [hp_surj, Finset.card_univ, hcardV] at h1
    exact h1.symm
  -- Window property: for t < n, (σ^[i + n] v0) t = w (i + t.val)
  have hwin : ∀ (i : ℕ) (t : Fin n), (σ^[i + n] v0) t = w (i + t.val) := by
    intro i t
    have hback : ∀ m : ℕ, ∀ hm : m ≤ n - 1 - t.val,
        (σ^[i + n] v0) t = (σ^[i + n - m] v0) ⟨t.val + m, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        rw [ihm (by omega)]
        have heq : i + n - m = (i + n - (m + 1)) + 1 := by omega
        rw [heq, Function.iterate_succ_apply']
        have h := hdb (σ^[i + n - (m + 1)] v0) ⟨t.val + m, by omega⟩ (by dsimp; omega)
        convert h using 2
        apply Fin.ext; dsimp; omega
    rw [hback (n - 1 - t.val) (le_refl _)]
    have h1 : i + n - (n - 1 - t.val) = i + t.val + 1 := by omega
    have h2 : (⟨t.val + (n - 1 - t.val), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · -- Periodicity
    intro i
    change (σ^[i + 2 ^ n + 1] v0) ⟨n - 1, by omega⟩ = (σ^[i + 1] v0) ⟨n - 1, by omega⟩
    rw [show i + 2 ^ n + 1 = (i + 1) + p by omega, Function.iterate_add_apply, hp_spec.2]
  · -- Distinct windows
    intro i j hi hj hsame
    have hvec : σ^[i + n] v0 = σ^[j + n] v0 := by
      funext t
      rw [hwin i t, hwin j t, hsame t.val t.isLt]
    have hinj : Function.Injective (σ^[n]) := σ.injective.iterate n
    have hvec' : σ^[i] v0 = σ^[j] v0 := by
      apply hinj
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm n i, add_comm n j]
      exact hvec
    exact hp_inj i j (hp_eq.symm ▸ hi) (hp_eq.symm ▸ hj) hvec'
  · -- Discrepancy ≤ n
    intro s L a b _
    have htele : ∀ L' : ℕ, (OMA.S_de_bruijn_minimum_discrepancy.occ w 1 s L' : ℤ) -
        (OMA.S_de_bruijn_minimum_discrepancy.occ w 0 s L' : ℤ) =
        (OMA.P_de_bruijn_R1_H1.wt (σ^[s + L'] v0) + off (σ^[s + L'] v0)) -
        (OMA.P_de_bruijn_R1_H1.wt (σ^[s] v0) + off (σ^[s] v0)) := by
      intro L'
      induction L' with
      | zero => simp [OMA.S_de_bruijn_minimum_discrepancy.occ]
      | succ L' ih =>
        have hstep_occ : ∀ c : Fin 2,
            OMA.S_de_bruijn_minimum_discrepancy.occ w c s (L' + 1) =
              OMA.S_de_bruijn_minimum_discrepancy.occ w c s L' +
                if w (s + L') = c then 1 else 0 := by
          intro c
          simp only [OMA.S_de_bruijn_minimum_discrepancy.occ, List.range_succ, List.filter_append,
            List.length_append, List.filter_cons, List.filter_nil]
          split_ifs <;> simp_all
        rw [hstep_occ 1, hstep_occ 0]
        push_cast
        have hp_step := hpot (σ^[s + L'] v0)
        rw [← Function.iterate_succ_apply' σ (s + L') v0] at hp_step
        change OMA.P_de_bruijn_R1_H1.wt (σ^[s + L' + 1] v0) + off (σ^[s + L' + 1] v0) -
            (OMA.P_de_bruijn_R1_H1.wt (σ^[s + L'] v0) + off (σ^[s + L'] v0)) =
            2 * ((w (s + L')).val : ℤ) - 1 at hp_step
        rw [show s + (L' + 1) = s + L' + 1 by omega]
        have hw_case : w (s + L') = 0 ∨ w (s + L') = 1 := by
          have hlt := (w (s + L')).isLt
          by_cases h0 : (w (s + L')).val = 0
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by omega)
        rcases hw_case with h0 | h1
        · rw [h0] at hp_step
          simp only [h0, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_sub] at hp_step ⊢
          have hne01 : ((0 : Fin 2) = 1) ↔ False := by decide
          simp only [hne01, ↓reduceIte, add_zero]
          linarith
        · rw [h1] at hp_step
          simp only [h1, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one] at hp_step ⊢
          have hne10 : ((1 : Fin 2) = 0) ↔ False := by decide
          simp only [hne10, ↓reduceIte, add_zero]
          linarith
    have ht := htele L
    have hb1 := hbounds (σ^[s + L] v0)
    have hb2 := hbounds (σ^[s] v0)
    have ha : a = 0 ∨ a = 1 := by
      have := a.isLt; by_cases h : a.val = 0; · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    have hb : b = 0 ∨ b = 1 := by
      have := b.isLt; by_cases h : b.val = 0; · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
