import OMAStatements.S_sync_avoiding_word_2n_2
import Mathlib.Tactic

/-!
Disproof of `sync-avoiding-word-2n-2` via the binary two-cycle-and-gate construction.

Source (pure mathematics, independently formalized in Lean v4.33.1):
Nazeeh Abdul-Hadi, "Superlinear state avoidance in binary synchronizing automata",
hexagon:2612.08258v1 (November 29, 2026; published December 26, 2026), Theorem 1
with parameters K = 4, m = 512, D = 20*m = 10240, T = 18*m = 9216, N = 2*D + 1 = 20481.

States in Fin 20481:
* 0 represents q
* 1 + i (0 <= i < D) represents G_i
* 1 + D + i (0 <= i < D) represents O_i

Alphabet Fin 2:
* 0 is the gate letter a
* 1 is the clock letter b

Every avoiding word for q contains an initial gate and at least K + 1 = 5 subsequent
expensive blocks of length at least D - 3*m + 2 = 8706, giving length at least
1 + 5 * 8706 = 43531 > 40960 = 2*N - 2.
-/

namespace SyncDisproof261208258

open OMA.S_sync_avoiding_word_2n_2


def qS : Fin 20481 := ⟨0, by decide⟩

def gS (i : ℕ) : Fin 20481 := ⟨1 + i % 10240, by omega⟩

def oS (i : ℕ) : Fin 20481 := ⟨1 + 10240 + i % 10240, by omega⟩

def bit3 (j : ℕ) : ℕ := (j / 8) % 2

def δ : Aut 20481 2 := fun s c =>
  if c.val = 0 then
    if s.val = 0 then gS 0
    else if s.val ≤ 10240 then
      let i := s.val - 1
      if i = 9216 then oS 0 else qS
    else
      let i := s.val - 1 - 10240
      if 9216 ≤ i ∧ i < 9216 + 512 then
        let j := i - 9216
        if bit3 j = 0 then qS else oS ((2 * j) % 512)
      else oS (i % 512)
  else
    if s.val = 0 then qS
    else if s.val ≤ 10240 then gS (s.val - 1 + 1)
    else oS (s.val - 1 - 10240 + 1)

private lemma gS_mod (i : ℕ) : gS (i % 10240) = gS i := by
  apply Fin.ext; simp [gS]

private lemma oS_mod (i : ℕ) : oS (i % 10240) = oS i := by
  apply Fin.ext; simp [oS]

private lemma oS_eq_of_mod {i j : ℕ} (h : i % 10240 = j % 10240) : oS i = oS j := by
  apply Fin.ext; simp [oS, h]

private lemma gS_eq_of_mod {i j : ℕ} (h : i % 10240 = j % 10240) : gS i = gS j := by
  apply Fin.ext; simp [gS, h]

private lemma step_a_q : δ qS (0 : Fin 2) = gS 0 := by
  simp [δ, qS]

private lemma step_a_g (i : ℕ) :
    δ (gS i) (0 : Fin 2) = if i % 10240 = 9216 then oS 0 else qS := by
  unfold δ gS
  have h2 : 1 + i % 10240 ≤ 10240 := by omega
  have hs : 1 + i % 10240 - 1 = i % 10240 := by omega
  simp only [Fin.val_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and, h2, hs]

private lemma step_a_o (i : ℕ) :
    δ (oS i) (0 : Fin 2) =
      if 9216 ≤ i % 10240 ∧ i % 10240 < 9216 + 512 then
        if bit3 (i % 10240 - 9216) = 0 then qS else oS ((2 * (i % 10240 - 9216)) % 512)
      else oS (i % 512) := by
  unfold δ oS
  have h2 : ¬ (1 + 10240 + i % 10240 ≤ 10240) := by omega
  have h3 : (i % 10240) % 512 = i % 512 := Nat.mod_mod_of_dvd i (by omega)
  have hs : 1 + 10240 + i % 10240 - 1 - 10240 = i % 10240 := by omega
  simp only [Fin.val_zero, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, false_and, h2, hs, h3]

private lemma step_b_q : δ qS (1 : Fin 2) = qS := by
  simp [δ, qS]

private lemma step_b_g (i : ℕ) : δ (gS i) (1 : Fin 2) = gS (i + 1) := by
  unfold δ gS
  apply Fin.ext
  have h2 : 1 + i % 10240 ≤ 10240 := by omega
  have hs : 1 + i % 10240 - 1 + 1 = i % 10240 + 1 := by omega
  simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, false_and, h2, hs,
    Nat.mod_add_mod]

private lemma step_b_o (i : ℕ) : δ (oS i) (1 : Fin 2) = oS (i + 1) := by
  unfold δ oS
  apply Fin.ext
  have h2 : ¬ (1 + 10240 + i % 10240 ≤ 10240) := by omega
  have hs : 1 + 10240 + i % 10240 - 1 - 10240 + 1 = i % 10240 + 1 := by omega
  simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, false_and, h2, hs,
    Nat.mod_add_mod]

private lemma act_append (w₁ w₂ : List (Fin 2)) (s : Fin 20481) :
    act δ (w₁ ++ w₂) s = act δ w₂ (act δ w₁ s) := by
  simp [act, List.foldl_append]

private lemma act_singleton (c : Fin 2) (s : Fin 20481) :
    act δ [c] s = δ s c := rfl

private lemma act_b_q (t : ℕ) : act δ (List.replicate t (1 : Fin 2)) qS = qS := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, act, List.foldl_cons, step_b_q]
    exact ih

private lemma act_b_g (t i : ℕ) : act δ (List.replicate t (1 : Fin 2)) (gS i) = gS (i + t) := by
  induction t generalizing i with
  | zero => simp [act]
  | succ t ih =>
    rw [List.replicate_succ, act, List.foldl_cons, step_b_g]
    have := ih (i + 1)
    simp only [act] at this ⊢
    rw [this, show i + 1 + t = i + (t + 1) by omega]

private lemma act_b_o (t i : ℕ) : act δ (List.replicate t (1 : Fin 2)) (oS i) = oS (i + t) := by
  induction t generalizing i with
  | zero => simp [act]
  | succ t ih =>
    rw [List.replicate_succ, act, List.foldl_cons, step_b_o]
    have := ih (i + 1)
    simp only [act] at this ⊢
    rw [this, show i + 1 + t = i + (t + 1) by omega]

private lemma strong_δ : Strong δ := by
  have to_q : ∀ s : Fin 20481, ∃ w : List (Fin 2), act δ w s = qS := by
    intro s
    by_cases h0 : s.val = 0
    · exact ⟨[], by apply Fin.ext; simp [act, qS, h0]⟩
    · by_cases h1 : s.val ≤ 10240
      · let i := s.val - 1
        have hs : s = gS i := by apply Fin.ext; simp [gS, i]; omega
        refine ⟨List.replicate (10240 - i) (1 : Fin 2) ++ [(0 : Fin 2)], ?_⟩
        rw [hs, act_append, act_b_g, act_singleton, step_a_g]
        have : (i + (10240 - i)) % 10240 = 0 := by
          rw [show i + (10240 - i) = 10240 by omega, Nat.mod_self]
        rw [this]; simp
      · let i := s.val - 1 - 10240
        have hs : s = oS i := by apply Fin.ext; simp [oS, i]; omega
        refine ⟨List.replicate (9216 + 10240 - i) (1 : Fin 2) ++ [(0 : Fin 2)], ?_⟩
        rw [hs, act_append, act_b_o, act_singleton, step_a_o]
        have : (i + (9216 + 10240 - i)) % 10240 = 9216 := by
          rw [show i + (9216 + 10240 - i) = 9216 + 10240 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]; simp [bit3]
  have from_q : ∀ s : Fin 20481, ∃ w : List (Fin 2), act δ w qS = s := by
    intro s
    by_cases h0 : s.val = 0
    · exact ⟨[], by apply Fin.ext; exact h0.symm⟩
    · by_cases h1 : s.val ≤ 10240
      · let i := s.val - 1
        have hs : s = gS i := by apply Fin.ext; simp [gS, i]; omega
        refine ⟨[(0 : Fin 2)] ++ List.replicate i (1 : Fin 2), ?_⟩
        rw [hs, act_append, act_singleton, step_a_q, act_b_g, zero_add]
      · let i := s.val - 1 - 10240
        have hs : s = oS i := by apply Fin.ext; simp [oS, i]; omega
        refine ⟨[(0 : Fin 2)] ++ List.replicate 9216 (1 : Fin 2) ++
                [(0 : Fin 2)] ++ List.replicate i (1 : Fin 2), ?_⟩
        rw [hs]
        have hT : 9216 % 10240 = 9216 := Nat.mod_eq_of_lt (by omega)
        simp only [act_append, act_singleton, step_a_q, act_b_g, zero_add, step_a_g, hT,
          ↓reduceIte, act_b_o]
  intro s t
  obtain ⟨w₁, hw₁⟩ := to_q s
  obtain ⟨w₂, hw₂⟩ := from_q t
  exact ⟨w₁ ++ w₂, by rw [act_append, hw₁, hw₂]⟩

private def blk (t : ℕ) : List (Fin 2) := List.replicate t (1 : Fin 2) ++ [(0 : Fin 2)]

private lemma act_blk_q (t : ℕ) : act δ (blk t) qS = gS 0 := by
  simp [blk, act_append, act_b_q, act_singleton, step_a_q]

private lemma act_blk_g0 (t : ℕ) :
    act δ (blk t) (gS 0) = if t % 10240 = 9216 then oS 0 else qS := by
  simp [blk, act_append, act_b_g, act_singleton, step_a_g]

private lemma act_blk_o (t j : ℕ) :
    act δ (blk t) (oS j) =
      if 9216 ≤ (j + t) % 10240 ∧ (j + t) % 10240 < 9216 + 512 then
        if bit3 ((j + t) % 10240 - 9216) = 0 then qS else oS ((2 * ((j + t) % 10240 - 9216)) % 512)
      else oS ((j + t) % 512) := by
  simp [blk, act_append, act_b_o, act_singleton, step_a_o]

private lemma act_blk_T_o_anchor {j : ℕ} (hj : j < 512) :
    act δ (blk 9216) (oS j) =
      if bit3 j = 0 then qS else oS ((2 * j) % 512) := by
  rw [act_blk_o]
  have hmod : (j + 9216) % 10240 = 9216 + j := by
    rw [Nat.mod_eq_of_lt (by omega : j + 9216 < 10240)]; omega
  rw [hmod, if_pos (by omega), show 9216 + j - 9216 = j by omega]

private lemma step_a_mem (s : Fin 20481) :
    act δ [(0 : Fin 2)] s = qS ∨
    act δ [(0 : Fin 2)] s = gS 0 ∨
    ∃ j < 512, act δ [(0 : Fin 2)] s = oS j := by
  rw [act_singleton]
  by_cases h0 : s.val = 0
  · have : s = qS := Fin.ext h0
    rw [this, step_a_q]; exact Or.inr (Or.inl rfl)
  · by_cases h1 : s.val ≤ 10240
    · have : s = gS (s.val - 1) := by apply Fin.ext; simp [gS]; omega
      rw [this, step_a_g]
      split_ifs
      · exact Or.inr (Or.inr ⟨0, by norm_num, rfl⟩)
      · exact Or.inl rfl
    · have : s = oS (s.val - 1 - 10240) := by apply Fin.ext; simp [oS]; omega
      rw [this, step_a_o]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩)
      · exact Or.inr (Or.inr ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩)

private lemma blkT_U {s : Fin 20481} (hs : s = qS ∨ s = gS 0 ∨ s = oS 0) :
    act δ (blk 9216) s = qS ∨ act δ (blk 9216) s = gS 0 ∨ act δ (blk 9216) s = oS 0 := by
  rcases hs with rfl | rfl | rfl
  · rw [act_blk_q]; exact Or.inr (Or.inl rfl)
  · rw [act_blk_g0, if_pos (by norm_num)]; exact Or.inr (Or.inr rfl)
  · rw [act_blk_T_o_anchor (by decide)]; simp [bit3]

private lemma blkT_pow_anchor (k : ℕ) : ∀ (j d : ℕ), j < 512 → 2 ^ d ∣ j →
    act δ (List.replicate k (blk 9216)).flatten (oS j) = qS ∨
    act δ (List.replicate k (blk 9216)).flatten (oS j) = gS 0 ∨
    ∃ j' < 512, 2 ^ (d + k) ∣ j' ∧ act δ (List.replicate k (blk 9216)).flatten (oS j) = oS j' := by
  induction k with
  | zero =>
    intro j d hj hd
    exact Or.inr (Or.inr ⟨j, hj, by simpa using hd, rfl⟩)
  | succ k ih =>
    intro j d hj hd
    rw [List.replicate_succ, List.flatten_cons, act_append, act_blk_T_o_anchor hj]
    split_ifs with hb
    · have Uinv : ∀ r, ∀ s, (s = qS ∨ s = gS 0 ∨ s = oS 0) →
          act δ (List.replicate r (blk 9216)).flatten s = qS ∨
          act δ (List.replicate r (blk 9216)).flatten s = gS 0 ∨
          act δ (List.replicate r (blk 9216)).flatten s = oS 0 := by
        intro r
        induction r with
        | zero => intro s hs; exact hs
        | succ r ihr =>
          intro s hs
          rw [List.replicate_succ, List.flatten_cons, act_append]
          exact ihr _ (blkT_U hs)
      rcases Uinv k qS (Or.inl rfl) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨0, by norm_num, dvd_zero _, h⟩)
    · have hj' : (2 * j) % 512 < 512 := Nat.mod_lt _ (by norm_num)
      have hd' : 2 ^ (d + 1) ∣ (2 * j) % 512 := by
        by_cases hle : d + 1 ≤ 9
        · obtain ⟨t, ht⟩ := hd
          have hm_dvd : 2 ^ (d + 1) ∣ 512 := Nat.pow_dvd_pow 2 hle
          refine Nat.dvd_mod_iff hm_dvd |>.mpr ?_
          rw [pow_succ, mul_comm (2 ^ d) 2, ht]
          exact ⟨t, by ring⟩
        · have h16 : 16 ∣ j := (Nat.pow_dvd_pow 2 (by omega : 4 ≤ d)).trans hd
          have : bit3 j = 0 := by unfold bit3; omega
          exact absurd this hb
      rcases ih ((2 * j) % 512) (d + 1) hj' hd' with h | h | ⟨j', hj'512, hdiv, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j', hj'512, by rwa [show d + 1 + k = d + (k + 1) by omega] at hdiv, h⟩)

private lemma reset_δ : ∃ w : List (Fin 2), Reset δ w := by
  let wU : List (Fin 2) := [(0 : Fin 2)] ++ (List.replicate 5 (blk 9216)).flatten
  let w := wU ++ blk (9216 + 1) ++ blk 9216 ++ blk (9216 + 1)
  have hU : ∀ s : Fin 20481,
      act δ wU s = qS ∨ act δ wU s = gS 0 ∨ act δ wU s = oS 0 := by
    intro s
    have hstepU : ∀ r, ∀ x, (x = qS ∨ x = gS 0 ∨ x = oS 0) →
        act δ (List.replicate r (blk 9216)).flatten x = qS ∨
        act δ (List.replicate r (blk 9216)).flatten x = gS 0 ∨
        act δ (List.replicate r (blk 9216)).flatten x = oS 0 := by
      intro r
      induction r with
      | zero => intro x hx; exact hx
      | succ r ihr =>
        intro x hx
        rw [List.replicate_succ, List.flatten_cons, act_append]
        exact ihr _ (blkT_U hx)
    dsimp only [wU]
    rw [act_append]
    rcases step_a_mem s with h | h | ⟨j, hj, h⟩
    · rw [h]; exact hstepU 5 qS (Or.inl rfl)
    · rw [h]; exact hstepU 5 (gS 0) (Or.inr (Or.inl rfl))
    · rw [h]
      have h4 := blkT_pow_anchor 4 j 0 hj (by simp)
      have h5 : (List.replicate 5 (blk 9216)).flatten =
          (List.replicate 4 (blk 9216)).flatten ++ blk 9216 := by
        rw [show (5 : ℕ) = 4 + 1 by rfl, List.replicate_add, List.flatten_append]
        simp
      rw [h5, act_append]
      rcases h4 with h' | h' | ⟨j', hj', h16, h'⟩
      · rw [h']; exact blkT_U (Or.inl rfl)
      · rw [h']; exact blkT_U (Or.inr (Or.inl rfl))
      · rw [h', act_blk_T_o_anchor hj']
        have hb0 : bit3 j' = 0 := by
          unfold bit3
          have : 16 ∣ j' := by simpa using h16
          omega
        simp [hb0]
  refine ⟨w, qS, fun s => ?_⟩
  dsimp only [w]
  rw [act_append, act_append, act_append]
  have h1 : act δ (blk (9216 + 1)) (act δ wU s) = qS ∨
            act δ (blk (9216 + 1)) (act δ wU s) = gS 0 := by
    rcases hU s with h | h | h
    · rw [h, act_blk_q]; exact Or.inr rfl
    · rw [h, act_blk_g0, if_neg (by norm_num)]; exact Or.inl rfl
    · rw [h, act_blk_o]
      have hmod : (0 + (9216 + 1)) % 10240 = 9216 + 1 := by omega
      rw [hmod, if_pos (by norm_num)]
      have hb : bit3 (9216 + 1 - 9216) = 0 := by decide
      rw [hb, if_pos rfl]; exact Or.inl rfl
  have h2 : act δ (blk 9216) (act δ (blk (9216 + 1)) (act δ wU s)) = gS 0 ∨
            act δ (blk 9216) (act δ (blk (9216 + 1)) (act δ wU s)) = oS 0 := by
    rcases h1 with h | h
    · rw [h, act_blk_q]; exact Or.inl rfl
    · rw [h, act_blk_g0, if_pos (by norm_num)]; exact Or.inr rfl
  rcases h2 with h | h
  · rw [h, act_blk_g0, if_neg (by norm_num)]
  · rw [h, act_blk_o]
    have hmod : (0 + (9216 + 1)) % 10240 = 9216 + 1 := by omega
    rw [hmod, if_pos (by norm_num)]
    have hb : bit3 (9216 + 1 - 9216) = 0 := by decide
    rw [hb, if_pos rfl]

private def isExp (t : ℕ) : Bool :=
  decide (9216 - 512 + 1 ≤ t % 10240 ∧ t % 10240 ≤ 9216 + 512 - 1)

private def expCount (bs : List ℕ) : ℕ :=
  (bs.filter isExp).length

private def blocksLen (bs : List ℕ) : ℕ :=
  (bs.map (· + 1)).sum

private def splitBlocks : List (Fin 2) → List ℕ × ℕ
  | [] => ([], 0)
  | c :: cs =>
    let (bs, tail) := splitBlocks cs
    if c.val = 0 then
      (0 :: bs, tail)
    else
      match bs with
      | [] => ([], tail + 1)
      | b :: bs' => ((b + 1) :: bs', tail)

private lemma splitBlocks_spec (w : List (Fin 2)) :
    let p := splitBlocks w
    w = p.1.flatMap blk ++ List.replicate p.2 (1 : Fin 2) ∧
    w.length = blocksLen p.1 + p.2 := by
  induction w with
  | nil => simp [splitBlocks, blocksLen]
  | cons c cs ih =>
    rcases h : splitBlocks cs with ⟨bs, tail⟩
    simp only [h] at ih
    rcases ih with ⟨hw, hlen⟩
    by_cases hc : c.val = 0
    · have hc0 : c = (0 : Fin 2) := Fin.ext hc
      simp only [splitBlocks, h, hc, ↓reduceIte, List.flatMap_cons, blk, List.replicate_zero,
        List.nil_append, List.singleton_append, blocksLen, List.map_cons, List.sum_cons,
        List.length_cons]
      exact ⟨by rw [hc0, hw]; rfl, by dsimp [blocksLen] at hlen ⊢; omega⟩
    · have hc1 : c = (1 : Fin 2) := Fin.ext (by omega)
      cases bs with
      | nil =>
        simp only [splitBlocks, h, hc, ↓reduceIte, List.flatMap_nil, List.nil_append,
          List.replicate_succ, blocksLen, List.map_nil, List.sum_nil, List.length_cons] at hw hlen ⊢
        exact ⟨by rw [hc1, hw], by omega⟩
      | cons b bs' =>
        simp only [splitBlocks, h, hc, ↓reduceIte, List.flatMap_cons, blk, List.replicate_succ,
          List.cons_append, blocksLen, List.map_cons, List.sum_cons, List.length_cons] at hw hlen ⊢
        exact ⟨by rw [hc1, hw], by omega⟩

private lemma splitFirstGate (w : List (Fin 2)) :
    (∀ c ∈ w, c.val ≠ 0) ∨
    ∃ p : ℕ, ∃ bs : List ℕ, ∃ tail : ℕ,
      w = List.replicate p (1 : Fin 2) ++ [(0 : Fin 2)] ++
          bs.flatMap blk ++ List.replicate tail (1 : Fin 2) ∧
      w.length = p + 1 + blocksLen bs + tail := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons c cs ih =>
    by_cases hc : c.val = 0
    · have hc0 : c = (0 : Fin 2) := Fin.ext hc
      rcases splitBlocks_spec cs with ⟨hcs, hclen⟩
      refine Or.inr ⟨0, (splitBlocks cs).1, (splitBlocks cs).2, ?_, ?_⟩
      · rw [hc0]; simp only [List.replicate_zero, List.nil_append, List.singleton_append]; exact congrArg (List.cons (0 : Fin 2)) hcs
      · simp [hclen]; omega
    · rcases ih with hall | ⟨p, bs, tail, hcs, hclen⟩
      · refine Or.inl ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc
        · exact hall x hx'
      · have hc1 : c = (1 : Fin 2) := Fin.ext (by omega)
        refine Or.inr ⟨p + 1, bs, tail, ?_, ?_⟩
        · rw [hc1, hcs, List.replicate_succ]; simp
        · simp [hclen]; omega

private lemma expCount_mul_le (bs : List ℕ) :
    expCount bs * (10240 - 3 * 512 + 2) ≤ blocksLen bs := by
  induction bs with
  | nil => simp [expCount, blocksLen]
  | cons t bs ih =>
    by_cases h : isExp t = true
    · have ht : 9216 - 512 + 1 ≤ t % 10240 := by
        simp only [isExp, decide_eq_true_eq] at h; exact h.1
      have hle : t % 10240 ≤ t := Nat.mod_le t 10240
      simp only [expCount, List.filter_cons_of_pos h, List.length_cons, blocksLen,
        List.map_cons, List.sum_cons] at ih ⊢
      have hd : 10240 - 3 * 512 + 2 ≤ t + 1 := by omega
      nlinarith
    · simp only [expCount, List.filter_cons_of_neg h, blocksLen, List.map_cons, List.sum_cons] at ih ⊢
      omega

private lemma three_pieces_const (f : ℕ → ℕ) (W lo L : ℕ)
    (hmono : ∀ x y, lo ≤ x → x ≤ y → y < lo + 3 * L → f x ≤ f y)
    (hspan : ∀ x y, lo ≤ x → x ≤ y → y < lo + 3 * L → f y - f x < 512) :
    ∃ p : Fin 3, ∀ x y,
      lo + p.val * L ≤ x → x < lo + (p.val + 1) * L →
      lo + p.val * L ≤ y → y < lo + (p.val + 1) * L →
      (f x % 512 < W ↔ f y % 512 < W) := by
  by_contra h
  push Not at h
  have extract (p : Fin 3) :
      ∃ a b, lo + p.val * L ≤ a ∧ a < b ∧ b < lo + (p.val + 1) * L ∧
        ¬ (f a % 512 < W ↔ f b % 512 < W) := by
    obtain ⟨x, y, hx1, hx2, hy1, hy2, hne⟩ := h p
    have hne' : ¬ (f x % 512 < W ↔ f y % 512 < W) := by
      rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact ⟨x, y, hx1, hxy, hy2, hne'⟩
    · exact absurd Iff.rfl hne'
    · exact ⟨y, x, hy1, hyx, hx2, fun he => hne' he.symm⟩
  obtain ⟨a0, b0, ha0, hab0, hb0, hn0⟩ := extract ⟨0, by decide⟩
  obtain ⟨a1, b1, ha1, hab1, hb1, hn1⟩ := extract ⟨1, by decide⟩
  obtain ⟨a2, b2, ha2, hab2, hb2, hn2⟩ := extract ⟨2, by decide⟩
  simp only [Nat.zero_mul, add_zero, Nat.one_mul] at ha0 hb0 ha1 hb1 ha2 hb2
  let q0 := f a0 / 512
  let g (x : ℕ) := f x - q0 * 512
  have hga0_lo : 0 ≤ g a0 := Nat.zero_le _
  have hga0_hi : g a0 < 512 := by
    have : f a0 = 512 * q0 + f a0 % 512 := (Nat.div_add_mod (f a0) 512).symm
    have : f a0 % 512 < 512 := Nat.mod_lt _ (by norm_num)
    dsimp [g]; omega
  have hg_mod (x : ℕ) (hx : a0 ≤ x) (hxb : x < lo + 3 * L) :
      g x % 512 = f x % 512 := by
    have hle : q0 * 512 ≤ f x := by
      have h1 : q0 * 512 ≤ f a0 := Nat.div_mul_le_self (f a0) 512
      exact h1.trans (hmono a0 x (by omega) hx hxb)
    have : f x = g x + q0 * 512 := by dsimp [g]; omega
    rw [this, Nat.add_mul_mod_self_right]
  have hg_mono (x y : ℕ) (hx : a0 ≤ x) (hxy : x ≤ y) (hy : y < lo + 3 * L) :
      g x ≤ g y := Nat.sub_le_sub_right (hmono x y (by omega) hxy hy) _
  have hspan_top : g b2 - g a0 < 512 := by
    have h1 := hspan a0 b2 (by omega) (by omega) (by omega)
    have hle : q0 * 512 ≤ f a0 := Nat.div_mul_le_self (f a0) 512
    dsimp [g]; omega
  -- Helper: classify g x into 4 monotone buckets 0, 1, 2, 3
  let cls (x : ℕ) : ℕ :=
    if g x < W then 0
    else if g x < 512 then 1
    else if g x < 512 + W then 2
    else 3
  have cls_mono (x y : ℕ) (hx : a0 ≤ x) (hxy : x ≤ y) (hy : y < lo + 3 * L) :
      cls x ≤ cls y := by
    have hm' := hg_mono x y hx hxy hy
    dsimp [cls]; split_ifs <;> omega
  have cls_neq (x y : ℕ) (hx : a0 ≤ x) (hy : a0 ≤ y) (hxb : x < lo + 3 * L) (hyb : y < lo + 3 * L)
      (hn : ¬ (f x % 512 < W ↔ f y % 512 < W)) : cls x ≠ cls y := by
    intro heq
    apply hn
    rw [← hg_mod x hx hxb, ← hg_mod y hy hyb]
    have hx_lt : g x < 2 * 512 := by
      have hsx := hspan a0 x (by omega) hx hxb
      have hle : q0 * 512 ≤ f a0 := Nat.div_mul_le_self (f a0) 512
      dsimp [g]; omega
    have hy_lt : g y < 2 * 512 := by
      have hsy := hspan a0 y (by omega) hy hyb
      have hle : q0 * 512 ≤ f a0 := Nat.div_mul_le_self (f a0) 512
      dsimp [g]; omega
    have hgm (z : ℕ) (hz : g z < 2 * 512) :
        (g z < W → g z % 512 < W) ∧
        (W ≤ g z → g z < 512 → ¬ (g z % 512 < W)) ∧
        (512 ≤ g z → g z < 512 + W → g z % 512 < W) ∧
        (512 + W ≤ g z → ¬ (g z % 512 < W)) := by
      have hm1 : g z < 512 → g z % 512 = g z := Nat.mod_eq_of_lt
      have hm2 : 512 ≤ g z → g z % 512 = g z - 512 := fun hge => by
        have hsub : g z = (g z - 512) + 512 := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
      · by_cases h5 : g z < 512
        · rw [hm1 h5]; exact h
        · rw [hm2 (by omega)]; omega
      · rw [hm1 h2]; omega
      · rw [hm2 h1]; omega
      · rw [hm2 (by omega)]; omega
    have hiff (z : ℕ) (hz : g z < 2 * 512) : g z % 512 < W ↔ cls z = 0 ∨ cls z = 2 := by
      obtain ⟨p0, p1, p2, p3⟩ := hgm z hz
      dsimp [cls]
      split_ifs <;> simp_all
    rw [hiff x hx_lt, hiff y hy_lt, heq]
  have hlt0 := lt_of_le_of_ne (cls_mono a0 b0 (by omega) (by omega) (by omega))
    (cls_neq a0 b0 (by omega) (by omega) (by omega) (by omega) hn0)
  have hle01 := cls_mono b0 a1 (by omega) (by omega) (by omega)
  have hlt1 := lt_of_le_of_ne (cls_mono a1 b1 (by omega) (by omega) (by omega))
    (cls_neq a1 b1 (by omega) (by omega) (by omega) (by omega) hn1)
  have hle12 := cls_mono b1 a2 (by omega) (by omega) (by omega)
  have hlt2 := lt_of_le_of_ne (cls_mono a2 b2 (by omega) (by omega) (by omega))
    (cls_neq a2 b2 (by omega) (by omega) (by omega) (by omega) hn2)
  have hcb : cls b2 ≤ 3 := by dsimp [cls]; split_ifs <;> omega
  have hc0 : cls a0 = 0 := by omega
  have hc3 : cls b2 = 3 := by omega
  dsimp [cls] at hc0 hc3
  split_ifs at hc0 hc3 <;> omega

private lemma read_equiv_threshold (u : ℕ) (hlo : 9216 - 512 + 1 ≤ u) (hhi : u ≤ 9216 + 512 - 1) :
    ∃ sh W : ℕ, ∀ r < 512,
      (9216 ≤ u + r ∧ u + r < 9216 + 512) ↔ (r + sh) % 512 < W := by
  by_cases hu : u ≤ 9216
  · refine ⟨512 - (9216 - u), 512 - (9216 - u), fun r hr => ?_⟩
    by_cases hrt : r < 9216 - u
    · constructor
      · intro h; omega
      · intro h
        have hlt : r + (512 - (9216 - u)) < 512 := by omega
        rw [Nat.mod_eq_of_lt hlt] at h
        omega
    · constructor
      · intro _
        have : r + (512 - (9216 - u)) = (r - (9216 - u)) + 512 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro _; omega
  · refine ⟨0, 9216 + 512 - u, fun r hr => ?_⟩
    simp only [add_zero, Nat.mod_eq_of_lt hr]
    omega

private lemma nonexp_no_read {u r : ℕ} (huD : u < 10240) (hr : r < 512)
    (hnon : ¬ (9216 - 512 + 1 ≤ u ∧ u ≤ 9216 + 512 - 1)) :
    ¬ (9216 ≤ (r + u) % 10240 ∧ (r + u) % 10240 < 9216 + 512) := by
  by_cases hlt : r + u < 10240
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : (r + u) % 10240 = r + u - 10240 := by
      have h1 : r + u = (r + u - 10240) + 10240 := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq]; omega

private lemma advance_step (pre : List ℕ) (t lo e s c : ℕ) (qs : List (ℕ × ℕ))
    (he : isExp t = true → e < 3)
    (hlo : lo + 16 * 3 ^ (3 - e) ≤ 512)
    (hse : s ≤ e)
    (hq : ∀ p ∈ qs, p.1 < s)
    (huniq : ∀ p1 ∈ qs, ∀ p2 ∈ qs, p1.1 = p2.1 → p1.2 = p2.2)
    (hsim : ∀ x, lo ≤ x → x < lo + 16 * 3 ^ (3 - e) →
      (∀ p ∈ qs, bit3 ((2 ^ p.1 * x + p.2) % 512) = 1) →
      act δ (pre.flatMap blk) (oS x) = oS ((2 ^ s * x + c) % 512)) :
    let e' := if isExp t then e + 1 else e
    ∃ lo' s' c' : ℕ, ∃ qs' : List (ℕ × ℕ),
      lo' + 16 * 3 ^ (3 - e') ≤ 512 ∧ s' ≤ e' ∧
      (∀ p ∈ qs', p.1 < s') ∧
      (∀ p1 ∈ qs', ∀ p2 ∈ qs', p1.1 = p2.1 → p1.2 = p2.2) ∧
      (∀ x, lo' ≤ x → x < lo' + 16 * 3 ^ (3 - e') →
        (∀ p ∈ qs', bit3 ((2 ^ p.1 * x + p.2) % 512) = 1) →
        act δ ((pre ++ [t]).flatMap blk) (oS x) = oS ((2 ^ s' * x + c') % 512)) := by
  have hmD : 512 ∣ 10240 := by omega
  have hTD : 9216 % 512 = 0 := by omega
  by_cases hE : isExp t = true
  · have he3 : e < 3 := he hE
    have hlo_e : 9216 - 512 + 1 ≤ t % 10240 := by simp [isExp] at hE; exact hE.1
    have hhi_e : t % 10240 ≤ 9216 + 512 - 1 := by simp [isExp] at hE; exact hE.2
    let u := t % 10240
    let L := 16 * 3 ^ (2 - e)
    have h3L : 3 * L = 16 * 3 ^ (3 - e) := by
      dsimp [L]
      have : 3 - e = (2 - e) + 1 := by omega
      rw [this, pow_succ]; ring
    have he'_val : (if isExp t then e + 1 else e) = e + 1 := if_pos hE
    have hL_eq : 16 * 3 ^ (3 - (e + 1)) = L := by
      dsimp [L]; congr 2; omega
    obtain ⟨sh, W, hth⟩ := read_equiv_threshold u hlo_e hhi_e
    have hspan : ∀ x y, lo ≤ x → x ≤ y → y < lo + 3 * L →
        (2 ^ s * y + c + sh) - (2 ^ s * x + c + sh) < 512 := by
      intro x y hx hxy hy
      have hdiff : (2 ^ s * y + c + sh) - (2 ^ s * x + c + sh) = 2 ^ s * (y - x) := by rw [Nat.mul_sub]; omega
      rw [hdiff]
      have hpow : 2 ^ s ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hse
      have hyx : y - x < 3 * L := by omega
      have hprod : 2 ^ s * (y - x) ≤ 2 ^ e * (3 * L - 1) := by
        exact Nat.mul_le_mul hpow (by omega)
      have hnum : 2 ^ e * (3 * L - 1) < 512 := by
        have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num [L]
      omega
    have hmono : ∀ x y, lo ≤ x → x ≤ y → y < lo + 3 * L →
        2 ^ s * x + c + sh ≤ 2 ^ s * y + c + sh := by
      intro x y _ hxy _
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hxy) _) _
    obtain ⟨p, hp⟩ := three_pieces_const (fun x => 2 ^ s * x + c + sh) W lo L hmono hspan
    have hLpos : 0 < L := by dsimp [L]; positivity
    let lo' := lo + p.val * L
    have hp_eq : lo + (p.val + 1) * L = lo' + L := by dsimp [lo']; ring
    have hlo'_lo : lo ≤ lo' := by omega
    have hlo'_hi : lo' + L ≤ lo + 3 * L := by
      have : p.val + 1 ≤ 3 := p.isLt
      dsimp [lo']; nlinarith
    have hpred (x : ℕ) (hx1 : lo' ≤ x) (hx2 : x < lo' + L) :
        (9216 ≤ (2 ^ s * x + c) % 512 + u ∧ (2 ^ s * x + c) % 512 + u < 9216 + 512) ↔
        (2 ^ s * x + c + sh) % 512 < W := by
      have hr : (2 ^ s * x + c) % 512 < 512 := Nat.mod_lt _ (by norm_num)
      have h1 := hth ((2 ^ s * x + c) % 512) hr
      rw [show (2 ^ s * x + c) % 512 + u = u + (2 ^ s * x + c) % 512 by omega, h1]
      rw [show ((2 ^ s * x + c) % 512 + sh) % 512 = (2 ^ s * x + c + sh) % 512 by
        simp [Nat.add_mod]]
    have hact_eq (x : ℕ) (hx1 : lo' ≤ x) (hx2 : x < lo' + L)
        (hb : ∀ q' ∈ qs, bit3 ((2 ^ q'.1 * x + q'.2) % 512) = 1) :
        act δ ((pre ++ [t]).flatMap blk) (oS x) =
          let r := (2 ^ s * x + c) % 512
          if 9216 ≤ r + u ∧ r + u < 9216 + 512 then
            if bit3 (r + u - 9216) = 0 then qS else oS ((2 * (r + u - 9216)) % 512)
          else oS ((r + u) % 512) := by
      rw [List.flatMap_append, List.flatMap_singleton, act_append,
          hsim x (by omega) (by rw [← h3L]; omega) hb, act_blk_o]
      have htu : ((2 ^ s * x + c) % 512 + t) % 10240 = ((2 ^ s * x + c) % 512 + u) % 10240 := by
        simp [u, Nat.add_mod]
      have hltD : (2 ^ s * x + c) % 512 + u < 10240 := by
        have := Nat.mod_lt (2 ^ s * x + c) (by norm_num : 0 < 512); omega
      rw [htu, Nat.mod_eq_of_lt hltD]
      have htum : ((2 ^ s * x + c) % 512 + t) % 512 = ((2 ^ s * x + c) % 512 + u) % 512 := by
        have : u % 512 = t % 512 := Nat.mod_mod_of_dvd t hmD
        simp [Nat.add_mod, this]
      rw [htum]
    by_cases hread : (2 ^ s * lo' + c + sh) % 512 < W
    · refine ⟨lo', s + 1, (2 * (c + u)) % 512, (s, (c + u) % 512) :: qs, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [he'_val, hL_eq]; omega
      · simp only [he'_val]; omega
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq''
        · omega
        · exact Nat.lt_succ_of_lt (hq q' hq'')
      · intro p1 hp1 p2 hp2 heq
        rcases List.mem_cons.mp hp1 with rfl | hp1' <;>
          rcases List.mem_cons.mp hp2 with rfl | hp2'
        · rfl
        · have := hq p2 hp2'; omega
        · have := hq p1 hp1'; omega
        · exact huniq p1 hp1' p2 hp2' heq
      · intro x hx1 hx2 hb
        simp only [he'_val, hL_eq] at hx2
        have hb_old : ∀ q' ∈ qs, bit3 ((2 ^ q'.1 * x + q'.2) % 512) = 1 :=
          fun q' hq' => hb q' (List.mem_cons_of_mem _ hq')
        have hb_new : bit3 ((2 ^ s * x + (c + u) % 512) % 512) = 1 :=
          hb (s, (c + u) % 512) (List.mem_cons_self ..)
        rw [hact_eq x hx1 hx2 hb_old]
        have hread_x : 9216 ≤ (2 ^ s * x + c) % 512 + u ∧ (2 ^ s * x + c) % 512 + u < 9216 + 512 :=
          (hpred x hx1 hx2).mpr ((hp lo' x le_rfl (by rw [hp_eq]; omega) hx1 (by rw [hp_eq]; exact hx2)).mp hread)
        rw [if_pos hread_x]
        have hmod_j : (2 ^ s * x + c) % 512 + u - 9216 = (2 ^ s * x + (c + u) % 512) % 512 := by
          have hsub : (2 ^ s * x + c) % 512 + u = ((2 ^ s * x + c) % 512 + u - 9216) + 9216 := by omega
          have h2 : ((2 ^ s * x + c) % 512 + u) % 512 = ((2 ^ s * x + c) % 512 + u - 9216) % 512 := by
            conv_lhs => rw [hsub]
            rw [Nat.add_mod, hTD, add_zero, Nat.mod_mod]
          rw [Nat.mod_eq_of_lt (by omega : (2 ^ s * x + c) % 512 + u - 9216 < 512)] at h2
          rw [← h2]
          rw [Nat.add_mod ((2 ^ s * x + c) % 512), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [← Nat.add_mod_mod]
        rw [hmod_j, hb_new, if_neg (by norm_num)]
        apply oS_eq_of_mod
        have hmod2 : (2 * ((2 ^ s * x + (c + u) % 512) % 512)) % 512 =
            (2 ^ (s + 1) * x + (2 * (c + u)) % 512) % 512 := by
          have h1 : (2 * ((2 ^ s * x + (c + u) % 512) % 512)) % 512 = (2 * (2 ^ s * x + (c + u))) % 512 := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
          have h2 : (2 ^ (s + 1) * x + (2 * (c + u)) % 512) % 512 = (2 ^ (s + 1) * x + 2 * (c + u)) % 512 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq : 2 * (2 ^ s * x + (c + u)) = 2 ^ (s + 1) * x + 2 * (c + u) := by
            rw [pow_succ]; ring
          rw [h1, h2, heq]
        have hlt1 : (2 * ((2 ^ s * x + (c + u) % 512) % 512)) % 512 < 10240 :=
          (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
        have hlt2 : (2 ^ (s + 1) * x + (2 * (c + u)) % 512) % 512 < 10240 :=
          (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, hmod2]
    · refine ⟨lo', s, (c + u) % 512, qs, ?_, ?_, hq, huniq, ?_⟩
      · simp only [he'_val, hL_eq]; omega
      · simp only [he'_val]; omega
      · intro x hx1 hx2 hb
        simp only [he'_val, hL_eq] at hx2
        rw [hact_eq x hx1 hx2 hb]
        have hnoread_x : ¬ (9216 ≤ (2 ^ s * x + c) % 512 + u ∧ (2 ^ s * x + c) % 512 + u < 9216 + 512) :=
          fun h => hread ((hp lo' x le_rfl (by rw [hp_eq]; omega) hx1 (by rw [hp_eq]; exact hx2)).mpr ((hpred x hx1 hx2).mp h))
        rw [if_neg hnoread_x]
        apply oS_eq_of_mod
        have hmod_r : ((2 ^ s * x + c) % 512 + u) % 512 = (2 ^ s * x + (c + u) % 512) % 512 := by
          rw [Nat.add_mod ((2 ^ s * x + c) % 512), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [← Nat.add_mod_mod]
        have h1 : ((2 ^ s * x + c) % 512 + u) % 512 < 10240 :=
          (Nat.mod_lt _ (by norm_num)).trans (by decide)
        have h2 : (2 ^ s * x + (c + u) % 512) % 512 < 10240 :=
          (Nat.mod_lt _ (by norm_num)).trans (by decide)
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, hmod_r]
  · have hE' : isExp t = false := Bool.eq_false_iff.mpr hE
    have hnon : ¬ (9216 - 512 + 1 ≤ t % 10240 ∧ t % 10240 ≤ 9216 + 512 - 1) := by
      simp [isExp] at hE'; intro ⟨h1, h2⟩; exact absurd (hE' h1) (by omega)
    refine ⟨lo, s, (c + t) % 512, qs, ?_, ?_, hq, huniq, ?_⟩
    · simp only [hE', Bool.false_eq_true, ↓reduceIte]; exact hlo
    · simp only [hE', Bool.false_eq_true, ↓reduceIte]; exact hse
    · intro x hx1 hx2 hb
      simp only [hE', Bool.false_eq_true, ↓reduceIte] at hx2
      rw [List.flatMap_append, List.flatMap_singleton, act_append, hsim x hx1 hx2 hb, act_blk_o]
      have hnr : ¬ (9216 ≤ ((2 ^ s * x + c) % 512 + t) % 10240 ∧ ((2 ^ s * x + c) % 512 + t) % 10240 < 9216 + 512) := by
        have ht_eq : ((2 ^ s * x + c) % 512 + t) % 10240 = ((2 ^ s * x + c) % 512 + t % 10240) % 10240 := by
          simp [Nat.add_mod]
        rw [ht_eq]
        exact nonexp_no_read (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hnon
      rw [if_neg hnr]
      apply oS_eq_of_mod
      have hmod_r : ((2 ^ s * x + c) % 512 + t) % 512 = (2 ^ s * x + (c + t) % 512) % 512 := by
        rw [Nat.add_mod ((2 ^ s * x + c) % 512), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [← Nat.add_mod_mod]
      have h1 : ((2 ^ s * x + c) % 512 + t) % 512 < 10240 :=
        (Nat.mod_lt _ (by norm_num)).trans (by decide)
      have h2 : (2 ^ s * x + (c + t) % 512) % 512 < 10240 :=
        (Nat.mod_lt _ (by norm_num)).trans (by decide)
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, hmod_r]

private lemma build_interval (bs : List ℕ) (he : expCount bs ≤ 3) :
    ∃ lo s c : ℕ, ∃ qs : List (ℕ × ℕ),
      lo + 16 ≤ 512 ∧ s ≤ 3 ∧
      (∀ p ∈ qs, p.1 < s) ∧
      (∀ p1 ∈ qs, ∀ p2 ∈ qs, p1.1 = p2.1 → p1.2 = p2.2) ∧
      (∀ x, lo ≤ x → x < lo + 16 →
        (∀ p ∈ qs, bit3 ((2 ^ p.1 * x + p.2) % 512) = 1) →
        act δ (bs.flatMap blk) (oS x) = oS ((2 ^ s * x + c) % 512)) := by
  have aux : ∀ l : List ℕ, expCount l ≤ 3 →
      ∃ lo s c : ℕ, ∃ qs : List (ℕ × ℕ),
        lo + 16 * 3 ^ (3 - expCount l) ≤ 512 ∧ s ≤ expCount l ∧
        (∀ p ∈ qs, p.1 < s) ∧
        (∀ p1 ∈ qs, ∀ p2 ∈ qs, p1.1 = p2.1 → p1.2 = p2.2) ∧
        (∀ x, lo ≤ x → x < lo + 16 * 3 ^ (3 - expCount l) →
          (∀ p ∈ qs, bit3 ((2 ^ p.1 * x + p.2) % 512) = 1) →
          act δ (l.flatMap blk) (oS x) = oS ((2 ^ s * x + c) % 512)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨0, 0, 0, [], by decide, by decide, by simp, by simp, ?_⟩
      intro x _ hx _
      simp only [expCount, List.filter_nil, List.length_nil, Nat.sub_zero] at hx
      simp [act, oS, Nat.mod_eq_of_lt (by omega : x < 512), Nat.mod_eq_of_lt (by omega : x < 10240)]
    | append_singleton pre t ih =>
      intro hl
      have hexp_app : expCount (pre ++ [t]) =
          if isExp t then expCount pre + 1 else expCount pre := by
        unfold expCount
        rw [List.filter_append]
        by_cases h : isExp t = true
        · simp [h]
        · simp [Bool.eq_false_iff.mpr h]
      have hpre_le : expCount pre ≤ 3 := by rw [hexp_app] at hl; split_ifs at hl <;> omega
      obtain ⟨lo, s, c, qs, hlo, hse, hq, huniq, hsim⟩ := ih hpre_le
      have he_lt : isExp t = true → expCount pre < 3 := by
        intro h; rw [hexp_app, if_pos h] at hl; omega
      obtain ⟨lo', s', c', qs', hlo', hse', hq', huniq', hsim'⟩ :=
        advance_step pre t lo (expCount pre) s c qs he_lt hlo hse hq huniq hsim
      rw [← hexp_app] at hlo' hse' hsim'
      exact ⟨lo', s', c', qs', hlo', hse', hq', huniq', hsim'⟩
  obtain ⟨lo, s, c, qs, hlo, hse, hq, huniq, hsim⟩ := aux bs he
  have h16 : 16 ≤ 16 * 3 ^ (3 - expCount bs) := by
    have : 1 ≤ 3 ^ (3 - expCount bs) := Nat.one_le_pow _ _ (by decide)
    omega
  exact ⟨lo, s, c, qs, by omega, by omega, hq, huniq, fun x hx1 hx2 hb => hsim x hx1 (by omega) hb⟩

private lemma bit3_mod_m (y : ℕ) : bit3 (y % 512) = (y / 8) % 2 := by
  unfold bit3; omega

private lemma bit3_mod16 (i r x c : ℕ) (_hi : i ≤ 3) (hxr : x % 16 = r) :
    bit3 ((2 ^ i * x + c) % 512) = ((2 ^ i * r + c) / 8) % 2 := by
  rw [bit3_mod_m]
  have hmod16 : (2 ^ i * x + c) % 16 = (2 ^ i * r + c) % 16 := by
    simp [Nat.add_mod, Nat.mul_mod, hxr]
  omega

private lemma pick_bits (target c : ℕ → ℕ) :
    ∃ r < 16, ∀ i < 4, ((2 ^ i * r + c i) / 8) % 2 = target i % 2 := by
  let r0 := (target 3 + c 3 / 8) % 2
  let r1 := r0 + 2 * ((target 2 + (4 * r0 + c 2) / 8) % 2)
  let r2 := r1 + 4 * ((target 1 + (2 * r1 + c 1) / 8) % 2)
  let r3 := r2 + 8 * ((target 0 + (r2 + c 0) / 8) % 2)
  refine ⟨r3, by omega, fun i hi => ?_⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [r3, r2, r1, r0] <;> omega

private lemma exists_good_start (lo s c : ℕ) (qs : List (ℕ × ℕ))
    (hs : s ≤ 3) (hq : ∀ p ∈ qs, p.1 < s)
    (huniq : ∀ p1 ∈ qs, ∀ p2 ∈ qs, p1.1 = p2.1 → p1.2 = p2.2) :
    ∃ x, lo ≤ x ∧ x < lo + 16 ∧
      (∀ p ∈ qs, bit3 ((2 ^ p.1 * x + p.2) % 512) = 1) ∧
      bit3 ((2 ^ s * x + c) % 512) = 0 := by
  let cf (i : ℕ) : ℕ :=
    if i = s then c
    else match qs.find? (fun p => decide (p.1 = i)) with
      | some p => p.2
      | none => 0
  let tf (i : ℕ) : ℕ := if i = s then 0 else 1
  obtain ⟨r, hr, hbits⟩ := pick_bits tf cf
  let x := lo + (r + 16 - lo % 16) % 16
  have hx_lo : lo ≤ x := by omega
  have hx_hi : x < lo + 16 := by omega
  have hx_mod : x % 16 = r := by omega
  refine ⟨x, hx_lo, hx_hi, ?_, ?_⟩
  · intro p hp
    have hps : p.1 < s := hq p hp
    have hcf : cf p.1 = p.2 := by
      simp only [cf, show p.1 ≠ s by omega, ↓reduceIte]
      cases hfind : qs.find? (fun q => decide (q.1 = p.1)) with
      | none =>
        have := List.find?_eq_none.mp hfind p hp
        simp at this
      | some q =>
        have hqmem : q ∈ qs := List.mem_of_find?_eq_some hfind
        have hqeq : q.1 = p.1 := by simpa using List.find?_some hfind
        exact huniq q hqmem p hp hqeq
    rw [bit3_mod16 p.1 r x p.2 (by omega) hx_mod, ← hcf, hbits p.1 (by omega)]
    simp [tf, show p.1 ≠ s by omega]
  · rw [bit3_mod16 s r x c hs hx_mod]
    have hcf : cf s = c := by simp [cf]
    rw [← hcf, hbits s (by omega)]
    simp [tf]

private lemma image_contains_q_and_g0 (bs : List ℕ) (he : expCount bs ≤ 4) :
    (∃ s ∈ ({qS, gS 0} ∪ (Finset.range 512).image oS : Finset (Fin 20481)),
      act δ (bs.flatMap blk) s = qS) ∧
    (∃ s ∈ ({qS, gS 0} ∪ (Finset.range 512).image oS : Finset (Fin 20481)),
      act δ (bs.flatMap blk) s = gS 0) := by
  induction bs using List.reverseRecOn with
  | nil =>
    exact ⟨⟨qS, by simp, rfl⟩, ⟨gS 0, by simp, rfl⟩⟩
  | append_singleton pre t ih =>
    have hexp_app : expCount (pre ++ [t]) =
        if isExp t then expCount pre + 1 else expCount pre := by
      unfold expCount
      rw [List.filter_append]
      by_cases h : isExp t = true
      · simp [h]
      · simp [Bool.eq_false_iff.mpr h]
    have hpre_le : expCount pre ≤ 4 := by rw [hexp_app] at he; split_ifs at he <;> omega
    obtain ⟨⟨sq, hsq_mem, hsq⟩, ⟨sg, hsg_mem, hsg⟩⟩ := ih hpre_le
    constructor
    · by_cases hact : t % 10240 = 9216
      · have hexp_t : isExp t = true := by
          simp [isExp, hact]
        have hpre3 : expCount pre ≤ 3 := by
          rw [hexp_app, if_pos hexp_t] at he; omega
        obtain ⟨lo, s, c, qs, hlo, hse, hq, huniq, hsim⟩ := build_interval pre hpre3
        obtain ⟨x, hx1, hx2, hbits_old, hbit_last⟩ := exists_good_start lo s c qs hse hq huniq
        have hx_mem : oS x ∈ ({qS, gS 0} ∪ (Finset.range 512).image oS : Finset (Fin 20481)) := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inr ⟨x, by omega, rfl⟩
        refine ⟨oS x, hx_mem, ?_⟩
        rw [List.flatMap_append, List.flatMap_singleton, act_append,
            hsim x hx1 hx2 hbits_old, act_blk_o]
        have htu : ((2 ^ s * x + c) % 512 + t) % 10240 = ((2 ^ s * x + c) % 512 + 9216) % 10240 := by
          simp [Nat.add_mod, hact]
        have hj_lt : (2 ^ s * x + c) % 512 < 512 := Nat.mod_lt _ (by norm_num)
        rw [htu, Nat.mod_eq_of_lt (by omega : (2 ^ s * x + c) % 512 + 9216 < 10240)]
        rw [if_pos (by omega), show (2 ^ s * x + c) % 512 + 9216 - 9216 = (2 ^ s * x + c) % 512 by omega]
        rw [hbit_last, if_pos rfl]
      · refine ⟨sg, hsg_mem, ?_⟩
        rw [List.flatMap_append, List.flatMap_singleton, act_append, hsg, act_blk_g0, if_neg hact]
    · refine ⟨sq, hsq_mem, ?_⟩
      rw [List.flatMap_append, List.flatMap_singleton, act_append, hsq, act_blk_q]

private lemma avoid_length_ge (w : List (Fin 2)) (havoid : ∀ p : Fin 20481, act δ w p ≠ qS) :
    43531 ≤ w.length := by
  rcases splitFirstGate w with hall | ⟨p, bs, tail, hw, hlen⟩
  · exfalso
    have hq_aux : ∀ u : List (Fin 2), (∀ c ∈ u, c.val ≠ 0) → act δ u qS = qS := by
      intro u
      induction u with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro hu
        have hc : c = (1 : Fin 2) := Fin.ext (by
          have := hu c (List.mem_cons_self ..); omega)
        rw [act, List.foldl_cons, hc, step_b_q]
        exact ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    have hq : act δ w qS = qS := hq_aux w hall
    exact havoid qS hq
  · by_contra hlt
    have hexp : expCount bs ≤ 4 := by
      have hmul := expCount_mul_le bs
      have hcost : 10240 - 3 * 512 + 2 = 8706 := by norm_num
      rw [hcost] at hmul
      omega
    obtain ⟨⟨s, hs, hsq⟩, _⟩ := image_contains_q_and_g0 bs hexp
    have hpre : ∃ u : Fin 20481, act δ (List.replicate p (1 : Fin 2) ++ [(0 : Fin 2)]) u = s := by
      have hsurj : ∃ v : Fin 20481, act δ [(0 : Fin 2)] v = s := by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_range] at hs
        rcases hs with (rfl | rfl) | ⟨j, hj, rfl⟩
        · exact ⟨gS 0, by rw [act_singleton, step_a_g]; decide⟩
        · exact ⟨qS, by rw [act_singleton, step_a_q]⟩
        · exact ⟨oS j, by rw [act_singleton, step_a_o, if_neg (by omega), Nat.mod_eq_of_lt hj]⟩
      obtain ⟨v, hv⟩ := hsurj
      have hbij : ∃ u : Fin 20481, act δ (List.replicate p (1 : Fin 2)) u = v := by
        by_cases h0 : v.val = 0
        · exact ⟨qS, by rw [act_b_q]; exact (Fin.ext h0).symm⟩
        · by_cases h1 : v.val ≤ 10240
          · refine ⟨gS (v.val - 1 + 10240 - p % 10240), ?_⟩
            rw [act_b_g]
            apply Fin.ext
            simp [gS]
            have : (v.val - 1 + 10240 - p % 10240 + p) % 10240 = v.val - 1 := by omega
            omega
          · refine ⟨oS (v.val - 1 - 10240 + 10240 - p % 10240), ?_⟩
            rw [act_b_o]
            apply Fin.ext
            simp [oS]
            have : (v.val - 1 - 10240 + 10240 - p % 10240 + p) % 10240 = v.val - 1 - 10240 := by omega
            omega
      obtain ⟨u, hu⟩ := hbij
      exact ⟨u, by rw [act_append, hu, hv]⟩
    obtain ⟨u, hu⟩ := hpre
    have : act δ w u = qS := by
      rw [hw, act_append, act_append, hu, hsq, act_b_q]
    exact havoid u this

end SyncDisproof261208258

theorem OMA.disproof : ¬ (type_of% @OMA.S_sync_avoiding_word_2n_2.main) := by
  intro h
  obtain ⟨w, hlen, havoid⟩ :=
    h 20481 2 SyncDisproof261208258.δ
      (by decide) SyncDisproof261208258.strong_δ SyncDisproof261208258.reset_δ
      SyncDisproof261208258.qS
  have hge := SyncDisproof261208258.avoid_length_ge w havoid
  omega
