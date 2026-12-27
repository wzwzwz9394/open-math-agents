import OMAStatements.S_mo_453558
open Finset
open scoped Classical
namespace Mo453558Disproof
lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto
lemma sigma_ext_of_eqRec {α : Type*} {β : α → Type*} {a b : α} {x : β a} {y : β b}
    (h1 : a = b) (h2 : h1 ▸ x = y) : (⟨a, x⟩ : Σ c, β c) = ⟨b, y⟩ := by
  subst h1; exact congrArg _ h2
lemma pow_le_three_pow_mul_factorial (v : ℕ) : v ^ v ≤ 3 ^ v * v.factorial := by
  induction v with
  | zero => simp
  | succ n ih =>
    have hstep : (n + 1 : ℝ) ^ n ≤ 3 * (n : ℝ) ^ n := by
      cases n with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) < m + 1 := by positivity
        have h1 : ((m + 1 + 1 : ℝ) / (m + 1 : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          have hdiv : (m + 1 + 1 : ℝ) / (m + 1 : ℝ) = 1 + 1 / (m + 1 : ℝ) := by
            field_simp
          rw [hdiv]
          calc
            (1 + 1 / (m + 1 : ℝ)) ^ (m + 1)
                ≤ (Real.exp (1 / (m + 1 : ℝ))) ^ (m + 1) := by
                  gcongr
                  linarith [Real.add_one_le_exp (1 / (m + 1 : ℝ))]
            _ = Real.exp ((m + 1 : ℕ) * (1 / (m + 1 : ℝ))) := by
                  rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by
                  congr 1
                  push_cast
                  field_simp
        have hexp : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h2 : ((m + 1 + 1 : ℝ) / (m + 1 : ℝ)) ^ (m + 1) ≤ 3 := h1.trans hexp
        rw [div_pow] at h2
        have hpos : (0 : ℝ) < (m + 1 : ℝ) ^ (m + 1) := pow_pos hm _
        have h3 := (div_le_iff₀ hpos).mp h2
        simpa [Nat.cast_add, Nat.cast_one] using h3
    have hstep_nat : (n + 1) ^ n ≤ 3 * n ^ n := by
      exact_mod_cast hstep
    calc
      (n + 1) ^ (n + 1) = (n + 1) * (n + 1) ^ n := by rw [pow_succ']
      _ ≤ (n + 1) * (3 * n ^ n) := Nat.mul_le_mul_left _ hstep_nat
      _ ≤ (n + 1) * (3 * (3 ^ n * n.factorial)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (n + 1) * (n + 1).factorial := by
            rw [pow_succ', Nat.factorial_succ]
            ring
lemma choose_mul_pow_le_three_pow (a b : ℕ) :
    Nat.choose a b * b ^ b ≤ 3 ^ b * a ^ b := by
  have h1 : Nat.choose a b * b.factorial ≤ a ^ b := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow a b
  calc
    Nat.choose a b * b ^ b ≤ Nat.choose a b * (3 ^ b * b.factorial) :=
      Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial b)
    _ = 3 ^ b * (Nat.choose a b * b.factorial) := by ring
    _ ≤ 3 ^ b * a ^ b := Nat.mul_le_mul_left _ h1
lemma cube_le_four_pow (v : ℕ) : v ^ 3 ≤ 4 ^ v := by
  induction v with
  | zero => norm_num
  | succ n ih =>
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | m + 3 =>
      have h1 : (m + 4) ^ 3 ≤ 4 * (m + 3) ^ 3 := by
        have hdiff : (m + 4) ^ 3 + (3 * m ^ 3 + 24 * m ^ 2 + 60 * m + 44) = 4 * (m + 3) ^ 3 := by
          ring
        omega
      calc
        (m + 4) ^ 3 ≤ 4 * (m + 3) ^ 3 := h1
        _ ≤ 4 * 4 ^ (m + 3) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 4) := by rw [← pow_succ']
abbrev Pair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
def mkPair {m : ℕ} (i j : Fin m) (h : i ≠ j) : Pair m :=
  if hlt : i < j then ⟨(i, j), hlt⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩
lemma mkPair_symm {m : ℕ} (i j : Fin m) (h : i ≠ j) :
    mkPair i j h = mkPair j i h.symm := by
  unfold mkPair
  by_cases h1 : i < j <;> by_cases h2 : j < i
  · exact absurd (lt_trans h1 h2) (lt_irrefl i)
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h
lemma mem_mkPair_left {m : ℕ} (i j : Fin m) (h : i ≠ j) :
    (mkPair i j h).1.1 = i ∨ (mkPair i j h).1.2 = i := by
  unfold mkPair
  split_ifs <;> simp
lemma mem_mkPair_right {m : ℕ} (i j : Fin m) (h : i ≠ j) :
    (mkPair i j h).1.1 = j ∨ (mkPair i j h).1.2 = j := by
  rw [mkPair_symm]
  exact mem_mkPair_left j i h.symm
lemma mkPair_inj_right {m : ℕ} (i j₁ j₂ : Fin m) (h₁ : i ≠ j₁) (h₂ : i ≠ j₂)
    (heq : mkPair i j₁ h₁ = mkPair i j₂ h₂) : j₁ = j₂ := by
  unfold mkPair at heq
  split_ifs at heq with a b <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
  · exact heq.2
  · exact (h₂ heq.1).elim
  · exact (h₁ heq.1.symm).elim
  · exact heq.1
lemma card_pair (m : ℕ) : Fintype.card (Pair m) = m * (m - 1) / 2 := by
  have h : 2 * Fintype.card (Pair m) = m * (m - 1) := by
    let S := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)
    have hS : S.card = m * (m - 1) := by
      have hdiag : ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)).card = m := by
        have : (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2) =
            Finset.univ.image (fun x : Fin m => (x, x)) := by
          ext ⟨a, b⟩
          simp [eq_comm]
        rw [this, Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
        simp
      have htot := card_filter_add_not
        (s := (Finset.univ : Finset (Fin m × Fin m))) (p := fun p => p.1 = p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hS' : S.card + m = m * m := by
        simpa [S, hdiag, add_comm] using htot
      cases m with
      | zero => simp [S]
      | succ k =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    let Slt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
    let Sgt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint Slt Sgt := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    have hunion : Slt ∪ Sgt = S := by
      ext ⟨a, b⟩
      simp only [Slt, Sgt, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, ne_of_lt h]
      · simp
      · simp [h, ne_of_gt h]
    have hswap : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by simp⟩
        simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hcardPair : Fintype.card (Pair m) = Slt.card := by
      rw [Fintype.card_subtype]
    rw [← hS, ← hunion, Finset.card_union_of_disjoint hdisj, hswap, hcardPair]
    ring
  omega
abbrev Other (m : ℕ) (i : Fin m) := {j : Fin m // j ≠ i}
abbrev Slot (m : ℕ) (i : Fin m) := Other m i × Fin 16
abbrev Config (m : ℕ) := (i : Fin m) → Equiv.Perm (Slot m i)
abbrev EdgeId (m : ℕ) := (i : Fin m) × Slot m i
abbrev DirEdge (m : ℕ) := EdgeId m × Bool
def src {m : ℕ} (e : EdgeId m) : Pair m :=
  mkPair e.1 e.2.1.1 e.2.1.2.symm
def dst {m : ℕ} (π : Config m) (e : EdgeId m) : Pair m :=
  mkPair e.1 (π e.1 e.2).1.1 (π e.1 e.2).1.2.symm
def startV {m : ℕ} (π : Config m) (de : DirEdge m) : Pair m :=
  if de.2 then src de.1 else dst π de.1
def endV {m : ℕ} (π : Config m) (de : DirEdge m) : Pair m :=
  if de.2 then dst π de.1 else src de.1
def revDir {m : ℕ} (de : DirEdge m) : DirEdge m := (de.1, !de.2)
lemma startV_rev {m : ℕ} (π : Config m) (de : DirEdge m) :
    startV π (revDir de) = endV π de := by
  cases de with
  | mk e b => cases b <;> rfl
lemma endV_rev {m : ℕ} (π : Config m) (de : DirEdge m) :
    endV π (revDir de) = startV π de := by
  cases de with
  | mk e b => cases b <;> rfl
def mNeighbors {m : ℕ} (π : Config m) (u : Pair m) : Finset (Pair m) :=
  let i := u.1.1
  let j := u.1.2
  let hij : i ≠ j := ne_of_lt u.2
  let s1 := (Finset.univ : Finset (Fin 16)).image (fun ℓ => dst π ⟨i, (⟨j, hij.symm⟩, ℓ)⟩)
  let s2 := (Finset.univ : Finset (Fin 16)).image (fun ℓ => dst π ⟨j, (⟨i, hij⟩, ℓ)⟩)
  let s3 := (Finset.univ : Finset (Fin 16)).image (fun ℓ => src ⟨i, ((π i).symm (⟨j, hij.symm⟩, ℓ))⟩)
  let s4 := (Finset.univ : Finset (Fin 16)).image (fun ℓ => src ⟨j, ((π j).symm (⟨i, hij⟩, ℓ))⟩)
  s1 ∪ s2 ∪ s3 ∪ s4
lemma card_mNeighbors_le {m : ℕ} (π : Config m) (u : Pair m) :
    (mNeighbors π u).card ≤ 64 := by
  unfold mNeighbors
  have h1 : ∀ (f : Fin 16 → Pair m), (Finset.univ.image f).card ≤ 16 := fun f =>
    (Finset.card_image_le).trans (by simp)
  calc
    (((Finset.univ.image _ ∪ Finset.univ.image _) ∪ Finset.univ.image _) ∪ Finset.univ.image _).card
        ≤ ((Finset.univ.image _ ∪ Finset.univ.image _) ∪ Finset.univ.image _).card +
          (Finset.univ.image _).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ.image _ ∪ Finset.univ.image _).card + (Finset.univ.image _).card +
          (Finset.univ.image _).card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ (Finset.univ.image _).card + (Finset.univ.image _).card +
          (Finset.univ.image _).card + (Finset.univ.image _).card := by
          gcongr; exact Finset.card_union_le _ _
    _ ≤ 16 + 16 + 16 + 16 := by gcongr <;> exact h1 _
    _ = 64 := by norm_num
lemma mem_mNeighbors_of_edge {m : ℕ} (π : Config m) (de : DirEdge m) :
    endV π de ∈ mNeighbors π (startV π de) := by
  rcases de with ⟨⟨i, ⟨⟨j, hj⟩, ℓ⟩⟩, b⟩
  cases b
  ·
    simp only [startV, endV, Bool.false_eq_true, ↓reduceIte]
    set q := π i (⟨j, hj⟩, ℓ) with hq
    have hq_inv : (π i).symm q = (⟨j, hj⟩, ℓ) := by rw [hq, Equiv.symm_apply_apply]
    have haux : ∀ (u : Pair m), u = mkPair i q.1.1 q.1.2.symm →
        src ⟨i, (⟨j, hj⟩, ℓ)⟩ ∈ mNeighbors π u := by
      intro u hu
      by_cases hlt : i < q.1.1
      · have hu' : u = ⟨(i, q.1.1), hlt⟩ := hu.trans (by unfold mkPair; simp [hlt])
        subst hu'
        unfold mNeighbors
        dsimp only
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, ?_⟩
        have hqp : (⟨q.1.1, (ne_of_lt hlt).symm⟩, q.2) = q := by
          rcases q with ⟨⟨a, ha⟩, r⟩; rfl
        rw [hqp, hq_inv]
      · have hgt : q.1.1 < i := lt_of_le_of_ne (not_lt.mp hlt) q.1.2
        have hu' : u = ⟨(q.1.1, i), hgt⟩ := hu.trans (by unfold mkPair; simp [hlt])
        subst hu'
        unfold mNeighbors
        dsimp only
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, ?_⟩
        have hqp : (⟨q.1.1, ne_of_lt hgt⟩, q.2) = q := by
          rcases q with ⟨⟨a, ha⟩, r⟩; rfl
        rw [hqp, hq_inv]
    exact haux (dst π ⟨i, (⟨j, hj⟩, ℓ)⟩) rfl
  ·
    simp only [startV, endV, ↓reduceIte]
    have haux : ∀ (u : Pair m), u = mkPair i j hj.symm →
        dst π ⟨i, (⟨j, hj⟩, ℓ)⟩ ∈ mNeighbors π u := by
      intro u hu
      by_cases hlt : i < j
      · have hu' : u = ⟨(i, j), hlt⟩ := hu.trans (by unfold mkPair; simp [hlt])
        subst hu'
        unfold mNeighbors
        dsimp only
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hj
        have hu' : u = ⟨(j, i), hgt⟩ := hu.trans (by unfold mkPair; simp [hlt])
        subst hu'
        unfold mNeighbors
        dsimp only
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩
    exact haux (src ⟨i, (⟨j, hj⟩, ℓ)⟩) rfl
def mBall {m : ℕ} (π : Config m) (u : Pair m) : ℕ → Finset (Pair m)
  | 0 => {u}
  | n + 1 => mBall π u n ∪ (mBall π u n).biUnion (mNeighbors π)
lemma mem_mBall_self {m : ℕ} (π : Config m) (u : Pair m) (n : ℕ) :
    u ∈ mBall π u n := by
  induction n with
  | zero => simp [mBall]
  | succ k ih => exact Finset.mem_union_left _ ih
lemma mBall_mono {m : ℕ} (π : Config m) (u : Pair m) {a b : ℕ} (h : a ≤ b) :
    mBall π u a ⊆ mBall π u b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left
lemma mem_mBall_step {m : ℕ} (π : Config m) (u : Pair m) (n : ℕ) (de : DirEdge m)
    (h : startV π de ∈ mBall π u n) : endV π de ∈ mBall π u (n + 1) := by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨startV π de, h, mem_mNeighbors_of_edge π de⟩
lemma card_mBall_le {m : ℕ} (π : Config m) (u : Pair m) (n : ℕ) :
    (mBall π u n).card ≤ 65 ^ n := by
  induction n with
  | zero => simp [mBall]
  | succ k ih =>
    unfold mBall
    calc
      (mBall π u k ∪ (mBall π u k).biUnion (mNeighbors π)).card
          ≤ (mBall π u k).card + ((mBall π u k).biUnion (mNeighbors π)).card :=
            Finset.card_union_le _ _
      _ ≤ (mBall π u k).card + ∑ v ∈ mBall π u k, (mNeighbors π v).card := by
            gcongr; exact Finset.card_biUnion_le
      _ ≤ (mBall π u k).card + ∑ _v ∈ mBall π u k, 64 := by
            gcongr; exact card_mNeighbors_le π _
      _ = (mBall π u k).card * 65 := by simp; ring
      _ ≤ 65 ^ k * 65 := Nat.mul_le_mul_right 65 ih
      _ = 65 ^ (k + 1) := by rw [pow_succ]
def IsMWalk {m : ℕ} (π : Config m) {n : ℕ} (u v : Pair m) (w : Fin n → DirEdge m) : Prop :=
  (n = 0 ∧ u = v) ∨
  ∃ hn : 0 < n,
    startV π (w ⟨0, hn⟩) = u ∧
    endV π (w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = v ∧
    ∀ r : ℕ, (hr : r + 1 < n) →
      endV π (w ⟨r, Nat.lt_of_succ_lt hr⟩) = startV π (w ⟨r + 1, hr⟩)
lemma mem_mBall_of_mWalk {m : ℕ} (π : Config m) {n : ℕ} {u v : Pair m}
    {w : Fin n → DirEdge m} (hw : IsMWalk π u v w) :
    v ∈ mBall π u n := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨hn, hstart, hend, hstep⟩
  · exact mem_mBall_self π u 0
  · have haux : ∀ r : ℕ, (hr : r < n) → endV π (w ⟨r, hr⟩) ∈ mBall π u (r + 1) := by
      intro r
      induction r with
      | zero =>
        intro hr
        have h0 : startV π (w ⟨0, hr⟩) ∈ mBall π u 0 := by
          rw [hstart]; exact mem_mBall_self π u 0
        exact mem_mBall_step π u 0 (w ⟨0, hr⟩) h0
      | succ k ih =>
        intro hr
        have hk : k < n := Nat.lt_of_succ_lt hr
        have hprev := ih hk
        rw [hstep k hr] at hprev
        exact mem_mBall_step π u (k + 1) (w ⟨k + 1, hr⟩) hprev
    have hlast := haux (n - 1) (Nat.sub_lt hn Nat.one_pos)
    rw [hend, Nat.sub_add_cancel hn] at hlast
    exact hlast
def IsMCycle {m : ℕ} (π : Config m) {ℓ : ℕ} (hℓ : 0 < ℓ) (c : Fin ℓ → DirEdge m) : Prop :=
  Function.Injective (fun r => (c r).1) ∧
  ∀ r : Fin ℓ, endV π (c r) = startV π (c ⟨(r.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩)
def HasShortCycle {m : ℕ} (π : Config m) (L : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (hℓ : 0 < ℓ), ℓ ≤ L ∧ ∃ c : Fin ℓ → DirEdge m, IsMCycle π hℓ c
def switchCfg {m : ℕ} (π : Config m) (i : Fin m) (p p' : Slot m i) : Config m :=
  Function.update π i (Equiv.swap (π i p) (π i p') * π i)
lemma switchCfg_apply_ne {m : ℕ} (π : Config m) (i j : Fin m) (p p' : Slot m i) (hij : j ≠ i) :
    switchCfg π i p p' j = π j :=
  Function.update_of_ne hij _ π
lemma switchCfg_apply_self {m : ℕ} (π : Config m) (i : Fin m) (p p' : Slot m i) :
    switchCfg π i p p' i = Equiv.swap (π i p) (π i p') * π i :=
  Function.update_self i _ π
lemma switchCfg_apply_p {m : ℕ} (π : Config m) (i : Fin m) (p p' : Slot m i) :
    switchCfg π i p p' i p = π i p' := by
  rw [switchCfg_apply_self]
  simp [Equiv.Perm.mul_apply]
lemma switchCfg_apply_p' {m : ℕ} (π : Config m) (i : Fin m) (p p' : Slot m i) :
    switchCfg π i p p' i p' = π i p := by
  rw [switchCfg_apply_self]
  simp [Equiv.Perm.mul_apply]
lemma switchCfg_apply_other {m : ℕ} (π : Config m) (i : Fin m) (p p' r : Slot m i)
    (h1 : r ≠ p) (h2 : r ≠ p') :
    switchCfg π i p p' i r = π i r := by
  rw [switchCfg_apply_self]
  simp only [Equiv.Perm.mul_apply]
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun h => h1 ((π i).injective h)
  · exact fun h => h2 ((π i).injective h)
lemma switchCfg_apply_eq {m : ℕ} (π : Config m) {i j : Fin m} (hij : j = i)
    (p p' : Slot m i) (r : Slot m j) (h1 : (hij ▸ r) ≠ p) (h2 : (hij ▸ r) ≠ p') :
    switchCfg π i p p' j r = π j r := by
  subst hij
  exact switchCfg_apply_other π j p p' r h1 h2
lemma switchCfg_involutive {m : ℕ} (π : Config m) (i : Fin m) (p p' : Slot m i) :
    switchCfg (switchCfg π i p p') i p p' = π := by
  funext j
  by_cases hj : j = i
  · subst hj
    apply Equiv.ext
    intro r
    by_cases h1 : r = p
    · subst h1; rw [switchCfg_apply_p, switchCfg_apply_p']
    · by_cases h2 : r = p'
      · subst h2; rw [switchCfg_apply_p', switchCfg_apply_p]
      · rw [switchCfg_apply_other _ _ _ _ _ h1 h2, switchCfg_apply_other _ _ _ _ _ h1 h2]
  · rw [switchCfg_apply_ne _ _ _ _ _ hj, switchCfg_apply_ne _ _ _ _ _ hj]
lemma dst_switchCfg_other {m : ℕ} (π : Config m) (i : Fin m) (p p' : Slot m i) (e : EdgeId m)
    (h1 : e ≠ ⟨i, p⟩) (h2 : e ≠ ⟨i, p'⟩) :
    dst (switchCfg π i p p') e = dst π e := by
  rcases e with ⟨j, r⟩
  unfold dst
  by_cases hj : j = i
  · subst hj
    have hr1 : r ≠ p := fun h => h1 (by subst h; rfl)
    have hr2 : r ≠ p' := fun h => h2 (by subst h; rfl)
    simp [switchCfg_apply_other π j p p' r hr1 hr2]
  · simp [switchCfg_apply_ne π i j p p' hj]
def ValidPartner {m : ℕ} (π : Config m) (L : ℕ) (i : Fin m) (p p' : Slot m i) : Prop :=
  let B := mBall π (src ⟨i, p⟩) (L - 1) ∪ mBall π (dst π ⟨i, p⟩) (L - 1)
  src ⟨i, p'⟩ ∉ B ∧ dst π ⟨i, p'⟩ ∉ B
lemma card_validPartner_ge {m : ℕ} (π : Config m) (L : ℕ) (i : Fin m) (p : Slot m i)
    (hm : 16 + 64 * 65 ^ L ≤ m) :
    15 * m ≤ (Finset.univ.filter (fun p' : Slot m i => ValidPartner π L i p p')).card := by
  classical
  set B := mBall π (src ⟨i, p⟩) (L - 1) ∪ mBall π (dst π ⟨i, p⟩) (L - 1) with hB
  have hBcard : B.card ≤ 2 * 65 ^ L := by
    calc
      B.card ≤ (mBall π (src ⟨i, p⟩) (L - 1)).card + (mBall π (dst π ⟨i, p⟩) (L - 1)).card :=
        Finset.card_union_le _ _
      _ ≤ 65 ^ (L - 1) + 65 ^ (L - 1) := by gcongr <;> exact card_mBall_le _ _ _
      _ = 2 * 65 ^ (L - 1) := by ring
      _ ≤ 2 * 65 ^ L := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le L 1))
  have hbad1 : (Finset.univ.filter (fun p' : Slot m i => src ⟨i, p'⟩ ∈ B)).card ≤ 16 * B.card := by
    let f : Slot m i → Pair m × Fin 16 := fun p' => (src ⟨i, p'⟩, p'.2)
    have hf : Function.Injective f := by
      intro a b hab
      simp only [f, Prod.mk.injEq] at hab
      have h1 : a.1.1 = b.1.1 := mkPair_inj_right i a.1.1 b.1.1 a.1.2.symm b.1.2.symm hab.1
      exact Prod.ext (Subtype.ext h1) hab.2
    have hsub : (Finset.univ.filter (fun p' : Slot m i => src ⟨i, p'⟩ ∈ B)).image f ⊆
        B ×ˢ (Finset.univ : Finset (Fin 16)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p', hp', rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact Finset.mem_product.mpr ⟨hp', Finset.mem_univ _⟩
    calc
      (Finset.univ.filter (fun p' : Slot m i => src ⟨i, p'⟩ ∈ B)).card
          = ((Finset.univ.filter (fun p' : Slot m i => src ⟨i, p'⟩ ∈ B)).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
      _ ≤ (B ×ˢ (Finset.univ : Finset (Fin 16))).card := Finset.card_le_card hsub
      _ = 16 * B.card := by simp [Finset.card_product, mul_comm]
  have hbad2 : (Finset.univ.filter (fun p' : Slot m i => dst π ⟨i, p'⟩ ∈ B)).card ≤ 16 * B.card := by
    let f : Slot m i → Pair m × Fin 16 := fun p' => (dst π ⟨i, p'⟩, (π i p').2)
    have hf : Function.Injective f := by
      intro a b hab
      simp only [f, Prod.mk.injEq] at hab
      have h1 : (π i a).1.1 = (π i b).1.1 :=
        mkPair_inj_right i (π i a).1.1 (π i b).1.1 (π i a).1.2.symm (π i b).1.2.symm hab.1
      exact (π i).injective (Prod.ext (Subtype.ext h1) hab.2)
    have hsub : (Finset.univ.filter (fun p' : Slot m i => dst π ⟨i, p'⟩ ∈ B)).image f ⊆
        B ×ˢ (Finset.univ : Finset (Fin 16)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p', hp', rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact Finset.mem_product.mpr ⟨hp', Finset.mem_univ _⟩
    calc
      (Finset.univ.filter (fun p' : Slot m i => dst π ⟨i, p'⟩ ∈ B)).card
          = ((Finset.univ.filter (fun p' : Slot m i => dst π ⟨i, p'⟩ ∈ B)).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
      _ ≤ (B ×ˢ (Finset.univ : Finset (Fin 16))).card := Finset.card_le_card hsub
      _ = 16 * B.card := by simp [Finset.card_product, mul_comm]
  have htot : Fintype.card (Slot m i) = 16 * (m - 1) := by
    simp [Slot, Other, Fintype.card_subtype_compl, mul_comm]
  have hcompl : (Finset.univ.filter (fun p' : Slot m i => ValidPartner π L i p p')).card +
      (Finset.univ.filter (fun p' : Slot m i => ¬ ValidPartner π L i p p')).card =
      16 * (m - 1) := by
    have := card_filter_add_not
      (s := (Finset.univ : Finset (Slot m i))) (p := fun p' => ValidPartner π L i p p')
    simpa [htot] using this
  have hbad_union : (Finset.univ.filter (fun p' : Slot m i => ¬ ValidPartner π L i p p')).card ≤
      32 * B.card := by
    have hsub : Finset.univ.filter (fun p' : Slot m i => ¬ ValidPartner π L i p p') ⊆
        Finset.univ.filter (fun p' : Slot m i => src ⟨i, p'⟩ ∈ B) ∪
        Finset.univ.filter (fun p' : Slot m i => dst π ⟨i, p'⟩ ∈ B) := by
      intro p' hp'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp' ⊢
      dsimp only [ValidPartner] at hp'
      rw [← hB, not_and_or, not_not, not_not] at hp'
      exact hp'
    calc
      (Finset.univ.filter (fun p' : Slot m i => ¬ ValidPartner π L i p p')).card
          ≤ (Finset.univ.filter (fun p' : Slot m i => src ⟨i, p'⟩ ∈ B) ∪
              Finset.univ.filter (fun p' : Slot m i => dst π ⟨i, p'⟩ ∈ B)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun p' : Slot m i => src ⟨i, p'⟩ ∈ B)).card +
          (Finset.univ.filter (fun p' : Slot m i => dst π ⟨i, p'⟩ ∈ B)).card :=
            Finset.card_union_le _ _
      _ ≤ 16 * B.card + 16 * B.card := Nat.add_le_add hbad1 hbad2
      _ = 32 * B.card := by ring
  have h32 : 32 * B.card ≤ 64 * 65 ^ L := by linarith
  omega
lemma cycle_segment_mWalk {m : ℕ} (π : Config m) (i : Fin m) (p p' : Slot m i)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (c : Fin ℓ → DirEdge m) (hc : IsMCycle (switchCfg π i p p') hℓ c)
    (a k : ℕ) (_hk : k < ℓ)
    (havoid : ∀ r : ℕ, r < k →
      (c ⟨(a + r) % ℓ, Nat.mod_lt _ hℓ⟩).1 ≠ ⟨i, p⟩ ∧
      (c ⟨(a + r) % ℓ, Nat.mod_lt _ hℓ⟩).1 ≠ ⟨i, p'⟩) :
    let w : Fin k → DirEdge m := fun r => c ⟨(a + r.val) % ℓ, Nat.mod_lt _ hℓ⟩
    IsMWalk π
      (if h0 : 0 < k then startV π (w ⟨0, h0⟩) else startV (switchCfg π i p p') (c ⟨a % ℓ, Nat.mod_lt _ hℓ⟩))
      (if h0 : 0 < k then endV π (w ⟨k - 1, Nat.sub_lt h0 Nat.one_pos⟩)
        else startV (switchCfg π i p p') (c ⟨a % ℓ, Nat.mod_lt _ hℓ⟩)) w := by
  intro w
  by_cases h0 : 0 < k
  · right
    refine ⟨h0, by simp [h0], by simp [h0], ?_⟩
    intro r hr
    have h1 := havoid r (Nat.lt_of_succ_lt hr)
    have h2 := havoid (r + 1) hr
    have hstep := hc.2 ⟨(a + r) % ℓ, Nat.mod_lt _ hℓ⟩
    have hmod : ((a + r) % ℓ + 1) % ℓ = (a + (r + 1)) % ℓ := by
      rw [Nat.mod_add_mod, add_assoc]
    have hsame1 : endV (switchCfg π i p p') (w ⟨r, Nat.lt_of_succ_lt hr⟩) =
        endV π (w ⟨r, Nat.lt_of_succ_lt hr⟩) := by
      unfold endV
      split_ifs
      · exact dst_switchCfg_other π i p p' _ h1.1 h1.2
      · rfl
    have hsame2 : startV (switchCfg π i p p') (w ⟨r + 1, hr⟩) =
        startV π (w ⟨r + 1, hr⟩) := by
      unfold startV
      split_ifs
      · rfl
      · exact dst_switchCfg_other π i p p' _ h2.1 h2.2
    rw [← hsame1, ← hsame2]
    simpa [w, hmod] using hstep
  · left
    exact ⟨Nat.eq_zero_of_not_pos h0, by simp [h0]⟩
lemma switchCfg_no_new_short_cycle {m : ℕ} (π : Config m) (L : ℕ)
    (i : Fin m) (p p' : Slot m i) (hvp : ValidPartner π L i p p')
    {ℓ : ℕ} (_hℓ : 0 < ℓ) (hℓL : ℓ ≤ L)
    (hnoshort : ∀ (t : ℕ) (ht : 0 < t), t < ℓ → ¬ ∃ c : Fin t → DirEdge m, IsMCycle π ht c)
    {t : ℕ} (ht : 0 < t) (htℓ : t ≤ ℓ)
    (c : Fin t → DirEdge m) (hc : IsMCycle (switchCfg π i p p') ht c) :
    ∀ r : Fin t, (c r).1 ≠ ⟨i, p⟩ ∧ (c r).1 ≠ ⟨i, p'⟩ := by
  set π' := switchCfg π i p p' with hπ'
  set e : EdgeId m := ⟨i, p⟩
  set e' : EdgeId m := ⟨i, p'⟩
  have hene : e ≠ e' := by
    intro h
    have hp : p = p' := by simpa [e, e'] using h
    subst hp
    exact hvp.1 (Finset.mem_union_left _ (mem_mBall_self π (src ⟨i, p⟩) (L - 1)))
  have hno_walk_cross : ∀ (k : ℕ) (u v : Pair m) (w : Fin k → DirEdge m),
      k < L → IsMWalk π u v w →
      (u = src e ∨ u = dst π e) → (v = src e' ∨ v = dst π e') → False := by
    intro k u v w hk hw hu hv
    have hvB : v ∈ mBall π u k := mem_mBall_of_mWalk π hw
    have hk1 : k ≤ L - 1 := by omega
    have hvB' : v ∈ mBall π u (L - 1) := mBall_mono π u hk1 hvB
    have hvU : v ∈ mBall π (src e) (L - 1) ∪ mBall π (dst π e) (L - 1) := by
      rcases hu with rfl | rfl
      · exact Finset.mem_union_left _ hvB'
      · exact Finset.mem_union_right _ hvB'
    rcases hv with rfl | rfl
    · exact hvp.1 hvU
    · exact hvp.2 hvU
  have hno_walk_cross_rev : ∀ (k : ℕ) (u v : Pair m) (w : Fin k → DirEdge m),
      k < L → IsMWalk π u v w →
      (u = src e' ∨ u = dst π e') → (v = src e ∨ v = dst π e) → False := by
    intro k u v w hk hw hu hv
    let wrev : Fin k → DirEdge m := fun r => revDir (w ⟨k - 1 - r.val, by omega⟩)
    have hwrev : IsMWalk π v u wrev := by
      rcases hw with ⟨rfl, rfl⟩ | ⟨hk0, hst, hen, hsp⟩
      · left; exact ⟨rfl, rfl⟩
      · right
        refine ⟨hk0, ?_, ?_, ?_⟩
        · simp only [wrev, startV_rev, Nat.sub_zero]
          exact hen
        · simp only [wrev, endV_rev]
          have : k - 1 - (k - 1) = 0 := Nat.sub_self _
          simpa [this] using hst
        · intro r hr
          simp only [wrev, endV_rev, startV_rev]
          have h1 : k - 1 - (r + 1) + 1 = k - 1 - r := by omega
          have hlt : k - 1 - (r + 1) + 1 < k := by omega
          have hsp' := hsp (k - 1 - (r + 1)) hlt
          simpa [h1] using hsp'.symm
    exact hno_walk_cross k v u wrev hk hwrev hv hu
  have hdst_e : dst π' e = dst π e' := by
    simp [dst, π', e, e', switchCfg_apply_p]
  have hdst_e' : dst π' e' = dst π e := by
    simp [dst, π', e, e', switchCfg_apply_p']
  by_contra hcontra
  push Not at hcontra
  have hex : (∃ r : Fin t, (c r).1 = e) ∨ (∃ r : Fin t, (c r).1 = e') := by
    rcases hcontra with ⟨r, hr⟩
    by_cases h1 : (c r).1 = e
    · exact Or.inl ⟨r, h1⟩
    · exact Or.inr ⟨r, hr h1⟩
  have hsingle : ∀ (a : Fin t) (ha : (c a).1 = e ∨ (c a).1 = e'),
      (∀ r : Fin t, r ≠ a → (c r).1 ≠ e ∧ (c r).1 ≠ e') → False := by
    intro a ha hall
    have hseg := cycle_segment_mWalk π i p p' ht c hc (a.val + 1) (t - 1) (Nat.sub_lt ht Nat.one_pos)
    have hav : ∀ r : ℕ, r < t - 1 →
        (c ⟨(a.val + 1 + r) % t, Nat.mod_lt _ ht⟩).1 ≠ e ∧
        (c ⟨(a.val + 1 + r) % t, Nat.mod_lt _ ht⟩).1 ≠ e' := by
      intro r hr
      apply hall
      intro heq
      have hval : (a.val + 1 + r) % t = a.val := congrArg Fin.val heq
      have h1 : a.val + (1 + r) ≡ a.val + 0 [MOD t] := by
        change (a.val + (1 + r)) % t = (a.val + 0) % t
        rw [add_zero, Nat.mod_eq_of_lt a.isLt, ← add_assoc]; exact hval
      have h2 : (1 + r) % t = 0 := by
        have := Nat.ModEq.add_left_cancel' a.val h1
        simpa [Nat.ModEq] using this
      have h3 : 1 + r < t := by omega
      rw [Nat.mod_eq_of_lt h3] at h2
      omega
    have hw := hseg hav
    set u0 := endV π' (c a)
    set v0 := startV π' (c a)
    have hstart_eq : (if h0 : 0 < t - 1 then startV π (c ⟨(a.val + 1 + 0) % t, Nat.mod_lt _ ht⟩)
        else startV π' (c ⟨(a.val + 1) % t, Nat.mod_lt _ ht⟩)) = u0 := by
      have hstep := hc.2 a
      split_ifs with h0
      · have hne := hav 0 h0
        have hsame : startV π' (c ⟨(a.val + 1 + 0) % t, Nat.mod_lt _ ht⟩) =
            startV π (c ⟨(a.val + 1 + 0) % t, Nat.mod_lt _ ht⟩) := by
          unfold startV; split_ifs
          · rfl
          · exact dst_switchCfg_other π i p p' _ hne.1 hne.2
        rw [← hsame]; simpa [u0] using hstep.symm
      · simpa [u0] using hstep.symm
    have hend_eq : (if h0 : 0 < t - 1 then endV π (c ⟨(a.val + 1 + (t - 1 - 1)) % t, Nat.mod_lt _ ht⟩)
        else startV π' (c ⟨(a.val + 1) % t, Nat.mod_lt _ ht⟩)) = v0 := by
      split_ifs with h0
      · have hne := hav (t - 1 - 1) (by omega)
        have hsame : endV π' (c ⟨(a.val + 1 + (t - 1 - 1)) % t, Nat.mod_lt _ ht⟩) =
            endV π (c ⟨(a.val + 1 + (t - 1 - 1)) % t, Nat.mod_lt _ ht⟩) := by
          unfold endV; split_ifs
          · exact dst_switchCfg_other π i p p' _ hne.1 hne.2
          · rfl
        rw [← hsame]
        have hstep := hc.2 ⟨(a.val + 1 + (t - 1 - 1)) % t, Nat.mod_lt _ ht⟩
        have hidx : ((a.val + 1 + (t - 1 - 1)) % t + 1) % t = a.val := by
          rw [Nat.mod_add_mod]
          have : a.val + 1 + (t - 1 - 1) + 1 = a.val + t := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        simpa [v0, hidx] using hstep
      · have ht1 : t = 1 := by omega
        have ha0 : a.val = 0 := by omega
        have hidx : (a.val + 1) % t = a.val := by
          rw [ha0, ht1]
        simp [v0, hidx]
    dsimp only at hw
    rw [hstart_eq, hend_eq] at hw
    have htlt : t - 1 < L := by omega
    rcases ha with ha | ha
    · rcases hca : c a with ⟨ed, b⟩
      have hed : ed = e := by simpa [hca] using ha
      subst hed
      cases b
      ·
        have hu : u0 = src e := by simp [u0, hca, endV]
        have hv : v0 = dst π e' := by simp [v0, hca, startV, hdst_e]
        exact hno_walk_cross (t - 1) u0 v0 _ htlt hw (Or.inl hu) (Or.inr hv)
      ·
        have hu : u0 = dst π e' := by simp [u0, hca, endV, hdst_e]
        have hv : v0 = src e := by simp [v0, hca, startV]
        exact hno_walk_cross_rev (t - 1) u0 v0 _ htlt hw (Or.inr hu) (Or.inl hv)
    · rcases hca : c a with ⟨ed, b⟩
      have hed : ed = e' := by simpa [hca] using ha
      subst hed
      cases b
      ·
        have hu : u0 = src e' := by simp [u0, hca, endV]
        have hv : v0 = dst π e := by simp [v0, hca, startV, hdst_e']
        exact hno_walk_cross_rev (t - 1) u0 v0 _ htlt hw (Or.inl hu) (Or.inr hv)
      ·
        have hu : u0 = dst π e := by simp [u0, hca, endV, hdst_e']
        have hv : v0 = src e' := by simp [v0, hca, startV]
        exact hno_walk_cross (t - 1) u0 v0 _ htlt hw (Or.inr hu) (Or.inl hv)
  by_cases hboth : (∃ r₁ : Fin t, (c r₁).1 = e) ∧ (∃ r₂ : Fin t, (c r₂).1 = e')
  · rcases hboth with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
    have hr12 : r₁ ≠ r₂ := fun h => hene (hr₁.symm.trans (h ▸ hr₂))
    let k1 : ℕ := (r₂.val + t - r₁.val) % t - 1
    let k2 : ℕ := (r₁.val + t - r₂.val) % t - 1
    have hdiff1 : 0 < (r₂.val + t - r₁.val) % t := by
      by_contra h0
      have h0' : (r₂.val + t - r₁.val) % t = 0 := Nat.eq_zero_of_not_pos h0
      by_cases hlt : r₁.val < r₂.val
      · have : r₂.val + t - r₁.val = (r₂.val - r₁.val) + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'
        omega
      · have hgt : r₂.val < r₁.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hr12 (Fin.ext h).symm)
        rw [Nat.mod_eq_of_lt (by omega)] at h0'
        omega
    have hdiff2 : 0 < (r₁.val + t - r₂.val) % t := by
      by_contra h0
      have h0' : (r₁.val + t - r₂.val) % t = 0 := Nat.eq_zero_of_not_pos h0
      by_cases hlt : r₂.val < r₁.val
      · have : r₁.val + t - r₂.val = (r₁.val - r₂.val) + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'
        omega
      · have hgt : r₁.val < r₂.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hr12 (Fin.ext h))
        rw [Nat.mod_eq_of_lt (by omega)] at h0'
        omega
    have hsum_k : k1 + k2 + 2 = t := by
      dsimp only [k1, k2]
      by_cases hlt : r₁.val < r₂.val
      · have h1 : (r₂.val + t - r₁.val) % t = r₂.val - r₁.val := by
          have : r₂.val + t - r₁.val = (r₂.val - r₁.val) + t := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (r₁.val + t - r₂.val) % t = r₁.val + t - r₂.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]; omega
      · have hgt : r₂.val < r₁.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hr12 (Fin.ext h).symm)
        have h1 : (r₂.val + t - r₁.val) % t = r₂.val + t - r₁.val :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : (r₁.val + t - r₂.val) % t = r₁.val - r₂.val := by
          have : r₁.val + t - r₂.val = (r₁.val - r₂.val) + t := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]; omega
    have hmod_r2 : (r₁.val + 1 + k1) % t = r₂.val := by
      dsimp only [k1]
      by_cases hlt : r₁.val < r₂.val
      · have h1 : (r₂.val + t - r₁.val) % t = r₂.val - r₁.val := by
          have : r₂.val + t - r₁.val = (r₂.val - r₁.val) + t := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : r₁.val + 1 + (r₂.val - r₁.val - 1) = r₂.val := by omega
        rw [this, Nat.mod_eq_of_lt r₂.isLt]
      · have hgt : r₂.val < r₁.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hr12 (Fin.ext h).symm)
        have h1 : (r₂.val + t - r₁.val) % t = r₂.val + t - r₁.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : r₁.val + 1 + (r₂.val + t - r₁.val - 1) = r₂.val + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r₂.isLt]
    have hmod_r1 : (r₂.val + 1 + k2) % t = r₁.val := by
      dsimp only [k2]
      by_cases hlt : r₂.val < r₁.val
      · have h1 : (r₁.val + t - r₂.val) % t = r₁.val - r₂.val := by
          have : r₁.val + t - r₂.val = (r₁.val - r₂.val) + t := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : r₂.val + 1 + (r₁.val - r₂.val - 1) = r₁.val := by omega
        rw [this, Nat.mod_eq_of_lt r₁.isLt]
      · have hgt : r₁.val < r₂.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hr12 (Fin.ext h))
        have h1 : (r₁.val + t - r₂.val) % t = r₁.val + t - r₂.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : r₂.val + 1 + (r₁.val + t - r₂.val - 1) = r₁.val + t := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r₁.isLt]
    have hav1 : ∀ r : ℕ, r < k1 →
        (c ⟨(r₁.val + 1 + r) % t, Nat.mod_lt _ ht⟩).1 ≠ e ∧
        (c ⟨(r₁.val + 1 + r) % t, Nat.mod_lt _ ht⟩).1 ≠ e' := by
      intro r hr
      constructor
      · intro heq
        have := congrArg Fin.val (hc.1 (heq.trans hr₁.symm))
        dsimp only at this
        have h1 : r₁.val + (1 + r) ≡ r₁.val + 0 [MOD t] := by
          change (r₁.val + (1 + r)) % t = (r₁.val + 0) % t
          rw [add_zero, Nat.mod_eq_of_lt r₁.isLt, ← add_assoc]; exact this
        have h2 : (1 + r) % t = 0 := by
          have := Nat.ModEq.add_left_cancel' r₁.val h1
          simpa [Nat.ModEq] using this
        rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      · intro heq
        have := congrArg Fin.val (hc.1 (heq.trans hr₂.symm))
        dsimp only at this
        rw [← hmod_r2] at this
        have h1 : (r₁.val + 1 + r) % t = (r₁.val + 1 + k1) % t := this
        have h2 : r % t = k1 % t := by
          have := Nat.ModEq.add_left_cancel' (r₁.val + 1) h1
          simpa [Nat.ModEq] using this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    have hav2 : ∀ r : ℕ, r < k2 →
        (c ⟨(r₂.val + 1 + r) % t, Nat.mod_lt _ ht⟩).1 ≠ e ∧
        (c ⟨(r₂.val + 1 + r) % t, Nat.mod_lt _ ht⟩).1 ≠ e' := by
      intro r hr
      constructor
      · intro heq
        have := congrArg Fin.val (hc.1 (heq.trans hr₁.symm))
        dsimp only at this
        rw [← hmod_r1] at this
        have h1 : (r₂.val + 1 + r) % t = (r₂.val + 1 + k2) % t := this
        have h2 : r % t = k2 % t := by
          have := Nat.ModEq.add_left_cancel' (r₂.val + 1) h1
          simpa [Nat.ModEq] using this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      · intro heq
        have := congrArg Fin.val (hc.1 (heq.trans hr₂.symm))
        dsimp only at this
        have h1 : r₂.val + (1 + r) ≡ r₂.val + 0 [MOD t] := by
          change (r₂.val + (1 + r)) % t = (r₂.val + 0) % t
          rw [add_zero, Nat.mod_eq_of_lt r₂.isLt, ← add_assoc]; exact this
        have h2 : (1 + r) % t = 0 := by
          have := Nat.ModEq.add_left_cancel' r₂.val h1
          simpa [Nat.ModEq] using this
        rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    have hw1_raw := cycle_segment_mWalk π i p p' ht c hc (r₁.val + 1) k1 (by omega) hav1
    have hw2_raw := cycle_segment_mWalk π i p p' ht c hc (r₂.val + 1) k2 (by omega) hav2
    have hw1_st : (if h0 : 0 < k1 then startV π (c ⟨(r₁.val + 1 + 0) % t, Nat.mod_lt _ ht⟩)
        else startV π' (c ⟨(r₁.val + 1) % t, Nat.mod_lt _ ht⟩)) = endV π' (c r₁) := by
      have hstep := hc.2 r₁
      split_ifs with h0
      · have hne := hav1 0 h0
        have hsame : startV π' (c ⟨(r₁.val + 1 + 0) % t, Nat.mod_lt _ ht⟩) =
            startV π (c ⟨(r₁.val + 1 + 0) % t, Nat.mod_lt _ ht⟩) := by
          unfold startV; split_ifs
          · rfl
          · exact dst_switchCfg_other π i p p' _ hne.1 hne.2
        rw [← hsame]; simpa using hstep.symm
      · simpa using hstep.symm
    have hw1_en : (if h0 : 0 < k1 then endV π (c ⟨(r₁.val + 1 + (k1 - 1)) % t, Nat.mod_lt _ ht⟩)
        else startV π' (c ⟨(r₁.val + 1) % t, Nat.mod_lt _ ht⟩)) = startV π' (c r₂) := by
      split_ifs with h0
      · have hne := hav1 (k1 - 1) (by omega)
        have hsame : endV π' (c ⟨(r₁.val + 1 + (k1 - 1)) % t, Nat.mod_lt _ ht⟩) =
            endV π (c ⟨(r₁.val + 1 + (k1 - 1)) % t, Nat.mod_lt _ ht⟩) := by
          unfold endV; split_ifs
          · exact dst_switchCfg_other π i p p' _ hne.1 hne.2
          · rfl
        rw [← hsame]
        have hstep := hc.2 ⟨(r₁.val + 1 + (k1 - 1)) % t, Nat.mod_lt _ ht⟩
        have hidx : ((r₁.val + 1 + (k1 - 1)) % t + 1) % t = r₂.val := by
          rw [Nat.mod_add_mod]
          have : r₁.val + 1 + (k1 - 1) + 1 = r₁.val + 1 + k1 := by omega
          rw [this]; exact hmod_r2
        simpa [hidx] using hstep
      · have hk0 : k1 = 0 := Nat.eq_zero_of_not_pos h0
        have hidx : (r₁.val + 1) % t = r₂.val := by simpa [hk0] using hmod_r2
        simp [hidx]
    have hw2_st : (if h0 : 0 < k2 then startV π (c ⟨(r₂.val + 1 + 0) % t, Nat.mod_lt _ ht⟩)
        else startV π' (c ⟨(r₂.val + 1) % t, Nat.mod_lt _ ht⟩)) = endV π' (c r₂) := by
      have hstep := hc.2 r₂
      split_ifs with h0
      · have hne := hav2 0 h0
        have hsame : startV π' (c ⟨(r₂.val + 1 + 0) % t, Nat.mod_lt _ ht⟩) =
            startV π (c ⟨(r₂.val + 1 + 0) % t, Nat.mod_lt _ ht⟩) := by
          unfold startV; split_ifs
          · rfl
          · exact dst_switchCfg_other π i p p' _ hne.1 hne.2
        rw [← hsame]; simpa using hstep.symm
      · simpa using hstep.symm
    have hw2_en : (if h0 : 0 < k2 then endV π (c ⟨(r₂.val + 1 + (k2 - 1)) % t, Nat.mod_lt _ ht⟩)
        else startV π' (c ⟨(r₂.val + 1) % t, Nat.mod_lt _ ht⟩)) = startV π' (c r₁) := by
      split_ifs with h0
      · have hne := hav2 (k2 - 1) (by omega)
        have hsame : endV π' (c ⟨(r₂.val + 1 + (k2 - 1)) % t, Nat.mod_lt _ ht⟩) =
            endV π (c ⟨(r₂.val + 1 + (k2 - 1)) % t, Nat.mod_lt _ ht⟩) := by
          unfold endV; split_ifs
          · exact dst_switchCfg_other π i p p' _ hne.1 hne.2
          · rfl
        rw [← hsame]
        have hstep := hc.2 ⟨(r₂.val + 1 + (k2 - 1)) % t, Nat.mod_lt _ ht⟩
        have hidx : ((r₂.val + 1 + (k2 - 1)) % t + 1) % t = r₁.val := by
          rw [Nat.mod_add_mod]
          have : r₂.val + 1 + (k2 - 1) + 1 = r₂.val + 1 + k2 := by omega
          rw [this]; exact hmod_r1
        simpa [hidx] using hstep
      · have hk0 : k2 = 0 := Nat.eq_zero_of_not_pos h0
        have hidx : (r₂.val + 1) % t = r₁.val := by simpa [hk0] using hmod_r1
        simp [hidx]
    dsimp only at hw1_raw hw2_raw
    rw [hw1_st, hw1_en] at hw1_raw
    rw [hw2_st, hw2_en] at hw2_raw
    have hclose : ∀ (k : ℕ) (w : Fin k → DirEdge m) (de : DirEdge m),
        Function.Injective (fun r => (w r).1) →
        (∀ r, (w r).1 ≠ de.1) →
        IsMWalk π (endV π de) (startV π de) w →
        ℓ ≤ k + 1 := by
      intro k w de hinj hne hw
      by_contra hlt
      push Not at hlt
      let cyc : Fin (k + 1) → DirEdge m := fun r =>
        if hr : r.val < k then w ⟨r.val, hr⟩ else de
      have hcyc : IsMCycle π (Nat.succ_pos k) cyc := by
        constructor
        · intro a b hab
          dsimp only [cyc] at hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k <;> simp only [ha, hb, ↓reduceDIte] at hab
          · exact Fin.ext (congrArg (fun x : Fin k => x.val) (hinj hab))
          · exact (hne ⟨a.val, ha⟩ hab).elim
          · exact (hne ⟨b.val, hb⟩ hab.symm).elim
          · exact Fin.ext (by omega)
        · intro r
          rcases hw with ⟨rfl, heq⟩ | ⟨hk0, hst, hen, hsp⟩
          · simp [cyc, heq]
          · by_cases hrk : r.val + 1 < k
            · have h1 : r.val < k := by omega
              have hmod : (r.val + 1) % (k + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [cyc, h1, hmod, hrk, ↓reduceDIte]
              exact hsp r.val hrk
            · by_cases hr1 : r.val + 1 = k
              · have h1 : r.val < k := by omega
                have hmod : (r.val + 1) % (k + 1) = k := by
                  rw [hr1, Nat.mod_eq_of_lt (by omega)]
                have hnk : ¬ k < k := lt_irrefl k
                simp only [cyc, h1, hmod, hnk, ↓reduceDIte]
                have hr_eq : r.val = k - 1 := by omega
                simpa [hr_eq] using hen
              · have hrk' : r.val = k := by omega
                have hnk : ¬ r.val < k := by omega
                have hmod : (r.val + 1) % (k + 1) = 0 := by
                  rw [hrk', Nat.mod_self]
                simp only [cyc, hnk, hmod, hk0, ↓reduceDIte]
                exact hst.symm
      exact hnoshort (k + 1) (Nat.succ_pos k) hlt ⟨cyc, hcyc⟩
    have hinj1 : Function.Injective (fun r : Fin k1 => (c ⟨(r₁.val + 1 + r.val) % t, Nat.mod_lt _ ht⟩).1) := by
      intro a b hab
      have h1 := congrArg Fin.val (hc.1 hab)
      dsimp only at h1
      have h2 : a.val % t = b.val % t := by
        have := Nat.ModEq.add_left_cancel' (r₁.val + 1) h1
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      exact Fin.ext h2
    have hinj2 : Function.Injective (fun r : Fin k2 => (c ⟨(r₂.val + 1 + r.val) % t, Nat.mod_lt _ ht⟩).1) := by
      intro a b hab
      have h1 := congrArg Fin.val (hc.1 hab)
      dsimp only at h1
      have h2 : a.val % t = b.val % t := by
        have := Nat.ModEq.add_left_cancel' (r₂.val + 1) h1
        simpa [Nat.ModEq] using this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      exact Fin.ext h2
    rcases hcr1 : c r₁ with ⟨ed1, b1⟩
    rcases hcr2 : c r₂ with ⟨ed2, b2⟩
    have hed1 : ed1 = e := by simpa [hcr1] using hr₁
    have hed2 : ed2 = e' := by simpa [hcr2] using hr₂
    subst hed1; subst hed2
    cases b1 <;> cases b2
    ·
      have h1 : ℓ ≤ k1 + 1 := by
        apply hclose k1 _ (e, false) hinj1 (fun r => (hav1 r.val r.isLt).1)
        simpa [hcr1, hcr2, startV, endV, hdst_e, hdst_e'] using hw1_raw
      have h2 : ℓ ≤ k2 + 1 := by
        apply hclose k2 _ (e', false) hinj2 (fun r => (hav2 r.val r.isLt).2)
        simpa [hcr1, hcr2, startV, endV, hdst_e, hdst_e'] using hw2_raw
      omega
    ·
      exact hno_walk_cross k1 (endV π' (c r₁)) (startV π' (c r₂)) _ (by omega) hw1_raw
        (Or.inl (by simp [hcr1, endV])) (Or.inl (by simp [hcr2, startV]))
    ·
      exact hno_walk_cross_rev k1 (endV π' (c r₁)) (startV π' (c r₂)) _ (by omega) hw1_raw
        (Or.inr (by simp [hcr1, endV, hdst_e])) (Or.inr (by simp [hcr2, startV, hdst_e']))
    ·
      have h1 : ℓ ≤ k1 + 1 := by
        apply hclose k1 _ (e', true) hinj1 (fun r => (hav1 r.val r.isLt).2)
        simpa [hcr1, hcr2, startV, endV, hdst_e, hdst_e'] using hw1_raw
      have h2 : ℓ ≤ k2 + 1 := by
        apply hclose k2 _ (e, true) hinj2 (fun r => (hav2 r.val r.isLt).1)
        simpa [hcr1, hcr2, startV, endV, hdst_e, hdst_e'] using hw2_raw
      omega
  ·
    rcases hex with ⟨r, hr⟩ | ⟨r, hr⟩
    · apply hsingle r (Or.inl hr)
      intro r' hr'
      exact ⟨fun h => hr' (hc.1 (h.trans hr.symm)), fun h => hboth ⟨⟨r, hr⟩, ⟨r', h⟩⟩⟩
    · apply hsingle r (Or.inr hr)
      intro r' hr'
      exact ⟨fun h => hboth ⟨⟨r', h⟩, ⟨r, hr⟩⟩, fun h => hr' (hc.1 (h.trans hr.symm))⟩
noncomputable def goodConfigs (m L : ℕ) : Finset (Config m) := by
  classical
  exact Finset.univ.filter (fun π => ¬ HasShortCycle π L)
lemma goodConfigs_nonempty (m L : ℕ) (hm : 16 + 64 * 65 ^ L ≤ m) :
    (goodConfigs m L).Nonempty := by
  classical
  let minLen (π : Config m) : ℕ :=
    if h : HasShortCycle π L then Nat.find h else L + 1
  let defect (π : Config m) : ℕ := L + 1 - minLen π
  let cycCount (π : Config m) : ℕ :=
    if h : 0 < minLen π then
      (Finset.univ.filter (fun c : Fin (minLen π) → DirEdge m => IsMCycle π h c)).card
    else 0
  have hne : (Finset.univ : Finset (Config m)).Nonempty := ⟨fun _ => 1, Finset.mem_univ _⟩
  let minDef := (Finset.univ : Finset (Config m)).inf' hne defect
  let S1 := Finset.univ.filter (fun π : Config m => defect π = minDef)
  have hS1 : S1.Nonempty := by
    obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' hne defect
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.symm⟩⟩
  obtain ⟨π, hπS1, hπmin⟩ := Finset.exists_min_image S1 cycCount hS1
  have hπDef : defect π = minDef := (Finset.mem_filter.mp hπS1).2
  by_cases hsc : HasShortCycle π L
  ·
    exfalso
    set ℓ := Nat.find hsc with hℓ_def
    have hℓ_spec := Nat.find_spec hsc
    rcases hℓ_spec with ⟨hℓ_pos, hℓ_le, c0, hc0⟩
    have hmin_eq : minLen π = ℓ := by simp [minLen, hsc, hℓ_def]
    have hnoshort : ∀ (t : ℕ) (ht : 0 < t), t < ℓ → ¬ ∃ c : Fin t → DirEdge m, IsMCycle π ht c := by
      intro t ht hlt ⟨c, hc⟩
      have hbad : ∃ (h : 0 < t), t ≤ L ∧ ∃ c, IsMCycle π h c := ⟨ht, by omega, c, hc⟩
      exact Nat.find_min hsc hlt hbad
    rcases he0 : (c0 ⟨0, hℓ_pos⟩).1 with ⟨i, p⟩
    have hvp_card := card_validPartner_ge π L i p hm
    have hvp_pos : 0 < (Finset.univ.filter (fun p' : Slot m i => ValidPartner π L i p p')).card := by
      omega
    obtain ⟨p', hp'⟩ := Finset.card_pos.mp hvp_pos
    have hvp : ValidPartner π L i p p' := (Finset.mem_filter.mp hp').2
    set π' := switchCfg π i p p'
    have hcyc_sub : ∀ (t : ℕ) (ht : 0 < t), t ≤ ℓ → ∀ c : Fin t → DirEdge m,
        IsMCycle π' ht c → IsMCycle π ht c ∧ ∀ r, (c r).1 ≠ ⟨i, p⟩ := by
      intro t ht htℓ c hc
      have hav := switchCfg_no_new_short_cycle π L i p p' hvp hℓ_pos hℓ_le hnoshort ht htℓ c hc
      refine ⟨⟨hc.1, fun r => ?_⟩, fun r => (hav r).1⟩
      have hstep := hc.2 r
      have h1 : endV π' (c r) = endV π (c r) := by
        unfold endV; split_ifs
        · exact dst_switchCfg_other π i p p' _ (hav r).1 (hav r).2
        · rfl
      have h2 : startV π' (c ⟨(r.val + 1) % t, Nat.mod_lt _ ht⟩) =
          startV π (c ⟨(r.val + 1) % t, Nat.mod_lt _ ht⟩) := by
        unfold startV; split_ifs
        · rfl
        · exact dst_switchCfg_other π i p p' _ (hav _).1 (hav _).2
      rw [← h1, ← h2]; exact hstep
    have hmin_ge : ℓ ≤ minLen π' := by
      by_cases hsc' : HasShortCycle π' L
      · simp only [minLen, hsc', ↓reduceDIte]
        by_contra hlt
        push Not at hlt
        rcases Nat.find_spec hsc' with ⟨ht0, _, c, hc⟩
        exact hnoshort _ ht0 hlt ⟨c, (hcyc_sub _ ht0 (le_of_lt hlt) c hc).1⟩
      · simp only [minLen, hsc', ↓reduceDIte]; omega
    have hdef_le : defect π' ≤ defect π := by
      dsimp only [defect]
      rw [hmin_eq]; omega
    have hdef_eq : defect π' = minDef := by
      have hge : minDef ≤ defect π' := Finset.inf'_le defect (Finset.mem_univ π')
      omega
    have hmin_eq' : minLen π' = ℓ := by
      dsimp only [defect] at hdef_eq hπDef
      rw [hmin_eq] at hπDef
      omega
    have hπ'S1 : π' ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef_eq⟩
    have hle_cnt := hπmin π' hπ'S1
    have hlt_cnt : cycCount π' < cycCount π := by
      dsimp only [cycCount]
      have hpos1 : 0 < minLen π := hmin_eq ▸ hℓ_pos
      have hpos2 : 0 < minLen π' := hmin_eq' ▸ hℓ_pos
      simp only [hpos1, hpos2, ↓reduceDIte]
      have heq_f : ∀ (k : ℕ) (hk : 0 < k) (hk' : k = ℓ),
          (Finset.univ.filter (fun c : Fin k → DirEdge m => IsMCycle π' hk c)).card =
          (Finset.univ.filter (fun c : Fin ℓ → DirEdge m => IsMCycle π' hℓ_pos c)).card := by
        rintro k hk rfl; rfl
      have heq_f2 : ∀ (k : ℕ) (hk : 0 < k) (hk' : k = ℓ),
          (Finset.univ.filter (fun c : Fin k → DirEdge m => IsMCycle π hk c)).card =
          (Finset.univ.filter (fun c : Fin ℓ → DirEdge m => IsMCycle π hℓ_pos c)).card := by
        rintro k hk rfl; rfl
      rw [heq_f _ hpos2 hmin_eq', heq_f2 _ hpos1 hmin_eq]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact (hcyc_sub ℓ hℓ_pos le_rfl c hc).1
      · intro heq
        have hc0_mem : c0 ∈ Finset.univ.filter (fun c : Fin ℓ → DirEdge m => IsMCycle π hℓ_pos c) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩
        rw [← heq] at hc0_mem
        have hc0' : IsMCycle π' hℓ_pos c0 := (Finset.mem_filter.mp hc0_mem).2
        exact (hcyc_sub ℓ hℓ_pos le_rfl c0 hc0').2 ⟨0, hℓ_pos⟩ he0
    omega
  · exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩⟩
lemma switching_count_bound {m L t : ℕ} (hm : 16 + 64 * 65 ^ L ≤ m)
    (ci : Fin t → Fin m) (cp : (r : Fin t) → Slot m (ci r))
    (cq : (r : Fin t) → Slot m (ci r))
    (hdist : ∀ r₁ r₂ : Fin t, r₁ ≠ r₂ → (⟨ci r₁, cp r₁⟩ : EdgeId m) ≠ ⟨ci r₂, cp r₂⟩) :
    (∏ j ∈ Finset.range t, (15 * m - j)) *
      ((goodConfigs m L).filter (fun π => ∀ r : Fin t, π (ci r) (cp r) = cq r)).card ≤
      (goodConfigs m L).card := by
  classical
  suffices h : ∀ j : ℕ, (hj : j ≤ t) →
      (∏ r ∈ Finset.range j, (15 * m - r)) *
        ((goodConfigs m L).filter (fun π => ∀ r : Fin t, r.val < j → π (ci r) (cp r) = cq r)).card ≤
        (goodConfigs m L).card by
    have h' := h t le_rfl
    have heq : (goodConfigs m L).filter (fun π => ∀ r : Fin t, r.val < t → π (ci r) (cp r) = cq r) =
        (goodConfigs m L).filter (fun π => ∀ r : Fin t, π (ci r) (cp r) = cq r) := by
      ext π; simp
    rw [heq] at h'; exact h'
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hkt : k < t := hk
    set Sk := (goodConfigs m L).filter (fun π => ∀ r : Fin t, r.val < k → π (ci r) (cp r) = cq r)
    set Sk1 := (goodConfigs m L).filter (fun π => ∀ r : Fin t, r.val < k + 1 → π (ci r) (cp r) = cq r)
    have hstep : (15 * m - k) * Sk1.card ≤ Sk.card := by
      let ik := ci ⟨k, hkt⟩
      let pk := cp ⟨k, hkt⟩
      let qk := cq ⟨k, hkt⟩
      let prevSlots : Finset (Slot m ik) :=
        (Finset.univ.filter (fun r : Fin t => r.val < k)).biUnion (fun r =>
          if h : ci r = ik then {h ▸ cp r} else ∅)
      have hprev_card : prevSlots.card ≤ k := by
        calc
          prevSlots.card ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin t => r.val < k),
              (if h : ci r = ik then ({h ▸ cp r} : Finset (Slot m ik)) else ∅).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin t => r.val < k), 1 := by
            gcongr; split_ifs <;> simp
          _ = (Finset.univ.filter (fun r : Fin t => r.val < k)).card := by simp
          _ = k := by
            have : (Finset.univ.filter (fun r : Fin t => r.val < k)) =
                (Finset.range k).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hkt⟩) := by
              ext ⟨x, hx⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.mk.injEq]
              exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨_, hy, heq⟩ => heq ▸ hy⟩
            rw [this, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (by simpa using hab)
      let P := Sk1.sigma (fun π =>
        (Finset.univ.filter (fun p' : Slot m ik => ValidPartner π L ik pk p')) \ prevSlots)
      have hP_ge : (15 * m - k) * Sk1.card ≤ P.card := by
        rw [Finset.card_sigma, mul_comm]
        calc
          Sk1.card * (15 * m - k) = ∑ _π ∈ Sk1, (15 * m - k) := by simp
          _ ≤ ∑ π ∈ Sk1, ((Finset.univ.filter (fun p' : Slot m ik => ValidPartner π L ik pk p')) \ prevSlots).card := by
            gcongr with π _
            have h1 := card_validPartner_ge π L ik pk hm
            have h3 := Finset.le_card_sdiff prevSlots
              (Finset.univ.filter (fun p' : Slot m ik => ValidPartner π L ik pk p'))
            omega
      have hP_le : P.card ≤ Sk.card := by
        let Φ : (Σ _ : Config m, Slot m ik) → Config m := fun x => switchCfg x.1 ik pk x.2
        have hmaps : ∀ x ∈ P, Φ x ∈ Sk := by
          intro ⟨π, p'⟩ hx
          rw [Finset.mem_sigma] at hx
          rcases hx with ⟨hπ, hp'⟩
          rw [Finset.mem_sdiff, Finset.mem_filter] at hp'
          have hvp : ValidPartner π L ik pk p' := hp'.1.2
          have hnotprev : p' ∉ prevSlots := hp'.2
          rw [Finset.mem_filter] at hπ
          rcases hπ with ⟨hπgood, hπeq⟩
          rw [Finset.mem_filter]
          constructor
          ·
            rw [goodConfigs, Finset.mem_filter] at hπgood ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rintro ⟨t', ht', ht'L, c, hc⟩
            have hnoshort : ∀ (s : ℕ) (hs : 0 < s), s < L → ¬ ∃ c : Fin s → DirEdge m, IsMCycle π hs c := by
              intro s hs hsL ⟨c', hc'⟩
              exact hπgood.2 ⟨s, hs, le_of_lt hsL, c', hc'⟩
            have hLpos : 0 < L := lt_of_lt_of_le ht' ht'L
            have hav := switchCfg_no_new_short_cycle π L ik pk p' hvp hLpos le_rfl hnoshort ht' ht'L c hc
            refine hπgood.2 ⟨t', ht', ht'L, c, ⟨hc.1, fun r => ?_⟩⟩
            have hstep := hc.2 r
            have h1 : endV (switchCfg π ik pk p') (c r) = endV π (c r) := by
              unfold endV; split_ifs
              · exact dst_switchCfg_other π ik pk p' _ (hav r).1 (hav r).2
              · rfl
            have h2 : startV (switchCfg π ik pk p') (c ⟨(r.val + 1) % t', Nat.mod_lt _ ht'⟩) =
                startV π (c ⟨(r.val + 1) % t', Nat.mod_lt _ ht'⟩) := by
              unfold startV; split_ifs
              · rfl
              · exact dst_switchCfg_other π ik pk p' _ (hav _).1 (hav _).2
            rw [← h1, ← h2]; exact hstep
          ·
            intro r hr
            by_cases hci : ci r = ik
            · have hrne : r ≠ ⟨k, hkt⟩ := fun h => by subst h; exact lt_irrefl k hr
              have hcp_ne_pk : (hci ▸ cp r : Slot m ik) ≠ pk := by
                intro heq
                apply hdist r ⟨k, hkt⟩ hrne
                exact sigma_ext_of_eqRec hci heq
              have hcp_ne_p' : (hci ▸ cp r : Slot m ik) ≠ p' := by
                intro heq
                apply hnotprev
                rw [Finset.mem_biUnion]
                refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, ?_⟩
                simp [hci, heq]
              have heq_orig := hπeq r (Nat.lt_succ_of_lt hr)
              dsimp only [Φ]
              rw [switchCfg_apply_eq π hci pk p' (cp r) hcp_ne_pk hcp_ne_p']
              exact heq_orig
            · dsimp only [Φ]
              rw [switchCfg_apply_ne π ik (ci r) pk p' hci]
              exact hπeq r (Nat.lt_succ_of_lt hr)
        have hinj : Set.InjOn Φ (P : Set (Σ _ : Config m, Slot m ik)) := by
          intro ⟨π₁, p₁⟩ h1 ⟨π₂, p₂⟩ h2 heq
          have h1' := (Finset.mem_sigma.mp h1).1
          have h2' := (Finset.mem_sigma.mp h2).1
          have hq1 : π₁ ik pk = qk := (Finset.mem_filter.mp h1').2 ⟨k, hkt⟩ (Nat.lt_succ_self k)
          have hq2 : π₂ ik pk = qk := (Finset.mem_filter.mp h2').2 ⟨k, hkt⟩ (Nat.lt_succ_self k)
          have heval1 : (switchCfg π₁ ik pk p₁) ik p₁ = qk := by
            rw [switchCfg_apply_p', hq1]
          have heval2 : (switchCfg π₂ ik pk p₂) ik p₂ = qk := by
            rw [switchCfg_apply_p', hq2]
          have hp_eq : p₁ = p₂ := by
            have hval : (switchCfg π₁ ik pk p₁) ik p₁ = (switchCfg π₁ ik pk p₁) ik p₂ := by
              rw [heval1]; simpa [Φ, heq] using heval2.symm
            exact ((switchCfg π₁ ik pk p₁) ik).injective hval
          subst hp_eq
          have hπ_eq : π₁ = π₂ := by
            calc
              π₁ = switchCfg (switchCfg π₁ ik pk p₁) ik pk p₁ := (switchCfg_involutive _ _ _ _).symm
              _ = switchCfg (switchCfg π₂ ik pk p₁) ik pk p₁ := by simpa [Φ] using congrArg (fun σ => switchCfg σ ik pk p₁) heq
              _ = π₂ := switchCfg_involutive _ _ _ _
          subst hπ_eq; rfl
        calc
          P.card = (P.image Φ).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Sk.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      exact hP_ge.trans hP_le
    rw [Finset.prod_range_succ, mul_assoc]
    calc
      (∏ r ∈ Finset.range k, (15 * m - r)) * ((15 * m - k) * Sk1.card)
          ≤ (∏ r ∈ Finset.range k, (15 * m - r)) * Sk.card := Nat.mul_le_mul_left _ hstep
      _ ≤ (goodConfigs m L).card := ih (Nat.le_of_succ_le hk)
def HasExpansion {m : ℕ} (π : Config m) : Prop :=
  ∀ (i : Fin m) (Y : Finset (Other m i)), Y.card ≤ (m - 1) / 2 →
    Y.card ≤ (Finset.univ.filter (fun p : Slot m i => p.1 ∈ Y ∧ (π i p).1 ∉ Y)).card
def HasSparsity {m : ℕ} (π : Config m) (D k : ℕ) : Prop :=
  ∀ (X : Finset (Fin m)), X.card ≤ (D - 5) * k →
    (Finset.univ.filter (fun e : EdgeId m =>
      e.1 ∈ X ∧ e.2.1.1 ∈ X ∧ (π e.1 e.2).1.1 ∈ X)).card < D * k
lemma exists_good_config {m D k : ℕ} (hk : 1 ≤ k) (hD : 10 ≤ D)
    (hm1 : 16 + 64 * 65 ^ (D * k) ≤ m)
    (hm2 : 4 * (37 * (D * k) ^ 3) ^ D < m ^ 5)
    (hm3 : D * k ≤ 8 * m) :
    ∃ π : Config m, ¬ HasShortCycle π (D * k) ∧ HasExpansion π ∧ HasSparsity π D k := by
  classical
  set L := D * k
  set G := goodConfigs m L
  have hGne : G.Nonempty := goodConfigs_nonempty m L hm1
  have hGpos : 0 < G.card := Finset.card_pos.mpr hGne
  have hm_ge : 4 ≤ m := by
    have : 1 ≤ 65 ^ L := Nat.one_le_pow _ _ (by norm_num)
    omega
  set Bad1 := G.filter (fun π => ¬ HasExpansion π)
  have hBad1 : 4 * Bad1.card < G.card := by
    let BadSet (i : Fin m) (Y : Finset (Other m i)) : Finset (Config m) :=
      G.filter (fun π => (Finset.univ.filter (fun p : Slot m i => p.1 ∈ Y ∧ (π i p).1 ∉ Y)).card < Y.card)
    have hBad1_sub : Bad1 ⊆ (Finset.univ : Finset (Fin m)).biUnion (fun i =>
        ((Finset.univ : Finset (Finset (Other m i))).filter (fun Y => 1 ≤ Y.card ∧ Y.card ≤ (m - 1) / 2)).biUnion
          (fun Y => BadSet i Y)) := by
      intro π hπ
      rw [Finset.mem_filter] at hπ
      rcases hπ with ⟨hπG, hnot⟩
      unfold HasExpansion at hnot
      push Not at hnot
      rcases hnot with ⟨i, Y, hYle, hlt⟩
      have hYpos : 1 ≤ Y.card := by omega
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYpos, hYle⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hπG, hlt⟩
    have hBadSet_bound : ∀ (i : Fin m) (Y : Finset (Other m i)),
        1 ≤ Y.card → Y.card ≤ (m - 1) / 2 →
        (BadSet i Y).card * (∏ j ∈ Finset.range (15 * Y.card), (15 * m - j)) ≤
          Nat.choose (16 * Y.card) Y.card *
            (∏ j ∈ Finset.range (15 * Y.card), (16 * Y.card - j)) * G.card := by
      intro i Y hY1 hY2
      set v := Y.card
      set SY : Finset (Slot m i) := Y ×ˢ (Finset.univ : Finset (Fin 16))
      have hSY_card : SY.card = 16 * v := by
        simp [SY, Finset.card_product, v, mul_comm]
      let Sub15 := SY.powersetCard (15 * v)
      have hSub15_card : Sub15.card = Nat.choose (16 * v) v := by
        rw [Finset.card_powersetCard, hSY_card]
        have h1 : 16 * v - 15 * v = v := by omega
        rw [← Nat.choose_symm (by omega : 15 * v ≤ 16 * v), h1]
      let eP (P : {P // P ∈ Sub15}) : Fin (15 * v) ≃ P.1 :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_coe]
          exact (Finset.mem_powersetCard.mp P.2).2)).symm
      have hcov : BadSet i Y ⊆ Sub15.attach.biUnion (fun P =>
          (Finset.univ : Finset (Fin (15 * v) ↪ SY)).biUnion (fun f =>
            G.filter (fun π => ∀ r : Fin (15 * v), π i (eP P r).1 = (f r).1))) := by
        intro π hπ
        rw [Finset.mem_filter] at hπ
        rcases hπ with ⟨hπG, hlt⟩
        let stay := SY.filter (fun p => (π i p).1 ∈ Y)
        let leave := SY.filter (fun p => (π i p).1 ∉ Y)
        have hleave_eq : leave = Finset.univ.filter (fun p : Slot m i => p.1 ∈ Y ∧ (π i p).1 ∉ Y) := by
          ext p; simp [leave, SY]
        have hpart := card_filter_add_not
          (s := SY) (p := fun p => (π i p).1 ∈ Y)
        have hstay_ge : 15 * v ≤ stay.card := by
          have h1 : leave.card < v := by rw [hleave_eq]; exact hlt
          rw [hSY_card] at hpart
          change stay.card + leave.card = 16 * v at hpart
          omega
        obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hstay_ge
        have hPmem : P ∈ Sub15 :=
          Finset.mem_powersetCard.mpr ⟨hPsub.trans (Finset.filter_subset _ _), hPcard⟩
        let f : Fin (15 * v) ↪ SY :=
          ⟨fun r => ⟨π i (eP ⟨P, hPmem⟩ r).1, by
              have hmem : (eP ⟨P, hPmem⟩ r).1 ∈ stay := hPsub (eP ⟨P, hPmem⟩ r).2
              have hYmem : (π i (eP ⟨P, hPmem⟩ r).1).1 ∈ Y := (Finset.mem_filter.mp hmem).2
              exact Finset.mem_product.mpr ⟨hYmem, Finset.mem_univ _⟩⟩,
            fun r₁ r₂ heq => by
              have h1 : π i (eP ⟨P, hPmem⟩ r₁).1 = π i (eP ⟨P, hPmem⟩ r₂).1 :=
                congrArg Subtype.val heq
              exact (eP ⟨P, hPmem⟩).injective (Subtype.ext ((π i).injective h1))⟩
        refine Finset.mem_biUnion.mpr ⟨⟨P, hPmem⟩, Finset.mem_attach _ _, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, ?_⟩
        exact Finset.mem_filter.mpr ⟨hπG, fun r => rfl⟩
      have hcard_le : (BadSet i Y).card * (∏ j ∈ Finset.range (15 * v), (15 * m - j)) ≤
          ∑ P ∈ Sub15.attach, ∑ f : Fin (15 * v) ↪ SY,
            (G.filter (fun π => ∀ r : Fin (15 * v), π i (eP P r).1 = (f r).1)).card *
              (∏ j ∈ Finset.range (15 * v), (15 * m - j)) := by
        have h1 : (BadSet i Y).card ≤ ∑ P ∈ Sub15.attach, ∑ f : Fin (15 * v) ↪ SY,
            (G.filter (fun π => ∀ r : Fin (15 * v), π i (eP P r).1 = (f r).1)).card := by
          calc
            (BadSet i Y).card ≤ _ := Finset.card_le_card hcov
            _ ≤ ∑ P ∈ Sub15.attach,
                  ((Finset.univ : Finset (Fin (15 * v) ↪ SY)).biUnion (fun f =>
                    G.filter (fun π => ∀ r : Fin (15 * v), π i (eP P r).1 = (f r).1))).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ P ∈ Sub15.attach, ∑ f ∈ (Finset.univ : Finset (Fin (15 * v) ↪ SY)),
                  (G.filter (fun π => ∀ r : Fin (15 * v), π i (eP P r).1 = (f r).1)).card := by
                  gcongr; exact Finset.card_biUnion_le
        calc
          (BadSet i Y).card * (∏ j ∈ Finset.range (15 * v), (15 * m - j))
              ≤ (∑ P ∈ Sub15.attach, ∑ f : Fin (15 * v) ↪ SY,
                  (G.filter (fun π => ∀ r : Fin (15 * v), π i (eP P r).1 = (f r).1)).card) *
                (∏ j ∈ Finset.range (15 * v), (15 * m - j)) := Nat.mul_le_mul_right _ h1
          _ = _ := by
                simp only [Finset.sum_mul]
      have hterm : ∀ (P : {P // P ∈ Sub15}) (f : Fin (15 * v) ↪ SY),
          (G.filter (fun π => ∀ r : Fin (15 * v), π i (eP P r).1 = (f r).1)).card *
            (∏ j ∈ Finset.range (15 * v), (15 * m - j)) ≤ G.card := by
        intro P f
        rw [mul_comm]
        apply switching_count_bound hm1 (fun _ => i) (fun r => (eP P r).1) (fun r => (f r).1)
        intro r₁ r₂ hne heq
        have hsub : (eP P r₁).1 = (eP P r₂).1 := by simpa using heq
        exact hne ((eP P).injective (Subtype.ext hsub))
      have hcard_emb : Fintype.card (Fin (15 * v) ↪ SY) =
          ∏ j ∈ Finset.range (15 * v), (16 * v - j) := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hSY_card,
          Nat.descFactorial_eq_prod_range]
      calc
        (BadSet i Y).card * (∏ j ∈ Finset.range (15 * v), (15 * m - j))
            ≤ ∑ P ∈ Sub15.attach, ∑ _f : Fin (15 * v) ↪ SY, G.card :=
              hcard_le.trans (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun f _ => hterm P f)
        _ = Sub15.card * Fintype.card (Fin (15 * v) ↪ SY) * G.card := by
              simp [Finset.card_attach]; ring
        _ = Nat.choose (16 * v) v * (∏ j ∈ Finset.range (15 * v), (16 * v - j)) * G.card := by
              rw [hSub15_card, hcard_emb]
    have hBad1_q : (4 : ℚ) * Bad1.card < G.card := by
      have hm_pos : (0 : ℚ) < m := by positivity
      have hG_pos : (0 : ℚ) < G.card := by exact_mod_cast hGpos
      have hv_bound : ∀ (i : Fin m) (v : ℕ), 1 ≤ v → v ≤ (m - 1) / 2 →
          (((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card ≤
            ((1 : ℚ) / (2 * (m : ℚ) ^ 3)) * G.card := by
        intro i v hv1 hv2
        have hv_pos : (0 : ℚ) < v := by exact_mod_cast (by omega : 0 < v)
        have hprod_pos : (0 : ℚ) < (∏ j ∈ Finset.range (15 * v), (15 * m - j) : ℕ) := by
          have : 0 < ∏ j ∈ Finset.range (15 * v), (15 * m - j) := by
            apply Finset.prod_pos
            intro j hj
            rw [Finset.mem_range] at hj
            omega
          exact_mod_cast this
        have hY_q : ∀ Y ∈ (Finset.univ : Finset (Other m i)).powersetCard v,
            ((BadSet i Y).card : ℚ) ≤
              (Nat.choose (16 * v) v : ℚ) * ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) * G.card := by
          intro Y hY
          have hYv : Y.card = v := (Finset.mem_powersetCard.mp hY).2
          have hraw := hBadSet_bound i Y (hYv ▸ hv1) (hYv ▸ hv2)
          rw [hYv] at hraw
          have hraw_q : ((BadSet i Y).card : ℚ) * (∏ j ∈ Finset.range (15 * v), (15 * m - j) : ℕ) ≤
              (Nat.choose (16 * v) v : ℚ) * (∏ j ∈ Finset.range (15 * v), (16 * v - j) : ℕ) * G.card := by
            exact_mod_cast hraw
          have hratio : ((∏ j ∈ Finset.range (15 * v), (16 * v - j) : ℕ) : ℚ) /
              ((∏ j ∈ Finset.range (15 * v), (15 * m - j) : ℕ) : ℚ) ≤
              ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) := by
            rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
            calc
              ∏ j ∈ Finset.range (15 * v), ((16 * v - j : ℕ) : ℚ) / ((15 * m - j : ℕ) : ℚ)
                  ≤ ∏ _j ∈ Finset.range (15 * v), (16 * (v : ℚ)) / (15 * (m : ℚ)) := by
                    apply Finset.prod_le_prod
                    · intro j _; positivity
                    · intro j hj
                      rw [Finset.mem_range] at hj
                      have hden1 : (0 : ℚ) < ((15 * m - j : ℕ) : ℚ) := by
                        exact_mod_cast (by omega : 0 < 15 * m - j)
                      have hden2 : (0 : ℚ) < 15 * (m : ℚ) := by positivity
                      rw [div_le_div_iff₀ hden1 hden2]
                      have hnat : (16 * v - j) * (15 * m) ≤ 16 * v * (15 * m - j) := by
                        have hle1 : j ≤ 16 * v := by omega
                        have hle2 : j ≤ 15 * m := by omega
                        have hle3 : 16 * v ≤ 15 * m := by omega
                        zify [hle1, hle2]
                        nlinarith
                      exact_mod_cast hnat
              _ = ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) := by
                    rw [Finset.prod_const, Finset.card_range]
          have hdiv := (le_div_iff₀ hprod_pos).mpr hraw_q
          calc
            ((BadSet i Y).card : ℚ)
                ≤ (Nat.choose (16 * v) v : ℚ) * ((∏ j ∈ Finset.range (15 * v), (16 * v - j) : ℕ) : ℚ) *
                    G.card / ((∏ j ∈ Finset.range (15 * v), (15 * m - j) : ℕ) : ℚ) := hdiv
            _ = (Nat.choose (16 * v) v : ℚ) *
                  (((∏ j ∈ Finset.range (15 * v), (16 * v - j) : ℕ) : ℚ) /
                    ((∏ j ∈ Finset.range (15 * v), (15 * m - j) : ℕ) : ℚ)) * G.card := by ring
            _ ≤ (Nat.choose (16 * v) v : ℚ) * ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) * G.card := by
                  gcongr
        have hsum_Y : ((((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card : ℚ) ≤
            (Nat.choose (m - 1) v : ℚ) * (Nat.choose (16 * v) v : ℚ) *
              ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) * G.card := by
          have h1 : (((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card ≤
              ∑ Y ∈ (Finset.univ : Finset (Other m i)).powersetCard v, (BadSet i Y).card :=
            Finset.card_biUnion_le
          have hcard_other : (Finset.univ : Finset (Other m i)).card = m - 1 := by
            simp [Other, Fintype.card_subtype_compl]
          calc
            ((((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card : ℚ)
                ≤ ∑ Y ∈ (Finset.univ : Finset (Other m i)).powersetCard v, ((BadSet i Y).card : ℚ) := by
                  exact_mod_cast h1
            _ ≤ ∑ _Y ∈ (Finset.univ : Finset (Other m i)).powersetCard v,
                  (Nat.choose (16 * v) v : ℚ) * ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) * G.card :=
                  Finset.sum_le_sum hY_q
            _ = (Nat.choose (m - 1) v : ℚ) * (Nat.choose (16 * v) v : ℚ) *
                  ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) * G.card := by
                  rw [Finset.sum_const, Finset.card_powersetCard, hcard_other, nsmul_eq_mul]
                  ring
        have hch1 : (Nat.choose (m - 1) v : ℚ) ≤ (3 * (m : ℚ) / (v : ℚ)) ^ v := by
          rw [div_pow, le_div_iff₀ (pow_pos hv_pos v)]
          have hnat : Nat.choose (m - 1) v * v ^ v ≤ 3 ^ v * m ^ v := by
            calc
              Nat.choose (m - 1) v * v ^ v ≤ 3 ^ v * (m - 1) ^ v := choose_mul_pow_le_three_pow _ _
              _ ≤ 3 ^ v * m ^ v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le m 1) v)
          have hq : (Nat.choose (m - 1) v : ℚ) * (v : ℚ) ^ v ≤ (3 : ℚ) ^ v * (m : ℚ) ^ v := by
            exact_mod_cast hnat
          simpa [mul_pow] using hq
        have hch2 : (Nat.choose (16 * v) v : ℚ) ≤ (48 : ℚ) ^ v := by
          have hnat : Nat.choose (16 * v) v * v ^ v ≤ 3 ^ v * (16 * v) ^ v :=
            choose_mul_pow_le_three_pow _ _
          have hq : (Nat.choose (16 * v) v : ℚ) * (v : ℚ) ^ v ≤ (48 : ℚ) ^ v * (v : ℚ) ^ v := by
            have : (3 : ℚ) ^ v * (16 * (v : ℚ)) ^ v = (48 : ℚ) ^ v * (v : ℚ) ^ v := by
              rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
            rw [← this]; exact_mod_cast hnat
          exact le_of_mul_le_mul_right hq (pow_pos hv_pos v)
        have h1615 : ((16 : ℚ) / 15) ^ 15 ≤ 3 := by norm_num
        have hvm_half : (v : ℚ) / (m : ℚ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℚ) < 2)]
          have : 2 * v ≤ m := by omega
          exact_mod_cast (by linarith : v * 2 ≤ 1 * m)
        have hcoef : (Nat.choose (m - 1) v : ℚ) * (Nat.choose (16 * v) v : ℚ) *
            ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) ≤ (1 / 2 : ℚ) ^ v * ((v : ℚ) / (m : ℚ)) ^ (4 * v) := by
          have hsplit : ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) =
              (((16 : ℚ) / 15) ^ 15) ^ v * ((v : ℚ) / (m : ℚ)) ^ (15 * v) := by
            rw [show (16 * (v : ℚ)) / (15 * (m : ℚ)) = ((16 : ℚ) / 15) * ((v : ℚ) / (m : ℚ)) by ring,
              mul_pow, pow_mul]
          rw [hsplit]
          calc
            (Nat.choose (m - 1) v : ℚ) * (Nat.choose (16 * v) v : ℚ) *
                ((((16 : ℚ) / 15) ^ 15) ^ v * ((v : ℚ) / (m : ℚ)) ^ (15 * v))
                ≤ (3 * (m : ℚ) / (v : ℚ)) ^ v * (48 : ℚ) ^ v * (3 ^ v * ((v : ℚ) / (m : ℚ)) ^ (15 * v)) := by
                  gcongr
            _ = (432 : ℚ) ^ v * (((m : ℚ) / (v : ℚ)) ^ v * ((v : ℚ) / (m : ℚ)) ^ (15 * v)) := by
                  have : (3 * (m : ℚ) / (v : ℚ)) ^ v = (3 : ℚ) ^ v * ((m : ℚ) / (v : ℚ)) ^ v := by
                    rw [← mul_pow]; congr 1; ring
                  rw [this]
                  have h432 : (3 : ℚ) ^ v * (48 : ℚ) ^ v * (3 : ℚ) ^ v = (432 : ℚ) ^ v := by
                    rw [← mul_pow, ← mul_pow]; norm_num
                  calc
                    (3 : ℚ) ^ v * ((m : ℚ) / (v : ℚ)) ^ v * (48 : ℚ) ^ v * ((3 : ℚ) ^ v * ((v : ℚ) / (m : ℚ)) ^ (15 * v))
                        = ((3 : ℚ) ^ v * (48 : ℚ) ^ v * (3 : ℚ) ^ v) * (((m : ℚ) / (v : ℚ)) ^ v * ((v : ℚ) / (m : ℚ)) ^ (15 * v)) := by ring
                    _ = (432 : ℚ) ^ v * (((m : ℚ) / (v : ℚ)) ^ v * ((v : ℚ) / (m : ℚ)) ^ (15 * v)) := by rw [h432]
            _ = (432 : ℚ) ^ v * ((v : ℚ) / (m : ℚ)) ^ (14 * v) := by
                  congr 1
                  have h15 : 15 * v = v + 14 * v := by ring
                  rw [h15, pow_add, ← mul_assoc, ← mul_pow]
                  have : (m : ℚ) / (v : ℚ) * ((v : ℚ) / (m : ℚ)) = 1 := by field_simp
                  rw [this, one_pow, one_mul]
            _ = (432 : ℚ) ^ v * (((v : ℚ) / (m : ℚ)) ^ 10) ^ v * ((v : ℚ) / (m : ℚ)) ^ (4 * v) := by
                  have h14 : 14 * v = 10 * v + 4 * v := by ring
                  rw [h14, pow_add, pow_mul, mul_assoc]
            _ ≤ (432 : ℚ) ^ v * ((1 / 2 : ℚ) ^ 10) ^ v * ((v : ℚ) / (m : ℚ)) ^ (4 * v) := by
                  gcongr
            _ ≤ (1 / 2 : ℚ) ^ v * ((v : ℚ) / (m : ℚ)) ^ (4 * v) := by
                  rw [← mul_pow]
                  gcongr
                  norm_num
        have hvm4 : ((v : ℚ) / (m : ℚ)) ^ (4 * v) ≤ 1 / (m : ℚ) ^ 3 := by
          by_cases hv_one : v = 1
          · subst hv_one
            simp only [Nat.cast_one, mul_one, one_div, inv_pow]
            rw [inv_le_inv₀ (pow_pos hm_pos 4) (pow_pos hm_pos 3)]
            exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
          · have hv_ge2 : 2 ≤ v := by omega
            by_cases hsq : v * v ≤ m
            · have hq : ((v : ℚ) / (m : ℚ)) ^ 2 ≤ 1 / (m : ℚ) := by
                rw [div_pow, div_le_div_iff₀ (pow_pos hm_pos 2) hm_pos]
                have : (v : ℚ) ^ 2 * m ≤ 1 * (m : ℚ) ^ 2 := by
                  have : (v : ℚ) ^ 2 ≤ m := by
                    have : v ^ 2 ≤ m := by simpa [sq] using hsq
                    exact_mod_cast this
                  nlinarith
                exact this
              have h1 : ((v : ℚ) / (m : ℚ)) ^ (4 * v) ≤ (1 / (m : ℚ)) ^ (2 * v) := by
                rw [show 4 * v = 2 * (2 * v) by ring, pow_mul]
                exact pow_le_pow_left₀ (by positivity) hq (2 * v)
              calc
                ((v : ℚ) / (m : ℚ)) ^ (4 * v) ≤ (1 / (m : ℚ)) ^ (2 * v) := h1
                _ = 1 / (m : ℚ) ^ (2 * v) := by rw [one_div_pow]
                _ ≤ 1 / (m : ℚ) ^ 3 := by
                      rw [one_div_le_one_div (pow_pos hm_pos _) (pow_pos hm_pos _)]
                      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by omega)
            · push Not at hsq
              have hm3_le : m ^ 3 ≤ 16 ^ v := by
                have h1 : m ^ 3 ≤ (v ^ 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
                have h2 : (v ^ 2) ^ 3 = (v ^ 3) ^ 2 := by ring
                have h3 : (v ^ 3) ^ 2 ≤ (4 ^ v) ^ 2 := Nat.pow_le_pow_left (cube_le_four_pow v) 2
                have h4 : (4 ^ v) ^ 2 = 16 ^ v := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
                omega
              calc
                ((v : ℚ) / (m : ℚ)) ^ (4 * v) ≤ (1 / 2 : ℚ) ^ (4 * v) :=
                  pow_le_pow_left₀ (by positivity) hvm_half (4 * v)
                _ = 1 / (16 : ℚ) ^ v := by
                      rw [one_div_pow, pow_mul]; norm_num
                _ ≤ 1 / (m : ℚ) ^ 3 := by
                      rw [one_div_le_one_div (by positivity) (pow_pos hm_pos 3)]
                      exact_mod_cast hm3_le
        have hhalf_v : (1 / 2 : ℚ) ^ v ≤ 1 / 2 := by
          calc
            (1 / 2 : ℚ) ^ v ≤ (1 / 2 : ℚ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hv1
            _ = 1 / 2 := pow_one _
        calc
          ((((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card : ℚ)
              ≤ (Nat.choose (m - 1) v : ℚ) * (Nat.choose (16 * v) v : ℚ) *
                  ((16 * (v : ℚ)) / (15 * (m : ℚ))) ^ (15 * v) * G.card := hsum_Y
          _ ≤ (1 / 2 : ℚ) ^ v * ((v : ℚ) / (m : ℚ)) ^ (4 * v) * G.card := by gcongr
          _ ≤ (1 / 2 : ℚ) * (1 / (m : ℚ) ^ 3) * G.card := by gcongr
          _ = (1 / (2 * (m : ℚ) ^ 3)) * G.card := by ring
      have hBad1_cov : Bad1 ⊆ (Finset.univ : Finset (Fin m)).biUnion (fun i =>
          (Finset.Icc 1 ((m - 1) / 2)).biUnion (fun v =>
            ((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i))) := by
        intro π hπ
        have h := hBad1_sub hπ
        rcases Finset.mem_biUnion.mp h with ⟨i, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨Y, hY, h2⟩
        rw [Finset.mem_filter] at hY
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨Y.card, Finset.mem_Icc.mpr ⟨hY.2.1, hY.2.2⟩, ?_⟩
        exact Finset.mem_biUnion.mpr ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, h2⟩
      have hBad1_le_sum : (Bad1.card : ℚ) ≤
          ∑ i : Fin m, ∑ v ∈ Finset.Icc 1 ((m - 1) / 2),
            ((((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card : ℚ) := by
        have h1 : Bad1.card ≤ ∑ i : Fin m, ∑ v ∈ Finset.Icc 1 ((m - 1) / 2),
            (((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card := by
          calc
            Bad1.card ≤ _ := Finset.card_le_card hBad1_cov
            _ ≤ ∑ i : Fin m, ((Finset.Icc 1 ((m - 1) / 2)).biUnion (fun v =>
                  ((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i))).card :=
                Finset.card_biUnion_le
            _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
        exact_mod_cast h1
      have hIcc_card : ((Finset.Icc 1 ((m - 1) / 2)).card : ℚ) ≤ (m : ℚ) := by
        have : (Finset.Icc 1 ((m - 1) / 2)).card ≤ m := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast this
      calc
        (4 : ℚ) * Bad1.card
            ≤ 4 * ∑ i : Fin m, ∑ v ∈ Finset.Icc 1 ((m - 1) / 2),
                ((((Finset.univ : Finset (Other m i)).powersetCard v).biUnion (BadSet i)).card : ℚ) := by
              gcongr
        _ ≤ 4 * ∑ _i : Fin m, ∑ _v ∈ Finset.Icc 1 ((m - 1) / 2),
                ((1 : ℚ) / (2 * (m : ℚ) ^ 3)) * G.card := by
              gcongr with i _ v hv
              rw [Finset.mem_Icc] at hv
              exact hv_bound i v hv.1 hv.2
        _ = 4 * (m : ℚ) * ((Finset.Icc 1 ((m - 1) / 2)).card : ℚ) *
              ((1 : ℚ) / (2 * (m : ℚ) ^ 3)) * G.card := by
              simp [Finset.sum_const]; ring
        _ ≤ 4 * (m : ℚ) * (m : ℚ) * ((1 : ℚ) / (2 * (m : ℚ) ^ 3)) * G.card := by
              gcongr
        _ = (2 / (m : ℚ)) * G.card := by field_simp; ring
        _ < 1 * G.card := by
              gcongr
              rw [div_lt_one hm_pos]
              exact_mod_cast (by omega : 2 < m)
        _ = G.card := one_mul _
    exact_mod_cast hBad1_q
  set Bad2 := G.filter (fun π => ¬ HasSparsity π D k)
  have hBad2 : 4 * Bad2.card < G.card := by
    have hx_le_m : (D - 5) * k ≤ m := by
      have h1 : (D - 5) * k ≤ L := Nat.mul_le_mul_right k (Nat.sub_le D 5)
      have h2 : L ≤ 65 ^ L := (Nat.lt_pow_self (by norm_num : 1 < 65)).le
      omega
    let Xs := (Finset.univ : Finset (Fin m)).powersetCard ((D - 5) * k)
    let Cand (X : Finset (Fin m)) :=
      (e : {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X}) × {q : Slot m e.1.1 // q.1.1 ∈ X}
    have hCand_card : ∀ X : Finset (Fin m), X.card = (D - 5) * k →
        Fintype.card (Cand X) ≤ 256 * (D * k) ^ 3 := by
      intro X hX
      rw [Fintype.card_sigma]
      have hfib : ∀ e : {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X},
          Fintype.card {q : Slot m e.1.1 // q.1.1 ∈ X} ≤ 16 * X.card := by
        intro e
        let f : {q : Slot m e.1.1 // q.1.1 ∈ X} → X × Fin 16 :=
          fun q => (⟨q.1.1.1, q.2⟩, q.1.2)
        have hf : Function.Injective f := by
          intro a b hab
          simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hab
          exact Subtype.ext (Prod.ext (Subtype.ext hab.1) hab.2)
        calc
          Fintype.card {q : Slot m e.1.1 // q.1.1 ∈ X} ≤ Fintype.card (X × Fin 16) :=
            Fintype.card_le_of_injective f hf
          _ = 16 * X.card := by simp [Fintype.card_coe, mul_comm]
      have hbase : Fintype.card {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X} ≤ 16 * X.card * X.card := by
        let f : {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X} → X × X × Fin 16 :=
          fun e => (⟨e.1.1, e.2.1⟩, ⟨e.1.2.1.1, e.2.2⟩, e.1.2.2)
        have hf : Function.Injective f := by
          intro a b hab
          simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hab
          rcases a with ⟨⟨i1, ⟨⟨j1, hj1⟩, ℓ1⟩⟩, ha⟩
          rcases b with ⟨⟨i2, ⟨⟨j2, hj2⟩, ℓ2⟩⟩, hb⟩
          dsimp only at hab
          rcases hab with ⟨rfl, rfl, rfl⟩
          rfl
        calc
          Fintype.card {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X} ≤ Fintype.card (X × X × Fin 16) :=
            Fintype.card_le_of_injective f hf
          _ = 16 * X.card * X.card := by simp [Fintype.card_coe]; ring
      calc
        ∑ e : {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X}, Fintype.card {q : Slot m e.1.1 // q.1.1 ∈ X}
            ≤ ∑ _e : {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X}, (16 * X.card) :=
              Finset.sum_le_sum fun e _ => hfib e
        _ = Fintype.card {e : EdgeId m // e.1 ∈ X ∧ e.2.1.1 ∈ X} * (16 * X.card) := by simp
        _ ≤ (16 * X.card * X.card) * (16 * X.card) := Nat.mul_le_mul_right _ hbase
        _ = 256 * X.card ^ 3 := by ring
        _ ≤ 256 * (D * k) ^ 3 := by
              rw [hX]
              apply Nat.mul_le_mul_left
              apply Nat.pow_le_pow_left
              exact Nat.mul_le_mul_right k (Nat.sub_le D 5)
    have hBad2_cov : Bad2 ⊆ Xs.biUnion (fun X =>
        (Finset.univ.filter (fun tup : Fin L → Cand X =>
          Function.Injective (fun r => (tup r).1.1))).biUnion (fun tup =>
          G.filter (fun π => ∀ r : Fin L, π (tup r).1.1.1 (tup r).1.1.2 = (tup r).2.1))) := by
      intro π hπ
      rw [Finset.mem_filter] at hπ
      rcases hπ with ⟨hπG, hnot⟩
      unfold HasSparsity at hnot
      push Not at hnot
      rcases hnot with ⟨X0, hX0le, hge⟩
      obtain ⟨X, hX0X, hXcard⟩ : ∃ X : Finset (Fin m), X0 ⊆ X ∧ X.card = (D - 5) * k := by
        obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq
          (s := (Finset.univ : Finset (Fin m)) \ X0) (n := (D - 5) * k - X0.card) (by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            omega)
        refine ⟨X0 ∪ Y, Finset.subset_union_left, ?_⟩
        rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hYsub), hYcard]
        omega
      let Eset := Finset.univ.filter (fun e : EdgeId m => e.1 ∈ X ∧ e.2.1.1 ∈ X ∧ (π e.1 e.2).1.1 ∈ X)
      have hEge : L ≤ Eset.card := by
        calc
          L ≤ (Finset.univ.filter (fun e : EdgeId m => e.1 ∈ X0 ∧ e.2.1.1 ∈ X0 ∧ (π e.1 e.2).1.1 ∈ X0)).card := hge
          _ ≤ Eset.card := by
                apply Finset.card_le_card
                intro e he
                simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                exact ⟨hX0X he.1, hX0X he.2.1, hX0X he.2.2⟩
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hEge
      let eP : Fin L ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hPcard)).symm
      let tup : Fin L → Cand X := fun r =>
        let er := eP r
        have hmem := Finset.mem_filter.mp (hPsub er.2)
        ⟨⟨er.1, hmem.2.1, hmem.2.2.1⟩, ⟨π er.1.1 er.1.2, hmem.2.2.2⟩⟩
      refine Finset.mem_biUnion.mpr ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXcard⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨tup, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro r₁ r₂ heq
        exact eP.injective (Subtype.ext heq)
      · exact Finset.mem_filter.mpr ⟨hπG, fun r => rfl⟩
    have hprod_ge : (7 * m) ^ L ≤ ∏ j ∈ Finset.range L, (15 * m - j) := by
      calc
        (7 * m) ^ L = ∏ _j ∈ Finset.range L, (7 * m) := by rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range L, (15 * m - j) := by
              apply Finset.prod_le_prod'
              intro j hj
              rw [Finset.mem_range] at hj
              omega
    have hterm2 : ∀ (X : Finset (Fin m)) (tup : Fin L → Cand X),
        Function.Injective (fun r => (tup r).1.1) →
        (7 * m) ^ L * (G.filter (fun π => ∀ r : Fin L, π (tup r).1.1.1 (tup r).1.1.2 = (tup r).2.1)).card ≤
          G.card := by
      intro X tup hinj
      calc
        (7 * m) ^ L * (G.filter (fun π => ∀ r : Fin L, π (tup r).1.1.1 (tup r).1.1.2 = (tup r).2.1)).card
            ≤ (∏ j ∈ Finset.range L, (15 * m - j)) *
                (G.filter (fun π => ∀ r : Fin L, π (tup r).1.1.1 (tup r).1.1.2 = (tup r).2.1)).card :=
              Nat.mul_le_mul_right _ hprod_ge
        _ ≤ G.card :=
              switching_count_bound hm1 (fun r => (tup r).1.1.1) (fun r => (tup r).1.1.2)
                (fun r => (tup r).2.1) (fun r₁ r₂ hne heq => hne (hinj heq))
    have hBad2_nat : (7 * m) ^ L * Bad2.card ≤
        m ^ ((D - 5) * k) * (256 * (D * k) ^ 3) ^ L * G.card := by
      have hXs_card : Xs.card ≤ m ^ ((D - 5) * k) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        calc
          m.choose ((D - 5) * k)
              ≤ m.choose ((D - 5) * k) * ((D - 5) * k).factorial :=
                Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ = m.descFactorial ((D - 5) * k) := by
                rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          _ ≤ m ^ ((D - 5) * k) := Nat.descFactorial_le_pow m _
      have hsum_le : (7 * m) ^ L * Bad2.card ≤
          ∑ X ∈ Xs, ∑ _tup ∈ Finset.univ.filter (fun tup : Fin L → Cand X =>
            Function.Injective (fun r => (tup r).1.1)), G.card := by
        have h1 : Bad2.card ≤ ∑ X ∈ Xs, ∑ tup ∈ Finset.univ.filter (fun tup : Fin L → Cand X =>
            Function.Injective (fun r => (tup r).1.1)),
            (G.filter (fun π => ∀ r : Fin L, π (tup r).1.1.1 (tup r).1.1.2 = (tup r).2.1)).card := by
          calc
            Bad2.card ≤ _ := Finset.card_le_card hBad2_cov
            _ ≤ ∑ X ∈ Xs, ((Finset.univ.filter (fun tup : Fin L → Cand X =>
                  Function.Injective (fun r => (tup r).1.1))).biUnion _).card := Finset.card_biUnion_le
            _ ≤ _ := Finset.sum_le_sum fun X _ => Finset.card_biUnion_le
        calc
          (7 * m) ^ L * Bad2.card
              ≤ (7 * m) ^ L * ∑ X ∈ Xs, ∑ tup ∈ Finset.univ.filter (fun tup : Fin L → Cand X =>
                  Function.Injective (fun r => (tup r).1.1)),
                  (G.filter (fun π => ∀ r : Fin L, π (tup r).1.1.1 (tup r).1.1.2 = (tup r).2.1)).card :=
                Nat.mul_le_mul_left _ h1
          _ = ∑ X ∈ Xs, ∑ tup ∈ Finset.univ.filter (fun tup : Fin L → Cand X =>
                Function.Injective (fun r => (tup r).1.1)),
                (7 * m) ^ L * (G.filter (fun π => ∀ r : Fin L, π (tup r).1.1.1 (tup r).1.1.2 = (tup r).2.1)).card := by
                simp only [Finset.mul_sum]
          _ ≤ _ := Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun tup htup =>
                hterm2 X tup (Finset.mem_filter.mp htup).2
      calc
        (7 * m) ^ L * Bad2.card
            ≤ ∑ X ∈ Xs, (Finset.univ.filter (fun tup : Fin L → Cand X =>
                Function.Injective (fun r => (tup r).1.1))).card * G.card := by
              simpa [Finset.sum_const, smul_eq_mul] using hsum_le
        _ ≤ ∑ _X ∈ Xs, (256 * (D * k) ^ 3) ^ L * G.card := by
              apply Finset.sum_le_sum
              intro X hX
              have hXcard : X.card = (D - 5) * k := (Finset.mem_powersetCard.mp hX).2
              apply Nat.mul_le_mul_right
              calc
                (Finset.univ.filter (fun tup : Fin L → Cand X =>
                    Function.Injective (fun r => (tup r).1.1))).card
                    ≤ (Finset.univ : Finset (Fin L → Cand X)).card := Finset.card_filter_le _ _
                _ = (Fintype.card (Cand X)) ^ L := by simp
                _ ≤ (256 * (D * k) ^ 3) ^ L := Nat.pow_le_pow_left (hCand_card X hXcard) L
        _ = Xs.card * (256 * (D * k) ^ 3) ^ L * G.card := by
              simp [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ m ^ ((D - 5) * k) * (256 * (D * k) ^ 3) ^ L * G.card := by
              gcongr
    have hL_eq : L = (D - 5) * k + 5 * k := by
      dsimp only [L]
      have : D = (D - 5) + 5 := by omega
      conv_lhs => rw [this, add_mul]
    have hpow_strict : 4 * (37 * (D * k) ^ 3) ^ L < m ^ (5 * k) := by
      have h1 : (4 * (37 * (D * k) ^ 3) ^ D) ^ k < (m ^ 5) ^ k :=
        Nat.pow_lt_pow_left hm2 (by omega)
      rw [mul_pow, ← pow_mul, ← pow_mul] at h1
      have h4 : 4 ≤ 4 ^ k := by
        calc
          4 = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have h2 : 4 * (37 * (D * k) ^ 3) ^ L ≤ 4 ^ k * (37 * (D * k) ^ 3) ^ (D * k) :=
        Nat.mul_le_mul_right _ h4
      exact lt_of_le_of_lt h2 h1
    have hfinal2 : 7 ^ L * m ^ ((D - 5) * k) * (m ^ (5 * k) * (4 * Bad2.card)) <
        7 ^ L * m ^ ((D - 5) * k) * (m ^ (5 * k) * G.card) := by
      have h256 : 256 * (D * k) ^ 3 ≤ 7 * (37 * (D * k) ^ 3) := by omega
      have hlhs : 7 ^ L * m ^ ((D - 5) * k) * (m ^ (5 * k) * (4 * Bad2.card)) =
          4 * ((7 * m) ^ L * Bad2.card) := by
        rw [mul_pow, hL_eq, pow_add]; ring
      rw [hlhs]
      calc
        4 * ((7 * m) ^ L * Bad2.card)
            ≤ 4 * (m ^ ((D - 5) * k) * (256 * (D * k) ^ 3) ^ L * G.card) :=
              Nat.mul_le_mul_left 4 hBad2_nat
        _ ≤ 4 * (m ^ ((D - 5) * k) * (7 * (37 * (D * k) ^ 3)) ^ L * G.card) := by
              gcongr
        _ = 7 ^ L * m ^ ((D - 5) * k) * (4 * (37 * (D * k) ^ 3) ^ L) * G.card := by
              rw [mul_pow]; ring
        _ < 7 ^ L * m ^ ((D - 5) * k) * m ^ (5 * k) * G.card := by
              have hpos_pref : 0 < 7 ^ L * m ^ ((D - 5) * k) := by positivity
              exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpow_strict hpos_pref) hGpos
        _ = 7 ^ L * m ^ ((D - 5) * k) * (m ^ (5 * k) * G.card) := by ring
    have hpos_all : 0 < 7 ^ L * m ^ ((D - 5) * k) * m ^ (5 * k) := by positivity
    have hlt_mul : (7 ^ L * m ^ ((D - 5) * k) * m ^ (5 * k)) * (4 * Bad2.card) <
        (7 ^ L * m ^ ((D - 5) * k) * m ^ (5 * k)) * G.card := by
      simpa [mul_assoc] using hfinal2
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hlt_union : (Bad1 ∪ Bad2).card < G.card := by
    have h1 := Finset.card_union_le Bad1 Bad2
    omega
  have hsdiff : (G \ (Bad1 ∪ Bad2)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : G ⊆ Bad1 ∪ Bad2 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨π, hπ⟩ := hsdiff
  rw [Finset.mem_sdiff, Finset.mem_union] at hπ
  rcases hπ with ⟨hπG, hnotBad⟩
  push Not at hnotBad
  have hnoCyc : ¬ HasShortCycle π L := (Finset.mem_filter.mp hπG).2
  have hexp : HasExpansion π := by
    by_contra h; exact hnotBad.1 (Finset.mem_filter.mpr ⟨hπG, h⟩)
  have hsp : HasSparsity π D k := by
    by_contra h; exact hnotBad.2 (Finset.mem_filter.mpr ⟨hπG, h⟩)
  exact ⟨π, hnoCyc, hexp, hsp⟩
lemma exists_distant_M {m L k : ℕ} (π : Config m)
    (hm : 2 * (k + 1) * (2 * m + 65 ^ L) < m * (m - 1)) :
    ∃ M : Finset (Pair m), M.card = k + 1 ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v →
        u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2) ∧
      (∀ u ∈ M, ∀ v ∈ M, u ≠ v → v ∉ mBall π u L) := by
  classical
  suffices h : ∀ t : ℕ, t ≤ k + 1 →
      ∃ M : Finset (Pair m), M.card = t ∧
        (∀ u ∈ M, ∀ v ∈ M, u ≠ v →
          u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2) ∧
        (∀ u ∈ M, ∀ v ∈ M, u ≠ v → v ∉ mBall π u L) by
    exact h (k + 1) le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    intro hr
    obtain ⟨M, hMcard, hMdisj, hMdist⟩ := ih (Nat.le_of_succ_le hr)
    have hball_symm : ∀ u v : Pair m, v ∈ mBall π u L → u ∈ mBall π v L := by
      have hwalk_of_ball : ∀ n (u v : Pair m), v ∈ mBall π u n → ∃ d ≤ n, ∃ w : Fin d → DirEdge m, IsMWalk π u v w := by
        intro n
        induction n with
        | zero =>
          intro u v hv
          simp only [mBall, Finset.mem_singleton] at hv
          subst hv
          exact ⟨0, le_rfl, Fin.elim0, Or.inl ⟨rfl, rfl⟩⟩
        | succ n' ih' =>
          intro u v hv
          rw [mBall, Finset.mem_union] at hv
          rcases hv with hv | hv
          · obtain ⟨d, hd, w, hw⟩ := ih' u v hv
            exact ⟨d, Nat.le_succ_of_le hd, w, hw⟩
          · rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hvx⟩
            obtain ⟨d, hd, w, hw⟩ := ih' u x hx
            have hedge : ∃ de : DirEdge m, startV π de = x ∧ endV π de = v := by
              unfold mNeighbors at hvx
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hvx
              rcases hvx with ((⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩) | ⟨ℓ, rfl⟩) | ⟨ℓ, rfl⟩
              · refine ⟨(⟨x.1.1, (⟨x.1.2, (ne_of_lt x.2).symm⟩, ℓ)⟩, true), ?_, rfl⟩
                simp [startV, src, mkPair, x.2]
              · refine ⟨(⟨x.1.2, (⟨x.1.1, ne_of_lt x.2⟩, ℓ)⟩, true), ?_, rfl⟩
                simp [startV, src, mkPair, not_lt.mpr (le_of_lt x.2)]
              · refine ⟨(⟨x.1.1, (π x.1.1).symm (⟨x.1.2, (ne_of_lt x.2).symm⟩, ℓ)⟩, false), ?_, rfl⟩
                simp [startV, dst, Equiv.apply_symm_apply, mkPair, x.2]
              · refine ⟨(⟨x.1.2, (π x.1.2).symm (⟨x.1.1, ne_of_lt x.2⟩, ℓ)⟩, false), ?_, rfl⟩
                simp [startV, dst, Equiv.apply_symm_apply, mkPair, not_lt.mpr (le_of_lt x.2)]
            obtain ⟨de, hde_s, hde_e⟩ := hedge
            let w' : Fin (d + 1) → DirEdge m := fun j =>
              if hj : j.val < d then w ⟨j.val, hj⟩ else de
            refine ⟨d + 1, Nat.succ_le_succ hd, w', Or.inr ⟨Nat.succ_pos d, ?_, ?_, ?_⟩⟩
            · rcases hw with ⟨rfl, rfl⟩ | ⟨hd0, hst, _, _⟩
              · simp [w', hde_s]
              · simp [w', hd0, hst]
            · simp [w', hde_e]
            · intro j hj
              rcases hw with ⟨rfl, rfl⟩ | ⟨hd0, _, hen, hsp⟩
              · omega
              · by_cases hjd : j + 1 < d
                · simp [w', Nat.lt_of_succ_lt hjd, hjd, hsp j hjd]
                · have hj_eq : j = d - 1 := by omega
                  have h1 : j < d := by omega
                  dsimp only [w']
                  rw [dif_pos h1, dif_neg hjd]
                  have hfin : (⟨j, h1⟩ : Fin d) = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := Fin.ext hj_eq
                  rw [hfin, hen, hde_s]
      intro u v hv
      obtain ⟨d, hd, w, hw⟩ := hwalk_of_ball L u v hv
      let wrev : Fin d → DirEdge m := fun j => revDir (w ⟨d - 1 - j.val, by omega⟩)
      have hwrev : IsMWalk π v u wrev := by
        rcases hw with ⟨rfl, rfl⟩ | ⟨hd0, hst, hen, hsp⟩
        · left; exact ⟨rfl, rfl⟩
        · right
          refine ⟨hd0, ?_, ?_, ?_⟩
          · simp [wrev, startV_rev, hen]
          · simp [wrev, endV_rev, hst]
          · intro j hj
            simp only [wrev, endV_rev, startV_rev]
            have h1 : d - 1 - (j + 1) + 1 = d - 1 - j := by omega
            have hsp' := hsp (d - 1 - (j + 1)) (by omega)
            simpa [h1] using hsp'.symm
      exact mBall_mono π v hd (mem_mBall_of_mWalk π hwrev)
    let touch (u : Pair m) : Finset (Pair m) :=
      Finset.univ.filter (fun v : Pair m =>
        v.1.1 = u.1.1 ∨ v.1.1 = u.1.2 ∨ v.1.2 = u.1.1 ∨ v.1.2 = u.1.2)
    have htouch_card : ∀ u : Pair m, (touch u).card ≤ 2 * m := by
      intro u
      have hsub : touch u ⊆
          (Finset.univ.filter (fun v : Pair m => v.1.1 = u.1.1 ∨ v.1.2 = u.1.1)) ∪
          (Finset.univ.filter (fun v : Pair m => v.1.1 = u.1.2 ∨ v.1.2 = u.1.2)) := by
        intro v hv
        simp only [touch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        tauto
      have hsingle : ∀ a : Fin m, (Finset.univ.filter (fun v : Pair m => v.1.1 = a ∨ v.1.2 = a)).card ≤ m := by
        intro a
        let f : {v : Pair m // v.1.1 = a ∨ v.1.2 = a} → Fin m := fun v =>
          if v.1.1.1 = a then v.1.1.2 else v.1.1.1
        have hf : Function.Injective f := by
          intro x y hxy
          dsimp only [f] at hxy
          rcases x with ⟨⟨⟨x1, x2⟩, hx⟩, hxa⟩
          rcases y with ⟨⟨⟨y1, y2⟩, hy⟩, hya⟩
          dsimp only at hxy hxa hya
          by_cases h1 : x1 = a <;> by_cases h2 : y1 = a <;> simp only [h1, h2, ↓reduceIte] at hxy
          · subst h1; subst h2; subst hxy; rfl
          · have hy2 : y2 = a := hya.resolve_left h2
            subst h1; subst hy2; subst hxy
            exact absurd (lt_trans hy hx) (lt_irrefl _)
          · have hx2 : x2 = a := hxa.resolve_left h1
            subst hx2; subst h2; subst hxy
            exact absurd (lt_trans hx hy) (lt_irrefl _)
          · have hx2 : x2 = a := hxa.resolve_left h1
            have hy2 : y2 = a := hya.resolve_left h2
            subst hx2; subst hy2; subst hxy; rfl
        have h1 : (Finset.univ.filter (fun v : Pair m => v.1.1 = a ∨ v.1.2 = a)).card =
            Fintype.card {v : Pair m // v.1.1 = a ∨ v.1.2 = a} := (Fintype.card_subtype _).symm
        rw [h1]
        exact (Fintype.card_le_of_injective f hf).trans (by simp)
      calc
        (touch u).card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ m + m := Nat.add_le_add (hsingle u.1.1) (hsingle u.1.2)
        _ = 2 * m := by ring
    let Forb := M.biUnion (fun u => touch u ∪ mBall π u L)
    have hForb_lt : Forb.card < Fintype.card (Pair m) := by
      have h1 : Forb.card ≤ r * (2 * m + 65 ^ L) := by
        calc
          Forb.card ≤ ∑ u ∈ M, (touch u ∪ mBall π u L).card := Finset.card_biUnion_le
          _ ≤ ∑ u ∈ M, ((touch u).card + (mBall π u L).card) :=
                Finset.sum_le_sum fun u _ => Finset.card_union_le _ _
          _ ≤ ∑ _u ∈ M, (2 * m + 65 ^ L) :=
                Finset.sum_le_sum fun u _ => Nat.add_le_add (htouch_card u) (card_mBall_le π u L)
          _ = r * (2 * m + 65 ^ L) := by simp [hMcard]
      rw [card_pair]
      have hrk : r ≤ k := by omega
      have hposX : 1 ≤ 2 * m + 65 ^ L := by
        have : 1 ≤ 65 ^ L := Nat.one_le_pow _ _ (by norm_num)
        omega
      have h2 : r * (2 * m + 65 ^ L) ≤ k * (2 * m + 65 ^ L) :=
        Nat.mul_le_mul_right _ hrk
      have h3 : 2 * (k * (2 * m + 65 ^ L)) + 2 ≤ 2 * (k + 1) * (2 * m + 65 ^ L) := by
        nlinarith
      omega
    have hex : ((Finset.univ : Finset (Pair m)) \ Forb).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Pair m)) ⊆ Forb := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w, hw⟩ := hex
    rw [Finset.mem_sdiff] at hw
    have hw_not_Forb : w ∉ Forb := hw.2
    have hw_not_M : w ∉ M := by
      intro hwM
      exact hw_not_Forb (Finset.mem_biUnion.mpr ⟨w, hwM, Finset.mem_union_right _ (mem_mBall_self π w L)⟩)
    refine ⟨insert w M, by rw [Finset.card_insert_of_notMem hw_not_M, hMcard], ?_, ?_⟩
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (huv rfl).elim
      · have hnt : u ∉ touch v := fun h =>
          hw_not_Forb (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_left _ h⟩)
        simp only [touch, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnt
        exact hnt
      · have hnt : v ∉ touch u := fun h =>
          hw_not_Forb (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_union_left _ h⟩)
        simp only [touch, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnt
        exact ⟨Ne.symm hnt.1, Ne.symm hnt.2.2.1, Ne.symm hnt.2.1, Ne.symm hnt.2.2.2⟩
      · exact hMdisj u hu v hv huv
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (huv rfl).elim
      · intro hmem
        have hmem' := hball_symm u v hmem
        exact hw_not_Forb (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_right _ hmem'⟩)
      · intro hmem
        exact hw_not_Forb (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_union_right _ hmem⟩)
      · exact hMdist u hu v hv huv
def IsSingleCycle {α : Type*} (σ : Equiv.Perm α) : Prop :=
  ∀ a b : α, ∃ n : ℕ, (σ ^ n) a = b
lemma swap_merges_orbits {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (e₁ e₂ : α)
    (hdiff : ∀ n : ℕ, (σ ^ n) e₁ ≠ e₂) :
    let orb (τ : Equiv.Perm α) (x : α) : Finset α :=
      Finset.univ.filter (fun y => ∃ n : ℕ, (τ ^ n) x = y)
    let numOrbs (τ : Equiv.Perm α) : ℕ := (Finset.univ.image (orb τ)).card
    numOrbs (Equiv.swap (σ e₁) (σ e₂) * σ) < numOrbs σ := by
  classical
  intro orb numOrbs
  set τ := Equiv.swap (σ e₁) (σ e₂) * σ with hτ
  have horb_refl : ∀ (ρ : Equiv.Perm α) (x : α), x ∈ orb ρ x := fun ρ x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩
  have horb_step : ∀ (ρ : Equiv.Perm α) (x : α), ρ x ∈ orb ρ x := fun ρ x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by simp⟩
  have horb_trans : ∀ (ρ : Equiv.Perm α) {x y z : α}, y ∈ orb ρ x → z ∈ orb ρ y → z ∈ orb ρ x := by
    intro ρ x y z hy hz
    rcases (Finset.mem_filter.mp hy).2 with ⟨n, rfl⟩
    rcases (Finset.mem_filter.mp hz).2 with ⟨k, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + n, ?_⟩
    rw [pow_add, Equiv.Perm.mul_apply]
  have horb_symm : ∀ (ρ : Equiv.Perm α) {x y : α}, y ∈ orb ρ x → x ∈ orb ρ y := by
    intro ρ x y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨n, rfl⟩
    have hord : 0 < orderOf ρ := orderOf_pos ρ
    let k := (orderOf ρ - n % orderOf ρ) % orderOf ρ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hdiv : orderOf ρ ∣ k + n := by
      have hmod_lt : n % orderOf ρ < orderOf ρ := Nat.mod_lt n hord
      have h1 : k + n % orderOf ρ = orderOf ρ ∨ (n % orderOf ρ = 0 ∧ k = 0) := by
        dsimp only [k]
        by_cases h0 : n % orderOf ρ = 0
        · right; exact ⟨h0, by simp [h0]⟩
        · left
          have hlt : orderOf ρ - n % orderOf ρ < orderOf ρ := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
      have h2 := Nat.div_add_mod n (orderOf ρ)
      rcases h1 with h1 | ⟨h0, hk0⟩
      · refine ⟨n / orderOf ρ + 1, ?_⟩
        linarith
      · refine ⟨n / orderOf ρ, ?_⟩
        linarith
    rcases hdiv with ⟨q, hq⟩
    rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
  have horb_eq : ∀ (ρ : Equiv.Perm α) {x y : α}, y ∈ orb ρ x → orb ρ y = orb ρ x := by
    intro ρ x y hy
    ext z
    exact ⟨fun hz => horb_trans ρ hy hz, fun hz => horb_trans ρ (horb_symm ρ hy) hz⟩
  have hτ1 : τ e₁ = σ e₂ := by simp [τ, Equiv.Perm.mul_apply]
  have hτ2 : τ e₂ = σ e₁ := by simp [τ, Equiv.Perm.mul_apply]
  have hτ_other : ∀ x, x ≠ e₁ → x ≠ e₂ → τ x = σ x := by
    intro x hx1 hx2
    simp only [τ, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hx1 (σ.injective h)) (fun h => hx2 (σ.injective h))
  have houtside : ∀ x, x ∉ orb σ e₁ → x ∉ orb σ e₂ → orb τ x = orb σ x := by
    intro x hx1 hx2
    have hpow : ∀ n, (τ ^ n) x = (σ ^ n) x := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        apply hτ_other
        · intro heq; exact hx1 (horb_symm σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, heq⟩))
        · intro heq; exact hx2 (horb_symm σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, heq⟩))
    ext y; simp [orb, hpow]
  have hinside : ∀ y, y ∈ orb σ e₁ ∪ orb σ e₂ → y ∈ orb τ e₁ := by
    have hreach_from : ∀ (a b : α) (ha : a = e₁ ∧ b = e₂ ∨ a = e₂ ∧ b = e₁),
        (∀ x ∈ orb σ b, x ∈ orb τ (σ b)) := by
      intro a b hab x hx
      have hx' : x ∈ orb σ (σ b) := by
        rw [horb_eq σ (horb_step σ b)]; exact hx
      have hex : ∃ n : ℕ, (σ ^ n) (σ b) = x := (Finset.mem_filter.mp hx').2
      set n0 := Nat.find hex
      have hn0 : (σ ^ n0) (σ b) = x := Nat.find_spec hex
      have hmatch : ∀ j ≤ n0, (τ ^ j) (σ b) = (σ ^ j) (σ b) := by
        intro j
        induction j with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hklt : k < n0 := hk
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (Nat.le_of_lt hklt)]
          have hne_a : (σ ^ k) (σ b) ≠ a := by
            intro heq
            have hmem_b : a ∈ orb σ b := horb_trans σ (horb_step σ b)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, heq⟩)
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := (Finset.mem_filter.mp (horb_symm σ hmem_b)).2
              rcases this with ⟨r, hr⟩; exact hdiff r hr
            · have := (Finset.mem_filter.mp hmem_b).2
              rcases this with ⟨r, hr⟩; exact hdiff r hr
          have hne_b : (σ ^ k) (σ b) ≠ b := by
            intro heq
            have hcyc : (σ ^ (k + 1)) (σ b) = σ b := by
              rw [pow_succ', Equiv.Perm.mul_apply, heq]
            have hsh : (σ ^ (n0 - (k + 1))) (σ b) = x := by
              have h1 : n0 = (n0 - (k + 1)) + (k + 1) := by omega
              conv_rhs => rw [← hn0, h1, pow_add, Equiv.Perm.mul_apply, hcyc]
            exact Nat.find_min hex (by omega : n0 - (k + 1) < n0) hsh
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hτ_other _ hne_a hne_b
          · exact hτ_other _ hne_b hne_a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n0, (hmatch n0 le_rfl).trans hn0⟩
    have h2_in_1 : e₂ ∈ orb τ e₁ := by
      have h1 : σ e₂ ∈ orb τ e₁ := hτ1 ▸ horb_step τ e₁
      have h2 : e₂ ∈ orb τ (σ e₂) := hreach_from e₁ e₂ (Or.inl ⟨rfl, rfl⟩) e₂ (horb_refl σ e₂)
      exact horb_trans τ h1 h2
    intro y hy
    rw [Finset.mem_union] at hy
    rcases hy with hy1 | hy2
    · have hstep1 : σ e₁ ∈ orb τ e₂ := hτ2 ▸ horb_step τ e₂
      have h1 : y ∈ orb τ (σ e₁) := hreach_from e₂ e₁ (Or.inr ⟨rfl, rfl⟩) y hy1
      exact horb_trans τ (horb_trans τ h2_in_1 hstep1) h1
    · have hstep2 : σ e₂ ∈ orb τ e₁ := hτ1 ▸ horb_step τ e₁
      have h2 : y ∈ orb τ (σ e₂) := hreach_from e₁ e₂ (Or.inl ⟨rfl, rfl⟩) y hy2
      exact horb_trans τ hstep2 h2
  have hsub : Finset.univ.image (orb τ) ⊆
      insert (orb τ e₁) ((Finset.univ.image (orb σ)) \ {orb σ e₁, orb σ e₂}) := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
    by_cases hx : x ∈ orb σ e₁ ∪ orb σ e₂
    · rw [horb_eq τ (hinside x hx)]
      exact Finset.mem_insert_self _ _
    · rw [Finset.mem_union, not_or] at hx
      rw [houtside x hx.1 hx.2]
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
      rintro (heq | heq)
      · exact hx.1 (heq ▸ horb_refl σ x)
      · exact hx.2 (heq ▸ horb_refl σ x)
  have hne_orbs : orb σ e₁ ≠ orb σ e₂ := by
    intro heq
    have hmem : e₂ ∈ orb σ e₁ := heq ▸ horb_refl σ e₂
    rcases (Finset.mem_filter.mp hmem).2 with ⟨n, hn⟩
    exact hdiff n hn
  have hpair_sub : ({orb σ e₁, orb σ e₂} : Finset (Finset α)) ⊆ Finset.univ.image (orb σ) := by
    intro S hS
    rw [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨e₂, Finset.mem_univ _, rfl⟩
  have hpair_card : ({orb σ e₁, orb σ e₂} : Finset (Finset α)).card = 2 :=
    Finset.card_pair hne_orbs
  have hsdiff_card : ((Finset.univ.image (orb σ)) \ {orb σ e₁, orb σ e₂}).card = numOrbs σ - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, hpair_card]
  have hge2 : 2 ≤ numOrbs σ := by
    calc
      2 = ({orb σ e₁, orb σ e₂} : Finset (Finset α)).card := hpair_card.symm
      _ ≤ (Finset.univ.image (orb σ)).card := Finset.card_le_card hpair_sub
  calc
    numOrbs τ ≤ (insert (orb τ e₁) ((Finset.univ.image (orb σ)) \ {orb σ e₁, orb σ e₂})).card :=
      Finset.card_le_card hsub
    _ ≤ ((Finset.univ.image (orb σ)) \ {orb σ e₁, orb σ e₂}).card + 1 := Finset.card_insert_le _ _
    _ = (numOrbs σ - 2) + 1 := by rw [hsdiff_card]
    _ < numOrbs σ := by omega
lemma exists_euler_next {m : ℕ} (hm : 2 ≤ m) (π : Config m) (hexp : HasExpansion π) (i : Fin m) :
    ∃ nxt : Equiv.Perm (Slot m i),
      (∀ e : Slot m i, (nxt e).1 = (π i e).1) ∧ IsSingleCycle nxt := by
  classical
  let Valid := (Finset.univ : Finset (Equiv.Perm (Slot m i))).filter
    (fun σ => ∀ e : Slot m i, (σ e).1 = (π i e).1)
  have hValid_ne : Valid.Nonempty := ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
  let orb (τ : Equiv.Perm (Slot m i)) (x : Slot m i) : Finset (Slot m i) :=
    Finset.univ.filter (fun y => ∃ n : ℕ, (τ ^ n) x = y)
  let numOrbs (τ : Equiv.Perm (Slot m i)) : ℕ := (Finset.univ.image (orb τ)).card
  obtain ⟨σ, hσV, hσmin⟩ := Finset.exists_min_image Valid numOrbs hValid_ne
  have hσ_ok : ∀ e : Slot m i, (σ e).1 = (π i e).1 := (Finset.mem_filter.mp hσV).2
  refine ⟨σ, hσ_ok, ?_⟩
  by_contra hnot
  unfold IsSingleCycle at hnot
  push Not at hnot
  rcases hnot with ⟨a0, b0, hab0⟩
  let O := orb σ a0
  let Y : Finset (Other m i) := O.image Prod.fst
  have hY_ne : Y.Nonempty := ⟨a0.1, Finset.mem_image.mpr ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩, rfl⟩⟩
  by_cases htouch : ∃ e₁ ∈ O, ∃ e₂, e₂ ∉ O ∧ (π i e₁).1 = (π i e₂).1
  · rcases htouch with ⟨e₁, he₁, e₂, he₂, hsame⟩
    have hdiff : ∀ n : ℕ, (σ ^ n) e₁ ≠ e₂ := by
      intro n hn
      rcases (Finset.mem_filter.mp he₁).2 with ⟨k, rfl⟩
      apply he₂
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, n + k, ?_⟩
      rw [pow_add, Equiv.Perm.mul_apply]; exact hn
    let τ := Equiv.swap (σ e₁) (σ e₂) * σ
    have hτV : τ ∈ Valid := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => ?_⟩
      dsimp only [τ]
      rw [Equiv.Perm.mul_apply]
      by_cases h1 : e = e₁
      · subst h1; simp [hσ_ok e₂, hsame]
      · by_cases h2 : e = e₂
        · subst h2; simp [hσ_ok e₁, hsame]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (σ.injective h)) (fun h => h2 (σ.injective h))]
          exact hσ_ok e
    have hlt := swap_merges_orbits σ e₁ e₂ hdiff
    have hle := hσmin τ hτV
    change (Finset.univ.image (orb τ)).card < (Finset.univ.image (orb σ)).card at hlt
    change (Finset.univ.image (orb σ)).card ≤ (Finset.univ.image (orb τ)).card at hle
    omega
  ·
    push Not at htouch
    have hO_sub : O ⊆ Y ×ˢ (Finset.univ : Finset (Fin 16)) := by
      intro e he
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩, Finset.mem_univ _⟩
    have hdst_in_O : ∀ e : Slot m i, (π i e).1 ∈ Y → e ∈ O := by
      intro e heY
      rcases Finset.mem_image.mp heY with ⟨e', he', he'v⟩
      have hprev_in : σ.symm e' ∈ O := by
        rcases (Finset.mem_filter.mp he').2 with ⟨n, hn⟩
        have hord : 0 < orderOf σ := orderOf_pos σ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, n + (orderOf σ - 1), ?_⟩
        rw [add_comm, pow_add, Equiv.Perm.mul_apply, hn]
        have h1 : (σ ^ (orderOf σ - 1)) e' = σ.symm e' := by
          apply σ.injective
          rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
            Nat.sub_add_cancel hord, pow_orderOf_eq_one]; rfl
        exact h1
      have hsame_dst : (π i (σ.symm e')).1 = (π i e).1 := by
        rw [← hσ_ok (σ.symm e'), Equiv.apply_symm_apply, he'v]
      by_contra hnotO
      exact htouch (σ.symm e') hprev_in e hnotO hsame_dst
    have hO_card_ge : 16 * Y.card ≤ O.card := by
      let T := (Finset.univ : Finset (Slot m i)).filter (fun e => (π i e).1 ∈ Y)
      have hT_sub : T ⊆ O := fun e he => hdst_in_O e (Finset.mem_filter.mp he).2
      have hT_card : T.card = 16 * Y.card := by
        have h1 : T = (Y ×ˢ (Finset.univ : Finset (Fin 16))).image (π i).symm := by
          ext e
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_product, and_true]
          constructor
          · intro h; exact ⟨π i e, h, Equiv.symm_apply_apply _ _⟩
          · rintro ⟨q, hq, rfl⟩; simpa using hq
        rw [h1, Finset.card_image_of_injective _ (π i).symm.injective, Finset.card_product]
        simp [mul_comm]
      exact hT_card ▸ Finset.card_le_card hT_sub
    have hO_eq : O = Y ×ˢ (Finset.univ : Finset (Fin 16)) := by
      apply Finset.eq_of_subset_of_card_le hO_sub
      rw [Finset.card_product]; simp [mul_comm, hO_card_ge]
    have hb0_not_Y : b0.1 ∉ Y := by
      intro hbY
      have hbO : b0 ∈ O := by rw [hO_eq]; exact Finset.mem_product.mpr ⟨hbY, Finset.mem_univ _⟩
      rcases (Finset.mem_filter.mp hbO).2 with ⟨n, hn⟩
      exact hab0 n hn
    have hno_leave_Y : (Finset.univ.filter (fun p : Slot m i => p.1 ∈ Y ∧ (π i p).1 ∉ Y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨hpY, hpnotY⟩
      have hpO : p ∈ O := by rw [hO_eq]; exact Finset.mem_product.mpr ⟨hpY, Finset.mem_univ _⟩
      have hσpO : σ p ∈ O := by
        rcases (Finset.mem_filter.mp hpO).2 with ⟨n, hn⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, n + 1, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, hn]
      have hσpY : (σ p).1 ∈ Y := (Finset.mem_product.mp (hO_eq ▸ hσpO)).1
      rw [hσ_ok p] at hσpY
      exact hpnotY hσpY
    have hno_leave_Yc : (Finset.univ.filter (fun p : Slot m i => p.1 ∈ Yᶜ ∧ (π i p).1 ∉ Yᶜ)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨hpYc, hpnotYc⟩
      simp only [Finset.mem_compl, not_not] at hpYc hpnotYc
      have hpO : p ∈ O := hdst_in_O p hpnotYc
      have hpY : p.1 ∈ Y := (Finset.mem_product.mp (hO_eq ▸ hpO)).1
      exact hpYc hpY
    have htot_other : Fintype.card (Other m i) = m - 1 := by
      simp [Other, Fintype.card_subtype_compl]
    have hYc_card : Yᶜ.card = (m - 1) - Y.card := by
      rw [Finset.card_compl, htot_other]
    have hY_pos : 0 < Y.card := Finset.card_pos.mpr hY_ne
    have hYc_pos : 0 < Yᶜ.card := Finset.card_pos.mpr ⟨b0.1, Finset.mem_compl.mpr hb0_not_Y⟩
    by_cases hhalf : Y.card ≤ (m - 1) / 2
    · have := hexp i Y hhalf; omega
    · have hhalf' : Yᶜ.card ≤ (m - 1) / 2 := by omega
      have := hexp i Yᶜ hhalf'; omega
inductive HV (s : ℕ) : Type
  | leftPath (x : Fin (s + 1))
  | rightPath (x : Fin (s + 1))
  | wVert
  | branch (t : Fin 15) (side : Bool)
  | mid (t : Fin 15) (row : Fin 3) (col : Fin s)
  deriving DecidableEq
def hvEquiv (s : ℕ) :
    HV s ≃ (Fin (s + 1) ⊕ Fin (s + 1)) ⊕ (Unit ⊕ ((Fin 15 × Bool) ⊕ (Fin 15 × Fin 3 × Fin s))) where
  toFun
    | .leftPath x => Sum.inl (Sum.inl x)
    | .rightPath x => Sum.inl (Sum.inr x)
    | .wVert => Sum.inr (Sum.inl ())
    | .branch t b => Sum.inr (Sum.inr (Sum.inl (t, b)))
    | .mid t r c => Sum.inr (Sum.inr (Sum.inr (t, r, c)))
  invFun
    | Sum.inl (Sum.inl x) => .leftPath x
    | Sum.inl (Sum.inr x) => .rightPath x
    | Sum.inr (Sum.inl ()) => .wVert
    | Sum.inr (Sum.inr (Sum.inl (t, b))) => .branch t b
    | Sum.inr (Sum.inr (Sum.inr (t, r, c))) => .mid t r c
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (x | x) | (⟨⟩ | (⟨t, b⟩ | ⟨t, r, c⟩)) <;> rfl
instance instFintypeHV (s : ℕ) : Fintype (HV s) :=
  Fintype.ofEquiv _ (hvEquiv s).symm
lemma card_HV (s : ℕ) : Fintype.card (HV s) = 47 * s + 33 := by
  rw [Fintype.card_congr (hvEquiv s)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_bool]
  ring
def aPort (s : ℕ) (hs : 3 ≤ s) (ℓ : Fin 16) : HV s :=
  if h : ℓ.val = 0 then HV.leftPath ⟨s, Nat.lt_succ_self s⟩
  else HV.mid ⟨ℓ.val - 1, by omega⟩ 2 ⟨0, by omega⟩
def bPort (s : ℕ) (hs : 3 ≤ s) (ℓ : Fin 16) : HV s :=
  if h : ℓ.val = 0 then HV.rightPath ⟨0, Nat.succ_pos s⟩
  else HV.mid ⟨ℓ.val - 1, by omega⟩ 0 ⟨s - 1, by omega⟩
lemma aPort_injective (s : ℕ) (hs : 3 ≤ s) : Function.Injective (aPort s hs) := by
  intro ℓ₁ ℓ₂ h
  unfold aPort at h
  by_cases h1 : ℓ₁.val = 0 <;> by_cases h2 : ℓ₂.val = 0 <;> simp only [h1, h2, ↓reduceDIte] at h
  · exact Fin.ext (by omega)
  · cases h
  · cases h
  · injection h with ht _ _
    have := congrArg Fin.val ht
    dsimp only at this
    exact Fin.ext (by omega)
lemma bPort_injective (s : ℕ) (hs : 3 ≤ s) : Function.Injective (bPort s hs) := by
  intro ℓ₁ ℓ₂ h
  unfold bPort at h
  by_cases h1 : ℓ₁.val = 0 <;> by_cases h2 : ℓ₂.val = 0 <;> simp only [h1, h2, ↓reduceDIte] at h
  · exact Fin.ext (by omega)
  · cases h
  · cases h
  · injection h with ht _ _
    have := congrArg Fin.val ht
    dsimp only at this
    exact Fin.ext (by omega)
lemma aPort_ne_bPort (s : ℕ) (hs : 3 ≤ s) (ℓ₁ ℓ₂ : Fin 16) : aPort s hs ℓ₁ ≠ bPort s hs ℓ₂ := by
  unfold aPort bPort
  by_cases h1 : ℓ₁.val = 0 <;> by_cases h2 : ℓ₂.val = 0 <;> simp only [h1, h2, ↓reduceDIte]
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; injection h with _ hr _; exact absurd hr (by decide)
def HDir (s : ℕ) (_hs : 3 ≤ s) : HV s → HV s → Prop
  | .leftPath x, .leftPath y => x.val + 1 = y.val
  | .leftPath x, .wVert => x.val = s
  | .wVert, .mid t r c => t.val = 0 ∧ r.val = 0 ∧ c.val = 0
  | .branch t false, .mid t' _ c => t = t' ∧ c.val = 0
  | .mid t r c, .mid t' r' c' =>
      (t = t' ∧ r = r' ∧ c.val + 1 = c'.val) ∨
      (t.val + 1 = t'.val ∧ r.val = 2 ∧ c.val = s - 1 ∧ r'.val = 0 ∧ c'.val = 0)
  | .mid t _ c, .branch t' true => t = t' ∧ c.val = s - 1
  | .mid t r c, .rightPath x => t.val = 14 ∧ r.val = 2 ∧ c.val = s - 1 ∧ x.val = 0
  | .rightPath x, .rightPath y => x.val + 1 = y.val
  | _, _ => False
def HAdj (s : ℕ) (hs : 3 ≤ s) (u v : HV s) : Prop :=
  HDir s hs u v ∨ HDir s hs v u
lemma HAdj_symm (s : ℕ) (hs : 3 ≤ s) {u v : HV s} (h : HAdj s hs u v) : HAdj s hs v u :=
  h.symm
lemma HAdj_irrefl (s : ℕ) (hs : 3 ≤ s) (u : HV s) : ¬ HAdj s hs u u := by
  rintro (h | h) <;> cases u <;> simp [HDir] at h
inductive BV (s : ℕ) : Type
  | clique (z : Fin 3)
  | side (b : Bool) (v : HV s)
  | midPath (x : Fin s)
  deriving DecidableEq
def bvEquiv (s : ℕ) : BV s ≃ Fin 3 ⊕ (Bool × HV s) ⊕ Fin s where
  toFun
    | .clique z => Sum.inl z
    | .side b v => Sum.inr (Sum.inl (b, v))
    | .midPath x => Sum.inr (Sum.inr x)
  invFun
    | Sum.inl z => .clique z
    | Sum.inr (Sum.inl (b, v)) => .side b v
    | Sum.inr (Sum.inr x) => .midPath x
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with z | (⟨b, v⟩ | x) <;> rfl
instance instFintypeBV (s : ℕ) : Fintype (BV s) :=
  Fintype.ofEquiv _ (bvEquiv s).symm
def WVal (s : ℕ) : ℕ := 95 * s + 69
lemma card_BV (s : ℕ) : Fintype.card (BV s) = WVal s := by
  rw [Fintype.card_congr (bvEquiv s)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, card_HV, WVal]
  ring
def BAdj (s : ℕ) (hs : 3 ≤ s) : BV s → BV s → Prop
  | .clique z₁, .clique z₂ => z₁ ≠ z₂
  | .clique _, .side _ _ => True
  | .side _ _, .clique _ => True
  | .clique _, .midPath _ => True
  | .midPath _, .clique _ => True
  | .side b₁ v₁, .side b₂ v₂ => b₁ = b₂ ∧ HAdj s hs v₁ v₂
  | .midPath x₁, .midPath x₂ => x₁.val + 1 = x₂.val ∨ x₂.val + 1 = x₁.val
  | _, _ => False
lemma BAdj_symm (s : ℕ) (hs : 3 ≤ s) {u v : BV s} (h : BAdj s hs u v) : BAdj s hs v u := by
  cases u <;> cases v <;> simp only [BAdj] at h ⊢
  · exact h.symm
  · exact ⟨h.1.symm, HAdj_symm s hs h.2⟩
  · exact h.symm
lemma BAdj_irrefl (s : ℕ) (hs : 3 ≤ s) (u : BV s) : ¬ BAdj s hs u u := by
  cases u <;> simp only [BAdj]
  · exact fun h => h rfl
  · rintro ⟨_, h⟩; exact HAdj_irrefl s hs _ h
  · omega
def srcSide {m : ℕ} (e : EdgeId m) : Bool := decide (e.1 ≠ (src e).1.1)
def dstSide {m : ℕ} (π : Config m) (e : EdgeId m) : Bool := decide (e.1 ≠ (dst π e).1.1)
def sideIdx {m : ℕ} (u : Pair m) (b : Bool) : Fin m :=
  if b then u.1.2 else u.1.1
lemma sideIdx_inj {m : ℕ} (u : Pair m) {b₁ b₂ : Bool} (h : sideIdx u b₁ = sideIdx u b₂) :
    b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [sideIdx, Bool.false_eq_true, ↓reduceIte] at h
  · rfl
  · exact (ne_of_lt u.2 h).elim
  · exact (ne_of_lt u.2 h.symm).elim
  · rfl
lemma mkPair_sideIdx {m : ℕ} (u : Pair m) (b : Bool) (h : sideIdx u b ≠ sideIdx u (!b)) :
    mkPair (sideIdx u b) (sideIdx u (!b)) h = u := by
  rcases u with ⟨⟨a, c⟩, hac⟩
  cases b <;> simp only [sideIdx, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
    mkPair, hac, not_lt.mpr (le_of_lt hac), ↓reduceDIte]
lemma dst_eq_mkPair_of_val {m : ℕ} (π : Config m) (i : Fin m) (p : Slot m i)
    (j : Fin m) (hji : j ≠ i) (h : (π i p).1.1 = j) :
    dst π ⟨i, p⟩ = mkPair i j hji.symm := by
  unfold dst
  dsimp only
  generalize_proofs hp
  revert hp
  rw [h]
  intro hp
  rfl
lemma sideIdx_srcSide {m : ℕ} (e : EdgeId m) : sideIdx (src e) (srcSide e) = e.1 := by
  unfold sideIdx srcSide
  have hmem := mem_mkPair_left e.1 e.2.1.1 e.2.1.2.symm
  change (src e).1.1 = e.1 ∨ (src e).1.2 = e.1 at hmem
  by_cases h : e.1 = (src e).1.1
  · simp [h]
  · simp [h, hmem.resolve_left (Ne.symm h)]
lemma sideIdx_dstSide {m : ℕ} (π : Config m) (e : EdgeId m) :
    sideIdx (dst π e) (dstSide π e) = e.1 := by
  unfold sideIdx dstSide
  have hmem := mem_mkPair_left e.1 (π e.1 e.2).1.1 (π e.1 e.2).1.2.symm
  change (dst π e).1.1 = e.1 ∨ (dst π e).1.2 = e.1 at hmem
  by_cases h : e.1 = (dst π e).1.1
  · simp [h]
  · simp [h, hmem.resolve_left (Ne.symm h)]
lemma sideIdx_other_srcSide {m : ℕ} (e : EdgeId m) :
    sideIdx (src e) (!srcSide e) = e.2.1.1 := by
  unfold sideIdx srcSide
  have hL := mem_mkPair_left e.1 e.2.1.1 e.2.1.2.symm
  have hR := mem_mkPair_right e.1 e.2.1.1 e.2.1.2.symm
  change (src e).1.1 = e.1 ∨ (src e).1.2 = e.1 at hL
  change (src e).1.1 = e.2.1.1 ∨ (src e).1.2 = e.2.1.1 at hR
  have hne : e.1 ≠ e.2.1.1 := e.2.1.2.symm
  by_cases h : e.1 = (src e).1.1
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
    exact hR.resolve_left (by omega)
  · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h2 : (src e).1.2 = e.1 := hL.resolve_left (Ne.symm h)
    exact hR.resolve_right (by rw [h2]; exact hne)
lemma sideIdx_other_dstSide {m : ℕ} (π : Config m) (e : EdgeId m) :
    sideIdx (dst π e) (!dstSide π e) = (π e.1 e.2).1.1 := by
  unfold sideIdx dstSide
  have hL := mem_mkPair_left e.1 (π e.1 e.2).1.1 (π e.1 e.2).1.2.symm
  have hR := mem_mkPair_right e.1 (π e.1 e.2).1.1 (π e.1 e.2).1.2.symm
  change (dst π e).1.1 = e.1 ∨ (dst π e).1.2 = e.1 at hL
  change (dst π e).1.1 = (π e.1 e.2).1.1 ∨ (dst π e).1.2 = (π e.1 e.2).1.1 at hR
  have hne : e.1 ≠ (π e.1 e.2).1.1 := (π e.1 e.2).1.2.symm
  by_cases h : e.1 = (dst π e).1.1
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]
    exact hR.resolve_left (by omega)
  · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h2 : (dst π e).1.2 = e.1 := hL.resolve_left (Ne.symm h)
    exact hR.resolve_right (by rw [h2]; exact hne)
def tailV {m : ℕ} (s : ℕ) (hs : 3 ≤ s) (e : EdgeId m) : Pair m × BV s :=
  (src e, BV.side (srcSide e) (bPort s hs e.2.2))
def headV {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (s : ℕ) (hs : 3 ≤ s) (e : EdgeId m) : Pair m × BV s :=
  (dst π e, BV.side (dstSide π e) (aPort s hs (nxt e.1 e.2).2))
lemma tailV_injective {m : ℕ} (s : ℕ) (hs : 3 ≤ s) :
    Function.Injective (tailV (m := m) s hs) := by
  intro e₁ e₂ heq
  simp only [tailV, Prod.mk.injEq, BV.side.injEq] at heq
  rcases heq with ⟨hsrc, hside, hport⟩
  have hℓ : e₁.2.2 = e₂.2.2 := bPort_injective s hs hport
  have hi : e₁.1 = e₂.1 := by
    rw [← sideIdx_srcSide e₁, ← sideIdx_srcSide e₂, hsrc, hside]
  have hj : e₁.2.1.1 = e₂.2.1.1 := by
    rw [← sideIdx_other_srcSide e₁, ← sideIdx_other_srcSide e₂, hsrc, hside]
  rcases e₁ with ⟨i₁, ⟨⟨j₁, hj₁⟩, ℓ₁⟩⟩
  rcases e₂ with ⟨i₂, ⟨⟨j₂, hj₂⟩, ℓ₂⟩⟩
  dsimp only at hi hj hℓ
  subst hi; subst hj; subst hℓ; rfl
lemma headV_injective {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1) (s : ℕ) (hs : 3 ≤ s) :
    Function.Injective (headV π nxt s hs) := by
  intro e₁ e₂ heq
  simp only [headV, Prod.mk.injEq, BV.side.injEq] at heq
  rcases heq with ⟨hdst, hside, hport⟩
  have hℓ : (nxt e₁.1 e₁.2).2 = (nxt e₂.1 e₂.2).2 := aPort_injective s hs hport
  have hi : e₁.1 = e₂.1 := by
    rw [← sideIdx_dstSide π e₁, ← sideIdx_dstSide π e₂, hdst, hside]
  have hj : (π e₁.1 e₁.2).1.1 = (π e₂.1 e₂.2).1.1 := by
    rw [← sideIdx_other_dstSide π e₁, ← sideIdx_other_dstSide π e₂, hdst, hside]
  rcases e₁ with ⟨i₁, p₁⟩
  rcases e₂ with ⟨i₂, p₂⟩
  dsimp only at hi hj hℓ
  subst hi
  have hn1 : (nxt i₁ p₁).1 = (nxt i₁ p₂).1 := by
    rw [hnxt, hnxt]; exact Subtype.ext hj
  have hp : p₁ = p₂ := (nxt i₁).injective (Prod.ext hn1 hℓ)
  subst hp; rfl
lemma tailV_ne_headV {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (s : ℕ) (hs : 3 ≤ s) (e₁ e₂ : EdgeId m) :
    tailV s hs e₁ ≠ headV π nxt s hs e₂ := by
  intro h
  simp only [tailV, headV, Prod.mk.injEq, BV.side.injEq] at h
  exact aPort_ne_bPort s hs _ _ h.2.2.symm
lemma no_self_loop_of_no_short_cycle {m L : ℕ} (π : Config m) (hL : 1 ≤ L)
    (hno : ¬ HasShortCycle π L) (e : EdgeId m) : src e ≠ dst π e := by
  intro heq
  apply hno
  refine ⟨1, Nat.one_pos, hL, fun _ => (e, true), ?_, ?_⟩
  · intro a b _; exact Fin.ext (by omega)
  · intro r; simp [endV, startV, heq]
def baseGraphAdj {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (s : ℕ) (hs : 3 ≤ s) (x y : Pair m × BV s) : Prop :=
  (x.1 = y.1 ∧ BAdj s hs x.2 y.2) ∨
  ∃ e : EdgeId m, (x = tailV s hs e ∧ y = headV π nxt s hs e) ∨
    (y = tailV s hs e ∧ x = headV π nxt s hs e)
def baseGraph {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (s : ℕ) (hs : 3 ≤ s) : SimpleGraph (Pair m × BV s) where
  Adj := baseGraphAdj π nxt s hs
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨e, h | h⟩
    · exact Or.inl ⟨h1.symm, BAdj_symm s hs h2⟩
    · exact Or.inr ⟨e, Or.inr h⟩
    · exact Or.inr ⟨e, Or.inl h⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, h2⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact BAdj_irrefl s hs x.2 h2
    · exact tailV_ne_headV π nxt s hs e e (h1.symm.trans h2)
    · exact tailV_ne_headV π nxt s hs e e (h1.symm.trans h2)⟩
abbrev GV (m s : ℕ) (M : Finset (Pair m)) (T : ℕ) : Type :=
  (Pair m × BV s) ⊕ ({u : Pair m // u ∈ M} × Bool × Fin T)
def pairOf {m s T : ℕ} {M : Finset (Pair m)} : GV m s M T → Pair m
  | Sum.inl x => x.1
  | Sum.inr y => y.1.1
def attachV (s : ℕ) (hs : 3 ≤ s) (b : Bool) : BV s :=
  if b then BV.midPath ⟨2, by omega⟩ else BV.midPath ⟨1, by omega⟩
def fullGraphAdj {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (M : Finset (Pair m)) (s T : ℕ) (hs : 3 ≤ s) : GV m s M T → GV m s M T → Prop
  | Sum.inl x, Sum.inl y => (baseGraph π nxt s hs).Adj x y
  | Sum.inr (u₁, b₁, t₁), Sum.inr (u₂, b₂, t₂) =>
      u₁ = u₂ ∧ b₁ = b₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val)
  | Sum.inl (u, v), Sum.inr (u', b, t) =>
      u = u'.1 ∧ v = attachV s hs b ∧ t.val = 0
  | Sum.inr (u', b, t), Sum.inl (u, v) =>
      u = u'.1 ∧ v = attachV s hs b ∧ t.val = 0
def fullGraph {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (M : Finset (Pair m)) (s T : ℕ) (hs : 3 ≤ s) (_hT : 1 ≤ T) :
    SimpleGraph (GV m s M T) where
  Adj := fullGraphAdj π nxt M s T hs
  symm := ⟨fun x y h => by
    rcases x with x | ⟨u₁, b₁, t₁⟩ <;> rcases y with y | ⟨u₂, b₂, t₂⟩
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases x with x | ⟨u, b, t⟩
    · exact (baseGraph π nxt s hs).ne_of_adj h rfl
    · rcases h with ⟨_, _, h | h⟩ <;> omega⟩
lemma baseGraph_reachable_in_block {m : ℕ} (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (s : ℕ) (hs : 3 ≤ s) (u : Pair m) (v₁ v₂ : BV s) :
    (baseGraph π nxt s hs).Reachable (u, v₁) (u, v₂) := by
  have h0 : ∀ v : BV s, (baseGraph π nxt s hs).Reachable (u, v) (u, BV.clique 0) := by
    intro v
    cases v with
    | clique z =>
      by_cases hz : z = 0
      · subst hz; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (show (baseGraph π nxt s hs).Adj _ _ from Or.inl ⟨rfl, hz⟩)
    | side b w => exact SimpleGraph.Adj.reachable (show (baseGraph π nxt s hs).Adj _ _ from Or.inl ⟨rfl, trivial⟩)
    | midPath x => exact SimpleGraph.Adj.reachable (show (baseGraph π nxt s hs).Adj _ _ from Or.inl ⟨rfl, trivial⟩)
  exact (h0 v₁).trans (h0 v₂).symm
lemma fullGraph_connected {m : ℕ} (hm : 2 ≤ m) (π : Config m)
    (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hcyc : ∀ i, IsSingleCycle (nxt i))
    (M : Finset (Pair m)) (s T : ℕ) (hs : 3 ≤ s) (hT : 1 ≤ T) :
    (fullGraph π nxt M s T hs hT).Connected := by
  let G0 := baseGraph π nxt s hs
  let G := fullGraph π nxt M s T hs hT
  have hlift : ∀ {x y : Pair m × BV s}, G0.Reachable x y → G.Reachable (Sum.inl x) (Sum.inl y) := by
    intro x y hr
    obtain ⟨w⟩ := hr
    exact ⟨w.map ⟨Sum.inl, fun h => h⟩⟩
  have hAi : ∀ (i : Fin m) (j₁ j₂ : Other m i),
      G0.Reachable (mkPair i j₁.1 j₁.2.symm, BV.clique 0) (mkPair i j₂.1 j₂.2.symm, BV.clique 0) := by
    intro i j₁ j₂
    obtain ⟨n, hn⟩ := hcyc i (j₁, 0) (j₂, 0)
    have hstep : ∀ k : ℕ, G0.Reachable
        (mkPair i j₁.1 j₁.2.symm, BV.clique 0)
        (mkPair i ((nxt i ^ k) (j₁, 0)).1.1 ((nxt i ^ k) (j₁, 0)).1.2.symm, BV.clique 0) := by
      intro k
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ r ih =>
        let p := (nxt i ^ r) (j₁, 0)
        have hpow : (nxt i ^ (r + 1)) (j₁, 0) = nxt i p := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hpow]
        have he1 : G0.Reachable (src ⟨i, p⟩, BV.clique 0) (tailV s hs ⟨i, p⟩) :=
          baseGraph_reachable_in_block π nxt s hs (src ⟨i, p⟩) (BV.clique 0) _
        have he2 : G0.Adj (tailV s hs ⟨i, p⟩) (headV π nxt s hs ⟨i, p⟩) :=
          Or.inr ⟨⟨i, p⟩, Or.inl ⟨rfl, rfl⟩⟩
        have he3 : G0.Reachable (headV π nxt s hs ⟨i, p⟩) (dst π ⟨i, p⟩, BV.clique 0) :=
          baseGraph_reachable_in_block π nxt s hs (dst π ⟨i, p⟩) _ (BV.clique 0)
        have hdst_eq : dst π ⟨i, p⟩ = mkPair i (nxt i p).1.1 (nxt i p).1.2.symm := by
          unfold dst; simp [hnxt i p]
        exact ih.trans (he1.trans (he2.reachable.trans (hdst_eq ▸ he3)))
    have h := hstep n
    rw [hn] at h
    exact h
  have hPair : ∀ u v : Pair m, G0.Reachable (u, BV.clique 0) (v, BV.clique 0) := by
    rintro ⟨⟨u1, u2⟩, hu⟩ ⟨⟨v1, v2⟩, hv⟩
    have hu_eq : (⟨(u1, u2), hu⟩ : Pair m) = mkPair u1 u2 (ne_of_lt hu) := by
      unfold mkPair; simp [hu]
    have hv_eq : (⟨(v1, v2), hv⟩ : Pair m) = mkPair v2 v1 (ne_of_lt hv).symm := by
      rw [mkPair_symm]; unfold mkPair; simp [hv]
    rw [hu_eq, hv_eq]
    by_cases h1 : u1 = v2
    · subst h1
      exact hAi u1 ⟨u2, (ne_of_lt hu).symm⟩ ⟨v1, ne_of_lt hv⟩
    · have r1 : G0.Reachable (mkPair u1 u2 (ne_of_lt hu), BV.clique 0)
          (mkPair u1 v2 h1, BV.clique 0) :=
        hAi u1 ⟨u2, (ne_of_lt hu).symm⟩ ⟨v2, Ne.symm h1⟩
      have hmid : mkPair u1 v2 h1 = mkPair v2 u1 (Ne.symm h1) := mkPair_symm _ _ _
      have r2 : G0.Reachable (mkPair v2 u1 (Ne.symm h1), BV.clique 0)
          (mkPair v2 v1 (ne_of_lt hv).symm, BV.clique 0) :=
        hAi v2 ⟨u1, h1⟩ ⟨v1, ne_of_lt hv⟩
      exact r1.trans (hmid ▸ r2)
  let u0 : Pair m := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), show (0 : ℕ) < 1 by omega⟩
  have : Nonempty (GV m s M T) := ⟨Sum.inl (u0, BV.clique 0)⟩
  refine ⟨fun x y => ?_⟩
  have hto0 : ∀ z : GV m s M T, G.Reachable z (Sum.inl (u0, BV.clique 0)) := by
    intro z
    rcases z with ⟨u, v⟩ | ⟨u, b, t⟩
    · exact hlift ((baseGraph_reachable_in_block π nxt s hs u v (BV.clique 0)).trans (hPair u u0))
    · have hdown : ∀ (k : ℕ) (hk : k < T),
          G.Reachable (Sum.inr (u, b, ⟨k, hk⟩)) (Sum.inr (u, b, ⟨0, hT⟩)) := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ r ih =>
          intro hr
          have hadj : G.Adj (Sum.inr (u, b, ⟨r + 1, hr⟩)) (Sum.inr (u, b, ⟨r, by omega⟩)) :=
            show fullGraphAdj π nxt M s T hs (Sum.inr (u, b, ⟨r + 1, hr⟩)) (Sum.inr (u, b, ⟨r, by omega⟩)) from
              ⟨rfl, rfl, Or.inr rfl⟩
          exact hadj.reachable.trans (ih (by omega))
      have hbridge : G.Adj (Sum.inr (u, b, ⟨0, hT⟩)) (Sum.inl (u.1, attachV s hs b)) :=
        show fullGraphAdj π nxt M s T hs (Sum.inr (u, b, ⟨0, hT⟩)) (Sum.inl (u.1, attachV s hs b)) from
          ⟨rfl, rfl, rfl⟩
      exact (hdown t.val t.isLt).trans (hbridge.reachable.trans
        (hlift ((baseGraph_reachable_in_block π nxt s hs u.1 (attachV s hs b) (BV.clique 0)).trans
          (hPair u.1 u0))))
  exact (hto0 x).trans (hto0 y).symm
def walkOfList {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain G.Adj →
      {w : G.Walk (L.head hne) (L.getLast hne) // w.support = L}
  | [], hne, _ => (hne rfl).elim
  | [x], _, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: rest, _, hc => by
    have hxy : G.Adj x y := (List.isChain_cons_cons.mp hc).1
    have htail : (y :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    let ⟨w, hw⟩ := walkOfList G (y :: rest) (List.cons_ne_nil y rest) htail
    exact ⟨SimpleGraph.Walk.cons hxy w, by change x :: w.support = x :: y :: rest; rw [hw]⟩
lemma walkOfList_isPath {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V) (hne : L ≠ []) (hc : L.IsChain G.Adj), L.Nodup →
      (walkOfList G L hne hc).1.IsPath
  | [], hne, _, _ => (hne rfl).elim
  | [_], _, _, _ => SimpleGraph.Walk.IsPath.nil
  | x :: y :: rest, _, hc, hnd => by
    have ⟨hx_not, htail_nd⟩ := List.nodup_cons.mp hnd
    have htail_path := walkOfList_isPath G (y :: rest) (List.cons_ne_nil y rest)
      (List.isChain_cons_cons.mp hc).2 htail_nd
    refine SimpleGraph.Walk.IsPath.cons htail_path ?_
    rw [(walkOfList G (y :: rest) (List.cons_ne_nil y rest) (List.isChain_cons_cons.mp hc).2).2]
    exact hx_not
lemma walkOfList_length {V : Type*} (G : SimpleGraph V) (L : List V) (hne : L ≠ [])
    (hc : L.IsChain G.Adj) :
    (walkOfList G L hne hc).1.length + 1 = L.length := by
  have h := (walkOfList G L hne hc).2
  rw [← SimpleGraph.Walk.length_support, h]
lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hjoin : ∀ (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []), R (l₁.getLast hne₁) (l₂.head hne₂)) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b t₂ =>
        rw [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hjoin (by simp) (by simp), h₂⟩
    | cons b t₁ =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      refine ⟨(List.isChain_cons_cons.mp h₁).1, ih (List.isChain_cons_cons.mp h₁).2 ?_⟩
      intro _ hne₂
      exact hjoin (by simp) hne₂
lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} {f : α → β} {l : List α}
    (h : l.IsChain R) (hf : ∀ {a b}, R a b → S (f a) (f b)) :
    (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      exact ⟨hf (List.isChain_cons_cons.mp h).1, ih (List.isChain_cons_cons.mp h).2⟩
def finIncList (n : ℕ) : List (Fin n) := List.finRange n
def finDecList (n : ℕ) : List (Fin n) := (List.finRange n).reverse
lemma finIncList_nodup (n : ℕ) : (finIncList n).Nodup := List.nodup_finRange n
lemma finDecList_nodup (n : ℕ) : (finDecList n).Nodup := List.nodup_reverse.mpr (List.nodup_finRange n)
lemma finIncList_length (n : ℕ) : (finIncList n).length = n := List.length_finRange
lemma finDecList_length (n : ℕ) : (finDecList n).length = n := by simp [finDecList]
lemma finIncList_isChain (n : ℕ) :
    (finIncList n).IsChain (fun a b : Fin n => a.val + 1 = b.val) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp [finIncList]
lemma finDecList_isChain (n : ℕ) :
    (finDecList n).IsChain (fun a b : Fin n => b.val + 1 = a.val) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [finDecList, List.getElem_reverse, List.length_finRange, List.getElem_finRange, Fin.val_cast]
  simp only [finDecList, List.length_reverse, List.length_finRange] at hi
  omega
lemma finIncList_head {n : ℕ} (hn : 0 < n) :
    (finIncList n).head (by simp [finIncList]; omega) = ⟨0, hn⟩ := by
  have hlen : 0 < (finIncList n).length := by rw [finIncList_length]; exact hn
  rw [← List.getElem_zero hlen]
  simp [finIncList]
lemma finIncList_getLast {n : ℕ} (hn : 0 < n) :
    (finIncList n).getLast (by simp [finIncList]; omega) = ⟨n - 1, by omega⟩ := by
  rw [List.getLast_eq_getElem]
  simp [finIncList]
lemma finDecList_head {n : ℕ} (hn : 0 < n) :
    (finDecList n).head (by simp [finDecList]; omega) = ⟨n - 1, by omega⟩ := by
  have hlen : 0 < (finDecList n).length := by rw [finDecList_length]; exact hn
  rw [← List.getElem_zero hlen]
  simp [finDecList]
lemma finDecList_getLast {n : ℕ} (hn : 0 < n) :
    (finDecList n).getLast (by simp [finDecList]; omega) = ⟨0, hn⟩ := by
  rw [List.getLast_eq_getElem]
  simp [finDecList]
def thetaActiveList (s : ℕ) (t : Fin 15) : List (HV s) :=
  ((finIncList s).map (HV.mid t 2)) ++
  [HV.branch t true] ++
  ((finDecList s).map (HV.mid t 1)) ++
  [HV.branch t false] ++
  ((finIncList s).map (HV.mid t 0))
def thetaInactiveList (s : ℕ) (t : Fin 15) : List (HV s) :=
  ((finIncList s).map (HV.mid t 0)) ++
  [HV.branch t true] ++
  ((finDecList s).map (HV.mid t 1)) ++
  [HV.branch t false] ++
  ((finIncList s).map (HV.mid t 2))
def hInactiveList (s : ℕ) : List (HV s) :=
  ((finIncList (s + 1)).map HV.leftPath) ++
  [HV.wVert] ++
  ((finIncList 15).flatMap (thetaInactiveList s)) ++
  ((finIncList (s + 1)).map HV.rightPath)
lemma thetaActiveList_length (s : ℕ) (t : Fin 15) : (thetaActiveList s t).length = 3 * s + 2 := by
  simp [thetaActiveList, finIncList_length, finDecList_length]; ring
lemma thetaInactiveList_length (s : ℕ) (t : Fin 15) : (thetaInactiveList s t).length = 3 * s + 2 := by
  simp [thetaInactiveList, finIncList_length, finDecList_length]; ring
lemma hInactiveList_length (s : ℕ) : (hInactiveList s).length = 47 * s + 33 := by
  simp only [hInactiveList, List.length_append, List.length_map, List.length_singleton,
    finIncList_length, List.length_flatMap, thetaInactiveList_length]
  have : ((finIncList 15).map (fun _ => 3 * s + 2)).sum = 15 * (3 * s + 2) := by
    simp [finIncList]; ring
  rw [this]; ring
lemma mem_thetaActiveList_iff {s : ℕ} {t : Fin 15} {v : HV s} :
    v ∈ thetaActiveList s t ↔
      (∃ b, v = HV.branch t b) ∨ (∃ r c, v = HV.mid t r c) := by
  simp only [thetaActiveList, List.mem_append, List.mem_map, List.mem_singleton, finIncList,
    finDecList, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ((((⟨c, rfl⟩ | rfl) | ⟨c, rfl⟩) | rfl) | ⟨c, rfl⟩)
    · exact Or.inr ⟨2, c, rfl⟩
    · exact Or.inl ⟨true, rfl⟩
    · exact Or.inr ⟨1, c, rfl⟩
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inr ⟨0, c, rfl⟩
  · rintro (⟨b, rfl⟩ | ⟨r, c, rfl⟩)
    · cases b
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · fin_cases r
      · exact Or.inr ⟨c, rfl⟩
      · exact Or.inl (Or.inl (Or.inr ⟨c, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩)))
lemma mem_thetaInactiveList_iff {s : ℕ} {t : Fin 15} {v : HV s} :
    v ∈ thetaInactiveList s t ↔
      (∃ b, v = HV.branch t b) ∨ (∃ r c, v = HV.mid t r c) := by
  simp only [thetaInactiveList, List.mem_append, List.mem_map, List.mem_singleton, finIncList,
    finDecList, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ((((⟨c, rfl⟩ | rfl) | ⟨c, rfl⟩) | rfl) | ⟨c, rfl⟩)
    · exact Or.inr ⟨0, c, rfl⟩
    · exact Or.inl ⟨true, rfl⟩
    · exact Or.inr ⟨1, c, rfl⟩
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inr ⟨2, c, rfl⟩
  · rintro (⟨b, rfl⟩ | ⟨r, c, rfl⟩)
    · cases b
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · fin_cases r
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨c, rfl⟩))
      · exact Or.inr ⟨c, rfl⟩
lemma thetaActiveList_nodup (s : ℕ) (t : Fin 15) : (thetaActiveList s t).Nodup := by
  unfold thetaActiveList
  refine List.Nodup.append ?_ ((finIncList_nodup s).map (fun _ _ h => by cases h; rfl)) ?_
  · refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
    · refine List.Nodup.append ?_ ((finDecList_nodup s).map (fun _ _ h => by cases h; rfl)) ?_
      · refine List.Nodup.append ((finIncList_nodup s).map (fun _ _ h => by cases h; rfl))
          (List.nodup_singleton _) ?_
        · intro x hx hy; simp only [List.mem_map, List.mem_singleton] at hx hy
          rcases hx with ⟨c, _, rfl⟩; cases hy
      · intro x hx hy; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
        rcases hy with ⟨c, _, rfl⟩
        rcases hx with ⟨c', _, h⟩ | h <;> cases h
    · intro x hx hy; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with (⟨c, _, h⟩ | h) | ⟨c, _, h⟩ <;> cases h
  · intro x hx hy; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
    rcases hy with ⟨c, _, rfl⟩
    rcases hx with ((⟨c', _, h⟩ | h) | ⟨c', _, h⟩) | h <;> cases h
lemma thetaInactiveList_nodup (s : ℕ) (t : Fin 15) : (thetaInactiveList s t).Nodup := by
  unfold thetaInactiveList
  refine List.Nodup.append ?_ ((finIncList_nodup s).map (fun _ _ h => by cases h; rfl)) ?_
  · refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
    · refine List.Nodup.append ?_ ((finDecList_nodup s).map (fun _ _ h => by cases h; rfl)) ?_
      · refine List.Nodup.append ((finIncList_nodup s).map (fun _ _ h => by cases h; rfl))
          (List.nodup_singleton _) ?_
        · intro x hx hy; simp only [List.mem_map, List.mem_singleton] at hx hy
          rcases hx with ⟨c, _, rfl⟩; cases hy
      · intro x hx hy; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
        rcases hy with ⟨c, _, rfl⟩
        rcases hx with ⟨c', _, h⟩ | h <;> cases h
    · intro x hx hy; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with (⟨c, _, h⟩ | h) | ⟨c, _, h⟩ <;> cases h
  · intro x hx hy; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
    rcases hy with ⟨c, _, rfl⟩
    rcases hx with ((⟨c', _, h⟩ | h) | ⟨c', _, h⟩) | h <;> cases h
lemma hInactiveList_nodup (s : ℕ) : (hInactiveList s).Nodup := by
  have hflat : ((finIncList 15).flatMap (thetaInactiveList s)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => thetaInactiveList_nodup s t, ?_⟩
    exact (finIncList_nodup 15).imp_of_mem fun {t₁ t₂} _ _ hne x hx₁ hx₂ => by
      rw [mem_thetaInactiveList_iff] at hx₁ hx₂
      rcases hx₁ with ⟨b₁, rfl⟩ | ⟨r₁, c₁, rfl⟩ <;> rcases hx₂ with ⟨b₂, h⟩ | ⟨r₂, c₂, h⟩
      · cases h; exact hne rfl
      · cases h
      · cases h
      · cases h; exact hne rfl
  unfold hInactiveList
  refine List.Nodup.append ?_ ((finIncList_nodup (s + 1)).map (fun _ _ h => by cases h; rfl)) ?_
  · refine List.Nodup.append ?_ hflat ?_
    · refine List.Nodup.append ((finIncList_nodup (s + 1)).map (fun _ _ h => by cases h; rfl))
        (List.nodup_singleton _) ?_
      · intro x hx hy; simp only [List.mem_map, List.mem_singleton] at hx hy
        rcases hx with ⟨c, _, rfl⟩; cases hy
    · intro x hx hy
      simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_flatMap] at hx hy
      rcases hy with ⟨t, _, ht⟩
      rw [mem_thetaInactiveList_iff] at ht
      rcases hx with ⟨c, _, rfl⟩ | rfl <;> rcases ht with ⟨b, h⟩ | ⟨r, c', h⟩ <;> cases h
  · intro x hx hy
    simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_flatMap] at hx hy
    rcases hy with ⟨c, _, rfl⟩
    rcases hx with (⟨c', _, h⟩ | h) | ⟨t, _, ht⟩
    · cases h
    · cases h
    · rw [mem_thetaInactiveList_iff] at ht
      rcases ht with ⟨b, h⟩ | ⟨r, c', h⟩ <;> cases h
lemma mem_hInactiveList (s : ℕ) (v : HV s) : v ∈ hInactiveList s := by
  simp only [hInactiveList, List.mem_append, List.mem_map, List.mem_singleton, List.mem_flatMap,
    finIncList, List.mem_finRange, true_and]
  cases v with
  | leftPath x => exact Or.inl (Or.inl (Or.inl ⟨x, rfl⟩))
  | rightPath x => exact Or.inr ⟨x, rfl⟩
  | wVert => exact Or.inl (Or.inl (Or.inr rfl))
  | branch t b => exact Or.inl (Or.inr ⟨t, mem_thetaInactiveList_iff.mpr (Or.inl ⟨b, rfl⟩)⟩)
  | mid t r c => exact Or.inl (Or.inr ⟨t, mem_thetaInactiveList_iff.mpr (Or.inr ⟨r, c, rfl⟩)⟩)
lemma thetaActiveList_isChain (s : ℕ) (hs : 3 ≤ s) (t : Fin 15) :
    (thetaActiveList s t).IsChain (HAdj s hs) := by
  have hs0 : 0 < s := by omega
  have hmap_inc : ∀ r : Fin 3, ((finIncList s).map (HV.mid t r)).IsChain (HAdj s hs) := fun r =>
    isChain_map (finIncList_isChain s) (fun hxy => Or.inl (Or.inl ⟨rfl, rfl, hxy⟩))
  have hmap_dec : ∀ r : Fin 3, ((finDecList s).map (HV.mid t r)).IsChain (HAdj s hs) := fun r =>
    isChain_map (finDecList_isChain s) (fun hxy => Or.inr (Or.inl ⟨rfl, rfl, hxy⟩))
  have hne_dec : ((finDecList s).map (HV.mid t 1)) ≠ [] := by simp [finDecList]; omega
  unfold thetaActiveList
  refine isChain_append_of_adj ?_ (hmap_inc 0) ?_
  · refine isChain_append_of_adj ?_ (List.isChain_singleton _) ?_
    · refine isChain_append_of_adj ?_ (hmap_dec 1) ?_
      · refine isChain_append_of_adj (hmap_inc 2) (List.isChain_singleton _) ?_
        · intro _ _
          simp only [List.getLast_map, finIncList_getLast hs0, List.head_cons]
          exact Or.inl ⟨rfl, rfl⟩
      · intro _ _
        simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_map, finDecList_head hs0]
        exact Or.inr ⟨rfl, rfl⟩
    · intro _ _
      rw [List.getLast_append_of_ne_nil _ hne_dec, List.getLast_map, finDecList_getLast hs0, List.head_cons]
      exact Or.inr ⟨rfl, rfl⟩
  · intro _ _
    simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
      List.head_map, finIncList_head hs0]
    exact Or.inl ⟨rfl, rfl⟩
lemma thetaInactiveList_isChain (s : ℕ) (hs : 3 ≤ s) (t : Fin 15) :
    (thetaInactiveList s t).IsChain (HAdj s hs) := by
  have hs0 : 0 < s := by omega
  have hmap_inc : ∀ r : Fin 3, ((finIncList s).map (HV.mid t r)).IsChain (HAdj s hs) := fun r =>
    isChain_map (finIncList_isChain s) (fun hxy => Or.inl (Or.inl ⟨rfl, rfl, hxy⟩))
  have hmap_dec : ∀ r : Fin 3, ((finDecList s).map (HV.mid t r)).IsChain (HAdj s hs) := fun r =>
    isChain_map (finDecList_isChain s) (fun hxy => Or.inr (Or.inl ⟨rfl, rfl, hxy⟩))
  have hne_dec : ((finDecList s).map (HV.mid t 1)) ≠ [] := by simp [finDecList]; omega
  unfold thetaInactiveList
  refine isChain_append_of_adj ?_ (hmap_inc 2) ?_
  · refine isChain_append_of_adj ?_ (List.isChain_singleton _) ?_
    · refine isChain_append_of_adj ?_ (hmap_dec 1) ?_
      · refine isChain_append_of_adj (hmap_inc 0) (List.isChain_singleton _) ?_
        · intro _ _
          simp only [List.getLast_map, finIncList_getLast hs0, List.head_cons]
          exact Or.inl ⟨rfl, rfl⟩
      · intro _ _
        simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_map, finDecList_head hs0]
        exact Or.inr ⟨rfl, rfl⟩
    · intro _ _
      rw [List.getLast_append_of_ne_nil _ hne_dec, List.getLast_map, finDecList_getLast hs0, List.head_cons]
      exact Or.inr ⟨rfl, rfl⟩
  · intro _ _
    simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton,
      List.head_map, finIncList_head hs0]
    exact Or.inl ⟨rfl, rfl⟩
lemma thetaActiveList_ne_nil (s : ℕ) (t : Fin 15) : thetaActiveList s t ≠ [] := by
  intro h; have := congrArg List.length h
  rw [thetaActiveList_length, List.length_nil] at this; omega
lemma thetaInactiveList_ne_nil (s : ℕ) (t : Fin 15) : thetaInactiveList s t ≠ [] := by
  intro h; have := congrArg List.length h
  rw [thetaInactiveList_length, List.length_nil] at this; omega
lemma thetaActiveList_head (s : ℕ) (hs : 3 ≤ s) (t : Fin 15) :
    (thetaActiveList s t).head (thetaActiveList_ne_nil s t) =
      HV.mid t 2 ⟨0, by omega⟩ := by
  have hs0 : 0 < s := by omega
  have hne : ((finIncList s).map (HV.mid t 2)) ≠ [] := by simp [finIncList]; omega
  simp only [thetaActiveList, List.append_assoc]
  rw [List.head_append_of_ne_nil hne, List.head_map, finIncList_head hs0]
lemma thetaActiveList_getLast (s : ℕ) (hs : 3 ≤ s) (t : Fin 15) :
    (thetaActiveList s t).getLast (thetaActiveList_ne_nil s t) =
      HV.mid t 0 ⟨s - 1, by omega⟩ := by
  have hs0 : 0 < s := by omega
  have hne : ((finIncList s).map (HV.mid t 0)) ≠ [] := by simp [finIncList]; omega
  simp only [thetaActiveList, List.getLast_append_of_ne_nil _ hne, List.getLast_map, finIncList_getLast hs0]
lemma thetaInactiveList_head (s : ℕ) (hs : 3 ≤ s) (t : Fin 15) :
    (thetaInactiveList s t).head (thetaInactiveList_ne_nil s t) =
      HV.mid t 0 ⟨0, by omega⟩ := by
  have hs0 : 0 < s := by omega
  have hne : ((finIncList s).map (HV.mid t 0)) ≠ [] := by simp [finIncList]; omega
  simp only [thetaInactiveList, List.append_assoc]
  rw [List.head_append_of_ne_nil hne, List.head_map, finIncList_head hs0]
lemma thetaInactiveList_getLast (s : ℕ) (hs : 3 ≤ s) (t : Fin 15) :
    (thetaInactiveList s t).getLast (thetaInactiveList_ne_nil s t) =
      HV.mid t 2 ⟨s - 1, by omega⟩ := by
  have hs0 : 0 < s := by omega
  have hne : ((finIncList s).map (HV.mid t 2)) ≠ [] := by simp [finIncList]; omega
  simp only [thetaInactiveList, List.getLast_append_of_ne_nil _ hne, List.getLast_map, finIncList_getLast hs0]
lemma hInactiveList_isChain (s : ℕ) (hs : 3 ≤ s) :
    (hInactiveList s).IsChain (HAdj s hs) := by
  have hleft : ((finIncList (s + 1)).map HV.leftPath).IsChain (HAdj s hs) :=
    isChain_map (finIncList_isChain (s + 1)) (fun hxy => Or.inl hxy)
  have hright : ((finIncList (s + 1)).map HV.rightPath).IsChain (HAdj s hs) :=
    isChain_map (finIncList_isChain (s + 1)) (fun hxy => Or.inl hxy)
  have hflat_aux : ∀ (ts : List (Fin 15)), ts.IsChain (fun a b : Fin 15 => a.val + 1 = b.val) →
      (ts.flatMap (thetaInactiveList s)).IsChain (HAdj s hs) ∧
      ∀ (hne : ts ≠ []),
        (ts.flatMap (thetaInactiveList s)).head (by
          cases ts with
          | nil => exact (hne rfl).elim
          | cons t rest =>
            simp only [List.flatMap_cons]
            intro h; have := congrArg List.length h
            rw [List.length_append, thetaInactiveList_length, List.length_nil] at this; omega) =
          HV.mid (ts.head hne) 0 ⟨0, by omega⟩ ∧
        (ts.flatMap (thetaInactiveList s)).getLast (by
          cases ts with
          | nil => exact (hne rfl).elim
          | cons t rest =>
            simp only [List.flatMap_cons]
            intro h; have := congrArg List.length h
            rw [List.length_append, thetaInactiveList_length, List.length_nil] at this; omega) =
          HV.mid (ts.getLast hne) 2 ⟨s - 1, by omega⟩ := by
    intro ts
    induction ts with
    | nil => intro _; exact ⟨List.isChain_nil, fun h => (h rfl).elim⟩
    | cons t rest ih =>
      intro hc
      have htne : thetaInactiveList s t ≠ [] := thetaInactiveList_ne_nil s t
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨thetaInactiveList_isChain s hs t, fun _ =>
          ⟨thetaInactiveList_head s hs t, thetaInactiveList_getLast s hs t⟩⟩
      | cons t' rest' =>
        have hstep : t.val + 1 = t'.val := (List.isChain_cons_cons.mp hc).1
        have ⟨hrc, hrhl⟩ := ih (List.isChain_cons_cons.mp hc).2
        have ⟨hrhead, hrlast⟩ := hrhl (List.cons_ne_nil t' rest')
        have hrne : ((t' :: rest').flatMap (thetaInactiveList s)) ≠ [] := by
          simp only [List.flatMap_cons]
          intro h; have := congrArg List.length h
          rw [List.length_append, thetaInactiveList_length, List.length_nil] at this; omega
        simp only [List.flatMap_cons] at hrhead hrlast hrne ⊢
        refine ⟨isChain_append_of_adj (thetaInactiveList_isChain s hs t) hrc ?_, fun _ => ⟨?_, ?_⟩⟩
        · intro _ _
          rw [thetaInactiveList_getLast s hs t, hrhead]
          exact Or.inl (Or.inr ⟨hstep, rfl, rfl, rfl, rfl⟩)
        · rw [List.head_append_of_ne_nil htne, thetaInactiveList_head s hs t]; rfl
        · rw [List.getLast_append_of_ne_nil _ hrne, hrlast]; rfl
  have ⟨hflat_c, hflat_hl⟩ := hflat_aux (finIncList 15) (finIncList_isChain 15)
  have h15ne : finIncList 15 ≠ [] := by simp [finIncList]
  have ⟨hflat_head, hflat_last⟩ := hflat_hl h15ne
  have hflat_ne : (finIncList 15).flatMap (thetaInactiveList s) ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_flatMap, List.length_nil] at this
    have hsum : ((finIncList 15).map (fun t => (thetaInactiveList s t).length)).sum = 15 * (3 * s + 2) := by
      simp [thetaInactiveList_length, finIncList]; ring
    omega
  unfold hInactiveList
  refine isChain_append_of_adj ?_ hright ?_
  · refine isChain_append_of_adj ?_ hflat_c ?_
    · refine isChain_append_of_adj hleft (List.isChain_singleton _) ?_
      · intro _ _
        simp only [List.getLast_map, finIncList_getLast (Nat.succ_pos s), List.head_cons]
        exact Or.inl (by simp [HDir])
    · intro _ _
      simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
      rw [hflat_head, finIncList_head (by norm_num)]
      exact Or.inl ⟨rfl, rfl, rfl⟩
  · intro _ _
    rw [List.getLast_append_of_ne_nil _ hflat_ne, hflat_last, finIncList_getLast (by norm_num),
      List.head_map, finIncList_head (Nat.succ_pos s)]
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
def blockSeg (s : ℕ) (bothActive swapped b : Bool) (ℓ : Fin 16) : List (BV s) :=
  if h0 : ℓ.val = 0 then
    if !bothActive then
      ((finDecList (s + 1)).map (fun x => BV.side b (HV.leftPath x))) ++
      [BV.clique 0] ++
      ((finIncList s).map BV.midPath) ++
      [BV.clique 1] ++
      ((hInactiveList s).map (BV.side (!b))) ++
      [BV.clique 2] ++
      ((finDecList (s + 1)).map (fun x => BV.side b (HV.rightPath x)))
    else if !b then
      ((finDecList (s + 1)).map (fun x => BV.side false (HV.leftPath x))) ++
      [BV.clique 0] ++
      ((finIncList s).map BV.midPath) ++
      [BV.clique 1] ++
      ((finDecList (s + 1)).map (fun x => BV.side swapped (HV.rightPath x)))
    else
      ((finDecList (s + 1)).map (fun x => BV.side true (HV.leftPath x))) ++
      [BV.clique 2] ++
      ((finDecList (s + 1)).map (fun x => BV.side (!swapped) (HV.rightPath x)))
  else
    (thetaActiveList s ⟨ℓ.val - 1, by omega⟩).map (BV.side b)
lemma blockSeg_ne_nil (s : ℕ) (hs : 3 ≤ s) (bothActive swapped b : Bool) (ℓ : Fin 16) :
    blockSeg s bothActive swapped b ℓ ≠ [] := by
  unfold blockSeg
  split_ifs
  · intro h; have := congrArg List.length h; simp [finDecList_length] at this
  · intro h; have := congrArg List.length h; simp [finDecList_length] at this
  · intro h; have := congrArg List.length h; simp [finDecList_length] at this
  · intro h; have := congrArg List.length h
    rw [List.length_map, thetaActiveList_length, List.length_nil] at this; omega
lemma blockSeg_head (s : ℕ) (hs : 3 ≤ s) (bothActive swapped b : Bool) (ℓ : Fin 16) :
    (blockSeg s bothActive swapped b ℓ).head (blockSeg_ne_nil s hs bothActive swapped b ℓ) =
      BV.side b (aPort s hs ℓ) := by
  unfold blockSeg aPort
  by_cases h0 : ℓ.val = 0
  · simp only [h0, ↓reduceDIte]
    have hne : ∀ c : Bool, ((finDecList (s + 1)).map (fun x => BV.side c (HV.leftPath x))) ≠ [] := by
      intro c; simp [finDecList]
    cases bothActive
    · simp only [Bool.not_false, ↓reduceIte]
      rw [List.head_append_of_ne_nil (by simp [hne]), List.head_append_of_ne_nil (by simp [hne]),
        List.head_append_of_ne_nil (by simp [hne]), List.head_append_of_ne_nil (by simp [hne]),
        List.head_append_of_ne_nil (by simp [hne]), List.head_append_of_ne_nil (hne b),
        List.head_map, finDecList_head (Nat.succ_pos s)]
      simp
    · cases b
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        rw [List.head_append_of_ne_nil (by simp [hne]), List.head_append_of_ne_nil (by simp [hne]),
          List.head_append_of_ne_nil (by simp [hne]), List.head_append_of_ne_nil (hne false),
          List.head_map, finDecList_head (Nat.succ_pos s)]
        simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [List.head_append_of_ne_nil (by simp [hne]), List.head_append_of_ne_nil (hne true),
          List.head_map, finDecList_head (Nat.succ_pos s)]
        simp
  · simp only [h0, ↓reduceDIte, List.head_map, thetaActiveList_head s hs]
lemma blockSeg_getLast (s : ℕ) (hs : 3 ≤ s) (bothActive swapped b : Bool) (ℓ : Fin 16) :
    (blockSeg s bothActive swapped b ℓ).getLast (blockSeg_ne_nil s hs bothActive swapped b ℓ) =
      BV.side (if ℓ.val = 0 ∧ bothActive ∧ swapped then !b else b) (bPort s hs ℓ) := by
  unfold blockSeg bPort
  by_cases h0 : ℓ.val = 0
  · simp only [h0, ↓reduceDIte, true_and]
    have hne : ∀ c : Bool, ((finDecList (s + 1)).map (fun x => BV.side c (HV.rightPath x))) ≠ [] := by
      intro c; simp [finDecList]
    cases bothActive
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_and]
      rw [List.getLast_append_of_ne_nil _ (hne b), List.getLast_map, finDecList_getLast (Nat.succ_pos s)]
    · cases b <;> cases swapped <;>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and, and_true,
          and_false]
      · rw [List.getLast_append_of_ne_nil _ (hne false), List.getLast_map, finDecList_getLast (Nat.succ_pos s)]
      · rw [List.getLast_append_of_ne_nil _ (hne true), List.getLast_map, finDecList_getLast (Nat.succ_pos s)]
      · rw [List.getLast_append_of_ne_nil _ (hne true), List.getLast_map, finDecList_getLast (Nat.succ_pos s)]
      · rw [List.getLast_append_of_ne_nil _ (hne false), List.getLast_map, finDecList_getLast (Nat.succ_pos s)]
  · simp only [h0, ↓reduceDIte, false_and, ↓reduceIte, List.getLast_map, thetaActiveList_getLast s hs]
lemma blockSeg_isChain (s : ℕ) (hs : 3 ≤ s) (bothActive swapped b : Bool) (ℓ : Fin 16) :
    (blockSeg s bothActive swapped b ℓ).IsChain (BAdj s hs) := by
  have hdecL : ∀ c : Bool, ((finDecList (s + 1)).map (fun x => BV.side c (HV.leftPath x))).IsChain (BAdj s hs) :=
    fun c => isChain_map (finDecList_isChain (s + 1)) (fun hab => ⟨rfl, Or.inr hab⟩)
  have hdecR : ∀ c : Bool, ((finDecList (s + 1)).map (fun x => BV.side c (HV.rightPath x))).IsChain (BAdj s hs) :=
    fun c => isChain_map (finDecList_isChain (s + 1)) (fun hab => ⟨rfl, Or.inr hab⟩)
  have hmid : ((finIncList s).map BV.midPath).IsChain (BAdj s hs) :=
    isChain_map (finIncList_isChain s) (fun hab => Or.inl hab)
  have hinact : ∀ c : Bool, ((hInactiveList s).map (BV.side c)).IsChain (BAdj s hs) :=
    fun c => isChain_map (hInactiveList_isChain s hs) (fun hab => ⟨rfl, hab⟩)
  have hclique_L : ∀ (z : Fin 3) (v : BV s), (∀ z', v ≠ BV.clique z') → BAdj s hs (BV.clique z) v := by
    intro z v hv; cases v with
    | clique z' => exact (hv z' rfl).elim
    | side _ _ => trivial
    | midPath _ => trivial
  have hclique_R : ∀ (v : BV s) (z : Fin 3), (∀ z', v ≠ BV.clique z') → BAdj s hs v (BV.clique z) := by
    intro v z hv; exact BAdj_symm s hs (hclique_L z v hv)
  have hne_mid : ((finIncList s).map BV.midPath) ≠ [] := by simp [finIncList]; omega
  have hne_inact : ∀ c : Bool, ((hInactiveList s).map (BV.side c)) ≠ [] := by
    intro c h; have := congrArg List.length h
    rw [List.length_map, hInactiveList_length, List.length_nil] at this; omega
  unfold blockSeg
  split_ifs with h0 h1 h2
  · refine isChain_append_of_adj ?_ (hdecR b) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, List.head_map]; trivial)
    refine isChain_append_of_adj ?_ (List.isChain_singleton _) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (hne_inact (!b)), List.getLast_map, List.head_cons]; trivial)
    refine isChain_append_of_adj ?_ (hinact (!b)) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, List.head_map]; trivial)
    refine isChain_append_of_adj ?_ (List.isChain_singleton _) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hne_mid, List.getLast_map, List.head_cons]; trivial)
    refine isChain_append_of_adj ?_ hmid (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, List.head_map]; trivial)
    refine isChain_append_of_adj (hdecL b) (List.isChain_singleton _) (fun _ _ => by
      rw [List.getLast_map, List.head_cons]; trivial)
  · refine isChain_append_of_adj ?_ (hdecR swapped) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, List.head_map]; trivial)
    refine isChain_append_of_adj ?_ (List.isChain_singleton _) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ hne_mid, List.getLast_map, List.head_cons]; trivial)
    refine isChain_append_of_adj ?_ hmid (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, List.head_map]; trivial)
    refine isChain_append_of_adj (hdecL false) (List.isChain_singleton _) (fun _ _ => by
      rw [List.getLast_map, List.head_cons]; trivial)
  · refine isChain_append_of_adj ?_ (hdecR (!swapped)) (fun _ _ => by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton, List.head_map]; trivial)
    refine isChain_append_of_adj (hdecL true) (List.isChain_singleton _) (fun _ _ => by
      rw [List.getLast_map, List.head_cons]; trivial)
  · exact isChain_map (thetaActiveList_isChain s hs ⟨ℓ.val - 1, by omega⟩) (fun hab => ⟨rfl, hab⟩)
lemma blockSeg_nodup (s : ℕ) (bothActive swapped b : Bool) (ℓ : Fin 16) :
    (blockSeg s bothActive swapped b ℓ).Nodup := by
  have hndL : ∀ c : Bool, ((finDecList (s + 1)).map (fun x => BV.side c (HV.leftPath x))).Nodup :=
    fun c => (finDecList_nodup (s + 1)).map (fun _ _ h => by cases h; rfl)
  have hndR : ∀ c : Bool, ((finDecList (s + 1)).map (fun x => BV.side c (HV.rightPath x))).Nodup :=
    fun c => (finDecList_nodup (s + 1)).map (fun _ _ h => by cases h; rfl)
  have hndM : ((finIncList s).map BV.midPath).Nodup :=
    (finIncList_nodup s).map (fun _ _ h => by cases h; rfl)
  have hndI : ∀ c : Bool, ((hInactiveList s).map (BV.side c)).Nodup :=
    fun c => (hInactiveList_nodup s).map (fun _ _ h => by cases h; rfl)
  unfold blockSeg
  split_ifs with h0 h1 h2
  · refine List.Nodup.append ?_ (hndR b) (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with (((((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h)
      · cases h
      · cases h
      · cases h
      · cases h
      · injection h with hb _; cases b <;> cases hb
      · cases h)
    refine List.Nodup.append ?_ (List.nodup_singleton _) (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with ((((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> cases h)
    refine List.Nodup.append ?_ (hndI (!b)) (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with (((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h)
      · injection h with hb _; cases b <;> cases hb
      · cases h
      · cases h
      · cases h)
    refine List.Nodup.append ?_ (List.nodup_singleton _) (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) <;> cases h)
    refine List.Nodup.append ?_ hndM (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | h <;> cases h)
    refine List.Nodup.append (hndL b) (List.nodup_singleton _) (fun x hx hy => by
      simp only [List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with ⟨_, _, h⟩; cases h)
  · refine List.Nodup.append ?_ (hndR swapped) (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with (((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h) <;> cases h)
    refine List.Nodup.append ?_ (List.nodup_singleton _) (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) <;> cases h)
    refine List.Nodup.append ?_ hndM (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | h <;> cases h)
    refine List.Nodup.append (hndL false) (List.nodup_singleton _) (fun x hx hy => by
      simp only [List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with ⟨_, _, h⟩; cases h)
  · refine List.Nodup.append ?_ (hndR (!swapped)) (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | h
      · injection h with _ hv; cases hv
      · cases h)
    refine List.Nodup.append (hndL true) (List.nodup_singleton _) (fun x hx hy => by
      simp only [List.mem_map, List.mem_singleton] at hx hy; subst hy
      rcases hx with ⟨_, _, h⟩; cases h)
  · exact (thetaActiveList_nodup s ⟨ℓ.val - 1, by omega⟩).map (fun _ _ h => by cases h; rfl)
lemma blockSeg_disjoint_single (s : ℕ) (swapped b : Bool) {ℓ₁ ℓ₂ : Fin 16} (hne : ℓ₁ ≠ ℓ₂) :
    List.Disjoint (blockSeg s false swapped b ℓ₁) (blockSeg s false swapped b ℓ₂) := by
  intro x hx₁ hx₂
  unfold blockSeg at hx₁ hx₂
  by_cases h1 : ℓ₁.val = 0 <;> by_cases h2 : ℓ₂.val = 0 <;> simp only [h1, h2, ↓reduceDIte] at hx₁ hx₂
  · exact hne (Fin.ext (by omega))
  · simp only [Bool.not_false, ↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton] at hx₁ hx₂
    rcases hx₂ with ⟨v, hv, rfl⟩
    rw [mem_thetaActiveList_iff] at hv
    rcases hx₁ with ((((((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
    · injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h')
    · cases h
    · cases h
    · cases h
    · injection h with hb _; cases b <;> cases hb
    · cases h
    · injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h')
  · simp only [Bool.not_false, ↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton] at hx₁ hx₂
    rcases hx₁ with ⟨v, hv, rfl⟩
    rw [mem_thetaActiveList_iff] at hv
    rcases hx₂ with ((((((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
    · injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h')
    · cases h
    · cases h
    · cases h
    · injection h with hb _; cases b <;> cases hb
    · cases h
    · injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h')
  · simp only [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases hx₂ with ⟨v₂, hv₂, h⟩
    injection h with _ hv
    subst hv
    rw [mem_thetaActiveList_iff] at hv₁ hv₂
    rcases hv₁ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hv₂ with ⟨_, h'⟩ | ⟨_, _, h'⟩
    · injection h' with ht _; have := congrArg Fin.val ht; dsimp only at this; exact hne (Fin.ext (by omega))
    · cases h'
    · cases h'
    · injection h' with ht _ _; have := congrArg Fin.val ht; dsimp only at this; exact hne (Fin.ext (by omega))
lemma blockSeg_disjoint_both (s : ℕ) (swapped : Bool) {b₁ b₂ : Bool} {ℓ₁ ℓ₂ : Fin 16}
    (hne : (b₁, ℓ₁) ≠ (b₂, ℓ₂)) :
    List.Disjoint (blockSeg s true swapped b₁ ℓ₁) (blockSeg s true swapped b₂ ℓ₂) := by
  intro x hx₁ hx₂
  unfold blockSeg at hx₁ hx₂
  by_cases h1 : ℓ₁.val = 0 <;> by_cases h2 : ℓ₂.val = 0 <;> simp only [h1, h2, ↓reduceDIte] at hx₁ hx₂
  · have hℓeq : ℓ₁ = ℓ₂ := Fin.ext (h1.trans h2.symm)
    have hb : b₁ ≠ b₂ := fun hb => hne (Prod.ext hb hℓeq)
    cases b₁ <;> cases b₂
    · exact hb rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.mem_append, List.mem_map, List.mem_singleton] at hx₁ hx₂
      rcases hx₁ with ((((⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩) | rfl) | ⟨_, _, rfl⟩) <;>
        rcases hx₂ with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩)
      all_goals first
        | (injection h with hsw hv; cases swapped <;> (try cases hsw); try cases hv)
        | (injection h with hc; exact absurd hc (by decide))
        | cases h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.mem_append, List.mem_map, List.mem_singleton] at hx₁ hx₂
      rcases hx₂ with ((((⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩) | rfl) | ⟨_, _, rfl⟩) <;>
        rcases hx₁ with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩)
      all_goals first
        | (injection h with hsw hv; cases swapped <;> (try cases hsw); try cases hv)
        | (injection h with hc; exact absurd hc (by decide))
        | cases h
    · exact hb rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hx₁ hx₂
    rcases hx₂ with ⟨v, hv, rfl⟩
    rw [mem_thetaActiveList_iff] at hv
    cases b₁ <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.mem_append, List.mem_map, List.mem_singleton] at hx₁
    · rcases hx₁ with ((((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      all_goals first
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h'))
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [← h'] at h''; cases h''))
        | cases h
    · rcases hx₁ with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩)
      all_goals first
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h'))
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [← h'] at h''; cases h''))
        | cases h
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨v, hv, rfl⟩
    rw [mem_thetaActiveList_iff] at hv
    cases b₂ <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.mem_append, List.mem_map, List.mem_singleton] at hx₂
    · rcases hx₂ with ((((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      all_goals first
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h'))
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [← h'] at h''; cases h''))
        | cases h
    · rcases hx₂ with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩)
      all_goals first
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [h''] at h'; cases h'))
        | (injection h with _ h'; rcases hv with ⟨_, h''⟩ | ⟨_, _, h''⟩ <;> (rw [← h'] at h''; cases h''))
        | cases h
  · simp only [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases hx₂ with ⟨v₂, hv₂, h⟩
    injection h with hb hv
    subst hb; subst hv
    rw [mem_thetaActiveList_iff] at hv₁ hv₂
    rcases hv₁ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hv₂ with ⟨_, h'⟩ | ⟨_, _, h'⟩
    · injection h' with ht _
      have htv : ℓ₁.val - 1 = ℓ₂.val - 1 := congrArg Fin.val ht
      have hℓeq : ℓ₁ = ℓ₂ := Fin.ext (by omega)
      exact hne (Prod.ext rfl hℓeq)
    · cases h'
    · cases h'
    · injection h' with ht _ _
      have htv : ℓ₁.val - 1 = ℓ₂.val - 1 := congrArg Fin.val ht
      have hℓeq : ℓ₁ = ℓ₂ := Fin.ext (by omega)
      exact hne (Prod.ext rfl hℓeq)
lemma sum_blockSeg_length_single (s : ℕ) (swapped b : Bool) :
    ∑ ℓ : Fin 16, (blockSeg s false swapped b ℓ).length = WVal s - 1 := by
  have h0 : (blockSeg s false swapped b 0).length = 50 * s + 38 := by
    simp [blockSeg, finDecList_length, finIncList_length, hInactiveList_length]; ring
  have hpos : ∀ ℓ : Fin 16, ℓ ≠ 0 → (blockSeg s false swapped b ℓ).length = 3 * s + 2 := by
    intro ℓ hne
    have hval : ℓ.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [blockSeg, hval, thetaActiveList_length]
  rw [← Finset.add_sum_erase Finset.univ (fun ℓ : Fin 16 => (blockSeg s false swapped b ℓ).length) (Finset.mem_univ (0 : Fin 16)), h0]
  have hrest : ∑ ℓ ∈ (Finset.univ : Finset (Fin 16)).erase 0, (blockSeg s false swapped b ℓ).length =
      15 * (3 * s + 2) := by
    rw [Finset.sum_congr rfl (fun ℓ hℓ => hpos ℓ (Finset.ne_of_mem_erase hℓ)),
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hrest, WVal]; omega
lemma sum_blockSeg_length_both (s : ℕ) (swapped : Bool) :
    ∑ b : Bool, ∑ ℓ : Fin 16, (blockSeg s true swapped b ℓ).length = WVal s - 2 := by
  have hf0 : (blockSeg s true swapped false 0).length = 3 * s + 4 := by
    simp [blockSeg, finDecList_length, finIncList_length]; ring
  have ht0 : (blockSeg s true swapped true 0).length = 2 * s + 3 := by
    simp [blockSeg, finDecList_length]; ring
  have hpos : ∀ (b : Bool) (ℓ : Fin 16), ℓ ≠ 0 → (blockSeg s true swapped b ℓ).length = 3 * s + 2 := by
    intro b ℓ hne
    have hval : ℓ.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [blockSeg, hval, thetaActiveList_length]
  have hcard15 : ((Finset.univ : Finset (Fin 16)).erase 0).card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_b : ∀ b : Bool, ∑ ℓ : Fin 16, (blockSeg s true swapped b ℓ).length =
      (blockSeg s true swapped b 0).length + 15 * (3 * s + 2) := by
    intro b
    have hrest : ∑ ℓ ∈ (Finset.univ : Finset (Fin 16)).erase 0, (blockSeg s true swapped b ℓ).length =
        15 * (3 * s + 2) := by
      rw [Finset.sum_congr rfl (fun ℓ hℓ => hpos b ℓ (Finset.ne_of_mem_erase hℓ)),
        Finset.sum_const, smul_eq_mul, hcard15]
    rw [← Finset.add_sum_erase Finset.univ (fun ℓ : Fin 16 => (blockSeg s true swapped b ℓ).length) (Finset.mem_univ (0 : Fin 16)), hrest]
  rw [Fintype.sum_bool, hsum_b true, hsum_b false, hf0, ht0, WVal]
  omega
lemma blockSeg_split_midPath (s : ℕ) (hs : 3 ≤ s) (bothActive swapped b : Bool)
    (hb : bothActive = false ∨ b = false) :
    ∃ (pref suff : List (BV s)),
      blockSeg s bothActive swapped b 0 =
        pref ++ [BV.midPath ⟨1, by omega⟩, BV.midPath ⟨2, by omega⟩] ++ suff := by
  have hmid_split : ∃ (p1 p2 : List (BV s)),
      (finIncList s).map BV.midPath = p1 ++ [BV.midPath ⟨1, by omega⟩, BV.midPath ⟨2, by omega⟩] ++ p2 := by
    refine ⟨[BV.midPath ⟨0, by omega⟩],
      (List.finRange (s - 3)).map (fun j => BV.midPath ⟨j.val + 3, by omega⟩), ?_⟩
    apply List.ext_getElem
    · simp [finIncList]; omega
    · intro i hi1 hi2
      rcases i with _ | _ | _ | i
      · simp [finIncList]
      · simp [finIncList]
      · simp [finIncList]
      · simp only [finIncList, List.getElem_map, List.getElem_finRange, List.cons_append,
          List.nil_append, List.getElem_cons_succ]
        congr 1
  rcases hmid_split with ⟨p1, p2, hp⟩
  unfold blockSeg
  simp only [Fin.val_zero, ↓reduceDIte]
  rcases hb with rfl | rfl
  · simp only [Bool.not_false, ↓reduceIte]
    rw [hp]
    refine ⟨((finDecList (s + 1)).map (fun x => BV.side b (HV.leftPath x))) ++ [BV.clique 0] ++ p1,
      p2 ++ [BV.clique 1] ++ ((hInactiveList s).map (BV.side (!b))) ++ [BV.clique 2] ++
        ((finDecList (s + 1)).map (fun x => BV.side b (HV.rightPath x))), ?_⟩
    simp [List.append_assoc]
  · cases bothActive
    · simp only [Bool.not_false, ↓reduceIte]
      rw [hp]
      refine ⟨((finDecList (s + 1)).map (fun x => BV.side false (HV.leftPath x))) ++ [BV.clique 0] ++ p1,
        p2 ++ [BV.clique 1] ++ ((hInactiveList s).map (BV.side true)) ++ [BV.clique 2] ++
          ((finDecList (s + 1)).map (fun x => BV.side false (HV.rightPath x))), ?_⟩
      simp [List.append_assoc]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [hp]
      refine ⟨((finDecList (s + 1)).map (fun x => BV.side false (HV.leftPath x))) ++ [BV.clique 0] ++ p1,
        p2 ++ [BV.clique 1] ++ ((finDecList (s + 1)).map (fun x => BV.side swapped (HV.rightPath x))), ?_⟩
      simp [List.append_assoc]
lemma obs_4_5 {m k W : ℕ} (hWeven : 2 ∣ W) (hm_eq : 2 * (m - 1) = (4 * k - 1) * W)
    (hk : 1 ≤ k) (hm4k : 4 * k ≤ m) (X : Finset (Fin m)) :
    let x := X.card
    2 * ∑ u ∈ (Finset.univ : Finset (Pair m)).filter (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X),
          (W - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)))
      + W * ((x : ℤ) - 2 * k).natAbs ^ 2
      = W * (m * (m - 4 * k) + 4 * k ^ 2) := by
  intro x
  let A := (Finset.univ : Finset (Pair m)).filter (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X)
  let B := (Finset.univ : Finset (Pair m)).filter (fun u => u.1.1 ∈ X ∧ u.1.2 ∈ X)
  have hAB : A.card + B.card = Fintype.card (Pair m) := by
    have h1 := card_filter_add_not (Finset.univ : Finset (Pair m)) (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X)
    have hB : (Finset.univ.filter (fun u : Pair m => ¬ (u.1.1 ∉ X ∨ u.1.2 ∉ X))) = B := by
      ext u; simp [B]
    rw [hB] at h1; simpa [A] using h1
  have hBcard : 2 * B.card = x * (x - 1) := by
    let S := (X ×ˢ X).filter (fun p => p.1 ≠ p.2)
    have hS : S.card = x * (x - 1) := by
      have hdiag : ((X ×ˢ X).filter (fun p => p.1 = p.2)).card = x := by
        have : (X ×ˢ X).filter (fun p => p.1 = p.2) = X.image (fun a => (a, a)) := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨c, hc, h1, h2⟩ => ⟨⟨h1 ▸ hc, h2 ▸ hc⟩, h1.symm.trans h2⟩⟩
        rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      have htot := card_filter_add_not (X ×ˢ X) (fun p => p.1 = p.2)
      rw [Finset.card_product, hdiag] at htot
      have h1 : S.card + x = x * x := by simpa [S, add_comm] using htot
      cases hx : x with
      | zero => simp [S, hx] at h1 ⊢; omega
      | succ r => rw [hx] at h1; simp only [Nat.add_sub_cancel]; nlinarith
    let Slt := (X ×ˢ X).filter (fun p => p.1 < p.2)
    let Sgt := (X ×ˢ X).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
    have hunion : Slt ∪ Sgt = S := by
      ext ⟨a, b⟩
      simp only [Slt, Sgt, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩)
        · exact ⟨h, ne_of_lt hlt⟩
        · exact ⟨h, ne_of_gt hgt⟩
      · rintro ⟨h, hne⟩
        rcases lt_trichotomy a b with h1 | rfl | h1
        · exact Or.inl ⟨h, h1⟩
        · exact (hne rfl).elim
        · exact Or.inr ⟨h, h1⟩
    have hswap : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
        (fun p₁ _ p₂ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        (fun p hp => ⟨(p.2, p.1), by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, by simp⟩)
    have hB_Slt : B.card = Slt.card := by
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => by simp only [B, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢; exact ⟨hu, u.2⟩)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun p hp => by simp only [Slt, Finset.mem_filter, Finset.mem_product] at hp; exact ⟨⟨p, hp.2⟩, by simp [B, hp.1], rfl⟩)
    rw [hB_Slt, ← hS, ← hunion, Finset.card_union_of_disjoint hdisj, hswap]; ring
  have h2A : 2 * A.card = m * (m - 1) - x * (x - 1) := by
    have hpair : 2 * Fintype.card (Pair m) = m * (m - 1) := by
      rw [card_pair]
      have heven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      exact Nat.mul_div_cancel' heven
    omega
  have hind : ∑ u ∈ A, ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) =
      (m - x) * (m - 1) := by
    have hA_all : ∑ u ∈ A, ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) =
        ∑ u : Pair m, ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u _ hu
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hu
      simp [hu.1, hu.2]
    rw [hA_all]
    have hdouble : ∑ u : Pair m, ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) =
        ∑ i ∈ (Finset.univ : Finset (Fin m)) \ X,
          (Finset.univ.filter (fun u : Pair m => u.1.1 = i ∨ u.1.2 = i)).card := by
      have h1 : ∀ u : Pair m,
          (if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0) =
          ∑ i ∈ (Finset.univ : Finset (Fin m)) \ X, if (u.1.1 = i ∨ u.1.2 = i) then 1 else 0 := by
        intro u
        have hne : u.1.1 ≠ u.1.2 := ne_of_lt u.2
        have hsplit : ∀ i ∈ (Finset.univ : Finset (Fin m)) \ X,
            (if u.1.1 = i ∨ u.1.2 = i then 1 else 0) =
            (if u.1.1 = i then 1 else 0) + (if u.1.2 = i then 1 else 0) := by
          intro i _
          by_cases h1 : u.1.1 = i <;> by_cases h2 : u.1.2 = i <;> simp [h1, h2]
          exact (hne (h1.trans h2.symm)).elim
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        congr 1
        · by_cases h1 : u.1.1 ∉ X
          · rw [if_pos h1, Finset.sum_eq_single u.1.1]
            · simp
            · intro i _ hi; simp [Ne.symm hi]
            · intro hnot; exact (hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩)).elim
          · rw [if_neg h1, Finset.sum_eq_zero]
            intro i hi; simp only [Finset.mem_sdiff] at hi
            have : u.1.1 ≠ i := fun heq => hi.2 (heq ▸ not_not.mp h1)
            simp [this]
        · by_cases h2 : u.1.2 ∉ X
          · rw [if_pos h2, Finset.sum_eq_single u.1.2]
            · simp
            · intro i _ hi; simp [Ne.symm hi]
            · intro hnot; exact (hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩)).elim
          · rw [if_neg h2, Finset.sum_eq_zero]
            intro i hi; simp only [Finset.mem_sdiff] at hi
            have : u.1.2 ≠ i := fun heq => hi.2 (heq ▸ not_not.mp h2)
            simp [this]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_filter]
    rw [hdouble]
    have hdeg : ∀ i : Fin m, (Finset.univ.filter (fun u : Pair m => u.1.1 = i ∨ u.1.2 = i)).card = m - 1 := by
      intro i
      let f : Other m i → Pair m := fun j => mkPair i j.1 j.2.symm
      have hf_inj : Function.Injective f := fun j₁ j₂ heq =>
        Subtype.ext (mkPair_inj_right i j₁.1 j₂.1 j₁.2.symm j₂.2.symm heq)
      have himg : Finset.univ.image f = Finset.univ.filter (fun u : Pair m => u.1.1 = i ∨ u.1.2 = i) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
        constructor
        · rintro ⟨j, rfl⟩; exact mem_mkPair_left i j.1 j.2.symm
        · rintro (h | h)
          · refine ⟨⟨u.1.2, by rw [← h]; exact (ne_of_lt u.2).symm⟩, ?_⟩
            unfold mkPair; simp [← h, u.2]
          · refine ⟨⟨u.1.1, by rw [← h]; exact ne_of_lt u.2⟩, ?_⟩
            unfold mkPair; simp [← h, not_lt.mpr (le_of_lt u.2)]
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      simp [Other, Fintype.card_subtype_compl]
    simp_rw [hdeg]
    rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rfl
  have hWge2 : 2 ≤ W := by
    by_contra hlt
    have hW0 : W = 0 := by rcases hWeven with ⟨q, hq⟩; omega
    rw [hW0] at hm_eq; omega
  have hsum_split : ∑ u ∈ A, (W - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0))) +
      ∑ u ∈ A, ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) = A.card * W := by
    rw [← Finset.sum_add_distrib]
    have : ∀ u ∈ A,
        W - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) +
          ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) = W := by
      intro u _
      have hle2 : (if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0) ≤ 2 := by
        split_ifs <;> omega
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have hx_le_m : x ≤ m := by
    calc x = X.card := rfl
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := by simp
  have hxx_le : x * (x - 1) ≤ m * (m - 1) :=
    Nat.mul_le_mul hx_le_m (Nat.sub_le_sub_right hx_le_m 1)
  set S_main : ℕ := ∑ u ∈ A, (W - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)))
  have h1z : (S_main : ℤ) + ((m : ℤ) - x) * ((m : ℤ) - 1) = (A.card : ℤ) * W := by
    have : S_main + (m - x) * (m - 1) = A.card * W := by rw [← hind]; exact hsum_split
    zify [hx_le_m, (by omega : 1 ≤ m)] at this
    exact this
  have h2z : 2 * (A.card : ℤ) = (m : ℤ) * ((m : ℤ) - 1) - (x : ℤ) * ((x : ℤ) - 1) := by
    have hsub_x : (x : ℤ) * ((x - 1 : ℕ) : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
      cases hx0 : x with
      | zero => simp
      | succ r => push_cast; ring
    have hsub_m : (m : ℤ) * ((m - 1 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      zify [(by omega : 1 ≤ m)]
    zify [hxx_le] at h2A
    rw [hsub_x, hsub_m] at h2A
    exact h2A
  have h3z : 2 * ((m : ℤ) - 1) = (4 * (k : ℤ) - 1) * W := by
    zify [(by omega : 1 ≤ m), (by omega : 1 ≤ 4 * k)] at hm_eq
    exact hm_eq
  have hgoal_z : 2 * (S_main : ℤ) + (W : ℤ) * ((x : ℤ) - 2 * k) ^ 2 =
      (W : ℤ) * ((m : ℤ) * ((m : ℤ) - 4 * k) + 4 * (k : ℤ) ^ 2) := by
    nlinarith
  have hgoal_z' : ((2 * S_main + W * ((x : ℤ) - 2 * k).natAbs ^ 2 : ℕ) : ℤ) =
      ((W * (m * (m - 4 * k) + 4 * k ^ 2) : ℕ) : ℤ) := by
    push_cast [hm4k]
    rw [sq_abs]
    exact hgoal_z
  exact_mod_cast hgoal_z'
lemma exists_merged_cycle {m : ℕ} (π : Config m)
    (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hcyc : ∀ i, IsSingleCycle (nxt i))
    (X : Finset (Fin m)) (i₀ : Fin m) (hi₀ : i₀ ∉ X) :
    let AE := {e : EdgeId m // e.1 ∉ X}
    let swapIdx (e : AE) : Prop :=
      (nxt e.1.1 e.1.2).2 = 0 ∧
      ((e.1.1 = i₀ ∧ (nxt e.1.1 e.1.2).1.1 ∉ X) ∨
       (e.1.1 ≠ i₀ ∧ (nxt e.1.1 e.1.2).1.1 = i₀))
    ∃ σ : Equiv.Perm AE, IsSingleCycle σ ∧
      ∀ e : AE,
        (σ e).1 =
          if h : (nxt e.1.1 e.1.2).2 = 0 ∧
              ((e.1.1 = i₀ ∧ (nxt e.1.1 e.1.2).1.1 ∉ X) ∨
               (e.1.1 ≠ i₀ ∧ (nxt e.1.1 e.1.2).1.1 = i₀)) then
            ⟨(nxt e.1.1 e.1.2).1.1,
              (⟨e.1.1, (nxt e.1.1 e.1.2).1.2.symm⟩, 0)⟩
          else
            ⟨e.1.1, nxt e.1.1 e.1.2⟩ := by
  intro AE swapIdx
  let σ₀ : Equiv.Perm AE :=
    { toFun := fun e => ⟨⟨e.1.1, nxt e.1.1 e.1.2⟩, e.2⟩
      invFun := fun e => ⟨⟨e.1.1, (nxt e.1.1).symm e.1.2⟩, e.2⟩
      left_inv := fun ⟨⟨i, p⟩, hi⟩ => by simp
      right_inv := fun ⟨⟨i, p⟩, hi⟩ => by simp }
  let Sfun : AE → AE := fun e =>
    if h : e.1.2.2 = 0 ∧ e.1.1 = i₀ ∧ e.1.2.1.1 ∉ X then
      ⟨⟨e.1.2.1.1, (⟨i₀, h.2.1 ▸ e.1.2.1.2.symm⟩, 0)⟩, h.2.2⟩
    else if h' : e.1.2.2 = 0 ∧ e.1.1 ≠ i₀ ∧ e.1.2.1.1 = i₀ then
      ⟨⟨i₀, (⟨e.1.1, h'.2.1⟩, 0)⟩, hi₀⟩
    else e
  have hSinv : Function.Involutive Sfun := by
    intro ⟨⟨i, ⟨⟨j, hj⟩, ℓ⟩⟩, hi⟩
    by_cases h1 : ℓ = 0 ∧ i = i₀ ∧ j ∉ X
    · rcases h1 with ⟨rfl, hi0, hjX⟩
      have hstep1 : Sfun ⟨⟨i, (⟨j, hj⟩, 0)⟩, hi⟩ = ⟨⟨j, (⟨i₀, hi0 ▸ hj.symm⟩, 0)⟩, hjX⟩ := by
        dsimp only [Sfun]; rw [dif_pos ⟨rfl, hi0, hjX⟩]
      rw [hstep1]
      dsimp only [Sfun]
      have hjne : j ≠ i₀ := hi0 ▸ hj
      rw [dif_neg (fun h => hjne h.2.1), dif_pos ⟨rfl, hjne, rfl⟩]
      cases hi0; rfl
    · by_cases h2 : ℓ = 0 ∧ i ≠ i₀ ∧ j = i₀
      · rcases h2 with ⟨rfl, hne, hj0⟩
        have hstep1 : Sfun ⟨⟨i, (⟨j, hj⟩, 0)⟩, hi⟩ = ⟨⟨i₀, (⟨i, hne⟩, 0)⟩, hi₀⟩ := by
          dsimp only [Sfun]; rw [dif_neg h1, dif_pos ⟨rfl, hne, hj0⟩]
        rw [hstep1]
        dsimp only [Sfun]
        rw [dif_pos ⟨rfl, rfl, hi⟩]
        cases hj0; rfl
      · have hstep1 : Sfun ⟨⟨i, (⟨j, hj⟩, ℓ)⟩, hi⟩ = ⟨⟨i, (⟨j, hj⟩, ℓ)⟩, hi⟩ := by
          dsimp only [Sfun]; rw [dif_neg h1, dif_neg h2]
        rw [hstep1, hstep1]
  let S : Equiv.Perm AE := hSinv.toPerm Sfun
  let σ : Equiv.Perm AE := S * σ₀
  have hformula : ∀ e : AE,
      (σ e).1 =
        if h : (nxt e.1.1 e.1.2).2 = 0 ∧
            ((e.1.1 = i₀ ∧ (nxt e.1.1 e.1.2).1.1 ∉ X) ∨
             (e.1.1 ≠ i₀ ∧ (nxt e.1.1 e.1.2).1.1 = i₀)) then
          ⟨(nxt e.1.1 e.1.2).1.1,
            (⟨e.1.1, (nxt e.1.1 e.1.2).1.2.symm⟩, 0)⟩
        else
          ⟨e.1.1, nxt e.1.1 e.1.2⟩ := by
    intro ⟨⟨i, p⟩, hi⟩
    change (Sfun ⟨⟨i, nxt i p⟩, hi⟩).1 = _
    dsimp only [Sfun]
    by_cases h1 : (nxt i p).2 = 0 ∧ i = i₀ ∧ (nxt i p).1.1 ∉ X
    · rw [dif_pos h1, dif_pos ⟨h1.1, Or.inl h1.2⟩]
      rcases h1 with ⟨_, rfl, _⟩; rfl
    · rw [dif_neg h1]
      by_cases h2 : (nxt i p).2 = 0 ∧ i ≠ i₀ ∧ (nxt i p).1.1 = i₀
      · rw [dif_pos h2, dif_pos ⟨h2.1, Or.inr h2.2⟩]
        rcases h2 with ⟨_, h2ne, hji⟩
        dsimp only
        cases hji; rfl
      · rw [dif_neg h2, dif_neg]
        rintro ⟨h0, h | h⟩
        · exact h1 ⟨h0, h⟩
        · exact h2 ⟨h0, h⟩
  refine ⟨σ, ?_, hformula⟩
  have hreach_symm : ∀ a b : AE, (∃ n : ℕ, (σ ^ n) a = b) → (∃ n : ℕ, (σ ^ n) b = a) := by
    rintro a b ⟨n, rfl⟩
    have hord : 0 < orderOf σ := orderOf_pos σ
    let k := (orderOf σ - n % orderOf σ) % orderOf σ
    refine ⟨k, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hmod_lt : n % orderOf σ < orderOf σ := Nat.mod_lt n hord
    have hdiv : orderOf σ ∣ k + n := by
      have h1 : k + n % orderOf σ = orderOf σ ∨ (n % orderOf σ = 0 ∧ k = 0) := by
        dsimp only [k]
        by_cases h0 : n % orderOf σ = 0
        · right; exact ⟨h0, by simp [h0]⟩
        · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 := Nat.div_add_mod n (orderOf σ)
      rcases h1 with h1 | ⟨h0, hk0⟩
      · refine ⟨n / orderOf σ + 1, ?_⟩; linarith
      · refine ⟨n / orderOf σ, ?_⟩; linarith
    rcases hdiv with ⟨q, hq⟩
    rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
  have hreach_trans : ∀ {a b c : AE}, (∃ n : ℕ, (σ ^ n) a = b) → (∃ n : ℕ, (σ ^ n) b = c) →
      ∃ n : ℕ, (σ ^ n) a = c := by
    rintro a b c ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨n₂ + n₁, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  have hfiber_j : ∀ (j : Fin m) (hjX : j ∉ X) (hjne : j ≠ i₀),
      let start_j : AE := ⟨⟨j, (⟨i₀, hjne.symm⟩, 0)⟩, hjX⟩
      let end_j : AE := ⟨⟨i₀, (⟨j, hjne⟩, 0)⟩, hi₀⟩
      (∀ p : Slot m j, ∃ n : ℕ, (σ ^ n) start_j = ⟨⟨j, p⟩, hjX⟩) ∧
      (∃ n : ℕ, (σ ^ n) start_j = end_j) := by
    intro j hjX hjne start_j end_j
    have hσ_j : ∀ p : Slot m j, nxt j p ≠ (⟨i₀, hjne.symm⟩, 0) →
        σ ⟨⟨j, p⟩, hjX⟩ = ⟨⟨j, nxt j p⟩, hjX⟩ := by
      intro p hp
      apply Subtype.ext
      rw [hformula]
      rw [dif_neg]
      rintro ⟨h0, ⟨hji, _⟩ | ⟨_, hji⟩⟩
      · exact hjne hji
      · exact hp (Prod.ext (Subtype.ext hji) h0)
    have hσ_exit : σ ⟨⟨j, (nxt j).symm (⟨i₀, hjne.symm⟩, 0)⟩, hjX⟩ = end_j := by
      apply Subtype.ext
      rw [hformula]
      set q := nxt j ((nxt j).symm (⟨i₀, hjne.symm⟩, 0))
      have hq : q = (⟨i₀, hjne.symm⟩, 0) := Equiv.apply_symm_apply _ _
      have hcond : q.2 = 0 ∧ ((j = i₀ ∧ q.1.1 ∉ X) ∨ (j ≠ i₀ ∧ q.1.1 = i₀)) := by
        rw [hq]; exact ⟨rfl, Or.inr ⟨hjne, rfl⟩⟩
      rw [dif_pos hcond]
      dsimp only [end_j]
      clear_value q
      subst hq; rfl
    have hreach_all : ∀ p : Slot m j, ∃ n : ℕ, (σ ^ n) start_j = ⟨⟨j, p⟩, hjX⟩ := by
      intro p
      have hex : ∃ n : ℕ, (nxt j ^ n) (⟨i₀, hjne.symm⟩, 0) = p := hcyc j _ p
      set n0 := Nat.find hex
      have hn0 : (nxt j ^ n0) (⟨i₀, hjne.symm⟩, 0) = p := Nat.find_spec hex
      have hmatch : ∀ r ≤ n0, (σ ^ r) start_j = ⟨⟨j, (nxt j ^ r) (⟨i₀, hjne.symm⟩, 0)⟩, hjX⟩ := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le ht), pow_succ', Equiv.Perm.mul_apply]
          apply hσ_j
          intro heq
          have hcyc_t : (nxt j ^ (t + 1)) (⟨i₀, hjne.symm⟩, 0) = (⟨i₀, hjne.symm⟩, 0) := by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact heq
          have hsh : (nxt j ^ (n0 - (t + 1))) (⟨i₀, hjne.symm⟩, 0) = p := by
            have h1 : n0 = (n0 - (t + 1)) + (t + 1) := by omega
            conv_rhs => rw [← hn0, h1, pow_add, Equiv.Perm.mul_apply, hcyc_t]
          exact Nat.find_min hex (by omega : n0 - (t + 1) < n0) hsh
      exact ⟨n0, (hmatch n0 le_rfl).trans (by rw [hn0])⟩
    refine ⟨hreach_all, ?_⟩
    obtain ⟨n, hn⟩ := hreach_all ((nxt j).symm (⟨i₀, hjne.symm⟩, 0))
    refine ⟨n + 1, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hn, hσ_exit]
  have hstep_i0 : ∀ p : Slot m i₀, ∃ n : ℕ, (σ ^ n) ⟨⟨i₀, p⟩, hi₀⟩ = ⟨⟨i₀, nxt i₀ p⟩, hi₀⟩ := by
    intro p
    by_cases hsw : (nxt i₀ p).2 = 0 ∧ (nxt i₀ p).1.1 ∉ X
    · rcases hsw with ⟨h0, hjX⟩
      set j := (nxt i₀ p).1.1
      have hjne : j ≠ i₀ := (nxt i₀ p).1.2
      have h1 : σ ⟨⟨i₀, p⟩, hi₀⟩ = ⟨⟨j, (⟨i₀, hjne.symm⟩, 0)⟩, hjX⟩ := by
        apply Subtype.ext
        rw [hformula, dif_pos ⟨h0, Or.inl ⟨rfl, hjX⟩⟩]
      obtain ⟨n, hn⟩ := (hfiber_j j hjX hjne).2
      have hend : (⟨⟨i₀, (⟨j, hjne⟩, 0)⟩, hi₀⟩ : AE) = ⟨⟨i₀, nxt i₀ p⟩, hi₀⟩ := by
        apply Subtype.ext
        dsimp only
        congr 1
        exact Prod.ext (Subtype.ext rfl) h0.symm
      refine ⟨n + 1, ?_⟩
      rw [pow_add, pow_one, Equiv.Perm.mul_apply, h1, hn, hend]
    · refine ⟨1, ?_⟩
      apply Subtype.ext
      rw [pow_one, hformula, dif_neg]
      rintro ⟨h0, ⟨_, hjX⟩ | ⟨hne, _⟩⟩
      · exact hsw ⟨h0, hjX⟩
      · exact hne rfl
  have hfiber_i0 : ∀ p₁ p₂ : Slot m i₀, ∃ n : ℕ, (σ ^ n) ⟨⟨i₀, p₁⟩, hi₀⟩ = ⟨⟨i₀, p₂⟩, hi₀⟩ := by
    intro p₁ p₂
    obtain ⟨k, rfl⟩ := hcyc i₀ p₁ p₂
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hreach_trans ih (hstep_i0 _)
  intro a b
  have hto_i0 : ∀ (e : AE), ∃ p : Slot m i₀, ∃ n : ℕ, (σ ^ n) ⟨⟨i₀, p⟩, hi₀⟩ = e := by
    rintro ⟨⟨j, p⟩, hjX⟩
    by_cases hj : j = i₀
    · subst hj; exact ⟨p, 0, rfl⟩
    · obtain ⟨n, hn⟩ := (hfiber_j j hjX hj).1 p
      obtain ⟨n', hn'⟩ := (hfiber_j j hjX hj).2
      have hback := hreach_symm _ _ ⟨n', hn'⟩
      exact ⟨(⟨j, hj⟩, 0), hreach_trans hback ⟨n, hn⟩⟩
  obtain ⟨pa, hpa⟩ := hto_i0 a
  obtain ⟨pb, hpb⟩ := hto_i0 b
  exact hreach_trans (hreach_symm _ _ hpa) (hreach_trans (hfiber_i0 pa pb) hpb)
lemma exists_avoiding_cycle {m k s : ℕ} (hk : 1 ≤ k) (hs : 3 ≤ s)
    (hm4k : 4 * k ≤ m)
    (hWeven : 2 ∣ WVal s) (hm_eq : 2 * (m - 1) = (4 * k - 1) * WVal s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hcyc : ∀ i, IsSingleCycle (nxt i))
    (X : Finset (Fin m)) (hXcard : X.card = 2 * k)
    (u0 : Pair m) (hu0_out : u0.1.1 ∉ X ∨ u0.1.2 ∉ X) :
    let L := WVal s * (m * (m - 4 * k) + 4 * k ^ 2) / 2
    ∃ (C_X : List (Pair m × BV s)) (hne : C_X ≠ []),
      C_X.Nodup ∧ C_X.IsChain (baseGraph π nxt s hs).Adj ∧
      (baseGraph π nxt s hs).Adj (C_X.getLast hne) (C_X.head hne) ∧
      C_X.length = L ∧
      (∀ z ∈ C_X, z.1.1.1 ∉ X ∨ z.1.1.2 ∉ X) ∧
      (∃ L1 L2, C_X = L1 ++ [(u0, attachV s hs false), (u0, attachV s hs true)] ++ L2) := by
  intro L
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ X := by
    rcases hu0_out with h | h
    · exact ⟨u0.1.1, h⟩
    · exact ⟨u0.1.2, h⟩
  obtain ⟨σ, hσ_cyc, hσ_form⟩ := exists_merged_cycle π nxt hcyc X i₀ hi₀
  let AE := {e : EdgeId m // e.1 ∉ X}
  have hAE_nonempty : Nonempty AE := by
    have hm2 : 2 ≤ m := by omega
    have hi0_lt : i₀.val < m := i₀.isLt
    have hne : ∃ j : Fin m, j ≠ i₀ := by
      by_cases h : i₀.val = 0
      · exact ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
    rcases hne with ⟨j, hj⟩
    exact ⟨⟨⟨i₀, (⟨j, hj⟩, 0)⟩, hi₀⟩⟩
  let N : ℕ := Fintype.card AE
  have hNpos : 0 < N := Fintype.card_pos
  let e_start : AE := Classical.choice hAE_nonempty
  have hpow_ne_of_lt : ∀ {a b : ℕ}, a < b → b < orderOf σ → (σ ^ a) e_start ≠ (σ ^ b) e_start := by
    intro a b hlt hb hab
    have hfix0 : (σ ^ (b - a)) e_start = e_start := by
      apply (σ ^ a).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact hab.symm
    have hfix_all : σ ^ (b - a) = 1 := by
      apply Equiv.ext; intro z
      obtain ⟨r, rfl⟩ := hσ_cyc e_start z
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hfix0]
      rfl
    have hdvd := orderOf_dvd_of_pow_eq_one hfix_all
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hord_eq : orderOf σ = N := by
    have hsurj : Function.Surjective (fun r : Fin (orderOf σ) => (σ ^ r.val) e_start) := by
      intro y
      obtain ⟨n, rfl⟩ := hσ_cyc e_start y
      refine ⟨⟨n % orderOf σ, Nat.mod_lt n (orderOf_pos σ)⟩, ?_⟩
      have hdiv := Nat.div_add_mod n (orderOf σ)
      conv_rhs => rw [← hdiv, add_comm, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
    have hinj : Function.Injective (fun r : Fin (orderOf σ) => (σ ^ r.val) e_start) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · exact hpow_ne_of_lt hlt b.isLt hab
      · exact hpow_ne_of_lt hlt a.isLt hab.symm
    exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm.trans (Fintype.card_fin _) |>.symm
  let cycE : Fin N → AE := fun r => (σ ^ r.val) e_start
  have hcycE_bij : Function.Bijective cycE := by
    have hinj : Function.Injective cycE := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · exact hpow_ne_of_lt hlt (by rw [hord_eq]; exact b.isLt) hab
      · exact hpow_ne_of_lt hlt (by rw [hord_eq]; exact a.isLt) hab.symm
    exact (Fintype.bijective_iff_injective_and_card cycE).mpr ⟨hinj, by simp [N]⟩
  have hcycE_step : ∀ r : Fin N, σ (cycE r) = cycE ⟨(r.val + 1) % N, Nat.mod_lt _ hNpos⟩ := by
    intro r
    dsimp only [cycE]
    by_cases hlast : r.val + 1 < N
    · rw [Nat.mod_eq_of_lt hlast, pow_succ', Equiv.Perm.mul_apply]
    · have hr : r.val + 1 = N := by omega
      rw [hr, Nat.mod_self, ← Equiv.Perm.mul_apply, ← pow_succ', hr, ← hord_eq, pow_orderOf_eq_one]
      rfl
  let bothAct (u : Pair m) : Bool := decide (u.1.1 ∉ X ∧ u.1.2 ∉ X)
  let isSwapped (u : Pair m) : Bool := decide (u.1.1 = i₀ ∨ u.1.2 = i₀)
  let segOf (e : AE) : List (Pair m × BV s) :=
    let u := dst π e.1
    let b := dstSide π e.1
    let ℓ := (nxt e.1.1 e.1.2).2
    (blockSeg s (bothAct u) (isSwapped u) b ℓ).map (fun v => (u, v))
  have hseg_ne : ∀ e : AE, segOf e ≠ [] := fun e => by
    simp only [segOf, ne_eq, List.map_eq_nil_iff]
    exact blockSeg_ne_nil s hs _ _ _ _
  have hseg_head : ∀ e : AE, (segOf e).head (hseg_ne e) = headV π nxt s hs e.1 := by
    intro e
    dsimp only [segOf]
    rw [List.head_map, blockSeg_head]
    rfl
  have hseg_last : ∀ e : AE, (segOf e).getLast (hseg_ne e) = tailV s hs (σ e).1 := by
    intro e
    dsimp only [segOf]
    rw [List.getLast_map, blockSeg_getLast]
    have hσe := hσ_form e
    set u := dst π e.1 with hu_def
    set b := dstSide π e.1 with hb_def
    set ℓ := (nxt e.1.1 e.1.2).2 with hℓ_def
    have hdst_eq : u = mkPair e.1.1 (nxt e.1.1 e.1.2).1.1 (nxt e.1.1 e.1.2).1.2.symm := by
      simp [u, dst, hnxt]
    have hcond_iff : (ℓ.val = 0 ∧ bothAct u = true ∧ isSwapped u = true) ↔
        ((nxt e.1.1 e.1.2).2 = 0 ∧
          ((e.1.1 = i₀ ∧ (nxt e.1.1 e.1.2).1.1 ∉ X) ∨
           (e.1.1 ≠ i₀ ∧ (nxt e.1.1 e.1.2).1.1 = i₀))) := by
      have h1 : sideIdx u b = e.1.1 := sideIdx_dstSide π e.1
      have h2 : sideIdx u (!b) = (nxt e.1.1 e.1.2).1.1 := by
        rw [sideIdx_other_dstSide π e.1, ← hnxt]
      have hpair_set : (u.1.1 = e.1.1 ∧ u.1.2 = (nxt e.1.1 e.1.2).1.1) ∨
          (u.1.2 = e.1.1 ∧ u.1.1 = (nxt e.1.1 e.1.2).1.1) := by
        cases hb : b
        · rw [hb] at h1 h2; simp only [sideIdx, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 h2
          exact Or.inl ⟨h1, h2⟩
        · rw [hb] at h1 h2; simp only [sideIdx, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h1 h2
          exact Or.inr ⟨h1, h2⟩
      have hℓ0 : ℓ.val = 0 ↔ (nxt e.1.1 e.1.2).2 = 0 := by
        rw [hℓ_def]
        exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
      simp only [bothAct, isSwapped, decide_eq_true_eq, hℓ0]
      constructor
      · rintro ⟨h0, ⟨hu1, hu2⟩, hsw⟩
        refine ⟨h0, ?_⟩
        rcases hpair_set with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [ha] at hu1 hsw; rw [hb'] at hu2 hsw
          by_cases hei : e.1.1 = i₀
          · exact Or.inl ⟨hei, hu2⟩
          · exact Or.inr ⟨hei, hsw.resolve_left hei⟩
        · rw [ha] at hu2 hsw; rw [hb'] at hu1 hsw
          by_cases hei : e.1.1 = i₀
          · exact Or.inl ⟨hei, hu1⟩
          · exact Or.inr ⟨hei, hsw.resolve_right hei⟩
      · rintro ⟨h0, ⟨hei, hjX⟩ | ⟨hne, hji⟩⟩
        · refine ⟨h0, ?_, ?_⟩ <;> rcases hpair_set with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
          · rw [ha, hb']; exact ⟨e.2, hjX⟩
          · rw [ha, hb']; exact ⟨hjX, e.2⟩
          · rw [ha]; exact Or.inl hei
          · rw [ha]; exact Or.inr hei
        · refine ⟨h0, ?_, ?_⟩ <;> rcases hpair_set with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
          · rw [ha, hb']; exact ⟨e.2, hji ▸ hi₀⟩
          · rw [ha, hb']; exact ⟨hji ▸ hi₀, e.2⟩
          · rw [hb']; exact Or.inr hji
          · rw [hb']; exact Or.inl hji
    by_cases hc : ℓ.val = 0 ∧ bothAct u = true ∧ isSwapped u = true
    · have hc' := hcond_iff.mp hc
      rw [if_pos hc]
      rw [dif_pos hc'] at hσe
      rw [hσe]
      unfold tailV
      have hsrc_eq : src ⟨(nxt e.1.1 e.1.2).1.1, (⟨e.1.1, (nxt e.1.1 e.1.2).1.2.symm⟩, 0)⟩ = u := by
        unfold src; rw [hdst_eq, mkPair_symm]
      have hside_eq : srcSide ⟨(nxt e.1.1 e.1.2).1.1, (⟨e.1.1, (nxt e.1.1 e.1.2).1.2.symm⟩, 0)⟩ = !b := by
        apply sideIdx_inj u
        have h1 : sideIdx u (srcSide ⟨(nxt e.1.1 e.1.2).1.1, (⟨e.1.1, (nxt e.1.1 e.1.2).1.2.symm⟩, 0)⟩) =
            (nxt e.1.1 e.1.2).1.1 := by
          rw [← hsrc_eq]; exact sideIdx_srcSide _
        have h2 : sideIdx u (!b) = (nxt e.1.1 e.1.2).1.1 := by
          rw [sideIdx_other_dstSide π e.1, ← hnxt]
        exact h1.trans h2.symm
      rw [hsrc_eq, hside_eq]
      congr 3; exact hc'.1
    · have hc' : ¬ ((nxt e.1.1 e.1.2).2 = 0 ∧
          ((e.1.1 = i₀ ∧ (nxt e.1.1 e.1.2).1.1 ∉ X) ∨
           (e.1.1 ≠ i₀ ∧ (nxt e.1.1 e.1.2).1.1 = i₀))) := fun h => hc (hcond_iff.mpr h)
      rw [if_neg hc]
      rw [dif_neg hc'] at hσe
      rw [hσe]
      unfold tailV
      have hsrc_eq : src ⟨e.1.1, nxt e.1.1 e.1.2⟩ = u := by
        unfold src; exact hdst_eq.symm
      have hside_eq : srcSide ⟨e.1.1, nxt e.1.1 e.1.2⟩ = b := by
        apply sideIdx_inj u
        have h1 : sideIdx u (srcSide ⟨e.1.1, nxt e.1.1 e.1.2⟩) = e.1.1 := by
          rw [← hsrc_eq]; exact sideIdx_srcSide _
        have h2 : sideIdx u b = e.1.1 := sideIdx_dstSide π e.1
        exact h1.trans h2.symm
      rw [hsrc_eq, hside_eq]
  let C_X : List (Pair m × BV s) := (finIncList N).flatMap (fun r => segOf (cycE r))
  have hCX_nodup : C_X.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => (blockSeg_nodup s _ _ _ _).map (fun _ _ h => by cases h; rfl), ?_⟩
    exact (finIncList_nodup N).imp_of_mem fun {r₁ r₂} _ _ hne x hx₁ hx₂ => by
      have hene : cycE r₁ ≠ cycE r₂ := fun h => hne (hcycE_bij.1 h)
      simp only [segOf, List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨v₁, hv₁, rfl⟩
      rcases hx₂ with ⟨v₂, hv₂, heq⟩
      injection heq with hu hv
      subst hv
      set e₁ := cycE r₁
      set e₂ := cycE r₂
      set u := dst π e₁.1
      have hact : ∀ e : AE, dst π e.1 = u →
          (if dstSide π e.1 then u.1.2 else u.1.1) ∉ X := by
        intro e heu
        have hside := sideIdx_dstSide π e.1
        rw [heu] at hside
        change (if dstSide π e.1 then u.1.2 else u.1.1) = e.1.1 at hside
        rw [hside]; exact e.2
      have hpair_ne : (dstSide π e₁.1, (nxt e₁.1.1 e₁.1.2).2) ≠
          (dstSide π e₂.1, (nxt e₂.1.1 e₂.1.2).2) := by
        intro h
        simp only [Prod.mk.injEq] at h
        apply hene
        apply Subtype.ext
        apply headV_injective π nxt hnxt s hs
        simp only [headV, hu, h.1, h.2]
        rfl
      by_cases hboth : bothAct u = true
      · rw [hu] at hv₂
        rw [hboth] at hv₁ hv₂
        exact blockSeg_disjoint_both s (isSwapped u) hpair_ne hv₁ hv₂
      · have hbf : bothAct u = false := Bool.eq_false_iff.mpr hboth
        have hs1 := hact e₁ rfl
        have hs2 := hact e₂ hu
        have hsame_b : dstSide π e₁.1 = dstSide π e₂.1 := by
          cases hb1 : dstSide π e₁.1 <;> cases hb2 : dstSide π e₂.1
          · rfl
          · exfalso; simp [hb1] at hs1; simp [hb2] at hs2
            exact hboth (decide_eq_true ⟨hs1, hs2⟩)
          · exfalso; simp [hb1] at hs1; simp [hb2] at hs2
            exact hboth (decide_eq_true ⟨hs2, hs1⟩)
          · rfl
        have hℓne : (nxt e₁.1.1 e₁.1.2).2 ≠ (nxt e₂.1.1 e₂.1.2).2 :=
          fun h => hpair_ne (Prod.ext hsame_b h)
        rw [hu, ← hsame_b] at hv₂
        rw [hbf] at hv₁ hv₂
        exact blockSeg_disjoint_single s (isSwapped u) (dstSide π e₁.1) hℓne hv₁ hv₂
  let G0 := baseGraph π nxt s hs
  have hCX_chain_aux : ∀ (rs : List (Fin N)), rs.IsChain (fun a b : Fin N => a.val + 1 = b.val) →
      (rs.flatMap (fun r => segOf (cycE r))).IsChain G0.Adj ∧
      ∀ (hne : rs ≠ []),
        (rs.flatMap (fun r => segOf (cycE r))).head (by
          cases rs with
          | nil => exact (hne rfl).elim
          | cons r rest => simp [List.flatMap_cons, hseg_ne]) = headV π nxt s hs (cycE (rs.head hne)).1 ∧
        (rs.flatMap (fun r => segOf (cycE r))).getLast (by
          cases rs with
          | nil => exact (hne rfl).elim
          | cons r rest => simp [List.flatMap_cons, hseg_ne]) = tailV s hs (σ (cycE (rs.getLast hne))).1 := by
    intro rs
    induction rs with
    | nil => intro _; exact ⟨List.isChain_nil, fun h => (h rfl).elim⟩
    | cons r rest ih =>
      intro hc
      have hseg_c : (segOf (cycE r)).IsChain G0.Adj :=
        isChain_map (blockSeg_isChain s hs _ _ _ _) (fun hab => Or.inl ⟨rfl, hab⟩)
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨hseg_c, fun _ => ⟨hseg_head _, hseg_last _⟩⟩
      | cons r' rest' =>
        have hstep : r.val + 1 = r'.val := (List.isChain_cons_cons.mp hc).1
        have ⟨hrc, hrhl⟩ := ih (List.isChain_cons_cons.mp hc).2
        have ⟨hrhead, hrlast⟩ := hrhl (List.cons_ne_nil r' rest')
        have hrne : ((r' :: rest').flatMap (fun r => segOf (cycE r))) ≠ [] := by
          simp [List.flatMap_cons, hseg_ne]
        simp only [List.flatMap_cons] at hrhead hrlast hrne ⊢
        refine ⟨isChain_append_of_adj hseg_c hrc ?_, fun _ => ⟨?_, ?_⟩⟩
        · intro _ _
          rw [hseg_last, hrhead]
          have hσr : σ (cycE r) = cycE r' := by
            rw [hcycE_step]
            congr 1; exact Fin.ext (by dsimp only; rw [hstep, Nat.mod_eq_of_lt r'.isLt])
          rw [hσr]
          exact Or.inr ⟨(cycE r').1, Or.inl ⟨rfl, rfl⟩⟩
        · rw [List.head_append_of_ne_nil (hseg_ne _), hseg_head]; rfl
        · rw [List.getLast_append_of_ne_nil _ hrne, hrlast]; rfl
  have ⟨hCX_chain, hCX_hl⟩ := hCX_chain_aux (finIncList N) (finIncList_isChain N)
  have hCX_ne : C_X ≠ [] := by
    have hNne : finIncList N ≠ [] := by simp [finIncList]; omega
    cases h : finIncList N with
    | nil => exact (hNne h).elim
    | cons r rest => simp [C_X, h, List.flatMap_cons, hseg_ne]
  have hCX_wrap : G0.Adj (C_X.getLast hCX_ne) (C_X.head hCX_ne) := by
    have hNne : finIncList N ≠ [] := by simp [finIncList]; omega
    have ⟨hh, hl⟩ := hCX_hl hNne
    change C_X.head hCX_ne = _ at hh
    change C_X.getLast hCX_ne = _ at hl
    rw [hl, hh, finIncList_head hNpos, finIncList_getLast hNpos, hcycE_step]
    have hwrap_idx : (⟨(N - 1 + 1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = ⟨0, hNpos⟩ := by
      ext; simp [Nat.sub_add_cancel hNpos]
    rw [hwrap_idx]
    exact Or.inr ⟨(cycE ⟨0, hNpos⟩).1, Or.inl ⟨rfl, rfl⟩⟩
  have hCX_len : C_X.length = L := by
    have hlen1 : C_X.length = ∑ e : AE, (segOf e).length := by
      rw [List.length_flatMap]
      have hsum_list : ((finIncList N).map (fun r => (segOf (cycE r)).length)).sum =
          ∑ r : Fin N, (segOf (cycE r)).length := by
        rw [show finIncList N = List.finRange N from rfl]
        exact (Fin.sum_univ_def _).symm
      rw [hsum_list]
      exact Fintype.sum_equiv (Equiv.ofBijective cycE hcycE_bij) _ _ (fun _ => rfl)
    rw [hlen1]
    let A := (Finset.univ : Finset (Pair m)).filter (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X)
    have hdst_in_A : ∀ e : AE, dst π e.1 ∈ A := by
      intro e
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have := sideIdx_dstSide π e.1
      cases hb : dstSide π e.1 <;> simp [sideIdx, hb] at this
      · exact Or.inl (this ▸ e.2)
      · exact Or.inr (this ▸ e.2)
    have hgroup : ∑ e : AE, (segOf e).length =
        ∑ u ∈ A, ∑ e ∈ Finset.univ.filter (fun e : AE => dst π e.1 = u), (segOf e).length := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun e _ => hdst_in_A e)]
    rw [hgroup]
    have hfiber_sum : ∀ u ∈ A,
        ∑ e ∈ Finset.univ.filter (fun e : AE => dst π e.1 = u), (segOf e).length =
          WVal s - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)) := by
      intro u hu
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      let fiber := (Finset.univ : Finset AE).filter (fun e => dst π e.1 = u)
      let ports := (Finset.univ : Finset (Bool × Fin 16)).filter (fun p => sideIdx u p.1 ∉ X)
      have hbij : ∑ e ∈ fiber, (segOf e).length =
          ∑ p ∈ ports, (blockSeg s (bothAct u) (isSwapped u) p.1 p.2).length := by
        refine Finset.sum_bij (fun e _ => (dstSide π e.1, (nxt e.1.1 e.1.2).2)) ?_ ?_ ?_ ?_
        · intro e he
          have heu : dst π e.1 = u := (Finset.mem_filter.mp he).2
          simp only [ports, Finset.mem_filter, Finset.mem_univ, true_and]
          have := sideIdx_dstSide π e.1
          rw [heu] at this; rw [this]; exact e.2
        · intro e₁ h₁ e₂ h₂ heq
          have he1 : dst π e₁.1 = u := (Finset.mem_filter.mp h₁).2
          have he2 : dst π e₂.1 = u := (Finset.mem_filter.mp h₂).2
          simp only [Prod.mk.injEq] at heq
          apply Subtype.ext
          apply headV_injective π nxt hnxt s hs
          simp only [headV, he1, he2, heq.1, heq.2]
        · rintro ⟨b, ℓ⟩ hp
          simp only [ports, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          let i := sideIdx u b
          let j := sideIdx u (!b)
          have hji : j ≠ i := by
            cases b <;> simp [i, j, sideIdx]
            · exact (ne_of_lt u.2).symm
            · exact ne_of_lt u.2
          let p := (nxt i).symm (⟨j, hji⟩, ℓ)
          let e : AE := ⟨⟨i, p⟩, hp⟩
          have hdst_e : dst π e.1 = u := by
            have h1 : (π i p).1.1 = j := by
              have := hnxt i p; simp [p] at this; exact (congrArg Subtype.val this).symm
            exact (dst_eq_mkPair_of_val π i p j hji h1).trans (mkPair_sideIdx u b hji.symm)
          have hside_e : dstSide π e.1 = b := by
            apply sideIdx_inj u
            have h1 : sideIdx u (dstSide π e.1) = i := by
              rw [← hdst_e]; exact sideIdx_dstSide π e.1
            exact h1
          have hℓ_e : (nxt e.1.1 e.1.2).2 = ℓ := by simp [e, p]
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdst_e⟩, Prod.ext hside_e hℓ_e⟩
        · intro e he
          have heu : dst π e.1 = u := (Finset.mem_filter.mp he).2
          simp [segOf, heu]
      rw [hbij]
      by_cases hboth : u.1.1 ∉ X ∧ u.1.2 ∉ X
      · have hba : bothAct u = true := decide_eq_true hboth
        have hports : ports = Finset.univ := by
          ext p
          dsimp only [ports]
          rw [Finset.mem_filter]
          rcases p with ⟨b, ℓ⟩
          cases b <;> simp [sideIdx, hboth.1, hboth.2]
        rw [hports, hba, Fintype.sum_prod_type, sum_blockSeg_length_both]
        simp [hboth.1, hboth.2]
      · have hba : bothAct u = false := decide_eq_false hboth
        rcases hu with h1 | h2
        · have h2' : u.1.2 ∈ X := by by_contra hn; exact hboth ⟨h1, hn⟩
          have hports : ports = Finset.univ.image (fun ℓ : Fin 16 => (false, ℓ)) := by
            ext p
            dsimp only [ports]
            rw [Finset.mem_filter, Finset.mem_image]
            rcases p with ⟨b, ℓ⟩
            cases b <;> simp [sideIdx, h1, h2']
          rw [hports, hba, Finset.sum_image (fun _ _ _ _ h => by simpa using h),
            sum_blockSeg_length_single]
          simp [h1, h2']
        · have h1' : u.1.1 ∈ X := by by_contra hn; exact hboth ⟨hn, h2⟩
          have hports : ports = Finset.univ.image (fun ℓ : Fin 16 => (true, ℓ)) := by
            ext p
            dsimp only [ports]
            rw [Finset.mem_filter, Finset.mem_image]
            rcases p with ⟨b, ℓ⟩
            cases b <;> simp [sideIdx, h1', h2]
          rw [hports, hba, Finset.sum_image (fun _ _ _ _ h => by simpa using h),
            sum_blockSeg_length_single]
          simp [h1', h2]
    rw [Finset.sum_congr rfl hfiber_sum]
    have hobs := obs_4_5 hWeven hm_eq hk hm4k X
    dsimp only at hobs
    have hzero : ((X.card : ℤ) - 2 * k).natAbs = 0 := by
      rw [hXcard]; push_cast; simp
    rw [hzero] at hobs
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hobs
    have hsum_eq : 2 * ∑ x ∈ A, (WVal s - ((if x.1.1 ∉ X then 1 else 0) + (if x.1.2 ∉ X then 1 else 0))) =
        WVal s * (m * (m - 4 * k) + 4 * k ^ 2) := hobs
    dsimp only [L]
    omega
  have hCX_avoid : ∀ z ∈ C_X, z.1.1.1 ∉ X ∨ z.1.1.2 ∉ X := by
    intro z hz
    simp only [C_X, List.mem_flatMap, segOf, List.mem_map] at hz
    rcases hz with ⟨r, _, v, _, rfl⟩
    have := sideIdx_dstSide π (cycE r).1
    cases hb : dstSide π (cycE r).1 <;> simp [sideIdx, hb] at this
    · exact Or.inl (this ▸ (cycE r).2)
    · exact Or.inr (this ▸ (cycE r).2)
  have hsplit_CX : ∃ (L1 L2 : List (Pair m × BV s)),
      C_X = L1 ++ [(u0, attachV s hs false), (u0, attachV s hs true)] ++ L2 := by
    let b0 : Bool := if u0.1.1 ∉ X then false else true
    have hb0_out : sideIdx u0 b0 ∉ X := by
      by_cases h1 : u0.1.1 ∉ X
      · simp only [b0, h1, ↓reduceIte, sideIdx, Bool.false_eq_true]; exact h1
      · have h2 := hu0_out.resolve_left h1
        simp only [b0, h1, ↓reduceIte, sideIdx]; exact h2
    have hb0_cond : bothAct u0 = false ∨ b0 = false := by
      by_cases h1 : u0.1.1 ∉ X
      · exact Or.inr (by simp [b0, h1])
      · exact Or.inl (decide_eq_false (fun h => h1 h.1))
    let i := sideIdx u0 b0
    let j := sideIdx u0 (!b0)
    have hji : j ≠ i := by
      cases hb : b0
      · simp only [i, j, hb, sideIdx, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        exact (ne_of_lt u0.2).symm
      · simp only [i, j, hb, sideIdx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ne_of_lt u0.2
    let p := (nxt i).symm (⟨j, hji⟩, 0)
    let e0 : AE := ⟨⟨i, p⟩, hb0_out⟩
    have hdst_e0 : dst π e0.1 = u0 := by
      have h1 : (π i p).1.1 = j := by
        have := hnxt i p; simp [p] at this; exact (congrArg Subtype.val this).symm
      exact (dst_eq_mkPair_of_val π i p j hji h1).trans (mkPair_sideIdx u0 b0 hji.symm)
    have hside_e0 : dstSide π e0.1 = b0 := by
      apply sideIdx_inj u0
      have h1 : sideIdx u0 (dstSide π e0.1) = i := by
        rw [← hdst_e0]; exact sideIdx_dstSide π e0.1
      exact h1
    have hℓ_e0 : (nxt e0.1.1 e0.1.2).2 = 0 := by simp [e0, p]
    obtain ⟨r0, hr0⟩ := hcycE_bij.2 e0
    obtain ⟨pref, suff, hseg_sp⟩ := blockSeg_split_midPath s hs (bothAct u0) (isSwapped u0) b0 hb0_cond
    have hseg0 : segOf (cycE r0) =
        pref.map (fun v => (u0, v)) ++ [(u0, attachV s hs false), (u0, attachV s hs true)] ++
          suff.map (fun v => (u0, v)) := by
      rw [hr0]
      simp only [segOf, hdst_e0, hside_e0, hℓ_e0, hseg_sp, List.map_append, List.map_cons,
        List.map_nil, attachV]
      rfl
    have hr0_mem : r0 ∈ finIncList N := List.mem_finRange r0
    obtain ⟨aL, bL, hab⟩ := List.append_of_mem hr0_mem
    refine ⟨aL.flatMap (fun r => segOf (cycE r)) ++ pref.map (fun v => (u0, v)),
      suff.map (fun v => (u0, v)) ++ bL.flatMap (fun r => segOf (cycE r)), ?_⟩
    change (finIncList N).flatMap (fun r => segOf (cycE r)) = _
    rw [hab, List.flatMap_append, List.flatMap_cons, hseg0]
    simp [List.append_assoc]
  exact ⟨C_X, hCX_ne, hCX_nodup, hCX_chain, hCX_wrap, hCX_len, hCX_avoid, hsplit_CX⟩
lemma exists_long_path_avoiding {m k s T : ℕ} (hk : 1 ≤ k) (hs : 3 ≤ s) (hT : 1 ≤ T)
    (hm4k : 4 * k ≤ m)
    (hWeven : 2 ∣ WVal s) (hm_eq : 2 * (m - 1) = (4 * k - 1) * WVal s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hcyc : ∀ i, IsSingleCycle (nxt i))
    (M : Finset (Pair m)) (hMcard : M.card = k + 1)
    (hMdisj : ∀ u ∈ M, ∀ v ∈ M, u ≠ v →
      u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2)
    (X : Finset (Fin m)) (hXcard : X.card = 2 * k) :
    let L := WVal s * (m * (m - 4 * k) + 4 * k ^ 2) / 2
    ∃ (u v : GV m s M T) (p : (fullGraph π nxt M s T hs hT).Walk u v),
      p.IsPath ∧ p.length + 1 = L + 2 * T ∧
      ∀ z ∈ p.support, (pairOf z).1.1 ∉ X ∨ (pairOf z).1.2 ∉ X := by
  intro L
  let G0 := baseGraph π nxt s hs
  have hu0_ex : ∃ u0 ∈ M, u0.1.1 ∉ X ∨ u0.1.2 ∉ X := by
    by_contra hnone
    push Not at hnone
    let f : {u : Pair m // u ∈ M} × Bool → Fin m := fun p => sideIdx p.1.1 p.2
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨u, hu⟩, bu⟩ ⟨⟨v, hv⟩, bv⟩ heq
      by_cases huv : u = v
      · subst huv
        cases bu <;> cases bv
        · rfl
        · exfalso; exact ne_of_lt u.2 heq
        · exfalso; exact (ne_of_lt u.2).symm heq
        · rfl
      · exfalso
        have hd := hMdisj u hu v hv huv
        cases bu <;> cases bv <;> simp [f, sideIdx] at heq
        · exact hd.1 heq
        · exact hd.2.1 heq
        · exact hd.2.2.1 heq
        · exact hd.2.2.2 heq
    have hsub : Finset.univ.image f ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨⟨u, hu⟩, b⟩, _, rfl⟩
      cases b <;> simp [f, sideIdx, (hnone u hu).1, (hnone u hu).2]
    have hle : 2 * M.card ≤ X.card := by
      have h1 : (Finset.univ.image f).card = 2 * M.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_coe, Fintype.card_bool, mul_comm]
      exact h1 ▸ Finset.card_le_card hsub
    omega
  obtain ⟨u0, hu0M, hu0_out⟩ := hu0_ex
  obtain ⟨C_X, hCX_ne, hCX_nodup, hCX_chain, hCX_wrap, hCX_len, hCX_avoid, L1, L2, hCX_eq⟩ :=
    exists_avoiding_cycle hk hs hm4k hWeven hm_eq π nxt hnxt hcyc X hXcard u0 hu0_out
  let rotC : List (Pair m × BV s) :=
    (u0, attachV s hs true) :: (L2 ++ L1 ++ [(u0, attachV s hs false)])
  have hrotC_len : rotC.length = L := by
    have := congrArg List.length hCX_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    simp only [rotC, List.length_cons, List.length_append, List.length_nil]
    omega
  have hrotC_nodup : rotC.Nodup := by
    have hperm : rotC.Perm C_X := by
      rw [hCX_eq]
      have ha : L1 ++ [(u0, attachV s hs false), (u0, attachV s hs true)] ++ L2 =
          (L1 ++ [(u0, attachV s hs false)]) ++ ((u0, attachV s hs true) :: L2) := by
        simp [List.append_assoc]
      have hb : rotC = ((u0, attachV s hs true) :: L2) ++ (L1 ++ [(u0, attachV s hs false)]) := by
        simp [rotC, List.append_assoc]
      rw [ha, hb]
      exact List.perm_append_comm
    exact hperm.nodup_iff.mpr hCX_nodup
  have hrotC_avoid : ∀ z ∈ rotC, z.1.1.1 ∉ X ∨ z.1.1.2 ∉ X := by
    intro z hz
    apply hCX_avoid z
    rw [hCX_eq]
    simp only [rotC, List.mem_cons, List.mem_append, List.mem_singleton] at hz ⊢
    tauto
  have hrotC_chain : rotC.IsChain G0.Adj := by
    have hCX_eq' : C_X = (L1 ++ [(u0, attachV s hs false)]) ++ ((u0, attachV s hs true) :: L2) := by
      rw [hCX_eq]; simp [List.append_assoc]
    have hc_full := hCX_eq' ▸ hCX_chain
    have hc1 : (L1 ++ [(u0, attachV s hs false)]).IsChain G0.Adj :=
      (List.isChain_append.mp hc_full).1
    have hc2 : ((u0, attachV s hs true) :: L2).IsChain G0.Adj :=
      (List.isChain_append.mp hc_full).2.1
    rw [show rotC = ((u0, attachV s hs true) :: L2) ++ (L1 ++ [(u0, attachV s hs false)]) by
      simp [rotC, List.append_assoc]]
    refine isChain_append_of_adj hc2 hc1 ?_
    intro hne2 hne1
    have hlast_eq : C_X.getLast hCX_ne = ((u0, attachV s hs true) :: L2).getLast hne2 := by
      simpa [hCX_eq'] using List.getLast_append_of_ne_nil (L1 ++ [(u0, attachV s hs false)]) hne2
    have hhead_eq : C_X.head hCX_ne = (L1 ++ [(u0, attachV s hs false)]).head hne1 := by
      simp only [hCX_eq']
      exact List.head_append_of_ne_nil hne1
    rw [← hlast_eq, ← hhead_eq]
    exact hCX_wrap
  let u0M : {u : Pair m // u ∈ M} := ⟨u0, hu0M⟩
  let penTrue : List (GV m s M T) := (finDecList T).map (fun t => Sum.inr (u0M, true, t))
  let penFalse : List (GV m s M T) := (finIncList T).map (fun t => Sum.inr (u0M, false, t))
  let fullL : List (GV m s M T) := penTrue ++ rotC.map Sum.inl ++ penFalse
  have hfull_len : fullL.length = L + 2 * T := by
    simp only [fullL, penTrue, penFalse, List.length_append, List.length_map,
      finDecList_length, finIncList_length, hrotC_len]
    ring
  have hfull_ne : fullL ≠ [] := by
    intro h; have := congrArg List.length h; rw [hfull_len, List.length_nil] at this; omega
  have hfull_nodup : fullL.Nodup := by
    have hndT : penTrue.Nodup := (finDecList_nodup T).map (fun _ _ h => by cases h; rfl)
    have hndF : penFalse.Nodup := (finIncList_nodup T).map (fun _ _ h => by cases h; rfl)
    have hndC : (rotC.map (Sum.inl : Pair m × BV s → GV m s M T)).Nodup :=
      hrotC_nodup.map (fun _ _ h => by cases h; rfl)
    refine List.Nodup.append ?_ hndF (fun x hx hy => by
      simp only [List.mem_append, List.mem_map, penTrue, penFalse] at hx hy
      rcases hy with ⟨_, _, rfl⟩
      rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
    refine List.Nodup.append hndT hndC (fun x hx hy => by
      simp only [List.mem_map, penTrue] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h)
  have hfull_chain : fullL.IsChain (fullGraph π nxt M s T hs hT).Adj := by
    have hcT : penTrue.IsChain (fullGraph π nxt M s T hs hT).Adj :=
      isChain_map (finDecList_isChain T) (fun hab => ⟨rfl, rfl, Or.inr hab⟩)
    have hcF : penFalse.IsChain (fullGraph π nxt M s T hs hT).Adj :=
      isChain_map (finIncList_isChain T) (fun hab => ⟨rfl, rfl, Or.inl hab⟩)
    have hcC : (rotC.map Sum.inl).IsChain (fullGraph π nxt M s T hs hT).Adj :=
      isChain_map hrotC_chain (fun hab => hab)
    refine isChain_append_of_adj ?_ hcF ?_
    · refine isChain_append_of_adj hcT hcC ?_
      intro _ _
      simp only [penTrue, List.getLast_map, finDecList_getLast hT, List.head_map, rotC, List.head_cons]
      exact ⟨rfl, rfl, rfl⟩
    · intro _ _
      have hneC : rotC.map (Sum.inl : Pair m × BV s → GV m s M T) ≠ [] := by simp [rotC]
      rw [List.getLast_append_of_ne_nil _ hneC]
      simp only [List.getLast_map, penFalse, List.head_map, finIncList_head hT]
      have hlastC : rotC.getLast (by simp [rotC]) = (u0, attachV s hs false) := by
        simp [rotC]
      rw [hlastC]
      exact ⟨rfl, rfl, rfl⟩
  have hfull_avoid : ∀ z ∈ fullL, (pairOf z).1.1 ∉ X ∨ (pairOf z).1.2 ∉ X := by
    intro z hz
    simp only [fullL, penTrue, penFalse, List.mem_append, List.mem_map] at hz
    rcases hz with (⟨_, _, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨_, _, rfl⟩
    · exact hu0_out
    · exact hrotC_avoid w hw
    · exact hu0_out
  let ww := walkOfList (fullGraph π nxt M s T hs hT) fullL hfull_ne hfull_chain
  refine ⟨_, _, ww.1, walkOfList_isPath _ fullL hfull_ne hfull_chain hfull_nodup, ?_, ?_⟩
  · rw [walkOfList_length, hfull_len]
  · intro z hz; rw [ww.2] at hz; exact hfull_avoid z hz
noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (S : Finset V) :
    Finset (V × V) :=
  (S ×ˢ Sᶜ).filter (fun p => H.Adj p.1 p.2)
noncomputable def hNbrs {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => H.Adj v w)
lemma baseGraph_ext_neighbor_aPort {m s : ℕ} (hs : 3 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (u : Pair m) (b : Bool) (ℓ : Fin 16) :
    ∃! e : EdgeId m, headV π nxt s hs e = (u, BV.side b (aPort s hs ℓ)) := by
  let i := sideIdx u b
  let j := sideIdx u (!b)
  have hji : j ≠ i := by
    cases b <;> simp [i, j, sideIdx]
    · exact (ne_of_lt u.2).symm
    · exact ne_of_lt u.2
  let e0 : EdgeId m := ⟨i, (nxt i).symm (⟨j, hji⟩, ℓ)⟩
  have he0 : headV π nxt s hs e0 = (u, BV.side b (aPort s hs ℓ)) := by
    have hdst : dst π e0 = u := by
      have h1 : (π i ((nxt i).symm (⟨j, hji⟩, ℓ))).1.1 = j := by
        have := hnxt i ((nxt i).symm (⟨j, hji⟩, ℓ)); simp at this; exact (congrArg Subtype.val this).symm
      exact (dst_eq_mkPair_of_val π i _ j hji h1).trans (mkPair_sideIdx u b hji.symm)
    have hside : dstSide π e0 = b := by
      apply sideIdx_inj u
      have h1 : sideIdx u (dstSide π e0) = i := by rw [← hdst]; exact sideIdx_dstSide π e0
      exact h1
    simp [headV, hdst, hside, e0]
  exact ⟨e0, he0, fun e he => headV_injective π nxt hnxt s hs (he.trans he0.symm)⟩
lemma baseGraph_ext_neighbor_bPort {m s : ℕ} (hs : 3 ≤ s)
    (u : Pair m) (b : Bool) (ℓ : Fin 16) :
    ∃! e : EdgeId m, tailV s hs e = (u, BV.side b (bPort s hs ℓ)) := by
  let i := sideIdx u b
  let j := sideIdx u (!b)
  have hji : j ≠ i := by
    cases b <;> simp [i, j, sideIdx]
    · exact (ne_of_lt u.2).symm
    · exact ne_of_lt u.2
  let e0 : EdgeId m := ⟨i, (⟨j, hji⟩, ℓ)⟩
  have he0 : tailV s hs e0 = (u, BV.side b (bPort s hs ℓ)) := by
    have hsrc : src e0 = u := mkPair_sideIdx u b hji.symm
    have hside : srcSide e0 = b := by
      apply sideIdx_inj u
      have h1 : sideIdx u (srcSide e0) = i := by rw [← hsrc]; exact sideIdx_srcSide e0
      exact h1
    simp [tailV, hsrc, hside, e0]
  exact ⟨e0, he0, fun e he => tailV_injective s hs (he.trans he0.symm)⟩
lemma deg2_subset_pair {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {x y₁ y₂ : V}
    (hdeg : (hNbrs H x).card = 2) (hsub : hNbrs H x ⊆ {y₁, y₂}) :
    H.Adj x y₁ ∧ H.Adj x y₂ := by
  have heq : hNbrs H x = {y₁, y₂} := by
    apply Finset.eq_of_subset_of_card_le hsub
    have hcard : ({y₁, y₂} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  have h1 : y₁ ∈ hNbrs H x := by rw [heq]; simp
  have h2 : y₂ ∈ hNbrs H x := by rw [heq]; simp
  exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
lemma deg2_triple_xor {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {x y₁ y₂ y₃ : V}
    (hdeg : (hNbrs H x).card = 2) (hsub : hNbrs H x ⊆ {y₁, y₂, y₃})
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (hadj1 : H.Adj x y₁) :
    H.Adj x y₂ ↔ ¬ H.Adj x y₃ := by
  constructor
  · intro hadj2 hadj3
    have hsup : ({y₁, y₂, y₃} : Finset V) ⊆ hNbrs H x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have h3 : ({y₁, y₂, y₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have := Finset.card_le_card hsup
    omega
  · intro hn3
    have hsub2 : hNbrs H x ⊆ {y₁, y₂} := by
      intro z hz
      have := hsub hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hn3 (Finset.mem_filter.mp hz).2).elim
    exact (deg2_subset_pair hdeg hsub2).2
lemma path_chain_in_H {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {VQ ep : Finset V}
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    {n : ℕ} (f : Fin (n + 1) → V)
    (hnoep : ∀ i : Fin (n + 1), 0 < i.val → i.val < n → f i ∉ ep)
    (hnbr : ∀ i : Fin (n + 1), (h1 : 0 < i.val) → (h2 : i.val < n) →
      hNbrs H (f i) ⊆ {f ⟨i.val - 1, by omega⟩, f ⟨i.val + 1, by omega⟩})
    (i₀ : Fin (n + 1)) (hi₀1 : 0 < i₀.val) (hi₀2 : i₀.val < n) (hi₀V : f i₀ ∈ VQ) :
    (∀ i : Fin (n + 1), f i ∈ VQ) ∧
    (∀ (k : ℕ) (hk : k < n), H.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩)) := by
  have hstep_int : ∀ (k : ℕ) (h1 : 0 < k) (h2 : k < n), f ⟨k, by omega⟩ ∈ VQ →
      H.Adj (f ⟨k, by omega⟩) (f ⟨k - 1, by omega⟩) ∧
      H.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩) := by
    intro k h1 h2 hV
    exact deg2_subset_pair (hH_deg2 _ hV (hnoep ⟨k, by omega⟩ h1 h2)) (hnbr ⟨k, by omega⟩ h1 h2)
  have hright : ∀ d : ℕ, (hd : i₀.val + d ≤ n) → f ⟨i₀.val + d, by omega⟩ ∈ VQ := by
    intro d
    induction d with
    | zero => intro _; simpa using hi₀V
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have ⟨_, hnext⟩ := hstep_int (i₀.val + r) (by omega) (by omega) hprev
      have hmem := (hH_sub _ _ hnext).2
      simpa [add_assoc] using hmem
  have hleft : ∀ d : ℕ, (hd : d ≤ i₀.val) → f ⟨i₀.val - d, by omega⟩ ∈ VQ := by
    intro d
    induction d with
    | zero => intro _; simpa using hi₀V
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have ⟨hprv, _⟩ := hstep_int (i₀.val - r) (by omega) (by omega) hprev
      have hmem := (hH_sub _ _ hprv).2
      simpa [Nat.sub_sub] using hmem
  have hallV : ∀ i : Fin (n + 1), f i ∈ VQ := by
    intro i
    by_cases hle : i₀.val ≤ i.val
    · have hi_eq : (⟨i₀.val + (i.val - i₀.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
      exact hi_eq ▸ hright (i.val - i₀.val) (by omega)
    · have hi_eq : (⟨i₀.val - (i₀.val - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
      exact hi_eq ▸ hleft (i₀.val - i.val) (by omega)
  refine ⟨hallV, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have ⟨hprv, _⟩ := hstep_int 1 (by omega) (by omega) (hallV ⟨1, by omega⟩)
    exact SimpleGraph.Adj.symm hprv
  · exact (hstep_int k (by omega) hk (hallV ⟨k, by omega⟩)).2
lemma block_rigidity_K3 {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (hH_cut : ∀ S : Finset (Pair m × BV s),
      (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hout : ∃ w ∈ VQ, w.1 ≠ u)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card) :
    (∀ (b : Bool) (w : HV s) (z : Fin 3),
      (∀ x : Fin (s + 1), x.val < s → w ≠ HV.leftPath x) →
      (∀ x : Fin (s + 1), 0 < x.val → w ≠ HV.rightPath x) →
      ¬ H.Adj (u, BV.side b w) (u, BV.clique z)) ∧
    (∀ b, H.Adj (u, BV.side b (HV.leftPath ⟨s - 1, by omega⟩))
      (u, BV.side b (HV.leftPath ⟨s, Nat.lt_succ_self s⟩))) ∧
    (∀ b, H.Adj (u, BV.side b (HV.rightPath ⟨1, by omega⟩))
      (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩))) := by
  have hs3 : 3 ≤ s := by omega
  let Vu : Finset (BV s) := Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)
  have hnear' : WVal s - (s - 2) < Vu.card := hnear
  have hhit : ∀ A : Finset (BV s), s - 2 ≤ A.card → ∃ v ∈ A, (u, v) ∈ VQ := by
    intro A hA
    by_contra hnone
    push Not at hnone
    have hdisj : Disjoint Vu A := by
      rw [Finset.disjoint_left]
      intro v hv hvA
      exact hnone v hvA (Finset.mem_filter.mp hv).2
    have hcard : Vu.card + A.card ≤ WVal s := by
      rw [← Finset.card_union_of_disjoint hdisj, ← card_BV s]
      exact Finset.card_le_univ _
    omega
  let lift (A : Finset (BV s)) : Finset (Pair m × BV s) := A.image (fun v => (u, v))
  have hlift_disj_ep : ∀ A : Finset (BV s), Disjoint (lift A) ep := by
    intro A; rw [Finset.disjoint_left]; intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩; exact hno_ep v
  have hlift_out : ∀ A : Finset (BV s), (VQ \ lift A).Nonempty := by
    intro A; rcases hout with ⟨w, hwV, hwu⟩
    refine ⟨w, Finset.mem_sdiff.mpr ⟨hwV, ?_⟩⟩
    intro hwA; rcases Finset.mem_image.mp hwA with ⟨v, _, heq⟩
    exact hwu (congrArg Prod.fst heq).symm
  have hno_ext : ∀ (v : BV s),
      (∀ b ℓ, v ≠ BV.side b (aPort s hs3 ℓ)) →
      (∀ b ℓ, v ≠ BV.side b (bPort s hs3 ℓ)) →
      ∀ y : Pair m × BV s, H.Adj (u, v) y → y.1 = u ∧ BAdj s hs3 v y.2 := by
    intro v hna hnb y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact ⟨h1.symm, h2⟩
    · exact (hnb (srcSide e) e.2.2 (by simpa [tailV] using congrArg Prod.snd h1)).elim
    · exact (hna (dstSide π e) (nxt e.1 e.2).2 (by simpa [headV] using congrArg Prod.snd h2)).elim
  let K3 : Finset (Pair m × BV s) := lift (Finset.univ.image BV.clique)
  let S5 : Finset (BV s) := Finset.univ.image BV.midPath
  let SL (b : Bool) : Finset (BV s) :=
    (Finset.univ.filter (fun x : Fin (s + 1) => x.val < s)).image (fun x => BV.side b (HV.leftPath x))
  let SR (b : Bool) : Finset (BV s) :=
    (Finset.univ.filter (fun x : Fin (s + 1) => 0 < x.val)).image (fun x => BV.side b (HV.rightPath x))
  have hS5_card : S5.card = s := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_univ, Fintype.card_fin]
  have hSL_card : ∀ b, (SL b).card = s := by
    intro b
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    have : Finset.univ.filter (fun x : Fin (s + 1) => x.val < s) = Finset.univ.erase (Fin.last s) := by
      ext ⟨x, hx⟩; simp [Fin.last]; omega
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hSR_card : ∀ b, (SR b).card = s := by
    intro b
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    have : Finset.univ.filter (fun x : Fin (s + 1) => 0 < x.val) = Finset.univ.erase 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff, Fin.val_zero]
      omega
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let cutK3 (A : Finset (BV s)) : Finset ((Pair m × BV s) × (Pair m × BV s)) :=
    (lift A ×ˢ K3).filter (fun p => H.Adj p.1 p.2)
  have hS5_K3 : 2 ≤ (cutK3 S5).card := by
    obtain ⟨v, hv, hvQ⟩ := hhit S5 (by rw [hS5_card]; omega)
    have hcut := hH_cut (lift S5) ⟨(u, v), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvQ⟩⟩
      (hlift_out S5) (hlift_disj_ep S5)
    have hsub : cutEdges H (lift S5) ⊆ cutK3 S5 := by
      intro ⟨x, y⟩ hp
      simp only [cutEdges, cutK3, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp ⊢
      rcases hp with ⟨⟨hx, hy⟩, hadj⟩
      rcases Finset.mem_image.mp hx with ⟨vx, hvx, rfl⟩
      rcases Finset.mem_image.mp hvx with ⟨idx, _, rfl⟩
      have ⟨hyu, hbadj⟩ := hno_ext (BV.midPath idx) (fun _ _ h => by cases h) (fun _ _ h => by cases h) y hadj
      rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
      cases yv with
      | clique z =>
        exact ⟨⟨hx, Finset.mem_image.mpr ⟨BV.clique z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, rfl⟩⟩, hadj⟩
      | side _ _ => simp [BAdj] at hbadj
      | midPath idx' =>
        exfalso; exact hy (Finset.mem_image.mpr ⟨BV.midPath idx', Finset.mem_image.mpr ⟨idx', Finset.mem_univ _, rfl⟩, rfl⟩)
    exact hcut.trans (Finset.card_le_card hsub)
  have hSL_sub : ∀ b, cutEdges H (lift (SL b)) ⊆
      cutK3 (SL b) ∪ {((u, BV.side b (HV.leftPath ⟨s - 1, by omega⟩)), (u, BV.side b (HV.leftPath ⟨s, Nat.lt_succ_self s⟩)))} := by
    intro b ⟨x, y⟩ hp
    simp only [cutEdges, cutK3, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl, Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
    rcases hp with ⟨⟨hx, hy⟩, hadj⟩
    rcases Finset.mem_image.mp hx with ⟨vx, hvx, rfl⟩
    rcases Finset.mem_image.mp hvx with ⟨idx, hidx, rfl⟩
    have hidx_lt : idx.val < s := (Finset.mem_filter.mp hidx).2
    have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.leftPath idx))
      (fun b' ℓ h => by
        unfold aPort at h; split_ifs at h
        · injection h with _ hv; injection hv with hx'; have := congrArg Fin.val hx'; dsimp only at this; omega
        · cases h)
      (fun b' ℓ h => by unfold bPort at h; split_ifs at h <;> cases h)
      y hadj
    rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
    cases yv with
    | clique z =>
      exact Or.inl ⟨⟨hx, Finset.mem_image.mpr ⟨BV.clique z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, rfl⟩⟩, hadj⟩
    | midPath _ => simp [BAdj] at hbadj
    | side b' w =>
      rcases hbadj with ⟨rfl, hadjH⟩
      cases w with
      | leftPath idx' =>
        have hstep : idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val := by
          rcases hadjH with h | h <;> simp [HDir] at h
          · exact Or.inl h
          · exact Or.inr h
        by_cases hlt' : idx'.val < s
        · exfalso; exact hy (Finset.mem_image.mpr ⟨BV.side b (HV.leftPath idx'),
            Finset.mem_image.mpr ⟨idx', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, rfl⟩, rfl⟩)
        · right
          have h1 : idx'.val = s := by omega
          have h2 : idx.val = s - 1 := by omega
          exact ⟨by congr 3; exact Fin.ext h2, by congr 3; exact Fin.ext h1⟩
      | wVert => rcases hadjH with h | h <;> simp [HDir] at h; omega
      | rightPath _ => rcases hadjH with h | h <;> simp [HDir] at h
      | branch _ _ => rcases hadjH with h | h <;> simp [HDir] at h
      | mid _ _ _ => rcases hadjH with h | h <;> simp [HDir] at h
  have hSR_sub : ∀ b, cutEdges H (lift (SR b)) ⊆
      cutK3 (SR b) ∪ {((u, BV.side b (HV.rightPath ⟨1, by omega⟩)), (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩)))} := by
    intro b ⟨x, y⟩ hp
    simp only [cutEdges, cutK3, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl, Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
    rcases hp with ⟨⟨hx, hy⟩, hadj⟩
    rcases Finset.mem_image.mp hx with ⟨vx, hvx, rfl⟩
    rcases Finset.mem_image.mp hvx with ⟨idx, hidx, rfl⟩
    have hidx_pos : 0 < idx.val := (Finset.mem_filter.mp hidx).2
    have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.rightPath idx))
      (fun b' ℓ h => by unfold aPort at h; split_ifs at h <;> cases h)
      (fun b' ℓ h => by
        unfold bPort at h; split_ifs at h
        · injection h with _ hv; injection hv with hx'; have := congrArg Fin.val hx'; dsimp only at this; omega
        · cases h)
      y hadj
    rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
    cases yv with
    | clique z =>
      exact Or.inl ⟨⟨hx, Finset.mem_image.mpr ⟨BV.clique z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, rfl⟩⟩, hadj⟩
    | midPath _ => simp [BAdj] at hbadj
    | side b' w =>
      rcases hbadj with ⟨rfl, hadjH⟩
      cases w with
      | rightPath idx' =>
        have hstep : idx.val + 1 = idx'.val ∨ idx'.val + 1 = idx.val := by
          rcases hadjH with h | h <;> simp [HDir] at h
          · exact Or.inl h
          · exact Or.inr h
        by_cases hpos' : 0 < idx'.val
        · exfalso; exact hy (Finset.mem_image.mpr ⟨BV.side b (HV.rightPath idx'),
            Finset.mem_image.mpr ⟨idx', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos'⟩, rfl⟩, rfl⟩)
        · right
          have h1 : idx'.val = 0 := by omega
          have h2 : idx.val = 1 := by omega
          exact ⟨by congr 3; exact Fin.ext h2, by congr 3; exact Fin.ext h1⟩
      | mid _ _ _ => rcases hadjH with h | h <;> simp only [HDir] at h; rcases h with ⟨_, _, _, h0⟩; omega
      | leftPath _ => rcases hadjH with h | h <;> simp [HDir] at h
      | wVert => rcases hadjH with h | h <;> simp [HDir] at h
      | branch _ _ => rcases hadjH with h | h <;> simp [HDir] at h
  have hSL_K3 : ∀ b, 1 ≤ (cutK3 (SL b)).card := by
    intro b
    obtain ⟨v, hv, hvQ⟩ := hhit (SL b) (by rw [hSL_card]; omega)
    have hcut := hH_cut (lift (SL b)) ⟨(u, v), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvQ⟩⟩
      (hlift_out (SL b)) (hlift_disj_ep (SL b))
    have hle := (Finset.card_le_card (hSL_sub b)).trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega
  have hSR_K3 : ∀ b, 1 ≤ (cutK3 (SR b)).card := by
    intro b
    obtain ⟨v, hv, hvQ⟩ := hhit (SR b) (by rw [hSR_card]; omega)
    have hcut := hH_cut (lift (SR b)) ⟨(u, v), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvQ⟩⟩
      (hlift_out (SR b)) (hlift_disj_ep (SR b))
    have hle := (Finset.card_le_card (hSR_sub b)).trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega
  let allToK3 : Finset ((Pair m × BV s) × (Pair m × BV s)) :=
    ((Finset.univ : Finset (Pair m × BV s)) ×ˢ K3).filter (fun p => H.Adj p.1 p.2)
  have hallToK3_le : allToK3.card ≤ 6 := by
    have h1 : allToK3.card = ∑ z ∈ K3, (hNbrs H z).card := by
      have hgrp : allToK3.card = ∑ z ∈ K3, (allToK3.filter (fun p => p.2 = z)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        have : allToK3.filter (fun p => p.2 ∈ K3) = allToK3 :=
          Finset.filter_true_of_mem (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
        rw [this]
      rw [hgrp]
      apply Finset.sum_congr rfl
      intro z hz
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => by
          simp only [Finset.mem_filter, allToK3, Finset.mem_product, hNbrs, Finset.mem_univ, true_and] at hp ⊢
          exact SimpleGraph.Adj.symm (hp.2 ▸ hp.1.2))
        (fun p₁ h₁ p₂ h₂ heq => Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
        (fun x hx => ⟨(x, z), by
          simp only [Finset.mem_filter, allToK3, Finset.mem_product, hNbrs, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨⟨hz, SimpleGraph.Adj.symm hx⟩, trivial⟩, rfl⟩)
    rw [h1]
    have hK3_card : K3.card = 3 := by
      simp only [K3, lift]
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
    calc
      ∑ z ∈ K3, (hNbrs H z).card ≤ ∑ _z ∈ K3, 2 := by
        apply Finset.sum_le_sum; intro z hz
        by_cases hzQ : z ∈ VQ
        · rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
          exact (hH_deg2 (u, v) hzQ (hno_ep v)).le
        · have : hNbrs H z = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw; exact hzQ (hH_sub z w (Finset.mem_filter.mp hw).2).1
          rw [this]; simp
      _ = 2 * K3.card := by simp [mul_comm]
      _ = 6 := by rw [hK3_card]
  let big5 := cutK3 S5 ∪ cutK3 (SL false) ∪ cutK3 (SR false) ∪ cutK3 (SL true) ∪ cutK3 (SR true)
  have hcutK3_disj : ∀ {A B : Finset (BV s)}, Disjoint A B → Disjoint (cutK3 A) (cutK3 B) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hpA).1).1
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hpB).1).1
    rcases Finset.mem_image.mp h1 with ⟨v₁, hv₁, heq₁⟩
    rcases Finset.mem_image.mp h2 with ⟨v₂, hv₂, heq₂⟩
    have hv : v₁ = v₂ := by simpa using congrArg Prod.snd (heq₁.trans heq₂.symm)
    subst hv
    exact Finset.disjoint_left.mp hAB hv₁ hv₂
  have h5_card : big5.card = (cutK3 S5).card + (cutK3 (SL false)).card + (cutK3 (SR false)).card +
      (cutK3 (SL true)).card + (cutK3 (SR true)).card := by
    have hd1 : Disjoint S5 (SL false) := Finset.disjoint_left.mpr (by
      intro v h1 h2; rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h)
    have hd2 : Disjoint (S5 ∪ SL false) (SR false) := Finset.disjoint_left.mpr (by
      intro v h1 h2; rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1 <;>
        (rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h))
    have hd3 : Disjoint (S5 ∪ SL false ∪ SR false) (SL true) := Finset.disjoint_left.mpr (by
      intro v h1 h2; rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1 <;>
          (rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h)
      · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h)
    have hd4 : Disjoint (S5 ∪ SL false ∪ SR false ∪ SL true) (SR true) := Finset.disjoint_left.mpr (by
      intro v h1 h2; rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1 <;>
            (rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h)
        · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; cases h)
    have hcutU : ∀ A B, cutK3 (A ∪ B) = cutK3 A ∪ cutK3 B := by
      intro A B; ext ⟨x, y⟩
      simp only [cutK3, lift, Finset.image_union, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product]; tauto
    dsimp only [big5]
    rw [Finset.card_union_of_disjoint (by rw [← hcutU, ← hcutU, ← hcutU]; exact hcutK3_disj hd4),
      Finset.card_union_of_disjoint (by rw [← hcutU, ← hcutU]; exact hcutK3_disj hd3),
      Finset.card_union_of_disjoint (by rw [← hcutU]; exact hcutK3_disj hd2),
      Finset.card_union_of_disjoint (hcutK3_disj hd1)]
  have hbig5_sub : big5 ⊆ allToK3 := by
    intro p hp
    simp only [big5, cutK3, allToK3, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ((((⟨⟨_, h2⟩, h3⟩ | ⟨⟨_, h2⟩, h3⟩) | ⟨⟨_, h2⟩, h3⟩) | ⟨⟨_, h2⟩, h3⟩) | ⟨⟨_, h2⟩, h3⟩) <;>
      exact ⟨h2, h3⟩
  have hbig5_eq : big5 = allToK3 := by
    apply Finset.eq_of_subset_of_card_le hbig5_sub
    have := hSL_K3 false; have := hSL_K3 true; have := hSR_K3 false; have := hSR_K3 true
    omega
  have hSL_K3_eq : ∀ b, (cutK3 (SL b)).card = 1 := by
    have := Finset.card_le_card hbig5_sub
    have := hSL_K3 false; have := hSL_K3 true; have := hSR_K3 false; have := hSR_K3 true
    intro b; cases b <;> omega
  have hSR_K3_eq : ∀ b, (cutK3 (SR b)).card = 1 := by
    have := Finset.card_le_card hbig5_sub
    have := hSL_K3 false; have := hSL_K3 true; have := hSR_K3 false; have := hSR_K3 true
    intro b; cases b <;> omega
  have hno_K3 : ∀ (v : BV s) (z : Fin 3),
      v ∉ S5 → v ∉ SL false → v ∉ SR false → v ∉ SL true → v ∉ SR true →
      ¬ H.Adj (u, v) (u, BV.clique z) := by
    intro v z h1 h2 h3 h4 h5 hadj
    have hmem : ((u, v), (u, BV.clique z)) ∈ allToK3 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨BV.clique z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, rfl⟩⟩, hadj⟩
    rw [← hbig5_eq] at hmem
    have hmem_cut : ∀ A : Finset (BV s), ((u, v), (u, BV.clique z)) ∈ cutK3 A → v ∈ A := by
      intro A hA
      have hfst := (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).1
      rcases Finset.mem_image.mp hfst with ⟨w, hw, heq⟩
      have hvw : w = v := congrArg Prod.snd heq
      exact hvw ▸ hw
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · rcases Finset.mem_union.mp hmem with hmem | hmem
      · rcases Finset.mem_union.mp hmem with hmem | hmem
        · rcases Finset.mem_union.mp hmem with hmem | hmem
          · exact h1 (hmem_cut S5 hmem)
          · exact h2 (hmem_cut (SL false) hmem)
        · exact h3 (hmem_cut (SR false) hmem)
      · exact h4 (hmem_cut (SL true) hmem)
    · exact h5 (hmem_cut (SR true) hmem)
  refine ⟨?_, ?_, ?_⟩
  · intro b w z hL hR
    apply hno_K3 (BV.side b w) z
    · intro h; rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
    · intro h; rcases Finset.mem_image.mp h with ⟨x, hx, h'⟩
      injection h' with _ hw; exact hL x (Finset.mem_filter.mp hx).2 hw.symm
    · intro h; rcases Finset.mem_image.mp h with ⟨x, hx, h'⟩
      injection h' with _ hw; exact hR x (Finset.mem_filter.mp hx).2 hw.symm
    · intro h; rcases Finset.mem_image.mp h with ⟨x, hx, h'⟩
      injection h' with _ hw; exact hL x (Finset.mem_filter.mp hx).2 hw.symm
    · intro h; rcases Finset.mem_image.mp h with ⟨x, hx, h'⟩
      injection h' with _ hw; exact hR x (Finset.mem_filter.mp hx).2 hw.symm
  · intro b
    obtain ⟨v, hv, hvQ⟩ := hhit (SL b) (by rw [hSL_card]; omega)
    have hcut := hH_cut (lift (SL b)) ⟨(u, v), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvQ⟩⟩
      (hlift_out (SL b)) (hlift_disj_ep (SL b))
    have hnot_sub : ¬ (cutEdges H (lift (SL b)) ⊆ cutK3 (SL b)) := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [hSL_K3_eq b] at this; omega
    obtain ⟨p, hp1, hp2⟩ := Finset.not_subset.mp hnot_sub
    have hmem := hSL_sub b hp1
    rcases Finset.mem_union.mp hmem with h | h
    · exact (hp2 h).elim
    · rw [Finset.mem_singleton] at h
      have hp_adj := (Finset.mem_filter.mp hp1).2
      rw [h] at hp_adj; exact hp_adj
  · intro b
    obtain ⟨v, hv, hvQ⟩ := hhit (SR b) (by rw [hSR_card]; omega)
    have hcut := hH_cut (lift (SR b)) ⟨(u, v), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, hvQ⟩⟩
      (hlift_out (SR b)) (hlift_disj_ep (SR b))
    have hnot_sub : ¬ (cutEdges H (lift (SR b)) ⊆ cutK3 (SR b)) := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [hSR_K3_eq b] at this; omega
    obtain ⟨p, hp1, hp2⟩ := Finset.not_subset.mp hnot_sub
    have hmem := hSR_sub b hp1
    rcases Finset.mem_union.mp hmem with h | h
    · exact (hp2 h).elim
    · rw [Finset.mem_singleton] at h
      have hp_adj := (Finset.mem_filter.mp hp1).2
      rw [h] at hp_adj; exact hp_adj
lemma block_rigidity_rows {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card)
    (hno_K3_core : ∀ (b : Bool) (w : HV s) (z : Fin 3),
      (∀ x : Fin (s + 1), x.val < s → w ≠ HV.leftPath x) →
      (∀ x : Fin (s + 1), 0 < x.val → w ≠ HV.rightPath x) →
      ¬ H.Adj (u, BV.side b w) (u, BV.clique z)) :
    (∀ (b : Bool) (t : Fin 15),
      (∀ c : Fin s, (u, BV.side b (HV.mid t 0 c)) ∈ VQ) ∧
      (∀ (k : ℕ) (hk : k < s - 1),
        H.Adj (u, BV.side b (HV.mid t 0 ⟨k, by omega⟩)) (u, BV.side b (HV.mid t 0 ⟨k + 1, by omega⟩)))) ∧
    (∀ (b : Bool) (t : Fin 15),
      (∀ c : Fin s, (u, BV.side b (HV.mid t 2 c)) ∈ VQ) ∧
      (∀ (k : ℕ) (hk : k < s - 1),
        H.Adj (u, BV.side b (HV.mid t 2 ⟨k, by omega⟩)) (u, BV.side b (HV.mid t 2 ⟨k + 1, by omega⟩)))) ∧
    (∀ (b : Bool) (t : Fin 15),
      (u, BV.side b (HV.branch t false)) ∈ VQ ∧
      (u, BV.side b (HV.branch t true)) ∈ VQ ∧
      (∀ c : Fin s, (u, BV.side b (HV.mid t 1 c)) ∈ VQ) ∧
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 1 ⟨0, by omega⟩)) ∧
      H.Adj (u, BV.side b (HV.mid t 1 ⟨s - 1, by omega⟩)) (u, BV.side b (HV.branch t true)) ∧
      (∀ (k : ℕ) (hk : k < s - 1),
        H.Adj (u, BV.side b (HV.mid t 1 ⟨k, by omega⟩)) (u, BV.side b (HV.mid t 1 ⟨k + 1, by omega⟩)))) := by
  have hs3 : 3 ≤ s := by omega
  let Vu : Finset (BV s) := Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)
  have hnear' : WVal s - (s - 2) < Vu.card := hnear
  have hhit : ∀ A : Finset (BV s), s - 2 ≤ A.card → ∃ v ∈ A, (u, v) ∈ VQ := by
    intro A hA; by_contra hnone; push Not at hnone
    have hdisj : Disjoint Vu A := Finset.disjoint_left.mpr (fun v hv hvA => hnone v hvA (Finset.mem_filter.mp hv).2)
    have hcard : Vu.card + A.card ≤ WVal s := by
      rw [← Finset.card_union_of_disjoint hdisj, ← card_BV s]; exact Finset.card_le_univ _
    omega
  have hno_ext : ∀ (v : BV s),
      (∀ b ℓ, v ≠ BV.side b (aPort s hs3 ℓ)) →
      (∀ b ℓ, v ≠ BV.side b (bPort s hs3 ℓ)) →
      ∀ y : Pair m × BV s, H.Adj (u, v) y → y.1 = u ∧ BAdj s hs3 v y.2 := by
    intro v hna hnb y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact ⟨h1.symm, h2⟩
    · exact (hnb (srcSide e) e.2.2 (by simpa [tailV] using congrArg Prod.snd h1)).elim
    · exact (hna (dstSide π e) (nxt e.1 e.2).2 (by simpa [headV] using congrArg Prod.snd h2)).elim
  have hint_card_aux : ∀ (b : Bool) (t : Fin 15) (r : Fin 3),
      ((Finset.univ.filter (fun c : Fin s => 0 < c.val ∧ c.val < s - 1)).image
        (fun c => BV.side b (HV.mid t r c))).card = s - 2 := by
    intro b t r
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
    let c0 : Fin s := ⟨0, by omega⟩
    let cs : Fin s := ⟨s - 1, by omega⟩
    have : Finset.univ.filter (fun c : Fin s => 0 < c.val ∧ c.val < s - 1) =
        (Finset.univ.erase c0).erase cs := by
      ext ⟨x, hx⟩; simp [c0, cs, Fin.ext_iff]; omega
    rw [this, Finset.card_erase_of_mem (by simp [c0, cs, Fin.ext_iff]; omega),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hrow02 : ∀ (b : Bool) (t : Fin 15) (r : Fin 3), r = 0 ∨ r = 2 →
      (∀ c : Fin s, (u, BV.side b (HV.mid t r c)) ∈ VQ) ∧
      (∀ (k : ℕ) (hk : k < s - 1),
        H.Adj (u, BV.side b (HV.mid t r ⟨k, by omega⟩)) (u, BV.side b (HV.mid t r ⟨k + 1, by omega⟩))) := by
    intro b t r hr
    let f : Fin ((s - 1) + 1) → Pair m × BV s := fun i => (u, BV.side b (HV.mid t r ⟨i.val, by omega⟩))
    let intA : Finset (BV s) :=
      (Finset.univ.filter (fun c : Fin s => 0 < c.val ∧ c.val < s - 1)).image (fun c => BV.side b (HV.mid t r c))
    obtain ⟨v0, hv0, hv0Q⟩ := hhit intA (by rw [hint_card_aux])
    rcases Finset.mem_image.mp hv0 with ⟨c0, hc0, rfl⟩
    have hc0' := (Finset.mem_filter.mp hc0).2
    have ⟨hV, hA⟩ := path_chain_in_H hH_sub hH_deg2 f (fun i _ _ => hno_ep _) (fun i h1 h2 => by
      intro y hy
      have hadj : H.Adj (f i) y := (Finset.mem_filter.mp hy).2
      have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.mid t r ⟨i.val, by omega⟩))
        (fun b' ℓ h => by
          unfold aPort at h; split_ifs at h
          · cases h
          · injection h with _ hv; injection hv with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
        (fun b' ℓ h => by
          unfold bPort at h; split_ifs at h
          · cases h
          · injection h with _ hv; injection hv with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
        y hadj
      rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
      cases yv with
      | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
      | midPath _ => simp [BAdj] at hbadj
      | side b' w =>
        rcases hbadj with ⟨rfl, hadjH⟩
        cases w with
        | mid t' r' c' =>
          rcases hadjH with h | h
          · rcases h with ⟨rfl, rfl, hst⟩ | ⟨_, _, hst, _, _⟩
            · dsimp only at hst
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by congr 3; exact Fin.ext (by dsimp only; omega)))
            · dsimp only at hst; omega
          · rcases h with ⟨rfl, rfl, hst⟩ | ⟨_, _, _, _, hst⟩
            · dsimp only at hst
              exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext (by dsimp only; omega)))
            · dsimp only at hst; omega
        | leftPath _ => rcases hadjH with h | h <;> simp only [HDir] at h
        | rightPath _ => rcases hadjH with h | h <;> simp only [HDir] at h; rcases h with ⟨_, _, hst, _⟩; omega
        | wVert => rcases hadjH with h | h <;> simp only [HDir] at h; rcases h with ⟨_, _, hst⟩; omega
        | branch _ side' =>
          cases side' <;> rcases hadjH with h | h <;> simp only [HDir] at h
          · rcases h with ⟨_, hst⟩; omega
          · rcases h with ⟨_, hst⟩; omega)
      ⟨c0.val, by omega⟩ hc0'.1 hc0'.2 hv0Q
    exact ⟨fun c => hV ⟨c.val, by omega⟩, hA⟩
  refine ⟨fun b t => hrow02 b t 0 (Or.inl rfl), fun b t => hrow02 b t 2 (Or.inr rfl), ?_⟩
  intro b t
  let f : Fin ((s + 1) + 1) → Pair m × BV s := fun i =>
    if h0 : i.val = 0 then (u, BV.side b (HV.branch t false))
    else if hlast : i.val = s + 1 then (u, BV.side b (HV.branch t true))
    else (u, BV.side b (HV.mid t 1 ⟨i.val - 1, by omega⟩))
  let intA : Finset (BV s) := Finset.univ.image (fun c : Fin s => BV.side b (HV.mid t 1 c))
  have hint_card : intA.card = s := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_univ, Fintype.card_fin]
  obtain ⟨v0, hv0, hv0Q⟩ := hhit intA (by omega)
  rcases Finset.mem_image.mp hv0 with ⟨c0, _, rfl⟩
  have hf_mid : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k < s + 1),
      f ⟨k, by omega⟩ = (u, BV.side b (HV.mid t 1 ⟨k - 1, by omega⟩)) := by
    intro k hk1 hk2; simp only [f, show ¬ k = 0 by omega, show ¬ k = s + 1 by omega, ↓reduceDIte]
  have ⟨hV, hA⟩ := path_chain_in_H hH_sub hH_deg2 f (fun i _ _ => by
    dsimp only [f]; split_ifs <;> exact hno_ep _) (fun i h1 h2 => by
    rw [show f i = (u, BV.side b (HV.mid t 1 ⟨i.val - 1, by omega⟩)) from hf_mid i.val h1 h2]
    intro y hy
    have hadj : H.Adj (u, BV.side b (HV.mid t 1 ⟨i.val - 1, by omega⟩)) y := (Finset.mem_filter.mp hy).2
    have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.mid t 1 ⟨i.val - 1, by omega⟩))
      (fun b' ℓ h => by unfold aPort at h; split_ifs at h <;> cases h)
      (fun b' ℓ h => by unfold bPort at h; split_ifs at h <;> cases h)
      y hadj
    rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
    cases yv with
    | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
    | midPath _ => simp [BAdj] at hbadj
    | side b' w =>
      rcases hbadj with ⟨rfl, hadjH⟩
      cases w with
      | branch t' side' =>
        cases side'
        · rcases hadjH with h | h <;> simp [HDir] at h
          rcases h with ⟨rfl, hc0'⟩
          have hi1 : i.val = 1 := by omega
          exact Finset.mem_insert.mpr (Or.inl (by simp [f, hi1]))
        · rcases hadjH with h | h <;> simp [HDir] at h
          rcases h with ⟨rfl, hcs'⟩
          have his : i.val = s := by omega
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by simp [f, his]))
      | mid t' r' c' =>
        rcases hadjH with (⟨rfl, rfl, hst⟩ | ⟨_, hr', _, _, _⟩) | (⟨rfl, rfl, hst⟩ | ⟨_, _, _, hr', _⟩)
        · dsimp only at hst
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
            rw [hf_mid (i.val + 1) (by omega) (by omega)]; congr 3; exact Fin.ext (by dsimp only; omega)))
        · exact absurd hr' (by decide)
        · dsimp only at hst
          exact Finset.mem_insert.mpr (Or.inl (by
            rw [hf_mid (i.val - 1) (by omega) (by omega)]; congr 3; exact Fin.ext (by dsimp only; omega)))
        · exact absurd hr' (by decide)
      | leftPath _ => rcases hadjH with h | h <;> simp [HDir] at h
      | rightPath _ => rcases hadjH with h | h <;> simp [HDir] at h
      | wVert => rcases hadjH with h | h <;> simp [HDir] at h)
    ⟨c0.val + 1, by have := c0.isLt; omega⟩ (by dsimp only; omega) (by dsimp only; have := c0.isLt; omega)
    (by rw [hf_mid (c0.val + 1) (by omega) (by have := c0.isLt; omega)]; simpa using hv0Q)
  have hne0 : s ≠ 0 := by omega
  refine ⟨by simpa [f] using hV ⟨0, by omega⟩, by simpa [f] using hV ⟨s + 1, by omega⟩,
    fun c => by simpa [hf_mid (c.val + 1) (by omega) (by have := c.isLt; omega)] using hV ⟨c.val + 1, by have := c.isLt; omega⟩,
    by simpa [f, hne0, hf_mid 1 (by omega) (by omega)] using hA 0 (by omega),
    by simpa [f, hne0, hf_mid s (by omega) (by omega)] using hA s (by omega),
    fun k hk => by simpa [hf_mid (k + 1) (by omega) (by omega), hf_mid (k + 2) (by omega) (by omega)] using hA (k + 1) (by omega)⟩
lemma block_rigidity_theta_sync {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (hH_cut : ∀ S : Finset (Pair m × BV s),
      (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hout : ∃ w ∈ VQ, w.1 ≠ u)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card) :
    (∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩))) ∧
    (∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩))) ∧
    (∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩))) := by
  have hs3 : 3 ≤ s := by omega
  let lift (A : Finset (BV s)) : Finset (Pair m × BV s) := A.image (fun v => (u, v))
  have hlift_disj_ep : ∀ A : Finset (BV s), Disjoint (lift A) ep := by
    intro A; rw [Finset.disjoint_left]; intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩; exact hno_ep v
  have hlift_out : ∀ A : Finset (BV s), (VQ \ lift A).Nonempty := by
    intro A; rcases hout with ⟨w, hwV, hwu⟩
    refine ⟨w, Finset.mem_sdiff.mpr ⟨hwV, ?_⟩⟩
    intro hwA; rcases Finset.mem_image.mp hwA with ⟨v, _, heq⟩
    exact hwu (congrArg Prod.fst heq).symm
  have hno_ext : ∀ (v : BV s),
      (∀ b ℓ, v ≠ BV.side b (aPort s hs3 ℓ)) →
      (∀ b ℓ, v ≠ BV.side b (bPort s hs3 ℓ)) →
      ∀ y : Pair m × BV s, H.Adj (u, v) y → y.1 = u ∧ BAdj s hs3 v y.2 := by
    intro v hna hnb y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact ⟨h1.symm, h2⟩
    · exact (hnb (srcSide e) e.2.2 (by simpa [tailV] using congrArg Prod.snd h1)).elim
    · exact (hna (dstSide π e) (nxt e.1 e.2).2 (by simpa [headV] using congrArg Prod.snd h2)).elim
  obtain ⟨hno_K3_core, _, _⟩ :=
    block_rigidity_K3 hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  obtain ⟨hrow0, hrow2, hrow1⟩ :=
    block_rigidity_rows hs π nxt H hHle VQ ep hH_sub hH_deg2 u hno_ep hnear hno_K3_core
  have hbranch_L_nbrs : ∀ (b : Bool) (t : Fin 15),
      hNbrs H (u, BV.side b (HV.branch t false)) ⊆
        {(u, BV.side b (HV.mid t 1 ⟨0, by omega⟩)),
         (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)),
         (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩))} := by
    intro b t y hy
    have hadj := (Finset.mem_filter.mp hy).2
    have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.branch t false))
      (fun _ _ h => by unfold aPort at h; split_ifs at h <;> cases h)
      (fun _ _ h => by unfold bPort at h; split_ifs at h <;> cases h)
      y hadj
    rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
    cases yv with
    | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
    | midPath _ => simp [BAdj] at hbadj
    | side b' w =>
      rcases hbadj with ⟨rfl, hadjH⟩
      cases w with
      | mid t' r' c' =>
        rcases hadjH with h | h <;> simp [HDir] at h
        rcases h with ⟨rfl, hc0⟩
        have hc' : c' = ⟨0, by omega⟩ := Fin.ext hc0
        rw [hc']
        fin_cases r' <;> simp
      | _ => rcases hadjH with h | h <;> simp [HDir] at h
  have hbranch_R_nbrs : ∀ (b : Bool) (t : Fin 15),
      hNbrs H (u, BV.side b (HV.branch t true)) ⊆
        {(u, BV.side b (HV.mid t 1 ⟨s - 1, by omega⟩)),
         (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)),
         (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩))} := by
    intro b t y hy
    have hadj := (Finset.mem_filter.mp hy).2
    have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.branch t true))
      (fun _ _ h => by unfold aPort at h; split_ifs at h <;> cases h)
      (fun _ _ h => by unfold bPort at h; split_ifs at h <;> cases h)
      y hadj
    rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
    cases yv with
    | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
    | midPath _ => simp [BAdj] at hbadj
    | side b' w =>
      rcases hbadj with ⟨rfl, hadjH⟩
      cases w with
      | mid t' r' c' =>
        rcases hadjH with h | h <;> simp [HDir] at h
        rcases h with ⟨rfl, hcs⟩
        have hc' : c' = ⟨s - 1, by omega⟩ := Fin.ext hcs
        rw [hc']
        fin_cases r' <;> simp
      | _ => rcases hadjH with h | h <;> simp [HDir] at h
  have htheta_xor_L : ∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩)) := by
    intro b t
    exact deg2_triple_xor (hH_deg2 _ (hrow1 b t).1 (hno_ep _)) (hbranch_L_nbrs b t)
      (by intro h; injection h with _ h1; injection h1 with _ h2; cases h2)
      (by intro h; injection h with _ h1; injection h1 with _ h2; cases h2)
      (by intro h; injection h with _ h1; injection h1 with _ h2; cases h2)
      (hrow1 b t).2.2.2.1
  have htheta_xor_R : ∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩)) := by
    intro b t
    exact deg2_triple_xor (hH_deg2 _ (hrow1 b t).2.1 (hno_ep _)) (hbranch_R_nbrs b t)
      (by intro h; injection h with _ h1; injection h1 with _ h2; cases h2)
      (by intro h; injection h with _ h1; injection h1 with _ h2; cases h2)
      (by intro h; injection h with _ h1; injection h1 with _ h2; cases h2)
      (SimpleGraph.Adj.symm (hrow1 b t).2.2.2.2.1)
  have hno_closed_sub : ∀ (A : Finset (BV s)),
      (∃ v ∈ A, (u, v) ∈ VQ) →
      (∀ v ∈ A, 2 ≤ (A.filter (fun w => H.Adj (u, v) (u, w))).card) → False := by
    intro A ⟨v0, hv0A, hv0Q⟩ h2in
    have hcut := hH_cut (lift A) ⟨(u, v0), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨v0, hv0A, rfl⟩, hv0Q⟩⟩
      (hlift_out A) (hlift_disj_ep A)
    have hempty : cutEdges H (lift A) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ⟨x, y⟩ hp
      simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      rcases hp with ⟨⟨hx, hy⟩, hadj⟩
      rcases Finset.mem_image.mp hx with ⟨vx, hvx, rfl⟩
      have hvxQ : (u, vx) ∈ VQ := (hH_sub _ _ hadj).1
      have hdeg := hH_deg2 (u, vx) hvxQ (hno_ep vx)
      let inNbrs := (A.filter (fun w => H.Adj (u, vx) (u, w))).image (fun w => (u, w))
      have hin_sub : inNbrs ⊆ hNbrs H (u, vx) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      have hin_card : 2 ≤ inNbrs.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
        exact h2in vx hvx
      have hin_eq : inNbrs = hNbrs H (u, vx) := Finset.eq_of_subset_of_card_le hin_sub (by omega)
      have hy_in : y ∈ inNbrs := by rw [hin_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      rcases Finset.mem_image.mp hy_in with ⟨w, hw, rfl⟩
      exact hy (Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, rfl⟩)
    rw [hempty] at hcut; simp at hcut
  have htheta_sync : ∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) := by
    intro b t
    have h2card : ∀ {A : Finset (BV s)} {v w₁ w₂ : BV s},
        H.Adj (u, v) (u, w₁) → H.Adj (u, v) (u, w₂) → w₁ ≠ w₂ → w₁ ∈ A → w₂ ∈ A →
        2 ≤ (A.filter (fun w => H.Adj (u, v) (u, w))).card := by
      intro A v w₁ w₂ ha1 ha2 hne h1 h2
      have hsub : ({w₁, w₂} : Finset (BV s)) ⊆ A.filter (fun w => H.Adj (u, v) (u, w)) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_filter.mpr ⟨h1, ha1⟩
        · rw [Finset.mem_singleton] at hz; subst hz; exact Finset.mem_filter.mpr ⟨h2, ha2⟩
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    constructor
    · intro hL0
      by_contra hRn2
      have hR0 : H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩)) :=
        not_not.mp ((htheta_xor_R b t).not.mp hRn2)
      let A : Finset (BV s) :=
        {BV.side b (HV.branch t false), BV.side b (HV.branch t true)} ∪
        Finset.univ.image (fun c : Fin s => BV.side b (HV.mid t 0 c)) ∪
        Finset.univ.image (fun c : Fin s => BV.side b (HV.mid t 1 c))
      apply hno_closed_sub A ⟨BV.side b (HV.branch t false), by simp [A], (hrow1 b t).1⟩
      intro v hv
      simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hv
      rcases hv with ((rfl | rfl) | ⟨c, rfl⟩) | ⟨c, rfl⟩
      · exact h2card hL0 (hrow1 b t).2.2.2.1 (by intro h; cases h) (by simp [A]) (by simp [A])
      · exact h2card hR0 (SimpleGraph.Adj.symm (hrow1 b t).2.2.2.2.1) (by intro h; cases h) (by simp [A]) (by simp [A])
      · by_cases hc0 : c.val = 0
        · have hce : c = ⟨0, by omega⟩ := Fin.ext hc0; rw [hce]
          exact h2card (SimpleGraph.Adj.symm hL0) ((hrow0 b t).2 0 (by omega)) (by intro h; cases h) (by simp [A]) (by simp [A])
        · by_cases hcs : c.val = s - 1
          · have hce : c = ⟨s - 1, by omega⟩ := Fin.ext hcs; rw [hce]
            have hp : H.Adj (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩)) (u, BV.side b (HV.mid t 0 ⟨s - 2, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show s - 2 + 1 = s - 1 by omega] using (hrow0 b t).2 (s - 2) (by omega))
            exact h2card (SimpleGraph.Adj.symm hR0) hp (by intro h; cases h) (by simp [A]) (by simp [A])
          · have hp : H.Adj (u, BV.side b (HV.mid t 0 c)) (u, BV.side b (HV.mid t 0 ⟨c.val - 1, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show c.val - 1 + 1 = c.val by omega] using (hrow0 b t).2 (c.val - 1) (by omega))
            exact h2card hp ((hrow0 b t).2 c.val (by omega))
              (by intro h; injection h with _ h1; injection h1 with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
              (by simp [A]) (by simp [A])
      · by_cases hc0 : c.val = 0
        · have hce : c = ⟨0, by omega⟩ := Fin.ext hc0; rw [hce]
          exact h2card (SimpleGraph.Adj.symm (hrow1 b t).2.2.2.1) ((hrow1 b t).2.2.2.2.2 0 (by omega)) (by intro h; cases h) (by simp [A]) (by simp [A])
        · by_cases hcs : c.val = s - 1
          · have hce : c = ⟨s - 1, by omega⟩ := Fin.ext hcs; rw [hce]
            have hp : H.Adj (u, BV.side b (HV.mid t 1 ⟨s - 1, by omega⟩)) (u, BV.side b (HV.mid t 1 ⟨s - 2, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show s - 2 + 1 = s - 1 by omega] using (hrow1 b t).2.2.2.2.2 (s - 2) (by omega))
            exact h2card (hrow1 b t).2.2.2.2.1 hp (by intro h; cases h) (by simp [A]) (by simp [A])
          · have hp : H.Adj (u, BV.side b (HV.mid t 1 c)) (u, BV.side b (HV.mid t 1 ⟨c.val - 1, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show c.val - 1 + 1 = c.val by omega] using (hrow1 b t).2.2.2.2.2 (c.val - 1) (by omega))
            exact h2card hp ((hrow1 b t).2.2.2.2.2 c.val (by omega))
              (by intro h; injection h with _ h1; injection h1 with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
              (by simp [A]) (by simp [A])
    · intro hR2
      by_contra hLn0
      have hL2 : H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩)) :=
        not_not.mp ((htheta_xor_L b t).not.mp hLn0)
      let A : Finset (BV s) :=
        {BV.side b (HV.branch t false), BV.side b (HV.branch t true)} ∪
        Finset.univ.image (fun c : Fin s => BV.side b (HV.mid t 2 c)) ∪
        Finset.univ.image (fun c : Fin s => BV.side b (HV.mid t 1 c))
      apply hno_closed_sub A ⟨BV.side b (HV.branch t false), by simp [A], (hrow1 b t).1⟩
      intro v hv
      simp only [A, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hv
      rcases hv with ((rfl | rfl) | ⟨c, rfl⟩) | ⟨c, rfl⟩
      · exact h2card hL2 (hrow1 b t).2.2.2.1 (by intro h; cases h) (by simp [A]) (by simp [A])
      · exact h2card hR2 (SimpleGraph.Adj.symm (hrow1 b t).2.2.2.2.1) (by intro h; cases h) (by simp [A]) (by simp [A])
      · by_cases hc0 : c.val = 0
        · have hce : c = ⟨0, by omega⟩ := Fin.ext hc0; rw [hce]
          exact h2card (SimpleGraph.Adj.symm hL2) ((hrow2 b t).2 0 (by omega)) (by intro h; cases h) (by simp [A]) (by simp [A])
        · by_cases hcs : c.val = s - 1
          · have hce : c = ⟨s - 1, by omega⟩ := Fin.ext hcs; rw [hce]
            have hp : H.Adj (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) (u, BV.side b (HV.mid t 2 ⟨s - 2, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show s - 2 + 1 = s - 1 by omega] using (hrow2 b t).2 (s - 2) (by omega))
            exact h2card (SimpleGraph.Adj.symm hR2) hp (by intro h; cases h) (by simp [A]) (by simp [A])
          · have hp : H.Adj (u, BV.side b (HV.mid t 2 c)) (u, BV.side b (HV.mid t 2 ⟨c.val - 1, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show c.val - 1 + 1 = c.val by omega] using (hrow2 b t).2 (c.val - 1) (by omega))
            exact h2card hp ((hrow2 b t).2 c.val (by omega))
              (by intro h; injection h with _ h1; injection h1 with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
              (by simp [A]) (by simp [A])
      · by_cases hc0 : c.val = 0
        · have hce : c = ⟨0, by omega⟩ := Fin.ext hc0; rw [hce]
          exact h2card (SimpleGraph.Adj.symm (hrow1 b t).2.2.2.1) ((hrow1 b t).2.2.2.2.2 0 (by omega)) (by intro h; cases h) (by simp [A]) (by simp [A])
        · by_cases hcs : c.val = s - 1
          · have hce : c = ⟨s - 1, by omega⟩ := Fin.ext hcs; rw [hce]
            have hp : H.Adj (u, BV.side b (HV.mid t 1 ⟨s - 1, by omega⟩)) (u, BV.side b (HV.mid t 1 ⟨s - 2, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show s - 2 + 1 = s - 1 by omega] using (hrow1 b t).2.2.2.2.2 (s - 2) (by omega))
            exact h2card (hrow1 b t).2.2.2.2.1 hp (by intro h; cases h) (by simp [A]) (by simp [A])
          · have hp : H.Adj (u, BV.side b (HV.mid t 1 c)) (u, BV.side b (HV.mid t 1 ⟨c.val - 1, by omega⟩)) :=
              SimpleGraph.Adj.symm (by simpa [show c.val - 1 + 1 = c.val by omega] using (hrow1 b t).2.2.2.2.2 (c.val - 1) (by omega))
            exact h2card hp ((hrow1 b t).2.2.2.2.2 c.val (by omega))
              (by intro h; injection h with _ h1; injection h1 with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
              (by simp [A]) (by simp [A])
  exact ⟨htheta_xor_L, htheta_xor_R, htheta_sync⟩
set_option maxHeartbeats 800000 in
lemma block_rigidity_theta {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (hH_cut : ∀ S : Finset (Pair m × BV s),
      (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hout : ∃ w ∈ VQ, w.1 ≠ u)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card) :
    let act (b : Bool) : Bool :=
      decide (H.Adj (u, BV.side b (HV.branch 0 false)) (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)))
    (∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩))) ∧
    (∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩))) ∧
    (∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩))) ∧
    (∀ b : Bool,
      H.Adj (u, BV.side b (HV.branch 0 false)) (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)) (u, BV.side b HV.wVert)) ∧
    (∀ b : Bool,
      H.Adj (u, BV.side b (HV.branch 14 true)) (u, BV.side b (HV.mid 14 2 ⟨s - 1, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.mid 14 2 ⟨s - 1, by omega⟩)) (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩))) ∧
    (∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      act b = true) := by
  intro act
  have hs3 : 3 ≤ s := by omega
  have hno_ext : ∀ (v : BV s),
      (∀ b ℓ, v ≠ BV.side b (aPort s hs3 ℓ)) →
      (∀ b ℓ, v ≠ BV.side b (bPort s hs3 ℓ)) →
      ∀ y : Pair m × BV s, H.Adj (u, v) y → y.1 = u ∧ BAdj s hs3 v y.2 := by
    intro v hna hnb y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact ⟨h1.symm, h2⟩
    · exact (hnb (srcSide e) e.2.2 (by simpa [tailV] using congrArg Prod.snd h1)).elim
    · exact (hna (dstSide π e) (nxt e.1 e.2).2 (by simpa [headV] using congrArg Prod.snd h2)).elim
  obtain ⟨hno_K3_core, _, _⟩ :=
    block_rigidity_K3 hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  obtain ⟨hrow0, hrow2, _⟩ :=
    block_rigidity_rows hs π nxt H hHle VQ ep hH_sub hH_deg2 u hno_ep hnear hno_K3_core
  obtain ⟨htheta_xor_L, htheta_xor_R, htheta_sync⟩ :=
    block_rigidity_theta_sync hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  let chainIn (b : Bool) (t : Fin 15) : Pair m × BV s :=
    if h : t.val = 0 then (u, BV.side b HV.wVert)
    else (u, BV.side b (HV.mid ⟨t.val - 1, by omega⟩ 2 ⟨s - 1, by omega⟩))
  let chainOut (b : Bool) (t : Fin 15) : Pair m × BV s :=
    if h : t.val = 14 then (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩))
    else (u, BV.side b (HV.mid ⟨t.val + 1, by omega⟩ 0 ⟨0, by omega⟩))
  have hchainIn_iff : ∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) (chainIn b t) := by
    intro b t
    have hsub : hNbrs H (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ⊆
        {(u, BV.side b (HV.mid t 0 ⟨1, by omega⟩)),
         (u, BV.side b (HV.branch t false)),
         chainIn b t} := by
      intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.mid t 0 ⟨0, by omega⟩))
        (fun _ _ h => by unfold aPort at h; split_ifs at h <;> cases h)
        (fun _ _ h => by
          unfold bPort at h; split_ifs at h
          · cases h
          · injection h with _ hv; injection hv with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
        y hadj
      rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
      cases yv with
      | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
      | midPath _ => simp [BAdj] at hbadj
      | side b' w =>
        rcases hbadj with ⟨rfl, hadjH⟩
        cases w with
        | branch t' side' =>
          cases side'
          · rcases hadjH with h | h <;> simp only [HDir] at h
            rcases h with ⟨rfl, _⟩; simp
          · rcases hadjH with h | h <;> simp only [HDir] at h; rcases h with ⟨_, hst⟩; omega
        | wVert =>
          rcases hadjH with h | h <;> simp only [HDir] at h
          have ht0 : t.val = 0 := h.1
          simp only [chainIn, ht0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr trivial)
        | mid t' r' c' =>
          rcases hadjH with (⟨rfl, rfl, hst⟩ | ⟨_, hr', _, _, _⟩) | (⟨rfl, rfl, hst⟩ | ⟨ht', hr', hc', _, _⟩)
          · exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext (by dsimp only at hst ⊢; omega)))
          · exact absurd hr' (by decide)
          · dsimp only at hst; omega
          · have ht0 : ¬ t.val = 0 := by omega
            have ht'eq : t' = ⟨t.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hr'eq : r' = 2 := Fin.ext hr'
            have hc'eq : c' = ⟨s - 1, by omega⟩ := Fin.ext hc'
            rw [ht'eq, hr'eq, hc'eq]
            simp only [chainIn, ht0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr trivial)
        | leftPath _ => rcases hadjH with h | h <;> simp only [HDir] at h
        | rightPath _ => rcases hadjH with h | h <;> simp only [HDir] at h; exact absurd h.2.1 (by decide)
    have hxor := deg2_triple_xor (hH_deg2 _ ((hrow0 b t).1 ⟨0, by omega⟩) (hno_ep _)) hsub
      (by intro h; injection h with _ h1; cases h1)
      (by intro h; dsimp only [chainIn] at h; split_ifs at h
          · injection h with _ h1; cases h1
          · injection h with _ h1; injection h1 with _ h2; injection h2 with _ hr _; exact absurd hr (by decide))
      (by intro h; dsimp only [chainIn] at h; split_ifs at h
          · injection h with _ h1; cases h1
          · injection h with _ h1; cases h1)
      ((hrow0 b t).2 0 (by omega))
    simpa [SimpleGraph.adj_comm] using hxor
  have hchainOut_iff : ∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) ↔
      ¬ H.Adj (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) (chainOut b t) := by
    intro b t
    have hsub : hNbrs H (u, BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩)) ⊆
        {(u, BV.side b (HV.mid t 2 ⟨s - 2, by omega⟩)),
         (u, BV.side b (HV.branch t true)),
         chainOut b t} := by
      intro y hy
      have hadj := (Finset.mem_filter.mp hy).2
      have ⟨hyu, hbadj⟩ := hno_ext (BV.side b (HV.mid t 2 ⟨s - 1, by omega⟩))
        (fun _ _ h => by
          unfold aPort at h; split_ifs at h
          · cases h
          · injection h with _ hv; injection hv with _ _ hc'; have := congrArg Fin.val hc'; dsimp only at this; omega)
        (fun _ _ h => by unfold bPort at h; split_ifs at h <;> cases h)
        y hadj
      rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
      cases yv with
      | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
      | midPath _ => simp [BAdj] at hbadj
      | side b' w =>
        rcases hbadj with ⟨rfl, hadjH⟩
        cases w with
        | branch t' side' =>
          cases side'
          · rcases hadjH with h | h <;> simp only [HDir] at h; rcases h with ⟨_, hst⟩; omega
          · rcases hadjH with h | h <;> simp only [HDir] at h
            rcases h with ⟨rfl, _⟩; simp
        | rightPath x =>
          rcases hadjH with h | h <;> simp only [HDir] at h
          have ht14 : t.val = 14 := h.1
          have hx0 : x = ⟨0, Nat.succ_pos s⟩ := Fin.ext h.2.2.2
          rw [hx0]; simp [chainOut, ht14]
        | mid t' r' c' =>
          rcases hadjH with (⟨rfl, rfl, hst⟩ | ⟨ht', _, _, hr', hc'⟩) | (⟨rfl, rfl, hst⟩ | ⟨_, _, _, hr', _⟩)
          · dsimp only at hst; have := c'.isLt; omega
          · have ht14 : ¬ t.val = 14 := by omega
            have ht'eq : t' = ⟨t.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hr'eq : r' = 0 := Fin.ext hr'
            have hc'eq : c' = ⟨0, by omega⟩ := Fin.ext hc'
            rw [ht'eq, hr'eq, hc'eq]
            simp [chainOut, ht14]
          · exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext (by dsimp only at hst ⊢; omega)))
          · exact absurd hr' (by decide)
        | leftPath _ => rcases hadjH with h | h <;> simp only [HDir] at h
        | wVert => rcases hadjH with h | h <;> simp only [HDir] at h; exact absurd h.2.1 (by decide)
    have hxor := deg2_triple_xor (hH_deg2 _ ((hrow2 b t).1 ⟨s - 1, by omega⟩) (hno_ep _)) hsub
      (by intro h; injection h with _ h1; cases h1)
      (by intro h; dsimp only [chainOut] at h; split_ifs at h
          · injection h with _ h1; cases h1
          · injection h with _ h1; injection h1 with _ h2; injection h2 with _ hr _; exact absurd hr (by decide))
      (by intro h; dsimp only [chainOut] at h; split_ifs at h
          · injection h with _ h1; cases h1
          · injection h with _ h1; cases h1)
      (SimpleGraph.Adj.symm (by simpa [show s - 2 + 1 = s - 1 by omega] using (hrow2 b t).2 (s - 2) (by omega)))
    simpa [SimpleGraph.adj_comm] using hxor
  have hdomino : ∀ (b : Bool) (t : Fin 15),
      H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 0 ⟨0, by omega⟩)) ↔
      act b = true := by
    intro b t
    rcases t with ⟨tv, htv⟩
    induction tv with
    | zero => simp [act]
    | succ r ih =>
      have hprev := ih (by omega)
      have hsync := htheta_sync b ⟨r, by omega⟩
      have hout_r := hchainOut_iff b ⟨r, by omega⟩
      have hin_r1 := hchainIn_iff b ⟨r + 1, htv⟩
      have hsame_edge : H.Adj (u, BV.side b (HV.mid ⟨r, by omega⟩ 2 ⟨s - 1, by omega⟩))
            (chainOut b ⟨r, by omega⟩) ↔
          H.Adj (u, BV.side b (HV.mid ⟨r + 1, htv⟩ 0 ⟨0, by omega⟩))
            (chainIn b ⟨r + 1, htv⟩) := by
        simp only [chainOut, chainIn, show ¬ r = 14 by omega, show ¬ r + 1 = 0 by omega, ↓reduceDIte,
          Nat.add_sub_cancel]
        exact H.adj_comm _ _
      tauto
  refine ⟨htheta_xor_L, htheta_xor_R, htheta_sync, ?_, ?_, hdomino⟩
  · intro b; simpa [chainIn] using hchainIn_iff b 0
  · intro b; simpa [chainOut] using hchainOut_iff b 14
lemma block_rigidity_aPort {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hno1 : ∀ e : EdgeId m, src e ≠ dst π e)
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (hH_cut : ∀ S : Finset (Pair m × BV s),
      (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hout : ∃ w ∈ VQ, w.1 ≠ u)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card) :
    let act (b : Bool) : Bool :=
      decide (H.Adj (u, BV.side b (HV.branch 0 false)) (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)))
    ∀ (b : Bool) (ℓ : Fin 16) (e : EdgeId m),
      headV π nxt s (by omega) e = (u, BV.side b (aPort s (by omega) ℓ)) →
      (H.Adj (tailV s (by omega) e) (headV π nxt s (by omega) e) ↔ act b = true) := by
  intro act
  have hs3 : 3 ≤ s := by omega
  have hno_ext : ∀ (v : BV s),
      (∀ b ℓ, v ≠ BV.side b (aPort s hs3 ℓ)) →
      (∀ b ℓ, v ≠ BV.side b (bPort s hs3 ℓ)) →
      ∀ y : Pair m × BV s, H.Adj (u, v) y → y.1 = u ∧ BAdj s hs3 v y.2 := by
    intro v hna hnb y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact ⟨h1.symm, h2⟩
    · exact (hnb (srcSide e) e.2.2 (by simpa [tailV] using congrArg Prod.snd h1)).elim
    · exact (hna (dstSide π e) (nxt e.1 e.2).2 (by simpa [headV] using congrArg Prod.snd h2)).elim
  have h_aPort_adj : ∀ (b : Bool) (ℓ : Fin 16) (y : Pair m × BV s),
      H.Adj (u, BV.side b (aPort s hs3 ℓ)) y →
      (y.1 = u ∧ BAdj s hs3 (BV.side b (aPort s hs3 ℓ)) y.2) ∨
      (∃ e : EdgeId m, headV π nxt s hs3 e = (u, BV.side b (aPort s hs3 ℓ)) ∧ y = tailV s hs3 e) := by
    intro b ℓ y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1.symm, h2⟩
    · exfalso; have := congrArg Prod.snd h1; simp only [tailV, BV.side.injEq] at this
      exact aPort_ne_bPort s hs3 ℓ e.2.2 this.2
    · exact Or.inr ⟨e, h2.symm, h1⟩
  obtain ⟨hno_K3_core, hL_edge, _⟩ :=
    block_rigidity_K3 hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  obtain ⟨_, hrow2, _⟩ :=
    block_rigidity_rows hs π nxt H hHle VQ ep hH_sub hH_deg2 u hno_ep hnear hno_K3_core
  obtain ⟨htheta_xor_L, _, _, hchainIn0, _, hdomino⟩ :=
    block_rigidity_theta hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  have haPort_ext_iff : ∀ (b : Bool) (ℓ : Fin 16) (e : EdgeId m),
      headV π nxt s hs3 e = (u, BV.side b (aPort s hs3 ℓ)) →
      (H.Adj (tailV s hs3 e) (headV π nxt s hs3 e) ↔ act b = true) := by
    intro b ℓ e he
    by_cases h0 : ℓ.val = 0
    ·
      have ha0 : aPort s hs3 ℓ = HV.leftPath ⟨s, Nat.lt_succ_self s⟩ := by simp [aPort, h0]
      have hsub_a0 : hNbrs H (u, BV.side b (HV.leftPath ⟨s, Nat.lt_succ_self s⟩)) ⊆
          {(u, BV.side b (HV.leftPath ⟨s - 1, by omega⟩)),
           (u, BV.side b HV.wVert),
           tailV s hs3 e} := by
        intro y hy
        have hadj := (Finset.mem_filter.mp hy).2
        rcases h_aPort_adj b ℓ y (ha0 ▸ hadj) with ⟨hyu, hbadj⟩ | ⟨e', he', rfl⟩
        · rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
          rw [ha0] at hbadj
          cases yv with
          | clique z => exact (hno_K3_core b _ z (fun x hx h => by injection h with hx'; have := congrArg Fin.val hx'; dsimp only at this; omega)
              (fun _ _ h => by cases h) hadj).elim
          | midPath _ => simp [BAdj] at hbadj
          | side b' w =>
            rcases hbadj with ⟨rfl, hadjH⟩
            cases w with
            | leftPath x =>
              rcases hadjH with h | h <;> simp only [HDir] at h
              · have := x.isLt; omega
              · exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext (by dsimp only at h ⊢; omega)))
            | wVert => exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl rfl))
            | _ => rcases hadjH with h | h <;> simp [HDir] at h
        · have heq : e' = e := headV_injective π nxt hnxt s hs3 (he'.trans he.symm)
          subst heq; simp
      have ha0V : (u, BV.side b (HV.leftPath ⟨s, Nat.lt_succ_self s⟩)) ∈ VQ :=
        (hH_sub _ _ (hL_edge b)).2
      have htail_ne_u : (tailV s hs3 e).1 ≠ u := by
        have hdst : dst π e = u := congrArg Prod.fst he
        simp only [tailV]
        rw [← hdst]; exact hno1 e
      have hxor_a0 := deg2_triple_xor (hH_deg2 _ ha0V (hno_ep _)) hsub_a0
        (by intro h; injection h with _ h1; cases h1)
        (by intro h; exact htail_ne_u (congrArg Prod.fst h).symm)
        (by intro h; exact htail_ne_u (congrArg Prod.fst h).symm)
        (SimpleGraph.Adj.symm (hL_edge b))
      have hw_sub : hNbrs H (u, BV.side b HV.wVert) ⊆
          {(u, BV.side b (HV.leftPath ⟨s, Nat.lt_succ_self s⟩)),
           (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩))} := by
        intro y hy
        have hadj := (Finset.mem_filter.mp hy).2
        have ⟨hyu, hbadj⟩ := hno_ext (BV.side b HV.wVert)
          (fun _ _ h => by unfold aPort at h; split_ifs at h <;> cases h)
          (fun _ _ h => by unfold bPort at h; split_ifs at h <;> cases h)
          y hadj
        rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
        cases yv with
        | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
        | midPath _ => simp [BAdj] at hbadj
        | side b' w =>
          rcases hbadj with ⟨rfl, hadjH⟩
          cases w with
          | leftPath x =>
            rcases hadjH with h | h <;> simp [HDir] at h
            exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext h))
          | mid t' r' c' =>
            rcases hadjH with h | h <;> simp [HDir] at h
            rcases h with ⟨ht', hr', hc'⟩
            have hc'eq : c' = ⟨0, by omega⟩ := Fin.ext hc'
            rw [ht', hr', hc'eq]; simp
          | _ => rcases hadjH with h | h <;> simp [HDir] at h
      have hw_equiv : H.Adj (u, BV.side b (HV.leftPath ⟨s, Nat.lt_succ_self s⟩)) (u, BV.side b HV.wVert) ↔
          H.Adj (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)) (u, BV.side b HV.wVert) := by
        constructor
        · intro h1
          have hwV : (u, BV.side b HV.wVert) ∈ VQ := (hH_sub _ _ h1).2
          exact SimpleGraph.Adj.symm (deg2_subset_pair (hH_deg2 _ hwV (hno_ep _)) hw_sub).2
        · intro h2
          have hwV : (u, BV.side b HV.wVert) ∈ VQ := (hH_sub _ _ h2).2
          exact SimpleGraph.Adj.symm (deg2_subset_pair (hH_deg2 _ hwV (hno_ep _)) hw_sub).1
      have hin0 := hchainIn0 b
      have hact0 := hdomino b 0
      rw [he, ha0, SimpleGraph.adj_comm]
      tauto
    ·
      let t : Fin 15 := ⟨ℓ.val - 1, by omega⟩
      have hat : aPort s hs3 ℓ = HV.mid t 2 ⟨0, by omega⟩ := by simp [aPort, h0, t]
      have hsub_at : hNbrs H (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩)) ⊆
          {(u, BV.side b (HV.mid t 2 ⟨1, by omega⟩)),
           (u, BV.side b (HV.branch t false)),
           tailV s hs3 e} := by
        intro y hy
        have hadj := (Finset.mem_filter.mp hy).2
        rcases h_aPort_adj b ℓ y (hat ▸ hadj) with ⟨hyu, hbadj⟩ | ⟨e', he', rfl⟩
        · rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
          rw [hat] at hbadj
          cases yv with
          | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
          | midPath _ => simp [BAdj] at hbadj
          | side b' w =>
            rcases hbadj with ⟨rfl, hadjH⟩
            cases w with
            | branch t' side' =>
              cases side'
              · rcases hadjH with h | h <;> simp [HDir] at h
                rcases h with ⟨rfl, _⟩; simp
              · rcases hadjH with h | h <;> simp [HDir] at h; omega
            | mid t' r' c' =>
              rcases hadjH with (⟨rfl, rfl, hst⟩ | ⟨_, _, hst, _, _⟩) | (⟨rfl, rfl, hst⟩ | ⟨_, _, _, hr', _⟩)
              · exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext (by dsimp only at hst ⊢; omega)))
              · dsimp only at hst; omega
              · dsimp only at hst; omega
              · exact absurd hr' (by decide)
            | rightPath _ => rcases hadjH with h | h <;> simp [HDir] at h; rcases h with ⟨_, hst, _⟩; omega
            | leftPath _ => rcases hadjH with h | h <;> simp [HDir] at h
            | wVert => rcases hadjH with h | h <;> simp [HDir] at h
        · have heq : e' = e := headV_injective π nxt hnxt s hs3 (he'.trans he.symm)
          subst heq; simp
      have htail_ne_u : (tailV s hs3 e).1 ≠ u := by
        have hdst : dst π e = u := congrArg Prod.fst he
        simp only [tailV]; rw [← hdst]; exact hno1 e
      have hxor_at := deg2_triple_xor (hH_deg2 _ ((hrow2 b t).1 ⟨0, by omega⟩) (hno_ep _)) hsub_at
        (by intro h; injection h with _ h1; cases h1)
        (by intro h; exact htail_ne_u (congrArg Prod.fst h).symm)
        (by intro h; exact htail_ne_u (congrArg Prod.fst h).symm)
        ((hrow2 b t).2 0 (by omega))
      have hxl := htheta_xor_L b t
      have hdom := hdomino b t
      rw [he, hat, SimpleGraph.adj_comm]
      have hcomm : H.Adj (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩)) (u, BV.side b (HV.branch t false)) ↔
          H.Adj (u, BV.side b (HV.branch t false)) (u, BV.side b (HV.mid t 2 ⟨0, by omega⟩)) :=
        H.adj_comm _ _
      tauto
  exact haPort_ext_iff
set_option maxHeartbeats 800000 in
lemma block_rigidity_bPort {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hno1 : ∀ e : EdgeId m, src e ≠ dst π e)
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (hH_cut : ∀ S : Finset (Pair m × BV s),
      (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hout : ∃ w ∈ VQ, w.1 ≠ u)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card) :
    let act (b : Bool) : Bool :=
      decide (H.Adj (u, BV.side b (HV.branch 0 false)) (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)))
    ∀ (b : Bool) (ℓ : Fin 16) (e : EdgeId m),
      tailV s (by omega) e = (u, BV.side b (bPort s (by omega) ℓ)) →
      (H.Adj (tailV s (by omega) e) (headV π nxt s (by omega) e) ↔ act b = true) := by
  intro act
  have hs3 : 3 ≤ s := by omega
  have h_bPort_adj : ∀ (b : Bool) (ℓ : Fin 16) (y : Pair m × BV s),
      H.Adj (u, BV.side b (bPort s hs3 ℓ)) y →
      (y.1 = u ∧ BAdj s hs3 (BV.side b (bPort s hs3 ℓ)) y.2) ∨
      (∃ e : EdgeId m, tailV s hs3 e = (u, BV.side b (bPort s hs3 ℓ)) ∧ y = headV π nxt s hs3 e) := by
    intro b ℓ y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1.symm, h2⟩
    · exact Or.inr ⟨e, h1.symm, h2⟩
    · exfalso; have := congrArg Prod.snd h2; simp only [headV, BV.side.injEq] at this
      exact aPort_ne_bPort s hs3 _ ℓ this.2.symm
  obtain ⟨hno_K3_core, _, hR_edge⟩ :=
    block_rigidity_K3 hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  obtain ⟨hrow0, _, _⟩ :=
    block_rigidity_rows hs π nxt H hHle VQ ep hH_sub hH_deg2 u hno_ep hnear hno_K3_core
  obtain ⟨_, htheta_xor_R, htheta_sync, _, hchainOut14, hdomino⟩ :=
    block_rigidity_theta hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  have hbPort_ext_iff : ∀ (b : Bool) (ℓ : Fin 16) (e : EdgeId m),
      tailV s hs3 e = (u, BV.side b (bPort s hs3 ℓ)) →
      (H.Adj (tailV s hs3 e) (headV π nxt s hs3 e) ↔ act b = true) := by
    intro b ℓ e he
    by_cases h0 : ℓ.val = 0
    ·
      have hb0 : bPort s hs3 ℓ = HV.rightPath ⟨0, Nat.succ_pos s⟩ := by simp [bPort, h0]
      have hsub_b0 : hNbrs H (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩)) ⊆
          {(u, BV.side b (HV.rightPath ⟨1, by omega⟩)),
           (u, BV.side b (HV.mid 14 2 ⟨s - 1, by omega⟩)),
           headV π nxt s hs3 e} := by
        intro y hy
        have hadj := (Finset.mem_filter.mp hy).2
        rcases h_bPort_adj b ℓ y (hb0 ▸ hadj) with ⟨hyu, hbadj⟩ | ⟨e', he', rfl⟩
        · rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
          rw [hb0] at hbadj
          cases yv with
          | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h)
              (fun x hx h => by injection h with hx'; have := congrArg Fin.val hx'; dsimp only at this; omega) hadj).elim
          | midPath _ => simp [BAdj] at hbadj
          | side b' w =>
            rcases hbadj with ⟨rfl, hadjH⟩
            cases w with
            | rightPath x =>
              rcases hadjH with h | h <;> simp only [HDir] at h
              · exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext (by dsimp only at h ⊢; omega)))
              · omega
            | mid t' r' c' =>
              rcases hadjH with h | h <;> simp [HDir] at h
              rcases h with ⟨ht', hr', hc'⟩
              have ht'eq : t' = 14 := Fin.ext ht'
              have hr'eq : r' = 2 := Fin.ext hr'
              have hc'eq : c' = ⟨s - 1, by omega⟩ := Fin.ext hc'
              rw [ht'eq, hr'eq, hc'eq]; simp
            | _ => rcases hadjH with h | h <;> simp [HDir] at h
        · have heq : e' = e := tailV_injective s hs3 (he'.trans he.symm)
          subst heq; simp
      have hb0V : (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩)) ∈ VQ :=
        (hH_sub _ _ (hR_edge b)).2
      have hhead_ne_u : (headV π nxt s hs3 e).1 ≠ u := by
        have hsrc : src e = u := congrArg Prod.fst he
        simp only [headV]; rw [← hsrc]; exact (hno1 e).symm
      have hxor_b0 := deg2_triple_xor (hH_deg2 _ hb0V (hno_ep _)) hsub_b0
        (by intro h; injection h with _ h1; cases h1)
        (by intro h; exact hhead_ne_u (congrArg Prod.fst h).symm)
        (by intro h; exact hhead_ne_u (congrArg Prod.fst h).symm)
        (SimpleGraph.Adj.symm (hR_edge b))
      have hout14 := hchainOut14 b
      have hsync14 := htheta_sync b 14
      have hdom14 := hdomino b 14
      rw [he, hb0]
      have hcomm : H.Adj (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩))
            (u, BV.side b (HV.mid 14 2 ⟨s - 1, by omega⟩)) ↔
          H.Adj (u, BV.side b (HV.mid 14 2 ⟨s - 1, by omega⟩))
            (u, BV.side b (HV.rightPath ⟨0, Nat.succ_pos s⟩)) := H.adj_comm _ _
      tauto
    ·
      let t : Fin 15 := ⟨ℓ.val - 1, by omega⟩
      have hbt : bPort s hs3 ℓ = HV.mid t 0 ⟨s - 1, by omega⟩ := by simp [bPort, h0, t]
      have hsub_bt : hNbrs H (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩)) ⊆
          {(u, BV.side b (HV.mid t 0 ⟨s - 2, by omega⟩)),
           (u, BV.side b (HV.branch t true)),
           headV π nxt s hs3 e} := by
        intro y hy
        have hadj := (Finset.mem_filter.mp hy).2
        rcases h_bPort_adj b ℓ y (hbt ▸ hadj) with ⟨hyu, hbadj⟩ | ⟨e', he', rfl⟩
        · rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
          rw [hbt] at hbadj
          cases yv with
          | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
          | midPath _ => simp [BAdj] at hbadj
          | side b' w =>
            rcases hbadj with ⟨rfl, hadjH⟩
            cases w with
            | branch t' side' =>
              cases side'
              · rcases hadjH with h | h <;> simp [HDir] at h; omega
              · rcases hadjH with h | h <;> simp [HDir] at h
                rcases h with ⟨rfl, _⟩; simp
            | mid t' r' c' =>
              rcases hadjH with (⟨rfl, rfl, hst⟩ | ⟨_, hr', _, _, _⟩) | (⟨rfl, rfl, hst⟩ | ⟨_, _, _, _, hst⟩)
              · dsimp only at hst; have := c'.isLt; omega
              · exact absurd hr' (by decide)
              · exact Finset.mem_insert.mpr (Or.inl (by congr 3; exact Fin.ext (by dsimp only at hst ⊢; omega)))
              · dsimp only at hst; omega
            | rightPath _ => rcases hadjH with h | h <;> simp [HDir] at h
            | leftPath _ => rcases hadjH with h | h <;> simp [HDir] at h
            | wVert => rcases hadjH with h | h <;> simp [HDir] at h; rcases h with ⟨_, hst⟩; omega
        · have heq : e' = e := tailV_injective s hs3 (he'.trans he.symm)
          subst heq; simp
      have hhead_ne_u : (headV π nxt s hs3 e).1 ≠ u := by
        have hsrc : src e = u := congrArg Prod.fst he
        simp only [headV]; rw [← hsrc]; exact (hno1 e).symm
      have hxor_bt := deg2_triple_xor (hH_deg2 _ ((hrow0 b t).1 ⟨s - 1, by omega⟩) (hno_ep _)) hsub_bt
        (by intro h; injection h with _ h1; cases h1)
        (by intro h; exact hhead_ne_u (congrArg Prod.fst h).symm)
        (by intro h; exact hhead_ne_u (congrArg Prod.fst h).symm)
        (SimpleGraph.Adj.symm (by simpa [show s - 2 + 1 = s - 1 by omega] using (hrow0 b t).2 (s - 2) (by omega)))
      have hxr := htheta_xor_R b t
      have hsync := htheta_sync b t
      have hdom := hdomino b t
      rw [he, hbt]
      have hcomm : H.Adj (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩)) (u, BV.side b (HV.branch t true)) ↔
          H.Adj (u, BV.side b (HV.branch t true)) (u, BV.side b (HV.mid t 0 ⟨s - 1, by omega⟩)) :=
        H.adj_comm _ _
      tauto
  exact hbPort_ext_iff
lemma block_rigidity_w_out {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (hH_cut : ∀ S : Finset (Pair m × BV s),
      (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hout : ∃ w ∈ VQ, w.1 ≠ u)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card) :
    let act (b : Bool) : Bool :=
      decide (H.Adj (u, BV.side b (HV.branch 0 false)) (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)))
    ∀ b : Bool, act b = true → (u, BV.side b HV.wVert) ∉ VQ := by
  intro act b hact hwQ
  have hs3 : 3 ≤ s := by omega
  have hno_ext : ∀ (v : BV s),
      (∀ b ℓ, v ≠ BV.side b (aPort s hs3 ℓ)) →
      (∀ b ℓ, v ≠ BV.side b (bPort s hs3 ℓ)) →
      ∀ y : Pair m × BV s, H.Adj (u, v) y → y.1 = u ∧ BAdj s hs3 v y.2 := by
    intro v hna hnb y hadj
    rcases hHle hadj with ⟨h1, h2⟩ | ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact ⟨h1.symm, h2⟩
    · exact (hnb (srcSide e) e.2.2 (by simpa [tailV] using congrArg Prod.snd h1)).elim
    · exact (hna (dstSide π e) (nxt e.1 e.2).2 (by simpa [headV] using congrArg Prod.snd h2)).elim
  obtain ⟨hno_K3_core, _, _⟩ :=
    block_rigidity_K3 hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  obtain ⟨_, _, _, hchainIn0, _, hdomino⟩ :=
    block_rigidity_theta hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  have hin0 := hchainIn0 b
  have hnot_m0 : ¬ H.Adj (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)) (u, BV.side b HV.wVert) :=
    hin0.mp ((hdomino b 0).mpr hact)
  have hsub1 : hNbrs H (u, BV.side b HV.wVert) ⊆ {(u, BV.side b (HV.leftPath ⟨s, Nat.lt_succ_self s⟩))} := by
    intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    have ⟨hyu, hbadj⟩ := hno_ext (BV.side b HV.wVert)
      (fun _ _ h => by unfold aPort at h; split_ifs at h <;> cases h)
      (fun _ _ h => by unfold bPort at h; split_ifs at h <;> cases h)
      y hadj
    rcases y with ⟨yu, yv⟩; dsimp only at hyu hbadj; subst hyu
    cases yv with
    | clique z => exact (hno_K3_core b _ z (fun _ _ h => by cases h) (fun _ _ h => by cases h) hadj).elim
    | midPath _ => simp [BAdj] at hbadj
    | side b' w =>
      rcases hbadj with ⟨rfl, hadjH⟩
      cases w with
      | leftPath x =>
        rcases hadjH with h | h <;> simp [HDir] at h
        exact Finset.mem_singleton.mpr (by congr 3; exact Fin.ext h)
      | mid t' r' c' =>
        rcases hadjH with h | h <;> simp [HDir] at h
        rcases h with ⟨ht', hr', hc'⟩
        have hc'eq : c' = ⟨0, by omega⟩ := Fin.ext hc'
        rw [ht', hr', hc'eq] at hadj
        exact (hnot_m0 (SimpleGraph.Adj.symm hadj)).elim
      | _ => rcases hadjH with h | h <;> simp [HDir] at h
  have hdeg := hH_deg2 _ hwQ (hno_ep _)
  have hle : (hNbrs H (u, BV.side b HV.wVert)).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
  omega
set_option maxHeartbeats 800000 in
lemma block_rigidity {m s : ℕ} (hs : 4 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hno1 : ∀ e : EdgeId m, src e ≠ dst π e)
    (H : SimpleGraph (Pair m × BV s))
    (hHle : H ≤ baseGraph π nxt s (by omega))
    (VQ ep : Finset (Pair m × BV s))
    (hH_sub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ)
    (hH_deg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2)
    (hH_cut : ∀ S : Finset (Pair m × BV s),
      (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card)
    (u : Pair m)
    (hno_ep : ∀ v : BV s, (u, v) ∉ ep)
    (hout : ∃ w ∈ VQ, w.1 ≠ u)
    (hnear : WVal s - (s - 2) < (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card) :
    ∃ act : Bool → Bool,
      (act false = true ∨ act true = true) ∧
      (Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)).card +
        (if act false then 1 else 0) + (if act true then 1 else 0) ≤ WVal s ∧
      (∀ (b : Bool) (e : EdgeId m),
        (src e = u ∧ srcSide e = b) ∨ (dst π e = u ∧ dstSide π e = b) →
        (H.Adj (tailV s (by omega) e) (headV π nxt s (by omega) e) ↔ act b = true)) := by
  have hs3 : 3 ≤ s := by omega
  let Vu : Finset (BV s) := Finset.univ.filter (fun v : BV s => (u, v) ∈ VQ)
  obtain ⟨hno_K3_core, _, _⟩ :=
    block_rigidity_K3 hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  obtain ⟨_, _, hrow1⟩ :=
    block_rigidity_rows hs π nxt H hHle VQ ep hH_sub hH_deg2 u hno_ep hnear hno_K3_core
  let act (b : Bool) : Bool :=
    decide (H.Adj (u, BV.side b (HV.branch 0 false)) (u, BV.side b (HV.mid 0 0 ⟨0, by omega⟩)))
  have haPort_ext_iff := block_rigidity_aPort hs π nxt hnxt hno1 H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  have hbPort_ext_iff := block_rigidity_bPort hs π nxt hno1 H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  have hw_out := block_rigidity_w_out hs π nxt H hHle VQ ep hH_sub hH_deg2 hH_cut u hno_ep hout hnear
  have hact_ne : act false = true ∨ act true = true := by
    by_contra hboth
    push Not at hboth
    have hno_S : ∀ (S : Finset (Pair m × BV s)), (∀ z, z ∈ S ↔ z.1 = u) → False := by
      intro S hS
      have hcut := hH_cut S
        ⟨(u, BV.side false (HV.branch 0 false)), Finset.mem_inter.mpr ⟨(hS _).mpr rfl, (hrow1 false 0).1⟩⟩
        (by rcases hout with ⟨w, hwV, hwu⟩; exact ⟨w, Finset.mem_sdiff.mpr ⟨hwV, fun hwS => hwu ((hS w).mp hwS)⟩⟩)
        (by rw [Finset.disjoint_left]; intro z hz; rcases z with ⟨zu, zv⟩; have hzu : zu = u := (hS _).mp hz; subst hzu; exact hno_ep zv)
      have hempty : cutEdges H S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases p with ⟨x, y⟩
        simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, hS] at hp
        rcases hp with ⟨⟨hx, hy⟩, hadj⟩
        rcases hHle hadj with ⟨h1, _⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact hy (h1.symm.trans hx)
        · have hsrc : src e = u := (congrArg Prod.fst h1).symm.trans hx
          have heq : tailV s hs3 e = (u, BV.side (srcSide e) (bPort s hs3 e.2.2)) := by
            simp [tailV, hsrc]
          have hact_b := (hbPort_ext_iff (srcSide e) e.2.2 e heq).mp (h1 ▸ h2 ▸ hadj)
          cases hb : srcSide e <;> rw [hb] at hact_b
          · exact hboth.1 hact_b
          · exact hboth.2 hact_b
        · have hdst : dst π e = u := (congrArg Prod.fst h2).symm.trans hx
          have heq : headV π nxt s hs3 e = (u, BV.side (dstSide π e) (aPort s hs3 (nxt e.1 e.2).2)) := by
            simp [headV, hdst]
          have hact_b := (haPort_ext_iff (dstSide π e) (nxt e.1 e.2).2 e heq).mp (SimpleGraph.Adj.symm (h1 ▸ h2 ▸ hadj))
          cases hb : dstSide π e <;> rw [hb] at hact_b
          · exact hboth.1 hact_b
          · exact hboth.2 hact_b
      rw [hempty] at hcut; simp at hcut
    exact hno_S (Finset.univ.filter (fun z : Pair m × BV s => z.1 = u)) (fun z => by simp)
  have hcard_Vu : Vu.card + (if act false then 1 else 0) + (if act true then 1 else 0) ≤ WVal s := by
    let missed : Finset (BV s) :=
      (if act false then {BV.side false HV.wVert} else ∅) ∪
      (if act true then {BV.side true HV.wVert} else ∅)
    have hdisj : Disjoint Vu missed := by
      rw [Finset.disjoint_left]
      intro v hv hvm
      have hvQ : (u, v) ∈ VQ := (Finset.mem_filter.mp hv).2
      simp only [missed, Finset.mem_union] at hvm
      rcases hvm with h | h <;> split_ifs at h with ha
      · rw [Finset.mem_singleton] at h; subst h; exact hw_out false ha hvQ
      · simp at h
      · rw [Finset.mem_singleton] at h; subst h; exact hw_out true ha hvQ
      · simp at h
    have hmissed_card : missed.card = (if act false then 1 else 0) + (if act true then 1 else 0) := by
      have hd : Disjoint (if act false then ({BV.side false HV.wVert} : Finset (BV s)) else ∅)
          (if act true then {BV.side true HV.wVert} else ∅) := by
        split_ifs <;> simp
      rw [Finset.card_union_of_disjoint hd]
      split_ifs <;> simp
    have hle : Vu.card + missed.card ≤ Fintype.card (BV s) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    rw [hmissed_card, card_BV] at hle
    omega
  refine ⟨act, hact_ne, hcard_Vu, ?_⟩
  intro b e hinc
  rcases hinc with ⟨hsrc, hside⟩ | ⟨hdst, hside⟩
  · exact hbPort_ext_iff b e.2.2 e (by simp [tailV, hsrc, hside])
  · exact haPort_ext_iff b (nxt e.1 e.2).2 e (by simp [headV, hdst, hside])
def listGraphAdj {V : Type*} (Q : List V) (isCycle : Bool) (hQne : Q ≠ []) (x y : V) : Prop :=
  (∃ (i : ℕ) (h : i + 1 < Q.length),
    (Q[i]'(by omega) = x ∧ Q[i + 1]'h = y) ∨ (Q[i]'(by omega) = y ∧ Q[i + 1]'h = x)) ∨
  (isCycle = true ∧ 3 ≤ Q.length ∧
    ((Q[Q.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hQne) Nat.one_pos) = x ∧
      Q[0]'(List.length_pos_iff.mpr hQne) = y) ∨
     (Q[Q.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hQne) Nat.one_pos) = y ∧
      Q[0]'(List.length_pos_iff.mpr hQne) = x)))
def listGraph {V : Type*} (Q : List V) (isCycle : Bool) (hQne : Q ≠ []) (hQnd : Q.Nodup) :
    SimpleGraph V where
  Adj := listGraphAdj Q isCycle hQne
  symm := ⟨fun _ _ h => by
    rcases h with ⟨i, hi, h1 | h1⟩ | ⟨hc, h3, h1 | h1⟩
    · exact Or.inl ⟨i, hi, Or.inr h1⟩
    · exact Or.inl ⟨i, hi, Or.inl h1⟩
    · exact Or.inr ⟨hc, h3, Or.inr h1⟩
    · exact Or.inr ⟨hc, h3, Or.inl h1⟩⟩
  loopless := ⟨fun x h => by
    have hinj := List.nodup_iff_injective_getElem.mp hQnd
    rcases h with ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, h3, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have := congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨i + 1, hi⟩ (h1.trans h2.symm)); dsimp only at this; omega
    · have := congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨i + 1, hi⟩ (h1.trans h2.symm)); dsimp only at this; omega
    · have := congrArg Fin.val (@hinj ⟨Q.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQne) Nat.one_pos⟩ ⟨0, List.length_pos_iff.mpr hQne⟩ (h1.trans h2.symm)); dsimp only at this; omega
    · have := congrArg Fin.val (@hinj ⟨Q.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hQne) Nat.one_pos⟩ ⟨0, List.length_pos_iff.mpr hQne⟩ (h1.trans h2.symm)); dsimp only at this; omega⟩
lemma cutEdges_parity {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (B : Finset V) :
    Odd (cutEdges H B).card ↔ Odd (∑ x ∈ B, (hNbrs H x).card) := by
  classical
  let E_in := (B ×ˢ B).filter (fun p : V × V => H.Adj p.1 p.2)
  have hsum : ∑ x ∈ B, (hNbrs H x).card = E_in.card + (cutEdges H B).card := by
    have hsplit : ∀ x ∈ B, (hNbrs H x).card =
        (B.filter (fun y => H.Adj x y)).card + ((Bᶜ).filter (fun y => H.Adj x y)).card := by
      intro x _
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
      congr 1; ext y
      simp only [hNbrs, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, Finset.mem_compl, true_and]
      tauto
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · have hbij : E_in.card = ∑ x ∈ B, (B.filter (fun y => H.Adj x y)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
          (fun p hp => by
            simp only [E_in, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
            exact ⟨hp.1.1, hp.1.2, hp.2⟩)
          (fun p₁ _ p₂ _ h => Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2))
          (fun q hq => ⟨(q.1, q.2), by
            simp only [E_in, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hq ⊢
            exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, rfl⟩)
      exact hbij.symm
    · have hbij : (cutEdges H B).card = ∑ x ∈ B, ((Bᶜ).filter (fun y => H.Adj x y)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
          (fun p hp => by
            simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hp ⊢
            exact ⟨hp.1.1, hp.1.2, hp.2⟩)
          (fun p₁ _ p₂ _ h => Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj h).2))
          (fun q hq => ⟨(q.1, q.2), by
            simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hq ⊢
            exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, rfl⟩)
      exact hbij.symm
  have hEin_even : Even E_in.card := by
    let e := Fintype.equivFin V
    let E_lt := E_in.filter (fun p => e p.1 < e p.2)
    let E_gt := E_in.filter (fun p => e p.2 < e p.1)
    have hdisj : Disjoint E_lt E_gt := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
    have hunion : E_lt ∪ E_gt = E_in := by
      ext ⟨x, y⟩
      simp only [E_lt, E_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : x ≠ y := H.ne_of_adj (Finset.mem_filter.mp h).2
        have hne' : e x ≠ e y := fun heq => hne (e.injective heq)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hswap : E_gt.card = E_lt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          simp only [E_gt, E_lt, E_in, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, SimpleGraph.Adj.symm hp.1.2⟩, hp.2⟩)
        (fun p₁ _ p₂ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
        (fun p hp => ⟨(p.2, p.1), by
          simp only [E_gt, E_lt, E_in, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, SimpleGraph.Adj.symm hp.1.2⟩, hp.2⟩, by simp⟩)
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap]
    exact ⟨E_lt.card, rfl⟩
  rw [hsum]
  rcases hEin_even with ⟨r, hr⟩
  rw [hr]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨r + t, by omega⟩
  · rintro ⟨t, ht⟩; exact ⟨t - r, by omega⟩
lemma listGraph_props {V : Type*} [Fintype V] [DecidableEq V]
    (G0 : SimpleGraph V) (Q : List V) (isCycle : Bool)
    (hQne : Q ≠ []) (hQnd : Q.Nodup) (hQch : Q.IsChain G0.Adj)
    (hCyc : isCycle = true → 3 ≤ Q.length ∧ G0.Adj (Q.getLast hQne) (Q.head hQne)) :
    let H := listGraph Q isCycle hQne hQnd
    let VQ := Q.toFinset
    let ep : Finset V := if isCycle then ∅ else {Q.head hQne, Q.getLast hQne}
    H ≤ G0 ∧
    VQ.card = Q.length ∧
    (∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ) ∧
    (∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2) ∧
    (∀ S : Finset V, (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep → 2 ≤ (cutEdges H S).card) ∧
    (∀ B : Finset V, Odd (cutEdges H B).card ↔
      (isCycle = false ∧ ((Q.head hQne ∈ B ∧ Q.getLast hQne ∉ B) ∨ (Q.head hQne ∉ B ∧ Q.getLast hQne ∈ B)))) := by
  classical
  intro H VQ ep
  have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
  have hhead_eq : Q.head hQne = Q[0]'hQpos := by rw [List.head_eq_getElem_zero]
  have hlast_eq : Q.getLast hQne = Q[Q.length - 1]'(Nat.sub_lt hQpos Nat.one_pos) := by
    rw [List.getLast_eq_getElem]
  have hget_inj : ∀ {i j : ℕ} (hi : i < Q.length) (hj : j < Q.length), Q[i] = Q[j] → i = j := by
    intro i j hi hj h
    have hinj := List.nodup_iff_injective_getElem.mp hQnd
    exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ h)
  have hHle : H ≤ G0 := by
    intro x y hadj
    rcases hadj with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hc, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact List.isChain_iff_getElem.mp hQch i hi
    · exact SimpleGraph.Adj.symm (List.isChain_iff_getElem.mp hQch i hi)
    · rw [← hlast_eq, ← hhead_eq]; exact (hCyc hc).2
    · rw [← hlast_eq, ← hhead_eq]; exact SimpleGraph.Adj.symm (hCyc hc).2
  have hVQcard : VQ.card = Q.length := List.toFinset_card_of_nodup hQnd
  have hHsub : ∀ x y, H.Adj x y → x ∈ VQ ∧ y ∈ VQ := by
    intro x y hadj
    rcases hadj with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hdeg_at : ∀ (k : ℕ) (hk : k < Q.length),
      (isCycle = true → (hNbrs H Q[k]).card = 2) ∧
      (isCycle = false →
        (0 < k → k + 1 < Q.length → (hNbrs H Q[k]).card = 2) ∧
        (2 ≤ Q.length → (k = 0 ∨ k = Q.length - 1) → (hNbrs H Q[k]).card = 1)) := by
    intro k hk
    refine ⟨?_, ?_⟩
    · intro hc
      have h3 : 3 ≤ Q.length := (hCyc hc).1
      let prev := Q[(k + Q.length - 1) % Q.length]'(Nat.mod_lt _ hQpos)
      let next := Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQpos)
      have hne_pn : prev ≠ next := by
        intro heq
        have hidx : (k + Q.length - 1) % Q.length = (k + 1) % Q.length :=
          hget_inj (Nat.mod_lt _ hQpos) (Nat.mod_lt _ hQpos) heq
        by_cases hk0 : k = 0
        · subst hk0
          rw [zero_add, Nat.mod_eq_of_lt (by omega : Q.length - 1 < Q.length),
            Nat.mod_eq_of_lt (by omega : 1 < Q.length)] at hidx
          omega
        · by_cases hkl : k + 1 < Q.length
          · rw [show k + Q.length - 1 = (k - 1) + Q.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k - 1 < Q.length), Nat.mod_eq_of_lt hkl] at hidx
            omega
          · have hke : k = Q.length - 1 := by omega
            rw [show k + Q.length - 1 = (k - 1) + Q.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k - 1 < Q.length), show k + 1 = Q.length by omega,
              Nat.mod_self] at hidx
            omega
      have heq_nbrs : hNbrs H Q[k] = {prev, next} := by
        ext y
        simp only [hNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hadj
          rcases hadj with ⟨i, hi, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩ | ⟨_, _, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
          · have hik : i = k := hget_inj (by omega) hk h1
            subst hik; right; dsimp only [next]; congr 1; exact (Nat.mod_eq_of_lt hi).symm
          · have hik : i + 1 = k := hget_inj hi hk h2
            left; dsimp only [prev]; congr 1
            have : (k + Q.length - 1) % Q.length = i := by
              rw [show k + Q.length - 1 = i + Q.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            exact this.symm
          · have hk1 : Q.length - 1 = k := hget_inj (by omega) hk h1
            right; dsimp only [next]; congr 1
            have : (k + 1) % Q.length = 0 := by rw [← hk1, Nat.sub_add_cancel hQpos, Nat.mod_self]
            exact this.symm
          · have hk0 : 0 = k := hget_inj hQpos hk h2
            left; dsimp only [prev]; congr 1
            have : (k + Q.length - 1) % Q.length = Q.length - 1 := by
              rw [← hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
            exact this.symm
        · rintro (rfl | rfl)
          · by_cases hk0 : k = 0
            · subst hk0; right; refine ⟨hc, h3, Or.inr ⟨?_, rfl⟩⟩
              congr 1; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
            · left; refine ⟨k - 1, by omega, Or.inr ⟨?_, by congr 1; omega⟩⟩
              congr 1
              rw [show k + Q.length - 1 = (k - 1) + Q.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · by_cases hkl : k + 1 < Q.length
            · left; refine ⟨k, hkl, Or.inl ⟨rfl, ?_⟩⟩
              congr 1; exact (Nat.mod_eq_of_lt hkl).symm
            · have hkeq : k = Q.length - 1 := by omega
              right; refine ⟨hc, h3, Or.inl ⟨by congr 1; omega, ?_⟩⟩
              congr 1; rw [show k + 1 = Q.length by omega, Nat.mod_self]
      rw [heq_nbrs, Finset.card_pair hne_pn]
    · intro hcf
      refine ⟨?_, ?_⟩
      · intro hk0 hkl
        have hne : Q[k - 1]'(by omega) ≠ Q[k + 1]'hkl := by
          intro heq; have := hget_inj (by omega) hkl heq; omega
        have heq_nbrs : hNbrs H Q[k] = {Q[k - 1]'(by omega), Q[k + 1]'hkl} := by
          ext y
          simp only [hNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hadj
            rcases hadj with ⟨i, hi, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩ | ⟨hc, _, _⟩
            · have hik : i = k := hget_inj (by omega) hk h1; subst hik; exact Or.inr rfl
            · have hik : i + 1 = k := hget_inj hi hk h2; left; congr 1; omega
            · rw [hcf] at hc; cases hc
          · rintro (rfl | rfl)
            · exact Or.inl ⟨k - 1, by omega, Or.inr ⟨rfl, by congr 1; omega⟩⟩
            · exact Or.inl ⟨k, hkl, Or.inl ⟨rfl, rfl⟩⟩
        rw [heq_nbrs, Finset.card_pair hne]
      · intro h2 hkend
        rcases hkend with rfl | rfl
        · have heq_nbrs : hNbrs H Q[0] = {Q[1]'(by omega)} := by
            ext y
            simp only [hNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro (⟨i, hi, ⟨h1, rfl⟩ | ⟨rfl, h2'⟩⟩ | ⟨hc, _, _⟩)
              · have hi0 : i = 0 := hget_inj (by omega) hk h1; subst hi0; rfl
              · have := hget_inj hi hk h2'; omega
              · rw [hcf] at hc; cases hc
            · rintro rfl; exact Or.inl ⟨0, by omega, Or.inl ⟨rfl, rfl⟩⟩
          rw [heq_nbrs, Finset.card_singleton]
        · have heq_nbrs : hNbrs H Q[Q.length - 1] = {Q[Q.length - 2]'(by omega)} := by
            ext y
            simp only [hNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro (⟨i, hi, ⟨h1, rfl⟩ | ⟨rfl, h2'⟩⟩ | ⟨hc, _, _⟩)
              · have := hget_inj (by omega) hk h1; omega
              · have hi2 : i + 1 = Q.length - 1 := hget_inj hi hk h2'; congr 1; omega
              · rw [hcf] at hc; cases hc
            · rintro rfl; exact Or.inl ⟨Q.length - 2, by omega, Or.inr ⟨rfl, by congr 1; omega⟩⟩
          rw [heq_nbrs, Finset.card_singleton]
  have hdeg2 : ∀ v ∈ VQ, v ∉ ep → (hNbrs H v).card = 2 := by
    intro v hv hvep
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    cases hc : isCycle
    · simp only [ep, hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hvep
      have hk0 : 0 < k := by
        by_contra h0; push Not at h0
        have hk' : k = 0 := by omega
        subst hk'; exact hvep.1 hhead_eq.symm
      have hkl : k + 1 < Q.length := by
        by_contra hl; push Not at hl
        have hk' : k = Q.length - 1 := by omega
        subst hk'; exact hvep.2 hlast_eq.symm
      exact (hdeg_at k hk).2 hc |>.1 hk0 hkl
    · exact (hdeg_at k hk).1 hc
  have hcut2 : ∀ S : Finset V, (S ∩ VQ).Nonempty → (VQ \ S).Nonempty → Disjoint S ep →
      2 ≤ (cutEdges H S).card := by
    intro S hSin hSout hdisj
    rcases hSin with ⟨x_in, hx_in⟩
    rw [Finset.mem_inter] at hx_in
    obtain ⟨i_in, hi_in, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx_in.2)
    cases hc : isCycle
    ·
      have h0out : Q[0]'hQpos ∉ S := by
        intro hmem
        exact Finset.disjoint_left.mp hdisj hmem (by simp [ep, hc, hhead_eq])
      have hlout : Q[Q.length - 1]'(Nat.sub_lt hQpos Nat.one_pos) ∉ S := by
        intro hmem
        exact Finset.disjoint_left.mp hdisj hmem (by simp [ep, hc, hlast_eq])
      let As := (Finset.range (i_in + 1)).filter (fun j => ∃ hj : j < Q.length, Q[j]'hj ∈ S)
      have hAs_ne : As.Nonempty := ⟨i_in, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hi_in, hx_in.1⟩⟩⟩
      let a := As.min' hAs_ne
      have ha_mem := Finset.mem_filter.mp (Finset.min'_mem As hAs_ne)
      have ha_le : a ≤ i_in := by have := Finset.mem_range.mp ha_mem.1; omega
      have ha_in : Q[a]'(by omega) ∈ S := by rcases ha_mem.2 with ⟨_, h⟩; exact h
      have ha_pos : 0 < a := by
        by_contra h0; have ha0 : a = 0 := by omega
        exact h0out (by simpa [ha0] using ha_in)
      have ha_prev_out : Q[a - 1]'(by omega) ∉ S := by
        intro hmem
        have hlt : a - 1 ∈ As := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hmem⟩⟩
        have hle := Finset.min'_le As (a - 1) hlt
        omega
      let Bs := (Finset.range Q.length).filter (fun j => ∃ hj : j < Q.length, Q[j]'hj ∈ S)
      have hBs_ne : Bs.Nonempty := ⟨i_in, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_in, ⟨hi_in, hx_in.1⟩⟩⟩
      let b := Bs.max' hBs_ne
      have hb_mem := Finset.mem_filter.mp (Finset.max'_mem Bs hBs_ne)
      have hb_lt : b < Q.length := Finset.mem_range.mp hb_mem.1
      have hb_ge : i_in ≤ b := Finset.le_max' Bs i_in (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_in, ⟨hi_in, hx_in.1⟩⟩)
      have hb_in : Q[b]'hb_lt ∈ S := by rcases hb_mem.2 with ⟨_, h⟩; exact h
      have hb_lt1 : b + 1 < Q.length := by
        by_contra h1; have hbe : b = Q.length - 1 := by omega
        exact hlout (by simpa [hbe] using hb_in)
      have hb_next_out : Q[b + 1]'hb_lt1 ∉ S := by
        intro hmem
        have hgt : b + 1 ∈ Bs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt1, ⟨hb_lt1, hmem⟩⟩
        have hge := Finset.le_max' Bs (b + 1) hgt
        omega
      let e1 : V × V := (Q[a]'(by omega), Q[a - 1]'(by omega))
      let e2 : V × V := (Q[b]'hb_lt, Q[b + 1]'hb_lt1)
      have he1 : e1 ∈ cutEdges H S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_in, Finset.mem_compl.mpr ha_prev_out⟩,
        Or.inl ⟨a - 1, by omega, Or.inr ⟨rfl, by congr 1; omega⟩⟩⟩
      have he2 : e2 ∈ cutEdges H S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb_in, Finset.mem_compl.mpr hb_next_out⟩,
        Or.inl ⟨b, hb_lt1, Or.inl ⟨rfl, rfl⟩⟩⟩
      have hne12 : e1 ≠ e2 := by
        intro heq
        have h2 := congrArg Prod.snd heq
        have := hget_inj (by omega) hb_lt1 h2; omega
      have hsub : ({e1, e2} : Finset (V × V)) ⊆ cutEdges H S := by
        intro p hp; rw [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      exact (Finset.card_pair hne12) ▸ Finset.card_le_card hsub
    ·
      have h3 : 3 ≤ Q.length := (hCyc hc).1
      rcases hSout with ⟨x_out, hx_out⟩
      rw [Finset.mem_sdiff] at hx_out
      obtain ⟨i_out, hi_out, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx_out.1)
      let g (r : ℕ) : V := Q[(i_out + r) % Q.length]'(Nat.mod_lt _ hQpos)
      have hg0 : g 0 ∉ S := by
        have : i_out % Q.length = i_out := Nat.mod_eq_of_lt hi_out
        simpa [g, this] using hx_out.2
      have hgn : g Q.length ∉ S := by
        have : (i_out + Q.length) % Q.length = i_out := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi_out]
        simpa [g, this] using hx_out.2
      let m_in := (i_in + Q.length - i_out) % Q.length
      have hm_lt : m_in < Q.length := Nat.mod_lt _ hQpos
      have hm_in : g m_in ∈ S := by
        have : (i_out + m_in) % Q.length = i_in := by
          dsimp only [m_in]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i_out + (i_in + Q.length - i_out) = i_in + Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi_in]
        simpa [g, this] using hx_in.1
      have hg_adj : ∀ r : ℕ, H.Adj (g r) (g (r + 1)) := by
        intro r
        set idx := (i_out + r) % Q.length
        have hidx : idx < Q.length := Nat.mod_lt _ hQpos
        by_cases hlast : idx + 1 < Q.length
        · have hnext : (i_out + (r + 1)) % Q.length = idx + 1 := by
            rw [← add_assoc, Nat.add_mod, show (i_out + r) % Q.length = idx from rfl,
              Nat.mod_eq_of_lt (by omega : 1 < Q.length), Nat.mod_eq_of_lt hlast]
          exact Or.inl ⟨idx, hlast, Or.inl ⟨rfl, by simp [g, hnext]⟩⟩
        · have hidx_eq : idx = Q.length - 1 := by omega
          have hnext : (i_out + (r + 1)) % Q.length = 0 := by
            rw [← add_assoc, Nat.add_mod, show (i_out + r) % Q.length = Q.length - 1 from hidx_eq,
              Nat.mod_eq_of_lt (by omega : 1 < Q.length), Nat.sub_add_cancel hQpos, Nat.mod_self]
          exact Or.inr ⟨hc, h3, Or.inl ⟨by simp [g, show (i_out + r) % Q.length = Q.length - 1 from hidx_eq],
            by simp [g, hnext]⟩⟩
      let As := (Finset.range (m_in + 1)).filter (fun r => g r ∈ S)
      have hAs_ne : As.Nonempty := ⟨m_in, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_in⟩⟩
      let a := As.min' hAs_ne
      have ha_mem := Finset.mem_filter.mp (Finset.min'_mem As hAs_ne)
      have ha_le : a ≤ m_in := by have := Finset.mem_range.mp ha_mem.1; omega
      have ha_pos : 0 < a := by
        by_contra h0; have ha0 : a = 0 := by omega
        exact hg0 (ha0 ▸ ha_mem.2)
      have ha_prev_out : g (a - 1) ∉ S := by
        intro hmem
        have := Finset.min'_le As (a - 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)
        omega
      let Bs := (Finset.range Q.length).filter (fun r => g r ∈ S)
      have hBs_ne : Bs.Nonempty := ⟨m_in, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_in⟩⟩
      let b := Bs.max' hBs_ne
      have hb_mem := Finset.mem_filter.mp (Finset.max'_mem Bs hBs_ne)
      have hb_lt : b < Q.length := Finset.mem_range.mp hb_mem.1
      have hb_ge : m_in ≤ b := Finset.le_max' Bs m_in (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_in⟩)
      have hb_next_out : g (b + 1) ∉ S := by
        by_cases hbl : b + 1 < Q.length
        · intro hmem
          have := Finset.le_max' Bs (b + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbl, hmem⟩)
          omega
        · have : b + 1 = Q.length := by omega
          rw [this]; exact hgn
      let e1 : V × V := (g a, g (a - 1))
      let e2 : V × V := (g b, g (b + 1))
      have he1 : e1 ∈ cutEdges H S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_mem.2, Finset.mem_compl.mpr ha_prev_out⟩,
        SimpleGraph.Adj.symm (by simpa [Nat.sub_add_cancel ha_pos] using hg_adj (a - 1))⟩
      have he2 : e2 ∈ cutEdges H S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb_mem.2, Finset.mem_compl.mpr hb_next_out⟩,
        hg_adj b⟩
      have hne12 : e1 ≠ e2 := by
        intro heq
        have h1 := hget_inj (Nat.mod_lt _ hQpos) (Nat.mod_lt _ hQpos) (congrArg Prod.fst heq)
        have h2 := hget_inj (Nat.mod_lt _ hQpos) (Nat.mod_lt _ hQpos) (congrArg Prod.snd heq)
        have hab : a = b := by
          have hmod1 : (i_out + a) % Q.length = (i_out + b) % Q.length := h1
          have hdif : a % Q.length = b % Q.length := by
            have := congrArg (fun z => (z + (Q.length - i_out)) % Q.length) hmod1
            rw [Nat.mod_add_mod, Nat.mod_add_mod,
              show i_out + a + (Q.length - i_out) = a + Q.length by omega,
              show i_out + b + (Q.length - i_out) = b + Q.length by omega,
              Nat.add_mod_right, Nat.add_mod_right] at this
            exact this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb_lt] at hdif; exact hdif
        have hmod2 : (i_out + (a - 1)) % Q.length = (i_out + (a + 1)) % Q.length := by
          rw [← hab] at h2; exact h2
        have hdif2 := congrArg (fun z => (z + (Q.length - i_out)) % Q.length) hmod2
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show i_out + (a - 1) + (Q.length - i_out) = (a - 1) + Q.length by omega,
          show i_out + (a + 1) + (Q.length - i_out) = (a + 1) + Q.length by omega,
          Nat.add_mod_right, Nat.add_mod_right] at hdif2
        have h2' := congrArg (fun z => (z + (Q.length - (a - 1))) % Q.length) hdif2
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show (a - 1) + (Q.length - (a - 1)) = Q.length by omega,
          show (a + 1) + (Q.length - (a - 1)) = 2 + Q.length by omega,
          Nat.mod_self, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2'
        omega
      have hsub : ({e1, e2} : Finset (V × V)) ⊆ cutEdges H S := by
        intro p hp; rw [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      exact (Finset.card_pair hne12) ▸ Finset.card_le_card hsub
  have hparity : ∀ B : Finset V, Odd (cutEdges H B).card ↔
      (isCycle = false ∧ ((Q.head hQne ∈ B ∧ Q.getLast hQne ∉ B) ∨ (Q.head hQne ∉ B ∧ Q.getLast hQne ∈ B))) := by
    intro B
    rw [cutEdges_parity]
    have heven_sum : ∀ (S : Finset V), (∀ x ∈ S, Even (hNbrs H x).card) → Even (∑ x ∈ S, (hNbrs H x).card) := by
      intro S hS
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hS a (Finset.mem_insert_self a s)).add (ih (fun x hx => hS x (Finset.mem_insert_of_mem hx)))
    have hdeg_zero_out : ∀ x, x ∉ VQ → (hNbrs H x).card = 0 := by
      intro x hx; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy; exact hx (hHsub x y (Finset.mem_filter.mp hy).2).1
    cases hc : isCycle
    · by_cases hlen1 : Q.length = 1
      · have hhl : Q.head hQne = Q.getLast hQne := by
          rw [hhead_eq, hlast_eq]; congr 1; omega
        have hall0 : ∀ x ∈ B, Even (hNbrs H x).card := by
          intro x _
          have : hNbrs H x = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
            rcases (Finset.mem_filter.mp hy).2 with ⟨_, hi, _⟩ | ⟨hc', _, _⟩
            · omega
            · rw [hc] at hc'; cases hc'
          rw [this]; simp
        have hev := heven_sum B hall0
        simp only [hhl, and_not_self, not_and_self_iff, or_self, and_false, iff_false]
        exact Nat.not_odd_iff_even.mpr hev
      · have hlen2 : 2 ≤ Q.length := by omega
        have hne_hl : Q.head hQne ≠ Q.getLast hQne := by
          rw [hhead_eq, hlast_eq]; intro h; have := hget_inj hQpos (by omega) h; omega
        have hdeg_h : (hNbrs H (Q.head hQne)).card = 1 := by
          rw [hhead_eq]; exact (hdeg_at 0 hQpos).2 hc |>.2 hlen2 (Or.inl rfl)
        have hdeg_l : (hNbrs H (Q.getLast hQne)).card = 1 := by
          rw [hlast_eq]; exact (hdeg_at (Q.length - 1) (by omega)).2 hc |>.2 hlen2 (Or.inr rfl)
        let B_rest := B \ {Q.head hQne, Q.getLast hQne}
        let B_ep := B ∩ {Q.head hQne, Q.getLast hQne}
        have hBsplit : ∑ x ∈ B, (hNbrs H x).card =
            ∑ x ∈ B_rest, (hNbrs H x).card + ∑ x ∈ B_ep, (hNbrs H x).card := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
        have hrest_even : Even (∑ x ∈ B_rest, (hNbrs H x).card) := by
          apply heven_sum
          intro x hx
          have hnot_ep : x ∉ ep := by
            have := (Finset.mem_sdiff.mp hx).2
            simpa [ep, hc] using this
          by_cases hxQ : x ∈ VQ
          · rw [hdeg2 x hxQ hnot_ep]; exact ⟨1, rfl⟩
          · rw [hdeg_zero_out x hxQ]; exact ⟨0, rfl⟩
        have hep_sum : ∑ x ∈ B_ep, (hNbrs H x).card = B_ep.card := by
          rw [Finset.card_eq_sum_ones]
          apply Finset.sum_congr rfl
          intro x hx
          have hx' := (Finset.mem_inter.mp hx).2
          rw [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact hdeg_h
          · exact hdeg_l
        rw [hBsplit, hep_sum]
        rcases hrest_even with ⟨r, hr⟩; rw [hr]
        have hodd_iff : Odd (r + r + B_ep.card) ↔ Odd B_ep.card := by
          constructor
          · rintro ⟨t, ht⟩; exact ⟨t - r, by omega⟩
          · rintro ⟨t, ht⟩; exact ⟨r + t, by omega⟩
        rw [hodd_iff]
        simp only [true_and]
        by_cases hh : Q.head hQne ∈ B <;> by_cases hl : Q.getLast hQne ∈ B
        · have : B_ep = {Q.head hQne, Q.getLast hQne} := by
            ext x; simp only [B_ep, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [this, Finset.card_pair hne_hl]; simp [hh, hl]
        · have : B_ep = {Q.head hQne} := by
            ext x; simp only [B_ep, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hxB, hx⟩ => hx.resolve_right (fun h => hl (h ▸ hxB)), fun h => ⟨h ▸ hh, Or.inl h⟩⟩
          rw [this, Finset.card_singleton]; simp [hh, hl]
        · have : B_ep = {Q.getLast hQne} := by
            ext x; simp only [B_ep, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hxB, hx⟩ => hx.resolve_left (fun h => hh (h ▸ hxB)), fun h => ⟨h ▸ hl, Or.inr h⟩⟩
          rw [this, Finset.card_singleton]; simp [hh, hl]
        · have : B_ep = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
            rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hx'
            · exact hh (Finset.mem_inter.mp hx).1
            · rw [Finset.mem_singleton] at hx'; subst hx'; exact hl (Finset.mem_inter.mp hx).1
          rw [this, Finset.card_empty]; simp [hh, hl]
    · have hall_even : ∀ x ∈ B, Even (hNbrs H x).card := by
        intro x _
        by_cases hxQ : x ∈ VQ
        · rw [hdeg2 x hxQ (by simp [ep, hc])]; exact ⟨1, rfl⟩
        · rw [hdeg_zero_out x hxQ]; exact ⟨0, rfl⟩
      simp only [Bool.true_eq_false, false_and, iff_false]
      exact Nat.not_odd_iff_even.mpr (heven_sum B hall_even)
  exact ⟨hHle, hVQcard, hHsub, hdeg2, hcut2, hparity⟩
def degE {m : ℕ} (π : Config m) (E : Finset (EdgeId m)) (u : Pair m) : ℕ :=
  (E.filter (fun e => src e = u ∨ dst π e = u)).card
lemma degE_symmDiff_parity {m : ℕ} (π : Config m) (E₁ E₂ : Finset (EdgeId m)) (u : Pair m) :
    Odd (degE π (symmDiff E₁ E₂) u) ↔ (Odd (degE π E₁ u) ↔ Even (degE π E₂ u)) := by
  classical
  let A := E₁.filter (fun e => src e = u ∨ dst π e = u)
  let B := E₂.filter (fun e => src e = u ∨ dst π e = u)
  have hsd : (symmDiff E₁ E₂).filter (fun e => src e = u ∨ dst π e = u) = symmDiff A B := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff, A, B]
    tauto
  change Odd ((symmDiff E₁ E₂).filter _).card ↔ (Odd A.card ↔ Even B.card)
  rw [hsd]
  have hcard : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
      rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint hdisj]
    rw [Finset.inter_comm] at h2
    omega
  rw [Nat.odd_iff, Nat.odd_iff, Nat.even_iff]
  omega
lemma degE_notX_even {m : ℕ} (π : Config m) (hno1 : ∀ e : EdgeId m, src e ≠ dst π e)
    (X : Finset (Fin m)) (u : Pair m) :
    Even (degE π (Finset.univ.filter (fun e : EdgeId m => e.1 ∉ X)) u) := by
  classical
  let E := Finset.univ.filter (fun e : EdgeId m => e.1 ∉ X)
  let E_out := E.filter (fun e => src e = u)
  let E_in := E.filter (fun e => dst π e = u)
  have hdisj : Disjoint E_out E_in := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact hno1 e ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  have hunion : E_out ∪ E_in = E.filter (fun e => src e = u ∨ dst π e = u) := by
    ext e; simp only [E_out, E_in, Finset.mem_union, Finset.mem_filter]; tauto
  change Even (E.filter _).card
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let Bset : Finset Bool := Finset.univ.filter (fun b : Bool => sideIdx u b ∉ X)
  have hout_card : E_out.card = (Bset ×ˢ (Finset.univ : Finset (Fin 16))).card := by
    refine Finset.card_bij (fun e _ => (srcSide e, e.2.2))
      (fun e he => by
        have he1 := Finset.mem_filter.mp he
        have heX := (Finset.mem_filter.mp he1.1).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        rw [← he1.2, sideIdx_srcSide]; exact heX)
      (fun e₁ h₁ e₂ h₂ heq => by
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨heq1, heq2⟩
        have hs1 := (Finset.mem_filter.mp h₁).2
        have hs2 := (Finset.mem_filter.mp h₂).2
        have hi : e₁.1 = e₂.1 := by rw [← sideIdx_srcSide e₁, ← sideIdx_srcSide e₂, hs1, hs2, heq1]
        have hj : e₁.2.1.1 = e₂.2.1.1 := by rw [← sideIdx_other_srcSide e₁, ← sideIdx_other_srcSide e₂, hs1, hs2, heq1]
        rcases e₁ with ⟨i₁, ⟨⟨j₁, hj₁⟩, ℓ₁⟩⟩; rcases e₂ with ⟨i₂, ⟨⟨j₂, hj₂⟩, ℓ₂⟩⟩
        dsimp only at hi hj heq2; subst hi; subst hj; subst heq2; rfl)
      (fun p hp => by
        rcases p with ⟨b, ℓ⟩
        rcases Finset.mem_product.mp hp with ⟨hb, _⟩
        have hbX : sideIdx u b ∉ X := (Finset.mem_filter.mp hb).2
        let i := sideIdx u b; let j := sideIdx u (!b)
        have hji : j ≠ i := by
          cases b <;> simp [i, j, sideIdx]
          · exact (ne_of_lt u.2).symm
          · exact ne_of_lt u.2
        let e : EdgeId m := ⟨i, (⟨j, hji⟩, ℓ)⟩
        have hsrc : src e = u := mkPair_sideIdx u b hji.symm
        have hside : srcSide e = b := sideIdx_inj u (by
          have h1 : sideIdx u (srcSide e) = i := by rw [← hsrc]; exact sideIdx_srcSide e
          exact h1)
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbX⟩, hsrc⟩, Prod.ext hside rfl⟩)
  have hin_card : E_in.card = (Bset ×ˢ (Finset.univ : Finset (Fin 16))).card := by
    refine Finset.card_bij (fun e _ => (dstSide π e, (π e.1 e.2).2))
      (fun e he => by
        have he1 := Finset.mem_filter.mp he
        have heX := (Finset.mem_filter.mp he1.1).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        rw [← he1.2, sideIdx_dstSide]; exact heX)
      (fun e₁ h₁ e₂ h₂ heq => by
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨heq1, heq2⟩
        have hd1 := (Finset.mem_filter.mp h₁).2
        have hd2 := (Finset.mem_filter.mp h₂).2
        have hi : e₁.1 = e₂.1 := by rw [← sideIdx_dstSide π e₁, ← sideIdx_dstSide π e₂, hd1, hd2, heq1]
        have hj : (π e₁.1 e₁.2).1.1 = (π e₂.1 e₂.2).1.1 := by
          rw [← sideIdx_other_dstSide π e₁, ← sideIdx_other_dstSide π e₂, hd1, hd2, heq1]
        rcases e₁ with ⟨i₁, p₁⟩; rcases e₂ with ⟨i₂, p₂⟩
        dsimp only at hi hj heq2; subst hi
        have hp : p₁ = p₂ := (π i₁).injective (Prod.ext (Subtype.ext hj) heq2)
        subst hp; rfl)
      (fun p hp => by
        rcases p with ⟨b, ℓ⟩
        rcases Finset.mem_product.mp hp with ⟨hb, _⟩
        have hbX : sideIdx u b ∉ X := (Finset.mem_filter.mp hb).2
        let i := sideIdx u b; let j := sideIdx u (!b)
        have hji : j ≠ i := by
          cases b <;> simp [i, j, sideIdx]
          · exact (ne_of_lt u.2).symm
          · exact ne_of_lt u.2
        let sl := (π i).symm (⟨j, hji⟩, ℓ)
        let e : EdgeId m := ⟨i, sl⟩
        have hdst : dst π e = u := by
          have h1 : (π i sl).1.1 = j := by simp [sl]
          exact (dst_eq_mkPair_of_val π i sl j hji h1).trans (mkPair_sideIdx u b hji.symm)
        have hside : dstSide π e = b := sideIdx_inj u (by
          have h1 : sideIdx u (dstSide π e) = i := by rw [← hdst]; exact sideIdx_dstSide π e
          exact h1)
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbX⟩, hdst⟩,
          Prod.ext hside (by simp [e, sl])⟩)
  rw [hout_card, hin_card]
  exact ⟨(Bset ×ˢ (Finset.univ : Finset (Fin 16))).card, rfl⟩
lemma degE_EJ_eq_cut {m s : ℕ} (hs : 3 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hno1 : ∀ e : EdgeId m, src e ≠ dst π e)
    (H : SimpleGraph (Pair m × BV s)) (hHle : H ≤ baseGraph π nxt s hs)
    (u : Pair m) :
    let EJ := Finset.univ.filter (fun e : EdgeId m => H.Adj (tailV s hs e) (headV π nxt s hs e))
    degE π EJ u = (cutEdges H (Finset.univ.filter (fun x : Pair m × BV s => x.1 = u))).card := by
  classical
  intro EJ
  let Bu := Finset.univ.filter (fun x : Pair m × BV s => x.1 = u)
  refine Finset.card_bij
    (fun e _ => if src e = u then (tailV s hs e, headV π nxt s hs e)
                else (headV π nxt s hs e, tailV s hs e))
    ?_ ?_ ?_
  · intro e he
    have he' := Finset.mem_filter.mp he
    have hadj : H.Adj (tailV s hs e) (headV π nxt s hs e) := (Finset.mem_filter.mp he'.1).2
    by_cases hsrc : src e = u
    · rw [if_pos hsrc]
      simp only [cutEdges, Bu, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl, Finset.mem_univ, true_and, tailV, headV]
      exact ⟨⟨hsrc, fun hd => hno1 e (hsrc.trans hd.symm)⟩, hadj⟩
    · have hdst : dst π e = u := he'.2.resolve_left hsrc
      rw [if_neg hsrc]
      simp only [cutEdges, Bu, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl, Finset.mem_univ, true_and, tailV, headV]
      exact ⟨⟨hdst, hsrc⟩, SimpleGraph.Adj.symm hadj⟩
  · intro e₁ _ e₂ _ heq
    by_cases h1 : src e₁ = u <;> by_cases h2 : src e₂ = u <;> simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
    · exact tailV_injective s hs heq.1
    · exact (tailV_ne_headV π nxt s hs e₁ e₂ heq.1).elim
    · exact (tailV_ne_headV π nxt s hs e₂ e₁ heq.1.symm).elim
    · exact headV_injective π nxt hnxt s hs heq.1
  · rintro ⟨x, y⟩ hp
    simp only [cutEdges, Bu, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨hx, hy⟩, hadj⟩
    rcases hHle hadj with ⟨hxy, _⟩ | ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hy (hxy.symm.trans hx)).elim
    · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Or.inl hx⟩, ?_⟩
      simp [show src e = u from hx]
    · have hnsrc : src e ≠ u := hy
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Adj.symm hadj⟩, Or.inr hx⟩, ?_⟩
      simp [hnsrc]
lemma odd_vertices_connected {m : ℕ} (π : Config m) (hno1 : ∀ e : EdgeId m, src e ≠ dst π e)
    (E : Finset (EdgeId m)) (u₁ u₂ : Pair m) (hne : u₁ ≠ u₂)
    (hodd1 : Odd (degE π E u₁)) (hodd2 : Odd (degE π E u₂))
    (heven_other : ∀ u : Pair m, u ≠ u₁ → u ≠ u₂ → Even (degE π E u)) :
    u₂ ∈ mBall π u₁ E.card := by
  classical
  let adjE (a b : Pair m) : Prop :=
    ∃ e ∈ E, (src e = a ∧ dst π e = b) ∨ (src e = b ∧ dst π e = a)
  have hadjE_symm : Symmetric adjE := by
    rintro a b ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inr h⟩
    · exact ⟨e, he, Or.inl h⟩
  let R := Relation.ReflTransGen adjE
  let C : Finset (Pair m) := Finset.univ.filter (fun u => R u₁ u)
  have hC_even : Even (∑ u ∈ C, degE π E u) := by
    let EC := E.filter (fun e => src e ∈ C ∧ dst π e ∈ C)
    have hsum_eq : ∑ u ∈ C, degE π E u = 2 * EC.card := by
      have hsplit : ∀ u ∈ C, degE π E u =
          (EC.filter (fun e => src e = u)).card + (EC.filter (fun e => dst π e = u)).card := by
        intro u hu
        have huR : R u₁ u := (Finset.mem_filter.mp hu).2
        have hdisj : Disjoint (EC.filter (fun e => src e = u)) (EC.filter (fun e => dst π e = u)) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          exact hno1 e ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        unfold degE
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext e
        simp only [EC, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨heE, hsrc | hdst⟩
          · left; refine ⟨⟨heE, hsrc ▸ hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hsrc⟩
            exact Relation.ReflTransGen.tail huR ⟨e, heE, Or.inl ⟨hsrc, rfl⟩⟩
          · right; refine ⟨⟨heE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hdst ▸ hu⟩, hdst⟩
            exact Relation.ReflTransGen.tail huR ⟨e, heE, Or.inr ⟨rfl, hdst⟩⟩
        · rintro (⟨⟨heE, _, _⟩, hsrc⟩ | ⟨⟨heE, _, _⟩, hdst⟩)
          · exact ⟨heE, Or.inl hsrc⟩
          · exact ⟨heE, Or.inr hdst⟩
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
        Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_card_fiberwise_eq_card_filter]
      have h1 : EC.filter (fun e => src e ∈ C) = EC :=
        Finset.filter_true_of_mem (fun e he => (Finset.mem_filter.mp he).2.1)
      have h2 : EC.filter (fun e => dst π e ∈ C) = EC :=
        Finset.filter_true_of_mem (fun e he => (Finset.mem_filter.mp he).2.2)
      rw [h1, h2]; ring
    rw [hsum_eq]; exact ⟨EC.card, by ring⟩
  have hu2C : u₂ ∈ C := by
    by_contra hu2nC
    have hu1C : u₁ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    rw [← Finset.add_sum_erase C (degE π E) hu1C] at hC_even
    have hrest_even : Even (∑ u ∈ C.erase u₁, degE π E u) := by
      have : ∀ S : Finset (Pair m), (∀ u ∈ S, Even (degE π E u)) → Even (∑ u ∈ S, degE π E u) := by
        intro S hS; induction S using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hS a (Finset.mem_insert_self a s)).add (ih (fun x hx => hS x (Finset.mem_insert_of_mem hx)))
      apply this
      intro u hu
      have hne1 : u ≠ u₁ := Finset.ne_of_mem_erase hu
      have hne2 : u ≠ u₂ := fun h => hu2nC (h ▸ Finset.mem_of_mem_erase hu)
      exact heven_other u hne1 hne2
    rcases hodd1 with ⟨a, ha⟩; rcases hrest_even with ⟨b, hb⟩; rcases hC_even with ⟨c, hc⟩
    omega
  have hwalk_of_R : ∀ v : Pair m, R u₁ v → ∃ d : ℕ, ∃ w : Fin d → DirEdge m,
      (∀ r : Fin d, (w r).1 ∈ E) ∧ IsMWalk π u₁ v w := by
    intro v hRv
    induction hRv with
    | refl => exact ⟨0, Fin.elim0, fun r => Fin.elim0 r, Or.inl ⟨rfl, rfl⟩⟩
    | tail _ hstep ih =>
      rcases ih with ⟨d, w, hwE, hw⟩
      rcases hstep with ⟨e, heE, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
      · let de : DirEdge m := (e, true)
        let w' : Fin (d + 1) → DirEdge m := fun j => if hj : j.val < d then w ⟨j.val, hj⟩ else de
        refine ⟨d + 1, w', fun j => by dsimp only [w']; split_ifs; exact hwE _; exact heE,
          Or.inr ⟨Nat.succ_pos d, ?_, ?_, ?_⟩⟩
        · rcases hw with ⟨rfl, rfl⟩ | ⟨hd0, hst, _, _⟩
          · simp [w', de, startV, hs]
          · simp [w', hd0, hst]
        · simp [w', de, endV, hd]
        · intro j hj
          rcases hw with ⟨rfl, rfl⟩ | ⟨hd0, _, hen, hsp⟩
          · omega
          · by_cases hjd : j + 1 < d
            · simp [w', Nat.lt_of_succ_lt hjd, hjd, hsp j hjd]
            · have h1 : j < d := by omega
              dsimp only [w']; rw [dif_pos h1, dif_neg hjd]
              have hfin : (⟨j, h1⟩ : Fin d) = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
              rw [hfin, hen]; exact hs.symm
      · let de : DirEdge m := (e, false)
        let w' : Fin (d + 1) → DirEdge m := fun j => if hj : j.val < d then w ⟨j.val, hj⟩ else de
        refine ⟨d + 1, w', fun j => by dsimp only [w']; split_ifs; exact hwE _; exact heE,
          Or.inr ⟨Nat.succ_pos d, ?_, ?_, ?_⟩⟩
        · rcases hw with ⟨rfl, rfl⟩ | ⟨hd0, hst, _, _⟩
          · simp [w', de, startV, hd]
          · simp [w', hd0, hst]
        · simp [w', de, endV, hs]
        · intro j hj
          rcases hw with ⟨rfl, rfl⟩ | ⟨hd0, _, hen, hsp⟩
          · omega
          · by_cases hjd : j + 1 < d
            · simp [w', Nat.lt_of_succ_lt hjd, hjd, hsp j hjd]
            · have h1 : j < d := by omega
              dsimp only [w']; rw [dif_pos h1, dif_neg hjd]
              have hfin : (⟨j, h1⟩ : Fin d) = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
              rw [hfin, hen]; exact hd.symm
  have hwalk_ex : ∃ d : ℕ, ∃ w : Fin d → DirEdge m,
      (∀ r : Fin d, (w r).1 ∈ E) ∧ IsMWalk π u₁ u₂ w :=
    hwalk_of_R u₂ (Finset.mem_filter.mp hu2C).2
  set d := Nat.find hwalk_ex
  obtain ⟨w, hwE, hw⟩ := Nat.find_spec hwalk_ex
  have hd_le : d ≤ E.card := by
    have hno_rep : ∀ (a b : Fin d), (w a).1 = (w b).1 → a.val < b.val → False := by
      intro a b hab hlt
      rcases hw with ⟨_, heq12⟩ | ⟨hd0, hst, hen, hsp⟩
      · exact hne heq12
      · by_cases hdir : (w a).2 = (w b).2
        ·
          have hsame_s : startV π (w a) = startV π (w b) := by
            simp only [startV, hab, hdir]
          let d' := d - (b.val - a.val)
          let w' : Fin d' → DirEdge m := fun j =>
            if hj : j.val < a.val then w ⟨j.val, by omega⟩
            else w ⟨j.val + (b.val - a.val), by omega⟩
          have hd'lt : d' < d := by omega
          have hd'pos : 0 < d' := by omega
          have hw' : IsMWalk π u₁ u₂ w' := by
            right; refine ⟨hd'pos, ?_, ?_, ?_⟩
            · dsimp only [w']
              by_cases ha0 : 0 < a.val
              · rw [dif_pos ha0]; exact hst
              · rw [dif_neg ha0]
                have ha0' : a = ⟨0, hd0⟩ := Fin.ext (by dsimp only; omega)
                have hb' : (⟨0 + (b.val - a.val), by omega⟩ : Fin d) = b := Fin.ext (by dsimp only; omega)
                rw [hb', ← hsame_s, ha0']; exact hst
            · dsimp only [w']
              have hnot : ¬ (d' - 1 < a.val) := by omega
              rw [dif_neg hnot]
              have : (⟨d' - 1 + (b.val - a.val), by omega⟩ : Fin d) = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [this]; exact hen
            · intro j hj
              dsimp only [w']
              by_cases hja : j + 1 < a.val
              · rw [dif_pos (by omega), dif_pos hja]; exact hsp j (by omega)
              · by_cases hjlt : j < a.val
                · rw [dif_pos hjlt, dif_neg hja]
                  have hj_eq : j + 1 = a.val := by omega
                  have hb' : (⟨j + 1 + (b.val - a.val), by omega⟩ : Fin d) = b := Fin.ext (by dsimp only; omega)
                  rw [hb', ← hsame_s]
                  have ha' : (⟨j + 1, by omega⟩ : Fin d) = a := Fin.ext hj_eq
                  have hspj := hsp j (by omega)
                  rwa [ha'] at hspj
                · rw [dif_neg hjlt, dif_neg (by omega)]
                  have := hsp (j + (b.val - a.val)) (by omega)
                  simpa [Nat.add_right_comm] using this
          exact Nat.find_min hwalk_ex hd'lt ⟨w', fun j => by dsimp only [w']; split_ifs <;> exact hwE _, hw'⟩
        ·
          have hsame_se : startV π (w a) = endV π (w b) := by
            rcases h1 : (w a).2 <;> rcases h2 : (w b).2
            · exact (hdir (h1.trans h2.symm)).elim
            · simp [startV, endV, h1, h2, hab]
            · simp [startV, endV, h1, h2, hab]
            · exact (hdir (h1.trans h2.symm)).elim
          let d' := d - (b.val - a.val + 1)
          have hd'lt : d' < d := by omega
          by_cases hd'0 : d' = 0
          ·
            have ha0 : a = ⟨0, hd0⟩ := Fin.ext (by dsimp only; omega)
            have hbd : b = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
            rw [ha0, hbd, hst, hen] at hsame_se
            exact hne hsame_se
          · have hd'pos : 0 < d' := by omega
            let w' : Fin d' → DirEdge m := fun j =>
              if hj : j.val < a.val then w ⟨j.val, by omega⟩
              else w ⟨j.val + (b.val - a.val + 1), by omega⟩
            have hw' : IsMWalk π u₁ u₂ w' := by
              right; refine ⟨hd'pos, ?_, ?_, ?_⟩
              · dsimp only [w']
                by_cases ha0 : 0 < a.val
                · rw [dif_pos ha0]; exact hst
                · rw [dif_neg ha0]
                  have ha0' : a = ⟨0, hd0⟩ := Fin.ext (by dsimp only; omega)
                  have hb1 : b.val + 1 < d := by omega
                  have hspb := hsp b.val hb1
                  have hidx : (⟨0 + (b.val - a.val + 1), by omega⟩ : Fin d) = ⟨b.val + 1, hb1⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hidx, ← hspb, ← hsame_se, ha0']; exact hst
              · dsimp only [w']
                by_cases hlast_a : d' - 1 < a.val
                ·
                  rw [dif_pos hlast_a]
                  have ha' : (⟨d' - 1 + 1, by omega⟩ : Fin d) = a := Fin.ext (by dsimp only; omega)
                  have hbd : b = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
                  have hspa := hsp (d' - 1) (by omega)
                  rw [hspa, ha', hsame_se, hbd]; exact hen
                · rw [dif_neg hlast_a]
                  have : (⟨d' - 1 + (b.val - a.val + 1), by omega⟩ : Fin d) = ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [this]; exact hen
              · intro j hj
                dsimp only [w']
                by_cases hja : j + 1 < a.val
                · rw [dif_pos (by omega), dif_pos hja]; exact hsp j (by omega)
                · by_cases hjlt : j < a.val
                  · rw [dif_pos hjlt, dif_neg hja]
                    have hj_eq : j + 1 = a.val := by omega
                    have ha' : (⟨j + 1, by omega⟩ : Fin d) = a := Fin.ext hj_eq
                    have hidx : (⟨j + 1 + (b.val - a.val + 1), by omega⟩ : Fin d) = ⟨b.val + 1, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rw [hidx, ← hsp b.val (by omega), ← hsame_se]
                    have hspj := hsp j (by omega)
                    rwa [ha'] at hspj
                  · rw [dif_neg hjlt, dif_neg (by omega)]
                    have := hsp (j + (b.val - a.val + 1)) (by omega)
                    simpa [Nat.add_right_comm] using this
            exact Nat.find_min hwalk_ex hd'lt ⟨w', fun j => by dsimp only [w']; split_ifs <;> exact hwE _, hw'⟩
    have hinj : Function.Injective (fun r : Fin d => (w r).1) := by
      intro a b hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne (fun h => hne_ab (Fin.ext h)) with hlt | hlt
      · exact hno_rep a b hab hlt
      · exact hno_rep b a hab.symm hlt
    have hsub : Finset.univ.image (fun r : Fin d => (w r).1) ⊆ E := by
      intro e he; rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩; exact hwE r
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  exact mBall_mono π u₁ hd_le (mem_mBall_of_mWalk π hw)
def adjInAi {m : ℕ} (π : Config m) (i : Fin m) (Y : Finset (Other m i)) (a b : Other m i) : Prop :=
  a ∉ Y ∧ b ∉ Y ∧ ∃ ℓ : Fin 16, (π i (a, ℓ)).1 = b ∨ (π i (b, ℓ)).1 = a
lemma small_components_le {m : ℕ} (π : Config m) (hexp : HasExpansion π) (i : Fin m)
    (Y : Finset (Other m i)) :
    ∃ C : Finset (Other m i),
      C ⊆ Finset.univ \ Y ∧
      ((Finset.univ \ Y) \ C).card ≤ 16 * Y.card ∧
      (∀ a ∈ C, ∀ b ∈ C, Relation.ReflTransGen (adjInAi π i Y) a b) ∧
      (∀ a ∈ C, ∀ b ∈ Finset.univ \ Y, adjInAi π i Y a b → b ∈ C) := by
  classical
  let S : Finset (Other m i) := Finset.univ \ Y
  let R := Relation.ReflTransGen (adjInAi π i Y)
  have hadj_symm : Symmetric (adjInAi π i Y) := by
    rintro a b ⟨ha, hb, ℓ, h | h⟩
    · exact ⟨hb, ha, ℓ, Or.inr h⟩
    · exact ⟨hb, ha, ℓ, Or.inl h⟩
  have hR_symm : ∀ {a b}, R a b → R b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hadj_symm hstep)).trans ih
  let comp (v : Other m i) : Finset (Other m i) := S.filter (fun w => R v w)
  have hcomp_self : ∀ v ∈ S, v ∈ comp v := fun v hv => Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
  have hcomp_eq : ∀ {v w : Other m i}, R v w → comp v = comp w := by
    intro v w hvw; ext z
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hz, hvz⟩ => ⟨hz, (hR_symm hvw).trans hvz⟩, fun ⟨hz, hwz⟩ => ⟨hz, hvw.trans hwz⟩⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨v₀, hv₀S, hv₀max⟩ := Finset.exists_max_image S (fun v => (comp v).card) hSne
    let C := comp v₀
    refine ⟨C, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    ·
      let Comps : Finset (Finset (Other m i)) := (S \ C).image comp
      have hpart : S \ C = Comps.biUnion id := by
        ext w
        simp only [Finset.mem_biUnion, Comps, Finset.mem_image, id_eq]
        constructor
        · intro hw
          have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
          exact ⟨comp w, ⟨w, hw, rfl⟩, hcomp_self w hwS⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, hwv⟩
          have hv' := Finset.mem_sdiff.mp hv
          have hw' := Finset.mem_filter.mp hwv
          refine Finset.mem_sdiff.mpr ⟨hw'.1, fun hwC => hv'.2 ?_⟩
          exact Finset.mem_filter.mpr ⟨hv'.1, (Finset.mem_filter.mp hwC).2.trans (hR_symm hw'.2)⟩
      have hpw : (Comps : Set (Finset (Other m i))).PairwiseDisjoint id := by
        intro K₁ hK₁ K₂ hK₂ hne
        rcases Finset.mem_image.mp hK₁ with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp hK₂ with ⟨v₂, _, rfl⟩
        change Disjoint (comp v₁) (comp v₂)
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        exact hne (hcomp_eq ((Finset.mem_filter.mp hz₁).2.trans (hR_symm (Finset.mem_filter.mp hz₂).2)))
      have hcard_SC : (S \ C).card = ∑ K ∈ Comps, K.card := by
        rw [hpart, Finset.card_biUnion hpw]; rfl
      let bdry (K : Finset (Other m i)) : Finset (Slot m i) :=
        Finset.univ.filter (fun p : Slot m i => p.1 ∈ K ∧ (π i p).1 ∈ Y)
      have hK_le_bdry : ∀ K ∈ Comps, K.card ≤ (bdry K).card := by
        intro K hK
        rcases Finset.mem_image.mp hK with ⟨v, hv, rfl⟩
        have hv' := Finset.mem_sdiff.mp hv
        have hdisj_KC : Disjoint (comp v) C := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact hv'.2 (Finset.mem_filter.mpr ⟨hv'.1, (Finset.mem_filter.mp hz2).2.trans (hR_symm (Finset.mem_filter.mp hz1).2)⟩)
        have hle_C : (comp v).card ≤ C.card := hv₀max v hv'.1
        have hcard_other : Fintype.card (Other m i) = m - 1 := by
          simp [Other, Fintype.card_subtype_compl]
        have hhalf : (comp v).card ≤ (m - 1) / 2 := by
          have h1 : (comp v).card + C.card ≤ m - 1 := by
            rw [← Finset.card_union_of_disjoint hdisj_KC, ← hcard_other]
            exact Finset.card_le_univ _
          omega
        have hexpK := hexp i (comp v) hhalf
        refine hexpK.trans (Finset.card_le_card ?_)
        intro p hp
        simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨hp.1, ?_⟩
        by_contra hnotY
        have hp1S : p.1 ∈ S := (Finset.mem_filter.mp hp.1).1
        have hpiS : (π i p).1 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotY⟩
        have hadj : adjInAi π i Y p.1 (π i p).1 :=
          ⟨(Finset.mem_sdiff.mp hp1S).2, hnotY, p.2, Or.inl rfl⟩
        exact hp.2 (Finset.mem_filter.mpr ⟨hpiS, Relation.ReflTransGen.tail (Finset.mem_filter.mp hp.1).2 hadj⟩)
      have hbdry_disj : (Comps : Set (Finset (Other m i))).PairwiseDisjoint bdry := by
        intro K₁ hK₁ K₂ hK₂ hne
        change Disjoint (bdry K₁) (bdry K₂)
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact Finset.disjoint_left.mp (hpw hK₁ hK₂ hne) (Finset.mem_filter.mp hp1).2.1 (Finset.mem_filter.mp hp2).2.1
      have hbdry_sub : Comps.biUnion bdry ⊆ Finset.univ.filter (fun p : Slot m i => (π i p).1 ∈ Y) := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨K, _, hpK⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpK).2.2⟩
      have htarget_card : (Finset.univ.filter (fun p : Slot m i => (π i p).1 ∈ Y)).card = 16 * Y.card := by
        have hbij : (Finset.univ.filter (fun p : Slot m i => (π i p).1 ∈ Y)).card =
            (Y ×ˢ (Finset.univ : Finset (Fin 16))).card := by
          refine Finset.card_bij (fun p _ => π i p)
            (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => (π i).injective h)
            (fun q hq => ⟨(π i).symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_product.mp hq).1]⟩,
              Equiv.apply_symm_apply _ _⟩)
        rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      calc
        (S \ C).card = ∑ K ∈ Comps, K.card := hcard_SC
        _ ≤ ∑ K ∈ Comps, (bdry K).card := Finset.sum_le_sum hK_le_bdry
        _ = (Comps.biUnion bdry).card := (Finset.card_biUnion hbdry_disj).symm
        _ ≤ (Finset.univ.filter (fun p : Slot m i => (π i p).1 ∈ Y)).card := Finset.card_le_card hbdry_sub
        _ = 16 * Y.card := htarget_card
    · intro a ha b hb
      exact (hR_symm (Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2
    · intro a ha b hb hab
      exact Finset.mem_filter.mpr ⟨hb, Relation.ReflTransGen.tail (Finset.mem_filter.mp ha).2 hab⟩
  · have hSe : Finset.univ \ Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    exact ⟨∅, by simp, by simp [hSe], by simp, by simp [hSe]⟩
lemma card_edges_with_src {m : ℕ} (u : Pair m) :
    (Finset.univ.filter (fun e : EdgeId m => src e = u)).card = 32 := by
  classical
  have hbij : (Finset.univ.filter (fun e : EdgeId m => src e = u)).card =
      Fintype.card (Bool × Fin 16) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun e _ => (srcSide e, e.2.2))
      (fun _ _ => Finset.mem_univ _)
      (fun e₁ h₁ e₂ h₂ heq => by
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨heq1, heq2⟩
        have hs1 := (Finset.mem_filter.mp h₁).2; have hs2 := (Finset.mem_filter.mp h₂).2
        have hi : e₁.1 = e₂.1 := by rw [← sideIdx_srcSide e₁, ← sideIdx_srcSide e₂, hs1, hs2, heq1]
        have hj : e₁.2.1.1 = e₂.2.1.1 := by rw [← sideIdx_other_srcSide e₁, ← sideIdx_other_srcSide e₂, hs1, hs2, heq1]
        rcases e₁ with ⟨i₁, ⟨⟨j₁, hj₁⟩, ℓ₁⟩⟩; rcases e₂ with ⟨i₂, ⟨⟨j₂, hj₂⟩, ℓ₂⟩⟩
        dsimp only at hi hj heq2; subst hi; subst hj; subst heq2; rfl)
      (fun p _ => by
        rcases p with ⟨b, ℓ⟩
        let i := sideIdx u b; let j := sideIdx u (!b)
        have hji : j ≠ i := by
          cases b <;> simp [i, j, sideIdx]
          · exact (ne_of_lt u.2).symm
          · exact ne_of_lt u.2
        let e : EdgeId m := ⟨i, (⟨j, hji⟩, ℓ)⟩
        have hsrc : src e = u := mkPair_sideIdx u b hji.symm
        have hside : srcSide e = b := sideIdx_inj u (by
          have h1 : sideIdx u (srcSide e) = i := by rw [← hsrc]; exact sideIdx_srcSide e
          exact h1)
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc⟩, Prod.ext hside rfl⟩)
  rw [hbij]; simp
lemma sum_card_Yi_eq_two_mul {m : ℕ} (Y : Finset (Pair m)) :
    ∑ i : Fin m, (Finset.univ.filter (fun j : Other m i => mkPair i j.1 j.2.symm ∈ Y)).card = 2 * Y.card := by
  classical
  let Yi (i : Fin m) : Finset (Other m i) :=
    Finset.univ.filter (fun j : Other m i => mkPair i j.1 j.2.symm ∈ Y)
  let S_inc := (Finset.univ : Finset (Fin m)).sigma Yi
  have h1 : ∑ i : Fin m, (Yi i).card = S_inc.card := (Finset.card_sigma _ _).symm
  have h2 : S_inc.card = (Y ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij
      (fun p _ => (mkPair p.1 p.2.1 p.2.2.symm, decide (p.1 = (mkPair p.1 p.2.1 p.2.2.symm).1.2)))
      (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2, Finset.mem_univ _⟩)
      (fun p₁ _ p₂ _ heq => by
        simp only [Prod.mk.injEq] at heq
        have hidx : ∀ (i : Fin m) (j : Other m i),
            sideIdx (mkPair i j.1 j.2.symm) (decide (i = (mkPair i j.1 j.2.symm).1.2)) = i := by
          intro i j
          have hm := mem_mkPair_left i j.1 j.2.symm
          by_cases h2 : i = (mkPair i j.1 j.2.symm).1.2
          · rw [decide_eq_true h2]; simp only [sideIdx, ↓reduceIte]; exact h2.symm
          · rw [decide_eq_false h2]; simp only [sideIdx, Bool.false_eq_true, ↓reduceIte]
            exact hm.resolve_right (Ne.symm h2)
        have hi : p₁.1 = p₂.1 := by
          rw [← hidx p₁.1 p₁.2, ← hidx p₂.1 p₂.2, heq.2, heq.1]
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩; dsimp only at hi heq; subst hi
        have hj : j₁.1 = j₂.1 := mkPair_inj_right i₁ j₁.1 j₂.1 j₁.2.symm j₂.2.symm heq.1
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hj)))
      (fun q hq => by
        rcases q with ⟨u, b⟩
        rcases Finset.mem_product.mp hq with ⟨huY, _⟩
        let i := sideIdx u b; let j := sideIdx u (!b)
        have hji : j ≠ i := by
          cases b <;> simp [i, j, sideIdx]
          · exact (ne_of_lt u.2).symm
          · exact ne_of_lt u.2
        have hmk : mkPair i j hji.symm = u := mkPair_sideIdx u b hji.symm
        refine ⟨⟨i, ⟨j, hji⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk.symm ▸ huY⟩⟩,
          Prod.ext hmk ?_⟩
        rw [hmk]; cases b <;> simp [i, sideIdx, ne_of_lt u.2])
  rw [h1, h2, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
lemma exists_block_exit_edge {m s : ℕ} (hs3 : 3 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (Q : List (Pair m × BV s)) (isCycle : Bool)
    (hQne : Q ≠ []) (hQnd : Q.Nodup)
    (hHle : listGraph Q isCycle hQne hQnd ≤ baseGraph π nxt s hs3)
    (u : Pair m)
    (huV : u ∈ Q.toFinset.image Prod.fst)
    (hout : ∃ w ∈ Q.toFinset, w.1 ≠ u) :
    ∃ e : EdgeId m,
      (listGraph Q isCycle hQne hQnd).Adj (tailV s hs3 e) (headV π nxt s hs3 e) ∧
      (src e = u ∨ dst π e = u) := by
  classical
  let H := listGraph Q isCycle hQne hQnd
  let VQ := Q.toFinset
  let Bu := Finset.univ.filter (fun x : Pair m × BV s => x.1 = u)
  have hBu_ne : (Bu ∩ VQ).Nonempty := by
    rcases Finset.mem_image.mp huV with ⟨x, hxV, rfl⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hxV⟩⟩
  have hBu_out : (VQ \ Bu).Nonempty := by
    rcases hout with ⟨w, hwV, hwu⟩
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hwV, fun h => hwu (Finset.mem_filter.mp h).2⟩⟩
  rcases hBu_ne with ⟨x1, hx1⟩; rcases hBu_out with ⟨x2, hx2⟩
  obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hx1).2)
  obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hx2).1)
  have hcross : ∃ k : ℕ, ∃ hk : k + 1 < Q.length, (Q[k]'(by omega)).1 ≠ (Q[k + 1]'hk).1 ∧
      ((Q[k]'(by omega)).1 = u ∨ (Q[k + 1]'hk).1 = u) := by
    by_cases hlt : i1 < i2
    · let Sidx := (Finset.range (i2 + 1)).filter (fun k => i1 ≤ k ∧ ∃ hk : k < Q.length, (Q[k]'hk).1 ≠ u)
      have hSne : Sidx.Nonempty := ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨by omega, hi2, fun h => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩⟩
      let k := Sidx.min' hSne
      have hk_m := Finset.mem_filter.mp (Finset.min'_mem Sidx hSne)
      have hk_le : k ≤ i2 := by have := Finset.mem_range.mp hk_m.1; omega
      have hk_gt : i1 < k := by
        by_contra h; have hke : k = i1 := by omega
        rcases hk_m.2.2 with ⟨_, hne⟩
        have hki : Q[k]'(by omega) = Q[i1]'hi1 := by congr 1
        exact hne (by rw [hki]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).1).2)
      have hk_prev : (Q[k - 1]'(by omega)).1 = u := by
        by_contra hne
        have hmem : k - 1 ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega, hne⟩⟩
        have := Finset.min'_le Sidx (k - 1) hmem; omega
      refine ⟨k - 1, by omega, ?_, Or.inl hk_prev⟩
      rcases hk_m.2.2 with ⟨_, hne⟩
      rw [hk_prev]; intro heq; exact hne (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using heq.symm)
    · have hgt : i2 < i1 := by
        by_contra h; have heq : i1 = i2 := by omega
        subst heq
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
      let Sidx := (Finset.range i1).filter (fun k => ∃ hk : k < Q.length, (Q[k]'hk).1 ≠ u)
      have hSne : Sidx.Nonempty := ⟨i2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt,
        ⟨hi2, fun h => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩⟩
      let k := Sidx.max' hSne
      have hk_m := Finset.mem_filter.mp (Finset.max'_mem Sidx hSne)
      have hk_lt : k < i1 := Finset.mem_range.mp hk_m.1
      have hk_next : (Q[k + 1]'(by omega)).1 = u := by
        by_cases he : k + 1 = i1
        · simpa [he] using (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).1).2
        · by_contra hne
          have hmem : k + 1 ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hne⟩⟩
          have := Finset.le_max' Sidx (k + 1) hmem; omega
      refine ⟨k, by omega, ?_, Or.inr hk_next⟩
      rcases hk_m.2 with ⟨_, hne⟩
      rw [hk_next]; exact hne
  rcases hcross with ⟨k, hk, hne_u, hu_end⟩
  have hadjH : H.Adj (Q[k]'(by omega)) (Q[k + 1]'hk) := Or.inl ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩
  rcases hHle hadjH with ⟨h1, _⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact (hne_u h1).elim
  · refine ⟨e, h1 ▸ h2 ▸ hadjH, ?_⟩
    rcases hu_end with h | h
    · left; rw [← h, h1]; rfl
    · right; rw [← h, h2]; rfl
  · refine ⟨e, SimpleGraph.Adj.symm (h1 ▸ h2 ▸ hadjH), ?_⟩
    rcases hu_end with h | h
    · right; rw [← h, h2]; rfl
    · left; rw [← h, h1]; rfl
set_option maxHeartbeats 800000 in
lemma lemma_5_4 {m s : ℕ} (hs : 2001 ≤ s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hexp : HasExpansion π)
    (hno1 : ∀ e : EdgeId m, src e ≠ dst π e)
    (Q : List (Pair m × BV s)) (isCycle : Bool)
    (hQne : Q ≠ []) (hQnd : Q.Nodup)
    (hQch : Q.IsChain (baseGraph π nxt s (by omega)).Adj)
    (hCyc : isCycle = true → 3 ≤ Q.length ∧
      (baseGraph π nxt s (by omega)).Adj (Q.getLast hQne) (Q.head hQne))
    (hEJne : (Finset.univ.filter (fun e : EdgeId m =>
      (listGraph Q isCycle hQne hQnd).Adj (tailV s (by omega) e) (headV π nxt s (by omega) e))).Nonempty) :
    let H := listGraph Q isCycle hQne hQnd
    let EJ := Finset.univ.filter (fun e : EdgeId m => H.Adj (tailV s (by omega) e) (headV π nxt s (by omega) e))
    let δ : ℕ := if isCycle then 0 else 1
    ∃ X : Finset (Fin m),
      let EFX := symmDiff EJ (Finset.univ.filter (fun e : EdgeId m => e.1 ∉ X))
      let VFX := Finset.univ.filter (fun u : Pair m => ∃ e ∈ EFX, src e = u ∨ dst π e = u)
      let X2 := Finset.univ.filter (fun u : Pair m => u.1.1 ∈ X ∧ u.1.2 ∈ X)
      105600 * Q.length + WVal s * EFX.card ≤
        105600 * (∑ u ∈ (Finset.univ : Finset (Pair m)).filter (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X),
          (WVal s - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)))) +
        105600 * WVal s * (VFX ∩ X2).card +
        211200 * δ * WVal s ∧
      (∀ u : Pair m, Odd (degE π EFX u) ↔
        (isCycle = false ∧ (Q.head hQne).1 ≠ (Q.getLast hQne).1 ∧
          (u = (Q.head hQne).1 ∨ u = (Q.getLast hQne).1))) := by
  classical
  intro H EJ δ
  have hs3 : 3 ≤ s := by omega
  have hs4 : 4 ≤ s := by omega
  obtain ⟨hHle, hVQcard, hHsub, hHdeg2, hHcut, hHpar⟩ :=
    listGraph_props (baseGraph π nxt s hs3) Q isCycle hQne hQnd hQch hCyc
  let VQ := Q.toFinset
  let ep : Finset (Pair m × BV s) := if isCycle then ∅ else {Q.head hQne, Q.getLast hQne}
  let Z0 : Finset (Pair m) := ep.image Prod.fst
  let Visited : Finset (Pair m) := VQ.image Prod.fst
  let Vu (u : Pair m) : Finset (BV s) := Finset.univ.filter (fun v => (u, v) ∈ VQ)
  let Z : Finset (Pair m) := (Visited \ Z0).filter (fun u => (Vu u).card ≤ WVal s - (s - 2))
  let Y : Finset (Pair m) := Z0 ∪ Z
  have hZ0_le : Z0.card ≤ 2 * δ := by
    dsimp only [Z0, ep, δ]
    cases isCycle
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact Finset.card_image_le.trans Finset.card_le_two
    · simp
  have hY_le : Y.card ≤ Z.card + 2 * δ := by
    calc Y.card ≤ Z0.card + Z.card := Finset.card_union_le _ _
    _ ≤ 2 * δ + Z.card := Nat.add_le_add_right hZ0_le _
    _ = Z.card + 2 * δ := Nat.add_comm _ _
  have hout_all : ∀ u : Pair m, ∃ w ∈ VQ, w.1 ≠ u := by
    intro u
    rcases hEJne with ⟨e0, he0⟩
    have hadj0 := (Finset.mem_filter.mp he0).2
    have hmem := hHsub _ _ hadj0
    by_cases h1 : src e0 = u
    · exact ⟨headV π nxt s hs3 e0, hmem.2, fun h => hno1 e0 (h1.trans h.symm)⟩
    · exact ⟨tailV s hs3 e0, hmem.1, h1⟩
  have hVQ_sum : Q.length = ∑ u ∈ Visited, (Vu u).card := by
    rw [← hVQcard]
    have h1 : VQ.card = ∑ u ∈ Visited, (VQ.filter (fun x => x.1 = u)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      have : VQ.filter (fun x => x.1 ∈ Visited) = VQ :=
        Finset.filter_true_of_mem (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rw [this]
    rw [h1]
    apply Finset.sum_congr rfl; intro u _
    refine Finset.card_bij (fun x _ => x.2)
      (fun x hx => by
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hx'.2]; exact hx'.1⟩)
      (fun x₁ h₁ x₂ h₂ heq => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)
      (fun v hv => ⟨(u, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩, rfl⟩)
  have hrig : ∀ u ∈ Visited \ Y,
      ∃ act : Bool → Bool,
        (act false = true ∨ act true = true) ∧
        (Vu u).card + (if act false then 1 else 0) + (if act true then 1 else 0) ≤ WVal s ∧
        (∀ (b : Bool) (e : EdgeId m),
          (src e = u ∧ srcSide e = b) ∨ (dst π e = u ∧ dstSide π e = b) →
          (e ∈ EJ ↔ act b = true)) := by
    intro u hu
    have huV : u ∈ Visited := (Finset.mem_sdiff.mp hu).1
    have huY : u ∉ Y := (Finset.mem_sdiff.mp hu).2
    have huZ0 : u ∉ Z0 := fun h => huY (Finset.mem_union_left _ h)
    have huZ : u ∉ Z := fun h => huY (Finset.mem_union_right _ h)
    have hno_ep : ∀ v : BV s, (u, v) ∉ ep := fun v hv =>
      huZ0 (Finset.mem_image.mpr ⟨(u, v), hv, rfl⟩)
    have hnear : WVal s - (s - 2) < (Vu u).card := by
      by_contra hle; push Not at hle
      exact huZ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huV, huZ0⟩, hle⟩)
    obtain ⟨act, hne, hcard, hiff⟩ :=
      block_rigidity hs4 π nxt hnxt hno1 H hHle VQ ep hHsub hHdeg2 hHcut u hno_ep (hout_all u) hnear
    exact ⟨act, hne, hcard, fun b e hinc => by simpa [EJ] using hiff b e hinc⟩
  let actU (u : Pair m) : Bool → Bool :=
    if h : u ∈ Visited \ Y then Classical.choose (hrig u h) else fun _ => false
  have hactU_spec : ∀ u, (hu : u ∈ Visited \ Y) →
      (actU u false = true ∨ actU u true = true) ∧
      (Vu u).card + (if actU u false then 1 else 0) + (if actU u true then 1 else 0) ≤ WVal s ∧
      (∀ (b : Bool) (e : EdgeId m),
        (src e = u ∧ srcSide e = b) ∨ (dst π e = u ∧ dstSide π e = b) →
        (e ∈ EJ ↔ actU u b = true)) := by
    intro u hu
    have h := Classical.choose_spec (hrig u hu)
    simp only [actU, hu, ↓reduceDIte]
    exact h
  have hactU_all : ∀ (u : Pair m), u ∉ Y → ∀ (b : Bool) (e : EdgeId m),
      (src e = u ∧ srcSide e = b) ∨ (dst π e = u ∧ dstSide π e = b) →
      (e ∈ EJ ↔ actU u b = true) := by
    intro u huY b e hinc
    by_cases huV : u ∈ Visited
    · exact (hactU_spec u (Finset.mem_sdiff.mpr ⟨huV, huY⟩)).2.2 b e hinc
    · have hact_f : actU u b = false := by simp [actU, huV]
      rw [hact_f]; simp only [Bool.false_eq_true, iff_false]
      intro heJ
      have hadj := (Finset.mem_filter.mp heJ).2
      have hmem := hHsub _ _ hadj
      rcases hinc with ⟨hsrc, _⟩ | ⟨hdst, _⟩
      · exact huV (Finset.mem_image.mpr ⟨tailV s hs3 e, hmem.1, hsrc⟩)
      · exact huV (Finset.mem_image.mpr ⟨headV π nxt s hs3 e, hmem.2, hdst⟩)
  let Yi (i : Fin m) : Finset (Other m i) :=
    Finset.univ.filter (fun j : Other m i => mkPair i j.1 j.2.symm ∈ Y)
  let Ci (i : Fin m) : Finset (Other m i) := Classical.choose (small_components_le π hexp i (Yi i))
  have hCi_spec : ∀ i : Fin m,
      Ci i ⊆ Finset.univ \ Yi i ∧
      ((Finset.univ \ Yi i) \ Ci i).card ≤ 16 * (Yi i).card ∧
      (∀ a ∈ Ci i, ∀ b ∈ Ci i, Relation.ReflTransGen (adjInAi π i (Yi i)) a b) ∧
      (∀ a ∈ Ci i, ∀ b ∈ Finset.univ \ Yi i, adjInAi π i (Yi i) a b → b ∈ Ci i) :=
    fun i => Classical.choose_spec (small_components_le π hexp i (Yi i))
  let activeIn (i : Fin m) (j : Other m i) : Bool :=
    let u := mkPair i j.1 j.2.symm
    actU u (decide (i = u.1.2))
  have hactiveIn_edge : ∀ (i : Fin m) (j : Other m i) (hj : j ∉ Yi i) (e : EdgeId m),
      e.1 = i → (src e = mkPair i j.1 j.2.symm ∨ dst π e = mkPair i j.1 j.2.symm) →
      (e ∈ EJ ↔ activeIn i j = true) := by
    intro i j hj e hei hinc
    let u := mkPair i j.1 j.2.symm
    have huY : u ∉ Y := by simpa [Yi, u] using hj
    have hb_eq : sideIdx u (decide (i = u.1.2)) = i := by
      have hmem := mem_mkPair_left i j.1 j.2.symm
      change u.1.1 = i ∨ u.1.2 = i at hmem
      by_cases h2 : i = u.1.2
      · simp [sideIdx, h2]
      · simp only [h2, decide_false, sideIdx, Bool.false_eq_true, ↓reduceIte]
        exact hmem.resolve_right (Ne.symm h2)
    rcases hinc with hsrc | hdst
    · change src e = u at hsrc
      have hside : srcSide e = decide (i = u.1.2) := by
        apply sideIdx_inj u
        have h1 : sideIdx u (srcSide e) = i := by rw [← hsrc, sideIdx_srcSide, hei]
        exact h1.trans hb_eq.symm
      exact hactU_all u huY _ e (Or.inl ⟨hsrc, hside⟩)
    · change dst π e = u at hdst
      have hside : dstSide π e = decide (i = u.1.2) := by
        apply sideIdx_inj u
        have h1 : sideIdx u (dstSide π e) = i := by rw [← hdst, sideIdx_dstSide, hei]
        exact h1.trans hb_eq.symm
      exact hactU_all u huY _ e (Or.inr ⟨hdst, hside⟩)
  have hactiveIn_const : ∀ (i : Fin m) (a b : Other m i), a ∈ Ci i → b ∈ Ci i →
      activeIn i a = activeIn i b := by
    intro i a b ha hb
    have hR := (hCi_spec i).2.2.1 a ha b hb
    clear ha hb
    induction hR with
    | refl => rfl
    | @tail x y _ hxy ih =>
      rw [ih]
      rcases hxy with ⟨hxY, hyY, ℓ, h | h⟩
      · let e : EdgeId m := ⟨i, (x, ℓ)⟩
        have hsrc : src e = mkPair i x.1 x.2.symm := rfl
        have hdst : dst π e = mkPair i y.1 y.2.symm := by
          unfold dst; simp [e, h]
        have h1 := hactiveIn_edge i x hxY e rfl (Or.inl hsrc)
        have h2 := hactiveIn_edge i y hyY e rfl (Or.inr hdst)
        by_cases he : e ∈ EJ
        · exact (h1.mp he).trans (h2.mp he).symm
        · exact (Bool.eq_false_iff.mpr (fun hx => he (h1.mpr hx))).trans
            (Bool.eq_false_iff.mpr (fun hy => he (h2.mpr hy))).symm
      · let e : EdgeId m := ⟨i, (y, ℓ)⟩
        have hsrc : src e = mkPair i y.1 y.2.symm := rfl
        have hdst : dst π e = mkPair i x.1 x.2.symm := by
          unfold dst; simp [e, h]
        have h1 := hactiveIn_edge i y hyY e rfl (Or.inl hsrc)
        have h2 := hactiveIn_edge i x hxY e rfl (Or.inr hdst)
        by_cases he : e ∈ EJ
        · exact (h2.mp he).trans (h1.mp he).symm
        · exact (Bool.eq_false_iff.mpr (fun hx => he (h2.mpr hx))).trans
            (Bool.eq_false_iff.mpr (fun hy => he (h1.mpr hy))).symm
  let X : Finset (Fin m) := Finset.univ.filter (fun i => ∀ j ∈ Ci i, activeIn i j = false)
  have hactiveIn_iff_X : ∀ (i : Fin m) (j : Other m i), j ∈ Ci i →
      (activeIn i j = true ↔ i ∉ X) := by
    intro i j hj
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ht hall; have := hall j hj; rw [ht] at this; cases this
    · intro hnot; push Not at hnot
      rcases hnot with ⟨j', hj', hne⟩
      have htrue : activeIn i j' = true := Bool.eq_true_of_not_eq_false hne
      rw [hactiveIn_const i j j' hj hj']; exact htrue
  let Y' : Finset (Pair m) :=
    Y ∪ (Finset.univ : Finset (Fin m)).biUnion
      (fun i => ((Finset.univ \ Yi i) \ Ci i).image (fun j => mkPair i j.1 j.2.symm))
  have hsum_Yi : ∑ i : Fin m, (Yi i).card = 2 * Y.card := sum_card_Yi_eq_two_mul Y
  have hY'_le : Y'.card ≤ 33 * Y.card := by
    calc Y'.card ≤ Y.card + ((Finset.univ : Finset (Fin m)).biUnion
            (fun i => ((Finset.univ \ Yi i) \ Ci i).image (fun j => mkPair i j.1 j.2.symm))).card :=
          Finset.card_union_le _ _
      _ ≤ Y.card + ∑ i : Fin m, (((Finset.univ \ Yi i) \ Ci i).image (fun j => mkPair i j.1 j.2.symm)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ Y.card + ∑ i : Fin m, ((Finset.univ \ Yi i) \ Ci i).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Finset.card_image_le) _
      _ ≤ Y.card + ∑ i : Fin m, (16 * (Yi i).card) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ => (hCi_spec i).2.1) _
      _ = Y.card + 16 * (∑ i : Fin m, (Yi i).card) := by rw [Finset.mul_sum]
      _ = 33 * Y.card := by rw [hsum_Yi]; ring
  have hnotY'_in_Ci : ∀ (u : Pair m), u ∉ Y' → ∀ (i : Fin m) (j : Other m i),
      mkPair i j.1 j.2.symm = u → j ∈ Ci i := by
    intro u huY' i j hmk
    have huY : u ∉ Y := fun h => huY' (Finset.mem_union_left _ h)
    have hj_not_Yi : j ∉ Yi i := by simpa [Yi, hmk] using huY
    have hj_in_S : j ∈ Finset.univ \ Yi i := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not_Yi⟩
    by_contra hjC
    apply huY'
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj_in_S, hjC⟩, hmk⟩⟩
  let E_notX : Finset (EdgeId m) := Finset.univ.filter (fun e : EdgeId m => e.1 ∉ X)
  let EFX : Finset (EdgeId m) := symmDiff EJ E_notX
  let VFX : Finset (Pair m) := Finset.univ.filter (fun u : Pair m => ∃ e ∈ EFX, src e = u ∨ dst π e = u)
  let X2 : Finset (Pair m) := Finset.univ.filter (fun u : Pair m => u.1.1 ∈ X ∧ u.1.2 ∈ X)
  have hEFX_src : ∀ e ∈ EFX, src e ∈ Y' := by
    intro e he
    by_contra hnot
    have hjC : e.2.1 ∈ Ci e.1 := hnotY'_in_Ci (src e) hnot e.1 e.2.1 rfl
    have hjnotY : e.2.1 ∉ Yi e.1 := (Finset.mem_sdiff.mp ((hCi_spec e.1).1 hjC)).2
    have hiff1 : e ∈ EJ ↔ activeIn e.1 e.2.1 = true := hactiveIn_edge e.1 e.2.1 hjnotY e rfl (Or.inl rfl)
    have hiff2 : activeIn e.1 e.2.1 = true ↔ e ∈ E_notX := by
      simpa [E_notX] using hactiveIn_iff_X e.1 e.2.1 hjC
    rw [Finset.mem_symmDiff] at he
    tauto
  have hEFX_le : EFX.card ≤ 32 * Y'.card := by
    have hsub : EFX ⊆ Y'.biUnion (fun u => Finset.univ.filter (fun e : EdgeId m => src e = u)) := by
      intro e he
      exact Finset.mem_biUnion.mpr ⟨src e, hEFX_src e he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc EFX.card ≤ (Y'.biUnion (fun u => Finset.univ.filter (fun e : EdgeId m => src e = u))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Y', (Finset.univ.filter (fun e : EdgeId m => src e = u)).card := Finset.card_biUnion_le
      _ = 32 * Y'.card := by simp_rw [card_edges_with_src]; simp [mul_comm]
  have hVisX2_sub : Visited ∩ X2 ⊆ VFX ∩ X2 := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huV, huX2⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, huX2⟩
    obtain ⟨e, heJ_adj, hinc⟩ := exists_block_exit_edge hs3 π nxt Q isCycle hQne hQnd hHle u huV (hout_all u)
    have heJ : e ∈ EJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heJ_adj⟩
    have he_not_EnotX : e ∉ E_notX := by
      simp only [E_notX, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have huX := (Finset.mem_filter.mp huX2).2
      rcases hinc with hsrc | hdst
      · have := mem_mkPair_left e.1 e.2.1.1 e.2.1.2.symm
        change (src e).1.1 = e.1 ∨ (src e).1.2 = e.1 at this
        rw [hsrc] at this; rcases this with h | h <;> rw [← h]
        · exact huX.1
        · exact huX.2
      · have := mem_mkPair_left e.1 (π e.1 e.2).1.1 (π e.1 e.2).1.2.symm
        change (dst π e).1.1 = e.1 ∨ (dst π e).1.2 = e.1 at this
        rw [hdst] at this; rcases this with h | h <;> rw [← h]
        · exact huX.1
        · exact huX.2
    exact ⟨e, Finset.mem_symmDiff.mpr (Or.inl ⟨heJ, he_not_EnotX⟩), hinc⟩
  let f (u : Pair m) : ℕ := WVal s - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0))
  have hpointwise : ∀ u ∈ Visited,
      (Vu u).card + (if u ∈ Z then s - 4 else 0) ≤ f u + (if u ∈ Y' then 2 else 0) := by
    intro u huV
    have hVu_le : (Vu u).card ≤ WVal s := by
      rw [← card_BV s]; exact Finset.card_le_univ _
    have hf_ge : WVal s - 2 ≤ f u := by
      dsimp only [f]; split_ifs <;> omega
    by_cases huZ : u ∈ Z
    · have huY' : u ∈ Y' := Finset.mem_union_left _ (Finset.mem_union_right _ huZ)
      have hVuZ : (Vu u).card ≤ WVal s - (s - 2) := (Finset.mem_filter.mp huZ).2
      simp only [huZ, huY', ↓reduceIte]
      have hWbig : s ≤ WVal s := by unfold WVal; omega
      omega
    · by_cases huY' : u ∈ Y'
      · simp only [huZ, huY', ↓reduceIte, add_zero]
        have hWbig : 2 ≤ WVal s := by unfold WVal; omega
        omega
      · simp only [huZ, huY', ↓reduceIte, add_zero]
        have huY : u ∉ Y := fun h => huY' (Finset.mem_union_left _ h)
        have hspec := hactU_spec u (Finset.mem_sdiff.mpr ⟨huV, huY⟩)
        have hact_f : actU u false = true ↔ u.1.1 ∉ X := by
          have hjC : (⟨u.1.2, (ne_of_lt u.2).symm⟩ : Other m u.1.1) ∈ Ci u.1.1 :=
            hnotY'_in_Ci u huY' u.1.1 ⟨u.1.2, (ne_of_lt u.2).symm⟩ (by unfold mkPair; simp [u.2])
          have hact_eq : activeIn u.1.1 ⟨u.1.2, (ne_of_lt u.2).symm⟩ = actU u false := by
            have hmk : mkPair u.1.1 u.1.2 (ne_of_lt u.2) = u := by unfold mkPair; simp [u.2]
            simp only [activeIn, hmk, show decide (u.1.1 = u.1.2) = false from decide_eq_false (ne_of_lt u.2)]
          rw [← hact_eq]; exact hactiveIn_iff_X u.1.1 _ hjC
        have hact_t : actU u true = true ↔ u.1.2 ∉ X := by
          have hjC : (⟨u.1.1, ne_of_lt u.2⟩ : Other m u.1.2) ∈ Ci u.1.2 :=
            hnotY'_in_Ci u huY' u.1.2 ⟨u.1.1, ne_of_lt u.2⟩ (by unfold mkPair; simp [not_lt.mpr (le_of_lt u.2)])
          have hact_eq : activeIn u.1.2 ⟨u.1.1, ne_of_lt u.2⟩ = actU u true := by
            have hmk : mkPair u.1.2 u.1.1 (ne_of_lt u.2).symm = u := by
              unfold mkPair; simp [not_lt.mpr (le_of_lt u.2)]
            simp only [activeIn, hmk, decide_true]
          rw [← hact_eq]; exact hactiveIn_iff_X u.1.2 _ hjC
        have hcard := hspec.2.1
        dsimp only [f]
        by_cases h1 : u.1.1 ∉ X <;> by_cases h2 : u.1.2 ∉ X
        · have hf1 : actU u false = true := hact_f.mpr h1
          have ht1 : actU u true = true := hact_t.mpr h2
          simp [hf1, ht1, h1, h2] at hcard ⊢; omega
        · have hf1 : actU u false = true := hact_f.mpr h1
          have ht1 : actU u true = false := Bool.eq_false_iff.mpr (fun h => h2 (hact_t.mp h))
          simp [hf1, ht1, h1, h2] at hcard ⊢; omega
        · have hf1 : actU u false = false := Bool.eq_false_iff.mpr (fun h => h1 (hact_f.mp h))
          have ht1 : actU u true = true := hact_t.mpr h2
          simp [hf1, ht1, h1, h2] at hcard ⊢; omega
        · have hf1 : actU u false = false := Bool.eq_false_iff.mpr (fun h => h1 (hact_f.mp h))
          have ht1 : actU u true = false := Bool.eq_false_iff.mpr (fun h => h2 (hact_t.mp h))
          simp [hf1, ht1, h1, h2] at hcard ⊢; omega
  have hsum_main : Q.length + (s - 4) * Z.card ≤ (∑ u ∈ Visited, f u) + 2 * Y'.card := by
    have h1 := Finset.sum_le_sum hpointwise
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hVQ_sum] at h1
    have hZ_sub : Z ⊆ Visited := fun u hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have hZ_sum : ∑ u ∈ Visited, (if u ∈ Z then s - 4 else 0) = (s - 4) * Z.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 2; ext u; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hZ_sub h, h⟩⟩
    have hY'_sum : ∑ u ∈ Visited, (if u ∈ Y' then 2 else 0) ≤ 2 * Y'.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left 2 (Finset.card_le_card (fun u hu => (Finset.mem_filter.mp hu).2))
    omega
  let A_notX2 := (Finset.univ : Finset (Pair m)).filter (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X)
  have hVis_f_le : ∑ u ∈ Visited, f u ≤ (∑ u ∈ A_notX2, f u) + WVal s * (VFX ∩ X2).card := by
    have hsplit : ∑ u ∈ Visited, f u =
        (∑ u ∈ Visited.filter (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X), f u) +
        (∑ u ∈ Visited.filter (fun u => ¬ (u.1.1 ∉ X ∨ u.1.2 ∉ X)), f u) :=
      (Finset.sum_filter_add_sum_filter_not Visited _ f).symm
    rw [hsplit]
    apply Nat.add_le_add
    · apply Finset.sum_le_sum_of_subset
      intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · have heq : Visited.filter (fun u => ¬ (u.1.1 ∉ X ∨ u.1.2 ∉ X)) = Visited ∩ X2 := by
        ext u; simp only [X2, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]; tauto
      rw [heq]
      have hf_on_X2 : ∀ u ∈ Visited ∩ X2, f u = WVal s := by
        intro u hu
        have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        simp [f, h.1, h.2]
      rw [Finset.sum_congr rfl hf_on_X2, Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card hVisX2_sub)
  refine ⟨X, ?_, ?_⟩
  · have hW_le : WVal s ≤ 100 * (s - 70) := by unfold WVal; omega
    have hs_le_W : s - 4 ≤ WVal s := by unfold WVal; omega
    have hEFX_Y : EFX.card ≤ 1056 * Y.card := by omega
    have hstep1 : Q.length + (s - 70) * Y.card ≤
        (∑ u ∈ A_notX2, f u) + WVal s * (VFX ∩ X2).card + 2 * δ * WVal s := by
      have hs_sub : (s - 70) + 66 = s - 4 := by omega
      have h66 : 2 * Y'.card ≤ 66 * Y.card := by omega
      have hsplitY : (s - 70) * Y.card + 66 * Y.card = (s - 4) * Y.card := by
        rw [← Nat.add_mul, hs_sub]
      have hmulY : (s - 4) * Y.card ≤ (s - 4) * Z.card + 2 * δ * (s - 4) := by
        calc (s - 4) * Y.card ≤ (s - 4) * (Z.card + 2 * δ) := Nat.mul_le_mul_left _ hY_le
          _ = (s - 4) * Z.card + 2 * δ * (s - 4) := by ring
      have h2d : 2 * δ * (s - 4) ≤ 2 * δ * WVal s := Nat.mul_le_mul_left _ hs_le_W
      omega
    have hmul_W : WVal s * EFX.card ≤ 105600 * (s - 70) * Y.card := by
      calc WVal s * EFX.card ≤ WVal s * (1056 * Y.card) := Nat.mul_le_mul_left _ hEFX_Y
        _ = 1056 * WVal s * Y.card := by ring
        _ ≤ 1056 * (100 * (s - 70)) * Y.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW_le)
        _ = 105600 * (s - 70) * Y.card := by ring
    have h105600 : 105600 * (Q.length + (s - 70) * Y.card) ≤
        105600 * ((∑ u ∈ A_notX2, f u) + WVal s * (VFX ∩ X2).card + 2 * δ * WVal s) :=
      Nat.mul_le_mul_left 105600 hstep1
    have hrew1 : 105600 * (Q.length + (s - 70) * Y.card) =
        105600 * Q.length + 105600 * (s - 70) * Y.card := by ring
    have hrew2 : 105600 * ((∑ u ∈ A_notX2, f u) + WVal s * (VFX ∩ X2).card + 2 * δ * WVal s) =
        105600 * (∑ u ∈ A_notX2, f u) + 105600 * WVal s * (VFX ∩ X2).card + 211200 * δ * WVal s := by ring
    rw [hrew1, hrew2] at h105600
    change 105600 * Q.length + WVal s * EFX.card ≤
      105600 * (∑ u ∈ A_notX2, f u) + 105600 * WVal s * (VFX ∩ X2).card + 211200 * δ * WVal s
    omega
  · intro u
    rw [degE_symmDiff_parity]
    have hev := degE_notX_even π hno1 X u
    simp only [hev, iff_true]
    rw [degE_EJ_eq_cut hs3 π nxt hnxt hno1 H hHle u, hHpar]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hc, fun h => h2 (h ▸ h1), Or.inl h1.symm⟩
      · exact ⟨hc, fun h => h1 (h.symm ▸ h2), Or.inr h2.symm⟩
    · rintro ⟨hc, hne, rfl | rfl⟩
      · exact ⟨hc, Or.inl ⟨rfl, hne.symm⟩⟩
      · exact ⟨hc, Or.inr ⟨hne, rfl⟩⟩
lemma nb_walk_X2_bound {m D k : ℕ} (hk : 1 ≤ k) (hD : 10 ≤ D)
    (π : Config m) (hnoCyc : ¬ HasShortCycle π (D * k)) (hsp : HasSparsity π D k)
    (X : Finset (Fin m))
    (w : Fin (D * k) → DirEdge m)
    (hchain : ∀ (j : ℕ) (h : j + 1 < D * k),
      endV π (w ⟨j, by omega⟩) = startV π (w ⟨j + 1, h⟩))
    (hnb : ∀ (j : ℕ) (h : j + 1 < D * k),
      (w ⟨j, by omega⟩).1 ≠ (w ⟨j + 1, h⟩).1) :
    (Finset.univ.filter (fun j : Fin (D * k) =>
      (startV π (w j)).1.1 ∈ X ∧ (startV π (w j)).1.2 ∈ X)).card ≤ X.card + 6 * k := by
  classical
  have hDk_pos : 0 < D * k := by nlinarith
  have hdistinct : Function.Injective (fun j : Fin (D * k) => (w j).1) := by
    by_contra hnot
    unfold Function.Injective at hnot
    push Not at hnot
    have hex_d : ∃ d : ℕ, 1 ≤ d ∧ ∃ (a : ℕ) (h : a + d < D * k),
        (w ⟨a, by omega⟩).1 = (w ⟨a + d, h⟩).1 := by
      rcases hnot with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · exact ⟨b.val - a.val, by omega, a.val, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hlt)] using hab⟩
      · exact ⟨a.val - b.val, by omega, b.val, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hlt)] using hab.symm⟩
    set d := Nat.find hex_d with hd_def
    have hspec := Nat.find_spec hex_d
    rw [← hd_def] at hspec
    rcases hspec with ⟨hd1, a, had, heq⟩
    have hd2 : 2 ≤ d := by
      by_contra hlt; have hd_eq : d = 1 := by omega
      exact hnb a (by omega) (by simpa [hd_eq] using heq)
    have hmin_distinct : ∀ (i j : ℕ) (hi : i < D * k) (hj : j < D * k),
        i < j → j - i < d → (w ⟨i, hi⟩).1 ≠ (w ⟨j, hj⟩).1 := by
      intro i j hi hj hij hlt heq'
      exact Nat.find_min hex_d hlt ⟨by omega, i, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hij)] using heq'⟩
    by_cases hdir : (w ⟨a, by omega⟩).2 = (w ⟨a + d, had⟩).2
    ·
      have hsame_s : startV π (w ⟨a, by omega⟩) = startV π (w ⟨a + d, had⟩) := by
        simp only [startV, heq, hdir]
      apply hnoCyc
      refine ⟨d, by omega, by omega, fun r => w ⟨a + r.val, by omega⟩, ?_, ?_⟩
      · intro r₁ r₂ hr
        by_contra hne_r
        rcases lt_or_gt_of_ne (fun h => hne_r (Fin.ext h)) with hlt | hlt
        · exact hmin_distinct (a + r₁.val) (a + r₂.val) (by omega) (by omega) (by omega) (by omega) hr
        · exact hmin_distinct (a + r₂.val) (a + r₁.val) (by omega) (by omega) (by omega) (by omega) hr.symm
      · intro r
        by_cases hrl : r.val + 1 < d
        · have hmod : (r.val + 1) % d = r.val + 1 := Nat.mod_eq_of_lt hrl
          simpa [hmod, Nat.add_assoc] using hchain (a + r.val) (by omega)
        · have hr_eq : r.val + 1 = d := by omega
          have hmod : (r.val + 1) % d = 0 := by rw [hr_eq, Nat.mod_self]
          simp only [hmod, add_zero]
          have h1 := hchain (a + r.val) (by omega)
          have h2 : a + r.val + 1 = a + d := by omega
          rw [show (⟨a + r.val + 1, _⟩ : Fin (D * k)) = ⟨a + d, had⟩ from Fin.ext h2] at h1
          exact h1.trans hsame_s.symm
    ·
      have hsame_es : endV π (w ⟨a, by omega⟩) = startV π (w ⟨a + d, had⟩) := by
        rcases h1 : (w ⟨a, by omega⟩).2 <;> rcases h2 : (w ⟨a + d, had⟩).2
        · exact (hdir (h1.trans h2.symm)).elim
        · simp [endV, startV, h1, h2, heq]
        · simp [endV, startV, h1, h2, heq]
        · exact (hdir (h1.trans h2.symm)).elim
      apply hnoCyc
      refine ⟨d - 1, by omega, by omega, fun r => w ⟨a + 1 + r.val, by omega⟩, ?_, ?_⟩
      · intro r₁ r₂ hr
        by_contra hne_r
        rcases lt_or_gt_of_ne (fun h => hne_r (Fin.ext h)) with hlt | hlt
        · exact hmin_distinct (a + 1 + r₁.val) (a + 1 + r₂.val) (by omega) (by omega) (by omega) (by omega) hr
        · exact hmin_distinct (a + 1 + r₂.val) (a + 1 + r₁.val) (by omega) (by omega) (by omega) (by omega) hr.symm
      · intro r
        by_cases hrl : r.val + 1 < d - 1
        · have hmod : (r.val + 1) % (d - 1) = r.val + 1 := Nat.mod_eq_of_lt hrl
          simpa [hmod, Nat.add_assoc] using hchain (a + 1 + r.val) (by omega)
        · have hr_eq : r.val + 1 = d - 1 := by omega
          have hmod : (r.val + 1) % (d - 1) = 0 := by rw [hr_eq, Nat.mod_self]
          simp only [hmod, add_zero]
          have h1 := hchain (a + 1 + r.val) (by omega)
          have h2 : a + 1 + r.val + 1 = a + d := by omega
          rw [show (⟨a + 1 + r.val + 1, _⟩ : Fin (D * k)) = ⟨a + d, had⟩ from Fin.ext h2] at h1
          exact h1.trans (hsame_es.symm.trans (hchain a (by omega)))
  let uSeq (r : ℕ) (hr : r ≤ D * k) : Pair m :=
    if h : r < D * k then startV π (w ⟨r, h⟩) else endV π (w ⟨D * k - 1, by omega⟩)
  let Xw : Finset (Fin m) :=
    (Finset.range (D * k + 1)).biUnion (fun r =>
      if h : r ≤ D * k then {(uSeq r h).1.1, (uSeq r h).1.2} else ∅)
  have hXw_gt : (D - 5) * k < Xw.card := by
    by_contra hle; push Not at hle
    have hsp_lt := hsp Xw hle
    have hsub : Finset.univ.image (fun j : Fin (D * k) => (w j).1) ⊆
        Finset.univ.filter (fun e : EdgeId m => e.1 ∈ Xw ∧ e.2.1.1 ∈ Xw ∧ (π e.1 e.2).1.1 ∈ Xw) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      have hmem_pair : ∀ (r : ℕ) (hr : r ≤ D * k), (uSeq r hr).1.1 ∈ Xw ∧ (uSeq r hr).1.2 ∈ Xw := by
        intro r hr
        have hr_in : r ∈ Finset.range (D * k + 1) := Finset.mem_range.mpr (by omega)
        exact ⟨Finset.mem_biUnion.mpr ⟨r, hr_in, by simp [hr]⟩, Finset.mem_biUnion.mpr ⟨r, hr_in, by simp [hr]⟩⟩
      have hs_in : (startV π (w j)).1.1 ∈ Xw ∧ (startV π (w j)).1.2 ∈ Xw := by
        simpa [uSeq, j.isLt] using hmem_pair j.val (le_of_lt j.isLt)
      have he_in : (endV π (w j)).1.1 ∈ Xw ∧ (endV π (w j)).1.2 ∈ Xw := by
        by_cases hj1 : j.val + 1 < D * k
        · have hstep := hchain j.val hj1
          have := hmem_pair (j.val + 1) (le_of_lt hj1)
          simpa [uSeq, hj1, ← hstep] using this
        · have hjeq : j = ⟨D * k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have := hmem_pair (D * k) le_rfl
          simpa [uSeq, hjeq] using this
      have hsrc_in : (src (w j).1).1.1 ∈ Xw ∧ (src (w j).1).1.2 ∈ Xw := by
        cases hb : (w j).2 <;> simp [startV, endV, hb] at hs_in he_in <;> assumption
      have hdst_in : (dst π (w j).1).1.1 ∈ Xw ∧ (dst π (w j).1).1.2 ∈ Xw := by
        cases hb : (w j).2 <;> simp [startV, endV, hb] at hs_in he_in <;> assumption
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rcases mem_mkPair_left (w j).1.1 (w j).1.2.1.1 (w j).1.2.1.2.symm with h | h
        · exact h ▸ hsrc_in.1
        · exact h ▸ hsrc_in.2
      · rcases mem_mkPair_right (w j).1.1 (w j).1.2.1.1 (w j).1.2.1.2.symm with h | h
        · exact h ▸ hsrc_in.1
        · exact h ▸ hsrc_in.2
      · rcases mem_mkPair_right (w j).1.1 (π (w j).1.1 (w j).1.2).1.1 (π (w j).1.1 (w j).1.2).1.2.symm with h | h
        · exact h ▸ hdst_in.1
        · exact h ▸ hdst_in.2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hdistinct, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let S (r : ℕ) : Finset (Fin m) :=
    X ∪ (Finset.range (r + 1)).biUnion (fun t =>
      if h : t ≤ D * k then {(uSeq t h).1.1, (uSeq t h).1.2} else ∅)
  have hS_step : ∀ (r : ℕ) (hr : r ≤ D * k),
      (S r).card ≤ X.card + 1 +
        ((Finset.range (r + 1)).filter (fun t =>
          ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X))).card := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hS0 : S 0 = X ∪ {(uSeq 0 hr).1.1, (uSeq 0 hr).1.2} := by simp [S, hr]
      rw [hS0]
      by_cases h0 : (uSeq 0 hr).1.1 ∈ X ∧ (uSeq 0 hr).1.2 ∈ X
      · have hsub : X ∪ {(uSeq 0 hr).1.1, (uSeq 0 hr).1.2} = X := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (hz | rfl | rfl); exact hz; exact h0.1; exact h0.2, fun hz => Or.inl hz⟩
        rw [hsub]; omega
      · have hcard_le : (X ∪ {(uSeq 0 hr).1.1, (uSeq 0 hr).1.2}).card ≤ X.card + 2 :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
        have h1 : ((Finset.range (0 + 1)).filter (fun t =>
            ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X))).card = 1 := by
          have : (Finset.range (0 + 1)).filter (fun t =>
              ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X)) = {0} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            exact ⟨fun h => by omega, fun h => ⟨by omega, h ▸ ⟨hr, h0⟩⟩⟩
          rw [this, Finset.card_singleton]
        omega
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      have hSsucc : S (r + 1) = S r ∪ {(uSeq (r + 1) hr).1.1, (uSeq (r + 1) hr).1.2} := by
        simp only [S, Finset.range_add_one, Finset.biUnion_insert, hr, ↓reduceDIte]
        ext z; simp only [Finset.mem_union]; tauto
      have hFsucc : ((Finset.range (r + 2)).filter (fun t =>
          ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X))).card =
          ((Finset.range (r + 1)).filter (fun t =>
            ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X))).card +
          (if ¬ ((uSeq (r + 1) hr).1.1 ∈ X ∧ (uSeq (r + 1) hr).1.2 ∈ X) then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hnotmem : r + 1 ∉ (Finset.range (r + 1)).filter (fun t =>
            ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X)) := by
          simp
        by_cases hnot : ¬ ((uSeq (r + 1) hr).1.1 ∈ X ∧ (uSeq (r + 1) hr).1.2 ∈ X)
        · rw [if_pos ⟨hr, hnot⟩, if_pos hnot, Finset.card_insert_of_notMem hnotmem]
        · rw [if_neg (fun ⟨_, h⟩ => hnot h), if_neg hnot, add_zero]
      rw [hSsucc, hFsucc]
      by_cases hnot : ¬ ((uSeq (r + 1) hr).1.1 ∈ X ∧ (uSeq (r + 1) hr).1.2 ∈ X)
      ·
        rw [if_pos hnot]
        have hshared : (uSeq (r + 1) hr).1.1 ∈ S r ∨ (uSeq (r + 1) hr).1.2 ∈ S r := by
          have hr_lt : r < D * k := by omega
          have hu_r : uSeq r (by omega) = startV π (w ⟨r, hr_lt⟩) := by simp [uSeq, hr_lt]
          have hu_r1 : uSeq (r + 1) hr = endV π (w ⟨r, hr_lt⟩) := by
            by_cases h1 : r + 1 < D * k
            · simp only [uSeq, h1, ↓reduceDIte]; exact (hchain r h1).symm
            · have hreq : r = D * k - 1 := by omega
              simp only [uSeq, h1, ↓reduceDIte]; congr 2; exact Fin.ext hreq.symm
          have hi_in_r : (w ⟨r, hr_lt⟩).1.1 = (uSeq r (by omega)).1.1 ∨
              (w ⟨r, hr_lt⟩).1.1 = (uSeq r (by omega)).1.2 := by
            rw [hu_r]; cases hb : (w ⟨r, hr_lt⟩).2 <;> simp only [startV, src, dst, hb, ↓reduceIte, Bool.false_eq_true]
            · exact (mem_mkPair_left _ _ _).imp Eq.symm Eq.symm
            · exact (mem_mkPair_left _ _ _).imp Eq.symm Eq.symm
          have hi_in_r1 : (w ⟨r, hr_lt⟩).1.1 = (uSeq (r + 1) hr).1.1 ∨
              (w ⟨r, hr_lt⟩).1.1 = (uSeq (r + 1) hr).1.2 := by
            rw [hu_r1]; cases hb : (w ⟨r, hr_lt⟩).2 <;> simp only [endV, src, dst, hb, ↓reduceIte, Bool.false_eq_true]
            · exact (mem_mkPair_left _ _ _).imp Eq.symm Eq.symm
            · exact (mem_mkPair_left _ _ _).imp Eq.symm Eq.symm
          have hi_in_Sr : (w ⟨r, hr_lt⟩).1.1 ∈ S r := by
            apply Finset.mem_union_right
            refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [show r ≤ D * k by omega, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
            exact hi_in_r
          rcases hi_in_r1 with h | h
          · exact Or.inl (h ▸ hi_in_Sr)
          · exact Or.inr (h ▸ hi_in_Sr)
        have hadd1 : (S r ∪ {(uSeq (r + 1) hr).1.1, (uSeq (r + 1) hr).1.2}).card ≤ (S r).card + 1 := by
          rcases hshared with h1 | h2
          · have hsub : S r ∪ {(uSeq (r + 1) hr).1.1, (uSeq (r + 1) hr).1.2} ⊆ insert (uSeq (r + 1) hr).1.2 (S r) := by
              intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with hz | rfl | rfl
              · exact Or.inr hz
              · exact Or.inr h1
              · exact Or.inl rfl
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          · have hsub : S r ∪ {(uSeq (r + 1) hr).1.1, (uSeq (r + 1) hr).1.2} ⊆ insert (uSeq (r + 1) hr).1.1 (S r) := by
              intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
              rcases hz with hz | rfl | rfl
              · exact Or.inr hz
              · exact Or.inl rfl
              · exact Or.inr h2
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      · rw [if_neg hnot, add_zero]
        push Not at hnot
        have hsub : S r ∪ {(uSeq (r + 1) hr).1.1, (uSeq (r + 1) hr).1.2} = S r := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (hz | rfl | rfl); exact hz; exact Finset.mem_union_left _ hnot.1; exact Finset.mem_union_left _ hnot.2,
            fun hz => Or.inl hz⟩
        rw [hsub]; exact hih
  have hSDk := hS_step (D * k) le_rfl
  have hXw_le_SDk : Xw.card ≤ (S (D * k)).card :=
    Finset.card_le_card (Finset.subset_union_right)
  have hcomp : (Finset.univ.filter (fun j : Fin (D * k) =>
      (startV π (w j)).1.1 ∈ X ∧ (startV π (w j)).1.2 ∈ X)).card +
      ((Finset.range (D * k + 1)).filter (fun t =>
        ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X))).card ≤ D * k + 1 := by
    let G_in := (Finset.range (D * k + 1)).filter (fun t =>
      ∃ ht : t < D * k, (startV π (w ⟨t, ht⟩)).1.1 ∈ X ∧ (startV π (w ⟨t, ht⟩)).1.2 ∈ X)
    let G_out := (Finset.range (D * k + 1)).filter (fun t =>
      ∃ ht : t ≤ D * k, ¬ ((uSeq t ht).1.1 ∈ X ∧ (uSeq t ht).1.2 ∈ X))
    have hdisj : Disjoint G_in G_out := by
      rw [Finset.disjoint_left]; intro t h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨ht, hin⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨ht', hout⟩
      exact hout (by simpa [uSeq, ht] using hin)
    have hbij : (Finset.univ.filter (fun j : Fin (D * k) =>
        (startV π (w j)).1.1 ∈ X ∧ (startV π (w j)).1.2 ∈ X)).card = G_in.card := by
      refine Finset.card_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j.isLt, (Finset.mem_filter.mp hj).2⟩⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun t ht => by
          rcases (Finset.mem_filter.mp ht).2 with ⟨hlt, hin⟩
          exact ⟨⟨t, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩, rfl⟩)
    rw [hbij, ← Finset.card_union_of_disjoint hdisj]
    calc (G_in ∪ G_out).card ≤ (Finset.range (D * k + 1)).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ = D * k + 1 := Finset.card_range _
  have hsub_Dk : (D - 5) * k + 5 * k = D * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 5 ≤ D)]
  omega
lemma extend_nb_walk {m : ℕ} (π : Config m) {N r : ℕ} (hr : r < N) (u_end : Pair m)
    (t : Fin r → DirEdge m)
    (ht_chain : ∀ (j : ℕ) (h : j + 1 < r), endV π (t ⟨j, by omega⟩) = startV π (t ⟨j + 1, h⟩))
    (ht_nb : ∀ (j : ℕ) (h : j + 1 < r), (t ⟨j, by omega⟩).1 ≠ (t ⟨j + 1, h⟩).1)
    (ht_end : ∀ h : 0 < r, endV π (t ⟨r - 1, by omega⟩) = u_end) :
    ∃ w : Fin N → DirEdge m,
      (∀ (j : ℕ) (h : j + 1 < N), endV π (w ⟨j, by omega⟩) = startV π (w ⟨j + 1, h⟩)) ∧
      (∀ (j : ℕ) (h : j + 1 < N), (w ⟨j, by omega⟩).1 ≠ (w ⟨j + 1, h⟩).1) ∧
      (∀ (j : ℕ) (hj : j < r), w ⟨j, by omega⟩ = t ⟨j, hj⟩) ∧
      startV π (w ⟨r, hr⟩) = u_end := by
  have hstep1 : ∀ (cur : Pair m) (forb : Option (EdgeId m)),
      ∃ de : DirEdge m, startV π de = cur ∧ (∀ e, forb = some e → de.1 ≠ e) := by
    intro cur forb
    let ℓ : Fin 16 := match forb with
      | none => 0
      | some e => if e.2.2 = 0 then 1 else 0
    let e' : EdgeId m := ⟨cur.1.1, (⟨cur.1.2, (ne_of_lt cur.2).symm⟩, ℓ)⟩
    refine ⟨(e', true), ?_, ?_⟩
    · simp only [startV, ↓reduceIte, src, e', mkPair, cur.2]; rfl
    · intro e hforb heq
      have hℓ : e'.2.2 = e.2.2 := congrArg (fun x : EdgeId m => x.2.2) heq
      dsimp only [e', ℓ] at hℓ; rw [hforb] at hℓ; dsimp only at hℓ
      split_ifs at hℓ with h0
      · rw [h0] at hℓ; exact absurd hℓ (by decide)
      · exact h0 hℓ.symm
  suffices h : ∀ (d : ℕ) (hd : 1 ≤ d),
      ∃ w : Fin (r + d) → DirEdge m,
        (∀ (j : ℕ) (h : j + 1 < r + d), endV π (w ⟨j, by omega⟩) = startV π (w ⟨j + 1, h⟩)) ∧
        (∀ (j : ℕ) (h : j + 1 < r + d), (w ⟨j, by omega⟩).1 ≠ (w ⟨j + 1, h⟩).1) ∧
        (∀ (j : ℕ) (hj : j < r), w ⟨j, by omega⟩ = t ⟨j, hj⟩) ∧
        startV π (w ⟨r, by omega⟩) = u_end by
    obtain ⟨w, h1, h2, h3, h4⟩ := h (N - r) (by omega)
    have heq : r + (N - r) = N := by omega
    let w' : Fin N → DirEdge m := fun j => w ⟨j.val, by omega⟩
    exact ⟨w', fun j hj => h1 j (by omega), fun j hj => h2 j (by omega), fun j hj => h3 j hj, h4⟩
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d' ih =>
    intro _
    by_cases hd0 : d' = 0
    · subst hd0
      let forb : Option (EdgeId m) := if h : 0 < r then some (t ⟨r - 1, by omega⟩).1 else none
      obtain ⟨de, hde_s, hde_ne⟩ := hstep1 u_end forb
      let w : Fin (r + 1) → DirEdge m := fun j => if hj : j.val < r then t ⟨j.val, hj⟩ else de
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · intro j hj
        dsimp only [w]
        by_cases h1 : j + 1 < r
        · rw [dif_pos (by omega), dif_pos h1]; exact ht_chain j h1
        · have hjr : j = r - 1 := by omega
          have hpos : 0 < r := by omega
          rw [dif_pos (by omega), dif_neg h1]
          have hfin : (⟨j, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hjr
          rw [hfin, ht_end hpos, hde_s]
      · intro j hj
        dsimp only [w]
        by_cases h1 : j + 1 < r
        · rw [dif_pos (by omega), dif_pos h1]; exact ht_nb j h1
        · have hjr : j = r - 1 := by omega
          have hpos : 0 < r := by omega
          rw [dif_pos (by omega), dif_neg h1]
          have hfin : (⟨j, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hjr
          rw [hfin]
          exact (hde_ne _ (by simp [forb, hpos])).symm
      · intro j hj; simp [w, hj]
      · simp [w, hde_s]
    · obtain ⟨w0, hw0_c, hw0_nb, hw0_t, hw0_r⟩ := ih (by omega)
      let prev := w0 ⟨r + d' - 1, by omega⟩
      obtain ⟨de, hde_s, hde_ne⟩ := hstep1 (endV π prev) (some prev.1)
      let w : Fin (r + (d' + 1)) → DirEdge m := fun j =>
        if hj : j.val < r + d' then w0 ⟨j.val, hj⟩ else de
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · intro j hj
        dsimp only [w]
        by_cases h1 : j + 1 < r + d'
        · rw [dif_pos (by omega), dif_pos h1]; exact hw0_c j h1
        · rw [dif_pos (by omega), dif_neg h1]
          have hfin : (⟨j, by omega⟩ : Fin (r + d')) = ⟨r + d' - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]; exact hde_s.symm
      · intro j hj
        dsimp only [w]
        by_cases h1 : j + 1 < r + d'
        · rw [dif_pos (by omega), dif_pos h1]; exact hw0_nb j h1
        · rw [dif_pos (by omega), dif_neg h1]
          have hfin : (⟨j, by omega⟩ : Fin (r + d')) = ⟨r + d' - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]; exact (hde_ne prev.1 rfl).symm
      · intro j hj; dsimp only [w]; rw [dif_pos (by omega)]; exact hw0_t j hj
      · dsimp only [w]; rw [dif_pos (by omega)]; exact hw0_r
noncomputable def extendTrail {m : ℕ} (π : Config m) (E : Finset (EdgeId m)) :
    ℕ → Pair m → Finset (EdgeId m) → List (DirEdge m)
  | 0, _, _ => []
  | fuel + 1, cur, used =>
    if h : ∃ de : DirEdge m, de.1 ∈ E ∧ de.1 ∉ used ∧ startV π de = cur then
      let de := Classical.choose h
      de :: extendTrail π E fuel (endV π de) (insert de.1 used)
    else []
lemma extendTrail_props {m : ℕ} (π : Config m) (E : Finset (EdgeId m)) :
    ∀ (fuel : ℕ) (cur : Pair m) (used : Finset (EdgeId m)),
      used ⊆ E → E.card - used.card ≤ fuel →
      let t := extendTrail π E fuel cur used
      (∀ de ∈ t, de.1 ∈ E ∧ de.1 ∉ used) ∧
      (t.map Prod.fst).Nodup ∧
      (∀ hne : t ≠ [], startV π (t.head hne) = cur) ∧
      t.IsChain (fun a b => endV π a = startV π b) ∧
      (∀ de : DirEdge m, de.1 ∈ E → de.1 ∉ used → de.1 ∉ t.map Prod.fst →
        startV π de ≠ (if h : t = [] then cur else endV π (t.getLast h))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur used hsub hle
    have heq : used = E := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst heq
    refine ⟨by simp [extendTrail], by simp [extendTrail], by simp [extendTrail], by simp [extendTrail], ?_⟩
    intro de h1 h2; exact (h2 h1).elim
  | succ f ih =>
    intro cur used hsub hle
    dsimp only [extendTrail]
    split_ifs with h
    · set de := Classical.choose h
      have hde : de.1 ∈ E ∧ de.1 ∉ used ∧ startV π de = cur := Classical.choose_spec h
      have hsub' : insert de.1 used ⊆ E := Finset.insert_subset hde.1 hsub
      have hle' : E.card - (insert de.1 used).card ≤ f := by
        rw [Finset.card_insert_of_notMem hde.2.1]
        have : used.card < E.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hde.2.1 (heq ▸ hde.1)⟩)
        omega
      obtain ⟨hmem, hnd, hhd, hch, hmax⟩ := ih (endV π de) (insert de.1 used) hsub' hle'
      set rest := extendTrail π E f (endV π de) (insert de.1 used)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hde.1, hde.2.1⟩
        · exact ⟨(hmem x hx).1, fun hu => (hmem x hx).2 (Finset.mem_insert_of_mem hu)⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun h1 => ?_, hnd⟩
        rcases List.mem_map.mp h1 with ⟨x, hx, heq⟩
        exact (hmem x hx).2 (heq ▸ Finset.mem_insert_self _ _)
      · intro _; exact hde.2.2
      · change (de :: rest).IsChain (fun a b => endV π a = startV π b)
        cases hrest : rest with
        | nil => exact List.isChain_singleton de
        | cons b bs =>
          rw [List.isChain_cons_cons]
          refine ⟨?_, hrest ▸ hch⟩
          have := hhd (by simp [hrest])
          simpa [hrest] using this.symm
      · intro de' h1 h2 h3
        change de'.1 ∉ (de :: rest).map Prod.fst at h3
        change startV π de' ≠ (if h : de :: rest = [] then cur else endV π ((de :: rest).getLast h))
        rw [dif_neg (List.cons_ne_nil de rest)]
        have hnot_ins : de'.1 ∉ insert de.1 used := by
          rw [Finset.mem_insert, not_or]
          exact ⟨fun heq => h3 (by simp [heq]), h2⟩
        have hnot_rest : de'.1 ∉ rest.map Prod.fst := fun h => h3 (List.mem_cons_of_mem _ h)
        cases hrest : rest with
        | nil =>
          have hspec := hmax de' h1 hnot_ins (by simp [hrest])
          simpa [hrest] using hspec
        | cons b bs =>
          have hspec := hmax de' h1 hnot_ins hnot_rest
          simpa [hrest] using hspec
    · refine ⟨by simp, by simp, by simp, by simp, ?_⟩
      intro de h1 h2 _ hst
      exact h ⟨de, h1, h2, hst⟩
lemma trail_degE_parity {m : ℕ} (π : Config m) (hno1 : ∀ e : EdgeId m, src e ≠ dst π e) :
    ∀ (t : List (DirEdge m)) (u₀ : Pair m),
      (t.map Prod.fst).Nodup →
      (∀ hne : t ≠ [], startV π (t.head hne) = u₀) →
      t.IsChain (fun a b => endV π a = startV π b) →
      let v₀ := if h : t = [] then u₀ else endV π (t.getLast h)
      let Et := (t.map Prod.fst).toFinset
      ∀ u : Pair m, Odd (degE π Et u) ↔ (u₀ ≠ v₀ ∧ (u = u₀ ∨ u = v₀)) := by
  intro t
  induction t with
  | nil =>
    intro u₀ _ _ _ v₀ Et u
    simp [v₀, Et, degE]
  | cons de rest ih =>
    intro u₀ hnd hhd hch
    have hde_s : startV π de = u₀ := hhd (List.cons_ne_nil de rest)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrest_hd : ∀ hne : rest ≠ [], startV π (rest.head hne) = endV π de := by
      intro hne
      cases rest with
      | nil => exact (hne rfl).elim
      | cons b bs => exact (List.isChain_cons_cons.mp hch).1.symm
    have hrest_ch : rest.IsChain (fun a b => endV π a = startV π b) := by
      cases rest with
      | nil => exact List.isChain_nil
      | cons b bs => exact (List.isChain_cons_cons.mp hch).2
    have hih := ih (endV π de) hnd.2 hrest_hd hrest_ch
    intro v₀ Et u
    have hv₀_eq : v₀ = (if h : rest = [] then endV π de else endV π (rest.getLast h)) := by
      cases rest with
      | nil => simp [v₀]
      | cons b bs => simp [v₀]
    have hEt_eq : Et = insert de.1 (rest.map Prod.fst).toFinset := by
      simp [Et]
    have hnotmem : de.1 ∉ (rest.map Prod.fst).toFinset := by
      simpa using hnd.1
    have hinc_iff : (src de.1 = u ∨ dst π de.1 = u) ↔ (u = u₀ ∨ u = endV π de) := by
      rw [← hde_s]
      cases hb : de.2 <;> simp only [startV, endV, hb, ↓reduceIte, Bool.false_eq_true] <;> tauto
    have hdeg_step : degE π Et u = degE π (rest.map Prod.fst).toFinset u +
        (if u = u₀ ∨ u = endV π de then 1 else 0) := by
      unfold degE
      rw [hEt_eq, Finset.filter_insert]
      by_cases hi : src de.1 = u ∨ dst π de.1 = u
      · rw [if_pos hi, if_pos (hinc_iff.mp hi), Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
      · rw [if_neg hi, if_neg (fun h => hi (hinc_iff.mpr h)), add_zero]
    have hne_se : u₀ ≠ endV π de := by
      rw [← hde_s]; cases hb : de.2 <;> simp only [startV, endV, hb, ↓reduceIte, Bool.false_eq_true]
      · exact (hno1 de.1).symm
      · exact hno1 de.1
    have hih_u := hih u
    rw [← hv₀_eq] at hih_u
    rw [hdeg_step]
    by_cases hu_inc : u = u₀ ∨ u = endV π de
    · rw [if_pos hu_inc]
      rw [Nat.odd_add_one, Nat.not_odd_iff_even]
      have : Even (degE π (rest.map Prod.fst).toFinset u) ↔ ¬ Odd (degE π (rest.map Prod.fst).toFinset u) :=
        Nat.not_odd_iff_even.symm
      rw [this, hih_u]
      rcases hu_inc with hu1 | hu2
      · rw [hu1]
        by_cases hv : u₀ = v₀
        · rw [← hv]; simp [hne_se.symm]
        · simp [hv, hne_se]
      · rw [hu2]
        by_cases hv : endV π de = v₀
        · rw [← hv]; simp [hne_se]
        · simp [hv, hne_se.symm]
    · rw [if_neg hu_inc, add_zero, hih_u]
      push Not at hu_inc
      by_cases hv : u = v₀
      · rw [← hv]; simp [hu_inc.1.symm, hu_inc.2.symm]
      · simp [hv, hu_inc.1, hu_inc.2]
lemma open_trail_X2_bound {m D k : ℕ} (hk : 1 ≤ k) (hD : 10 ≤ D)
    (π : Config m) (hnoCyc : ¬ HasShortCycle π (D * k)) (hsp : HasSparsity π D k)
    (X : Finset (Fin m)) (t : List (DirEdge m)) (htne : t ≠ [])
    (htnd : (t.map Prod.fst).Nodup) (htch : t.IsChain (fun a b => endV π a = startV π b)) :
    let Vt := Finset.univ.filter (fun u : Pair m => ∃ de ∈ t, startV π de = u ∨ endV π de = u)
    let X2 := Finset.univ.filter (fun u : Pair m => u.1.1 ∈ X ∧ u.1.2 ∈ X)
    D * k * (Vt ∩ X2).card ≤ (X.card + 6 * k) * (t.length + D * k) := by
  classical
  intro Vt X2
  have hDk_pos : 0 < D * k := by nlinarith
  let ℓ := t.length
  let q := ℓ / (D * k)
  let rem := ℓ % (D * k)
  let v₀ := endV π (t.getLast htne)
  have hdiv_eq : t.length = q * (D * k) + rem := by rw [mul_comm]; exact (Nat.div_add_mod t.length (D * k)).symm
  have hrem_lt : rem < D * k := Nat.mod_lt t.length hDk_pos
  have ht_get_inj : ∀ {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ), (t[a]'ha).1 = (t[b]'hb).1 → a = b := by
    intro a b ha hb h
    have hinj := List.nodup_iff_injective_getElem.mp htnd
    have h1 : (t.map Prod.fst)[a]'(by simpa [ℓ] using ha) = (t.map Prod.fst)[b]'(by simpa [ℓ] using hb) := by
      simpa using h
    exact congrArg Fin.val (@hinj ⟨a, by simpa [ℓ] using ha⟩ ⟨b, by simpa [ℓ] using hb⟩ h1)
  have hblk_lt : ∀ (b : Fin q) (j : ℕ), j < D * k → b.val * (D * k) + j < ℓ := by
    intro b j hj
    have hb1 : (b.val + 1) * (D * k) ≤ q * (D * k) := Nat.mul_le_mul_right _ b.isLt
    rw [add_mul, one_mul] at hb1
    dsimp only [ℓ]; omega
  let blkSet (b : Fin q) : Finset (Pair m) :=
    (Finset.univ.filter (fun j : Fin (D * k) =>
      (startV π (t[b.val * (D * k) + j.val]'(hblk_lt b j.val j.isLt))).1.1 ∈ X ∧
      (startV π (t[b.val * (D * k) + j.val]'(hblk_lt b j.val j.isLt))).1.2 ∈ X)).image
      (fun j => startV π (t[b.val * (D * k) + j.val]'(hblk_lt b j.val j.isLt)))
  have hblk_card : ∀ b : Fin q, (blkSet b).card ≤ X.card + 6 * k := by
    intro b
    let wb : Fin (D * k) → DirEdge m := fun j => t[b.val * (D * k) + j.val]'(hblk_lt b j.val j.isLt)
    have hwb := nb_walk_X2_bound hk hD π hnoCyc hsp X wb
      (fun j hj => by
        simpa [wb, Nat.add_assoc] using List.isChain_iff_getElem.mp htch (b.val * (D * k) + j) (hblk_lt b (j + 1) hj))
      (fun j hj heq => by
        have := ht_get_inj (hblk_lt b j (by omega)) (hblk_lt b (j + 1) hj) heq; omega)
    exact Finset.card_image_le.trans hwb
  let tailFn : Fin rem → DirEdge m := fun j => t[q * (D * k) + j.val]'(by have := j.isLt; omega)
  obtain ⟨wTail, hwT_c, hwT_nb, hwT_eq, hwT_end⟩ := extend_nb_walk π hrem_lt v₀ tailFn
    (fun j hj => by simpa [tailFn, Nat.add_assoc] using List.isChain_iff_getElem.mp htch (q * (D * k) + j) (by omega))
    (fun j hj heq => by have := ht_get_inj (by dsimp only [ℓ]; omega) (by dsimp only [ℓ]; omega) heq; dsimp only at this; omega)
    (fun hrem_pos => by
      have hlast : t.getLast htne = t[t.length - 1]'(by omega) := List.getLast_eq_getElem htne
      dsimp only [tailFn, v₀]; rw [hlast]; congr 2; omega)
  let tailSet : Finset (Pair m) :=
    (Finset.univ.filter (fun j : Fin (D * k) =>
      (startV π (wTail j)).1.1 ∈ X ∧ (startV π (wTail j)).1.2 ∈ X)).image (fun j => startV π (wTail j))
  have htail_card : tailSet.card ≤ X.card + 6 * k :=
    Finset.card_image_le.trans (nb_walk_X2_bound hk hD π hnoCyc hsp X wTail hwT_c hwT_nb)
  have hcover : Vt ∩ X2 ⊆ (Finset.univ.biUnion blkSet) ∪ tailSet := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huV, huX2⟩
    have huX := (Finset.mem_filter.mp huX2).2
    rcases (Finset.mem_filter.mp huV).2 with ⟨de, hde, hst | hen⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hde
      by_cases hlt : idx < q * (D * k)
      · apply Finset.mem_union_left
        let b : Fin q := ⟨idx / (D * k), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        let j : Fin (D * k) := ⟨idx % (D * k), Nat.mod_lt idx hDk_pos⟩
        have hidx_eq : b.val * (D * k) + j.val = idx := by
          dsimp only [b, j]; rw [mul_comm]; exact Nat.div_add_mod idx (D * k)
        refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, ?_, ?_⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx_eq, hst]; exact huX
        · simp only [hidx_eq, hst]
      · apply Finset.mem_union_right
        let j : Fin (D * k) := ⟨idx - q * (D * k), by omega⟩
        have hj_lt : j.val < rem := by dsimp only [j]; omega
        have hidx_eq : q * (D * k) + j.val = idx := by dsimp only [j]; omega
        have hwj : wTail j = t[idx]'hidx := by
          have := hwT_eq j.val hj_lt; simpa [tailFn, hidx_eq] using this
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hwj, hst]; exact huX
        · rw [hwj, hst]
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hde
      by_cases hidx1 : idx + 1 < t.length
      · have hst' : startV π (t[idx + 1]'hidx1) = u :=
          (List.isChain_iff_getElem.mp htch idx hidx1).symm.trans hen
        by_cases hlt : idx + 1 < q * (D * k)
        · apply Finset.mem_union_left
          let b : Fin q := ⟨(idx + 1) / (D * k), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          let j : Fin (D * k) := ⟨(idx + 1) % (D * k), Nat.mod_lt (idx + 1) hDk_pos⟩
          have hidx_eq : b.val * (D * k) + j.val = idx + 1 := by
            dsimp only [b, j]; rw [mul_comm]; exact Nat.div_add_mod (idx + 1) (D * k)
          refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, ?_, ?_⟩⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx_eq, hst']; exact huX
          · simp only [hidx_eq, hst']
        · apply Finset.mem_union_right
          let j : Fin (D * k) := ⟨idx + 1 - q * (D * k), by omega⟩
          have hj_lt : j.val < rem := by dsimp only [j]; omega
          have hidx_eq : q * (D * k) + j.val = idx + 1 := by dsimp only [j]; omega
          have hwj : wTail j = t[idx + 1]'hidx1 := by
            have := hwT_eq j.val hj_lt; simpa [tailFn, hidx_eq] using this
          refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hwj, hst']; exact huX
          · rw [hwj, hst']
      · apply Finset.mem_union_right
        have hu_v0 : v₀ = u := by
          have hlast : t.getLast htne = t[idx]'hidx := by rw [List.getLast_eq_getElem]; congr 1; omega
          dsimp only [v₀]; rw [hlast]; exact hen
        refine Finset.mem_image.mpr ⟨⟨rem, hrem_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hwT_end, hu_v0]; exact huX
        · rw [hwT_end, hu_v0]
  have hcard_le : (Vt ∩ X2).card ≤ (q + 1) * (X.card + 6 * k) := by
    calc (Vt ∩ X2).card ≤ ((Finset.univ.biUnion blkSet) ∪ tailSet).card := Finset.card_le_card hcover
      _ ≤ (Finset.univ.biUnion blkSet).card + tailSet.card := Finset.card_union_le _ _
      _ ≤ (∑ b : Fin q, (blkSet b).card) + (X.card + 6 * k) := Nat.add_le_add Finset.card_biUnion_le htail_card
      _ ≤ (∑ _b : Fin q, (X.card + 6 * k)) + (X.card + 6 * k) := Nat.add_le_add_right (Finset.sum_le_sum fun b _ => hblk_card b) _
      _ = (q + 1) * (X.card + 6 * k) := by simp [add_mul]
  have hmul_le : D * k * (q + 1) ≤ ℓ + D * k := by
    rw [mul_add, mul_one, mul_comm (D * k) q]; omega
  calc D * k * (Vt ∩ X2).card ≤ D * k * ((q + 1) * (X.card + 6 * k)) := Nat.mul_le_mul_left _ hcard_le
    _ = (X.card + 6 * k) * (D * k * (q + 1)) := by ring
    _ ≤ (X.card + 6 * k) * (ℓ + D * k) := Nat.mul_le_mul_left _ hmul_le
lemma closed_trail_X2_bound {m D k : ℕ} (hk : 1 ≤ k) (hD : 10 ≤ D)
    (π : Config m) (hnoCyc : ¬ HasShortCycle π (D * k)) (hsp : HasSparsity π D k)
    (X : Finset (Fin m)) (t : List (DirEdge m)) (htne : t ≠ [])
    (htnd : (t.map Prod.fst).Nodup) (htch : t.IsChain (fun a b => endV π a = startV π b))
    (hwrap : endV π (t.getLast htne) = startV π (t.head htne)) :
    let Vt := Finset.univ.filter (fun u : Pair m => ∃ de ∈ t, startV π de = u ∨ endV π de = u)
    let X2 := Finset.univ.filter (fun u : Pair m => u.1.1 ∈ X ∧ u.1.2 ∈ X)
    D * k * (Vt ∩ X2).card ≤ (X.card + 6 * k) * t.length := by
  classical
  intro Vt X2
  have hDk_pos : 0 < D * k := by nlinarith
  let ℓ := t.length
  have ht_pos : 0 < ℓ := List.length_pos_iff.mpr htne
  have ht_get_inj : ∀ {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ), (t[a]'ha).1 = (t[b]'hb).1 → a = b := by
    intro a b ha hb h
    have hinj := List.nodup_iff_injective_getElem.mp htnd
    have h1 : (t.map Prod.fst)[a]'(by simpa [ℓ] using ha) = (t.map Prod.fst)[b]'(by simpa [ℓ] using hb) := by
      simpa using h
    exact congrArg Fin.val (@hinj ⟨a, by simpa [ℓ] using ha⟩ ⟨b, by simpa [ℓ] using hb⟩ h1)
  have hcyc_wrap : endV π (t[ℓ - 1]'(by omega)) = startV π (t[0]'ht_pos) := by
    rw [← List.getLast_eq_getElem htne, ← List.head_eq_getElem_zero htne]; exact hwrap
  have hℓ_gt : D * k < ℓ := by
    by_contra hle; push Not at hle
    apply hnoCyc
    refine ⟨ℓ, ht_pos, hle, fun r => t[r.val]'r.isLt, fun a b hab => Fin.ext (ht_get_inj a.isLt b.isLt hab), ?_⟩
    intro r
    dsimp only
    by_cases hrl : r.val + 1 < ℓ
    · have hget : t[(r.val + 1) % ℓ]'(Nat.mod_lt _ ht_pos) = t[r.val + 1]'hrl := by
        congr 1; exact Nat.mod_eq_of_lt hrl
      rw [hget]; exact List.isChain_iff_getElem.mp htch r.val hrl
    · have hr_eq : r.val = ℓ - 1 := by omega
      have hget1 : t[r.val]'r.isLt = t[ℓ - 1]'(by omega) := by congr 1
      have hget2 : t[(r.val + 1) % ℓ]'(Nat.mod_lt _ ht_pos) = t[0]'ht_pos := by
        congr 1; rw [show r.val + 1 = ℓ by omega, Nat.mod_self]
      rw [hget1, hget2]; exact hcyc_wrap
  let shiftW (s_idx : Fin ℓ) : Fin (D * k) → DirEdge m :=
    fun j => t[(s_idx.val + j.val) % ℓ]'(Nat.mod_lt _ ht_pos)
  have hshift_bound : ∀ s_idx : Fin ℓ,
      (Finset.univ.filter (fun j : Fin (D * k) =>
        (startV π (shiftW s_idx j)).1.1 ∈ X ∧ (startV π (shiftW s_idx j)).1.2 ∈ X)).card ≤ X.card + 6 * k := by
    intro s_idx
    apply nb_walk_X2_bound hk hD π hnoCyc hsp X (shiftW s_idx)
    · intro j hj
      set p := (s_idx.val + j) % ℓ
      have hp : p < ℓ := Nat.mod_lt _ ht_pos
      by_cases hpl : p + 1 < ℓ
      · have hnext : (s_idx.val + (j + 1)) % ℓ = p + 1 := by
          rw [← add_assoc, Nat.add_mod, show (s_idx.val + j) % ℓ = p from rfl,
            Nat.mod_eq_of_lt (by omega : 1 < ℓ), Nat.mod_eq_of_lt hpl]
        simpa [shiftW, p, hnext] using List.isChain_iff_getElem.mp htch p hpl
      · have hpeq : p = ℓ - 1 := by omega
        have hnext : (s_idx.val + (j + 1)) % ℓ = 0 := by
          rw [← add_assoc, Nat.add_mod, show (s_idx.val + j) % ℓ = ℓ - 1 from hpeq,
            Nat.mod_eq_of_lt (by omega : 1 < ℓ), Nat.sub_add_cancel ht_pos, Nat.mod_self]
        simpa [shiftW, show (s_idx.val + j) % ℓ = ℓ - 1 from hpeq, hnext] using hcyc_wrap
    · intro j hj heq
      have hidx := ht_get_inj (Nat.mod_lt _ ht_pos) (Nat.mod_lt _ ht_pos) heq
      set p := (s_idx.val + j) % ℓ
      have hnext : (s_idx.val + (j + 1)) % ℓ = (p + 1) % ℓ := by
        rw [← add_assoc, Nat.add_mod, show (s_idx.val + j) % ℓ = p from rfl]
        simp [Nat.add_mod]
      rw [hnext] at hidx
      have hp : p < ℓ := Nat.mod_lt _ ht_pos
      by_cases hpl : p + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hpl] at hidx; omega
      · have : p + 1 = ℓ := by omega
        rw [this, Nat.mod_self] at hidx; omega
  have hdouble : ∑ s_idx : Fin ℓ, (Finset.univ.filter (fun j : Fin (D * k) =>
      (startV π (shiftW s_idx j)).1.1 ∈ X ∧ (startV π (shiftW s_idx j)).1.2 ∈ X)).card =
      D * k * (Finset.univ.filter (fun r : Fin ℓ =>
        (startV π (t[r.val]'r.isLt)).1.1 ∈ X ∧ (startV π (t[r.val]'r.isLt)).1.2 ∈ X)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (D * k),
        ∑ s_idx : Fin ℓ, (if (startV π (shiftW s_idx j)).1.1 ∈ X ∧ (startV π (shiftW s_idx j)).1.2 ∈ X then 1 else 0) =
        ∑ r : Fin ℓ, (if (startV π (t[r.val]'r.isLt)).1.1 ∈ X ∧ (startV π (t[r.val]'r.isLt)).1.2 ∈ X then 1 else 0) := by
      intro j
      let φ : Fin ℓ ≃ Fin ℓ :=
        { toFun := fun s_idx => ⟨(s_idx.val + j.val) % ℓ, Nat.mod_lt _ ht_pos⟩
          invFun := fun r => ⟨(r.val + (ℓ - j.val % ℓ)) % ℓ, Nat.mod_lt _ ht_pos⟩
          left_inv := fun s_idx => Fin.ext (by
            dsimp only
            have hjm : j.val % ℓ < ℓ := Nat.mod_lt _ ht_pos
            have hdiv := Nat.div_add_mod j.val ℓ
            rw [Nat.mod_add_mod, show s_idx.val + j.val + (ℓ - j.val % ℓ) = s_idx.val + (j.val / ℓ + 1) * ℓ by
              rw [add_mul, one_mul, mul_comm (j.val / ℓ) ℓ]; omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s_idx.isLt])
          right_inv := fun r => Fin.ext (by
            dsimp only
            have hjm : j.val % ℓ < ℓ := Nat.mod_lt _ ht_pos
            have hdiv := Nat.div_add_mod j.val ℓ
            rw [Nat.mod_add_mod, show r.val + (ℓ - j.val % ℓ) + j.val = r.val + (j.val / ℓ + 1) * ℓ by
              rw [add_mul, one_mul, mul_comm (j.val / ℓ) ℓ]; omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]) }
      exact Fintype.sum_equiv φ _ _ (fun _ => rfl)
    simp_rw [hinner, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hVt_le_r : (Vt ∩ X2).card ≤ (Finset.univ.filter (fun r : Fin ℓ =>
      (startV π (t[r.val]'r.isLt)).1.1 ∈ X ∧ (startV π (t[r.val]'r.isLt)).1.2 ∈ X)).card := by
    have hsub : Vt ∩ X2 ⊆ (Finset.univ.filter (fun r : Fin ℓ =>
        (startV π (t[r.val]'r.isLt)).1.1 ∈ X ∧ (startV π (t[r.val]'r.isLt)).1.2 ∈ X)).image
        (fun r => startV π (t[r.val]'r.isLt)) := by
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huV, huX2⟩
      have huX := (Finset.mem_filter.mp huX2).2
      rcases (Finset.mem_filter.mp huV).2 with ⟨de, hde, hst | hen⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hde
        exact Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst ▸ huX⟩, hst⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hde
        by_cases h1 : idx + 1 < ℓ
        · have hst' := (List.isChain_iff_getElem.mp htch idx h1).symm.trans hen
          exact Finset.mem_image.mpr ⟨⟨idx + 1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst' ▸ huX⟩, hst'⟩
        · have hidx_eq : idx = ℓ - 1 := by omega
          have hst' : startV π (t[0]'ht_pos) = u := hcyc_wrap.symm.trans (by simpa [hidx_eq] using hen)
          exact Finset.mem_image.mpr ⟨⟨0, ht_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst' ▸ huX⟩, hst'⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  calc D * k * (Vt ∩ X2).card
      ≤ D * k * (Finset.univ.filter (fun r : Fin ℓ =>
          (startV π (t[r.val]'r.isLt)).1.1 ∈ X ∧ (startV π (t[r.val]'r.isLt)).1.2 ∈ X)).card :=
        Nat.mul_le_mul_left _ hVt_le_r
    _ = ∑ s_idx : Fin ℓ, (Finset.univ.filter (fun j : Fin (D * k) =>
          (startV π (shiftW s_idx j)).1.1 ∈ X ∧ (startV π (shiftW s_idx j)).1.2 ∈ X)).card := hdouble.symm
    _ ≤ ∑ _s_idx : Fin ℓ, (X.card + 6 * k) := Finset.sum_le_sum fun s_idx _ => hshift_bound s_idx
    _ = (X.card + 6 * k) * ℓ := by simp [mul_comm]
lemma lemma_5_6 {m D k : ℕ} (hk : 1 ≤ k) (hD : 10 ≤ D)
    (π : Config m) (hnoCyc : ¬ HasShortCycle π (D * k)) (hsp : HasSparsity π D k)
    (X : Finset (Fin m)) (E : Finset (EdgeId m)) :
    let VFX := Finset.univ.filter (fun u : Pair m => ∃ e ∈ E, src e = u ∨ dst π e = u)
    let X2 := Finset.univ.filter (fun u : Pair m => u.1.1 ∈ X ∧ u.1.2 ∈ X)
    let oddV := Finset.univ.filter (fun u : Pair m => Odd (degE π E u))
    D * k * (VFX ∩ X2).card ≤ (X.card + 6 * k) * (E.card + (oddV.card / 2) * (D * k)) := by
  classical
  have hDk_pos : 0 < D * k := by nlinarith
  have hno1 : ∀ e : EdgeId m, src e ≠ dst π e := no_self_loop_of_no_short_cycle π (by omega) hnoCyc
  suffices h : ∀ (n : ℕ) (E : Finset (EdgeId m)), E.card = n →
      let VFX := Finset.univ.filter (fun u : Pair m => ∃ e ∈ E, src e = u ∨ dst π e = u)
      let X2 := Finset.univ.filter (fun u : Pair m => u.1.1 ∈ X ∧ u.1.2 ∈ X)
      let oddV := Finset.univ.filter (fun u : Pair m => Odd (degE π E u))
      D * k * (VFX ∩ X2).card ≤ (X.card + 6 * k) * (E.card + (oddV.card / 2) * (D * k)) by
    exact h E.card E rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E hEcard VFX X2 oddV
    by_cases hEempty : E = ∅
    · subst hEempty
      have : VFX = ∅ := by simp [VFX]
      rw [this]; simp
    · have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEempty
      have htrail_split : ∀ (t : List (DirEdge m)),
          (∀ de ∈ t, de.1 ∈ E) → (t.map Prod.fst).Nodup →
          let Et := (t.map Prod.fst).toFinset
          let E' := E \ Et
          let Vt := Finset.univ.filter (fun u : Pair m => ∃ de ∈ t, startV π de = u ∨ endV π de = u)
          Et ⊆ E ∧ Et.card = t.length ∧ E'.card + t.length = E.card ∧
          (VFX ∩ X2).card ≤ ((Finset.univ.filter (fun u : Pair m => ∃ e ∈ E', src e = u ∨ dst π e = u)) ∩ X2).card +
            (Vt ∩ X2).card := by
        intro t htE htnd Et E' Vt
        have hEt_sub : Et ⊆ E := fun e he => by
          rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨de, hde, rfl⟩; exact htE de hde
        have hEt_card : Et.card = t.length := by
          rw [List.toFinset_card_of_nodup htnd, List.length_map]
        have hE'_add : E'.card + t.length = E.card := by
          rw [← hEt_card, Finset.card_sdiff_add_card_eq_card hEt_sub]
        have hV_sub : VFX ∩ X2 ⊆
            ((Finset.univ.filter (fun u : Pair m => ∃ e ∈ E', src e = u ∨ dst π e = u)) ∩ X2) ∪ (Vt ∩ X2) := by
          intro u hu
          rcases Finset.mem_inter.mp hu with ⟨huV, huX2⟩
          rcases (Finset.mem_filter.mp huV).2 with ⟨e, heE, hinc⟩
          by_cases heEt : e ∈ Et
          · apply Finset.mem_union_right
            refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, huX2⟩
            rcases List.mem_map.mp (List.mem_toFinset.mp heEt) with ⟨de, hde, rfl⟩
            refine ⟨de, hde, ?_⟩
            cases hb : de.2 <;> simp only [startV, endV, hb, ↓reduceIte, Bool.false_eq_true] <;> tauto
          · apply Finset.mem_union_left
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, Finset.mem_sdiff.mpr ⟨heE, heEt⟩, hinc⟩⟩, huX2⟩
        exact ⟨hEt_sub, hEt_card, hE'_add, (Finset.card_le_card hV_sub).trans (Finset.card_union_le _ _)⟩
      have hdeg_sdiff : ∀ (Et : Finset (EdgeId m)), Et ⊆ E → ∀ u : Pair m,
          degE π (E \ Et) u + degE π Et u = degE π E u := by
        intro Et hsub u
        unfold degE
        have hdisj : Disjoint ((E \ Et).filter (fun e => src e = u ∨ dst π e = u))
            (Et.filter (fun e => src e = u ∨ dst π e = u)) :=
          Finset.disjoint_filter_filter disjoint_sdiff_self_left
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, Finset.sdiff_union_of_subset hsub]
      by_cases hodd_ne : oddV.Nonempty
      · rcases hodd_ne with ⟨u₀, hu₀⟩
        have hu₀_odd : Odd (degE π E u₀) := (Finset.mem_filter.mp hu₀).2
        set t := extendTrail π E E.card u₀ ∅ with ht_def
        have ht_props := extendTrail_props π E E.card u₀ ∅ (Finset.empty_subset _) (by simp)
        rw [← ht_def] at ht_props
        rcases ht_props with ⟨htE', htnd, hthd, htch, htmax⟩
        have htE : ∀ de ∈ t, de.1 ∈ E := fun de hde => (htE' de hde).1
        have htne : t ≠ [] := by
          intro hnil
          have hdeg0 : degE π E u₀ = 0 := by
            unfold degE
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he
            rcases (Finset.mem_filter.mp he).2 with hsrc | hdst
            · exact htmax (e, true) (Finset.mem_filter.mp he).1 (by simp) (by simp [hnil]) (by simp [hnil, startV, hsrc])
            · exact htmax (e, false) (Finset.mem_filter.mp he).1 (by simp) (by simp [hnil]) (by simp [hnil, startV, hdst])
          rw [hdeg0] at hu₀_odd; exact Nat.not_odd_zero hu₀_odd
        let v₀ := endV π (t.getLast htne)
        let Et := (t.map Prod.fst).toFinset
        let E' := E \ Et
        let Vt := Finset.univ.filter (fun u : Pair m => ∃ de ∈ t, startV π de = u ∨ endV π de = u)
        obtain ⟨hEt_sub, hEt_card, hE'_add, hV_le⟩ := htrail_split t htE htnd
        change E'.card + t.length = E.card at hE'_add
        have ht_pos : 0 < t.length := List.length_pos_iff.mpr htne
        have hv₀_deg0 : degE π E' v₀ = 0 := by
          unfold degE
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          have he' := Finset.mem_filter.mp he
          have heE : e ∈ E := (Finset.mem_sdiff.mp he'.1).1
          have he_nt : e ∉ t.map Prod.fst := by simpa [Et] using (Finset.mem_sdiff.mp he'.1).2
          rcases he'.2 with hsrc | hdst
          · exact htmax (e, true) heE (by simp) he_nt (by simp [htne, v₀, startV, hsrc])
          · exact htmax (e, false) heE (by simp) he_nt (by simp [htne, v₀, startV, hdst])
        have hpar_t := trail_degE_parity π hno1 t u₀ htnd hthd htch
        simp only [htne, ↓reduceDIte] at hpar_t
        have hne_uv : u₀ ≠ v₀ := by
          intro heq
          have h1 := hpar_t u₀
          have heq' : u₀ = endV π (t.getLast htne) := heq
          simp only [heq', ne_eq, not_true_eq_false, false_and, iff_false] at h1
          have h2 := hdeg_sdiff Et hEt_sub u₀
          rw [heq, hv₀_deg0, zero_add] at h2
          exact h1 (h2 ▸ heq ▸ hu₀_odd)
        let oddV' := Finset.univ.filter (fun u : Pair m => Odd (degE π E' u))
        have hv₀_odd : Odd (degE π E v₀) := by
          have h2 := hdeg_sdiff Et hEt_sub v₀
          rw [hv₀_deg0, zero_add] at h2
          rw [← h2]; exact (hpar_t v₀).mpr ⟨hne_uv, Or.inr rfl⟩
        have hodd'_eq : oddV' = (oddV.erase u₀).erase v₀ := by
          ext u
          simp only [oddV', oddV, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsum_u := hdeg_sdiff Et hEt_sub u
          have hpt := hpar_t u
          rw [Nat.odd_iff] at hpt ⊢
          have hmod : (degE π E' u + degE π Et u) % 2 = degE π E u % 2 := by rw [hsum_u]
          by_cases hu1 : u = u₀
          · subst hu1
            have h1 : degE π Et u % 2 = 1 := hpt.mpr ⟨hne_uv, Or.inl rfl⟩
            have h2 : degE π E u % 2 = 1 := Nat.odd_iff.mp hu₀_odd
            simp only [ne_eq, not_true_eq_false, and_false, false_and, iff_false]; omega
          · by_cases hu2 : u = v₀
            · subst hu2; simp [hv₀_deg0]
            · have h0 : degE π Et u % 2 = 0 := by
                by_contra h1
                have h1' : degE π Et u % 2 = 1 := by omega
                rcases (hpt.mp h1').2 with rfl | rfl <;> contradiction
              simp only [hu1, hu2, ne_eq, not_false_eq_true, true_and]
              rw [Nat.odd_iff]; omega
        have hodd'_card : oddV'.card + 2 = oddV.card := by
          rw [hodd'_eq,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_uv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_odd⟩⟩),
            Finset.card_erase_of_mem hu₀]
          have hge2 : 2 ≤ oddV.card := by
            have hsub : ({u₀, v₀} : Finset (Pair m)) ⊆ oddV := by
              intro z hz; rw [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hu₀
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_odd⟩
            exact (Finset.card_pair hne_uv) ▸ Finset.card_le_card hsub
          omega
        have hVt_bound : D * k * (Vt ∩ X2).card ≤ (X.card + 6 * k) * (t.length + D * k) :=
          open_trail_X2_bound hk hD π hnoCyc hsp X t htne htnd htch
        have hih' := ih E'.card (by omega) E' rfl
        have hdiv2 : oddV'.card / 2 + 1 = oddV.card / 2 := by omega
        calc D * k * (VFX ∩ X2).card
            ≤ D * k * (((Finset.univ.filter (fun u : Pair m => ∃ e ∈ E', src e = u ∨ dst π e = u)) ∩ X2).card + (Vt ∩ X2).card) :=
              Nat.mul_le_mul_left _ hV_le
          _ = D * k * ((Finset.univ.filter (fun u : Pair m => ∃ e ∈ E', src e = u ∨ dst π e = u)) ∩ X2).card + D * k * (Vt ∩ X2).card :=
              Nat.mul_add _ _ _
          _ ≤ (X.card + 6 * k) * (E'.card + (oddV'.card / 2) * (D * k)) + (X.card + 6 * k) * (t.length + D * k) :=
              Nat.add_le_add hih' hVt_bound
          _ = (X.card + 6 * k) * ((E'.card + t.length) + (oddV'.card / 2 + 1) * (D * k)) := by ring
          _ = (X.card + 6 * k) * (E.card + (oddV.card / 2) * (D * k)) := by rw [hE'_add, hdiv2]
      · have hall_even : ∀ u : Pair m, Even (degE π E u) := by
          intro u; rw [← Nat.not_odd_iff_even]
          intro hodd; exact hodd_ne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩
        rcases hEne with ⟨e0, he0E⟩
        let u₀ := src e0
        set t := extendTrail π E E.card u₀ ∅ with ht_def
        have ht_props := extendTrail_props π E E.card u₀ ∅ (Finset.empty_subset _) (by simp)
        rw [← ht_def] at ht_props
        rcases ht_props with ⟨htE', htnd, hthd, htch, htmax⟩
        have htE : ∀ de ∈ t, de.1 ∈ E := fun de hde => (htE' de hde).1
        have htne : t ≠ [] := by
          intro hnil
          exact htmax (e0, true) he0E (by simp) (by simp [hnil]) (by simp [hnil, startV, u₀])
        let v₀ := endV π (t.getLast htne)
        let Et := (t.map Prod.fst).toFinset
        let E' := E \ Et
        let Vt := Finset.univ.filter (fun u : Pair m => ∃ de ∈ t, startV π de = u ∨ endV π de = u)
        obtain ⟨hEt_sub, hEt_card, hE'_add, hV_le⟩ := htrail_split t htE htnd
        change E'.card + t.length = E.card at hE'_add
        have ht_pos : 0 < t.length := List.length_pos_iff.mpr htne
        have hv₀_deg0 : degE π E' v₀ = 0 := by
          unfold degE
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          have he' := Finset.mem_filter.mp he
          have heE : e ∈ E := (Finset.mem_sdiff.mp he'.1).1
          have he_nt : e ∉ t.map Prod.fst := by simpa [Et] using (Finset.mem_sdiff.mp he'.1).2
          rcases he'.2 with hsrc | hdst
          · exact htmax (e, true) heE (by simp) he_nt (by simp [htne, v₀, startV, hsrc])
          · exact htmax (e, false) heE (by simp) he_nt (by simp [htne, v₀, startV, hdst])
        have hpar_t := trail_degE_parity π hno1 t u₀ htnd hthd htch
        simp only [htne, ↓reduceDIte] at hpar_t
        have hclosed : u₀ = v₀ := by
          by_contra hne
          have hodd_v : Odd (degE π Et v₀) := (hpar_t v₀).mpr ⟨hne, Or.inr rfl⟩
          have hsum := hdeg_sdiff Et hEt_sub v₀
          rw [hv₀_deg0, zero_add] at hsum
          exact Nat.not_odd_iff_even.mpr (hall_even v₀) (hsum ▸ hodd_v)
        have hodd'_empty : (Finset.univ.filter (fun u : Pair m => Odd (degE π E' u))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have hodd' := (Finset.mem_filter.mp hu).2
          have hev_t : Even (degE π Et u) := by
            have hclosed' : u₀ = endV π (t.getLast htne) := hclosed
            rw [← Nat.not_odd_iff_even, hpar_t u]; simp [hclosed']
          have hsum := hdeg_sdiff Et hEt_sub u
          change degE π E' u + degE π Et u = degE π E u at hsum
          have hev_E := hall_even u
          rcases hodd' with ⟨a, ha⟩; rcases hev_t with ⟨b, hb⟩; rcases hev_E with ⟨c, hc⟩; omega
        have hVt_bound : D * k * (Vt ∩ X2).card ≤ (X.card + 6 * k) * t.length :=
          closed_trail_X2_bound hk hD π hnoCyc hsp X t htne htnd htch (by rw [hthd htne]; exact hclosed.symm)
        have hih' := ih E'.card (by omega) E' rfl
        dsimp only at hih'
        rw [hodd'_empty] at hih'
        simp only [Nat.zero_div, zero_mul, add_zero] at hih'
        have hle_rhs : (X.card + 6 * k) * E.card ≤ (X.card + 6 * k) * (E.card + (oddV.card / 2) * (D * k)) :=
          Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        calc D * k * (VFX ∩ X2).card
            ≤ D * k * (((Finset.univ.filter (fun u : Pair m => ∃ e ∈ E', src e = u ∨ dst π e = u)) ∩ X2).card + (Vt ∩ X2).card) :=
              Nat.mul_le_mul_left _ hV_le
          _ = D * k * ((Finset.univ.filter (fun u : Pair m => ∃ e ∈ E', src e = u ∨ dst π e = u)) ∩ X2).card + D * k * (Vt ∩ X2).card :=
              Nat.mul_add _ _ _
          _ ≤ (X.card + 6 * k) * E'.card + (X.card + 6 * k) * t.length := Nat.add_le_add hih' hVt_bound
          _ = (X.card + 6 * k) * (E'.card + t.length) := (Nat.mul_add _ _ _).symm
          _ = (X.card + 6 * k) * E.card := by rw [hE'_add]
          _ ≤ (X.card + 6 * k) * (E.card + (oddV.card / 2) * (D * k)) := hle_rhs
lemma quad_cancel_bound {D K x a M : ℤ}
    (hK : 1 ≤ K) (hD : 10 ≤ D) (hx : 0 ≤ x) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h2a : 2 * a ≤ x ^ 2)
    (hL56 : D * K * a ≤ (x + 6 * K) * M) :
    D * K * (2 * a - (x - 2 * K) ^ 2) ≤ 60 * K * M := by
  by_cases hx4 : x ≤ 4 * K
  · have hsq : 0 ≤ (x - 2 * K) ^ 2 := sq_nonneg _
    have hDK : 0 ≤ D * K := by nlinarith
    have h1 : D * K * (2 * a - (x - 2 * K) ^ 2) ≤ 2 * (D * K * a) := by nlinarith
    have h2 : 2 * (D * K * a) ≤ 2 * ((x + 6 * K) * M) := by linarith
    have h3 : 2 * ((x + 6 * K) * M) ≤ 20 * K * M := by nlinarith
    nlinarith
  · push Not at hx4
    set t := x - 2 * K
    have ht : 2 * K < t := by omega
    by_cases hle : 2 * a ≤ t ^ 2
    · have hDK : 0 ≤ D * K := by nlinarith
      have hneg : D * K * (2 * a - t ^ 2) ≤ 0 := by nlinarith
      nlinarith
    · push Not at hle
      have hDK : 0 < D * K := by nlinarith
      have h1 : D * K * t ^ 2 < 2 * (D * K * a) := by nlinarith
      have h2 : 2 * (x + 6 * K) * M ≤ 10 * t * M := by
        have : x + 6 * K ≤ 5 * t := by omega
        nlinarith
      have h3 : D * K * t ^ 2 < 10 * t * M := by nlinarith
      have h4 : D * K * t ≤ 10 * M := by nlinarith
      have h5 : 2 * a - t ^ 2 ≤ 6 * K * t := by nlinarith
      nlinarith
lemma baseGraph_bound {m k s : ℕ} (hk : 1 ≤ k) (hs : 2001 ≤ s)
    (hm4k : 4 * k ≤ m)
    (hWeven : 2 ∣ WVal s) (hm_eq : 2 * (m - 1) = (4 * k - 1) * WVal s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hnoCyc : ¬ HasShortCycle π (20_000_000 * k))
    (hexp : HasExpansion π)
    (hsp : HasSparsity π 20_000_000 k)
    (M : Finset (Pair m))
    (hMdist : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → v ∉ mBall π u (20_000_000 * k))
    (hW_le_L : WVal s ≤ WVal s * (m * (m - 4 * k) + 4 * k ^ 2) / 2)
    (Q : List (Pair m × BV s)) (isCycle : Bool)
    (hQne : Q ≠ []) (hQnd : Q.Nodup)
    (hQch : Q.IsChain (baseGraph π nxt s (by omega)).Adj)
    (hCyc : isCycle = true → 3 ≤ Q.length ∧
      (baseGraph π nxt s (by omega)).Adj (Q.getLast hQne) (Q.head hQne)) :
    let L := WVal s * (m * (m - 4 * k) + 4 * k ^ 2) / 2
    (isCycle = true → Q.length ≤ L) ∧
    Q.length ≤ L + 32 * k * WVal s ∧
    (isCycle = false → (Q.head hQne).1 ∈ M → (Q.getLast hQne).1 ∈ M →
      (Q.head hQne).1 ≠ (Q.getLast hQne).1 → Q.length ≤ L) := by
  classical
  intro L
  let D : ℕ := 20_000_000
  have hD : 10 ≤ D := by decide
  have hs3 : 3 ≤ s := by omega
  have hno1 : ∀ e : EdgeId m, src e ≠ dst π e := no_self_loop_of_no_short_cycle π (by nlinarith) hnoCyc
  let H := listGraph Q isCycle hQne hQnd
  let EJ := Finset.univ.filter (fun e : EdgeId m => H.Adj (tailV s hs3 e) (headV π nxt s hs3 e))
  by_cases hEJne : EJ.Nonempty
  · obtain ⟨X, hL54, hpar⟩ := lemma_5_4 hs π nxt hnxt hexp hno1 Q isCycle hQne hQnd hQch hCyc hEJne
    let δ : ℕ := if isCycle then 0 else 1
    let EFX := symmDiff EJ (Finset.univ.filter (fun e : EdgeId m => e.1 ∉ X))
    let VFX := Finset.univ.filter (fun u : Pair m => ∃ e ∈ EFX, src e = u ∨ dst π e = u)
    let X2 := Finset.univ.filter (fun u : Pair m => u.1.1 ∈ X ∧ u.1.2 ∈ X)
    let oddV := Finset.univ.filter (fun u : Pair m => Odd (degE π EFX u))
    have hL56 := lemma_5_6 hk hD π hnoCyc hsp X EFX
    have hodd_le : oddV.card / 2 ≤ δ := by
      cases hc : isCycle
      · have hsub : oddV ⊆ {(Q.head hQne).1, (Q.getLast hQne).1} := by
          intro u hu
          have := (hpar u).mp (Finset.mem_filter.mp hu).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact this.2.2
        have hle2 : oddV.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        simp only [δ, hc, Bool.false_eq_true, ↓reduceIte]; omega
      · have hemp : oddV = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
          have := (hpar u).mp (Finset.mem_filter.mp hu).2
          rw [hc] at this; exact Bool.noConfusion this.1
        simp [δ, hc, hemp]
    have h2a_le : 2 * (VFX ∩ X2).card ≤ X.card ^ 2 := by
      have hX2_le : 2 * X2.card ≤ X.card ^ 2 := by
        let Slt := (X ×ˢ X).filter (fun p => p.1 < p.2)
        let Sgt := (X ×ˢ X).filter (fun p => p.2 < p.1)
        have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2)
        have hswap : Sgt.card = Slt.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1))
            (fun p hp => by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
            (fun p₁ _ p₂ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
            (fun p hp => ⟨(p.2, p.1), by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, by simp⟩)
        have hX2_Slt : X2.card = Slt.card := by
          refine Finset.card_bij (fun u _ => u.1)
            (fun u hu => by simp only [X2, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢; exact ⟨hu, u.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun p hp => by simp only [Slt, Finset.mem_filter, Finset.mem_product] at hp; exact ⟨⟨p, hp.2⟩, by simp [X2, hp.1], rfl⟩)
        have hsub : Slt ∪ Sgt ⊆ X ×ˢ X := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hswap, ← hX2_Slt, Finset.card_product, ← sq] at hcard
        omega
      have : (VFX ∩ X2).card ≤ X2.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hobs := obs_4_5 hWeven hm_eq hk hm4k X
    dsimp only at hobs
    have hL2 : 2 * L = WVal s * (m * (m - 4 * k) + 4 * k ^ 2) := by
      dsimp only [L]
      have hdvd : 2 ∣ WVal s * (m * (m - 4 * k) + 4 * k ^ 2) := dvd_mul_of_dvd_left hWeven _
      exact Nat.mul_div_cancel' hdvd
    set S_notX := ∑ u ∈ (Finset.univ : Finset (Pair m)).filter (fun u => u.1.1 ∉ X ∨ u.1.2 ∉ X),
      (WVal s - ((if u.1.1 ∉ X then 1 else 0) + (if u.1.2 ∉ X then 1 else 0)))
    have hobs_z : 2 * (S_notX : ℤ) + (WVal s : ℤ) * ((X.card : ℤ) - 2 * k) ^ 2 = 2 * (L : ℤ) := by
      rw [← hL2] at hobs
      have h1 : ((2 * S_notX + WVal s * ((X.card : ℤ) - 2 * k).natAbs ^ 2 : ℕ) : ℤ) = ((2 * L : ℕ) : ℤ) := by
        exact_mod_cast hobs
      push_cast at h1
      rw [sq_abs] at h1
      exact h1
    have hL54_z : 105600 * (Q.length : ℤ) + (WVal s : ℤ) * (EFX.card : ℤ) ≤
        105600 * (S_notX : ℤ) + 105600 * (WVal s : ℤ) * ((VFX ∩ X2).card : ℤ) +
        211200 * (δ : ℤ) * (WVal s : ℤ) := by
      exact_mod_cast hL54
    have hL56_z : (D : ℤ) * (k : ℤ) * ((VFX ∩ X2).card : ℤ) ≤
        ((X.card : ℤ) + 6 * (k : ℤ)) * ((EFX.card : ℤ) + (δ : ℤ) * ((D : ℤ) * (k : ℤ))) := by
      have hle_nat : D * k * (VFX ∩ X2).card ≤ (X.card + 6 * k) * (EFX.card + δ * (D * k)) :=
        hL56.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hodd_le) _))
      exact_mod_cast hle_nat
    have hM_nn : (0 : ℤ) ≤ (EFX.card : ℤ) + (δ : ℤ) * ((D : ℤ) * (k : ℤ)) := by
      exact_mod_cast Nat.zero_le (EFX.card + δ * (D * k))
    have hquad_z : (D : ℤ) * (k : ℤ) * (2 * ((VFX ∩ X2).card : ℤ) - ((X.card : ℤ) - 2 * (k : ℤ)) ^ 2) ≤
        60 * (k : ℤ) * ((EFX.card : ℤ) + (δ : ℤ) * ((D : ℤ) * (k : ℤ))) :=
      quad_cancel_bound (by exact_mod_cast hk) (by exact_mod_cast hD) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hM_nn
        (by exact_mod_cast h2a_le) hL56_z
    have hmaster : 211200 * (D : ℤ) * (k : ℤ) * (Q.length : ℤ) +
        33_664_000 * (k : ℤ) * (WVal s : ℤ) * (EFX.card : ℤ) ≤
        211200 * (D : ℤ) * (k : ℤ) * (L : ℤ) +
        6_758_400 * (D : ℤ) * (k : ℤ) ^ 2 * (δ : ℤ) * (WVal s : ℤ) := by
      have hD_val : (D : ℤ) = 20_000_000 := rfl
      have hW_pos : (0 : ℤ) ≤ WVal s := Nat.cast_nonneg _
      have hk_ge : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hδ_nn : (0 : ℤ) ≤ δ := Nat.cast_nonneg _
      have h2Dk_nn : (0 : ℤ) ≤ 2 * (D : ℤ) * (k : ℤ) := by exact_mod_cast Nat.zero_le (2 * D * k)
      have h105W_nn : (0 : ℤ) ≤ 105600 * (WVal s : ℤ) := by exact_mod_cast Nat.zero_le (105600 * WVal s)
      have h1 : 211200 * (D : ℤ) * (k : ℤ) * (Q.length : ℤ) +
          2 * (D : ℤ) * (k : ℤ) * (WVal s : ℤ) * (EFX.card : ℤ) ≤
          211200 * (D : ℤ) * (k : ℤ) * (L : ℤ) +
          105600 * (WVal s : ℤ) * ((D : ℤ) * (k : ℤ) * (2 * ((VFX ∩ X2).card : ℤ) - ((X.card : ℤ) - 2 * (k : ℤ)) ^ 2)) +
          422400 * (D : ℤ) * (k : ℤ) * (δ : ℤ) * (WVal s : ℤ) := by
        have hm1 := mul_le_mul_of_nonneg_left hL54_z h2Dk_nn
        have hm2 : 105600 * (D : ℤ) * (k : ℤ) * (2 * (S_notX : ℤ) + (WVal s : ℤ) * ((X.card : ℤ) - 2 * k) ^ 2) =
            105600 * (D : ℤ) * (k : ℤ) * (2 * (L : ℤ)) :=
          congrArg (105600 * (D : ℤ) * (k : ℤ) * ·) hobs_z
        linarith
      have h2 : 105600 * (WVal s : ℤ) * ((D : ℤ) * (k : ℤ) * (2 * ((VFX ∩ X2).card : ℤ) - ((X.card : ℤ) - 2 * (k : ℤ)) ^ 2)) ≤
          6_336_000 * (k : ℤ) * (WVal s : ℤ) * (EFX.card : ℤ) +
          6_336_000 * (D : ℤ) * (k : ℤ) ^ 2 * (δ : ℤ) * (WVal s : ℤ) := by
        have := mul_le_mul_of_nonneg_left hquad_z h105W_nn
        linarith
      have h3 : 422400 * (D : ℤ) * (k : ℤ) * (δ : ℤ) * (WVal s : ℤ) ≤
          422400 * (D : ℤ) * (k : ℤ) ^ 2 * (δ : ℤ) * (WVal s : ℤ) := by
        have hk_sq : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right k hk
        have hk_sq_z : (k : ℤ) ≤ (k : ℤ) ^ 2 := by exact_mod_cast hk_sq
        have hfac : (0 : ℤ) ≤ 422400 * (D : ℤ) * (δ : ℤ) * (WVal s : ℤ) := by
          exact_mod_cast Nat.zero_le (422400 * D * δ * WVal s)
        have := mul_le_mul_of_nonneg_right hk_sq_z hfac
        linarith
      rw [hD_val] at h1 h2 h3 ⊢
      linarith
    have hDk_pos_z : (0 : ℤ) < 211200 * (D : ℤ) * (k : ℤ) := by
      have : 0 < 211200 * D * k := by dsimp only [D]; omega
      exact_mod_cast this
    have hE_nn : (0 : ℤ) ≤ 33_664_000 * (k : ℤ) * (WVal s : ℤ) * (EFX.card : ℤ) := by
      exact_mod_cast Nat.zero_le (33_664_000 * k * WVal s * EFX.card)
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      have hδ0 : (δ : ℤ) = 0 := by simp [δ, hc]
      rw [hδ0] at hmaster
      have hmul : 211200 * (D : ℤ) * (k : ℤ) * (Q.length : ℤ) ≤ 211200 * (D : ℤ) * (k : ℤ) * (L : ℤ) := by linarith
      have hle : (Q.length : ℤ) ≤ L := le_of_mul_le_mul_left hmul hDk_pos_z
      exact_mod_cast hle
    · have hδ1 : (δ : ℤ) ≤ 1 := by dsimp only [δ]; split_ifs <;> norm_num
      have hcoeff_nn : (0 : ℤ) ≤ 6_758_400 * (D : ℤ) * (k : ℤ) ^ 2 * (WVal s : ℤ) := by
        exact_mod_cast Nat.zero_le (6_758_400 * D * k ^ 2 * WVal s)
      have hδ_mul : 6_758_400 * (D : ℤ) * (k : ℤ) ^ 2 * (δ : ℤ) * (WVal s : ℤ) ≤
          6_758_400 * (D : ℤ) * (k : ℤ) ^ 2 * (WVal s : ℤ) := by
        have := mul_le_mul_of_nonneg_left hδ1 hcoeff_nn
        linarith
      have hmul : 211200 * (D : ℤ) * (k : ℤ) * (Q.length : ℤ) ≤
          211200 * (D : ℤ) * (k : ℤ) * ((L : ℤ) + 32 * (k : ℤ) * (WVal s : ℤ)) := by linarith
      have hle : (Q.length : ℤ) ≤ (L : ℤ) + 32 * (k : ℤ) * (WVal s : ℤ) := le_of_mul_le_mul_left hmul hDk_pos_z
      exact_mod_cast hle
    · intro hcf hheadM hlastM hne_hl
      have hodd1 : Odd (degE π EFX (Q.head hQne).1) := (hpar _).mpr ⟨hcf, hne_hl, Or.inl rfl⟩
      have hodd2 : Odd (degE π EFX (Q.getLast hQne).1) := (hpar _).mpr ⟨hcf, hne_hl, Or.inr rfl⟩
      have hev_other : ∀ u : Pair m, u ≠ (Q.head hQne).1 → u ≠ (Q.getLast hQne).1 → Even (degE π EFX u) := by
        intro u h1 h2; rw [← Nat.not_odd_iff_even, hpar u]; tauto
      have hball := odd_vertices_connected π hno1 EFX (Q.head hQne).1 (Q.getLast hQne).1 hne_hl hodd1 hodd2 hev_other
      have hE_gt : D * k < EFX.card := by
        by_contra hle; push Not at hle
        exact hMdist _ hheadM _ hlastM hne_hl (mBall_mono π _ hle hball)
      have hE_gt_z : (D : ℤ) * (k : ℤ) ≤ (EFX.card : ℤ) := by exact_mod_cast le_of_lt hE_gt
      have hδ1 : (δ : ℤ) = 1 := by simp [δ, hcf]
      rw [hδ1] at hmaster
      have hkill : 6_758_400 * (D : ℤ) * (k : ℤ) ^ 2 * 1 * (WVal s : ℤ) ≤
          33_664_000 * (k : ℤ) * (WVal s : ℤ) * (EFX.card : ℤ) := by
        have hkW_nn : (0 : ℤ) ≤ (k : ℤ) * (WVal s : ℤ) := by exact_mod_cast Nat.zero_le (k * WVal s)
        have h1 : (D : ℤ) * (k : ℤ) ^ 2 * (WVal s : ℤ) ≤ (k : ℤ) * (WVal s : ℤ) * (EFX.card : ℤ) := by
          have := mul_le_mul_of_nonneg_left hE_gt_z hkW_nn
          linarith
        have hnn : (0 : ℤ) ≤ (D : ℤ) * (k : ℤ) ^ 2 * (WVal s : ℤ) := by
          exact_mod_cast Nat.zero_le (D * k ^ 2 * WVal s)
        linarith
      have hmul : 211200 * (D : ℤ) * (k : ℤ) * (Q.length : ℤ) ≤ 211200 * (D : ℤ) * (k : ℤ) * (L : ℤ) := by linarith
      have hle : (Q.length : ℤ) ≤ L := le_of_mul_le_mul_left hmul hDk_pos_z
      exact_mod_cast hle
  ·
    have hsame : ∀ (i : ℕ) (hi : i < Q.length), (Q[i]'hi).1 = (Q.head hQne).1 := by
      intro i
      induction i with
      | zero => intro hi; rw [List.head_eq_getElem_zero]
      | succ r ih =>
        intro hr
        have hadj : (baseGraph π nxt s hs3).Adj (Q[r]'(by omega)) (Q[r + 1]'hr) :=
          List.isChain_iff_getElem.mp hQch r hr
        rcases hadj with ⟨h1, _⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact h1.symm.trans (ih (by omega))
        · exfalso; apply hEJne
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← h1, ← h2]; exact Or.inl ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩
        · exfalso; apply hEJne
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← h1, ← h2]; exact Or.inl ⟨r, hr, Or.inr ⟨rfl, rfl⟩⟩
    have hQleW : Q.length ≤ WVal s := by
      have hinj : Function.Injective (fun i : Fin Q.length => (Q[i.val]'i.isLt).2) := by
        intro a b hab
        have h1 : Q[a.val]'a.isLt = Q[b.val]'b.isLt :=
          Prod.ext ((hsame a.val a.isLt).trans (hsame b.val b.isLt).symm) hab
        exact List.nodup_iff_injective_getElem.mp hQnd h1
      have hle := Fintype.card_le_of_injective _ hinj
      rwa [Fintype.card_fin, card_BV] at hle
    have hQleL : Q.length ≤ L := hQleW.trans hW_le_L
    exact ⟨fun _ => hQleL, hQleL.trans (Nat.le_add_right _ _), fun _ _ _ _ => hQleL⟩
lemma fullGraph_path_length_le {m k s : ℕ} (hk : 1 ≤ k) (hs : 2001 ≤ s)
    (hm4k : 4 * k ≤ m)
    (hWeven : 2 ∣ WVal s) (hm_eq : 2 * (m - 1) = (4 * k - 1) * WVal s)
    (π : Config m) (nxt : (i : Fin m) → Equiv.Perm (Slot m i))
    (hnxt : ∀ i e, (nxt i e).1 = (π i e).1)
    (hnoCyc : ¬ HasShortCycle π (20_000_000 * k))
    (hexp : HasExpansion π)
    (hsp : HasSparsity π 20_000_000 k)
    (M : Finset (Pair m))
    (hMdist : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → v ∉ mBall π u (20_000_000 * k))
    (hW_le_L : WVal s ≤ WVal s * (m * (m - 4 * k) + 4 * k ^ 2) / 2)
    (u v : GV m s M (33 * k * WVal s))
    (q : (fullGraph π nxt M s (33 * k * WVal s) (by omega) (by unfold WVal; nlinarith)).Walk u v)
    (hq : q.IsPath) :
    let L := WVal s * (m * (m - 4 * k) + 4 * k ^ 2) / 2
    let T := 33 * k * WVal s
    q.length + 1 ≤ L + 2 * T := by
  classical
  intro L T
  have hs3 : 3 ≤ s := by omega
  have hT : 1 ≤ T := by dsimp only [T]; unfold WVal; nlinarith
  have hW_ge2 : 2 ≤ WVal s := by unfold WVal; omega
  have hL_ge2 : 2 ≤ L := hW_ge2.trans hW_le_L
  let G := fullGraph π nxt M s T hs3 hT
  let G0 := baseGraph π nxt s hs3
  let P := q.support
  have hP_len : P.length = q.length + 1 := SimpleGraph.Walk.length_support q
  have hP_nd : P.Nodup := hq.support_nodup
  have hP_ch : P.IsChain G.Adj := SimpleGraph.Walk.isChain_adj_support q
  have hP_ne : P ≠ [] := SimpleGraph.Walk.support_ne_nil q
  rw [← hP_len]
  have hinr_chain : ∀ (R : List (GV m s M T)), R.Nodup → R.IsChain G.Adj →
      (∀ z ∈ R, z.isRight) →
      R.length ≤ T ∧ ∀ (x y : {u : Pair m // u ∈ M} × Bool × Fin T),
        Sum.inr x ∈ R → Sum.inr y ∈ R → x.1 = y.1 ∧ x.2.1 = y.2.1 := by
    intro R hRnd hRch hRinr
    have hsame : ∀ (i j : ℕ) (hi : i < R.length) (hj : j < R.length)
        (x y : {u : Pair m // u ∈ M} × Bool × Fin T),
        R[i]'hi = Sum.inr x → R[j]'hj = Sum.inr y → x.1 = y.1 ∧ x.2.1 = y.2.1 := by
      have h0 : ∀ (i : ℕ) (hi : i < R.length) (x₀ x : {u : Pair m // u ∈ M} × Bool × Fin T),
          R[0]'(by omega) = Sum.inr x₀ → R[i]'hi = Sum.inr x → x.1 = x₀.1 ∧ x.2.1 = x₀.2.1 := by
        intro i
        induction i with
        | zero => intro _ x₀ x h1 h2; injection (h2.symm.trans h1) with h; rw [h]; exact ⟨rfl, rfl⟩
        | succ r ih =>
          intro hr x₀ x h1 h2
          have hr_inr := hRinr (R[r]'(by omega)) (List.getElem_mem _)
          cases hprev : R[r]'(by omega) with
          | inl _ => simp [hprev] at hr_inr
          | inr y =>
            have hadj := List.isChain_iff_getElem.mp hRch r hr
            rw [hprev, h2] at hadj
            rcases hadj with ⟨h1', h2', _⟩
            have hih := ih (by omega) x₀ y h1 hprev
            exact ⟨h1'.symm.trans hih.1, h2'.symm.trans hih.2⟩
      intro i j hi hj x y h1 h2
      have h0_inr := hRinr (R[0]'(by omega)) (List.getElem_mem _)
      cases h0' : R[0]'(by omega) with
      | inl _ => simp [h0'] at h0_inr
      | inr x₀ =>
        have hi0 := h0 i hi x₀ x h0' h1
        have hj0 := h0 j hj x₀ y h0' h2
        exact ⟨hi0.1.trans hj0.1.symm, hi0.2.trans hj0.2.symm⟩
    refine ⟨?_, ?_⟩
    · by_cases hRe : R = []
      · simp [hRe]
      · have hRpos : 0 < R.length := List.length_pos_iff.mpr hRe
        have h0_inr := hRinr (R[0]'hRpos) (List.getElem_mem _)
        cases h0' : R[0]'hRpos with
        | inl _ => simp [h0'] at h0_inr
        | inr x₀ =>
          let f : Fin R.length → Fin T := fun i =>
            match R[i.val]'i.isLt with
            | Sum.inr y => y.2.2
            | Sum.inl _ => ⟨0, hT⟩
          have hf_inj : Function.Injective f := by
            intro a b hab
            have ha_inr := hRinr (R[a.val]'a.isLt) (List.getElem_mem _)
            have hb_inr := hRinr (R[b.val]'b.isLt) (List.getElem_mem _)
            cases ha' : R[a.val]'a.isLt with
            | inl _ => simp [ha'] at ha_inr
            | inr xa =>
              cases hb' : R[b.val]'b.isLt with
              | inl _ => simp [hb'] at hb_inr
              | inr xb =>
                dsimp only [f] at hab; rw [ha', hb'] at hab
                have hsame_ab := hsame a.val b.val a.isLt b.isLt xa xb ha' hb'
                have hxab : xa = xb := Prod.ext hsame_ab.1 (Prod.ext hsame_ab.2 hab)
                have hinj := List.nodup_iff_injective_getElem.mp hRnd
                exact @hinj a b (ha'.trans (hxab ▸ hb'.symm))
          have hle := Fintype.card_le_of_injective f hf_inj
          rwa [Fintype.card_fin, Fintype.card_fin] at hle
    · intro x y hx hy
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hy
      exact hsame i j hi hj x y hxi hyj
  by_cases hhas_inl : ∃ i : Fin P.length, (P[i.val]'i.isLt).isLeft
  · let inlIdxs := (Finset.univ : Finset (Fin P.length)).filter (fun i => (P[i.val]'i.isLt).isLeft)
    have hinl_ne : inlIdxs.Nonempty := by
      rcases hhas_inl with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let iMin := inlIdxs.min' hinl_ne
    let iMax := inlIdxs.max' hinl_ne
    have hiMin_inl : (P[iMin.val]'iMin.isLt).isLeft := (Finset.mem_filter.mp (Finset.min'_mem inlIdxs hinl_ne)).2
    have hiMax_inl : (P[iMax.val]'iMax.isLt).isLeft := (Finset.mem_filter.mp (Finset.max'_mem inlIdxs hinl_ne)).2
    have hiMin_le : iMin.val ≤ iMax.val := Finset.min'_le inlIdxs iMax (Finset.max'_mem inlIdxs hinl_ne)
    have hall_mid_inl : ∀ (r : ℕ) (hr : r < P.length), iMin.val ≤ r → r ≤ iMax.val → (P[r]'hr).isLeft := by
      intro r hr hr1 hr2
      by_contra hnot
      let As := (Finset.range r).filter (fun j => ∃ hj : j < P.length, (P[j]'hj).isLeft)
      have hAs_ne : As.Nonempty := by
        have hlt : iMin.val < r := by
          by_contra h; have heq : r = iMin.val := by omega
          exact hnot (by simpa [heq] using hiMin_inl)
        exact ⟨iMin.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨iMin.isLt, hiMin_inl⟩⟩⟩
      let a := As.max' hAs_ne
      have ha_m := Finset.mem_filter.mp (Finset.max'_mem As hAs_ne)
      have ha_lt : a < r := Finset.mem_range.mp ha_m.1
      have ha_inl : (P[a]'(by omega)).isLeft := by rcases ha_m.2 with ⟨_, h⟩; exact h
      let Cs := (Finset.range P.length).filter (fun j => r < j ∧ ∃ hj : j < P.length, (P[j]'hj).isLeft)
      have hCs_ne : Cs.Nonempty := by
        have hlt : r < iMax.val := by
          by_contra h; have heq : r = iMax.val := by omega
          exact hnot (by simpa [heq] using hiMax_inl)
        exact ⟨iMax.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr iMax.isLt, ⟨hlt, iMax.isLt, hiMax_inl⟩⟩⟩
      let c := Cs.min' hCs_ne
      have hc_m := Finset.mem_filter.mp (Finset.min'_mem Cs hCs_ne)
      have hc_lt : c < P.length := Finset.mem_range.mp hc_m.1
      have hc_gt : r < c := hc_m.2.1
      have hc_inl : (P[c]'hc_lt).isLeft := by rcases hc_m.2.2 with ⟨_, h⟩; exact h
      let midR := (P.drop (a + 1)).take (c - (a + 1))
      have hmid_len : midR.length = c - (a + 1) := by simp [midR]; omega
      have hmid_get : ∀ (j : ℕ) (hj : j < midR.length), midR[j]'hj = P[a + 1 + j]'(by omega) := by
        intro j hj; simp [midR, List.getElem_take, List.getElem_drop]
      have hmid_inr : ∀ z ∈ midR, z.isRight := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
        rw [hmid_get j hj]
        have hnot_l : ¬ (P[a + 1 + j]'(by omega)).isLeft := by
          intro hl
          by_cases hlr : a + 1 + j < r
          · have := Finset.le_max' As (a + 1 + j) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlr, ⟨by omega, hl⟩⟩); omega
          · by_cases heq : a + 1 + j = r
            · exact hnot (by simpa [heq] using hl)
            · have := Finset.min'_le Cs (a + 1 + j) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega, hl⟩⟩); omega
        cases hP' : P[a + 1 + j]'(by omega) with
        | inl _ => simp [hP'] at hnot_l
        | inr _ => rfl
      have hmid_nd : midR.Nodup := hP_nd.drop.take
      have hmid_ch : midR.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]; intro j hj
        rw [hmid_get j (by omega), hmid_get (j + 1) hj]
        simpa [Nat.add_assoc] using List.isChain_iff_getElem.mp hP_ch (a + 1 + j) (by omega)
      have hmid_same := (hinr_chain midR hmid_nd hmid_ch hmid_inr).2
      cases hPa : P[a]'(by omega) with
      | inr _ => simp [hPa] at ha_inl
      | inl va =>
        cases hPc : P[c]'hc_lt with
        | inr _ => simp [hPc] at hc_inl
        | inl vc =>
          have h1_mem : P[a + 1]'(by omega) ∈ midR := by
            have := hmid_get 0 (by omega); simp only [add_zero] at this; rw [← this]; exact List.getElem_mem _
          have h2_mem : P[c - 1]'(by omega) ∈ midR := by
            have := hmid_get (c - 1 - (a + 1)) (by omega)
            have heq : a + 1 + (c - 1 - (a + 1)) = c - 1 := by omega
            simp only [heq] at this; rw [← this]; exact List.getElem_mem _
          cases hP1 : P[a + 1]'(by omega) with
          | inl _ => have := hmid_inr _ h1_mem; simp [hP1] at this
          | inr y1 =>
            cases hP2 : P[c - 1]'(by omega) with
            | inl _ => have := hmid_inr _ h2_mem; simp [hP2] at this
            | inr y2 =>
              have hadj1 := List.isChain_iff_getElem.mp hP_ch a (by omega)
              rw [hPa, hP1] at hadj1
              have hadj2 := List.isChain_iff_getElem.mp hP_ch (c - 1) (by omega)
              have hc_eq : c - 1 + 1 = c := by omega
              simp only [hc_eq] at hadj2
              rw [hP2, hPc] at hadj2
              have hsame12 := hmid_same y1 y2 (hP1 ▸ h1_mem) (hP2 ▸ h2_mem)
              have hva_eq : va = vc := Prod.ext (hadj1.1.trans ((congrArg Subtype.val hsame12.1).trans hadj2.1.symm))
                (hadj1.2.1.trans ((congrArg (attachV s hs3) hsame12.2).trans hadj2.2.1.symm))
              have hinj := List.nodup_iff_injective_getElem.mp hP_nd
              have hidx := congrArg Fin.val (@hinj ⟨a, by omega⟩ ⟨c, hc_lt⟩ (hPa.trans (hva_eq ▸ hPc.symm)))
              dsimp only at hidx; omega
    let pref := P.take iMin.val
    let mid := (P.drop iMin.val).take (iMax.val - iMin.val + 1)
    let suff := P.drop (iMax.val + 1)
    have hP_len_split : P.length = pref.length + mid.length + suff.length := by
      simp only [pref, mid, suff, List.length_take, List.length_drop]; omega
    have hpref_inr : ∀ z ∈ pref, z.isRight := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      have hj_lt : j < iMin.val := by simp [pref] at hj; omega
      have hget : pref[j]'hj = P[j]'(by omega) := List.getElem_take
      rw [hget]
      cases hPj : P[j]'(by omega) with
      | inr _ => rfl
      | inl _ =>
        have hmem : (⟨j, by omega⟩ : Fin P.length) ∈ inlIdxs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hPj]⟩
        have := Finset.min'_le inlIdxs ⟨j, by omega⟩ hmem; rw [Fin.le_def] at this; dsimp only at this; omega
    have hsuff_inr : ∀ z ∈ suff, z.isRight := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      have hget : suff[j]'hj = P[iMax.val + 1 + j]'(by simp [suff] at hj; omega) := List.getElem_drop
      rw [hget]
      cases hPj : P[iMax.val + 1 + j]'(by simp [suff] at hj; omega) with
      | inr _ => rfl
      | inl _ =>
        have hmem : (⟨iMax.val + 1 + j, by simp [suff] at hj; omega⟩ : Fin P.length) ∈ inlIdxs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hPj]⟩
        have := Finset.le_max' inlIdxs ⟨iMax.val + 1 + j, by simp [suff] at hj; omega⟩ hmem
        rw [Fin.le_def] at this; dsimp only at this; omega
    have hpref_ch : pref.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]; intro j hj
      have hj_lt : j + 1 < iMin.val := by simp [pref] at hj; omega
      simpa [pref, List.getElem_take] using List.isChain_iff_getElem.mp hP_ch j (by omega)
    have hsuff_ch : suff.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]; intro j hj
      simp only [suff, List.length_drop] at hj
      simpa [suff, List.getElem_drop, Nat.add_assoc] using List.isChain_iff_getElem.mp hP_ch (iMax.val + 1 + j) (by omega)
    have hpref_le : pref.length ≤ T := (hinr_chain pref hP_nd.take hpref_ch hpref_inr).1
    have hsuff_le : suff.length ≤ T := (hinr_chain suff hP_nd.drop hsuff_ch hsuff_inr).1
    let midLen := iMax.val - iMin.val + 1
    let Q_in : List (Pair m × BV s) :=
      (List.finRange midLen).map (fun j =>
        match P[iMin.val + j.val]'(by omega) with
        | Sum.inl x => x
        | Sum.inr _ => (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), show (0 : ℕ) < 1 by omega⟩, BV.clique 0))
    have hQin_len : Q_in.length = mid.length := by
      simp [Q_in, mid, midLen]; omega
    have hQin_ne : Q_in ≠ [] := by
      intro h; have := congrArg List.length h; simp [Q_in, midLen] at this
    have hQin_map : ∀ (j : ℕ) (hj : j < midLen), Sum.inl (Q_in[j]'(by simp [Q_in]; exact hj)) = P[iMin.val + j]'(by omega) := by
      intro j hj
      have hl := hall_mid_inl (iMin.val + j) (by omega) (by omega) (by omega)
      simp only [Q_in, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      cases hPj : P[iMin.val + j]'(by omega) with
      | inl x => rfl
      | inr _ => simp [hPj] at hl
    have hQin_nd : Q_in.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      dsimp only at hab
      have ha_lt : a.val < midLen := by simpa [Q_in] using a.isLt
      have hb_lt : b.val < midLen := by simpa [Q_in] using b.isLt
      have h1 : P[iMin.val + a.val]'(by omega) = P[iMin.val + b.val]'(by omega) := by
        rw [← hQin_map a.val ha_lt, ← hQin_map b.val hb_lt, hab]
      have hinj := List.nodup_iff_injective_getElem.mp hP_nd
      have hidx := congrArg Fin.val (@hinj ⟨iMin.val + a.val, by omega⟩ ⟨iMin.val + b.val, by omega⟩ h1)
      dsimp only at hidx
      exact Fin.ext (by omega)
    have hQin_ch : Q_in.IsChain G0.Adj := by
      rw [List.isChain_iff_getElem]; intro j hj
      have hj' : j + 1 < midLen := by simpa [Q_in] using hj
      have hadj := List.isChain_iff_getElem.mp hP_ch (iMin.val + j) (by omega)
      have hPnext : P[iMin.val + j + 1]'(by omega) = P[iMin.val + (j + 1)]'(by omega) := rfl
      rw [← hQin_map j (by omega), hPnext, ← hQin_map (j + 1) hj'] at hadj
      exact hadj
    by_cases hboth : pref.length = 0 ∨ suff.length = 0
    · have hQ_bd := (baseGraph_bound hk hs hm4k hWeven hm_eq π nxt hnxt hnoCyc hexp hsp M hMdist hW_le_L
        Q_in false hQin_ne hQin_nd hQin_ch (fun h => by cases h)).2.1
      change Q_in.length ≤ L + 32 * k * WVal s at hQ_bd
      have h32_le : 32 * k * WVal s ≤ T := by
        dsimp only [T]; exact Nat.mul_le_mul_right (WVal s) (by omega : 32 * k ≤ 33 * k)
      rw [hP_len_split, ← hQin_len]
      rcases hboth with h | h <;> omega
    · push Not at hboth
      have hiMin_pos : 0 < iMin.val := by simp [pref] at hboth; omega
      have hiMax_lt : iMax.val + 1 < P.length := by simp [suff] at hboth; omega
      have hy1_inr : (P[iMin.val - 1]'(by omega)).isRight := by
        have hmem : P[iMin.val - 1]'(by omega) ∈ pref := by
          have hlen_p : iMin.val - 1 < pref.length := by simp [pref]; omega
          have hget : pref[iMin.val - 1]'hlen_p = P[iMin.val - 1]'(by omega) := List.getElem_take
          rw [← hget]; exact List.getElem_mem _
        exact hpref_inr _ hmem
      have hy2_inr : (P[iMax.val + 1]'hiMax_lt).isRight := by
        have hmem : P[iMax.val + 1]'hiMax_lt ∈ suff := by
          have hlen_s : 0 < suff.length := by simp [suff]; omega
          have hget : suff[0]'hlen_s = P[iMax.val + 1 + 0]'hiMax_lt := List.getElem_drop
          simp only [add_zero] at hget; rw [← hget]; exact List.getElem_mem _
        exact hsuff_inr _ hmem
      cases hy1 : P[iMin.val - 1]'(by omega) with
      | inl _ => simp [hy1] at hy1_inr
      | inr y1 =>
        cases hy2 : P[iMax.val + 1]'hiMax_lt with
        | inl _ => simp [hy2] at hy2_inr
        | inr y2 =>
          have hadj1 := List.isChain_iff_getElem.mp hP_ch (iMin.val - 1) (by omega)
          have hhead_inl : P[iMin.val - 1 + 1]'(by omega) = Sum.inl (Q_in.head hQin_ne) := by
            rw [List.head_eq_getElem_zero, hQin_map 0 (by omega)]; congr 1; omega
          rw [hy1, hhead_inl] at hadj1
          have hadj2 := List.isChain_iff_getElem.mp hP_ch iMax.val hiMax_lt
          have hlast_inl : P[iMax.val]'iMax.isLt = Sum.inl (Q_in.getLast hQin_ne) := by
            rw [List.getLast_eq_getElem]
            have h1 := hQin_map (midLen - 1) (by omega)
            have h2 : iMin.val + (midLen - 1) = iMax.val := by omega
            have h3 : Q_in.length - 1 = midLen - 1 := by simp [Q_in]
            simpa [h2, h3] using h1.symm
          rw [hlast_inl, hy2] at hadj2
          have hhd1 : (Q_in.head hQin_ne).1 = y1.1.1 := hadj1.1
          have hhd2 : (Q_in.head hQin_ne).2 = attachV s hs3 y1.2.1 := hadj1.2.1
          have hls1 : (Q_in.getLast hQin_ne).1 = y2.1.1 := hadj2.1
          have hls2 : (Q_in.getLast hQin_ne).2 = attachV s hs3 y2.2.1 := hadj2.2.1
          have hQleL : Q_in.length ≤ L := by
            by_cases hu_eq : y1.1.1 = y2.1.1
            ·
              have hb_ne : y1.2.1 ≠ y2.2.1 := by
                intro hb_eq
                have hy_eq : y1 = y2 := Prod.ext (Subtype.ext hu_eq)
                  (Prod.ext hb_eq (Fin.ext (hadj1.2.2.trans hadj2.2.2.symm)))
                have hinj := List.nodup_iff_injective_getElem.mp hP_nd
                have hidx := congrArg Fin.val (@hinj ⟨iMin.val - 1, by omega⟩ ⟨iMax.val + 1, hiMax_lt⟩ (hy1.trans (hy_eq ▸ hy2.symm)))
                dsimp only at hidx; omega
              by_cases hlen3 : 3 ≤ Q_in.length
              ·
                have hclose : G0.Adj (Q_in.getLast hQin_ne) (Q_in.head hQin_ne) := by
                  left
                  refine ⟨hls1.trans (hu_eq.symm.trans hhd1.symm), ?_⟩
                  rw [hls2, hhd2]
                  cases h1 : y1.2.1 <;> cases h2 : y2.2.1
                  · exact (hb_ne (h1.trans h2.symm)).elim
                  · simp [attachV, BAdj]
                  · simp [attachV, BAdj]
                  · exact (hb_ne (h1.trans h2.symm)).elim
                exact (baseGraph_bound hk hs hm4k hWeven hm_eq π nxt hnxt hnoCyc hexp hsp M hMdist hW_le_L
                  Q_in true hQin_ne hQin_nd hQin_ch (fun _ => ⟨hlen3, hclose⟩)).1 rfl
              · omega
            ·
              exact (baseGraph_bound hk hs hm4k hWeven hm_eq π nxt hnxt hnoCyc hexp hsp M hMdist hW_le_L
                Q_in false hQin_ne hQin_nd hQin_ch (fun h => by cases h)).2.2 rfl
                (hhd1.symm ▸ y1.1.2) (hls1.symm ▸ y2.1.2)
                (by rw [hhd1, hls1]; exact hu_eq)
          rw [hP_len_split, ← hQin_len]; omega
  ·
    have hall_inr : ∀ z ∈ P, z.isRight := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      cases hPi : P[i]'hi with
      | inr _ => rfl
      | inl _ => exfalso; exact hhas_inl ⟨⟨i, hi⟩, by simp [hPi]⟩
    have hPleT : P.length ≤ T := (hinr_chain P hP_nd hP_ch hall_inr).1
    omega
lemma disproof_params {k D A B : ℕ} (hk : 1 ≤ k) (_hD : 10 ≤ D)
    (hA : 37 * (D * k) ^ 3 ≤ A) :
    let s0 := 4 * A + B + 2000
    let s := 2 * s0 + 1
    let W := WVal s
    let m := 1 + (4 * k - 1) * (W / 2)
    2001 ≤ s ∧ 2 ∣ W ∧ 2 * (m - 1) = (4 * k - 1) * W ∧ 4 * k ≤ m ∧
    16 + 64 * B ≤ m ∧ 4 * A < m ^ 5 ∧
    D * k ≤ 8 * m ∧ 2 * (k + 1) * (2 * m + B) < m * (m - 1) ∧
    W ≤ W * (m * (m - 4 * k) + 4 * k ^ 2) / 2 := by
  intro s0 s W m
  have hs : 2001 ≤ s := by dsimp only [s, s0]; omega
  have hWeven : 2 ∣ W := by
    dsimp only [W, WVal, s]
    exact ⟨95 * s0 + 82, by ring⟩
  have hm_eq : 2 * (m - 1) = (4 * k - 1) * W := by
    dsimp only [m]
    rw [Nat.add_sub_cancel_left, ← mul_assoc, mul_comm 2 (4 * k - 1), mul_assoc, Nat.mul_div_cancel' hWeven]
  have hW_ge : 190 * s0 ≤ W := by dsimp only [W, WVal, s]; omega
  have hW2_ge : 95 * s0 ≤ W / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [show 95 * s0 * 2 = 190 * s0 by ring]; exact hW_ge)
  have hm_ge_s0 : 285 * s0 ≤ m := by
    have h4k : 3 ≤ 4 * k - 1 := by omega
    have hmul : 3 * (95 * s0) ≤ (4 * k - 1) * (W / 2) := Nat.mul_le_mul h4k hW2_ge
    have h285 : 285 * s0 = 3 * (95 * s0) := by ring
    rw [h285]; exact hmul.trans (Nat.le_add_left _ 1)
  have hs0_ge2000 : 2000 ≤ s0 := by dsimp only [s0]; omega
  have hm4k : 4 * k ≤ m := by
    have : 4 * k ≤ 3 * (4 * k - 1) := by omega
    have hW2_big : 3 ≤ W / 2 := by omega
    have := Nat.mul_le_mul_left (4 * k - 1) hW2_big
    dsimp only [m]; omega
  have hm1 : 16 + 64 * B ≤ m := by
    have : B + 2000 ≤ s0 := by dsimp only [s0]; omega
    omega
  have hm2 : 4 * A < m ^ 5 := by
    have h1 : 4 * A < m := by
      have : 4 * A < s0 := by dsimp only [s0]; omega
      omega
    have hm_le_pow : m ≤ m ^ 5 := Nat.le_self_pow (by decide) m
    omega
  have hm3 : D * k ≤ 8 * m := by
    have h1 : D * k ≤ 37 * (D * k) ^ 3 := by
      have hle_cu : D * k ≤ (D * k) ^ 3 := Nat.le_self_pow (by decide) (D * k)
      omega
    have h3 : A ≤ s0 := by dsimp only [s0]; omega
    omega
  have hm_M : 2 * (k + 1) * (2 * m + B) < m * (m - 1) := by
    have hpow_le_m : B ≤ m := by
      have : B ≤ s0 := by dsimp only [s0]; omega
      omega
    have hlhs : 2 * (k + 1) * (2 * m + B) ≤ 6 * (k + 1) * m := by
      have : 2 * m + B ≤ 3 * m := by omega
      calc 2 * (k + 1) * (2 * m + B) ≤ 2 * (k + 1) * (3 * m) := Nat.mul_le_mul_left _ this
        _ = 6 * (k + 1) * m := by ring
    have hm1_gt : 6 * (k + 1) < m - 1 := by
      have h1 : 3 * k ≤ 4 * k - 1 := by omega
      have h2 : 10 ≤ W / 2 := by omega
      have h3 : (3 * k) * 10 ≤ (4 * k - 1) * (W / 2) := Nat.mul_le_mul h1 h2
      have h4 : m - 1 = (4 * k - 1) * (W / 2) := by dsimp only [m]; omega
      omega
    have hm_pos : 0 < m := by omega
    have hmul_lt : 6 * (k + 1) * m < (m - 1) * m := Nat.mul_lt_mul_of_pos_right hm1_gt hm_pos
    rw [mul_comm (m - 1) m] at hmul_lt
    exact lt_of_le_of_lt hlhs hmul_lt
  have hW_le_L : W ≤ W * (m * (m - 4 * k) + 4 * k ^ 2) / 2 := by
    have h2 : 2 ≤ m * (m - 4 * k) + 4 * k ^ 2 := by
      have h4k2 : 4 ≤ 4 * k ^ 2 := by
        have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
        omega
      omega
    have hmul : 2 * W ≤ W * (m * (m - 4 * k) + 4 * k ^ 2) := by
      rw [mul_comm 2 W]; exact Nat.mul_le_mul_left W h2
    omega
  exact ⟨hs, hWeven, hm_eq, hm4k, hm1, hm2, hm3, hm_M, hW_le_L⟩
end Mo453558Disproof
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453558.main) := by
  classical
  rintro ⟨c, hc⟩
  let k : ℕ := max c 1
  have hk : 1 ≤ k := le_max_right c 1
  have hck : c ≤ k := le_max_left c 1
  let D : ℕ := 20_000_000
  have hD : 10 ≤ D := by decide
  have hD_ne : D ≠ 0 := by decide
  let s0 : ℕ := 4 * (37 * (D * k) ^ 3) ^ D + 65 ^ (D * k) + 2000
  let s : ℕ := 2 * s0 + 1
  let W : ℕ := Mo453558Disproof.WVal s
  let m : ℕ := 1 + (4 * k - 1) * (W / 2)
  have hA : 37 * (D * k) ^ 3 ≤ (37 * (D * k) ^ 3) ^ D := Nat.le_self_pow hD_ne _
  obtain ⟨hs, hWeven, hm_eq, hm4k, hm1, hm2, hm3, hm_M, hW_le_L⟩ :=
    Mo453558Disproof.disproof_params (A := (37 * (D * k) ^ 3) ^ D) (B := 65 ^ (D * k)) hk hD hA
  change 2001 ≤ s at hs
  change 2 ∣ W at hWeven
  change 2 * (m - 1) = (4 * k - 1) * W at hm_eq
  change 4 * k ≤ m at hm4k
  change 16 + 64 * 65 ^ (D * k) ≤ m at hm1
  change 4 * (37 * (D * k) ^ 3) ^ D < m ^ 5 at hm2
  change D * k ≤ 8 * m at hm3
  change 2 * (k + 1) * (2 * m + 65 ^ (D * k)) < m * (m - 1) at hm_M
  change W ≤ W * (m * (m - 4 * k) + 4 * k ^ 2) / 2 at hW_le_L
  have hs3 : 3 ≤ s := le_trans (by decide : 3 ≤ 2001) hs
  have hm2_ge : 2 ≤ m := le_trans (le_trans (by decide : 2 ≤ 4) (Nat.le_mul_of_pos_right 4 hk)) hm4k
  obtain ⟨π, hnoCyc, hexp, hsp⟩ := Mo453558Disproof.exists_good_config hk hD hm1 hm2 hm3
  obtain ⟨M, hMcard, hMdisj, hMdist⟩ := Mo453558Disproof.exists_distant_M π hm_M
  have hnxt_ex : ∀ i : Fin m, ∃ σ : Equiv.Perm (Mo453558Disproof.Slot m i),
      (∀ e, (σ e).1 = (π i e).1) ∧ Mo453558Disproof.IsSingleCycle σ :=
    fun i => Mo453558Disproof.exists_euler_next hm2_ge π hexp i
  let nxt : (i : Fin m) → Equiv.Perm (Mo453558Disproof.Slot m i) := fun i => Classical.choose (hnxt_ex i)
  have hnxt : ∀ i e, (nxt i e).1 = (π i e).1 := fun i => (Classical.choose_spec (hnxt_ex i)).1
  have hcyc : ∀ i, Mo453558Disproof.IsSingleCycle (nxt i) := fun i => (Classical.choose_spec (hnxt_ex i)).2
  let T : ℕ := 33 * k * W
  have hT : 1 ≤ T := by
    have hW1 : 1 ≤ W := Nat.succ_le_of_lt (Nat.add_pos_right _ (by decide))
    exact Nat.mul_pos (Nat.mul_pos (by decide) hk) hW1
  let G := Mo453558Disproof.fullGraph π nxt M s T hs3 hT
  have hGconn : G.Connected := Mo453558Disproof.fullGraph_connected hm2_ge π nxt hnxt hcyc M s T hs3 hT
  obtain ⟨S, hScard, hStrans⟩ := hc (Mo453558Disproof.GV m s M T) G hGconn
  let X0 : Finset (Fin m) :=
    S.biUnion (fun z => {(Mo453558Disproof.pairOf z).1.1, (Mo453558Disproof.pairOf z).1.2})
  have hX0_le : X0.card ≤ 2 * k := by
    calc X0.card ≤ ∑ z ∈ S, ({(Mo453558Disproof.pairOf z).1.1, (Mo453558Disproof.pairOf z).1.2} : Finset (Fin m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ S, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * S.card := by simp [mul_comm]
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 (hScard.trans hck)
  have h2k_le : 2 * k ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right k (by decide : 2 ≤ 4)) hm4k
  obtain ⟨X, hX0_sub, hXcard⟩ := Finset.exists_superset_card_eq hX0_le h2k_le
  obtain ⟨u, v, pX, hpX_path, hpX_len, hpX_avoid⟩ :=
    Mo453558Disproof.exists_long_path_avoiding hk hs3 hT hm4k hWeven hm_eq π nxt hnxt hcyc M hMcard hMdisj X hXcard
  have hpX_longest : OMA.S_mo_453558.IsLongest G pX := by
    refine ⟨hpX_path, fun u' v' q hq => ?_⟩
    have hq_le := Mo453558Disproof.fullGraph_path_length_le hk hs hm4k hWeven hm_eq π nxt hnxt hnoCyc hexp hsp M hMdist hW_le_L u' v' q hq
    change q.length + 1 ≤ W * (m * (m - 4 * k) + 4 * k ^ 2) / 2 + 2 * T at hq_le
    change pX.length + 1 = W * (m * (m - 4 * k) + 4 * k ^ 2) / 2 + 2 * T at hpX_len
    rw [← hpX_len] at hq_le
    exact Nat.le_of_succ_le_succ hq_le
  obtain ⟨z, hzS, hzp⟩ := hStrans u v pX hpX_longest
  have hz_out := hpX_avoid z hzp
  have h1 : (Mo453558Disproof.pairOf z).1.1 ∈ X :=
    hX0_sub (Finset.mem_biUnion.mpr ⟨z, hzS, by simp⟩)
  have h2 : (Mo453558Disproof.pairOf z).1.2 ∈ X :=
    hX0_sub (Finset.mem_biUnion.mpr ⟨z, hzS, by simp⟩)
  rcases hz_out with h | h
  · exact h h1
  · exact h h2
