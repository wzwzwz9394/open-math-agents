import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps69 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 2, 4, 3, 5, 6, 7], #[0, 1, 2, 4, 3, 5, 7, 6], #[0, 1, 3, 2, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 7, 6], #[0, 1, 4, 2, 3, 5, 6, 7], #[0, 1, 4, 2, 3, 5, 7, 6], #[0, 1, 3, 4, 2, 5, 6, 7], #[0, 1, 3, 4, 2, 5, 7, 6], #[0, 1, 4, 3, 2, 5, 6, 7], #[0, 1, 4, 3, 2, 5, 7, 6], #[0, 1, 2, 3, 4, 6, 5, 7], #[0, 1, 2, 3, 4, 7, 5, 6], #[0, 1, 2, 4, 3, 6, 5, 7], #[0, 1, 2, 4, 3, 7, 5, 6], #[0, 1, 3, 2, 4, 6, 5, 7], #[0, 1, 3, 2, 4, 7, 5, 6], #[0, 1, 4, 2, 3, 6, 5, 7], #[0, 1, 4, 2, 3, 7, 5, 6], #[0, 1, 3, 4, 2, 6, 5, 7], #[0, 1, 3, 4, 2, 7, 5, 6], #[0, 1, 4, 3, 2, 6, 5, 7], #[0, 1, 4, 3, 2, 7, 5, 6], #[0, 1, 2, 3, 4, 6, 7, 5], #[0, 1, 2, 3, 4, 7, 6, 5], #[0, 1, 2, 4, 3, 6, 7, 5], #[0, 1, 2, 4, 3, 7, 6, 5], #[0, 1, 3, 2, 4, 6, 7, 5], #[0, 1, 3, 2, 4, 7, 6, 5], #[0, 1, 4, 2, 3, 6, 7, 5], #[0, 1, 4, 2, 3, 7, 6, 5], #[0, 1, 3, 4, 2, 6, 7, 5], #[0, 1, 3, 4, 2, 7, 6, 5], #[0, 1, 4, 3, 2, 6, 7, 5], #[0, 1, 4, 3, 2, 7, 6, 5], #[1, 0, 5, 6, 7, 2, 3, 4], #[1, 0, 5, 7, 6, 2, 3, 4], #[1, 0, 5, 6, 7, 2, 4, 3], #[1, 0, 5, 7, 6, 2, 4, 3], #[1, 0, 5, 6, 7, 3, 2, 4], #[1, 0, 5, 7, 6, 3, 2, 4], #[1, 0, 5, 6, 7, 4, 2, 3], #[1, 0, 5, 7, 6, 4, 2, 3], #[1, 0, 5, 6, 7, 3, 4, 2], #[1, 0, 5, 7, 6, 3, 4, 2], #[1, 0, 5, 6, 7, 4, 3, 2], #[1, 0, 5, 7, 6, 4, 3, 2], #[1, 0, 6, 5, 7, 2, 3, 4], #[1, 0, 7, 5, 6, 2, 3, 4], #[1, 0, 6, 5, 7, 2, 4, 3], #[1, 0, 7, 5, 6, 2, 4, 3], #[1, 0, 6, 5, 7, 3, 2, 4], #[1, 0, 7, 5, 6, 3, 2, 4], #[1, 0, 6, 5, 7, 4, 2, 3], #[1, 0, 7, 5, 6, 4, 2, 3], #[1, 0, 6, 5, 7, 3, 4, 2], #[1, 0, 7, 5, 6, 3, 4, 2], #[1, 0, 6, 5, 7, 4, 3, 2], #[1, 0, 7, 5, 6, 4, 3, 2], #[1, 0, 6, 7, 5, 2, 3, 4], #[1, 0, 7, 6, 5, 2, 3, 4], #[1, 0, 6, 7, 5, 2, 4, 3], #[1, 0, 7, 6, 5, 2, 4, 3], #[1, 0, 6, 7, 5, 3, 2, 4], #[1, 0, 7, 6, 5, 3, 2, 4], #[1, 0, 6, 7, 5, 4, 2, 3], #[1, 0, 7, 6, 5, 4, 2, 3], #[1, 0, 6, 7, 5, 3, 4, 2], #[1, 0, 7, 6, 5, 3, 4, 2], #[1, 0, 6, 7, 5, 4, 3, 2], #[1, 0, 7, 6, 5, 4, 3, 2]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK69 : ps69.all (permOK (FixedA 61797524)) = true := by decide +kernel
namespace CheckpointKernel
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private structure PackedBits where
  value : Nat
  available : Nat
  blocks : List Nat

private def PackedBits.read (s : PackedBits) (n : Nat) : Option (Nat × PackedBits) :=
  let mask := (1 <<< n) - 1
  if n ≤ s.available then
    some (s.value &&& mask, ⟨s.value >>> n, s.available - n, s.blocks⟩)
  else
    match s.blocks with
    | [] => none
    | h :: t =>
      let needed := n-s.available
      let value := s.value ||| ((h &&& ((1 <<< needed)-1)) <<< s.available)
      some (value, ⟨h >>> needed, 1024-needed, t⟩)

private structure ReplayEncoding where
  scheme : Nat
  small : Nat
  large : Nat
  distanceBits : Nat
  countBits : Nat
  windowMask : Nat
  dictionary : Nat

private def ReplayEncoding.header (e : ReplayEncoding) (code : Nat) : Nat × Nat :=
  if e.scheme = 0 then
    if code &&& 1 = 0 then (0,1)
    else if code &&& 3 = 1 then (1,2)
    else if code = 3 then (2,3) else (3,3)
  else if e.scheme = 1 then
    if code &&& 1 = 0 then (3,1)
    else if code &&& 3 = 1 then (0,2)
    else if code = 3 then (1,3) else (2,3)
  else (code &&& 3,2)

private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
  | compressed (encoding : ReplayEncoding) (input : PackedBits) (history back pending : Nat)

private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
  | .compressed e input history back pending => do
    let put := fun (k : Nat) => ((history <<< bits) ||| k) &&& e.windowMask
    if pending = 0 then
      let (peek,_) ← input.read 3
      let (tag,hsize) := e.header peek
      let (_,input) ← input.read hsize
      if tag = 3 then
        let (copy,input) ← input.read (e.distanceBits+e.countBits)
        let back := copy &&& ((1 <<< e.distanceBits)-1)
        let pending := (copy >>> e.distanceBits)+2
        let k := (history >>> (back*bits)) &&& mask
        some (k,.compressed e input (put k) back pending)
      else
        let (data,input) ← input.read (if tag = 0 then e.small else if tag = 1 then e.large else bits)
        let k :=
          if tag = 2 then data
          else ((e.dictionary >>> ((data + if tag = 1 then 1 <<< e.small else 0)*bits)) &&& mask)
        some (k,.compressed e input (put k) 0 0)
    else
      let k := (history >>> (back*bits)) &&& mask
      some (k,.compressed e input (put k) back (pending-1))

private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv



end CheckpointKernel
namespace CheckpointReplay

private def evenOdd {α : Type} : List α → List α × List α
  | [] => ([],[])
  | [a] => ([a],[])
  | a::b::cs =>
    let (left,right) := evenOdd cs
    (a::left,b::right)

private theorem evenOdd_left {α : Type} :
    ∀ (cs : List α) x, x ∈ (evenOdd cs).1 → x ∈ cs
  | [],x,h => by simp [evenOdd] at h
  | [a],x,h => by simpa [evenOdd] using h
  | a::b::cs,x,h => by
    simp only [evenOdd,List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (evenOdd_left cs x h))

private theorem evenOdd_right {α : Type} :
    ∀ (cs : List α) x, x ∈ (evenOdd cs).2 → x ∈ cs
  | [],x,h => by simp [evenOdd] at h
  | [a],x,h => by simp [evenOdd] at h
  | a::b::cs,x,h => by
    simp only [evenOdd,List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (evenOdd_right cs x h))

private def loadBalancedAux {α : Type} (base : α) : Nat → List α → CheckpointKernel.BTree α
  | 0, cs => .leaf (cs.headD base)
  | d+1, cs =>
    let (left,right) := evenOdd cs
    .node (loadBalancedAux base d left) (loadBalancedAux base d right)

private theorem loadBalancedAux_all {α : Type} {P : α → Prop} {base : α} (hb : P base) :
    ∀ d cs, (∀ c ∈ cs, P c) → (loadBalancedAux base d cs).All P
  | 0, [], _ => hb
  | 0, c::cs, h => h c List.mem_cons_self
  | d+1, cs, h =>
    ⟨loadBalancedAux_all hb d _ (fun r hr => h r (evenOdd_left cs r hr)),
      loadBalancedAux_all hb d _ (fun r hr => h r (evenOdd_right cs r hr))⟩

private def loadBalanced (depth : Nat) : List (Nat × Nat) → Option (CheckpointKernel.BTree (Nat × Nat))
  | [] => none
  | c::cs => some (loadBalancedAux c depth (c::cs))

private theorem loadBalanced_all {P : (Nat × Nat) → Prop} {depth : Nat}
    {cs : List (Nat × Nat)} {t : CheckpointKernel.BTree (Nat × Nat)} (h : ∀ c ∈ cs, P c)
    (ht : loadBalanced depth cs = some t) : t.All P := by
  cases cs with
  | nil => simp [loadBalanced] at ht
  | cons c cs =>
    simp only [loadBalanced,Option.some.injEq] at ht
    subst t
    exact loadBalancedAux_all (h c List.mem_cons_self) depth _ h


private abbrev Clauses := CheckpointKernel.BTree (Nat × Nat)
private abbrev Patch := List (Nat × Nat × Nat)

private def replayChunk (bits mask fuel : Nat) :
    Nat → Clauses → CheckpointKernel.BitStream → Option Clauses
  | 0, t, _ => some t
  | steps+1, t, stream => do
    let (dest, stream) ← stream.next bits mask 63
    let (first, stream) ← stream.next bits mask 63
    let (clause, stream) ← CheckpointKernel.runChain bits mask 63 t stream (t.get (first-1)) fuel
    replayChunk bits mask fuel steps (t.set (dest-1) clause) stream

private theorem replayChunk_all {v bits mask fuel} :
    ∀ steps t stream out, t.All (CheckpointKernel.validCl v) →
      replayChunk bits mask fuel steps t stream = some out → out.All (CheckpointKernel.validCl v)
  | 0, t, _, out, ht, h => by
    have he : t = out := Option.some.inj h
    exact he ▸ ht
  | steps+1, t, stream, out, ht, h => by
    unfold replayChunk at h
    cases hdest : stream.next bits mask 63 with
    | none => simp [hdest] at h
    | some d =>
      rcases d with ⟨dest, stream⟩
      simp only [hdest, bind, Option.bind] at h
      cases hfirst : stream.next bits mask 63 with
      | none => simp [hfirst] at h
      | some f =>
        rcases f with ⟨first, stream⟩
        simp only [hfirst, bind, Option.bind] at h
        cases hr : CheckpointKernel.runChain bits mask 63 t stream (t.get (first-1)) fuel with
        | none => simp [hr] at h
        | some r =>
          rcases r with ⟨clause, stream⟩
          simp only [hr, bind, Option.bind] at h
          exact replayChunk_all steps _ stream out
            (t.set_all ht (dest-1) clause
              (CheckpointKernel.runChain_sound ht fuel _ _ _ _ (t.get_all ht _) hr)) h

private def applyPatch (t : Clauses) : Patch → Clauses
  | [] => t
  | (slot, clause) :: rest => applyPatch (t.set slot clause) rest

private theorem applyPatch_all {v} :
    ∀ (patch : Patch) (t : Clauses), t.All (CheckpointKernel.validCl v) →
      (∀ e ∈ patch, CheckpointKernel.validCl v e.2) →
      (applyPatch t patch).All (CheckpointKernel.validCl v)
  | [], _, ht, _ => ht
  | (slot, clause) :: rest, t, ht, hp =>
    applyPatch_all rest (t.set slot clause)
      (t.set_all ht slot clause (hp _ List.mem_cons_self))
      (fun e he => hp e (List.mem_cons_of_mem _ he))

private def checkChunk (bits mask fuel steps : Nat) (t : Clauses)
    (stream : CheckpointKernel.BitStream) (patch : Patch) : Bool :=
  match replayChunk bits mask fuel steps t stream with
  | none => false
  | some out => patch.all fun e => out.get e.1 == e.2

private theorem checkChunk_all {bits mask fuel steps t stream patch v}
    (checked : checkChunk bits mask fuel steps t stream patch = true)
    (ht : t.All (CheckpointKernel.validCl v)) :
    ∀ e ∈ patch, CheckpointKernel.validCl v e.2 := by
  unfold checkChunk at checked
  split at checked
  · contradiction
  · rename_i out he
    intro e hm
    have eq := beq_iff_eq.mp (List.all_eq_true.mp checked e hm)
    exact eq ▸ out.get_all (replayChunk_all steps t stream out ht he) e.1

private theorem empty_clause {v} (h : CheckpointKernel.validCl v (0,0)) : False := by
  obtain ⟨k,hk⟩ := h.2
  simp at hk

private def unpackLits (width mask : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, p, n => (p,n)
  | k+1, word, p, n =>
    let lit := word &&& mask
    let bit := 1 <<< (lit >>> 1)
    if lit &&& 1 = 0 then unpackLits width mask k (word >>> width) (p ||| bit) n
    else unpackLits width mask k (word >>> width) p (n ||| bit)

private def unpackEntry (slotBits litBits : Nat) (word : Nat) : Nat × Nat × Nat :=
  let slot := word &&& ((1 <<< slotBits)-1)
  let body := word >>> slotBits
  (slot, unpackLits litBits ((1 <<< litBits)-1) (body &&& 63) (body >>> 6) 0 0)

end CheckpointReplay

open CheckpointReplay

private def c69_n12_n28input : List Nat := [0xa1020e0000215000040a8000805800100700021110004026000814200100940020c040040888008103001044100201420040184008044801002300211010040212008040c0100418020060804202100800c20100224020c004041100808028101001820204084040050808, 0x3010020222004200c008081801022080200a100400c2008402401004480210030040806008008c010440402100480401090084006010040c02004180400608084021010404202001840420048080089010300102044020400a04084020810204102001820420084080810810, 0x4240410018080103010010602048020401104080060810402102040420400184082004810040902001120406002080880410014082080410404082080030410401082010210400142081c000082a0001015000200b000400e00083020010444002009800405080080250010, 0x54000405400080540010054002005800400700081810010222002004c004028400802280100250020301004050200804440104018020103004010600808820100284020030804100900808120100224020801804040300800460102402020440404014080820090100412020, 0x80180804030100046020240204044040801408102009020041204004240810018100103020010604048020801104100060820402104040420800184102004820040904001120806002100880420014084080410804082100030420401084010210800142101c000103400020, 0x80121006002200880440014088080411010042201c00020340004054000805400100540020054004005800800700101810020222004004c008028401002280200250040301008050201004440204018040103008010601008820200284040030808100901008120200224040, 0x7000100d00020150004015000801500100150020016004001c0080604010088802001300400a1008008a01000940200c040401408080111010100602008820400284080030810100902020060402402080440410014082020090404006080480210011042000608404021080, 0x42440100188000831002401200404240001848008105000810a0000a1400d0004015000800a801000a80200c080401110080026010014202001140400c040804018100103020010604008820800184100044820014084002090800212100800c20001844008804800060900, 0x2018800023100120120022024000a048010049000109200400640048028001105002010a00202140080128001025000c006004020c00204180001830020086000810c002a004000b00801810100222020008a04006020800a041000418200030840100908008121000412200, 0x4042100408420009084000610840022100204420020884002110800122102002420080484004090800412100042421a002002a004002a008000b01001810200222040004c0800114100012820018084002810800222100200c200041840022088010091000112200400c400, 0x1841080088201011040102208002441000188210009040081208008241000848200049040800a080201410008282000850428001081400210440042044008402801080300210090042011008408101080420210202042000c0840204108010821000904200060842002108, 0x4048100409020009204000640840028100205020020a040021408001281020030200806040040c08004181000430214001041800208140041022008201401040180208048041040808201101040810208042041020208200441040018208040841004108200421040024208, 0x400206002040c00208180009030800106040020c04004180100830008106000820c00084182800408300081028010204402040280408030081009010210102041020408044081020410201082040808408011081000610201022040104408010881000910200062042002408, 0x50006006000c01200180140030018006100800c10100181020030044006001800c20080180810030042006001400c20040181008030101006002200c000c0184004030200806008100c00820180084030001806100080c10010180202030020406000480c00030184001030, 0x10100a00220142002028100405004080a00410140042028002405000180a10008141001028020205002040a00048140003028400105040020a00204140020828000905080010a04002140400428004085000210a0c0000c14000181800030440006028000c08800180880030, 0x204121000424100084800810900082121000224080044808008900081120c000141400028180005044000a02800140880028088005005000a00600140120028014005001800a10080141010028102005004400a00180142008028081005004200a001401420040281008050, 0x41240c000241400048180009044001202800240880048088009005001200600240120048014009001801210080241010048102009000c01210040240408048021009000a012100202408040480808090011012100102408020480204090020812002102420010482002090, 0x88024009004800a009000c01202040240088048003009008101200820240084048002809010081201010240102048000c090100412004082400410480042090000c120080424008084800810900006120080224002044800208900021120001224040024800804900040920, 0xa044040208804041100408220011044000608808021100204220020844002108800061100402220040444004088800091100006220080244002048800209100021220001244040028800805100040a20300024050004811000900a00120220024014004804400900280120, 0x40028401005080040a100041420004284000250820006101000c20100184004030800206100020c200021840c000880c00110140022044004402800880880110050022011004400a008800c01100440220048044005008800601101020220044044020408802081100210220, 0x2808400301082010210202042020408400881080030210401042010208401041080108210005042080108404021080404210040842001108400061082002210100442004088400411080042210000c420800484080090802012100202420020484000490800032104001420, 0x10828000305010010a00402140040428004085000090a04001140400228010045000408a00041140004228000245004004a0010094000812800042501800210280042030008409001080a002102200420140084044010802802100880420050084006010802202100240420, 0x6000280a000500c000a02400140280028088005008800a0050014011002800a005000c00a00440140048028005005000600a04020140404028040805001100a00060140802028020405002080a0021014000a028100205008040a00808140081028002205001020a00104140, 0x82048008409000281204008240201048020209002041200088240800848040109001021200104240010848000309020011202002240080448008089000091204001240400248010049000409200041240004248000249020005201000a40100148004029000205200010a40, 0x8028800205100020a200021440800188040031004006200100c400081880c0009014001201800240480048050009011001200a00240220048014009004401200280240030048011009001201200140240018048100809010101201020240044048001809020081200810240, 0x4808800501102010220202044020408800881100030220401044010208801041100108220005044080108804021100204220008844000308810011100802220020444002088800211100006220400244040048801009100101220010244000248800019102000a202001440, 0x201030020206002040c00088180800830040106001020c00104180010830100086010010c00402180020430080046000408c00041180800130040026000204c0300044050008806001101200220140044044008802801100880220050044011008800a011000c02200440440, 0x80025008004a00040940004128080015004002a000205403000180500030060006012000c02200180140030044006002800c00880180050030006006002200c00140180018030100806010100c01020180044030001806020080c00810180082030008406000280c04008180, 0x44005004400a00280140088028005005000600a00220140014028001805010080a01010140102028004405000180a02008140081028008205000840a00028140400828020105002020a00204140008828080085004010a00082140008428080045008008a002011400102280, 0x80409008081200810240006048080209002041200208240021048000a09010021200404240040848001109010011200802240020448002089000211202001240200248008049000409202000a40200148080019000403200020640300028050005006000a012001401400280, 0x54032480406448080c83010192022032044406400a80c90030191006032180206424040ca0088190411032801206420240c800a8190007032c00120140024018004804800900500120110024011004800a0090022012001402400180480088090009012000a024000c0480, 0x410105212020a50044148208829400905210120a4100c1480058299800033180006708000cc480019c080033410006461000c84a00194220032824006484800c81300190160032842006418400ca0480191808032811006442200ca0140192104032410806442100c804a019, 0x124005212800a5088014a090029212005204c00a4058014a108029061005281200a40940148c04029408805221100a500a0149082029208405221080a441101480a2029009405200a80a49008148901029060205240440a40888148805029002a052400c0a44018148600829, 0x60209240441240888248805049002a092400c124401824860084941010921202125004424820884940090921012124041424800a84904030920016124001c24cc00029a40005318000a7080014c900029860005382000a6840014c480029c08005341000a64200148c20029, 0x8c000932400126180024d080049890009341001264200248c2004912400921280125088024a090049212009204c0124058024a108049061009281201240940248c040494088092211012500a02490820492084092210812441102480a2049009409200a81249008248901049, 0x4088112211022500a04490820892084112210822441104480a2089009411200a82249008448901089060211240442240888448805089002a112400c224401844860088941011121202225004444820888940091121012224041444800a88904031120016226600024d200049, 0x60222240444440888888805111002a222400c444401888860091141012221202445004488820891140092221012444041488800a91104032220016444001c888c2008912401121280225088044a090089212011204c0224058044a108089061011281202240940448c04089, 0xa4002238400446480088c300111890022341004464200888c2011112402221280445088088a090111212022204c0444058088a108111061022281204440940888c041114088222211044500a08890821112084222210844441108880a2111009422200a84449008888901111, 0x18084228110844422108a01421121044224108844421108882221101444220128844015108920121112024220c048448089088111211100a422005484480190888032110c0142282028442405088208a1140094221012844041508800aa1104034220016844001d08cc00111, 0x100682218030450406088480c11401182208230450026088404c110105822002b044100e088005c1100078233000846900108c60021192004230c00846240108c84021118404222480844250108a1102114120422424084409810880b021142104220c208450241088128211, 0x70c2308104449020884a041142208228241044848208813041101608228421044184208a04841102508223011045022208884441140288224209044821208884241110448220289044025208802a41124028222405044180a0890114110222822201504400aa089003411, 0x2500c23010185022030884406140280c24208184821030884206110440c20288184025030802a06124020c22404184180830901106102220c2201418400a830900306110060c21802185040430848086140110c20822185002430840486101050c2002a184100c308005861, 0xc011428202284240450a0088a10411142801228420245080828a100151420806284002c5080038a1a4000c38400186480030c300061c1000c34200187020030d04006190800c2308018449003084a006142200c28240184848030813006101600c28420184184030a048061, 0x18401422480284250050a1100a14120142424028409805080b00a142101420c2028502405081280a118081428110284422050a0140a12104142410828442105088220a10144142012828401505092010a112021420c0428480885081110a1100a142005428480185088030a1, 0x18081828110304422060a0140c12104182410830442106088220c10144182012830401506092010c112021820c0430480886081110c1100a182005430480186088030c10c011828202304240460a0088c10411182801230420246080828c100151820806304002c6080038c1, 0x40886028050c04841180802a30124026022404c04180980901130102226022014c0480198088033010c016021202c050045808208b014009602002ac04100d808005b0118401822480304250060a1100c14120182424030409806080b00c142101820c2030502406081280c1, 0x602a024045404088a808805501002aa02400d404401a80a080d010901a028023404104680a004d010809a02020b4040056808201d01000ba033000c06900180c600301c2006032400c06180180e080301a1006031200c07020180d04030190806028240c04184180a048301, 0x809c02020b8040057008201e01000bc02000f806600280d2005018c00a032401406180280d080501a080a032101404490280a1105014120a0204c1404058280a1085014090a0204a1404602280a0445011088a02805140484128090425011084a020129404900a808901501, 0x2120c0204c1804058300a1086010610c0281218040943008c046014088c02211180500a30090826012084c02210980441130080a26010094c0200a9804900b0089016010602c024045804088b008805601002ac02400d804401b00a080e010901c028023804104700a004e01, 0x20040d220081a4041034804206900440d200281a4800834880106904020d200441a4002834a00086908010d208021a4040434800886900090d200061a6600300d2006018c00c032401806180300d0806018900c0341018064203008c206011240c021281805088300a090601, 0x88000d230001a610003492000690c000d304001a5080034830006981000d282001a4840034848006980800d281001a4820034884006910400d210801a409003480a006940200d240401a4018034a00806904100d201201a4014034a00406910080d210101a40220348014069, 0x6015280202a410405481080a9009015200a02a500205488040a9080815201102a400a05490020a9100415202082a402105480220a9001415240042a440085482010a9002215200142a500045484008a9040115200222a400245480028a9000315380001a6800034c800069, 0x44192002832480086488010c904021920044324002864a0008c90801192080232404046480088c90009192000a324000c648c000a9240015218002a448005483000a9210015212002a482005488400a9104015210802a409005480a00a9402015240402a408805480900a9, 0x42001922400324180064a0800c92100192120032502006490400c91080192208032421006481200c90140192804032480806481100c9012019200c032500406482080c902101920120324014064a0040c91008192101032402206480140c92004192200832404106480420c9, 0x24006230400c45080188890031181006221200c46020188904031108406228040c44808188803031104106220420c44014188a00431110086221010c44022188801431100146224004c444009888201311000a622000cc450005888400b110101622300032490006486000c9, 0x2080a22210144441028884205110240a22404144408828880305114010a22082144408428880485110050a22801144440228884045110088a22005144440128880225110014a224005444400a8882015110202a2200154442006888200d110011a220013447000188d000311, 0x410c22042184402430880286114008c22201184420230880446110028c22400984404130880226110014c224005844400b0882016110202c220045844002b088400e110401c2202038440047088004e110005c22000784460028892005110c00a2224014441802888480511, 0x141c2400438440087082010e102021c2004438400287080030e140011c2100238410047080808e100111c2001238400147080018e11800c22480184430030889006110600c22420184424030890406111040c22108184405030890106110220c220241844018308a008611, 0x202e020045c04001b808080f0124001c28400384180070a0800e110801c2208038421007081200e101401c2804038480807081100e101201c200c038500407082080e102101c20120384014070a0040e110081c2011038400a07090020e110041c2020838402107080220e1, 0x20001d220003a420007482000e902001d202003a402007480200e900201d200203a400207480020e900021d200023a7000380d0007019000e030801c06080380c0807012100e030101c04820380a0107012020e020241c04018380a0087010084e024005c04400b808201701, 0x4028080005000000a000400c04040180408030001006020000c020001800000334c1c416983842d307045a60e02a000388a0007112000e222001c4420038882007110200e220201c4402038880207110020e220021c4400238880027110002e220003c46000074a0000e9, 0x404048040809000101202000240200048000009000400e020601c020c038001807010200e010401c0008038080807008100e020001c001c028083005000600a010a0140014028082005008400a0008014040c028041805000300a02040140208028001005010100a0102014, 0x4000d804001b0000036000606402080c80010190101032010206400040c80400190000032000403c040407808000f000201a0202034020406800080d010001a0000034000c05804100b0081016000202c040005804000b00040120106024000c04808100900820120004024, 0x40425804004b0003092020412402082480010490101092010212400042480400490004086020610c020c2180018430102086010410c00082180808430081086020010c0200218000043000206e01020dc00041b8080037000206201020c400041880400310000062000206c, 0x40498087893008f126021c24c0238498046893010c126021624c002c498085093008a126001424c02244980440930087126000e24c04184980430930105126010a24c00144980420930083126010424c00084980808930081126000224c02004980000930003096010412c, 0x2084c80808990081132000226402004c8000099000612e010a25c00144b8042097010312e000625c04084b8041097000212e010225c02004b8000097000712a010c25402144a8002895008412a0206254020c4a8001895008212a000425402044a8000895008012a0000254, 0x84d808089b0081136000226c02004d800009b0012132022226400444c80480990010132021e26404384c8046899010c1320118264042c4c8045899010a132011426402244c80440990107132010e26404184c80828990085132000a26402104c808189900831320006264, 0x2284e804489d008813a010e27404184e804309d000613a020a27402144e800289d008413a0106274000c4e804109d010113a010227400044e804009d000013a001226c02204d800409b0107136010e26c04184d804309b0006136010a26c02104d808189b0083136010426c, 0x41c4f804389f000713e020c27c02184f800309f008513e000a27c02104f808189f008313e000627c04084f804109f000213e020227c02044f800089f008013e000027c00404e808789d008f13a021c27402384e800709d008d13a021827402304e808589d008b13a0214274, 0x709f010d13e011827c022c4f804509f000a13e021227c02244f808409f008813e001027c]


namespace CheckpointCase_c69_n12_n28
private def coreWords_0 : List Nat := [0x3c00b00043, 0x6400b00043, 0x3c00d00043, 0x4c00f00043, 0x6c01300043, 0x6c01900043, 0x44009000c3, 0x3c00d000c3, 0x7400d000c3, 0x4400f000c3, 0x4c00700143, 0x5400700143, 0x5400b00143, 0x7401500143, 0x44009001c3, 0x5400d001c3, 0x4c011001c3, 0x54011001c3, 0x6c013001c3, 0x6400b00243, 0x6401100243, 0x6c01900243, 0x5400f002c3, 0x64015002c3, 0x5400f00343, 0x7401500343, 0x4c011003c3, 0x54011003c3, 0x6401500443, 0x7401900543, 0x7401b00643, 0xbc02b00843, 0xe402b00843, 0xfc02b00843, 0xbc02d00843, 0xec02d00843, 0xfc02d00843, 0xcc02f00843, 0xec03300843, 0xec03900843, 0xc4029008c3, 0xfc029008c3, 0xbc02d008c3, 0xf402d008c3, 0xfc02d008c3, 0xc402f008c3, 0xcc02700943, 0xd402700943, 0xfc02700943, 0xd402b00943, 0xfc02b00943, 0xf403500943, 0xc4029009c3, 0xec029009c3, 0xfc029009c3, 0xd402d009c3, 0xfc02d009c3, 0xcc031009c3, 0xd4031009c3, 0xec033009c3, 0xe402b00a43, 0xfc02b00a43, 0xe403100a43, 0xec03900a43, 0xd402f00ac3, 0xe403500ac3, 0xd402f00b43, 0xf403500b43, 0xf403b00b43, 0xcc03100bc3, 0xd403100bc3, 0xe403500c43, 0xf403900d43, 0xf403b00e43, 0x13c04b01043, 0x16404b01043, 0x17c04b01043, 0x13c04d01043, 0x16c04d01043, 0x17c04d01043, 0x14c04f01043, 0x16c05301043, 0x16c05901043, 0x144049010c3, 0x15c049010c3, 0x17c049010c3, 0x13c04d010c3, 0x17404d010c3, 0x17c04d010c3, 0x14404f010c3, 0x15c04f010c3, 0x174057010c3, 0x14c04701143, 0x15404701143, 0x17c04701143, 0x15404b01143, 0x15c04b01143, 0x17c04b01143, 0x15c05301143, 0x17405501143, 0x17405701143, 0x144049011c3, 0x16c049011c3, 0x17c049011c3, 0x15404d011c3, 0x16c04d011c3, 0x17c04d011c3, 0x14c051011c3, 0x154051011c3, 0x16c053011c3, 0x15c04b01243, 0x16404b01243, 0x17c04b01243, 0x16405101243, 0x16c05701243, 0x16c05901243, 0x15404f012c3, 0x15c04f012c3, 0x164055012c3, 0x15404f01343]
private def coreWords_1 : List Nat := [0x17405501343, 0x17405b01343, 0x14c051013c3, 0x154051013c3, 0x15c053013c3, 0x16405501443, 0x16c057014c3, 0x17405901543, 0x17405b015c3, 0x17405b01643, 0x1bc06b01843, 0x1e406b01843, 0x1fc06b01843, 0x1bc06d01843, 0x1ec06d01843, 0x1fc06d01843, 0x1cc06f01843, 0x1ec07301843, 0x1ec07901843, 0x1c4069018c3, 0x1dc069018c3, 0x1fc069018c3, 0x1bc06d018c3, 0x1f406d018c3, 0x1fc06d018c3, 0x1c406f018c3, 0x1dc06f018c3, 0x1f4077018c3, 0x1cc06701943, 0x1d406701943, 0x1fc06701943, 0x1d406b01943, 0x1dc06b01943, 0x1fc06b01943, 0x1dc07301943, 0x1f407501943, 0x1f407701943, 0x1c4069019c3, 0x1ec069019c3, 0x1fc069019c3, 0x1d406d019c3, 0x1ec06d019c3, 0x1fc06d019c3, 0x1cc071019c3, 0x1d4071019c3, 0x1ec073019c3, 0x1dc06b01a43, 0x1e406b01a43, 0x1fc06b01a43, 0x1e407101a43, 0x1ec07701a43, 0x1ec07901a43, 0x1d406f01ac3, 0x1dc06f01ac3, 0x1e407501ac3, 0x1d406f01b43, 0x1f407501b43, 0x1f407b01b43, 0x1cc07101bc3, 0x1d407101bc3, 0x1dc07301bc3, 0x1e407501c43, 0x1ec07701cc3, 0x1f407901d43, 0x1f407b01dc3, 0x1f407b01e43, 0x27c08b02043, 0x27c08d02043, 0x24c08f02043, 0x26c09302043, 0x26c09902043, 0x27c089020c3, 0x27c08d020c3, 0x24408f020c3, 0x25c08f020c3, 0x274097020c3, 0x27c08702143, 0x27c08b02143, 0x25c09302143, 0x27409502143, 0x27409702143, 0x27c089021c3, 0x27c08d021c3, 0x24c091021c3, 0x254091021c3, 0x26c093021c3, 0x27c08b02243, 0x26409102243, 0x26c09702243, 0x26c09902243, 0x25408f022c3, 0x25c08f022c3, 0x264095022c3, 0x25408f02343, 0x27409502343, 0x27409b02343, 0x24c091023c3, 0x254091023c3, 0x25c093023c3, 0x26409502443, 0x26c097024c3, 0x27409902543, 0x27409b025c3, 0x27409b02643, 0x2bc0ad02843, 0x2ec0b302843, 0x2bc0ad028c3, 0x2fc0a702943, 0x2d40ab02943, 0x2dc0ab02943, 0x2dc0b302943, 0x2d40ad029c3, 0x2cc0b1029c3, 0x2ec0b3029c3, 0x2dc0ab02a43, 0x2e40ab02a43, 0x2fc0ab02a43, 0x2ec0b902a43, 0x2dc0af02ac3, 0x2e40b502ac3]
private def coreWords_2 : List Nat := [0x2d40af02b43, 0x2f40b502b43, 0x2f40bb02b43, 0x2dc0b302bc3, 0x2e40b502c43, 0x2f40b902d43, 0x2f40bb02dc3, 0x33c0cb03043, 0x3640cb03043, 0x36c0cd03043, 0x33c0cd030c3, 0x3740cd030c3, 0x3740d7030c3, 0x34c0c703143, 0x37c0c703143, 0x3540cb03143, 0x35c0cb03143, 0x36c0cd031c3, 0x37c0cd031c3, 0x34c0d1031c3, 0x35c0cb03243, 0x36c0d703243, 0x36c0d903243, 0x35c0cf032c3, 0x3740d503343, 0x3740db03343, 0x3540d1033c3, 0x36c0d7034c3, 0x3e40eb03843, 0x3fc0eb03843, 0x3bc0ed03843, 0x3ec0ed03843, 0x3fc0ed03843, 0x3ec0f903843, 0x3dc0e9038c3, 0x3fc0e9038c3, 0x3f40ed038c3, 0x3fc0ed038c3, 0x3dc0ef038c3, 0x3f40f7038c3, 0x3fc0e703943, 0x3d40eb03943, 0x3fc0eb03943, 0x3dc0f303943, 0x3f40f503943, 0x3f40f703943, 0x3c40e9039c3, 0x3ec0e9039c3, 0x3fc0e9039c3, 0x3d40ed039c3, 0x3fc0ed039c3, 0x3ec0f3039c3, 0x3dc0eb03a43, 0x3fc0eb03a43, 0x3e40f103a43, 0x3ec0f703a43, 0x3ec0f903a43, 0x3d40ef03ac3, 0x3dc0ef03ac3, 0x3d40ef03b43, 0x3f40f503b43, 0x3f40fb03b43, 0x3d40f103bc3, 0x3ec0f703cc3, 0x3f40f903d43, 0x3f40fb03dc3, 0xab028400b00044, 0xad028400d00044, 0xaf028400f00044, 0xb3028401300044, 0xb9028401900044, 0xa9028c009000c4, 0xad028c00d000c4, 0xaf028c00f000c4, 0xb1028c011000c4, 0xbd028c01d000c4, 0xa7029400700144, 0xab029400b00144, 0xb3029401300144, 0xb5029401500144, 0xbd029401d00144, 0xa9029c009001c4, 0xad029c00d001c4, 0xb1029c011001c4, 0xb5029c015001c4, 0xab02a400b00244, 0xb902a401900244, 0xb502ac015002c4, 0xb902ac019002c4, 0xb502b401500344, 0xb502bc015003c4, 0xb302c401300444, 0xb502c401500444, 0xb902c401900444, 0xbb02cc01b004c4, 0xb902d401900544, 0xbd02e401d00644, 0xcb030400b00044, 0xcd030400d00044, 0xd3030401300044, 0xd9030401900044, 0xc9030c009000c4, 0xcd030c00d000c4, 0xcf030c00f000c4, 0xd1030c011000c4, 0xdd030c01d000c4, 0xc7031400700144, 0xcb031400b00144, 0xd3031401300144, 0xd5031401500144, 0xdd031401d00144, 0xc9031c009001c4, 0xcd031c00d001c4, 0xd1031c011001c4, 0xd3031c013001c4, 0xd5031c015001c4, 0xcb032400b00244, 0xd1032401100244, 0xd9032401900244, 0xd5032c015002c4]
private def coreWords_3 : List Nat := [0xd9032c019002c4, 0xd5033401500344, 0xdb033401b00344, 0xd5033c015003c4, 0xd3034401300444, 0xd5034401500444, 0xd9034401900444, 0xd9035401900544, 0xdb036401b00644, 0xdd036401d00644, 0xeb038400b00044, 0xed038400d00044, 0xef038400f00044, 0xf3038401300044, 0xf9038401900044, 0xe9038c009000c4, 0xed038c00d000c4, 0xef038c00f000c4, 0xf1038c011000c4, 0xfd038c01d000c4, 0xe7039400700144, 0xeb039400b00144, 0xf3039401300144, 0xf5039401500144, 0xfd039401d00144, 0xe9039c009001c4, 0xed039c00d001c4, 0xf1039c011001c4, 0xf3039c013001c4, 0xf5039c015001c4, 0xeb03a400b00244, 0xf103a401100244, 0xf903a401900244, 0xf503ac015002c4, 0xf903ac019002c4, 0xf503b401500344, 0xfb03b401b00344, 0xfd03b401d00344, 0xf503bc015003c4, 0xf303c401300444, 0xf503c401500444, 0xf903c401900444, 0xf903d401900544, 0xfb03e401b00644, 0xfd03e401d00644, 0x4b010402b00844, 0x4d010402d00844, 0x4f010402f00844, 0x53010403300844, 0x59010403900844, 0x5b010403b00844, 0x5f010403f00844, 0x49010c029008c4, 0x4f010c02f008c4, 0x51010c031008c4, 0x5d010c03d008c4, 0x5f010c03f008c4, 0x47011402700944, 0x4b011402b00944, 0x53011403300944, 0x55011403500944, 0x5d011403d00944, 0x5f011403f00944, 0x49011c029009c4, 0x51011c031009c4, 0x53011c033009c4, 0x55011c035009c4, 0x5b011c03b009c4, 0x5f011c03f009c4, 0x4b012402b00a44, 0x51012403100a44, 0x59012403900a44, 0x5b012403b00a44, 0x5f012403f00a44, 0x4f012c02f00ac4, 0x55012c03500ac4, 0x59012c03900ac4, 0x5f012c03f00ac4, 0x4f013402f00b44, 0x55013403500b44, 0x5b013403b00b44, 0x5d013403d00b44, 0x5f013403f00b44, 0x51013c03100bc4, 0x53013c03300bc4, 0x55013c03500bc4, 0x53014403300c44, 0x55014403500c44, 0x59014403900c44, 0x5b014c03b00cc4, 0x59015403900d44, 0x5d015403d00d44, 0x5b016403b00e44, 0x5d016403d00e44, 0x5d016c03d00ec4, 0x6b018402b00844, 0x6f018402f00844, 0x79018403900844, 0x7b018403b00844, 0x7f018403f00844, 0x69018c029008c4, 0x6f018c02f008c4, 0x71018c031008c4, 0x7d018c03d008c4, 0x7f018c03f008c4, 0x67019402700944, 0x6b019402b00944, 0x73019403300944, 0x75019403500944, 0x7d019403d00944, 0x7f019403f00944, 0x69019c029009c4, 0x6d019c02d009c4, 0x71019c031009c4, 0x73019c033009c4, 0x75019c035009c4, 0x7b019c03b009c4, 0x7f019c03f009c4, 0x7101a403100a44, 0x7901a403900a44]
private def coreWords_4 : List Nat := [0x7b01a403b00a44, 0x7f01a403f00a44, 0x6f01ac02f00ac4, 0x7501ac03500ac4, 0x7901ac03900ac4, 0x7f01ac03f00ac4, 0x6f01b402f00b44, 0x7501b403500b44, 0x7b01b403b00b44, 0x7d01b403d00b44, 0x7f01b403f00b44, 0x7101bc03100bc4, 0x7301bc03300bc4, 0x7501bc03500bc4, 0x7301c403300c44, 0x7501c403500c44, 0x7901c403900c44, 0x7b01cc03b00cc4, 0x7901d403900d44, 0x7d01d403d00d44, 0x7b01e403b00e44, 0x7d01e403d00e44, 0x7d01ec03d00ec4, 0x8f020402f00844, 0x99020403900844, 0x9b020403b00844, 0x9f020403f00844, 0x8f020c02f008c4, 0x91020c031008c4, 0x9d020c03d008c4, 0x9f020c03f008c4, 0x93021403300944, 0x9d021403d00944, 0x9f021403f00944, 0x91021c031009c4, 0x93021c033009c4, 0x95021c035009c4, 0x9b021c03b009c4, 0x9f021c03f009c4, 0x91022403100a44, 0x99022403900a44, 0x9b022403b00a44, 0x9f022403f00a44, 0x8f022c02f00ac4, 0x95022c03500ac4, 0x99022c03900ac4, 0x9f022c03f00ac4, 0x8f023402f00b44, 0x9b023403b00b44, 0x9d023403d00b44, 0x9f023403f00b44, 0x91023c03100bc4, 0x93023c03300bc4, 0x95023c03500bc4, 0x93024403300c44, 0x95024403500c44, 0x99024403900c44, 0x9b024c03b00cc4, 0x99025403900d44, 0x9d025403d00d44, 0x9b026403b00e44, 0x9d026403d00e44, 0x9d026c03d00ec4, 0xad028404d01044, 0xaf028404f01044, 0xb3028405301044, 0xbb028405b01044, 0xa9028c049010c4, 0xad028c04d010c4, 0xaf028c04f010c4, 0xb1028c051010c4, 0xb7028c057010c4, 0xa7029404701144, 0xb3029405301144, 0xb5029405501144, 0xb7029405701144, 0xa9029c049011c4, 0xb1029c051011c4, 0xb3029c053011c4, 0xb5029c055011c4, 0xbb029c05b011c4, 0xab02a404b01244, 0xb702a405701244, 0xb902a405901244, 0xbb02a405b01244, 0xaf02ac04f012c4, 0xb502ac055012c4, 0xb702ac057012c4, 0xb902ac059012c4, 0xaf02b404f01344, 0xb502b405501344, 0xbb02b405b01344, 0xb102bc051013c4, 0xb302bc053013c4, 0xb502bc055013c4, 0xb702bc057013c4, 0xb502c405501444, 0xb902c405901444, 0xb702cc057014c4, 0xbb02cc05b014c4, 0xb902d405901544, 0xbd02d405d01544, 0xbb02dc05b015c4, 0xbb02e405b01644, 0xcf030404f01044, 0xd3030405301044, 0xdb030405b01044, 0xc9030c049010c4, 0xcd030c04d010c4, 0xcf030c04f010c4, 0xd1030c051010c4, 0xd7030c057010c4, 0xc7031404701144, 0xcb031404b01144, 0xd3031405301144, 0xd5031405501144, 0xd7031405701144, 0xc9031c049011c4, 0xd1031c051011c4, 0xd3031c053011c4]
private def coreWords_5 : List Nat := [0xd5031c055011c4, 0xdb031c05b011c4, 0xcb032404b01244, 0xd1032405101244, 0xd7032405701244, 0xd9032405901244, 0xdb032405b01244, 0xcf032c04f012c4, 0xd5032c055012c4, 0xd7032c057012c4, 0xd9032c059012c4, 0xd5033405501344, 0xdb033405b01344, 0xd1033c051013c4, 0xd3033c053013c4, 0xd5033c055013c4, 0xd7033c057013c4, 0xd3034405301444, 0xd5034405501444, 0xd9034405901444, 0xd7034c057014c4, 0xdb034c05b014c4, 0xd9035405901544, 0xdd035405d01544, 0xdb035c05b015c4, 0xdb036405b01644, 0xdd036c05d016c4, 0xeb038404b01044, 0xed038404d01044, 0xef038404f01044, 0xf3038405301044, 0xf9038405901044, 0xfb038405b01044, 0xff038405f01044, 0xe9038c049010c4, 0xed038c04d010c4, 0xef038c04f010c4, 0xf1038c051010c4, 0xf7038c057010c4, 0xfd038c05d010c4, 0xff038c05f010c4, 0xe7039404701144, 0xeb039404b01144, 0xf3039405301144, 0xf5039405501144, 0xf7039405701144, 0xfd039405d01144, 0xff039405f01144, 0xe9039c049011c4, 0xf1039c051011c4, 0xf3039c053011c4, 0xf5039c055011c4, 0xfb039c05b011c4, 0xff039c05f011c4, 0xeb03a404b01244, 0xf103a405101244, 0xf703a405701244, 0xf903a405901244, 0xfb03a405b01244, 0xff03a405f01244, 0xef03ac04f012c4, 0xf503ac055012c4, 0xf703ac057012c4, 0xf903ac059012c4, 0xff03ac05f012c4, 0xef03b404f01344, 0xf503b405501344, 0xfb03b405b01344, 0xfd03b405d01344, 0xff03b405f01344, 0xf103bc051013c4, 0xf303bc053013c4, 0xf503bc055013c4, 0xf703bc057013c4, 0xf303c405301444, 0xf503c405501444, 0xf903c405901444, 0xf703cc057014c4, 0xfb03cc05b014c4, 0xf903d405901544, 0xfd03d405d01544, 0xfb03dc05b015c4, 0xfd03dc05d015c4, 0xfb03e405b01644, 0xfd03e405d01644, 0xfd03ec05d016c4, 0xab028406b01844, 0xaf028406f01844, 0xb3028407301844, 0xb9028407901844, 0xa9028c069018c4, 0xad028c06d018c4, 0xaf028c06f018c4, 0xb1028c071018c4, 0xb7028c077018c4, 0xbd028c07d018c4, 0xbf028c07f018c4, 0xab029406b01944, 0xb3029407301944, 0xb5029407501944, 0xb7029407701944, 0xbd029407d01944, 0xa9029c069019c4, 0xb1029c071019c4, 0xb3029c073019c4, 0xb5029c075019c4, 0xb102a407101a44, 0xb702a407701a44, 0xb902a407901a44, 0xbb02a407b01a44, 0xbf02a407f01a44, 0xaf02ac06f01ac4, 0xb502ac07501ac4, 0xb702ac07701ac4, 0xb902ac07901ac4, 0xbf02ac07f01ac4, 0xaf02b406f01b44, 0xb502b407501b44, 0xbb02b407b01b44, 0xbd02b407d01b44]
private def coreWords_6 : List Nat := [0xbf02b407f01b44, 0xb102bc07101bc4, 0xb302bc07301bc4, 0xb502bc07501bc4, 0xb702bc07701bc4, 0xb302c407301c44, 0xb502c407501c44, 0xb902c407901c44, 0xb702cc07701cc4, 0xbb02cc07b01cc4, 0xbd02d407d01d44, 0xbb02dc07b01dc4, 0xbd02dc07d01dc4, 0xbb02e407b01e44, 0xbd02e407d01e44, 0xbd02ec07d01ec4, 0xcb030406b01844, 0xcf030406f01844, 0xd3030407301844, 0xd9030407901844, 0xdb030407b01844, 0xdf030407f01844, 0xc9030c069018c4, 0xcd030c06d018c4, 0xcf030c06f018c4, 0xd1030c071018c4, 0xd7030c077018c4, 0xdd030c07d018c4, 0xdf030c07f018c4, 0xcb031406b01944, 0xd5031407501944, 0xd7031407701944, 0xdd031407d01944, 0xdf031407f01944, 0xc9031c069019c4, 0xd1031c071019c4, 0xd3031c073019c4, 0xd5031c075019c4, 0xdb031c07b019c4, 0xdf031c07f019c4, 0xd1032407101a44, 0xd7032407701a44, 0xd9032407901a44, 0xdb032407b01a44, 0xdf032407f01a44, 0xcf032c06f01ac4, 0xd5032c07501ac4, 0xd7032c07701ac4, 0xd9032c07901ac4, 0xdf032c07f01ac4, 0xcf033406f01b44, 0xd5033407501b44, 0xdb033407b01b44, 0xdd033407d01b44, 0xdf033407f01b44, 0xd1033c07101bc4, 0xd3033c07301bc4, 0xd5033c07501bc4, 0xd7033c07701bc4, 0xd3034407301c44, 0xd5034407501c44, 0xd9034407901c44, 0xd7034c07701cc4, 0xdb034c07b01cc4, 0xd9035407901d44, 0xdd035407d01d44, 0xdb035c07b01dc4, 0xdd035c07d01dc4, 0xdb036407b01e44, 0xdd036407d01e44, 0xdd036c07d01ec4, 0xef038406f01844, 0xf3038407301844, 0xf9038407901844, 0xfb038407b01844, 0xff038407f01844, 0xed038c06d018c4, 0xef038c06f018c4, 0xf1038c071018c4, 0xf7038c077018c4, 0xfd038c07d018c4, 0xff038c07f018c4, 0xe7039406701944, 0xeb039406b01944, 0xf3039407301944, 0xf5039407501944, 0xf7039407701944, 0xfd039407d01944, 0xff039407f01944, 0xe9039c069019c4, 0xf1039c071019c4, 0xf3039c073019c4, 0xf5039c075019c4, 0xfb039c07b019c4, 0xff039c07f019c4, 0xeb03a406b01a44, 0xf103a407101a44, 0xf703a407701a44, 0xfb03a407b01a44, 0xff03a407f01a44, 0xef03ac06f01ac4, 0xf503ac07501ac4, 0xf703ac07701ac4, 0xf903ac07901ac4, 0xff03ac07f01ac4, 0xef03b406f01b44, 0xf503b407501b44, 0xfb03b407b01b44, 0xfd03b407d01b44, 0xff03b407f01b44, 0xf303bc07301bc4, 0xf503bc07501bc4, 0xf703bc07701bc4, 0xf303c407301c44, 0xf503c407501c44, 0xf903c407901c44, 0xf703cc07701cc4, 0xfb03cc07b01cc4, 0xf903d407901d44, 0xfd03d407d01d44]
private def coreWords_7 : List Nat := [0xfb03dc07b01dc4, 0xfd03dc07d01dc4, 0xfb03e407b01e44, 0xfd03e407d01e44, 0xfd03ec07d01ec4, 0xaf028408f02044, 0xbb028409b02044, 0xbf028409f02044, 0xaf028c08f020c4, 0xb1028c091020c4, 0xbd028c09d020c4, 0xb3029409302144, 0xb7029409702144, 0xbd029409d02144, 0xbf029409f02144, 0xb1029c091021c4, 0xb3029c093021c4, 0xb5029c095021c4, 0xbb029c09b021c4, 0xbf029c09f021c4, 0xb102a409102244, 0xb702a409702244, 0xb902a409902244, 0xbb02a409b02244, 0xbf02a409f02244, 0xaf02ac08f022c4, 0xb502ac095022c4, 0xb702ac097022c4, 0xb902ac099022c4, 0xbf02ac09f022c4, 0xaf02b408f02344, 0xb502b409502344, 0xbb02b409b02344, 0xbd02b409d02344, 0xbf02b409f02344, 0xb102bc091023c4, 0xb302bc093023c4, 0xb702bc097023c4, 0xb302c409302444, 0xb502c409502444, 0xb902c409902444, 0xb702cc097024c4, 0xbb02cc09b024c4, 0xb902d409902544, 0xbd02d409d02544, 0xbd02dc09d025c4, 0xbb02e409b02644, 0xbd02e409d02644, 0xbd02ec09d026c4, 0xcf030408f02044, 0xdb030409b02044, 0xdf030409f02044, 0xcf030c08f020c4, 0xd1030c091020c4, 0xdd030c09d020c4, 0xdf030c09f020c4, 0xd3031409302144, 0xd7031409702144, 0xdd031409d02144, 0xdf031409f02144, 0xd1031c091021c4, 0xd3031c093021c4, 0xdb031c09b021c4, 0xdf031c09f021c4, 0xd1032409102244, 0xd7032409702244, 0xd9032409902244, 0xdb032409b02244, 0xdf032409f02244, 0xcf032c08f022c4, 0xd5032c095022c4, 0xd7032c097022c4, 0xd9032c099022c4, 0xdf032c09f022c4, 0xcf033408f02344, 0xd5033409502344, 0xdb033409b02344, 0xdd033409d02344, 0xdf033409f02344, 0xd1033c091023c4, 0xd3033c093023c4, 0xd7033c097023c4, 0xd3034409302444, 0xd5034409502444, 0xd9034409902444, 0xd7034c097024c4, 0xdb034c09b024c4, 0xdd035409d02544, 0xdb035c09b025c4, 0xdd035c09d025c4, 0xdb036409b02644, 0xdd036409d02644, 0xdd036c09d026c4, 0xef038408f02044, 0xf3038409302044, 0xff038409f02044, 0xfd038c09d020c4, 0xff038c09f020c4, 0xf3039409302144, 0xf7039409702144, 0xfd039409d02144, 0xff039409f02144, 0xf1039c091021c4, 0xf3039c093021c4, 0xf5039c095021c4, 0xfb039c09b021c4, 0xff039c09f021c4, 0xf103a409102244, 0xf703a409702244, 0xf903a409902244, 0xff03a409f02244, 0xef03ac08f022c4, 0xf503ac095022c4, 0xf703ac097022c4, 0xf903ac099022c4, 0xff03ac09f022c4, 0xef03b408f02344, 0xfb03b409b02344, 0xfd03b409d02344, 0xff03b409f02344]
private def coreWords_8 : List Nat := [0xf103bc091023c4, 0xf303bc093023c4, 0xf503bc095023c4, 0xf703bc097023c4, 0xf303c409302444, 0xf503c409502444, 0xf903c409902444, 0xf703cc097024c4, 0xfb03cc09b024c4, 0xfd03d409d02544, 0xfb03dc09b025c4, 0xfd03dc09d025c4, 0xfb03e409b02644, 0xfd03e409d02644, 0xfd03ec09d026c4, 0x240088020001000200006, 0x280090020002000400006, 0x26008000600004, 0x3c0098020007000600006, 0x3400a0020005000800006, 0x3c00a0020007000800006, 0x30008001000004, 0x34008001400004, 0x380090022006000400086, 0x3a0090022006800400086, 0x2a0098022002800600086, 0x3200a8022004800a00086, 0x3a00a8022006800a00086, 0x3400c8022005001200086, 0x3800c8022006001200086, 0x3a00d0022006801400086, 0x2c00a0024003000800106, 0x2e00a0024003800800106, 0x3800b8024006000e00106, 0x3a00b8024006800e00106, 0x3a00c0024006801000106, 0x3c00a8026007000a00186, 0x3800b8026006000e00186, 0x3c00b8026007000e00186, 0x38009801800184, 0x3c00b8028007000e00206, 0x3400c8028005001200206, 0x3c00c8028007001200206, 0x3000b002a004000c00286, 0x3200b002a004800c00286, 0x3a00c002a006801000286, 0x3c00c002a007001000286, 0x3c00c802a007001200286, 0x3000b001000304, 0x3800b001800304, 0x3e00e802e007801a00386, 0x3e00f002e007801c00386, 0x3e00c001e00404, 0x3e00f0032007801c00486, 0x3e00d001e00504, 0x3e00e001e00604, 0x460108040001800200006, 0x540108040005000200006, 0x158046010000600005, 0x5c0118040007000600006, 0x540120040005000800006, 0x5c0120040007000800006, 0x158050010001000005, 0x5c0140040007001000006, 0x158054010001400005, 0x580110042006000400086, 0x5a0110042006800400086, 0x4a0118042002800600086, 0x580118042006000600086, 0x520128042004800a00086, 0x5a0128042006800a00086, 0x540148042005001200086, 0x580148042006001200086, 0x5a0150042006801400086, 0x4c0120044003000800106, 0x4e0120044003800800106, 0x500130044004000c00106, 0x580130044006000c00106, 0x580138044006000e00106, 0x5a0138044006800e00106, 0x5a0140044006801000106, 0x5c0128046007000a00186, 0x580138046006000e00186, 0x5c0138046007000e00186, 0x160056011801800185, 0x520130048004800c00206, 0x5c0138048007000e00206, 0x540148048005001200206, 0x5c0148048007001200206, 0x50013004a004000c00286, 0x52013004a004800c00286, 0x5a014004a006801000286, 0x5c014004a007001000286, 0x5c014804a007001200286, 0x158050013001000305, 0x58014804c006001200306, 0x160056013001800305, 0x5e016004e007801800386, 0x5e016804e007801a00386, 0x5e017004e007801c00386, 0x178056014001e00405, 0x5e0168050007801a00406, 0x5e0170050007801c00406, 0x5e0150052007801400486, 0x5e0160052007801800486, 0x5e0170052007801c00486, 0x178056015001e00505, 0x5e0168054007801a00506, 0x178058015801e00605, 0x640188060001000200006, 0x660188060001800200006, 0x740188060005000200006, 0x680190060002000400006, 0x700190060004000400006, 0x1d8066018000600005, 0x7c0198060007000600006, 0x7401a0060005000800006, 0x7c01a0060007000800006, 0x1d8070018001000005, 0x7c01c0060007001000006]
private def coreWords_9 : List Nat := [0x1d8074018001400005, 0x780190062006000400086, 0x7a0190062006800400086, 0x6a0198062002800600086, 0x780198062006000600086, 0x7201a8062004800a00086, 0x7a01a8062006800a00086, 0x7401c8062005001200086, 0x7801c8062006001200086, 0x7a01d0062006801400086, 0x6c01a0064003000800106, 0x6e01a0064003800800106, 0x7001b0064004000c00106, 0x7801b0064006000c00106, 0x7801b8064006000e00106, 0x7a01b8064006800e00106, 0x7a01c0064006801000106, 0x7c01a8066007000a00186, 0x7801b8066006000e00186, 0x7c01b8066007000e00186, 0x1e0076019801800185, 0x7201b0068004800c00206, 0x7c01b8068007000e00206, 0x7401c8068005001200206, 0x7c01c8068007001200206, 0x7001b006a004000c00286, 0x7201b006a004800c00286, 0x7a01c006a006801000286, 0x7c01c006a007001000286, 0x7c01c806a007001200286, 0x1d807001b001000305, 0x7801c806c006001200306, 0x1e007601b001800305, 0x7e01e006e007801800386, 0x7e01e806e007801a00386, 0x1f807601c001e00405, 0x7e01e8070007801a00406, 0x7e01d0072007801400486, 0x7e01e0072007801800486, 0x1f807601d001e00505, 0x7e01e8074007801a00506, 0x1f807801d801e00605, 0x860208080001800200006, 0x940208080005000200006, 0x880210080002000400006, 0x900210080004000400006, 0x258086020000600005, 0x9c0218080007000600006, 0x940220080005000800006, 0x9c0220080007000800006, 0x258090020001000005, 0x9c0240080007001000006, 0x258094020001400005, 0x980210082006000400086, 0x9a0210082006800400086, 0x8a0218082002800600086, 0x980218082006000600086, 0x920228082004800a00086, 0x9a0228082006800a00086, 0x940248082005001200086, 0x980248082006001200086, 0x9a0250082006801400086, 0x8c0220084003000800106, 0x8e0220084003800800106, 0x900230084004000c00106, 0x980230084006000c00106, 0x980238084006000e00106, 0x9a0238084006800e00106, 0x9a0240084006801000106, 0x9c0228086007000a00186, 0x980238086006000e00186, 0x9c0238086007000e00186, 0x260096021801800185, 0x920230088004800c00206, 0x9c0238088007000e00206, 0x940248088005001200206, 0x9c0248088007001200206, 0x90023008a004000c00286, 0x92023008a004800c00286, 0x9a024008a006801000286, 0x9c024008a007001000286, 0x9c024808a007001200286, 0x258090023001000305, 0x98024808c006001200306, 0x260096023001800305, 0xa402880a0009002200806, 0xa602880a0009802200806, 0xb402880a000d002200806, 0xa802900a000a002400806, 0xb002900a000c002400806, 0x2d80a6028002600805, 0xbc02980a000f002600806, 0xb402a00a000d002800806, 0xbc02a00a000f002800806, 0x2d80b0028003000805, 0xbc02c00a000f003000806, 0x2d80b4028003400805, 0xb802900a200e002400886, 0xba02900a200e802400886, 0xaa02980a200a802600886, 0xb802980a200e002600886, 0xb202a80a200c802a00886, 0xba02a80a200e802a00886, 0xb402c80a200d003200886, 0xb802c80a200e003200886, 0xba02d00a200e803400886, 0xac02a00a400b002800906, 0xae02a00a400b802800906, 0xb002b00a400c002c00906, 0xb802b00a400e002c00906, 0xb802b80a400e002e00906, 0xba02b80a400e802e00906, 0xba02c00a400e803000906, 0xbc02a80a600f002a00986, 0xb802b80a600e002e00986, 0xbc02b80a600f002e00986, 0x2e00b6029803800985, 0xb202b00a800c802c00a06, 0xbc02b80a800f002e00a06, 0xb402c80a800d003200a06]
private def coreWords_10 : List Nat := [0xbc02c80a800f003200a06, 0xb002b00aa00c002c00a86, 0xb202b00aa00c802c00a86, 0xba02c00aa00e803000a86, 0xbc02c00aa00f003000a86, 0xbc02c80aa00f003200a86, 0x2d80b002b003000b05, 0xb802c80ac00e003200b06, 0x2e00b602b003800b05, 0xbe02e00ae00f803800b86, 0xbe02e80ae00f803a00b86, 0x2f80b602c003e00c05, 0xbe02d00b200f803400c86, 0xbe02e00b200f803800c86, 0xbe02f00b200f803c00c86, 0xbe02e80b400f803a00d06, 0x2f80b802d803e00e05, 0xc403080c0009002200806, 0xc603080c0009802200806, 0xd403080c000d002200806, 0xc803100c000a002400806, 0xd003100c000c002400806, 0x3580c6030002600805, 0xdc03180c000f002600806, 0xd403200c000d002800806, 0x3580d0030003000805, 0xdc03400c000f003000806, 0x3580d4030003400805, 0xd803100c200e002400886, 0xda03100c200e802400886, 0xca03180c200a802600886, 0xd803180c200e002600886, 0xd203280c200c802a00886, 0xda03280c200e802a00886, 0xd403480c200d003200886, 0xd803480c200e003200886, 0xda03500c200e803400886, 0xcc03200c400b002800906, 0xce03200c400b802800906, 0xd003300c400c002c00906, 0xd803300c400e002c00906, 0xd803380c400e002e00906, 0xda03380c400e802e00906, 0xda03400c400e803000906, 0xdc03280c600f002a00986, 0xd803380c600e002e00986, 0xdc03380c600f002e00986, 0x3600d6031803800985, 0xd203300c800c802c00a06, 0xdc03380c800f002e00a06, 0xd403480c800d003200a06, 0xdc03480c800f003200a06, 0xd003300ca00c002c00a86, 0xd203300ca00c802c00a86, 0xda03400ca00e803000a86, 0xdc03400ca00f003000a86, 0xdc03480ca00f003200a86, 0x3580d0033003000b05, 0xd803480cc00e003200b06, 0x3600d6033003800b05, 0xde03600ce00f803800b86, 0x3780d6034003e00c05, 0xde03500d200f803400c86, 0xde03600d200f803800c86, 0x3780d6035003e00d05, 0xde03680d400f803a00d06, 0x3780d8035803e00e05, 0xe403880e0009002200806, 0xe603880e0009802200806, 0xf403880e000d002200806, 0xe803900e000a002400806, 0xf003900e000c002400806, 0x3d80e6038002600805, 0xfc03980e000f002600806, 0xf403a00e000d002800806, 0xfc03a00e000f002800806, 0x3d80f0038003000805, 0xfc03c00e000f003000806, 0x3d80f4038003400805, 0xf803900e200e002400886, 0xfa03900e200e802400886, 0xea03980e200a802600886, 0xf803980e200e002600886, 0xf203a80e200c802a00886, 0xfa03a80e200e802a00886, 0xf403c80e200d003200886, 0xf803c80e200e003200886, 0xfa03d00e200e803400886, 0xec03a00e400b002800906, 0xee03a00e400b802800906, 0xf003b00e400c002c00906, 0xf803b00e400e002c00906, 0xf803b80e400e002e00906, 0xfa03b80e400e802e00906, 0xfa03c00e400e803000906, 0xfc03a80e600f002a00986, 0xf803b80e600e002e00986, 0xfc03b80e600f002e00986, 0x3e00f6039803800985, 0xf203b00e800c802c00a06, 0xfc03b80e800f002e00a06, 0xf403c80e800d003200a06, 0xfc03c80e800f003200a06, 0xf003b00ea00c002c00a86, 0xf203b00ea00c802c00a86, 0xfa03c00ea00e803000a86, 0xfc03c00ea00f003000a86, 0xfc03c80ea00f003200a86, 0x3d80f003b003000b05, 0xf803c80ec00e003200b06, 0x3e00f603b003800b05, 0x640188060011004201006, 0x660188060011804201006, 0x740188060015004201006, 0x680190060012004401006, 0x700190060014004401006, 0x760198060015804601006, 0x7c0198060017004601006, 0x7401a0060015004801006, 0x7c01a0060017004801006]
private def coreWords_11 : List Nat := [0x7601c0060015805001006, 0x7c01c0060017005001006, 0x7601d0060015805401006, 0x780190062016004401086, 0x7a0190062016804401086, 0x6a0198062012804601086, 0x780198062016004601086, 0x7201a8062014804a01086, 0x7a01a8062016804a01086, 0x7401c8062015005201086, 0x7801c8062016005201086, 0x7a01d0062016805401086, 0x6c01a0064013004801106, 0x6e01a0064013804801106, 0x7001b0064014004c01106, 0x7801b0064016004c01106, 0x7801b8064016004e01106, 0x7a01b8064016804e01106, 0x7a01c0064016805001106, 0x7c01a8066017004a01186, 0x7801b8066016004e01186, 0x7c01b8066017004e01186, 0x7801d8066016005601186, 0x7201b0068014804c01206, 0x7c01b8068017004e01206, 0x7401c8068015005201206, 0x7c01c8068017005201206, 0x7001b006a014004c01286, 0x7201b006a014804c01286, 0x7a01c006a016805001286, 0x7c01c006a017005001286, 0x7c01c806a017005201286, 0x7601c006c015805001306, 0x7801c806c016005201306, 0x7801d806c016005601306, 0x7e01e006e017805801386, 0x7e01e806e017805a01386, 0x7e01f006e017805c01386, 0x7e01e8070017805a01406, 0x7e01f0070017805c01406, 0x7e01d0072017805401486, 0x7e01e0072017805801486, 0x7e01f0072017805c01486, 0x7e01e8074017805a01506, 0x840208080011004201006, 0x860208080011804201006, 0x940208080015004201006, 0x880210080012004401006, 0x900210080014004401006, 0x960218080015804601006, 0x9c0218080017004601006, 0x940220080015004801006, 0x9c0220080017004801006, 0x960240080015805001006, 0x9c0240080017005001006, 0x960250080015805401006, 0x980210082016004401086, 0x9a0210082016804401086, 0x8a0218082012804601086, 0x980218082016004601086, 0x920228082014804a01086, 0x9a0228082016804a01086, 0x940248082015005201086, 0x980248082016005201086, 0x9a0250082016805401086, 0x8c0220084013004801106, 0x8e0220084013804801106, 0x900230084014004c01106, 0x980230084016004c01106, 0x980238084016004e01106, 0x9a0238084016804e01106, 0x9a0240084016805001106, 0x9c0228086017004a01186, 0x980238086016004e01186, 0x9c0238086017004e01186, 0x980258086016005601186, 0x920230088014804c01206, 0x9c0238088017004e01206, 0x940248088015005201206, 0x9c0248088017005201206, 0x90023008a014004c01286, 0x92023008a014804c01286, 0x9a024008a016805001286, 0x9c024008a017005001286, 0x9c024808a017005201286, 0x96024008c015805001306, 0x98024808c016005201306, 0x98025808c016005601306, 0x840208080019006201806, 0x860208080019806201806, 0x94020808001d006201806, 0x88021008001a006401806, 0x90021008001c006401806, 0x96021808001d806601806, 0x9c021808001f006601806, 0x94022008001d006801806, 0x9c022008001f006801806, 0x96024008001d807001806, 0x9c024008001f007001806, 0x96025008001d807401806, 0x98021008201e006401886, 0x9a021008201e806401886, 0x8a021808201a806601886, 0x98021808201e006601886, 0x92022808201c806a01886, 0x9a022808201e806a01886, 0x94024808201d007201886, 0x98024808201e007201886, 0x9a025008201e807401886, 0x8c022008401b006801906, 0x8e022008401b806801906, 0x90023008401c006c01906, 0x98023008401e006c01906, 0x98023808401e006e01906, 0x9a023808401e806e01906, 0x9a024008401e807001906, 0x9c022808601f006a01986, 0x98023808601e006e01986, 0x9c023808601f006e01986, 0x98025808601e007601986]
private def coreWords_12 : List Nat := [0x92023008801c806c01a06, 0x9c023808801f006e01a06, 0x94024808801d007201a06, 0x9c024808801f007201a06, 0x90023008a01c006c01a86, 0x92023008a01c806c01a86, 0x9a024008a01e807001a86, 0x9c024008a01f007001a86, 0x9c024808a01f007201a86, 0x96024008c01d807001b06, 0x98024808c01e007201b06, 0x98025808c01e007601b06, 0xc603080c002980a202806, 0xd403080c002d00a202806, 0xc803100c002a00a402806, 0xdc03180c002f00a602806, 0xd403200c002d00a802806, 0xdc03200c002f00a802806, 0xd603400c002d80b002806, 0xd603500c002d80b402806, 0xd803100c202e00a402886, 0xda03100c202e80a402886, 0xd803180c202e00a602886, 0xd203280c202c80aa02886, 0xda03280c202e80aa02886, 0xd403480c202d00b202886, 0xd803480c202e00b202886, 0xda03500c202e80b402886, 0xcc03200c402b00a802906, 0xda03400c402e80b002906, 0xdc03280c602f00aa02986, 0xdc03380c602f00ae02986, 0xdc03380c802f00ae02a06, 0xd403480c802d00b202a06, 0xdc03400ca02f00b002a86, 0xde03600ce02f80b802b86, 0xde03680ce02f80ba02b86, 0xde03700ce02f80bc02b86, 0xde03580d002f80b602c06, 0xde03680d002f80ba02c06, 0xde03700d002f80bc02c06, 0xde03500d202f80b402c86, 0xde03600d202f80b802c86, 0xde03700d202f80bc02c86, 0xde03580d402f80b602d06, 0xde03680d402f80ba02d06, 0xde03600d602f80b802d86, 0xe603880e002980a202806, 0xf403880e002d00a202806, 0xe803900e002a00a402806, 0xf003900e002c00a402806, 0xf603980e002d80a602806, 0xfc03980e002f00a602806, 0xf403a00e002d00a802806, 0xfc03a00e002f00a802806, 0xf603c00e002d80b002806, 0xfc03c00e002f00b002806, 0xf803900e202e00a402886, 0xfa03900e202e80a402886, 0xea03980e202a80a602886, 0xf803980e202e00a602886, 0xf203a80e202c80aa02886, 0xfa03a80e202e80aa02886, 0xf403c80e202d00b202886, 0xf803c80e202e00b202886, 0xfa03d00e202e80b402886, 0xee03a00e402b80a802906, 0xf803b80e402e00ae02906, 0xfa03b80e402e80ae02906, 0xfa03c00e402e80b002906, 0xfc03a80e602f00aa02986, 0xf803b80e602e00ae02986, 0xfc03b80e602f00ae02986, 0xf803d80e602e00b602986, 0xf203b00e802c80ac02a06, 0xfc03b80e802f00ae02a06, 0xfc03c80e802f00b202a06, 0xf003b00ea02c00ac02a86, 0xf203b00ea02c80ac02a86, 0xfc03c00ea02f00b002a86, 0xfc03c80ea02f00b202a86, 0xf803c80ec02e00b202b06, 0xfe03e00ee02f80b802b86, 0xfe03e80ee02f80ba02b86, 0xfe03e80f002f80ba02c06, 0xfe03d00f202f80b402c86, 0xfe03e00f202f80b802c86, 0xfe03d80f402f80b602d06, 0xfe03e80f402f80ba02d06, 0xfe03e00f602f80b802d86, 0xe403880e003100c203006, 0xe603880e003180c203006, 0xf403880e003500c203006, 0xe803900e003200c403006, 0xf003900e003400c403006, 0xf603980e003580c603006, 0xfc03980e003700c603006, 0xf403a00e003500c803006, 0xfc03a00e003700c803006, 0xf603c00e003580d003006, 0xfc03c00e003700d003006, 0xf803900e203600c403086, 0xfa03900e203680c403086, 0xea03980e203280c603086, 0xf803980e203600c603086, 0xf203a80e203480ca03086, 0xfa03a80e203680ca03086, 0xf403c80e203500d203086, 0xf803c80e203600d203086, 0xfa03d00e203680d403086, 0xec03a00e403300c803106, 0xee03a00e403380c803106, 0xf003b00e403400cc03106, 0xf803b00e403600cc03106, 0xf803b80e403600ce03106, 0xfa03b80e403680ce03106, 0xfa03c00e403680d003106, 0xfc03a80e603700ca03186, 0xf803b80e603600ce03186, 0xfc03b80e603700ce03186]
private def coreWords_13 : List Nat := [0xf803d80e603600d603186, 0xf203b00e803480cc03206, 0xfc03b80e803700ce03206, 0xf403c80e803500d203206, 0xfc03c80e803700d203206, 0xf003b00ea03400cc03286, 0xf203b00ea03480cc03286, 0xfa03c00ea03680d003286, 0xfc03c00ea03700d003286, 0xfc03c80ea03700d203286, 0xf603c00ec03580d003306, 0xf803c80ec03600d203306, 0xf803d80ec03600d603306, 0xfe03e00ee03780d803386, 0xfe03e80ee03780da03386, 0xfe03d80f003780d603406, 0xfe03e80f003780da03406, 0xfe03d00f203780d403486, 0xfe03e00f203780d803486, 0xfe03d80f403780d603506, 0xfe03e80f403780da03506, 0xfe03e00f603780d803586, 0x620180042010000200006, 0x660180046010000600006, 0x680180048010000800006, 0x700180050010001000006, 0x740180054010001400006, 0x1d8060015804000005, 0x7c018005c010001c00006, 0x660188046010800600086, 0x6a018804a010800a00086, 0x740188054010801400086, 0x780188058010801800086, 0x7a018805a010801a00086, 0x680190048011000800106, 0x6c019004c011000c00106, 0x6e019004e011000e00106, 0x700190050011001000106, 0x780190058011001800106, 0x7a019005a011001a00106, 0x6a019804a011800a00186, 0x6e019804e011800e00186, 0x1d8066015804600185, 0x780198058011801800186, 0x7c019805c011801c00186, 0x6c01a004c012000c00206, 0x6e01a004e012000e00206, 0x7401a0054012001400206, 0x7c01a005c012001c00206, 0x6c01a804c012800c00286, 0x7a01a805a012801a00286, 0x7c01a805c012801c00286, 0x7001b0050013001000306, 0x7201b0052013001200306, 0x1d806c015804c00305, 0x7801b0058013001800306, 0x7801b8058013801800386, 0x7a01b805a013801a00386, 0x7c01b805c013801c00386, 0x7e01b805e013801e00386, 0x1d8070015805000405, 0x7a01c005a014001a00406, 0x7c01c005c014001c00406, 0x7e01c005e014001e00406, 0x7401c8054014801400486, 0x7c01c805c014801c00486, 0x7e01c805e014801e00486, 0x1d8074015805400505, 0x7a01d005a015001a00506, 0x7e01d005e015001e00506, 0x1e0076016005600605, 0x1f8076017805600785, 0x7e01e005e016001e00606, 0x7e01e805e016801e00686, 0x7e01f005e017001e00706, 0x820200042010000200006, 0x840200044010000400006, 0x860200046010000600006, 0x880200048010000800006, 0x940200054010001400006, 0x258080015804000005, 0x9c020005c010001c00006, 0x860208046010800600086, 0x8a020804a010800a00086, 0x940208054010801400086, 0x980208058010801800086, 0x9a020805a010801a00086, 0x880210048011000800106, 0x8c021004c011000c00106, 0x8e021004e011000e00106, 0x900210050011001000106, 0x980210058011001800106, 0x9a021005a011001a00106, 0x8a021804a011800a00186, 0x8e021804e011800e00186, 0x258086015804600185, 0x980218058011801800186, 0x9c021805c011801c00186, 0x8c022004c012000c00206, 0x8e022004e012000e00206, 0x920220052012001200206, 0x940220054012001400206, 0x9c022005c012001c00206, 0x8c022804c012800c00286, 0x900228050012801000286, 0x920228052012801200286, 0x9a022805a012801a00286, 0x9c022805c012801c00286, 0x900230050013001000306, 0x920230052013001200306, 0x25808c015804c00305, 0x980230058013001800306, 0x980238058013801800386, 0x9a023805a013801a00386, 0x258090015805000405, 0x9a024005a014001a00406, 0x940248054014801400486, 0x980248058014801800486, 0x258094015805400505, 0x9a025005a015001a00506]
private def coreWords_14 : List Nat := [0x260096016005600605, 0x820200062018000200006, 0x840200064018000400006, 0x860200066018000600006, 0x880200068018000800006, 0x900200070018001000006, 0x940200074018001400006, 0x25808001d806000005, 0x9c020007c018001c00006, 0x860208066018800600086, 0x8a020806a018800a00086, 0x940208074018801400086, 0x980208078018801800086, 0x9a020807a018801a00086, 0x880210068019000800106, 0x8c021006c019000c00106, 0x8e021006e019000e00106, 0x900210070019001000106, 0x980210078019001800106, 0x9a021007a019001a00106, 0x8a021806a019800a00186, 0x8e021806e019800e00186, 0x25808601d806600185, 0x980218078019801800186, 0x9c021807c019801c00186, 0x8c022006c01a000c00206, 0x8e022006e01a000e00206, 0x92022007201a001200206, 0x94022007401a001400206, 0x9c022007c01a001c00206, 0x8c022806c01a800c00286, 0x90022807001a801000286, 0x92022807201a801200286, 0x9a022807a01a801a00286, 0x9c022807c01a801c00286, 0x90023007001b001000306, 0x92023007201b001200306, 0x25808c01d806c00305, 0x98023007801b001800306, 0x98023807801b801800386, 0x9a023807a01b801a00386, 0x9c023807c01b801c00386, 0x25809001d807000405, 0x9a024007a01c001a00406, 0x9c024007c01c001c00406, 0x94024807401c801400486, 0x98024807801c801800486, 0x9c024807c01c801c00486, 0x25809401d807400505, 0x9a025007a01d001a00506, 0x26009601e007600605, 0xd003000b0028003000806, 0x3580c002d80a000805, 0xdc03000bc028003c00806, 0xc403080a4028802400886, 0xc603080a6028802600886, 0xd403080b4028803400886, 0xd803080b8028803800886, 0xda03080ba028803a00886, 0xc803100a8029002800906, 0xca03180aa029802a00986, 0xce03180ae029802e00986, 0x3580c602d80a600985, 0xd803180b8029803800986, 0xdc03180bc029803c00986, 0xcc03200ac02a002c00a06, 0xd203200b202a003200a06, 0xd403200b402a003400a06, 0xcc03280ac02a802c00a86, 0xda03280ba02a803a00a86, 0xdc03280bc02a803c00a86, 0x3580cc02d80ac00b05, 0xda03380ba02b803a00b86, 0xde03380be02b803e00b86, 0x3580d002d80b000c05, 0xde03400be02c003e00c06, 0xd803480b802c803800c86, 0xdc03480bc02c803c00c86, 0xde03480be02c803e00c86, 0xda03500ba02d003a00d06, 0xde03680be02e803e00e86, 0xde03700be02f003e00f06, 0xe603800a6028002600806, 0xe803800a8028002800806, 0xf403800b4028003400806, 0x3d80e002d80a000805, 0xe603880a6028802600886, 0xf203880b2028803200886, 0xf403880b4028803400886, 0xf803880b8028803800886, 0xfa03880ba028803a00886, 0xe803900a8029002800906, 0xec03900ac029002c00906, 0xf803900b8029003800906, 0xea03980aa029802a00986, 0xee03980ae029802e00986, 0x3d80e602d80a600985, 0xf803980b8029803800986, 0xfc03980bc029803c00986, 0xec03a00ac02a002c00a06, 0xee03a00ae02a002e00a06, 0xf203a00b202a003200a06, 0xf403a00b402a003400a06, 0xfc03a00bc02a003c00a06, 0xec03a80ac02a802c00a86, 0xf203a80b202a803200a86, 0xfa03a80ba02a803a00a86, 0xf203b00b202b003200b06, 0x3d80ec02d80ac00b05, 0xf803b00b802b003800b06, 0xf803b80b802b803800b86, 0xfa03b80ba02b803a00b86, 0x3d80f002d80b000c05, 0xf403c80b402c803400c86, 0xf803c80b802c803800c86, 0x3d80f402d80b400d05, 0xfa03d00ba02d003a00d06, 0x3e00f602e00b600e05, 0xe203800c2030002200806, 0xe403800c4030002400806]
private def coreWords_15 : List Nat := [0xe603800c6030002600806, 0xe803800c8030002800806, 0xf003800d0030003000806, 0xf403800d4030003400806, 0x3d80e003580c000805, 0xe603880c6030802600886, 0xea03880ca030802a00886, 0xf203880d2030803200886, 0xf403880d4030803400886, 0xf803880d8030803800886, 0xfa03880da030803a00886, 0xe803900c8031002800906, 0xec03900cc031002c00906, 0xf003900d0031003000906, 0xfa03900da031003a00906, 0xea03980ca031802a00986, 0xee03980ce031802e00986, 0x3d80e603580c600985, 0xf803980d8031803800986, 0xfc03980dc031803c00986, 0xec03a00cc032002c00a06, 0xee03a00ce032002e00a06, 0xf203a00d2032003200a06, 0xf403a00d4032003400a06, 0xfc03a00dc032003c00a06, 0xec03a80cc032802c00a86, 0xf003a80d0032803000a86, 0xf203a80d2032803200a86, 0xfa03a80da032803a00a86, 0xf003b00d0033003000b06, 0x3d80ec03580cc00b05, 0xf803b00d8033003800b06, 0xfa03b80da033803a00b86, 0x3d80f003580d000c05, 0xfa03c00da034003a00c06, 0xf403c80d4034803400c86, 0xf803c80d8034803800c86, 0x3d80f403580d400d05, 0xfa03d00da035003a00d06, 0x3e00f603600d600e05, 0x820200062018004201006, 0x840200064018004401006, 0x860200066018004601006, 0x880200068018004801006, 0x900200070018005001006, 0x940200074018005401006, 0x960200076018005601006, 0x9c020007c018005c01006, 0x840208064018804401086, 0x860208066018804601086, 0x8a020806a018804a01086, 0x920208072018805201086, 0x940208074018805401086, 0x980208078018805801086, 0x9a020807a018805a01086, 0x880210068019004801106, 0x8c021006c019004c01106, 0x8e021006e019004e01106, 0x900210070019005001106, 0x980210078019005801106, 0x9a021007a019005a01106, 0x8a021806a019804a01186, 0x8e021806e019804e01186, 0x980218078019805801186, 0x9c021807c019805c01186, 0x8c022006c01a004c01206, 0x8e022006e01a004e01206, 0x92022007201a005201206, 0x94022007401a005401206, 0x9c022007c01a005c01206, 0x8c022806c01a804c01286, 0x90022807001a805001286, 0x92022807201a805201286, 0x9a022807a01a805a01286, 0x9c022807c01a805c01286, 0x90023007001b005001306, 0x92023007201b005201306, 0x96023007601b005601306, 0x98023007801b005801306, 0x98023807801b805801386, 0x9c024007c01c005c01406, 0x94024807401c805401486, 0x9c024807c01c805c01486, 0x9a025007a01d005a01506, 0xf003800d003000b002806, 0xe403880c403080a402886, 0xea03880ca03080aa02886, 0xf203880d203080b202886, 0xf403880d403080b402886, 0xf803880d803080b802886, 0xfa03880da03080ba02886, 0xee03900ce03100ae02906, 0xfc03a00dc03200bc02a06, 0xec03a80cc03280ac02a86, 0xf003a80d003280b002a86, 0xfa03a80da03280ba02a86, 0xfc03a80dc03280bc02a86, 0xfa03b80da03380ba02b86, 0xfe03b80de03380be02b86, 0xfa03c00da03400ba02c06, 0xfe03c00de03400be02c06, 0xfe03c80de03480be02c86, 0xfe03d00de03500be02d06, 0xfe03e00de03600be02e06, 0xfe03e80de03680be02e86, 0xfe03f00de03700be02f06, 0x80018004000004, 0x82018804200084, 0x84019004400104, 0x86019804600184, 0x8801a004800204, 0x8a01a804a00284, 0x8c01b004c00304, 0x8e01b804e00384, 0x9001c005000404, 0x9201c805200484, 0x9401d005400504, 0x25807601583, 0x9801e005800604, 0x9a01e805a00684]
private def coreWords_16 : List Nat := [0x9c01f005c00704, 0x9e01f805e00784, 0xe003000a000804, 0xe203080a200884, 0xe403100a400904, 0xe603180a600984, 0xe803200a800a04, 0xea03280aa00a84, 0xec03300ac00b04, 0xee03380ae00b84, 0xf003400b000c04, 0xf203480b200c84, 0xf403500b400d04, 0x3d80d602d83, 0xf803600b800e04, 0xfa03680ba00e84, 0xfc03700bc00f04, 0xfe03780be00f84, 0x1f0074019004c011001400300048, 0x5f0174059014c051011404301048, 0x7f01f407901cc071019406301848, 0x9f0274099024c091021408302048, 0xdf03f82, 0x4000fe03783, 0x3fc0df04003, 0x4040dd03f03, 0x10104080fc03704, 0x10103f40dd04084, 0x40c0db03e83, 0x7f02782, 0x27c07f04f83, 0x4fc07d02703, 0x13f050009c01f04, 0x13f027407d05004, 0x50407b02683, 0x141050809a01e84, 0x141026c07b05084, 0x50c07902603, 0x143051009801e04, 0x143026407905104, 0x51407702583, 0x145051809601d84, 0x145025c07705184, 0x51c07502503, 0x147052009401d04, 0x52407302483, 0x149024c07305284, 0x52c07102403, 0x27c07f05f03, 0x17d05f809c01f04, 0x17d027407d05f84, 0x5fc07b02683, 0x17f060009a01e84, 0x17f026c07b06004, 0x60407902603, 0x181060809801e04, 0x181026407906084, 0x60c07702583, 0x5f01f82, 0x7e807e01783, 0x1fc05f07e83, 0x7ec05d01f03, 0x1fb07f007c01704, 0x1fb01f405d07f04, 0x7f405b01e83, 0x1fd07f807a01684, 0x1fd01ec05b07f84, 0x7fc05901e03, 0x1ff080007801604, 0x80405701d83, 0x8e007e01783, 0x1fc05f08e03, 0x8e405d01f03, 0x23908e807c01704, 0x23b08f007a01684, 0x8f405901e03, 0x5f02782, 0x27c05f0ad83, 0xadc05d02703, 0x2b70ae009c01704, 0x2b7027405d0ae04, 0xae405b02683, 0x27c05f0c503, 0x315027405d0c584, 0xc5c05b02683, 0xbf03782, 0x15a80de02f83, 0x15ac0bd03703, 0x56b15b00dc02f04, 0x56b03740bd15b04, 0x15b40bb03683, 0x56d15b80da02e84, 0x15bc0b903603, 0xbf03f82, 0x16a00fe02f83, 0x3fc0bf16a03, 0x16a40bd03f03, 0xbf03782, 0x30480de02f83, 0x304c0bd03703, 0xc1330500dc02f04, 0x30540bb03683, 0x27c07f35303, 0x353407d02703, 0xd4d353809c01f04, 0x353c07b02683, 0x5f01f82, 0x440007e01783, 0x1fc05f44003, 0x1101440807c01704, 0x110101f405d44084, 0x440c05b01e83, 0x1103441007a01684, 0x110301ec05b44104, 0x441405901e03, 0x1105441807801604, 0x110501e405944184, 0x441c05701d83, 0x4ae803e00783, 0x4aec01d00f03]
private def coreWords_17 : List Nat := [0x12bb4af003c00704, 0x12bb00f401d4af04, 0x4af401b00e83, 0x12bd4af803a00684, 0x12bd00ec01b4af84, 0x4afc01900e03, 0x4ee003e00783, 0x13b900f401d4ee84, 0x13bb4ef003a00684, 0x4ef401900e03, 0x1f00602, 0xd9c801e00603, 0xd9cc01d00483, 0x3673d9d001c00484, 0x36730074013d9d04, 0x3675006c2, 0xd9d767600683, 0x3677d9e001800104, 0xd9e767a00383, 0xd9ec01500183, 0x367bd9f001400184, 0x367b0054007d9f04, 0x367dd9f801200084, 0x367d004c003d9f84, 0xd9fc01100783, 0x367fda0001e00404, 0x3681da0800e00304, 0x3683da1001a00304, 0xda1400b00503, 0x3685da1801400284, 0x3685005400bda184, 0xda1c00900283, 0x3687002c009da204, 0x36890024007da284, 0x368bda3001000104, 0x368dda3800200004, 0x368d000c001da384, 0x368fda4001c00004, 0x368f0074001da404, 0xda4403f00e03, 0x1f00482, 0xddc001e00483, 0xddc401d00783, 0x3771ddc801e00704, 0xddcc01b00203, 0x3773ddd001a00204, 0xddd401900083, 0x3775ddd801800084, 0x37750064003ddd84, 0xdddf77800283, 0xdde401500303, 0x3779dde801400304, 0x377bddf001800484, 0xddf401100703, 0x1f00702, 0xe1b801e00703, 0x386fe1c001c00404, 0xe1c401b00183, 0x3871e1c801a00184, 0x3871006c007e1c84, 0xe1cc01900483, 0x38730064013e1d04, 0xe1d787600203, 0xe1dc01500383, 0x3877e1e001400384, 0xe1e401300783, 0x1f00102, 0xe5b001e00103, 0xe5b401d00083, 0x396de5b801c00084, 0x396d0074003e5b84, 0x396fe5c001a00384, 0xe5c401900403, 0x3971e5c801800404, 0x39710064011e5c84, 0xe5cf97400303, 0xe5d401500203, 0x3975e5d801400204, 0x39750054009e5d84, 0x3977004c001e5e04, 0x3979e5e801800404, 0x39790064011e5e84, 0x397be5f001a00384, 0xe5f797e00303, 0x397fe60000a00184, 0x397f002c007e6004, 0x3981e60801400204, 0x39810054009e6084, 0x3983e61000a00184, 0x3983002c007e6104, 0x3985e61801e00104, 0x39870074003e6204, 0x3989004c001e6284, 0xe62c03f00903, 0x398be63003e00904, 0xe63403d00883, 0x398d00f4023e6384, 0xe63c03b00b83, 0x1f00082, 0xe9a801e00083, 0xe9ac01d00603, 0x3a6be9b001c00604, 0x3a6b0074019e9b04, 0xe9b401b00283, 0x3a6de9b801a00284, 0x3a6fe9c001800004, 0x3a6f0064001e9c04, 0xe9c7a7200503, 0x3a73e9d001a00504, 0xe9d401300103, 0x3a75e9d801200104, 0x3a75004c005e9d84, 0x3a77e9e001200404, 0x3a77004c011e9e04, 0xe9e400f00183, 0x3a79e9e800e00184, 0xe9ec00d00203, 0x1f00402, 0xeda001e00403, 0xeda401d00003]
private def coreWords_18 : List Nat := [0x3b69eda801c00004, 0x3b690074001eda84, 0x3b6bedb001a00304, 0xedb401900783, 0x3b6dedb801e00604, 0xedbfb7000683, 0xedc401500283, 0x3b71edc801400284, 0x3b71005400bedc84, 0xedcc01300703, 0x3b73edd001c00484, 0x3b730074013edd04, 0x3b75edd801000104, 0xeddfb7800383, 0x3b79ede800e00304, 0x3b7bedf000a00204, 0x3b7b002c009edf04, 0x3b7dedf800800184, 0x3b7d0024007edf84, 0x3b7fee0001400184, 0x3b7f0054007ee004, 0x3b81ee0801800104, 0xee0c00300483, 0x3b83ee1001200084, 0x3b83004c003ee104, 0x3b85ee1800200004, 0x3b85000c001ee184, 0xee1c03f00c03, 0x1f00002, 0xf19801e00003, 0xf19c01d00103, 0x3c67f1a001c00104, 0x3c670074005f1a04, 0xf1a401b00503, 0x3c69f1a801a00504, 0x3c69006c015f1a84, 0xf1ac01900703, 0x3c6bf1b001c00604, 0x3c6b0074019f1b04, 0xf1b7c6e00183, 0x3c6f00542, 0xf1bfc7000503, 0xf1c401300403, 0x3c71f1c801200404, 0x3c71004c011f1c84, 0xf1cc01100083, 0x3c73f1d001000084, 0x3c730044003f1d04, 0xf1d400f00203, 0x3c75f1d800e00204, 0x3c75003c009f1d84, 0x3c77f1e000c00284, 0x3c77003400bf1e04, 0xf1e400b00683, 0x3c79f1e801a00284, 0x3c7bf1f000c00204, 0x3c7df1f800e00184, 0x3c7f004c005f2004, 0xf20400300783]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18
private def coreClauses := coreWords.map fun w => (unpackEntry 0 14 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 61797524 0 ps69 [(11, false), (27, false)] 2219 c69_n12_n28input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 61797524 0 ps69 [(11, false), (27, false)] 2219 c69_n12_n28input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x6c015004c0110170048010001c00609004, 0x1d406701f807200705005, 0x510074019004405e0168601e, 0x8b020420ba, 0x8d020420bb, 0x89020c20bf, 0x8d020c20c0, 0x87021420c4, 0x8b021420c5, 0x89021c20c9, 0x8d021c20ca, 0x8b022420ce, 0x19c07e01a030e1, 0xf603b00ea03a00cc00b002a00a08104, 0x7101bc053013c01300440de03708106, 0x910224073019c063011c0410074011001400303f807e00e802a00990107, 0x95022c02b0050412e, 0xd10164051010c00700140b802980a40288a15a, 0x3a4097024408903b003000b07168, 0x6701f807401a0418d, 0x97024408903b00cc00c002c00a081d1, 0x20403f008431fa, 0x20c03f008c31fe, 0x21403f00943201, 0x21c03f009c3206, 0x22403f00a4320a, 0x7b016c07e01c80680060620c, 0x22c03f00ac320e, 0x23403f00b43212, 0x95023c087014004c012862ae, 0x2fc0a1020432df, 0x22c0770074011000408601d006c01a004c0128b2e0, 0x7401100243307, 0x37c08d022402c00a05322, 0x2fc0a50214334f, 0x164021003400b00240070014003013804400680180038d351, 0x2fc0a7021c3356, 0x2fc0a90224335b, 0x2fc0ab022c3360, 0x2fc0ad02343365, 0x8b019c047007407e00006367, 0x37c0c10204336a, 0x74019004408c022006c01a005601180400050b374, 0x37c0c3020c337b, 0x37c0c50214337f, 0x37c0c7021c3383, 0x37c0c902243387, 0x37c0cb022c338c, 0x37c0cd02343391, 0x25c08b01b806801905393, 0x3fc0e102043396, 0x3fc0e3020c33a7, 0x3fc0e5021433a9, 0x7f007e013801c003853aa, 0x3fc0e7021c33ad, 0x3fc0e9022433b2, 0x3a4099025c08903b003800b073b5, 0x3fc0eb022c33b6, 0x1f407b007407e01d053b8, 0x3fc0ed023433bb, 0x3b409d023433be, 0xf803a00b801a003853bf, 0xf803c00b801c003853f2, 0xf8030004033f3, 0xf803c00c801c004853f4, 0xf8034005033f5, 0xf8038006033f6, 0x1780580138018003853f7, 0x17805a013801a00385421, 0x17805c013801c00385422, 0x5e015805000404423, 0x17805c014001c00405424, 0x5e016805000404425, 0x178054014801400485426, 0x178058014801800485427, 0x17805c014801c00485428, 0x5e015805400504429, 0x17805a015001a0050542a, 0x5e01600560060442b, 0x1f807801b80180038542c, 0x1f807a01b801a00385459, 0x7e01d80700040445a, 0x1f807a01c001a0040545b, 0x1f807401c80140048545c, 0x1f807801c80180048545d, 0x7e01d80740050445e, 0x1f807a01d001a0050545f, 0x7e01e007600604460, 0x1f806e017804e00385461, 0x1f405f016404902580940218080019006001680440100d4d5, 0x24408f014c04f004c01103780dc02c095ac, 0x7e01e8070004045b1, 0x24408701d007201a055b3, 0x9b025c08d01f007201a065b7, 0x74015004435be, 0xde03700ce02b845c5, 0x75016c01d01f807a01c807001b00680190a5d9, 0x3ec05b016405703b003800b075de, 0x15404f024008c0210050007000a00189608, 0x1f8070017805000405653, 0x1f8072017805200485657, 0x1f807401780540050565a, 0x7e01d805e0158465d, 0x1f807801780580060565f, 0x1f807a017805a00685660, 0x274099024c091021408302047661, 0x8c01d807201b005a011001a004800c0010a662, 0xfd037401d0064005000c66c6, 0x3fc08d022c013004403200c002c00a896c8, 0x3f4073019c063014404700740110014003037807e0098d6d0, 0x5b013c015004408801a0058011886f6, 0x37c08d022c02c00a8571a, 0x2240fc037003c00a05720, 0x9a020807a01a806401886762, 0xfe03f02771, 0x8d021805a0110042007000600008781, 0x9d023402d00c801c00486792, 0x7f04f82795, 0x9d00f403b00d408200680140008879d, 0x7f05f0279e]
private def patchWords0_1 : List Nat := [0x5f0ad827b0, 0x1f405d01f807a01e006c019005a005097bb, 0xd402b00840de03600ce00e077cc, 0x5f0c5027cd, 0x7f353027d2, 0x3fc08902140ec00b0028009077de, 0x91022007401b8068005000e002087df, 0x870074015024047e0, 0x12ba00f827e6, 0x13b800f827f6, 0x3672006027fe, 0xf19fa6d006c015007001800187802, 0x367f00442803, 0x6c01c00483807, 0xd9ff68000403810, 0x377000482811, 0x830074011000c06c01a06820, 0x377100742821, 0xddc777200703822, 0x386e00702823, 0x8702400700190060014004c01288824, 0xf19c01b005400b00700180018782e, 0x3879004c282f, 0x1b00402831, 0x1d006c2833, 0x396c00102839, 0x1f407701680440108583a, 0xe6179860010383b, 0x3a6a00082852, 0xe62c08500fc3855, 0x24c08701e80700190585a, 0x3b680040285b, 0x2240410218082011804200680100028986d, 0x3b6d0064286e, 0x3c6600002873, 0x3b6dedb82874, 0x3c6700740110008488c, 0x3c81000c288d, 0x22c07501ac02b0050589d, 0x17403d00ec035017801a005078aa, 0xc1303f00dc00f048ab, 0xec03303d80e6038058ac, 0xad028403000b0020004068ad, 0xfd038c01d006048ae, 0x3fc0fd038c063007058af, 0xdb03340fc03b80e6033868b0, 0x91021c0920150052012068b1, 0x7b019c07c0170052012068b2, 0x1fa01f828b3, 0x37409d025c08d03d80ec00b078b4, 0x9702240f603b00e8033002c00a088b5, 0x51011c03c00a801c004000a001888b6, 0x5b0144047009c02a0068010002888b7, 0x204092014804c012858b8, 0x6b01f805e0138014003868b9, 0x63017c047019004c012068ba, 0x3c00100c802c00a858bb, 0x3c001014804c012858bc, 0x7f01ac0630130048011068bd, 0x8701b0068019048be, 0x4d010401a003848bf, 0x8901d406b019c08c021006c019088c0, 0xe1c0010000038c1, 0x104098024808c0228052013078c2, 0x3673006c007007048c3, 0x1d405d016407e017805a006078c4, 0x1fc069016804a0108018001878c5, 0x21006c01a00640188044010878c6, 0x1ac069014c011003858c7, 0x53014408e021800e001868c8, 0x16c04d0070006000058c9, 0x7b01cc07c0070006000068ca, 0x7901c406700c4018001868cb, 0x89021405a014804a0108006000088cc, 0x26c0930214006000058cd, 0x9b02180800070006000068ce, 0x1ac07e0138014003858cf, 0x1540510178018003858d0, 0x1cc0670168050011058d1, 0x1dc073016804e011058d2, 0x1a406701f805a014058d3, 0x51011c092022007201a068d4, 0x7d01ec07e006048d5, 0x26c0930070006000058d6, 0x1d01f807a016848d7, 0x1d004405e016804e006868d8, 0x570114043004405e007068d9, 0x1f807c007038da, 0x23409a021805a01500420070006000098db, 0x7d01d4098024808c01c868dc, 0x7301f807a01e005a013868dd, 0x5d01f807a01e00640168054010888de, 0x14404f01f807401c858df, 0x2340740188060017004e011878e0, 0x5e0168050004048e1, 0x510064011017805a006868e2, 0x15c051012408a0218082011878e3, 0x8d01c406b0228086020808001f807801d004e01180420070010002908e4, 0x15c043017801c003858e5, 0x95023c08c01c006c01a868e6, 0x8d00c0010003048e7, 0x97024c05a011001a001068e8, 0x218082020005a01100420070006000098e9, 0x9d023400f000403200a801c002888ea, 0x7501bc06303780dc03680c200e80340088a8eb, 0xad016c055013404303680d4030888ec, 0x1cc06f002c08001f8078010078ed, 0x26c081023007801c806c0070006000098ee, 0x15c04f022808201680420070006000098ef, 0x23c0830158050013058f0, 0x218082020007a01900620070006000098f1, 0x1dc0550230086020807e01e80740148050013004a011801c0038006000118f2, 0xff0234089021403f00b068f3, 0x3fc08d022408500b0028009078f4, 0x9102240ec039003000b0028009088f5, 0xfe03e80f603d00e8035003400a088f6, 0x6401103f80f803d80f0035878f7, 0x22407b0184055013c049011c029006801400380060000d8f8, 0x8d00b401d005048f9, 0xeda7b6a000038fa]
private def patchWords0_2 : List Nat := [0x1c4067004400303980e203780dc02880260088b8fb, 0x35407d01d406b019c03500a878fc, 0x1d000c0ca031803c00a8026008888fd, 0xb3014c04f011c0ee039802e009888fe, 0xdd007401900140ce00e002e009088ff, 0x4400f01d007201885900, 0x16c07e013801c00385901, 0x5301440ec03a803200c002c00a88902, 0xfd037409d025c09500d06903, 0x7d017405b01f84904, 0x22c087020c03f002800600087905, 0x15405100f801400405906, 0x1dc06f024807201a0064004800c00289907, 0x8b021806e01a0064015804601008908, 0x24807201a8068014804a01207909, 0x9b024c08601580460100690a, 0x73019c07e0040490b, 0x1300140ec03a003200b00280090890c, 0x20c09201c806c01a0590d, 0x27408d01e80740188590e, 0x9c021805c01280460100690f, 0x9d025408c006000c00106910, 0x1e407100f801800405911, 0xfc08601e80640188026007000600009912, 0x16c055011c050004000c00107913, 0x94020007401a0062018004801008914, 0x1bc08c0220084020006801907915, 0x27409b021801800185916, 0x9b026409c017004801006917, 0x97023c09c017005201286918, 0x24807201a0062014804801087919, 0x5b011c07201b00680148691a, 0x274096021808001d807401800180018991b, 0x3673004400701f807a01d0691c, 0x64011003c391d, 0x56d03e80da00e8491e, 0x36c05b015c04d03d80ec00b0791f, 0x8f020408a01c806c01a86920, 0x21808201e80740190062014804c012801c00380060000d921, 0xcd016c04d010c0fa038803a00888922, 0x7401101f807a01d05923, 0x9d022007401b0068015004c01208924, 0x274097024c089021807a01c0064006000e0018b925, 0x57013c08a021808201186926, 0x6c00100703927, 0x20c05b014c086017001c00187928, 0x5b012405e00604929, 0x16c06c01a006401800480110792a, 0xfd0274097007401903b003800b0892b, 0x93023c09601d80700180692c, 0x9c021807601c006001700520128048007000e0018c92d, 0x5b014c05c00700060000692e, 0x1f4075007403e0050592f, 0x1cc067011c027007407e00007930, 0xfb036c05b015c04701046931, 0x7d01d406f019c035007000e00188932, 0x54011017805c01385933, 0x33c07301bc051013c01300440de03709934, 0xf70274097024c091023408901cc06f015c051013c013004402c00a10935, 0x8d01f406d026806a017004801008936, 0x9d020807a01e0062006801800088937, 0x7d01f807000404938, 0x5407a01a8064018801a00087939, 0x15404f01c006c01a8593a, 0x75016c019021807e01c807001b00680070a93b, 0x13c07201c006c01a804c0128793c, 0x16c04701c806c01a0593d, 0xeda401d000fb6c0068593e, 0x5d011405e0050493f, 0x16c05901f8048007000800007940, 0x8301e007601b005c015004800700140020a941, 0x1ac05e01380480100014003800800009942, 0x7405e013800a00005943, 0x22c01d017805c014804e00007944, 0x95023404e011800e00186945, 0x274097024408f023408901a4063014404303f00ee03a00e2033002c00a11946, 0x2bc097023c08d03d80ec00b07947, 0x274097023c08d03d80de00b07948, 0x4d010401a00384949, 0x6d019c01a0050494a, 0x25c06f01a408a021808201f807001b006a0158046005000e0018f94b, 0x3fc08d004c011001403200c002c00a80280090b94c, 0x9c0250050394d, 0x10403f00e402f00840180038794e, 0xfd024408903c00e400e803000b00280090a94f, 0x3f40fb016c05703c003000b07950, 0xcf01d407301bc0fe03d00f203788951, 0x5e013801c006801800386952, 0x174059017801a00505953, 0x13c05e017001200405954, 0x3e006001400404955, 0x17801a0060014004801000387956, 0x5f00fc02300844957, 0x5f00fc02500844958, 0x50409d01f406502000600168054010001a0050b959, 0x5f01740590200060013804000680140038a95a, 0x7f0210080019006001180420100895b, 0x141026805a0068495c, 0x5f016408402000600170044010001a0050a95d, 0x13f01f4059021008001980600168044010001a0050c95e, 0xa1024c091003400b000403200c002c00a8a95f, 0x9302440ac02a803200c002c00a88960, 0xab01bc06d002c009001402e00b00280090a961, 0xc1024c091003400b000403200c002c00a8a962, 0xad0034007000c0aa00a802600888963, 0xcd01fc07d01bc06d02b86964, 0x1cc06f01ac096025008001807965, 0x4fc08501f406500505966, 0x141027408901cc096025008a020007a01c006c0180052014004e013004a006001000394967, 0x89025808001e007601c006000608968, 0x9b024c08501dc07501cc06b019c05b0164051003400b0024007001400300d003200c002c00a802800980240089a969, 0xa9002c009001c00300a80260088896a, 0x7501ac05b01640570144043003400b00240070014003029003a00d003000b802c00a802800980240089896b]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 14)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x5f0024007000c0010050012002880ed, 0x9d01fc07d01ac055014c04f004400d001c005000c001023008a016900f1, 0x240070014003000450f2, 0x3480ca00f003200b002a008870fb, 0x7d017c04f02000680180048010001a0050a0fc, 0x70014003000408a00286101, 0xec02d80ac02a80a800b002a00a08124, 0x8a01f805c0068014004800e0028812a, 0x274099022408a00680100028712e, 0x1fc07d018c02c00600100030713c, 0x27409b01fc07d01ac055014c04f004400d001c005000c001026008c02291142, 0x3f40ed003400103d803400807143, 0xab002c009001400100a002400808145, 0xd3025c09301cc06702d80a60098815a, 0x1c005000c00100285161, 0x8b012c05c005001200386164, 0x514096015831a4, 0x8b01fc007000c0010170014004800a0020a1ad, 0x4fc09d01f4067018c09a02500600158050010001a0050d221, 0x7e017001a005001200386240, 0x27407d025808c01b00680190060015805401200400050d242, 0x91021c088005001200206245, 0x4fc07d01a805a012801a00287249, 0x7d017407e01b001a0050625b, 0x27409500c8028005001200207269, 0x23408a01280460108526c, 0x22408c022806a018804c012801a0050926f, 0xae409d017405b023052b0, 0x26008c0228058015804c0110012002892c8, 0x2240800198062018052d0, 0x17c04b0220084020052d1, 0x22405f012408a012852ee, 0x5f0228068012801a0050012004000c0028a351, 0x22c07f026808201e806401807375, 0x22407d017c08001980600160048010001a0050b38e, 0x17c0070014003000408a017005a01589415, 0x4b017805c005001200386417, 0x27409b015404f00f801c006801400389481, 0x22408001180420100549c, 0xcb002c009001400100a0024008084c4, 0xad0034007000c0010098022008084d5, 0x5f0228088021806e01a0056014004c012800e0020c4d6, 0x27409b024c03b00a0012002074dc, 0x17c03f00940880210068012075ae, 0xfd027409b021408300e8024008885bd, 0x1f409602400840200070018075bf, 0x13f027407d0168056015001a005085cf, 0x1e407701ac0ec03a80ac00e002c00a895db, 0x6b017c055001c005000c001022805c0168a5de, 0xcd0034007000c00103980e2038085fb, 0x1fc06b022008402005617, 0x22407f01ac05f022807c017001c00209620, 0x26c091020c08101fc069017c05b014c04f013404b00fc00d001c0030004014004800e002156af, 0x5f00fc00b002400500040880210068012002a00800100030e6c4, 0x19c06c01880600170050013804c01180100030b6cb, 0x27408d00fc0cc02b056cc, 0x7d01dc04f0268094023806a013004a00680140038c6d1, 0xeb002c00900140ec00b0028009086d3, 0xb002400503c00ec00c002c00a80280090a6d4, 0x91021c07401c8014004866d5, 0x570170048004800e002066d7, 0x7f01a40600118042010066da, 0x33407b01bc06d003400b001400303a80e200e802e00a80240088f70e, 0x35c09d025c093022c0fc03c87715, 0x22407f023008a01a804c012801a0050972f, 0x7d01d4098023008401906736, 0x17c055012c05c007000e00207741, 0x9d025c08f0234089017c04500fc8755, 0x1fc03f00b408a01a804c01287765, 0x27407f01f405f015c0550228088016804a01180420068018005000e00211768, 0x8b01fc06f026808c020807a01908790, 0x5f0230088021007c01a8066018805c0128a7b3, 0xed0034007000c0010098022008087cd, 0x7d01dc06a016804a010867d3, 0x17f0504089051009a022807a00680100028a7d4, 0x264095021408a0070010002877e3, 0x23408a01a8066018858e0, 0x2b904fc09d023407d00686914, 0x4fc08d01f405d0190058011001a0050994f, 0x22408a012804601085957, 0x7f01a407c017004a01186958, 0x17c03f00ac08a021806601187959, 0x7f01ac06801200440100695a, 0x1bc06301b00100030595b, 0x5f012406a019806201286963, 0xd001c003000402c009802200808967, 0x22408a01a806601885968, 0x50409d051009a01e807801d001a00509969, 0x1b405f0230084020006a0198062012801a004800c0028d96a, 0x17c03f009406801800480100796b, 0x27409b021c07801c80180048796c, 0x141027409a025807a01e007400680180050a96d, 0x9b0244083020407f01ec07301bc06d01ac05f012404100fc00d001c0030004014004800e0021696e, 0x1fb01f006801800480100696f, 0x6d017c08a01a0048011004000508970, 0x13c043013001000305971, 0x4fc09701f406d022806a01887972, 0x17c03f00b408801b006801207973, 0x23407f022806601885974, 0x13f023407d01a806401886975, 0xb0024005000402a00a002400808976, 0x5b010404c006001200306977, 0x4fc08d01f405a00685978, 0x7b018406c006001200306979, 0x23405f022806c01a006201200420100997a, 0xe4031025808c00600100030797b, 0x26c097017c0680120597c, 0x17c05701140120028597d, 0x8d01980620180497e, 0xed01fc07d01b4497f, 0x22405d025808a0218058011801c00680100028b980, 0x17f026808a01a801a00286981, 0xad02ac07b01b400d000c00100e803400900220080c982, 0x7f023008a01b006a01a006201300480110a983, 0xadc1410274041026804a006801200289984, 0x59012404a006801000286985, 0x17c09c00703986, 0x3023008a017804a006801400480100028a987, 0x9d026c03000a801c006801000288988, 0x7f01ac05f012c4989]
private def patchWords1_1 : List Nat := [0x2b407b01b400d000c0aa00e802a0088998a, 0x7901a406a00680100028698b, 0x1fb01f006a012801c0028698c, 0x22c05f01a004a006801400480100028998d, 0x9d026c07d023008401e006c0158898e, 0x5f013406a01980620128698f, 0x17805c004801000385990, 0x264089022801c006801000287991, 0x1740980230084020805801107992, 0x5d0260096023005e016005600508993, 0x9d0254055013c03e007001400388994, 0x1b407e007001a00505995, 0x26008e021805e017001a005001200409996, 0x5e016801a005001000386997, 0x25c085022801200285998, 0xff020405f011404300fc6999, 0x7d01e40590154053013c03900a0014004800e0020c99a, 0x7f01ac08c022008401b0699b, 0x11c04c0128012004000c0028799c, 0x1ec07701a80120028599d, 0x13f023408a0220068018005a012801a0028a99e, 0x13f027008a01a801c0028699f, 0xff020407f01940630090022008089a0, 0x1bc06b0258094005059a1, 0xfd01fc07d01e407701b403f00e089a2, 0x1ec07703f80fa03d80f0034079a3, 0x7f01ac096025008e0220084005089a4, 0x9d025c08a016804a010869a5, 0x354059015404f03f80f803b879a6, 0x1fc09a023008a022008401700460110042010001a005000c0028f9a7, 0x8d01fc069022849a8, 0x1dc09a022806a0068012002879a9, 0x9b026407f0228088021001c002889aa, 0x12c09a0238084017805a011001a005099ab, 0x1dc07303f80f603d00f2035079ac, 0x23407f01ac0840130048011079ad, 0x5b014c0960218080011869ae, 0x9b01fc07d01ac05f014c04f011400d001c005000c001023008a0158048003929af, 0x7f01ac096025004e0120044005089b0, 0x22c07f01f005e0168058011001a0050012003800a0020d9b1, 0x1fc07701ac0940220080016004e011099b2, 0x22c07f0024007000c0010050012002899b3, 0x1f4071014407e017805a013801a005099b4, 0x53014400f000402c00a8010003089b5, 0x14c05101f805e013801c0068014004099b6, 0x6f01f006a0048010002869b7, 0x13f026406f025006a006801400480100028a9b8, 0x9d021407d026009601d8066005089b9, 0x55013c03500b4028007000e002089ba, 0x3fc089021408100a0024008079bb, 0x5d015c04b017801a003869bc, 0x7f01bc06d025008a01a806801980140020a9bd, 0x8b01fc07d016c055014c04f02300560068014004800e0020e9be, 0x1ec07901cc06f018c03303f80fa03e00f403380340088d9bf, 0x7501bc05d015403e0070014003889c0, 0x1f40650158054005059c2, 0x6401103580cc00e003000b079c3, 0x264084020007001a0064018079c4, 0x3f409d026409703b003800b079c5]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 14)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x7f01f4005000c001017001a005080eb, 0x9b01fc005000c001017001a005080ef, 0x70014003000408a017060f1, 0x9b01fc055000c001027008a021807c019805c00680140018e0f4, 0x27409b007401900f801a00507105, 0x1fc05500140030004066017001a0050910b, 0x9d026c0180030410f, 0x7f0154005000c001017004a00680140038a11f, 0x7f0014003000409c017001a00508124, 0x15404701b0068019004e011001a00389131, 0x7f01f4055017004600680180050012003000a0018c132, 0x22c09601580500118040005001200209142, 0x27408d01fc067015404b012401d0014003000409a00680140038f164, 0x5501140e203800340090022008081a3, 0x7f01d406b02600920230088021007c019805c011801a0038e21c, 0x7d016c055022806a017001a0060014004800e0020c221, 0x1d4071006000e00185227, 0x8d01fc055011c001027007c019805c0068014003000a0018e22a, 0x970244089016c055013404b012401900440ea03a00e20218082011803e00e003000b002a00a16231, 0x15407c01c006a019805c01287234, 0x22c07d01700480068014004800e00209242, 0x3c4091023c01900440e600e002e0098924c, 0x55011c08c022008401206253, 0x12c049011c003014004e00687280, 0x750154088021008001f006a0170050006000e0018c292, 0x1e006c0198052013004a006000e00189296, 0x22407d012c001026808c022806a017005601500460060014004800e00211298, 0x3fc09d025c089020407f01c4063015404d012c04900ec01d0064011001400103f00ea00f803800c002c00a80280091b29b, 0xfe00f822b1, 0x4c01100040fc03c00e003780dc02c892c6, 0x2bc07701d406f03f80f603d072cf, 0x9d0264085000c09a022007a01b00540148048011801a005000e001902de, 0x740190044005000c00103f872e2, 0x55011c08c021006c019062ec, 0x49026808a021804a006800a001882ef, 0x3fc09d025c08f01fc067012401d0064011001400102680880210082016004e01180440068014003800c002192f7, 0x7501ac05501f0066018005c006000e0018a2fa, 0xeda4019000c00101f006a017004a0068930e, 0x27407f01ac08801f006c01a005c013004a01200460018d31a, 0x1fc055011c001027009a01f005c016004e006801400300080018f346, 0x143027407d01e409a01e801a00508352, 0xcf023c08d022c0ec03a802c00a88354, 0x8d01fc06a019804c012800c0028835e, 0x13c09c022007c01a8066018005c014004a006000e0018d370, 0xd3014c04f011c0ee039802e00988372, 0x301f006c01a005c013004800208374, 0x1d407100f801400405377, 0x34c07b01cc013004400500e803000909378, 0x1fc06b012c01d000c07c017805c015004800680140038d381, 0x3fc089021408100fc538a, 0x26c0890218018001853ae, 0x55012c046006000e001863b1, 0x51012403f00a4011000c0ec03900e000b00240080c3bd, 0x274095007403e005053c2, 0x70014003000443e9, 0x14c04f00f0028004800e002073ea, 0x13f027005c00704415, 0x15404701c006c01905493, 0x8b0260086006000e00186497, 0x95022c084016004e011064b0, 0x1d407103f80fa03d00f0036874b2, 0x9d025c08f022407f019c05b015404b012401d00640110014003000409a023008401c806c0188040005184c1, 0x36c05b015c0470104026008074ce, 0xff022c08701fc06d01a403f021084d1, 0x7b015407c01a8068017004a004800e0020a4d5, 0x91021c08300c40ea03980e200a884db, 0xff022c087020c03f009865b2, 0xc08c022005c013804c012000e002095c0, 0xde03700d202c845cb, 0x15404b02200840200018003875d1, 0xb3004c011001400103c00e4038085d2, 0x7f01f407701bc06d03f865d4, 0x274098021807801d8066018875d6, 0x67013c041026808a021808201f005c012004600680180018e5d8, 0x27409b01f406c01580540118014001895db, 0x1c40980238088021806e019800e002095de, 0x27408d01fc07401a00660188014002095e0, 0x7b01c40940220066006001400380080018a5e2, 0x20c011000c0fa03d00f003a80e4036803e00c0b5ea, 0x9a023008401e806c01a0064018885f1, 0x2740850158046001855f8, 0x50409d017409a016001a006075fb, 0xdb016c057011c04103d80e6038085ff, 0x9d022c08601d0068006001400380080018a606, 0x16405500f801800505609, 0x22c07f01ac360d, 0x23407f01d4071000c00101f006a019804c012800e0018d615, 0x1fd026807a0068461d, 0x1ec07300740190044005000c00103f89621, 0x22c07d017001a0060014004800e002096af, 0x25c08f03780d800f803800b876c4, 0x25408d01fc09c022008401f0066006000e0018b6c5, 0x514146025836d1, 0xff01fc06500fc0e80380028008086df, 0x7f019c06300fc0ea03980e200a886e2, 0x7d01dc0570124047011066ea, 0x9901fc075019c09a023008401e806c0190a6f2, 0x9b021c07f01f4055013c06c015886fb, 0xf603d00ec03980b600d002c00988703, 0x26408b020c07f01f407701d407301a403d004c00d000c00103e803200a8028009802200815706, 0x8901fc05f023008a01a804a011801a0050a70e, 0x4fc07d0174055006801800507715, 0x7d01d406b019c035007000a00188725, 0x2740950244086006000e00187727, 0x47003c003000404c01286758, 0x22c08c01300480110575a, 0x1fc07d017c057012408a0168054006801800500120038d768, 0x9d025c049022805a012801a00500100038a76d, 0x55014c04f03f80f403c80ee02c88791, 0x3fc08b021c08300fc5797, 0xff022c087020c07f01ec07301b4069015404f007400500680140039079b, 0x47000c09c025008801f007401a005c00680140038c7a9, 0x3ec05b015c0470380026008078ec, 0xff026c093023408901fc07101ac067018c055013c0470074011001402a0068014003948fc, 0x55011c0e203800340098022008088fd, 0x55014404300c40f403880b402888936, 0x26c093023408901fc06b015404f00ac013001402c00680140038f94c, 0x930244013003400b00040ec00c803000b002a0080c950, 0x27409b01600560060595e, 0x9b022401800184960]
private def patchWords2_1 : List Nat := [0x124043003400303b00e803880c800b00280088b964, 0x7f017c047000c08c021007c01b0066015001a005000a0018e969, 0xff01fc06d01a406500b00280090896d, 0x9b024c085020c07f018c05f013404900fc0120020c96e, 0x9d026c085020c07f01b406900fc03a00b0a982, 0x3e80f403a80e4036803a00d002a0090999a, 0x1f4075026008c021059a4, 0x1430260058006049af, 0x2600900230088021006c019079ba, 0x1fc088021008001f005c0128048004800e0020b9be, 0x1f407b0260096006059c1, 0x9d025407301bc03e0050012003889c6, 0x1fc05d00680180050012003879c7, 0x5b015c05c004800e002069c8, 0x1fc0550230088021008001f0068017004a004800e0020d9c9, 0x7f023008402000640130044010089ca, 0x4fc07d01740540068018005079cb, 0xfd027409b020c00b001403a00a80240088a9cc, 0xff01fc069019406100fc69cd, 0x27409b01f404701d0054013001a00600140018b9ce, 0x15405c011801c003800a001879cf, 0x27409b016c04f024809002200740188060015004c0060d9d0, 0x2c407901cc07103f80f803c879d1, 0x3400103d80ec02d80b000c002c008099d2, 0x27409b01ec055000c08401f0074019805c00600140018d9d3, 0x3f409d026c07d019406300e8024008899d4, 0xb701f407701a40b200f003200a089d5, 0xb701f407701cc06900f003200a089d6, 0x15c05c011801c003800a001879d7, 0x2240570170046007000e001879d8, 0x7d01ec098025808c01b069d9, 0x7f019c08c022004c012001a005089da, 0x143026c07b027008801f006601800180018a9db, 0x134047015001a005059dc, 0x21c08101fc07d01dc06f01b403f024808a01a8b9dd, 0x56d03f80fa036849df, 0x1fc07d01dc06f01b40fe00b079e0, 0x3fc087020c0810098022008079e1, 0x3fc08b00fc0e60388026008879e2, 0x3fc087020c08100fc59e3, 0xff017c04500fc0ec03a002c00a089e4, 0xdb026c087020405b015c026008089e5, 0xb3004c011001400100c0024008089e6, 0x63025808601f0066007000e001889e7, 0x3e80f403a80e403880da030879e8, 0x25409100f8014004059e9, 0x34c07701a4013004400103a00e000c00280080b9ea, 0xbb026c087020405b015c026008089eb, 0x9d026408b020c07d01dc05b0144047010403d003400100d003000a80220068010002949ec, 0xff01fc06b019c06300fc69ed, 0x13f026c00f000c001017001a001889ee, 0x24409601d80740198014001879ef, 0x50c09b0224066018859f0, 0x5b013407c0198060017001a003889f2, 0x1ec0690198018001859f3, 0x124047015001a005059f5, 0x470230088015001a005000c002089f6, 0x17c047023008401b0064015001a005099f7, 0xf1006401300440e203600d2030889f9, 0x2ec05b015c0470104026008079fa, 0xd3004c01100040fc03c00e0037089fb, 0x16c057011c04100e8026008079fd, 0x7f018404c012800c002869fe, 0x12c09c0220084020005c0120018003899ff, 0x4b011c09c022005c015001a005000c0020aa01, 0x7f01d406d012c07c019805c01188a02, 0x4b012405400504a03, 0xff01fc067018c06100fc6a04, 0x7f01cc067018c06100fc01d006401100140030004ca05]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 14)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0xbc0f203b00ea038803200a8702a, 0x1fc005000c001017005401287031, 0x8901ec029004401c00186035, 0x7d01e4015004406800286039, 0x1fc005000c001017001a005070e7, 0x8b021c05b010401500140540128048006000e0018c0e8, 0x1b000420eb, 0x1fc04b000409a01a8068019805c015001c004000a0018d0ee, 0x3f409d025c0950380034008070ef, 0x2bc0ad02d8034008050f0, 0x4f01040fa03a00e400e802e00a00240080a0f3, 0x1fc005000c00101f00660170054012890f6, 0xcb03040de02f80b802b860f7, 0x15b40de03680d402d050f8, 0x7f0154005000c001017001a0050810b, 0x7b011c03b0074019004409a022807e01f007401a005c0098e116, 0x24408f01500520108511f, 0x9d01fc04b000c001026807c017005400680140018c121, 0x6401503d80ec038003800d002c00809124, 0x3ec0e903b003800b05127, 0x56a03782128, 0x301f00680170054013804c01200140020a12b, 0x5b012401800184145, 0x99024c08b01e407301a4063009c01b0034005000c086020007a019003a00e003000b002a00a00240089814e, 0x9d026407f01ac06700fc01c006000a0018a155, 0xe1004c00d00040e800c802c00a0815b, 0x15405c012801c004000a00187164, 0xd50054011003400b00c002c00a88167, 0x124015004406a0028518d, 0x7b00a4011001c088003861ad, 0x55012c047000c06c01a0064006881c1, 0x7d01e4057012c015004408c02200840028a203, 0x5f012405c007000a00186214, 0x7101bc068015005201206220, 0x1fc04f011c01d00140030004066017004a00680140038d231, 0xeb032c059013c04b01146251, 0x27407d01e4015004408a0028725f, 0x1cc06f014404f004c01103780dc02b89280, 0x9d026407d01e40770220086021008001c00480070018003800a00190282, 0x3fc0e701fc05f0018528d, 0x8401b01f807a00605294, 0x37409d025c09503f8529b, 0x7d01f807a0060014004000e001882b7, 0x6b018c05f011c04c012062b9, 0x7d016404b006c015004409a02500740120a2bd, 0x99022c019004408001f807a015082c4, 0x7d01e403900c4015004407e002882ca, 0x3fc097024c0890204015003400100d003200b00280080d2cb, 0x5e01700540068014004862de, 0x7d01dc05d0134044006062ed, 0x89017c049022842ee, 0x134015004405c013852f0, 0xdf022408103f042f7, 0x8700e0018001842fd, 0x22c055023005c012001c003800a00189300, 0xaf01cc06f01ac06300c802a00888302, 0xff03b407f01ac0e200a802600888310, 0x8b01f407e01d00700140048010001c0068018003800a0018e315, 0x7f0014003000406601700540128831a, 0x9d026c07f01ac08801b00680150052012001a0038c336, 0x9101f407501ac051011c09a01e8068019005c01500520130048007001a00392350, 0x1fc063023006a013004a01207359, 0xfd0274097007401903980380098835b, 0x7f01ac05b0054005012001800388362, 0x8901a806601884363, 0x8b005409401e8078019005c0120040007001a006000e0018e36e, 0x13f019c047000c06c01a8068017004a007001a0028c37c, 0x14c05e015001a00505381, 0x7b016c08801f8018005000e0018838f, 0x22407b00a401103f0539e, 0x9d025c09501cc06f014404f004c01103f8a39f, 0x1dc05107f007e01e8074007001a003893aa, 0x6f0184092023008a01a863b5, 0x9d026c07f01f406b0198054014804c01280480018c3b7, 0x1300040f403a003400c8028008083c4, 0x1f40790054011022805c006800a0020948d, 0x53013c07601c006001406495, 0x27408901fc0290074011000407c01a0949a, 0xb002b00a8029002c0090018001884a2, 0xb50054011003400b00c002c00a884a4, 0x5b015c04f01140f600e802e009084a7, 0x3ec05b015c0470104026008074a9, 0xcf01cc06f01ac06300c802a008884b4, 0x8701fc07d01a40410044142023808c022007a01a8048006800e002904b5, 0x1300440ec03a803200c002c00a884be, 0x5b0104009000c0ec039003a00b002800900220080c4c1, 0x16c057011c04103f8026008074c4, 0xfe03e80da02e844d7, 0xf10054013004400300d0032008884e8, 0x1f40750198052013004a006000e001894f2, 0x314057011c04503d80e6009875c0, 0x7301bc096025008001d065d7, 0x97024c013004400100c8030008085dd, 0x7b017408801a0014004800e00280080010a5e0, 0xe1df878003835ee, 0xef01cc06f01ac06300c802a008885f7, 0x1ac0690060360a, 0x9d026808a021808201e80740188052013004a006000e0018e60e, 0x1fc059014404b000409a021006a0170048010001c0060012004000a00191612, 0xcd005400d000c00100d002200808618, 0xed005400d000c00100d00220080861c, 0x25c091022401300140ec00c803000b00280090b61f, 0x4fc07d05003626, 0x8701ec08001f8018005000e0018862d, 0x1fc069017004e007000e0020767c, 0xb90064015002400100d0028008086cb, 0x1ec07c01a006001700480068014003800c00200060000d6d4, 0x9d025408a0218052013004a006000e0018a6e0, 0x1c4069016c0050004018005000e001896e3, 0x7f017405b006046e5, 0x8701fc07d01e406b00fc01c006000a0018a6eb, 0x4f012c07401a0060012066f6, 0x9d026c01300440ea038803c00e803200c002a0088c6fa, 0x4f006407e01d805c00f801c003886fc, 0x89017c04901044706, 0x1ac05f012c3707, 0x14404f03f80fa03c00ee03687709, 0x1f407b016c01100700060000770d, 0x16c07401a005e015001400207714, 0x5d016c03d00d405e00506725]
private def patchWords3_1 : List Nat := [0x22407f01a43742, 0x8901f0060007000800006758, 0x7f016c055005406a0070018003800a0018a763, 0x22408101c806c01a804c011801400380060000b767, 0x4fc07d01ec376d, 0xddd4011003c001ddf001400487781, 0x1fc06b013c07401a005c0120040007000a0018b787, 0x89016c07801c806c01a8068007001400380060000c79d, 0x7c016804e011801c006800e001887a1, 0x13c04101c806c01a857ae, 0x8900a401b0044009001867af, 0x7ec1fc01f037be, 0xfb03dc05e015001a005067d6, 0x930260086006000e001867d9, 0x3fc07f01dc06f00f40f203a003200a0012004000c0028d7da, 0x4af401b4af837fc, 0xda440380060381f, 0x5f011c07c01a001c00206820, 0x8901f003e00f001c004800e00208827, 0x7d01ec01a00500120038682b, 0x5d00f407c00f801c00680140038882c, 0x5d01f005a00f801c006801400388842, 0x8901ec079007000800006849, 0x7b017c049022005c00f8014004800e0020a856, 0x12bb00e403500a401b00706857, 0x1c806c01a805c011801c003800600009858, 0x13c04d011c08a020805e016801c00500060000b859, 0x1d004400d0014485e, 0x1d00e002c00604862, 0xc40f803b80e4038803800907867, 0x11021808200f0028008001c00280060000a869, 0x7f01e8070004000a0010686b, 0x19002c09402200800000686c, 0x57013c08a020805e016801c00380060000a8ac, 0x1fc05b005400f017801c006000a001898af, 0x27409b01ec07e006058d5, 0x89026007c01e007201b005c016801c005000e00200060000e8ec, 0x7101bc0740150052010868ef, 0x1740570268084020805e016801c00389902, 0x1ec07401a0054014804801007903, 0x7b01bc090023008a01a005401480480100a927, 0x9d022407f01ec06f016409801680540120042006000e0018e934, 0x22407f01ec06f0184092015805001309951, 0x22407b01d406f0248056014004c006000e0018b95f, 0x7f01a405f01244961, 0x5e015001400484962, 0x7b01f0068004800800006969, 0x27409b01fc063017c05b015c03f022808401a8060012801a0038f96b, 0x15004400d002c03400c002c00a8898a, 0x7b01a4018001849a2, 0x3677005400b006000e001869a7, 0x124015004407c002859aa, 0x27408d0068014000859ac, 0x1ec05f017439b2, 0x1f407b006039bf, 0x7b01f006a004800a001869c1, 0x1b004407c01a00600070018002889c3, 0x1fc05b00540050218018003879c6, 0x87007408001f8018005000e001889d3, 0x7f01ac05b01640150014018003889d5, 0x154045017001c003800a001879d6, 0x12408a021804a007001a006000a001899de, 0x21c05b01f807a0070018005000e001899ea, 0x8b0174057020805e010001c003889ec, 0x16404900a4018001859f1, 0x1fc015004407c01a805a012801a002899f3, 0x1fc06700e0018001859f4, 0x7f0124015004407c01a804a002889f8, 0x9d022c071021807a019801800380060000a9fc, 0x8b01fc07d02680820180006000089fd, 0x12c04900603a00, 0x71018c08e022000e00206a06, 0x57013c092023008a01d0062018004a010801a0038ca07, 0x49005401100284a08, 0x23808c0220084020006801907a09, 0x274084020807a01e006401887a0a, 0x7d01d406b01f801800386a0b, 0x32407701c4069037803e00c07a0c, 0x24c0890218066018000e002800600009a0d, 0x590104026006000600006a0e, 0x21c07e01d001c006001400187a0f, 0x8f020403c00a001c003800800008a10, 0x1fc06b005405c01500520130048011001c006000e00280060000fa11, 0x89002800600084a12, 0x63018407e01e807601d006c01a801c00680180038ca13, 0x7d0198060001800200006a14, 0x16c04a011801c006000a00187a15, 0x5701e806e01a805a006800e00288a16, 0x16c05701c806c01a001c003800a00189a17, 0x9d013c04b01e807601c006c01a006401500520130048006000e00190a18, 0x54013004409a021807a01a8068017005401200400070018003800a00191a19, 0x13407401a0060012001c006800e00189a1a, 0x5fc09d01e404f012c08801e807601d00680120ba1b, 0x930244089006000e00186a1c, 0x6b012c041017001c00386a1d, 0x9d015407a01d006a0198062017004c012001c003800a0018ea1e, 0x7d017405b00604a1f, 0x141027408501e407a019801800188a20, 0x1e807001a801000285a21, 0x1100240e4038003000a002400808a22, 0x590170046009801c006000600008a23, 0x21c05501f801c006001400187a24, 0x55017804e007001800386a25, 0x5400f007001a00005a26, 0x5b014c00600004a27, 0x1f807c01e83a28, 0x3b87da4407901c401800406a29, 0xee1f98b024403f00e408e006000e00109a2a, 0x8401e8078019005c012004000680180010aa2b, 0x16c01d01f807a01d05a2c, 0x1b005400b007001800186a2d, 0x7f01ac05b013c005000409a01d807401b00600170054007001a003800a00192a2e, 0x91023c09a01e807401886a2f, 0x23c08b01d807401805a30, 0x6400b01d807401805a31, 0x7f016c03b00e001800186a32, 0x7400d00603a33, 0x55013c08c022806c01a86a34, 0x9b023007401b00680180048007001a006000e0018ca35, 0x7f018c055013c08c012804801088a36]
private def patchWords3_2 : List Nat := [0x73019c064006801000106a37, 0x27409b018c05b013c060006801800389a38, 0x63026009601a0060017005401200400060aa39, 0x7501cc07100c40f403c80e800a08a3a, 0x12404703b80e803980ae00b802800989a3b, 0x15c04902d00a000d002800807a3c, 0x7e017805a015805200686a3d, 0x22407e01e8078006000e00187a3e, 0x26808201f807a01e001800387a3f, 0x1fc079018402100605a40, 0x99006c088020001400206a41, 0x99020402100604a42, 0x154051006000e00185a43, 0x1b406101e801a00385a44, 0x1e407c018005c014004801007a45, 0x1f006a0170052014004a007000e00189a46, 0x8701fc06701a04a47, 0x10405c01400300070018005001000009a48, 0x12405e0160046006000600087a49, 0xe403000a801c006801000287a4a, 0x5500e403500bc027006000e00188a4b, 0x5500e403500bc01500f001c006000e0018aa4c, 0x19c055016004e006000e00187a4d, 0x7b01dc067017005201206a4e, 0x20c081013c074014004c0128048011001c006000e0018da4f, 0x254091021801c006000e00187a50, 0x2680940248082020007401887a51, 0x18c055013c09a0250092020808001d004c0120044007000e0018fa52, 0x274099025c08f0234089017c05b011c041009c02000680180038fa53, 0x27409900f802e007001800387a54, 0x9d026408b009801c006000a00188a55, 0x5e017005200484a56, 0x39007403e00504a57, 0x1d00b0028009000800106a58]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1 ++ patchWords3_2
private def patch3 : Patch := patchWords3.map (unpackEntry 12 14)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x110270201e, 0x25c08901d407301bc067018c047004409201b004c00300060000f0e0, 0x11027020e2, 0x55013407c01980600068014003880e4, 0x264091006400b020050e5, 0x24c08d022407d01d407301bc069016c05701440470114041006401300440030038006000150e6, 0x3bc097024408f0204030008070ec, 0x7f016c04d004408a01b001a003800c0020a0f4, 0x16c049000406a019804a001870f5, 0x24c08f01d8070018050f8, 0x9d025c08a01e806a018860fa, 0x97022406f018c04701e8064018005a0070a0fd, 0x5b0134049002c05e001860ff, 0x7f01ac0410014003000405c015001c0038a100, 0x9d023405d011403d004c00503a003200a0a107, 0x57012406a019806201186108, 0x6f01ac03c009801c003800a0018810d, 0x97024408f020407501c4055014c04f008401d00640110378e116, 0x7f007400b0014001017001a0050812b, 0x1cc06f01ac06303f80ee00c802a0088913d, 0x5b0134011022808801b000c00208140, 0x1fc06f01ac063016c005026805e017001c0068010003800a0018f148, 0x5d015c04d017801a00506150, 0x7f01bc06b018c05d016c051011c045010c015001409a020807a003800a0019215a, 0x1fc06b017405b026807a01d807001b0918a, 0x7d01d406b001c07a003061a4, 0x7f016c011023008a01b0068006800c0020a1cc, 0x22407f0074005000405c006801400189203, 0x7d01d406b0030421a, 0x27407701bc019022808201e807801b006a019000c0018d21c, 0x22c08601c006c01a80640178056005000e0018b222, 0x15c04d01f0066018005e006801400389226, 0x16c0960230088013000c0020722a, 0x22c0710270092020807c01d007201889230, 0x9b02700940220084020007c01a805e01700560060c231, 0x9b01fc06b027008c0220060014804c0128a236, 0x504093020406b02180820198064018800e0018b238, 0x97024c07501cc06f019c063016c057011c0de037003a00d002600890246, 0x7001400301d80740180624a, 0x21c07f026808201e80680190724f, 0x27409a020807a01d006401887254, 0x67015404f01b006a014804c01288256, 0x6f018c00f000c4259, 0x6c05c01200400020525a, 0x174055007403e00505260, 0x204055011c03f006408c013004a005000c0018b261, 0x820200066019006201806262, 0x1fc077015407c01b0066015804e011801a005000e00300080018f263, 0x27408a020807a01d806c01a806200309264, 0x7f01ac019002c05801380440050826b, 0x24408f017405b014404700f801c004000e0018b28c, 0x26c08b01a409c0250088020007c01a80560060b292, 0x21808001c006c0190048010001400200060000b298, 0x7601b0066015801a005000c001882af, 0x26407f01ac09c026808601e872b2, 0x16c055011c06c01a0064013072be, 0x7d01ec075013c08401e006e019005e0068014004000e0010e2c0, 0x1c405b011c088021006c019004c011000c0020b2c3, 0x16c07c01b8068019805c013872d3, 0x2bc097024408f0204030008072d6, 0x16c05101240980218082016072da, 0x324097024408f022407b01dc07101ac0630164053013c049010c019004c011037803a00a952db, 0x7f01ac063017405b014404701140fe038801c004000a0018e2dc, 0x5b011c06c01a001a005000c002082e0, 0x7f01ac063017405b014404700fc0ea038801c004000a0018e2e8, 0x24407f01ac05d016c05100540050268098021008201e80540148042003800a001932eb, 0x7501ac064016004e011062f0, 0x274097023c08d03f852f2, 0x16c07801b0068019004c011072f4, 0x16c00f01f807801b805c0050012001892f5, 0x1b001c22f9, 0x1f405b001c07e01e807801b806c01900480050b302, 0x7400f001c3308, 0x7d004c00f001c07e01e807801b00640050a313, 0x1f407b001c07801b806c01900460030931c, 0x7d01d405b01f807a01e006e019001a005000c0018c329, 0x7d01d406b01f807a0030632c, 0x5b010400f000407801b806601188331, 0x27408d001c0050228060017004000509346, 0xb00040e6038802a00980220080834d, 0xb00140fa038803a00a802400888356, 0x55011c020005000600006358, 0x2c007000c00101e806e0190735a, 0x7d016c04d012407801b80660118835c, 0x27407f01ac05f002c08c021807801b004600500100030d35f, 0x36c07b01cc06d01a403b00c87360, 0x13001c07a01e006e01b006400308364, 0x5d01e006c019005e006801400488367, 0x1f407501ac00c00185368, 0xcf01d407301bc06300d00320088836f, 0x1ac05c014801200285370, 0x7401100343373, 0x9d0234067016c05701f000e0010837f, 0x37c08b021c0ea039802a00987383, 0xeda409d023405b002c00701e806e019006000500120030d384, 0x99022c082015004201006385, 0x1f407501ac07a00305386, 0x8d021807a0190062007000600008387, 0x4d0064009022808601280140018838a, 0x1b002405401080400050638b, 0x5b013401b00184394, 0x7f015c04f0114005000c0010150839b, 0x8d021407b016c04f00ec019003400701f807801d806e01b005e0170034004123a2, 0x5b01340680180006000063ab, 0x3b6c004000c000043bd, 0x27408301fc07501ac05b023007a01b005c0150046010001c006800e001913c5, 0x1fc07501ac067023008401b073ca, 0x570074011026808a020805e016883d3, 0x59012407a01c006a01286401, 0x8d003c01800400060010641f, 0x97015c08601f806e019800e00188492, 0x19003c00c00184494, 0x8a01d806c019005c0128046010801c003000a0010c498, 0x234088020005c0150048010074a8, 0x47017805c0070012004064ab, 0x3a4057013c0190024007039003800b80260090b4ad, 0x26c08501ec07e01d80520128012002894ae, 0x85025807801d806c01980540120040007001a004000c0028e4af, 0x1f407501ac04f00c4007017802e00980100038b4b1, 0x26c0990170048010054b3]
private def patchWords4_1 : List Nat := [0x99024408f013c08c0148048010884b4, 0x354057013c019005400700e002e009894c2, 0x9300ec03300c408a0068010002884c5, 0xfc02b00640ee039003800b800e001094de, 0xaf023c08d022c0ec03a802c00a884e1, 0xeda796d0077b6c006854e2, 0x5b00fc03b0084094022005401208511, 0x1f4075017c05d013c01400487516, 0x1dc07501bc062014804a0108751b, 0x1fc07b027001c004800a00207528, 0x27409b01f4075015005200500120000954c, 0x4d011c01a0050455e, 0x5b025808a021806c01a804a00700060000a572, 0x2740990244085016c057013c04d0150957b, 0x6400b02580940200558a, 0x23400d025809400005593, 0x27409901fc06700b801c006000e001895a7, 0x5b011c045009c0220068004000885ad, 0x9d01fc067026808201f0078018805c0148048006000e0010e5af, 0x57012c09402200840200018003885b0, 0x5400f000407801b0018001075b4, 0x1dc073006800e001055b5, 0x8d01ec07301f00620170052012085b6, 0x27408d01fc05b004c011002407c019801c0068b5b9, 0x37c08b021c08303a80e6038875ba, 0x23401b004c07c01a005c012075bb, 0x93023408501fc063016c051001c00301f0066017004c0128042007001a004000e001145bc, 0x2680840150052010801a004000e001095c1, 0xff022c07101a403f00a4011000c0e603400b00098c5c2, 0x8d01fc05b001c00301f0066017805c007001a004000e0010e5c6, 0x23407f016c013001c00301f0066017805c007001a0040d5cd, 0xf00340180040006001065ce, 0x3b69d9cc01d003c45d3, 0x7f019c03100600100030006001085d8, 0x8d01fc06700600100030006001085d9, 0x8d003c00d001845dc, 0x13f0270086019801c001865df, 0x8d01fc06b0198018004000c001085e6, 0xfc038006000c001855e8, 0x1f80180040006001055e9, 0x14407e0070018004000e001875ec, 0x17c05c014001c00600140040006000095f0, 0x1fc05f00fc027001855f2, 0x1fc05f00fc006000055fd, 0x1fb017c04f02000680180048010001a0050a5ff, 0xd101cc07101a40b202a003200a08607, 0x1fc06701300480110560f, 0x700180048010003800600107612, 0x14c05e015801c006001000387615, 0x88021004c01200440100661f, 0x7ec065026809401e801a0050762d, 0x19c01c0060010003800600107633, 0x15c053006800e00105636, 0x9c014801c00600100038006001086bc, 0x1fb0274091021c06501e807601d006600680140018c6bf, 0x14c0470110010001056c4, 0x27408501d8066001856c5, 0x9d026c08401300480110018001886c7, 0x24c0870210010001056c9, 0x4f013409a0210052004000e001086ca, 0x7b011404e007001a006000e001886cd, 0x274085014c0100038006001076ce, 0x23c06f024808c022007201c006a018805401480420060d6d0, 0x69014801c00600100038006001086d2, 0x15407801c806a0188052010876d8, 0x9102480880150052012001c006000e0018a6ef, 0x15404b006000e001056f0, 0x1bc05f010c07401c8062014801c006001000380060010d6f3, 0x6f01d00720188052010801c006001000380060010c6f7, 0x9d021007a01e00640068018001086f8, 0x21408300fc0e403880e0008076ff, 0x27409901c406f00f801c006001000389704, 0x7f016c05900ec01800186706, 0x1c406f00e8024004000e00107710, 0x4d010c01c00680180038675d, 0x43017801c006001000386760, 0x1ec0770270092022057a9, 0x26c08b01fc0690144094022007c01a805e0168056015004a012001c006117c9, 0x16405100f8018004057ca, 0x184064018801a0060004000877cb, 0x9601d806c019800c0018685e, 0x7d01f807a017801c0050012003888c3, 0x7d017405901f805e006068c4, 0x7f01a407c007000a0018692d, 0x7101a40e4038003000a0024008089ea, 0x690174057005407c017801c006000e0018a9f8, 0x16404b0250088020005400607a59, 0x17c04d027006a01285a5a, 0x3a6d006c015007001800186a5b, 0x174057017805a007001a003800400089a5c, 0x7d01dc06f005407a01a801a00088a5d, 0x224015027007c007001800187a5e, 0x9c0218076019805c014804a007000e0018aa5f, 0x8901a407e01e80520128042006000e0018aa60, 0x8f0260086006000600086a61, 0x1dc01501f807a0190062007001800380060008ba62, 0x1dc05501f807a017801c006801400389a63, 0x1bc061013c04101a85a64, 0x270086014804c012801c003800600009a65, 0x7b027008601f801c005000e00200060000aa66, 0x55027008601c806a0188056013001c00380060000ca67, 0x1ac07c007000800005a68, 0x7d017405701f807a016804200508a69, 0x5701f807a017801c00486a6a, 0x1ec06701f83a6b, 0x55023006c01a0066003000800188a6c, 0x1d406f015404f01b05a6d, 0x530124047009c01300140ec03a002c0050aa6f, 0x15c04f024808a02085a70]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 14)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0xe9ac01b00543012, 0x7b01e4055014403500b40240068018004000e0010c042, 0x7f01ec06b017c074006001000008049, 0x6a00c0010002840ee, 0x25c08901fc07d019c060000070fd, 0x26c091020c07f01c4069017405301140150168b109, 0x89005400701d806e01a8611b, 0x25808a01a005c012801c0068014004800e00280080010d12a, 0x27409701540530144045010c013003400b00040fe03b00d000f003400c002a0090022008151a3, 0x2680900228010002851e3, 0x5100440960218082010801800180020000a208, 0x22407f01f4067006c5209, 0x26c089020407f01f406700d407400500060000b246, 0x8901fc06b019c09401d006e01380140038a26b, 0x22406d023007e013001a00500080000926f, 0x6f01ac0de03700ce032803c00a8827d, 0x1f407501c4013001c001023007e013001c0028b289, 0x1fc07d01b406201500420100728f, 0x9b01fc04b025008c022006a013001c006000c0028c292, 0x23c08b0158054010052b7, 0x7301940530104019005400900040e8039003800d003200a0024008102ba, 0x3500f803c0070010003862bd, 0x5b015404701b0068019062be, 0x7f01ec06b019c0740140042004082bf, 0x7501f807a012801c0068008000082c4, 0xff0214081017c04900fc62d7, 0x204057012401300040b400f803400c80280080b2df, 0x9d026c07d01dc0940248018005000e0018a2ed, 0x19002c094022007401a062f3, 0x1fc06b010c0700168050004072f6, 0x12c098025808c017805600700140038932a, 0x8901ac067016c04700406350, 0x7f01ec06b019c05f002c07c01d007000700100038c35f, 0x19c08801a005c0128048007001a00500060000b37c, 0x7f026007c01d005e0168056015004200700180038c3ae, 0x7b017c013000c001f1a006a0070014004000a0018c3eb, 0x8b017405b023807c01b8066004000c0010a426, 0x27407f01ac03f025808c022001400100020000b42d, 0x9d01fc06b001c07401c001800500100000a431, 0x6701f801a0040445b, 0x340180040006001054a2, 0x1f407501ac051013c04700c400701780100038b4b1, 0x4f01e8074018805e0168054004084b2, 0x7f015409602480900230088021007a018801c006000e0018e4b5, 0xff023c07f019406300d402f009c08801d00600088c4bc, 0x98023807801b8066019064bd, 0xff020c08101fc06700fc64ca, 0x7f01ac07a01d00180050010000084cf, 0x1f405f013c045006405c01680560140046010001c00680140038f4d6, 0x154049013801c006000e001874e6, 0x7001405e01504511, 0x1fd01fc071018404b026809401e00620118044010801a0050e52b, 0x7b005400701f807c01b8654d, 0x274089021400d01e007601c006c000095af, 0x1fc07b01d406b019c05f012400d01b80140040b5bd, 0x7d014c0760198046007001a006000e0018a5ce, 0x7d0174053011405a005065db, 0x15404f0258092024008c0220050012095e9, 0x19002405c014004a007065ff, 0x274093026808c022008401f006c01a8066017005a0070018005000e00191606, 0x5f012406a019806200606612, 0x7f01f406b01d0018005001000008615, 0x9a025809001f007201a005c014001a0040a61e, 0x224015001c07e01a85653, 0x99022005c015004800700140020867e, 0x1c005e014801c00600100038006001096a1, 0x13f027008801a001c002066ad, 0x97024c09a006800e001066b2, 0x26c07f017408c022008401f006c019801c006000e0018d6bc, 0x5b016407401a00600170010000086cf, 0x1ec06f017406c01a805a007001a00600140038b6d0, 0x8901fc07b01ac05f00740050068014003800c0020c6d6, 0x26c07f01f407100d402f01d8026008001a006000e0018d6eb, 0x8f01fc07d01e4065018c098024808c022007601d006a014804c006106ef, 0x50c098025808c01b056f2, 0x1fb01f0066011801c001866f3, 0x53011c010001046f7, 0x9d026407a01d001a00506704, 0x13f01f405d006801800506715, 0xd5005400f001c0ee039802e00988718, 0x9d021c07d01dc084006001000380060010a719, 0x27408901fc00b00140010170054014804c0128042006800e0018f73d, 0x9d01fc05d002c09a023008401f007601c006c01a801c00680180039075d, 0x17c04b01d00680180048006000e00109761, 0x8401f0070014801c006001000380060010a764, 0x5101240ec039003000b002800908768, 0x7f01f407901c4065018c05f023007401a00520130048006000e00110769, 0x7d01dc07000600100010676b, 0x1fc005000407a01d0062017001a00509791, 0xe501fc07d0194479b, 0x3fc05f0134049011403f00a077aa, 0x9d024408401500520108018004000e0010a7ab, 0x7d01e00660060006000867c6, 0x9d026c08f021c08301fc07d01e407301c4065018c057013c04d01240390054013004400d002c003000408801d001c006800e0019e7c7, 0x57012403900bc015004400d002c003000403400c002c0088e7c8, 0x14c05e0168010003857c9, 0x26c08f01fc07d01c403500bc0680180026008001a006000e0018f7cf, 0x1fc07d01cc001025809401d001a00600140038b7d1, 0x8901ac067016c01101f867d4, 0x1fc05d0258090023007a01d006201500500060b7d6, 0x9b024407f01c406d0114098024808c02200840198064018801c0068012004000c002947da, 0x230088021005c0138048007000e001897db, 0x258092024008c0220084014004c012097dc, 0x13c08c022806c01a805e0050002000097e2, 0x1fc06701d005401480480068010001097e4, 0x21c07f019c37e5, 0x9d021406b019c005000407c01b8034008001c0068018005000600090802, 0x4901780500040480e, 0x19005408c022805c013004a0118881b, 0x24c06b0220068018001400380080000981d, 0x6b019c05f006405c007001400188838, 0x27409b01fc0920230088021007c01b0068019801c006000e0018f866, 0x1fc06d0134074019804201007868, 0x4d010c01c0038486a, 0x1fc06f0184092023008801a07870, 0x13003c003007001000286879, 0x17805c016804e0038587a, 0x7f00fc096023004c004000c00008886, 0xddcc019002c01a00085887, 0x1fc051004400f016804a010801a00089889]
private def patchWords5_1 : List Nat := [0x12404701f007001a805c0060789a, 0x1fc09a023008801f007601c006c01a0066018001c006000e0018f89b, 0x51013c00b02600920230088021007a01b006a018805e016801a006000e0019289e, 0x27409301bc05d026808c021007a01b006a019805e01680460070018005000e001938a0, 0x274093006c09a0230088021007c01a8066017005a0070018005000e001918a2, 0x9301ec06f018409a022008401b006a019805a01400440070018005000e0020006000148a4, 0x24c07b01bc061004409a022008401b006a019805a011001c00600140038006000138a5, 0x8b01fc07d016c09a01a805c01500100028a8aa, 0x6f018c096024008c01b068ab, 0x27409501fc0690134088020007c019801c005000e00200060000f8ad, 0x7f016c015003c05e007000a001888af, 0x4b012405c0070014003868b0, 0x6400b00680100038006000878c1, 0x12c08c0220084017001c005000e00200060000b8cc, 0x8501740550124047006408c0178058015804e00700140038006000108cd, 0x21405d0154049006408c01a80620178058015804e00700140038006000118cf, 0x214067016c088015804e0130044007001a005001200380080000f8d1, 0x9d01fc06f018404b0064013002c08801a8068019801c0038e8d8, 0x9d0254084016004c011068d9, 0x20406c01a804c012858dd, 0x9d01fc04d006400b022008001f00660070a8eb, 0x13407c01c806a01a0066017004a007001400380080018d8ed, 0x5d013407a01d0062010868f3, 0x7f01a404d022008001e8074007001400380080000c8f7, 0x13f0274068018005a016001c006801800500080000c8fa, 0x19003c00b01e8074018868fc, 0x16c04b000405e017005800607908, 0x6400f01e8074018801c0000790b, 0x9101fc04d0024007000c001026008c0050012004000c0028e90f, 0x24c08901fc08401e8066018801a00109917, 0x7f019c08c021000c00106918, 0x22407f023008401e80620068012003000a0010b919, 0x5d016c092023008401e006e0198012004000c0010c922, 0x7b01b40fa03b00e803900e200a00240088a927, 0x6d012c07e01a001a00500080000892b, 0xd3004c011001400103c00e40380892c, 0x8b01fc06d014c05100fc00f00040100030a930, 0x17c045027007c01a806601187931, 0x5fc015026808a021007a01a806400689935, 0x53011401b017001c00386942, 0x27407d017c07a01d005a015805401380140020b944, 0x27407d00fc098025808c01a006000a001c00500080000d945, 0x274089015404f006400102600960230068007001a005000e0020f947, 0x9d026c089015404f0004068007001a005000e0020c94b, 0x27408901fc03f02600960230068013004a007001a00500080000f94c, 0x8901fc07b017c00101d806e01b006a007000c0028c968, 0x7f019c06100fc00600006981, 0x97021405f0168048006869aa, 0x8d01640510060010003069c3, 0x8901fc06d026008c01a004c012801a00500080000c9cb, 0x6d018401a003849d4, 0x6d01a407e0068014000069d5, 0x1f807a01a805e004000e002879db, 0x16c07e01e001c0060008000079dc, 0x1cc067005407a01a8064004079ea, 0x1f405b012400901f8078007079ee, 0x1c406701f839f0, 0x24c08501d8066001859f8, 0x7d01d407101ac0350070010002889f9, 0x8100d0014000049fa, 0x26c08101f4075019c035006c7a01, 0x27409b0224098016005601307a05, 0x7f01a406a012804601086a11, 0x89025808c01d807001b001800188a15, 0x55011401b01c806c01a86a16, 0xf19c01d001c3a19, 0x1dc06f024808c022806c006800e00109a23, 0x55013c090023008a01f0066018004a00680140038ca2e, 0x1fc05d015c07c013801a00387a39, 0x7b01e402e009001a006000e00108a3c, 0x7400701c006c01905a44, 0x22c07f01f4071019c05b01507a59, 0x7f01e4073019405101e805a0128042007001800180020000ea5b, 0x16c059015407c01b806801387a67, 0x8901f006e01a005a013801a00388a6e, 0x25c091023c08103f803000807a71, 0x7b019c04f01f0068018005c01208a72, 0x61018805a0160042006801800088a73, 0x7b019c07c01b8068018005c01208a74, 0x1d004408c022006c01a06a75, 0x9d024c085020c0810124015023008a021804a01180100030ea76, 0x13f01ec068004800800006a77, 0x1f0070018001000005a78, 0x1fc0510044068016804a010801a00200020000ba79, 0x9d025c05a010801a00086a7a, 0x11026009601e007601b001a00088a7b, 0x9d0218080001800200006a7c, 0x25c081004400b0218054014804200600060008ba7d, 0x18c0960238086019800e00187a7e, 0x77019c063016c047006800e00108a7f, 0x7f019c005000fb6c017001c0068014004000a0018ca80, 0x1fc09a0238088020806c01a00640068014004000a0008da81, 0x50c09d01f405b022007601a006601500180018ba82, 0x22c07f019c01a0050010002800600089a83, 0x124047005001000385a84, 0x1fc071019c02700405a85, 0x18c04901a80660050010003800a00189a86, 0x7f01980480118014004000e00280060008aa87, 0x17c06a00c001000285a88, 0x7f018c057022808801980480118010003800a0018ca89, 0xd022807e01a805e004000e00288a8a, 0x5f022008401f006a018801400088a8b, 0x4fc07d01b4062006801400087a8c, 0x7f011407c01a0060012004000508a8d, 0x19004407c01b806800706a8e, 0x7400700083a8f, 0x7f4061016c066018804601087a90, 0x17c019022006c01a0064017004a012001c00680140018da91, 0x67002c009000401c004000600108a92, 0x234067002400101a005e017001c00680140018ba93, 0x5f011c06c01a0064012001a00508a94, 0x7f019c013f1a005c007001a005001000280060010ca95, 0x57012c05e007001a00386a96, 0x4b011405e00504a97, 0x21400f000408c015804c00287a98, 0x1f407b012c07e017801000387a99, 0x13f01540190024001019005801580440050012003800a0010ea9a, 0x1fc05d0154019002400101900560110012003800a0010da9b, 0x24c087022801000285a9c, 0x1fc07b016c08c022808801c806c01a805c004000a0018da9d]
private def patchWords5_2 : List Nat := [0x7f01b406a002800600086a9e, 0x23408a002800600085a9f, 0x1ec01d003408a01a805e004000e00289aa0, 0x1ec073015804600185aa1, 0x14404701d007201a05aa2, 0x19003c00100184aa3, 0x1fc07b017403f022807201a805e0070010003800a0018daa4, 0x1fc07b017408a01c806a0198058015804e013004601100420070010003800a00113aa5, 0x7501c4066016004e01186aa6, 0x7b01a4066016005601186aa7, 0x15404b0260096023005e007001a00389aa8, 0x260096023005e015804e007001a00389aa9, 0x26c07100fc00d022806a017801c004000e0028baaa, 0x22c0670050010002800600087aab, 0x2740860200076019806201807aac, 0x22c08c0220048011001a00387aad, 0x8b0230048011001a00386aae, 0x1f407b018c08c022007e013004800409aaf, 0x5f00fc02300084ab0, 0x7f01f005c0100030007001000008ab1, 0x70268084017805c007001000388ab2, 0x22c07f01f4071018c05b0124007026807601b806c01a8068019801a00291ab3, 0x5f00fc02a002800600086ab4, 0x8b01fc07d016c007026807601a806801500100028cab5, 0x1fb026808401e8014004000e00108ab6, 0x1ec05f0218082020006a007000a00189ab7, 0x8b026805a016004e011001400008ab8, 0x11407c01a805e007001400287ab9, 0x50c09d022c007000c09a01d807401a006601880600040daba, 0x9d024409a020007a01d807401980620180aabb, 0x22c07f01f4007026807801d806a0198062004000a0010dabc, 0x1f006a019805e017001c004801000289abd, 0x22c007000c09a01f006a019805c00700100028babe, 0x1c40510250088021808201a00660188058015004e0118dabf, 0x23408b00fc032004800c00287ac0, 0x9000c0e40380028009002200808ac1, 0xd101d407301c40f403c803400c88ac2, 0x27408602000660188060015804c00309ac3, 0x9b005400f001c08800606ac4, 0xe6038003c009802200806ac5, 0x5d016407e017801c00606ac6, 0x9501fc0750054098023008401f001c006000e0018cac7, 0x9501fc075005409a026008c021007c017805a0150042007001800390ac8, 0x9d0264082016805401086ac9, 0x7f01ec05d003c003026008c021007c015801c0060caca, 0x1fc07b016409a01f007401a005e01680540070010003800a0018facb, 0x59014402c006001000306acc, 0x9d01fc07b0164015000c09a020807c01d005e0168054010801c006000e00192acd, 0x15001c098023008400606ace, 0x5f0164051006001000306acf, 0x5f00fc02d00304ad0, 0x17c08c021005401300480100010003000a0010bad1, 0x1900240ec039003800b002800908ad2, 0x5fedb009c00304ad3, 0xeda401d006409a025008200687ad4, 0x224075017c05b005407a01a801a00380060010bad5, 0x1ec061017c05b01645ad6, 0x224015001c07a01a85ad7, 0x9d022807a01b006a006800c00288ad8, 0x22406d005400701a85ad9, 0x8901fc06d01a84ada, 0x13f0054007022807a01b006a00288adb, 0x8d01e4071006001000306adc, 0x89025808c006001000306add, 0x17404d026809402085ade, 0x22408c01c806c01a801a0060010003800c0010badf, 0x8d01fc07b01e406c00b801a0060010003800c0010cae0, 0x268094020808001f007001b806c01a8068014001a0060010003800c00111ae1, 0x1fc08c01e805a013004a006800c00289ae2, 0x25407f01ac09c022006e007001000289ae3, 0x1fc06b027008801b801c004801000289ae4, 0x7f016c1fc01f0068018004000608ae5, 0x15003c007022007a00606ae6, 0x9d026008c006000c00106ae7, 0x174057015409a0250082006000c00109ae8, 0x1fc06d00e001800305ae9, 0x99024407f00e401c006801000288aea, 0x274099020407f01ac09a0250088007001a0060012004000c0028faeb, 0x15003c007023008800606aec, 0x8d00e001800304aed]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1 ++ patchWords5_2
private def patch5 : Patch := patchWords5.map (unpackEntry 12 14)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x93021407f01ac067013c08c02000760168a019, 0x1bc06d015404f00fc02f0054011003400b000c0010088d025, 0x4f010c01000304056, 0x89016c05e007001400006095, 0x20c06f006c0800180509d, 0x89003c20a1, 0x20c06f0200068018050e2, 0x2e00ae00f803800b8026009070e3, 0x97024c08101fc07b01e407301b406b017404b0104015003c007000c03e00e803400c802e00a002600898112, 0x22406b016c05e00700140040711b, 0x27409301bc06b01d806001500520120018005000e0010d12e, 0x9000c0f403a00e203800b402808137, 0x274099024408001d006801807138, 0x24c091020407f01ec07901b406b0174051011c04500f403100b400f001c003039809a021006600f802a00899163, 0x27409301fc06b015404f026808401d80660168b182, 0x264085020c08101fc065008c011001c03000980240080d183, 0x7b003c07e017001400486198, 0x17405b0068018005051a2, 0x23407f01b431c1, 0x8901fc07b02700800160052013001c004000a0010c21f, 0x1f807a005001000385229, 0x20c06f013c0150258080019006000009231, 0x7f01ac09c025808e0230088021807c0198052013004a0120e236, 0x91021c08001d006801806243, 0x17405b006801800505246, 0x244098021807401c8062006000e00189247, 0x9d022407f01ac05b015409201600560130046011001a005000a0019026b, 0x13f0270088020006801806271, 0x22405d0124096007001000287274, 0x20c06f0200060000052ab, 0x27407f0174055013c00b001c08c004092b0, 0x27406b01a006401580440038008001092c4, 0x3d4015001c0e200e0026008872d8, 0x27408901fc013002c005000405c0150052013004a0108d2de, 0x4400901e0066018852f1, 0x8101d40710050010000062f7, 0xff03a4009000c0ea00a802600888301, 0x1cc013001c07a019001a00387302, 0x8301bc06300304380, 0x5b0170048004800800006384, 0x1fc06b00f402d0268084006800e0010939d, 0x7e01e805a006843df, 0xb802400680180038008001073e0, 0x9b024c08901d806601806405, 0x27409b0224063016c04f01a805e00680180050b419, 0x14c07c01b8066018005c0118741b, 0x1fc015001c09a023006a01987426, 0x13f0270080018001c0000642e, 0x22404902600460040544d, 0x1d406f004000c00285451, 0x3c00101c806c01a85452, 0x41007408c01b001a0000645c, 0x20c06f004400f00045499, 0x9d026c0890160056013064ae, 0x9b01fc06b022001a0060010003800c0010a4b3, 0x26c0890160056011854b8, 0x254093023c010000054c0, 0x88021006c01a0064018064c6, 0x27409301fc06b019c055013c09a02200760168b4c7, 0x27409602300860200076018806000680100030b4cc, 0x17405b010407801c806c013074d4, 0x54007006034e2, 0x23008801f007601d0068017004c01200440050b516, 0x7f01b404d01d0066007001a0038854d, 0x7f01cc07101b40640060010003800c0010a577, 0x7e01f007200600100038657c, 0x1fc071026808801c801a0060010003800c0010b5a8, 0x22406b017405b017801c005075b1, 0x7f01ac09a023008401d0066007001a004000e003000a0010e5b4, 0x1fc07b01ac067017c049003406e01400140040b5bd, 0x8301bc08001f007401a0060006885be, 0x1ec057026008202000680170058012001800400020000d5d0, 0x16c0530258086020055d1, 0x6f020808001f00600040002000085d5, 0x20c0550054011022007801980620130048011003e0020d5fa, 0x1bc04f0250092023008201d807401c806c0180b602, 0x1a40550114015004407801987605, 0x150034003000403400b00220080861c, 0x5f013407c0198060017001a0038863d, 0x1ec07301b4015003c00303b00e8039003400c802e00a00240088f64c, 0x8f01240470114011026808c0228082007001a0038c654, 0x5902680820200042006800200008660, 0x1f4015003c001023007e01d807201789662, 0x1fb01ec05f016c05901f006801208663, 0x17c00f000408a01e8068006001400409669, 0x1f805e015801c00680140038766b, 0x77015407e017801c006801400388679, 0x8901ac05701f8076019801400188681, 0x1fc06d00c001000305684, 0x7d01e406b00500080000668b, 0x7f017c03f008407c01a005c01208695, 0x22406b016c07e017801c00507698, 0x23407f01b401a003856b3, 0x224081006401c0068012000876b4, 0x89016c019026807c017001c00500100008a6b6, 0x89023006a013004a007001a005086c4, 0x8501c406f00e801a004000e001086cd, 0x8901f005c012001c002066cf, 0x550134048007000e002066e1, 0x9d0224011002407a018801a00608717, 0x93022407701b8066018001c0018871f, 0x1fc06d0164051006001000307737, 0x26c08d022006c01a801a0060010003800c0010b73b, 0x22407701ac05b017801c0050773d, 0x16c04f004400701d8068018005e01700560050b792, 0x89004400900680140018679d, 0x5d016c098025808c013067a6, 0x9502440200050010000067a8, 0x604182026037b7, 0x9d02640890068014000867d0, 0x1f804e007001a003857d6, 0x11c01d00440960230056006877e0, 0x7d01d40680130048011067e8, 0x1f407b0260096023057e9, 0x77026806a007001a004800a0010880d, 0x23407f0268088021007801c801a0060010003800c0010d816, 0xeda40570114019000c00101f006a00689818, 0x51011c0920230088013001000108819, 0x91021407f023007801d806a019801c004800c0028c81a, 0x1fc06d01ac03f003c00100c8781c]
private def patchWords6_1 : List Nat := [0x7f013c04501f007201a006001700480050a81e, 0x8500e802e006800e0010681f, 0x1fc07d01cc071026801a0060010003800c0010b844, 0x220084020007c01a8066017001c00480100028b846, 0x9d026c08501ac096023008001d806c0180a84d, 0x7400d001c384f, 0x7ec07f023008801f0068013004801009851, 0x4aec03500a401b006403c00707857, 0x1f006e01a8066018005c01187878, 0x12c041017801800385880, 0x1fc06d016c09a023008801f006e01a8066012001a0060010003800c00111882, 0x1fc07d01b409a023001a0060010003800c0010b884, 0x7f01b407c0170046010068b5, 0x1740470260096023007a019004c0048010003000a0010d8bc, 0x1f407e01d0072007001000387907, 0x7d004407e01680540068690b, 0x8501fc04b011c08c01b00680170056014004c0070c911, 0x2b707ec13f0274050012801c00680100028a914, 0x27409501f407502305915, 0x9d01fc09a022007601a80660180054014804c0128048010801a0060010003800c00114931, 0x990174055006409a0220084017805a01380440070014003800800190933, 0x1bc063025808c020007401a00660180993b, 0x9d01d40960230088020007e01c006c01a8040007001a0038e944, 0x274095024401500440860038794e, 0x960250088020007a01a80660188054010001a0038c96e, 0x16c04d01f0066018001a003879ae, 0x17407e0178058014804e0070012004099bb, 0x8901740960200046010069d9, 0x15407c01c0066018005c010079e4, 0x9c021808001f807c0198010001089ff, 0x25407f01d4015026008c021007c00700180038ba1f, 0x9d00e4031026808c0068018004000c0010aa29, 0x16c04b004405e012001c00507a2a, 0x55013c0980258090023008a017804c007001a0038ca32, 0x7e01c001c00404a47, 0x16c07c01c806a019805c01287a4c, 0x95024401c006000e00186a50, 0x1fc07d0194096021808001807a9d, 0x27407f012c096023008a019805e015804e012001c0068014003800a00211ab3, 0x13c096020007401880600150050010001c006000e0018daba, 0x7b01cc02a008801a004800a00088abb, 0x27407f015404b000405e015804c012001c005000e0020dabc, 0x5b012c011017805c007001400388ac4, 0x73013c00701f007601a0060017805c015805000700120038eace, 0xf0260096021800c00186ae0, 0x7d027001a006001000386ae1, 0x8d01ac0780060010003800c00108ae6, 0x1fc07c01c806801780500068018004000e0010baec, 0x9a024001a004000a00106aee, 0x23408b00fc07c0070012004000c00289aef, 0x17405701c806a018805e006801000389af0, 0x4901f006a019805e017001800408af1, 0x7701ac078006000e00106af2, 0x21409c01f006a01985af3, 0x1fc07901c406d006001000307af4, 0x8901d80700068018004000c00108af5, 0x7f01b401d003400101a86af6, 0x1d003400101a806601886af7, 0x1dc06b013804801105af8, 0x7401c8062017805c007001000388af9, 0x83020006c01a0060012001a00388afa, 0x24408701fc051022007c01a805c01500520128bafb, 0x1fc05d015c07c01c806a018801a00389afc, 0x9d01fc07501bc04f00440960230084020007c01c805e015801c00390afd, 0x4f010408c022806c01a801a00388afe, 0x27407d015c049025808e023007801b006a013801a0038daff, 0x258094021808001c006c019005601009b00, 0x17d026c09301ec07701ac051011c0980258086004000c0010eb01, 0x7f01c40670150052012001000108b02, 0x1740960250082020005401007b04, 0x8d024008a007001000286b05, 0x224015001c08c01a800c00287b06, 0x4fc08d01f4063017409600687b08, 0xb90064015002400103d00e803808b0b, 0x23c08d0174096020805401007b0c]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 14)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x74015d9e001a0060500d, 0x2241032, 0x7f01ec011001c05e00706035, 0x7f01ec00f001c05e00706042, 0xb403000a8024007001a004000a00109044, 0x7f01ec007017801c00486086, 0x3fc085020c08100900220080708e, 0x5b0044007017004800006095, 0x47017801c00680180050012004080a1, 0x9d0204055011c08c01e007601a8066018804a012001a0050012002100bf, 0x4b004405e012001c0068014003880c9, 0x204055014403f0050010000070ce, 0x9d0154047023007801d806a0198062012804800680140048008000100cf, 0x27408d0050008000050d0, 0x3a80e4038803a00c802a0098024008890d1, 0x7301f005c0138040007000e000080e0, 0x59015407a01c006a016860e6, 0x5501e006e019805e0070012004080e9, 0x1d00f8018005040ec, 0x1fc06901f005e01280460068018005090f0, 0x7001b006a017805a0068014003880f1, 0x1ec07c01a005c0148048010070fc, 0x17c07c01a0048007001a005001000380040000b0fd, 0x20405d015403f00a001c005000800009107, 0x1fc07b001c05e007001400287109, 0x55011c05e00700120040610a, 0x17c03f007402c00a00080010710e, 0x15c045007001200285112, 0x27409a01c006c01a805a015004e00680140038b11b, 0x7f01b407c007000600006121, 0x5e014001c0040412c, 0x9d024c09102140830204049005405801180100030c136, 0x9d0264093021408101fc06b019c063014c0510124015003c009001c003009001c00414137, 0x1fc06f01b404f012c0680120713b, 0x16c098025808c017804e007001a0038913d, 0x16c05701f006a017801c006800e0028913f, 0x1fc07b001c06a017801c00287143, 0x9d01fc06b01a004e012004400508148, 0x33c055014c04f0124047010c0f203a00e200b80280098d14b, 0x7b01dc06b01f0068019806001700480118a151, 0x7401c80680178054012001a0050815a, 0x27407b01c40550200068019805e0158046007001a004000e0010f163, 0x81011c04a0068012004000c00288168, 0x1ac0530114041025807a016801a00389182, 0x9b020409c007001200286183, 0x1fc07b01a404901980580118718a, 0x9d024c091021408101ac05101a0066019005e0150048004801000310196, 0x3fc0850204009000c02800900220080919f, 0x30c07701c406d018c03000b071a3, 0x20406c01a800c002851b0, 0x1ec05701f006801900600148048010091b3, 0x9101fc07b01ac0570144066017801c006800e003000a0010e1b7, 0x7f01ec0610070012002861c5, 0x17c05d016c31cc, 0x2140b802b803e00e002e009071d1, 0x1fc07d01b409a025008201e87203, 0xff03a401900240e400e002400888207, 0x27409702440540148048006800e00109208, 0x15c06a01980620178046007001a00389209, 0x3b69027407f0174015001c001026808401f007601a80660030e20a, 0x1fb01fc067016c07c01a005c012001c00500100000c20c, 0x4f012c05e0050421c, 0x90022801c004000c0028621f, 0x7b02600860200066016004601008223, 0x21408001d8066018001200287225, 0x96023008a017804c007001a003800c0028a228, 0x7f01ec06b01440470198056007001a004000e003000a0010e22c, 0x9d01c4051011c08001c806a01a0066007001a004000e003000a0011022e, 0x27407f01ac08c01d80660158046007001a004000e003000a0010f22f, 0x1ec07302580860018523d, 0x7f0174055014408601300480018823e, 0x3f405d014404300c40fa039003a0090924b, 0x1ac053011409601f0066018005c0118924e, 0x7ec073016c07c01a004801007264, 0x1ec07701ac04101f006801700480110926b, 0x15404f00f803a006801400387272, 0x334091023c08d014c04f004c0110378927d, 0x8101d8060005001000006297, 0x9601d8060005001000006298, 0x17c08601d806601800460050010000092b4, 0x93020407a01b801a003862e0, 0x11001c05c0148048007062e6, 0x27409b022807201b006a00700060000931d, 0x810174049011c06c01a8064017804c007001400380060000e337, 0x1fc07c01c8068017805c012001a0060014004000e0010d374, 0x9d026c03e007001a005001000388386, 0x44041fb01ac05b025809401f0068017005801480480050d38e, 0x10c05a011001a004000e001073eb, 0x7001b006a019005e014004c00508419, 0x1fb019c05b01f0068018005c01208431, 0x97024408f020405f011404300fc0300080a471]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 14)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x7f004405e00704019, 0x25408f01fc065013c04d00e40210054011003400b00f0030007001a00391020, 0x1c05e00703023, 0x7a01a805e016801a005000e00288028, 0x3c05e0070302a, 0x8001400400060000502b, 0x21c083020407f0194063015c0490054013004400d002c00100f803400a00220081302e, 0x1fc07c01a805e007001800507031, 0x7501ac064006000e00106032, 0x1fc069005407c017801c00607035, 0x2740990214073019c04f013409a023007601b00540068d03c, 0x7f01ac015001409a012804800680180038a042, 0x24408f005001200205044, 0x91021c08a004800c00286045, 0x59012c084020005e0050604b, 0xff021407f018c06100900220080804d, 0x4fc08c022807a01a805e007001a005000e0028b057, 0x1a00480020305c, 0x4f024808c021004c012000600008068, 0x4fc00f000408a01e806a007001a00609086, 0x98025808c017804e007001a00388095, 0x5fc09d01dc09a026007a01a80640188909d, 0x9d021407d01dc055006c019023007a01a8066018805e016801c0050008000120a1, 0x7f019c07c017801c0050010000080be, 0x9d015400b017801c0050010003880e5, 0x1c406a019803a00a80100028006000890e9, 0x21406a019800a001850f1, 0x1b005401101a001c001860f9, 0x1f406d004c011032803c00c803000b002a0088b0fb, 0x7d01d4019002c08c020001c00008101, 0x4f012c09602500800178054007001a0038a107, 0x8101540470044007023007a01200180000a109, 0x7f019c08c0210410a, 0xe101fc0790184013000403800c802c0088a114, 0xff0244087020c07d01bc06d0164053013c04b011404300e402f0054013004400d001400300040ec0381811a, 0x9d025c05a011001a0010611c, 0x23c053013c096024808c01d0072018805e013001c0060d11e, 0x13f023408a01e806a007001a00288120, 0x7f01f400f01e806a0198060007001400400060000c123, 0x9d024c069023007601b0066006801800380060010c124, 0x9d01f4075023008000500020000812a, 0x9d020406b01d806801900600150052013004a0120018005000e0011012e, 0x1c408e01a0054014804e0120712f, 0x234011006801400005132, 0x27409b024c01800185134, 0x930204071025007a006801400388137, 0x26809401b006a019805e016801a006001400380080018d139, 0x23401100500060000513d, 0x16c04d004408a01b000c00207140, 0x24c07f01ac08401e801a00107141, 0x8b012c05e006001400386142, 0x20407a01a801a004800c00287143, 0x990214083020405b015401102300660178052013001c0050e144, 0x7f01a406a0198058011804200680100028a146, 0x274085023007401c806a01a00660188060017804c007001a0060f147, 0xff026c087020c0570124045005401100040e400d003000b00280090022008000400094149, 0x1fc05d01f007201a8062017801a00600140038b14a, 0xff03840570124015004c0110034001038803400c803000b00280089014c, 0x7d01c4055006c08c021007801b006a019804c006000e0018e14f, 0x9a0238084017805a013801c00508150, 0x2740850200074018005a006801800189157, 0x1410274085026007a01980180018815a, 0x15404f023006c01a806801907163, 0xf10344015004c01100246165, 0x1b00640ec03900e200e803800b00240088a166, 0x27409501b00680190516b, 0x1f407701c406f01b4069014c04f004c01103c80ec03a00de034803e00c1116f, 0x26401b004408000505174, 0x50409d01f405b023007a01b00660178052007001a00600140000f179, 0x13f027408d01f406a0188617d, 0x274084020801a006000400087183, 0x9d0234067015c015026808a01f006a01280420038c184, 0x27408501bc04f025808c01e806a01980620158054014804c0120040006000e00193185, 0x23006c01a004c01205189, 0x16c055011c08c0210518e, 0x55013405e00704195, 0x27408d021406f01a806600187196, 0x50409d021407d023007a01b006a019805e007001a0060d198, 0x23806e01a000e002051a9, 0x1ec0290044007003851ad, 0x23007401b0068018005e012001c006891b7, 0x85016c04f013402d006800e001081b8, 0x1e007401c806a0188052010871c7, 0x3400103580d000c002c008071c8, 0x2100680190008001051c9, 0x77015c04f005408a01a8062017801c0068a1ff, 0x274095016004c0110520a, 0x25007401a00140020520f, 0x24407401b8068005000e00207210, 0x24808c01c806c01a05219, 0x8f020402100f001c00386225, 0x23008401b006801905228, 0x5b025808c013000c0020622a, 0x5400b001c322c, 0x27008001f00680180522e, 0x21008001200440100522f, 0x250054012001400205230, 0x250092015005201205232, 0x19002c01c006801400106236, 0x9d021407f005400f001c08c01e806a011801c0040c237, 0x550144020005001000006238, 0x250080005000800005240, 0x244087005001200205245, 0x27409b020c07f0194061002c00500e802a00900220080d247, 0x154047023008401205253, 0xff01fc06301840e4009002200808257, 0x5d026008c021005e013001a00508259, 0x27408301fc079018c061039003800900220080b25e, 0x1fc015001c09a023007a01a800c00289266, 0x1fc07101a4072006001200087267, 0x3c001025808c021006c01a800c0010926a, 0x23804e012000e0020526d, 0x9d025008000500020000626f, 0x238084013804801105271, 0x200048010000800005273, 0x1d4071016004e01185274, 0x230084013004801105276, 0x27407f005400f001c08c01e806a016004e011801c0040d27a, 0x25008001500480100527b, 0x91021409802300580138046004800c0028a27c]
private def patchWords8_1 : List Nat := [0x244098021808001e006e01980620180927f, 0x27409901f407901dc086021008001c00480070018003800a0018f282, 0x23006c01a000c00205283, 0x23004c012000c00205284, 0x24808c014804c01205288, 0x27007c01a005c01205289, 0x91021c084015005201200100010828a, 0x59010407a01a801a0028628b, 0x27407401b0068015004c0120728c, 0x25007401a00540120528d, 0x23808401b80680190528e, 0x210068019004801105292, 0x200068018004801005295, 0x200068018000800005296, 0x21008001a00640180529a, 0x23808400380080010529f, 0x25008001d0068018052a5, 0x25009201d007201a052a8, 0x2500920050012002052b2, 0x2100480110008001052b5, 0x2300840030008001052b6, 0x4fc08d0228068018005a012801a002892b8, 0x5f00fc0250210068012062ba, 0x7f01ac084020042bb, 0x1fc06b023008401b052bd, 0x5f00fc02d01b0068012062c0, 0x5f012c084020042c1, 0x71016c047021006c019004c011000c0020a2c3, 0x9d026c05b013c09202400740188060015004c0060c2c4, 0x27409b01fc06b01b00680150052012001a0038b2c7, 0x1ec071025006600600140038008001892c8, 0x7f021008001f005c0128048004800e0020a2cb, 0x17c08c021007c01a8066018805c012892cc, 0x1fc067023004c012001a005072d0, 0x11c08c015001a005000c002072d1, 0x1ec05f012405c00f8014004800e002092d2, 0x1ec05b01f8018005000e001872d4, 0x6400b0250080000052d6, 0x17f0274079013c04b01e807601d00680120a2d8, 0x8e02300840200068019062da, 0x1c4063023800e002052db, 0x9b023406c01a801a0060010003800c0010a2dc, 0x74011023006c01a052dd, 0x15c04b02500840200018003872de, 0x55013c09602480900230050012082df, 0x6701a005c0128048007001a00500060000a2e3, 0x9301ac06801800140038008000082e5, 0x8c021005c0138048007000e001882e7, 0x1fb01fc08c01f00680130048010082e8, 0x17c08401f006a0188014000872e9, 0x7f01bc061024808c01a062ea, 0x9d01fc06b00fc096023001400100020000a2eb, 0x6400b025007401a052ee, 0x5f006406c01a0064017004a012001c00680140018c2f2, 0x7f01c409a01c801a0060010003800c0010a2f3, 0x8b0230048011001a003862f4, 0x21004c0120044010052f5, 0x7d01ec063023007e0130048004082f6, 0x143027407d016c07601a006601500180018a2fc, 0x27409b023c087020c07f01f407901cc0710194063015c04f013404900e4015004c011003400b000c00101d001c006800e0019d305, 0x8d01fc09a021007801c801a0060010003800c0010c306, 0x8d020005c01500480100630d, 0x7f01b405b026808c01f006e01a8066012001a0060010003800c00110310, 0x1fc063015c08a01980480118010003800a0018b313, 0x26c07f01ac01a0060010003800c0010931a, 0x23c07f01f407901940630260092023007601d006a014804c0060f31c, 0x3fc08f01fc065018c03500bc02701d00600088b31d, 0x830154015004407801980620130048011003e0020c31e, 0x274075025808c020007e01c006c01a8040007001a0038d324, 0x8c01f007601d0068017004c01200440050a326, 0x21006c01a006401805328, 0x23008a01b006a01a004c00607329, 0x15c04f024808c02280740188060017801c0068b32a]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 14)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x5e00702005, 0x5500702012, 0x7007001a00604019, 0x69001c08c01f006a017004a00700140000a01f, 0x5b0154047004000c00106021, 0x15003c08a01a801c006801800188022, 0x85012c00701f006a017001c005000e0028a023, 0x44007000c0840170048011001c00389025, 0x12c00f001c08c020007a01a801c0050902a, 0x21408c01a805c012001c00680180050902b, 0x8501f005c012001c006801800508030, 0x440070170048007000e00007031, 0x1f4019004407e017805401207035, 0x23405f003c00b000c01800507036, 0x57021807e01d806e019800e00188037, 0x274085020001400005038, 0x17c00f000408a01a004a006801400409039, 0x1ac05f003c00301e807400680180050903a, 0x20407d016c00f023006a012801c00680180050b03b, 0x8501ac00f01f001c00680140040803c, 0x1f404b023008401a805c012001c00680140018b03d, 0x9d01fc06b014404701e806c004000e0028a03e, 0x23007c017001c00680180050703f, 0x5f017409a00684040, 0x10405c012001c004800e00207041, 0x25408b006000e00105043, 0x1fd027407a01e001a00606044, 0x104092023008a01e806e012801a00389045, 0x81017c08c022808401f006e01a0064018005c0128c046, 0x7d01a404f023008a021006a0128048007001a00600140038e047, 0x50409d0214011002407a019806200189049, 0x5f013c090023008a021006a013004a0120a04a, 0x7d01d405f023008a021006a0128804d, 0x20407d01a405f01a804a006801400089057, 0x23007c01b0068018005c012001a0038905f, 0x23401501f006a0170050013004a007001a006000e0018d074, 0x8501f408c01a804c012801c0050807d, 0xdb01ec07301a40f203a003200a08081, 0x930204084006800e00106085, 0x21404b023007c01a8068017001c00680140038b094, 0x1ac049019805e0138046006800e00189095, 0x9d01f400f023007a01b006a018804c012801a0050c09a, 0x9b021c08101f4079016c05701340e400f003800b00260090020007100a0, 0x1fb01f006a019804a011860b9, 0x7f01f406d0068014000860be, 0x1fc06f01b4005000407a017001a005090bf, 0x7d023008401e806c01a0054013001a0050a0cb, 0x19005400f007001a001860ce, 0x7d003c08c020007a01a804c0128048007001a00500120000e0d1, 0x19002c094020040d4, 0x384079018400d00040e400e002c009090e0, 0x1fb01ec04d0258086020007c01a805c012801a005000e0010e0e1, 0x5f02580800050010000060e5, 0x9b01a405f0260096023006a016004a011801a004000e003000a001100e6, 0x21c08c0228052014004c012870e9, 0x1f4096023008401b000c001070ef, 0x39409d021430f2, 0x8c01a805c0138048011001c003800a0018a0fd]
private def patchWords9 : List Nat := patchWords9_0
private def patch9 : Patch := patchWords9.map (unpackEntry 12 14)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x0]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 14)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 89 371 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (hv : ∀ c ∈ makeRecipeCore 61797524 0 ps69 [(11, false), (27, false)] 2219 c69_n12_n28input, CheckpointKernel.validCl v c) : False := by
  have h0 := tree0Valid hv
  have hp0 := checked0 v h0
  have h1 : tree1.All (CheckpointKernel.validCl v) := applyPatch_all patch0 tree0 h0 hp0
  have hp1 := checked1 v h1
  have h2 : tree2.All (CheckpointKernel.validCl v) := applyPatch_all patch1 tree1 h1 hp1
  have hp2 := checked2 v h2
  have h3 : tree3.All (CheckpointKernel.validCl v) := applyPatch_all patch2 tree2 h2 hp2
  have hp3 := checked3 v h3
  have h4 : tree4.All (CheckpointKernel.validCl v) := applyPatch_all patch3 tree3 h3 hp3
  have hp4 := checked4 v h4
  have h5 : tree5.All (CheckpointKernel.validCl v) := applyPatch_all patch4 tree4 h4 hp4
  have hp5 := checked5 v h5
  have h6 : tree6.All (CheckpointKernel.validCl v) := applyPatch_all patch5 tree5 h5 hp5
  have hp6 := checked6 v h6
  have h7 : tree7.All (CheckpointKernel.validCl v) := applyPatch_all patch6 tree6 h6 hp6
  have hp7 := checked7 v h7
  have h8 : tree8.All (CheckpointKernel.validCl v) := applyPatch_all patch7 tree7 h7 hp7
  have hp8 := checked8 v h8
  have h9 : tree9.All (CheckpointKernel.validCl v) := applyPatch_all patch8 tree8 h8 hp8
  have hp9 := checked9 v h9
  have h10 : tree10.All (CheckpointKernel.validCl v) := applyPatch_all patch9 tree9 h9 hp9
  exact empty_clause (checked10 v h10 (0,0,0) (by decide +kernel))

end CheckpointCase_c69_n12_n28

private theorem c69_n12_n28 (h0 : CheckpointCase_c69_n12_n28.chunkGoal0) (h1 : CheckpointCase_c69_n12_n28.chunkGoal1) (h2 : CheckpointCase_c69_n12_n28.chunkGoal2) (h3 : CheckpointCase_c69_n12_n28.chunkGoal3) (h4 : CheckpointCase_c69_n12_n28.chunkGoal4) (h5 : CheckpointCase_c69_n12_n28.chunkGoal5) (h6 : CheckpointCase_c69_n12_n28.chunkGoal6) (h7 : CheckpointCase_c69_n12_n28.chunkGoal7) (h8 : CheckpointCase_c69_n12_n28.chunkGoal8) (h9 : CheckpointCase_c69_n12_n28.chunkGoal9) (h10 : CheckpointCase_c69_n12_n28.chunkGoal10) : ReplayGoal 61797524 0 [(11, false), (27, false)] :=
  recipe_sound (pairPermsOK (ps := ps69) permsOK69) (by decide)
    (fun v => CheckpointCase_c69_n12_n28.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := CheckpointCase_c69_n12_n28.chunkGoal0 ∧ CheckpointCase_c69_n12_n28.chunkGoal1 ∧ CheckpointCase_c69_n12_n28.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c69_n12_n28.chunkGoal3 ∧ CheckpointCase_c69_n12_n28.chunkGoal4 ∧ CheckpointCase_c69_n12_n28.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c69_n12_n28.chunkGoal6 ∧ CheckpointCase_c69_n12_n28.chunkGoal7 ∧ CheckpointCase_c69_n12_n28.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c69_n12_n28.chunkGoal9 ∧ CheckpointCase_c69_n12_n28.chunkGoal10 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c69_n12_n28 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
