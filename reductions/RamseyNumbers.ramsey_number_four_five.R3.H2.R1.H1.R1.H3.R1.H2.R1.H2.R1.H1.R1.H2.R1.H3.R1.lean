import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps7 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 7, 6], #[0, 2, 1, 3, 4, 6, 5, 7], #[0, 3, 1, 2, 4, 7, 5, 6], #[0, 2, 3, 1, 4, 6, 7, 5], #[0, 3, 2, 1, 4, 7, 6, 5], #[1, 0, 2, 3, 5, 4, 6, 7], #[1, 0, 3, 2, 5, 4, 7, 6], #[2, 0, 1, 3, 6, 4, 5, 7], #[3, 0, 1, 2, 7, 4, 5, 6], #[2, 0, 3, 1, 6, 4, 7, 5], #[3, 0, 2, 1, 7, 4, 6, 5], #[1, 2, 0, 3, 5, 6, 4, 7], #[1, 3, 0, 2, 5, 7, 4, 6], #[2, 1, 0, 3, 6, 5, 4, 7], #[3, 1, 0, 2, 7, 5, 4, 6], #[2, 3, 0, 1, 6, 7, 4, 5], #[3, 2, 0, 1, 7, 6, 4, 5], #[1, 2, 3, 0, 5, 6, 7, 4], #[1, 3, 2, 0, 5, 7, 6, 4], #[2, 1, 3, 0, 6, 5, 7, 4], #[3, 1, 2, 0, 7, 5, 6, 4], #[2, 3, 1, 0, 6, 7, 5, 4], #[3, 2, 1, 0, 7, 6, 5, 4], #[4, 5, 6, 7, 0, 1, 2, 3], #[4, 5, 7, 6, 0, 1, 3, 2], #[4, 6, 5, 7, 0, 2, 1, 3], #[4, 7, 5, 6, 0, 3, 1, 2], #[4, 6, 7, 5, 0, 2, 3, 1], #[4, 7, 6, 5, 0, 3, 2, 1], #[5, 4, 6, 7, 1, 0, 2, 3], #[5, 4, 7, 6, 1, 0, 3, 2], #[6, 4, 5, 7, 2, 0, 1, 3], #[7, 4, 5, 6, 3, 0, 1, 2], #[6, 4, 7, 5, 2, 0, 3, 1], #[7, 4, 6, 5, 3, 0, 2, 1], #[5, 6, 4, 7, 1, 2, 0, 3], #[5, 7, 4, 6, 1, 3, 0, 2], #[6, 5, 4, 7, 2, 1, 0, 3], #[7, 5, 4, 6, 3, 1, 0, 2], #[6, 7, 4, 5, 2, 3, 0, 1], #[7, 6, 4, 5, 3, 2, 0, 1], #[5, 6, 7, 4, 1, 2, 3, 0], #[5, 7, 6, 4, 1, 3, 2, 0], #[6, 5, 7, 4, 2, 1, 3, 0], #[7, 5, 6, 4, 3, 1, 2, 0], #[6, 7, 5, 4, 2, 3, 1, 0], #[7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK7 : ps7.all (permOK (FixedA 15054720)) = true := by decide +kernel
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

private def c7_n12input : List Nat := [0x4c001028400201280041808008111001020600208820040284008030801100900208120040224008201801002300211010040212008040c01004180200608044021008404201001840220048040089008300101044020200a04044020808204101001820204084040050808, 0x44040201408042009008041201004240210018040103008010601048020201104040060808402101040420200184042004808040901001120206002040880408014081080410204082040030408401081010210200142041c000042a0000815000100b000200e00042220008, 0x10210400142081c00008340001054000205400040540008054001005800200700041810008222001004c002028400402280080250010301002050200404440084018010103002010600408820080284010030802100900408120080224010801802040300400460082402010, 0x22080400a100800c2010402402004480410030080806010008c020480404088080802810104012020082404008480820030100206020020c040900408022081000c102080420408084080030810400902008120400224080c004101100820028104100820800304104010820, 0x800c080900410022082000c10408042080808410200482018008402201080050210201042040108407000040d00008150001015000201500040150008016001001c0020604004088800801300100a1002008a00400940080c0401014080201110041006008040c0100418020, 0x80411004082200030440401088000a1100e000101a000202a000402a000802a001002a002002c00400380080c08010111002002600401420080114010012802018080402810080222010200c020110404005080800610102012020400c040480408088081002810204012040, 0x8030100206020020c040110408005081000610202012040102408004481010030200806040008c080480410088082002810404012080082410100182001030400106080480210011042000608404021080404210001842020048400409080011210060022008804400140880, 0x48022000304402010880202110000c220100244002048800089100300120044024000a0480402090020412000182402008480081090000a1200e000201a000402a000802a001002a002002a004002c00800380100c080201110040026008008a01000940200c040400888080, 0x54002005400400540080054010005802000700401810080222010004c0200284040022808018081001110201006040040c080041810022082000a104000c20804024100204820008904000460802402100440420014084020090800412100042420100184001030800106100, 0x2041800018300040860034002002a004002a00801110100026020014204001140800128100088820008304000a1080201210002242002018400023080120110022022000a0440100488002091000212200480240011048020109000089200204140001828020085003800100, 0x122102002420080484004090800412100042420a80200302040044408000981000a04200081840008308000a110000c2200402440020488000891002006200008c4000a0480100490002092000212400040c8000419001200a004021400404280002250000a06004020c00, 0x300021028004208800840880108050021006004201200840140108018021040804201100840060108102021008404200280840808108011021000604201020840104108010821000904200060842002108040421004084200090840006108400221002044200208840021108, 0x20181001030200106040010c08140041022008201401040180208048041008808200281040808208003041008108200821040084208004841000308201011040102208002441000188200409040041208004241000248204005040100a08008141000828200085042800108, 0x80212002042400208480009090800112040022404004480100890008112000822400084480a0040811008100a010200c0204024040804408100141020404204001840804088100091020006204020240802048100049020003204008140800828100085020004a040800c08, 0x18012100802410100481020090044012001802420080480810090082012008402400280484008090201012020202402040480088090800812040102401020480104090010812000902400060484002090400412010082401010480102090002412000182420008482001090, 0x1842080088402011080202210002442000188420009082001210010242001048400049084000a10200142020028400805080040a100021420c0002414000481800090480012050002411000480a00090220012014002404400480280090030012011002401200480140090, 0xc8208005040040a080041410004282000250408006080800c10020182001030400086083000210300042050008411001080a00210050042011008401201080140210018042001808401081080050210201042020208400441080018210200842008108400821080084210, 0x2001140200228008045000408a000211406001040a002080a0041022008200a010400c02080440410048082005010400602084020410204082020410402082080210410201082020210400442080018410200882008110400822080084410001882010090401012080102410, 0x4040140408028011005000600a08020140204028020805002100a000a0141002028080405008080a00810140022028000c05040040a02008140081028008205000840a00018141000828100105004020a00404140004828200085020010a00802140020428002085040008a0, 0x804240080848008109000121208002240800448020089000811200082240002448200049010009201001240040248002049030000a05000140600028120005014000a04400140280028088005005000a011001400a002800c005004400a00480140050028006005040200a0, 0xa0024022004801400900180120088024009004800a009000c012080402408080480810090022012000c024100404804080900410120042024001404820040901008120101024010204800440900018120800824040104801020900104120010824000904820010902002120, 0xa0084022010800c0210024042080408408081080810210006042010208401041080108210400842020108401021080044210400442004088400411080101210001242080028401005080040a1000414206000240a000480c000902400120280024088004805000901100120, 0x180181008030101006010200c000c0181004030040806004100c00420180014030200406010080c01010180102030004406040040c02008180021030200106020020c00204181000430100086000810c00082181000230080046008008c0020118001023014002101800420, 0x81028002205020020a01004140020828002105020010a02002140020428100045010008a00401140010228001045020004a01000940100128004025000204a030000c05000180600030120006022000c02200180140030044006002800c00300180110030012006001400c0, 0x400448100049000209200800a400081480c0005014000a01800140480028088005005000a011001400a0028022005001400a00180140088028009005000a00a000c0140804028080805008100a00060140802028020405002080a0021014000a028100205008040a00808140, 0x809032002a064100c0c80058190007032c000901400120240024044004804400900140120018024008804800500902010120202024020404800180902008120041024000a048100209008041200808240081048002209020021201004240040848004109000421204002240, 0x26003202c006508400c8308019409003204a006460200ca0440191088032805006484100c90420191084032208806405100c804a0190054032480406448080c83010192022032044406440280c80150192006032200c06430040ca0808190901032802206410440ca004819, 0x2a052400c0a44018148600829410105212020a50044148208829400905210120a40054148201829000b052000e0a660000cd2000198c00033840006648000cc300019c100033420006624000ce040019a080033210006461000c89200190940032844006504800c9090019, 0xc08005341000a64200148c20029124005212800a5088014a090029212005204c00a4058014a108029061005281200a40940148c04029408805221100a500a0149082029208405221080a441101480a2029009405200a80a49008148901029060205240440a40888148805029, 0x10440920288124025024802a0492402092240412418082490110490222092201412400a82490030491006092180212504042484808494011092082212500242484048490105092002a124100c248005849000709330000a6900014c60002992000530c000a6840014c480029, 0x2006112200c224300444a08088909011128022224104444a0048890809112020a224100c4480058890007112308012449002484a004942200928240124848024813004901600928420124184024a048049025009230101250220248844049402809242081248210248842049, 0xc08011341002264200448c2008912401121280225088044a090089212011204c0224058044a108089061011281202240940448c040894088112211022500a04490820892084112210822441104480a2089009411248042244808448301089202211204442244028448015089, 0x9406200a80c49008188901031060206240440c40888188805031002a062400c0c44018188600831410106212020c50044188208831400906210120c4041418800a831040306200160c4001c18cc00089a4001131800227080044c90008986001138200226840044c480089, 0x8090a2020a1440054288201851000b0a2000e146900018c900031860006342000c64200188c20031124006212800c5088018a090031212006204c00c4058018a108031061006281200c40940188c04031408806221100c500a0189082031208406221080c441101880a2031, 0x21200a204c0144058028a10805106100a281201440940288c0405140880a2211014500a028908205120840a2210814441102880a205100940a200a8144900828890105106020a240441440888288805051002a0a2400c144401828860085109010a28022144104428a004851, 0x2084222210844441108880a2111009422200a84449008888901111060222240444440888888805111002a222400c444401888860091141012221202445004488820891140092221012444041488800a91104032220016444001c888c2005112400a21280145088028a090051, 0x4030c20016184001c30cc00111a4002231800447080088c90011186002238200446840088c480111c08022341004464200888c2011112402221280445088088a090111212022204c0444058088a108111061022281204440940888c041114088222211044500a0889082111, 0x6100c281201840940308c0406140880c2211018500a030908206120840c2210818441103080a206100940c200a8184900830890106106020c240441840888308805061002a0c2400c184401830860086141010c21202185004430820886140090c21012184041430800a861, 0x18084428110884422110a014221210444241088844211108822221014444201288849009108301221002a442400c885040510a008a2104114428012884202510800aa2104034420016884001d108c2006112400c21280185088030a09006121200c204c0184058030a108061, 0x61088204a1105022220884444120848822089104051220804a44100548824805104480a20830144120228820445104402a20801544120068820823104202620800ac4104038820017104001e20c90022118404421280885088110a090221212044204c0884058110a048221, 0x108430220886040510c0804a181005430248046044808c08301181202230204446044028c080151812006302200c6043004c0a080981090130280226041044c0a0049810809302020a6040054c08201981000b302000e6046102208920441212088204c1104058220a108441, 0x4115028012a042025408201a81000b502000ea069000c0e10018192003030c006070400c0d080181890030341006064200c08c20181124030212806050880c0a090181212030204c06040580c0a108181061030281206040940c08c04181108830280506048410c09042181, 0x100a90200552050406408480c81401190208232040056408201c81000b902000f206180140e080281a1005031200a04610140892028109405028240a04848140813028106105028120a040941408c0428121045022108a04051140802a28124025020c04a0400a940a008a81, 0xc016028202c04240580a008b010411602020ac040055808201b01000b602000ec06600240d08048189009022481204250240a090481212090204c12040582408308481409090204a120502224088444814028902420920441124080a248100549022405204180a409011481, 0x411a028013404041680800ad010403a020017404001e80cc00301a4006031800c06480180c300301a1006038100c06820180c84030109406024240c04058180830830140906028110c04422180908230120846020288c04025180802a30112026020c04c040889808805301, 0x400107210020e410041c80088390009072000a0e4000c1cd2006018c00c034201806240300e0406014028c034801406240280e0405019080a02308140425028090905010260a0202c1405024280a0445012104a0201294040152808111501002aa0218034050406808480d01, 0x410007242000e424001cc040039408007241000e442001c8820039084007204800e405001ca010039202007200c00e500401c8208039009007200a00e500201c8404039008807200500e480101c8802039008407200880e400501c9001039100207208040e408081c8005039, 0x280b2400816440102c808205900840b2008816400502c900105910020b2080416408082c8011059000a0b2800216420042c820085900110b2001216400142c8001859c00007340000e640001cc400039180007308000e490001c8600039820007284000e448001c8300039, 0x8010d208021a4004434800486900050d200061a460002c92000590c000b2240016418002c908005909000b2410016442002c882005908400b2048016405002ca01005920200b2044016401802ca00805904100b2042016402402c802805940080b2201016420202c8044059, 0x20800d221001a4410034842006902400d202801a5008034901006902200d202401a4018034a00806904100d201201a4014034a00406910080d210101a4022034801406920040d220081a4041034804206900440d200281a4800834880106904020d200441a4002834a000869, 0x10080e201101c400a038900207110040e202081c4021038802207100140e240041c4400838820107102020e200441c4002838800307104010e202021c4004438800487100050e200061c460003492000690c000d284001a4480034830006941000d242001a4240034a040069, 0x9070200a0e042021c0804438100287020208e040211c08022381000a7021002e040045c08004b81000370248001c4180038908007110800e220801c4210038812007101400e280401c4808038811007101200e200c01c5004038820807102100e201201c4014038a004071, 0x90b0200a16040222c080145812004b0200896040052c090015810402b020405604008ac080055810006b0210036040406c08008d810003b024800e050801c0a08038121007021200e048201c0884038108407020480e040501c09010381012070200c0e041041c08108381, 0x400f200401e400403c800407900040f200041e400043c80057010801e020803c04000f80c4006810c00d030401a0409034080306810210d020111a0400a34092005810c00b0242016042402c090405811040b0210816040902c080a05812020b0204416040182c08208581, 0x4040180408030001006020000c0000019a60e10b4c1c116983812d3070144001e044003c084007810400f020401e040403c080407810040f020041e040043c080047810004f020005e040007c0c00007940000f240001e440003c840007904000f204001e404003c8040079, 0x404038040807000100e020001c0000038003005010500a000a0140410028042005000400a0206014020c028001805010200a01040140008028080805008100a00020140400028040005000000a000a00c04100180020030103006010600c000c0180810030082006000400c, 0x404188040831000106201000c4000408808001100800220000044000807804080f008001e000a034021006808180d000301a0204034020806800100d010101a0102034000406808000d008001a0000034000405808000b0003012020402400080480408090100012000401c, 0x21031804186300820c6000418c040431804086300010c6010018c000031800185f00820be010217c02002f80018430082086010210c020021800383d008607a010a0f402101e808183d000307a01040f400081e804083d000107a01000f4000c188081031008206200040c4, 0x20433804006700000ce000e194021832804286500050ca0108194040c32804186500030ca0104194000832804086500010ca01001940000328008063010f0c6021c18c0234318086063010b0c6021418c022431804406300870c6000e18c041831808286300850c6000a18c, 0x230348085869008b0d202141a4022834800506900890d201101a4021c34808306901050d2010a1a4001434804206900830d200061a4020834800106901010d201021a4000434804006900000d2000c19c021433800286700840ce020619c000c33808106700820ce000419c, 0x40436804086d00010da01001b4000036800486b00880d6020e1ac041835800306b00850d601081ac040c35804186b00030d601041ac000835808086b00810d600021ac020035800006b00120d201221a4004434808806900900d200201a4043c348087069008d0d202181a4, 0x21037808186f00830de00061bc040837804106f00020de02021bc020437800086f00800de00001bc004036808786d010e0da011a1b4043036808586d010a0da01121b4022036804386d01060da000c1b4041436804286d00050da01081b4020c36800186d00820da00041b4, 0x3837808686f008c0de01161bc022837804486f00880de020e1bc001c37808306f00850de000a1bc]


namespace CheckpointCase_c7_n12
private def coreWords_0 : List Nat := [0x3c00b00043, 0x6400b00043, 0x3c00d00043, 0x6c00d00043, 0x7c00d00043, 0x4c00f00043, 0x6c01300043, 0x6c01900043, 0x44009000c3, 0x7c009000c3, 0x3c00d000c3, 0x7400d000c3, 0x7c00d000c3, 0x4400f000c3, 0x4c00700143, 0x5400700143, 0x5400b00143, 0x7401500143, 0x44009001c3, 0x6c009001c3, 0x5400d001c3, 0x6c00d001c3, 0x7c00d001c3, 0x4c011001c3, 0x54011001c3, 0x6c013001c3, 0x6400b00243, 0x6401100243, 0x6c01900243, 0x5400f002c3, 0x64015002c3, 0x5400f00343, 0x7401500343, 0x4c011003c3, 0x54011003c3, 0x6401500443, 0x7401900543, 0x7401b00643, 0xbc02b00843, 0xe402b00843, 0xfc02b00843, 0xbc02d00843, 0xec02d00843, 0xfc02d00843, 0xcc02f00843, 0xec03300843, 0xec03900843, 0xc4029008c3, 0xdc029008c3, 0xfc029008c3, 0xbc02d008c3, 0xf402d008c3, 0xfc02d008c3, 0xc402f008c3, 0xdc02f008c3, 0xf4037008c3, 0xcc02700943, 0xd402700943, 0xfc02700943, 0xd402b00943, 0xdc02b00943, 0xfc02b00943, 0xdc03300943, 0xf403500943, 0xf403700943, 0xc4029009c3, 0xec029009c3, 0xfc029009c3, 0xd402d009c3, 0xec02d009c3, 0xfc02d009c3, 0xcc031009c3, 0xd4031009c3, 0xec033009c3, 0xdc02b00a43, 0xe402b00a43, 0xfc02b00a43, 0xe403100a43, 0xec03700a43, 0xec03900a43, 0xd402f00ac3, 0xdc02f00ac3, 0xe403500ac3, 0xd402f00b43, 0xf403500b43, 0xf403b00b43, 0xcc03100bc3, 0xd403100bc3, 0xdc03300bc3, 0xe403500c43, 0xec03700cc3, 0xf403900d43, 0xf403b00dc3, 0xf403b00e43, 0x13c04b01043, 0x16404b01043, 0x17c04b01043, 0x13c04d01043, 0x17c04d01043, 0x14c04f01043, 0x16c05301043, 0x16c05901043, 0x144049010c3, 0x15c049010c3, 0x17c049010c3, 0x13c04d010c3, 0x17404d010c3, 0x17c04d010c3, 0x14404f010c3, 0x15c04f010c3, 0x174057010c3, 0x14c04701143, 0x15404701143, 0x17c04701143, 0x15404b01143, 0x15c04b01143, 0x17c04b01143, 0x15c05301143, 0x17405501143, 0x17405701143]
private def coreWords_1 : List Nat := [0x144049011c3, 0x16c049011c3, 0x17c049011c3, 0x15404d011c3, 0x17c04d011c3, 0x14c051011c3, 0x154051011c3, 0x16c053011c3, 0x15c04b01243, 0x16404b01243, 0x17c04b01243, 0x16405101243, 0x16c05701243, 0x16c05901243, 0x15404f012c3, 0x15c04f012c3, 0x164055012c3, 0x15404f01343, 0x17405501343, 0x17405b01343, 0x14c051013c3, 0x154051013c3, 0x15c053013c3, 0x16405501443, 0x16c057014c3, 0x17405901543, 0x17405b015c3, 0x17405b01643, 0x1fc06b01843, 0x1fc06d01843, 0x1cc06f01843, 0x1ec07301843, 0x1ec07901843, 0x1fc069018c3, 0x1f406d018c3, 0x1fc06d018c3, 0x1c406f018c3, 0x1dc06f018c3, 0x1f4077018c3, 0x1fc06701943, 0x1fc06b01943, 0x1dc07301943, 0x1f407501943, 0x1f407701943, 0x1fc069019c3, 0x1fc06d019c3, 0x1cc071019c3, 0x1d4071019c3, 0x1ec073019c3, 0x1fc06b01a43, 0x1e407101a43, 0x1ec07701a43, 0x1ec07901a43, 0x1d406f01ac3, 0x1dc06f01ac3, 0x1e407501ac3, 0x1d406f01b43, 0x1f407501b43, 0x1f407b01b43, 0x1cc07101bc3, 0x1d407101bc3, 0x1dc07301bc3, 0x1e407501c43, 0x1ec07701cc3, 0x1f407901d43, 0x1f407b01dc3, 0x1f407b01e43, 0x23c08b02043, 0x27c08b02043, 0x23c08d02043, 0x26c08d02043, 0x27c08d02043, 0x24c08f02043, 0x26c09302043, 0x26c09902043, 0x244089020c3, 0x25c089020c3, 0x27c089020c3, 0x23c08d020c3, 0x27408d020c3, 0x27c08d020c3, 0x24408f020c3, 0x25c08f020c3, 0x274097020c3, 0x24c08702143, 0x25408702143, 0x27c08702143, 0x25c08b02143, 0x27c08b02143, 0x25c09302143, 0x27409502143, 0x27409702143, 0x244089021c3, 0x26c089021c3, 0x27c089021c3, 0x25408d021c3, 0x26c08d021c3, 0x27c08d021c3, 0x24c091021c3, 0x254091021c3, 0x26c093021c3, 0x25c08b02243, 0x26408b02243, 0x27c08b02243, 0x26409102243, 0x26c09902243, 0x25408f022c3, 0x25c08f022c3, 0x25408f02343, 0x27409502343, 0x27409b02343, 0x24c091023c3, 0x254091023c3, 0x25c093023c3, 0x26409502443, 0x26c097024c3, 0x27409902543, 0x27409b025c3, 0x27409b02643, 0x2bc0ab02843]
private def coreWords_2 : List Nat := [0x2e40ab02843, 0x2fc0ab02843, 0x2bc0ad02843, 0x2ec0ad02843, 0x2fc0ad02843, 0x2cc0af02843, 0x2ec0b302843, 0x2ec0b902843, 0x2c40a9028c3, 0x2dc0a9028c3, 0x2fc0a9028c3, 0x2bc0ad028c3, 0x2f40ad028c3, 0x2fc0ad028c3, 0x2c40af028c3, 0x2f40b7028c3, 0x2cc0a702943, 0x2d40a702943, 0x2fc0a702943, 0x2d40ab02943, 0x2dc0ab02943, 0x2fc0ab02943, 0x2dc0b302943, 0x2f40b502943, 0x2f40b702943, 0x2c40a9029c3, 0x2d40ad029c3, 0x2ec0ad029c3, 0x2fc0ad029c3, 0x2cc0b1029c3, 0x2d40b1029c3, 0x2ec0b3029c3, 0x2dc0ab02a43, 0x2e40ab02a43, 0x2fc0ab02a43, 0x2e40b102a43, 0x2ec0b902a43, 0x2dc0af02ac3, 0x2e40b502ac3, 0x2d40af02b43, 0x2f40b502b43, 0x2f40bb02b43, 0x2cc0b102bc3, 0x2d40b102bc3, 0x2dc0b302bc3, 0x2e40b502c43, 0x2ec0b702cc3, 0x2f40b902d43, 0x2f40bb02e43, 0x37c0cb03043, 0x33c0cd03043, 0x36c0cd03043, 0x3440c9030c3, 0x37c0cd030c3, 0x35c0cf030c3, 0x3740d7030c3, 0x3540cb03143, 0x35c0cb03143, 0x37c0cb03143, 0x35c0d303143, 0x3740d503143, 0x3740d703143, 0x3440c9031c3, 0x36c0c9031c3, 0x3540cd031c3, 0x37c0cd031c3, 0x3540d1031c3, 0x35c0cb03243, 0x3640d103243, 0x3540cf032c3, 0x35c0cf032c3, 0x3640d5032c3, 0x3540cf03343, 0x3740d503343, 0x3640d503443, 0x36c0d7034c3, 0x3740db035c3, 0x3e40eb03843, 0x3bc0ed03843, 0x3ec0ed03843, 0x3fc0ed03843, 0x3cc0ef03843, 0x3c40e9038c3, 0x3f40ed038c3, 0x3fc0ed038c3, 0x3f40f7038c3, 0x3cc0e703943, 0x3d40e703943, 0x3d40eb03943, 0x3dc0eb03943, 0x3fc0eb03943, 0x3dc0f303943, 0x3c40e9039c3, 0x3fc0e9039c3, 0x3d40ed039c3, 0x3ec0ed039c3, 0x3fc0ed039c3, 0x3cc0f1039c3, 0x3d40f1039c3, 0x3dc0eb03a43, 0x3e40eb03a43, 0x3ec0f703a43, 0x3d40ef03b43, 0x3f40f503b43, 0x3f40fb03b43, 0x3ec0f703cc3, 0xab028400b00044, 0xad028400d00044, 0xaf028400f00044, 0xb3028401300044, 0xb9028401900044, 0xa9028c009000c4, 0xad028c00d000c4, 0xaf028c00f000c4, 0xb1028c011000c4, 0xbd028c01d000c4, 0xa7029400700144, 0xab029400b00144, 0xb3029401300144, 0xb5029401500144]
private def coreWords_3 : List Nat := [0xbd029401d00144, 0xa9029c009001c4, 0xad029c00d001c4, 0xb1029c011001c4, 0xb3029c013001c4, 0xb5029c015001c4, 0xab02a400b00244, 0xb102a401100244, 0xb902a401900244, 0xaf02ac00f002c4, 0xb502ac015002c4, 0xb902ac019002c4, 0xaf02b400f00344, 0xb502b401500344, 0xbb02b401b00344, 0xb102bc011003c4, 0xb302bc013003c4, 0xb502bc015003c4, 0xb302c401300444, 0xb502c401500444, 0xb902c401900444, 0xbb02cc01b004c4, 0xb902d401900544, 0xbb02e401b00644, 0xbd02e401d00644, 0xcb030400b00044, 0xcd030400d00044, 0xcf030400f00044, 0xd3030401300044, 0xd9030401900044, 0xc9030c009000c4, 0xcd030c00d000c4, 0xcf030c00f000c4, 0xd1030c011000c4, 0xc7031400700144, 0xcb031400b00144, 0xd3031401300144, 0xd5031401500144, 0xc9031c009001c4, 0xcd031c00d001c4, 0xd1031c011001c4, 0xd3031c013001c4, 0xd5031c015001c4, 0xcb032400b00244, 0xd9032401900244, 0xcf032c00f002c4, 0xd5033401500344, 0xd5033c015003c4, 0xd3034401300444, 0xd5034401500444, 0xd9034401900444, 0xd9035401900544, 0xeb038400b00044, 0xed038400d00044, 0xef038400f00044, 0xf3038401300044, 0xf9038401900044, 0xe9038c009000c4, 0xed038c00d000c4, 0xef038c00f000c4, 0xf1038c011000c4, 0xe7039400700144, 0xeb039400b00144, 0xf3039401300144, 0xf5039401500144, 0xe9039c009001c4, 0xed039c00d001c4, 0xf5039c015001c4, 0xeb03a400b00244, 0xf903a401900244, 0xef03ac00f002c4, 0xf503b401500344, 0xf503bc015003c4, 0xf303c401300444, 0xf503c401500444, 0xf903c401900444, 0xf903d401900544, 0x8b020402b00844, 0x8d020402d00844, 0x8f020402f00844, 0x93020403300844, 0x99020403900844, 0x9b020403b00844, 0x9f020403f00844, 0x89020c029008c4, 0x8f020c02f008c4, 0x91020c031008c4, 0x97020c037008c4, 0x9d020c03d008c4, 0x9f020c03f008c4, 0x87021402700944, 0x8b021402b00944, 0x93021403300944, 0x95021403500944, 0x97021403700944, 0x9d021403d00944, 0x9f021403f00944, 0x89021c029009c4, 0x8d021c02d009c4, 0x91021c031009c4, 0x93021c033009c4, 0x95021c035009c4, 0x9b021c03b009c4, 0x9f021c03f009c4, 0x91022403100a44, 0x97022403700a44, 0x99022403900a44, 0x9b022403b00a44, 0x9f022403f00a44, 0x8f022c02f00ac4, 0x95022c03500ac4, 0x97022c03700ac4, 0x99022c03900ac4, 0x9f022c03f00ac4, 0x8f023402f00b44, 0x95023403500b44, 0x9b023403b00b44, 0x9d023403d00b44, 0x9f023403f00b44, 0x91023c03100bc4]
private def coreWords_4 : List Nat := [0x93023c03300bc4, 0x95023c03500bc4, 0x97023c03700bc4, 0x93024403300c44, 0x95024403500c44, 0x99024403900c44, 0x97024c03700cc4, 0x9b024c03b00cc4, 0x99025403900d44, 0x9d025403d00d44, 0x9b025c03b00dc4, 0x9d025c03d00dc4, 0x9b026403b00e44, 0x9d026403d00e44, 0x9d026c03d00ec4, 0xcb030402b00844, 0xcf030402f00844, 0xd3030403300844, 0xd9030403900844, 0xdb030403b00844, 0xdf030403f00844, 0xc9030c029008c4, 0xcf030c02f008c4, 0xd1030c031008c4, 0xdd030c03d008c4, 0xdf030c03f008c4, 0xc7031402700944, 0xcb031402b00944, 0xd5031403500944, 0xd7031403700944, 0xdd031403d00944, 0xc9031c029009c4, 0xd1031c031009c4, 0xd3031c033009c4, 0xd5031c035009c4, 0xdb031c03b009c4, 0xcb032402b00a44, 0xd1032403100a44, 0xd9032403900a44, 0xdb032403b00a44, 0xcf032c02f00ac4, 0xd5032c03500ac4, 0xcf033402f00b44, 0xd1033c03100bc4, 0xd3033c03300bc4, 0xd5033c03500bc4, 0xd7033c03700bc4, 0xd5034403500c44, 0xd9035403900d44, 0xdd035403d00d44, 0xdb035c03b00dc4, 0xdb036403b00e44, 0xdd036c03d00ec4, 0xeb038402b00844, 0xef038402f00844, 0xf3038403300844, 0xf9038403900844, 0xfb038403b00844, 0xe9038c029008c4, 0xed038c02d008c4, 0xef038c02f008c4, 0xf1038c031008c4, 0xfd038c03d008c4, 0xe7039402700944, 0xf3039403300944, 0xf5039403500944, 0xf7039403700944, 0xe9039c029009c4, 0xf1039c031009c4, 0xf3039c033009c4, 0xf5039c035009c4, 0xfb039c03b009c4, 0xeb03a402b00a44, 0xf103a403100a44, 0xf903a403900a44, 0xfb03a403b00a44, 0xf503ac03500ac4, 0xf703ac03700ac4, 0xf903ac03900ac4, 0xfb03b403b00b44, 0xff03b403f00b44, 0xf103bc03100bc4, 0xf303bc03300bc4, 0xf503bc03500bc4, 0xf703bc03700bc4, 0xf303c403300c44, 0xf503c403500c44, 0xfb03cc03b00cc4, 0xf903d403900d44, 0xfb03dc03b00dc4, 0xfb03e403b00e44, 0x8b020404b01044, 0x8f020404f01044, 0x93020405301044, 0x99020405901044, 0x9b020405b01044, 0x9f020405f01044, 0x8f020c04f010c4, 0x91020c051010c4, 0x97020c057010c4, 0x9d020c05d010c4, 0x9f020c05f010c4, 0x8b021404b01144, 0x95021405501144, 0x97021405701144, 0x9d021405d01144, 0x9f021405f01144, 0x89021c049011c4, 0x91021c051011c4, 0x93021c053011c4, 0x95021c055011c4, 0x9b021c05b011c4, 0x9f021c05f011c4, 0x8b022404b01244, 0x91022405101244, 0x97022405701244, 0x99022405901244, 0x9b022405b01244, 0x9f022405f01244, 0x8f022c04f012c4]
private def coreWords_5 : List Nat := [0x95022c055012c4, 0x97022c057012c4, 0x99022c059012c4, 0x9f022c05f012c4, 0x8f023404f01344, 0x95023405501344, 0x9b023405b01344, 0x9d023405d01344, 0x9f023405f01344, 0x91023c051013c4, 0x93023c053013c4, 0x95023c055013c4, 0x97023c057013c4, 0x93024405301444, 0x95024405501444, 0x99024405901444, 0x97024c057014c4, 0x9b024c05b014c4, 0x99025405901544, 0x9d025405d01544, 0x9b025c05b015c4, 0x9d025c05d015c4, 0x9b026405b01644, 0x9d026405d01644, 0x9d026c05d016c4, 0xaf028404f01044, 0xb3028405301044, 0xb9028405901044, 0xbb028405b01044, 0xbf028405f01044, 0xa9028c049010c4, 0xaf028c04f010c4, 0xb1028c051010c4, 0xb7028c057010c4, 0xbd028c05d010c4, 0xbf028c05f010c4, 0xab029404b01144, 0xb3029405301144, 0xb5029405501144, 0xb7029405701144, 0xbd029405d01144, 0xbf029405f01144, 0xad029c04d011c4, 0xb1029c051011c4, 0xb3029c053011c4, 0xb5029c055011c4, 0xbb029c05b011c4, 0xbf029c05f011c4, 0xab02a404b01244, 0xb102a405101244, 0xb702a405701244, 0xb902a405901244, 0xbb02a405b01244, 0xbf02a405f01244, 0xaf02ac04f012c4, 0xb502ac055012c4, 0xb702ac057012c4, 0xb902ac059012c4, 0xbf02ac05f012c4, 0xaf02b404f01344, 0xb502b405501344, 0xbb02b405b01344, 0xbd02b405d01344, 0xbf02b405f01344, 0xb102bc051013c4, 0xb302bc053013c4, 0xb502bc055013c4, 0xb702bc057013c4, 0xb302c405301444, 0xb502c405501444, 0xb902c405901444, 0xb702cc057014c4, 0xbb02cc05b014c4, 0xb902d405901544, 0xbd02d405d01544, 0xbb02dc05b015c4, 0xbd02dc05d015c4, 0xbb02e405b01644, 0xbd02e405d01644, 0xbd02ec05d016c4, 0xef038c04f010c4, 0xf1038c051010c4, 0xf7038c057010c4, 0xff038c05f010c4, 0xeb039404b01144, 0xf5039405501144, 0xf3039c053011c4, 0xf5039c055011c4, 0xff039c05f011c4, 0xf103a405101244, 0xf703a405701244, 0xfb03a405b01244, 0xff03a405f01244, 0xf503ac055012c4, 0xf703ac057012c4, 0xf903ac059012c4, 0xef03b404f01344, 0xfb03b405b01344, 0xfd03b405d01344, 0xff03b405f01344, 0xf503bc055013c4, 0xf303c405301444, 0xf903c405901444, 0xf703cc057014c4, 0xfb03e405b01644, 0xfd03e405d01644, 0x8f020406f01844, 0x93020407301844, 0x99020407901844, 0x9b020407b01844, 0x9f020407f01844, 0x8f020c06f018c4, 0x91020c071018c4, 0x9d020c07d018c4, 0x9f020c07f018c4, 0x93021407301944, 0x9d021407d01944, 0x9f021407f01944, 0x91021c071019c4, 0x9b021c07b019c4]
private def coreWords_6 : List Nat := [0x9f021c07f019c4, 0x91022407101a44, 0x97022407701a44, 0x99022407901a44, 0x9b022407b01a44, 0x9f022407f01a44, 0x8f022c06f01ac4, 0x95022c07501ac4, 0x97022c07701ac4, 0x99022c07901ac4, 0x9f022c07f01ac4, 0x8f023406f01b44, 0x9b023407b01b44, 0x9d023407d01b44, 0x9f023407f01b44, 0x91023c07101bc4, 0x93023c07301bc4, 0x95023c07501bc4, 0x97023c07701bc4, 0x93024407301c44, 0x95024407501c44, 0x99024407901c44, 0x97024c07701cc4, 0x9b024c07b01cc4, 0x9d025407d01d44, 0x9d025c07d01dc4, 0x9b026407b01e44, 0x9d026407d01e44, 0x9d026c07d01ec4, 0xaf028406f01844, 0xb3028407301844, 0xb9028407901844, 0xbb028407b01844, 0xbf028407f01844, 0xaf028c06f018c4, 0xb1028c071018c4, 0xb7028c077018c4, 0xbd028c07d018c4, 0xbf028c07f018c4, 0xb3029407301944, 0xbd029407d01944, 0xbf029407f01944, 0xb1029c071019c4, 0xb3029c073019c4, 0xbb029c07b019c4, 0xbf029c07f019c4, 0xb102a407101a44, 0xb702a407701a44, 0xb902a407901a44, 0xbb02a407b01a44, 0xbf02a407f01a44, 0xaf02ac06f01ac4, 0xb502ac07501ac4, 0xb702ac07701ac4, 0xb902ac07901ac4, 0xbf02ac07f01ac4, 0xaf02b406f01b44, 0xbb02b407b01b44, 0xbd02b407d01b44, 0xbf02b407f01b44, 0xb102bc07101bc4, 0xb302bc07301bc4, 0xb502bc07501bc4, 0xb702bc07701bc4, 0xb302c407301c44, 0xb502c407501c44, 0xb902c407901c44, 0xb702cc07701cc4, 0xbb02cc07b01cc4, 0xb902d407901d44, 0xbd02d407d01d44, 0xbd02dc07d01dc4, 0xbb02e407b01e44, 0xbd02e407d01e44, 0xbd02ec07d01ec4, 0xcf030406f01844, 0xd9030407901844, 0xcf030c06f018c4, 0xdf030c07f018c4, 0xdd031407d01944, 0xdf031407f01944, 0xd1031c071019c4, 0xd3031c073019c4, 0xd5031c075019c4, 0xdb031c07b019c4, 0xdf031c07f019c4, 0xd1032407101a44, 0xd7032407701a44, 0xd9032407901a44, 0xdb032407b01a44, 0xdf032407f01a44, 0xcf032c06f01ac4, 0xd7032c07701ac4, 0xdf032c07f01ac4, 0xcf033406f01b44, 0xdb033407b01b44, 0xdd033407d01b44, 0xdf033407f01b44, 0xd3033c07301bc4, 0xd7033c07701bc4, 0xd3034407301c44, 0xd5034407501c44, 0xdb034c07b01cc4, 0xdd035407d01d44, 0xdd035c07d01dc4, 0xdd036407d01e44, 0xdd036c07d01ec4, 0x240088020001000200006, 0x260088020001800200006, 0x340088020005000200006, 0x280090020002000400006, 0xd8026008000600005, 0x3c0098020007000600006, 0x3400a0020005000800006, 0x3c00a0020007000800006, 0xd8030008001000005, 0x3c00c0020007001000006, 0xd8034008001400005, 0x380090022006000400086, 0x3a0090022006800400086]
private def coreWords_7 : List Nat := [0x2a0098022002800600086, 0x380098022006000600086, 0x3200a8022004800a00086, 0x3a00a8022006800a00086, 0x3400c8022005001200086, 0x3800c8022006001200086, 0x3a00d0022006801400086, 0x2c00a0024003000800106, 0x2e00a0024003800800106, 0x3000b0024004000c00106, 0x3800b0024006000c00106, 0x3800b8024006000e00106, 0x3a00b8024006800e00106, 0x3a00c0024006801000106, 0x3c00a8026007000a00186, 0x3800b8026006000e00186, 0x3c00b8026007000e00186, 0xe0036009801800185, 0x3200b0028004800c00206, 0x3c00b8028007000e00206, 0x3400c8028005001200206, 0x3c00c8028007001200206, 0x3000b002a004000c00286, 0x3200b002a004800c00286, 0x3a00c002a006801000286, 0x3c00c002a007001000286, 0x3c00c802a007001200286, 0xd803000b001000305, 0x3800c802c006001200306, 0xe003600b001800305, 0x3e00e002e007801800386, 0x3e00e802e007801a00386, 0x3e00f002e007801c00386, 0xf803600c001e00405, 0x3e00e8030007801a00406, 0x3e00f0030007801c00406, 0x3e00d0032007801400486, 0x3e00e0032007801800486, 0x3e00f0032007801c00486, 0xf803600d001e00505, 0x3e00e8034007801a00506, 0xf803800d801e00605, 0x440108040001000200006, 0x460108040001800200006, 0x540108040005000200006, 0x480110040002000400006, 0x158046010000600005, 0x5c0118040007000600006, 0x540120040005000800006, 0x5c0120040007000800006, 0x158050010001000005, 0x5c0140040007001000006, 0x158054010001400005, 0x580110042006000400086, 0x5a0110042006800400086, 0x4a0118042002800600086, 0x580118042006000600086, 0x520128042004800a00086, 0x5a0128042006800a00086, 0x540148042005001200086, 0x580148042006001200086, 0x5a0150042006801400086, 0x4c0120044003000800106, 0x4e0120044003800800106, 0x500130044004000c00106, 0x580130044006000c00106, 0x580138044006000e00106, 0x5a0138044006800e00106, 0x5a0140044006801000106, 0x5c0128046007000a00186, 0x580138046006000e00186, 0x5c0138046007000e00186, 0x160056011801800185, 0x520130048004800c00206, 0x5c0138048007000e00206, 0x540148048005001200206, 0x5c0148048007001200206, 0x50013004a004000c00286, 0x52013004a004800c00286, 0x5a014004a006801000286, 0x5c014004a007001000286, 0x5c014804a007001200286, 0x158050013001000305, 0x58014804c006001200306, 0x160056013001800305, 0x5e016004e007801800386, 0x5e016804e007801a00386, 0x5e017004e007801c00386, 0x178056014001e00405, 0x5e0168050007801a00406, 0x5e0150052007801400486, 0x5e0160052007801800486, 0x178056015001e00505, 0x5e0168054007801a00506, 0x178058015801e00605, 0x640188060001000200006, 0x660188060001800200006, 0x740188060005000200006, 0x680190060002000400006, 0x700190060004000400006, 0x1d8066018000600005, 0x7c0198060007000600006, 0x7401a0060005000800006, 0x7c01a0060007000800006, 0x1d8070018001000005, 0x7c01c0060007001000006, 0x1d8074018001400005, 0x780190062006000400086, 0x7a0190062006800400086, 0x6a0198062002800600086, 0x780198062006000600086, 0x7201a8062004800a00086, 0x7a01a8062006800a00086, 0x7401c8062005001200086, 0x7801c8062006001200086, 0x7a01d0062006801400086, 0x6c01a0064003000800106, 0x6e01a0064003800800106, 0x7001b0064004000c00106, 0x7801b0064006000c00106]
private def coreWords_8 : List Nat := [0x7801b8064006000e00106, 0x7a01b8064006800e00106, 0x7a01c0064006801000106, 0x7c01a8066007000a00186, 0x7801b8066006000e00186, 0x7c01b8066007000e00186, 0x1e0076019801800185, 0x7201b0068004800c00206, 0x7c01b8068007000e00206, 0x7401c8068005001200206, 0x7c01c8068007001200206, 0x7001b006a004000c00286, 0x7201b006a004800c00286, 0x7a01c006a006801000286, 0x7c01c006a007001000286, 0x7c01c806a007001200286, 0x1d807001b001000305, 0x7801c806c006001200306, 0x1e007601b001800305, 0x840208080001000200006, 0x860208080001800200006, 0x940208080005000200006, 0x900210080004000400006, 0x258086020000600005, 0x9c0218080007000600006, 0x940220080005000800006, 0x9c0220080007000800006, 0x258090020001000005, 0x9c0240080007001000006, 0x258094020001400005, 0x980210082006000400086, 0x9a0210082006800400086, 0x8a0218082002800600086, 0x980218082006000600086, 0x920228082004800a00086, 0x9a0228082006800a00086, 0x940248082005001200086, 0x980248082006001200086, 0x9a0250082006801400086, 0x8e0220084003800800106, 0x900230084004000c00106, 0x980230084006000c00106, 0x980238084006000e00106, 0x9a0238084006800e00106, 0x9a0240084006801000106, 0x9c0228086007000a00186, 0x980238086006000e00186, 0x9c0238086007000e00186, 0x260096021801800185, 0x920230088004800c00206, 0x9c0238088007000e00206, 0x940248088005001200206, 0x9c0248088007001200206, 0x90023008a004000c00286, 0x92023008a004800c00286, 0x9a024008a006801000286, 0x9c024008a007001000286, 0x9c024808a007001200286, 0x258090023001000305, 0x98024808c006001200306, 0x260096023001800305, 0x9e026008e007801800386, 0x9e026808e007801a00386, 0x9e027008e007801c00386, 0x278096024001e00405, 0x9e0268090007801a00406, 0x9e0270090007801c00406, 0x9e0250092007801400486, 0x9e0260092007801800486, 0x9e0270092007801c00486, 0x278096025001e00505, 0x9e0268094007801a00506, 0x278098025801e00605, 0x440108040009002200806, 0x460108040009802200806, 0x54010804000d002200806, 0x48011004000a002400806, 0x50011004000c002400806, 0x56011804000d802600806, 0x5c011804000f002600806, 0x54012004000d002800806, 0x5c012004000f002800806, 0x56014004000d803000806, 0x5c014004000f003000806, 0x56015004000d803400806, 0x58011004200e002400886, 0x5a011004200e802400886, 0x4a011804200a802600886, 0x58011804200e002600886, 0x52012804200c802a00886, 0x5a012804200e802a00886, 0x54014804200d003200886, 0x58014804200e003200886, 0x5a015004200e803400886, 0x4c012004400b002800906, 0x4e012004400b802800906, 0x50013004400c002c00906, 0x58013004400e002c00906, 0x58013804400e002e00906, 0x5a013804400e802e00906, 0x5a014004400e803000906, 0x5c012804600f002a00986, 0x58013804600e002e00986, 0x5c013804600f002e00986, 0x58015804600e003600986, 0x52013004800c802c00a06, 0x5c013804800f002e00a06, 0x54014804800d003200a06, 0x5c014804800f003200a06, 0x50013004a00c002c00a86, 0x52013004a00c802c00a86, 0x5a014004a00e803000a86, 0x5c014004a00f003000a86, 0x5c014804a00f003200a86, 0x56014004c00d803000b06, 0x58014804c00e003200b06, 0x58015804c00e003600b06, 0x5e016004e00f803800b86, 0x5e016805000f803a00c06, 0x5e015005200f803400c86]
private def coreWords_9 : List Nat := [0x5e016005200f803800c86, 0x5e016805400f803a00d06, 0x640188060009002200806, 0x660188060009802200806, 0x74018806000d002200806, 0x68019006000a002400806, 0x70019006000c002400806, 0x76019806000d802600806, 0x7c019806000f002600806, 0x7401a006000d002800806, 0x7c01a006000f002800806, 0x7601c006000d803000806, 0x7601d006000d803400806, 0x78019006200e002400886, 0x7a019006200e802400886, 0x6a019806200a802600886, 0x78019806200e002600886, 0x7201a806200c802a00886, 0x7a01a806200e802a00886, 0x7401c806200d003200886, 0x7801c806200e003200886, 0x7a01d006200e803400886, 0x6c01a006400b002800906, 0x6e01a006400b802800906, 0x7001b006400c002c00906, 0x7801b006400e002c00906, 0x7801b806400e002e00906, 0x7a01b806400e802e00906, 0x7a01c006400e803000906, 0x7c01a806600f002a00986, 0x7801b806600e002e00986, 0x7c01b806600f002e00986, 0x7801d806600e003600986, 0x7201b006800c802c00a06, 0x7c01b806800f002e00a06, 0x7401c806800d003200a06, 0x7c01c806800f003200a06, 0x7001b006a00c002c00a86, 0x7201b006a00c802c00a86, 0x7a01c006a00e803000a86, 0x7c01c006a00f003000a86, 0x7c01c806a00f003200a86, 0x7601c006c00d803000b06, 0x7801c806c00e003200b06, 0x7801d806c00e003600b06, 0xa402880a0009002200806, 0xa602880a0009802200806, 0xb402880a000d002200806, 0xa802900a000a002400806, 0xb002900a000c002400806, 0xb602980a000d802600806, 0xbc02980a000f002600806, 0xb402a00a000d002800806, 0xbc02a00a000f002800806, 0xb602c00a000d803000806, 0xbc02c00a000f003000806, 0xb602d00a000d803400806, 0xb802900a200e002400886, 0xba02900a200e802400886, 0xaa02980a200a802600886, 0xb802980a200e002600886, 0xb202a80a200c802a00886, 0xba02a80a200e802a00886, 0xb402c80a200d003200886, 0xb802c80a200e003200886, 0xba02d00a200e803400886, 0xac02a00a400b002800906, 0xae02a00a400b802800906, 0xb002b00a400c002c00906, 0xb802b00a400e002c00906, 0xb802b80a400e002e00906, 0xba02b80a400e802e00906, 0xba02c00a400e803000906, 0xbc02a80a600f002a00986, 0xb802b80a600e002e00986, 0xbc02b80a600f002e00986, 0xb802d80a600e003600986, 0xb202b00a800c802c00a06, 0xbc02b80a800f002e00a06, 0xb402c80a800d003200a06, 0xbc02c80a800f003200a06, 0xb002b00aa00c002c00a86, 0xb202b00aa00c802c00a86, 0xba02c00aa00e803000a86, 0xbc02c00aa00f003000a86, 0xbc02c80aa00f003200a86, 0xb602c00ac00d803000b06, 0xb802c80ac00e003200b06, 0xb802d80ac00e003600b06, 0xbe02e00ae00f803800b86, 0xbe02e80ae00f803a00b86, 0xbe02f00ae00f803c00b86, 0xbe02d80b000f803600c06, 0xbe02e80b000f803a00c06, 0xbe02f00b000f803c00c06, 0xbe02d00b200f803400c86, 0xbe02e00b200f803800c86, 0xbe02f00b200f803c00c86, 0xbe02d80b400f803600d06, 0xbe02e80b400f803a00d06, 0xbe02e00b600f803800d86, 0x640188060011004201006, 0x660188060011804201006, 0x740188060015004201006, 0x680190060012004401006, 0x700190060014004401006, 0x760198060015804601006, 0x7c0198060017004601006, 0x7401a0060015004801006, 0x7c01a0060017004801006, 0x7601c0060015805001006, 0x7c01c0060017005001006, 0x7601d0060015805401006, 0x780190062016004401086, 0x7a0190062016804401086, 0x6a0198062012804601086, 0x780198062016004601086, 0x7201a8062014804a01086, 0x7a01a8062016804a01086, 0x7401c8062015005201086]
private def coreWords_10 : List Nat := [0x7801c8062016005201086, 0x7a01d0062016805401086, 0x6c01a0064013004801106, 0x6e01a0064013804801106, 0x7001b0064014004c01106, 0x7801b0064016004c01106, 0x7801b8064016004e01106, 0x7a01b8064016804e01106, 0x7a01c0064016805001106, 0x7c01a8066017004a01186, 0x7801b8066016004e01186, 0x7c01b8066017004e01186, 0x7801d8066016005601186, 0x7201b0068014804c01206, 0x7c01b8068017004e01206, 0x7401c8068015005201206, 0x7c01c8068017005201206, 0x7001b006a014004c01286, 0x7201b006a014804c01286, 0x7a01c006a016805001286, 0x7c01c006a017005001286, 0x7c01c806a017005201286, 0x7601c006c015805001306, 0x7801c806c016005201306, 0x7801d806c016005601306, 0xc403080c0011004201006, 0xc603080c0011804201006, 0xd403080c0015004201006, 0xc803100c0012004401006, 0xd603180c0015804601006, 0xdc03180c0017004601006, 0xd403200c0015004801006, 0xdc03200c0017004801006, 0xdc03400c0017005001006, 0xda03100c2016804401086, 0xca03180c2012804601086, 0xd403480c2015005201086, 0xda03500c2016805401086, 0xce03200c4013804801106, 0xd003300c4014004c01106, 0xd803300c4016004c01106, 0xd803380c4016004e01106, 0xda03380c4016804e01106, 0xda03400c4016805001106, 0xdc03280c6017004a01186, 0xd803380c6016004e01186, 0xdc03380c6017004e01186, 0xd803580c6016005601186, 0xdc03380c8017004e01206, 0xd003300ca014004c01286, 0xd203300ca014804c01286, 0xda03400ca016805001286, 0xdc03400ca017005001286, 0xdc03480ca017005201286, 0xd603400cc015805001306, 0xd803580cc016005601306, 0xde03600d2017805801486, 0xe403880e0019006201806, 0xe603880e0019806201806, 0xf403880e001d006201806, 0xe803900e001a006401806, 0xf603980e001d806601806, 0xf403a00e001d006801806, 0xfa03900e201e806401886, 0xea03980e201a806601886, 0xf803980e201e006601886, 0xf203a80e201c806a01886, 0xfa03a80e201e806a01886, 0xf403c80e201d007201886, 0xf803c80e201e007201886, 0xfa03d00e201e807401886, 0xec03a00e401b006801906, 0xee03a00e401b806801906, 0xf003b00e401c006c01906, 0xf803b00e401e006c01906, 0xfa03b80e401e806e01906, 0xf803b80e601e006e01986, 0xfc03b80e601f006e01986, 0xf203b00e801c806c01a06, 0xf403c80e801d007201a06, 0xfc03c80e801f007201a06, 0xf003b00ea01c006c01a86, 0xf203b00ea01c806c01a86, 0xfa03c00ea01e807001a86, 0xf803c80ec01e007201b06, 0xf803d80ec01e007601b06, 0xa402880a0021008202006, 0xa602880a0021808202006, 0xb402880a0025008202006, 0xa802900a0022008402006, 0xb002900a0024008402006, 0xb602980a0025808602006, 0xbc02980a0027008602006, 0xb402a00a0025008802006, 0xbc02a00a0027008802006, 0xb602c00a0025809002006, 0xbc02c00a0027009002006, 0xb602d00a0025809402006, 0xb802900a2026008402086, 0xba02900a2026808402086, 0xaa02980a2022808602086, 0xb802980a2026008602086, 0xb202a80a2024808a02086, 0xba02a80a2026808a02086, 0xb402c80a2025009202086, 0xb802c80a2026009202086, 0xba02d00a2026809402086, 0xac02a00a4023008802106, 0xae02a00a4023808802106, 0xb002b00a4024008c02106, 0xb802b00a4026008c02106, 0xb802b80a4026008e02106, 0xba02b80a4026808e02106, 0xba02c00a4026809002106, 0xbc02a80a6027008a02186, 0xb802b80a6026008e02186, 0xb802d80a6026009602186, 0xb202b00a8024808c02206, 0xbc02b80a8027008e02206, 0xb402c80a8025009202206]
private def coreWords_11 : List Nat := [0xbc02c80a8027009202206, 0xb002b00aa024008c02286, 0xb202b00aa024808c02286, 0xba02c00aa026809002286, 0xbc02c00aa027009002286, 0xbc02c80aa027009202286, 0xb602c00ac025809002306, 0xb802c80ac026009202306, 0xb802d80ac026009602306, 0xbe02e00ae027809802386, 0xbe02e80ae027809a02386, 0xbe02d80b0027809602406, 0xbe02e80b0027809a02406, 0xbe02f00b0027809c02406, 0xbe02d00b2027809402486, 0xbe02e00b2027809802486, 0xbe02f00b2027809c02486, 0xbe02e80b4027809a02506, 0xc403080c0021008202006, 0xc603080c0021808202006, 0xd403080c0025008202006, 0xd603180c0025808602006, 0xdc03180c0027008602006, 0xd403200c0025008802006, 0xdc03200c0027008802006, 0xca03180c2022808602086, 0xd403480c2025009202086, 0xda03500c2026809402086, 0xcc03200c4023008802106, 0xd003300c4024008c02106, 0xd803380c4026008e02106, 0xda03400c4026809002106, 0xd803580c6026009602186, 0xd203300c8024808c02206, 0xdc03380c8027008e02206, 0xd403480c8025009202206, 0xd203300ca024808c02286, 0xda03400ca026809002286, 0xdc03400ca027009002286, 0xd603400cc025809002306, 0xd803480cc026009202306, 0xd803580cc026009602306, 0xde03580d0027809602406, 0xde03680d0027809a02406, 0xde03700d0027809c02406, 0xde03500d2027809402486, 0xe403880e0021008202006, 0xe603880e0021808202006, 0xf403880e0025008202006, 0xe803900e0022008402006, 0xf403a00e0025008802006, 0xfc03a00e0027008802006, 0xf603c00e0025809002006, 0xfc03c00e0027009002006, 0xea03980e2022808602086, 0xf803980e2026008602086, 0xfa03a80e2026808a02086, 0xf403c80e2025009202086, 0xf803c80e2026009202086, 0xec03a00e4023008802106, 0xf003b00e4024008c02106, 0xf803b00e4026008c02106, 0xfa03c00e4026809002106, 0xfc03a80e6027008a02186, 0xf803b80e6026008e02186, 0xfc03b80e6027008e02186, 0xf203b00e8024808c02206, 0xfc03b80e8027008e02206, 0xf403c80e8025009202206, 0xf003b00ea024008c02286, 0xf203b00ea024808c02286, 0xfa03c00ea026809002286, 0xfc03c00ea027009002286, 0xf603c00ec025809002306, 0xf803c80ec026009202306, 0xfe03d80f0027809602406, 0xfe03e80f0027809a02406, 0xfe03e00f6027809802586, 0xc403080c002900a202806, 0xc603080c002980a202806, 0xd403080c002d00a202806, 0xc803100c002a00a402806, 0xd003100c002c00a402806, 0xd403200c002d00a802806, 0xdc03200c002f00a802806, 0xd603400c002d80b002806, 0xdc03400c002f00b002806, 0xd603500c002d80b402806, 0xd803180c202e00a602886, 0xd203280c202c80aa02886, 0xd403480c202d00b202886, 0xd803480c202e00b202886, 0xcc03200c402b00a802906, 0xce03200c402b80a802906, 0xd003300c402c00ac02906, 0xda03380c402e80ae02906, 0xda03400c402e80b002906, 0xd803380c602e00ae02986, 0xdc03380c602f00ae02986, 0xdc03380c802f00ae02a06, 0xd403480c802d00b202a06, 0xd003300ca02c00ac02a86, 0xda03400ca02e80b002a86, 0xd603400cc02d80b002b06, 0xde03600ce02f80b802b86, 0xde03680ce02f80ba02b86, 0xde03700ce02f80bc02b86, 0xde03680d002f80ba02c06, 0xde03500d202f80b402c86, 0xde03600d202f80b802c86, 0xde03580d402f80b602d06, 0xde03680d402f80ba02d06, 0xde03600d602f80b802d86, 0xe403880e002900a202806, 0xe603880e002980a202806, 0xf403880e002d00a202806, 0xe803900e002a00a402806, 0xf003900e002c00a402806, 0xfc03980e002f00a602806, 0xf403a00e002d00a802806]
private def coreWords_12 : List Nat := [0xf603c00e002d80b002806, 0xfc03c00e002f00b002806, 0xf603d00e002d80b402806, 0xea03980e202a80a602886, 0xf203a80e202c80aa02886, 0xec03a00e402b00a802906, 0xee03a00e402b80a802906, 0xfa03c00e402e80b002906, 0xfc03b80e602f00ae02986, 0xfc03b80e802f00ae02a06, 0xf003b00ea02c00ac02a86, 0xf203b00ea02c80ac02a86, 0xfa03c00ea02e80b002a86, 0xf603c00ec02d80b002b06, 0xf803d80ec02e00b602b06, 0xfe03e00ee02f80b802b86, 0xfe03f00ee02f80bc02b86, 0xfe03d80f002f80b602c06, 0xfe03e80f402f80ba02d06, 0xfc03a80e603700ca03186, 0xfe03f00ee03780dc03386, 0xfe03d80f003780d603406, 0xfe03e80f003780da03406, 0xfe03d80f403780d603506, 0xfe03e80f403780da03506, 0x420100022008000200006, 0x440100024008000400006, 0x460100026008000600006, 0x480100028008000800006, 0x540100034008001400006, 0x15804000d802000005, 0x5c010003c008001c00006, 0x460108026008800600086, 0x520108032008801200086, 0x540108034008801400086, 0x580108038008801800086, 0x5a010803a008801a00086, 0x480110028009000800106, 0x4c011002c009000c00106, 0x4e011002e009000e00106, 0x580110038009001800106, 0x5a011003a009001a00106, 0x4a011802a009800a00186, 0x4e011802e009800e00186, 0x15804600d802600185, 0x5c011803c009801c00186, 0x4c012002c00a000c00206, 0x4e012002e00a000e00206, 0x54012003400a001400206, 0x5c012003c00a001c00206, 0x4c012802c00a800c00286, 0x5a012803a00a801a00286, 0x5c012803c00a801c00286, 0x50013003000b001000306, 0x52013003200b001200306, 0x15804c00d802c00305, 0x58013003800b001800306, 0x58013803800b801800386, 0x5a013803a00b801a00386, 0x5c013803c00b801c00386, 0x5e013803e00b801e00386, 0x15805000d803000405, 0x5a014003a00c001a00406, 0x5c014003c00c001c00406, 0x54014803400c801400486, 0x58014803800c801800486, 0x5c014803c00c801c00486, 0x5e014803e00c801e00486, 0x15805400d803400505, 0x5a015003a00d001a00506, 0x5e015003e00d001e00506, 0x16005600e003600605, 0x17805600f803600785, 0x5e016003e00e001e00606, 0x5e016803e00e801e00686, 0x5e017003e00f001e00706, 0x620180022008000200006, 0x640180024008000400006, 0x660180026008000600006, 0x680180028008000800006, 0x740180034008001400006, 0x1d806000d802000005, 0x7c018003c008001c00006, 0x660188026008800600086, 0x6a018802a008800a00086, 0x720188032008801200086, 0x740188034008801400086, 0x780188038008801800086, 0x7a018803a008801a00086, 0x680190028009000800106, 0x6c019002c009000c00106, 0x6e019002e009000e00106, 0x700190030009001000106, 0x780190038009001800106, 0x7a019003a009001a00106, 0x6a019802a009800a00186, 0x6e019802e009800e00186, 0x1d806600d802600185, 0x780198038009801800186, 0x7c019803c009801c00186, 0x6c01a002c00a000c00206, 0x6e01a002e00a000e00206, 0x7201a003200a001200206, 0x7401a003400a001400206, 0x7c01a003c00a001c00206, 0x6c01a802c00a800c00286, 0x7201a803200a801200286, 0x7a01a803a00a801a00286, 0x7c01a803c00a801c00286, 0x7001b003000b001000306, 0x7201b003200b001200306, 0x1d806c00d802c00305, 0x7801b003800b001800306, 0x7801b803800b801800386, 0x7a01b803a00b801a00386, 0x1d807000d803000405, 0x7a01c003a00c001a00406, 0x7401c803400c801400486, 0x7801c803800c801800486, 0x1d807400d803400505]
private def coreWords_13 : List Nat := [0x7a01d003a00d001a00506, 0x1e007600e003600605, 0x620180042010000200006, 0x640180044010000400006, 0x660180046010000600006, 0x680180048010000800006, 0x740180054010001400006, 0x1d8060015804000005, 0x7c018005c010001c00006, 0x660188046010800600086, 0x6a018804a010800a00086, 0x740188054010801400086, 0x780188058010801800086, 0x7a018805a010801a00086, 0x680190048011000800106, 0x6c019004c011000c00106, 0x6e019004e011000e00106, 0x700190050011001000106, 0x780190058011001800106, 0x7a019005a011001a00106, 0x6a019804a011800a00186, 0x6e019804e011800e00186, 0x1d8066015804600185, 0x780198058011801800186, 0x7c019805c011801c00186, 0x6c01a004c012000c00206, 0x6e01a004e012000e00206, 0x7401a0054012001400206, 0x7c01a005c012001c00206, 0x6c01a804c012800c00286, 0x7001a8050012801000286, 0x7201a8052012801200286, 0x7a01a805a012801a00286, 0x7c01a805c012801c00286, 0x7001b0050013001000306, 0x7201b0052013001200306, 0x1d806c015804c00305, 0x7801b0058013001800306, 0x7801b8058013801800386, 0x7a01b805a013801a00386, 0x7c01b805c013801c00386, 0x1d8070015805000405, 0x7a01c005a014001a00406, 0x7c01c005c014001c00406, 0x7401c8054014801400486, 0x7801c8058014801800486, 0x7c01c805c014801c00486, 0x1d8074015805400505, 0x7a01d005a015001a00506, 0x1e0076016005600605, 0x620180042010002200806, 0x640180044010002400806, 0x660180046010002600806, 0x680180048010002800806, 0x700180050010003000806, 0x740180054010003400806, 0x640188044010802400886, 0x660188046010802600886, 0x6a018804a010802a00886, 0x720188052010803200886, 0x740188054010803400886, 0x780188058010803800886, 0x7a018805a010803a00886, 0x680190048011002800906, 0x6c019004c011002c00906, 0x6e019004e011002e00906, 0x700190050011003000906, 0x780190058011003800906, 0x7a019005a011003a00906, 0x6a019804a011802a00986, 0x6e019804e011802e00986, 0x780198058011803800986, 0x7c019805c011803c00986, 0x6c01a004c012002c00a06, 0x6e01a004e012002e00a06, 0x7201a0052012003200a06, 0x7401a0054012003400a06, 0x7c01a005c012003c00a06, 0x6c01a804c012802c00a86, 0x7001a8050012803000a86, 0x7201a8052012803200a86, 0x7a01a805a012803a00a86, 0x7c01a805c012803c00a86, 0x7001b0050013003000b06, 0x7201b0052013003200b06, 0x7601b0056013003600b06, 0x7801b0058013003800b06, 0x7801b8058013803800b86, 0x7a01c005a014003a00c06, 0x7401c8054014803400c86, 0x7a01d005a015003a00d06, 0xc203000a2028008202006, 0xc603000a6028008602006, 0xc803000a8028008802006, 0xd603000b6028009602006, 0xc603080a6028808602086, 0xcc03100ac029008c02106, 0xce03100ae029008e02106, 0xd003100b0029009002106, 0xca03180aa029808a02186, 0xce03180ae029808e02186, 0xd603180b6029809602186, 0xcc03200ac02a008c02206, 0xce03200ae02a008e02206, 0xd203200b202a009202206, 0xd403200b402a009402206, 0xcc03280ac02a808c02286, 0xd003280b002a809002286, 0xda03280ba02a809a02286, 0xd003300b002b009002306, 0xd203300b202b009202306, 0xd603300b602b009602306, 0xd803380b802b809802386, 0xda03380ba02b809a02386, 0xd603400b602c009602406, 0xda03400ba02c009a02406, 0xdc03400bc02c009c02406, 0xdc03480bc02c809c02486, 0xda03500ba02d009a02506, 0xe203800a2028008202006]
private def coreWords_14 : List Nat := [0xe803800a8028008802006, 0xf003800b0028009002006, 0xf603800b6028009602006, 0xe403880a4028808402086, 0xe603880a6028808602086, 0xea03880aa028808a02086, 0xf203880b2028809202086, 0xf403880b4028809402086, 0xfa03880ba028809a02086, 0xe803900a8029008802106, 0xec03900ac029008c02106, 0xfa03900ba029009a02106, 0xea03980aa029808a02186, 0xee03980ae029808e02186, 0xec03a00ac02a008c02206, 0xee03a00ae02a008e02206, 0xf403a00b402a009402206, 0xec03a80ac02a808c02286, 0xf203a80b202a809202286, 0xfa03a80ba02a809a02286, 0xf003b00b002b009002306, 0xf203b00b202b009202306, 0xf603b00b602b009602306, 0xf803b00b802b009802306, 0xfa03b80ba02b809a02386, 0xf603c00b602c009602406, 0xfa03c00ba02c009a02406, 0xf603d00b602d009602506, 0xfa03d00ba02d009a02506, 0xea03980ca031808a02186, 0xee03980ce031808e02186, 0xf203a00d2032009202206, 0xec03a80cc032808c02286, 0xf203b00d2033009202306, 0xfe03c80de034809e02486, 0xf603d00d6035009602506, 0xfe03d80de035809e02586, 0xe203800c203000a202806, 0xf403800d403000b402806, 0xf603800d603000b602806, 0xe603880c603080a602886, 0x60010002000004, 0x62010802200084, 0x64011002400104, 0x66011802600184, 0x68012002800204, 0x6a012802a00284, 0x6c013002c00304, 0x6e013802e00384, 0x70014003000404, 0x72014803200484, 0x74015003400504, 0x1d805600d83, 0x78016003800604, 0x7a016803a00684, 0x7c017003c00704, 0x7e017803e00784, 0xe003000a002004, 0xe203080a202084, 0xe403100a402104, 0xe603180a602184, 0xe803200a802204, 0xea03280aa02284, 0xec03300ac02304, 0xee03380ae02384, 0xf003400b002404, 0xf203480b202484, 0xf403500b402504, 0xf603580b602584, 0xf803600b802604, 0xfa03680ba02684, 0x1f0074019004c011001400300048, 0x3f00f403900cc031009402300848, 0x5f0174059014c051011404301048, 0x7f01f407901cc071019406301848, 0x5f01f82, 0x1fc05f04003, 0x40405d01f03, 0x101040807c01704, 0x10101f405d04084, 0x40c05b01e83, 0x103041007a01684, 0x10301ec05b04104, 0x41405901e03, 0x105041807801604, 0x10501e405904184, 0x41c05701d83, 0x10701dc05704204, 0x42405501d03, 0x3f01782, 0x5f805e00f83, 0x17c03f05f83, 0x5fc03d01703, 0x17f060005c00f04, 0x17f017403d06004, 0x60403b01683, 0x181060805a00e84, 0x181016c03b06084, 0x60c03901603, 0x183061005800e04, 0x183016403906104, 0x61403701583, 0x185061805600d84, 0x185015c03706184, 0x61c03501503, 0x187015403506204, 0x62403301483, 0x3f01f82, 0x1fc03f07f03, 0x7f403d01f03, 0x1fd07f807c00f04, 0x1fd01f403d07f84, 0x7fc03b01e83, 0x17c03f0ae83, 0x2bb0af005c00f04, 0xaf403b01683, 0x2bd016c03b0af84, 0xafc03901603, 0x1fc03f0de03, 0xde403d01f03]
private def coreWords_15 : List Nat := [0x1f00f82, 0xfd803e00783, 0xfc01f0fd83, 0xfdc01d00f03, 0x3f70fe003c00704, 0x3f700f401d0fe04, 0xfe401b00e83, 0x3f90fe803a00684, 0x3f900ec01b0fe84, 0xfec01900e03, 0x3fb00e40190ff04, 0xff43fe00d83, 0xffc01500d03, 0x11d003e00783, 0x47511d803c00704, 0x11dc01b00e83, 0x1f01782, 0x15c805e00783, 0x17c01f15c83, 0x15cc01d01703, 0x4b4809e00783, 0x4b4c01d02703, 0x12d34b5009c00704, 0x12d3027401d4b504, 0x4b5401b02683, 0x12d54b5809a00684, 0x12d5026c01b4b584, 0x4b5c01902603, 0x63180be00783, 0x631c01d02f03, 0x18c763200bc00704, 0x632401b02e83, 0x18c963280ba00684, 0x632c01902e03, 0x18cb02e401963304, 0x63358ce02d83, 0x18cf63400b400504, 0x18d163480b200484, 0x634c01102c03, 0x6f000fe00783, 0x1bc16f080fc00704, 0x1bc36f100fa00684, 0x6f1401903e03, 0xa6900fe00783, 0x29a5a6980fc00704, 0x29a7a6a00fa00684, 0xa6a401903e03, 0x1f00602, 0xaa8801e00603, 0xaa8c01d00483, 0x2aa3aa9001c00484, 0x2aa30074013aa904, 0x2aa5006c2, 0xaa96aa600683, 0x2aa7aaa001800104, 0xaaa6aaa00383, 0xaaac01500183, 0x2aabaab001400184, 0x2aab0054007aab04, 0x2aad004c003aab84, 0xaabc01100783, 0x2aafaac001e00404, 0x2ab1aac800e00304, 0x2ab3aad001a00304, 0x2ab5005400baad84, 0x2ab7002c009aae04, 0x2ab90024007aae84, 0x2abbaaf001000104, 0x2abd000c001aaf84, 0x2abf0074001ab004, 0xab0403f00e03, 0x1f00482, 0xae8001e00483, 0xae8401d00783, 0x2ba1ae8801e00704, 0xae8c01b00203, 0x2ba3ae9001a00204, 0xae9401900083, 0x2ba5ae9801800084, 0x2ba50064003ae984, 0xae9eba800283, 0xaea401500303, 0x2ba9aea801400304, 0x2babaeb001800484, 0xaeb401100703, 0x1f00702, 0xb27801e00703, 0x2c9fb28001c00404, 0xb28401b00183, 0x2ca1b28801a00184, 0x2ca1006c007b2884, 0xb28c01900483, 0x2ca30064013b2904, 0xb296ca600203, 0xb29c01500383, 0x2ca7b2a001400384, 0xb2a401300783, 0x1f00102, 0xb67001e00103, 0xb67401d00083, 0x2d9db67801c00084, 0x2d9d0074003b6784, 0xb67c01b00383, 0x2d9fb68001a00384, 0xb68401900403, 0x2da1b68801800404, 0xb68eda400303, 0xb69401500203, 0x2da5b69801400204, 0x2da50054009b6984, 0x2da7004c001b6a04, 0x2da9b6a801800404, 0x2dabb6b001a00384, 0xb6b6dae00303, 0xb6bc00b00183, 0x2dafb6c000a00184, 0x2daf002c007b6c04, 0x2db1b6c801400204, 0x2db10054009b6c84, 0x2db3b6d000a00184]
private def coreWords_16 : List Nat := [0x2db3002c007b6d04, 0x2db5b6d801e00104, 0x2db70074003b6e04, 0x2db9004c001b6e84, 0xb6ec03f00903, 0x2dbbb6f003e00904, 0x2dbb00fc025b6f04, 0xb6f403d00883, 0x2dbdb6f803c00884, 0xb6fc03b00b83, 0x1f00082, 0xba6801e00083, 0xba6c01d00603, 0x2e9bba7001c00604, 0x2e9b0074019ba704, 0xba7401b00283, 0x2e9dba7801a00284, 0xba7c01900003, 0x2e9fba8001800004, 0x2e9f0064001ba804, 0xba86ea200503, 0x2ea3ba9001a00504, 0xba9401300103, 0x2ea5004c005ba984, 0x2ea7004c011baa04, 0x2ea9baa800e00184, 0xbaac00d00203, 0x1f00402, 0xbe6001e00403, 0xbe6401d00003, 0x2f99be6801c00004, 0x2f990074001be684, 0xbe6c01b00303, 0x2f9bbe7001a00304, 0xbe7401900783, 0x2f9dbe7801e00604, 0xbe7efa000683, 0xbe8401500283, 0x2fa1be8801400284, 0x2fa1005400bbe884, 0xbe8c01300703, 0x2fa30074013be904, 0x2fa5be9801000104, 0xbe9efa800383, 0x2fa9bea800e00304, 0x2fab002c009beb04, 0x2fad0024007beb84, 0x2faf0054007bec04, 0x2fb1bec801800104, 0x2fb3004c003bed04, 0x2fb5000c001bed84, 0xbedc03f00c03, 0x1f00002, 0xc25801e00003, 0xc25c01d00103, 0x3097c26001c00104, 0x30970074005c2604, 0xc26401b00503, 0x3099c26801a00504, 0x3099006c015c2684, 0xc26c01900703, 0x309bc27001c00604, 0x309b0074019c2704, 0xc27709e00183, 0x309f00542, 0xc27f0a000503, 0x30a1004c011c2884, 0xc28c01100083, 0x30a30044003c2904, 0x30a5c29800e00204, 0x30a7c2a000c00284, 0x30a9c2a801a00284, 0x30abc2b000c00204, 0x30adc2b800e00184, 0x30af004c005c2c04, 0xc2c400300783]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16
private def coreClauses := coreWords.map fun w => (unpackEntry 0 14 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 15054720 0 ps7 [(11, false)] 1996 c7_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 15054720 0 ps7 [(11, false)] 1996 c7_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x84019004c00d00045073, 0x1d00660188060010804000c002c0090907b, 0xec019004c00d000405c00f803600d002c00a001c0040d09a, 0x2f00f80360078014004060c3, 0x1f407b01a8056011804000c802c00a890c4, 0x7501b4066007000e001860c6, 0x23408702f80ba02d050d7, 0x40c07901c404f01f00720170048011004000680100010d0e7, 0x7d01dc069003400103180b602b00a8025808c022005c01580460101010a, 0x7d01cc05301980600158046010800e0018a110, 0xf403b017803e0078511d, 0x130034007017003e008001e006800e0028a11f, 0x13c052012003400c802c00a07121, 0x28c09f0034009000c0a4028008802109124, 0x2b40b002a809c026809002287125, 0xd7030c0de02f80bc02b86126, 0x25409102e00ae02985127, 0x3540cb026008e02105128, 0x15405c011801c003800a00187129, 0x17c03b00bc021004c0a000f801e007001a005000e00280080018f12a, 0x57011403e00d0032007000a0018812e, 0x130034005000c0b800e003200b00240088a132, 0x1d0064013004400d00046133, 0xac019004c00d000405c00f87135, 0x16407a01d00620180054010801a00509136, 0x27407901cc06f019405f01740570154053012c04700ec03100bc027009402103180a4028007a01c006a00f801e0051b13a, 0x7f01b006400e002c00a002400680100028a13b, 0x5c012804800d003200a001c004000a0018a13c, 0x5f011402a009800a00186140, 0xf803c00b801e00385142, 0x3d40ed02f00ae02985144, 0x1f407001b003600c002c0090714a, 0x1c406c019003800b00280090714b, 0x6c011007801c0048514c, 0x9d025c0b802900a20260614e, 0x3ec0ed02f00a60280514f, 0x9702240ba02a80a202686150, 0x154045007000a00185152, 0x25c0b802b80a6028809802187156, 0x23c0aa02980a2028008602087158, 0x5b011c04c00c802c00a06159, 0xb67401d00343185, 0x7f017403f00ec013003400700e003200b002a006800e0028e191, 0x2cc0b80298098025808e02187194, 0x1fc05f011403b019804800280080018919a, 0x14c04500d8026001851b3, 0x17c04b00a002400805204, 0x7d01ec07600e003600b06209, 0xb90064015002400100d002800808211, 0x1ec073015804601005212, 0x1fc0710144076014804e012004600e003600b80260038d214, 0xad01fc06f01b40b800f803800b88236, 0x1fc07d019405f013c076018002a00289239, 0x3e00c001e007001a00406282, 0x1fc06700e002c00a0024006801000289294, 0x1fc06f01e806a00c802c00a802200680100028b2b2, 0x17c02b00a404800f801e005001000380060008b2b6, 0xad017c04f01340b800f803800b88315, 0x5d011405e007801c005000a00188320, 0x3500a405c00f803000a801e007001a005000e00280080018e32d, 0xb9006401500240a0025008802008334, 0x91023c057013c01c006801000288335, 0x17c04b011c03100bc027027001e0070010003800a0018d336, 0x1fc06b01200440100539f, 0x7f01ac05f012004400d002c00a0020007000e0018c4d0, 0x1f407b017c05d01a0060015804a011803200b002800680100028f4d1, 0x41407f01f406b015c07a0168044010803400a00140020d4da, 0xc700ec031009c0250168050011084db, 0x29407f01f4065004c00500f803c00c894e8, 0x7701cc0b802b003800d803200b084f2, 0x1fc07d01740680168048010803800b002800680140008d4f4, 0x1cc07a019004e011001a004000e0010953d, 0x14404f00d00320088553f, 0xa500540130024005000c03400c80280088a546, 0x3100bc09e026801e006801000388547, 0x2b407d01bc06d003400700f002e00989549, 0x10101ec07901800480100654d, 0x17805c00f801e0070554e, 0x3e80f0027809c0268090023008a0210954f, 0x10101f006a012801c00286550, 0xb90064009028009c025008802008551, 0x1fc07200d003200b002a00a0022007000e0018b552, 0x7f019c05f01a0064018004801108554, 0xad005400d000c0a0025008202008555, 0xbe84015be883566, 0x5f010c0ba02d003e00e80340088856f, 0x7f01f405f012404400b002a00a0024007000a0018c571, 0x57014c0b802b003800d803200b08573, 0x2e40ab025008802005574, 0x1cc066015804e011800e00187576, 0x1fc05f00f403500ac028008001a004000a0018b578, 0x1fc05f00c4029017002a008001c003800a0018b57c, 0x1fc07201a803200b002a0088757e, 0x10301f4073017406a013803800d802c007001a004000e0028e581, 0x2cc07301bc057014c04700dc02f00840c602800960218d582, 0x55012c0ba028803a00d002a00888587, 0x1fc067013004801105588, 0xdc02f03180b602b80a6025808e0218958b, 0x7f01dc065007000a0018658c, 0xb4021007801a0038559a, 0x39c03b00c402f009c02500840b002900a001e806e0190d59d, 0xa10064013003400100e003200b0859e, 0x12d30254085022800a001865a3, 0xa7017c055011c0b200f803400c885a4, 0xe700ec031009c02502e80b0029085a7, 0x23c08302c00ac024008a021075a8, 0x7d01ec058013003800b065b5, 0x1fc055014c04f016004c011003c00d003200a8028008801c005000a002115b7, 0x7b01cc0760158046010065eb, 0x5f011405c007000a00186629, 0x7f01ac05c015004c012004400700140020a67d, 0x404063017404500d85683, 0x1fc068019004c0120044010002c00a09684, 0xd40310278096007801400407687, 0x5d015c05e00c802c00a801e00680140038a68a, 0x65017c04b00c402f026801e0068010003800a0010c68b, 0x5f011c04400b00280090668d, 0x7b01dc05c012001c0020668e, 0x5f016c04900e0036009866a2, 0xb7015c04b010c0b200c802a008886ae]
private def patchWords0_1 : List Nat := [0x40c07f01f406d0150042007000e001896af, 0x1f407501c407a006800e001076b1, 0xd000c0b802900980230084020886b2, 0x4f01d006c01a004800d002c00a086b4, 0x7d01cc05301b80660180046010800e0018a6b5, 0x1e807001b8064016804400d0032008896b7, 0x7f017c02f00e803200c002c00a8024007001a005000e0028008001906d4, 0x7e007826fb, 0x1fd01f403d00ec03800b066ff, 0x40407d017c04901e80640188044007000a0018b71f, 0xa901fc07901a40b200f803800c88721, 0xb29eca800383767, 0x35009402a007000a00186793, 0x1f407701bc070006801000287797, 0x7f019c064013004801106798, 0x40c07d017c05d011403a00a801a00289799, 0x1f407b00e003600b0579a, 0x17c057012407a0190062011077cc, 0x9d02140b602d00a0020067cd, 0x23c0b602d00b00280096020077ce, 0x2740ba02e00ac02900a20268098021097cf, 0x9502440be02e00ae027867d0, 0xb00040bc029809c0228086020087d1, 0xbe76f9e007837d2, 0xf5005400f001c0ae029808e021887d3, 0x2e40b002a809c0268090022877d4, 0x7f01f407b01cc04b00fc02900e002c00a8a7d5, 0x7f019c04f01a00640180048011087d6, 0x10301e803a006847d7, 0x1dc07001a801c0068010002877d8, 0x17c04901a8066018857d9, 0xc700ec031009c02502e80b0029087da, 0x1fc06b01e802e0090022008001a004000e0010b7db, 0x7d01ec064016004c011067dc, 0x7f00fc02901a805a012004400e802a009000a0018c7dd, 0x17405b01e007601b057de, 0x1fc07c015804c011804400f002c00a8024007000e00280080018f7df, 0x1f407b0160056013057e0, 0x17c04700b0028009057e1, 0x15c04f012003400c802c00a077e2, 0x3f00a402a0028006000867e3, 0x5b015c05c00f003200a067e4, 0x1fc0690028006000857e5, 0x17c0490028006000857e6, 0x16c04601080380098022008077e7, 0x1fc05f017405a015803200b002a00a001a0050010003800a0010f7e8, 0x15c053012c044006800e001077e9, 0x10301f405d016c03800b067ea, 0x7f01f407b012c03f00c405c00c802c00a801a004000e0010e7eb, 0xfc021004c00d001c05c00e801e006800e0028b7ec, 0x7f00fc00d01f005c00a800a001887ed, 0x7f017403f004c00d001c03a00b002a006800e0028c7ee, 0x7f01f406d0068014000867ef, 0x7d01e806a011003800d802e0090022008001a003800a0010e7f0, 0x1fc06b00a0024008057f1, 0x3b00dc02b00f801e003867f2, 0x7f01c405f016c051010406a019804a012004600e002e00b0028009907f3, 0x1fc06500d8026007000a001877f4, 0xc403e00e801e0068014003877f5, 0x1fc05f00a80280090020002877f6, 0x3d00ec02500f801e005067f7, 0x1dc07c019801c003800a001877f8, 0x7700a4064018804c012004400f80380098020007801c0068010002907f9, 0x7f017c07c0170036009801c003800a0018a7fb, 0x1c406c01900580130048011077fc, 0x5f012405c007000a001867fd, 0x7f01f406d00d0022008067fe, 0x1b006401600500130048011077ff, 0x1fc07401c803400c802800887800, 0xa501fc07301940b800f803800c88801, 0x9f017c04b011c082002800600088802, 0xa501fc07301940b8027809802488804]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 14)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x19004c00d00044073, 0x19004c00d000405c00f8609a, 0x17c019004c00d000450f1, 0x5f004c00d000403a00a8610a, 0x1f407b017c05101980620160044010804000c002c0090d10c, 0x5f012405c00f002a00986113, 0x64013003400700045127, 0x5f017004800f803a00d802a00a001e007001a006000e0018e129, 0x3b009c07201b006800a06130, 0x4407401a005a0150048010801a00509133, 0x29004c00d00044135, 0x27c07d01b405b016403f00d402f00940210034007000c00103b00cc020803c00a801800115145, 0xcd0034007000c001011804201008149, 0x33407d01bc06d0034007017004e01189153, 0x9100e403300c402302e00b202888156, 0x17405b017801e00605172, 0x7f01f003c00a8028008001c00288191, 0x29017801e007001a0060619a, 0x7f017c03f00ec07201a8062012004400a80260088c202, 0x7f01a402a009800a0018620c, 0x1e405100bc01101f007201a0060017004a011803600d001c006000e00191223, 0x5b011407c01c8068018005c01180180018a225, 0x1ec05f004c00d000402a00507226, 0x20c05f015c051010c01e00407243, 0x5f017404500d80260018628c, 0x17c05d00dc020007801c0068010003800a0018b2b2, 0x17c05d006400d008001e0068010003800a0018b2b6, 0x1dc06f016c0590278094007801a00600140038b2c7, 0x10501f405d016407a016801a0050831b, 0x3f009c06c01a006400a0631d, 0x7b017c05d00fc03700e802a00a001e007001a006000e0018e31e, 0x5d006405e00a8028008001e007001a003800a0018c320, 0x29006405c00f802a008001e007001a003800a0018c32d, 0x5b016408e021001a006000e001083e0, 0x5701240b4028003600d002800808470, 0x34007000c00102b008c0218082020094ca, 0xdc03500a402701c806a00e802a007801a0038b4d4, 0x7f017c03f00dc07a019803a00a8028007001a006000e0018e4e0, 0x1fc05f00fc03b01e8064017004800a8026008801a004000e0010f4e4, 0x5f017404d004407401a005a012001a0050a4e5, 0x1ec05f0174013003400100a87526, 0xfc035009c03a00680100010755c, 0x5f016c04b01d80740170048011003c00a0018005000e0010e55d, 0xdc029006800a00085578, 0x5f017004600d0028008001c003800a0018a57c, 0x2740b802c80ac028809802487580, 0x17c05d00d8020007801c0068010003800a0018b581, 0x174019017803a00a8022007801c0068014003800a0018d583, 0x64013003400101705587, 0x4c00d001c03e00e801e007001a00389592, 0x17c04900e0036009802200680100028959e, 0x17404501d8074005055ab, 0xb101cc07101740510134049004c00100f003200b00280080e5b4, 0x1f407701ac064006800e001075fc, 0x174029008001e007001a0050010003800a0010b636, 0x3400b00040b000f003600c002c00a80240080b667, 0x17c05c012003c00a8028008001c0028966d, 0x13c04b01d80740050567a, 0x1fc07d017c05b01e8076019805c012004600e803200a8022007000e0019167d, 0x1fc07d01ec05f00ec05c00a802800700180018b680, 0x7d01ec03d00ec4692, 0x7f018c0b802c803e00e0032008886b5, 0x40405d040836df, 0x7d01ec05f017405100fc03d012804400d8028008001a0028e71f, 0x10301e8064011001a001067db, 0x1fc05d00ec05e014804a00f002a00a0020007000a0018d7dd, 0x1c806200e003400c802a008877df, 0x5f00dc01d00f8028008001e006800e0028a7e3, 0x8700ec031009c0250068010001087e8, 0x7b017c03f00e802a00a001e007001a0060014004000e0010e7eb, 0x17404500d8034005057ed, 0x5d015401300040a800f003400c80280080a7ee, 0x7f01ac05f01b0048011067f0, 0xa3015c04b004400d000c03600c002c00a8a7f9, 0x2cc057014c013004400100d8030008097fa, 0x9f017c04d01240b202b00a802488803, 0x1fc07d01a004c012004400d802800980240018b805, 0x7d018c0a6028003c009802200808806, 0x7d01ec05f00ec05c012002a00a001e007001a0060014004000e00110807, 0x60407f01f404900fc03b01a805800a002400680100028d808, 0x1f407901cc03600d001a005000e00109809, 0x60407d017c049017005800f003a00d80260090022008001a0010f80a, 0x1fc05f01b004a011002a00980220028980b, 0x73019c06a00680100028680c, 0x1fd01f403d00ec480d, 0x1f407b00f403b00d8580e, 0x1fc05f012804400a802600880200028980f, 0x5b015c04b008405c012003c00a08810, 0x10301e806a012801a00286812, 0x7d01ec03f019803800d86813, 0x7f01a406a012804601086814, 0x2e405d0164019002400100f002800809815, 0x1fc03b009c07201b002a00a07816, 0x7d01d401300040a800f003400c80280080a817, 0x29009c01e007001a00406818, 0x17c048011002c00a002400807819, 0x1f4065004c00102a00a000f003200a00240080b81a, 0xbd027407d01ec075018c681b, 0x3f008c0ba02d00a20268094007801a0050a81c, 0x2840bc029803c00b802a0098781d, 0x1fc06b017c064012004400980220080981e, 0x7f017c05d01d804800d802600880200018a81f, 0x3b400d000c00101d0066019006201809820, 0x7d01ec05d015406401106821, 0xfc0460110042010002200807822, 0x3f00dc025007000a00186823, 0x40c07f017c07a00a0024008001a00289824, 0x1fc05f01b006a012804200b0028009000a0018b825, 0x3f009403c007000a00186826, 0x7f01ec05f017403f011003600a0020007001a004000a0018e827, 0x1fc071017405101e006801380480110042005000e0020d828, 0x7f017c07801b005a012804400d003200a80280088020006801000290829, 0x7f01ec05f017404400d003200a8028008802000680100028e82a, 0xb90174059014404b00f003000a8882b, 0x27405d016405702180180018782c, 0xbc02101c806c01a802a007801a0038982d, 0x2f008c0b802b80a602880980218882e, 0x16c04901180180018582f, 0x3400103200ac02a00a0023008802009830, 0xbd027405d016405701346831]
private def patchWords1_1 : List Nat := [0xa901fc07b01c406900f803a00c08832, 0x17805a00d0032008801e006801000389833, 0xab017c057012c0b400f803600d08834, 0xab017c057012c0b000f803600c08835, 0x8f00cc02f008c0b402c80aa02888836, 0x21c07b019c08e007801a00387837, 0x7b019c05d0164057023801e007001a006000e0018c838, 0x3b00a401800184839, 0x5f00f403b017001e0060683a, 0x1d003401e0060483b, 0x3d00dc03501e006c0190683c, 0x4c00503300b202b00a4024808c0210983d, 0x21c07b019c03500bc01e00680140038983e, 0xbc02303180ae02980a202380860208983f, 0x1fc067017c04301105840, 0x5d015c0a6028003c00d802600808841, 0xa1003400b00040b000c002c00a88842, 0x5d015c00d002c00102c003c00d803000b002a0080c843, 0xa701fc07b019c0b000f803a00c08845, 0x5d016408e021801c006000e00188846, 0x5f013c04300d803000b06847, 0x7b019c0aa028803a00a802600888848, 0x26407b01d406b019c00b00140010288094021008200e802a009802200811849, 0x1fc07b019c05f017404400e80340088984a, 0x7f017c03701c806c0168044010803a00b002a0088c84b, 0x7f019c05f00dc07201b005a011003a00b002a0088c84c, 0x1fc06f01ac07601580540100784d, 0xb1005401300440a200d00320088884e, 0x28405d010c013002c00102c803c00c802a0088b84f, 0x124078019005a011001a006001000109850, 0x1ec0670174059023801e007001a006000e0018b851, 0x5d016405102f80bc02c009e025801e0060a852, 0x1f407b00e003600605854, 0x1f407b019801800185855, 0x55014405c007000e00186856, 0x1c406f019c072015005201087857, 0x17c05b012401800185858, 0xa301fc07d01c406300f803c00c08859, 0x1ec05f017403700bc03a00a8028007801a006000e0018d85a, 0x41c07600d8385b, 0x7f01e406900bc07a01a803a00a8885c, 0x17c05b011c07c01c80680170785d, 0x16c04901e00760060585e, 0x11003400303300b002b00a2024008c0208a85f, 0x4700f403500bc04c012803200a88860, 0x17c04900e802a008801800187861, 0x154047004c00b00040a20250086020808000c802a0088d862, 0x1c406f019c07200d003200887863, 0x1f407501c4066006000e00187864, 0x13c05a012803a00c002a00887865, 0x3e00e801e007001a005001000388866, 0x5f011405c00f002a00986867, 0xa70034009001c0b2024808c02208868, 0x3700cc03a006800e00106869, 0x7f01a407a00e802a0088686a, 0xbc07201b006a0150042010003200a8022007801a0038d86b, 0x7d01e408e021801c006000e0018886d, 0xcd005400d000c00101500420100886e, 0x81017c05b010408e007801a0038886f, 0x1f4065016c059023801e007001a006000e0010b870, 0x16804400d0032008801a004000e00109871, 0x1fc06a019804c0128046010802c00a89872, 0x4407a01d00680188054012001a00509873, 0x7f01a804c012804200b002a00888874, 0x1e4011001407a01d006a0188054012003a00c002a0068d875, 0x14c05a011001a004000e00107876, 0x7d01e405f016c047023801e007001a006000e0018c877, 0xd402f009c06c01a006400a07878, 0x7701ac0b002b003600c002c00a88879, 0xb00240b202b0092023008a0220887a, 0x7301e806801900480110040006800e0010a87b, 0x20c07d01dc05f0144043007801c0040987c, 0xa301f4071018c00d002c00100f003000b002a0080c87d, 0x16c0570278094007801a0050787e, 0x7901ac0a6028803800a80260088887f, 0x5f011406a019802a00986880, 0x17c04f01d0072018805c015003c00d803000b001c0040d882, 0x55012c044006000e00106883, 0x1fc07b01a401800185884, 0x51013c07401c806201506885, 0x1f407701bc03500c409e007801c00500100038b886, 0x3b00cc02f01d807000406887, 0x7f017c07a01b005c012003a00a801c006800a0018c888, 0x5f0174059014c051011403b00bc02d01d807201c006c01a004800a802800992889, 0x1d406f019c063018405f011403f00ec03900dc02d003400700040ac00600140011388a, 0x3880e0025008602100820200788b, 0xad01f40630034007000403c00980220080a88c, 0x7501bc09e026801e00680140038888d]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 14)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x1f405f015c0130034001016804e00189003, 0x1781007, 0x1f8105e, 0x400105f, 0x11404e010001c003800600007061, 0x8700c402d009c010003000a00108066, 0x164037008401b014004e00f003400a001c0018b067, 0x13c052012803200b002a00887069, 0x16c059010003c00c802800700060000906f, 0x6d00dc011013803c00d003200b002a00a001c00380060000e072, 0x3b00dc02b008401e00386078, 0x900230010003000a00106079, 0x1cc027006c0500138046010003c00c802c00a001c0018d080, 0xfe401b006403c007050bb, 0x7f01cc06700c002c009060c7, 0x7d01dc0640168044010860cf, 0x27c03b00cc02d024001a0048010003000a0010b0d0, 0x57013c07201a8062010860d4, 0x1b006400e003000b0028009070d5, 0x19c07601a006000d803400c0028008090d8, 0x5f0174013003400100a86109, 0x1f407301140660180056012804200c802a008800e0018d110, 0x2f00b200f803c00c802a00a07112, 0x9c01b01b0050013803c00c802c00a8028009001c0018d11d, 0x5f004c00d000402a00186124, 0x2c00ac00d803000b002a00907126, 0x1f407a01680440068014004000e0010912a, 0x2ca1006401500340010068612c, 0x1b004c012004400b002a00a002600889132, 0x1fc07d01c406c016004c012004400d80260018b13a, 0x17c013003400100a85145, 0x7f00c402f009c07401c803200a08153, 0x1ec07901f00540120040007001000289156, 0x11c06c00b002a00a002600887172, 0x41407f01f40730174059012407a016804601100420018d184, 0x1f403e00b801e0068018003871af, 0x7f01f405f0174057005407a016804a010803600d002800980200068018001921f3, 0xec027009407401c806200f001e00500100038b1f9, 0xcf00dc03100bc02102d80b00280820b, 0x13003400100a8420e, 0x7b017c013003400100a86226, 0x1f40660168044010803600980180018922f, 0x74019027809400785230, 0x5b014c076019806001586246, 0xec0370278094007801a00507251, 0x1fc06f018406a004800c0028727c, 0x5101240b002a00a4028008402008288, 0x9f021c07f01840b002900a0024082ac, 0x87017c05b0144047007801a004082c7, 0x3100bc09e027001e0070010003882ea, 0x7f01a405801180420068010002882f4, 0xae8c01b00643439, 0x19004400f007801c00686461, 0x1fc07d01940530170046007000e00189499, 0x27c06300fc02d0034007000c00102b00860200b4e3, 0x8f02600860060006000864e4, 0x5f0174059013402701e80560150048011803c00a001e007000e001904e5, 0x1fc05f00b0028009802400187528, 0xb301ec07301bc0be00f803a00b88531, 0x5301d80660170046007000e00188553, 0x1f407b01cc0180018555d, 0x15004c00f007801c00686566, 0x7d01cc071009c06401500480110028006000e0018c57a, 0x7d01e40ce03180bc02e00ae02988589, 0x17c03b01e8064017004400a8028009801e007001a006000e0018f594, 0x53014405c007000e001865b4, 0x7f019c05a011003a00e003600b002400700080000c5dc, 0x4f010404800c802c00a06676, 0x7f01b405f017404d007000e00188680, 0x17400f0034078018805a010801a0060968d, 0x7f01b004c012804800b002a00a086d2, 0x7f01dc06b0138048011066d5, 0x5d013c07a01a8062016804a00c002c00a8a6fb, 0xd000c0b802c803800c802c008887ce, 0x5d015c00f00040b8029803c00e003600b80260080c7d6, 0x530160046006000e001867ee, 0x5405a0128044010801a000877fa, 0x1101b8068019005a0110042006800e0010a81c, 0x1fc01101a8068016804c0120044010803c00d802a00a00260060f838, 0x1f4079003400302c803e00f003800c802c00a80280088d844, 0x17c057011404e007000e00187845, 0xb50164055013c04500e002e0090884f, 0x7f01dc05f017407a01a804400a80260088a853, 0x5f017404501600180018686c, 0x1f403d00ec01e00605881, 0x174057013c04a00c802a00887882, 0x7d017c05d00bc02301980620180050011002c00a80260018e890, 0x5f017404d00d002200806891, 0x8f00dc03100bc02102d80b002808892, 0xec02f008c07601c006000f801e00609893, 0x5301d807001b0066015804c00188894, 0x7f01f407b009c02c00a001800188897, 0x8700ec0270094082006800400088898, 0x5d015c04f00c802a0088689a, 0x4f00ec02f00b4054012003200a0889b, 0x4403c00a0026008001c0000789c, 0x174055013c04a00c002c00a8789d, 0x660168044010803c00d802600700180018a89f, 0x7f01b4013015804e011804000e003400c802a008801a0038e8a2, 0x7f01f407b00c802c00a0018001888a4, 0x1fc07d01bc06300d803000b078a6, 0x7b019c05f017402d00ac04400f803a007801a0038c8a8, 0x7d017c02b009c05c016804e00a001e007001a006000e0018e8a9, 0x7f01ac07400d0028008068ab, 0x7f01bc06b00d0028008068ad, 0xbc02b008c07601c006c00b078ae, 0x3d00940bc02c00a40280090020088af, 0xa101fc07b01840b000f803a00c088b0, 0x174059015c08a021801c006000a001898b1, 0x2840b4028809a025008200d0032008898b2, 0x1fc05a015804e0130048011804400c802c00a80220018d8b5, 0x60c184016038b8, 0x6501b006a015804c004800c002888b9, 0xf403702180800070006000078ba, 0x1f4075016004c011058bc, 0x1fc0650158046007000a001878be, 0x1fc076015804c011800c001878bf, 0x1740570278090007801c004078c2, 0x1ec06e019805801380460100026008098c6, 0x12c048011002e00a0024008078c7]
private def patchWords2_1 : List Nat := [0x2e407b01e401900540be00f803a00d098cb, 0x7f019c04c011000c001068cc, 0x1ec066018003c00d8026008078cd, 0x7f019c06a0068012004000c002888cf, 0x1ec073019803c00d8026008078d0, 0x7f01b40660168054010803c00d80260080a8d2, 0x5d015404400e002c009068d3, 0x1d40710194066007000e001878d4, 0x9100d403300c40b402c80a2020888d6, 0x9f01fc06b017404d00ec03300c402d007001a0048010003000a001108d7]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 14)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0xb4013013802800385003, 0x1f00242009, 0x6c04e00a03013, 0x1d006c2025, 0xb404e00a03066, 0x1b00482067, 0x17404d00980220080506a, 0x54013003c01e0068506f, 0x7401a005a015003a00d002800888070, 0x11c04e00b802800905080, 0x35006c04e00a04081, 0x5d016c208b, 0xb402a009801c002800600087092, 0x5c013803c00b802800986093, 0x2cc07b01cc06f014c04500e802e009090dd, 0x17404e00e803400a00220048010003000a0010b0fd, 0x1a405d00bc05800c802c00a802800980080018b11d, 0x2d013802800384131, 0x79017403a0068414c, 0x3100bc02701b006400d0028008001a0060010003800c0010e153, 0x1d005401e006800e0020616f, 0x7d01b405d00bc06a0198050011002c00a80260018c184, 0xb404e00a03191, 0xd402c00a0020003000a00207194, 0x21013803e00e803400b80280018819a, 0x6c01900d0028008051d8, 0xb4027007801a005051da, 0xb402100d001a005051f3, 0xd402d006c31fd, 0x7b01740550124035013802e00988202, 0x3300f8034007801a00506208, 0x3300bc09c022001c004800e0020820a, 0x6700d402f009c06c00a06237, 0x6c06c01a006400f002e00a0723b, 0x2f00b403400500020000623f, 0x12802c00a8028003000a00207248, 0x6b01b005c007000a00186249, 0x6700e801c00680180048010003000a0018a24b, 0x1bc059012407a01a805a012803a00c09254, 0x5d019803a006801800186270, 0x1b00d0022008001800086276, 0x5d016405400e803400a002200600080018a2a7, 0x174020007801c0068010003800a001892b2, 0x1b017004e002042bc, 0x8901e407701a401e006062d2, 0x17404501d806c016803a00d0022003092d9, 0x49003c05a015001a0008630e, 0x17403700bc03a00a8028007801a006000e0018b31e, 0x9c02500d002e007801400387320, 0x440100028009002200806327, 0x1a804c01280340088020007000c00289328, 0x13802e00a0026003800800187333, 0x1ec079006401502f80b200f803a00e003400c8b334, 0xae94019ae983336, 0x17404300240070014003028003c00a002600900220080d339, 0x1d405d016004400b00280090733e, 0x6d01342350, 0x11003c01e0068014003000a0020839d, 0x6301a804e012002e00a0012004000c0028a39e, 0x17404301d806c003053a0, 0x59015405c0070010002863a1, 0x1d8066018005c012803a00a801c00680120028b3a2, 0x1ac04b012033a3, 0x5d0124035003c009013803a00b80260068a3a4, 0x6b019805c013803a00b802a00a001c00480100028c3a5, 0x6c01a8066018804a011800c002883a6, 0x1ac05301980620138046010002e00a09435, 0x7b01b006a00f003600980200068012004000c0028c436, 0x4b011c03400c8028004000c00108437, 0x25c07d01dc073027801e00487438, 0x22c07d01dc07501cc071012c02b00840b602d00a000780120040f439, 0x4900d4019002405a013803c00b802600680100030c44c, 0x3d00b4092022801c004800c00288460, 0x7f407c00703472, 0x3f90174035003c03e00e801a0030847e, 0x90022801c0068010003000a00108494, 0x1f407001a801a004000c002874da, 0x1b006a019004c012804400a8026008894df, 0x7d01b406200e8034008864e5, 0x5b016404400a0024008064e7, 0x1340b802d8098025808c00f803800d894e8, 0x19c05d011003a00d002200687526, 0xf00f002800800080000652d, 0x8d01f407b00fc02f00b401e007001a0038a540, 0x6501b006a0170058013804a011804200d003200a0022008001000310546, 0x5fc07d00f402d019003600d001a0050954a, 0x1ac05d011406c013001a003800c0010954e, 0x10c0b802c803e00e00320088754f, 0x174045003c00d00e803000a801a00600120020b566, 0x3b004400f00f803c00d06571, 0x7d01b403b003c07600f803c00980200068a57d, 0x2b40b80290098023808402087581, 0x5d01e807801d8064016801a00600140010a583, 0x7d01d40b202a003c00d003200a08589, 0x7801b00640168044006801800400040008a58a, 0x17f0154045012802a00986598, 0x7d012403100bc05c013803a00d002800880200060010003800c0011059d, 0xad0034007000c0010098022008085a8, 0x1c406f00d0032008855e3, 0x1b405c013804600d0022008075e8, 0x1f407701d406f0068010002875ea, 0x7d01b006a013804600b80260068012004000c0028c623, 0x1ac04701b03628, 0x7d01ec0180030462a, 0x1f407b01b001800305670, 0x2f99004c00f007801a005000c00288673, 0x3c00d00d002200805679, 0x2500d0026008001c005000600008680, 0x1f4068018003400a00240080768a, 0x7d01bc06c01a804c012804400d002a00980220050c6a5, 0x5d00ec007013004200d002200680140008a6b3, 0xbe6401dbe6836b5, 0x6b01e007001b004c011066c8, 0x17406a018804a011804200e0024008896db, 0x5400f00f003000a801e006876dc, 0x28c07d01bc063002400300f002e00a096e9, 0x700140b802880380098024008886ea, 0x2f00ac02500d001e00506704, 0x1640550064015002405c00407705, 0xd4025005405a013804400f003000a801e0068b710]
private def patchWords3_1 : List Nat := [0xf003405a015004200686718, 0x3c05a015004a010801a00087719, 0x17406a013004a006800c00287721, 0x174059003c00b002401a0030773c, 0x6b0158054013804800b802800508753, 0x9400901e007601a80660168058014004400f003800a80260068f762, 0x5d011c07a015001a00506770, 0x11002405801380460038679f, 0x1d406701740590114043010406c01a804a0120b7a6, 0x2f9901bc061003c06a007801a005000c0028a7a8, 0x17405901e801a005057dd, 0x15001406a019802a009867de, 0x2403c00c002e00a8026007000e002897ea, 0xd4025002406a016804e012004400f003000b802a009801a0028f7ec, 0x7400f00783801, 0x164055005405c007801a004000c00289802, 0x35009400900f003000a801c00288805, 0x7d018003400a0026009002200808807, 0xf003000a0026008001c00007817, 0x29407d019400b001c00500f002a0098981a, 0x1f4063002c00102980a200f002a00980220080b827, 0x13405c00f00260080582a, 0x27c065018c06102900a20280782c, 0x27c065018c06100fc02d0034007000c00102b00a80290d833, 0xbc02d007400d00785844, 0xa901f4063002c009001c00100f002a00980220080c84e, 0x1f4063002c001029803c00b802a00980220080b852, 0x3100bc02701d006200e803400a00220080a85f, 0x2bb016404100ec07a00f001a0050886f, 0x1f006e013801c00385889, 0x54010003400a00220080688a, 0x4d00980220080488d, 0x1ec0670174045010c04101b006a01300480050b88e, 0x67013004400a80260088688f, 0x6b012c2895, 0x1e40710194063013804800d003200a00220080b896, 0x77018c04e01204899, 0x5fc04501a804a00d80340098020007001a00500120028d89e, 0x5fc067015c04c00a8026008878a0, 0x7701b8066018004e0098022008088a3, 0x17403a0068018003058a5, 0xb10054013004400900d003200a088a7, 0x55011404e007000e001868a8, 0x24008a007001a004000c002878b4, 0x27409b0240010003058b6, 0x4d01380340088020007000e001888b7, 0x29405d011400b001c00500f002a009898bb, 0x1f4063002c00102a80a600f002a00980220080b8bd, 0x2f00ac0250078014004068c1, 0xdc02f00a00200070012002878c3, 0x60407d014c0450104036006878c4, 0x7c0170050013803400c802200700100038a8c5, 0x15c05302780940078014004878c8, 0x1f406300240070014003028003c00a002600900220080d8ca]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 14)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x12804400a8026008802000287007, 0x13802800303009, 0x1cc06700c002c0090505e, 0x5d0408205f, 0x4b01042060, 0x4d01042062, 0x49010c2068, 0x4d010c206b, 0x4701142071, 0x4b01142074, 0x49011c207a, 0x4d011c207c, 0x4b01242082, 0x6b01842094, 0x6d01842095, 0x69018c2099, 0x6d018c209b, 0x670194209f, 0x6b019420a0, 0x69019c20a4, 0x6d019c20a5, 0x6b01a420a9, 0xf01b006a013803600a8028007880c7, 0x35003c05c010003600c0020007801a0000a0dd, 0x19004c00d000440f1, 0xbc06c01a804e00d802a00a000a000090f4, 0x1cc045019804e007000e001870fd, 0x174013003400100a85109, 0x4c00d000403a00a8510a, 0x7d01ec05101980620160044010804000c002c0090c10c, 0x1f405d00e803600d001a00507110, 0x12405c00f002a00985113, 0x35004400f00f803200b001a00308122, 0x7300bc06c01a80620128046010802c00a8a123, 0x4c00d000402a00185124, 0x17004800f803a00d802a00a001e007001a006000e0018d129, 0x2ca10084015003c00501b006a00f803200b001a0030c12d, 0x1bc04500cc06c01a0046010802c00a80280090b12e, 0x5d00ec03301b0064011804200b00200030a12f, 0x7c01a804e00d802e00a001e00508134, 0x49019806201004137, 0x25017004e00d802e00a001e00508139, 0x12c04e00b80280090513a, 0x1b006400e002c00a002400680100028913b, 0x4e00a00200030413e, 0xdc03e00b801a0038513f, 0x11402a009800a00185140, 0xf403e00d001a00505143, 0x13003400100a84145, 0x57014c01a004000e00106146, 0x1a404d01283153, 0x12401301e807001b0064015801a00600100030b157, 0x1900240b202b003800c802c00a08158, 0x1d003401e006800a00006183, 0x17404d005000200005188, 0xbc06c01a804e00d803200a80280070014004800e0020d191, 0x53011401900240ac00e003200b00280090a194, 0x9c02500d801e00505195, 0x1ec06d012c02101200260088719a, 0x1b405301e805c015803a00900220068919e, 0x2f01b006a013803600a802800780060000a19f, 0x32407b01c406902f80ba02c071a3, 0x3e00c002c0068010003061a8, 0x37008c05c013804800a061ab, 0x5d003c07801b806a019804e011804000c802a00a0c1ae, 0xf50064015003c00701e006e019881b0, 0x3500940c803000540120044010081b4, 0xd4025002403000a801c002871f0, 0x10406c01a802c00a851f2, 0xc100fc03900bc02102f80b802b881f4, 0xcc02f00d8010000051f6, 0x7701cc04d02e00b600f803800d803200b0a1f7, 0x1100240460108040000061fa, 0x4c011002405c013804600707200, 0x1cc07a01a805a013801a004000e00289202, 0x77019404901704203, 0x4b00a002400804204, 0x3700c402f00840b602c00ae0280820b, 0x1a402a009800a0018520c, 0x38404300f403b00ac0230084019000407a01a8062007801c0068f211, 0x710144076014804e012004600e003600b80260038c214, 0x1cc02f009c06c01a8068012803600d002c00a00140040d216, 0x73012403100bc00101b006a0138046010803600a80280040e21c, 0x3d00ba02d80b402a009a02580940220921e, 0x6400b01d006801805224, 0x1ec013003400100a85226, 0x1bc06100bc021007801a00387231, 0x1d406d017004e01185234, 0x49005400501704235, 0x2b406f01b40b800f803800b87236, 0x1f4065013c076018002a00287239, 0x27c08101043240, 0x83015c051010c01e00406243, 0x27c083010c3245, 0x2c00a8028003000a00206248, 0x27c0850114324a, 0x27c087011c3250, 0x27c08901243256, 0x27c08b012c325b, 0x23405b015404d007801a0050725d, 0x27c08d01343260, 0x2fc0a101043275, 0x2fc0a3010c327b, 0x6f018406a004800c0028627c, 0x2fc0a501143281, 0x2fc0a7011c3287, 0x1f40740180056015004201007288, 0x2e406d0164049011401d006402c00a00240078b28b, 0x17404500d80260018528c, 0x2fc0a90124328d, 0x2fc0ab012c3292, 0x6700e002c00a0024006801000288294, 0x2fc0ad01343297, 0x3fc0e3010c32ab, 0x27c08701840b002900a0024072ac, 0x2407a01c006c0190062006800c001092ad, 0xbb01f407b01a40b200f003200a082b0, 0x15002c07a01b8064006862b3, 0x3300940ec03a007201b0068019082b4, 0x5d006400d008001e0068010003800a0018a2b6]
private def patchWords4_1 : List Nat := [0x53004c07a01d806e01980640170046007001a0038c2bb, 0x27c081018432c6, 0x21c05b0144047007801a004072c7, 0x27c083018c32ca, 0x27c085019432cd, 0x27c087019c32d0, 0xc402f01b006a013804a0120046010803600c802a00a00100038f2d3, 0x27c08901a432d5, 0x8f00d402f00840820050002000082d6, 0x27c08b01ac32da, 0x2f005406c01a804e011804400d803200a80280040c2db, 0x7d013804600c80280070018005000e0018a2dc, 0x27c08d01b432de, 0x2fc0a1018432f1, 0x2fc0a3018c32f6, 0x2fc0a5019432f9, 0x2fc0a7019c32fd, 0x2fc0a901a43302, 0x2fc0ab01ac3307, 0x2fc0ad01b4330b, 0x2b404f01340b800f803800b87315, 0x6d012402b01380280080631c, 0x3f7017004a00f002a00286321, 0x19c06800b002800905324, 0x37c0c7019c3325, 0x37c0c901a4332a, 0x37c0cd01b43331, 0x4c00f01d8074018001e00687334, 0x6b01200440100439f, 0x4b00d405c0120028008063a3, 0x3f00f403400b001a003063a4, 0x4d00fc05c00b002a00a000c002883fc, 0x19005400901f006a0128645c, 0x7d01940530170046007000e00188499, 0x6b012004400d002c00a0020007000e0018a4d0, 0x440090160046010854d1, 0x1ec06d00ac025024001c0068010003000a0010b4dd, 0x3f00dc07a019803a00a8028007001a006000e0018c4e0, 0x6d01e805a0118044010864e9, 0x19005407001b006a003064ee, 0xfdc07c00f034ef, 0x1f405d01a0048010803800b002800680140008b4f4, 0xf403501f004800b0028008074f8, 0x7c01a804a00b0028009064fe, 0x5400501f006a012854ff, 0xb0028009802400185528, 0x17405701e806201285546, 0x1ec07901800480100554d, 0x1f006a012801c00285550, 0x7200d003200b002a00a0022007000e0018a552, 0x6701a0064018004801106554, 0x10c0ba02d003e00e80340088756f, 0x6d015c05302e003e00e003600c802e00b0a573, 0x15003c052013004a007801a00308579, 0x1f406d00940220080557b, 0x17004600d0028008001c003800a0018957c, 0x1f406c01a004800f002c00a0024008000c0018b57d, 0x7201a803200b002a0088657e, 0x6901242582, 0xad01bc06d015c053006403e00e003600d003200b8c584, 0xdc025008c00100f85585, 0x67013004801104588, 0x1f4077017407a01d0064010801a0050958b, 0x1dc065007000a0018558c, 0x3b01e8064017004400a8028009801e007001a006000e0018e594, 0x1500140e803800b402a00a40280859c, 0xf400901e806a017005a012801e0068959d, 0x4900e0036009802200680100028859e, 0x1ec06d024001e0068010003000a001095a0, 0x29c055011c0b200f803400c875a4, 0x1b405b00f403b00cc04e011802e008095a5, 0x18101e805a006845b2, 0x4b01b0068019004e012003200a085b6, 0x15003c01e006800c000065b7, 0x9407601d00660180036008075b8, 0x19c05a011003a00e003600b002400700080000b5dc, 0x1e40710278096023001e0060010003095e6, 0x2b407b01bc06d00f803a00b875e8, 0x7d01940ba02b80a800f003a00b80280090a5e9, 0xab003c00b002400500b8028009085f2, 0x4b00f402502b00a802900920230088007801c004800c0028e5f9, 0x9901f407901c4080007001000008603, 0x3900d403c007001000286608, 0x11405c007000a00185629, 0x7d017403800b001a006001400308663, 0x7f400f01f03667, 0x5c012003c00a8028008001c0028866d, 0x1f405b01e8076019805c012004600e803200a8022007000e0018f67d, 0xf01d8074018001e006800c0000867f, 0x63017404500d84683, 0x68019004c0120044010002c00a08684, 0x15c058013003800c802c00907689, 0x19404b00c402f026801e0068010003800a0010b68b, 0x16c04900e0036009856a2, 0x7d01e407301c4068017005601380480118042010003c00a8026008906a9, 0x5b00fc03b008400f017005400d803400b0028006800c0028e6ae, 0x10301f406d0150042007000e001886af, 0x1b004c012804800b002a00a076d2, 0x2f00e803200c002c00a8024007001a005000e00280080018e6d4, 0x1dc06b0138048011056d5, 0x174059014c0510114043010476d9, 0x1f407901cc0710194063018476da, 0x5d01f026dd, 0x40807c017036de, 0x1ec067017404400e8034008876df, 0x3f05f826eb, 0x3f07f026fc, 0x3f0ae82701, 0x3f0de02706, 0x1f15c8270a, 0x29407301940b802780980248771a, 0x5d012407601d004e00e002e009001a00500100028c741, 0x4400901e006601885744, 0xfc03500ac07a013804800f002800289756, 0x7400f01703757, 0x3f00ac06c0190046010802c00a0875a, 0xfc06c01a8064017004a011804200f002a00a0b75b, 0x1cc068019004e01200440100775c, 0x69017404d01e84773, 0x6b00fc06c017004600f002a00a08774]
private def patchWords4_2 : List Nat := [0x7401c803400c80280088677a, 0x1f406d00d00220080577f, 0x4901a806601884798, 0x10301f405d011403a00a801a00288799, 0x57012407a0190062011067cc, 0x1f407b01cc04b00fc02900e002c00a897cd, 0x12405c007000a001857d5, 0x490028006000847d9, 0x4700b0028009047e1, 0x690028006000847e5, 0xa80280090020002857e6, 0x1ec03f00e802a00a001e007001a0060014004000e0010d7eb, 0x1f406d0068014000857ef, 0x6b01b0048011047f0, 0x6b00a0024008047f1, 0x6500d8026007000a001867f4, 0x7c0170036009801c003800a001887f6, 0x2ac057012c0b000f803600c077fb, 0x28407b01840b000f803a00c077fd, 0x27c04d01240b202b00a8024877fe, 0x2ac057012c0b400f803600d07800, 0x28c07d01c406300f803c00c07803, 0x1ac07400d002800805804, 0x18101f404900fc03b01a805800a002400680100028c808, 0x19002c06c015004000b002800308809, 0x7d01e40710194063016c02101b006a017004e011804000f002a00a001e0039280a, 0x1b004a011002a00980220028780b, 0x1101a8068016804c0120044010803c00d802a00a00260060e80f, 0x7a01b005c012003a00a801c006800a0018a811, 0x1a406a012804601085814, 0x3b009c07201b002a00a06816, 0x48011002c00a002400806819, 0x1ac064012004400980220080781e, 0x5d01d804800d802600880200018881f, 0x40c07a00a0024008001a00287824, 0x1b006a012804200b0028009000a00189825, 0x71017405101e006801380480110042005000e0020c828, 0x181016804e00b801a00386829, 0x2a407b01c406900f803a00c07832, 0x1e406900bc07a01a803a00a87834, 0x1f4079016c047023801e007001a006000e0018b835, 0xf403b017001e0060583a, 0x19c04301103840, 0x57011404e007000e00186845, 0x13c04300d803000b05847, 0x4900e802a00880180018684a, 0x3701c806c0168044010803a00b002a0088a84b, 0x6700dc07201b005a011003a00b002a0088a84c, 0x6f01ac07601580540100684d, 0x77017407a01a804400a802600888853, 0x5b012401800184858, 0x1bc06b00d002800805859, 0x7d01bc06300d803000b0685c, 0x5b011c07c01c80680170685d, 0x1a407a00e802a00885861, 0x11405c00f002a00985867, 0x1f405d00bc02301980620180050011002c00a80260018d86a, 0x17404501600180018586c, 0x6a019804c0128046010802c00a88872, 0x1a804c012804200b002a00887874, 0x11406a019802a00985877, 0x8301f40770144043007801c0040887c, 0x7b01a401800184880, 0x1f407b00c802c00a001800187884, 0x1f407b009c02c00a001800187888, 0x17404d00d002200805891, 0x650158046007000a00186897, 0x76015804c011800c001868a1, 0x19c04c011000c001058a2, 0x19c06a0068012004000c002878a4, 0x1b40660168054010803c00d8026008098a6, 0x27c06b017404d00ec03300c402d007001a0048010003000a0010f8a9, 0x25408d01b4092007801c004878ab, 0x35009405c013802e00a068b5, 0x65012407c017048be, 0x12407c019805c010058bf, 0x1340b802c803e00e003200b078c6, 0x1240bc02b803e00f002e00a078c9]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 14)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x17004e00a002000505004, 0x1b00042006, 0x5c01380200050400c, 0x1ec05d0164057012c03500bc011000c06c019806200b002a009802000391015, 0x27c05d015c00d001c00300040ec023008201d8066010003c00d802600811016, 0x1b001c2019, 0x35004404e00b8020006801400388080, 0xd4031004404e008001400387081, 0x198060013804800180020000709a, 0x3500c4038006000e001860dd, 0x35004404e00a00200068014003880ef, 0x1f407b00ec02900b050f0, 0x28409f00bc02303b00b802a00a6028809802280880218d0f2, 0x1b4014003030fa, 0x6d00fc02901a84105, 0x7b01640350044068013802000680140038a11f, 0x4701b005c00b002a007000800008120, 0x3501a80660188044010804000a80220080a13e, 0x2e409f01b406b015c0510114043010403d00ec02b008401900240ba02c00aa0280094022008201d17147, 0x27c09d01ec07101a405d012c03500bc025008c0110034005000c001026808c0218084013003c00e80300081914d, 0x6d00dc06a012802c00a00100030814f, 0x5c013803c008001a00506154, 0x60005000e00304157, 0xac02500503163, 0x2a005000e00304168, 0x19404b005000e00305180, 0x5d004404e00f002e00a8028009801a0038a183, 0x74011003401a00505185, 0x7b017401101a0064018003600c002c009802000680140048e191, 0x6d015c00f000406a012801a00308201, 0xb402b004403e00d801a00507214, 0x7100dc025008c06c01a804e00b002a0038a21a, 0xc402f01b004e011804200d803200a80280040b21c, 0x7b01ac05d00bc01100c002c00a8028009802000680140048e21e, 0xfdc06d00d4011013804800e803600680140038b229, 0x2d005000e00304230, 0x1f407b01cc068015004e012004401009233, 0x7100ec03500bc02701e006c016004e00a0a237, 0x4404e00e803000b002a00a0024008001a0050b23d, 0x61012403d00d406a017004e00a80280050a24d, 0x1dc03f00a406a019802a00887255, 0xf402d017001a0050525d, 0x6b00fc02b0090427f, 0x6d01ac057006407a00e002e00b0028009001a003800c0028e28b, 0x6d016404900a4064011002c009082a9, 0xe100ec02b00840ba02a809a022882aa, 0xe402b00d8014000052ab, 0x7301bc010000042d3, 0x9b01f407b01a403300bc01c004800e0020a2d4, 0x1dc05d013406c00e002c009001a005092d9, 0x7301b805a0138046006800e001882db, 0x6f019804400f002a0098022008001a004000c0028c2ea, 0x16c05700d4031027801e0068014004092f2, 0x12403f01b0064017002c00a072f4, 0x1d003400100784301, 0x6d00fc02d00984303, 0x407c013804600a001400407308, 0x4d00b4022006801400386309, 0x1f401900040680170054013804800a00140040b311, 0x3f01b006800b002a009000c00288321, 0x12c02101b0068019005c013804800a001e0050b326, 0x4b00d405c013802e00a0632b, 0x1f4011013804600f003200b802800700140038b32d, 0xf405c00d001a00505332, 0x7b01c405d004406a012802c00a802600680140048c333, 0xd4025017004a01185337, 0xed016404b0034007000c07801a80660188a33c, 0x23c03700c402f00840100000734a, 0x90020001c004000400006375, 0x14403b00dc00d023808001d003800d0022007801c0068014004000400011387, 0x4400f001c01a005000c0028739d, 0x55014409e026801e00680140040839e, 0x17004e012003e00d0028005073a5, 0x4f010403500cc02b01e806e017004400f002200680140038e3b1, 0x1d404900fc06c017002c00a073d6, 0x53013c04000d8030008063f1, 0x3701f006a017004a00b002a00a083fa, 0x8101d4071016404100ec037007801a00600140040c435, 0x19c05c013003c00a802600887440, 0x15405100c4023020001c005001000100020000b44c, 0x19002c068018004801006491, 0xf0034007017003c00c002800808494, 0x57013c03200b002a008864a7, 0x2f409d0174059015c0a6021874c9, 0xd001c003000408c0218082020084ca, 0x1101b00680168054012002c00a001a0050a4cb, 0x7501b406600f0026008064cc, 0x810164055011404100ec037008c01e006801800500040008e4cf, 0x29005000e003044d4, 0x3e00d0014004844dc, 0x6b01200440098022008064de, 0x194026005000e003054e0, 0x57014c0f803b00b802d80ac01e007201b0a4e4, 0x14c04f0130010003054ea, 0x6d00a406a00d802c00a801c00680100030a4eb, 0xad01740570034007000403c00d80260080a4f5, 0x9f01b404100fc0270034007000c0010208a4f8, 0x1b006a017003c00b002a00a0026008094fd, 0x11003c00d0170048011804000788500, 0x40c069016405701d806600e00360098950c, 0x6700fc05c013002c00a06531, 0x11013804800f803800b802800388537, 0x1f403d018805c016804e012003800a00180008b54b, 0x7b01e40480100454d, 0x7d00b4015001c07a016803c00b80200038a54e, 0x7d010403d00d406c01a805c013804a01200280050c562, 0x3500bc06c01a804c01286565, 0x1f4071018c049016004e00e803600680180038b568, 0xf403500bc03e00680140040756c, 0x9f027408d01ec061017404b00cc025004400d001c005026808800f003600c002c00a8026008001a00500120021a575, 0x27c061012403d00d401c005000800009577, 0x1900340010170052012803e0070857f, 0x1b006405c0138458d, 0xfe4029006c03c0070558e, 0x6d00980220080458f, 0x18c06100a4076005000c00287590, 0x7b01dc01901a805c012804800708591, 0x9001c0050280088021008000f003600980220080c594, 0x7d016404100f403700d406c00e802a0068a597, 0xa10184019003c00100f803800b88599]
private def patchWords5_1 : List Nat := [0x19002c05401200400050659b, 0x7d01d404c012004400e0026008885a1, 0x7d01ec06600e0036009865a5, 0x1e40be02b803e00f003800b875a6, 0x1ac03b00e407400d055a9, 0x7b01cc06600d8026008065aa, 0x14405c012803c00a80260070012002095ad, 0x7c15ae, 0x5d004407a01a8068018804a00b002a00a001a0050c5af, 0x19003c00b001f098ae9001c006885b0, 0x74011002435b1, 0x5d013c07601b004c011802a00980220030a5d5, 0x1bc05901e807401a805c014801c006801400480100028d5d6, 0x13c074018005c010001c0050010000095d8, 0x1c404900bc06c01a806200b002a00500120020b5ec, 0x1c406701a003000b00240050012002095f4, 0x1f406501e0018001855f5, 0xfc02b01a00640180020005075f6, 0x13402101e806a018805800a802600889636, 0xac02900d801e00605659, 0x6c0140030365b, 0x3d00d405c00d801e0060666f, 0xa402703000a802980a0022008602009675, 0x8700d4033009c08800500120020867b, 0x1101e806a013803600c002c00a8028009802000680140038e67f, 0xa701dc06b004400d001c03600c002c00a8a687, 0x7d01dc00d002c00102c003c00d803000b002a0080c688, 0x7d01dc07300e4035027801e00600140048a697, 0x19c04b01803698, 0x10501f406901b006a016004c011003600c002c00a8c69d, 0x3d00d4088020001c00500080000869f, 0x1b406b00d407c00d802c0068018003096a4, 0x3500bc09e026801e0068014003886a7, 0xc4025008c03e0068014003876aa, 0x590124029013004600b002a009886ab, 0xa4011017004e0130046011003800b002a0098024007800e0020f6b6, 0x7d00bc01101e0066017003c008801c006000e0018c6b8, 0x3d00d405c0060012003866d0, 0xa402700e801a004056d4, 0xb4023003836d7, 0x6d016c05301f046db, 0xcc02100f801a003856e7, 0x1b406b015c035006407c00b0028006800e0030b6e8, 0xec02f004407a01a804e00f003000b002a00a0026008001a0050012003916f3, 0x7c01a004e00700120038008000086ff, 0x1c07a016004c00f002e0098018003800c0010b704, 0x7101a40650174057003400b001c005000408c022008400f003600c002c00a80260081470a, 0x15c04b02c00ac00f803600c002c00a8971b, 0x1f405d016402d01e806c016804c00980200068010003800c0010f71f, 0x17405900ec02900b001a0050772f, 0xb403600d001400005730, 0x61017405701e8074013804a0068014004800e0020c731, 0xa407801a8066018802600887732, 0xa407601b006a00b000c00287733, 0x6301200400070014003000800008734, 0x4f012c01400004735, 0x6d00b401b00384736, 0x6900dc02901e84737, 0x2d00a401b016804a01080140038874f, 0x18c049006c06c012803a00a80220030975d, 0x630124023006c06c00306769, 0x4300b401301e806c01a8066018804c00e8034007001400380060001077b, 0x3700bc052013004a00b0677d, 0x4d00ec01b01b0068011804200a00220030a78a, 0xb402b006c011002402e0088778e, 0xec02d006c3791, 0x5b004400901180420000679b, 0xdc02501700520128579f, 0x7d01b406900a406a00d802c009801a004000c0028c7a0, 0x15c04f01c806a018857a8, 0x1bc06d004c00502e003e00e003200b802c0090b7b4, 0x1ac06600d802e009800e001877b8, 0xaf028c07301bc0a8024808c022087be, 0x7901ac0b202b003800c802c00a887c1, 0x51010c0ba02a803a00c002a008887c2, 0x2b00840aa02980a20280086020887c3, 0x12401101a002c00a0014003077c4, 0x1f00660180046010057c5, 0x4d00fc029012847c6, 0x15c04a010803a00c802a008877c7, 0x7d01e405a015001a005067c8, 0x2fc065013404900b0028009077c9, 0x7301c4065006400902b003800c803000b00280090c7ca, 0x18c702b405d014404f0134049006400900f003000b8028008001c006907cb, 0xbd01f407b0194051013c03a00c002e0090a7d3, 0x1f407b0174057013c09e007001a004000e0028b7da, 0x184037009402301e806c00e802c00a801a0038b7df, 0x4d006400b01200400070014002087e3, 0x4f00bc05c0120044010003e00f003000900120020c805, 0x1bc061013405c013804600e8026008801a0038b80e, 0x7701e806a017003a00a802200688810, 0xa7013c04d0024007001402e00b00280090a827, 0xaf014c04f013400b0024092023008a0220a829, 0x7d01e40ae029803c00e002e0098882f]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 14)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x301000, 0x10501f4059015c07a016805401088005, 0x13402901e801800185009, 0x2aa7005400b006000e0018600d, 0x3100a405c011803a007001a005000e0018a00f, 0xf405c0068018005001200387011, 0x134029017001800185018, 0x13402901a00180018501d, 0x19c05d016408e006000e00187022, 0x134029003c06800605024, 0x29009c01a0040406f, 0xec03700ac02100385078, 0x7a017003c00e802a007001a00288079, 0xbc03e00d8014004050c3, 0x3c06c01a804e00d802a00a070c7, 0x8405c013004a00f803000a801c006800e0018b0d0, 0x1f404d00fc02f00a4068015003800c802c0060b0e7, 0x2cc07b0184057014c05100f803a00d80300080b0fa, 0x198064018805401480460110042008890ff, 0x5d00bc09c022008001c806a00a801c003800a0020c109, 0x15c07a00f003a00c802800687112, 0x57013c03a00c802a0088611e, 0x55012c02f003c06c01a005c0138046010003a00a801a0050e122, 0x5c012003e00e803600a8028007001a006000e0018c129, 0x1340560150048011003600b00280080912d, 0x77017403a0068412f, 0x1f006a013803600b802800507134, 0x9405c013803600b802800507139, 0x3e00f002e00384142, 0x9900f403900a408e007000e00208147, 0x12d20278214f, 0x15002c05a013804400686150, 0x3500b402b006000e00106152, 0x9e025809000404155, 0x1dc073005400b00685156, 0x50012801c006801000286157, 0x8500f402b0094086007000a00188158, 0x9e02580940050415c, 0x2c9e00702161, 0x7901cc0710194061017405701288168, 0x3b00840ba02d00a202800940208816c, 0x7d01e4073019c053013c04d002c009001c092023008a022003c00e002e0099216d, 0x19c09802580180018516f, 0x3300b407a01d0034006801400008178, 0x2aa200602179, 0x22403f00ec03100a401a0040717e, 0x6501f004a01184180, 0x9e026009600604192, 0x27009403600504195, 0x278098023801800385197, 0x6d01a005c01500480100619a, 0xbc06c01a804e00d802a00a00060000919f, 0x2ba0004821a7, 0x4d0044009000041a8, 0x27809c024801c004851ad, 0x7d00f802e0068018003861af, 0x2780940248014004851b0, 0x13403b00a4068006051c3, 0x7d01d409e02580920070014004881c6, 0x6b019805c013804800d8026007000a0018a1cb, 0x7201b003200b002a00a061d7, 0x2d009c01a005041da, 0x59012405a00e803000a861db, 0xd403102580800050010000071f0, 0x1f407901cc063012c02f000c07a01d8068015004000e801a0050f1f7, 0x3b009c02501d0072018803c00500100038a1f9, 0x1f4065016c05900dc03500bc029008400701d805c015003c00c801800391200, 0xcc03e00d001a00505208, 0xe1010c03d00ec02b008c021006400101e806a018801c0068e211, 0xb301cc06501840a202100820200821b, 0x1ac03400a0020006000e00107223, 0x6b015c06c0170048007001200288225, 0x2cc09f021c07301c4061025809002009226, 0xe402b01b0064015004000b002800509230, 0x6f018402f008401a00386231, 0x4d00ec02d00384239, 0x16404b000c0b200e003200b002a00889241, 0x20c057014404300405243, 0x278098024801800485248, 0x16c059027808e006801800387249, 0x670054005017003e00e803600d0028007001a006000e0018e24b, 0x3b00dc09e025001a00506251, 0x27809a023801a00385257, 0x1f003c0070327c, 0xf8030007001a00405282, 0x5d008001c0068010003800a001882b2, 0x17401900340200068010003800a001892b6, 0x87016c051011c01a004062c7, 0x27809a025001a005052d1, 0x22407901dc069006052d2, 0x2d00a402100f0036007001a004082dd, 0x3d00b407a01d0062008862e5, 0x6d00ec02d003842ea, 0x5b015c03500c409e0068014004082f2, 0x7400d00043301, 0x5d00dc02f00e802a00a001a006000e0018a31e, 0x27009403400b801400386320, 0x6b013c04700c802c00a06321, 0x4b008406c01a0064017004e01200280050a326, 0x27809c023801c00385328, 0x13003c07601d006000686334, 0x1ac04f012004400c802c00a07351, 0x1d805c00f003600a8026008802000189352, 0x2ba10074235a, 0x3100a402600600060008635e, 0xae86ba200703364, 0xf803800b801800385366, 0xf803a00b801a00385367, 0xf803c00b801c00385368, 0x3e00d803000404369, 0xf803a00c001a0040536a, 0xf803c00c001c0040536b, 0xf803400c80140048536c, 0xf803800c80180048536d, 0xf803c00c801c0048536e, 0x3e00d80340050436f, 0xf803a00d001a00505370, 0x3e00e003600604371, 0x13c04900dc0110198062013004a011803c00b0028007000e0018f37f, 0x5100ec037003408e020007400e0034008801c0068014004000400010387]
private def patchWords6_1 : List Nat := [0xac02900603391, 0x1f4066018005601180420100739d, 0x154051027809a00680140040739e, 0x1f407901c4054012003400a073a0, 0x2e9a000823a6, 0x2d9c001023bf, 0x18c602f823d0, 0xe40290068010002853d1, 0x27809c024001c004053d2, 0x2f98004023f5, 0x4f01f007201c006a012863fb, 0x1b006a01a0066019004c012802a009893fc, 0x2ca9004c23fe, 0x3096000023ff, 0x3f600f82400, 0x47400f82401, 0xc402f027809a006801000387402, 0x3100f803a006801400386403, 0xec03700ac03e00385404, 0xf403b009403e00505405, 0x2d008401a00384406, 0x7400d00603407, 0x5b015c09e025001a00506408, 0x20407501c4059010403b00dc01a00600140040b435, 0xf803a007001a005001000387436, 0xc402701d00680150048007001a00409437, 0x7d01e405b011c08e007001a006000e0018a438, 0x7b019c05d016408e007001a006000e0018a439, 0x71018c059012c06e019804600f803800d802600680140040e457, 0x64011003c01c00685461, 0x8701ec067023801a00386465, 0x8701ec06700d402f006801400388479, 0x20c07d01dc051010c01c0040747e, 0x7d019405b016408e007001a006000e0010a492, 0x2040590154045010403b00dc023006801800500040008d4cf, 0x7401c806c01a005201200340088020007000e0018c4d4, 0x4900c402900d80260068010002884e0, 0x1340340088020007000e001874e7, 0x4400f003405c012004601007500, 0xa4027007001a00405532, 0x15c04f00d0032008801c006801000289533, 0x51013c03d00c402d00f801a00388535, 0x23407d01ec03f00bc02d007001a00389540, 0x13003400700f803a007001a00388547, 0x19c05701c806c01a004c0120754e, 0x7b00fc03a00a8028007001a0060014004000e0010c55f, 0x2900e0026006000600086564, 0x3d00ec05c0060457c, 0x7d00f403b0060457d, 0x1f4011002407a0198062006801400089590, 0x2f008407201b006a00a801a00388592, 0x350094015016804e011003c00c002a0068a59c, 0x3d002407a01a805c016804a0068859d, 0x1d003c25a2, 0x57014c09e0250014004865a7, 0xd402f027809a0068014003875ae, 0x5d015c09e024001c004065b1, 0x2f00b401d003445b7, 0x1f407901c4065018c05b008406c01a805c0138046010003c00a8028003915c5, 0x1bc06b004c00f006855c7, 0xf40350170036006055f2, 0x1f407701cc03900d409e0060014004895f9, 0x29004405c013804c011804400e002c00a8026009000e0020e602, 0x54011017004e011801a0038760c, 0x4900b405c00a801a0050660d, 0x6f01ac01400004663, 0x12403d00d4029017003a006801800089667]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 14)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xac05c013803c00a002600507004, 0x4d00a40680060401d, 0x7d00a407a01a005c0138048011003a00c002c00680180038e024, 0x7d01980620180042010003600c002c0080a07b, 0x7025003200a0018004860be, 0x17403300ac007013802c00a0018003890c1, 0x70250012000840c9, 0x3700cc05a013801a003860ca, 0x7b017402d00ac007000c03200a00180048a0cb, 0x7d00a402301a005c013803a00b001a0060a0d0, 0x14c045002c00500040ec0288092023008a02100820200d0d1, 0x1f400f01a005c013804c00f803a00d803000b002a00680180050f0d3, 0x7025003c00b00280080018004880e0, 0x27c09b024c007000c00100f003200a00180048b0e6, 0x5300fc07201b005c00f003200b002800700140038c0e7, 0x9e007001a00600140048010003880e9, 0x264095027801c004050ea, 0x27c05d00ac007000c001024807a013803200a00180048d0eb, 0x6100fc02701a005c010003c00a001400480100000c0ed, 0xa7004400700d803000b002a009080ee, 0x5d001c07a01b004e00d802c00a8028009802000600100038e0f3, 0x7b011c03d01b005a00b002a00a080f4, 0x1cc031008407a01b0064014004c012004400b002a00a00260068018003910f5, 0x9f0174057001c003000407a01c803200b002a00a00180048e0f6, 0x1f406500dc02f00a407a01d006a01a005c013804c01200440060014004110f7, 0x2d40a500f002a00985103, 0x7701a40b40280096025008802008107, 0xb302c407d01e403c00e002e0098810d, 0x1f407701a803a00a80220068710f, 0x14c03f00ac007017003c00c802c00a001c00600100038d118, 0x60403900c400701e80740160711a, 0x7d00a400101a005c013803a00b001a0060a125, 0x5d013c02b001c07a00c802c00a00180048a131, 0x174007025002c00a001800487138, 0x7d001c04e00f803600a002000600120038a13d, 0x2c4075019c05d014404f0124045001c00500040a6025008e0230088021808401b006400f002a00a002600819144, 0x18c04700b4007000405400387145, 0x7d01c4065018c05b004400f01200400060a14e, 0xfc02f00b4007015003c00387154, 0xcc02700e801000105155, 0x6300a400b017003c00b802a00500100000a178, 0xcc05c010003c00a001400400040000917e, 0x27c05d00fc039001c00301b004a0120044010803c00b002a00a0026008001c00413183, 0x67017404f01d807201b003600c002c00a80140048c18a, 0xb1027c0710164057014c04b00cc025002c007001400300040cc02b00a40210082020007801d807201b006a0198062012002c00a1e18b, 0x5d015404b011c06c00d802c00a0818d, 0x1e406901680500138048010802e00a0919b, 0x174047001c07a01b003600b002a00a0919e, 0x17404b011c06c013803600d002c00a0919f, 0x5d00cc011001c07a013803c00b002a00a00120038c1a3, 0x1a8066018004600a8026008071b4, 0x7d01c4065018c05b004400f00f003000a80260068c1b7, 0x33008409402200140048008000081b8, 0x20403f00e40330084018004871b9, 0x7d00fc03100bc0290130048011003a00c802c00a80220068014004901c2, 0x1f400701a005c013804c00f803a00d803000b002a00680180050f1c3, 0x13404b01d807401a005400e802e009802200680140038d1c6, 0x13402d0068014003851d1, 0x27c09b024c05d001c0010208012000891dc, 0xa101cc061002c00100c802c00a881df, 0x7101e0058014804e0060012003881f4, 0x9300ec03300c408a0068010002881f7, 0x63002c05c013003c00b802a00500100000a200, 0xa501f4063002c007001403c00a80260088a201, 0x9f01f407b017403f001c0030004056013803200a00180040e20b, 0x27c0330084007025006c017003c00d802c00a00260048d20d, 0xbc02d000403e00505210, 0x28c07701cc071002400300d803200c002c00a0b213, 0x18c023013804800b85214, 0x9f01f404f012c03300940210024007000c07a01c806c018805c0130048011002c00a14220, 0x7d01ec073014406e01a004e012004401000180038c229, 0x9f024c05d00ac007000c00101e804e00c802c00a00180048e22e, 0x1ec066012804600f003600a80260080923a, 0xaf014404f013404b00c002c00a88249, 0xb9016c059014404b00e803000a88252, 0x89015c04900e402900606253, 0x2c00a40268090023008402007259, 0xb101cc071018c0b802600920208825a, 0x84007017003e00e80180038725e, 0xc4029003c07801d806e0198026008801a0060b25f, 0x3d00cc00700600120038626c, 0x1dc07501cc06b019c051013c04100bc0230044007000c001023808a02180820200052012803600c002c00a99275, 0x1ec05d013c033001c00301b003c00d802c00a002000600120040f279, 0x7b019c05d013c07601b003600c002c00a80140048c280, 0x610154051009c021002c00701d0068016004200f803c00a0014004000200012283, 0x1b00660128048011002c00a802800989286, 0x8700d403300a4027005001200208288, 0x27c07b014404900cc027001c003000409a01e006c00f803c00d802c00a802800800180049528b, 0x1f400700f803600600100038728f, 0x2ca1006c2290, 0x334007000c001021808202007292, 0x1e807601d007201a0054014801a00509297, 0x6c017004a00f002c00a80280098829a, 0x27c07d01ec03f009c007000c0820200076015005201280480118044010802c00a80280049529b, 0xcc02b001c06c017003c00d802c00a002000700180038d29d, 0x4901e00620168044010804000e803000a8a29f, 0x63011c072014842a3, 0x7101a0054012004000d80300080014004800e0020c2a7, 0x8f00d403300bc0880050012002082ac, 0x27c085018c04d00fc021001c003000492ad, 0x53013c04600d8026008062ae, 0xbb01f407b01cc06900f003200a082b0, 0x6c017003c00b002a00a0026008082b1, 0x27c05d015c04f00cc007000c07a01b003c00d802c00a8028008001c004112b4, 0xa30174053010c041002400300f003200b00280080c2b5, 0x7500bc07601b006a0128046010802a0098a2b8, 0xe9002c009001c0030228086020882ba, 0x7d01d403301b006a00e803800b002a0088a2bb, 0x57014c0f803b007801d807201b082bf, 0xbc02301d807001b052c2, 0x11001c05c0148048007062cb, 0x24c09e025001a005052d1, 0x29008c07601c006c00b062d6, 0x18c06101740570044074013004800f003a00d8026007001a0060014004912d8, 0x33008405a013801a003862df, 0x9f016404b001c00300040cc02b008c020808001e006a0188e2e2, 0x3900f0036008001c0050010000082ee, 0x7d01b405d00ac00701e804e00b00280080a2ef, 0x6801700540130048010002c00a082f2, 0x1f405d014404f00fc02b001c06c00e802c00a00200060d304]
private def patchWords7_1 : List Nat := [0x1f405d015c04f00fc02b001c06c00e802e00b00280098020006001200391305, 0x15402f00b402b001c5309, 0x2f990074230d, 0x6c0128048011004200b002a00a00260090a310, 0x26c093001c05c00c8028006001200389311, 0x1f405d00ac00701b005600e802c00609314, 0x7b01c405d00bc011001c04a00c002c00a802800980200048e316, 0x7d01bc06b012403901e0054011004200d802c00a80280080e31f, 0x174057013c06c00b002a00a002600909322, 0x7d00dc02b001c06c017003c00e802e00b00280098020006001000390323, 0xfc00701b005c00f003600b00280098024008001c0060d325, 0x6c01a804c011002c00a802800908326, 0x3300940f803b007801c806c0190832e, 0x1c09e025001800485333, 0x63017004c012003c00a8014004000a0000a336, 0x1f406d00e405a009802200687343, 0x31009c05c014804800f06348, 0x52013003200b002a00a0634b, 0x51010c05c00f002e00a0634f, 0x27c07b017404f00cc011001c00301b003c00d802c00a8028008001800491355, 0xb403c00c00100000535f, 0x18c03501b8064017004c012003c00b80280098b363, 0x63017004c012003c00a001000008365, 0x1f40620180054011004201007368, 0x9f024c06b018c05d00a400b001c001020808001c803a007001800090381, 0x4f00bc02d01d8074017003c00980100000a386, 0xb405c012003e00f003400a001a00509388, 0x7d01e4065018c04f01d0056013004800500100000c389, 0x6300bc05c013004800f001000008395, 0x7d01cc055014c02f001c07a01b806c01a805c01600560138046010003c00b002a00a0026006001000398396, 0x7001b006a00f003000a80100000839a, 0x5c011803c00b802a00980140000839b, 0x4f012c04600d80260080639c, 0x7d01ec04f00fc064017004800f003600b002a00a0c39e, 0x14404f01d0072018853a4, 0x2f00ac03e005043bc, 0x1b006a019004c00b002a009073be, 0x1f4047006c01901b006a00b002a002093c7, 0x5d015403d00d404400b063cb, 0x5d015404700a402c009063cc, 0x26c093019405d001c06800a8018004800a0020b3ce, 0x18404700dc01b01b006a013803c00b002a0020b3d4, 0x4700f401b01b003400b002a002083df, 0x10501c4069011c06c019063e1, 0x9f020c03f00ac06c01a804a011802c00a0a3e6, 0x5d011c07a01b0064010003600d002c00a0a3e8, 0x5d011c03d01b003600b002a00a083e9, 0x10501f407301c406101b806a016004a011804200b80280098024008903f6, 0x5d011c039008400701e0062016804e00f003600b00280038e3fd, 0xb403e00b801a00385408, 0x15404900bc02d001c540b, 0x7d018c0590104009001c005000c0a200f003800a0026009002200810414, 0x9f018c047010403f00b4007000c00102b0a43c, 0x1f40630154053011c00b00040aa00f003400c802a00980220080f442, 0xbc0070170052014004800f00280070944c, 0x7d01c406c016004c012004400d80340050a455, 0xec02f00b4054012003200a0745a, 0xdc02f00b4007015004a012004600f0945c, 0xf403502e00ac02905460, 0x9f01f405d013c0210024007001400300f003a00b802c00a802800980240061246d, 0x9f024c05d00ac007013803200b00280060012004000e0000e474, 0x9f022c066018804601086475, 0x7b017405501904476, 0x1f4072018801800500120008747d, 0x1f40770174051013c049011400b001c005000408e022008400f003600c002c00a802600815486, 0x17404f010c00701e806c00b002a00a0948c, 0x1d4053013c076018005601187490, 0x14404f0104042005001200087497, 0x27c09c024001c004000a0000749c, 0x7017004a00a8018004800e002884a8, 0x7d00ac00700f8018003864af, 0x60407d01ec04f010403700ac06c019804c00e802e00b002800980200060014004134b0, 0x284053014400b000403200c002c00a894be, 0x29c009001c0050230088021074c9, 0x27c07d0174057013c03f009c007000c0800150052010803a00c002c00a80280090018004954d6, 0xac03200880180050012000874d8, 0x8c058015804e013003800b0018003894d9, 0x5d001c07a01980560150042006084da, 0xe402101c806c01a805a013801a003894dd, 0xad000c0010250084020808000f002a0098a4e2, 0xab002c00900140ae0238088021084e3, 0x27c06d017403f001c0030004086020002c00a0b4ea, 0x3f01c806c011003200b0028005084eb, 0x10c06c01a002c00a054ee, 0x1a406a00a8026008854ef, 0x9f01f407b017404100fc007000c001013803200a00180040e4f1, 0x1bc05d00fc03b001c06c0160056013803200b002a00a00220060010003914f8, 0x7d018c03500b4007000407601d006c019805c013003c00e802a009904fc, 0x17004200f003a00e0028008802000680180008b51f, 0x17405500e002c00905537, 0x28c051010c00b0024005000c08c022008400c002c00a8d543, 0xe403500840ba02c00aa00a87544, 0xac05c013803c00700140038754a, 0x1d807401c0058013804600d80140040954f, 0x1f4043001c07a016002c00a802800089557, 0x3f009c06c01700560128046010003c00b002a00a001400480100001056f, 0x29407d018c00b001c005028008a021808200f00260080d579, 0x9f0174057014c03f002c009001c0030004086020007a013803c00c802a00a002600614580, 0xdc0580138046010803800987584, 0x1cc03f01e007601b00680198064018005a014004e01280460110042010002a00a001a006001000397585, 0x7d01d40b20288098024808a020803c00d003200a0c589, 0x9f01ec073017405700fc035001c0030004080013803c00b002a00a001800412598, 0x7d01ec073017403f001c064016004e0110042010002a00a001800390599, 0x5d015403f00dc06c016004e011803800b002a00a00180038e59a, 0x3500ac05801380180038659c, 0x1bc05d00fc06c016004400d003200b002800900200050d59e, 0x1e406b002c007001400103b00a2023008a0210082020003800a80260089159f, 0xa30174051010c0a00270090020085a0, 0x1cc035008407801d806c0168058013804200b002a00680180038f5b7, 0x17400701e804e00f003200b002a00a0018004800e0000d5bd, 0x7b017403d001c036006065c2, 0x7d01ec07301a80540138046011004200b002a0098c5c6, 0xe4035008405a014001a004075ce, 0x17405700e8024008855d2, 0x27c07d01ec0730174059015c03f001c003000404e010002a00a0018004115d5, 0x28c009000c0a40230088021075dc, 0x9f017404f00fc00b0024007000c00101e806c00c802c00a8028006105f8, 0x16404100fc02f01b0064011004200b002a00a0b5fa, 0x28c071018c00b0024005000c08c022008400c002c00a8d604, 0x1f407b01c40630144049002c009001c0030268090023008a0220084020808000f003200c002c00a802800999609]
private def patchWords7_2 : List Nat := [0xa301f4063002c009001c005000c08c022008400f002a0098e60c, 0x1e406b014c043002c009001c005000c00102300880210082020004c00e003200c002c00a80260089760e, 0x29407d01ec00b001c005028809a022808200f002a0098d60f, 0x2400302e80a4026808c022008402089610, 0x1ec05d00fc02b00c802c00a001800500100038b61d, 0x1ec05d00fc02b015803200b002800600140038b622, 0xf8032006001400485623, 0x1d4053013c07601b0064015804c011802a00980220080d626, 0x9f017404f001c003000409201e803200a00180048c627, 0x13c04100c802c00a8562a, 0x29c009001c0a4023008802107631, 0x174057013c00701e803200b002a00a0963b, 0xa30144043002c0090014003024008c02280880210c63d, 0x28c05d013c043002400300f002e00a0964a, 0x9f024c05d013c03f008c00b0024007000c00101e805600c802c00a80280061264f, 0x2c00500040ec02900a2023008a02100820200b653, 0x1f404f00ac0070168058015003200a002200800180048d655, 0x5d013c045001c07a015802a009802200800180040c65b, 0x27c04f0104007000c001023006c019804a011003200a80260088f660, 0x9f01f403f00b400b0024007001400300040580140048011004000f002a00a12662, 0x27c05b014c04500fc007000c001017004e00c802c00a80280070f665, 0xb001c00502880a00250084020808000f002a0098c66a, 0x16c05301d80660180566f, 0x1f407300bc023008407a01b006a0170058015804e012004400b002a00a001800393670, 0x1f4065015805400505673, 0x7d019405b009c00701e806c01a805c016005601380460110042010003c00a8028009002200600100039867c, 0x7d013c03f01b005c015804a011802c00a80280050c680, 0x27c07d013c04500fc007000c0010170056011804000b002a00a0f681, 0x1e406c01900500130048011002c00a09696, 0x1f404b018005601180420100769a, 0x9f024c073013404b0084003028008001e806a01880560140046010803200b002a0098022004166a5, 0x18301e0058006046a7, 0x27c08100fc060000056ae, 0x17f01f405d00f4007006066b3, 0x5d013c00701e803200b002800600120000a6b5, 0x17404d0158014000056b6]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1 ++ patchWords7_2
private def patch7 : Patch := patchWords7.map (unpackEntry 12 14)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x1c04800483007, 0x17400700483015, 0x4b003c06c013804c012003600b00280050a016, 0x5d012402b001c04e00a002000600100038a080, 0x1c02a00a001200385081, 0x4f013400f00504090, 0x7d01ac07401680440108014000080ac, 0x1c094004830b6, 0x290128046010802a007001a004080be, 0xa4023007001a004050c8, 0x174057013004a012002c00a870c9, 0x13c049017003c00c802c00a802800600140048b0cb, 0x1a8066013004a0120046010802c00a090cc, 0xae8c019002c01a000850ce, 0x1cc06f0270088004800e002070d0, 0x3300ac00701b005c00f002e00b0028009801c00600100038e0d4, 0x7701ac06400b8028009060dc, 0x25407d0200076018001c0050010000090e0, 0x2901a805c013004800f002a009802200500100000c0e7, 0x17402b0064007013804a00f002c00a001c0038b0eb, 0x9f00a4007000c05c015804c00b00180048a0ee, 0x18101f405a016001a006060f2, 0x5d015c04f006404800b002a005080f3, 0x1bc04f01e8074018805c012803c00e803000a801a0040d0f5, 0x4b00ac03c00a0014003860f6, 0x1f404f00a405c012004000f002c00a802600880180050d0f7, 0x2900a002400880210082020070f8, 0x1f404f012c06c015804c012002a00980220050b0f9, 0x6700b0028009040fb, 0x1f404f01b004c012004400b002a00980220050b0fc, 0x9f01cc04f00cc02d00ac007017004c011803c00e00280070018003900fe, 0x1f4079001c062000850ff, 0x7801b803800b802600906100, 0x1a805a012803800d802c007001a00289106, 0x1f40680180054012004401007109, 0x13c035001c09c017003e00e002c009001200400020000d10d, 0x7d01d806c00e003600d002c00508112, 0xdc04c012004400f002c00a001200209114, 0x1a402901900560140044010003800d802c0090b117, 0x1f404f017004800f002c00a802600880200050b122, 0x27c05700a4023001c05c00d802c00600120038b125, 0x60405b00c402f001c07a01d006c01600560138046010803200a802800411126, 0x7501740590114043010406c01a804a012002a0098c128, 0x3f01b0064017004a012003c00b002a00a0a132, 0x174007019003a00d05134, 0x1f405d013c033001c04c00f002a00a002600880200060d138, 0x5d012403f009c04000d002c00a80280050a13b, 0x1f406d0198044010804000d802600809285, 0x1b004c0128048011002c00a87298, 0x27c03d00d4019002c05c0080014004892b9, 0xfc02f00b402b001c03c00387309, 0x1ec05d015c033013804c012803600b002a00a00200038d31f, 0x19c068019003000b002400500120020932f, 0x57013c019017004800486331, 0x1900f003200a802800486333, 0x19002c03c00a0020007063eb, 0x5c010003c00a00260080640f, 0x6d01740570128443c, 0x4900a4019002400700f803600708457, 0x1dc05d015c3467, 0xac02900f00140038546a, 0x3100a404a011804200a864e0, 0x1f4077017404f001c056013002a00a002600880200060d4f9, 0x7b01cc03c00d8026008064fd, 0x6900a802600884515, 0x5d015c04f00e802a00886533, 0x7d00ac076016004c011004200d80220050a53b, 0xcc021006405a012803c00a8028007001a0038b54f, 0xaec18101f402b001c05c015804c00f003600a002600880200060f554, 0x1f4063013804800d803000b000e00209559, 0x5d00a4007015803600606594, 0x4b01b0064013004800a802600888596, 0x4d00a404a006045e6, 0x12c06c019004c00a8026008875e8, 0x2b008403c00384635]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 14)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x3b00b02000, 0xf00042002, 0x1741003, 0x69005407a019001a00086004, 0x67011c2005, 0xd4025000c00102b0094023008602100820200b007, 0x1b003c2009, 0xf000c200a, 0xaa9c015002c0180038500d, 0xcc02f00940360000500e, 0xc4029017004600e801c00680140038900f, 0x741012, 0x4800c802c00a001c003800800008014, 0x5400100f003200a85015, 0xb2781016, 0x15003c2017, 0x4d00a405c00604018, 0xb4029009c01900685019, 0x14c046007000e0000501d, 0x7d013c04d009c06400e002c00a00240050a01f, 0x270086020001c00005020, 0x190198044010002a009801c00008022, 0x6401500043025, 0xb43f800f001c0000502b, 0x96021808000004032, 0x4f0024066014004c012003200b002a00a00140000c033, 0x98025808600604034, 0x1e405901c006c01a004c012804800500080000b039, 0x2b019804a012004600c802c00a00140000a054, 0x1f407b01cc06600005072, 0xd100540130044003025009202088080, 0x2ca1006c2090, 0x66018004e01200020000609a, 0xb286ca2006830b6, 0x27008a021801c002850c1, 0x2b40a1000430c3, 0x1d406d019801c003850c6, 0x1f0066018001c000050d0, 0xac05c013804800f0028005070da, 0xd403100e0018003850dd, 0x1e00660188018000850e0, 0x1f006a019801c002850e2, 0x760198060000040e7, 0x1980620180002000050ea, 0x7801d8066006040ed, 0x1e006e0198018003850ee, 0x1f006e019801c003850f2, 0x17004e011801c003850ff, 0x1f0066017004600705100, 0x17004600f002600705108, 0x13000403a00a8410a, 0x17004a011801c0028510d, 0x170046010001c00005111, 0x19804600983114, 0x76019805601184115, 0x1e0066016004600605119, 0x3800d802600604123, 0x4c00100a83124, 0xe002e009801800385125, 0x309dc2782127, 0x17004800f803a00d802a00a001c00680180038b129, 0x1a806600a80260028512a, 0xf002a009801c0028512e, 0x3540cd00543131, 0x3340c100043132, 0x2ec0ad006c3134, 0xa401300043135, 0x3340c3000c3137, 0x2b40a3000c3138, 0x7301bc0660000413a, 0x17004a012003400c802800700100028913c, 0x16004601080180008513e, 0x58015804600604141, 0x1b806600b802600385144, 0xf002e009801c00385146, 0x56011803600984149, 0x7601980360098414b, 0x11804200980220008514d, 0x198060009802000005151, 0x198062009802200085153, 0xf0026008001c00005154, 0x3600980200000415b, 0xc0b80290098023008402087160, 0x45017001c00284169, 0x49017001c0028416a, 0xd402500a801c0028516d, 0x1ac048011003400b0028008001c00389170, 0x1a400a00083174, 0x1f005c00d8026007000e00287175, 0x7701f0066007000e00286176, 0x194036009801c00285178, 0x5301140360098417e, 0x7d01d4071019801800386186, 0x1e806c017004800e802a007001a0028918d, 0xfc02500f001c0028518f, 0x1f4079016c047023801c006801800389193, 0x1f40790238086007001800387194, 0x1ec06900603196, 0x7d01ec0660060419a, 0x16c049006031a3, 0x154051017001c003851a7, 0x14c051017001c003851a9, 0x1f4065014c05c011801c003871aa, 0x14c076019805c011801c003871ac, 0x12403a00a8022006051ad, 0x7d016c07a01d80660170048011803a00c802a008801c0038e1ae, 0xec029006031b4, 0x19004c001017041b8, 0x194056011801c002851c0, 0x1ac066017004e0120036009801c002891cb, 0x3d00dc086020001c000061d0, 0x76017003c00d802a0098022008081dc, 0x4d00d0022008001c003861de, 0x19c015001405c00f803a00d803400a001c00680180038d1df, 0x10c02d004c07a01b006a0198062013003a00d001c005000e0000f1e3, 0x1f402f0044078019805c00f002200700180038b1e5, 0x6b019803600b8026003861e6, 0xc40290098018000851e7, 0x7d0194078006041e8, 0xa40380098018000851ea]
private def patchWords9_1 : List Nat := [0x1d007201b0068014804800d0022008001c0038b1ef]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 14)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 95 768 tree9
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
  checkChunk 12 4095 95 271 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (hv : ∀ c ∈ makeRecipeCore 15054720 0 ps7 [(11, false)] 1996 c7_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c7_n12

private theorem c7_n12 (h0 : CheckpointCase_c7_n12.chunkGoal0) (h1 : CheckpointCase_c7_n12.chunkGoal1) (h2 : CheckpointCase_c7_n12.chunkGoal2) (h3 : CheckpointCase_c7_n12.chunkGoal3) (h4 : CheckpointCase_c7_n12.chunkGoal4) (h5 : CheckpointCase_c7_n12.chunkGoal5) (h6 : CheckpointCase_c7_n12.chunkGoal6) (h7 : CheckpointCase_c7_n12.chunkGoal7) (h8 : CheckpointCase_c7_n12.chunkGoal8) (h9 : CheckpointCase_c7_n12.chunkGoal9) (h10 : CheckpointCase_c7_n12.chunkGoal10) : ReplayGoal 15054720 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps7) permsOK7) (by decide)
    (fun v => CheckpointCase_c7_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := CheckpointCase_c7_n12.chunkGoal0 ∧ CheckpointCase_c7_n12.chunkGoal1 ∧ CheckpointCase_c7_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c7_n12.chunkGoal3 ∧ CheckpointCase_c7_n12.chunkGoal4 ∧ CheckpointCase_c7_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c7_n12.chunkGoal6 ∧ CheckpointCase_c7_n12.chunkGoal7 ∧ CheckpointCase_c7_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c7_n12.chunkGoal9 ∧ CheckpointCase_c7_n12.chunkGoal10 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c7_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
