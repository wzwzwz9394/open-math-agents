import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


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

private def c7_fullinput : List Nat := [0x8028010105002010a0040a0200821040100a080208110040822008801401002280220030041006008040c010a0040204208040141008104201004840220048042009008021201100140200228043000808500101050020206004044020808204101020820210084040410808, 0x104202004840420048082009010021202100140400228083000810500102050020406004084020810204102020820420084082010810082102054000218400041180008188001029000202a000402c0008038001044800202840040188008083001050100202220040244008, 0xa800200b000400e000811200104420020142004104400801880108030020806004020c00814040100888020091004200a008041401004280202808040841008028201080440204088040411008400a010011402100180408030080206010500202021040400a08084021010, 0x11404100180808030100206020500204021040800a081040210201042040048408200481020090200212041001408002281030008205001040500208060041040208202041040208208200841020108200821040a800040a800083080010450002046000406200080a40010, 0x80410810042101500010150002061000408a000808c00100c400201480040150008016001001c00202240040884008028401020880200310041006008100c01014040200888040091008200a010041402004280402808080841010028202080440404088080411010400a020, 0x2300080310010052002005400400580080070010089002022100400a1008082201000c402040180402808080111010012202040140401404080420810014102040220408014081001810140082008410400282081008410200482040050406001080a002100a004200c00840, 0x80441004088200411040400a080011410100182008030400206080500210021042000a08404021080104210100242010048400109080800a10001142018004402800880280110030022020104401020880104110100422010084400410880540008054001018400202280040, 0x2041200208240200848020109000821200a800200a800403080080450010046002006200400a400800a801000b002000e004011200804420100142020104404001880808030100806020020c04014040800888100091020200a0400414080042810028082008410400282080, 0x888200091040200a080041410004282002808400841080028210080442004088400411080400a100011420100184008030800206100500220021044000a08804021100104220004844020048802009100021220100144000228803000900500120050024006004804020900, 0x21240100148000229003000a00500140050028006005004020a00204140020828020085002010a000821400a800400a800803080100450020046004006200800a401000a802000b004000e008011201004420200142040104408001881008030200806040020c0801404100, 0x4420400142080104410001882008030400806080020c10014042000888400091080200a100041420004284002808800841100028220080444004088800411100400a200011440100188008031000206200500240021048000a09004021200104240004848020049002009200, 0x500280021050000a0a00402140010428000485002004a00200940002128010015000022a003000c00500180050030006006004020c00204180020830020086002010c000821800a800800a801003080200450040046008006201000a402000a804000b008000e01001120200, 0x450080046010006202000a404000a808000b010000e020011204004420800142100104420001884008030800806100020c20014044000888800091100200a200041440004288002809000841200028240080448004089000411200400a400011480100190008032000206400, 0x28021003004208100840120108082021008404202040840108108011021000604208020840404108008821000504201010840082108004421000284200030840801108020221001044200108840009108000a210400242020048400209080021210a801000a802003080400, 0x210410022082000c10410042080808410011082000a1041002208100441008088200411040022208001441000188200809040041208004241000248200029041000a08100141010028200105040010a086000210500042060008411001080a0021042004200c00840440108, 0x1048100089020005204000640810028100405020020a040021408001281000150208006040800c0808018100083020008604300020828004103000820880104050020821004100a008200c01040440208048041005008200601041020208024041010408201081040408208, 0x10011201002240010448001089028008103001020500204110040821008100a010200c02040840408088081009010200a020400c0408204081004810202082040210408081081004210200442040018408200881010110201022040044408002881040090204012040202408, 0x420121002024100404804080900210120022024000c048400409020081201010240102048004409000281210008240801048080209004041200208240011048000a090000c12100042410008480801090020212001042400108480009090000a12100022410004481000890, 0x8242000148420005082000a10200142020028402005080010a106000120a000240a000480c00090440012028002408800480500090410012042002401400480180090108012011002401200480140090018012100802408100480820090024012100402410080480410090, 0x4400420440084028010802802100300420210084022010802402100280420408084041010801202104020421002084100410804082100210420022084000c1084004210200842010108400221080014210800442040088404011080202210010442000288400031080101210, 0x210820022104000c20810044100808820081104000a208100241010048200809040041208002241000148200019041000a08080141002028200105040010a080009410000a82100030410006081000c10100182010030400106080010c106000420a000840a001080c00210, 0x1002140040428001085040008a04001140400228040045004008a06000820a001040a002080c00410440082028010408802080500410410082042010401402080180410088082009010400a020800c0410204082020810400902082010410082082008410410042080408410, 0x480140050028006005040200a02040140208028009005040100a04020140104028010805040080a04010140102028008405000880a08008140401028020205002040a00088140005028200105010020a01004140080828004105000220a00014140001828200085020010a0, 0x500241008048081009008201208020240804048020809040081200810241001048020209002041204002240040448200049020009201001240008248180005028000a0280014030002811000500a000a02200140140028104005010800a00500140060028042005004400a0, 0x1108400061082002210100442008088400811080022210001442080048404009080401210020242001048400029080003210400142040028402005080080a100041420004284100030810006101000c20100184010030800106100010c20180024028004802800902080120, 0x8001180800230080046008008c00801180c0010814002101400420440084028010808802100500420410084042010801402100180420108084011010801202100140420018084100810808102100820420024084100410810082100410420042084100210810042100108420, 0x88018009003000a006000c00c08040180408030041006001200c08020180804030020806002100c08010180802030020406001080c00110181001030080206004040c00408180011030200106010020c01004180080830004106040010c04002180200430008086000410c0, 0x200828010105001020a00044140800428040085004010a00202140010428100045010008a00801140020228001045020004a02000940200128020025002004a030000c05000180500030060006022000c01400180440030028006020800c021001800a003000c006008400c0, 0x801480c0005014000a01400140180028088005005000a011001400a0028082005008400a00280140030028021005002200a00240140028028003005020100a01020140104028004805020080a02010140082028008405020040a02008140081028004205000440a04004140, 0x804048040809004101200120240802048080409002081200210240801048080209002041200108240011048100109008021200404240040848001109020011201002240100448008089000411204001240400248020049000809200041240800148080029008005200800a40, 0x2022032024406420180c80130190601032082206402440c81048190109032003206408140c804281904030320206064001c0cb00024050004805000900600120220024014004804400900280120208024021004800a009000c01200840240088048009009000a012000c0240, 0xc080033410006521000c862001909400328180064c0800c89100191120032414006405800c80700193010032482006482400c822801900d0032841006448200c88840194048032029006440600c802c0194804032840806502100c811201900a4032480406430080c8481019, 0x480405284080a5021014811202900a405248040a43008148481029202205202440a42018148013029060105208220a40244148104829010905200320a40814148042829040305202060a4001c14d800019c800033480006630000ce10001992000330c0006644000cc480019, 0x103092000e126c00014d2000298c0005324000a6180014c880029890005341000a52100148620029094005281800a4c080148910029112005241400a40580148070029301005248200a4824014822802900d005284100a44820148884029404805202900a4406014802c029, 0x24100924120124114024806804942080922410124442024a02404901480922030124016024a4020494204092810812408902480520492402092180412424082490110490122092100c12400982483008490411092012212408242480848490019092040a1240214248201849, 0x4084112044822402904492010890c02112120422480884480910890806112004c224180444820888900911120412224042444800c8890205112010a224100c4480818890007112908012431002484a004940c00926040124488024889004920a009202c01240380249808049, 0x8c001138400226480044c30008991001131200227020044d04008948401121880224250044a060089302011224402244480449050089016011201c0224c040449208089209011208a0224034044a1040891208112221022501204480a4089101811200b0225201044a102089, 0x120806222100c501201880a4031101806200b00c5201018a102031408406204480c402901892010310c0206212040c480881880910310806062004c0c41804188208831009106204120c4042418800c8310205062010a0c4100c18808183100070636000227200044d200089, 0x2090a20212144006428810285100850a20806144040c288003851b00006348000c6300018c900031860006322000c6240018d040031484006218800c4250018a060031302006224400c44480189050031016006201c00c4c040189208031209006208a00c4034018a104031, 0x12200a2224014482802880b005100e00a26020144904028904805104500a201a0145082028890405111080a28090144052028880c05100580a29008145081028a04205102240a20148144900828860105109020a24044144048828840305100260a20c021441044288048851, 0x94022202c0444114088a1041111208222221044501208880a4111101822200b0445201088a1021114084222044844402908886011110902222024444420188880131110601222012244408248880849110019222040a444040c88a4200510c400a212801450300289810051, 0x1480c22030184016030a40206142040c28108184089030805206124020c21804184240830901106101220c2100c184009830830086104110c20122184082430808486100190c2040a184021430820186101030c2000e187200088c300111890022381004452100888620111, 0x806442004c8841805108208a2100914420412884042510800ca210205442010a884100d108081a210007442908018431003084a006140c00c26040184488030889006120a00c202c0184038030980806124100c24120184114030806806142080c22410184442030a024061, 0xa4004430c00886820110a4202210c404428180884c08110891022111204424140884058110807022130104424820884824110822822100d04428410884482110a024221014844200b0885201110a1022214084442044888402911092012210c0244212048848089108091221, 0xd08828411104482220888444140488820291104406220802c44148048828409105021220811244100a48824805104300a20848144120228820245104201a208013441060188208231040246208104c41010988200331040816208042c4104038820207104001e20d800221, 0x240230218046042408c090111810122302100c6040098c08300981041130201226040824c080849810019302040a6040214c082019810103302000e605210220862044109408828181104c082208910441112088241411040582208070441301088248211048242208228441, 0xc20030324006061800c0c880181890030290806043100c084a018140c030260406044880c0889018120a030202c06040380c09808181241030241206041140c08068181420830224106044420c0a024181014830220306040160c0a402181420430281086040890c08052181, 0x12085022210a0501214080a4281101850200b0a05201140a10228140845020448a0402914092012810c025021204a0480894080912810806502004ca041805408208a8100915020412a04042540800ca810205502010aa04100d408081a81000750390006069000c0c600181, 0x919020413204042640800cc810205902010b204100e408081c8100079039000a06900140c600281c2005032400a06180140c88028189005029080a0431014084a028130205022440a044481409050281016050201c0a04c041409208281209050208a0a04034140a104281, 0x302090224412044482409050481016090201c1204c042409208481209090208a1204034240a1044811208902221120501224080a4481101890200b1205201240a1024814084902044920402924092014810c029021205204808a4080914810806902004d2041806408208c81, 0x2246020148c04900980860130109026024044c04048980840330100266020c02c041045808048b0102096020212c040065808102b0100856020206c04001d80e400481a4009031801207080240c90048186009032201206240240d04048148409021881204250240a060481, 0xa4006031800c07080180c90030186006032200c06240180e040301a0806029080c05030180981030112206022240c0482818080b030100e06026020c049041809048301045060201a0c05082180890430111086028090c04052180880c30100586029008c05081180a042301, 0xd0a02841140448228088845014048a020291404406280802c5014804a028409405021280811250100a4a024805404300a8084815012022a020245404201a8080135010601a0208234040246808104d010109a0200334040816808042d010403a02000f406c00180e400301, 0x91c020413804042700800ce010205c02010b804001f00d800501c800a034801406300280e1005019200a030c01406440280c480501c080a03410140521028086205010940a028181404c0828089105011120a02414140405828080705013010a0248214048242808228501, 0x3020c02244180444830090506010160c0201c1804c0430092086012090c0208a1804034300a1046011208c02221180501230080a46011018c0200b1805201300a1026014084c02044980402930092016010c02c021205804808b0080916010806c02004d8041807008208e01, 0x1807280080e420101c8102039008407200480e480081c8401039040207202040e400881c8003039010107200220e400241c800283900030736001807200300d2006018c00c038401806480300c3006019100c031201807020300d0406014840c021881804250300a060601, 0x880007290000e610001cc10003942000720c000e604001c8880039090007301000e502001c9040039404007210800e411001c80a003900c007240400e440801c8110039012007200c00e480401c8808039041007201200e401401ca004039100807204100e404201c8024039, 0x4100b2012016401402ca00405910080b2041016404202c802405900180b2800816420102c810205900840b2004816480082c840105904020b2020416400882c800305904010b2040216404042c804085900110b2001216400142c8001859c00007340000e640001c9800039, 0x220d2000c1a4100434810086901010d201021a4004434800486900050d200061a4c0002ca40005924000b2180016508002c890005911000b2810016482002ca02005908400b2088016405002c806005920200b2204016408802c809005900a00b200c016480402c8808059, 0x20800d280801a4210034822006901400d201801a4808034881006902200d202401a4028034803006920100d220201a4104034804806900500d280101a4402034810406901080d200901a4006034a00206908040d204081a4021034801206920020d210041a41008348081069, 0x2080e202101c4012038800c07108040e204081c4021038801207120020e210041c4100838808107100220e2000c1c4100438810087101010e201021c4004438800487100050e200061c4c00034a40006924000d218001a5080034890006906000d222001a4240034a040069, 0x4027020204e040089c0800338101017020022e040025c08002b81000370260001c4300038890007106000e222001c4240038904007108400e208801c4050038806007120200e220401c4088038809007100a00e200c01c4804038880807104100e201201c40140388804071, 0x48007030800e049001c0860038109007028100e050101c0842038104407020280e040301c0901038110207020240e040181c0900838110107020820e040241c0802838140087022010e040821c0808438100487020030e050011c0840238102047020048e048009c08401381, 0x220b0202416040182c090085810410b0201216040142c0a0045811008b0204116040422c080245810018b0280096042012c081025810084b020049604800ac084015810402b020205604008ac080035810401b0202036040046c08004d810005b0200076064001c0c400381, 0x84d020049a04800b4084016810402d020205a04008b4080036810401d020403a040407408004e810005d020007a04c002c0c4005814800b0308016049002c086005818200b0224016041802c088805810900b0241016050102c084205810440b0202816048082c08810581, 0x8800d029001a0610034086006818200d022401a04180340c0806811100d028101a04820340a0206810840d020881a0403034090106811020d020441a0404834080306812010d020121a04014340a0046811008d020411a0404234080246810018d028009a042013408102681, 0x120e020141c0401838090087011010e020821c0402438080287014008e022011c0408238080847010048e020031c0500138084027010204e020109c0400938090017010802e020805c04040b8080117010006e020803c040807808004f010005e020007c064003409800681, 0x1f0300001e500003c900007910000f210001e410003c810007901000f201001e401003c801007900100f200101e400103c800107900010f34001c06400380c4007014800e030801c0490038086007018200e022401c04240380c0407010840e020881c040303808810701, 0x2000280000050005006020800c02100180020030103006010600c000c0180810030082006000400c04040180408030001006020000c00000190001e050003c090007811000f021001e041003c081007810100f020101e040103c080107810010f020011e040013c08001781, 0x20805808080b01000160008024040c0480018090102012010402400080480808090081012000202404000480400090000012000601c0208038001007010100e000201c0400038000007000400a0206014000c028081005008200a00040140404028040805000100a0200014, 0x40c138041827010204e000409c0204138040027000004e000004c00040880400110000022000803c020c07800180f010201e000403c040407804080f008001e0008034040c06804180d000301a0204034020806800100d010101a0102034000406804000d000001a000602c, 0x20c20800184100820820004104040420804084100010820100104000020800283d008407a00080f4020c1e800183d008207a00040f404041e804083d000107a01000f400001e800083b008007600060c40208188001031010106201020c400041880400310000062000809c, 0x14228082045008408a0008114040c228041845000308a02041140208228040845008008a000e10c04182180030430105086010a10c00142180420430004086020610c020c2180018430102086010410c00082180408430001086010010c000021800284101040820008104, 0x2031808386300870c6020c18c021831800306301050c6010a18c041031804206300040c6020618c020c31808106300820c6000418c020431804006300000c6000617c02082f804085f00800be000c11c0214238042047000408e010611c0208238001047008108e010011c, 0x45831804b06300950c6002a18c045031804a06301130c6012618c044831804906300120c6022218c024431808806300900c6002018c043c318087063000e0c6021a18c0234318086063008c0c6001818c042c318045863010a0c6021218c022431800486301080c6011018c, 0x21c32808306500860ca000c194021432808206500840ca0008194040c32804186500030ca0204194020832800106501010ca0102194000432804006500000ca004218c0280318010063009f0c6013c18c027431804e063009b0c6013418c006831804c86300980c6012e18c, 0x27032808d865001b0ca0134194006832804c86501180ca0030194045c32808b06500950ca0128194044c32808906500910ca0120194043c328047065000e0ca021a1940234328006865008c0ca0018194042c328045865008a0ca0212194022432808406500880ca020e194, 0x22433808406700880ce001019c021c33808306700860ce000c19c041433804286700050ce020819c021033808186700830ce000619c040833804106700020ce010219c000433804006700250ca0248194009032805186500a20ca0142194028032808f865009e0ca023a194, 0x22834808486900880d2020e1a4001c34804306901050d2000a1a4041034804206900830d200061a4020834804086900800d200001a4004c33804906701110ce002219c0240338087867008f0ce021c19c0238338086867008c0ce021619c002c338085067008a0ce021219c, 0x23435800686b008c0d600181ac042c35804586b010a0d601141ac042435808406b00880d6010e1ac021835808286b00850d6000a1ac041035804206b00040d602061ac020c35800186b01020d601041ac000835808086b00810d600021ac040035804006b000c0d202161a4, 0x22c36800586d010a0da01141b4042436804486d00880da020e1b4041836804306d01050da010a1b4001436808206d00840da00081b4040c36804186d00030da02041b4020836800106d00810da00021b4020036800006d00100d6011e1ac003c35808706b008e0d6001c1ac, 0x22037804386f00860de010a1bc001437808206f01030de01061bc000c37808106f00820de00041bc040437804086f00010de01001bc006036804b86d01160da012a1b4045036804986d00920da01221b4024036804786d010e0da001c1b4043436800686d008c0da00181b4, 0x221bc024037804786f008e0de021a1bc023037808586f008a0de01121bc]


namespace CheckpointCase_c7_full
private def coreWords_0 : List Nat := [0x5c00b00043, 0x7400b00043, 0x6400d00043, 0x6c00d00043, 0x7c00d00043, 0x6401700043, 0x6c01700043, 0x7401900043, 0x7401b00043, 0x3c007000c3, 0x7c007000c3, 0x4c009000c3, 0x74009000c3, 0x7c009000c3, 0x4c00d000c3, 0x6400d000c3, 0x4c00f000c3, 0x6400f000c3, 0x74019000c3, 0x5400700143, 0x6c00700143, 0x7c00700143, 0x4400900143, 0x7c00900143, 0x6400d00143, 0x6c00d00143, 0x5401100143, 0x6c01100143, 0x6401500143, 0x5400b001c3, 0x5c00b001c3, 0x7c00b001c3, 0x5400f001c3, 0x5c00f001c3, 0x6c017001c3, 0x5c00b00243, 0x4c01100243, 0x5c01300243, 0x6c01300343, 0x4c011003c3, 0x54011003c3, 0x5c013003c3, 0x64015003c3, 0x64017003c3, 0x6c01300443, 0x7401b00443, 0x6c017004c3, 0xdc02b00843, 0xf402b00843, 0xfc02b00843, 0xe402d00843, 0xec02d00843, 0xfc02d00843, 0xe403700843, 0xec03700843, 0xf403900843, 0xf403b00843, 0xbc027008c3, 0xfc027008c3, 0xcc029008c3, 0xf4029008c3, 0xfc029008c3, 0xcc02d008c3, 0xe402d008c3, 0xfc02d008c3, 0xcc02f008c3, 0xe402f008c3, 0xf4039008c3, 0xd402700943, 0xec02700943, 0xfc02700943, 0xc402900943, 0xfc02900943, 0xe402d00943, 0xec02d00943, 0xfc02d00943, 0xd403100943, 0xec03100943, 0xe403500943, 0xd402b009c3, 0xdc02b009c3, 0xfc02b009c3, 0xd402f009c3, 0xdc02f009c3, 0xec037009c3, 0xdc02b00a43, 0xf402b00a43, 0xfc02b00a43, 0xcc03100a43, 0xf403100a43, 0xdc03300a43, 0xf403500ac3, 0xec03300b43, 0xcc03100bc3, 0xd403100bc3, 0xdc03300bc3, 0xe403500bc3, 0xe403700bc3, 0xec03300c43, 0xf403500c43, 0xf403b00c43, 0xec03700cc3, 0xf403900d43, 0x15c04b01043, 0x17404b01043, 0x17c04b01043, 0x16404d01043, 0x16c04d01043, 0x17c04d01043, 0x16405701043, 0x16c05701043, 0x17405901043, 0x17405b01043, 0x13c047010c3, 0x17c047010c3, 0x14c049010c3, 0x174049010c3, 0x17c049010c3, 0x14c04d010c3, 0x16404d010c3]
private def coreWords_1 : List Nat := [0x17c04d010c3, 0x14c04f010c3, 0x16404f010c3, 0x174059010c3, 0x15404701143, 0x16c04701143, 0x17c04701143, 0x14404901143, 0x17c04901143, 0x16404d01143, 0x16c04d01143, 0x17c04d01143, 0x15405101143, 0x16c05101143, 0x16405501143, 0x15404b011c3, 0x15c04b011c3, 0x17c04b011c3, 0x15404f011c3, 0x15c04f011c3, 0x16c057011c3, 0x17404b01243, 0x17c04b01243, 0x14c05101243, 0x17405101243, 0x15c05301243, 0x174055012c3, 0x16c05301343, 0x14c051013c3, 0x154051013c3, 0x15c053013c3, 0x164055013c3, 0x164057013c3, 0x16c05301443, 0x17405501443, 0x17405b01443, 0x16c057014c3, 0x17405901543, 0x1fc06b01843, 0x1fc06d01843, 0x1e407701843, 0x1ec07701843, 0x1f407901843, 0x1f407b01843, 0x1fc067018c3, 0x1fc069018c3, 0x1fc06d018c3, 0x1cc06f018c3, 0x1e406f018c3, 0x1f4079018c3, 0x1fc06701943, 0x1fc06901943, 0x1fc06d01943, 0x1d407101943, 0x1ec07101943, 0x1e407501943, 0x1fc06b019c3, 0x1d406f019c3, 0x1dc06f019c3, 0x1ec077019c3, 0x1fc06b01a43, 0x1cc07101a43, 0x1f407101a43, 0x1dc07301a43, 0x1f407501ac3, 0x1ec07301b43, 0x1cc07101bc3, 0x1d407101bc3, 0x1dc07301bc3, 0x1e407501bc3, 0x1e407701bc3, 0x1ec07301c43, 0x1f407501c43, 0x1f407b01c43, 0x1ec07701cc3, 0x1f407901d43, 0x25c08b02043, 0x27408b02043, 0x27c08b02043, 0x26408d02043, 0x26c08d02043, 0x27c08d02043, 0x26409702043, 0x26c09702043, 0x27409902043, 0x27409b02043, 0x23c087020c3, 0x27c087020c3, 0x24c089020c3, 0x274089020c3, 0x27c089020c3, 0x26408d020c3, 0x27c08d020c3, 0x24c08f020c3, 0x26408f020c3, 0x274099020c3, 0x25408702143, 0x26c08702143, 0x27c08702143, 0x24408902143, 0x27c08902143, 0x26408d02143, 0x26c08d02143, 0x27c08d02143, 0x25409102143, 0x26c09102143, 0x26409502143, 0x25408b021c3, 0x25c08b021c3, 0x27c08b021c3, 0x25408f021c3, 0x25c08f021c3, 0x26c097021c3, 0x25c08b02243, 0x27408b02243, 0x27c08b02243, 0x24c09102243, 0x27409102243, 0x25c09302243, 0x274095022c3]
private def coreWords_2 : List Nat := [0x26c09302343, 0x24c091023c3, 0x254091023c3, 0x25c093023c3, 0x264095023c3, 0x264097023c3, 0x26c09302443, 0x27409502443, 0x27409b02443, 0x26c097024c3, 0x27409902543, 0x2dc0ab02843, 0x2f40ab02843, 0x2fc0ab02843, 0x2e40ad02843, 0x2ec0ad02843, 0x2fc0ad02843, 0x2e40b702843, 0x2ec0b702843, 0x2f40b902843, 0x2f40bb02843, 0x2bc0a7028c3, 0x2fc0a7028c3, 0x2cc0a9028c3, 0x2f40a9028c3, 0x2fc0a9028c3, 0x2cc0ad028c3, 0x2e40ad028c3, 0x2fc0ad028c3, 0x2cc0af028c3, 0x2e40af028c3, 0x2f40b9028c3, 0x2d40a702943, 0x2ec0a702943, 0x2fc0a702943, 0x2c40a902943, 0x2fc0a902943, 0x2e40ad02943, 0x2ec0ad02943, 0x2fc0ad02943, 0x2d40b102943, 0x2ec0b102943, 0x2e40b502943, 0x2d40ab029c3, 0x2dc0ab029c3, 0x2fc0ab029c3, 0x2d40af029c3, 0x2dc0af029c3, 0x2ec0b7029c3, 0x2dc0ab02a43, 0x2f40ab02a43, 0x2fc0ab02a43, 0x2cc0b102a43, 0x2f40b102a43, 0x2dc0b302a43, 0x2f40b502ac3, 0x2ec0b302b43, 0x2cc0b102bc3, 0x2d40b102bc3, 0x2dc0b302bc3, 0x2e40b502bc3, 0x2e40b702bc3, 0x2ec0b302c43, 0x2f40b502c43, 0x2f40bb02c43, 0x2ec0b702cc3, 0x2f40b902d43, 0x35c0cb03043, 0x3740cb03043, 0x37c0cb03043, 0x3640cd03043, 0x36c0cd03043, 0x37c0cd03043, 0x3640d703043, 0x36c0d703043, 0x3740d903043, 0x3740db03043, 0x33c0c7030c3, 0x37c0c7030c3, 0x34c0c9030c3, 0x3740c9030c3, 0x37c0c9030c3, 0x34c0cd030c3, 0x3640cd030c3, 0x37c0cd030c3, 0x34c0cf030c3, 0x3640cf030c3, 0x3740d9030c3, 0x3540c703143, 0x36c0c703143, 0x37c0c703143, 0x3440c903143, 0x37c0c903143, 0x3640cd03143, 0x36c0cd03143, 0x37c0cd03143, 0x3540d103143, 0x36c0d103143, 0x3640d503143, 0x3540cb031c3, 0x35c0cb031c3, 0x37c0cb031c3, 0x3540cf031c3, 0x35c0cf031c3, 0x36c0d7031c3, 0x35c0cb03243, 0x3740cb03243, 0x37c0cb03243, 0x34c0d103243, 0x3740d103243, 0x35c0d303243, 0x3740d5032c3, 0x36c0d303343, 0x34c0d1033c3, 0x3540d1033c3, 0x35c0d3033c3, 0x3640d5033c3, 0x3640d7033c3, 0x36c0d303443, 0x3740d503443]
private def coreWords_3 : List Nat := [0x3740db03443, 0x36c0d7034c3, 0x3740d903543, 0x3dc0eb03843, 0x3f40eb03843, 0x3fc0eb03843, 0x3e40ed03843, 0x3ec0ed03843, 0x3fc0ed03843, 0x3e40f703843, 0x3ec0f703843, 0x3f40f903843, 0x3f40fb03843, 0x3bc0e7038c3, 0x3fc0e7038c3, 0x3cc0e9038c3, 0x3f40e9038c3, 0x3fc0e9038c3, 0x3cc0ed038c3, 0x3e40ed038c3, 0x3fc0ed038c3, 0x3cc0ef038c3, 0x3e40ef038c3, 0x3f40f9038c3, 0x3d40e703943, 0x3ec0e703943, 0x3fc0e703943, 0x3c40e903943, 0x3fc0e903943, 0x3e40ed03943, 0x3ec0ed03943, 0x3fc0ed03943, 0x3d40f103943, 0x3ec0f103943, 0x3e40f503943, 0x3d40eb039c3, 0x3dc0eb039c3, 0x3fc0eb039c3, 0x3d40ef039c3, 0x3dc0ef039c3, 0x3ec0f7039c3, 0x3dc0eb03a43, 0x3f40eb03a43, 0x3fc0eb03a43, 0x3cc0f103a43, 0x3f40f103a43, 0x3dc0f303a43, 0x3f40f503ac3, 0x3ec0f303b43, 0x3cc0f103bc3, 0x3d40f103bc3, 0x3dc0f303bc3, 0x3e40f503bc3, 0x3e40f703bc3, 0x3ec0f303c43, 0x3f40f503c43, 0x3f40fb03c43, 0x3ec0f703cc3, 0x3f40f903d43, 0xab028400b00044, 0xad028400d00044, 0xb7028401700044, 0xbb028401b00044, 0xa7028c007000c4, 0xa9028c009000c4, 0xad028c00d000c4, 0xaf028c00f000c4, 0xb3028c013000c4, 0xb9028c019000c4, 0xa7029400700144, 0xa9029400900144, 0xad029400d00144, 0xb1029401100144, 0xb5029401500144, 0xab029c00b001c4, 0xaf029c00f001c4, 0xb7029c017001c4, 0xbb029c01b001c4, 0xab02a400b00244, 0xb102a401100244, 0xb302a401300244, 0xb702a401700244, 0xb502ac015002c4, 0xb702ac017002c4, 0xb302b401300344, 0xbb02b401b00344, 0xb102bc011003c4, 0xb302bc013003c4, 0xb702bc017003c4, 0xb302c401300444, 0xbb02c401b00444, 0xb702cc017004c4, 0xbb02cc01b004c4, 0xb902dc019005c4, 0xbb02dc01b005c4, 0xbd02ec01d006c4, 0xcb030400b00044, 0xcd030400d00044, 0xd7030401700044, 0xd9030401900044, 0xdb030401b00044, 0xc7030c007000c4, 0xc9030c009000c4, 0xcd030c00d000c4, 0xcf030c00f000c4, 0xd3030c013000c4, 0xc7031400700144, 0xc9031400900144, 0xcd031400d00144, 0xd1031401100144, 0xd5031401500144, 0xd9031401900144, 0xdb031401b00144, 0xcb031c00b001c4, 0xcf031c00f001c4, 0xd7031c017001c4, 0xdb031c01b001c4, 0xcb032400b00244, 0xd1032401100244, 0xd3032401300244]
private def coreWords_4 : List Nat := [0xd7032401700244, 0xd5032c015002c4, 0xd7032c017002c4, 0xd3033401300344, 0xdb033401b00344, 0xd1033c011003c4, 0xd3033c013003c4, 0xd5033c015003c4, 0xd7033c017003c4, 0xd3034401300444, 0xd5034401500444, 0xdb034401b00444, 0xd7034c017004c4, 0xdb034c01b004c4, 0xd9035c019005c4, 0xdb035c01b005c4, 0xdd036c01d006c4, 0xeb038400b00044, 0xed038400d00044, 0xf7038401700044, 0xf9038401900044, 0xfb038401b00044, 0xe7038c007000c4, 0xe9038c009000c4, 0xed038c00d000c4, 0xef038c00f000c4, 0xf3038c013000c4, 0xf9038c019000c4, 0xe7039400700144, 0xe9039400900144, 0xed039400d00144, 0xf1039401100144, 0xf5039401500144, 0xf9039401900144, 0xfb039401b00144, 0xeb039c00b001c4, 0xef039c00f001c4, 0xf5039c015001c4, 0xf7039c017001c4, 0xfb039c01b001c4, 0xeb03a400b00244, 0xf103a401100244, 0xf303a401300244, 0xf703a401700244, 0xf503ac015002c4, 0xf703ac017002c4, 0xf303b401300344, 0xfb03b401b00344, 0xf103bc011003c4, 0xf303bc013003c4, 0xf503bc015003c4, 0xf703bc017003c4, 0xf903bc019003c4, 0xf303c401300444, 0xf503c401500444, 0xfb03c401b00444, 0xfb03cc01b004c4, 0xf903d401900544, 0xf903dc019005c4, 0xfb03dc01b005c4, 0x8b020402b00844, 0x8d020402d00844, 0x97020403700844, 0x99020403900844, 0x9b020403b00844, 0x9d020403d00844, 0x9f020403f00844, 0x87020c027008c4, 0x89020c029008c4, 0x8d020c02d008c4, 0x8f020c02f008c4, 0x93020c033008c4, 0x99020c039008c4, 0x9d020c03d008c4, 0x9f020c03f008c4, 0x87021402700944, 0x89021402900944, 0x8d021402d00944, 0x91021403100944, 0x95021403500944, 0x99021403900944, 0x9b021403b00944, 0x9f021403f00944, 0x8b021c02b009c4, 0x8f021c02f009c4, 0x95021c035009c4, 0x97021c037009c4, 0x9b021c03b009c4, 0x9f021c03f009c4, 0x8b022402b00a44, 0x91022403100a44, 0x93022403300a44, 0x97022403700a44, 0x9d022403d00a44, 0x9f022403f00a44, 0x95022c03500ac4, 0x97022c03700ac4, 0x9d022c03d00ac4, 0x9f022c03f00ac4, 0x93023403300b44, 0x99023403900b44, 0x9b023403b00b44, 0x9f023403f00b44, 0x91023c03100bc4, 0x93023c03300bc4, 0x95023c03500bc4, 0x97023c03700bc4, 0x99023c03900bc4, 0x93024403300c44, 0x95024403500c44, 0x9b024403b00c44, 0x9d024403d00c44, 0x97024c03700cc4, 0x9b024c03b00cc4, 0x99025403900d44, 0x9d025403d00d44, 0x99025c03900dc4, 0x9b025c03b00dc4, 0x9d026403d00e44, 0x9d026c03d00ec4]
private def coreWords_5 : List Nat := [0xcb030402b00844, 0xd7030403700844, 0xd9030403900844, 0xdb030403b00844, 0xdd030403d00844, 0xdf030403f00844, 0xc7030c027008c4, 0xcf030c02f008c4, 0xd3030c033008c4, 0xc7031402700944, 0xc9031402900944, 0xd1031403100944, 0xd5031403500944, 0xd9031403900944, 0xdb031403b00944, 0xdf031403f00944, 0xcb031c02b009c4, 0xcf031c02f009c4, 0xd7031c037009c4, 0xdb031c03b009c4, 0xdf031c03f009c4, 0xcb032402b00a44, 0xd1032403100a44, 0xd3032403300a44, 0xd7032403700a44, 0xdd032403d00a44, 0xdf032403f00a44, 0xdd032c03d00ac4, 0xd3033403300b44, 0xd9033403900b44, 0xdb033403b00b44, 0xd3033c03300bc4, 0xd5033c03500bc4, 0xd7033c03700bc4, 0xd9033c03900bc4, 0xd3034403300c44, 0xd5034403500c44, 0xd7034c03700cc4, 0xdb034c03b00cc4, 0xdd035403d00d44, 0xd9035c03900dc4, 0xdb035c03b00dc4, 0xdd036403d00e44, 0xdd036c03d00ec4, 0xeb038402b00844, 0xed038402d00844, 0xf7038403700844, 0xf9038403900844, 0xfb038403b00844, 0xfd038403d00844, 0xff038403f00844, 0xe7038c027008c4, 0xe9038c029008c4, 0xed038c02d008c4, 0xef038c02f008c4, 0xf3038c033008c4, 0xf9038c039008c4, 0xfd038c03d008c4, 0xe7039402700944, 0xe9039402900944, 0xed039402d00944, 0xf1039403100944, 0xf5039403500944, 0xf9039403900944, 0xfb039403b00944, 0xeb039c02b009c4, 0xf5039c035009c4, 0xf7039c037009c4, 0xfb039c03b009c4, 0xeb03a402b00a44, 0xf103a403100a44, 0xf303a403300a44, 0xf703a403700a44, 0xfd03a403d00a44, 0xf503ac03500ac4, 0xf703ac03700ac4, 0xfd03ac03d00ac4, 0xf303b403300b44, 0xf903b403900b44, 0xfb03b403b00b44, 0xf103bc03100bc4, 0xf303bc03300bc4, 0xf503bc03500bc4, 0xf703bc03700bc4, 0xf303c403300c44, 0xf503c403500c44, 0xfb03c403b00c44, 0xfd03c403d00c44, 0xf703cc03700cc4, 0xfb03cc03b00cc4, 0xf903d403900d44, 0xfd03d403d00d44, 0xf903dc03900dc4, 0xfb03dc03b00dc4, 0xfd03e403d00e44, 0xfd03ec03d00ec4, 0x97020405701044, 0x99020405901044, 0x9b020405b01044, 0x9d020405d01044, 0x9f020405f01044, 0x8d020c04d010c4, 0x93020c053010c4, 0x99020c059010c4, 0x9d020c05d010c4, 0x9f020c05f010c4, 0x87021404701144, 0x89021404901144, 0x8d021404d01144, 0x91021405101144, 0x95021405501144, 0x99021405901144, 0x9b021405b01144, 0x9f021405f01144, 0x8b021c04b011c4, 0x8f021c04f011c4, 0x95021c055011c4, 0x97021c057011c4, 0x9b021c05b011c4, 0x9f021c05f011c4]
private def coreWords_6 : List Nat := [0x91022405101244, 0x93022405301244, 0x97022405701244, 0x9d022405d01244, 0x9f022405f01244, 0x95022c055012c4, 0x97022c057012c4, 0x9d022c05d012c4, 0x9f022c05f012c4, 0x93023405301344, 0x99023405901344, 0x9b023405b01344, 0x9f023405f01344, 0x91023c051013c4, 0x93023c053013c4, 0x95023c055013c4, 0x97023c057013c4, 0x99023c059013c4, 0x93024405301444, 0x95024405501444, 0x9b024405b01444, 0x9d024405d01444, 0x97024c057014c4, 0x9b024c05b014c4, 0x99025405901544, 0x9d025405d01544, 0x99025c059015c4, 0x9b025c05b015c4, 0x9d026405d01644, 0x9d026c05d016c4, 0xad028404d01044, 0xb9028405901044, 0xbd028405d01044, 0xbf028405f01044, 0xb3028c053010c4, 0xbd028c05d010c4, 0xb5029c055011c4, 0xb7029c057011c4, 0xbf029c05f011c4, 0xb702a405701244, 0xbf02a405f01244, 0xb702ac057012c4, 0xbd02ac05d012c4, 0xbf02ac05f012c4, 0xb902b405901344, 0xbb02b405b01344, 0xbf02b405f01344, 0xb502c405501444, 0xbd02c405d01444, 0xb702cc057014c4, 0xb902d405901544, 0xb902dc059015c4, 0xeb038404b01044, 0xed038404d01044, 0xf7038405701044, 0xf9038405901044, 0xfb038405b01044, 0xfd038405d01044, 0xff038405f01044, 0xed038c04d010c4, 0xef038c04f010c4, 0xf3038c053010c4, 0xf9038c059010c4, 0xfd038c05d010c4, 0xff038c05f010c4, 0xe7039404701144, 0xe9039404901144, 0xf1039405101144, 0xf5039405501144, 0xf9039405901144, 0xfb039405b01144, 0xff039405f01144, 0xeb039c04b011c4, 0xef039c04f011c4, 0xf5039c055011c4, 0xf7039c057011c4, 0xfb039c05b011c4, 0xff039c05f011c4, 0xeb03a404b01244, 0xf103a405101244, 0xf303a405301244, 0xfd03a405d01244, 0xff03a405f01244, 0xf503ac055012c4, 0xf703ac057012c4, 0xfd03ac05d012c4, 0xff03ac05f012c4, 0xf303b405301344, 0xf903b405901344, 0xfb03b405b01344, 0xff03b405f01344, 0xf103bc051013c4, 0xf303bc053013c4, 0xf503bc055013c4, 0xf703bc057013c4, 0xf903bc059013c4, 0xf303c405301444, 0xf503c405501444, 0xfb03c405b01444, 0xfd03c405d01444, 0xf703cc057014c4, 0xfb03cc05b014c4, 0xf903d405901544, 0xfd03d405d01544, 0xfb03dc05b015c4, 0xfd03e405d01644, 0xfd03ec05d016c4, 0x97020407701844, 0x99020407901844, 0x9b020407b01844, 0x9d020407d01844, 0x9f020407f01844, 0x8f020c06f018c4, 0x93020c073018c4, 0x99020c079018c4, 0x9d020c07d018c4, 0x9f020c07f018c4, 0x91021407101944, 0x95021407501944, 0x99021407901944]
private def coreWords_7 : List Nat := [0x9b021407b01944, 0x9f021407f01944, 0x8f021c06f019c4, 0x95021c075019c4, 0x97021c077019c4, 0x9b021c07b019c4, 0x9f021c07f019c4, 0x91022407101a44, 0x93022407301a44, 0x97022407701a44, 0x9d022407d01a44, 0x9f022407f01a44, 0x95022c07501ac4, 0x97022c07701ac4, 0x9d022c07d01ac4, 0x9f022c07f01ac4, 0x93023407301b44, 0x99023407901b44, 0x9b023407b01b44, 0x9f023407f01b44, 0x91023c07101bc4, 0x93023c07301bc4, 0x95023c07501bc4, 0x97023c07701bc4, 0x99023c07901bc4, 0x93024407301c44, 0x95024407501c44, 0x9b024407b01c44, 0x9d024407d01c44, 0x97024c07701cc4, 0x9b024c07b01cc4, 0x99025407901d44, 0x9d025407d01d44, 0x99025c07901dc4, 0x9b025c07b01dc4, 0x9d026407d01e44, 0x9d026c07d01ec4, 0xb7028407701844, 0xb9028407901844, 0xbb028407b01844, 0xbd028407d01844, 0xbf028407f01844, 0xaf028c06f018c4, 0xb3028c073018c4, 0xb9028c079018c4, 0xbd028c07d018c4, 0xbf028c07f018c4, 0xb1029407101944, 0xb5029407501944, 0xb9029407901944, 0xbb029407b01944, 0xbf029407f01944, 0xaf029c06f019c4, 0xb5029c075019c4, 0xb7029c077019c4, 0xbb029c07b019c4, 0xbf029c07f019c4, 0xb102a407101a44, 0xb302a407301a44, 0xb702a407701a44, 0xbd02a407d01a44, 0xbf02a407f01a44, 0xb502ac07501ac4, 0xb702ac07701ac4, 0xbd02ac07d01ac4, 0xbf02ac07f01ac4, 0xb302b407301b44, 0xb902b407901b44, 0xbb02b407b01b44, 0xbf02b407f01b44, 0xb102bc07101bc4, 0xb302bc07301bc4, 0xb502bc07501bc4, 0xb702bc07701bc4, 0xb902bc07901bc4, 0xb302c407301c44, 0xb502c407501c44, 0xbb02c407b01c44, 0xbd02c407d01c44, 0xb702cc07701cc4, 0xbb02cc07b01cc4, 0xb902d407901d44, 0xbd02d407d01d44, 0xb902dc07901dc4, 0xbb02dc07b01dc4, 0xbd02e407d01e44, 0xbd02ec07d01ec4, 0xd7030407701844, 0xd9030407901844, 0xdb030407b01844, 0xdd030407d01844, 0xdf030407f01844, 0xcf030c06f018c4, 0xd3030c073018c4, 0xd9030c079018c4, 0xdd030c07d018c4, 0xdf030c07f018c4, 0xd1031407101944, 0xd5031407501944, 0xd9031407901944, 0xdb031407b01944, 0xdf031407f01944, 0xcf031c06f019c4, 0xd5031c075019c4, 0xd7031c077019c4, 0xdb031c07b019c4, 0xdf031c07f019c4, 0xd1032407101a44, 0xd3032407301a44, 0xd7032407701a44, 0xdd032407d01a44, 0xdf032407f01a44, 0xd5032c07501ac4, 0xd7032c07701ac4, 0xdd032c07d01ac4, 0xdf032c07f01ac4, 0xd3033407301b44, 0xd9033407901b44, 0xdb033407b01b44, 0xdf033407f01b44]
private def coreWords_8 : List Nat := [0xd1033c07101bc4, 0xd3033c07301bc4, 0xd5033c07501bc4, 0xd7033c07701bc4, 0xd9033c07901bc4, 0xd3034407301c44, 0xd5034407501c44, 0xdb034407b01c44, 0xdd034407d01c44, 0xd7034c07701cc4, 0xdb034c07b01cc4, 0xd9035407901d44, 0xdd035407d01d44, 0xd9035c07901dc4, 0xdb035c07b01dc4, 0xdd036407d01e44, 0xdd036c07d01ec4, 0x240088020001000200006, 0x300088020004000200006, 0x340088020005000200006, 0x2e0090020003800400006, 0x320090020004800400006, 0x280098020002000600006, 0x300098020004000600006, 0x320098020004800600006, 0x2e00a0020003800800006, 0x3400a0020005000800006, 0x3400c8020005001200006, 0x2a0090022002800400086, 0x360090022005800400086, 0x3000a8022004000a00086, 0x3a00a8022006800a00086, 0x3600c0022005801000086, 0x3600d0022005801400086, 0x3a00d0022006801400086, 0x2e00a8024003800a00106, 0x3200a8024004800a00106, 0x3c00b8024007000e00106, 0x3c00c8024007001200106, 0x3c00d8024007001600106, 0x2c00a0026003000800186, 0x3800a0026006000800186, 0x3000b0026004000c00186, 0x3c00b0026007000c00186, 0x3800c0026006001000186, 0x3800c8026006001200186, 0x3c00c8026007001200186, 0x2e00b0028003800c00206, 0x3400b0028005000c00206, 0x3a00b8028006800e00206, 0x3a00d0028006801400206, 0x3a00e0028006801800206, 0x2e00b002a003800c00286, 0x3000b002a004000c00286, 0x3a00b802a006800e00286, 0x3800c002a006001000286, 0x3800c802a006001200286, 0x3a00e002a006801800286, 0x3c00b802c007000e00306, 0x3600c002c005801000306, 0x3600d002c005801400306, 0x3c00d802c007001600306, 0x3e00e802e007801a00386, 0x3e00f002e007801c00386, 0x3e00d8030007801600406, 0x3e00e0030007801800406, 0x3e00d0032007801400486, 0x3e00e0032007801800486, 0x3e00f0032007801c00486, 0x3e00d8034007801600506, 0x3e00e8034007801a00506, 0x3e00f0036007801c00586, 0x3e00e8038007801a00606, 0x440108040001000200006, 0x500108040004000200006, 0x540108040005000200006, 0x4e0110040003800400006, 0x520110040004800400006, 0x480118040002000600006, 0x500118040004000600006, 0x520118040004800600006, 0x4e0120040003800800006, 0x540120040005000800006, 0x540148040005001200006, 0x4a0110042002800400086, 0x560110042005800400086, 0x500128042004000a00086, 0x5a0128042006800a00086, 0x560140042005801000086, 0x560150042005801400086, 0x5a0150042006801400086, 0x4e0128044003800a00106, 0x520128044004800a00106, 0x5c0138044007000e00106, 0x5c0148044007001200106, 0x5c0158044007001600106, 0x4c0120046003000800186, 0x580120046006000800186, 0x500130046004000c00186, 0x5c0130046007000c00186, 0x580140046006001000186, 0x580148046006001200186, 0x5c0148046007001200186, 0x4e0130048003800c00206, 0x540130048005000c00206, 0x5a0138048006800e00206, 0x5a0150048006801400206, 0x5a0160048006801800206, 0x4e013004a003800c00286, 0x50013004a004000c00286, 0x5a013804a006800e00286, 0x58014004a006001000286, 0x58014804a006001200286, 0x5a016004a006801800286, 0x5c013804c007000e00306, 0x56014004c005801000306, 0x56015004c005801400306, 0x5c015804c007001600306, 0x5e016804e007801a00386, 0x5e0158050007801600406]
private def coreWords_9 : List Nat := [0x5e0160050007801800406, 0x5e0150052007801400486, 0x5e0160052007801800486, 0x5e0158054007801600506, 0x5e0168054007801a00506, 0x5e0168058007801a00606, 0x640188060001000200006, 0x700188060004000200006, 0x740188060005000200006, 0x6e0190060003800400006, 0x720190060004800400006, 0x680198060002000600006, 0x700198060004000600006, 0x720198060004800600006, 0x6e01a0060003800800006, 0x7401a0060005000800006, 0x7401c8060005001200006, 0x6a0190062002800400086, 0x760190062005800400086, 0x7001a8062004000a00086, 0x7a01a8062006800a00086, 0x7601c0062005801000086, 0x7601d0062005801400086, 0x7a01d0062006801400086, 0x6e01a8064003800a00106, 0x7201a8064004800a00106, 0x7c01b8064007000e00106, 0x7c01c8064007001200106, 0x7c01d8064007001600106, 0x6c01a0066003000800186, 0x7801a0066006000800186, 0x7001b0066004000c00186, 0x7c01b0066007000c00186, 0x7801c0066006001000186, 0x7801c8066006001200186, 0x7c01c8066007001200186, 0x6e01b0068003800c00206, 0x7401b0068005000c00206, 0x7a01b8068006800e00206, 0x7a01d0068006801400206, 0x7a01e0068006801800206, 0x6e01b006a003800c00286, 0x7001b006a004000c00286, 0x7a01b806a006800e00286, 0x7801c006a006001000286, 0x7801c806a006001200286, 0x7a01e006a006801800286, 0x7c01b806c007000e00306, 0x7601c006c005801000306, 0x7601d006c005801400306, 0x7c01d806c007001600306, 0x840208080001000200006, 0x900208080004000200006, 0x940208080005000200006, 0x8e0210080003800400006, 0x920210080004800400006, 0x880218080002000600006, 0x900218080004000600006, 0x920218080004800600006, 0x8e0220080003800800006, 0x940220080005000800006, 0x940248080005001200006, 0x8a0210082002800400086, 0x960210082005800400086, 0x900228082004000a00086, 0x9a0228082006800a00086, 0x960240082005801000086, 0x960250082005801400086, 0x9a0250082006801400086, 0x8e0228084003800a00106, 0x920228084004800a00106, 0x9c0238084007000e00106, 0x9c0248084007001200106, 0x9c0258084007001600106, 0x8c0220086003000800186, 0x980220086006000800186, 0x900230086004000c00186, 0x9c0230086007000c00186, 0x980240086006001000186, 0x980248086006001200186, 0x9c0248086007001200186, 0x8e0230088003800c00206, 0x940230088005000c00206, 0x9a0238088006800e00206, 0x9a0250088006801400206, 0x9a0260088006801800206, 0x8e023008a003800c00286, 0x90023008a004000c00286, 0x9a023808a006800e00286, 0x98024008a006001000286, 0x98024808a006001200286, 0x9a026008a006801800286, 0x9c023808c007000e00306, 0x96024008c005801000306, 0x96025008c005801400306, 0x9c025808c007001600306, 0x9e026808e007801a00386, 0x9e027008e007801c00386, 0x9e0258090007801600406, 0x9e0260090007801800406, 0x9e0250092007801400486, 0x9e0260092007801800486, 0x9e0270092007801c00486, 0x9e0258094007801600506, 0x9e0268094007801a00506, 0x9e0270096007801c00586, 0x9e0268098007801a00606, 0x440108040009002200806, 0x50010804000c002200806, 0x54010804000d002200806, 0x4e011004000b802400806, 0x52011004000c802400806, 0x48011804000a002600806, 0x50011804000c002600806, 0x52011804000c802600806, 0x4e012004000b802800806, 0x54012004000d002800806, 0x54014804000d003200806, 0x4a011004200a802400886, 0x56011004200d802400886]
private def coreWords_10 : List Nat := [0x50012804200c002a00886, 0x5a012804200e802a00886, 0x56014004200d803000886, 0x56015004200d803400886, 0x5a015004200e803400886, 0x4e012804400b802a00906, 0x52012804400c802a00906, 0x5c013804400f002e00906, 0x5c014804400f003200906, 0x5c015804400f003600906, 0x4c012004600b002800986, 0x58012004600e002800986, 0x50013004600c002c00986, 0x5c013004600f002c00986, 0x58014004600e003000986, 0x58014804600e003200986, 0x5c014804600f003200986, 0x4e013004800b802c00a06, 0x54013004800d002c00a06, 0x5a013804800e802e00a06, 0x5a015004800e803400a06, 0x5a016004800e803800a06, 0x4e013004a00b802c00a86, 0x50013004a00c002c00a86, 0x5a013804a00e802e00a86, 0x58014004a00e003000a86, 0x58014804a00e003200a86, 0x5a016004a00e803800a86, 0x5c013804c00f002e00b06, 0x56014004c00d803000b06, 0x56015004c00d803400b06, 0x5c015804c00f003600b06, 0x5e016804e00f803a00b86, 0x5e015805000f803600c06, 0x5e016005000f803800c06, 0x5e015005200f803400c86, 0x5e016005200f803800c86, 0x5e015805400f803600d06, 0x5e016805400f803a00d06, 0x5e016805800f803a00e06, 0x640188060009002200806, 0x70018806000c002200806, 0x74018806000d002200806, 0x6e019006000b802400806, 0x72019006000c802400806, 0x68019806000a002600806, 0x70019806000c002600806, 0x72019806000c802600806, 0x6e01a006000b802800806, 0x7401a006000d002800806, 0x7401c806000d003200806, 0x6a019006200a802400886, 0x76019006200d802400886, 0x7001a806200c002a00886, 0x7a01a806200e802a00886, 0x7601c006200d803000886, 0x7601d006200d803400886, 0x7a01d006200e803400886, 0x6e01a806400b802a00906, 0x7201a806400c802a00906, 0x7c01b806400f002e00906, 0x7c01c806400f003200906, 0x7c01d806400f003600906, 0x6c01a006600b002800986, 0x7801a006600e002800986, 0x7001b006600c002c00986, 0x7c01b006600f002c00986, 0x7801c006600e003000986, 0x7801c806600e003200986, 0x7c01c806600f003200986, 0x6e01b006800b802c00a06, 0x7401b006800d002c00a06, 0x7a01b806800e802e00a06, 0x7a01d006800e803400a06, 0x7a01e006800e803800a06, 0x6e01b006a00b802c00a86, 0x7001b006a00c002c00a86, 0x7a01b806a00e802e00a86, 0x7801c006a00e003000a86, 0x7801c806a00e003200a86, 0x7a01e006a00e803800a86, 0x7c01b806c00f002e00b06, 0x7601c006c00d803000b06, 0x7601d006c00d803400b06, 0x7c01d806c00f003600b06, 0xb002880a000c002200806, 0xb202900a000c802400806, 0xa802980a000a002600806, 0xb002980a000c002600806, 0xb202980a000c802600806, 0xae02a00a000b802800806, 0xb402c80a000d003200806, 0xaa02900a200a802400886, 0xb602900a200d802400886, 0xb002a80a200c002a00886, 0xb602c00a200d803000886, 0xb602d00a200d803400886, 0xae02a80a400b802a00906, 0xb202a80a400c802a00906, 0xbc02b80a400f002e00906, 0xbc02c80a400f003200906, 0xbc02d80a400f003600906, 0xac02a00a600b002800986, 0xb802a00a600e002800986, 0xb002b00a600c002c00986, 0xbc02b00a600f002c00986, 0xb802c00a600e003000986, 0xb802c80a600e003200986, 0xbc02c80a600f003200986, 0xb402b00a800d002c00a06, 0xb002b00aa00c002c00a86, 0xb602c00ac00d803000b06, 0xb602d00ac00d803400b06, 0xbc02d80ac00f003600b06, 0xbe02f00ae00f803c00b86, 0xbe02d80b000f803600c06, 0xbe02d00b200f803400c86, 0xbe02f00b600f803c00d86, 0x640188060011004201006, 0x700188060014004201006]
private def coreWords_11 : List Nat := [0x740188060015004201006, 0x6e0190060013804401006, 0x720190060014804401006, 0x680198060012004601006, 0x700198060014004601006, 0x720198060014804601006, 0x6e01a0060013804801006, 0x7401a0060015004801006, 0x7401c8060015005201006, 0x6a0190062012804401086, 0x760190062015804401086, 0x7001a8062014004a01086, 0x7a01a8062016804a01086, 0x7601c0062015805001086, 0x7601d0062015805401086, 0x7a01d0062016805401086, 0x6e01a8064013804a01106, 0x7201a8064014804a01106, 0x7c01b8064017004e01106, 0x7c01c8064017005201106, 0x7c01d8064017005601106, 0x6c01a0066013004801186, 0x7801a0066016004801186, 0x7001b0066014004c01186, 0x7c01b0066017004c01186, 0x7801c0066016005001186, 0x7801c8066016005201186, 0x7c01c8066017005201186, 0x6e01b0068013804c01206, 0x7401b0068015004c01206, 0x7a01b8068016804e01206, 0x7a01d0068016805401206, 0x7a01e0068016805801206, 0x6e01b006a013804c01286, 0x7001b006a014004c01286, 0x7a01b806a016804e01286, 0x7801c006a016005001286, 0x7801c806a016005201286, 0x7a01e006a016805801286, 0x7c01b806c017004e01306, 0x7601c006c015805001306, 0x7601d006c015805401306, 0x7c01d806c017005601306, 0xc403080c0011004201006, 0xd003080c0014004201006, 0xd403080c0015004201006, 0xce03100c0013804401006, 0xd203100c0014804401006, 0xc803180c0012004601006, 0xd003180c0014004601006, 0xd203180c0014804601006, 0xce03200c0013804801006, 0xd403200c0015004801006, 0xd403480c0015005201006, 0xca03100c2012804401086, 0xd603100c2015804401086, 0xd003280c2014004a01086, 0xda03280c2016804a01086, 0xd603400c2015805001086, 0xd603500c2015805401086, 0xda03500c2016805401086, 0xce03280c4013804a01106, 0xd203280c4014804a01106, 0xdc03380c4017004e01106, 0xdc03480c4017005201106, 0xdc03580c4017005601106, 0xcc03200c6013004801186, 0xd003300c6014004c01186, 0xdc03300c6017004c01186, 0xd803480c6016005201186, 0xdc03480c6017005201186, 0xce03300c8013804c01206, 0xd403300c8015004c01206, 0xda03380c8016804e01206, 0xda03500c8016805401206, 0xda03600c8016805801206, 0xce03300ca013804c01286, 0xd003300ca014004c01286, 0xda03380ca016804e01286, 0xd803400ca016005001286, 0xd803480ca016005201286, 0xda03600ca016805801286, 0xdc03380cc017004e01306, 0xd603500cc015805401306, 0xdc03580cc017005601306, 0xde03680ce017805a01386, 0xde03500d2017805401486, 0xde03680d4017805a01506, 0xde03680d8017805a01606, 0xe403880e0019006201806, 0xf003880e001c006201806, 0xf403880e001d006201806, 0xee03900e001b806401806, 0xf203900e001c806401806, 0xe803980e001a006601806, 0xf003980e001c006601806, 0xf203980e001c806601806, 0xee03a00e001b806801806, 0xf403a00e001d006801806, 0xf403c80e001d007201806, 0xea03900e201a806401886, 0xf603900e201d806401886, 0xf003a80e201c006a01886, 0xfa03a80e201e806a01886, 0xf603c00e201d807001886, 0xf603d00e201d807401886, 0xfa03d00e201e807401886, 0xee03a80e401b806a01906, 0xf203a80e401c806a01906, 0xfc03b80e401f006e01906, 0xfc03c80e401f007201906, 0xfc03d80e401f007601906, 0xec03a00e601b006801986, 0xf803a00e601e006801986, 0xf003b00e601c006c01986, 0xfc03b00e601f006c01986, 0xf803c00e601e007001986, 0xf803c80e601e007201986, 0xfc03c80e601f007201986, 0xee03b00e801b806c01a06]
private def coreWords_12 : List Nat := [0xf403b00e801d006c01a06, 0xfa03b80e801e806e01a06, 0xfa03d00e801e807401a06, 0xfa03e00e801e807801a06, 0xee03b00ea01b806c01a86, 0xf003b00ea01c006c01a86, 0xfa03b80ea01e806e01a86, 0xf803c00ea01e007001a86, 0xf803c80ea01e007201a86, 0xfa03e00ea01e807801a86, 0xfc03b80ec01f006e01b06, 0xf603c00ec01d807001b06, 0xf603d00ec01d807401b06, 0xfc03d80ec01f007601b06, 0xa402880a0021008202006, 0xb002880a0024008202006, 0xb402880a0025008202006, 0xae02900a0023808402006, 0xb202900a0024808402006, 0xa802980a0022008602006, 0xb002980a0024008602006, 0xb202980a0024808602006, 0xae02a00a0023808802006, 0xb402a00a0025008802006, 0xb402c80a0025009202006, 0xaa02900a2022808402086, 0xb602900a2025808402086, 0xb002a80a2024008a02086, 0xba02a80a2026808a02086, 0xb602c00a2025809002086, 0xb602d00a2025809402086, 0xba02d00a2026809402086, 0xae02a80a4023808a02106, 0xb202a80a4024808a02106, 0xbc02b80a4027008e02106, 0xbc02c80a4027009202106, 0xbc02d80a4027009602106, 0xac02a00a6023008802186, 0xb802a00a6026008802186, 0xb002b00a6024008c02186, 0xbc02b00a6027008c02186, 0xb802c00a6026009002186, 0xb802c80a6026009202186, 0xbc02c80a6027009202186, 0xae02b00a8023808c02206, 0xb402b00a8025008c02206, 0xba02b80a8026808e02206, 0xba02d00a8026809402206, 0xba02e00a8026809802206, 0xae02b00aa023808c02286, 0xb002b00aa024008c02286, 0xba02b80aa026808e02286, 0xb802c00aa026009002286, 0xb802c80aa026009202286, 0xba02e00aa026809802286, 0xbc02b80ac027008e02306, 0xb602c00ac025809002306, 0xb602d00ac025809402306, 0xbc02d80ac027009602306, 0xbe02d80b0027809602406, 0xbe02e00b0027809802406, 0xbe02d00b2027809402486, 0xbe02e00b2027809802486, 0xbe02f00b2027809c02486, 0xbe02d80b4027809602506, 0xbe02e80b4027809a02506, 0xbe02f00b6027809c02586, 0xc403080c0021008202006, 0xd003080c0024008202006, 0xd403080c0025008202006, 0xce03100c0023808402006, 0xd203100c0024808402006, 0xc803180c0022008602006, 0xd003180c0024008602006, 0xd203180c0024808602006, 0xce03200c0023808802006, 0xd403200c0025008802006, 0xd403480c0025009202006, 0xca03100c2022808402086, 0xd603100c2025808402086, 0xd003280c2024008a02086, 0xda03280c2026808a02086, 0xd603400c2025809002086, 0xd603500c2025809402086, 0xda03500c2026809402086, 0xce03280c4023808a02106, 0xd203280c4024808a02106, 0xdc03380c4027008e02106, 0xdc03480c4027009202106, 0xdc03580c4027009602106, 0xcc03200c6023008802186, 0xd803200c6026008802186, 0xd003300c6024008c02186, 0xdc03300c6027008c02186, 0xd803400c6026009002186, 0xd803480c6026009202186, 0xdc03480c6027009202186, 0xce03300c8023808c02206, 0xd403300c8025008c02206, 0xda03380c8026808e02206, 0xda03500c8026809402206, 0xda03600c8026809802206, 0xce03300ca023808c02286, 0xd003300ca024008c02286, 0xda03380ca026808e02286, 0xd803400ca026009002286, 0xd803480ca026009202286, 0xda03600ca026809802286, 0xd603400cc025809002306, 0xd603500cc025809402306, 0xdc03580cc027009602306, 0xde03580d0027809602406, 0xde03600d0027809802406, 0xde03500d2027809402486, 0xde03600d2027809802486, 0xde03700d2027809c02486, 0xde03580d4027809602506, 0xde03680d4027809a02506, 0xde03700d6027809c02586, 0xe403880e0021008202006]
private def coreWords_13 : List Nat := [0xf003880e0024008202006, 0xf403880e0025008202006, 0xee03900e0023808402006, 0xf203900e0024808402006, 0xe803980e0022008602006, 0xf003980e0024008602006, 0xf203980e0024808602006, 0xee03a00e0023808802006, 0xf403a00e0025008802006, 0xf403c80e0025009202006, 0xea03900e2022808402086, 0xf603900e2025808402086, 0xf003a80e2024008a02086, 0xfa03a80e2026808a02086, 0xf603c00e2025809002086, 0xf603d00e2025809402086, 0xfa03d00e2026809402086, 0xee03a80e4023808a02106, 0xf203a80e4024808a02106, 0xfc03b80e4027008e02106, 0xfc03c80e4027009202106, 0xfc03d80e4027009602106, 0xec03a00e6023008802186, 0xf803a00e6026008802186, 0xf003b00e6024008c02186, 0xfc03b00e6027008c02186, 0xf803c00e6026009002186, 0xf803c80e6026009202186, 0xfc03c80e6027009202186, 0xee03b00e8023808c02206, 0xf403b00e8025008c02206, 0xfa03b80e8026808e02206, 0xfa03d00e8026809402206, 0xfa03e00e8026809802206, 0xee03b00ea023808c02286, 0xf003b00ea024008c02286, 0xfa03b80ea026808e02286, 0xf803c00ea026009002286, 0xf803c80ea026009202286, 0xfa03e00ea026809802286, 0xfc03b80ec027008e02306, 0xf603c00ec025809002306, 0xf603d00ec025809402306, 0xfc03d80ec027009602306, 0xfe03e80ee027809a02386, 0xfe03d80f0027809602406, 0xfe03e00f0027809802406, 0xfe03d00f2027809402486, 0xfe03e00f2027809802486, 0xfe03f00f2027809c02486, 0xfe03d80f4027809602506, 0xfe03e80f4027809a02506, 0xfe03f00f6027809c02586, 0xc403080c002900a202806, 0xd003080c002c00a202806, 0xce03100c002b80a402806, 0xd203100c002c80a402806, 0xc803180c002a00a602806, 0xd003180c002c00a602806, 0xd203180c002c80a602806, 0xce03200c002b80a802806, 0xd403200c002d00a802806, 0xd403480c002d00b202806, 0xca03100c202a80a402886, 0xd603100c202d80a402886, 0xd003280c202c00aa02886, 0xda03280c202e80aa02886, 0xd603400c202d80b002886, 0xd603500c202d80b402886, 0xda03500c202e80b402886, 0xce03280c402b80aa02906, 0xd203280c402c80aa02906, 0xdc03380c402f00ae02906, 0xdc03480c402f00b202906, 0xdc03580c402f00b602906, 0xcc03200c602b00a802986, 0xd803200c602e00a802986, 0xd003300c602c00ac02986, 0xdc03300c602f00ac02986, 0xd803400c602e00b002986, 0xd803480c602e00b202986, 0xdc03480c602f00b202986, 0xce03300c802b80ac02a06, 0xd403300c802d00ac02a06, 0xda03380c802e80ae02a06, 0xda03500c802e80b402a06, 0xda03600c802e80b802a06, 0xce03300ca02b80ac02a86, 0xd003300ca02c00ac02a86, 0xda03380ca02e80ae02a86, 0xd803400ca02e00b002a86, 0xd803480ca02e00b202a86, 0xda03600ca02e80b802a86, 0xdc03380cc02f00ae02b06, 0xdc03580cc02f00b602b06, 0xde03680ce02f80ba02b86, 0xde03700ce02f80bc02b86, 0xde03580d002f80b602c06, 0xde03600d002f80b802c06, 0xde03500d202f80b402c86, 0xde03600d202f80b802c86, 0xde03700d202f80bc02c86, 0xde03580d402f80b602d06, 0xde03680d402f80ba02d06, 0xde03700d602f80bc02d86, 0xde03680d802f80ba02e06, 0xe403880e002900a202806, 0xf403880e002d00a202806, 0xee03900e002b80a402806, 0xf203900e002c80a402806, 0xe803980e002a00a602806, 0xf003980e002c00a602806, 0xf203980e002c80a602806, 0xee03a00e002b80a802806, 0xf403a00e002d00a802806, 0xf403c80e002d00b202806, 0xea03900e202a80a402886, 0xf603900e202d80a402886, 0xf003a80e202c00aa02886, 0xfa03a80e202e80aa02886]
private def coreWords_14 : List Nat := [0xf603c00e202d80b002886, 0xf603d00e202d80b402886, 0xfa03d00e202e80b402886, 0xee03a80e402b80aa02906, 0xf203a80e402c80aa02906, 0xfc03b80e402f00ae02906, 0xfc03c80e402f00b202906, 0xfc03d80e402f00b602906, 0xec03a00e602b00a802986, 0xf803a00e602e00a802986, 0xf003b00e602c00ac02986, 0xfc03b00e602f00ac02986, 0xf803c00e602e00b002986, 0xf803c80e602e00b202986, 0xfc03c80e602f00b202986, 0xee03b00e802b80ac02a06, 0xf403b00e802d00ac02a06, 0xfa03b80e802e80ae02a06, 0xfa03d00e802e80b402a06, 0xfa03e00e802e80b802a06, 0xee03b00ea02b80ac02a86, 0xf003b00ea02c00ac02a86, 0xfa03b80ea02e80ae02a86, 0xf803c00ea02e00b002a86, 0xf803c80ea02e00b202a86, 0xfa03e00ea02e80b802a86, 0xfc03b80ec02f00ae02b06, 0xf603c00ec02d80b002b06, 0xf603d00ec02d80b402b06, 0xfc03d80ec02f00b602b06, 0xfe03e80ee02f80ba02b86, 0xfe03f00ee02f80bc02b86, 0xfe03d80f002f80b602c06, 0xfe03e00f002f80b802c06, 0xfe03d00f202f80b402c86, 0xfe03e00f202f80b802c86, 0xfe03f00f202f80bc02c86, 0xfe03d80f402f80b602d06, 0xfe03e80f402f80ba02d06, 0xfe03f00f602f80bc02d86, 0xfe03e80f802f80ba02e06, 0xe403880e003100c203006, 0xee03900e003380c403006, 0xf203900e003480c403006, 0xe803980e003200c603006, 0xf003980e003400c603006, 0xf203980e003480c603006, 0xee03a00e003380c803006, 0xf403a00e003500c803006, 0xf403c80e003500d203006, 0xea03900e203280c403086, 0xf603900e203580c403086, 0xf003a80e203400ca03086, 0xfa03a80e203680ca03086, 0xf603c00e203580d003086, 0xf603d00e203580d403086, 0xfa03d00e203680d403086, 0xee03a80e403380ca03106, 0xf203a80e403480ca03106, 0xfc03b80e403700ce03106, 0xfc03c80e403700d203106, 0xfc03d80e403700d603106, 0xec03a00e603300c803186, 0xf803a00e603600c803186, 0xf003b00e603400cc03186, 0xfc03b00e603700cc03186, 0xf803c00e603600d003186, 0xf803c80e603600d203186, 0xfc03c80e603700d203186, 0xee03b00e803380cc03206, 0xf403b00e803500cc03206, 0xfa03b80e803680ce03206, 0xfa03d00e803680d403206, 0xfa03e00e803680d803206, 0xee03b00ea03380cc03286, 0xf003b00ea03400cc03286, 0xfa03b80ea03680ce03286, 0xf803c00ea03600d003286, 0xf803c80ea03600d203286, 0xfa03e00ea03680d803286, 0xfc03b80ec03700ce03306, 0xf603c00ec03580d003306, 0xf603d00ec03580d403306, 0xfc03d80ec03700d603306, 0xfe03e80ee03780da03386, 0xfe03f00ee03780dc03386, 0xfe03d80f003780d603406, 0xfe03e00f003780d803406, 0xfe03d00f203780d403486, 0xfe03e00f203780d803486, 0xfe03f00f203780dc03486, 0xfe03d80f403780d603506, 0xfe03e80f403780da03506, 0xfe03f00f603780dc03586, 0xfe03e80f803780da03606, 0x420100022008000200006, 0x440100024008000400006, 0x460100026008000600006, 0x480100028008000800006, 0x500100030008001000006, 0x440108024008800400086, 0x4a010802a008800a00086, 0x500108030008801000086, 0x540108034008801400086, 0x560108036008801600086, 0x5a010803a008801a00086, 0x4a011002a009000a00106, 0x4e011002e009000e00106, 0x520110032009001200106, 0x560110036009001600106, 0x5c011003c009001c00106, 0x480118028009800800186, 0x4c011802c009800c00186, 0x500118030009801000186, 0x520118032009801200186, 0x580118038009801800186, 0x5c011803c009801c00186, 0x4c012002c00a000c00206, 0x4e012002e00a000e00206, 0x54012003400a001400206]
private def coreWords_15 : List Nat := [0x58012003800a001800206, 0x5a012003a00a001a00206, 0x4c012802c00a800c00286, 0x50012803000a801000286, 0x52012803200a801200286, 0x58012803800a801800286, 0x5a012803a00a801a00286, 0x4e013002e00b000e00306, 0x50013003000b001000306, 0x54013003400b001400306, 0x56013003600b001600306, 0x5c013003c00b001c00306, 0x5a013803a00b801a00386, 0x5c013803c00b801c00386, 0x5e013803e00b801e00386, 0x56014003600c001600406, 0x58014003800c001800406, 0x5e014003e00c001e00406, 0x54014803400c801400486, 0x5c014803c00c801c00486, 0x5e014803e00c801e00486, 0x5e015003e00d001e00506, 0x5c015803c00d801c00586, 0x5e015803e00d801e00586, 0x5a016003a00e001a00606, 0x5e016003e00e001e00606, 0x5e016803e00e801e00686, 0x5e017003e00f001e00706, 0x620180022008000200006, 0x640180024008000400006, 0x660180026008000600006, 0x680180028008000800006, 0x6e018002e008000e00006, 0x700180030008001000006, 0x720180032008001200006, 0x740180034008001400006, 0x640188024008800400086, 0x6a018802a008800a00086, 0x700188030008801000086, 0x740188034008801400086, 0x760188036008801600086, 0x7a018803a008801a00086, 0x6a019002a009000a00106, 0x6e019002e009000e00106, 0x720190032009001200106, 0x760190036009001600106, 0x7c019003c009001c00106, 0x680198028009800800186, 0x6c019802c009800c00186, 0x700198030009801000186, 0x720198032009801200186, 0x780198038009801800186, 0x7c019803c009801c00186, 0x6c01a002c00a000c00206, 0x6e01a002e00a000e00206, 0x7401a003400a001400206, 0x7801a003800a001800206, 0x7a01a003a00a001a00206, 0x6c01a802c00a800c00286, 0x6e01a802e00a800e00286, 0x7001a803000a801000286, 0x7201a803200a801200286, 0x7801a803800a801800286, 0x7a01a803a00a801a00286, 0x6e01b002e00b000e00306, 0x7001b003000b001000306, 0x7401b003400b001400306, 0x7601b003600b001600306, 0x7c01b003c00b001c00306, 0x7a01b803a00b801a00386, 0x7c01b803c00b801c00386, 0x7801c003800c001800406, 0x7801c803800c801800486, 0x7c01c803c00c801c00486, 0x7601d003600d001600506, 0x7a01d003a00d001a00506, 0x7c01d803c00d801c00586, 0x7a01e003a00e001a00606, 0x620180042010000200006, 0x640180044010000400006, 0x660180046010000600006, 0x680180048010000800006, 0x6e018004e010000e00006, 0x700180050010001000006, 0x720180052010001200006, 0x740180054010001400006, 0x640188044010800400086, 0x6a018804a010800a00086, 0x700188050010801000086, 0x740188054010801400086, 0x760188056010801600086, 0x7a018805a010801a00086, 0x6a019004a011000a00106, 0x6e019004e011000e00106, 0x720190052011001200106, 0x760190056011001600106, 0x7c019005c011001c00106, 0x680198048011800800186, 0x6c019804c011800c00186, 0x700198050011801000186, 0x720198052011801200186, 0x780198058011801800186, 0x7c019805c011801c00186, 0x6c01a004c012000c00206, 0x6e01a004e012000e00206, 0x7401a0054012001400206, 0x7801a0058012001800206, 0x7a01a005a012001a00206, 0x6c01a804c012800c00286, 0x6e01a804e012800e00286, 0x7001a8050012801000286, 0x7201a8052012801200286, 0x7801a8058012801800286, 0x7a01a805a012801a00286, 0x6e01b004e013000e00306, 0x7001b0050013001000306, 0x7401b0054013001400306, 0x7601b0056013001600306, 0x7c01b005c013001c00306, 0x7a01b805a013801a00386]
private def coreWords_16 : List Nat := [0x7c01b805c013801c00386, 0x7601c0056014001600406, 0x7801c0058014001800406, 0x7401c8054014801400486, 0x7801c8058014801800486, 0x7c01c805c014801c00486, 0x7601d0056015001600506, 0x7a01d005a015001a00506, 0x7c01d805c015801c00586, 0x7a01e005a016001a00606, 0x620180042010002200806, 0x640180044010002400806, 0x660180046010002600806, 0x680180048010002800806, 0x6e018004e010002e00806, 0x700180050010003000806, 0x720180052010003200806, 0x740180054010003400806, 0x640188044010802400886, 0x6a018804a010802a00886, 0x700188050010803000886, 0x740188054010803400886, 0x760188056010803600886, 0x7a018805a010803a00886, 0x6a019004a011002a00906, 0x6e019004e011002e00906, 0x720190052011003200906, 0x760190056011003600906, 0x680198048011802800986, 0x6c019804c011802c00986, 0x700198050011803000986, 0x720198052011803200986, 0x780198058011803800986, 0x6c01a004c012002c00a06, 0x6e01a004e012002e00a06, 0x7401a0054012003400a06, 0x7801a0058012003800a06, 0x7a01a005a012003a00a06, 0x6c01a804c012802c00a86, 0x6e01a804e012802e00a86, 0x7001a8050012803000a86, 0x7201a8052012803200a86, 0x7801a8058012803800a86, 0x7a01a805a012803a00a86, 0x6e01b004e013002e00b06, 0x7001b0050013003000b06, 0x7401b0054013003400b06, 0x7601b0056013003600b06, 0x7a01b805a013803a00b86, 0x7601c0056014003600c06, 0x7801c0058014003800c06, 0x7401c8054014803400c86, 0x7801c8058014803800c86, 0x7601d0056015003600d06, 0x7a01e005a016003a00e06, 0xc203000a2028008202006, 0xc403000a4028008402006, 0xc603000a6028008602006, 0xc803000a8028008802006, 0xd003000b0028009002006, 0xc403080a4028808402086, 0xca03080aa028808a02086, 0xd003080b0028809002086, 0xd403080b4028809402086, 0xd603080b6028809602086, 0xda03080ba028809a02086, 0xca03100aa029008a02106, 0xd203100b2029009202106, 0xd603100b6029009602106, 0xdc03100bc029009c02106, 0xc803180a8029808802186, 0xcc03180ac029808c02186, 0xd003180b0029809002186, 0xd203180b2029809202186, 0xd803180b8029809802186, 0xdc03180bc029809c02186, 0xcc03200ac02a008c02206, 0xce03200ae02a008e02206, 0xd403200b402a009402206, 0xd803200b802a009802206, 0xda03200ba02a009a02206, 0xcc03280ac02a808c02286, 0xd003280b002a809002286, 0xd803280b802a809802286, 0xda03280ba02a809a02286, 0xce03300ae02b008e02306, 0xd003300b002b009002306, 0xd403300b402b009402306, 0xd603300b602b009602306, 0xdc03300bc02b009c02306, 0xdc03380bc02b809c02386, 0xd603400b602c009602406, 0xd603500b602d009602506, 0xda03500ba02d009a02506, 0xde03500be02d009e02506, 0xdc03580bc02d809c02586, 0xde03580be02d809e02586, 0xde03600be02e009e02606, 0xe203800a2028008202006, 0xe403800a4028008402006, 0xe603800a6028008602006, 0xe803800a8028008802006, 0xf003800b0028009002006, 0xf403800b4028009402006, 0xe403880a4028808402086, 0xea03880aa028808a02086, 0xf003880b0028809002086, 0xf403880b4028809402086, 0xf603880b6028809602086, 0xfa03880ba028809a02086, 0xea03900aa029008a02106, 0xee03900ae029008e02106, 0xf203900b2029009202106, 0xf603900b6029009602106, 0xfc03900bc029009c02106, 0xe803980a8029808802186, 0xec03980ac029808c02186, 0xf003980b0029809002186, 0xf203980b2029809202186, 0xf803980b8029809802186]
private def coreWords_17 : List Nat := [0xfc03980bc029809c02186, 0xec03a00ac02a008c02206, 0xee03a00ae02a008e02206, 0xf403a00b402a009402206, 0xfa03a00ba02a009a02206, 0xec03a80ac02a808c02286, 0xf003a80b002a809002286, 0xf203a80b202a809202286, 0xf803a80b802a809802286, 0xfa03a80ba02a809a02286, 0xf003b00b002b009002306, 0xf403b00b402b009402306, 0xf603b00b602b009602306, 0xfc03b00bc02b009c02306, 0xfa03b80ba02b809a02386, 0xf603c00b602c009602406, 0xf803c00b802c009802406, 0xf403c80b402c809402486, 0xf803c80b802c809802486, 0xfe03c80be02c809e02486, 0xf603d00b602d009602506, 0xfa03d00ba02d009a02506, 0xfe03d00be02d009e02506, 0xfc03d80bc02d809c02586, 0xfe03d80be02d809e02586, 0xfa03e00ba02e009a02606, 0xe203800c2030008202006, 0xe403800c4030008402006, 0xe603800c6030008602006, 0xf003800d0030009002006, 0xf203800d2030009202006, 0xf403800d4030009402006, 0xe403880c4030808402086, 0xea03880ca030808a02086, 0xf003880d0030809002086, 0xf403880d4030809402086, 0xf603880d6030809602086, 0xfa03880da030809a02086, 0xea03900ca031008a02106, 0xee03900ce031008e02106, 0xf203900d2031009202106, 0xf603900d6031009602106, 0xfc03900dc031009c02106, 0xe803980c8031808802186, 0xec03980cc031808c02186, 0xf003980d0031809002186, 0xf203980d2031809202186, 0xf803980d8031809802186, 0xfc03980dc031809c02186, 0xec03a00cc032008c02206, 0xee03a00ce032008e02206, 0xfa03a00da032009a02206, 0xec03a80cc032808c02286, 0xf003a80d0032809002286, 0xf203a80d2032809202286, 0xf803a80d8032809802286, 0xfa03a80da032809a02286, 0xee03b00ce033008e02306, 0xf403b00d4033009402306, 0xf603b00d6033009602306, 0xfc03b00dc033009c02306, 0xfa03b80da033809a02386, 0xfc03b80dc033809c02386, 0xf803c00d8034009802406, 0xfe03c00de034009e02406, 0xf403c80d4034809402486, 0xf803c80d8034809802486, 0xfe03c80de034809e02486, 0xf603d00d6035009602506, 0xfe03d00de035009e02506, 0xfc03d80dc035809c02586, 0xfe03d80de035809e02586, 0xfa03e00da036009a02606, 0xfe03e00de036009e02606, 0xe203800c203000a202806, 0xe403800c403000a402806, 0xe603800c603000a602806, 0xf203800d203000b202806, 0xf403800d403000b402806, 0xe403880c403080a402886, 0xea03880ca03080aa02886, 0xf003880d003080b002886, 0xf403880d403080b402886, 0xf603880d603080b602886, 0xfa03880da03080ba02886, 0xea03900ca03100aa02906, 0xee03900ce03100ae02906, 0xf203900d203100b202906, 0xf603900d603100b602906, 0xfc03900dc03100bc02906, 0xe803980c803180a802986, 0xec03980cc03180ac02986, 0xf003980d003180b002986, 0xf203980d203180b202986, 0xf803980d803180b802986, 0xfc03980dc03180bc02986, 0xec03a00cc03200ac02a06, 0xee03a00ce03200ae02a06, 0xf403a00d403200b402a06, 0xf803a00d803200b802a06, 0xfa03a00da03200ba02a06, 0xec03a80cc03280ac02a86, 0xee03a80ce03280ae02a86, 0xf003a80d003280b002a86, 0xf803a80d803280b802a86, 0xee03b00ce03300ae02b06, 0xf403b00d403300b402b06, 0xf603b00d603300b602b06, 0xfe03b80de03380be02b86, 0xf603c00d603400b602c06, 0xf803c80d803480b802c86, 0xfe03c80de03480be02c86, 0xf603d00d603500b602d06, 0xfa03d00da03500ba02d06, 0xfe03d00de03500be02d06, 0xfc03d80dc03580bc02d86, 0xfe03d80de03580be02d86, 0xfe03e00de03600be02e06, 0xfe03e80de03680be02e86, 0x60010002000004]
private def coreWords_18 : List Nat := [0x62010802200084, 0x64011002400104, 0x66011802600184, 0x68012002800204, 0x6a012802a00284, 0x6c013002c00304, 0x6e013802e00384, 0x70014003000404, 0x72014803200484, 0x74015003400504, 0x76015803600584, 0x78016003800604, 0x7a016803a00684, 0x7c017003c00704, 0x7e017803e00784, 0xe003000a002004, 0xe203080a202084, 0xe403100a402104, 0xe603180a602184, 0xe803200a802204, 0xea03280aa02284, 0xec03300ac02304, 0xee03380ae02384, 0xf003400b002404, 0xf203480b202484, 0xf403500b402504, 0xf603580b602584, 0xf803600b802604, 0xfa03680ba02684, 0xfc03700bc02704, 0xfe03780be02784, 0x5f01f82, 0x1fc05f04003, 0x40405d01f03, 0x101040807c01704, 0x10101f405d04084, 0x40c05b01e83, 0x103041007a01684, 0x10301ec05b04104, 0x41405901e03, 0x105041807801604, 0x10501e405904184, 0x41c05701d83, 0x107042007601584, 0x10701dc05704204, 0x42405501d03, 0x3f01782, 0x5f805e00f83, 0x17c03f05f83, 0x5fc03d01703, 0x17f060005c00f04, 0x17f017403d06004, 0x60403b01683, 0x181060805a00e84, 0x181016c03b06084, 0x60c03901603, 0x183016403906104, 0x61403701583, 0x3f01f82, 0x1fc03f07f03, 0x7f403d01f03, 0x1fd01f403d07f84, 0x7fc03b01e83, 0x1ff080007a00e84, 0x80403901e03, 0x3f01782, 0xae805e00f83, 0x17c03f0ae83, 0xaec03d01703, 0x2bb0af005c00f04, 0x2bb017403d0af04, 0xaf403b01683, 0x2bd0af805a00e84, 0x2bd016c03b0af84, 0xafc03901603, 0x2bf01640390b004, 0xb0403701583, 0x1fc03f0de03, 0x37901f403d0de84, 0x37b0df007a00e84, 0xdf403901e03, 0x1f00f82, 0xfd803e00783, 0xfdc01d00f03, 0x3f70fe003c00704, 0x3f700f401d0fe04, 0xfe401b00e83, 0x3f90fe803a00684, 0x3f900ec01b0fe84, 0xfec01900e03, 0x3fb0ff003800604, 0x3fb00e40190ff04, 0xff401700d83, 0x11d003e00783, 0x47511d803c00704, 0x47500f401d11d84, 0x11dc01b00e83, 0x47700ec01b11e04, 0x11e401900e03, 0x47911e803800604, 0x11ec01700d83, 0x1f01782, 0x15c805e00783, 0x15cc01d01703, 0x1f01f82, 0x1f00f82, 0x3b7003e00783, 0xedd3b7803c00704, 0x3b7c01b00e83, 0xedf00ec01b3b804, 0xee13b8803800604, 0xee100e40193b884, 0x3b8c01700d83, 0x1f02782, 0x4b4809e00783, 0x4b4c01d02703, 0x12d34b5009c00704, 0x12d3027401d4b504, 0x4b5401b02683, 0x12d54b5809a00684]
private def coreWords_19 : List Nat := [0x4b5c01902603, 0x5f2009e00783, 0x5f2401d02703, 0x1f02f82, 0x63180be00783, 0x631c01d02f03, 0x18c763200bc00704, 0x18c702f401d63204, 0x632401b02e83, 0x18c963280ba00684, 0x632c01902e03, 0x18cb63300b800604, 0x633401702d83, 0x18cd63380b600584, 0x633c01502d03, 0x1f03782, 0x6b080de00783, 0x6b0c01d03703, 0x1ac36b100dc00704, 0x1ac3037401d6b104, 0x6b1401b03683, 0x1ac56b180da00684, 0x6b1c01903603, 0x1ac76b200d800604, 0x6b2401703583, 0x1ac9035c0176b284, 0x6b2c01503503, 0x1f03f82, 0x6f000fe00783, 0x6f0401d03f03, 0x1bc16f080fc00704, 0x6f0c01b03e83, 0x1bc36f100fa00684, 0x1bc303ec01b6f104, 0x6f1401903e03, 0x1bc56f180f800604, 0x1bc503e40196f184, 0x6f1c01703d83, 0x1bc76f200f600584, 0x6f2401503d03, 0x1bc96f280f400504, 0x1bc903d40156f284, 0x6f2c01303c83, 0x1bcb03cc0136f304, 0x6f3401103c03, 0x72f80de00783, 0x1cbf73000dc00704, 0x1cc173080da00684, 0x1cc1036c01b73084, 0x730c01903603, 0x1cc373100d800604, 0x1cc3036401973104, 0x731401703583, 0x1cc573180d600584, 0x1cc5035c01773184, 0x731c01503503, 0x76f00fe00783, 0x1dbd76f80fc00704, 0x76fc01b03e83, 0x1dbf77000fa00684, 0x1dc177080f800604, 0x770c01703d83, 0x1dc377100f600584, 0x1dc577180f400504, 0x771c01303c83, 0xa6900fe00783, 0x29a5a6980fc00704, 0x29a7a6a00fa00684, 0xa6a401903e03, 0x1d00682, 0xaa8801c00683, 0x2aa3aa9001c00684, 0xaa9401900583, 0x2aa5aa9801800584, 0x2aa50064017aa984, 0x2aa7aaa001800584, 0x2aa70064017aaa04, 0xaaa401500483, 0x2aa9aaa801400484, 0x2aa90054013aaa84, 0x2aabaab001400484, 0x2aab0054013aab04, 0xaab400d00283, 0x2aadaab800c00284, 0x2aad003400baab84, 0x2aafaac000c00284, 0x2aaf003400baac04, 0xaac400900103, 0x2ab1aac800800104, 0x2ab10024005aac84, 0xaacc00700083, 0x2ab3aad000600084, 0x2ab3001c003aad04, 0x2ab50024005aad84, 0x2ab7aae000600084, 0x2ab7001c003aae04, 0xaae403d00e83, 0x2ab9aae803c00e84, 0x2ab900f403baae84, 0x2abbaaf003c00e84, 0x2abb00f403baaf04, 0xaaf403900d83, 0x2abd00e4037aaf84, 0x2abf00e4037ab004, 0xab0403500c83, 0x2ac1ab0803400c84, 0x2ac100d4033ab084, 0x2ac3ab1003400c84, 0x2ac300d4033ab104, 0xab1402d00a83, 0x2ac5ab1802c00a84, 0x2ac500b402bab184, 0x2ac7ab2002c00a84, 0x2ac700b402bab204, 0x2ac9ab2802800904, 0x2ac900a4025ab284, 0xab2c02700883, 0x2acbab3002600884, 0x2acdab3802800904, 0x2acd00a4025ab384]
private def coreWords_20 : List Nat := [0x2acfab4002600884, 0x2ad1ab4805c01684, 0x2ad3ab5005c01684, 0xab5405901583, 0x2ad5ab5805801584, 0x2ad7ab6005801584, 0x2ad9ab6805401484, 0x2adbab7005401484, 0x2addab7804c01284, 0x2adfab8004c01284, 0xab8404901103, 0x2ae1ab8804801104, 0xab8c04701083, 0x1f00402, 0xad8001e00403, 0xad8401d00083, 0x2b61ad8801c00084, 0x2b610074003ad884, 0xad8c01b00183, 0x2b63ad9001a00184, 0x2b63006c007ad904, 0xad9401500303, 0x2b65ad9801400304, 0x2b65005400dad984, 0xad9c01300283, 0x2b67ada001200284, 0x2b67004c00bada04, 0x2b69ada801e00404, 0xadac00f00003, 0x2b6badb000e00004, 0x2b6b003c001adb04, 0x2b6dadb801400304, 0x2b6d005400dadb84, 0x2b6fadc001200284, 0x2b6f004c00badc04, 0x2b71adc801a00184, 0x2b71006c007adc84, 0x2b73add001c00084, 0x2b75add800e00004, 0x2b75003c001add84, 0xaddc03f00c03, 0x2b77ade003e00c04, 0xade403d00883, 0x2b79ade803c00884, 0x2b7900f4023ade84, 0xadec03b00983, 0x2b7badf003a00984, 0x2b7d00d402dadf84, 0x2b7fae0003200a84, 0x2b81ae0803e00c04, 0x2b8300bc021ae104, 0x2b8500d402dae184, 0x2b87ae2003200a84, 0x2b89ae2803a00984, 0x2b8b00f4023ae304, 0x2b8d00bc021ae384, 0xae3c05f01403, 0x2b8f017c051ae404, 0x2b91ae4805c01084, 0xae4c05b01183, 0x2b93ae5005a01184, 0xae5405501303, 0x2b95015404dae584, 0x2b97ae6005201284, 0x2b99017c051ae684, 0x2b9bae7004e01004, 0x2b9d015404dae784, 0x2b9fae8005201284, 0x2ba1ae8805a01184, 0x2ba3ae9005c01084, 0x2ba5ae9804e01004, 0xae9c07f01c03, 0x2ba701fc071aea04, 0xaea407d01883, 0xb07801e00403, 0xb07c01d00183, 0x2c1fb08001c00184, 0xb08401b00083, 0x2c21b08801a00084, 0x2c21006c003b0884, 0xb08c01900583, 0x2c23b09001800584, 0x2c230064017b0904, 0x2c25b09801800584, 0x2c250064017b0984, 0xb09c01500283, 0x2c27b0a001400284, 0x2c27005400bb0a04, 0xb0a401300303, 0x2c29b0a801200304, 0x2c29004c00db0a84, 0x2c2bb0b001e00404, 0xb0b400f00003, 0x2c2db0b800e00004, 0x2c2d003c001b0b84, 0x2c2fb0c001200304, 0x2c2f004c00db0c04, 0x2c31b0c801400284, 0x2c31005400bb0c84, 0xb0cc00900103, 0x2c330024005b0d04, 0x2c35b0d801c00184, 0x2c370024005b0e04, 0x2c39b0e801a00084, 0x2c39006c003b0e84, 0x2c3bb0f000e00004, 0x2c3b003c001b0f04, 0x2c3db0f803e00c04, 0xb0fc03d00983, 0x2c3f00f4027b1004, 0x2c41b10803a00884, 0xb10c03900d83, 0x1f00382, 0xb47001e00383, 0x2d1db47801c00684, 0x2d1fb48001c00684, 0xb48401900103, 0x2d21b48801800104, 0x2d23b49001600204, 0x2d23005c009b4904]
private def coreWords_21 : List Nat := [0xb49401500303, 0x2d25005400db4984, 0x2d27b4a001200284, 0xb4a401100003, 0x2d290044001b4a84, 0x2d2bb4b001e00384, 0x2d2d005400db4b84, 0x2d2fb4c001200284, 0x2d31005c009b4c84, 0xb4cc00700083, 0xb86801e00383, 0x7c00fb8683, 0xb86c01900203, 0x2e1bb87001800204, 0x2e1b0064009b8704, 0xb87401700103, 0x2e1db87801600104, 0x2e1d005c005b8784, 0xb87c01500283, 0x2e1fb88001400284, 0x2e1f005400bb8804, 0xb88401300303, 0x2e21b88801200304, 0x2e21004c00db8884, 0xb88c01100003, 0x2e23b89001000004, 0x2e230044001b8904, 0x2e25b89801e00384, 0x2e27b8a001200304, 0x2e29b8a801400284, 0x2e29005400bb8a84, 0x2e2b0064009b8b04, 0x2e2db8b801600104, 0x2e2d005c005b8b84, 0x2e2fb8c001000004, 0x2e2f0044001b8c04, 0xb8c403f00b83, 0x2e31b8c803e00b84, 0xb8cc03900a03, 0x2e33b8d003800a04, 0xb8d403700903, 0x2e35b8d803600904, 0x2e3500dc025b8d84, 0xb8dc03500a83, 0x2e37b8e003400a84, 0xb8e403300b03, 0x1f00002, 0xbb6001e00003, 0xbb6401d00183, 0x2ed9bb6801c00184, 0xbb6c01b00083, 0x2edbbb7001a00084, 0x2edb006c003bb704, 0xbb7401900103, 0x2eddbb7801800104, 0x2edd0064005bb784, 0xbb7c01700203, 0x2edfbb8001600204, 0x2edf005c009bb804, 0xbb8401100383, 0x2ee1bb8801000384, 0x2ee1004400fbb884, 0x2ee3bb9001000384, 0x2ee3004400fbb904, 0x2ee5005c009bb984, 0x2ee7bba001c00184, 0x2ee9bba801800104, 0x2ee90064005bba84, 0x2eebbbb001a00084, 0x2eeb006c003bbb04, 0xbbb400100783, 0x2eedbbb801e00004, 0xbbbc03f00803, 0x2eefbbc003e00804, 0xbbc403d00983, 0x2ef100f4027bbc84, 0xbbcc03b00883, 0x2ef300ec023bbd04, 0x2ef5bbd803800904, 0x2ef7bbe003600a04, 0x2ef9bbe803000b84, 0x2efbbbf003000b84, 0x2efdbbf803600a04, 0x2eff00f4027bc004, 0x2f01bc0803800904, 0x2f0300ec023bc104, 0x2f05bc1803e00804, 0xbc1c05f01003, 0xbe5801e00003, 0xbe5c01d00083, 0x2f97be6001c00084, 0x2f970074003be604, 0xbe6401b00183, 0x2f99be6801a00184, 0x2f99006c007be684, 0xbe6c01900203, 0x2f9bbe7001800204, 0x2f9b0064009be704, 0x2f9d005c005be784, 0xbe7c01500483, 0x2f9fbe8001400484, 0x2fa1be8801400484, 0x2fa3be9001000384, 0x2fa5be9801000384, 0x2fa7bea000c00284, 0x2fa9bea800c00284, 0x2fab0064009beb04, 0x2fadbeb801a00184, 0x2faf005c005bec04, 0x2fb1bec801c00084, 0x2fb3bed001e00004, 0x2fb5bed803e00804, 0xbedc03d00883]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21
private def coreClauses := coreWords.map fun w => (unpackEntry 0 14 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 15054720 0 ps7 [] 2633 c7_fullinput = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 15054720 0 ps7 [] 2633 c7_fullinput, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x1d0044202d, 0x6b0184209e, 0x6d0184209f, 0x67018c20a4, 0x69018c20a5, 0x6d018c20a6, 0x67019420aa, 0x69019420ab, 0x6d019420ac, 0x6b019c20b0, 0x6b01a420b4, 0xa9005c00900140030258084020881b9, 0x24007001400300045304, 0xf303a407201a006601800460100831e, 0x27c0810184333f, 0x27c083018c3344, 0x27c08501943349, 0x27c087019c334e, 0x27c08901a43353, 0x27c08b01ac3357, 0x27c08d01b4335b, 0x2fc0a101843371, 0x2fc0a3018c3376, 0x2fc0a50194337b, 0x2fc0a7019c3380, 0x9f025c0070014003000408600288382, 0x2fc0a901a43385, 0x2fc0ab01ac3389, 0x2fc0ad01b4338d, 0x97020c00700140a602300880218084006000e003000a0020e38f, 0x25c087006800e00285392, 0x37c0c1018433a3, 0x37c0c3018c33a8, 0x37c0c5019433ad, 0x37c0c7019c33b2, 0x37c0c901a433b7, 0x37c0cb01ac33bb, 0x37c0cd01b433bf, 0xfb03e40e101040da03600ca012883c9, 0x2680880068018005000e0020748b, 0x39400700140e601d806c01a8016003800c0028b679, 0x5e01702723, 0x31c0b302b40a903100c202980a402880a002180820200d7c1, 0xe7001c00503880960228084020887d5, 0x9001c005000c0960228084020887da, 0xc7005c00700140030258084020887fc, 0xc7001c005000c09602280840208880f, 0x25c098022801a00600120028782b, 0xe9005c009001400302580840208883e, 0xa3026c0970244003029809e0248086007801c0038c850, 0xfd038c0e6026008802186865, 0x30c097022c0c6024808c0218014003800c0020b86c, 0xfb03940e803800680198687e, 0xbd02ac0ac025008c0220688f, 0x5f04002890, 0x9e027009a026048aa, 0x3f07f028ab, 0x3f0de028bd, 0x3fc0e5018c38d6, 0xd903040cc0170056013068d7, 0x13003c07601c0062005868d8, 0x4b4d2d4027038e3, 0x3c40e903700d2031058e4, 0x81018405f010408e01c804e003888e5, 0x32407d01a40fe03f00f2034878e7, 0xaa9407a01e0068007801a002078e8, 0x9e027008e003848e9, 0xbf02940e803980e0028068ea, 0x97022c0a6024809002300860200014003800c0020c913, 0x2aa5aaa001800584914, 0xaa969a96f1401903d8592c, 0x3400300040e203180c20298090023008802180820200d931, 0x3400300040e203180a60248090023008802180820200d933, 0x2ba701c029a7, 0xae9c071aea039a8, 0x2d2500540110006d2e004800e002889dc, 0x3d408b02040fe03d80e40258090021099dd, 0x3fc06503a00e6018059de, 0x65013004801184a49, 0x63013004801184a4a, 0x1b40e403880e001805a4b, 0xd1033c0f003b80ec03a806c01a88a4c, 0x1ac0e803980e001805a4d, 0x17c0d203280c4030005201107a4e, 0x9b02440fc03c80e402706a4f, 0x9902540fc03b80e402706a50, 0x3d80e203580c2027809c007001200389a51, 0x25c093027801a00385a52, 0x3c406f018c0f803985a53, 0x93023c0de03580d002786a54, 0x24c08f03580d003085a55, 0x8f03600d603400c6030809602408a56, 0x2ac0a7027809602505a57, 0xb502940d803400c602986a58, 0x27809a007801a006001400387a59, 0x2cc0b10278098024809000607a5a, 0x3e40f5027008e02105a5b, 0x3d40f1027008e02105a5c, 0xbd02840fa03b80ea02b86a5d, 0x2cc0a903580d003085a5e, 0x2f00b2027809c024808602107a5f, 0x2f40a103e80f803a85a60, 0x37c0cb022008602005a61, 0xd503440ee039008e02106a62, 0xd103240d2027009202106a63, 0x29c013001c005000c0e202600920228086021008202000180028fa64, 0x3f40f303a40f002d80b002887a65, 0xb7029c0fa03b80ea02e86a66, 0x33c0c3026009202185a67, 0x3c40fc039009c024808e02107a68, 0x26c099023407a01e006c006801800309a69, 0x2fc0ab022008602005a6a, 0xd1033c0c9030c0fe03c80ea03288a6b, 0x2c40af027c08d022c0f003b80ec03a89a6c, 0x3c40e902f00b202905a6d, 0x26c0fc03c00ec039808c02187a6e, 0x3640c102f00b602b05a6f, 0x3640c80300094023808802007a70, 0xd7032c0c0022008602006a71, 0x36c0d40308096025008202007a72]
private def patchWords0_1 : List Nat := [0x36c0d701e407703e00f203987a73, 0x1dc0fa03e00f203a807801a87a74, 0x4c00f01d807001885a75, 0x13002407601c006200086a76, 0xab02840fe03f00f602f86a77, 0x17004ee1c00784a78, 0x6c017007800600085a79, 0xc9005c0090014003025808402088a7a, 0x9b024409e007801c00486a7b, 0x3340c40300092021008202007a7c, 0xe7005c0070014003025808402088a7d, 0x2f40a302840fa03e00e802a07a7e, 0x8f020c09e007801800486a7f, 0x21409e024801e006001400487a80, 0x6501e801a006001400206a81, 0x264093020c09e00385a82, 0xd9030c0c6027008c02186a83, 0x17001c005000c096021808402088a84, 0x35c0cf01ac0fe03e00f203a87a85, 0xfa03b80ea03a007a01b86a86, 0x95023c0d003180b002986a87, 0x9b024c0d603400cc02586a88, 0x3e80f4027809a025008802087a89, 0xf9038c0ec03700ce03306a8a, 0xdb03340f203900e003006a8b, 0xea03900e2038006401886a8c, 0x3e40f00398090023008602007a8d, 0x3e40ee03900dc03380c403007a8e, 0x3b40e302f80b802c85a8f, 0xf903b40e203100c203006a90, 0x170034007001400300040a60248090023008802180820200ea91, 0x2b40a103f80fa03e05a92, 0x9302240d003280c202286a93, 0x3e40e3027008e02305a94, 0xec03a00e6038006801986a95, 0xff03a00e603900e2038006201808a96, 0xad02840da03600c802a06a97, 0xcd03140fe03e80f803606a98, 0xfb03cc0e203580d003086a99, 0xe7029c017001c005000c6a9a, 0xd503140f603d00e4038807601888a9b, 0xdb03540c501940fa03d00e801a08a9c, 0x9b026409702c80a602806a9d, 0xf503ac0f202f00b202986a9e, 0xe7029c013004400700140e203780dc03580d203100a20248090022808202012a9f, 0x29c0970214007001400300040e2024808c022808802180820028faa0, 0x27c097022401e0070016005001000209aa1, 0x83000409e007801a004801000388aa2, 0x26c09701dc01a0060014003800a00209aa3, 0x25c08b001c005000c0010298090023008602080800028daa4, 0x87020c01e0068016004801000388aa5, 0x9d026409701e406c007001600308aa6, 0xd103240c602f00b202986aa7, 0x2740960230016005001000307aa8, 0xe7031c00b001c005000c6aa9, 0xdd03640c2025008202006aaa, 0x26409c023001c005800e00307aab, 0x3840f203900dc03480ca03100bc02909aac, 0xe7005c007000c0e402d80a402888aad, 0xa500240070014098023008802188aae, 0x1d806c0070016005001000307aaf, 0xe7001c005000c0c403080a402888ab0, 0x234081007801a00605ab1, 0xe7002c0070014003022808402088ab2, 0xc7002c0070014003022808402088ab3, 0x9f027408901244ab4, 0x27809c007801c005801200387ab5, 0x87021409e007801a00506ab6, 0x9f021c00b0024007001400302088ab7, 0x83023008a0060012003800c00288ab8, 0x2a00a6026008c022008602007ab9, 0x99020c08c007000e00306aba, 0x3a00e6026008c022008602007abb, 0x3f80f602f80bc02d80b402c07abc, 0x2e1d0264097001409e01d806c007801a0060014003800c0028eabd, 0x3400300040e603880c20298090023008802180820200dabe, 0x2e40a5028c0f403b00e802a07abf, 0x3f00f603d00f003b00d603307ac0, 0x3140a30034005000c0c803180a802989ac1, 0xd7033c0c301bc0f603900e201908ac2, 0x2dc09b026409702980a0022008602009ac3, 0x13004400303f80fc03d80f202a80a202480900228088021808202010ac4, 0x39c0a7001c005000c08402087ac5, 0x3440dc031009c024808e02107ac6, 0x1bc303b40e16f1801a00606ac7, 0xf7039c0e102e80b802a86ac8, 0xe3028c00d000c0e6029808c02188ac9, 0xa30034009000c0cc03200c602988aca, 0xc7001c005000c0e4038808402088acb, 0xa7001c005000c0e4038808402088acc, 0xb9028c0a6027008c02186acd, 0x3040d403200ba02d00ac02a07ace, 0xc7005c007000c0b6028809602088acf, 0xe30034005000c00103d80e603580c403080a602880a0025808c02190ad0, 0x264093023c08901a406c0060012003800c0028bad1, 0x3f40e102e80b802a85ad2, 0xa3004c011000c0c60298098024809002300860200cad3, 0x2c00a60260090023008602007ad4, 0x4c011000c0e203180a60260092024008c02180820200dad5, 0xe702a40130044007001400302980980248090023008a021808202010ad6, 0x31c01300440f603900e203100c202f00b602c80a40248090022808202011ad7, 0x3f40ee039008e022808402007ad8, 0xe16f180fc03d807c01d806c007801a0060aad9, 0xcd00340050004092021008202008ada, 0x18c902b40a1633001a00606adb, 0xd7005c0010318092022008602008adc, 0x31c0a7001c005000c08402087add, 0x3f40f103840e202e80b402887ade, 0xdd030c0c6026008802186adf, 0x28c0a60280092022008602007ae0, 0x6f018c06a006001200286ae1, 0x29c097022c007001400300040e2023008602080800028dae2, 0xed038c0e16f180fc007801a00608ae3, 0xf7028c09b03e80f803b80ea03900e202980920220086021008001d806c01a801c00600160050012003800c0029aae4, 0xa3004c003029809c026009202188ae5, 0x2aa903840a5027c09b03e80ea03900e202880920238088021007601a801c00600160050012003800a00218ae6, 0xbd028c0a6026008802186ae7, 0xa301ec07303e80f803b80ea03a00a6027009202200860200eae8, 0x1b40ea03900e201a85ae9, 0x1b40f603900e201d85aea]
private def patchWords0_2 : List Nat := [0x39406f001c005039807601b001600309aeb, 0xb7005c0010298092022008602008aec, 0xf1038c0e1029c0a1025c07d01ec07503980e403400c602900a202700920220086021007801996aed, 0xb3028c0ce032008e02206aee, 0xc9030c0c6027009202186aef, 0xed038c0e6026009202186af0, 0x28c0fc03b00e60298098024808802189af1, 0xa30034003029809c023008802188af2, 0x38c097022c0e6024808c0218014003800c0020baf3, 0x8b03f00ec039808c0220086005000c0020aaf4, 0x38c0e60380092022008602007af5, 0xd101c406f01a40ae02a008e02208af6, 0xa3026c0830034007001400303900a6023008802180840200eaf7, 0xc103e80f803a80d603300ca02f00b602b0aaf8, 0x1f407101bc06c005000c00207af9, 0x39c083005c00d001c005000c0010298092023008802180840200fafa, 0xa3026c0830034007001400303980a6023008802180840200eafb, 0x25c083001c005000c0a6024008c02200860190062003000a0020fafd, 0x39c013004400700140030260092024008a01d80640188dafe, 0x95023c0f603900e201d80620058014003800c0020caff, 0x3980e00248090022008602007b00, 0x3400c60260090023008602007b01, 0x314083001c00502300880218080003800c0020bb02, 0x39c0a7020c007001400302300880218084020000a0020db03, 0x20c00700140e6029008c02200860210080003800c0020db04, 0x29c083001c005000c001024808c022008602100800028db05, 0x29c097020c0070014003024008c02200860190062003000a0020fb06, 0x31c0a701f407901bc06903f80fc03d80ee03900c403080a40288098022008602013b08]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 14)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x97001c005000c001021860f5, 0x7001400300040920218618a, 0x224007001400300040e202187199, 0x3dc09b024c08103980e001a00660068018005000e0020d33d, 0x26c09302240730068018005000e00209350, 0xe70224007001400303a809c02580840208a37c, 0x7001400300040860210637e, 0xe7001c005000c0010218637f, 0x2b00a60270090023008802187381, 0x9d02240ea03900e202106382, 0x3040d2031809c02600920218738e, 0x9f025c08903a80e40388638f, 0xeb03840e40270096021063c6, 0x5c007000c0f603980e20258086020895b2, 0xa500440050298098024008c021885c2, 0xb302bc0f603c00e2028865c3, 0xe303440b700140e603900e003580c403080a602880a0027809c0260096024008c021801e006165c7, 0x224007001400300040c6021875c8, 0xf1038c0e1031c0a7027409b025409302240e603900c403080b602900a2025808c019001a0060016005000e003000a0021c5de, 0x2840bc02d809e0270096023075f7, 0xe16f180fc03d809c025808c007801a0060a600, 0xdb03140f003b00e603186611, 0x3c40b7029c09d026c09302240fc03900a402880640068018005000e00211613, 0x3840f003a807801c006c01a87649, 0xf702c408503980e403880e003180b602900a2027809c025808c02180820190014003800c00216653, 0xaaa400d000c01400285659, 0x9b02040e803980e001a00660068018005000e0020c65a, 0x95023c06c01a0014003800c0020865c, 0x394005039809e02600900230086020001e0060b65e, 0x3b00e60270090023008802187671, 0xa30034007000c09c023008802188679, 0x3040dc035809e027009602307683, 0xf103840b7029c0a1027409b024c08903900a402880640068018005000e0021268c, 0x9d026c09301ec0fc03c80e40190868e, 0x27409b024c08903f00f203900640068018005000e0020d68f, 0x29c09f02240a4028809602107691, 0xf7034408503980e403880e003580c403080b8029809e027009602300820190014003800c00216692, 0x89001c005000c00103900e002188693, 0xf103940e1001400103d80960250090023008a0028c694, 0x2c0070014003039808a0218084020896a5, 0x29407b01d406503f80fa03d076b6, 0x30c0d6035009e0258094023076b9, 0xf9038c0e6027008c021866c2, 0x3180c002480900220086020076c4, 0x24c08901a40f203a80e4019076c5, 0x3c80e602700980248086020076c7, 0xe500140f8039809e0260090021801e0060a6c8, 0x31c0a7005c007000c09602087754, 0xf1034409d026c09302240fc03900ce03100640068018005000e002107b9, 0x30c0c803180980230088021877be, 0x2e1d005c0050006e20005067c2, 0x34c0c603000900220086020077c3, 0x3840f603d009e0258094023077c6, 0xd7031c0fc03e80ee03a00e403100c2024008a0208c7c7, 0x3a80e4038807a0068018005000e002097c8, 0xc5003400503180900230088021887c9, 0x38c017001400103980e403800c602d80a4028809e027009802580900230086020801e006157ca, 0xf103a40e3027409b024c08903900640068018005000e0020e7d8, 0xbd028c0a103e80f803a067de, 0x39c0c700340070014003006077f3, 0xc7029c00b001c005000c6809, 0x70014003000409e02700960248881a, 0xdd03040ca02e80b802a8684a, 0x1dc06b03d80ea03880c2025808a0208984c, 0x3740d103e80f403a0584e, 0x3f40e303840ea03680d803287850, 0x2f40b103e80f403a05861, 0x31407501940fe03e80f403687868, 0x3140a503f80fa03e00d003180b002989a64, 0x3c00e60260090023008602007a8d, 0x9d026c07601b001a0060016005000c0028aaa0, 0xd303b80e403880c4023808402088abd, 0x26c085019401a006001400207ad5, 0x278092007801c006001400487b07, 0x1e80680068018005000e00207b09, 0x3840f0038807601c006a01887b0a, 0xe101b40e4038807601a86b0b, 0x3140a5004400503f80fa03e00c602989b0c, 0x3c80e40270092022808402007b0d, 0x7101a40fc03c80e601986b0f, 0xa1003400b00040ec03a808c02288b10, 0xe7029c00b001c005000c6b12, 0x6d03900e203804b13, 0x1a40ea03900e201a85b16, 0xf903840e401f007601906b17, 0x34c0d103e80ee03a05b18, 0x1c407a01a001a005000e00207b1b, 0xc703f80f803a80d8027809802288b1d, 0x1d407a01a001a006000e00207b1e, 0x3f00ee03b00ea03a00ce03307b24, 0x2cc0b103e80ee03a05b26]
private def patchWords1 : List Nat := patchWords1_0
private def patch1 : Patch := patchWords1.map (unpackEntry 12 14)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x2240070014003000450ce, 0x9f021c06903f00f203b80e401c880d9, 0x1c005000c001021850f5, 0x2e40a103f80fc03d80e402d809a024008e023008a0208d0fe, 0x27c08703f00f203b80e4038008801c89100, 0x27c08703f00f203b80e603900e001c8910b, 0xb3027c08f021c0fc03c80ee03900e001c8a128, 0x2cc0af025809002085129, 0x9f023c08703f00f203b80e403800b401c8a135, 0x3740d9025008202005138, 0x39c0ab027c08f02240fc03c80ee03900e002c8096025008a021008201c80680199315d, 0xdb03440f203a80e403286166, 0x3ac0d902ec09f025408703f80fc03d80f203b80e403200c002e00b202a00a6028009802215183, 0xe50398098024008c02200860200818a, 0x9d026c099023c08d03f00ee039007a01b006400680180030e196, 0x1a40f803c80f0039807801987198, 0x9f023c08703f00f203b80e403800a001c8a199, 0x27408d0224087000401e0068014004800e0020b19a, 0x4400b002400303a00900228088020891b7, 0xad006c00d000c0fa038809a020881bd, 0xb1006c011002409a025008e022081c2, 0x35c0c7030401701c807001a0066018091db, 0xcd006c00d000c0fa038809a020881e4, 0x24c08f03f80f203b80de02f80b202b891ec, 0x3640f403b80e803800c8030071fa, 0xe9038c09a0250088020801a00508215, 0x3e40fe03f00fa027809a0260721a, 0x21c085007801a00505270, 0x3f40e303840dd035403d01d00620180927f, 0x3c40e90318098024008c02200860200933c, 0x9d026408f01e40fc03b80e40190833d, 0xb302b40a503f80fa03e06350, 0x1e407301b40fc03e00f203c00ec03a00e60318b37c, 0xcd0034005000c00102100820200837e, 0x19c07c01b001c005800e0030737f, 0xbf02b40a4021008202006382, 0xa901f406903f80fc03d80f203b88384, 0x35c0fe03f00f203b80de03707385, 0xdf02dc0ab01940ea039008a0210838c, 0x29406503d00f203800b2028007201809391, 0x3fc0e301b006801985392, 0x3640cd021008202005395, 0xb9028c0fe03f00ee02f86398, 0x2740f603d00f003b0096023073bc, 0x2f80b602d00ac0288096025073ca, 0x91023c0f003b80ec03a806c01a88489, 0x3340c303e00f203980c6021008202009505, 0xdf03340c4021008202006508, 0x3940ec03980900230088021875b2, 0x3840e8039807801b0068019875b4, 0xf5039c0e403380ca031065c0, 0x2840de03600d003280b802c075c2, 0x27408902c00aa028855c7, 0x29400d001c00502700900230088021895c8, 0xd903540ee039008e021065ce, 0x37c06501840e40380084020075d1, 0xdd03040fe03f00f602e80b802a885d8, 0x3840f0039807801c006c019875da, 0x1dbf6f0c0ed03ac0e9038409a026008a0220a5db, 0xbd027408902a80a2026865dc, 0x2840a402880960228084020875de, 0x3ec0fe03e009e0260092024075e0, 0x2f40ba02a009a0260094022075f8, 0xb902b40a40210082020065fd, 0xbd02840a8026809802206600, 0xbd02c409a026009402206612, 0x3e80e80268098025008e02207613, 0x25c08702e80ae02a8564f, 0x3b40f603a80e40258092022808402089650, 0x1c807001a0066018000600007653, 0x3740d703240c5024008a02087654, 0x33407b01e406d03f80fa03e07656, 0x93023c0fe03d80f002786658, 0x29c0ba02a009a025008e0220765a, 0x3240c303f80fc03c8565b, 0xe3003c009000c0ec023808c0220865c, 0xed038c0ad03f80fa03e00a402100820200a65d, 0x9102240fc03c80e40210665e, 0x93023c0f603c00ec02306660, 0x3e00f003a80d6033009c025809402309661, 0x38409d02240f803c009e02607662, 0xbd02840fc03c80e4038007201908668, 0x1100240e6038007001a006601808669, 0xb702cc0da03380c802a0666c, 0x3680c80268098025008e0220767b, 0xf903d40f103ac01501e007001a88682, 0xc9005c011002400303d80f003888683, 0xaf005c011003c00303d80f003888686, 0xcf005c011003c00303d80f003888687, 0x7701ac0f603c00ec03a80d003308688, 0x3340c503f80fa03e0568c, 0x9d01f40fa03d00ec03a009a022006c01a0a68e, 0x9f0274093022401e00700120020868f, 0xa90044009000c0f0038809002088690, 0xa7005c0070014003025808402088692, 0xeb03a40ec027009602306693, 0xe703940e2026809402086694, 0x3740cb03080a802980a00258094020896a6, 0x3f80fc03c80ee02f80bc0258090020896af, 0xfe03f00f603c80ec035009a025809402200820200c6b0, 0x35c0cb02a00a6028056b9, 0xe7027c0fe03f00f203b80e403800bc02c808401c8c6ba, 0xa1020406503f80fc03e80f203b80ea03900e002580940228084020906bb, 0x34401b00440090268098025008e022096bc, 0x2dc0ab03200c6030056c0, 0x2fc06501840e40380084020076c1, 0x27c09d026c0890068018005000e002096c2, 0x1ec0610070016003056c5, 0x2d80b00278096024008c020876c8, 0x1100240920228084002866ca, 0x6f1dbc803d836d0, 0xbd02a40aa024008a020866db, 0x24c08f021c06f01a801c006001200280060000b6dd, 0x93023c0fe03f00f203b80de037086e5, 0xee03b00ea039006e01a86751, 0x2b40a5005c01301b0068019801e00189754, 0x3740d102e80b402a057b7, 0x34c0d00328090023008a020877b9, 0x1f406801980180020006000077bc, 0x2aad003400baac047bd]
private def patchWords2_1 : List Nat := [0xf5039c007000c0e40228084020887c0, 0xc07801c006c0198010001877c1, 0x2e1a003827c4, 0x21c08802000140038008000077c5, 0xd000c07801c8066001867c6, 0x36407903b00e803980c80318068019897c7, 0x1e406c01a0014003800c002077c8, 0x2a40b002b0096024008c022877ca, 0xaa9001c006837cb, 0xbd02ac0fc03c80ea0390072019087cc, 0x3540c703f00ee03900d802e00b002a897d5, 0x8f021c0820058014000867d8, 0xfb038401b001c0840208080000887d9, 0xeb026c07d01ec0fc03c80e6039009602100720198c7de, 0x3fc09f03c80e403880e0022808402080720198b7df, 0xbd02dc0ab01ac0fc03d80ec01b087e0, 0xa101f406103f80fc03d80f203b887e1, 0x2dc0fe03f00f203b80be02f077e2, 0xc901f406903f80fc03d80f203b887e4, 0x2fc0fc03c80e603900bc02c877e5, 0x2dc0fe03f00f203b80ec03980e402f097ea, 0x3640cf0258094020857eb, 0x36c0c103f00f603b057ec, 0xbb03d80ec03900b6025808c021087f2, 0x3640c103f00f603b057f4, 0xbd02e40b7021c0a80280088020087f5, 0xeb03a40e1002c0940220080005087f6, 0x2ac0a103f80fc03d857f7, 0x32c0c103f80fc03d857f8, 0x3fc09f03c80e4038008a021008201c80680198b7fa, 0x2d40b103f00ee039057ff, 0x2e40a503f00ee03900a8025008c02209801, 0x6503f80fc03d80f203b80e403700960210a802, 0x2f409f021c0fc03d80f203b80ec03980e403600c802e80b802d80aa02a0094023008802015805, 0x3640fc03b80e40320094023008802100820200b807, 0x3ac0e101a406e018000e00107808, 0x2ec0a103f00f603b05809, 0x3540ee03900ca0260090023808a0210980a, 0x2ec0fc03d80ec03900bc02d80960210980e, 0xd5031c0fc03b80e403706810, 0xbb029c0f6039009602106812, 0x2aa5039c0e30258094020807801c806600580140048c815, 0x1a4015004407200285819, 0x3400ca0260090023008a0208781a, 0x21c0fc03d80ee039009c0210781c, 0x2dc0a7028401701c807001a006601809822, 0x29a776fdbc303b40e16f180f600708823, 0xf503c40960250090023001600308828, 0x2e40b503f00ee03905834, 0x2fc06503c80ee03a80e4038009602280840208b83f, 0xdf01940ea03900e0022808402008840, 0x3c80ee03900e002900a0025809002089841, 0xeb03a409a026008a022001a00608842, 0x6f0c01b6f103843]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 14)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x6701f0072018001200106001, 0x4b01042068, 0x4b0124208d, 0x4b0124208e, 0x1bc0130024005019802e003870c4, 0x27c08703c80ee03900e201c870c9, 0x1e807801a001e007001a002070ca, 0x1cc0fc03d80ee039007c019070cc, 0x3a00e0025008e0220086020070cd, 0x9902540ee03a80e4022860d9, 0x9e0268098007001a005860e7, 0x95023c0860060010001860f2, 0x1500440fe03d809e0258094024080fb, 0xb2027809c0260094024808a02180840200a0fc, 0xd3004c00f0034009023808c022080fd, 0xb86ee1c002030fe, 0x2ac01b002c009001c08c0220086020001e0070b0ff, 0x1d406503f80fa03e00f403a00e402109100, 0xb86ee1c00203101, 0x15001c064004800200006102, 0x3480c60270098024808602007103, 0xbb7c017bb803104, 0x3a40ea039007201a806401887106, 0x3c00ea01e007001b006a01887107, 0x29c0a302b009c023808c02207108, 0xd1006c011003c009026808e02208109, 0xc101f40616b1001e0070610a, 0x32c07d018401b002c009001c08c0220086020001e0070d10b, 0x9301cc094023006c007001600500100030a10c, 0x2cc0af03d80f00388510d, 0x2ac07301b400b002400703f00f2039808c02200860200d10f, 0x34c013003c009026808e023008802009110, 0x3d00ec05e00f801e00406111, 0x7d01ac072005001200006112, 0xfb03840f4025809402306113, 0x1d406703d00e603800c0025008602009114, 0xdb035c0c8022008602006115, 0xaac4009aac83116, 0xaab400daac03117, 0x3e00ec03980e00318098023008602009118, 0x194061017c059011c04100f403b00e403700ac013002c00900140e4020805c015804200515119, 0x1bc5038c019000c411a, 0x64013003c009001c0010270098024808e02200860200d11b, 0x38409f023c087002c00103c80e40008911d, 0x7b01dc06600480060000611e, 0x1dbf038401b00044121, 0x1f407b018c06a006001000287122, 0x30c07901cc06303f80f803c87123, 0x73018c0fe03c80e2027809202088124, 0x27409101f4063006001000187125, 0x1c80660070018004800600007126, 0x24c09e026001e006801800407127, 0x6b005400800004128, 0x15004c00f006800200006129, 0xa5005400d0024005025008c0220812b, 0x35c07901dc06b03e80f803c80ea0398912d, 0x35c0cb02200860200512e, 0xf001c0fc03c80ec0270092023808c0218a130, 0xfd03e40f2025009202006131, 0xeb03a4015002c0f6027809602508132, 0x13000c06c01a006600186135, 0x9b02440f203a80e402286137, 0xb884013b8883138, 0x6b002000600004139, 0xdd03040fa03e00e80320613b, 0x13003c0ea0390092023808a0210813e, 0x33c013003c007027009802480860200913f, 0xd7032c0f803b00e8039806801988141, 0xb87c015001c3142, 0x3e80f803c80f003a809802287143, 0x39406f004c00d002400501e807801b0068019803400c8030009802200811144, 0x24c0da03380cc032008e0220714a, 0xf5039c0ee023808a0210614f, 0x2540fa03e00ee03a009a02207150, 0x3e40ed01b43154, 0x3b40f403a009a025008802007155, 0x2740d803400ca030809002287157, 0x1e006a006801800480100028715b, 0x1a40f203a80e401c8515c, 0x3f80fc03d80f203b80de0370715d, 0x20c073018c09c007801c0048715e, 0xfd03840e2026808a0208615f, 0x18c700742162, 0x1f40720198018004800600007163, 0xb874015001c3166, 0x6b0c01d006c3167, 0x95021c080003800400006168, 0x5400700203169, 0x27c08d01f006c017001c0030716a, 0xa403e00d001e005801400487170, 0x11407c01b006601705171, 0x17405e014801e006001400487172, 0xf403900dc054010804000d07177, 0x3fc0e501b006801985178, 0x57014c05e007801a00386179, 0x5e016801e00680180050617b, 0x67014c013003c00901b80620010817d, 0xd403100f801c00385183, 0x39406f004c009001c005019803400c803000980220080d185, 0xdc054010804000f803400c801e00700180048b187, 0x14c051017801a0038518c, 0x5f00f405000f8034007801a0050012004000c0000c196, 0x3900dc09e024001e006001600408199, 0xf403b00f801e006001600500120040919a, 0xfa03d00e80268098023808801d80740188a19d, 0xf803a007801a00600140038719f, 0xed016405301340ea01e007201a881a1, 0x1cc06f0058010000851a2, 0x6f018803400c00220050010000881ac, 0x14c04f0058010000851b0, 0x10301e807801a005a012061b4, 0xf403b01c8066018003e0078016004091bb, 0xad8c01b001431c5, 0x13002400500f803a003861c6, 0x10101f003c007041c7, 0x6f004c009001403a003861d1, 0x7d01d807000600160040006000881db, 0xaae406f00fc03a00d801c006801600400060008b1e2, 0xaae406f00fc02f00e801c006801600400060008b1ea, 0xad96aa90054013aac051eb]
private def patchWords3_1 : List Nat := [0xe402f0058014000851ec, 0xfc07c007031ef, 0x16c057013c07801c8066014871f0, 0x16404f0058014000851fa, 0x6300b002800984206, 0x6f004c00901d806200506215, 0x17c04701a80640188527f, 0x5f014403d00e403701d007201b0068015004200c8c281, 0x81017c05b0164041007001a005882b9, 0x3b00c409e026001c0068016004082ba, 0xe5005400d002400501d006c01a082d9, 0x5b011c03900d402d03a007a01e007401b00680198c2ee, 0x3d00ac0f2039007c01c806a019082ef, 0x9300dc03500cc02d00ac0f603d00f003b80ec03a8c2f0, 0x17c06a01900620180044010872f3, 0x5f011404600b0028009862fa, 0x6f00fc023004c00900e803800680180050a2fb, 0x1bc013002400500f002e0038733d, 0xfb00f403b00dc02d01f007601b08340, 0x18c05f010c3350, 0x16c05701c80660180536e, 0x7d017400501e00660168058010801a00600100008c378, 0x10301e8078016801a00606379, 0x13c07801c8066011801600500100008937a, 0x4f011c042005801400086382, 0x10101f405d016c072019804200580100008a385, 0x6f017403f00ec01300240050188838b, 0x3b00dc07201980600098638c, 0x1bc06700fc03b004c009001406200f0938e, 0x26c07b01c4063015405100ec037007801600500100008d391, 0xe9004c00b00240e401c806a01908398, 0x550144096020801600500100008839d, 0x8d017c059013409000780180040839e, 0x3280c40260092021804e0128044010893a6, 0x32c00b001c00102480900220086020093aa, 0xc5003400700140900230088021883c2, 0x5901340e8039807801b0068019883c6, 0x20c07d01bc063003853c9, 0x34009001c0050390098024008c02200860210b3ca, 0x294071019400d001c00500c002c009893cd, 0x6300dc04e013004a00b802c009883ce, 0xeb002c00700040f20248086020083cf, 0x15004c00d0024005aae063d0, 0x27c0910214055011c013003400b00240010390098025008e021808001d007201b006a01a1546b, 0xf30154047004c00d002407401b00680198a46d, 0x3d00ec039002c00103c80e40270092021008001e807801a8e474, 0x27c063018405f015c055014c051011c03d00dc02b002c00700040f2039007c01c8016005001000097476, 0x85018405f0164055014c051013404700ec03900a4025004c00b00240e401e007401c8068007001a0041847e, 0x244055014403b00dc082006801600500100008b489, 0x3cc057014c051004c00d01d807001b09505, 0xe9004c00b002400501c806a01908507, 0x27c0910224015004c00900140f403a0092020007401b0d508, 0xf3015c053010c0f401d8074018885af, 0x6f0184013002400501f002e003885b0, 0xf5014c043005400b001407201a80640188a5b3, 0x7101bc03d00ec09e00f801e006801800580100038c5b9, 0x3900dc0900218082006001600400060008a5ba, 0x31403b00e402500240050168058012095bb, 0x6f019c0cc032004e0130048011885bc, 0x14c039004c07a01b806200e802e00580100008b5be, 0x10101f405d002c07a0188050011801a00600100008c5bf, 0x3900b40640188004000865c1, 0x5f01340640188004000865c2, 0xad8eaa90054013003eab0006875c3, 0x47011403e00d001e005065c5, 0x16c0530058010003055c7, 0x7501e803a00e001e007001a006085c9, 0xf407a01a80620120046010003a008802000580140008d5ca, 0x14c03d00ec07a01b806a0190062013804c00f802e00b00160040f5cb, 0xf402f01e806a0188048011804000e802000580140008d5ce, 0xf500f403500bc02501f006e019085cf, 0x3f00f41fe007045d1, 0xfb006c013001c0010248086020085d2, 0x1300240f403800940248088020085d3, 0xb40210064013002c00900040f40260094024808c02280880200f5d4, 0xbc013003c00901e806e01a8064018804e00f001a0010d5d5, 0x1b4096025001e0058014003075d6, 0x1b403d00d4025025801e0070016005000c0010b5d7, 0x2f008c0fa03a807a01b806a018885d8, 0xbc023006c013002c00900040920220086020007a01b806a0188f5d9, 0x8901dc06901740510070016004085db, 0x93015c0530144016004000c000885dc, 0xeb002c009001c0e00220086020085de, 0x38405b010402f008c00b000407a01b806a0188b5df, 0x6d016c04500ec03100bc02303a80e001e807801c006e01a8064018905e4, 0x77017c04100ec03100bc00901e807801c006e01a8064018804e01300320080004000945ec, 0x7700bc01b01b806a0198064018805a013803e00f003800700160050010001125ed, 0x67011403f008c062009865f1, 0x12c02f006c05e00f00380070014004095f2, 0x2f006c07201a80640120046010003e00f003800700160040e5f3, 0x3f00b40640188004000865f4, 0xaddc04b00fc02f0190062013003c007001400300040008d5f7, 0x5901140410058014003065f8, 0x45010403d016805800f803a00e085fd, 0xaddc03d00ec02f00f801600407600, 0x45010403d016803e00e803800580140030a604]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 14)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x4e011004200b802a009002000580040008a067, 0x4c00900103069, 0x4c0090120046009850cc, 0x130024046010040e6, 0x5b011c0160040004000860f9, 0x6300d4031025801600500100008810c, 0x19c05a013804a005800400087110, 0xdc07801c806a019805a013804800e09114, 0x3700cc05a013804800e86118, 0x49017805a00e803800700140040811b, 0xf4013002403e00e8511c, 0x6d016c051013c03900dc025008c00b00040f203b80ec03a80e4038808a006801600400060009611d, 0x3d00c405e016803e00e001400408124, 0xe4027009403a007801a0050713f, 0xb402500f801c006801600407146, 0x3f00b406401880600090614f, 0xfc04a0110042010002200087150, 0x18404c012802c00a85153, 0x5b00dc01301c8066018005200e001600400040008c16a, 0x1ec065004c00f019806200c80260080917d, 0x17805800680180040517f, 0xfc00400083181, 0x67017c04901884184, 0x17c04f004c0620148038005801400400040008b186, 0xf900e403500b40e801d006c01a0818b, 0x3f00a406a019006200906195, 0x54013002404801180340018719b, 0x59014c04d003c00b001c0e8023808c022007801c806c01a8068019901a1, 0x5b01040f403a007a01d0068018081a4, 0x10407c00f803c00e801c0068018004091b8, 0x5b0104015003c0e801e807401b80680180a1bf, 0xe4029009403a007801a005071d1, 0x1b004c012804600b002a009871df, 0x13c04301e007201a804a0058010000891e2, 0x6a014804e012803200b802a00580100008a1e6, 0x59010c039011003c00b861eb, 0xfc013002404801185214, 0x18c039014804e0128044010003e006801600500100008d218, 0x1c406201800540138042010002e0080921a, 0x620150050010803c00b802400500100008a225, 0x5f011c04100e4052013804a00c802e00a8a229, 0x7701cc063016804e0120623a, 0x2b6b0054013003c00d002c001add801c00680060008c261, 0xcd00ec03900b400b002405a016004a0120a276, 0xfc02b012004601005287, 0x95019c03900dc03500c401800580100018a28d, 0x13c047005801400085296, 0x3900b404401080400080629e, 0x1ac015004c0090120046001872a0, 0x33008c0ea039007201a8064018882ae, 0x1b404f010c03b00940ea01e806e01a80640188b2b7, 0x7d01e407700ec031027801c00680160040a2ba, 0x3f9017805a00f803a007862bd, 0x1dc0720160052012804600c802e00980240080b2c4, 0x12c0470078016005052c5, 0x61001407a016004c0128048011803c00c802e00a00260058010000902ef, 0x9900e4025008c0ea03900e2022882f1, 0x5b01340f403a007a01d006c01a08329, 0xcf01c406f019c0cc014004c0118833b, 0x3b403900b4013003400b001c07801c806a0198b340, 0x1bc067004c00900505342, 0x1dc07a01a805a016004e01287362, 0x3ac00b002400101a006601800460098936f, 0x37008405a016004a00a8638b, 0x1f407b0188032009802000580100008938e, 0x12403f00e404000085398, 0x1340410068018004053e0, 0x13002403e00d8446c, 0x19c03b00940ee03a807a01b87477, 0x17c04f010c06c01a006601207495, 0x1f406101b006600e803400b802c00a802800600100018d508, 0xad01f406b004c00d001403c00c802a0090a512, 0xad004c00d001400100c802400808579, 0x19403d00c4052011804000e8038007001600500100030d59b, 0x7c00f803c00e8030007001a004085af, 0x27c0fa03b80ea03a009a023875b9, 0x3b00dc0660180046010065be, 0x5101f003e00f003a007801c006885c0, 0x5b016404d00d402703a007a01e007401b00680198c5c3, 0x14c0490058010000855cb, 0x3700ac0680198060008065cc, 0x19405f013c06601880480058014000895ce, 0xf900e403700d402d01d807401b085cf, 0x2c00103e00f20390092021008001e007201a8b5d3, 0xfd00f4035008c02101d0062018085d4, 0xe1006c019002c0010268098022885d5, 0x17c037004c06a0190062016005200e001600400040008d5d8, 0xec03701a006601800520128044009095d9, 0xff019405f0124047018065db, 0x2b7700f402900f845dc, 0x5b010406c01980460070016001085ec, 0x5f01240640188004000865ed, 0x13c045001407a01d00680188058012004600600100008d5f1, 0xf403700a405a012804200e875f2, 0x6302580900058010000865f3, 0x7701cc03a00b80280058010000885f4, 0x27c065018c0960058004000875f7, 0x1d4065017405801185603, 0x19406300f4035025801e007001600500040008b60b, 0x5300f402f01b806a0190062016804e011004000e801600500040009060c, 0x11403d00ac05a012003a00e0760d, 0xfec03e00e003000405611, 0x5b014403900dc09e026001c00680160040a612, 0x12c04e00b80280080561c, 0xe100bc023006c00b000407a01b806a0188a61e, 0x164057027809a007801c006801600509621, 0x1a403f009c3634, 0x7b01dc06600c802600806647, 0x6b00b402103a00e601b006601808648, 0x6b015404700b402103a007401b00660180a64e, 0x12c06e01a00600138564f, 0x14c07a01b806c01a806801387652, 0x6f01a4053004eab0018801600400040008a654, 0x3700ac048011804000806655, 0x7b013403f01b8068013804800708659, 0x3b017803600700160040665a, 0x5fc03d0600365b, 0xf803a00e001e007001a0058765d, 0x3b00c403600700160010665e, 0x15002c00900040ec033008c022807401a0060015004c0120e660]
private def patchWords4_1 : List Nat := [0x1f4071016c05100e4037027801c00680160040b666, 0x9c023016804e012804800f803a007801c0058b667, 0x5d010404800e803800a06668, 0x6500fc02301a0466c, 0x2aa90054013aab0466d, 0x7700dc013019805e016005200e001600400040008c66e, 0x18c03f00943672, 0x76f40e100f4021006c00100707674, 0x104037017805a014803e00e07675, 0xec03701c806601805676, 0xcc02900f80160040567a, 0xfb01f407101bc059013c03900dc03503d00ee03b00e40230086021008000600100019467b, 0x2900f8036007001600406680, 0x6100fc06a0198052012004600e003600a801800580100008e681, 0x3e00d801c005801400406682, 0xdc05a016004a012003a00e07684, 0x55011c0f2038007401c806601808689, 0xf403e00e0034007001a00580140040968b, 0x4770fe401900e001c0058668c, 0x3b00dc07801c806600e0668f, 0xdc07801c806a019803800c87691, 0xaa96aa800583692, 0x164047010c3695, 0x6f00e4029009406c005001000308696, 0xeb00e402d002c009001c07801b00680198a697, 0x18405b0198056011801c005801000109699, 0x7501bc0fa03d00ee03a009a0220869a, 0x63017c0450120469b, 0x14c05e006801600500100008769d, 0xb001c0f803c807801c806a0198869e, 0x7d018c096021001c00580040008869f, 0x5b01440410070016001066a1, 0x3e4059015404d00e403701d807401b096a2, 0x7b01c40610070016001066a3, 0xb00240fa03e007a01e006a01a086a4, 0x1f4063015405102580160050010000896a6, 0x6500f403101e803a00e066a8, 0x40405d040836a9, 0x101018405d016c46aa, 0x5501140f2038007401c8064018086ad, 0xed004c00d001400101c8064018086ae, 0xdc07a01e006a01a003a00e076af, 0xec0370148046010056b0, 0x1f4061017c0370118044010003a00e00040008b6b1, 0x5b010406e01b006a013866b2, 0x3701b806a018004e012804000b886b5, 0x1dc059014c051013403b00e403700a4025004c009001c06c01a8f6b6, 0xf405e015005000f8014004076b7, 0x1b405d0154045025801e0070016005000c0010b6b8, 0x101018c0720160052011866b9, 0x1dc063013c0130148038005801400400040008b6ba, 0x7701d405100e40370178058014804600f801e00700140010e6bb, 0x101018405d016407a01d0068012086c0, 0x3d00e40740188014000866c1, 0x37009c07a01b806a00b866c2, 0x22c07701ac05d015401e0070016005096c4, 0x9301dc07301c40630058010000886ca, 0x3ac063002c009001c001018076cb, 0xe9004c00b00240f801e007201a886d0, 0x22c0870078016005056d1, 0x3b00940ea038809a0228084020886d6, 0x1ac0680120046010056da, 0x1940630174055025801e007001600500040008b6db, 0xe500ec02900940ee01e806e01a086dd, 0xfc0250130048011856df, 0x7501940660160050011866e0, 0x3701b006a019804c012804600b086e3, 0x3700ac06c01a006600b066e4, 0x7301a40620058010000866e5, 0xeb002c009001c00101a0066018086e8, 0x17407a01d0068018805a015076ec, 0x9403e00e001c0068016004076ee, 0x1f40680198058012004601007717, 0xec03700b4064018802a00887730, 0xe406e01b006a019002e00a87751, 0xdc02d019006200f802a008801e007001a0058b754, 0x23407b01e406d007001a005877b4, 0x22c07d01dc06b007801c005877b7, 0x3ac00b002400101d006e01a0066018097b9, 0x5b010403c00d801c005867ba]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 14)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x130024200b, 0x6c00900083020, 0xe403e00c801e007001400487024, 0x3e00c801c006001400486025, 0x2400400083067, 0x190054009001c4069, 0x3b00f803c007001600486087, 0x11c01b00240070168054010803e00e802200700160040d0c4, 0x7901dc06300b8028008060cc, 0x47011401e0068018005060cf, 0x18c05f011430d7, 0xec037017803e0070012004070e6, 0x18c02500e001c0068016004070ed, 0x40c07a01e001a006050f7, 0x1b005c01e000840fb, 0x17801e00680160048010000870fd, 0x5e00f80360068016004860ff, 0x7401e00083102, 0x40c07a01e001a00605105, 0x8c01b019804400e00280098024008001c00580120010d109, 0x1ec07100700120010510b, 0x57011c04400b802a0090610d, 0x12804400c802e00a802400580100008910e, 0x11c037001407801a006601080380098024008801e00680180058f115, 0xcd00f402b004c00d001405c014804a0110a119, 0x57017803e00e002e00780180038811c, 0x11003200b802a009002000580100008911d, 0x5400d0024005039009402300880210912b, 0x4300f403b00a6c20011001600480040008a12c, 0x2c3d00f403b07f80260070612e, 0x17405a010801a005000a00087130, 0x103018c07a016804e012001a00608131, 0x7d011c027009406c0188044010803e00f003a00b802c00a8020006801600400060009413a, 0x15c039017803e00c801c00487144, 0x19c044010800400085146, 0x3f009c04a011004200a8614a, 0x13c047010003400c802000580100008915f, 0x7d018c058011801800186165, 0xf403700a405001280420088716e, 0x63015404703b00e801d06175, 0x1ec063017405501e004600580100008917e, 0xe4037009406c01a0066016804a010803e008801e00700140048f185, 0x1f407b01e00680160050012803400a002000700160030d19b, 0x9c052011003e00c801e00500120010919c, 0xec03e007801c00600160050012004091a1, 0xcb002c009001c0010120046010081a3, 0xc901f407b01b4069006c007017004c011801e0070c1b6, 0x14804e012804000c802e00a802000580100008b1ba, 0x1b00f803c0070016004861bc, 0x5d016c04500c0026008061c6, 0x1c407a01a003a00d002e00a071db, 0x7d01c40620068014000861e2, 0xe4037008c01b00f801e0070014004891e6, 0x114037006c042008801c005801400480040008b1ea, 0x63016c045011804200c002a0088820a, 0xdc027008c05a013804a00e87214, 0x5c013804c011003c00b801c00680160040a215, 0x63011403d00d4046010803e00e80380088a218, 0x5fc03b00dc05a00f801c00487229, 0x6300f402901e80660140046010804000e802200700160030e232, 0x2bd017404500f403900dc06c01a0066011804200e8022007001200110240, 0x11405e016804200f803a00e003400889244, 0x63006eeda0130046007801c00188245, 0x11403b00dc01b00f803800a001c00580120010b247, 0x7d01d406300e003000a8624a, 0x18c01bbb6807c007801c00187276, 0x6e01a002e00b00280080627d, 0x4500ec037008c01b00f801c00580120010a281, 0x4300f403b00e405e00f8628a, 0xf4039017805a00f8528e, 0x6f01c006200600160040006000882a0, 0x15c05c011001c004800e001072a7, 0x37018805e01680540130046010803a00e002a00a001c00580140048004000922a8, 0x4300f403b017803e00e062aa, 0x3d00d409e024801e0070014004882ab, 0x19005c009b87042b5, 0x9d017405b01540820068014000882b7, 0x22405f014404900e40370060016004092d0, 0x5101240440070012001062ee, 0x16c04500dc023006c0620178046010801c005801400480040008f2f0, 0x6e019002e00a8024008062f2, 0x7b019805001180400070016004800c0010a2fb, 0x7b01c4064007001200106307, 0x10101c4063017405a01206315, 0x70018803000a80220080631b, 0x3d00d405001280420088632b, 0x6300e4005010801e006801600480100008a32e, 0x16c05e0150042007801600500120008932f, 0x9d00f403b00d408200680140008833d, 0x6300dc035008c01b00640150044009bb6803e00e00280058e340, 0x274037008c09e01f0026007001a00580100018b342, 0x10101c405d0144048007001200108351, 0x114043006c05e00e8028007001600480040008b36f, 0x1f407a01a003a00e003400a07370, 0x3c401b00440090268098025008e02209372, 0x2bb05fc07d00ec00501e00660168042006801800500100008e378, 0x1dc06100e803800a85379, 0x174049010403b001401800500100008937c, 0x7d0188050010801a00500100008837d, 0x3700bc05c014804600f06383, 0x6300e400900084385, 0x1740490104046006001000187386, 0x12c04700f803a006801600407390, 0x7d01ec023018804a011002e00b002a00900200060016004000600090393, 0xcb01f407701ac0c4017005601108394, 0x18c05f015c023014804400b80280090020004800c0010d395, 0x11c04400b802a009001e005801400089399, 0x27409901f4047018803800980180018939a, 0x3900240420008439e, 0x23406d014403900dc09800e801c00680160040b3a0, 0x101017405b0188050010863b0, 0x9f021c07d011c0620108038009801a00600100018c3b1, 0xdc02f0188044010803e0098024006801600500100008d3b8, 0x1bbb6805c0130046007801c001883c3, 0x4700dc023006c062017805a015004200e801c00580140048004000903ca, 0x19406201800540140042010073cd, 0x6501980620150050010804000e803800a801c005800c0018e3ce, 0x57014c07801a003800b8028008083d0, 0x5b011c04300e405e00f8016003883d2, 0xa402300f801c004853dc]
private def patchWords5_1 : List Nat := [0x7d01c405a01500480070012001083e1, 0x17f01f403b0024062010803c00b00160008a3fb, 0x77013c03b019004800e003600b8028009001c005801400480040009040b, 0x7901d4064007000e00106440, 0x3300a405e015805000f8646b, 0x7d018c06600e00280098646c, 0xec03301580500130546d, 0x17404d010405a00f803a00e07474, 0xaa94019003c3476, 0x27c065017c04d0124015003400900140e40250b478, 0x15c05300e802e00a0547e, 0x630174023019805200f803800a00260048a489, 0x18c066016804e012004000e803800a002600700160030d496, 0x1ec068019804601100400070016004800c0010b505, 0x1dc06700b802a00905506, 0x3d008c0520110042009801c00480040008a507, 0x7b01e4077027809c007801c00588508, 0x1a406e00b802a00905509, 0x1f404700ec03700c4062011004200c8026009001a00580100008f50a, 0x1a407200c802a0090550b, 0x1f40630160050012803a00e003400a002000700160030d512, 0x1a4062012804401085513, 0x63017403d0168058011003e00e803800d00280070016004800c00110514, 0x6301e803a00e002e00a06516, 0xdb006c00700040c8012004601008517, 0x1f4062018003400c00220080751b, 0x5d014404200680140008651c, 0x17c04500ec02500a0551d, 0x6b012004601004524, 0x1a806200e803000a8022007001200109569, 0x1dc04300ec027008c0580130048011802a00a002400800120010f578, 0x77010c03b008c011016004c012004600f803800d8028009002000580120011259d, 0x17c0590114023006c05c01200280098024008001c00580120010f5a3, 0x1f40750160050012855ae, 0x1dc074018803a00d0022008075b0, 0x10101d405d0154058014065b1, 0x7701cc05a012003a00a065b3, 0x10101ac05d010c04100f406200e802a0088a5bb, 0x40407701f0064017004800e802800700120010b5bf, 0x1140430104017019805a013004600d802c00680180028d5c1, 0x11c04300f4062017804400e0028008801600480040008d5c3, 0x10c039006c062017804400a001600480040008b5ca, 0x1dc05d00f406401880580140048011803a00e003400a00220070012001115d3, 0x5e016003e00e803800c065de, 0x19403d00c40580158050013804c012003a00e002800700120010f5df, 0x9d017405500f4031006c011002409a026008e0220c5e4, 0x55011403300c4023038007401c807001900620180c5eb, 0x4040770174045010c048011803a00e002800700120010d5f0, 0x7d011403d008c01b018805c016004c012004600e803800a001c0058004000925f1, 0x3d00d40250188048011803a00a002200700120010c5f3, 0x7d01dc03d00d40270160050012004600e803800b8c5f7, 0x4040750174055010c5605, 0x7d01980600160050012004601008608, 0x7700dc03100bc0190024064013804400f80340010c609, 0x8c04e012004601000280080760b, 0x1b40620140042010003c009001a00500040008b60c, 0x77010c023019005e0118044010003e00d002e00a00200048e613, 0x1d006200e8034008802000700160030961e, 0x77019c06a00e802e00a86623, 0x1f4063018406a00680180028762d, 0x3b009404c012004600a06651, 0x4040770174043012004600e803800a09656, 0xec039018804200f801e0068012004000a0008b659, 0x18c04b017001a006000a0018765e, 0x45010c04100ec033005c066013004600680180028c660, 0x55014405c00f002e00906667, 0x18c039008c01700f8028007001800489670, 0x35009c024003800a00106675, 0x1f4064018803a0090022008001a0008967b, 0x10c017017004c012004600f803a00b802c00a001a0048d67e, 0x63017c04b00ec039005c042008801a00600120028c684, 0x64017001403c00b802c00707685, 0xec0330278094007801a00600140048968a, 0x390064017001403e00e801e0068868b, 0x950164055014404700600100018868d, 0x1f405f018805a010801a004000a00089698, 0x6300e402d00ac05c01580420088020006801800480100028e699, 0x7d01d4063006801800480100028869b, 0x1ec07300d803000b0569f, 0x5d016c039018804200e80280068018004801000280060008e6a0, 0x1cc07100e802e00a056a2, 0x19c059012c03900dc07601880540118042010002e00a0d6a6, 0x5900e407c01d806401880540120042010003c00d802c00a0e6a7, 0x1f405f0188050010801a004000a000896ab, 0x4300e406200f801e006801600480100008a6ac, 0x1f405f005c0070014062010803c00b801a0060012004000a0008f6ae, 0x17404301e807401a001a0060010001896af, 0x7d01c4043001406200f003600b001a004000a0008c6b6, 0x174051010c07401a00600068018002896c7]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 14)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x900082017, 0x63002403e00884020, 0x71002406800e803400b802800108067, 0xec019002403e008850c4, 0xf403b017803e008850c8, 0x18c05b00c4021002407c0178050011003e00e803800d0018005800e001110d1, 0x264083007000e003050d3, 0xe4035002403e003850d8, 0x1f40610068018002850de, 0x3b002405a00f803c008860e4, 0x5b017803e00c001e004060ed, 0x5f011403400c002c0050010003080ee, 0x13c03b002407a016804a00f8022005890f2, 0x17c04f010c0150128018004870fd, 0x7b01ac063017405b013c04700dc027008401b0054011002400701f007801c00540148044010002e00a8018005800e0011c100, 0x1dc06100680180028510a, 0x19403f008c3115, 0x1d406500c002c00985120, 0x9701e407701ac01a006001200288122, 0x5d012404200c002a00886123, 0x53012403300a405e00f86124, 0x6d017c06a018804401086125, 0x5d016404000d00220080612e, 0xdc017001c03e00e801e00607131, 0x1b4062011004201005133, 0x40c07d00ec02d0190062016804c01200220080016004800c0010f136, 0x7d01ec063016c05900c40270094021006c019004400901d005e014004000f92137, 0xec02d002406400f80220050713d, 0x1b005c032009802000486144, 0x1f405f01a00660168058006801800289148, 0x1f407b01ac065017c049011c03300bc02b009c00d0024005033805c0168052013804a01100180019714d, 0x18c03f008c3150, 0x1dc073015c05300d803000b07151, 0x3b00840f4038807a01d006201808152, 0x6c015002400500c002c00987156, 0xc501f407b01ac0650025cc2030805a01280420068c157, 0x9d0174059014404b00600100028815a, 0x18c00901c80180018515e, 0x1cc07a018805a013804800d803000889161, 0x7d01c8018004800a001800400008163, 0x5c007001403e00e801e00607165, 0x4f010c04a00600120028616f, 0x3b002403e00d001600506175, 0x14405c013003400b001c005000e00309178, 0x3b00c400900f84187, 0x3b006c015003c009b0c803e00600160030a18e, 0x18c01b001407c00705192, 0x7d01c405d018805a01506196, 0x2405e016003e00e80180040719b, 0x11400f0178054010803e00e803800d002200780060000d1a1, 0x16c04500c002c009851a8, 0x16c03b002406c019805c011004200d802c008800c0018d1aa, 0x7b01ac03d00ec00900f8022005881bb, 0x7d01d40700060010002861d7, 0x1dc05f002407201a0066018005a013804a012003c00d802c0068018002911d8, 0x2c210064009005841ee, 0x1b00640090016eec00186201, 0x15c05301e806e01a05205, 0x7301c407a016804e0120620a, 0x2405e00f803a00c00180040720f, 0x16004a0068018004801000287218, 0x1dc073015c009017805a012003600c002c0060b21c, 0x53012404200d803000886232, 0x2407c01c80060010523a, 0x7701ac05f005c00901c805a013804a012003c00d802c0060e23f, 0x5e015803e00d803400c06244, 0x390064009017803e00686245, 0x3900d407c01b806400f06258, 0x1b005c00901c80660060625a, 0x57014404f002405e00606263, 0x13c03d01e80740188060016804a01080220080b268, 0x1d4071017c03b0024066018806000880200010b273, 0x1e806e01a004a010803200c002a00880120028b278, 0xd4027003800a00105289, 0x5d014404200e80340088628a, 0x2403e00e801a00600160038729c, 0x7d002407a018805a01500480108018004000a0010c29f, 0x1cc0630024056014004c00e803400b80280010b2b5, 0xf405e00f80300078018004072b6, 0x1ac05f012c32ef, 0x3b005c009001c07a01a806400f80360088a2f4, 0xd101f4071019403300bc05c014804e0110a2f6, 0x4f010c0460060012001862f8, 0x55013c05000e0030009862ff, 0x16404f00e4044010803600887302, 0x16c0580128018004801000287303, 0x1f406e01a003a00b802800807311, 0x3b00cc01b002409e02706326, 0x1b406700ec033006c009027000c00189330, 0x40c073016c05301f006c01707333, 0x3b00840d4032005a015004801008339, 0x17001c03e00e802e00786341, 0x8301f4063002401600386343, 0x40c05b04103345, 0x9017803e00e801a005001000388346, 0x17405900d002200805348, 0x164050010803600c002200807354, 0x3300bc0dc031005c014804e01108355, 0x7d018403300bc0c4017005201380440100a373, 0x5b014c05e00f803600c06374, 0x3b00840de03500c2017805a01500420100a375, 0xf8038007801a006001200407378, 0x7901b40900228018004000c00288383, 0xf8038007801a005801200407385, 0x17c049010803600c0022004800a00109389, 0x5301440980228018004801000288392, 0x1f406300fc02b00e0539e, 0x264059011403900bc02103380c4030093a1, 0x19c0090270092001853a5, 0x3900d407c01b803c00b063a7, 0x1ac05f013c03d00ec00901e8062016804a00c00220010d3ab, 0x3b0084015003c0c8016805401380480100a3bc, 0xd101f407301c40650170052011083c5, 0x27407d01e405d014409e0078018004093c6, 0x22c06b017404b0024016003873e3, 0x8c03e00f001e0070012003873ed, 0x90170044005800e001063f7, 0xec03e00c002000780160040006000093fb, 0xe4035002407c01c806400f803c00d893fc, 0x10405e00f803a00e0542c]
private def patchWords6_1 : List Nat := [0x4f00f4009017803e00c80140040844b, 0x170024007001406e018004e01008490, 0x7701cc07a016804e01206491, 0x1ac063013c04700b402103a006e01809498, 0x47002405e00f803400580140038851c, 0x24c0670260090007801a006001000189522, 0x5f016404100f003600b06525, 0x17c051013c0740188060010803c00d802c00600120028d555, 0x1f405f005c00701c8068016804e0120018004800a0010d559, 0x9d01f407901ac03b00cc01a00600120028a55c, 0x9027809800680180040655e, 0x1c405f014403b005c00901e80620168048010803c00d802c008801800111572, 0x3900d405c013804400f06577, 0x7d01d4072006001200286580, 0x17405900e404401080220080759f, 0xcf005c011003c0030158050010885aa, 0x3d00e40540108040008865af, 0x63004400903a00e601e0070018085b4, 0x9001c0050150052010065bd, 0x40c10401e835da, 0x7d01c406800e803400a065e0, 0x7d01dc06b03100c2017005601280440108a5e1, 0x164053013c05e00f803600c07617, 0x31409f017c04d012404703300c802509644, 0x40c07b017405901e004200e80340088964e, 0x5e016804200f803a00e00340088867e, 0x27405d012403d00c4011002c00903a008a0208b681, 0x7b01940fa03a80e4038808a02088689, 0x1f406b018c04f011c02d008401100240ea024006e01800160038f68b, 0x7b018c05b006c00901c0050011804401000160010c68e, 0x6b018c02d008401100240e601e00700180a698, 0x8b01f406b0024016003866ab, 0x3f00e40230130048011866ac, 0x24403d00cc0310094009001076ae, 0x3a401100240ea024008a020876b6, 0x7d01ec063016c031008401b0064011002405e0160050010003e00e106c7, 0x7d01ec05d010c0620068018004000a0008a6ca, 0x5901340f003a807801c006c01a886ce, 0xe9016404d004400b002407801c006c01a8a6d0, 0x5d010c07c0068018004066d6, 0x7100e407c01d8064018805c016804e012004600e803400a00220060010001926db, 0x63013c04700b4021004400903a007801c006e0180c6dc, 0x5d010c07801a003800a066dd, 0x63017404100f4009011003e00e803800d0028005800c0010e6e8, 0x17405500f40420100030008876ed, 0x5d010404200e802a00886718]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 14)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x2403e00883001, 0x9017803e00d04020, 0xfb017405b014c04501f007201908067, 0x6d017c04d018840c4, 0x19002403e00d040c5, 0x71002407c01c803a00d0028001080c7, 0x7d01c405d00ec033005c009018805a01300180018c0d1, 0x10101c4039008c03a00d0028007080d3, 0x9001c005017803e00e860da, 0x18c05f017403d006c00901c006000e803800d002e00b00280060004000110db, 0x3880e001d00700190062018070e0, 0xfdc071017c05d018805a00e8022007090e3, 0x1d4071007000e001050e4, 0x71015c017004400f002405e016880e9, 0x5b00ec009017803e00f0030006080ea, 0x3b002403e00d040ef, 0x5d002406000f8034005800c001080f2, 0x5f017405b00e406200b802800600120018a0f3, 0x57014c04c00b802c00a060f8, 0x5d0154052006001200286100, 0x15401501f006e019005c013804600700180018b104, 0x71002406000f803400586116, 0x17c05d016c062006001000187118, 0xe3017c04300f4023006c0190024811a, 0x27c06d01a406703b00e80398712b, 0x22c07d01ac03b00cc01b00247131, 0x7d01c403a00d002e00a06136, 0x6d017c05d01c0066018806000e803800d002a00a0c137, 0x6400900f803c00e8513d, 0x1e406f01b406b0174057015404d010403b00e4021006c011003c009022807a01d80700188060012003e00f000a0011b142, 0x3300c404e012004000806144, 0x1f407701ac0c40170056014804e01280440108b145, 0x17c04900e4035017005a00f003600680180028b14d, 0xdc02b01a006601805155, 0x2403e00d001a00585157, 0x17c05d016c03d018803000887164, 0x1b0024005b0804166, 0x65017c07001a805001306168, 0x17405b01c006a018804200d00220080916b, 0xd0024001aac00160050616f, 0x6d019c05f016c04500f4031006c009038807601c006a018806000b800e00112175, 0x1ac04500f4070018805a0160048011803e00e80300088d176, 0x3b7c03b003cee2017805a00f803800c001e0060b17c, 0x134043002405e00605180, 0x18806000d003000900220080718e, 0x7d01ac06000d002800806190, 0x1e4075007000e00105191, 0x1c4069004800a00105193, 0x154053013c046006001000187197, 0x101002407c019005c012003a00a00160010a19d, 0x5f011c03900d407601d0062017005600f0a19e, 0x101016c01b00240700188060017004c0120046010803a00e003400a0016001121a1, 0x1ec05f016c03b01c00620180030008891aa, 0x5f01340700188060014061b6, 0x5f015405100ec0700188060017003c00c002e00b0c1b7, 0x1ec06d002407c001051b9, 0x17405a012003a00e003400a071bb, 0x10101c405d00d0028008061bd, 0x38c05b0114041003c00901e806e01a00640180b1c2, 0x40405d016c062010851cb, 0x3ec06d016c04501040e2018071d8, 0x17c0190054009017051e4, 0x69017c05d012441fb, 0xfdc071017005a00f003a00707201, 0x1f4063017c03b008c03800c8028009002000580120010d20f, 0x17c05d016c039018803000887213, 0x7d01c406c00d002c00a0621c, 0x13c04300600120018521d, 0x40c07d01840380060521e, 0xc40240080012003800400007233, 0x1dc06b017c0170024072016804e012003c00d802c0060d23f, 0x1f405d01c0068018806000e003400c00280080b241, 0x7b01cc070015805001306243, 0x40405d00f4062016804200e803400889245, 0x1f4063017c03b008c03800d802e00b00280080016004800c0010f263, 0x1f407500d803000b001a006001200289273, 0x40405d016c06201085282, 0x6b017c05d01d807001b0062018003a00b802a005800c0018e285, 0x17c04b01140090270016003800a00109294, 0x5f017404d01c0062018003a00e003400a0a295, 0x6e01a8064018004e01106297, 0x6b017c05b011c024008862a4, 0x6d017c05d018805a00e803800d002a00a0a2b3, 0x5d016c0700198060011862bb, 0x101018405d006400901c003a00e082be, 0x1ec061006400901c052cb, 0x16c05300d803000b052ce, 0x3300c405a013804800e862d6, 0x1f406300e0028009852d9, 0x1ac05b006c00901c0060017004800e803800d0028005800e0010f2e0, 0xf5015404f011400b000406e01a80640180a2f4, 0x404071018405b018805c015804c00e80340088b303, 0x67017c05d00e803800d002800988305, 0x5d01e007001a006000e803800c00280080a306, 0xaa9405b002405e006001600407331, 0x6d014404500ac021038807001a80620180a336, 0x6b017c035016804e011803a0018834b, 0x5501e007001b806a019004e01288366, 0x27406700f403900c401e006001000189389, 0xeb002c00900040f401d0068018083ab, 0x55014405c007000e001063b0, 0x5f016c041012803000b002a00700160010a3bb, 0x17001c07a01b806a002863c9, 0x274093021407d015404500dc03300c4025006c015004400d00240070268098024008e020007601d006c0190062012004600e003400a1f3d8, 0x6c0190024005b0f053e3, 0xd400900f8032006053fb, 0x5b0024070018805e00b8028008001a006000a0018c440, 0x1cc06f017c055011403700cc0090200018005801400380040000f480, 0x53012407001a806201086484, 0x38c05f0174043006c0190024748f, 0x13c042010003400c002200807495, 0x16c043002405e00b802c00a00180018949c, 0x10101c405d016c44a0, 0x81017c04500f40370084009005800e0010a530, 0x5f016c04100ec03301406559, 0x5f010406c01a800c0028655b, 0x3b00dc07201a8048011804000800120028a560, 0x5f012403600c0022004800a00108561, 0x16c051002405c00105563, 0x5f016c04100f003600b001800480100028a564]
private def patchWords7_1 : List Nat := [0x17c04500dc033002408001d807401b006401800340060016005000e00111566, 0x6b017c05b0064009aae005c016004c012004600e003000a8e573, 0x154053013c07601c00620108758e, 0x17c05b011c05000d80300088759a, 0x17c04b00240980248018002875b3, 0xd00040f003980900230086020085dd, 0x24407d01cc0710024086001875e3, 0x3840ee039007c01b806a019075e4, 0x23407901b40090068018004075f2, 0x1ac0700040006000055fe, 0x3d00dc02b012004601006601, 0x17c07c01b806c019005c01387626]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 14)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x241001, 0x62013003c00e802a00906004, 0x47701c4065018c00700f803c00708005, 0x18c04c00a80260090500b, 0x7100ec031009c068019003e00f00240050a00c, 0x3f00b404401080400090600d, 0x63016c04900dc031004c00d017805000f803a007001a005801400090013, 0x174062013003c00a802400687015, 0x63017c04900a802400886016, 0x174049011c03a00a802400887017, 0x63017404c00f002a00906018, 0x7b01c406600f00320098601c, 0x60405d00f403b01400460098701d, 0x65017c04501304020, 0x77012404500f401b004c066017805000f80380070016005000400090023, 0x18c03f018004400905069, 0x18804c011803c00a802400687073, 0x181011c03b008405c013003c00b0808e, 0x3f009404c00a0026008060c5, 0x7018804c00f803c00a8024006880c6, 0x11403f008c30c7, 0x17405500e003000a850c9, 0x64018802a0090022008060ca, 0x18c03d00ec04c00a8024008870cb, 0x6c013001c05e0158050007870cd, 0x5f012404400a8024008860d1, 0x4700b802a009001e006801800580140008a0d4, 0x4c011003400b001c005000409202300840208080014004c012804600c8024008130d8, 0x3f008c05c013004600f060d9, 0x18c05d011c03b00b404c012003e00f00260050b0da, 0x7301c006c00d803000b802c00a080db, 0x63017404700f405e013004800a80220070a0dc, 0x1bc04f01d00700198062011804200580140008b0df, 0x174047001c064018805e00f8038006890e2, 0x17c04500b0028009850e9, 0x16403b009c023017803e0078016003890ea, 0x700180058014003800c002a008080ef, 0x5d012405e011803e00e0032009802000680160050c0f2, 0x7d01ac06c00d002c00a060f6, 0x4040610174038006050fd, 0x1a40ea038807a01e007001b006a01889107, 0x6300ec027008c03c00186109, 0xfc060012804401080240088710f, 0x17c064018805c013004400f002c00a00260080b112, 0x17404700ec0070190062013003e00f0038009001a0038d116, 0x1bc067018802e00a8024005801400089117, 0x68019802c00a00260080611a, 0x18c01b004c007014004c00f803c0090911b, 0x67017c064018804c00b00280098811f, 0x5f0134064018806001106121, 0x11c045012001a00505128, 0x6c00d001c07201900600048712a, 0x1dc06f00600120018512b, 0x63017c04700a80240088612d, 0x3e00ee03a807a01e007001b806a01909131, 0xf803600c001600405134, 0x6f00a4023003c06400f802a009002000700160008c13b, 0x5d0164074018805600e803800a8813d, 0x7801c003800c002a00986141, 0x71017405900e4035018806001400420100a142, 0x71018c0270178050011804000f803c00e802a00900160018e143, 0x1f407901bc062005801400087147, 0xaec04c011803000b00280098714c, 0x3f018004400a002600900220080814e, 0x17403b00dc05e011801e006801600500100008b14f, 0x5d017804600f8038009802000680140038a150, 0xf4035008c03e007801800407151, 0x65017c04c00a802400886152, 0x17c03300c4011003c00d00040ca0310098024008e023008a020805201111154, 0x5d012407001b006a01306156, 0x17405901d006201805157, 0x17403b00dc062012004600f001e006801600500100008d15d, 0x5f013404400900220080615e, 0x14c04f01d8070018804200e802e00a09160, 0x6500b002800984163, 0x404071017406201505166, 0x7b018c04900ec03701c0060014004c01280440090c16f, 0x17c04700a802400885171, 0x27c07501bc069018405f016c057014404b00e403500cc031009c023004400f003400b001c005000409801e807801c0062014801a0061f173, 0x5f017403d018003a00e003400b802c00a0018004000c0018e175, 0x5f011c0640188060012804400a00260080a178, 0x7b017404701c0062017803e00e001a0050a17a, 0x1b003400700f803c0070617c, 0x1f407501c003800c002a007000e00109180, 0x174051012001a00505182, 0xfc03b0190062018004400b002800980240080b187, 0x181010403b009c05c013003c00b08188, 0x11c03d00a405000f802a008801e00580140048b189, 0x7d01d403b00dc09e007801a00580140038a18a, 0x7501c402e00a80240080618b, 0x7d018407000e003000a8618d, 0x13004400d017803a00506192, 0x11c03d017805a012802a00887194, 0x1b005c00d007801c00186197, 0x17c05701d0062018005a015004200d803000b802c00a00140048f198, 0x5a016003a00e002a00a0619b, 0x11c013001c05c011003e00f00360090919d, 0x404061017404b00e803400a0719e, 0x181018c05d011c03d00ec05e00e002a00a00260078c1a0, 0x5f014c04901c006a018861a1, 0x5d011c03b003c05e013003e00f001a0050a1a3, 0xfc023018804c001851a4, 0x1b001c05c0158044007061a7, 0x3b008c00700f803c004861ad, 0x11c044010803600a8024008871ae, 0x4400f00140ca0260090023808c02280840208b1b3, 0x1b003400700c8024008061b9, 0x2aa5006421c2, 0x18c05d00ec007013002a009071ce, 0x17c04700a8024008851d3, 0xfc023018805c013003c001871d8, 0x1f407500dc033008c09e007801c006001600500120008d1dd, 0x17c04900a8024008851de, 0x69017c049018841df, 0x12803a00c803000a801a0048010002891e0, 0x1bc013003c00d01c00620060016001891e4, 0x1ac07000c0026008051e6, 0x34007001409c024008c0220086021091e9, 0x1bc04f008c070018805c011804200f803a00b801c00600120018f1ee, 0xb88403b00dc062013004600f803c009001a005000e0028d1f4]
private def patchWords8_1 : List Nat := [0x5d016c04701880600150050010881f5, 0x19c05b014c049026001e007001a00500120018b1f6, 0x27405d016c049025001a005071f7, 0x1ac0620150042010003c009801c001891fc, 0x9900e403700d40230058014000881fd, 0x1cc05d011c064018805e00f803800680140038b1ff, 0x18406600f0038009801a00187204, 0xfe4047011403e00e85207, 0x13003c05e015805000786209, 0x17c053012407001880600130032009802000680140038d20a, 0x1e80620068014003800a0008720e, 0x15c053012001a0038520f, 0x39008c0fa03a809a026008a02088216, 0x5d017803e00d8030006801400488217, 0x1010174062010801a005000a00088219, 0x5d018804c011803e00f003800c802600900200068014003800a0009021b, 0x65017404c011801a00506221, 0x5d00ec02701c80680198064018005e011803e00f0036009001a00510222, 0x7301c401a0038422b, 0xb884013000c322d, 0x5d012404c00c002c00a86236]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 14)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x15001c2001, 0x18804c00903004, 0x5d015404f012001800186007, 0x68018802e00b0028009802000580140008a00f, 0x1d00f803800c04012, 0x174062013003e00605015, 0x15c047012001a00385017, 0x17403d008c0070178054011803e0068901d, 0x62013003c00604020, 0x29005c015003c05e014003e00f08024, 0x190054202a, 0x49010c202f, 0x5d00a405e00f8036007001a00600140048a040, 0x3d00ec025018803e00a002200188067, 0x40405d018803800c002a008001a00509073, 0x5c015003c03e00e001a00607074, 0x17c0640188048010000600007075, 0x174049006c05e00f8038007001800580140038b079, 0x3d00ec025018803e00a00180018807f, 0x5d00f4039017804800f80280000808e, 0x69003c00d000c0ea01e807801c006e01b006a0188c0c6, 0x174041012001a006050c7, 0x5d016404800d0028008060ca, 0x5d0154015019005e012002400680180018a0cd, 0x3f0094062001840d0, 0x2d009403e006840d2, 0x17c037009407401a0062018003e00a001a0018b0d3, 0x62013003e00a0018001860d5, 0x174047001c062017803e00e001a003890d6, 0x5d017803e00e0032006801000380020000a0d8, 0x5d011c017004c062012003e00f003800c8026009001a0018e0d9, 0x17402b008c01b018804c00b8028001890db, 0xec007017804600f002e006870dd, 0x11c03b009c05c00f002a009070e0, 0x67016403d00e407c01b00640170054013004000d002c0088e0e1, 0x1b00f803c00b0026001860e2, 0x124025006c007013003e00f070e3, 0x268094022001a005050e5, 0x8602000120040006000060ec, 0x3e00e8038006840ef, 0xfec05d008c05e00f803c0050010003890f0, 0x174043012003e00e0018001870f1, 0x17c053014404b026001e006801800480100028b0f7, 0x26407d01e4065017c057012403900cc02f00a4021005c00f0034003000409600f003600d003000b0022007801c0049b0f8, 0x22405f012403300a409c007801c004890fc, 0x2e1bb87020fe, 0x3f018804c01204100, 0x2e1bb8702101, 0x17c06200a002600185107, 0x6f019c062005801400086108, 0x2f005c015003c05e014003e00f0810d, 0xf403e00e801a00505110, 0x40405d01240410094068013002c00a80280050b112, 0x5d00f402f00ac023006c062013003e0030a115, 0x17404900a4017005405e011803e00f00180018b116, 0x7d01bc069018803800c002600580140008a119, 0x2d80ac00f003600d003000b0711e, 0x5d00e4007000c05e00f8022007001a0060a11f, 0x17404900c002a00885123, 0x34005000c0b600f003600d003000b00240088b124, 0x2aa500ec037000407201a8048011804000f803400c80200048e125, 0x9e026001e006801200406127, 0x268098022001a00605128, 0x1ec07700c80260080512a, 0x3d00e4025006c0280050612e, 0xec0370094070019806000c0712f, 0x5d0124047005c01301a006200f803c00e00260068c130, 0x1dc06101a001a00605131, 0x2500f803a00a001a00506136, 0x5d00e4029009401b013004800f80160050a137, 0x8901a403300a409c007801c00488138, 0x1ac00600003139, 0x7901a00620128044010804000d002c00a00220080c13a, 0x5f011c06401880240088613c, 0x790184068018804a011004200d002c00a0a13d, 0x7d017c057011c029005c062012003e00f003600c002c006801800190140, 0x5900f403b00e402901f007201b006a0190062017004c012004000f801a00192142, 0xb701f4079017c057012404700e403300bc029008401700040b8007801c006801200414149, 0x5c015000c03e00e001a0060714b, 0x26008802180180018514e, 0x1e807401a001a0050514f, 0x5f012403b008c007019006200e003000a802800900200068e151, 0x1e807801a001a00605158, 0x1e0068019801800185159, 0x2e1b0064215a, 0x5f011c03b00cc09c0250088007801c006801800500120018e160, 0x1d0068018001400005168, 0x3d4015003c00501f006e01a806401809169, 0x1e405d016407401880560108716b, 0xb48ed2400583171, 0x1b004c00fad8801e00706179, 0xbe6ef9c0060317a, 0x17403d008c06200f802a00687180, 0x17403d017803e00e003400c801600500100030b188, 0x6c017018805c013002c007801c0018918a, 0x184007019006200f803600d0024008801a0060b18e, 0x1ec066014004600e802e00a001c00480100018b198, 0x4c012003800d002e00b00280060819d, 0xaac6ab2001031a1, 0x41001c04a011004200f803600d0024008801a0060c1a3, 0x19405d00e4007018805e012003e00d0022007001a0060d1a4, 0x12004000a0020000051ab, 0x1a00600120040000051ac, 0x1200460100006000051b9, 0x138048010000e000051bd, 0x11c03b0190062017003e00f002a009001a0018b1be, 0x1500480100014000051c0, 0x15004c0120014003051c1, 0x1b00680130048003051c3, 0x1b80680138048003851ca, 0x1e404900ac02301a006200b802800700140038b1cf, 0x130048011800c001851d0, 0x17403d00ec05e00f803800d802e006891d8, 0x168054012001a005051e1, 0x1b004c05c013001e001861e3, 0x16804e012001a003851e7, 0x1e80680168048006851e8, 0x17404800e003400a0020006071f4, 0x17401701900620128044010801a001891f6, 0x1e00680160048006051f7]
private def patchWords9_1 : List Nat := [0x168058012001a006051ff, 0x1a004800a03203, 0x13004800b002800305208, 0x1a006601200460018520a, 0x1d006801500480050520b, 0x160048011801800185215, 0xb802c00a000e0030521b, 0xd002c00a00140030521d, 0x15c04e012003a00b802800807220, 0xb0028009800c00185226, 0x5d015403d008c01bbe62b62017803e00a801c0050c227, 0x12c047003c0070078522e, 0x1b806800b802800385233, 0x1b006800b002800305238, 0x1d006800d002800505239, 0x174057012401b017805400f80300050923a, 0x1b013004801180400018623e, 0x17404900f4023006ef98ad8805e013003e00a801c0050d23f, 0xb8028008000e00005241, 0x7900f402b01a00620128044010802e00a00240050c246, 0xd0028008001400005248, 0x11c05c011003c00d802e0090724c, 0xe0028009801800185250, 0x16004800e002800605259, 0x16403901f00620150048010804000f003600b802c00a002400600120019125c, 0x69019c098007801a00480100018825e, 0x15004800d00280050525f, 0x1a405d012c017003c00b000c0ec0270096023007a01e007001b806c01891260, 0x3ac07d01dc07501a405d012c03b0084017005400f002c0030270096025008e020805a015004801017263, 0x7d0174059018803600c002c00680120028a264, 0x16804800e802800685265, 0x1e006800e002800605266, 0x2e1d005c01500044267, 0x1e806800e802800685268, 0x1a006600a002600185269, 0xe803800a001a0060526a, 0xbb7eee00058326c, 0xe803400a001a0050526d, 0xe802e00a001a0038526e, 0x19407a00680180050526f, 0x2f9b00642270, 0x25008c022001400305274, 0x1b0068019800c00185275, 0x230088021800c00185276, 0x1a0066018000600005279, 0x1b806c01a000e0030527a, 0x1e806e01a001a0038527b, 0x1d006c01a00140030527c, 0x2edf005c2280, 0x9a022001a006001400386281, 0x7a01a001a006001400386285, 0x7d01c406f01b001400306286, 0x9f025c089007801c005801400408288, 0x7901b0068005000e00306289, 0x7d01a006600600060000628a, 0x3b0094050013004600b06291, 0x11c0110188054012004200c8026008001a005800e0008d292, 0x9400f00f803c00e001a00587299]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 14)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 97 768 tree9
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
  checkChunk 12 4095 97 715 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (hv : ∀ c ∈ makeRecipeCore 15054720 0 ps7 [] 2633 c7_fullinput, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c7_full

private theorem c7_full (h0 : CheckpointCase_c7_full.chunkGoal0) (h1 : CheckpointCase_c7_full.chunkGoal1) (h2 : CheckpointCase_c7_full.chunkGoal2) (h3 : CheckpointCase_c7_full.chunkGoal3) (h4 : CheckpointCase_c7_full.chunkGoal4) (h5 : CheckpointCase_c7_full.chunkGoal5) (h6 : CheckpointCase_c7_full.chunkGoal6) (h7 : CheckpointCase_c7_full.chunkGoal7) (h8 : CheckpointCase_c7_full.chunkGoal8) (h9 : CheckpointCase_c7_full.chunkGoal9) (h10 : CheckpointCase_c7_full.chunkGoal10) : ReplayGoal 15054720 0 [] :=
  recipe_sound (pairPermsOK (ps := ps7) permsOK7) (by decide)
    (fun v => CheckpointCase_c7_full.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop := CheckpointCase_c7_full.chunkGoal0 ∧ CheckpointCase_c7_full.chunkGoal1 ∧ CheckpointCase_c7_full.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c7_full.chunkGoal3 ∧ CheckpointCase_c7_full.chunkGoal4 ∧ CheckpointCase_c7_full.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c7_full.chunkGoal6 ∧ CheckpointCase_c7_full.chunkGoal7 ∧ CheckpointCase_c7_full.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c7_full.chunkGoal9 ∧ CheckpointCase_c7_full.chunkGoal10 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨c7_full h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
