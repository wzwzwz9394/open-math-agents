import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps164 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK164 : ps164.all (permOK (FixedA 220795392)) = true := by decide +kernel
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

private def c164_n12input : List Nat := [0x224001088400200c400440180080488011005002010a0040a0200821040100a080208110040822008801401002280220030041006008040c010a0040204208040141008104201004840220048042009008021201100140200228043000808804101040820204104044010808, 0x801402002280420030081006010040c020a00404042080801410108042020208404009080840090104012020042404200280800450106001020a002040a004080c008108041020408204041040840108104021020104204150000430800082300010290002016000401c0008, 0x40210401042081500008150001061000208a000408c00080c400101480020150004016000801c00102240020884004028400820880100310021006004100c0080418010280802011100401220084014010082802008500405010081082010050402100880408110080822010, 0x82804008500805010101082020050404100880808110100822020801404002280820030101006020040c040a00408042081001410208042040208408009081040090204012040042408200281000450206001040a002080a004100c00820804104040820804104104010820, 0x6001080a002100a004200c0084080410804082100410420401084040210801042101500010150002061000408a000808c00100c400201480040150008016001001c00202240040884008028401020880200310041006008100c0100418020280804011100801220104014020, 0x310081006010100c0200418040280808011101001220204014040082808008501005010201082040050408100881008110200822040801408002281020030201006040040c080a0041004208200141040804208020841000908204009040401208004241020028200045040, 0x8042100208420009084040090804012100042420200284000450806001100a002200a004400c0088080411004082200410440401088040211001042201500020150004061000808a001008c00200c400401480080150010016002001c0040224008088401002840202088040, 0x1480100150020016004001c00802240100884020028404020880800310101006020100c0400418080280810011102001220404014080082810008502005010401082080050410100882008110400822080801410002282020030401006080040c100a0042004208400141080, 0x801420002284020030801006100040c200a00440042088001411008042200208440009088040091004012200042440200288000451006001200a002400a004800c0090080412004082400410480401090040212001042401500040150008061001008a002008c00400c40080, 0x40214001042801500080150010061002008a004008c00800c401001480200150040016008001c01002240200884040028408020881000310201006040100c0800418100280820011104001220804014100082820008504005010801082100050420100884008110800822100, 0x82840008508005011001082200050440100888008111000822200801440002288020031001006200040c400a00480042090001412008042400208480009090040092004012400042480200290000452006001400a002800a005000c00a00804140040828004105004010a00, 0x4888001051000045200400640010828002085000022a004020c0020418002083001500100150020061004008a008008c01000c402001480400150080016010001c02002240400884080028410020882000310401006080100c1000418200280840011108001221004014200, 0x20242001048400109080009210000a42100028410005081000a1010014201002840010508028040804808100501020060204012040804208100421020044204001840820088100809020011204000a408004281000250208006040020c0818808002901000a022000444400, 0x180421008084081010808202100240421004084100810804102100420421002084100410804082100210420022084000c108400421020084201010840102108004421000284210008840801108080221004044200208840011108000a210000c42100048410009080801210, 0xc24100044810008900801120020224001044800108900009120000a241000248100049010009201001240100248001049000109206000420a000840a001080c00210440042028008408801080500210410042042008401401080180210108042011008401201080140210, 0x1080240110048012009001401200180241008048081009008201200240241004048100809004101200420241002048100409004081200210240022048000c090400412020082401010480102090004412000282410008480801090080212004042400208480011090000a120, 0x4041800208300011060000a0c0000c181000430100086008010c00202180010430001086000090c0000a181000230100046010008c01001180100230001046000108c06000240a000480a000900c00120440024028004808800900500120410024042004801400900180120, 0x4100180420030014006001800c01080180110030012006001400c00180181008030081006008200c00240181004030100806004100c00420181002030100406004080c00210180022030000c06040040c02008180101030010206000440c00028181000830080106008020c0, 0x885010008a00401140020228001045000028a00003140400128040025002004a000809400021280000a5010002a010005400800a8008015000301101004220040844004088800111100400a2000054406000180a000300a000600c000c04400180280030088006005000c0, 0x6000500a000a00a001400c0028044005002800a00880140050028041005004200a00140140018028010805001100a00120140014028001805004080a00410140012028080205008040a00208140400828040105001020a00084140001828080085004010a002021400204280, 0xd0032841006448200c88840194048032029006440600c802c0194804032840806502100c811201900a4032480406430080c84810190122032100c06400980c83008190411032012206408240c80848190205032010a064100c0c8081819000703230014002082800082500, 0x260520c020a402441481048290205052010a0a4100c148003829b000033900006690000cc600019c200033240006618000cc8800198900033810006682000ca4200190c40032128006503000c98100191220032224006405800c80700193010032482006482400c8228019, 0xa08005290800a431001484a002940c005260400a4488014889002900e005260200a49040149048029045005201a00a50820148904029110805280900a4052014880c029005805290080a5081014a042029022405201480a49008148601029090205240440a40488148403029, 0x580929008125081024a0420490224092014812490082486010490902092100c12400982483008490411092012212408242480848490019092040a12402142482018490103092000e126c00014e400029a40005318000a7080014c900029860005322000a6240014e040029, 0x103112000e226c00024e400049a4000931800127080024c90004986000932200126240024e040049a080092908012431002484a004940c009260401244880248890049016009260201249040249048049045009201a0125082024890404911080928090124052024880c049, 0xc080112908022431004484a008940c011260402244880449808089241011208a0225082044890408911081128090224406044802c08948041128408225021044811208924021121804224240844840308900261120c0222410444480488890209112040a2240214448201889, 0x42082122410424442084a024109101821200b0425201084a1021094084212044842490088486011090902212100c424009884830090904112120122424082484810290900852120806424001c84d800089c8001134800226300044e10008992001130c00226440044c480089, 0x264120c028241045048048a09020941200328240815048042a090403412000e826c00084e400109a4002131800427080084c90010986002132200426240084e04010948402121880424250084a060109302021224404244480849808109241021241204241140848068109, 0x8c004138400826480104c30020991004131200827020104a4202090c4041212808250301049810209122041260208249041049048209045041201a0825082104890420911084128090824406104802c209480441284088250211048112209240241218048242409048403209, 0x420806224100c4442018a024031014806220300c4016018a102031408406204480c402901892010310c0206212040c480881880910310806062004c0c41804188208831009106204120c4042418800c8310205062010a0c4100c18808183100070636000827200104d200209, 0x4110a20122144082428808485100190a2040a144021428820185101030a2000e146c00018d200031c20006324000c6180018c880031890006341000c431001884a003140c006260400c4488018889003120a006202c00c40380189808031241006241200c41140188068031, 0x40c00a26040144488028889005120a00a202c0144038028980805124100a24120144114028806805142080a22410144442028a02405101480a22030144016028a40205142040a28108144089028805205124020a21804144240828901105101220a2100c1440098288300851, 0x2241220148244900848860109109021224044244048848840309100261220c02244104448804889102091220212244006448810289100851220806244040c488003891b0000a34800147080028c90005186000a32200146240028e040051a0800a2908014431002884a0051, 0x205222010a444100c88808191100072236000246900048c9000918600123220024682004884a009140c01226040244488048889009120a012202c0244c040489208091209012208a0244034048890409111081228090244052048880c09100581229008245081048a042091, 0x20a022202c0444038088980811124102224120444114088806811142082222410444442088a02411101482222030444016088a1021114084222044844402908892011110c02222120444480888880911110806222004c444180488820891100912220412444042488800c911, 0x4110c20122184082430808486100190c2040a184021430820186101030c2000e184310208880c41102248220149044009a088300c110205822010b044001e08d800111a4002232400446180088c880111c080223410044431008884a011140c022260404444880888890111, 0x9400c28180184c08030891006111200c24140184058030807006130100c24820184824030822806100d00c28410184482030888406140480c20290184406030802c06142040c28108184089030805206124020c21804184240830901106101220c2100c1840098308300861, 0x12081422210284406050802c0a14204142810828402905092010a10c02142120428480885080910a100261420c0228410445080488a10209142021228400645081028a100851420806284040c5080038a1b0000c34800186180030c880061c0800c341001852100308620061, 0x122442100c8840099108300a21041144201228840825108084a210019442010a884100d108081a2100074436000286900050c3000a1c080143410028521005084a00a140c0142604028448805088900a120a014201c0284c0405092080a1209014208a0284034050a1040a1, 0x91004438100886820110a4202210c40442128088503011098102211220442224088482811080b022100e044260208849041109048221045044201a0885082110890422111084428090884052110880c22100584428408885021110811222100a444248048843009108481221, 0x90228240445040488a0840314100262820c025041044a08048941020928202125040064a0810294100852820806504040ca08003941860084290810844882109208421045084201a1084052210880c42100588429009084048a10801342106018436000886900110c300221, 0xb00028348005063000a0c900141860028322005062400a0e040141a08028212805050300a09810141122028222405048280a080b014100e028260205049040a09048141045028201a05044820a08884141404828220305040160a0a102141408428204485040290a08601141, 0x24104824120904114120806824142084822410904442120a02424101484822030904016120a10224140844820448904029120860124109024824044904048920840324100264820c029041045208048a41020948202129040065208102a4100854820806904040d208003a41, 0x5830284086050210c080521810c0230212046040488c08403181041130201226040824c0808498100853020806604040cc08003981b0004834800906480120c3002419100482908090431012084a024140c04826040904488120889024120a048202c09040381209808241, 0x24109020149204300a40840348100269020c032040246408102c81000790360006069000c0c900181890030341006043100c084a0181302030224406044480c09050181016030201c0604c040c09208181209030208a06040340c0a104181120830222106050120c0880c181, 0xd06028410c04482180888430140486020290c04406180802c30142046028108c04089180805230124026021804c0424098090113010122602100cc040099808300b0104116020122c040825808084b010019602040ac040215808201b010103602000ec063002408620481, 0x1807280080e420101c8102039008407240040e420081c8201039010207200440e400181c8080839000507200060e6c00180d20030192006032200c05210180862030109406028180c04c08180891030111206024140c04058180807030130106024820c048241808228301, 0x240007218000e608001ca10003912000720c000e604001c8880039090007301000e502001c9040039404007210800e411001c80a003900c007240400e440801c8110039012007200c00e480401c8808039041007201200e401401ca004039100807204100e404201c8024039, 0x500b2801016440202c810405901080b2009016400602ca00205908040b2040816402102c801205920020b2100416410082c808105900220b2000c16410042c808085900810b2002216400242c800285900030b380000e680001cc800039300007310000e520001cc200039, 0xa0000b32000164c0002cc40005948000b3080016490002c860005982000b2840016448002c830005981000b2220016424002cc04005940800b2410016501002c842005904400b2028016403002c881005902200b2024016402802c803005920100b2202016410402c8048059, 0x4080132410026501004c82200990140132018026440804c81100990060132402026440404c82080990090132801026440204c81040990048132003026500104c84020990204132010826400904c84010990402132020426400884c80030990009132000a264000c4ce000059, 0x4004232100846408108c80421190024232400446420088c82011190102232004446400188c82009190201232020246400448ce000099a0001332000264c0004cc4000994800133080026490004c86000998200132840026448004c83000998100132220026424004cc040099, 0x3000233100046520008c92001190c00232840046448008c83001198100232220046424008cc0401194080232410046501008c84201190440232028046403008c90101191020232044046401808c90081191010232082046401408ca0041191008232021046401208c800c119, 0x600d240201a4404034820806900900d200a01a5002034880406902080d202101a4012034800c06940040d210081a4081034804206900240d240041a4200834820106901020d200441a4001834820086902010d202021a4020434800286900030d3800046680008cc800119, 0x22152000c2a400245480028a9000315380001a6800034c80006930000d310001a5200034c20006924000d218001a6080034a10006912000d20c001a6040034888006909000d301001a5020034904006940400d210801a411003480a006900c00d220401a40480348050069, 0x840015248002a4300054c1000a9420015224002a4180054c0800a9110015212002a6020054a0400a9208015280802a411005480a00a9102015240202a440405482080a9009015280102a440205480840a9001815280082a408105480420a9200215210042a410085480810a9, 0x84045208808a40501148060229102045200c08a44041148208229009045200a08a50021148804229010845200908a4006114a002229080445201088a48009148401229040245202048a40019148200a290101452000a8a7000054d0000a9900015260002a6200054a4000a9, 0x8429200485248008a48401149040229202045240088a48003149040129200125240014a48001949c00045340008a64001149800229880045290008a610011492002290c0045304008a50801148900229060045302008a44401148480229808045281008a4820114a020229, 0xc0029304005250800a48900149060029302005244400a48480149808029281005248200a4a020149084029208805240500a48060149102029204405240280a48030149201029220205241040a48048149400829220105240420a48024149001829280085242010a48102149, 0x6049220209241041248048249005049280109240821248084249001849280089242011248102249008449200489248009248401249040249202049240089248003249040149202029240045248004a49000549380005264000a49800149880029290005261000a49200149, 0x80231208046240408c48011189000631202026240044c4e000249a0004932000924c00124c40024948004930800924900124860024982004928400924480124830024981004922200924240124c040249408049241009250101248420249044049202809240301248110249, 0x480031308006249000c48600189820031284006244800c48300189810031222006242400c4a040189404031210806241100c480a0189102031200c06248040c48808189041031200a06244020c48084189004831200306250010c48402189020431201086240090c49001189, 0x9006128100c24820184a02030908406120880c248081848810309022061200c0c244041848208309009061200a0c25002184880430940046121008c24081184804230900246124004c24200984820130901026120044c240019848001b09c0003132000624c000c4c400189, 0x500e220101c4042038800c07102040e201081c4009038900107104020e202041c4008838800307104010e204021c4040438804087100110e200121c40014388001871c0006132000c24c00184c40030948006130800c24900184860030942006122400c241801848880309, 0x2416240042c410085880810b10022162000c2c410045880808b1008116200222c4002458d00007190000e260001c4900038890007106000e222001c4820038822007101400e201801c4808038881007102200e202401c4028038803007120100e220201c41040388048071, 0x1012a201025440044a8800495100052a200065441802188110431006086220210c40822188012431080286200130c4c0005892000b1060016222002c482005890100b1102016201402c401805890080b1101016208202c402405880280b1100816202102c408105880420b1, 0x24002a224005441800a8c08015111002a241005450100a880a015120202a220405440880a8809015100a02a200c05448040a8880815104102a201205440140a8880415102082a202105440120a8800c15100242a240045441008a8808115100222a2000c5441004a88100951, 0x34c2082124420124881024910084922000d244001648c800191300032248006444400c8904019100c032240406444080c88090191101032200a06444020c8800c191008432200486441008c88081191000632202026440204c88008991000532200066464000a89800151, 0x36820c0128408825080304a1041094200a1284006250980026111004c20880984050130806026110204c20240984028130803026120104c22020984104130804826100504c22010984042130804226100244c20804984040930801126102014c202029840205308008a61, 0x10f26000d044801a0830034120806820180d044081a0811034101206820140d040181a0900834110106820120d040141a0880434100486820030d040811a0804234100246824004d041009a080813410022682000cd040805a08080b4100816820022d040025a08002b41, 0x12b300002e500005c90000b9100017210002e410005c81000b9010017201002e401005c80100b9001017200102e400105c80010b9000117300001e500003c900007910000f210001e410003c810007901000f201001e401003c801007900100f200101e400103c8001079, 0x14d300006650000cc9000199100033210006641000cc8100199010033201006640100cc8010199001033200106640010cc8001199000133300005650000ac900015910002b210005641000ac810015901002b201005640100ac801015900102b200105640010ac8001159, 0x29630000d250001a4900034910006921000d241001a4810034901006920100d240101a4801034900106920010d240011a48001349000169300009a5000134900026910004d210009a4100134810026901004d201009a4010134801026900104d200109a40011348001269, 0x220028004005010700a010e0140418028043005000600a020a0140214028082005008400a0008014020c028041005000200a02020140204028080005008000a0000014ff9c017f3f802ff93c0590004b1040096204012c404025880404b1004096200412c400425880024b1, 0x400038040007000000e0030014045c02808b005011500a02280140050028049805009200a00240140244028048005001000a021e0140438028007005010d00a011a0140430028046005000c00a0216014022c028085005008a00a00140140424028044805000900a0210014, 0x234038006807010c00e011801c0030038085807008b00e021401c0228038084807008900e021001c0220038083807008700e020c01c0218038003007010500e010a01c0410038042007000400e020601c020c038001807010200e010401c0008038080807008100e000201c, 0x180480828090085012000a024021004804180900030120204024020804800100900810120200024020004800c807011800e022e01c045803804a807009400e022601c0448038009007009100e012001c0040038087807008f00e001e01c0438038047007000e00e021a01c, 0x26404804c0090097012012c024025404800a80901140120128024044c04804980900920120222024004404808800900900120020024043c048087009010d012011a0240230048085809008b012001602404280480450090089012021002400200480838090087012010c024, 0x40006804000d0010016011e02c043805804680b010c016011602c042805804480b0088016010e02c001c05808300b0105016010a02c001405804200b0083016020402c020805808080b0081016010002c0000058010009009f012013c024047404808e009011b0120134024, 0x23c06800780d010e01a011c034003806808680d008d01a001a034043006804600d000c01a0216034022806808480d008901a0210034022006808380d008701a020c034021806808280d010401a0108034001006808180d008301a0006034020806808080d008101a0002034, 0x43407804680f000d01e021803c023007800600f010b01e011603c042807804480f010801e011003c021c07808300f008601e020a03c021407800280f008401e010603c000c07808100f000201e020203c020407800080f010001e010003c000007800880d011001a0020034, 0x438088047011008d0220218044042c088045811010a022011404404240880448110009022021004402200880838110087022000e044021808804281100840220206044020c08800181101020220004044040408804081100010220200044020008800780f008e01e001c03c, 0x5c08804b0110095022002a0440250088089811001302202240440048088048811001102202200440240088008011010f022011e044]


namespace CheckpointCase_c164_n12
private def coreWords_0 : List Nat := [0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1d03200c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1f01601c3, 0x1501e01c3, 0x1f0160243, 0x130220243, 0x1d02a02c3, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1902a03c3, 0x1b0260443, 0x1d0360443, 0x1d0320543, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143, 0x5f0921143]
private def coreWords_1 : List Nat := [0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143, 0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3]
private def coreWords_2 : List Nat := [0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243]
private def coreWords_3 : List Nat := [0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3, 0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xf91da3843, 0xfb1da3843, 0xff1da3843, 0xef1ce38c3, 0xf91da38c3, 0xf91de38c3, 0xff1ce3943, 0xf11d23943, 0xf71d639c3, 0xf51de39c3, 0xf71de39c3, 0xfb1ee39c3, 0xf91ea3bc3, 0xf91ee3bc3, 0x768e101a0044, 0x7d8e10360044, 0x748e301200c4, 0x768e301a00c4, 0x748e50120144, 0x768e501a0144, 0x7a8e502a0144, 0x7d8e703601c4, 0x758e90160244, 0x788e90220244, 0x798e90260244, 0x7a8eb02a02c4, 0x798ed0260344, 0x788ef02203c4, 0x798ef02603c4, 0x7a8ef02a03c4, 0x7a8f102a0444, 0x668c105a0844, 0x6b8c106e0844, 0x6c8c10720844, 0x6d8c10760844, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x648c305208c4, 0x668c305a08c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6e8c307a08c4, 0x6f8c307e08c4, 0x638c504e0944, 0x648c50520944, 0x668c505a0944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x658c705609c4, 0x678c705e09c4, 0x6a8c706a09c4, 0x6b8c706e09c4, 0x6d8c707609c4, 0x6f8c707e09c4, 0x658c90560a44, 0x688c90620a44, 0x698c90660a44, 0x6b8c906e0a44, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6a8cb06a0ac4, 0x6b8cb06e0ac4, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6d8cd0760b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x698cf0660bc4, 0x6a8cf06a0bc4, 0x6b8cf06e0bc4, 0x6c8cf0720bc4, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0x6b8d306e0cc4, 0x6d8d30760cc4, 0x6c8d50720d44, 0x6e8d507a0d44, 0x6c8d70720dc4, 0x6d8d70760dc4, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x558a10961044, 0x568a109a1044, 0x5b8a10ae1044, 0x5c8a10b21044, 0x5d8a10b61044, 0x5e8a10ba1044, 0x5f8a10be1044, 0x538a308e10c4, 0x548a309210c4, 0x568a309a10c4, 0x578a309e10c4, 0x598a30a610c4, 0x5c8a30b210c4, 0x5e8a30ba10c4, 0x5f8a30be10c4, 0x538a508e1144]
private def coreWords_4 : List Nat := [0x548a50921144, 0x568a509a1144, 0x588a50a21144, 0x5a8a50aa1144, 0x5c8a50b21144, 0x5d8a50b61144, 0x5f8a50be1144, 0x558a709611c4, 0x578a709e11c4, 0x5a8a70aa11c4, 0x5b8a70ae11c4, 0x5d8a70b611c4, 0x5f8a70be11c4, 0x558a90961244, 0x588a90a21244, 0x598a90a61244, 0x5b8a90ae1244, 0x5e8a90ba1244, 0x5f8a90be1244, 0x5a8ab0aa12c4, 0x5b8ab0ae12c4, 0x5e8ab0ba12c4, 0x5f8ab0be12c4, 0x598ad0a61344, 0x5c8ad0b21344, 0x5d8ad0b61344, 0x5f8ad0be1344, 0x588af0a213c4, 0x598af0a613c4, 0x5a8af0aa13c4, 0x5b8af0ae13c4, 0x5c8af0b213c4, 0x598b10a61444, 0x5a8b10aa1444, 0x5d8b10b61444, 0x5e8b10ba1444, 0x5b8b30ae14c4, 0x5d8b30b614c4, 0x5c8b50b21544, 0x5e8b50ba1544, 0x5c8b70b215c4, 0x5d8b70b615c4, 0x5e8b90ba1644, 0x5e8bb0ba16c4, 0x458810d61844, 0x468810da1844, 0x4b8810ee1844, 0x4c8810f21844, 0x4d8810f61844, 0x4e8810fa1844, 0x4f8810fe1844, 0x438830ce18c4, 0x448830d218c4, 0x468830da18c4, 0x478830de18c4, 0x498830e618c4, 0x4c8830f218c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x438850ce1944, 0x448850d21944, 0x468850da1944, 0x488850e21944, 0x4a8850ea1944, 0x4c8850f21944, 0x4d8850f61944, 0x4f8850fe1944, 0x458870d619c4, 0x478870de19c4, 0x4a8870ea19c4, 0x4b8870ee19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x458890d61a44, 0x488890e21a44, 0x498890e61a44, 0x4b8890ee1a44, 0x4e8890fa1a44, 0x4f8890fe1a44, 0x4a88b0ea1ac4, 0x4b88b0ee1ac4, 0x4e88b0fa1ac4, 0x4f88b0fe1ac4, 0x4988d0e61b44, 0x4c88d0f21b44, 0x4d88d0f61b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x4c88f0f21bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4d8910f61c44, 0x4e8910fa1c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4c8970f21dc4, 0x4d8970f61dc4, 0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x738e30ce18c4, 0x7c8e30f218c4, 0x778e70de19c4, 0x7a8e70ea19c4, 0x7b8e90ee1a44, 0x7e8e90fa1a44, 0x788ef0e21bc4, 0x6b8c112e2044, 0x6c8c11322044, 0x6e8c113a2044, 0x6f8c113e2044, 0x638c310e20c4, 0x668c311a20c4, 0x698c312620c4, 0x6c8c313220c4, 0x6e8c313a20c4]
private def coreWords_5 : List Nat := [0x6f8c313e20c4, 0x638c510e2144, 0x648c51122144, 0x688c51222144, 0x6a8c512a2144, 0x6c8c51322144, 0x6f8c513e2144, 0x678c711e21c4, 0x6a8c712a21c4, 0x6b8c712e21c4, 0x6d8c713621c4, 0x6f8c713e21c4, 0x658c91162244, 0x698c91262244, 0x6b8c912e2244, 0x6e8c913a2244, 0x6f8c913e2244, 0x6b8cb12e22c4, 0x6e8cb13a22c4, 0x6f8cb13e22c4, 0x698cd1262344, 0x6c8cd1322344, 0x6d8cd1362344, 0x688cf12223c4, 0x698cf12623c4, 0x6a8cf12a23c4, 0x6b8cf12e23c4, 0x6c8cf13223c4, 0x698d11262444, 0x6a8d112a2444, 0x6d8d11362444, 0x6e8d113a2444, 0x6b8d312e24c4, 0x6d8d313624c4, 0x6c8d51322544, 0x6e8d513a2544, 0x6c8d713225c4, 0x6d8d713625c4, 0x6e8d913a2644, 0x6e8db13a26c4, 0x788e51622944, 0x7b8eb16e2ac4, 0x7c8f71722dc4, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0xd8120220080085, 0x600a8110100140086, 0xd8180220200085, 0xd81a0220280085, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0xf01b0240380105, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0xd81802c0200305, 0xd81a02c0280305, 0xf01b02c0380305, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0xf81b03003c0405, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0xf81b03403c0505, 0x7c0e81a01e0340506, 0xf81e03603c0705, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8148200140240006, 0x941102100a0080086, 0x158220420080085, 0xa0128210100140086, 0xb41282101a0140086, 0x158280420200085, 0x1582a0420280085, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0x1702b0440380105, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186]
private def coreWords_6 : List Nat := [0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0x9c1302500e0180286, 0xb0140250180200286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0x1582804c0200305, 0x1582a04c0280305, 0x1702b04c0380305, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x1782b05003c0405, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782e05603c0705, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe0188300100040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xd01983000800c0006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0x1d8320620080085, 0x1d8380620200085, 0x1d83a0620280085, 0xf41d03101a0280086, 0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0x1f03b0640380105, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xe01b0350100180286, 0xf01c0350180200286, 0xf01c8350180240286, 0xf41e03501a0300286, 0xf81b83601c01c0306, 0x1d83806c0200305, 0x1d83a06c0280305, 0x1f03b06c0380305, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83e07603c0705, 0xfc1e83c01e0340606, 0x108208400040040006, 0x120208400100040006, 0x128208400140040006, 0x11c2104000e0080006, 0x124210400120080006, 0x1242184001200c0006, 0x11c2204000e0100006, 0x128220400140100006, 0x128248400140240006, 0x1142104100a0080086, 0x258420820080085, 0x258480820200085, 0x2584a0820280085, 0x1342504101a0280086, 0x124228420120140106, 0x1382384201c01c0106, 0x1382484201c0240106, 0x2704b0840380105, 0x1182204300c0100186, 0x130220430180100186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x128230440140180206, 0x1342504401a0280206, 0x1342604401a0300206, 0x130248450180240286, 0x1342604501a0300286, 0x1382384601c01c0306, 0x2584808c0200305, 0x2584a08c0280305, 0x2704b08c0380305, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784e09603c0705]
private def coreWords_7 : List Nat := [0x13c2684c01e0340606, 0x148288500040040006, 0x168288500140040006, 0x15c2905000e0080006, 0x164290500120080006, 0x1642985001200c0006, 0x15c2a05000e0100006, 0x1682a0500140100006, 0x1682c8500140240006, 0x1542905100a0080086, 0x2d8520a20080085, 0x2d8580a20200085, 0x2d85a0a20280085, 0x1742d05101a0280086, 0x1642a8520120140106, 0x1782b85201c01c0106, 0x1782c85201c0240106, 0x2f05b0a40380105, 0x1582a05300c0100186, 0x1702a0530180100186, 0x1782b05301c0180186, 0x1702c0530180200186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x15c2b05400e0180206, 0x1682b0540140180206, 0x1742b85401a01c0206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x1702c0550180200286, 0x1702c8550180240286, 0x1742e05501a0300286, 0x1782b85601c01c0306, 0x2d8580ac0200305, 0x2d85a0ac0280305, 0x2f05b0ac0380305, 0x17c2f05701e0380386, 0x2f85b0b003c0405, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x2f85b0b403c0505, 0x17c2e85a01e0340506, 0x2f85e0b603c0705, 0x17c2e85c01e0340606, 0x188308600040040006, 0x1a8308600140040006, 0x19c3106000e0080006, 0x1a4310600120080006, 0x1903186000800c0006, 0x1a43186001200c0006, 0x19c3206000e0100006, 0x1a8320600140100006, 0x1a8348600140240006, 0x1943106100a0080086, 0x358620c20080085, 0x358680c20200085, 0x3586a0c20280085, 0x1b43506101a0280086, 0x1a4328620120140106, 0x1b83386201c01c0106, 0x1b83486201c0240106, 0x3706b0c40380105, 0x1983206300c0100186, 0x1b0320630180100186, 0x1b83306301c0180186, 0x1b0340630180200186, 0x1b0348630180240186, 0x1b83486301c0240186, 0x19c3306400e0180206, 0x1a8330640140180206, 0x1b43386401a01c0206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x1b0348650180240286, 0x1b43606501a0300286, 0x1b83386601c01c0306, 0x358680cc0200305, 0x3586a0cc0280305, 0x3706b0cc0380305, 0x1bc3706701e0380386, 0x3786b0d003c0405, 0x1bc3606801e0300406, 0x1bc3506901e0280486, 0x1bc3606901e0300486, 0x1bc3706901e0380486, 0x3786b0d403c0505, 0x1bc3686a01e0340506, 0x3786e0d603c0705, 0x1bc3686c01e0340606, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986]
private def coreWords_8 : List Nat := [0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xbc1682703e0740b86, 0xbc1582803e06c0c06, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1602903e0700c86, 0xbc1702903e0780c86, 0xbc1682a03e0740d06, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xf81d83203c06c0906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06, 0xec1d0360360680b06, 0xf81d83603c06c0b06, 0xfc1e83703e0740b86, 0xfc1f03703e0780b86, 0xfc1d83803e06c0c06, 0xfc1e03803e0700c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1f03903e0780c86, 0xfc1e83a03e0740d06, 0xfc1e83c03e0740e06, 0x108208400240440806, 0x120208400300440806, 0x128208400340440806, 0x11c2104002e0480806, 0x124210400320480806, 0x1102184002804c0806, 0x1202184003004c0806, 0x1242184003204c0806, 0x11c2204002e0500806, 0x128220400340500806, 0x128248400340640806, 0x1142104102a0480886, 0x12c210410360480886, 0x120228410300540886, 0x1342284103a0540886, 0x12c240410360600886, 0x12c250410360680886, 0x1342504103a0680886, 0x11c2284202e0540906, 0x124228420320540906, 0x1382384203c05c0906, 0x1382484203c0640906, 0x1382584203c06c0906, 0x1182204302c0500986, 0x130220430380500986, 0x120230430300580986, 0x1382304303c0580986, 0x130240430380600986, 0x130248430380640986, 0x11c2304402e0580a06, 0x128230440340580a06, 0x1342384403a05c0a06, 0x1342504403a0680a06, 0x1342604403a0700a06, 0x120230450300580a86, 0x1342384503a05c0a86, 0x130240450380600a86, 0x130248450380640a86, 0x1342604503a0700a86, 0x1382384603c05c0b06, 0x12c240460360600b06, 0x13c2684703e0740b86, 0x13c2604803e0700c06, 0x13c2504903e0680c86]
private def coreWords_9 : List Nat := [0x13c2604903e0700c86, 0x13c2684a03e0740d06, 0x13c2684c03e0740e06, 0x148288500240440806, 0x160288500300440806, 0x168288500340440806, 0x15c2905002e0480806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1682c8500340640806, 0x1542905102a0480886, 0x16c290510360480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x16c2c0510360600886, 0x16c2d0510360680886, 0x1742d05103a0680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1782c85203c0640906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1602b0530300580986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1702c8530380640986, 0x1782c85303c0640986, 0x15c2b05402e0580a06, 0x1682b0540340580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1602b0550300580a86, 0x1742b85503a05c0a86, 0x1702c0550380600a86, 0x1702c8550380640a86, 0x1742e05503a0700a86, 0x1782b85603c05c0b06, 0x16c2c0560360600b06, 0x16c2d0560360680b06, 0x17c2e85703e0740b86, 0x17c2f05703e0780b86, 0x17c2e05803e0700c06, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86, 0x17c2e85a03e0740d06, 0x17c2e85c03e0740e06, 0x1c8388700240440806, 0x1dc3907002e0480806, 0x1e4390700320480806, 0x1e83c8700340640806, 0x1d43907102a0480886, 0x1dc3a87202e0540906, 0x1e43a8720320540906, 0x1f03a0730380500986, 0x1ec3d0760360680b06, 0xc8188300440841006, 0xe0188300500841006, 0xe8188300540841006, 0xdc1903004e0881006, 0xe4190300520881006, 0xd01983004808c1006, 0xe01983005008c1006, 0xe41983005208c1006, 0xdc1a03004e0901006, 0xe81a0300540901006, 0xe81c8300540a41006, 0xd41903104a0881086, 0xec190310560881086, 0xe01a8310500941086, 0xf41a83105a0941086, 0xec1c0310560a01086, 0xec1d0310560a81086, 0xf41d03105a0a81086, 0xdc1a83204e0941106, 0xe41a8320520941106, 0xf81b83205c09c1106, 0xf81c83205c0a41106, 0xd81a03304c0901186, 0xf01a0330580901186, 0xe01b0330500981186, 0xf81b03305c0981186, 0xf01c0330580a01186, 0xf01c8330580a41186, 0xf81c83305c0a41186, 0xdc1b03404e0981206, 0xe81b0340540981206, 0xf41b83405a09c1206, 0xf41d03405a0a81206, 0xf41e03405a0b01206, 0xdc1b03504e0981286, 0xe01b0350500981286, 0xf41b83505a09c1286, 0xf01c0350580a01286, 0xf01c8350580a41286, 0xf41e03505a0b01286, 0xf81b83605c09c1306, 0xec1c0360560a01306, 0xec1d0360560a81306, 0xf81d83605c0ac1306, 0xfc1e83705e0b41386, 0xfc1f03705e0b81386, 0xfc1e03805e0b01406, 0xfc1d03905e0a81486, 0xfc1e83a05e0b41506, 0xfc1e83c05e0b41606, 0x108208400440841006, 0x120208400500841006, 0x128208400540841006, 0x11c2104004e0881006, 0x124210400520881006, 0x1102184004808c1006, 0x1202184005008c1006, 0x1242184005208c1006]
private def coreWords_10 : List Nat := [0x11c2204004e0901006, 0x128220400540901006, 0x128248400540a41006, 0x1142104104a0881086, 0x120228410500941086, 0x1342284105a0941086, 0x12c240410560a01086, 0x12c250410560a81086, 0x1342504105a0a81086, 0x11c2284204e0941106, 0x1382384205c09c1106, 0x1382484205c0a41106, 0x1182204304c0901186, 0x130220430580901186, 0x130240430580a01186, 0x130248430580a41186, 0x1382484305c0a41186, 0x11c2304404e0981206, 0x128230440540981206, 0x1342384405a09c1206, 0x1342504405a0a81206, 0x1342604405a0b01206, 0x11c2304504e0981286, 0x1342384505a09c1286, 0x130240450580a01286, 0x130248450580a41286, 0x1342604505a0b01286, 0x1382384605c09c1306, 0x12c240460560a01306, 0x1382584605c0ac1306, 0x13c2684705e0b41386, 0x13c2704705e0b81386, 0x13c2504905e0a81486, 0x13c2684a05e0b41506, 0x13c2684c05e0b41606, 0x188308600440841006, 0x1a0308600500841006, 0x1a8308600540841006, 0x19c3106004e0881006, 0x1903186004808c1006, 0x1a03186005008c1006, 0x1a43186005208c1006, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1a8348600540a41006, 0x1943106104a0881086, 0x1ac310610560881086, 0x1a0328610500941086, 0x1ac340610560a01086, 0x1ac350610560a81086, 0x1b43506105a0a81086, 0x19c3286204e0941106, 0x1a4328620520941106, 0x1b83386205c09c1106, 0x1b83486205c0a41106, 0x1983206304c0901186, 0x1b0320630580901186, 0x1a0330630500981186, 0x1b83306305c0981186, 0x1b0340630580a01186, 0x1b0348630580a41186, 0x1b83486305c0a41186, 0x19c3306404e0981206, 0x1a8330640540981206, 0x1b43386405a09c1206, 0x1b43506405a0a81206, 0x1b43606405a0b01206, 0x19c3306504e0981286, 0x1a0330650500981286, 0x1b43386505a09c1286, 0x1b0340650580a01286, 0x1b0348650580a41286, 0x1b43606505a0b01286, 0x1b83386605c09c1306, 0x1ac340660560a01306, 0x1ac350660560a81306, 0x1b83586605c0ac1306, 0x1bc3686705e0b41386, 0x1bc3706705e0b81386, 0x1bc3606805e0b01406, 0x1bc3506905e0a81486, 0x1bc3686a05e0b41506, 0x1bc3686c05e0b41606, 0x1e83c8700540a41006, 0x1d43907104a0881086, 0x1e03a8710500941086, 0x1f83d87205c0ac1106, 0x1d83a07304c0901186, 0x1f03a0730580901186, 0x1e03b0730500981186, 0x1dc3b07404e0981206, 0x1e83b0740540981206, 0x1f43d07405a0a81206, 0x1f03c8750580a41286, 0x1f83d87605c0ac1306, 0x1fc3d07905e0a81486, 0x148288500640c41806, 0x160288500700c41806, 0x168288500740c41806, 0x15c2905006e0c81806, 0x164290500720c81806, 0x150298500680cc1806, 0x160298500700cc1806, 0x164298500720cc1806, 0x15c2a05006e0d01806, 0x1682a0500740d01806, 0x1682c8500740e41806, 0x1542905106a0c81886, 0x16c290510760c81886, 0x1602a8510700d41886, 0x1742a85107a0d41886, 0x16c2c0510760e01886, 0x16c2d0510760e81886, 0x15c2a85206e0d41906, 0x1642a8520720d41906, 0x1782b85207c0dc1906, 0x1782c85207c0e41906, 0x1582a05306c0d01986, 0x1702a0530780d01986, 0x1782b05307c0d81986]
private def coreWords_11 : List Nat := [0x1702c0530780e01986, 0x1702c8530780e41986, 0x15c2b05406e0d81a06, 0x1682b0540740d81a06, 0x1742b85407a0dc1a06, 0x1742d05407a0e81a06, 0x1742e05407a0f01a06, 0x15c2b05506e0d81a86, 0x1602b0550700d81a86, 0x1742b85507a0dc1a86, 0x1702c0550780e01a86, 0x1702c8550780e41a86, 0x1742e05507a0f01a86, 0x1782b85607c0dc1b06, 0x16c2c0560760e01b06, 0x17c2e85707e0f41b86, 0x17c2f05707e0f81b86, 0x17c2d85807e0ec1c06, 0x17c2e05807e0f01c06, 0x17c2d05907e0e81c86, 0x17c2e05907e0f01c86, 0x17c2d85a07e0ec1d06, 0x17c2e85a07e0f41d06, 0x17c2e85c07e0f41e06, 0x188308600640c41806, 0x1a0308600700c41806, 0x1a8308600740c41806, 0x19c3106006e0c81806, 0x1a4310600720c81806, 0x190318600680cc1806, 0x1a0318600700cc1806, 0x1a4318600720cc1806, 0x19c3206006e0d01806, 0x1a8320600740d01806, 0x1a8348600740e41806, 0x1943106106a0c81886, 0x1ac310610760c81886, 0x1a0328610700d41886, 0x1b43286107a0d41886, 0x1ac340610760e01886, 0x1ac350610760e81886, 0x19c3286206e0d41906, 0x1a4328620720d41906, 0x1b83386207c0dc1906, 0x1b83486207c0e41906, 0x1983206306c0d01986, 0x1b0320630780d01986, 0x1a0330630700d81986, 0x1b83306307c0d81986, 0x1b0340630780e01986, 0x1b0348630780e41986, 0x1b83486307c0e41986, 0x19c3306406e0d81a06, 0x1a8330640740d81a06, 0x1b43386407a0dc1a06, 0x1b43506407a0e81a06, 0x1b43606407a0f01a06, 0x19c3306506e0d81a86, 0x1a0330650700d81a86, 0x1b43386507a0dc1a86, 0x1b0340650780e01a86, 0x1b0348650780e41a86, 0x1b43606507a0f01a86, 0x1b83386607c0dc1b06, 0x1ac340660760e01b06, 0x1ac350660760e81b06, 0x1b83586607c0ec1b06, 0x1bc3606807e0f01c06, 0x1bc3506907e0e81c86, 0x1bc3606907e0f01c86, 0x1bc3686a07e0f41d06, 0x1bc3686c07e0f41e06, 0x148288500841042006, 0x160288500901042006, 0x168288500941042006, 0x15c2905008e1082006, 0x1602985009010c2006, 0x1642985009210c2006, 0x15c2a05008e1102006, 0x1682a0500941102006, 0x16c290510961082086, 0x1602a8510901142086, 0x16c2c0510961202086, 0x16c2d0510961282086, 0x15c2a85208e1142106, 0x1782b85209c11c2106, 0x1782c85209c1242106, 0x1582a05308c1102186, 0x1702a0530981102186, 0x1782b05309c1182186, 0x1702c0530981202186, 0x1702c8530981242186, 0x1782c85309c1242186, 0x15c2b05408e1182206, 0x1682b0540941182206, 0x1742b85409a11c2206, 0x1742d05409a1282206, 0x1742e05409a1302206, 0x15c2b05508e1182286, 0x1602b0550901182286, 0x1742b85509a11c2286, 0x1702c0550981202286, 0x1702c8550981242286, 0x1742e05509a1302286, 0x16c2c0560961202306, 0x16c2d0560961282306, 0x17c2e85709e1342386, 0x17c2d85809e12c2406, 0x17c2e05909e1302486, 0x17c2e85a09e1342506, 0x17c2e85c09e1342606, 0x1c8388700841042006, 0x1e4390700921082006, 0x1dc3a07008e1102006, 0x1e83c8700941242006, 0x1d43907108a1082086, 0x1ec390710961082086, 0x1ec3d0710961282086, 0x1dc3a87208e1142106, 0x1f43d07409a1282206]
private def coreWords_12 : List Nat := [0x1ec3d0760961282306, 0x1fc3d87a09e12c2506, 0x188308600a41442806, 0x1a0308600b01442806, 0x1a8308600b41442806, 0x19c310600ae1482806, 0x1a4310600b21482806, 0x190318600a814c2806, 0x1a0318600b014c2806, 0x1a4318600b214c2806, 0x19c320600ae1502806, 0x1a8320600b41502806, 0x1a8348600b41642806, 0x194310610aa1482886, 0x1ac310610b61482886, 0x1a0328610b01542886, 0x1b4328610ba1542886, 0x1ac340610b61602886, 0x1ac350610b61682886, 0x1b4350610ba1682886, 0x19c328620ae1542906, 0x1a4328620b21542906, 0x1b8338620bc15c2906, 0x1b8348620bc1642906, 0x198320630ac1502986, 0x1b0320630b81502986, 0x1a0330630b01582986, 0x1b8330630bc1582986, 0x1b0340630b81602986, 0x1b0348630b81642986, 0x1b8348630bc1642986, 0x19c330640ae1582a06, 0x1a8330640b41582a06, 0x1b4338640ba15c2a06, 0x1b4350640ba1682a06, 0x1b4360640ba1702a06, 0x19c330650ae1582a86, 0x1a0330650b01582a86, 0x1b4338650ba15c2a86, 0x1b0340650b81602a86, 0x1b0348650b81642a86, 0x1b4360650ba1702a86, 0x1b8338660bc15c2b06, 0x1ac340660b61602b06, 0x1ac350660b61682b06, 0x1b8358660bc16c2b06, 0x1bc360680be1702c06, 0x1bc360690be1702c86, 0x1bc3686a0be1742d06, 0x1bc3686c0be1742e06, 0x84100110200040006, 0x88100120200080006, 0xa0100180200200006, 0x88108120220080086, 0x94108150220140086, 0xa0108180220200086, 0xa81081a0220280086, 0x158210360440085, 0xb41081d0220340086, 0x9c1101702401c0106, 0xa4110190240240106, 0x158220360480105, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0xa01281802a0200286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0x158260360580305, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0x158280360600405, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0x1582a0360680505, 0xb41501d0340340506, 0xbc1501f03403c0506, 0x1702b03c06c0705, 0x1782b03e06c0785, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xd0180140200100006, 0xdc1801702001c0006, 0xe0180180200200006, 0xe81801a0200280006, 0xc8188120220080086, 0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0x1d8310360440085, 0xf41881d0220340086, 0xd4190150240140106, 0xdc1901702401c0106, 0xe4190190240240106, 0x1d8320360480105]
private def coreWords_13 : List Nat := [0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xdc1a81702a01c0286, 0xe01a81802a0200286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0x1d8360360580305, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0x1d8380360600405, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0x1d83a0360680505, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0x1f03b03c06c0705, 0x1f83b03e06c0785, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x104200110200040006, 0x108200120200080006, 0x10c2001302000c0006, 0x108208120220080086, 0x114208150220140086, 0x120208180220200086, 0x1282081a0220280086, 0x258410360440085, 0x114210150240140106, 0x11c2101702401c0106, 0x124210190240240106, 0x258420360480105, 0x1382101e0240380106, 0x110218140260100186, 0x118218160260180186, 0x124218190260240186, 0x1302181c0260300186, 0x1382181e0260380186, 0x11c2201702801c0206, 0x1282201a0280280206, 0x1302201c0280300206, 0x1342201d0280340206, 0x1182281602a0180286, 0x1242281902a0240286, 0x1302281c02a0300286, 0x11c2301702c01c0306, 0x1202301802c0200306, 0x1282301a02c0280306, 0x1382301e02c0380306, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x258480360600405, 0x1302401c0300300406, 0x13c2401f03003c0406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x2584a0360680505, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x2704b03c06c0705, 0x2784b03e06c0785, 0x1342601d0380340606, 0x13c2601f03803c0606, 0x13c2681f03a03c0686, 0x13c2701f03c03c0706, 0x150280140200100006, 0x160280180200200006, 0x164280190200240006, 0x1682801a0200280006, 0x148288120220080086, 0x154288150220140086, 0x160288180220200086, 0x1682881a0220280086, 0x2d8510360440085, 0x1742881d0220340086, 0x154290150240140106, 0x15c2901702401c0106, 0x164290190240240106, 0x2d8520360480105, 0x1782901e0240380106, 0x150298140260100186, 0x158298160260180186, 0x160298180260200186, 0x1702981c0260300186, 0x1782981e0260380186, 0x1582a0160280180206, 0x1682a01a0280280206, 0x1702a01c0280300206, 0x1742a01d0280340206, 0x1582a81602a0180286, 0x1642a81902a0240286, 0x1702a81c02a0300286, 0x1742a81d02a0340286, 0x15c2b01702c01c0306, 0x1602b01802c0200306, 0x1682b01a02c0280306]
private def coreWords_14 : List Nat := [0x2d8560360580305, 0x1782b01e02c0380306, 0x1742b81d02e0340386, 0x1782b81e02e0380386, 0x17c2b81f02e03c0386, 0x2d8580360600405, 0x1702c01c0300300406, 0x17c2c01f03003c0406, 0x1682c81a0320280486, 0x1702c81c0320300486, 0x1782c81e0320380486, 0x2d85a0360680505, 0x1742d01d0340340506, 0x2f05b03c06c0705, 0x2f85b03e06c0785, 0x1742e01d0380340606, 0x17c2e01f03803c0606, 0x17c2e81f03a03c0686, 0x17c2f01f03c03c0706, 0xc4180210400040006, 0xc8180220400080006, 0xdc1802704001c0006, 0xe0180280400200006, 0xe4180290400240006, 0xe81802a0400280006, 0xc8188220420080086, 0xd4188250420140086, 0xe0188280420200086, 0xe81882a0420280086, 0x1d8310560840085, 0xf41882d0420340086, 0xd4190250440140106, 0xdc1902704401c0106, 0xe4190290440240106, 0x1d8320560880105, 0xf81902e0440380106, 0xd0198240460100186, 0xd8198260460180186, 0xe0198280460200186, 0xe4198290460240186, 0xf01982c0460300186, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe81a02a0480280206, 0xf01a02c0480300206, 0xf41a02d0480340206, 0xd81a82604a0180286, 0xdc1a82704a01c0286, 0xe01a82804a0200286, 0xf01a82c04a0300286, 0xdc1b02704c01c0306, 0xe01b02804c0200306, 0xe81b02a04c0280306, 0x1d8360560980305, 0xf81b02e04c0380306, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0xfc1b82f04e03c0386, 0x1d8380560a00405, 0xf01c02c0500300406, 0xfc1c02f05003c0406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0xfc1c82f05203c0486, 0x1d83a0560a80505, 0xf41d02d0540340506, 0xfc1d02f05403c0506, 0x1f03b05c0ac0705, 0x1f83b05e0ac0785, 0xf41e02d0580340606, 0xfc1e02f05803c0606, 0xfc1e82f05a03c0686, 0xfc1f02f05c03c0706, 0x104200210400040006, 0x108200220400080006, 0x10c2002304000c0006, 0x108208220420080086, 0x114208250420140086, 0x120208280420200086, 0x1282082a0420280086, 0x258410560840085, 0x1342082d0420340086, 0x11c2102704401c0106, 0x124210290440240106, 0x1382102e0440380106, 0x110218240460100186, 0x120218280460200186, 0x1302182c0460300186, 0x1382182e0460380186, 0x11c2202704801c0206, 0x1282202a0480280206, 0x1302202c0480300206, 0x1342202d0480340206, 0x1302282c04a0300286, 0x1202302804c0200306, 0x1282302a04c0280306, 0x1382302e04c0380306, 0x1342382d04e0340386, 0x1382382e04e0380386, 0x13c2382f04e03c0386, 0x258480560a00405, 0x1302402c0500300406, 0x13c2402f05003c0406, 0x1282482a0520280486, 0x1302482c0520300486, 0x1382482e0520380486, 0x13c2482f05203c0486, 0x2584a0560a80505, 0x1342502d0540340506, 0x13c2502f05403c0506, 0x2704b05c0ac0705, 0x2784b05e0ac0785, 0x1342602d0580340606, 0x13c2602f05803c0606, 0x13c2682f05a03c0686, 0x13c2702f05c03c0706, 0x188300220400080006, 0x1a0300280400200006]
private def coreWords_15 : List Nat := [0x1a83002a0400280006, 0x188308220420080086, 0x1a0308280420200086, 0x1a83082a0420280086, 0x358610560840085, 0x1b43082d0420340086, 0x19c3102704401c0106, 0x358620560880105, 0x1b83102e0440380106, 0x190318240460100186, 0x198318260460180186, 0x1a0318280460200186, 0x1b03182c0460300186, 0x1b83182e0460380186, 0x198320260480180206, 0x19c3202704801c0206, 0x1a83202a0480280206, 0x1b03202c0480300206, 0x1983282604a0180286, 0x1b03282c04a0300286, 0x19c3302704c01c0306, 0x1a03302804c0200306, 0x1a83302a04c0280306, 0x358660560980305, 0x1b83302e04c0380306, 0x1b43382d04e0340386, 0x1b83382e04e0380386, 0x1bc3382f04e03c0386, 0x358680560a00405, 0x1b03402c0500300406, 0x1bc3402f05003c0406, 0x1a83482a0520280486, 0x1b03482c0520300486, 0x1b83482e0520380486, 0x1bc3482f05203c0486, 0x3586a0560a80505, 0x1b43502d0540340506, 0x1bc3502f05403c0506, 0x3706b05c0ac0705, 0x3786b05e0ac0785, 0x1b43602d0580340606, 0x1bc3602f05803c0606, 0x1bc3682f05a03c0686, 0x1bc3702f05c03c0706, 0x144280310600040006, 0x148280320600080006, 0x14c2803306000c0006, 0x1682803a0600280006, 0x148288320620080086, 0x154288350620140086, 0x160288380620200086, 0x1682883a0620280086, 0x2d8510760c40085, 0x1742883d0620340086, 0x154290350640140106, 0x15c2903706401c0106, 0x164290390640240106, 0x2d8520760c80105, 0x1782903e0640380106, 0x150298340660100186, 0x158298360660180186, 0x160298380660200186, 0x1702983c0660300186, 0x1782983e0660380186, 0x15c2a03706801c0206, 0x1682a03a0680280206, 0x1702a03c0680300206, 0x1742a03d0680340206, 0x1582a83606a0180286, 0x15c2a83706a01c0286, 0x1642a83906a0240286, 0x1702a83c06a0300286, 0x15c2b03706c01c0306, 0x1602b03806c0200306, 0x1682b03a06c0280306, 0x2d8560760d80305, 0x1782b03e06c0380306, 0x1742b83d06e0340386, 0x1782b83e06e0380386, 0x17c2b83f06e03c0386, 0x2d8580760e00405, 0x1702c03c0700300406, 0x17c2c03f07003c0406, 0x1682c83a0720280486, 0x1702c83c0720300486, 0x1782c83e0720380486, 0x17c2c83f07203c0486, 0x2d85a0760e80505, 0x1742d03d0740340506, 0x17c2d03f07403c0506, 0x2f05b07c0ec0705, 0x2f85b07e0ec0785, 0x1742e03d0780340606, 0x17c2e03f07803c0606, 0x17c2f03f07c03c0706, 0x188300320600080006, 0x18c3003306000c0006, 0x190300340600100006, 0x1a0300380600200006, 0x1a83003a0600280006, 0x188308320620080086, 0x194308350620140086, 0x1a0308380620200086, 0x1a83083a0620280086, 0x358610760c40085, 0x1b43083d0620340086, 0x194310350640140106, 0x19c3103706401c0106, 0x1a4310390640240106, 0x358620760c80105, 0x1b83103e0640380106, 0x190318340660100186, 0x1a0318380660200186, 0x1a4318390660240186, 0x1b83183e0660380186, 0x198320360680180206, 0x19c3203706801c0206, 0x1a83203a0680280206, 0x1b03203c0680300206, 0x1983283606a0180286]
private def coreWords_16 : List Nat := [0x1a43283906a0240286, 0x19c3303706c01c0306, 0x1a03303806c0200306, 0x1a83303a06c0280306, 0x358660760d80305, 0x1b83303e06c0380306, 0x1b43383d06e0340386, 0x1b83383e06e0380386, 0x1bc3383f06e03c0386, 0x358680760e00405, 0x1b03403c0700300406, 0x1bc3403f07003c0406, 0x1a83483a0720280486, 0x1b03483c0720300486, 0x1b83483e0720380486, 0x1bc3483f07203c0486, 0x3586a0760e80505, 0x1b43503d0740340506, 0x1bc3503f07403c0506, 0x3706b07c0ec0705, 0x3786b07e0ec0785, 0x1b43603d0780340606, 0x1bc3603f07803c0606, 0x1bc3683f07a03c0686, 0x1bc3703f07c03c0706, 0x150280440800100006, 0x160280480800200006, 0x148288420820080086, 0x154288450820140086, 0x160288480820200086, 0x1682884a0820280086, 0x2d8510961040085, 0x1742884d0820340086, 0x154290450840140106, 0x15c2904708401c0106, 0x164290490840240106, 0x2d8520961080105, 0x1782904e0840380106, 0x150298440860100186, 0x158298460860180186, 0x160298480860200186, 0x1702984c0860300186, 0x1582a0460880180206, 0x1682a04a0880280206, 0x1702a04c0880300206, 0x1742a04d0880340206, 0x1582a84608a0180286, 0x1702a84c08a0300286, 0x1602b04808c0200306, 0x1682b04a08c0280306, 0x2d8560961180305, 0x1782b04e08c0380306, 0x1782b84e08e0380386, 0x2d8580961200405, 0x1702c04c0900300406, 0x17c2c04f09003c0406, 0x1682c84a0920280486, 0x1702c84c0920300486, 0x1782c84e0920380486, 0x17c2c84f09203c0486, 0x2d85a0961280505, 0x1742d04d0940340506, 0x17c2d04f09403c0506, 0x2f05b09c12c0705, 0x2f85b09e12c0785, 0x1742e04d0980340606, 0x17c2e04f09803c0606, 0x17c2f04f09c03c0706, 0x184300510a00040006, 0x188308520a20080086, 0x194308550a20140086, 0x1a0308580a20200086, 0x1a83085a0a20280086, 0x358610b61440085, 0x1b43085d0a20340086, 0x194310550a40140106, 0x19c310570a401c0106, 0x1a4310590a40240106, 0x358620b61480105, 0x1b83105e0a40380106, 0x1b03185c0a60300186, 0x1b83185e0a60380186, 0x198320560a80180206, 0x19c320570a801c0206, 0x1a83205a0a80280206, 0x1b03205c0a80300206, 0x198328560aa0180286, 0x1a4328590aa0240286, 0x1b03285c0aa0300286, 0x1b43285d0aa0340286, 0x1a83305a0ac0280306, 0x358660b61580305, 0x1b83305e0ac0380306, 0x1b43385d0ae0340386, 0x1b83385e0ae0380386, 0x358680b61600405, 0x1b03405c0b00300406, 0x1a83485a0b20280486, 0x1b03485c0b20300486, 0x1b83485e0b20380486, 0x3586a0b61680505, 0x1b43505d0b40340506, 0x1bc3505f0b403c0506, 0x3706b0bc16c0705, 0x3786b0be16c0785, 0x1b43605d0b80340606, 0x1bc3605f0b803c0606, 0x1bc3705f0bc03c0706, 0xc4180210400440806, 0xc8180220400480806, 0xcc1802304004c0806, 0xd0180240400500806, 0xdc1802704005c0806, 0xe0180280400600806, 0xe4180290400640806, 0xe81802a0400680806, 0xc8188220420480886, 0xd4188250420540886, 0xe0188280420600886, 0xe81882a0420680886]
private def coreWords_17 : List Nat := [0xf41882d0420740886, 0xd4190250440540906, 0xdc1902704405c0906, 0xe4190290440640906, 0xd0198240460500986, 0xe0198280460600986, 0xf01982c0460700986, 0xd81a0260480580a06, 0xdc1a02704805c0a06, 0xe81a02a0480680a06, 0xf01a02c0480700a06, 0xf41a02d0480740a06, 0xd81a82604a0580a86, 0xdc1a82704a05c0a86, 0xe01a82804a0600a86, 0xe41a82904a0640a86, 0xf01a82c04a0700a86, 0xf41a82d04a0740a86, 0xdc1b02704c05c0b06, 0xe01b02804c0600b06, 0xe81b02a04c0680b06, 0xf41b82d04e0740b86, 0xf01c02c0500700c06, 0xe81c82a0520680c86, 0xf01c82c0520700c86, 0xf41d02d0540740d06, 0xf41e02d0580740e06, 0xfc1e02f05807c0e06, 0xfc1e82f05a07c0e86, 0x10c2002304004c0806, 0x110200240400500806, 0x11c2002704005c0806, 0x120200280400600806, 0x1282002a0400680806, 0x108208220420480886, 0x114208250420540886, 0x120208280420600886, 0x1282082a0420680886, 0x1342082d0420740886, 0x114210250440540906, 0x11c2102704405c0906, 0x124210290440640906, 0x120218280460600986, 0x1302182c0460700986, 0x118220260480580a06, 0x11c2202704805c0a06, 0x1282202a0480680a06, 0x1302202c0480700a06, 0x1342202d0480740a06, 0x1182282604a0580a86, 0x11c2282704a05c0a86, 0x1302282c04a0700a86, 0x1342282d04a0740a86, 0x1342382d04e0740b86, 0x1302402c0500700c06, 0x1282482a0520680c86, 0x1342502d0540740d06, 0x1342602d0580740e06, 0x1cc3802304004c0806, 0x1ec3882b04206c0886, 0x1d4390250440540906, 0x1e4398290460640986, 0x1f03a02c0480700a06, 0x1d83a82604a0580a86, 0x1e43a82904a0640a86, 0x1e83c82a0520680c86, 0x144280310600440806, 0x148280320600480806, 0x14c2803306004c0806, 0x150280340600500806, 0x15c2803706005c0806, 0x160280380600600806, 0x164280390600640806, 0x1682803a0600680806, 0x148288320620480886, 0x154288350620540886, 0x160288380620600886, 0x1682883a0620680886, 0x1742883d0620740886, 0x154290350640540906, 0x150298340660500986, 0x158298360660580986, 0x160298380660600986, 0x164298390660640986, 0x1702983c0660700986, 0x1582a0360680580a06, 0x15c2a03706805c0a06, 0x1682a03a0680680a06, 0x1702a03c0680700a06, 0x1742a03d0680740a06, 0x1582a83606a0580a86, 0x15c2a83706a05c0a86, 0x1602a83806a0600a86, 0x1642a83906a0640a86, 0x1702a83c06a0700a86, 0x1742a83d06a0740a86, 0x1602b03806c0600b06, 0x1782b03e06c0780b06, 0x1742b83d06e0740b86, 0x1702c03c0700700c06, 0x17c2c03f07007c0c06, 0x1682c83a0720680c86, 0x1702c83c0720700c86, 0x1742d03d0740740d06, 0x1742e03d0780740e06, 0x17c2e03f07807c0e06, 0x144280410800440806, 0x148280420800480806, 0x150280440800500806, 0x15c2804708005c0806, 0x160280480800600806, 0x148288420820480886, 0x160288480820600886, 0x1682884a0820680886, 0x154290450840540906, 0x15c2904708405c0906, 0x150298440860500986, 0x1702984c0860700986, 0x1582a0460880580a06, 0x1702a04c0880700a06]
private def coreWords_18 : List Nat := [0x1602a84808a0600a86, 0x1702a84c08a0700a86, 0x1742a84d08a0740a86, 0x15c2b04708c05c0b06, 0x1742b84d08e0740b86, 0x1702c04c0900700c06, 0x1742d04d0940740d06, 0x1742e04d0980740e06, 0x17c2e04f09807c0e06, 0x1c8380420800480806, 0x1c8388420820480886, 0x1dc3904708405c0906, 0x1e4390490840640906, 0x1ec3904b08406c0906, 0x1e83a04a0880680a06, 0x184300310600841006, 0x190300340600901006, 0x19c3003706009c1006, 0x1a0300380600a01006, 0x1a4300390600a41006, 0x194308350620941086, 0x1a0308380620a01086, 0x1a83083a0620a81086, 0x194310350640941106, 0x19c3103706409c1106, 0x1a0318380660a01186, 0x1b03183c0660b01186, 0x198320360680981206, 0x19c3203706809c1206, 0x1a83203a0680a81206, 0x1b03203c0680b01206, 0x1b43203d0680b41206, 0x1983283606a0981286, 0x19c3283706a09c1286, 0x1a03283806a0a01286, 0x1b03283c06a0b01286, 0x19c3303706c09c1306, 0x1a03303806c0a01306, 0x1a83303a06c0a81306, 0x1b03403c0700b01406, 0x1b43603d0780b41606, 0x1d0398440860901186, 0x1d83a0460880981206, 0x1e83a04a0880a81206, 0x1d83a84608a0981286, 0x1e43a84908a0a41286, 0x1e83c84a0920a81486, 0x184300510a00c41806, 0x188300520a00c81806, 0x18c300530a00cc1806, 0x190300540a00d01806, 0x19c300570a00dc1806, 0x1a0300580a00e01806, 0x1a4300590a00e41806, 0x188308520a20c81886, 0x194308550a20d41886, 0x1a0308580a20e01886, 0x1a83085a0a20e81886, 0x1b43085d0a20f41886, 0x194310550a40d41906, 0x19c310570a40dc1906, 0x1a4310590a40e41906, 0x190318540a60d01986, 0x198318560a60d81986, 0x1b03185c0a60f01986, 0x198320560a80d81a06, 0x19c320570a80dc1a06, 0x1b03205c0a80f01a06, 0x1b43205d0a80f41a06, 0x198328560aa0d81a86, 0x19c328570aa0dc1a86, 0x1a0328580aa0e01a86, 0x1a4328590aa0e41a86, 0x1b03285c0aa0f01a86, 0x19c330570ac0dc1b06, 0x1b43385d0ae0f41b86, 0x1a83485a0b20e81c86, 0x1b03485c0b20f01c86, 0x1b43605d0b80f41e06, 0x300400400004, 0x310420440084, 0x320440480104, 0x3304604c0184, 0x340480500204, 0x3504a0540284, 0x3604c0580304, 0x3704e05c0384, 0x380500600404, 0x390520640484, 0x3a0540680504, 0x760ac0d83, 0x3c0580700604, 0x3d05a0740684, 0x3e05c0780704, 0x3f05e07c0784, 0x400400400004, 0x410420440084, 0x420440480104, 0x4304604c0184, 0x440480500204, 0x4504a0540284, 0x4604c0580304, 0x4704e05c0384, 0x480500600404, 0x490520640484, 0x4a0540680504, 0x960ac0d83, 0x4c0580700604, 0x4d05a0740684, 0x4e05c0780704, 0x4f05e07c0784, 0x500600400004, 0x510620440084, 0x520640480104, 0x5306604c0184, 0x540680500204, 0x5506a0540284, 0x5606c0580304, 0x5706e05c0384, 0x580700600404]
private def coreWords_19 : List Nat := [0x590720640484, 0x5a0740680504, 0xb60ec0d83, 0x5c0780700604, 0x5d07a0740684, 0x5e07c0780704, 0x5f07e07c0784, 0x500800400004, 0x510820440084, 0x520840480104, 0x5308604c0184, 0x540880500204, 0x5508a0540284, 0x5608c0580304, 0x5708e05c0384, 0x580900600404, 0x590920640484, 0x5a0940680504, 0xb612c0d83, 0x5c0980700604, 0x5d09a0740684, 0x5e09c0780704, 0x5f09e07c0784, 0x600600800004, 0x610620840084, 0x620640880104, 0x6306608c0184, 0x640680900204, 0x6506a0940284, 0x6606c0980304, 0x6706e09c0384, 0x680700a00404, 0x690720a40484, 0x6a0740a80504, 0xd60ec1583, 0x6c0780b00604, 0x6d07a0b40684, 0x6e07c0b80704, 0x6f07e0bc0784, 0x600a00c00004, 0x610a20c40084, 0x620a40c80104, 0x630a60cc0184, 0x640a80d00204, 0x650aa0d40284, 0x660ac0d80304, 0x670ae0dc0384, 0x680b00e00404, 0x690b20e40484, 0x6a0b40e80504, 0xd616c1d83, 0x6c0b80f00604, 0x6d0ba0f40684, 0x6e0bc0f80704, 0x6f0be0fc0784, 0x710820840884, 0x720840880904, 0x740880900a04, 0x7508a0940a84, 0x7608c0980b04, 0x7708e09c0b84, 0x780900a00c04, 0x790920a40c84, 0x7a0940a80d04, 0x7d09a0b40e84, 0x1e0380680c01402403003004004000b, 0x1e0380680c01001c0300500800c010b, 0x1e0380680c0140240400700800c010b, 0x3a0682, 0x1000380683, 0x1d0364003, 0x809020380684, 0x8081d0364084, 0x2060642, 0x1032080603, 0x10520c0603, 0x10702a0483, 0x839080280484, 0x838150264204, 0x8490a0280484, 0x848150264284, 0x10b01a0283, 0x8590c0180284, 0x8580d0164304, 0x8690e0180284, 0x8680d0164384, 0x10f0120103, 0x879100100104, 0x8780900a4404, 0x11100e0083, 0x8891200c0084, 0x888070064484, 0x11300a0203, 0x899140100104, 0x8980900a4504, 0x8a91600c0084, 0x8a8070064584, 0x11707a0e83, 0x8b9180780e84, 0x8b83d0764604, 0x8c91a0780e84, 0x8c83d0764684, 0x11b0720d83, 0x8d83906e4704, 0x8e83906e4784, 0x11f06a0c83, 0x8f9200680c84, 0x909220680c84, 0x12305a0a83, 0x919240580a84, 0x929260580a84, 0x1270520903, 0x9382904a4a04, 0x948270464a84, 0x9582904a4b04, 0x968270464b84, 0x12f0ba1683, 0x3e0402, 0x1be03c0403, 0x1f0226f83]
private def coreWords_20 : List Nat := [0x1bf03a0083, 0xdf9c00380084, 0xdf81d0067004, 0x1c10360183, 0xe09c20340184, 0xe081b00e7084, 0x1c302a0303, 0xe19c40280304, 0xe181501a7104, 0x1c50260283, 0xe29c60240284, 0xe28130167184, 0xe39c803c0404, 0xe381f0227204, 0x1c901e0003, 0xe49ca01c0004, 0xe480f0027284, 0xe59cc0280304, 0xe581501a7304, 0xe69ce0240284, 0xe68130167384, 0xe79d00340184, 0xe781b00e7404, 0xe89d20380084, 0xe881d0067484, 0xe99d401c0004, 0xe980f0027504, 0x1d507e0c03, 0xea9d607c0c04, 0xea83f0627584, 0x1d707a0883, 0xeb9d80780884, 0xeb83d0467604, 0x1d90760983, 0xec9da0740984, 0xec83b04e7684, 0x1db06a0b03, 0xed9dc0680b04, 0xed83505a7704, 0x1dd0660a83, 0xee9de0640a84, 0xef9e007c0c04, 0x1e105e0803, 0xf082f0427884, 0xf183505a7904, 0xf29e60640a84, 0xf39e80740984, 0xf483d0467a84, 0xf582f0427b04, 0xf685f0a27b84, 0x1ef0ba1083, 0x27c03c0403, 0x1f0229f03, 0x13ea7e0380184, 0x27f0360083, 0x13fa800340084, 0x13f81b006a004, 0x5020642, 0x2815040603, 0x2835080603, 0x28502a0283, 0x142a860280284, 0x142815016a184, 0x2870260303, 0x143a880240304, 0x144a8a03c0404, 0x14481f022a284, 0x28b01e0003, 0x14580f002a304, 0x146a8e0240304, 0x147a900280284, 0x147815016a404, 0x2910120103, 0x148a920100104, 0x14880900aa484, 0x149a940380184, 0x14aa960100104, 0x14a80900aa584, 0x14b81b006a604, 0x14c80f002a684, 0x29b07e0c03, 0x14da9c07c0c04, 0x14d83f062a704, 0x29d07a0983, 0x14e83d04ea784, 0x14faa00740884, 0x150aa20700d84, 0x15083906ea884, 0x151aa40700d84, 0x15183906ea904, 0x2a506a0a83, 0x152aa60680a84, 0x153aa80640b04, 0x154aaa07c0c04, 0x155aac05c0804, 0x156aae0640b04, 0x157ab00680a84, 0x15882904aac84, 0x15983d04ead04, 0x15a82904aad84, 0x15bab80740884, 0x15caba05c0804, 0x2bb0be1403, 0x3e0382, 0x37a03c0383, 0x1bdb7c0380684, 0x1bd81d036df04, 0x1beb7e0380684, 0x1be81d036df84, 0x1bfb800300104, 0x3817040203, 0x38302a0303, 0x1c1b840280304, 0x1c181501ae104, 0x1c2813016e184, 0x3870220003, 0x1c3b880200004, 0x1c4b8a03c0384, 0x1c5b8c0280304, 0x1c6813016e384]
private def coreWords_21 : List Nat := [0x38f7200203, 0x1c8807006e484, 0x1c9b940300104, 0x1ca807006e584, 0x1cbb980200004, 0x39907e0b83, 0x47803c0383, 0x1f01f1e03, 0x4790320203, 0x23cc7a0300204, 0x23c8190131e84, 0x47b8f80103, 0x47d02a0283, 0x23ec7e0280284, 0x23e8150171f84, 0x47f0260303, 0x23fc800240304, 0x23f81301b2004, 0x2408110032084, 0x241c8403c0384, 0x24181f01f2104, 0x242c860240304, 0x24281301b2184, 0x243c880280284, 0x2438150172204, 0x244c8a0300204, 0x2448190132284, 0x48b9180103, 0x2468110032384, 0x48f07e0b83, 0x247c9007c0b84, 0x24783f05f2404, 0x4910720a03, 0x248c920700a04, 0x2488390532484, 0x49306e0903, 0x249c9406c0904, 0x24983704b2504, 0x49506a0a83, 0x24ac960680a84, 0x4970660b03, 0x24b83305b2604, 0x4990620803, 0x3e0002, 0x53603c0003, 0x1f0034d83, 0x53703a0183, 0x29bd380380184, 0x29b81d00f4e04, 0x5390360083, 0x29c81b0074e84, 0x53b0320103, 0x29dd3c0300104, 0x53da7c0203, 0x53f0220383, 0x29fd400200384, 0x29f81101f5004, 0x2a0d420200384, 0x2a081101f5084, 0x543a880203, 0x2a2d460380184, 0x2a281d00f5184, 0x2a3d480300104, 0x2a481b0075284, 0x2a5d4c03c0004, 0x2a581f0035304, 0x54d07e0803, 0x2a6d4e07c0804, 0x2a683f0435384, 0x54f07a0983, 0x2a7d500780984, 0x2a783d04f5404, 0x5510760883, 0x2a8d520740884, 0x5530720903, 0x5f403c0003, 0x1f0037d03, 0x5f503a0083, 0x2fadf60380084, 0x2fa81d0077d84, 0x5f70360183, 0x2fb81b00f7e04, 0x5f90320203, 0x2fcdfa0300204, 0x2fc8190137e84, 0x5fbbf80103, 0x2fedfe0280484, 0x2ffe000280484, 0x6010220383, 0x300e020200384, 0x30081101f8084, 0x301e040200384, 0x30181101f8104, 0x60501a0283, 0x302e060180284, 0x30280d0178184, 0x303e080180284, 0x30380d0178204, 0x304e0a0300204, 0x3048190138284, 0x30581b00f8304, 0x60dc1c0103, 0x307e100380084, 0x30781d0078404, 0x308e1203c0004, 0x30881f0038484, 0x61307e0803, 0x309e1407c0804, 0x30983f0438504, 0x61507a0883, 0x30ae160780884, 0x6170760983, 0x30b83b04f8604, 0x6190720a03, 0x30c8390538684, 0x30de1c06c0904, 0x61d06a0c83, 0x30ee1e0680c84, 0x30fe200680c84, 0x6210620b83]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 220795392 0 ps164 [(11, false)] 2640 c164_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 220795392 0 ps164 [(11, false)] 2640 c164_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x1a8330640b80300206024, 0x2203c6a0d21682c86250, 0x37c6387f0d21905252, 0x1721e4318bc15c1906253, 0x6f8c70fe1a44263, 0xd71a8330640b80300207270, 0x6c0981e00c00852ef, 0x790ee1ac670c8180180737a, 0x1fc348ca188308538e, 0x47f02600c3447, 0x8b82103c0680a01202003884a9, 0x1be31c6106a0c818864db, 0x3646b8c30462e05b0a203000894f4, 0xf619c3087e03c07064fd, 0x2a4518b603c070551f, 0x8b83c03c0680a0120200388530, 0x9c1281e0340505541, 0xba0f01c0340340506542, 0x8e1142181e0340506546, 0x1e4318dc19c330554a, 0x1f4348d0194308554d, 0x15026045c001e0380607550, 0xb61042303c0580986554, 0x2d03a0700d01701a0280388569, 0x1e4308dc1ac330556a, 0x2543a85c078070556c, 0x2e03c0700d81701c0300388571, 0x2543a83c070068557e, 0x750de18c3f01e03004075a3, 0x5e8b90fa1e41e02e03803885a4, 0x780e81c03403405065a5, 0xf21d41e02e03803865a6, 0x11b07208435a7, 0x5e85d0b61541d03403405085a8, 0xd42e03c0700680a01202003895ac, 0x2743e85807006055b2, 0x6b8c718a30c138b614828885b5, 0x15629c6b0d418428865b6, 0x6c8d71860e45b0b414828885bb, 0x1f4348b015428855be, 0x4e87d0f21541c03403005085c0, 0xfa1741d83906a0c41083c03c0680a012020038e5c2, 0x780e01b03403405065c4, 0x6a0841e03a0700780d014020038a5c5, 0x2a85c0780c01701c02003885c8, 0x2443e8710ba1541e03403805095ca, 0x2744a8380600a855cb, 0x2543a8b807006055cc, 0x7f0ee1a43001200800075cd, 0xf61d4328d0198318660a, 0x950fa1d41e0300380407671, 0x4c03a0700c81801a0240408716, 0xba1f01e0360680c80d014024038a755, 0x8b91a0780e84769, 0xba1541c0300300406770, 0x130168270480700c818018024040a771, 0x1f42e83c0740e01701a0280389775, 0x5e86f0ba1642a03c0700b80e018028038c77b, 0x2f42e898070060577c, 0xbd1700e81c0300340407784, 0x5d0b00e81c0300340407788, 0xbd0ba0e81c03003404077a0, 0xbc0b80f01b02e03803877a2, 0x1f43c8d418430057a4, 0x3e83906a0cc5e05a0a80f01802e03c0680a01202003907b9, 0x13a1f42e8540700c01501a028040a7c2, 0xbd0fa1742c85407006077c3, 0x11707a08437c7, 0xba1644a08210015067d2, 0x1741e03806c0c01501a02804097d3, 0x6a83906a0c42c05003004087dd, 0xa80f01c03403405067ea, 0x2e83c0680680a01202003887eb, 0x2543a84e05c038586b, 0xf21dc670c015c28068a0, 0xd218c3e01e03804868a1, 0x5e03c06c0c81701c02403888a6, 0xfa1d42c05003004068a7, 0xce1943f01e03405068a8, 0x2a85c0780e01701c03003888aa, 0x2a83c0740e01701a02803888ab, 0x991380f01b02e03803878ac, 0x2743e8b807006058ad, 0x771a4320630c00cc18078af, 0xd21f00f01c02401068b5, 0x1f43c8540841001e02e03803898b6, 0xb80f01b0340640700c014024040a8b7, 0x720dc570a414009068b8, 0x2f42e87006004058ba, 0x1d83302003048bc, 0x102038068392d, 0xa807030020492f, 0x17a1742c83906a08c108780a8060a94a, 0xfa174188540780e01902003c0680a012020038e94c, 0x5e87d0ba0e41a8310e81602a01a028040c9c9, 0x4e87d0f61d42d05403405089cb, 0xb713a1f43c8390660bc5c04e06c0d00d014024038f9e7, 0x1d03c0183a06, 0xf61943c0180200186a0e, 0x1322784b01e0380506a25, 0x2f45c8740c41805a28, 0x1f03601c590aa1480107a50, 0x374688ba1682a05a51, 0x508411ac1d84a52, 0x2f85e0b61600785a53, 0x7c5a0ac1500205a54, 0x1e3786b0d41a00786a55, 0x47d02a01c3a56, 0x17a2e46a0c21802d06a57, 0x790ce1943d01e0340507a58, 0x15a28c5f01e0300486a59, 0x2ac508be1600785a5a, 0x3e0542a5b, 0x17a2a4680ca1842c06a5c, 0x7c6a0cc1900205a5d, 0x9913c2480f01c0280487a5e, 0xdf036034690c000c0107a5f, 0x790e41800a0120080007a60, 0x17a1f42e8510e81501801a028040aa61, 0x1681701e0340380506a62]
private def patchWords0_1 : List Nat := [0x1d02d04e0900d81a0320280489a63, 0x5c0780d01801c0280407a64, 0x1622946a0c80280206a65, 0x17a2e4578d41843006a66, 0x16e2bc540180100186a67, 0x16a2743e8550700606a68, 0x2743e8b00600405a69, 0xf8d61a83304a6a, 0x1f4308dc1ac3303f01e0340609a6b, 0x15e2f85801e0300406a6c, 0x18e30c6e01e0380386a6d, 0x1701e0380640b80e0180240389a6e, 0x3586703c0504a6f, 0x3a0442a70, 0x5084112c0d84a71, 0x2743e8540680505a72, 0x110fc1f03906e03c0707a73, 0xba1541a82f0300406a74, 0x770d6320630c003c0507a75, 0x2bc538d61a80505a76, 0x390640800a0120080007a77, 0x32c638d403c0505a78, 0x558a903c0704a79, 0x32c608d403c0505a7a, 0x2a43c86b0d20345c01e0300509a7b, 0x3e8540780d01801c0280408a7c, 0x7f0d6320630c003c0507a7d, 0x15e28c6c0d218c2e06a7e, 0xfe1e4318cc1903186a7f, 0x2842089a0740685a80, 0x2f43e85d0aa1601a0180280409a81, 0x358c818c3003b01e0380508a82, 0xfa1d41c0300300406a83, 0x36c6887c0e41905a84, 0x2ec508dc1ac0705a85, 0x1742a8300580a81101e0300409a86, 0x2f42e8900600405a87, 0x5b8a91ac350640540280208a88, 0xba1681d02a05206c0c01601a028048ba89, 0x1cc348d61a03085a8a, 0x2743e8500600405a8b, 0x6f0e01602b0500300407a8c, 0x1f43a8300580a81101e0300409a8d, 0x1f42783906e0d4198310e80f01d02003c0680a0120200391a8e, 0xd61a43901e0380486a8f, 0x15e1642783906e0d43c054030050aa90, 0x2cc548d61a03085a91, 0x45c2a85c03c0680a0120200389a92, 0x2a42487c0780705a93, 0x2743e85509e0e41a8310ac1400c014020038da94, 0x9d0fa14c1d83706a0c43a0560a81400d014024040fa95, 0x2543a8500600405a96, 0x1cc318ce1983205a97, 0x1f42e8550780e01902e0380600a012020038da98, 0x17a2543a85d0600406a99, 0x378b61601c02c0500300408a9a, 0x3e85d0aa0d41e0320380600a012020038ca9b, 0xba1541983c0700b80d014020038aa9c, 0x11b0720bc3a9d, 0x1a8b40e01602803c05c0700c014020038ca9e, 0x1f42e8540a00f01c0300340409a9f, 0xba0bc2a03c0640680a012020038aaa0, 0x7d0ba1501e0380600881001a028040baa1, 0x2e8500700c0110200300408aa2, 0xba0bc2a03c0400680a012020038aaa3, 0xfa174188540a00f01c03205c0680a012020038eaa4, 0x2c42e8510780c81701c0240389aa5, 0xf4178b40e81702701c0280389aa6, 0xfa0e41a8310b015028018028040aaa7, 0x7d0ea1741c8bc1601682a0480780c81202003c0680a0120200393aa8, 0xfa0d4188b00e81682a01a028040aaa9, 0xfa1401e0320600b80e012020038aaaa, 0xba0d43e0760e01502803c05c0700c014020038eaab, 0x2a05009c100170280480800f014024040caac, 0x3e8330a81401e03005c0680a012020038caad, 0xbd0de1742a03c0740e01701a028038baae, 0x174198310f81501e02003c0680a012020038daaf, 0xde0d4188b00e815029014024040aab0, 0x1f42a83d05e1701c0320600680a012020038dab1, 0x550f8170280380640c00d012020038bab2, 0xde1542883d05e1c02e0380600700c014020038eab3, 0x2a83d0760bc2e0380640680a012020038cab4, 0x1f42a83d05e1702803806c0c01102003c0700c0140200391ab5, 0xf41d82f0b8150280380400680a012020038dab6, 0x550f81702803806c0c00d012020038bab7, 0x4786f0700c8180180240408ab8, 0x1681381a02e0280386ab9, 0x23c378b00600405aba, 0x6f0e00e01b0300300407abb, 0x2a83d0f81701903005c0680a012020038cabc, 0x1681401a0300280406abd, 0x5a8550f81b82e02e0380388abe, 0xa81401a0300280406abf, 0x1a61cc6e0ce0e81702b054038050aac0]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x30780780d01401c0207024, 0x3d05e1f02e04e0600780d01401c020b259, 0x30b80780d01401c0207266, 0x7d0060780d01401c0207270, 0x309c0780d01401c0207271, 0x3e87907a1702703805c0780d01401c020c272, 0x790ea1641e8350a80e01903004c0680a012020008f279, 0x4401e03805c0680a0120200089365, 0x700a00c34a9, 0x550b01481c03205409874ab, 0x5e01c0d01402404064cd, 0x790060780d01401c02074d8, 0x1e42783d05e1f02e0540700d00d01401c020d4e0, 0x3541a82f0561602804e09411094e3, 0x3e85d0aa0d41787409c0f01c01c030050c4ec, 0x790ba1541787c09c0780d01401c020b51d, 0xf01c0340340505530, 0x550b80f01c02e0480687542, 0xfa1742a8740780e00d014020008a57d, 0x1e42b85509e0f43a0700c41801c03005c0780d01401c0211584, 0xe4178560a8050558e, 0x7d0f21742a84f05c0780d01401c020b5a4, 0xe00c0d01402404065ac, 0x1e0340500901001c02075c2, 0x1783c0700680a01202001885c4, 0x3e8790680c80d01402400885c5, 0x170270240440800f01c01c03095c8, 0x6c85d0aa13c1e8dc1601f03c0580680c0170220400780e01401c0214653, 0xde13c3c0580a81401e03405c0780d01401c020e65f, 0x5c85d0b213c1e02e0380388693, 0x660c41701a01c02066c8, 0xf213c1e87c0b81581c03005c0780d01401c020e6eb, 0x3c87507a3502e0540a00e01903004c0680a0120200090716, 0x5505e1701e03003c0680a01201c020b717, 0xbd0ba1381a02e0280387721, 0x2f42e8d80f00605748, 0x5d0b213c1e87c0f00780d01401c020b755, 0x1742c834044080577b, 0x7d0f21741c8310e81501e01a028040b781, 0x5b0f81d82e01c0240187786, 0x1742c8740c418057a2, 0xe21bc1a03202804867b9, 0xfa1c42a0420800e81c030034040a7c2, 0x1741d8270780e01801a02804097d3, 0x13a1f42a83d05e1c02e04e0700c00e018028038e7d4, 0x790d218c3e01e03803877d5, 0x1e42a84f07a0bc3e05c0700c00f01a028020d7de, 0x5e85d0b00e81c01a02800887ea, 0x1742a8d40f81e02703c05c0780e01401c020d7ed, 0x3e8790ba164484a, 0x3643785d0aa13c1c8780780b80f01c028038d883, 0x1885c03c0680a01201c0208885, 0x790ea13c1b82f1a81f02e0540700980e018028038f8a5, 0x720bc3a0680941102101e028020a8a6, 0x19c3281e03405058a8, 0x7d0aa0f4178700b8158270380600700c01401c020f8aa, 0x1ac3087c03c07058ab, 0x7e0a42704a0880b868ac, 0x7d0f21742784a05c0780d01401c020b8b6, 0xbe1242102a04808868b7, 0x1f43881a028020593b, 0x2744881a028020593d, 0xa61442701a01c020694c, 0x790ba1646c0d00f81d02a03c05c0900d014020008f9c9, 0x3c85d0aa13c1787c0700780d01401c020c9e7, 0x558a11600784a5a, 0x2f43785d0aa13c3c03403c0509a66, 0xac1483c03c0705a76, 0x2643c8940f81702b0540380509a7d, 0x5d0aa0e4188780e80f00d014020008ba81, 0x790ca0f4380600700c01301e034050ba89, 0x2f0540a00780d0140240408a8c, 0x1e4378360680505a8e, 0x7d0f21541e82f0b81381c0360600780d01401c020fa90, 0x2d42a86e05c0385a92, 0xea1bc3c0180200186a94, 0xba1442a01a0280206a95, 0x550680c0170140200387a98, 0xa01381802e0200386a9a, 0xfa1c41d0340340506a9b, 0x6e0bc1c0180240186a9c, 0x2443884e05c0385a9e, 0x7d0ba1d02a03c0700c00d014020008ba9f, 0x4e87d1201c01c0300300408aa0, 0x2543a8b00600405aa1, 0x1f43c82f0e80d00d0140240089aa2, 0x2543a8ae05c0385aa3, 0x540680c0170140200387aa4, 0x164278640c41802e01e0380309aa5, 0xa21142a01a0280206aa6, 0x1f0370440841000f01c01c0309aa7, 0x7d0f21742a83d0e00e018018028020baa8, 0x624402e03c05c0680a012020008aaa9, 0xe61bc380560a01086aaa, 0x3e87907a0e44aab, 0xf41881a0280205aac, 0xee1cc3701a01c0206aad, 0x950f21d42e84107a2603e0580a8118170220400780d01401c0213aae, 0x1f43c8340440805aaf, 0x624403a03c05c0680a012020008aab0, 0x7a0c41785c0a80d00d014024030aab1, 0x17a1742a83a0680a011020034050aab2, 0x7d0f21bc380560a01087ab3, 0x5e8b90ba16c1d0340340508ab4, 0x1dc378580a41185ab5, 0x2e0560480881001e0380308ab6, 0xae14c2701a01c0206ab7, 0x5b0b40480881001e0280308abb, 0x2f45881a0280205abc, 0x5e8b90fa1e44ac0, 0xa80e01903005c0600a012020038aac1, 0x7d0f21bc380360600887ac2, 0x1541e03805c0680a0120200089ac3, 0xea1bc1c0300300406ac4, 0x3741e8740a80505ac5, 0x3a84f0a80e01b0340300508ac6, 0x2d44e87d0aa13c480700780b80f01c028038dac7, 0x5c0ac1502703c0600780d01401c020bac8, 0x1f8391681c02e0580ac1402303c0600b80f01c0300510ac9, 0x8580d0164384aca]
private def patchWords1_1 : List Nat := [0x5707e0e41a8b40f01c02c05008c0c01701e030050facb, 0x7d07a0bc380580a01181c030034050bacc, 0xce2d82e05209c0f00d01201c020aacd, 0x3d8780700c8180180240408ace, 0x2643c8540680505acf, 0x1642785c0480881001e0380309ad0, 0x688350660c42a0520280488ad1, 0x11c2285803c0685ad2, 0x6a83d06a0bc3e06e0380388ad3, 0xb614c2785c0380306ad4, 0xba154278380600986ad5, 0xdc198380340205ad6, 0x2b8551301d83a0380300508ad7, 0x30dc0780d01401c0207ad8, 0xaa13c1c0300300406ad9, 0x17a2d43e83906a1e038054030050aada, 0xf4178740b81502701c0280389adb, 0x3d06a0bc1c0180200187adc, 0x6e0cc1701a01c0206add, 0x3e83d0f01c03505c0a81381c03003c0700c01401c0210ade, 0x3e83d05e1702a04e0600780d01401c020cadf, 0x3e8790ee2e02e0560700688ae0, 0x7d0f213c1785c0ac1501c01a028038bae1, 0x3e87909e0f4178700b81501801a028038cae2, 0x1742a84f0700d00f01a0280209ae3, 0xfe11c4a07c0dc1902c0540a01381e0380600780e0180280212ae4, 0xea1bc3c0700b014823036060088aae5, 0x3741e8d80b41602a0340340509ae6, 0x17a2e45b8340440806ae7, 0x3c8550e80d81a02e0280388ae8, 0x3e87907a1c02c0540900e018018028020cae9, 0x4c87916c0d84aea, 0xfa17c2a83d0f01c0270380600b80f01a028038eaeb, 0x3e83d0f01701c03005c0780d01401c020caec, 0x23c378540680505aed, 0xfa1e0380660600b01302003c068aaee, 0xfa1641e8390f01c02e04e0600b80f01a028038eaef, 0xd51b03402c0500941187af0, 0x5909e0f41c8780b80b80e018028038baf1, 0x7d0ae1e0380580a01181a0300440800f018028020faf2, 0xb90b21381a02e0280387af3, 0x790ea2e03e05c0ac1501c01c030050baf4, 0x1ba15c2a83d0f81e0270380600b80f01a028038eaf5, 0xee1bc3c0180240186af6, 0x2e83f0e0198310600b014023030034020caf7, 0x7d0f21742783105c0780d01401c020baf8, 0xfa1742a87809c0780d01401c020aaf9, 0xfa1743c04e0700780d01401c020aafa, 0x1f42e8780a80e01a01a0280209afb, 0xee1bc3c0380640986afc, 0x154278180200185afd, 0x1e4378560a80505afe, 0x15c278180240185aff, 0x7d0ba1643c04e05c0780d01401c020bb00, 0x5d0aa13c3c07003c0507b01, 0x5e0ac1383403c0506b02, 0x3c85d0aa0bc3e0380680780d01401c020cb03, 0xac1083c03c0705b04, 0xea1a43284b0f01c02c05003c060ab05, 0x9e12c2385403c0506b06, 0x5e09c250440840d01101e034050ab07, 0x790e01881b0300440807b08, 0x3c8740c40d81a0220400508b09, 0x12c2385403c0505b0a, 0x1e42e84f05e1f02a03c0700780d01401c020db0b, 0x2f45b85d0aa2c01802a0440809b0c, 0x951302402c0500941187b0d, 0x3c85d0aa0f43e06e08c0d0170220400780d01401c0210b0e, 0xfe1a43102a0480886b0f, 0xae13c280380600986b10, 0xf21d43705c09c1106b11, 0xf21f83e01e0380386b12, 0x1e43487c0540901101e0380389b13, 0x3f86b0d01202304003c0508b14, 0x1e42c85509c0e01b0340300509b15, 0x1721e42c8d00e81702a03c05c0900d014020008eb16, 0x6e8710a20f43a0580700d01901a028048cb17, 0x2c8550720c44d0980e81c0310600b80f01701a0280410b18, 0x9d134260380620b01400d014020008bb19, 0x17a1e42e8590f81d02a0380600680a012020008eb1a, 0xea1541c8310b80f01701a028040ab1b, 0x5e85d0b22502a0380600680a012020008cb1c, 0xb21543e06e0c81706b1d, 0x2e45a87c0dc1905b1e, 0xcc178340280085b1f, 0x3c8750aa1701c0300300408b20, 0x3741e8d41742e01c01a0280089b21, 0xcc178300200085b22, 0x6e83d0760d42d0540340508b23, 0x3742a83d06a1d01c0320600680a012020008db24, 0x5307e0f4188540680680a012020008bb25, 0x488710f8170290320380488b26, 0x7a0d43e0580a80e01903004c0680a012020008eb27, 0x3741e83b06a1e83c01a0280089b28, 0x2c8550720c43c0740b80f01701a028040cb29, 0x7d0f2174680740780e00d014020008bb2a, 0x2743e8940f00e81c01a0280089b2b, 0x2a8390621e03a0700b80f01701a028040cb2c, 0xf21d43e03c05c0906b2d, 0x2743e85f0b22684a0700a81400d014020008db2e, 0x1202083c0680cc16028018020008ab2f, 0xea1742a8390620f01701a028040ab30, 0x164278540280085b31, 0x4e87d0ea18c2a0420280088b32]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x381a028048401a, 0x1a028008301c, 0x981a0280084259, 0xb20f41c809034050625f, 0x7a0e4048540340506260, 0x7a0e40485c0340506262, 0x7a0e4048780340506268, 0xf21bc300340440806272, 0x214328b40680505275, 0x70340503276, 0x26c3d84c0580305279, 0x8a0f41c809034050627a, 0xa60f4370680c014024040044080a27f, 0x1d83c0700980d0120180188292, 0x1e42f8570a61f0370680c01680d01200c010d2c2, 0xf23603e06e0c01682c0460880780d01200c010e2c5, 0xb615c2c01802401862f9, 0x9d0fa1ec3c85a0b0068732b, 0x6c8390ec158433a, 0x2643c8bc0780705355, 0xd90ba1541e8390f81100e014018010b362, 0xbe10c2602c0500986373, 0x1e43a85c09c1105383, 0x1d43185409c1081701401c00893a0, 0xd91b83382e04e09811073cf, 0x5e0b81600f01a02401874a3, 0x2e4578b602800854b2, 0x6e83d0a81402101402000884bb, 0x370520941a01e02804874c0, 0x2ec2d8d00e004054cb, 0x10b01a43834cd, 0x3e8790a01082001a02802084cf, 0xdd07a1e03a03803005074e3, 0xb21700e00e01801064ec, 0x3741e8b40e805054f3, 0xf21f00e00e0180106569, 0xb615c2e01c02401865a4, 0x3a03a0680c80d01402403085ac, 0x1c82f02800846f4, 0x1740187c0d00780d01401c0209716, 0x1ba2e42c83d0c40086719, 0x1782900e01201c0106775, 0x16c2b8720cc18057d4, 0x10b21c028393a, 0xf21d42a8510dc170694a, 0xb21542e01c01c0106a61, 0x2c84f0280084a6e, 0x1b230c6605c09c1306a85, 0x3e8790de16c380600a01088aa9, 0xaa1442e03c05c0906ab0, 0x3c86f0280084ab1, 0x2c8550b80f0170240280088ac8, 0x390780b80e00e0180107aca, 0x5c85d0b20700a00e0180108acc, 0xaa1442e01c01c0106ad5, 0x2643c84e05c0385adb, 0x3641c8251b80d00e0140180109ae8, 0xf41a82f0f01c01c03003c0509af2, 0x2643c8420440085afb, 0x390780700a00e0180107b02, 0x16c2b83204c0805b06, 0x3741e8620840085b15, 0xec1083c0380305b17, 0xba1543c0700d41606b1a, 0x550f01c0350660b01407b1c, 0xb61442e01c0240106b24, 0x2d42a8780700605b25, 0xb21702b01c0180106b27, 0xbe12c340660c01186b28, 0x14c2182e0580a05b3a, 0x10c2e02e0580a01301e0380489b3c, 0x2e4568591781500e0140180109b42, 0xaa11c2e01c01c0106b44, 0x3641c8620840085b46, 0x10f2200103b47, 0x9210c2c01e0300486b48, 0x1722d85a0140180086b4c, 0xb81580f01c0180106b4d, 0x5c85908a10c120220080088b50, 0x6c83d0720700a00c0080088b51, 0x6c83906a0700a00c0080088b52, 0x6c0d00f0140180086b53, 0x3746c8d60280085b54, 0x1e43087c0380305b56, 0x570921700f01c0240107b57, 0x2c8570dc1a0300480280088b58, 0x2e85907a0e44b5b, 0x1c8210380304b5c, 0xfe0e4370600780b81201c024010ab5e, 0x520f00f01c0240106b60, 0x1501a0320580880a0120180089b61, 0x7a0a42c0500940e06b62, 0x1742c83d0720805b63, 0xba1542c0380600a86b64, 0xac1500f0140180086b66, 0x24c398420440085b68, 0x1b22f42e8390c40086b69, 0x24c398480500205b6a, 0x5208c1e01e0380486b6f, 0x148b41642881a0140240088b70]
private def patchWords2 : List Nat := patchWords2_0
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x1f00a2a83011, 0x3e0a82013, 0x1780f01d03806c0980e01a030018a01a, 0x15207c212c, 0x1722741481f00a0e0612e, 0x7903e2a831a4, 0x1f15429031b1, 0xb41287e0f41e051d0, 0x558b81500e01b01801001881ed, 0x5c83904607c420c, 0x5c83903e0104223, 0x1481f0480104229, 0x17a2ac540340500806250, 0x6e0cc5d0ae1540a86253, 0x1a40f8ac1541b0525a, 0xf41c809034050525f, 0x2743e85a0740685260, 0xa4350640c40f01201e0380489262, 0x2e40f8050ec0d85264, 0x1ec3881f0f80105265, 0x3e86e09c1001d02e0540808268, 0x520940f87e0f01c06269, 0x1f154090326a, 0x1ec0f87c0c8010526d, 0x3641c8bc0f8070526e, 0x1f43583504e1502301e028018927a, 0x374658b4150280527f, 0xb903e2a83292, 0x1d93b409832a8, 0x48f9200b832c2, 0x324148bc0f807052c5, 0x1f0062a83330, 0x1f1682a83331, 0x6581f1681d04336, 0x3b81f00a1e04362, 0x3e2b85003c0480106363, 0x5c8ab03e00c120220400208365, 0x1ac348640380105367, 0x1a40f864008008537a, 0x1560e41681f0060106394, 0xb914207c3404, 0xb903e00c34064078010743f, 0x1e43281f0680b05441, 0x698cd0660c43706c0d00a08467, 0xfa1e4368a414428064dc, 0x5c8ad0f22d0510a00c418084e0, 0x1c82b03e06444f4, 0x19a0e41681f1701e06514, 0x2e45781f168008551a, 0x570f41e0340660b0120751c, 0x5d0b615c3c0700cc160751d, 0x2243485c0780705538, 0x224348bc078070553d, 0x5a0945d0b81500a0653e, 0xb915a1e40f8031982d07553, 0x2e45a8850f21941c0340300509572, 0x1762dc5402804c0806575, 0x6e0845d0b81540e06584, 0x3586903e1b0458f, 0x49306f2503593, 0x2e4568c418430055a2, 0x668c40e41903101200800885a3, 0x5c8590ec0d845a9, 0x558a103e2d01f03a07001085ab, 0x921142c03e0700c065ac, 0x3b04207c35ad, 0x2e45682404408055ae, 0x1a40f8aa0f019055b0, 0x1722b4500640c418065b1, 0x1d507e75835b3, 0xf207c570a00d000865b5, 0x2e4558a703e00855b7, 0x6581f1ac33045bb, 0x2b45287e0f41e055bd, 0x91e0dc198380580a865c0, 0x790c207c35c4, 0x1d707a0a435c8, 0x1fc3480a00800855ce, 0xab03e2c85203406401075cf, 0x91e7545583f04a07c5c0380640b0a5d1, 0x558a703e2e01f03806400885ec, 0x1fc3380a0080085653, 0xf8199140104657, 0x370dc1b0340660580a07659, 0x3641c81f06c00856eb, 0xad1682a03d0740d018076ec, 0x8d1082001902404408076ed, 0x3aa2d45581f0d01983003e070010a6f2, 0x2743e84a0540285717, 0x2b4558a106e07c5a03e070008971a, 0x6e0ac1c018010018672c, 0x2ac0f8b41401b8340660c00089739, 0x2b40f8be1700f81d0380600109760, 0x3641c83703e330576e, 0x19c3081f07c0e81c0300080089772, 0x5e07c5a0b20680086784, 0x1d707a0e4379c, 0x610f01c01f0380600a877b2, 0x5a86704a07c3c0680c00f81d038008008c7bd, 0xf61e43381c00800867bf, 0x15612c0f8bc0f81d067c1, 0x1581f06c0b047c2, 0x1722d40f86e0d018067c3, 0x17207c5b0360480106878, 0x24783906e09048aa, 0x22c358540680505929]
private def patchWords3 : List Nat := patchWords3_0
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x7f0d61a0240460800507000, 0x18c1481b0260085003, 0x3a0042004, 0x3a0082006, 0x1a43181b0260085009, 0x1c10367083011, 0x2064182013, 0x6e0f81e01c024038601a, 0x60f00d01401c0206024, 0x320545e0a40240106025, 0x2b0420703027, 0xac1f036038050512c, 0x2f454830054088512d, 0xd41283e030040512e, 0x18c0d8130600085185, 0x770ce1b81d02e054050718b, 0x5c8a914a18c580ae0e00e817028020030c1a4, 0x2842089807006051b1, 0x9d1062001702804c080720c, 0xfa1c43183a0700a06214, 0x2e4528700d80e81a028020030921c, 0x2842089c0780705223, 0x158270380504229, 0x82100050080040040007250, 0x1fc3184c0901185254, 0x2244189c038048525a, 0xf61c41e024038010625c, 0x1486a0c81881e0240380488262, 0x2f45a8d81a03285264, 0xf6194310100040006265, 0x61700d01401c0206266, 0x20c318881001a03002e0500809269, 0xfa1846d0d81941e0626a, 0x1762f05b01c018010626d, 0xfa00c0d01401c0206270, 0x61380d01401c0206271, 0xd10c63105e0b01482881e010008008b277, 0x3e86b06a09c2a046028018827a, 0x1721ec318310f01a01e03a0500500800c008008e27f, 0x16a2d80800c0080086292, 0x528450fc0f842a8, 0xf81d02e03403852ad, 0xf81e02e03803852ae, 0x1f03606004042af, 0xf81c03003004052b0, 0xf81a03202804852b1, 0xf81c03203004852b2, 0xf81e03203804852b3, 0x1f03606805042b4, 0xf81d03403405052b5, 0x1f03c06c07042b6, 0xf81d03803406052b7, 0x1542883c05c09052c7, 0x1782d04e03403852df, 0x1782e04e03803852e0, 0x2f0560a004042e1, 0x1782c05003004052e2, 0x1782a05202804852e3, 0x1782c05203004852e4, 0x1782e05203804852e5, 0x2f0560a805042e6, 0x1782d05403405052e7, 0x2f05c0ac07042e8, 0x1782d05803406052e9, 0xd81300c00842ef, 0x1f83d06e0340385313, 0x1f83e06e0380385314, 0x3f0760e00404315, 0x1f83c0700300405316, 0x1f83a0720280485317, 0x1f83c0720300485318, 0x1f83e0720380485319, 0x3f0760e8050431a, 0x1f83d074034050531b, 0x3f07c0ec070431c, 0x1f83d078034060531d, 0x36c638c31a0040531f, 0x1cc388ba15c2a05330, 0xf21942a04c0280306331, 0x1a4328780300405336, 0x314128b80f00605339, 0x2784e08e038038533f, 0x4f0961200404340, 0x2784c0900300405341, 0x2784a0920280485342, 0x2784c0920300485343, 0x2784e0920380485344, 0x4f0961280504345, 0x2784d0940340505346, 0x4f09c12c0704347, 0x2784d0980340605348, 0xb80e8170280380600900c00c010a351, 0x691602a85101c0240107356, 0x27d0360640a8030380107362, 0x150060700d01000c0107363, 0x1170720e81401a01c0207365, 0x2f85e0ae038038536c, 0x5f0b6160040436d, 0x2f85c0b0030040536e, 0x2f85a0b2028048536f, 0x2f85c0b20300485370, 0x2f85e0b20380485371, 0x5f0b61680504372, 0x5f0bc16c0704374, 0x2f85d0b80340605375, 0x1d8380600880c01000c008837a, 0xec138220080085384, 0x20c318a604c0185388, 0x2e8510740e0170280280088394, 0x3786e0ce0380385399, 0x6f0d61a0040439a, 0x3786c0d0030040539b, 0x3786a0d2028048539c, 0x3786c0d2030048539d, 0x3786e0d2038048539e, 0x6f0d61a8050439f, 0x1722c4318310f01a01e03a0500500800c008008e3a0, 0x6f0dc1ac07043a1, 0x3786d0d803406053a2, 0x780d01801c02804063bf]
private def patchWords4_1 : List Nat := [0xb916c0500800c00800873f3, 0x16c2881c0240105404, 0x398630d00e8170280200308408, 0x1a0240083426, 0xd81a41e03906a0cc0507433, 0x18c3e076038030543b, 0x770c21f01d038054070743f, 0x1d53ac0c03441, 0x1a01f03803c038040644e, 0xa21143d0740d0150644f, 0x2dc578380640985456, 0x6c83904a0d00a00c0080088457, 0x1a81f03a03c0380506466, 0xc61f03701c01c0306469, 0x1742883a0680a0546a, 0x2f8450b00f81c0300500988492, 0xbc1702c01a02401864a3, 0xfc1d82700800854bb, 0xe21943405a0a812064be, 0x6e0a41283402804864c0, 0x2744a8580a012854c8, 0xf200c0d01401c02064d8, 0x2b0380600a80a00c00800884dd, 0x680c01701402003864df, 0x630620bc3c0680740a00a010018008b4e0, 0x2887c0c80e81a02803801084e5, 0x7d0f01a81d0380600a874f4, 0x1ec338610fc07054fd, 0xb41501e83a06c0d01807514, 0x18c3e0380640980e00e018010951a, 0xb81401e030038040651d, 0x548a316c070451f, 0x19c318680740b81401c0200309521, 0x2b0d0198300280380507522, 0x1742a8380600a85523, 0x1742a8380600a85536, 0x1541c0300540980e00e0180109539, 0x5c8630722c8570a00f41d0390680740b814020028031053b, 0x2f45a8780e01a8553c, 0x138250340504541, 0x2fc2f86c0580305544, 0x11c228430340505546, 0x2a04c08b800380606550, 0x162214328510680506552, 0xb81380e00e0180106553, 0x851342201d0380680a0755b, 0x2c45283a0680a0556d, 0xbf1702c03c0700d4198756f, 0xae13c2c0380640986570, 0xc615c1e8290b41601c03204c0700a00e018010e571, 0xa91702a81c0320600a87572, 0x3d06a0740e01702a0280088574, 0x6f0c60e019026028008757d, 0x17c2282c0500985582, 0x2f45a898120228558d, 0x2f42e874068050558f, 0x2f42e8d00e00405594, 0x780e00e01802a04c0507595, 0x2d42a89c0780705596, 0x1ec338630e004055a2, 0x2e0380640980e00e01801085a8, 0x5e8650ba1541a02402801085aa, 0xba1443d0740d015065ab, 0x1742887a0e81a055ad, 0x2d42a86404801055b0, 0x2d42a87c07807055b5, 0x27c428ac15029855b6, 0x2f45a8380600a855b7, 0x3a01825b8, 0x2d42a88404801055ba, 0xbf1702c01c03005409875bb, 0x2c0540a00e01802a04c05085bc, 0x2f42e88204400855bf, 0x2f45887a0e81a055c1, 0x340500901001c02065c2, 0x628250fc17845c3, 0x2fc5282c05009855c4, 0x2d42a87006004055c5, 0x17e2b41202200800865c6, 0x570f41b8350680b413875c7, 0x450f01c0340660b011875c9, 0xab15207035ca, 0x5709e1e03906602800875cc, 0x1d43283806009855cf, 0x5f0bc16c2c045d0, 0x570f41b8350680700c813020028008b5d1, 0x6f0d60fc1d845d6, 0x3f07607c0d845ea, 0x2b87a0f01c8350680cc16085ec, 0x1782703e05c03855f6, 0x1782803e06004055f9, 0x1782903e06404855fd, 0x1782a03e0680505600, 0x2f05607c0d84602, 0x1782c03e0700605604, 0x1782d03e0740685605, 0x1782e03e0780705606, 0x1f83703e05c0385630, 0x1f83803e0600405633, 0x1f83903e0640485637, 0x1f83a03e068050563a, 0x5f0b60fc1d8463c, 0x1f83c03e070060563e, 0x1f83d03e074068563f, 0x1f83e03e0780705640, 0x6b0ce0503646, 0x37c0402654, 0x4f80402657, 0x2e4570ac0780d01702c028030965c, 0x17c258680cc180565f, 0x2784703e05c0385660, 0x2784803e0600405663, 0x2784903e0640485667, 0x2784a03e068050566a, 0x4f09607c0d8466c, 0x2784c03e070060566e, 0x2784d03e074068566f, 0x2784e03e0780705670, 0xbe1642286c0d01986671, 0x770e21a4350320540907676]
private def patchWords4_2 : List Nat := [0x630d01802704808c1007677, 0x2f85907e0e40485678, 0x3786907e0e4048567b, 0x1ac348720380485681, 0xf219c3287a0340506685, 0x2f85c03e0700605689, 0x2f85707e0dc038568a, 0xab1422c0368b, 0x3786a0be1680505690, 0x2f85703e05c0385694, 0x2f85803e0600405697, 0x5f0b607c0d8469e, 0x3786a07e0e805056a0, 0x2f85d03e07406856a1, 0x2f85e03e07807056a2, 0x3786c07e0f006056aa, 0x6f0d617c2d846af, 0xde17c1f836bf, 0x1f83705e09c03856ca, 0x1ec3186103803056cd, 0x1f83905e0a404856d1, 0x1f83a05e0a805056d4, 0x3f0760bc15846d6, 0x1f83c05e0b006056d8, 0x1f83d05e0b406856d9, 0x1f83e05e0b807056da, 0xde0fc17836e6, 0x3786d07e0f406856eb, 0x1a43e01c02401056ed, 0x1a43187c03804856f1, 0x3786e07e0f807056f2, 0x2784705e09c03856f5, 0x2784805e0a004056f8, 0x2784905e0a404856fc, 0x2f85e07e0f807056fd, 0x3786c05e0b006056ff, 0x4f0960bc1584701, 0x2784c05e0b00605703, 0x2784d05e0b40685704, 0x2784e05e0b80705705, 0x7e0bc0f8370b, 0x2e8030f81a00d01401c0208716, 0x3786d05e0b4068571a, 0x6f0d60bc158471b, 0x3786a05e0a8050571d, 0x3786705e09c0385723, 0x3786805e0a00405726, 0x3786905e0a4048572a, 0x3786e05e0b8070572c, 0x2644f096038050572d, 0x5f0b613c258472f, 0xa6c0002731, 0x2f85a07e0e80505732, 0xbe13c0f83733, 0xbe0fc0f83739, 0x9e0bc0f8373e, 0xbe8000274a, 0x1c7390040374c, 0x611c24000374e, 0x54ba98000374f, 0x4839080383750, 0xba1642783d0f81e00d01401c020a755, 0x3897140383757, 0x2f85807e0e0040575a, 0x289514040375e, 0x658c71a80504760, 0x2b4518be0300485761, 0x2bc5f0b00300405763, 0x2f85c07e0f00605765, 0x8f00382766, 0x6f4038276c, 0x380680c0140240400700800c010a76d, 0x31c618dc038038576e, 0x3786807e0e00405772, 0x2f85909e124048577f, 0x1322784901c0280486780, 0xb6168090110200280307781, 0x2e8550600b0150220300408783, 0x338650340504784, 0xe4178740d0128220420280209785, 0x3e06e0881082001c01c0308786, 0x5e0a81400d014024040778b, 0x5c0ac09011020038030778f, 0x2c84f0b8090110200380308791, 0x2c84f0c81883005c0380308792, 0x3c85509e0f41787c0b80e01801a028020c794, 0x1702b01c0180105796, 0x124218580300485797, 0x2185c05c0b0140260380488798, 0xa41e01c024010579e, 0xae1242e01c02401067a1, 0x1582907807047a4, 0x238450b006847a5, 0x258470a805047a6, 0xa41183c03804857aa, 0xba154278780e005067ac, 0xd81a01401800857ad, 0x358610f807047ae, 0x1e83505e1e03803806005087af, 0x61b80d01401c02067b0, 0x1e43f07c03803857b3, 0xf21a43187c03803867b7, 0x3c8690f80a81202203803887bb, 0x1582a01401800857bd]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x1b0260083003, 0x3a0242008, 0x3c8570d01801c03205009810014008008c009, 0xe014200f, 0x4790331e83010, 0x2b052070304d, 0x4b0920703084, 0x7e0840083085, 0x2f86e0d81902700e0180108086, 0x2a4518be0380485112, 0x17a174360680cc1081d022034008a113, 0x1fc0d8780d01981602804c0089115, 0x18821028024008514f, 0x1300e0083185, 0x1f8420500084198, 0x1d82103803041a4, 0x6c1e03204800851ba, 0x7e1b0340660840f01d022034008a1bd, 0x1e821028024008520c, 0x1fc3d867008008520d, 0x6c0c815a709f81e02e0580709213, 0x5b85715c1b83404e05c0a0822f, 0xba13c2c0460680c8180260440800c01000c008e24b, 0x2b4268d20e4048524f, 0xfe18c3402c0500986255, 0x1fc1d81b0d01981602804c0089257, 0x7b0ee1a41d87004c0807258, 0x44883038048425a, 0xb613419024024010625c, 0x2c84b08a1201602804c0508261, 0x1fc3d83b0580a0130200240089269, 0x7e08c360680cc0a0626a, 0xb61142402c050098626b, 0x1ec3883c0640905274, 0xac0500800c0080086277, 0x3f82302a01c350680c40f814026024008c27d, 0x16c0500800c008008627f, 0x1bc3f0740280485291, 0x3c8610380304292, 0x4908e1142081b03804072c1, 0x2dc2b87a07406852ef, 0x1ba701f03606603801872f5, 0xbe12c2402804c0806365, 0xb215c2402e050080637f, 0xec210280240085380, 0x1d82107c0704382, 0x7f0c61e0330600500987393, 0x7a0f01b8350620740a873a0, 0x3d0461f83d0780e00f873be, 0xd8054fc07043f3, 0x17c2286c0d01985414, 0xec1f03c0380485422, 0x1ec3881c0240105427, 0xdb0b20ec3e06604c0800e018020018b428, 0x7f0f41b81d02e0540a07429, 0xf61843603c06c0b0642a, 0x2f42e89a0740685433, 0x2fc5182c0500985438, 0x1742a8780e01a85442, 0x1c86e0d0180140140180088445, 0x16c0a8440840b0140260400089457, 0x770f811821028024008747d, 0x1ec3f0740280485492, 0x25c3b85807006054a9, 0x5c8af02800844b2, 0xf21d4338920b015029046028048a4bf, 0x6183906609c118780e419884d0, 0x1e83806a0c41282101c02401094d9, 0x8783d04604c1d02804c00884de, 0x630f81c0330600a01182103e074008b4e0, 0x2b83b06209c360680cc1102102a0480880e01a02001904fc, 0xf61f03201c0240106500, 0xb916e15c3d0780e41a80d018010018b517, 0xfe194660c818c198651a, 0x561a0330600380506522, 0x268450340604529, 0x1222145d0b4150220652f, 0x16e2e03d0780e41a80e01a010018a533, 0x490ac1081f0360080087537, 0x3986f020008453b, 0x1442481c0240105547, 0x770a21f0210280240087558, 0x3f86308e1041e8660c01702d04e0900f81d028024009055a, 0x3f87708a09c118780b0130240380600a01201c0240110563, 0xfe19c3104a0881086567, 0xbe114360680cc120656a, 0x1cc378640080085575, 0x11a2144189e0740e01501c028048a579, 0x7a0dc1a83403a05c070757c, 0x21e0240291400c008657e, 0x1f83e01c024038557f, 0x790c80d8170240400107580, 0x16c238420080085581, 0xf21dc3402e0500806588, 0x1902a01c3589, 0x268450f01a01f0380600a08592, 0xfe1ac3302804c08065d1, 0x3e87908e1141e03a0380688658, 0xec13810008008565c, 0x30c0d81902b4e13f0dc0380489678, 0x15c27838064098567b, 0xec17827008008567f, 0xf21d831014008008668a, 0x1062784e01c02403866a3, 0x2fc2f86004000056eb, 0x21c4185e09c03856f5, 0x2fc5283f0460b056fc, 0xbd0ba16c2b83b06209c3d01a020018b70a, 0x2dc2b84b0e41a8300320540809751, 0x3641c8640880105764, 0xb71702a03d0780d0198779b, 0x7a0f01a83403a070070779d, 0xc61f83903a0700c01501c028048a7a3, 0x3d0780dc1a83403a02800887a4, 0x6b0c207037ae, 0xec1880a01000800867be, 0x15c2582804c08057c0, 0x15c258680cc18057c1, 0x561a03306003805067c2, 0x1982f02000847c3]
private def patchWords5_1 : List Nat := [0x5708c1001902804c08077c6, 0xb70ae1e83c0680cc1281c032054070b7c8, 0x1e83c0640b00680c01000c01097cb, 0x1b63146c01802001867cc, 0x2dc5087a0f01a857ce, 0x2e42c8c40c801057cf, 0x290e41a83206205409077d0, 0x7208c2e04e0980b067d1, 0x3646185c09c13057d3, 0x3646185c09c13057d5, 0x450b00680c01001001877d6, 0x1321e43b86500800867d7, 0xe4128740dc1b03506803804097d8, 0xe41782400800857d9, 0x6e0d81a83402e05807077de, 0x7c0dc1b03506809c13077e2, 0x670f80f81e02403801077e4, 0x620c00500800400400077e5, 0x3d06e0d41a02d05609c07087e6, 0x3541a8700a004057e7, 0xb615c2a01402400067e8, 0x488750e61c42a05202804887ea, 0x12e24c4705a09c12067ed, 0x24c4184e09812057ee, 0x3a8651242000a01200800087fe, 0x650f41e02f05a0b01207807, 0xfc1286c0d01985813, 0x9a1043d0780d01206814, 0x9a1143d0780d01206832, 0x238580a00c0110180200088835, 0x1bc3f07c038048583c, 0x16c2f0540280485840, 0x830c62783f01c0240387849, 0x16c3f0780e01780e014024010984b, 0xdc1987a0dc1a0584d, 0xcc178560a0108585c, 0x1cc378560a0108585e, 0xc41287a0e81a05864, 0x5f0a0100180260440807868, 0x5f85f09211c2082804c080886c, 0x1fc3484a088108586d, 0x7f0e81a01a02c0500807878, 0x3f84a0881081602804c0808880, 0x358680cc0b8140260480808883, 0x14a25c3b8450700606885, 0xfa1902c03806c0900e018018010a89f, 0x3644c8971b80901001c00800098a0, 0xae1043d0780d416068a1, 0xae11c3d0780d416068a2, 0x4888710a1943c0580a011888a3, 0x3e0640b01482301c01c01088a4, 0x10a2704701c01c03068a5, 0x1382100e01201c01068a6, 0x4e8580700700c00e01801088a8, 0xa1602804808c06068ab, 0xe41a81c01c01058ae, 0x2344189803004858b0, 0x550a01301802c05409878b4, 0x10721404838b5, 0x5309e03c2f0580a806078b6, 0x27f036a0038b9, 0x27f03207038bb, 0x421682c04a03803068bd, 0x1b03204c38be, 0xa41181c02401058ce, 0x1100a00838ee, 0x7907a0e40e00e0180107904, 0xb90b20700a00e018010790e, 0xb21702702e0500800e012018010a914, 0xa80f4fc070491e, 0x12620c4a0540981206927, 0x1081382604806409011012008008a928, 0x5907a0e40d80c008008792a, 0x590721381e014008008792b, 0x1642b84e05c0a0120200280489932, 0x254428180200185933, 0xb210c2703c05c0b06935, 0xba0f4188580680880c01000c008a937, 0x1e83911c1381801000c008893a, 0x1742c0380600880c01000c008993c, 0x254478180200185941, 0x2744d88810c0981001c0240109944, 0x418630bc0f8495d, 0xce1f83c01c034040695e, 0x9b0fa1ec3b85c0ac0707960, 0xae1042103a0540886965, 0xec1b8720cc1805969, 0x7d0f20f41d83e030040796c, 0x5e0f81a014024008696d, 0x7a04c2d042074008697c, 0x460f81d01a030038697d, 0xb41187e0f01c01f01c028048997f, 0x91e0fc118180100186980, 0xe41183e0380385982, 0x2fc2f86604c0185983, 0x1f43c85d0261e8340420200089984, 0x5b0b80f01b0260380187986, 0xe41f0360380505987, 0x1e0370680900e0170280280089988, 0x15c2987a0dc1a05989, 0x2b0420700c013014008008898a, 0x17e20c3185f04c018698d, 0x5d0a01181c03004c080798e, 0x450fc0f8160240180107990, 0x1ba70270460860380187991, 0x578a70280084992]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x840082014, 0x27d03605405a86030020701e, 0x13c0f81101201c0086022, 0x570820683032, 0x2fc528b8070060504e, 0x4a1100900e0080086085, 0x370780900e01201c01070d1, 0xbe10c158250b41602a04c0901180e018020018e0d2, 0x1e43685f0ae1242085009c0700c014020030d0d5, 0x5f02a04c0885a09c06870db, 0x2343684404801050dc, 0x2f84304a1502604805006880dd, 0x1480f0061502404604801080eb, 0x570b41602604a03404870f1, 0x25c4385a09c12850f2, 0x4588912c07040f5, 0xf01a03305a0b01200c012020018a0f6, 0x930b41382604802000870f7, 0x4d89302003040fa, 0x4a2880900e00800860fd, 0xbc1380700900e01801070fe, 0xbe1241385809c12815024030048a0ff, 0xbf14a04c5c0380540607106, 0x548a30380484112, 0x5e0b80700900e0180107113, 0x14a2f05701c01c0306114, 0x2945181ba702f00e01201c018914f, 0x2502a04c2d0580a81482604a08c068b176, 0x15217c2e8570920706177, 0x780e81801c0340406178, 0x5a0942d0580900a06179, 0x5e0d816014020030617a, 0xb215420836048010617b, 0x314128780b0060517c, 0xe90160242804a088108717d, 0x620bc1285a0b012016028028030a17e, 0xb90b215c22836048010717f, 0x770ce1882d04a0840507180, 0x5e08c1c0180240186181, 0x250b4140250420540887182, 0xe2194360140180206183, 0xba15c2a04f09c0380487187, 0x1dc3985a09c1205189, 0x1642283e0700981201800c010918a, 0x2a01c0184e094110618c, 0x7a0e45a0a81400a0618d, 0x5285908a0f81c026030018818e, 0x2643c84c058030518f, 0x3f0720680881001c0300488190, 0x13e2644282c0500986191, 0x1fc368040040005192, 0x1fc3182c0500985193, 0x724079d40340085198, 0xbe10c1f8250980a0619b, 0x2ec2d89c078070519c, 0xfa18c2c0480700a061a2, 0x5203c0184404801061b0, 0x520941f03402804861bd, 0xbd0ba094510580901001d0380500700900e018010f1d9, 0xb81100900e00800861fc, 0x15215c24810008008620c, 0x3f83b04a06c340660500088213, 0x1702901c024030010621d, 0xec1882707c070524a, 0x1642200e008008524e, 0x9c1f03c0380385256, 0x4a1700900e0080086257, 0x4f0980780c81201a0300408259, 0x29c528b8034060526f, 0x4c89c12c0b0140260380108273, 0x3f8630780980e0180100188277, 0x3c8380380600900e0180108278, 0x2fc2f884048010527c, 0xfa1e43105807004807004004000a27d, 0x2ec2d890060040527f, 0x13c2480e0180280486280, 0x1d0364083281, 0x9912c0f01b0220380087282, 0x5018008328f, 0x7208c0e00e01801062b8, 0xfe1a42487009410862b9, 0x2f85e01c02403852bf, 0xae1141480f08c0900c01200c010a2c0, 0x27c3f84c05803052c3, 0x9f1061302404603804872c4, 0xbd1721640e00e01801072d2, 0x12a2142c04603001862d5, 0x1b83380e00e01801062d7, 0x2644289602803052da, 0x1b23700e00e018010631e, 0x720f00e00e0180106324, 0x1e4318760380305325, 0xec1383e0380405327, 0x5d89d0b61441e0300380408333, 0x3641c815022030533c, 0x16e2cc5407a0dc1a0633d, 0xd907a0e40e00e0180107340, 0x26c4f0960380405342, 0x2b8490821d80c01200c000834d, 0x3f86907609c3102a038040834e, 0x790de19c3e01c024010734f, 0xbd1522e8510580901001d0380500700900e018010f356, 0x2c8340440800e00e0180108357, 0x5b8b50ae14c23818024018835f, 0x1720d0110200380500900e018010a360, 0x1722d40e01201c0106361, 0x2fc5283b04a0a05368, 0x4a8751780700900e0180108369, 0x4304e0941180709c0f81c01201c030b36c, 0x1a018008336d, 0x32054088090032280900e018010a371, 0x430881000900e0080007380, 0xbd1721e40e00e0180107381, 0xc307e0bc1185e09c0387388, 0xb61442e03c0640906389, 0x248420600a81101c0240108390, 0x27c3f8a80500205393, 0x1f4310580700600900e0080089394, 0x1f8231780b00e01201c01083d3, 0x4c88113c07043dd]
private def patchWords6_1 : List Nat := [0x1480f00612023042048010840d, 0x2e83f0461601602804c0480700c008008c413, 0x3b04e258420820380407415, 0x116150240460800706421, 0x5185d0580a01301201c0088428, 0x2284305203c240460800900c01200c010c434, 0xfa1843505a0b01286438, 0x7a0842d0580940a8644a, 0x9910a1e43b89c0380307457, 0x2d422825178160240380500700a01201c010d459, 0x17c238270b01382502a048068945d, 0x42082054090110200380108465, 0x1fc3384a088108547d, 0x2485c02400844a8, 0x760941e01c01801864aa, 0x8b1021682704803804874ad, 0x1782e01201c00854ae, 0x2185e0a41100e01802401084af, 0x2684303004844b0, 0x2fc2f88004000054b1, 0x27c4384a08810854b5, 0x260460740d01401001801884b8, 0x2144e09603803054c5, 0x9210c2201c02401064ce, 0x2f84304a150260480580a084d0, 0x4184e0981202301c03004884d1, 0xbe11c2202a04808864de, 0x1722d42c85703801064e0, 0xbe1241481c02401064e1, 0xb00e06834e4, 0x27c4284c09011854ea, 0x3c1f0360680c054ed, 0x270430840b41382401200c0109502, 0x2244289e0600a8110200380489503, 0x32c6f0d60380505504, 0x1f46b0d41801e83c0540280009505, 0x5f088108150240440807509, 0x9e10c23018024018650f, 0x54857092114350640c4070851f, 0x37c2384307e0a4138660880901102000c010d520, 0x86148230180240186537, 0x5d0aa11421030054088753e, 0x358600760c00005552, 0x780e01b0330600a01187558, 0xdc17818024018555a, 0x1fc328630c21781f004004000956a, 0x911142081d02a0480887581, 0x428650bc0f84583, 0x9c1181a020038558b, 0x3c86f04e19031060044080858d, 0x2f8430620942a04c0900b08590, 0x12c2084403801055ce, 0x2744585409010055d0, 0x1fc3284c09011855d1, 0x214328b807006055d2, 0x2143285807006055d5, 0x3b8780b41602301a03001885d6, 0x1fc3706a09c1302504005c07095d8, 0x1722b05503a0600b81602a048088a5d9, 0x2444285a0a812055da, 0x25c4985a09c120560f, 0x9e13816827048038048761c, 0x6e0c80b815024040070763c, 0x1f43085a0b01285641, 0x210f81d82d0580940707645, 0x7a0e42a0420800886647, 0x2044f05a0b0138250480380489663, 0x2b04e1682a0480380407664, 0xe61c43685a09c120666a, 0x6e0cc2d04e0900b8666f, 0x3504e1b83202a0400707670, 0x7281501a0240285409812086a1, 0x6a09c2d04e0940e866a7, 0x7f0c61e03306009011876e2]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xd41585804c0700a01201c0109001, 0x81003, 0xb210c2301c0180186006, 0x1e4348630380485009, 0x148230380484014, 0x3c86904e0704018, 0x1640287a0c41682303a044070901b, 0x50f01a8320620b41081d02e0540a01201c024040f01c, 0x3c85907618821022038030801d, 0xa91700e019030054070701f, 0x6b0d20703020, 0xf21e8350620b40e81702a0500700c012020018e022, 0x2f84b0c81883005a0840e81c034050070c025, 0xa4138230380385033, 0x17c2582b04c0705085, 0x2c84302607040bd, 0x780900e01201c01060d1, 0x1e43486a0c40a81202202804890d2, 0x1a43f07402804850d7, 0x1642185a07c0e81701c01801890db, 0x11c2183e05c03850dc, 0x3b8730dc1b03406009c12080dd, 0x218050fc1e83a05a0b00f017024030020c0e9, 0x8b11207030f4, 0xba12c3a0680c012060f5, 0x2cc3d8790a60f4148270f81d8350620b40e81a0220400700c01001801950f7, 0x2b82e0580a8140240400700d018024018c0fd, 0x2f845026018410a, 0x1782203e048010510d, 0x2cc298430d41883005805408810018020018d115, 0x5f0860b014026030048711b, 0xe41185c09c130511d, 0xf21d43502e0540906121, 0x2c8450e01a83105e0680b01401c024010c129, 0x7b0f21a4328100180187132, 0x2644e02c0500980e01201c0109134, 0x2b04e1682403a05c0a00e018020018b137, 0x16a2c40e01201c010613a, 0xf43c0700d41782c0480700a81401c028048d13d, 0x3c813022014413f, 0x5a0b00e81c02a0500707142, 0xbb0b62c03b0700a00407145, 0x2f82b04e014350640c41802d0420740e0170280380410147, 0x1d507a0a43148, 0x19c3c0600480881001c034040914d, 0x2d8430b007009010018018814f, 0xba1546c0d01941606159, 0x7b0860f81d0340580a01102003806009010018018f15e, 0x7a0dc1a83105a07c0e81a02804406009010018018f16b, 0x148be1700f01901c0340408176, 0x5b08603c0682e0580a814024028048b179, 0x2ec2d87c078070517e, 0x218230b40f81d02e0540a00e012018018c185, 0xf21f03201c01c0106191, 0x4b08e0503192, 0x3f8790980f81c02c0300308198, 0x1fc3c8430460f81c018024030919b, 0x4f08608c0685a0900f81d028038048b19d, 0x3d85b0e01802801000c000819f, 0xb61e83806a0c41802101c024010a1a2, 0x1900a07031ba, 0xb2134320620c010861d1, 0x1923706201c02401061d6, 0x5d85b0ec0d841d7, 0x5d85b0ae0700900c00c01081d8, 0x16c238760c801051da, 0xb90f20700900e01801071db, 0x2ec2d86404801051fc, 0x7b0f21a4118050b41081f03a0700a81401c024030f20c, 0x7d0f21642781c018010720d, 0x3f87b0f21301f03a05c0b00c012020030c213, 0xb41602303a05c0a00c012020018a214, 0x13c238760e8188210180240189215, 0x5a09c0e81702a0500707216, 0xe41b83304e1d82b0180240189219, 0x2d843038060090100180188235, 0x8616028018020018624b, 0x9e06c028740d4190310600b41602103a0680b814020038049224e, 0x7b0f21d42d86a0c80f81c02e0580a80e018024030f250, 0x790f81b81e02e0580907251, 0x5b0b21d0320620c01080e012018018b257, 0x2c85507a0e43e06e0c80808265, 0x1e42d8230e81c03106007c0e81c02e0500700c0120180111267, 0x1a41481c0240105269, 0xbc1680700900e018010726c, 0xb61041e02c038030626d, 0xba1700e81c02a050070727b, 0x6a0c40e01201c010627c, 0x5d85b0380480700c00c010827d, 0x3e87b0f2164278620b40e815028038010c27e, 0x5e0b40f81d0380680b87282, 0xb610c1702c0500700c01200c010a283, 0x16c3806a0c4180280420380489284, 0x4e0980b81602a0500707285, 0x3c8750aa1443703a0680a0828d, 0x5f0861681f03a0700b81401c018018b28e, 0x7d0f21640e00e018010728f, 0xfa1e4158270440706290, 0x16c2f05c03804852bd, 0x16c2603a0680a00e01001801892be, 0x7d0f20e41382504407072c4, 0xb6134320620c010862c6, 0xbe10c2c01801001862d4, 0x861682c01a03002062df, 0x5d85b0ae1d83906402401082ea, 0x17c350640c41802d0440840e81c034050070d2eb, 0x1e43486507c0e81a01001801892ec, 0x9c0986a0c81883005a0740a01101c020018d2f6, 0x1a41382300a190310600b40e81c01c024030d2f7, 0x7e09c350640c408862f8, 0x28502aa183317, 0x2e42c86c058030531f, 0xf20e40e00e0180106326, 0x37c6386a0c81885377, 0x5a0a00e81a031060038048838e, 0x7c0b00e0140260380500900e018010b3dd, 0x558a71680504416, 0x1602b81802e0200386418, 0x7606c2e0500981181c03004c0900e01201c010e41a, 0x4301e0340185208c0487423]
private def patchWords7_1 : List Nat := [0x1d4370380600a81301c01c0109436, 0x14e2f00e01201c0106440, 0x1762c40e01201c0106443, 0xf619c3e01c02401064a8, 0x3741e86008000054b9, 0x7c0ec1302404603801074ba, 0x1343d0780d01482401200800094c3]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x1e01c2005, 0x2700a0703006, 0x3203c200d, 0x6904e0703018, 0x3c86704e0900e018024040801b, 0x1387a0dc1381d02e0480700c012020018c01c, 0xa0f81d0380600606025, 0x50e03d470120200306033, 0x230f01d81f036038060707c, 0x3b8730360143e06e0d81a0300360680a8120220380490088, 0x3c8270f40900e01802404080ce, 0x9e0143d0740d00d8180240440800e012020030e0d0, 0xc61f03901c02401860d9, 0x1e41382a0480700c01202001890de, 0x7a09c1187a0e80700c012020038a0e0, 0x770e61f03706c0d41a03206009c0a81201c034060f0f0, 0xfe1e4328130d001860f7, 0x1241b0300540880e01202001090fa, 0x13c3d0740d0198300360600b8150240440600a01202001910ff, 0xf41e03403a0680b814018020018a101, 0x5d0f41d0370680c00b8150240440800c012020018f102, 0x3b0420142e03c06c0b81201c034048b110, 0x3a8670c61e83c06809c0e812022038060090100180190115, 0xe01b81802e0200386116, 0x568a30300484117, 0x5908a1c0350620680b01401c024010b129, 0x9c3c0760e01903105a0740e01702a0500700c01200c0111137, 0x1ec3c8750f81a01702c0540a01201c024018d13b, 0x3d0f01c0350620600a8713d, 0x1721641a02e0280386147, 0x338780c00901101c034040814d, 0x5b0e41903003a0680a00e010018018b14f, 0x188070f01c03503e0700a80e018024010c16b, 0x7b0c61e00c0120200187179, 0x1f43c87a0d01401e0300540880e018020018d17e, 0x2c8740c81883003e0780b816024038030c185, 0x7a0e43c0340440700c00e018010a187, 0xf81e81e03a038068619b, 0x2dc2b860040000519d, 0x2942286c05803051e1, 0x7b00a1e03103e0740e01a02e0580a00e012020030f1f9, 0x5684d0fc0f841fa, 0x2c4288920640485200, 0x2c4288740680505201, 0x987e0dc1a02702a0480888202, 0x1e4138230540900e018024040920d, 0x7b0f0188150240440600a012020018b213, 0x2f86c0d01983002e05409011018024018c231, 0x243e07a0f00e80e01a0300509232, 0x730da1e8370680980d81902c024030b233, 0x278760e81880c0120200188237, 0x9b0f61dc38836060040723e, 0xb61e03806a0c41601a0280400700900c00c010e243, 0x2f04e1e83a06e0d80e8150240440700c012020018f24a, 0x2d8050c81883003a0680a00e012020030c24f, 0x287a0dc1a83405c0480881001c024030c250, 0xfe18c2783d01a1e83a05a0900e81a030030040e254, 0xf61dc3c0180240186257, 0x16c1e8390621081d0340480880e010018018d25e, 0x70f01c03503805c0a80e018024010b263, 0x670261d03402a0480880c014020018b268, 0xc4178270e81881d022028048926d, 0x5f0aa12c2901c0240187279, 0x1d4358780780b812018020018927a, 0x278360680880c012020018827f, 0x790ea19c3102a0480887283, 0x5908a1c0350620680b01401c024010b28e, 0xf61e43a81c0240106290, 0x138250260f81d03005404082a4, 0x790e81881b03404408072b3, 0x7e1e83c06e0d01881e03a05c0a8120220380600901001801922c1, 0x5b0c41802103a05409011020038030b2c4, 0x1f87a0f01d0370680c00f01d03605c0a8120220380600901001801942cb, 0x6f0f01980c01202001872cc, 0xce0143f07a0f01d03706806c0d0150240440800e01202003122d1, 0x2787a0e81a01b0300480600901000c010c2f6, 0xea1943c01802001862f7, 0x390f00700c00e01801072fb, 0x18c1287e0f41e01f0180240309308, 0x2284e0740b81602a050070831b, 0xee1a43c06a0c40e815018024018a320, 0x348630380484328, 0x1386a0c81882d03a0700b815028044070c329, 0xfa1ec3986500a1681d02a0480880e01a028048e32a, 0x8a1e83706c0d41a02702e054070a32d, 0x1ec308760380305332, 0x7a0dc1a83405a09c0707335, 0xfe19c3102a0480886338, 0x7b0720c4178270ec1801f02c038048b33c, 0x2dc5987a0dc1a0533d, 0x7b0c81881b0240440807341, 0x1e83c0740d01881b03405409011020038060090100180191344, 0x2b8620c01081d02a0440808349, 0x16c2883c064090534a, 0xba0c81883003e0740e01a02a0500700900e018010f34e, 0x130fc1f03c03405409011020038018b352, 0x7b0f01980c0120200187353, 0x1e03b03806c0605354, 0x2c42886e05c038535a, 0xc81883005a0740e01a02e0580a81401c028030e367, 0x7a0f01c0350620b41081d0380680a00e00e018010f369, 0xae13c250380640a8636c, 0xd41903105a0b00f81d038050070a36d, 0x15c2087a0f01a85370, 0xfa1ec398650b40e80e01a024010a372, 0xf41c8250f01600e01801c0109374, 0x2a03c0580900aa680e012020030a375, 0xb210c0e00e0180106376, 0x3906206c3c0240440700c01201c010b37a, 0x1ba0f41c8310d419031018020018a380, 0x7f0760d40287a0f01d03406606c0b8150240440800e0140240413381, 0x2e42c8dc0f80705384, 0x5d0b21443d0620740887388, 0x620a43906a0c80a86389, 0x2e8590f41d0340300440808393, 0x3387c0c40e8150240440708394, 0x2c4288c80d00205396, 0x7b0ce09c3b0640c40e812022038040b3a7, 0xb21442287a0e81a063aa, 0x2884f08209c330600840e815022038048c3af]
private def patchWords8_1 : List Nat := [0x2704406c0b81502404001083b6, 0x358670e004043b8, 0x2c42887206404853be, 0x2c42886805002053ce, 0x1f43c85a0780e81c01c03406093d1, 0x7d0f61e4028640c40f01d03805c0a81401c024040f405, 0x1c0340660c4180280360600b015022030048d407, 0x7d0f21743d0680600a811018020018b40f, 0x1e43a81c01c0105410, 0x498730e21b41802c0200308413, 0x2f42e8780700605415, 0x158280240440800c0120200309417, 0x2e8590f41d0340300440808418, 0x3d8250f01d83706807c0d81701c030040c41e, 0x15c0287a0dc1a83405c038048941f, 0xf219c3183f0e01a01802a0480880e01a024020e424, 0xbd0ba0d43c0740300507426, 0x2e83d0680c40e8140220380489428, 0x2b87e0f41e03405805409011018024018c429, 0x7d0f2014320620740e01a02e0540a00e012020030f431, 0x2c42888e05c0385435, 0x1e43181c01c0305437, 0x1c80900a0e81801c0340508441, 0xb41183e0300485445, 0x588390f81a01d02a0480880e01a024020c44d, 0x278760e80600a0120200188450, 0xfc028700d0188280300540880e014024020d454, 0x17c2382a0480885456, 0x1e83c0740d0198270340540901102003806009010018019145d, 0xb10521f03402a0480880e01a024020b45f, 0x1f8b00e01b0350600600a88461, 0x3e87907a1e83a0620680888463, 0x14580700d01881802c0540880e014024020d46c, 0x7900a190310600b00e81c02c0540a00e012020030f46e, 0x790d01801a02e050080746f, 0xf218c3402e0580a06470, 0xf219c3181c0240386471, 0x1387a0e81b02a0480600881001c030048c472, 0x294228700600405473, 0x7a0d41387c0e81982a01c028018a475, 0x13c21818024018547a, 0x790ea1541e8290f81b8250380600a8b48a, 0x1e4178270f41d031024044070948b, 0x17c2482a0480885491, 0x3c8750760d41387c05407084a1, 0x4e1d0380660c41381d03005c0a81101c024040e4a2, 0x3a8730ce18c3e06e0d81a03206009c0a81201c03406104ad, 0xf81e83706c0d41a0270240440800e01a030048e4ae, 0xae1e8370680c81802702a0480880d018028048e4af, 0x7a0dc1a03105a09c0f81d032044048b4b1, 0x13c1b0340600880c01402401894b2, 0x1e43287c07c0e81701c01801894bb, 0x1f43d8770b40f01d03603806894bc, 0x7d0f20f4188050c81881d02e0540a01101c024040f4bf, 0xfa1e42c03c0740e015028038060a4c1, 0x3706a0d01381702a05007084c5, 0x1887c0e81c01e01c02804084c6, 0x5b0ae138170280480800c014024018b4c7]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x4e0702000, 0x8603c0685208c0486003, 0x4e0702006, 0x260242007, 0x1e43483900a160150280380489009, 0x26034200a, 0x32034200b, 0x2603c200c, 0x3a064200e, 0xf21d42c8430600b01301a028020a010, 0xf203c0282a0380486018, 0x1e0141c02a038048601b, 0xc41481c024010501c, 0xf00d01401c0205024, 0x3c83905a014150280380488025, 0x720a4128050380486030, 0x6907a03c0282a038048703c, 0xc41481c0240185046, 0x3c8610721f03703c0580708047, 0x290941081d01c0240107048, 0x7a0e4068010f01a02c048038048a04b, 0x24843038048406b, 0xf43c0700c40c015022040070906c, 0x1642a81c01c010506d, 0x3c8690600a812022038048806e, 0x3246e01c0240105070, 0x7a0c43d0740d00e8607c, 0xf20e4168290360143a02a038048a088, 0x1b43187803004850a5, 0x5203c0282a03804860c9, 0x3d86103803040ce, 0x5c0780d41a01c02a05007080d6, 0x1dc3c0680740b81401802401890de, 0x2f82901e1501502403801080e0, 0x1a43c02a0480880e01802404090e1, 0x148500941081101c02401080e7, 0x590b81501a02c0500881001c024010b0e8, 0x2901e1502404604801070eb, 0x1920f41481c02401060ee, 0xb2064380620c00e81a028038010a0ef, 0x1742881a02802050f0, 0xf21d42c839036014340360680b014022038048e0f3, 0x5705203c3d06e0d00a812022028010b0f6, 0xf4148580940e81c01c02401090f8, 0x640c40a81202204007070fb, 0x7208c028760d41903103c0740a814024038048e0fd, 0x16a1e41802a0380480800e018010a0fe, 0xe4148050f00a80e01a02404090ff, 0x5e85d1601c0350500600a88102, 0x148780d40e81c01c0240108107, 0x787a0f01c01d02a0440408108, 0x2c8050ec190310600740d01702c0540a00e01a0240410109, 0xa50f21dc3984507a1b8340640ac0d81a0300480880c014024019310b, 0x790720b4148050d00f01701c034048b10f, 0xba164320620c00e81a02c0500980d014024040e113, 0xf2164028680700b015028038048a114, 0x750c61e03606809c0e81202203806009010018018f115, 0xce014350620c00f81d0360680b0150280440800e0120200312118, 0xb21342a03a0680880c012008000a119, 0x6c02830058098511a, 0x2e42c86e05c0385120, 0xf21641a8330620143e0740c81881601c024040e121, 0x164248410380105122, 0xb610c0285805c0b01401c024040a126, 0x16c208440840e815022038010912a, 0x7900a1a02c0380580a81401c024030b136, 0x228520680c80c0140240188137, 0x1e8390520143c02a0380488139, 0x1e43a83c05c090513b, 0x1a8780ec0d81201c030010813c, 0x1442287a0e81a05143, 0x5900a1681d03405c0a814022038040b145, 0x790c61a01d02e05007009010018018b153, 0x1442287a0e81a0515c, 0xf41c8680540a01101c034048915e, 0x8910a140250420380487160, 0xcb1920703164, 0x790b6014320620700d01401c024030b165, 0xf61e4348050540901101c024040a166, 0x1e42c83906a01415028038048916b, 0x2883a0680a00e01201c0108172, 0x1e434859072014150280380489173, 0xb20f4178780ec1381b01c030038a17b, 0x1e43483905a0141501c024040917e, 0x2c85707a0bc3c04e0680a0120220400700c0140240110185, 0xe91c60243186, 0x3f0660b4350640c40a8718b, 0x7b0f216c028680700d01401c024030b18c, 0xf21d42d82d00a0e015028038048a18d, 0x790ea1641c8230d00d015028038018b194, 0xe81a0150280480700d014010018a195, 0xf2194340340580a06198, 0x3b00a1701e02e0580a814024038048b199, 0x1e43483905a0d01502203804891a3, 0x3c85907206c0286a0c40d81a02c044070c1ab, 0x1e43a85907a0e41786e0680b013022034050d1ac, 0xae1601d02e0540a00e018024018a1ad, 0x3c8050e81602103c0700a81401c034048c1ae, 0x1e42c8390360143103405c0b014022038048d1af, 0xa40784404801051b0, 0x690600a81202203804871b5, 0x3c8050e81a02c0380540a01101c024030c1d6, 0xa81101a02402801061d8, 0x3446481c02401051de, 0x1e43a8390520141602a03804891e3, 0xe01901802402001061e7, 0xee19c3105a0b00700d018028020a1ed, 0x3c87c0780d81702c04807081f2, 0x390f81d03103c0740a81101c028018b1f3, 0x143e0640c41802c03c0680c016028038048d1f6, 0x6907208c028780780a814024038048b1f8, 0x720143c0620780d81802a0480880e01a024040e1f9, 0xd20143c0760c80f01b03005c0b015028038048e1fa, 0x47d02b1f83209, 0x7d0f21743a0680600a8130240440600a012020018f20c, 0x1e41c82300a16015028038048920d, 0x143b0640c40f01d03605c0b015028038048d217, 0x2b8050c81883002e0580a81401c034048c219, 0x1fc3382a048088521b, 0xfe1a424870038048621f]
private def patchWords9_1 : List Nat := [0x3c8650d00b0140260340508229, 0xf43c0700c418018022030040922f, 0xb213c2a0360680886232, 0x3f8790880f81c0240300108236, 0x1d43881c01c010524a, 0x561d0340600680706253, 0xa4078560a80a81201c0280109254, 0x1641e82f1701e02701c030038925d, 0x1700d01401c0205266, 0x1f40d01401c0205270, 0x1380d01401c0205271, 0x33c178b80f00605275, 0x381c0340484276, 0x590321d0310600380107294, 0xf61e4368120080006295, 0x14a1142b03806c06062a3, 0xb215c2a0340500881001c024010a2a4, 0xae1602a03a0680a011018024018a2a5, 0x6883d0660c41281c02401082c3, 0xc61e03403a05c0a00c012020018a30e, 0x785c0880e8170280380108329, 0x3c82d0e81a01b0340500508330, 0x4fa06c0c8150380106362, 0x2a0700d01000c0106363, 0x7a1e0380620600a81101c030040a3a7, 0x2901e12023042048010740d, 0x1c3a0700700d01802a0300409423, 0x8fe04c2447, 0x1bf03a7003451, 0x5390374e83489, 0x5f503b7d834a7, 0x11500e45834c0, 0x1d103a74834c9, 0x60f03b84034ca, 0x54903752834d0, 0x297036a6034d6, 0x1e40d01401c02054d8, 0x39100ee4834db, 0x11100e44834dc, 0x39500ee5834dd, 0x1b80d01401c02054de, 0x5d0f81a00d01401c02074e9, 0x7a01c3a0700dc0b815024020010a4ee, 0x710ca0d0180240380500901001c010b4f0, 0x6f0c61e00c01202001874fc, 0xc61e0380180200186501]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x7906a0b41801c0300487006, 0x50380483009, 0x1c0240403010, 0x3c80f0380484012, 0x510b00e81c0280380487015, 0x3c8690380484018, 0xf81e01c024038501a, 0x168290700c80c012008000801b, 0x7906a0b414830038048701d, 0x144258740d01802401c01c010901f, 0x3c8590700d0170180280388022, 0x3c8710740d0170280380488025, 0x690e0180180220380487030, 0xcc178560a00d81802c0300489033, 0x7d0ee1942c0380480881001c030030b03c, 0xe01a8310600b81601e02e0580a00e018024038e046, 0xb2170170280480881001c01c030a047, 0x2d01a0e01901c0300487048, 0x4b082070305e, 0x700d418830050084070705f, 0x920c0150220380486060, 0x1721640e01201c0306068, 0xbc1700e01401c024038706e, 0x1e42c82d0700c01401c030048907c, 0x7908e034300580740e01b028038060b07f, 0x1e01c0340600b00e0180240389082, 0x6a0bc130180200186085, 0x6a0c40e81802a0480887088, 0x2e0580700a00e01201c030808a, 0x1b23706601c01c030608d, 0x164278360680885094, 0xb20a4078480700d81201c028010a0c9, 0x500980c01602a04c05070cb, 0x1ac1a02804007050cf, 0x3886903804840d0, 0x2c8780e81a0300540680b01401c030048c0d2, 0x164198640c4180240380500981201800c010d0d3, 0x710f00e81c02803804870d5, 0x1ec3c8680680b01401c02400090d6, 0x1443d0740d01682401c01c01090d8, 0x1fc348550a21081e01c02801890d9, 0xf4148d80f01601802203804890db, 0x1721a4338590c00e01802c0500800e018024038e0df, 0x3d0520c01101c02402070e1, 0x340090e03804850e3, 0x690e01402504203804870e4, 0x921001802203804860e5, 0x700c41402504208007070e7, 0xb21702201c01c01060ec, 0x12c1402003805050f1, 0x770aa13c0783604c04870f2, 0x1f43485d0f01882403c0700a011020038060d0fa, 0x2e42c86404801050fb, 0xfe1943402c0500986101, 0xd21d83601c0200306108, 0x164288780e0190120180200109109, 0xa412834028048510f, 0x390660bc3806a0c40a87110, 0x1642283504a1d03203e0700980c01400c010d114, 0x1e4348650280485115, 0x590860b8160280380487117, 0xb2124180220380486118, 0x2c82b0f41b83505c0480880e012018018c12b, 0x348610fc1e00e01a0300488133, 0xd21f83c018024040615e, 0x760cc2b0500980b06171, 0x1bc1d8780e40d00c0140240189195, 0x590ec1d02703c05c0a012020028048b1ab, 0x1e4338540700d01301802801891f3, 0xd61a01a02804007061fa, 0x4b8770d219c140260100188219, 0x1fc3706a0d00b816028040070921a]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x0]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 11)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 559 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 220795392 0 ps164 [(11, false)] 2640 c164_n12input, CheckpointKernel.validCl v c) : False := by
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
  have hp10 := checked10 v h10
  have h11 : tree11.All (CheckpointKernel.validCl v) := applyPatch_all patch10 tree10 h10 hp10
  exact empty_clause (checked11 v h11 (0,0,0) (by decide +kernel))

end CheckpointCase_c164_n12

private theorem c164_n12 (h0 : CheckpointCase_c164_n12.chunkGoal0) (h1 : CheckpointCase_c164_n12.chunkGoal1) (h2 : CheckpointCase_c164_n12.chunkGoal2) (h3 : CheckpointCase_c164_n12.chunkGoal3) (h4 : CheckpointCase_c164_n12.chunkGoal4) (h5 : CheckpointCase_c164_n12.chunkGoal5) (h6 : CheckpointCase_c164_n12.chunkGoal6) (h7 : CheckpointCase_c164_n12.chunkGoal7) (h8 : CheckpointCase_c164_n12.chunkGoal8) (h9 : CheckpointCase_c164_n12.chunkGoal9) (h10 : CheckpointCase_c164_n12.chunkGoal10) (h11 : CheckpointCase_c164_n12.chunkGoal11) : ReplayGoal 220795392 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps164) permsOK164) (by decide)
    (fun v => CheckpointCase_c164_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop := CheckpointCase_c164_n12.chunkGoal0 ∧ CheckpointCase_c164_n12.chunkGoal1 ∧ CheckpointCase_c164_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c164_n12.chunkGoal3 ∧ CheckpointCase_c164_n12.chunkGoal4 ∧ CheckpointCase_c164_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c164_n12.chunkGoal6 ∧ CheckpointCase_c164_n12.chunkGoal7 ∧ CheckpointCase_c164_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c164_n12.chunkGoal9 ∧ CheckpointCase_c164_n12.chunkGoal10 ∧ CheckpointCase_c164_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c164_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
